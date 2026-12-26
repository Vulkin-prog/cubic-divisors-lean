module

public import CubicDivisors.ComplexChirp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The real Gaussian envelope has total cost of order √R -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Separation
open MeasureTheory
open scoped Topology

variable {R x y : ℝ}

theorem inv_factor_norm (R : ℝ) : ‖(factor R)⁻¹‖ = √(‖shape R‖/Real.pi) := by
  have he : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_inv, factor, he, Complex.norm_cpow_real, ← Real.sqrt_eq_rpow, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_inv, inv_div]

theorem shape_norm (hR : 1 ≤ R) : ‖shape R‖ ≤ 2*R := by
  have h : 0 ≤ R := by linarith
  calc
    _ ≤ ‖(1:ℂ)‖ + ‖(R:ℂ) * Complex.I‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h,
        Complex.norm_I]
      linarith

theorem compensation (hx : |x| ≤ R) :
    ‖Complex.exp (((Real.pi*x:ℝ):ℂ)^2 / shape R)‖ ≤ exp (Real.pi^2) := by
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.div_re, ← Complex.ofReal_pow]
  rw [Complex.ofReal_re, Complex.ofReal_im]
  simp [Complex.normSq_apply,shape]
  have h : x^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [div_le_iff₀ (by nlinarith [sq_nonneg R])]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg Real.pi), sq_nonneg Real.pi]

def price (R : ℝ) := √(2/Real.pi) * exp (Real.pi^2) * √R
def cover (u : ℝ) := exp 1 * exp (-(1/2:ℝ)*u^2)

theorem left_bound (hR : 1 ≤ R) (hx : |x| ≤ R) (u : ℝ) :
    ‖left R u x‖ ≤ price R := by
  have h : 0 ≤ R := by linarith
  rw [left,norm_mul,wave_norm,mul_one,norm_mul,inv_factor_norm]
  calc
    _ ≤ √(2*R/Real.pi) * exp (Real.pi^2) :=
      mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (shape_norm hR)
        Real.pi_pos.le)) (compensation hx) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [show 2*R/Real.pi = 2/Real.pi*R by ring, Real.sqrt_mul (by positivity)]
      unfold price
      ring

theorem right_bound (hy : |y| ≤ 1) (R u : ℝ) :
    ‖right R u y‖ ≤ cover u := by
  rw [right,Complex.norm_exp, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
    cover, ← Real.exp_add, Real.exp_le_exp]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp
  have h : y^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
  nlinarith [sq_nonneg (u-2*y),sq_nonneg y]

theorem price_nonneg (R : ℝ) : 0 ≤ price R := by unfold price; positivity

theorem cover_nonneg (u : ℝ) : 0 ≤ cover u := by unfold cover; positivity

theorem cover_integrable : Integrable cover :=
  (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)).const_mul _

def gaussianRate := √(2/Real.pi) * exp (Real.pi^2) * (∫ u, cover u)

theorem gaussianRate_nonneg : 0 ≤ gaussianRate :=
  mul_nonneg (by positivity) (integral_nonneg cover_nonneg)

theorem wave_cost {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) (hR : 1 ≤ R)
    (hf : ∀ x, |f x| ≤ R) (hg : ∀ y, |g y| ≤ 1) :
    Cost (fun x y ↦ wave (f x * g y)) (gaussianRate * √R) := by
  have h := Cost.integral (fun u x y ↦ left R u (f x) * right R u (g y))
    (fun u ↦ price R * cover u)
    (fun u ↦ .tensor _ _ _ _ (price_nonneg _) (cover_nonneg _)
      (fun x ↦ left_bound hR (hf x) u) (fun y ↦ right_bound (hg y) R u))
    (cover_integrable.const_mul _) (fun x y ↦ integrable_left_right _ _ _)
  simp only [factorization, integral_const_mul] at h
  convert h using 1
  unfold gaussianRate price
  ring

end Separation

end
end
end Cubics
