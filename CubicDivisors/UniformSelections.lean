module

public import CubicDivisors.ListTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalization by the number of sampled integers -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mass

open PolynomialVisits Cubics.Summation Cubics.PrimeAverage Filter
open scoped Topology Polynomial

variable {F : ℤ[X]} {X Y Z H M R T B C K a b r s t x y ε : ℝ}
variable {p q n m d k j : ℕ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {U : Finset ι}
variable {A : ι → Finset ℕ} {v u : ι → ℕ} {lo hi : ι → ℝ}

open MeasureTheory Mesh
variable {G J : (ι → ℝ) → ℝ} {S : Set (ι → ℝ)} {w : (ι → ℕ) → ℝ}

/-- The arithmetic mean on the actual integer interval `(X,2X]`. -/
def nu (F : ℤ[X]) (X Z : ℝ) (G : (ι → ℝ) → ℝ) := total F X Z G / (dyad X).card

omit [Fintype ι] [DecidableEq ι] in
theorem interval_ratio : Tendsto (fun X : ℝ => ((dyad X).card:ℝ) / X) atTop (𝓝 1) := by
  have ht := (tendsto_nat_floor_mul_div_atTop (by norm_num : (0:ℝ) ≤ 2)).sub
    tendsto_nat_floor_div_atTop
  rw [show (2:ℝ)-1=1 by norm_num] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with X hx
  rw [dyad,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono (by linarith : X ≤ 2*X)),sub_div]

omit [Fintype ι] [DecidableEq ι] in
theorem interval_nonempty : ∀ᶠ X : ℝ in atTop, 0 < (dyad X).card := by
  filter_upwards [interval_ratio.eventually (lt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with X hx hp
  exact_mod_cast (pos_of_mul_pos_left (show 0 < ((dyad X).card:ℝ) * X⁻¹ by
    rwa [← div_eq_mul_inv]) (by positivity))

theorem nu_eq (F : ℤ[X]) (hx : 0 < X) (Z : ℝ) (G : (ι → ℝ) → ℝ) :
    nu F X Z G = intensity F X Z G / (((dyad X).card:ℝ) / X) := by
  rw [nu,intensity,div_div_div_cancel_right₀ hx.ne']

theorem nu_mono (F : ℤ[X]) (hx : 0 < X) (hz : 1 < Z) (h : ∀ x ∈ cube ι, G x ≤ J x) :
    nu F X Z G ≤ nu F X Z J := by
  rw [nu_eq F hx,nu_eq F hx]
  exact div_le_div_of_nonneg_right (intensity_mono F hx.le hz h) (by positivity)

theorem nu_neg (F : ℤ[X]) (X Z : ℝ) (G : (ι → ℝ) → ℝ) :
    nu F X Z (-G) = -nu F X Z G := by
  simp only [nu,total,Pi.neg_apply,mul_neg,sum_neg_distrib,neg_div]

theorem nu_step (hf : Cubic F) (hc : 1 ≤ C) (n : ℕ) (w : (ι → ℕ) → ℝ) :
    Tendsto (fun X => nu F X (C*X) (step (region ι) n w)) atTop
      (𝓝 (∫ x in closed ι, step (region ι) n w x)) := by
  have ht := (step_limit hf hc n w).div interval_ratio one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  exact (nu_eq _ hx _ _).symm

end Mass

end
end
end Cubics
