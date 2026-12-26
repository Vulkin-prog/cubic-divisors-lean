module

public import CubicDivisors.GaussianPrice
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier dilations as superpositions of real phases -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Separation
open MeasureTheory
open scoped Topology

open FourierTransform
variable {X Y : Type*} {f : ℝ → ℂ} {B R σ x : ℝ}

theorem Cost.scale {F : X → Y → ℂ} (h : Cost F B) (c : ℂ) :
    Cost (fun x y ↦ c * F x y) (‖c‖*B) := by
  simpa only [mul_one] using h.weight (fun _ ↦ c) (fun _ ↦ (1:ℂ)) (norm_nonneg c)
    zero_le_one (fun _ ↦ le_rfl) (by simp)

theorem zero_cost : Cost (fun (_ : X) (_ : Y) ↦ (0:ℂ)) 0 := by
  simpa using Cost.tensor (fun _ : X ↦ (0:ℂ)) (fun _ : Y ↦ (0:ℂ)) 0 0
    le_rfl le_rfl (by simp) (by simp)

theorem support_bound (h : HasCompactSupport f) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ u, f u ≠ 0 → |u| ≤ B := by
  obtain ⟨B,hB⟩ := h.isCompact.isBounded.exists_norm_le
  refine ⟨max 1 B,le_max_left _ _,fun u hu ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hB u (subset_tsupport f (show u ∈ Function.support f from hu))).trans
    (le_max_right _ _)

theorem fourier_as_waves (f : ℝ → ℂ) (σ x y : ℝ) :
    𝓕 f (σ*x*y) = ∫ u : ℝ, f u * wave ((-σ*u*x)*y) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul, mul_comm, wave]
  rw [show -2 * Real.pi * u * (σ*x*y) = 2 * Real.pi * (-σ*u*x*y) by ring]

theorem wave_integrable (hf : Continuous f) (hs : HasCompactSupport f) (σ x y : ℝ) :
    Integrable fun u ↦ f u * wave ((-σ*u*x)*y) := by
  have hw : Continuous (fun u ↦ wave ((-σ*u*x)*y)) := by unfold wave; fun_prop
  exact (hf.mul hw).integrable_of_hasCompactSupport hs.mul_right

theorem finite_wave_cost (p : X → ℝ) (q : Y → ℝ)
    (hp : ∀ x, |p x| ≤ 1) (hq : ∀ y, |q y| ≤ 1)
    (hf : Continuous f) (hs : HasCompactSupport f) (hB : 1 ≤ B)
    (hb : ∀ u, f u ≠ 0 → |u| ≤ B) (σ : ℝ) :
    Cost (fun x y ↦ 𝓕 f (σ*p x*q y))
      ((∫ u, ‖f u‖) * (gaussianRate * √(B*(1+|σ|)))) := by
  have hB0 : 0 ≤ B := by linarith
  have hR : 1 ≤ B*(1+|σ|) :=
    one_le_mul_of_one_le_of_one_le hB (by simp)
  simp_rw [fourier_as_waves]
  rw [← integral_mul_const]
  refine Cost.integral (fun u x y ↦ f u * wave ((-σ*u*p x)*q y)) _ ?_
    ((hf.integrable_of_hasCompactSupport hs).norm.mul_const _)
    (fun x y ↦ wave_integrable hf hs _ _ _)
  intro u
  by_cases hu : f u = 0
  · simpa only [hu,norm_zero,zero_mul] using (zero_cost (X:=X) (Y:=Y))
  apply Cost.scale
  apply wave_cost (fun x ↦ -σ*u*p x) q hR _ hq
  intro x
  rw [abs_mul,abs_mul,abs_neg]
  calc
    _ ≤ |σ| * B*1 := mul_le_mul (mul_le_mul_of_nonneg_left (hb u hu) (abs_nonneg _))
      (hp x) (abs_nonneg _) (by positivity)
    _ ≤ _ := by linarith

end Separation

end
end
end Cubics
