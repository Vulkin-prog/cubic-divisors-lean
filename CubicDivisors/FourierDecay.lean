module

public import CubicDivisors.FourierDerivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arbitrary powers of decay in the separation certificate -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Separation
open MeasureTheory
open scoped Topology

open FourierTransform
open scoped ContDiff
variable {f : ℝ → ℂ} {A B R σ : ℝ}

theorem rough (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type*} (p : X → ℝ) (q : Y → ℝ),
      band p → band q → ∀ σ : ℝ,
      Cost (fun x y ↦ 𝓕 f (σ*p x*q y)) (C*(1+|σ|)) := by
  obtain ⟨B,hB,hb⟩ := support_bound hs
  have hn : 0 ≤ ∫ u, ‖f u‖ := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hg := gaussianRate_nonneg
  let c := (∫ u, ‖f u‖) * gaussianRate * √B
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨max 1 c, le_max_left .., ?_⟩
  intro X Y p q hp hq σ
  refine (finite_wave_cost p q (fun x ↦ (hp x).2) (fun y ↦ (hq y).2)
    hf hs hB hb σ).mono ?_
  rw [Real.sqrt_mul (by linarith : 0 ≤ B), ← mul_assoc, ← mul_assoc]
  have h : 1 ≤ 1 + |σ| := by simp
  have hr : √(1+|σ|) ≤ 1+|σ| := by
    nlinarith [Real.sq_sqrt (zero_le_one.trans h),Real.one_le_sqrt.mpr h]
  exact mul_le_mul (le_max_right 1 c) hr (Real.sqrt_nonneg _) (by positivity)

theorem powers (n : ℕ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type*} (p : X → ℝ) (q : Y → ℝ),
      band p → band q → ∀ σ : ℝ,
      Cost (fun x y ↦ 𝓕 f (σ*p x*q y)) (C*(1+|σ|)/(1+|σ|)^n) := by
  induction n generalizing f with
  | zero =>
    simpa only [pow_zero,div_one] using (rough hf.continuous hs)
  | succ n ih =>
    obtain ⟨T,hT,ht⟩ := rough hf.continuous hs
    obtain ⟨D,hD,hd⟩ := ih (contDiff_infty_iff_deriv.mp hf).2 hs.deriv
    let C := max (T*2^(n+1)) (8*D)
    refine ⟨C,(show 1 ≤ 8*D by linarith).trans (le_max_right ..),?_⟩
    intro X Y p q hp hq σ
    have hu : 0 < 1+|σ| := by positivity
    by_cases h : 1 ≤ |σ|
    · refine (derivative_cost hp hq hf hs h (hd p q hp hq σ)).mono ?_
      calc
        _ = (8*D)*(1+|σ|)/(1+|σ|)^(n+1) := by rw [pow_succ]; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right ..) hu.le) (by positivity)
    · apply (ht p q hp hq σ).mono
      rw [le_div_iff₀ (by positivity), mul_right_comm]
      have h' : (1+|σ|)^(n+1) ≤ (2:ℝ)^(n+1) :=
        pow_le_pow_left₀ hu.le (by linarith) _
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h'
        (zero_le_one.trans hT)).trans (le_max_left ..)) hu.le

theorem rapid (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type*} (p : X → ℝ) (q : Y → ℝ),
      band p → band q → ∀ σ : ℝ,
      Cost (fun x y ↦ 𝓕 f (σ*p x*q y)) (C*(1+|σ|)^(-A)) := by
  obtain ⟨C,hC,h⟩ := powers (⌈A⌉₊+1) hf hs
  refine ⟨C,hC,?_⟩
  intro X Y p q hp hq σ
  apply (h p q hp hq σ).mono
  have h₁ : 1 ≤ 1+|σ| := by simp
  have hh : 0 < 1+|σ| := by positivity
  rw [pow_succ, mul_div_mul_right _ _ hh.ne', Real.rpow_neg hh.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (zero_le_one.trans hC) (by positivity)
    ((Real.rpow_le_rpow_of_exponent_le h₁ (Nat.le_ceil A)).trans_eq (Real.rpow_natCast _ _))

end Separation

end
end
end Cubics
