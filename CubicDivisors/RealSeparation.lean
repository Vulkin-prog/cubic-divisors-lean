module

public import CubicDivisors.FourierDecay
public import CubicDivisors.SeparationTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 6.1 for real phases and Fourier transforms -/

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

abbrev half := Set.Icc (1/2 : ℝ) 1

theorem half_band : band (fun x : half ↦ (x:ℝ)) := by
  intro x
  have hx : 0 ≤ (x:ℝ) := le_trans (by norm_num) x.property.1
  rw [abs_of_nonneg hx]
  exact ⟨x.property.1,x.property.2⟩

/-- Both assertions of Lemma 6.1. The proof of the first also admits any
ordinate of absolute value at most one (`wave_cost`). For the second,
`rapid` works on both signs of the two half intervals. -/
theorem lemma_6_1 :
    (∃ C : ℝ, 1 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      Cost (fun (x : Set.Icc (-R) R) (y : half) ↦ wave (x.val * y.val)) (C*√R)) ∧
    (∀ Φ : ℝ → ℂ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, 1 ≤ C ∧ ∀ σ : ℝ,
      Cost (fun x y : half ↦ 𝓕 Φ (σ*x.val*y.val)) (C*(1+|σ|)^(-A))) := by
  constructor
  · refine ⟨max 1 gaussianRate,le_max_left ..,fun R hR ↦ ?_⟩
    exact (wave_cost _ _ hR (fun x ↦ abs_le.mpr x.property)
      (fun y ↦ (half_band y).2)).mono
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))
  · intro Φ hf hs A _
    obtain ⟨C,hC,h⟩ := rapid hf hs A
    exact ⟨C,hC,h _ _ half_band half_band⟩

end Separation

end
end
end Cubics
