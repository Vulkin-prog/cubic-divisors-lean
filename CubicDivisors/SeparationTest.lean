module

public import CubicDivisors.SeparationCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Testing a certificate against any finite weighted sum -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Separation
open MeasureTheory
open scoped Topology

variable {X Y ι : Type*} {A B : ℝ} {F : X → Y → ℂ}

/-- Test on normalized weights. The paired sampling maps may repeat their values. -/
def Test (s : Finset ι) (x : ι → X) (y : ι → Y) (w : ι → ℂ) (B : ℝ) : Prop :=
  ∀ (f : X → ℂ) (g : Y → ℂ), (∀ i, ‖f i‖ ≤ 1) → (∀ j, ‖g j‖ ≤ 1) →
    ‖∑ i ∈ s, w i * (f (x i) * g (y i))‖ ≤ B

variable {s : Finset ι} {x : ι → X} {y : ι → Y} {w : ι → ℂ}

theorem scale_one {Z : Type*} {a : ℝ} {f : Z → ℂ}
    (hu : ∀ i, ‖f i‖ ≤ a) : ∃ f' : Z → ℂ, (∀ i, ‖f' i‖ ≤ 1) ∧ ∀ i, f i = a * f' i := by
  by_cases ha : 0 < a
  · have h : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    refine ⟨fun i ↦ f i / a, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
      exact div_le_one_of_le₀ (hu i) ha.le
    · field_simp
  · exact ⟨fun _ ↦ 0, by simp, fun i ↦ by
      have hh := norm_le_zero_iff.mp ((hu i).trans (not_lt.mp ha))
      simp [hh]⟩

theorem Test.tensor (ht : Test s x y w B) {a b : ℝ}
    (f : X → ℂ) (g : Y → ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ i, ‖f i‖ ≤ a) (hg : ∀ j, ‖g j‖ ≤ b) :
    ‖∑ i ∈ s, w i * (f (x i) * g (y i))‖ ≤ a*b*B := by
  obtain ⟨f',hf',ef⟩ := scale_one hf
  obtain ⟨g',hg',eg⟩ := scale_one hg
  have he (i : ι) : w i * (f (x i) * g (y i)) =
      (a:ℂ)*b * (w i * (f' (x i) * g' (y i))) := by rw [ef,eg]; ring
  simp only [he, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (ht f' g' hf' hg') (mul_nonneg ha hb)

theorem Cost.test (h : Cost F A) (ht : Test s x y w B) (hB : 0 ≤ B) :
    ‖∑ i ∈ s, w i * F (x i) (y i)‖ ≤ A*B := by
  induction h with
  | tensor f g a b ha hb hf hg => exact ht.tensor f g ha hb hf hg
  | integral G K h hK hG ih =>
    have hint (i : ι) (_ : i ∈ s) :
        Integrable fun u ↦ w i * G u (x i) (y i) := (hG _ _).const_mul _
    simp only [← integral_const_mul]
    rw [← integral_finsetSum s hint, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (hK.mul_const B) (Filter.Eventually.of_forall ih)
  | mono h hle ih => exact ih.trans (mul_le_mul_of_nonneg_right hle hB)

end Separation

end
end
end Cubics
