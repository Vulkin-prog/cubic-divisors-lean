module

public import CubicDivisors.PairedDiscrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Passing from the complex pairing to a supremum in every row -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

variable {H P X K δ C D : ℝ}

open Cubics.Expansion Cubics.Summation
open scoped Polynomial ComplexConjugate

variable {F : ℤ[X]} {i : Triple} {m d z : ℕ} {M ε : ℝ} {α β : ℕ → ℕ → ℂ}
variable {u : Triple → ℂ} {A : ℕ × ℕ → ℝ} {l t : ℕ × ℕ → ℕ}

variable {I J : ℕ × ℕ → Span}

theorem sum_suprema {ι Ω : Type*} [Nonempty Ω] (S : Finset ι) (G : ι → Ω → ℝ)
    (ht : ∀ a : ι → Ω, ∑ i ∈ S, G i (a i) ≤ K) :
    ∑ i ∈ S, ⨆ z, G i z ≤ K := by
  induction S using Finset.induction_on generalizing K with
  | empty => exact (by simpa using ht (fun _ => Classical.arbitrary Ω))
  | @insert i S hi ih =>
    rw [sum_insert hi,← le_sub_iff_add_le]
    refine ciSup_le fun z => ?_
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    refine ih fun a => ?_
    have he := ht (Function.update a i z)
    rw [sum_insert hi,Function.update_self,add_comm] at he
    rw [le_sub_iff_add_le]
    convert he using 2
    exact sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (show j ≠ i by rintro rfl;exact hi hj)]

theorem nested_suprema {ι κ Ω : Type*} [Nonempty Ω] (S : Finset ι) (T : ι → Finset κ)
    (G : ι → κ → Ω → ℝ) (ht : ∀ a : ι × κ → Ω,
      ∑ i ∈ S, ∑ j ∈ T i, G i j (a (i,j)) ≤ K) :
    ∑ i ∈ S, ∑ j ∈ T i, ⨆ z, G i j z ≤ K := by
  let R := S.biUnion fun i => (T i).image fun j => (i,j)
  have he (f : ι × κ → ℝ) :
      ∑ i ∈ S, ∑ j ∈ T i, f (i,j) = ∑ p ∈ R, f p := by
    unfold R
    rw [sum_biUnion]
    · refine sum_congr rfl fun i _ => ?_
      rw [sum_image (by intro a _ b _ he;exact congrArg Prod.snd he)]
    · intro a _ b _ hn
      refine disjoint_left.mpr fun p hp hp' => ?_
      obtain ⟨_,_,h⟩ := mem_image.mp hp
      obtain ⟨_,_,h'⟩ := mem_image.mp hp'
      exact hn (congrArg Prod.fst (h.trans h'.symm))
  rw [he (fun p => ⨆ z, G p.1 p.2 z)]
  refine sum_suprema R (fun p => G p.1 p.2) fun a => ?_
  rw [← he (fun p => G p.1 p.2 (a p))]
  exact ht a

def align (z : ℂ) := (‖z‖:ℂ)/z

theorem align_le (z : ℂ) : ‖align z‖ ≤ 1 := by
  rw [align,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact div_le_one_of_le₀ le_rfl (norm_nonneg _)

theorem align_mul (z : ℂ) : align z * z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  exact div_mul_cancel₀ _ hz

end Interval

end
end
end Cubics
