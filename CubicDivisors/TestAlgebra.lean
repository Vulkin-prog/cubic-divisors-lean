module

public import CubicDivisors.SeparationTest
public import CubicDivisors.EqualityMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Closure properties for tests on arbitrary paired observations -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Separation
open MeasureTheory
open scoped Topology

open scoped ComplexConjugate

variable {ι X Y : Type*} {S : Finset ι} {x : ι → X} {y : ι → Y}
variable {u v : ι → ℂ} {B C : ℝ} {k q : ℕ}

theorem Test.mono (ht : Test S x y u B) (h : B ≤ C) : Test S x y u C :=
  fun _ _ hf hg => (ht _ _ hf hg).trans h

theorem Test.swap (ht : Test S x y u B) : Test S y x u B := by
  intro f g hf hg
  simpa only [mul_comm (g _) (f _)] using ht g f hg hf

theorem Test.congr (ht : Test S x y u B) (he : ∀ i ∈ S, u i = v i) : Test S x y v B := by
  intro f g hf hg
  refine le_trans (le_of_eq (congrArg norm ?_)) (ht f g hf hg)
  exact sum_congr rfl fun i hi => by rw [he i hi]

theorem Test.add (ht : Test S x y u B) (hv : Test S x y v C) :
    Test S x y (fun i => u i + v i) (B+C) := by
  intro f g hf hg
  simp only [add_mul,sum_add_distrib]
  exact (norm_add_le ..).trans (add_le_add (ht f g hf hg) (hv f g hf hg))

theorem Test.sub (ht : Test S x y u B) (hv : Test S x y v C) :
    Test S x y (fun i => u i - v i) (B+C) := by
  intro f g hf hg
  simp only [sub_mul,sum_sub_distrib]
  exact (norm_sub_le ..).trans (add_le_add (ht f g hf hg) (hv f g hf hg))

theorem Test.weigh (ht : Test S x y u B) (a : X → ℂ) (b : Y → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    Test S x y (fun i => u i * (a (x i) * b (y i))) B := by
  intro f g hf hg
  have he := ht (fun i => f i*a i) (fun i => g i*b i)
    (fun i => by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (hf i)).trans (ha i))
    (fun i => by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans (hb i))
  refine le_trans (le_of_eq (congrArg norm ?_)) he
  exact sum_congr rfl fun i _ => by ring

theorem Test.only_left_right (ht : Test S x y u B) (a : X → Prop) (b : Y → Prop) :
    Test S x y (fun i => if a (x i) ∧ b (y i) then u i else 0) B := by
  refine (ht.weigh (fun i => if a i then 1 else 0) (fun i => if b i then 1 else 0)
    (by intro i;split <;> simp) (by intro i;split <;> simp)).congr ?_
  intro i _
  split_ifs <;> simp_all

end Separation

end
end
end Cubics
