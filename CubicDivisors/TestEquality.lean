module

public import CubicDivisors.TestAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Selecting pairs with equal labels for no loss -/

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

theorem Test.average {α : Type*} (T : Finset α) (F : α → ι → ℂ) (hn : T.Nonempty)
    (ht : ∀ a ∈ T, Test S x y (F a) B)
    (he : ∀ i ∈ S, (T.card:ℂ)*u i = ∑ a ∈ T, F a i) :
    Test S x y u B := by
  intro f g hf hg
  apply le_of_mul_le_mul_left _ ((Nat.cast_pos (α:=ℝ)).mpr (card_pos.mpr hn))
  have hi : (T.card:ℂ) * (∑ i ∈ S, u i * (f (x i)*g (y i))) =
      ∑ a ∈ T, ∑ i ∈ S, F a i * (f (x i)*g (y i)) := by
    rw [mul_sum,sum_comm (s:=T)]
    exact sum_congr rfl fun i hi => by rw [← mul_assoc,he i hi,sum_mul]
  rw [← Complex.norm_natCast,← norm_mul,hi]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun a ha => ht a ha f g hf hg)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Complex.norm_natCast]

theorem Test.equal_mod [NeZero q] (ht : Test S x y u B) (a : X → ZMod q) (b : Y → ZMod q) :
    Test S x y (fun i => if a (x i) = b (y i) then u i else 0) B := by
  refine Test.average (univ : Finset (ZMod q))
    (fun s i => u i * (conj (phase 1 s (a (x i))) * phase 1 s (b (y i)))) univ_nonempty
    (fun s _ => ht.weigh (fun i => conj (phase 1 s (a i))) (fun i => phase 1 s (b i))
      (by intro i;rw [Complex.norm_conj,phase_norm]) (by intro i;rw [phase_norm])) ?_
  intro i _
  simp_rw [mul_comm (conj _),← phase_sub]
  rw [← mul_sum,phase_sum isUnit_one,card_univ,ZMod.card]
  split <;> simp [mul_comm]

theorem Test.equal (ht : Test S x y u B) (a : X → ℕ) (b : Y → ℕ) :
    Test S x y (fun i => if a (x i) = b (y i) then u i else 0) B := by
  let m := S.sup (a ∘ x) + S.sup (b ∘ y) + 1
  let _ : NeZero m := ⟨by unfold m;omega⟩
  apply (ht.equal_mod (fun i => (a i:ZMod m)) (fun i => (b i:ZMod m))).congr
  intro i hi
  have ha : a (x i) < m := by
    have := le_sup (f:=a ∘ x) hi
    unfold m;change a (x i) ≤ _ at this;omega
  have hb : b (y i) < m := by
    have := le_sup (f:=b ∘ y) hi
    unfold m;change b (y i) ≤ _ at this;omega
  have he : (a (x i):ZMod m) = (b (y i):ZMod m) ↔ a (x i) = b (y i) := by
    rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  simp only [he]

end Separation

end
end
end Cubics
