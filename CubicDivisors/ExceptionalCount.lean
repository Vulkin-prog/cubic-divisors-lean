module

public import CubicDivisors.LinearDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting all pairs accounted for by a linear equation -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

theorem row_count (S : Finset ℕ) (T : Finset (ℕ × ℕ)) (R : ℕ → ℕ → Prop)
    [∀ x, DecidablePred (R x)]
    (hp : ∀ p ∈ T, (p.1 ∈ S ∧ p.2 ∈ S) ∧ R p.1 p.2)
    (hr : ∀ x ∈ S, ((S.filter (R x)).card:ℝ) ≤ t) :
    (T.card:ℝ) ≤ S.card*t := by
  refine count_fibres T S Prod.fst (fun _ h ↦ (hp _ h).1.1) ?_
  intro x hx
  refine le_trans ?_ (hr x hx)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.snd
  · intro p h
    obtain ⟨hp',he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(hp p hp').1.2,he ▸ (hp p hp').2⟩
  intro p h p' h' e
  exact Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm) e

include hq hN in
theorem opp_count (hr : r ∈ eligible q N j) (B : ℤ) :
    ((oppPairs q N B j r).card:ℝ) ≤
      N * (1 + 4*(common q j:ℝ)*N/scale q N) := by
  obtain ⟨hd,hs⟩ := mem_filter.mp hr
  have hh := (Nat.mem_divisors.mp hd).1
  have h₀ := Nat.pos_of_dvd_of_pos hh hq
  have hw := scale_pos hq hN
  have hcount : ((kept q N B j).card:ℝ) ≤ N := by exact_mod_cast kept_count ..
  refine (row_count (kept q N B j) (oppPairs q N B j r) (opposite r B j)
    (fun p h ↦ ⟨mem_product.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
    (fun _ hx ↦ opposite_count hh h₀ hx)).trans ?_
  apply mul_le_mul hcount _ (by positivity) (by positivity)
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) hw]
  linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) N)]

include hq hN in
theorem exceptional_count (ht : DivisorCost q t) (B j : ℤ) :
    ((exceptional q N B j).card:ℝ) ≤
      t * (N * (1 + 4*(common q j:ℝ)*N/scale q N)) := by
  have hw := scale_pos hq hN
  have h := @card_biUnion_le _ _ _ (eligible q N j) (oppPairs q N B j)
  refine (Nat.cast_le (α:=ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun _ hr ↦ opp_count hq hN hr B)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le ..)).trans
    (ht.modulus hq)) (by positivity)

end
end
end Cubics
