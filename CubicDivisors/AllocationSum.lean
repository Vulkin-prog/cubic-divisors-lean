module

public import CubicDivisors.PairCharges
public import CubicDivisors.SingleCharge
public import CubicDivisors.DensityReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the pair contributions without charging a repeated prime -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Charge

open Cubics.Mass
open Filter MeasureTheory
open scoped Topology
variable {Z Y T R x y a b r s u t c X C : ℝ} {P Q : Finset ℕ}
variable {p q m k : ℕ} {v : Fin k → ℕ} {G : (Fin k → ℝ) → ℝ}

theorem sparse_le {w : ℕ → ℝ} (h : ∀ p ∈ P, 0 ≤ w p)
    (Q : Finset ℕ) (g : ℕ → ℝ) (hh : ∀ p ∈ Q, g p ≠ 0 → p ∈ P ∧ g p ≤ w p) :
    ∑ p ∈ Q, g p ≤ ∑ p ∈ P, w p := by
  let A := Q.filter fun p => g p ≠ 0
  have he : ∑ p ∈ Q, g p = ∑ p ∈ A, g p := by
    rw [show A = Q.filter (fun p => g p ≠ 0) from rfl,sum_filter]
    exact sum_congr rfl fun p _ => by split <;> simp_all only [not_not]
  have ha (p : ℕ) (hp : p ∈ A) := hh p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  rw [he]
  apply (sum_le_sum (fun p hp => (ha p hp).2)).trans
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => (ha p hp).1) fun p hp _ =>
    h p hp

theorem sparse_pairs (Z : ℝ) (P A B : Finset ℕ) (G : (Fin 2 → ℝ) → ℝ)
    (cost : ℕ → ℕ → ℝ) (hc : ∀ p ∈ A, ∀ q ∈ B, 0 ≤ cost p q)
    (hh : ∀ p ∈ P, ∀ q ∈ P, G (Mass.point Z ![p,q]) ≠ 0 →
      p ∈ A ∧ q ∈ B ∧ balance Z P G ![p,q] ≤ cost p q) :
    gain Z P G ≤ ∑ p ∈ A, ∑ q ∈ B, cost p q := by
  rw [gain,picks_two]
  apply sparse_le (fun p hp => sum_nonneg (hc p hp))
  intro p hp h
  have hpa : p ∈ A := by
    by_contra ht
    apply h
    refine sum_eq_zero fun q hq => balance_zero P ?_
    by_contra he
    exact ht (hh p hp q (mem_erase.mp hq).2 he).1
  refine ⟨hpa,sparse_le (fun q hq => hc _ hpa q hq) _ _ ?_⟩
  intro q hq hg
  exact (hh _ hp _ (mem_erase.mp hq).2 (fun e => hg (balance_zero P e))).2

theorem pair_charge (h : Feasible Z P Y) :
    gain Z P splitPair ≤ max (Y-1) 0 *
      ∑ p ∈ lefts Z P, ∑ q ∈ rights Z P, middle (spent Z P) (mass Z p) (mass Z q) := by
  simp only [mul_sum]
  apply sparse_pairs
  · intro p _ q _
    have := nonneg h.hz p
    have := nonneg h.hz q
    unfold middle;positivity
  intro p hp q hq he
  have hr : splitRange (mass Z p) (mass Z q) := by
    by_contra hh
    exact he (ite_eq_right hh)
  exact ⟨mem_slice.mpr ⟨hp,hr.1,hr.2.1⟩,mem_slice.mpr ⟨hq,hr.2.2.1,hr.2.2.2.1⟩,
    split_balance h hp hq hr⟩

theorem mixed_charge (h : Feasible Z P Y) :
    gain Z P mixedPair ≤ max (Y-1) 0 *
      ∑ p ∈ tops Z P, lastCoef (spent Z P) (mass Z p) * reserve Z P := by
  simp only [reserve,mul_sum]
  apply sparse_pairs
  · intro p _ q _
    have := nonneg h.hz p
    have := nonneg h.hz q
    unfold lastCoef;positivity
  intro p hp q hq he
  have hr : mixedRange (mass Z p) (mass Z q) := by
    by_contra hh
    exact he (ite_eq_right hh)
  exact ⟨mem_slice.mpr ⟨hp,hr.1,hr.2.1⟩,mem_pool.mpr ⟨hq,hr.2.2.2.1.le⟩,
    mixed_balance h hp hq hr⟩

theorem net_charge (h : Feasible Z P Y) :
    gain Z P solo + gain Z P splitPair + gain Z P mixedPair ≤ max (Y-1) 0 := by
  apply (add_le_add (add_le_add (single_charge h) (pair_charge h)) (mixed_charge h)).trans
  rw [← mul_add,← mul_add]
  exact mul_le_of_le_one_right (by positivity) (allocation h)

theorem surplus_bound (hz : 1 < Z) (hm : m ≠ 0) (hu : (m:ℝ) ≤ Z^3) :
    gain Z (small Z m) solo + gain Z (small Z m) splitPair +
      gain Z (small Z m) mixedPair ≤ Mass.surplus Z m := net_charge (feasible hz hm hu)

end Charge

end
end
end Cubics
