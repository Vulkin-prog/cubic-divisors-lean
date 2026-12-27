module

public import CubicDivisors.SelectionBalance
public import CubicDivisors.LargestFactor
public import CubicDivisors.Seed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Disjoint ranges for charging the mass above a quarter -/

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

def pool (Z : ℝ) (P : Finset ℕ) := P.filter fun p => mass Z p ≤ 1/4
def heavy (Z : ℝ) (P : Finset ℕ) := P.filter fun p => 1/4 < mass Z p
def reserve (Z : ℝ) (P : Finset ℕ) := ∑ p ∈ pool Z P, mass Z p
def spent (Z : ℝ) (P : Finset ℕ) := ∑ p ∈ heavy Z P, mass Z p

def slice (Z : ℝ) (P : Finset ℕ) (a b : ℝ) := P.filter fun p => a < mass Z p ∧ mass Z p < b
def edge := (12:ℝ)/31
def singles (Z : ℝ) (P : Finset ℕ) := slice Z P (3/4) (4/5)
def lefts (Z : ℝ) (P : Finset ℕ) := slice Z P (1/4) edge
def rights (Z : ℝ) (P : Finset ℕ) := slice Z P edge (11/20)
def tops (Z : ℝ) (P : Finset ℕ) := slice Z P (11/20) (3/4)

structure Feasible (Z : ℝ) (P : Finset ℕ) (Y : ℝ) : Prop where
  hz : 1 < Z
  cost : (∑ p ∈ P, mass Z p) ≤ Y
  cap : Y ≤ 3

theorem feasible (hz : 1 < Z) (hm : m ≠ 0) (hu : (m:ℝ) ≤ Z^3) :
    Feasible Z (small Z m) (supply Z m) :=
  ⟨hz, distinct_le hz hm, supply_le hz hm hu⟩

theorem nonneg (hz : 1 < Z) (p : ℕ) : 0 ≤ mass Z p :=
  div_nonneg (log_natCast_nonneg _) (log_pos hz).le

theorem reserve_le (h : Feasible Z P Y) : reserve Z P + spent Z P ≤ Y := by
  have he : heavy Z P = P.filter fun p => ¬ mass Z p ≤ 1/4 := by ext;simp [heavy]
  rw [reserve,spent,he,pool,sum_filter_add_sum_filter_not]
  exact h.cost

theorem mem_slice : p ∈ slice Z P a b ↔ p ∈ P ∧ a < mass Z p ∧ mass Z p < b := mem_filter

theorem mem_pool : p ∈ pool Z P ↔ p ∈ P ∧ mass Z p ≤ 1/4 := mem_filter

theorem mem_heavy : p ∈ heavy Z P ↔ p ∈ P ∧ 1/4 < mass Z p := mem_filter

theorem mass_spent (hz : 1 < Z) (hp : p ∈ heavy Z P) : mass Z p ≤ spent Z P :=
  single_le_sum (f:=mass Z) (fun q _ => nonneg hz q) hp

theorem both_spent (hz : 1 < Z) (hp : p ∈ heavy Z P) (hq : q ∈ heavy Z P) (hne : p ≠ q) :
    mass Z p + mass Z q ≤ spent Z P := by
  rw [spent,← add_sum_erase _ _ hp]
  exact add_le_add_right (single_le_sum (f:=mass Z) (fun i _ => nonneg hz i)
    (mem_erase.mpr ⟨hne.symm,hq⟩)) _

theorem split_spent (hz : 1 < Z) (P : Finset ℕ) :
    (singles Z P).sum (mass Z) +
      ((lefts Z P).sum (mass Z) + (rights Z P).sum (mass Z)) +
      (tops Z P).sum (mass Z) ≤ spent Z P := by
  simp only [singles,lefts,rights,tops,spent,heavy,slice,sum_filter]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have hp := nonneg hz p
  have hlo : 1/4 < edge := by unfold edge;norm_num
  have hhi : edge < 11/20 := by unfold edge;norm_num
  split_ifs <;> linarith

theorem allocation (h : Feasible Z P Y) :
    (∑ p ∈ singles Z P, first (spent Z P) (mass Z p)) +
      (∑ p ∈ lefts Z P, ∑ q ∈ rights Z P, middle (spent Z P) (mass Z p) (mass Z q)) +
      (∑ p ∈ tops Z P, lastCoef (spent Z P) (mass Z p) * reserve Z P) ≤ 1 := by
  have hn := nonneg h.hz
  by_cases ht : 0 < spent Z P
  · exact coverage _ _ _ _ _ _ _ hn ht (sum_nonneg fun _ _ => hn _)
      (by linarith [reserve_le h,h.cap]) (split_spent h.hz P)
  have he (a b : ℝ) (ha : 1/4 ≤ a) : slice Z P a b = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    have hh := mem_slice.mp hp
    have hu := ha.trans_lt hh.2.1
    exact ht ((by linarith : 0 < mass Z p).trans_le
      (mass_spent h.hz (mem_heavy.mpr ⟨hh.1,hu⟩)))
  rw [singles,lefts,tops,he _ _ (by norm_num),he _ _ le_rfl,he _ _ (by norm_num)]
  simp

end Charge

end
end
end Cubics
