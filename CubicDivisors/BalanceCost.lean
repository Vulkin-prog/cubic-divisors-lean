module

public import CubicDivisors.Allocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform upper charge for the net contribution of a list -/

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

theorem available_sub (h : 3/4 < span (Mass.point Z v)) (P : Finset ℕ) :
    available Z P v ⊆ pool Z P := by
  intro p hp
  have hh := mem_filter.mp hp
  exact mem_pool.mpr ⟨(mem_fresh.mp hh.1).1,hh.2.2.le.trans (roof_le h)⟩

theorem full_cost (h : Feasible Z P Y) (hr : 3/4 < span (Mass.point Z v)) :
    ∑ p ∈ available Z P v, mass Z p ≤ Y - spent Z P := by
  apply le_trans (b := reserve Z P)
  · exact sum_le_sum_of_subset_of_nonneg (available_sub hr _) fun p _ _ => nonneg h.hz p
  linarith [reserve_le h]

theorem partial_cost (h : Feasible Z P Y) (hr : 3/4 < span (Mass.point Z v))
    (hq : q ∈ pool Z P) (hi : ∃ i, v i = q) :
    ∑ p ∈ available Z P v, mass Z p ≤ Y - spent Z P - mass Z q := by
  have hh : q ∉ available Z P v := by
    intro he
    obtain ⟨i,rfl⟩ := hi
    exact (mem_fresh.mp (mem_filter.mp he).1).2 i rfl
  have hs : insert q (available Z P v) ⊆ pool Z P :=
    insert_subset hq (available_sub hr _)
  have he : ∑ p ∈ insert q (available Z P v), mass Z p ≤ reserve Z P :=
    sum_le_sum_of_subset_of_nonneg hs fun p _ _ => nonneg h.hz p
  rw [sum_insert hh] at he
  linarith [reserve_le h]

theorem balance_cost (h : Feasible Z P Y) (hv : u ≤ spent Z P)
    (hcost : ∑ p ∈ available Z P v, mass Z p ≤ Y - spent Z P - (span (Mass.point Z v) - u))
    (hw : 0 ≤ weight Z univ v * G (Mass.point Z v)) (hu : weight Z univ v * G (Mass.point Z v) ≤ R) :
    balance Z P G v ≤ max (Y-1) 0 * (R * (max 0 (2+u-spent Z P)/2)) := by
  let T := spent Z P
  have hg : (∑ p ∈ available Z P v, mass Z p) - (1 - span (Mass.point Z v)) ≤
      max (Y-1) 0 * (max 0 (2+u-spent Z P)/2) := by
    by_cases hy : 1 < Y
    · have he := (div_le_iff₀ (by linarith : 0 < Y-1)).mp (budget T u Y hv h.cap hy)
      rw [max_eq_left (by linarith : 0 ≤ Y-1)]
      unfold T at he;linarith
    · rw [max_eq_right (by linarith : Y-1 ≤ 0),zero_mul]
      linarith
  apply (mul_le_mul_of_nonneg_left hg hw).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)

theorem balance_zero (P : Finset ℕ) (h : G (Mass.point Z v) = 0) : balance Z P G v = 0 :=
  by rw [balance,h,mul_zero,zero_mul]

end Charge

end
end
end Cubics
