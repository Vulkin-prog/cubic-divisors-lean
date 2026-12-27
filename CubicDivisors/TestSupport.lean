module

public import CubicDivisors.RowTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Support, continuity and the admissible region for the extra prime -/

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

open Cubics.Mesh Cubics.Summation
open scoped Polynomial
variable {F : ℤ[X]} {z : Fin k → ℝ} {w : Fin (k+1) → ℝ}

structure Test (G : (Fin k → ℝ) → ℝ) : Prop where
  bound : ∀ z, 0 ≤ G z ∧ G z ≤ 10
  support : ∀ z, G z ≠ 0 → strand (span z) ∧ z ∈ closed (Fin k)
  positive : ∀ z, G z ≠ 0 → ContinuousAt G z
  regular : ∀ᵐ z ∂volume, ContinuousAt G z

theorem span_cont : Continuous (span (k:=k)) := by unfold span; fun_prop

theorem tail_cont : Continuous (Fin.tail : (Fin (k+1) → ℝ) → Fin k → ℝ) :=
  continuous_pi fun i => continuous_apply i.succ

theorem roof_cont : Continuous roof := by unfold roof;fun_prop

theorem roof_open : IsOpen {w : Fin (k+1) → ℝ |
    0 < w 0 ∧ w 0 < roof (span (Fin.tail w))} :=
  (isOpen_lt continuous_const (continuous_apply _)).inter
    (isOpen_lt (continuous_apply _) (roof_cont.comp (span_cont.comp tail_cont)))

theorem marginal_nonzero (hw : marginal G w ≠ 0) :
    (0 < w 0 ∧ w 0 < roof (span (Fin.tail w))) ∧ G (Fin.tail w) ≠ 0 := by
  unfold marginal at hw
  split at hw
  next h => exact ⟨h,hw⟩
  next => contradiction

theorem tail_sum (w : Fin (k+1) → ℝ) : rest 0 w = span (Fin.tail w) := by
  apply add_left_cancel (a := w 0)
  rw [rest,add_sum_erase _ _ (mem_univ _),Fin.sum_univ_succ];rfl

theorem marginal_admissible (hw : marginal G w ≠ 0) : admissible w := by
  refine Or.inr ⟨0,?_⟩
  have hh := (marginal_nonzero hw).1.2
  rw [roof,lt_min_iff] at hh
  rw [tail_sum]
  constructor <;> linarith

theorem Test.marginal_positive (h : Test G) (hw : marginal G w ≠ 0) :
    ContinuousAt (marginal G) w := by
  have hh := marginal_nonzero hw
  apply ((h.positive _ hh.2).comp (tail_cont.continuousAt (x:=w))).congr
  filter_upwards [roof_open.mem_nhds hh.1] with x hx
  exact (ite_eq_left hx).symm

theorem Test.marginal_support (h : Test G) (hw : marginal G w ≠ 0) :
    w ∈ closed (Fin (k+1)) := by
  obtain ⟨⟨hl,hu⟩,hh⟩ := marginal_nonzero hw
  obtain ⟨hr,hs,ht⟩ := h.support _ hh
  constructor
  · intro i
    exact Fin.cases hl.le (fun j => hs j) i
  · intro i
    have hu' := hu.trans_le (roof_le hr.1)
    exact Fin.cases (by change w 0 ≤ 1;linarith) (fun j => ht j) i

theorem Test.marginal_bound (h : Test G) (w : Fin (k+1) → ℝ) :
    0 ≤ marginal G w ∧ marginal G w ≤ 10 := by
  unfold marginal;split
  · exact h.bound _
  · norm_num

end Charge

end
end
end Cubics
