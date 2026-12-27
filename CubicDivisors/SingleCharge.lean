module

public import CubicDivisors.BalanceCost
public import CubicDivisors.RowTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paying for a single large prime -/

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

theorem solo_balance (h : Feasible Z P Y) (hp : p ∈ P) (hr : strand (mass Z p)) :
    balance Z P solo (fun _ => p) ≤
      max (Y-1) 0 * first (spent Z P) (mass Z p) := by
  have hn := nonneg h.hz p
  have hsp := mass_spent h.hz (mem_heavy.mpr ⟨hp,by linarith [hr.1]⟩)
  have he : solo (Mass.point Z (fun _ => p)) = alpha (mass Z p) := ite_eq_left hr
  have hs : span (Mass.point Z (fun _ : Fin 1 => p)) = mass Z p := span_one _
  apply le_trans (balance_cost (v := fun _ => p) (G:=solo) (R:=mass Z p * (8/(2+mass Z p)^2))
    h hsp ?_ ?_ ?_)
  · unfold first;exact le_of_eq (by ring)
  · have hh := hr.1
    rw [← hs] at hh
    rw [hs,sub_self,sub_zero]
    exact full_cost h hh
  · rw [weight_one,he]
    exact mul_nonneg hn (alpha_pos hr).le
  · rw [weight_one,he]
    exact mul_le_mul_of_nonneg_left (alpha_le hn) hn

theorem single_charge (h : Feasible Z P Y) :
    gain Z P solo ≤ max (Y-1) 0 * ∑ p ∈ singles Z P, first (spent Z P) (mass Z p) := by
  rw [gain,picks_one,singles,slice,mul_sum,sum_filter]
  refine sum_le_sum fun p hp => ?_
  split
  next he => exact solo_balance h hp he
  next he =>
    exact le_of_eq (balance_zero P (G:=solo) (ite_eq_right he))

end Charge

end
end
end Cubics
