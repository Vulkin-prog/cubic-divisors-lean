module

public import CubicDivisors.BalanceCost
public import CubicDivisors.RowTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paying for a pair of selected primes in each range -/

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

theorem split_balance (h : Feasible Z P Y) (hp : p ∈ P) (hq : q ∈ P)
    (hr : splitRange (mass Z p) (mass Z q)) :
    balance Z P splitPair ![p,q] ≤
      max (Y-1) 0 * middle (spent Z P) (mass Z p) (mass Z q) := by
  have hh := hr
  obtain ⟨hl,hu,hv,_,ht⟩ := hh
  have hn := nonneg h.hz p
  have hm := nonneg h.hz q
  have hne : p ≠ q := by rintro rfl;linarith
  have hsp := both_spent h.hz (mem_heavy.mpr ⟨hp,hl⟩)
    (mem_heavy.mpr ⟨hq,by linarith⟩) hne
  have he : splitPair (Mass.point Z ![p,q]) = beta (mass Z p + mass Z q) := ite_eq_left hr
  have hs : span (Mass.point Z ![p,q]) = mass Z p + mass Z q := span_two _
  apply le_trans (balance_cost (v := ![p,q]) (G:=splitPair)
    (R:=mass Z p * mass Z q * (54/(2+(mass Z p+mass Z q))^3)) h hsp ?_ ?_ ?_)
  · unfold middle;exact le_of_eq (by ring)
  · have hh := ht.1
    rw [← hs] at hh
    rw [hs,sub_self,sub_zero]
    exact full_cost h hh
  · rw [weight_two,he]
    exact mul_nonneg (by positivity) (beta_pos ht).le
  · rw [weight_two,he]
    exact mul_le_mul_of_nonneg_left (beta_le (by positivity)) (by positivity)

theorem mixed_balance (h : Feasible Z P Y) (hp : p ∈ P) (hq : q ∈ P)
    (hr : mixedRange (mass Z p) (mass Z q)) :
    balance Z P mixedPair ![p,q] ≤
      max (Y-1) 0 * (lastCoef (spent Z P) (mass Z p) * mass Z q) := by
  have hh := hr
  obtain ⟨hl,hu,_,hv,ht⟩ := hh
  have hn := nonneg h.hz p
  have hm := nonneg h.hz q
  have hsp := mass_spent h.hz (mem_heavy.mpr ⟨hp,by linarith⟩)
  have he : mixedPair (Mass.point Z ![p,q]) = gamma (mass Z p) := ite_eq_left hr
  have hs : span (Mass.point Z ![p,q]) = mass Z p + mass Z q := span_two _
  apply le_trans (balance_cost (v := ![p,q]) (G:=mixedPair)
    (R:=mass Z p * mass Z q * (108/(5+mass Z p)^3)) h hsp ?_ ?_ ?_)
  · unfold lastCoef;exact le_of_eq (by ring)
  · have hh := ht.1
    rw [← hs] at hh
    rw [hs,add_sub_cancel_left]
    exact partial_cost h hh (mem_pool.mpr ⟨hq,hv.le⟩) ⟨1,rfl⟩
  · rw [weight_two,he]
    exact mul_nonneg (by positivity) (gamma_pos hu).le
  · rw [weight_two,he]
    exact mul_le_mul_of_nonneg_left (gamma_le hn) (by positivity)

end Charge

end
end
end Cubics
