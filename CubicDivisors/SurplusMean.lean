module

public import CubicDivisors.TestShapes
public import CubicDivisors.AllocationSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The three simultaneous contributions to the mean -/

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

theorem surplus_mean (hf : Cubic F) (hc : 2 ≤ C) (h : ∀ᶠ X in atTop, Scaled F X C) :
    Lower (fun X => average X fun n => surplus (C*X) (value F n))
      (reward solo + reward splitPair + reward mixedPair) := by
  have hc' : 1 ≤ C := by linarith
  apply (((solo_valid.lower_gain hf hc').add (split_valid.lower_gain hf hc')).add
    (mixed_valid.lower_gain hf hc')).mono
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X hX hx
  have hz := hx.trans_le (le_mul_of_one_le_left (by linarith : 0 ≤ X) hc')
  unfold meanGain
  rw [← average_add,← average_add]
  exact average_mono fun n hn => surplus_bound hz (hX n hn).1 (hX n hn).2.1

theorem density_from_table (hf : Cubic F) (ht : 0 ≤ c) (hu : 2*c < 1)
    (ha : a ≤ reward solo + reward splitPair + reward mixedPair) :
    (a-2*c)/(1-2*c) ≤ liminf (fun X => relative F X c) atTop := by
  obtain ⟨C,hC,h⟩ := scaling hf
  exact density_reduction hf hC h ht hu ((surplus_mean hf hC h).weaken ha)

end Charge

end
end
end Cubics
