module

public import CubicDivisors.TriangleQuadrature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit density for a large prime divisor of a cubic value -/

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

/-- Exact rational integral for our three linear minorants. -/
def threshold : ℝ := 243952149508382720 / 606869450187875558451

theorem table_value : reward solo + reward splitPair + reward mixedPair = threshold := by
  rw [solo_value,split_value,mixed_value,threshold]
  norm_num

theorem explicit_lower : 1/2488 < threshold := by norm_num [threshold]

theorem exact_density (hf : Cubic F) (ht : 0 ≤ c) (hu : 2*c < 1) :
    (threshold-2*c)/(1-2*c) ≤ liminf (fun X => relative F X c) atTop :=
  density_from_table hf ht hu table_value.ge

/-- A simpler coefficient, strictly larger than the one in Theorem 1.1. -/
theorem improved_density (hf : Cubic F) (ht : 0 ≤ c) (hu : c < 1/4976) :
    (1/2488-2*c)/(1-2*c) < liminf (fun X => relative F X c) atTop := by
  have h : 2*c < 1 := by linarith
  apply lt_of_lt_of_le _ (exact_density hf ht h)
  exact (div_lt_div_iff_of_pos_right (by linarith : 0 < 1-2*c)).mpr
    (by linarith [explicit_lower])

/-- Theorem 1.1 in the normalization of the published version. -/
theorem theorem_1_1 (hf : Cubic F) (ht : 0 ≤ c) (hu : c < 149/744000) :
    (149/372000-2*c)/(1-2*c) ≤ liminf (fun X => relative F X c) atTop := by
  apply le_trans _ (improved_density hf ht (by linarith)).le
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem density_example (hf : Cubic F) :
    1/1859256 ≤ liminf (fun X => relative F X (1/5000)) atTop := by
  apply le_trans _ (theorem_1_1 hf (by norm_num) (by norm_num))
  norm_num

theorem improved_example (hf : Cubic F) :
    1/503689 < liminf (fun X => relative F X (1/5000)) atTop := by
  apply lt_of_lt_of_le _ (exact_density hf (by norm_num) (by norm_num))
  norm_num [threshold]

theorem improved_strict (hf : Cubic F) :
    1/518126 < liminf (fun X => relative F X (1/5000)) atTop := by
  apply lt_of_le_of_lt _ (improved_density hf (by norm_num) (by norm_num))
  norm_num

end Charge

end
end
end Cubics
