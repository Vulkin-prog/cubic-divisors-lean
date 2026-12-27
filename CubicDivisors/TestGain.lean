module

public import CubicDivisors.MarginalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact cancellation of the subtracted mass -/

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

def height (r : ℝ) := min ((4*r-3)/9) ((4-5*r)/12)
def result (G : (Fin k → ℝ) → ℝ) (z : Fin k → ℝ) := G z * height (span z)
def reward (G : (Fin k → ℝ) → ℝ) := ∫ z, result G z
def meanGain (F : ℤ[X]) (C : ℝ) (G : (Fin k → ℝ) → ℝ) (X : ℝ) :=
  average X (fun n => gain (C*X) (small (C*X) (value F n)) G)

theorem height_eq (r : ℝ) : height r = roof r - (1-r) := by
  rw [height,roof,← min_sub_sub_right]
  congr 1 <;> ring

theorem result_eq (G : (Fin k → ℝ) → ℝ) :
    result G = fun z => G z * roof (span z) - subtraction G z := by
  ext z;rw [result,height_eq,subtraction,mul_sub]

theorem Test.integrable_result (h : Test G) : Integrable (result G) := by
  rw [result_eq]
  exact h.marginal_formula.1.sub h.sub_integrable

theorem Test.reward_eq (h : Test G) :
    reward G = (∫ w, marginal G w) - ∫ z, subtraction G z := by
  rw [reward,result_eq,integral_sub h.marginal_formula.1 h.sub_integrable,
    h.marginal_formula.2]

theorem Test.lower_gain (h : Test G) (hf : Cubic F) (hc : 1 ≤ C) :
    Lower (meanGain F C G) (reward G) := by
  rw [h.reward_eq]
  apply ((h.marginal_estimate hf hc).sub_limit (h.sub_limit hf hc)).mono
  exact Eventually.of_forall fun X => (gain_mean F X (C*X) G).symm.le

end Charge

end
end
end Cubics
