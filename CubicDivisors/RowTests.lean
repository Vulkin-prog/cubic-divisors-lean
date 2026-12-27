module

public import CubicDivisors.Allocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial minorants and the three tests of Section 2 -/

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

def strand (r : ℝ) := 3/4 < r ∧ r < 4/5
def splitRange (x y : ℝ) := 1/4 < x ∧ x < edge ∧ edge < y ∧ y < 11/20 ∧ strand (x+y)
def mixedRange (x y : ℝ) := 11/20 < x ∧ x < 3/4 ∧ 0 < y ∧ y < 1/4 ∧ strand (x+y)

def alpha (r : ℝ) := 8 * (3*(111/40) - 2*(2+r)) / (111/40)^3
def beta (r : ℝ) := 54 * (4*(111/40) - 3*(2+r)) / (111/40)^4
def gamma (x : ℝ) := 108 * (4*(113/20) - 3*(5+x)) / (113/20)^4

def solo (z : Fin 1 → ℝ) := if strand (z 0) then alpha (z 0) else 0
def splitPair (z : Fin 2 → ℝ) :=
  if splitRange (z 0) (z 1) then beta (z 0+z 1) else 0
def mixedPair (z : Fin 2 → ℝ) :=
  if mixedRange (z 0) (z 1) then gamma (z 0) else 0

theorem alpha_pos (hr : strand r) : 0 < alpha r := by
  unfold alpha;exact div_pos (by linarith [hr.2]) (by norm_num)

theorem beta_pos (hr : strand r) : 0 < beta r := by
  unfold beta;exact div_pos (by linarith [hr.2]) (by norm_num)

theorem gamma_pos (hx : x < 3/4) : 0 < gamma x := by
  unfold gamma;exact div_pos (by linarith) (by norm_num)

theorem quadratic (ha : 0 < a) (hx : 0 < x) (hb : 0 ≤ b) :
    b * (3*a-2*x) / a^3 ≤ b/x^2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_nonneg hb (mul_nonneg (sq_nonneg (a-x))
    (show 0 ≤ a+2*x by positivity))
  linarith only [he]

theorem cubic_minor (ha : 0 < a) (hx : 0 < x) (hb : 0 ≤ b) :
    b * (4*a-3*x) / a^4 ≤ b/x^3 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_nonneg hb (mul_nonneg (sq_nonneg (a-x))
    (show 0 ≤ a^2+2*a*x+3*x^2 by positivity))
  linarith only [he]

theorem alpha_le (hr : 0 ≤ r) : alpha r ≤ 8/(2+r)^2 :=
  quadratic (by norm_num) (by positivity) (by norm_num)

theorem beta_le (hr : 0 ≤ r) : beta r ≤ 54/(2+r)^3 :=
  cubic_minor (by norm_num) (by positivity) (by norm_num)

theorem gamma_le (hx : 0 ≤ x) : gamma x ≤ 108/(5+x)^3 :=
  cubic_minor (by norm_num) (by positivity) (by norm_num)

theorem span_one (z : Fin 1 → ℝ) : span z = z 0 := by simp [span]
theorem span_two (z : Fin 2 → ℝ) : span z = z 0 + z 1 := by simp [span,Fin.sum_univ_two]

theorem weight_one (Z : ℝ) (p : ℕ) :
    weight Z univ (fun _ : Fin 1 => p) = mass Z p := by simp [weight]

theorem weight_two (Z : ℝ) (p q : ℕ) :
    weight Z univ ![p,q] = mass Z p * mass Z q := by simp [weight,Fin.prod_univ_two]

end Charge

end
end
end Cubics
