module

public import CubicDivisors.FreshSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining the simplex and extra region before taking a lower bound -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mass

open PolynomialVisits Cubics.Summation Cubics.PrimeAverage Filter
open scoped Topology Polynomial

variable {F : ℤ[X]} {X Y Z H M R T B C K a b r s t x y ε : ℝ}
variable {p q n m d k j : ℕ}

open MeasureTheory Mesh
variable {P A B' D : Finset ℕ} {v u : Fin k → ℕ} {G J : (Fin k → ℝ) → ℝ}
variable {z : Fin k → ℝ} {w : (Fin k → ℕ) → ℝ}

def span (z : Fin k → ℝ) := ∑ i, z i
def roof (r : ℝ) := min ((6-5*r)/9) ((16-17*r)/12)
def marginal (G : (Fin k → ℝ) → ℝ) (x : Fin (k+1) → ℝ) :=
  if 0 < x 0 ∧ x 0 < roof (span (Fin.tail x)) then G (Fin.tail x) else 0
def subtraction (G : (Fin k → ℝ) → ℝ) (z : Fin k → ℝ) := G z * (1 - span z)
def available (Z : ℝ) (P : Finset ℕ) (v : Fin k → ℕ) :=
  (fresh P v).filter fun p => 0 < mass Z p ∧ mass Z p < roof (span (point Z v))
def balance (Z : ℝ) (P : Finset ℕ) (G : (Fin k → ℝ) → ℝ) (v : Fin k → ℕ) :=
  weight Z univ v * G (point Z v) *
    ((∑ p ∈ available Z P v, mass Z p) - (1 - span (point Z v)))
def gain (Z : ℝ) (P : Finset ℕ) (G : (Fin k → ℝ) → ℝ) :=
  ∑ v ∈ picks _ P, balance Z P G v

theorem point_tail (Z : ℝ) (v : Fin k → ℕ) (p : ℕ) :
    Fin.tail (point Z (Fin.cons p v : Fin (k+1) → ℕ)) = point Z v := by
  ext i; simp [Fin.tail,point]

theorem draw_marginal (Z : ℝ) (P : Finset ℕ) (G : (Fin k → ℝ) → ℝ) :
    draw Z P (marginal G) =
      ∑ v ∈ picks _ P, weight Z univ v * G (point Z v) *
        ∑ p ∈ available Z P v, mass Z p := by
  rw [draw,split_picks]
  refine sum_congr rfl fun v _ => ?_
  rw [available,mul_sum,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [marginal,point_tail,weight,Fin.prod_univ_succ]
  simp only [point, Fin.cons_zero, Fin.cons_succ, weight]
  split <;> ring

theorem gain_eq (Z : ℝ) (P : Finset ℕ) (G : (Fin k → ℝ) → ℝ) :
    gain Z P G = draw Z P (marginal G) - draw Z P (subtraction G) := by
  rw [draw_marginal,draw,gain,← sum_sub_distrib]
  exact sum_congr rfl fun v _ => by rw [balance,subtraction];ring

theorem gain_mean (F : ℤ[X]) (X Z : ℝ) (G : (Fin k → ℝ) → ℝ) :
    average X (fun n => gain Z (small Z (value F n)) G) =
      nu F X Z (marginal G) - nu F X Z (subtraction G) := by
  simp only [gain_eq,nu_draw,average_sub]

theorem roof_le (hr : 3/4 < r) : roof r ≤ 1/4 :=
  (min_le_left ..).trans (by linarith)

theorem roof_pos (hr : r < 4/5) : 0 < roof r :=
  lt_min (by linarith) (by linarith)

end Mass

end
end
end Cubics
