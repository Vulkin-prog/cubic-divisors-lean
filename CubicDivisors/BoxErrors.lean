module

public import CubicDivisors.ClassHits
public import CubicDivisors.MainDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the density and discrepancy terms on each box -/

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

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {U : Finset ι}
variable {A : ι → Finset ℕ} {v u : ι → ℕ} {lo hi : ι → ℝ}

open Cubics.Interval

def error (F : ℤ[X]) (X : ℝ) (m : ℕ) := ((hits F X m).card:ℝ) - X*density F m

theorem error_sum (F : ℤ[X]) (hx : 0 ≤ X) (hm : 0 < m) :
    error F X m = ∑ z ∈ res F m, (block X).error m z := by
  let _ : NeZero m := ⟨hm.ne'⟩
  simp only [error,hits_count F hx hm,Nat.cast_sum,Span.error,block_length hx,
    sum_sub_distrib,sum_const,nsmul_eq_mul,res_count,density]
  ring

theorem error_le (F : ℤ[X]) (hx : 0 ≤ X) (hm : 0 < m) :
    |error F X m| ≤ rho F m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  rw [error_sum F hx hm]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun z _ => (block X).error_le hm z)).trans_eq (by simp [res_count]))

def discrepancy (F : ℤ[X]) (X Z : ℝ) (U : Finset ι) (A : ι → Finset ℕ) :=
  ∑ v ∈ ordered U A, weight Z U v * error F X (number U v)

def observations (F : ℤ[X]) (X Z : ℝ) (U : Finset ι) (A : ι → Finset ℕ) :=
  ∑ v ∈ ordered U A, weight Z U v * ((hits F X (number U v)).card:ℝ)

theorem split_observations (F : ℤ[X]) (X : ℝ) (U : Finset ι) (ha : Permitted A Z) :
    observations F X Z U A = X*mainSum F Z U A + discrepancy F X Z U A := by
  rw [observations,mainSum,discrepancy,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun v hv => by rw [← weight_density F ha hv,error];ring

theorem split_error (F : ℤ[X]) (X Z : ℝ) (hi : i ∉ U) (A : ι → Finset ℕ) :
    discrepancy F X Z (insert i U) A =
      ∑ v ∈ ordered U A, weight Z U v *
        ∑ p ∈ A i \ U.image v, mass Z p * error F X (number U v*p) := by
  rw [discrepancy,select_insert hi]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by rw [number_update hi,weight_update hi,mul_assoc]

end Mass

end
end
end Cubics
