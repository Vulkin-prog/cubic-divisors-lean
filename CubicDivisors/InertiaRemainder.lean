module

public import CubicDivisors.PrimeErrors
public import PolynomialVisits.DegreeOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime powers and prime ideals of higher residue degree -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace PrimeAverage

open PolynomialVisits PolynomialVisits.IdealSums NumberField Ideal Filter
open scoped Topology nonZeroDivisors Polynomial

variable {K : Type*} [Field K] [NumberField K]
variable {p q n m k : ℕ} {I J P : Ideal (𝓞 K)}
variable {x y c C D ε : ℝ} {F : ℤ[X]}

theorem through_squares (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∑ I ∈ through K n, log (absNorm I)/(absNorm I:ℝ)^2 ≤ deg K * squareBudget := by
  rw [through_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (square_bound n) (deg_nonneg K))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h := (Nat.mem_primesLE.mp hp).2
  rw [← mul_div_assoc]
  refine le_trans ?_ (div_le_div_of_nonneg_right (fiber_total K h) (sq_nonneg _))
  rw [sum_div]
  refine sum_le_sum fun I hi => div_le_div_of_nonneg_left (log_natCast_nonneg _) ?_ ?_
  · have := h.pos;positivity
  · exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (prime_le_norm h hi)) _

theorem degree_error (K : Type*) [Field K] [NumberField K] (hp : p.Prime) :
    |(degreeOne K p:ℝ) * (log p / p) - L absNorm (overPrime K p)| ≤
      deg K * (log p/(p:ℝ)^2) := by
  have he : (degreeOne K p:ℝ) * (log p / p) =
      ∑ I ∈ overPrime K p, if I.inertiaDeg ℤ = 1 then log p / (p:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul];rfl
  rw [he,L,← sum_sub_distrib,← mul_div_assoc]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans
    (by simpa only [sum_div] using
      div_le_div_of_nonneg_right (fiber_total K hp) (sq_nonneg (p:ℝ))))
  intro I hi
  split_ifs with h
  · rw [w,overPrime_norm hi,h,pow_one,div_eq_mul_inv,sub_self,abs_zero]
    exact div_nonneg (log_natCast_nonneg _) (sq_nonneg _)
  · have ht := inertia_pos hi
    have hu : p^2 ≤ absNorm I := by
      rw [overPrime_norm hi]
      exact pow_le_pow_right₀ (show 1 ≤ p from hp.pos) (by omega)
    rw [zero_sub,abs_neg,w,← div_eq_mul_inv,abs_of_nonneg
      (div_nonneg (log_natCast_nonneg _) (by positivity))]
    have := hp.pos
    exact div_le_div_of_nonneg_left (log_natCast_nonneg _) (by positivity) (by exact_mod_cast hu)

def sumLog (f : ℕ → ℕ) (n : ℕ) := ∑ p ∈ n.primesLE, (f p:ℝ)*(log p / p)

theorem higher_inertia (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    |sumLog (degreeOne K) n - L absNorm (through K n)| ≤ deg K * squareBudget := by
  rw [sumLog,L,through_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (square_bound n) (deg_nonneg K)))
  rw [mul_sum]
  exact sum_le_sum fun p hp => degree_error K (Nat.mem_primesLE.mp hp).2

end PrimeAverage

end
end
end Cubics
