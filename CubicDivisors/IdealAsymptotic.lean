module

public import CubicDivisors.InertiaRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The error in the first-prime contribution to the logarithm of the norm -/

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

theorem first_error (hε : 0 < ε) (hC : 0 < C) (hD : 0 ≤ D)
    (hc : ∀ m, count K m ≤ C*m)
    (hd : ∀ m : ℕ, |count K m - dedekindZeta_residue K * m| ≤ ε*m+D)
    (hn : 0 < n) :
    |logNorm K n - dedekindZeta_residue K * n * L absNorm (through K n)| ≤
      ε*n*(deg K * (2 * log n)) +
      (D+dedekindZeta_residue K)*(deg K * (log 4 * n)) +
      2*C*n*(deg K * squareBudget) := by
  let c := dedekindZeta_residue K
  have hr : 0 < c := dedekindZeta_residue_pos K
  have he (P : Ideal (𝓞 K)) (hp : P ∈ through K n) :
      |log (absNorm P) * orders P n - c*n*(log (absNorm P)*w absNorm P)| ≤
        ε*n*(log (absNorm P)*w absNorm P)+(D+c)*log (absNorm P)+
          2*C*n*(log (absNorm P)/(absNorm P:ℝ)^2) := by
    have hu := orders_error (prime_through hp).1 (prime_through hp).2 hε hC hc hd n
    have hl := log_natCast_nonneg (absNorm P)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hu hl).trans_eq ?_)
    · rw [← abs_of_nonneg hl,← abs_mul,abs_of_nonneg hl]
      unfold w c
      congr 1
      ring
    · unfold w c;ring
  rw [log_decomposition,L,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum he).trans ?_)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (through_log K hn) (by positivity))
    (mul_le_mul_of_nonneg_left (through_total K n) (by positivity)))
    (mul_le_mul_of_nonneg_left (through_squares K n) (by positivity))

theorem log_gap (K : Type*) [Field K] [NumberField K] (hε : 0 < ε) (hn : 0 < n) :
    |count K n * log n - logNorm K n| ≤
      ε*n*W absNorm (idealBall K n) + |log ε| *count K n := by
  unfold count logNorm W
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib,mul_comm |log ε|,← nsmul_eq_mul,
    ← sum_const,mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun I hi => ?_)
  obtain ⟨hl,hu⟩ := ((idealBall_ball K n).mem I).mp hi
  have hs := Real.log_le_log (by positivity : 0 < (absNorm I:ℝ)) (Nat.cast_le.mpr hu)
  have he := log_le_sub_one_of_pos (by positivity : 0 < ε*n/(absNorm I:ℝ))
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul hε.ne' (by positivity)] at he
  rw [w,← div_eq_mul_inv,abs_of_nonneg (sub_nonneg.mpr hs)]
  linarith [neg_le_abs (log ε)]

end PrimeAverage

end
end
end Cubics
