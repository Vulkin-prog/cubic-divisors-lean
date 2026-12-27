module

public import PolynomialVisits.IdealPrimeSets
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An elementary decomposition of the logarithm of the norm -/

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

theorem ball_finite (hp : Prime P) (hi : I ∈ idealBall K n) : FiniteMultiplicity P I := by
  refine FiniteMultiplicity.of_prime_left hp ?_
  have h₀ := (((idealBall_ball K n).mem I).mp hi).1
  intro h;rw [h,map_zero] at h₀;omega

def orders (P : Ideal (𝓞 K)) (n : ℕ) :=
  ∑ I ∈ idealBall K n, (multiplicity P I:ℝ)

def logNorm (K : Type*) [Field K] [NumberField K] (n : ℕ) :=
  ∑ I ∈ idealBall K n, Real.log (absNorm I)

theorem one_prime (hp : P ∈ through K n) :
    ∑ Q ∈ through K n, log (absNorm Q)*(multiplicity Q P:ℝ) = log (absNorm P) := by
  rw [sum_eq_single_of_mem P hp]
  · rw [(prime_through hp).1.irreducible.multiplicity_self,Nat.cast_one,mul_one]
  intro Q hQ he
  have hn : ¬ Q ∣ P := fun hd => he ((distinct_through K n).unique Q hQ P hp hd)
  rw [multiplicity_eq_zero_of_not_dvd hn,Nat.cast_zero,mul_zero]

theorem log_factor (hi : I ∈ idealBall K n) :
    log (absNorm I) = ∑ P ∈ through K n, log (absNorm P)*(multiplicity P I:ℝ) := by
  induction I using WellFounded.induction (measure (fun I : Ideal (𝓞 K) => absNorm I)).wf with
  | h I ih =>
    by_cases hu : I = 1
    · simp [hu]
    obtain ⟨P,hP,J,rfl⟩ := through_covers hi hu
    have hj := (idealBall_ball K n).down hi
    have hj' := (((idealBall_ball K n).mem J).mp hj).1
    have hp := (prime_through hP).2
    have lt : absNorm J < absNorm (P*J) := by
      rw [map_mul]
      exact lt_mul_of_one_lt_left hj' hp
    have he := ih J lt hj
    have hm (Q) (hq : Q ∈ through K n) :
        log (absNorm Q)*(multiplicity Q (P*J):ℝ) =
          log (absNorm Q)*(multiplicity Q P:ℝ)+log (absNorm Q)*(multiplicity Q J:ℝ) := by
      have hh := (prime_through hq).1
      rw [multiplicity_mul hh (ball_finite hh hi),Nat.cast_add,mul_add]
    rw [sum_congr rfl hm,sum_add_distrib,one_prime hP,← he,map_mul,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]

theorem log_decomposition (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    logNorm K n = ∑ P ∈ through K n, log (absNorm P) * orders P n := by
  unfold logNorm orders
  rw [sum_congr rfl (fun I hi => log_factor hi),sum_comm]
  exact sum_congr rfl fun P _ => (mul_sum ..).symm

end PrimeAverage

end
end
end Cubics
