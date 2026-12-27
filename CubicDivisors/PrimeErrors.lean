module

public import CubicDivisors.BallRemainder
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Chebyshev and a convergent log-weighted square sum -/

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

theorem theta_bound (n : ℕ) :
    ∑ p ∈ n.primesLE, log p ≤ log 4 * (n:ℝ) := by
  have he := Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ n by positivity)
  rw [Chebyshev.theta,Nat.floor_natCast] at he
  refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) he
  ext p
  simp only [Nat.mem_primesLE,mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

def squareBudget := 2 * ∑' n : ℕ, 1/(n:ℝ)^(3/2:ℝ)

theorem budget_nonneg : 0 ≤ squareBudget :=
  mul_nonneg (by norm_num) (tsum_nonneg (fun _ => by positivity))

theorem square_bound (n : ℕ) :
    ∑ p ∈ n.primesLE, log p / (p:ℝ)^2 ≤ squareBudget := by
  have hs := Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < 3/2 by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum n.primesLE
    (by intro i _;positivity)) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h₀ : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos
  have he := log_le_rpow_div h₀.le (by norm_num : (0:ℝ) < 1/2)
  have ht : (p:ℝ)^2 = (p:ℝ)^(1/2:ℝ) * (p:ℝ)^(3/2:ℝ) := by
    rw [← Real.rpow_add h₀,show (1/2:ℝ)+3/2 = ↑(2:ℕ) by norm_num,rpow_natCast]
  refine (div_le_div_of_nonneg_right he (sq_nonneg _)).trans_eq ?_
  rw [ht]
  field_simp

def deg (K : Type*) [Field K] [NumberField K] : ℝ := Module.finrank ℤ (𝓞 K)

theorem deg_nonneg (K : Type*) [Field K] [NumberField K] : 0 ≤ deg K := Nat.cast_nonneg _

theorem fiber_total (K : Type*) [Field K] [NumberField K] (hp : p.Prime) :
    ∑ I ∈ overPrime K p, log (absNorm I) ≤ deg K * log p := by
  have he := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr (inertia_sum K hp))
    (log_natCast_nonneg p)
  rw [Nat.cast_sum,sum_mul] at he
  refine le_trans (le_of_eq (sum_congr rfl fun I hi => ?_)) he
  rw [overPrime_norm hi,Nat.cast_pow,log_pow]

theorem through_total (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∑ I ∈ through K n, log (absNorm I) ≤ deg K * (log 4 * n) := by
  rw [through_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (theta_bound n) (deg_nonneg K))
  rw [mul_sum]
  exact sum_le_sum fun p hp => fiber_total K (Nat.mem_primesLE.mp hp).2

end PrimeAverage

end
end
end Cubics
