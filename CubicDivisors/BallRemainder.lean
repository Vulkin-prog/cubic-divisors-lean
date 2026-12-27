module

public import CubicDivisors.IdealOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform errors for the number of ideals and the multiplicities of prime ideals -/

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

def count (K : Type*) [Field K] [NumberField K] (n : ℕ) := ((idealBall K n).card:ℝ)

theorem count_error (K : Type*) [Field K] [NumberField K] (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    |count K n - dedekindZeta_residue K * n| ≤ ε*n+C := by
  let c := dedekindZeta_residue K
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (idealBall_count K))
    ε hε)
  let f (n : ℕ) := |count K n - c*n|
  refine ⟨∑ n ∈ range m, f n,sum_nonneg (fun _ _ => abs_nonneg _),fun n => ?_⟩
  rcases lt_or_ge n m with hn|hn
  · exact (single_le_sum (f:=f) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)).trans
      (le_add_of_nonneg_left (by positivity))
  · have hs : 0 ≤ ∑ n ∈ range m, f n := sum_nonneg (fun _ _ => abs_nonneg _)
    refine le_trans ?_ (le_add_of_nonneg_right hs)
    rcases Nat.eq_zero_or_pos n with hz|hz
    · simp [hz,count,ideal_zero]
    have he := hm n hn
    rw [Real.dist_eq,div_sub' (by positivity : (n:ℝ) ≠ 0),abs_div,
      abs_of_pos (by positivity : 0 < (n:ℝ))] at he
    rw [mul_comm (dedekindZeta_residue K)]
    exact ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp he).le

theorem floor_loss (hn : 0 < m) (n : ℕ) :
    (n:ℝ)/m - ↑(n/m) ≤ 1 := by
  have he : (n:ℝ) < (m:ℝ)*((↑(n/m):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ n hn
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < (m:ℝ))]
  linarith

theorem orders_nonneg (P : Ideal (𝓞 K)) (n : ℕ) : 0 ≤ orders P n :=
  sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem orders_error (hp : Prime P) (hN : 1 < absNorm P) (hε : 0 < ε)
    (hC : 0 < C) (hc : ∀ m, count K m ≤ C*m)
    (hd : ∀ m : ℕ, |count K m - dedekindZeta_residue K * m| ≤ ε*m+D) (n : ℕ) :
    |orders P n - dedekindZeta_residue K * ((n:ℝ)/absNorm P)| ≤
      ε*((n:ℝ)/absNorm P)+(D+dedekindZeta_residue K)+2*C*n/(absNorm P:ℝ)^2 := by
  have hn := lt_trans Nat.zero_lt_one hN
  have hr := dedekindZeta_residue_pos K
  have he := Nat.cast_div_le (α:=ℝ) (m:=n) (n:=absNorm P)
  have ht := orders_bound hp hN hC hc (n/absNorm P)
  have hu : orders P (n/absNorm P) ≤ 2*C*n/(absNorm P:ℝ)^2 := by
    refine ht.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (show 0 ≤ 2*C by positivity)) (by positivity : 0 ≤ (absNorm P:ℝ))).trans_eq ?_)
    rw [← mul_div_assoc,div_div,sq]
  rw [orders_step hp hN,abs_le]
  have hw := abs_le.mp (hd (n/absNorm P))
  unfold count at hw
  constructor
  · linarith only [hw.1,mul_le_mul_of_nonneg_left he hε.le,
      mul_le_mul_of_nonneg_left (floor_loss hn n) hr.le,orders_nonneg P (n/absNorm P),hu]
  · linarith only [hw.2,mul_le_mul_of_nonneg_left he hε.le,hu,hr,
      mul_le_mul_of_nonneg_left he hr.le]

end PrimeAverage

end
end
end Cubics
