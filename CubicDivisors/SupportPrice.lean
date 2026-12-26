module

public import CubicDivisors.DistinctPrimes
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite geometric estimate for arbitrary prescribed prime supports -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

theorem rebuild (hd : 0 < d) (hb : 0 < b) (hs : On b d) :
    b = ∏ p ∈ d.primeFactors, p^b.factorization p := by
  refine (Nat.prod_primeFactors_pow_factorization hb.ne').trans (prod_subset ?_ ?_)
  · intro p hp
    obtain ⟨h,hb',_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h,hs.prime h hb',hd.ne'⟩
  · intro p hp he
    have hn : ¬ p ∣ b := fun h =>
      he (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,h,hb.ne'⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hn]

def code (d b : ℕ) (p : d.primeFactors) : ℕ := b.factorization p

theorem recover (hd : 0 < d) (hb : 0 < b) (hs : On b d) :
    b = ∏ p : d.primeFactors, (p:ℕ)^code d b p := by
  exact (rebuild hd hb hs).trans (prod_coe_sort _ (fun p => p^b.factorization p)).symm

def price (d : ℕ) (ε : ℝ) (e : d.primeFactors → ℕ) :=
  ∏ p : d.primeFactors, ((p.val:ℝ)^(-ε))^(e p)

theorem code_price (hd : 0 < d) (hb : 0 < b) (hs : On b d) (ε : ℝ) :
    price d ε (code d b) = (b:ℝ)^(-ε) := by
  conv_rhs => rw [rebuild hd hb hs,rpow_prod]
  rw [price,← prod_coe_sort d.primeFactors (fun p => ((p^b.factorization p:ℕ):ℝ)^(-ε))]
  refine prod_congr rfl fun p _ => ?_
  rw [Nat.cast_pow,← rpow_natCast_mul (by positivity),mul_comm, rpow_mul_natCast (by positivity)]
  rfl

def geometric (ε : ℝ) := 1 / (1 - (2:ℝ)^(-ε))

theorem geometric_pos (hε : 0 < ε) : 0 < geometric ε := by
  exact one_div_pos.mpr (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (by linarith)))

theorem geometric_cost (hε : 0 < ε) (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ range m, ((p:ℝ)^(-ε))^i ≤ geometric ε := by
  have hh : (2:ℝ)^(-ε) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine le_trans (b := ∑ i ∈ range m, ((2:ℝ)^(-ε))^i) ?_ ?_
  · refine sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) ?_ _
    rw [rpow_neg (by positivity), rpow_neg (by positivity)]
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) hε.le
  · rw [geometric,le_div_iff₀ (sub_pos.mpr hh),geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)

end Summation

end
end
end Cubics
