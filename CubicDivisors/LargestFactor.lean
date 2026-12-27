module

public import CubicDivisors.PrimePortions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # At most two prime factors above the cutoff, counted with multiplicity -/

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

def greatest (m : ℕ) := max 1 (m.primeFactors.sup id)

theorem prime_le_greatest (hp : p ∈ m.primeFactors) : p ≤ greatest m :=
  (show p ≤ m.primeFactors.sup id from Finset.le_sup (f := id) hp).trans (le_max_right ..)

theorem greatest_one : greatest 1 = 1 := by simp [greatest]

theorem greatest_prime (hm : 1 < m) : greatest m ∈ m.primeFactors := by
  obtain ⟨p,hp⟩ := Nat.exists_prime_and_dvd hm.ne'
  have h : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1,hp.2,by omega⟩
  have ht := hp.1.one_lt.le.trans (show p ≤ m.primeFactors.sup id from Finset.le_sup (f:=id) h)
  rw [greatest,max_eq_right ht]
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup _ (show m.primeFactors.Nonempty from ⟨p,h⟩) id
  rwa [he]

theorem two_large (hz : 1 < Z) (hm : m ≠ 0) (hu : (m:ℝ) ≤ Z^3) :
    ∑ p ∈ large Z m, m.factorization p ≤ 2 := by
  rcases (large Z m).eq_empty_or_nonempty with h|h
  · simp [h]
  have hl : ∑ p ∈ large Z m, (m.factorization p:ℝ) < excess Z m := by
    refine sum_lt_sum_of_nonempty h fun p hp => ?_
    obtain ⟨hp',hl⟩ := mem_large.mp hp
    obtain ⟨hh,hd,_⟩ := Nat.mem_primeFactors.mp hp'
    have hpos : 0 < (m.factorization p:ℝ) :=
      by exact_mod_cast hh.factorization_pos_of_dvd hm hd
    have hc : 1 < mass Z p := by
      rw [mass,one_lt_div (log_pos hz)]
      exact Real.log_lt_log (by linarith) hl
    exact lt_mul_of_one_lt_right hpos hc
  have he : (∑ p ∈ large Z m, (m.factorization p:ℝ)) < 3 :=
    hl.trans_le (by linarith [supply_nonneg hz m,budget_three hz hm hu])
  have ht : ∑ p ∈ large Z m, m.factorization p < 3 := by exact_mod_cast he
  omega

theorem excess_le (hz : 1 < Z) (hm : m ≠ 0) (hu : (m:ℝ) ≤ Z^3)
    (ht : 0 ≤ t) (hg : (greatest m:ℝ) ≤ Z^t) :
    excess Z m ≤ 2*t := by
  have h : ∑ p ∈ large Z m, (m.factorization p:ℝ) ≤ 2 :=
    by exact_mod_cast two_large hz hm hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h ht)
  rw [sum_mul]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have he := (mem_large.mp hp).1
  exact (mass_le hz (Nat.prime_of_mem_primeFactors he)).mpr
    ((Nat.cast_le.mpr (prime_le_greatest he)).trans hg)

theorem deficit_le (hz : 1 < Z) (hm : m ≠ 0) (hu : (m:ℝ) ≤ Z^3)
    (hl : 3 - ε ≤ log m / log Z) (hε : 0 ≤ ε)
    (hc : 0 ≤ t) (hg : (greatest m:ℝ) ≤ Z^(1+t)) :
    max (1 - supply Z m) 0 ≤ 2*t + ε := by
  have he := excess_le hz hm hu (by linarith : 0 ≤ 1+t) hg
  rw [← portions Z hm] at hl
  exact max_le (by linarith) (by linarith)

end Mass

end
end
end Cubics
