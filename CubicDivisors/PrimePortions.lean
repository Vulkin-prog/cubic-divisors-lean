module

public import CubicDivisors.PrimeMasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact logarithmic budget, with and without multiplicity -/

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

def value (F : ℤ[X]) (n : ℕ) := (F.eval (n:ℤ)).natAbs
def small (Z : ℝ) (m : ℕ) := (primes Z).filter fun p => p ∣ m
def large (Z : ℝ) (m : ℕ) := m.primeFactors.filter fun p : ℕ => Z < (p:ℝ)
def portion (Z : ℝ) (m p : ℕ) := (m.factorization p:ℝ) * mass Z p
def supply (Z : ℝ) (m : ℕ) := ∑ p ∈ primes Z, portion Z m p
def excess (Z : ℝ) (m : ℕ) := ∑ p ∈ large Z m, portion Z m p

theorem mem_small : p ∈ small Z m ↔ p ∈ primes Z ∧ p ∣ m := mem_filter

theorem mem_large : p ∈ large Z m ↔ p ∈ m.primeFactors ∧ Z < (p:ℝ) := mem_filter

theorem portion_nonneg (hz : 1 < Z) (m p : ℕ) : 0 ≤ portion Z m p :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (log_natCast_nonneg _) (log_pos hz).le)

theorem supply_nonneg (hz : 1 < Z) (m : ℕ) : 0 ≤ supply Z m :=
  sum_nonneg fun _ _ => portion_nonneg hz _ _

theorem excess_nonneg (hz : 1 < Z) (m : ℕ) : 0 ≤ excess Z m :=
  sum_nonneg fun _ _ => portion_nonneg hz _ _

theorem supply_eq (Z : ℝ) (m : ℕ) : supply Z m = ∑ p ∈ small Z m, portion Z m p := by
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro p hp h
  have hn : ¬ p ∣ m := fun hd => h (mem_small.mpr ⟨hp,hd⟩)
  simp [portion,Nat.factorization_eq_zero_of_not_dvd hn]

theorem distinct_le (hz : 1 < Z) (hm : m ≠ 0) :
    ∑ p ∈ small Z m, mass Z p ≤ supply Z m := by
  rw [supply_eq]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp',hd⟩ := mem_small.mp hp
  have h := (mem_primes.mp hp').1
  exact le_mul_of_one_le_left (mass_pos hz h).le
    (by exact_mod_cast h.factorization_pos_of_dvd hm hd)

theorem portions (Z : ℝ) (hm : m ≠ 0) : supply Z m + excess Z m = log m / log Z := by
  have hs : small Z m = m.primeFactors.filter fun p : ℕ => (p:ℝ) ≤ Z := by
    ext p
    simp [mem_small,mem_primes,Nat.mem_primeFactors,hm,and_assoc,and_comm]
  have hu : large Z m = m.primeFactors.filter fun p : ℕ => ¬(p:ℝ) ≤ Z := by
    ext p; simp [large]
  rw [supply_eq,hs,excess,hu,sum_filter_add_sum_filter_not]
  have he : log m = ∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*log p := by
    have hh := congrArg (fun u : ℕ => log u) (Nat.prod_primeFactors_pow_factorization hm)
    simp only [Nat.cast_prod,Nat.cast_pow] at hh
    rw [log_prod (fun p hp => pow_ne_zero _
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))] at hh
    simpa only [Real.log_pow] using hh
  rw [he,sum_div]
  exact sum_congr rfl fun _ _ => by rw [portion,mass,mul_div_assoc]

theorem budget_three (hz : 1 < Z) (hm : m ≠ 0) (hu : (m:ℝ) ≤ Z^3) :
    supply Z m + excess Z m ≤ 3 := by
  rw [portions _ hm,div_le_iff₀ (log_pos hz)]
  have he := Real.log_le_log (by positivity) hu
  rw [Real.log_pow] at he
  norm_num at he
  exact he

theorem supply_le (hz : 1 < Z) (hm : m ≠ 0) (hu : (m:ℝ) ≤ Z^3) :
    supply Z m ≤ 3 := (le_add_of_nonneg_right (excess_nonneg hz m)).trans
      (budget_three hz hm hu)

end Mass

end
end
end Cubics
