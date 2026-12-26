module

public import CubicDivisors.RootCRT
public import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform local root counts on arbitrary composite moduli -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

open scoped Polynomial
open PolynomialVisits

variable {F : ℤ[X]} {x y z i j k : ℕ}

theorem res_one (F : ℤ[X]) : res F 1 = {0} := by
  ext x
  simp [mem_res]

theorem res_product (F : ℤ[X]) (hn : 0 < n) :
    (res F n).card = ∏ p ∈ n.primeFactors, (res F (p^n.factorization p)).card := by
  induction n using Nat.recOnPrimePow with
  | zero => omega
  | one => simp [res_one]
  | prime_pow_mul a p k hp hc hk ih =>
    have ha : 0 < a := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
    have hpa := hp.coprime_iff_not_dvd.mpr hc
    have hn' := pow_ne_zero k hp.ne_zero
    have hpp : p ∉ a.primeFactors := fun h => hc (Nat.dvd_of_mem_primeFactors h)
    rw [card_mul F (hpa.pow_left k),Nat.primeFactors_mul hn' ha.ne',
      Nat.primeFactors_prime_pow hk.ne' hp,singleton_union,prod_insert hpp,ih ha,
      Nat.factorization_mul hn' ha.ne']
    congr 1
    · simp [Nat.Prime.factorization_pow hp,Nat.factorization_eq_zero_of_not_dvd hc]
    refine prod_congr rfl fun r hr => ?_
    have hne : p ≠ r := by rintro rfl;contradiction
    simp [Nat.Prime.factorization_pow hp,Ne.symm hne]

def Local (F : ℤ[X]) :=
  F.natDegree ≠ 0 ∧ (F.map (Int.castRingHom ℚ)).Separable

theorem Local.powers (h : Local F) :
    ∃ C : ℕ, ∀ {p k : ℕ}, p.Prime → 0 < k → (res F (p^k)).card ≤ C := by
  obtain ⟨C,hC⟩ := uniform_prime_power h.1 h.2
  exact ⟨C,fun hp hk => hC hp hk 0⟩

theorem Local.bound (h : Local F) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 0 < n → ((res F n).card:ℝ) ≤ K * (n:ℝ)^ε := by
  obtain ⟨C,hC⟩ := h.powers
  obtain ⟨K,hK,hg⟩ := omega_bound C hε
  refine ⟨K,hK,fun n hn => le_trans ?_ (hg n hn)⟩
  rw [res_product F hn,Nat.cast_prod,← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hk := hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  exact (Nat.cast_le.mpr (hC hpp hk)).trans (le_max_right ..)

end Summation

end
end
end Cubics
