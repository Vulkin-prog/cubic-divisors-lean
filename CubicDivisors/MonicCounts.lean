module

public import CubicDivisors.LocalCounts
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Squarefree root counts, uniform in all monic polynomials of fixed degree -/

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

theorem res_prime (h : F.Monic) (hp : p.Prime) : (res F p).card ≤ F.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  rw [res_count,rho_eq]
  have hn := (h.map f).ne_zero
  refine le_trans (b := (F.map f).roots.toFinset.card)
    (card_le_card fun _ hx => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr
      (mem_filter.mp hx).2)) ?_
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    Polynomial.natDegree_map_le)

theorem res_sqfree (h : F.Monic) (hm : Squarefree m) :
    (res F m).card ≤ F.natDegree^m.primeFactors.card := by
  rw [res_product F (Nat.pos_of_ne_zero hm.ne_zero),← prod_const]
  refine prod_le_prod fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [Nat.factorization_eq_one_of_squarefree hm hpp (Nat.dvd_of_mem_primeFactors hp),pow_one]
  exact res_prime h hpp

theorem rad_squarefree (d b : ℕ) : Squarefree (rad d b) := by
  have h := Nat.squarefree_prod_primeFactors (rad d b)
  rw [rad_primes] at h
  exact h

theorem cubic_rad_count (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (F : ℤ[X]) (d b : ℕ), F.Monic → F.natDegree = 3 →
      ((res F (rad d b)).card:ℝ) ≤ K * (rad d b:ℝ)^ε := by
  obtain ⟨K,hK,hh⟩ := omega_bound 3 hε
  refine ⟨K,hK,fun G d b hg hd => le_trans ?_ (hh _ (rad_pos d b))⟩
  have he := res_sqfree hg (rad_squarefree d b)
  rw [hd] at he
  norm_num
  exact_mod_cast he

end Summation

end
end
end Cubics
