module

public import CubicDivisors.SupportCount
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The squarefree part of the column supported away from the fixed data -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

def outerPrimes (d b : ℕ) := b.primeFactors.filter fun p => ¬p ∣ d

def rad (d b : ℕ) := ∏ p ∈ outerPrimes d b, p

theorem outer_prime (hp : p ∈ outerPrimes d b) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

theorem rad_primes (d b : ℕ) : (rad d b).primeFactors = outerPrimes d b :=
  Nat.primeFactors_prod fun _ h => outer_prime h

theorem rad_pos (d b : ℕ) : 0 < rad d b :=
  prod_pos fun _ h => (outer_prime h).pos

theorem rad_dvd (d b : ℕ) : rad d b ∣ b := radical_dvd (filter_subset _ _)

theorem rad_unit (d b : ℕ) : d.Coprime (rad d b) := by
  by_contra hn
  obtain ⟨p,hp,hpd,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have he := Nat.mem_primeFactors.mpr ⟨hp,hpb,(rad_pos d b).ne'⟩
  rw [rad_primes] at he
  exact (mem_filter.mp he).2 hpd

theorem rad_support (hd : 0 < d) (hb : 0 < b) : On b (d*rad d b) := by
  apply (Nat.exists_dvd_pow_iff hb.ne' (Nat.mul_pos hd (rad_pos d b)).ne').mpr
  intro p hp
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,?_,
    (Nat.mul_pos hd (rad_pos d b)).ne'⟩
  by_cases h : p ∣ d
  · exact dvd_mul_of_dvd_left h _
  exact dvd_mul_of_dvd_right
    (dvd_prod_of_mem id (mem_filter.mpr ⟨hp,h⟩ : p ∈ outerPrimes d b)) _

theorem rad_criterion (hd : 0 < d) (hb : 0 < b) (hm : 0 < m) :
    On b (d*m) ↔ rad d b ∣ m := by
  constructor
  · intro hs
    apply radical_dvd
    intro p hp
    have hu := outer_prime hp
    have hv := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hu,(hu.dvd_mul.mp
      (hs.prime hu (Nat.dvd_of_mem_primeFactors hv.1))).resolve_left hv.2,hm.ne'⟩
  · exact fun h => (rad_support hd hb).trans (on_of_dvd (mul_dvd_mul (dvd_refl _) h))

theorem split_criterion (hd : 0 < d) (hb : 0 < b) (hm : 0 < m) :
    Split (b*p) (d*m) b p ↔ rad d b ∣ m ∧ p.Coprime (d*b) ∧ p.Coprime m := by
  constructor
  · intro hs
    obtain ⟨h,h'⟩ := Nat.coprime_mul_iff_right.mp hs.rest
    exact ⟨(rad_criterion hd hb hm).mp hs.onPart,h.mul_right hs.sep,h'⟩
  · exact fun h => ⟨rfl,(rad_criterion hd hb hm).mpr h.1,
      (Nat.coprime_mul_iff_right.mp h.2.1).1.mul_right h.2.2⟩

end Summation

end
end
end Cubics
