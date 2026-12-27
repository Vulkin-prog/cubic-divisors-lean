module

public import CubicDivisors.DistinctSelections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multiplicity and size of an ordered selection of distinct primes -/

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

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {U : Finset ι}
variable {A : ι → Finset ℕ} {v u : ι → ℕ} {lo hi : ι → ℝ}

def Permitted (A : ι → Finset ℕ) (Z : ℝ) := ∀ i, A i ⊆ primes Z

theorem prime_selected (ha : Permitted A Z) (hv : v ∈ ordered U A) (hi : i ∈ U) :
    Nat.Prime (v i) := (mem_primes.mp (ha i ((mem_ordered.mp hv).1 i hi))).1

theorem number_pos (ha : Permitted A Z) (hv : v ∈ ordered U A) : 0 < number U v :=
  prod_pos fun _ hi => (prime_selected ha hv hi).pos

theorem number_large (ha : Permitted A Z) (hv : v ∈ ordered U A) (hu : U.Nonempty) :
    1 < number U v := by
  obtain ⟨i,hi⟩ := hu
  exact lt_of_lt_of_le (prime_selected ha hv hi).one_lt
    (Nat.le_of_dvd (number_pos ha hv) (dvd_prod_of_mem v hi))

theorem weight_pos (hz : 1 < Z) (ha : Permitted A Z) (hv : v ∈ ordered U A) :
    0 < weight Z U v := prod_pos fun _ hi => mass_pos hz (prime_selected ha hv hi)

theorem weight_le (hz : 1 < Z) (ha : Permitted A Z) (hv : v ∈ ordered U A) :
    weight Z U v ≤ 1 :=
  prod_le_one₀ (fun _ hi => (mass_pos hz (prime_selected ha hv hi)).le)
    (fun i hi => mass_le_one hz (ha i ((mem_ordered.mp hv).1 i hi)))

theorem in_image (ha : Permitted A Z) (hv : v ∈ ordered U A)
    (hp : Nat.Prime p) (hd : p ∣ number U v) : p ∈ U.image v := by
  obtain ⟨i,hi,h⟩ := (hp.prime.dvd_finsetProd_iff v).mp hd
  exact mem_image.mpr ⟨i,hi,((Nat.dvd_prime (prime_selected ha hv hi)).mp h |>.resolve_left hp.ne_one).symm⟩

theorem coprime (ha : Permitted A Z) (hv : v ∈ ordered U A)
    (hp : Nat.Prime p) (hn : p ∉ U.image v) : (number U v).Coprime p :=
  (hp.coprime_iff_not_dvd.mpr fun hd => hn (in_image ha hv hp hd)).symm

def choices (ι : Type*) [Fintype ι] := (Fintype.card ι+1)^Fintype.card ι

theorem representations (ha : Permitted A Z) {S : Finset (ι → ℕ)} (hs : S ⊆ ordered U A)
    (hm : ∀ v ∈ S, number U v = m) : S.card ≤ choices ι := by
  rcases S.eq_empty_or_nonempty with h|⟨v,hv⟩
  · rw [h,card_empty];exact Nat.zero_le _
  let T := insert 1 (U.image v)
  have he : T.card ≤ Fintype.card ι + 1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (card_le_univ U)) _)
  have hi : S ⊆ Fintype.piFinset (fun _ : ι => T) := by
    intro w hw
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases h : i ∈ U
    · refine mem_insert_of_mem (in_image ha (hs hv) (prime_selected ha (hs hw) h) ?_)
      rw [hm v hv,← hm w hw];exact dvd_prod_of_mem _ h
    · rw [(mem_ordered.mp (hs hw)).2.1 i h];exact mem_insert_self ..
  refine (card_le_card hi).trans ?_
  rw [Fintype.card_piFinset,prod_const,card_univ,choices]
  exact Nat.pow_le_pow_left he _

end Mass

end
end
end Cubics
