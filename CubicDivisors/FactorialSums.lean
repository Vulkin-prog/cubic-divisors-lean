module

public import CubicDivisors.AverageTools
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recovering the sum over distinct prime divisors at a fixed integer -/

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

open MeasureTheory Mesh
variable {G J : (ι → ℝ) → ℝ} {S : Set (ι → ℝ)} {w : (ι → ℕ) → ℝ}

variable {P : Finset ℕ}

def picks (ι : Type*) [Fintype ι] [DecidableEq ι] (P : Finset ℕ) :=
  ordered (univ:Finset ι) (fun _ => P)

def draw (Z : ℝ) (P : Finset ℕ) (G : (ι → ℝ) → ℝ) :=
  ∑ v ∈ picks ι P, weight Z univ v * G (point Z v)

theorem mem_picks : v ∈ picks ι P ↔ (∀ i, v i ∈ P) ∧ Function.Injective v := by
  simp [picks,mem_ordered,Set.injOn_univ]

theorem selected_dvd (hv : v ∈ picks ι (primes Z)) (m : ℕ) :
    number univ v ∣ m ↔ ∀ i, v i ∣ m := by
  refine ⟨fun h i => dvd_trans (dvd_prod_of_mem v (mem_univ i)) h,fun h => ?_⟩
  have hp (i : ι) := (mem_primes.mp ((mem_picks.mp hv).1 i)).1
  unfold number
  generalize (univ:Finset ι) = U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [prod_insert hi]
    have hc : (v i).Coprime (∏ j ∈ U, v j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact (Nat.coprime_primes (hp i) (hp j)).mpr
        (fun he => hi ((mem_picks.mp hv).2 he ▸ hj))
    exact hc.mul_dvd_of_dvd_of_dvd (h i) ih

theorem picks_filter (Z : ℝ) (m : ℕ) :
    picks ι (small Z m) = (picks ι (primes Z)).filter fun v => number univ v ∣ m := by
  ext v
  rw [mem_filter]
  constructor
  · intro h
    obtain ⟨hh,hi⟩ := mem_picks.mp h
    have hu : v ∈ picks ι (primes Z) := mem_picks.mpr
      ⟨fun i => (mem_small.mp (hh i)).1,hi⟩
    exact ⟨hu,(selected_dvd hu m).mpr fun i => (mem_small.mp (hh i)).2⟩
  rintro ⟨hu,hd⟩
  exact mem_picks.mpr ⟨fun i => mem_small.mpr ⟨(mem_picks.mp hu).1 i,
    (selected_dvd hu m).mp hd i⟩,(mem_picks.mp hu).2⟩

theorem nu_draw (F : ℤ[X]) (X Z : ℝ) (G : (ι → ℝ) → ℝ) :
    nu F X Z G = average X (fun n => draw Z (small Z (value F n)) G) := by
  rw [nu,average]
  congr 1
  simp only [draw,picks_filter,sum_filter]
  rw [sum_comm,total]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he : ((dyad X).filter fun n => number univ v ∣ value F n) = hits F X (number univ v) := by
    ext n
    rw [mem_filter,hits,mem_filter,Int.natCast_dvd,value]
  rw [he]; ring

end Mass

end
end
end Cubics
