module

public import CubicDivisors.SelectionDensities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing all repeated primes with a uniform one-coordinate bound -/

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

def mainSum (F : ℤ[X]) (Z : ℝ) (U : Finset ι) (A : ι → Finset ℕ) :=
  ∑ v ∈ ordered U A, ∏ i ∈ U, atom F Z (v i)

theorem split_main (F : ℤ[X]) (Z : ℝ) (hi : i ∉ U) (A : ι → Finset ℕ) :
    mainSum F Z (insert i U) A =
      ∑ v ∈ ordered U A, (∏ j ∈ U, atom F Z (v j)) *
        ∑ p ∈ A i \ U.image v, atom F Z p := by
  rw [mainSum,select_insert hi]
  exact sum_congr rfl fun v _ => by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => prod_update hi (atom F Z) v p

omit [Fintype ι] [DecidableEq ι] in
theorem loss_bound (hz : 1 < Z) (hB : 1 ≤ B)
    (hb : ∀ p : ℕ, Nat.Prime p → (rho F p:ℝ) ≤ B)
    (hs : A i ⊆ primes Z) (v : ι → ℕ) :
    (∑ p ∈ A i, atom F Z p) - U.card*(B/log Z) ≤ ∑ p ∈ A i \ U.image v, atom F Z p := by
  have he := sum_sdiff (f:=atom F Z) (inter_subset_left (s₁:=A i) (s₂:=U.image v))
  rw [show A i \ (A i ∩ U.image v) = A i \ U.image v by ext; simp] at he
  rw [← he,sub_le_iff_le_add]
  refine add_le_add le_rfl ((sum_le_sum (g:=fun _ => B/log Z) ?_).trans ?_)
  · intro p hp
    have hu := (mem_primes.mp (hs (mem_inter.mp hp).1)).1
    exact atom_bound hz hu (hb p hu)
  · rw [sum_const,nsmul_eq_mul]
    have := log_pos hz
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans card_image_le)) (by positivity)

theorem squeeze (hz : 1 < Z) (hB : 1 ≤ B)
    (hb : ∀ p : ℕ, Nat.Prime p → (rho F p:ℝ) ≤ B)
    (ha : Permitted A Z) (hi : i ∉ U) :
    mainSum F Z U A * ((∑ p ∈ A i, atom F Z p)-U.card*(B/log Z)) ≤
      mainSum F Z (insert i U) A ∧
    mainSum F Z (insert i U) A ≤ mainSum F Z U A * (∑ p ∈ A i, atom F Z p) := by
  rw [split_main F Z hi,mainSum,sum_mul,sum_mul]
  have h₀ (v) (hv : v ∈ ordered U A) : 0 ≤ ∏ j ∈ U, atom F Z (v j) :=
    prod_nonneg fun _ hj => atom_nonneg F hz (prime_selected ha hv hj)
  refine ⟨sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
    (loss_bound hz hB hb (ha i) v) (h₀ v hv),sum_le_sum fun v hv => ?_⟩
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun p hp _ => atom_nonneg F hz (mem_primes.mp (ha i hp)).1)) (h₀ v hv)

end Mass

end
end
end Cubics
