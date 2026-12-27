module

public import CubicDivisors.ColumnDeletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted error over a single pair of dyadic ranges -/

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

open Cubics.Interval Cubics.Expansion Cubics.Blocks

variable {P : ℝ} {β : ℕ → ℕ → ℂ} {S T₀ : Finset ℕ}

def rectangle (F : ℤ[X]) (X Z M P : ℝ) (U : Finset ι) (A : ι → Finset ℕ) (S : Finset ℕ) :=
  ∑ v ∈ ordered U A with number U v ∈ dyad M, weight Z U v *
    ∑ d ∈ (dyad P ∩ S) \ U.image v, mass Z d * error F X (number U v*d)

theorem rectangle_le (F : ℤ[X]) (hx : 0 ≤ X) (hz : 1 < Z) (M P : ℝ) (U : Finset ι)
    (ha : Permitted A Z) (hs : S ⊆ primes Z) :
    |rectangle F X Z M P U A S| ≤
      (choices ι:ℝ)*(1+U.card)*maximal F M P (columnWeight Z S) (fun I _ => Near X I) := by
  let β := columnWeight Z S
  let g (m : ℕ) := (1+(U.card:ℝ))*rowPrice F X P β m
  have hb := col_weight F P hz hs
  have hp (m) (hm : m ∈ dyad M) : 0 ≤ rowPrice F X P β m :=
    price_nonneg hx (Exchange.dyad_pos hm) hb
  rw [mul_assoc,show (1+(U.card:ℝ))*maximal F M P β (fun I _ => Near X I) =
    ∑ m ∈ dyad M, g m by rw [maximal,mul_sum];rfl]
  refine charge hz ha (filter_subset _ _) (fun _ hv => (mem_filter.mp hv).2)
    (fun m hm => mul_nonneg (by positivity) (hp m hm)) ?_
  intro v hv
  have hm := (mem_filter.mp hv).2
  exact (deleted_error F hx (Exchange.dyad_pos hm) hz hs P (U.image v)).trans
    (mul_le_mul_of_nonneg_right (by gcongr;exact card_image_le) (hp _ hm))

theorem rectangle_trivial (hx : 0 ≤ X) (hz : 1 < Z) (hM : 0 ≤ M) (hP : 0 ≤ P)
    (U : Finset ι) (ha : Permitted A Z) (hs : S ⊆ primes Z) (hB : 0 ≤ B)
    (he : ∀ m ∈ dyad M, ∀ d ∈ dyad P, (rho F (m*d):ℝ) ≤ B) :
    |rectangle F X Z M P U A S| ≤ (choices ι:ℝ)*(4*B)*(M*P) := by
  let g (_ : ℕ) := 2*P*B
  refine le_trans (b:=(choices ι:ℝ) * ∑ m ∈ dyad M, g m) ?_ ?_
  · refine charge hz ha (filter_subset _ _) (fun _ hv => (mem_filter.mp hv).2)
      (fun _ _ => by unfold g;positivity) ?_
    intro v hv
    have hm := (mem_filter.mp hv).2
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => B) ?_).trans ?_)
    · intro d hd
      obtain ⟨hd',hs'⟩ := mem_inter.mp (mem_sdiff.mp hd).1
      rw [abs_mul,abs_of_pos (mass_pos hz (mem_primes.mp (hs hs')).1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mass_le_one hz (hs hs'))).trans
        ((error_le F hx (Nat.mul_pos (Exchange.dyad_pos hm) (Exchange.dyad_pos hd'))).trans
          (he _ hm d hd'))
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
        (card_le_card (sdiff_subset.trans inter_subset_left))).trans (Exchange.dyad_count hP)) hB
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Exchange.dyad_count hM)
      (by unfold g;positivity : 0 ≤ g 0)) (Nat.cast_nonneg (choices ι))).trans_eq (by unfold g;ring)

end Mass

end
end
end Cubics
