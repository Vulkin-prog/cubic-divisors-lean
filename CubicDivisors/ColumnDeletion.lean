module

public import CubicDivisors.ColumnWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Deleting repeated primes using the individual interval suprema -/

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

theorem selected_error (F : ℤ[X]) (hx : 0 ≤ X) (hm : 0 < m) (hz : 1 < Z)
    (hs : S ⊆ primes Z) (P : ℝ) (J : Span) :
    |∑ d ∈ (dyad P ∩ S).filter (fun d : ℕ => J.contains d),
      mass Z d * error F X (m*d)| ≤ rowPrice F X P (columnWeight Z S) m := by
  refine le_trans (le_of_eq ?_) ((norm_sum_le ..).trans
    (row_upper hx hm (col_weight F P hz hs) J))
  rw [delta_total F hx hm,Complex.norm_real,Real.norm_eq_abs]

theorem whole_error (F : ℤ[X]) (hx : 0 ≤ X) (hm : 0 < m) (hz : 1 < Z)
    (hs : S ⊆ primes Z) (P : ℝ) :
    |∑ d ∈ dyad P ∩ S, mass Z d * error F X (m*d)| ≤
      rowPrice F X P (columnWeight Z S) m := by
  let J : Span := ⟨0,Z,by linarith⟩
  have he := selected_error F hx hm hz hs P J
  rw [filter_true_of_mem] at he
  · exact he
  · intro d hd
    have hu := mem_primes.mp (hs (mem_inter.mp hd).2)
    exact ⟨Nat.cast_pos.mpr hu.1.pos,hu.2⟩

theorem one_error (F : ℤ[X]) (hx : 0 ≤ X) (hm : 0 < m) (hz : 1 < Z)
    (hs : S ⊆ primes Z) (hd : d ∈ dyad P ∩ S) :
    |mass Z d * error F X (m*d)| ≤ rowPrice F X P (columnWeight Z S) m := by
  let J : Span := ⟨d-1,d,by linarith⟩
  have he : (dyad P ∩ S).filter (fun p : ℕ => J.contains p) = {d} := by
    ext p
    rw [mem_filter,mem_singleton,Span.contains]
    constructor
    · rintro ⟨_,h₁,h₂⟩
      change (d:ℝ)-1 < p at h₁
      change (p:ℝ) ≤ d at h₂
      have h₃ : p ≤ d := by exact_mod_cast h₂
      have h₄ : d < p+1 := by exact_mod_cast (show (d:ℝ) < p+1 by linarith)
      omega
    · rintro rfl
      exact ⟨hd,sub_lt_self _ zero_lt_one,le_rfl⟩
  have hu := selected_error F hx hm hz hs P J
  rwa [he,sum_singleton] at hu

theorem deleted_error (F : ℤ[X]) (hx : 0 ≤ X) (hm : 0 < m) (hz : 1 < Z)
    (hs : S ⊆ primes Z) (P : ℝ) (T : Finset ℕ) :
    |∑ d ∈ (dyad P ∩ S) \ T, mass Z d * error F X (m*d)| ≤
      (1+T.card)*rowPrice F X P (columnWeight Z S) m := by
  let W := dyad P ∩ S
  let f (d : ℕ) := mass Z d * error F X (m*d)
  have he := sum_sdiff (f:=f) (inter_subset_left (s₁:=W) (s₂:=T))
  rw [show W \ (W ∩ T) = W \ T by ext;simp,← eq_sub_iff_add_eq] at he
  rw [he,add_mul,one_mul]
  refine (abs_sub ..).trans (add_le_add (whole_error F hx hm hz hs P) ?_)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun d hd => one_error F hx hm hz hs (mem_inter.mp hd).1)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right))
    (price_nonneg hx hm (col_weight F P hz hs))

end Mass

end
end
end Cubics
