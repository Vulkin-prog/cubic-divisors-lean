module

public import CubicDivisors.SlopeDistance
public import CubicDivisors.SeparatedFibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single telescoping estimate for all vertical widths -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

theorem width_nat (ht : 0 < T) (n : ℕ) :
    ∑ i ∈ range (n+1), width T i ≤ T+T^2 := by
  let f (i : ℕ) := T^3 / (T+i)
  have he : width T (0:ℕ) = T := by simp [width];field_simp
  have hh : f 0 = T^2 := by simp [f];field_simp
  rw [sum_range_succ',he,add_comm]
  apply add_le_add_right
  calc
    _ ≤ ∑ i ∈ range n, (f i - f (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      unfold width f
      push_cast
      field_simp
      linarith
    _ = _ := sum_range_sub' _ _
    _ ≤ T^2 := by
      rw [hh]
      exact sub_le_self _ (by unfold f;positivity)

theorem width_int (ht : 0 < T) (S : Finset ℤ) :
    ∑ x ∈ S, width T |(x:ℝ)| ≤ 2*(T+T^2) := by
  let n := S.sup Int.natAbs
  have hh (x : ℤ) (hx : x ∈ S) : x.natAbs ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_iff.mpr (le_sup (f := Int.natAbs) hx))
  rw [← sum_fiberwise_of_maps_to hh]
  refine le_trans (b := ∑ i ∈ range (n+1), 2*width T i) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    let F := S.filter fun x => x.natAbs = i
    have hc : F.card ≤ 2 := by
      have hh' : F ⊆ {(i:ℤ),-(i:ℤ)} := by
        intro x hx
        have he := (mem_filter.mp hx).2
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card hh').trans ((card_insert_le ..).trans (by simp))
    calc
      _ = ∑ _ ∈ F, width T i := sum_congr rfl fun x hx => by
        rw [← cast_magnitude,(mem_filter.mp hx).2]
      _ = (F.card:ℝ)*width T i := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (width_nonneg ht.le _)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (width_nat ht n) (by norm_num)

theorem cover_bound {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (P : ι → κ → Prop) (h : ∀ i ∈ s, ∃ k ∈ t, P i k) (B : κ → ℝ)
    (hc : ∀ k ∈ t, ((s.filter (fun i => P i k)).card:ℝ) ≤ B k) :
    (s.card:ℝ) ≤ ∑ k ∈ t, B k := by
  have hm : s ⊆ t.biUnion (fun k => s.filter fun i => P i k) := by
    intro i hi
    obtain ⟨k,hk,hp⟩ := h i hi
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hi,hp⟩⟩
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hm).trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  exact hh.trans (sum_le_sum hc)

end Summation

end
end
end Cubics
