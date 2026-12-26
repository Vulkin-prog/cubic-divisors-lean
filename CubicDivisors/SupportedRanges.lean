module

public import CubicDivisors.ProjectiveBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic indices and primitive directions of zero denominator -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

variable {B C₁ D v : ℤ} {W : Finset ℝ} {S₀ : Finset (ℤ × ℤ)}

def smooth (d : ℕ) (H : ℝ) := (Icc 1 ⌊H⌋₊).filter fun n => On n d

theorem mem_smooth (hH : 0 ≤ H) :
    n ∈ smooth d H ↔ 0 < n ∧ (n:ℝ) ≤ H ∧ On n d := by
  rw [smooth,mem_filter,mem_Icc,Nat.le_floor_iff hH,and_assoc]
  rfl

theorem smooth_card (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) (H : ℝ), 0 < d → 0 < H →
      ((smooth d H).card:ℝ) ≤ C*(H*d)^ε := by
  obtain ⟨C,hC,h⟩ := support_bound hε
  exact ⟨C,hC,fun d H hd hH => h d H _ hd hH fun _ h => (mem_smooth hH.le).mp h⟩

theorem shell_mem (hn : 0 < n) (hu : (n:ℝ) ≤ U) : shell n ∈ smooth 2 U :=
  (mem_smooth ((Nat.cast_nonneg _).trans hu)).mpr
    ⟨shell_pos _,(Nat.cast_le.mpr (shell_le hn)).trans hu,shell_on _⟩

theorem vertical_zero (h : ∀ i ∈ S₀, IsCoprime i.1 i.2 ∧ i.2 = 0) : S₀.card ≤ 2 := by
  have hh : S₀ ⊆ {(1,0),(-1,0)} := by
    rintro ⟨x,y⟩ hi
    obtain ⟨hc,hy⟩ := h _ hi
    change y = 0 at hy
    subst y
    have hu := Int.isUnit_iff.mp (isCoprime_zero_right.mp hc)
    rcases hu with rfl|rfl <;> simp
  exact (card_le_card hh).trans ((card_insert_le ..).trans (by simp))

theorem projective_raw (hw : Cover B C₁ D K W) (hK : 1 ≤ K) (hd : 0 < d)
    (ht : 0 < T) (hu : 0 < U)
    (hs : ∀ i ∈ S₀, Slice B C₁ D d T i ∧ |(i.2:ℝ)| ≤ 2*U) :
    (S₀.card:ℝ) ≤ 2 + ((smooth 2 (2*U)).card:ℝ) *
      (2*(classes B C₁ D d W).card * (1+8*K*T^2/d)) := by
  let S := S₀.filter fun i => ¬ i.2 = 0
  have hn : (S₀.filter fun i => i.2 = 0).card ≤ 2 :=
    vertical_zero fun _ h => ⟨(hs _ (mem_filter.mp h).1).1.1,(mem_filter.mp h).2⟩
  rw [← card_filter_add_card_filter_not (s := S₀) (fun i => i.2 = 0),Nat.cast_add]
  refine add_le_add (by exact_mod_cast hn) (count_fibres S _ (fun i => shell i.2.natAbs) ?_ ?_)
  · intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact shell_mem (Int.natAbs_pos.mpr h) (by rw [cast_magnitude];exact (hs _ hi).2)
  · intro j hj
    have hj' := ((mem_smooth (by positivity)).mp hj).1
    refine dyadic_count hw hK hd ht (by positivity : 0 < (j:ℝ)) fun i hi => ?_
    obtain ⟨h₁,h⟩ := mem_filter.mp hi
    obtain ⟨h₂,hv⟩ := mem_filter.mp h₁
    subst j
    rw [← cast_magnitude]
    exact ⟨(hs _ h₂).1,Nat.cast_le.mpr (shell_le (Int.natAbs_pos.mpr hv)),
      by exact_mod_cast le_shell i.2.natAbs⟩

end Summation

end
end
end Cubics
