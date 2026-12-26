module

public import CubicDivisors.LevelSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing over all the frames, without deleting exceptional ones -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Expansion

open Cubics.Lattice Cubics.Summation Cubics.Blocks
open scoped Polynomial

variable {F : ℤ[X]} {H P E Y K G ε : ℝ} {a h t : ℤ}
variable {m d n p b z x : ℕ} {α β : ℕ → ℕ → ℂ}

variable {i i' : Triple} {u : Key} {f : Frame} {r : Line} {s : Column} {o : Route}

variable {A : ℝ}

variable {S T : Finset Frame} {j k : ℤ × ℤ} {l : ℕ}

theorem levels_count (ha : Constant F A) (hf : ∀ f ∈ S, Fits F H h A f) :
    ((S.image levels).card:ℝ) ≤ (1+4*A)^2 := by
  have ha' := zero_le_one.trans ha.one
  have hg := int_count (S.image Frame.g) ha' (by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    rw [← cast_magnitude]
    linarith [(hf x hx).g])
  have he := int_count (S.image Frame.e) ha' (by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    rw [abs_of_pos (by exact_mod_cast (hf x hx).valid.he)]
    linarith [(hf x hx).e])
  have hi : S.image levels ⊆ S.image Frame.g ×ˢ S.image Frame.e := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_product.mpr ⟨mem_image_of_mem Frame.g hx,mem_image_of_mem Frame.e hx⟩
  have ht := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hi)
  rw [card_product,Nat.cast_mul] at ht
  rw [sq]
  exact ht.trans (mul_le_mul hg he (by positivity) (by positivity))

theorem all_frames (hc : Context F H P h) (ha : Constant F A) (he : Control F A H E)
    (hf : ∀ f ∈ S, Fits F H h A f) :
    ∑ f ∈ S, bill f H P ≤ main H P * ((1+4*A)^2 * (E^3*A*H^2)) := by
  have h₀ := hc.pos
  have h₁ := hc.H_pos
  have h₂ := error_nonneg h₁.le P
  have h₃ : 0 ≤ main H P := by unfold main;positivity
  have h₄ := ha.one
  have h₅ := he.ge
  calc
    _ = main H P * ∑ f ∈ S, raw H f := by
      rw [mul_sum]
      exact sum_congr rfl fun f _ => by rw [bill,raw,mul_div_assoc]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ h₃
      refine le_trans (grouped S levels (raw H) (fun _ => E^3*A*H^2) ?_) ?_
      · intro T j _ hs hj
        exact over_level hc ha he (fun x hx => hf x (hs hx)) hj
      · rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (levels_count ha hf) (by positivity)

end Expansion

end
end
end Cubics
