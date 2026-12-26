module

public import CubicDivisors.RadicalSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive directions and their common divisors -/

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

theorem over_direction (hc : Context F H P h) (ha : Constant F A) (he : Control F A H E)
    (hn : S.Nonempty) (hf : ∀ f ∈ S, Fits F H h A f) (hj : ∀ f ∈ S, levels f = j)
    (hl : ∀ f ∈ S, level f = l) :
    ∑ f ∈ S, raw H f ≤ E^2*A*H^2*(l:ℝ)⁻¹ := by
  obtain ⟨f,hf'⟩ := hn
  have hv := hf f hf'
  obtain ⟨h₁,h₂⟩ := hv.level_size (hl f hf')
  have hp : (0:ℝ) < l := by positivity
  have h₃ : (1:ℝ) ≤ l := by exact_mod_cast h₁
  have hu : 1 ≤ 2*(H/l) := by rw [← mul_div_assoc,le_div_iff₀ hp,one_mul];exact h₂
  have ht := he.pair (H/l) f.B₀ (S.image direction) hu (div_le_self hc.H_pos.le h₃)
    hv.B₀_pos (hv.B₀_le ha hc) (by
      intro k hk
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
      exact (hf x hx).in_range ha hc.high (hl x hx) rfl)
  rw [hv.support_eq (hj f hf')] at ht
  have := he.ge
  refine le_trans (grouped S direction (raw H) (fun k =>
    E*l*pricePair (quad F) (lin F) (const F) (supportN F h j) (H/l) k) ?_) ?_
  · intro T k hn' hs hk
    exact over_b hc ha he hn' (fun x hx => hf x (hs hx)) (fun x hx => hj x (hs hx))
      (fun x hx => hl x (hs hx)) hk
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ E*l)).trans_eq (by field_simp)

theorem over_level (hc : Context F H P h) (ha : Constant F A) (he : Control F A H E)
    (hf : ∀ f ∈ S, Fits F H h A f) (hj : ∀ f ∈ S, levels f = j) :
    ∑ f ∈ S, raw H f ≤ E^3*A*H^2 := by
  have ht := he.harmonic (S.image level) (by
    intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    exact (hf x hx).level_size rfl)
  have := ha.one
  refine le_trans (grouped S level (raw H) (fun l => E^2*A*H^2*(l:ℝ)⁻¹) ?_) ?_
  · intro T l hn hs hl
    exact over_direction hc ha he hn (fun x hx => hf x (hs hx)) (fun x hx => hj x (hs hx)) hl
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ E^2*A*H^2)).trans_eq (by ring)

end Expansion

end
end
end Cubics
