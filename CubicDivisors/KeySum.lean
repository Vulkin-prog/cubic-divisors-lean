module

public import CubicDivisors.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Grouping pairs of residue classes over fixed lattice data -/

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

theorem grouped {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (key : ι → κ) (price : ι → ℝ)
    (bound : κ → ℝ)
    (hb : ∀ (T : Finset ι) (k : κ), T.Nonempty → T ⊆ S → (∀ i ∈ T, key i = k) →
      ∑ i ∈ T, price i ≤ bound k) :
    ∑ i ∈ S, price i ≤ ∑ j ∈ S.image key, bound j := by
  rw [← sum_fiberwise_of_maps_to (g:=key) (t:=S.image key) (fun _ hi => mem_image_of_mem key hi)]
  exact sum_le_sum fun j hj => hb _ j (filter_nonempty_iff.mpr (mem_image.mp hj))
    (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)

theorem key_count (hc : Context F H P h) (ha : Constant F A) (he : Control F A H E)
    {T : Finset Key} (hn : T.Nonempty) (hs : T ⊆ keys F H P h) (hk : ∀ u ∈ T, u.f = f) :
    (T.card:ℝ) ≤ E^2 := by
  obtain ⟨u,hu⟩ := hn
  have hf := fits hc ha (hs hu)
  rw [hk u hu] at hf
  have hm := he.root f.b hf.valid.hb (hf.b.trans (scaleTop_large ha.large hc.high))
  have hi : T.card ≤ ((res (normPolynomial f) (jump f)) ×ˢ (res F f.b)).card := by
    refine card_le_card_of_injOn (fun u : Key => (u.t₀,u.θb)) ?_ ?_
    · intro v hv
      obtain ⟨r,hr⟩ := (mem_keys hc (hs hv)).1
      rw [← hk v hv]
      exact mem_product.mpr ⟨hr.norm_root hc,hr.theta⟩
    · intro v hv w hw heq
      have h₀ := (hk v hv).trans (hk w hw).symm
      cases v;cases w
      exact Key.mk.injEq .. |>.mpr ⟨h₀,(Prod.mk.inj heq).1,(Prod.mk.inj heq).2⟩
  rw [card_product] at hi
  rw [sq]
  have hi' := (Nat.cast_le (α:=ℝ)).mpr hi
  rw [Nat.cast_mul] at hi'
  exact hi'.trans (mul_le_mul (he.norm h f hf) hm (by positivity) (zero_le_one.trans he.ge))

theorem key_sum (hc : Context F H P h) (ha : Constant F A) (he : Control F A H E) :
    ∑ u ∈ keys F H P h, bill u.f H P ≤
      E^2 * ∑ f ∈ (keys F H P h).image Key.f, bill f H P := by
  rw [mul_sum]
  refine grouped _ Key.f _ (fun f => E^2 * bill f H P) ?_
  intro T f hn hs hk
  obtain ⟨u,hu⟩ := hn
  have hv := (fits hc ha (hs hu)).valid
  rw [hk u hu] at hv
  calc
    _ = ∑ _ ∈ T, bill f H P := sum_congr rfl fun v hv => by rw [hk v hv]
    _ = (T.card:ℝ)*bill f H P := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (key_count hc ha he ⟨u,hu⟩ hs hk)
      (bill_pos hv hc.high hc.medium)

end Expansion

end
end
end Cubics
