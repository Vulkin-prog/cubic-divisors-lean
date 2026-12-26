module

public import CubicDivisors.LevelPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing over the remaining part of the second modulus -/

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

theorem Fits.recover (hf : Fits F H h A f) (hj : levels f = j)
    (hl : level f = l) (hk : direction f = k) :
    f = ⟨quad F,lin F,const F,lead F,h,k.1,k.2,l,j.1,j.2,f.b⟩ := by
  rw [← hf.B,← hf.C,← hf.D,← hf.coeff,← hf.freq,← hk,← hf.level_eq hl,← hj]
  rfl

def raw (H : ℝ) (f : Frame) := loss f H / jump f

theorem over_b (hc : Context F H P h) (ha : Constant F A) (he : Control F A H E)
    (hn : S.Nonempty) (hf : ∀ f ∈ S, Fits F H h A f) (hj : ∀ f ∈ S, levels f = j)
    (hl : ∀ f ∈ S, level f = l) (hk : ∀ f ∈ S, direction f = k) :
    ∑ f ∈ S, raw H f ≤ E*l*pricePair (quad F) (lin F) (const F) (supportN F h j) (H/l) k := by
  obtain ⟨f,hf'⟩ := hn
  have hv := hf f hf'
  have hi : Set.InjOn Frame.b S := by
    intro x hx y hy heq
    have hu := (hf x hx).recover (hj x hx) (hl x hx) (hk x hx)
    have hw := (hf y hy).recover (hj y hy) (hl y hy) (hk y hy)
    exact hu.trans ((congrArg (fun b => Frame.mk (quad F) (lin F) (const F) (lead F)
      h k.1 k.2 l j.1 j.2 b) heq).trans hw.symm)
  have ho := he.outer f.base (S.image Frame.b) (base_pos hv.valid) (hv.base ha hc)
    (by
      intro b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact ⟨(hf x hx).valid.hb,(hf x hx).b⟩)
  rw [sum_image hi] at ho
  calc
    _ = (∑ x ∈ S, (rad f.base x.b:ℝ)⁻¹) * loss f H := by
      rw [sum_mul]
      refine sum_congr rfl fun x hx => ?_
      have hb : x.base = f.base := by
        rw [Frame.base,Frame.base,(hf x hx).support_eq (hj x hx),hv.support_eq (hj f hf'),
          (hf x hx).abs_idx (hl x hx) (hk x hx),hv.abs_idx (hl f hf') (hk f hf')]
      rw [raw,div_eq_inv_mul,jump,hb,(hf x hx).price_id (hj x hx) (hl x hx) (hk x hx),
        hv.price_id (hj f hf') (hl f hf') (hk f hf')]
    _ ≤ E * loss f H := mul_le_mul_of_nonneg_right ho (loss_nonneg hv.valid H)
    _ = _ := by rw [hv.price_id (hj f hf') (hl f hf') (hk f hf'),mul_assoc]

end Expansion

end
end
end Cubics
