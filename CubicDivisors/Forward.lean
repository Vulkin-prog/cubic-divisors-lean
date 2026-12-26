module

public import CubicDivisors.Incidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Every complete root gives an admissible incidence -/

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

theorem initial_positive (hc : Context F H P h) (hm : m ∈ dyad (H^3))
    (hx : x ∈ res F m) :
    0 < (initial F H h m x).1.base := by
  obtain ⟨v,hv⟩ := initial_spec hc.cubic hc.large hm hx h
  rw [hv]
  exact base_pos (v.valid hc.cubic.anisotropic (Exchange.dyad_pos hm)
    hc.cubic.leading hc.nonzero (by decide : 0 < 1))

theorem dispatch_ok (hc : Context F H P h) (hi : i ∈ sources F (H^3) P)
    (b p : ℕ) (g : Frame × ℤ)
    (hg : g = initial F H h i.m (i.z%i.m))
    (he : Split i.d (g.1.base*i.m) b p) :
    let f := change g.1 b
    let z₁ := i.z % (i.m*b)
    Routed F H P h i ⟨⟨f,residue g.2 (jump f),z₁%b⟩,
      ⟨i.m,z₁,g.2,quotient f i.m z₁ g.2⟩,⟨p,i.z%p⟩⟩ := by
  intro f z₁
  obtain ⟨hm,hd,hz⟩ := mem_sources.mp hi
  have hp := Exchange.dyad_pos hm
  have hb : 0 < b := Nat.pos_of_ne_zero (left_ne_zero_of_mul
    (by rw [← he.product]; exact (Exchange.dyad_pos hd).ne' : b*p ≠ 0))
  have hs : 0 < g.1.base := by
    rw [hg]
    exact initial_positive hc hm (reduce hz (dvd_mul_right ..))
  have hu : i.m*i.d = i.m*b*p := by rw [he.product,mul_assoc]
  have hw : g = initial F H h i.m (z₁%i.m) := by
    rw [show z₁%i.m = i.z%i.m from Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]
    exact hg
  have hx : Split (b*p) (g.1.base*i.m) b p := ⟨rfl,he.onPart,he.rest⟩
  obtain ⟨hr,hl,hr'⟩ := (split_criterion hs hb hp).mp hx
  rw [hu] at hz
  refine ⟨⟨hm,reduce hz (dvd_mul_right ..),?_,?_,rfl,rfl,rfl,hr⟩,
    ⟨he.product ▸ hd,reduce hz (dvd_mul_left ..),hl⟩,⟨rfl,he.product,rfl,rfl⟩,hr'⟩
  · exact congrArg (fun y : Frame × ℤ => change y.1 b) hw
  · exact congrArg Prod.snd hw

theorem forward (hc : Context F H P h) (hi : i ∈ sources F (H^3) P) :
    Routed F H P h i (route F H h i) := by
  have hd := Exchange.dyad_pos (mem_sources.mp hi).2.1
  let g := initial F H h i.m (i.z%i.m)
  exact dispatch_ok hc hi _ _ g rfl (factors_spec hd _)

end Expansion

end
end
end Cubics
