module

public import CubicDivisors.LinkedRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Incidences recover the original phase, while non-incidences have weight zero -/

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

variable [NeZero u.f.V] [NeZero u.f.star]

def weighted (u : Key) [NeZero u.f.V] [NeZero u.f.star] (P : ℝ)
    (α β : ℕ → ℕ → ℂ) :=
  full u.f P (rowCoefficient α) (columnCoefficient u β)

theorem Link.exact_value (hc : Context F H P h) (hi : Link i u r s)
    (hr : Left F H h u r) (hs : Right F P u s) (hm : s.p.Coprime r.m) :
    contribution h α β i = weighted u P α β (r,s) := by
  have hz : (r.z:ℤ) ≡ i.z [ZMOD ((r.m*u.f.b:ℕ):ℤ)] :=
    Int.natCast_modEq_iff.mpr (hi.first ▸ Nat.mod_modEq _ _)
  have ht : (i.z:ℤ) ≡ s.θ [ZMOD (s.p:ℤ)] :=
    Int.natCast_modEq_iff.mpr (hi.second ▸ (Nat.mod_modEq _ _).symm)
  have hg := Frame.product (hr.valid hc) (hr.line hc).row hs.p_pos hs.cop hm hz ht
    (by linarith [hc.medium] : 0 < P)
  obtain ⟨v,hv,_⟩ := hr.spec hc
  have hh : u.f.h = h := (congrArg Frame.h hv).trans rfl
  rw [hh] at hg
  rw [contribution,hi.lower,hi.lower_right hr hs,hi.m,hi.d,hg]
  simp only [weighted,full,terms,Blocks.kernel,slowGrid,rowCoefficient,columnCoefficient]
  ring

theorem zero_value (hc : Context F H P h) (hr : Left F H h u r) (hs : Right F P u s)
    (hm : ¬s.p.Coprime r.m) : weighted u P α β (r,s) = 0 := by
  have hi := mt (Frame.mask hs.cop (hr.line hc).row.norm).mp hm
  simp [weighted,full,terms,Blocks.kernel,Frame.localWeight,hi]

end Expansion

end
end
end Cubics
