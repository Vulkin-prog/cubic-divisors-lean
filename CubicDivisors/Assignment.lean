module

public import CubicDivisors.FullRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A deterministic partition preserving the chosen root at the first modulus -/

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

structure Key where
  f : Frame
  t₀ : ℕ
  θb : ℕ
  deriving DecidableEq

structure Route where
  key : Key
  row : Line
  col : Column
  deriving DecidableEq

variable {i i' : Triple} {u : Key} {f : Frame} {r : Line} {s : Column} {o : Route}

def initial (F : ℤ[X]) (H : ℝ) (h : ℤ) (m x : ℕ) : Frame × ℤ :=
  if hex : Nonempty (Rep (quad F) (lin F) (const F) m (lead F*x) H) then
    let r := Classical.choice hex
    (r.frame (lead F) h 1,r.t)
  else (⟨0,0,0,0,0,0,0,0,0,0,0⟩,0)

def change (f : Frame) (b : ℕ) := {f with b := b}

def residue (t : ℤ) (m : ℕ) : ℕ := (t : ZMod m).val

def quotient (f : Frame) (m z : ℕ) (t : ℤ) :=
  f.e * (f.Q * (f.a*z) - f.W t) / (f.l*m)

def dispatch (o : Frame × ℤ) (i : Triple) : Route :=
  let bp := factors i.d (o.1.base*i.m)
  let f := change o.1 bp.1
  let z₁ := i.z % (i.m*bp.1)
  ⟨⟨f,residue o.2 (jump f),z₁%bp.1⟩,
    ⟨i.m,z₁,o.2,quotient f i.m z₁ o.2⟩,⟨bp.2,i.z%bp.2⟩⟩

def route (F : ℤ[X]) (H : ℝ) (h : ℤ) (i : Triple) :=
  dispatch (initial F H h i.m (i.z%i.m)) i

theorem initial_spec (hf : Cubic F) (hh : 2 ≤ H) (hm : m ∈ dyad (H^3))
    (hx : x ∈ res F m) (h : ℤ) :
    ∃ r : Rep (quad F) (lin F) (const F) m (lead F*x) H,
      initial F H h m x = (r.frame (lead F) h 1,r.t) := by
  have hex := hf.choose_rep hh (Exchange.dyad_lower hm)
    (Exchange.dyad_upper (by positivity) hm) hx
  rw [initial,dite_eq_left hex]
  exact ⟨_,rfl⟩

theorem change_base (f : Frame) (b : ℕ) : (change f b).base = f.base := rfl

theorem change_frame {B C₁ D a x : ℤ} (r : Rep B C₁ D m x H) (h : ℤ) (b : ℕ) :
    change (r.frame a h 1) b = r.frame a h b := rfl

theorem residue_mem (t : ℤ) (hm : 0 < m) : residue t m < m ∧
    ((residue t m:ℕ):ℤ) ≡ t [ZMOD (m:ℤ)] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  refine ⟨ZMod.val_lt _,?_⟩
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact ZMod.natCast_zmod_val _

end Expansion

end
end
end Cubics
