module

public import CubicDivisors.Assignment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent row and column conditions and the sole incidence mask -/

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

structure Left (F : ℤ[X]) (H : ℝ) (h : ℤ) (u : Key) (r : Line) : Prop where
  dm : r.m ∈ dyad (H^3)
  root : r.z ∈ res F (r.m*u.f.b)
  chosen : u.f = change (initial F H h r.m (r.z%r.m)).1 u.f.b
  t : r.t = (initial F H h r.m (r.z%r.m)).2
  k : r.k = quotient u.f r.m r.z r.t
  t₀ : u.t₀ = residue r.t (jump u.f)
  θ : u.θb = r.z%u.f.b
  outside : jump u.f ∣ r.m

structure Right (F : ℤ[X]) (P : ℝ) (u : Key) (s : Column) : Prop where
  dd : u.f.b*s.p ∈ dyad P
  root : s.θ ∈ res F s.p
  cop : s.p.Coprime (u.f.base*u.f.b)

structure Link (i : Triple) (u : Key) (r : Line) (s : Column) : Prop where
  m : i.m = r.m
  d : i.d = u.f.b*s.p
  first : i.z%(r.m*u.f.b) = r.z
  second : i.z%s.p = s.θ

structure Routed (F : ℤ[X]) (H P : ℝ) (h : ℤ) (i : Triple) (o : Route) : Prop where
  left : Left F H h o.key o.row
  right : Right F P o.key o.col
  link : Link i o.key o.row o.col
  mask : o.col.p.Coprime o.row.m

theorem Link.lower (hi : Link i u r s) : i.z%i.m = r.z%r.m := by
  rw [hi.m,← hi.first,Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]

theorem Left.m_pos (he : Left F H h u r) : 0 < r.m := Exchange.dyad_pos he.dm

theorem Left.b_pos (he : Left F H h u r) : 0 < u.f.b :=
  Nat.pos_of_ne_zero (right_ne_zero_of_mul
    (Nat.zero_le _ |>.trans_lt (mem_res.mp he.root).1).ne')

theorem Left.x_root (he : Left F H h u r) : r.z%r.m ∈ res F r.m :=
  reduce he.root (dvd_mul_right ..)

theorem Left.spec (he : Left F H h u r) (hc : Context F H P h) :
    ∃ v : Rep (quad F) (lin F) (const F) r.m (lead F*(r.z%r.m:ℕ)) H,
      u.f = v.frame (lead F) h u.f.b ∧ r.t = v.t := by
  obtain ⟨v,hv⟩ := initial_spec hc.cubic hc.large he.dm he.x_root h
  exact ⟨v,he.chosen.trans (by rw [hv];rfl),he.t.trans (by rw [hv])⟩

theorem Left.valid (he : Left F H h u r) (hc : Context F H P h) : u.f.Valid := by
  obtain ⟨v,hv,_⟩ := he.spec hc
  rw [hv]
  exact v.valid hc.cubic.anisotropic he.m_pos hc.cubic.leading hc.nonzero he.b_pos

theorem base_pos (hf : f.Valid) : 0 < f.base := by
  have ha := Int.natAbs_pos.mpr hf.ha
  have hh := Int.natAbs_pos.mpr hf.hh
  have hg := Int.natAbs_pos.mpr hf.hg
  have hq := Int.natAbs_pos.mpr hf.hQ
  unfold Frame.base Frame.B₀
  positivity

theorem Right.onColumn (he : Right F P u s) (hp : 0 < P) : OnColumn u.f P s := by
  have hl := Exchange.dyad_lower he.dd
  have hh := Exchange.dyad_upper hp.le he.dd
  rw [Nat.cast_mul] at hl hh
  exact ⟨hl,hh,he.cop⟩

theorem Right.p_pos (he : Right F P u s) : 0 < s.p :=
  Nat.pos_of_ne_zero (right_ne_zero_of_mul (Exchange.dyad_pos he.dd).ne')

end Expansion

end
end
end Cubics
