module

public import CubicDivisors.FixedConstants
public import CubicDivisors.Rectangularization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The original parameters satisfy the common size and phase bounds -/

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

structure Fits (F : ℤ[X]) (H : ℝ) (h : ℤ) (A : ℝ) (f : Frame) : Prop where
  valid : f.Valid
  B : f.B = quad F
  C : f.C = lin F
  D : f.D = const F
  coeff : f.a = lead F
  freq : f.h = h
  g : (f.g.natAbs:ℝ) ≤ A
  e : (f.e:ℝ) ≤ A
  l : (f.l:ℝ) ≤ 2*H
  idx : (f.Q.natAbs:ℝ) ≤ A*H^3
  b : (f.b:ℝ) ≤ 2*H
  small : |(f.v:ℝ)| ≤ 2*(H/f.l)
  core : (f.core.natAbs:ℝ) ≤ A*(H/f.l)^3

theorem Right.b_le (hs : Right F P u s) (hp : 0 < P) : (u.f.b:ℝ) ≤ 2*P := by
  have he : u.f.b ≤ u.f.b*s.p :=
    Nat.le_of_dvd (Exchange.dyad_pos hs.dd) (dvd_mul_right ..)
  exact (Nat.cast_le.mpr he).trans (Exchange.dyad_upper hp.le hs.dd)

theorem fits (hc : Context F H P h) (ha : Constant F A) (hu : u ∈ keys F H P h) :
    Fits F H h A u.f := by
  obtain ⟨⟨r,hr⟩,s,hs⟩ := mem_keys hc hu
  obtain ⟨v,hv,_⟩ := hr.spec hc
  have hh := hc.H_pos
  have hm := (Exchange.dyad_lower hr.dm).le
  have hl := v.pos
  have he : (v.e:ℝ) ≤ A := by
    have hu := (v.bound_e hh hm).trans ha.norm
    have hx : (1:ℝ) ≤ v.e := by exact_mod_cast (show 1 ≤ v.e from v.e_pos)
    nlinarith
  refine ⟨hr.valid hc,by rw [hv];rfl,by rw [hv];rfl,by rw [hv];rfl,by rw [hv];rfl,
    by rw [hv];rfl,?_,by rw [hv];exact he,by rw [hv];exact v.bound_l,?_,
    (hs.b_le hc.pos).trans (by linarith [hc.le]),by rw [hv];exact v.small_v,?_⟩
  · rw [hv,cast_magnitude]
    exact (v.bound_g hh hm).trans ha.norm
  · rw [hv,cast_magnitude]
    exact v.bound_Q.trans (mul_le_mul_of_nonneg_right ha.index (by positivity))
  · rw [hv,cast_magnitude]
    exact v.bound_core.trans (mul_le_mul_of_nonneg_right ha.index
      (by positivity : 0 ≤ (H/v.l)^3))

theorem Left.slow (hr : Left F H h u r) (hc : Context F H P h) (ha : Constant F A) :
    |u.f.slow r.m r.t P| ≤ amplitude u.f H (A^3) := by
  have hf := hr.valid hc
  obtain ⟨v,hv,ht⟩ := hr.spec hc
  have hh := hc.H_pos
  have hp := hc.pos
  have hm := hr.m_pos
  have hA := ha.one
  have hw : |(u.f.W r.t:ℝ)| ≤ A*H^3 := by
    rw [hv,ht]
    exact v.bound_W.trans (mul_le_mul_of_nonneg_right ha.cramer (by positivity))
  have hz : |(u.f.h:ℝ)| ≤ H^3*P := by rw [hv];exact hc.freq
  have hl : 1 ≤ |(u.f.a:ℝ)| := by exact_mod_cast Int.one_le_abs hf.ha
  have hq : 0 < (u.f.Q.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hf.hQ
  rw [Frame.slow,abs_div,abs_mul,abs_mul,abs_mul,abs_mul,← cast_magnitude u.f.Q,
    abs_of_pos hp,abs_of_pos (by positivity : 0 < (r.m:ℝ))]
  calc
    _ ≤ (H^3*P)*(A*H^3)/(1*u.f.Q.natAbs*H^3*P) := by
      apply div_le_div₀ (by positivity) (mul_le_mul hz hw (abs_nonneg _) (by positivity))
        (by positivity)
      have hd := (hr.line hc).hm.le
      gcongr
    _ = A * (H^3/u.f.Q.natAbs) := by field_simp
    _ ≤ amplitude u.f H (A^3) :=
      mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_right₀ hA (by decide : 1 ≤ (3:ℕ))) (by positivity)

end Expansion

end
end
end Cubics
