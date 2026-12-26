module

public import CubicDivisors.FromRoot
public import CubicDivisors.OriginalCubic
public import CubicDivisors.ExchangeBound
public import CubicDivisors.RealSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rows, columns and arithmetic progressions of representatives -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks

structure Line where
  m : ℕ
  z : ℕ
  t : ℤ
  k : ℤ
  deriving DecidableEq

structure Column where
  p : ℕ
  θ : ℕ
  deriving DecidableEq

open Cubics.Lattice Cubics.Summation
variable {f : Frame} {t₀ : ℕ} {S : Finset Line} {T : Finset Column}
variable {r : Line} {s : Column} {α : Line → ℂ} {β : Column → ℂ}
variable {n p m q V : ℕ} {x j : ℤ} {H H₁ P E R K L G ε : ℝ}

def jump (f : Frame) := rad f.base f.b

theorem jump_pos (f : Frame) : 0 < jump f := rad_pos ..

theorem jump_le (hf : f.Valid) : jump f ≤ f.b :=
  Nat.le_of_dvd hf.hb (rad_dvd ..)

theorem jump_unit (hf : f.Valid) : IsUnit ((jump f:ℕ) : ZMod f.star) := by
  have he := (rad_unit f.base f.b).symm
  have hd : f.q ∣ f.base := by
    refine dvd_mul_of_dvd_right ?_ _
    rw [Frame.scale,Int.natAbs_mul,(f.q_split hf.hc).product]
    exact dvd_mul_of_dvd_right (dvd_mul_left ..) _
  have hh := he.of_dvd_right hd
  exact (ZMod.isUnit_iff_coprime ..).mpr (hh.mul_right
    ((f.V_split hf.hV).onPart.coprime hh))

def position (f : Frame) (t₀ : ℕ) (r : Line) := (r.t-t₀) / (jump f:ℤ)

def time (f : Frame) (t₀ : ℕ) (x : ℤ) := (t₀:ℤ)+(jump f:ℤ)*x

def low (f : Frame) (t₀ : ℕ) (H : ℝ) := (-2*H-t₀)/(jump f:ℝ)
def high (f : Frame) (t₀ : ℕ) (H : ℝ) := (2*H-t₀)/(jump f:ℝ)

theorem length (f : Frame) (t₀ : ℕ) (H : ℝ) :
    high f t₀ H - low f t₀ H = 4*(H/jump f) := by unfold low high;ring

structure OnLine (f : Frame) (t₀ : ℕ) (H : ℝ) (r : Line) : Prop where
  row : f.Row r.m r.t r.z r.k
  tclass : (t₀:ℤ) ≡ r.t [ZMOD (jump f:ℤ)]
  ht : |(r.t:ℝ)| ≤ 2*H
  hm : H^3 < (r.m:ℝ)

structure OnColumn (f : Frame) (P : ℝ) (s : Column) : Prop where
  lo : P < (f.b:ℝ)*s.p
  hi : (f.b:ℝ)*s.p ≤ 2*P
  cop : s.p.Coprime (f.base*f.b)

theorem OnLine.time_eq (h : OnLine f t₀ H r) : time f t₀ (position f t₀ r) = r.t := by
  rw [time,position,Int.mul_ediv_cancel' h.tclass.dvd,add_sub_cancel]

theorem OnLine.bounds (h : OnLine f t₀ H r) :
    low f t₀ H ≤ position f t₀ r ∧ (position f t₀ r:ℝ) ≤ high f t₀ H := by
  have ht := abs_le.mp h.ht
  rw [← h.time_eq,time,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at ht
  have hp : (0:ℝ) < jump f := by exact_mod_cast jump_pos f
  rw [low,high,div_le_iff₀ hp,le_div_iff₀ hp]
  constructor <;> linarith

theorem OnColumn.pos (hs : OnColumn f P s) (hp : 0 < P) : 0 < s.p := by
  by_contra! h
  have := hs.lo
  rw [show s.p = 0 by omega] at this
  simp at this
  linarith

end Blocks

end
end
end Cubics
