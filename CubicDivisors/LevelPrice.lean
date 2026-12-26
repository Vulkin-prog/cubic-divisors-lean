module

public import CubicDivisors.KeySum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact weight of a fixed primitive direction -/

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

def levels (f : Frame) := (f.g,f.e)
def level (f : Frame) := f.l.natAbs
def direction (f : Frame) := (f.u,f.v)
def supportN (F : ℤ[X]) (h : ℤ) (j : ℤ × ℤ) := 6*(lead F).natAbs*j.1.natAbs*h.natAbs

namespace Fits
variable (hf : Fits F H h A f)
include hf

theorem level_eq (hl : level f = l) : f.l = (l:ℤ) := by
  rw [← hl,level,Int.natCast_natAbs,abs_of_pos hf.valid.hl]

theorem real_level (hl : level f = l) : (f.l:ℝ) = l := by rw [hf.level_eq hl,Int.cast_natCast]

theorem level_size (hl : level f = l) : 0 < l ∧ (l:ℝ) ≤ 2*H :=
  ⟨by rw [← hl];exact Int.natAbs_pos.mpr hf.valid.hl.ne', by rw [← hf.real_level hl];exact hf.l⟩

theorem support_eq (hj : levels f = j) : f.B₀ = supportN F h j := by
  rw [← hj,Frame.B₀,hf.freq,hf.coeff];rfl

theorem value_eq (hk : direction f = k) :
    f.core.natAbs = value (quad F) (lin F) (const F) k := by
  rw [← hk,Frame.core,hf.B,hf.C,hf.D];rfl

theorem abs_idx (hl : level f = l) (hk : direction f = k) :
    f.Q.natAbs = l^3 * value (quad F) (lin F) (const F) k := by
  rw [Frame.scale,Int.natAbs_mul,Int.natAbs_pow,hf.value_eq hk,← hl];rfl

theorem price_id (hj : levels f = j) (hl : level f = l) (hk : direction f = k) :
    loss f H = (l:ℝ)*pricePair (quad F) (lin F) (const F) (supportN F h j) (H/l) k := by
  rw [loss,hf.real_level hl,hf.abs_idx hl hk,Frame.Q₀,hf.support_eq hj,hf.value_eq hk,
    Nat.cast_mul,Nat.cast_pow,pricePair,div_pow,div_div]
  rfl

theorem in_range (ha : Constant F A) (hh : 1 ≤ H) (hl : level f = l) (hk : direction f = k) :
    PairRange (quad F) (lin F) (const F) (H/l) A (scaleTop A H) k := by
  have h₀ : (l:ℝ) ≥ 1 := by rw [← hf.real_level hl];exact l_real hf.valid
  have h₁ := div_le_self (by linarith : 0 ≤ H) h₀
  refine ⟨by rw [← hk];exact hf.valid.hp,?_,?_,?_,?_⟩
  · rw [← hk,← hf.real_level hl];exact hf.small
  · rw [← hf.value_eq hk];exact Int.natAbs_pos.mpr hf.valid.hc
  · rw [← hf.value_eq hk,← hf.real_level hl];exact hf.core
  · rw [← hf.value_eq hk]
    refine hf.core.trans (le_trans ?_ (scaleTop_cubic ha.large hh))
    rw [hf.real_level hl]
    have := ha.one
    gcongr

end Fits

end Expansion

end
end
end Cubics
