module

public import CubicDivisors.ExceptionalPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The combined weight and exact scale identities for one group -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks

open Cubics.Lattice Cubics.Summation
variable {f : Frame} {t₀ : ℕ} {S : Finset Line} {T : Finset Column}
variable {r : Line} {s : Column} {α : Line → ℂ} {β : Column → ℂ}
variable {n p m q V : ℕ} {x j : ℤ} {H H₁ P E R K L G ε : ℝ}

def loss (f : Frame) (H : ℝ) :=
  (f.l:ℝ)*√((f.Q₀:ℝ)*(H^3/f.Q.natAbs))

def amplitude (f : Frame) (H G : ℝ) := G * (H^3/f.Q.natAbs)

theorem loss_nonneg (hf : f.Valid) (H : ℝ) : 0 ≤ loss f H :=
  mul_nonneg (by exact_mod_cast hf.hl.le) (Real.sqrt_nonneg _)

theorem q0_pos (hf : f.Valid) : 0 < f.Q₀ := by
  have hh := Int.natAbs_pos.mpr hf.hc
  rw [(f.q_split hf.hc).product] at hh
  exact Nat.pos_of_ne_zero (left_ne_zero_of_mul hh.ne')

theorem q0_real (hf : f.Valid) : (1:ℝ) ≤ f.Q₀ := by exact_mod_cast q0_pos hf

theorem l_real (hf : f.Valid) : (1:ℝ) ≤ f.l := by exact_mod_cast (show 1 ≤ f.l from hf.hl)

theorem q_abs (hf : f.Valid) :
    (f.Q.natAbs:ℝ) = (f.l:ℝ)^3*f.Q₀*f.q := by
  have hl : (f.l.natAbs:ℝ) = f.l := by rw [cast_magnitude,abs_of_pos
    (by exact_mod_cast hf.hl)]
  rw [Frame.scale,Int.natAbs_mul,Int.natAbs_pow,(f.q_split hf.hc).product,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_pow,hl,mul_assoc]

theorem loss_identity (hf : f.Valid) (hH : 0 < H) :
    (loss f H)^2*f.l*f.q = H^3 := by
  have hl := l_real hf
  have hw := q0_pos hf
  have hq := hf.hq
  rw [loss,mul_pow,Real.sq_sqrt (by positivity),q_abs hf]
  field_simp

theorem star_ge (hf : f.Valid) : f.q ≤ f.star :=
  Nat.le_of_dvd hf.hstar (dvd_mul_right ..)

theorem mod_size (hf : f.Valid) :
    (f.N:ℝ)*f.l = (f.a.natAbs:ℝ)*f.e*f.Q.natAbs*f.b := by
  have hs := congrArg Int.natAbs f.signed
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul] at hs
  have hel : (f.l.natAbs:ℝ) = f.l := by rw [cast_magnitude,abs_of_pos (by exact_mod_cast hf.hl)]
  have hee : (f.e.natAbs:ℝ) = f.e := by rw [cast_magnitude,abs_of_pos (by exact_mod_cast hf.he)]
  rw [f.size hf.hc,Nat.cast_mul,← hel,← hee,mul_right_comm,← Nat.cast_mul,hs]
  push_cast
  ring

structure Sizes (f : Frame) (H G : ℝ) : Prop where
  hg : 1 ≤ G
  l : (f.l:ℝ) ≤ 2*H
  idx : (f.Q.natAbs:ℝ) ≤ G*H^3
  vol : (f.V:ℝ) ≤ G*(f.l:ℝ)^2*f.Q₀*f.b
  star : (f.star:ℝ) ≤ G*H^3*f.b

theorem Sizes.amp (h : Sizes f H G) (hf : f.Valid) : 1 ≤ amplitude f H G := by
  rw [amplitude,← mul_div_assoc,one_le_div (by exact_mod_cast Int.natAbs_pos.mpr hf.hQ)]
  exact h.idx

theorem Sizes.pos (h : Sizes f H G) (hf : f.Valid) (hh : 1 ≤ H) :
    1 ≤ G * loss f H :=
  price_pos hh h.hg (l_real hf) (q0_real hf) (by exact_mod_cast Int.natAbs_pos.mpr hf.hQ) h.idx

theorem Sizes.outside (h : Sizes f H G) (hf : f.Valid) (hh : 1 ≤ H)
    (hp : 1 ≤ P) (hP : P ≤ H) (hn : ¬ Normal f H P) :
    1 ≤ 2*G^2*f.b*loss f H*errorSize H P := by
  by_cases hb : P ≤ G*f.b
  · exact large_column hh hp hb (h.pos hf hh)
  have hg := h.hg
  have hb' : (1:ℝ) ≤ f.b := by exact_mod_cast hf.hb
  have ht := le_mul_of_one_le_left (show 0 ≤ (f.b:ℝ) by positivity) hg
  have h₁ : (f.b:ℝ) ≤ P := ht.trans (not_le.mp hb).le
  have h₂ : (jump f:ℝ) ≤ H := (Nat.cast_le.mpr (jump_le hf)).trans (h₁.trans hP)
  have h₃ : (f.star:ℝ) ≤ H^4 := by
    refine h.star.trans ?_
    rw [mul_right_comm,pow_succ' H 3]
    exact mul_le_mul_of_nonneg_right ((not_le.mp hb).le.trans hP) (by positivity)
  have hq : (f.star:ℝ) < P/f.b := not_le.mp fun e => hn ⟨h₂,h₁,e,h₃⟩
  have hq' := (Nat.cast_le (α := ℝ) |>.mpr (star_ge hf)).trans
    (hq.le.trans ((div_le_self (by linarith) hb').trans hP))
  exact small_core hh hp hg hb' (loss_nonneg hf H) h.l (by exact_mod_cast hf.hq)
    hq' (loss_identity hf (by linarith))

theorem amplitude_loss (hf : f.Valid) (hg : 1 ≤ G) :
    √(amplitude f H G)*(f.l:ℝ)*√(f.Q₀:ℝ) ≤ G*loss f H := by
  rw [amplitude,loss,Real.sqrt_mul (by positivity),Real.sqrt_mul (Nat.cast_nonneg _)]
  have he := l_real hf
  calc
    _ ≤ G*√(H^3/f.Q.natAbs)*(f.l:ℝ)*√(f.Q₀:ℝ) := by
      gcongr; exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    _ = _ := by ring

end Blocks

end
end
end Cubics
