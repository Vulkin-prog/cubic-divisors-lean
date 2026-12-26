module

public import CubicDivisors.Admissible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling all arithmetic parameters by one polynomial scale -/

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

namespace Fits
variable (hf : Fits F H h A f) (ha : Constant F A)
include hf ha

theorem sizes (hh : 1 ≤ H) : Sizes f H (A^3) := by
  have he := ha.one
  have hv := hf.valid
  have hl := l_real hv
  have hp : (0:ℝ) < f.e := by exact_mod_cast hv.he
  have h₀ : (f.a.natAbs:ℝ) ≤ A := by rw [hf.coeff];exact ha.a
  have hs : A ≤ A^3 := by simpa using pow_le_pow_right₀ he (by decide : 1 ≤ (3:ℕ))
  refine ⟨one_le_pow₀ he,hf.l,hf.idx.trans (mul_le_mul_of_nonneg_right hs
    (by positivity)),?_,?_⟩
  · have he' : (f.e.natAbs:ℝ) = f.e := by rw [cast_magnitude,abs_of_pos hp]
    have hl' : (f.l.natAbs:ℝ) = f.l := by rw [cast_magnitude,abs_of_pos (by linarith)]
    simp only [Frame.V,Nat.cast_mul,Nat.cast_pow,he',hl']
    have hv' : (f.a.natAbs:ℝ)*f.e ≤ A^3 :=
      (mul_le_mul h₀ hf.e hp.le (by positivity)).trans (by nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg A)])
    gcongr
  calc
    _ ≤ (f.N:ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hv.hN hv.star_N)
    _ ≤ (f.N:ℝ)*f.l := le_mul_of_one_le_right (by positivity) hl
    _ = _ := mod_size hv
    _ ≤ A*A*(A*H^3)*f.b := by have := hf.e;have := hf.idx;gcongr
    _ = _ := by ring

theorem base (hc : Context F H P h) : (f.base:ℝ) ≤ scaleTop A H := by
  have h₁ := ha.large
  have h₂ := hc.H_pos
  have h₃ := hf.g
  have h₄ := hc.freq4
  have h₅ := ha.a
  have h₆ := hf.idx
  calc
    _ = 6*((lead F).natAbs:ℝ)*f.g.natAbs*h.natAbs*f.Q.natAbs := by
      simp only [Frame.base,Frame.B₀,Nat.cast_mul,Nat.cast_ofNat,hf.coeff,hf.freq]
    _ ≤ A*A*A*H^4*(A*H^3) := by gcongr
    _ = _ := by unfold scaleTop;ring

omit ha in
theorem B₀_pos : 0 < f.B₀ :=
  Nat.pos_of_ne_zero (left_ne_zero_of_mul (base_pos hf.valid).ne')

theorem B₀_le (hc : Context F H P h) : (f.B₀:ℝ) ≤ scaleTop A H :=
  (Nat.cast_le.mpr (Nat.le_of_dvd (base_pos hf.valid) (dvd_mul_right ..))).trans
    (hf.base ha hc)

end Fits

end Expansion

end
end
end Cubics
