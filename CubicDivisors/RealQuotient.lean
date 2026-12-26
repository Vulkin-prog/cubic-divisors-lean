module

public import CubicDivisors.PeriodicFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed index forms and the real part of the phase -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

namespace Frame
variable {f : Frame} {t z z₁ θ : ℤ} {M p : ℕ}

variable {k k₁ : ℤ}

def Division (f : Frame) (M : ℕ) (t z k : ℤ) :=
  f.l*M*k = f.e * (f.Q * (f.a*z) - f.W t)

theorem change_lift (hf : f.Valid) (hm : 0 < M) (hz : z₁ ≡ z [ZMOD ((M*f.b:ℕ):ℤ)])
    (hk : f.Division M t z k) (hk₁ : f.Division M t z₁ k₁) :
    f.signFreq*k ≡ f.signFreq*k₁ [ZMOD (f.N:ℤ)] := by
  obtain ⟨i,hi⟩ := hz.dvd
  rw [Nat.cast_mul] at hi
  have he : k - k₁ = f.Fq * f.b * i := by
    apply mul_left_cancel₀ (mul_ne_zero hf.hl.ne' (by positivity : (M:ℤ) ≠ 0))
    rw [mul_sub,hk,hk₁]
    linear_combination f.e*f.Q*f.a*hi - M*f.b*i*f.signed
  apply Int.ModEq.mul_left
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,he,f.size hf.hc,Nat.cast_mul]
  exact ⟨f.Fq.sign*i, by conv_lhs => lhs; lhs; rw [← Int.sign_mul_natAbs f.Fq]
                         ring⟩

theorem clear (hf : f.Valid) (hk : f.Division M t z k) :
    (f.Fq.natAbs:ℤ)*(f.a*f.Q*z - f.W t) = f.Fq.sign*f.a*f.Q*M*k := by
  rw [← Int.sign_mul_self f.Fq]
  apply mul_left_cancel₀ hf.hl.ne'
  unfold Division at hk
  linear_combination f.Fq.sign*(f.a*f.Q*z-f.W t)*f.signed - f.Fq.sign*f.a*f.Q*hk

def slow (f : Frame) (M : ℕ) (t : ℤ) (P : ℝ) :=
  (f.h:ℝ) * f.W t / (f.a*f.Q*(M:ℝ)*P)

theorem real_split (hf : f.Valid) (hm : 0 < M) (hp : 0 < p) (hk : f.Division M t z k)
    {P : ℝ} (hP : 0 < P) :
    ec (M*(f.b*p)) (f.h*z) =
      Separation.wave (f.slow M t P * (P/((f.b:ℝ)*p))) *
        ec (f.N*p) (f.signFreq*k) := by
  rw [ec,ec,← wave_add,slow,signFreq,f.size hf.hc]
  congr 1
  push_cast
  have hc := congrArg (Int.cast : ℤ → ℝ) (clear hf hk)
  push_cast at hc
  have ha : (f.a:ℝ) ≠ 0 := by exact_mod_cast hf.ha
  have hq : (f.Q:ℝ) ≠ 0 := by exact_mod_cast hf.hQ
  have hF := Int.natAbs_pos.mpr hf.hF
  have hb := hf.hb
  rw [← show (f.Fq.natAbs:ℝ) = |(f.Fq:ℝ)| by rw [Nat.cast_natAbs,Int.cast_abs]] at hc
  field_simp
  linear_combination (f.h:ℝ)*hc

end Frame

end Lattice

end
end
end Cubics
