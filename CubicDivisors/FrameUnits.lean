module

public import CubicDivisors.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coprimality and the size of the lifted modulus -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

namespace Frame
variable {f : Frame} {t z z₁ θ : ℤ} {M p : ℕ}

structure Valid (f : Frame) : Prop where
  ha : f.a ≠ 0
  hh : f.h ≠ 0
  hb : 0 < f.b
  hc : f.core ≠ 0
  hp : IsCoprime f.u f.v
  hl : 0 < f.l
  he : 0 < f.e
  hg : f.g ≠ 0
  eg : f.e ∣ f.g

namespace Valid
variable (h : f.Valid)
include h

theorem hQ : f.Q ≠ 0 := by
  rw [scale]
  exact mul_ne_zero (pow_ne_zero _ h.hl.ne') h.hc

theorem hF : f.Fq ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero h.ha h.he.ne') (pow_ne_zero _ h.hl.ne')) h.hc

theorem hN : 0 < f.N := by
  rw [f.size h.hc]
  exact Nat.mul_pos (Int.natAbs_pos.mpr h.hF) h.hb

theorem hq : 0 < f.q := Nat.pos_of_ne_zero (left_ne_zero_of_mul h.hN.ne')
theorem hV : 0 < f.V := Nat.pos_of_ne_zero (right_ne_zero_of_mul h.hN.ne')

theorem hstar : 0 < f.star := by
  have hp := h.hV
  rw [(f.V_split hp).product] at hp
  exact Nat.mul_pos h.hq (Nat.pos_of_ne_zero (left_ne_zero_of_mul hp.ne'))

theorem g_unit : IsCoprime f.g (f.q:ℤ) := by
  have hs := (f.q_split h.hc).rest
  simp only [B₀,Nat.coprime_mul_iff_right] at hs
  exact natAbs_coprime.mpr hs.1.2.symm

theorem num_unit : IsCoprime f.num (f.q:ℤ) := by
  have hs := (f.q_split h.hc).rest
  simp only [B₀,Nat.coprime_mul_iff_right] at hs
  have hv := (index_coprime h.hp f.B f.C f.D).symm.of_isCoprime_of_dvd_right
    (f.q_dvd h.hc)
  have he := h.g_unit.of_isCoprime_of_dvd_left h.eg
  have hu : IsCoprime f.signFreq (f.q:ℤ) := by
    rw [natAbs_coprime,signFreq,Int.natAbs_mul,Int.natAbs_sign,ite_eq_right h.hF,one_mul]
    exact hs.2.symm
  exact hu.mul_left ((he.mul_left hv).mul_left h.g_unit)

theorem coeff_unit : IsUnit (f.coeff : ZMod f.star) := by
  have hv := f.V_split h.hV
  exact unit_cast (long_coprime hv.onPart hv.rest h.num_unit)

theorem controls : f.Fq.natAbs ∣ f.base := by
  rw [Fq,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,
    base,B₀,scale,Int.natAbs_mul,Int.natAbs_pow,mul_assoc _ (f.l.natAbs^2)]
  apply mul_dvd_mul
  · have hg := mul_dvd_mul (dvd_mul_left f.a.natAbs 6) (Int.natAbs_dvd_natAbs.mpr h.eg)
    exact hg.trans (dvd_mul_right _ _)
  · exact mul_dvd_mul (pow_dvd_pow _ (by decide : 2 ≤ 3)) (dvd_refl _)

theorem p_unit (hp : p.Coprime (f.base*f.b)) : p.Coprime f.N := by
  rw [f.size h.hc]
  exact hp.of_dvd_right (mul_dvd_mul h.controls (dvd_refl _))

theorem star_N : f.star ∣ f.N := by
  unfold N star
  rw [(f.V_split h.hV).product,← mul_assoc]
  exact dvd_mul_right ..

end Valid

end Frame

end Lattice

end
end
end Cubics
