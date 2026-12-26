module

public import CubicDivisors.Seed
public import PrimeVariance.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact period of a nonunit step and a gcd bound for linear levels -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}

def common (q : ℕ) (j : ℤ) := q.gcd j.natAbs

def period (q : ℕ) (j : ℤ) := q / common q j

theorem common_pos (hq : 0 < q) (j : ℤ) : 0 < common q j :=
  Nat.gcd_pos_of_pos_left _ hq

theorem common_period (q : ℕ) (j : ℤ) : common q j * period q j = q :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)

theorem period_dvd (q : ℕ) (j : ℤ) : period q j ∣ q :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

theorem period_pos (hq : 0 < q) (j : ℤ) : 0 < period q j := by
  by_contra! h
  have he := common_period q j
  rw [Nat.eq_zero_of_le_zero h,mul_zero] at he
  omega

theorem period_le (q : ℕ) (j : ℤ) : period q j ≤ q := Nat.div_le_self ..

theorem period_cancel (hq : 0 < q) (j a : ℤ) :
    (j:ZMod q) * (a:ZMod q) = 0 ↔ (period q j:ℤ) ∣ a := by
  rw [←Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,←Int.natAbs_dvd_natAbs,
    ←Int.natAbs_dvd_natAbs (a := (period q j:ℤ)),Int.natAbs_natCast,Int.natAbs_natCast,
    Int.natAbs_mul]
  let g := common q j
  have hg : 0 < g := common_pos hq _
  have hh : g * (j.natAbs / g) = j.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have he : g * period q j = q := common_period ..
  have hc : (period q j).Coprime (j.natAbs / g) := Nat.coprime_div_gcd_div_gcd hg
  constructor
  · intro hm
    apply hc.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [←mul_assoc,hh,he]
    exact hm
  intro hm
  rw [←hh,mul_assoc]
  exact Nat.dvd_mul_of_div_dvd (Nat.gcd_dvd_left _ j.natAbs) (dvd_mul_of_dvd_right hm _)

theorem no_short_multiple (hq : 0 < q) (hb : 0 < b) (hu : b < period q j) :
    (b:ZMod q) * (j:ZMod q) ≠ 0 := by
  intro he
  rw [mul_comm,←Int.cast_natCast,period_cancel hq] at he
  exact Nat.not_dvd_of_pos_of_lt hb hu (by exact_mod_cast he)

theorem common_product (hq : 0 < q) (j C : ℤ) (hc : C ≠ 0) :
    common q (j*C) ≤ common q j * C.natAbs := by
  unfold common
  rw [Int.natAbs_mul]
  exact le_trans (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hq)
    (Nat.gcd_pos_of_pos_left _ hq)) (Nat.gcd_mul_right_dvd_mul_gcd ..))
    (Nat.mul_le_mul_left _ (Nat.gcd_le_right _ (Int.natAbs_pos.mpr hc)))

end
end
end Cubics
