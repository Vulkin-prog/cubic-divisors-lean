module

public import CubicDivisors.ReciprocalBilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The multiplicity of a nonunit multiplier in a complete sum -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

open scoped ComplexConjugate
variable [NeZero q] {S : Finset ℕ} {u : ℕ → ZMod q} {α β γ : ℕ → ℂ}

omit [NeZero q] in
theorem common_unit (hl : IsUnit (B:ZMod q)) (j : ℤ) :
    common q (B*j) = common q j := by
  have hh : IsUnit (B.natAbs:ZMod q) := by
    rw [←Int.cast_natCast,Int.natCast_natAbs]
    rcases abs_choice B with h|h
    · rwa [h]
    rw [h,Int.cast_neg]
    exact hl.neg
  unfold common
  rw [Int.natAbs_mul]
  exact ((ZMod.isUnit_iff_coprime _ _).mp hh).gcd_mul_left_cancel_right _

theorem multiplier_fibres (j : ℤ) (s : ZMod q) :
    (univ.filter fun z : ZMod q ↦ (j:ZMod q) * z = s).card ≤ common q j := by
  have hp := period_pos (NeZero.pos q) j
  let m := period q j
  refine le_trans (card_le_card_of_injOn (fun z : ZMod q ↦ z.val / m)
    (t:=range (common q j)) ?_ ?_) (card_range _).le
  · intro z _
    change z.val / period q j ∈ range (common q j)
    rw [mem_range,Nat.div_lt_iff_lt_mul hp,common_period]
    exact ZMod.val_lt _
  intro x hx y hy he
  have hh : (j:ZMod q)*((((x.val:ℤ)-y.val):ℤ):ZMod q) = 0 := by
    simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,mul_sub,
      (mem_filter.mp hx).2,(mem_filter.mp hy).2,sub_self]
  have hd := (period_cancel (NeZero.pos q) j _).mp hh
  have ha := Nat.div_add_mod x.val m
  have hb := Nat.div_add_mod y.val m
  change x.val / m = y.val / m at he
  rw [he] at ha
  have hu := Nat.mod_lt x.val hp
  have hv := Nat.mod_lt y.val hp
  apply ZMod.val_injective
  by_contra hn
  have hg := Nat.le_of_dvd (show 0 < ((x.val:ℤ)-y.val).natAbs by omega)
    (show m ∣ ((x.val:ℤ)-y.val).natAbs by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  dsimp only [m] at ha hb hg
  omega

theorem scaled_sum (j : ℤ) (F : ZMod q → ℝ) (hF : ∀ s, 0 ≤ F s) :
    (∑ z : ZMod q, F (j*z)) ≤ (common q j:ℝ) * ∑ z, F z := by
  rw [←sum_fiberwise univ (fun z : ZMod q ↦ (j:ZMod q)*z)
    (fun z ↦ F ((j:ZMod q)*z)),mul_sum]
  refine sum_le_sum fun s _ ↦ ?_
  refine le_trans (le_of_eq (sum_congr rfl fun z hz ↦ congrArg F
    (show (j:ZMod q)*z = s from (mem_filter.mp hz).2))) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (multiplier_fibres j s)) (hF _)

theorem wave_multiplied (S : Finset ℕ) (u : ℕ → ZMod q) (γ : ℕ → ℂ)
    (a : ZMod q) (j : ℤ) (s : ZMod q) :
    wave S u γ (a*j) s = wave S u γ a (j*s) := by
  unfold wave phase
  simp only [mul_assoc,mul_left_comm (j:ZMod q)]

theorem fourth_multiplied (ha : IsUnit a) (j : ℤ) (u : ℕ → ZMod q)
    (hγ : ∀ x ∈ S, ‖γ x‖ ≤ 1) :
    (∑ s : ZMod q, ‖wave S u γ (a*j) s‖^4) ≤
      common q j * (q * energy S u) := by
  simp_rw [wave_multiplied]
  exact (scaled_sum j (fun s : ZMod q ↦ ‖wave S u γ a s‖^4) (by intros;positivity)).trans
    (mul_le_mul_of_nonneg_left (fourth_moment ha u hγ) (by positivity))

end
end
end Cubics
