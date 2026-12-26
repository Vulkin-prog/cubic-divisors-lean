module

public import CubicDivisors.Sizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The norm quotient and content divisor have bounded range -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

variable {B C D u v t x z a m e g k l s : ℤ}
variable {H : ℝ} {M q : ℕ}

namespace Rep
variable (r : Rep B C D M x H)

theorem small_u : |(r.u:ℝ)| ≤ 2*(H/r.l) := by
  have hp : (0:ℝ) < r.l := by exact_mod_cast r.pos
  have hu := r.short.hu
  rw [Int.cast_mul, abs_mul, abs_of_pos hp, mul_comm] at hu
  rwa [← mul_div_assoc,le_div_iff₀ hp]

theorem small_v : |(r.v:ℝ)| ≤ 2*(H/r.l) := by
  have hp : (0:ℝ) < r.l := by exact_mod_cast r.pos
  have hv := r.short.hv
  rw [Int.cast_mul, abs_mul, abs_of_pos hp, mul_comm] at hv
  rwa [← mul_div_assoc,le_div_iff₀ hp]

theorem bound_l : (r.l:ℝ) ≤ 2*H := by
  have h : r.l ≤ |r.l*r.u| ∨ r.l ≤ |r.l*r.v| := by
    rcases r.short.nz with h|h
    · exact Or.inl (Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr (dvd_mul_right ..)))
    · exact Or.inr (Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr (dvd_mul_right ..)))
  rcases h with h|h
  · exact le_trans (by exact_mod_cast h) r.short.hu
  · exact le_trans (by exact_mod_cast h) r.short.hv

theorem bound_core : |(r.core:ℝ)| ≤ idxPrice B C D * (H/r.l)^3 :=
  idx_size B C D r.small_u r.small_v

theorem bound_Q : |(r.Q:ℝ)| ≤ idxPrice B C D * H^3 :=
  idx_size B C D r.short.hu r.short.hv

theorem bound_W : |(r.W:ℝ)| ≤ cramerPrice B C D * H^3 :=
  cramer_size B C D r.short.hu r.short.hv r.short.ht

theorem bound_g (hH : 0 < H) (hM : H^3 ≤ M) :
    |(r.g:ℝ)| ≤ normPrice B C D := by
  have h := norm_size B C D r.short.hu r.short.hv r.short.ht
  rw [r.norm, Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M)] at h
  exact le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left hM (abs_nonneg _)).trans h) (by positivity : 0 < H^3)

theorem bound_e (hH : 0 < H) (hM : H^3 ≤ M) : (r.e:ℝ)^2 ≤ normPrice B C D := by
  have hm : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have he := Int.le_of_dvd (abs_pos.mpr r.nz)
    ((dvd_abs _ _).mpr (r.e_sq (by exact_mod_cast hm.ne')))
  exact le_trans (by exact_mod_cast he) (r.bound_g hH hM)

theorem recover (hg : normA B C D (r.l*r.u) (r.l*r.v) r.t = r.g * m) :
    (M : ℤ) = m := mul_left_cancel₀ r.nz (r.norm.symm.trans hg)

end Rep

end Lattice

end
end
end Cubics
