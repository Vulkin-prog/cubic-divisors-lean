module

public import CubicDivisors.SignedHarmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Balancing the cost of separation against the length of a one-sided window -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

variable {H P X K δ C D : ℝ}

structure Smoothing (H B L δ : ℝ) (r j : ℕ) : Prop where
  high : 1 ≤ H
  top : (r:ℝ) ≤ H
  positive : 0 < j
  size : 0 ≤ B
  range : 0 ≤ L
  width : 0 < δ
  lower : B ≤ δ
  cubic : B^2 * L ≤ 2*δ^3
  long : (mesh r:ℝ)*δ ≤ j
  short : (j:ℝ)/mesh r ≤ 2*δ
  fine : 1 ≤ (j:ℝ)*δ

theorem balance {t u : ℝ} (hb : 0 ≤ B) (hl : 0 ≤ L) (hd : 0 < δ)
    (hb' : B ≤ δ) (hc : B^2*L ≤ 2*δ^3)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hu' : u ≤ 1) (hm : u*t*δ ≤ 2) :
    u*B*√(1+t*L) ≤ 3*δ := by
  have he : u^2*B^2 ≤ δ^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_of_le_one_left hb hu').trans hb') _
  have hf : u^2*t*δ ≤ 2 := by
    calc
      _ = u*(u*t*δ) := by ring
      _ ≤ 1*2 := mul_le_mul hu' hm (by positivity) zero_le_one
      _ = 2 := by ring
  have hg : u^2*t*(B^2*L) ≤ 4*δ^2 :=
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ u^2*t)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg δ)])
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith only [he,hg,sq_nonneg δ]

namespace Smoothing
variable (hs : Smoothing H B L δ r j)
include hs

theorem weighted (hh : h ∈ modes r) (w : ℤ) :
    ‖window r j w h‖*B*√(1+|(h:ℝ)| *L) ≤ 3*δ := by
  have hj := hs.positive
  have hd := hs.width
  refine balance hs.size hs.range hd hs.lower hs.cubic (abs_nonneg _) (norm_nonneg _)
    (window_le hj r w h) ((mul_le_mul_of_nonneg_right (window_strong hj hh w) hd.le).trans ?_)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (j:ℝ))]
  linarith [hs.long]

theorem precision (hh : h ∈ modes r) (w : ℤ) :
    ‖window r j w h‖*(8*|(h:ℝ)|/mesh r) ≤ 16*δ := by
  have hj := hs.positive
  have hn := mesh_pos r
  calc
    _ = ‖window r j w h‖*|(h:ℝ)| *(8/mesh r) := by ring
    _ ≤ (2*mesh r/j)*(8/mesh r) := mul_le_mul_of_nonneg_right (window_strong hj hh w)
      (by positivity)
    _ = 16/j := by field_simp;ring
    _ ≤ 16*δ := by rw [div_le_iff₀ (by positivity : 0 < (j:ℝ))];linarith [hs.fine]

end Smoothing

end Interval

end
end
end Cubics
