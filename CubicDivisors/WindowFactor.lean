module

public import CubicDivisors.GridSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-sided averages of the characters on a centred grid -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

def window (r j : ℕ) (w h : ℤ) :=
  (∑ i ∈ range j, ec (mesh r) (h*((i:ℤ)+w))) / (j:ℂ)

theorem window_le (hj : 0 < j) (r : ℕ) (w h : ℤ) : ‖window r j w h‖ ≤ 1 := by
  rw [window,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : 0 < (j:ℝ)),one_mul]
  exact (norm_sum_le _ _).trans_eq (by simp)

theorem window_strong (hj : 0 < j) (hh : h ∈ modes r) (w : ℤ) :
    ‖window r j w h‖ * |(h:ℝ)| ≤ 2*mesh r / j := by
  have hn := mesh_pos r
  let S := ∑ i ∈ range j, ec (mesh r) (h*((i:ℤ)+w))
  have hs : ‖S‖ * ‖ec (mesh r) h - 1‖ ≤ 2 := by
    rw [← norm_mul,ec_geom]
    exact (norm_sub_le ..).trans_eq (by rw [norm_ec,norm_ec];norm_num)
  have ht := (mul_le_mul_of_nonneg_left (mode_chord hh) (norm_nonneg S)).trans hs
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (mesh r:ℝ))] at ht
  rw [window,norm_div,Complex.norm_natCast,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ht (by positivity)

def smoothed (r j : ℕ) (w : ℤ) (x : ℝ) :=
  ∑ h ∈ modes r, coeff r h * window r j w h * wave (h*x)

theorem smooth_grid (r j : ℕ) (w a : ℤ) :
    smoothed r j w ((a:ℝ)/mesh r) =
      (∑ i ∈ range j, series r (a + ((i:ℤ)+w))) / (j:ℂ) := by
  unfold smoothed series
  rw [sum_comm (s:=range j),sum_div]
  refine sum_congr rfl fun h _ => ?_
  have h₀ : wave (h*((a:ℝ)/mesh r)) = ec (mesh r) (h*a) := by
    rw [ec,Int.cast_mul,mul_div_assoc]
  rw [window,h₀,← mul_div_assoc,div_mul_eq_mul_div,mul_sum,sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add h a,ec_add]
  ring

def centre (r : ℕ) (x : ℝ) := Int.fract x - (residual r 0).re

def rounded (r : ℕ) (x : ℝ) := ⌊x * mesh r⌋

def gridPoint (r : ℕ) (x : ℝ) := (rounded r x:ℝ) / mesh r

def average (r j : ℕ) (w : ℤ) (x : ℝ) := (smoothed r j w (gridPoint r x)).re

theorem series_re (r : ℕ) (a : ℤ) :
    (series r a).re = centre r ((a:ℝ)/mesh r) := by
  have he := congrArg Complex.re (grid_series r a)
  rw [Complex.ofReal_re,Complex.add_re] at he
  unfold centre;linarith

theorem average_eq (r j : ℕ) (w : ℤ) (x : ℝ) :
    average r j w x =
      (∑ i ∈ range j, centre r (((rounded r x:ℝ)+(i+w:ℝ))/mesh r)) / j := by
  rw [average,gridPoint,smooth_grid,← Complex.ofReal_natCast,Complex.div_ofReal_re,
    Complex.re_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [series_re];push_cast;rfl

theorem centre_increase (r : ℕ) (h : x ≤ y) :
    centre r y ≤ centre r x + (y-x) := by
  have he : (⌊x⌋:ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.floor_mono h
  unfold centre Int.fract;linarith

end Interval

end
end
end Cubics
