module

public import CubicDivisors.BinaryRectangles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorption of the number of dyadic rectangles by two small powers -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mass

open PolynomialVisits Cubics.Summation Cubics.PrimeAverage Filter
open scoped Topology Polynomial

variable {F : ℤ[X]} {X Y Z H M R T B C K a b r s t x y ε : ℝ}
variable {p q n m d k j : ℕ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {U : Finset ι}
variable {A : ι → Finset ℕ} {v u : ι → ℕ} {lo hi : ι → ℝ}

open Cubics.Interval Cubics.Expansion Cubics.Blocks

variable {P : ℝ} {β : ℕ → ℕ → ℂ} {S T₀ : Finset ℕ}

def multiplier (ε : ℝ) := (1+1/log 2)*(1+1/ε)

theorem scales_small (hz : 1 < Z) (hε : 0 < ε) (r : ℝ) :
    ((scales Z r).card:ℝ) ≤ multiplier ε*Z^ε := by
  have he := log_cost hε hz.le le_rfl
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ht := log_pos hz
  have hu : 1+log Z/log 2 ≤ (1+1/log 2)*(1+log Z) := by
    rw [div_eq_mul_inv,one_div]
    linarith [inv_pos.mpr hl]
  rw [multiplier,mul_assoc]
  exact (scales_bound hz r).trans (hu.trans (mul_le_mul_of_nonneg_left he (by positivity)))

theorem all_scales {f : ℕ → ℕ → ℝ} (hz : 1 < Z) (hε : 0 < ε) (hc : 0 ≤ C)
    (he : ∀ k ∈ scales Z r, ∀ j ∈ scales Z s,
      |f k j| ≤ C*Z^ε*Z^liftRate r s) :
    |∑ k ∈ scales Z r, ∑ j ∈ scales Z s, f k j| ≤
      (C*multiplier ε ^ 2)*Z^(3*ε+liftRate r s) := by
  have h₀ : 0 < Z := by linarith
  have hm : 0 ≤ multiplier ε := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold multiplier;positivity
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun k hk => (abs_sum_le_sum_abs ..).trans (sum_le_sum (he k hk)))).trans ?_)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  calc
    _ ≤ multiplier ε*Z^ε*(multiplier ε*Z^ε*(C*Z^ε*Z^liftRate r s)) := by
      gcongr <;> exact scales_small hz hε _
    _ = _ := by
      rw [Real.rpow_add h₀,show 3*ε = ε*↑(3:ℕ) by push_cast;ring,rpow_mul_natCast h₀.le]
      ring

theorem beyond_box (hf : Cubic F) (hc : 1 ≤ C) (hs : Sides lo hi)
    (hi' : i ∉ U) (hu : U.Nonempty) (hr : (∑ j ∈ U, hi j) ≤ 1)
    (hl : rate (∑ j ∈ U, hi j) (hi i) < 1) : BoxLimit F C (insert i U) lo hi := by
  let r := ∑ j ∈ U, hi j
  let s := hi i
  let ε := (1-rate r s)/6
  have hε : 0 < ε := by unfold ε r s;linarith
  obtain ⟨D,hD,h⟩ := local_rectangles hf hε U
  have he : 3*ε+liftRate r s < 1 := by unfold ε liftRate r s;linarith
  refine from_error hf (by positivity) hs he (B:=D*multiplier ε ^ 2) ?_
  filter_upwards [eventually_ge_atTop 2] with X hx
  have hx' : X ≤ C*X := le_mul_of_one_le_left (by positivity) hc
  have hz : 2 ≤ C*X := hx.trans hx'
  have hz' : 1 < C*X := by linarith
  rw [rectangles F X hz' hi' hu (hs i).2.2 hr]
  exact all_scales hz' hε hD (h X _ r s _ _ (by positivity) hx' hz hr (hs i).2.2 hl
    (bands_permitted (C*X) lo hi) (filter_subset _ _))

end Mass

end
end
end Cubics
