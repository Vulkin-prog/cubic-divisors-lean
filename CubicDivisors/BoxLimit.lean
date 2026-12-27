module

public import CubicDivisors.SelectionCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Box asymptotics by a power-saving error and the product law -/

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

def BoxLimit (F : ℤ[X]) (C : ℝ) (U : Finset ι) (lo hi : ι → ℝ) :=
  Tendsto (fun X : ℝ => observations F X (C*X) U (bands (C*X) lo hi) / X)
    atTop (𝓝 (∏ i ∈ U, (hi i-lo i)))

theorem power_small {G : ℝ → ℝ} (hc : 0 < C) (hr : r < 1)
    (he : ∀ᶠ X : ℝ in atTop, |G X| ≤ B*(C*X)^r) :
    Tendsto (fun X : ℝ => G X/X) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hr)).comp
    (tendsto_id.const_mul_atTop hc)).const_mul (B*C)
  rw [mul_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [he,eventually_gt_atTop 0] with X hx hX
  change |G X/X| ≤ B*C*(C*X)^(-(1-r))
  rw [abs_div,abs_of_pos hX,neg_sub,rpow_sub (by positivity : 0 < C*X),rpow_one]
  exact (div_le_div_of_nonneg_right hx hX.le).trans_eq (by field_simp)

theorem from_error (hf : Cubic F) (hc : 0 < C) (hs : Sides lo hi) (hr : r < 1)
    (he : ∀ᶠ X : ℝ in atTop,
      |discrepancy F X (C*X) U (bands (C*X) lo hi)| ≤ B*(C*X)^r) :
    BoxLimit F C U lo hi := by
  have hu := power_small (G:=fun X => discrepancy F X (C*X) U (bands (C*X) lo hi)) hc hr he
  have ht := ((product_law hf hs U).comp (tendsto_id.const_mul_atTop hc)).add hu
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hx
  simp only [Function.comp_apply,id_eq,split_observations F X U (bands_permitted (C*X) lo hi),
    add_div,mul_div_cancel_left₀ _ hx.ne']

theorem low_box (hf : Cubic F) (hc : 0 < C) (hs : Sides lo hi)
    (hr : (∑ i ∈ U, hi i) < 1) : BoxLimit F C U lo hi := by
  obtain ⟨B,hB,h⟩ := low_error hf ι
  refine from_error hf hc hs hr (B:=B) ?_
  filter_upwards [eventually_gt_atTop 0,(tendsto_id.const_mul_atTop hc).eventually
    (eventually_gt_atTop 1)] with X hx hz
  exact h X _ U lo hi hx.le hz

end Mass

end
end
end Cubics
