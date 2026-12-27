module

public import CubicDivisors.DensityEvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction to a lower bound for the mean surplus -/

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

variable {c : ℝ}

theorem proportion_mem (F : ℤ[X]) (X c : ℝ) :
    0 ≤ proportion F X c ∧ proportion F X c ≤ 1 := by
  refine ⟨by unfold proportion;positivity,?_⟩
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem relative_eq (F : ℤ[X]) (c : ℝ) (hX : 0 < (dyad X).card) :
    relative F X c = proportion F X c * (((dyad X).card:ℝ) / X) := by
  rw [proportion,relative,← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

theorem change_scale (h : Lower (fun X => proportion F X c) a) :
    Lower (fun X => relative F X c) a := by
  have ht := (interval_ratio.sub (tendsto_const_nhds (x:=(1:ℝ)))).abs
  rw [sub_self,abs_zero] at ht
  have hh := h.sub_limit ht
  rw [sub_zero] at hh
  refine hh.mono ?_
  filter_upwards [interval_nonempty] with X hX
  rw [relative_eq F c hX]
  obtain ⟨h₁,h₂⟩ := proportion_mem F X c
  have he := mul_le_mul_of_nonneg_right h₂
    (abs_nonneg (((dyad X).card:ℝ) / X - 1))
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs (((dyad X).card:ℝ) / X - 1)) h₁
  linarith

theorem relative_liminf (h : Lower (fun X => relative F X c) a) :
    a ≤ liminf (fun X => relative F X c) atTop := by
  have hb : ∀ᶠ X in atTop, relative F X c ≤ 2 := by
    filter_upwards [interval_nonempty,interval_ratio.eventually (gt_mem_nhds
      (by norm_num : (1:ℝ)<2)),eventually_gt_atTop (0:ℝ)] with X hX h₂ hx
    rw [relative_eq F c hX]
    exact (mul_le_of_le_one_left (by positivity) (proportion_mem _ _ _).2).trans h₂.le
  have hl : ∀ᶠ X in atTop, 0 ≤ relative F X c := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    unfold relative;positivity
  exact (le_liminf_iff (isBoundedUnder_of_eventually_le hb).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge hl)).mpr h

theorem density_reduction (hf : Cubic F) (hc : 2 ≤ C) (h : ∀ᶠ X in atTop, Scaled F X C)
    (ht : 0 ≤ c) (hu : 2*c < 1)
    (hs : Lower (fun X => average X fun n => surplus (C*X) (value F n)) a) :
    (a-2*c)/(1-2*c) ≤ liminf (fun X => relative F X c) atTop := by
  have hs' := (hs.sub_limit (supply_limit hf hc h)).sub_limit (gap_limit hc)
  apply relative_liminf
  apply change_scale
  intro t htl
  have hlt := (lt_div_iff₀ (by linarith : 0 < 1-2*c)).mp htl
  filter_upwards [h,interval_nonempty,eventually_gt_atTop (1:ℝ),
    hs' (t*(1-2*c)+2*c-1) (by linarith)] with X hX hd hx hh
  have he := deficit_mean hc hx hX ht hd
  rw [← surplus_sub F C hd] at he
  exact lt_of_mul_lt_mul_right (by linarith : t * (1-2*c) < proportion F X c * (1-2*c))
    (by linarith)

end Mass

end
end
end Cubics
