module

public import CubicDivisors.WindowBounds
public import CubicDivisors.HarmonicLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Harmonic cost of the two signs -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

variable {H P X K δ C D : ℝ}

theorem half_harmonic (hH : 1 ≤ H) (hr : (r:ℝ) ≤ H) {S : Finset ℤ}
    (hs : S ⊆ modes r) (hi : Set.InjOn Int.natAbs S) :
    (∑ h ∈ S, |(h:ℝ)|⁻¹) ≤ 1+log H := by
  have he := Exchange.harmonic_subset (S:=S.image Int.natAbs) hH (by
    intro k hk
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hk
    refine ⟨Int.natAbs_pos.mpr (mode_iff.mp (hs hh)).1,?_⟩
    rw [show (h.natAbs:ℝ) = |(h:ℝ)| by norm_cast;simp]
    exact (mode_le (hs hh)).trans hr)
  rw [sum_image hi] at he
  refine le_trans (le_of_eq (sum_congr rfl fun h _ => ?_)) he
  rw [show (h.natAbs:ℝ) = |(h:ℝ)| by norm_cast;simp]

theorem signed_harmonic (hH : 1 ≤ H) (hr : (r:ℝ) ≤ H) :
    (∑ h ∈ modes r, |(h:ℝ)|⁻¹) ≤ 2*(1+log H) := by
  rw [← sum_filter_add_sum_filter_not _ (fun h => 0 ≤ h),two_mul]
  refine add_le_add (half_harmonic hH hr (filter_subset _ _) ?_)
    (half_harmonic hH hr (filter_subset _ _) ?_)
  all_goals
    intro a ha b hb he
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega

end Interval

end
end
end Cubics
