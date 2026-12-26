module

public import CubicDivisors.OuterRadical
public import CubicDivisors.HarmonicLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A truncated reciprocal-radical estimate with no power weight in the column -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

/-- No convergence assertion about an Euler product is required.
The price is uniform in the controlling integer `d`. -/
theorem sum_inv_rad (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : ℕ) (L : ℝ) (S : Finset ℕ), 0 < d → 1 ≤ L →
      (∀ b ∈ S, 0 < b ∧ (b:ℝ) ≤ L) →
      (∑ b ∈ S, (rad d b:ℝ)⁻¹) ≤ K * (L^2*d)^ε * (1+log L) := by
  obtain ⟨K,hK,h⟩ := support_bound hε
  refine ⟨K,hK,?_⟩
  intro d L S hd hL hs
  have hp : 0 < L := by linarith
  let T := S.image (rad d)
  have ht : ∀ l ∈ T, 0 < l ∧ (l:ℝ) ≤ L := by
    intro l hl
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hl
    exact ⟨rad_pos ..,(Nat.cast_le.mpr (Nat.le_of_dvd (hs b hb).1 (rad_dvd d b))).trans
      (hs b hb).2⟩
  calc
    _ = ∑ l ∈ T, ∑ b ∈ S with rad d b = l, (rad d b:ℝ)⁻¹ :=
      (sum_fiberwise_of_maps_to (g := rad d) (fun _ hb => mem_image_of_mem _ hb) _).symm
    _ ≤ ∑ l ∈ T, K*(L^2*d)^ε * (l:ℝ)⁻¹ := by
      refine sum_le_sum fun l hl => ?_
      let U := S.filter fun b => rad d b = l
      have hh := ht l hl
      have hu := h (d*l) L U (Nat.mul_pos hd hh.1) hp (by
        intro b hb
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
        exact ⟨(hs b h₁).1,(hs b h₁).2,h₂ ▸ rad_support hd (hs b h₁).1⟩)
      have hd' : L * ((d*l:ℕ):ℝ) ≤ L^2 * d := by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh.2 (by positivity :
          (0:ℝ) ≤ d)) hp.le).trans_eq (by ring)
      calc
        _ = ∑ _ ∈ U, (l:ℝ)⁻¹ :=
          sum_congr rfl fun _ hb => by rw [(mem_filter.mp hb).2]
        _ = (U.card:ℝ) * (l:ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_left
          (rpow_le_rpow (by positivity) hd' hε.le) (by linarith))) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Exchange.harmonic_subset hL ht) (by positivity)

end Summation

end
end
end Cubics
