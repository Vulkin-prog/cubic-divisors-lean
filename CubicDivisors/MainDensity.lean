module

public import CubicDivisors.CoincidenceLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Product limit for ordered lists in a fixed box -/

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

def bands (Z : ℝ) (lo hi : ι → ℝ) (i : ι) := band Z (lo i) (hi i)
def Sides (lo hi : ι → ℝ) := ∀ i, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1

omit [Fintype ι] [DecidableEq ι] in
theorem bands_permitted (Z : ℝ) (lo hi : ι → ℝ) : Permitted (bands Z lo hi) Z :=
  fun _ => filter_subset _ _

theorem product_law (hf : Cubic F) (hs : Sides lo hi) (U : Finset ι) :
    Tendsto (fun Z : ℝ => mainSum F Z U (bands Z lo hi)) atTop
      (𝓝 (∏ i ∈ U, (hi i-lo i))) := by
  obtain ⟨B,hB,h⟩ := local_max hf
  have hb (p : ℕ) (hp : Nat.Prime p) : (rho F p:ℝ) ≤ B := by simpa using h p 1 hp one_pos
  induction U using Finset.induction_on with
  | empty => simp [mainSum,ordered_empty]
  | @insert i U hi' ih =>
    have ht := band_limit hf (hs i).1 (hs i).2.1 (hs i).2.2
    have hu := tendsto_const_nhds (x:=(U.card:ℝ)) |>.mul (tendsto_log_atTop.const_div_atTop B)
    have hl := ih.mul (ht.sub hu)
    rw [mul_zero,sub_zero] at hl
    have he := ih.mul ht
    rw [prod_insert hi',mul_comm]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl he ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 1] with Z hz
    · exact (squeeze hz hB hb (bands_permitted Z lo hi) hi').1
    · exact (squeeze hz hB hb (bands_permitted Z lo hi) hi').2

theorem number_le (hz : 1 < Z) (hv : v ∈ ordered U (bands Z lo hi)) :
    (number U v:ℝ) ≤ Z^(∑ i ∈ U, hi i) := by
  rw [number,Nat.cast_prod,Real.rpow_sum_of_pos (by linarith : 0 < Z)]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i hi' => ?_
  have he := mem_band.mp ((mem_ordered.mp hv).1 i hi')
  exact (mass_le hz (mem_primes.mp he.1).1).mp he.2.2

end Mass

end
end
end Cubics
