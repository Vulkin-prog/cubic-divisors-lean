module

public import CubicDivisors.BoxDomain
public import CubicDivisors.TileMeasures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted ordered selections evaluated on test functions -/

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

open MeasureTheory Mesh
variable {G J : (ι → ℝ) → ℝ} {S : Set (ι → ℝ)} {w : (ι → ℕ) → ℝ}

def point (Z : ℝ) (v : ι → ℕ) := fun i => mass Z (v i)

def total (F : ℤ[X]) (X Z : ℝ) (G : (ι → ℝ) → ℝ) :=
  ∑ v ∈ ordered (univ:Finset ι) (fun _ => primes Z),
    weight Z univ v * ((hits F X (number univ v)).card:ℝ) * G (point Z v)

/-- Factorial mass with interval-length normalization. -/
def intensity (F : ℤ[X]) (X Z : ℝ) (G : (ι → ℝ) → ℝ) := total F X Z G / X

theorem intensity_mono (F : ℤ[X]) (hx : 0 ≤ X) (hz : 1 < Z) (h : ∀ x ∈ cube ι, G x ≤ J x) :
    intensity F X Z G ≤ intensity F X Z J := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (h _ ?_) ?_) hx
  · exact mem_cube.mpr fun i => ⟨mass_pos hz
      (mem_primes.mp ((mem_ordered.mp hv).1 i (mem_univ i))).1,
      mass_le_one hz ((mem_ordered.mp hv).1 i (mem_univ i))⟩
  · exact mul_nonneg (weight_pos hz (fun _ => Finset.Subset.refl _) hv).le
      (Nat.cast_nonneg _)

theorem intensity_neg (F : ℤ[X]) (X Z : ℝ) (G : (ι → ℝ) → ℝ) :
    intensity F X Z (-G) = -intensity F X Z G := by
  simp only [intensity,total,Pi.neg_apply,mul_neg,sum_neg_distrib,neg_div]

theorem selected_box (Z : ℝ) (lo hi : ι → ℝ) :
    ordered univ (bands Z lo hi) =
      (ordered univ (fun _ => primes Z)).filter (fun v => point Z v ∈ cell lo hi) := by
  ext v
  simp only [mem_filter,mem_ordered,mem_cell,bands,mem_band,point,mem_univ,true_implies,
    forall_and]
  tauto

theorem total_step (F : ℤ[X]) (X Z : ℝ) (S : Set (ι → ℝ)) (n : ℕ) (w : (ι → ℕ) → ℝ) :
    total F X Z (step S n w) =
      ∑ v ∈ indexSet S n, observations F X Z univ (bands Z (lower n v) (upper n v)) * w v := by
  unfold total step
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [observations,selected_box,sum_filter,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [Set.indicator, tile]
  split <;> simp_all only [mul_zero,zero_mul]

def region (ι : Type*) [Fintype ι] [DecidableEq ι] := {x : ι → ℝ | admissible x}

theorem step_limit (hf : Cubic F) (hc : 1 ≤ C) (n : ℕ) (w : (ι → ℕ) → ℝ) :
    Tendsto (fun X => intensity F X (C*X) (step (region ι) n w)) atTop
      (𝓝 (∫ x in closed ι, step (region ι) n w x)) := by
  rw [step_integral]
  simp only [intensity,total_step,sum_div]
  refine tendsto_finsetSum _ fun v hv => ?_
  have h := mem_filter.mp hv
  have hh := domain_box hf hc (Mesh.sides h.1) h.2
  unfold BoxLimit at hh
  exact (hh.mul_const (w v)).congr' (Eventually.of_forall fun X => by ring)

end Mass

end
end
end Cubics
