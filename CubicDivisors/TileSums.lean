module

public import CubicDivisors.UnitMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inner box approximations inside an open region -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mesh

open MeasureTheory Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {x y a b : ι → ℝ} {v u : ι → ℕ}
variable {n : ℕ} {R ε : ℝ} {V : Set (ι → ℝ)} {G : (ι → ℝ) → ℝ}

def step (V : Set (ι → ℝ)) (n : ℕ) (w : (ι → ℕ) → ℝ) (x : ι → ℝ) :=
  ∑ v ∈ indexSet V n, (tile n v).indicator (fun _ => w v) x

theorem step_eq (hx : x ∈ cube ι) (V : Set (ι → ℝ)) (n : ℕ) (w : (ι → ℕ) → ℝ) :
    step V n w x = if upper n (address n x) ∈ V then w (address n x) else 0 := by
  by_cases h : upper n (address n x) ∈ V
  · rw [ite_eq_left h,step,sum_eq_single_of_mem (address n x)
      (show address n x ∈ indexSet V n from mem_filter.mpr ⟨address_mem hx n,h⟩), Set.indicator_of_mem (tile_address hx n)]
    intro v _ hv
    exact Set.indicator_of_notMem (fun hxv => hv (unique_tile hxv)) _
  · rw [ite_eq_right h,step]
    refine sum_eq_zero fun v hv => Set.indicator_of_notMem (fun hxv => h ?_) _
    rw [← unique_tile hxv]
    exact (mem_filter.mp hv).2

theorem width (hx : x ∈ tile n v) (hy : y ∈ tile n v) :
    dist y x ≤ 1 / ((n:ℝ)+1) := by
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  have h := mem_cell.mp hx i
  have g := mem_cell.mp hy i
  unfold lower upper at h g
  rw [add_div] at h g
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem shrink : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).const_div_atTop 1

theorem inside {K : Set (ι → ℝ)} (hk : IsCompact K) (hV : IsOpen V) (hs : K ⊆ V) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ cube ι, x ∈ K → upper n (address n x) ∈ V := by
  obtain ⟨δ,hd,ht⟩ := hk.exists_thickening_subset_open hV hs
  filter_upwards [shrink.eventually (gt_mem_nhds hd)] with n hn x hx hxk
  exact ht (Metric.mem_thickening_iff.mpr ⟨x,hxk,
    (width (tile_address hx n) (upper_mem n _)).trans_lt hn⟩)

def below (G : (ι → ℝ) → ℝ) (n : ℕ) (v : ι → ℕ) := sInf (G '' tile n v)
def minor (V : Set (ι → ℝ)) (G : (ι → ℝ) → ℝ) (n : ℕ) := step V n (below G n)

theorem minor_eq (hx : x ∈ cube ι) (V : Set (ι → ℝ)) (n : ℕ) :
    minor V G n x = if upper n (address n x) ∈ V then below G n (address n x) else 0 :=
  step_eq hx _ _ _

omit [Fintype ι] in
theorem below_ge (h : ∀ y ∈ tile n v, R ≤ G y) : R ≤ below G n v := by
  apply le_csInf ⟨_,Set.mem_image_of_mem G (upper_mem n v)⟩
  rintro _ ⟨y,hy,rfl⟩
  exact h y hy

theorem below_le (hG : ∀ y ∈ cube ι, |G y| ≤ R) (hx : x ∈ cube ι) (n : ℕ) :
    below G n (address n x) ≤ G x := by
  apply csInf_le _ (Set.mem_image_of_mem G (tile_address hx n))
  use -R
  rintro _ ⟨y,hy,rfl⟩
  exact (abs_le.mp (hG y (tile_subset (address_mem hx n) hy))).1

end Mesh

end
end
end Cubics
