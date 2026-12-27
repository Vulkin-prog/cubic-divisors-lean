module

public import CubicDivisors.BinarySummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The open range of joint asymptotics for ordered selections -/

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

def rest (i : ι) (x : ι → ℝ) := ∑ j ∈ univ.erase i, x j

def admissible (x : ι → ℝ) :=
  (∑ i, x i) < 1 ∨ ∃ i, 5*rest i x+9*x i < 6 ∧ 17*rest i x+12*x i < 16

theorem admissible_open : IsOpen {x : ι → ℝ | admissible x} := by
  let V (i : ι) := {x : ι → ℝ | 5*rest i x+9*x i < 6} ∩
    {x : ι → ℝ | 17*rest i x+12*x i < 16}
  have hh (i : ι) : Continuous (rest i) := by unfold rest;fun_prop
  rw [show {x : ι → ℝ | admissible x} = {x | (∑ i, x i) < 1} ∪ ⋃ i, V i by
    ext x;simp [V,admissible]]
  exact (isOpen_lt (by fun_prop) continuous_const).union
    (isOpen_iUnion fun i => (isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const))

theorem domain_box (hf : Cubic F) (hc : 1 ≤ C) (hs : Sides lo hi) (hd : admissible hi) :
    BoxLimit F C univ lo hi := by
  rcases hd with h|⟨i,h₁,h₂⟩
  · exact low_box hf (by positivity) hs h
  have hn := (hs i).1.trans (hs i).2.1
  unfold rest at h₁ h₂
  rw [← insert_erase (mem_univ i)]
  rcases (univ.erase i).eq_empty_or_nonempty with h|h
  · refine low_box hf (by positivity) hs ?_
    rw [sum_insert (notMem_erase i _),h,sum_empty]
    rw [h,sum_empty] at h₁
    linarith
  exact beyond_box hf hc hs (notMem_erase i _) h (by linarith)
    (max_lt (by linarith) (by linarith))

/-- The extra domain of the article. Its two cost constraints are
equivalent to strict linear inequalities in the logarithmic sizes. -/
def triangle (r s : ℝ) :=
  0 < r+s-1 ∧ r+s-1 < min ((r/3-s)/2) ((4*s-r)/16)

theorem triangle_iff :
    triangle r s ↔ 0 < r+s-1 ∧ 5*r+9*s < 6 ∧ 17*r+12*s < 16 := by
  rw [triangle,lt_min_iff]
  constructor <;> rintro ⟨hl,hu,hv⟩ <;>
    exact ⟨hl,by linarith,by linarith⟩

theorem in_domain (h : triangle (rest i hi) (hi i)) : admissible hi :=
  Or.inr ⟨i,(triangle_iff.mp h).2⟩

end Mass

end
end
end Cubics
