module

public import CubicDivisors.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The step from the original cubic sum to genuine full product grids -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Expansion

open Cubics.Lattice Cubics.Summation Cubics.Blocks
open scoped Polynomial

variable {F : ℤ[X]} {H P E Y K G ε : ℝ} {a h t : ℤ}
variable {m d n p b z x : ℕ} {α β : ℕ → ℕ → ℂ}

variable {i i' : Triple} {u : Key} {f : Frame} {r : Line} {s : Column} {o : Route}

def groupSum (F : ℤ[X]) (H P : ℝ) (h : ℤ) (α β : ℕ → ℕ → ℂ) (u : Key) :=
  ∑ i ∈ group F H P h u, contribution h α β i

theorem partition_sum (F : ℤ[X]) (H P : ℝ) (h : ℤ) (α β : ℕ → ℕ → ℂ) :
    (∑ i ∈ sources F (H^3) P, contribution h α β i) =
    ∑ u ∈ keys F H P h, groupSum F H P h α β u :=
  (sum_fiberwise_of_maps_to (s := sources F (H^3) P) (t := keys F H P h)
    (g := fun i => (route F H h i).key)
    (fun _ hi => mem_image_of_mem (fun i => (route F H h i).key) hi) (contribution h α β)).symm

theorem to_grid [NeZero u.f.V] [NeZero u.f.star] (hc : Context F H P h)
    (α β : ℕ → ℕ → ℂ) :
    groupSum F H P h α β u = ∑ x ∈ pairs F H P h u, weighted u P α β x := by
  let R := (group F H P h u).image (imagePair F H h)
  calc
    _ = ∑ x ∈ R, weighted u P α β x := by
      unfold R groupSum
      rw [sum_image (pair_inj hc)]
      refine sum_congr rfl fun i hi => ?_
      have hs := mem_route hc hi
      exact hs.link.exact_value hc hs.left hs.right hs.mask
    _ = _ := by
      apply sum_subset
      · intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact pair_in hi
      · rintro ⟨r,s⟩ hx hne
        obtain ⟨hr,hs⟩ := mem_product.mp hx
        exact zero_value hc (mem_lines hc hr) (mem_columns hc hs)
          (fun hm => hne (pair_surj hc hr hs hm))

theorem row_weight (hc : Context F H P h) (ha : rootWeight F (H^3) α) (u : Key) :
    Bounded (lines F H P h u) (rowCoefficient α) := by
  intro r hr
  have he := mem_lines hc hr
  exact ha _ he.dm _ he.x_root

theorem column_weight (hc : Context F H P h) (hb : rootWeight F P β)
    (hu : u ∈ keys F H P h) :
    Bounded (columns F H P h u) (columnCoefficient u β) := by
  obtain ⟨r,hr⟩ := (mem_keys hc hu).1
  intro s hs
  have he := mem_columns hc hs
  exact hb _ he.dd _ (he.root_b hr.theta)

end Expansion

end
end
end Cubics
