module

public import CubicDivisors.LinkedValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projections onto the two finite index sets of one fixed group -/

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

def keys (F : ℤ[X]) (H P : ℝ) (h : ℤ) :=
  (sources F (H^3) P).image fun i => (route F H h i).key

def group (F : ℤ[X]) (H P : ℝ) (h : ℤ) (u : Key) :=
  (sources F (H^3) P).filter fun i => (route F H h i).key = u

def lines (F : ℤ[X]) (H P : ℝ) (h : ℤ) (u : Key) :=
  (group F H P h u).image fun i => (route F H h i).row

def columns (F : ℤ[X]) (H P : ℝ) (h : ℤ) (u : Key) :=
  (group F H P h u).image fun i => (route F H h i).col

def pairs (F : ℤ[X]) (H P : ℝ) (h : ℤ) (u : Key) :=
  lines F H P h u ×ˢ columns F H P h u

def imagePair (F : ℤ[X]) (H : ℝ) (h : ℤ) (i : Triple) :=
  ((route F H h i).row,(route F H h i).col)

theorem mem_route (hc : Context F H P h) (hi : i ∈ group F H P h u) :
    Routed F H P h i ⟨u,(route F H h i).row,(route F H h i).col⟩ := by
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rw [← he]
  exact forward hc hi

theorem mem_lines (hc : Context F H P h) (hr : r ∈ lines F H P h u) : Left F H h u r := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  exact (mem_route hc hi).left

theorem mem_columns (hc : Context F H P h) (hs : s ∈ columns F H P h u) :
    Right F P u s := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  exact (mem_route hc hi).right

theorem mem_keys (hc : Context F H P h) (hu : u ∈ keys F H P h) :
    (∃ r, Left F H h u r) ∧ (∃ s, Right F P u s) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact ⟨⟨_,(forward hc hi).left⟩,⟨_,(forward hc hi).right⟩⟩

theorem pair_in (hi : i ∈ group F H P h u) :
    imagePair F H h i ∈ pairs F H P h u :=
  mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩

theorem pair_inj (hc : Context F H P h) :
    Set.InjOn (imagePair F H h) ↑(group F H P h u) := by
  intro i hi j hj he
  have ha := mem_route hc hi
  have hb := mem_route hc hj
  have h₀ : Routed F H P h j ⟨u,(route F H h i).row,(route F H h i).col⟩ := by
    obtain ⟨hr,hs⟩ := Prod.mk.inj he
    rw [hr,hs]
    exact hb
  exact ha.link.unique h₀.link ha.right ha.mask (mem_filter.mp hi).1 (mem_filter.mp hj).1

theorem pair_surj (hc : Context F H P h) (hr : r ∈ lines F H P h u)
    (hs : s ∈ columns F H P h u) (hp : s.p.Coprime r.m) :
    (r,s) ∈ (group F H P h u).image (imagePair F H h) := by
  obtain ⟨i,hi,he⟩ := join hc (mem_lines hc hr) (mem_columns hc hs) hp
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by rw [he]⟩,by simp [imagePair,he]⟩

end Expansion

end
end
end Cubics
