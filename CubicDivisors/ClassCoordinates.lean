module

public import CubicDivisors.Subprogression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact reindexing of an incomplete progression, retaining the unit test -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Exchange

variable {q : ℕ} {a : ZMod q}

variable {s i p e V c x y r z M u v : ℕ} {l B : ℤ} {P H H₁ K C δ R ε : ℝ}
variable {W : ℕ → ℕ → ℂ} {b : ℕ → ℕ → ℂ}
open scoped ComplexConjugate

def original (q M : ℕ) (B l : ℤ) (i s : ℕ) :=
  (kept q M B l).filter (fun x ↦ label i x = s)

def reduced (q M : ℕ) (B l : ℤ) (i s : ℕ) :=
  (kept q (width M i) (origin B l i s) (l*i)).filter (fun u ↦ offset i s u ≤ M)

theorem reduce_mem (h : x ∈ original q M B l i s) :
    coord i x ∈ reduced q M B l i s := by
  obtain ⟨hx,rfl⟩ := mem_filter.mp h
  obtain ⟨⟨hx',hx''⟩,hu⟩ := kept_mem.mp hx
  have hc : 1 ≤ coord i x := Nat.succ_pos _
  refine mem_filter.mpr ⟨kept_mem.mpr ⟨⟨hc,width_cast hx'' i⟩,?_⟩,?_⟩
  · rw [←change_origin q B l i _ hc,restore i hx']
    exact hu
  rwa [restore i hx']

theorem reduce_kept (h : u ∈ reduced q M B l i s) :
    u ∈ kept q (width M i) (origin B l i s) (l*i) := (mem_filter.mp h).1

theorem reduced_bounds (h : u ∈ reduced q M B l i s) : 1 ≤ u ∧ u ≤ M := by
  obtain ⟨hu,hh⟩ := mem_filter.mp h
  have he := (kept_mem.mp hu).1
  exact ⟨he.1,he.2.trans (width_le ((offset_pos ..).trans hh) i)⟩

theorem lift_mem (hs : s < i) (h : u ∈ reduced q M B l i s) :
    offset i s u ∈ original q M B l i s := by
  have hu := (reduced_bounds h).1
  refine mem_filter.mpr ⟨kept_mem.mpr
    ⟨⟨offset_pos ..,(mem_filter.mp h).2⟩,?_⟩,(unoffset hs hu).1⟩
  rw [change_origin q B l i s hu]
  exact (kept_mem.mp (reduce_kept h)).2

theorem change_coordinates (hs : s < i) (F : ℕ → ℂ) :
    ∑ x ∈ original q M B l i s, F x =
      ∑ u ∈ reduced q M B l i s, F (offset i s u) := by
  have hr (x) (hx : x ∈ original q M B l i s) : offset i s (coord i x) = x := by
    obtain ⟨hx',rfl⟩ := mem_filter.mp hx
    exact restore _ (kept_mem.mp hx').1.1
  exact sum_bij' (fun x _ ↦ coord i x) (fun u _ ↦ offset i s u)
    (fun _ hx ↦ reduce_mem hx) (fun _ hu ↦ lift_mem hs hu) hr
    (fun _ hu ↦ (unoffset hs (reduced_bounds hu).1).2)
    (fun x hx ↦ congrArg F (hr x hx).symm)

theorem double_change (hs : s < i) (F : ℕ → ℕ → ℂ) :
    ∑ x ∈ original q M B l i s, ∑ y ∈ original q M B l i s, F x y =
      ∑ u ∈ reduced q M B l i s, ∑ v ∈ reduced q M B l i s,
        F (offset i s u) (offset i s v) := by
  rw [change_coordinates hs]
  exact sum_congr rfl fun _ _ ↦ change_coordinates hs _

end Exchange

end
end
end Cubics
