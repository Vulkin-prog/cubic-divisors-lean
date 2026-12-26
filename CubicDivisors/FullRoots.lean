module

public import CubicDivisors.UniformBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Original cubic sums on complete roots at the product modulus -/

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

structure Triple where
  m : ℕ
  d : ℕ
  z : ℕ
  deriving DecidableEq

def sources (F : ℤ[X]) (M P : ℝ) :=
  ((dyad M) ×ˢ (dyad P)).biUnion fun i =>
    (res F (i.1*i.2)).image fun z => Triple.mk i.1 i.2 z

theorem mem_sources {i : Triple} {M : ℝ} :
    i ∈ sources F M P ↔ i.m ∈ dyad M ∧ i.d ∈ dyad P ∧ i.z ∈ res F (i.m*i.d) := by
  constructor
  · intro hi
    obtain ⟨⟨m,d⟩,h,hz⟩ := mem_biUnion.mp hi
    obtain ⟨z,hzz,rfl⟩ := mem_image.mp hz
    exact ⟨(mem_product.mp h).1,(mem_product.mp h).2,hzz⟩
  · intro hi
    exact mem_biUnion.mpr ⟨(i.m,i.d),mem_product.mpr ⟨hi.1,hi.2.1⟩,
      mem_image.mpr ⟨i.z,hi.2.2,rfl⟩⟩

def contribution (h : ℤ) (α β : ℕ → ℕ → ℂ) (i : Triple) :=
  α i.m (i.z%i.m) * β i.d (i.z%i.d) * ec (i.m*i.d) (h*i.z)

theorem as_triples (F : ℤ[X]) (M P : ℝ) (h : ℤ) (α β : ℕ → ℕ → ℂ) :
    (∑ m ∈ dyad M, ∑ d ∈ dyad P, ∑ z ∈ res F (m*d),
      α m (z%m) * β d (z%d) * ec (m*d) (h*z)) =
      ∑ i ∈ sources F M P, contribution h α β i := by
  rw [← sum_product',sources,sum_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_image]
    · rfl
    exact fun _ _ _ _ he => congrArg Triple.z he
  · intro i _ j _ hne
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨_,_,hx⟩ := mem_image.mp hx
    obtain ⟨_,_,hy⟩ := mem_image.mp hx'
    exact hne (congrArg (fun r : Triple => (r.m,r.d)) (hx.trans hy.symm))

def rootWeight (F : ℤ[X]) (M : ℝ) (α : ℕ → ℕ → ℂ) :=
  ∀ m ∈ dyad M, ∀ x ∈ res F m, ‖α m x‖ ≤ 1

structure Context (F : ℤ[X]) (H P : ℝ) (h : ℤ) : Prop where
  cubic : Cubic F
  large : 2 ≤ H
  medium : 1 ≤ P
  le : P ≤ H
  nonzero : h ≠ 0
  freq : |(h:ℝ)| ≤ H^3*P

end Expansion

end
end
end Cubics
