module

public import CubicDivisors.WindowChoice
public import CubicDivisors.SampledWave
public import CubicDivisors.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform exponential tests on full roots, in either orientation -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

variable {H P X K δ C D : ℝ}

open Cubics.Expansion Cubics.Summation
open scoped Polynomial ComplexConjugate

variable {F : ℤ[X]} {i : Triple} {m d z : ℕ} {M ε : ℝ} {α β : ℕ → ℕ → ℂ}
variable {u : Triple → ℂ} {A : ℕ × ℕ → ℝ} {l t : ℕ × ℕ → ℕ}

def row (i : Triple) := (i.m, i.z % i.m)
def col (i : Triple) := (i.d, i.z % i.d)
def oscillation (h : ℤ) (i : Triple) := ec (i.m*i.d) (h*i.z)

structure RootTests (F : ℤ[X]) (M P H B C : ℝ) : Prop where
  high : 2 ≤ H
  left : 1 ≤ M
  right : 1 ≤ P
  max_left : M ≤ H^3
  max_right : P ≤ H^3
  rate : 0 ≤ B
  square : 1 ≤ H*B^2
  count : ((sources F M P).card:ℝ) ≤ C
  tests : ∀ h : ℤ, h ≠ 0 → |(h:ℝ)| ≤ H →
    Test (sources F M P) row col (oscillation h) (C*B)

def reverse (i : Triple) := Triple.mk i.d i.m i.z

theorem flip_set (F : ℤ[X]) (M P : ℝ) :
    sources F P M = (sources F M P).image reverse := by
  ext i
  constructor
  · intro hi
    have hu := mem_sources.mp hi
    exact mem_image.mpr ⟨reverse i,mem_sources.mpr ⟨hu.2.1,hu.1,by
      change i.z ∈ res F (i.d*i.m);rw [mul_comm];exact hu.2.2⟩,rfl⟩
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hu := mem_sources.mp hj
    exact mem_sources.mpr ⟨hu.2.1,hu.1,by
      change j.z ∈ res F (j.d*j.m);rw [mul_comm];exact hu.2.2⟩

theorem RootTests.swap (ht : RootTests F M P H B C) : RootTests F P M H B C := by
  refine ⟨ht.high,ht.right,ht.left,ht.max_right,ht.max_left,ht.rate,ht.square,?_,?_⟩
  · rw [flip_set]
    exact (Nat.cast_le.mpr card_image_le).trans ht.count
  · intro h hn hh f g hf hg
    rw [flip_set,sum_image (by intro i _ j _ he;exact congrArg reverse he)]
    refine le_trans (le_of_eq (congrArg norm ?_)) ((ht.tests h hn hh).swap f g hf hg)
    refine sum_congr rfl fun i _ => ?_
    unfold oscillation reverse row col
    dsimp
    rw [mul_comm i.d i.m]

theorem RootTests.nonneg (ht : RootTests F M P H B C) : 0 ≤ C :=
  (Nat.cast_nonneg _).trans ht.count

theorem mode_limit (hh : h ∈ modes ⌊H⌋₊) (hH : 1 ≤ H) : |(h:ℝ)| ≤ H :=
  (mode_le hh).trans (Nat.floor_le (by linarith))

end Interval

end
end
end Cubics
