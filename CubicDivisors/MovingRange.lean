module

public import CubicDivisors.RootTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A separate moving range of column moduli for each row -/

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

def bits (H : ℝ) := digits ⌈H^3⌉₊

def selectWeight (α β : ℕ → ℕ → ℂ) (l t : ℕ × ℕ → ℕ) (i : Triple) :=
  if l (row i) < i.d ∧ i.d ≤ t (row i)
  then α i.m (i.z%i.m) * β i.d (i.z%i.d) else 0

def Usable (F : ℤ[X]) (M P H B C : ℝ) (u : Triple → ℂ) :=
  (∀ i ∈ sources F M P, ‖u i‖ ≤ 1) ∧
  ∀ h : ℤ, h ≠ 0 → |(h:ℝ)| ≤ H →
    Test (sources F M P) row col (fun i => oscillation h i * u i) (2*bits H*(C*B))

theorem col_bits (ht : RootTests F M P H B C) (hi : i ∈ sources F M P) :
    (col i).1 < 2 ^ bits H := by
  refine lt_of_le_of_lt ?_ (digit_bound ⌈H^3⌉₊)
  have he := Exchange.dyad_upper (zero_le_one.trans ht.right) (mem_sources.mp hi).2.1
  change i.d ≤ 4*⌈H^3⌉₊
  have hh : (i.d:ℝ) ≤ 4*(↑⌈H^3⌉₊:ℝ) := by
    linarith [ht.max_right,ht.right,Nat.le_ceil (H^3)]
  exact_mod_cast hh

theorem row_le (hα : rootWeight F M α) (hi : i ∈ sources F M P) :
    ‖α i.m (i.z%i.m)‖ ≤ 1 :=
  hα _ (mem_sources.mp hi).1 _ (reduce (mem_sources.mp hi).2.2 (dvd_mul_right ..))

theorem col_le (hβ : rootWeight F P β) (hi : i ∈ sources F M P) :
    ‖β i.d (i.z%i.d)‖ ≤ 1 :=
  hβ _ (mem_sources.mp hi).2.1 _ (reduce (mem_sources.mp hi).2.2 (dvd_mul_left ..))

theorem select_usable (ht : RootTests F M P H B C)
    (hα : rootWeight F M α) (hβ : rootWeight F P β) (l t : ℕ × ℕ → ℕ) :
    Usable F M P H B C (selectWeight α β l t) := by
  constructor
  · intro i hi
    rw [selectWeight];split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (row_le hα hi)).trans (col_le hβ hi)
    · simp
  intro h hn hh
  have he := (ht.tests h hn hh).on_samples (fun z => α z.1 z.2)
    (fun z => β z.1 z.2) (fun _ hi => row_le hα hi) (fun _ hi => col_le hβ hi)
  apply (he.between (bits H) l t Prod.fst (fun _ hi => col_bits ht hi)).congr
  intro i _
  by_cases hv : l (i.m,i.z%i.m) < i.d ∧ i.d ≤ t (i.m,i.z%i.m) <;>
    simp [col,selectWeight,row,hv]

theorem unit_usable (ht : RootTests F M P H B C) : Usable F M P H B C (fun _ => 1) := by
  refine ⟨by simp,fun h hn hh => ?_⟩
  have hc := ht.nonneg
  have hb := ht.rate
  have hk : (1:ℝ) ≤ 2*bits H := by
    have hu : 1 ≤ bits H := by unfold bits digits;omega
    have hi : (1:ℝ) ≤ bits H := by exact_mod_cast hu
    linarith
  apply ((ht.tests h hn hh).mono (le_mul_of_one_le_left (by positivity) hk)).congr
  intro i _;rw [mul_one]

end Interval

end
end
end Cubics
