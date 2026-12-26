module

public import CubicDivisors.TwistedBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One common real interval with arbitrary endpoints and periodic weights on the integers -/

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

variable {X Y : ℝ} {d A : ℤ} {w : ZMod V → ℤ → ℂ} {β : ℕ → ℤ → ℂ}

def supported (q : ℕ) (B l : ℤ) (w : ZMod V → ℤ → ℂ) (X Y : ℝ) :=
  ∀ c (x : ℤ), w c x ≠ 0 → X ≤ x ∧ (x:ℝ) ≤ Y ∧ IsUnit ((B+l*x:ℤ):ZMod q)

def periodic (P : ℝ) (β : ℕ → ℤ → ℂ) :=
  ∀ p ∈ dyad P, Function.Periodic (β p) (p:ℤ)

def inner (d : ℤ) (w : ZMod V → ℤ → ℂ) (c x : ℕ) := w c (d+x)

def outerShift (d : ℤ) (β : ℕ → ℤ → ℂ) (p x : ℕ) := β p (d+x)

theorem periodic_shift (he : periodic P β) (hp : p ∈ dyad P) (d : ℤ) (x : ℕ) :
    outerShift d β p (x%p) = β p (d+x) := by
  have hh : d + (x%p:ℕ) + (↑(x/p):ℤ)*p = d+(x:ℤ) := by
    have hu := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div x p)
    rw [Nat.cast_add,Nat.cast_mul] at hu
    linear_combination hu
  exact ((he p hp).nat_mul (x/p) (d+(x%p:ℕ))).symm.trans (congrArg (β p) hh)

theorem interval_width (hH : 1 ≤ H₁) (hc : 1 ≤ C) (h : Y-X ≤ C*H₁) :
    ∃ (d : ℤ) (M : ℕ), (M:ℝ) ≤ (C+2)*H₁ ∧
      ∀ x : ℤ, X ≤ x → (x:ℝ) ≤ Y → d < x ∧ x ≤ d+M := by
  let d := ⌊X⌋-1
  refine ⟨d,(⌊Y⌋-d).toNat,?_,?_⟩
  · have hh : (⌊Y⌋:ℝ) - (d:ℝ) ≤ (C+2)*H₁ := by
      unfold d
      push_cast
      linarith [Int.floor_le Y,Int.lt_floor_add_one X]
    by_cases h₀ : 0 ≤ ⌊Y⌋-d
    · rw [←Int.cast_natCast,Int.toNat_of_nonneg h₀,Int.cast_sub]
      exact hh
    rw [Int.toNat_of_nonpos (by omega),Nat.cast_zero]
    exact mul_nonneg (by linarith) (by linarith)
  intro x hx hy
  have hx' := Int.floor_le X
  have hx'' : ⌊X⌋ ≤ x := by exact_mod_cast hx'.trans hx
  have hy' := Int.le_floor.mpr hy
  unfold d
  omega

theorem linear_change (q : ℕ) (B l d : ℤ) (i : ℕ) :
    ((B+l*(d+i):ℤ):ZMod q) = linear q (B+l*d) l i := by
  push_cast
  unfold linear
  push_cast
  ring

theorem lift_supported (h : supported q B l w X Y)
    (hi : ∀ x : ℤ, X ≤ x → (x:ℝ) ≤ Y → d < x ∧ x ≤ d+M)
    {c : ZMod V} {x : ℤ} (hx : w c x ≠ 0) :
    x ∈ (kept q M (B+l*d) l).image (fun i : ℕ ↦ d+(i:ℤ)) := by
  obtain ⟨hu,hv,he⟩ := h c x hx
  obtain ⟨hx',hx''⟩ := hi x hu hv
  have hr : d + ((x-d).toNat:ℤ) = x := by omega
  refine mem_image.mpr ⟨(x-d).toNat,kept_mem.mpr ⟨by omega,?_⟩,hr⟩
  rwa [←linear_change,hr]


theorem moduli_mem : p ∈ moduli P q ↔ p ∈ dyad P ∧ IsUnit (p:ZMod q) :=
  mem_filter

variable [NeZero q]

def summand (B l : ℤ) (a : ZMod q) (w : ZMod V → ℤ → ℂ) (β : ℕ → ℤ → ℂ)
    (p : ℕ) (x : ℤ) := w p x * β p x *
      ZMod.stdAddChar (a*((p:ZMod q) * ((B+l*x:ℤ):ZMod q))⁻¹)

def exchangeSum (P : ℝ) (B l : ℤ) (a : ZMod q) (w : ZMod V → ℤ → ℂ)
    (β : ℕ → ℤ → ℂ) := ∑ p ∈ moduli P q, ∑ᶠ x : ℤ, summand B l a w β p x

theorem translation (a : ZMod q) (hw : supported q B l w X Y)
    (hi : ∀ x : ℤ, X ≤ x → (x:ℝ) ≤ Y → d < x ∧ x ≤ d+M)
    (hb : periodic P β) :
    exchangeSum P B l a w β =
      twisted P V M (B+l*d) l a (inner d w) (outerShift d β) := by
  refine sum_congr rfl fun p hp ↦ ?_
  have hsub : Function.support (summand B l a w β p) ⊆
      ↑((kept q M (B+l*d) l).image (fun i : ℕ ↦ d+(i:ℤ))) := by
    intro x hx
    apply lift_supported hw hi (c:=(p:ZMod V))
    intro he
    exact hx (by simp [summand,he])
  have hj : Set.InjOn (fun i : ℕ ↦ d+(i:ℤ)) (kept q M (B+l*d) l) := by
    intro i _ j _ he
    exact_mod_cast add_left_cancel he
  rw [finsum_eq_sum_of_support_subset _ hsub,sum_image hj]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [summand,periodic_shift hb (moduli_mem.mp hp).1,linear_change,inner,ZMod.natCast_mod]

end Exchange

end
end
end Cubics
