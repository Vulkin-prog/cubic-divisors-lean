module

public import CubicDivisors.MovingArgument
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting integers in a residue class on a half-open real interval -/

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

/-- The interval `(lo,hi]`, allowing equal endpoints. -/
structure Span where
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi

namespace Span

def contains (I : Span) (x : ℝ) := I.lo < x ∧ x ≤ I.hi
def length (I : Span) := I.hi - I.lo
def integers (I : Span) := Ioc ⌊I.lo⌋ ⌊I.hi⌋

theorem mem_integers {I : Span} {x : ℤ} : x ∈ I.integers ↔ I.contains x := by
  rw [integers,mem_Ioc,Int.floor_lt,Int.le_floor];rfl

theorem contains_nat (I : Span) (hd : 0 < d) :
    I.contains d ↔ ⌊I.lo⌋₊ < d ∧ d ≤ ⌊I.hi⌋₊ := by
  rw [Nat.floor_lt' hd.ne',Nat.le_floor_iff' hd.ne'];rfl

def count (I : Span) (n z : ℕ) :=
  (I.integers.filter (fun x => (z:ℤ) ≡ x [ZMOD (n:ℤ)])).card

def error (I : Span) (n z : ℕ) := (I.count n z:ℝ) - I.length/n

theorem count_eq (I : Span) (hn : 0 < n) (z : ℕ) :
    I.count n z = (Ioc ⌊(I.lo-z)/n⌋ ⌊(I.hi-z)/n⌋).card := by
  have hn' : 0 < (n:ℝ) := by positivity
  have he (k : ℤ) :
      k ∈ Ioc ⌊(I.lo-z)/n⌋ ⌊(I.hi-z)/n⌋ ↔ (z:ℤ)+n*k ∈ I.integers := by
    rw [mem_Ioc,Int.floor_lt,Int.le_floor,div_lt_iff₀ hn',le_div_iff₀ hn',
      mem_integers,contains]
    push_cast
    constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
  symm
  refine card_bij (fun k _ => (z:ℤ)+n*k) ?_ ?_ ?_
  · intro k hk
    refine mem_filter.mpr ⟨(he k).mp hk,Int.modEq_iff_dvd.mpr ?_⟩
    rw [add_sub_cancel_left]
    exact dvd_mul_right ..
  · intro k _ l _ hk
    exact mul_left_cancel₀ (show (n:ℤ) ≠ 0 by positivity) (add_left_cancel hk)
  · intro x hx
    obtain ⟨hi,hz⟩ := mem_filter.mp hx
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hz
    refine ⟨k,(he k).mpr ?_,by omega⟩
    rwa [show (z:ℤ)+n*k = x by omega]

theorem error_eq (I : Span) (hn : 0 < n) (z : ℕ) :
    I.error n z = Int.fract ((I.lo-z)/n) - Int.fract ((I.hi-z)/n) := by
  have h₀ := Int.floor_mono (div_le_div_of_nonneg_right
    (sub_le_sub_right I.ordered (z:ℝ)) (by positivity : 0 ≤ (n:ℝ)))
  rw [error,count_eq I hn z,Int.card_Ioc,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h₀),
    Int.cast_sub,length,Int.fract,Int.fract]
  ring

end Span

end Interval

end
end
end Cubics
