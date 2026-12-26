module

public import CubicDivisors.LinearCongruence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An eligible divisor catches every linear level -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

def eligible (q N : ℕ) (j : ℤ) := q.divisors.filter fun r : ℕ ↦
  scale q N ≤ 2*(r:ℝ)*common q j

def oppPairs (q N : ℕ) (B j : ℤ) (r : ℕ) :=
  ((kept q N B j) ×ˢ (kept q N B j)).filter fun p ↦ opposite r B j p.1 p.2

def exceptional (q N : ℕ) (B j : ℤ) :=
  (eligible q N j).biUnion (oppPairs q N B j)

namespace Short
variable (s : Short q N B j l c 0 C)

include hq s

theorem catches (h : p ∈ sliceAt q N B j l) :
    opposite (period q (j*C)) B j p.1 p.2 := by
  have ha := s.first
  rw [Int.cast_zero] at ha
  have hz : ((j*C:ℤ):ZMod q) * l = 0 := by
    rw [Int.cast_mul,s.second]
    linear_combination (1-l*B)*ha
  have he := inv_relation h
  have hd : (period q (j*C):ℤ) ∣ (B+j*p.1)+(B+j*p.2) := by
    rw [←period_cancel hq]
    push_cast
    rw [Int.cast_mul] at hz
    unfold linear at he
    linear_combination (B+j*(p.1:ZMod q))*(B+j*(p.2:ZMod q))*hz -
      (j:ZMod q)*(C:ZMod q)*he
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  exact hd

theorem large_period (h : p ∈ sliceAt q N B j l) :
    period q (j*C) ∈ eligible q N j := by
  have hc := s.nonzero h
  rw [zero_mul,zero_add] at hc
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨period_dvd ..,hq.ne'⟩,?_⟩
  have hi := Nat.mul_le_mul_right (period q (j*C)) (common_product hq j C hc)
  rw [common_period] at hi
  have hi' : (q:ℝ) ≤ common q j * |(C:ℝ)| * period q (j*C) := by
    rw [←cast_magnitude]
    exact_mod_cast hi
  have hp := mul_le_mul_of_nonneg_right hi'
    (show 0 ≤ scale q N by unfold scale;positivity)
  have he := mul_le_mul_of_nonneg_right s.shortC
    (show (0:ℝ) ≤ common q j * (period q (j*C):ℝ) by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by positivity)
  linarith

theorem bad (h : p ∈ sliceAt q N B j l) : p ∈ exceptional q N B j :=
  mem_biUnion.mpr ⟨_,s.large_period hq h,mem_filter.mpr
    ⟨mem_product.mpr (slice_mem.mp h).1,s.catches hq h⟩⟩

end Short

end
end
end Cubics
