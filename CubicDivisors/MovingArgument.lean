module

public import CubicDivisors.MovingRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the moving real endpoint from the second modulus -/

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

def argument (A : ℕ × ℕ → ℝ) (i : Triple) := (A (row i) - i.z)/(i.m*i.d)

def fee (H : ℝ) := 1 + 2*bits H*gaussianRate

theorem fee_one (H : ℝ) : 1 ≤ fee H :=
  le_add_of_nonneg_right (by have := gaussianRate_nonneg;positivity)

theorem split_argument {i : Triple} (hi : i ∈ sources F M P) (hp : 0 < P) (h : ℤ)
    (A : ℕ × ℕ → ℝ) :
    Separation.wave (h*argument A i) =
      oscillation (-h) i * Separation.wave ((h*A (row i)/(i.m*P))*(P/i.d)) := by
  have hm := Exchange.dyad_pos (mem_sources.mp hi).1
  have hd := Exchange.dyad_pos (mem_sources.mp hi).2.1
  rw [oscillation,ec,← wave_add,argument]
  push_cast
  congr 1
  field_simp
  ring

theorem arg_bound (ht : RootTests F M P H B C) (hx : 0 ≤ X)
    (ha : ∀ i ∈ sources F M P, |A (row i)| ≤ 2*X) (hi : i ∈ sources F M P) (h : ℤ) :
    |(h:ℝ)*A (row i)/(i.m*P)| ≤ 1 + |(h:ℝ)| *(2*X/(M*P)) := by
  have hm := ht.left
  have hp := ht.right
  have he := (Exchange.dyad_lower (mem_sources.mp hi).1).le
  have hi' : (0:ℝ) < i.m := by linarith
  rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < (i.m:ℝ)*P),← mul_div_assoc]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  have := ha i hi
  gcongr

theorem root_signal (ht : RootTests F M P H B C) (hx : 0 ≤ X)
    (ha : ∀ i ∈ sources F M P, |A (row i)| ≤ 2*X) (hu : Usable F M P H B C u) :
    SignalBound (sources F M P) u (argument A) (fee H * C) B (2*X/(M*P)) ⌊H⌋₊ := by
  have hC := ht.nonneg
  have hb := ht.rate
  have hp := ht.right
  have hm := ht.left
  refine ⟨ht.count.trans (le_mul_of_one_le_left hC (fee_one H)),hu.1,?_⟩
  intro h hh
  have hg := hu.2 (-h) (neg_ne_zero.mpr (mode_iff.mp hh).1)
    (by rw [Int.cast_neg,abs_neg];exact mode_limit hh (by linarith [ht.high]))
  have hv := hg.wave_sum (by positivity)
    (fun z => h*A z/(z.1*P)) (fun z => P/z.1)
    (show 1 ≤ 1+|(h:ℝ)| *(2*X/(M*P)) by exact le_add_of_nonneg_right (by positivity))
    (fun i hi => arg_bound ht hx ha hi h) (by
      intro i hi
      have hd := Exchange.dyad_lower (mem_sources.mp hi).2.1
      change |P/i.d| ≤ 1
      rw [abs_of_nonneg (by positivity : 0 ≤ P/i.d)]
      exact div_le_one_of_le₀ hd.le (by positivity))
  refine le_trans (le_of_eq (congrArg norm ?_)) (hv.trans ?_)
  · rw [signal]
    exact sum_congr rfl fun i hi => by
      rw [split_argument hi (by linarith : 0 < P)]
      unfold row col;ring
  · have hh' : 0 ≤ √(1+|(h:ℝ)| *(2*X/(M*P))) := sqrt_nonneg _
    unfold fee
    linarith only [mul_nonneg (mul_nonneg hC hb) hh']

theorem root_endpoints (ht : RootTests F M P H B C) (hx : 0 ≤ X)
    (ha : ∀ i ∈ sources F M P, |A (row i)| ≤ 2*X)
    (hα : rootWeight F M α) (hβ : rootWeight F P β) (l t : ℕ × ℕ → ℕ) :
    EndpointTests (sources F M P) (selectWeight α β l t) (argument A)
      (fee H * C) B (2*X/(M*P)) ⌊H⌋₊ := by
  refine ⟨root_signal ht hx ha (select_usable ht hα hβ l t),root_signal ht hx ha ?_,
    root_signal ht hx ha (unit_usable ht)⟩
  let a (m z : ℕ) := conj (α m z)
  let b (m z : ℕ) := conj (β m z)
  have he : (fun i => conj (selectWeight α β l t i)) = selectWeight a b l t := by
    funext i
    unfold selectWeight a b
    split <;> simp
  rw [he]
  refine select_usable ht ?_ ?_ l t
  · intro m hm z hz;unfold a;rw [Complex.norm_conj];exact hα m hm z hz
  · intro m hm z hz;unfold b;rw [Complex.norm_conj];exact hβ m hm z hz

end Interval

end
end
end Cubics
