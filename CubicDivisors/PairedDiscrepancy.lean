module

public import CubicDivisors.IntervalExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discrepancy for arbitrarily chosen intervals with row and column weights -/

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

variable {I J : ℕ × ℕ → Span}

theorem as_deviation (F : ℤ[X]) (M P : ℝ) (α β : ℕ → ℕ → ℂ) (I J : ℕ × ℕ → Span) :
    paired F M P α β I J =
      deviation (sources F M P) (selectWeight α β (floorLo J) (floorHi J))
        (argument (Span.lo ∘ I)) (argument (Span.hi ∘ I)) := by
  rw [paired_eq,deviation]
  refine sum_congr rfl fun i hi => ?_
  have hn := Nat.mul_pos (Exchange.dyad_pos (mem_sources.mp hi).1)
    (Exchange.dyad_pos (mem_sources.mp hi).2.1)
  rw [term,Span.error_eq _ hn,Nat.cast_mul]
  rfl

def Near (X : ℝ) (I : Span) := |I.lo| ≤ 2*X ∧ |I.hi| ≤ 2*X

theorem RootTests.paired_bound (ht : RootTests F M P H B C) (hx : 0 ≤ X)
    (hα : rootWeight F M α) (hβ : rootWeight F P β) (hI : ∀ i, Near X (I i))
    (J : ℕ × ℕ → Span) :
    ‖paired F M P α β I J‖ ≤ 240*(fee H*C)*width (M*P) B X*(1+log H) := by
  have hm := ht.left
  have hp := ht.right
  obtain ⟨j,hj⟩ := choose_window (by linarith [ht.high] : 1 ≤ H)
    (by positivity : 0 < M*P) ht.rate ht.square hx
  rw [as_deviation]
  exact discrepancy hj
    (root_endpoints ht hx (fun i _ => (hI (row i)).1) hα hβ _ _)
    (root_endpoints ht hx (fun i _ => (hI (row i)).2) hα hβ _ _)

end Interval

end
end
end Cubics
