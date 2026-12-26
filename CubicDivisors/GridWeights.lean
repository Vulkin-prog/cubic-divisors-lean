module

public import CubicDivisors.GridSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Collecting all repeated row positions and column moduli -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks

open Cubics.Lattice Cubics.Summation
variable {f : Frame} {t₀ : ℕ} {S : Finset Line} {T : Finset Column}
variable {r : Line} {s : Column} {α : Line → ℂ} {β : Column → ℂ}
variable {n p m q V : ℕ} {x j : ℤ} {H H₁ P E R K L G ε : ℝ}

def Bounded {ι : Type*} (S : Finset ι) (a : ι → ℂ) := ∀ i ∈ S, ‖a i‖ ≤ 1

theorem norm_sum_card {ι : Type*} {S : Finset ι} {a : ι → ℂ} (ha : Bounded S a) :
    ‖∑ i ∈ S, a i‖ ≤ (S.card:ℝ) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum ha).trans_eq ?_)
  simp

def firstWeight (f : Frame) [NeZero f.V] (t₀ : ℕ) (S : Finset Line)
    (α : Line → ℂ) (c : ZMod f.V) (x : ℤ) :=
  ∑ r ∈ S with position f t₀ r = x, α r * f.small r.t r.k c

def secondWeight (f : Frame) (t₀ : ℕ) (T : Finset Column)
    (β : Column → ℂ) (p : ℕ) (x : ℤ) :=
  ∑ s ∈ T with s.p = p, β s * f.localWeight s.p s.θ (time f t₀ x)

theorem second_period (h : Grid f t₀ H P E S T) (hp : 0 < P) (β : Column → ℂ) :
    Exchange.periodic (P/f.b) (secondWeight f t₀ T β) := by
  intro p _ j
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨hs,hp'⟩ := mem_filter.mp hs
  have hc := h.columns _ hs
  have he := (Frame.periodic (hc.pos hp) hc.cop s.θ).nat_mul (jump f) (time f t₀ j)
  rw [hp'] at he
  rw [show time f t₀ (j+p) = time f t₀ j + (jump f:ℤ)*p by unfold time;ring]
  rw [hp',he]

theorem second_bound (h : Grid f t₀ H P E S T) (hb : Bounded T β) (p : ℕ) (x : ℤ) :
    ‖secondWeight f t₀ T β p x‖ ≤ E := by
  refine le_trans (norm_sum_card ?_) (h.cs p)
  intro s hs
  rw [norm_mul]
  exact (mul_le_mul (hb _ (mem_filter.mp hs).1) (Frame.norm_localWeight ..)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

variable [NeZero f.V]

theorem first_bound (h : Grid f t₀ H P E S T) (ha : Bounded S α) (c : ZMod f.V) (x : ℤ) :
    ‖firstWeight f t₀ S α c x‖ ≤ E := by
  refine le_trans (norm_sum_card ?_) (h.index_size x)
  intro r hr
  rw [norm_mul,Frame.norm_small,mul_one]
  exact ha _ (mem_filter.mp hr).1

theorem first_nonzero {c : ZMod f.V} (he : firstWeight f t₀ S α c x ≠ 0) :
    ∃ r ∈ S, position f t₀ r = x := by
  obtain ⟨r,hr,_⟩ := exists_ne_zero_of_sum_ne_zero he
  exact ⟨r,mem_filter.mp hr⟩

theorem first_support (h : Grid f t₀ H P E S T) (α : Line → ℂ) :
    Exchange.supported f.star (t₀-f.shift) (jump f) (firstWeight f t₀ S α)
      (low f t₀ H) (high f t₀ H) := by
  intro c x hx
  obtain ⟨r,hr,rfl⟩ := first_nonzero hx
  have hu := h.rows r hr
  refine ⟨hu.bounds.1,hu.bounds.2,?_⟩
  rw [show (t₀:ℤ)-f.shift+jump f*position f t₀ r = time f t₀ (position f t₀ r)-f.shift by
    unfold time;ring,hu.time_eq]
  exact hu.row.unit_star h.valid

end Blocks

end
end
end Cubics
