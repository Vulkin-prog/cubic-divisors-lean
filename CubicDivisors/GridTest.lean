module

public import CubicDivisors.RescaleExchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The periodic estimate for independently perturbed row and column weights -/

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

structure Normal (f : Frame) (H P : ℝ) : Prop where
  fit : (jump f:ℝ) ≤ H
  b : (f.b:ℝ) ≤ P
  small : P/f.b ≤ f.star
  large : (f.star:ℝ) ≤ H^4

def terms (f : Frame) [NeZero f.V] [NeZero f.star]
    (α : Line → ℂ) (β : Column → ℂ) (i : Line × Column) :=
  α i.1 * β i.2 * kernel f i.1 i.2

variable [NeZero f.V] [NeZero f.star]

theorem Grid.exchange (h : Grid f t₀ H P E S T) (he : Estimate H K)
    (hE : 0 < E) (hp : 0 < P) (hP : P ≤ H) (hn : Normal f H P)
    (ha : Bounded S α) (hb : Bounded T β) :
    ‖∑ r ∈ S, ∑ s ∈ T, α r * β s * kernel f r s‖ ≤
      E^2*(K*rate H (H/jump f) (P/f.b) f.V f.star) := by
  have hh : 0 < H := hp.trans_le hP
  have hj : (1:ℝ) ≤ jump f := by exact_mod_cast jump_pos f
  have hbg : (1:ℝ) ≤ f.b := by exact_mod_cast h.valid.hb
  have hu : IsUnit ((jump f:ℤ):ZMod f.star) := by rw [Int.cast_natCast];exact jump_unit h.valid
  rw [← grid_identity h hp]
  exact he.apply hE ((one_le_div (by positivity)).mpr hn.fit)
    (div_le_self hh.le hj) ((one_le_div (by positivity)).mpr hn.b)
    ((div_le_self hp.le hbg).trans hP) hn.small hn.large (length f t₀ H).le
    h.valid.hV h.valid.coeff_unit hu (first_support h α) (first_bound h ha)
    (second_period h hp β) (fun p _ => second_bound h hb p)

theorem Bounded.mul {ι : Type*} {S : Finset ι} {u u' : ι → ℂ}
    (hu : Bounded S u) (hv : ∀ i, ‖u' i‖ ≤ 1) :
    Bounded S (fun i => u i*u' i) := by
  intro i hi
  rw [norm_mul]
  exact (mul_le_mul (hu i hi) (hv i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem Grid.test (h : Grid f t₀ H P E S T) (he : Estimate H K)
    (hE : 0 < E) (hp : 0 < P) (hP : P ≤ H) (hn : Normal f H P)
    (ha : Bounded S α) (hb : Bounded T β) :
    Separation.Test (S ×ˢ T) Prod.fst Prod.snd (terms f α β)
      (E^2*(K*rate H (H/jump f) (P/f.b) f.V f.star)) := by
  intro a b hua hub
  rw [sum_product]
  apply le_trans _ (h.exchange he hE hp hP hn (ha.mul hua) (hb.mul hub))
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  unfold terms
  ring

end Blocks

end
end
end Cubics
