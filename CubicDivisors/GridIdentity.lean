module

public import CubicDivisors.GridWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The complete product grid as one periodic exchange sum -/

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

variable [NeZero f.V]

theorem unroll (S : Finset Line) (t₀ : ℕ) (α : Line → ℂ) (c : ZMod f.V) (a : ℤ → ℂ) :
    (∑ᶠ j, firstWeight f t₀ S α c j * a j) =
      ∑ r ∈ S, α r * f.small r.t r.k c * a (position f t₀ r) := by
  let I := S.image (position f t₀)
  have he (r : Line) (hr : r ∈ S) : position f t₀ r ∈ I := mem_image_of_mem _ hr
  have hh : Function.support (fun j => firstWeight f t₀ S α c j * a j) ⊆ I := by
    intro x hx
    obtain ⟨r,hr,h⟩ := first_nonzero (left_ne_zero_of_mul (Function.mem_support.mp hx))
    exact mem_image.mpr ⟨r,hr,h⟩
  rw [finsum_eq_sum_of_support_subset _ hh,← sum_fiberwise_of_maps_to he]
  refine sum_congr rfl fun j _ => ?_
  rw [firstWeight,sum_mul]
  exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]

variable [NeZero f.star]

def kernel (f : Frame) [NeZero f.V] [NeZero f.star] (r : Line) (s : Column) :=
  f.small r.t r.k s.p * f.localWeight s.p s.θ r.t * f.long r.t s.p

theorem norm_kernel (r : Line) (s : Column) : ‖kernel f r s‖ ≤ 1 := by
  rw [kernel,norm_mul,norm_mul,Frame.norm_small,one_mul,Frame.long,
    ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  exact Frame.norm_localWeight ..

theorem one_column (h : Grid f t₀ H P E S T) (α : Line → ℂ) (β : Column → ℂ) (p : ℕ) :
    (∑ᶠ x, Exchange.summand (t₀-f.shift) (jump f) (f.coeff:ZMod f.star)
      (firstWeight f t₀ S α) (secondWeight f t₀ T β) p x) =
    ∑ r ∈ S, ∑ s ∈ T with s.p = p, α r * β s * kernel f r s := by
  simp only [Exchange.summand,mul_assoc]
  rw [unroll S t₀ α (p:ZMod f.V)]
  refine sum_congr rfl fun r hr => ?_
  have he := (h.rows r hr).time_eq
  have hh : (t₀:ℤ)-f.shift+jump f*position f t₀ r = r.t-f.shift := by
    rw [← he]
    unfold time
    ring
  rw [hh,secondWeight,he,sum_mul,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [kernel,Frame.long,(mem_filter.mp hs).2]
  ring

theorem grid_identity (h : Grid f t₀ H P E S T) (hp : 0 < P) (α : Line → ℂ) (β : Column → ℂ) :
    Exchange.exchangeSum (P/f.b) (t₀-f.shift) (jump f) (f.coeff:ZMod f.star)
      (firstWeight f t₀ S α) (secondWeight f t₀ T β) =
    ∑ r ∈ S, ∑ s ∈ T, α r * β s * kernel f r s := by
  simp only [Exchange.exchangeSum,one_column h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_fiberwise_of_maps_to (g := Column.p)
    (fun s hs => (h.columns _ hs).moduli h.valid hp) _

end Blocks

end
end
end Cubics
