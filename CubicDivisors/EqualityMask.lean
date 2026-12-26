module

public import CubicDivisors.Rectangles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Orthogonal separation of an arbitrary equality of labels -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

variable {H P H₁ Q n g K ε X R L Y δ : ℝ} {M V J i k m : ℕ} {l : ℤ}

variable {S T : Finset ℕ} {f g : ℕ → ℕ} {F G : ℕ → ℕ → ℂ}
variable {α β : ℕ → ℂ}

open scoped ComplexConjugate

theorem phase_norm [NeZero q] (a b c : ZMod q) : ‖phase a b c‖ = 1 := by
  rw [phase,ZMod.stdAddChar_apply]
  exact Circle.norm_coe _


theorem multiplied_average {ι : Type*} (T : Finset ι) (G : ι → ℕ → ℕ → ℂ)
    (F : ℕ → ℕ → ℂ)
    (ht : ∀ i ∈ T, ‖∑ x ∈ S, ∑ y ∈ S, α x * β y * G i x y‖ ≤ K)
    (he : ∀ x y, (T.card:ℂ) * F x y = ∑ i ∈ T, G i x y)
    (hp : T.Nonempty) :
    ‖∑ x ∈ S, ∑ y ∈ S, α x * β y * F x y‖ ≤ K := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hp))
  have hi : (T.card:ℂ) * (∑ x ∈ S, ∑ y ∈ S, α x * β y * F x y) =
      ∑ i ∈ T, ∑ x ∈ S, ∑ y ∈ S, α x * β y * G i x y := by
    rw [mul_sum,sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum,sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [mul_left_comm,he,mul_sum]
  rw [←Complex.norm_natCast,←norm_mul,hi]
  refine (norm_sum_le ..).trans ((sum_le_sum ht).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Complex.norm_natCast]

theorem Rect.equal_mod [NeZero q] (h : Rect S F K) (f g : ℕ → ZMod q) :
    Rect S (mask (fun x y ↦ f x = g y) F) K := by
  intro α β hα hβ
  refine multiplied_average (univ : Finset (ZMod q))
    (fun s x y ↦ phase 1 s (g y - f x) * F x y) _ ?_ ?_ univ_nonempty
  · intro s _
    have hu : ∀ x ∈ S, ‖α x * conj (phase 1 s (f x))‖ ≤ 1 := by
      simpa only [norm_mul,Complex.norm_conj,phase_norm,mul_one] using hα
    have hv : ∀ y ∈ S, ‖β y * phase 1 s (g y)‖ ≤ 1 := by
      simpa only [norm_mul,phase_norm,mul_one] using hβ
    refine le_trans (le_of_eq (congrArg norm ?_)) (h _ _ hu hv)
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [phase_sub]
    ring
  intro x y
  rw [←sum_mul,phase_sum isUnit_one,card_univ,ZMod.card]
  by_cases he : f x = g y <;> simp [he,mask]

theorem Rect.equal (h : Rect S F K) (f g : ℕ → ℕ) :
    Rect S (mask (fun x y ↦ f x = g y) F) K := by
  let m := S.sup f + S.sup g + 1
  let : NeZero m := ⟨by unfold m;omega⟩
  apply (h.equal_mod (fun x ↦ (f x:ZMod m)) (fun y ↦ (g y:ZMod m))).congr
  intro x hx y hy
  have hf : f x < m := by unfold m;have := le_sup (f:=f) hx;omega
  have hg : g y < m := by unfold m;have := le_sup (f:=g) hy;omega
  have hh : (f x:ZMod m) = (g y:ZMod m) ↔ f x = g y := by
    rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hg]
  by_cases he : f x = g y <;> simp [mask,hh,he]

end
end
end Cubics
