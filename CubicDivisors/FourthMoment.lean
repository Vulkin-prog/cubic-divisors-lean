module

public import CubicDivisors.WeightedFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Orthogonality of weighted waves counts collisions -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

open scoped ComplexConjugate
variable [NeZero q] {S : Finset ℕ} {u : ℕ → ZMod q} {α β γ : ℕ → ℂ}

variable {ι : Type*}

theorem wave_expansion (T : Finset ι) (f : ι → ZMod q) (b : ι → ℂ) (a s : ZMod q) :
    ((‖wave T f b a s‖^2:ℝ):ℂ) =
      ∑ p ∈ T ×ˢ T, (b p.1 * conj (b p.2)) * phase a s (f p.1 - f p.2) := by
  rw [Complex.ofReal_pow,←Complex.mul_conj',wave,map_sum,sum_mul_sum,sum_product]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [map_mul,phase_sub]
  ring

theorem wave_moment (ha : IsUnit a) (T : Finset ι) (f : ι → ZMod q) (b : ι → ℂ) :
    ((∑ s : ZMod q, ‖wave T f b a s‖^2:ℝ):ℂ) =
      ∑ p ∈ T ×ˢ T with f p.2 = f p.1, (b p.1 * conj (b p.2)) * (q:ℂ) := by
  rw [Complex.ofReal_sum]
  simp_rw [wave_expansion]
  rw [sum_comm,sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [←mul_sum,phase_sum ha]
  simp only [mul_ite,mul_zero]

theorem wave_bound (ha : IsUnit a) (T : Finset ι) (f : ι → ZMod q) {b : ι → ℂ}
    (hb : ∀ i ∈ T, ‖b i‖ ≤ 1) :
    (∑ s : ZMod q, ‖wave T f b a s‖^2) ≤
      (q:ℝ)*(((T ×ˢ T).filter fun p ↦ f p.2 = f p.1).card:ℝ) := by
  have hn : 0 ≤ ∑ s : ZMod q, ‖wave T f b a s‖^2 := by positivity
  rw [←Real.norm_of_nonneg hn,←Complex.norm_real,wave_moment ha]
  refine (norm_sum_le ..).trans ?_
  have hi (p) (hp : p ∈ (T ×ˢ T).filter fun p ↦ f p.2 = f p.1) :
      ‖b p.1 * conj (b p.2) * (q:ℂ)‖ ≤ (q:ℝ) := by
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
    rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity)
      ((mul_le_mul (hb _ hx) (hb _ hy) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine (sum_le_sum hi).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem fourth_moment (ha : IsUnit a) (u : ℕ → ZMod q) (hγ : ∀ x ∈ S, ‖γ x‖ ≤ 1) :
    (∑ s : ZMod q, ‖wave S u γ a s‖^4) ≤ q * energy S u := by
  have h := wave_bound ha (S ×ˢ S) (level u) (prod_bound hγ)
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun s _ ↦ ?_
  rw [←wave_square,norm_pow,←pow_mul]

end
end
end Cubics
