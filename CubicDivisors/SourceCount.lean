module

public import CubicDivisors.MaximalDiscrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform number of complete roots, including common factors -/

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

theorem source_card (F : ℤ[X]) (M P : ℝ) :
    ((sources F M P).card:ℝ) = ∑ m ∈ dyad M, ∑ d ∈ dyad P, ((res F (m*d)).card:ℝ) := by
  rw [← sum_product',sources,card_biUnion]
  · rw [Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [card_image_of_injective _ (fun _ _ he => congrArg Triple.z he)]
  · intro i _ j _ hne
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨_,_,hx⟩ := mem_image.mp hx
    obtain ⟨_,_,hy⟩ := mem_image.mp hx'
    exact hne (congrArg (fun r : Triple => (r.m,r.d)) (hx.trans hy.symm))

theorem sixth (hh : 2 ≤ H) : 4*H^4 ≤ H^6 := by
  rw [show H^6 = H^2*H^4 by ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem mod_limit (hh : 2 ≤ H) (hp : 1 ≤ P) (hu : P ≤ H)
    (hm : m ∈ dyad (H^3)) (hd : d ∈ dyad P) : ((m*d:ℕ):ℝ) ≤ H^6 := by
  have hm' := Exchange.dyad_upper (by positivity : 0 ≤ H^3) hm
  have hd' := Exchange.dyad_upper (by positivity : 0 ≤ P) hd
  rw [Nat.cast_mul]
  calc
    _ ≤ 2*H^3*(2*H) := by gcongr;linarith
    _ = 4*H^4 := by ring
    _ ≤ _ := sixth hh

theorem sources_bound (hf : Cubic F) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H P : ℝ, 2 ≤ H → 1 ≤ P → P ≤ H →
      ((sources F (H^3) P).card:ℝ) ≤ C*H^ε*(H^3*P) := by
  obtain ⟨K,hK,hr⟩ := hf.local_bound.bound (show 0 < ε/6 by positivity)
  refine ⟨4*K,by linarith,?_⟩
  intro H P hh hp hu
  rw [source_card]
  refine (sum_le_sum (g:=fun _ => ∑ _ ∈ dyad P, K*H^ε) ?_).trans ?_
  · intro m hm
    refine sum_le_sum fun d hd => ?_
    have he := mod_limit hh hp hu hm hd
    refine (hr _ (Nat.mul_pos (Exchange.dyad_pos hm) (Exchange.dyad_pos hd))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Real.rpow_le_rpow (by positivity) he (by positivity : 0 ≤ ε/6)).trans_eq ?_
    rw [← rpow_natCast_mul (by positivity : 0 ≤ H),
      show (↑(6:ℕ):ℝ)*(ε/6) = ε by push_cast;ring]
  · simp only [sum_const,nsmul_eq_mul]
    have hm := Exchange.dyad_count (by positivity : 0 ≤ H^3)
    have hd := Exchange.dyad_count (by positivity : 0 ≤ P)
    calc
      _ ≤ 2*H^3*(2*P*(K*H^ε)) := by gcongr
      _ = _ := by ring

end Interval

end
end
end Cubics
