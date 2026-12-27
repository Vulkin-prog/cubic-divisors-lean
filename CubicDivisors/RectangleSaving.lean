module

public import CubicDivisors.RectangleRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform power bound, without a lower endpoint in any coordinate -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Mass

open PolynomialVisits Cubics.Summation Cubics.PrimeAverage Filter
open scoped Topology Polynomial

variable {F : ℤ[X]} {X Y Z H M R T B C K a b r s t x y ε : ℝ}
variable {p q n m d k j : ℕ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {U : Finset ι}
variable {A : ι → Finset ℕ} {v u : ι → ℕ} {lo hi : ι → ℝ}

open Cubics.Interval Cubics.Expansion Cubics.Blocks

variable {P : ℝ} {β : ℕ → ℕ → ℂ} {S T₀ : Finset ℕ}

theorem uniform_roots (hf : Cubic F) (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ Z : ℝ, 2 ≤ Z → ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 4*Z^2 →
      (rho F n:ℝ) ≤ B*Z^ε := by
  obtain ⟨B,hB,h⟩ := hf.local_bound.bound (show 0 < ε/4 by positivity)
  refine ⟨B,hB,?_⟩
  intro Z hz n hn hu
  let _ : NeZero n := ⟨hn.ne'⟩
  have he : 4*Z^2 ≤ Z^4 := by
    rw [show Z^4 = Z^2*Z^2 by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [← res_count]
  refine (h n hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (Real.rpow_le_rpow (by positivity) (hu.trans he) (by positivity : 0 ≤ ε/4)).trans_eq ?_
  rw [← rpow_natCast_mul (by positivity : 0 ≤ Z),
      show (↑(4:ℕ):ℝ)*(ε/4) = ε by push_cast;ring]

theorem rectangle_saving (hf : Cubic F) (hε : 0 < ε) (U : Finset ι) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (X Z H P r s : ℝ) (A : ι → Finset ℕ) (S : Finset ℕ),
      0 ≤ X → X ≤ Z → 2 ≤ Z → 0 < H → 1 ≤ P → r ≤ 1 → s ≤ 1 →
      H^3 ≤ Z^r → P ≤ Z^s → rate r s < 1 → Permitted A Z → S ⊆ primes Z →
      |rectangle F X Z (H^3) P U A S| ≤ D*Z^ε*Z^liftRate r s := by
  obtain ⟨B,hB,h⟩ := uniform_roots hf hε
  obtain ⟨C,hC,ht⟩ := maximal_strong hf hε
  let D₁ := (choices ι:ℝ)*(1+U.card)*C*4
  let D₂ := (choices ι:ℝ)*16*B
  refine ⟨D₁+D₂,by unfold D₁ D₂;positivity,?_⟩
  intro X Z H P r s A S hx hx' hz hh hp hr hs hu hv hl ha hs'
  have hz' : 1 < Z := by linarith
  have hm : H^3 ≤ Z := hu.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hz'.le hr)
  have hd : P ≤ Z := hv.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hz'.le hs)
  have h₁ : 0 ≤ D₁ := by unfold D₁;positivity
  have h₂ : 0 ≤ D₂ := by unfold D₂;positivity
  by_cases he : 2 ≤ H ∧ P ≤ H
  · have h₃ : H ≤ Z := (show H ≤ H^3 by
      simpa using pow_le_pow_right₀ (by linarith [he.1] : 1 ≤ H) (by decide : 1 ≤ (3:ℕ))).trans hm
    have hu' := (ht H P X he.1 hp he.2 hx _ (extended hx)).1 _ (col_weight F P hz' hs')
    have hc := rectangle_cost hz' hx hx' hh (by positivity) hu hv hl
    refine (rectangle_le F hx hz' (H^3) P U ha hs').trans ?_
    have ht' := hu'.trans (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ C*H^ε))
    calc
      _ ≤ (choices ι:ℝ)*(1+U.card)*(C*H^ε*(4*Z^liftRate r s)) := by gcongr
      _ = D₁*H^ε*Z^liftRate r s := by unfold D₁;ring
      _ ≤ _ := by gcongr;exact le_add_of_nonneg_right h₂
  · have hu' (m) (hm' : m ∈ dyad (H^3)) (d) (hd' : d ∈ dyad P) :
        (rho F (m*d):ℝ) ≤ B*Z^ε := by
      refine h _ hz _ (Nat.mul_pos (Exchange.dyad_pos hm') (Exchange.dyad_pos hd')) ?_
      have hl' : (m:ℝ) ≤ 2*Z := by linarith [Exchange.dyad_upper (by positivity) hm']
      have hd'' : (d:ℝ) ≤ 2*Z := by linarith [Exchange.dyad_upper (by positivity) hd']
      rw [Nat.cast_mul]
      exact (mul_le_mul hl' hd'' (by positivity) (by positivity)).trans_eq (by ring)
    refine (rectangle_trivial hx hz' (by positivity) (by positivity) U ha hs' (by positivity) hu').trans ?_
    calc
      _ ≤ (choices ι:ℝ)*(4*(B*Z^ε))*(4*Z^liftRate r s) :=
        mul_le_mul_of_nonneg_left (bad_rectangle hz' hh hp hu hv hl he) (by positivity)
      _ = D₂*Z^ε*Z^liftRate r s := by unfold D₂;ring
      _ ≤ _ := by gcongr;exact le_add_of_nonneg_left h₁

end Mass

end
end
end Cubics
