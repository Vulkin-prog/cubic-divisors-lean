module

public import CubicDivisors.SupportPart
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform power bounds for a fixed cost per distinct prime -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

theorem rpow_prod (S : Finset ℕ) (f : ℕ → ℕ) (ε : ℝ) :
    ((∏ p ∈ S, f p : ℕ):ℝ)^ε = ∏ p ∈ S, (f p:ℝ)^ε := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [prod_insert hp,prod_insert hp,Nat.cast_mul,mul_rpow (by positivity) (by positivity),ih]

theorem radical_dvd (hs : S ⊆ n.primeFactors) : (∏ x ∈ S, x) ∣ n :=
  (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd n)

theorem omega_bound (C : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 0 < n → (max 1 C)^n.primeFactors.card ≤ K*(n:ℝ)^ε := by
  let A := max 1 C
  have ha : 1 ≤ A := le_max_left ..
  let B := ⌊A^ε⁻¹⌋₊
  refine ⟨A^(B+1),one_le_pow₀ ha,?_⟩
  intro n hn
  let S := n.primeFactors.filter fun p => p ≤ B
  let U := n.primeFactors.filter fun p => ¬p ≤ B
  have hs : S ⊆ Iic B := fun p hp => mem_Iic.mpr (mem_filter.mp hp).2
  have hcard : S.card ≤ B+1 := (card_le_card hs).trans_eq (Nat.card_Iic _)
  have he : S.card + U.card = n.primeFactors.card := card_filter_add_card_filter_not _
  have hp : (∏ p ∈ U, p) ≤ n := Nat.le_of_dvd hn (radical_dvd (filter_subset _ _))
  rw [← he,pow_add]
  apply mul_le_mul (pow_le_pow_right₀ ha hcard) _ (by positivity) (by positivity)
  calc
    _ = ∏ _p ∈ U, A := (prod_const _).symm
    _ ≤ ∏ p ∈ U, (p:ℝ)^ε := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      have hh := Nat.lt_of_not_ge (mem_filter.mp hp).2
      have hh' : A^ε⁻¹ < (p:ℝ) := (Nat.floor_lt (by positivity)).mp hh
      exact (rpow_inv_rpow (show 0 ≤ A by linarith) hε.ne').symm.le.trans
        (rpow_le_rpow (by positivity) hh'.le hε.le)
    _ ≤ _ := by
      rw [← rpow_prod U (fun p => p)]
      exact rpow_le_rpow (by positivity) (Nat.cast_le.mpr hp) hε.le

end Summation

end
end
end Cubics
