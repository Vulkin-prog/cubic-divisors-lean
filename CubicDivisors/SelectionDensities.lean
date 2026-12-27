module

public import CubicDivisors.SelectionBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact factorization of local densities along each ordered selection -/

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

theorem one_root (F : ℤ[X]) : rho F 1 = 1 := by
  rw [← res_count,res_product F one_pos]
  simp

theorem rho_coprime (F : ℤ[X]) (hm : 0 < m) (hp : 0 < p) (hc : m.Coprime p) :
    rho F (m*p) = rho F m * rho F p := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero p := ⟨hp.ne'⟩
  rw [← res_count,← res_count,← res_count,card_mul F hc]

theorem root_count (F : ℤ[X]) (ha : Permitted A Z) (hv : v ∈ ordered U A) :
    rho F (number U v) = ∏ i ∈ U, rho F (v i) := by
  induction U using Finset.induction_on generalizing v with
  | empty => simp [number,one_root]
  | @insert i U hi ih =>
    obtain ⟨hu,hp,hn⟩ := order_drop hi hv
    let u := Function.update v i 1
    have he : v = Function.update u i (v i) := by simp [u]
    have hpr := (mem_primes.mp (ha i hp)).1
    conv_lhs => rw [he,number_update hi]
    conv_rhs => rw [he,prod_update hi (rho F)]
    rw [rho_coprime F (number_pos ha hu) hpr.pos (coprime ha hu hpr hn),ih hu]

theorem weight_density (F : ℤ[X]) (ha : Permitted A Z) (hv : v ∈ ordered U A) :
    weight Z U v * density F (number U v) = ∏ i ∈ U, atom F Z (v i) := by
  rw [density,root_count F ha hv]
  simp only [atom,density,weight,prod_mul_distrib,prod_div_distrib,number,Nat.cast_prod]

theorem roots_uniform (hf : Cubic F) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Z : ℝ) (A : ι → Finset ℕ) (U : Finset ι) (v : ι → ℕ),
      Permitted A Z → v ∈ ordered U A → (rho F (number U v):ℝ) ≤ C := by
  obtain ⟨B,hB,h⟩ := local_max hf
  refine ⟨B ^ Fintype.card ι,one_le_pow₀ hB,?_⟩
  intro Z A U v ha hv
  rw [root_count F ha hv,Nat.cast_prod]
  refine le_trans ?_ (pow_le_pow_right₀ hB (card_le_univ U))
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun i hi => by
    simpa using h _ 1 (prime_selected ha hv hi) one_pos

end Mass

end
end
end Cubics
