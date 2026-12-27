module

public import CubicDivisors.IdealAsymptotic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Elementary Mertens law for the degree-one prime ideals -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace PrimeAverage

open PolynomialVisits PolynomialVisits.IdealSums NumberField Ideal Filter
open scoped Topology nonZeroDivisors Polynomial

variable {K : Type*} [Field K] [NumberField K]
variable {p q n m k : ℕ} {I J P : Ideal (𝓞 K)}
variable {x y c C D ε : ℝ} {F : ℤ[X]}

def LogLaw (f : ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n →
    |sumLog f n - log n| ≤ ε*log n + A

def constant (K : Type*) [Field K] [NumberField K] (C D ε : ℝ) :=
  (D+dedekindZeta_residue K)*deg K*log 4 + 2*C*deg K*squareBudget +
    ε*C + |log ε| * C + D + dedekindZeta_residue K * deg K * squareBudget

theorem combined_error (hε : 0 < ε) (hC : 0 < C) (hD : 0 ≤ D)
    (hc : ∀ m, count K m ≤ C*m)
    (hw : ∀ m : ℕ, W absNorm (idealBall K m) ≤ C*(1+log m))
    (hd : ∀ m : ℕ, |count K m - dedekindZeta_residue K * m| ≤ ε*m+D)
    (hn : 0 < n) :
    dedekindZeta_residue K * |sumLog (degreeOne K) n - log n| ≤
      (2*deg K+C+1)*ε*log n + constant K C D ε := by
  let c := dedekindZeta_residue K
  have hr := dedekindZeta_residue_pos K
  have hl := log_natCast_nonneg n
  have he := first_error hε hC hD hc hd hn
  have hf := (log_gap K hε hn).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hw n) (by positivity))
    (mul_le_mul_of_nonneg_left (hc n) (abs_nonneg _)))
  have hg := mul_le_mul_of_nonneg_right (hd n) hl
  have hi := mul_le_mul_of_nonneg_left (higher_inertia K n)
    (by positivity : 0 ≤ dedekindZeta_residue K * n)
  have ht := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ))) hD
  rw [← abs_of_nonneg hl,← abs_mul,abs_of_nonneg hl] at hg
  rw [← abs_of_pos (by positivity : 0 < dedekindZeta_residue K * n),← abs_mul,
    abs_of_pos (by positivity : 0 < dedekindZeta_residue K * n)] at hi
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by positivity)
  rw [← abs_of_pos hr,← abs_mul,← abs_of_pos (show (0:ℝ) < n by positivity),← abs_mul,
    abs_of_pos (show (0:ℝ) < n by positivity)]
  unfold constant
  rw [abs_le] at he hf hg hi ⊢
  constructor <;> linarith only [he.1,he.2,hf.1,hf.2,hg.1,hg.2,hi.1,hi.2,ht,hD]

theorem degree_law (K : Type*) [Field K] [NumberField K] : LogLaw (degreeOne K) := by
  intro ε hε
  obtain ⟨c,C,hc,hC,h⟩ := idealBall_linear K
  have hn := deg_nonneg K
  have hr := dedekindZeta_residue_pos K
  let δ := ε * dedekindZeta_residue K / (2*deg K+C+1)
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨D,hD,hd⟩ := count_error K hδ
  refine ⟨constant K C D δ / dedekindZeta_residue K,
    by unfold constant;have := budget_nonneg;have := log_natCast_nonneg 4;norm_num at this;positivity,?_⟩
  intro n hn'
  have hu := combined_error hδ hC hD (fun m => (h m).2)
    (fun m => (Ball.compare (idealBall_ball K) hc.le hC.le h m).2) hd hn'
  apply le_of_mul_le_mul_left _ hr
  refine hu.trans_eq ?_
  rw [mul_add,mul_div_cancel₀ _ hr.ne',show (2*deg K+C+1)*δ = ε*dedekindZeta_residue K
    from mul_div_cancel₀ _ (by positivity : 2*deg K+C+1 ≠ 0)]
  ring

end PrimeAverage

end
end
end Cubics
