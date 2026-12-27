module

public import CubicDivisors.RootLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cumulative logarithmic law on the whole closed unit interval -/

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

variable {f : ℕ → ℕ} {Z t : ℝ}

theorem log_round (hx : 1 ≤ x) : log x - log 2 ≤ log ⌊x⌋₊ ∧ log ⌊x⌋₊ ≤ log x := by
  have hm : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have ht : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hm
  have hl := Nat.lt_floor_add_one x
  have hu := Real.log_le_log (by linarith : 0 < x)
    (show x ≤ 2*(⌊x⌋₊:ℝ) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at hu
  exact ⟨by linarith,Real.log_le_log (by positivity) (Nat.floor_le (by linarith))⟩

theorem LogLaw.uniform (hf : LogLaw f) (hε : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |sumLog f ⌊Z^t⌋₊/log Z - t| ≤ ε := by
  obtain ⟨A,hA,h⟩ := hf (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop ((A+log 2)/(ε/2)))] with Z hz he
  intro t ht ht'
  have hy : 1 ≤ Z^t := Real.one_le_rpow hz.le ht
  have hl := Real.log_pos hz
  have hu : A+log 2 ≤ log Z*(ε/2) := (div_le_iff₀ (by positivity : 0 < ε/2)).mp he
  have hb := abs_le.mp (h ⌊Z^t⌋₊ (Nat.floor_pos.mpr hy))
  obtain ⟨h₁,h₂⟩ := log_round hy
  rw [Real.log_rpow (by linarith : 0 < Z)] at h₁ h₂
  have hm : log ⌊Z^t⌋₊ ≤ log Z := h₂.trans (mul_le_of_le_one_left hl.le ht')
  have hv := mul_le_mul_of_nonneg_left hm hε.le
  rw [div_sub' hl.ne',abs_div,abs_of_pos hl,div_le_iff₀ hl,abs_le]
  constructor <;> linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem LogLaw.cumulative (hf : LogLaw f) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Tendsto (fun Z : ℝ => sumLog f ⌊Z^t⌋₊/log Z) atTop (𝓝 t) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hf.uniform (show 0 < ε/2 by positivity)] with Z hz
  rw [Real.dist_eq]
  exact (hz t ht ht').trans_lt (by linarith)

end PrimeAverage

end
end
end Cubics
