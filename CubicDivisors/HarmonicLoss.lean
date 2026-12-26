module

public import CubicDivisors.DifferenceSum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A divisor and a logarithm for averaging the gcd over positive shifts -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Exchange

variable {q : ℕ} {a : ZMod q}

variable {s i p e V c x y r z M u v : ℕ} {l B : ℤ} {P H H₁ K C δ R ε : ℝ}
variable {W : ℕ → ℕ → ℂ} {b : ℕ → ℕ → ℂ}
open scoped ComplexConjugate

theorem harmonic_subset {S : Finset ℕ} (hK : 1 ≤ K)
    (hs : ∀ i ∈ S, 0 < i ∧ (i:ℝ) ≤ K) :
    ∑ i ∈ S, (i:ℝ)⁻¹ ≤ 1 + log K := by
  have he := harmonic_floor_le_one_add_log K hK
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at he
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)) he
  intro i hi
  exact mem_Icc.mpr ⟨(hs _ hi).1,Nat.le_floor (hs _ hi).2⟩

theorem divisor_row {S : Finset ℕ} (hK : 1 ≤ K)
    (hs : ∀ i ∈ S, 0 < i ∧ (i:ℝ) ≤ K) {d : ℕ} (hd : d ∈ q.divisors) :
    ∑ i ∈ S with q.gcd i = d, (q.gcd i:ℝ)/i ≤ 1 + log K := by
  let T := S.filter fun i ↦ q.gcd i = d
  have hp := Nat.pos_of_mem_divisors hd
  have hdiv (i) (hi : i ∈ T) : d ∣ i := (mem_filter.mp hi).2 ▸ Nat.gcd_dvd_right q i
  have hj : Set.InjOn (fun i ↦ i/d) T := by
    intro x hx y hy he
    exact (Nat.mul_div_cancel' (hdiv x hx)).symm.trans
      ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' (hdiv y hy)))
  have hb (x) (hx : x ∈ T.image (fun i ↦ i/d)) : 0 < x ∧ (x:ℝ) ≤ K := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi₀,hK'⟩ := hs i (mem_filter.mp hi).1
    exact ⟨Nat.div_pos (Nat.le_of_dvd hi₀ (hdiv i hi)) hp,
      (Nat.cast_le.mpr (Nat.div_le_self i d)).trans hK'⟩
  have he := harmonic_subset hK hb
  rw [sum_image hj] at he
  refine le_trans (le_of_eq (sum_congr rfl fun i hi ↦ ?_)) he
  rw [(mem_filter.mp hi).2,Nat.cast_div (hdiv i hi) (by positivity),inv_div]

theorem harmonic_bound (hq : 0 < q) (hK : 1 ≤ K) (hp : 1 ≤ P) (hM : (M:ℝ) ≤ K) :
    harmonicGCD q (shifts P M) ≤ (q.divisors.card:ℝ) * (1+log K) := by
  have hs (i) (hi : i ∈ shifts P M) : 0 < i ∧ (i:ℝ) ≤ K := by
    obtain ⟨hl,hu,_⟩ := shift_range hp hi
    exact ⟨hl,(Nat.cast_le.mpr hu).trans hM⟩
  have hg (i) (_ : i ∈ shifts P M) : q.gcd i ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩
  rw [harmonicGCD,←sum_fiberwise_of_maps_to hg,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun d hd ↦ divisor_row hK hs hd

theorem digits_log (hK : 1 ≤ K) (hM : 4*(M:ℝ) ≤ K) :
    (digits M:ℝ) ≤ 1+log K / log 2 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : (2:ℝ)^(Nat.log 2 (4*M)) ≤ K := by
    by_cases h : M = 0
    · simpa [h] using hK
    apply le_trans _ hM
    exact_mod_cast Nat.pow_log_le_self 2 (show 4*M ≠ 0 by positivity)
  have hu := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hu
  rw [digits,Nat.cast_add,Nat.cast_one,add_comm]
  exact add_le_add_right ((le_div_iff₀ hp).mpr hu) _


end Exchange

end
end
end Cubics
