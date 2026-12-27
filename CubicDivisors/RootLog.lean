module

public import CubicDivisors.LogLaw
public import PolynomialVisits.RootField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted prime average of the roots of an integral polynomial -/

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

/- Adapted from PolynomialVisits.{PrimeLaw,IntegralGenerator,NormalizeRoots,RootField}
   by Brice Pouly at 49465884d4260d85e59b2141fad6b8a79b706559 (Apache-2.0).
   The law transferred from the number field now concerns the logarithmic
   weight log(p)/p, rather than the reciprocal prime sum. -/

theorem LogLaw.congr {f g : ℕ → ℕ} (hf : LogLaw f)
    (he : ∀ᶠ p in atTop, p.Prime → f p = g p) : LogLaw g := by
  intro ε hε
  obtain ⟨A,hA,h⟩ := hf ε hε
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  let d := fun p : ℕ => (g p:ℝ)*(log p / p) - (f p:ℝ)*(log p / p)
  refine ⟨(∑ p ∈ range m, |d p|) + A,add_nonneg
    (sum_nonneg fun _ _ => abs_nonneg _) hA,fun n hn => ?_⟩
  have he' : sumLog g n - sumLog f n = ∑ p ∈ n.primesLE ∩ range m, d p := by
    rw [sumLog,sumLog,← sum_sub_distrib]
    refine (sum_subset inter_subset_left ?_).symm
    intro p hp hx
    have hh : m ≤ p := le_of_not_gt fun h => hx (mem_inter.mpr ⟨hp,mem_range.mpr h⟩)
    simp [hm p hh (Nat.mem_primesLE.mp hp).2]
  rw [← sub_add_sub_cancel (sumLog g n) (sumLog f n),add_left_comm (ε*log n)]
  refine (abs_add_le ..).trans (add_le_add ?_ (h n hn))
  rw [he']
  exact (abs_sum_le_sum_abs ..).trans
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => abs_nonneg _))

open Polynomial NumberField.RingOfIntegers Algebra
variable {P : ℤ[X]} {θ : 𝓞 K}

theorem generator_log (B : PowerBasis ℚ K)
    (he : algebraMap (𝓞 K) K θ = B.gen) : LogLaw (rho (minpoly ℤ θ)) := by
  refine (degree_law K).congr ?_
  filter_upwards [eventually_gt_atTop (exponent θ)] with p hp
  intro hpr
  let : Fact p.Prime := ⟨hpr⟩
  exact degreeOne_eq_rho fun hd ↦ hp.not_ge
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (exponent_nonzero B he)) hd)

theorem normalization_log (hP : 0 < P.natDegree)
    (h : LogLaw (rho P.integralNormalization)) : LogLaw (rho P) := by
  refine h.congr ?_
  filter_upwards [eventually_gt_atTop P.leadingCoeff.natAbs] with p hp
  intro hpr
  let : Fact p.Prime := ⟨hpr⟩
  exact (rho_normalization hP (cast_nonzero_large
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hP)) hp)).symm

theorem primitive_integral_log {R : ℤ[X]} (hm : R.Monic)
    (B : PowerBasis ℚ K) (hr : aeval B.gen R = 0)
    (hd : R.natDegree = Module.finrank ℚ K) : LogLaw (rho R) := by
  have hint : IsIntegral ℤ B.gen := ⟨R,hm,hr⟩
  let θ : 𝓞 K := ⟨B.gen,hint⟩
  have he : algebraMap (𝓞 K) K θ = B.gen := rfl
  let f := algebraMap ℤ ℚ
  have hf : Function.Injective f := Int.cast_injective
  have h₁ : R.map f = minpoly ℚ B.gen := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic B.isIntegral_gen) (hm.map f)
      (minpoly.dvd ℚ _ ?_) ?_
    · exact (aeval_map_algebraMap ℚ _ R).trans hr
    · rw [natDegree_map_eq_of_injective hf,hd,B.finrank,B.natDegree_minpoly]
  have h₂ : R = minpoly ℤ θ := by
    apply Polynomial.map_injective f hf
    exact h₁.trans (minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral)
  rw [h₂]
  exact generator_log B he

theorem root_field_log (hP : 0 < P.natDegree)
    (B : PowerBasis ℚ K) (hr : aeval B.gen P = 0)
    (hd : P.natDegree = Module.finrank ℚ K) : LogLaw (rho P) := by
  have hl := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hP)
  let c : ℚ := P.leadingCoeff
  have hc : c ≠ 0 := Int.cast_ne_zero.mpr hl
  let a := c • B.gen
  have he : a = P.leadingCoeff • B.gen := Int.cast_smul_eq_zsmul ℚ _ _
  have ht : Algebra.adjoin ℚ ({a} : Set K) = ⊤ := by
    apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := B)
    have h := (Algebra.adjoin ℚ ({a} : Set K)).smul_mem
      (Algebra.self_mem_adjoin_singleton ℚ a) c⁻¹
    change c⁻¹ • c • B.gen ∈ _ at h
    rwa [inv_smul_smul₀ hc] at h
  let B' := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ a) ht
  refine normalization_log hP (primitive_integral_log (monic_integralNormalization
    (ne_zero_of_natDegree_gt hP)) B' ?_ (natDegree_integralNormalization.trans hd))
  change aeval a _ = 0
  rw [he,integralNormalization_aeval_smul hP,hr,smul_zero]

theorem irreducible_log (hP : Irreducible (P.map (Int.castRingHom ℚ))) :
    LogLaw (rho P) := by
  let f := P.map (Int.castRingHom ℚ)
  let : Fact (Irreducible f) := ⟨hP⟩
  let K := AdjoinRoot f
  let B := AdjoinRoot.powerBasis hP.ne_zero
  have hf : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have ht : f.natDegree = P.natDegree := natDegree_map_eq_of_injective hf _
  let : NumberField K := NumberField.of_module_finite ℚ K
  refine root_field_log (ht ▸ hP.natDegree_pos) (K := K) B ?_ ?_
  · rw [← aeval_map_algebraMap ℚ]
    exact (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
  · rw [B.finrank]
    exact ht.symm.trans (AdjoinRoot.powerBasis_dim hP.ne_zero).symm

end PrimeAverage

end
end
end Cubics
