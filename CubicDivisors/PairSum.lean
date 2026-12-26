module

public import CubicDivisors.PairPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A weighted primitive-pair estimate without exceptional ranges -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

variable {B C₁ D v : ℤ} {W : Finset ℝ} {S₀ : Finset (ℤ × ℤ)}

variable {A : ℝ} {i : ℤ × ℤ} {J : ℕ}

structure PairBudget (B C₁ D : ℤ) (Y E : ℝ) : Prop where
  ge : 1 ≤ E
  smooth_count : ∀ b : ℕ, 0 < b → (b:ℝ) ≤ Y → ((smooth b Y).card:ℝ) ≤ E
  area_count : ∀ (U T : ℝ) (d : ℕ) (S : Finset (ℤ × ℤ)), 1 ≤ 2*U → U ≤ Y →
    0 < T → 0 < d → (d:ℝ) ≤ Y →
    (∀ i ∈ S, Slice B C₁ D d T i ∧ |(i.2:ℝ)| ≤ 2*U) →
    (S.card:ℝ) ≤ E*(1+T^2/d)

theorem one_block (h : PairBudget B C₁ D Y E) (hu : 1 ≤ 2*U) (hU : U ≤ Y)
    (ha : 1 ≤ A)
    (hs : ∀ i ∈ S₀, PairRange B C₁ D U A Y i ∧ part B C₁ D m i = d ∧
      shell (value B C₁ D i) = J) :
    (∑ i ∈ S₀, pricePair B C₁ D m U i) ≤ E*(6*A*U^2) := by
  have he := h.ge
  rcases S₀.eq_empty_or_nonempty with hf|⟨j,hj⟩
  · rw [hf,sum_empty];positivity
  obtain ⟨hp,hm,hq⟩ := hs j hj
  have hd : 0 < d := hm ▸ hp.part_pos m
  have hd' : (d:ℝ) ≤ Y := hm ▸ (Nat.cast_le.mpr (hp.part_small m)).trans hp.cap
  have hn : 0 < J := hq ▸ shell_pos _
  have hx : (d:ℝ) ≤ 2*J := by
    exact_mod_cast ((hm ▸ hp.part_small m : d ≤ value B C₁ D j).trans (hp.dyad_value hq).2)
  let T := (2*(J:ℝ))^(1/3:ℝ)
  have hc := h.area_count U T d S₀ hu hU (by unfold T; positivity) hd hd'
    (fun i hi => (hs _ hi).1.within (hs _ hi).2.1 (hs _ hi).2.2)
  have hv := charge hu (by positivity : 0 < (J:ℝ))
    (by exact_mod_cast hd : (1:ℝ) ≤ d) hx (hp.dyad_value hq).1 ha
  calc
    _ ≤ ∑ _ ∈ S₀, √((d:ℝ)*(U^3/J)) :=
      sum_le_sum fun i hi => (hs i hi).1.cost hu (hs i hi).2.1 (hs i hi).2.2
    _ = (S₀.card:ℝ)*√((d:ℝ)*(U^3/J)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ √((d:ℝ)*(U^3/J)))).trans
      ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left hv (by positivity)))

theorem price_total_pairs (h : PairBudget B C₁ D Y E) (hY : 2 ≤ Y)
    (hu : 1 ≤ 2*U) (hU : U ≤ Y) (ha : 1 ≤ A) (hm : 0 < m) (hm' : (m:ℝ) ≤ Y)
    (hs : ∀ i ∈ S₀, PairRange B C₁ D U A Y i) :
    (∑ i ∈ S₀, pricePair B C₁ D m U i) ≤ 6*A*E^3*U^2 := by
  let f (i : ℤ × ℤ) := (part B C₁ D m i,shell (value B C₁ D i))
  let S := smooth m Y ×ˢ smooth 2 Y
  have he := h.ge
  have hh (i : ℤ × ℤ) (hi : i ∈ S₀) : f i ∈ S :=
    mem_product.mpr ⟨(hs _ hi).part_mem m,(hs _ hi).dyad_mem⟩
  have hn : (S.card:ℝ) ≤ E*E := by
    unfold S
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul (h.smooth_count m hm hm') (h.smooth_count 2 (by decide)
      (by simpa using hY)) (by positivity) (by positivity)
  rw [← sum_fiberwise_of_maps_to hh]
  refine le_trans (b := ∑ _ ∈ S, E*(6*A*U^2)) (sum_le_sum ?_) ?_
  · intro j _
    apply one_block (m := m) (d := j.1) (J := j.2) h hu hU ha
    intro i hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    exact ⟨hs i hi,(Prod.mk.inj (show (part B C₁ D m i,shell (value B C₁ D i)) =
      (j.1,j.2) from hj))⟩
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ E*(6*A*U^2))).trans_eq (by ring)

end Summation

end
end
end Cubics
