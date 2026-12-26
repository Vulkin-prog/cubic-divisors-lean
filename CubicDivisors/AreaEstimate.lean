module

public import CubicDivisors.VerticalCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The index-form area bound with an unrestricted height parameter -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

variable {B C₁ D v : ℤ} {W : Finset ℝ} {S₀ : Finset (ℤ × ℤ)}

theorem int_count (S : Finset ℤ) (h : 0 ≤ U) (hc : ∀ i ∈ S, |(i:ℝ)| ≤ 2*U) :
    (S.card:ℝ) ≤ 1 + 4*U := by
  refine (separated_count S (fun i => (i:ℝ)) (a := -(2*U))
    (by positivity : 0 ≤ 4*U) (by norm_num : (0:ℝ) < 1) ?_ ?_).trans_eq (by ring)
  · intro i hi
    have hh := abs_le.mp (hc i hi)
    constructor <;> linarith
  · intro i _ j _ he
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr he)

theorem slice_raw (hw : Cover B C₁ D K W) (hK : 1 ≤ K) (hd : 0 < d)
    (ht : 0 < T) (hu : 0 ≤ U)
    (hs : ∀ i ∈ S₀, Slice B C₁ D d T i ∧ |(i.2:ℝ)| ≤ 2*U) :
    (S₀.card:ℝ) ≤ (classes B C₁ D d W).card * (1+4*U+4*K*(T+T^2)/d) := by
  let V := S₀.image Prod.snd
  have hh (i : ℤ × ℤ) (hi : i ∈ S₀) : i.2 ∈ V := mem_image_of_mem _ hi
  have hn : (V.card:ℝ) ≤ 1+4*U := by
    refine int_count V hu fun v hv => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (hs i hi).2
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := V) (s := S₀) hh,Nat.cast_sum]
  refine le_trans (b := ∑ v ∈ V, ((classes B C₁ D d W).card:ℝ) *
    (1+2*K*width T |(v:ℝ)| / d)) ?_ ?_
  · refine sum_le_sum fun v _ => vertical hw hK hd ht fun i hi => ?_
    exact ⟨(hs _ (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add hn (div_le_div_of_nonneg_right ?_ (by positivity))
  exact (mul_le_mul_of_nonneg_left (width_int ht V) (by positivity : 0 ≤ 2*K)).trans_eq
    (by ring)

theorem area (ha : Anisotropic B C₁ D) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U T : ℝ) (d : ℕ) (S : Finset (ℤ × ℤ)),
      1 ≤ U → 0 < T → 0 < d →
      (∀ i ∈ S, Slice B C₁ D d T i ∧ |(i.2:ℝ)| ≤ 2*U) →
      (S.card:ℝ) ≤ C*(d:ℝ)^ε*(T^2/d+U) := by
  obtain ⟨K,W,hK,hW,hw⟩ := width_cover ha
  obtain ⟨L,hL,hr⟩ := (index_local ha).bound hε
  refine ⟨3*L*(5+8*K),by nlinarith,?_⟩
  intro U T d S hu ht hd hs
  have hc : ((classes B C₁ D d W).card:ℝ) ≤ 3 * (L * (d:ℝ)^ε) := by
    rw [classes,card_product,Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hW) (hr d hd) (by positivity) (by norm_num)
  have he : T+T^2 ≤ d*U + 2*T^2 := by
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [sq_nonneg (T-1)]
  have hp : (1+4*U+4*K*(T+T^2)/d) ≤ (5+8*K)*(T^2/d+U) := by
    have hd' : 0 < (d:ℝ) := by positivity
    calc
      _ ≤ 5*U + 4*K*(d*U+2*T^2)/d :=
        add_le_add (by linarith) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left he (by positivity)) hd'.le)
      _ = 5*U + 4*K*(U+2*(T^2/d)) := by field_simp
      _ ≤ _ := by nlinarith [show 0 ≤ T^2/(d:ℝ) by positivity]
  exact (slice_raw hw hK hd ht (by linarith) hs).trans
    ((mul_le_mul hc hp (by positivity) (by positivity)).trans_eq (by ring))

/-- The area estimate of §7. The horizontal bound on `u` is unnecessary. -/
theorem area_ratio (ha : Anisotropic B C₁ D) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U R : ℝ) (d : ℕ) (S : Finset (ℤ × ℤ)),
      1 ≤ U → 0 < R → 0 < d →
      (∀ i ∈ S, IsCoprime i.1 i.2 ∧ (d:ℤ) ∣ idx B C₁ D i.1 i.2 ∧
        |((idx B C₁ D i.1 i.2:ℤ):ℝ)| ≤ U^3/R ∧ |(i.2:ℝ)| ≤ 2*U) →
      (S.card:ℝ) ≤ C*(d:ℝ)^ε*(U^2/(d*R^(2/3:ℝ))+U) := by
  obtain ⟨C,hC,h⟩ := area ha hε
  refine ⟨C,hC,?_⟩
  intro U R d S hu hr hd hs
  have he : (R^(1/3:ℝ))^3 = R := by
    rw [← rpow_mul_natCast hr.le]
    norm_num
  have he' : (R^(1/3:ℝ))^2 = R^(2/3:ℝ) := by
    rw [← rpow_mul_natCast hr.le]
    norm_num
  refine (h U (U/R^(1/3:ℝ)) d S hu (by positivity) hd ?_).trans_eq ?_
  · intro i hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs i hi
    exact ⟨⟨h₁,h₂,by rwa [div_pow,he]⟩,h₄⟩
  · rw [div_pow,he',div_div,mul_comm (R^(2/3:ℝ))]

end Summation

end
end
end Cubics
