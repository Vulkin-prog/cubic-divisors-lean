module

public import CubicDivisors.PrimePortions
public import CubicDivisors.ClassHits
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform growth estimates on the actual dyadic interval -/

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

theorem dyad_iff (hx : 0 ≤ X) : n ∈ dyad X ↔ X < n ∧ (n:ℝ) ≤ 2*X := by
  rw [dyad,mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff (by positivity)]

theorem growth_at (hf : Cubic F) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^3 ≤ 2 * value F n ∧
      (value F n:ℝ) ≤ 2 * |(lead F:ℝ)| * (n:ℝ)^3 := by
  let f := F.map (Int.castRingHom ℝ)
  obtain ⟨φ,hφ,he⟩ := f.isEquivalent_atTop_lead.exists_eq_mul
  have hd : f.natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α:=ℝ)),hf.degree]
  have hl : f.leadingCoeff = lead F := by
    rw [Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α:=ℝ)),
      lead,← hf.degree,Polynomial.coeff_natDegree];rfl
  have hL : 1 ≤ |(lead F:ℝ)| := by
    exact_mod_cast Int.one_le_abs hf.leading
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually he,ht.eventually (hφ.eventually
    (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2)))] with n hn hb
  obtain ⟨h₁,h₂⟩ := hb
  have hev : f.eval (n:ℝ) = ((F.eval (n:ℤ) : ℤ):ℝ) := by
    simpa only [Int.coe_castRingHom,Int.cast_natCast] using
      (Polynomial.eval_map_apply (p:=F) (Int.castRingHom ℝ) (n:ℤ))
  have heq : (value F n:ℝ) = φ n * (|(lead F:ℝ)| * (n:ℝ)^3) := by
    change f.eval (n:ℝ) = φ n * (f.leadingCoeff * (n:ℝ)^f.natDegree) at hn
    rw [value,Nat.cast_natAbs,Int.cast_abs,← hev,hn,hl,hd,abs_mul,abs_mul,
      abs_of_pos (show 0 < φ n by linarith), abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3)]
  rw [heq]
  have h : 0 ≤ (n:ℝ)^3 := by positivity
  have hh : 0 ≤ |(lead F:ℝ)| * (n:ℝ)^3 := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₁.le hh,mul_le_mul_of_nonneg_right hL h]
  · linarith [mul_le_mul_of_nonneg_right h₂.le hh]

def Scaled (F : ℤ[X]) (X C : ℝ) :=
  ∀ n ∈ dyad X, value F n ≠ 0 ∧ (value F n:ℝ) ≤ (C*X)^3 ∧ X^3 ≤ 2 * value F n

theorem scaling (hf : Cubic F) : ∃ C : ℝ, 2 ≤ C ∧ ∀ᶠ X in atTop, Scaled F X C := by
  let C := 2+16*|(lead F:ℝ)|
  have hc : 2 ≤ C := by unfold C; linarith [abs_nonneg (lead F:ℝ)]
  have he : 16*|(lead F:ℝ)| ≤ C^3 :=
    (show 16*|(lead F:ℝ)| ≤ C by unfold C;linarith).trans
      (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (growth_at hf)
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_gt_atTop (N:ℝ)] with X hx n hn
  have hp : 0 < X := lt_of_le_of_lt (by positivity) hx
  obtain ⟨h₁,h₂⟩ := (dyad_iff hp.le).mp hn
  have h₃ : N ≤ n := by exact_mod_cast (hx.trans h₁).le
  obtain ⟨hl,hu⟩ := hN _ h₃
  have hl' := (pow_le_pow_left₀ hp.le h₁.le 3).trans hl
  have hne : 0 < (value F n:ℝ) := by linarith [show 0 < X^3 by positivity]
  refine ⟨by exact_mod_cast hne.ne',hu.trans ?_,hl'⟩
  rw [mul_pow]
  calc
    _ ≤ 2 * |(lead F:ℝ)| * (2*X)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)
    _ = 16 * |(lead F:ℝ)| * X^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

theorem normalized_lower (hc : 2 ≤ C) (hx : 1 < X) (hm : m ≠ 0)
    (hl : X^3 ≤ 2 * (m:ℝ)) :
    3 - log (2*C^3) / log (C*X) ≤ log m / log (C*X) := by
  have hp : 0 < C := by linarith
  have hx' : 0 < X := by linarith
  have hz := hx.trans_le (le_mul_of_one_le_left hx'.le (by linarith : 1 ≤ C))
  have htt := log_le_log (by positivity) hl
  rw [log_pow,log_mul (by norm_num) (by positivity)] at htt
  push_cast at htt
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (log_pos hz), log_mul hp.ne' hx'.ne',
    log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  linarith

end Mass

end
end
end Cubics
