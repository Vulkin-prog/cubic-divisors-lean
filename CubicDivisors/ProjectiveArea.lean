module

public import CubicDivisors.SupportedRanges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An error of one per dyadic denominator range, slope and root class -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

variable {B C₁ D v : ℤ} {W : Finset ℝ} {S₀ : Finset (ℤ × ℤ)}

theorem projective_compact (hw : Cover B C₁ D K W) (hK : 1 ≤ K) (hW : W.card ≤ 3)
    (hd : 0 < d) (ht : 0 < T) (hu : 0 < U)
    (hs : ∀ i ∈ S₀, Slice B C₁ D d T i ∧ |(i.2:ℝ)| ≤ 2*U) :
    (S₀.card:ℝ) ≤ 2 + ((smooth 2 (2*U)).card:ℝ) *
      (((res (indexPoly B C₁ D) d).card:ℝ) * (48*K*(1+T^2/d))) := by
  refine (projective_raw hw hK hd ht hu hs).trans ?_
  rw [classes,card_product,Nat.cast_mul]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : (W.card:ℝ) ≤ 3 := by exact_mod_cast hW
  calc
    _ ≤ 2*(3*((res (indexPoly B C₁ D) d).card:ℝ)) * (1+8*K*T^2/d) := by gcongr
    _ = ((res (indexPoly B C₁ D) d).card:ℝ) * (6+48*K*(T^2/d)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith

/-- An improvement on the vertical estimate for large prescribed divisors. -/
theorem projective_area (ha : Anisotropic B C₁ D) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U T : ℝ) (d : ℕ) (S : Finset (ℤ × ℤ)),
      1 ≤ 2*U → 0 < T → 0 < d →
      (∀ i ∈ S, Slice B C₁ D d T i ∧ |(i.2:ℝ)| ≤ 2*U) →
      (S.card:ℝ) ≤ C*(4*U*d)^ε*(1+T^2/d) := by
  obtain ⟨K,W,hK,hW,hw⟩ := width_cover ha
  obtain ⟨L,hL,hr⟩ := (index_local ha).bound hε
  obtain ⟨E,hE,he⟩ := smooth_card hε
  refine ⟨2+48*E*L*K,by linarith [show 0 ≤ 48*E*L*K by positivity],?_⟩
  intro U T d S hu ht hd hs
  have hp : 0 < U := by linarith
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hc : 1 ≤ (4*U*d)^ε :=
    one_le_rpow (by nlinarith) hε.le
  have h₁ : 2 ≤ 2*(4*U*d)^ε*(1+T^2/d) := by
    have hh := one_le_mul_of_one_le_of_one_le hc (show 1 ≤ 1+T^2/d from
      le_add_of_nonneg_right (by positivity))
    linarith
  refine (projective_compact hw hK hW hd ht hp hs).trans ?_
  rw [add_mul,add_mul]
  refine add_le_add h₁ ?_
  have h₂ := he 2 (2*U) (by decide) (by positivity)
  have h₃ := hr d hd
  refine (mul_le_mul h₂ (mul_le_mul_of_nonneg_right h₃ (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  rw [show 4*U*(d:ℝ) = (2*U*(2:ℕ))*(d:ℝ) by push_cast;ring,
    mul_rpow (by positivity : 0 ≤ 2*U*((2:ℕ):ℝ)) (by positivity)]
  ring

end Summation

end
end
end Cubics
