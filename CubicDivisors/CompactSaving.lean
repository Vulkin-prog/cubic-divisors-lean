module

public import CubicDivisors.DivisorMaximal
public import CubicDivisors.BoxDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform power saving for the two maximal estimates with divisor weights -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

open Cubics.Expansion Cubics.Summation Cubics.Blocks
open scoped Polynomial
variable {F : ℤ[X]} {A C D H X P M ε : ℝ} {α β : ℕ → ℕ → ℂ}
variable {W : Span → Span → Prop}

open Cubics.Mass
variable {S : Set (ℝ × ℝ)} {u v : ℝ}

theorem domain_rate (h : triangle u v) : Mass.rate u v < 1 ∧ u < 1 := by
  obtain ⟨hl,ha,hb⟩ := triangle_iff.mp h
  exact ⟨max_lt (by linarith) (by linarith),by linarith⟩

theorem uniform_margin (hk : IsCompact S) (hs : ∀ z ∈ S, triangle z.1 z.2) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ S, liftRate z.1 z.2 + η ≤ 1 - η := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  have hc : Continuous (fun z : ℝ × ℝ => liftRate z.1 z.2) := by
    unfold liftRate Mass.rate;fun_prop
  obtain ⟨z,hz,hu⟩ := hk.exists_isMaxOn h hc.continuousOn
  have hv : liftRate z.1 z.2 < 1 := by
    unfold liftRate; linarith [(domain_rate (hs z hz)).1]
  refine ⟨(1-liftRate z.1 z.2)/2,by linarith,?_⟩
  intro t ht
  have he : liftRate t.1 t.2 ≤ liftRate z.1 z.2 := hu ht
  linarith

theorem saving_price (hS : triangle u v) (hh : 2 ≤ H) (hp : 1 ≤ P)
    (hx : 1 < X) (hu : H^3 ≤ X^u) (hv : P ≤ X^v) (he : 0 < ε)
    (hs : liftRate u v + ε ≤ 1 - ε) (hc : 1 ≤ C) :
    C*H^ε * cost (H^3*P) (errorSize H P) X ≤ 4*C*X^(1-ε) := by
  have hh' : 0 < H := by linarith
  have hx' : 0 < X := by linarith
  have hl := domain_rate hS
  have hc' : 0 < C := by linarith
  have he' : H ≤ X :=
    (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0)).trans
      (hu.trans ((Real.rpow_le_rpow_of_exponent_le hx.le hl.2.le).trans_eq (Real.rpow_one X)))
  apply (mul_le_mul_of_nonneg_left (rectangle_cost hx hx'.le le_rfl hh' (by linarith)
    hu hv hl.1) (by positivity : 0 ≤ C*H^ε)).trans
  calc
    _ ≤ C*X^ε*(4*X^liftRate u v) := by gcongr
    _ = 4*C*X^(liftRate u v+ε) := by rw [Real.rpow_add hx'];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx.le hs) (by positivity)

theorem compact_saving (hf : Cubic F) (ha : 0 ≤ A) (hk : IsCompact S)
    (hs : ∀ z ∈ S, triangle z.1 z.2) :
    ∃ η B : ℝ, 0 < η ∧ 1 ≤ B ∧ ∀ H P X r s : ℝ, 2 ≤ H → 1 ≤ P → P ≤ H →
      1 < X → (r,s) ∈ S → H^3 ≤ X^r → P ≤ X^s →
      ∀ W : Span → Span → Prop, Within X W →
      ∀ α β, divisorWeight F (H^3) A α → divisorWeight F P A β →
        doubleMax F (H^3) P α β W ≤ B*X^(1-η) ∧ doubleMax F P (H^3) β α W ≤ B*X^(1-η) := by
  obtain ⟨η,hη,he⟩ := uniform_margin hk hs
  obtain ⟨C,hC,hc⟩ := weighted_maximal hf ha hη
  refine ⟨η,4*C,hη,by linarith,?_⟩
  intro H P X r s hh hp hph hx hS hu hv W hw α β hα hβ
  obtain ⟨hl,hr⟩ := hc H P X hh hp hph (by linarith) W hw α β hα hβ
  have h := saving_price (hs _ hS) hh hp hx hu hv hη (he _ hS) hC
  exact ⟨hl.trans h,hr.trans h⟩

end Interval

end
end
end Cubics
