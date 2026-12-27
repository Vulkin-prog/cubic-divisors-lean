module

public import CubicDivisors.SourceCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Producing both orientations of the tests from Theorem 1.3 -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

variable {H P X K δ C D : ℝ}

open Cubics.Expansion Cubics.Summation
open scoped Polynomial ComplexConjugate

variable {F : ℤ[X]} {i : Triple} {m d z : ℕ} {M ε : ℝ} {α β : ℕ → ℕ → ℂ}
variable {u : Triple → ℂ} {A : ℕ × ℕ → ℝ} {l t : ℕ × ℕ → ℕ}

open Blocks

theorem error_floor (hh : 2 ≤ H) (hp : 1 ≤ P) : 1 ≤ H * errorSize H P ^ 2 := by
  have he : √(P/H) ≤ errorSize H P := le_add_of_nonneg_right (by positivity)
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) he 2)
    (show 0 ≤ H by positivity)
  rw [sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity : H ≠ 0)] at ht
  exact hp.trans ht

theorem tests_exist (hf : Cubic F) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H P : ℝ, 2 ≤ H → 1 ≤ P → P ≤ H →
      RootTests F (H^3) P H (errorSize H P) (C*H^ε*(H^3*P)) := by
  obtain ⟨C,hC,hc⟩ := sources_bound hf hε
  obtain ⟨D,hD,hd⟩ := theorem_1_3 hf hε
  refine ⟨max C D,hC.trans (le_max_left ..),?_⟩
  intro H P hh hp hu
  have hh' : 1 ≤ H := by linarith
  have hh'' : H ≤ H^3 := by simpa using pow_le_pow_right₀ hh' (by decide : 1 ≤ (3:ℕ))
  have he := error_nonneg (by positivity : 0 ≤ H) P
  refine ⟨hh,hh'.trans hh'',hp,le_rfl,hu.trans hh'',he,error_floor hh hp,
    (hc H P hh hp hu).trans ?_,?_⟩
  · gcongr;exact le_max_left ..
  intro h hn hl f g h₁ h₂
  let α (m x : ℕ) := f (m,x)
  let β (d y : ℕ) := g (d,y)
  have hm : |(h:ℝ)| ≤ H^3*P :=
    hl.trans (hh''.trans (le_mul_of_one_le_right (by positivity) hp))
  have ht := hd _ _ hh hp hu h hn hm α β (fun _ _ _ _ => h₁ _) (fun _ _ _ _ => h₂ _)
  rw [as_triples] at ht
  refine le_trans (le_of_eq (congrArg norm ?_)) (ht.trans ?_)
  · exact sum_congr rfl fun i _ => by rw [contribution,mul_comm _ (ec _ _)];rfl
  · gcongr;exact le_max_right ..

end Interval

end
end
end Cubics
