module

public import CubicDivisors.ExponentialPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 1.3 for all nonzero frequencies in the stated range -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Expansion

open Cubics.Lattice Cubics.Summation Cubics.Blocks
open scoped Polynomial

variable {F : ℤ[X]} {H P E Y K G ε : ℝ} {a h t : ℤ}
variable {m d n p b z x : ℕ} {α β : ℕ → ℕ → ℂ}

variable {i i' : Triple} {u : Key} {f : Frame} {r : Line} {s : Column} {o : Route}

variable {A : ℝ}

theorem loss_power (hA : 1 ≤ A) (hh : 2 ≤ H) (C ε : ℝ) :
    (C * scaleTop A H ^ (ε/56))^8 = (C*(A^4)^(ε/56))^8 * H^ε := by
  rw [scaleTop,mul_rpow (by positivity) (by positivity),← mul_assoc,mul_pow,
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ H),← Real.rpow_mul_natCast (by positivity : 0 ≤ H),
    show (↑(7:ℕ):ℝ)*(ε/56)*↑(8:ℕ) = ε by push_cast;ring]

/-- The full residue modulo `m*d` is summed, even when the factors are not
coprime. The two weights only need to be bounded on the corresponding roots.
We allow the whole range `1 ≤ P ≤ H`. -/
theorem theorem_1_3 (hf : Cubic F) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (H P : ℝ), 2 ≤ H → 1 ≤ P → P ≤ H →
      ∀ h : ℤ, h ≠ 0 → |(h:ℝ)| ≤ H^3*P → ∀ α β : ℕ → ℕ → ℂ,
      rootWeight F (H^3) α → rootWeight F P β →
    ‖(∑ m ∈ dyad (H^3), ∑ d ∈ dyad P, ∑ z ∈ res F (m*d),
      α m (z%m) * β d (z%d) * ec (m*d) (h*z))‖ ≤ C * H^ε * (H^3*P) * errorSize H P := by
  obtain ⟨A,ha⟩ := constant_exists F
  obtain ⟨C,hC,hc⟩ := control_exists hf ha (show 0 < ε/56 by positivity)
  let L := fixedFee A * (C*(A^4)^(ε/56))^8
  refine ⟨max 1 L,le_max_left ..,?_⟩
  intro H P hh hp hp' h hn hh' α β hα hβ
  have ht : Context F H P h := ⟨hf,hh,hp,hp',hn,hh'⟩
  have he := error_nonneg ht.H_pos.le P
  refine (exponential_price ht ha (hc H hh) hα hβ).trans ?_
  rw [loss_power ha.one hh,← mul_assoc (fixedFee A)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 L) (by positivity : 0 ≤ H^ε)) (by positivity : 0 ≤ H^3*P)) he

end Expansion

end
end
end Cubics
