module

public import CubicDivisors.AllFrames
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single estimate with all the uniform losses displayed -/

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

theorem fee_bound (A : ℝ) (he : 1 ≤ E) : factorsFee A E ≤ factorsFee A 1 * E^3 := by
  unfold factorsFee periodicFee elementaryFee
  have hh : E^2 ≤ E^3 := pow_le_pow_right₀ he (by decide)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (A^3))]

def fixedFee (A : ℝ) := factorsFee A 1 * (1+4*A)^2 * A

theorem fixedFee_nonneg (ha : Constant F A) : 0 ≤ fixedFee A := by
  have := ha.one
  have := fee_nonneg ha.one le_rfl
  unfold fixedFee;positivity

theorem exponential_price (hc : Context F H P h) (ha : Constant F A)
    (he : Control F A H E) (hα : rootWeight F (H^3) α) (hβ : rootWeight F P β) :
    ‖(∑ m ∈ dyad (H^3), ∑ d ∈ dyad P, ∑ z ∈ res F (m*d),
      α m (z%m) * β d (z%d) * ec (m*d) (h*z))‖ ≤ fixedFee A * E^8 * (H^3*P) * errorSize H P := by
  rw [as_triples,partition_sum]
  have hv : ∀ f ∈ (keys F H P h).image Key.f, Fits F H h A f := by
    intro f hf
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
    exact fits hc ha hu
  have hb : 0 ≤ ∑ u ∈ keys F H P h, bill u.f H P :=
    sum_nonneg fun _ hu => bill_pos (fits hc ha hu).valid hc.high hc.medium
  have ht := (key_sum hc ha he).trans
    (mul_le_mul_of_nonneg_left (all_frames hc ha he hv) (sq_nonneg E))
  have h₀ := fee_nonneg ha.one le_rfl
  have h₁ := he.ge
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum
    (fun _ hu => group_bound hc ha he.root he.ge he.exchange hα hβ hu)) ?_)
  rw [← mul_sum]
  exact (mul_le_mul (fee_bound A he.ge) ht hb (by positivity)).trans_eq (by
    unfold fixedFee main;ring)

end Expansion

end
end
end Cubics
