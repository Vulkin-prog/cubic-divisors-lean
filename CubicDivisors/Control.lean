module

public import CubicDivisors.GroupBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds shared by all finite decompositions -/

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

/-- All losses are uniform in the frequency and the two free moduli. -/
structure Control (F : ℤ[X]) (A H E : ℝ) : Prop where
  ge : 1 ≤ E
  root : RootsUpTo F (scaleTop A H) E
  norm : ∀ (h0 : ℤ) (f : Frame), Fits F H h0 A f → ((res (normPolynomial f) (jump f)).card:ℝ) ≤ E
  exchange : Estimate H E
  harmonic : ∀ S : Finset ℕ, (∀ l ∈ S, 0 < l ∧ (l:ℝ) ≤ 2*H) →
    ∑ l ∈ S, (l:ℝ)⁻¹ ≤ E
  outer : ∀ (d : ℕ) (S : Finset ℕ), 0 < d → (d:ℝ) ≤ scaleTop A H →
    (∀ b ∈ S, 0 < b ∧ (b:ℝ) ≤ 2*H) →
    (∑ b ∈ S, (rad d b:ℝ)⁻¹) ≤ E
  pair : ∀ (U : ℝ) (m : ℕ) (S : Finset (ℤ × ℤ)), 1 ≤ 2*U → U ≤ H →
    0 < m → (m:ℝ) ≤ scaleTop A H →
    (∀ i ∈ S, PairRange (quad F) (lin F) (const F) U A (scaleTop A H) i) →
    (∑ i ∈ S, pricePair (quad F) (lin F) (const F) m U i) ≤ E*A*U^2

theorem log_cost (hε : 0 < ε) (hh : 1 ≤ H) (hy : H ≤ Y) :
    1+log H ≤ (1+1/ε)*Y^ε := by
  have hY := hh.trans hy
  have he := log_le_sub_one_of_pos (by positivity : 0 < Y^ε)
  rw [Real.log_rpow (by linarith)] at he
  have hm := Real.log_le_log (by linarith) hy
  have hr := Real.one_le_rpow (hh.trans hy) hε.le
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  exact add_le_add hr ((le_div_iff₀ hε).mpr (by nlinarith))

theorem estimate_mono (hh : 1 ≤ H) (hk : K ≤ E) (he : Estimate H K) : Estimate H E := by
  intro H₁ P X Y V q _ B l a w b h₁ ht hp hP hq hQ hI hV ha hl hs hw hb hn
  exact (he _ _ _ _ _ _ _ _ _ _ _ h₁ ht hp hP hq hQ hI hV ha hl hs hw hb hn).trans
    (mul_le_mul_of_nonneg_right hk (rate_nonneg (by linarith) (by linarith) (by linarith) _ _))

theorem outer_bound (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (L Y : ℝ) (d : ℕ) (S : Finset ℕ),
      1 ≤ L → L ≤ Y → 0 < d → (d:ℝ) ≤ Y →
      (∀ b ∈ S, 0 < b ∧ (b:ℝ) ≤ L) →
      (∑ b ∈ S, (rad d b:ℝ)⁻¹) ≤ K * Y^ε := by
  have hδ : 0 < ε/4 := by linarith
  obtain ⟨K,hK,h⟩ := sum_inv_rad hδ
  refine ⟨K*(1+1/(ε/4)),one_le_mul_of_one_le_of_one_le hK
    (le_add_of_nonneg_right (by positivity)),?_⟩
  intro L Y d S hL hy hd hd' hs
  have h₀ := hL.trans hy
  have he : L^2*(d:ℝ) ≤ Y^3 := by rw [pow_succ Y 2];gcongr
  have hp := Real.rpow_le_rpow (by positivity) he hδ.le
  have hh : 0 ≤ 1+log L := add_nonneg zero_le_one (Real.log_nonneg hL)
  refine (h _ _ _ hd hL hs).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ K)) (log_cost hδ hL hy) hh (by positivity)).trans_eq ?_)
  rw [← rpow_natCast_mul (by positivity),mul_mul_mul_comm K,← rpow_add (by positivity),
    show (↑(3:ℕ):ℝ)*(ε/4) + ε/4 = ε by push_cast;ring]

theorem control_exists (hf : Cubic F) (ha : Constant F A) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H : ℝ, 2 ≤ H → Control F A H (C * scaleTop A H ^ ε) := by
  obtain ⟨C₁,h₁,hf'⟩ := hf.local_bound.bound hε
  obtain ⟨C₂,h₂,hn⟩ := cubic_rad_count hε
  obtain ⟨C₃,h₃,hx⟩ := estimate hε
  obtain ⟨C₄,h₄,ho⟩ := outer_bound hε
  obtain ⟨C₅,h₅,hp⟩ := weighted_area hf.anisotropic hε
  let C := C₁+C₂+C₃+C₄+C₅+(1+1/ε)
  have he : 0 ≤ 1/ε := by positivity
  have hc : 1 ≤ C := by unfold C;linarith
  refine ⟨C,hc,fun H hh => ?_⟩
  have ht := scaleTop_large ha.large (show 1 ≤ H by linarith)
  have hy : 2 ≤ scaleTop A H := by linarith
  have ht' : 1 ≤ 2*H := by linarith
  have hpow : 1 ≤ scaleTop A H ^ ε := Real.one_le_rpow (by linarith) hε.le
  refine ⟨one_le_mul_of_one_le_of_one_le hc hpow,?_,?_,?_,?_,?_,?_⟩
  · intro n hn' hn''
    exact (hf' n hn').trans (mul_le_mul (by unfold C;linarith)
      (Real.rpow_le_rpow (by positivity) hn'' hε.le) (by positivity) (by positivity))
  · intro h f hfit
    have hu : (jump f:ℝ) ≤ scaleTop A H :=
      (Nat.cast_le.mpr (jump_le hfit.valid)).trans (hfit.b.trans ht)
    exact (hn (normPolynomial f) f.base f.b (monic3_monic ..) (monic3_deg ..)).trans
      (mul_le_mul (by unfold C;linarith)
        (Real.rpow_le_rpow (by positivity) hu hε.le) (by positivity) (by positivity))
  · exact estimate_mono (by linarith) (mul_le_mul (by unfold C;linarith)
      (Real.rpow_le_rpow (by linarith) (by linarith) hε.le) (by positivity) (by positivity)) (hx H)
  · intro S hs
    exact (Exchange.harmonic_subset ht' hs).trans ((log_cost hε ht' ht).trans
      (mul_le_mul_of_nonneg_right (by unfold C;linarith) (by positivity)))
  · intro d S hd hd' hs
    exact (ho _ _ d S ht' ht hd hd' hs).trans
      (mul_le_mul_of_nonneg_right (by unfold C;linarith) (by positivity))
  · intro U m S hu hu' hm hm' hs
    refine (hp _ _ _ m S hy hu (by linarith) ha.one hm hm' hs).trans ?_
    have hA := ha.one
    have hC : C₅ ≤ C := by unfold C;linarith
    gcongr

end Expansion

end
end
end Cubics
