module

public import CubicDivisors.FrameScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single bound for every group, without exceptional cuts -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks

open Cubics.Lattice Cubics.Summation
variable {f : Frame} {t₀ : ℕ} {S : Finset Line} {T : Finset Column}
variable {r : Line} {s : Column} {α : Line → ℂ} {β : Column → ℂ}
variable {n p m q V : ℕ} {x j : ℤ} {H H₁ P E R K L G ε : ℝ}

def main (H P : ℝ) := P*H*errorSize H P

def bill (f : Frame) (H P : ℝ) := main H P * loss f H / jump f

def periodicFee (G E K : ℝ) := 2*Separation.gaussianRate*G^3*K*E^2

def elementaryFee (G E : ℝ) := 24*G^2*E^2

theorem bill_pos (hf : f.Valid) (hh : 1 ≤ H) (hp : 1 ≤ P) :
    0 ≤ bill f H P := by
  have he := error_nonneg (by linarith : 0 ≤ H) P
  have hl := loss_nonneg hf H
  unfold bill main
  positivity

theorem periodic_cost (hs : Sizes f H G) (hf : f.Valid) (hh : 1 ≤ H)
    (hp : 1 ≤ P) (hk : 0 ≤ K) (E : ℝ) :
    Separation.gaussianRate * √(amplitude f H G) *
        (E^2*(K*rate H (H/jump f) (P/f.b) f.V f.star)) ≤ periodicFee G E K*bill f H P := by
  have hg := hs.hg
  have hn := Separation.gaussianRate_nonneg
  have hj : (1:ℝ) ≤ jump f := by exact_mod_cast jump_pos f
  have h₀ : 0 < H := by linarith
  have h₁ : 0 < P := by linarith
  have hc := compare_rate h₀ h₁ hg (l_real hf) (q0_real hf) hj
    (Nat.cast_le.mpr (jump_le hf)) hs.vol hs.star
  have hm : 0 ≤ main H P := mul_nonneg (by positivity) (error_nonneg h₀.le _)
  have he := amplitude_loss (H := H) hf hg
  calc
    _ ≤ Separation.gaussianRate * √(amplitude f H G) *
        (E^2*(K*(2*G^2*main H P*f.l*√(f.Q₀:ℝ)/jump f))) := by
      unfold main;gcongr
    _ = (2*Separation.gaussianRate*G^2*K*E^2*main H P/jump f)*
          (√(amplitude f H G)*(f.l:ℝ)*√(f.Q₀:ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ 2*Separation.gaussianRate*G^2*K*E^2*main H P/jump f)).trans_eq
        (by unfold periodicFee bill;ring)

theorem elementary_cost (hs : Sizes f H G) (hf : f.Valid) (hh : 1 ≤ H)
    (hp : 1 ≤ P) (hP : P ≤ H) (hb : (f.b:ℝ) ≤ 2*P)
    (hn : ¬ Normal f H P) (E : ℝ) (he : 0 ≤ E) :
    (1+4*(H/jump f))*E * (2*(P/f.b)*E) ≤ elementaryFee G E*bill f H P := by
  have hj : (0:ℝ) < jump f := by exact_mod_cast jump_pos f
  have hb' : (0:ℝ) < f.b := by exact_mod_cast hf.hb
  have hd : (jump f:ℝ) ≤ 2*H :=
    (Nat.cast_le.mpr (jump_le hf)).trans (by linarith)
  have ht : 1 ≤ 2*(H/jump f) := by
    rw [← mul_div_assoc,one_le_div hj]
    exact hd
  calc
    _ ≤ (6*(H/jump f))*E * (2*(P/f.b)*E) := by gcongr;linarith
    _ ≤ (6*(H/jump f))*E * (2*(P/f.b)*E) *
          (2*G^2*f.b*loss f H*errorSize H P) :=
        le_mul_of_one_le_right (by positivity) (hs.outside hf hh hp hP hn)
    _ = _ := by unfold elementaryFee bill main;field_simp;ring

variable [NeZero f.V] [NeZero f.star]

theorem Grid.uniform (h : Grid f t₀ H P E S T) (he : Estimate H K)
    (hs : Sizes f H G) (hh : 1 ≤ H) (hp : 1 ≤ P) (hP : P ≤ H)
    (hk : 0 ≤ K) (hE : 0 < E) (hab : (f.b:ℝ) ≤ 2*P)
    (ha : Bounded S α) (hb : Bounded T β)
    (hr : ∀ r ∈ S, |f.slow r.m r.t P| ≤ amplitude f H G) :
    ‖∑ i ∈ S ×ˢ T, full f P α β i‖ ≤
      (periodicFee G E K + elementaryFee G E)*bill f H P := by
  have hg := hs.hg
  have hc := Separation.gaussianRate_nonneg
  have hq := bill_pos h.valid hh hp
  rw [add_mul]
  by_cases hn : Normal f H P
  · exact (h.real_bound he hk hE (by linarith) hP hn ha hb (hs.amp h.valid) hr).trans
      ((periodic_cost hs h.valid hh hp hk E).trans
        (le_add_of_nonneg_right (by unfold elementaryFee;positivity)))
  exact (h.trivial (by linarith) (by linarith) ha hb).trans
    ((elementary_cost hs h.valid hh hp hP hab hn E hE.le).trans
      (le_add_of_nonneg_left (by unfold periodicFee;positivity)))

end Blocks

end
end
end Cubics
