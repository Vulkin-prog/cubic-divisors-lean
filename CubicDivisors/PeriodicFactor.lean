module

public import CubicDivisors.FrameUnits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The periodic character and its exact coprimality mask -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

namespace Frame
variable {f : Frame} {t z z₁ θ : ℤ} {M p : ℕ}

variable (f) in
def ppArg (p : ℕ) (θ t : ℤ) := (f.signFreq * (f.e*f.g*(f.a*f.Q*θ-f.W t))) *
  invAt p (f.l*f.norm t)

variable (f) in
/-- This definition has no dependence on the variable modulus `M`. -/
def localWeight (p : ℕ) (θ t : ℤ) :=
  if IsCoprime (f.norm t) (p:ℤ) then ec p (f.ppArg p θ t * invAt p f.N) else 0

theorem norm_localWeight (f : Frame) (p : ℕ) (θ t : ℤ) :
    ‖f.localWeight p θ t‖ ≤ 1 := by
  unfold localWeight
  split <;> simp

theorem p_coprime (hp : p.Coprime (f.base*f.b)) :
    IsCoprime f.g (p:ℤ) ∧ IsCoprime f.l (p:ℤ) := by
  simp only [base,B₀,scale,Int.natAbs_mul,Int.natAbs_pow,Nat.coprime_mul_iff_right] at hp
  exact ⟨natAbs_coprime.mpr hp.1.1.1.2.symm,natAbs_coprime.mpr
    ((Nat.coprime_pow_left_iff (by decide : 0 < 3) _ _).mp hp.1.2.1.symm)⟩

theorem mask (hp : p.Coprime (f.base*f.b))
    (ht : f.norm t = f.g*M) : IsCoprime (f.norm t) (p:ℤ) ↔ p.Coprime M := by
  rw [ht]
  exact ⟨fun h' => (Nat.isCoprime_iff_coprime.mp h'.of_mul_left_right).symm,
    fun hc => (p_coprime hp).1.mul_left (Nat.isCoprime_iff_coprime.mpr hc.symm)⟩

theorem coprime_congr {r s : ℤ} (he : r ≡ s [ZMOD (p:ℤ)]) :
    IsCoprime r (p:ℤ) → IsCoprime s (p:ℤ) := by
  obtain ⟨j,hj⟩ := he.dvd
  rw [sub_eq_iff_eq_add.mp hj,add_comm]
  exact fun h => h.add_mul_left_left j

theorem local_congr (hp : 0 < p) (hb : p.Coprime (f.base*f.b))
    {s : ℤ} (ht : t ≡ s [ZMOD (p:ℤ)]) (θ : ℤ) :
    f.localWeight p θ t = f.localWeight p θ s := by
  have hn : f.norm t ≡ f.norm s [ZMOD (p:ℤ)] := norm_congr ht ..
  have hw : f.W t ≡ f.W s [ZMOD (p:ℤ)] := cramer_congr ht ..
  unfold localWeight
  split_ifs with h₁ h₂ h₃
  · apply ec_congr hp
    apply Int.ModEq.mul_right
    have hu := (p_coprime hb).2
    have hi : invAt p (f.l*f.norm t) ≡ invAt p (f.l*f.norm s) [ZMOD (p:ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff,inv_cast (hu.mul_left h₁),inv_cast (hu.mul_left h₂),
        (ZMod.intCast_eq_intCast_iff ..).mpr (hn.mul_left _)]
    unfold ppArg
    exact Int.ModEq.mul (Int.ModEq.mul_left _ (Int.ModEq.mul_left _
      (Int.ModEq.sub (Int.ModEq.refl _) hw))) hi
  · exact (h₂ (coprime_congr hn h₁)).elim
  · exact (h₁ (coprime_congr hn.symm h₃)).elim
  · rfl

theorem periodic (hp : 0 < p) (hb : p.Coprime (f.base*f.b))
    (θ : ℤ) : Function.Periodic (f.localWeight p θ) (p:ℤ) := by
  intro t
  exact local_congr hp hb (Int.modEq_iff_dvd.mpr (by simp)) θ

theorem pp_congr {k : ℤ} (hb : p.Coprime (f.base*f.b)) (hm : p.Coprime M)
    (ht : f.norm t = f.g*M)
    (hk : f.l*M*k = f.e * (f.Q * (f.a*z) - f.W t))
    (hθ : z ≡ θ [ZMOD (p:ℤ)]) :
    f.signFreq*k ≡ f.ppArg p θ t [ZMOD (p:ℤ)] := by
  have hc := (p_coprime hb).2.mul_left ((mask hb ht).mpr hm)
  calc
    _ = (f.signFreq*k)*1 := (mul_one _).symm
    _ ≡ (f.signFreq*k) * ((f.l*f.norm t)*invAt p (f.l*f.norm t)) [ZMOD (p:ℤ)] :=
      (inv_eq hc).symm.mul_left _
    _ = (f.signFreq * (f.e*f.g*(f.a*f.Q*z-f.W t))) * invAt p (f.l*f.norm t) := by
      conv_lhs => arg 2; lhs; rw [ht]
      linear_combination f.signFreq * f.g * invAt p (f.l * f.norm t) * hk
    _ ≡ f.ppArg p θ t [ZMOD (p:ℤ)] := by
      unfold ppArg
      exact (((hθ.mul_left _).sub_right _).mul_left _ |>.mul_left _).mul_right _

end Frame

end Lattice

end
end
end Cubics
