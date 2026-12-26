module

public import CubicDivisors.PhaseProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From an arbitrary chosen representative to the four factors -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

namespace Rep
variable {B C D a h x z₁ z θ : ℤ} {H : ℝ} {M b p : ℕ}
variable (r : Rep B C D M (a*x) H)

theorem valid (hp : Anisotropic B C D) (hm : 0 < M) (ha : a ≠ 0) (hh : h ≠ 0)
    (hb : 0 < b) : (r.frame a h b).Valid :=
  ⟨ha,hh,hb,r.core_ne hp,r.primitive,r.pos,r.e_pos,r.nz,
    (dvd_pow_self _ (by decide : 2 ≠ (0:ℕ))).trans (r.e_sq (by positivity))⟩

theorem row (hm : 0 < M) (hf : (r.frame a h b).Valid) (hz₁ : x ≡ z₁ [ZMOD (M:ℤ)]) :
    (r.frame a h b).Row M r.t z₁ (r.k (a*z₁)) := by
  let f := r.frame a h b
  have hn : (M:ℤ) ≠ 0 := by positivity
  have hq : (f.q:ℤ) ∣ r.core := f.q_dvd hf.hc
  have hk := r.exact_k (hz₁.mul_left a)
  refine ⟨hm,r.norm,hk,r.denom_unit hn hq hf.g_unit,?_,?_⟩
  · have he := Int.modEq_iff_dvd.mpr (r.pole hn hq (hz₁.mul_left a))
    change (r.t-f.shift)*(f.signFreq*r.k (a*z₁)) ≡
      f.signFreq*(r.e*r.v*r.g) [ZMOD (f.q:ℤ)]
    rw [mul_left_comm]
    exact he.symm.mul_left _
  · intro z hz
    have hz' : z₁ ≡ z [ZMOD (M:ℤ)] :=
      hz.of_dvd (by simp)
    exact ⟨r.k (a*z),r.exact_k ((hz₁.trans hz').mul_left a)⟩

theorem four_factors [NeZero (r.frame a h b).V] [NeZero (r.frame a h b).star]
    (hm : 0 < M) (hf : (r.frame a h b).Valid)
    (hz₁ : x ≡ z₁ [ZMOD (M:ℤ)]) (hp : 0 < p)
    (hs : Split (b*p) ((r.frame a h b).base*M) b p)
    (hz : z₁ ≡ z [ZMOD ((M*b:ℕ):ℤ)]) (hθ : z ≡ θ [ZMOD (p:ℤ)])
    {P : ℝ} (hP : 0 < P) :
    let f := r.frame a h b
    ec (M*(b*p)) (h*z) =
      Separation.wave (f.slow M r.t P * (P/((b:ℝ)*p))) *
        (f.small r.t (r.k (a*z₁)) p * f.localWeight p θ r.t * f.long r.t p) := by
  have hc := Nat.coprime_mul_iff_right.mp hs.rest
  exact Frame.product hf (r.row hm hf hz₁) hp (hc.1.mul_right hs.sep) hc.2 hz hθ hP

end Rep

end Lattice

end
end
end Cubics
