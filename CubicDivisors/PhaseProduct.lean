module

public import CubicDivisors.RealQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The separated phase on a row and a column -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

namespace Frame
variable {f : Frame} {t z z₁ θ : ℤ} {M p : ℕ}

/-- All statements here are independent of the column `(p,θ)`. -/
structure Row (f : Frame) (M : ℕ) (t z₁ k₁ : ℤ) : Prop where
  hm : 0 < M
  norm : f.norm t = f.g*M
  div : f.Division M t z₁ k₁
  unit : IsCoprime (t-f.shift) (f.q:ℤ)
  pole : (t-f.shift)*(f.signFreq*k₁) ≡ f.num [ZMOD (f.q:ℤ)]
  lift : ∀ z, z₁ ≡ z [ZMOD ((M*f.b:ℕ):ℤ)] → ∃ k, f.Division M t z k

variable {k₁ : ℤ}

theorem Row.unit_star (r : f.Row M t z₁ k₁) (hf : f.Valid) :
    IsUnit ((t-f.shift:ℤ) : ZMod f.star) :=
  unit_cast (lift_unit (f.V_split hf.hV).onPart r.unit)

variable (f) in
def small [NeZero f.V] (t k₁ : ℤ) (c : ZMod f.V) :=
  ZMod.stdAddChar ((f.offset t (f.signFreq*k₁) : ZMod f.V)*c⁻¹)

theorem norm_small (f : Frame) [NeZero f.V] (t k₁ : ℤ) (c : ZMod f.V) :
    ‖f.small t k₁ c‖ = 1 := by rw [small,ZMod.stdAddChar_apply,Circle.norm_coe]

variable (f) in
def long [NeZero f.star] (t : ℤ) (p : ℕ) :=
  ZMod.stdAddChar ((f.coeff : ZMod f.star)*((p:ZMod f.star)*((t-f.shift:ℤ):ZMod f.star))⁻¹)

theorem product [NeZero f.V] [NeZero f.star] (hf : f.Valid)
    (r : f.Row M t z₁ k₁) (hp : 0 < p) (hb : p.Coprime (f.base*f.b))
    (hm : p.Coprime M) (hz : z₁ ≡ z [ZMOD ((M*f.b:ℕ):ℤ)])
    (hθ : z ≡ θ [ZMOD (p:ℤ)]) {P : ℝ} (hP : 0 < P) :
    ec (M*(f.b*p)) (f.h*z) =
      Separation.wave (f.slow M t P * (P/((f.b:ℝ)*p))) *
        (f.small t k₁ p * f.localWeight p θ t * f.long t p) := by
  obtain ⟨k,hk⟩ := r.lift z hz
  have : NeZero (f.q*f.V₁) := ⟨hf.hstar.ne'⟩
  have hh := three_phases (f.V_split hf.hV) (hf.p_unit hb) hp r.unit r.pole
    (change_lift hf r.hm hz hk r.div) (pp_congr hb hm r.norm hk hθ)
  rw [real_split hf r.hm hp hk hP,localWeight,ite_eq_left ((mask hb r.norm).mpr hm)]
  congr 1
  rw [mul_right_comm (f.small ..)]
  exact hh

end Frame

end Lattice

end
end
end Cubics
