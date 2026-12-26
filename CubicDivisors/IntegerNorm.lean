module

public import CubicDivisors.Nonvanishing
public import CubicDivisors.ShortVector
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Congruences and exact scaling of a cubic representative -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

variable {B C D u v t x z a m e g k l s : ℤ}
variable {H : ℝ} {M q : ℕ}

theorem point_congr (hx : x ≡ z [ZMOD m]) (u v : ℤ) :
    point u v x ≡ point u v z [ZMOD m] :=
  (hx.mul_left _).add ((hx.pow 2).mul_left _)

theorem cubic_congr (hx : x ≡ z [ZMOD m]) (B C D : ℤ) :
    cubic B C D x ≡ cubic B C D z [ZMOD m] :=
  (((hx.pow 3).add ((hx.pow 2).mul_left _)).add (hx.mul_left _)).add_right _

theorem norm_congr (hx : x ≡ z [ZMOD m]) (B C D u v : ℤ) :
    normA B C D u v x ≡ normA B C D u v z [ZMOD m] := by
  unfold normA
  gcongr

theorem cramer_congr (hx : x ≡ z [ZMOD m]) (B C D u v : ℤ) :
    cramerW B C D u v x ≡ cramerW B C D u v z [ZMOD m] :=
  ((hx.mul_left _).add_left _).sub ((hx.pow 2).mul_left _)

theorem norm_dvd (hl : m ∣ t - point u v x) (hf : m ∣ cubic B C D x) :
    m ∣ normA B C D u v t := by
  apply Int.modEq_zero_iff_dvd.mp
  apply (norm_congr (Int.modEq_iff_dvd.mpr hl) B C D u v).symm.trans
  rw [norm_at_point]
  exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hf _)

theorem cramer_dvd (hl : m ∣ t - point u v x) (hf : m ∣ cubic B C D x) :
    m ∣ idx B C D u v * x - cramerW B C D u v t := by
  apply Int.modEq_iff_dvd.mp
  apply (cramer_congr (Int.modEq_iff_dvd.mpr hl) B C D u v).symm.trans
  symm
  rw [Int.modEq_iff_dvd,cramer_at_point]
  exact dvd_mul_of_dvd_right hf _

theorem scale_idx (B C D l u v : ℤ) :
    idx B C D (l*u) (l*v) = l^3*idx B C D u v := by
  unfold idx
  ring

theorem scale_norm (B C D l u v t : ℤ) :
    normA B C D (l*u) (l*v) (l*t) = l^3*normA B C D u v t := by
  unfold normA
  ring

theorem scale_cramer (B C D l u v t : ℤ) :
    cramerW B C D (l*u) (l*v) (l*t) = l^3*cramerW B C D u v t := by
  unfold cramerW
  ring

theorem dvd_cramer (B C D l u v t : ℤ) :
    l ∣ cramerW B C D (l*u) (l*v) t := by
  refine ⟨D*l^2*v^2*(B*v-2*u) + l*((u-B*v)^2-C*v^2)*t - v*t^2, ?_⟩
  unfold cramerW
  ring

theorem scale_point (l u v x : ℤ) :
    point (l*u) (l*v) x = l * point u v x := by unfold point; ring

end Lattice

end
end
end Cubics
