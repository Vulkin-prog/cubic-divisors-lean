module

public import CubicDivisors.IndexSlopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive pairs occupy only root classes in a vertical fibre -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Summation

variable {n m p b d D q M l : ℕ} {C K H T R U E L Y ε δ : ℝ} {S : Finset ℕ}
open Cubics.Lattice

open scoped Polynomial
open PolynomialVisits

variable {F : ℤ[X]} {x y z i j k : ℕ}

variable {a B C₁ D u v t : ℤ}

theorem idx_mod {u₁ v₁ : ℤ} (B C₁ D : ℤ)
    (hu : u ≡ u₁ [ZMOD (d:ℤ)]) (hv : v ≡ v₁ [ZMOD (d:ℤ)]) :
    idx B C₁ D u v ≡ idx B C₁ D u₁ v₁ [ZMOD (d:ℤ)] := by
  unfold idx
  gcongr

theorem primitive_class (hd : 0 < d) (hp : IsCoprime u v)
    (hi : (d:ℤ) ∣ idx B C₁ D u v) :
    ∃ r ∈ res (indexPoly B C₁ D) d, u ≡ (r:ℤ)*v [ZMOD (d:ℤ)] := by
  have hv := (index_coprime hp B C₁ D).symm.of_isCoprime_of_dvd_right hi
  let w := invAt d v
  let _ : NeZero d := ⟨hd.ne'⟩
  let r := ((w*u:ℤ):ZMod d).val
  have he : w*u ≡ (r:ℤ) [ZMOD (d:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
    exact (ZMod.natCast_zmod_val _).symm
  have hl : w*v ≡ 1 [ZMOD (d:ℤ)] := by rw [mul_comm];exact inv_eq hv
  refine ⟨r,mem_res.mpr ⟨ZMod.val_lt _,?_⟩,?_⟩
  · rw [index_eval]
    apply Int.modEq_zero_iff_dvd.mp
    refine (idx_mod B C₁ D he hl).symm.trans ?_
    rw [scale_idx]
    exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hi _)
  · refine Int.ModEq.trans ?_ (he.mul_right v)
    rw [mul_right_comm w u v]
    simpa using hl.symm.mul_right u

end Summation

end
end
end Cubics
