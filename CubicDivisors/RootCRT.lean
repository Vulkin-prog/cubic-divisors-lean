module

public import PolynomialVisits.PrimePowerRoots
public import CubicDivisors.OuterRadical
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact full roots at a product, including distinct lifts at an overlapping factor -/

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

/-- Canonical representatives, including `0` for modulus `1`. -/
def res (F : ℤ[X]) (m : ℕ) := congruenceRoots F 0 m

theorem mem_res : x ∈ res F m ↔ x < m ∧ (m:ℤ) ∣ F.eval x := by
  simp [res,mem_congruenceRoots]

theorem res_count (F : ℤ[X]) (m : ℕ) [NeZero m] :
    (res F m).card = rho F m := congruenceRoots_card ..

theorem eval_equiv (F : ℤ[X]) {u v : ℤ} (he : u ≡ v [ZMOD (m:ℤ)]) :
    (m:ℤ) ∣ F.eval u ↔ (m:ℤ) ∣ F.eval v := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hev : ((F.eval u : ℤ) : ZMod m) = ((F.eval v : ℤ) : ZMod m) := by
    change Int.castRingHom (ZMod m) (F.eval u) = Int.castRingHom (ZMod m) (F.eval v)
    simpa only [Polynomial.eval₂_at_apply] using
      congrArg (fun w => F.eval₂ (Int.castRingHom (ZMod m)) w)
        (show Int.castRingHom (ZMod m) u = Int.castRingHom (ZMod m) v from
          (ZMod.intCast_eq_intCast_iff ..).mpr he)
  rw [hev]

theorem reduce (hz : z ∈ res F n) (hm : m ∣ n) : z%m ∈ res F m := by
  obtain ⟨hl,hd⟩ := mem_res.mp hz
  have hp := Nat.pos_of_dvd_of_pos hm (Nat.zero_le _ |>.trans_lt hl)
  exact mem_res.mpr ⟨Nat.mod_lt _ hp,(eval_equiv F
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq z m))).mpr
      (dvd_trans (by exact_mod_cast hm) hd)⟩

theorem combine (hc : m.Coprime p) (hx : x ∈ res F m) (hy : y ∈ res F p) :
    ∃ z ∈ res F (m*p), z%m = x ∧ z%p = y := by
  obtain ⟨hl,hd⟩ := mem_res.mp hx
  obtain ⟨hk,he⟩ := mem_res.mp hy
  obtain ⟨hu,hv⟩ := (Nat.chineseRemainder hc x y).prop
  refine ⟨(Nat.chineseRemainder hc x y).val,mem_res.mpr ⟨Nat.chineseRemainder_lt_mul hc _ _
    (by omega) (by omega),?_⟩,Eq.trans hu (Nat.mod_eq_of_lt hl),Eq.trans hv (Nat.mod_eq_of_lt hk)⟩
  rw [Nat.cast_mul]
  exact (Nat.isCoprime_iff_coprime.mpr hc).mul_dvd
    ((eval_equiv F (Int.natCast_modEq_iff.mpr hu)).mpr hd)
    ((eval_equiv F (Int.natCast_modEq_iff.mpr hv)).mpr he)

theorem reduce_inj (hc : m.Coprime p) (hx : x ∈ res F (m*p)) (hy : y ∈ res F (m*p))
    (h : x%m = y%m) (h' : x%p = y%p) : x = y :=
  ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h,h'⟩).eq_of_lt_of_lt
    (mem_res.mp hx).1 (mem_res.mp hy).1

theorem card_mul (F : ℤ[X]) (hc : m.Coprime p) :
    (res F (m*p)).card = (res F m).card * (res F p).card := by
  rw [← card_product]
  apply card_bij (fun z _ => (z%m,z%p))
  · exact fun _ h => mem_product.mpr ⟨reduce h (dvd_mul_right ..),reduce h (dvd_mul_left ..)⟩
  · intro _ hx _ hy he
    exact reduce_inj hc hx hy (congrArg Prod.fst he) (congrArg Prod.snd he)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨z,hz,h₁,h₂⟩ := combine hc hx hy
    exact ⟨z,hz,Prod.ext h₁ h₂⟩

end Summation

end
end
end Cubics
