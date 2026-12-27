module

public import CubicDivisors.ChordBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A centred grid and the sum of its nonconstant characters -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

def mesh (r : ℕ) := 2*r+1
def modes (r : ℕ) := (Icc (-(r:ℤ)) r).erase 0

theorem mesh_pos (r : ℕ) : 0 < mesh r := Nat.succ_pos _

theorem mode_iff : h ∈ modes r ↔ h ≠ 0 ∧ -(r:ℤ) ≤ h ∧ h ≤ r := by
  simp only [modes,mem_erase,mem_Icc]

theorem mode_le (hh : h ∈ modes r) : |(h:ℝ)| ≤ r := by
  have ht := abs_le.mpr (mode_iff.mp hh).2
  exact_mod_cast ht

theorem mode_pos (hh : h ∈ modes r) : 0 < |(h:ℝ)| :=
  abs_pos.mpr (by exact_mod_cast (mode_iff.mp hh).1)

theorem mode_chord (hh : h ∈ modes r) : |(h:ℝ)| / mesh r ≤ ‖ec (mesh r) h - 1‖ := by
  have hn := mesh_pos r
  have ht : |(h:ℝ)| / mesh r ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : 0 < (mesh r:ℝ))]
    unfold mesh;push_cast;linarith [mode_le hh]
  rw [← abs_of_pos (by positivity : 0 < (mesh r:ℝ)),← abs_div] at ht
  rw [ec]
  simpa only [abs_div,abs_of_pos (by positivity : 0 < (mesh r:ℝ))] using chord ht

theorem centres (r : ℕ) :
    Icc (-(r:ℤ)) r = (range (mesh r)).image (fun i : ℕ => (i:ℤ) + (-(r:ℤ))) := by
  ext h
  simp only [mem_Icc,mem_image,mem_range,mesh]
  constructor
  · intro ht;exact ⟨(h+r).toNat,by omega,by omega⟩
  · rintro ⟨j,hj,h⟩;omega

theorem orthogonal (r : ℕ) (a : ℤ) :
    (∑ h ∈ modes r, ec (mesh r) (h*a)) =
      (if (mesh r:ℤ) ∣ a then (mesh r:ℂ) else 0) - 1 := by
  have hn := mesh_pos r
  have h₀ : (0:ℤ) ∈ Icc (-(r:ℤ)) r := mem_Icc.mpr (by omega)
  rw [modes,sum_erase_eq_sub h₀,zero_mul,(ec_one hn 0).mpr (dvd_zero _)]
  congr 1
  split_ifs with ha
  · rw [sum_congr rfl (g:=fun _ => (1:ℂ)) (fun h _ => (ec_one hn _).mpr
      (dvd_mul_of_dvd_right ha h)),sum_const,nsmul_eq_mul,mul_one,Int.card_Icc]
    exact_mod_cast (show ((r:ℤ)+1 - -r).toNat = mesh r by unfold mesh;omega)
  rw [centres,sum_image (by intro i _ j _ he;dsimp at he;omega)]
  simp_rw [mul_comm _ a]
  have hg := ec_geom (mesh r) (mesh r) a (-(r:ℤ))
  rw [show a*((mesh r:ℤ) + -r) = (mesh r:ℤ)*a + a*(-r) by ring,ec_add,
    (ec_one hn _).mpr (dvd_mul_right ..),one_mul,sub_self] at hg
  exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr (mt (ec_one hn a).mp ha))

end Interval

end
end
end Cubics
