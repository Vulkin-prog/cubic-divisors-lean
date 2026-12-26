module

public import CubicDivisors.ShortEquation
public import CubicDivisors.SeparatedFibres
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the discriminant and counting attainable integer constants -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

namespace Short

variable (s : Short q N B j l c A C)

include hq s

theorem scale_ge : 2 ≤ scale q N := by
  linarith [s.big,common_one hq j]

theorem shortC' : |(C:ℝ)| * scale q N ≤ 2*q*common q j :=
  s.shortC.trans (le_mul_of_one_le_right (by positivity) (common_one hq _))

theorem magnitude (hx : x ∈ kept q N B j) :
    |(A:ℝ)*x+C| * scale q N ≤ 4*q*common q j := by
  have hw : 0 ≤ scale q N := by linarith [s.scale_ge hq]
  have hx' : (x:ℝ) ≤ N := by exact_mod_cast (kept_mem.mp hx).1.2
  calc
    _ ≤ (|(A:ℝ)*x| + |(C:ℝ)|) * scale q N :=
      mul_le_mul_of_nonneg_right (abs_add_le ..) hw
    _ = |(A:ℝ)| * (x*scale q N) + |(C:ℝ)| * scale q N := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) x),add_mul,mul_assoc]
    _ ≤ |(A:ℝ)| * (N*scale q N) + |(C:ℝ)| * scale q N :=
      add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx' hw)
        (abs_nonneg _)) _
    _ ≤ _ := by linarith [s.shortA,s.shortC' hq]

theorem factor_size (hx : x ∈ kept q N B j) :
    (A*x+C).natAbs ≤ 2*q := by
  have hg := common_pos hq j
  have he := (mul_le_mul_of_nonneg_left s.big (abs_nonneg ((A:ℝ)*x+C))).trans
    (s.magnitude hq hx)
  have he' : ((A*x+C).natAbs:ℝ) ≤ 2*q := by
    rw [cast_magnitude,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2 * common q j by positivity)
    linarith
  exact_mod_cast he'

theorem target_size (h : p ∈ sliceAt q N B j l) :
    (C^2 - A*constantAt A C p).natAbs ≤ 4*q^2 := by
  obtain ⟨hx,hy⟩ := (slice_mem.mp h).1
  rw [←factor_constant,Int.natAbs_mul]
  exact (Nat.mul_le_mul (s.factor_size hq hx) (s.factor_size hq hy)).trans_eq (by ring)

theorem constant_size (h : p ∈ sliceAt q N B j l) :
    |(constantAt A C p:ℝ)| * scale q N ≤ 6*q*common q j*N := by
  obtain ⟨hx,hy⟩ := (slice_mem.mp h).1
  have hw : 0 ≤ scale q N := by linarith [s.scale_ge hq]
  have ex : (p.1:ℝ) ≤ N := by exact_mod_cast (kept_mem.mp hx).1.2
  have ey : (p.2:ℝ) ≤ N := by exact_mod_cast (kept_mem.mp hy).1.2
  have ht := mul_le_mul (s.magnitude hq hx) ey (Nat.cast_nonneg _) (by positivity)
  have hu := mul_le_mul (s.shortC' hq) ex (Nat.cast_nonneg _) (by positivity)
  have ee : constantAt A C p = -((A*p.1+C)*p.2 + C*p.1) := by
    unfold constantAt
    ring
  rw [ee,Int.cast_neg,abs_neg]
  push_cast
  refine (mul_le_mul_of_nonneg_right (abs_add_le ..) hw).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p.1),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p.2)]
  linarith

end Short

namespace Short

variable (s : Short q N B j l c A C)

include hq s

theorem choices :
    (((sliceAt q N B j l).image (constantAt A C)).card:ℝ) ≤
      1 + 12 * common q j * N / scale q N := by
  let R := 6*(q:ℝ)*common q j*N / scale q N
  have hw : 0 < scale q N := by linarith [s.scale_ge hq]
  have hp : (0:ℝ) < q := by positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hb (d) (hd : d ∈ (sliceAt q N B j l).image (constantAt A C)) :
      -(R:ℝ) ≤ (d:ℝ) ∧ (d:ℝ) ≤ -R + 2*R := by
    obtain ⟨p,h,rfl⟩ := mem_image.mp hd
    have hc : |(constantAt A C p:ℝ)| ≤ R := (le_div_iff₀ hw).mpr (s.constant_size hq h)
    rw [show -R + 2*R = R by ring]
    exact abs_le.mp hc
  refine le_trans (separated_count _ (fun d : ℤ ↦ (d:ℝ)) (by positivity)
    hp hb ?_) ?_
  swap
  · unfold R
    apply le_of_eq
    field_simp
    ring
  intro d hd e he hn
  obtain ⟨p,h,rfl⟩ := mem_image.mp hd
  obtain ⟨p',h',rfl⟩ := mem_image.mp he
  exact apart ((s.constant_mod h).trans (s.constant_mod h').symm) hn

end Short

end
end
end Cubics
