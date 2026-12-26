module

public import CubicDivisors.UniformPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform homogeneous bounds in a cube of arbitrary real side -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

variable {B C D u v t x z a m e g k l s : ℤ}
variable {H : ℝ} {M q : ℕ}

private theorem plus {r s a b : ℝ} (h : |r| ≤ a) (k : |s| ≤ b) :
    |r+s| ≤ a+b := (abs_add_le ..).trans (add_le_add h k)

private theorem minus {r s a b : ℝ} (h : |r| ≤ a) (k : |s| ≤ b) :
    |r-s| ≤ a+b := (abs_sub ..).trans (add_le_add h k)

private theorem times {r s a b : ℝ} (h : |r| ≤ a) (k : |s| ≤ b) :
    |r*s| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

private theorem power {r a : ℝ} {d : ℕ} (h : |r| ≤ a) :
    |r^d| ≤ a^d := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

def idxPrice (B C D : ℤ) : ℝ :=
  8*(1 + 2*|(B:ℝ)| + (|(B:ℝ)|^2 + |(C:ℝ)|) + (|(D:ℝ)| + |(B:ℝ)| * |(C:ℝ)|))

theorem idx_size (B C D : ℤ) (hu : |(u:ℝ)| ≤ 2*H) (hv : |(v:ℝ)| ≤ 2*H) :
    |((idx B C D u v:ℤ):ℝ)| ≤ idxPrice B C D * H^3 := by
  unfold idx
  push_cast
  calc
    _ ≤ (2*H)^3 + 2*|(B:ℝ)| * (2*H)^2*(2*H) + (|(B:ℝ)|^2+|(C:ℝ)|)*(2*H)*(2*H)^2 +
        (|(D:ℝ)| + |(B:ℝ)| * |(C:ℝ)|)*(2*H)^3 := by
      repeat' first | assumption | exact le_rfl | apply minus | apply plus | apply times | apply power |
        norm_num
    _ = _ := by unfold idxPrice; ring

def normPrice (B C D : ℤ) : ℝ :=
  8*(1 + (|(B:ℝ)| + |(B:ℝ)|^2 + 2*|(C:ℝ)|) +
    (|(C:ℝ)| + |(B:ℝ)| * |(C:ℝ)| + 3*|(D:ℝ)| + |(C:ℝ)|^2 + 2*|(B:ℝ)| * |(D:ℝ)|) +
    |(D:ℝ)| + |(B:ℝ)| * |(D:ℝ)| + |(C:ℝ)| * |(D:ℝ)| + |(D:ℝ)|^2)

theorem norm_size (B C D : ℤ) (hu : |(u:ℝ)| ≤ 2*H) (hv : |(v:ℝ)| ≤ 2*H)
    (ht : |(t:ℝ)| ≤ 2*H) : |((normA B C D u v t:ℤ):ℝ)| ≤ normPrice B C D * H^3 := by
  unfold normA
  push_cast
  calc
    _ ≤ (2*H)^3 + (|(B:ℝ)| * (2*H) + |(B:ℝ)|^2*(2*H) + 2*|(C:ℝ)| * (2*H))*(2*H)^2 +
        (|(C:ℝ)| * (2*H)^2 + |(B:ℝ)| * |(C:ℝ)| * (2*H)*(2*H) +
          3*|(D:ℝ)| * (2*H)*(2*H) + |(C:ℝ)|^2*(2*H)^2 +
          2*|(B:ℝ)| * |(D:ℝ)| * (2*H)^2)*(2*H) +
        |(D:ℝ)| * (2*H)^3 + |(B:ℝ)| * |(D:ℝ)| * (2*H)^2*(2*H) +
        |(C:ℝ)| * |(D:ℝ)| * (2*H)*(2*H)^2 + |(D:ℝ)|^2*(2*H)^3 := by
      repeat' first | assumption | exact le_rfl | apply minus | apply plus | apply times | apply power |
        norm_num
    _ = _ := by unfold normPrice; ring

def cramerPrice (B C D : ℤ) : ℝ :=
  8*(|(D:ℝ)| * (|(B:ℝ)| + 2) + ((1+|(B:ℝ)|)^2 + |(C:ℝ)|) + 1)

theorem cramer_size (B C D : ℤ) (hu : |(u:ℝ)| ≤ 2*H) (hv : |(v:ℝ)| ≤ 2*H)
    (ht : |(t:ℝ)| ≤ 2*H) :
    |((cramerW B C D u v t:ℤ):ℝ)| ≤ cramerPrice B C D * H^3 := by
  unfold cramerW
  push_cast
  calc
    _ ≤ |(D:ℝ)| * (2*H)^2*(|(B:ℝ)| * (2*H)+2*(2*H)) +
        (((2*H)+|(B:ℝ)| * (2*H))^2+|(C:ℝ)| * (2*H)^2)*(2*H) +
        (2*H)*(2*H)^2 := by
      repeat' first | assumption | exact le_rfl | apply minus | apply plus | apply times | apply power |
        norm_num
    _ = _ := by unfold cramerPrice; ring

end Lattice

end
end
end Cubics
