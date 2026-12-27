module

public import CubicDivisors.EndpointPrice
public import CubicDivisors.RatioLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite window at the scale of Theorem 1.2 -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

variable {H P X K δ C D : ℝ}

def cost (K B X : ℝ) := K*B + (K*B)^(2/3:ℝ)*X^(1/3:ℝ)
def width (K B X : ℝ) := B + (K*B)^(2/3:ℝ)*X^(1/3:ℝ)/K

theorem cost_eq (hk : 0 < K) (B X : ℝ) : K*width K B X = cost K B X := by
  rw [width,cost,mul_add,mul_div_cancel₀ _ hk.ne']

theorem cubic_width (hk : 0 < K) (hb : 0 ≤ B) (hx : 0 ≤ X) :
    B^2 * (2*X/K) ≤ 2*width K B X ^ 3 := by
  let V := (K*B)^(2/3:ℝ)*X^(1/3:ℝ)/K
  have hn : 0 ≤ V := by unfold V;positivity
  have he : B^2 * (2*X/K) = 2*V^3 := by
    unfold V
    rw [div_pow,mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ K*B),
      ← Real.rpow_mul_natCast hx,show (2/3:ℝ)*↑(3:ℕ) = ↑(2:ℕ) by norm_num,
      show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,rpow_one,rpow_natCast]
    field_simp
  have ht : V ≤ width K B X := le_add_of_nonneg_left hb
  rw [he]
  gcongr

theorem mesh_ge (H : ℝ) : H ≤ mesh ⌊H⌋₊ := by
  unfold mesh;push_cast;linarith [Nat.lt_floor_add_one H,show 0 ≤ (⌊H⌋₊:ℝ) by positivity]

theorem choose_window (hH : 1 ≤ H) (hk : 0 < K) (hb : 0 ≤ B)
    (ht : 1 ≤ H*B^2) (hx : 0 ≤ X) :
    ∃ j : ℕ, Smoothing H B (2*X/K) (width K B X) ⌊H⌋₊ j := by
  let n := mesh ⌊H⌋₊
  let d := width K B X
  have hn : 1 ≤ (n:ℝ) := hH.trans (mesh_ge H)
  have hc : B ≤ d := by unfold d width;exact le_add_of_nonneg_right (by positivity)
  have he : 1 ≤ (n:ℝ)*d^2 := ht.trans (mul_le_mul (mesh_ge H)
    (pow_le_pow_left₀ hb hc _) (sq_nonneg _) (by positivity))
  have hd : 0 < d := lt_of_le_of_ne (hb.trans hc) (by intro h;rw [← h] at he;norm_num at he)
  have hnd : 1 ≤ n*d := by
    rcases le_total d 1 with h|h
    · exact he.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    · exact one_le_mul_of_one_le_of_one_le hn h
  have hs := Nat.le_ceil ((n:ℝ)*d)
  refine ⟨⌈(n:ℝ)*d⌉₊,hH,Nat.floor_le (by linarith),Nat.ceil_pos.mpr (by positivity),hb,
    by positivity,hd,hc,cubic_width hk hb hx,hs,?_,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    change (↑⌈(n:ℝ)*d⌉₊:ℝ) ≤ 2*d*n
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)*d)]
  · exact (show 1 ≤ (n:ℝ)*d*d by rwa [mul_assoc,← sq]).trans
      (mul_le_mul_of_nonneg_right hs hd.le)

end Interval

end
end
end Cubics
