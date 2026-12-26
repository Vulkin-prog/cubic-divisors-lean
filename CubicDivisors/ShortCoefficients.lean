module

public import CubicDivisors.ReciprocalLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous short representatives for the two coefficients -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

def scale (q N : ℕ) := √((q:ℝ) / N)

include hN in
theorem scale_sq (q : ℕ) :
    scale q N ^ 2 * N = q := by
  rw [scale,sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]

include hq hN in
theorem scale_pos : 0 < scale q N := by
  unfold scale
  positivity

theorem common_one (hq : 0 < q) (j : ℤ) : 1 ≤ (common q j:ℝ) := by
  exact_mod_cast common_pos hq j

include hq hN in
theorem box_scales (hm : 2 * (common q j:ℝ) ≤ scale q N) :
    2 ≤ (N:ℝ) * scale q N / (common q j:ℝ) ∧ 2 ≤ scale q N ∧
    (N:ℝ) * scale q N / (common q j:ℝ) * scale q N = (period q j:ℝ) := by
  have hg := common_one hq j
  have hg' : 0 < (common q j:ℝ) := by linarith
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  refine ⟨(le_div_iff₀ hg').mpr (hm.trans
    (le_mul_of_one_le_left (scale_pos hq hN).le hn)),by linarith,?_⟩
  rw [div_mul_eq_mul_div,div_eq_iff hg'.ne',mul_assoc,←sq,mul_comm,scale_sq hN,
    mul_comm,←Nat.cast_mul,common_period]

def bin (q : ℕ) (x : ZMod q) (w : ℝ) := ⌊(x.val:ℝ)*w / (2*q)⌋₊

variable [NeZero q]

theorem bin_mem (x : ZMod q) (hw : 2 ≤ w) :
    bin q x w ∈ range ⌈w/2⌉₊ := by
  have hv : (x.val:ℝ) < q := by exact_mod_cast ZMod.val_lt x
  have hp : (0:ℝ) < q := lt_of_le_of_lt (by positivity) hv
  rw [bin,mem_range,Nat.lt_ceil]
  have hw' : 0 < w := by linarith
  refine (Nat.floor_le (by positivity)).trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_lt_mul_of_pos_right hv (by linarith : 0 < w)]

theorem bin_close (x y : ZMod q) (hw : 2 ≤ w) (he : bin q x w = bin q y w) :
    |(((x.val:ℤ) - y.val:ℤ):ℝ)| * w ≤ 2*(q:ℝ) := by
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hw' : 0 < w := by linarith
  have h (z : ZMod q) :
      (bin q z w:ℝ) * (2*q) ≤ z.val*w ∧
        z.val*w < ((bin q z w:ℝ)+1)*(2*q) :=
    ⟨(le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity)),
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)⟩
  have hx := h x
  have hy := h y
  rw [he] at hx
  rw [Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast,←abs_of_pos hw',←abs_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [NeZero q] in
theorem box_count (hv : 2 ≤ v) (hw : 2 ≤ w) (h : v*w = (b:ℝ)) :
    ((range ⌈v/2⌉₊) ×ˢ (range ⌈w/2⌉₊)).card < (range b).card := by
  rw [card_product,card_range,card_range,card_range]
  have ha (u : ℝ) (hu : 2 ≤ u) : (⌈u/2⌉₊:ℝ) < u :=
    (Nat.ceil_lt_add_one (by linarith)).trans_le (by linarith)
  have he := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (ha v hv).le (ha w hw)
    (Nat.cast_nonneg _) (by linarith : 0 < v)
  rw [h] at he
  exact_mod_cast he

theorem coefficients {m : ℕ} (a l : ZMod q)
    (hv : 2 ≤ v) (hw : 2 ≤ w) (h : v*w = (m:ℝ)) :
    ∃ b A C : ℤ, b ≠ 0 ∧ b.natAbs < m ∧
      (A:ZMod q) = b*a ∧ (C:ZMod q) = b*l ∧
      |(A:ℝ)| * v ≤ 2*q ∧ |(C:ℝ)| * w ≤ 2*q := by
  let f (i : ℕ) := (bin q ((i:ZMod q)*a) v,bin q ((i:ZMod q)*l) w)
  obtain ⟨i,hi,k,hk,hik,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (box_count hv hw h)
    (f := f) (fun _ _ ↦ mem_product.mpr ⟨bin_mem _ hv,bin_mem _ hw⟩)
  rw [mem_range] at hi hk
  let D (x : ZMod q) := (((i:ZMod q)*x).val:ℤ) - ((k:ZMod q)*x).val
  have hd (x : ZMod q) : (D x:ZMod q) = (((i:ℤ) - k : ℤ):ZMod q)*x := by
    simp [D,sub_mul]
  refine ⟨(i:ℤ)-k,D a,D l,by omega,by omega,hd _,hd _,?_,?_⟩
  · exact bin_close ((i:ZMod q)*a) ((k:ZMod q)*a) hv (congrArg Prod.fst e)
  exact bin_close ((i:ZMod q)*l) ((k:ZMod q)*l) hw (congrArg Prod.snd e)

end
end
end Cubics
