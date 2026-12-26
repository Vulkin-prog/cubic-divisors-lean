module

public import CubicDivisors.StepPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting separated points, bounded fibres and divisors -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

theorem separated_count {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    {a L d : ℝ} (hL : 0 ≤ L) (hd : 0 < d)
    (bounds : ∀ x ∈ S, a ≤ f x ∧ f x ≤ a+L)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ |f x-f y|) :
    (S.card:ℝ) ≤ 1 + L/d := by
  let k (x : ι) := ⌊(f x - a)/d⌋₊
  have hm (x) (hx : x ∈ S) : k x ∈ Iic ⌊L/d⌋₊ :=
    mem_Iic.mpr (Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith [(bounds x hx).2]) hd.le))
  have hi : Set.InjOn k S := by
    intro x hx y hy he
    have hc (z) (hz : z ∈ S) :
        (k z:ℝ)*d ≤ f z-a ∧ f z-a < ((k z:ℝ)+1)*d :=
      ⟨(le_div_iff₀ hd).mp (Nat.floor_le
        (div_nonneg (sub_nonneg.mpr (bounds z hz).1) hd.le)),
        (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩
    have hx' := hc x hx
    have hy' := hc y hy
    rw [he] at hx'
    by_contra hn
    exact (not_lt_of_ge (sep x hx y hy hn)) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have he := card_le_card_of_injOn k hm hi
  rw [Nat.card_Iic] at he
  have he' : (S.card:ℝ) ≤ ⌊L/d⌋₊ + (1:ℝ) := by exact_mod_cast he
  linarith [Nat.floor_le (div_nonneg hL hd.le)]

theorem count_fibres {ι κ : Type*} [DecidableEq κ] (S : Finset ι) (T : Finset κ)
    (f : ι → κ) (hm : ∀ x ∈ S, f x ∈ T)
    (h : ∀ y ∈ T, ((S.filter fun x ↦ f x = y).card:ℝ) ≤ t) :
    (S.card:ℝ) ≤ T.card*t := by
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=T) (s:=S) (fun _ hx ↦ hm _ hx),
    Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem cast_magnitude (c : ℤ) : (c.natAbs:ℝ) = |(c:ℝ)| := by
  norm_cast
  simp

theorem apart {a b : ℤ} (h : (a:ZMod q) = b) (he : a ≠ b) :
    (q:ℝ) ≤ |(a:ℝ)-b| := by
  have hd : (q:ℤ) ∣ a-b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,h,sub_self]
  have h₀ : q ≤ (a-b).natAbs := Nat.le_of_dvd (by omega)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  simpa only [cast_magnitude,Int.cast_sub] using Nat.cast_le (α:=ℝ) |>.mpr h₀

def DivisorCost (q : ℕ) (T : ℝ) : Prop :=
  1 ≤ T ∧ ∀ n : ℕ, n ≠ 0 → n ≤ 4*q^2 → (n.divisors.card:ℝ) ≤ T

include hq in
theorem DivisorCost.modulus (ht : DivisorCost q t) : (q.divisors.card:ℝ) ≤ t :=
  ht.2 q hq.ne' (by nlinarith)

theorem divisor_cost {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, 0 < q → DivisorCost q (K*q^ε) := by
  obtain ⟨K,hK,h⟩ := PrimeVariance.divisor_bound (half_pos hε)
  have hc : 1 ≤ K * 4^(ε/2) :=
    one_le_mul_of_one_le_of_one_le hK (one_le_rpow (by norm_num) (by positivity))
  refine ⟨_,hc,fun q hq ↦ ⟨one_le_mul_of_one_le_of_one_le hc
    (one_le_rpow (by exact_mod_cast hq) hε.le),?_⟩⟩
  intro n hn hle
  have he : (((q:ℝ)^2)^(ε/2)) = (q:ℝ)^ε := by
    rw [←rpow_natCast_mul (by positivity)]
    norm_num
    ring_nf
  apply (h n hn).trans
  rw [mul_assoc,←he,←mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (by exact_mod_cast hle) (by positivity)) (by linarith)

end
end
end Cubics
