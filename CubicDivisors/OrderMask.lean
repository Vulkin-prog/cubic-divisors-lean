module

public import CubicDivisors.EqualityMask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Binary separation of an interval on differences -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

variable {H P H₁ Q n g K ε X R L Y δ : ℝ} {M V J i k m : ℕ} {l : ℤ}

variable {S T : Finset ℕ} {f g : ℕ → ℕ} {F G : ℕ → ℕ → ℂ}
variable {α β : ℕ → ℂ}

theorem compare_halves (x y : ℕ) :
    x < y ↔ x/2 < y/2 ∨ (x/2 = y/2 ∧ x%2 = 0 ∧ y%2 = 1) := by omega

theorem Rect.order (h : Rect S F K) (k : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i ∈ S, f i < 2^k) (hg : ∀ i ∈ S, g i < 2^k) :
    Rect S (mask (fun x y ↦ f x < g y) F) (k*K) := by
  induction k generalizing f g with
  | zero =>
    intro α β _ _
    have he (x) (hx : x ∈ S) (y) (hy : y ∈ S) : ¬ f x < g y := by
      have := hg y hy
      rw [pow_zero] at this
      omega
    rw [sum_eq_zero (fun x hx ↦ sum_eq_zero fun y hy ↦ by
      rw [mask,ite_eq_right (he x hx y hy),mul_zero])]
    simp
  | succ k ih =>
    let f' (x : ℕ) := f x / 2
    let g' (y : ℕ) := g y / 2
    have hu := ih f' g'
      (fun x hx ↦ (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        (by simpa only [pow_succ] using hf x hx))
      (fun y hy ↦ (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        (by simpa only [pow_succ] using hg y hy))
    have hv := (h.equal f' g').sides (fun x ↦ f x % 2 = 0) (fun y ↦ g y % 2 = 1)
    rw [Nat.cast_succ,add_mul,one_mul]
    apply (hu.add hv).congr
    intro x _ y _
    have he := compare_halves (f x) (g y)
    unfold mask f' g'
    split_ifs <;> first | omega | simp

def dyad (P : ℝ) : Finset ℕ := Ioc ⌊P⌋₊ ⌊2*P⌋₊

def band (P : ℝ) (V c x y : ℕ) := ∃ p ∈ dyad P, p % V = c ∧ x = y+p

def digits (M : ℕ) := Nat.log 2 (4*M) + 1

theorem band_test (P : ℝ) (V : ℕ) (hc : i < V) (x y : ℕ) :
    band P V i x y ↔
      x % V = (y+i) % V ∧ y+⌊P⌋₊ < x ∧ x ≤ y+⌊2*P⌋₊ := by
  constructor
  · rintro ⟨p,hp,e,rfl⟩
    rw [dyad,mem_Ioc] at hp
    refine ⟨?_,by omega,by omega⟩
    rw [Nat.add_mod,e,Nat.add_mod y i,Nat.mod_eq_of_lt hc]
  rintro ⟨he,hx,hy⟩
  refine ⟨x-y,mem_Ioc.mpr ⟨by omega,by omega⟩,?_,by omega⟩
  have hh : y + (x-y) ≡ y + i [MOD V] := by
    rw [show y+(x-y) = x by omega]
    exact he
  exact Eq.trans (Nat.ModEq.add_left_cancel' y hh) (Nat.mod_eq_of_lt hc)

theorem digit_bound (M : ℕ) : 4*M < 2 ^ digits M :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) (4*M)

theorem Rect.window (h : Rect S F K) (hp : 0 ≤ P) (hP : P ≤ M)
    (hs : ∀ i ∈ S, 1 ≤ i ∧ i ≤ M) :
    Rect S (mask (fun x y ↦ y + ⌊P⌋₊ < x ∧ x ≤ y + ⌊2*P⌋₊) F)
      (2 * digits M * K) := by
  have he : ⌊P⌋₊ ≤ ⌊2*P⌋₊ := Nat.floor_mono (by linarith)
  have hh : ⌊2*P⌋₊ ≤ 2*M := by
    exact_mod_cast ((Nat.floor_le (by positivity : 0 ≤ 2*P)).trans
      (show 2*P ≤ 2*(M:ℝ) by linarith))
  have ho (m : ℕ) (hm : m ≤ 2*M) :
      Rect S (mask (fun x y ↦ x < y+m+1) F) (digits M * K) := by
    apply h.order (digits M) (fun x ↦ x) (fun y ↦ y+m+1)
    · intro i hi
      have := hs i hi
      exact lt_of_le_of_lt (by omega) (digit_bound M)
    intro i hi
    have := hs i hi
    exact lt_of_le_of_lt (by omega) (digit_bound M)
  rw [two_mul (digits M:ℝ),add_mul]
  apply ((ho _ hh).sub (ho _ (he.trans hh))).congr
  intro x _ y _
  unfold mask
  split_ifs <;> first | omega | simp

theorem Rect.band_bound (h : Rect S F K) (hp : 0 ≤ P) (hP : P ≤ M)
    (hs : ∀ i ∈ S, 1 ≤ i ∧ i ≤ M) (hc : i < V) :
    Rect S (mask (band P V i) F) (2 * digits M * K) := by
  apply ((h.window hp hP hs).equal (fun x ↦ x % V) (fun y ↦ (y+i)%V)).congr
  intro x _ y _
  have := band_test P V hc x y
  unfold mask
  split_ifs <;> first | rfl | tauto

end
end
end Cubics
