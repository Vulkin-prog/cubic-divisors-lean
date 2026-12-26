module

public import CubicDivisors.DifferenceSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The dyadic modulus is determined by the two indices and the positive shift -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Exchange

variable {q : ℕ} {a : ZMod q}

variable {s i p e V c x y r z M u v : ℕ} {l B : ℤ} {P H H₁ K C δ R ε : ℝ}
variable {W : ℕ → ℕ → ℂ} {b : ℕ → ℕ → ℂ}
open scoped ComplexConjugate

theorem dyad_pos (hp : p ∈ dyad P) : 0 < p :=
  lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hp).1

theorem dyad_lower (hp : p ∈ dyad P) : P < p := Nat.lt_of_floor_lt (mem_Ioc.mp hp).1

theorem dyad_upper (hP : 0 ≤ P) (hp : p ∈ dyad P) : (p:ℝ) ≤ 2*P :=
  (Nat.cast_le.mpr (mem_Ioc.mp hp).2).trans (Nat.floor_le (by positivity))

def matchPair (p x y : ℕ) := x%p = y%p ∧ y < x

def delta (p x y : ℕ) := ((x:ℤ)-y)/p

theorem match_of_add (hp : 0 < p) (hi : 0 < i) (h : x = y+i*p) :
    matchPair p x y := by
  subst x
  exact ⟨Nat.add_mul_mod_self_right ..,Nat.lt_add_of_pos_right (Nat.mul_pos hi hp)⟩

theorem delta_add (hp : 0 < p) (h : x = y+i*p) : delta p x y = i := by
  subst x
  rw [delta,Nat.cast_add,Nat.cast_mul,add_sub_cancel_left,Int.mul_ediv_cancel _
    (by positivity)]

theorem match_exists (hP : 0 < P) (hp : p ∈ dyad P) (hx : x ≤ M)
    (h : matchPair p x y) : ∃ i ∈ shifts P M, x = y+i*p := by
  obtain ⟨he,hy⟩ := h
  have hd := (Nat.modEq_iff_dvd' hy.le).mp he.symm
  obtain ⟨i,hi⟩ := hd
  rw [mul_comm] at hi
  have h₀ : 0 < i := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hi;omega)
  refine ⟨i,(mem_shift hP).mpr ⟨h₀,?_⟩,by omega⟩
  apply (mul_le_mul_of_nonneg_left (dyad_lower hp).le (Nat.cast_nonneg _)).trans
  exact_mod_cast (show i*p ≤ M by omega)

theorem shift_pos (hi : i ∈ shifts P M) : 0 < i := (mem_Icc.mp hi).1

theorem collapse_dyad (hi : 0 < i) (P : ℝ) (V c x y : ℕ) (A : ℂ) :
    (∑ p ∈ dyad P, if p%V = c ∧ x = y+i*p then A else 0) =
      if allowed P V c i x y then A else 0 := by
  by_cases h : allowed P V c i x y
  · rw [ite_eq_left h]
    obtain ⟨p,hp,hc,he⟩ := h
    rw [sum_eq_single_of_mem p hp,ite_eq_left (And.intro hc he)]
    intro r _ hn
    rw [ite_eq_right]
    exact fun hr ↦ hn (Nat.eq_of_mul_eq_mul_left hi (Nat.add_left_cancel (hr.2.symm.trans he)))
  rw [ite_eq_right h]
  exact sum_eq_zero fun p hp ↦ ite_eq_right (fun he ↦ h ⟨p,hp,he⟩)

variable [NeZero q]

def entry (V : ℕ) (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ) (p x y : ℕ) :=
  W (p%V) x * conj (W (p%V) y) * ZMod.stdAddChar
    (a * (delta p x y:ZMod q) * (linear q B l x * linear q B l y)⁻¹)

theorem expand_entry (hP : 0 < P) (hV : 0 < V) (hp : p ∈ dyad P)
    (hx : x ≤ M) (y : ℕ) (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ) :
    (if matchPair p x y then entry V B l a W p x y else 0) =
    ∑ i ∈ shifts P M, ∑ c ∈ range V, if p%V = c ∧ x = y+i*p then
      raw B l a W i c x y else 0 := by
  have hp' := dyad_pos hp
  by_cases h : matchPair p x y
  · obtain ⟨i,hi,he⟩ := match_exists hP hp hx h
    rw [ite_eq_left h,sum_eq_single_of_mem i hi]
    · rw [sum_eq_single_of_mem (p%V) (mem_range.mpr (Nat.mod_lt p hV)),
        ite_eq_left (And.intro rfl he),entry,delta_add hp' he,Int.cast_natCast,raw]
      exact fun _ _ hn ↦ ite_eq_right (fun hc ↦ hn hc.1.symm)
    intro z _ hn
    refine sum_eq_zero fun c _ ↦ ite_eq_right ?_
    exact fun hz ↦ hn (Nat.eq_of_mul_eq_mul_right hp' (Nat.add_left_cancel (hz.2.symm.trans he)))
  rw [ite_eq_right h]
  symm
  exact sum_eq_zero fun i hi ↦ sum_eq_zero fun _ _ ↦ ite_eq_right
    (fun he ↦ h (match_of_add hp' (shift_pos hi) he.2))

omit [NeZero q] in
theorem rotate (S T U : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    ∑ x ∈ S, ∑ y ∈ T, ∑ z ∈ U, f x y z = ∑ y ∈ T, ∑ z ∈ U, ∑ x ∈ S, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

def positivePart (P : ℝ) (V M : ℕ) (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ) :=
  ∑ p ∈ dyad P, ∑ x ∈ kept q M B l, ∑ y ∈ kept q M B l,
    if matchPair p x y then entry V B l a W p x y else 0

theorem collapse_entry (hP : 0 < P) (hV : 0 < V) (hx : x ≤ M) (y : ℕ)
    (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ) :
    (∑ p ∈ dyad P, if matchPair p x y then entry V B l a W p x y else 0) =
      ∑ i ∈ shifts P M, ∑ c ∈ range V, term P V B l a W i c x y := by
  rw [sum_congr rfl (fun p hp ↦ expand_entry hP hV hp hx y B l a W),rotate]
  exact sum_congr rfl fun i hi ↦ sum_congr rfl fun c _ ↦
    collapse_dyad (shift_pos hi) P V c x y _

theorem positive_eq (hP : 0 < P) (hV : 0 < V) (M : ℕ) (B l : ℤ)
    (a : ZMod q) (W : ℕ → ℕ → ℂ) : positivePart P V M B l a W = shifted P V M B l a W := by
  rw [positivePart,rotate,shifted]
  unfold part
  have he (x) (hx : x ∈ kept q M B l) := collapse_entry (q:=q) hP hV (kept_mem.mp hx).1.2
  rw [sum_congr rfl (fun x hx ↦ sum_congr rfl (fun y _ ↦ he x hx y B l a W))]
  simp_rw [rotate (kept q M B l) (shifts P M) (range V)]

end Exchange

end
end
end Cubics
