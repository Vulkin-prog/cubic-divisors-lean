module

public import CubicDivisors.RowSquares
public import CubicDivisors.CompletedPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The original sum as a weighted sum over all moduli and all their classes -/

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

def moduli (P : ℝ) (q : ℕ) := (dyad P).filter fun p : ℕ ↦ IsUnit (p:ZMod q)

def outer (q : ℕ) (b : ℕ → ℕ → ℂ) (p r : ℕ) :=
  if IsUnit (p:ZMod q) then b p r else 0

def bounded (P : ℝ) (q : ℕ) (b : ℕ → ℕ → ℂ) :=
  ∀ p ∈ moduli P q, ∀ r < p, ‖b p r‖ ≤ 1

theorem outer_bound (hb : bounded P q b) :
    ∀ p ∈ dyad P, ∀ r < p, ‖outer q b p r‖ ≤ 1 := by
  intro p hp r hr
  unfold outer
  split
  · exact hb p (mem_filter.mpr ⟨hp,by assumption⟩) r hr
  simp

theorem blocks_sum (S : Finset ℕ) (F b : ℕ → ℕ → ℂ) (hp : 0 < p) :
    ∑ r ∈ range p, b p r * block S F p r = ∑ x ∈ S, b p (x%p)*F p x := by
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=range p) (g:=fun x ↦ x%p)
      (fun x _ ↦ mem_range.mpr (Nat.mod_lt x hp))]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [block,mul_sum]
  exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]

variable [NeZero q]

def twisted (P : ℝ) (V M : ℕ) (B l : ℤ) (a : ZMod q) (W b : ℕ → ℕ → ℂ) :=
  ∑ p ∈ moduli P q, ∑ x ∈ kept q M B l, W (p%V) x * b p (x%p) *
    ZMod.stdAddChar (a*((p:ZMod q) * linear q B l x)⁻¹)

theorem twisted_eq (P : ℝ) (V M : ℕ) (B l : ℤ) (a : ZMod q) (W b : ℕ → ℕ → ℂ) :
    twisted P V M B l a W b =
      ∑ p ∈ dyad P, ∑ r ∈ range p, outer q b p r *
        block (kept q M B l) (rows V M B l a W) p r := by
  rw [twisted,moduli,sum_filter]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [blocks_sum _ _ _ (dyad_pos hp)]
  by_cases hu : IsUnit (p:ZMod q)
  · rw [ite_eq_left hu]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [outer,ite_eq_left hu,rows,potential,ite_eq_left hu]
    ring
  simp [outer,hu]

theorem upper_eq (hP : 0 < P) (hV : 0 < V) (M : ℕ)
    (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ) :
    (∑ p ∈ dyad P, upper (kept q M B l) (rows V M B l a W) p) =
      shifted P V M B l (-a*(l:ZMod q)) W := by
  rw [←positive_eq hP hV,positivePart]
  refine sum_congr rfl fun p hp ↦ sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
  unfold crossTerm
  by_cases h : matchPair p x y
  · rw [ite_eq_left h,ite_eq_left h,rows_pair V a W (dyad_pos hp) h.1 hx hy]
  rw [ite_eq_right h,ite_eq_right h]

omit [NeZero q] in
theorem dyad_count (hP : 0 ≤ P) : ((dyad P).card:ℝ) ≤ 2*P := by
  have hc : (dyad P).card ≤ ⌊2*P⌋₊ := by rw [dyad,Nat.card_Ioc]; omega
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

omit [NeZero q] in
theorem dyad_sum (hP : 0 ≤ P) : ∑ p ∈ dyad P, (p:ℝ) ≤ 4*P^2 := by
  refine (sum_le_sum (fun p hp ↦ dyad_upper hP hp)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (dyad_count hP) (by positivity)).trans_eq (by ring)


theorem twisted_cs (hP : 0 < P) (hV : 0 < V) (a : ZMod q)
    (hw : goodWeights q M B l V W) (hb : bounded P q b) :
    ‖twisted P V M B l a W b‖^2 ≤
      4*P^2 * (2*P*M + 2 * ‖shifted P V M B l (-a*(l:ZMod q)) W‖) := by
  rw [twisted_eq]
  refine (square_cs _ _ _ (outer_bound hb)).trans ?_
  have ht := total_rows (T:=dyad P) (fun _ hp ↦ dyad_pos hp)
    (fun p _ x hx ↦ rows_bounded a hV hw p hx)
  rw [upper_eq hP hV] at ht
  apply mul_le_mul (dyad_sum hP.le) _ _ (by positivity)
  · apply ht.trans
    exact add_le_add_left (mul_le_mul (dyad_count hP.le)
      (by exact_mod_cast kept_count ..) (by positivity) (by positivity)) _
  unfold rowSquare
  positivity

theorem finite (hP : 1 ≤ P) (hV : 0 < V) (h₀ : 0 ≤ R)
    (hR : KernelBound P l (-a*(l:ZMod q)) R)
    (hw : goodWeights q M B l V W) (hb : bounded P q b) :
    ‖twisted P V M B l a W b‖^2 ≤
      4*P^2 * (2*P*M + 16 * digits M * R * (M:ℝ)^2 * V * harmonicGCD q (shifts P M)) := by
  refine (twisted_cs (by linarith : 0 < P) hV a hw hb).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := shifted_bound hP h₀ hR hw
  linear_combination 2 * he

end Exchange

end
end
end Cubics
