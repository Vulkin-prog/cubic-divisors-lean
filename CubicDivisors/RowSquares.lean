module

public import CubicDivisors.PositiveShifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identity for the diagonal and the two orientations of each off-diagonal pair -/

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

variable {S T : Finset ℕ} {F : ℕ → ℕ → ℂ}

def block (S : Finset ℕ) (F : ℕ → ℕ → ℂ) (p r : ℕ) :=
  ∑ x ∈ S with x%p = r, F p x

def rowSquare (S : Finset ℕ) (F : ℕ → ℕ → ℂ) (p : ℕ) :=
  ∑ r ∈ range p, ‖block S F p r‖^2

def crossTerm (F : ℕ → ℕ → ℂ) (p x y : ℕ) :=
  if matchPair p x y then F p x * conj (F p y) else 0

def upper (S : Finset ℕ) (F : ℕ → ℕ → ℂ) (p : ℕ) :=
  ∑ x ∈ S, ∑ y ∈ S, crossTerm F p x y

theorem rowSquare_eq (S : Finset ℕ) (F : ℕ → ℕ → ℂ) (hp : 0 < p) :
    (rowSquare S F p:ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, if x%p = y%p then F p x * conj (F p y) else 0 := by
  rw [rowSquare,Complex.ofReal_sum,
    ←sum_fiberwise_of_maps_to (s:=S) (t:=range p) (g:=fun x ↦ x%p)
      (fun x _ ↦ mem_range.mpr (Nat.mod_lt x hp))]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Complex.ofReal_pow,←Complex.mul_conj',block,map_sum,sum_mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_filter]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [(mem_filter.mp hx).2]
  by_cases h : y%p = r
  · simp [h]
  simp [h,Ne.symm h]

theorem split_pair (F : ℕ → ℕ → ℂ) (p x y : ℕ) :
    (if x%p = y%p then F p x * conj (F p y) else 0) =
      (if y=x then ((‖F p x‖^2:ℝ):ℂ) else 0) +
        crossTerm F p x y + conj (crossTerm F p y x) := by
  rcases lt_trichotomy x y with h|h|h
  · have hh := h.ne'
    have hi := not_lt.mpr h.le
    by_cases he : x%p = y%p
    · simp [crossTerm,matchPair,hi,h,hh,he,mul_comm]
    simp [crossTerm,matchPair,he,Ne.symm he,hh]
  · subst y
    simp [crossTerm,matchPair,Complex.mul_conj']
  have hh := h.ne
  have hi := not_lt.mpr h.le
  simp [crossTerm,matchPair,hi,h,hh]

theorem decompose (S : Finset ℕ) (F : ℕ → ℕ → ℂ) (hp : 0 < p) :
    (rowSquare S F p:ℂ) = ((∑ x ∈ S, ‖F p x‖^2:ℝ):ℂ) +
      upper S F p + conj (upper S F p) := by
  rw [rowSquare_eq S F hp]
  simp_rw [split_pair,sum_add_distrib]
  unfold upper
  rw [Complex.ofReal_sum,map_sum]
  simp_rw [map_sum]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·) _ rfl
    refine sum_congr rfl fun x hx ↦ ?_
    rw [sum_ite_eq' _ x,ite_eq_left hx]
  exact sum_comm

theorem real_bound {t d : ℝ} {w : ℂ} (h : (t:ℂ) = d + w + conj w) :
    t ≤ d + 2 * ‖w‖ := by
  have he := congrArg Complex.re h
  simp only [Complex.ofReal_re,Complex.add_re,Complex.conj_re] at he
  linarith [Complex.re_le_norm w]

theorem total_rows (hT : ∀ p ∈ T, 0 < p) (hF : ∀ p ∈ T, ∀ x ∈ S, ‖F p x‖ ≤ 1) :
    ∑ p ∈ T, rowSquare S F p ≤
      (T.card:ℝ) * S.card + 2 * ‖∑ p ∈ T, upper S F p‖ := by
  have he : ((∑ p ∈ T, rowSquare S F p:ℝ):ℂ) =
      ((∑ p ∈ T, ∑ x ∈ S, ‖F p x‖^2:ℝ):ℂ) + (∑ p ∈ T, upper S F p) +
        conj (∑ p ∈ T, upper S F p) := by
    rw [Complex.ofReal_sum,Complex.ofReal_sum,map_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun p hp ↦ decompose _ _ (hT p hp)
  refine (real_bound he).trans (add_le_add_left ?_ _)
  have hc : ∀ p ∈ T, ∑ x ∈ S, ‖F p x‖^2 ≤ (S.card:ℝ) := by
    intro p hp
    refine le_trans (sum_le_sum (fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _)
      (hF p hp x hx) 2)) ?_
    simp
  exact (sum_le_sum hc).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem square_cs (S T : Finset ℕ) (F : ℕ → ℕ → ℂ) (hb : ∀ p ∈ T, ∀ r < p, ‖b p r‖ ≤ 1) :
    ‖∑ p ∈ T, ∑ r ∈ range p, b p r * block S F p r‖^2 ≤
      (∑ p ∈ T, (p:ℝ)) * ∑ p ∈ T, rowSquare S F p := by
  have he := weighted_cs (T.sigma range) (fun v ↦ block S F v.1 v.2)
    (b:=fun v ↦ b v.1 v.2)
    (fun v h ↦ hb _ (mem_sigma.mp h).1 _ (mem_range.mp (mem_sigma.mp h).2))
  rw [card_sigma,sum_sigma,sum_sigma] at he
  simpa only [rowSquare,card_range,Nat.cast_sum] using he

end Exchange

end
end
end Cubics
