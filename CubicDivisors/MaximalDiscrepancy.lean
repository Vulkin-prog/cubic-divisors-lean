module

public import CubicDivisors.IndependentSuprema
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sum of the individual suprema over a family of permitted intervals -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Interval

open Cubics.Lattice Cubics.Separation

variable {r n j k : ℕ} {a b h d : ℤ} {x y N B L R : ℝ}

variable {H P X K δ C D : ℝ}

open Cubics.Expansion Cubics.Summation
open scoped Polynomial ComplexConjugate

variable {F : ℤ[X]} {i : Triple} {m d z : ℕ} {M ε : ℝ} {α β : ℕ → ℕ → ℂ}
variable {u : Triple → ℂ} {A : ℕ × ℕ → ℝ} {l t : ℕ × ℕ → ℕ}

variable {I J : ℕ × ℕ → Span}

/-- In the article both arguments are restricted to their indicated ranges. -/
def Allowed (X P : ℝ) (I J : Span) :=
  X ≤ I.lo ∧ I.hi ≤ 2*X ∧ P ≤ J.lo ∧ J.hi ≤ 2*P

def Within (X : ℝ) (W : Span → Span → Prop) : Prop :=
  (∃ I J, W I J) ∧ ∀ I J, W I J → Near X I

theorem standard (hx : 0 ≤ X) (hp : 0 ≤ P) : Within X (Allowed X P) := by
  refine ⟨⟨⟨X,2*X,by linarith⟩,⟨P,2*P,by linarith⟩,le_rfl,le_rfl,le_rfl,le_rfl⟩,?_⟩
  intro I J hv
  obtain ⟨hl,hu,_⟩ := hv
  have he := I.ordered
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,hu⟩⟩

theorem extended (hx : 0 ≤ X) : Within X (fun I _ => Near X I) := by
  let Z : Span := ⟨0,0,le_rfl⟩
  exact ⟨⟨Z,Z,by simp [Near,Z,hx]⟩,fun _ _ h => h⟩

abbrev Options (W : Span → Span → Prop) := {p : Span × Span // W p.1 p.2}

def maximal (F : ℤ[X]) (M P : ℝ) (β : ℕ → ℕ → ℂ) (W : Span → Span → Prop) :=
  ∑ m ∈ dyad M, ∑ x ∈ res F m, ⨆ p : Options W, ‖delta F P β m x p.val.1 p.val.2‖

theorem RootTests.absolute (ht : RootTests F M P H B C) (hx : 0 ≤ X)
    (hβ : rootWeight F P β) (hI : ∀ i, Near X (I i)) (J : ℕ × ℕ → Span) :
    (∑ m ∈ dyad M, ∑ x ∈ res F m, ‖delta F P β m x (I (m,x)) (J (m,x))‖) ≤
      240*(fee H*C)*width (M*P) B X*(1+log H) := by
  let α (m x : ℕ) := align (delta F P β m x (I (m,x)) (J (m,x)))
  have he := ht.paired_bound hx (α:=α) (fun _ _ _ _ => align_le _) hβ hI J
  simp only [paired,α,align_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

theorem RootTests.maximal_bound (ht : RootTests F M P H B C) (hx : 0 ≤ X)
    (hβ : rootWeight F P β) {W : Span → Span → Prop} (hw : Within X W) :
    maximal F M P β W ≤ 240*(fee H*C)*width (M*P) B X*(1+log H) := by
  obtain ⟨I,J,hij⟩ := hw.1
  let _ : Nonempty (Options W) := ⟨⟨(I,J),hij⟩⟩
  refine nested_suprema (dyad M) (res F)
    (fun m x (p : Options W) => ‖delta F P β m x p.val.1 p.val.2‖) fun a => ?_
  exact ht.absolute hx hβ (I:=fun i => (a i).val.1)
    (fun i => hw.2 _ _ (a i).property) (fun i => (a i).val.2)

theorem Span.error_le (I : Span) (hn : 0 < n) (z : ℕ) :
    |I.error n z| ≤ 1 := by
  rw [I.error_eq hn]
  exact abs_sub_le_iff.mpr ⟨le_trans (sub_le_self _ (Int.fract_nonneg _))
    (Int.fract_lt_one _).le,le_trans (sub_le_self _ (Int.fract_nonneg _))
      (Int.fract_lt_one _).le⟩

theorem delta_bound (hm : 0 < m) (hβ : rootWeight F P β) (x : ℕ) (I J : Span) :
    ‖delta F P β m x I J‖ ≤ ∑ d ∈ dyad P, ((res F (m*d)).card:ℝ) := by
  unfold delta
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)))
  intro d hd
  have hd' := (mem_filter.mp hd).1
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_)
  · intro z hz
    have hu := hβ _ hd' _ (reduce (mem_filter.mp hz).1 (dvd_mul_left ..))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans
      (I.error_le (Nat.mul_pos hm (Exchange.dyad_pos hd')) z)
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem below_maximal (hβ : rootWeight F P β) {W : Span → Span → Prop}
    (hw : ∀ i, W (I i) (J i)) :
    (∑ m ∈ dyad M, ∑ x ∈ res F m, ‖delta F P β m x (I (m,x)) (J (m,x))‖) ≤
      maximal F M P β W := by
  refine sum_le_sum fun m hm => sum_le_sum fun x _ => ?_
  let p : Options W := ⟨(I (m,x),J (m,x)),hw _⟩
  refine le_ciSup (f:=fun a : Options W => ‖delta F P β m x a.val.1 a.val.2‖) ?_ p
  refine ⟨∑ d ∈ dyad P, ((res F (m*d)).card:ℝ),?_⟩
  rintro _ ⟨a,rfl⟩
  exact delta_bound (Exchange.dyad_pos hm) hβ x _ _

end Interval

end
end
end Cubics
