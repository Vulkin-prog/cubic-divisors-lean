module

public import CubicDivisors.GridTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the real phase on the full product grid -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Blocks

open Cubics.Lattice Cubics.Summation
variable {f : Frame} {t₀ : ℕ} {S : Finset Line} {T : Finset Column}
variable {r : Line} {s : Column} {α : Line → ℂ} {β : Column → ℂ}
variable {n p m q V : ℕ} {x j : ℤ} {H H₁ P E R K L G ε : ℝ}

def slowGrid (f : Frame) (P : ℝ) (r : Line) (s : Column) :=
  Separation.wave (f.slow r.m r.t P * (P/((f.b:ℝ)*s.p)))

def full (f : Frame) [NeZero f.V] [NeZero f.star]
    (P : ℝ) (α : Line → ℂ) (β : Column → ℂ) (i : Line × Column) :=
  terms f α β i * slowGrid f P i.1 i.2

variable [NeZero f.V] [NeZero f.star]

theorem Grid.real_bound (h : Grid f t₀ H P E S T) (he : Estimate H K)
    (hK : 0 ≤ K) (hE : 0 < E) (hp : 0 < P) (hP : P ≤ H) (hn : Normal f H P)
    (ha : Bounded S α) (hb : Bounded T β) (hR : 1 ≤ R)
    (hr : ∀ r ∈ S, |f.slow r.m r.t P| ≤ R) :
    ‖∑ i ∈ S ×ˢ T, full f P α β i‖ ≤
      Separation.gaussianRate * √R *
        (E^2*(K*rate H (H/jump f) (P/f.b) f.V f.star)) := by
  let a (r : Line) := if r ∈ S then f.slow r.m r.t P else 0
  let b (s : Column) := if s ∈ T then P/((f.b:ℝ)*s.p) else 0
  have ha' (r : Line) : |a r| ≤ R := by
    unfold a
    split
    · exact hr _ ‹_›
    · rw [abs_zero];linarith
  have hb' (s : Column) : |b s| ≤ 1 := by
    unfold b
    split
    · have h₀ := (h.columns s ‹_›).lo
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ h₀.le (hp.trans h₀).le
    · norm_num
  have hh : 0 < H := hp.trans_le hP
  have h₁ := rate_nonneg hh.le (by positivity : 0 ≤ H/jump f)
    (by positivity : 0 ≤ P/f.b) f.V f.star
  have hu := (Separation.wave_cost a b hR ha' hb').test
    (h.test he hE hp hP hn ha hb) (by positivity)
  refine le_trans (le_of_eq ?_) hu
  congr 1
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hr,hs⟩ := mem_product.mp hi
  simp only [full,slowGrid,a,b,ite_eq_left hr,ite_eq_left hs]

theorem norm_full {i : Line × Column} (ha : Bounded S α) (hb : Bounded T β)
    (hi : i ∈ S ×ˢ T) : ‖full f P α β i‖ ≤ 1 := by
  have hh : ‖slowGrid f P i.1 i.2‖ = 1 := by
    have hw (x : ℝ) : ‖Separation.wave x‖ = 1 := by
      rw [Separation.wave,Complex.norm_exp];simp
    exact hw _
  obtain ⟨hr,hs⟩ := mem_product.mp hi
  rw [full,norm_mul,hh,mul_one,terms,norm_mul,norm_mul]
  have he := (mul_le_mul (ha _ hr) (hb _ hs) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (mul_le_mul he (norm_kernel ..) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem Grid.trivial (h : Grid f t₀ H P E S T) (hp : 0 < P) (hh : 0 < H)
    (ha : Bounded S α) (hb : Bounded T β) :
    ‖∑ i ∈ S ×ˢ T, full f P α β i‖ ≤ (1+4*(H/jump f))*E * (2*(P/f.b)*E) := by
  refine (norm_sum_card (fun i hi => norm_full ha hb hi)).trans ?_
  rw [card_product,Nat.cast_mul]
  have hE := (Nat.cast_nonneg _).trans (h.rs 0)
  exact mul_le_mul (h.rows_size hh) (h.columns_size hp) (by positivity) (by positivity)

end Blocks

end
end
end Cubics
