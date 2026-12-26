module

public import CubicDivisors.DifferenceWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the full sum for one difference and one outer label -/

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

variable [NeZero q]

def KernelBound (P : ℝ) (l : ℤ) (a : ZMod q) (R : ℝ) :=
  ∀ (N : ℕ) (B : ℤ) (i : ℕ), P ≤ N →
    Rect (kept q N B (l*i)) (kernel B l i a) (R * (q.gcd i:ℝ) * (N:ℝ)^2)

theorem kernel_bound (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (H P : ℝ) (q : ℕ) [NeZero q] (l : ℤ) (a : ZMod q),
      0 < P → P ≤ H → P ≤ q → IsUnit a → IsUnit (l:ZMod q) →
      KernelBound P l a (K*q^ε * ratio H P q ^ (1/8:ℝ)) := by
  obtain ⟨K,hK,h⟩ := exchange_kernel hε
  refine ⟨K,hK,?_⟩
  intro H P q _ l a hp hh hq ha hl N B i hn
  apply (h H P q N B l i a hp hh hq hn ha hl).mono
  rw [common,Int.natAbs_natCast]
  exact le_of_eq (by ring)

theorem class_bound (hp : 1 ≤ P) (hR : KernelBound P l a R)
    (hw : goodWeights q M B l V W) (hi : i ∈ shifts P M) (hc : c < V) (hs : s < i) :
    ‖classSum P V M B l a W i c s‖ ≤
      2 * digits M * (R * (q.gcd i:ℝ) * (width M i:ℝ)^2) := by
  obtain ⟨_,_,hpM,hi'⟩ := shift_range hp hi
  have hh := (hR (width M i) (origin B l i s) i hi').restrict
    (show reduced q M B l i s ⊆ _ from fun _ h ↦ reduce_kept h)
  have he := hh.band_bound (by linarith : 0 ≤ P) hpM (fun _ h ↦ reduced_bounds h) hc
  have hu : ∀ u ∈ reduced q M B l i s, ‖W c (offset i s u)‖ ≤ 1 :=
    fun u h ↦ hw c hc _ (mem_filter.mp (lift_mem hs h)).1
  have hv : ∀ v ∈ reduced q M B l i s, ‖conj (W c (offset i s v))‖ ≤ 1 :=
    fun v h ↦ by rw [Complex.norm_conj]; exact hu v h
  rw [classSum,double_change hs]
  refine le_trans (le_of_eq (congrArg norm ?_)) (he _ _ hu hv)
  exact sum_congr rfl fun u h ↦ sum_congr rfl fun v h' ↦
    term_eq _ _ _ _ _ _ _ hs (reduced_bounds h).1 (reduced_bounds h').1

def part (P : ℝ) (V M : ℕ) (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ) (i c : ℕ) :=
  ∑ x ∈ kept q M B l, ∑ y ∈ kept q M B l, term P V B l a W i c x y

theorem classes (P : ℝ) (V M : ℕ) (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ) (hi : 0 < i)
    (c : ℕ) : part P V M B l a W i c = ∑ s ∈ range i, classSum P V M B l a W i c s := by
  rw [part,←sum_fiberwise_of_maps_to (s:=kept q M B l) (t:=range i) (g:=label i)
    (fun x _ ↦ mem_range.mpr (Nat.mod_lt _ hi))]
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun x hx ↦ ?_
  symm
  refine sum_subset (filter_subset _ _) fun y hy hn ↦ ?_
  rw [term,ite_eq_right]
  rintro ⟨p,_,_,hp⟩
  apply hn
  refine mem_filter.mpr ⟨hy,?_⟩
  rw [←label_add (kept_mem.mp hy).1.1 i p,←hp]
  exact (mem_filter.mp hx).2

theorem width_cost (hi : 0 < i) (h : i ≤ M) :
    (i:ℝ)*(width M i:ℝ)^2 ≤ 4*(M:ℝ)^2/i := by
  have he : (i:ℝ) * (width M i:ℝ) ≤ 2*M := by exact_mod_cast (width_mul hi h).2
  rw [le_div_iff₀ (by positivity)]
  linear_combination pow_le_pow_left₀ (by positivity) he 2

theorem part_bound (hp : 1 ≤ P) (h₀ : 0 ≤ R) (hR : KernelBound P l a R)
    (hw : goodWeights q M B l V W) (hi : i ∈ shifts P M) (hc : c < V) :
    ‖part P V M B l a W i c‖ ≤
      8 * digits M * R * (M:ℝ)^2 * ((q.gcd i:ℝ)/i) := by
  obtain ⟨hl,hu,_⟩ := shift_range hp hi
  rw [classes _ _ _ _ _ _ _ hl c]
  refine (norm_sum_le ..).trans ((sum_le_sum
    (fun s hs ↦ class_bound hp hR hw hi hc (mem_range.mp hs))).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_range]
  have h := mul_le_mul_of_nonneg_left (width_cost hl hu)
    (show 0 ≤ 2 * digits M * R * (q.gcd i:ℝ) by positivity)
  linear_combination h

def shifted (P : ℝ) (V M : ℕ) (B l : ℤ) (a : ZMod q) (W : ℕ → ℕ → ℂ) :=
  ∑ i ∈ shifts P M, ∑ c ∈ range V, part P V M B l a W i c

def harmonicGCD (q : ℕ) (S : Finset ℕ) := ∑ i ∈ S, (q.gcd i:ℝ)/i

theorem shifted_bound (hp : 1 ≤ P) (h₀ : 0 ≤ R) (hR : KernelBound P l a R)
    (hw : goodWeights q M B l V W) :
    ‖shifted P V M B l a W‖ ≤
      8 * digits M * R * (M:ℝ)^2 * V * harmonicGCD q (shifts P M) := by
  rw [shifted,harmonicGCD,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun i hi ↦ ?_)
  refine (norm_sum_le ..).trans ((sum_le_sum
    (fun c hc ↦ part_bound hp h₀ hR hw hi (mem_range.mp hc))).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_range]
  ring

end Exchange

end
end
end Cubics
