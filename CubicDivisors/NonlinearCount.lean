module

public import CubicDivisors.ConstantRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed divisors count the pairs for a fixed integer equation -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {q N r x y z u b : ℕ} {B j A C D : ℤ} {l : ZMod q}
variable {p p' : ℕ × ℕ} (hq : 0 < q) (hN : 0 < N)
variable {c d : ℤ} {t v w : ℝ} {a : ZMod q}

def signed (a : ℤ) := (a.natAbs, decide (a < 0))

theorem signed_injective : Function.Injective signed := by
  intro a b h
  simp [signed] at h
  omega

def pass (A C : ℤ) (p : ℕ × ℕ) := signed (A*p.1+C)

theorem pass_injective {S : Finset (ℕ × ℕ)}
    (ha : A ≠ 0) (hn : ∀ p ∈ S, A*p.1+C ≠ 0)
    (hd : ∀ p ∈ S, constantAt A C p = D) : Set.InjOn (pass A C) S := by
  intro p hp p' hp' he
  have hh := signed_injective he
  have e := factor_constant A C p
  have e' := factor_constant A C p'
  rw [hd p hp] at e
  rw [←hh,hd p' hp'] at e'
  have ht := mul_left_cancel₀ (hn p hp) (e.trans e'.symm)
  refine Prod.ext ?_ ?_
  · exact_mod_cast mul_left_cancel₀ ha (add_right_cancel hh)
  exact_mod_cast mul_left_cancel₀ ha (add_right_cancel ht)

namespace Short
variable (s : Short q N B j l c A C)

include hq s

theorem fixed_constant (ha : A ≠ 0) (ht : DivisorCost q t)
    (hd : D ∈ (sliceAt q N B j l).image (constantAt A C)) :
    (((sliceAt q N B j l).filter (fun p ↦ constantAt A C p = D)).card:ℝ) ≤ 2*t := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  let U := (C^2 - A*constantAt A C p).natAbs
  have hn : U ≠ 0 := by
    unfold U
    rw [←factor_constant,Int.natAbs_ne_zero]
    exact mul_ne_zero (s.nonzero hp) (s.nonzero (slice_swap hp))
  have hu := ht.2 U hn (s.target_size hq hp)
  let S := (sliceAt q N B j l).filter fun z ↦ constantAt A C z = constantAt A C p
  have hi : Set.InjOn (pass A C) S :=
    pass_injective (D:=constantAt A C p) ha (fun _ hz ↦ s.nonzero (mem_filter.mp hz).1)
      (fun _ hz ↦ (mem_filter.mp hz).2)
  have hm : Set.MapsTo (pass A C) S ↑(U.divisors ×ˢ (univ : Finset Bool)) := by
    intro z hz
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn⟩,mem_univ _⟩
    change (A*z.1+C).natAbs ∣ (C^2 - A*constantAt A C p).natAbs
    rw [←(mem_filter.mp hz).2,←factor_constant,Int.natAbs_mul]
    exact dvd_mul_right _ _
  have hb := card_le_card_of_injOn _ hm hi
  rw [card_product,card_univ,Fintype.card_bool] at hb
  have hb' : (S.card:ℝ) ≤ U.divisors.card * (2:ℝ) := by exact_mod_cast hb
  exact hb'.trans (by linarith)

theorem nonlinear_count (ha : A ≠ 0) (ht : DivisorCost q t) :
    ((sliceAt q N B j l).card:ℝ) ≤
      (1 + 12 * common q j * N / scale q N) * (2*t) := by
  have ht' := ht.1
  exact (count_fibres _ _ (constantAt A C) (fun _ hp ↦ mem_image_of_mem _ hp)
    (fun _ hd ↦ s.fixed_constant hq ha ht hd)).trans
    (mul_le_mul_of_nonneg_right (s.choices hq) (by linarith))

end Short

end
end
end Cubics
