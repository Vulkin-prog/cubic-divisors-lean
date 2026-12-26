module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
Selected arguments from "Two divisors of cubic polynomial values and
the largest prime factor".

Brice Pouly. CC BY 4.0. Produced with substantial assistance from
OpenAI Codex (GPT-6). Lean 4.35.0, mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
This file checks algebraic, finite and numerical statements. It does
not formalize the estimates for sums of roots or the prime factor theorem.
-/

@[expose] public section
namespace Cubics

section Polynomial
variable {R : Type*} [CommRing R]

def cubic (B C D x : R) : R := x ^ 3 + B * x ^ 2 + C * x + D
def point (u v x : R) : R := u * x + v * x ^ 2
def idx (B C D u v : R) : R :=
  u ^ 3 - 2*B*u^2*v + (B^2+C)*u*v^2 + (D-B*C)*v^3
def normA (B C D u v t : R) : R :=
  t^3 + (B*u - B^2*v + 2*C*v)*t^2 +
    (C*u^2 - B*C*u*v + 3*D*u*v + C^2*v^2 - 2*B*D*v^2)*t +
    D*u^3 - B*D*u^2*v + C*D*u*v^2 - D^2*v^3
def cramerW (B C D u v t : R) : R :=
  D*v^2*(B*v-2*u) + ((u-B*v)^2-C*v^2)*t - v*t^2
def poleV (B C u v t : R) : R := v*t + u^2 - B*u*v + C*v^2
def linZ (B D u v t : R) : R := (u-B*v)*t - D*v^2

-- The terms multiplied by u and -v are coordinates of the square of the chosen field element.
theorem index_columns (B C D u v : R) :
    u*((u-B*v)^2-C*v^2) - v*(-2*C*u*v+(B*C-D)*v^2) = idx B C D u v := by
  unfold idx
  ring

theorem norm_at_point (B C D u v x : R) :
    normA B C D u v (point u v x) =
    cubic B C D x * ((u+v*x)^3 - B*v*(u+v*x)^2 + C*v^2*(u+v*x) - D*v^3) := by
  unfold normA point cubic
  ring

theorem cramer_at_point (B C D u v x : R) :
    cramerW B C D u v (point u v x) - idx B C D u v*x =
    -v^2*(2*u-B*v+v*x)*cubic B C D x := by
  unfold cramerW idx point cubic
  ring

theorem cubic_pole (B C D u v t : R) :
    poleV B C u v t * cramerW B C D u v t + v^2*normA B C D u v t =
      idx B C D u v * linZ B D u v t := by
  unfold poleV cramerW normA idx linZ
  ring

theorem return_to_root (B C D u v t x : R) :
    x*poleV B C u v t - linZ B D u v t =
    (x*v-u+B*v)*(t-point u v x) + v^2*cubic B C D x := by
  unfold poleV linZ point cubic
  ring

theorem pole_scale (B C u v e t : R) :
    poleV B C (e*u) (e*v) t = e * (v*t + e*(u^2-B*u*v+C*v^2)) := by
  unfold poleV
  ring

end Polynomial

section Integral
variable (B C D u v t x m : ℤ)

theorem lift_root (h1 : m ∣ t - point u v x)
    (h2 : m ∣ cubic B C D x) :
    m ∣ x*poleV B C u v t - linZ B D u v t := by
  rw [return_to_root]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

theorem clear_before_dividing
    (e g q l p w a k z n r u' : ℤ)
    (hl : l ≠ 0) (hm : m ≠ 0)
    (hid : l*p*w + (l*u')^2*a = l^3*q*z)
    (hn : a = g*m)
    (hk : l*m*k = e*(l^3*q*n-w))
    (hr : n*(l*p)-z = m*r) :
    p*k - e*u'^2*g = e*l*q*r := by
  apply mul_left_cancel₀ (show l^2*m ≠ 0 from mul_ne_zero (pow_ne_zero _ hl) hm)
  linear_combination l*p*hk + e*l^3*q*hr - e*hid + e*(l*u')^2*hn

theorem shared_pole
    (e g q l s k w c : ℤ)
    (hl : l ≠ 0) (hm : m ≠ 0)
    (h1 : m ∣ t - point (l*u) (l*v) x)
    (h2 : m ∣ cubic B C D x)
    (ha : normA B C D (l*u) (l*v) t = g*m)
    (hk : l*m*k = e*(idx B C D (l*u) (l*v)*x - cramerW B C D (l*u) (l*v) t))
    (hq : q ∣ idx B C D u v)
    (hs : q ∣ v*s + (u^2-B*u*v+C*v^2))
    (hv : v*w+q*c = 1) :
    q ∣ (t-l*s)*k - e*v*g := by
  obtain ⟨r, hr⟩ := lift_root B C D (l*u) (l*v) t x m h1 h2
  have hi : idx B C D (l*u) (l*v) = l^3 * idx B C D u v := by
    unfold idx
    ring
  have hid := cubic_pole B C D (l*u) (l*v) t
  rw [hi, pole_scale] at hid
  rw [hi] at hk
  rw [pole_scale] at hr
  have hz := clear_before_dividing m e g (idx B C D u v) l _ _ _ k _ x r v
    hl hm hid ha hk hr
  obtain ⟨d,hd⟩ := hq
  obtain ⟨f,hf⟩ := hs
  have hh : v*((t-l*s)*k-e*v*g) = q*(e*l*d*r - l*k*f) := by
    linear_combination hz + e*l*r*hd - l*k*hf
  exact ⟨w*(e*l*d*r - l*k*f) + c*((t-l*s)*k-e*v*g), by
    linear_combination w*hh - ((t-l*s)*k-e*v*g)*hv⟩

end Integral

section Weight
open Finset
noncomputable section

theorem amgm3 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27*x*y*z ≤ (x+y+z)^3 := by
  have p := mul_nonneg (sq_nonneg (x+y-2*z))
    (show 0 ≤ 4*x+4*y+z by linarith)
  have q := mul_nonneg hz (sq_nonneg (x-y))
  linarith only [show 4*((x+y+z)^3-27*x*y*z) =
      (x+y-2*z)^2*(4*x+4*y+z)+27*z*(x-y)^2 by ring, p,q]

theorem budget (T v Y : ℝ) (hv : v ≤ T) (hY : Y ≤ 3) (hy : 1 < Y) :
    (Y-1-(T-v))/(Y-1) ≤ max 0 (2+v-T)/2 := by
  apply (div_le_iff₀ (by linarith : 0 < Y-1)).2
  have hm := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (2+v-T))
    (sub_nonneg.mpr hy.le)
  nlinarith only [hm, mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hY)]

def first (T r : ℝ) := 4*r*max 0 (2+r-T)/(2+r)^2
def middle (T x y : ℝ) := 27*x*y*max 0 (2+(x+y)-T)/(2+(x+y))^3
def lastCoef (T x : ℝ) := 54*x*max 0 (2+x-T)/(5+x)^3

theorem first_le (T r : ℝ) (hT : 0 < T) (hr : 0 ≤ r) :
    first T r ≤ r/T := by
  unfold first
  rw [div_le_div_iff₀ (by positivity) hT]
  rcases le_total 0 (2+r-T) with ha | ha
  · rw [max_eq_right ha]
    nlinarith only [mul_nonneg hr (sq_nonneg (2+r-2*T))]
  · rw [max_eq_left ha, mul_zero, zero_mul]
    positivity

theorem middle_le (T x y : ℝ) (hT : 0 < T) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    middle T x y ≤ 4*x*y/T^2 := by
  unfold middle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 (2+(x+y)-T) with ha | ha
  · rw [max_eq_right ha]
    have h := amgm3 (T/2) (T/2) (2+(x+y)-T) (by positivity) (by positivity) ha
    rw [show T/2+T/2+(2+(x+y)-T)=2+(x+y) by ring] at h
    nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hx hy)]
  · rw [max_eq_left ha, mul_zero, zero_mul]
    positivity

theorem last_le (T x W : ℝ) (hT : 0 < T) (hx : 0 ≤ x)
    (hw : 0 ≤ W) (hW : W ≤ 3-T) :
    lastCoef T x*W ≤ x/T := by
  unfold lastCoef
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hT]
  rcases le_total 0 (2+x-T) with ha | ha
  · rw [max_eq_right ha]
    have h := amgm3 (2*T) (3-T) (2+x-T) (by positivity) (by linarith) ha
    rw [show 2*T+(3-T)+(2+x-T)=5+x by ring] at h
    have hh := mul_le_mul_of_nonneg_left hW
      (show 0 ≤ 54*x*(2+x-T)*T by positivity)
    nlinarith only [hh, mul_le_mul_of_nonneg_left h hx]
  · rw [max_eq_left ha, mul_zero, zero_mul, zero_mul]
    positivity

/-- Coverage after enlarging each positive sum to the complete rectangle.
The four heavy intervals supply A,B,C,D, and W bounds the eligible light mass. -/
theorem coverage {ι : Type*} (t : ι → ℝ) (A B C D : Finset ι) (T W : ℝ)
    (ht : ∀ i, 0 ≤ t i) (hT : 0 < T) (hw : 0 ≤ W) (hW : W ≤ 3-T)
    (h : A.sum t + (B.sum t + C.sum t) + D.sum t ≤ T) :
    (∑ i ∈ A, first T (t i)) +
      (∑ i ∈ B, ∑ j ∈ C, middle T (t i) (t j)) +
      (∑ i ∈ D, lastCoef T (t i)*W) ≤ 1 := by
  have ha : (∑ i ∈ A, first T (t i)) ≤ A.sum t / T := by
    rw [div_eq_mul_inv, Finset.sum_mul]; simp only [← div_eq_mul_inv]
    exact Finset.sum_le_sum (fun i _ => first_le T (t i) hT (ht i))
  have hd : (∑ i ∈ D, lastCoef T (t i)*W) ≤ D.sum t / T := by
    rw [div_eq_mul_inv, Finset.sum_mul]; simp only [← div_eq_mul_inv]
    exact Finset.sum_le_sum (fun i _ => last_le T (t i) W hT (ht i) hw hW)
  have hc : (∑ i ∈ B, ∑ j ∈ C, middle T (t i) (t j)) ≤
      (B.sum t + C.sum t) / T := by
    have hsum : ∀ E : Finset ι, 0 ≤ E.sum t :=
      fun E => Finset.sum_nonneg (fun i _ => ht i)
    calc
      _ ≤ ∑ i ∈ B, ∑ j ∈ C, 4*t i*t j/T^2 := by
          exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
            (fun j _ => middle_le T (t i) (t j) hT (ht i) (ht j)))
      _ = 4*B.sum t*C.sum t/T^2 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ _ := by
          have hb : B.sum t + C.sum t ≤ T := by linarith [hsum A,hsum D]
          have hp := mul_le_mul_of_nonneg_left hb (add_nonneg (hsum B) (hsum C))
          rw [div_le_div_iff₀ (by positivity) hT]
          have hs : 4*B.sum t*C.sum t ≤ (B.sum t+C.sum t)*T :=
            by nlinarith only [hp, sq_nonneg (B.sum t-C.sum t)]
          nlinarith only [mul_le_mul_of_nonneg_right hs hT.le]
  refine le_trans (add_le_add (add_le_add ha hc) hd) ?_
  rw [← add_div, ← add_div, div_le_iff₀ hT, one_mul]
  exact h

theorem integral_bounds :
    let a : ℝ := 3/4
    let b : ℝ := 24/31
    let d : ℝ := 4/5
    let m := (a+b+d)/3
    let length := m-64/100-(d-78/100)^3/(3*(d-a)*(d-b))
    m < 31/40 ∧ length = 20563/155000 ∧ 132/1000 < length ∧
    149/100 < 8/(111/40:ℝ)^2 + (54*11/100)/(111/40)^3 +
        (54*22/1000)/(14/5)^3 + (108/5)/(113/20)^3 := by
  norm_num

theorem density (c p : ℝ) (hc : c < 149/744000)
    (h : 149/372000 ≤ 2*c*(1-p)+p) :
    (149/372000-2*c)/(1-2*c) ≤ p := by
  rw [div_le_iff₀ (by linarith : 0 < 1-2*c)]
  linarith

theorem numerical_density :
    (149/372000-2*(1/5000:ℝ))/(1-2*(1/5000)) = 1/1859256 := by norm_num

end
end Weight

section Levels
variable {R : Type*} [CommRing R]

theorem annihilator (B j b r : R) (h1 : b*(j^2*r)=0) (h2 : b*(j*(r*B-1))=0) :
    b*j^2=0 := by
  linear_combination B*h1 - j*h2

theorem clear_level (B j x y r : R) :
    j^2*r*x*y+j*(r*B-1)*(x+y)+(r*B^2-2*B) =
      r*(B+j*x)*(B+j*y) - (B+j*x) - (B+j*y) := by
  ring

theorem factor (A C D x y : R) (h : A*x*y + C*(x+y)+D=0) :
    (A*x+C)*(A*y+C)=C^2-A*D := by
  linear_combination A*h

theorem factor_ne_zero (B j b x y r : R)
    (hx : IsUnit (B+j*x)) (hj : b*j^2 ≠ 0)
    (h : r*(B+j*x)*(B+j*y)=(B+j*x)+(B+j*y)) :
    b*(j^2*r)*x+b*(j*(r*B-1)) ≠ 0 := by
  intro ha
  have hh : b*j*(B+j*x) = 0 := by
    linear_combination (B+j*y)*ha - b*j*h
  have hz : b*j=0 := hx.mul_left_eq_zero.mp hh
  apply hj
  rw [sq, ← mul_assoc, hz, zero_mul]

theorem exchange (x y p j a B l ix iy ip : R) (h : x-y = p*j)
    (hx : ix*(B+l*x)=1) (hy : iy*(B+l*y)=1) (hp : ip*p=1) :
    a*ip*ix-a*ip*iy = -a*l*j*ix*iy := by
  linear_combination -a*ip*ix*hy + a*ip*iy*hx - a*ip*l*ix*iy*h - a*l*j*ix*iy*hp

end Levels

theorem linear_level (d u r l k a b f g m : ℤ)
    (hd : d ≠ 0) (hA : d*u*l=d*r*k) (hBez : u*a+r*b=1)
    (h : l*f*g - (f+g) = d*r*m) :
    r ∣ l ∧ r ∣ f+g := by
  have h0 : u*l=r*k := by
    apply mul_left_cancel₀ hd
    linear_combination hA
  have h1 : l=r*(a*k+b*l) := by
    linear_combination a*h0 - l*hBez
  refine ⟨⟨_,h1⟩, ⟨(a*k+b*l)*f*g - d*m, ?_⟩⟩
  linear_combination f*g*h1 - h

theorem triangular_band (r s u : ℝ) (hu : u=r+s-1) :
    (0<u ∧ u<(r/3-s)/2 ∧ u<(4*s-r)/16) ↔
      (0<u ∧ u<1/93 ∧ (1+17*u)/5<s ∧ s<(1-5*u)/4) := by
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨ha,by linarith, by linarith, by linarith⟩
  · rintro ⟨ha,_,hb,hc⟩
    exact ⟨ha,by linarith, by linarith⟩

end Cubics

end
