module

public import CubicDivisors.SmallPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fixed arithmetic data for a sum over two free variables -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

def factors (n d : ℕ) : ℕ × ℕ := if hn : 0 < n then
  Classical.choose (show ∃ r : ℕ × ℕ, Split n d r.1 r.2 by
    obtain ⟨b,p,hb⟩ := exists_split hn d
    exact ⟨(b,p),hb⟩) else (0,1)

theorem factors_spec {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Split n d (factors n d).1 (factors n d).2 := by
  unfold factors
  rw [dite_eq_left hn]
  exact Classical.choose_spec (p := fun r : ℕ × ℕ => Split n d r.1 r.2) _

/-- All the parameters fixed before summing in the variables `t` and `p`. -/
structure Frame where
  B : ℤ
  C : ℤ
  D : ℤ
  a : ℤ
  h : ℤ
  u : ℤ
  v : ℤ
  l : ℤ
  g : ℤ
  e : ℤ
  b : ℕ
  deriving DecidableEq

namespace Frame

variable (f : Frame)

def core := idx f.B f.C f.D f.u f.v
def Q := idx f.B f.C f.D (f.l*f.u) (f.l*f.v)
def W (t : ℤ) := cramerW f.B f.C f.D (f.l*f.u) (f.l*f.v) t
def norm (t : ℤ) := normA f.B f.C f.D (f.l*f.u) (f.l*f.v) t
def B₀ := 6*f.a.natAbs*f.g.natAbs*f.h.natAbs
def base := f.B₀*f.Q.natAbs
def Q₀ := (factors f.core.natAbs f.B₀).1
def q := (factors f.core.natAbs f.B₀).2
def Fq := f.a*f.e*f.l^2*f.core
def V := f.a.natAbs*f.e.natAbs*f.l.natAbs^2*f.Q₀*f.b
def N := f.q*f.V
def V₁ := (factors f.V f.q).1
def V₀ := (factors f.V f.q).2
def star := f.q*f.V₁
def signFreq := f.Fq.sign*f.h
def num := f.signFreq * (f.e*f.v*f.g)
def shift := f.l * Rep.centre f.B f.C f.u f.v f.q
def coeff := longNum f.q f.V₁ f.V₀ f.num
def offset (t K : ℤ) := remNum f.q f.V₁ f.V₀ f.num (t-f.shift) K

theorem q_split (hc : f.core ≠ 0) : Split f.core.natAbs f.B₀ f.Q₀ f.q :=
  factors_spec (Int.natAbs_pos.mpr hc) _

theorem V_split (hV : 0 < f.V) : Split f.V f.q f.V₁ f.V₀ := factors_spec hV _

theorem scale : f.Q = f.l^3 * f.core := scale_idx ..

theorem signed : f.Fq*f.l = f.e*(f.a*f.Q) := by
  rw [Fq,scale]
  ring

theorem size (hc : f.core ≠ 0) : f.N = f.Fq.natAbs * f.b := by
  unfold Fq
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul,(f.q_split hc).product,N,V]
  ring

theorem q_dvd (hc : f.core ≠ 0) : (f.q:ℤ) ∣ f.core := by
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,(f.q_split hc).product]
  exact dvd_mul_left ..

end Frame

def Rep.frame {B C D M x H} (r : Rep B C D M x H) (a h : ℤ) (b : ℕ) : Frame :=
  ⟨B,C,D,a,h,r.u,r.v,r.l,r.g,r.e,b⟩

end Lattice

end
end
end Cubics
