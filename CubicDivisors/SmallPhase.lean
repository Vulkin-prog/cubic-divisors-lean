module

public import CubicDivisors.TwoCharacters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single short character obtained by subtracting the long phase -/

namespace Cubics
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Lattice

variable {x y z a b A D T K h k U : ℤ} {m n p q V w v : ℕ}

/-- `V=w*v`, with `w` supported on `q` and `v` coprime to `q`.
`A` already contains the numerator, the frequency, and the sign. -/
def longNum (q w v : ℕ) (A : ℤ) := A * invAt (q*w) v

def remNum (q w v : ℕ) (A D K : ℤ) :=
  (K-v*(longNum q w v A * invAt (q*w) D)) / q

theorem long_coprime (hw : On w q) (hv : v.Coprime q) (ha : IsCoprime A (q:ℤ)) :
    IsCoprime (longNum q w v A) ((q*w:ℕ):ℤ) :=
  (lift_unit hw ha).mul_left (Int.isCoprime_gcdA
    (Nat.isCoprime_iff_coprime.mpr (hv.mul_right (hw.coprime hv))))

theorem rem_exact (hw : On w q) (hv : v.Coprime q) (hD : IsCoprime D (q:ℤ))
    (hk : D*K ≡ A [ZMOD (q:ℤ)]) :
    K = (q:ℤ)*remNum q w v A D K + v*(longNum q w v A * invAt (q*w) D) := by
  have hd : (q:ℤ) ∣ ((q*w:ℕ):ℤ) := by simp
  have hi := (inv_eq (lift_unit hw hD)).of_dvd hd
  have hj := (inv_eq (Nat.isCoprime_iff_coprime.mpr
    (hv.mul_right (hw.coprime hv)))).of_dvd hd
  have hc : (v:ℤ)*(longNum q w v A * invAt (q*w) D) ≡ K [ZMOD (q:ℤ)] := by
    calc
      _ = (v*invAt (q*w) v) * (A * invAt (q*w) D) := by unfold longNum;ring
      _ ≡ 1 * ((D*K)*invAt (q*w) D) [ZMOD (q:ℤ)] :=
        hj.mul (hk.symm.mul_right _)
      _ = K*(D*invAt (q*w) D) := by ring
      _ ≡ K [ZMOD (q:ℤ)] := by simpa using hi.mul_left K
  unfold remNum
  rw [Int.mul_ediv_cancel' hc.dvd,sub_add_cancel]

theorem inv_prod {x y : ZMod n} (hx : IsUnit x) (hy : IsUnit y) :
    y⁻¹*x⁻¹ = (x*y)⁻¹ := by
  apply (hx.mul hy).mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ (hx.mul hy),← mul_assoc,mul_assoc x y,
    ZMod.mul_inv_of_unit _ hy,mul_one,ZMod.mul_inv_of_unit _ hx]

theorem ec_small [NeZero V] (hd : V ∣ n) (hp : p.Coprime n) (x : ℤ) :
    ec V (x * invAt n p) = ZMod.stdAddChar ((x:ZMod V)*(p:ZMod V)⁻¹) := by
  rw [ec_std,Int.cast_mul,inv_reduce hd (Nat.isCoprime_iff_coprime.mpr hp),Int.cast_natCast]

theorem ec_long [NeZero m] (hd : m ∣ n) (hp : p.Coprime n)
    (hu : IsCoprime D (m:ℤ)) (a : ℤ) :
    ec m (a * invAt m D * invAt n p) =
      ZMod.stdAddChar ((a:ZMod m)*((p:ZMod m) * (D:ZMod m))⁻¹) := by
  rw [ec_small hd hp,Int.cast_mul,inv_cast hu,mul_assoc,
    inv_prod ((ZMod.isUnit_iff_coprime ..).mpr (hp.of_dvd_right hd)) (unit_cast hu)]

/-- No auxiliary lift variable is needed. The first factor can be assigned
to the row indexed by `p mod V` and the second is the prescribed long pole. -/
theorem short_long [NeZero V] [NeZero (q*w)]
    (hV : Split V q w v) (hp : p.Coprime (q*V))
    (hD : IsCoprime D (q:ℤ)) (hk : D*K ≡ A [ZMOD (q:ℤ)]) :
    ec (q*V) (K * invAt (q*V) p) =
      ZMod.stdAddChar ((remNum q w v A D K : ZMod V)*(p:ZMod V)⁻¹) *
      ZMod.stdAddChar ((longNum q w v A : ZMod (q*w)) *
        ((p:ZMod (q*w)) * (D:ZMod (q*w)))⁻¹) := by
  have he : q*V = v*(q*w) := by rw [hV.product];ring
  have hv : 0 < v := Nat.pos_of_ne_zero (right_ne_zero_of_mul
    (show w*v ≠ 0 by rw [← hV.product];exact NeZero.ne V))
  have hq : 0 < q := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (q*w)))
  have hd : q*w ∣ q*V := he.symm ▸ dvd_mul_left _ v
  conv_lhs => arg 2; lhs; rw [rem_exact hV.onPart hV.rest hD hk]
  rw [add_mul,ec_add,mul_assoc (q:ℤ),mul_assoc (v:ℤ),ec_pull hq,
    ec_small (dvd_mul_left _ _) hp]
  congr 1
  conv_lhs => arg 1; rw [he]
  rw [ec_pull hv]
  exact ec_long hd hp (lift_unit hV.onPart hD) _

theorem three_phases [NeZero V] [NeZero (q*w)]
    (hV : Split V q w v) (hp : p.Coprime (q*V)) (hp₀ : 0 < p)
    (hD : IsCoprime D (q:ℤ)) (hk : D*K ≡ A [ZMOD (q:ℤ)])
    (hK : k ≡ K [ZMOD ((q*V:ℕ):ℤ)]) (hx : k ≡ x [ZMOD (p:ℤ)]) :
    ec (q*V*p) k =
      ZMod.stdAddChar ((remNum q w v A D K : ZMod V)*(p:ZMod V)⁻¹) *
      ZMod.stdAddChar ((longNum q w v A : ZMod (q*w)) *
        ((p:ZMod (q*w)) * (D:ZMod (q*w)))⁻¹) * ec p (x*invAt p (q*V)) := by
  have hn := Nat.mul_pos
    (Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (q*w)))) (NeZero.pos V)
  rw [ec_split hn hp₀ hp.symm,ec_congr hn (hK.mul_right _),
    ec_congr hp₀ (hx.mul_right _),short_long hV hp hD hk,Nat.cast_mul]

end Lattice

end
end
end Cubics
