module

public import SameGame.MahlerExpansion
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Restriction to one residue class

For an integral polynomial P and m ≥ deg P + s use the rational polynomial

  (1 - (x-r)^(p-1))^m P((x-r)/p).

The first factor is a unit modulo p on the chosen residue class. Elsewhere
it supplies m powers of p, including enough to clear every denominator of P.
The complete polynomial is thus integer-valued with a short binomial
expansion. The same first factor is used in every coordinate of a row.
-/

namespace SameGame.Arithmetic.Mahler
open Polynomial
noncomputable section

variable {p m D s : ℕ}

def evaluate (v : Fin D → ℤ) (n : ℕ) : ℤ :=
  ∑ i, v i * (n.choose i.val : ℤ)

def weight (p m t : ℕ) : ℤ := (1 - ((p:ℤ) * t)^(p-1))^m

theorem weight_mod (hp : p.Prime) (m t : ℕ) :
    (weight p m t : ZMod p) = 1 := by
  have h : p - 1 ≠ 0 := by have := hp.two_le; omega
  simp [weight,h]

private def packed (p m r : ℕ) (P : ℤ[X]) : ℤ[X] :=
  (1 - (X - C (r:ℤ))^(p-1))^m * taylor (-(r:ℤ)) (P.scaleRoots (p:ℤ))

private theorem packed_deg (hp : p.Prime) (P : ℤ[X]) (hd : P.natDegree < m) (r : ℕ) :
    (packed p m r P).natDegree < p*m := by
  have one : (1 - (X - C (r:ℤ))^(p-1)).natDegree ≤ p-1 := by
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_one,natDegree_pow,natDegree_X_sub_C,mul_one]
    simp
  unfold packed
  refine lt_of_le_of_lt (natDegree_mul_le) ?_
  rw [natDegree_pow,natDegree_taylor,natDegree_scaleRoots]
  calc
    _ ≤ m * (p-1) + P.natDegree := Nat.add_le_add_right (Nat.mul_le_mul_left m one) _
    _ < m * (p-1) + m := Nat.add_lt_add_left hd _
    _ = p*m := by rw [← Nat.mul_succ,Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos,mul_comm]

private theorem packed_at (p m r t : ℕ) (P : ℤ[X]) :
    (packed p m r P).eval ((p*t+r:ℕ):ℤ) =
      (p:ℤ)^P.natDegree * (weight p m t * P.eval (t:ℤ)) := by
  have h : (P.scaleRoots (p:ℤ)).eval ((p:ℤ)*t) = (p:ℤ)^P.natDegree * P.eval (t:ℤ) :=
    scaleRoots_eval₂_mul (RingHom.id ℤ) _ _
  simp only [packed,eval_mul,eval_pow,eval_sub,eval_one,eval_X,eval_C,taylor_eval,
    Nat.cast_add,Nat.cast_mul,add_sub_cancel_right,add_neg_cancel_right,h,weight]
  ring

private theorem packed_away (hp : p.Prime) (m : ℕ) (r a : Fin p)
    (ha : a ≠ r) (t : ℕ) (P : ℤ[X]) :
    (p:ℤ)^m ∣ (packed p m r.val P).eval ((p*t+a.val:ℕ):ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have ne : ((a.val : ℕ) : ZMod p) - (r.val : ZMod p) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    apply ha
    apply Fin.ext
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt r.isLt]
      using congrArg ZMod.val he
  unfold packed
  rw [eval_mul,eval_pow]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow_of_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,eval_sub,eval_one,eval_pow,eval_sub,eval_X,eval_C]
  simp [ZMod.pow_card_sub_one_eq_one ne]

private theorem decompose (hp : p.Prime) (n : ℕ) :
    ∃ (a : Fin p) (t : ℕ), n = p*t + a.val :=
  ⟨⟨n%p,Nat.mod_lt _ hp.pos⟩,n/p,(Nat.div_add_mod n p).symm⟩

theorem component (hp : p.Prime) (hs : 0 < s) (hD : p*m ≤ D)
    (r : Fin p) (P : ℤ[X]) (hd : P.natDegree + s ≤ m) :
    ∃ v : Fin D → ℤ, (∀ t : ℕ, evaluate v (p*t+r.val) = weight p m t * P.eval (t:ℤ)) ∧
      ∀ (a : Fin p), a ≠ r → ∀ t : ℕ, (p:ℤ)^s ∣ evaluate v (p*t+a.val) := by
  let b := (p:ℤ)^P.natDegree
  have nz : b ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero)
  have dvd (n : ℕ) : b ∣ (packed p m r.val P).eval (n:ℤ) := by
    obtain ⟨a,t,rfl⟩ := decompose hp n
    by_cases he : a = r
    · subst a
      rw [packed_at]
      exact dvd_mul_right _ _
    · exact dvd_trans (pow_dvd_pow _ (show P.natDegree ≤ m by omega))
        (packed_away hp m r a he t P)
  obtain ⟨v,hv⟩ := expansion _ b ((packed_deg hp P (by omega) r.val).trans_le hD) dvd
  refine ⟨v,?_,?_⟩
  · intro t
    apply mul_left_cancel₀ nz
    exact (hv _).symm.trans (packed_at p m r.val t P)
  · intro a ha t
    have dv := dvd_trans (pow_dvd_pow (p:ℤ) hd) (packed_away hp m r a ha t P)
    rw [pow_add,hv] at dv
    exact (mul_dvd_mul_iff_left nz).mp dv

end
end SameGame.Arithmetic.Mahler
