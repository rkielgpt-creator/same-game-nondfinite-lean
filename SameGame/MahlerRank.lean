module

public import SameGame.MahlerMask
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

/-! # Rank of the localized constraints modulo p

At one residue r, the surviving rows evaluate to a nonzero vector
polynomial times the monomials 1, t, …, t^(l-1). The degree bound makes
evaluation on the prime field injective on the resulting products.
-/

namespace SameGame.Arithmetic.Mahler
open Polynomial Finset
noncomputable section

variable {p k D d l : ℕ}

private theorem separate (hp : p.Prime) (hsize : d+l ≤ p) (P : ℤ[X])
    (hd : P.natDegree ≤ d) (hn : P.map (Int.castRingHom (ZMod p)) ≠ 0)
    (c : Fin l → ZMod p)
    (he : ∀ t : ℕ, ∑ u : Fin l, c u * (((P.eval (t:ℤ) : ℤ) : ZMod p) * (t:ZMod p)^u.val) = 0)
    (v : Fin l) : c v = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  let Q := P.map (Int.castRingHom (ZMod p))
  let A : (ZMod p)[X] := ∑ u : Fin l, C (c u) * X^u.val
  have bound : A.natDegree ≤ l-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hdQ : Q.natDegree ≤ d := natDegree_map_le.trans hd
  have zero (t : ℕ) : (Q * A).eval (t:ZMod p) = 0 := by
    have e : Q.eval (t:ZMod p) = ((P.eval (t:ℤ) : ℤ) : ZMod p) := by
      simp [Q,eval₂_eq_eval_map]
    rw [eval_mul,e]
    simp only [A,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_sum]
    exact (sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (he t)
  have qa : Q * A = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id (α := ZMod p))
    · intro x
      simpa using zero x.val
    · rw [ZMod.card]
      have hv := v.isLt
      exact natDegree_mul_le.trans_lt (by omega)
  have ha : A = 0 := (mul_eq_zero.mp qa).resolve_left hn
  have hv := congrArg (fun B : (ZMod p)[X] => B.coeff v.val) ha
  simpa only [A,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,sum_ite_eq,mem_univ,if_true,
    coeff_zero] using hv

private theorem independent_aux (L : Fin p × Fin l → Fin k → Fin D → ℤ)
    (c : Fin p × Fin l → ZMod p)
    (hc : ∑ j, c j • (fun a : Fin k × Fin D => (L j a.1 a.2 : ZMod p)) = 0)
    (i : Fin k) (n : ℕ) :
    ∑ j, c j * (evaluate (L j i) n : ZMod p) = 0 := by
  simp only [evaluate,Int.cast_sum,Int.cast_mul,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  have hb := congrFun hc (i,b)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hb
  simp only [← mul_assoc,← sum_mul,hb,zero_mul]

theorem independent (hp : p.Prime) (hsize : d+l ≤ p) (R : Fin p → Fin k → ℤ[X])
    (hdeg : ∀ r i, (R r i).natDegree ≤ d)
    (hnz : ∀ r, ∃ i, (R r i).map (Int.castRingHom (ZMod p)) ≠ 0)
    (L : Fin p × Fin l → Fin k → Fin D → ℤ)
    (spec : ∀ j i (r : Fin p) (t : ℕ), (evaluate (L j i) (p*t+r.val) : ZMod p) =
      if r = j.1 then (((R r i).eval (t:ℤ) : ℤ) : ZMod p) * (t:ZMod p)^j.2.val else 0) :
    LinearIndependent (ZMod p)
      (fun j (a : Fin k × Fin D) => (L j a.1 a.2 : ZMod p)) := by
  rw [Fintype.linearIndependent_iff]
  rintro c hc ⟨r,v⟩
  obtain ⟨i,hi⟩ := hnz r
  refine separate hp hsize _ (hdeg r i) hi (fun u => c (r,u)) ?_ v
  intro t
  have h := independent_aux L c hc i (p*t+r.val)
  rw [Fintype.sum_prod_type, sum_eq_single r] at h
  · simpa only [spec,if_true] using h
  · intro a _ ha
    exact sum_eq_zero fun u _ => by rw [spec,if_neg (Ne.symm ha),mul_zero]
  · simp

end
end SameGame.Arithmetic.Mahler
