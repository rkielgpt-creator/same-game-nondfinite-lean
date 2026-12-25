module

public import SameGame.Endpoint
public import SameGame.Block
public import SameGame.Recurrence
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Choose

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace SameGame.Arithmetic
open Polynomial Matrix

abbrev Sq (k : ℕ) (R : Type) := Matrix (Fin k) (Fin k) R

def window (a : ℕ → ℕ) (k m : ℕ) (i : Fin k) : ℤ := a (m+i.val)

namespace Companion

/-- Rotate the rows so that the first k entries shift and the last is
determined by the recurrence. -/
def mat (k : ℕ) {R : Type} [CommRing R] (q : ℕ → R) : Sq (k+1) R :=
  (((q (k+1) • (1 : Sq (k+1) R)).updateRow 0
    (fun i => -q i.val)).submatrix (finRotate (k+1)) id)

def sign (k : ℕ) : ℤ := -(Equiv.Perm.sign (finRotate (k+1)) : ℤ)

theorem sign_ne (k : ℕ) : sign k ≠ 0 := neg_ne_zero.mpr (Units.ne_zero _)

theorem det_mat (k : ℕ) (q : ℕ → ℤ) :
    (mat k q).det = q (k+1)^k * (sign k * q 0) := by
  let M : Sq (k+1) ℤ := q (k+1) • 1
  let v := fun i : Fin (k+1) => -q i.val
  have hx : (M.updateRow 0 v).det = (v ᵥ* M.adjugate) 0 := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
      mulVec_transpose]
  unfold mat
  rw [det_permute]
  change _ * (M.updateRow 0 v).det = _
  rw [hx]
  simp only [M, adjugate_smul, adjugate_one, Fintype.card_fin, Nat.add_sub_cancel,
    vecMul, dotProduct, smul_apply, one_apply, Pi.smul_apply, smul_eq_mul, v, Fin.val_zero, sign]
  simp [Matrix.one_apply, mul_ite]
  ring

theorem map_mat (k : ℕ) {R S : Type} [CommRing R] [CommRing S] (q : ℕ → R)
    (f : R →+* S) : (mat k q).map f = mat k (fun i => f (q i)) := by
  ext i j
  simp only [mat, map_apply, submatrix_apply, updateRow_apply, smul_apply, smul_eq_mul,
    one_apply, id_eq]
  split_ifs <;> simp [Matrix.one_apply, apply_ite]
  by_cases h : i + 1 = j <;> simp [h]

theorem shift (k m : ℕ) {R : Type} [CommRing R] (q v : ℕ → R)
    (h : ∑ i ∈ Finset.range (k+2), q i * v (m+i) = 0) :
    mat k q *ᵥ (fun i => v (m+i.val)) = q (k+1) • (fun i : Fin (k+1) => v (m+1+i.val)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at h
    change ∑ x : Fin (k+1), mat k q (Fin.last k) x * v (m+x.val) =
      q (k+1) * v (m+1+k)
    simp only [mat, submatrix_apply, finRotate_last, updateRow_self, id_eq, neg_mul,
      Finset.sum_neg_distrib, show m+1+k = m+(k+1) from by omega]
    exact (neg_eq_iff_add_eq_zero.mpr h)
  · have hrot : finRotate (k+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    change ∑ x : Fin (k+1), mat k q j.castSucc x * v (m+x.val) =
      q (k+1) * v (m+1+j.val)
    simp [mat, hrot, updateRow_ne (Fin.succ_ne_zero j), Matrix.one_apply, mul_ite, ite_mul,
      show m+(j.val+1) = m+1+j.val from by omega]

end Companion
end SameGame.Arithmetic
