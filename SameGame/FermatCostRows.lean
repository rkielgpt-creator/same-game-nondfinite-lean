module

public import SameGame.DetBudget
public import SameGame.DegreeRank
public import SameGame.RationalRoots

@[expose] public section

/-!
# Row families for the differential-degree determinant

Each polynomial recurrence of degree less than d holding modulo p^s
gives one row in the coefficient basis 1, n, ..., n^(d-1). Translating
the recurrence gives many rows. Their first nonzero blocks modulo p
have distinct indices, which proves independence.
-/

namespace SameGame.FermatRows
open Polynomial Finset Arithmetic Matrix
noncomputable section

variable {p s h d D N m c : ℕ} {a : ℕ → ℤ}

def blockMatrix (a : ℕ → ℤ) (D d c : ℕ) : Matrix (Fin D × Fin d) (Fin (c*D)) ℤ :=
  Matrix.of fun w n => (n.val:ℤ)^w.2.val * a (n.val+w.1.val)

private def transPoly (B : Fin h → Polynomial ℤ) (r j : ℕ) : Polynomial ℤ :=
  if r ≤ j then
    if hl : j-r < h then (B ⟨j-r,hl⟩).comp (X+C (r:ℤ)) else 0
  else 0

private def transRow (B : Fin h → Polynomial ℤ) (r : ℕ) (w : Fin D × Fin d) : ℤ :=
  (transPoly B r w.1.val).coeff w.2.val

private theorem transPoly_degree {B : Fin h → Polynomial ℤ} (hd : 0 < d)
    (hdeg : ∀ j, (B j).natDegree < d) (r j : ℕ) :
    (transPoly B r j).natDegree < d := by
  unfold transPoly
  split
  · split
    · rw [natDegree_comp, natDegree_X_add_C, mul_one]
      exact hdeg _
    · simpa using hd
  · simpa using hd

private theorem transPoly_active (B : Fin h → Polynomial ℤ) (r : ℕ) (j : Fin h) :
    transPoly B r (r+j.val) = (B j).comp (X+C (r:ℤ)) := by
  simp [transPoly, j.isLt]

private theorem rowEval {B : Fin h → Polynomial ℤ} (hd : 0 < d)
    (hdeg : ∀ j, (B j).natDegree < d) {r : ℕ} (hr : r+h ≤ D)
    (n : Fin (c*D)) :
    (transRow B r ᵥ* blockMatrix a D d c) n =
      ∑ j, (B j).eval ((n.val+r:ℕ):ℤ) * a (n.val+r+j.val) := by
  change (∑ w : Fin D × Fin d, (transPoly B r w.1.val).coeff w.2.val *
    ((n.val:ℤ)^w.2.val * a (n.val+w.1.val))) = _
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin D, (transPoly B r i.val).eval (n.val:ℤ) * a (n.val+i.val) := by
      apply sum_congr rfl
      intro i _
      rw [eval_eq_sum_range' (transPoly_degree hd hdeg r i.val), ← Fin.sum_univ_eq_sum_range]
      simp only [sum_mul, mul_assoc]
    _ = _ := by
      let e : Fin h → Fin D := fun j => ⟨r+j.val,by omega⟩
      have inj : Function.Injective e := by
        intro i j hij
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))
      symm
      apply Fintype.sum_of_injective e inj
      · intro i hi
        have hz : transPoly B r i.val = 0 := by
          unfold transPoly
          split
          · split
            · next hr' hl =>
                exact False.elim (hi ⟨⟨i.val-r,hl⟩,Fin.ext (Nat.add_sub_of_le hr')⟩)
            · rfl
          · rfl
        simp [hz]
      intro j
      dsimp [e]
      rw [transPoly_active,eval_comp]
      simp [Nat.add_assoc]

private theorem coeff_some {q : Polynomial ℤ} (hq : q.natDegree < d)
    (hne : q.map (Int.castRingHom (ZMod p)) ≠ 0) :
    ∃ i : Fin d, (q.coeff i.val : ZMod p) ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  push_neg at hn
  apply hne
  ext i
  rw [coeff_map, coeff_zero]
  by_cases hi : i < d
  · exact hn ⟨i,hi⟩
  rw [coeff_eq_zero_of_natDegree_lt (hq.trans_le (le_of_not_gt hi)), map_zero]

private theorem independent_trans {B : Fin h → Polynomial ℤ} [Fact p.Prime]
    (hd : 0 < d) (hdeg : ∀ j, (B j).natDegree < d)
    (hnz : ∃ j, (B j).map (Int.castRingHom (ZMod p)) ≠ 0) (len : N+m+h ≤ D) :
    LinearIndependent (ZMod p) (fun i : Fin m => fun j : Fin D × Fin d =>
      (transRow B (N+i.val) j : ZMod p)) := by
  classical
  let f := Int.castRingHom (ZMod p)
  let S := univ.filter fun j => (B j).map f ≠ 0
  have hs : S.Nonempty := by simpa only [S,filter_nonempty_iff,mem_univ,true_and] using hnz
  obtain ⟨j,hj,least⟩ := exists_min_image S Fin.val hs
  have hj' : (B j).map f ≠ 0 := (mem_filter.mp hj).2
  refine Fintype.linearIndependent_iff.mpr ?_
  intro u hu k
  by_contra hk
  let T := univ.filter fun i => u i ≠ 0
  obtain ⟨i,hi,imin⟩ := exists_min_image T Fin.val ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  let z : Fin D := ⟨N+i.val+j.val,by omega⟩
  have nz : (transPoly B (N+i.val) z.val).map f ≠ 0 := by
    dsimp [z]
    rw [transPoly_active, map_comp, Polynomial.map_add, map_X, map_C]
    exact comp_X_add_C_ne_zero_iff.mpr hj'
  obtain ⟨t,ht⟩ := coeff_some (transPoly_degree hd hdeg _ _) nz
  have hsum := congrFun hu (z,t)
  rw [Finset.sum_apply, sum_eq_single i, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
  · exact (mul_ne_zero (mem_filter.mp hi).2 ht) hsum
  · intro i' _ ine
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hi' : u i' = 0
    · rw [hi',zero_mul]
    have ilt : i.val < i'.val :=
      lt_of_le_of_ne (imin i' (mem_filter.mpr ⟨mem_univ _,hi'⟩)) (mt Fin.ext ine.symm)
    have off : (transPoly B (N+i'.val) z.val).map f = 0 := by
      unfold transPoly
      split
      · split
        · next hlow hl =>
            let j' : Fin h := ⟨z.val - (N+i'.val), hl⟩
            have hzero : (B j').map f = 0 := by
              by_contra hn
              have := least j' (mem_filter.mpr ⟨mem_univ _,hn⟩)
              change j.val ≤ N+i.val+j.val-(N+i'.val) at this
              change N+i'.val ≤ N+i.val+j.val at hlow
              omega
            rw [map_comp,hzero,zero_comp]
        · rw [Polynomial.map_zero]
      · rw [Polynomial.map_zero]
    have hco := congrArg (fun q => Polynomial.coeff q t.val) off
    rw [coeff_map, coeff_zero] at hco
    exact mul_eq_zero_of_right _ hco
  · simp

theorem height {H : ℕ} (hg : ∀ n, (a n).natAbs ≤ H^(n+1)) (hd : 0 < d)
    (w : Fin D × Fin d) (n : Fin (c*D)) :
    ((blockMatrix a D d c) w n).natAbs ≤ 2^((c+H*(c+1)) * Fintype.card (Fin D × Fin d)) := by
  rw [blockMatrix, Matrix.of_apply, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hn : n.val + w.1.val + 1 ≤ (c+1)*D*d := by
    rw [add_mul, one_mul]
    exact le_trans (show n.val + w.1.val + 1 ≤ c*D+D by omega) (Nat.le_mul_of_pos_right _ hd)
  calc
    _ ≤ (2^n.val)^w.2.val * (2^H)^(n.val + w.1.val + 1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
        ((hg _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ ≤ 2^(c*D*d + H*((c+1)*D*d)) := by
      rw [← pow_mul,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add
        (Nat.mul_le_mul n.isLt.le w.2.isLt.le) (Nat.mul_le_mul_left H hn))
    _ = _ := by congr 1; ring

theorem cost_of_short {K : ℕ} {B : Fin h → Polynomial ℤ}
    [Fact p.Prime] (hd : 0 < d)
    (hdeg : ∀ j, (B j).natDegree < d)
    (hnz : ∃ j, (B j).map (Int.castRingHom (ZMod p)) ≠ 0)
    (hvan : ∀ n ≥ N, (p:ℤ)^s ∣ ∑ j, (B j).eval (n:ℤ) * a (n+j.val))
    (len : N+m+h ≤ D) (many : D*d ≤ K*m) (deep : D*d ≤ K*p*s) :
    DetBudget.Cost (blockMatrix a D d c) K p := by
  refine ⟨Fin m,inferInstance,s,?_,?_,fun i => transRow B (N+i.val),
    independent_trans hd hdeg hnz len,?_⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin] using many
  · simpa only [Fintype.card_prod,Fintype.card_fin] using deep
  intro i n
  rw [rowEval hd hdeg (show N+i.val+h ≤ D by omega)]
  exact hvan _ (by omega)

end
end SameGame.FermatRows
