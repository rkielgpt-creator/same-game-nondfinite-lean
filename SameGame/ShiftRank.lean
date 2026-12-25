module

public import SameGame.Optimal
public import SameGame.OperatorOrder
public import SameGame.Nonroot
public import SameGame.Signed
public import Mathlib.Tactic.Push

@[expose] public section

/-!
# A linear zero estimate from a minimal shift recurrence

Fix a companion system with polynomial denominators.  A row of polynomials of
degree ≤ D gives a scalar observable on this system.  Its successive shifts are
represented by semilinear iterates after clearing the step denominators.
Use the first k iterates to select independent rows, completing them with
coordinate rows.  The resulting determinant has degree O(D).  Its nonvanishing
at a single point lets us propagate zeros to *all* later indices, including
indices at which this determinant itself vanishes.  Only the original step
denominators must stay nonzero.
-/
namespace SameGame.ShiftRank
open Polynomial Matrix Arithmetic
open Arithmetic.Opt (Poly Mat shift row_update)

variable {a : ℕ → ℤ} {k : ℕ}

def Minimal (a : ℕ → ℤ) (k : ℕ) : Prop :=
  ∀ R : Fin k → Polynomial ℤ, (∃ N : ℕ, ∀ n ≥ N,
    ∑ j : Fin k, (R j).eval (n:ℤ) * a (n+j.val) = 0) → R = 0

noncomputable section

def step (P : Mat k) (r : Fin k → Poly) : Fin k → Poly :=
  (shift ∘ r) ᵥ* P

def orbit (P : Mat k) (r : Fin k → Poly) : ℕ → Fin k → Poly
  | 0 => r
  | j+1 => step P (orbit P r j)

variable (P : Mat k) (r : Fin k → Poly)

/-- A Cramer identity for polynomial rows translated by the step. -/
theorem step_cramer (V : Mat k) (i : Fin k) :
    shift V.det * (V.updateRow i (step P r)).det =
    ∑ j, shift (V.updateRow j r).det * (V.updateRow i (step P (V j))).det := by
  let U := V.map shift
  let u := shift ∘ r
  have h (j) : shift (V.updateRow j r).det = (u ᵥ* U.adjugate) j := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← row_update]
    congr 1
    ext a b
    simp only [map_apply, updateRow_apply, U, u, Function.comp_apply, apply_ite shift]
  have h' (j) : (V.updateRow i (step P (V j))).det = (U * (P * V.adjugate)) j i := by
    rw [row_update, step, vecMul_vecMul]
    rfl
  simp_rw [h, h']
  rw [RingHom.map_det, RingHom.mapMatrix_apply, row_update, step]
  change U.det * (u ᵥ* P ᵥ* V.adjugate) i =
    ((u ᵥ* U.adjugate) ᵥ* (U * (P * V.adjugate))) i
  rw [vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, adjugate_mul,
    Matrix.smul_mul, Matrix.one_mul]
  simp only [vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

def config (S : Finset (Fin k)) (V : Mat k) : Prop :=
  V.det ≠ 0 ∧ (∀ i ∈ S, ∃ j < S.card, V i = orbit P r j) ∧
    ∀ i ∉ S, V i = (1 : Mat k) i

theorem select :
    ∃ S : Finset (Fin k), ∃ V : Mat k, config P r S V ∧
      ∀ i ∉ S, ∀ j : ℕ, (V.updateRow i (orbit P r j)).det = 0 := by
  classical
  have start : ∃ s : ℕ, ∃ S : Finset (Fin k), ∃ V : Mat k,
      s + S.card = k ∧ config P r S V := by
    exact ⟨k, ∅, 1, by simp, by simp [config]⟩
  obtain ⟨S,V,hs,hV⟩ := Nat.find_spec start
  have small (i : Fin k) (hi : i ∉ S) (j : ℕ) (hj : j ≤ S.card) :
      (V.updateRow i (orbit P r j)).det = 0 := by
    by_contra hn
    have hc := Finset.card_insert_of_notMem hi
    have hd : (insert i S).card ≤ k := by
      simpa using (Finset.card_le_univ (insert i S))
    refine Nat.find_min start (show Nat.find start - 1 < Nat.find start by omega)
      ⟨insert i S, V.updateRow i (orbit P r j), by omega, hn, ?_, ?_⟩
    · intro b hb
      by_cases h : b = i
      · subst b
        exact ⟨j, by omega, updateRow_self⟩
      · obtain ⟨m,hm,em⟩ := hV.2.1 b ((Finset.mem_insert.mp hb).resolve_left h)
        exact ⟨m, by omega, by rw [updateRow_ne h, em]⟩
    · intro b hb
      simp only [Finset.mem_insert, not_or] at hb
      rw [updateRow_ne hb.1, hV.2.2 b hb.2]
  refine ⟨S,V,hV,?_⟩
  intro i hi j
  induction j generalizing i with
  | zero => exact small i hi 0 (Nat.zero_le _)
  | succ j ih =>
    have nz : shift V.det ≠ 0 := by
      change V.det.comp (X+1) ≠ 0
      rw [← C_1]
      exact comp_X_add_C_ne_zero_iff.mpr hV.1
    apply (mul_eq_zero.mp (show shift V.det * _ = 0 from ?_)).resolve_left nz
    rw [orbit, step_cramer]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b ∈ S
    · obtain ⟨m,hm,em⟩ := hV.2.1 b hb
      rw [em, ← orbit, small i hi _ hm, mul_zero]
    · rw [ih b hb, map_zero, zero_mul]

theorem orbit_degree {D E : ℕ} (hP : ∀ i j, (P i j).natDegree ≤ E)
    (hr : ∀ i, (r i).natDegree ≤ D) (j : ℕ) (i : Fin k) :
    (orbit P r j i).natDegree ≤ D + j * E := by
  induction j generalizing i with
  | zero => simpa [orbit] using hr i
  | succ j ih =>
    rw [orbit, step, vecMul, dotProduct]
    apply natDegree_sum_le_of_forall_le
    intro b _
    apply (natDegree_mul_le).trans
    change ((orbit P r j b).comp (X + 1)).natDegree + _ ≤ _
    rw [natDegree_comp, ← C_1, natDegree_X_add_C, mul_one, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add (ih b) (hP b i)

theorem config.degree {D E : ℕ} {V : Mat k} {S : Finset (Fin k)}
    (hP : ∀ i j, (P i j).natDegree ≤ E)
    (hr : ∀ i, (r i).natDegree ≤ D) (hv : config P r S V) :
    V.det.natDegree ≤ k * (D + k * E) := by
  have he (i j : Fin k) : (V i j).natDegree ≤ D + k * E := by
    by_cases h : i ∈ S
    · obtain ⟨m,hm,em⟩ := hv.2.1 i h
      have hk : S.card ≤ k := by simpa using Finset.card_le_univ S
      rw [em]
      exact (orbit_degree P r hP hr m j).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hm.le.trans hk)) D)
    · rw [hv.2.2 i h, Matrix.one_apply]
      split <;> simp
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast, zero_add]
  apply (natDegree_prod_le _ _).trans
  exact (Finset.sum_le_sum (fun i _ => he (σ i) i)).trans (by simp)

def obs (a : ℕ → ℤ) (r : Fin k → Poly) (n : ℕ) : ℤ :=
  ∑ j : Fin k, (r j).eval (n:ℤ) * a (n+j.val)

/-- Use a step with nonzero scalar denominator at x. -/
theorem step_zero {n : ℕ} {den : ℤ} (nz : den ≠ 0)
    (stepX : P.map (eval (n:ℤ)) *ᵥ (fun i => a (n+i.val)) =
      den • (fun i : Fin k => a (n+1+i.val))) :
    obs a (step P r) n = 0 ↔ obs a r (n+1) = 0 := by
  let ev := evalRingHom (n:ℤ)
  have tr : ev ∘ (shift ∘ r) = fun i => (r i).eval ((n+1:ℕ):ℤ) := by
    funext i
    change eval (n:ℤ) ((r i).comp (X+1)) = _
    simp [eval_comp]
  have h : obs a (step P r) n = den * obs a r (n+1) := by
    change (ev ∘ ((shift ∘ r) ᵥ* P)) ⬝ᵥ (fun i => a (n+i.val)) = _
    have f : ev ∘ ((shift ∘ r) ᵥ* P) = (ev ∘ (shift ∘ r)) ᵥ* P.map ev :=
      funext (fun i => RingHom.map_vecMul ev _ _ i)
    rw [f,tr, ← dotProduct_mulVec]
    change _ ⬝ᵥ P.map (eval (n:ℤ)) *ᵥ (fun i => a (n+i.val)) = _
    rw [stepX, dotProduct_smul]
    rfl
  rw [h, mul_eq_zero]
  exact or_iff_right nz

theorem eval_cramer (V : Mat k) (n : ℕ) :
    V.det.eval (n:ℤ) * obs a r n =
      ∑ i, (V.updateRow i r).det.eval (n:ℤ) * obs a (V i) n := by
  have h : (r ᵥ* V.adjugate) ᵥ* V = V.det • r := by
    rw [vecMul_vecMul, adjugate_mul]
    funext i
    simp [vecMul, dotProduct, Matrix.one_apply, mul_comm, mul_ite, ite_mul]
  have h' (j : Fin k) :
      V.det * r j = ∑ i, (V.updateRow i r).det * V i j := by
    simp_rw [row_update]
    exact congrFun h.symm j
  simp only [obs, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => (V.updateRow i r).det.eval (n:ℤ) *
        ((V i j).eval (n:ℤ) * a (n+j.val)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul, ← eval_mul, h' j, eval_finsetSum]

theorem orbit_zero {M : ℕ} {q : ℕ → ℤ} (nq : ∀ n ≥ M, q n ≠ 0)
    (st : ∀ n ≥ M, P.map (eval (n:ℤ)) *ᵥ (fun i => a (n+i.val)) =
      q n • (fun i : Fin k => a (n+1+i.val)))
    (n j : ℕ) (hn : M ≤ n) :
    obs a (orbit P r j) n = 0 ↔ obs a r (n+j) = 0 := by
  induction j generalizing n with
  | zero => simp [orbit]
  | succ j ih =>
    rw [orbit, step_zero _ _ (nq n hn) (st n hn), ih _ (by omega),
      show n+1+j = n+(j+1) by omega]

theorem propagate {M : ℕ} {q : ℕ → ℤ} (nq : ∀ n ≥ M, q n ≠ 0)
    (st : ∀ n ≥ M, P.map (eval (n:ℤ)) *ᵥ (fun i => a (n+i.val)) =
      q n • (fun i : Fin k => a (n+1+i.val)))
    {V : Mat k} {S : Finset (Fin k)} (hV : config P r S V)
    (hspan : ∀ i ∉ S, ∀ j : ℕ, (V.updateRow i (orbit P r j)).det = 0)
    {n : ℕ} (hn : M ≤ n) (hv : V.det.eval (n:ℤ) ≠ 0)
    (hz : ∀ m, n ≤ m → m < n + k → obs a r m = 0) :
    ∀ m ≥ n, obs a r m = 0 := by
  intro m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [← orbit_zero P r nq st n j hn]
  apply (mul_eq_zero.mp (show V.det.eval (n:ℤ) * _ = 0 from ?_)).resolve_left hv
  rw [eval_cramer]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · obtain ⟨b,hb,eb⟩ := hV.2.1 i hi
    have hc : S.card ≤ k := by simpa using Finset.card_le_univ S
    rw [eb, (orbit_zero P r nq st n b hn).mpr (hz _ (by omega) (by omega)), mul_zero]
  · rw [hspan i hi j, eval_zero, zero_mul]

/-- A linear-size test, uniform in the starting point and in the polynomial row. -/
theorem test (minimal : Minimal a k)
    {M : ℕ} {q : ℕ → ℤ} (nq : ∀ n ≥ M, q n ≠ 0)
    (st : ∀ n ≥ M, P.map (eval (n:ℤ)) *ᵥ (fun i => a (n+i.val)) =
      q n • (fun i : Fin k => a (n+1+i.val))) :
    ∃ C : ℕ, ∀ (B D : ℕ) (R : Fin k → Polynomial ℤ),
      (∀ i, (R i).natDegree ≤ D) →
      (∀ n : ℕ, B ≤ n → n < B + C*(D+1) →
        ∑ j : Fin k, (R j).eval (n:ℤ) * a (n+j.val) = 0) → R = 0 := by
  let E := Finset.univ.sup fun i => Finset.univ.sup fun j => (P i j).natDegree
  have hP : ∀ i j, (P i j).natDegree ≤ E := fun i j =>
    (Finset.le_sup (s := Finset.univ) (f := fun j => (P i j).natDegree)
      (Finset.mem_univ j)).trans
      (Finset.le_sup (s := Finset.univ)
        (f := fun i => Finset.univ.sup fun j => (P i j).natDegree) (Finset.mem_univ i))
  let C := M + k*(k*E) + k + 1
  refine ⟨C,fun B D R hr hz => ?_⟩
  obtain ⟨S,V,hV,hspan⟩ := select P R
  have hdeg := config.degree P R hP hr hV
  let len := k*(D+k*E) + 1
  obtain ⟨x,hx⟩ : ∃ x : Fin len, V.det.eval ((B+M+x.val:ℕ):ℤ) ≠ 0 := by
    by_contra! h
    refine hV.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero V.det
      (f := fun x : Fin len => ((B+M+x.val:ℕ):ℤ)) ?_ h ?_)
    · intro i j e
      simp only [Nat.cast_inj, Nat.add_left_cancel_iff, Fin.val_inj] at e
      exact e
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le hdeg
  have bound : M + len + k ≤ C*(D+1) := by
    have hc : k ≤ C := by unfold C; omega
    have := Nat.mul_le_mul_right D hc
    rw [Nat.mul_succ]
    unfold len
    rw [Nat.mul_add k D]
    unfold C at *
    omega
  apply minimal
  refine ⟨B+M+x.val,propagate P R nq st hV hspan (by omega) hx ?_⟩
  intro n hn h
  have := x.isLt
  exact hz _ (by omega) (by omega)

/-- Scalar version using a minimal shift recurrence. -/
theorem zero_estimate (minimal : Minimal a k) (q : ℕ → Polynomial ℤ)
    (N : ℕ) (lead : q k ≠ 0)
    (recA : ∀ n ≥ N, ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * a (n+i) = 0) :
    ∃ C : ℕ, ∀ (B D : ℕ) (R : Fin k → Polynomial ℤ),
      (∀ i, (R i).natDegree ≤ D) →
      (∀ n : ℕ, B ≤ n → n < B + C*(D+1) →
        ∑ j : Fin k, (R j).eval (n:ℤ) * a (n+j.val) = 0) → R = 0 := by
  cases k with
  | zero =>
    refine ⟨1,fun _ _ _ _ _ => ?_⟩
    funext i
    exact Fin.elim0 i
  | succ k =>
    obtain ⟨M,hm⟩ := eventual_nonroot lead
    refine test (Companion.mat k q) minimal (M := N+M) (q := fun n => (q (k+1)).eval (n:ℤ))
      (fun n h => hm n (by omega)) ?_
    intro n h
    rw [show eval (n:ℤ) = ⇑(evalRingHom (n:ℤ)) from rfl, Companion.map_mat]
    exact Companion.shift k n _ a (recA n (by omega))

theorem exists_minimal (hrec : Signed.Rec a) :
    ∃ (k : ℕ) (q : ℕ → Polynomial ℤ) (N : ℕ), Minimal a k ∧ q k ≠ 0 ∧
      ∀ n ≥ N, ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * a (n+i) = 0 := by
  classical
  unfold Signed.Rec at hrec
  let k := Nat.find hrec
  obtain ⟨q,lead,N,recA⟩ := Nat.find_spec hrec
  refine ⟨k,q,N,?_,lead,recA⟩
  rintro R ⟨B,hB⟩
  let p (i : ℕ) := if h : i < k then R ⟨i,h⟩ else 0
  have hp (j : Fin k) : p j.val = R j := dif_pos j.isLt
  let T := (Finset.range k).filter (fun i => p i ≠ 0)
  by_contra h
  have ne : T.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,by rw [hp]; exact hi⟩⟩
  let m := T.max' ne
  obtain ⟨hk,hm⟩ := Finset.mem_filter.mp (T.max'_mem ne)
  have hmk : m < k := Finset.mem_range.mp hk
  apply Nat.find_min hrec hmk
  refine ⟨p,hm,B,fun n hn => ?_⟩
  have full : ∑ i ∈ Finset.range k, (p i).eval (n:ℤ) * a (n+i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [hp] using hB n hn
  rw [← full]
  apply Finset.sum_subset (Finset.range_mono hmk)
  intro i hi him
  have hz : p i = 0 := by
    by_contra hne
    exact him (Finset.mem_range.mpr (Nat.lt_succ_of_le
      (T.le_max' i (Finset.mem_filter.mpr ⟨hi,hne⟩))))
  rw [hz,eval_zero,zero_mul]

/-- Clear all binomial polynomials at once with D!. -/
theorem choose_poly (D : ℕ) : ∃ b : Fin D → Polynomial ℤ,
    (∀ i, (b i).natDegree ≤ D - 1) ∧
    ∀ (i : Fin D) (n : ℕ), (b i).eval (n:ℤ) = (D.factorial:ℤ) * (n.choose i.val:ℤ) := by
  have hd (i : Fin D) : ∃ u : ℕ, D.factorial = i.val.factorial * u :=
    Nat.factorial_dvd_factorial i.isLt.le
  choose u hu using hd
  refine ⟨fun i => C (u i:ℤ) * Euler.Conversion.fall i.val, ?_, ?_⟩
  · intro i
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add, Euler.Conversion.degree]
    omega
  · intro i n
    rw [eval_mul, eval_C, Euler.Conversion.value, Nat.descFactorial_eq_factorial_mul_choose,
      hu i, Nat.cast_mul, Nat.cast_mul]
    ring

theorem choose_independent {D : ℕ} {v : Fin D → ℤ}
    (hv : ∀ n : ℕ, ∑ i : Fin D, v i * (n.choose i.val:ℤ) = 0) : v = 0 := by
  funext j
  suffices ∀ m : ℕ, ∀ i : Fin D, i.val = m → v i = 0 from this _ j rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i hi
    subst m
    have h := hv i.val
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro b _ hbi
      rcases lt_or_gt_of_ne (show b.val ≠ i.val from fun e => hbi (Fin.ext e)) with l|g
      · rw [ih _ l b rfl, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt g, Nat.cast_zero, mul_zero]
    · simp

/-- Full column rank for the matrix of binomial multiples of the shifts of a. -/
theorem rank (minimal : Minimal a k) (q : ℕ → Polynomial ℤ)
    (N : ℕ) (lead : q k ≠ 0)
    (recA : ∀ n ≥ N, ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * a (n+i) = 0) :
    ∃ C : ℕ, ∀ D : ℕ, 0 < D →
      LinearIndependent ℤ (fun w : Fin k × Fin D => fun n : Fin (C*D) =>
        (n.val.choose w.2.val : ℤ) * a (n.val+w.1.val)) := by
  obtain ⟨A,hA⟩ := zero_estimate minimal q N lead recA
  refine ⟨A,fun D hD => ?_⟩
  obtain ⟨b,hb,he⟩ := choose_poly D
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let R (j : Fin k) := ∑ i : Fin D, C (c (j,i)) * b i
  have hR (j : Fin k) : (R j).natDegree ≤ D-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact hb i)
  have val (j : Fin k) (n : ℕ) :
      (R j).eval (n:ℤ) = (D.factorial:ℤ) * ∑ i : Fin D, c (j,i) * (n.choose i.val:ℤ) := by
    simp only [R, eval_finsetSum, eval_mul, eval_C, he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hz : R = 0 := by
    apply hA 0 _ R hR
    intro n _ hn
    rw [zero_add, Nat.sub_add_cancel hD] at hn
    have h := congrFun hc (⟨n,hn⟩ : Fin (A*D))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_prod_type] at h
    simp_rw [val, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    simpa only [Finset.mul_sum, mul_assoc, mul_zero] using congrArg ((D.factorial:ℤ) * ·) h
  have nz : (D.factorial:ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero D
  intro w
  have hj : (fun i => c (w.1,i)) = 0 := by
    apply choose_independent
    intro n
    exact (mul_eq_zero.mp (by rw [← val, hz, Pi.zero_apply, eval_zero])).resolve_left nz
  exact congrFun hj w.2

end
end SameGame.ShiftRank
