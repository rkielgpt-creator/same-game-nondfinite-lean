module

public import SameGame.ShiftRank
public import SameGame.Signed
public import SameGame.Nonroot

@[expose] public section

/-!
# Polynomial-degree minimality and independence of translates

A recurrence of minimal coefficient degree need not have minimal shift
order. To control a test relation on many translates, reduce it by a
second recurrence of minimal shift order. Clearing successive leading
coefficients costs only a linear increase in the polynomial degree.
-/

namespace SameGame.DegreeRank
open Polynomial Arithmetic Descent

variable {a : ℕ → ℤ} {d : ℕ}

/-- There is no nontrivial recurrence of strictly smaller polynomial
degree, with any finite number of shifts. -/
def Minimal (a : ℕ → ℤ) (d : ℕ) : Prop :=
  ∀ (D : ℕ) (q : Fin D → Polynomial ℤ), (∀ j, (q j).natDegree < d) →
    (∃ N : ℕ, ∀ n ≥ N, ∑ j : Fin D, (q j).eval (n:ℤ) * a (n+j.val) = 0) → q = 0

private def Bound (a : ℕ → ℤ) (d : ℕ) : Prop :=
  ∃ (k N : ℕ) (q : ℕ → Polynomial ℤ), (∀ i ≤ k, (q i).natDegree ≤ d) ∧ q k ≠ 0 ∧
    ∀ n ≥ N, ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * a (n+i) = 0

private theorem of_active {D N : ℕ} {q : ℕ → Polynomial ℤ}
    (hb : ∀ i < D, (q i).natDegree ≤ d)
    (hn : ∃ i < D, q i ≠ 0)
    (ha : ∀ n ≥ N, ∑ i ∈ Finset.range D, (q i).eval (n:ℤ) * a (n+i) = 0) : Bound a d := by
  induction D with
  | zero => simp at hn
  | succ D ih =>
    by_cases h : q D = 0
    · apply ih (fun i hi => hb i (by omega))
      · obtain ⟨i,hi,hq⟩ := hn
        exact ⟨i,lt_of_le_of_ne (Nat.le_of_lt_succ hi) (by rintro rfl; contradiction),hq⟩
      · intro n hN
        simpa [Finset.sum_range_succ,h] using ha n hN
    · exact ⟨D,N,q,fun i hi => hb i (by omega),h,ha⟩

private theorem of_smaller {D : ℕ} {f : Fin D → Polynomial ℤ}
    (hf : f ≠ 0) (hb : ∀ j, (f j).natDegree < d)
    (ha : ∃ N : ℕ, ∀ n ≥ N, ∑ j : Fin D, (f j).eval (n:ℤ) * a (n+j.val) = 0) :
    ∃ d' < d, Bound a d' := by
  classical
  let q (i : ℕ) := if h : i < D then f ⟨i,h⟩ else 0
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hf
  have hd := hb j
  obtain ⟨N,hN⟩ := ha
  refine ⟨d-1,by omega,of_active (D := D) (q := q) (N := N) ?_ ?_ ?_⟩
  · intro i hi
    simpa [q,hi] using Nat.le_sub_one_of_lt (hb ⟨i,hi⟩)
  · exact ⟨j.val,j.isLt,by simpa [q] using hj⟩
  · intro n hn
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [q] using hN n hn

theorem exists_minimal (ha : Signed.Rec a) (hne : ¬ ∃ N : ℕ, ∀ n ≥ N, a n = 0) :
    ∃ (d k N : ℕ) (q : ℕ → Polynomial ℤ), 0 < k ∧ Minimal a d ∧
      (∀ i ≤ k, (q i).natDegree ≤ d) ∧ q k ≠ 0 ∧
      ∀ n ≥ N, ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * a (n+i) = 0 := by
  classical
  have ex : ∃ d, Bound a d := by
    obtain ⟨k,q,hk,N,hN⟩ := ha
    refine ⟨(Finset.range (k+1)).sup (fun i => (q i).natDegree),k,N,q,?_,hk,hN⟩
    intro i hi
    exact Finset.le_sup (f := fun j => (q j).natDegree) (Finset.mem_range.mpr (by omega))
  obtain ⟨k,N,q,hb,hk,hN⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,k,N,q,?_,?_,hb,hk,hN⟩
  · by_contra! h
    have : k = 0 := by omega
    subst k
    obtain ⟨M,hM⟩ := eventual_nonroot hk
    apply hne
    refine ⟨max N M,fun n hn => ?_⟩
    have hq : (q 0).eval (n:ℤ) * a n = 0 := by simpa using hN n (by omega)
    exact (mul_eq_zero.mp hq).resolve_left (hM n (by omega))
  · intro D f hf hz
    by_contra hn
    obtain ⟨_,hlt,hsmall⟩ := of_smaller hn hf hz
    exact Nat.find_min ex hlt hsmall

/-- Multiply through by the leading coefficients of the first `L`
transitions. This identity holds even at roots of a leading coefficient. -/
theorem rows (h N : ℕ) (q : ℕ → Polynomial ℤ)
    (recA : ∀ n ≥ N,
      ∑ i ∈ Finset.range (h+1), (q i).eval (n : ℤ) * a (n+i) = 0)
    (L E : ℕ) (deg : ∀ i ≤ h, (q i).natDegree ≤ E) :
    ∀ j < L+h, ∃ M : Fin h → Polynomial ℤ, (∀ i, (M i).natDegree ≤ L*E) ∧ ∀ x ≥ N,
      (denominator (q h) L).eval (x : ℤ) * a (x+j) =
      ∑ i : Fin h, (M i).eval (x : ℤ) * a (x+i.val) := by
  induction L with
  | zero =>
    intro j hj
    let t : Fin h := ⟨j, by omega⟩
    refine ⟨fun i => if i = t then 1 else 0, ?_, ?_⟩
    · intro i
      by_cases he : i = t <;> simp [he]
    intro x _
    rw [Finset.sum_eq_single t]
    · simp [denominator, t]
    · intro i _ hi
      simp [hi]
    · simp
  | succ L ih =>
    have hd : denominator (q h) (L+1) =
        denominator (q h) L * (q h).comp (X + C (L : ℤ)) := by
      rw [denominator, denominator, Finset.prod_range_succ]
    intro j hj
    rw [hd]
    by_cases hsmall : j < L+h
    · obtain ⟨M,hm,hM⟩ := ih j hsmall
      refine ⟨fun i => (q h).comp (X + C (L : ℤ)) * M i, ?_, ?_⟩
      · intro i
        apply natDegree_mul_le.trans
        rw [natDegree_comp,natDegree_X_add_C,mul_one,Nat.succ_mul,Nat.add_comm (L*E) E]
        exact Nat.add_le_add (deg h le_rfl) (hm i)
      intro x hx
      rw [eval_mul, mul_assoc, mul_left_comm, hM x hx, Finset.mul_sum]
      simp only [eval_mul, mul_assoc]
    have hj' : j = L+h := by omega
    subst j
    have each (i : Fin h) := ih (L+i.val) (by omega)
    choose M hm hM using each
    let f (i : Fin h) := (q i.val).comp (X + C (L : ℤ))
    refine ⟨fun k => -(∑ i : Fin h, f i * M i k), ?_, ?_⟩
    · intro k
      rw [natDegree_neg]
      apply natDegree_sum_le_of_forall_le
      intro i _
      apply natDegree_mul_le.trans
      dsimp only [f]
      rw [natDegree_comp,natDegree_X_add_C,mul_one,Nat.succ_mul,Nat.add_comm (L*E) E]
      exact Nat.add_le_add (deg i.val i.isLt.le) (hm i k)
    intro x hx
    have H := recA (x+L) (by omega)
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at H
    have e := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans H)
    rw [eval_mul, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add,
      ← Nat.add_assoc, mul_assoc, e, mul_neg, Finset.mul_sum]
    simp only [eval_neg, eval_finsetSum, neg_mul, Finset.sum_neg_distrib,
      Finset.sum_mul, eval_mul, f, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, Nat.add_assoc, hM i x hx, Finset.mul_sum]
    simp only [mul_assoc]


/-- A linear prefix test for all d-degree-bounded recurrences. -/
theorem prefix_test (ha : Signed.Rec a) (hm : Minimal a d) :
    ∃ c : ℕ, 0 < c ∧ ∀ D : ℕ, 0 < D → ∀ f : Fin D → Polynomial ℤ,
      (∀ i, (f i).natDegree < d) →
      (∀ n : ℕ, n < c*D → ∑ j : Fin D, (f j).eval (n:ℤ) * a (n+j.val) = 0) →
      f = 0 := by
  classical
  obtain ⟨k,q,N,mini,hq,recA⟩ := ShiftRank.exists_minimal ha
  obtain ⟨C,hC⟩ := ShiftRank.zero_estimate mini q N hq recA
  obtain ⟨N',hn⟩ := eventual_nonroot hq
  let B := max N N'
  let E := (Finset.range (k+1)).sup (fun i => (q i).natDegree)
  have deg : ∀ i ≤ k, (q i).natDegree ≤ E := fun i hi =>
    Finset.le_sup (f := fun j => (q j).natDegree) (Finset.mem_range.mpr (by omega))
  refine ⟨B+C*(d+E+1)+1,by omega,?_⟩
  intro D hD f hf hz
  have each (j : Fin D) := rows k N q recA D E deg j.val (by omega)
  choose M hmdeg hM using each
  let R (i : Fin k) := ∑ j, f j * M j i
  have hR (i : Fin k) : (R i).natDegree ≤ d+D*E := by
    apply natDegree_sum_le_of_forall_le
    exact fun j _ => natDegree_mul_le.trans (Nat.add_le_add (hf j).le (hmdeg j i))
  have ev (x : ℕ) (hx : B ≤ x) :
      ∑ i : Fin k, (R i).eval (x:ℤ) * a (x+i.val) =
        (denominator (q k) D).eval (x:ℤ) *
          ∑ j : Fin D, (f j).eval (x:ℤ) * a (x+j.val) := by
    simp only [R,eval_finsetSum,eval_mul,Finset.sum_mul]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm ((denominator _ _).eval _) _ _,hM j x ((le_max_left N N').trans hx),
      Finset.mul_sum]
    simp only [mul_assoc]
  have van : R = 0 := by
    apply hC B (d+D*E) R hR
    intro n hlo hhi
    have hsize : B + C*(d+D*E+1) ≤ (B+C*(d+E+1)+1)*D := by
      rw [Nat.add_mul,Nat.add_mul, Nat.mul_assoc C]
      have s : d+D*E+1 ≤ (d+E+1)*D := by
        rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm D E]
        have := Nat.le_mul_of_pos_right d hD
        omega
      exact (Nat.add_le_add (Nat.le_mul_of_pos_right B hD)
        (Nat.mul_le_mul_left C s)).trans (Nat.le_add_right _ _)
    rw [ev n hlo,hz n (lt_of_lt_of_le hhi hsize),mul_zero]
  apply hm D f hf
  refine ⟨B,fun n hn' => ?_⟩
  have neq : (denominator (q k) D).eval (n:ℤ) ≠ 0 := by
    rw [denominator,eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [eval_comp,eval_add,eval_X,eval_C,← Nat.cast_add]
    exact hn (n+i) (le_trans (le_max_right N N') (hn'.trans (Nat.le_add_right n i)))
  apply (mul_eq_zero.mp (show (denominator (q k) D).eval (n:ℤ) * _ = 0 from ?_)).resolve_left neq
  rw [← ev n hn',van]
  simp

/-- Every translate is tested against d successive powers of its index.
No nonzero integral linear combination vanishes on the indicated prefix. -/
theorem independent (ha : Signed.Rec a) (hm : Minimal a d) :
    ∃ c : ℕ, 0 < c ∧ ∀ D : ℕ, 0 < D →
      LinearIndependent ℤ (fun w : Fin D × Fin d => fun n : Fin (c*D) =>
        (n.val:ℤ)^w.2.val * a (n.val+w.1.val)) := by
  obtain ⟨c,hc,ht⟩ := prefix_test ha hm
  refine ⟨c,hc,fun D hD => Fintype.linearIndependent_iff.mpr ?_⟩
  rintro u hu ⟨j,i⟩
  let f (j : Fin D) := ∑ i : Fin d, C (u (j,i)) * X ^ i.val
  have hf : f = 0 := by
    refine ht D hD f ?_ ?_
    · intro j
      have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
      suffices (f j).natDegree ≤ d-1 by omega
      apply natDegree_sum_le_of_forall_le
      exact fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt i.isLt)
    · intro n hn
      have h := congrFun hu (⟨n,hn⟩ : Fin (c*D))
      rw [Finset.sum_apply,Fintype.sum_prod_type] at h
      simpa only [f,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.sum_mul,
        mul_assoc,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h
  have h : (f j).coeff i.val = u (j,i) := by
    rw [show f j = _ from rfl,finsetSum_coeff,Finset.sum_eq_single i]
    · simp
    · intro l _ hne
      rw [coeff_C_mul_X_pow, if_neg (fun he => hne (Fin.ext he.symm))]
    · simp
  rw [← h,hf]
  simp

end SameGame.DegreeRank
