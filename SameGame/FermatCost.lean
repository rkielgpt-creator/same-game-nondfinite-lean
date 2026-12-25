module

public import SameGame.FermatCostRows
public import SameGame.FermatRows
public import SameGame.Splitting

@[expose] public section

/-!
# Almost all reductions split

A nonsplit leading polynomial gives a nonzero low-degree recurrence
modulo p^s. At scale m take s = floor(m/p) and m translates. The
determinant bound now forces summability of the exceptional primes.
-/

namespace SameGame.FermatRows
open Polynomial Arithmetic
noncomputable section

def NonSplit (q : Polynomial ℤ) (p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
                 ¬ Splits (red p q)

variable {p s k d N H m : ℕ} {q : ℕ → Polynomial ℤ} {a : ℕ → ℤ}

private theorem cost (hd : 0 < d) (hm : 0 < m) (c : ℕ)
    (deg : ∀ i ≤ k, (q i).natDegree ≤ d)
    (recA : ∀ n ≥ N, ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * a (n+i) = 0)
    (hbad : NonSplit (q k) p) (hpm : (d+1)*p ≤ m) :
    DetBudget.Cost (blockMatrix a ((3*k+2+N)*m) d c) (2*(3*k+2+N)*d) p := by
  obtain ⟨hp,hb⟩ := hbad
  letI : Fact p.Prime := ⟨hp⟩
  have hq : red p (q k) ≠ 0 := by
    intro h
    apply hb
    rw [h]
    exact Splits.zero
  let s := m / p
  have hl : d+1 ≤ s := (Nat.le_div_iff_mul_le hp.pos).mpr hpm
  have size : d ≤ p*s := (Nat.le_succ d).trans (hl.trans (Nat.le_mul_of_pos_left _ hp.pos))
  obtain ⟨B,hdeg,hnz,hvan⟩ := eliminate hd size deg recA hq hb
  apply cost_of_short (m := m) hd hdeg hnz hvan
  · have upper : p*s ≤ m := Nat.mul_div_le m p
    have terms := Nat.mul_le_mul_left k
      (show p*s-d+1 ≤ m+1 by omega)
    nlinarith only [hm,terms,Nat.mul_le_mul_left k hm,Nat.mul_le_mul_left N hm]
  · nlinarith only [Nat.zero_le ((3*k+2+N)*d*m)]
  · have lower : m ≤ 2*(p*s) := by
      have z : m < p*(s+1) := Nat.lt_mul_div_succ m hp.pos
      have op : p ≤ p*s := Nat.le_mul_of_pos_right _ (by omega : 0 < s)
      rw [Nat.mul_add,Nat.mul_one] at z
      omega
    calc
      _ = ((3*k+2+N)*d)*m := by ring
      _ ≤ ((3*k+2+N)*d)*(2*(p*s)) := Nat.mul_le_mul_left _ lower
      _ = _ := by ring

theorem nonsplit_summable (ha : Signed.Rec a) (hg : ∀ n, (a n).natAbs ≤ H^(n+1))
    (hmin : DegreeRank.Minimal a d) (hd : 0 < d)
    (deg : ∀ i ≤ k, (q i).natDegree ≤ d)
    (recA : ∀ n ≥ N, ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * a (n+i) = 0) :
    Summable (mass (NonSplit (q k))) := by
  obtain ⟨c,_,ind⟩ := DegreeRank.independent ha hmin
  apply DetBudget.summable (A := d+1) (K := 2*(3*k+2+N)*d)
    (B := c+H*(c+1)) (Nat.succ_pos _)
  intro m hm
  let D := (3*k+2+N)*m
  have hD : m ≤ D := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨Fin D × Fin d,Fin (c*D),inferInstance,inferInstance,
    blockMatrix a D d c,?_,ind D (hm.trans_le hD),height hg hd,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact hD.trans (Nat.le_mul_of_pos_right _ hd)
  intro p _ hb _ hpm
  exact cost hd hm c deg recA hb hpm

/-- For any recurrence of least coefficient degree, its leading
coefficient splits over the rationals. The zeroth term of the sequence
may be arbitrary. -/
theorem least_degree_splits (ha : Signed.Rec a) (hg : ∀ n, (a n).natAbs ≤ H^(n+1))
    (hmin : DegreeRank.Minimal a d) (deg : ∀ i ≤ k, (q i).natDegree ≤ d)
    (recA : ∀ n ≥ N, ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * a (n+i) = 0) :
    Splits ((q k).map (Int.castRingHom ℚ)) := by
  by_cases hd : 0 < d
  · exact Arithmetic.split_of_summable _ (nonsplit_summable ha hg hmin hd deg recA)
  exact Splits.of_natDegree_le_one (natDegree_map_le.trans ((deg k le_rfl).trans (by omega)))

/-- One recurrence with a split leading polynomial suffices to control
denominators. The shift order of this recurrence need not be minimal. -/
theorem split_recurrence
    {a : ℕ → ℕ} {H : ℕ} (ha : PRecursive a) (hg : ∀ n, a n ≤ H^n) :
    ∃ (k d N : ℕ) (q : ℕ → Polynomial ℤ), 0 < k ∧
      Endpoint d (fun n : ℕ => (q k).eval (n:ℤ)) ∧
      ∀ n ≥ N, (q k).eval (n:ℤ) ≠ 0 ∧
        ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * (a (n+i):ℤ) = 0 := by
  let u : ℕ → ℤ := fun n => a n
  by_cases hz : ∃ N : ℕ, ∀ n ≥ N, u n = 0
  · obtain ⟨N,hN⟩ := hz
    refine ⟨1,0,N,fun _ => 1,Nat.one_pos,?_,?_⟩
    · exact ⟨1,0,0,one_ne_zero,fun i => Fin.elim0 i,fun n => by simp⟩
    intro n hn
    refine ⟨by simp,Finset.sum_eq_zero (fun i _ => ?_)⟩
    exact mul_eq_zero_of_right _ (hN (n+i) (by omega))
  have hu : Signed.Rec u := ha
  have gu : ∀ n, (u n).natAbs ≤ (H+1)^(n+1) := by
    intro n
    rw [show u n = (a n:ℤ) from rfl, Int.natAbs_natCast]
    exact (hg n).trans ((Nat.pow_le_pow_left (Nat.le_succ H) n).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
  obtain ⟨d,k,N,q,hk,hmin,hdeg,hq,recA⟩ := DegreeRank.exists_minimal hu hz
  have split := least_degree_splits hu gu hmin hdeg recA
  obtain ⟨c,hc,ep⟩ := rational_endpoint hq rfl split 0
  obtain ⟨M,hM⟩ := eventual_nonroot hq
  refine ⟨k,(q k).natDegree,max N M,fun i => C c * q i,hk,?_,?_⟩
  · simpa only [Nat.add_zero,eval_mul,eval_C] using ep
  intro n hn
  refine ⟨?_,?_⟩
  · rw [eval_mul,eval_C]
    exact mul_ne_zero hc (hM _ (by omega))
  simp only [eval_mul,eval_C,mul_assoc,← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (recA n (by omega))

end
end SameGame.FermatRows
