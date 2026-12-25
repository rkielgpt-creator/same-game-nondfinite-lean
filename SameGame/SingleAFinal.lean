module

public import SameGame.SingleB
public import SameGame.FermatCost
public import SameGame.ShiftSummable
public import SameGame.EmbedStep
public import SameGame.EmbedIter

@[expose] public section

/-!
# Prime section transitions with controlled denominator loss

The shift-minimal system controls the growth of denominator loss.
We use a second recurrence with split leading coefficient to change
its denominator without changing the rational transition.
-/

namespace SameGame.Arithmetic
open Polynomial Matrix

variable {a : ℕ → ℕ} {H : ℕ}

private theorem zero_stable (hz : ∃ N : ℕ, ∀ n ≥ N, a n = 0) : Stable a := by
  obtain ⟨N,hN⟩ := hz
  let T : ℕ → Opt.Mat 1 := fun _ => 0
  refine ⟨1,Nat.one_pos,0,T,fun _ => 1,?_,?_⟩
  · refine ⟨0,1,N+1,Nat.one_pos,Nat.succ_pos _,?_⟩
    intro p hp _
    refine ⟨fun i j => Scaled.of_degree p (by simp [T]),Scaled.of_degree p (by simp),
      ?_,by simp⟩
    intro n hn _
    refine ⟨by simpa using Endpoint.unit (Nat.prime_iff_prime_int.mp hp).not_dvd_one,?_⟩
    funext i
    have hn' := Nat.le_mul_of_pos_left (n+1) hp.pos
    simp [T,window,hN (p*(n+1)) (by omega)]
  · intro C hc
    refine ⟨fun _ => False,?_,1,fun p _ _ _ => ⟨C,le_rfl,?_⟩⟩
    · simpa [mass] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
    · intro j _ i r
      simp

private theorem order_le {k K N : ℕ} {q : ℕ → Polynomial ℤ}
    (hm : ShiftRank.Minimal (fun n => (a n:ℤ)) k)
    (hq : q K ≠ 0)
    (hr : ∀ n ≥ N, ∑ i ∈ Finset.range (K+1),
      (q i).eval (n:ℤ) * (a (n+i):ℤ) = 0) : k ≤ K := by
  by_contra! h
  let f (i : ℕ) := if i ≤ K then q i else 0
  have v : (fun j : Fin k => f j.val) = 0 := by
    apply hm
    refine ⟨N,fun n hn => ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun i => (f i).eval (n:ℤ) * (a (n+i):ℤ))]
    rw [← Finset.sum_subset (Finset.range_mono h) (by
      intro i _ hi
      simp only [Finset.mem_range,not_lt] at hi
      simp [f,show ¬i ≤ K by omega])]
    apply Eq.trans _ (hr n hn)
    exact Finset.sum_congr rfl (fun i hi => by
      simp [f,Nat.le_of_lt_succ (Finset.mem_range.mp hi)])
  exact hq (by simpa [f] using congrFun v (⟨K,h⟩ : Fin k))

theorem single_a_of_recurrence (ha : PRecursive a) (hg : ∀ n, a n ≤ H^n)
    {K d L : ℕ} (Q : ℕ → Polynomial ℤ)
    (hQ : Endpoint d (fun n : ℕ => (Q K).eval (n:ℤ)))
    (recQ : ∀ n ≥ L, (Q K).eval (n:ℤ) ≠ 0 ∧
      ∑ i ∈ Finset.range (K+1), (Q i).eval (n:ℤ) * (a (n+i):ℤ) = 0) :
    Stable a := by
  let u : ℕ → ℤ := fun n => a n
  obtain ⟨k,q,N,hm,hq,hrec⟩ := ShiftRank.exists_minimal (a := u) ha
  cases k with
  | zero =>
    obtain ⟨M,hM⟩ := eventual_nonroot hq
    apply zero_stable
    refine ⟨max M N,fun n hn => ?_⟩
    have h : (q 0).eval (n:ℤ) * u n = 0 := by simpa using hrec n (by omega)
    exact Int.natCast_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hM n (by omega)))
  | succ k =>
    have nz : Q K ≠ 0 := fun he => (recQ L le_rfl).1 (by rw [he,eval_zero])
    have hQ' := fun n hn => (recQ n hn).2
    have le := order_le hm nz hQ'
    let P := Companion.mat k q
    have step (n : ℕ) (hn : N ≤ n) :
        P.map (eval (n:ℤ)) *ᵥ window a (k+1) n =
          (q (k+1)).eval (n:ℤ) • window a (k+1) (n+1) := by
      rw [show P.map (eval (n:ℤ)) = _ from Companion.map_mat k q (evalRingHom (n:ℤ))]
      exact Companion.shift k n (fun i => (q i).eval (n:ℤ)) u (hrec n hn)
    obtain ⟨T,D,hstep,eq⟩ := Embed.oneStep hm le hq nz hQ hrec hQ' step
    refine ⟨k+1,Nat.succ_pos _,_,T,D,hstep,?_⟩
    obtain ⟨E,J,M,_,_,hs⟩ := hstep
    have gr (n : ℕ) : (u n).natAbs ≤ 2^(H*(n+1)) := by
      rw [show (u n).natAbs = a n from Int.natAbs_natCast _,pow_mul]
      exact (hg n).trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le n).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.le_succ n)))
    intro C hC
    have sum := ShiftLoss.summable (P := P) (Nat.succ_pos k) hC hm hq hrec step gr
    refine ⟨_,sum,M+(q (k+1)).leadingCoeff.natAbs+1,?_⟩
    intro p hp hMp outside
    have unit : ¬ (p:ℤ) ∣ (q (k+1)).leadingCoeff := by
      intro hd
      have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hq))
        (Int.natAbs_dvd_natAbs.mpr hd)
      rw [Int.natAbs_natCast] at hh
      omega
    push_neg at outside
    obtain ⟨l,hl,h⟩ := outside
    refine ⟨l,hl,fun j hj i r => ?_⟩
    by_contra bad
    exact h j hj (Embed.loss hp unit (eq p) (hs p hp (by omega)).2.2.2 ⟨i,r,bad⟩)

theorem single_a (ha : PRecursive a) (hg : ∀ n, a n ≤ H^n) : Stable a := by
  obtain ⟨K,d,L,Q,_,hQ,hrec⟩ := FermatRows.split_recurrence ha hg
  exact single_a_of_recurrence ha hg Q hQ hrec

end SameGame.Arithmetic
