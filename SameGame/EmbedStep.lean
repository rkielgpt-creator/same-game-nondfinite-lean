module

public import SameGame.EmbedEval
public import SameGame.SingleB
public import SameGame.ShiftLoss

@[expose] public section

/-!
# One-step prime sections from an auxiliary split recurrence

Use the denominator supplied by the split recurrence without changing the
dimension of the state space. The rational identities for the original and
replacement transitions persist after any number of blocks.
-/

namespace SameGame.Embed
open Polynomial Arithmetic Matrix Descent
open Arithmetic.Opt (Mat Poly)

variable {a : ℕ → ℕ} {k K N M d p : ℕ} {q Q : ℕ → Poly}

theorem oneStep (hm : ShiftRank.Minimal (fun i => (a i : ℤ)) k) (hk : k ≤ K)
    (hq : q k ≠ 0) (hQ : Q K ≠ 0)
    (hsplit : Endpoint d (fun m => (Q K).eval (m:ℤ)))
    (ha : ∀ n ≥ N, ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * (a (n+i):ℤ) = 0)
    (hA : ∀ n ≥ M, ∑ i ∈ Finset.range (K+1), (Q i).eval (n:ℤ) * (a (n+i):ℤ) = 0)
    {P : Mat k}
    (hs : ∀ n ≥ N, P.map (eval (n:ℤ)) *ᵥ window a k n =
      (q k).eval (n:ℤ) • window a k (n+1)) :
    ∃ T F, OneStep a id k (cost (q k) K d) T F ∧
      ∀ p, F p • (Dyn.iter P p).map (scale p) =
        scale p (denominator (q k) p) • T p := by
  choose U hU using embed hm hk ha hA hs
  let G := D (q k) (Q K) K
  let T (p : ℕ) := (U p).map (scale p)
  let F (p : ℕ) := scale p (G p)
  refine ⟨T,F,?_,?_⟩
  · obtain ⟨A,B,hA',_,hB⟩ := denominatorExact hq hQ hsplit K
    obtain ⟨m,hnz⟩ := eventual_nonroot hq
    refine ⟨0,A,B+m+N+1,hA',by omega,?_⟩
    intro p hp hMp
    obtain ⟨hx,hd⟩ := hB p hp (by omega)
    refine ⟨fun i j => Scaled.comp_scale p _,Scaled.comp_scale p _,?_,hd⟩
    intro n hn hwin
    refine ⟨hx n (by omega) hwin,?_⟩
    have le : n ≤ p*n := Nat.le_mul_of_pos_left n hp.pos
    have ne : (denominator (q k) p).eval ((p*n:ℕ):ℤ) ≠ 0 := by
      rw [eval_den, prodAt]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hnz (p*n+i) (by omega)
    have eq := Dyn.iter_vec (P := P) (n := p*n) (j := p) (v := window a k)
      (q := fun m => (q k).eval (m:ℤ)) (fun m hm _ => hs m (by omega))
    rw [← eval_den] at eq
    funext i
    have e := congrFun eq i
    change ∑ j : Fin k, (Dyn.iter P p i j).eval ((p*n:ℕ):ℤ) * (a (p*n+j.val):ℤ) =
      (denominator (q k) p).eval ((p*n:ℕ):ℤ) * (a (p*n+p+i.val):ℤ) at e
    change ∑ j : Fin k, (scale p (U p i j)).eval (n:ℤ) * (a (p*n+j.val):ℤ) =
      (scale p (G p)).eval (n:ℤ) * (a (p*(n+1)+i.val):ℤ)
    simp only [eval_scale,Nat.mul_add,Nat.mul_one]
    apply mul_left_cancel₀ ne
    rw [mul_left_comm,← e,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc,← mul_assoc,← eval_mul,← eval_mul,← hU]
    rfl
  · intro p
    apply Matrix.ext
    intro i j
    have h : G p * Dyn.iter P p i j = denominator (q k) p * U p i j := hU p i j
    change scale p (G p) * scale p (Dyn.iter P p i j) = scale p (denominator (q k) p) * scale p (U p i j)
    simpa only [scale,mul_comp] using congrArg (scale p) h

end SameGame.Embed
