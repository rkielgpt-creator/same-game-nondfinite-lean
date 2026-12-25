module

public import SameGame.ShiftScale
public import SameGame.ShiftLoss

@[expose] public section

/-! # Summability of primes with linear denominator loss

At scale D use one integer matrix indexed by a state coordinate and
a binomial of order below D. For a prime p in the testing interval we
take modulus exponent s of order D/p. A loss on a block of length O(s)
gives one primitive polynomial row per residue class. The binomial
construction yields p·s independent congruences, sufficient for the
determinant bound.
-/

namespace SameGame.ShiftLoss
open Matrix Arithmetic

variable {k M B C : ℕ} {Q : ℕ → Polynomial ℤ} {P : Arithmetic.Opt.Mat k} {a : ℕ → ℤ}

theorem summable (hk : 0 < k) (hC : 0 < C) (minimal : ShiftRank.Minimal a k)
    (lead : Q k ≠ 0) (recA : ∀ n ≥ M, ∑ i ∈ Finset.range (k+1),
      (Q i).eval (n:ℤ) * a (n+i) = 0)
    (step : ∀ n ≥ M, P.map (Polynomial.eval (n:ℤ)) *ᵥ (fun i : Fin k => a (n+i.val)) =
      (Q k).eval (n:ℤ) • (fun i : Fin k => a (n+1+i.val)))
    (growth : ∀ n, (a n).natAbs ≤ 2^(B*(n+1))) :
    Summable (mass (fun p => ∀ l : ℕ, C ≤ l → ∃ j ≤ l, Loss P (Q k) p j (l / C))) := by
  let m := (Q k).natDegree^2
  let W := width C m
  let A := W + M + (Q k).leadingCoeff.natAbs
  have hW : 0 < W := width_pos C m
  have hA : W ≤ A := by unfold A; omega
  obtain ⟨H,rank⟩ := ShiftRank.rank minimal Q M lead recA
  apply DetBudget.summable (B := H+B*(H+1)) (K := k*(2*W)) (hW.trans_le hA)
  intro D hD
  let Y : Matrix (Fin k × Fin D) (Fin (H*D)) ℤ := of fun w n =>
    (n.val.choose w.2.val : ℤ) * a (n.val+w.1.val)
  refine ⟨_,_,inferInstance,inferInstance,Y,?_,rank D hD,?_,?_⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin] using Nat.le_mul_of_pos_left D hk
  · intro w n
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact entry hk hD growth w n
  · intro p hp bad large small
    obtain ⟨ap,s,sp,cov,ge,depth,window⟩ := scale hC hp.pos hA large small
    have Mle : M ≤ p := by unfold A at ap; omega
    have hu : ¬(p:ℤ) ∣ (Q k).leadingCoeff := by
      intro he
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr lead))
        (Int.natAbs_dvd_natAbs.mpr he)
      rw [Int.natAbs_natCast] at h
      unfold A at ap
      omega
    obtain ⟨j,hj,loss⟩ := bad _ ge
    obtain ⟨R,hd,hn,hv⟩ := relations (v := fun n (i : Fin k) => a (n+i.val))
      hp Mle hu step (mono loss depth)
    obtain ⟨size,budget⟩ := window j hj
    obtain ⟨L,ind,dvd⟩ := Mahler.rows hp sp size budget (fun n i => a (n+i.val)) R hd hn hv
    refine ⟨Fin p × Fin s,inferInstance,s,?_,?_,L,ind,fun i j => dvd i j.val⟩
    · simp only [Fintype.card_prod,Fintype.card_fin]
      simpa only [mul_assoc] using Nat.mul_le_mul_left k cov
    · simp only [Fintype.card_prod,Fintype.card_fin]
      simpa only [mul_assoc] using Nat.mul_le_mul_left k cov

end SameGame.ShiftLoss
