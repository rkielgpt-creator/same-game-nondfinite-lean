module

public import SameGame.MahlerRank

@[expose] public section

/-! # Independent congruence rows in the binomial basis

From a primitive polynomial congruence on each residue class, form p·l
independent congruence rows modulo p, each carrying the full modulus p^s.
-/

namespace SameGame.Arithmetic.Mahler
open Polynomial Finset

theorem rows {p s d l D k : ℕ} (hp : p.Prime) (hs : 0 < s)
    (hsize : d+l ≤ p) (hD : p*(d+l+s) ≤ D)
    (X : ℕ → Fin k → ℤ) (R : Fin p → Fin k → Polynomial ℤ)
    (hdeg : ∀ r i, (R r i).natDegree ≤ d)
    (hnz : ∀ r, ∃ i, (R r i).map (Int.castRingHom (ZMod p)) ≠ 0)
    (hdiv : ∀ (r : Fin p) (t : ℕ), (p:ℤ)^s ∣ ∑ i : Fin k, (R r i).eval (t:ℤ) * X (p*t+r.val) i) :
    ∃ L : Fin p × Fin l → Fin k × Fin D → ℤ,
      LinearIndependent (ZMod p) (fun i j => (L i j : ZMod p)) ∧
      ∀ (i : Fin p × Fin l) (n : ℕ),
        (p:ℤ)^s ∣ ∑ j, L i j * ((n.choose j.2.val : ℤ) * X n j.1) := by
  let P (j : Fin p × Fin l) (i : Fin k) := R j.1 i * Polynomial.X^j.2.val
  have deg (j : Fin p × Fin l) (i : Fin k) : (P j i).natDegree + s ≤ d+l+s := by
    apply Nat.add_le_add_right
    apply le_trans natDegree_mul_le
    rw [natDegree_X_pow]
    exact Nat.add_le_add (hdeg _ _) j.2.isLt.le
  choose L at_r away using fun j i => component hp hs hD j.1 (P j i) (deg j i)
  refine ⟨fun j a => L j a.1 a.2, independent hp hsize R hdeg hnz L ?_,?_⟩
  · intro j i r t
    by_cases he : r = j.1
    · subst r
      rw [if_pos rfl,at_r]
      simp [P,weight_mod hp]
    · rw [if_neg he,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_trans (dvd_pow_self _ hs.ne') (away j i r he t)
  · intro j n
    obtain ⟨r,t,rfl⟩ : ∃ (a : Fin p) (t : ℕ), n = p*t + a.val :=
      ⟨⟨n%p,Nat.mod_lt _ hp.pos⟩,n/p,(Nat.div_add_mod n p).symm⟩
    rw [Fintype.sum_prod_type]
    simp only [← mul_assoc,← sum_mul]
    change (p:ℤ)^s ∣ ∑ i, evaluate (L j i) (p*t+r.val) * X (p*t+r.val) i
    by_cases he : r = j.1
    · subst r
      refine (dvd_mul_of_dvd_right (hdiv j.1 t)
        (weight p (d+l+s) t * (t:ℤ)^j.2.val)).trans (dvd_of_eq ?_)
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [at_r]
      simp only [P,eval_mul,eval_pow,eval_X]
      ring
    · exact dvd_sum fun i _ => dvd_mul_of_dvd_left (away j i r he t) _

end SameGame.Arithmetic.Mahler
