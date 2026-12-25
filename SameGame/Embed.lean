module

public import SameGame.ShiftRank
public import SameGame.Dynamics
public import SameGame.DegreeRank

@[expose] public section

/-!
# Changing denominators for a minimal shift system

Any extra recurrence controls the poles of every transition of the minimal
system. First advance the larger system, then express the initial state of
that system through the minimal one. The two expressions for each output
agree on the actual sequence. Minimality turns this agreement into a
polynomial identity, independently of roots at individual indices.
-/

namespace SameGame.Embed
open Polynomial Arithmetic Matrix Descent

variable {a : ℕ → ℤ} {k K N M : ℕ} {q Q : ℕ → Polynomial ℤ}

theorem rows (h N : ℕ) (q : ℕ → Polynomial ℤ)
    (recA : ∀ n ≥ N,
      ∑ i ∈ Finset.range (h+1), (q i).eval (n : ℤ) * a (n+i) = 0)
    (L : ℕ) :
    ∀ j < L+h, ∃ U : Fin h → Polynomial ℤ, ∀ x ≥ N,
      (denominator (q h) L).eval (x : ℤ) * a (x+j) =
      ∑ i : Fin h, (U i).eval (x : ℤ) * a (x+i.val) := by
  let E := (Finset.range (h+1)).sup (fun i => (q i).natDegree)
  have deg (i : ℕ) (hi : i ≤ h) : (q i).natDegree ≤ E :=
    Finset.le_sup (f := fun j => (q j).natDegree) (Finset.mem_range.mpr (by omega))
  intro j hj
  obtain ⟨U,_,hu⟩ := DegreeRank.rows h N q recA L E deg j hj
  exact ⟨U,hu⟩

theorem eval_den (P : Polynomial ℤ) (L n : ℕ) :
    (denominator P L).eval (n:ℤ) = prodAt (fun m => P.eval (m:ℤ)) n L := by
  simp [denominator, eval_prod, eval_comp, prodAt]

theorem row (hk : k ≤ K)
    (ha : ∀ n ≥ N, ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * a (n+i) = 0)
    (hA : ∀ n ≥ M, ∑ i ∈ Finset.range (K+1), (Q i).eval (n:ℤ) * a (n+i) = 0)
    (L : ℕ) (i : Fin k) :
    ∃ U : Fin k → Polynomial ℤ, ∀ n ≥ max N M,
      (denominator (q k) K * denominator (Q K) L).eval (n:ℤ) * a (n+L+i.val) =
      ∑ j : Fin k, (U j).eval (n:ℤ) * a (n+j.val) := by
  obtain ⟨A,h⟩ := rows K M Q hA L (L+i.val) (by omega)
  have each (r : Fin K) := rows k N q ha K r.val (by omega)
  choose B hb using each
  refine ⟨fun j => ∑ r : Fin K, A r * B r j,?_⟩
  intro n hn
  rw [eval_mul, mul_assoc, Nat.add_assoc, h n (by omega), Finset.mul_sum]
  simp only [eval_finsetSum,eval_mul,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j r => (A r).eval (n:ℤ) * (B r j).eval (n:ℤ) * a (n+j.val))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_left_comm, hb r n (by omega), Finset.mul_sum]
  simp only [mul_assoc]

theorem embed (hm : ShiftRank.Minimal a k) (hk : k ≤ K)
    (ha : ∀ n ≥ N, ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * a (n+i) = 0)
    (hA : ∀ n ≥ M, ∑ i ∈ Finset.range (K+1), (Q i).eval (n:ℤ) * a (n+i) = 0)
    {P : Sq k (Polynomial ℤ)}
    (hs : ∀ n ≥ N, P.map (eval (n:ℤ)) *ᵥ (fun i => a (n+i.val)) =
      (q k).eval (n:ℤ) • (fun i : Fin k => a (n+1+i.val))) (L : ℕ) :
    ∃ U : Sq k (Polynomial ℤ), ∀ i j,
      (denominator (q k) K * denominator (Q K) L) * Dyn.iter P L i j =
      denominator (q k) L * U i j := by
  choose U hu using row hk ha hA L
  refine ⟨Matrix.of U,fun i j => ?_⟩
  let D := denominator (q k) K * denominator (Q K) L
  let d := denominator (q k) L
  let T := Dyn.iter P L
  let R := fun b : Fin k => D * T i b - d * U i b
  have prop : R = 0 := by
    refine hm R ⟨max N M,?_⟩
    intro n hn
    have eq := congrFun (Dyn.iter_vec (P := P) (n := n) (j := L)
      (q := fun m => (q k).eval (m:ℤ)) (v := fun m b => a (m+b.val))
      (fun m h _ => hs m (by omega))) i
    rw [← eval_den] at eq
    change ∑ b : Fin k, (T i b).eval (n:ℤ) * a (n+b.val) =
      d.eval (n:ℤ) * a (n+L+i.val) at eq
    have e : D.eval (n:ℤ) * a (n+L+i.val) =
        ∑ b : Fin k, (U i b).eval (n:ℤ) * a (n+b.val) := hu i n hn
    simp only [R,eval_sub,eval_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [eq,← e,mul_left_comm,sub_self]
  exact sub_eq_zero.mp (congrFun prop j)

theorem companion (hm : ShiftRank.Minimal a (k+1)) (hk : k+1 ≤ K)
    (ha : ∀ n ≥ N, ∑ i ∈ Finset.range (k+2), (q i).eval (n:ℤ) * a (n+i) = 0)
    (hA : ∀ n ≥ M, ∑ i ∈ Finset.range (K+1), (Q i).eval (n:ℤ) * a (n+i) = 0)
    (L : ℕ) : ∃ U : Sq (k+1) (Polynomial ℤ), ∀ i j,
      (denominator (q (k+1)) K * denominator (Q K) L) *
        Dyn.iter (Companion.mat k q) L i j =
      denominator (q (k+1)) L * U i j := by
  refine embed hm hk ha hA ?_ L
  intro n hn
  rw [show eval (n:ℤ) = ⇑(evalRingHom (n:ℤ)) from rfl,Companion.map_mat]
  exact Companion.shift k n (fun i => (q i).eval (n:ℤ)) a (ha n hn)

end SameGame.Embed
