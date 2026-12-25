module

public import SameGame.Exceptions
public import SameGame.Joint
public import SameGame.Optimal
public import SameGame.Descent

@[expose] public section

/-!
# One-step transitions and the ordinary sequence

A cleared polynomial transition sampled every r(p) places need only
work in a linear window. The entries have a uniform bound on the
degree remaining after removing the powers of p in their coefficients.
-/
namespace SameGame.Arithmetic
open Polynomial Matrix

def OneStep (a : ℕ → ℕ) (r : ℕ → ℕ) (k d : ℕ) (T : ℕ → Opt.Mat k)
    (D : ℕ → Polynomial ℤ) : Prop :=
  ∃ E K M : ℕ, 0 < K ∧ 0 < M ∧ ∀ p : ℕ, p.Prime → M ≤ p →
    (∀ i j, Scaled p E (T p i j)) ∧ Scaled p E (D p) ∧
    (∀ n : ℕ, M ≤ n → K*(n+1) ≤ p →
      Exact p d ((D p).eval (n:ℤ)) ∧
      ((T p).map (eval (n:ℤ))) *ᵥ window a k (r p*n) =
        ((D p).eval (n:ℤ)) • window a k (r p*(n+1))) ∧
    (Opt.π p)^d ∣ D p


theorem Scaled.translate_nat {p E : ℕ} {P : Polynomial ℤ}
    (h : Scaled p E P) (n : ℕ) : Scaled p E (P.comp (X + C (n:ℤ))) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have e : (X + C (n:ℤ)).comp (X+1) = X + C ((n+1:ℕ):ℤ) := by
      simp [add_comp,add_assoc,add_comm]
    rw [← e,← comp_assoc]
    exact ih.translate

theorem Scaled.denominator {p E : ℕ} {P : Polynomial ℤ}
    (h : Scaled p E P) (j : ℕ) : Scaled p (E*j) (Descent.denominator P j) := by
  have h' := Scaled.prod (p := p) (E := E) (S := Finset.range j)
    (f := fun i => P.comp (X + C (i:ℤ))) (fun i _ => h.translate_nat i)
  simpa only [Finset.card_range,Nat.mul_comm,Descent.denominator] using h'

theorem dvd_denominator {p d : ℕ} {P : Polynomial ℤ}
    (h : (Opt.π p)^d ∣ P) (j : ℕ) :
    (Opt.π p)^(d*j) ∣ Descent.denominator P j := by
  have div : (∏ _i ∈ Finset.range j, (Opt.π p)^d) ∣ Descent.denominator P j := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    obtain ⟨u,rfl⟩ := h
    rw [mul_comp,pow_comp,Opt.π,C_comp]
    exact dvd_mul_right _ _
  simpa only [Finset.prod_const,Finset.card_range,pow_mul] using div

theorem OneStep.iter {a r : ℕ → ℕ} {k d : ℕ} {T : ℕ → Opt.Mat k}
    {D : ℕ → Polynomial ℤ} (h : OneStep a r k d T D) :
    ∃ E K M : ℕ, 0 < K ∧ 0 < M ∧ ∀ p : ℕ, p.Prime → M ≤ p → ∀ j : ℕ,
      (∀ i l, Scaled p (E*j) (Dyn.iter (T p) j i l)) ∧
      Scaled p (E*j) (Descent.denominator (D p) j) ∧
      (∀ n : ℕ, M ≤ n → K*(n+j) ≤ p →
        Exact p (d*j) ((Descent.denominator (D p) j).eval (n:ℤ)) ∧
        (Dyn.iter (T p) j).map (eval (n:ℤ)) *ᵥ window a k (r p*n) =
          ((Descent.denominator (D p) j).eval (n:ℤ)) • window a k (r p*(n+j))) ∧
      (Opt.π p)^(d*j) ∣ Descent.denominator (D p) j := by
  obtain ⟨E,K,M,hK,hM,step⟩ := h
  refine ⟨E,K,M,hK,hM,?_⟩
  intro p hp hMp j
  obtain ⟨num,den,move,div⟩ := step p hp hMp
  refine ⟨Dyn.iter_scaled num j,den.denominator j,?_,dvd_denominator div j⟩
  intro n hn hwin
  let q (m : ℕ) := (D p).eval (m:ℤ)
  have ev : (Descent.denominator (D p) j).eval (n:ℤ) = prodAt q n j := by
    simp [q,Descent.denominator,eval_prod,eval_comp,prodAt]
  have each (m : ℕ) (hm : n ≤ m) (hj : m < n+j) :=
    move m (hn.trans hm) ((Nat.mul_le_mul_left K hj).trans hwin)
  rw [ev]
  exact ⟨Joint.prod_exact hp (fun m hm hj => (each m hm hj).1),
    Dyn.iter_vec (q := q) (v := fun m => window a k (r p*m))
      (fun m hm hj => (each m hm hj).2)⟩

/-- The ordinary sequence uses the stride one. A split leading
coefficient is sufficient since its nonzero linear factors are units
on a short initial interval, beyond the fixed starting index. -/
theorem single_b_of_recurrence {b : ℕ → ℕ} {k d N : ℕ} (q : ℕ → Polynomial ℤ)
    (hk : 0 < k) (h : Endpoint d (fun n : ℕ => (q k).eval (n:ℤ)))
    (recB : ∀ n ≥ N, (q k).eval (n:ℤ) ≠ 0 ∧
      ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * (b (n+i):ℤ) = 0) :
    ∃ T D, OneStep b (fun _ => 1) k 0 T D := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k =>
    obtain ⟨A,hA,units⟩ := h.bounds (M := N) (fun m hm => (recB m hm).1)
    let T := Companion.mat k q
    let f (x : Fin (k+1) × Fin (k+1)) := (T x.1 x.2).natDegree
    let E := max (q (k+1)).natDegree (Finset.univ.sup f)
    refine ⟨fun _ => T,fun _ => q (k+1),E,A,A+N,hA,by omega,?_⟩
    intro p hp hMp
    refine ⟨fun i j => Scaled.of_degree p ?_,Scaled.of_degree p (le_max_left _ _),
      ?_,by rw [pow_zero]; exact one_dvd _⟩
    · exact (Finset.le_sup (f := f) (Finset.mem_univ (i,j))).trans (le_max_right _ _)
    intro n hn hwin
    have hn' : N ≤ n := by omega
    refine ⟨(units p hp (by omega)).1 n hn'
      ((Nat.mul_le_mul_left A (Nat.le_succ n)).trans hwin),?_⟩
    dsimp only [T]
    rw [one_mul,one_mul,show (Companion.mat k q).map (eval (n:ℤ)) = _
      from Companion.map_mat k q (evalRingHom (n:ℤ))]
    exact Companion.shift k n (fun i => (q i).eval (n:ℤ)) (fun i => (b i:ℤ)) (recB n hn').2


/-- At every prescribed linear loss rate there is an initial testing
range of at least the prescribed scale outside an exceptional set
of primes with summable reciprocal mass. -/
def Stable (a : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ d T D, OneStep a id k d T D ∧
    ∀ C : ℕ, 0 < C → ∃ bad : ℕ → Prop, Summable (mass bad) ∧
      ∃ M : ℕ, ∀ p : ℕ, p.Prime → M ≤ p → ¬bad p →
        ∃ l : ℕ, C ≤ l ∧ ∀ j ≤ l, ∀ i r,
          Opt.π p^(d*j) ∣ Opt.π p^(l/C) * Dyn.iter (T p) j i r

end SameGame.Arithmetic
