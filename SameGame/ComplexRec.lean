module

public import SameGame.Results
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# Descent of eventual recurrences over the complex numbers

All coefficient equations are integer linear relations among finitely
many scalars. Choose a rational coordinate detecting a coefficient of
the last shift, then clear the common denominator once.
-/
namespace SameGame
open Polynomial

theorem complex_recurrence_pRecursive {u : ℕ → ℕ} {h : ℕ} {q : ℕ → Polynomial ℂ}
    (lead : q h ≠ 0) {N : ℕ} (recU : ∀ n : ℕ, N ≤ n →
      ∑ i ∈ Finset.range (h+1), (q i).eval (n:ℂ) * (u (n+i) : ℂ) = 0) :
    PRecursive u := by
  classical
  let T := (Finset.range (h+1)).sigma fun i => (q i).support
  let c (t : Σ _ : ℕ, ℕ) := (q t.1).coeff t.2
  obtain ⟨j,hj⟩ := support_nonempty.mpr lead
  have hm : (⟨h,j⟩ : Σ _ : ℕ, ℕ) ∈ T :=
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hj⟩
  obtain ⟨a,ha,hproj⟩ := Differential.descend T c ⟨h,j⟩ hm (mem_support_iff.mp hj)
  let Q (i : ℕ) := ∑ b ∈ (q i).support, C (a ⟨i,b⟩) * X^b
  refine ⟨h,Q,?_,N,?_⟩
  · have hcoeff : (Q h).coeff j = a ⟨h,j⟩ := by
      simp [Q, finsetSum_coeff, coeff_C_mul_X_pow, hj]
    intro hz
    exact ha (by rw [← hcoeff,hz,coeff_zero])
  · intro n hn
    let x (t : Σ _ : ℕ, ℕ) : ℤ := (n:ℤ)^t.2 * u (n+t.1)
    have e : ∑ t ∈ T, c t * (x t : ℂ) = 0 := by
      rw [Finset.sum_sigma, ← recU n hn]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
      simp only [x,c,Int.cast_mul,Int.cast_natCast,Int.cast_pow,mul_assoc]
    have f := hproj x e
    rw [Finset.sum_sigma] at f
    simpa only [Q, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C,
      Finset.sum_mul, mul_assoc, x] using f

theorem no_complex_recurrence {s : ℕ} (hs : 3 ≤ s) :
    ¬ ∃ (h : ℕ) (q : ℕ → Polynomial ℂ), q h ≠ 0 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ i ∈ Finset.range (h+1), (q i).eval (n:ℂ) * (W s (n+i) : ℂ) = 0 := by
  rintro ⟨_,_,hlead,_,he⟩
  exact not_pRecursive hs (complex_recurrence_pRecursive hlead he)

end SameGame
