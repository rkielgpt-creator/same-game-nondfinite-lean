module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Binomial expansion of integer-valued polynomials

Integrate the expansion of the first difference, using Pascal's formula.
We keep a fixed, explicit integer denominator throughout.
-/
namespace SameGame.Arithmetic.Mahler

open Polynomial

private theorem diff_degree (P : ℤ[X]) {d : ℕ} (hd : 0 < d) (hb : P.natDegree ≤ d) :
    (taylor 1 P - P).natDegree < d := by
  have deg := natDegree_sub_le (taylor 1 P) P
  rw [natDegree_taylor,max_self] at deg
  by_contra! h
  have he := le_antisymm deg (hb.trans h)
  have nz : taylor 1 P - P ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at h
    omega
  have hn := leadingCoeff_ne_zero.mpr nz
  rw [← coeff_natDegree,he,coeff_sub,coeff_natDegree,← natDegree_taylor P (1:ℤ),
    coeff_natDegree,taylor_apply,leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),
    (monic_X_add_C _).leadingCoeff] at hn
  simp at hn

/-- A polynomial of degree below D, integral after division by b at all
natural arguments, is an integral sum of the first D binomial functions. -/
theorem expansion {D : ℕ} (P : ℤ[X]) (b : ℤ) (hd : P.natDegree < D)
    (h : ∀ n : ℕ, b ∣ P.eval (n:ℤ)) :
    ∃ v : Fin D → ℤ, ∀ n : ℕ, P.eval (n:ℤ) =
      b * ∑ i, v i * (n.choose i.val : ℤ) := by
  induction D generalizing P with
  | zero => omega
  | succ d ih =>
    obtain ⟨a,ha⟩ := h 0
    by_cases he : d = 0
    · subst d
      have eq := eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega)
      rw [eq,eval_C] at ha
      refine ⟨fun _ => a,?_⟩
      intro n
      rw [eq,eval_C,ha]
      simp
    let Q := taylor 1 P - P
    have eq (n : ℕ) : Q.eval (n:ℤ) = P.eval ((n+1:ℕ):ℤ) - P.eval (n:ℤ) := by
      simp [Q,taylor_eval]
    obtain ⟨w,hw⟩ := ih Q (diff_degree P (by omega) (by omega)) (fun n => by
      rw [eq]
      exact dvd_sub (h _) (h _))
    refine ⟨Fin.cons a w,?_⟩
    intro n
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ,Fin.val_zero,Fin.val_succ,Nat.choose_zero_right,
      Nat.cast_one,mul_one]
    induction n with
    | zero =>
      simpa using ha
    | succ n hn =>
      have e := eq n
      rw [hw] at e
      simp only [Nat.cast_add] at e
      simp only [Nat.choose_succ_succ,Nat.cast_add,mul_add,Finset.sum_add_distrib]
      rw [show P.eval ((n:ℤ)+((1:ℕ):ℤ)) =
        b * (∑ i, w i * (n.choose i.val : ℤ)) + P.eval (n:ℤ) from
          (sub_eq_iff_eq_add.mp e.symm), hn]
      ring

end SameGame.Arithmetic.Mahler
