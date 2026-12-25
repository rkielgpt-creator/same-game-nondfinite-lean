module

public import SameGame.Fundamental
public import SameGame.Specialization
public import SameGame.EndpointProof

@[expose] public section

/-!
# Iterated block transitions and data for one sequence
-/
namespace SameGame.Arithmetic
open Polynomial Matrix

theorem Scaled.translate {p E : ℕ} {P : Polynomial ℤ} (h : Scaled p E P) :
    Scaled p E (P.comp (X+1)) := by
  rw [P.as_sum_range_C_mul_X_pow, sum_comp]
  apply Scaled.sum
  intro i _
  rw [mul_comp, C_comp, pow_comp, X_comp]
  intro j
  rw [coeff_C_mul]
  by_cases hi : j ≤ i
  · exact dvd_mul_of_dvd_left
      ((pow_dvd_pow _ (Nat.sub_le_sub_right hi E)).trans (h i)) _
  · have deg : ((X+1 : Polynomial ℤ)^i).natDegree < j := by
      rw [natDegree_pow, ← C_1, natDegree_X_add_C, mul_one]
      omega
    simp [coeff_eq_zero_of_natDegree_lt deg]

theorem prodAt_zero (f : ℕ → ℤ) (n : ℕ) : prodAt f n 0 = 1 := by simp [prodAt]
theorem prodAt_succ (f : ℕ → ℤ) (n j : ℕ) :
    prodAt f n (j+1) = f n * prodAt f (n+1) j := by
  simp only [prodAt, Finset.prod_range_succ', Nat.add_zero]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => by rw [show n+(i+1) = n+1+i by omega])

theorem prodAt_add (f : ℕ → ℤ) (n j : ℕ) :
    prodAt f n (j+1) = prodAt f n j * f (n+j) := Finset.prod_range_succ _ _

namespace Dyn
variable {k l : ℕ}

noncomputable def iter (P : Sq k (Polynomial ℤ)) : ℕ → Sq k (Polynomial ℤ)
  | 0 => 1
  | j+1 => ((iter P j).map (fun f => f.comp (X+1))) * P

@[simp] theorem iter_one (P : Sq k (Polynomial ℤ)) : iter P 1 = P := by
  rw [iter, iter, Matrix.map_one _ (by simp) (by simp), one_mul]

theorem iter_scaled {P : Sq k (Polynomial ℤ)} {p E : ℕ}
    (hP : ∀ i r, Scaled p E (P i r)) (j : ℕ) (i r : Fin k) :
    Scaled p (E*j) (iter P j i r) := by
  induction j generalizing i r with
  | zero =>
    rw [iter, Matrix.one_apply]
    split <;> exact Scaled.of_degree p (by simp)
  | succ j ih =>
    rw [iter, Matrix.mul_apply, Nat.mul_succ]
    apply Scaled.sum
    intro x _
    exact (ih i x).translate.mul (hP x r)

theorem iter_eval_succ (P : Sq k (Polynomial ℤ)) (n j : ℕ) :
    (iter P (j+1)).map (eval (n:ℤ)) =
      ((iter P j).map (eval ((n+1:ℕ):ℤ))) * (P.map (eval (n:ℤ))) := by
  rw [iter, show eval (n:ℤ) = ⇑(evalRingHom (n:ℤ)) from rfl, Matrix.map_mul (f := evalRingHom (n:ℤ))]
  congr 1
  ext i r
  simp only [map_apply, show ⇑(evalRingHom (n:ℤ)) = eval (n:ℤ) from rfl,
    eval_comp, eval_add, eval_X, eval_one, Nat.cast_add, Nat.cast_one]

theorem iter_vec {P : Sq k (Polynomial ℤ)} {n j : ℕ} {q : ℕ → ℤ}
    {v : ℕ → Fin k → ℤ}
    (step : ∀ m, n ≤ m → m < n+j → P.map (eval (m:ℤ)) *ᵥ v m = q m • v (m+1)) :
    (iter P j).map (eval (n:ℤ)) *ᵥ v n = prodAt q n j • v (n+j) := by
  induction j generalizing n with
  | zero => rw [iter, Matrix.map_one _ eval_zero eval_one, one_mulVec, prodAt_zero, one_smul, Nat.add_zero]
  | succ j ih =>
    have hs := ih (n := n+1) (fun m hm h => step m (by omega) (by omega))
    rw [iter_eval_succ, ← mulVec_mulVec, step n le_rfl (by omega),
      mulVec_smul, hs, smul_smul, prodAt_succ, show n+1+j=n+(j+1) from by omega]

theorem iter_mat {P : Sq k (Polynomial ℤ)} {n j : ℕ} {q : ℕ → ℤ}
    {U : ℕ → Sq k ℤ}
    (step : ∀ m, n ≤ m → m < n+j → P.map (eval (m:ℤ)) * U m = q m • U (m+1)) :
    (iter P j).map (eval (n:ℤ)) * U n = prodAt q n j • U (n+j) := by
  induction j generalizing n with
  | zero => rw [iter, Matrix.map_one _ eval_zero eval_one, one_mul, prodAt_zero, one_smul, Nat.add_zero]
  | succ j ih =>
    have hs := ih (n := n+1) (fun m hm h => step m (by omega) (by omega))
    rw [iter_eval_succ, mul_assoc, step n le_rfl (by omega),
      Matrix.mul_smul, hs, smul_smul, prodAt_succ, show n+1+j=n+(j+1) from by omega]

end Dyn

theorem Exact.mul_not_dvd {a b p : ℕ} {x y : ℤ} (hp : p.Prime)
    (hx : ¬ (p:ℤ)^(a+1) ∣ x) (hy : ¬ (p:ℤ)^(b+1) ∣ y) :
    ¬ (p:ℤ)^(a+b+1) ∣ x*y := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  induction a generalizing x with
  | zero =>
    rw [Nat.zero_add]
    simp only [zero_add, pow_one] at hx
    exact fun h => hy (hpr.pow_dvd_of_dvd_mul_left _ hx h)
  | succ a ih =>
    by_cases hpx : (p:ℤ) ∣ x
    · obtain ⟨x,rfl⟩ := hpx
      rw [pow_succ' _ (a+1), mul_dvd_mul_iff_left hpr.ne_zero] at hx
      rw [mul_assoc, show a+1+b+1=a+b+1+1 by omega, pow_succ', mul_dvd_mul_iff_left hpr.ne_zero]
      exact ih hx
    · intro h
      apply hy
      exact hpr.pow_dvd_of_dvd_mul_left _ hpx
        ((pow_dvd_pow _ (by omega : b+1 ≤ a+1+b+1)).trans h)

end SameGame.Arithmetic
