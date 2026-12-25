module

public import SameGame.Block
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Degree estimates and specialization, Sections 7.4 and 7.5

All calculations are over integer polynomials with explicit divisibility conditions.
-/

namespace SameGame.Arithmetic
open Polynomial Matrix

namespace Scaled

variable {p E F : ℕ} {P Q : Polynomial ℤ}

theorem comp_scale (p : ℕ) (P : Polynomial ℤ) :
    Scaled p 0 (P.comp (C (p:ℤ) * X)) := by
  intro i
  rw [comp_C_mul_X_coeff, Nat.sub_zero]
  exact dvd_mul_left _ _

theorem of_degree (p : ℕ) (h : P.natDegree ≤ E) : Scaled p E P := by
  intro i
  by_cases hi : i ≤ E
  · simp [Nat.sub_eq_zero_of_le hi]
  · simp [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h (lt_of_not_ge hi))]

theorem mono (h : Scaled p E P) (hEF : E ≤ F) : Scaled p F P := by
  intro i
  exact (pow_dvd_pow _ (Nat.sub_le_sub_left hEF i)).trans (h i)

theorem add (hP : Scaled p E P) (hQ : Scaled p E Q) : Scaled p E (P+Q) := by
  intro i
  rw [coeff_add]
  exact dvd_add (hP i) (hQ i)

theorem mul (hP : Scaled p E P) (hQ : Scaled p F Q) : Scaled p (E+F) (P*Q) := by
  intro i
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have h := Finset.mem_antidiagonal.mp hx
  refine (pow_dvd_pow (p : ℤ) (show i-(E+F) ≤ (x.1-E)+(x.2-F) by omega)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (hP _) (hQ _)

theorem sum {ι : Type*} {S : Finset ι} {f : ι → Polynomial ℤ}
    (hf : ∀ i ∈ S, Scaled p E (f i)) : Scaled p E (∑ i ∈ S, f i) := by
  intro j
  rw [finsetSum_coeff]
  exact Finset.dvd_sum (fun i hi => hf i hi j)

theorem prod {ι : Type*} {S : Finset ι} {f : ι → Polynomial ℤ}
    (hf : ∀ i ∈ S, Scaled p E (f i)) : Scaled p (S.card*E) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact of_degree p (by simp)
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, Finset.prod_insert hi, mul_comm (f i)]
    exact (ih (fun j hj => hf _ <| Finset.mem_insert_of_mem hj)).mul
      (hf _ <| Finset.mem_insert_self _ _)

theorem det {t : ℕ} {V : Matrix (Fin t) (Fin t) (Polynomial ℤ)}
    (hV : ∀ i j, Scaled p E (V i j)) : Scaled p (t*E) V.det := by
  rw [Matrix.det_apply']
  apply sum
  intro σ _
  have hprod : Scaled p (t*E) (∏ i, V (σ i) i) := by
    simpa using prod (S := Finset.univ) (f := fun i => V (σ i) i)
      (fun i _ => hV (σ i) i)
  have hsign : Scaled p 0 (↑↑(Equiv.Perm.sign σ) : Polynomial ℤ) := by
    apply of_degree
    simp
  simpa only [zero_add] using hsign.mul hprod

end Scaled

/-- Any nonzero polynomial of degree at most H < p has a nonroot
in every interval of H+1 consecutive integers. -/
theorem interval_nonroot {p H : ℕ} (hp : p.Prime) (bound : H < p)
    {P : Polynomial (ZMod p)} (hP : P ≠ 0) (hH : P.natDegree ≤ H) (s : ℕ) :
    ∃ n : ℕ, s ≤ n ∧ n ≤ s+H ∧ P.eval (n : ZMod p) ≠ 0 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  by_contra! h
  have hm : (Finset.range (H+1)).card ≤ P.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun i => ((s+i : ℕ) : ZMod p))
    · intro i hi
      have := Finset.mem_range.mp hi
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr
        (h _ (by omega) (by omega)))
    · intro i hi j hj he
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      simp only [Nat.cast_add, add_right_inj] at he
      exact (ZMod.val_natCast_of_lt (show i < p by omega)).symm.trans
        ((congrArg ZMod.val he).trans (ZMod.val_natCast_of_lt (by omega)))
  rw [Finset.card_range] at hm
  exact Nat.not_succ_le_self H
    (hm.trans (P.roots.toFinset_card_le.trans ((card_roots' P).trans hH)))

/-- Coefficient valuation h is attained at some integer in a window
of fixed length, even for polynomials of unbounded degree. -/
theorem Scaled.specialize {p E h : ℕ} (hp : p.Prime) (bound : E+h < p)
    {P : Polynomial ℤ} (hP : Scaled p E P)
    (lo : C ((p:ℤ)^h) ∣ P) (hi : ¬ C ((p:ℤ)^(h+1)) ∣ P) (s : ℕ) :
    ∃ n : ℕ, s ≤ n ∧ n ≤ s+(E+h) ∧ ¬ (p:ℤ)^(h+1) ∣ P.eval (n:ℤ) := by
  obtain ⟨Q,rfl⟩ := lo
  let f := Int.castRingHom (ZMod p)
  have nz : Q.map f ≠ 0 := by
    intro hz
    apply hi
    rw [pow_succ, map_mul]
    apply mul_dvd_mul_left
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f (Q.coeff i) = 0
    rw [← coeff_map, hz, coeff_zero]
  have hpn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have deg : (Q.map f).natDegree ≤ E+h := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi'
    rw [coeff_map]
    change (Q.coeff i : ZMod p) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hd := (pow_dvd_pow (p:ℤ) (show h+1 ≤ i-E by omega)).trans (hP i)
    rw [pow_succ, coeff_C_mul, mul_dvd_mul_iff_left (pow_ne_zero h hpn)] at hd
    exact hd
  obtain ⟨n,hn,hn',hval⟩ := interval_nonroot hp bound nz deg s
  refine ⟨n,hn,hn',?_⟩
  rw [eval_mul, eval_C, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero h hpn)]
  intro hd
  apply hval
  rw [show (n:ZMod p) = f (n:ℤ) from by simp [f], eval_map, eval₂_at_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd

end SameGame.Arithmetic
