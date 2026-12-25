module

public import SameGame.Descent
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-!
# Simultaneous elimination at a prime

Use shifts of an integer recurrence of coefficient degree d. Add one
row per shift from the polynomial (X^p - X)^s. Eliminate all coefficients
of degrees d through ps. If the leading polynomial does not split,
the last nonzero shift modulo p certifies the output is primitive.
-/

namespace SameGame.FermatRows
open Polynomial Finset
noncomputable section

abbrev P := Polynomial ℤ

def shift (i : ℕ) (q : P) := q.comp (X+C (i:ℤ))
def red (p : ℕ) (q : P) := q.map (Int.castRingHom (ZMod p))
def test (p s : ℕ) : P := (X ^ p - X)^s

theorem deg_shift (i : ℕ) (q : P) : (shift i q).natDegree = q.natDegree := by
  rw [shift,natDegree_comp,natDegree_X_add_C,mul_one]

theorem eval_shift (n i : ℕ) (q : P) :
    (shift i q).eval (n:ℤ) = q.eval ((n+i:ℕ):ℤ) := by
  simp [shift,eval_comp]

theorem eval_test {p : ℕ} (hp : p.Prime) (s : ℕ) (n : ℕ) :
    (p:ℤ)^s ∣ (test p s).eval (n:ℤ) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [test,eval_pow,eval_sub,eval_pow,eval_X]
  apply pow_dvd_pow_of_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [ZMod.pow_card]

theorem red_shift (p i : ℕ) (q : P) :
    red p (shift i q) = (red p q).comp (X+C (i:ZMod p)) := by
  simp [red, shift, map_comp]

theorem leading {p : ℕ} [Fact p.Prime] {q : P}
    (hq : red p q ≠ 0) (bad : ¬ Splits (red p q))
    (i s : ℕ) (c : ℤ) (r : P)
    (he : red p (C c * shift i (test p s) + r * shift i q) = 0) :
    (c : ZMod p) = 0 ∧ red p r = 0 := by
  have hp : p.Prime := Fact.out
  have eq : C (c:ZMod p) * red p (shift i (test p s)) +
      red p r * red p (shift i q) = 0 := by
    simpa only [red, Polynomial.map_add, Polynomial.map_mul, map_C, Int.coe_castRingHom] using he
  have nz : red p (shift i q) ≠ 0 := by
    rw [red_shift, comp_X_add_C_ne_zero_iff]
    exact hq
  by_cases hc : (c:ZMod p) = 0
  · rw [hc,map_zero,zero_mul,zero_add] at eq
    exact ⟨hc,(mul_eq_zero.mp eq).resolve_right nz⟩
  exfalso
  have df : red p (shift i q) ∣ C (c:ZMod p) * red p (shift i (test p s)) := by
    rw [eq_neg_of_add_eq_zero_left eq]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have nt : red p (test p s) = (X^p-X)^s := by simp [red,test]
  have nn : red p (shift i (test p s)) ≠ 0 := by
    rw [red_shift,comp_X_add_C_ne_zero_iff,nt]
    apply pow_ne_zero
    intro h
    have h' := congrArg natDegree (sub_eq_zero.mp h)
    simp at h'
    exact hp.ne_one h'
  apply bad
  apply (splits_iff_comp_splits_of_degree_eq_one (g := X+C (i:ZMod p)) (degree_X_add_C _)).mpr
  rw [← red_shift]
  refine Splits.of_dvd ?_ (mul_ne_zero (C_ne_zero.mpr hc) nn) df
  rw [red_shift,nt]
  exact (Splits.C _).mul (((GaloisField.splits_zmod_X_pow_sub_X p).pow s).comp_X_add_C _)


variable {k J p L s N d : ℕ} {q : ℕ → P} {a : ℕ → ℤ}

def atom (p s k : ℕ) (q : ℕ → P) (i : ℕ) (u : Option (Fin (L+1))) (l : ℕ) : P :=
  match u with
  | none => if l = i+k then shift i (test p s) else 0
  | some h => if i ≤ l ∧ l ≤ i+k then X^h.val * shift i (q (l-i)) else 0

theorem atom_bound (hp : p.Prime) (size : L + d = p*s)
    (deg : ∀ i ≤ k, (q i).natDegree ≤ d)
    (i l : ℕ) (u : Option (Fin (L+1))) :
    (atom p s k q i u l).natDegree ≤ p*s := by
  cases u with
  | none =>
    simp only [atom]
    split
    · rw [deg_shift,test,natDegree_pow,mul_comm]
      apply Nat.mul_le_mul_right
      refine (natDegree_sub_le _ _).trans ?_
      simpa using hp.one_lt.le
    · simp
  | some h =>
    simp only [atom]
    split
    · next h' =>
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_pow,deg_shift,← size]
      exact Nat.add_le_add (by omega) (deg _ (by omega))
    · simp

theorem atom_eval (hp : p.Prime)
    (recA : ∀ n ≥ N, ∑ j ∈ range (k+1), (q j).eval (n:ℤ) * a (n+j) = 0)
    (i : Fin J) (u : Option (Fin (L+1))) {n : ℕ} (hn : N ≤ n) :
    (p:ℤ)^s ∣ ∑ l : Fin (J+k), (atom p s k q i.val u l.val).eval (n:ℤ) * a (n+l.val) := by
  cases u with
  | none =>
    let t : Fin (J+k) := ⟨i.val+k, by omega⟩
    rw [Finset.sum_eq_single t]
    · simp only [atom,t,if_true,eval_shift]
      exact dvd_mul_of_dvd_left (eval_test hp _ _) _
    · intro l _ hne
      simp [atom, show l.val ≠ i.val+k from fun he => hne (Fin.ext he)]
    · simp
  | some h =>
    let F (l : ℕ) := (atom p s k q i.val (some h) l).eval (n:ℤ) * a (n+l)
    change (p:ℤ)^s ∣ ∑ l : Fin (J+k), F l.val
    rw [Fin.sum_univ_eq_sum_range]
    have eq : ∑ l ∈ range (J+k), F l = ∑ l ∈ Ico i.val (i.val+(k+1)), F l := by
      symm
      apply Finset.sum_subset
      · intro l hl
        simp only [mem_Ico] at hl
        rw [mem_range]; omega
      · intro l _ hl
        rw [mem_Ico] at hl
        simp [F,atom,show ¬(i.val ≤ l ∧ l ≤ i.val+k) by omega]
    rw [eq,sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have ee : ∑ j ∈ range (k+1), F (i.val+j) = (n:ℤ)^h.val *
        ∑ j ∈ range (k+1), (q j).eval ((n+i.val:ℕ):ℤ) * a (n+i.val+j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      simp only [F,atom, if_pos (show i.val ≤ i.val+j ∧ i.val+j ≤ i.val+k by omega),
        Nat.add_sub_cancel_left, eval_mul, eval_pow, eval_X, eval_shift, Nat.add_assoc, mul_assoc]
    rw [ee, recA _ (by omega), mul_zero]
    exact dvd_zero _


def mix (p s k : ℕ) (q : ℕ → P)
    (g : Fin J × Option (Fin (L+1)) → ℤ) (l : ℕ) : P :=
  ∑ v, C (g v) * atom p s k q v.1.val v.2 l

theorem mix_ne [Fact p.Prime] (hq : red p (q k) ≠ 0)
    (bad : ¬ Splits (red p (q k)))
    (g : Fin J × Option (Fin (L+1)) → ℤ)
    (non : ∃ v, ¬ (p:ℤ) ∣ g v) (s : ℕ) :
    ∃ l : Fin (J+k), red p (mix p s k q g l.val) ≠ 0 := by
  classical
  let I := univ.filter (fun i : Fin J => ∃ u, ¬ (p:ℤ) ∣ g (i,u))
  obtain ⟨v,hv⟩ := non
  have nn : I.Nonempty := ⟨v.1,mem_filter.mpr ⟨mem_univ _,v.2,hv⟩⟩
  let i := I.max' nn
  let l := i.val+k
  refine ⟨⟨l, by dsimp [l]; omega⟩,?_⟩
  intro zero
  change red p (mix p s k q g l) = 0 at zero
  unfold mix red at zero
  rw [Fintype.sum_prod_type,Polynomial.map_sum,Finset.sum_eq_single i] at zero
  · let f (h : Fin (L+1)) := g (i,some h)
    have eq : ∑ u, C (g (i,u)) * atom p s k q i.val u l =
        C (g (i,none)) * shift i.val (test p s) +
        Descent.make f * shift i.val (q k) := by
      rw [Fintype.sum_option,Descent.make,Finset.sum_mul]
      simp only [l,atom,if_true,Nat.le_add_right,le_refl,and_self,
        Nat.add_sub_cancel_left,f,mul_assoc]
    rw [eq] at zero
    obtain ⟨h1,h2⟩ := leading hq bad i.val s _ _ zero
    obtain ⟨u,hu⟩ := (mem_filter.mp (I.max'_mem nn)).2
    apply hu
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    cases u with
    | none => exact h1
    | some j =>
      have ht := congrArg (fun z => Polynomial.coeff z j.val) h2
      simpa only [red,coeff_map,Int.coe_castRingHom,Descent.coeff_make,coeff_zero,f] using ht
  · intro j _ ne
    rw [Polynomial.map_sum]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hj : j < i
    · have ha : atom p s k q j.val u l = 0 := by
        cases u <;> simp [atom,l,show i.val ≠ j.val by omega,show i.val + k ≠ j.val + k by omega,
          show ¬(i.val+k ≤ j.val+k) by omega]
      rw [ha,mul_zero,Polynomial.map_zero]
    have hd : (p:ℤ) ∣ g (j,u) := by
      refine Classical.byContradiction (fun hnd => ?_)
      have le : j ≤ i := I.le_max' _ (mem_filter.mpr ⟨mem_univ _, u,hnd⟩)
      exact ne (le_antisymm le (le_of_not_gt hj))
    simp only [Polynomial.map_mul,map_C,Int.coe_castRingHom, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd,map_zero,zero_mul]
  · simp


theorem eliminate [Fact p.Prime] (hd : 0 < d) (size : d ≤ p*s)
    (deg : ∀ i ≤ k, (q i).natDegree ≤ d)
    (recA : ∀ n ≥ N, ∑ i ∈ Finset.range (k+1), (q i).eval (n:ℤ) * a (n+i) = 0)
    (hq : red p (q k) ≠ 0)
    (bad : ¬ Splits (red p (q k))) :
    ∃ B : Fin (k*(p*s-d+1)+1+k) → Polynomial ℤ,
      (∀ j, (B j).natDegree < d) ∧ (∃ j, red p (B j) ≠ 0) ∧
      ∀ n ≥ N, (p:ℤ)^s ∣ ∑ j, (B j).eval (n:ℤ) * a (n+j.val) := by
  let L := p*s-d
  let J := k*(L+1)+1
  have hp : p.Prime := Fact.out
  let A (u : Fin J × Option (Fin (L+1))) (v : Fin (J+k) × Fin (L+1)) :=
    (atom p s k q u.1.val u.2 v.1.val).coeff (d+v.2.val)
  have hdim : Fintype.card (Fin (J+k) × Fin (L+1)) <
      Fintype.card (Fin J × Option (Fin (L+1))) := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
    unfold J
    exact Nat.lt_of_succ_le (by apply le_of_eq; rw [Nat.succ_eq_add_one]; ring)
  obtain ⟨g,hg,hne⟩ := Descent.primitive_relation A hdim p hp
  refine ⟨fun l => mix p s k q g l.val, ?_, mix_ne hq bad g hne s, ?_⟩
  · intro j
    refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr ?_) (Nat.sub_lt hd Nat.one_pos)
    intro t ht
    by_cases high : p*s < t
    · apply coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) high
      intro u _
      exact (natDegree_C_mul_le _ _).trans (atom_bound hp (Nat.sub_add_cancel size) deg _ _ _)
    have e := hg (j,⟨t-d, by unfold L; omega⟩)
    simp only [mix,finsetSum_coeff,coeff_C_mul]
    simpa only [A, show d+(t-d)=t by omega] using e
  · intro n hn
    simp only [mix,eval_finsetSum,eval_mul,eval_C,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.dvd_sum
    intro v _
    rw [← Finset.mul_sum]
    exact dvd_mul_of_dvd_right (atom_eval hp recA v.1 v.2 hn) _

end
end SameGame.FermatRows
