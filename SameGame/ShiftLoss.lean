module

public import SameGame.Descent
public import SameGame.Dynamics
public import SameGame.Optimal

@[expose] public section

/-!
# Extracting polynomial congruences from losses in a block transition

Take a step matrix P and its denominator q for an integral trajectory v.
If some entry of the j-block product at p*t loses more than s+deg(q)^2
powers of p, every residue class gives a primitive row congruence modulo
p^s. Removing a prefix of length < p consumes at most deg(q)^2 powers.
Truncation keeps degree at most j*deg(q)^2. An extra factor X makes
the identity valid even at t = 0 where the recurrence need not hold.
-/
namespace SameGame.ShiftLoss
open Polynomial Matrix Arithmetic
open Arithmetic.Opt (Mat Poly π)
open Descent (denominator)

variable {k p j s d M : ℕ} {q : Polynomial ℤ} {P : Mat k} {v : ℕ → Fin k → ℤ}
noncomputable section

/-- Some entry loses strictly more than s powers of p at the Gauss valuation. -/
def Loss (P : Mat k) (q : Polynomial ℤ) (p j s : ℕ) : Prop :=
  ∃ δ : ℕ, (π p)^δ ∣ (denominator q (j*p)).comp (C (p:ℤ)*X) ∧
    ∃ i b, ¬ (π p)^δ ∣ (π p)^s * ((Dyn.iter P (j*p) i b).comp (C (p:ℤ)*X))

theorem mono {s' : ℕ} (h : Loss P q p j s) (hs : s' ≤ s) : Loss P q p j s' := by
  obtain ⟨d,hd,i,b,hn⟩ := h
  exact ⟨d,hd,i,b,fun hx => hn (hx.trans (mul_dvd_mul_right (pow_dvd_pow _ hs) _))⟩
theorem iter_add (P : Mat k) (r l : ℕ) :
    Dyn.iter P (r+l) =
      (Dyn.iter P l).map (compRingHom (X+C (r:ℤ))) * Dyn.iter P r := by
  induction r with
  | zero =>
    rw [zero_add, show Dyn.iter P 0 = 1 by rw [Dyn.iter], Matrix.mul_one]
    apply Matrix.ext
    intro i b
    change _ = (Dyn.iter P l i b).comp (X + C ((0:ℕ):ℤ))
    simp
  | succ r ih =>
    rw [Nat.succ_add, Dyn.iter, ih, show Dyn.iter P (r+1) = ((Dyn.iter P r).map (fun f => f.comp (X+1))) * P by rw [Dyn.iter]]
    let tr := compRingHom (X+1 : Poly)
    change ((_ : Mat k) * (_ : Mat k)).map tr * P = _ * ((Dyn.iter P r).map tr * P)
    rw [Matrix.map_mul, ← Matrix.mul_assoc]
    congr 2
    apply Matrix.ext
    intro i b
    change ((Dyn.iter P l i b).comp (X + C (r:ℤ))).comp (X+1) =
      (Dyn.iter P l i b).comp (X + C ((r+1:ℕ):ℤ))
    rw [comp_assoc, add_comp, X_comp, C_comp]
    simp [add_assoc, add_comm, add_left_comm]

theorem den_add (q : Poly) (r l : ℕ) :
    denominator q (r+l) =
      denominator q r * (denominator q l).comp (X + C (r:ℤ)) := by
  simp only [denominator, Finset.prod_range_add, prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [comp_assoc, add_comp, X_comp, C_comp]
  simp [add_assoc]

theorem upper (hp : p.Prime) (hq : ¬ (p:ℤ) ∣ q.leadingCoeff) (j : ℕ) :
    ¬ (π p)^(j*q.natDegree^2+1) ∣ (denominator q (j*p)).comp (C (p:ℤ)*X) := by
  rw [Opt.π, ← map_pow]
  exact denominator_bound q j p hp hq

theorem cut (hp : p.Prime) (hq : ¬ (p:ℤ) ∣ q.leadingCoeff) {r : ℕ} (hr : r < p) :
    ¬ (π p)^(q.natDegree^2+1) ∣ (denominator q r).comp (C (p:ℤ)*X) := by
  have h := upper hp hq 1
  rw [one_mul, one_mul, show denominator q p = denominator q (r+(p-r)) by rw [Nat.add_sub_of_le hr.le], den_add, mul_comp] at h
  exact fun hd => h (dvd_mul_of_dvd_left hd _)

theorem order (S : Poly) (hd : ¬ (π p)^(d+1) ∣ S) :
    ∃ u ≤ d, (π p)^u ∣ S ∧ ¬ (π p)^(u+1) ∣ S := by
  classical
  have e : ∃ n : ℕ, ¬ (π p)^n ∣ S := ⟨_,hd⟩
  have h := Nat.find_spec e
  have nz : Nat.find e ≠ 0 := by
    intro eq
    rw [eq,pow_zero] at h
    exact h (one_dvd S)
  refine ⟨Nat.find e - 1, Nat.sub_le_iff_le_add.mpr (Nat.find_min' e hd), ?_, ?_⟩
  · exact not_not.mp (Nat.find_min e (by omega))
  · rw [Nat.sub_add_cancel (by omega)]
    exact h

theorem add_product (P : Mat k) (p r l : ℕ) (i b : Fin k) :
    (Dyn.iter P (r+l) i b).comp (C (p:ℤ)*X) =
      ∑ c, ((Dyn.iter P l i c).comp (X+C (r:ℤ))).comp (C (p:ℤ)*X) *
        (Dyn.iter P r c b).comp (C (p:ℤ)*X) := by
  rw [iter_add, Matrix.mul_apply, sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comp]
  rfl

/-- A row with loss has a common numerator factor of bounded exponent. -/
theorem primitive {A : Fin k → Poly} {δ m : ℕ}
    (bad : ∃ b, ¬ (π p)^δ ∣ (π p)^m * A b) :
    ∃ u : ℕ, u + m < δ ∧ (∀ c, (π p)^u ∣ A c) ∧ ∃ c, ¬ (π p)^(u+1) ∣ A c := by
  classical
  obtain ⟨b,hb⟩ := bad
  have hm : m < δ := by
    by_contra! h
    exact hb (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  have ex : ∃ n : ℕ, ∃ c, ¬ (π p)^n ∣ A c := by
    refine ⟨δ-m,b,fun h => hb ?_⟩
    have := mul_dvd_mul_left (π p^m) h
    rw [← pow_add, Nat.add_sub_of_le hm.le] at this
    exact this
  have h := Nat.find_spec ex
  have nz : Nat.find ex ≠ 0 := by
    intro eq
    rw [eq,pow_zero] at h
    exact absurd h (by simp)
  have le : Nat.find ex ≤ δ-m := by
    refine Nat.find_min' ex ⟨b,fun h => hb ?_⟩
    have := mul_dvd_mul_left (π p^m) h
    rw [← pow_add, Nat.add_sub_of_le hm.le] at this
    exact this
  refine ⟨Nat.find ex - 1,by omega,?_,?_⟩
  · have hf := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
    push_neg at hf
    exact hf
  · rw [Nat.sub_add_cancel (by omega)]
    exact h

def translated (p r : ℕ) (U : Poly) := (U.comp (X + C (r:ℤ))).comp (C (p:ℤ)*X)

theorem residue (hp : p.Prime) (hq : ¬ (p:ℤ) ∣ q.leadingCoeff)
    (loss : Loss P q p j (s+q.natDegree^2)) {r : ℕ} (hr : r < p) :
    ∃ (l : ℕ) (i : Fin k) (u : ℕ), u + s ≤ j*q.natDegree^2 ∧
      (π p)^(u+s) ∣ translated p r (denominator q l) ∧
      (∀ c, (π p)^u ∣ translated p r (Dyn.iter P l i c)) ∧
      ∃ c, ¬ (π p)^(u+1) ∣ translated p r (Dyn.iter P l i c) := by
  obtain ⟨δ,hδ,i,b,hn⟩ := loss
  have hδ' : δ ≤ j*q.natDegree^2 := by
    by_contra! h
    exact upper hp hq j ((pow_dvd_pow _ h).trans hδ)
  have hpos : 0 < δ := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hn
    exact hn (one_dvd _)
  have hj : 0 < j := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at hδ'; omega)
  let l := j*p-r
  have hlen : j*p = r+l := (Nat.add_sub_of_le (hr.le.trans
    (Nat.le_mul_of_pos_left _ hj))).symm
  rw [hlen, add_product, Finset.mul_sum] at hn
  have hx : ∃ c, ¬ (π p)^δ ∣ (π p)^(s+q.natDegree^2) *
      translated p r (Dyn.iter P l i c) := by
    by_contra! h
    apply hn
    apply Finset.dvd_sum
    intro c _
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (h c) _
  obtain ⟨u,hu,hA,hB⟩ := primitive hx
  refine ⟨l,i,u,by omega,?_,hA,hB⟩
  obtain ⟨e,he,lo,hi⟩ := order _ (cut hp hq hr)
  rw [hlen, den_add, mul_comp] at hδ
  exact Opt.divide_exact (Opt.prime hp) lo hi
    ((pow_dvd_pow _ (show e + (u+s) ≤ δ by omega)).trans hδ)

theorem trunc {A U : Poly} {u : ℕ} (hp : p.Prime) (hs : u+s ≤ d)
    (hU : A.comp (C (p:ℤ)*X) = (π p)^u * U) :
    ∃ W : Poly, W.natDegree ≤ d ∧ (π p)^s ∣ U-W ∧ (π p) ∣ U-W := by
  let W := Descent.make (fun i : Fin (d+1) => U.coeff i.val)
  refine ⟨W,Descent.degree_make _,?_⟩
  suffices H : (π p)^(max s 1) ∣ U-W from
    ⟨(pow_dvd_pow _ (le_max_left _ _)).trans H,
      (show π p ∣ π p^(max s 1) from dvd_pow_self _ (by omega)).trans H⟩
  rw [Opt.π, ← map_pow]
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  rw [coeff_sub]
  rcases le_or_gt i d with h|h
  · have he : W.coeff i = U.coeff i :=
      Descent.coeff_make (fun j : Fin (d+1) => U.coeff j.val) ⟨i,by omega⟩
    rw [he, sub_self]
    exact dvd_zero _
  · have he : W.natDegree ≤ d := Descent.degree_make _
    rw [coeff_eq_zero_of_natDegree_lt (he.trans_lt h),sub_zero]
    have hdiv := (pow_dvd_pow (p:ℤ) (show u + max s 1 ≤ i by omega)).trans
      (Descent.scale_coeff A p i)
    rw [hU,Opt.π,← map_pow,coeff_C_mul,pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))] at hdiv
    exact hdiv

theorem translated_eval (p r : ℕ) (U : Poly) (t : ℕ) :
    (translated p r U).eval (t:ℤ) = U.eval ((p*t+r:ℕ):ℤ) := by
  simp [translated, eval_comp]

theorem eval_dvd {A : Poly} (h : (π p)^d ∣ A) (t : ℕ) : (p:ℤ)^d ∣ A.eval (t:ℤ) := by
  obtain ⟨W,hw⟩ := h
  rw [hw,eval_mul,eval_pow,Opt.π,eval_C]
  exact dvd_mul_right _ _

theorem nz_map {U : Poly} (h : ¬ π p ∣ U) :
    U.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro e
  apply h
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod p) (U.coeff i) = 0
  rw [← coeff_map, e, coeff_zero]

theorem dot (step : ∀ n ≥ M,
    P.map (eval (n:ℤ)) *ᵥ v n = q.eval (n:ℤ) • v (n+1))
    (l : ℕ) (i : Fin k) (n : ℕ) (hn : M ≤ n) :
    ∑ c, (Dyn.iter P l i c).eval (n:ℤ) * v n c =
      (denominator q l).eval (n:ℤ) * v (n+l) i := by
  have h := congrFun (Dyn.iter_vec (P := P) (n := n) (j := l)
    (q := fun m => q.eval (m:ℤ)) (v := v)
    (fun m hm _ => step m (by omega))) i
  have hd : (denominator q l).eval (n:ℤ) = prodAt (fun m => q.eval (m:ℤ)) n l := by
    simp [denominator, eval_prod, eval_comp, prodAt]
  rw [hd]
  exact h

theorem one (hp : p.Prime) (hM : M ≤ p) (hq : ¬ (p:ℤ) ∣ q.leadingCoeff)
    (step : ∀ n ≥ M, P.map (eval (n:ℤ)) *ᵥ v n = q.eval (n:ℤ) • v (n+1))
    (loss : Loss P q p j (s+q.natDegree^2)) (r : Fin p) :
    ∃ R : Fin k → Polynomial ℤ, (∀ i, (R i).natDegree ≤ j*q.natDegree^2+1) ∧
      (∃ i, (R i).map (Int.castRingHom (ZMod p)) ≠ 0) ∧
      ∀ t : ℕ, (p:ℤ)^s ∣ ∑ i : Fin k, (R i).eval (t:ℤ) * v (p*t+r.val) i := by
  obtain ⟨l,i,u,hu,hden,hU,b,hb⟩ := residue hp hq loss r.isLt
  choose U he using hU
  choose W hw hd hu' using (fun c => trunc hp hu (he c))
  refine ⟨fun c => X * W c,?_,?_,?_⟩
  · intro c
    exact natDegree_mul_le.trans (by rw [natDegree_X,add_comm]; exact Nat.add_le_add_right (hw c) _)
  · letI : Fact p.Prime := ⟨hp⟩
    refine ⟨b,?_⟩
    rw [Polynomial.map_mul, map_X]
    refine mul_ne_zero X_ne_zero (nz_map ?_)
    intro h
    apply hb
    rw [he, pow_succ]
    exact mul_dvd_mul_left _ ((dvd_sub_left h).mp (hu' b))
  · intro t
    simp only [eval_mul, eval_X, mul_assoc, ← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos t with ht|ht
    · rw [ht, Nat.cast_zero, zero_mul]
      exact dvd_zero _
    apply dvd_mul_of_dvd_right
    have h0 : M ≤ p*t+r.val := by
      have hpt := Nat.le_mul_of_pos_right p ht
      omega
    have h1 : (p:ℤ)^s ∣ ∑ c, (U c).eval (t:ℤ) * v (p*t+r.val) c := by
      have h2 := eval_dvd hden t
      rw [translated_eval] at h2
      have h3 := dvd_mul_of_dvd_left h2 (v (p*t+r.val+l) i)
      rw [← dot step _ _ _ h0] at h3
      have H (c : Fin k) : (Dyn.iter P l i c).eval ((p*t+r.val:ℕ):ℤ) =
          (p:ℤ)^u * (U c).eval (t:ℤ) := by
        rw [← translated_eval, he, eval_mul,eval_pow,Opt.π,eval_C]
      simp only [H, mul_assoc, ← Finset.mul_sum] at h3
      rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero _
        (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))] at h3
      exact h3
    apply (dvd_sub_right h1).mp
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro c _
    rw [← sub_mul, ← eval_sub]
    exact dvd_mul_of_dvd_left (eval_dvd (hd c) t) _

theorem relations (hp : p.Prime) (hM : M ≤ p) (hq : ¬ (p:ℤ) ∣ q.leadingCoeff)
    (step : ∀ n ≥ M, P.map (eval (n:ℤ)) *ᵥ v n = q.eval (n:ℤ) • v (n+1))
    (loss : Loss P q p j (s+q.natDegree^2)) :
    ∃ R : Fin p → Fin k → Polynomial ℤ, (∀ r i, (R r i).natDegree ≤ j*q.natDegree^2+1) ∧
      (∀ r, ∃ i, (R r i).map (Int.castRingHom (ZMod p)) ≠ 0) ∧
      ∀ (r : Fin p) (t : ℕ),
        (p:ℤ)^s ∣ ∑ i : Fin k, (R r i).eval (t:ℤ) * v (p*t+r.val) i := by
  choose R hd hn hv using one hp hM hq step loss
  exact ⟨R,hd,hn,hv⟩

end
end SameGame.ShiftLoss
