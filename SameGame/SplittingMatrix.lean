module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-!
# Bounding the number of modular roots of an irreducible polynomial

For an irreducible polynomial of degree d over ℚ and a nonzero short
polynomial of degree less than d, use the determinant with rows the
first d shifts of the two polynomials. If r and s are common roots mod n,
then n divides the determinant D and n divides (s-r) D/n. We obtain
this by two successive applications of column multilinearity.
-/

namespace SameGame.Arithmetic.Splitting
open Polynomial Finset Matrix
noncomputable section

variable {d : ℕ}
def pack (v : Fin d → ℤ) : ℤ[X] :=
  ∑ i, C (v i) * X^i.val

theorem pack_coeff (v : Fin d → ℤ) (i : Fin d) : (pack v).coeff i.val = v i := by
  simp only [pack,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,Finset.sum_ite_eq,mem_univ,
    if_true]

theorem pack_degree (hd : 0 < d) (v : Fin d → ℤ) : (pack v).natDegree < d := by
  apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hd (by decide : 0 < 1))
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem pack_eq_zero {v : Fin d → ℤ} (h : pack v = 0) : v = 0 := by
  funext i
  rw [← pack_coeff v i, h]
  simp

abbrev Side (d : ℕ) := Fin d ⊕ Fin d

def exponent : Side d → ℕ
  | .inl i => i.val
  | .inr i => d + i.val

def shifted (a f : ℤ[X]) : Side d → ℤ[X]
  | .inl i => a * X^i.val
  | .inr i => f * X^i.val

def syl (d : ℕ) (a f : ℤ[X]) : Matrix (Side d) (Side d) ℤ :=
  Matrix.of fun i j => (shifted a f i).coeff (exponent j)

private theorem row_eq (a : ℤ[X]) (v : Fin d → ℤ) (n : ℕ) :
    (pack v * a).coeff n = ∑ i, v i * (a * X^i.val).coeff n := by
  rw [pack,Finset.sum_mul,finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,mul_comm (X^_),coeff_C_mul]

private theorem syl_relation {a f : ℤ[X]} (ha : a.natDegree < d) (hf : f.natDegree = d)
    (v : Side d → ℤ) (hv : v ᵥ* syl d a f = 0) :
    pack (fun i => v (.inl i)) * a + pack (fun i => v (.inr i)) * f = 0 := by
  have hd : 0 < d := Nat.zero_lt_of_lt ha
  ext n
  rw [coeff_add,coeff_zero]
  by_cases hn : n < d+d
  · obtain ⟨j, rfl⟩ : ∃ j : Side d, exponent j = n := by
      by_cases h : n < d
      · exact ⟨.inl ⟨n,h⟩,rfl⟩
      · exact ⟨.inr ⟨n-d,by omega⟩,Nat.add_sub_of_le (by omega)⟩
    rw [row_eq, row_eq]
    have he := congrFun hv j
    rw [Matrix.vecMul,dotProduct,Fintype.sum_sum_type] at he
    exact he
  · have h1 := pack_degree hd (fun i => v (.inl i))
    have h2 := pack_degree hd (fun i => v (.inr i))
    rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega)),add_zero]

theorem syl_ne_zero {a f : ℤ[X]} (ha : a.natDegree < d) (ha0 : a ≠ 0)
    (hf : f.natDegree = d) (hirr : Irreducible (f.map (algebraMap ℤ ℚ))) :
    (syl d a f).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  have hd : 0 < d := Nat.zero_lt_of_lt ha
  let g := pack fun i => v (.inl i)
  let h' := pack fun i => v (.inr i)
  have rel : g * a + h' * f = 0 := syl_relation ha hf v hv0
  let m := algebraMap ℤ ℚ
  have inj : Function.Injective m := Int.cast_injective
  have hm : f.map m ∣ g.map m * a.map m := by
    rw [← Polynomial.map_mul, eq_neg_of_add_eq_zero_left rel, Polynomial.map_neg, Polynomial.map_mul]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have low (b : ℤ[X]) (hb : b.natDegree < d) (hdiv : f.map m ∣ b.map m) : b = 0 := by
    by_contra hne
    have hn : b.map m ≠ 0 := fun h => hne (Polynomial.map_injective m inj (h.trans
      (Polynomial.map_zero m).symm))
    have le := natDegree_le_of_dvd hdiv hn
    rw [natDegree_map_eq_of_injective inj, natDegree_map_eq_of_injective inj,hf] at le
    exact Nat.not_le_of_lt hb le
  have hg : g = 0 := by
    rcases hirr.prime.dvd_or_dvd hm with h1|h2
    · exact low _ (pack_degree hd _) h1
    · exact False.elim (ha0 (low _ ha h2))
  have hf0 : f ≠ 0 := fun e => by rw [e, natDegree_zero] at hf; omega
  rw [hg,zero_mul,zero_add] at rel
  have hh : h' = 0 := (mul_eq_zero.mp rel).resolve_right hf0
  apply hv
  funext i
  cases i with
  | inl j => exact congrFun (pack_eq_zero hg) j
  | inr j => exact congrFun (pack_eq_zero hh) j

def detBound (d H : ℕ) : ℕ :=
  Fintype.card (Equiv.Perm (Side d)) * H^d

theorem syl_bound (v : Fin d → ℤ) (f : ℤ[X]) {B H : ℕ} (hd : 0 < d)
    (hv : ∀ i, |v i| ≤ (B:ℤ)) (hf : ∀ i, |f.coeff i| ≤ (H:ℤ)) :
    (syl d (pack v) f).det.natAbs ≤ detBound d H * B^d := by
  let b : Side d → ℤ := Sum.elim (fun _ => B) (fun _ => H)
  let M := syl d (pack v) f
  have hM (i j : Side d) : |M i j| ≤ b i := by
    have hb (n : ℕ) : |(pack v).coeff n| ≤ (B:ℤ) := by
      by_cases h : n < d
      · exact (show |(pack v).coeff (⟨n,h⟩:Fin d).val| ≤ (B:ℤ)
          by rw [pack_coeff]; exact hv _)
      · rw [coeff_eq_zero_of_natDegree_lt ((pack_degree hd _).trans_le (by omega)),abs_zero]
        exact Int.natCast_nonneg _
    cases i with
    | inl i =>
      change |(pack v * X^i.val).coeff (exponent j)| ≤ (B:ℤ)
      rw [coeff_mul_X_pow']
      split
      · exact hb _
      · simp
    | inr i =>
      change |(f * X^i.val).coeff (exponent j)| ≤ (H:ℤ)
      rw [coeff_mul_X_pow']
      split
      · exact hf _
      · simp
  have term (σ : Equiv.Perm (Side d)) :
      |(Equiv.Perm.sign σ : ℤ) * ∏ i, M (σ i) i| ≤ (H:ℤ)^d * B^d := by
    rw [abs_mul,← Int.natCast_natAbs,Int.units_natAbs,Nat.cast_one,one_mul,Finset.abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hM (σ i) i)).trans ?_
    rw [Equiv.prod_comp σ b,Fintype.prod_sum_type]
    simp [b,mul_comm]
  change M.det.natAbs ≤ _
  rw [← Int.ofNat_le, Int.natCast_natAbs,Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ (fun i _ => term i)).trans ?_)
  simp [detBound,mul_assoc]

private theorem shifted_degree {a f : ℤ[X]} (ha : a.natDegree < d) (hf : f.natDegree = d)
    (i : Side d) : (shifted a f i).natDegree < d+d := by
  cases i with
  | inl i =>
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow]
    omega
  | inr i =>
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow]
    omega

private theorem eval_side {g : ℤ[X]} (hg : g.natDegree < d+d) (x : ℤ) :
    (∑ i : Side d, x^(exponent i) * g.coeff (exponent i)) = g.eval x := by
  rw [eval_eq_sum_range,
    sum_subset (range_mono (show g.natDegree+1 ≤ d+d from hg)) (s₂ := range (d+d))]
  · rw [sum_range_add,Fintype.sum_sum_type,← Fin.sum_univ_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range]
    simp [exponent,mul_comm]
  · intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by simp at hi; omega),zero_mul]

private theorem update {ι : Type} [DecidableEq ι] [Fintype ι]
    (M : Matrix ι ι ℤ) (j : ι) (c : ι → ℤ) (n : ℕ)
    (h : ∀ k, (n:ℤ) ∣ ∑ i, c i * M k i) :
    ∃ u, c j * M.det = (n:ℤ) * (M.updateCol j u).det := by
  choose u hu using h
  refine ⟨u,?_⟩
  have eq : (fun k => ∑ i, c i • M k i) = (n:ℤ) • u := by
    funext i
    simpa only [smul_eq_mul,Pi.smul_apply] using hu i
  have hdet := M.det_updateCol_sum j c
  rw [eq,det_updateCol_smul,smul_eq_mul] at hdet
  exact hdet.symm

def commonRoot (a f : ℤ[X]) (n r : ℕ) : Prop :=
  (n:ℤ) ∣ a.eval (r:ℤ) ∧ (n:ℤ) ∣ f.eval (r:ℤ)

private theorem eval_dvd {a f : ℤ[X]} {n r : ℕ}
    (ha : a.natDegree < d) (hf : f.natDegree = d) (hr : commonRoot a f n r)
    (k : Side d) : (n:ℤ) ∣ ∑ i, (r:ℤ)^(exponent i) * syl d a f k i := by
  change (n:ℤ) ∣ ∑ i : Side d, (r:ℤ)^(exponent i) * (shifted a f k).coeff (exponent i)
  rw [eval_side (shifted_degree ha hf k)]
  cases k with
  | inl i => rw [shifted, eval_mul]; exact dvd_mul_of_dvd_left hr.1 _
  | inr i => rw [shifted, eval_mul]; exact dvd_mul_of_dvd_left hr.2 _

theorem column_divisibility {a f : ℤ[X]} {n r : ℕ} (hd : 1 < d)
    (ha : a.natDegree < d) (hf : f.natDegree = d) (hr : commonRoot a f n r) :
    ∃ u : ℤ, (syl d a f).det = (n:ℤ)*u ∧
        ∀ s : ℕ, commonRoot a f n s → (n:ℤ) ∣ ((s:ℤ) - r) * u := by
  let j : Side d := .inl ⟨0, by omega⟩
  let k : Side d := .inl ⟨1, hd⟩
  let M := syl d a f
  obtain ⟨v,he⟩ := update M j (fun i => (r:ℤ)^exponent i) n (eval_dvd ha hf hr)
  refine ⟨(M.updateCol j v).det,by simpa [j,exponent] using he,?_⟩
  intro s hs
  let c := fun i : Side d => (s:ℤ)^exponent i - (r:ℤ)^exponent i
  have hdvd (l : Side d) : (n:ℤ) ∣ ∑ i, c i * M.updateCol j v l i := by
    have upd (i : Side d) : c i * M.updateCol j v l i = c i * M l i := by
      by_cases e : i = j
      · subst i; simp [c,j,exponent]
      · rw [Matrix.updateCol_apply, if_neg e]
    simp_rw [upd, c, sub_mul,sum_sub_distrib]
    exact dvd_sub (eval_dvd ha hf hs l) (eval_dvd ha hf hr l)
  obtain ⟨u,hu⟩ := update (M.updateCol j v) k c n hdvd
  exact ⟨_,by simpa [c,k,exponent] using hu⟩

end
end SameGame.Arithmetic.Splitting
