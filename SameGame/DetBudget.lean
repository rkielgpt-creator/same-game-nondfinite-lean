module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Nat.Prime.Int
public import SameGame.Exceptions
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.Field.ZMod

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# A determinant bound for exceptional primes

If many independent rows modulo p carry an integral matrix into multiples
of a large power of p, the determinant pays for all these rows at once.
-/

namespace SameGame.Arithmetic.DetBudget
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {p s : ℕ}

/-- Extend a family independent modulo p to a matrix of determinant prime
to p. On the original rows we retain their integral lifts exactly. -/
theorem extend_rows (hp : p.Prime) (L : κ → ι → ℤ)
    (hL : LinearIndependent (ZMod p) (fun i j => (L i j : ZMod p))) :
    ∃ (U : Matrix ι ι ℤ) (f : κ → ι), Function.Injective f ∧
      (∀ i, U (f i) = L i) ∧ ¬(p:ℤ) ∣ U.det := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let v : κ → ι → ZMod p := fun i j => (L i j : ZMod p)
  let a := hL.linearIndepOn_id
  let b := Module.Basis.extend a
  let e := b.indexEquiv (Pi.basisFun (ZMod p) ι)
  let v' := b.reindex e
  let f : κ → ι := fun i => e ⟨v i,a.subset_extend (Set.subset_univ _) (Set.mem_range_self i)⟩
  have hf (i : κ) : v' (f i) = v i := by
    simp only [v', Module.Basis.reindex_apply, f, Equiv.symm_apply_apply]
    exact Module.Basis.extend_apply_self a _
  have hi : Function.Injective f := by
    intro i j h
    apply hL.injective
    exact (hf i).symm.trans ((congrArg v' h).trans (hf j))
  let U : Matrix ι ι ℤ := of fun i j =>
    if h : ∃ k, f k = i then L h.choose j else ((v' i j).val:ℤ)
  have keep (i : κ) : U (f i) = L i := by
    funext j
    have h : ∃ k, f k = f i := ⟨i,rfl⟩
    simp only [U, of_apply, dif_pos h, hi h.choose_spec]
  refine ⟨U,f,hi,keep,?_⟩
  have hunit := (Pi.basisFun (ZMod p) ι).isUnit_det v'
  rw [Pi.basisFun_det_apply] at hunit
  have cast : (Int.castRingHom (ZMod p)).mapMatrix U = of v' := by
    ext i j
    change (U i j : ZMod p) = v' i j
    by_cases h : ∃ k, f k = i
    · obtain ⟨k,rfl⟩ := h
      rw [keep,hf]
    simp [U,h]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod p)) U.det ≠ 0
  rw [RingHom.map_det,cast]
  exact hunit.ne_zero

/-- Divisibility from a subset of rows, by the determinant expansion. -/
theorem det_dvd_rows [Fintype κ] (M : Matrix ι ι ℤ)
    (f : κ → ι) (hf : Function.Injective f)
    (hd : ∀ i j, (p:ℤ)^s ∣ M (f i) j) :
    (p:ℤ)^(s * Fintype.card κ) ∣ M.det := by
  rw [← det_transpose,det_apply']
  apply dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let a := fun i => M i (σ i)
  have div : (∏ _i : κ, (p:ℤ)^s) ∣ ∏ i : κ, a (f i) :=
    prod_dvd_prod_of_dvd _ _ (fun i _ => hd i _)
  rw [prod_const,card_univ,← pow_mul] at div
  apply dvd_trans div
  have h : (∏ i ∈ univ.image f, a i) ∣ ∏ i, a i :=
    prod_dvd_prod_of_subset _ _ _ (subset_univ _)
  rw [prod_image hf.injOn] at h
  exact h

theorem det_dvd [Fintype κ] (hp : p.Prime) (M : Matrix ι ι ℤ) (L : κ → ι → ℤ)
    (hL : LinearIndependent (ZMod p) (fun i j => (L i j : ZMod p)))
    (hd : ∀ i j, (p:ℤ)^s ∣ (L i ᵥ* M) j) :
    p^(s * Fintype.card κ) ∣ M.det.natAbs := by
  obtain ⟨U,f,hi,hf,hU⟩ := extend_rows hp L hL
  have h : (p:ℤ)^(s * Fintype.card κ) ∣ U.det * M.det := by
    rw [← det_mul]
    apply det_dvd_rows _ f hi
    intro i j
    change (p:ℤ)^s ∣ (U (f i) ᵥ* M) j
    rw [hf]
    exact hd i j
  have d := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ hU h
  simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr d

/-- A coarse factorial bound suffices because the entry heights are at
most exponential in the dimension. -/
theorem det_height {B : ℕ} (M : Matrix ι ι ℤ)
    (h : ∀ i j, (M i j).natAbs ≤ 2^(B * Fintype.card ι)) :
    M.det.natAbs ≤ 2^((B+1) * Fintype.card ι ^ 2) := by
  let n := Fintype.card ι
  let D := 2^(B*n)
  have hd : M.det.natAbs ≤ n.factorial * D^n := by
    apply (Nat.cast_le (α := ℤ)).mp
    rw [Int.natCast_natAbs,det_apply']
    apply le_trans (abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _σ : Equiv.Perm ι, ((D:ℤ)^n) := by
        apply sum_le_sum
        intro σ _
        have hunit : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rw [← Int.natCast_natAbs, Int.units_natAbs, Nat.cast_one]
        rw [Int.cast_id, abs_mul,hunit,one_mul,abs_prod]
        have hh := Finset.prod_le_prod₀ (s := univ) (f := fun i => |M (σ i) i|)
          (g := fun _ => (D:ℤ)) (fun i _ => abs_nonneg _) (fun i _ => by
            change |M (σ i) i| ≤ (D:ℤ)
            rw [← Int.natCast_natAbs, Nat.cast_le]
            exact h _ _)
        simpa only [prod_const,card_univ] using hh
      _ = _ := by simp [n,Fintype.card_perm]
  calc
    _ ≤ _ := hd
    _ ≤ (2^n)^n * D^n := Nat.mul_le_mul_right _
      ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ = 2^((B+1)*n^2) := by
      unfold D
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring

/-- The rows have positive density and give a multiple of a power of p
whose exponent is bounded below by dimension divided by Kp. -/
def Cost (M : Matrix ι κ ℤ) (K p : ℕ) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (s : ℕ), Fintype.card ι ≤ K * Fintype.card τ ∧
    Fintype.card ι ≤ K*p*s ∧
    ∃ L : τ → ι → ℤ, LinearIndependent (ZMod p) (fun i j => (L i j : ZMod p)) ∧
    ∀ i j, (p:ℤ)^s ∣ (L i ᵥ* M) j

theorem Cost.divisor {K : ℕ} {M : Matrix ι κ ℤ}
    (h : Cost M K p) (hp : p.Prime) (f : ι → κ) :
    ∃ e : ℕ, p^e ∣ (M.submatrix id f).det.natAbs ∧ Fintype.card ι ^ 2 ≤ K^2*p*e := by
  obtain ⟨τ,_,s,hm,hs,L,hL,hd⟩ := h
  refine ⟨s * Fintype.card τ,?_,?_⟩
  · exact det_dvd hp _ L hL (fun i j => hd i (f j))
  calc
    _ = Fintype.card ι * Fintype.card ι := pow_two _
    _ ≤ K*p*s*(K * Fintype.card τ) := Nat.mul_le_mul hs hm
    _ = _ := by ring

/-- Select a nonzero maximal minor from independent integral rows.
Use the positive definite dot product and expand the Gram determinant
over all functions selecting one column for each index. -/
theorem select [Fintype κ] (M : Matrix ι κ ℤ) (h : LinearIndependent ℤ (fun i => M i)) :
    ∃ f : ι → κ, (M.submatrix id f).det ≠ 0 := by
  classical
  have hgram : (M * Mᵀ).det ≠ 0 := by
    intro hz
    obtain ⟨v,hv,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hdot : (v ᵥ* M) ⬝ᵥ (v ᵥ* M) = 0 := by
      rw [← dotProduct_mulVec, ← mulVec_transpose M v, mulVec_mulVec, h0, dotProduct_zero]
    have hvec := dotProduct_self_eq_zero.mp hdot
    rw [vecMul_eq_sum] at hvec
    exact hv (funext (Fintype.linearIndependent_iff.mp h v hvec))
  apply Classical.byContradiction
  intro hz
  push_neg at hz
  apply hgram
  rw [det_apply']
  change ∑ σ : Equiv.Perm ι, _ * ∏ i, (∑ j, M (σ i) j * M i j) = 0
  simp only [Fintype.prod_sum,Finset.mul_sum, prod_mul_distrib]
  rw [sum_comm]
  apply sum_eq_zero
  intro f _
  have hzero := congrArg (fun x : ℤ => x * ∏ i, M i (f i)) (hz f)
  simpa only [det_apply', submatrix_apply, id_eq, Finset.sum_mul, mul_assoc, zero_mul]
    using hzero

/-- Counting a scale-dependent family of rectangular row relations at all
primes in one interval. All primes use the same minor, chosen before the
individual families of congruences. -/
theorem summable {bad : ℕ → Prop} {A B K : ℕ} (hA : 0 < A)
    (h : ∀ N : ℕ, 0 < N → ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
      (M : Matrix ι κ ℤ), N ≤ Fintype.card ι ∧ LinearIndependent ℤ (fun i => M i) ∧
      (∀ i j, (M i j).natAbs ≤ 2^(B * Fintype.card ι)) ∧
      ∀ p : ℕ, p.Prime → bad p → A*N < p^2 → A*p ≤ N → Cost M K p) :
    Summable (mass bad) := by
  classical
  apply summable_of_interval (A := A*A) (M := K^2*(B+1))
  intro u x y hu hx hxy hy
  let S := (Ico x y).filter (fun p : ℕ => Nat.Prime p ∧ bad p)
  obtain ⟨ι,κ,_,_,M,hM,ind,entry,cost⟩ := h (A*y) (Nat.mul_pos hA hy)
  obtain ⟨f,hf⟩ := select M ind
  have hdim := (Nat.mul_pos hA hy).trans_le hM
  have div : ∀ p ∈ S, ∃ e : ℕ, p^e ∣ (M.submatrix id f).det.natAbs ∧
      Fintype.card ι ^ 2 ≤ K^2*p*e := by
    intro p hp
    obtain ⟨hI, hp', hb⟩ := mem_filter.mp hp
    obtain ⟨hxp, hpy⟩ := mem_Ico.mp hI
    have lt : A * (A*y) < p^2 := by
      rw [← mul_assoc]
      exact hxy.trans_le (Nat.pow_le_pow_left hxp 2)
    exact (cost p hp' hb lt (Nat.mul_le_mul_left _ hpy.le)).divisor hp' f
  choose! e he hc using div
  have hm : (∑ p ∈ Ico x y, mass bad p) = (∑ p ∈ S, (1 : ℝ) / p) := by
    simp only [S, sum_filter, mass, Set.indicator, Set.mem_setOf_eq]
  rw [hm, Nat.cast_mul]
  exact denominator_sum hu (pow_pos hdim 2) (Int.natAbs_pos.mpr hf)
    (det_height (M.submatrix id f) (fun i j => entry i (f j)))
    (fun _ hp => (mem_filter.mp hp).2.1)
    (fun _ hp => hx.trans (mem_Ico.mp (mem_filter.mp hp).1).1) he hc

end SameGame.Arithmetic.DetBudget
