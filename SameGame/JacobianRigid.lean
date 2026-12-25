module

public import SameGame.JacobianLinear
public import SameGame.Transcendence

@[expose] public section

open scoped LaurentSeries RatFunc

/-!
# Rigidity over the rational function field

Regard the generating functions as elements of a subfield of the Laurent
series field. A derivation over the rational functions is zero on the
letter variable. After clearing one common denominator, the images of
the generators by this derivation solve the homogeneous linearization.
-/

namespace SameGame.Jacobian

noncomputable section

abbrev S := PowerSeries ℂ
abbrev L := LaurentSeries ℂ
abbrev K := RatFunc ℂ
abbrev inc := algebraMap S L

variable {ι E : Type} [Field E] [Algebra K E]

private def lifted (x : ι → E) (a : Option ι) : E :=
  a.elim (algebraMap K E RatFunc.X) x

private theorem eval_lifted (j : E →ₐ[K] L) (F : ι → S) (x : ι → E)
    (e : ∀ i, j (x i) = inc (F i)) (a : Option ι) :
    j (lifted x a) = inc (factor F a) := by
  cases a with
  | some i => exact e i
  | none =>
    change j (algebraMap K E RatFunc.X) = inc PowerSeries.X
    rw [AlgHom.commutes,← RatFunc.algebraMap_X,
      ← IsScalarTower.algebraMap_apply (Polynomial ℂ) K L,
      Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X]
    rfl

private theorem eval_word (j : E →ₐ[K] L) (F : ι → S) (x : ι → E)
    (e : ∀ i, j (x i) = inc (F i)) (w : List (Option ι)) :
    j (w.map (lifted x)).prod = inc (w.map (factor F)).prod := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,map_mul,map_mul,
      eval_lifted j F x e,ih]

private theorem diff_word (j : E →ₐ[K] L) (F : ι → S) (x : ι → E)
    (e : ∀ i, j (x i) = inc (F i)) (d : Derivation K E E) (b : L)
    (U : ι → S) (hu : ∀ i, b * j (d (x i)) = inc (U i)) (w : List (Option ι)) :
    b * j (d (w.map (lifted x)).prod) = inc (tangent F U w) := by
  have elem (a : Option ι) : b * j (d (lifted x a)) = inc (mark U a) := by
    cases a with
    | some i => exact hu i
    | none =>
      change b * j (d (algebraMap K E _)) = inc 0
      rw [d.map_algebraMap,map_zero,mul_zero,map_zero]
  induction w with
  | nil => simp [tangent]
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      map_add,map_mul,map_mul,mul_add,mul_left_comm b _ (j (d _)),ih,
      mul_left_comm b _ (j (d (lifted x a))),elem,eval_lifted j F x e,eval_word j F x e,
      tangent,map_add,map_mul,map_mul]

variable [Fintype ι] {ρ : ι → Type} [∀ i, Fintype (ρ i)]

theorem rigid (j : E →ₐ[RatFunc ℂ] LaurentSeries ℂ)
    (F : ι → PowerSeries ℂ) (x : ι → E)
    (e : ∀ i, j (x i) = algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (F i))
    (rule : ∀ i, ρ i → List (Option ι))
    (eq : ∀ i, F i = ∑ r : ρ i, ((rule i r).map (factor F)).prod)
    (wf : WellFounded (fun k i => ∃ r p q, rule i r = p ++ some k :: q ∧
      (∀ u ∈ p, PowerSeries.constantCoeff (R := ℂ) (factor F u) ≠ 0) ∧
      (∀ u ∈ q, PowerSeries.constantCoeff (R := ℂ) (factor F u) ≠ 0)))
    (d : Derivation (RatFunc ℂ) E E) (i : ι) : d (x i) = 0 := by
  have sys (k : ι) : x k = ∑ r : ρ k, ((rule k r).map (lifted x)).prod := by
    apply j.injective
    change j (x k) = j (∑ r : ρ k, ((rule k r).map (lifted x)).prod)
    rw [e k,eq k,map_sum,map_sum]
    exact Finset.sum_congr rfl fun r _ => (eval_word j F x e _).symm
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors S) (fun k => j (d (x k)))
  have ints (k : ι) : ∃ y : S, inc b * j (d (x k)) = inc y := by
    obtain ⟨y,hy⟩ := hb k
    exact ⟨y,(Algebra.smul_def _ _).symm.trans hy.symm⟩
  choose U hu using ints
  have deq (k : ι) : U k = ∑ r : ρ k, tangent F U (rule k r) := by
    apply IsFractionRing.injective S L
    change inc (U k) = inc _
    rw [← hu k,sys k,map_sum,map_sum,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => diff_word j F x e d _ U hu _
  have h := hu i
  rw [tangent_trivial F U rule deq wf i,map_zero] at h
  have nz : inc b ≠ 0 := fun he =>
    nonZeroDivisors.ne_zero b.property ((map_eq_zero_iff inc (IsFractionRing.injective S L)).mp he)
  exact (map_eq_zero_iff j j.injective).mp ((mul_eq_zero.mp h).resolve_left nz)

end
end SameGame.Jacobian
