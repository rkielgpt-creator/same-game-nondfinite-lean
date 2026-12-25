module

public import SameGame.SplittingDensity
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

/-!
# Rational splitting from modular splitting

Discard the finite set of primes dividing the leading coefficients and
the determinant of the shift matrix of an irreducible factor and its
derivative. At any remaining prime, splitting implies two distinct
roots for any such factor of degree at least two.
-/

namespace SameGame.Arithmetic
open Polynomial Splitting

private theorem prime_large {a : ℤ} (ha : a ≠ 0) {p : ℕ} (hle : a.natAbs < p) :
    ¬ (p:ℤ) ∣ a := by
  intro h
  have he := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_natCast] at he
  exact Nat.not_le_of_lt hle (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) he)

private theorem lc_large {a : ℤ[X]} (ha : a ≠ 0) {p : ℕ}
    (hle : a.leadingCoeff.natAbs < p) :
    Int.castRingHom (ZMod p) a.leadingCoeff ≠ 0 :=
  fun h => prime_large (leadingCoeff_ne_zero.mpr ha) hle
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)

private theorem derivative_nz {a : ℤ[X]} (ha : 1 < a.natDegree) : derivative a ≠ 0 := by
  intro h
  have he := coeff_derivative a (a.natDegree-1)
  rw [h,coeff_zero,← Nat.cast_succ,Nat.sub_add_cancel (by omega : 1 ≤ a.natDegree)] at he
  rw [show (a.natDegree-1).succ = a.natDegree by omega] at he
  have hn : a ≠ 0 := fun h => by rw [h,natDegree_zero] at ha; omega
  have h₀ : a.natDegree ≠ 0 := by omega
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hn) (Int.ofNat_ne_zero.mpr h₀)) he.symm

private theorem two_large {f : ℤ[X]} (hf : Irreducible (f.map (algebraMap ℤ ℚ)))
    (hd : 1 < f.natDegree) {p : ℕ} [Fact p.Prime]
    (hl : f.leadingCoeff.natAbs < p)
    (hdp : (syl f.natDegree (derivative f) f).det.natAbs < p)
    (hs : Splits (f.map (Int.castRingHom (ZMod p)))) : two f p := by
  classical
  let φ := Int.castRingHom (ZMod p)
  let F := f.map φ
  have fnz : f ≠ 0 := fun e => by rw [e,natDegree_zero] at hd; omega
  have he : F.natDegree = f.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero φ (lc_large fnz hl)
  have fnz' : F ≠ 0 := fun e => by rw [e,natDegree_zero] at he; omega
  have dvd (g : ℤ[X]) (x : ZMod p) (hx : (g.map φ).IsRoot x) :
      (p:ℤ) ∣ g.eval (x.val:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change φ (g.eval _) = 0
    rw [← eval₂_at_apply,← eval_map]
    simpa [φ] using (show (g.map φ).eval x = 0 from hx)
  have nd : F.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    by_contra! h
    have hx := (rootMultiplicity_pos fnz').mp (Nat.zero_lt_of_lt h)
    have hdx : ((derivative f).map φ).IsRoot x := by
      rw [← derivative_map]
      exact isRoot_iterate_derivative_of_lt_rootMultiplicity h
    have low : (derivative f).natDegree < f.natDegree :=
      natDegree_derivative_lt (by omega)
    have hc : commonRoot (derivative f) f p x.val := ⟨dvd _ x hdx,dvd _ x hx⟩
    obtain ⟨t,ht,_⟩ := column_divisibility hd low rfl hc
    exact prime_large (syl_ne_zero low (derivative_nz hd) rfl hf) hdp ⟨t,ht⟩
  have card : 1 < F.roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup nd]
    have h := hs.natDegree_eq_card_roots
    exact hd.trans_eq (he.symm.trans h)
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp card
  exact ⟨x,y,hxy,(mem_roots fnz').mp (Multiset.mem_toFinset.mp hx),
    (mem_roots fnz').mp (Multiset.mem_toFinset.mp hy)⟩

private def fails (q : Polynomial ℤ) (p : ℕ) :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩;
                   ¬ Splits (q.map (Int.castRingHom (ZMod p)))

private theorem reduction_large {q : ℤ[X]} (hq : q ≠ 0) {p : ℕ}
    (hl : q.leadingCoeff.natAbs < p) : q.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply lc_large hq hl
  change Int.castRingHom (ZMod p) (q.coeff q.natDegree) = 0
  rw [← coeff_map,h,coeff_zero]

private theorem degree_le_one (q : ℤ[X]) (hq : q ≠ 0) (h : Summable (mass (fails q)))
    (f : ℤ[X]) (hf : Irreducible f) (hdiv : f ∣ q) : f.natDegree ≤ 1 := by
  classical
  by_contra! hd
  have hfQ : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive (by omega))).mp hf
  let D := (syl f.natDegree (derivative f) f).det.natAbs
  let K := q.leadingCoeff.natAbs + f.leadingCoeff.natAbs + D + 1
  have transfer (p : ℕ) (hp : p.Prime) (hle : K ≤ p) (hbad : ¬two f p) : fails q p := by
    letI : Fact p.Prime := ⟨hp⟩
    refine ⟨hp,?_⟩
    intro hs
    have hz := reduction_large hq (show q.leadingCoeff.natAbs < p by unfold K at hle; omega)
    have hsf := hs.of_dvd hz (Polynomial.map_dvd _ hdiv)
    exact hbad (two_large hfQ hd (by unfold K at hle; omega)
      (show D < p by unfold K at hle; omega) hsf)
  apply nonsplit_diverges f hfQ hd
  change Summable (mass (fun p => ¬two f p))
  apply (summable_nat_add_iff K).mp
  refine ((summable_nat_add_iff K).mpr h).of_nonneg_of_le
    (fun _ => mass_nonneg _ _) ?_
  intro n
  by_cases ht : (n+K).Prime ∧ ¬ two f (n+K)
  · have ha := transfer _ ht.1 (by omega) ht.2
    simp [mass,Set.indicator,ht.1,ht.2,ha]
  · have hzero : mass (fun p => ¬two f p) (n+K) = 0 := by
      simp [mass,Set.indicator,ht]
    rw [hzero]
    exact mass_nonneg _ _

theorem split_of_summable (q : Polynomial ℤ)
    (h : Summable (mass (fun p => ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩;
                                                 ¬ Splits
                                                   (q.map (Int.castRingHom (ZMod p)))))) :
    Splits (q.map (Int.castRingHom ℚ)) := by
  by_cases hz : q = 0
  · rw [hz]
    simpa using (Splits.zero : Splits (0 : ℚ[X]))
  have every (a : ℤ[X]) : a ∣ q → Splits (a.map (Int.castRingHom ℚ)) := by
    induction a using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun _ => by simpa using (Splits.zero : Splits (0 : ℚ[X]))
    | unit a ha =>
      exact fun _ => Splits.of_natDegree_le_one ((natDegree_map_le).trans ((natDegree_eq_zero_of_isUnit ha).le.trans (Nat.zero_le 1)))
    | mul a i _ hi ih =>
      intro ha
      rw [Polynomial.map_mul]
      apply Splits.mul
      · exact Splits.of_natDegree_le_one ((natDegree_map_le).trans (degree_le_one q hz h i hi
          ((dvd_mul_right _ _).trans ha)))
      · exact ih ((dvd_mul_left _ _).trans ha)
  exact every q (dvd_refl _)

end SameGame.Arithmetic
