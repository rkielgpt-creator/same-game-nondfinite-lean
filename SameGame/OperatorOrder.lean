module

public import SameGame.Ordinary
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Minimality in Euler form agrees with ordinary differential minimality

A differential equation over ℚ(z) first has its polynomial denominators
cleared. We show that an equation of order d with coefficients in ℚ[z]
converts to an integer Euler equation of order at most d.
-/
namespace SameGame.Arithmetic.Euler
open Polynomial
noncomputable section

def ordinaryEquation (v : ℕ → ℚ) (d : ℕ) : Prop :=
  ∃ A : ℕ → Polynomial ℚ, A d ≠ 0 ∧
    ∑ i ∈ Finset.range (d+1), (A i : PowerSeries ℚ) *
      (PowerSeries.derivative (R := ℚ))^[i] (PowerSeries.mk v) = 0

theorem equation_of_kills {L : Euler} {v : ℕ → ℚ} (h : L.kills v) :
    ordinaryEquation v L.order := by
  refine ⟨fun i => (L.ordinary i).map (Int.castRingHom ℚ),?_,
    (kills_iff_differential L v).mp h⟩
  exact (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℚ)
    Int.cast_injective).mpr L.ordinary_leading_ne_zero

namespace Conversion

def fall : ℕ → Polynomial ℤ
  | 0 => 1
  | i+1 => fall i * (X - C (i : ℤ))

theorem monic (i : ℕ) : (fall i).Monic := by
  induction i with
  | zero => exact monic_one
  | succ i ih => exact ih.mul (monic_X_sub_C _)

theorem degree (i : ℕ) : (fall i).natDegree = i := by
  induction i with
  | zero => simp [fall]
  | succ i ih =>
    rw [fall,(monic i).natDegree_mul (monic_X_sub_C _),ih,natDegree_X_sub_C]

theorem value (n i : ℕ) : (fall i).eval (n : ℤ) = (n.descFactorial i : ℤ) := by
  induction i with
  | zero => simp [fall]
  | succ i ih =>
    rw [fall,eval_mul,ih,eval_sub,eval_X,eval_C,Nat.descFactorial_succ,Nat.cast_mul]
    rcases le_or_gt i n with hi|hi
    · rw [Int.ofNat_sub hi,mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi,Nat.cast_zero,mul_zero,zero_mul]

theorem normalize {k d : ℕ} {P : ℕ → Polynomial ℤ} {v : ℕ → ℚ}
    (h : ∀ j ∈ Finset.range (k+1), (P j).natDegree ≤ d)
    (hn : ∃ j ∈ Finset.range (k+1), P j ≠ 0) (hv : ∀ n, action k P v n = 0) :
    ∃ L : Euler, L.kills v ∧ L.order ≤ d := by
  classical
  let S := (Finset.range (k+1)).filter (fun j => P j ≠ 0)
  have hs : S.Nonempty := Finset.filter_nonempty_iff.mpr hn
  let l := S.min' hs
  let r := S.max' hs
  obtain ⟨hl,hnl⟩ := Finset.mem_filter.mp (S.min'_mem hs)
  obtain ⟨hr,hnr⟩ := Finset.mem_filter.mp (S.max'_mem hs)
  have hlr : l ≤ r := S.min'_le _ (S.max'_mem hs)
  have hrk : r < k+1 := Finset.mem_range.mp hr
  let L : Euler := ⟨r-l,fun j => P (l+j),by simpa using hnl, by
     rw [Nat.add_sub_of_le hlr]; exact hnr⟩
  refine ⟨L,?_,Finset.sup_le ?_⟩
  · intro n
    have low : action r P v (l+n) = 0 := by
      rw [← hv (l+n)]
      unfold action
      apply Finset.sum_subset (Finset.range_mono hrk)
      intro i hi hir
      have hz : P i = 0 := by
        exact Classical.byContradiction fun hni => hir (Finset.mem_range.mpr (Nat.lt_succ_of_le
          (S.le_max' _ (Finset.mem_filter.mpr ⟨hi,hni⟩))))
      simp [hz]
    unfold action at low
    rw [show r+1=l+(r-l+1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero (s := Finset.range l),zero_add] at low
    · simpa only [L,action,Nat.add_le_add_iff_left,Nat.add_sub_add_left] using low
    · intro i hi
      have hil := Finset.mem_range.mp hi
      have hz : P i = 0 := by
        exact Classical.byContradiction fun hni =>
          (not_le_of_gt hil) (S.min'_le i
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hni⟩))
      simp [hz]
  · intro j hj
    change j ∈ Finset.range (r-l+1) at hj
    have := Finset.mem_range.mp hj
    exact h _ (Finset.mem_range.mpr (show l+j < k+1 by omega))

theorem expansion (P : Polynomial ℚ) {M : ℕ} (h : P.natDegree ≤ M) :
    (P : PowerSeries ℚ) = ∑ j ∈ Finset.range (M+1),
      PowerSeries.C (R := ℚ) (P.coeff j) * PowerSeries.X ^ j := by
  ext j
  rw [coeff_coe,_root_.map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow, Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  exact coeff_eq_zero_of_natDegree_lt (by omega)

def shifted (A : ℕ → Polynomial ℚ) (d i : ℕ) := A i * X ^ (d-i)

theorem equation_expansion {A : ℕ → Polynomial ℚ} {v : ℕ → ℚ} {M d : ℕ}
    (hM : ∀ i ∈ Finset.range (d+1), (shifted A d i).natDegree ≤ M)
    (he : ∑ i ∈ Finset.range (d+1), (A i : PowerSeries ℚ) *
      (PowerSeries.derivative (R := ℚ))^[i] (PowerSeries.mk v) = 0)
    (n : ℕ) :
    ∑ j ∈ Finset.range (M+1), ∑ i ∈ Finset.range (d+1),
      (shifted A d i).coeff j * (if j ≤ n then
        ((n-j).descFactorial i : ℚ) * v (n-j) else 0) = 0 := by
  have hz := congrArg (PowerSeries.coeff (R := ℚ) n)
    (show (PowerSeries.X : PowerSeries ℚ)^d *
      ∑ i ∈ Finset.range (d+1), (A i : PowerSeries ℚ) *
        (PowerSeries.derivative (R := ℚ))^[i] (PowerSeries.mk v) = 0 by rw [he,mul_zero])
  rw [Finset.mul_sum, _root_.map_sum,_root_.map_zero] at hz
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i hi
  have heq : (PowerSeries.X : PowerSeries ℚ)^d * (A i : PowerSeries ℚ) =
      (shifted A d i : PowerSeries ℚ) * PowerSeries.X ^ i := by
    rw [shifted,coe_mul,coe_pow,coe_X,mul_assoc,← pow_add,Nat.sub_add_cancel
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_comm]
  rw [← mul_assoc,heq,expansion _ (hM i hi),mul_assoc,Finset.sum_mul,_root_.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',coeff_desc,
    PowerSeries.coeff_mk]

theorem clear_denominators (d M : ℕ) (A : ℕ → Polynomial ℚ) :
    ∃ (b : ℚ) (a : ℕ → ℕ → ℤ), b ≠ 0 ∧ ∀ i ∈ Finset.range (d+1),
      ∀ j ∈ Finset.range (M+1), (a i j : ℚ) = b * (shifted A d i).coeff j := by
  let S := Finset.range (d+1) ×ˢ Finset.range (M+1)
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors ℤ) S (fun t => (shifted A d t.1).coeff t.2)
  have h (i : ℕ) (hi : i ∈ Finset.range (d+1)) (j : ℕ) (hj : j ∈ Finset.range (M+1)) :
      ∃ z : ℤ, (z : ℚ) = (c.val:ℚ) * (shifted A d i).coeff j := by
    obtain ⟨z,hz⟩ := hc (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)
    exact ⟨z,by simpa [zsmul_eq_mul] using hz⟩
  choose! a ha using h
  exact ⟨c.val,a, Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp c.property),ha⟩

def piece (a : ℕ → ℕ → ℤ) (d j : ℕ) :=
  ∑ i ∈ Finset.range (d+1), C (a i j) * fall i

theorem piece_degree (a : ℕ → ℕ → ℤ) (d j : ℕ) :
    (piece a d j).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [degree]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)

theorem piece_top (a : ℕ → ℕ → ℤ) (d j : ℕ) :
    (piece a d j).coeff d = a d j := by
  rw [piece,finsetSum_coeff,Finset.sum_eq_single_of_mem d
    (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · have h := (monic d).coeff_natDegree
    rw [degree] at h
    rw [coeff_C_mul,h,mul_one]
  intro i hi hn
  have h := Finset.mem_range.mp hi
  rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [degree]; omega),mul_zero]

theorem piece_action {A : ℕ → Polynomial ℚ} {v : ℕ → ℚ} {M d : ℕ}
    {b : ℚ} {a : ℕ → ℕ → ℤ}
    (hM : ∀ i ∈ Finset.range (d+1), (shifted A d i).natDegree ≤ M)
    (he : ∑ i ∈ Finset.range (d+1), (A i : PowerSeries ℚ) *
      (PowerSeries.derivative (R := ℚ))^[i] (PowerSeries.mk v) = 0)
    (hc : ∀ i ∈ Finset.range (d+1), ∀ j ∈ Finset.range (M+1),
      (a i j : ℚ) = b * (shifted A d i).coeff j) (n : ℕ) :
    action M (piece a d) v n = 0 := by
  have hz : b * (∑ j ∈ Finset.range (M+1), ∑ i ∈ Finset.range (d+1),
      (shifted A d i).coeff j * (if j ≤ n then
        ((n-j).descFactorial i : ℚ) * v (n-j) else 0)) = 0 := by
    rw [equation_expansion hM he, mul_zero]
  rw [Finset.mul_sum] at hz
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro j hj
  by_cases h : j ≤ n
  · simp only [if_pos h,piece,eval_finsetSum,Int.cast_sum,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_mul,eval_C,value,Int.cast_mul,Int.cast_natCast,hc i hi j hj]
    ring
  · simp [h]

theorem exists_euler {v : ℕ → ℚ} {d : ℕ} (h : ordinaryEquation v d) :
    ∃ L : Euler, L.kills v ∧ L.order ≤ d := by
  obtain ⟨A,hd,he⟩ := h
  let M := (Finset.range (d+1)).sup fun i => (shifted A d i).natDegree
  have hM (i) (hi : i ∈ Finset.range (d+1)) : (shifted A d i).natDegree ≤ M :=
    Finset.le_sup (f := fun i => (shifted A d i).natDegree) hi
  obtain ⟨b,a,hb,hc⟩ := clear_denominators d M A
  apply normalize (fun j _ => piece_degree a d j) _ (piece_action hM he hc)
  let j := (shifted A d d).natDegree
  have hi : d ∈ Finset.range (d+1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hj : j ∈ Finset.range (M+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hM d hi))
  have hn : (shifted A d d).coeff j ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by simpa [shifted] using hd)
  refine ⟨j,hj,?_⟩
  intro hz
  have h0 : a d j = 0 := by rw [← piece_top a d j,hz,coeff_zero]
  exact mul_ne_zero hb hn (by rw [← hc _ hi _ hj,h0,Int.cast_zero])

end Conversion

/-- An Euler operator annihilates the series with minimum order exactly
when it annihilates it and no ordinary rational polynomial differential
equation of smaller order does. -/
theorem minimal_iff_ordinary (L : Euler) (v : ℕ → ℚ) :
    L.minimal v ↔ L.differential (PowerSeries.mk v) = 0 ∧
      ∀ d : ℕ, ordinaryEquation v d → L.order ≤ d := by
  constructor
  · rintro ⟨h,hm⟩
    refine ⟨(kills_iff_differential _ _).mp h,?_⟩
    intro d hd
    obtain ⟨J,hj,hj'⟩ := Conversion.exists_euler hd
    exact (hm J hj).trans hj'
  · rintro ⟨h,hm⟩
    exact ⟨(kills_iff_differential _ _).mpr h,fun J hJ => hm _ (equation_of_kills hJ)⟩

end
end SameGame.Arithmetic.Euler
