module

public import SameGame.OperatorOrder
public import SameGame.Differential
public import SameGame.EulerReduction

@[expose] public section

/-!
# Scalar extension of differential equations

If a rational series satisfies a polynomial differential equation over
an extension field, project the coefficients to a rational basis coordinate
detecting the top derivative. This preserves every coefficient equation
and the differential order. In particular, minimality over the rational numbers agrees with minimality after extending to algebraic
numbers or to the complex numbers.
-/
namespace SameGame.Arithmetic.Euler
open Polynomial
noncomputable section

variable (K : Type) [Field K] [Algebra ℚ K]

def equationOver (v : ℕ → ℚ) (d : ℕ) : Prop :=
  ∃ A : ℕ → Polynomial K, A d ≠ 0 ∧
    ∑ i ∈ Finset.range (d+1), (A i : PowerSeries K) *
      (PowerSeries.derivative (R := K))^[i]
        (PowerSeries.map (algebraMap ℚ K) (PowerSeries.mk v)) = 0

private theorem derivative_map (v : PowerSeries ℚ) (i : ℕ) :
    (PowerSeries.derivative (R := K))^[i] (PowerSeries.map (algebraMap ℚ K) v) =
      PowerSeries.map (algebraMap ℚ K) ((PowerSeries.derivative (R := ℚ))^[i] v) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (PowerSeries.derivative (R := ℚ)),ih]
    ext n
    simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_map, _root_.map_mul,
      _root_.map_add, _root_.map_one, _root_.map_natCast]

private theorem coe_map (A : Polynomial ℚ) :
    ((A.map (algebraMap ℚ K) : Polynomial K) : PowerSeries K) =
      PowerSeries.map (algebraMap ℚ K) (A : PowerSeries ℚ) := by
  ext n
  rw [coeff_coe,PowerSeries.coeff_map,coeff_coe,coeff_map]

def project (f : K →ₗ[ℚ] ℚ) (P : Polynomial K) : Polynomial ℚ :=
  Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f f.map_zero P.toFinsupp.coeff))

theorem coeff_project (f : K →ₗ[ℚ] ℚ) (P : Polynomial K) (i : ℕ) :
    (project K f P).coeff i = f (P.coeff i) := by
  simp [project, Polynomial.coeff_ofFinsupp, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, toFinsupp_apply]

theorem project_equation {v : ℕ → ℚ} {d : ℕ} (h : equationOver K v d) :
    ordinaryEquation v d := by
  classical
  obtain ⟨A,hn,he⟩ := h
  let b := Module.Basis.ofVectorSpace ℚ K
  have hb : b.repr (A d).leadingCoeff ≠ 0 :=
    b.repr.map_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hn)
  obtain ⟨i,hi⟩ : ∃ i, b.repr (A d).leadingCoeff i ≠ 0 := by
    by_contra! h
    exact hb (Finsupp.ext h)
  let f := b.coord i
  refine ⟨fun r => project K f (A r),?_,?_⟩
  · intro hz
    change project K f (A d) = 0 at hz
    have hc : (project K f (A d)).coeff (A d).natDegree ≠ 0 := by
      rw [coeff_project]
      exact hi
    exact hc (by rw [hz,coeff_zero])
  ext n
  have hh := congrArg f (congrArg (PowerSeries.coeff (R := K) n) he)
  rw [_root_.map_zero,_root_.map_zero,_root_.map_sum,_root_.map_sum] at hh
  rw [_root_.map_zero,_root_.map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) hh
  intro j _
  rw [derivative_map K,PowerSeries.coeff_mul,PowerSeries.coeff_mul,_root_.map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_coe,coeff_project,coeff_coe,PowerSeries.coeff_map,mul_comm ((A j).coeff _),
    ← Algebra.smul_def,_root_.map_smul,smul_eq_mul,mul_comm]

theorem equation_over_iff (v : ℕ → ℚ) (d : ℕ) :
    equationOver K v d ↔ ordinaryEquation v d := by
  refine ⟨project_equation K,?_⟩
  rintro ⟨A,hn,he⟩
  refine ⟨fun i => (A i).map (algebraMap ℚ K),
    (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hn,?_⟩
  have h := congrArg (PowerSeries.map (algebraMap ℚ K)) he
  simpa only [coe_map K,derivative_map K,_root_.map_sum,_root_.map_mul,_root_.map_zero] using h

theorem minimal_iff_extension (L : Euler) (v : ℕ → ℚ) :
    L.minimal v ↔ L.differential (PowerSeries.mk v) = 0 ∧
      ∀ d : ℕ, equationOver K v d → L.order ≤ d := by
  simp only [minimal_iff_ordinary,equation_over_iff K]

end
end SameGame.Arithmetic.Euler

namespace SameGame
open Arithmetic

/-- A polynomial recurrence gives an ordinary polynomial differential
equation over the complex numbers. -/
theorem pRecursive_dfinite {u : ℕ → ℕ} (h : PRecursive u) : DFinite u := by
  obtain ⟨L,hL⟩ := Euler.exists_kills h
  have hq := Euler.equation_of_kills hL
  obtain ⟨A,ha,he⟩ := (Euler.equation_over_iff ℂ _ _).mpr hq
  have hseries : PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.mk (naturalSeries u)) =
      series u := by
    ext n
    simp only [series,PowerSeries.coeff_map,PowerSeries.coeff_mk,naturalSeries,map_natCast]
  rw [hseries] at he
  exact ⟨_,A,ha,he⟩

theorem dfinite_iff_pRecursive (u : ℕ → ℕ) : DFinite u ↔ PRecursive u :=
  ⟨dfinite_pRecursive,pRecursive_dfinite⟩

end SameGame
