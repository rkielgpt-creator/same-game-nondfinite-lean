module

public import SameGame.Euler
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Verifying the ordinary-derivative interpretation of the Euler operator

The arithmetic input is given in coefficient form. Here we check that
the Stirling expansion defining its ordinary differential equation acts
as specified on every rational formal power series. We also check its
stated differential order, including the order-zero case.
-/
namespace SameGame.Arithmetic.Euler
open Polynomial
noncomputable section

theorem stirling_zero {m i : ℕ} (h : m < i) : stirling m i = 0 := by
  induction m generalizing i with
  | zero => cases i with
    | zero => omega
    | succ i => rw [stirling]
  | succ m ih =>
    cases i with
    | zero => omega
    | succ i => rw [stirling,ih (by omega),ih (by omega),mul_zero,add_zero]

theorem stirling_self (m : ℕ) : stirling m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [stirling,stirling_zero (Nat.lt_succ_self m),mul_zero,add_zero,ih]

theorem desc_step (n i : ℕ) : n.descFactorial (i+1) + i*n.descFactorial i =
    n*n.descFactorial i := by
  rw [Nat.descFactorial_succ,← Nat.add_mul]
  rcases le_or_gt i n with hi|hi
  · rw [Nat.sub_add_cancel hi]
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi,mul_zero,mul_zero]

theorem stirling_power (n m d : ℕ) (hm : m ≤ d) :
    ∑ i ∈ Finset.range (d+1), stirling m i * n.descFactorial i = n^m := by
  induction m with
  | zero =>
    rw [Finset.sum_range_succ']
    simp [stirling]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [stirling, zero_mul, add_zero, add_mul (stirling m _), Finset.sum_add_distrib]
    have he : ∑ i ∈ Finset.range d, (i+1)*stirling m (i+1)*n.descFactorial (i+1) =
      ∑ i ∈ Finset.range (d+1), i*stirling m i*n.descFactorial i := by
      rw [Finset.sum_range_succ']
      simp
    have he' : ∑ i ∈ Finset.range d, stirling m i * n.descFactorial (i+1) =
      ∑ i ∈ Finset.range (d+1), stirling m i * n.descFactorial (i+1) := by
      rw [Finset.sum_range_succ,stirling_zero (show m < d by omega),zero_mul,add_zero]
    rw [he,he',← Finset.sum_add_distrib,pow_succ',← ih (by omega),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm i, mul_assoc (stirling m i), ← mul_add,desc_step,mul_left_comm]

theorem degree_le (L : Euler) {j : ℕ} (hj : j ∈ Finset.range (L.k+1)) :
    (L.P j).natDegree ≤ L.order :=
  Finset.le_sup (f := fun i => (L.P i).natDegree) hj

theorem leading_coeff (L : Euler) {j : ℕ} (hj : j ∈ Finset.range (L.k+1)) :
    (L.ordinary L.order).coeff (j+L.order) = (L.P j).coeff L.order := by
  rw [ordinary,finsetSum_coeff,Finset.sum_eq_single_of_mem j hj]
  · rw [finsetSum_coeff,Finset.sum_eq_single_of_mem L.order
      (Finset.mem_range.mpr (Nat.lt_succ_self _))]
    · simp [coeff_C_mul_X_pow,stirling_self]
    · intro i hi hn
      have := Finset.mem_range.mp hi
      simp [coeff_C_mul_X_pow,stirling_zero (show i < L.order by omega)]
  · intro i _ hi
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero (fun _ _ => by rw [coeff_C_mul_X_pow, if_neg (by omega)])

theorem ordinary_leading_ne_zero (L : Euler) : L.ordinary L.order ≠ 0 := by
  have h0 : 0 ∈ Finset.range (L.k+1) := Finset.mem_range.mpr (by omega)
  have h : ∃ j ∈ Finset.range (L.k+1), L.order = (L.P j).natDegree ∧ L.P j ≠ 0 := by
    by_cases h : L.order = 0
    · exact ⟨0,h0,le_antisymm (by omega) (degree_le L h0),L.left⟩
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup _ ⟨0,h0⟩ (fun i => (L.P i).natDegree)
    refine ⟨j,hj,he,fun hz => h ?_⟩
    rw [show L.order = _ from he,hz,natDegree_zero]
  obtain ⟨j,hj,hord,hne⟩ := h
  have hc := leading_coeff L hj
  rw [hord,coeff_natDegree] at hc
  intro hz
  rw [hord] at hz
  rw [hz,coeff_zero] at hc
  exact (leadingCoeff_ne_zero.mpr hne) hc.symm

theorem coeff_desc (v : PowerSeries ℚ) (n i : ℕ) :
    PowerSeries.coeff (R := ℚ) n (PowerSeries.X ^ i * (PowerSeries.derivative (R := ℚ))^[i] v) =
      (n.descFactorial i : ℚ) * PowerSeries.coeff (R := ℚ) n v := by
  induction i generalizing n v with
  | zero => simp
  | succ i ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_X_pow_mul',if_neg (by omega),
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,zero_mul]
    | succ n =>
      rw [pow_succ',mul_assoc,Function.iterate_succ_apply,← pow_one (PowerSeries.X : PowerSeries ℚ)]
      rw [PowerSeries.coeff_X_pow_mul, pow_one,ih,PowerSeries.coeff_derivative,
        Nat.succ_descFactorial_succ,Nat.cast_mul,Nat.cast_succ]
      ring

private theorem coe_sum {ι : Type} (S : Finset ι) (f : ι → Polynomial ℚ) :
    ((∑ i ∈ S, f i : Polynomial ℚ) : PowerSeries ℚ) =
      ∑ i ∈ S, (f i : PowerSeries ℚ) := by
  ext n
  rw [coeff_coe,finsetSum_coeff,_root_.map_sum]
  simp only [coeff_coe]

/-- The ordinary differential operator on rational formal power series. -/
def differential (L : Euler) (v : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ i ∈ Finset.range (L.order+1),
    (((L.ordinary i).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
      (PowerSeries.derivative (R := ℚ))^[i] v

private theorem monomial (v : ℕ → ℚ) (n i j : ℕ) (a : ℤ) :
    PowerSeries.coeff (R := ℚ) n
      ((((C a * X ^ (j+i)).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
      (PowerSeries.derivative (R := ℚ))^[i] (PowerSeries.mk v)) =
    if j ≤ n then (a:ℚ) * ((n-j).descFactorial i * v (n-j)) else 0 := by
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    coe_mul,coe_C,coe_pow,coe_X,pow_add,mul_assoc,mul_assoc,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',coeff_desc,PowerSeries.coeff_mk]
  split <;> simp

private theorem stirling_sum {d m : ℕ} (hm : m ≤ d) (n : ℕ) (a : ℤ) (x : ℚ) :
    ∑ i ∈ Finset.range (d+1), Int.cast (a * (stirling m i : ℤ)) *
      ((n.descFactorial i : ℚ) * x) = Int.cast (a * (n:ℤ)^m) * x := by
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast, ← Nat.cast_pow]
  rw [← stirling_power n m d hm,Nat.cast_sum,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul]
  ring

/-- Coefficientwise verification of the Euler-to-ordinary conversion. -/
theorem coeff_differential (L : Euler) (v : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff (R := ℚ) n (L.differential (PowerSeries.mk v)) =
    action L.k L.P v n := by
  simp only [differential,ordinary,Polynomial.map_sum,coe_sum,Finset.sum_mul,
    _root_.map_sum,monomial]
  rw [action,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  by_cases hn : j ≤ n
  · simp only [if_pos hn]
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (degree_le L hj)),Int.cast_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact stirling_sum (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) (n-j)
      ((L.P j).coeff m) (v (n-j))
  · simp [hn]

theorem kills_iff_differential (L : Euler) (v : ℕ → ℚ) :
    L.kills v ↔ L.differential (PowerSeries.mk v) = 0 := by
  constructor
  · intro h
    ext n
    rw [coeff_differential,h n,_root_.map_zero]
  · intro h n
    rw [← coeff_differential,h,_root_.map_zero]

end
end SameGame.Arithmetic.Euler
