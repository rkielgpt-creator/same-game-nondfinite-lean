module

public import SameGame.Euler

@[expose] public section

/-!
# From an eventual recurrence to a minimal annihilator

The multiplier in θ used below kills the entire finite initial error.
Multiplication on the left shifts θ by j in the coefficient of z^j.
-/
namespace SameGame.Arithmetic
open Polynomial

def naturalSeries (a : ℕ → ℕ) (n : ℕ) : ℚ := a n

theorem action_high (k : ℕ) (P : ℕ → Polynomial ℤ) (v : ℕ → ℚ) (m : ℕ) :
    action k P v (m+k) = ∑ i ∈ Finset.range (k+1),
      Int.cast ((P (k-i)).eval ((m+i:ℕ):ℤ)) * v (m+i) := by
  unfold action
  rw [← Finset.sum_range_reflect, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [if_pos (show k-i ≤ m+k by omega), show m+k-(k-i)=m+i by omega]

namespace Euler

noncomputable def truncateError (N j : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range N, (X + C ((j:ℤ)-i))

theorem truncateError_ne_zero (N j : ℕ) : truncateError N j ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact leadingCoeff_ne_zero.mp (by rw [leadingCoeff_X_add_C]; exact one_ne_zero)

theorem truncateError_eval {n j : ℕ} (hj : j ≤ n) (N : ℕ) :
    (truncateError N j).eval ((n-j:ℕ):ℤ) = ∏ i ∈ Finset.range N, ((n:ℤ)-i) := by
  rw [truncateError, eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_add, eval_X, eval_C, Int.ofNat_sub hj]
  ring

theorem truncateError_kills {k N : ℕ} {P : ℕ → Polynomial ℤ} {v : ℕ → ℚ}
    (hv : ∀ n ≥ N, action k P v n = 0) (n : ℕ) :
    action k (fun j => truncateError N j * P j) v n = 0 := by
  let c := ∏ i ∈ Finset.range N, ((n:ℤ)-i)
  have he : action k (fun j => truncateError N j * P j) v n = (c:ℚ) * action k P v n := by
    unfold action
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · next hj => rw [eval_mul, truncateError_eval hj, Int.cast_mul, mul_assoc]
    · exact (mul_zero _).symm
  rw [he]
  by_cases h : N ≤ n
  · rw [hv _ h, mul_zero]
  · have hz : c = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n < N)) (sub_self _)
    rw [hz, Int.cast_zero, zero_mul]

/-- Trailing zero coefficients can be omitted without changing the operator. -/
theorem trim {k : ℕ} {P : ℕ → Polynomial ℤ} {v : ℕ → ℚ}
    (hp : P 0 ≠ 0) (hv : ∀ n, action k P v n = 0) :
    ∃ L : Euler, L.kills v := by
  classical
  let S := (Finset.range (k+1)).filter fun i => P i ≠ 0
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩⟩
  let l := S.max' hS
  obtain ⟨hl,hl'⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  have hlk : l < k+1 := Finset.mem_range.mp hl
  refine ⟨⟨l,P,hp,hl'⟩, ?_⟩
  intro n
  change action l P v n = 0
  rw [← hv n]
  unfold action
  refine Finset.sum_subset (Finset.range_mono hlk) ?_
  intro i hi hi'
  have hz : P i = 0 := by
    by_contra h
    have hli : i ≤ l := Finset.le_max' S i (Finset.mem_filter.mpr ⟨hi,h⟩)
    exact hi' (Finset.mem_range.mpr (Nat.lt_succ_of_le hli))
  simp [hz]

/-- Homogenize the recurrence and translate it to the Euler basis. -/
theorem exists_kills {a : ℕ → ℕ} (h : PRecursive a) :
    ∃ L : Euler, L.kills (naturalSeries a) := by
  obtain ⟨k,q,hq,N,hrec⟩ := h
  let P := fun j : ℕ => (q (k-j)).comp (X+C (-((k-j:ℕ):ℤ)))
  have hp : P 0 ≠ 0 := comp_X_add_C_ne_zero_iff.mpr hq
  have act : ∀ n ≥ N+k, action k P (naturalSeries a) n = 0 := by
    intro n hn
    obtain ⟨m,rfl⟩ : ∃ m, n = m+k := ⟨n-k, by omega⟩
    rw [action_high]
    have eqn := congrArg (Int.cast (R := ℚ)) (hrec m (by omega))
    rw [Int.cast_sum, Int.cast_zero] at eqn
    refine Eq.trans (Finset.sum_congr rfl ?_) eqn
    intro i hi
    have := Finset.mem_range.mp hi
    simp only [P, show k-(k-i) = i by omega, eval_comp, eval_add, eval_X, eval_C,
      Nat.cast_add, add_neg_cancel_right, Int.cast_mul, Int.cast_natCast, naturalSeries]
  exact trim (mul_ne_zero (truncateError_ne_zero _ _) hp) (truncateError_kills act)

theorem exists_minimal {v : ℕ → ℚ} (h : ∃ L : Euler, L.kills v) :
    ∃ L : Euler, L.minimal v := by
  classical
  have order_set : ∃ d, ∃ L : Euler, L.kills v ∧ L.order = d := by
    obtain ⟨L,hL⟩ := h
    exact ⟨L.order, L, hL, rfl⟩
  obtain ⟨L,hL,he⟩ := Nat.find_spec order_set
  refine ⟨L,hL,?_⟩
  intro J hJ
  rw [he]
  exact Nat.find_min' order_set ⟨J,hJ,rfl⟩

end Euler

end SameGame.Arithmetic
