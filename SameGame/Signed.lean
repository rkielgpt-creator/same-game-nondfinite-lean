module

public import SameGame.Reduction
public import SameGame.Joint
public import SameGame.Certificates
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! The signed sequence version of the prime-section theorem.
The natural-number proof is transported by adding B^n to both sequences
at positive indices. This also permits arbitrary terms at index zero. -/
namespace SameGame.Signed

open Arithmetic Polynomial Finset

def Rec (u : ℕ → ℤ) : Prop :=
  ∃ (h : ℕ) (q : ℕ → Polynomial ℤ), q h ≠ 0 ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ i ∈ range (h+1), (q i).eval (n:ℤ) * u (n+i) = 0

def Limit (u v : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime →
    u (p*n) ≡ v n [ZMOD (p:ℤ)]

variable {u v : ℕ → ℤ} {B : ℕ}

private noncomputable def shift (q : Polynomial ℤ) := q.comp (X+1)

private theorem shift_ne {q : Polynomial ℤ} (h : q ≠ 0) : shift q ≠ 0 := by
  intro e
  apply h
  have he := congrArg (fun z : Polynomial ℤ => z.comp (X-1)) e
  simpa [shift,comp_assoc] using he

/-- Eliminate the known exponential forcing by a first-order relation. -/
theorem perturb (h : Rec u) (s t : ℤ) (e : ∀ n, 0 < n → v n = u n + s*t^n) : Rec v := by
  obtain ⟨k,q,hq,N,h⟩ := h
  let R := ∑ i ∈ range (k+1), q i * C (t^i)
  let Y (n : ℕ) := ∑ i ∈ range (k+1), (q i).eval (n:ℤ) * v (n+i)
  have forced (n : ℕ) (hn : N+1 ≤ n) : Y n = R.eval (n:ℤ) * (s*t^n) := by
    unfold Y R
    rw [eval_finsetSum,sum_mul, ← zero_add ((∑ i ∈ range (k+1),
      eval (n:ℤ) (q i * C (t^i)) * (s*t^n))), ← h n (by omega), ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [eval_mul,eval_C,e _ (by omega),pow_add]
    ring
  by_cases hr : R = 0
  · refine ⟨k,q,hq,N+1,?_⟩
    intro n hn
    simpa only [hr,eval_zero,zero_mul] using forced n hn
  let P (i : ℕ) := if i = 0 then 0 else shift (q (i-1))
  let Q (i : ℕ) := if i = k+1 then 0 else q i
  refine ⟨k+1,fun i => R * P i - C t * shift R * Q i, ?_, N+1, ?_⟩
  · simpa [P,Q] using mul_ne_zero hr (shift_ne hq)
  intro n hn
  have left : ∑ i ∈ range (k+1+1), (P i).eval (n:ℤ) * v (n+i) = Y (n+1) := by
    rw [sum_range_succ']
    simp [P,shift,eval_comp,Y]
    apply sum_congr rfl
    intro i _
    rw [show n+(i+1) = n+1+i by omega]
  have right : ∑ i ∈ range (k+1+1), (Q i).eval (n:ℤ) * v (n+i) = Y n := by
    rw [sum_range_succ]
    have last : Q (k+1) = 0 := if_pos rfl
    rw [last,eval_zero,zero_mul,add_zero]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≠ k+1 := (mem_range.mp hi).ne
    simp [Q,hi']
  simp only [eval_sub,eval_mul,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  rw [left,right,forced n hn,forced _ (by omega)]
  simp only [shift,eval_comp,eval_add,eval_X,eval_one,eval_C,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

def raise (B : ℕ) (u : ℕ → ℤ) (n : ℕ) :=
  if n = 0 then (0 : ℕ) else (u n + (B : ℤ)^n).toNat

def Bound (B : ℕ) (u : ℕ → ℤ) := ∀ n : ℕ, 0 < n → |u n| ≤ (B:ℤ)^n

theorem raised (h : Bound B u) (n : ℕ) (hn : 0 < n) :
    (raise B u n : ℤ) = u n + (B:ℤ)^n := by
  rw [raise, if_neg hn.ne', Int.toNat_of_nonneg]
  have := (abs_le.mp (h n hn)).1
  omega

theorem raised_le (h : Bound B u) (n : ℕ) : raise B u n ≤ (2*B)^n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [raise]
  have hs : (raise B u n : ℤ) ≤ 2*(B:ℤ)^n := by
    rw [raised h _ hn]
    have := (abs_le.mp (h n hn)).2
    omega
  rw [Nat.mul_pow]
  exact (show raise B u n ≤ 2*B^n by exact_mod_cast hs).trans
    (Nat.mul_le_mul_right _ (Nat.le_self_pow hn.ne' _))

theorem rec_raise (h : Bound B u) : PRecursive (raise B u) ↔ Rec u := by
  change Rec (fun n => (raise B u n : ℤ)) ↔ _
  constructor
  · intro h'
    apply perturb h' (-1) B
    intro n hn
    rw [raised h _ hn]
    ring
  · intro h'
    apply perturb h' 1 B
    intro n hn
    rw [raised h _ hn,one_mul]

theorem congr (hu : Bound B u) (hv : Bound B v) {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    raise B u (p*n) ≡ raise B v n [MOD p] ↔ u (p*n) ≡ v n [ZMOD (p:ℤ)] := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← Int.natCast_modEq_iff,raised hu _ (Nat.mul_pos hp.pos hn),raised hv _ hn]
  have pow : (B:ℤ)^(p*n) ≡ (B:ℤ)^n [ZMOD (p:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_pow,Int.cast_pow,pow_mul,ZMod.pow_card]
  exact ⟨pow.add_right_cancel, fun he => he.add pow⟩

theorem pointwise (hu : Bound B u) (hv : Bound B v) (hp : Limit u v) :
    Pointwise (raise B u) (raise B v) := by
  intro n hn
  obtain ⟨N,h⟩ := hp n hn
  exact ⟨N,fun p hN prime => (congr hu hv prime hn).mpr (h p hN prime)⟩

/-- The pointwise congruences alone give the recurrence of the limit. -/
theorem limit_rec (hu : Bound B u) (hv : Bound B v) (ha : Rec u) (hp : Limit u v) : Rec v :=
  (rec_raise hv).mp (pRecursive_of_pointwise ((rec_raise hu).mpr ha) (pointwise hu hv hp))

end SameGame.Signed
