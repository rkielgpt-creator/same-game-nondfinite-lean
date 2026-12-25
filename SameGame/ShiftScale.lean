module

public import SameGame.ShiftRank
public import SameGame.DetBudget
public import SameGame.Mahler
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! # Scales and entry bounds for a shift determinant -/

namespace SameGame.ShiftLoss
open Polynomial Matrix Arithmetic

/-- For a loss threshold parameter C and m = deg(q)^2, one unit of
the chosen modulus exponent requires this many lengths per residue. -/
def width (C m : ℕ) := C*(m+1)*m + 3

theorem width_pos (C m : ℕ) : 0 < width C m := by unfold width; omega

theorem scale {N A p C m : ℕ} (hC : 0 < C) (hp : 0 < p)
    (ha : width C m ≤ A) (large : A*N < p^2) (small : A*p ≤ N) :
    A < p ∧ ∃ s : ℕ, 0 < s ∧ N ≤ 2*width C m*p*s ∧ C ≤ C*(m+1)*s ∧
      s + m ≤ C*(m+1)*s / C ∧
      ∀ j ≤ C*(m+1)*s, j*m+1+s ≤ p ∧ p*(j*m+1+s+s) ≤ N := by
  have hA := (width_pos C m).trans_le ha
  have Np := (Nat.le_mul_of_pos_left p hA).trans small
  rw [pow_two] at large
  have ap : A < p := Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_le_mul_left A Np).trans_lt large)
  have b := (Nat.mul_le_mul_right p ha).trans small
  have bp := Nat.mul_pos (width_pos C m) hp
  let s := N / (width C m*p)
  have sp : 0 < s := Nat.div_pos b bp
  have cover : N ≤ 2*width C m*p*s :=
    calc
      N ≤ width C m*p*(s+1) := (Nat.lt_mul_div_succ N bp).le
      _ ≤ width C m*p*(s+s) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*width C m*p*s := by ring
  have lift : s + m ≤ (m+1)*s := by
    rw [Nat.add_mul,one_mul]
    have := Nat.le_mul_of_pos_right m sp
    omega
  refine ⟨ap,s,sp,cover,?_,?_,?_⟩
  · rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · rw [Nat.le_div_iff_mul_le hC,mul_comm _ C, mul_assoc]
    exact Nat.mul_le_mul_left C lift
  · intro j hj
    have window : p*(j*m+1+s+s) ≤ N := by
      have h : j*m+1+s+s ≤ width C m * s := by
        unfold width
        rw [Nat.add_mul, mul_assoc (C*(m+1)) m s, mul_comm m s,
          ← mul_assoc (C*(m+1)) s m]
        have := Nat.mul_le_mul_right m hj
        omega
      exact (Nat.mul_le_mul_left p h).trans (by
        rw [← mul_assoc,mul_comm p]
        exact Nat.mul_div_le _ _)
    refine ⟨?_,window⟩
    have up : N < p*p := (Nat.le_mul_of_pos_left _ hA).trans_lt large
    have := Nat.lt_of_mul_lt_mul_left (window.trans_lt up)
    omega

private theorem binomial (n i : ℕ) : n.choose i ≤ 2^n := by
  by_cases hn : n = 0
  · subst n
    cases i <;> simp
  exact Nat.choose_le_two_pow n i

theorem entry {k D H B : ℕ} {a : ℕ → ℤ} (hk : 0 < k) (hD : 0 < D)
    (growth : ∀ n, (a n).natAbs ≤ 2^(B*(n+1))) (w : Fin k × Fin D) (n : Fin (H*D)) :
    ((n.val.choose w.2.val : ℤ) * a (n.val+w.1.val)).natAbs ≤
      2^((H+B*(H+1)) * (k*D)) := by
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  refine (Nat.mul_le_mul (binomial _ _) (growth _)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have small : n.val < H*(k*D) :=
    n.isLt.trans_le (Nat.mul_le_mul_left H (Nat.le_mul_of_pos_left D hk))
  have bound : n.val+w.1.val+1 ≤ (H+1)*(k*D) := by
    rw [Nat.add_mul,one_mul]
    have := Nat.le_mul_of_pos_right k hD
    omega
  rw [Nat.add_mul,mul_assoc B]
  exact Nat.add_le_add small.le (Nat.mul_le_mul_left _ bound)
end SameGame.ShiftLoss
