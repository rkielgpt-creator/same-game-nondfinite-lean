module

public import SameGame.Fundamental
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

namespace SameGame.Arithmetic
open Polynomial Matrix

/-- Coefficient of z^n after application of an operator in Euler form. -/
def action (k : ℕ) (P : ℕ → Polynomial ℤ) (v : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k+1), if j ≤ n then
    Int.cast ((P j).eval ((n-j:ℕ):ℤ)) * v (n-j) else 0

structure Euler where
  k : ℕ
  P : ℕ → Polynomial ℤ
  left : P 0 ≠ 0
  right : P k ≠ 0

namespace Euler

def kills (L : Euler) (v : ℕ → ℚ) : Prop := ∀ n, action L.k L.P v n = 0

def order (L : Euler) : ℕ :=
  (Finset.range (L.k+1)).sup (fun j => (L.P j).natDegree)

def minimal (L : Euler) (v : ℕ → ℚ) : Prop :=
  L.kills v ∧ ∀ J : Euler, J.kills v → L.order ≤ J.order

/-- Stirling numbers of the second kind for converting Euler powers
to ordinary derivatives. -/
def stirling : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, j+1 => stirling n j + (j+1)*stirling n (j+1)

/-- Polynomial multiplying the i-th ordinary derivative. -/
noncomputable def ordinary (L : Euler) (i : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (L.k+1), ∑ m ∈ Finset.range (L.order+1),
    C ((L.P j).coeff m * (stirling m i : ℤ)) * X^(j+i)

end Euler
end SameGame.Arithmetic
