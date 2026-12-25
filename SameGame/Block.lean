module

public import SameGame.Rows
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Block transition data for the joint recurrence
-/

namespace SameGame.Arithmetic
open Polynomial Matrix

/-- The coefficient filtration of sums of polynomials in pX times
polynomials in X of degree at most E. -/
def Scaled (p E : ℕ) (P : Polynomial ℤ) : Prop :=
  ∀ i, (p : ℤ)^(i-E) ∣ P.coeff i

end SameGame.Arithmetic
