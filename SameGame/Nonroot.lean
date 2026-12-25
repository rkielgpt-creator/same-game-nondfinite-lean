module

public import SameGame.EulerReduction
public import SameGame.RationalRoots

@[expose] public section

namespace SameGame.Arithmetic
open Polynomial

theorem eventual_nonroot {P : Polynomial ℤ} (hp : P ≠ 0) :
    ∃ M : ℕ, ∀ n ≥ M, P.eval (n:ℤ) ≠ 0 := by
  obtain ⟨x,hx⟩ := (finite_setOf_isRoot hp).bddAbove
  refine ⟨x.natAbs+1, ?_⟩
  intro n hn hv
  have h : (n:ℤ) ≤ x := hx hv
  omega

end SameGame.Arithmetic
