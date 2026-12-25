module

public import SameGame.Balanced
public import SameGame.Ternary
public import SameGame.Reduction
public import SameGame.Differential

@[expose] public section

/-! Matching the integer and word parameters in the reduction. -/
namespace SameGame

open Selector Sizes

variable {m : ℕ}

theorem selector_length {α : Type} (t : Selector.Tree α) (count : t.menu.length = r m)
    (size : t.menu.flatten.length = 800*12+1200*(r m-12))
    (head : t.head.length = 2) : t.word.length = N m := by
  have h := t.length_formula
  rw [head,count,size] at h
  have : 12 ≤ r m := by unfold r; omega
  unfold N
  omega

theorem delay_of_selectors
    (sel : ∀ m : ℕ, 2 ≤ m → ∃ u : List (Fin (a m)),
      u.length = N m ∧ eventual Win u ∧
      (∀ d, 0 < d → d ≤ Q m → ¬ Win (power u d)) ∧
      ∀ d, 0 < d → d ≤ Q m → BoundedPieces (power u d) (K m)) : Delayed := by
  refine ⟨10^15, ?_⟩
  intro m hm
  obtain ⟨u,hlen,⟨k,hk,win⟩,fail,pieces⟩ := sel m hm
  obtain ⟨no,yes⟩ := ternary_delay u pieces fail
  refine ⟨u.flatMap (Code.word (K m)), ?_, ⟨k,hk,yes _ win⟩,?_⟩
  · rw [Code.length_image u hlen]
    exact size_bound hm
  exact fun j hj le => no j hj (le.trans (power_bound hm))

end SameGame
