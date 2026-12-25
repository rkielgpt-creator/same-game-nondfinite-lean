module

public import SameGame.Menu
public import SameGame.PieceCount
public import SameGame.Privacy

@[expose] public section

/-! The one extra copy in the periodic formulation of Proposition 10
fits within the graph's lower bound. -/
namespace SameGame.Menu

open Sizes TreeCuts Selector
variable {m : ℕ} {t : Tree (Fin (a m))} {F : Views (Fin (a m))}

theorem loses_extra (hm : 2 ≤ m) (h : t.menu = words m hm) (w : F.Well 0 t [] []) :
    LosesThrough t.word (Q m + 1) := by
  intro d hd hle win
  have hl : ∀ steps : List (List (Fin (a m))), 0 < steps.length →
      (∀ cmd ∈ steps, cmd ∈ t.menu) → Win steps.flatten → L m ≤ steps.length := by
    intro steps pos mem hwin
    by_contra! lt
    exact no_short m hm steps (by rw [h] at mem; exact mem) pos lt hwin
  have lb := Views.selector_lower w hl hd win
  rw [h,count] at lb
  exact (Nat.not_le_of_lt (menu_slack hm)) (lb.trans (Nat.mul_le_mul_left _ hle))

theorem bounded_extra (hm : 2 ≤ m) (h : t.menu = words m hm) :
    ∀ cmds : List (List (Fin (a m))), cmds.length ≤ t.menu.length * (Q m+1) →
      (∀ c ∈ cmds, c ∈ t.menu) → BoundedPieces cmds.flatten 19 := by
  intro cmds len mem ps win sub
  rw [h,count] at len
  rw [h] at mem
  apply pieces_nineteen m hm cmds mem (len.trans_lt (menu_slack hm))
  obtain ⟨u,v,eq⟩ := sub
  exact ⟨u,v,ps,eq.symm,rfl,fun z hz => ⟨List.length_pos_iff.mp (win z hz).1,(win z hz).2⟩⟩

end SameGame.Menu
