module

public import SameGame.Integration
public import SameGame.Hide
public import SameGame.PieceBound
public import SameGame.MenuBridge

@[expose] public section

/-! Assembly of the explicit family. We have one spare period in the
lower bound on the selector. This lets us embed all shorter windows of
the infinite repetition, regardless of their starting offset. -/
namespace SameGame

open Selector Sizes TreeCuts

variable {m : ℕ}

theorem intermediate (hm : 2 ≤ m) :
    ∃ t : Selector.Tree (Fin (a m)), t.menu = Menu.words m hm ∧
      t.markers.Nodup ∧ t.markers.Disjoint t.menu.flatten ∧ height t ≤ H m ∧
      t.word.length = N m ∧ Win (power t.word (7*2^(M m)-10)) ∧
      LosesThrough t.word (Q m+1) := by
  obtain ⟨t,ht,nd,dis,hh,hd⟩ := Selector.Tree.balanced (Menu.words m hm)
    (Menu.count m hm) (Menu.slots m) (Menu.small m hm)
  have hc : t.menu.length = r m := by rw [ht, Menu.count]
  obtain ⟨F,view⟩ := Selector.Tree.private_well nd dis
  exact ⟨t,ht,nd,dis,hh,selector_length t hc (by rw [ht, Menu.size]) hd,
    Menu.realizes m hm t ht, Menu.loses_extra hm ht view⟩

theorem selector_pieces (hm : 2 ≤ m) (t : Selector.Tree (Fin (a m)))
    (ht : t.menu = Menu.words m hm) (nd : t.markers.Nodup)
    (dis : t.markers.Disjoint t.menu.flatten) (hh : height t ≤ H m) :
    BoundedPieces (power t.word (Q m+1)) (K m) := by
  intro ps hw sub
  obtain ⟨bs,be,win,⟨pre,post,he⟩,short⟩ := shortest_exists hw sub
  obtain ⟨F,view⟩ := Selector.Tree.private_well nd dis
  have hc : ∀ c ∈ t.menu, 0 < c.length ∧ c.length ≤ 1200 := by
    rw [ht]; exact Menu.width m hm
  have ub := fun c h => (hc c h).2
  have hn := Menu.loses_extra hm ht view
  have rule := hide_of_shortest (F := F) (J := 1200) hn win he.symm short
  obtain ⟨mask,safe,layout⟩ := make_layout view ub rule
  have tr := trace_of_safe view (private_markers nd dis) layout (fun _ h => h)
    win he.symm (fun _ h => (hc _ h).1) safe
  have h := short_count hn ub win he.symm tr (Menu.bounded_extra hm ht)
  unfold K
  omega

/-- Explicit bounds at the parameters of the appendix. -/
theorem explicit_delay (hm : 2 ≤ m) :
    ∃ w : List (Fin 3), w.length = size m ∧
      Win (power w (7*2^(M m)-10)) ∧ LosesThrough w (Q m+1) := by
  obtain ⟨t,ht,nd,dis,hh,hlen,win,no⟩ := intermediate hm
  have b := selector_pieces hm t ht nd dis hh
  refine ⟨t.word.flatMap (Code.word (K m)),Code.length_image _ hlen,
    Code.lift_power (K m) _ _ win, ?_⟩
  intro d hd hle h
  apply no d hd hle
  have sub : power t.word d <:+: power t.word (Q m+1) := by
    refine ⟨[], power t.word (Q m+1-d), ?_⟩
    rw [List.nil_append, ← Views.power_add,Nat.add_sub_of_le hle]
  exact (ternary_iff t.word d (fun ps hw hx => b ps hw (hx.trans sub))).mp h

/-- The integer size bound and the superexponential delay. -/
theorem delayed_words : Delayed := by
  refine ⟨10^15,?_⟩
  intro m hm
  obtain ⟨w,width,win,no⟩ := explicit_delay hm
  exact ⟨w,width.le.trans (size_bound hm),⟨_,Menu.pos m hm,win⟩,
    fun d hd hle => no d hd ((hle.trans (power_bound hm)).trans (Nat.le_succ _))⟩

end SameGame
