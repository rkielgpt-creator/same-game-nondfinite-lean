module

public import SameGame.Privacy

@[expose] public section

/-! A subtree's marker letters are absent from the prefix and suffix
surrounding the occurrence of that subtree. -/
namespace SameGame.TreeCuts
open Selector List

variable {α : Type}

def Apart (t : Tree α) (l r : List α) : Prop :=
  match t with
  | .leaf _ => True
  | .node p q xl yl xr yr a b =>
    let left := l ++ [p,q]
    let mid := left ++ a.child p q xl yl
    let after := b.child p q xr yr ++ r
    let fresh (u : Tree α) (s t : List α) := ∀ x ∈ u.markers, x ∉ s ++ t
    fresh a left after ∧ fresh b mid r ∧
    Apart a (left ++ Views.enter p q xl yl a) (Views.leave xl yl ++ after) ∧
    Apart b (mid ++ Views.enter p q xr yr b) (Views.leave xr yr ++ r)

open Selector.Tree
set_option grind.warning false

/-- When recursing inside a child, its own head may have been copied
into the doubled reverse. No strictly deeper marker has been copied. -/
private theorem private_aux {t : Tree α} {l r : List α} (nodup : t.markers.Nodup)
    (disj : t.markers.Disjoint t.menu.flatten)
    (outer : ∀ z ∈ t.markers, z ∈ l ++ r → z ∈ t.head) :
    Apart t l r := by
  induction t generalizing l r with
  | leaf _ => exact True.intro
  | node p q xl yl xr yr a b ia ib =>
    rw [markers, append_assoc, nodup_append, nodup_append] at nodup
    obtain ⟨_,⟨ha,hb,hab⟩,hd⟩ := nodup
    rw [markers, append_assoc, menu, flatten_append, disjoint_append_left,
      disjoint_append_left] at disj
    obtain ⟨_,hd₁,hd₂⟩ := disj
    obtain ⟨haa,hab'⟩ := disjoint_append_right.mp hd₁
    obtain ⟨hba,hbb⟩ := disjoint_append_right.mp hd₂
    rw [markers, append_assoc, Tree.head] at outer
    have outside : ∀ z ∈ a.markers ++ b.markers,
        z ∉ [p,q,xl,yl,xr,yr] ∧ z ∉ l ++ r := by
      intro z hz
      have h6 : z ∉ [p,q,xl,yl,xr,yr] := fun h => hd z h z hz rfl
      have h2 : z ∉ [p,q] := by
        simp at h6 ⊢
        exact ⟨h6.1,h6.2.1⟩
      exact ⟨h6, fun h => h2 (outer z (mem_append_right _ hz) h)⟩
    have left (z : α) (hz : z ∈ a.markers) :
        z ∉ [p,q,xl,yl,xr,yr] ∧ z ∉ l ++ r ∧ z ∉ b.word := by
      obtain ⟨h1,h2⟩ := outside z (mem_append_left _ hz)
      exact ⟨h1,h2,fun h => (mem_word b h).elim (fun hm => hab z hz z hm rfl) (hab' hz)⟩
    have right (z : α) (hz : z ∈ b.markers) :
        z ∉ [p,q,xl,yl,xr,yr] ∧ z ∉ l ++ r ∧ z ∉ a.word := by
      obtain ⟨h1,h2⟩ := outside z (mem_append_right _ hz)
      exact ⟨h1,h2,fun h => (mem_word a h).elim (fun hm => hab z hm z hz rfl) (hba hz)⟩
    refine ⟨?_,?_,ia ha haa ?_,ib hb hbb ?_⟩
    · intro z hz
      have hh := left z hz
      clear * - hh
      simp only [mem_child,mem_append,mem_cons,not_mem_nil] at hh ⊢
      grind
    · intro z hz
      have hh := right z hz
      clear * - hh
      simp only [mem_child,mem_append,mem_cons,not_mem_nil] at hh ⊢
      grind
    · intro z hz hx
      have hh := left z hz
      clear * - hh hx
      simp only [mem_child,mem_enter,Views.leave,mem_append,mem_cons,not_mem_nil] at hh hx
      grind
    · intro z hz hx
      have hh := right z hz
      clear * - hh hx
      simp only [mem_child,mem_enter,Views.leave,mem_append,mem_cons,not_mem_nil] at hh hx
      grind

theorem private_markers {t : Tree α} (nodup : t.markers.Nodup)
    (disj : t.markers.Disjoint t.menu.flatten) : Apart t [] [] :=
  private_aux nodup disj (by simp)

end SameGame.TreeCuts
