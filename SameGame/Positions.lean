module

public import SameGame.PrivateMarkers
public import SameGame.Project

@[expose] public section

/-!
# Locating marker occurrences in every copy of the period

A node whose parent was hidden remains entirely hidden. Consequently
one can pass from the global layout to the same pair of alternatives
at any fixed node, in every period. The full contextual data are kept
to justify projection to the private pair of that node.
-/

namespace SameGame.TreeCuts
open List Selector

variable {α : Type} {F : Views α} {M C : ℕ → Prop} {V l r : List α}
  {a b k j n d : ℕ} {t u v : Tree α} {p q x y xl yl xr yr : α}

def Shut (M C : ℕ → Prop) (a k : ℕ) := Blank M a k ∧ NoCut C a k

theorem Shut.sub (h : Shut M C a k) (hl : a ≤ b) (hr : b+j ≤ a+k) : Shut M C b j := by
  refine ⟨fun i hi hi' => h.1 i (by omega) (by omega),?_⟩
  exact fun i hi hi' hi'' => h.2 i hi (by omega) (by omega)

structure Ground (F : Views α) (M C : ℕ → Prop) (V : List α) (n d : ℕ)
    (t : Tree α) (l r : List α) : Prop where
  eq : V = l ++ t.word ++ r
  well : F.Well d t l r
  apart : Apart t l r
  cmd : ∀ c ∈ t.menu, 0 < c.length
  shape : ∀ m < n, let i := m*V.length+l.length
                   Shut M C i t.word.length ∨ Shape M C i t

structure Station (F : Views α) (M C : ℕ → Prop) (V : List α) (n d : ℕ)
    (t : Tree α) (l r : List α) (p q x y : α) : Prop where
  delim : F.Delim d p q
  priv : F.Private p q x y t l r
  eq : V = l ++ t.child p q x y ++ r
  well : F.Well (d+1) t (l ++ Views.enter p q x y t) (Views.leave x y ++ r)
  apart : Apart t (l ++ Views.enter p q x y t) (Views.leave x y ++ r)
  fresh : ∀ z ∈ t.markers, z ∉ l ++ r
  cmd : ∀ c ∈ t.menu, 0 < c.length
  shape : ∀ m < n, let i := m*V.length+l.length
                   Around M C i t (Shape M C (i+flen t+2) t)

theorem enter_length (p q x y : α) (t : Tree α) :
    (Views.enter p q x y t).length = flen t + 2 := by
  simp [Views.enter, front, flen]; omega

theorem child_size (t : Tree α) : width t false = flen t+2+t.word.length+4 := by
  simp [width, flen, Tree.word]; omega

theorem Station.ground (s : Station F M C V n d t l r p q x y) :
    Ground F M C V n (d+1) t (l ++ Views.enter p q x y t) (Views.leave x y ++ r) := by
  refine ⟨?_,s.well,s.apart,s.cmd,?_⟩
  · rw [s.eq,Views.child_eq]
    simp only [append_assoc]
  intro m hm
  dsimp only
  rw [length_append,enter_length,← Nat.add_assoc,← Nat.add_assoc]
  rcases s.shape m hm with hb|hs
  · left
    exact Shut.sub hb (by omega) (by rw [child_size]; omega)
  · exact .inr hs.2.2.1

theorem child_length (p q xl yl xr yr : α) (u v : Tree α) :
    (Tree.node p q xl yl xr yr u v).word.length = 2 + width u false + width v false := by
  change ([p,q] ++ (u.child p q xl yl ++ v.child p q xr yr)).length = _
  rw [length_append,length_append,width_child,width_child,← Nat.add_assoc]
  rfl

theorem Ground.left (g : Ground F M C V n d (.node p q xl yl xr yr u v) l r) :
    Station F M C V n d u (l ++ [p,q]) (v.child p q xr yr ++ r) p q xl yl := by
  obtain ⟨hd,hx,_,hu,_⟩ := g.well
  obtain ⟨hf,_,ha,_⟩ := g.apart
  refine ⟨hd,hx,?_,hu,ha,hf,?_,?_⟩
  · rw [g.eq]
    change l ++ ([p,q] ++ (u.child p q xl yl ++ v.child p q xr yr)) ++ r = _
    simp only [append_assoc]
  · exact fun c hc => g.cmd c (by simp [Tree.menu,hc])
  intro m hm
  dsimp only
  rw [length_append,show [p,q].length = 2 from rfl,← Nat.add_assoc]
  rcases g.shape m hm with h|h
  · left; exact h.sub (by omega) (by rw [child_length]; omega)
  · exact h.2.1

theorem Ground.right (g : Ground F M C V n d (.node p q xl yl xr yr u v) l r) :
    Station F M C V n d v (l ++ [p,q] ++ u.child p q xl yl) r p q xr yr := by
  obtain ⟨hd,_,hx,_,hv⟩ := g.well
  obtain ⟨_,hf,_,ha⟩ := g.apart
  refine ⟨hd,hx,?_,hv,ha,hf,?_,?_⟩
  · rw [g.eq]
    change l ++ ([p,q] ++ (u.child p q xl yl ++ v.child p q xr yr)) ++ r = _
    simp only [append_assoc]
  · exact fun c hc => g.cmd c (by simp [Tree.menu,hc])
  intro m hm
  dsimp only
  rw [length_append,length_append,show [p,q].length = 2 from rfl,width_child,
      ← Nat.add_assoc,← Nat.add_assoc]
  rcases g.shape m hm with h|h
  · left; exact h.sub (by omega) (by rw [child_length]; omega)
  · exact h.2.2

def Occupied (F : Views α) (M C : ℕ → Prop) (V : List α) (n i k : ℕ) : Prop :=
  ∃ (t : Tree α) (l r : List α) (p q x y : α) (d : ℕ),
    Station F M C V n d t l r p q x y ∧ i = l.length ∧ k = width t false

theorem Station.occupied (s : Station F M C V n d t l r p q x y)
    (slot : Slot t false l.length j k) : Occupied F M C V n j k := by
  induction t generalizing j k d l r p q x y with
  | leaf cmd =>
    cases slot
    exact ⟨_,_,_,_,_,_,_,_,s,rfl,rfl⟩
  | node a b xl yl xr yr u v hu hv =>
    cases slot with
    | here => exact ⟨_,_,_,_,_,_,_,_,s,rfl,rfl⟩
    | left sub =>
      apply hu s.ground.left
      rw [length_append,length_append,enter_length]
      exact sub
    | right sub =>
      apply hv s.ground.right
      rw [length_append,length_append,length_append,enter_length,width_child]
      exact sub

theorem occupied_of_slot (h : F.Well 0 t [] []) (hp : Apart t [] [])
    (g : Layout M C t n) (cmd : ∀ w ∈ t.menu, 0 < w.length)
    (slot : Slot t true 0 j k) : Occupied F M C t.word n j k := by
  have root : Ground F M C t.word n 0 t [] [] :=
    ⟨by simp,h,hp,cmd,fun m hm => .inr (g m hm)⟩
  cases slot with
  | left sub => exact root.left.occupied sub
  | right sub =>
    apply root.right.occupied
    rw [length_append,width_child]
    exact sub

end SameGame.TreeCuts
