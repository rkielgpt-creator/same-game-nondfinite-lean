module

public import SameGame.Visibility

@[expose] public section

/-! Local choices of shields give one visibility function for the entire word.
A partial construction on a segment may be combined with any construction
on a disjoint segment, since safety is closed under intersection. -/
namespace SameGame.TreeCuts
open Selector List

namespace Mask

variable {α : Type} {F : Views α} {V : List α} {t : Selector.Tree α} {C : ℕ → Prop}
  {ps : List (List α)} {a b c j k m n J : ℕ} {P Q : (ℕ → Prop) → Prop}

def Build (F : Views α) (a : ℕ) (ps : List (List α)) (J b k : ℕ)
    (P : (ℕ → Prop) → Prop) : Prop :=
  ∃ M, Safe F M a ps J ∧ (∀ i, i < b ∨ b+k ≤ i → M i) ∧
    ∀ N, (∀ i, b ≤ i → i < b+k → (M i ↔ N i)) → P N

theorem Build.map {l : ℕ} (h : Build F a ps J b k P) (eq : k = l)
    (f : ∀ M, P M → Q M) : Build F a ps J b l Q := by
  subst l
  obtain ⟨M,s,off,keep⟩ := h
  exact ⟨M,s,off,fun N hN => f _ (keep N hN)⟩

theorem Build.join (h : Build F a ps J b j P) (g : Build F a ps J (b+j) k Q) :
    Build F a ps J b (j+k) (fun M => P M ∧ Q M) := by
  obtain ⟨M,s,off,keep⟩ := h
  obtain ⟨N,t,out,held⟩ := g
  refine ⟨fun i => M i ∧ N i, ?_, fun i h => ⟨off i (by omega),out i (by omega)⟩, ?_⟩
  · intro xs z ys eq len i j e bad good
    by_cases hM : M (a+xs.flatten.length+i)
    · exact t xs z ys eq len i j e (fun hn => bad ⟨hM, hn⟩) good.2
    · exact s xs z ys eq len i j e hM good.1
  · intro R hR
    exact ⟨keep R (fun i lo hi => (and_iff_left (out i (.inl hi))).symm.trans
        (hR i lo (by omega))),
      held R (fun i lo hi => (and_iff_right (off i (.inr lo))).symm.trans
        (hR i (by omega) (by omega)))⟩

theorem shown (b k : ℕ) : Build F a ps J b k (fun M => Clear M b k) := by
  refine ⟨fun _ => True, ?_, fun _ _ => trivial, ?_⟩
  · intro xs z ys eq len i j e bad
    exact (bad trivial).elim
  · intro N h i l r
    exact (h i l r).mp trivial

theorem blank (s : Safe F (hidden b k) a ps J) :
    Build F a ps J b k (fun M => Blank M b k) := by
  refine ⟨hidden b k, s, fun _ h => h, ?_⟩
  intro N h i l r hi
  rcases (h i l r).mpr hi with hl|hr <;> omega

theorem dim (t : Selector.Tree α) :
    flen t + 2 + t.word.length + 4 = width t false := by
  simp only [width,flen,Selector.Tree.word,length_append,Bool.false_eq_true,↓reduceIte]
  omega

theorem wrap
    (sh : Safe F (hidden b (flen t)) a ps J ∨
      (Safe F (hidden b (width t false)) a ps J ∧ NoCut C b (width t false)))
    (inner : Build F a ps J (b+flen t+2) t.word.length
      (fun M => Shape M C (b+flen t+2) t)) :
    Build F a ps J b (width t false)
      (fun M => Around M C b t (Shape M C (b+flen t+2) t)) := by
  rcases sh with small | ⟨big, cut⟩
  · have whole := (blank small).join ((shown _ 2).join (inner.join (shown _ 4)))
    exact whole.map (by have := dim t; omega) (fun _ h => .inr h)
  · exact (blank big).map rfl (fun _ h => .inl ⟨h,cut⟩)

private theorem enter_len (p q x y : α) (t : Selector.Tree α) :
    (Views.enter p q x y t).length = flen t + 2 := by
  simp only [Views.enter,front,length_append,length_cons,length_nil,
    length_dup,length_reverse,flen]
  omega

private theorem tree {l r : List α}
    (hide : Hide F V C a ps n J) (hm : m < n)
    (hcmd : ∀ w ∈ t.menu, w.length ≤ J)
    (w : F.Well j t l r) (h : V = l ++ t.word ++ r) :
    Build F a ps J (m*V.length+l.length) t.word.length
      (fun M => Shape M C (m*V.length+l.length) t) := by
  induction t generalizing j l r with
  | leaf c =>
    simp only [Selector.Tree.word,Selector.Tree.head,Selector.Tree.kids,
      append_nil, Shape]
    exact shown _ _
  | node p q xl yl xr yr u v hu hv =>
    obtain ⟨_,pl,pr,wu,wv⟩ := w
    let D := [p,q]
    let A := u.child p q xl yl
    let B := v.child p q xr yr
    let s := m*V.length + l.length
    change V = l ++ (D ++ (A ++ B)) ++ r at h
    have el : V = (l ++ D) ++ A ++ (B ++ r) := by simpa only [append_assoc] using h
    have er : V = ((l ++ D) ++ A) ++ B ++ r := by simpa only [append_assoc] using h
    have bu : ∀ w ∈ u.menu, w.length ≤ J :=
      fun z hz => hcmd _ (mem_append.mpr (.inl hz))
    have bv : ∀ w ∈ v.menu, w.length ≤ J :=
      fun z hz => hcmd _ (mem_append.mpr (.inr hz))
    have u1 := hu bu wu (by
      unfold A at el
      rw [Views.child_eq] at el
      simpa only [D, B, append_assoc] using el)
    have v1 := hv bv wv (by
      unfold B at er
      rw [Views.child_eq] at er
      simpa only [D, A, append_assoc] using er)
    have u2 := hide _ _ _ _ _ _ _ pl el bu m hm
    have v2 := hide _ _ _ _ _ _ _ pr er bv m hm
    simp only [length_append,length_cons,length_nil,enter_len,← Nat.add_assoc,
      width_child] at u1 v1 u2 v2
    have left := wrap u2 u1
    have right := wrap v2 v1
    have outer := (shown s 2).join (left.join right)
    exact outer.map (by
      change 2 + (_ + _) = (D ++ (A ++ B)).length
      simp [D,A,B,width_child]; omega) (fun _ eq => eq)

end Mask

open Mask in
theorem make_layout {α : Type} {F : Views α} {t : Selector.Tree α}
    {C : ℕ → Prop} {a n J : ℕ} {ps : List (List α)}
    (w : F.Well 0 t [] []) (hcmd : ∀ z ∈ t.menu, z.length ≤ J)
    (hide : Hide F t.word C a ps n J) :
    ∃ M, Safe F M a ps J ∧ Layout M C t n := by
  have build (i : ℕ) (hi : i ≤ n) :
      Build F a ps J 0 (i*t.word.length) (fun M => Layout M C t i) := by
    induction i with
    | zero =>
      exact (shown _ _).map rfl (fun _ _ m hm => by omega)
    | succ i ih =>
      have p := ih (by omega)
      have q := tree hide (m := i) (by omega) hcmd w (by simp)
      simp only [length_nil,Nat.add_zero] at q
      rw [← Nat.zero_add (i*t.word.length)] at q
      apply (p.join q).map (Nat.succ_mul _ _).symm
      rintro M ⟨h1,h2⟩ m hm
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl|lt
      · simpa using h2
      exact h1 _ lt
  obtain ⟨M,s,_,h⟩ := build n le_rfl
  exact ⟨M,s,h M (fun _ _ _ => Iff.rfl)⟩

end SameGame.TreeCuts
