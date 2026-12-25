module

public import SameGame.TreeCuts
public import SameGame.SelectorLower
public import SameGame.Slices

@[expose] public section

/-!
# Masking a chain of winning pieces

Fix one certificate for each winning word before choosing a projection.
A mask keeps positions where its predicate holds. One mask works
simultaneously for the command projection and all private delimiter
projections. The key condition is that an edge across the mask can
only be labelled by a letter ignored by all these projections.
-/

namespace SameGame.TreeCuts
open Selector List Fan
variable {α β : Type} {F : Views α} {w z : List α} {M N : ℕ → Prop} {a b i k : ℕ}

open scoped Classical in
noncomputable def read (M : ℕ → Prop) : ℕ → List α → List α
  | _, [] => []
  | a, x :: xs => (if M a then [x] else []) ++ read M (a+1) xs

def Admissible (F : Views α) (f : α → List β) : Prop :=
  (∀ x, (f x).length ≤ 1) ∧ ∀ x, F.Low 0 [x] → f x = []

theorem command_admissible (F : Views α) : Admissible F F.command :=
  ⟨F.command_size, fun _ h => by simpa using h.1⟩

noncomputable def rel (z : List α) : Edges := by
  classical
  exact if h : Win z then h.cover.choose else fun _ _ => False

theorem rel_cover (hw : Win w) : Cover w (rel w) := by
  classical
  unfold rel
  rw [dif_pos hw]
  exact hw.cover.choose_spec

/-- Edges of a given piece crossing the mask have ignored labels. -/
def Protected (F : Views α) (M : ℕ → Prop) (a : ℕ) (z : List α) : Prop :=
  ∀ i j, rel z i j → ¬ M (a+i) → M (a+j) → ∀ x, z[i]? = some x → F.Low 0 [x]

/-- The first few pieces can touch a marker front whose opening
precedes the chain. The cutoff bounds the length of any such front. -/
def Safe (F : Views α) (M : ℕ → Prop) (a : ℕ) (ps : List (List α)) (J : ℕ) : Prop :=
  ∀ xs z ys, ps = xs ++ z::ys → 2*J+16 ≤ xs.flatten.length →
    Protected F M (a + xs.flatten.length) z

def Clear (M : ℕ → Prop) (a k : ℕ) : Prop := ∀ i, a ≤ i → i < a+k → M i
def Blank (M : ℕ → Prop) (a k : ℕ) : Prop := ∀ i, a ≤ i → i < a+k → ¬M i
def NoCut (C : ℕ → Prop) (a k : ℕ) : Prop := ∀ i, C i → a < i → i+1 < a+k → False
def flen (t : Tree α) := 10 + 2*t.head.length

/-- Skip the entire marker or retain the body. At the end of a skip
a cut between the two copies of the final letter is permitted. -/
def Around (M C : ℕ → Prop) (a : ℕ) (t : Tree α) (inside : Prop) : Prop :=
  (Blank M a (width t false) ∧ NoCut C a (width t false)) ∨
  (Blank M a (flen t) ∧ Clear M (a+flen t) 2 ∧ inside ∧
    Clear M (a+flen t+2+t.word.length) 4)

def Shape (M C : ℕ → Prop) (a : ℕ) : Tree α → Prop
  | .leaf c => Clear M a c.length
  | .node _ _ _ _ _ _ u v =>
    let l := a + 2
    let r := l + width u false
    Clear M a 2 ∧
    Around M C l u (Shape M C (l+flen u+2) u) ∧
    Around M C r v (Shape M C (r+flen v+2) v)

def Layout (M C : ℕ → Prop) (t : Tree α) (n : ℕ) :=
  ∀ m < n, Shape M C (m*t.word.length) t

def hidden (b k i : ℕ) : Prop := i < b ∨ b+k ≤ i

/-- The two permitted choices at each marker, before the choices
have been combined into a single mask for the repeated word. -/
def Hide (F : Views α) (V : List α) (C : ℕ→Prop) (a : ℕ) (ps : List (List α)) (n J : ℕ) : Prop :=
  ∀ (p q x y:α) (u:Tree α) (l r:List α), F.Private p q x y u l r →
    V = l ++ u.child p q x y ++ r → (∀w ∈ u.menu,w.length ≤ J) → ∀ m < n,
      let i := m*V.length+l.length
      Safe F (hidden i (flen u)) a ps J ∨
      (Safe F (hidden i (width u false)) a ps J ∧ NoCut C i (width u false))

theorem read_append (M : ℕ → Prop) (a : ℕ) (w z : List α) :
    read M a (w ++ z) = read M a w ++ read M (a+w.length) z := by
  induction w generalizing a with
  | nil => simp [read]
  | cons x xs ih =>
    rw [cons_append, read, ih, read, append_assoc]
    rw [length_cons, show a+1+xs.length = a+(xs.length+1) by omega]

theorem read_sub (M : ℕ → Prop) (a : ℕ) (w : List α) :
    ∀ x ∈ read M a w, x ∈ w := by
  induction w generalizing a with
  | nil => simp [read]
  | cons x xs ih =>
    intro y hy
    rw [read] at hy
    rcases mem_append.mp hy with h|h
    · split at h <;> simp_all
    · exact mem_cons_of_mem _ (ih _ _ h)

theorem read_eq_self (hm : ∀ i, a ≤ i → i < a+w.length → M i) : read M a w = w := by
  induction w generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [length_cons] at hm
    rw [read,if_pos (hm _ le_rfl (by omega)),ih (fun i hi hi' => hm i (by omega) (by omega))]
    rfl

theorem read_nil (hm : ∀ i, a ≤ i → i < a+w.length → ¬M i) : read M a w = [] := by
  induction w generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [length_cons] at hm
    rw [read,if_neg (hm _ le_rfl (by omega)),ih (fun i hi hi' => hm i (by omega) (by omega))]
    rfl

open scoped Classical in
private theorem read_range (M : ℕ → Prop) (a s n : ℕ) (c : ℕ → α) (f : α → List β) :
    (read M (a+s) ((List.range' s n).map c)).flatMap f =
      (((List.range' s n).filter (fun i => decide (M (a+i) ∧ f (c i) ≠ []))).map c).flatMap f := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [range'_succ,map_cons,read, Nat.add_assoc,flatMap_append,ih]
    by_cases h : M (a+s)
    · by_cases hc : f (c s) = []
      · simp [h,hc]
      · simp [h,hc]
    · simp [h]

/-- After restricting to the desired projection, each surviving
position still has a surviving partner in the same piece. -/
theorem Protected.win {f : α → List β}
    (h : Protected F M a w) (hw : Win w) (hf : Admissible F f) :
    Win ((read M a w).flatMap f) := by
  classical
  by_cases hem : w = []
  · subst w; exact Win.nil
  let c : ℕ → α := fun i => (w[i]?).getD (w[0]'(List.length_pos_iff.mpr hem))
  have val : ∀ i, i < w.length → w[i]? = some (c i) := by
    intro i hi
    simp [c,getElem?_eq_getElem hi]
  have eq : w = (List.range' 0 w.length).map c := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [getElem_map,getElem_range',one_mul,zero_add]
      exact Option.some.inj ((getElem?_eq_getElem hi).symm.trans (val i hi))
  rw [eq,← Nat.add_zero a,read_range]
  apply singleton_substitution f hf.1
  have g := rel_cover hw
  obtain ⟨S,gs,st,sub,full⟩ := star_cover g.plane
  have cm : ∀ i j, S i j → c i = c j := by
    intro i j e
    unfold c
    rw [g.mono (sub _ _ e)]
  apply win_sorted gs st cm
  · exact (List.pairwise_lt_range' _).filter _
  intro i hi
  rw [mem_filter,mem_range'_1,decide_eq_true_eq] at hi
  obtain ⟨j,e⟩ := g.total i (by omega)
  obtain ⟨j',e'⟩ := full i j e
  have hj := (gs.bounds e').2.1
  refine ⟨j',?_,e'⟩
  rw [mem_filter,mem_range'_1,decide_eq_true_eq,← cm _ _ e']
  refine ⟨⟨by omega, by omega⟩,?_,hi.2.2⟩
  apply Classical.byContradiction; intro hne
  have hz := hf.2 _ (h _ _ (g.symm (sub _ _ e')) hne hi.2.1 _ (val _ hj))
  rw [← cm _ _ e'] at hz
  exact hi.2.2 hz

end SameGame.TreeCuts
