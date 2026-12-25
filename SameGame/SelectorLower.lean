module

public import SameGame.Gaps
public import SameGame.Substitution

@[expose] public section

/-!
# The lower bound in Lemma 9

Process the word from left to right. Remove a local winning shield at
each encountered opening and keep the shortened word winning. The suffix
invariant in Thin lets the next marker appeal to the forbidden gaps of
the original period.

Only one projection per depth is needed. Send every delimiter at the
specified depth to the same two distinct letters. If no leaf remains,
the deepest visible level projects to a positive power of an alternating
pair. This argument does not use the interval bound of Proposition 10.
-/

namespace SameGame.Selector

open List
variable {α β : Type}

theorem singleton_substitution (f : α → List β) (hf : ∀ x, (f x).length ≤ 1)
    {w : List α} (hw : Win w) : Win (w.flatMap f) := by
  apply Win.substitution f _ hw
  intro a k
  have hs := hf a
  cases e : f a with
  | nil =>
    have hp (i : Nat) : power ([] : List β) i = [] := by
      induction i with
      | zero => rfl
      | succ i ih => simp [power, ih]
    rw [hp]
    exact .nil
  | cons b v =>
    rw [e, length_cons] at hs
    have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst v
    exact Win.codeword_power [] b k

private inductive Alt : Bool → List Bool → Prop where
  | nil (a) : Alt a []
  | cons {a l} : Alt (!a) l → Alt a (a :: l)

private theorem alt_no_pair (a x : Bool) (l r : List Bool)
    (h : Alt a (l ++ x :: x :: r)) : False := by
  induction l generalizing a with
  | nil =>
    simp only [nil_append] at h
    cases h with
    | cons h => cases x <;> cases h
  | cons b l ih =>
    rw [cons_append] at h
    cases h with
    | cons h => exact ih _ h

private theorem alt_power (n : Nat) : Alt false (power [false,true] n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .cons (.cons ih)

theorem alt_loses {n : Nat} (hn : 0 < n) : ¬Win (power [false,true] n) := by
  intro h
  have ha := alt_power n
  have hl : 0 < (power [false,true] n).length := by
    rw [length_power]
    exact Nat.mul_pos hn (by decide)
  generalize he : power [false,true] n = w at h ha hl
  cases h with
  | nil => contradiction
  | step l r a k _ _ _ =>
    exact alt_no_pair false a l (replicate k a ++ r) (by simpa [replicate_succ] using ha)

/-- The projections to command letters and to the delimiter letters
at a fixed depth. Each letter is either erased or sent to one letter. -/
structure Views (α : Type) where
  command : α → List α
  level : Nat → α → List Bool
  command_size : ∀ x, (command x).length ≤ 1
  level_size : ∀ j x, (level j x).length ≤ 1

namespace Views

variable {F : Views α} {u v w : List α} {j k d : Nat}
variable {a b : List (List α)}

def Low (F : Views α) (j : Nat) (w : List α) : Prop :=
  w.flatMap F.command = [] ∧ ∀ i ≥ j, w.flatMap (F.level i) = []

/-- There is a highest visible level, projecting to a positive power
of [false,true]. -/
def High (F : Views α) (j : Nat) (w : List α) : Prop :=
  ∃ i ≥ j, ∃ n > 0, w.flatMap (F.level i) = power [false,true] n ∧
    ∀ k > i, w.flatMap (F.level k) = []

/-- Visible command trace or a highest visible level if there are no
commands. The length bound b counts leaf slots. -/
def Trace (F : Views α) (j : Nat) (a : List (List α)) (b : Nat) (w : List α) : Prop :=
  ∃ steps : List (List α), steps.length ≤ b ∧ (∀ cmd ∈ steps, cmd ∈ a) ∧
    w.flatMap F.command = steps.flatten ∧ (steps = [] → F.High j w)

private theorem Low.nil (F : Views α) (j : Nat) : F.Low j [] := by
  simp [Low]

private theorem Low.weaken (h : F.Low j u) (hj : j ≤ d) : F.Low d u :=
  ⟨h.1, fun i hi => h.2 i (Nat.le_trans hj hi)⟩

private theorem Low.append (hu : F.Low j u) (hv : F.Low j v) :
    F.Low j (u ++ v) :=
  ⟨by simp [hu.1,hv.1], fun i hi => by simp [hu.2 i hi,hv.2 i hi]⟩

theorem power_add (x : List α) (m n : Nat) :
    power x (m+n) = power x m ++ power x n := by
  induction m with
  | zero => simp [power]
  | succ m ih =>
    rw [Nat.succ_add, power, power, ih, append_assoc]

private theorem High.append (hu : F.High j u) (hv : F.High j v) :
    F.High j (u ++ v) := by
  obtain ⟨s,hs,m,hm,hu,hu'⟩ := hu
  obtain ⟨t,ht,n,hn,hv,hv'⟩ := hv
  by_cases h : s < t
  · exact ⟨t,ht,n,hn,by simp [hv,hu' t h],
      fun i hi => by simp [hu' i (by omega),hv' i hi]⟩
  by_cases h' : t < s
  · exact ⟨s,hs,m,hm,by simp [hu,hv' s h'],
      fun i hi => by simp [hu' i hi,hv' i (by omega)]⟩
  have he : s = t := by omega
  subst t
  exact ⟨s,hs,m+n,by omega, by simp [hu,hv,power_add],
    fun i hi => by simp [hu' i hi,hv' i hi]⟩

private theorem High.decorate (h : F.High j w) (hu : F.Low j u) (hv : F.Low j v) :
    F.High j (u ++ w ++ v) := by
  obtain ⟨s,hs,m,hm,h,h'⟩ := h
  exact ⟨s,hs,m,hm,by simp [h,hu.2 s hs,hv.2 s hs],
    fun i hi => by simp [hu.2 i (by omega),h' i hi,hv.2 i (by omega)]⟩

private theorem Trace.weaken {n : Nat} (h : F.Trace j a n w) (hj : d ≤ j)
    (ha : ∀ c ∈ a, c ∈ b) (hk : n ≤ k) : F.Trace d b k w := by
  obtain ⟨s,hs,hm,hf,hh⟩ := h
  refine ⟨s,Nat.le_trans hs hk, fun c hc => ha c (hm c hc),hf,?_⟩
  intro he
  obtain ⟨i,hi,h⟩ := hh he
  exact ⟨i,Nat.le_trans hj hi,h⟩

private theorem Trace.decorate (h : F.Trace j a k w) (hu : F.Low j u) (hv : F.Low j v) :
    F.Trace j a k (u ++ w ++ v) := by
  obtain ⟨s,hs,hm,hf,hh⟩ := h
  exact ⟨s,hs,hm,by simp [hu.1,hf,hv.1],fun he => (hh he).decorate hu hv⟩

private theorem Trace.append {n : Nat} (hu : F.Trace j a k u) (hv : F.Trace j a n v) :
    F.Trace j a (k+n) (u ++ v) := by
  obtain ⟨s,hs,hms,hfs,hhs⟩ := hu
  obtain ⟨t,ht,hmt,hft,hht⟩ := hv
  refine ⟨s ++ t, by simp only [length_append]; omega, ?_, by simp [hfs,hft], ?_⟩
  · intro c hc
    exact (mem_append.mp hc).elim (hms c) (hmt c)
  · intro he
    obtain ⟨hs',ht'⟩ := append_eq_nil_iff.mp he
    exact (hhs hs').append (hht ht')

theorem Trace.winning (h : F.Trace j a k w) (hw : Win w) :
    ∃ steps : List (List α), 0 < steps.length ∧ steps.length ≤ k ∧
      (∀ cmd ∈ steps, cmd ∈ a) ∧ Win steps.flatten := by
  obtain ⟨s,hs,hm,hf,hh⟩ := h
  refine ⟨s,?_,hs,hm,by rw [← hf]; exact singleton_substitution _ F.command_size hw⟩
  cases s with
  | nil =>
    obtain ⟨i,_,n,hn,he,_⟩ := hh rfl
    exact False.elim (alt_loses hn (he ▸ singleton_substitution _ (F.level_size i) hw))
  | cons c s => exact Nat.succ_pos _

/-- A delimiter occurs on its own level, is absent above that level,
and contributes nothing to the projection onto command letters. -/
structure Delim (F : Views α) (j : Nat) (p q : α) : Prop where
  deep : F.Low (j+1) [p,q]
  reverseDeep : F.Low (j+1) [q,p]
  level : [p,q].flatMap (F.level j) = [false,true]

/-- A processed child is either skipped or contributes a visible subtree. -/
def Partial (F : Views α) (j : Nat) (a : List (List α)) (u : List α) : Prop :=
  F.Low 0 u ∨ F.Trace (j+1) a a.length u

private theorem partial_pair (hu : F.Partial j a u) (hv : F.Partial j b v) :
    F.Partial j (a ++ b) (u ++ v) := by
  have lhs : ∀ c ∈ a, c ∈ a ++ b := fun _ h => mem_append.mpr (.inl h)
  have rhs : ∀ c ∈ b, c ∈ a ++ b := fun _ h => mem_append.mpr (.inr h)
  rcases hu with hl | hl <;> rcases hv with hr | hr
  · exact .inl (hl.append hr)
  · have hh := hr.decorate (hl.weaken (Nat.zero_le _)) (Low.nil F _)
    rw [append_nil] at hh
    exact .inr (hh.weaken (Nat.le_refl _) rhs (by rw [length_append]; omega))
  · have hh := hl.decorate (Low.nil F _) (hr.weaken (Nat.zero_le _))
    rw [nil_append] at hh
    exact .inr (hh.weaken (Nat.le_refl _) lhs (by rw [length_append]; omega))
  · right
    rw [length_append]
    exact (hl.weaken (Nat.le_refl _) lhs (Nat.le_refl _)).append
      (hr.weaken (Nat.le_refl _) rhs (Nat.le_refl _))

private theorem at_node {p q : α} (hd : F.Delim j p q)
    (hs : F.Partial j a u) : F.Trace j a a.length ([p,q] ++ u) := by
  rcases hs with hu | hu
  · refine ⟨[], Nat.zero_le _, by simp, by rw [flatMap_append,hd.deep.1,hu.1]; rfl, ?_⟩
    intro _
    refine ⟨j,Nat.le_refl _,1,by decide,?_,?_⟩
    · rw [flatMap_append,hd.level,hu.2 _ (Nat.zero_le _)]
      rfl
    · intro i hi
      rw [flatMap_append,hd.deep.2 _ hi,hu.2 _ (Nat.zero_le _)]
      rfl
  · have hh := hu.decorate hd.deep (Low.nil F _)
    rw [append_nil] at hh
    exact hh.weaken (Nat.le_succ _) (fun _ hc => hc) (Nat.le_refl _)

/-- The prefix before the child's own word. -/
def enter (p q x y : α) (t : Tree α) :=
  front x y ([q,p] ++ t.head) ++ [q,p]

def leave (x y : α) := [y,y,x,x]

/-- Freshness within the parent period l ++ child ++ r. -/
structure Private (F : Views α) (p q x y : α) (t : Tree α) (l r : List α) : Prop where
  distinct : x ≠ y
  freshX : x ∉ ([q,p] ++ t.head) ++ t.kids ++ (r ++ l)
  freshY : y ∉ ([q,p] ++ t.head) ++ t.kids ++ (r ++ l)
  ignored : F.Low 0 [x]
  ending : F.Low 0 (leave x y)

/-- The conditions on letters required by this proof. The occurrence of
the current subtree word has prefix l and suffix r in the period. -/
def Well (F : Views α) : Nat → Tree α → List α → List α → Prop
  | _, .leaf c, _, _ => c.flatMap F.command = c
  | j, .node p q xl yl xr yr a b, l, r =>
    let left := l ++ [p,q]
    let mid := left ++ a.child p q xl yl
    let after := b.child p q xr yr ++ r
    F.Delim j p q ∧
    F.Private p q xl yl a left after ∧
    F.Private p q xr yr b mid r ∧
    F.Well (j+1) a (left ++ enter p q xl yl a) (leave xl yl ++ after) ∧
    F.Well (j+1) b (mid ++ enter p q xr yr b) (leave xr yr ++ r)

/-- Replace a designated factor in the current period. The preceding
periods and its local prefix l may already have been shortened.
The following suffix r and the later periods are untouched. -/
private def Process (V : List α) (i j : Nat) (l w r : List α)
    (accept : List α → Prop) : Prop :=
  ∀ pre : List α, Thin (power V i ++ l) pre →
    Win (pre ++ w ++ (r ++ power V j)) →
    ∃ z, Thin w z ∧ Win (pre ++ z ++ (r ++ power V j)) ∧ accept z

theorem shift (l r : List α) (n : Nat) :
    power (l ++ r) n ++ l = l ++ power (r ++ l) n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power, power, append_assoc, ih]
    simp [append_assoc]

variable {p q x y : α} {l r V : List α} {i : Nat} {t : Tree α}

def Private.site (h : F.Private p q x y t l r) : Site α where
  x := x
  y := y
  data := [q,p] ++ t.head
  kids := t.kids
  other := r ++ l
  hxy := h.distinct
  freshX := h.freshX
  freshY := h.freshY
  eraseKids := Covers.accept (Tree.erase_kids canPairWin (win_laws α) t) Win.nil

theorem Private.site_eq (h : F.Private p q x y t l r) :
    h.site.period = (t.child p q x y ++ r) ++ l := by
  rw [Site.period_eq, append_assoc]
  rfl

private theorem Private.shield (h : F.Private p q x y t l r)
    (he : V = l ++ t.child p q x y ++ r) (hn : ∀ n < i+j, ¬Win (power V (n+1)))
    {pre : List α} (ht : Thin (power V i ++ l) pre)
    (hw : Win (pre ++ t.child p q x y ++ (r ++ power V j))) :
    ∃ z, h.site.Residue z ∧ Thin (t.child p q x y) z ∧
      Win (pre ++ z ++ (r ++ power V j)) := by
  have ht' : ∀ n < i+j, ¬Win (power h.site.period (n+1)) := by
    intro n hlt hwin
    rw [h.site_eq] at hwin
    apply hn n hlt
    rw [he, append_assoc]
    exact (win_laws α).rot_power _ _ _ hwin
  apply Site.localize h.site ht' _ ht hw
  rw [h.site_eq]
  change r ++ power V j ++ (power V i ++ l) =
    (r ++ l) ++ power ((t.child p q x y ++ r) ++ l) (i+j)
  rw [append_assoc r (power V j), ← append_assoc (power V j), ← power_add,
      Nat.add_comm j i, he, append_assoc l, shift]
  simp [append_assoc]

theorem child_eq (p q x y : α) (t : Tree α) :
    t.child p q x y = enter p q x y t ++ t.word ++ leave x y := by
  simp [Tree.child,Tree.word,marker,enter,leave]

private theorem enter_thin {f : List α} (hf : f = [x] ∨ f = []) :
    Thin (enter p q x y t) (f ++ [q,p]) := by
  apply Thin.append _ (Thin.refl [q,p])
  rcases hf with rfl | rfl
  · have hs := Covers.accept
      (erase_front_short canPairWin (win_laws α) x y ([q,p] ++ t.head)) Win.nil
    simpa [front] using (Thin.erase hs).append (Thin.refl [x])
  · exact Thin.erase (Covers.accept
      (erase_front canPairWin (win_laws α) x y ([q,p] ++ t.head)) Win.nil)

private theorem process_child (hd : F.Delim d p q) (h : F.Private p q x y t l r)
    (he : V = l ++ t.child p q x y ++ r) (hn : ∀ n < i+j, ¬Win (power V (n+1)))
    (ih : Process V i j (l ++ enter p q x y t) t.word (leave x y ++ r)
      (F.Trace (d+1) t.menu t.menu.length)) :
    Process V i j l (t.child p q x y) r (F.Partial d t.menu) := by
  intro pre ht hw
  obtain ⟨z,hz,hthin,hwin⟩ := h.shield he hn ht hw
  have ways : F.Low 0 z ∨ ∃ f, (f = [x] ∨ f = []) ∧
      z = f ++ [q,p] ++ t.word ++ leave x y := by
    rcases hz with rfl | rfl | rfl | rfl
    · exact .inr ⟨[x],.inl rfl,by simp [Site.selectTail, Site.body, Private.site,
        Tree.word, leave]⟩
    · exact .inr ⟨[],.inr rfl,by simp [Site.selectTail, Site.body, Private.site,
        Tree.word, leave]⟩
    · exact .inl h.ignored
    · exact .inl (Low.nil _ _)
  rcases ways with hz' | ⟨f,hf,rfl⟩
  · exact ⟨z,hthin,hwin,.inl hz'⟩
  have hf' : F.Low 0 f := hf.elim (fun e => e.symm ▸ h.ignored) (fun e => e.symm ▸ Low.nil _ _)
  have he' := enter_thin (p := p) (q := q) (y := y) (t := t) hf
  obtain ⟨c,hc,hc',tr⟩ := ih (pre ++ (f ++ [q,p]))
    (by simpa only [append_assoc] using ht.append he')
    (by simpa only [append_assoc] using hwin)
  refine ⟨f ++ [q,p] ++ c ++ leave x y,?_,?_,.inr ?_⟩
  · rw [child_eq]
    exact (he'.append hc).append (Thin.refl _)
  · simpa only [append_assoc] using hc'
  · exact tr.decorate ((hf'.weaken (Nat.zero_le _)).append hd.reverseDeep)
      (h.ending.weaken (Nat.zero_le _))

private theorem process_tree (ht : F.Well d t l r)
    (he : V = l ++ t.word ++ r) (hn : ∀ n < i+j, ¬Win (power V (n+1))) :
    Process V i j l t.word r (F.Trace d t.menu t.menu.length) := by
  induction t generalizing d l r with
  | leaf c =>
    intro pre _ h
    refine ⟨_,Thin.refl _,h,[c],Nat.le_refl _, (fun a ha => ha),?_, by simp⟩
    simp only [Tree.word, Tree.head, Tree.kids, append_nil, flatten_cons, flatten_nil]
    exact ht
  | node p q xl yl xr yr a b ha hb =>
    obtain ⟨hd,hl,hr,hwa,hwb⟩ := ht
    let D := [p,q]
    let A := a.child p q xl yl
    let B := b.child p q xr yr
    change V = l ++ (D ++ (A ++ B)) ++ r at he
    have el : V = (l ++ D) ++ A ++ (B ++ r) := by simpa only [append_assoc] using he
    have er : V = ((l ++ D) ++ A) ++ B ++ r := by simpa only [append_assoc] using he
    have ihl := process_child hd hl el hn (ha hwa (by
      unfold A at el
      rw [child_eq] at el
      simpa only [D, B, append_assoc] using el))
    have ihr := process_child hd hr er hn (hb hwb (by
      unfold B at er
      rw [child_eq] at er
      simpa only [D, A, append_assoc] using er))
    intro pre hthin hwin
    change Win (pre ++ (D ++ (A ++ B)) ++ (r ++ power V j)) at hwin
    obtain ⟨u,hu,hu',htr⟩ := ihl (pre ++ D)
      (by simpa only [D,append_assoc] using hthin.append (Thin.refl D))
      (by simpa only [D,A,B,append_assoc] using hwin)
    obtain ⟨v,hv,hv',htr'⟩ := ihr (pre ++ D ++ u)
      (by simpa only [D,append_assoc] using (hthin.append (Thin.refl D)).append hu)
      (by simpa only [D,B,append_assoc] using hu')
    refine ⟨D ++ (u ++ v), (Thin.refl D).append (hu.append hv), ?_, ?_⟩
    · simpa only [append_assoc] using hv'
    · exact at_node hd (partial_pair htr htr')

private theorem process_power (ht : F.Well 0 t [] [])
    (hn : ∀ n < i+d, ¬Win (power t.word (n+1)))
    {pre : List α} (hthin : Thin (power t.word i) pre)
    (hw : Win (pre ++ power t.word (d+1))) :
    ∃ z, Win (pre ++ z) ∧ F.Trace 0 t.menu ((d+1)*t.menu.length) z := by
  induction d generalizing i pre with
  | zero =>
    have hp := process_tree ht (show t.word = [] ++ t.word ++ [] by simp) hn
    obtain ⟨u,_,hu,ht'⟩ := hp pre (by simpa using hthin) (by simpa [power] using hw)
    exact ⟨u,by simpa [power] using hu, by simpa using ht'⟩
  | succ d ih =>
    have hp := process_tree ht (show t.word = [] ++ t.word ++ [] by simp) hn
    rw [power] at hw
    obtain ⟨u,hu,hu',htu⟩ := hp pre (by simpa using hthin) (by simpa using hw)
    have hnext : Thin (power t.word (i+1)) (pre ++ u) := by
      rw [power_add]
      simpa [power] using hthin.append hu
    obtain ⟨v,hv,htv⟩ := ih (i := i+1) (fun n h => hn n (by omega)) hnext (by simpa using hu')
    refine ⟨u ++ v, by simpa only [append_assoc] using hv, ?_⟩
    rw [Nat.succ_mul, Nat.add_comm]
    exact htu.append htv

/-- Lemma 9, cyclic assertion. Every least winning power yields a nonempty
winning concatenation of at most one command per leaf per period. -/
theorem commands_of_minimal (ht : F.Well 0 t [] [])
    (hn : ∀ n < d, ¬Win (power t.word (n+1))) (hw : Win (power t.word (d+1))) :
    ∃ steps : List (List α), 0 < steps.length ∧ steps.length ≤ (d+1)*t.menu.length ∧
      (∀ cmd ∈ steps, cmd ∈ t.menu) ∧ Win steps.flatten := by
  obtain ⟨z,hz,tr⟩ := process_power (i := 0) (d := d) ht (by simpa using hn)
    (Thin.refl []) hw
  exact tr.winning hz

/-- The lower bound also holds for any positive winning power.
The length parameter L need only be a lower bound on the shortest
nonempty winning concatenation of commands. -/
theorem selector_lower {L : Nat} (ht : F.Well 0 t [] [])
    (hl : ∀ steps : List (List α), 0 < steps.length →
      (∀ cmd ∈ steps, cmd ∈ t.menu) → Win steps.flatten → L ≤ steps.length)
    (hd : 0 < d) (hw : Win (power t.word d)) : L ≤ t.menu.length*d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => contradiction
    | succ n =>
      by_cases h : ∃ j < n, Win (power t.word (j+1))
      · obtain ⟨j,hj,hj'⟩ := h
        exact Nat.le_trans (ih (j+1) (by omega) (by omega) hj')
          (Nat.mul_le_mul_left _ (by omega))
      obtain ⟨cs,hpos,hsize,hmem,hacc⟩ := commands_of_minimal ht
        (fun j hj ha => h ⟨j,hj,ha⟩) hw
      rw [Nat.mul_comm]
      exact Nat.le_trans (hl cs hpos hmem hacc) hsize

end Views
end SameGame.Selector
