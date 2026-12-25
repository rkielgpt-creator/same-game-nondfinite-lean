module

public import SameGame.Positions
public import SameGame.Alternating

@[expose] public section

/-!
# Empty projections force markers off the two paths to be hidden

Work on a run of pieces whose projected command word is empty. All
projections onto a private pair of delimiters win by hypothesis. Apply
induction from the leaves, grouping all occurrences of the *same* marker
across periods, and projecting only to its own two delimiters.
-/

namespace SameGame.TreeCuts
open List Selector

variable {α β : Type} {F : Views α} {M C : ℕ → Prop}
  {pre post s V l r w u v : List α} {ps : List (List α)}
  {a b i j k n m d : ℕ} {t tl tr : Tree α} {p q x y xl yl xr yr : α}

private theorem split_prefix (he : l ++ r = u ++ v) (h : l.length ≤ u.length) :
    ∃ b, u = l ++ b ∧ r = b ++ v := by
  rcases append_eq_append_iff.mp he with h|⟨z,rfl,rfl⟩
  · exact h
  rw [length_append] at h
  have hz := length_eq_zero_iff.mp (show z.length = 0 by omega)
  subst z
  exact ⟨[],by simp⟩

private theorem read_subrange {f : α → List β}
    (he : pre ++ s ++ post = l ++ w ++ r) (ha : pre.length ≤ l.length)
    (hb : l.length+w.length ≤ pre.length+s.length)
    (hm : (read M pre.length s).flatMap f = []) :
    (read M l.length w).flatMap f = [] := by
  rw [append_assoc,append_assoc] at he
  obtain ⟨a,rfl,e⟩ := split_prefix he ha
  rw [length_append] at hb
  rw [← append_assoc] at e
  obtain ⟨b,rfl,_⟩ := split_prefix e.symm (by rw [length_append];omega)
  rw [read_append,read_append,flatMap_append,flatMap_append,
      append_eq_nil_iff,append_eq_nil_iff] at hm
  rw [length_append]
  exact hm.1.2

private theorem power_split (V : List α) (h : m < n) :
    power V n = power V m ++ V ++ power V (n-m-1) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [power]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [power,ih (by omega),power,Nat.succ_sub_succ_eq_sub]
      simp only [append_assoc]

private theorem subrange {f : α → List β}
    (he : power V n = pre ++ s ++ post) (hw : V = l ++ w ++ r)
    (hn : m < n) (ha : pre.length ≤ m*V.length+l.length)
    (hb : m*V.length+l.length+w.length ≤ pre.length+s.length)
    (hm : (read M pre.length s).flatMap f = []) :
    (read M (m*V.length+l.length) w).flatMap f = [] := by
  have hs : pre ++ s ++ post =
      power V m ++ l ++ w ++ (r ++ power V (n-m-1)) := by
    rw [← he, power_split V hn]
    simp only [hw,append_assoc]
  have h := read_subrange hs (by simpa only [length_append,length_power] using ha)
    (by simpa only [length_append,length_power] using hb) hm
  simpa only [length_append,length_power] using h

/-- Any occurrence meeting this run lies wholly within it. -/
def Avoid (N a b i k : ℕ) :=
  ∀ m : ℕ, a < m*N+i+k → m*N+i < b → a ≤ m*N+i ∧ m*N+i+k ≤ b

theorem Avoid.sub {N i' k' : ℕ} (h : Avoid N a b i k)
    (lo : i ≤ i') (hi : i'+k' ≤ i+k) : Avoid N a b i' k' := by
  intro m hm hm'
  obtain ⟨l,r⟩ := h m (by omega) (by omega)
  omega

def Dimmed (M C : ℕ → Prop) (n N a b i k : ℕ) :=
  ∀ m < n, a ≤ m*N+i → m*N+i+k ≤ b → Shut M C (m*N+i) k

structure ZeroRun (F : Views α) (M : ℕ → Prop) (V : List α) (n : ℕ)
    (pre s post : List α) : Prop where
  eq : power V n = pre ++ s ++ post
  empty : (read M pre.length s).flatMap F.command = []
  win : ∀ f : α → List Bool, Admissible F f → Win ((read M pre.length s).flatMap f)

private theorem zero_leaf {cmd : List α} (g : ZeroRun F M V n pre s post)
    (st : Station F M C V n d (.leaf cmd) l r p q x y) :
    Dimmed M C n V.length pre.length (pre.length+s.length) l.length
      (width (Tree.leaf cmd) false) := by
  intro m hm lo hi
  rcases st.shape m hm with hs|hs
  · exact hs
  have h := subrange g.eq st.eq hm lo (by rw [width_child]; exact hi) g.empty
  have hc : read M (m * V.length + l.length + flen (Tree.leaf cmd) + 2) cmd = cmd :=
    read_eq_self hs.2.2.1
  have he : cmd.flatMap F.command = cmd := st.well
  rw [read_around hs] at h
  simp only [Tree.word,Tree.head,Tree.kids,append_nil,hc,flatMap_append,
      st.delim.reverseDeep.1,st.priv.ending.1,he,nil_append] at h
  exact False.elim ((List.ne_nil_of_length_pos (st.cmd cmd (by simp [Tree.menu]))) h)

open scoped Classical in
private noncomputable def own (F : Views α) (d : ℕ) (p q z : α) :=
  if z ∈ [p,q] then F.level d z else []

private theorem own_admissible (F : Views α) (d : ℕ) (p q : α) :
    Admissible F (own F d p q) := by
  classical
  constructor
  · intro z
    unfold own
    split
    · exact F.level_size _ _
    · exact Nat.zero_le _
  · intro z hz
    have he : F.level d z = [] := by simpa using hz.2 d (Nat.zero_le _)
    simp [own,he]

private theorem own_nil (p q : α) (h : l.flatMap (F.level d) = []) :
    l.flatMap (own F d p q) = [] := by
  rw [flatMap_eq_nil_iff] at *
  intro z hz
  simp [own,h z hz]

private theorem own_pair (h : F.Delim d p q) :
    [p,q].flatMap (own F d p q) = [false,true] := by
  simpa [own] using h.level

variable {p' q' : α}

private theorem own_outside
    (st : Station F M C V n d (.node p' q' xl yl xr yr tl tr) l r p q x y) :
    (l ++ r).flatMap (own F (d+1) p' q') = [] := by
  apply flatMap_eq_nil_iff.mpr
  intro z hz
  unfold own
  rw [if_neg]
  intro h
  exact st.fresh z (by simp only [mem_cons,not_mem_nil,or_false] at h; rcases h with rfl|rfl <;> simp [Tree.markers]) hz

/-- With both child markers hidden, an exposed internal node
contributes exactly one copy of its ordered pair. -/
private theorem own_visible
    (st : Station F M C V n d (.node p' q' xl yl xr yr tl tr) l r p q x y)
    (hs : let u := Tree.node p' q' xl yl xr yr tl tr
          Blank M i (flen u) ∧ Clear M (i+flen u) 2 ∧
          Shape M C (i+flen u+2) u ∧ Clear M (i+flen u+2+u.word.length) 4)
    (hl : Blank M (i+18) (width tl false))
    (hr : Blank M (i+18+width tl false) (width tr false)) :
    (read M i ((Tree.node p' q' xl yl xr yr tl tr).child p q x y)).flatMap
      (own F (d+1) p' q') = [false,true] := by
  let f := own F (d+1) p' q'
  have ha : [q,p].flatMap f = [] :=
    own_nil _ _ (st.delim.reverseDeep.2 _ le_rfl)
  have hb : (Views.leave x y).flatMap f = [] :=
    own_nil _ _ (st.priv.ending.2 _ (Nat.zero_le _))
  have hu : read M (i+18) (tl.child p' q' xl yl) = [] :=
    read_nil (by rw [width_child]; exact hl)
  have hv : read M (i+18+width tl false) (tr.child p' q' xr yr) = [] :=
    read_nil (by rw [width_child]; exact hr)
  have hd : F.Delim (d+1) p' q' := st.well.1
  have hv' : read M (i+14+2) [p',q'] = [p',q'] :=
    read_eq_self hs.2.2.1.1
  rw [read_around hs,flatMap_append,flatMap_append,ha,hb,nil_append,append_nil]
  change (read M (i+14+2) ([p',q'] ++ (tl.child p' q' xl yl ++ tr.child p' q' xr yr))).flatMap f =
    [false,true]
  rw [read_append,read_append,hv',show [p',q'].length = 2 from rfl,width_child,hu,hv,
      append_nil,append_nil]
  exact own_pair hd

private theorem zero_node
    (g : ZeroRun F M V n pre s post)
    (st : Station F M C V n d (.node p' q' xl yl xr yr tl tr) l r p q x y)
    (av : Avoid V.length pre.length (pre.length+s.length) l.length
      (width (.node p' q' xl yl xr yr tl tr) false))
    (hl : Dimmed M C n V.length pre.length (pre.length+s.length)
      (l.length+18) (width tl false))
    (hr : Dimmed M C n V.length pre.length (pre.length+s.length)
      (l.length+18+width tl false) (width tr false)) :
    Dimmed M C n V.length pre.length (pre.length+s.length) l.length
      (width (.node p' q' xl yl xr yr tl tr) false) := by
  let t := Tree.node p' q' xl yl xr yr tl tr
  let f := own F (d+1) p' q'
  have localStep : ∀ m < n, let i := m*V.length+l.length
      pre.length ≤ i → i + width t false ≤ pre.length+s.length →
        Shut M C i (width t false) ∨
        (read M i (t.child p q x y)).flatMap f = [false,true] := by
    intro m hm i h1 h2
    rcases st.shape m hm with h|h
    · exact .inl h
    unfold t at h2
    rw [width_node] at h2
    change i + (18 + width tl false + width tr false + 4) ≤ _ at h2
    specialize hl m hm (by unfold i at *;omega) (by unfold i at *;omega)
    specialize hr m hm (by unfold i at *;omega) (by unfold i at *;omega)
    rw [← Nat.add_assoc] at hl
    rw [← Nat.add_assoc,← Nat.add_assoc] at hr
    exact .inr (own_visible st h hl.1 hr.1)
  have win := g.win f (own_admissible _ _ _ _)
  have none := silent g.eq st.eq (own_outside st) win (by
    intro m hm i h1 h2
    rw [width_child] at h1 ⊢
    obtain ⟨lo,hi⟩ := av m h1 h2
    refine ⟨lo,hi,?_⟩
    rcases localStep m hm lo hi with sh|e
    · left; rw [read_nil (by rw [width_child]; exact sh.1),flatMap_nil]
    exact .inr e)
  intro m hm h1 h2
  rcases localStep m hm h1 h2 with sh|e
  · exact sh
  have h := none m hm h1 (by rw [width_child]; exact h2)
  rw [h] at e
  contradiction

theorem Station.dimmed
    (g : ZeroRun F M V n pre s post) (st : Station F M C V n d t l r p q x y)
    (av : Avoid V.length pre.length (pre.length+s.length) l.length (width t false)) :
    Dimmed M C n V.length pre.length (pre.length+s.length) l.length (width t false) := by
  induction t generalizing d l r p q x y with
  | leaf c => exact zero_leaf g st
  | node a b xl yl xr yr tl tr ihl ihr =>
    apply zero_node g st av
    · have he := ihl st.ground.left
      rw [length_append,length_append,enter_length] at he
      apply he
      apply av.sub (by omega)
      rw [width_node]
      unfold leading trailing flen
      simp only [Tree.head,length_cons,length_nil,Bool.false_eq_true,↓reduceIte]
      omega
    · have he := ihr st.ground.right
      rw [length_append,length_append,length_append,enter_length,width_child] at he
      apply he
      apply av.sub (by omega)
      rw [width_node]
      unfold leading trailing flen
      simp only [Tree.head,length_cons,length_nil,Bool.false_eq_true,↓reduceIte]
      omega

private theorem mod_inside {N z : ℕ} (bound : i+k ≤ N) (lo : m*N+i ≤ z) (hi : z < m*N+i+k) :
    i ≤ z%N ∧ z%N < i+k := by
  have he : z % N = (z-m*N)%N := by
    conv => lhs; rw [show z = z-m*N + m*N by omega,Nat.add_mul_mod_self_right]
  rw [he,Nat.mod_eq_of_lt (by omega)]
  omega

theorem avoid_residues {N : ℕ} (bound : i+k ≤ N)
    (ex : ∀ z ∈ ({a % N,b % N} : Finset ℕ), ¬ (i ≤ z ∧ z < i+k)) :
    Avoid N a b i k := by
  intro m h1 h2
  constructor
  · by_contra! h
    exact ex (a%N) (by simp) (mod_inside bound h.le h1)
  · by_contra! h
    exact ex (b%N) (by simp) (mod_inside bound h2.le h)

/-- The segment with empty command projection has the cut restriction
needed for the two-path estimate. -/
theorem blocked (h : F.Well 0 t [] []) (hp : Apart t [] [])
    (g : Layout M C t n) (hc : ∀ i ∈ starts pre.length ps, C i)
    (hw : Winners ps) (he : power t.word n = pre ++ ps.flatten ++ post)
    (cmd : ∀ w ∈ t.menu, 0 < w.length)
    (hm : (read M pre.length ps.flatten).flatMap F.command = [])
    (hv : ∀ f : α → List Bool, Admissible F f →
      Win ((read M pre.length ps.flatten).flatMap f)) :
    Blocked t pre.length ps := by
  have run : ZeroRun F M t.word n pre ps.flatten post := ⟨he,hm,hv⟩
  intro i k slot ex m c hc' lo hi
  have hb : i+k ≤ t.word.length := by simpa [width] using slot.bounds.2.2
  have av := avoid_residues hb ex
  obtain ⟨a,b⟩ := starts_bounds hw hc'
  have hlen := congrArg List.length he
  simp only [length_power,length_append] at hlen
  have hmn : m < n := Nat.lt_of_mul_lt_mul_right (by omega : m*t.word.length < n*t.word.length)
  obtain ⟨s,l,r,p,q,x,y,d,st,rfl,rfl⟩ := occupied_of_slot h hp g cmd slot
  obtain ⟨h1,h2⟩ := av m (by omega) (by omega)
  exact (st.dimmed run av m hmn h1 h2).2 c (hc _ hc') lo hi

end SameGame.TreeCuts
