module

public import SameGame.Powers
public import SameGame.Game
public import Mathlib.Data.Nat.ModEq
public import SameGame.Selector
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Cuts inside a binary selector

We count cut residues in a segment with no visible command. Two exceptional
positions are allowed, the endpoints of the segment reduced modulo the period.
A marker containing neither exceptional position admits no strictly internal
cut except possibly between the last two letters. The proof charges a constant
per level to each exceptional position. In particular no explicit enumeration
of the exponentially many copies of the selector is necessary.
-/

namespace SameGame.TreeCuts

open Selector

variable {α : Type} {t : Tree α} {p q x y : α} {root : Bool}
  {a i j k J : ℕ} {cuts ex : Finset ℕ}

def height : Tree α → ℕ
  | .leaf _ => 0
  | .node _ _ _ _ _ _ u v => max (height u) (height v) + 1

/-- Only nonroot nodes are wrapped in markers. -/
def width (t : Tree α) (root : Bool) : ℕ :=
  if root then t.word.length else 16 + 3 * t.head.length + t.kids.length

def leading (root : Bool) : ℕ := if root then 2 else 18
def trailing (root : Bool) : ℕ := if root then 0 else 4

theorem width_child (t : Tree α) (p q x y : α) :
    (t.child p q x y).length = width t false := by
  simp [Tree.child, marker, front, width]
  omega

theorem width_pos (t : Tree α) : 0 < width t false := by
  simp only [width, Bool.false_eq_true, ↓reduceIte]
  omega

theorem width_node (p q xl yl xr yr : α) (u v : Tree α) (root : Bool) :
    width (.node p q xl yl xr yr u v) root =
      leading root + width u false + width v false + trailing root := by
  have hk : (Tree.node p q xl yl xr yr u v).kids.length = width u false + width v false := by
    change (u.child p q xl yl ++ v.child p q xr yr).length = _
    rw [List.length_append, width_child, width_child]
  cases root <;>
    simp only [width, leading, trailing, Tree.word, hk, List.length_append, Tree.head,
       List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- A marker of width k starting at offset i in a subtree based at a.
Offsets are measured from the start of the whole period. -/
inductive Slot : Tree α → Bool → ℕ → ℕ → ℕ → Prop where
  | here (t : Tree α) (a : ℕ) : Slot t false a a (width t false)
  | left {p q xl yl xr yr : α} {u v : Tree α} {top : Bool} {a i k : ℕ}
      (sub : Slot u false (a + leading top) i k) :
      Slot (.node p q xl yl xr yr u v) top a i k
  | right {p q xl yl xr yr : α} {u v : Tree α} {top : Bool} {a i k : ℕ}
      (sub : Slot v false (a + leading top + width u false) i k) :
      Slot (.node p q xl yl xr yr u v) top a i k

def chunk (t : Tree α) (root : Bool) (p q x y : α) :=
  if root then t.word else t.child p q x y

theorem chunk_length (t : Tree α) (root : Bool) (p q x y : α) :
    (chunk t root p q x y).length = width t root := by
  cases root
  · exact width_child _ _ _ _ _
  · rfl

private theorem node_chunk (p q xl yl xr yr a b x y : α)
    (u v : Tree α) (top : Bool) :
    ∃ l r : List α, chunk (.node p q xl yl xr yr u v) top a b x y =
      l ++ u.child p q xl yl ++ v.child p q xr yr ++ r ∧ l.length = leading top := by
  cases top
  · refine ⟨front x y [b,a,p,q] ++ [b,a,p,q], [y,y,x,x], ?_, ?_⟩
    · simp only [chunk, Bool.false_eq_true, ↓reduceIte, Tree.child, Tree.head, Tree.kids,
        marker, List.append_assoc, List.cons_append, List.nil_append]
    · simp [front,leading]
  · refine ⟨[p,q], [], ?_, rfl⟩
    simp only [chunk, ↓reduceIte, Tree.word, Tree.head, Tree.kids, Tree.child,
       List.append_nil, List.append_assoc]

/-- The combinatorial slots have the indicated words and lengths. -/
theorem Slot.locate (h : Slot t root a i k) (p q x y : α) :
    ∃ (l r : List α) (s : Tree α) (b c d e : α),
      chunk t root p q x y = l ++ s.child b c d e ++ r ∧
      i = a + l.length ∧ k = (s.child b c d e).length := by
  induction h generalizing p q x y with
  | here t a =>
    exact ⟨[], [], t, p,q,x,y, by simp [chunk], rfl, (width_child _ _ _ _ _).symm⟩
  | @left b c xl yl xr yr u v top a i k _ ih =>
    obtain ⟨l,r,hnode,hl⟩ := node_chunk b c xl yl xr yr p q x y u v top
    obtain ⟨l',r',s,b',c',d',e',hc,hi,hk⟩ := ih b c xl yl
    change u.child b c xl yl = _ at hc
    refine ⟨l ++ l', r' ++ v.child b c xr yr ++ r, s,b',c',d',e',?_,?_,hk⟩
    · rw [hnode,hc]
      simp only [List.append_assoc]
    · rw [List.length_append, hl]
      omega
  | @right b c xl yl xr yr u v top a i k _ ih =>
    obtain ⟨l,r,hnode,hl⟩ := node_chunk b c xl yl xr yr p q x y u v top
    obtain ⟨l',r',s,b',c',d',e',hc,hi,hk⟩ := ih b c xr yr
    change v.child b c xr yr = _ at hc
    refine ⟨l ++ u.child b c xl yl ++ l', r' ++ r, s,b',c',d',e',?_,?_,hk⟩
    · rw [hnode,hc]
      simp only [List.append_assoc]
    · rw [List.length_append, List.length_append, hl, width_child]
      omega

theorem Slot.bounds (h : Slot t root a i k) :
    a ≤ i ∧ 0 < k ∧ i+k ≤ a + width t root := by
  induction h with
  | here => exact ⟨le_rfl, width_pos _, le_rfl⟩
  | left _ ih => rw [width_node]; omega
  | right _ ih => rw [width_node]; omega

private def count (F : Finset ℕ) (a m : ℕ) : ℕ :=
  (F.filter (fun x => a ≤ x ∧ x < a+m)).card

private theorem count_width (F : Finset ℕ) (a m : ℕ) : count F a m ≤ m := by
  have ht : F.filter (fun x => a ≤ x ∧ x < a+m) ⊆ Finset.Ico a (a+m) :=
    fun _ hx => Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
  simpa [count] using Finset.card_le_card ht

private theorem count_split (F : Finset ℕ) (a m n : ℕ) :
    count F a (m+n) = count F a m + count F (a+m) n := by
  let A := F.filter (fun x => a ≤ x ∧ x < a+m)
  let B := F.filter (fun x => a+m ≤ x ∧ x < a+m+n)
  have eq : F.filter (fun x => a ≤ x ∧ x < a+(m+n)) = A ∪ B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, A, B]
    by_cases h : x ∈ F
    · simp only [h, true_and]
      omega
    · simp [h]
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact Nat.not_le_of_lt (Finset.mem_filter.mp hi).2.2 (Finset.mem_filter.mp hj).2.1
  unfold count
  rw [eq, Finset.card_union_of_disjoint dis]

private theorem count_node (F : Finset ℕ) (a : ℕ) (p q xl yl xr yr : α)
    (u v : Tree α) (root : Bool) :
    count F a (width (.node p q xl yl xr yr u v) root) =
      count F a (leading root) +
      count F (a + leading root) (width u false) +
      count F (a + leading root + width u false) (width v false) +
      count F (a + leading root + width u false + width v false) (trailing root) := by
  rw [width_node, count_split, count_split, count_split]
  simp only [Nat.add_assoc]

/-- The only cut allowed strictly inside a shielded marker is the one
between its last two letters. -/
def Shielded (t : Tree α) (root : Bool) (a : ℕ) (ex cuts : Finset ℕ) : Prop :=
  ∀ i k, Slot t root a i k →
    (∀ z ∈ ex, ¬(i ≤ z ∧ z < i+k)) →
    ∀ c ∈ cuts, i < c → c+1 < i+k → False

private theorem hidden_count (hs : Shielded t false a ex cuts)
    (hem : count ex a (width t false) = 0) :
    count cuts a (width t false) ≤ 2 := by
  have hn : ∀ z ∈ ex, ¬(a ≤ z ∧ z < a + width t false) := by
    intro z hz hb
    have h : 0 < count ex a (width t false) :=
      Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz,hb⟩⟩
    omega
  have sub : cuts.filter (fun c => a ≤ c ∧ c < a + width t false) ⊆
      insert a {a + width t false - 1} := by
    intro c hc
    obtain ⟨hm,h1,h2⟩ := Finset.mem_filter.mp hc
    have hblock := hs _ _ (.here t a) hn c hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h : a < c
    · have hi : a + width t false ≤ c + 1 := Nat.le_of_not_gt (hblock h)
      right
      omega
    · left; omega
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by simp))

private def budget (h J : ℕ) := 24 * (h+1) + 3 * J

private theorem bound_tree (hs : Shielded t root a ex cuts)
    (hr : root = true → 0 < count ex a (width t root))
    (hcmd : ∀ w ∈ t.menu, w.length ≤ J) :
    count cuts a (width t root) ≤ 2 + count ex a (width t root) * budget (height t) J := by
  induction t generalizing root a with
  | leaf cmd =>
    have hc := hcmd cmd (by simp [Tree.menu])
    by_cases hem : count ex a (width (.leaf cmd) root) = 0
    · cases root
      · exact (hidden_count hs hem).trans (Nat.le_add_right _ _)
      · exact False.elim (Nat.ne_of_gt (hr rfl) hem)
    have hpay := Nat.le_mul_of_pos_left (budget 0 J) (Nat.pos_of_ne_zero hem)
    have hwidth := count_width cuts a (width (.leaf cmd) root)
    have hu : width (.leaf cmd) root ≤ 16 + 3 * J := by
      cases root <;> simp [width, Tree.word, Tree.head, Tree.kids] <;> omega
    rw [height]
    apply hwidth.trans
    exact hu.trans ((by unfold budget; omega : 16+3*J ≤ 2 + budget 0 J).trans
      (Nat.add_le_add_left hpay 2))
  | node p q xl yl xr yr u v ihl ihr =>
    let T := Tree.node p q xl yl xr yr u v
    by_cases hem : count ex a (width T root) = 0
    · cases root
      · exact (hidden_count hs hem).trans (Nat.le_add_right _ _)
      · exact False.elim (Nat.ne_of_gt (hr rfl) hem)
    let l := a + leading root
    let r := l + width u false
    let e := r + width v false
    have hl : Shielded u false l ex cuts := fun i k h => hs i k (.left h)
    have hr' : Shielded v false r ex cuts := fun i k h => hs i k (.right h)
    have lc := ihl hl (by simp) (fun w hw => hcmd w (by simp [Tree.menu, hw]))
    have rc := ihr hr' (by simp) (fun w hw => hcmd w (by simp [Tree.menu, hw]))
    let d := max (height u) (height v)
    have hd1 : budget (height u) J ≤ budget d J := by
      unfold budget d; omega
    have hd2 : budget (height v) J ≤ budget d J := by
      unfold budget d; omega
    have h1 : count ex l (width u false) + count ex r (width v false) ≤
        count ex a (width T root) := by
      unfold T r l
      rw [count_node]
      omega
    have h2 : count cuts a (width T root) ≤
        22 + count cuts l (width u false) + count cuts r (width v false) := by
      have ha := count_width cuts a (leading root)
      have hb := count_width cuts e (trailing root)
      have h22 : leading root + trailing root ≤ 22 := by cases root <;> decide
      unfold T r l
      unfold e r l at hb
      rw [count_node]
      omega
    have h3 :
        count ex l (width u false) * budget (height u) J +
          count ex r (width v false) * budget (height v) J ≤
        count ex a (width T root) * budget d J := by
      have h4 := Nat.mul_le_mul_right (budget d J) h1
      rw [Nat.add_mul] at h4
      exact (Nat.add_le_add (Nat.mul_le_mul_left _ hd1) (Nat.mul_le_mul_left _ hd2)).trans h4
    have step : budget (height T) J = budget d J + 24 := by
      unfold T d budget
      rw [height]
      omega
    change count cuts a (width T root) ≤ 2 + count ex a (width T root) * budget (height T) J
    rw [step, Nat.mul_add]
    omega

/-- The argument with two endpoint paths in Proposition 10.
The same statement applies when both endpoints belong to one path. -/
theorem count_cuts (t : Tree α) (hcmd : ∀ w ∈ t.menu, w.length ≤ J)
    (hs : Shielded t true 0 ex cuts)
    (bound : ∀ c ∈ cuts, c < t.word.length)
    (he : ∃ i ∈ ex, i < t.word.length)
    (hcount : ex.card ≤ 2) :
    cuts.card ≤ 50 * (height t + 1) + 6 * J := by
  have hc : count cuts 0 (width t true) = cuts.card := by
    unfold count
    rw [Finset.filter_true_of_mem]
    intro i hi
    exact ⟨Nat.zero_le _, by simpa [width] using bound i hi⟩
  have hr : 0 < count ex 0 (width t true) := by
    obtain ⟨i,hi,h⟩ := he
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
      ⟨hi,Nat.zero_le _, by simpa [width] using h⟩⟩
  have hsmall : count ex 0 (width t true) ≤ 2 :=
    (Finset.card_filter_le _ _).trans hcount
  have eq := bound_tree hs (fun _ => hr) hcmd
  rw [hc] at eq
  apply eq.trans
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsmall) _).trans
  unfold budget
  omega

variable {w pre post z : List α} {ps : List (List α)} {n : ℕ}

private theorem joinPowers (w : List α) (m n : Nat) :
    power w (m+n) = power w m ++ power w n := by
  induction m with
  | zero => simp [power]
  | succ m ih => rw [Nat.succ_add, power, power, ih, List.append_assoc]

private theorem shiftCut (x y : List α) (n : Nat) :
    power (x ++ y) n ++ x = x ++ power (y ++ x) n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power, power, List.append_assoc, ih]
    simp only [List.append_assoc]

theorem rotatePowers (h : power w n = pre ++ post) :
    ∃ a b, w = a ++ b ∧ post ++ pre = power (b ++ a) n ∧ w ++ pre = pre ++ (b ++ a) := by
  induction n generalizing pre with
  | zero =>
    simp only [power, eq_comm (a := ([] : List α)), List.append_eq_nil_iff] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨[], w, by simp [power]⟩
  | succ n ih =>
    rw [power] at h
    rcases List.append_eq_append_iff.mp h with ⟨t,rfl,ht⟩|⟨t,rfl,rfl⟩
    · obtain ⟨a,b,ha,hb,hc⟩ := ih ht
      refine ⟨a,b,ha,?_,?_⟩
      · rw [hc, ← List.append_assoc, hb, joinPowers]
        simp [power]
      · rw [List.append_assoc w t, hc]
    · exact ⟨pre,t,rfl,by rw [List.append_assoc, shiftCut, power, List.append_assoc],
        List.append_assoc ..⟩

def LosesThrough (w : List α) (n : ℕ) := ∀ j, 0 < j → j ≤ n → ¬Win (power w j)

theorem no_multiple (hn : LosesThrough w n)
    (he : power w n = pre ++ z ++ post)
    (hz : Win z) (hpos : 0 < z.length) (hd : w.length ∣ z.length) : False := by
  obtain ⟨j,hj⟩ := hd
  rw [Nat.mul_comm] at hj
  have hle : z.length ≤ n * w.length := by
    have h := congrArg List.length he
    simp only [List.length_append, length_power] at h
    omega
  obtain ⟨a,b,ha,hb,_⟩ := rotatePowers (he.trans (List.append_assoc ..))
  have hjn := Nat.le_of_mul_le_mul_right (hj ▸ hle : j*w.length ≤ n*w.length)
    (show 0 < w.length by by_contra! h; rw [show w.length = 0 by omega, Nat.mul_zero] at hj; omega)
  apply hn j (by by_contra! h; rw [show j = 0 by omega, Nat.zero_mul] at hj; omega) hjn
  rw [ha]
  apply (win_laws α).rot_power
  rw [← Nat.add_sub_of_le hjn, joinPowers, List.append_assoc] at hb
  have eq : z = power (b ++ a) j := List.append_inj_left hb (by
    rw [hj,ha,length_power,List.length_append,List.length_append,Nat.add_comm])
  exact eq ▸ hz

def Winners (ps : List (List α)) := ∀ z ∈ ps, 0 < z.length ∧ Win z

theorem Winners.win (hw : Winners ps) : Win ps.flatten := by
  induction ps with
  | nil => exact Win.nil
  | cons a ps ih =>
    exact (win_laws α).append (hw a (by simp)).2 (ih (fun z hz => hw z (by simp [hz])))

def starts (a : ℕ) : List (List α) → List ℕ
  | [] => []
  | p :: ps => a :: starts (a+p.length) ps

theorem mem_starts (h : i ∈ starts a ps) :
    ∃ us vs, ps = us ++ vs ∧ vs ≠ [] ∧ i = a + us.flatten.length := by
  induction ps generalizing a with
  | nil => simp [starts] at h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[], p::ps, rfl, by simp, rfl⟩
    obtain ⟨us,vs,rfl,hne,hi⟩ := ih h
    exact ⟨p::us,vs,rfl,hne,by simp [hi,Nat.add_assoc]⟩

theorem starts_bounds (hw : Winners ps) (h : i ∈ starts a ps) :
    a ≤ i ∧ i < a + ps.flatten.length := by
  obtain ⟨us,vs,rfl,hne,rfl⟩ := mem_starts h
  cases vs with
  | nil => exact False.elim (hne rfl)
  | cons p vs =>
    have hp := (hw p (by simp)).1
    simp only [List.flatten_append,List.flatten_cons,List.length_append]
    omega

theorem starts_length (ps : List (List α)) (a : ℕ) : (starts a ps).length = ps.length := by
  induction ps generalizing a <;> simp_all [starts]

theorem starts_nodup (hn : LosesThrough w n) (hw : Winners ps)
    (he : power w n = pre ++ ps.flatten ++ post) :
    ((starts pre.length ps).map (· % w.length)).Nodup := by
  induction ps generalizing pre with
  | nil => simp [starts]
  | cons p ps ih =>
    rw [starts,List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨i, hi, eq⟩ := List.mem_map.mp h
      obtain ⟨u,v,rfl,_,rfl⟩ := mem_starts hi
      have hp := hw p (by simp)
      have hu : Winners u := fun z hz => hw z (by simp [hz])
      apply no_multiple (pre := pre) (post := v.flatten ++ post) hn _
        ((win_laws α).append hp.2 hu.win) (by rw [List.length_append];omega)
      · rw [List.length_append, ← Nat.modEq_zero_iff_dvd]
        apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (n := w.length) pre.length)
        rw [← Nat.add_assoc, Nat.add_zero]
        exact eq
      · simpa only [List.flatten_cons,List.flatten_append,List.append_assoc] using he
    · rw [← List.length_append]
      exact ih (fun z hz => hw z (by simp [hz]))
        (by simpa only [List.flatten_cons,List.append_assoc] using he)

/-- When bulk projection vanishes, a cut in a marker avoiding the
two end positions can lie only at the very end of the marker. -/
def Blocked (t : Tree α) (a : ℕ) (ps : List (List α)) : Prop :=
  ∀ i k, Slot t true 0 i k →
    (∀ z ∈ ({a % t.word.length,(a + ps.flatten.length) % t.word.length} : Finset ℕ),
        ¬ (i ≤ z ∧ z < i+k)) →
    ∀ q c, c ∈ starts a ps → q*t.word.length+i < c → c+1 < q*t.word.length+i+k → False

theorem blocked_le (hcmd : ∀ w ∈ t.menu, w.length ≤ J)
    (hn : LosesThrough t.word n) (hw : Winners ps)
    (he : power t.word n = pre ++ ps.flatten ++ post)
    (hb : Blocked t pre.length ps) :
    ps.length ≤ 50 * (height t + 1) + 6 * J := by
  by_cases hnil : ps = []
  · subst ps; exact Nat.zero_le _
  have hp : 0 < t.word.length := by
    by_contra! h
    cases n with
    | zero =>
      have h := congrArg List.length he
      simp only [power,List.length_nil,List.length_append] at h
      cases ps with
      | nil => exact False.elim (hnil rfl)
      | cons p ps =>
        have hp := (hw p (by simp)).1
        simp only [List.flatten_cons,List.length_append] at h
        omega
    | succ n =>
      apply hn 1 (by decide) (by omega)
      rw [List.length_eq_zero_iff.mp (show t.word.length = 0 by omega)]
      exact Win.nil
  let N := t.word.length
  let A := starts pre.length ps
  let B := A.map (· % N)
  let E : Finset ℕ := {pre.length % N,(pre.length + ps.flatten.length) % N}
  have hcard : B.toFinset.card = ps.length := by
    rw [List.toFinset_card_of_nodup (starts_nodup hn hw he),List.length_map,starts_length]
  rw [← hcard]
  apply count_cuts t hcmd (ex := E)
  · intro i k hs hexc c hc h1 h2
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    have hm := Nat.mod_add_div d N
    rw [Nat.mul_comm N] at hm
    apply hb i k hs hexc (d/N) d hd <;> unfold N at * <;> omega
  · intro c hc
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact Nat.mod_lt _ hp
  · exact ⟨pre.length % N,by simp [E],Nat.mod_lt _ hp⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)

end SameGame.TreeCuts
