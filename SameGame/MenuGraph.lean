module

public import SameGame.TokenGame
public import SameGame.PathWords
public import SameGame.Sizes
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# Finite enumeration of the graph used in the period

The types in Graph contain every axis order, without a bound on moduli.
Here we restrict to the six orders of one triple and both graph copies.
For each pair of residues we list two successive edges, in the same order
as in the companion program. The last two edges switch the copies.
-/

set_option maxRecDepth 4096

namespace SameGame.Menu
open Graph Commands PathWords

/-- The six axis orders, lexicographic when the three moduli increase. -/
def orders (q : Axes) : List Axes :=
  [q, q.right, q.left, q.left.right, q.right.left, q.left.right.left]

theorem start (q : Axes) : q ∈ orders q := by simp [orders]

theorem permuted {p q : Axes} (h : p ∈ orders q) :
    p.left ∈ orders q ∧ p.right ∈ orders q := by
  simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [orders, Axes.left, Axes.right]

theorem orders_nodup (m : ℕ) (hm : 2 ≤ m) : (orders (moduli m hm)).Nodup := by
  simp [orders, moduli, Axes.left, Axes.right]
  all_goals omega

/-- Cartesian pairs of residues for a family of vertices or edges. -/
def grid (a b : ℕ) := List.finRange a ×ˢ List.finRange b

@[simp] theorem mem_grid {a b : ℕ} (z : Fin a × Fin b) : z ∈ grid a b := by
  cases z
  simp [grid, List.length_product]

@[simp] theorem length_grid (a b : ℕ) : (grid a b).length = a*b := by
  simp [grid, List.length_product]

theorem nodup_grid (a b : ℕ) : (grid a b).Nodup :=
  (List.nodup_finRange _).product (List.nodup_finRange _)

def pair {a b : ℕ} (f g : Fin a × Fin b → Edge) : List Edge :=
  (grid a b).flatMap fun z => [f z, g z]

@[simp] theorem length_pair {a b : ℕ} (f g : Fin a × Fin b → Edge) :
    (pair f g).length = a*b*2 := by
  rw [pair, length_uniform (m := 2) (fun _ => rfl), length_grid]

theorem mem_pair {a b : ℕ} {f g : Fin a × Fin b → Edge} {e : Edge} :
    e ∈ pair f g ↔ ∃ z, e = f z ∨ e = g z := by
  simp [pair]

theorem nodup_pair {a b : ℕ} (f g : Fin a × Fin b → Edge)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hne : ∀ x y, f x ≠ g y) : (pair f g).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => by simp [hne], (nodup_grid a b).imp ?_⟩
  intro x y hxy
  change List.Disjoint [f x, g x] [f y, g y]
  simp [List.disjoint_iff_ne, hne, (hne y x).symm, hf.ne hxy, hg.ne hxy]

def ab (i : Bool) (p : Axes) : List Edge :=
  pair (a := p.a) (b := p.b)
    (fun z => .push (i, .L p z.1 z.2) (.ordinary i (.A p z.2)) (i, .P p z.1 z.2))
    (fun z => .push (i, .P p z.1 z.2) (.ordinary i (.F p)) (i, .L p.left (down z.2) (down z.1)))

def ac (i : Bool) (p : Axes) : List Edge :=
  pair (a := p.a) (b := p.c)
    (fun z => .pop (i, .R p.left (down z.1) (down z.2)) (.ordinary i (.F p)) (i, .H p z.1 z.2))
    (fun z => .push (i, .H p z.1 z.2) (.ordinary i (.G p)) (i, .L p.right (down z.1) (down z.2)))

def bc (i : Bool) (p : Axes) : List Edge :=
  pair (a := p.b) (b := p.c)
    (fun z => .pop (i, .R p.right (down z.2) (down z.1)) (.ordinary i (.G p)) (i, .T p z.1 z.2))
    (fun z => .pop (i, .T p z.1 z.2) (.ordinary i (.A p z.1)) (i, .R p z.1 z.2))

def row (i : Bool) (p : Axes) : List Edge :=
  ab i p ++ ac i p ++ bc i p ++ [.epsilon (i, zeroL p) (i, zeroR p)]

def copies (q : Axes) : List (Bool × Axes) := [false,true] ×ˢ orders q

def arcs (q : Axes) : List Edge :=
  (copies q).flatMap (fun z => row z.1 z.2) ++ [plusZ q, minusZ q]

@[simp] theorem mem_copies {q p : Axes} {i : Bool} :
    (i,p) ∈ copies q ↔ p ∈ orders q := by
  cases i <;> simp [copies]

theorem mem_arcs {q : Axes} {e : Edge} :
    e ∈ arcs q ↔ (∃ i p, p ∈ orders q ∧ e ∈ row i p) ∨ e = plusZ q ∨ e = minusZ q := by
  simp only [arcs, List.mem_append, List.mem_flatMap, Prod.exists, mem_copies,
    List.mem_cons, List.not_mem_nil, or_false]

@[simp] theorem length_row (i : Bool) (p : Axes) :
    (row i p).length = p.a*p.b*2 + p.a*p.c*2 + p.b*p.c*2 + 1 := by
  simp [row, ab, ac, bc, Nat.add_assoc]

private theorem length_arc_formula (q : Axes) :
    (arcs q).length = 24 * (q.a*q.b + q.a*q.c + q.b*q.c) + 14 := by
  simp [arcs, copies, List.product, orders, Axes.left, Axes.right]
  ring

theorem count_arcs (m : ℕ) (hm : 2 ≤ m) : (arcs (moduli m hm)).length = Sizes.r m := by
  rw [length_arc_formula, Sizes.r_count]
  rfl

/-- An ordinary edge determines its graph copy and indexing axis order. -/
private def key : Edge → Option (Bool × Axes)
  | .epsilon s _ => some (s.1, s.2.order)
  | .push _ (.ordinary i (.A p _)) _ | .pop _ (.ordinary i (.A p _)) _ =>
      some (i,p)
  | .push _ (.ordinary i (.F p)) _ | .pop _ (.ordinary i (.F p)) _
  | .push _ (.ordinary i (.G p)) _ | .pop _ (.ordinary i (.G p)) _ =>
      some (i,p)
  | _ => none

theorem nodup_row (i : Bool) (p : Axes) : (row i p).Nodup := by
  have hab : (ab i p).Nodup := by
    unfold ab
    apply nodup_pair <;> simp [Function.Injective, Prod.forall]
  have hac : (ac i p).Nodup := by
    unfold ac
    apply nodup_pair <;> simp [Function.Injective, Prod.forall]
    exact fun _ _ _ _ _ _ h k => ⟨h,k⟩
  have hbc : (bc i p).Nodup := by
    unfold bc
    apply nodup_pair <;> simp [Function.Injective, Prod.forall]
    exact fun _ _ _ _ _ _ h k => ⟨h,k⟩
  simp only [row, List.nodup_append, List.disjoint_append_left, hab, hac, hbc]
  simp [List.disjoint_iff_ne, ab, ac, bc, mem_pair]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro a x y (rfl|rfl) b z w (rfl|rfl) <;> simp
  · rintro a (⟨x,y,rfl|rfl⟩|⟨x,y,rfl|rfl⟩) b z w (rfl|rfl) <;> simp
  · rintro a ha rfl
    simp at ha

private theorem key_row {e : Edge} {i : Bool} {p : Axes}
    (he : e ∈ row i p) : key e = some (i,p) := by
  simp only [row, List.mem_append, ab, ac, bc, mem_pair, List.mem_singleton] at he
  rcases he with ((⟨_,rfl|rfl⟩|⟨_,rfl|rfl⟩)|⟨_,rfl|rfl⟩)|rfl <;> rfl

theorem nodup_copies (m : ℕ) (hm : 2 ≤ m) : (copies (moduli m hm)).Nodup :=
  (show [false,true].Nodup by decide).product (orders_nodup m hm)

theorem nodup_arcs (m : ℕ) (hm : 2 ≤ m) : (arcs (moduli m hm)).Nodup := by
  unfold arcs
  apply List.Nodup.append
  · apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ => nodup_row .., (nodup_copies m hm).imp ?_⟩
    intro z z' ne e he he'
    exact ne (Option.some.inj ((key_row he).symm.trans (key_row he')))
  · simp [plusZ, minusZ]
  intro e he hr
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp he
  have k := key_row hz
  simp [plusZ, minusZ] at hr
  rcases hr with rfl|rfl <;> contradiction

theorem row_subset {i : Bool} {q p : Axes} (hp : p ∈ orders q) :
    row i p ⊆ arcs q := by
  intro e he
  exact mem_arcs.mpr (.inl ⟨i,p,hp,he⟩)

private theorem matching {q : Axes} {s u v t : State} {l : Label}
    (op : Open s l u) (cl : Close v l t) (i : Bool) (hs : s.order ∈ orders q) :
    t.order = s.order ∧ u.order ∈ orders q ∧
      Edge.push (i,s) (.ordinary i l) (i,u) ∈ arcs q ∧
      Edge.pop (i,v) (.ordinary i l) (i,t) ∈ arcs q := by
  cases op with
  | A p x y =>
    cases cl with
    | A _ _ z =>
      refine ⟨rfl, hs, row_subset (i := i) hs ?_, row_subset (i := i) hs ?_⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (mem_pair.mpr ⟨(x,y), .inl rfl⟩)))
      · exact List.mem_append_left _ (List.mem_append_right _
          (mem_pair.mpr ⟨(y,z), .inr rfl⟩))
  | F p x y =>
    cases cl with
    | F _ x' z =>
      refine ⟨rfl, (permuted hs).1, row_subset (i := i) hs ?_, row_subset (i := i) hs ?_⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (mem_pair.mpr ⟨(x,y), .inr rfl⟩)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (mem_pair.mpr ⟨(x',z), .inl rfl⟩)))
  | G p x z =>
    cases cl with
    | G _ y z' =>
      refine ⟨rfl, (permuted hs).2, row_subset (i := i) hs ?_, row_subset (i := i) hs ?_⟩
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (mem_pair.mpr ⟨(x,z), .inr rfl⟩)))
      · exact List.mem_append_left _ (List.mem_append_right _
          (mem_pair.mpr ⟨(y,z'), .inl rfl⟩))

/-- No path starting in this component can use an edge omitted from the list. -/
theorem includes {q : Axes} {b : Bool} {s t : Vertex} {es : List Edge}
    (h : Path q b s es t) (hs : s.2.order ∈ orders q) :
    t.2.order ∈ orders q ∧ es ⊆ arcs q := by
  induction h with
  | empty => exact ⟨hs, List.nil_subset _⟩
  | quiet i p =>
    refine ⟨hs, ?_⟩
    intro e he
    rw [List.mem_singleton] at he
    subst e
    exact row_subset (i := i) hs (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  | join _ _ ih jh =>
    obtain ⟨hu,ha⟩ := ih hs
    obtain ⟨ht,hb⟩ := jh hu
    exact ⟨ht,List.append_subset.mpr ⟨ha,hb⟩⟩
  | @wrap i s u v t l es op _ cl ih =>
    obtain ⟨eq,hu,ha,hb⟩ := matching op cl i hs
    refine ⟨by rw [show (i,t).2.order = s.order from eq]; exact hs, ?_⟩
    intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl|hx)|rfl
    · exact ha
    · exact (ih hu).2 hx
    · exact hb
  | reset _ _ ih =>
    refine ⟨start q, ?_⟩
    intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl|hx)|rfl
    · exact mem_arcs.mpr (.inr (.inl rfl))
    · exact (ih (start q)).2 hx
    · exact mem_arcs.mpr (.inr (.inr rfl))

/-! ## Total word length for this list of edges -/

section
variable {α : Type} (c : Tokens α)
  (hs : ∀ v, (c.state v).length = 400) (hm : ∀ l, (c.mark l).length = 400)

include hs hm in
theorem cmd_width (e : Edge) :
    0 < (cmd c e).length ∧ (cmd c e).length ≤ 1200 := by
  cases e <;> simp [cmd, hs, hm]

private theorem mass_pair {a b : ℕ} (f g : Fin a × Fin b → Edge)
    (h : ∀ z, (cmd c (f z)).length + (cmd c (g z)).length = 2400) :
    ((pair f g).flatMap (cmd c)).length = a*b*2400 := by
  rw [pair,List.flatMap_assoc]
  have len : ∀ z, ([f z, g z].flatMap (cmd c)).length = 2400 := by
    intro z
    simpa using h z
  rw [length_uniform len, length_grid]

include hs hm in
private theorem mass_row (i : Bool) (p : Axes) :
    ((row i p).flatMap (cmd c)).length + 400 = (row i p).length * 1200 := by
  rw [length_row]
  unfold row ab ac bc
  simp only [List.flatMap_append, List.length_append]
  rw [mass_pair c, mass_pair c, mass_pair c] <;> simp [cmd, hs, hm]
  ring

include hs hm in
private theorem mass_copies (xs : List (Bool × Axes)) :
    ((xs.flatMap fun z => row z.1 z.2).flatMap (cmd c)).length + 400*xs.length =
      (xs.flatMap fun z => row z.1 z.2).length * 1200 := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.length_append, List.length_cons]
    have := mass_row c hs hm z.1 z.2
    omega

include hs hm in
theorem mass (q : Axes) :
    ((arcs q).flatMap (cmd c)).length = 800*12 + 1200*((arcs q).length-12) := by
  have h := mass_copies c hs hm (copies q)
  rw [show (copies q).length = 12 by simp [copies,List.length_product,orders]] at h
  have g := length_arc_formula q
  unfold arcs at *
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.length_append,
    plusZ, minusZ, cmd, List.length_reverse, hs, hm, List.length_cons, List.length_nil] at *
  omega

end
end SameGame.Menu
