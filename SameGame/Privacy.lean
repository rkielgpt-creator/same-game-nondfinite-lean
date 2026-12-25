module

public import SameGame.SelectorLower
public import Mathlib.Data.List.Nodup

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Private marker labels give the projections of the selector

No external alphabet size assumption is needed. Assign each internal
vertex's pair of delimiters its depth in the tree, using the same two
projected symbols for every vertex at that depth. Private labels are
listed once in preorder. The command words may share arbitrary letters.
-/

namespace SameGame.Selector.Tree

set_option grind.warning false
open List
variable {α : Type} {t : Tree α}

/-- The list of private symbols, in preorder. -/
def markers : Tree α → List α
  | .leaf _ => []
  | .node p q xl yl xr yr a b =>
    [p,q,xl,yl,xr,yr] ++ a.markers ++ b.markers

theorem markers_length (t : Tree α) :
    t.markers.length + 6 = 6 * t.menu.length := by
  induction t with
  | leaf _ => simp [markers, menu]
  | node p q xl yl xr yr a b ha hb =>
    simp only [markers, menu, length_append, length_cons, length_nil]
    omega

abbrev Tag := Option (Nat × Bool)

def tagged : Tree α → Nat → List (α × Tag)
  | .leaf _, _ => []
  | .node p q xl yl xr yr a b, j =>
    [(p,some (j,false)), (q,some (j,true)), (xl,none), (yl,none),
      (xr,none), (yr,none)] ++ tagged a (j+1) ++ tagged b (j+1)

private theorem keys (t : Tree α) (j : Nat) : (tagged t j).map Prod.fst = t.markers := by
  induction t generalizing j with
  | leaf _ => rfl
  | node _ _ _ _ _ _ a b ha hb => simp [tagged, markers, ha, hb]

private theorem assign (v : List (α × Tag)) (hv : (v.map Prod.fst).Nodup) :
    ∃ g : α → Tag, ∀ z ∈ v, g z.1 = z.2 := by
  classical
  induction v with
  | nil => exact ⟨fun _ => none, by simp⟩
  | cons x v ih =>
    obtain ⟨hn,ht⟩ := nodup_cons.mp hv
    obtain ⟨g,hg⟩ := ih ht
    refine ⟨fun a => if a = x.1 then x.2 else g a, ?_⟩
    intro z hz
    rcases mem_cons.mp hz with h | h
    · simp [h]
    · have he : z.1 ≠ x.1 := fun he => hn (mem_map.mpr ⟨z,h,he⟩)
      simp [he, hg z h]

def proj (j : Nat) (tag : Tag) : List Bool :=
  match tag with
  | none => []
  | some (i,b) => if i = j then [b] else []

noncomputable def views (g : α → Tag) (m : List α) : Views α := by
  classical
  refine ⟨fun x => if x ∈ m then [x] else [], fun i x => proj i (g x), ?_, ?_⟩
  · intro x
    split <;> simp
  · intro i x
    cases g x with
    | none => simp [proj]
    | some tag => simp only [proj]; split <;> simp

private theorem mem_dup {z : α} {w : List α} : z ∈ dup w ↔ z ∈ w := by
  induction w with
  | nil => simp [dup]
  | cons x w ih => simp [dup, ih, or_self_left]

theorem mem_child {z p q x y : α} {a : Tree α} :
    z ∈ a.child p q x y ↔ z=x ∨ z=y ∨ z=q ∨ z=p ∨ z ∈ a.word := by
  simp only [child, word, marker, front, mem_append, mem_dup, mem_reverse, mem_cons,
    not_mem_nil]
  grind

theorem mem_enter {z p q x y : α} {a : Tree α} :
    z ∈ Views.enter p q x y a ↔ z=x ∨ z=y ∨ z=q ∨ z=p ∨ z ∈ a.head := by
  simp only [Views.enter, front, mem_append, mem_dup, mem_reverse, mem_cons,not_mem_nil]
  grind

theorem mem_word (t : Tree α) {z : α} (hz : z ∈ t.word) :
    z ∈ t.markers ∨ z ∈ t.menu.flatten := by
  induction t with
  | leaf c => simpa [word,markers,menu,head,kids] using hz
  | node p q xl yl xr yr a b ha hb =>
    change z ∈ [p,q] ++ (a.child p q xl yl ++ b.child p q xr yr) at hz
    simp only [markers,menu,flatten_append,mem_append,mem_child,mem_cons,not_mem_nil] at hz ⊢
    grind

variable {p q x y : α} {j : Nat} {g : α → Tag} {m l r : List α}

private theorem delim_mask (hp : g p = some (j,false)) (hq : g q = some (j,true))
    (hpm : p ∉ m) (hqm : q ∉ m) : (views g m).Delim j p q := by
  constructor
  · refine ⟨by simp [views,hpm,hqm], ?_⟩
    intro i hi
    simp [views,proj,hp,hq,show j ≠ i by omega]
  · refine ⟨by simp [views,hpm,hqm], ?_⟩
    intro i hi
    simp [views,proj,hp,hq,show j ≠ i by omega]
  · simp [views,proj,hp,hq]

private theorem private_mask (hx : g x = none) (hy : g y = none) (hxm : x ∉ m)
    (hym : y ∉ m) (hxy : x ≠ y)
    (hxf : x ≠ q ∧ x ≠ p ∧ x ∉ t.word ∧ x ∉ r ∧ x ∉ l)
    (hyf : y ≠ q ∧ y ≠ p ∧ y ∉ t.word ∧ y ∉ r ∧ y ∉ l) :
    (views g m).Private p q x y t l r := by
  refine ⟨hxy,?_,?_,?_,?_⟩
  · simpa [word,and_assoc] using hxf
  · simpa [word,and_assoc] using hyf
  · simp [views,Views.Low,proj,hx,hxm]
  · simp [views,Views.Low,Views.leave,proj,hx,hy,hxm,hym]

private theorem flat_command (g : α → Tag) (c : List α) (hc : c ⊆ m) :
    c.flatMap (views g m).command = c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    have hx := hc (mem_cons_self (a := x) (l := xs))
    have ht := ih (fun _ h => hc (mem_cons_of_mem _ h))
    rw [flatMap_cons,ht]
    simp [views,hx]

theorem tagged_well (t : Tree α)
    (h : t.markers.Nodup)
    (hd : t.markers.Disjoint m)
    (hc : t.menu.flatten ⊆ m)
    (hs : ∀ z ∈ tagged t j, g z.1 = z.2)
    (hout : ∀ z ∈ t.markers, z ∈ l ∨ z ∈ r → z ∈ t.head) :
    (views g m).Well j t l r := by
  induction t generalizing j l r with
  | leaf c => exact flat_command g c (by simpa [menu] using hc)
  | node p q xl yl xr yr a b ia ib =>
    rw [markers,append_assoc,nodup_append,nodup_append] at h
    obtain ⟨h6,⟨ha,hb,hab⟩,h6ab⟩ := h
    rw [markers,append_assoc,disjoint_append_left,disjoint_append_left] at hd
    obtain ⟨hd6,hda,hdb⟩ := hd
    rw [menu,flatten_append] at hc
    have hca : a.menu.flatten ⊆ m := fun _ h => hc (mem_append.mpr (.inl h))
    have hcb : b.menu.flatten ⊆ m := fun _ h => hc (mem_append.mpr (.inr h))
    rw [tagged,append_assoc] at hs
    have hsa : ∀ z ∈ tagged a (j+1), g z.1 = z.2 :=
      fun z h => hs z (mem_append.mpr (.inr (mem_append.mpr (.inl h))))
    have hsb : ∀ z ∈ tagged b (j+1), g z.1 = z.2 :=
      fun z h => hs z (mem_append.mpr (.inr (mem_append.mpr (.inr h))))

    have hp : g p = some (j,false) := hs (p,some (j,false)) (by simp)
    have hq : g q = some (j,true) := hs (q,some (j,true)) (by simp)
    have hxl : g xl = none := hs (xl,none) (by simp)
    have hyl : g yl = none := hs (yl,none) (by simp)
    have hxr : g xr = none := hs (xr,none) (by simp)
    have hyr : g yr = none := hs (yr,none) (by simp)
    simp only [markers,head,append_assoc,mem_append] at hout
    have fresh : ∀ z ∈ [xl,yl,xr,yr],
        z ≠ q ∧ z ≠ p ∧ z ∉ l ∧ z ∉ r ∧ z ∉ a.word ∧ z ∉ b.word := by
      intro z hz
      have hz6 : z ∈ [p,q,xl,yl,xr,yr] := mem_cons_of_mem _ (mem_cons_of_mem _ hz)
      have hne : z ≠ q ∧ z ≠ p := by
        have hn := (nodup_cons.mp h6)
        have hn' := (nodup_cons.mp hn.2).1
        exact ⟨fun he => hn' (he ▸ hz),fun he => hn.1 (mem_cons_of_mem _ (he ▸ hz))⟩
      have hnr : ¬ (z ∈ l ∨ z ∈ r) :=
        fun h => (by simp [hne.1,hne.2] : z ∉ [p,q]) (hout z (.inl hz6) h)
      refine ⟨hne.1,hne.2,fun h => hnr (.inl h),fun h => hnr (.inr h),?_,?_⟩
      · intro h
        exact (mem_word a h).elim (fun e => h6ab z hz6 z (mem_append.mpr (.inl e)) rfl)
          (fun e => hd6 hz6 (hca e))
      · intro h
        exact (mem_word b h).elim (fun e => h6ab z hz6 z (mem_append.mpr (.inr e)) rfl)
          (fun e => hd6 hz6 (hcb e))

    have outer : ∀ z ∈ a.markers ++ b.markers,
        z ∉ [p,q,xl,yl,xr,yr] ∧ z ∉ l ∧ z ∉ r := by
      intro z hz
      have hnone : z ∉ [p,q,xl,yl,xr,yr] := fun h => h6ab z h z hz rfl
      have hnot : z ∉ [p,q] := by
        simp at hnone ⊢
        exact ⟨hnone.1,hnone.2.1⟩
      have hh := hout z (.inr (mem_append.mp hz))
      exact ⟨hnone,fun h => hnot (hh (.inl h)),fun h => hnot (hh (.inr h))⟩
    have fxl := fresh xl (by simp)
    have fyl := fresh yl (by simp)
    have fxr := fresh xr (by simp)
    have fyr := fresh yr (by simp)
    simp only [nodup_cons,mem_cons,not_mem_nil] at h6
    refine ⟨delim_mask hp hq (hd6 (by simp)) (hd6 (by simp)),
      private_mask hxl hyl (hd6 (by simp)) (hd6 (by simp)) ?_ ?_ ?_,
      private_mask hxr hyr (hd6 (by simp)) (hd6 (by simp)) ?_ ?_ ?_,
      ia ha hda hca hsa ?_,ib hb hdb hcb hsb ?_⟩
    · clear * - h6; grind
    · clear * - h6 fxl
      simp only [mem_child,mem_append,mem_cons,not_mem_nil]
      grind
    · clear * - h6 fyl
      simp only [mem_child,mem_append,mem_cons,not_mem_nil]
      grind
    · clear * - h6; grind
    · clear * - h6 fxr
      simp only [mem_child,mem_append,mem_cons,not_mem_nil]
      grind
    · clear * - h6 fyr
      simp only [mem_child,mem_append,mem_cons,not_mem_nil]
      grind

    · intro z hz he
      have ho := outer z (mem_append.mpr (.inl hz))
      have hn : z ∉ b.word := fun h =>
        (mem_word b h).elim (fun h => hab z hz z h rfl) (fun h => hda hz (hcb h))
      clear * - ho hn he
      simp only [mem_child,mem_enter,Views.leave,mem_append,mem_cons,not_mem_nil] at he ho
      grind
    · intro z hz he
      have ho := outer z (mem_append.mpr (.inr hz))
      have hn : z ∉ a.word := fun h =>
        (mem_word a h).elim (fun h => hab z h z hz rfl) (fun h => hdb hz (hca h))
      clear * - ho hn he
      simp only [mem_child,mem_enter,Views.leave,mem_append,mem_cons,not_mem_nil] at he ho
      grind

/-- A globally private labelling supplies all the projections and
contextual freshness assertions, even for an unbalanced tree. -/
theorem private_well {t : Tree α} (h : t.markers.Nodup)
    (hd : t.markers.Disjoint t.menu.flatten) :
    ∃ F : Views α, F.Well 0 t [] [] := by
  obtain ⟨g,hg⟩ := assign (tagged t 0) (by rw [keys]; exact h)
  exact ⟨views g t.menu.flatten, tagged_well t h hd (fun _ h => h) hg (by simp)⟩

end SameGame.Selector.Tree
