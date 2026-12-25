module

public import SameGame.Contacts
public import SameGame.Slices
public import SameGame.Contraction

@[expose] public section

/-! # Signed tokens and cut intervals in a command sequence -/

namespace SameGame.Commands
open Graph Contacts
open Fan (Plane Edges neighbors mem_neighbors)
open Contraction (contracted index_lt)

variable {q : Axes} {xs : List (Token q)} {a b : Token q}
variable {s t : Cut} {i j k n : ℕ} {E R : Edges}

abbrev Name := Sum Vertex Mark
abbrev Letter := Name × ℕ

def Token.name : Token q → Name
  | .beginS v | .endS v => .inl v
  | .quiet i p => .inl (i,zeroR p)
  | @Token.push _ i _ _ l _ | @Token.pop _ i _ _ l _ => .inr (.ordinary i l)
  | .plus | .minus => .inr .reset

def Token.sign : Token q → Bool
  | .beginS _ | .push .. | .plus => true
  | _ => false

theorem opp_of_sign (hn : a.name = b.name) (hs : a.sign ≠ b.sign) : Opp a b := by
  cases a <;> cases b <;> simp [Token.name, Token.sign] at hn hs
  all_goals first
    | cases hn; constructor
    | obtain ⟨rfl,rfl⟩ := hn; constructor

def Token.atOffset (a : Token q) (i : ℕ) : Letter :=
  (a.name, if a.sign then i else 399-i)

def Token.image (a : Token q) : List Letter := (List.range 400).map a.atOffset
def render (xs : List (Token q)) := xs.flatMap Token.image

@[simp] theorem Token.image_length (a : Token q) : a.image.length = 400 := by
  simp [Token.image]

@[simp] theorem render_length (xs : List (Token q)) : (render xs).length = xs.length * 400 :=
  length_uniform Token.image_length xs

theorem render_at (hi : i < xs.length) (hj : j < 400) :
    (render xs)[i*400+j]? = some (xs[i].atOffset j) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a ys ih =>
    cases i with
    | zero =>
      rw [render,List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_append_left
        (by simpa using hj), Token.image, List.getElem?_map, List.getElem?_range hj]
      rfl
    | succ i =>
      rw [render,List.flatMap_cons,List.getElem?_append_right
        (by rw [Token.image_length, Nat.succ_mul]; omega), Token.image_length,
        Nat.succ_mul, show i*400+400+j-400=i*400+j by omega]
      exact ih (by simpa using hi)

/-- Half-open windows. -/
def part {α : Type} (w : List α) (i j : ℕ) := (w.drop i).take (j-i)

theorem part_split {α : Type} (w : List α) (h : i ≤ j) (h' : j ≤ k) :
    part w i k = part w i j ++ part w j k := by
  unfold part
  rw [show k-i = (j-i)+(k-j) by omega, List.take_add, List.drop_drop, show i+(j-i)=j by omega]

theorem part_one {α : Type} {w : List α} (hi : i < w.length) :
    part w i (i+1) = [w[i]] := by
  unfold part
  rw [List.drop_eq_getElem_cons hi]
  rw [show i+1-i = 1 by omega]; rfl

theorem part_ends {α : Type} {w : List α} (lt : i < j) (hj : j < w.length) :
    part w i (j+1) = w[i] :: (part w (i+1) j ++ [w[j]]) := by
  have hi : i < w.length := by omega
  rw [part_split w (show i ≤ i+1 by omega) (show i+1 ≤ j+1 by omega),
      part_one hi, part_split w (show i+1 ≤ j by omega) (show j ≤ j+1 by omega),
      part_one hj]
  rfl

def atCut (xs : List (Token q)) (t : Cut) (i : ℕ) :=
  if hi : i < xs.length then xs[i].before else t

theorem Tape.cut_begin (h : Tape s xs t) : atCut xs t 0 = s := by
  cases h <;> simp [atCut]

theorem Tape.dropped (h : Tape s xs t) (i : ℕ) : Tape (atCut xs t i) (xs.drop i) t := by
  induction h generalizing i with
  | nil => simp [atCut]; exact .nil _
  | @cons s xs a h ih =>
    cases i with
    | zero => rw [Tape.cut_begin (.cons a h),List.drop_zero]; exact .cons a h
    | succ i => simpa [atCut] using ih i

theorem Tape.taken (h : Tape s xs t) (i : ℕ) : Tape s (xs.take i) (atCut xs t i) := by
  induction h generalizing i with
  | nil => simp [atCut]; exact .nil _
  | @cons s xs a h ih =>
    cases i with
    | zero => rw [Tape.cut_begin (.cons a h),List.take_zero]; exact .nil _
    | succ i => simpa [atCut] using Tape.cons a (ih i)

theorem Tape.window (h : Tape s xs t) (le : i ≤ j) :
    Tape (atCut xs t i) (part xs i j) (atCut xs t j) := by
  have ht := (h.dropped i).taken (j-i)
  have e : atCut (xs.drop i) t (j-i) = atCut xs t j := by
    unfold atCut
    simp only [List.length_drop]
    split <;> split <;> first
      | simp only [List.getElem_drop]; congr 2; omega
      | rfl
      | omega
  rw [e] at ht
  exact ht

theorem degree_of_total {x : ℕ} (h : Plane (render xs).length E)
    (plane : Plane xs.length (contracted 400 E))
    (mono : ∀ {i j}, E i j → (render xs)[i]? = (render xs)[j]?)
    (total : ∀ i, i < 400 → ∃ r, E (x*400+i) r)
    (hx : x < xs.length)
    (same : ∀ y (hy : y < xs.length), contracted 400 E x y → xs[x].sign = xs[y].sign) :
    400 ≤ (neighbors xs.length (contracted 400 E) x).card := by
  have ex (i : ℕ) (hi : i < 400) :
      ∃ y, contracted 400 E x y ∧ E (x*400+i) (y*400+i) := by
    obtain ⟨r,hr⟩ := total i hi
    obtain ⟨_,hr',hn⟩ := h.bounds hr
    rw [render_length] at hr'
    let y := r / 400
    let j := r % 400
    have hy : y < xs.length := by unfold y; omega
    have hj : j < 400 := by unfold j; omega
    have eq : r = y*400+j := by unfold y j; omega
    rw [eq] at hr hn
    have hh := mono hr
    rw [render_at hx hi, render_at hy hj, Option.some.injEq] at hh
    have m := congrArg Prod.snd hh
    change (if xs[x].sign then i else 399-i) = (if xs[y].sign then j else 399-j) at m
    have ne : x ≠ y := by
      intro eq'
      have se : xs[x].sign = xs[y].sign := by subst x; rfl
      rw [se] at m
      split at m <;> omega
    have ct : contracted 400 E x y := ⟨ne,i,hi,j,hj,hr⟩
    rw [same y hy ct] at m
    have ji : j = i := by split at m <;> omega
    rw [ji] at hr
    exact ⟨y,ct,hr⟩
  have ex' (i : ℕ) : ∃ y, i < 400 → contracted 400 E x y ∧ E (x*400+i) (y*400+i) := by
    by_cases hi : i < 400
    · obtain ⟨y,h⟩ := ex i hi
      exact ⟨y,fun _ => h⟩
    · exact ⟨0,fun lt => False.elim (hi lt)⟩
  choose f hf using ex'
  have inj (i j : ℕ) (hij : i < j) (hj : j < 400) (eq : f i = f j) : False := by
    obtain ⟨⟨ne,_⟩,he⟩ := hf i (by omega)
    have hh := (hf j hj).2
    rw [← eq] at hh
    by_cases lt : x < f i
    · exact h.nc he hh (by omega) (by omega) (by omega)
    · exact h.nc (h.symm he) (h.symm hh) (by omega) (by omega) (by omega)
  have eqcard : ((Finset.range 400).image f).card = 400 := by
    rw [Finset.card_image_iff.mpr, Finset.card_range]
    intro i hi j hj heq
    change i ∈ Finset.range 400 at hi
    change j ∈ Finset.range 400 at hj
    rw [Finset.mem_range] at hi hj
    rcases Nat.lt_trichotomy i j with lt|e|gt
    · exact False.elim (inj i j lt hj heq)
    · exact e
    · exact False.elim (inj j i gt hi heq.symm)
  conv_lhs => rw [← eqcard]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
  exact (mem_neighbors plane).mpr
    (hf i (Finset.mem_range.mp hi)).1

theorem degree_of_full {x : ℕ} (h : Cover (render xs) E) (hx : x < xs.length)
    (same : ∀ y (hy : y < xs.length), contracted 400 E x y → xs[x].sign = xs[y].sign) :
    400 ≤ (neighbors xs.length (contracted 400 E) x).card := by
  exact degree_of_total ⟨h.bounds,h.symm,h.nc⟩ (Contraction.plane h (render_length xs))
    h.mono (fun i hi => h.total (x*400+i) (by rw [render_length]; omega)) hx same

/-- An actual inter-token chord between unlike signs forces matching types. -/
theorem opp_of_edge (h : Cover (render xs) E)
    (hi : i < xs.length) (hj : j < xs.length)
    (he : contracted 400 E i j) (hs : xs[i].sign ≠ xs[j].sign) : Opp xs[i] xs[j] := by
  obtain ⟨_,_,ha,_,hb,edge⟩ := he
  have hc := h.mono edge
  rw [render_at hi ha,render_at hj hb,Option.some.injEq] at hc
  exact opp_of_sign (congrArg Prod.fst hc) hs

end SameGame.Commands
