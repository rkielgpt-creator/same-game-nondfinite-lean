module

public import SameGame.Graph

@[expose] public section

/-!
# Commands, whole-token intervals and covered endpoints

A token carries the underlying occurrence of its directed edge as an
annotation. The annotation checks which token sequences actually occur.
It is *ignored* when testing whether two tokens have opposite signs and the
same type. The relation `Opp` below implements this latter test.

Cuts also remember the location in a command. In particular the end token
of a silent command records its edge, so a succession of seams counts all
the silent edges between them. These conventions let us work directly with
paths on the original directed graph, retaining their entire edge lists.
-/

namespace SameGame.Commands
open SameGame.Graph

inductive Token (q : Axes) where
  | beginS (s : Vertex)
  | endS (s : Vertex)
  | quiet (i : Bool) (p : Axes)
  | push (i : Bool) {s t : State} {l : Label} (op : Open s l t)
  | pop (i : Bool) {s t : State} {l : Label} (cl : Close s l t)
  | plus
  | minus

inductive Cut where
  | outside
  | pre (s : Vertex)
  | post (s : Vertex)

variable {q : Axes}

def Token.before : Token q → Cut
  | .beginS _ => .outside
  | .endS s => .post s
  | .quiet i p => .pre (i, zeroL p)
  | @Token.push _ i s _ _ _ | @Token.pop _ i s _ _ _ => .pre (i,s)
  | .plus => .pre (false, exit q)
  | .minus => .pre (true, exit q)

def Token.after : Token q → Cut
  | .beginS s => .pre s
  | .endS _ | .quiet .. => .outside
  | @Token.push _ i _ t _ _ | @Token.pop _ i _ t _ _ => .post (i,t)
  | .plus => .post (true, entry q)
  | .minus => .post (false, entry q)

def Token.emit : Token q → List Edge
  | .beginS _ | .endS _ => []
  | .quiet i p => [.epsilon (i, zeroL p) (i, zeroR p)]
  | @Token.push _ i s t l _ => [.push (i,s) (.ordinary i l) (i,t)]
  | @Token.pop _ i s t l _ => [.pop (i,s) (.ordinary i l) (i,t)]
  | .plus => [plusZ q]
  | .minus => [minusZ q]

def edges (xs : List (Token q)) := xs.flatMap Token.emit

@[simp] theorem edges_append (xs ys : List (Token q)) :
    edges (xs ++ ys) = edges xs ++ edges ys := List.flatMap_append

@[simp] theorem edges_cons (x : Token q) (xs : List (Token q)) :
    edges (x :: xs) = x.emit ++ edges xs := rfl

inductive Tape : Cut → List (Token q) → Cut → Prop where
  | nil (c : Cut) : Tape c [] c
  | cons {s : Cut} {xs : List (Token q)} (a : Token q) :
    Tape a.after xs s → Tape a.before (a::xs) s

theorem Tape.join {s u t : Cut} {xs ys : List (Token q)}
    (h : Tape s xs u) (j : Tape u ys t) : Tape s (xs ++ ys) t := by
  induction h with
  | nil => exact j
  | cons a _ ih => exact .cons a (ih j)

theorem Tape.left {s t : Cut} {xs : List (Token q)} {a : Token q}
    (h : Tape s (a::xs) t) : s = a.before := by cases h; rfl

theorem Tape.empty {s t : Cut} (h : @Tape q s [] t) : t = s := by cases h; rfl

theorem Tape.right {s t : Cut} {xs : List (Token q)} {a : Token q}
    (h : Tape s (xs ++ [a]) t) : t = a.after := by
  induction xs generalizing s with
  | nil =>
    cases h with
    | cons _ h => exact h.empty
  | cons _ _ ih =>
    cases h with
    | cons _ h => exact ih h

theorem Tape.one (a : Token q) : Tape a.before [a] a.after := .cons a (.nil _)

/-- Opening and closing tokens of a matched type need not come from
compatible edges. Path compatibility is a conclusion below. -/
inductive Opp : Token q → Token q → Prop where
  | state (s : Vertex) : Opp (.beginS s) (.endS s)
  | stateQ (i : Bool) (p : Axes) : Opp (.beginS (i, zeroR p)) (.quiet i p)
  | seam (s : Vertex) : Opp (.endS s) (.beginS s)
  | seamQ (i : Bool) (p : Axes) : Opp (.quiet i p) (.beginS (i, zeroR p))
  | par (i : Bool) {s u v t : State} {l : Label} (op : Open s l u) (cl : Close v l t) :
    Opp (.push i op) (.pop i cl)
  | rev (i : Bool) {s u v t : State} {l : Label} (cl : Close s l u) (op : Open v l t) :
    Opp (.pop i cl) (.push i op)
  | resets : Opp .plus .minus
  | backwards : Opp .minus .plus

/-- A valid interval is a state seam or a reset-free balanced path
between an ordinary opening and a closing of the same type. -/
inductive Valid : Cut → List (Token q) → Cut → Prop where
  | seam (s : Vertex) : Valid (.post s) [.endS s, .beginS s] (.pre s)
  | silent (i : Bool) (p : Axes) :
    Valid (.pre (i,zeroL p)) [.quiet i p, .beginS (i,zeroR p)] (.pre (i,zeroR p))
  | par (i : Bool) {s u v t : State} {l : Label} (op : Open s l u) (cl : Close v l t)
      (xs : List (Token q)) :
    Tape (.pre (i,s)) (.push i op :: (xs ++ [.pop i cl])) (.post (i,t)) →
    Path q false (i,s) (edges (.push i op :: (xs ++ [.pop i cl]))) (i,t) →
    Valid (.pre (i,s)) (.push i op :: (xs ++ [.pop i cl])) (.post (i,t))

inductive Chain : Cut → List (Token q) → Cut → Nat → Prop where
  | nil (s : Cut) : Chain s [] s 0
  | cons {s u t : Cut} {xs ys : List (Token q)} {k : Nat} :
    Valid s xs u → Chain u ys t k → Chain s (xs ++ ys) t (k+1)

theorem Valid.tape {s t : Cut} {xs : List (Token q)} (h : Valid s xs t) :
    Tape s xs t := by
  cases h with
  | seam s => exact .cons (.endS s) (.cons (.beginS s) (.nil _))
  | silent i p => exact .cons (.quiet i p) (.cons (.beginS _) (.nil _))
  | par _ _ _ _ tape _ => exact tape

theorem Chain.tape {s t : Cut} {xs : List (Token q)} {k : Nat} (h : Chain s xs t k) :
    Tape s xs t := by
  induction h with
  | nil => exact .nil _
  | cons v _ ih => exact v.tape.join ih

def Cut.atVertex (q : Axes) : Cut → Vertex
  | .outside => (false, entry q)
  | .pre s | .post s => s

theorem Valid.path {s t : Cut} {xs : List (Token q)} (h : Valid s xs t) :
    Path q false (s.atVertex q) (edges xs) (t.atVertex q) := by
  cases h with
  | seam s => exact .empty s
  | silent i p => exact .quiet i p
  | par _ _ _ _ _ path => exact path

theorem Chain.path {s t : Cut} {xs : List (Token q)} {k : Nat} (h : Chain s xs t k) :
    Path q false (s.atVertex q) (edges xs) (t.atVertex q) := by
  induction h with
  | nil => exact .empty _
  | cons v _ ih => rw [edges_append]; exact .join v.path ih

/-! ## A potential on cuts

The potential rises by at least one for every valid interval, even for
a seam that emits no edge. This gives the bound of nine in Lemma 6. -/

def Cut.weight : Cut → Nat
  | .outside => 0
  | .pre s => 2 * s.2.phase + 1
  | .post s => 2 * s.2.phase

theorem Cut.le_nine (s : Cut) : s.weight ≤ 9 := by
  cases s with
  | outside => exact Nat.zero_le _
  | pre s | post s => simp only [Cut.weight]; cases s.2 <;> simp [State.phase]

theorem Valid.rise {s t : Cut} {xs : List (Token q)} (h : Valid s xs t) :
    s.weight < t.weight := by
  cases h with
  | seam s => exact Nat.lt_succ_self _
  | silent i p => change 1 < 9; decide
  | @par i s u v t l op cl xs _ path =>
    have hpos : 0 < (edges (Token.push i op :: (xs ++ [Token.pop i cl]))).length := by
      simp [Token.emit]
    have hphase : s.phase < t.phase := (path.erase.2.order_phase hpos).2
    simp only [Cut.weight]
    omega

theorem Chain.rise {s t : Cut} {xs : List (Token q)} {k : Nat} (h : Chain s xs t k) :
    s.weight + k ≤ t.weight := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons v _ ih => have hv := v.rise; omega

theorem Chain.le_nine {s t : Cut} {xs : List (Token q)} {k : Nat} (h : Chain s xs t k) :
    k ≤ 9 := by
  have := h.rise
  have := t.le_nine
  omega

theorem Chain.empty_of_same {s : Cut} {xs : List (Token q)} {k : Nat}
    (h : Chain s xs s k) : xs = [] := by
  have hk : k = 0 := by have := h.rise; omega
  subst k
  cases h
  rfl

theorem Chain.not_outside {s t : Cut} {xs : List (Token q)} {k : Nat}
    (h : Chain s xs t k) (hne : xs ≠ []) : s ≠ .outside ∧ t ≠ .outside := by
  have ht : t ≠ .outside := by
    intro e
    subst t
    have hh := h.rise
    have hk : k = 0 := by simp [Cut.weight] at hh; omega
    subst k
    cases h
    exact hne rfl
  refine ⟨?_, ht⟩
  cases h with
  | nil => contradiction
  | cons v _ => cases v <;> simp

/-- Lemma 6(a). The count of emitted edges bounds the number of commands
between opposite resets, and is always at most the surrounding command count. -/
theorem Valid.of_interior {a b : Token q} {xs : List (Token q)} {k : Nat}
    (crt : CRT q) (short : (edges xs).length < limit q)
    (opp : Opp a b) (h : Chain a.after xs b.before k) :
    Valid a.before (a :: (xs ++ [b])) b.after := by
  cases opp with
  | state s =>
    have hw : 2*s.2.phase + 1 + k ≤ 2*s.2.phase := h.rise
    omega
  | stateQ i p =>
    have hw : 9+k ≤ 1 := h.rise
    omega
  | seam s =>
    rw [h.empty_of_same]
    exact .seam s
  | seamQ i p =>
    rw [h.empty_of_same]
    exact .silent i p
  | par i op cl =>
    refine .par i op cl xs (.cons _ (h.tape.join (Tape.one _))) ?_
    rw [edges_cons, edges_append]
    exact .wrap op h.path cl
  | rev i cl op =>
    have hw := h.rise
    cases cl <;> cases op <;> simp [Token.after, Token.before, Cut.weight, State.phase] at hw <;>
      omega
  | resets =>
    have base : Path q false (true, entry q) (edges xs) (true, exit q) := h.path
    exact False.elim (Nat.not_le_of_gt short (Path.minimum crt base))
  | backwards =>
    have base : Path q false (false, entry q) (edges xs) (false, exit q) := h.path
    exact False.elim (Nat.not_le_of_gt short (Path.minimum crt base))

def Token.mayStart : Token q → Bool
  | .endS _ | .quiet .. | .push .. => true
  | _ => false

def Token.mayEnd : Token q → Bool
  | .beginS _ | .pop .. => true
  | _ => false

theorem Chain.first {s t : Cut} {xs : List (Token q)} {k : Nat} {a : Token q}
    (h : Chain s (a :: xs) t k) : a.mayStart = true := by
  generalize e : a :: xs = zs at h
  cases h with
  | nil => contradiction
  | cons v _ =>
    cases v <;> simp only [List.cons_append, List.cons.injEq] at e <;> rw [e.1] <;> rfl

private theorem Chain.ends {s t : Cut} {xs : List (Token q)} {k : Nat}
    (h : Chain s xs t k) : xs = [] ∨ ∃ ys b, xs = ys ++ [b] ∧ b.mayEnd = true := by
  induction h with
  | nil => exact .inl rfl
  | @cons s u t xs ys k v _ ih =>
    apply Or.inr
    rcases ih with rfl | ⟨zs,b,eq,hb⟩
    · rw [List.append_nil]
      cases v with
      | seam s => exact ⟨[.endS s], .beginS s, rfl, rfl⟩
      | silent i p => exact ⟨[.quiet i p], .beginS _, rfl, rfl⟩
      | par i op cl xs _ _ => exact ⟨.push i op :: xs, .pop i cl, rfl, rfl⟩
    · exact ⟨xs ++ zs, b, by rw [eq, List.append_assoc], hb⟩

theorem Chain.last {s t : Cut} {xs : List (Token q)} {k : Nat} {b : Token q}
    (h : Chain s (xs ++ [b]) t k) : b.mayEnd = true := by
  rcases h.ends with e | ⟨ys,c,eq,hc⟩
  · simp at e
  · have : b = c := by simpa using congrArg List.head? (congrArg List.reverse eq)
    rw [this]
    exact hc

private theorem Chain.finish_seam {s : Vertex} {xs : List (Token q)} {k : Nat}
    (h : Chain (.post s) (.endS s :: xs) (.pre s) k) : xs = [.beginS s] := by
  generalize e : Token.endS s :: xs = zs at h
  cases h with
  | cons v h =>
    cases v with
    | seam =>
      rw [h.empty_of_same] at e
      exact (List.cons.inj e).2

private theorem Chain.finish_silent {i : Bool} {p : Axes} {xs : List (Token q)} {k : Nat}
    (h : Chain (.pre (i,zeroL p)) (.quiet i p :: xs) (.pre (i,zeroR p)) k) :
    xs = [.beginS (i,zeroR p)] := by
  generalize e : Token.quiet i p :: xs = zs at h
  generalize ht : Cut.pre (i,zeroL p) = u at h
  cases h with
  | nil => contradiction
  | cons v h =>
    cases v with
    | seam | par => simp at e
    | silent =>
      simp only [List.cons_append, List.cons.injEq, Token.quiet.injEq] at e
      obtain ⟨⟨rfl,rfl⟩,eq⟩ := e
      rw [eq, h.empty_of_same]
      rfl

/-- Lemma 6(b). Both endpoint cuts are forced by the actual occurrences. -/
theorem Valid.of_chain {s t : Cut} {a b : Token q} {xs : List (Token q)} {k : Nat}
    (opp : Opp a b) (h : Chain s (a :: (xs ++ [b])) t k) :
    Valid s (a :: (xs ++ [b])) t := by
  have hs := h.tape.left
  have ht : t = b.after := Tape.right (xs := a :: xs) h.tape
  subst s t
  have hf := h.first
  cases opp with
  | state | stateQ | rev | resets | backwards => contradiction
  | seam s =>
    rw [h.finish_seam]
    exact .seam s
  | seamQ i p =>
    rw [h.finish_silent]
    exact .silent i p
  | par i op cl => exact .par i op cl xs h.tape h.path

/-! ## The one-uncovered-end obstruction of Lemma 7

These statements concern the *covered* remainder after one token has been
removed, and allow that remainder to have any number of valid intervals. -/

theorem no_left_uncovered {a b : Token q} {xs : List (Token q)} {k : Nat}
    (opp : Opp a b) (h : Chain a.after (xs ++ [b]) b.after k) : False := by
  have he := h.last
  have hcut := (h.not_outside (by simp)).1
  cases opp with
  | state | stateQ | rev | resets | backwards => contradiction
  | seam | seamQ => exact hcut rfl
  | par i op cl =>
    have ho := h.path.erase.2.outer_eq
    cases op <;> cases cl <;> contradiction

theorem no_right_uncovered {a b : Token q} {xs : List (Token q)} {k : Nat}
    (opp : Opp a b) (h : Chain a.before (a :: xs) b.before k) : False := by
  have he := h.first
  have hcut := (h.not_outside (by simp)).2
  cases opp with
  | state | stateQ | rev | resets | backwards => contradiction
  | seam | seamQ => exact hcut rfl
  | par i op cl =>
    have ho := h.path.erase.2.outer_eq
    cases op <;> cases cl <;> contradiction

theorem no_command_chain {v : Vertex} {xs : List (Token q)} {s t : Cut} {k : Nat}
    (h : Chain s (.beginS v :: xs) t k) : False := by
  have := h.first
  contradiction

/-! ## Arithmetic for the incidence argument in the paper

The subsequent modules use the alternative fan argument from
`SameGame.Contacts`, obtaining a stronger piece count directly. -/

/-- The numerical step after contracting maximal intervals. -/
theorem incidence_zero {k v : Nat}
    (upper : v ≤ k + 2 + 9 * (k + 3)) (lower : 400 * k ≤ 8 * v) :
    k = 0 ∧ v ≤ 29 := by omega

/-- At most one piece can cross an internal boundary of a contracted interval,
and at most one piece can cross each boundary between vertices. -/
theorem piece_count {v k n : Nat} (upper : v ≤ k + 2 + 9 * (k + 3))
    (lower : 400 * k ≤ 8 * v) (cover : n ≤ v + (v-1)) : n ≤ 60 := by
  have := incidence_zero upper lower
  omega

end SameGame.Commands
