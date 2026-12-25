module

public import SameGame.TokenGame

@[expose] public section

/-!
# The complete-token lower bound for arbitrary command lists

The induction in `whole_chain` runs over the number of whole tokens. Each
contact between distinct tokens of opposite sign extends to a winning
interval of whole tokens by putting back matching pairs at the ends.
The predicate `chosen` retains the proper subintervals so that the
induction hypothesis and `Valid.of_chain` can be applied to them.

The fan argument in `Contacts` covers every interior token by these
intervals. An uncovered endpoint has too few neighbors to avoid an
opposite-sign contact. Its contact must span the entire list. The final
case distinction in `DiagramLemma` uses this observation to recover the
outer pair or rule out exactly one uncovered endpoint.
-/

namespace SameGame.Commands
open Graph Contacts
open Fan (Plane Edges neighbors mem_neighbors)
open Contraction (contracted index_lt)

variable {q : Axes} {xs : List (Token q)} {a b : Token q}
variable {s t : Cut} {i j k n : ℕ} {E R : Edges}

theorem part_decomp {α : Type} (w : List α) (h : i ≤ j) :
    w.take i ++ part w i j ++ w.drop j = w := by
  unfold part
  rw [List.append_assoc, show w.drop j = (w.drop i).drop (j-i) by
    rw [List.drop_drop, show i+(j-i) = j by omega], List.take_append_drop,
    List.take_append_drop]

theorem render_part (xs : List (Token q)) (h : i ≤ j) (hj : j ≤ xs.length) :
    part (render xs) (i*400) (j*400) = render (part xs i j) := by
  have eq : render xs = render (xs.take i) ++ render (part xs i j) ++ render (xs.drop j) := by
    unfold render
    rw [← List.flatMap_append, ← List.flatMap_append, part_decomp xs h]
  have h₁ : (render (xs.take i)).length = i * 400 := by
    simp only [render_length, List.length_take]; omega
  have h₂ : (render (part xs i j)).length = j*400-i*400 := by
    simp only [render_length,part,List.length_take,List.length_drop]; omega
  unfold part
  rw [eq,List.append_assoc]
  rw [← h₂,← h₁,List.drop_left,List.take_left]
  rfl

private theorem extend {α : Type} {w : List α} {l r : ℕ} (hr : r ≤ w.length)
    (hl : l+i ≤ r-i) (pos : i ≤ r)
    (hm : ∀ t, t < i → w[l+t]? = w[r-1-t]?)
    (hw : Win (part w (l+i) (r-i))) : Win (part w l r) := by
  induction i with
  | zero => simpa using hw
  | succ i ih =>
    apply ih (by omega) (by omega) (fun t ht => hm t (by omega))
    have lt : l+i < r-1-i := by omega
    have hri : r-1-i < w.length := by omega
    have he := hm i (by omega)
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem hri,Option.some.injEq] at he
    rw [show r-i = r-1-i+1 by omega, part_ends lt hri]
    rw [show l+i.succ=l+i+1 by omega,show r-i.succ=r-1-i by omega] at hw
    rw [← he]
    have hh : Win [w[l+i],w[l+i]] := by
      simpa [List.replicate_succ] using Win.run w[l+i] 0
    exact hw.insert [w[l+i]] [w[l+i]] hh

private theorem offset_match {x y : ℕ} (hx : x < 400) (hy : y < 400)
    (eq : a.atOffset x = b.atOffset y) (hs : a.sign ≠ b.sign) :
    x+y = 399 ∧ ∀ i < 400, a.atOffset i = b.atOffset (399-i) := by
  have hh := congrArg Prod.fst eq
  change a.name = b.name at hh
  have hi := congrArg Prod.snd eq
  change (if a.sign then x else 399-x) = (if b.sign then y else 399-y) at hi
  cases sa : a.sign <;> cases sb : b.sign <;>
    simp [sa,sb,Token.atOffset,hh] at hi hs ⊢ <;> first | omega | constructor <;> intros <;> omega

/-- Complete both partially matched end tokens. The closed middle interval
is used so that a triple's third point is harmless. -/
theorem complete_of_closed
    (mono : ∀ {i j}, E i j → (render xs)[i]? = (render xs)[j]?)
    (closed : ∀ {i j}, i < j → E i j → Win (part (render xs) i (j+1)))
    (hi : i < xs.length) (hj : j < xs.length) (lt : i < j)
    (he : contracted 400 E i j) (hs : xs[i].sign ≠ xs[j].sign) :
    Win (render (part xs i (j+1))) := by
  obtain ⟨_,x,hx,y,hy,hxy⟩ := he
  have hc' := mono hxy
  rw [render_at hi hx,render_at hj hy,Option.some.injEq] at hc'
  obtain ⟨sum,mir⟩ := offset_match hx hy hc' hs
  have hwin := closed (by omega) hxy
  rw [← render_part xs (by omega) hj]
  apply extend (i := x) (by rw [render_length]; omega) (by omega) (by omega)
  · intro t ht
    rw [show (j+1)*400-1-t = j*400+(399-t) by omega,
      render_at hi (show t < 400 by omega), render_at hj (show 399-t < 400 by omega),
      mir t (by omega)]
  · rw [show (j+1)*400-x = j*400+y+1 by omega]
    exact hwin

theorem complete (hc : Cover (render xs) E)
    (hi : i < xs.length) (hj : j < xs.length) (lt : i < j)
    (he : contracted 400 E i j) (hs : xs[i].sign ≠ xs[j].sign) :
    Win (render (part xs i (j+1))) := by
  exact complete_of_closed hc.mono hc.closed_interval hi hj lt he hs

theorem part_short (short : (edges xs).length < limit q) (le : i ≤ j) :
    (edges (part xs i j)).length < limit q := by
  have sh := short
  rw [← part_decomp xs le,edges_append,edges_append,List.length_append,List.length_append] at sh
  omega

abbrev Accepts (xs : List (Token q)) (t : Cut) (R : Edges) :=
  ∀ i j, R i j →
    Valid (atCut xs t i) (part xs i (j+1)) (atCut xs t (j+1))

theorem tiling_to_chain (ho : ∀ i j, R i j → i < j)
    (hv : Accepts xs t R) (til : Tiling R i j k) :
    i ≤ j ∧ Chain (atCut xs t i) (part xs i j) (atCut xs t j) k := by
  induction til with
  | empty => exact ⟨le_rfl, by simp [part]; exact .nil _⟩
  | @cons a b c n h _ ih =>
    have := ho _ _ h
    obtain ⟨le,hc⟩ := ih
    refine ⟨by omega,?_⟩
    rw [part_split xs (by omega : a ≤ b+1) le]
    exact .cons (hv a b h) hc

theorem accepted_diagram (plane : Plane xs.length E)
    (ho : ∀ i j, R i j → i < j) (hsub : ∀ i j, R i j → E i j)
    (hv : Accepts xs t R) : Diagram xs.length E R where
  plane := plane
  order := ho
  subset := hsub
  nine _ _ _ til := (tiling_to_chain ho hv til).2.le_nine
  noTouch i j k h₁ h₂ := by
    have end1 := hv i j h₁
    have start2 := hv j k h₂
    have last : ∀ {s t : Cut} {xs : List (Token q)} {a : Token q},
        Valid s (xs ++ [a]) t → a.mayEnd = true := by
      intro s t w a v
      have vv := Chain.cons v (Chain.nil _)
      rw [List.append_nil] at vv
      exact vv.last
    have first : ∀ {s t : Cut} {xs : List (Token q)} {a : Token q},
        Valid s (a::xs) t → a.mayStart = true := by
      intro s t w a v
      have vv := Chain.cons v (Chain.nil _)
      rw [List.append_nil] at vv
      exact vv.first
    have hj := (plane.bounds (hsub _ _ h₁)).2.1
    have hk := (plane.bounds (hsub _ _ h₂)).2.1
    rw [part_split xs (ho i j h₁).le (by omega : j ≤ j+1),part_one hj] at end1
    rw [part_ends (ho j k h₂) hk] at start2
    have ha := last end1
    have hb := first start2
    generalize xs[j] = a at ha hb
    cases a <;> contradiction

def chosen (xs : List (Token q)) (E : Edges) (i j : ℕ) : Prop :=
  ∃ hi : i < xs.length, ∃ hj : j < xs.length,
    i < j ∧ contracted 400 E i j ∧ xs[i].sign ≠ xs[j].sign ∧ j-i+1 < xs.length

theorem chosen_order (xs : List (Token q)) (E : Edges) :
    ∀ i j, chosen xs E i j → i < j :=
  fun _ _ h => h.choose_spec.choose_spec.1

theorem chosen_sub (xs : List (Token q)) (E : Edges) :
    ∀ i j, chosen xs E i j → contracted 400 E i j :=
  fun _ _ h => h.choose_spec.choose_spec.2.1

private theorem opposite_if_uncovered {x : ℕ} (hc : Cover (render xs) E)
    (h : Diagram xs.length (contracted 400 E) (chosen xs E))
    (int : ∀ v, 0 < v → v+1 < xs.length → Covered (chosen xs E) v)
    (hlen : 2 ≤ xs.length) (hx : x < xs.length) (un : ¬ Covered (chosen xs E) x) :
    Opp (xs[0]'(by omega)) (xs[xs.length-1]'(by omega)) := by
  have low := h.endpoint hlen int un
  have diff : ∃ y, ∃ hy : y < xs.length, contracted 400 E x y ∧ xs[x].sign ≠ xs[y].sign := by
    by_contra hn
    have same : ∀ y (hy : y < xs.length), contracted 400 E x y → xs[x].sign = xs[y].sign := by
      intro y hy edge
      by_contra bad
      exact hn ⟨y,hy,edge,bad⟩
    have := degree_of_full hc hx same
    omega
  obtain ⟨y,hy,e,d⟩ := diff
  have ne := e.1
  by_cases lt : x < y
  · have whole : ¬ y-x+1 < xs.length :=
      fun hs => un ⟨x,y,⟨hx,hy,lt,e,d,hs⟩,le_rfl,lt.le⟩
    have x0 : x = 0 := by omega
    have yn : y = xs.length-1 := by omega
    subst x y
    exact opp_of_edge hc hx hy e d
  · have ce := h.plane.symm e
    have whole : ¬ x-y+1 < xs.length :=
      fun hs => un ⟨y,x,⟨hy,hx,by omega,ce,Ne.symm d,hs⟩,by omega,le_rfl⟩
    have y0 : y = 0 := by omega
    have xn : x = xs.length-1 := by omega
    subst x y
    exact opp_of_edge hc hy hx ce (Ne.symm d)

theorem interior_degree {v : ℕ} (hc : Cover (render xs) E)
    (hv : 0 < v) (hv' : v+1 < xs.length) (un : ¬ Covered (chosen xs E) v) :
    39 ≤ (neighbors xs.length (contracted 400 E) v).card := by
  have hx : v < xs.length := by omega
  refine le_trans (by decide : 39 ≤ 400) (degree_of_full hc hx ?_)
  intro y hy e
  by_contra h
  have ne := e.1
  by_cases lt : v < y
  · exact un ⟨v,y,⟨hx,hy,lt,e,h,by omega⟩,le_rfl,lt.le⟩
  · have rev := (Contraction.plane hc (render_length xs)).symm e
    exact un ⟨y,v,⟨hy,hx,by omega,rev,Ne.symm h,by omega⟩,by omega,le_rfl⟩

theorem Tape.at_after (h : Tape s xs t) (hi : i < xs.length) :
    atCut xs t (i+1) = xs[i].after := by
  have g := h.window (le := Nat.le_succ i)
  rw [part_one hi] at g
  exact Tape.right (xs := []) g

theorem at_before (t : Cut) (hi : i < xs.length) : atCut xs t i = xs[i].before := by
  simp [atCut,hi]

theorem at_end (xs : List (Token q)) (t : Cut) : atCut xs t xs.length = t := by
  simp [atCut]

theorem DiagramLemma (crt : CRT q) (tap : Tape s xs t) (short : (edges xs).length < limit q)
    (hc : Cover (render xs) E) (acc : Accepts xs t (chosen xs E)) :
    ∃ k, Chain s xs t k := by
  let n := xs.length
  let S := chosen xs E
  have plane := Contraction.plane hc (render_length xs)
  have dia := accepted_diagram plane (chosen_order xs E) (chosen_sub xs E) acc
  have int := dia.interior (fun _ a b c => interior_degree hc a b c)
  by_cases zero : xs.length = 0
  · have : xs = [] := List.length_eq_zero_iff.mp zero
    subst xs; have e := tap.empty; subst t
    exact ⟨0,.nil _⟩
  by_cases one : xs.length = 1
  · have high := degree_of_full hc (show 0 < xs.length by omega) (by
      intro y hy ey
      have : y = 0 := by omega
      subst y; rfl)
    have low : neighbors xs.length (contracted 400 E) 0 = ∅ := by
      ext y
      rw [mem_neighbors plane]
      have hne : ¬ contracted 400 E 0 y := by
        intro hy
        obtain ⟨_,b,e⟩ := plane.bounds hy
        omega
      simp [hne]
    rw [low,Finset.card_empty] at high
    omega
  have hn : 2 ≤ xs.length := by omega
  let j := xs.length - 1
  have hj : j < xs.length := by unfold j; omega
  have h0 : 0 < j := by unfold j; omega
  have hj' : j+1 = xs.length := by unfold j; omega
  have left : Clean S 0 := by intro _ _ _ _; omega
  have right : Clean S (j+1) := by
    intro u v h _ _
    have := (plane.bounds (dia.subset _ _ h)).2.1
    omega
  have left' (u : ¬ Covered S 0) : Clean S 1 := by
    intro a b hab e _
    exact u ⟨a,b,hab,by omega,Nat.zero_le _⟩
  have right' (u : ¬ Covered S j) : Clean S j := by
    intro a b hab e f
    exact u ⟨a,b,hab,e.le,f⟩
  have fill {i k : ℕ} (le : i ≤ k) (l : Clean S i) (r : Clean S k)
      (cov : ∀ x, i ≤ x → x < k → Covered S x) :
      ∃ d, Chain (atCut xs t i) (part xs i k) (atCut xs t k) d := by
    obtain ⟨d,til⟩ := dia.tile le l r cov
    exact ⟨d,(tiling_to_chain dia.order acc til).2⟩
  have full : part xs 0 (j+1) = xs := by simp [part,hj']
  have fullcut : atCut xs t (j+1) = t := by rw [hj',at_end]
  have enda : s = xs[0].before := by rw [← tap.cut_begin,at_before]
  have endb : t = xs[j].after := by rw [← fullcut]; exact tap.at_after hj
  by_cases hl : Covered S 0
  · by_cases hr : Covered S j
    · obtain ⟨d,w⟩ := fill (by omega) left right (by
        intro x _ hx
        by_cases a : x = 0
        · subst x; exact hl
        by_cases b : x = j
        · subst x; exact hr
        exact int x (by omega) (by omega))
      rw [tap.cut_begin,full,fullcut] at w
      exact ⟨_,w⟩
    · obtain ⟨d,w⟩ := fill (by omega) left (right' hr) (by
        intro x _ hx
        by_cases a : x = 0
        · subst x; exact hl
        exact int x (by omega) (by omega))
      rw [part_split xs (by omega : 0 ≤ 1) h0,part_one (by omega),tap.cut_begin,
          at_before t hj,enda] at w
      exact False.elim (no_right_uncovered (opposite_if_uncovered hc dia int hn hj hr) w)
  · have opp : Opp xs[0] xs[j] := opposite_if_uncovered hc dia int hn (by omega : 0 < xs.length) hl
    by_cases hr : Covered S j
    · obtain ⟨d,w⟩ := fill (by omega) (left' hl) right (by
        intro x lx hx
        by_cases b : x = j
        · subst x; exact hr
        exact int x (by omega) (by omega))
      rw [part_split xs h0 (Nat.le_succ j),part_one hj,tap.at_after (by omega : 0 < xs.length),
          fullcut] at w
      have w' : Chain xs[0].after (part xs 1 j ++ [xs[j]]) xs[j].after d := endb ▸ w
      exact False.elim (no_left_uncovered opp w')
    · obtain ⟨d,w⟩ := fill h0 (left' hl) (right' hr)
        (fun x lx hx => int x lx (by omega))
      rw [tap.at_after (by omega : 0 < xs.length),at_before t hj] at w
      have v := Valid.of_interior crt (part_short short h0) opp w
      rw [← part_ends h0 hj, full, ← enda, ← endb] at v
      exact ⟨1,by simpa using Chain.cons v (Chain.nil _)⟩

theorem whole_chain (crt : CRT q) (tap : Tape s xs t) (short : (edges xs).length < limit q)
    (hwin : Win (render xs)) : ∃ k, Chain s xs t k := by
  generalize len : xs.length = n
  induction n using Nat.strongRecOn generalizing xs s t with
  | ind n ih =>
    obtain ⟨E,hc⟩ := hwin.cover
    apply DiagramLemma crt tap short hc
    rintro i j ⟨hi,hj,lt,edge,diff,small⟩
    have strict : (part xs i (j+1)).length < n := by
      simp only [part,List.length_take,List.length_drop]; omega
    have sub := tap.window (show i ≤ j+1 by omega)
    have hs := part_short short (show i ≤ j+1 by omega)
    have hw := complete hc hi hj lt edge diff
    obtain ⟨_,chain⟩ := ih _ strict sub hs hw rfl
    rw [part_ends lt hj] at chain ⊢
    exact Valid.of_chain (opp_of_edge hc hi hj edge diff) chain

/-- Lemma 7(ii). Every nonempty tape of whole commands needs at least
the claimed number of commands (one emitted edge per command) to win. -/
theorem no_short_commands (crt : CRT q) (tap : Tape .outside xs .outside)
    (hne : xs ≠ []) (short : (edges xs).length < limit q) : ¬ Win (render xs) := by
  intro hw
  obtain ⟨_,chain⟩ := whole_chain crt tap short hw
  exact (chain.not_outside hne).1 rfl

end SameGame.Commands
