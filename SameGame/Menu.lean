module

public import SameGame.MenuNames
public import SameGame.Pieces

@[expose] public section

/-!
# Finite menu and equivalence with annotated token tapes

The finite alphabet and edge list are constructed in MenuNames and
MenuGraph. Here we encode each edge, recover the original token image
letter by letter, and apply the graph and game results to the finite menu.
-/

namespace SameGame.Menu
open Graph Commands PathWords

/-- The forward image of any token name, before finite relabeling. -/
def forward (n : Name) : List Letter := (List.range 400).map fun j => (n,j)

def raw : Tokens Letter := ⟨fun s => forward (.inl s), fun l => forward (.inr l)⟩

theorem signed {q : Axes} (a : Token q) :
    a.image = if a.sign then forward a.name else (forward a.name).reverse := by
  cases h : a.sign
  · simp only [Bool.false_eq_true, if_false]
    apply List.ext_getElem
    · simp [forward]
    intro i hi _
    rw [List.getElem_reverse]
    simp only [Token.image, List.getElem_map, Token.atOffset, h, Bool.false_eq_true, if_false,
      List.getElem_range, forward, List.length_map, List.length_range]
  · simp only [if_true, Token.image, forward]
    apply List.map_congr_left
    intro i _
    simp [Token.atOffset, h]

private def Chart (q : Axes) (e : Edge) :=
  ∃ xs : List (Token q), Tape .outside xs .outside ∧ edges xs = [e] ∧
    render xs = cmd raw e ∧ ∀ a ∈ xs, a.name ∈ names q

private theorem chart_push {q : Axes} {s t : State} {l : Label}
    (i : Bool) (op : Open s l t) (hs : s.order ∈ orders q)
    (hl : Sum.inr (.ordinary i l) ∈ names q) (ht : t.order ∈ orders q) :
    Chart q (.push (i,s) (.ordinary i l) (i,t)) := by
  refine ⟨[.beginS (i,s), .push i op, .endS (i,t)],
    .cons (.beginS (i,s)) (.cons (.push i op) (.cons (.endS (i,t)) (.nil _))), rfl, ?_, ?_⟩
  · simp [render, signed, Token.name, Token.sign, cmd, raw]
  · simpa [Token.name] using And.intro (mem_state i hs) (And.intro hl (mem_state i ht))

private theorem chart_pop {q : Axes} {s t : State} {l : Label}
    (i : Bool) (cl : Close s l t) (hs : s.order ∈ orders q)
    (hl : Sum.inr (.ordinary i l) ∈ names q) (ht : t.order ∈ orders q) :
    Chart q (.pop (i,s) (.ordinary i l) (i,t)) := by
  refine ⟨[.beginS (i,s), .pop i cl, .endS (i,t)],
    .cons (.beginS (i,s)) (.cons (.pop i cl) (.cons (.endS (i,t)) (.nil _))), rfl, ?_, ?_⟩
  · simp [render, signed, Token.name, Token.sign, cmd, raw]
  · simpa [Token.name] using And.intro (mem_state i hs) (And.intro hl (mem_state i ht))

private theorem chart_quiet {q p : Axes} (i : Bool) (hp : p ∈ orders q) :
    Chart q (.epsilon (i,zeroL p) (i,zeroR p)) := by
  refine ⟨[.beginS (i,zeroL p), .quiet i p],
    .cons (.beginS (i, zeroL p)) (.cons (.quiet i p) (.nil _)), rfl, ?_, ?_⟩
  · simp [render, signed, Token.name, Token.sign, cmd, raw]
  · simpa [Token.name] using And.intro
      (mem_state (s := zeroL p) i hp) (mem_state (s := zeroR p) i hp)

private theorem chart_plus (q : Axes) : Chart q (plusZ q) := by
  refine ⟨[.beginS (false,exit q), .plus, .endS (true,entry q)],
    .cons (.beginS (false, exit q)) (.cons (.plus) (.cons (.endS (true, entry q)) (.nil _))), rfl, ?_, ?_⟩
  · simp [render, signed, Token.name, Token.sign, cmd, raw, plusZ]
  · simpa [Token.name] using And.intro (mem_state (s := exit q) false (start q))
      (And.intro (mem_reset q) (mem_state (s := entry q) true (start q)))

private theorem chart_minus (q : Axes) : Chart q (minusZ q) := by
  refine ⟨[.beginS (true,exit q), .minus, .endS (false,entry q)],
    .cons (.beginS (true, exit q)) (.cons (.minus) (.cons (.endS (false, entry q)) (.nil _))), rfl, ?_, ?_⟩
  · simp [render, signed, Token.name, Token.sign, cmd, raw, minusZ]
  · simpa [Token.name] using And.intro (mem_state (s := exit q) true (start q))
      (And.intro (mem_reset q) (mem_state (s := entry q) false (start q)))

private theorem chart {q : Axes} {e : Edge} (h : e ∈ arcs q) : Chart q e := by
  rcases mem_arcs.mp h with ⟨i,p,hp,he⟩|rfl|rfl
  · simp only [row, ab, ac, bc, List.mem_append, mem_pair, List.mem_singleton] at he
    obtain ⟨hl,hr⟩ := permuted hp
    rcases he with ((⟨⟨x,y⟩,rfl|rfl⟩|⟨⟨x,z⟩,rfl|rfl⟩)|⟨⟨y,z⟩,rfl|rfl⟩)|rfl
    · exact chart_push i (.A p x y) hp (mem_A i y hp) hp
    · exact chart_push i (.F p x y) hp (mem_F i hp) hl
    · exact chart_pop i (.F p x z) hl (mem_F i hp) hp
    · exact chart_push i (.G p x z) hp (mem_G i hp) hr
    · exact chart_pop i (.G p y z) hr (mem_G i hp) hp
    · exact chart_pop i (.A p y z) hp (mem_A i y hp) hp
    · exact chart_quiet i hp
  · exact chart_plus q
  · exact chart_minus q

private theorem listed {q : Axes} {xs : List (Token q)}
    (hn : ∀ a ∈ xs, a.name ∈ names q) : render xs ⊆ letters q := by
  intro z hz
  obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  have hj' := List.mem_range.mp hj
  rw [mem_letters]
  refine ⟨hn _ ha, ?_⟩
  unfold Token.atOffset
  dsimp only
  split <;> omega

variable (m : ℕ) (hm : 2 ≤ m)

noncomputable def tokens : Tokens (Fin (Sizes.a m)) :=
  ⟨fun s => (raw.state s).map (encode m hm), fun l => (raw.mark l).map (encode m hm)⟩

theorem state_length (s : Vertex) : ((tokens m hm).state s).length = 400 := by
  simp [tokens,raw,forward]

theorem mark_length (l : Mark) : ((tokens m hm).mark l).length = 400 := by
  simp [tokens,raw,forward]

theorem relabel (e : Edge) :
    cmd (tokens m hm) e = (cmd raw e).map (encode m hm) := by
  cases e <;> simp only [tokens,cmd,List.map_append,List.map_reverse]

/-- All graph commands, before adding selector letters. -/
noncomputable def words : List (List (Fin (Sizes.a m))) :=
  (arcs (moduli m hm)).map (cmd (tokens m hm))

theorem count : (words m hm).length = Sizes.r m := by
  rw [words,List.length_map,count_arcs]

theorem size : (words m hm).flatten.length = 800*12 + 1200*(Sizes.r m-12) := by
  rw [words, ← List.flatMap_def, mass _ (state_length m hm) (mark_length m hm),count_arcs]

theorem width : ∀ w ∈ words m hm, 0 < w.length ∧ w.length ≤ 1200 := by
  intro w hw
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hw
  exact cmd_width _ (state_length m hm) (mark_length m hm) e

theorem small : ∀ w ∈ words m hm, ∀ x ∈ w, x.val < base m := by
  intro w hw x hx
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hw
  rw [relabel] at hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  exact encode_small m hm z

private theorem undo {α β : Type} (f : α → β) (g : β → α)
    (w : List α) (h : ∀ z ∈ w, g (f z) = z) : w = (w.map f).map g := by
  rw [List.map_map]
  symm
  exact (List.map_congr_left (g := id) h).trans (List.map_id _)

/-- Finite labels on every enumerated edge decode back to the actual
400-letter positive or negative images, with no collisions. -/
theorem decode_cmd {e : Edge} (h : e ∈ arcs (moduli m hm)) :
    ∃ xs : List (Token (moduli m hm)), Tape .outside xs .outside ∧
      edges xs = [e] ∧ render xs = (cmd (tokens m hm) e).map (decode m hm) := by
  obtain ⟨xs,ht,he,hw,hn⟩ := chart h
  refine ⟨xs,ht,he,?_⟩
  rw [relabel, ← hw]
  exact undo (encode m hm) (decode m hm) (render xs)
    (fun _ hz => decode_encode m hm (listed hn hz))

/-- Each chosen word contributes exactly one edge to the tape, even for
the silent commands. This applies to arbitrary repetitions and choices. -/
theorem to_tape (ws : List (List (Fin (Sizes.a m)))) (h : ∀ w ∈ ws, w ∈ words m hm) :
    ∃ xs : List (Token (moduli m hm)), Tape .outside xs .outside ∧
      (edges xs).length = ws.length ∧ render xs = ws.flatten.map (decode m hm) := by
  induction ws with
  | nil => exact ⟨[],.nil _,rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨ys,hys,len,ren⟩ := ih (fun v hv => h v (List.mem_cons_of_mem w hv))
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (h w (List.mem_cons_self ..))
    obtain ⟨xs,hxs,l,r⟩ := decode_cmd m hm he
    refine ⟨xs ++ ys, hxs.join hys, ?_, ?_⟩
    · rw [edges_append,l,List.length_append,len,List.length_cons]
      simp [Nat.add_comm]
    · rw [render,List.flatMap_append,List.flatten_cons,List.map_append,← r,← ren]
      rfl

theorem no_short (ws : List (List (Fin (Sizes.a m))))
    (h : ∀ w ∈ ws, w ∈ words m hm) (pos : 0 < ws.length) (short : ws.length < Sizes.L m) :
    ¬ Win ws.flatten := by
  intro win
  obtain ⟨xs,tape,len,ren⟩ := to_tape m hm ws h
  have ne : xs ≠ [] := by
    rintro rfl
    change 0 = ws.length at len
    omega
  apply no_short_commands (moduli_crt m hm) tape ne (len.trans_lt short)
  rw [ren]
  exact win.map_letters _

include hm in
theorem pos : 0 < 7*2^(Sizes.M m)-10 := by
  obtain ⟨_,_,h,e⟩ := closed_walk (moduli m hm)
  exact h.trans_eq e

/-- The precise closed-walk exponent wins when the menu is implemented
by any selector tree, including the balanced tree of the paper. -/
theorem realizes (t : Selector.Tree (Fin (Sizes.a m))) (h : t.menu = words m hm) :
    Win (power t.word (7*2^(Sizes.M m)-10)) := by
  obtain ⟨es,path,_,len⟩ := closed_walk (moduli m hm)
  rw [show 7*2^(Sizes.M m)-10 = es.length from len.symm]
  apply realizes_closed (tokens m hm) t path
  intro e he
  rw [h, words]
  exact List.mem_map_of_mem ((includes path (start _)).2 he)

private theorem map_chain {α β : Type} {w : List α} {k : ℕ}
    (f : α → β) (h : Fan.Chain w k) : Fan.Chain (w.map f) k := by
  obtain ⟨u,v,ps,rfl,hk,hps⟩ := h
  refine ⟨u.map f,v.map f,ps.map (List.map f),?_,?_,?_⟩
  · simp [List.map_flatten,List.flatMap_def]
  · simpa using hk
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨ne,hwin⟩ := hps p hp
    exact ⟨by simpa using ne,hwin.map_letters f⟩

theorem pieces_nineteen (ws : List (List (Fin (Sizes.a m))))
    (h : ∀ w ∈ ws, w ∈ words m hm) (short : ws.length < Sizes.L m)
    {k : ℕ} (pieces : Fan.Chain ws.flatten k) : k ≤ 19 := by
  obtain ⟨xs,tape,len,ren⟩ := to_tape m hm ws h
  apply short_pieces_nineteen (moduli_crt m hm) tape (len.trans_lt short)
  rw [ren]
  exact map_chain _ pieces

theorem pieces (ws : List (List (Fin (Sizes.a m))))
    (h : ∀ w ∈ ws, w ∈ words m hm) (short : ws.length < Sizes.L m)
    {k : ℕ} (chain : Fan.Chain ws.flatten k) : k ≤ 60 :=
  (pieces_nineteen m hm ws h short chain).trans (by decide)

end SameGame.Menu
