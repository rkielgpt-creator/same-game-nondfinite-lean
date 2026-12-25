module

public import SameGame.Ambiguity

@[expose] public section

/-!
# The LR(k) consequence

We use the rightmost-derivation definition of LR(k). An augmented
start production S' → S is distinguished from every ordinary production.
The production and the position of the handle have to be determined by
the prefix ending at its right edge and the next k terminals. Equality of
'take k' includes equality of the observed end of input. We only require
the test on forms that can be completed to terminal words.

A rightmost derivation is unique by cancellation of its last step.
Reversing each right side changes leftmost into rightmost derivations.
As the winning language is closed under reversal, inherent ambiguity
rules out every LR(k) grammar for it.
-/

set_option backward.isDefEq.respectTransparency false

namespace SameGame
open Symbol List

namespace LR
variable {α : Type}

abbrev Form (g : ContextFreeGrammar α) := List (Symbol α g.NT)
abbrev Rule (g : ContextFreeGrammar α) := ContextFreeRule α g.NT

/-- Rightmost derivations from the start symbol, recording each rule. -/
inductive Path (g : ContextFreeGrammar α) : List (Rule g) → Form g → Prop where
  | init : Path g [] [nonterminal g.initial]
  | step {rs : List (Rule g)} (p : Form g) (r : Rule g) (w : List α)
      (hr : r ∈ g.rules)
      (prev : Path g rs (p ++ [nonterminal r.input] ++ w.map terminal)) :
      Path g (rs ++ [r]) (p ++ r.output ++ w.map terminal)

/-- The distinguished initial handle has label 'none'. An ordinary
handle has label 'some r', with r the production just used. -/
inductive Handle (g : ContextFreeGrammar α) :
    Form g → Form g → List α → Option (Rule g) → Prop where
  | start : Handle g [] [nonterminal g.initial] [] none
  | rule {rs : List (Rule g)} (p : Form g) (r : Rule g) (w : List α)
      (hr : r ∈ g.rules)
      (prev : Path g rs (p ++ [nonterminal r.input] ++ w.map terminal)) :
      Handle g p r.output w (some r)

/-- A sentential form that extends to a terminal word. -/
def Completes (g : ContextFreeGrammar α) (s : Form g) : Prop :=
  ∃ w : List α, g.Derives s (w.map terminal)

end LR
open LR

/-- LR(k) handle condition. The second derivation may use another
production and may place the handle at a different position. Its result
agrees with the first up to the end of the first handle and on k further
terminals. The handle must then be the same. -/
def LRk {α : Type} (g : ContextFreeGrammar α) (k : ℕ) : Prop :=
  ∀ (p β : Form g) (w : List α) (r : Option (Rule g))
    (q δ : Form g) (x : List α) (s : Option (Rule g)) (y : List α),
    Handle g p β w r → Handle g q δ x s →
    Completes g (p ++ β ++ w.map terminal) → Completes g (q ++ δ ++ x.map terminal) →
    p ++ β ++ y.map terminal = q ++ δ ++ x.map terminal →
    w.take k = y.take k → p = q ∧ r = s

namespace LR
variable {α : Type} {g : ContextFreeGrammar α} {k : ℕ}

theorem Path.unique (lr : LRk g k) {rs ts : List (Rule g)} {u : Form g}
    (h : Path g rs u) (d : Path g ts u) (f : Completes g u) : rs = ts := by
  induction h generalizing ts with
  | init =>
    generalize eq : [nonterminal g.initial] = z at d
    cases d with
    | init => rfl
    | step p r w hr prev =>
      have h := lr _ _ _ _ _ _ _ _ [] .start (.rule p r w hr prev) f
        (eq ▸ f) eq rfl
      cases h.2
  | @step rs p r w hr prev ih =>
    generalize eq : p ++ r.output ++ w.map terminal = z at d
    cases d with
    | init =>
      have init : Completes g [nonterminal g.initial] := eq ▸ f
      have h := lr _ _ _ _ _ _ _ _ w (.rule p r w hr prev) .start f
        init eq rfl
      cases h.2
    | @step ts q s x hs before =>
      obtain ⟨rfl,hsr⟩ := lr _ _ _ _ _ _ _ _ w
        (.rule p r w hr prev) (.rule q s x hs before) f (eq ▸ f) eq rfl
      cases hsr
      have hw : w.map (terminal (N := g.NT)) = x.map terminal := append_cancel_left eq
      rw [← hw] at before
      have old : Completes g (p ++ [nonterminal r.input] ++ w.map terminal) := by
        obtain ⟨v,hv⟩ := f
        have step : g.Produces (p ++ [nonterminal r.input] ++ w.map terminal)
            (p ++ r.output ++ w.map terminal) :=
          ⟨r,hr,ContextFreeRule.rewrites_of_exists_parts _ _ _⟩
        exact ⟨v,step.trans_derives hv⟩
      rw [ih before old]


/-- A leftmost derivation in the reversed grammar can be appended to a
rightmost derivation in the original grammar by reversing the individual
right sides. The order in the rule list is unchanged. -/
theorem mirror {s t : Form g.reverse} {rs : List (Rule g.reverse)}
    (h : Leftmost g.reverse s rs t) {ts : List (Rule g)}
    (d : Path g ts s.reverse) :
    Path g (ts ++ (rs.map ContextFreeRule.reverse : List (Rule g))) t.reverse := by
  induction h generalizing ts with
  | refl => simpa only [List.map_nil,List.append_nil] using d
  | @step r hr p q rs t rest ih =>
    have mem : r.reverse ∈ g.rules := by
      obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hr
      change a.reverse = r at he
      rw [← he]
      change (a.reverse.reverse : Rule g) ∈ g.rules
      rw [ContextFreeRule.reverse_reverse]
      exact ha
    have d' : Path g (ts ++ [show Rule g from r.reverse])
        (q.reverse ++ r.output.reverse ++ p.reverse.map terminal) := by
      apply Path.step (g := g) q.reverse r.reverse p.reverse mem
      simpa [ContextFreeRule.reverse, List.append_assoc] using d
    have step := ih (ts := ts ++ [show Rule g from r.reverse]) (by simpa [List.append_assoc] using d')
    simpa [List.map_cons, List.append_assoc] using step

theorem unambiguous_reverse (lr : LRk g k) : ¬ Ambiguous g.reverse := by
  rintro ⟨w,rs,ts,hne,h₁,h₂⟩
  have d₁ := mirror h₁ (ts := []) (by simpa using (Path.init (g := g)))
  have d₂ := mirror h₂ (ts := []) (by simpa using (Path.init (g := g)))
  have fin : Completes g (w.map terminal).reverse := by
    exact ⟨w.reverse,by rw [List.map_reverse]⟩
  have he := Path.unique lr d₁ d₂ fin
  exact hne (List.map_injective_iff.mpr ContextFreeRule.reverse_injective he)

private theorem win_reverse {w : List α} (h : Win w) : Win w.reverse := by
  obtain ⟨n,hw⟩ := h.play
  suffices Play n w.reverse from this.win
  clear h
  induction hw with
  | nil => exact .nil
  | step l r a k _ ih =>
    rw [reverse_append] at ih
    simpa using Play.step r.reverse l.reverse a k ih

theorem winners_reverse : (Grammar.winners α).reverse = Grammar.winners α := by
  apply Language.ext
  intro w
  change Win w.reverse ↔ Win w
  exact ⟨fun h => by simpa using win_reverse h, win_reverse⟩

end LR

/-- The LR(k) assertion in the grammar corollary follows for every lookahead from
inherent ambiguity, via the reversed grammar. -/
theorem no_LRk_of_ambiguity {α : Type}
    (h : ∀ g : ContextFreeGrammar α, g.language = Grammar.winners α → Ambiguous g)
    (g : ContextFreeGrammar α) (eq : g.language = Grammar.winners α) (k : ℕ) :
    ¬ LRk g k := by
  intro lr
  exact LR.unambiguous_reverse lr (h g.reverse (by
    rw [ContextFreeGrammar.language_reverse,eq,LR.winners_reverse]))

end SameGame
