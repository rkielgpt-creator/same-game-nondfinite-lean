module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Non-D-finiteness of the winning-word series for one-dimensional Same Game

The four principal formal statements in Ryan Kielhorn's public preprint
(16 December 2026, DOI 10.5281/zenodo.25265688), as released in the exact
version-one source archive. A word is counted once if a legal maximal-run
play exists, rather than once per play. The language claim uses the stated
rightmost-handle LR(k) condition; it is not a parser implementation.
-/

namespace SameGame
open List Symbol
variable {α : Type}

/-- Concatenation of n copies of a word. -/
def power {α : Type} (w : List α) : Nat → List α
  | 0 => []
  | n + 1 => w ++ power w n

/-- A legal maximal-run play ending with the empty word. -/
inductive Win : List α → Prop where
  | nil : Win []
  | step (l r : List α) (a : α) (k : Nat)
      (left : ¬ ∃ u, l = u ++ [a]) (right : ¬ ∃ v, r = a :: v)
      (rest : Win (l ++ r)) : Win (l ++ replicate (k+2) a ++ r)

namespace Signed
open Polynomial Finset
/-- Eventual signed integer polynomial recurrence with nonzero leading polynomial. -/
def Rec (u : ℕ → ℤ) : Prop :=
  ∃ (h : ℕ) (q : ℕ → Polynomial ℤ), q h ≠ 0 ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ i ∈ range (h+1), (q i).eval (n:ℤ) * u (n+i) = 0

end Signed

/-- Leftmost derivations, with the rule list recorded. -/
inductive Leftmost (g : ContextFreeGrammar α) :
    List (Symbol α g.NT) → List (ContextFreeRule α g.NT) → List (Symbol α g.NT) → Prop where
  | refl (s) : Leftmost g s [] s
  | step (r : ContextFreeRule α g.NT) (hr : r ∈ g.rules) (p : List α)
      (q : List (Symbol α g.NT)) {rs t}
      (rest : Leftmost g (p.map terminal ++ r.output ++ q) rs t) :
      Leftmost g (p.map terminal ++ [nonterminal r.input] ++ q) (r :: rs) t

/-- A terminal word with two distinct leftmost rule lists. -/
def Ambiguous (g : ContextFreeGrammar α) : Prop :=
  ∃ (w : List α) (rs ts : List (ContextFreeRule α g.NT)), rs ≠ ts ∧
    Leftmost g [nonterminal g.initial] rs (w.map terminal) ∧
    Leftmost g [nonterminal g.initial] ts (w.map terminal)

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

end SameGame

namespace SameGamePalomar
open SameGame

/-- The distinct winning-word power series is neither D-finite nor P-recursive over C. -/
theorem winning_series {s : ℕ} (hs : 3 ≤ s) :
    let w := fun n : ℕ => Nat.card {x : Fin n → Fin s // Win (List.ofFn x)}
    let F : PowerSeries ℂ := PowerSeries.mk fun n => (w n : ℂ)
    (¬ ∃ (d : ℕ) (A : ℕ → Polynomial ℂ), A d ≠ 0 ∧
       ∑ i ∈ Finset.range (d+1), (A i : PowerSeries ℂ) *
         (PowerSeries.derivative (R := ℂ))^[i] F = 0) ∧
    (¬ ∃ (h : ℕ) (q : ℕ → Polynomial ℂ), q h ≠ 0 ∧
       ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
         ∑ i ∈ Finset.range (h+1), (q i).eval (n:ℂ) * (w (n+i) : ℂ) = 0) := by
  sorry

/-- Uniform prime-section congruences for exponentially bounded signed integer sequences. -/
theorem prime_sections (a b : ℕ → ℤ)
    (ha : ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n → |a n| ≤ (A:ℤ)^n)
    (hb : ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → |b n| ≤ (B:ℤ)^n)
    (recA : Signed.Rec a)
    (point : ∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Nat.Prime p →
      a (p*n) ≡ b n [ZMOD (p:ℤ)]) :
    Signed.Rec b ∧ ∃ (c : ℝ) (bad : Set ℕ), 0 < c ∧
      (∀ p ∈ bad, Nat.Prime p) ∧ Summable (bad.indicator (fun p => (1:ℝ)/p)) ∧
      ∀ p : ℕ, Nat.Prime p → p ∉ bad → ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ c*p →
        a (p*n) ≡ b n [ZMOD (p:ℤ)] := by
  sorry

/-- A short ternary word whose first winning power is extremely late. -/
theorem first_win (m : ℕ) (hm : 2 ≤ m) :
    ∃ (w : List (Fin 3)) (h : ℕ),
      w.length ≤ 10^15 * m^2 * (Nat.log 2 m + 1)^2 ∧
      2^(m^3) < h ∧ Win (power w h) ∧
      ∀ j : ℕ, 1 ≤ j → j < h → ¬ Win (power w j) := by
  sorry

/-- Context-freeness, inherent ambiguity, and the stated LR(k) exclusion. -/
theorem winning_language {s : ℕ} (hs : 3 ≤ s) :
    let L : Language (Fin s) := {w | Win w}
    L.IsContextFree ∧ ∀ g : ContextFreeGrammar (Fin s), g.language = L →
      Ambiguous g ∧ ∀ k : ℕ, ¬ LRk g k := by
  sorry

end SameGamePalomar
