module

public import SameGame.Paper
public import SameGame.Transcendence

@[expose] public section

open scoped LaurentSeries RatFunc

/-! # Consequences for the original counting sequence -/

namespace SameGame

open Arithmetic

/-- There is a pointwise limit, but not even an unbounded subsequence
of primes on which a common linear window works. -/
theorem prime_obstruction {s : ℕ} (hs : 3 ≤ s) :
    Pointwise (W s) (T s) ∧ ¬ Uniform (W s) (T s) :=
  ⟨section_limit s, delayed_excludes_uniform delayed_words hs⟩

theorem uniform_prime_sections : Paper.PrimeSections := Paper.theorem3

theorem not_pRecursive {s : ℕ} (hs : 3 ≤ s) : ¬ PRecursive (W s) :=
  (Paper.theorem1 hs).2

theorem not_dfinite {s : ℕ} (hs : 3 ≤ s) : ¬ DFinite (W s) :=
  (Paper.theorem1 hs).1

theorem transcendence {s : ℕ} (hs : 3 ≤ s) :
    Transcendental (RatFunc ℂ) (series (W s) : LaurentSeries ℂ) :=
  Algebraic.transcendental (not_dfinite hs)

theorem ambiguity {s : ℕ} (hs : 3 ≤ s) :
    (Grammar.winners (Fin s)).IsContextFree ∧
      ∀ g : ContextFreeGrammar (Fin s), g.language = Grammar.winners (Fin s) → Ambiguous g :=
  Paper.inherent hs

end SameGame
