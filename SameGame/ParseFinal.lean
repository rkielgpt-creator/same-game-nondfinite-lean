module

public import SameGame.ParseEquations
public import SameGame.Jacobian

@[expose] public section

/-! # The length series of an unambiguous context-free grammar is algebraic. -/
namespace SameGame
open Parse

/-- This includes empty languages, nullable productions and grammars whose
type of nonterminals is infinite. Only finitely many rules are required. -/
theorem chomskySchuetzenberger : ChomskySchuetzenberger := by
  intro α _ g h
  change IsAlgebraic (Polynomial ℂ) (LengthSeries.lang (fun w => w ∈ g.language))
  by_cases hp : ∃ w, w ∈ g.language
  · let i : Index g := ⟨g.initial,Good.initial h hp⟩
    rw [← Words.initial g]
    exact Jacobian.grammar (ρ := Choice) value rule equations wf i
  · have hnil : (fun w => w ∈ g.language) = fun _ => False := by
      funext w
      exact propext ⟨fun hw => hp ⟨w,hw⟩,False.elim⟩
    rw [hnil,LengthSeries.empty]
    exact isAlgebraic_zero

end SameGame
