module

public import SameGame.Differential

@[expose] public section

namespace SameGame.Jacobian

noncomputable def factor {ι : Type} (X : ι → PowerSeries ℂ) : Option ι → PowerSeries ℂ :=
  fun t => Option.elim t PowerSeries.X X

end SameGame.Jacobian
