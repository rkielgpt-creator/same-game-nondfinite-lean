module

public import SameGame.Algebraic
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

open scoped LaurentSeries RatFunc

/-! Transcendence over the field of complex rational functions. -/
namespace SameGame.Algebraic
open Polynomial
private noncomputable def embed : PowerSeries ℂ →ₐ[ℂ[X]] LaurentSeries ℂ where
  __ := HahnSeries.ofPowerSeries ℤ ℂ
  commutes' p := by
    rw [Polynomial.algebraMap_hahnSeries_apply,PowerSeries.algebraMap_apply']
    change HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.map (RingHom.id ℂ) (p : PowerSeries ℂ)) = _
    rw [PowerSeries.map_id]
    rfl

theorem rational_iff (x : PowerSeries ℂ) :
    IsAlgebraic (RatFunc ℂ) (x : LaurentSeries ℂ) ↔ IsAlgebraic ℂ[X] x := by
  have inj : Function.Injective embed := HahnSeries.ofPowerSeries_injective
  rw [← isAlgebraic_algHom_iff embed inj]
  exact (IsFractionRing.isAlgebraic_iff ℂ[X] (RatFunc ℂ) (LaurentSeries ℂ)).symm

/-- Non-D-finiteness rules out even rational-function coefficients in an
algebraic relation when the original series is viewed as a Laurent series. -/
theorem transcendental {u : ℕ → ℕ} (h : ¬ DFinite u) :
    Transcendental (RatFunc ℂ) (series u : LaurentSeries ℂ) :=
  fun alg => h (dfinite ((rational_iff _).mp alg))

end SameGame.Algebraic
