module

public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! A finitely generated field extension admitting no nonzero derivations
into itself is algebraic. We reduce to the vanishing of differentials. -/
namespace SameGame.Jacobian
open Algebra

theorem algebraic_of_rigid {K L ι : Type} [Field K] [Field L] [Algebra K L]
    [Fintype ι] (x : ι → L) (gen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (rigid : ∀ d : Derivation K L L, ∀ i, d (x i) = 0) (i : ι) : IsAlgebraic K (x i) := by
  classical
  have mem (y : L) : y ∈ IntermediateField.adjoin K (Set.range x) := by
    rw [gen]; exact IntermediateField.mem_top
  have allzero (d : Derivation K L L) (y : L) : d y = 0 := by
    refine IntermediateField.adjoin_induction K (motive := fun z _ => d z = 0) ?_ ?_ ?_ ?_ ?_ (mem y)
    · rintro _ ⟨j,rfl⟩; exact rigid d j
    · exact d.map_algebraMap
    · intro a b _ _ ha hb; simp [map_add,ha,hb]
    · intro a _ ha; simp [Derivation.leibniz_inv,ha]
    · intro a b _ _ ha hb; simp [Derivation.leibniz,ha,hb]
  haveI : FormallyUnramified K L := by
    rw [formallyUnramified_iff]
    have vanish (y : L) : KaehlerDifferential.D K L y = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff L _).mp
      intro f
      exact allzero (f.compDer (KaehlerDifferential.D K L)) y
    have eq : (⊤ : Submodule L (KaehlerDifferential K L)) ≤ ⊥ := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨y,rfl⟩
      exact vanish y
    refine ⟨fun a b => ?_⟩
    exact (show a = 0 from eq Submodule.mem_top).trans
      (show b = 0 from eq Submodule.mem_top).symm
  haveI : EssFiniteType K L := by
    refine ⟨Finset.univ.image x, (essFiniteType_cond_iff K L _).mpr ?_⟩
    rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
    intro y
    obtain ⟨a,ha,b,hb,en⟩ := IntermediateField.mem_adjoin_iff_div.mp (mem y)
    by_cases bz : b = 0
    · simp [bz] at en
      exact ⟨1,one_mem _,isUnit_one,by rw [en,zero_mul]; exact zero_mem _⟩
    exact ⟨b,hb,isUnit_iff_ne_zero.mpr bz, by rw [en,div_mul_cancel₀ _ bz]; exact ha⟩
  haveI := FormallyUnramified.finite_of_free K L
  exact Algebra.IsAlgebraic.isAlgebraic _
end SameGame.Jacobian
