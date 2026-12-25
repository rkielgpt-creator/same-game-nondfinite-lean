module

public import SameGame.JacobianFactor

@[expose] public section

/-!
The homogeneous linearization of a grammar system. A nonzero solution
would give a chain of nullable contexts at the first index with a
nonzero coefficient.
-/
namespace SameGame.Jacobian

noncomputable section

open PowerSeries

variable {ι : Type}

def mark (U : ι → PowerSeries ℂ) (v : Option ι) : PowerSeries ℂ :=
  v.elim 0 U

/-- Sum over a single marked factor. -/
def tangent (F U : ι → PowerSeries ℂ) : List (Option ι) → PowerSeries ℂ
  | [] => 0
  | a :: w => factor F a * tangent F U w + (w.map (factor F)).prod * mark U a

private theorem leading {A B : PowerSeries ℂ} {n : ℕ}
    (h : ∀ k < n, coeff (R := ℂ) k B = 0) :
    coeff (R := ℂ) n (A * B) = constantCoeff (R := ℂ) A * coeff (R := ℂ) n B := by
  rw [coeff_mul,Finset.sum_eq_single (0,n)]
  · simp [coeff_zero_eq_constantCoeff]
  · intro z hz ne
    rw [Finset.mem_antidiagonal] at hz
    have hlt : z.2 < n := by
      by_contra! nge
      exact ne (Prod.ext (by omega) (by omega))
    rw [h z.2 hlt,mul_zero]
  · simp

private theorem mark_low {U : ι → PowerSeries ℂ} {n : ℕ}
    (lo : ∀ k < n, ∀ i, coeff (R := ℂ) k (U i) = 0) (a : Option ι) :
    ∀ k < n, coeff (R := ℂ) k (mark U a) = 0 := by
  intro k hk
  cases a with
  | none => exact map_zero _
  | some i => exact lo k hk i

private theorem tangent_low (F : ι → PowerSeries ℂ) {U : ι → PowerSeries ℂ} {n : ℕ}
    (lo : ∀ k < n, ∀ i, coeff (R := ℂ) k (U i) = 0) (w : List (Option ι)) :
    ∀ k < n, coeff (R := ℂ) k (tangent F U w) = 0 := by
  induction w with
  | nil =>
    intros
    exact map_zero _
  | cons a w ih =>
    intro k hk
    have hm := mark_low lo a
    rw [tangent,map_add,leading (fun j hj => ih j (hj.trans hk)),ih k hk,
      leading (fun j hj => hm j (hj.trans hk)),hm k hk,mul_zero,mul_zero,add_zero]

private theorem tangent_zero (F : ι → PowerSeries ℂ) {U : ι → PowerSeries ℂ} {n : ℕ}
    (lo : ∀ k < n, ∀ i, coeff (R := ℂ) k (U i) = 0) (w : List (Option ι))
    (hy : ∀ (j : ι) (p q : List (Option ι)), w = p ++ some j :: q →
      (∀ u ∈ p, constantCoeff (R := ℂ) (factor F u) ≠ 0) →
      (∀ u ∈ q, constantCoeff (R := ℂ) (factor F u) ≠ 0) →
      coeff (R := ℂ) n (U j) = 0) :
    coeff (R := ℂ) n (tangent F U w) = 0 := by
  induction w with
  | nil => exact map_zero _
  | cons a w ih =>
    rw [tangent,map_add,leading (tangent_low F lo w),leading (mark_low lo a)]
    rw [← add_zero (0 : ℂ)]
    apply congrArg₂ (·+·)
    · by_cases ha : constantCoeff (R := ℂ) (factor F a) = 0
      · rw [ha,zero_mul]
      refine mul_eq_zero_of_right _ (ih ?_)
      intro j p q eq hp hq
      apply hy j (a :: p) q (by rw [eq,List.cons_append]) _ hq
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ha
      · exact hp u hu
    · cases a with
      | none => simp [mark]
      | some i =>
        by_cases h : ∀ u ∈ w, constantCoeff (R := ℂ) (factor F u) ≠ 0
        · exact mul_eq_zero_of_right _ (hy i [] w rfl (by simp) h)
        · push_neg at h
          obtain ⟨u,hu,he⟩ := h
          rw [map_list_prod]
          apply mul_eq_zero_of_left
          exact List.prod_eq_zero (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,he⟩)

theorem tangent_trivial {ρ : ι → Type} [∀ i, Fintype (ρ i)]
    (F U : ι → PowerSeries ℂ) (rule : ∀ i, ρ i → List (Option ι))
    (eq : ∀ i, U i = ∑ r : ρ i, tangent F U (rule i r))
    (wf : WellFounded (fun j i => ∃ r p q, rule i r = p ++ some j :: q ∧
      (∀ u ∈ p, constantCoeff (R := ℂ) (factor F u) ≠ 0) ∧
      (∀ u ∈ q, constantCoeff (R := ℂ) (factor F u) ≠ 0))) :
    ∀ i, U i = 0 := by
  suffices ∀ n i, coeff (R := ℂ) n (U i) = 0 by
    intro i
    exact PowerSeries.ext (fun n => (this n i).trans (map_zero _).symm)
  intro n
  induction n using Nat.strongRecOn with
  | ind n lo =>
    intro i
    induction i using wf.induction with
    | h i hi =>
      rw [eq i,map_sum]
      apply Finset.sum_eq_zero
      intro r _
      exact tangent_zero F lo _ fun j p q h hp hq => hi j ⟨r,p,q,h,hp,hq⟩

end
end SameGame.Jacobian
