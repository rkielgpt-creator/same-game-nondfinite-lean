module

public import SameGame.Patch

@[expose] public section

/-!
# Chains of arbitrary winning pieces

Every eligible interval completes to whole tokens. Applying the whole-word
theorem to these intervals gives a tiling bound. A tile can contain just one
marked cut strictly after its left boundary because a single contact spans
all such cuts. Thus there are at most 2k+1 markers for k tiles.
-/

set_option maxRecDepth 4096

namespace SameGame.Commands
open Graph Contacts
open Fan (Plane Edges neighbors mem_neighbors)
open Contraction (contracted index_lt)

variable {q : Axes} {xs : List (Token q)} {s t : Cut}
variable {i j k n a b : ℕ} {E R : Edges} {L : List ℕ}

def eligible (xs : List (Token q)) (E : Edges) (i j : ℕ) : Prop :=
  ∃ hi : i < xs.length, ∃ hj : j < xs.length,
    i < j ∧ contracted 400 E i j ∧ xs[i].sign ≠ xs[j].sign

theorem Patch.diagram (p : Patch (render xs) a b E)
    (crt : CRT q) (tap : Tape s xs t) (short : (edges xs).length < limit q) :
    Diagram xs.length (contracted 400 E) (eligible xs E) := by
  apply accepted_diagram (t := t) p.contracted_plane
  · rintro i j ⟨_,_,lt,_⟩
    exact lt
  · rintro i j ⟨_,_,_,edge,_⟩
    exact edge
  · rintro i j ⟨hi,hj,lt,edge,diff⟩
    have sub := tap.window (show i ≤ j+1 by omega)
    have hs := part_short short (show i ≤ j+1 by omega)
    have hw := complete_of_closed p.mono p.closed hi hj lt edge diff
    obtain ⟨_,chain⟩ := whole_chain crt sub hs hw
    rw [part_ends lt hj] at chain ⊢
    apply Valid.of_chain _ chain
    obtain ⟨_,_,ha,_,hb,e⟩ := edge
    have hc := p.mono e
    rw [render_at hi ha,render_at hj hb,Option.some.injEq] at hc
    exact opp_of_sign (congrArg Prod.fst hc) diff

theorem Patch.covered (p : Patch (render xs) a b E)
    (d : Diagram xs.length (contracted 400 E) (eligible xs E)) :
    ∀ v, v < xs.length → a ≤ v*400 ∧ (v+1)*400 ≤ b → Covered (eligible xs E) v := by
  apply d.cover_full
  · rintro u v ⟨_,x,hx,y,hy,e⟩ z hu hv
    have := p.span e
    omega
  · intro v hv full un
    refine le_trans (by decide : 39 ≤ 400) (degree_of_total p.plane d.plane p.mono
      (fun z hz => p.total (v*400+z) (by omega) (by omega)) hv ?_)
    intro y hy e
    by_contra h
    have ne := e.1
    by_cases lt : v < y
    · exact un ⟨v,y,⟨hv,hy,lt,e,h⟩,le_rfl,lt.le⟩
    · have rev := d.plane.symm e
      exact un ⟨y,v,⟨hy,hv,by omega,rev,Ne.symm h⟩,by omega,le_rfl⟩

theorem Marks.tiled (m : Marks E a b L)
    (sub : ∀ u v, R u v → contracted 400 E u v) (til : Tiling R i j n) :
    ∃ P : List ℕ, P.length ≤ 2*n+1 ∧ ∀ z ∈ L, i ≤ z → z ≤ j → z ∈ P := by
  induction til with
  | empty i =>
    refine ⟨[i],by simp,?_⟩
    intro z _ hz hz'
    simp [show z = i by omega]
  | @cons i u j k e _ ih =>
    obtain ⟨P,hP,mem⟩ := ih
    obtain ⟨_,x,hx,y,hy,f⟩ := sub i u e
    have pivot : ∃ v, ∀ z ∈ L, i < z → z ≤ u → z = v := by
      by_cases ex : ∃ v ∈ L, i < v ∧ v ≤ u
      · obtain ⟨v,hv,l,r⟩ := ex
        refine ⟨v,?_⟩
        intro z hz hz₁ hz₂
        exact m.unique f z hz v hv (by omega) (by omega) (by omega) (by omega)
      · exact ⟨i,fun z hz l r => False.elim (ex ⟨z,hz,l,r⟩)⟩
    obtain ⟨v,valid⟩ := pivot
    refine ⟨i :: v :: P, by simp only [List.length_cons]; omega, ?_⟩
    intro z hz h₁ h₂
    rw [List.mem_cons,List.mem_cons]
    by_cases he : z = i
    · exact .inl he
    by_cases le : z ≤ u
    · exact .inr (.inl (valid z hz (by omega) le))
    · exact .inr (.inr (mem z hz (by omega) h₂))

/-- Lemma 7(iii). The argument gives 19 in place of 60. -/
theorem short_pieces_nineteen (crt : CRT q) (tap : Tape s xs t)
    (short : (edges xs).length < limit q) (pieces : Fan.Chain (render xs) k) :
    k ≤ 19 := by
  obtain ⟨a,b,E,L,p,m,len⟩ := patch_of_pieces pieces
  by_cases ex : ∃ z, z ∈ L
  · obtain ⟨z,hz⟩ := ex
    have mark := m.interior z hz
    obtain ⟨_,last⟩ := p.total (b-1) (by omega) (by omega)
    have high := (p.plane.bounds last).1
    rw [render_length] at high
    have d := p.diagram crt tap short
    have cov := p.covered d
    obtain ⟨u,w,n,hu,hw,til⟩ := d.extend (i := a/400+1) (j := b/400) (by omega)
      (fun v hv hv' => cov v (by omega) (by omega))
    obtain ⟨P,hP,mem⟩ := m.tiled d.subset til
    have sub : L ⊆ P := by
      intro v hv
      have := m.interior v hv
      exact mem v hv (by omega) (by omega)
    have bound := (m.distinct.subperm sub).length_le
    have := d.nine _ _ _ til
    omega
  · have nil : L = [] := by
      cases L with
      | nil => rfl
      | cons x l => exact False.elim (ex ⟨x,by simp⟩)
    rw [nil,List.length_nil] at len
    omega

theorem short_pieces (crt : CRT q) (tap : Tape s xs t)
    (short : (edges xs).length < limit q) (pieces : Fan.Chain (render xs) k) :
    k ≤ 60 := by
  have := short_pieces_nineteen crt tap short pieces
  omega

end SameGame.Commands
