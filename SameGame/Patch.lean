module

public import SameGame.Whole

@[expose] public section

/-! # Partial certificates for pieces with cuts anywhere in a token

A marker is a token boundary strictly inside a chosen winning piece.
There is one for each piece since a token has no repeated letters.
No contact can straddle two distinct markers.
-/

set_option maxRecDepth 4096

namespace SameGame.Commands
open Graph Contacts
open Fan (Plane Edges neighbors mem_neighbors)
open Contraction (contracted index_lt)

variable {q : Axes} {xs : List (Token q)} {w : List Letter}
variable {i j k n a b c : ℕ} {E R : Edges} {L M : List ℕ}

/-- The relation is on letter positions in the ambient word. Its domain
is exactly the half-open interval [a,b). No condition on letters before
a or after b is needed. A winning closed interval for every chord suffices
to complete partially matched tokens. -/
structure Patch (w : List Letter) (a b : ℕ) (E : Edges) : Prop where
  plane : Plane w.length E
  span : ∀ {i j}, E i j → a ≤ i ∧ i < b ∧ a ≤ j ∧ j < b
  total : ∀ i, a ≤ i → i < b → ∃ j, E i j
  mono : ∀ {i j}, E i j → w[i]? = w[j]?
  closed : ∀ {i j}, i < j → E i j → Win (part w i (j+1))

def Either (E R : Edges) : Edges := fun i j => E i j ∨ R i j

theorem Patch.join (g : Patch w a b E) (h : Patch w b c R)
    (ab : a ≤ b) (bc : b ≤ c) : Patch w a c (Either E R) where
  plane := {
    bounds := by rintro _ _ (e|e); exact g.plane.bounds e; exact h.plane.bounds e
    symm := by rintro _ _ (e|e); exact .inl (g.plane.symm e); exact .inr (h.plane.symm e)
    nc := by
      rintro _ _ _ _ (e|e) (f|f) h₁ h₂ h₃
      · exact g.plane.nc e f h₁ h₂ h₃
      · have := g.span e; have := h.span f; omega
      · have := h.span e; have := g.span f; omega
      · exact h.plane.nc e f h₁ h₂ h₃
  }
  span := by
    rintro _ _ (e|e)
    · have := g.span e; omega
    · have := h.span e; omega
  total := by
    intro i ha hc
    by_cases hb : i < b
    · obtain ⟨j,he⟩ := g.total i ha hb
      exact ⟨j,.inl he⟩
    · obtain ⟨j,he⟩ := h.total i (by omega) hc
      exact ⟨j,.inr he⟩
  mono := by rintro _ _ (e|e); exact g.mono e; exact h.mono e
  closed := by rintro _ _ l (e|e); exact g.closed l e; exact h.closed l e

private theorem localPatch (u x v : List Letter) (wx : Win x) :
    ∃ E, Patch (u ++ x ++ v) u.length (u.length + x.length) E := by
  obtain ⟨R,g⟩ := wx.cover
  let E : Edges := fun i j => u.length ≤ i ∧ u.length ≤ j ∧ R (i-u.length) (j-u.length)
  have lim : ∀ {i j}, E i j → i < u.length+x.length ∧ j < u.length+x.length ∧ i ≠ j := by
    rintro i j ⟨_,_,e⟩
    have := g.bounds e
    omega
  have cut (i : ℕ) (h : u.length ≤ i) (h' : i < u.length+x.length) :
      (u ++ x ++ v)[i]? = x[i-u.length]? := by
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_right h]
  refine ⟨E, ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩⟩
  · intro i j he
    have := lim he
    simp only [List.length_append]
    omega
  · rintro i j ⟨l,r,e⟩
    exact ⟨r,l,g.symm e⟩
  · rintro i j k l ⟨_,_,e⟩ ⟨_,_,f⟩ hij hjk hkl
    exact g.nc e f (by omega) (by omega) (by omega)
  · intro i j e
    obtain ⟨l,r,_⟩ := lim e
    exact ⟨e.1,l,e.2.1,r⟩
  · intro i hi hv
    obtain ⟨j,hj⟩ := g.total (i-u.length) (by omega)
    exact ⟨j+u.length,hi,by omega,by simpa using hj⟩
  · intro i j e
    have hh := lim e
    rw [cut i e.1 hh.1,cut j e.2.1 hh.2.1]
    exact g.mono e.2.2
  · intro i j lt e
    have hh := lim e
    obtain ⟨l,r,h⟩ := e
    have good := g.closed_interval (by omega) h
    unfold part
    rw [List.append_assoc, show i = u.length+(i-u.length) by omega, ← List.drop_drop, List.drop_left,
      List.drop_append_of_le_length (by omega),List.take_append_of_le_length
      (by rw [List.length_drop]; omega), show j+1-(u.length+(i-u.length)) = j-u.length+1-(i-u.length) by omega]
    exact good

/-- A marker i denotes letter cut 400i. If the chord joins letter
positions x < y, the cut goes through the chord exactly for x < 400i ≤ y. -/
structure Marks (E : Edges) (a b : ℕ) (L : List ℕ) : Prop where
  distinct : L.Nodup
  interior : ∀ i ∈ L, a < i*400 ∧ i*400 < b
  unique : ∀ {x y}, E x y → ∀ i ∈ L, ∀ j ∈ L, x < i*400 → i*400 ≤ y →
      x < j*400 → j*400 ≤ y → i = j

private theorem same_token (e : (render xs)[i]? = (render xs)[j]?)
    (hj : j < (render xs).length)
    (he : i / 400 = j / 400) : i = j := by
  rw [render_length] at hj
  let x := i / 400
  have hx : x < xs.length := by unfold x; omega
  let a := i % 400
  let b := j % 400
  have ha : a < 400 := by unfold a; omega
  have hb : b < 400 := by unfold b; omega
  have hi' : i = x*400+a := by unfold x a; omega
  have hj' : j = x*400+b := by unfold x b; omega
  have h₁ := render_at hx ha
  have h₂ := render_at hx hb
  rw [←hi'] at h₁
  rw [←hj'] at h₂
  rw [h₁,h₂,Option.some.injEq] at e
  have eq := congrArg Prod.snd e
  change (if xs[x].sign then a else 399-a) = (if xs[x].sign then b else 399-b) at eq
  split at eq <;> omega

private theorem first_mark (p : Patch (render xs) a b E) (h : a < b) :
    a < (a/400+1)*400 ∧ (a/400+1)*400 < b := by
  obtain ⟨y,e⟩ := p.total a le_rfl h
  have hs := p.span e
  obtain ⟨_,hy,ne⟩ := p.plane.bounds e
  have hn : a/400 ≠ y/400 := fun eq => ne (same_token (p.mono e) hy eq)
  omega

private theorem mark_cons (g : Patch w a b E) (h : Patch w b c R)
    (mark : Marks R b c L) (hx : a < i*400 ∧ i*400 < b) (bc : b ≤ c) :
    Marks (Either E R) a c (i::L) where
  distinct := List.nodup_cons.mpr ⟨by
    intro hi
    have := mark.interior i hi
    omega, mark.distinct⟩
  interior := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hm
    · omega
    · have := mark.interior z hm; omega
  unique := by
    rintro x y (ex|ey) u hu v hv h₁ h₂ h₃ h₄
    · have hb := g.span ex
      rcases List.mem_cons.mp hu with rfl | h'
      · rcases List.mem_cons.mp hv with rfl | h''
        · rfl
        · have := mark.interior v h''; omega
      · have := mark.interior u h'; omega
    · have hb := h.span ey
      apply mark.unique ey u _ v _ h₁ h₂ h₃ h₄
      · rcases List.mem_cons.mp hu with rfl|hm
        · omega
        · exact hm
      · rcases List.mem_cons.mp hv with rfl|hm
        · omega
        · exact hm

private theorem pack (u v : List Letter) (ps : List (List Letter))
    (eq : render xs = u ++ ps.flatten ++ v) (wins : ∀ z ∈ ps, z ≠ [] ∧ Win z) :
    ∃ E L, Patch (render xs) u.length (u.length + ps.flatten.length) E ∧
      Marks E u.length (u.length + ps.flatten.length) L ∧ L.length = ps.length := by
  induction ps generalizing u with
  | nil =>
    refine ⟨fun _ _ => False,[],?_,?_,rfl⟩
    · simp only [List.flatten_nil,Nat.add_zero,List.length_nil]
      refine ⟨⟨by simp,by simp,by simp⟩,by simp,?_,by simp,by simp⟩
      intro x _ _; omega
    · exact ⟨by simp,by simp,by simp⟩
  | cons x ps ih =>
    obtain ⟨hne,hw⟩ := wins x (by simp)
    obtain ⟨E,he⟩ := localPatch u x (ps.flatten ++ v) hw
    rw [show u ++ x ++ (ps.flatten ++ v) = render xs by simpa using eq.symm] at he
    obtain ⟨R,L,hr,marks,len⟩ := ih (u ++ x) (by simpa using eq)
      (fun z hz => wins z (by simp [hz]))
    rw [List.length_append] at hr marks
    have lt : u.length < u.length+x.length := by
      have := List.length_pos_iff.mpr hne
      omega
    simp only [List.flatten_cons,List.length_append,← Nat.add_assoc]
    exact ⟨_, _, he.join hr lt.le (by omega),
      mark_cons he hr marks (first_mark he lt) (by omega), by simp [len]⟩

theorem patch_of_pieces (pieces : Fan.Chain (render xs) n) :
    ∃ a b E L, Patch (render xs) a b E ∧ Marks E a b L ∧ L.length = n := by
  obtain ⟨u,v,ps,eq,rfl,wins⟩ := pieces
  obtain ⟨E,L,p,m,h⟩ := pack u v ps eq wins
  exact ⟨_,_,_,_,p,m,h⟩

theorem Patch.contracted_plane (h : Patch (render xs) a b E) :
    Plane xs.length (contracted 400 E) where
  bounds := by
    rintro x y ⟨hne, i, _, j, _, he⟩
    obtain ⟨hx, hy, _⟩ := h.plane.bounds he
    rw [render_length] at hx hy
    exact ⟨by omega,by omega,hne⟩
  symm := by
    rintro x y ⟨hne, i, hi, j, hj, he⟩
    exact ⟨hne.symm, j, hj, i, hi, h.plane.symm he⟩
  nc := by
    rintro x y u v ⟨_, i, hi, j, hj, he⟩ ⟨_, k, hk, l, _, hf⟩ h₁ h₂ h₃
    exact h.plane.nc he hf (index_lt h₁ hi) (index_lt h₂ hk) (index_lt h₃ hj)

end SameGame.Commands
