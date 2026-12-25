module

public import SameGame.Visibility

@[expose] public section

/-! # Closed chord intervals in a shortest chain
A position in a chain belongs to exactly one piece. This lets us
select the closing letter on that piece's certificate and transport
its consequences to the common mask of the entire repeated word. -/

namespace SameGame.TreeCuts
open Selector List

variable {α : Type} {F : Views α} {w z pre post V : List α}
  {ps xs ys us vs : List (List α)} {i j k a J n : ℕ}

def Shortest (w : List α) (ps : List (List α)) : Prop :=
  ∀ bs : List (List α), bs.length = ps.length → Winners bs →
    bs.flatten <:+: w → ps.flatten.length ≤ bs.flatten.length

theorem shortest_exists (hw : Winners ps) (he : ps.flatten <:+: w) :
    ∃ us : List (List α), us.length = ps.length ∧ Winners us ∧ us.flatten <:+: w ∧ Shortest w us := by
  classical
  have h : ∃ d, ∃ us : List (List α), us.length = ps.length ∧ Winners us ∧
      us.flatten <:+: w ∧ us.flatten.length = d := ⟨_,ps,rfl,hw,he,rfl⟩
  obtain ⟨bs,hb,hb',he',hd⟩ := Nat.find_spec h
  refine ⟨bs,hb,hb',he',?_⟩
  intro cs hc hc' he''
  rw [hd]
  exact Nat.find_min' h ⟨cs,hc.trans hb,hc',he'',rfl⟩

theorem Shortest.piece (h : Shortest w ps) (hw : Winners ps) (e : ps = xs ++ z :: ys)
    (_he : w = pre ++ ps.flatten ++ post) :
    ∀ w' post', Win w' → 0 < w'.length →
      w = (pre ++ xs.flatten) ++ w' ++ (ys.flatten ++ post) ++ post' →
        z.length ≤ w'.length := by
  intro w' post' h' hp hwe
  have hh : Winners (xs ++ w'::ys) := by
    intro u hu
    simp only [mem_append,mem_cons] at hu
    rcases hu with ha|rfl|hb
    · exact hw _ (by simp [e,ha])
    · exact ⟨hp,h'⟩
    · exact hw _ (by simp [e,hb])
  have hle := h _ (by simp [e]) hh ⟨pre,post ++ post',by
    rw [hwe];simp only [flatten_append,flatten_cons,append_assoc]⟩
  rw [e] at hle
  simp only [flatten_append,flatten_cons,length_append] at hle
  omega

theorem piece_at (a : ℕ) (h : a ≤ i) (h' : i < a + ps.flatten.length) :
    ∃ xs z ys, ps = xs ++ z::ys ∧ a + xs.flatten.length ≤ i ∧
      i < a + xs.flatten.length + z.length := by
  induction ps generalizing a with
  | nil => simp at h'; omega
  | cons z ps ih =>
    by_cases hz : i < a+z.length
    · exact ⟨[],z,ps,rfl,h,hz⟩
    simp only [flatten_cons,length_append] at h'
    obtain ⟨xs,y,ys,rfl,h1,h2⟩ := ih (a+z.length) (by omega) (by omega)
    refine ⟨z::xs,y,ys,rfl,?_,?_⟩ <;> simp only [flatten_cons,length_append] <;> omega

private theorem unique_piece
    (e : ps = xs ++ z::ys) (e' : ps = us ++ w::vs)
    (ha : xs.flatten.length < us.flatten.length + w.length)
    (hb : us.flatten.length < xs.flatten.length + z.length) :
    xs = us ∧ z = w := by
  rcases append_eq_append_iff.mp (e.symm.trans e') with ⟨s,rfl,eq⟩|⟨s,rfl,eq⟩
  · cases s with
    | nil => simp_all
    | cons b s =>
      simp only [cons_append,cons.injEq] at eq
      rw [eq.1] at hb
      simp only [flatten_append,flatten_cons,length_append] at hb
      omega
  · cases s with
    | nil => simp_all
    | cons b s =>
      simp only [cons_append,cons.injEq] at eq
      rw [eq.1] at ha
      simp only [flatten_append,flatten_cons,length_append] at ha
      omega

theorem position_letter (h : V = pre ++ w ++ post) (hi : i < w.length) :
    V[pre.length+i]? = w[i]? := by
  rw [h,append_assoc,getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    getElem?_append_left hi]

theorem off_chain (h : i < a ∨ a + ps.flatten.length ≤ i)
    (hk : k ≤ 2*J+16) (hw : Winners ps) : Safe F (hidden i k) a ps J := by
  intro xs z ys e hs p q hp h1
  have hz := (hw z (by simp [e])).2
  have hb := ((rel_cover hz).bounds hp).1
  rw [e,flatten_append,flatten_cons,length_append,length_append] at h
  unfold hidden at h1
  omega

private theorem within_piece (hw : Winners ps) (e : ps = xs ++ z :: ys)
    (ha : i = a + xs.flatten.length + j) (hb : i + k - 1 ≤ a + xs.flatten.length + z.length) :
    NoCut (fun c => c ∈ starts a ps) i k := by
  intro c hc h1 h2
  obtain ⟨us,vs,he,hne,hc'⟩ := mem_starts hc
  cases vs with
  | nil => exact hne rfl
  | cons w vs =>
    have hl := (hw w (by simp [he])).1
    obtain ⟨rfl,_⟩ := unique_piece e he (by omega) (by omega)
    omega

theorem safe_chord {x : α} {b : ℕ}
    (hw : Winners ps) (e : ps = xs ++ z :: ys)
    (he : V = pre ++ ps.flatten ++ post)
    (ha : i = pre.length + xs.flatten.length + j)
    (hedge : rel z j b) (hj : j < b)
    (hend : b-j+1 = k-1 ∨ b-j+1 = k)
    (hx : F.Low 0 [x]) (first : V[i]? = some x)
    (last : V[i+k-1]? = some x) :
    Safe F (hidden i k) pre.length ps J ∧ NoCut (fun c => c ∈ starts pre.length ps) i k := by
  have g := rel_cover (hw z (by simp [e])).2
  obtain ⟨b1,b2,_⟩ := g.bounds hedge
  refine ⟨?_,within_piece hw e ha (by omega)⟩
  intro us w vs e' _ u v he' hu hv y hy
  have g' := rel_cover (hw w (by simp [e'])).2
  obtain ⟨c1,c2,_⟩ := g'.bounds he'
  have at_w : V = (pre ++ us.flatten) ++ w ++ (vs.flatten ++ post) := by
    rw [he,e'];simp only [flatten_append,flatten_cons,append_assoc]
  have at_y : V[pre.length+us.flatten.length+u]? = some y := by
    simpa only [length_append] using (position_letter at_w c1).trans hy
  unfold hidden at hu hv
  by_cases hl : pre.length + us.flatten.length + u = i+k-1
  · rw [hl,last] at at_y
    exact Option.some.inj at_y ▸ hx
  obtain ⟨rfl,rfl⟩ := unique_piece e e' (by omega) (by omega)
  have at_x : z[j]? = some x := by
    have h := position_letter at_w b1
    rw [length_append, ← ha] at h
    exact h.symm.trans first
  by_cases h1 : u = j
  · rw [h1,at_x] at hy
    exact Option.some.inj hy ▸ hx
  by_cases h2 : u = b
  · rw [h2, ← g.mono hedge,at_x] at hy
    exact Option.some.inj hy ▸ hx
  have inside := g.plane.confine hedge he' (by omega) (by omega)
  omega

end SameGame.TreeCuts
