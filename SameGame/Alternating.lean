module

public import SameGame.Visibility

@[expose] public section

/-!
# A winning projection made up of equal alternating pairs is empty

Restrict visibility to the tested interval. Every period contributes
either nothing or one copy of the pair. The restriction can keep a
whole occurrence of the marker or none of it, as neither endpoint
cuts a marker under consideration.
-/

namespace SameGame.TreeCuts
open List Selector

variable {α : Type} {M N : ℕ → Prop} {a n : ℕ}
  {V l w r pre s post : List α} {f : α → List Bool}

private theorem read_same (h : ∀ i, a ≤ i → i < a+w.length → (M i ↔ N i)) :
    read M a w = read N a w := by
  induction w generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [length_cons] at h
    rw [read,read, ih (a := a+1) (fun i hi hi' => h i (by omega) (by omega))]
    have ha := h a le_rfl (by omega)
    by_cases hm : M a
    · simp [hm,ha.mp hm]
    · simp [hm,mt ha.mpr hm]

private theorem period_read (hV : V = l ++ w ++ r)
    (out : (l ++ r).flatMap f = []) :
    (read N a V).flatMap f = (read N (a+l.length) w).flatMap f := by
  rw [flatMap_append,append_eq_nil_iff] at out
  have erased {u : List α} (b : ℕ) (h : u.flatMap f = []) : (read N b u).flatMap f = [] :=
    flatMap_eq_nil_iff.mpr fun x hx => flatMap_eq_nil_iff.mp h x (read_sub N b u x hx)
  rw [hV,read_append,read_append,flatMap_append,flatMap_append,erased _ out.1,
    erased _ out.2,nil_append,append_nil]

private theorem pairs_only
    (step : ∀ m < n, (read N (m*V.length) V).flatMap f = [] ∨
      (read N (m*V.length) V).flatMap f = [false,true]) :
    (∃ k, (read N 0 (power V n)).flatMap f = power [false,true] k) ∧
    ((read N 0 (power V n)).flatMap f = [] →
      ∀ m < n, (read N (m*V.length) V).flatMap f = []) := by
  induction n with
  | zero => exact ⟨⟨0,rfl⟩,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨⟨k,eq⟩,silent⟩ := ih (fun m hm => step m (by omega))
    have hp : power V (n+1) = power V n ++ V := by
      rw [Views.power_add,power,power,append_nil]
    rw [hp,read_append,length_power,zero_add,flatMap_append]
    constructor
    · rw [eq]
      rcases step n (by omega) with h|h
      · exact ⟨k,by rw [h,append_nil]⟩
      · exact ⟨k+1,by rw [h,Views.power_add,power,power,append_nil]⟩
    · intro h m hm
      obtain ⟨h1,h2⟩ := append_eq_nil_iff.mp h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl|hlt
      · exact h2
      · exact silent h1 m hlt

/-- If each occurrence touching the interval contributes only a pair
or nothing, no occurrence inside the winning interval contributes a pair. -/
theorem silent (he : power V n = pre ++ s ++ post) (hV : V = l ++ w ++ r)
    (out : (l ++ r).flatMap f = []) (hwin : Win ((read M pre.length s).flatMap f))
    (inside : ∀ m < n, let i := m*V.length+l.length
      pre.length < i+w.length → i < pre.length+s.length →
      pre.length ≤ i ∧ i+w.length ≤ pre.length+s.length ∧
        ((read M i w).flatMap f = [] ∨ (read M i w).flatMap f = [false,true])) :
    ∀ m < n, let i := m*V.length+l.length
      pre.length ≤ i → i+w.length ≤ pre.length+s.length → (read M i w).flatMap f = [] := by
  let N := fun i => M i ∧ pre.length ≤ i ∧ i < pre.length+s.length
  have same {b : ℕ} {u : List α} (hl : pre.length ≤ b)
      (hr : b+u.length ≤ pre.length+s.length) : read N b u = read M b u := by
    apply read_same
    intro i lo hi
    exact ⟨fun h => h.1,fun h => ⟨h,by omega,by omega⟩⟩
  have whole : read N 0 (power V n) = read M pre.length s := by
    have hp : read N 0 pre = [] := read_nil (by
      intro i _ hi h
      have := h.2.1
      omega)
    have ht : read N (pre.length+s.length) post = [] := read_nil (by
      intro i lo _ h
      exact Nat.not_lt_of_le lo h.2.2)
    rw [he,read_append,read_append,length_append,zero_add,zero_add,hp,ht,append_nil,
      nil_append,same le_rfl le_rfl]
  have step : ∀ m < n, (read N (m*V.length) V).flatMap f = [] ∨
      (read N (m*V.length) V).flatMap f = [false,true] := by
    intro m hm
    rw [period_read hV out]
    by_cases h : pre.length < m*V.length+l.length+w.length ∧
        m*V.length+l.length < pre.length+s.length
    · obtain ⟨hl,hr,he'⟩ := inside m hm h.1 h.2
      rw [same hl hr]
      exact he'
    · left
      rw [read_nil,flatMap_nil]
      intro i lo hi hy
      obtain ⟨_,hl,hr⟩ := hy
      exact h ⟨by omega,by omega⟩
  obtain ⟨⟨k,hk⟩,none⟩ := pairs_only step
  have empty : (read N 0 (power V n)).flatMap f = [] := by
    rw [hk]
    cases k with
    | zero => rfl
    | succ k =>
      rw [← whole,hk] at hwin
      exact False.elim (alt_loses (Nat.succ_pos _) hwin)
  intro m hm i lo hi
  have hh := none empty m hm
  rw [period_read hV out,same lo hi] at hh
  exact hh

end SameGame.TreeCuts
