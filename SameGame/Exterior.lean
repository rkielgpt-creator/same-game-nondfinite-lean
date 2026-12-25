module

public import SameGame.Slices

@[expose] public section

/-! Removing a whole local shield from a certificate, and retrieving
the previous and last partners of a specified position. -/
namespace SameGame
open Fan

variable {α : Type} {w : List α} {R : Edges} {i j k : ℕ}

/-- Any ordered union of entire certificate blocks wins. -/
theorem Cover.win_on (g : Cover w R) (xs : List ℕ) (sorted : xs.Pairwise (· < ·))
    (bounds : ∀ x ∈ xs, x < w.length) (closed : ∀ x ∈ xs, ∀ y, R x y → y ∈ xs)
    (a : α) : Win (xs.map fun x => (w[x]?).getD a) := by
  obtain ⟨S,sg,st,sub,full⟩ := star_cover g.plane
  refine win_sorted sg st ?_ xs sorted ?_
  · intro x y h
    rw [g.mono (sub x y h)]
  · intro x hx
    obtain ⟨y,hy⟩ := g.total x (bounds x hx)
    obtain ⟨z,hz⟩ := full x y hy
    exact ⟨z,closed x hx z (sub x z hz),hz⟩

theorem Cover.exterior (g : Cover w R) (h : R i j) (hij : i < j)
    (left : ∀ k, k < i → ¬ R i k) (right : ∀ k, j < k → ¬ R i k) :
    Win (w.take i ++ w.drop (j+1)) := by
  obtain ⟨hi,hj,_⟩ := g.bounds h
  let a := w[i]
  let c : ℕ → α := fun x => (w[x]?).getD a
  let xs := List.range i ++ List.range' (j+1) (w.length-(j+1))
  have mem (x : ℕ) : x ∈ xs ↔ x < w.length ∧ (x < i ∨ j < x) := by
    simp only [xs,List.mem_append,List.mem_range,List.mem_range'_1]
    omega
  have sorted : xs.Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_lt_range,List.pairwise_lt_range' 1,?_⟩
    intro x hx y hy
    rw [List.mem_range] at hx
    rw [List.mem_range'_1] at hy
    omega
  have closed : ∀ x ∈ xs, ∀ y, R x y → y ∈ xs := by
    intro x hx y hy
    obtain ⟨_,hx⟩ := (mem x).mp hx
    refine (mem y).mpr ⟨(g.bounds hy).2.1,?_⟩
    have ne : ¬ R i x := hx.elim (left x) (right x)
    by_cases e : y = i
    · subst y; exact False.elim (ne (g.symm hy))
    by_cases e' : y = j
    · subst y; exact False.elim (ne (g.block h (g.symm hy) (by omega)))
    by_contra! bad
    obtain ⟨_,_⟩ := g.plane.confine h (g.symm hy) (by omega) (by omega)
    omega
  have f : w.take i = (List.range i).map c := by
    apply List.ext_getElem
    · simp; omega
    intro x hx _
    rw [List.getElem_take,List.getElem_map,List.getElem_range]
    simp [c,List.getElem?_eq_getElem (show x < w.length by simp at hx; omega)]
  have b : w.drop (j+1) = (List.range' (j+1) (w.length-(j+1))).map c := by
    apply List.ext_getElem
    · simp
    intro x hx _
    rw [List.getElem_drop,List.getElem_map,List.getElem_range',one_mul]
    simp [c,List.getElem?_eq_getElem (show j + 1 + x < w.length by simp at hx; omega)]
  rw [f,b,← List.map_append]
  exact g.win_on xs sorted (fun x hx => ((mem x).mp hx).1) closed a

theorem Cover.last (g : Cover w R) (hi : i < w.length)
    (left : ∀ k, k < i → ¬ R i k) :
    ∃ j, i < j ∧ R i j ∧ ∀ k, j < k → ¬ R i k := by
  obtain ⟨y,hy⟩ := g.total i hi
  let M := neighbors w.length R i
  have hn : M.Nonempty := ⟨y,(mem_neighbors g.plane).mpr hy⟩
  let j := M.max' hn
  have h : R i j := (mem_neighbors g.plane).mp (M.max'_mem hn)
  have ne := (g.bounds h).2.2
  have lt : i < j := by
    by_contra! bad
    exact left j (by omega) h
  refine ⟨j,lt,h,?_⟩
  intro k hlt hk
  exact Nat.not_le_of_lt hlt (Finset.le_max' M k ((mem_neighbors g.plane).mpr hk))

theorem Cover.previous (g : Cover w R) (h : R i k) (lt : k < i) :
    ∃ j, j < i ∧ R j i ∧ Win ((w.drop (j+1)).take (i-(j+1))) := by
  let M := (neighbors w.length R i).filter (· < i)
  have mem (x : ℕ) : x ∈ M ↔ R i x ∧ x < i := by
    rw [Finset.mem_filter,mem_neighbors g.plane]
  have hn : M.Nonempty := ⟨k,(mem _).mpr ⟨h,lt⟩⟩
  let j := M.max' hn
  obtain ⟨hij,hlt⟩ := (mem j).mp (M.max'_mem hn)
  refine ⟨j,hlt,g.symm hij,g.gap hlt (g.symm hij) ?_⟩
  intro l hl hl' h'
  have hlM := (mem l).mpr ⟨g.block hij h' (by omega),hl'⟩
  exact Nat.not_le_of_lt hl (M.le_max' l hlM)

end SameGame
