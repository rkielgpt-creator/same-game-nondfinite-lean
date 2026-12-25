module

public import SameGame.SelectorLower
public import SameGame.Exterior

@[expose] public section

/-!
# Linear shields for shortest winning prefixes

An opening in a winning factor of the n-th power has no earlier
certificate partner if all positive exponents below n lose.
Its last partner must be local if the factor has
no shorter nonempty winning prefix. Otherwise, replacing the prefix of
the marker up to that partner by the corresponding prefix in the first
copy removes a positive number of complete periods.
-/

namespace SameGame.Selector.Views.Private

open List

variable {α : Type} {F : Views α} {p q x y : α} {t : Tree α}
  {V w l r pre post : List α} {m n i j : Nat} {R : Nat → Nat → Prop}

private theorem split_at_letter (hi : w[i]? = some x) :
    w = w.take i ++ x :: w.drop (i+1) := by
  obtain ⟨hw, hx⟩ := List.getElem?_eq_some_iff.mp hi
  rw [← hx, ← drop_eq_getElem_cons hw, take_append_drop]

private theorem split_at_open (he : V = l ++ t.child p q x y ++ r)
    (hp : power V n = pre ++ w ++ post) (hm : m < n)
    (hi : pre.length + i = m * V.length + l.length) (hw : i < w.length) :
    pre ++ w.take i = power V m ++ l ∧ w[i]? = some x := by
  have ea : power V n = (pre ++ w.take i) ++ (w.drop i ++ post) := by
    rw [hp, append_assoc pre (w.take i), ← append_assoc (w.take i),take_append_drop,append_assoc]
  have eb : power V n =
      (power V m ++ l) ++ (t.child p q x y ++ r ++ power V (n-(m+1))) := by
    conv => lhs; rw [show n = m + ((n-(m+1))+1) by omega, power_add, power]
    simp only [he, append_assoc]
  obtain ⟨ha,hb⟩ := append_inj (ea.symm.trans eb) (by
    rw [length_append,length_append,length_take_of_le hw.le,length_power,hi])
  rw [drop_eq_getElem_cons hw,cons_append] at hb
  refine ⟨ha,List.getElem?_eq_some_iff.mpr ⟨hw,?_⟩⟩
  exact (cons.inj hb).1

private theorem no_earlier (h : F.Private p q x y t l r)
    (he : V = l ++ t.child p q x y ++ r) (hn : ∀ d, d+1 < n → ¬Win (power V (d+1)))
    (hm : m < n) (ha : pre ++ w.take i = power V m ++ l)
    (hx : w[i]? = some x) (g : Cover w R) :
    ∀ k, k < i → ¬ R i k := by
  intro k hk hik
  obtain ⟨j,hj,hji,hwin⟩ := g.previous hik hk
  have hrot : ∀ d < m, ¬Win (power h.site.period (d+1)) := by
    intro d hd hw
    rw [h.site_eq] at hw
    apply hn d (by omega)
    rw [he, append_assoc]
    exact (win_laws α).rot_power _ _ _ hw
  have ht : w.take i =
      w.take j ++ x :: (w.drop (j+1)).take (i-(j+1)) := by
    conv => lhs; rw [show i = (j+1)+(i-(j+1)) by omega,take_add,take_add_one,g.mono hji,hx]
    simp
  apply h.site.exterior hrot (a := r ++ pre ++ w.take j) _ hwin
  rw [h.site_eq]
  change (r ++ l) ++ power ((t.child p q x y ++ r) ++ l) m = _
  rw [append_assoc, ← shift, ← append_assoc l, ← he, ← ha, ht]
  simp only [append_assoc]
  rfl

private theorem locate_power (h : F.Private p q x y t l r)
    (he : V = l ++ t.child p q x y ++ r)
    {A B : List α} (e : power V n = A ++ x :: B) :
    ∃ k < n, ∃ u v, t.child p q x y = u ++ x :: v ∧
      A = power V k ++ l ++ u ∧ B = v ++ r ++ power V (n-(k+1)) := by
  induction n generalizing A with
  | zero => simp [power] at e
  | succ n ih =>
    rw [power] at e
    rcases locate_letter e with ⟨b,eb,rfl⟩ | ⟨a,rfl,ea⟩
    · have hn := h.freshX
      simp only [mem_append,not_or] at hn
      rw [he] at eb
      rcases locate_letter eb with ⟨v,ev,rfl⟩ | ⟨u,_,eu⟩
      · rcases locate_letter ev with ⟨z,ez,_⟩ | ⟨u,rfl,eu⟩
        · exact False.elim (hn.2.2 (mem_iff_append.mpr ⟨_,_,ez⟩))
        · exact ⟨0, Nat.zero_lt_succ _,u,v,eu,by simp [power],by simp⟩
      · exact False.elim (hn.2.1 (mem_iff_append.mpr ⟨_,_,eu⟩))
    · obtain ⟨k,hk,u,v,hu,ha,hb⟩ := ih ea
      exact ⟨k+1,by omega,u,v,hu,by simp [power,ha],by simpa using hb⟩

private theorem prefix_types (h : F.Private p q x y t l r)
    {u v : List α} (hu : t.child p q x y = u ++ x :: v) (hne : u ≠ []) :
    Win (u ++ [x]) ∧
      ((u ++ [x]).length = (front x y ([q,p] ++ t.head)).length - 1 ∨
       (u ++ [x]).length = (front x y ([q,p] ++ t.head)).length ∨
       (u ++ [x]).length = (t.child p q x y).length - 1 ∨
       (u ++ [x]).length = (t.child p q x y).length) := by
  have hv : h.site.Residue v := by
    cases u with
    | nil => contradiction
    | cons z u =>
      have hh : x = z := (cons.inj hu).1
      subst z
      exact (h.site.residue_of_suffix (a := u) hu).1
  have ee : t.child p q x y = (u ++ [x]) ++ v := by simp [hu]
  have hh := Tree.erase_kids canPairWin (win_laws α) t
  rcases hv with hv | hv | hv | hv
  · have e : u ++ [x] = [x,y] ++ dup ([q,p] ++ t.head).reverse ++ [y,y,x] := by
      apply append_cancel_right (bs := v)
      rw [← ee,hv]
      simp [Tree.child, marker, front, Site.selectTail, Site.body, site]
    rw [e]
    refine ⟨Covers.accept (erase_front_short canPairWin (win_laws α) _ _ _) Win.nil,.inl ?_⟩
    simp [front]
  · have e : u ++ [x] = front x y ([q,p] ++ t.head) := by
      apply append_cancel_right (bs := v)
      rw [← ee,hv]
      simp [Tree.child, marker, Site.selectTail, Site.body, site]
    rw [e]
    exact ⟨Covers.accept (erase_front canPairWin (win_laws α) _ _ _) Win.nil,.inr (.inl rfl)⟩
  · have e : u ++ [x] = front x y ([q,p] ++ t.head) ++
        (([q,p] ++ t.head) ++ t.kids) ++ [y,y,x] := by
      apply append_cancel_right (bs := v)
      rw [← ee,hv]
      simp [Tree.child,marker,site]
    refine ⟨e.symm ▸ Covers.accept (skip_short canPairWin (win_laws α) _ _ _ hh) Win.nil,
      .inr (.inr (.inl ?_))⟩
    rw [ee,hv]
    simp
  · rw [hv,append_nil] at ee
    exact ⟨ee ▸ Covers.accept (Tree.skip_child canPairWin (win_laws α) _ _ _ _ _) Win.nil,
      .inr (.inr (.inr (congrArg length ee.symm)))⟩

/-- In a winning factor of minimal positive length at a fixed start,
the last partner closes one of the four erasable local prefixes. -/
theorem last_local_partner (h : F.Private p q x y t l r)
    (he : V = l ++ t.child p q x y ++ r)
    (hn : ∀ d, d+1 < n → ¬Win (power V (d+1)))
    (hp : power V n = pre ++ w ++ post) (hm : m < n)
    (hi : pre.length + i = m * V.length + l.length)
    (g : Cover w R) (hw : i < w.length)
    (hmin : ∀ w' post', Win w' → 0 < w'.length →
      power V n = pre ++ w' ++ post ++ post' → w.length ≤ w'.length) :
    (∀ k, k < i → ¬ R i k) ∧
    ∃ j, i < j ∧ R i j ∧ (∀ k, j < k → ¬ R i k) ∧
      (j-i+1 = (front x y ([q,p] ++ t.head)).length - 1 ∨
       j-i+1 = (front x y ([q,p] ++ t.head)).length ∨
       j-i+1 = (t.child p q x y).length - 1 ∨
       j-i+1 = (t.child p q x y).length) := by
  obtain ⟨ha,hx⟩ := split_at_open he hp hm hi hw
  have left := h.no_earlier he hn hm ha hx g
  obtain ⟨j,hij,hijR,right⟩ := g.last hw left
  have hj := (g.bounds hijR).2.1
  have hxj : w[j]? = some x := (g.mono hijR).symm.trans hx
  have es : power V n = (pre ++ w.take j) ++ x :: (w.drop (j+1) ++ post) := by
    rw [hp]
    conv => lhs; rw [split_at_letter hxj]
    simp only [append_assoc,cons_append]
  obtain ⟨k,hk,u,v,hu,hb,hc⟩ := h.locate_power he es
  have hne : u ≠ [] := by
    rintro rfl
    rw [append_nil] at hb
    exact h.no_earlier he hn hk hb hxj g i hij (g.symm hijR)
  obtain ⟨hwin,ht⟩ := h.prefix_types hu hne
  have hb' := congrArg length hb
  simp only [length_append,length_take_of_le hj.le,length_power] at hb'
  have hV : u.length < V.length := by
    rw [he,hu]
    simp only [length_append,length_cons]
    omega
  have hmk : m ≤ k := by
    by_contra! hlt
    have hmul := Nat.mul_le_mul_right V.length (show k+1 ≤ m by omega)
    rw [Nat.succ_mul] at hmul
    omega
  refine ⟨left,j,hij,hijR,right,?_⟩
  by_cases e : m = k
  · subst k
    rw [show j-i+1 = (u ++ [x]).length by simp; omega]
    exact ht

  · let short := w.take i ++ (u ++ [x]) ++ w.drop (j+1)
    have hs : Win short := hwin.insert _ _ (g.exterior hijR hij left right)
    have hlen : short.length = i + (u.length+1) + (w.length-(j+1)) := by
      simp only [short,length_append,length_take_of_le hw.le,length_drop,length_cons,length_nil]
    have eq : power V n = pre ++ short ++ post ++ power V (k-m) := by
      have aux : power V n = power V m ++ (V ++ power V (n-(m+1))) := by
        conv => lhs; rw [show n = m + ((n-(m+1))+1) by omega, power_add, power]
      unfold short
      rw [aux, ← append_assoc pre _ (w.drop (j+1)), ← append_assoc pre _ (u ++ [x]),ha]
      rw [append_assoc _ (w.drop (j+1)) post,hc]
      conv => lhs; rhs; lhs; rw [he,hu]
      rw [append_assoc _ _ (power V (k-m)),append_assoc _ _ (power V (k-m)),
        ← power_add,show n-(k+1)+(k-m) = n-(m+1) by omega]
      simp only [append_assoc,cons_append,nil_append]
    have le := hmin short (power V (k-m)) hs (by omega) eq
    have hh := Nat.mul_le_mul_right V.length (show m+1 ≤ k by omega)
    rw [Nat.succ_mul] at hh
    omega

/-- A local chord suffices for the visibility construction. -/
theorem local_partner (h : F.Private p q x y t l r)
    (he : V = l ++ t.child p q x y ++ r)
    (hn : ∀ d < n, ¬Win (power V (d+1)))
    (hp : power V n = pre ++ w ++ post) (hm : m < n)
    (hi : pre.length + i = m * V.length + l.length)
    (g : Cover w R) (hw : i < w.length)
    (hmin : ∀ w' post', Win w' → 0 < w'.length →
      power V n = pre ++ w' ++ post ++ post' → w.length ≤ w'.length) :
    ∃ j, i < j ∧ R i j ∧
      (j-i+1 = (front x y ([q,p] ++ t.head)).length - 1 ∨
       j-i+1 = (front x y ([q,p] ++ t.head)).length ∨
       j-i+1 = (t.child p q x y).length - 1 ∨
       j-i+1 = (t.child p q x y).length) := by
  obtain ⟨_,j,hij,hr,_,hshape⟩ :=
    h.last_local_partner he (fun d hd => hn d (by omega)) hp hm hi g hw hmin
  exact ⟨j,hij,hr,hshape⟩

end SameGame.Selector.Views.Private
