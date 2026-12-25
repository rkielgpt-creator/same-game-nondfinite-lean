module

public import SameGame.LinearShield
public import SameGame.MaskSafety
public import SameGame.Mask

@[expose] public section

/-! Locating a shield in the certificate of a shortest witness.
Only openings inside the witness need a chord. A front that starts
before the witness can only meet the discarded prefix. -/
namespace SameGame.TreeCuts
open Selector List

variable {α : Type} {F : Views α} {V pre post l r z : List α} {p q x y : α}
  {ps xs ys : List (List α)} {t : Selector.Tree α} {i j k m n a b J : ℕ}

private theorem ends (u s r : List α) (x y : α) :
    let w := s ++ [y,y,x,x]
    (u ++ w ++ r)[u.length+w.length-1]? = some x := by
  simp only [length_append,length_cons,length_nil]
  rw [show u.length+(s.length+(0+1+1+1+1))-1 = (u ++ s).length+3 by
    rw [length_append]; omega, ← append_assoc u s _,append_assoc (u ++ s)]
  rw [getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rfl

private theorem boundaries (h : V = l ++ t.child p q x y ++ r) (hm : m < n) :
    let i := m*V.length + l.length
    (power V n)[i]? = some x ∧
    (power V n)[i+flen t-1]? = some x ∧
    (power V n)[i+width t false-1]? = some x := by
  let u := power V m ++ l
  let z := r ++ power V (n-(m+1))
  have e : power V n = u ++ t.child p q x y ++ z := by
    conv => lhs; rw [show n = m + ((n-(m+1))+1) by omega,Views.power_add,power]
    simp only [u,z]
    conv => lhs; rhs; lhs; rw [h]
    simp only [append_assoc]
  have lu : m*V.length+l.length = u.length := by simp [u]
  let data := [q,p] ++ t.head
  let bank := [x,y] ++ dup data.reverse
  let body := data ++ t.kids
  let start := bank ++ [y,y,x,x]
  have l1 : flen t = start.length := by
    simp only [flen,start,bank,data,length_append,length_reverse,length_dup,
      length_nil,length_cons]; omega
  dsimp only
  rw [lu,e,l1,← width_child t p q x y]
  change (u ++ (start ++ body ++ [y,y,x,x]) ++ z)[u.length]? = some x ∧
    (u ++ (start ++ body ++ [y,y,x,x]) ++ z)[u.length+start.length-1]? = some x ∧
    (u ++ (start ++ body ++ [y,y,x,x]) ++ z)[u.length+(start ++ body ++ [y,y,x,x]).length-1]? = some x
  refine ⟨?_,?_,ends u (start ++ body) z x y⟩
  · rw [append_assoc,getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  · simpa only [start,append_assoc] using ends u bank (body ++ [y,y,x,x] ++ z) x y

theorem hide_of_shortest (hn : LosesThrough V n) (hw : Winners ps)
    (he : power V n = pre ++ ps.flatten ++ post)
    (short : Shortest (power V n) ps) :
    Hide F V (fun c => c ∈ starts pre.length ps) pre.length ps n J := by
  intro p q x y u l r priv here cmd m hm
  let i := m*V.length+l.length
  by_cases outside : i < pre.length ∨ pre.length + ps.flatten.length ≤ i
  · left
    apply off_chain outside _ hw
    cases u with
    | leaf w =>
      have := cmd w (by simp [Selector.Tree.menu])
      simp only [flen,Selector.Tree.head]
      omega
    | node =>
      simp only [flen,Selector.Tree.head,length_cons,length_nil]
      omega
  obtain ⟨xs,z,ys,e,left,right⟩ := piece_at (ps := ps) pre.length (i := i)
    (by omega) (by omega)
  let j := i-(pre.length+xs.flatten.length)
  have hj : i = pre.length+xs.flatten.length+j := by unfold j; omega
  have eq : power V n = (pre ++ xs.flatten) ++ z ++ (ys.flatten ++ post) := by
    rw [he,e]; simp only [flatten_append,flatten_cons,append_assoc]
  have win := (hw z (by simp [e])).2
  obtain ⟨k,hk,edge,last⟩ := priv.local_partner here
    (fun d hd => hn _ (Nat.succ_pos d) hd) eq hm (i := j)
    (by rw [length_append]; exact hj.symm) (rel_cover win) (by omega)
    (short.piece hw e he)
  obtain ⟨first,frontEnd,backEnd⟩ := boundaries here hm
  have lf : (front x y ([q,p] ++ u.head)).length = flen u := by
    simp only [front,flen,length_append,length_cons,length_nil,length_dup,length_reverse]
    omega
  rw [lf,width_child] at last
  by_cases e1 : k-j+1 = flen u - 1 ∨ k-j+1 = flen u
  · exact .inl (safe_chord (J := J) hw e he hj edge hk e1 priv.ignored first frontEnd).1
  exact .inr (safe_chord hw e he hj edge hk (k := width u false) (by tauto)
    priv.ignored first backEnd)

end SameGame.TreeCuts
