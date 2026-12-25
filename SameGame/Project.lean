module

public import SameGame.Visibility

@[expose] public section

/-! Projecting a masked sequence of selector periods onto its visible
commands gives a concatenation of at most one command per leaf per period. -/
namespace SameGame.TreeCuts
open Selector List

variable {α : Type} {M C : ℕ → Prop} {a d n : ℕ} {t : Tree α} {F : Views α}

theorem read_around {p q x y : α}
    (h : Blank M a (flen t) ∧ Clear M (a+flen t) 2 ∧ Shape M C (a+flen t+2) t ∧
      Clear M (a+flen t+2+t.word.length) 4) :
    read M a (t.child p q x y) =
      [q,p] ++ read M (a+flen t+2) t.word ++ Views.leave x y := by
  let b := front x y ([q,p] ++ t.head)
  have len : b.length = flen t := by simp [b,front,flen]; omega
  have e : t.child p q x y = b ++ ([q,p] ++ (t.word ++ Views.leave x y)) := by
    simp only [Tree.child,marker,Tree.word,b,Views.leave,append_assoc]
  have hb : read M a b = [] := read_nil (by rw [len]; exact h.1)
  rw [e,read_append,hb,len,nil_append,read_append,read_eq_self (w := [q,p]) (M := M) (a := a+flen t) h.2.1,read_append]
  rw [show [q,p].length = 2 from rfl,read_eq_self (w := Views.leave x y) (M := M) (a := a+flen t+2+t.word.length) h.2.2.2,append_assoc]

private def Output (F : Views α) (t : Tree α) (z : List α) :=
  ∃ cs : List (List α), cs.length ≤ t.menu.length ∧
    (∀ c ∈ cs, c ∈ t.menu) ∧ z.flatMap F.command = cs.flatten

private theorem child_output {p q x y : α} {l r : List α}
    (hd : F.Delim d p q) (hp : F.Private p q x y t l r)
    (g : Around M C a t (Shape M C (a+flen t+2) t))
    (ih : Shape M C (a+flen t+2) t → Output F t (read M (a+flen t+2) t.word)) :
    Output F t (read M a (t.child p q x y)) := by
  rcases g with ⟨blank,_⟩ | g
  · have e : read M a (t.child p q x y) = [] := read_nil (by rw [width_child]; exact blank)
    exact ⟨[],Nat.zero_le _, by simp,by simp [e]⟩
  · obtain ⟨cs,hn,hm,he⟩ := ih g.2.2.1
    refine ⟨cs,hn,hm,?_⟩
    rw [read_around g,flatMap_append,flatMap_append,hd.reverseDeep.1,hp.ending.1,he,
      nil_append,append_nil]

private theorem tree_output {l r : List α} (h : F.Well d t l r) (g : Shape M C a t) :
    Output F t (read M a t.word) := by
  induction t generalizing a d l r with
  | leaf c =>
    have e : read M a c = c := read_eq_self g
    refine ⟨[c],le_rfl,fun _ h => h,?_⟩
    simpa only [Tree.word,Tree.head,Tree.kids,append_nil,e,flatten_cons,flatten_nil] using
      (show c.flatMap F.command = c from h)
  | node p q xl yl xr yr u v iu iv =>
    obtain ⟨hd,hl,hr,hu,hv⟩ := h
    obtain ⟨cl,gl,gr⟩ := g
    obtain ⟨lcs,nl,ml,el⟩ := child_output hd hl gl (iu hu)
    obtain ⟨rcs,nr,mr,er⟩ := child_output hd hr gr (iv hv)
    refine ⟨lcs ++ rcs,?_,?_,?_⟩
    · rw [Tree.menu,length_append,length_append]
      omega
    · intro c hc
      rw [Tree.menu,mem_append]
      exact (mem_append.mp hc).imp (ml _) (mr _)
    · have eq : read M a [p,q] = [p,q] := read_eq_self cl
      change (read M a ([p,q] ++ (u.child p q xl yl ++ v.child p q xr yr))).flatMap _ = _
      rw [read_append,eq,show [p,q].length = 2 from rfl,read_append,width_child,
        flatMap_append,flatMap_append,hd.deep.1,el,er,nil_append,flatten_append]

private theorem step_power (w : List α) (n : ℕ) : power w (n+1) = power w n ++ w := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power,power,append_assoc,← ih,power]

theorem projection_commands (h : F.Well 0 t [] []) (g : Layout M C t n) :
    ∃ cmds : List (List α), cmds.length ≤ t.menu.length*n ∧
      (∀ c ∈ cmds, c ∈ t.menu) ∧
        (read M 0 (power t.word n)).flatMap F.command = cmds.flatten := by
  induction n with
  | zero => exact ⟨[], Nat.zero_le _,by simp,rfl⟩
  | succ n ih =>
    obtain ⟨xs,lx,hx,ex⟩ := ih (fun m hm => g m (by omega))
    obtain ⟨ys,ly,hy,ey⟩ := tree_output h (g n (by omega))
    refine ⟨xs ++ ys,?_,?_,?_⟩
    · rw [length_append,Nat.mul_succ]
      omega
    · intro c hc
      exact (mem_append.mp hc).elim (hx _) (hy _)
    · rw [step_power,read_append,length_power,Nat.zero_add,flatMap_append,ex,ey,flatten_append]

end SameGame.TreeCuts
