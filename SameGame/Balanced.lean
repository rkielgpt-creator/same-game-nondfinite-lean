module

public import SameGame.Privacy
public import SameGame.TreeCuts
public import SameGame.Sizes
public import Mathlib.Data.List.OfFn

@[expose] public section

/-! Existence of the balanced selector with the specified alphabet budget.
The private symbols are assigned once, in preorder, independently of the
contents of the menu. -/
namespace SameGame.Selector.Tree

open List TreeCuts

private theorem make {α : Type} (h : ℕ) (ws : List (List α)) (ms : List α)
    (hpos : 0 < ws.length) (hle : ws.length ≤ 2^h) (hlen : ms.length+6 = 6*ws.length) :
    ∃ t : Tree α, t.menu = ws ∧ t.markers = ms ∧ height t ≤ h := by
  induction h using Nat.strong_induction_on generalizing ws ms with
  | ind h ih =>
    by_cases one : ws.length = 1
    · obtain ⟨w,rfl⟩ := length_eq_one_iff.mp one
      have hem : ms = [] := length_eq_zero_iff.mp (by omega)
      exact ⟨.leaf w, rfl, hem.symm, Nat.zero_le _⟩
    cases h with
    | zero => simp only [pow_zero] at hle; omega
    | succ h =>
      rw [pow_succ] at hle
      have six : ∃ p q x y z w rem, ms = p :: q :: x :: y :: z :: w :: rem := by
        rcases ms with _|⟨p,_|⟨q,_|⟨x,_|⟨y,_|⟨z,_|⟨w,rem⟩⟩⟩⟩⟩⟩ <;>
          simp only [length_cons,length_nil] at hlen <;> try omega
        exact ⟨p,q,x,y,z,w,rem,rfl⟩
      obtain ⟨p,q,x,y,z,w,rem,rfl⟩ := six
      simp only [length_cons] at hlen
      let a := ws.length/2
      let b := 6*(a-1)
      have al : (ws.take a).length = a := by rw [length_take]; unfold a; omega
      have bl : (rem.take b).length = b := by rw [length_take]; unfold b a; omega
      obtain ⟨u,um,ux,uh⟩ := ih h (by omega) (ws.take a) (rem.take b)
        (by unfold a at *; omega) (by unfold a at *; omega) (by unfold b a at *; omega)
      obtain ⟨v,vm,vx,vh⟩ := ih h (by omega) (ws.drop a) (rem.drop b)
        (by rw [length_drop]; unfold a; omega) (by rw [length_drop]; unfold a; omega)
        (by rw [length_drop,length_drop]; unfold b a; omega)
      refine ⟨.node p q x y z w u v, ?_, ?_, ?_⟩
      · rw [menu,um,vm,take_append_drop]
      · rw [markers,ux,vx,append_assoc,take_append_drop]; rfl
      · rw [height]; omega

open Sizes in
theorem balanced {m B : ℕ} (ws : List (List (Fin (a m))))
    (count : ws.length = r m) (budget : a m = B + 6*(r m-1))
    (small : ∀ w ∈ ws, ∀ i ∈ w, i.val < B) :
    ∃ t : Tree (Fin (a m)), t.menu = ws ∧ t.markers.Nodup ∧
      t.markers.Disjoint t.menu.flatten ∧ height t ≤ H m ∧ t.head.length = 2 := by
  let g : Fin (6*(r m-1)) → Fin (a m) := fun i => ⟨B + i.val, by omega⟩
  have r2 : 2 ≤ r m := by unfold r; omega
  obtain ⟨t, tm, tx, th⟩ := make (H m) ws (ofFn g) (by omega)
    (by rw [count]; exact Nat.le_pow_clog (by decide : 1 < 2) _)
    (by rw [length_ofFn]; omega)
  refine ⟨t,tm,?_,?_,th,?_⟩
  · rw [tx, Nodup, pairwise_ofFn]
    intro i j hlt he
    have h := congrArg Fin.val he
    simp only [g] at h
    omega
  · rw [tm,tx]
    intro i hi hw
    obtain ⟨j,rfl⟩ := mem_ofFn.mp hi
    obtain ⟨w,hw,hw'⟩ := mem_flatten.mp hw
    have hh := small _ hw _ hw'
    simp only [g] at hh
    omega
  · cases t with
    | node => rfl
    | leaf w =>
      rw [← tm,menu,length_cons,length_nil] at count
      omega

end SameGame.Selector.Tree
