module

public import Mathlib.Data.List.Chain

@[expose] public section

/-! # The binary obstruction to the code in Section 6

A reduced binary word alternates. Two words of a common length
therefore agree on a contiguous factor missing at most one letter.
-/
namespace SameGame.Binary
open List

private theorem same_start {a : Fin 2} {x y : List (Fin 2)}
    (hx : IsChain (· ≠ ·) (a :: x)) (hy : IsChain (· ≠ ·) (a :: y))
    (len : x.length ≤ y.length) : a :: x <+: a :: y := by
  induction x generalizing a y with
  | nil => simp
  | cons b x ih =>
    cases y with
    | nil => simp at len
    | cons c y =>
      obtain ⟨hb,hx⟩ := isChain_cons_cons.mp hx
      obtain ⟨hc,hy⟩ := isChain_cons_cons.mp hy
      have eq : b = c := by omega
      subst c
      exact cons_prefix_cons.mpr ⟨rfl, ih hx hy (by simpa using len)⟩

theorem overlap {u v : List (Fin 2)}
    (hu : IsChain (· ≠ ·) u) (hv : IsChain (· ≠ ·) v)
    (len : u.length = v.length) :
    ∃ z, z <:+: u ∧ z <:+: v ∧ u.length - 1 ≤ z.length := by
  cases u with
  | nil => exact ⟨[],nil_infix,nil_infix,by simp⟩
  | cons a x =>
    cases v with
    | nil => simp at len
    | cons b y =>
      by_cases e : a = b
      · subst b
        exact ⟨_,infix_rfl,(same_start hu hv (by simp at len; omega)).isInfix,by omega⟩
      cases x with
      | nil => exact ⟨[],nil_infix,nil_infix,by simp⟩
      | cons c x =>
        obtain ⟨hc,hx⟩ := isChain_cons_cons.mp hu
        have eq : c = b := by omega
        subst c
        exact ⟨b :: x,infix_cons infix_rfl,
          (same_start hx hv (by simp at len; omega)).isInfix,by simp⟩

/-- The common-factor bound and length inequality in Lemma 11 cannot
both hold over two letters when the permitted overlap b is positive. -/
theorem length_obstruction {K b : ℕ} (hb : 1 ≤ b) {u v : List (Fin 2)}
    (hu : IsChain (· ≠ ·) u) (hv : IsChain (· ≠ ·) v)
    (len : u.length = v.length)
    (bound : ∀ z, z <:+: u → z <:+: v → z.length ≤ b) :
    u.length ≤ (6*K+8)*b := by
  obtain ⟨z,zu,zv,h⟩ := overlap hu hv len
  have le := bound z zu zv
  rw [Nat.add_mul]
  omega

end SameGame.Binary
