module

public import SameGame.MenuGraph

@[expose] public section

/-!
# The finite token alphabet

We enumerate all state and parenthesis names from the two copies, in the
same order as the companion program. Each gets 400 letters. The index of
a letter in this enumeration leaves exactly the last 6(r-1) indices free.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace SameGame.Menu
open Graph Commands PathWords

def namesAt (i : Bool) (p : Axes) : List Name :=
  (grid p.a p.b).map (fun z => .inl (i, .L p z.1 z.2)) ++
  (grid p.a p.b).map (fun z => .inl (i, .P p z.1 z.2)) ++
  (grid p.a p.c).map (fun z => .inl (i, .H p z.1 z.2)) ++
  (grid p.b p.c).map (fun z => .inl (i, .T p z.1 z.2)) ++
  (grid p.b p.c).map (fun z => .inl (i, .R p z.1 z.2)) ++
  (List.finRange p.b).map (fun y => .inr (.ordinary i (.A p y))) ++
  [.inr (.ordinary i (.F p)),.inr (.ordinary i (.G p))]

def names (q : Axes) : List Name :=
  (copies q).flatMap (fun z => namesAt z.1 z.2) ++ [.inr .reset]

@[simp] theorem length_namesAt (i : Bool) (p : Axes) :
    (namesAt i p).length = 2*(p.a*p.b) + p.a*p.c + 2*(p.b*p.c) + p.b + 2 := by
  simp [namesAt]
  ring

theorem count_names (m : ℕ) (hm : 2 ≤ m) :
    (names (moduli m hm)).length = 100*m*(m+1)+20+(16*m+33) := by
  simp [names,copies,List.product,orders,Axes.left,Axes.right,moduli]
  ring

theorem namesAt_subset {i : Bool} {p q : Axes} (h : p ∈ orders q) :
    namesAt i p ⊆ names q := by
  intro n hn
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(i,p), mem_copies.mpr h, hn⟩)

theorem mem_state {q : Axes} {s : State} (i : Bool) (h : s.order ∈ orders q) :
    Sum.inl (i,s) ∈ names q := by
  apply namesAt_subset (i := i) h
  cases s <;> simp [namesAt,State.order]

theorem mem_A {q p : Axes} (i : Bool) (y : Fin p.b) (h : p ∈ orders q) :
    Sum.inr (.ordinary i (.A p y)) ∈ names q := by
  apply namesAt_subset (i := i) h
  simp [namesAt]

theorem mem_F {q p : Axes} (i : Bool) (h : p ∈ orders q) :
    Sum.inr (.ordinary i (.F p)) ∈ names q := by
  apply namesAt_subset (i := i) h
  simp [namesAt]

theorem mem_G {q p : Axes} (i : Bool) (h : p ∈ orders q) :
    Sum.inr (.ordinary i (.G p)) ∈ names q := by
  apply namesAt_subset (i := i) h
  simp [namesAt]

theorem mem_reset (q : Axes) : Sum.inr .reset ∈ names q := by simp [names]

private def owner : Name → Option (Bool × Axes)
  | .inl (i,s) => some (i,s.order)
  | .inr (.ordinary i (.A p _)) | .inr (.ordinary i (.F p))
  | .inr (.ordinary i (.G p)) => some (i,p)
  | .inr .reset => none

private theorem owner_namesAt {n : Name} {i : Bool} {p : Axes}
    (h : n ∈ namesAt i p) : owner n = some (i,p) := by
  simp only [namesAt,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (((((⟨_,_,rfl⟩|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|⟨_,_,rfl⟩)|rfl|rfl
    <;> rfl

private theorem disjoint_maps {α β : Type} {f : α → Name} {g : β → Name}
    {xs : List α} {ys : List β} (h : ∀ x y, f x ≠ g y) :
    List.Disjoint (xs.map f) (ys.map g) := by
  intro n hn hm
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hn
  obtain ⟨y,_,e⟩ := List.mem_map.mp hm
  exact h x y e.symm

theorem nodup_namesAt (i : Bool) (p : Axes) : (namesAt i p).Nodup := by
  simp only [namesAt,List.nodup_append,List.disjoint_append_left]
  repeat' apply And.intro
  all_goals first
    | apply List.Nodup.map
      · simp [Function.Injective, Prod.forall]
      · first | exact nodup_grid .. | exact List.nodup_finRange _
    | apply disjoint_maps
      simp
    | simp [List.disjoint_iff_ne]
  all_goals grind

theorem nodup_names (m : ℕ) (hm : 2 ≤ m) : (names (moduli m hm)).Nodup := by
  unfold names
  apply List.Nodup.append
  · apply List.nodup_flatMap.mpr
    refine ⟨fun _ _ => nodup_namesAt .., (nodup_copies m hm).imp ?_⟩
    intro z z' ne n hn hn'
    exact ne (Option.some.inj ((owner_namesAt hn).symm.trans (owner_namesAt hn')))
  · simp
  intro n hn hr
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hn
  have k := owner_namesAt hz
  rw [List.mem_singleton] at hr
  subst n
  contradiction

def letters (q : Axes) : List Letter := names q ×ˢ List.range 400

@[simp] theorem mem_letters {q : Axes} {z : Letter} :
    z ∈ letters q ↔ z.1 ∈ names q ∧ z.2 < 400 := by
  cases z
  simp [letters]

def base (m : ℕ) := 400*(100*m*(m+1)+20+(16*m+33))

theorem slots (m : ℕ) : Sizes.a m = base m + 6*(Sizes.r m-1) := Sizes.a_count m

variable (m : ℕ) (hm : 2 ≤ m)

theorem count_letters : (letters (moduli m hm)).length = base m := by
  rw [letters,List.length_product,List.length_range,count_names,Nat.mul_comm]
  rfl

theorem nodup_letters : (letters (moduli m hm)).Nodup :=
  (nodup_names m hm).product List.nodup_range

theorem base_pos : 0 < base m := by unfold base; omega

theorem base_le : base m ≤ Sizes.a m := by rw [slots]; omega

noncomputable def index {α : Type} (xs : List α) (N : ℕ) (h : xs.length ≤ N)
    (h₀ : 0 < xs.length) (z : α) : Fin N := by
  classical
  exact if hz : z ∈ xs then
    ⟨xs.idxOf z, lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hz) h⟩
    else ⟨0,lt_of_lt_of_le h₀ h⟩

private theorem index_small {α : Type} (xs : List α) (N : ℕ) (h : xs.length ≤ N)
    (h₀ : 0 < xs.length) (z : α) : (index xs N h h₀ z).val < xs.length := by
  classical
  unfold index
  split
  · next hz => exact List.idxOf_lt_length_iff.mpr hz
  · exact h₀

private theorem index_at {α : Type} (xs : List α) (N : ℕ) (h : xs.length ≤ N)
    (h₀ : 0 < xs.length) (z : α) (hz : z ∈ xs) (d : α) :
    (xs[(index xs N h h₀ z).val]?).getD d = z := by
  classical
  simp only [index, dif_pos hz, List.getElem?_idxOf hz]
  rfl

/-- The output on letters outside the enumerated set is immaterial. -/
noncomputable def encode : Letter → Fin (Sizes.a m) :=
  index (letters (moduli m hm)) _ ((count_letters m hm).le.trans (base_le m))
    (by rw [count_letters]; exact base_pos m)

def decode (x : Fin (Sizes.a m)) : Letter :=
  ((letters (moduli m hm))[x.val]?).getD (.inr .reset,0)

theorem encode_small (z : Letter) : (encode m hm z).val < base m := by
  rw [← count_letters m hm]
  exact index_small ..

theorem decode_encode {z : Letter} (hz : z ∈ letters (moduli m hm)) :
    decode m hm (encode m hm z) = z := index_at _ _ _ _ _ hz _

theorem encode_injective {x y : Letter} (hx : x ∈ letters (moduli m hm))
    (hy : y ∈ letters (moduli m hm)) (eq : encode m hm x = encode m hm y) : x = y :=
  (decode_encode m hm hx).symm.trans ((congrArg (decode m hm) eq).trans (decode_encode m hm hy))

end SameGame.Menu
