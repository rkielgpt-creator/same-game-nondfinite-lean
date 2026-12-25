module

public import SameGame.Extract
public import SameGame.Commands

@[expose] public section

/-!
# Noncrossing interval contraction in Section 4

A direct alternative to the numerical incidence estimate is to apply the
fan lemma. Each interval selected for contraction is oriented to the right,
even though the underlying graph of contacts is undirected. At most nine
intervals occur in succession. Their eighteen endpoints are the only possible
neighbors of an uncovered vertex in that succession.
-/

namespace SameGame.Contacts
open Fan

def Covered (R : Edges) (x : ℕ) : Prop :=
  ∃ a b, R a b ∧ a ≤ x ∧ x ≤ b

def Clean (R : Edges) (cut : ℕ) : Prop :=
  ∀ a b, R a b → a < cut → cut ≤ b → False

/-- Selected intervals include both endpoints, while tilings are indexed by
half-open cuts. -/
inductive Tiling (R : Edges) : ℕ → ℕ → ℕ → Prop where
  | empty (i : ℕ) : Tiling R i i 0
  | cons {i j k n : ℕ} : R i j → Tiling R (j+1) k n → Tiling R i k (n+1)

structure Diagram (n : ℕ) (E R : Edges) : Prop where
  plane : Plane n E
  order : ∀ i j, R i j → i < j
  subset : ∀ i j, R i j → E i j
  noTouch : ∀ i j k, R i j → R j k → False
  nine : ∀ i j k, Tiling R i j k → k ≤ 9

variable {E R : Edges} {x y i j k n : ℕ}

private theorem largest {P : ℕ → Prop} {N : ℕ} (hp : ∃ k, P k) (hn : ∀ k, P k → k ≤ N) :
    ∃ k, P k ∧ ∀ t, P t → t ≤ k := by
  classical
  obtain ⟨k,hk⟩ := hp
  exact ⟨Nat.findGreatest P N, Nat.findGreatest_spec (hn k hk) hk,
    fun t ht => Nat.le_findGreatest (hn t ht) ht⟩

theorem Diagram.tile (d : Diagram n E R) (hij : i ≤ j)
    (l : Clean R i) (r : Clean R j)
    (all : ∀ x, i ≤ x → x < j → Covered R x) :
    ∃ k, Tiling R i j k := by
  generalize hs : j - i = len
  induction len using Nat.strongRecOn generalizing i with
  | ind len ih =>
    by_cases he : i = j
    · subst i; exact ⟨0, .empty _⟩
    have hil : i < j := by omega
    obtain ⟨a,b,arc,hai,hib⟩ := all i (Nat.le_refl _) hil
    have ha : a = i := by
      by_cases h : a < i
      · exact False.elim (l a b arc h hib)
      · omega
    subst a
    have upper : ∀ t, R i t → t ≤ j-1 := by
      intro t ht
      have h := Nat.lt_of_not_ge (r i t ht hil)
      omega
    obtain ⟨v,hv,high⟩ := largest (P := R i) ⟨_,arc⟩ upper
    have hvj := upper v hv
    have hiv := d.order _ _ hv
    have next : Clean R (v+1) := by
      intro u w huw hu hw
      by_cases hui : u < i
      · exact l u w huw hui (by omega)
      by_cases eq : u = i
      · subst u; have := high w huw; omega
      by_cases huv : u = v
      · subst u; exact d.noTouch _ _ _ hv huw
      exact d.plane.nc (d.subset _ _ hv) (d.subset _ _ huw) (by omega) (by omega) (by omega)
    obtain ⟨k,hk⟩ := ih (j-(v+1)) (by omega) (by omega) next
      (fun t h₁ h₂ => all t (by omega) h₂) rfl
    exact ⟨k+1, .cons hv hk⟩

theorem Diagram.extend (d : Diagram n E R) (hij : i ≤ j)
    (all : ∀ x, i ≤ x → x < j → Covered R x) :
    ∃ a b k, a ≤ i ∧ j ≤ b ∧ Tiling R a b k := by
  classical
  have exl : ∃ a, a ≤ i ∧ ∀ x, a ≤ x → x < i → Covered R x :=
    ⟨i,Nat.le_refl _,fun _ _ _ => by omega⟩
  let a := Nat.find exl
  obtain ⟨ha,al⟩ : a ≤ i ∧ ∀ x, a ≤ x → x < i → Covered R x := Nat.find_spec exl
  have left : Clean R a := by
    intro u v huv hua hav
    apply Nat.not_le_of_gt hua
    apply Nat.find_min' exl
    refine ⟨by omega, ?_⟩
    intro x hux hxi
    by_cases hax : a ≤ x
    · exact al x hax hxi
    · exact ⟨u,v,huv,hux,by omega⟩
  have exr : ∃ b, j ≤ b ∧ ∀ x, j ≤ x → x < b → Covered R x :=
    ⟨j,Nat.le_refl _,fun _ _ _ => by omega⟩
  have high : ∀ b, (j ≤ b ∧ ∀ x, j ≤ x → x < b → Covered R x) → b ≤ j+n := by
    intro b hb
    by_cases h : b ≤ j+n
    · exact h
    obtain ⟨u,v,huv,_,hv⟩ := hb.2 (j+n) (by omega) (by omega)
    have := (d.plane.bounds (d.subset u v huv)).2.1
    omega
  obtain ⟨b,⟨hb,ar⟩,hi⟩ := largest exr high
  have right : Clean R b := by
    intro u v huv hub hbv
    apply Nat.not_le_of_gt (show b < v+1 by omega)
    apply hi (v+1)
    refine ⟨by omega, ?_⟩
    intro x hjx hxv
    by_cases hxb : x < b
    · exact ar x hjx hxb
    · exact ⟨u,v,huv,by omega,by omega⟩
  have cover : ∀ x, a ≤ x → x < b → Covered R x := by
    intro x ax xb
    by_cases h : x < i
    · exact al x ax h
    by_cases h' : j ≤ x
    · exact ar x h' xb
    · exact all x (by omega) (by omega)
  obtain ⟨k,hk⟩ := d.tile (by omega : a ≤ b) left right cover
  exact ⟨_,_,_,ha,hb,hk⟩

theorem Diagram.exposed (d : Diagram n E R) (un : ¬ Covered R x)
    (h : Tiling R i j k) :
    ∃ L : List ℕ, L.length = 2*k ∧ ∀ y, i ≤ y → y < j → E x y → y ∈ L := by
  induction h with
  | empty i => exact ⟨[],rfl,fun _ _ _ => by omega⟩
  | @cons a b c n sel _ ih =>
    obtain ⟨L,len,mem⟩ := ih
    refine ⟨a :: b :: L, by simp [len]; omega, ?_⟩
    intro y h₁ h₂ hxy
    by_cases hb : b < y
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem y hb h₂ hxy))
    by_cases ha : a = y
    · simp [ha]
    by_cases hy : y = b
    · simp [hy]
    obtain ⟨l,r⟩ := d.plane.confine (d.subset _ _ sel) (d.plane.symm hxy)
      (by omega : a < y) (by omega : y < b)
    exact False.elim (un ⟨a,b,sel,l,r⟩)

/-- If every token lying strictly under a contact is fully present,
all fully present tokens must be covered by selected intervals. -/
theorem Diagram.cover_full (d : Diagram n E R) (full : ℕ → Prop)
    (under : ∀ i j, E i j → ∀ v, i < v → v < j → full v)
    (hd : ∀ v, v < n → full v → ¬ Covered R v → 39 ≤ (neighbors n E v).card) :
    ∀ v, v < n → full v → Covered R v := by
  intro x hx hx'
  by_contra h
  let good (v : ℕ) := full v → Covered R v
  have hg : ∀ v < n, ¬ good v → 2*19+1 ≤ (neighbors n E v).card := by
    intro v hv hn
    have hf : full v := by
      by_contra hf
      exact hn (fun hv' => False.elim (hf hv'))
    exact hd v hv hf (fun h' => hn (fun _ => h'))
  have bad : ¬ good x := fun f => h (f hx')
  obtain ⟨v,a,b,hv,_,hab,edge,ok,L,hl,ord,mem⟩ :=
    extract d.plane good 19 hg ⟨x,hx,bad⟩
  have cv : ∀ z, a+1 ≤ z → z < b → Covered R z :=
    fun z ha hb => ok z ha hb (under a b edge z ha hb)
  obtain ⟨u,w,k,hu,hw,tiling⟩ := d.extend hab cv
  have un : ¬ Covered R v := fun c => hv (fun _ => c)
  obtain ⟨P,hp,pmem⟩ := d.exposed un tiling
  have sub : L ⊆ P := by
    intro z hz
    obtain ⟨hza,hzb,he⟩ := mem z hz
    exact pmem z (by omega) (by omega) he
  have := (ord.nodup.subperm sub).length_le
  have := d.nine _ _ _ tiling
  omega

/-- A stronger incidence bound than required. Thirty-nine distinct
partners at each uncovered interior token suffice to force full interior
coverage. The two endpoint tokens can be partial. -/
theorem Diagram.interior (d : Diagram n E R)
    (hd : ∀ v, 0 < v → v+1 < n → ¬ Covered R v → 39 ≤ (neighbors n E v).card) :
    ∀ v, 0 < v → v+1 < n → Covered R v := by
  intro v hv hv'
  refine d.cover_full (fun i => 0 < i ∧ i+1 < n) ?_ ?_ v (by omega) ⟨hv,hv'⟩
  · intro i j e z hiz hzj
    have := (d.plane.bounds e).2.1
    omega
  · exact fun x _ h => hd x h.1 h.2

theorem Diagram.endpoint (d : Diagram n E R) (hn : 2 ≤ n)
    (all : ∀ v, 0 < v → v+1 < n → Covered R v) (un : ¬ Covered R x) :
    (neighbors n E x).card ≤ 20 := by
  obtain ⟨a,b,k,ha,hb,tiling⟩ := d.extend (i := 1) (j := n-1)
    (by omega) (fun t ht hu => all t ht (by omega))
  obtain ⟨P,hp,pmem⟩ := d.exposed un tiling
  have sub : neighbors n E x ⊆ (0 :: (n-1) :: P).toFinset := by
    intro y hy
    have he := (mem_neighbors d.plane).mp hy
    have := (d.plane.bounds he).2.1
    simp only [List.mem_toFinset, List.mem_cons]
    by_cases h : y = 0
    · exact .inl h
    by_cases h' : y = n-1
    · exact .inr (.inl h')
    exact .inr (.inr (pmem y (by omega) (by omega) he))
  have hlen := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  simp only [List.length_cons] at hlen
  have := d.nine _ _ _ tiling
  omega

end SameGame.Contacts
