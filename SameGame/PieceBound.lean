module

public import SameGame.PieceCount
public import SameGame.ZeroRun

@[expose] public section

/-! # Matching a chain of winners with its visible subsequences -/

namespace SameGame.TreeCuts
open Selector List

variable {α : Type} {t : Tree α} {p q r ps : List (List α)}
  {pre post : List α} {i n J K : ℕ}

/-- Project each piece with the correct absolute offset. Empty images
are retained to preserve the alignment with the original chain. -/
private def project (f : ℕ → List α → List α) (i : ℕ) : List (List α) → List (List α)
  | [] => []
  | z :: zs => f i z :: project f (i+z.length) zs

variable (f : ℕ → List α → List α)

private theorem project_length (i : ℕ) (ps : List (List α)) :
    (project f i ps).length = ps.length := by
  induction ps generalizing i <;> simp_all [project]

private theorem project_append (i : ℕ) (p q : List (List α)) :
    project f i (p ++ q) = project f i p ++ project f (i+p.flatten.length) q := by
  induction p generalizing i <;> simp_all [project, Nat.add_assoc]

private theorem project_flatten
    (nil : ∀ i, f i [] = [])
    (app : ∀ i p q, f i (p ++ q) = f i p ++ f (i+p.length) q) (i : ℕ) (ps : List (List α)) :
    (project f i ps).flatten = f i ps.flatten := by
  induction ps generalizing i with
  | nil => exact (nil _).symm
  | cons z ps ih => rw [project,flatten_cons,flatten_cons,app,ih]

private theorem project_slice {a b c : List (List α)}
    (eq : project f i (p ++ q ++ r) = a ++ b ++ c)
    (lp : a.length = p.length) (lq : b.length = q.length) :
    b = project f (i+p.flatten.length) q := by
  rw [project_append, project_append] at eq
  have h := List.append_inj_left eq (by simp only [length_append,project_length,lp,lq])
  exact (List.append_inj_right h (by rw [project_length,lp])).symm

private theorem project_wins
    (hw : ∀ u v w, ps = u ++ v ++ w → Win (f (i+u.flatten.length) v.flatten)) :
    ∀ z ∈ project f i ps, Win z := by
  induction ps generalizing i with
  | nil => simp [project]
  | cons z ps ih =>
    rw [project]
    intro y hy
    rcases mem_cons.mp hy with rfl|h
    · simpa using hw [] [z] ps rfl
    · apply ih _ _ h
      intro u v w he
      simpa only [flatten_cons,length_append,Nat.add_assoc] using
        hw (z :: u) v w (by rw [he];rfl)

private theorem length_part (h : Winners ps) : ps.length ≤ ps.flatten.length := by
  induction ps with
  | nil => exact le_rfl
  | cons z ps ih =>
    have := (h z (by simp)).1
    have := ih (fun x hx => h x (by simp [hx]))
    rw [length_cons,flatten_cons,length_append]
    omega

variable {β : Type} {F : Views α} {M C : ℕ → Prop} {a : ℕ}

private theorem flat_read_append (M : ℕ → Prop) (g : α → List β) (a : ℕ)
    (p q : List α) : (read M a (p ++ q)).flatMap g =
    (read M a p).flatMap g ++ (read M (a+p.length) q).flatMap g := by
  rw [read_append,flatMap_append]

private theorem protected_all (g : α → List β)
    (hf : ∀ a z, Protected F M a z → Win z → Win ((read M a z).flatMap g))
    (hw : Winners ps) (hs : Safe F M a ps J)
    (hpre : ps = p ++ q ++ r)
    (long : q ≠ [] → 2*J+16 ≤ p.flatten.length) :
    Win ((read M (a+p.flatten.length) q.flatten).flatMap g) := by
  induction q generalizing p with
  | nil => simp [read]; exact .nil
  | cons z q ih =>
    have prot := hs p z (q ++ r) (by simp [hpre]) (long (by simp))
    have win := (hw z (by simp [hpre])).2
    rw [flatten_cons,flat_read_append]
    apply (win_laws β).append (hf _ _ prot win)
    have he : ps = (p ++ [z]) ++ q ++ r := by simp [hpre]
    have hh := ih (p := p ++ [z]) he (by
      have := long (by simp)
      simp only [flatten_append, length_append]
      omega)
    simpa [Nat.add_assoc] using hh

private theorem starts_mid (a : ℕ) (p q r : List (List α)) :
    starts (a+p.flatten.length) q ⊆ starts a (p ++ q ++ r) := by
  induction p generalizing a with
  | nil =>
    simp only [flatten_nil,length_nil,Nat.add_zero,nil_append]
    induction q generalizing a with
    | nil => simp [starts]
    | cons z q ih =>
      rw [cons_append,starts,starts]
      exact List.cons_subset_cons _ (ih _)
  | cons z p ih =>
    rw [cons_append,cons_append,starts,flatten_cons,length_append,← Nat.add_assoc]
    exact fun _ h => mem_cons_of_mem _ (ih _ h)

private theorem projectable (hw : Winners ps) (J : ℕ) :
    ∃ xs ys : List (List α), ps = xs ++ ys ∧ xs.length ≤ 2*J+16 ∧
      (ys ≠ [] → 2*J+16 ≤ xs.flatten.length) := by
  let xs := ps.take (2*J+16)
  let ys := ps.drop (2*J+16)
  have eq : ps = xs ++ ys := (take_append_drop _ _).symm
  refine ⟨xs,ys,eq,?_,?_⟩
  · dsimp [xs]; rw [length_take]; omega
  intro h
  have hyp := List.length_pos_iff.mpr h
  have hx : Winners xs := fun z hz => hw z (by rw [eq]; simp [hz])
  apply le_trans _ (length_part hx)
  dsimp only [xs,ys] at *
  rw [length_take]; rw [length_drop] at hyp
  omega

/-- A layout safe on the winning pieces yields the trace needed for
the counting argument. The restriction to a private projection is made
separately for each consecutive run, after aligning the pieces. -/
theorem trace_of_safe (well : F.Well 0 t [] []) (apart : Apart t [] [])
    (layout : Layout M C t n) (hc : ∀ i ∈ starts pre.length ps, C i)
    (hw : Winners ps) (he : power t.word n = pre ++ ps.flatten ++ post)
    (cmd : ∀ w ∈ t.menu, 0 < w.length) (safe : Safe F M pre.length ps J) :
    Trace t pre ps n J := by
  obtain ⟨cmds,len,mem,im⟩ := projection_commands well layout
  obtain ⟨xs,ys,eq,hx,hy⟩ := projectable hw J
  let f := fun i (z : List α) => (read M i z).flatMap F.command
  let base := pre.length + xs.flatten.length
  have flat (i : ℕ) (zs : List (List α)) : (project f i zs).flatten = f i zs.flatten :=
    project_flatten f (by intro i; simp [f,read]) (flat_read_append M F.command) _ _
  have valid (u v r : List (List α)) (decomp : ys = u ++ v ++ r)
      {β : Type} {g : α → List β} (hf : Admissible F g) :
      Win ((read M (base + u.flatten.length) v.flatten).flatMap g) := by
    have hp : ps = (xs ++ u) ++ v ++ r := by simp only [eq,decomp,append_assoc]
    have long : v ≠ [] → 2*J+16 ≤ (xs ++ u).flatten.length := by
      intro hn
      have := hy (by simp [decomp, hn])
      rw [flatten_append,length_append]
      omega
    have hh := protected_all g (fun _ _ h w => h.win w hf) hw safe hp long
    simpa only [base,flatten_append,length_append,Nat.add_assoc] using hh
  refine ⟨xs,ys,eq,hx,cmds,len,mem,project f base ys,project_length ..,?_,?_,?_⟩
  · exact project_wins f (fun u v r dec => valid u v r dec (command_admissible F))
  · rw [flat,← im,he,eq,flatten_append]
    refine ⟨f 0 (pre ++ xs.flatten),f ((pre ++ xs.flatten).length+ys.flatten.length) post,?_⟩
    rw [← List.append_assoc pre xs.flatten ys.flatten,flat_read_append,flat_read_append,
      Nat.zero_add,Nat.zero_add,length_append,length_append]
    simp only [length_append,base,f,List.append_assoc]
  · intro u v r a b c dec imdec la lb hb
    rw [dec] at imdec
    rw [project_slice f imdec la lb, flat] at hb
    have hp : ps = (xs ++ u) ++ v ++ r := by simp only [eq,dec,append_assoc]
    have inword : power t.word n = (pre ++ (xs ++ u).flatten) ++ v.flatten ++
        (r.flatten ++ post) := by simpa only [hp,flatten_append,List.append_assoc] using he
    have start : (pre ++ (xs ++ u).flatten).length = base + u.flatten.length := by
      simp [base,Nat.add_assoc]
    change Blocked t (base + u.flatten.length) v
    rw [←start]
    refine blocked well apart layout ?_ ?_ inword cmd ?_ ?_
    · rw [length_append]
      intro i hi
      apply hc
      rw [hp]
      exact starts_mid _ _ _ _ hi
    · exact fun z hz => hw z (by rw [hp]; simp [hz])
    · rw [start]
      exact hb
    · rw [start]
      exact fun g hg => valid u v r dec hg

end SameGame.TreeCuts
