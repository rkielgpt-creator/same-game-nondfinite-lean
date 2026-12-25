module

public import SameGame.TreeCuts
public import SameGame.Ternary

@[expose] public section

/-! # Counting pieces from their projections through a selector

Nonempty projected pieces persist after the separators are removed. Any
consecutive run of empty projections lies in a segment with blocked cuts.
-/

namespace SameGame.TreeCuts
open Selector List

variable {α : Type} {t : Tree α} {ps : List (List α)}
  {pre post : List α} {n J K : ℕ}

/-- Discard xs at the beginning, then align pieces ys with projections
zs. The final universal statement is needed only when the projection of
an entire consecutive run v is empty. Its offset is measured from the
start of the ambient power. -/
def Trace (t : Tree α) (pre : List α) (ps : List (List α)) (n J : ℕ) : Prop :=
  ∃ xs ys : List (List α), ps = xs ++ ys ∧ xs.length ≤ 2*J+16 ∧
    ∃ cmds : List (List α), cmds.length ≤ t.menu.length*n ∧ (∀ c ∈ cmds, c ∈ t.menu) ∧
      ∃ zs : List (List α), zs.length = ys.length ∧ (∀ z ∈ zs, Win z) ∧
        zs.flatten <:+: cmds.flatten ∧
        ∀ u v r a b c : List (List α),
          ys = u ++ v ++ r → zs = a ++ b ++ c →
          a.length = u.length → b.length = v.length → b.flatten = [] →
          Blocked t (pre.length + xs.flatten.length + u.flatten.length) v

private def keep (ps : List (List α)) := ps.filter (fun s => !s.isEmpty)

private theorem keep_flatten (ps : List (List α)) : (keep ps).flatten = ps.flatten := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    cases z <;> simp [keep] at ih ⊢ <;> exact ih

private theorem keep_winners (h : ∀ z ∈ ps, Win z) : Winners (keep ps) := by
  intro z hz
  obtain ⟨hm,hz⟩ := List.mem_filter.mp hz
  refine ⟨?_,h z hm⟩
  cases z <;> simp_all

/-- k counts the current consecutive run of empty projections immediately
before the list. Its cost is charged to the first remaining gap. -/
private theorem count_runs (ps : List (List α)) (k : ℕ)
    (all : ∀ a b c : List (List α), ps = a ++ b ++ c → b.flatten = [] → b.length ≤ K)
    (first : ∀ b c : List (List α), ps = b ++ c → b.flatten = [] → k+b.length ≤ K) :
    k + ps.length ≤ (keep ps).length + ((keep ps).length + 1)*K := by
  have hk : k ≤ K := by simpa using first [] ps rfl rfl
  induction ps generalizing k with
  | nil => simpa [keep] using hk
  | cons z ps ih =>
    have tail : ∀ a b c : List (List α), ps = a ++ b ++ c → b.flatten = [] → b.length ≤ K :=
      fun a b c eq => all (z :: a) b c (by rw [eq]; rfl)
    cases z with
    | nil =>
      have fst : ∀ b c : List (List α), ps = b ++ c → b.flatten = [] → k+1+b.length ≤ K := by
        intro b c eq hb
        have h := first ([]::b) c (by rw [eq]; rfl) (by simpa using hb)
        rw [List.length_cons] at h
        omega
      have h := ih (k+1) tail fst (by simpa using fst [] ps rfl rfl)
      rw [show keep ([]::ps) = keep ps by simp [keep],List.length_cons]
      omega
    | cons x y =>
      have h := ih 0 tail (by
        intro b c eq hb
        simpa using tail [] b c eq hb) (by omega)
      rw [show keep ((x::y)::ps) = (x::y)::keep ps by simp [keep],
        List.length_cons,List.length_cons,Nat.succ_mul]
      omega

private theorem split_lengths {ys a b c : List (List α)}
    (eq : (a ++ b ++ c).length = ys.length) :
    ∃ u v r : List (List α), ys = u ++ v ++ r ∧ a.length = u.length ∧ b.length = v.length := by
  rw [List.length_append,List.length_append] at eq
  refine ⟨ys.take a.length,(ys.drop a.length).take b.length,(ys.drop a.length).drop b.length,
    ?_,?_,?_⟩
  · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  · rw [List.length_take]; omega
  · rw [List.length_take,List.length_drop]; omega

theorem short_count (hn : LosesThrough t.word n) (hcmd : ∀ w ∈ t.menu, w.length ≤ J)
    (hw : Winners ps) (he : power t.word n = pre ++ ps.flatten ++ post)
    (ht : Trace t pre ps n J)
    (menu : ∀ cmds : List (List α), cmds.length ≤ t.menu.length*n →
      (∀ c ∈ cmds, c ∈ t.menu) → BoundedPieces cmds.flatten 19) :
    ps.length ≤ 2*J+16+19+20*(50*(height t+1)+6*J) := by
  obtain ⟨xs,ys,rfl,hx,cmds,hc,mc,zs,hz,wz,sub,hb⟩ := ht
  let B := 50*(height t+1)+6*J
  have all : ∀ a b c : List (List α), zs = a ++ b ++ c → b.flatten = [] → b.length ≤ B := by
    intro a b c eq empty
    obtain ⟨u,v,r,hy,hu,hv⟩ := split_lengths (eq ▸ hz : (a ++ b ++ c).length = ys.length)
    have block := hb u v r a b c hy eq hu hv empty
    have win : Winners v := by
      intro z hm
      exact hw z (by simp [hy,hm])
    have inside : power t.word n = pre ++ xs.flatten ++ u.flatten ++ v.flatten ++
        (r.flatten ++ post) := by
      simpa only [hy,List.flatten_append,List.append_assoc] using he
    rw [hv]
    apply blocked_le hcmd hn win inside
    simpa only [List.length_append] using block
  have kept : (keep zs).length ≤ 19 :=
    menu cmds hc mc (keep zs) (keep_winners wz) (by rw [keep_flatten]; exact sub)
  have total := count_runs zs 0 all (by
    intro b c eq empty
    simpa using all [] b c eq empty)
  have gap := Nat.mul_le_mul_right B (show (keep zs).length+1 ≤ 20 by omega)
  rw [List.length_append]
  unfold B at *
  omega

private theorem join_copies (w : List α) (m n : ℕ) :
    power w (m+n) = power w m ++ power w n := by
  induction m with
  | zero => simp [power]
  | succ m ih => rw [Nat.succ_add,power,power,ih,append_assoc]

/-- A segment of length at most Q full periods, with unrestricted phase,
is already present in the first Q+1 copies. -/
theorem periodic_infix {w z : List α} {m Q : ℕ}
    (sub : z <:+: power w m) (small : z.length ≤ Q*w.length) :
    z <:+: power w (Q+1) := by
  induction m with
  | zero =>
    obtain ⟨u,v,eq⟩ := sub
    simp [power] at eq
    rw [eq.2.1]
    simp
  | succ m ih =>
    obtain ⟨u,v,eq⟩ := sub
    have split : w ++ power w m = u ++ (z ++ v) := by simpa [power] using eq.symm
    rcases append_eq_append_iff.mp split with ⟨a,rfl,ha⟩|⟨a,rfl,ha⟩
    · exact ih ⟨a,v,by rw [append_assoc,ha]⟩
    have h : (u ++ z).length ≤ (power (u ++ a) (Q+1)).length := by
      rw [length_append,length_power,Nat.succ_mul]
      rw [length_append] at small ⊢
      omega
    have big : power (u ++ a) (Q+1) ++ power (u ++ a) (m+1) =
        (u ++ z) ++ (v ++ power (u ++ a) (Q+1)) := by
      rw [← join_copies,Nat.add_comm (Q+1),join_copies,← eq,append_assoc (u ++ z)]
    have pref : u ++ z <+: power (u ++ a) (Q+1) := by
      rw [prefix_iff_eq_take]
      conv_rhs => rw [← take_append_of_le_length (l₂ := power (u ++ a) (m+1)) h,big,take_left]
    exact (show z <:+: u ++ z from ⟨u,[],by simp⟩).trans pref.isInfix

theorem periodic_pieces {w z : List α} {m Q : ℕ}
    (h : BoundedPieces (power w (Q+1)) K)
    (sub : z <:+: power w m) (small : z.length ≤ Q*w.length) :
    BoundedPieces z K :=
  fun ps hw hz => h ps hw (hz.trans (periodic_infix sub small))

end SameGame.TreeCuts
