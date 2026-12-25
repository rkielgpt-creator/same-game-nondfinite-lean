module

public import SameGame.SingleB
public import SameGame.FermatCost

@[expose] public section

/-! # Ordinary transitions from the split recurrence -/
namespace SameGame.Arithmetic

theorem single_b {b : ℕ → ℕ} {H : ℕ} (hb : PRecursive b) (hg : ∀ n, b n ≤ H^n) :
    ∃ k : ℕ, 0 < k ∧ ∃ T D, OneStep b (fun _ => 1) k 0 T D := by
  obtain ⟨k,d,N,q,hk,h,recB⟩ := FermatRows.split_recurrence hb hg
  exact ⟨k,hk,single_b_of_recurrence q hk h recB⟩

end SameGame.Arithmetic
