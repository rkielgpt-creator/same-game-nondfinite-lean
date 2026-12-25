module

public import SameGame.ComplexRec
public import SameGame.ScaleExamples

@[expose] public section

/-!
# Direct statements of the results for comparison with the paper

Expose the count of words, the exceptional primes and the real window,
the least positive winning exponent and the terminal language.
-/
namespace SameGame.Statements

/-- Theorem 1 with the word count and both operators written out. -/
theorem winning_series {s : ℕ} (hs : 3 ≤ s) :
    let w := fun n : ℕ => Nat.card {x : Fin n → Fin s // Win (List.ofFn x)}
    let F : PowerSeries ℂ := PowerSeries.mk fun n => (w n : ℂ)
    (¬ ∃ (d : ℕ) (A : ℕ → Polynomial ℂ), A d ≠ 0 ∧
       ∑ i ∈ Finset.range (d+1), (A i : PowerSeries ℂ) *
         (PowerSeries.derivative (R := ℂ))^[i] F = 0) ∧
    (¬ ∃ (h : ℕ) (q : ℕ → Polynomial ℂ), q h ≠ 0 ∧
       ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
         ∑ i ∈ Finset.range (h+1), (q i).eval (n:ℂ) * (w (n+i) : ℂ) = 0) :=
  ⟨not_dfinite hs, no_complex_recurrence hs⟩

/-- Theorem 3 with separate growth bounds and c real. -/
theorem prime_sections (a b : ℕ → ℤ)
    (ha : ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n → |a n| ≤ (A:ℤ)^n)
    (hb : ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → |b n| ≤ (B:ℤ)^n)
    (recA : Signed.Rec a)
    (point : ∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Nat.Prime p →
      a (p*n) ≡ b n [ZMOD (p:ℤ)]) :
    Signed.Rec b ∧ ∃ (c : ℝ) (bad : Set ℕ), 0 < c ∧
      (∀ p ∈ bad, Nat.Prime p) ∧ Summable (bad.indicator (fun p => (1:ℝ)/p)) ∧
      ∀ p : ℕ, Nat.Prime p → p ∉ bad → ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ c*p →
        a (p*n) ≡ b n [ZMOD (p:ℤ)] := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  have ha' : Signed.Bound (max A B) a := by
    intro n hn
    exact (hA n hn).trans (pow_le_pow_left₀ (by positivity)
      (Int.ofNat_le.mpr (le_max_left A B)) n)
  have hb' : Signed.Bound (max A B) b := by
    intro n hn
    exact (hB n hn).trans (pow_le_pow_left₀ (by positivity)
      (Int.ofNat_le.mpr (le_max_right A B)) n)
  obtain ⟨recB,bad,K,hK,finiteMass,agree⟩ := Paper.theorem3 ha' hb' recA point
  refine ⟨recB,1/(K:ℝ),{p | p.Prime ∧ bad p},by positivity,
    fun _ hp => hp.1,finiteMass,?_⟩
  intro p hp ok n hn h
  apply agree p hp (fun hbad => ok ⟨hp,hbad⟩) n hn
  rw [one_div, le_inv_mul_iff₀ (by exact_mod_cast hK : (0:ℝ) < K)] at h
  exact_mod_cast h

/-- Theorem 4 with the first winning power and a uniform constant. -/
theorem first_win (m : ℕ) (hm : 2 ≤ m) :
    ∃ (w : List (Fin 3)) (h : ℕ),
      w.length ≤ 10^15 * m^2 * (Nat.log 2 m + 1)^2 ∧
      2^(m^3) < h ∧ Win (power w h) ∧
      ∀ j : ℕ, 1 ≤ j → j < h → ¬ Win (power w j) := by
  classical
  obtain ⟨w,len,yes,no⟩ := explicit_delay hm
  have ex : ∃ h : ℕ, 0 < h ∧ Win (power w h) := ⟨_, Menu.pos m hm, yes⟩
  obtain ⟨pos,win⟩ := Nat.find_spec ex
  refine ⟨w,Nat.find ex,len.le.trans (Sizes.size_bound hm),?_,win,
    fun j hj h wj => Nat.find_min ex h ⟨hj,wj⟩⟩
  by_contra! le
  exact no _ pos (le.trans ((Sizes.power_bound hm).trans (Nat.le_succ _))) win

/-- Corollary 18 with language membership given by the game rule. -/
theorem winning_language {s : ℕ} (hs : 3 ≤ s) :
    let L : Language (Fin s) := {w | Win w}
    L.IsContextFree ∧ ∀ g : ContextFreeGrammar (Fin s), g.language = L →
      Ambiguous g ∧ ∀ k : ℕ, ¬ LRk g k :=
  Paper.grammar hs

end SameGame.Statements
