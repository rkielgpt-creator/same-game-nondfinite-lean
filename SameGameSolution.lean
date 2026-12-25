module

public import SameGame.Statements

@[expose] public section

namespace SameGamePalomar
open SameGame

theorem winning_series {s : ℕ} (hs : 3 ≤ s) :
    let w := fun n : ℕ => Nat.card {x : Fin n → Fin s // Win (List.ofFn x)}
    let F : PowerSeries ℂ := PowerSeries.mk fun n => (w n : ℂ)
    (¬ ∃ (d : ℕ) (A : ℕ → Polynomial ℂ), A d ≠ 0 ∧
       ∑ i ∈ Finset.range (d+1), (A i : PowerSeries ℂ) *
         (PowerSeries.derivative (R := ℂ))^[i] F = 0) ∧
    (¬ ∃ (h : ℕ) (q : ℕ → Polynomial ℂ), q h ≠ 0 ∧
       ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
         ∑ i ∈ Finset.range (h+1), (q i).eval (n:ℂ) * (w (n+i) : ℂ) = 0) := by
  exact SameGame.Statements.winning_series hs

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
  exact SameGame.Statements.prime_sections a b ha hb recA point

theorem first_win (m : ℕ) (hm : 2 ≤ m) :
    ∃ (w : List (Fin 3)) (h : ℕ),
      w.length ≤ 10^15 * m^2 * (Nat.log 2 m + 1)^2 ∧
      2^(m^3) < h ∧ Win (power w h) ∧
      ∀ j : ℕ, 1 ≤ j → j < h → ¬ Win (power w j) := by
  exact SameGame.Statements.first_win m hm

theorem winning_language {s : ℕ} (hs : 3 ≤ s) :
    let L : Language (Fin s) := {w | Win w}
    L.IsContextFree ∧ ∀ g : ContextFreeGrammar (Fin s), g.language = L →
      Ambiguous g ∧ ∀ k : ℕ, ¬ LRk g k := by
  exact SameGame.Statements.winning_language hs

#print axioms winning_series
#print axioms prime_sections
#print axioms first_win
#print axioms winning_language

end SameGamePalomar
