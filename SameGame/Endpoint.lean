module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace SameGame.Arithmetic

def Endpoint (d : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ (c : ℤ) (u v : Fin d → ℤ), c ≠ 0 ∧ (∀ i, u i ≠ 0) ∧
    ∀ m, f m = c * ∏ i, (u i * (m:ℤ) + v i)

def prodAt (f : ℕ → ℤ) (n j : ℕ) : ℤ :=
  ∏ i ∈ Finset.range j, f (n+i)

def Exact (p h : ℕ) (x : ℤ) : Prop := (p:ℤ)^h ∣ x ∧ ¬ (p:ℤ)^(h+1) ∣ x

def EndpointBounds (d M : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ p : ℕ, p.Prime → A ≤ p →
    (∀ n, M ≤ n → A*n ≤ p → Exact p 0 (f n)) ∧
    (∀ n j, M ≤ n → A*(n+j) < p^2 →
      ∃ h : ℕ, d*(j/p) ≤ h ∧ h ≤ d*(j/p)+d ∧ Exact p h (prodAt f n j)) ∧
    (∀ n j, M ≤ n → A*(n+p*j) < p^2 → Exact p (d*j) (prodAt f n (p*j)))

end SameGame.Arithmetic
