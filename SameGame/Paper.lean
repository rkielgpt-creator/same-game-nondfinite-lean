module

public import SameGame.JointStable
public import SameGame.SingleAFinal
public import SameGame.SingleBFinal
public import SameGame.Construction
public import SameGame.ScalarExtension
public import SameGame.ParseFinal
public import SameGame.LR

@[expose] public section

/-! # The complete theorem chain -/

namespace SameGame.Paper
open Arithmetic

/-- Theorem 3, using c = 1/K and a common exponential bound at positive
indices. The exceptional primes may depend on the pair of sequences. -/
def PrimeSections : Prop :=
  ∀ {u v : ℕ → ℤ} {B : ℕ},
    Signed.Bound B u → Signed.Bound B v → Signed.Rec u → Signed.Limit u v →
    Signed.Rec v ∧ ∃ (bad : ℕ → Prop) (K : ℕ), 0 < K ∧ Summable (mass bad) ∧
      ∀ p : ℕ, p.Prime → ¬bad p → ∀ n : ℕ, 0 < n → K*n ≤ p →
        u (p*n) ≡ v n [ZMOD (p:ℤ)]

/-- Apply Theorem 3 to W and T. Summability leaves arbitrarily large
primes, and the signed congruence restricts to the natural counts. -/
theorem counting_window (sections : PrimeSections) {s : ℕ}
    (recW : PRecursive (W s)) : Uniform (W s) (T s) := by
  let u : ℕ → ℤ := fun n => W s n
  let v : ℕ → ℤ := fun n => T s n
  have hu : Signed.Bound s u := by
    intro n _
    simp only [u, Nat.abs_cast]
    exact_mod_cast (growth s n).1
  have hv : Signed.Bound s v := by
    intro n _
    simp only [v, Nat.abs_cast]
    exact_mod_cast (growth s n).2
  have hp : Signed.Limit u v := by
    intro n hn
    obtain ⟨N, point⟩ := section_limit s n hn
    exact ⟨N, fun p hN hprime => Int.natCast_modEq_iff.mpr (point p hN hprime)⟩
  obtain ⟨_, bad, K, hK, finiteMass, agree⟩ := sections hu hv recW hp
  refine ⟨K, hK, ?_⟩
  intro N
  obtain ⟨p, hpN, prime, good⟩ := exists_prime_outside finiteMass N
  exact ⟨p, hpN, prime, fun n hn hsize =>
    Int.natCast_modEq_iff.mp (agree p prime good n hn hsize)⟩

/-- Section 2, both formulations of Theorem 1 from Theorems 3 and 4.
The only inputs at this stage are the two named statements. -/
theorem theorem1_from_3_and_4 (sections : PrimeSections) (delay : Delayed)
    {s : ℕ} (hs : 3 ≤ s) : ¬ DFinite (W s) ∧ ¬ PRecursive (W s) := by
  have noRec : ¬ PRecursive (W s) :=
    fun h => delayed_excludes_uniform delay hs (counting_window sections h)
  exact ⟨fun h => noRec ((dfinite_iff_pRecursive (W s)).mp h), noRec⟩

/-- Theorem 3, for signed sequences under only the stated hypotheses. -/
theorem theorem3 : PrimeSections := by
  intro u v B hu hv ha hp
  have point := Signed.pointwise hu hv hp
  have ra := (Signed.rec_raise hu).mpr ha
  have rb := pRecursive_of_pointwise ra point
  obtain ⟨bad,K,hK,s,good⟩ := Merge.uniform
    (single_a ra (Signed.raised_le hu)) (single_b rb (Signed.raised_le hv)) point
  exact ⟨(Signed.rec_raise hv).mp rb,bad,K,hK,s,fun p prime h n hn hn' =>
    (Signed.congr hu hv prime hn).mp (good p prime h n hn hn')⟩

theorem theorem4 : Delayed := delayed_words

/-- Theorem 1. The only restriction is the alphabet size. -/
theorem theorem1 {s : ℕ} (hs : 3 ≤ s) :
    ¬ DFinite (W s) ∧ ¬ PRecursive (W s) :=
  theorem1_from_3_and_4 theorem3 theorem4 hs

theorem inherent {s : ℕ} (hs : 3 ≤ s) :
    (Grammar.winners (Fin s)).IsContextFree ∧
      ∀ g : ContextFreeGrammar (Fin s), g.language = Grammar.winners (Fin s) → Ambiguous g :=
  inherent_ambiguity chomskySchuetzenberger (theorem1 hs).1

theorem grammar {s : ℕ} (hs : 3 ≤ s) :
    (Grammar.winners (Fin s)).IsContextFree ∧
      ∀ g : ContextFreeGrammar (Fin s), g.language = Grammar.winners (Fin s) →
        Ambiguous g ∧ ∀ k : ℕ, ¬ LRk g k := by
  obtain ⟨cf,h⟩ := inherent hs
  exact ⟨cf,fun g hg => ⟨h g hg,no_LRk_of_ambiguity h g hg⟩⟩

end SameGame.Paper
