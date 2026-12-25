module

public import SameGame.Exceptions
public import Mathlib.Data.Nat.ChineseRemainder

public import Mathlib.Data.Nat.Squarefree

@[expose] public section

/-!
# Squarefree integers avoiding exceptional primes

Remove the parts supported on a fixed finite set of small primes.
A union bound on multiples of the remaining excluded moduli leaves
a positive proportion before this removal. The removed factor is
bounded independently of the size of the interval.
-/

namespace SameGame.Arithmetic.Splitting
open Finset
noncomputable section

private theorem choose_barrier (bad : ℕ → Prop) [DecidablePred bad] (hbad : Summable (mass bad)) :
    ∃ (T : Finset ℕ) (k : ℕ) (b : ℕ → ℕ),
      (∀ q, b q = if q ∈ T then q^k else if bad q then q else q^2) ∧
      ∀ P : Finset ℕ, (∀ q ∈ P, Nat.Prime q) →
        (∑ q ∈ P, (1:ℝ)/(b q)) ≤ 1/4 := by
  classical
  have hs := hbad.add (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  obtain ⟨T,hT⟩ := summable_iff_vanishing_norm.mp hs (1/8) (by norm_num)
  let k := 8*T.card+1
  let b := fun q : ℕ => if q ∈ T then q^k else if bad q then q else q^2
  refine ⟨T,k,b,fun _ => rfl,?_⟩
  intro P hP
  have small : (∑ q ∈ P ∩ T, (1:ℝ)/(b q)) ≤ 1/8 := by
    have hpow : 8*(P ∩ T).card ≤ 2^k := by
      have hcard : (P ∩ T).card ≤ T.card := card_le_card inter_subset_right
      have h2 : k < 2^k := Nat.lt_two_pow_self
      unfold k at *
      omega
    have aux : (∑ q ∈ P ∩ T, (1:ℝ)/(b q)) ≤
        ((P ∩ T).card:ℝ) * (1 / 2^k) := by
      rw [← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro q hq
      obtain ⟨hp,ht⟩ := mem_inter.mp hq
      dsimp [b]
      rw [if_pos ht]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_left (hP q hp).two_le k)
    apply aux.trans
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast hpow
  have large : (∑ q ∈ P \ T, (1:ℝ)/(b q)) ≤ 1/8 := by
    have ht := hT (P \ T) sdiff_disjoint
    refine le_trans ?_ ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact ht.le))
    apply sum_le_sum
    intro q hq
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hq
    simp only [Pi.add_apply,b,if_neg hn]
    by_cases hq' : bad q
    · rw [if_pos hq',mass,Set.indicator_of_mem (show q ∈ {p : ℕ | p.Prime ∧ bad p}
          from ⟨hP _ hp,hq'⟩)]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg hq', Nat.cast_pow]
      exact le_add_of_nonneg_left (mass_nonneg _ _)
  rw [← sum_sdiff (show P ∩ T ⊆ P from inter_subset_left),sdiff_inter_self_left]
  linarith

private theorem remaining_squarefree {bad : ℕ → Prop} [DecidablePred bad] {T : Finset ℕ} {k : ℕ} {b : ℕ → ℕ}
    (hb : ∀ q, b q = if q ∈ T then q^k else if bad q then q else q^2)
    {u n : ℕ} (hu : 0 < u) (ht : ∀ q ∈ T, Nat.Prime q → q^k ∣ u)
    (hn : 0 < n) (avoid : ∀ q : ℕ, q.Prime → q ∣ n → ¬b q ∣ n) :
    ∃ m t : ℕ, n = m*t ∧ t ≤ u ∧ Squarefree m ∧ ∀ q : ℕ, q.Prime → q ∣ m → ¬bad q := by
  classical
  let t := n.gcd u
  let m := n / t
  have hpos : 0 < t := Nat.gcd_pos_of_pos_left u hn
  have hcop : m.Coprime (u/t) := Nat.coprime_div_gcd_div_gcd hpos
  have hmul : n = m*t := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have ht' : t ∣ u := Nat.gcd_dvd_right _ _
  have hmn : m ∣ n := ⟨t,hmul⟩
  have rest (q : ℕ) (hq : q.Prime) (hqm : q ∣ m) : q ∉ T ∧ ¬bad q := by
    have h := avoid q hq (hqm.trans hmn)
    rw [hb] at h
    by_cases hqT : q ∈ T
    · have hq' : q.Coprime (u/t) := Nat.Coprime.of_dvd_left hqm hcop
      have hqt : q^k ∣ t := by
        apply (hq'.pow_left k).dvd_of_dvd_mul_left
        rw [Nat.div_mul_cancel ht']
        exact ht q hqT hq
      exact False.elim (h (by rw [if_pos hqT]; exact hqt.trans ⟨m,hmul.trans (mul_comm _ _)⟩))
    · exact ⟨hqT,fun e => h (by rw [if_neg hqT,if_pos e]; exact hqm.trans hmn)⟩
  refine ⟨m,t,hmul,Nat.le_of_dvd hu ht',?_,fun q hq hqm => (rest q hq hqm).2⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hsq
  have hqm : q ∣ m := (dvd_mul_right _ _).trans hsq
  obtain ⟨ho,hg⟩ := rest q hq hqm
  apply avoid q hq (hqm.trans hmn)
  rw [hb,if_neg ho,if_neg hg,pow_two]
  exact hsq.trans hmn

theorem sieve (bad : ℕ → Prop) (hbad : Summable (mass bad)) :
    ∃ U : ℕ, 0 < U ∧ ∀ p N : ℕ, 8 ≤ p →
      ∃ S : Finset ℕ, N ≤ 4*S.card ∧ ∀ e ∈ S,
        e+1 ≤ N ∧ N ≤ 4*(e+1) ∧ ¬p ∣ e+1 ∧
          ∃ m t : ℕ, e+1 = m*t ∧ t ≤ U ∧ Squarefree m ∧
            ∀ q : ℕ, q.Prime → q ∣ m → ¬bad q := by
  classical
  obtain ⟨T,k,b,hb,hs⟩ := choose_barrier bad hbad
  let U := (Nat.factorial (T.sup id))^k
  have hU : 0 < U := pow_pos (Nat.factorial_pos _) _
  have ht (q : ℕ) (hq : q ∈ T) (hp : q.Prime) : q^k ∣ U :=
    pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos (le_sup (f := id) hq)) k
  refine ⟨U,hU,?_⟩
  intro p N hp
  let P := (range (N+1)).filter Nat.Prime
  let X (q : ℕ) := (range N).filter (fun e => q ∣ e+1)
  let E := P.biUnion (fun q => X (b q))
  let S := ((range N \ E) \ X p) \ range (N/4)
  have hE : 4*E.card ≤ N := by
    have aux : (E.card:ℝ) ≤ (N:ℝ) * (1/4) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (hs P (fun _ h => (mem_filter.mp h).2)) (Nat.cast_nonneg N))
      rw [mul_sum]
      have he : E.card ≤ ∑ q ∈ P, (X (b q)).card := card_biUnion_le
      apply ((Nat.cast_le (α := ℝ)).mpr he).trans
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro q _
      rw [← mul_div_assoc,mul_one]
      unfold X
      rw [Nat.card_multiples]
      exact Nat.cast_div_le
    exact_mod_cast (show (4:ℝ)*(E.card:ℝ) ≤ N by linarith)
  have hP : 8*(X p).card ≤ N := by
    unfold X
    rw [Nat.card_multiples]
    exact (Nat.mul_le_mul_right _ hp).trans (Nat.mul_div_le _ _)
  refine ⟨S,?_,?_⟩
  · have h1 := card_le_card_sdiff_add_card (s := range N) (t := E)
    have h2 := card_le_card_sdiff_add_card (s := range N \ E) (t := X p)
    have h3 := card_le_card_sdiff_add_card (s := (range N \ E) \ X p) (t := range (N/4))
    rw [card_range] at h1 h3
    unfold S
    omega
  intro e he
  obtain ⟨h1,h2⟩ := mem_sdiff.mp he
  obtain ⟨h3,h4⟩ := mem_sdiff.mp h1
  obtain ⟨h5,h6⟩ := mem_sdiff.mp h3
  have heN := mem_range.mp h5
  have hlow := Nat.not_lt.mp (mt mem_range.mpr h2)
  refine ⟨by omega,by omega,fun h => h4 (mem_filter.mpr ⟨h5,h⟩),
    remaining_squarefree hb hU ht (Nat.succ_pos e) ?_⟩
  intro q hq hqe hdiv
  have hle := Nat.le_of_dvd (Nat.succ_pos e) hqe
  apply h6
  exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩,mem_filter.mpr ⟨h5,hdiv⟩⟩

end
end SameGame.Arithmetic.Splitting
