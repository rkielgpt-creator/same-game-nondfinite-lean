module

public import SameGame.Endpoint
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact valuations of products of linear factors over blocks and remainders. -/
namespace SameGame.Arithmetic

open Finset
namespace Endpoint

variable {p d M : ℕ} {f : ℕ → ℤ}

theorem mul {a b : ℕ} {x y : ℤ} (hp : p.Prime)
    (hx : Exact p a x) (hy : Exact p b y) : Exact p (a+b) (x*y) := by
  rcases hx with ⟨⟨u,rfl⟩,hu⟩
  rcases hy with ⟨⟨v,rfl⟩,hv⟩
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [show (p:ℤ)^a*u*(p^b*v) = (p:ℤ)^(a+b)*(u*v) by rw [pow_add]; ring]
  refine ⟨dvd_mul_right _ _, fun h => ?_⟩
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hn)] at h
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with hu'|hv'
  · exact hu (by rw [pow_succ]; exact mul_dvd_mul_left _ hu')
  · exact hv (by rw [pow_succ]; exact mul_dvd_mul_left _ hv')

theorem unit {x : ℤ} (h : ¬ (p:ℤ) ∣ x) : Exact p 0 x := by
  simpa [Exact] using h

private theorem short {x : ℤ} (nz : x ≠ 0) (h : x.natAbs < p) : ¬ (p:ℤ) ∣ x :=
  fun dv => (Nat.not_le_of_lt h) (by simpa using Int.natAbs_le_of_dvd_ne_zero dv nz)

theorem prod_unit {ι : Type} {s : Finset ι} {g : ι → ℤ} (hp : p.Prime)
    (h : ∀ i ∈ s, ¬ (p:ℤ) ∣ g i) : Exact p 0 (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact unit (short one_ne_zero (by simpa using hp.one_lt))
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact mul hp (unit (h i (mem_insert_self ..)))
      (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem linear {u v : ℤ} (hp : p.Prime) (hu : ¬ (p:ℤ) ∣ u) (n j : ℕ)
    (hj : j ≤ p) (nz : ∀ i < j, u * ((n+i:ℕ):ℤ) + v ≠ 0)
    (sm : ∀ i < j, (u * ((n+i:ℕ):ℤ) + v).natAbs < p^2) :
    ∃ h, h ≤ 1 ∧ (j = p → h = 1) ∧ Exact p h (prodAt (fun m => u * m + v) n j) := by
  letI : Fact p.Prime := ⟨hp⟩
  let g : ℕ → ℤ := fun i => u * ((n+i:ℕ):ℤ) + v
  let r : Fin p → ZMod p := fun i => (g i.val : ZMod p)
  have bi : Function.Bijective r := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [ZMod.card]⟩
    intro i k he
    simp only [r, g, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add] at he
    have hu' : (u : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu
    have he' := add_left_cancel (mul_left_cancel₀ hu' (add_right_cancel he))
    exact Fin.ext (((ZMod.natCast_eq_natCast_iff ..).mp he').eq_of_lt_of_lt i.isLt k.isLt)
  obtain ⟨k,hk⟩ := bi.surjective 0
  have hit : (p:ℤ) ∣ g k.val := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hk
  have miss : ∀ i < j, i ≠ k.val → ¬ (p:ℤ) ∣ g i := by
    intro i hi ne dv
    have he : r ⟨i,lt_of_lt_of_le hi hj⟩ = r k :=
      ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dv).trans hk.symm
    exact ne (congrArg Fin.val (bi.injective he))
  change ∃ h : ℕ, h ≤ 1 ∧ (j = p → h = 1) ∧ Exact p h (∏ i ∈ range j, g i)
  by_cases h : k.val < j
  · refine ⟨1, le_rfl, fun _ => rfl, ?_⟩
    rw [← mul_prod_erase _ g (mem_range.mpr h)]
    have h1 : Exact p 1 (g k.val) := by
      refine ⟨by simpa using hit, fun dv => ?_⟩
      have hle := Int.natAbs_le_of_dvd_ne_zero dv (nz _ h)
      exact (not_le_of_gt (sm _ h)) (by simpa [Int.natAbs_pow, g] using hle)
    exact mul hp h1 (prod_unit hp fun i hi =>
      miss _ (mem_range.mp (mem_erase.mp hi).2) (mem_erase.mp hi).1)
  · refine ⟨0, by decide, fun he => (h (he.symm ▸ k.isLt)).elim, ?_⟩
    exact prod_unit hp (fun i hi => miss _ (mem_range.mp hi) (by
      intro he
      exact h (he ▸ mem_range.mp hi)))

theorem prod {ι : Type} {s : Finset ι} {g : ι → ℤ} {e : ι → ℕ} (hp : p.Prime)
    (h : ∀ i ∈ s, Exact p (e i) (g i)) : Exact p (∑ i ∈ s, e i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    exact unit (short one_ne_zero (by simpa using hp.one_lt))
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact mul hp (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem blocks {A : ℕ} (hp : p.Prime)
    (step : ∀ n j, M ≤ n → A*(n+j) < p^2 → j ≤ p →
      ∃ h, h ≤ d ∧ (j = p → h = d) ∧ Exact p h (prodAt f n j))
    (n q r : ℕ) (hr : r < p) (hn : M ≤ n) (hs : A*(n+(p*q+r)) < p^2) :
    ∃ h, h ≤ d ∧ (r = 0 → h = 0) ∧ Exact p (d*q+h) (prodAt f n (p*q+r)) := by
  induction q generalizing n with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add] at hs ⊢
    by_cases r0 : r = 0
    · subst r
      refine ⟨0, Nat.zero_le _, fun _ => rfl, ?_⟩
      simp only [prodAt, range_zero, prod_empty]
      exact unit (short one_ne_zero (by simpa using hp.one_lt))
    obtain ⟨h,le,_,ex⟩ := step n r hn hs hr.le
    exact ⟨h,le,fun e => (r0 e).elim,ex⟩
  | succ q ih =>
    rw [show p*(q+1)+r = p+(p*q+r) by ring] at hs ⊢
    rw [← Nat.add_assoc n] at hs
    obtain ⟨b,_,hb,ex⟩ := step n p hn
      (lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.le_add_right _ _)) hs) le_rfl
    obtain ⟨h,le,zero,ex'⟩ := ih (n+p) (by omega) hs
    refine ⟨h,le,zero,?_⟩
    rw [hb rfl] at ex
    rw [show d*(q+1)+h = d+(d*q+h) by ring]
    unfold prodAt at *
    rw [prod_range_add]
    simpa only [Nat.add_assoc] using mul hp ex ex'

theorem bounds (h : Endpoint d f) (nz : ∀ m, M ≤ m → f m ≠ 0) : EndpointBounds d M f := by
  classical
  obtain ⟨c,u,v,hc,hu,hf⟩ := h
  let B := 1 + c.natAbs + ∑ i, ((u i).natAbs + (v i).natAbs)
  have b : c.natAbs < B := by unfold B; omega
  have ub (i : Fin d) : (u i).natAbs + (v i).natAbs < B := by
    have he := single_le_sum (f := fun i => (u i).natAbs + (v i).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact lt_of_le_of_lt he (Nat.lt_add_of_pos_left (by omega))
  have small (i : Fin d) (n : ℕ) :
      (u i * (n:ℤ) + v i).natAbs < B*n + B := by
    have hi := ub i
    refine lt_of_le_of_lt (Int.natAbs_add_le ..) ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have nz' (n : ℕ) (hn : M ≤ n) (i : Fin d) : u i * (n:ℤ) + v i ≠ 0 := by
    intro he
    apply nz _ hn
    rw [hf, prod_eq_zero (mem_univ i) he, mul_zero]
  refine ⟨2*B, by omega, ?_⟩
  intro p hp bp
  have cp := short (p := p) hc (by omega)
  constructor
  · intro n hn hs
    rw [hf]
    apply mul hp (unit cp) (b := 0)
    apply prod_unit hp
    intro i _
    apply short (nz' n hn i)
    refine lt_of_lt_of_le (small i n) ?_
    rcases Nat.eq_zero_or_pos n with e|pos
    · simp only [e, Nat.mul_zero]; omega
    rw [Nat.mul_assoc] at hs
    have := Nat.mul_le_mul_left B pos
    omega
  have step : ∀ n j, M ≤ n → 2*B*(n+j) < p^2 → j ≤ p →
      ∃ h, h ≤ d ∧ (j = p → h = d) ∧ Exact p h (prodAt f n j) := by
    intro n j hn hs hj
    have lin (i : Fin d) := linear (v := v i) hp
      (short (hu i) (by have := ub i; omega)) n j hj
      (fun k _ => nz' _ (by omega) i) (fun k hk => by
        refine lt_of_lt_of_le (small i (n+k)) ?_
        rw [← Nat.mul_succ]
        apply le_trans _ hs.le
        exact Nat.mul_le_mul (by omega) (by omega))
    choose e hle heq hex using lin
    refine ⟨∑ i, e i, ?_, ?_, ?_⟩
    · simpa using sum_le_sum (s := univ) (fun i _ => hle i)
    · intro h
      simp [fun i => heq i h]
    · unfold prodAt
      simp only [hf]
      rw [prod_mul_distrib, prod_comm (s := range j) (t := univ)]
      rw [← Nat.zero_add (∑ i, e i)]
      exact mul hp (prod_unit hp fun _ _ => cp) (prod hp fun i _ => hex i)
  constructor
  · intro n j hn hs
    have e : p*(j/p)+j%p = j := Nat.div_add_mod j p
    obtain ⟨h,le,_,ex⟩ := blocks hp step n (j/p) (j%p) (Nat.mod_lt j hp.pos) hn (by rwa [e])
    rw [e] at ex
    exact ⟨_,Nat.le_add_right _ _,Nat.add_le_add_left le _,ex⟩
  · intro n j hn hs
    obtain ⟨h,_,z,ex⟩ := blocks hp step n j 0 hp.pos hn (by rwa [Nat.add_zero])
    simpa only [z rfl, Nat.add_zero] using ex

end Endpoint
end SameGame.Arithmetic
