module

public import SameGame.SplittingSieve
public import SameGame.SplittingUpper

@[expose] public section

/-!
# Nonsplit primes for an irreducible polynomial of degree > 1

At each prime with two roots fix a first and a second root. For a
squarefree modulus built from these primes, each distinguished prime
divisor p gives a different root by using the second choice only at p.
A positive-density sieve then contradicts the elementary average bound.
-/
open Polynomial Finset
namespace SameGame.Arithmetic
namespace Splitting
noncomputable section

def two (f : ℤ[X]) (q : ℕ) : Prop :=
  ∃ x y : ZMod q, x ≠ y ∧ (f.map (Int.castRingHom (ZMod q))).eval x = 0 ∧
    (f.map (Int.castRingHom (ZMod q))).eval y = 0

def good (f : ℤ[X]) (q : ℕ) := Nat.Prime q ∧ two f q

private theorem choices (f : ℤ[X]) :
    ∃ x y : ℕ → ℕ, ∀ q, good f q → ¬ x q ≡ y q [MOD q] ∧
    (q:ℤ) ∣ f.eval (x q : ℤ) ∧ (q:ℤ) ∣ f.eval (y q : ℤ) := by
  have aux (q : ℕ) (hg : good f q) :
      ∃ a b : ℕ, ¬ a ≡ b [MOD q] ∧ (q:ℤ) ∣ f.eval (a:ℤ) ∧ (q:ℤ) ∣ f.eval (b:ℤ) := by
    obtain ⟨hq,x,y,hxy,hx,hy⟩ := hg
    letI : NeZero q := ⟨hq.ne_zero⟩
    have aux' (x : ZMod q) (hx : (f.map (Int.castRingHom (ZMod q))).eval x = 0) :
        (q:ℤ) ∣ f.eval (x.val:ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      change Int.castRingHom (ZMod q) (f.eval _) = 0
      rw [← eval₂_at_apply,← eval_map]
      simpa using hx
    refine ⟨x.val,y.val,?_,aux' x hx,aux' y hy⟩
    intro e
    apply hxy
    simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr e
  choose! x y h using aux
  exact ⟨x,y,h⟩

private theorem crt (f : ℤ[X]) (n : ℕ) (hn : 0 < n) (hs : Squarefree n)
    (z : ℕ → ℕ) (hz : ∀ q ∈ n.primeFactors, (q:ℤ) ∣ f.eval (z q:ℤ)) :
    ∃ r : ℕ, r < n ∧ (n:ℤ) ∣ f.eval (r:ℤ) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → r ≡ z q [MOD q] := by
  have prime (p) (hp : p ∈ n.primeFactors) := (Nat.mem_primeFactors.mp hp).1
  have pc {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
      (h : p ≠ q) := (Nat.coprime_primes (prime p hp) (prime q hq)).mpr h
  obtain ⟨w,hw⟩ := Nat.chineseRemainderOfFinset z id n.primeFactors
    (fun q hq => (prime q hq).ne_zero) (fun _ hp _ hq h => pc hp hq h)
  have hr (q) (hq : q ∈ n.primeFactors) : w%n ≡ z q [MOD q] :=
    (show w%n ≡ w [MOD q] from Nat.mod_mod_of_dvd _ (Nat.mem_primeFactors.mp hq).2.1).trans (hw q hq)
  refine ⟨w%n,Nat.mod_lt _ hn,?_,fun q hq hqn => hr q
    (Nat.mem_primeFactors.mpr ⟨hq,hqn,hn.ne'⟩)⟩
  have e : (n:ℤ) = ∏ q ∈ n.primeFactors, (q:ℤ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  rw [e]
  apply prod_dvd_of_coprime (fun _ hp _ hq h => (pc hp hq h).isCoprime)
  intro q hq
  have h := hz q hq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  let φ := Int.castRingHom (ZMod q)
  change φ (f.eval _) = 0 at h ⊢
  rw [← eval₂_at_apply] at h ⊢
  rw [show φ ((↑(w%n)):ℤ) = φ ((z q):ℤ) by
    change ((↑((↑(w%n:ℕ)):ℤ)):ZMod q) = ((↑((↑(z q)):ℤ)):ZMod q)
    rw [Int.cast_natCast, Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ q).mpr (hr q hq)]
  exact h

private theorem labeled (f : ℤ[X]) :
    ∃ R : ℕ → ℕ → ℕ, ∀ n p : ℕ, 0 < n → Squarefree n →
    (∀ q : ℕ, q.Prime → q ∣ n → good f q) → Nat.Prime p → p ∣ n →
    R n p < n ∧ (n:ℤ) ∣ f.eval (R n p:ℤ) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → R n p = R n q → p = q := by
  classical
  obtain ⟨x,y,h⟩ := choices f
  let z (p q : ℕ) := if p = q then x q else y q
  have aux (n p : ℕ) (hn : 0 < n) (hs : Squarefree n)
      (hg : ∀ q : ℕ, q.Prime → q ∣ n → good f q) :
      ∃ r : ℕ, r < n ∧ (n:ℤ) ∣ f.eval (r:ℤ) ∧
        ∀ q : ℕ, q.Prime → q ∣ n → r ≡ z p q [MOD q] := by
    apply crt f n hn hs
    intro q hq
    obtain ⟨hq,hqn,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨_,hx,hy⟩ := h q (hg _ hq hqn)
    unfold z
    split <;> assumption
  choose! R hR using aux
  refine ⟨R,?_⟩
  intro n p hn hs hg hp hpn
  obtain ⟨hr,hd,hmod⟩ := hR n p hn hs hg
  refine ⟨hr,hd,?_⟩
  intro q _ _ he
  by_contra ne
  apply (h p (hg _ hp hpn)).1
  have h₁ := hmod p hp hpn
  have h₂ := (hR n q hn hs hg).2.2 p hp hpn
  rw [he] at h₁
  simpa [z,Ne.symm ne] using h₁.symm.trans h₂


private theorem count_bounds (f : ℤ[X]) (hf : Irreducible (f.map (algebraMap ℤ ℚ)))
    (hd : 1 < f.natDegree) (hb : Summable (mass (fun p => ¬two f p))) :
    ∃ K : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, 8 ≤ p ∧ good f p) →
      (∑ p ∈ P, (1:ℝ)/p) ≤ (K:ℝ) := by
  classical
  obtain ⟨R,hR⟩ := labeled f
  obtain ⟨U,hU,sieves⟩ := sieve (fun p => ¬two f p) hb
  obtain ⟨A,hA⟩ := root_upper f hd rfl hf (8*U)
  refine ⟨8*A*(U+1),?_⟩
  intro P hP
  let B := 2 * ∏ p ∈ P, p
  let T := B ^ f.natDegree
  let N := fun p : ℕ => T / (2*p)
  have hB : 0 < B := Nat.mul_pos (by decide) (prod_pos fun p hp => (hP p hp).2.1.pos)
  have hT : 0 < T := pow_pos hB _
  have hN (p : ℕ) (hp : p ∈ P) : 2*p*N p = T := by
    apply Nat.mul_div_cancel'
    exact dvd_trans (mul_dvd_mul_left 2 (dvd_prod_of_mem (fun i => i) hp))
      (dvd_pow_self B (by omega : f.natDegree ≠ 0))
  choose! S hS hmem using fun p hp => sieves p (N p) (hP p hp).1
  let Z : Finset ((_:ℕ) × ℕ) := P.sigma S
  have hdata (a : Z) : ∃ n t : ℕ, 0 < n ∧ n < T ∧ T ≤ n*(8*U) ∧ t ≤ U ∧
      a.val.1*(a.val.2+1) = n*t ∧ Squarefree n ∧
      (∀ q : ℕ, q.Prime → q ∣ n → good f q) ∧
      Nat.Prime a.val.1 ∧ a.val.1 ∣ n := by
    obtain ⟨⟨p,e⟩,ha⟩ := a
    obtain ⟨hp,he⟩ := mem_sigma.mp ha
    obtain ⟨_,hpr,hg⟩ := hP p hp
    obtain ⟨hle,hlo,hnd,m,t,heq,ht,hsq,hn⟩ := hmem p hp e he
    have hpm : ¬p ∣ m := fun h => hnd (h.trans ⟨t,heq⟩)
    have hm : 0 < m := Nat.pos_of_ne_zero fun eq => by rw [eq,zero_mul] at heq; omega
    have ht0 : 0 < t := Nat.pos_of_ne_zero fun eq => by rw [eq,mul_zero] at heq; omega
    refine ⟨p*m,t,Nat.mul_pos hpr.pos hm,?_,?_,ht,?_,?_,?_,hpr,dvd_mul_right _ _⟩
    · have hmt := Nat.le_mul_of_pos_right m ht0
      have hl : p*m ≤ p*N p := Nat.mul_le_mul_left _ (by omega)
      have hc := hN p hp
      rw [mul_assoc] at hc
      omega
    · rw [← hN p hp]
      calc 2*p*N p ≤ 2*p*(4*(m*t)) := Nat.mul_le_mul_left _ (by omega)
           _ = p*m*(8*t) := by ring
           _ ≤ p*m*(8*U) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
    · change p*(e+1) = _
      rw [heq,mul_assoc]
    · exact (Nat.squarefree_mul (hpr.coprime_iff_not_dvd.mpr hpm)).mpr
        ⟨hpr.prime.squarefree,hsq⟩
    · intro q hq hqn
      rcases hq.dvd_mul.mp hqn with h|h
      · have heqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hpr).mp h
        exact heqp.symm ▸ (show good f p from ⟨hpr,hg⟩)
      · exact ⟨hq,not_not.mp (hn q hq h)⟩
  choose n t hpos hlt hlow ht hprod hsq hg hp hdvd using hdata
  let pair (a : Z) : ℕ × ℕ := (n a, R (n a) a.val.1)
  let W := univ.image pair
  have hW : W.card ≤ A*T := by
    apply hA B hB
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,hroot,_⟩ := hR _ _ (hpos a) (hsq a) (hg a) (hp a) (hdvd a)
    exact ⟨hlt a,hlow a,hr,hroot⟩
  let code (a : Z) : W × Fin (U+1) :=
    (⟨pair a,mem_image_of_mem _ (mem_univ a)⟩,⟨t a,Nat.lt_succ_of_le (ht a)⟩)
  have inj : Function.Injective code := by
    intro a b hab
    have hn : n a = n b := congrArg (fun z => z.1.val.1) hab
    have hr : R (n a) a.val.1 = R (n b) b.val.1 := congrArg (fun z => z.1.val.2) hab
    have he : t a = t b := congrArg (fun z => z.2.val) hab
    rw [← hn] at hr
    have hpb := hdvd b
    rw [← hn] at hpb
    have hpp := (hR _ _ (hpos a) (hsq a) (hg a) (hp a) (hdvd a)).2.2 _ (hp b) hpb hr
    have h := hprod a
    rw [hn,he,← hprod b,hpp] at h
    have h₂ := Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (hp b).pos h)
    exact Subtype.ext (Sigma.ext hpp (heq_of_eq h₂))
  have hc := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at hc
  have hle : (∑ p ∈ P, 2*N p) ≤ (8*A*(U+1))*T := by
    calc
      _ ≤ ∑ p ∈ P, 8*(S p).card := sum_le_sum (fun p hp' => by
        have h := hS p hp'
        omega)
      _ = 8*Z.card := by rw [← mul_sum]; simp [Z,card_sigma]
      _ ≤ 8*(A*T*(U+1)) := Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_right _ hW))
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<T by exact_mod_cast hT)
  rw [sum_mul]
  have eq (p) (hp' : p ∈ P) : (1:ℝ)/p*T = ↑(2*N p) := by
    rw [div_mul_eq_mul_div,one_mul,div_eq_iff (by exact_mod_cast (hP p hp').2.1.ne_zero :
      (p:ℝ) ≠ 0)]
    exact_mod_cast (show T = 2*N p*p by rw [← hN p hp']; ring)
  rw [sum_congr rfl eq,← Nat.cast_sum]
  exact_mod_cast hle

end
end Splitting

open Splitting in
/-- An irreducible polynomial of degree at least two has fewer than two
distinct residue roots on a set of primes of divergent reciprocal sum. -/
theorem nonsplit_diverges (f : Polynomial ℤ)
    (hf : Irreducible (f.map (algebraMap ℤ ℚ))) (hd : 1 < f.natDegree) :
    ¬ Summable (mass (fun p => ¬ ∃ x y : ZMod p, x ≠ y ∧
        (f.map (Int.castRingHom (ZMod p))).eval x = 0 ∧
        (f.map (Int.castRingHom (ZMod p))).eval y = 0)) := by
  classical
  change ¬ Summable (mass (fun p => ¬ two f p))
  intro h
  obtain ⟨K,hK⟩ := count_bounds f hf hd h
  let G := {p : ℕ | 8 ≤ p ∧ good f p}
  have hG : Summable (G.indicator (fun p => (1:ℝ)/p)) := by
    apply summable_of_sum_range_le (fun i => by by_cases hi : i ∈ G <;> simp [Set.indicator, hi] <;> positivity)
      (c := (K:ℝ))
    intro N
    have t := hK ((range N).filter (fun p => p ∈ G)) (fun _ hp => (mem_filter.mp hp).2)
    simpa only [sum_filter,Set.indicator] using t
  apply not_summable_one_div_on_primes
  apply (summable_nat_add_iff 8).mp
  apply ((summable_nat_add_iff 8).mpr (h.add hG)).congr
  intro n
  have hle : 8 ≤ n+8 := by omega
  by_cases hp : (n+8).Prime
  · by_cases ht : two f (n+8) <;> simp [G,good,mass,Set.indicator,hp,hle,ht]
  · simp [G,good,mass,Set.indicator,hp]

end SameGame.Arithmetic
