module

public import SameGame.Embed
public import SameGame.Certificates

@[expose] public section

/-!
# Specialization of the substitute denominator

A fixed polynomial contributes just its multiplicity at the origin on
the range 0 < n < p after the substitution X = pn. The longer denominator
contributes one full block valuation for each group of p shifts.
-/

namespace SameGame.Embed
open Polynomial Arithmetic Descent
variable {p : ℕ} {f : Polynomial ℤ}

theorem den_ne (hf : f ≠ 0) (K : ℕ) : denominator f K ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => comp_X_add_C_ne_zero_iff.mpr hf

private theorem unit {x : ℤ} (hx : x ≠ 0) (sm : x.natAbs < p) : ¬ (p:ℤ) ∣ x :=
  fun h => (Nat.not_le_of_lt sm) (by simpa using Int.natAbs_le_of_dvd_ne_zero h hx)

theorem eval_unit {n : ℕ} (hf : f.eval 0 ≠ 0) (sm : (f.eval 0).natAbs < p) :
    Exact p 0 (f.eval ((p*n:ℕ):ℤ)) := by
  apply Endpoint.unit
  have h := unit hf sm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  let φ := Int.castRingHom (ZMod p)
  change φ (f.eval _) ≠ 0 at h ⊢
  rw [← eval₂_at_apply] at h ⊢
  simpa [φ] using h

theorem fixed (hf : f ≠ 0) :
    ∃ A : ℕ, ∀ p : ℕ, p.Prime → A ≤ p →
      ∀ n : ℕ, 0 < n → n < p →
        Exact p (rootMultiplicity 0 f) (f.eval ((p*n:ℕ):ℤ)) := by
  obtain ⟨g,he,hn⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf 0
  have hg : g.eval 0 ≠ 0 := fun h => hn (dvd_iff_isRoot.mpr h)
  rw [map_zero,sub_zero] at he
  refine ⟨(g.eval 0).natAbs+1,?_⟩
  intro p hp hA n hn hn'
  have hpow : Exact p (rootMultiplicity 0 f) (((p*n:ℕ):ℤ)^rootMultiplicity 0 f) := by
    have hnz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hunit : ¬ (p:ℤ) ∣ (n:ℤ) :=
      unit (by exact_mod_cast hn.ne') (by simpa using hn')
    rw [Nat.cast_mul,mul_pow]
    refine ⟨dvd_mul_right _ _,?_⟩
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hnz)]
    exact fun h => hunit ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)
  have hprod := Endpoint.mul hp hpow (eval_unit (n := n) hg (show (g.eval 0).natAbs < p from hA))
  rw [Nat.add_zero] at hprod
  nth_rw 2 [he]
  rw [eval_mul,eval_pow,eval_X]
  exact hprod

noncomputable def D (f F : Polynomial ℤ) (K p : ℕ) : Polynomial ℤ :=
  denominator f K * denominator F p

noncomputable def cost (f : Polynomial ℤ) (K d : ℕ) : ℕ :=
  rootMultiplicity 0 (denominator f K) + d

noncomputable def scale (p : ℕ) (R : Polynomial ℤ) : Polynomial ℤ :=
  R.comp (C (p:ℤ) * X)

theorem eval_scale (p n : ℕ) (R : Polynomial ℤ) :
    (scale p R).eval (n:ℤ) = R.eval ((p*n:ℕ):ℤ) := by simp [scale,eval_comp]

theorem denominatorExact {F : Polynomial ℤ} {d : ℕ}
    (hf : f ≠ 0) (hF : F ≠ 0) (h : Endpoint d (fun m => F.eval (m:ℤ))) (K : ℕ) :
    ∃ A M : ℕ, 0 < A ∧ 0 < M ∧ ∀ p : ℕ, p.Prime → M ≤ p →
      (∀ n : ℕ, M ≤ n → A*(n+1) ≤ p →
        Exact p (cost f K d) ((scale p (D f F K p)).eval (n:ℤ))) ∧
      Opt.π p ^ cost f K d ∣ scale p (D f F K p) := by
  obtain ⟨B,hb⟩ := fixed (den_ne hf K)
  obtain ⟨m,hm⟩ := eventual_nonroot hF
  obtain ⟨A,_,hA⟩ := Endpoint.bounds h hm
  let M := B + A + m + 1
  let v := cost f K d
  refine ⟨A+1,M+(A+1)*(M+v+1)+v+1,by omega,by omega,?_⟩
  intro p hp hp'
  have H (n : ℕ) (hn : M ≤ n) (hn' : (A+1)*(n+1) ≤ p) :
      Exact p v ((scale p (D f F K p)).eval (n:ℤ)) := by
    have hm' : m ≤ p*n := by
      exact (show m ≤ n from by unfold M at hn; omega).trans (Nat.le_mul_of_pos_left n hp.pos)
    have sm : A*(p*n+p*1) < p^2 := by
      rw [← Nat.mul_add, Nat.mul_left_comm,pow_two]
      apply Nat.mul_lt_mul_of_pos_left _ hp.pos
      rw [Nat.add_mul,one_mul] at hn'
      omega
    have hD := (hA p hp (by unfold M at hp'; omega)).2.2 _ 1 hm' sm
    rw [Nat.mul_one,Nat.mul_one] at hD
    have hq := hb p hp (by unfold M at hp'; omega) n (by unfold M at hn; omega)
      (by rw [Nat.add_mul,one_mul] at hn'; omega)
    rw [eval_scale,D,eval_mul,eval_den F]
    exact Endpoint.mul hp hq hD
  refine ⟨fun n hn => H n (by omega), ?_⟩
  apply Opt.recover (M := M) hp (Scaled.comp_scale p (D f F K p)) (by change 0 + v < p; omega)
  intro n hn hn'
  apply (H n hn ?_).1
  exact (Nat.mul_le_mul_left (A+1) (show n+1 ≤ M+v+1 from by omega)).trans (by omega)

end SameGame.Embed
