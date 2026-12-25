module

public import Mathlib.Data.Fintype.Pigeonhole
public import SameGame.SplittingMatrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# An elementary upper bound for the average number of roots

Encode a residue root r modulo n by a short polynomial a vanishing
there and two bounded integers. If D is the determinant associated to
a and the fixed polynomial f, these integers are |D|/n and the quotient
of r(|D|/n) by n. Column divisibility proves injectivity.
-/

open Polynomial Finset
namespace SameGame.Arithmetic.Splitting
noncomputable section

variable {d : ℕ}

theorem short_vector {B n : ℕ} (hB : n < B^d) (hn : 0 < n) (r : ℕ) :
    ∃ v : Fin d → ℤ, (∀ i, |v i| ≤ (B:ℤ)) ∧ pack v ≠ 0 ∧ (n:ℤ) ∣ (pack v).eval (r:ℤ) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let g : (Fin d → Fin B) → ZMod n := fun x =>
    (↑((pack (fun i => ((x i).val:ℤ))).eval (r:ℤ)))
  obtain ⟨x,y,hxy,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simpa only [ZMod.card,Fintype.card_fun,Fintype.card_fin] using hB)
  let v : Fin d → ℤ := fun i => ((x i).val:ℤ) - (y i).val
  refine ⟨v,fun i => abs_le.mpr ?_, ?_, ?_⟩
  · unfold v
    have := (x i).isLt
    have := (y i).isLt
    omega
  · intro hz
    have ev := pack_eq_zero hz
    apply hxy
    funext i
    have h := congrFun ev i
    change ((x i).val:ℤ) - (y i).val = 0 at h
    exact Fin.ext (by omega)
  · have e : pack v = pack (fun i => ((x i).val:ℤ)) - pack (fun i => ((y i).val:ℤ)) := by
      simp only [pack, v, map_sub, sub_mul,sum_sub_distrib]
    rw [e, eval_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub, sub_eq_zero]
    exact eq

theorem fiber_unique {r s n : ℕ} {u : ℤ} (hu : 0 < u.natAbs)
    (e : r*u.natAbs/n = s*u.natAbs/n)
    (h : (n:ℤ) ∣ ((s:ℤ)-r)*u) : r = s := by
  have aux : (↑n:ℤ) ∣ ((s:ℤ)-r)*u.natAbs := by
    apply Int.natAbs_dvd_natAbs.mp
    have h' := Int.natAbs_dvd_natAbs.mpr h
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h'
  have he : s*u.natAbs ≡ r*u.natAbs [MOD n] := by
    rw [Nat.modEq_iff_dvd]
    simpa [sub_mul] using dvd_neg.mpr aux
  have hr := Nat.mod_add_div (r*u.natAbs) n
  have hs := Nat.mod_add_div (s*u.natAbs) n
  rw [e, ← show (s*u.natAbs)%n = (r*u.natAbs)%n from he,hs] at hr
  exact Nat.eq_of_mul_eq_mul_right hu hr.symm

/-- The interval parameter D is fixed independently of the scale B. -/
theorem root_upper (f : ℤ[X]) (hd : 1 < d) (hf : f.natDegree = d)
    (hirr : Irreducible (f.map (algebraMap ℤ ℚ))) (D : ℕ) :
    ∃ A : ℕ, ∀ B : ℕ, 0 < B → ∀ S : Finset (ℕ × ℕ),
      (∀ a ∈ S, a.1 < B^d ∧ B^d ≤ a.1*D ∧ a.2 < a.1 ∧ (a.1:ℤ) ∣ f.eval (a.2:ℤ)) →
      S.card ≤ A * B^d := by
  classical
  let H := ∑ i ∈ range (d+1), (f.coeff i).natAbs
  have hh (i : ℕ) : |f.coeff i| ≤ (H:ℤ) := by
    by_cases hi : i ≤ d
    · rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr (single_le_sum (f := fun j => (f.coeff j).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : i < d+1)))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),abs_zero]
      exact Int.natCast_nonneg _
  let K := detBound d H * D
  refine ⟨3^d*((K+1)*(K+1)),?_⟩
  intro B hB S hS
  let V := Fin d → ↥(Icc (-(B:ℤ)) (B:ℤ))
  let vec : V → Fin d → ℤ := fun v i => (v i).val
  have data (a : S) :
      ∃ (v : V) (u : ℤ), 0 < u.natAbs ∧ u.natAbs ≤ K ∧
      (syl d (pack (vec v)) f).det.natAbs = a.val.1*u.natAbs ∧
      commonRoot (pack (vec v)) f a.val.1 a.val.2 ∧
      ∀ s : ℕ, commonRoot (pack (vec v)) f a.val.1 s →
        (a.val.1:ℤ) ∣ ((s:ℤ)-a.val.2)*u := by
    obtain ⟨hlt,hle,hr,hroot⟩ := hS a a.property
    have hn := Nat.zero_lt_of_lt hr
    obtain ⟨v,hv,hv0,hv1⟩ := short_vector hlt hn a.val.2
    have hc : commonRoot (pack v) f a.val.1 a.val.2 := ⟨hv1,hroot⟩
    have hdeg := pack_degree (Nat.zero_lt_of_lt hd) v
    obtain ⟨u,he,hu⟩ := column_divisibility hd hdeg hf hc
    have ht := congrArg Int.natAbs he
    rw [Int.natAbs_mul,Int.natAbs_natCast] at ht
    refine ⟨fun i => ⟨v i,mem_Icc.mpr (abs_le.mp (hv i))⟩,u,?_,?_,ht,hc,hu⟩
    · have hne := syl_ne_zero hdeg hv0 hf hirr
      exact Int.natAbs_pos.mpr (fun hz => hne (by rw [he,hz,mul_zero]))
    · have le := syl_bound v f (Nat.zero_lt_of_lt hd) hv hh
      rw [ht] at le
      apply Nat.le_of_mul_le_mul_left _ hn
      exact le.trans ((Nat.mul_le_mul_left _ hle).trans (by unfold K; rw [mul_left_comm]))
  choose v u hpos hle hdet hroot hdiv using data
  have hidx (a : S) : a.val.2*(u a).natAbs / a.val.1 < K+1 := by
    have hr := (hS a a.property).2.2.1
    apply Nat.div_lt_of_lt_mul
    exact (Nat.mul_le_mul hr.le (hle a)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.zero_lt_of_lt hr))
  let code : S → V × Fin (K+1) × Fin (K+1) :=
    fun a => (v a,⟨_,Nat.lt_succ_of_le (hle a)⟩,⟨_,hidx a⟩)
  have inj : Function.Injective code := by
    intro a b hab
    have hv : v a = v b := congrArg Prod.fst hab
    have hu : (u a).natAbs = (u b).natAbs :=
      congrArg (fun z => z.2.1.val) hab
    have hi : a.val.2*(u a).natAbs / a.val.1 = b.val.2*(u b).natAbs / b.val.1 :=
      congrArg (fun z => z.2.2.val) hab
    have e := hdet a
    rw [hv, hdet b,← hu] at e
    have hn : a.val.1 = b.val.1 := Nat.eq_of_mul_eq_mul_right (hpos a) e.symm
    rw [← hu,← hn] at hi
    have hr := hroot b
    rw [← hv,← hn] at hr
    exact Subtype.ext (Prod.ext hn (fiber_unique
      (hpos a) hi (hdiv a _ hr)))
  have hc := Fintype.card_le_of_injective code inj
  simp only [V,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,
    Int.card_Icc] at hc
  exact hc.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (show ((B:ℤ)+1 - -(B:ℤ)).toNat ≤ 3*B by omega) d)).trans (by
      rw [mul_pow]; exact le_of_eq (by ring)))

end
end SameGame.Arithmetic.Splitting
