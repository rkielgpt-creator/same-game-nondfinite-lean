module

public import SameGame.Optimal
public import SameGame.Specialization
public import SameGame.Rows
public import SameGame.Exceptions
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace SameGame.Arithmetic
namespace Opt
open Polynomial Matrix
noncomputable section

variable {t p d K E M : ℕ} {T : ℕ → Mat t} {w : Fin t → ℤ}

/-- Clearing the denominators of all basis rows introduces the very
same integer factor on the two sides of a Cramer comparison. -/
def clear (c : Fin t → ℤ) (V : Matrix (Fin t) (Fin t) ℤ) :=
  Matrix.of (fun i j => c i * V i j)

theorem cleared_update (V : Matrix (Fin t) (Fin t) ℤ) (u : Fin t → ℤ)
    {c D : Fin t → ℤ} {q : ℤ} (hc : ∀ i, D i * c i = q) (i : Fin t) :
    q * ((clear c V).updateRow i u).det = (∏ k, c k) * (D i * (V.updateRow i u).det) := by
  have he : (clear c V).updateRow i (c i • u) = clear c (V.updateRow i u) := by
    ext j k
    by_cases h : j = i <;> simp [clear,updateRow_apply,h]
  rw [← hc i, mul_assoc, ← det_updateRow_smul, he, clear, det_mul_column, mul_left_comm]

theorem exact_mul (hp : p.Prime) {m n : ℕ} {a b : ℤ}
    (lo : (p:ℤ)^m ∣ a) (hi : ¬(p:ℤ)^(m+1) ∣ a) (hi' : ¬(p:ℤ)^(n+1) ∣ b) :
    ¬(p:ℤ)^(m+n+1) ∣ a*b := by
  rw [add_assoc]
  exact fun h => hi' (divide_exact (Nat.prime_iff_prime_int.mp hp) lo hi h)

theorem det_conditions (hp : p.Prime) (V : Matrix (Fin t) (Fin t) ℤ)
    (u : Fin t → ℤ) (den : ℤ) (j μ : ℕ)
    (hd : (p:ℤ)^j ∣ den) (hd' : ¬(p:ℤ)^(j+1) ∣ den)
    (hv : ¬(p:ℤ)^(μ+1) ∣ V.det)
    {c D : Fin t → ℤ} {q : ℤ} (hc : ∀ i, D i * c i = q) (hq : q ≠ 0)
    (nums : ∀ i, (p:ℤ)^(j+μ) ∣ D i * (V.updateRow i u).det) :
    ∃ e : ℕ, (¬ (p : ℤ)^(e+1) ∣ den * (clear c V).det) ∧
    ∀ i, (p : ℤ)^e ∣ q * ((clear c V).updateRow i u).det := by
  letI : Fact p.Prime := ⟨hp⟩
  let a := ∏ i, c i
  have hne : a ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => (mul_ne_zero_iff.mp ((hc i).trans_ne hq)).2)
  have ha : ¬ (p:ℤ)^(padicValInt p a+1) ∣ a := by
    rw [padicValInt_dvd_iff]
    exact not_or.mpr ⟨hne, Nat.not_succ_le_self _⟩
  refine ⟨padicValInt p a + (j+μ),?_,?_⟩
  · rw [clear,det_mul_column,mul_left_comm]
    exact exact_mul hp (padicValInt_dvd a) ha (exact_mul hp hd hd' hv)
  intro i
  rw [cleared_update V u hc,pow_add]
  exact mul_dvd_mul (padicValInt_dvd _) (nums i)

theorem eval_coeff {n m : ℕ} {P : Poly} (h : π p ^ m ∣ P) :
    (p:ℤ)^m ∣ P.eval (n:ℤ) := by
  obtain ⟨Q,rfl⟩ := h
  rw [eval_mul,eval_pow,π,eval_C]
  exact dvd_mul_right _ _

theorem eval_row (T : ℕ → Mat t) (x : Seed t) (n : ℕ) :
    eval (n:ℤ) ∘ row T x = x.2 ᵥ* (T x.1).map (eval (n:ℤ)) := by
  let ev := evalRingHom (n:ℤ)
  have hc : ev ∘ (C ∘ x.2) = x.2 := funext (fun _ => eval_C)
  funext i
  change ev ((C ∘ x.2 ᵥ* T x.1) i) = _
  rw [RingHom.map_vecMul, hc]
  rfl

theorem eval_coord {μ : ℕ} {f : Family t} (j i) (n : ℕ)
    (h : coord T p d μ f i (j,w) 0) :
    (p:ℤ)^(d*j+μ) ∣ (p:ℤ)^(d*(f i).1) *
    (((basis T f).map (eval (n:ℤ))).updateRow i (w ᵥ* (T j).map (eval (n:ℤ)))).det := by
  let ev := evalRingHom (n:ℤ)
  have hu : ev.mapMatrix ((basis T f).updateRow i (row T (j,w))) =
      ((basis T f).map (eval (n:ℤ))).updateRow i (w ᵥ* (T j).map (eval (n:ℤ))) := by
    have he := eval_row T (j,w) n
    ext k r
    by_cases hh : k = i
    · subst k
      rw [RingHom.mapMatrix_apply, map_apply, updateRow_self, updateRow_self]
      exact congrFun he r
    rw [RingHom.mapMatrix_apply, map_apply, updateRow_ne hh, updateRow_ne hh, map_apply]
    rfl
  have hc := eval_coeff (n := n) h
  rw [eval_mul,eval_pow,π,eval_C] at hc
  rw [Nat.add_comm,← hu,← RingHom.map_det]
  exact hc

theorem eval_scaled (hp : p.Prime) {f : Family t} {μ : ℕ}
    (hs : ∀ j i r, Scaled p (E*j) (T j i r)) (hf : ∀ i, (f i).1 < t)
    (lo : π p ^ μ ∣ (basis T f).det) (hi : ¬π p ^ (μ+1) ∣ (basis T f).det)
    (big : t*(E*t)+μ < p) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ n ≤ M + (t*(E*t)+μ) ∧
      ¬ (p:ℤ)^(μ+1) ∣ ((basis T f).map (eval (n:ℤ))).det := by
  have hb : ∀ i r, Scaled p (E*t) (basis T f i r) := by
    intro i r
    simp only [basis,of_apply,Function.comp_apply,row,vecMul,dotProduct]
    apply Scaled.sum
    intro k _
    have hC : Scaled p 0 (C ((f i).2 k)) := Scaled.of_degree p (by simp)
    have h := hC.mul (hs (f i).1 k r)
    rw [zero_add] at h
    exact h.mono (Nat.mul_le_mul_left _ (hf i).le)
  obtain ⟨n,hn,hn',hns⟩ := Scaled.specialize hp big (Scaled.det hb)
    (by rw [map_pow]; exact lo) (by rw [map_pow]; exact hi) M
  refine ⟨n,hn,hn',?_⟩
  change ¬ (p:ℤ)^(μ+1) ∣ ((evalRingHom (n:ℤ)).mapMatrix (basis T f)).det
  rw [← RingHom.map_det]
  exact hns

def window (M t E d : ℕ) := M + (t*(E*t)+(d*(t*t)+t)) + t

/-- A good prime large enough for the fixed initialization window gives
all the specialized numerical transition and determinant identities. -/
theorem rows_of_good (hp : p.Prime) (hM : 0 < M)
    (big : window M t E d ≤ p) (fit : K * window M t E d ≤ p)
    (hs : ∀ j i r, Scaled p (E*j) (T j i r))
    (Y : ℕ → Fin t → ℤ) (D : ℕ → ℕ → ℤ)
    (act : ∀ j n, M ≤ n → K*(n+j) ≤ p →
      (p:ℤ)^(d*j) ∣ D j n ∧ ¬ (p:ℤ)^(d*j+1) ∣ D j n ∧
      ((T j).map (eval (n:ℤ))) *ᵥ Y n = D j n • Y (n+j))
    (hg : good T p d w) :
    RowSystem Y w p K (window M t E d) := by
  obtain ⟨f,μ,hf,hμ,lo,hi,hc⟩ := hg
  obtain ⟨n,hn,hn',hns⟩ := eval_scaled hp hs (fun i => (hf i).2) lo hi
    (by unfold window at big; omega) M
  have hnL : n+t ≤ window M t E d := by unfold window; omega
  let V := (basis T f).map (eval (n:ℤ))
  let den := fun i => D (f i).1 n
  let q := ∏ i, den i
  let c := fun i => ∏ k ∈ Finset.univ.erase i, den k
  have hci (i) : den i * c i = q :=
    Finset.mul_prod_erase _ den (Finset.mem_univ _)
  have hsD (i) := act (f i).1 n hn
    ((Nat.mul_le_mul_left K ((Nat.add_le_add_left (hf i).2.le n).trans hnL)).trans fit)
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ he => (hsD i).2.1 (by change _ ∣ den i; rw [he]; exact dvd_zero _))
  refine ⟨n,clear c V,q,fun l => (T (l-n)).map (eval (n:ℤ)),fun l => D (l-n) n,
    hM.trans_le hn,hnL,fit,hq,?_,?_,?_⟩
  · intro l hl hl'
    obtain ⟨_,hd,hY⟩ := act (l-n) n hn (by rwa [Nat.add_sub_of_le hl])
    rw [Nat.add_sub_of_le hl] at hY
    exact ⟨fun he => hd (by dsimp only at he; rw [he]; exact dvd_zero _),hY⟩
  · intro i
    refine ⟨n+(f i).1, (f i).2, Nat.le_add_right _ _, Nat.add_lt_add_left (hf i).2 n,
      (hf i).1,?_⟩
    simp only [Nat.add_sub_cancel_left]
    have hv : V i = (f i).2 ᵥ* (T (f i).1).map (eval (n:ℤ)) := eval_row T (f i) n
    funext r
    simp only [Pi.smul_apply,smul_eq_mul,clear,of_apply]
    rw [← mul_assoc]
    change den i * c i * V i r = q * _
    rw [hci, hv]
  · intro l hl hl'
    obtain ⟨hd,hd',_⟩ := act (l-n) n hn (by rwa [Nat.add_sub_of_le hl])
    apply det_conditions hp V _ _ (d*(l-n)) μ hd hd' hns hci hq
    intro i
    exact (eval_coord (l-n) i n (hc i _)).trans (mul_dvd_mul_right (hsD i).1 _)

/-- A short interval of numerical divisibilities suffices to test all
coefficients to a given precision. -/
theorem recover (hp : p.Prime) {P : Poly} {h : ℕ} (hs : Scaled p E P)
    (small : E+h < p)
    (all : ∀ n : ℕ, M ≤ n → n ≤ M+(E+h) → (p:ℤ)^h ∣ P.eval (n:ℤ)) :
    π p ^ h ∣ P := by
  classical
  by_contra hn
  have fail : ∃ j : ℕ, ¬π p ^ j ∣ P := ⟨h,hn⟩
  have hle := Nat.find_min' fail hn
  have hi := Nat.find_spec fail
  cases he : Nat.find fail with
  | zero => rw [he,pow_zero] at hi; exact hi (one_dvd _)
  | succ j =>
    rw [he] at hi hle
    have lo : π p ^ j ∣ P := by
      by_contra hc
      exact Nat.find_min fail (show j < Nat.find fail by omega) hc
    obtain ⟨n,hn,hn',hbad⟩ := Scaled.specialize (h := j) hp (by omega) hs
      (by rw [map_pow]; exact lo) (by rw [map_pow]; exact hi) M
    exact hbad ((pow_dvd_pow _ hle).trans (all n hn (by omega)))

end
end Opt
end SameGame.Arithmetic
