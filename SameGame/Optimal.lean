module

public import SameGame.Block
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

/-!
# Integral determinant proof of lattice stabilization

Each row is represented by a polynomial numerator and the expected
valuation of its denominator. Relative to a candidate basis the weighted
Cramer determinants play the role of coordinates. This permits the
whole argument to take place over ℤ[X], without a completed field.

A plateau in the maximal determinant loss implies closure under the
semilinear step. Among optimal bases take one of least total row length.
A row of length j+1 can occur in this basis only if a row of length j
also occurs. Thus the basis uses only the first t iterates.

## How the certificate is chosen

For a seed x = (j,u), use the row u T(j) of length j. The row stands
for the rational row with denominator of valuation dj. The admissible
u are w and every vector divisible by p. For a list f of t such seeds,
write A for the polynomial matrix with those rows and c for the sum of
the lengths. The predicate `bound T p d w l m` requires

    p^(dc+t) ∣ p^m det A

for every list with lengths at most l. The shift by t normalizes the
loss for the initial rows p times the coordinate vectors to zero.

Suppose the least bound at l is also a bound at l+1. Choose an optimal
list at l of smallest c. Write μ = dc+t-m for the exact valuation of
its determinant. For a seed x of length j, let Δᵢ(x) replace row i in
that determinant. The predicate `coord` for an extra exponent e requires

    p^(μ+dj+e) ∣ p^(d jᵢ) Δᵢ(x).

Optimality yields this for e = 0 through length l+1. Minimality of c
gives e = 1 if j is strictly less than jᵢ. The identity `cramer_shift`
expands Δᵢ(x⁺) times the translated determinant as a sum over k of
translated Δₖ(x) times Δᵢ(fₖ⁺). This propagates the e = 0 bound to all
lengths. If the basis includes length j+1 but omits length j, use its
predecessor for x. In each term either the first or the second factor
has one extra power of p. This forces an extra power in the determinant
itself, a contradiction. This proves the short basis assertion.

If no such basis exists, each extra allowed length increases the least
bound by at least one. In particular a common entry loss s up through
length l forces l ≤ t(s+1), the estimate used for exceptional primes.
-/

namespace SameGame.Arithmetic.Opt
open Polynomial Matrix
noncomputable section
variable {t : ℕ}

abbrev Poly := Polynomial ℤ
abbrev Mat (t : ℕ) := Matrix (Fin t) (Fin t) Poly
abbrev Seed (t : ℕ) := ℕ × (Fin t → ℤ)
abbrev Family (t : ℕ) := Fin t → Seed t

def admissible (p : ℕ) (w : Fin t → ℤ) (x : Seed t) :=
  x.2 = w ∨ ∀ i, (p : ℤ) ∣ x.2 i
def allowed (p : ℕ) (w : Fin t → ℤ) (l : ℕ) (f : Family t) :=
  ∀ i, admissible p w (f i) ∧ (f i).1 ≤ l
def row (T : ℕ → Mat t) (x : Seed t) := (C ∘ x.2) ᵥ* T x.1
def basis (T : ℕ → Mat t) (f : Family t) : Mat t := Matrix.of (row T ∘ f)
def inc (x : Seed t) : Seed t := (x.1+1,x.2)
def cost (f : Family t) : ℕ := ∑ i, (f i).1
def π (p : ℕ) : Poly := C (p : ℤ)
def shift : Poly →+* Poly := compRingHom (X + 1)

theorem prime {p : ℕ} (hp : p.Prime) : Prime (π p) :=
  prime_C_iff.mpr (Nat.prime_iff_prime_int.mp hp)

theorem shift_π (p : ℕ) : shift (π p) = π p := C_comp

theorem shift_div (p m : ℕ) (A : Poly) :
    π p ^ m ∣ shift A ↔ π p ^ m ∣ A := by
  constructor
  · intro h
    let s : Poly →+* Poly := compRingHom (X - 1)
    have hs : s (π p) = π p := C_comp
    have hs' : s (shift A) = A := by
      change (A.comp (X + 1)).comp (X - 1) = A
      rw [comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel, comp_X]
    simpa only [map_pow, hs', hs] using map_dvd s h
  · intro h
    simpa only [map_pow, shift_π] using map_dvd shift h

theorem divide_exact {R : Type*} [CommRing R] [IsDomain R]
    {q a b : R} (hq : Prime q) {m n : ℕ} (lo : q^m ∣ a)
    (hi : ¬q^(m+1) ∣ a) (h : q^(m+n) ∣ a * b) : q^n ∣ b := by
  obtain ⟨c,rfl⟩ := lo
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hq.ne_zero)] at hi
  rw [pow_add, mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero _ hq.ne_zero)] at h
  exact hq.pow_dvd_of_dvd_mul_left _ hi h

variable {T : ℕ → Mat t}
def step (T : ℕ → Mat t) : Prop :=
  ∀ j, T (j+1) = ((T j).map (fun f => f.comp (X+1))) * T 1

theorem row_inc (hT : step T) (x : Seed t) :
    row T (inc x) = (shift ∘ row T x) ᵥ* T 1 := by
  have hc : shift ∘ (C ∘ x.2) = C ∘ x.2 := funext (fun _ => C_comp)
  have hr : shift ∘ row T x = (C ∘ x.2) ᵥ* (T x.1).map shift := by
    funext i
    rw [Function.comp_apply, row, RingHom.map_vecMul, hc]
  rw [hr, vecMul_vecMul, row]
  simp only [inc, hT x.1]
  rfl

theorem row_update (V : Mat t) (u : Fin t → Poly) (i : Fin t) :
    (V.updateRow i u).det = (u ᵥ* V.adjugate) i := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose,
    mulVec_transpose]

theorem cramer_shift (hT : step T) (f : Family t) (i : Fin t) (x : Seed t) :
    shift (basis T f).det * ((basis T f).updateRow i (row T (inc x))).det =
    ∑ k, shift ((basis T f).updateRow k (row T x)).det *
      ((basis T f).updateRow i (row T (inc (f k)))).det := by
  let V := basis T f
  let U := V.map shift
  let u := shift ∘ row T x
  have h (k) : shift (V.updateRow k (row T x)).det = (u ᵥ* U.adjugate) k := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← row_update]
    congr 1
    ext a b
    simp only [map_apply, updateRow_apply, U, u, Function.comp_apply, apply_ite shift]
  have h' (k) : ((basis T f).updateRow i (row T (inc (f k)))).det =
      (U * (T 1 * V.adjugate)) k i := by
    rw [row_update, row_inc hT, vecMul_vecMul]
    rfl
  change shift V.det * (V.updateRow i _).det = ∑ k, shift (V.updateRow k _).det * _
  simp_rw [h, h']
  rw [RingHom.map_det, RingHom.mapMatrix_apply, row_update, row_inc hT]
  change U.det * (u ᵥ* T 1 ᵥ* V.adjugate) i =
    ((u ᵥ* U.adjugate) ᵥ* (U * (T 1 * V.adjugate))) i
  rw [vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, adjugate_mul,
    Matrix.smul_mul, Matrix.one_mul]
  simp only [vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum];
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

/-- Cramer bound for one coefficient, with e additional powers of p. -/
def coord (T : ℕ → Mat t) (p d μ : ℕ) (f : Family t)
    (i : Fin t) (x : Seed t) (e : ℕ) :=
  π p ^ (μ+d*x.1+e) ∣ π p ^ (d*(f i).1) *
    ((basis T f).updateRow i (row T x)).det

variable {p d μ : ℕ} {f : Family t}

/-- The two coordinate bounds add along each term in the semilinear
matrix product. This is the main use of the exact value of the determinant. -/
theorem propagate_bound (hp : p.Prime) (hT : step T) (lo : π p ^ μ ∣ (basis T f).det)
    (hi : ¬π p ^ (μ+1) ∣ (basis T f).det) (x : Seed t) (i : Fin t) (e : ℕ)
    (h : ∀ k, ∃ a b : ℕ, e ≤ a+b ∧ coord T p d μ f k x a ∧
      coord T p d μ f i (inc (f k)) b) :
    coord T p d μ f i (inc x) e := by
  apply divide_exact (prime hp) ((shift_div _ _ _).mpr lo)
    (fun h => hi ((shift_div _ _ _).mp h))
  rw [mul_left_comm, cramer_shift hT, Finset.mul_sum]
  apply Finset.dvd_sum
  intro k _
  obtain ⟨a,b,hadd,ha,hb⟩ := h k
  unfold coord at ha hb
  have ha' := map_dvd shift ha
  rw [map_pow, map_mul, map_pow, shift_π] at ha'
  apply (mul_dvd_mul_iff_left (pow_ne_zero (d*(f k).1) (prime hp).ne_zero)).mp
  rw [← pow_add]
  refine dvd_trans (pow_dvd_pow (π p)
    (show d*(f k).1 + (μ+(μ+d*(inc x).1+e)) ≤
      μ+d*x.1+a + (μ+d*(inc (f k)).1+b) by
      simp only [inc, Nat.mul_add, Nat.mul_one]; omega)) ?_
  rw [pow_add]
  convert mul_dvd_mul ha' hb using 1
  ring

/-- A determinant of minimum valuation among all bases of a given depth
has integral Cramer coordinates. Choosing it at minimal total length
forces strict divisibility for replacements by shorter rows. -/
def bound (T : ℕ → Mat t) (p d : ℕ) (w : Fin t → ℤ) (l m : ℕ) :=
  ∀ f : Family t, allowed p w l f →
    π p ^ (d * cost f+t) ∣ π p ^ m * (basis T f).det

theorem update_cost (f : Family t) (i : Fin t) (x : Seed t) :
    cost (Function.update f i x)+(f i).1 = cost f + x.1 := by
  unfold cost
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => (f j).1) (Finset.mem_univ i)]
  rw [Function.update_self, add_right_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem update_basis (T : ℕ → Mat t) (f : Family t) (i : Fin t) (x : Seed t) :
    basis T (Function.update f i x) = (basis T f).updateRow i (row T x) := by
  ext k j
  by_cases he : k = i <;> simp [basis,updateRow_apply,he]

variable {w : Fin t → ℤ} {l m : ℕ}
theorem coord_from_det (hp : p.Prime) (hm : μ + m = d * cost f+t)
    (i : Fin t) (x : Seed t) (e : ℕ)
    (h : π p ^ (d * cost (Function.update f i x)+t+e) ∣
      π p ^ m * (basis T (Function.update f i x)).det) :
    coord T p d μ f i x e := by
  rw [update_basis] at h
  unfold coord
  apply (mul_dvd_mul_iff_left (pow_ne_zero m (prime hp).ne_zero)).mp
  have he := congrArg (d * ·) (update_cost f i x)
  simp only [Nat.mul_add] at he
  rw [← pow_add, show m+(μ+d*x.1+e) =
    d*(f i).1 + (d * cost (Function.update f i x)+t+e) by omega,
    pow_add, mul_left_comm (π p ^ m)]
  exact mul_dvd_mul_left _ h

theorem allowed_update (h : allowed p w l f) (i : Fin t) {x : Seed t}
    (hx : admissible p w x) (hl : x.1 ≤ l) :
    allowed p w l (Function.update f i x) := by
  intro k
  by_cases he : k = i
  · subst k
    rw [Function.update_self]
    exact ⟨hx,hl⟩
  rw [Function.update_of_ne he]
  exact h k

theorem seed (hT : T 0 = 1) (w : Fin t → ℤ) (p l : ℕ) :
    ∃ f : Family t, allowed p w l f ∧ cost f = 0 ∧ (basis T f).det = π p ^ t := by
  let f : Family t := fun i => (0, Pi.single i (p:ℤ))
  refine ⟨f, ?_, by simp [cost,f], ?_⟩
  · intro i
    refine ⟨Or.inr ?_, Nat.zero_le _⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp [f]
    · simp [f,hj]
  have id : basis T f = π p • (1 : Mat t) := by
    ext i j
    by_cases hj : j = i <;> simp [basis,row,f,hT,hj,Matrix.one_apply,π,Ne.symm]
  rw [id, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

theorem plateau (hp : p.Prime) (hT : T 0 = 1)
    (h : bound T p d w (l+1) m)
    (hmin : ∀ n < m, ¬bound T p d w l n) :
    ∃ (f : Family t) (μ : ℕ), allowed p w l f ∧ μ + m = d * cost f+t ∧
      π p ^ μ ∣ (basis T f).det ∧ ¬π p ^ (μ+1) ∣ (basis T f).det ∧
      (∀ i x, admissible p w x → x.1 ≤ l+1 → coord T p d μ f i x 0) ∧
      (∀ i x, admissible p w x → x.1 < (f i).1 → coord T p d μ f i x 1) := by
  classical
  let opt (n : ℕ) := ∃ g : Family t, allowed p w l g ∧ cost g = n ∧
    ¬π p ^ (d*cost g+t+1) ∣ π p ^ m * (basis T g).det
  have hopt : ∃ n, opt n := by
    cases m with
    | zero =>
      obtain ⟨f,hf,hc,hd⟩ := seed hT w p l
      refine ⟨_,f,hf,rfl,?_⟩
      rw [pow_zero,one_mul,hd,hc,mul_zero,zero_add,pow_succ]
      intro hdvd
      apply (prime hp).not_unit
      apply isUnit_of_dvd_one
      exact (mul_dvd_mul_iff_left (pow_ne_zero t (prime hp).ne_zero)).mp (by
        rw [mul_one]; exact hdvd)
    | succ m =>
      have hn := hmin m (Nat.lt_succ_self _)
      unfold bound at hn
      push_neg at hn
      obtain ⟨f,hf,hbad⟩ := hn
      refine ⟨_,f,hf,rfl,?_⟩
      rw [pow_succ', pow_succ', mul_assoc, mul_dvd_mul_iff_left (prime hp).ne_zero]
      exact hbad
  obtain ⟨f,hf,hc,hi⟩ := Nat.find_spec hopt
  have hle : m ≤ d*cost f+t := by
    by_contra! hm
    exact hi (dvd_mul_of_dvd_left (pow_dvd_pow _ hm) _)
  obtain ⟨μ,hm⟩ := Nat.exists_eq_add_of_le hle
  have hm' : μ + m = d*cost f+t := by omega
  have hf' : allowed p w (l+1) f := fun i =>
    ⟨(hf i).1,(hf i).2.trans (Nat.le_succ _)⟩
  have lo := h f hf'
  rw [hm,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (prime hp).ne_zero)] at lo
  rw [hm,add_assoc,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (prime hp).ne_zero)] at hi
  refine ⟨f,μ,hf,hm',lo,hi,?_,?_⟩
  · intro i x hx hx'
    exact coord_from_det hp hm' i x 0 (h _ (allowed_update hf' i hx hx'))
  · intro i x hx hx'
    apply coord_from_det hp hm'
    by_contra hn
    have he := update_cost f i x
    exact Nat.find_min hopt (show cost (Function.update f i x) < Nat.find hopt by omega)
      ⟨_, allowed_update hf i hx (hx'.le.trans (hf i).2),rfl,hn⟩

/-- Any length j+1 used in a minimal optimal basis forces length j as well. -/
theorem no_gaps (hp : p.Prime) (hT : step T) (hf : allowed p w l f)
    (lo : π p ^ μ ∣ (basis T f).det) (hi : ¬π p ^ (μ+1) ∣ (basis T f).det)
    (h : ∀ i x, admissible p w x → x.1 ≤ l+1 → coord T p d μ f i x 0)
    (hs : ∀ i x, admissible p w x → x.1 < (f i).1 → coord T p d μ f i x 1)
    (i : Fin t) (j : ℕ) (hj : (f i).1 = j+1) :
    ∃ k, (f k).1 = j := by
  by_contra! hn
  let x : Seed t := (j, (f i).2)
  have hx : admissible p w x := (hf i).1
  have he : inc x = f i := Prod.ext hj.symm rfl
  have hv : coord T p d μ f i (inc x) 1 := by
    apply propagate_bound hp hT lo hi
    intro k
    have ha : admissible p w (inc (f k)) := (hf k).1
    rcases lt_or_gt_of_ne (hn k) with hlt|hgt
    · exact ⟨0,1,by decide,h k x hx ((show x.1 ≤ l by
        have := (hf i).2; change j ≤ l; omega).trans (Nat.le_succ _)),
        hs i _ ha (by simp only [inc]; omega)⟩
    exact ⟨1,0,by decide,hs k x hx hgt,h i _ ha (Nat.succ_le_succ (hf k).2)⟩
  rw [he] at hv
  have id : row T (f i) = (basis T f) i := rfl
  unfold coord at hv
  rw [id, updateRow_eq_self, show μ + d*(f i).1 + 1 = d*(f i).1 + (μ+1) by omega,
    pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ (prime hp).ne_zero)] at hv
  exact hi hv

theorem short (f : Family t) (h : ∀ i j, (f i).1 = j+1 → ∃ k, (f k).1 = j) :
    ∀ i, (f i).1 < t := by
  intro i
  have all (j : ℕ) (hj : j ≤ (f i).1) : ∃ k, (f k).1 = j := by
    induction hj using Nat.decreasingInduction with
    | self => exact ⟨i,rfl⟩
    | of_succ j _ ih =>
      obtain ⟨k,hk⟩ := ih
      exact h k j hk
  have sub : Finset.range ((f i).1+1) ⊆ Finset.univ.image (fun k => (f k).1) := by
    intro j hj
    obtain ⟨k,hk⟩ := all j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk⟩
  have := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa using this

/-- Good primes have a short basis with a complete set of integral
Cramer coordinate bounds. Only rows with initial seed w are requested. -/
def good (T : ℕ → Mat t) (p d : ℕ) (w : Fin t → ℤ) : Prop :=
  ∃ (f : Family t) (μ : ℕ), (∀ i, admissible p w (f i) ∧ (f i).1 < t) ∧
    μ ≤ d * (t*t)+t ∧
    π p ^ μ ∣ (basis T f).det ∧ ¬π p ^ (μ+1) ∣ (basis T f).det ∧
    ∀ i j, coord T p d μ f i (j,w) 0

theorem stabilize (hp : p.Prime) (h0 : T 0 = 1) (hT : step T)
    (h : bound T p d w (l+1) m)
    (hmin : ∀ n < m, ¬bound T p d w l n) :
    good T p d w := by
  obtain ⟨f,μ,hf,hm,lo,hi,hc,hs⟩ := plateau hp h0 h hmin
  have sh := short f (no_gaps hp hT hf lo hi hc hs)
  refine ⟨f,μ,fun i => ⟨(hf i).1, sh i⟩,?_,lo,hi,?_⟩
  · have hct : cost f ≤ t*t := by
      simpa [cost] using Finset.sum_le_card_nsmul Finset.univ (fun i => (f i).1) t
        (fun i _ => (sh i).le)
    exact le_trans (by omega : μ ≤ d*cost f+t)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hct) _)
  · intro i j
    induction j generalizing i with
    | zero => exact hc i _ (.inl rfl) (Nat.zero_le _)
    | succ j ih =>
      apply propagate_bound hp hT lo hi (j,w)
      intro k
      exact ⟨0,0,le_rfl,ih k,hc i _ (show admissible p w (inc (f k)) from (hf k).1)
        (Nat.succ_le_succ (hf k).2)⟩

theorem growth (hp : p.Prime) (h0 : T 0 = 1) (hT : step T)
    (bad : ¬good T p d w) (h : bound T p d w l m) :
    l ≤ m := by
  induction l generalizing m with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    by_contra! hlt
    apply bad
    apply stabilize hp h0 hT h
    intro n hn hn'
    have := ih hn'
    omega

/-- A uniform bound s on entry losses bounds the loss of every
determinant by t*s. The initial rows p times the coordinates add t. -/
theorem bound_of_entries {s : ℕ}
    (h : ∀ j ≤ l, ∀ i r, π p ^ (d*j) ∣ π p ^ s * T j i r) (w : Fin t → ℤ) :
    bound T p d w l (t*(s+1)) := by
  intro f hf
  have hf' (i r) : π p ^ (d*(f i).1) ∣ π p ^ s * basis T f i r := by
    simp only [basis,of_apply,Function.comp_apply,row,vecMul,dotProduct,Finset.mul_sum]
    apply Finset.dvd_sum
    intro k _
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right (h _ (hf i).2 k r) _
  rw [Nat.mul_add,Nat.mul_one,pow_add,pow_add,mul_right_comm _ _ (basis T f).det]
  apply mul_dvd_mul_right
  rw [Matrix.det_apply', Finset.mul_sum]
  apply Finset.dvd_sum
  intro σ _
  rw [mul_left_comm]
  apply dvd_mul_of_dvd_right
  have hd := Finset.prod_dvd_prod_of_dvd
    (fun i => π p ^ (d*(f (σ i)).1)) (fun i => π p ^ s * basis T f (σ i) i)
    (s := Finset.univ) (fun i _ => hf' _ _)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, Nat.mul_comm s, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
    Equiv.sum_comp σ (fun i => (f i).1)] at hd
  exact hd

end
end SameGame.Arithmetic.Opt
