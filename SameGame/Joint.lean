module

public import SameGame.Dynamics
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import SameGame.Specialization
public import SameGame.EndpointProof
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-!
# Joint block transitions

The two block-diagonal matrices are multiplied by each other's scalar
denominators so that the integer state vector obeys one identity.
-/
namespace SameGame.Arithmetic.Joint

open Matrix Polynomial
variable {k l p d : ℕ} {R S : Type} [CommRing R] [CommRing S]
noncomputable section

def combine (A : Sq k R) (D : R) (B : Sq l R) (F : R) : Sq (k+l) R :=
  (fromBlocks (F • A) 0 0 (D • B)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

theorem combine_one :
    combine (1 : Sq k R) 1 (1 : Sq l R) 1 = 1 := by
  rw [combine,one_smul,one_smul,fromBlocks_one,submatrix_one_equiv]

theorem combine_mul (A A' : Sq k R) (D D' : R) (B B' : Sq l R) (F F' : R) :
    combine A D B F * combine A' D' B' F' =
    combine (A*A') (D*D') (B*B') (F*F') := by
  simp only [combine, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, mul_comm F' F, mul_comm D' D]

theorem combine_map (A : Sq k R) (D : R) (B : Sq l R) (F : R) (g : R →+* S) :
    (combine A D B F).map g = combine (A.map g) (g D) (B.map g) (g F) := by
  have hs {n : ℕ} (a : R) (M : Sq n R) : (a • M).map g = g a • M.map g := by
    ext i j
    change g (a * M i j) = g a * g (M i j)
    exact map_mul g _ _
  simp only [combine, ← submatrix_map, fromBlocks_map, hs, Matrix.map_zero _ (map_zero g)]

theorem combine_entries (A : Sq k R) (D : R) (B : Sq l R) (F : R)
    (P : R → Prop) (h0 : P 0) (ha : ∀ i j, P (F * A i j)) (hb : ∀ i j, P (D * B i j)) :
    ∀ i j, P (combine A D B F i j) := by
  intro i j
  rw [combine,submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    first | exact h0 | exact ha _ _ | exact hb _ _

theorem combine_vec {a b : ℕ → ℕ} {A : Sq k ℤ} {B : Sq l ℤ} {D F : ℤ} {j n : ℕ}
    (ha : A *ᵥ window a k (p*n) = D • window a k (p*(n+j)))
    (hb : B *ᵥ window b l n = F • window b l (n+j)) :
    combine A D B F *ᵥ state a b k p (k+l) n = (D*F) • state a b k p (k+l) (n+j) := by
  have h1 (m) : (state a b k p (k+l) m ∘ finSumFinEquiv) ∘ Sum.inl = window a k (p*m) := by
    funext i
    simp [state,window,i.isLt]
  have h2 (m) : (state a b k p (k+l) m ∘ finSumFinEquiv) ∘ Sum.inr = window b l m := by
    funext i
    simp [state,window]
  rw [combine,submatrix_mulVec_equiv,fromBlocks_mulVec,Equiv.symm_symm,h1,h2,
      smul_mulVec,smul_mulVec,zero_mulVec,zero_mulVec,ha,hb,zero_add,add_zero,
      smul_smul,smul_smul,mul_comm F D,← h1,← h2]
  funext i
  obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective i
  cases x <;> simp

theorem combine_mat {A U U' : Sq k R} {B V V' : Sq l R} {D F : R}
    (ha : A * U = D • U') (hb : B * V = F • V') :
    combine A D B F * combine U 1 V 1 = (D*F) • combine U' 1 V' 1 := by
  rw [combine_mul, ha,hb,combine,combine,one_smul,one_smul,mul_one,mul_one,
    smul_smul,smul_smul,mul_comm F D]
  ext i j
  simp only [submatrix_apply,smul_apply]
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;> simp [hi, hj]

theorem combine_det (U : Sq k R) (V : Sq l R) :
    (combine U 1 V 1).det = U.det * V.det := by
  rw [combine, det_submatrix_equiv_self, one_smul, one_smul, det_fromBlocks_zero₂₁]

theorem adjugate_bound (hp : p.Prime) {s : ℕ} {D : ℤ} {T U V : Sq k ℤ}
    (hD : (p:ℤ)^d ∣ D) (hU : ¬(p:ℤ)^(s+1) ∣ U.det)
    (step : T * U = D • V) :
    ∀ i r, (p:ℤ)^d ∣ (p:ℤ)^s * T i r := by
  letI : Fact p.Prime := ⟨hp⟩
  have hd := padicValInt_dvd (p := p) U.det
  have he : padicValInt p U.det ≤ s := by
    by_contra! h
    exact hU ((pow_dvd_pow _ h).trans hd)
  have hu : U.det ≠ 0 := by
    intro hu
    exact hU (by rw [hu]; exact dvd_zero _)
  have he' : ¬(p:ℤ)^(padicValInt p U.det+1) ∣ U.det := by
    rw [padicValInt_dvd_iff]
    exact not_or.mpr ⟨hu,Nat.not_succ_le_self _⟩
  have h := congrArg (· * U.adjugate) step
  rw [Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h
  obtain ⟨u,hdu⟩ := hd
  nth_rw 2 [hdu] at he'
  rw [pow_succ,mul_dvd_mul_iff_left
    (pow_ne_zero _ (Nat.prime_iff_prime_int.mp hp).ne_zero)] at he'
  intro i r
  have hz : (p:ℤ)^d ∣ U.det * T i r := by
    change _ ∣ (U.det • T) i r
    rw [h]
    change _ ∣ D * (V * U.adjugate) i r
    exact dvd_mul_of_dvd_left hD _
  rw [hdu,mul_right_comm] at hz
  exact ((Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right _ he' hz).trans
    (mul_dvd_mul_right (pow_dvd_pow _ he) _)

theorem combine_scaled {E F : ℕ} {A : Sq k (Polynomial ℤ)} {B : Sq l (Polynomial ℤ)}
    {D G : Polynomial ℤ} (ha : Scaled p E D ∧ ∀ i j, Scaled p E (A i j))
    (hb : Scaled p F G ∧ ∀ i j, Scaled p F (B i j)) :
    ∀ i j, Scaled p (E+F) (combine A D B G i j) := by
  apply combine_entries
  · exact Scaled.of_degree p (by simp)
  · intro i j
    rw [Nat.add_comm]
    exact hb.1.mul (ha.2 i j)
  · exact fun i j => ha.1.mul (hb.2 i j)

theorem prod_exact {q : ℕ → ℤ} {n j : ℕ} (hp : p.Prime)
    (h : ∀ m, n ≤ m → m < n+j → Exact p d (q m)) :
    Exact p (d*j) (prodAt q n j) := by
  induction j with
  | zero =>
    rw [prodAt_zero,Nat.mul_zero]
    exact Endpoint.unit (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  | succ j ih =>
    rw [prodAt_add,Nat.mul_succ]
    exact Endpoint.mul hp (ih (fun m hm h' => h m hm (by omega)))
      (h _ (Nat.le_add_right _ _) (by omega))

end
end SameGame.Arithmetic.Joint
