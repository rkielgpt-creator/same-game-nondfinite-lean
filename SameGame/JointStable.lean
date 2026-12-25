module

public import SameGame.SingleB
public import SameGame.Certificates

@[expose] public section

/-!
# From determinant stability to a uniform prime window

The two transitions have different strides. We combine them over a
common scalar denominator. If all prime-stride entries have small loss
up to one sufficiently long horizon, the determinant growth test forces
a short stable basis of the joint system.
-/
namespace SameGame.Arithmetic
namespace Merge
open Polynomial Matrix Joint Descent Opt
noncomputable section

variable {k m d p : ℕ}

theorem denom_succ (D : Poly) (j : ℕ) :
    denominator D (j+1) = shift (denominator D j) * D := by
  rw [denominator,denominator,map_prod,Finset.prod_range_succ']
  simp only [Nat.cast_zero,map_zero,add_zero,comp_X]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  change _ = ((D.comp (X+C (i:ℤ))).comp (X+1))
  rw [comp_assoc,add_comp,X_comp,C_comp,Nat.cast_add,Nat.cast_one,map_add,map_one]
  rw [add_assoc,add_comm 1]

def jointIter (A : Mat k) (D : Poly) (B : Mat m) (F : Poly) (j : ℕ) : Mat (k+m) :=
  combine (Dyn.iter A j) (denominator D j) (Dyn.iter B j) (denominator F j)

theorem joint_zero (A : Mat k) (D : Poly) (B : Mat m) (F : Poly) :
    jointIter A D B F 0 = 1 := by
  simpa only [jointIter, Dyn.iter,denominator,Finset.range_zero,Finset.prod_empty]
    using (combine_one (k := k) (l := m) (R := Poly))

theorem joint_step (A : Mat k) (D : Poly) (B : Mat m) (F : Poly) :
    step (jointIter A D B F) := by
  intro j
  change _ = ((jointIter A D B F j).map shift) * jointIter A D B F 1
  have one (q : Poly) : denominator q 1 = q := by simp [denominator]
  simp only [jointIter,combine_map,Dyn.iter_one,one,combine_mul]
  rw [denom_succ,denom_succ,Dyn.iter,Dyn.iter]
  rfl


theorem short {A : Mat k} {D : Poly} {B : Mat m} {F : Poly}
    (hp : p.Prime) (hd : π p ^ d ∣ D)
    (w : Fin (k+m) → ℤ) {l : ℕ} (hl : 4*(k+m)+1 ≤ l)
    (small : ∀ j ≤ l, ∀ i r, π p ^ (d*j) ∣
      π p ^ (l/(4*(k+m)+1)) * Dyn.iter A j i r) :
    good (jointIter A D B F) p d w := by
  by_contra bad
  have hh := growth hp (joint_zero A D B F) (joint_step A D B F) bad
    (l := l) (bound_of_entries (s := l/(4*(k+m)+1)) (by
      intro j hj
      refine combine_entries (Dyn.iter A j) (denominator D j) (Dyn.iter B j) (denominator F j) (fun x => π p ^ (d*j) ∣ π p ^ (l/(4*(k+m)+1)) * x) ?_ ?_ ?_
      · simp
      · intro i r
        rw [mul_left_comm]
        exact dvd_mul_of_dvd_right (small _ hj i r) _
      · intro i r
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_denominator hd j) _) _) w)
  let C := 4*(k+m)+1
  have div : C*(l/C) ≤ l := Nat.mul_div_le l C
  change C ≤ l at hl
  change l ≤ (k+m)*(l/C+1) at hh
  have e : 4*((k+m)*(l/C+1)) + 1 ≤ l+l := by
    calc
      _ ≤ C*(l/C)+C := by unfold C; generalize l / (4*(k+m)+1) = b; nlinarith only [Nat.zero_le b]
      _ ≤ _ := Nat.add_le_add div hl
  omega


theorem enlarge {bad : ℕ → Prop} (hs : Summable (mass bad)) (N : ℕ) :
    Summable (mass (fun p => bad p ∨ p < N)) := by
  apply (summable_nat_add_iff N).mp
  apply ((summable_nat_add_iff N).mpr hs).congr
  intro n
  have h : ¬n+N < N := by omega
  simp [mass, Set.indicator]; split_ifs <;> first | rfl | tauto

theorem observe {a b : ℕ → ℕ} (ha : Stable a)
    (hb : ∃ m : ℕ, 0 < m ∧ ∃ B F, OneStep b (fun _ => 1) m 0 B F) :
    ∃ (bad : ℕ → Prop) (K L : ℕ), 0 < K ∧ Summable (mass bad) ∧
      ObservationData a b bad K L := by
  obtain ⟨k,hk,d,A,D,st,loss⟩ := ha
  obtain ⟨m,hm,B,F,sb⟩ := hb
  obtain ⟨bad,sm,N,cost⟩ := loss (4*(k+m)+1) (by omega)
  obtain ⟨E,K,M,hK,hM,it⟩ := st.iter
  obtain ⟨E',K',M',_,_,it'⟩ := sb.iter
  let L := Opt.window (M+M') (k+m) (E+E') d
  let threshold := L+(K+K')*L+M+M'+N
  refine ⟨fun p => bad p ∨ p < threshold,K+K',L,by omega,enlarge sm threshold,
    k,k+m,hk,by omega,?_⟩
  intro p hp goodp
  have hbig : threshold ≤ p := le_of_not_gt fun h => goodp (.inr h)
  unfold threshold at hbig
  obtain ⟨l,hl,small⟩ := cost p hp (by omega) (fun h => goodp (.inl h))
  have ia := it p hp (by omega)
  have ib := it' p hp (by omega)
  let U := jointIter (A p) (D p) (B p) (F p)
  have sc (j : ℕ) (i r : Fin (k+m)) : Scaled p ((E+E')*j) (U j i r) := by
    rw [Nat.add_mul]
    exact combine_scaled ⟨(ia j).2.1,(ia j).1⟩ ⟨(ib j).2.1,(ib j).1⟩ i r
  have hd : π p ^ d ∣ D p := by simpa [denominator] using (ia 1).2.2.2
  have hg : Opt.good U p d (compareRow hk (show k < k+m by omega)) :=
    short hp hd _ hl small
  let den (j n : ℕ) := (denominator (D p) j).eval (n:ℤ) * (denominator (F p) j).eval (n:ℤ)
  refine rows_of_good hp (show 0 < M+M' by omega) (show L ≤ p by omega)
    (show (K+K')*L ≤ p by omega) sc _ den ?_ hg
  intro j n hn hn'
  rw [Nat.add_mul] at hn'
  obtain ⟨hx,xa⟩ := (ia j).2.2.1 n (by omega) (by omega)
  obtain ⟨hy,xb⟩ := (ib j).2.2.1 n (by omega) (by omega)
  simp only [one_mul] at xb
  simp only [id_eq] at xa
  have hden : Exact p (d*j) (den j n) := by
    simpa only [den,Nat.zero_mul,Nat.add_zero] using Endpoint.mul hp hx hy
  refine ⟨hden.1,hden.2,?_⟩
  unfold U jointIter
  rw [show eval (n:ℤ) = ⇑(evalRingHom (n:ℤ)) from rfl,combine_map]
  exact combine_vec xa xb


theorem uniform {a b : ℕ → ℕ} (ha : Stable a)
    (hb : ∃ m : ℕ, 0 < m ∧ ∃ B F, OneStep b (fun _ => 1) m 0 B F)
    (point : Pointwise a b) :
    ∃ (bad : ℕ → Prop) (K : ℕ), 0 < K ∧ Summable (mass bad) ∧
      ∀ p : ℕ, p.Prime → ¬bad p → ∀ n : ℕ, 0 < n → K*n ≤ p →
      a (p*n) ≡ b n [MOD p] := by
  obtain ⟨bad,K,L,hK,sm,obs⟩ := observe ha hb
  obtain ⟨N,hN⟩ := propagate point obs
  refine ⟨fun p => bad p ∨ p < N,K,hK,enlarge sm N,?_⟩
  intro p hp goodp
  exact hN p (le_of_not_gt (fun h => goodp (.inr h))) hp (fun h => goodp (.inl h))

end
end Merge
end SameGame.Arithmetic
