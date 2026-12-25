module

public import SameGame.EmbedStep

@[expose] public section

/-!
# Transporting valuation loss to the minimal system

Cross multiplication gives a polynomial identity through any number
of blocks. Loss for the modified transition, normalized by the exact
block denominator, implies the same loss for the minimal recurrence.
-/

namespace SameGame.Embed
open Polynomial Arithmetic Matrix Descent
open Arithmetic.Opt (Mat Poly π shift)
variable {k p : ℕ}

theorem scale_shift (p : ℕ) (R : Poly) :
    scale p (R.comp (X+C (p:ℤ))) = shift (scale p R) := by
  change (R.comp _).comp _ = (R.comp _).comp (X+1)
  rw [comp_assoc,comp_assoc,add_comp,mul_comp,X_comp,X_comp,C_comp,C_comp,mul_add,mul_one]

theorem scale_step (P : Mat k) (p j : ℕ) :
    (Dyn.iter P ((j+1)*p)).map (scale p) =
      ((Dyn.iter P (j*p)).map (scale p)).map shift *
        (Dyn.iter P p).map (scale p) := by
  rw [Nat.succ_mul,add_comm,ShiftLoss.iter_add]
  have mul (A B : Mat k) : (A*B).map (scale p) = A.map (scale p) * B.map (scale p) :=
    Matrix.map_mul (f := compRingHom (C (p:ℤ) * X))
  rw [mul]
  congr 1
  exact Matrix.ext fun _ _ => scale_shift p _

theorem shift_smul (P : Mat k) (F : Poly) :
    (F • P).map shift = shift F • P.map shift := by
  apply Matrix.ext
  intro i j
  change shift (F * P i j) = shift F * shift (P i j)
  exact map_mul shift _ _

theorem iter {P T : Mat k} {F q : Poly}
    (h : F • (Dyn.iter P p).map (scale p) = scale p (denominator q p) • T)
    (j : ℕ) : denominator F j • (Dyn.iter P (j*p)).map (scale p) =
      scale p (denominator q (j*p)) • Dyn.iter T j := by
  induction j with
  | zero =>
    rw [zero_mul,Dyn.iter,Dyn.iter,Matrix.map_one _ (by simp [scale]) (by simp [scale])]
    simp [denominator,scale]
  | succ j ih =>
    have ih' := congrArg (fun A : Mat k => A.map shift) ih
    rw [shift_smul,shift_smul] at ih'
    have d : denominator F (j+1) = shift (denominator F j)*F := by
      rw [add_comm,ShiftLoss.den_add,mul_comm]
      simp [shift,denominator,prod_comp]
    have e : scale p (denominator q ((j+1)*p)) =
        shift (scale p (denominator q (j*p))) * scale p (denominator q p) := by
      rw [Nat.succ_mul,add_comm,ShiftLoss.den_add,mul_comm,← scale_shift]
      exact mul_comp _ _ _
    rw [d,scale_step,e,Dyn.iter,← smul_mul_smul_comm,ih',h,smul_mul_smul_comm]
    rfl

theorem loss {d s j : ℕ} {P T : Mat k} {F q : Poly}
    (hp : p.Prime) (hq : ¬ (p:ℤ) ∣ q.leadingCoeff)
    (h : F • (Dyn.iter P p).map (scale p) = scale p (denominator q p) • T)
    (div : π p ^ d ∣ F)
    (bad : ∃ i b, ¬ π p ^ (d*j) ∣ π p ^ s * Dyn.iter T j i b) :
    ShiftLoss.Loss P q p j s := by
  obtain ⟨i,b,hbad⟩ := bad
  obtain ⟨δ,_,lo,hi⟩ := ShiftLoss.order _ (ShiftLoss.upper hp hq j)
  refine ⟨δ,lo,i,b,?_⟩
  intro hd
  apply hbad
  apply Opt.divide_exact (Opt.prime hp) lo hi
  have e : denominator F j * scale p (Dyn.iter P (j*p) i b) =
      scale p (denominator q (j*p)) * Dyn.iter T j i b :=
    congrArg (fun V : Mat k => V i b) (iter h j)
  change π p ^ (δ + d * j) ∣ scale p (denominator q (j*p)) * _
  rw [mul_left_comm, ← e, mul_left_comm, Nat.add_comm, pow_add]
  exact mul_dvd_mul (dvd_denominator div j) hd

end SameGame.Embed
