module

public import SameGame.Endpoint
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Clearing common factors of the endpoint polynomials

Rational splitting of both endpoint polynomials suffices. Their leading
coefficients and multiplicities are arbitrary. One nonzero integer
multiple of the whole recurrence makes both factorizations integral.
-/

namespace SameGame.Arithmetic
open Polynomial

private theorem enumerate_roots {S : Multiset ℚ} {d : ℕ} (h : S.card = d) :
    ∃ r : Fin d → ℚ, (S.map (fun a => X - C a)).prod = ∏ i, (X - C (r i)) := by
  have he : S.toList.length = d := (Multiset.length_toList _).trans h
  rw [← he]
  refine ⟨S.toList.get, ?_⟩
  have hs : (↑(List.ofFn S.toList.get) : Multiset ℚ) = S := by
    rw [List.ofFn_get, Multiset.coe_toList]
  calc
    _ = ((↑(List.ofFn S.toList.get) : Multiset ℚ).map (fun a => X - C a)).prod :=
      congrArg (fun s : Multiset ℚ => (s.map (fun a => X - C a)).prod) hs.symm
    _ = _ := by rw [Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]; rfl

theorem rational_endpoint {P : Polynomial ℤ} {d : ℕ} (hP : P ≠ 0)
    (dP : P.natDegree = d) (sP : Splits (P.map (Int.castRingHom ℚ))) (i : ℕ) :
    ∃ c : ℤ, c ≠ 0 ∧ Endpoint d (fun m : ℕ => c * P.eval ((m+i:ℕ):ℤ)) := by
  let f := Int.castRingHom ℚ
  let Q := P.map f
  have hd : Q.natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (f := f) Int.cast_injective _
  have hc : Q.leadingCoeff = (P.leadingCoeff : ℚ) := by
    rw [leadingCoeff,hd]
    exact coeff_map f P.natDegree
  have hr : Q.roots.card = Q.natDegree := (sP.natDegree_eq_card_roots).symm
  obtain ⟨r,he⟩ := enumerate_roots (hr.trans (hd.trans dP))
  have hq := C_leadingCoeff_mul_prod_multiset_X_sub_C hr
  rw [he,hc] at hq
  let u (a : Fin d) := ((r a).den : ℤ)
  have hu (a : Fin d) : u a ≠ 0 := Int.ofNat_ne_zero.mpr (r a).den_nz
  refine ⟨∏ a, u a, Finset.prod_ne_zero_iff.mpr (fun a _ => hu a), P.leadingCoeff,
    u,fun a => u a * i - (r a).num,leadingCoeff_ne_zero.mpr hP,hu,?_⟩
  intro m
  apply Int.cast_injective (α := ℚ)
  have hq' : (Int.cast (P.eval ((m+i:ℕ):ℤ)) : ℚ) =
      Q.eval (f ((m+i:ℕ):ℤ)) := by
    rw [show Q = P.map f by rfl,eval_map,eval₂_at_apply]
    rfl
  rw [Int.cast_mul,Int.cast_mul,hq',← hq,eval_mul,eval_C,eval_prod,mul_left_comm,
    Int.cast_prod,Int.cast_prod,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  simp only [eval_sub,eval_X,eval_C,u,f,Int.cast_mul,Int.cast_add,Int.cast_sub,
    Int.cast_natCast,Int.coe_castRingHom,Nat.cast_add]
  rw [← Rat.den_mul_eq_num]
  ring

private theorem endpoint_scale {d : ℕ} {f : ℕ → ℤ} {a : ℤ} (ha : a ≠ 0)
    (h : Endpoint d f) : Endpoint d (fun m => a * f m) := by
  obtain ⟨c,u,v,hc,hu,he⟩ := h
  exact ⟨a*c,u,v,mul_ne_zero ha hc,hu,fun m => by dsimp only; rw [he,mul_assoc]⟩

theorem rational_endpoints {P Q : Polynomial ℤ} {d : ℕ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (dP : P.natDegree = d) (dQ : Q.natDegree = d)
    (sP : Splits (P.map (Int.castRingHom ℚ))) (sQ : Splits (Q.map (Int.castRingHom ℚ)))
    (i j : ℕ) :
    ∃ c : ℤ, c ≠ 0 ∧ Endpoint d (fun m : ℕ => c * P.eval ((m+i:ℕ):ℤ)) ∧
      Endpoint d (fun m : ℕ => c * Q.eval ((m+j:ℕ):ℤ)) := by
  obtain ⟨a,ha,h⟩ := rational_endpoint hP dP sP i
  obtain ⟨b,hb,h'⟩ := rational_endpoint hQ dQ sQ j
  refine ⟨a*b,mul_ne_zero ha hb,?_,?_⟩
  · rw [mul_comm a b]
    simpa only [mul_assoc] using endpoint_scale hb h
  · simpa only [mul_assoc] using endpoint_scale ha h'

end SameGame.Arithmetic
