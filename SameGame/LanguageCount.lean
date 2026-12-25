module

public import SameGame.Orbit
public import SameGame.Differential

@[expose] public section

/-!
# Length series under disjoint union and unique concatenation

The coefficients count terminal words without multiplicity.  We use
the bijection between functions on a finite ordinal and lists of the
specified length, then decompose the latter by their unique witnesses.
-/
namespace SameGame.LengthSeries

noncomputable section
variable {α : Type} [Fintype α]

abbrev lang (P : List α → Prop) : PowerSeries ℂ := series (SameGame.count P)

private abbrev Words (P : List α → Prop) (n : ℕ) :=
  {w : List α // w.length = n ∧ P w}

private def tupleEquiv (P : List α → Prop) (n : ℕ) :
    {w : Fin n → α // P (List.ofFn w)} ≃ Words P n :=
  Equiv.ofBijective (fun w => ⟨List.ofFn w.val,List.length_ofFn,w.property⟩) (by
    constructor
    · intro u v h
      exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
    · rintro ⟨w,rfl,hw⟩
      exact ⟨⟨w.get,by simpa using hw⟩,Subtype.ext (List.ofFn_get w)⟩)

private instance (P : List α → Prop) (n : ℕ) : Finite (Words P n) :=
  Finite.of_equiv _ (tupleEquiv P n)

private theorem coeff_lang (P : List α → Prop) (n : ℕ) :
    PowerSeries.coeff (R := ℂ) n (lang P) = (Nat.card (Words P n) : ℂ) := by
  rw [lang,series,PowerSeries.coeff_mk,count,Nat.card_congr (tupleEquiv P n)]

private theorem no_words {P : List α → Prop} {n : ℕ}
    (h : ∀ w : List α, w.length = n → ¬ P w) : PowerSeries.coeff (R := ℂ) n (lang P) = 0 := by
  letI : IsEmpty (Words P n) := ⟨fun w => h w.val w.property.1 w.property.2⟩
  rw [coeff_lang]
  simp

theorem empty : lang (fun _ : List α => False) = 0 := by
  ext n
  rw [map_zero]
  exact no_words (fun _ _ hf => hf)

theorem single (w : List α) : lang (fun v => v = w) = PowerSeries.X ^ w.length := by
  ext n
  rw [PowerSeries.coeff_X_pow]
  split
  · rename_i he
    have h : Nat.card (Words (fun v => v = w) n) = 1 := by
      refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨⟨w,he.symm,rfl⟩⟩⟩
      exact fun u v => Subtype.ext (u.property.2.trans v.property.2.symm)
    rw [coeff_lang,h,Nat.cast_one]
  · rename_i he
    exact no_words (by rintro u hu rfl; exact he hu.symm)

theorem nil : lang (fun w : List α => w = []) = 1 := by
  simpa using single ([] : List α)

theorem terminal (a : α) : lang (fun w : List α => w = [a]) = PowerSeries.X := by
  simpa using single [a]

theorem nullable (P : List α → Prop) : PowerSeries.constantCoeff (R := ℂ) (lang P) ≠ 0 → P [] := by
  intro h
  by_contra hn
  apply h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  apply no_words
  intro w hlen
  rwa [List.length_eq_zero_iff.mp hlen]

theorem union {ι : Type} [Fintype ι] (P : ι → List α → Prop)
    (h : ∀ i j w, P i w → P j w → i = j) :
    lang (fun w => ∃ i, P i w) = ∑ i, lang (P i) := by
  ext n
  let f : (Σ i, Words (P i) n) → Words (fun w => ∃ i, P i w) n :=
    fun u => ⟨u.2.val,u.2.property.1,u.1,u.2.property.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,u,hu,hi⟩ ⟨j,v,hv,hj⟩ he
      have uv : u = v := congrArg Subtype.val he
      subst v
      have ij := h i j u hi hj
      subst j
      rfl
    · rintro ⟨w,hw,i,hi⟩
      exact ⟨⟨i,w,hw,hi⟩,rfl⟩
  rw [coeff_lang,← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_sigma,Nat.cast_sum,map_sum]
  simp only [coeff_lang]

theorem concat (P Q : List α → Prop)
    (h : ∀ p q s t, P p → Q q → P s → Q t → p ++ q = s ++ t → p = s) :
    lang (fun w => ∃ p q, P p ∧ Q q ∧ p ++ q = w) = lang P * lang Q := by
  ext n
  let f : (Σ i : ↥(Finset.antidiagonal n), Words P i.val.1 × Words Q i.val.2) →
      Words (fun w => ∃ p q, P p ∧ Q q ∧ p ++ q = w) n :=
    fun ⟨i,p,q⟩ => ⟨p.val ++ q.val, by
      rw [List.length_append,p.property.1,q.property.1]
      exact Finset.mem_antidiagonal.mp i.property, p.val,q.val,p.property.2,q.property.2,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨⟨i,j⟩,hij⟩,⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩
          ⟨⟨⟨k,l⟩,hkl⟩,⟨s,hs,hs'⟩,⟨t,ht,ht'⟩⟩ he
      have eq : p ++ q = s ++ t := congrArg Subtype.val he
      have ps := h p q s t hp' hq' hs' ht' eq
      subst s
      have qt := List.append_cancel_left eq
      subst t
      change p.length = i at hp
      change p.length = k at hs
      change q.length = j at hq
      change q.length = l at ht
      subst i j k l
      rfl
    · rintro ⟨w,hw,p,q,hp,hq,rfl⟩
      refine ⟨⟨⟨(p.length,q.length),Finset.mem_antidiagonal.mpr ?_⟩,
        ⟨p,rfl,hp⟩,⟨q,rfl,hq⟩⟩,rfl⟩
      exact (List.length_append (as := p) (bs := q)).symm.trans hw
  rw [coeff_lang,← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_sigma,Nat.cast_sum,
    PowerSeries.coeff_mul,← Finset.sum_coe_sort (Finset.antidiagonal n)]
  simp only [coeff_lang,Nat.card_prod,Nat.cast_mul]

end
end SameGame.LengthSeries
