module

public import SameGame.Parse
public import SameGame.LanguageCount
public import SameGame.JacobianFactor

@[expose] public section

/-!
# Equations for unambiguous context-free languages

For each productive, unambiguous nonterminal one variable records its series.
Productive right-hand sides give the monomials of the system. The only factors
that can contribute to its Jacobian at the origin are those surrounded by
nullable symbols. Along each such dependency the same word can be derived
with strictly more productions. This gives an irreflexive transitive relation
on a finite index type.
-/

namespace SameGame.Parse
open Symbol List Jacobian
open LengthSeries (lang)
open scoped Classical
noncomputable section

variable {α : Type}

abbrev Index (g : ContextFreeGrammar α) :=
  {i : g.NT // Good g [nonterminal i]}

abbrev Choice {g : ContextFreeGrammar α} (i : Index g) :=
  {r : ContextFreeRule α g.NT // r ∈ g.rules ∧ r.input = i.val ∧ Good g r.output}

variable {g : ContextFreeGrammar α} {s : Form g}

instance indexFintype (g : ContextFreeGrammar α) : Fintype (Index g) := by
  let S := g.rules.image ContextFreeRule.input
  have mem (i : Index g) : i.val ∈ S := by
    obtain ⟨_,_,hr⟩ := i.property.1
    obtain ⟨r,h,he,_⟩ := hr.input
    exact Finset.mem_image.mpr ⟨r,h,he⟩
  apply Fintype.ofInjective (fun i : Index g => (⟨i.val,mem i⟩ : {j // j ∈ S}))
  exact fun i j he => Subtype.ext (Subtype.mk.inj he)

instance choiceFintype (i : Index g) : Fintype (Choice i) := by
  apply Fintype.ofInjective (fun r : Choice i => (⟨r.val,r.property.1⟩ : {j // j ∈ g.rules}))
  exact fun r t he => Subtype.ext (Subtype.mk.inj he)

theorem Words.rules (i : Index g) :
    Words g [nonterminal i.val] = fun w => ∃ r : Choice i, Words g r.val.output w := by
  funext w
  apply propext
  constructor
  · rintro ⟨rs,h⟩
    obtain ⟨r,hr,hi,ts,k,_⟩ := h.input
    have good : Good g r.output := by
      refine ⟨⟨ts,w,k⟩,?_⟩
      intro x a b ha hb
      exact (List.cons.inj (i.property.2 (ha.one hr hi) (hb.one hr hi))).2
    exact ⟨⟨r,hr,hi,good⟩,ts,k⟩
  · rintro ⟨r,rs,h⟩
    exact ⟨_,h.one r.property.1 r.property.2.1⟩

theorem Words.disjoint (i : Index g) (r t : Choice i) (w : List α)
    (h : Words g r.val.output w) (k : Words g t.val.output w) : r = t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact Subtype.ext (List.cons.inj (i.property.2 (ha.one r.property.1 r.property.2.1)
    (hb.one t.property.1 t.property.2.1))).1

def encode (g : ContextFreeGrammar α) : Symbol α g.NT → Option (Index g)
  | terminal _ => none
  | nonterminal i => if h : Good g [nonterminal i] then some ⟨i,h⟩ else none

def rule (i : Index g) (r : Choice i) : List (Option (Index g)) :=
  r.val.output.map (encode g)

variable [Fintype α]

def value (i : Index g) := lang (Words g [nonterminal i.val])

theorem single (u : Symbol α g.NT) (hu : Good g [u]) :
    lang (Words g [u]) = factor value (encode g u) := by
  cases u with
  | terminal x =>
    have he : Words g [terminal x] = (fun w => w = [x]) := by
      funext w
      apply propext
      constructor
      · rintro ⟨_,h⟩
        cases h with
        | emit _ k => cases k; rfl
      · rintro rfl
        exact ⟨[],Run.emit x .nil⟩
    rw [he,LengthSeries.terminal]
    rfl
  | nonterminal i =>
    rw [encode, dif_pos hu]
    rfl

theorem monomial (h : Good g s) :
    lang (Words g s) = ((s.map (encode g)).map (factor value)).prod := by
  induction s with
  | nil =>
    have he : Words g [] = (fun w => w = []) := by
      funext w
      apply propext
      constructor
      · rintro ⟨_,h⟩; cases h; rfl
      · rintro rfl; exact ⟨[],.nil⟩
    rw [he,LengthSeries.nil]
    rfl
  | cons x s ih =>
    have hs : Good g ([x] ++ s) := h
    obtain ⟨hl,hr⟩ := hs.parts
    change lang (Words g ([x] ++ s)) = _
    rw [Words.split,LengthSeries.concat _ _ hs.unique_split, single x hl,ih hr]
    rfl

theorem equations (i : Index g) :
    value i = ∑ r : Choice i, ((rule i r).map (factor value)).prod := by
  unfold value
  rw [Words.rules i, LengthSeries.union _ (Words.disjoint i)]
  exact Finset.sum_congr rfl (fun r _ => monomial r.property.2.2)

/-- Every parse of the lower symbol can be extended to a strictly longer
rule list for the same terminal word at the higher symbol. -/
def Longer (j i : Index g) : Prop :=
  ∀ {rs w}, Run g [nonterminal j.val] rs w →
    ∃ ts, Run g [nonterminal i.val] ts w ∧ rs.length < ts.length

instance transLonger (g : ContextFreeGrammar α) : IsTrans (Index g) Longer where
  trans i j k h k' := by
    intro rs w hr
    obtain ⟨ts,ht,lt⟩ := h hr
    obtain ⟨us,hu,lt'⟩ := k' ht
    exact ⟨us,hu,lt.trans lt'⟩

instance irreflLonger (g : ContextFreeGrammar α) : Std.Irrefl (Longer (g := g)) where
  irrefl i h := by
    obtain ⟨rs,w,hr⟩ := i.property.1
    obtain ⟨ts,ht,lt⟩ := h hr
    exact (Nat.ne_of_lt lt) (congrArg List.length (i.property.2 hr ht))

omit [Fintype α] in
theorem decode {u : Symbol α g.NT} {j : Index g}
    (he : encode g u = some j) : u = nonterminal j.val := by
  cases u with
  | terminal => cases he
  | nonterminal b =>
    rw [encode] at he
    split at he
    · obtain rfl := Option.some.inj he
      rfl
    · cases he

theorem eps (hn : ∀ u ∈ s.map (encode g), PowerSeries.constantCoeff (R := ℂ) (factor value u) ≠ 0) :
    Words g s [] := by
  induction s with
  | nil => exact ⟨[],.nil⟩
  | cons u s ih =>
    rw [map_cons,List.forall_mem_cons] at hn
    obtain ⟨h,k⟩ := hn
    obtain ⟨rs,hr⟩ := ih k
    cases he : encode g u with
    | none =>
      rw [he] at h
      exact (h PowerSeries.constantCoeff_X).elim
    | some j =>
      rw [he] at h
      obtain ⟨ts,ht⟩ := LengthSeries.nullable (Words g [nonterminal j.val]) h
      rw [decode he]
      exact ⟨_,ht.append hr⟩

theorem wf :
    WellFounded (fun j i : Index g => ∃ r p q, rule i r = p ++ some j :: q ∧
      (∀ u ∈ p, PowerSeries.constantCoeff (R := ℂ) (factor value u) ≠ 0) ∧
      (∀ u ∈ q, PowerSeries.constantCoeff (R := ℂ) (factor value u) ≠ 0)) := by
  refine Subrelation.wf ?_ (Finite.wellFounded_of_trans_of_irrefl (Longer (g := g)))
  rintro j i ⟨r,p,q,e,hp,hq⟩ rs w h
  unfold rule at e
  obtain ⟨a,b,e1,rfl,e2⟩ := List.map_eq_append_iff.mp e
  obtain ⟨u,c,rfl,he,rfl⟩ := List.map_eq_cons_iff.mp e2
  obtain ⟨xs,hx⟩ := eps hp
  obtain ⟨ys,hy⟩ := eps hq
  rw [decode he] at e1
  have body : Run g r.val.output (xs ++ (rs ++ ys)) w := by
    rw [e1]
    simpa using hx.append (h.append hy)
  exact ⟨_,body.one r.property.1 r.property.2.1,by simp; omega⟩

end
end SameGame.Parse
