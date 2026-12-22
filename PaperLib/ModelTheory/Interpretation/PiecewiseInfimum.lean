module

public import PaperLib.ModelTheory.Interpretation.PiecewiseTheory
public import PaperLib.ModelTheory.Decidability.EffectiveProof

import PaperLib.Computability.Primrec.NormalForm
import PaperLib.ModelTheory.Decidability.EffectiveSyntax
import TauCeti.Computability.RE
import TauCeti.ModelTheory.Semantics

/-!
# Disjoint Sum with Marker Proposition and Infimum of First-Order Theories

This module constructs the disjoint sum language `propLang L₁ L₂` equipped with a fresh nullary
marker proposition `propMarker`, defines the infimum theory `theoryInf U V` (`U ⋎ V`) axiomatized
by `P → φ` for `φ ∈ U` and `¬ P → ψ` for `ψ ∈ V`, proves preservation of finite signature,
computable signature, finite axiomatizability, and recursive enumerability, and establishes the
infimum universal property under piecewise interpretability `Theory.PiecewiseInterprets`.

## Main declarations

- `FirstOrder.Language.PropExtRel`, `FirstOrder.Language.propLang`,
  `FirstOrder.Language.propMarker`, `FirstOrder.Language.propMarker_def`,
  `FirstOrder.Language.propInl`, `FirstOrder.Language.propInr`,
  `FirstOrder.Language.propInl_injective`, `FirstOrder.Language.propInr_injective`:
  disjoint-sum signature with a nullary marker proposition and canonical embeddings.
- `FirstOrder.Language.instFinitePropLangFunctions`,
  `FirstOrder.Language.instFinitePropLangRelations`,
  `FirstOrder.Language.instComputableLanguagePropLang`: finiteness and computability preservation
  for `propLang L₁ L₂`.
- `FirstOrder.Language.theoryInf`, `FirstOrder.Language.theoryInf_def`,
  `FirstOrder.Language.theoryInf_finite`, `FirstOrder.Language.theoryInf_isRE`:
  the infimum theory `theoryInf U V` and closure under finiteness and recursive enumerability.
- `FirstOrder.Language.piecewiseInterprets_theoryInf_left`,
  `FirstOrder.Language.piecewiseInterprets_theoryInf_right`,
  `FirstOrder.Language.theoryInf_piecewiseInterprets_of_piecewiseInterprets`:
  binary lower-bound and universal infimum properties under `Theory.PiecewiseInterprets`.

## References

* Fedor Pakhomov, Juvenal Murwanashyaka, Albert Visser, *There are no minimal essentially
  undecidable Theories*, arXiv:2207.08174 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.Language

open FirstOrder BoundedFormula


/-! ### 2. Disjoint Sum with Marker Proposition and Infimum -/

section DisjointSumAndInfimum

universe u₁ v₁ u₂ v₂ u₃ v₃ w

/-- Extended relation family adjoining a nullary marker `.marker` to the disjoint sum of `L₁` and
`L₂` relations. -/
inductive PropExtRel (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) :
    ℕ → Type (max v₁ v₂)
  | marker : PropExtRel L₁ L₂ 0
  | inl {n : ℕ} : L₁.Relations n → PropExtRel L₁ L₂ n
  | inr {n : ℕ} : L₂.Relations n → PropExtRel L₁ L₂ n

/-- Disjoint sum language adjoining a nullary marker proposition `propMarker` to `L₁ ⊕ L₂`. -/
@[expose] def propLang (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) :
    Language.{max u₁ u₂, max v₁ v₂} where
  Functions n := L₁.Functions n ⊕ L₂.Functions n
  Relations n := PropExtRel L₁ L₂ n

/-- Nullary marker proposition `P` in `propLang L₁ L₂`. -/
def propMarker (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) :
    (propLang L₁ L₂).Sentence :=
  BoundedFormula.rel PropExtRel.marker Fin.elim0

/-- Definitional formula for `propMarker`. -/
theorem propMarker_def (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) :
    propMarker L₁ L₂ = BoundedFormula.rel PropExtRel.marker Fin.elim0 := by
  rfl

/-- Canonical language embedding `L₁ →ᴸ propLang L₁ L₂`. -/
@[expose] def propInl {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} :
    L₁ →ᴸ propLang L₁ L₂ where
  onFunction {_} f := Sum.inl f
  onRelation {_} R := PropExtRel.inl R

@[simp] theorem propInl_onFunction {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {n : ℕ}
    (f : L₁.Functions n) : (propInl (L₁ := L₁) (L₂ := L₂)).onFunction f = Sum.inl f := rfl

@[simp] theorem propInl_onRelation {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {n : ℕ}
    (R : L₁.Relations n) :
    (propInl (L₁ := L₁) (L₂ := L₂)).onRelation R = PropExtRel.inl R := rfl

/-- Canonical language embedding `L₂ →ᴸ propLang L₁ L₂`. -/
@[expose] def propInr {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} :
    L₂ →ᴸ propLang L₁ L₂ where
  onFunction {_} f := Sum.inr f
  onRelation {_} R := PropExtRel.inr R

@[simp] theorem propInr_onFunction {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {n : ℕ}
    (f : L₂.Functions n) : (propInr (L₁ := L₁) (L₂ := L₂)).onFunction f = Sum.inr f := rfl

@[simp] theorem propInr_onRelation {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {n : ℕ}
    (R : L₂.Relations n) :
    (propInr (L₁ := L₁) (L₂ := L₂)).onRelation R = PropExtRel.inr R := rfl

/-- `propInl` is injective on function and relation symbols. -/
theorem propInl_injective (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) :
    (propInl (L₁ := L₁) (L₂ := L₂)).Injective :=
  ⟨fun {n} _ _ h ↦ Sum.inl.inj h, fun {n} _ _ h ↦ by cases h; rfl⟩

/-- `propInr` is injective on function and relation symbols. -/
theorem propInr_injective (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂}) :
    (propInr (L₁ := L₁) (L₂ := L₂)).Injective :=
  ⟨fun {n} _ _ h ↦ Sum.inr.inj h, fun {n} _ _ h ↦ by cases h; rfl⟩

/-- Finiteness of `(propLang L₁ L₂).Functions` when `L₁` and `L₂` have finite function
signatures. -/
instance instFinitePropLangFunctions (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂})
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₂.Functions n)] :
    Finite (Σ n, (propLang L₁ L₂).Functions n) :=
  Finite.of_equiv ((Σ n, L₁.Functions n) ⊕ (Σ n, L₂.Functions n))
    { toFun := Sum.elim (fun ⟨n, f⟩ ↦ ⟨n, .inl f⟩) (fun ⟨n, f⟩ ↦ ⟨n, .inr f⟩)
      invFun := fun ⟨n, f⟩ ↦ match f with | .inl f₁ => .inl ⟨n, f₁⟩ | .inr f₂ => .inr ⟨n, f₂⟩
      left_inv := fun | .inl _ => rfl | .inr _ => rfl
      right_inv := fun | ⟨_, .inl _⟩ => rfl | ⟨_, .inr _⟩ => rfl }

/-- Finiteness of `(propLang L₁ L₂).Relations` when `L₁` and `L₂` have finite relation
signatures. -/
instance instFinitePropLangRelations (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂})
    [Finite (Σ n, L₁.Relations n)] [Finite (Σ n, L₂.Relations n)] :
    Finite (Σ n, (propLang L₁ L₂).Relations n) :=
  Finite.of_equiv (Unit ⊕ (Σ n, L₁.Relations n) ⊕ (Σ n, L₂.Relations n))
    { toFun := Sum.elim (fun _ ↦ ⟨0, .marker⟩)
        (Sum.elim (fun ⟨n, R⟩ ↦ ⟨n, .inl R⟩) (fun ⟨n, R⟩ ↦ ⟨n, .inr R⟩))
      invFun := fun ⟨n, R⟩ ↦ match R with
        | .marker => .inl ()
        | .inl R₁ => .inr (.inl ⟨n, R₁⟩)
        | .inr R₂ => .inr (.inr ⟨n, R₂⟩)
      left_inv := fun | .inl () => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl
      right_inv := fun | ⟨_, .marker⟩ => rfl | ⟨_, .inl _⟩ => rfl | ⟨_, .inr _⟩ => rfl }

private lemma computablePred_comp_or' {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∨ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) || decide (q a)) = true)
    (Primrec.or.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_comp' {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a ↦ p (f a) := by
  classical
  exact (Computable.computablePred (p := fun a ↦ decide (p (f a)) = true)
    (hp.decide.comp hf)).of_eq fun _ ↦ by simp

private lemma computablePred_eq' {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a = g a := by
  classical
  exact Computable.computablePred (p := fun a ↦ f a = g a)
    ((Primrec.eq (α := β)).decide.to_comp.comp hf hg)

/-- `propLang L₁ L₂` is computable whenever `L₁` and `L₂` are computable languages. -/
instance instComputableLanguagePropLang (L₁ L₂ : Language.{0, 0})
    [ComputableLanguage L₁] [ComputableLanguage L₂] :
    ComputableLanguage (propLang L₁ L₂) where
  encodeFunc {n} f := match f with
    | .inl f₁ => 2 * ComputableLanguage.encodeFunc f₁
    | .inr f₂ => 2 * ComputableLanguage.encodeFunc f₂ + 1
  encodeFunc_injective {n} f g h := by
    rcases f with f | f <;> rcases g with g | g <;> dsimp only at h
    · exact congrArg Sum.inl (ComputableLanguage.encodeFunc_injective (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (ComputableLanguage.encodeFunc_injective (by omega))
  encodeRel {n} R := match R with
    | .marker => 0
    | .inl R₁ => 2 * ComputableLanguage.encodeRel R₁ + 1
    | .inr R₂ => 2 * ComputableLanguage.encodeRel R₂ + 2
  encodeRel_injective {n} R S h := by
    rcases R with _ | R | R <;> rcases S with _ | S | S <;> dsimp only at h
    · rfl
    · omega
    · omega
    · omega
    · exact congrArg PropExtRel.inl (ComputableLanguage.encodeRel_injective (by omega))
    · omega
    · omega
    · omega
    · exact congrArg PropExtRel.inr (ComputableLanguage.encodeRel_injective (by omega))
  computablePred_funcRange := by
    have hdiv : Computable fun p : ℕ × ℕ ↦ (p.1, p.2 / 2) :=
      Computable.fst.pair (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 2))
    have hmod :=
      Primrec.nat_mod.to_comp.comp (Computable.snd (α := ℕ) (β := ℕ)) (Computable.const 2)
    have hp := computablePred_comp_or'
      ((computablePred_eq' hmod (Computable.const 0)).and
        (computablePred_comp' (ComputableLanguage.computablePred_funcRange (L := L₁)) hdiv))
      ((computablePred_eq' hmod (Computable.const 1)).and
        (computablePred_comp' (ComputableLanguage.computablePred_funcRange (L := L₂)) hdiv))
    refine hp.of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
    · rintro (⟨_, f, hf⟩ | ⟨_, f, hf⟩)
      · exact ⟨.inl f, by dsimp; omega⟩
      · exact ⟨.inr f, by dsimp; omega⟩
    · rintro ⟨f | f, hf⟩ <;> dsimp at hf
      · exact .inl ⟨by omega, f, by omega⟩
      · exact .inr ⟨by omega, f, by omega⟩
  computablePred_relRange := by
    have hsub (k : ℕ) : Computable fun p : ℕ × ℕ ↦ (p.1, (p.2 - k) / 2) :=
      Computable.fst.pair (Primrec.nat_div.to_comp.comp
        (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const k)) (Computable.const 2))
    have hmod :=
      Primrec.nat_mod.to_comp.comp (Computable.snd (α := ℕ) (β := ℕ)) (Computable.const 2)
    have hlt0 : ComputablePred fun p : ℕ × ℕ ↦ 0 < p.2 :=
      Computable.computablePred (Primrec.nat_lt.decide.to_comp.comp
        (Computable.const 0) Computable.snd)
    have hp := computablePred_comp_or'
      ((computablePred_eq' Computable.fst (Computable.const 0)).and
        (computablePred_eq' Computable.snd (Computable.const 0)))
      (computablePred_comp_or'
        (hlt0.and ((computablePred_eq' hmod (Computable.const 1)).and
          (computablePred_comp' (ComputableLanguage.computablePred_relRange (L := L₁)) (hsub 1))))
        (hlt0.and ((computablePred_eq' hmod (Computable.const 0)).and
          (computablePred_comp' (ComputableLanguage.computablePred_relRange (L := L₂))
            (hsub 2)))))
    refine hp.of_eq fun ⟨n, c⟩ ↦ ⟨?_, ?_⟩
    · rintro (⟨rfl, rfl⟩ | ⟨_, _, R, hR⟩ | ⟨_, _, R, hR⟩)
      · exact ⟨.marker, rfl⟩
      · exact ⟨.inl R, by dsimp; omega⟩
      · exact ⟨.inr R, by dsimp; omega⟩
    · rintro ⟨R | R | R, hR⟩ <;> dsimp at hR
      · exact .inl ⟨rfl, hR.symm⟩
      · exact .inr (.inl ⟨by omega, by omega, R, by omega⟩)
      · exact .inr (.inr ⟨by omega, by omega, R, by omega⟩)

/-- Infimum theory `theoryInf U V` in `propLang L₁ L₂`: `{P ⟹ propInl(φ) | φ ∈ U} ∪ {∼P ⟹
propInr(ψ) | ψ ∈ V}`. -/
def theoryInf {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (U : L₁.Theory) (V : L₂.Theory) : (propLang L₁ L₂).Theory :=
  ((fun σ ↦ propMarker L₁ L₂ ⟹ propInl.onSentence σ) '' U) ∪
    ((fun σ ↦ ∼(propMarker L₁ L₂) ⟹ propInr.onSentence σ) '' V)

/-- Definitional formula for `theoryInf`. -/
theorem theoryInf_def {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (U : L₁.Theory) (V : L₂.Theory) :
    theoryInf U V = ((fun σ ↦ propMarker L₁ L₂ ⟹ propInl.onSentence σ) '' U) ∪
      ((fun σ ↦ ∼(propMarker L₁ L₂) ⟹ propInr.onSentence σ) '' V) := by
  rfl

/-- Membership characterization for `theoryInf`. -/
@[simp] theorem mem_theoryInf {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {U : L₁.Theory} {V : L₂.Theory} {σ : (propLang L₁ L₂).Sentence} :
    σ ∈ theoryInf U V ↔
      (∃ φ ∈ U, propMarker L₁ L₂ ⟹ propInl.onSentence φ = σ) ∨
        (∃ ψ ∈ V, ∼(propMarker L₁ L₂) ⟹ propInr.onSentence ψ = σ) :=
  Iff.rfl

/-- `theoryInf U V` is finite whenever `U` and `V` are finite. -/
theorem theoryInf_finite {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {U : L₁.Theory} {V : L₂.Theory} (hU : U.Finite) (hV : V.Finite) :
    (theoryInf U V).Finite :=
  (hU.image _).union (hV.image _)

private def propLHomTermCode (gf : ℕ → ℕ) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => funcCode body.unpair.1 (gf body.unpair.2.unpair.1)
      (Encodable.encode ((Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2).map fun x ↦
        if _ : x < c then propLHomTermCode gf x else 0))
  | _ => c
termination_by c

private lemma primrec_propLHomTermCode {gf : ℕ → ℕ} (hgf : Primrec gf) :
    Primrec (propLHomTermCode gf) := by
  have hlen : Primrec fun hist : List ℕ ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hmap := Primrec.list_map hl ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd).to₂
  have hfunc := primrec_funcCode.comp
    (((Primrec.fst.comp (Primrec.unpair.comp hbody)).pair
      (hgf.comp (Primrec.fst.comp (Primrec.unpair.comp hb2)))).pair (Primrec.encode.comp hmap))
  have hstep := Primrec.option_some.comp
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfunc hlen)
  refine (Primrec.nat_strong_rec (fun (_ : PUnit.{1}) ↦ propLHomTermCode gf)
    (hstep.comp Primrec.snd).to₂ fun _ c ↦ ?_).comp (Primrec.const PUnit.unit) Primrec.id
  conv_rhs => rw [propLHomTermCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ <;>
    simp only [zero_add, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, dite_eq_ite,
      Nat.reduceEqDiff]
  congr 2; exact List.map_congr_left fun x _ ↦ by by_cases hx : x < c <;> simp [hx]

private def propLHomFormulaCode (gf gr : ℕ → ℕ) (c : ℕ) : ℕ :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => c
  | 1 => equalCode (propLHomTermCode gf body.unpair.1) (propLHomTermCode gf body.unpair.2)
  | 2 => relCode body.unpair.1 (gr body.unpair.2.unpair.1)
      (Encodable.encode ((Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2).map
        (propLHomTermCode gf)))
  | 3 => impCode
      (if _ : body.unpair.1 < c then propLHomFormulaCode gf gr body.unpair.1 else 0)
      (if _ : body.unpair.2 < c then propLHomFormulaCode gf gr body.unpair.2 else 0)
  | 4 => allCode (if _ : body < c then propLHomFormulaCode gf gr body else 0)
  | _ => c
termination_by c

private lemma primrec_propLHomFormulaCode {gf gr : ℕ → ℕ}
    (hgf : Primrec gf) (hgr : Primrec gr) : Primrec (propLHomFormulaCode gf gr) := by
  have hlen : Primrec fun hist : List ℕ ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have ht := primrec_propLHomTermCode hgf
  have hmap := Primrec.list_map hl (ht.comp Primrec.snd).to₂
  have hstep := Primrec.option_some.comp
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      (primrec₂_equalCode.comp (ht.comp hb1) (ht.comp hb2))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (primrec_relCode.comp
        ((hb1.pair (hgr.comp (Primrec.fst.comp (Primrec.unpair.comp hb2)))).pair
          (Primrec.encode.comp hmap)))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (primrec₂_impCode.comp ((Primrec.list_getD 0).comp Primrec.id hb1)
        ((Primrec.list_getD 0).comp Primrec.id hb2))
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.id hbody)) hlen))))
  refine (Primrec.nat_strong_rec (fun (_ : PUnit.{1}) ↦ propLHomFormulaCode gf gr)
    (hstep.comp Primrec.snd).to₂ fun _ c ↦ ?_).comp (Primrec.const PUnit.unit) Primrec.id
  conv_rhs => rw [propLHomFormulaCode]
  simp only [List.length_map, List.length_range, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _
  · simp
  · simp
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, List.getD_eq_getElem?_getD, dite_eq_ite]
    refine congrArg₂ impCode ?_ ?_
    · by_cases h₁ : (Nat.unpair (Nat.unpair c).2).1 < c <;> simp [h₁]
    · by_cases h₂ : (Nat.unpair (Nat.unpair c).2).2 < c <;> simp [h₂]
  · simp only [Nat.reduceEqDiff, ↓reduceIte, List.getD_eq_getElem?_getD, dite_eq_ite, zero_add]
    refine congrArg allCode ?_
    by_cases h₁ : (Nat.unpair c).2 < c <;> simp [h₁]
  · simp

private lemma propLHomTermCode_encode {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁]
    [ComputableLanguage L₂] (φ : L₁ →ᴸ L₂) {gf : ℕ → ℕ}
    (hfunc : ∀ {n} (f : L₁.Functions n),
      gf (ComputableLanguage.encodeFunc f) = ComputableLanguage.encodeFunc (φ.onFunction f))
    {γ : Type*} [Encodable γ] (t : L₁.Term γ) :
    propLHomTermCode gf (encodeTerm t) = encodeTerm (φ.onTerm t) := by
  induction t with
  | var _ => rw [propLHomTermCode, encodeTerm_var, varCode_def, Nat.unpair_pair]; rfl
  | @func n f ts ih =>
    rw [propLHomTermCode, encodeTerm_func, funcCode_def, Nat.unpair_pair]
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, LHom.onTerm, encodeTerm_func,
      List.map_ofFn, hfunc]
    congr 2; refine congrArg List.ofFn (funext fun i ↦ ?_)
    have hlt : encodeTerm (ts i) < funcCode n (ComputableLanguage.encodeFunc f)
        (Encodable.encode (List.ofFn fun j ↦ encodeTerm (ts j))) :=
      lt_funcCode_of_mem (List.mem_ofFn.2 ⟨i, rfl⟩)
    simp only [funcCode_def] at hlt; simp [Function.comp_apply, hlt, ih i]

private lemma propLHomFormulaCode_encode {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁]
    [ComputableLanguage L₂] (φ : L₁ →ᴸ L₂) {gf gr : ℕ → ℕ}
    (hfunc : ∀ {n} (f : L₁.Functions n),
      gf (ComputableLanguage.encodeFunc f) = ComputableLanguage.encodeFunc (φ.onFunction f))
    (hrel : ∀ {n} (r : L₁.Relations n),
      gr (ComputableLanguage.encodeRel r) = ComputableLanguage.encodeRel (φ.onRelation r))
    {γ : Type*} [Encodable γ] {k : ℕ} (ψ : L₁.BoundedFormula γ k) :
    propLHomFormulaCode gf gr (encodeBoundedFormula ψ) =
      encodeBoundedFormula (φ.onBoundedFormula ψ) := by
  induction ψ with
  | falsum =>
    rw [propLHomFormulaCode, encodeBoundedFormula_falsum, falsumCode_def, Nat.unpair_pair]; rfl
  | equal t₁ t₂ =>
    rw [propLHomFormulaCode, encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair]
    simp only [Nat.unpair_pair, propLHomTermCode_encode φ hfunc]; rfl
  | rel R ts =>
    rw [propLHomFormulaCode, encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode, LHom.onBoundedFormula, List.map_ofFn,
      hrel]
    congr 2; exact congrArg List.ofFn (funext fun i ↦ propLHomTermCode_encode φ hfunc (ts i))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [propLHomFormulaCode, encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair]
    have h₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    simp only [impCode_def] at h₁ h₂
    simp only [Nat.unpair_pair, h₁, h₂, ↓reduceDIte, ih₁, ih₂]; rfl
  | all ψ ih =>
    rw [propLHomFormulaCode, encodeBoundedFormula_all, allCode_def, Nat.unpair_pair]
    have hlt := lt_allCode (encodeBoundedFormula ψ); simp only [allCode_def] at hlt
    simp only [hlt, ↓reduceDIte, ih]; rfl

private lemma isRE_image_sentence {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁]
    [ComputableLanguage L₂] {T : L₁.Theory} (hT : T.IsRE) (g : L₁.Sentence → L₂.Sentence)
    (fg : ℕ → ℕ) (hfg : Primrec fg)
    (heq : ∀ σ : L₁.Sentence, fg (encodeSentence σ) = encodeSentence (g σ)) :
    Theory.IsRE (L := L₂) (g '' T) := by
  rw [Theory.isRE_iff, rePred_iff_exists_primrec₂_bool] at hT
  obtain ⟨R, hR, hTR⟩ := hT
  have hu1 := Computable.fst.comp (Computable.unpair.comp (Computable.snd (α := ℕ) (β := ℕ)))
  have hu2 := Computable.snd.comp (Computable.unpair.comp (Computable.snd (α := ℕ) (β := ℕ)))
  have hp : ComputablePred fun p : ℕ × ℕ ↦
      R p.2.unpair.1 p.2.unpair.2 = true ∧ fg p.2.unpair.1 = p.1 :=
    (Computable.computablePred (hR.to_comp.comp hu1 hu2)).and
      (computablePred_eq' (hfg.to_comp.comp hu1) Computable.fst)
  refine (ComputablePred.rePred_exists
    (p := fun c w ↦ R w.unpair.1 w.unpair.2 = true ∧ fg w.unpair.1 = c) hp).of_eq fun c ↦ ?_
  rw [theoryCodes_iff]
  refine ⟨fun ⟨w, hr, hc⟩ ↦ ?_, fun ⟨_, ⟨σ, hσ, rfl⟩, hc⟩ ↦ ?_⟩
  · subst hc
    obtain ⟨σ, hσ, henc⟩ := (hTR w.unpair.1).mpr ⟨w.unpair.2, hr⟩
    exact ⟨g σ, ⟨σ, hσ, rfl⟩, by rw [← henc, heq]⟩
  · subst hc
    obtain ⟨w, hw⟩ := (hTR (encodeSentence σ)).mp ⟨σ, hσ, rfl⟩
    exact ⟨Nat.pair (encodeSentence σ) w, by simpa using hw, by simp [heq]⟩

/-- `theoryInf U V` is recursively enumerable whenever `U` and `V` are recursively enumerable. -/
theorem theoryInf_isRE {L₁ L₂ : Language.{0, 0}} [ComputableLanguage L₁] [ComputableLanguage L₂]
    {U : L₁.Theory} {V : L₂.Theory} (hU : U.IsRE) (hV : V.IsRE) :
    (theoryInf U V).IsRE := by
  let inlF := propLHomFormulaCode (fun f ↦ 2 * f) (fun r ↦ 2 * r + 1)
  let inrF := propLHomFormulaCode (fun f ↦ 2 * f + 1) (fun r ↦ 2 * r + 2)
  have hinlP : Primrec inlF := primrec_propLHomFormulaCode
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
  have hinrP : Primrec inrF := primrec_propLHomFormulaCode
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
    (Primrec.succ.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)))
  let mCode := encodeSentence (propMarker L₁ L₂)
  refine Theory.IsRE.union
    (isRE_image_sentence (L₁ := L₁) (L₂ := propLang L₁ L₂) hU _ (fun d ↦ impCode mCode (inlF d))
      (primrec₂_impCode.comp (Primrec.const mCode) hinlP) fun σ ↦ ?_)
    (isRE_image_sentence (L₁ := L₂) (L₂ := propLang L₁ L₂) hV _
      (fun d ↦ impCode (negCode mCode) (inrF d))
      (primrec₂_impCode.comp (Primrec.const (negCode mCode)) hinrP) fun σ ↦ ?_)
  · simp only [mCode, inlF, encodeSentence_def, encodeFormula_def, LHom.onSentence,
      encodeBoundedFormula_imp]
    rw [propLHomFormulaCode_encode (L₂ := propLang L₁ L₂) (gf := fun f ↦ 2 * f)
      (gr := fun r ↦ 2 * r + 1) propInl (fun {_} _ ↦ rfl) (fun {_} _ ↦ rfl)]; rfl
  · simp only [mCode, inrF, encodeSentence_def, encodeFormula_def, LHom.onSentence,
      encodeBoundedFormula_imp, encodeBoundedFormula_not]
    rw [propLHomFormulaCode_encode (L₂ := propLang L₁ L₂) (gf := fun f ↦ 2 * f + 1)
      (gr := fun r ↦ 2 * r + 2) propInr (fun {_} _ ↦ rfl) (fun {_} _ ↦ rfl)]; rfl

private def sideInterp (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂})
    (L : Language.{u₃, v₃})
    (fromF : ∀ {m}, L₁.Functions m ⊕ L₂.Functions m → Option (L.Functions m))
    (fromR : ∀ {m}, PropExtRel L₁ L₂ m → Option (L.Relations m)) (markerVal : Bool) :
    L.PiecewiseInterpretation (propLang L₁ L₂) where
  numPieces := 1
  dim _ := 1
  paramDim := 1
  paramFormula := ⊤
  domFormula _ := ⊤
  eqFormula _ _ := Term.var (.inl (.inr (.inl 0))) =' Term.var (.inl (.inr (.inr 0)))
  funFormula f _ _ := match fromF f with
    | some f₀ => Term.func f₀ (fun i ↦ Term.var (.inl (.inr (.inl ⟨i, 0⟩)))) ='
        Term.var (.inl (.inr (.inr 0)))
    | none => Term.var (.inl (.inr (.inr 0))) =' Term.var (.inl (.inl 0))
  relFormula {m} R _ := match m, R with
    | _, .marker => if markerVal then ⊤ else ⊥
    | _, .inl R₁ => match fromR (.inl R₁) with
      | some R₀ => Relations.boundedFormula R₀ (fun i ↦ Term.var (.inl (.inr ⟨i, 0⟩)))
      | none => ⊥
    | _, .inr R₂ => match fromR (.inr R₂) with
      | some R₀ => Relations.boundedFormula R₀ (fun i ↦ Term.var (.inl (.inr ⟨i, 0⟩)))
      | none => ⊥

@[instance_reducible]
private def sidePropStruct (L₁ : Language.{u₁, v₁}) (L₂ : Language.{u₂, v₂})
    {L : Language.{u₃, v₃}} (M : Type w) [L.Structure M] (a₀ : M)
    (fromF : ∀ {m}, L₁.Functions m ⊕ L₂.Functions m → Option (L.Functions m))
    (fromR : ∀ {m}, PropExtRel L₁ L₂ m → Option (L.Relations m)) (markerVal : Bool) :
    (propLang L₁ L₂).Structure M where
  funMap f xs := match fromF f with | some f₀ => Structure.funMap f₀ xs | none => a₀
  RelMap {m} R xs := match m, R with
    | _, .marker => markerVal = true
    | _, .inl R₁ => match fromR (.inl R₁) with | some R₀ => Structure.RelMap R₀ xs | none => False
    | _, .inr R₂ => match fromR (.inr R₂) with | some R₀ => Structure.RelMap R₀ xs | none => False

private lemma sidePropStruct_interpretsAt {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L : Language.{u₃, v₃}} (M : Type w) [L.Structure M]
    (fromF : ∀ {m}, L₁.Functions m ⊕ L₂.Functions m → Option (L.Functions m))
    (fromR : ∀ {m}, PropExtRel L₁ L₂ m → Option (L.Relations m)) (markerVal : Bool)
    (w : Fin 1 → M) :
    let _ : (propLang L₁ L₂).Structure M := sidePropStruct L₁ L₂ M (w 0) fromF fromR markerVal
    (sideInterp L₁ L₂ L fromF fromR markerVal).InterpretsAt M M w
      (fun x ↦ x.2 ⟨0, Nat.zero_lt_one⟩) := by
  let _ : (propLang L₁ L₂).Structure M := sidePropStruct L₁ L₂ M (w 0) fromF fromR markerVal
  refine ⟨fun b ↦ ⟨⟨⟨0, Nat.zero_lt_one⟩, fun _ ↦ b⟩,
      (PiecewiseInterpretation.mem_domSet_iff _).mpr (by dsimp [sideInterp]; simp), rfl⟩,
    fun _ _ ↦ by dsimp [sideInterp]; simp [realize_bdEqual, Term.realize_var],
    fun {m} f zs y _ _ ↦ ?_, fun {m} R zs _ ↦ ?_⟩
  · dsimp only [sideInterp, Structure.funMap, sidePropStruct]
    cases fromF f with
    | none => simp [realize_bdEqual, Term.realize_var, eq_comm]
    | some _ => simp [realize_bdEqual, Term.realize_var, eq_comm]; rfl
  · cases R with
    | marker =>
      dsimp only [sideInterp, Structure.RelMap, sidePropStruct]; cases markerVal <;> simp
    | inl R₁ =>
      dsimp only [sideInterp, Structure.RelMap, sidePropStruct]
      cases fromR (.inl R₁) <;> simp; rfl
    | inr R₂ =>
      dsimp only [sideInterp, Structure.RelMap, sidePropStruct]
      cases fromR (.inr R₂) <;> simp; rfl

private lemma piecewiseInterprets_theoryInf_side {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L : Language.{u₃, v₃}} (T : L.Theory) (U : L₁.Theory) (V : L₂.Theory)
    (fromF : ∀ {m}, L₁.Functions m ⊕ L₂.Functions m → Option (L.Functions m))
    (fromR : ∀ {m}, PropExtRel L₁ L₂ m → Option (L.Relations m)) (markerVal : Bool)
    (hSat : ∀ (M : Type (max u₃ v₃)) [Nonempty M] [L.Structure M] [M ⊨ T] (a₀ : M),
      let _ := sidePropStruct L₁ L₂ M a₀ fromF fromR markerVal
      M ⊨ theoryInf U V) :
    T.PiecewiseInterprets (theoryInf U V) := by
  let I := sideInterp L₁ L₂ L fromF fromR markerVal
  refine ⟨I, fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_,
    fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_⟩
  · have hV : I.ValidIn M := ⟨⟨fun _ ↦ Classical.arbitrary M, by simp [I, sideInterp]⟩,
      fun (w : Fin 1 → M) _ ↦
        @PiecewiseInterpretation.InterpretsAt.validAt L (propLang L₁ L₂) M I M _
        (sidePropStruct L₁ L₂ M (w 0) fromF fromR markerVal) _ w
        (fun x ↦ x.2 ⟨0, Nat.zero_lt_one⟩) (sidePropStruct_interpretsAt M fromF fromR markerVal w)⟩
    exact (I.models_validityTheory_iff M |>.mpr hV).realize_of_mem σ hσ
  · rw [PiecewiseInterpretation.translateSentence_def,
      PiecewiseInterpretation.realize_forallParam_iff]
    intro (w : Fin 1 → M) _
    let _ := sidePropStruct L₁ L₂ M (w 0) fromF fromR markerVal
    exact (I.realize_translateSentenceBody_iff
      (sidePropStruct_interpretsAt M fromF fromR markerVal w) σ).mpr
      ((hSat M (w 0)).realize_of_mem σ hσ)

/-- Every theory `U` piecewise-interprets `theoryInf U V`. -/
theorem piecewiseInterprets_theoryInf_left {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (U : L₁.Theory) (V : L₂.Theory) : U.PiecewiseInterprets (theoryInf U V) := by
  refine piecewiseInterprets_theoryInf_side U U V
    (fun | .inl f₁ => some f₁ | .inr _ => none)
    (fun | .inl R₁ => some R₁ | _ => none) true fun M _ _ _ a₀ ↦ ?_
  let _ : (propLang L₁ L₂).Structure M := sidePropStruct L₁ L₂ M a₀
    (fun | .inl f₁ => some f₁ | .inr _ => none) (fun | .inl R₁ => some R₁ | _ => none) true
  have _ : (propInl (L₁ := L₁) (L₂ := L₂)).IsExpansionOn M := ⟨fun {_} _ _ ↦ rfl, fun {_} _ _ ↦ rfl⟩
  refine (Theory.model_iff _).mpr ?_
  rintro _ (⟨σ, hσ, rfl⟩ | ⟨_, _, rfl⟩)
  · rw [Sentence.realize_imp, LHom.realize_onSentence]
    exact fun _ ↦ Theory.realize_sentence_of_mem U hσ
  · rw [Sentence.realize_imp, Sentence.realize_not]
    exact fun h ↦ absurd (show (true : Bool) = true from rfl) h

/-- Every theory `V` piecewise-interprets `theoryInf U V`. -/
theorem piecewiseInterprets_theoryInf_right {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (U : L₁.Theory) (V : L₂.Theory) : V.PiecewiseInterprets (theoryInf U V) := by
  refine piecewiseInterprets_theoryInf_side V U V
    (fun | .inr f₂ => some f₂ | .inl _ => none)
    (fun | .inr R₂ => some R₂ | _ => none) false fun M _ _ _ a₀ ↦ ?_
  let _ : (propLang L₁ L₂).Structure M := sidePropStruct L₁ L₂ M a₀
    (fun | .inr f₂ => some f₂ | .inl _ => none) (fun | .inr R₂ => some R₂ | _ => none) false
  have _ : (propInr (L₁ := L₁) (L₂ := L₂)).IsExpansionOn M := ⟨fun {_} _ _ ↦ rfl, fun {_} _ _ ↦ rfl⟩
  refine (Theory.model_iff _).mpr ?_
  rintro _ (⟨_, _, rfl⟩ | ⟨σ, hσ, rfl⟩)
  · rw [Sentence.realize_imp]; intro h
    change false = true at h; cases h
  · rw [Sentence.realize_imp, LHom.realize_onSentence]
    exact fun _ ↦ Theory.realize_sentence_of_mem V hσ

private def liftMarker {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} (γ : Type*) :
    (propLang L₁ L₂).BoundedFormula γ 0 :=
  relabelFree Empty.elim (propMarker L₁ L₂)

private lemma realize_liftMarker_iff {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {N : Type w} [(propLang L₁ L₂).Structure N] {γ : Type*} (v : γ → N) :
    (liftMarker (L₁ := L₁) (L₂ := L₂) γ).Realize v default ↔ N ⊨ propMarker L₁ L₂ := by
  rw [liftMarker, realize_relabelFree]
  exact iff_of_eq (congrArg (fun u ↦ BoundedFormula.Realize (propMarker L₁ L₂) u default)
    (funext fun x ↦ x.elim))

private noncomputable def branchFormula {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {γ : Type*} (P Q : Prop)
    (F : P → (propLang L₁ L₂).BoundedFormula γ 0)
    (G : Q → (propLang L₁ L₂).BoundedFormula γ 0) :
    (propLang L₁ L₂).BoundedFormula γ 0 :=
  let _ := Classical.propDecidable
  (if h : P then liftMarker γ ⊓ F h else ⊥) ⊔
    (if h : Q then ∼(liftMarker γ) ⊓ G h else ⊥)

private lemma realize_branchFormula {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {γ : Type*} {N : Type w} [(propLang L₁ L₂).Structure N] {P Q : Prop}
    {F : P → (propLang L₁ L₂).BoundedFormula γ 0} {G : Q → (propLang L₁ L₂).BoundedFormula γ 0}
    (v : γ → N) :
    (branchFormula P Q F G).Realize v default ↔
      ((N ⊨ propMarker L₁ L₂ ∧ ∃ h : P, (F h).Realize v default) ∨
        (¬ N ⊨ propMarker L₁ L₂ ∧ ∃ h : Q, (G h).Realize v default)) := by
  classical
  dsimp only [branchFormula]; rw [realize_sup]
  have hf (R : Prop) (B : (propLang L₁ L₂).BoundedFormula γ 0)
      (H : R → (propLang L₁ L₂).BoundedFormula γ 0) :
      (let _ := Classical.propDecidable; if h : R then B ⊓ H h else ⊥).Realize v default ↔
        B.Realize v default ∧ ∃ h : R, (H h).Realize v default := by
    by_cases hR : R
    · have heq : (let _ := Classical.propDecidable; if h : R then B ⊓ H h else ⊥) = B ⊓ H hR := by
        convert dite_eq_left hR
      rw [heq, realize_inf]; exact ⟨fun ⟨hb, hh⟩ ↦ ⟨hb, hR, hh⟩, fun ⟨hb, _, hh⟩ ↦ ⟨hb, hh⟩⟩
    · have heq : (let _ := Classical.propDecidable; if h : R then B ⊓ H h else ⊥) = ⊥ := by
        convert dite_eq_right hR
      rw [heq]; simp [hR]
  rw [hf P (liftMarker γ) F, hf Q (∼(liftMarker γ)) G, realize_not, realize_liftMarker_iff]

private def infDim {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
    (I₁ : L₁.PiecewiseInterpretation L₃) (I₂ : L₂.PiecewiseInterpretation L₃)
    (r : Fin (I₁.numPieces + I₂.numPieces)) : ℕ :=
  Sum.elim I₁.dim I₂.dim (finSumFinEquiv.symm r)

private lemma infDim_inl {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
    {I₁ : L₁.PiecewiseInterpretation L₃} {I₂ : L₂.PiecewiseInterpretation L₃}
    {r : Fin (I₁.numPieces + I₂.numPieces)} {p : Fin I₁.numPieces}
    (h : finSumFinEquiv.symm r = .inl p) :
    I₁.dim p = infDim I₁ I₂ r := by dsimp [infDim]; rw [h]; rfl

private lemma infDim_inr {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
    {I₁ : L₁.PiecewiseInterpretation L₃} {I₂ : L₂.PiecewiseInterpretation L₃}
    {r : Fin (I₁.numPieces + I₂.numPieces)} {q : Fin I₂.numPieces}
    (h : finSumFinEquiv.symm r = .inr q) :
    I₂.dim q = infDim I₁ I₂ r := by dsimp [infDim]; rw [h]; rfl

private noncomputable def infInterp {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L₃ : Language.{u₃, v₃}} (I₁ : L₁.PiecewiseInterpretation L₃)
    (I₂ : L₂.PiecewiseInterpretation L₃) : (propLang L₁ L₂).PiecewiseInterpretation L₃ where
  numPieces := I₁.numPieces + I₂.numPieces
  dim := infDim I₁ I₂
  paramDim := max I₁.paramDim I₂.paramDim
  paramFormula := branchFormula True True
    (fun _ ↦ relabelFree (Fin.castLE (le_max_left _ _)) (propInl.onBoundedFormula I₁.paramFormula))
    (fun _ ↦ relabelFree (Fin.castLE (le_max_right _ _)) (propInr.onBoundedFormula I₂.paramFormula))
  domFormula r :=
    let e := finSumFinEquiv (m := I₁.numPieces) (n := I₂.numPieces) |>.symm
    branchFormula (∃ p, e r = .inl p) (∃ q, e r = .inr q)
      (fun h ↦ relabelFree (Sum.map (Fin.castLE (le_max_left _ _))
          (Fin.cast (infDim_inl (Classical.choose_spec h))))
        (propInl.onBoundedFormula (I₁.domFormula (Classical.choose h))))
      (fun h ↦ relabelFree (Sum.map (Fin.castLE (le_max_right _ _))
          (Fin.cast (infDim_inr (Classical.choose_spec h))))
        (propInr.onBoundedFormula (I₂.domFormula (Classical.choose h))))
  eqFormula r₁ r₂ :=
    let e := finSumFinEquiv (m := I₁.numPieces) (n := I₂.numPieces) |>.symm
    branchFormula ((∃ p₁, e r₁ = .inl p₁) ∧ ∃ p₂, e r₂ = .inl p₂)
      ((∃ q₁, e r₁ = .inr q₁) ∧ ∃ q₂, e r₂ = .inr q₂)
      (fun h ↦ relabelFree (Sum.map (Fin.castLE (le_max_left _ _))
          (Sum.map (Fin.cast (infDim_inl (Classical.choose_spec h.1)))
            (Fin.cast (infDim_inl (Classical.choose_spec h.2)))))
        (propInl.onBoundedFormula (I₁.eqFormula (Classical.choose h.1) (Classical.choose h.2))))
      (fun h ↦ relabelFree (Sum.map (Fin.castLE (le_max_right _ _))
          (Sum.map (Fin.cast (infDim_inr (Classical.choose_spec h.1)))
            (Fin.cast (infDim_inr (Classical.choose_spec h.2)))))
        (propInr.onBoundedFormula (I₂.eqFormula (Classical.choose h.1) (Classical.choose h.2))))
  funFormula f rs rOut :=
    let e := finSumFinEquiv (m := I₁.numPieces) (n := I₂.numPieces) |>.symm
    branchFormula ((∀ i, ∃ p, e (rs i) = .inl p) ∧ ∃ q, e rOut = .inl q)
      ((∀ i, ∃ p, e (rs i) = .inr p) ∧ ∃ q, e rOut = .inr q)
      (fun h ↦ relabelFree (Sum.map (Fin.castLE (le_max_left _ _)) (Sum.map
          (fun ⟨i, j⟩ ↦ ⟨i, Fin.cast (infDim_inl (Classical.choose_spec (h.1 i))) j⟩)
          (Fin.cast (infDim_inl (Classical.choose_spec h.2)))))
        (propInl.onBoundedFormula
          (I₁.funFormula f (fun i ↦ Classical.choose (h.1 i)) (Classical.choose h.2))))
      (fun h ↦ relabelFree (Sum.map (Fin.castLE (le_max_right _ _)) (Sum.map
          (fun ⟨i, j⟩ ↦ ⟨i, Fin.cast (infDim_inr (Classical.choose_spec (h.1 i))) j⟩)
          (Fin.cast (infDim_inr (Classical.choose_spec h.2)))))
        (propInr.onBoundedFormula
          (I₂.funFormula f (fun i ↦ Classical.choose (h.1 i)) (Classical.choose h.2))))
  relFormula R rs :=
    let e := finSumFinEquiv (m := I₁.numPieces) (n := I₂.numPieces) |>.symm
    branchFormula (∀ i, ∃ p, e (rs i) = .inl p) (∀ i, ∃ p, e (rs i) = .inr p)
      (fun h ↦ relabelFree (Sum.map (Fin.castLE (le_max_left _ _))
          (fun ⟨i, j⟩ ↦ ⟨i, Fin.cast (infDim_inl (Classical.choose_spec (h i))) j⟩))
        (propInl.onBoundedFormula (I₁.relFormula R fun i ↦ Classical.choose (h i))))
      (fun h ↦ relabelFree (Sum.map (Fin.castLE (le_max_right _ _))
          (fun ⟨i, j⟩ ↦ ⟨i, Fin.cast (infDim_inr (Classical.choose_spec (h i))) j⟩))
        (propInr.onBoundedFormula (I₂.relFormula R fun i ↦ Classical.choose (h i))))

private lemma pieceTuple_ext {L L' : Language} {M : Type w} {I : L.PiecewiseInterpretation L'}
    {x y : I.PieceTuple M} (hp : x.1 = y.1)
    (hx : ∀ j : Fin (I.dim x.1), x.2 j = y.2 (Fin.cast (congrArg I.dim hp) j)) : x = y := by
  rcases x with ⟨px, vx⟩; rcases y with ⟨py, vy⟩
  dsimp only at hp hx; subst hp
  exact congrArg (Sigma.mk px) (funext hx)

private lemma infInterp_side_validAt_and_body {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L : Language} {L₃ : Language.{u₃, v₃}} {T : L.Theory} {W : L₃.Theory}
    {I : L.PiecewiseInterpretation L₃} {J : (propLang L₁ L₂).PiecewiseInterpretation L₃}
    (hI : T.PiecewiseInterpretsVia W I) (N : Type w) [Nonempty N]
    [(propLang L₁ L₂).Structure N] [L.Structure N] [N ⊨ T]
    (w : Fin J.paramDim → N) (wS : Fin I.paramDim → N) (hwS : I.paramFormula.Realize wS default)
    (toPiece : Fin I.numPieces → Fin J.numPieces) (htp : Function.Injective toPiece)
    (hdim : ∀ p, I.dim p = J.dim (toPiece p))
    (hdom : ∀ x : J.PieceTuple N, x ∈ J.domSet N w ↔ ∃ p, ∃ hp : toPiece p = x.1,
      (⟨p, fun j ↦ x.2 (Fin.cast ((hdim p).trans (congrArg J.dim hp)) j)⟩ : I.PieceTuple N) ∈
        I.domSet N wS)
    (heq : ∀ p₁ p₂ (a₁ a₂ : J.PieceTuple N) (hp₁ : toPiece p₁ = a₁.1) (hp₂ : toPiece p₂ = a₂.1),
      (J.eqFormula a₁.1 a₂.1).Realize (Sum.elim w (Sum.elim a₁.2 a₂.2)) default ↔
        (I.eqFormula p₁ p₂).Realize (Sum.elim wS (Sum.elim
          (fun j ↦ a₁.2 (Fin.cast ((hdim p₁).trans (congrArg J.dim hp₁)) j))
          (fun j ↦ a₂.2 (Fin.cast ((hdim p₂).trans (congrArg J.dim hp₂)) j)))) default)
    (hfun : ∀ {m} (f : L₃.Functions m) (ps : Fin m → Fin I.numPieces) (q : Fin I.numPieces)
      (zs : Fin m → J.PieceTuple N) (y : J.PieceTuple N)
      (hp : ∀ i, toPiece (ps i) = (zs i).1) (hq : toPiece q = y.1),
      (J.funFormula f (fun i ↦ (zs i).1) y.1).Realize
          (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y.2)) default ↔
        (I.funFormula f ps q).Realize (Sum.elim wS (Sum.elim
          (fun a ↦ (zs a.1).2 (Fin.cast ((hdim (ps a.1)).trans (congrArg J.dim (hp a.1))) a.2))
          (fun j ↦ y.2 (Fin.cast ((hdim q).trans (congrArg J.dim hq)) j)))) default)
    (hrel : ∀ {m} (R : L₃.Relations m) (ps : Fin m → Fin I.numPieces)
      (zs : Fin m → J.PieceTuple N) (hp : ∀ i, toPiece (ps i) = (zs i).1),
      (J.relFormula R (fun i ↦ (zs i).1)).Realize
          (Sum.elim w (fun a ↦ (zs a.1).2 a.2)) default ↔
        (I.relFormula R ps).Realize (Sum.elim wS
          (fun a ↦ (zs a.1).2 (Fin.cast ((hdim (ps a.1)).trans (congrArg J.dim (hp a.1))) a.2)))
          default) :
    J.ValidAt N w ∧ ∀ σ ∈ W, (J.translateSentenceBody σ).Realize w default := by
  classical
  have hVI := hI.validIn_of_models N
  let hVA := hVI.validAt hwS
  let Q := I.InterpretedQuotient N wS hVA.equivalence
  let _ : L₃.Structure Q := hVA.quotientStructure
  have _ : Nonempty Q := let ⟨x, hx⟩ := hVA.nonempty; ⟨I.quotientMk _ ⟨x, hx⟩⟩
  have hQW := hI.models_quotient N hVI hwS
  have hIS := hVA.interpretsAt_quotient
  let π : J.PieceTuple N → Q := fun x ↦
    if h : ∃ p, toPiece p = x.1 then
      let p := Classical.choose h
      hVA.proj ⟨p, fun j ↦ x.2 (Fin.cast ((hdim p).trans (congrArg J.dim (Classical.choose_spec h)))
        j)⟩
    else Classical.arbitrary Q
  have hπ_eq : ∀ (p : Fin I.numPieces) (x : J.PieceTuple N) (hp : toPiece p = x.1),
      π x = hVA.proj ⟨p, fun j ↦ x.2 (Fin.cast ((hdim p).trans (congrArg J.dim hp)) j)⟩ := by
    intro p x hp
    have hex : ∃ p', toPiece p' = x.1 := ⟨p, hp⟩
    dsimp only [π]; rw [dite_eq_left hex]
    exact congrArg hVA.proj (pieceTuple_ext
      (htp ((Classical.choose_spec hex).trans hp.symm)) fun j ↦ congrArg x.2 (Fin.ext rfl))
  have hAt : J.InterpretsAt N Q w π := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b; obtain ⟨⟨p, y⟩, hy, rfl⟩ := hIS.surjOn_dom b
      let x : J.PieceTuple N := ⟨toPiece p, fun j ↦ y (Fin.cast (hdim p).symm j)⟩
      have hx_eq : (⟨p, fun j ↦ x.2 (Fin.cast (hdim p) j)⟩ : I.PieceTuple N) = ⟨p, y⟩ :=
        pieceTuple_ext rfl fun j ↦ congrArg y (Fin.ext rfl)
      exact ⟨x, (hdom x).mpr ⟨p, rfl, hx_eq ▸ hy⟩, by rw [hπ_eq p x rfl, hx_eq]⟩
    · intro a₁ a₂ ha₁ ha₂
      obtain ⟨p₁, hp₁, ha₁'⟩ := (hdom a₁).mp ha₁; obtain ⟨p₂, hp₂, ha₂'⟩ := (hdom a₂).mp ha₂
      rw [heq p₁ p₂ a₁ a₂ hp₁ hp₂, hπ_eq p₁ a₁ hp₁, hπ_eq p₂ a₂ hp₂]
      exact hIS.eqFormula_iff ha₁' ha₂'
    · intro m f zs y hzs hy
      choose p hp hzd using fun i ↦ (hdom (zs i)).mp (hzs i)
      obtain ⟨q, hq, hyd⟩ := (hdom y).mp hy
      rw [hfun f p q zs y hp hq,
        show π ∘ zs = fun i ↦ hVA.proj ⟨p i, _⟩ from funext fun i ↦ hπ_eq (p i) (zs i) (hp i),
        hπ_eq q y hq]
      exact hIS.funFormula_iff f _ _ hzd hyd
    · intro m R zs hzs
      choose p hp hzd using fun i ↦ (hdom (zs i)).mp (hzs i)
      rw [hrel R p zs hp,
        show π ∘ zs = fun i ↦ hVA.proj ⟨p i, _⟩ from funext fun i ↦ hπ_eq (p i) (zs i) (hp i)]
      exact hIS.relFormula_iff R _ hzd
  exact ⟨hAt.validAt, fun σ hσ ↦ (J.realize_translateSentenceBody_iff hAt σ).mpr
    (hQW.realize_of_mem σ hσ)⟩

private lemma infInterp_branch_side {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L : Language} {L₃ : Language.{u₃, v₃}} {T : L.Theory} {W : L₃.Theory}
    {I₁ : L₁.PiecewiseInterpretation L₃} {I₂ : L₂.PiecewiseInterpretation L₃}
    {I : L.PiecewiseInterpretation L₃} (hI : T.PiecewiseInterpretsVia W I)
    (N : Type w) [Nonempty N] [(propLang L₁ L₂).Structure N] [L.Structure N] [N ⊨ T]
    (w : Fin (infInterp I₁ I₂).paramDim → N)
    (tag : Fin I.numPieces → Fin I₁.numPieces ⊕ Fin I₂.numPieces)
    (htag_inj : Function.Injective tag)
    (kBound : Fin I.paramDim → Fin (max I₁.paramDim I₂.paramDim))
    (hdim : ∀ p, I.dim p = infDim I₁ I₂ (finSumFinEquiv (tag p)))
    (P_dom : Fin (I₁.numPieces + I₂.numPieces) → Prop)
    (F_dom : ∀ r (_h : P_dom r), (propLang L₁ L₂).BoundedFormula
      (Fin (max I₁.paramDim I₂.paramDim) ⊕ Fin (infDim I₁ I₂ r)) 0)
    (P_eq : Fin (I₁.numPieces + I₂.numPieces) → Fin (I₁.numPieces + I₂.numPieces) → Prop)
    (F_eq : ∀ r₁ r₂ (_h : P_eq r₁ r₂), (propLang L₁ L₂).BoundedFormula
      (Fin (max I₁.paramDim I₂.paramDim) ⊕ (Fin (infDim I₁ I₂ r₁) ⊕ Fin (infDim I₁ I₂ r₂))) 0)
    (P_fun : ∀ {m}, (Fin m → Fin (I₁.numPieces + I₂.numPieces)) →
      Fin (I₁.numPieces + I₂.numPieces) → Prop)
    (F_fun : ∀ {m} (_f : L₃.Functions m) (rs : Fin m → Fin (I₁.numPieces + I₂.numPieces))
      (rOut : Fin (I₁.numPieces + I₂.numPieces)) (_h : P_fun rs rOut),
      (propLang L₁ L₂).BoundedFormula (Fin (max I₁.paramDim I₂.paramDim) ⊕
        ((Σ i : Fin m, Fin (infDim I₁ I₂ (rs i))) ⊕ Fin (infDim I₁ I₂ rOut))) 0)
    (P_rel : ∀ {m}, (Fin m → Fin (I₁.numPieces + I₂.numPieces)) → Prop)
    (F_rel : ∀ {m} (_R : L₃.Relations m) (rs : Fin m → Fin (I₁.numPieces + I₂.numPieces))
      (_h : P_rel rs), (propLang L₁ L₂).BoundedFormula
        (Fin (max I₁.paramDim I₂.paramDim) ⊕ (Σ i : Fin m, Fin (infDim I₁ I₂ (rs i)))) 0)
    (hpar : I.paramFormula.Realize (w ∘ kBound) default)
    (hdom_b : ∀ r (x : Fin (infDim I₁ I₂ r) → N),
      ((infInterp I₁ I₂).domFormula r).Realize (Sum.elim w x) default ↔
        ∃ h : P_dom r, (F_dom r h).Realize (Sum.elim w x) default)
    (hdom_p : ∀ r, P_dom r ↔ ∃ p, finSumFinEquiv (tag p) = r)
    (hdom_f : ∀ r p (hp : finSumFinEquiv (tag p) = r) (h : P_dom r)
      (x : Fin (infDim I₁ I₂ r) → N),
      (F_dom r h).Realize (Sum.elim w x) default ↔
        (I.domFormula p).Realize (Sum.elim (w ∘ kBound)
          fun j ↦ x (Fin.cast ((hdim p).trans (congrArg (infDim I₁ I₂) hp)) j)) default)
    (heq_b : ∀ {r₁ r₂} (v : Fin (max I₁.paramDim I₂.paramDim) ⊕
        (Fin (infDim I₁ I₂ r₁) ⊕ Fin (infDim I₁ I₂ r₂)) → N) (h : P_eq r₁ r₂),
      ((infInterp I₁ I₂).eqFormula r₁ r₂).Realize v default ↔ (F_eq r₁ r₂ h).Realize v default)
    (heq_p : ∀ p₁ p₂ {r₁ r₂} (_ : finSumFinEquiv (tag p₁) = r₁)
      (_ : finSumFinEquiv (tag p₂) = r₂), P_eq r₁ r₂)
    (heq_f : ∀ {p₁ p₂} {a₁ a₂ : (infInterp I₁ I₂).PieceTuple N}
      (hp₁ : finSumFinEquiv (tag p₁) = a₁.1) (hp₂ : finSumFinEquiv (tag p₂) = a₂.1)
      (h : P_eq a₁.1 a₂.1),
      (F_eq a₁.1 a₂.1 h).Realize (Sum.elim w (Sum.elim a₁.2 a₂.2)) default ↔
        (I.eqFormula p₁ p₂).Realize (Sum.elim (w ∘ kBound) (Sum.elim
          (fun j ↦ a₁.2 (Fin.cast ((hdim p₁).trans (congrArg (infDim I₁ I₂) hp₁)) j))
          (fun j ↦ a₂.2 (Fin.cast ((hdim p₂).trans (congrArg (infDim I₁ I₂) hp₂)) j)))) default)
    (hfun_b : ∀ {m} (f : L₃.Functions m) {rs rOut}
      (v : Fin (max I₁.paramDim I₂.paramDim) ⊕
        ((Σ i : Fin m, Fin (infDim I₁ I₂ (rs i))) ⊕ Fin (infDim I₁ I₂ rOut)) → N)
      (h : P_fun rs rOut),
      ((infInterp I₁ I₂).funFormula f rs rOut).Realize v default ↔
        (F_fun f rs rOut h).Realize v default)
    (hfun_p : ∀ {m} (ps : Fin m → Fin I.numPieces) (q : Fin I.numPieces) {rs rOut}
      (_ : ∀ i, finSumFinEquiv (tag (ps i)) = rs i) (_ : finSumFinEquiv (tag q) = rOut),
      P_fun rs rOut)
    (hfun_f : ∀ {m} (f : L₃.Functions m) (ps : Fin m → Fin I.numPieces) (q : Fin I.numPieces)
      (zs : Fin m → (infInterp I₁ I₂).PieceTuple N) (y : (infInterp I₁ I₂).PieceTuple N)
      (hp : ∀ i, finSumFinEquiv (tag (ps i)) = (zs i).1) (hq : finSumFinEquiv (tag q) = y.1)
      (h : P_fun (fun i ↦ (zs i).1) y.1),
      (F_fun f (fun i ↦ (zs i).1) y.1 h).Realize
          (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y.2)) default ↔
        (I.funFormula f ps q).Realize (Sum.elim (w ∘ kBound) (Sum.elim
          (fun a ↦ (zs a.1).2 (Fin.cast ((hdim (ps a.1)).trans
            (congrArg (infDim I₁ I₂) (hp a.1))) a.2))
          (fun j ↦ y.2 (Fin.cast ((hdim q).trans (congrArg (infDim I₁ I₂) hq)) j)))) default)
    (hrel_b : ∀ {m} (R : L₃.Relations m) {rs}
      (v : Fin (max I₁.paramDim I₂.paramDim) ⊕
        (Σ i : Fin m, Fin (infDim I₁ I₂ (rs i))) → N) (h : P_rel rs),
      ((infInterp I₁ I₂).relFormula R rs).Realize v default ↔ (F_rel R rs h).Realize v default)
    (hrel_p : ∀ {m} (ps : Fin m → Fin I.numPieces) {rs}
      (_ : ∀ i, finSumFinEquiv (tag (ps i)) = rs i), P_rel rs)
    (hrel_f : ∀ {m} (R : L₃.Relations m) (ps : Fin m → Fin I.numPieces)
      (zs : Fin m → (infInterp I₁ I₂).PieceTuple N)
      (hp : ∀ i, finSumFinEquiv (tag (ps i)) = (zs i).1)
      (h : P_rel (fun i ↦ (zs i).1)),
      (F_rel R (fun i ↦ (zs i).1) h).Realize (Sum.elim w (fun a ↦ (zs a.1).2 a.2)) default ↔
        (I.relFormula R ps).Realize (Sum.elim (w ∘ kBound)
          (fun a ↦ (zs a.1).2 (Fin.cast ((hdim (ps a.1)).trans
            (congrArg (infDim I₁ I₂) (hp a.1))) a.2))) default) :
    (infInterp I₁ I₂).ValidAt N w ∧
      ∀ σ ∈ W, ((infInterp I₁ I₂).translateSentenceBody σ).Realize w default := by
  refine infInterp_side_validAt_and_body hI N w (w ∘ kBound) hpar
    (fun p ↦ finSumFinEquiv (tag p)) (fun _ _ h ↦ htag_inj (finSumFinEquiv.injective h)) hdim
    ?_ ?_ ?_ ?_
  · rintro ⟨r, x⟩; rw [PiecewiseInterpretation.mem_domSet_iff, hdom_b r x]
    refine ⟨fun ⟨h, hf⟩ ↦ ?_, fun ⟨p, hp, hI'⟩ ↦ ?_⟩
    · obtain ⟨p, hp⟩ := (hdom_p r).mp h
      refine ⟨p, hp, (PiecewiseInterpretation.mem_domSet_iff _).mpr ?_⟩
      exact (congrArg (fun u ↦ (I.domFormula p).Realize u default) (by ext (_ | _) <;> rfl)).mp
        ((hdom_f r p hp h x).mp hf)
    · have h := (hdom_p r).mpr ⟨p, hp⟩
      refine ⟨h, (hdom_f r p hp h x).mpr ?_⟩
      rw [PiecewiseInterpretation.mem_domSet_iff] at hI'
      exact (congrArg (fun u ↦ (I.domFormula p).Realize u default) (by ext (_ | _) <;> rfl)).mpr hI'
  · intro p₁ p₂ a₁ a₂ hp₁ hp₂
    have h := heq_p p₁ p₂ hp₁ hp₂
    exact (heq_b _ h).trans ((heq_f hp₁ hp₂ h).trans
      (iff_of_eq (congrArg (fun u ↦ (I.eqFormula p₁ p₂).Realize u default)
        (by ext (_ | (_ | _)) <;> rfl))))
  · intro m f ps q zs y hp hq
    have h := hfun_p ps q hp hq
    exact (hfun_b f _ h).trans ((hfun_f f ps q zs y hp hq h).trans
      (iff_of_eq (congrArg (fun u ↦ (I.funFormula f ps q).Realize u default)
        (by ext (_ | (⟨_, _⟩ | _)) <;> rfl))))
  · intro m R ps zs hp
    have h := hrel_p ps hp
    exact (hrel_b R _ h).trans ((hrel_f R ps zs hp h).trans
      (iff_of_eq (congrArg (fun u ↦ (I.relFormula R ps).Realize u default)
        (by ext (_ | ⟨_, _⟩) <;> rfl))))

private lemma realize_relabelFree_fun_congr {L₁ L₂ L₃ : Language} {N : Type w} [L₂.Structure N]
    {γ : Type*} (I : L₁.PiecewiseInterpretation L₃) (gHom : L₁ →ᴸ L₂) {m : ℕ}
    (f : L₃.Functions m) {ps₁ ps₂ : Fin m → Fin I.numPieces} {q₁ q₂ : Fin I.numPieces}
    (hps : ps₁ = ps₂) (hq : q₁ = q₂)
    (g₁ : Fin I.paramDim ⊕ ((Σ i : Fin m, Fin (I.dim (ps₁ i))) ⊕ Fin (I.dim q₁)) → γ)
    (g₂ : Fin I.paramDim ⊕ ((Σ i : Fin m, Fin (I.dim (ps₂ i))) ⊕ Fin (I.dim q₂)) → γ)
    (v : γ → N)
    (hgs : ∀ k, g₁ (.inl k) = g₂ (.inl k))
    (hga : ∀ i j, g₁ (.inr (.inl ⟨i, j⟩)) = g₂ (.inr (.inl ⟨i, Fin.cast (by rw [hps]) j⟩)))
    (hgq : ∀ j, g₁ (.inr (.inr j)) = g₂ (.inr (.inr (Fin.cast (by rw [hq]) j)))) :
    (relabelFree g₁ (gHom.onBoundedFormula (I.funFormula f ps₁ q₁))).Realize v default ↔
      (relabelFree g₂ (gHom.onBoundedFormula (I.funFormula f ps₂ q₂))).Realize v default := by
  subst hps hq
  rw [realize_relabelFree, realize_relabelFree]
  refine iff_of_eq (congrArg (fun u ↦ (gHom.onBoundedFormula (I.funFormula f ps₁ q₁)).Realize
    (v ∘ u) default) (funext fun x ↦ ?_))
  rcases x with k | (⟨i, j⟩ | j)
  · exact hgs k
  · exact hga i j
  · exact hgq j

private lemma realize_relabelFree_rel_congr {L₁ L₂ L₃ : Language} {N : Type w} [L₂.Structure N]
    {γ : Type*} (I : L₁.PiecewiseInterpretation L₃) (gHom : L₁ →ᴸ L₂) {m : ℕ}
    (R : L₃.Relations m) {ps₁ ps₂ : Fin m → Fin I.numPieces} (hps : ps₁ = ps₂)
    (g₁ : Fin I.paramDim ⊕ (Σ i : Fin m, Fin (I.dim (ps₁ i))) → γ)
    (g₂ : Fin I.paramDim ⊕ (Σ i : Fin m, Fin (I.dim (ps₂ i))) → γ)
    (v : γ → N)
    (hgs : ∀ k, g₁ (.inl k) = g₂ (.inl k))
    (hga : ∀ i j, g₁ (.inr ⟨i, j⟩) = g₂ (.inr ⟨i, Fin.cast (by rw [hps]) j⟩)) :
    (relabelFree g₁ (gHom.onBoundedFormula (I.relFormula R ps₁))).Realize v default ↔
      (relabelFree g₂ (gHom.onBoundedFormula (I.relFormula R ps₂))).Realize v default := by
  subst hps
  rw [realize_relabelFree, realize_relabelFree]
  refine iff_of_eq (congrArg (fun u ↦ (gHom.onBoundedFormula (I.relFormula R ps₁)).Realize
    (v ∘ u) default) (funext fun x ↦ ?_))
  rcases x with k | ⟨i, j⟩
  · exact hgs k
  · exact hga i j

private lemma infInterp_validAt_and_body_branch {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L : Language} {L₃ : Language.{u₃, v₃}} {T : L.Theory} {W : L₃.Theory}
    {I₁ : L₁.PiecewiseInterpretation L₃} {I₂ : L₂.PiecewiseInterpretation L₃}
    {I : L.PiecewiseInterpretation L₃} (hI : T.PiecewiseInterpretsVia W I)
    (N : Type w) [Nonempty N] [(propLang L₁ L₂).Structure N] [L.Structure N] [N ⊨ T]
    (w : Fin (infInterp I₁ I₂).paramDim → N)
    (hw : (infInterp I₁ I₂).paramFormula.Realize w default)
    (tag : Fin I.numPieces → Fin I₁.numPieces ⊕ Fin I₂.numPieces)
    (htag_inj : Function.Injective tag)
    (kBound : Fin I.paramDim → Fin (max I₁.paramDim I₂.paramDim))
    (gHom : L →ᴸ propLang L₁ L₂) [gHom.IsExpansionOn N]
    (hdim : ∀ p, I.dim p = infDim I₁ I₂ (finSumFinEquiv (tag p)))
    (P₁ : Fin (I₁.numPieces + I₂.numPieces) → Prop)
    (F₁ : ∀ r (_h : P₁ r), (propLang L₁ L₂).BoundedFormula
      (Fin (max I₁.paramDim I₂.paramDim) ⊕ Fin (infDim I₁ I₂ r)) 0)
    (P₂ : Fin (I₁.numPieces + I₂.numPieces) → Fin (I₁.numPieces + I₂.numPieces) → Prop)
    (F₂ : ∀ r₁ r₂ (_h : P₂ r₁ r₂), (propLang L₁ L₂).BoundedFormula
      (Fin (max I₁.paramDim I₂.paramDim) ⊕ (Fin (infDim I₁ I₂ r₁) ⊕ Fin (infDim I₁ I₂ r₂))) 0)
    (P₃ : ∀ {m}, (Fin m → Fin (I₁.numPieces + I₂.numPieces)) →
      Fin (I₁.numPieces + I₂.numPieces) → Prop)
    (F₃ : ∀ {m} (_f : L₃.Functions m) (rs : Fin m → Fin (I₁.numPieces + I₂.numPieces))
      (rOut : Fin (I₁.numPieces + I₂.numPieces)) (_h : P₃ rs rOut),
      (propLang L₁ L₂).BoundedFormula (Fin (max I₁.paramDim I₂.paramDim) ⊕
        ((Σ i : Fin m, Fin (infDim I₁ I₂ (rs i))) ⊕ Fin (infDim I₁ I₂ rOut))) 0)
    (P₄ : ∀ {m}, (Fin m → Fin (I₁.numPieces + I₂.numPieces)) → Prop)
    (F₄ : ∀ {m} (_R : L₃.Relations m) (rs : Fin m → Fin (I₁.numPieces + I₂.numPieces))
      (_h : P₄ rs), (propLang L₁ L₂).BoundedFormula
        (Fin (max I₁.paramDim I₂.paramDim) ⊕ (Σ i : Fin m, Fin (infDim I₁ I₂ (rs i)))) 0)
    (hpar : (infInterp I₁ I₂).paramFormula.Realize w default →
      (relabelFree kBound (gHom.onBoundedFormula I.paramFormula)).Realize w default)
    (hdom_b : ∀ r (x : Fin (infDim I₁ I₂ r) → N),
      ((infInterp I₁ I₂).domFormula r).Realize (Sum.elim w x) default ↔
        ∃ h : P₁ r, (F₁ r h).Realize (Sum.elim w x) default)
    (hdom_p : ∀ r, P₁ r ↔ ∃ p, finSumFinEquiv (tag p) = r)
    (hdom_f : ∀ r p (hp : finSumFinEquiv (tag p) = r) (h : P₁ r)
      (x : Fin (infDim I₁ I₂ r) → N),
      (F₁ r h).Realize (Sum.elim w x) default ↔
        (relabelFree (Sum.map kBound (Fin.cast ((hdim p).trans (congrArg (infDim I₁ I₂) hp))))
          (gHom.onBoundedFormula (I.domFormula p))).Realize (Sum.elim w x) default)
    (heq_b : ∀ {r₁ r₂} (v : Fin (max I₁.paramDim I₂.paramDim) ⊕
        (Fin (infDim I₁ I₂ r₁) ⊕ Fin (infDim I₁ I₂ r₂)) → N) (h : P₂ r₁ r₂),
      ((infInterp I₁ I₂).eqFormula r₁ r₂).Realize v default ↔ (F₂ r₁ r₂ h).Realize v default)
    (heq_p : ∀ p₁ p₂ {r₁ r₂} (_ : finSumFinEquiv (tag p₁) = r₁)
      (_ : finSumFinEquiv (tag p₂) = r₂), P₂ r₁ r₂)
    (heq_f : ∀ {p₁ p₂} {a₁ a₂ : (infInterp I₁ I₂).PieceTuple N}
      (hp₁ : finSumFinEquiv (tag p₁) = a₁.1) (hp₂ : finSumFinEquiv (tag p₂) = a₂.1)
      (h : P₂ a₁.1 a₂.1),
      (F₂ a₁.1 a₂.1 h).Realize (Sum.elim w (Sum.elim a₁.2 a₂.2)) default ↔
        (relabelFree (Sum.map kBound (Sum.map
          (Fin.cast ((hdim p₁).trans (congrArg (infDim I₁ I₂) hp₁)))
          (Fin.cast ((hdim p₂).trans (congrArg (infDim I₁ I₂) hp₂)))))
          (gHom.onBoundedFormula (I.eqFormula p₁ p₂))).Realize
            (Sum.elim w (Sum.elim a₁.2 a₂.2)) default)
    (hfun_b : ∀ {m} (f : L₃.Functions m) {rs rOut}
      (v : Fin (max I₁.paramDim I₂.paramDim) ⊕
        ((Σ i : Fin m, Fin (infDim I₁ I₂ (rs i))) ⊕ Fin (infDim I₁ I₂ rOut)) → N)
      (h : P₃ rs rOut),
      ((infInterp I₁ I₂).funFormula f rs rOut).Realize v default ↔
        (F₃ f rs rOut h).Realize v default)
    (hfun_p : ∀ {m} (ps : Fin m → Fin I.numPieces) (q : Fin I.numPieces) {rs rOut}
      (_ : ∀ i, finSumFinEquiv (tag (ps i)) = rs i) (_ : finSumFinEquiv (tag q) = rOut),
      P₃ rs rOut)
    (hfun_f : ∀ {m} (f : L₃.Functions m) (ps : Fin m → Fin I.numPieces) (q : Fin I.numPieces)
      (zs : Fin m → (infInterp I₁ I₂).PieceTuple N) (y : (infInterp I₁ I₂).PieceTuple N)
      (hp : ∀ i, finSumFinEquiv (tag (ps i)) = (zs i).1) (hq : finSumFinEquiv (tag q) = y.1)
      (h : P₃ (fun i ↦ (zs i).1) y.1),
      (F₃ f (fun i ↦ (zs i).1) y.1 h).Realize
          (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y.2)) default ↔
        (relabelFree (Sum.map kBound (Sum.map
          (fun x : Σ i : Fin m, Fin (I.dim (ps i)) ↦
            (⟨x.1, Fin.cast ((hdim (ps x.1)).trans
              (congrArg (infDim I₁ I₂) (hp x.1))) x.2⟩ :
              Σ i : Fin m, Fin (infDim I₁ I₂ (zs i).1)))
          (Fin.cast ((hdim q).trans (congrArg (infDim I₁ I₂) hq)))))
          (gHom.onBoundedFormula (I.funFormula f ps q))).Realize
            (Sum.elim w (Sum.elim (fun a ↦ (zs a.1).2 a.2) y.2)) default)
    (hrel_b : ∀ {m} (R : L₃.Relations m) {rs}
      (v : Fin (max I₁.paramDim I₂.paramDim) ⊕
        (Σ i : Fin m, Fin (infDim I₁ I₂ (rs i))) → N) (h : P₄ rs),
      ((infInterp I₁ I₂).relFormula R rs).Realize v default ↔ (F₄ R rs h).Realize v default)
    (hrel_p : ∀ {m} (ps : Fin m → Fin I.numPieces) {rs}
      (_ : ∀ i, finSumFinEquiv (tag (ps i)) = rs i), P₄ rs)
    (hrel_f : ∀ {m} (R : L₃.Relations m) (ps : Fin m → Fin I.numPieces)
      (zs : Fin m → (infInterp I₁ I₂).PieceTuple N)
      (hp : ∀ i, finSumFinEquiv (tag (ps i)) = (zs i).1)
      (h : P₄ (fun i ↦ (zs i).1)),
      (F₄ R (fun i ↦ (zs i).1) h).Realize (Sum.elim w (fun a ↦ (zs a.1).2 a.2)) default ↔
        (relabelFree (Sum.map kBound
          (fun x : Σ i : Fin m, Fin (I.dim (ps i)) ↦
            (⟨x.1, Fin.cast ((hdim (ps x.1)).trans
              (congrArg (infDim I₁ I₂) (hp x.1))) x.2⟩ :
              Σ i : Fin m, Fin (infDim I₁ I₂ (zs i).1))))
          (gHom.onBoundedFormula (I.relFormula R ps))).Realize
            (Sum.elim w (fun a ↦ (zs a.1).2 a.2)) default) :
    (infInterp I₁ I₂).ValidAt N w ∧
      ∀ σ ∈ W, ((infInterp I₁ I₂).translateSentenceBody σ).Realize w default := by
  let _ := gHom
  refine infInterp_branch_side hI N w tag htag_inj kBound hdim P₁ F₁ P₂ F₂ P₃ F₃ P₄ F₄
    ?_ hdom_b hdom_p ?_ heq_b heq_p ?_ hfun_b hfun_p ?_ hrel_b hrel_p ?_
  · have h' := (realize_relabelFree kBound (gHom.onBoundedFormula I.paramFormula) w).mp (hpar hw)
    rwa [LHom.realize_onBoundedFormula] at h'
  · intro r p hp h x
    refine (hdom_f r p hp h x).trans ?_; rw [realize_relabelFree, LHom.realize_onBoundedFormula]
    exact iff_of_eq (congrArg (fun u ↦ (I.domFormula p).Realize u default) (by ext (_ | _) <;> rfl))
  · intro p₁ p₂ a₁ a₂ hp₁ hp₂ h
    refine (heq_f hp₁ hp₂ h).trans ?_; rw [realize_relabelFree, LHom.realize_onBoundedFormula]
    exact iff_of_eq (congrArg (fun u ↦ (I.eqFormula p₁ p₂).Realize u default)
      (by ext (_ | (_ | _)) <;> rfl))
  · intro m f ps q zs y hp hq h
    refine (hfun_f f ps q zs y hp hq h).trans ?_
    rw [realize_relabelFree, LHom.realize_onBoundedFormula]
    exact iff_of_eq (congrArg (fun u ↦ (I.funFormula f ps q).Realize u default)
      (by ext (_ | (⟨_, _⟩ | _)) <;> rfl))
  · intro m R ps zs hp h
    refine (hrel_f R ps zs hp h).trans ?_; rw [realize_relabelFree, LHom.realize_onBoundedFormula]
    exact iff_of_eq (congrArg (fun u ↦ (I.relFormula R ps).Realize u default)
      (by ext (_ | ⟨_, _⟩) <;> rfl))

private lemma infInterp_validAt_and_body {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L₃ : Language.{u₃, v₃}} {U : L₁.Theory} {V : L₂.Theory} {W : L₃.Theory}
    {I₁ : L₁.PiecewiseInterpretation L₃} {I₂ : L₂.PiecewiseInterpretation L₃}
    (h₁ : U.PiecewiseInterpretsVia W I₁) (h₂ : V.PiecewiseInterpretsVia W I₂)
    (N : Type w) [Nonempty N] [(propLang L₁ L₂).Structure N] [N ⊨ theoryInf U V]
    {w : Fin (infInterp I₁ I₂).paramDim → N}
    (hw : (infInterp I₁ I₂).paramFormula.Realize w default) :
    (infInterp I₁ I₂).ValidAt N w ∧
      ∀ σ ∈ W, ((infInterp I₁ I₂).translateSentenceBody σ).Realize w default := by
  let e := finSumFinEquiv (m := I₁.numPieces) (n := I₂.numPieces)
  let wMax : Fin (max I₁.paramDim I₂.paramDim) → N := w
  by_cases hM : N ⊨ propMarker L₁ L₂
  · let _ : L₁.Structure N := (propInl (L₁ := L₁) (L₂ := L₂)).reduct N
    have _ : (propInl (L₁ := L₁) (L₂ := L₂)).IsExpansionOn N :=
      (propInl (L₁ := L₁) (L₂ := L₂)).isExpansionOn_reduct N
    have _ : N ⊨ U := (Theory.model_iff U).mpr fun σ hσ ↦ by
      have hm := Theory.realize_sentence_of_mem (theoryInf U V)
        (Set.mem_union_left _ ⟨σ, hσ, rfl⟩) (M := N)
      rw [Sentence.realize_imp, LHom.realize_onSentence] at hm; exact hm hM
    refine infInterp_validAt_and_body_branch h₁ N w hw Sum.inl (fun _ _ ↦ Sum.inl.inj)
      (Fin.castLE (le_max_left _ _)) propInl (fun p ↦ infDim_inl (e.symm_apply_apply (.inl p)))
      (fun r ↦ ∃ p, e.symm r = .inl p)
      (fun r h ↦ relabelFree (Sum.map (Fin.castLE (le_max_left _ _))
          (Fin.cast (infDim_inl (Classical.choose_spec h))))
        (propInl.onBoundedFormula (I₁.domFormula (Classical.choose h))))
      (fun r₁ r₂ ↦ (∃ p₁, e.symm r₁ = .inl p₁) ∧ ∃ p₂, e.symm r₂ = .inl p₂)
      (fun r₁ r₂ h ↦ relabelFree (Sum.map (Fin.castLE (le_max_left _ _))
          (Sum.map (Fin.cast (infDim_inl (Classical.choose_spec h.1)))
            (Fin.cast (infDim_inl (Classical.choose_spec h.2)))))
        (propInl.onBoundedFormula (I₁.eqFormula (Classical.choose h.1) (Classical.choose h.2))))
      (fun rs rOut ↦ (∀ i, ∃ p, e.symm (rs i) = .inl p) ∧ ∃ q, e.symm rOut = .inl q)
      (fun f rs rOut h ↦ relabelFree (Sum.map (Fin.castLE (le_max_left _ _)) (Sum.map
          (fun x : Σ i : Fin _, Fin (I₁.dim (Classical.choose (h.1 i))) ↦
            ⟨x.1, Fin.cast (infDim_inl (Classical.choose_spec (h.1 x.1))) x.2⟩)
          (Fin.cast (infDim_inl (Classical.choose_spec h.2)))))
        (propInl.onBoundedFormula
          (I₁.funFormula f (fun i ↦ Classical.choose (h.1 i)) (Classical.choose h.2))))
      (fun rs ↦ ∀ i, ∃ p, e.symm (rs i) = .inl p)
      (fun R rs h ↦ relabelFree (Sum.map (Fin.castLE (le_max_left _ _))
          (fun x : Σ i : Fin _, Fin (I₁.dim (Classical.choose (h i))) ↦
            ⟨x.1, Fin.cast (infDim_inl (Classical.choose_spec (h x.1))) x.2⟩))
        (propInl.onBoundedFormula (I₁.relFormula R fun i ↦ Classical.choose (h i))))
      (fun hw' ↦ by
        change (branchFormula True True _ _).Realize wMax default at hw'
        rw [realize_branchFormula] at hw'
        exact hw'.elim (fun ⟨_, _, h1⟩ ↦ h1) fun ⟨hnot, _⟩ ↦ False.elim (hnot hM))
      (fun r x ↦ by
        dsimp only [infInterp]; rw [realize_branchFormula]
        exact ⟨fun h' ↦ h'.elim (fun ⟨_, h⟩ ↦ h) (fun ⟨hnot, _⟩ ↦ False.elim (hnot hM)),
          fun h ↦ Or.inl ⟨hM, h⟩⟩)
      (fun r ↦ exists_congr fun p ↦ (e.symm_apply_eq.trans eq_comm))
      (fun r p hp h x ↦ by
        have hp' : Classical.choose h = p :=
          Sum.inl.inj ((Classical.choose_spec h).symm.trans (e.symm_apply_eq.mpr hp.symm))
        subst hp'; rfl)
      (fun {r₁ r₂} v h ↦ by
        dsimp only [infInterp]; rw [realize_branchFormula]
        exact ⟨fun h' ↦ h'.elim (fun ⟨_, _, h1⟩ ↦ h1) (fun ⟨hnot, _⟩ ↦ False.elim (hnot hM)),
          fun h1 ↦ Or.inl ⟨hM, h, h1⟩⟩)
      (fun p₁ p₂ {r₁ r₂} hp₁ hp₂ ↦ ⟨⟨p₁, hp₁ ▸ e.symm_apply_apply _⟩,
        ⟨p₂, hp₂ ▸ e.symm_apply_apply _⟩⟩)
      (fun {p₁ p₂ a₁ a₂} hp₁ hp₂ h ↦ by
        have h1 : Classical.choose h.1 = p₁ :=
          Sum.inl.inj ((Classical.choose_spec h.1).symm.trans (hp₁ ▸ e.symm_apply_apply _))
        have h2 : Classical.choose h.2 = p₂ :=
          Sum.inl.inj ((Classical.choose_spec h.2).symm.trans (hp₂ ▸ e.symm_apply_apply _))
        subst h1 h2; rfl)
      (fun {m} f {rs rOut} v h ↦ by
        dsimp only [infInterp]; rw [realize_branchFormula]
        exact ⟨fun h' ↦ h'.elim (fun ⟨_, _, h1⟩ ↦ h1) (fun ⟨hnot, _⟩ ↦ False.elim (hnot hM)),
          fun h1 ↦ Or.inl ⟨hM, h, h1⟩⟩)
      (fun {m} ps q {rs rOut} hp hq ↦ ⟨fun i ↦ ⟨ps i, hp i ▸ e.symm_apply_apply _⟩,
        ⟨q, hq ▸ e.symm_apply_apply _⟩⟩)
      (fun {m} f ps q zs y hp hq h ↦ by
        have h1 : (fun i ↦ Classical.choose (h.1 i)) = ps := funext fun i ↦
          Sum.inl.inj ((Classical.choose_spec (h.1 i)).symm.trans
            (e.symm_apply_eq.mpr (hp i).symm))
        have h2 : Classical.choose h.2 = q :=
          Sum.inl.inj ((Classical.choose_spec h.2).symm.trans (e.symm_apply_eq.mpr hq.symm))
        exact realize_relabelFree_fun_congr I₁ propInl f h1 h2 _ _ _
          (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl))
      (fun {m} R {rs} v h ↦ by
        dsimp only [infInterp]; rw [realize_branchFormula]
        exact ⟨fun h' ↦ h'.elim (fun ⟨_, _, h1⟩ ↦ h1) (fun ⟨hnot, _⟩ ↦ False.elim (hnot hM)),
          fun h1 ↦ Or.inl ⟨hM, h, h1⟩⟩)
      (fun {m} ps {rs} hp i ↦ ⟨ps i, hp i ▸ e.symm_apply_apply _⟩)
      (fun {m} R ps zs hp h ↦ by
        have h1 : (fun i ↦ Classical.choose (h i)) = ps := funext fun i ↦
          Sum.inl.inj ((Classical.choose_spec (h i)).symm.trans (e.symm_apply_eq.mpr (hp i).symm))
        exact realize_relabelFree_rel_congr I₁ propInl R h1 _ _ _ (fun _ ↦ rfl) (fun _ _ ↦ rfl))
  · let _ : L₂.Structure N := (propInr (L₁ := L₁) (L₂ := L₂)).reduct N
    have _ : (propInr (L₁ := L₁) (L₂ := L₂)).IsExpansionOn N :=
      (propInr (L₁ := L₁) (L₂ := L₂)).isExpansionOn_reduct N
    have _ : N ⊨ V := (Theory.model_iff V).mpr fun σ hσ ↦ by
      have hm := Theory.realize_sentence_of_mem (theoryInf U V)
        (Set.mem_union_right _ ⟨σ, hσ, rfl⟩) (M := N)
      rw [Sentence.realize_imp, Sentence.realize_not, LHom.realize_onSentence] at hm; exact hm hM
    refine infInterp_validAt_and_body_branch h₂ N w hw Sum.inr (fun _ _ ↦ Sum.inr.inj)
      (Fin.castLE (le_max_right _ _)) propInr (fun q ↦ infDim_inr (e.symm_apply_apply (.inr q)))
      (fun r ↦ ∃ q, e.symm r = .inr q)
      (fun r h ↦ relabelFree (Sum.map (Fin.castLE (le_max_right _ _))
          (Fin.cast (infDim_inr (Classical.choose_spec h))))
        (propInr.onBoundedFormula (I₂.domFormula (Classical.choose h))))
      (fun r₁ r₂ ↦ (∃ q₁, e.symm r₁ = .inr q₁) ∧ ∃ q₂, e.symm r₂ = .inr q₂)
      (fun r₁ r₂ h ↦ relabelFree (Sum.map (Fin.castLE (le_max_right _ _))
          (Sum.map (Fin.cast (infDim_inr (Classical.choose_spec h.1)))
            (Fin.cast (infDim_inr (Classical.choose_spec h.2)))))
        (propInr.onBoundedFormula (I₂.eqFormula (Classical.choose h.1) (Classical.choose h.2))))
      (fun rs rOut ↦ (∀ i, ∃ q, e.symm (rs i) = .inr q) ∧ ∃ q, e.symm rOut = .inr q)
      (fun f rs rOut h ↦ relabelFree (Sum.map (Fin.castLE (le_max_right _ _)) (Sum.map
          (fun x : Σ i : Fin _, Fin (I₂.dim (Classical.choose (h.1 i))) ↦
            ⟨x.1, Fin.cast (infDim_inr (Classical.choose_spec (h.1 x.1))) x.2⟩)
          (Fin.cast (infDim_inr (Classical.choose_spec h.2)))))
        (propInr.onBoundedFormula
          (I₂.funFormula f (fun i ↦ Classical.choose (h.1 i)) (Classical.choose h.2))))
      (fun rs ↦ ∀ i, ∃ q, e.symm (rs i) = .inr q)
      (fun R rs h ↦ relabelFree (Sum.map (Fin.castLE (le_max_right _ _))
          (fun x : Σ i : Fin _, Fin (I₂.dim (Classical.choose (h i))) ↦
            ⟨x.1, Fin.cast (infDim_inr (Classical.choose_spec (h x.1))) x.2⟩))
        (propInr.onBoundedFormula (I₂.relFormula R fun i ↦ Classical.choose (h i))))
      (fun hw' ↦ by
        change (branchFormula True True _ _).Realize wMax default at hw'
        rw [realize_branchFormula] at hw'
        exact hw'.elim (fun ⟨hm, _⟩ ↦ False.elim (hM hm)) fun ⟨_, _, h2'⟩ ↦ h2')
      (fun r x ↦ by
        dsimp only [infInterp]; rw [realize_branchFormula]
        exact ⟨fun h' ↦ h'.elim (fun ⟨hm, _⟩ ↦ False.elim (hM hm)) (fun ⟨_, h⟩ ↦ h),
          fun h ↦ Or.inr ⟨hM, h⟩⟩)
      (fun r ↦ exists_congr fun q ↦ (e.symm_apply_eq.trans eq_comm))
      (fun r q hq h x ↦ by
        have hq' : Classical.choose h = q :=
          Sum.inr.inj ((Classical.choose_spec h).symm.trans (e.symm_apply_eq.mpr hq.symm))
        subst hq'; rfl)
      (fun {r₁ r₂} v h ↦ by
        dsimp only [infInterp]; rw [realize_branchFormula]
        exact ⟨fun h' ↦ h'.elim (fun ⟨hm, _⟩ ↦ False.elim (hM hm)) (fun ⟨_, _, h1⟩ ↦ h1),
          fun h1 ↦ Or.inr ⟨hM, h, h1⟩⟩)
      (fun q₁ q₂ {r₁ r₂} hq₁ hq₂ ↦ ⟨⟨q₁, hq₁ ▸ e.symm_apply_apply _⟩,
        ⟨q₂, hq₂ ▸ e.symm_apply_apply _⟩⟩)
      (fun {q₁ q₂ a₁ a₂} hq₁ hq₂ h ↦ by
        have h1 : Classical.choose h.1 = q₁ :=
          Sum.inr.inj ((Classical.choose_spec h.1).symm.trans (hq₁ ▸ e.symm_apply_apply _))
        have h2 : Classical.choose h.2 = q₂ :=
          Sum.inr.inj ((Classical.choose_spec h.2).symm.trans (hq₂ ▸ e.symm_apply_apply _))
        subst h1 h2; rfl)
      (fun {m} f {rs rOut} v h ↦ by
        dsimp only [infInterp]; rw [realize_branchFormula]
        exact ⟨fun h' ↦ h'.elim (fun ⟨hm, _⟩ ↦ False.elim (hM hm)) (fun ⟨_, _, h1⟩ ↦ h1),
          fun h1 ↦ Or.inr ⟨hM, h, h1⟩⟩)
      (fun {m} ps q {rs rOut} hp hq ↦ ⟨fun i ↦ ⟨ps i, hp i ▸ e.symm_apply_apply _⟩,
        ⟨q, hq ▸ e.symm_apply_apply _⟩⟩)
      (fun {m} f ps q zs y hp hq h ↦ by
        have h1 : (fun i ↦ Classical.choose (h.1 i)) = ps := funext fun i ↦
          Sum.inr.inj ((Classical.choose_spec (h.1 i)).symm.trans
            (e.symm_apply_eq.mpr (hp i).symm))
        have h2 : Classical.choose h.2 = q :=
          Sum.inr.inj ((Classical.choose_spec h.2).symm.trans (e.symm_apply_eq.mpr hq.symm))
        exact realize_relabelFree_fun_congr I₂ propInr f h1 h2 _ _ _
          (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl))
      (fun {m} R {rs} v h ↦ by
        dsimp only [infInterp]; rw [realize_branchFormula]
        exact ⟨fun h' ↦ h'.elim (fun ⟨hm, _⟩ ↦ False.elim (hM hm)) (fun ⟨_, _, h1⟩ ↦ h1),
          fun h1 ↦ Or.inr ⟨hM, h, h1⟩⟩)
      (fun {m} ps {rs} hp i ↦ ⟨ps i, hp i ▸ e.symm_apply_apply _⟩)
      (fun {m} R ps zs hp h ↦ by
        have h1 : (fun i ↦ Classical.choose (h i)) = ps := funext fun i ↦
          Sum.inr.inj ((Classical.choose_spec (h i)).symm.trans (e.symm_apply_eq.mpr (hp i).symm))
        exact realize_relabelFree_rel_congr I₂ propInr R h1 _ _ _ (fun _ ↦ rfl) (fun _ _ ↦ rfl))

/-- Universal property of the infimum `theoryInf U V`: if both `U` and `V` piecewise-interpret
`W`, then `theoryInf U V` piecewise-interprets `W`. -/
theorem theoryInf_piecewiseInterprets_of_piecewiseInterprets
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
    {U : L₁.Theory} {V : L₂.Theory} {W : L₃.Theory}
    (h₁ : U.PiecewiseInterprets W) (h₂ : V.PiecewiseInterprets W) :
    (theoryInf U V).PiecewiseInterprets W := by
  obtain ⟨I₁, hI₁⟩ := h₁; obtain ⟨I₂, hI₂⟩ := h₂
  let J := infInterp I₁ I₂
  refine ⟨J, fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_,
    fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_⟩
  · have hex : ∃ w : Fin J.paramDim → M, J.paramFormula.Realize w default := by
      by_cases hM : M ⊨ propMarker L₁ L₂
      · let _ : L₁.Structure M := (propInl (L₁ := L₁) (L₂ := L₂)).reduct M
        have _ : (propInl (L₁ := L₁) (L₂ := L₂)).IsExpansionOn M :=
          (propInl (L₁ := L₁) (L₂ := L₂)).isExpansionOn_reduct M
        have _ : M ⊨ U := (Theory.model_iff U).mpr fun τ hτ ↦ by
          have hm := Theory.realize_sentence_of_mem (theoryInf U V)
            (Set.mem_union_left _ ⟨τ, hτ, rfl⟩) (M := M)
          rw [Sentence.realize_imp, LHom.realize_onSentence] at hm; exact hm hM
        obtain ⟨w₁, hw₁⟩ := (hI₁.validIn_of_models M).nonempty_param
        let w : Fin J.paramDim → M := fun i ↦
          if hi : i.val < I₁.paramDim then w₁ ⟨i.val, hi⟩ else Classical.arbitrary M
        let wMax : Fin (max I₁.paramDim I₂.paramDim) → M := w
        refine ⟨w, ?_⟩
        change (branchFormula True True _ _).Realize wMax default
        rw [realize_branchFormula]; refine Or.inl ⟨hM, trivial, ?_⟩
        rw [realize_relabelFree, LHom.realize_onBoundedFormula]
        refine (iff_of_eq (congrArg (fun u ↦ I₁.paramFormula.Realize u default) ?_)).mpr hw₁
        ext k; dsimp only [wMax, w, Function.comp_apply, Fin.val_castLE]
        exact dite_eq_left k.isLt
      · let _ : L₂.Structure M := (propInr (L₁ := L₁) (L₂ := L₂)).reduct M
        have _ : (propInr (L₁ := L₁) (L₂ := L₂)).IsExpansionOn M :=
          (propInr (L₁ := L₁) (L₂ := L₂)).isExpansionOn_reduct M
        have _ : M ⊨ V := (Theory.model_iff V).mpr fun τ hτ ↦ by
          have hm := Theory.realize_sentence_of_mem (theoryInf U V)
            (Set.mem_union_right _ ⟨τ, hτ, rfl⟩) (M := M)
          rw [Sentence.realize_imp, Sentence.realize_not, LHom.realize_onSentence] at hm
          exact hm hM
        obtain ⟨w₂, hw₂⟩ := (hI₂.validIn_of_models M).nonempty_param
        let w : Fin J.paramDim → M := fun i ↦
          if hi : i.val < I₂.paramDim then w₂ ⟨i.val, hi⟩ else Classical.arbitrary M
        let wMax : Fin (max I₁.paramDim I₂.paramDim) → M := w
        refine ⟨w, ?_⟩
        change (branchFormula True True _ _).Realize wMax default
        rw [realize_branchFormula]; refine Or.inr ⟨hM, trivial, ?_⟩
        rw [realize_relabelFree, LHom.realize_onBoundedFormula]
        refine (iff_of_eq (congrArg (fun u ↦ I₂.paramFormula.Realize u default) ?_)).mpr hw₂
        ext k; dsimp only [wMax, w, Function.comp_apply, Fin.val_castLE]
        exact dite_eq_left k.isLt
    have hV : J.ValidIn M := ⟨hex, fun w hw ↦ (infInterp_validAt_and_body hI₁ hI₂ M hw).1⟩
    exact (J.models_validityTheory_iff M |>.mpr hV).realize_of_mem σ hσ
  · rw [PiecewiseInterpretation.translateSentence_def,
      PiecewiseInterpretation.realize_forallParam_iff]
    intro w hw; exact (infInterp_validAt_and_body hI₁ hI₂ M hw).2 σ hσ

end DisjointSumAndInfimum

end FirstOrder.Language
