module

public import PaperLib.ModelTheory.Interpretation.DefinitionalEquivalence.FiniteSignature

import PaperLib.ModelTheory.Semantics.Locality
import TauCeti.ModelTheory.LanguageMap
import TauCeti.ModelTheory.Syntax

/-!
# Finite-Signature Subtheory Reduction Under Definitional Equivalence

Every first-order theory `T₂ : L₂.Theory` (in an arbitrary language `L₂ : Language.{u₂, v₂}`)
definitionally equivalent to a theory `T₁ : L₁.Theory` over a finite signature admits a finite
computable sublanguage `L₂₀ : Language.{0, 0}` embedding injectively into `L₂` via `ι : L₂₀ →ᴸ L₂`
such that the restricted semantic subtheory `T₂₀ := {σ : L₂₀.Sentence | T₂ ⊨ᵇ ι.onSentence σ}`
is definitionally equivalent to `T₁` and agrees with `T₂` on all `L₂₀`-reducts of nonempty
`T₂`-models.

## Main definitions

- `PaperLib.FirstOrder.Language.finListSublang`,
  `PaperLib.FirstOrder.Language.finListSublangHom`: finite-signature `Language.{0, 0}` carved out
  by symbol lists `lF` and `lR` in an arbitrary-universe language `L`, together with the canonical
  inclusion homomorphism.

## Main results

- `PaperLib.FirstOrder.Language.finListSublangHom_injective`,
  `PaperLib.FirstOrder.Language.mem_range_finListSublangHom_onFunction`,
  `PaperLib.FirstOrder.Language.mem_range_finListSublangHom_onRelation`: injectivity and range
  characterizations under `.Nodup`.
- `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.exists_finite_subtheory`:
  finite-signature subtheory reduction theorem (`L₂₀ : Language.{0, 0}`, finite computable
  signature, injective `ι : L₂₀ →ᴸ L₂`, `T₂₀ : L₂₀.Theory`, `AreDefinitionallyEquivalent T₁ T₂₀`,
  consequence preservation, and reduct model preservation).
- `PaperLib.FirstOrder.Language.Theory.exists_not_areDefinitionallyEquivalent_finite_signature`:
  sharpness result showing that the empty theory over an infinite nullary signature is not
  definitionally equivalent to any theory over a finite signature.

## References

- K. L. de Bouvère (1965), *Logical Synonymity*, Indagationes Mathematicae 27, pp. 622--629,
  `doi:10.1016/s1385-7258(65)50063-9`.
- Charles C. Pinter (1978), *Properties Preserved under Definitional Equivalence and
  Interpretations*, Zeitschrift für mathematische Logik und Grundlagen der Mathematik 24,
  pp. 481--488, `doi:10.1002/malq.19780243102`.
- Wilfrid Hodges (1993), *Model Theory*, Encyclopedia of Mathematics and its Applications 42,
  Cambridge University Press, `doi:10.1017/cbo9780511551574`.
- Wilfrid Hodges (1997), *A Shorter Model Theory*, Cambridge University Press,
  ISBN `0-521-58713-1`.
* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

universe u u₁ u₂ v v₁ v₂ w

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

namespace PaperLib.FirstOrder.Language

/-! ### 1. Finite List-Indexed Sublanguages in `Language.{0, 0}` -/

public section

section FinListSublang

/-- The `Language.{0, 0}` sublanguage indexed by finite lists `lF` and `lR` of arity-tagged
function and relation symbols from an arbitrary-universe language `L`. -/
@[expose] def finListSublang {L : Language.{u, v}}
    (lF : List (Σ n, L.Functions n)) (lR : List (Σ n, L.Relations n)) : Language.{0, 0} where
  Functions n := {i : Fin lF.length // (lF[i]).1 = n}
  Relations n := {i : Fin lR.length // (lR[i]).1 = n}

/-- Function symbols of `finListSublang lF lR` at arity `n`. -/
@[simp, grind =]
lemma finListSublang_functions {L : Language.{u, v}}
    (lF : List (Σ n, L.Functions n)) (lR : List (Σ n, L.Relations n)) (n : ℕ) :
    (finListSublang lF lR).Functions n = {i : Fin lF.length // (lF[i]).1 = n} := rfl

/-- Relation symbols of `finListSublang lF lR` at arity `n`. -/
@[simp, grind =]
lemma finListSublang_relations {L : Language.{u, v}}
    (lF : List (Σ n, L.Functions n)) (lR : List (Σ n, L.Relations n)) (n : ℕ) :
    (finListSublang lF lR).Relations n = {i : Fin lR.length // (lR[i]).1 = n} := rfl

/-- Every `finListSublang lF lR` has finitely many function symbols across all arities. -/
instance instFiniteSigmaFunctionsFinListSublang {L : Language.{u, v}}
    (lF : List (Σ n, L.Functions n)) (lR : List (Σ n, L.Relations n)) :
    Finite (Σ n, (finListSublang lF lR).Functions n) :=
  Finite.of_injective (fun s : Σ n, (finListSublang lF lR).Functions n ↦ s.2.val)
    fun ⟨_, i₁, h₁⟩ ⟨_, i₂, h₂⟩ heq ↦ by
      have hi : i₁ = i₂ := heq
      subst hi; cases h₁.symm.trans h₂; rfl

/-- Every `finListSublang lF lR` has finitely many relation symbols across all arities. -/
instance instFiniteSigmaRelationsFinListSublang {L : Language.{u, v}}
    (lF : List (Σ n, L.Functions n)) (lR : List (Σ n, L.Relations n)) :
    Finite (Σ n, (finListSublang lF lR).Relations n) :=
  Finite.of_injective (fun s : Σ n, (finListSublang lF lR).Relations n ↦ s.2.val)
    fun ⟨_, i₁, h₁⟩ ⟨_, i₂, h₂⟩ heq ↦ by
      have hi : i₁ = i₂ := heq
      subst hi; cases h₁.symm.trans h₂; rfl

/-- Canonical language homomorphism from `finListSublang lF lR` into `L`. -/
@[expose] def finListSublangHom {L : Language.{u, v}}
    (lF : List (Σ n, L.Functions n)) (lR : List (Σ n, L.Relations n)) :
    finListSublang lF lR →ᴸ L where
  onFunction {_n} f := cast (congrArg L.Functions f.property) (lF[f.val]).2
  onRelation {_n} r := cast (congrArg L.Relations r.property) (lR[r.val]).2

/-- Evaluation of `finListSublangHom` on a function symbol. -/
lemma finListSublangHom_onFunction {L : Language.{u, v}}
    (lF : List (Σ n, L.Functions n)) (lR : List (Σ n, L.Relations n))
    {n : ℕ} (f : (finListSublang lF lR).Functions n) :
    (finListSublangHom lF lR).onFunction f =
        cast (congrArg L.Functions f.property) (lF[f.val]).2 := rfl

/-- Evaluation of `finListSublangHom` on a relation symbol. -/
lemma finListSublangHom_onRelation {L : Language.{u, v}}
    (lF : List (Σ n, L.Functions n)) (lR : List (Σ n, L.Relations n))
    {n : ℕ} (r : (finListSublang lF lR).Relations n) :
    (finListSublangHom lF lR).onRelation r =
        cast (congrArg L.Relations r.property) (lR[r.val]).2 := rfl

/-- When both symbol lists `lF` and `lR` have no duplicates, `finListSublangHom lF lR` is
symbol-wise injective. -/
theorem finListSublangHom_injective {L : Language.{u, v}}
    {lF : List (Σ n, L.Functions n)} {lR : List (Σ n, L.Relations n)}
    (hlF : lF.Nodup) (hlR : lR.Nodup) : (finListSublangHom lF lR).Injective := by
  refine ⟨fun {n} f₁ f₂ hEq ↦ ?_, fun {n} r₁ r₂ hEq ↦ ?_⟩
  · have hsig : lF[f₁.val] = lF[f₂.val] := by
      refine Sigma.ext (f₁.property.trans f₂.property.symm) ?_
      have h1 : HEq (cast (congrArg L.Functions f₁.property) (lF[f₁.val]).2) (lF[f₁.val]).2 :=
        cast_heq _ _
      have h2 : HEq (cast (congrArg L.Functions f₂.property) (lF[f₂.val]).2) (lF[f₂.val]).2 :=
        cast_heq _ _
      exact h1.symm.trans ((heq_of_eq hEq).trans h2)
    have hidx : (f₁.val : ℕ) = (f₂.val : ℕ) := (hlF.getElem_inj_iff).mp hsig
    exact Subtype.ext (Fin.ext hidx)
  · have hsig : lR[r₁.val] = lR[r₂.val] := by
      refine Sigma.ext (r₁.property.trans r₂.property.symm) ?_
      have h1 : HEq (cast (congrArg L.Relations r₁.property) (lR[r₁.val]).2) (lR[r₁.val]).2 :=
        cast_heq _ _
      have h2 : HEq (cast (congrArg L.Relations r₂.property) (lR[r₂.val]).2) (lR[r₂.val]).2 :=
        cast_heq _ _
      exact h1.symm.trans ((heq_of_eq hEq).trans h2)
    have hidx : (r₁.val : ℕ) = (r₂.val : ℕ) := (hlR.getElem_inj_iff).mp hsig
    exact Subtype.ext (Fin.ext hidx)

/-- The function-symbol range of `finListSublangHom lF lR` consists exactly of members of `lF`. -/
theorem mem_range_finListSublangHom_onFunction {L : Language.{u, v}}
    (lF : List (Σ n, L.Functions n)) (lR : List (Σ n, L.Relations n))
    (s : Σ n, L.Functions n) :
    s ∈ Set.range (fun p : Σ n, (finListSublang lF lR).Functions n ↦
      (⟨p.1, (finListSublangHom lF lR).onFunction p.2⟩ : Σ n, L.Functions n)) ↔ s ∈ lF := by
  constructor
  · rintro ⟨⟨n, f⟩, rfl⟩
    have hsig : (⟨n, (finListSublangHom lF lR).onFunction f⟩ : Σ n, L.Functions n) =
        lF[f.val] := Sigma.ext f.property.symm (cast_heq _ _)
    dsimp only
    rw [hsig]
    exact List.getElem_mem _
  · intro hs
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hs
    refine ⟨⟨s.1, ⟨⟨i, hi⟩, congrArg Sigma.fst hEq⟩⟩, ?_⟩
    refine Sigma.ext rfl ?_
    exact (cast_heq _ _).trans (by cases hEq; rfl)

/-- The relation-symbol range of `finListSublangHom lF lR` consists exactly of members of `lR`. -/
theorem mem_range_finListSublangHom_onRelation {L : Language.{u, v}}
    (lF : List (Σ n, L.Functions n)) (lR : List (Σ n, L.Relations n))
    (s : Σ n, L.Relations n) :
    s ∈ Set.range (fun p : Σ n, (finListSublang lF lR).Relations n ↦
      (⟨p.1, (finListSublangHom lF lR).onRelation p.2⟩ : Σ n, L.Relations n)) ↔ s ∈ lR := by
  constructor
  · rintro ⟨⟨n, r⟩, rfl⟩
    have hsig : (⟨n, (finListSublangHom lF lR).onRelation r⟩ : Σ n, L.Relations n) =
        lR[r.val] := Sigma.ext r.property.symm (cast_heq _ _)
    dsimp only
    rw [hsig]
    exact List.getElem_mem _
  · intro hs
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hs
    refine ⟨⟨s.1, ⟨⟨i, hi⟩, congrArg Sigma.fst hEq⟩⟩, ?_⟩
    refine Sigma.ext rfl ?_
    exact (cast_heq _ _).trans (by cases hEq; rfl)

end FinListSublang

end

/-! ### 2. Syntactic Translation Compatibility Along Language Homomorphisms -/

section TranslationPushPull

private lemma lhom_onBoundedFormula_castLE {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {α : Type*} {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m) :
    ι.onBoundedFormula (φ.castLE h) = (ι.onBoundedFormula φ).castLE h := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t₁ t₂ => simp [BoundedFormula.castLE, Term.bdEqual, LHom.onTerm_relabel]
  | rel R ts =>
    simp only [BoundedFormula.castLE, Relations.boundedFormula, LHom.onBoundedFormula,
      BoundedFormula.rel.injEq, heq_eq_eq, true_and]
    ext i; exact LHom.onTerm_relabel ι _ (ts i)
  | imp φ₁ φ₂ ih₁ ih₂ => simp [BoundedFormula.castLE, ih₁, ih₂]
  | all φ ih => exact congrArg BoundedFormula.all (ih (Nat.succ_le_succ h))

private lemma lhom_onBoundedFormula_relabel {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {α β : Type*} {n k : ℕ} (g : α → β ⊕ Fin n) (φ : L.BoundedFormula α k) :
    ι.onBoundedFormula (φ.relabel g) = (ι.onBoundedFormula φ).relabel g := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel, Term.bdEqual]
  | rel R ts =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, Relations.boundedFormula,
      LHom.onBoundedFormula, BoundedFormula.rel.injEq, heq_eq_eq, true_and]
    exact ⟨rfl, funext fun i ↦ LHom.onTerm_relabel ι _ (ts i)⟩
  | imp φ₁ φ₂ ih₁ ih₂ => exact congrArg₂ BoundedFormula.imp ih₁ ih₂
  | all φ ih =>
    change (ι.onBoundedFormula ((φ.relabel g).castLE _)).all =
      (((ι.onBoundedFormula φ).relabel g).castLE _).all
    rw [lhom_onBoundedFormula_castLE, ih]

private lemma lhom_onBoundedFormula_relabelVars {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {δ α : Type*} {k : ℕ} (g : δ → α ⊕ Fin k) (φ : L.BoundedFormula δ 0) :
    ι.onBoundedFormula (relabelVars g φ) = relabelVars g (ι.onFormula φ) := by
  rw [relabelVars_def, lhom_onBoundedFormula_castLE, lhom_onBoundedFormula_relabel,
    ← relabelVars_def]; rfl

private lemma lhom_onBoundedFormula_listInf {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {α : Type*} {k : ℕ} (fs : List (L.BoundedFormula α k)) :
    ι.onBoundedFormula (listInf fs) = listInf (fs.map ι.onBoundedFormula) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change ι.onBoundedFormula (f ⊓ listInf fs) = ι.onBoundedFormula f ⊓ listInf _
    rw [← ih]; rfl

private lemma lhom_onBoundedFormula_exs {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {α : Type*} : ∀ {k : ℕ} (φ : L.BoundedFormula α k),
    ι.onBoundedFormula φ.exs = (ι.onBoundedFormula φ).exs
  | 0, _ => rfl
  | _ + 1, φ => lhom_onBoundedFormula_exs ι φ.ex

private lemma lhom_onBoundedFormula_alls {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {α : Type*} : ∀ {k : ℕ} (φ : L.BoundedFormula α k),
    ι.onBoundedFormula φ.alls = (ι.onBoundedFormula φ).alls
  | 0, _ => rfl
  | _ + 1, φ => lhom_onBoundedFormula_alls ι φ.all

private lemma lhom_onFormula_termFormulaEx {L₀ : Language.{u}} {L : Language.{u₁, v₁}}
    {L' : Language.{u₂, v₂}} (ι : L₀ →ᴸ L)
    (I₀ : L₀.SyntacticInterpretation L') (I : L.SyntacticInterpretation L')
    (hdom : ι.onFormula I₀.domFormula = I.domFormula)
    (heq : ι.onFormula I₀.eqFormula = I.eqFormula)
    (hfun : ∀ {m : ℕ} (f : L'.Functions m), ι.onFormula (I₀.funFormula f) = I.funFormula f)
    {γ : Type*} (t : L'.Term γ) :
    ι.onFormula (I₀.termFormulaEx t) = I.termFormulaEx t := by
  induction t with
  | var x =>
    simp only [SyntacticInterpretation.termFormulaEx_var, LHom.onFormula]
    rw [lhom_onBoundedFormula_relabelVars, heq]
  | @func m f ts ih =>
    simp only [SyntacticInterpretation.termFormulaEx_func, LHom.onFormula]
    rw [lhom_onBoundedFormula_exs]
    congr 1
    change ι.onBoundedFormula (listInf _) ⊓ ι.onBoundedFormula (relabelVars _ (I₀.funFormula f)) =
      listInf _ ⊓ relabelVars _ (I.funFormula f)
    congr 1
    · rw [lhom_onBoundedFormula_listInf, List.map_ofFn]
      refine congrArg listInf (congrArg List.ofFn (funext fun i ↦ ?_))
      change ι.onBoundedFormula (relabelVars _ _) ⊓ ι.onBoundedFormula (relabelVars _ _) = _
      rw [lhom_onBoundedFormula_relabelVars, lhom_onBoundedFormula_relabelVars, hdom, ih i]
    · rw [lhom_onBoundedFormula_relabelVars, hfun f]

private lemma lhom_onFormula_tupleFormulaEx {L₀ : Language.{u}} {L : Language.{u₁, v₁}}
    {L' : Language.{u₂, v₂}} (ι : L₀ →ᴸ L)
    (I₀ : L₀.SyntacticInterpretation L') (I : L.SyntacticInterpretation L')
    (hdom : ι.onFormula I₀.domFormula = I.domFormula)
    (heq : ι.onFormula I₀.eqFormula = I.eqFormula)
    (hfun : ∀ {m : ℕ} (f : L'.Functions m), ι.onFormula (I₀.funFormula f) = I.funFormula f)
    {γ : Type*} {r : ℕ} (ts : Fin r → L'.Term γ) (θ : L₀.Formula (Fin r)) :
    ι.onFormula (I₀.tupleFormulaEx ts θ) = I.tupleFormulaEx ts (ι.onFormula θ) := by
  simp only [SyntacticInterpretation.tupleFormulaEx_def, LHom.onFormula]
  rw [lhom_onBoundedFormula_exs]
  congr 1
  change ι.onBoundedFormula (listInf _) ⊓ ι.onBoundedFormula (relabelVars Sum.inr θ) =
    listInf _ ⊓ relabelVars Sum.inr (ι.onFormula θ)
  congr 1
  · rw [lhom_onBoundedFormula_listInf, List.map_ofFn]
    refine congrArg listInf (congrArg List.ofFn (funext fun i ↦ ?_))
    change ι.onBoundedFormula (relabelVars _ _) ⊓ ι.onBoundedFormula (relabelVars _ _) = _
    rw [lhom_onBoundedFormula_relabelVars, lhom_onBoundedFormula_relabelVars, hdom,
      lhom_onFormula_termFormulaEx ι I₀ I hdom heq hfun (ts i)]
  · rw [lhom_onBoundedFormula_relabelVars]

private lemma lhom_onFormula_tupleFormulaAll {L₀ : Language.{u}} {L : Language.{u₁, v₁}}
    {L' : Language.{u₂, v₂}} (ι : L₀ →ᴸ L)
    (I₀ : L₀.SyntacticInterpretation L') (I : L.SyntacticInterpretation L')
    (hdom : ι.onFormula I₀.domFormula = I.domFormula)
    (heq : ι.onFormula I₀.eqFormula = I.eqFormula)
    (hfun : ∀ {m : ℕ} (f : L'.Functions m), ι.onFormula (I₀.funFormula f) = I.funFormula f)
    {γ : Type*} {r : ℕ} (ts : Fin r → L'.Term γ) (θ : L₀.Formula (Fin r)) :
    ι.onFormula (I₀.tupleFormulaAll ts θ) = I.tupleFormulaAll ts (ι.onFormula θ) := by
  simp only [SyntacticInterpretation.tupleFormulaAll_def, LHom.onFormula]
  rw [lhom_onBoundedFormula_alls]
  congr 1
  change (ι.onBoundedFormula (listInf _)) ⟹ ι.onBoundedFormula (relabelVars Sum.inr θ) =
    (listInf _) ⟹ relabelVars Sum.inr (ι.onFormula θ)
  congr 1
  · rw [lhom_onBoundedFormula_listInf, List.map_ofFn]
    refine congrArg listInf (congrArg List.ofFn (funext fun i ↦ ?_))
    change ι.onBoundedFormula (relabelVars _ _) ⊓ ι.onBoundedFormula (relabelVars _ _) = _
    rw [lhom_onBoundedFormula_relabelVars, lhom_onBoundedFormula_relabelVars, hdom,
      lhom_onFormula_termFormulaEx ι I₀ I hdom heq hfun (ts i)]
  · rw [lhom_onBoundedFormula_relabelVars]

private lemma lhom_onBoundedFormula_translateFormula {L₀ : Language.{u}} {L : Language.{u₁, v₁}}
    {L' : Language.{u₂, v₂}} (ι : L₀ →ᴸ L)
    (I₀ : L₀.SyntacticInterpretation L') (I : L.SyntacticInterpretation L')
    (hdom : ι.onFormula I₀.domFormula = I.domFormula)
    (heq : ι.onFormula I₀.eqFormula = I.eqFormula)
    (hfun : ∀ {m : ℕ} (f : L'.Functions m), ι.onFormula (I₀.funFormula f) = I.funFormula f)
    (hrel : ∀ {m : ℕ} (R : L'.Relations m), ι.onFormula (I₀.relFormula R) = I.relFormula R)
    {α : Type*} : ∀ {k : ℕ} (b : Bool) (φ : L'.BoundedFormula α k),
    ι.onBoundedFormula (I₀.translateFormula b φ) = I.translateFormula b φ
  | _, b, falsum => by cases b <;> rfl
  | _, b, equal t₁ t₂ => by
    cases b
    · rw [SyntacticInterpretation.translateFormula_equal_false,
        SyntacticInterpretation.translateFormula_equal_false, lhom_onBoundedFormula_relabelVars,
        lhom_onFormula_tupleFormulaEx ι I₀ I hdom heq hfun, heq]
    · rw [SyntacticInterpretation.translateFormula_equal_true,
        SyntacticInterpretation.translateFormula_equal_true, lhom_onBoundedFormula_relabelVars,
        lhom_onFormula_tupleFormulaAll ι I₀ I hdom heq hfun, heq]
  | _, b, rel R ts => by
    cases b
    · rw [SyntacticInterpretation.translateFormula_rel_false,
        SyntacticInterpretation.translateFormula_rel_false, lhom_onBoundedFormula_relabelVars,
        lhom_onFormula_tupleFormulaEx ι I₀ I hdom heq hfun, hrel R]
    · rw [SyntacticInterpretation.translateFormula_rel_true,
        SyntacticInterpretation.translateFormula_rel_true, lhom_onBoundedFormula_relabelVars,
        lhom_onFormula_tupleFormulaAll ι I₀ I hdom heq hfun, hrel R]
  | _, b, imp φ₁ φ₂ => by
    simp only [SyntacticInterpretation.translateFormula_imp, LHom.onBoundedFormula]
    rw [lhom_onBoundedFormula_translateFormula ι I₀ I hdom heq hfun hrel (!b) φ₁,
      lhom_onBoundedFormula_translateFormula ι I₀ I hdom heq hfun hrel b φ₂]
  | _, b, all φ => by
    simp only [SyntacticInterpretation.translateFormula_all, LHom.onBoundedFormula]
    rw [lhom_onBoundedFormula_relabelVars, hdom,
      lhom_onBoundedFormula_translateFormula ι I₀ I hdom heq hfun hrel b φ]

private lemma translateFormula_termFormulaEx_onTerm {L₀ : Language.{u}} {L : Language.{u₁, v₁}}
    {L' : Language.{u₂, v₂}} (ι : L₀ →ᴸ L)
    (I₀ : L'.SyntacticInterpretation L₀) (I : L'.SyntacticInterpretation L)
    (hdom : I₀.domFormula = I.domFormula) (heq : I₀.eqFormula = I.eqFormula)
    (hfun : ∀ {m : ℕ} (g : L₀.Functions m), I₀.funFormula g = I.funFormula (ι.onFunction g))
    {γ : Type*} (t : L₀.Term γ) :
    I₀.termFormulaEx t = I.termFormulaEx (ι.onTerm t) := by
  induction t with
  | var x => simp [SyntacticInterpretation.termFormulaEx_var, heq]
  | @func m g ts ih =>
    simp only [SyntacticInterpretation.termFormulaEx_func, LHom.onTerm]
    congr 1; congr 1
    · congr 1; congr 1; funext i; rw [hdom, ih i]
    · rw [hfun g]

private lemma translateFormula_tupleFormulaEx {L₀ : Language.{u}} {L : Language.{u₁, v₁}}
    {L' : Language.{u₂, v₂}} (ι : L₀ →ᴸ L)
    (I₀ : L'.SyntacticInterpretation L₀) (I : L'.SyntacticInterpretation L)
    (hdom : I₀.domFormula = I.domFormula) (heq : I₀.eqFormula = I.eqFormula)
    (hfun : ∀ {m : ℕ} (g : L₀.Functions m), I₀.funFormula g = I.funFormula (ι.onFunction g))
    {γ : Type*} {r : ℕ} (ts : Fin r → L₀.Term γ) (θ : L'.Formula (Fin r)) :
    I₀.tupleFormulaEx ts θ = I.tupleFormulaEx (fun i ↦ ι.onTerm (ts i)) θ := by
  simp only [SyntacticInterpretation.tupleFormulaEx_def]
  congr 1; congr 1; congr 1; congr 1; funext i
  rw [hdom, translateFormula_termFormulaEx_onTerm ι I₀ I hdom heq hfun (ts i)]

private lemma translateFormula_tupleFormulaAll {L₀ : Language.{u}} {L : Language.{u₁, v₁}}
    {L' : Language.{u₂, v₂}} (ι : L₀ →ᴸ L)
    (I₀ : L'.SyntacticInterpretation L₀) (I : L'.SyntacticInterpretation L)
    (hdom : I₀.domFormula = I.domFormula) (heq : I₀.eqFormula = I.eqFormula)
    (hfun : ∀ {m : ℕ} (g : L₀.Functions m), I₀.funFormula g = I.funFormula (ι.onFunction g))
    {γ : Type*} {r : ℕ} (ts : Fin r → L₀.Term γ) (θ : L'.Formula (Fin r)) :
    I₀.tupleFormulaAll ts θ = I.tupleFormulaAll (fun i ↦ ι.onTerm (ts i)) θ := by
  simp only [SyntacticInterpretation.tupleFormulaAll_def]
  congr 1; congr 1; congr 1; congr 1; funext i
  rw [hdom, translateFormula_termFormulaEx_onTerm ι I₀ I hdom heq hfun (ts i)]

private lemma translateFormula_onBoundedFormula {L₀ : Language.{u}} {L : Language.{u₁, v₁}}
    {L' : Language.{u₂, v₂}} (ι : L₀ →ᴸ L)
    (I₀ : L'.SyntacticInterpretation L₀) (I : L'.SyntacticInterpretation L)
    (hdom : I₀.domFormula = I.domFormula) (heq : I₀.eqFormula = I.eqFormula)
    (hfun : ∀ {m : ℕ} (g : L₀.Functions m), I₀.funFormula g = I.funFormula (ι.onFunction g))
    (hrel : ∀ {m : ℕ} (S : L₀.Relations m), I₀.relFormula S = I.relFormula (ι.onRelation S))
    {α : Type*} : ∀ {k : ℕ} (b : Bool) (φ : L₀.BoundedFormula α k),
    I₀.translateFormula b φ = I.translateFormula b (ι.onBoundedFormula φ)
  | _, b, falsum => by cases b <;> rfl
  | _, b, equal t₁ t₂ => by
    cases b
    · change I₀.translateFormula false (BoundedFormula.equal t₁ t₂) =
        I.translateFormula false (BoundedFormula.equal (ι.onTerm t₁) (ι.onTerm t₂))
      rw [SyntacticInterpretation.translateFormula_equal_false,
        SyntacticInterpretation.translateFormula_equal_false,
        translateFormula_tupleFormulaEx ι I₀ I hdom heq hfun, heq]
      congr 2; ext i; refine Fin.cases rfl (fun _ ↦ ?_) i; simp
    · change I₀.translateFormula true (BoundedFormula.equal t₁ t₂) =
        I.translateFormula true (BoundedFormula.equal (ι.onTerm t₁) (ι.onTerm t₂))
      rw [SyntacticInterpretation.translateFormula_equal_true,
        SyntacticInterpretation.translateFormula_equal_true,
        translateFormula_tupleFormulaAll ι I₀ I hdom heq hfun, heq]
      congr 2; ext i; refine Fin.cases rfl (fun _ ↦ ?_) i; simp
  | _, b, rel R ts => by
    cases b
    · change I₀.translateFormula false (BoundedFormula.rel R ts) =
        I.translateFormula false (BoundedFormula.rel (ι.onRelation R) (fun i ↦ ι.onTerm (ts i)))
      rw [SyntacticInterpretation.translateFormula_rel_false,
        SyntacticInterpretation.translateFormula_rel_false,
        translateFormula_tupleFormulaEx ι I₀ I hdom heq hfun, hrel R]
    · change I₀.translateFormula true (BoundedFormula.rel R ts) =
        I.translateFormula true (BoundedFormula.rel (ι.onRelation R) (fun i ↦ ι.onTerm (ts i)))
      rw [SyntacticInterpretation.translateFormula_rel_true,
        SyntacticInterpretation.translateFormula_rel_true,
        translateFormula_tupleFormulaAll ι I₀ I hdom heq hfun, hrel R]
  | _, b, imp φ₁ φ₂ => by
    simp only [SyntacticInterpretation.translateFormula_imp, LHom.onBoundedFormula]
    rw [translateFormula_onBoundedFormula ι I₀ I hdom heq hfun hrel (!b) φ₁,
      translateFormula_onBoundedFormula ι I₀ I hdom heq hfun hrel b φ₂]
  | _, b, all φ => by
    simp only [SyntacticInterpretation.translateFormula_all, LHom.onBoundedFormula]
    rw [hdom, translateFormula_onBoundedFormula ι I₀ I hdom heq hfun hrel b φ]

end TranslationPushPull

/-! ### 3. Finite-Signature Subtheory Reduction and Witnesses -/

namespace Theory

open _root_.FirstOrder.Language.Theory

public section

/-- **Finite-signature subtheory reduction**: if `T₁ : L₁.Theory` over a finite signature `L₁`
is definitionally equivalent to `T₂ : L₂.Theory` (in arbitrary universes `u₂, v₂`), then there
exists a finite computable sublanguage `L₂₀ : Language.{0, 0}` with an injective language
homomorphism `ι : L₂₀ →ᴸ L₂` such that the semantic restriction
`T₂₀ := {σ : L₂₀.Sentence | T₂ ⊨ᵇ ι.onSentence σ}` is definitionally equivalent to `T₁`,
has the exact `ι`-pulled-back semantic consequences of `T₂`, and is modeled by the `ι`-reduct of
every nonempty `T₂`-model. -/
theorem AreDefinitionallyEquivalent.exists_finite_subtheory
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [Finite (Σ n, L₁.Functions n)] [Finite (Σ n, L₁.Relations n)]
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (h : AreDefinitionallyEquivalent T₁ T₂) :
    ∃ (L₂₀ : Language.{0, 0}) (_ : Finite (Σ n, L₂₀.Functions n))
      (_ : Finite (Σ n, L₂₀.Relations n)) (_ : ComputableLanguage L₂₀)
      (ι : L₂₀ →ᴸ L₂) (T₂₀ : L₂₀.Theory),
      ι.Injective ∧
      AreDefinitionallyEquivalent T₁ T₂₀ ∧
      (∀ σ : L₂₀.Sentence, T₂₀ ⊨ᵇ σ ↔ T₂ ⊨ᵇ ι.onSentence σ) ∧
      (∀ (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M],
        @Theory.Model L₂₀ M (ι.reduct M) T₂₀) := by
  classical
  obtain ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ := h
  let _ : Fintype (Σ n, L₁.Functions n) := Fintype.ofFinite _
  let _ : Fintype (Σ n, L₁.Relations n) := Fintype.ofFinite _
  let I₁₂ := definitionalInterp h₁ h₂
  let I₂₁ := definitionalInterp h₂ h₁
  let SF : Finset (Σ n, L₂.Functions n) :=
    (Finset.univ.biUnion fun p : Σ n, L₁.Functions n ↦
      (I₁₂.funFormula p.2).finite_functionsIn.toFinset) ∪
    (Finset.univ.biUnion fun p : Σ n, L₁.Relations n ↦
      (I₁₂.relFormula p.2).finite_functionsIn.toFinset)
  let SR : Finset (Σ n, L₂.Relations n) :=
    (Finset.univ.biUnion fun p : Σ n, L₁.Functions n ↦
      (I₁₂.funFormula p.2).finite_relationsIn.toFinset) ∪
    (Finset.univ.biUnion fun p : Σ n, L₁.Relations n ↦
      (I₁₂.relFormula p.2).finite_relationsIn.toFinset)
  let L₂₀ := finListSublang SF.toList SR.toList
  let ι := finListSublangHom SF.toList SR.toList
  have hinj : ι.Injective := finListSublangHom_injective SF.nodup_toList SR.nodup_toList
  let T₂₀ : L₂₀.Theory := {σ : L₂₀.Sentence | T₂ ⊨ᵇ ι.onSentence σ}
  have hmodRed : ∀ (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M],
      @Theory.Model L₂₀ M (ι.reduct M) T₂₀ := fun M _ _ _ ↦ by
    let _ : L₂₀.Structure M := ι.reduct M
    rw [Theory.model_iff]
    intro σ hσ
    exact (ι.realize_onSentence M σ).1 (hσ.realize_sentence M)
  have hcons : ∀ σ : L₂₀.Sentence, T₂₀ ⊨ᵇ σ ↔ T₂ ⊨ᵇ ι.onSentence σ := fun σ ↦ by
    refine ⟨fun hσ ↦ models_sentence_iff.2 fun M ↦ ?_,
      fun hσ ↦ models_sentence_of_mem hσ⟩
    let _ : L₂₀.Structure M := ι.reduct M
    have _ : M ⊨ T₂₀ := (Theory.model_iff T₂₀).2 fun τ hτ ↦
      (ι.realize_onSentence M τ).1 (hτ.realize_sentence M)
    exact (ι.realize_onSentence M σ).2 (hσ.realize_sentence M)
  have hconsF : ∀ {m : ℕ} (φ : L₂₀.Formula (Fin m)), T₂ ⊨ᵇ ι.onFormula φ → T₂₀ ⊨ᵇ φ :=
    fun φ hφ ↦ by
      apply models_formula_of_models_univCloseFin
      rw [hcons, onSentence_univCloseFin, models_sentence_iff]
      intro M
      rw [realize_univCloseFin]
      exact fun x ↦ hφ.realize_formula M (v := x)
  have hconsFAddOne : ∀ {m : ℕ} (φ : L₂₀.Formula (Fin m ⊕ Fin 1)),
      T₂ ⊨ᵇ ι.onFormula φ → T₂₀ ⊨ᵇ φ := fun φ hφ ↦ by
    apply models_formula_of_models_univCloseFinAddOne
    rw [hcons, onSentence_univCloseFinAddOne, models_sentence_iff]
    intro M
    rw [realize_univCloseFinAddOne]
    exact fun x y ↦ hφ.realize_formula M (v := Sum.elim x (fun _ ↦ y))
  have hfunPull : ∀ {n : ℕ} (f : L₁.Functions n),
      ∃ φ₀ : L₂₀.Formula (Fin n ⊕ Fin 1), ι.onFormula φ₀ = I₁₂.funFormula f := fun {n} f ↦ by
    refine ι.exists_eq_onBoundedFormula_of_subset_range (I₁₂.funFormula f) ?_ ?_
    · intro s hs
      rw [mem_range_finListSublangHom_onFunction, Finset.mem_toList]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨n, f⟩, Finset.mem_univ _,
        ((I₁₂.funFormula f).finite_functionsIn.mem_toFinset).mpr hs⟩)
    · intro s hs
      rw [mem_range_finListSublangHom_onRelation, Finset.mem_toList]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨n, f⟩, Finset.mem_univ _,
        ((I₁₂.funFormula f).finite_relationsIn.mem_toFinset).mpr hs⟩)
  have hrelPull : ∀ {n : ℕ} (R : L₁.Relations n),
      ∃ ψ₀ : L₂₀.Formula (Fin n), ι.onFormula ψ₀ = I₁₂.relFormula R := fun {n} R ↦ by
    refine ι.exists_eq_onBoundedFormula_of_subset_range (I₁₂.relFormula R) ?_ ?_
    · intro s hs
      rw [mem_range_finListSublangHom_onFunction, Finset.mem_toList]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨n, R⟩, Finset.mem_univ _,
        ((I₁₂.relFormula R).finite_functionsIn.mem_toFinset).mpr hs⟩)
    · intro s hs
      rw [mem_range_finListSublangHom_onRelation, Finset.mem_toList]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨n, R⟩, Finset.mem_univ _,
        ((I₁₂.relFormula R).finite_relationsIn.mem_toFinset).mpr hs⟩)
  let φ₀ : ∀ {n : ℕ}, L₁.Functions n → L₂₀.Formula (Fin n ⊕ Fin 1) :=
    fun f ↦ (hfunPull f).choose
  let ψ₀ : ∀ {n : ℕ}, L₁.Relations n → L₂₀.Formula (Fin n) :=
    fun R ↦ (hrelPull R).choose
  have hφ₀ : ∀ {n : ℕ} (f : L₁.Functions n), ι.onFormula (φ₀ f) = I₁₂.funFormula f :=
    fun f ↦ (hfunPull f).choose_spec
  have hψ₀ : ∀ {n : ℕ} (R : L₁.Relations n), ι.onFormula (ψ₀ R) = I₁₂.relFormula R :=
    fun R ↦ (hrelPull R).choose_spec
  let I₁₀ : L₂₀.SyntacticInterpretation L₁ := mkDefinitionalInterp φ₀ ψ₀
  let I₀₁ : L₁.SyntacticInterpretation L₂₀ :=
    mkDefinitionalInterp (fun g ↦ I₂₁.funFormula (ι.onFunction g))
      (fun S ↦ I₂₁.relFormula (ι.onRelation S))
  have hdom₁₀ : ι.onFormula I₁₀.domFormula = I₁₂.domFormula := by
    simp only [I₁₀, I₁₂, mkDefinitionalInterp_domFormula, definitionalInterp_domFormula]; rfl
  have heq₁₀ : ι.onFormula I₁₀.eqFormula = I₁₂.eqFormula := by
    simp only [I₁₀, I₁₂, mkDefinitionalInterp_eqFormula, definitionalInterp_eqFormula,
      LHom.onFormula, Term.bdEqual, LHom.onBoundedFormula, LHom.onTerm]
  have hdom₀₁ : I₀₁.domFormula = I₂₁.domFormula := by
    simp only [I₀₁, I₂₁, mkDefinitionalInterp_domFormula, definitionalInterp_domFormula]
  have heq₀₁ : I₀₁.eqFormula = I₂₁.eqFormula := by
    simp only [I₀₁, I₂₁, mkDefinitionalInterp_eqFormula, definitionalInterp_eqFormula]
  have htr₁₀ : ∀ {α : Type} {k : ℕ} (b : Bool) (φ : L₁.BoundedFormula α k),
      ι.onBoundedFormula (I₁₀.translateFormula b φ) = I₁₂.translateFormula b φ :=
    fun b φ ↦ lhom_onBoundedFormula_translateFormula ι I₁₀ I₁₂ hdom₁₀ heq₁₀
      (fun f ↦ by simp only [I₁₀, mkDefinitionalInterp_funFormula]; exact hφ₀ f)
      (fun R ↦ by simp only [I₁₀, mkDefinitionalInterp_relFormula]; exact hψ₀ R) b φ
  have htr₀₁ : ∀ {α : Type} {k : ℕ} (b : Bool) (φ : L₂₀.BoundedFormula α k),
      I₀₁.translateFormula b φ = I₂₁.translateFormula b (ι.onBoundedFormula φ) :=
    fun b φ ↦ translateFormula_onBoundedFormula ι I₀₁ I₂₁ hdom₀₁ heq₀₁
      (fun _ ↦ mkDefinitionalInterp_funFormula _ _ _)
      (fun _ ↦ mkDefinitionalInterp_relFormula _ _ _) b φ
  have heqv : AreDefinitionallyEquivalent T₁ T₂₀ := by
    refine sumExtension_of_bitranslation I₁₀ I₀₁
      (mkDefinitionalInterp_domFormula _ _) (mkDefinitionalInterp_eqFormula _ _)
      (mkDefinitionalInterp_domFormula _ _) (mkDefinitionalInterp_eqFormula _ _)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro n f
      rw [hcons, onSentence_existsUniqueSentence]
      have hfn : ι.onFormula (I₁₀.funFormula f) = I₁₂.funFormula f := by
        simp only [I₁₀, mkDefinitionalInterp_funFormula]; exact hφ₀ f
      rw [hfn]
      exact models_existsUnique_funFormula h₁ h₂ f
    · intro n g
      simp only [I₀₁, mkDefinitionalInterp_funFormula]
      exact models_existsUnique_funFormula h₂ h₁ (ι.onFunction g)
    · intro σ hσ
      rw [hcons]
      have hst : ι.onSentence (I₁₀.translateSentence σ) = translatedSentence h₁ h₂ σ := by
        rw [translatedSentence_def]; exact htr₁₀ false σ
      rw [hst]
      exact (models_translatedSentence_iff h₁ h₂ σ).2 (models_sentence_of_mem hσ)
    · intro τ hτ
      have hst : I₀₁.translateSentence τ = translatedSentence h₂ h₁ (ι.onSentence τ) := by
        rw [translatedSentence_def]; exact htr₀₁ false τ
      rw [hst]
      exact (models_translatedSentence_iff h₂ h₁ (ι.onSentence τ)).2 hτ
    · intro n f
      simp only [I₁₀, mkDefinitionalInterp_funFormula]
      rw [htr₀₁ false (φ₀ f)]
      have hfn : ι.onBoundedFormula (φ₀ f) = I₁₂.funFormula f := hφ₀ f
      rw [hfn]
      exact roundTrip_funGraph_models_formula h₂ h₁ f
    · intro n R
      simp only [I₁₀, mkDefinitionalInterp_relFormula]
      rw [htr₀₁ false (ψ₀ R)]
      have hrl : ι.onBoundedFormula (ψ₀ R) = I₁₂.relFormula R := hψ₀ R
      rw [hrl]
      exact roundTrip_relDef_models_formula h₂ h₁ R
    · intro n g
      refine hconsFAddOne
        ((funGraphFormula g).iff (I₁₀.translateFormula false (I₀₁.funFormula g))) ?_
      simp only [I₀₁, mkDefinitionalInterp_funFormula]
      change T₂ ⊨ᵇ (ι.onFormula (funGraphFormula g)).iff
        (ι.onFormula (I₁₀.translateFormula false (I₂₁.funFormula (ι.onFunction g))))
      rw [onFormula_funGraphFormula]
      have hfn : ι.onFormula (I₁₀.translateFormula false (I₂₁.funFormula (ι.onFunction g))) =
          I₁₂.translateFormula false (I₂₁.funFormula (ι.onFunction g)) :=
        htr₁₀ false (I₂₁.funFormula (ι.onFunction g))
      rw [hfn]
      exact roundTrip_funGraph_models_formula h₁ h₂ (ι.onFunction g)
    · intro n S
      refine hconsF ((relDefFormula S).iff (I₁₀.translateFormula false (I₀₁.relFormula S))) ?_
      simp only [I₀₁, mkDefinitionalInterp_relFormula]
      change T₂ ⊨ᵇ (ι.onFormula (relDefFormula S)).iff
        (ι.onFormula (I₁₀.translateFormula false (I₂₁.relFormula (ι.onRelation S))))
      rw [onFormula_relDefFormula]
      have hrl : ι.onFormula (I₁₀.translateFormula false (I₂₁.relFormula (ι.onRelation S))) =
          I₁₂.translateFormula false (I₂₁.relFormula (ι.onRelation S)) :=
        htr₁₀ false (I₂₁.relFormula (ι.onRelation S))
      rw [hrl]
      exact roundTrip_relDef_models_formula h₁ h₂ (ι.onRelation S)
  exact ⟨L₂₀, inferInstance, inferInstance, ComputableLanguage.ofFinite L₂₀, ι, T₂₀, hinj, heqv,
    hcons, hmodRed⟩

private def groupInfConstLang : Language.{0, 0} :=
  { Functions := fun n ↦ match n with
      | 0 => Language.group.Functions 0 ⊕ ℕ
      | n + 1 => Language.group.Functions (n + 1)
    Relations := Language.group.Relations }

private def groupToInfConstLHom : Language.group →ᴸ groupInfConstLang :=
  { onFunction := fun {n} f ↦ match n with
      | 0 => Sum.inl f
      | _ + 1 => f
    onRelation := fun {_} r ↦ r }

private lemma groupToInfConstLHom_injective : groupToInfConstLHom.Injective :=
  ⟨fun {n} f₁ f₂ h ↦ by cases n with | zero => exact Sum.inl.inj h | succ _ => exact h,
   fun {_} _ _ h ↦ h⟩

/-- Benchmark non-vacuity witness: expanding `FirstOrder.Language.Theory.group` (over finite
`Language.group`) to the infinite-signature language `groupInfConstLang` with countably many extra
constants equal to the identity reduces cleanly via `exists_finite_subtheory` to a finite
subsignature modeled by `ℤ`. -/
private theorem exists_finite_subtheory_nontrivial_witness :
    ∃ (L₁ : Language.{0, 0}) (T₁ : L₁.Theory)
      (L₂ : Language.{0, 0}) (T₂ : L₂.Theory) (_ : Infinite (Σ n, L₂.Functions n)),
      AreDefinitionallyEquivalent T₁ T₂ ∧
      ∃ (L₂₀ : Language.{0, 0}) (_ : Finite (Σ n, L₂₀.Functions n))
        (_ : Finite (Σ n, L₂₀.Relations n)) (_ : ComputableLanguage L₂₀)
        (ι : L₂₀ →ᴸ L₂) (T₂₀ : L₂₀.Theory),
        ι.Injective ∧ AreDefinitionallyEquivalent T₁ T₂₀ ∧
        ∃ (_ : L₂.Structure ℤ), ℤ ⊨ T₂ ∧ @Theory.Model L₂₀ ℤ (ι.reduct ℤ) T₂₀ := by
  let _ : Infinite (Σ n, groupInfConstLang.Functions n) :=
    Infinite.of_injective
      (fun k : ℕ ↦ (⟨0, (Sum.inr k : groupInfConstLang.Functions 0)⟩ :
        Σ n, groupInfConstLang.Functions n))
      fun a b h ↦ by
        obtain ⟨_, heq⟩ := Sigma.mk.inj_iff.mp h
        exact Sum.inr.inj (eq_of_heq heq)
  let idForm : Language.group.Formula (Fin 1) :=
    Term.var (Sum.inl 0) =' (1 : Language.group.Term (Fin 1 ⊕ Fin 0))
  let extraC (k : ℕ) : groupInfConstLang.Functions 0 := Sum.inr k
  let extraAx : groupInfConstLang.Theory :=
    { χ | ∃ k : ℕ, χ = BoundedFormula.all
      (Term.var (Sum.inr 0) =' Term.func (L := groupInfConstLang) (extraC k) Fin.elim0 ⇔
        relabelVars Sum.inr (groupToInfConstLHom.onFormula idForm)) }
  let T₂ : groupInfConstLang.Theory :=
    groupToInfConstLHom.onTheory Theory.group ∪ extraAx
  let oneZ : One ℤ := ⟨(0 : ℤ)⟩
  let invZ : Inv ℤ := ⟨Neg.neg⟩
  let mulZ : Mul ℤ := ⟨Add.add⟩
  let grpZ : _root_.Group ℤ := @_root_.Group.ofLeftAxioms ℤ mulZ invZ oneZ
    (fun a b c ↦ Int.add_assoc a b c)
    (fun a ↦ Int.zero_add a)
    (fun a ↦ Int.add_left_neg a)
  let instGrpZ : Language.group.Structure ℤ :=
    @TauCeti.Group.structureOfGroup ℤ oneZ invZ mulZ
  have hGrpZ : @Theory.Model Language.group ℤ instGrpZ Theory.group :=
    @TauCeti.Group.model_group ℤ grpZ
  let instZ : groupInfConstLang.Structure ℤ :=
    { funMap := fun {n} f x ↦ match n, f with
        | 0, Sum.inl f₀ => @Structure.funMap Language.group ℤ instGrpZ 0 f₀ x
        | 0, Sum.inr _ => (0 : ℤ)
        | m + 1, f₀ => @Structure.funMap Language.group ℤ instGrpZ (m + 1) f₀ x
      RelMap := fun {n} r ↦ @Structure.RelMap Language.group ℤ instGrpZ n r }
  let _ : groupInfConstLang.Structure ℤ := instZ
  have hExpZ : @LHom.IsExpansionOn Language.group groupInfConstLang groupToInfConstLHom
      ℤ instGrpZ instZ :=
    ⟨fun {n} _ _ ↦ by cases n <;> rfl, fun _ _ ↦ rfl⟩
  have hIdRealize : ∀ {M : Type} [S : Language.group.Structure M] (y : M),
      @Formula.Realize Language.group M S _ idForm ![y] ↔
        y = @Structure.funMap Language.group M S 0 TauCeti.Group.oneFunc ![] := fun {M} S y ↦ by
    dsimp only [idForm]
    rw [Formula.Realize, realize_bdEqual, Term.realize_var, TauCeti.Group.one_def,
      Language.Constants.term, Term.realize]
    have hs : (fun i : Fin 0 ↦ @Term.realize Language.group M S _ (Sum.elim ![y] default)
        ((default : Fin 0 → Language.group.Term (Fin 1 ⊕ Fin 0)) i)) = ![] :=
      Subsingleton.elim _ _
    rw [hs]; rfl
  have hZT₂ : ℤ ⊨ T₂ := by
    refine Theory.Model.union ?_ ?_
    · exact (@LHom.onTheory_model Language.group groupInfConstLang ℤ instGrpZ instZ
        groupToInfConstLHom hExpZ Theory.group).2 hGrpZ
    · rw [Theory.model_iff]
      rintro χ ⟨k, rfl⟩
      rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
      intro y
      rw [BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, Term.realize_var,
        Term.realize_func, realize_relabelVars]
      have hsnoc : (Sum.elim (default : Fin 0 → ℤ) (Fin.snoc default y) ∘ Sum.inr : Fin 1 → ℤ) =
          ![y] := by ext i; rw [Fin.eq_zero i]; rfl
      have hrhs : (groupToInfConstLHom.onFormula idForm).Realize
          (Sum.elim (default : Fin 0 → ℤ) (Fin.snoc default y) ∘ Sum.inr) ↔ y = 0 := by
        refine (Eq.to_iff (congrArg (groupToInfConstLHom.onFormula idForm).Realize hsnoc)).trans ?_
        let _ : Language.group.Structure ℤ := instGrpZ
        refine (LHom.realize_onFormula groupToInfConstLHom idForm).trans
          ((hIdRealize y).trans ?_)
        have hone := @TauCeti.Group.funMap_one ℤ oneZ invZ mulZ ![]
        exact Eq.to_iff (congrArg (y = ·) hone)
      exact hrhs.symm
  have hext : IsDefinitionalExtension groupToInfConstLHom Theory.group T₂ := by
    refine ⟨groupToInfConstLHom_injective, Set.subset_union_left,
      fun σ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun {n} f ↦ ?_, fun {n} R ↦ ?_⟩
    · rw [models_sentence_iff]
      intro M₀
      let S₀ : Language.group.Structure M₀ := inferInstance
      let e₀ : M₀ := @Structure.funMap Language.group M₀ S₀ 0 TauCeti.Group.oneFunc ![]
      let SM₀ : groupInfConstLang.Structure M₀ :=
        { funMap := fun {n} f x ↦ match n, f with
            | 0, Sum.inl f₀ => @Structure.funMap Language.group M₀ S₀ 0 f₀ x
            | 0, Sum.inr _ => e₀
            | m + 1, f₀ => @Structure.funMap Language.group M₀ S₀ (m + 1) f₀ x
          RelMap := fun {n} r ↦ @Structure.RelMap Language.group M₀ S₀ n r }
      let _ : groupInfConstLang.Structure M₀ := SM₀
      have _ : groupToInfConstLHom.IsExpansionOn M₀ :=
        ⟨fun {n} _ _ ↦ by cases n <;> rfl, fun _ _ ↦ rfl⟩
      have _ : M₀ ⊨ T₂ := by
        refine Theory.Model.union ((LHom.onTheory_model _ _).2 inferInstance) ?_
        rw [Theory.model_iff]
        rintro χ ⟨k, rfl⟩
        rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all]
        intro y
        rw [BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, Term.realize_var,
          Term.realize_func, realize_relabelVars]
        have hsnoc : (Sum.elim (default : Fin 0 → M₀) (Fin.snoc default y) ∘ Sum.inr : Fin 1 → M₀) =
            ![y] := by ext i; rw [Fin.eq_zero i]; rfl
        have hrhs : (groupToInfConstLHom.onFormula idForm).Realize
            (Sum.elim (default : Fin 0 → M₀) (Fin.snoc default y) ∘ Sum.inr) ↔ y = e₀ := by
          refine (Eq.to_iff
            (congrArg (groupToInfConstLHom.onFormula idForm).Realize hsnoc)).trans ?_
          exact (LHom.realize_onFormula groupToInfConstLHom idForm).trans (hIdRealize y)
        exact hrhs.symm
      exact (LHom.realize_onSentence M₀ _ σ).1 (h.realize_sentence M₀)
    · rw [models_sentence_iff]
      intro M''
      let _ : Language.group.Structure M'' := groupToInfConstLHom.reduct M''
      have _ : M'' ⊨ Theory.group :=
        (LHom.onTheory_model _ _).1 (M''.is_model.mono Set.subset_union_left)
      exact (LHom.realize_onSentence M'' _ σ).2 (h.realize_sentence M'')
    · cases n with
      | zero =>
        cases f with
        | inl f₀ =>
          refine ⟨funGraphFormula f₀, models_formula_iff.2 fun M'' v ↦ ?_⟩
          rw [Formula.realize_iff, onFormula_funGraphFormula]; rfl
        | inr k =>
          refine ⟨idForm.relabel (fun _ ↦ Sum.inr 0), models_formula_iff.2 fun M'' v ↦ ?_⟩
          have hax := M''.is_model.realize_of_mem _ (Set.mem_union_right _ ⟨k, rfl⟩)
          rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] at hax
          have hy := hax (v (Sum.inr 0))
          rw [BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, Term.realize_var,
            Term.realize_func, realize_relabelVars] at hy
          have hsnoc : (Sum.elim (default : Fin 0 → M'') (Fin.snoc default (v (Sum.inr 0))) ∘
              Sum.inr : Fin 1 → M'') = ![v (Sum.inr 0)] := by
            ext i; rw [Fin.eq_zero i]; rfl
          have hy' : (v (Sum.inr 0) = Structure.funMap (L := groupInfConstLang) (extraC k)
              Fin.elim0) ↔
              (groupToInfConstLHom.onFormula idForm).Realize ![v (Sum.inr 0)] := by
            have h0eq : (Fin.elim0 : Fin 0 → M'') = fun i ↦
                Term.realize (L := groupInfConstLang)
                  (Sum.elim (default : Empty → M'')
                    (Fin.snoc (default : Fin 0 → M'') (v (Sum.inr 0)))) (Fin.elim0 i) :=
              Subsingleton.elim _ _
            have hlhs : (v (Sum.inr 0) = Structure.funMap (L := groupInfConstLang) (extraC k)
                Fin.elim0) ↔
                (Sum.elim (default : Empty → M'')
                    (Fin.snoc (default : Fin 0 → M'') (v (Sum.inr 0))) (Sum.inr 0) =
                  Structure.funMap (L := groupInfConstLang) (extraC k) fun i ↦
                    Term.realize (L := groupInfConstLang)
                      (Sum.elim (default : Empty → M'')
                        (Fin.snoc (default : Fin 0 → M'') (v (Sum.inr 0)))) (Fin.elim0 i)) :=
              Eq.to_iff (congrArg (v (Sum.inr 0) = ·)
                (congrArg (Structure.funMap (L := groupInfConstLang) (extraC k)) h0eq))
            exact hlhs.trans (hy.trans
              (Eq.to_iff (congrArg (groupToInfConstLHom.onFormula idForm).Realize hsnoc)))
          rw [Formula.realize_iff]
          have hfg : (funGraphFormula (L := groupInfConstLang) (extraC k)).Realize v ↔
              Structure.funMap (L := groupInfConstLang) (extraC k) (v ∘ Sum.inl) = v (Sum.inr 0) :=
            realize_funGraphFormula_apply (L := groupInfConstLang) (extraC k) v
          have hsub2 : (groupToInfConstLHom.onFormula
              (idForm.relabel (fun _ ↦ Sum.inr 0))).Realize v ↔
              (groupToInfConstLHom.onFormula idForm).Realize ![v (Sum.inr 0)] := by
            let _ : Language.group.Structure M'' := groupToInfConstLHom.reduct M''
            rw [LHom.realize_onFormula, Formula.realize_relabel, LHom.realize_onFormula]
            refine Eq.to_iff (congrArg idForm.Realize ?_)
            ext i; rw [Fin.eq_zero i]; rfl
          have harg : (v ∘ Sum.inl : Fin 0 → M'') = Fin.elim0 := by ext i; exact i.elim0
          refine hfg.trans (_root_.Iff.trans ?_ (hy'.trans hsub2.symm))
          rw [harg]
          exact eq_comm
      | succ m =>
        let f₀ : Language.group.Functions (m + 1) := f
        refine ⟨funGraphFormula f₀, models_formula_iff.2 fun M'' v ↦ ?_⟩
        rw [Formula.realize_iff, onFormula_funGraphFormula (ι := groupToInfConstLHom) f₀]; rfl
    · exact R.elim
  have hdeqv : AreDefinitionallyEquivalent Theory.group T₂ :=
    ⟨groupInfConstLang, groupToInfConstLHom, LHom.id groupInfConstLang, T₂, hext,
      IsDefinitionalExtension.refl T₂⟩
  let _ : Finite (Σ n, Language.group.Functions n) := by
    have e : (Σ n, Language.group.Functions n) ≃ Fin 3 :=
      { toFun := fun ⟨n, f⟩ ↦ match n, f with
          | 0, .one => 0
          | 1, .inv => 1
          | 2, .mul => 2
        invFun := fun
          | 0 => ⟨0, .one⟩
          | 1 => ⟨1, .inv⟩
          | 2 => ⟨2, .mul⟩
        left_inv := fun ⟨n, f⟩ ↦ by cases f <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    exact Finite.of_equiv (Fin 3) e.symm
  let _ : Finite (Σ n, Language.group.Relations n) :=
    Finite.of_equiv Empty
      ⟨Empty.elim, fun ⟨_, r⟩ ↦ r.elim, fun x ↦ x.elim, fun ⟨_, r⟩ ↦ r.elim⟩
  obtain ⟨L₂₀, hfinF, hfinR, hcomp, ι, T₂₀, hinj, heqv, _, hmodRed⟩ := hdeqv.exists_finite_subtheory
  exact ⟨Language.group, Theory.group, groupInfConstLang, T₂, inferInstance, hdeqv,
    L₂₀, hfinF, hfinR, hcomp, ι, T₂₀, hinj, heqv, instZ, hZT₂, hmodRed ℤ⟩

/-- **Sharpness of finite-signature assumption**: the empty theory `∅ : infNullaryLanguage.Theory`
over the infinite nullary language `infNullaryLanguage` is not definitionally equivalent to any
theory `T₀ : L₀.Theory` over a finite signature `L₀`. -/
theorem exists_not_areDefinitionallyEquivalent_finite_signature :
    ∃ (L₁ : Language.{0, 0}) (T₁ : L₁.Theory),
      ∀ (L₀ : Language.{u, v}) [Finite (Σ n, L₀.Functions n)] [Finite (Σ n, L₀.Relations n)]
        (T₀ : L₀.Theory), ¬ AreDefinitionallyEquivalent T₁ T₀ := by
  classical
  refine ⟨infNullaryLanguage, ∅, fun L₀ _ _ T₀ ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ ↦ ?_⟩
  let toBool (S₀ : L₀.Structure Unit) : (Σ n, L₀.Relations n) → Bool :=
    fun ⟨n, R⟩ ↦ @decide (@Structure.RelMap L₀ Unit S₀ n R default) (Classical.propDecidable _)
  have htoBool_inj : Function.Injective toBool := by
    intro S₁ S₂ hEq
    refine Structure.ext (funext fun n ↦ funext fun f ↦ funext fun _ ↦ rfl)
      (funext fun n ↦ funext fun R ↦ funext fun x ↦ ?_)
    have hx : x = default := Subsingleton.elim x default
    subst hx
    have hb := congrFun hEq ⟨n, R⟩
    dsimp only [toBool] at hb
    rw [decide_eq_decide] at hb
    exact propext hb
  let _ : Finite (L₀.Structure Unit) := Finite.of_injective toBool htoBool_inj
  let mkStruct (k : ℕ) : infNullaryLanguage.Structure Unit :=
    { funMap := fun {_} f ↦ f.elim
      RelMap := fun {n} R _ ↦ match n, R with
        | 0, m => m = k
        | _ + 1, r => r.elim }
  let S₀ (k : ℕ) : L₀.Structure Unit :=
    @translatedStructure L₀ infNullaryLanguage L'' ι₂ ι₁ T₀ ∅ T'' h₂ h₁ Unit
      (mkStruct k) (@model_empty _ _ (mkStruct k)) inferInstance
  have hS₀_inj : Function.Injective S₀ := by
    intro k₁ k₂ hEq
    have hm₁ : @Theory.Model L₀ Unit (S₀ k₁) T₀ :=
      @translatedStructure_models L₀ infNullaryLanguage L'' ι₂ ι₁ T₀ ∅ T'' h₂ h₁ Unit
        (mkStruct k₁) (@model_empty _ _ (mkStruct k₁)) inferInstance
    have hm₂ : @Theory.Model L₀ Unit (S₀ k₂) T₀ :=
      @translatedStructure_models L₀ infNullaryLanguage L'' ι₂ ι₁ T₀ ∅ T'' h₂ h₁ Unit
        (mkStruct k₂) (@model_empty _ _ (mkStruct k₂)) inferInstance
    have hrt₁ : @translatedStructure infNullaryLanguage L₀ L'' ι₁ ι₂ ∅ T₀ T'' h₁ h₂ Unit
        (S₀ k₁) hm₁ inferInstance = mkStruct k₁ :=
      @translatedStructure_roundTrip L₀ infNullaryLanguage L'' ι₂ ι₁ T₀ ∅ T'' h₂ h₁ Unit
        (mkStruct k₁) (@model_empty _ _ (mkStruct k₁)) inferInstance
    have hrt₂ : @translatedStructure infNullaryLanguage L₀ L'' ι₁ ι₂ ∅ T₀ T'' h₁ h₂ Unit
        (S₀ k₂) hm₂ inferInstance = mkStruct k₂ :=
      @translatedStructure_roundTrip L₀ infNullaryLanguage L'' ι₂ ι₁ T₀ ∅ T'' h₂ h₁ Unit
        (mkStruct k₂) (@model_empty _ _ (mkStruct k₂)) inferInstance
    have hcongr : ∀ {inst₁ inst₂ : L₀.Structure Unit} (_ : inst₁ = inst₂)
        (m₁ : @Theory.Model L₀ Unit inst₁ T₀) (m₂ : @Theory.Model L₀ Unit inst₂ T₀),
        @translatedStructure infNullaryLanguage L₀ L'' ι₁ ι₂ ∅ T₀ T'' h₁ h₂ Unit
          inst₁ m₁ inferInstance =
        @translatedStructure infNullaryLanguage L₀ L'' ι₁ ι₂ ∅ T₀ T'' h₁ h₂ Unit
          inst₂ m₂ inferInstance := by
      rintro inst _ rfl m₁ _; rfl
    have hmk : mkStruct k₁ = mkStruct k₂ :=
      hrt₁.symm.trans ((hcongr hEq hm₁ hm₂).trans hrt₂)
    have hrel : @Structure.RelMap infNullaryLanguage Unit (mkStruct k₁) 0 k₁ default ↔
        @Structure.RelMap infNullaryLanguage Unit (mkStruct k₂) 0 k₁ default := by
      rw [hmk]
    exact hrel.mp rfl
  have _ : Infinite (L₀.Structure Unit) := Infinite.of_injective S₀ hS₀_inj
  exact @Fintype.false (L₀.Structure Unit) _ (Fintype.ofFinite _)

end

end Theory

end PaperLib.FirstOrder.Language
