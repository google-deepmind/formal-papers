module

public import PaperLib.ModelTheory.MultiSorted.QuantifierElimination

/-!
# Multi-Sorted Morleyization

This module develops the canonical **Morleyization** (`MSLanguage.morleyize`, `MSTheory.morleyize`)
of multi-sorted first-order languages and theories over an arbitrary sort type `S : Type w`
(allowing empty sort carriers unconditionally): `L.morleyize` expands `L` by an `n`-ary relation
symbol `morleyRel φ` for each formula `φ : L.MSFormula (IndexedVar σ)`. Every model of
`T.morleyize` coincides literally with the canonical expansion `morleyizeStructure L M` of its
`L`-reduct modeling `T`, every bounded `L.morleyize`-formula is `L.morleyDefTheory`-equivalent to
an atomic `L.morleyize`-formula (`exists_isAtomic_morleyDefTheory_iff`), `T.morleyize`
unconditionally enjoys `HasQuantifierElimination` and `IsModelComplete`, and elementary embeddings,
definable sets, `dcl`, and `acl` are preserved and reflected.

## Main declarations

- `FirstOrder.MSLanguage.finProfileList`, `FirstOrder.MSLanguage.finToBVarProfile`,
  `FirstOrder.MSLanguage.profileTupleToBVarVal`, `FirstOrder.MSLanguage.bvarValToProfileTuple`:
  canonical conversion between `Fin n → S` sort profiles and `BVar` bound-variable contexts.
- `FirstOrder.MSLanguage.morleyize`, `FirstOrder.MSLanguage.lhomMorleyize`,
  `FirstOrder.MSLanguage.isInjective_lhomMorleyize`, `FirstOrder.MSLanguage.morleyRel`,
  `FirstOrder.MSLanguage.morleyizeStructure`, `FirstOrder.MSLanguage.morleyDefAxiom`,
  `FirstOrder.MSLanguage.morleyDefTheory`, `FirstOrder.MSLanguage.MSTheory.morleyize`:
  Morleyized language, canonical expansion, defining biconditionals, and Morleyized theory.
- `FirstOrder.MSLanguage.morleyizeStructure_reduct_eq`,
  `FirstOrder.MSLanguage.models_morleyize_iff`,
  `FirstOrder.MSLanguage.exists_lhomMorleyize_iff`,
  `FirstOrder.MSLanguage.exists_isAtomic_morleyDefTheory_iff`,
  `FirstOrder.MSLanguage.MSTheory.hasQuantifierElimination_morleyize`,
  `FirstOrder.MSLanguage.MSTheory.isModelComplete_morleyize`,
  `FirstOrder.MSLanguage.elementaryEmbeddingEquivMorleyize`,
  `FirstOrder.MSLanguage.msDefinable_morleyize_iff`,
  `FirstOrder.MSLanguage.msDefinable₁_morleyize_iff`,
  `FirstOrder.MSLanguage.dcl_morleyize_eq`, `FirstOrder.MSLanguage.acl_morleyize_eq`:
  uniqueness of Morleyized expansions, atomic formula compression, unconditional quantifier
  elimination and model completeness, and invariance of elementary maps, definable sets, `dcl`, and
  `acl`.
- `FirstOrder.MSLanguage.exists_nontrivial_models_morleyize`,
  `FirstOrder.MSLanguage.exists_nontrivial_not_models_morleyDefTheory`: positive and negative
  witnesses on nontrivial sort and structure carriers.
-/

@[expose] public section

section Morleyization

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v w w₁ w₂ z₁

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w}

/-- Converts a sort profile `σ : Fin n → S` into the list `[σ 0, …, σ (n - 1)]`. -/
def finProfileList : ∀ {n : ℕ}, (Fin n → S) → List S
  | 0, _ => []
  | _ + 1, σ => σ 0 :: finProfileList (fun i ↦ σ i.succ)

/-- Definitional unfolding of `finProfileList`. -/
lemma finProfileList_def {n : ℕ} (σ : Fin n → S) :
    finProfileList σ =
      (match n, σ with
       | 0, _ => []
       | _ + 1, σ => σ 0 :: finProfileList (fun i ↦ σ i.succ)) := by
  cases n <;> rfl

/-- The sort list of an empty sort profile `Fin 0 → S` is `[]`. -/
@[simp, grind =] lemma finProfileList_zero (σ : Fin 0 → S) :
    finProfileList σ = [] := rfl

/-- The sort list of a nonempty profile `σ : Fin (n + 1) → S` splits as `σ 0` followed by the tail
profile. -/
@[simp, grind =] lemma finProfileList_succ {n : ℕ} (σ : Fin (n + 1) → S) :
    finProfileList σ = σ 0 :: finProfileList (fun i ↦ σ i.succ) := rfl

/-- Canonical bound variable in `BVar (finProfileList σ) (σ i)` at position `i : Fin n`. -/
def finToBVarProfile : ∀ {n : ℕ} {σ : Fin n → S} (i : Fin n), BVar (finProfileList σ) (σ i)
  | _ + 1, _, ⟨0, _⟩ => .zero
  | _ + 1, σ, ⟨i + 1, hi⟩ =>
    .succ (finToBVarProfile (σ := fun j ↦ σ j.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

/-- Definitional unfolding of `finToBVarProfile`. -/
lemma finToBVarProfile_def {n : ℕ} {σ : Fin n → S} (i : Fin n) :
    finToBVarProfile (σ := σ) i =
      (match n, σ, i with
       | _ + 1, _, ⟨0, _⟩ => .zero
       | _ + 1, σ, ⟨k + 1, hk⟩ =>
         .succ (finToBVarProfile (σ := fun j ↦ σ j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩)) := by
  rcases n with _ | n
  · exact i.elim0
  · rcases i with ⟨_ | k, _⟩ <;> rfl

/-- Index `0` maps to `BVar.zero` under `finToBVarProfile`. -/
@[simp, grind =] lemma finToBVarProfile_zero {n : ℕ} {σ : Fin (n + 1) → S} :
    finToBVarProfile (σ := σ) 0 = .zero := rfl

/-- Successor index `j.succ` shifts the tail bound variable under `finToBVarProfile`. -/
@[simp, grind =] lemma finToBVarProfile_succ {n : ℕ} {σ : Fin (n + 1) → S} (j : Fin n) :
    finToBVarProfile (σ := σ) j.succ =
      .succ (finToBVarProfile (σ := fun k ↦ σ k.succ) j) := rfl

/-- Evaluates a `finProfileList σ` bound-variable context along a dependent tuple
`xs : ∀ i : Fin n, M (σ i)`. -/
def profileTupleToBVarVal {M : S → Type w₁} :
    ∀ {n : ℕ} {σ : Fin n → S}, (∀ i : Fin n, M (σ i)) → ∀ r, BVar (finProfileList σ) r → M r
  | 0, _, _, _, u => nomatch u
  | _ + 1, _, xs, _, .zero => xs 0
  | _ + 1, σ, xs, r, .succ w =>
    profileTupleToBVarVal (σ := fun i ↦ σ i.succ) (fun i ↦ xs i.succ) r w

/-- Definitional unfolding of `profileTupleToBVarVal`. -/
lemma profileTupleToBVarVal_def {M : S → Type w₁} {n : ℕ} {σ : Fin n → S}
    (xs : ∀ i : Fin n, M (σ i)) (r : S) (u : BVar (finProfileList σ) r) :
    profileTupleToBVarVal xs r u =
      (match n, σ, xs, u with
       | 0, _, _, u => nomatch u
       | _ + 1, _, xs, .zero => xs 0
       | _ + 1, σ, xs, .succ w =>
         profileTupleToBVarVal (σ := fun i ↦ σ i.succ) (fun i ↦ xs i.succ) r w) := by
  rcases n with _ | n
  · nomatch u
  · cases u <;> rfl

/-- Evaluating `profileTupleToBVarVal xs` at `BVar.zero` yields `xs 0`. -/
@[simp, grind =] lemma profileTupleToBVarVal_zero {M : S → Type w₁} {n : ℕ}
    {σ : Fin (n + 1) → S} (xs : ∀ i : Fin (n + 1), M (σ i)) :
    profileTupleToBVarVal xs (σ 0) .zero = xs 0 := rfl

/-- Evaluating `profileTupleToBVarVal xs` at `BVar.succ w` evaluates the tail tuple at `w`. -/
@[simp, grind =] lemma profileTupleToBVarVal_succ {M : S → Type w₁} {n : ℕ}
    {σ : Fin (n + 1) → S} (xs : ∀ i : Fin (n + 1), M (σ i)) (r : S)
    (w : BVar (finProfileList (fun i ↦ σ i.succ)) r) :
    profileTupleToBVarVal xs r (.succ w) =
      profileTupleToBVarVal (σ := fun i ↦ σ i.succ) (fun i ↦ xs i.succ) r w := rfl

/-- Evaluating `profileTupleToBVarVal xs` at `finToBVarProfile i` recovers `xs i`. -/
@[simp, grind =] lemma profileTupleToBVarVal_finToBVarProfile {M : S → Type w₁} :
    ∀ {n : ℕ} {σ : Fin n → S} (xs : ∀ i : Fin n, M (σ i)) (i : Fin n),
      profileTupleToBVarVal xs (σ i) (finToBVarProfile i) = xs i
  | _ + 1, _, _, ⟨0, _⟩ => rfl
  | _ + 1, σ, xs, ⟨i + 1, hi⟩ =>
    profileTupleToBVarVal_finToBVarProfile (σ := fun j ↦ σ j.succ) (fun j ↦ xs j.succ)
      ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Extracts a dependent tuple `∀ i : Fin n, M (σ i)` from a `BVar (finProfileList σ)` valuation. -/
def bvarValToProfileTuple {M : S → Type w₁} {n : ℕ} {σ : Fin n → S}
    (ys : ∀ r, BVar (finProfileList σ) r → M r) (i : Fin n) : M (σ i) :=
  ys (σ i) (finToBVarProfile i)

/-- Definitional unfolding of `bvarValToProfileTuple`. -/
lemma bvarValToProfileTuple_def {M : S → Type w₁} {n : ℕ} {σ : Fin n → S}
    (ys : ∀ r, BVar (finProfileList σ) r → M r) :
    bvarValToProfileTuple ys = fun i ↦ ys (σ i) (finToBVarProfile i) := rfl

/-- Evaluation of `bvarValToProfileTuple ys` at coordinate `i`. -/
@[simp, grind =] lemma bvarValToProfileTuple_apply {M : S → Type w₁} {n : ℕ} {σ : Fin n → S}
    (ys : ∀ r, BVar (finProfileList σ) r → M r) (i : Fin n) :
    bvarValToProfileTuple ys i = ys (σ i) (finToBVarProfile i) := rfl

/-- `bvarValToProfileTuple` is a left inverse to `profileTupleToBVarVal`. -/
@[simp, grind =] lemma bvarValToProfileTuple_profileTupleToBVarVal {M : S → Type w₁} {n : ℕ}
    {σ : Fin n → S} (xs : ∀ i : Fin n, M (σ i)) :
    bvarValToProfileTuple (profileTupleToBVarVal xs) = xs :=
  funext fun i ↦ profileTupleToBVarVal_finToBVarProfile xs i

/-- The *Morleyization* `L.morleyize` of a multi-sorted language `L : MSLanguage S`, retaining the
function symbols of `L` and adding an `n`-ary relation symbol `Sum.inr φ` of sort profile
`σ : Fin n → S` for each formula `φ : L.MSFormula (IndexedVar σ)`. -/
def morleyize (L : MSLanguage.{u, v, w} S) : MSLanguage.{u, max u v w, w} S where
  Functions := L.Functions
  Relations n σ := L.Relations n σ ⊕ L.MSFormula (IndexedVar σ)

/-- Definitional unfolding of `MSLanguage.morleyize`. -/
lemma morleyize_def (L : MSLanguage.{u, v, w} S) :
    L.morleyize = ⟨L.Functions, fun n σ ↦ L.Relations n σ ⊕ L.MSFormula (IndexedVar σ)⟩ := rfl

/-- Function symbols of `L.morleyize` coincide with those of `L`. -/
@[simp, grind =] lemma morleyize_functions (L : MSLanguage.{u, v, w} S)
    (n : ℕ) (σ : Fin n → S) (s : S) :
    L.morleyize.Functions n σ s = L.Functions n σ s := rfl

/-- Relation symbols of `L.morleyize` are `L`-relations disjointly united with `L`-formulas over
`IndexedVar σ`. -/
@[simp, grind =] lemma morleyize_relations (L : MSLanguage.{u, v, w} S)
    (n : ℕ) (σ : Fin n → S) :
    L.morleyize.Relations n σ = (L.Relations n σ ⊕ L.MSFormula (IndexedVar σ)) := rfl

/-- Canonical language inclusion `L →ᴸ L.morleyize`. -/
@[simps] def lhomMorleyize (L : MSLanguage.{u, v, w} S) : L →ᴸ L.morleyize where
  onFunction f := f
  onRelation R := Sum.inl R

/-- Definitional unfolding of `lhomMorleyize`. -/
lemma lhomMorleyize_def (L : MSLanguage.{u, v, w} S) :
    L.lhomMorleyize = ⟨fun f ↦ f, fun R ↦ Sum.inl R⟩ := rfl

/-- The canonical inclusion `L →ᴸ L.morleyize` is injective on function and relation symbols. -/
theorem isInjective_lhomMorleyize (L : MSLanguage.{u, v, w} S) :
    L.lhomMorleyize.IsInjective :=
  ⟨fun {_ _ _} ↦ Function.injective_id, fun {_ _} ↦ Sum.inl_injective⟩

/-- The Morley relation symbol `R_φ` in `L.morleyize` attached to
`φ : L.MSFormula (IndexedVar σ)`. -/
def morleyRel {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S}
    (φ : L.MSFormula (IndexedVar σ)) : L.morleyize.Relations n σ :=
  Sum.inr φ

/-- Definitional unfolding of `morleyRel`. -/
lemma morleyRel_def {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S}
    (φ : L.MSFormula (IndexedVar σ)) : morleyRel φ = Sum.inr φ := rfl

/-- `morleyRel` is injective on formulas of a fixed sort profile `σ`. -/
@[simp, grind =] lemma morleyRel_inj {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S}
    {φ ψ : L.MSFormula (IndexedVar σ)} :
    morleyRel φ = morleyRel ψ ↔ φ = ψ := (Sum.inr.injEq φ ψ).to_iff

/-- Canonical expansion of any multi-sorted `L`-structure `M` to an `L.morleyize`-structure,
interpreting each Morley relation symbol `morleyRel φ` by `φ.Realize` via `IndexedVar.equivPi`. -/
@[instance_reducible] def morleyizeStructure (L : MSLanguage.{u, v, w} S) (M : S → Type w₁)
    [L.MSStructure M] : L.morleyize.MSStructure M where
  funMap f xs := MSStructure.funMap (L := L) f xs
  relMap {_ σ} sym :=
    match sym with
    | Sum.inl R => MSStructure.relMap (L := L) R
    | Sum.inr φ => { xs | MSFormula.Realize (M := M) φ ((IndexedVar.equivPi σ M).symm xs) }

/-- Definitional unfolding of `morleyizeStructure`. -/
lemma morleyizeStructure_def (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) [L.MSStructure M] :
    morleyizeStructure L M =
      { funMap := fun f xs ↦ MSStructure.funMap (L := L) f xs
        relMap := fun {_ σ} sym ↦
          match sym with
          | Sum.inl R => MSStructure.relMap (L := L) R
          | Sum.inr φ =>
            { xs | MSFormula.Realize (M := M) φ ((IndexedVar.equivPi σ M).symm xs) } } := rfl

/-- Function interpretation in `morleyizeStructure L M` coincides with that of `M`. -/
@[simp, grind =] lemma morleyizeStructure_funMap {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
    (xs : ∀ i, M (σ i)) :
    @MSStructure.funMap S L.morleyize M (morleyizeStructure L M) n σ s f xs =
      MSStructure.funMap (L := L) f xs := rfl

/-- Interpretation of an original `L`-relation `Sum.inl R` in `morleyizeStructure L M`. -/
@[simp, grind =] lemma mem_morleyizeStructure_relMap_inl {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
    (xs : ∀ i, M (σ i)) :
    xs ∈ @MSStructure.relMap S L.morleyize M (morleyizeStructure L M) n σ (Sum.inl R) ↔
      xs ∈ MSStructure.relMap (L := L) R := Iff.rfl

/-- Interpretation of a Morley relation symbol `morleyRel φ` in `morleyizeStructure L M`. -/
@[simp, grind =] lemma mem_morleyizeStructure_relMap_morleyRel {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {n : ℕ} {σ : Fin n → S}
    (φ : L.MSFormula (IndexedVar σ)) (xs : ∀ i, M (σ i)) :
    xs ∈ @MSStructure.relMap S L.morleyize M (morleyizeStructure L M) n σ (morleyRel φ) ↔
      MSFormula.Realize (M := M) φ ((IndexedVar.equivPi σ M).symm xs) := Iff.rfl

/-- `morleyizeStructure L M` is an expansion of `M` along `L.lhomMorleyize`. -/
lemma isExpansionOn_morleyizeStructure (L : MSLanguage.{u, v, w} S) (M : S → Type w₁)
    [L.MSStructure M] :
    @LHom.IsExpansionOn S L L.morleyize L.lhomMorleyize M _ (morleyizeStructure L M) :=
  @LHom.IsExpansionOn.mk S L L.morleyize L.lhomMorleyize M _ (morleyizeStructure L M)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl)

/-- The `L`-reduct of `morleyizeStructure L M` along `L.lhomMorleyize` equals the original
`L`-structure on `M`. -/
@[simp] lemma reduct_morleyizeStructure (L : MSLanguage.{u, v, w} S) (M : S → Type w₁)
    [L.MSStructure M] :
    @LHom.reduct S L L.morleyize L.lhomMorleyize M (morleyizeStructure L M) =
      ‹L.MSStructure M› := by
  refine MSStructure.ext ?_ ?_
  · funext _ _ _ _ _; rfl
  · funext _ _ _; rfl

/-- Defining biconditional sentence `∀ x₀ … x_{n-1}, R_φ(x) ↔ φ(x)` in `L.morleyize` for an open
formula `φ : L.MSFormula (IndexedVar σ)`. -/
def morleyDefAxiom {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S}
    (φ : L.MSFormula (IndexedVar σ)) : L.morleyize.MSSentence :=
  let Δ := finProfileList σ
  let lhs : L.morleyize.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ []) :=
    .rel (morleyRel φ) (fun i ↦ .var (Sum.inr (BVar.inlAppend (finToBVarProfile i))))
  let rhs : L.morleyize.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ []) :=
    (L.lhomMorleyize.onBoundedFormula φ).mapVars fun ⦃_⦄ x ↦
      x.elim (fun v ↦ match v with | .mk i => Sum.inr (BVar.inlAppend (finToBVarProfile i)))
        fun u ↦ nomatch u
  (lhs ⇔ rhs).alls Δ

/-- Definitional unfolding of `morleyDefAxiom`. -/
lemma morleyDefAxiom_def {L : MSLanguage.{u, v, w} S} {n : ℕ} {σ : Fin n → S}
    (φ : L.MSFormula (IndexedVar σ)) :
    morleyDefAxiom φ =
      (MSBoundedFormula.iff
        (.rel (morleyRel φ) (fun i ↦ .var (Sum.inr (BVar.inlAppend (finToBVarProfile i)))))
        ((L.lhomMorleyize.onBoundedFormula φ).mapVars fun ⦃_⦄ x ↦
          x.elim (fun v ↦ match v with | .mk i => Sum.inr (BVar.inlAppend (finToBVarProfile i)))
            fun u ↦ nomatch u)).alls
        (finProfileList σ) := rfl

/-- Satisfaction of the defining axiom `morleyDefAxiom φ` in an `L.morleyize`-structure `M` states
that `morleyRel φ` is interpreted by the satisfaction predicate of `φ` on the `L`-reduct. -/
@[grind =] lemma realize_morleyDefAxiom_iff {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [instM : L.morleyize.MSStructure M] {n : ℕ} {σ : Fin n → S}
    (φ : L.MSFormula (IndexedVar σ)) :
    M ⊨ morleyDefAxiom φ ↔
      ∀ xs : (∀ i : Fin n, M (σ i)),
        xs ∈ MSStructure.relMap (L := L.morleyize) (M := M) (morleyRel φ) ↔
          @MSFormula.Realize S L M (L.lhomMorleyize.reduct M) _ φ
            ((IndexedVar.equivPi σ M).symm xs) := by
  let _ : L.MSStructure M := L.lhomMorleyize.reduct M
  have _ : L.lhomMorleyize.IsExpansionOn M :=
    @LHom.isExpansionOn_reduct S L L.morleyize L.lhomMorleyize M instM
  rw [morleyDefAxiom_def, MSSentence.realize_iff, MSBoundedFormula.realize_alls]
  have hrhs : ∀ ys : (∀ r, BVar (finProfileList σ) r → M r),
      (((L.lhomMorleyize.onBoundedFormula φ).mapVars fun ⦃_⦄ x ↦
          x.elim (fun v ↦ match v with | .mk i => Sum.inr (BVar.inlAppend (finToBVarProfile i)))
            fun u ↦ nomatch u).Realize
          (fun _ ↦ Empty.elim)
          (fun ⦃s⦄ u ↦ BVar.appendVals ys (fun _ w ↦ BVar.elimNil w) s u)) ↔
        @MSFormula.Realize S L M (L.lhomMorleyize.reduct M) _ φ
          ((IndexedVar.equivPi σ M).symm (bvarValToProfileTuple ys)) := by
    intro ys
    rw [MSBoundedFormula.realize_mapVars, L.lhomMorleyize.realize_onBoundedFormula]
    refine Eq.to_iff (congrArg₂ (@MSBoundedFormula.Realize S L M (L.lhomMorleyize.reduct M) _ [] φ)
      ?_ (funext fun _ ↦ funext fun u ↦ nomatch u))
    funext r v; cases v with | mk i => simp
  have hlhs : ∀ ys : (∀ r, BVar (finProfileList σ) r → M r),
      (MSBoundedFormula.rel (morleyRel φ)
        (fun i ↦ MSTerm.var (Sum.inr (BVar.inlAppend (finToBVarProfile i))))).Realize
        (fun _ ↦ Empty.elim)
        (fun ⦃s⦄ u ↦ BVar.appendVals ys (fun _ w ↦ BVar.elimNil w) s u) ↔
        bvarValToProfileTuple ys ∈
          MSStructure.relMap (L := L.morleyize) (M := M) (morleyRel φ) := by
    intro ys
    rw [MSBoundedFormula.realize_rel]
    exact Eq.to_iff (congrArg (· ∈ MSStructure.relMap (morleyRel φ))
      (funext fun i ↦ by simp))
  refine ⟨fun hall xs ↦ ?_, fun hxs ys ↦ ?_⟩
  · have h := hall (profileTupleToBVarVal xs)
    rw [MSBoundedFormula.realize_iff, hlhs, hrhs, bvarValToProfileTuple_profileTupleToBVarVal] at h
    exact h
  · rw [MSBoundedFormula.realize_iff, hlhs, hrhs]
    exact hxs (bvarValToProfileTuple ys)

/-- Theory of all Morley defining biconditionals in `L.morleyize`. -/
def morleyDefTheory (L : MSLanguage.{u, v, w} S) : L.morleyize.MSTheory :=
  { ξ | ∃ (n : ℕ) (σ : Fin n → S) (φ : L.MSFormula (IndexedVar σ)), ξ = morleyDefAxiom φ }

/-- Definitional unfolding of `morleyDefTheory`. -/
lemma morleyDefTheory_def (L : MSLanguage.{u, v, w} S) :
    L.morleyDefTheory =
      { ξ | ∃ (n : ℕ) (σ : Fin n → S) (φ : L.MSFormula (IndexedVar σ)),
          ξ = morleyDefAxiom φ } := rfl

/-- Membership characterization for `L.morleyDefTheory`. -/
@[grind =] lemma mem_morleyDefTheory_iff {L : MSLanguage.{u, v, w} S}
    {ξ : L.morleyize.MSSentence} :
    ξ ∈ L.morleyDefTheory ↔
      ∃ (n : ℕ) (σ : Fin n → S) (φ : L.MSFormula (IndexedVar σ)), ξ = morleyDefAxiom φ := Iff.rfl

/-- The Morleyized theory `T.morleyize : L.morleyize.MSTheory` extending
`L.lhomMorleyize.onTheory T` by `L.morleyDefTheory`. -/
def MSTheory.morleyize {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) : L.morleyize.MSTheory :=
  L.lhomMorleyize.onTheory T ∪ L.morleyDefTheory

/-- Definitional unfolding of `MSTheory.morleyize`. -/
lemma MSTheory.morleyize_def {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) :
    T.morleyize = L.lhomMorleyize.onTheory T ∪ L.morleyDefTheory := rfl

/-- Membership characterization for `T.morleyize`. -/
@[simp, grind =] lemma MSTheory.mem_morleyize_iff {L : MSLanguage.{u, v, w} S} {T : L.MSTheory}
    {ξ : L.morleyize.MSSentence} :
    ξ ∈ T.morleyize ↔ ξ ∈ L.lhomMorleyize.onTheory T ∨ ξ ∈ L.morleyDefTheory := Iff.rfl

/-- Every canonical Morley expansion `morleyizeStructure L M` satisfies `L.morleyDefTheory`. -/
theorem models_morleyDefTheory_morleyizeStructure (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] :
    @MSTheory.Models S L.morleyize M (morleyizeStructure L M) L.morleyDefTheory := by
  rintro _ ⟨n, σ, φ, rfl⟩
  let _ : L.morleyize.MSStructure M := morleyizeStructure L M
  rw [realize_morleyDefAxiom_iff, reduct_morleyizeStructure]
  exact fun _ ↦ Iff.rfl

/-- Uniqueness of the Morleyized expansion: every `L.morleyize`-structure `M` satisfying
`L.morleyDefTheory` is literally equal to `morleyizeStructure L M` over its `L`-reduct. -/
theorem morleyizeStructure_reduct_eq {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [instM : L.morleyize.MSStructure M] (hdef : M ⊨ L.morleyDefTheory) :
    @morleyizeStructure S L M (L.lhomMorleyize.reduct M) = instM := by
  refine MSStructure.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl) ?_
  funext n σ sym
  cases sym with
  | inl R => rfl
  | inr φ =>
    ext xs
    have hax := (realize_morleyDefAxiom_iff φ).mp (hdef _ ⟨n, σ, φ, rfl⟩) xs
    exact (@mem_morleyizeStructure_relMap_morleyRel S L M (L.lhomMorleyize.reduct M)
      n σ φ xs).trans hax.symm

/-- An `L.morleyize`-structure `M` models `T.morleyize` if and only if its `L`-reduct models `T` and
`instM` coincides with `morleyizeStructure L M` over that reduct. -/
theorem models_morleyize_iff {L : MSLanguage.{u, v, w} S} {T : L.MSTheory}
    {M : S → Type w₁} [instM : L.morleyize.MSStructure M] :
    M ⊨ T.morleyize ↔
      (@MSTheory.Models S L M (L.lhomMorleyize.reduct M) T) ∧
        @morleyizeStructure S L M (L.lhomMorleyize.reduct M) = instM := by
  let _ : L.MSStructure M := L.lhomMorleyize.reduct M
  have _ : L.lhomMorleyize.IsExpansionOn M :=
    @LHom.isExpansionOn_reduct S L L.morleyize L.lhomMorleyize M instM
  rw [MSTheory.morleyize_def, MSTheory.models_union, L.lhomMorleyize.models_onTheory]
  refine and_congr_right fun _ ↦ ⟨morleyizeStructure_reduct_eq, fun heq ↦ ?_⟩
  rw [← heq]
  exact models_morleyDefTheory_morleyizeStructure L M

private def demorleyizeTerm {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} :
    ∀ {s : S}, L.morleyize.MSTerm α s → L.MSTerm α s
  | _, .var a => .var a
  | _, .func f ts => .func f (fun i ↦ demorleyizeTerm (ts i))

private lemma realize_demorleyizeTerm {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] {α : S → Type z₁} (v : ∀ s, α s → M s) {s : S}
    (t : L.morleyize.MSTerm α s) :
    (demorleyizeTerm t).realize (M := M) v =
      @MSTerm.realize S L.morleyize M (morleyizeStructure L M) α v s t := by
  let _ : L.morleyize.MSStructure M := morleyizeStructure L M
  induction t with
  | var => rfl
  | func f ts ih => exact congrArg (MSStructure.funMap (L := L) f) (funext ih)

private def demorleyizeBoundedFormula {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} :
    ∀ {Γ : List S}, L.morleyize.MSBoundedFormula α Γ → L.MSBoundedFormula α Γ
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (demorleyizeTerm t₁) (demorleyizeTerm t₂)
  | _, .rel (Sum.inl R) ts => .rel R (fun i ↦ demorleyizeTerm (ts i))
  | Γ, .rel (Sum.inr ψ) ts =>
    let ψ_sh : L.MSBoundedFormula (fun r ↦ α r ⊕ BVar Γ r) [] :=
      ψ.subst fun ⦃_⦄ v ↦ match v with | .mk i => demorleyizeTerm (ts i)
    ψ_sh.mapVars fun ⦃_⦄ x ↦ match x with | Sum.inl y => y | Sum.inr u => nomatch u
  | _, .imp φ₁ φ₂ => .imp (demorleyizeBoundedFormula φ₁) (demorleyizeBoundedFormula φ₂)
  | _, .all s φ => .all s (demorleyizeBoundedFormula φ)

private lemma realize_demorleyizeBoundedFormula {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {α : S → Type z₁} (v : ∀ s, α s → M s)
    {Γ : List S} (φ : L.morleyize.MSBoundedFormula α Γ) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (demorleyizeBoundedFormula φ).Realize (M := M) v xs ↔
      @MSBoundedFormula.Realize S L.morleyize M (morleyizeStructure L M) α Γ φ v xs := by
  let _ : L.morleyize.MSStructure M := morleyizeStructure L M
  induction φ with
  | falsum => exact ⟨False.elim, False.elim⟩
  | equal t₁ t₂ =>
    dsimp only [demorleyizeBoundedFormula]
    rw [MSBoundedFormula.realize_equal, MSBoundedFormula.realize_equal,
      realize_demorleyizeTerm, realize_demorleyizeTerm]
  | @rel Γ' n σ sym ts =>
    rw [MSBoundedFormula.realize_rel]
    cases sym with
    | inl R =>
      dsimp only [demorleyizeBoundedFormula]
      rw [MSBoundedFormula.realize_rel, mem_morleyizeStructure_relMap_inl]
      simp only [realize_demorleyizeTerm]
    | inr ψ =>
      dsimp only [demorleyizeBoundedFormula]
      rw [MSBoundedFormula.realize_mapVars, MSBoundedFormula.realize_subst]
      have hsym : (Sum.inr ψ : L.morleyize.Relations n σ) = morleyRel ψ := rfl
      rw [hsym, mem_morleyizeStructure_relMap_morleyRel, MSFormula.realize_iff]
      refine Eq.to_iff (congrArg₂ (@MSBoundedFormula.Realize S L M _ _ [] ψ) ?_
        (funext fun _ ↦ funext fun u ↦ nomatch u))
      funext r z; cases z with | mk i => exact realize_demorleyizeTerm _ (ts i)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ xs) (ih₂ xs)
  | all s _ ih =>
    simp only [demorleyizeBoundedFormula, MSBoundedFormula.realize_all]
    exact forall_congr' fun a ↦ ih (BVar.cons a xs)

/-- Every `L.morleyize`-bounded formula `φ` over `{α : S → Type z₁}` is `L.morleyDefTheory`-
equivalent to the `L.lhomMorleyize`-image of a bounded `L`-formula. -/
theorem exists_lhomMorleyize_iff {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {Γ : List S}
    (φ : L.morleyize.MSBoundedFormula α Γ) :
    ∃ ψ : L.MSBoundedFormula α Γ,
      L.morleyDefTheory.IffBoundedFormula φ (L.lhomMorleyize.onBoundedFormula ψ) := by
  refine ⟨demorleyizeBoundedFormula φ, fun M instM hdef v xs ↦ ?_⟩
  let instL : L.MSStructure M := L.lhomMorleyize.reduct M
  have heq := morleyizeStructure_reduct_eq hdef
  let _ := instM
  rw [MSBoundedFormula.realize_iff]
  have h1 : @MSBoundedFormula.Realize S L.morleyize M instM α Γ φ v xs ↔
      @MSBoundedFormula.Realize S L M instL α Γ (demorleyizeBoundedFormula φ) v xs := by
    rw [← heq]
    exact (@realize_demorleyizeBoundedFormula S L M instL α v Γ φ xs).symm
  have _ : @LHom.IsExpansionOn S L L.morleyize L.lhomMorleyize M instL instM :=
    @LHom.isExpansionOn_reduct S L L.morleyize L.lhomMorleyize M instM
  exact h1.trans (L.lhomMorleyize.realize_onBoundedFormula
    (demorleyizeBoundedFormula φ) v xs).symm

private lemma exists_isAtomic_morleyAtomize {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} (ψ : L.MSBoundedFormula α Γ) :
    ∃ χ : L.morleyize.MSBoundedFormula α Γ, χ.IsAtomic ∧
      ∀ (M : S → Type w₁) [L.MSStructure M] (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s),
        @MSBoundedFormula.Realize S L.morleyize M (morleyizeStructure L M) α Γ χ v xs ↔
          ψ.Realize (M := M) v xs := by
  let ψ_sh : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s) := ψ.mapVars fun ⦃_⦄ x ↦ Sum.inl x
  obtain ⟨Δ, g, ψ₀, hψ₀_eq⟩ := MSBoundedFormula.exists_bvar_relabelFree ψ_sh
  let σ : Fin Δ.length → S := fun i ↦ (BVar.finToSigma Δ i).1
  let ψ_idx : L.MSFormula (IndexedVar σ) :=
    ψ₀.relabelFree fun ⦃r⦄ u ↦
      let idx := BVar.sigmaToFin ⟨r, u⟩
      have h : σ idx = r := congrArg Sigma.fst ((BVar.sigmaEquivFin Δ).left_inv ⟨r, u⟩)
      h ▸ IndexedVar.mk idx
  refine ⟨.rel (morleyRel ψ_idx) (fun i ↦ .var (@g (σ i) (BVar.finToSigma Δ i).2)),
    MSBoundedFormula.isAtomic_rel _ _, fun M _ v xs ↦ ?_⟩
  let _ : L.morleyize.MSStructure M := morleyizeStructure L M
  rw [MSBoundedFormula.realize_rel, mem_morleyizeStructure_relMap_morleyRel,
    MSFormula.realize_iff]
  simp only [MSTerm.realize_var]
  dsimp only [ψ_idx]
  rw [MSBoundedFormula.realize_relabelFree]
  have h1 : ψ.Realize v xs ↔
      MSBoundedFormula.Realize ψ_sh (fun s ↦ Sum.elim (v s) (@xs s)) BVar.elimNil := by
    dsimp only [ψ_sh]; rw [MSBoundedFormula.realize_mapVars]; rfl
  rw [h1, hψ₀_eq, MSBoundedFormula.realize_relabelFree]
  refine Eq.to_iff (congrArg₂ ψ₀.Realize ?_ rfl)
  funext r u
  have hgen : ∀ (idx : Fin Δ.length) (heq : BVar.finToSigma Δ idx = ⟨r, u⟩) (hσ : σ idx = r),
      ((IndexedVar.equivPi σ M).symm
        (fun i ↦ Sum.elim (v (σ i)) (@xs (σ i)) (@g (σ i) (BVar.finToSigma Δ i).2))) r
        (hσ ▸ IndexedVar.mk idx) =
      Sum.elim (v r) (@xs r) (@g r u) := by
    intro idx heq hσ
    have hf : (⟨σ idx, (BVar.finToSigma Δ idx).2⟩ : Σ s, BVar Δ s) = ⟨r, u⟩ := heq
    rcases Sigma.mk.inj_iff.mp hf with ⟨hr_eq, hu_heq⟩
    subst hr_eq; cases eq_of_heq hu_heq; rfl
  exact hgen (BVar.sigmaToFin ⟨r, u⟩) ((BVar.sigmaEquivFin Δ).left_inv ⟨r, u⟩) _

/-- **Atomic Compression under Morleyization**: every bounded `L.morleyize`-formula `φ` over an
arbitrary variable family `{α : S → Type z₁}` is `L.morleyDefTheory`-equivalent to an atomic
(hence quantifier-free) `L.morleyize`-bounded formula `ψ`. -/
theorem exists_isAtomic_morleyDefTheory_iff {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} (φ : L.morleyize.MSBoundedFormula α Γ) :
    ∃ ψ : L.morleyize.MSBoundedFormula α Γ, ψ.IsAtomic ∧
      L.morleyDefTheory.IffBoundedFormula φ ψ := by
  obtain ⟨ψ, hψ_at, hψ_real⟩ :=
    exists_isAtomic_morleyAtomize.{u, v, w, max u v w z₁, z₁} (demorleyizeBoundedFormula φ)
  refine ⟨ψ, hψ_at, fun M instM hdef v xs ↦ ?_⟩
  let instL : L.MSStructure M := L.lhomMorleyize.reduct M
  have heq := morleyizeStructure_reduct_eq hdef
  let _ := instM
  rw [MSBoundedFormula.realize_iff, ← heq]
  exact (@realize_demorleyizeBoundedFormula S L M instL α v Γ φ xs).symm.trans
    (@hψ_real M instL v xs).symm

/-- **Unconditional Quantifier Elimination for Morleyized Multi-Sorted Theories**: for every
multi-sorted language `L` and theory `T : L.MSTheory`, `T.morleyize` admits quantifier elimination
(`HasQuantifierElimination`). -/
theorem MSTheory.hasQuantifierElimination_morleyize {L : MSLanguage.{u, v, w} S}
    (T : L.MSTheory) : T.morleyize.HasQuantifierElimination := by
  intro α Γ φ
  obtain ⟨ψ, hψ_at, hiff⟩ := exists_isAtomic_morleyDefTheory_iff φ
  exact ⟨ψ, hψ_at.isQF, fun M instM hM v xs ↦
    @hiff M instM (fun ξ hξ ↦ hM ξ (Or.inr hξ)) v xs⟩

/-- Every Morleyized multi-sorted theory `T.morleyize` is unconditionally model-complete. -/
theorem MSTheory.isModelComplete_morleyize {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) :
    T.morleyize.IsModelComplete :=
  (MSTheory.hasQuantifierElimination_morleyize T).isModelComplete

/-- Canonical bijection between `L`-elementary embeddings `M ↪ₑ[L] N` and `L.morleyize`-elementary
embeddings between `morleyizeStructure L M` and `morleyizeStructure L N`. -/
def elementaryEmbeddingEquivMorleyize (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) (N : S → Type w₂) [L.MSStructure M] [L.MSStructure N] :
    (M ↪ₑ[L] N) ≃
      @ElementaryEmbedding S L.morleyize M N (morleyizeStructure L M) (morleyizeStructure L N) where
  toFun f :=
    @ElementaryEmbedding.mk S L.morleyize M N (morleyizeStructure L M) (morleyizeStructure L N)
      (fun s ↦ f s) fun {Δ} φ v ↦ by
        have hM := realize_demorleyizeBoundedFormula v φ BVar.elimNil
        have hN := realize_demorleyizeBoundedFormula (fun s u ↦ f s (v s u)) φ BVar.elimNil
        exact hN.symm.trans ((f.map_formula (demorleyizeBoundedFormula φ) v).trans hM)
  invFun f :=
    { toFun := @ElementaryEmbedding.toFun S L.morleyize M N
        (morleyizeStructure L M) (morleyizeStructure L N) f
      map_formula' := fun {Δ} φ v ↦ by
        let _ : L.morleyize.MSStructure M := morleyizeStructure L M
        let _ : L.morleyize.MSStructure N := morleyizeStructure L N
        have _ := isExpansionOn_morleyizeStructure L M
        have _ := isExpansionOn_morleyizeStructure L N
        have hM := L.lhomMorleyize.realize_onBoundedFormula φ v BVar.elimNil
        have hN := L.lhomMorleyize.realize_onBoundedFormula φ
          (fun s u ↦ f s (v s u)) BVar.elimNil
        exact hN.symm.trans ((f.map_formula (L.lhomMorleyize.onBoundedFormula φ) v).trans hM) }
  left_inv f := by ext s x; rfl
  right_inv f := by
    let _ : L.morleyize.MSStructure M := morleyizeStructure L M
    let _ : L.morleyize.MSStructure N := morleyizeStructure L N
    ext s x; rfl

/-- The underlying map of `elementaryEmbeddingEquivMorleyize L M N f` agrees with `f`. -/
lemma elementaryEmbeddingEquivMorleyize_def (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) (N : S → Type w₂) [L.MSStructure M] [L.MSStructure N]
    (f : M ↪ₑ[L] N) :
    @ElementaryEmbedding.toFun S L.morleyize M N
      (morleyizeStructure L M) (morleyizeStructure L N)
      (elementaryEmbeddingEquivMorleyize L M N f) = f := rfl

/-- Pointwise evaluation of `elementaryEmbeddingEquivMorleyize L M N f`. -/
@[simp, grind =] lemma elementaryEmbeddingEquivMorleyize_apply
    {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (f : M ↪ₑ[L] N) (s : S) (x : M s) :
    @ElementaryEmbedding.toFun S L.morleyize M N
      (morleyizeStructure L M) (morleyizeStructure L N)
      (elementaryEmbeddingEquivMorleyize L M N f) s x = f s x := rfl

/-- Pointwise evaluation of `(elementaryEmbeddingEquivMorleyize L M N).symm f`. -/
@[simp, grind =] lemma elementaryEmbeddingEquivMorleyize_symm_apply
    {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N]
    (f : @ElementaryEmbedding S L.morleyize M N (morleyizeStructure L M) (morleyizeStructure L N))
    (s : S) (x : M s) :
    ((elementaryEmbeddingEquivMorleyize L M N).symm f) s x =
      @ElementaryEmbedding.toFun S L.morleyize M N
        (morleyizeStructure L M) (morleyizeStructure L N) f s x := rfl

/-- Parameter-definable tuple sets `MSDefinable` are identical over `L` and `L.morleyize`. -/
theorem msDefinable_morleyize_iff (L : MSLanguage.{u, v, w} S)
    {M : S → Type w₁} [L.MSStructure M] (A : ∀ s, Set (M s))
    {α : S → Type z₁} (X : Set (∀ s, α s → M s)) :
    @MSDefinable S L.morleyize M (morleyizeStructure L M) A α X ↔ L.MSDefinable A X := by
  let _ : L.morleyize.MSStructure M := morleyizeStructure L M
  have _ := isExpansionOn_morleyizeStructure L M
  refine ⟨fun ⟨φ, hX⟩ ↦ ?_, fun ⟨φ, hX⟩ ↦ ?_⟩
  · subst hX
    let ψ_m : L.morleyize.MSFormula (fun s ↦ ↥(A s) ⊕ α s) := MSFormula.constantsVarsEquiv φ
    let ψ_L : L.MSFormula (fun s ↦ ↥(A s) ⊕ α s) := demorleyizeBoundedFormula ψ_m
    refine ⟨MSFormula.constantsVarsEquiv.symm ψ_L, Set.ext fun v ↦ ?_⟩
    rw [Set.mem_ofPred, Set.mem_ofPred, MSFormula.realize_iff, MSFormula.realize_iff]
    have h1 := @MSBoundedFormula.realize_constantsVarsEquiv S L.morleyize
      (fun s ↦ ↥(A s)) α M (morleyizeStructure L M) (fun _ a ↦ a.val) [] φ v BVar.elimNil
    have h2 := @MSBoundedFormula.realize_constantsVarsEquiv S L
      (fun s ↦ ↥(A s)) α M _ (fun _ a ↦ a.val) [] (MSFormula.constantsVarsEquiv.symm ψ_L) v
      BVar.elimNil
    have h3 : (MSBoundedFormula.constantsVarsEquiv (MSFormula.constantsVarsEquiv.symm ψ_L)) =
        ψ_L := _root_.Equiv.apply_symm_apply MSFormula.constantsVarsEquiv ψ_L
    refine h1.symm.trans (Iff.trans ?_ h2)
    rw [h3]
    exact (realize_demorleyizeBoundedFormula
      (fun s ↦ Sum.elim (fun a : ↥(A s) ↦ a.val) (v s)) ψ_m BVar.elimNil).symm
  · subst hX
    exact ⟨(L.lhomMorleyize.addConstants (fun s ↦ ↥(A s))).onBoundedFormula φ, Set.ext fun v ↦
      ((L.lhomMorleyize.addConstants (fun s ↦ ↥(A s))).realize_onBoundedFormula φ
        v BVar.elimNil).symm⟩

/-- Single-sort parameter-definability `MSDefinable₁` is identical over `L` and `L.morleyize`. -/
theorem msDefinable₁_morleyize_iff (L : MSLanguage.{u, v, w} S)
    {M : S → Type w₁} [L.MSStructure M] (A : ∀ s, Set (M s)) (s : S) (X : Set (M s)) :
    @MSDefinable₁ S L.morleyize M (morleyizeStructure L M) A s X ↔ L.MSDefinable₁ A s X := by
  let _ : L.morleyize.MSStructure M := morleyizeStructure L M
  have _ := isExpansionOn_morleyizeStructure L M
  refine ⟨fun ⟨φ, hX⟩ ↦ ?_, fun hX ↦ L.lhomMorleyize.msDefinable₁_of_isExpansionOn hX⟩
  subst hX
  let ψ_m := MSBoundedFormula.constantsVarsEquiv φ
  let ψ_L := demorleyizeBoundedFormula ψ_m
  refine ⟨MSBoundedFormula.constantsVarsEquiv.symm ψ_L, Set.ext fun x ↦ ?_⟩
  have h1 := @MSBoundedFormula.realize_constantsVarsEquiv S L.morleyize
    (fun r ↦ ↥(A r)) (fun _ ↦ Empty) M (morleyizeStructure L M) (fun _ a ↦ a.val) [s] φ
    (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil)
  have h2 := @MSBoundedFormula.realize_constantsVarsEquiv S L
    (fun r ↦ ↥(A r)) (fun _ ↦ Empty) M _ (fun _ a ↦ a.val) [s]
    (MSBoundedFormula.constantsVarsEquiv.symm ψ_L)
    (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil)
  rw [_root_.Equiv.apply_symm_apply] at h2
  exact h1.symm.trans ((realize_demorleyizeBoundedFormula _ ψ_m _).symm.trans h2)

/-- Morleyization leaves the definable closure `dcl` unchanged in every sort. -/
@[simp] theorem dcl_morleyize_eq (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) [L.MSStructure M]
    (A : ∀ s, Set (M s)) :
    @dcl S L.morleyize M (morleyizeStructure L M) A = L.dcl M A := by
  funext s; ext x
  exact msDefinable₁_morleyize_iff L A s {x}

/-- Morleyization leaves the algebraic closure `acl` unchanged in every sort. -/
@[simp] theorem acl_morleyize_eq (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) [L.MSStructure M]
    (A : ∀ s, Set (M s)) :
    @acl S L.morleyize M (morleyizeStructure L M) A = L.acl M A := by
  funext s; ext x
  simp only [mem_acl_iff]
  exact exists_congr fun X ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    msDefinable₁_morleyize_iff L A s X

@[instance_reducible] private def instUnaryFuncSuccMor (S : Type w) :
    (unaryFuncLang.{u, v, w} S).MSStructure (fun _ ↦ ULift.{max u v w} ℕ) where
  funMap {n _ _} f xs := match n, f.down.down with | 1, rfl => ULift.up ((xs 0).down + 1)
  relMap r := r.elim

private lemma not_isRelational_unaryFuncLang_mor :
    ¬ (unaryFuncLang.{u, v, w} (ULift.{w} ℕ)).IsRelational :=
  fun h ↦ (h 1 ![ULift.up 0] (ULift.up 1)).false ⟨PLift.up rfl⟩

/-- Non-vacuity witness for Morleyization on nontrivial sort and structure carriers over
`unaryFuncLang`: `morleyizeStructure` yields a model of a non-empty injectivity theory's
Morleyization `T₀.morleyize` (which admits quantifier elimination) on `ULift ℕ`. -/
theorem exists_nontrivial_models_morleyize :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (_ : ¬ L.IsRelational)
      (T : L.MSTheory) (_ : T.Nonempty)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (_ : T.morleyize.HasQuantifierElimination),
      @MSTheory.Models S L.morleyize M (@morleyizeStructure S L M inst) T.morleyize := by
  let S₀ := ULift.{w} ℕ
  let s₀ : S₀ := ULift.up 0
  let s₁ : S₀ := ULift.up 1
  let L₀ := unaryFuncLang.{u, v, w} S₀
  let fn₀ : L₀.Functions 1 (fun _ ↦ s₀) s₁ := ULift.up (PLift.up rfl)
  let σ_inj : L₀.MSSentence :=
    MSBoundedFormula.all s₀ <| MSBoundedFormula.all s₀ <|
      (MSBoundedFormula.equal
        (.func fn₀ (fun _ ↦ .var (Sum.inr (.succ .zero))))
        (.func fn₀ (fun _ ↦ .var (Sum.inr .zero)))).imp
      (.equal (.var (Sum.inr (.succ .zero))) (.var (Sum.inr .zero)))
  let M₀ : S₀ → Type (max u v w) := fun _ ↦ ULift.{max u v w} ℕ
  let _ : L₀.MSStructure M₀ := instUnaryFuncSuccMor S₀
  have hmod₀ : M₀ ⊨ ({σ_inj} : L₀.MSTheory) := by
    rintro _ rfl x y hxy
    exact ULift.ext (Nat.succ.inj (ULift.up.inj hxy))
  refine ⟨S₀, nontrivial_ulift_nat, L₀, not_isRelational_unaryFuncLang_mor,
    {σ_inj}, ⟨σ_inj, rfl⟩, M₀, fun _ ↦ nontrivial_ulift_nat, instUnaryFuncSuccMor S₀,
    MSTheory.hasQuantifierElimination_morleyize {σ_inj}, ?_⟩
  let _ : L₀.morleyize.MSStructure M₀ := morleyizeStructure L₀ M₀
  exact models_morleyize_iff.mpr
    ⟨by rwa [reduct_morleyizeStructure], reduct_morleyizeStructure L₀ M₀ ▸ rfl⟩

@[instance_reducible] private def instMorleyEmptyRel (S : Type w) :
    (unaryFuncLang.{u, v, w} S).morleyize.MSStructure (fun _ ↦ ULift.{max u v w} ℕ) where
  funMap {n _ _} f xs := match n, f.down.down with | 1, rfl => ULift.up ((xs 0).down + 1)
  relMap _ := ∅

/-- Negative witness showing `morleyDefTheory` is non-tautological on nontrivial sort and structure
carriers: interpreting all Morley relation symbols as `∅` on `ULift ℕ` violates the defining
biconditional of `⊤`. -/
theorem exists_nontrivial_not_models_morleyDefTheory :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (_ : ¬ L.IsRelational)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s))
      (inst : L.morleyize.MSStructure M),
      ¬ @MSTheory.Models S L.morleyize M inst L.morleyDefTheory := by
  let S₀ := ULift.{w} ℕ
  let L₀ := unaryFuncLang.{u, v, w} S₀
  let M₀ : S₀ → Type (max u v w) := fun _ ↦ ULift.{max u v w} ℕ
  let _ : L₀.morleyize.MSStructure M₀ := instMorleyEmptyRel S₀
  refine ⟨S₀, nontrivial_ulift_nat, L₀, not_isRelational_unaryFuncLang_mor, M₀,
    fun _ ↦ nontrivial_ulift_nat, instMorleyEmptyRel S₀, fun hmod ↦ ?_⟩
  let φ_top : L₀.MSFormula (IndexedVar (Fin.elim0 : Fin 0 → S₀)) := .imp .falsum .falsum
  have hax := (realize_morleyDefAxiom_iff φ_top).mp
    (hmod (morleyDefAxiom φ_top) ⟨0, Fin.elim0, φ_top, rfl⟩) Fin.elim0
  exact hax.mpr id

end FirstOrder.MSLanguage

end Morleyization
