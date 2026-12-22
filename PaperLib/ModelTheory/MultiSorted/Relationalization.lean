module

public import PaperLib.ModelTheory.MultiSorted.RelationalLanguage

/-!
# Multi-Sorted Formula and Theory Relationalization

This module develops the recursive **term-graph** (`termGraphFormula`) and **formula/theory
relationalization** (`toRelationalFormula`, `MSTheory.relationalize`) translations from any
multi-sorted first-order language `L : MSLanguage S` into its purely relational counterpart
`L.relationalize` over an arbitrary sort type `S : Type w` (allowing empty sort carriers
unconditionally). Satisfaction of `toRelationalFormula φ` in `relationalizeStructure L M` coincides
with satisfaction of `φ` in `M` (`realize_toRelationalFormula`), every bounded
`L.relationalize`-formula is `L.functionGraphTheory`-equivalent to `toRelationalFormula φ` for some
bounded `L`-formula `φ` (`exists_toRelationalFormula_iff`), theory satisfaction transfers via
`models_relationalizeStructure_iff`, and elementary embeddings, parameter-definable sets, `dcl`, and
`acl` coincide identically.

## Main declarations

- `FirstOrder.MSLanguage.termGraphFormula`, `FirstOrder.MSLanguage.realize_termGraphFormula`,
  `FirstOrder.MSLanguage.toRelationalFormula`, `FirstOrder.MSLanguage.realize_toRelationalFormula`,
  `FirstOrder.MSLanguage.exists_toRelationalFormula_iff`: recursive term-graph and bounded-formula
  relationalization and bidirectional semantic equivalence modulo `L.functionGraphTheory`.
- `FirstOrder.MSLanguage.MSTheory.relationalize`,
  `FirstOrder.MSLanguage.models_relationalizeStructure_iff`,
  `FirstOrder.MSLanguage.elementaryEmbeddingEquivRelationalize`,
  `FirstOrder.MSLanguage.msDefinable_relationalize_iff`,
  `FirstOrder.MSLanguage.msDefinable₁_relationalize_iff`,
  `FirstOrder.MSLanguage.dcl_relationalize_eq`, `FirstOrder.MSLanguage.acl_relationalize_eq`:
  relationalized theories and invariance of elementary embeddings, definable sets, `dcl`, and `acl`.
- `FirstOrder.MSLanguage.exists_nontrivial_models_relationalize`,
  `FirstOrder.MSLanguage.exists_nontrivial_not_models_functionGraphTheory`: positive and negative
  witnesses on nontrivial sort and structure carriers.
-/

@[expose] public section

section Relationalization

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v w w₁ w₂ z₁

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w}

/-- Relationalizes a term `t : L.MSTerm (α ⊕ BVar Γ) s` into a formula in `L.relationalize` with
bound context `s :: Γ` defining the graph `t(v, xs) = y₀` at `BVar.zero : BVar (s :: Γ) s`. -/
def termGraphFormula {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {Γ : List S} :
    ∀ {s : S}, L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s →
      L.relationalize.MSBoundedFormula α (s :: Γ)
  | _, .var (Sum.inl a) => .equal (.var (Sum.inl a)) (.var (Sum.inr .zero))
  | _, .var (Sum.inr u) => .equal (.var (Sum.inr u.succ)) (.var (Sum.inr .zero))
  | s, .func (n := n) (σ := σ) f ts =>
    let subGraphs := fun (i : Fin n) ↦
      let θ_i := termGraphFormula (ts i)
      θ_i.mapVars fun ⦃_⦄ x ↦
        match x with
        | Sum.inl a => Sum.inl a
        | Sum.inr .zero => Sum.inr (BVar.inlAppend (finToBVarProfile i))
        | Sum.inr (.succ w) => Sum.inr (BVar.inrAppend (finProfileList σ) w.succ)
    let headRel : L.relationalize.MSBoundedFormula α (finProfileList σ ++ (s :: Γ)) :=
      .rel (graphRel f)
        (snocDepTuple
          (fun i ↦ .var (Sum.inr (BVar.inlAppend (finToBVarProfile i))))
          (.var (Sum.inr (BVar.inrAppend (finProfileList σ) .zero))))
    ((MSBoundedFormula.listInf ((List.finRange n).map subGraphs)) ⊓ headRel).exs (finProfileList σ)

/-- Definitional unfolding of `termGraphFormula`. -/
lemma termGraphFormula_def {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {Γ : List S}
    {s : S} (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    termGraphFormula t =
      (match t with
       | .var (Sum.inl a) => .equal (.var (Sum.inl a)) (.var (Sum.inr .zero))
       | .var (Sum.inr u) => .equal (.var (Sum.inr u.succ)) (.var (Sum.inr .zero))
       | .func (n := n) (σ := σ) f ts =>
         ((MSBoundedFormula.listInf ((List.finRange n).map fun i ↦
             (termGraphFormula (ts i)).mapVars fun ⦃_⦄ x ↦
               match x with
               | Sum.inl a => Sum.inl a
               | Sum.inr .zero => Sum.inr (BVar.inlAppend (finToBVarProfile i))
               | Sum.inr (.succ w) => Sum.inr (BVar.inrAppend (finProfileList σ) w.succ))) ⊓
           .rel (graphRel f)
             (snocDepTuple
               (fun i ↦ .var (Sum.inr (BVar.inlAppend (finToBVarProfile i))))
               (.var (Sum.inr (BVar.inrAppend (finProfileList σ) .zero))))).exs
           (finProfileList σ)) := by
  cases t with
  | var x => cases x <;> rfl
  | func _ _ => rfl

/-- Evaluation of `termGraphFormula` on a free variable `Sum.inl a`. -/
@[simp, grind =] lemma termGraphFormula_var_inl {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} {s : S} (a : α s) :
    termGraphFormula (L := L) (Γ := Γ) (.var (Sum.inl a)) =
      .equal (.var (Sum.inl a)) (.var (Sum.inr .zero)) := rfl

/-- Evaluation of `termGraphFormula` on a bound variable `Sum.inr u`. -/
@[simp, grind =] lemma termGraphFormula_var_inr {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} {s : S} (u : BVar Γ s) :
    termGraphFormula (L := L) (α := α) (.var (Sum.inr u)) =
      .equal (.var (Sum.inr u.succ)) (.var (Sum.inr .zero)) := rfl

/-- Evaluation of `termGraphFormula` on a function application `.func f ts`. -/
@[simp, grind =] lemma termGraphFormula_func {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
    (ts : ∀ i, L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (σ i)) :
    termGraphFormula (.func f ts) =
      ((MSBoundedFormula.listInf ((List.finRange n).map fun i ↦
          (termGraphFormula (ts i)).mapVars fun ⦃_⦄ x ↦
            match x with
            | Sum.inl a => Sum.inl a
            | Sum.inr .zero => Sum.inr (BVar.inlAppend (finToBVarProfile i))
            | Sum.inr (.succ w) => Sum.inr (BVar.inrAppend (finProfileList σ) w.succ))) ⊓
        .rel (graphRel f)
          (snocDepTuple
            (fun i ↦ .var (Sum.inr (BVar.inlAppend (finToBVarProfile i))))
            (.var (Sum.inr (BVar.inrAppend (finProfileList σ) .zero))))).exs
        (finProfileList σ) := rfl

/-- In `relationalizeStructure L M`, `termGraphFormula t` holds at `BVar.cons y xs` if and only if
`t` evaluates to `y`. -/
@[simp, grind =] lemma realize_termGraphFormula {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] {α : S → Type z₁} {Γ : List S}
    (v : ∀ r, α r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r) :
    ∀ {s : S} (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) (y : M s),
      @MSBoundedFormula.Realize S L.relationalize M (relationalizeStructure L M) α (s :: Γ)
        (termGraphFormula t) v (BVar.cons y xs) ↔
        t.realize (M := M) (fun r ↦ Sum.elim (v r) (@xs r)) = y
  | _, .var (Sum.inl a), y => Iff.rfl
  | _, .var (Sum.inr u), y => Iff.rfl
  | s, .func (n := n) (σ := σ) f ts, y => by
    let _ : L.relationalize.MSStructure M := relationalizeStructure L M
    dsimp only [termGraphFormula]
    rw [MSBoundedFormula.realize_exs]
    have hsub : ∀ (ys : ∀ r, BVar (finProfileList σ) r → M r) (i : Fin n),
        ((termGraphFormula (ts i)).mapVars fun ⦃_⦄ x ↦
          match x with
          | Sum.inl a => Sum.inl a
          | Sum.inr .zero => Sum.inr (BVar.inlAppend (finToBVarProfile i))
          | Sum.inr (.succ w) => Sum.inr (BVar.inrAppend (finProfileList σ) w.succ)).Realize v
          (fun ⦃r⦄ u ↦ BVar.appendVals ys (fun _ w ↦ BVar.cons y xs w) r u) ↔
        (ts i).realize (M := M) (fun r ↦ Sum.elim (v r) (@xs r)) = bvarValToProfileTuple ys i := by
      intro ys i
      rw [MSBoundedFormula.realize_mapVars, ← realize_termGraphFormula v xs (ts i)]
      exact Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize (termGraphFormula (ts i))) rfl
        (funext fun _ ↦ funext fun w ↦ by cases w <;> simp))
    refine ⟨fun ⟨ys, hreal⟩ ↦ ?_, fun hfun ↦ ?_⟩
    · rw [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_listInf,
        realize_snocDepTuple_rel, snocDepTuple_mem_relationalizeStructure_graphRel] at hreal
      rcases hreal with ⟨hlist, hhead⟩
      have hts_eq : (fun i ↦ (ts i).realize (fun r ↦ Sum.elim (v r) (@xs r))) =
          fun i ↦ ys (σ i) (finToBVarProfile i) := funext fun i ↦
        (hsub ys i).mp (hlist _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
      rw [MSTerm.realize_func, hts_eq]
      simpa using hhead
    · let vals : ∀ i : Fin n, M (σ i) :=
        fun i ↦ (ts i).realize (fun r ↦ Sum.elim (v r) (@xs r))
      refine ⟨profileTupleToBVarVal vals, ?_⟩
      rw [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_listInf,
        realize_snocDepTuple_rel, snocDepTuple_mem_relationalizeStructure_graphRel]
      refine ⟨fun φ hφ ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩
        rw [hsub]
        simp [vals]
      · simpa [vals] using hfun

/-- Translates any `L`-bounded formula `φ : L.MSBoundedFormula α Γ` into a semantically equivalent
`L.relationalize`-bounded formula `toRelationalFormula φ`. -/
def toRelationalFormula {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} :
    ∀ {Γ : List S}, L.MSBoundedFormula α Γ → L.relationalize.MSBoundedFormula α Γ
  | _, .falsum => .falsum
  | _, .equal (s := s) t₁ t₂ =>
    let θ₁ := (termGraphFormula t₁).mapVars fun ⦃_⦄ x ↦ x
    let θ₂ := (termGraphFormula t₂).mapVars fun ⦃_⦄ x ↦ x
    MSBoundedFormula.ex s (θ₁ ⊓ θ₂)
  | Γ, .rel (n := n) (σ := σ) R ts =>
    let Δ := finProfileList σ
    let subGraphs := fun (i : Fin n) ↦
      (termGraphFormula (ts i)).mapVars fun ⦃_⦄ x ↦
        match x with
        | Sum.inl a => Sum.inl a
        | Sum.inr .zero => Sum.inr (BVar.inlAppend (finToBVarProfile i))
        | Sum.inr (.succ w) => Sum.inr (BVar.inrAppend Δ w)
    let headRel : L.relationalize.MSBoundedFormula α (Δ ++ Γ) :=
      .rel (origRel R) (fun i ↦ .var (Sum.inr (BVar.inlAppend (finToBVarProfile i))))
    ((MSBoundedFormula.listInf ((List.finRange n).map subGraphs)) ⊓ headRel).exs Δ
  | _, .imp φ₁ φ₂ => .imp (toRelationalFormula φ₁) (toRelationalFormula φ₂)
  | _, .all s φ => .all s (toRelationalFormula φ)

/-- Definitional unfolding of `toRelationalFormula`. -/
lemma toRelationalFormula_def {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) :
    toRelationalFormula φ =
      (match φ with
       | .falsum => .falsum
       | .equal (s := s) t₁ t₂ =>
         MSBoundedFormula.ex s
           (((termGraphFormula t₁).mapVars fun ⦃_⦄ x ↦ x) ⊓
             ((termGraphFormula t₂).mapVars fun ⦃_⦄ x ↦ x))
       | .rel (n := n) (σ := σ) R ts =>
         ((MSBoundedFormula.listInf ((List.finRange n).map fun i ↦
             (termGraphFormula (ts i)).mapVars fun ⦃_⦄ x ↦
               match x with
               | Sum.inl a => Sum.inl a
               | Sum.inr .zero => Sum.inr (BVar.inlAppend (finToBVarProfile i))
               | Sum.inr (.succ w) => Sum.inr (BVar.inrAppend (finProfileList σ) w))) ⊓
           .rel (origRel R)
             (fun i ↦ .var (Sum.inr (BVar.inlAppend (finToBVarProfile i))))).exs
           (finProfileList σ)
       | .imp φ₁ φ₂ => .imp (toRelationalFormula φ₁) (toRelationalFormula φ₂)
       | .all s ψ => .all s (toRelationalFormula ψ)) := by
  cases φ <;> rfl

/-- Evaluation of `toRelationalFormula` on `.falsum`. -/
@[simp, grind =] lemma toRelationalFormula_falsum {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} :
    toRelationalFormula (.falsum : L.MSBoundedFormula α Γ) = .falsum := rfl

/-- Evaluation of `toRelationalFormula` on `.equal t₁ t₂`. -/
@[simp, grind =] lemma toRelationalFormula_equal {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} {s : S} (t₁ t₂ : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    toRelationalFormula (.equal t₁ t₂) =
      MSBoundedFormula.ex s
        (((termGraphFormula t₁).mapVars fun ⦃_⦄ x ↦ x) ⊓
          ((termGraphFormula t₂).mapVars fun ⦃_⦄ x ↦ x)) := rfl

/-- Evaluation of `toRelationalFormula` on `.rel R ts`. -/
@[simp, grind =] lemma toRelationalFormula_rel {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
    (ts : ∀ i, L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (σ i)) :
    toRelationalFormula (.rel R ts) =
      ((MSBoundedFormula.listInf ((List.finRange n).map fun i ↦
          (termGraphFormula (ts i)).mapVars fun ⦃_⦄ x ↦
            match x with
            | Sum.inl a => Sum.inl a
            | Sum.inr .zero => Sum.inr (BVar.inlAppend (finToBVarProfile i))
            | Sum.inr (.succ w) => Sum.inr (BVar.inrAppend (finProfileList σ) w))) ⊓
        .rel (origRel R)
          (fun i ↦ .var (Sum.inr (BVar.inlAppend (finToBVarProfile i))))).exs
        (finProfileList σ) := rfl

/-- Evaluation of `toRelationalFormula` on `.imp φ₁ φ₂`. -/
@[simp, grind =] lemma toRelationalFormula_imp {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} (φ₁ φ₂ : L.MSBoundedFormula α Γ) :
    toRelationalFormula (.imp φ₁ φ₂) =
      .imp (toRelationalFormula φ₁) (toRelationalFormula φ₂) := rfl

/-- Evaluation of `toRelationalFormula` on `.all s φ`. -/
@[simp, grind =] lemma toRelationalFormula_all {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {Γ : List S} (s : S) (φ : L.MSBoundedFormula α (s :: Γ)) :
    toRelationalFormula (.all s φ) = .all s (toRelationalFormula φ) := rfl

/-- Satisfaction of `toRelationalFormula φ` in `relationalizeStructure L M` coincides with
satisfaction of `φ` in `M`. -/
@[simp] theorem realize_toRelationalFormula {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] {α : S → Type z₁} (v : ∀ r, α r → M r) {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) (xs : ∀ ⦃r⦄, BVar Γ r → M r) :
    @MSBoundedFormula.Realize S L.relationalize M (relationalizeStructure L M) α Γ
        (toRelationalFormula φ) v xs ↔
      φ.Realize (M := M) v xs := by
  let _ : L.relationalize.MSStructure M := relationalizeStructure L M
  induction φ with
  | falsum => exact ⟨False.elim, False.elim⟩
  | @equal Γ' s t₁ t₂ =>
    dsimp only [toRelationalFormula]
    rw [MSBoundedFormula.realize_ex]
    simp only [MSBoundedFormula.realize_inf, MSBoundedFormula.mapVars_id,
      realize_termGraphFormula, MSBoundedFormula.realize_equal]
    exact ⟨fun ⟨y, h₁, h₂⟩ ↦ h₁.trans h₂.symm, fun h ↦ ⟨_, rfl, h.symm⟩⟩
  | @rel Γ' n σ R ts =>
    dsimp only [toRelationalFormula]
    rw [MSBoundedFormula.realize_exs]
    have hsub : ∀ (ys : ∀ r, BVar (finProfileList σ) r → M r) (i : Fin n),
        ((termGraphFormula (ts i)).mapVars fun ⦃_⦄ x ↦
          match x with
          | Sum.inl a => Sum.inl a
          | Sum.inr .zero => Sum.inr (BVar.inlAppend (finToBVarProfile i))
          | Sum.inr (.succ w) => Sum.inr (BVar.inrAppend (finProfileList σ) w)).Realize v
          (fun ⦃r⦄ u ↦ BVar.appendVals ys (fun _ w ↦ xs w) r u) ↔
        (ts i).realize (M := M) (fun r ↦ Sum.elim (v r) (@xs r)) = bvarValToProfileTuple ys i := by
      intro ys i
      rw [MSBoundedFormula.realize_mapVars, ← realize_termGraphFormula v xs (ts i)]
      exact Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize (termGraphFormula (ts i))) rfl
        (funext fun _ ↦ funext fun w ↦ by cases w <;> simp))
    refine ⟨fun ⟨ys, hreal⟩ ↦ ?_, fun hrel ↦ ?_⟩
    · rw [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_listInf,
        MSBoundedFormula.realize_rel, mem_relationalizeStructure_origRel] at hreal
      rcases hreal with ⟨hlist, hhead⟩
      have hts_eq : (fun i ↦ (ts i).realize (fun r ↦ Sum.elim (v r) (@xs r))) =
          fun i ↦ ys (σ i) (finToBVarProfile i) := funext fun i ↦
        (hsub ys i).mp (hlist _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
      rw [MSBoundedFormula.realize_rel, hts_eq]
      simpa using hhead
    · let vals : ∀ i : Fin n, M (σ i) :=
        fun i ↦ (ts i).realize (fun r ↦ Sum.elim (v r) (@xs r))
      refine ⟨profileTupleToBVarVal vals, ?_⟩
      rw [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_listInf,
        MSBoundedFormula.realize_rel, mem_relationalizeStructure_origRel]
      refine ⟨fun ψ hψ ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hψ with ⟨i, _, rfl⟩
        rw [hsub]; simp [vals]
      · simpa [vals] using hrel
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ xs) (ih₂ xs)
  | all s _ ih =>
    simp only [toRelationalFormula_all, MSBoundedFormula.realize_all]
    exact forall_congr' fun a ↦ ih (BVar.cons a xs)

private def fromRelationalTerm {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} :
    ∀ {s : S}, L.relationalize.MSTerm α s → L.MSTerm α s
  | _, .var x => .var x
  | _, .func e _ => PEmpty.elim e

private lemma realize_fromRelationalTerm {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] {α : S → Type z₁} (v : ∀ r, α r → M r) {s : S}
    (t : L.relationalize.MSTerm α s) :
    (fromRelationalTerm t).realize (M := M) v =
      @MSTerm.realize S L.relationalize M (relationalizeStructure L M) α v s t := by
  cases t with | var => rfl | func e _ => exact PEmpty.elim e

private def fromRelationalAtom {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {Γ : List S} :
    ∀ {m : ℕ} {τ : Fin m → S},
      (ULift.{max u w} (L.Relations m τ) ⊕ ULift.{v} (FunctionGraphSymbol L m τ)) →
      (∀ i : Fin m, L.relationalize.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (τ i)) →
      L.MSBoundedFormula α Γ
  | _, _, Sum.inl R, ts => .rel R.down (fun i ↦ fromRelationalTerm (ts i))
  | _, _, Sum.inr ⟨.mk f⟩, ts =>
    .equal (.func f (initDepTuple fun j ↦ fromRelationalTerm (ts j)))
      (lastDepTuple fun j ↦ fromRelationalTerm (ts j))

private def fromRelationalFormula {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} :
    ∀ {Γ : List S}, L.relationalize.MSBoundedFormula α Γ → L.MSBoundedFormula α Γ
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (fromRelationalTerm t₁) (fromRelationalTerm t₂)
  | _, .rel sym ts => fromRelationalAtom sym ts
  | _, .imp φ₁ φ₂ => .imp (fromRelationalFormula φ₁) (fromRelationalFormula φ₂)
  | _, .all s φ => .all s (fromRelationalFormula φ)

private lemma realize_fromRelationalFormula {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] {α : S → Type z₁} (v : ∀ r, α r → M r) {Γ : List S}
    (ψ : L.relationalize.MSBoundedFormula α Γ) (xs : ∀ ⦃r⦄, BVar Γ r → M r) :
    (fromRelationalFormula ψ).Realize (M := M) v xs ↔
      @MSBoundedFormula.Realize S L.relationalize M (relationalizeStructure L M) α Γ ψ v xs := by
  let _ : L.relationalize.MSStructure M := relationalizeStructure L M
  induction ψ with
  | falsum => exact ⟨False.elim, False.elim⟩
  | equal t₁ t₂ =>
    dsimp only [fromRelationalFormula]
    rw [MSBoundedFormula.realize_equal, MSBoundedFormula.realize_equal,
      realize_fromRelationalTerm, realize_fromRelationalTerm]
  | @rel Γ' m τ sym ts =>
    dsimp only [fromRelationalFormula]
    rw [MSBoundedFormula.realize_rel]
    cases sym with
    | inl R =>
      cases R with
      | up r₀ =>
        dsimp only [fromRelationalAtom]
        rw [MSBoundedFormula.realize_rel]
        have hsym : (Sum.inl (ULift.up r₀) : L.relationalize.Relations m τ) = origRel r₀ := rfl
        rw [hsym, mem_relationalizeStructure_origRel]
        simp only [realize_fromRelationalTerm]
    | inr G =>
      cases G with
      | up g =>
        cases g with
        | mk f =>
          dsimp only [fromRelationalAtom]
          rw [MSBoundedFormula.realize_equal, MSTerm.realize_func]
          have hsym : (Sum.inr (ULift.up (FunctionGraphSymbol.mk f)) :
              L.relationalize.Relations _ _) = graphRel f := rfl
          rw [hsym, mem_relationalizeStructure_graphRel]
          let evalL : ∀ r, L.MSTerm (fun q ↦ α q ⊕ BVar Γ' q) r → M r :=
            fun _ t ↦ t.realize (M := M) (fun r ↦ Sum.elim (v r) (@xs r))
          have hinit : (fun i ↦ evalL _ (initDepTuple (fun j ↦ fromRelationalTerm (ts j)) i)) =
              initDepTuple fun j ↦ @MSTerm.realize S L.relationalize M
                (relationalizeStructure L M) _ (fun r ↦ Sum.elim (v r) (@xs r)) _ (ts j) := by
            funext i
            rw [← map_initDepTuple evalL (fun j ↦ fromRelationalTerm (ts j)) i]
            congr 1; funext j; exact realize_fromRelationalTerm _ (ts j)
          have hlast : evalL _ (lastDepTuple fun j ↦ fromRelationalTerm (ts j)) =
              lastDepTuple fun j ↦ @MSTerm.realize S L.relationalize M
                (relationalizeStructure L M) _ (fun r ↦ Sum.elim (v r) (@xs r)) _ (ts j) := by
            rw [← map_lastDepTuple evalL (fun j ↦ fromRelationalTerm (ts j))]
            congr 1; funext j; exact realize_fromRelationalTerm _ (ts j)
          dsimp only [evalL] at hlast
          rw [hinit, hlast]
  | imp _ _ ih₁ ih₂ =>
    dsimp only [fromRelationalFormula]
    exact imp_congr (ih₁ xs) (ih₂ xs)
  | all s _ ih =>
    simp only [fromRelationalFormula, MSBoundedFormula.realize_all]
    exact forall_congr' fun a ↦ ih (BVar.cons a xs)

/-- Every `L.relationalize`-bounded formula `ψ` over `{α : S → Type z₁}` is
`L.functionGraphTheory`-equivalent to `toRelationalFormula φ` for some `L`-bounded formula `φ`. -/
theorem exists_toRelationalFormula_iff {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {Γ : List S}
    (ψ : L.relationalize.MSBoundedFormula α Γ) :
    ∃ φ : L.MSBoundedFormula α Γ,
      L.functionGraphTheory.IffBoundedFormula ψ (toRelationalFormula φ) := by
  refine ⟨fromRelationalFormula ψ, fun M instR hmod v xs ↦ ?_⟩
  let instL : L.MSStructure M := @unrelationalizeStructure S L M instR hmod
  have heq := @relationalizeStructure_unrelationalizeStructure S L M instR hmod
  let _ := instR
  rw [MSBoundedFormula.realize_iff, ← heq]
  exact (@realize_fromRelationalFormula S L M instL α v Γ ψ xs).symm.trans
    (@realize_toRelationalFormula S L M instL α v Γ (fromRelationalFormula ψ) xs).symm

/-- The *relationalized theory* `T.relationalize : L.relationalize.MSTheory`, combining the
translated sentences `toRelationalFormula '' T` with `L.functionGraphTheory`. -/
def MSTheory.relationalize {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) :
    L.relationalize.MSTheory :=
  (toRelationalFormula '' T) ∪ L.functionGraphTheory

/-- Definitional unfolding of `MSTheory.relationalize`. -/
lemma MSTheory.relationalize_def {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) :
    T.relationalize = (toRelationalFormula '' T) ∪ L.functionGraphTheory := rfl

/-- Membership characterization for `T.relationalize`. -/
@[simp, grind =] lemma MSTheory.mem_relationalize_iff {L : MSLanguage.{u, v, w} S}
    {T : L.MSTheory} {ξ : L.relationalize.MSSentence} :
    ξ ∈ T.relationalize ↔ ξ ∈ toRelationalFormula '' T ∨ ξ ∈ L.functionGraphTheory := Iff.rfl

/-- For any multi-sorted `L`-structure `M` and theory `T : L.MSTheory`, the canonical
relationalized structure `relationalizeStructure L M` models `T.relationalize` if and only if `M`
models `T`. -/
theorem models_relationalizeStructure_iff {L : MSLanguage.{u, v, w} S} {T : L.MSTheory}
    {M : S → Type w₁} [L.MSStructure M] :
    @MSTheory.Models S L.relationalize M (relationalizeStructure L M) T.relationalize ↔ M ⊨ T := by
  let _ : L.relationalize.MSStructure M := relationalizeStructure L M
  rw [MSTheory.relationalize_def, MSTheory.models_union]
  refine ⟨fun ⟨himg, _⟩ φ hφ ↦ ?_,
    fun hM ↦ ⟨?_, models_functionGraphTheory_relationalizeStructure L M⟩⟩
  · exact (realize_toRelationalFormula (fun _ ↦ Empty.elim) φ BVar.elimNil).mp
      (himg _ ⟨φ, hφ, rfl⟩)
  · rintro _ ⟨φ, hφ, rfl⟩
    exact (realize_toRelationalFormula (fun _ ↦ Empty.elim) φ BVar.elimNil).mpr (hM φ hφ)

/-- Canonical bijection between `L`-elementary embeddings `M ↪ₑ[L] N` and
`L.relationalize`-elementary embeddings between `relationalizeStructure L M` and
`relationalizeStructure L N`. -/
def elementaryEmbeddingEquivRelationalize (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) (N : S → Type w₂) [L.MSStructure M] [L.MSStructure N] :
    (M ↪ₑ[L] N) ≃
      @ElementaryEmbedding S L.relationalize M N
        (relationalizeStructure L M) (relationalizeStructure L N) where
  toFun f :=
    @ElementaryEmbedding.mk S L.relationalize M N
      (relationalizeStructure L M) (relationalizeStructure L N)
      (fun s ↦ f s) fun {Δ} ψ v ↦ by
        have hM := realize_fromRelationalFormula v ψ BVar.elimNil
        have hN := realize_fromRelationalFormula (fun s u ↦ f s (v s u)) ψ BVar.elimNil
        exact hN.symm.trans ((f.map_formula (fromRelationalFormula ψ) v).trans hM)
  invFun f :=
    { toFun := @ElementaryEmbedding.toFun S L.relationalize M N
        (relationalizeStructure L M) (relationalizeStructure L N) f
      map_formula' := fun {Δ} φ v ↦ by
        let _ : L.relationalize.MSStructure M := relationalizeStructure L M
        let _ : L.relationalize.MSStructure N := relationalizeStructure L N
        have hM := realize_toRelationalFormula v φ BVar.elimNil
        have hN := realize_toRelationalFormula (fun s u ↦ f s (v s u)) φ BVar.elimNil
        exact hN.symm.trans ((f.map_formula (toRelationalFormula φ) v).trans hM) }
  left_inv f := by ext s x; rfl
  right_inv f := by
    let _ : L.relationalize.MSStructure M := relationalizeStructure L M
    let _ : L.relationalize.MSStructure N := relationalizeStructure L N
    ext s x; rfl

/-- Definitional unfolding of the underlying function of `elementaryEmbeddingEquivRelationalize`. -/
lemma elementaryEmbeddingEquivRelationalize_def (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) (N : S → Type w₂) [L.MSStructure M] [L.MSStructure N]
    (f : M ↪ₑ[L] N) :
    @ElementaryEmbedding.toFun S L.relationalize M N
      (relationalizeStructure L M) (relationalizeStructure L N)
      (elementaryEmbeddingEquivRelationalize L M N f) = f := rfl

/-- Pointwise evaluation of `elementaryEmbeddingEquivRelationalize` agrees with `f`. -/
@[simp, grind =] lemma elementaryEmbeddingEquivRelationalize_apply
    {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (f : M ↪ₑ[L] N) (s : S) (x : M s) :
    @ElementaryEmbedding.toFun S L.relationalize M N
      (relationalizeStructure L M) (relationalizeStructure L N)
      (elementaryEmbeddingEquivRelationalize L M N f) s x = f s x := rfl

/-- Pointwise evaluation of the inverse of `elementaryEmbeddingEquivRelationalize` agrees with
`f`. -/
@[simp, grind =] lemma elementaryEmbeddingEquivRelationalize_symm_apply
    {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N]
    (f : @ElementaryEmbedding S L.relationalize M N
      (relationalizeStructure L M) (relationalizeStructure L N))
    (s : S) (x : M s) :
    ((elementaryEmbeddingEquivRelationalize L M N).symm f) s x =
      @ElementaryEmbedding.toFun S L.relationalize M N
        (relationalizeStructure L M) (relationalizeStructure L N) f s x := rfl

private lemma realize_constantsVars_fromRelational {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] (A : ∀ s, Set (M s))
    {α : S → Type z₁} {Γ : List S} (ψ : L.relationalize[[fun r ↦ ↥(A r)]].MSBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    @MSBoundedFormula.Realize S _ M (@instMSStructureSetConstants S L.relationalize M
        (relationalizeStructure L M) A) α Γ ψ v xs ↔
      (MSBoundedFormula.constantsVarsEquiv.symm
        (fromRelationalFormula (MSBoundedFormula.constantsVarsEquiv ψ))).Realize v xs := by
  have h1 := @MSBoundedFormula.realize_constantsVarsEquiv S L.relationalize
    (fun r ↦ ↥(A r)) α M (relationalizeStructure L M) (fun _ a ↦ a.val) Γ ψ v xs
  have h2 := @MSBoundedFormula.realize_constantsVarsEquiv S L
    (fun r ↦ ↥(A r)) α M _ (fun _ a ↦ a.val) Γ
    (MSBoundedFormula.constantsVarsEquiv.symm
      (fromRelationalFormula (MSBoundedFormula.constantsVarsEquiv ψ))) v xs
  rw [_root_.Equiv.apply_symm_apply] at h2
  exact h1.symm.trans ((realize_fromRelationalFormula _ _ xs).symm.trans h2)

private lemma realize_constantsVars_toRelational {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] (A : ∀ s, Set (M s))
    {α : S → Type z₁} {Γ : List S} (φ : L[[fun r ↦ ↥(A r)]].MSBoundedFormula α Γ)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.Realize v xs ↔
      @MSBoundedFormula.Realize S _ M (@instMSStructureSetConstants S L.relationalize M
        (relationalizeStructure L M) A) α Γ
        (MSBoundedFormula.constantsVarsEquiv.symm
          (toRelationalFormula (MSBoundedFormula.constantsVarsEquiv φ))) v xs := by
  have h1 := @MSBoundedFormula.realize_constantsVarsEquiv S L
    (fun r ↦ ↥(A r)) α M _ (fun _ a ↦ a.val) Γ φ v xs
  have h2 := @MSBoundedFormula.realize_constantsVarsEquiv S L.relationalize
    (fun r ↦ ↥(A r)) α M (relationalizeStructure L M) (fun _ a ↦ a.val) Γ
    (MSBoundedFormula.constantsVarsEquiv.symm
      (toRelationalFormula (MSBoundedFormula.constantsVarsEquiv φ))) v xs
  rw [_root_.Equiv.apply_symm_apply] at h2
  exact h1.symm.trans ((realize_toRelationalFormula _ _ xs).symm.trans h2)

/-- Parameter-definable tuple sets `MSDefinable` are identical over `L` and `L.relationalize`. -/
theorem msDefinable_relationalize_iff (L : MSLanguage.{u, v, w} S)
    {M : S → Type w₁} [L.MSStructure M] (A : ∀ s, Set (M s))
    {α : S → Type z₁} (X : Set (∀ s, α s → M s)) :
    @MSDefinable S L.relationalize M (relationalizeStructure L M) A α X ↔ L.MSDefinable A X := by
  refine ⟨fun ⟨ψ, hX⟩ ↦ ?_, fun ⟨φ, hX⟩ ↦ ?_⟩
  · subst hX
    exact ⟨MSBoundedFormula.constantsVarsEquiv.symm
      (fromRelationalFormula (MSBoundedFormula.constantsVarsEquiv ψ)),
      Set.ext fun v ↦ realize_constantsVars_fromRelational A ψ v BVar.elimNil⟩
  · subst hX
    exact ⟨MSBoundedFormula.constantsVarsEquiv.symm
      (toRelationalFormula (MSBoundedFormula.constantsVarsEquiv φ)),
      Set.ext fun v ↦ realize_constantsVars_toRelational A φ v BVar.elimNil⟩

/-- Single-sort parameter-definability `MSDefinable₁` is identical over `L` and
`L.relationalize`. -/
theorem msDefinable₁_relationalize_iff (L : MSLanguage.{u, v, w} S)
    {M : S → Type w₁} [L.MSStructure M] (A : ∀ s, Set (M s)) (s : S) (X : Set (M s)) :
    @MSDefinable₁ S L.relationalize M (relationalizeStructure L M) A s X ↔
      L.MSDefinable₁ A s X := by
  refine ⟨fun ⟨ψ, hX⟩ ↦ ?_, fun ⟨φ, hX⟩ ↦ ?_⟩
  · subst hX
    exact ⟨MSBoundedFormula.constantsVarsEquiv.symm
      (fromRelationalFormula (MSBoundedFormula.constantsVarsEquiv ψ)),
      Set.ext fun x ↦ realize_constantsVars_fromRelational A ψ _ (BVar.cons x BVar.elimNil)⟩
  · subst hX
    exact ⟨MSBoundedFormula.constantsVarsEquiv.symm
      (toRelationalFormula (MSBoundedFormula.constantsVarsEquiv φ)),
      Set.ext fun x ↦ realize_constantsVars_toRelational A φ _ (BVar.cons x BVar.elimNil)⟩

/-- Relationalization leaves the definable closure `dcl` unchanged in every sort. -/
@[simp] theorem dcl_relationalize_eq (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] (A : ∀ s, Set (M s)) :
    @dcl S L.relationalize M (relationalizeStructure L M) A = L.dcl M A := by
  funext s; ext x
  exact msDefinable₁_relationalize_iff L A s {x}

/-- Relationalization leaves the algebraic closure `acl` unchanged in every sort. -/
@[simp] theorem acl_relationalize_eq (L : MSLanguage.{u, v, w} S)
    (M : S → Type w₁) [L.MSStructure M] (A : ∀ s, Set (M s)) :
    @acl S L.relationalize M (relationalizeStructure L M) A = L.acl M A := by
  funext s; ext x
  simp only [mem_acl_iff]
  exact exists_congr fun X ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    msDefinable₁_relationalize_iff L A s X

@[instance_reducible] private def instUnaryFuncSuccRel (S : Type w) :
    (unaryFuncLang.{u, v, w} S).MSStructure (fun _ ↦ ULift.{max u v w} ℕ) where
  funMap {n _ _} f xs := match n, f.down.down with | 1, rfl => ULift.up ((xs 0).down + 1)
  relMap r := r.elim


/-- Non-vacuity witness for relationalization on nontrivial sort and structure carriers over
`unaryFuncLang`: `relationalizeStructure` yields a model of a non-empty injectivity theory's
relationalization `T₀.relationalize` over the purely relational language `L.relationalize` on
`ULift ℕ`. -/
theorem exists_nontrivial_models_relationalize :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (_ : ¬ L.IsRelational)
      (_ : L.relationalize.IsRelational)
      (T : L.MSTheory) (_ : T.Nonempty)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M),
      @MSTheory.Models S L.relationalize M (@relationalizeStructure S L M inst)
        T.relationalize := by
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
  let _ : L₀.MSStructure M₀ := instUnaryFuncSuccRel S₀
  have hmod₀ : M₀ ⊨ ({σ_inj} : L₀.MSTheory) := by
    rintro _ rfl x y hxy
    exact ULift.ext (Nat.succ.inj (ULift.up.inj hxy))
  exact ⟨S₀, nontrivial_ulift_nat, L₀,
    fun h ↦ (h 1 ![ULift.up 0] (ULift.up 1)).false ⟨PLift.up rfl⟩,
    isRelational_relationalize _, {σ_inj}, ⟨σ_inj, rfl⟩, M₀, fun _ ↦ nontrivial_ulift_nat,
    instUnaryFuncSuccRel S₀, (models_relationalizeStructure_iff (T := {σ_inj})).mpr hmod₀⟩

@[instance_reducible] private def instRelEmpty (S : Type w) :
    (unaryFuncLang.{u, v, w} S).relationalize.MSStructure (fun _ ↦ ULift.{max u v w} ℕ) where
  funMap e _ := PEmpty.elim e
  relMap _ := ∅

/-- Negative witness showing `functionGraphTheory` is non-tautological on nontrivial sort
and structure carriers: interpreting all graph relation symbols as `∅` on `ULift ℕ` violates the
totality clause of `functionGraphAxiom`. -/
theorem exists_nontrivial_not_models_functionGraphTheory :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (_ : ¬ L.IsRelational)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s))
      (inst : L.relationalize.MSStructure M),
      ¬ @MSTheory.Models S L.relationalize M inst L.functionGraphTheory := by
  let S₀ := ULift.{w} ℕ
  let s₀ : S₀ := ULift.up 0
  let s₁ : S₀ := ULift.up 1
  let L₀ := unaryFuncLang.{u, v, w} S₀
  let fn₀ : L₀.Functions 1 (fun _ ↦ s₀) s₁ := ULift.up (PLift.up rfl)
  let M₀ : S₀ → Type (max u v w) := fun _ ↦ ULift.{max u v w} ℕ
  let _ : L₀.relationalize.MSStructure M₀ := instRelEmpty S₀
  refine ⟨S₀, nontrivial_ulift_nat, L₀,
    fun h ↦ (h 1 ![ULift.up 0] (ULift.up 1)).false ⟨PLift.up rfl⟩, M₀,
    fun _ ↦ nontrivial_ulift_nat, instRelEmpty S₀, fun hmod ↦ ?_⟩
  have hmem : functionGraphAxiom fn₀ ∈ L₀.functionGraphTheory :=
    mem_functionGraphTheory_iff.mpr ⟨1, fun _ ↦ s₀, s₁, fn₀, rfl⟩
  obtain ⟨⟨y, hy⟩, _⟩ := (realize_functionGraphAxiom_iff fn₀).mp
    (hmod (functionGraphAxiom fn₀) hmem) (fun _ ↦ ULift.up 0)
  exact hy

end FirstOrder.MSLanguage

end Relationalization
