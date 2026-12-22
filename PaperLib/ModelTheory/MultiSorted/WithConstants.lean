module

public import PaperLib.ModelTheory.MultiSorted.Basic

import PaperLib.ModelTheory.MultiSorted.ElementaryMap

/-!
# Multi-Sorted Constant Expansions and Variable-Constant Bijections

This module constructs multi-sorted constant languages `constantsOn α`, constant expansions
`L[[α]]` (`withConstants`), canonical inclusion morphisms `lhomWithConstants`, and expanded
structures `MSStructure.withConstants`, together with the syntactic variable-constant bijections
for multi-sorted terms, bounded formulas, formulas, and sentences and their satisfaction
equivalences.

## Main declarations

- `FirstOrder.MSLanguage.constantsOn`, `FirstOrder.MSLanguage.withConstants` (`L[[α]]`),
  `FirstOrder.MSLanguage.lhomWithConstants`, `FirstOrder.MSLanguage.con`,
  `FirstOrder.MSLanguage.conTerm`, `FirstOrder.MSLanguage.MSStructure.withConstants`: expansion of
  a multi-sorted language by sort-indexed constants, canonical inclusion, and structure expansions.
- `FirstOrder.MSLanguage.MSTerm.constantsVarsEquiv`,
  `FirstOrder.MSLanguage.MSBoundedFormula.constantsVarsEquiv`,
  `FirstOrder.MSLanguage.MSFormula.constantsVarsEquiv`,
  `FirstOrder.MSLanguage.MSSentence.constantsVarsEquiv`: variable-constant bijections and
  satisfaction preservation (`realize_constantsVarsEquiv`).
-/

@[expose] public section

section ConstantExpansions

/- Explicit universe variables parameterize symbol, sort, carrier, and parameter universes. -/
universe u v u' v' w w₁ z₁ z₂

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w}

/-- Pure constant language over `S` having `α s` as `0`-ary function symbols of output sort `s` and
no positive-arity function or relation symbols. -/
def constantsOn (α : S → Type z₁) : MSLanguage.{z₁, 0, w} S where
  Functions
    | 0, _, s => α s
    | _ + 1, _, _ => PEmpty
  Relations _ _ := PEmpty

/-- The pure constant language `constantsOn α` is algebraic (has no relation symbols). -/
theorem isAlgebraic_constantsOn (α : S → Type z₁) : (constantsOn α).IsAlgebraic :=
  fun _ _ ↦ ⟨PEmpty.elim⟩

/-- Expansion `L[[α]]` of a multi-sorted language `L` by sort-indexed constants
`α : S → Type z₁`. -/
def withConstants (L : MSLanguage.{u, v, w} S) (α : S → Type z₁) :
    MSLanguage.{max u z₁, v, w} S :=
  L.sum (constantsOn α)

/-- Definitional unfolding of `withConstants`. -/
lemma withConstants_def (L : MSLanguage.{u, v, w} S) (α : S → Type z₁) :
    L.withConstants α = L.sum (constantsOn α) := rfl

@[inherit_doc FirstOrder.MSLanguage.withConstants]
scoped[FirstOrder.MSLanguage] notation:max (name := msWithConstantsNotation)
  L "[[" α "]]" => FirstOrder.MSLanguage.withConstants L α

/-- Canonical language inclusion `L →ᴸ L[[α]]`. -/
def lhomWithConstants (L : MSLanguage.{u, v, w} S) (α : S → Type z₁) : L →ᴸ L[[α]] :=
  LHom.sumInl

/-- Definitional unfolding of `lhomWithConstants`. -/
lemma lhomWithConstants_def (L : MSLanguage.{u, v, w} S) (α : S → Type z₁) :
    L.lhomWithConstants α = LHom.sumInl := rfl

/-- Constant symbol in `L[[α]]` corresponding to `a : α s`. -/
def con {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {s : S} (a : α s) : L[[α]].Constants s :=
  Sum.inr a

/-- Definitional unfolding of `con`. -/
lemma con_def {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {s : S} (a : α s) :
    con (L := L) a = Sum.inr a := rfl

/-- Term in `L[[α]]` representing the constant `a : α s`. -/
def conTerm {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {β : S → Type z₂} {s : S}
    (a : α s) : L[[α]].MSTerm β s :=
  .func (n := 0) (σ := Fin.elim0) (con a) (fun i ↦ i.elim0)

/-- Definitional unfolding of `conTerm`. -/
lemma conTerm_def {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {β : S → Type z₂} {s : S}
    (a : α s) :
    conTerm (L := L) (β := β) a = .func (n := 0) (σ := Fin.elim0) (con a) (fun i ↦ i.elim0) :=
  rfl

/-- Language morphism `L[[α]] →ᴸ L[[β]]` induced by a family of maps `g : ∀ s, α s → β s`. -/
def LHom.mapConstants (L : MSLanguage.{u, v, w} S) {α : S → Type z₁} {β : S → Type z₂}
    (g : ∀ s, α s → β s) : L[[α]] →ᴸ L[[β]] where
  onFunction {n σ s} sym :=
    match n, σ, sym with
    | _, _, Sum.inl f => Sum.inl f
    | 0, _, Sum.inr a => Sum.inr (g s a)
    | _ + 1, _, Sum.inr e => e.elim
  onRelation {_ _} r := match r with | Sum.inl r₀ => Sum.inl r₀ | Sum.inr e => e.elim

/-- `LHom.mapConstants L g` commutes with the canonical inclusions `lhomWithConstants`. -/
@[simp] lemma LHom.mapConstants_comp_lhomWithConstants (L : MSLanguage.{u, v, w} S)
    {α : S → Type z₁} {β : S → Type z₂} (g : ∀ s, α s → β s) :
    (LHom.mapConstants L g).comp (L.lhomWithConstants α) = L.lhomWithConstants β := by
  refine LHom.ext ?_ (by funext _ _ _; rfl)
  funext n _ _ _; cases n <;> rfl

/-- Language morphism `(ϕ : L →ᴸ L').addConstants α : L[[α]] →ᴸ L'[[α]]`. -/
def LHom.addConstants {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S}
    (ϕ : L →ᴸ L') (α : S → Type z₁) : L[[α]] →ᴸ L'[[α]] where
  onFunction {n σ _} sym :=
    match n, σ, sym with
    | _, _, Sum.inl f => Sum.inl (ϕ.onFunction f)
    | 0, _, Sum.inr a => Sum.inr a
    | _ + 1, _, Sum.inr e => e.elim
  onRelation {_ _} r := match r with | Sum.inl r₀ => Sum.inl (ϕ.onRelation r₀) | Sum.inr e => e.elim

/-- Interprets `constantsOn α` on `M` via a parameter assignment `params : ∀ s, α s → M s`. -/
@[instance_reducible] def constantsOnStructure {α : S → Type z₁} {M : S → Type w₁}
    (params : ∀ s, α s → M s) : (constantsOn α).MSStructure M where
  funMap {n σ s} sym x :=
    match n, σ, sym, x with
    | 0, _, a, _ => params s a
    | _ + 1, _, e, _ => e.elim
  relMap {_ _} r := r.elim

/-- Expands `[L.MSStructure M]` to `L[[α]]` using a parameter valuation
`params : ∀ s, α s → M s`. -/
@[instance_reducible] def MSStructure.withConstants {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {α : S → Type z₁} (params : ∀ s, α s → M s) :
    L[[α]].MSStructure M :=
  @instMSStructureSum S L (constantsOn α) M _ (constantsOnStructure params)

/-- Definitional unfolding of `MSStructure.withConstants`. -/
lemma MSStructure.withConstants_def {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {α : S → Type z₁} (params : ∀ s, α s → M s) :
    MSStructure.withConstants (L := L) params =
      @instMSStructureSum S L (constantsOn α) M _ (constantsOnStructure params) := rfl

/-- `MSStructure.withConstants params` is an expansion of `M` along `L.lhomWithConstants α`. -/
lemma LHom.isExpansionOn_withConstants {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] {α : S → Type z₁} (params : ∀ s, α s → M s) :
    @LHom.IsExpansionOn S L L[[α]] (L.lhomWithConstants α) M _
      (MSStructure.withConstants (L := L) params) :=
  @instIsExpansionOnSumInl S L (constantsOn α) M _ (constantsOnStructure params)

/- Global `MSStructure` instance on `L[[fun s ↦ ↥(A s)]]` for `A : ∀ s, Set (M s)`. -/
/-- Canonical `L[[fun s ↦ ↥(A s)]]`-structure on `M` interpreting each `a ∈ A s` as itself. -/
instance instMSStructureSetConstants {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] (A : ∀ s, Set (M s)) :
    L[[fun s ↦ ↥(A s)]].MSStructure M :=
  MSStructure.withConstants (L := L) (fun _ a ↦ a.val)

/-- Canonical `IsExpansionOn` instance for `L →ᴸ L[[fun s ↦ ↥(A s)]]`. -/
instance instIsExpansionOnSetConstants {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] (A : ∀ s, Set (M s)) :
    (L.lhomWithConstants (fun s ↦ ↥(A s))).IsExpansionOn M :=
  LHom.isExpansionOn_withConstants (L := L) (fun _ (a : ↥(A _)) ↦ a.val)

/-- Expansion compatibility along constant inclusion maps induced by `A ≤ B`. -/
instance instIsExpansionOnMapSetConstants {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] {A B : ∀ s, Set (M s)} (h : A ≤ B) :
    (LHom.mapConstants L (fun s (a : ↥(A s)) ↦
        (⟨a.val, h s a.property⟩ : ↥(B s)))).IsExpansionOn M where
  map_onFunction {n σ _} sym x :=
    match n, σ, sym, x with
    | _, _, Sum.inl _, _ => rfl
    | 0, _, Sum.inr _, _ => rfl
    | _ + 1, _, Sum.inr e, _ => e.elim
  map_onRelation {_ _} r := match r with | Sum.inl _ => rfl | Sum.inr e => e.elim

/-- Expansion compatibility of `ϕ.addConstants` on parameter expansions. -/
instance instIsExpansionOnAddSetConstants {L : MSLanguage.{u, v, w} S}
    {L' : MSLanguage.{u', v', w} S} {M : S → Type w₁} [MSStructure L M] [MSStructure L' M]
    (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M] (A : ∀ s, Set (M s)) :
    (ϕ.addConstants (fun s ↦ ↥(A s))).IsExpansionOn M where
  map_onFunction {n σ _} sym x :=
    match n, σ, sym, x with
    | _, _, Sum.inl f, y => ϕ.map_onFunction f y
    | 0, _, Sum.inr _, _ => rfl
    | _ + 1, _, Sum.inr e, _ => e.elim
  map_onRelation {_ _} r := match r with | Sum.inl r₀ => ϕ.map_onRelation r₀ | Sum.inr e => e.elim

/-- Evaluating the constant `con a` in `MSStructure.withConstants params` yields `params s a`. -/
@[simp] lemma constantMap_withConstants_con {L : MSLanguage.{u, v, w} S}
    {M : S → Type w₁} [L.MSStructure M] {α : S → Type z₁} (params : ∀ s, α s → M s)
    {s : S} (a : α s) :
    @constantMap S L[[α]] M (MSStructure.withConstants (L := L) params) s (con a) = params s a :=
  rfl

/-- Realization of `conTerm a` in any `L[[α]]`-structure equals `constantMap (con a)`. -/
@[simp, grind =] lemma realize_conTerm {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {β : S → Type z₂} {M : S → Type w₁} [L[[α]].MSStructure M] (v : ∀ s, β s → M s)
    {s : S} (a : α s) :
    (conTerm (L := L) (β := β) a).realize (M := M) v =
      constantMap (L := L[[α]]) (M := M) (con a) :=
  congrArg (MSStructure.funMap (L := L[[α]]) (con a)) (funext fun i ↦ i.elim0)

/-- Re-expanding the `L`-reduct of any `L[[β]]`-structure `M` by its constant interpretations
recovers the original `L[[β]]`-structure. -/
theorem MSStructure.withConstants_constantMap {L : MSLanguage.{u, v, w} S} {β : S → Type z₁}
    {M : S → Type w₁} (instβ : L[[β]].MSStructure M) :
    @MSStructure.withConstants S L M ((L.lhomWithConstants β).reduct M) β
      (fun s b ↦ @constantMap S L[[β]] M instβ s (con b)) = instβ := by
  let _ := instβ
  refine MSStructure.ext ?_ ?_
  · funext n τ s sym x
    cases sym with
    | inl _ => rfl
    | inr c =>
      cases n with
      | zero =>
        cases (funext fun i : Fin 0 ↦ i.elim0 : τ = Fin.elim0)
        cases (funext fun i : Fin 0 ↦ i.elim0 : x = fun i ↦ i.elim0)
        rfl
      | succ _ => exact c.elim
  · funext _ _ sym
    cases sym with | inl _ => rfl | inr e => exact e.elim

/-- Expansion compatibility of `LHom.mapConstants L g` between `withConstants` structures
associated to `paramsβ ∘ g` and `paramsβ`. -/
lemma LHom.isExpansionOn_mapConstants_withConstants {L : MSLanguage.{u, v, w} S}
    {α : S → Type z₁} {β : S → Type z₂} {M : S → Type w₁} [L.MSStructure M]
    (g : ∀ s, α s → β s) (paramsβ : ∀ s, β s → M s) :
    @LHom.IsExpansionOn S L[[α]] L[[β]] (LHom.mapConstants L g) M
      (MSStructure.withConstants (L := L) (fun s a ↦ paramsβ s (g s a)))
      (MSStructure.withConstants (L := L) paramsβ) := by
  refine @LHom.IsExpansionOn.mk S L[[α]] L[[β]] (LHom.mapConstants L g) M
    (MSStructure.withConstants (L := L) (fun s a ↦ paramsβ s (g s a)))
    (MSStructure.withConstants (L := L) paramsβ)
    (fun {n _ _} sym _ ↦ ?_) (fun {_ _} sym ↦ ?_)
  · cases sym with
    | inl _ => rfl
    | inr c => cases n with | zero => rfl | succ _ => exact c.elim
  · cases sym with | inl _ => rfl | inr e => exact e.elim

/-- Expansion compatibility of `LHom.mapConstants L g` from the `α`-constant expansion of the
`L`-reduct of an `L[[β]]`-structure `M` into `M`. -/
lemma LHom.isExpansionOn_mapConstants_reduct {L : MSLanguage.{u, v, w} S}
    {α : S → Type z₁} {β : S → Type z₂} {M : S → Type w₁} (instβ : L[[β]].MSStructure M)
    (g : ∀ s, α s → β s) :
    @LHom.IsExpansionOn S L[[α]] L[[β]] (LHom.mapConstants L g) M
      (@MSStructure.withConstants S L M ((L.lhomWithConstants β).reduct M) α
        (fun s a ↦ @constantMap S L[[β]] M instβ s (con (g s a))))
      instβ := by
  let strL := (L.lhomWithConstants β).reduct M
  let cβ : ∀ s, β s → M s := fun s b ↦ @constantMap S L[[β]] M instβ s (con b)
  rw [← MSStructure.withConstants_constantMap instβ]
  exact @LHom.isExpansionOn_mapConstants_withConstants S L α β M strL g cβ

end FirstOrder.MSLanguage

end ConstantExpansions

section ConstantsVarsEquiv

/- Explicit universe variables parameterize symbol, sort, carrier, and parameter universes. -/
universe u v w w₁ z₁ z₂

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {β : S → Type z₂}

/-- Relabeling free variables along the identity map leaves a bounded formula unchanged. -/
@[simp] lemma MSBoundedFormula.relabelFree_id {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    φ.relabelFree (fun ⦃_⦄ a ↦ a) = φ := by
  have hid : ∀ {Δ : List S},
      (fun ⦃r : S⦄ ↦ Sum.map (fun (a : α r) ↦ a) (@id (BVar Δ r))) = fun ⦃_⦄ x ↦ x := by
    intro _; funext _ x; cases x <;> rfl
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp only [relabelFree_equal, hid, MSTerm.relabel_id]
  | rel R ts => simp only [relabelFree_rel, hid, MSTerm.relabel_id]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih => simp [ih]

/-- Relabeling free variables commutes with existential quantification `MSBoundedFormula.ex`. -/
@[simp, grind =] lemma MSBoundedFormula.relabelFree_ex (g : ∀ ⦃s⦄, α s → β s) {Γ : List S}
    (s : S) (φ : L.MSBoundedFormula α (s :: Γ)) :
    (φ.ex s).relabelFree g = (φ.relabelFree g).ex s := by
  calc (φ.ex s).relabelFree g
      = ∼(((∼φ).all s).relabelFree g) := MSBoundedFormula.relabelFree_not g _
    _ = ∼(((∼φ).relabelFree g).all s) := congrArg (∼·) (MSBoundedFormula.relabelFree_all g s _)
    _ = (φ.relabelFree g).ex s :=
      congrArg (fun ξ ↦ ∼(ξ.all s)) (MSBoundedFormula.relabelFree_not g φ)

/-- Converts an `L[[α]]`-term in variables `β` into an `L`-term in variables `α ⊕ β`. -/
def MSTerm.constantsToVars :
    ∀ {s : S}, L[[α]].MSTerm β s → L.MSTerm (fun r ↦ α r ⊕ β r) s
  | _, .var b => .var (Sum.inr b)
  | _, .func (Sum.inl f) ts => .func f (fun i ↦ constantsToVars (ts i))
  | _, .func (n := 0) (Sum.inr a) _ => .var (Sum.inl a)
  | _, .func (n := _ + 1) (Sum.inr e) _ => e.elim

/-- Converts an `L`-term in variables `α ⊕ β` into an `L[[α]]`-term in variables `β`. -/
def MSTerm.varsToConstants :
    ∀ {s : S}, L.MSTerm (fun r ↦ α r ⊕ β r) s → L[[α]].MSTerm β s
  | _, .var (Sum.inl a) => conTerm a
  | _, .var (Sum.inr b) => .var b
  | _, .func f ts => .func (Sum.inl f) (fun i ↦ varsToConstants (ts i))

/-- Canonical bijection `L[[α]].MSTerm β s ≃ L.MSTerm (fun r ↦ α r ⊕ β r) s`. -/
@[simps] def MSTerm.constantsVarsEquiv {s : S} :
    L[[α]].MSTerm β s ≃ L.MSTerm (fun r ↦ α r ⊕ β r) s where
  toFun := MSTerm.constantsToVars
  invFun := MSTerm.varsToConstants
  left_inv t := by
    induction t with
    | var => rfl
    | @func n σ s₀ sym ts ih =>
      cases sym with
      | inl f => exact congrArg (MSTerm.func (Sum.inl f)) (funext ih)
      | inr c =>
        cases n with
        | zero =>
          dsimp [constantsToVars, varsToConstants, conTerm, con]
          have hσ : σ = Fin.elim0 := funext fun i ↦ i.elim0
          subst hσ
          exact congrArg (MSTerm.func (L := L[[α]]) (n := 0) (σ := Fin.elim0) (s := s₀) (Sum.inr c))
            (funext fun i ↦ i.elim0)
        | succ _ => exact c.elim
  right_inv t := by
    induction t with
    | var x => cases x <;> rfl
    | func f _ ih => exact congrArg (MSTerm.func f) (funext ih)

/-- Evaluation of an `L[[α]]`-term in `(M, params)` agrees with evaluation of its
variable-translated `L`-term under `Sum.elim (params r) (v r)`. -/
theorem MSTerm.realize_constantsVarsEquiv {M : S → Type w₁} [L.MSStructure M]
    (params : ∀ s, α s → M s) (v : ∀ s, β s → M s) {s : S} (t : L[[α]].MSTerm β s) :
    (MSTerm.constantsVarsEquiv t).realize (fun r ↦ Sum.elim (params r) (v r)) =
      @MSTerm.realize S L[[α]] M (MSStructure.withConstants (L := L) params) β v s t := by
  induction t with
  | var => rfl
  | @func n _ _ sym _ ih =>
    cases sym with
    | inl f => exact congrArg (MSStructure.funMap f) (funext ih)
    | inr c => cases n with | zero => rfl | succ _ => exact c.elim

/-- Term-level helper swapping `(α r ⊕ β r) ⊕ BVar Γ r` with `α r ⊕ (β r ⊕ BVar Γ r)`. -/
@[simps!] def MSTerm.constantsVarsBoundedEquiv {Γ : List S} {s : S} :
    L[[α]].MSTerm (fun r ↦ β r ⊕ BVar Γ r) s ≃
      L.MSTerm (fun r ↦ (α r ⊕ β r) ⊕ BVar Γ r) s :=
  MSTerm.constantsVarsEquiv.trans
    { toFun := MSTerm.relabel fun ⦃_⦄ x ↦ (_root_.Equiv.sumAssoc _ _ _).symm x
      invFun := MSTerm.relabel fun ⦃_⦄ x ↦ _root_.Equiv.sumAssoc _ _ _ x
      left_inv := fun t ↦ by simp [MSTerm.relabel_relabel]
      right_inv := fun t ↦ by simp [MSTerm.relabel_relabel] }

/-- Converts an `L[[α]]`-bounded formula in `β` to an `L`-bounded formula in `α ⊕ β`. -/
def MSBoundedFormula.constantsToVars :
    ∀ {Γ : List S}, L[[α]].MSBoundedFormula β Γ → L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (MSTerm.constantsVarsBoundedEquiv t₁)
      (MSTerm.constantsVarsBoundedEquiv t₂)
  | _, .rel (Sum.inl R) ts => .rel R (fun i ↦ MSTerm.constantsVarsBoundedEquiv (ts i))
  | _, .rel (Sum.inr e) _ => e.elim
  | _, .imp φ₁ φ₂ => .imp (constantsToVars φ₁) (constantsToVars φ₂)
  | _, .all s₀ θ => .all s₀ (constantsToVars θ)

/-- Converts an `L`-bounded formula in `α ⊕ β` to an `L[[α]]`-bounded formula in `β`. -/
def MSBoundedFormula.varsToConstants :
    ∀ {Γ : List S}, L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ → L[[α]].MSBoundedFormula β Γ
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (MSTerm.constantsVarsBoundedEquiv.symm t₁)
      (MSTerm.constantsVarsBoundedEquiv.symm t₂)
  | _, .rel R ts => .rel (Sum.inl R) (fun i ↦ MSTerm.constantsVarsBoundedEquiv.symm (ts i))
  | _, .imp φ₁ φ₂ => .imp (varsToConstants φ₁) (varsToConstants φ₂)
  | _, .all s₀ θ => .all s₀ (varsToConstants θ)

/-- Canonical bijection between `L[[α]]`-bounded formulas in `β` and `L`-bounded formulas in
`α ⊕ β`. -/
@[simps] def MSBoundedFormula.constantsVarsEquiv {Γ : List S} :
    L[[α]].MSBoundedFormula β Γ ≃ L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ where
  toFun := MSBoundedFormula.constantsToVars
  invFun := MSBoundedFormula.varsToConstants
  left_inv φ := by
    induction φ with
    | falsum => rfl
    | equal _ _ =>
      dsimp only [constantsToVars, varsToConstants]; simp only [_root_.Equiv.symm_apply_apply]
    | rel R _ => cases R with
      | inl _ =>
        dsimp only [constantsToVars, varsToConstants]; simp only [_root_.Equiv.symm_apply_apply]
      | inr e => exact e.elim
    | imp _ _ ih₁ ih₂ => exact congrArg₂ MSBoundedFormula.imp ih₁ ih₂
    | all s₀ _ ih => exact congrArg (MSBoundedFormula.all s₀) ih
  right_inv ψ := by
    induction ψ with
    | falsum => rfl
    | equal _ _ =>
      dsimp only [constantsToVars, varsToConstants]; simp only [_root_.Equiv.apply_symm_apply]
    | rel _ _ =>
      dsimp only [constantsToVars, varsToConstants]; simp only [_root_.Equiv.apply_symm_apply]
    | imp _ _ ih₁ ih₂ => exact congrArg₂ MSBoundedFormula.imp ih₁ ih₂
    | all s₀ _ ih => exact congrArg (MSBoundedFormula.all s₀) ih

/-- `MSBoundedFormula.constantsToVars` distributes over implication. -/
@[simp, grind =] lemma MSBoundedFormula.constantsToVars_imp {Γ : List S}
    (φ₁ φ₂ : L[[α]].MSBoundedFormula β Γ) :
    MSBoundedFormula.constantsToVars (φ₁.imp φ₂) =
      (MSBoundedFormula.constantsToVars φ₁).imp (MSBoundedFormula.constantsToVars φ₂) := rfl

/-- `MSBoundedFormula.varsToConstants` distributes over implication. -/
@[simp, grind =] lemma MSBoundedFormula.varsToConstants_imp {Γ : List S}
    (ψ₁ ψ₂ : L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ) :
    MSBoundedFormula.varsToConstants (L := L) (ψ₁.imp ψ₂) =
      (MSBoundedFormula.varsToConstants ψ₁).imp (MSBoundedFormula.varsToConstants ψ₂) := rfl

/-- `constantsToVars` is a left inverse to `varsToConstants`. -/
@[simp, grind =] lemma MSBoundedFormula.constantsToVars_varsToConstants {Γ : List S}
    (ψ : L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ) :
    MSBoundedFormula.constantsToVars (MSBoundedFormula.varsToConstants (L := L) ψ) = ψ :=
  MSBoundedFormula.constantsVarsEquiv.right_inv ψ

/-- `varsToConstants` is a left inverse to `constantsToVars`. -/
@[simp, grind =] lemma MSBoundedFormula.varsToConstants_constantsToVars {Γ : List S}
    (φ : L[[α]].MSBoundedFormula β Γ) :
    MSBoundedFormula.varsToConstants (MSBoundedFormula.constantsToVars φ) = φ :=
  MSBoundedFormula.constantsVarsEquiv.left_inv φ

/-- Satisfaction of an `L[[α]]`-bounded formula agrees with satisfaction of its `L`-translation
under `Sum.elim (params r) (v r)`. -/
theorem MSBoundedFormula.realize_constantsVarsEquiv {M : S → Type w₁} [L.MSStructure M]
    (params : ∀ s, α s → M s) {Γ : List S} (φ : L[[α]].MSBoundedFormula β Γ)
    (v : ∀ s, β s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (MSBoundedFormula.constantsVarsEquiv φ).Realize (fun r ↦ Sum.elim (params r) (v r)) xs ↔
      @MSBoundedFormula.Realize S L[[α]] M
        (MSStructure.withConstants (L := L) params) β Γ φ v xs := by
  let _ : L[[α]].MSStructure M := MSStructure.withConstants (L := L) params
  have hterm : ∀ {Δ : List S} (ys : ∀ ⦃s⦄, BVar Δ s → M s) {s : S}
      (t : L[[α]].MSTerm (fun r ↦ β r ⊕ BVar Δ r) s),
      (MSTerm.constantsVarsBoundedEquiv t).realize
        (fun r ↦ Sum.elim (Sum.elim (params r) (v r)) (@ys r)) =
        t.realize (fun r ↦ Sum.elim (v r) (@ys r)) := by
    intro _ ys _ t
    simp only [MSTerm.constantsVarsBoundedEquiv, _root_.Equiv.trans_apply,
      _root_.Equiv.coe_fn_mk, MSTerm.realize_relabel]
    rw [← MSTerm.realize_constantsVarsEquiv (L := L) params (fun r ↦ Sum.elim (v r) (@ys r)) t]
    congr 1; funext _ x; rcases x with _ | (_ | _) <;> rfl
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change (MSTerm.constantsVarsBoundedEquiv t₁).realize _ =
      (MSTerm.constantsVarsBoundedEquiv t₂).realize _ ↔ _
    simp only [hterm, MSBoundedFormula.realize_equal]
  | rel R ts =>
    cases R with
    | inl R₀ =>
      change (fun i ↦ (MSTerm.constantsVarsBoundedEquiv (ts i)).realize _) ∈
        MSStructure.relMap R₀ ↔ _
      simp only [hterm]; rfl
    | inr e => exact e.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change ((constantsToVars φ₁).Realize _ xs → (constantsToVars φ₂).Realize _ xs) ↔
      (φ₁.Realize v xs → φ₂.Realize v xs)
    exact imp_congr (ih₁ xs) (ih₂ xs)
  | all s₀ θ ih =>
    change (∀ a, (constantsToVars θ).Realize _ (BVar.cons a xs)) ↔
      ∀ a, θ.Realize v (BVar.cons a xs)
    exact forall_congr' fun a ↦ ih (BVar.cons a xs)

/-- Canonical bijection `L[[α]].MSFormula β ≃ L.MSFormula (fun r ↦ α r ⊕ β r)`. -/
@[simps!] def MSFormula.constantsVarsEquiv :
    L[[α]].MSFormula β ≃ L.MSFormula (fun r ↦ α r ⊕ β r) :=
  MSBoundedFormula.constantsVarsEquiv

/-- Definitional unfolding of `MSFormula.constantsVarsEquiv`. -/
lemma MSFormula.constantsVarsEquiv_def :
    MSFormula.constantsVarsEquiv (L := L) (α := α) (β := β) =
      MSBoundedFormula.constantsVarsEquiv := rfl

/-- Canonical bijection `L[[α]].MSSentence ≃ L.MSFormula α`. -/
@[simps!] def MSSentence.constantsVarsEquiv :
    L[[α]].MSSentence ≃ L.MSFormula α :=
  MSFormula.constantsVarsEquiv.trans
    { toFun := MSBoundedFormula.relabelFree fun ⦃_⦄ x ↦ x.elim id Empty.elim
      invFun := MSBoundedFormula.relabelFree fun ⦃_⦄ a ↦ Sum.inl a
      left_inv := fun φ ↦ by
        rw [MSBoundedFormula.relabelFree_relabelFree]
        have h : (fun ⦃r : S⦄ (x : α r ⊕ Empty) ↦ Sum.inl (x.elim id Empty.elim) :
            ∀ ⦃r⦄, α r ⊕ Empty → α r ⊕ Empty) = fun ⦃_⦄ x ↦ x := by
          funext _ x; cases x with | inl _ => rfl | inr e => exact e.elim
        rw [h, MSBoundedFormula.relabelFree_id]
      right_inv := fun ψ ↦ by
        rw [MSBoundedFormula.relabelFree_relabelFree]; exact MSBoundedFormula.relabelFree_id ψ }

/-- Satisfaction of an `L[[α]]`-sentence in `(M, params)` agrees with satisfaction of its
variable-translated `L`-formula under `params`. -/
theorem MSSentence.realize_constantsVarsEquiv {M : S → Type w₁} [L.MSStructure M]
    (params : ∀ s, α s → M s) (φ : L[[α]].MSSentence) :
    (MSSentence.constantsVarsEquiv φ).Realize params ↔
      @MSSentence.Realize S L[[α]] M (MSStructure.withConstants (L := L) params) φ := by
  let _ : L[[α]].MSStructure M := MSStructure.withConstants (L := L) params
  have hrel : (MSSentence.constantsVarsEquiv φ).Realize params ↔
      (MSBoundedFormula.constantsVarsEquiv φ).Realize
        (fun r ↦ Sum.elim (params r) Empty.elim) BVar.elimNil := by
    rw [MSFormula.realize_iff]
    dsimp [MSSentence.constantsVarsEquiv, MSFormula.constantsVarsEquiv]
    rw [MSBoundedFormula.realize_relabelFree]
    exact Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize (MSBoundedFormula.constantsVarsEquiv φ))
      (funext fun _ ↦ funext fun x ↦ by cases x with | inl _ => rfl | inr e => exact e.elim) rfl)
  exact hrel.trans (MSBoundedFormula.realize_constantsVarsEquiv (L := L) params φ
    (fun _ ↦ Empty.elim) BVar.elimNil)

end FirstOrder.MSLanguage

end ConstantsVarsEquiv
