module

public import PaperLib.ModelTheory.MultiSorted.Prenex

/-!
# Multi-Sorted Hilbert-Style Proof Calculus, Derived Rules, and Soundness

This module develops simultaneous bound-variable substitution (`substBound`), head-variable
substitution (`substHead`), and finite-arity iterated implication (`impOfFin`) for multi-sorted
first-order bounded formulas `L.MSBoundedFormula α Γ`, defines a Hilbert-style proof calculus
(`IsMSLogicalAxiom` and `MSTheory.HilbertProves`) over arbitrary multi-sorted languages `L` on a
sort type `S : Type w`, establishes derived propositional and quantifier rules, the Deduction
Theorem, syntactic compactness, universal-closure equivalence (`hilbertProves_alls_iff`), and
soundness (`IsMSLogicalAxiom.realize`, `MSTheory.HilbertProves.sound`, `modelsNonempty`,
`IsSatisfiableNonempty.isSyntacticallyConsistent`) over nonempty-sort structures
`[∀ s, Nonempty (M s)]`, together with positive and negative two-sorted witnesses and an
empty-sort sharpness counterexample.

## Main declarations

- `FirstOrder.MSLanguage.MSBoundedFormula.substBound`, `substBound_id`, `substBound_substBound`,
  `realize_substBound`, `weakenHead_eq_substBound`, `substHead`, `substHead_def`,
  `realize_substHead`, `substHead_weakenHead`, `impOfFin`, `realize_impOfFin`,
  `LHom.onBoundedFormula_substBound`, `LHom.onBoundedFormula_weakenHead`,
  `LHom.onBoundedFormula_substHead`, `LHom.onBoundedFormula_impOfFin`: substitution and iterated
  implication.
- `FirstOrder.MSLanguage.IsMSLogicalAxiom`, `IsMSLogicalAxiom.onLHom`, `MSTheory.HilbertProves`,
  `MSTheory.IsSyntacticallyConsistent`, `MSTheory.ModelsNonempty`, `MSTheory.IsSatisfiableNonempty`,
  `MSTheory.ModelsFormulaNonempty`: logical axioms, Hilbert provability, and nonempty-sort
  semantics.
- `FirstOrder.MSLanguage.MSTheory.HilbertProves.mono`, `onLHom`, `id`, `imp_trans`, `efq`,
  `not_not_elim`, `by_contra`, `not_not_intro`, `contrapose`, `and_intro`, `and_left`,
  `and_right`, `or_inl`, `or_inr`, `or_elim`, `iff_intro`, `iff_mp`, `iff_mpr`, `all_inst`,
  `all_self`, `ex_intro`, `ex_elim`, `mp_impOfFin`, `deduction`, `deduction_iff`,
  `MSTheory.hilbertProves_iff_exists_finset_subset`, `MSTheory.hilbertProves_alls_iff`:
  derived rules, Deduction Theorem, syntactic compactness, and universal-closure equivalence.
- `FirstOrder.MSLanguage.IsMSLogicalAxiom.realize`, `MSTheory.HilbertProves.sound`,
  `MSTheory.HilbertProves.modelsFormulaNonempty`, `MSTheory.HilbertProves.modelsNonempty`,
  `MSTheory.IsSatisfiableNonempty.isSatisfiable`,
  `MSTheory.IsSatisfiableNonempty.isSyntacticallyConsistent`: soundness over nonempty-sort models.
- `FirstOrder.MSLanguage.hilbertProves_empty_top_twoSorted`,
  `not_hilbertProves_empty_bot_twoSorted`, `exists_isSatisfiableNonempty_twoSorted`,
  `not_isSyntacticallyConsistent_singleton_bot_twoSorted`, `isMSLogicalAxiom_propK_bot_twoSorted`,
  `not_isMSLogicalAxiom_bot_twoSorted`, `exists_allNonempty_fail_of_empty_sort`: two-sorted
  witnesses and empty-sort sharpness counterexample.

## References

* Stefan Hetzl, Jannik Vierling, *Quantifier-free induction for lists*, arXiv:2305.08682 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v u' v' w w₁ z₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w}

/-! ### 1. Bound-Variable Substitution, Head Substitution, and Iterated Implication -/

namespace MSBoundedFormula

section SubstHelpers

variable {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}

private lemma term_relabel_func {β γ : S → Type*} (g : ∀ ⦃s⦄, β s → γ s) {n : ℕ}
    {σ : Fin n → S} {s : S} (f : L.Functions n σ s) (ts : ∀ i, L.MSTerm β (σ i)) :
    (MSTerm.func f ts).relabel g = .func f (fun i ↦ (ts i).relabel g) := rfl

private lemma term_subst_func {β γ : S → Type*} (tf : ∀ ⦃s⦄, β s → L.MSTerm γ s) {n : ℕ}
    {σ : Fin n → S} {s : S} (f : L.Functions n σ s) (ts : ∀ i, L.MSTerm β (σ i)) :
    (MSTerm.func f ts).subst tf = .func f (fun i ↦ (ts i).subst tf) := rfl

private lemma term_subst_var {β : S → Type*} {s : S} (t : L.MSTerm β s) :
    t.subst (fun ⦃_⦄ a ↦ .var a) = t := by
  induction t with | var => rfl | func _ _ ih => simp only [term_subst_func, ih]

private lemma term_subst_subst {β γ δ : S → Type*} {s : S} (t : L.MSTerm β s)
    (σ : ∀ ⦃r⦄, β r → L.MSTerm γ r) (τ : ∀ ⦃r⦄, γ r → L.MSTerm δ r) :
    (t.subst σ).subst τ = t.subst (fun ⦃_⦄ x ↦ (σ x).subst τ) := by
  induction t with | var => rfl | func _ _ ih => simp only [term_subst_func, ih]

private lemma term_relabel_eq_subst {β γ : S → Type*} {s : S} (t : L.MSTerm β s)
    (g : ∀ ⦃r⦄, β r → γ r) : t.relabel g = t.subst (fun ⦃_⦄ a ↦ .var (g a)) := by
  induction t with | var => rfl | func _ _ ih => simp only [term_relabel_func, term_subst_func, ih]

private lemma term_relabel_subst {β γ δ : S → Type*} {s : S} (t : L.MSTerm β s)
    (g : ∀ ⦃r⦄, β r → γ r) (σ : ∀ ⦃r⦄, γ r → L.MSTerm δ r) :
    (t.relabel g).subst σ = t.subst (fun ⦃_⦄ a ↦ σ (g a)) := by
  rw [term_relabel_eq_subst, term_subst_subst]; rfl

private lemma term_subst_relabel {β γ δ : S → Type*} {s : S} (t : L.MSTerm β s)
    (σ : ∀ ⦃r⦄, β r → L.MSTerm γ r) (g : ∀ ⦃r⦄, γ r → δ r) :
    (t.subst σ).relabel g = t.subst (fun ⦃_⦄ a ↦ (σ a).relabel g) := by
  simp only [term_relabel_eq_subst, term_subst_subst]

private lemma mapVars_falsum {β : S → Type*} {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) :
    (MSBoundedFormula.falsum : L.MSBoundedFormula α Γ).mapVars g = .falsum := rfl

private lemma mapVars_equal {β : S → Type*} {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) {s : S}
    (t₁ t₂ : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    (MSBoundedFormula.equal t₁ t₂).mapVars g = .equal (t₁.relabel g) (t₂.relabel g) := rfl

private lemma mapVars_rel {β : S → Type*} {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
    (ts : ∀ i, L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (σ i)) :
    (MSBoundedFormula.rel R ts).mapVars g = .rel R (fun i ↦ (ts i).relabel g) := rfl

private lemma mapVars_all {β : S → Type*} {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) (s₀ : S) (φ : L.MSBoundedFormula α (s₀ :: Γ)) :
    (φ.all s₀).mapVars g = (φ.mapVars (BVar.liftVarMap g)).all s₀ := rfl

private lemma renameBound_eq_mapVars {Γ Δ : List S} (ρ : ∀ ⦃s⦄, BVar Γ s → BVar Δ s)
    (φ : L.MSBoundedFormula α Γ) :
    φ.renameBound ρ = φ.mapVars (fun _ ↦ Sum.map id fun v ↦ ρ v) := rfl

private lemma realize_bdEqual {M : S → Type w₁} [L.MSStructure M] {Γ : List S} {s : S}
    (t₁ t₂ : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) (v : ∀ r, α r → M r)
    (xs : ∀ ⦃r⦄, BVar Γ r → M r) :
    (t₁ =' t₂).Realize v xs ↔
      t₁.realize (fun r ↦ Sum.elim (v r) (@xs r)) =
        t₂.realize (fun r ↦ Sum.elim (v r) (@xs r)) := Iff.rfl

/-- Simultaneously substitutes terms `σ` for the bound variables in context `Γ` of a bounded
formula `φ : L.MSBoundedFormula α Γ`, producing a bounded formula in context `Δ` while keeping
free variables in `α` unchanged. -/
def substBound : ∀ {Γ Δ : List S}, L.MSBoundedFormula α Γ →
    (∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s) → L.MSBoundedFormula α Δ
  | _, _, .falsum, _ => .falsum
  | _, _, .equal t₁ t₂, σ =>
      .equal (t₁.subst fun ⦃s⦄ x ↦ Sum.elim (fun a ↦ .var (.inl a)) (@σ s) x)
        (t₂.subst fun ⦃s⦄ x ↦ Sum.elim (fun a ↦ .var (.inl a)) (@σ s) x)
  | _, _, .rel R ts, σ =>
      .rel R (fun i ↦ (ts i).subst fun ⦃s⦄ x ↦ Sum.elim (fun a ↦ .var (.inl a)) (@σ s) x)
  | _, _, .imp φ₁ φ₂, σ => (substBound φ₁ σ).imp (substBound φ₂ σ)
  | _, _, .all s₀ φ, σ =>
      (substBound φ (BVar.cons (.var (.inr .zero))
        (fun ⦃_⦄ v ↦ (σ v).relabel (fun ⦃_⦄ ↦ Sum.map id BVar.succ)))).all s₀

@[simp, grind =] theorem substBound_falsum {Γ Δ : List S}
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s) :
    (MSBoundedFormula.falsum : L.MSBoundedFormula α Γ).substBound σ = .falsum := rfl

theorem substBound_equal {Γ Δ : List S} {s : S}
    (t₁ t₂ : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s)
    (σ : ∀ ⦃r⦄, BVar Γ r → L.MSTerm (fun q ↦ α q ⊕ BVar Δ q) r) :
    (MSBoundedFormula.equal t₁ t₂).substBound σ =
      .equal (t₁.subst fun ⦃r⦄ x ↦ Sum.elim (fun a ↦ .var (.inl a)) (@σ r) x)
        (t₂.subst fun ⦃r⦄ x ↦ Sum.elim (fun a ↦ .var (.inl a)) (@σ r) x) := rfl

theorem substBound_rel {Γ Δ : List S} {n : ℕ} {τ : Fin n → S} (R : L.Relations n τ)
    (ts : ∀ i, L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (τ i))
    (σ : ∀ ⦃r⦄, BVar Γ r → L.MSTerm (fun q ↦ α q ⊕ BVar Δ q) r) :
    (MSBoundedFormula.rel R ts).substBound σ =
      .rel R (fun i ↦ (ts i).subst fun ⦃r⦄ x ↦ Sum.elim (fun a ↦ .var (.inl a)) (@σ r) x) := rfl

@[simp, grind =] theorem substBound_imp {Γ Δ : List S} (φ₁ φ₂ : L.MSBoundedFormula α Γ)
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s) :
    (φ₁ ⟹ φ₂).substBound σ = (φ₁.substBound σ) ⟹ (φ₂.substBound σ) := rfl

@[simp, grind =] theorem substBound_not {Γ Δ : List S} (φ : L.MSBoundedFormula α Γ)
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s) :
    (∼φ).substBound σ = ∼(φ.substBound σ) := rfl

theorem substBound_all {Γ Δ : List S} {s₀ : S} (φ : L.MSBoundedFormula α (s₀ :: Γ))
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s) :
    (φ.all s₀).substBound σ =
      (φ.substBound (BVar.cons (.var (.inr .zero))
        (fun ⦃_⦄ v ↦ (σ v).relabel (fun ⦃_⦄ ↦ Sum.map id BVar.succ)))).all s₀ := rfl

/-- Substituting the identity bound-variable assignment leaves a bounded formula unchanged. -/
@[simp] theorem substBound_id {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    φ.substBound (fun ⦃_⦄ v ↦ .var (.inr v)) = φ := by
  have hv : ∀ (Ξ : List S),
      (fun ⦃r⦄ (x : α r ⊕ BVar Ξ r) ↦ Sum.elim (fun a ↦ .var (.inl a))
        (fun v : BVar Ξ r ↦ (MSTerm.var (.inr v) : L.MSTerm (fun q ↦ α q ⊕ BVar Ξ q) r)) x) =
      fun ⦃_⦄ x ↦ .var x := fun _ ↦ by funext r x; cases x <;> rfl
  induction φ with
  | falsum => rfl
  | @equal Γ₀ s t₁ t₂ => rw [substBound_equal, hv Γ₀, term_subst_var, term_subst_var]
  | @rel Γ₀ _ _ R ts => simp only [substBound_rel, hv Γ₀, term_subst_var]
  | imp _ _ ih₁ ih₂ => rw [substBound_imp, ih₁, ih₂]
  | @all Γ₀ s₀ θ ih =>
    rw [substBound_all]
    have hcons : BVar.cons (.var (.inr .zero) : L.MSTerm (fun r ↦ α r ⊕ BVar (s₀ :: Γ₀) r) s₀)
        (fun ⦃_⦄ v ↦ (.var (.inr v) : L.MSTerm (fun r ↦ α r ⊕ BVar Γ₀ r) _).relabel
          (fun ⦃_⦄ ↦ Sum.map id BVar.succ)) =
        (fun ⦃_⦄ v ↦ .var (.inr v)) := by funext _ u; cases u <;> rfl
    rw [hcons, ih]

/-- Composition law for simultaneous bound-variable substitution `MSBoundedFormula.substBound`. -/
theorem substBound_substBound {Γ Δ Ξ : List S} (φ : L.MSBoundedFormula α Γ)
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s)
    (τ : ∀ ⦃s⦄, BVar Δ s → L.MSTerm (fun r ↦ α r ⊕ BVar Ξ r) s) :
    (φ.substBound σ).substBound τ =
      φ.substBound (fun ⦃_⦄ v ↦ (σ v).subst
        fun ⦃r⦄ x ↦ Sum.elim (fun a ↦ .var (.inl a)) (@τ r) x) := by
  have hc : ∀ {A B C : List S}
      (σ' : ∀ ⦃s⦄, BVar A s → L.MSTerm (fun r ↦ α r ⊕ BVar B r) s)
      (τ' : ∀ ⦃s⦄, BVar B s → L.MSTerm (fun r ↦ α r ⊕ BVar C r) s),
      (fun ⦃r⦄ (x : α r ⊕ BVar A r) ↦
        (Sum.elim (fun a ↦ .var (.inl a)) (@σ' r) x).subst
          (fun ⦃q⦄ y ↦ Sum.elim (fun a ↦ .var (.inl a)) (@τ' q) y)) =
      (fun ⦃r⦄ x ↦ Sum.elim (fun a ↦ .var (.inl a))
        (fun v ↦ (σ' v).subst (fun ⦃q⦄ y ↦ Sum.elim (fun a ↦ .var (.inl a)) (@τ' q) y)) x) :=
    fun _ _ ↦ by funext r x; cases x <;> rfl
  induction φ generalizing Δ Ξ with
  | falsum => rfl
  | equal _ _ => simp only [substBound_equal, term_subst_subst, hc]
  | rel _ _ => simp only [substBound_rel, term_subst_subst, hc]
  | imp _ _ ih₁ ih₂ => simp only [substBound_imp, ih₁, ih₂]
  | @all Γ₀ s₀ θ ih =>
    simp only [substBound_all, ih]
    congr 2; funext _ u; cases u with
    | zero => rfl
    | succ w =>
      simp only [BVar.cons_succ, term_relabel_subst, term_subst_relabel]
      congr 1; funext r x; cases x <;> rfl

/-- Realization equivalence for simultaneous bound-variable substitution `substBound`. -/
@[simp, grind =]
theorem realize_substBound {M : S → Type w₁} [L.MSStructure M] {Γ Δ : List S}
    (φ : L.MSBoundedFormula α Γ)
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Δ s → M s) :
    (φ.substBound σ).Realize v xs ↔
      φ.Realize v (fun ⦃_⦄ u ↦ (σ u).realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  have hv : ∀ {A B : List S} (σ' : ∀ ⦃s⦄, BVar A s → L.MSTerm (fun r ↦ α r ⊕ BVar B r) s)
      (ys : ∀ ⦃s⦄, BVar B s → M s) (r : S) (x : α r ⊕ BVar A r),
      (Sum.elim (fun a ↦ .var (.inl a)) (@σ' r) x).realize (fun q ↦ Sum.elim (v q) (@ys q)) =
      Sum.elim (v r) (fun u ↦ (σ' u).realize (fun q ↦ Sum.elim (v q) (@ys q))) x := by
    intro _ _ _ _ _ x; cases x <;> rfl
  induction φ generalizing Δ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [substBound_equal, realize_equal, MSTerm.realize_subst]
    refine iff_of_eq (congrArg₂ (· = ·) ?_ ?_) <;>
      exact congrArg (fun fn ↦ MSTerm.realize fn _) (funext fun r ↦ funext (hv σ xs r))
  | rel R ts =>
    simp only [substBound_rel, realize_rel, MSTerm.realize_subst]
    refine iff_of_eq (congrArg (· ∈ MSStructure.relMap R) (funext fun i ↦ ?_))
    exact congrArg (fun fn ↦ MSTerm.realize fn (ts i)) (funext fun r ↦ funext (hv σ xs r))
  | imp _ _ ih₁ ih₂ => simp only [substBound_imp, realize_imp, ih₁, ih₂]
  | @all Γ₀ s₀ θ ih =>
    simp only [substBound_all, realize_all, ih]
    refine forall_congr' fun a ↦ iff_of_eq (congrArg (θ.Realize v) ?_)
    funext _ u; cases u with
    | zero => rfl
    | succ w =>
      simp only [BVar.cons_succ, MSTerm.realize_relabel]
      congr 1; funext r x; cases x <;> rfl

private lemma renameBound_eq_substBound {Γ Δ : List S} (ρ : ∀ ⦃s⦄, BVar Γ s → BVar Δ s)
    (φ : L.MSBoundedFormula α Γ) :
    φ.renameBound ρ = φ.substBound (fun ⦃_⦄ v ↦ .var (.inr (ρ v))) := by
  induction φ generalizing Δ with
  | falsum => rw [renameBound_eq_mapVars, mapVars_falsum, substBound_falsum]
  | equal t₁ t₂ =>
    rw [renameBound_eq_mapVars, mapVars_equal, substBound_equal]
    refine congrArg₂ MSBoundedFormula.equal ?_ ?_ <;>
      · rw [term_relabel_eq_subst]; congr 1; funext r x; cases x <;> rfl
  | rel R ts =>
    rw [renameBound_eq_mapVars, mapVars_rel, substBound_rel]
    refine congrArg (MSBoundedFormula.rel R) (funext fun i ↦ ?_)
    rw [term_relabel_eq_subst]; congr 1; funext r x; cases x <;> rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [renameBound_eq_mapVars, mapVars_imp, substBound_imp, ← renameBound_eq_mapVars,
      ← renameBound_eq_mapVars, ih₁, ih₂]
  | @all Γ₀ s₀ θ ih =>
    rw [renameBound_eq_mapVars, mapVars_all, substBound_all]
    have hlift :
        BVar.liftVarMap (α := α) (β := α) (s₀ := s₀) (Γ := Γ₀) (Δ := Δ)
          (fun _ ↦ Sum.map id fun v ↦ ρ v) =
        fun r ↦ Sum.map id fun (v : BVar (s₀ :: Γ₀) r) ↦
          BVar.cons (M := fun q ↦ BVar (s₀ :: Δ) q) BVar.zero (fun ⦃_⦄ w ↦ (ρ w).succ) v := by
      funext r x; rcases x with _ | (_ | _) <;> rfl
    rw [hlift, ← renameBound_eq_mapVars, ih]
    congr 2; funext _ u; cases u <;> rfl

/-- Weakening the innermost bound variable via `weakenHead` coincides with simultaneous
bound-variable substitution shifting every bound variable by `BVar.succ`. -/
theorem weakenHead_eq_substBound {Γ : List S} (s : S) (φ : L.MSBoundedFormula α Γ) :
    φ.weakenHead s = φ.substBound (fun ⦃_⦄ v ↦ .var (.inr v.succ)) := by
  rw [weakenHead_def]; exact renameBound_eq_substBound _ φ

/-- Substitutes a term `t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s₀` for the innermost bound
variable `BVar.zero` of sort `s₀`, shifting remaining bound variables down by one. -/
def substHead {s₀ : S} {Γ : List S} (φ : L.MSBoundedFormula α (s₀ :: Γ))
    (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s₀) : L.MSBoundedFormula α Γ :=
  φ.substBound (BVar.cons t fun ⦃_⦄ v ↦ .var (.inr v))

/-- Definitional equation unfolding `MSBoundedFormula.substHead`. -/
theorem substHead_def {s₀ : S} {Γ : List S} (φ : L.MSBoundedFormula α (s₀ :: Γ))
    (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s₀) :
    φ.substHead t = φ.substBound (BVar.cons t fun ⦃_⦄ v ↦ .var (.inr v)) := rfl

/-- Realization of `MSBoundedFormula.substHead` evaluates the innermost bound variable at `t`. -/
@[simp, grind =]
theorem realize_substHead {M : S → Type w₁} [L.MSStructure M] {s₀ : S} {Γ : List S}
    (φ : L.MSBoundedFormula α (s₀ :: Γ)) (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s₀)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (φ.substHead t).Realize v xs ↔
      φ.Realize v (BVar.cons (t.realize (fun r ↦ Sum.elim (v r) (@xs r))) xs) := by
  rw [substHead_def, realize_substBound]
  refine iff_of_eq (congrArg (φ.Realize v) ?_)
  funext s u; cases u with
  | zero => rfl
  | succ w => rfl

@[simp, grind =] theorem substHead_falsum {s₀ : S} {Γ : List S}
    (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s₀) :
    (⊥ : L.MSBoundedFormula α (s₀ :: Γ)).substHead t = (⊥ : L.MSBoundedFormula α Γ) := rfl

@[simp, grind =] theorem substHead_imp {s₀ : S} {Γ : List S}
    (φ ψ : L.MSBoundedFormula α (s₀ :: Γ)) (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s₀) :
    (φ ⟹ ψ).substHead t = (φ.substHead t) ⟹ (ψ.substHead t) := rfl

@[simp, grind =] theorem substHead_not {s₀ : S} {Γ : List S}
    (φ : L.MSBoundedFormula α (s₀ :: Γ)) (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s₀) :
    (∼φ).substHead t = ∼(φ.substHead t) := rfl

/-- Substituting any term for the fresh innermost bound variable of `φ.weakenHead s₀` recovers
`φ`. -/
@[simp, grind =]
theorem substHead_weakenHead {s₀ : S} {Γ : List S} (φ : L.MSBoundedFormula α Γ)
    (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s₀) :
    (φ.weakenHead s₀).substHead t = φ := by
  rw [weakenHead_eq_substBound, substHead_def, substBound_substBound]
  conv_rhs => rw [← substBound_id φ]
  congr 1

/-- Right-nested iterated implication `φs 0 ⟹ φs 1 ⟹ ⋯ ⟹ ψ` over a finite tuple of bounded
formulas. -/
def impOfFin {Γ : List S} :
    ∀ {k : ℕ}, (Fin k → L.MSBoundedFormula α Γ) → L.MSBoundedFormula α Γ →
      L.MSBoundedFormula α Γ
  | 0, _, ψ => ψ
  | _ + 1, φs, ψ => φs 0 ⟹ impOfFin (fun i ↦ φs i.succ) ψ

@[simp, grind =] theorem impOfFin_zero {Γ : List S} (φs : Fin 0 → L.MSBoundedFormula α Γ)
    (ψ : L.MSBoundedFormula α Γ) : impOfFin φs ψ = ψ := rfl

@[simp, grind =] theorem impOfFin_succ {Γ : List S} {k : ℕ}
    (φs : Fin (k + 1) → L.MSBoundedFormula α Γ) (ψ : L.MSBoundedFormula α Γ) :
    impOfFin φs ψ = (φs 0 ⟹ impOfFin (fun i ↦ φs i.succ) ψ) := rfl

/-- Semantics of finite-arity iterated implication `MSBoundedFormula.impOfFin`. -/
@[simp, grind =]
theorem realize_impOfFin {M : S → Type w₁} [L.MSStructure M] {Γ : List S} {k : ℕ}
    (φs : Fin k → L.MSBoundedFormula α Γ) (ψ : L.MSBoundedFormula α Γ) (v : ∀ s, α s → M s)
    (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (impOfFin φs ψ).Realize v xs ↔ (∀ i, (φs i).Realize v xs) → ψ.Realize v xs := by
  induction k with
  | zero => exact ⟨fun h _ ↦ h, fun h ↦ h finZeroElim⟩
  | succ _ ih =>
    simp only [impOfFin_succ, realize_imp, ih]
    exact ⟨fun h hall ↦ h (hall 0) (fun i ↦ hall i.succ), fun h h0 hs ↦ h (Fin.cases h0 hs)⟩

end SubstHelpers

end MSBoundedFormula

namespace LHom

variable {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S} {α : S → Type z₁}

private lemma onTerm_func {β : S → Type*} (g : L →ᴸ L') {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) (ts : ∀ i, L.MSTerm β (σ i)) :
    g.onTerm (.func f ts) = .func (g.onFunction f) (fun i ↦ g.onTerm (ts i)) := rfl

private lemma onTerm_relabel {β γ : S → Type*} (g : L →ᴸ L') {s : S} (t : L.MSTerm β s)
    (f : ∀ ⦃r⦄, β r → γ r) : g.onTerm (t.relabel f) = (g.onTerm t).relabel f := by
  induction t with
  | var => rfl
  | func _ _ ih => simp only [MSBoundedFormula.term_relabel_func, onTerm_func, ih]

private lemma onTerm_subst {β γ : S → Type*} (g : L →ᴸ L') {s : S} (t : L.MSTerm β s)
    (σ : ∀ ⦃r⦄, β r → L.MSTerm γ r) :
    g.onTerm (t.subst σ) = (g.onTerm t).subst (fun ⦃_⦄ x ↦ g.onTerm (σ x)) := by
  induction t with
  | var => rfl
  | func _ _ ih => simp only [MSBoundedFormula.term_subst_func, onTerm_func, ih]

private lemma onBoundedFormula_equal (g : L →ᴸ L') {Γ : List S} {s : S}
    (t₁ t₂ : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    g.onBoundedFormula (MSBoundedFormula.equal t₁ t₂) = .equal (g.onTerm t₁) (g.onTerm t₂) := rfl

private lemma onBoundedFormula_bdEqual (g : L →ᴸ L') {Γ : List S} {s : S}
    (t₁ t₂ : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    g.onBoundedFormula (t₁ =' t₂) = g.onTerm t₁ =' g.onTerm t₂ := rfl

private lemma onBoundedFormula_rel (g : L →ᴸ L') {Γ : List S} {n : ℕ} {σ : Fin n → S}
    (R : L.Relations n σ) (ts : ∀ i, L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (σ i)) :
    g.onBoundedFormula (MSBoundedFormula.rel R ts) =
      .rel (g.onRelation R) (fun i ↦ g.onTerm (ts i)) := rfl

private lemma onBoundedFormula_imp (g : L →ᴸ L') {Γ : List S} (φ₁ φ₂ : L.MSBoundedFormula α Γ) :
    g.onBoundedFormula (φ₁ ⟹ φ₂) = g.onBoundedFormula φ₁ ⟹ g.onBoundedFormula φ₂ := rfl

private lemma onBoundedFormula_all (g : L →ᴸ L') {Γ : List S} (s₀ : S)
    (φ : L.MSBoundedFormula α (s₀ :: Γ)) :
    g.onBoundedFormula (φ.all s₀) = (g.onBoundedFormula φ).all s₀ := rfl

/-- Translating a bounded formula along a language morphism `g` commutes with `substBound`. -/
@[simp, grind =]
theorem onBoundedFormula_substBound (g : L →ᴸ L') {Γ Δ : List S}
    (φ : L.MSBoundedFormula α Γ)
    (σ : ∀ ⦃s⦄, BVar Γ s → L.MSTerm (fun r ↦ α r ⊕ BVar Δ r) s) :
    g.onBoundedFormula (φ.substBound σ) =
      (g.onBoundedFormula φ).substBound (fun ⦃_⦄ v ↦ g.onTerm (σ v)) := by
  have hc : ∀ {A B : List S} (σ' : ∀ ⦃s⦄, BVar A s → L.MSTerm (fun r ↦ α r ⊕ BVar B r) s),
      (fun ⦃r⦄ (x : α r ⊕ BVar A r) ↦ g.onTerm (Sum.elim (fun a ↦ .var (.inl a)) (@σ' r) x)) =
      fun ⦃r⦄ x ↦ Sum.elim (fun a ↦ .var (.inl a)) (fun v ↦ g.onTerm (σ' v)) x := by
    intro _ _ _; funext r x; cases x <;> rfl
  induction φ generalizing Δ with
  | falsum => rfl
  | equal _ _ =>
    simp only [MSBoundedFormula.substBound_equal, onBoundedFormula_equal, onTerm_subst, hc]
  | rel _ _ =>
    simp only [MSBoundedFormula.substBound_rel, onBoundedFormula_rel, onTerm_subst, hc]
  | imp _ _ ih₁ ih₂ => simp only [MSBoundedFormula.substBound_imp, onBoundedFormula_imp, ih₁, ih₂]
  | @all Γ₀ s₀ θ ih =>
    simp only [MSBoundedFormula.substBound_all, onBoundedFormula_all, ih]
    congr 2; funext _ u; cases u with
    | zero => rfl
    | succ w => simp only [BVar.cons_succ, onTerm_relabel]

/-- Translating a bounded formula along a language morphism `g` commutes with `weakenHead`. -/
@[simp, grind =]
theorem onBoundedFormula_weakenHead (g : L →ᴸ L') {Γ : List S} (s : S)
    (φ : L.MSBoundedFormula α Γ) :
    g.onBoundedFormula (φ.weakenHead s) = (g.onBoundedFormula φ).weakenHead s := by
  rw [MSBoundedFormula.weakenHead_eq_substBound, MSBoundedFormula.weakenHead_eq_substBound,
    onBoundedFormula_substBound]
  rfl

/-- Translating a bounded formula along a language morphism `g` commutes with `substHead`. -/
@[simp, grind =]
theorem onBoundedFormula_substHead (g : L →ᴸ L') {s₀ : S} {Γ : List S}
    (φ : L.MSBoundedFormula α (s₀ :: Γ)) (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s₀) :
    g.onBoundedFormula (φ.substHead t) =
      (g.onBoundedFormula φ).substHead (g.onTerm t) := by
  rw [MSBoundedFormula.substHead_def, MSBoundedFormula.substHead_def, onBoundedFormula_substBound]
  congr 1; funext _ u; cases u <;> rfl

/-- Translating a bounded formula along a language morphism `g` commutes with `impOfFin`. -/
@[simp, grind =]
theorem onBoundedFormula_impOfFin (g : L →ᴸ L') {Γ : List S} {k : ℕ}
    (φs : Fin k → L.MSBoundedFormula α Γ) (ψ : L.MSBoundedFormula α Γ) :
    g.onBoundedFormula (MSBoundedFormula.impOfFin φs ψ) =
      MSBoundedFormula.impOfFin (fun i ↦ g.onBoundedFormula (φs i)) (g.onBoundedFormula ψ) := by
  induction k with
  | zero => rfl
  | succ _ ih => simp only [MSBoundedFormula.impOfFin_succ, onBoundedFormula_imp, ih]

end LHom

/-! ### 2. Multi-Sorted Logical Axioms, Hilbert Provability, and Nonempty-Sort Semantics -/

/-- Hilbert-style multi-sorted first-order logical axiom schemas on
`L.MSBoundedFormula (fun _ ↦ Empty) Γ`: propositional (`propK`, `propS`, `propDN`), quantifier
(`allDist`, `allVac`, `allNonempty`, `allInst`), and equality (`eqRefl`, `eqSymm`, `eqTrans`,
`eqFunc`, `eqRel`). -/
inductive IsMSLogicalAxiom {L : MSLanguage.{u, v, w} S} :
    ∀ {Γ : List S}, L.MSBoundedFormula (fun _ ↦ Empty) Γ → Prop
  /-- Propositional K schema `φ ⟹ ψ ⟹ φ`. -/
  | propK {Γ} (φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) : IsMSLogicalAxiom (φ ⟹ ψ ⟹ φ)
  /-- Propositional S schema `(φ ⟹ ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ φ ⟹ χ`. -/
  | propS {Γ} (φ ψ χ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
      IsMSLogicalAxiom ((φ ⟹ ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ φ ⟹ χ)
  /-- Classical double-negation elimination schema `∼∼φ ⟹ φ`. -/
  | propDN {Γ} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) : IsMSLogicalAxiom (∼∼φ ⟹ φ)
  /-- Universal distribution schema `(φ ⟹ ψ).all s₀ ⟹ φ.all s₀ ⟹ ψ.all s₀`. -/
  | allDist {Γ} {s₀ : S} (φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ)) :
      IsMSLogicalAxiom (((φ ⟹ ψ).all s₀) ⟹ (φ.all s₀) ⟹ ψ.all s₀)
  /-- Vacuous quantification schema `φ ⟹ (φ.weakenHead s₀).all s₀`. -/
  | allVac {Γ} {s₀ : S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
      IsMSLogicalAxiom (φ ⟹ (φ.weakenHead s₀).all s₀)
  /-- Domain-nonemptiness schema `(φ.weakenHead s₀).all s₀ ⟹ φ`. -/
  | allNonempty {Γ} {s₀ : S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
      IsMSLogicalAxiom ((φ.weakenHead s₀).all s₀ ⟹ φ)
  /-- Universal instantiation schema `φ.all s₀ ⟹ φ.substHead t`. -/
  | allInst {Γ} {s₀ : S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ))
      (t : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s₀) : IsMSLogicalAxiom (φ.all s₀ ⟹ φ.substHead t)
  /-- Reflexivity of sorted equality `t =' t`. -/
  | eqRefl {Γ} {s : S} (t : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s) : IsMSLogicalAxiom (t =' t)
  /-- Symmetry of sorted equality `(t₁ =' t₂) ⟹ t₂ =' t₁`. -/
  | eqSymm {Γ} {s : S} (t₁ t₂ : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s) :
      IsMSLogicalAxiom ((t₁ =' t₂) ⟹ t₂ =' t₁)
  /-- Transitivity of sorted equality `(t₁ =' t₂) ⟹ (t₂ =' t₃) ⟹ t₁ =' t₃`. -/
  | eqTrans {Γ} {s : S} (t₁ t₂ t₃ : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s) :
      IsMSLogicalAxiom ((t₁ =' t₂) ⟹ (t₂ =' t₃) ⟹ t₁ =' t₃)
  /-- Function congruence schema. -/
  | eqFunc {Γ} {n : ℕ} {σ : Fin n → S} {s : S} (f : L.Functions n σ s)
      (ts₁ ts₂ : ∀ i : Fin n, L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) (σ i)) :
      IsMSLogicalAxiom
        (MSBoundedFormula.impOfFin (fun i ↦ ts₁ i =' ts₂ i) (.func f ts₁ =' .func f ts₂))
  /-- Relation congruence schema. -/
  | eqRel {Γ} {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
      (ts₁ ts₂ : ∀ i : Fin n, L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) (σ i)) :
      IsMSLogicalAxiom
        (MSBoundedFormula.impOfFin (fun i ↦ ts₁ i =' ts₂ i) (.rel R ts₁ ⟹ .rel R ts₂))

/-- Language homomorphisms preserve `IsMSLogicalAxiom`. -/
theorem IsMSLogicalAxiom.onLHom {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S}
    (g : L →ᴸ L') {Γ : List S} {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : IsMSLogicalAxiom φ) : IsMSLogicalAxiom (g.onBoundedFormula φ) := by
  cases h with
  | propK _ _ => exact .propK _ _
  | propS _ _ _ => exact .propS _ _ _
  | propDN _ => exact .propDN _
  | allDist _ _ => exact .allDist _ _
  | allVac _ =>
    simpa only [LHom.onBoundedFormula_imp, LHom.onBoundedFormula_all,
      LHom.onBoundedFormula_weakenHead] using .allVac _
  | allNonempty _ =>
    simpa only [LHom.onBoundedFormula_imp, LHom.onBoundedFormula_all,
      LHom.onBoundedFormula_weakenHead] using .allNonempty _
  | allInst _ _ =>
    simpa only [LHom.onBoundedFormula_imp, LHom.onBoundedFormula_all,
      LHom.onBoundedFormula_substHead] using .allInst _ _
  | eqRefl _ => exact .eqRefl _
  | eqSymm _ _ => exact .eqSymm _ _
  | eqTrans _ _ _ => exact .eqTrans _ _ _
  | eqFunc f ts₁ ts₂ =>
    simpa only [LHom.onBoundedFormula_impOfFin, LHom.onBoundedFormula_bdEqual, LHom.onTerm_func]
      using IsMSLogicalAxiom.eqFunc (g.onFunction f) (fun i ↦ g.onTerm (ts₁ i))
        (fun i ↦ g.onTerm (ts₂ i))
  | eqRel R ts₁ ts₂ =>
    simpa only [LHom.onBoundedFormula_impOfFin, LHom.onBoundedFormula_bdEqual,
      LHom.onBoundedFormula_imp, LHom.onBoundedFormula_rel]
      using IsMSLogicalAxiom.eqRel (g.onRelation R) (fun i ↦ g.onTerm (ts₁ i))
        (fun i ↦ g.onTerm (ts₂ i))

namespace MSTheory

/-- Inductive Hilbert-style provability of `φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ` from a
multi-sorted theory `T : L.MSTheory`. -/
inductive HilbertProves {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) :
    ∀ {Γ : List S}, L.MSBoundedFormula (fun _ ↦ Empty) Γ → Prop
  /-- Any sentence belonging to `T` is provable in empty bound context. -/
  | ax {σ : L.MSSentence} (h : σ ∈ T) : T.HilbertProves σ
  /-- Any logical axiom schema instance is provable. -/
  | logicAx {Γ} {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : IsMSLogicalAxiom φ) :
      T.HilbertProves φ
  /-- Modus ponens: from `φ ⟹ ψ` and `φ`, infer `ψ`. -/
  | mp {Γ} {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} :
      T.HilbertProves (φ ⟹ ψ) → T.HilbertProves φ → T.HilbertProves ψ
  /-- Universal generalization over a bound variable of sort `s₀`. -/
  | gen {Γ} (s₀ : S) {φ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ)} :
      T.HilbertProves φ → T.HilbertProves (φ.all s₀)
  /-- Weakening by adjoining an unused innermost bound variable of sort `s₀`. -/
  | weaken {Γ} (s₀ : S) {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} :
      T.HilbertProves φ → T.HilbertProves (φ.weakenHead s₀)

/-- A multi-sorted theory `T` is *syntactically consistent* if it does not prove `⊥`. -/
def IsSyntacticallyConsistent {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) : Prop :=
  ¬ T.HilbertProves (⊥ : L.MSSentence)

theorem isSyntacticallyConsistent_def {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) :
    T.IsSyntacticallyConsistent = ¬ T.HilbertProves (⊥ : L.MSSentence) := rfl

@[simp, grind =]
theorem isSyntacticallyConsistent_iff {L : MSLanguage.{u, v, w} S} {T : L.MSTheory} :
    T.IsSyntacticallyConsistent ↔ ¬ T.HilbertProves (⊥ : L.MSSentence) := Iff.rfl

/-- Nonempty-sort semantic entailment of a sentence `σ`: every `L`-model `M₀` of `T` in
`Type (max u v w)` with `[∀ s, Nonempty (M₀ s)]` satisfies `σ`. -/
def ModelsNonempty {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) (σ : L.MSSentence) : Prop :=
  ∀ (M₀ : S → Type (max u v w)) [L.MSStructure M₀] [∀ s, Nonempty (M₀ s)],
    M₀ ⊨ T → M₀ ⊨ σ

theorem modelsNonempty_def {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) (σ : L.MSSentence) :
    T.ModelsNonempty σ =
      ∀ (M₀ : S → Type (max u v w)) [L.MSStructure M₀] [∀ s, Nonempty (M₀ s)],
        M₀ ⊨ T → M₀ ⊨ σ := rfl

@[grind =]
theorem modelsNonempty_iff {L : MSLanguage.{u, v, w} S} {T : L.MSTheory} {σ : L.MSSentence} :
    T.ModelsNonempty σ ↔
      ∀ (M₀ : S → Type (max u v w)) [L.MSStructure M₀] [∀ s, Nonempty (M₀ s)],
        M₀ ⊨ T → M₀ ⊨ σ := Iff.rfl

/-- A multi-sorted theory `T` is *nonempty-satisfiable* if it has a model `M₀` in
`Type (max u v w)` in which every sort carrier `M₀ s` is nonempty. -/
def IsSatisfiableNonempty {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) : Prop :=
  ∃ (M₀ : S → Type (max u v w)) (_ : L.MSStructure M₀) (_ : ∀ s, Nonempty (M₀ s)), M₀ ⊨ T

theorem isSatisfiableNonempty_def {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) :
    T.IsSatisfiableNonempty =
      ∃ (M₀ : S → Type (max u v w)) (_ : L.MSStructure M₀) (_ : ∀ s, Nonempty (M₀ s)),
        M₀ ⊨ T := rfl

@[grind =]
theorem isSatisfiableNonempty_iff {L : MSLanguage.{u, v, w} S} {T : L.MSTheory} :
    T.IsSatisfiableNonempty ↔
      ∃ (M₀ : S → Type (max u v w)) (_ : L.MSStructure M₀) (_ : ∀ s, Nonempty (M₀ s)),
        M₀ ⊨ T := Iff.rfl

/-- Nonempty-sort semantic entailment of a closed-free bounded formula `φ` under all
bound-variable assignments in every model `M₀` of `T` in `Type (max u v w)` with
`[∀ s, Nonempty (M₀ s)]`. -/
def ModelsFormulaNonempty {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) {Γ : List S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) : Prop :=
  ∀ (M₀ : S → Type (max u v w)) [L.MSStructure M₀] [∀ s, Nonempty (M₀ s)],
    M₀ ⊨ T → ∀ xs : (∀ ⦃s⦄, BVar Γ s → M₀ s), φ.Realize (fun _ ↦ Empty.elim) xs

theorem modelsFormulaNonempty_def {L : MSLanguage.{u, v, w} S} (T : L.MSTheory) {Γ : List S}
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    T.ModelsFormulaNonempty φ =
      ∀ (M₀ : S → Type (max u v w)) [L.MSStructure M₀] [∀ s, Nonempty (M₀ s)],
        M₀ ⊨ T → ∀ xs : (∀ ⦃s⦄, BVar Γ s → M₀ s), φ.Realize (fun _ ↦ Empty.elim) xs := rfl

@[grind =]
theorem modelsFormulaNonempty_iff {L : MSLanguage.{u, v, w} S} {T : L.MSTheory} {Γ : List S}
    {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} :
    T.ModelsFormulaNonempty φ ↔
      ∀ (M₀ : S → Type (max u v w)) [L.MSStructure M₀] [∀ s, Nonempty (M₀ s)],
        M₀ ⊨ T → ∀ xs : (∀ ⦃s⦄, BVar Γ s → M₀ s), φ.Realize (fun _ ↦ Empty.elim) xs := Iff.rfl

/-! ### 3. Derived Hilbert Rules, Deduction Theorem, Compactness, and Universal Closure -/

namespace HilbertProves

section DerivedRules

variable {L : MSLanguage.{u, v, w} S} {T T' : L.MSTheory} {Γ : List S}

private lemma alls_nil (φ : L.MSBoundedFormula (fun _ ↦ Empty) ([] ++ Γ)) : φ.alls [] = φ := rfl

private lemma alls_cons (s : S) (Δ : List S)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) ((s :: Δ) ++ Γ)) :
    φ.alls (s :: Δ) = (φ.all s).alls Δ := rfl

/-- Monotonicity of Hilbert provability under theory inclusion. -/
theorem mono (hsub : T ⊆ T') {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves φ) :
    T'.HilbertProves φ := by
  induction h with
  | ax hσ => exact .ax (hsub hσ)
  | logicAx hlog => exact .logicAx hlog
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | gen s₀ _ ih => exact .gen s₀ ih
  | weaken s₀ _ ih => exact .weaken s₀ ih

/-- Language-homomorphism functoriality of `MSTheory.HilbertProves`. -/
theorem onLHom {L' : MSLanguage.{u', v', w} S} (g : L →ᴸ L')
    {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves φ) :
    (g.onTheory T).HilbertProves (g.onBoundedFormula φ) := by
  induction h with
  | ax hσ => exact .ax (LHom.mem_onTheory.mpr ⟨_, hσ, rfl⟩)
  | logicAx hlog => exact .logicAx (hlog.onLHom g)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | gen s₀ _ ih => exact .gen s₀ ih
  | weaken s₀ _ ih => rw [LHom.onBoundedFormula_weakenHead]; exact .weaken s₀ ih

/-- Identity tautology `φ ⟹ φ`. -/
theorem id (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) : T.HilbertProves (φ ⟹ φ) :=
  .mp (.mp (.logicAx (.propS φ (φ ⟹ φ) φ)) (.logicAx (.propK φ (φ ⟹ φ))))
    (.logicAx (.propK φ φ))

/-- Transitivity (hypothetical syllogism) for provable implications. -/
theorem imp_trans {φ ψ χ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h₁ : T.HilbertProves (φ ⟹ ψ)) (h₂ : T.HilbertProves (ψ ⟹ χ)) :
    T.HilbertProves (φ ⟹ χ) :=
  .mp (.mp (.logicAx (.propS φ ψ χ)) (.mp (.logicAx (.propK (ψ ⟹ χ) φ)) h₂)) h₁

private theorem syllogism (φ ψ χ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    T.HilbertProves ((ψ ⟹ χ) ⟹ (φ ⟹ ψ) ⟹ φ ⟹ χ) :=
  imp_trans (.logicAx (.propK (ψ ⟹ χ) φ)) (.logicAx (.propS φ ψ χ))

private theorem imp_mp_right {φ ψ χ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h₁ : T.HilbertProves (φ ⟹ ψ ⟹ χ)) (h₂ : T.HilbertProves ψ) :
    T.HilbertProves (φ ⟹ χ) :=
  .mp (.mp (.logicAx (.propS φ ψ χ)) h₁) (.mp (.logicAx (.propK ψ φ)) h₂)

private theorem imp_swap (φ ψ χ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    T.HilbertProves ((φ ⟹ ψ ⟹ χ) ⟹ ψ ⟹ φ ⟹ χ) :=
  imp_mp_right (imp_trans (.logicAx (.propS φ ψ χ)) (syllogism ψ (φ ⟹ ψ) (φ ⟹ χ)))
    (.logicAx (.propK ψ φ))

/-- Ex falso quodlibet: `⊥ ⟹ φ`. -/
theorem efq (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ) : T.HilbertProves (⊥ ⟹ φ) :=
  imp_trans (.logicAx (.propK ⊥ (∼φ))) (.logicAx (.propDN φ))

/-- Double-negation elimination: `T ⊢ ∼∼φ` implies `T ⊢ φ`. -/
theorem not_not_elim {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves (∼∼φ)) :
    T.HilbertProves φ := .mp (.logicAx (.propDN φ)) h

/-- Proof by contradiction: `T ⊢ ∼φ ⟹ ⊥` implies `T ⊢ φ`. -/
theorem by_contra {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves (∼φ ⟹ ⊥)) :
    T.HilbertProves φ := not_not_elim h

/-- Double-negation introduction: `T ⊢ φ` implies `T ⊢ ∼∼φ`. -/
theorem not_not_intro {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves φ) :
    T.HilbertProves (∼∼φ) := .mp (.mp (imp_swap (∼φ) φ ⊥) (id (∼φ))) h

/-- Contraposition: `T ⊢ φ ⟹ ψ` implies `T ⊢ ∼ψ ⟹ ∼φ`. -/
theorem contrapose {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves (φ ⟹ ψ)) :
    T.HilbertProves (∼ψ ⟹ ∼φ) :=
  .mp (.mp (imp_swap (ψ ⟹ ⊥) (φ ⟹ ψ) (φ ⟹ ⊥)) (syllogism φ ψ ⊥)) h

/-- Conjunction introduction: `T ⊢ φ` and `T ⊢ ψ` imply `T ⊢ φ ⊓ ψ`. -/
theorem and_intro {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (hφ : T.HilbertProves φ) (hψ : T.HilbertProves ψ) : T.HilbertProves (φ ⊓ ψ) :=
  .mp (.mp (imp_swap (φ ⟹ ∼ψ) ψ ⊥)
    (.mp (.mp (imp_swap (φ ⟹ ∼ψ) φ (∼ψ)) (id (φ ⟹ ∼ψ))) hφ)) hψ

/-- Left conjunction elimination: `T ⊢ φ ⊓ ψ` implies `T ⊢ φ`. -/
theorem and_left {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves (φ ⊓ ψ)) :
    T.HilbertProves φ := not_not_elim (imp_trans (.mp (syllogism φ ⊥ (∼ψ)) (efq (∼ψ))) h)

/-- Right conjunction elimination: `T ⊢ φ ⊓ ψ` implies `T ⊢ ψ`. -/
theorem and_right {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves (φ ⊓ ψ)) :
    T.HilbertProves ψ := not_not_elim (imp_trans (.logicAx (.propK (∼ψ) φ)) h)

/-- Left disjunction introduction: `T ⊢ φ` implies `T ⊢ φ ⊔ ψ`. -/
theorem or_inl {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (hφ : T.HilbertProves φ) :
    T.HilbertProves (φ ⊔ ψ) :=
  .mp (.mp (imp_swap (∼φ) φ ψ) (.mp (syllogism φ ⊥ ψ) (efq ψ))) hφ

/-- Right disjunction introduction: `T ⊢ ψ` implies `T ⊢ φ ⊔ ψ`. -/
theorem or_inr {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (hψ : T.HilbertProves ψ) :
    T.HilbertProves (φ ⊔ ψ) := .mp (.logicAx (.propK ψ (∼φ))) hψ

/-- Disjunction elimination: `T ⊢ φ ⊔ ψ`, `T ⊢ φ ⟹ χ`, and `T ⊢ ψ ⟹ χ` imply `T ⊢ χ`. -/
theorem or_elim {φ ψ χ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves (φ ⊔ ψ))
    (hφ : T.HilbertProves (φ ⟹ χ)) (hψ : T.HilbertProves (ψ ⟹ χ)) : T.HilbertProves χ :=
  not_not_elim (.mp (.mp (.logicAx (.propS (∼χ) χ ⊥)) (id (∼χ)))
    (imp_trans (contrapose hφ) (imp_trans h hψ)))

/-- Biconditional introduction: `T ⊢ φ ⟹ ψ` and `T ⊢ ψ ⟹ φ` imply `T ⊢ φ ⇔ ψ`. -/
theorem iff_intro {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h₁ : T.HilbertProves (φ ⟹ ψ)) (h₂ : T.HilbertProves (ψ ⟹ φ)) : T.HilbertProves (φ ⇔ ψ) :=
  and_intro h₁ h₂

/-- Forward elimination for biconditionals. -/
theorem iff_mp {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves (φ ⇔ ψ)) :
    T.HilbertProves (φ ⟹ ψ) := and_left h

/-- Backward elimination for biconditionals. -/
theorem iff_mpr {φ ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves (φ ⇔ ψ)) :
    T.HilbertProves (ψ ⟹ φ) := and_right h

/-- Universal instantiation: `T ⊢ φ.all s₀` implies `T ⊢ φ.substHead t`. -/
theorem all_inst {s₀ : S} {φ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ)}
    (t : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s₀) (h : T.HilbertProves (φ.all s₀)) :
    T.HilbertProves (φ.substHead t) :=
  .mp (.logicAx (.allInst φ t)) h

/-- Eliminating a universal quantifier into its bound variable context: `T ⊢ φ.all s` implies
`T ⊢ φ` in context `s :: Γ`. -/
theorem all_self {s : S} {φ : L.MSBoundedFormula (fun _ ↦ Empty) (s :: Γ)}
    (h : T.HilbertProves (φ.all s)) : T.HilbertProves φ := by
  have hw : T.HilbertProves ((φ.all s).weakenHead s) := .weaken s h
  rw [MSBoundedFormula.weakenHead_eq_substBound, MSBoundedFormula.substBound_all] at hw
  have hi := all_inst (.var (.inr .zero)) hw
  refine Eq.mp (congrArg T.HilbertProves ?_) hi
  rw [MSBoundedFormula.substHead_def, MSBoundedFormula.substBound_substBound]
  conv_rhs => rw [← MSBoundedFormula.substBound_id φ]
  congr 1; funext _ u; cases u <;> rfl

/-- Existential introduction: `T ⊢ φ.substHead t` implies `T ⊢ φ.ex s₀`. -/
theorem ex_intro {s₀ : S} {φ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ)}
    (t : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s₀) (h : T.HilbertProves (φ.substHead t)) :
    T.HilbertProves (φ.ex s₀) :=
  .mp (.mp (imp_swap ((∼φ).all s₀) (φ.substHead t) ⊥) (.logicAx (.allInst (∼φ) t))) h

/-- Existential elimination: `T ⊢ φ.ex s₀` and `T ⊢ φ ⟹ ψ.weakenHead s₀` imply `T ⊢ ψ`. -/
theorem ex_elim {s₀ : S} {φ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ)}
    {ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (hex : T.HilbertProves (φ.ex s₀))
    (himp : T.HilbertProves (φ ⟹ ψ.weakenHead s₀)) :
    T.HilbertProves ψ :=
  not_not_elim (imp_trans (imp_trans (.logicAx (.allVac (∼ψ)))
    (.mp (.logicAx (.allDist _ _)) (.gen s₀ (contrapose himp)))) hex)

/-- Iterated modus ponens across `MSBoundedFormula.impOfFin`. -/
theorem mp_impOfFin {k : ℕ} {φs : Fin k → L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    {ψ : L.MSBoundedFormula (fun _ ↦ Empty) Γ}
    (h : T.HilbertProves (MSBoundedFormula.impOfFin φs ψ))
    (hs : ∀ i, T.HilbertProves (φs i)) : T.HilbertProves ψ := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih (.mp h (hs 0)) (fun i ↦ hs i.succ)

private def weakenPrefix (σ : L.MSSentence) : ∀ Ξ : List S, L.MSBoundedFormula (fun _ ↦ Empty) Ξ
  | [] => σ
  | s :: Ξ => (weakenPrefix σ Ξ).weakenHead s

private lemma deduction_aux {σ : L.MSSentence} {Ξ : List S}
    {φ : L.MSBoundedFormula (fun _ ↦ Empty) Ξ} (h : (insert σ T).HilbertProves φ) :
    T.HilbertProves (weakenPrefix σ Ξ ⟹ φ) := by
  induction h with
  | @ax τ hτ =>
    rcases Set.mem_insert_iff.mp hτ with rfl | hT
    · exact id τ
    · exact .mp (.logicAx (.propK τ σ)) (.ax hT)
  | logicAx hlog => exact .mp (.logicAx (.propK _ _)) (.logicAx hlog)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.logicAx (.propS _ _ _)) ih₁) ih₂
  | gen s₀ _ ih =>
    exact imp_trans (.logicAx (.allVac _)) (.mp (.logicAx (.allDist _ _)) (.gen s₀ ih))
  | weaken s₀ _ ih => exact .weaken s₀ ih

/-- **Deduction Theorem**: if `insert σ T` proves `τ`, then `T` proves `σ ⟹ τ`. -/
theorem deduction {σ τ : L.MSSentence} (h : (insert σ T).HilbertProves τ) :
    T.HilbertProves (σ ⟹ τ) := deduction_aux h

/-- **Deduction Theorem (biconditional form)**: `insert σ T` proves `τ` iff `T` proves
`σ ⟹ τ`. -/
theorem deduction_iff {σ τ : L.MSSentence} :
    (insert σ T).HilbertProves τ ↔ T.HilbertProves (σ ⟹ τ) :=
  ⟨deduction, fun h ↦ .mp (h.mono (Set.subset_insert σ T)) (.ax (Set.mem_insert σ T))⟩

end DerivedRules

end HilbertProves

/-- **Syntactic Compactness**: a bounded formula is provable from `T` iff it is provable from a
finite subtheory `Δ ⊆ T`. -/
theorem hilbertProves_iff_exists_finset_subset {L : MSLanguage.{u, v, w} S} {T : L.MSTheory}
    {Γ : List S} {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} :
    T.HilbertProves φ ↔
      ∃ Δ : Finset L.MSSentence, (Δ : L.MSTheory) ⊆ T ∧ HilbertProves (Δ : L.MSTheory) φ := by
  classical
  constructor
  · intro h
    induction h with
    | @ax σ hσ => exact ⟨{σ}, by simpa using hσ, .ax (by simp)⟩
    | logicAx hlog => exact ⟨∅, by simp, .logicAx hlog⟩
    | mp _ _ ih₁ ih₂ =>
      obtain ⟨Δ₁, hΔ₁, hp₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, hp₂⟩ := ih₂
      exact ⟨Δ₁ ∪ Δ₂, by simpa [Finset.coe_union] using Set.union_subset hΔ₁ hΔ₂,
        .mp (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
    | gen s₀ _ ih => obtain ⟨Δ, hΔ, hp⟩ := ih; exact ⟨Δ, hΔ, .gen s₀ hp⟩
    | weaken s₀ _ ih => obtain ⟨Δ, hΔ, hp⟩ := ih; exact ⟨Δ, hΔ, .weaken s₀ hp⟩
  · rintro ⟨Δ, hΔ, hp⟩; exact hp.mono hΔ

/-- **Universal Closure Equivalence**: a bounded formula `φ` in context `Δ ++ Γ` is provable
from `T` iff its iterated universal closure `φ.alls Δ` in context `Γ` is provable from `T`. -/
theorem hilbertProves_alls_iff {L : MSLanguage.{u, v, w} S} {T : L.MSTheory} {Δ Γ : List S}
    {φ : L.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ Γ)} :
    T.HilbertProves φ ↔ T.HilbertProves (φ.alls Δ) := by
  induction Δ with
  | nil => rw [HilbertProves.alls_nil]
  | cons s Δ ih =>
    rw [HilbertProves.alls_cons, ← ih (φ := φ.all s)]
    exact ⟨.gen s, HilbertProves.all_self⟩

end MSTheory

/-! ### 4. Soundness over Nonempty-Sort Structures -/

private lemma bvar_eq_cons {M : S → Sort*} {s₀ : S} {Δ : List S}
    (ys : ∀ ⦃s⦄, BVar (s₀ :: Δ) s → M s) :
    ys = BVar.cons (ys .zero) (fun ⦃_⦄ w ↦ ys w.succ) := by funext _ u; cases u <;> rfl

/-- Every logical axiom `IsMSLogicalAxiom φ` is realized at every bound-variable assignment in
every multi-sorted `L`-structure `M : S → Type w₁` with nonempty sort carriers. -/
theorem IsMSLogicalAxiom.realize {L : MSLanguage.{u, v, w} S} {M : S → Type w₁}
    [L.MSStructure M] [∀ s, Nonempty (M s)] {Γ : List S}
    {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : IsMSLogicalAxiom φ)
    (xs : ∀ ⦃s⦄, BVar Γ s → M s) : φ.Realize (fun _ ↦ Empty.elim) xs := by
  cases h with
  | propK _ _ => simp only [MSBoundedFormula.realize_imp]; exact fun hφ _ ↦ hφ
  | propS _ _ _ => simp only [MSBoundedFormula.realize_imp]; exact fun h₁ h₂ hφ ↦ h₁ hφ (h₂ hφ)
  | propDN _ =>
    simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_not, Classical.not_not]
    exact id
  | allDist _ _ =>
    simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_all]
    exact fun h₁ h₂ a ↦ h₁ a (h₂ a)
  | allVac _ =>
    simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_all,
      MSBoundedFormula.realize_weakenHead]; exact fun hφ _ ↦ hφ
  | allNonempty _ =>
    simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_all,
      MSBoundedFormula.realize_weakenHead]
    intro hall; obtain ⟨a⟩ := ‹∀ s, Nonempty (M s)› _; exact hall a
  | allInst _ _ =>
    simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_all,
      MSBoundedFormula.realize_substHead]; exact fun hall ↦ hall _
  | eqRefl _ => simp only [MSBoundedFormula.realize_bdEqual]
  | eqSymm _ _ =>
    simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_bdEqual]; exact Eq.symm
  | eqTrans _ _ _ =>
    simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_bdEqual]; exact Eq.trans
  | eqFunc f _ _ =>
    simp only [MSBoundedFormula.realize_impOfFin, MSBoundedFormula.realize_bdEqual,
      MSTerm.realize_func]
    intro h; exact congrArg (MSStructure.funMap f) (funext h)
  | eqRel _ _ _ =>
    simp only [MSBoundedFormula.realize_impOfFin, MSBoundedFormula.realize_bdEqual,
      MSBoundedFormula.realize_imp, MSBoundedFormula.realize_rel]
    intro h hR; exact (funext h) ▸ hR

namespace MSTheory

/-- **Multi-Sorted Soundness Theorem**: every bounded formula provable from `T` holds at every
bound-variable assignment in every nonempty-sort model `M : S → Type w₁` of `T`. -/
theorem HilbertProves.sound {L : MSLanguage.{u, v, w} S} {T : L.MSTheory} {Γ : List S}
    {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves φ)
    (M : S → Type w₁) [L.MSStructure M] [∀ s, Nonempty (M s)] (hM : M ⊨ T)
    (xs : ∀ ⦃s⦄, BVar Γ s → M s) : φ.Realize (fun _ ↦ Empty.elim) xs := by
  induction h with
  | @ax σ hσ => have hσM : M ⊨ σ := hM σ hσ; rwa [BVar.eq_elimNil xs]
  | logicAx hlog => exact hlog.realize xs
  | mp _ _ ih₁ ih₂ => exact ih₁ xs (ih₂ xs)
  | gen s₀ _ ih => rw [MSBoundedFormula.realize_all]; exact fun a ↦ ih (BVar.cons a xs)
  | weaken s₀ _ ih =>
    rw [bvar_eq_cons xs, MSBoundedFormula.realize_weakenHead]; exact ih (fun ⦃_⦄ w ↦ xs w.succ)

/-- **Soundness for Bounded Formulas**: every bounded formula provable from `T` is semantically
entailed by `T` over nonempty-sort structures in `Type (max u v w)`. -/
theorem HilbertProves.modelsFormulaNonempty {L : MSLanguage.{u, v, w} S} {T : L.MSTheory}
    {Γ : List S} {φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ} (h : T.HilbertProves φ) :
    T.ModelsFormulaNonempty φ := fun M₀ _ _ hM₀ xs ↦ h.sound M₀ hM₀ xs

/-- **Soundness for Sentences**: every sentence provable from `T` is semantically entailed by `T`
over nonempty-sort structures in `Type (max u v w)`. -/
theorem HilbertProves.modelsNonempty {L : MSLanguage.{u, v, w} S} {T : L.MSTheory}
    {σ : L.MSSentence} (h : T.HilbertProves σ) : T.ModelsNonempty σ :=
  fun M₀ _ _ hM₀ ↦ h.sound M₀ hM₀ BVar.elimNil

/-- Every nonempty-satisfiable multi-sorted theory is satisfiable. -/
theorem IsSatisfiableNonempty.isSatisfiable {L : MSLanguage.{u, v, w} S} {T : L.MSTheory}
    (h : T.IsSatisfiableNonempty) : T.IsSatisfiable :=
  let ⟨M₀, inst, _, hM₀⟩ := h; ⟨M₀, inst, hM₀⟩

/-- Every nonempty-satisfiable multi-sorted theory is syntactically consistent. -/
theorem IsSatisfiableNonempty.isSyntacticallyConsistent {L : MSLanguage.{u, v, w} S}
    {T : L.MSTheory} (h : T.IsSatisfiableNonempty) : T.IsSyntacticallyConsistent := fun hbot ↦ by
  obtain ⟨M₀, _, _, hM₀⟩ := h; exact hbot.modelsNonempty M₀ hM₀

end MSTheory

/-! ### 5. Concrete Two-Sorted Witnesses and Empty-Sort Sharpness -/

section Witnesses

/-- Positive provability witness: the empty theory in `binaryRelLang (ULift Bool)` proves `⊤`. -/
theorem hilbertProves_empty_top_twoSorted :
    (∅ : (binaryRelLang.{u, v, w} (ULift.{w} Bool)).MSTheory).HilbertProves
      (⊤ : (binaryRelLang.{u, v, w} (ULift.{w} Bool)).MSSentence) :=
  MSTheory.HilbertProves.id ⊥

/-- Negative provability witness: the empty theory in `binaryRelLang (ULift Bool)` does not prove
`⊥`. -/
theorem not_hilbertProves_empty_bot_twoSorted :
    ¬ (∅ : (binaryRelLang.{u, v, w} (ULift.{w} Bool)).MSTheory).HilbertProves
      (⊥ : (binaryRelLang.{u, v, w} (ULift.{w} Bool)).MSSentence) :=
  have hne : (∅ : (binaryRelLang.{u, v, w} (ULift.{w} Bool)).MSTheory).IsSatisfiableNonempty :=
    ⟨fun _ ↦ ULift.{max u v w} Bool, ⟨fun f ↦ f.elim, fun _ ↦ ∅⟩,
      fun _ ↦ ⟨ULift.up false⟩, fun _ h ↦ False.elim h⟩
  hne.isSyntacticallyConsistent

/-- Positive nonempty-satisfiability and syntactic-consistency witness: a cross-sort `∀ ∃`
sentence `∀ x : false, ∃ y : true, R(x, y)` in `binaryRelLang (ULift Bool)` has a nonempty
two-sorted model and is hence syntactically consistent. -/
theorem exists_isSatisfiableNonempty_twoSorted :
    ∃ (L : MSLanguage.{u, v, w} (ULift.{w} Bool)) (T : L.MSTheory),
      T.IsSatisfiableNonempty ∧ T.IsSyntacticallyConsistent := by
  let L₀ := binaryRelLang.{u, v, w} (ULift.{w} Bool)
  let R₀ : L₀.Relations 2 ![ULift.up false, ULift.up true] := ULift.up (PLift.up rfl)
  let x₀ : L₀.MSTerm (fun r ↦ Empty ⊕ BVar [ULift.up true, ULift.up false] r) (ULift.up false) :=
    MSTerm.var (Sum.inr (BVar.succ BVar.zero))
  let y₀ : L₀.MSTerm (fun r ↦ Empty ⊕ BVar [ULift.up true, ULift.up false] r) (ULift.up true) :=
    MSTerm.var (Sum.inr BVar.zero)
  let ts : ∀ i : Fin 2,
      L₀.MSTerm (fun r ↦ Empty ⊕ BVar [ULift.up true, ULift.up false] r)
        (![ULift.up false, ULift.up true] i) := fun | ⟨0, _⟩ => x₀ | ⟨1, _⟩ => y₀
  let σ₀ : L₀.MSSentence :=
    ((MSBoundedFormula.rel R₀ ts).ex (ULift.up true)).all (ULift.up false)
  let M₀ : ULift.{w} Bool → Type (max u v w) := fun _ ↦ ULift.{max u v w} Bool
  let str₀ : L₀.MSStructure M₀ := ⟨fun f ↦ f.elim, fun {_ _} _ ↦ Set.univ⟩
  have hsat : ({σ₀} : L₀.MSTheory).IsSatisfiableNonempty := by
    refine ⟨M₀, str₀, fun _ ↦ ⟨ULift.up false⟩, fun σ hσ ↦ ?_⟩
    rcases Set.mem_singleton_iff.mp hσ with rfl
    rw [MSSentence.realize_iff, MSBoundedFormula.realize_all]
    intro _
    rw [MSBoundedFormula.realize_ex]
    refine ⟨ULift.up false, by rw [MSBoundedFormula.realize_rel]; trivial⟩
  exact ⟨L₀, {σ₀}, hsat, hsat.isSyntacticallyConsistent⟩

/-- Negative syntactic-consistency witness: `{⊥}` in `binaryRelLang (ULift Bool)` is
inconsistent. -/
theorem not_isSyntacticallyConsistent_singleton_bot_twoSorted :
    ¬ MSTheory.IsSyntacticallyConsistent
        ({(⊥ : (binaryRelLang.{u, v, w} (ULift.{w} Bool)).MSSentence)} :
          (binaryRelLang.{u, v, w} (ULift.{w} Bool)).MSTheory) :=
  fun h ↦ h (.ax (Set.mem_singleton _))

/-- Positive witness for `IsMSLogicalAxiom`: `⊥ ⟹ ⊥ ⟹ ⊥` is a `propK` logical axiom in
`binaryRelLang (ULift Bool)`. -/
theorem isMSLogicalAxiom_propK_bot_twoSorted :
    IsMSLogicalAxiom
      ((⊥ : (binaryRelLang.{u, v, w} (ULift.{w} Bool)).MSSentence) ⟹ ⊥ ⟹ ⊥) := .propK ⊥ ⊥

/-- Negative witness for `IsMSLogicalAxiom`: `⊥` is not a logical axiom in
`binaryRelLang (ULift Bool)`. -/
theorem not_isMSLogicalAxiom_bot_twoSorted :
    ¬ IsMSLogicalAxiom (⊥ : (binaryRelLang.{u, v, w} (ULift.{w} Bool)).MSSentence) := by
  let M₀ : ULift.{w} Bool → Type 0 := fun _ ↦ Bool
  let str₀ : (binaryRelLang.{u, v, w} (ULift.{w} Bool)).MSStructure M₀ :=
    ⟨fun f ↦ f.elim, fun _ ↦ ∅⟩
  intro h
  exact @IsMSLogicalAxiom.realize (ULift.{w} Bool) (binaryRelLang.{u, v, w} (ULift.{w} Bool)) M₀
    str₀ (fun _ ↦ ⟨false⟩) [] ⊥ h BVar.elimNil

/-- Empty-sort sharpness counterexample: on `binaryRelLang (ULift Bool)`, the logical axiom
`allNonempty` at `⊥` (`((⊥).weakenHead (ULift.up false)).all (ULift.up false) ⟹ ⊥`) fails in
the structure assigning `PEmpty` to `ULift.up false` and `PUnit` to `ULift.up true`, showing that
`[∀ s, Nonempty (M s)]` cannot be dropped from `IsMSLogicalAxiom.realize` or
`MSTheory.HilbertProves.sound`. -/
theorem exists_allNonempty_fail_of_empty_sort :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type 0) (str : L.MSStructure M) (φ : L.MSSentence),
      IsMSLogicalAxiom φ ∧ ¬ @MSSentence.Realize S L M str φ := by
  let S₀ := ULift.{w} Bool
  let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type 0 := fun b ↦ if b.down then PUnit else PEmpty
  let str₀ : L₀.MSStructure M₀ := ⟨fun f ↦ f.elim, fun _ ↦ ∅⟩
  let φ : L₀.MSSentence :=
    ((⊥ : L₀.MSSentence).weakenHead (ULift.up false)).all (ULift.up false) ⟹ ⊥
  refine ⟨S₀, nontrivial_ulift_bool, L₀, M₀, str₀, φ, .allNonempty ⊥, fun h ↦ ?_⟩
  apply h; intro a; exact PEmpty.elim a

end Witnesses

end FirstOrder.MSLanguage
