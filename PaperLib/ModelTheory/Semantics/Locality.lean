module

public import TauCeti.ModelTheory.Sublanguage

/-!
# Free-Variable and Symbol Locality of First-Order Realization

This module develops decidability-free variable supports and arity-tagged occurring symbol sets for
finitary first-order terms, bounded formulas, formulas, sentences, and theories, together with
syntactic stability, valuation and symbol-agreement locality, sublanguage descent, and nontrivial
separation witnesses on `Fin 2`. It complements `TauCeti`'s `Term.functionsIn`, `symbSublang`, and
infinitary `BoundedFormulaInf` support APIs.

## Main declarations

- `FirstOrder.Language.Term.varSet`, `FirstOrder.Language.Term.varSetLeft`,
  `FirstOrder.Language.BoundedFormula.freeVarSet`: decidability-free variable supports.
- `FirstOrder.Language.BoundedFormula.functionsIn`,
  `FirstOrder.Language.BoundedFormula.relationsIn`, `FirstOrder.Language.Theory.functionsIn`,
  `FirstOrder.Language.Theory.relationsIn`: arity-tagged occurring function and relation symbols.
- `FirstOrder.Language.Term.realize_congr_varSet`,
  `FirstOrder.Language.Term.realize_congr_varSetLeft`,
  `FirstOrder.Language.BoundedFormula.realize_congr_freeVarSet`,
  `FirstOrder.Language.Formula.realize_congr_freeVarSet`: decidability-free valuation locality.
- `FirstOrder.Language.BoundedFormula.realize_congr_of_agreeOn`,
  `FirstOrder.Language.Sentence.realize_congr_of_agreeOn`,
  `FirstOrder.Language.Theory.model_iff_of_agreeOn`: symbol-agreement locality.
- `FirstOrder.Language.BoundedFormula.restrictSymbols`,
  `FirstOrder.Language.BoundedFormula.onBoundedFormula_restrictSymbols`,
  `FirstOrder.Language.BoundedFormula.realize_restrictSymbols`,
  `FirstOrder.Language.Sentence.realize_restrictSymbols_self`,
  `FirstOrder.Language.LHom.exists_eq_onBoundedFormula_of_subset_range`,
  `FirstOrder.Language.LHom.exists_eq_onSentence_of_subset_range`: sublanguage descent and pullback.
- `FirstOrder.Language.reflFirstVarFormula`, `FirstOrder.Language.eqTwoVarsFormula`,
  `FirstOrder.Language.twoUnaryPredLanguage`, `FirstOrder.Language.twoUnaryPredUnivStructure`,
  `FirstOrder.Language.twoUnaryPredEmptyStructure`,
  `FirstOrder.Language.exists_freeVarSet_locality_separation_fin_two`,
  `FirstOrder.Language.exists_symbol_locality_separation_fin_two`: nontrivial `Fin 2` witnesses.

## References

* Stefan Hetzl, Jannik Vierling, *Induction and Skolemization in saturation theorem proving*,
  arXiv:2105.07734 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v u' v' uα uβ uγ uδ w

namespace FirstOrder.Language

/-! ### Variable supports, syntactic stability, and valuation locality on terms -/

namespace Term

variable {L : Language.{u, v}} {α : Type uα} {β : Type uβ} {γ : Type uγ} {δ : Type uδ}

/-- The variable support $\mathrm{var}(t) \subseteq \alpha$ of an $\mathcal{L}$-term $t$, defined
recursively without any decidability assumption on $\alpha$. -/
def varSet : L.Term α → Set α
  | var a => {a} | func _ ts => ⋃ i, (ts i).varSet

/-- Recursive characterization of `Term.varSet`. -/
theorem varSet_def (t : L.Term α) :
    t.varSet = match t with | var a => {a} | func _ ts => ⋃ i, (ts i).varSet := by cases t <;> rfl

/-- The variable support of `Term.var a` is `{a}`. -/
@[simp, grind =] theorem varSet_var (a : α) : (var a : L.Term α).varSet = {a} := rfl

/-- The variable support of `Term.func f ts` is the union of `(ts i).varSet`. -/
@[simp, grind =] theorem varSet_func {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α) :
    (func f ts).varSet = ⋃ i, (ts i).varSet := rfl

/-- When `α` has decidable equality, `t.varFinset` coerces to `t.varSet`. -/
@[simp] theorem coe_varFinset [DecidableEq α] (t : L.Term α) :
    (t.varFinset : Set α) = t.varSet := by
  induction t with | var _ => simp | func _ _ ih => simp [ih]

/-- The variable support `t.varSet` of every first-order term is finite. -/
theorem finite_varSet (t : L.Term α) : t.varSet.Finite := by
  induction t with
  | var a => exact Set.finite_singleton a | func _ _ ih => exact Set.finite_iUnion ih

/-- The left variable support $\mathrm{var}_{\mathrm{L}}(t) \subseteq \alpha$ of an
$\mathcal{L}$-term $t$ over $\alpha \oplus \beta$, defined without `[DecidableEq α]`. -/
def varSetLeft : L.Term (α ⊕ β) → Set α
  | var (.inl a) => {a} | var (.inr _) => ∅ | func _ ts => ⋃ i, (ts i).varSetLeft

/-- Recursive characterization of `Term.varSetLeft`. -/
theorem varSetLeft_def (t : L.Term (α ⊕ β)) :
    t.varSetLeft = match t with
      | var (.inl a) => {a} | var (.inr _) => ∅ | func _ ts => ⋃ i, (ts i).varSetLeft := by
  rcases t with (_ | _) | _ <;> rfl

/-- The left variable support of `Term.var (Sum.inl a)` is `{a}`. -/
@[simp, grind =] theorem varSetLeft_var_inl (a : α) :
    (var (Sum.inl a) : L.Term (α ⊕ β)).varSetLeft = {a} := rfl

/-- The left variable support of `Term.var (Sum.inr b)` is `∅`. -/
@[simp, grind =] theorem varSetLeft_var_inr (b : β) :
    (var (Sum.inr b) : L.Term (α ⊕ β)).varSetLeft = ∅ := rfl

/-- The left variable support of `Term.func f ts` is the union of `(ts i).varSetLeft`. -/
@[simp, grind =] theorem varSetLeft_func {k : ℕ} (f : L.Functions k)
    (ts : Fin k → L.Term (α ⊕ β)) : (func f ts).varSetLeft = ⋃ i, (ts i).varSetLeft := rfl

/-- An element `a : α` belongs to `t.varSetLeft` iff `Sum.inl a` belongs to `t.varSet`. -/
theorem mem_varSetLeft_iff {t : L.Term (α ⊕ β)} {a : α} :
    a ∈ t.varSetLeft ↔ Sum.inl a ∈ t.varSet := by
  induction t with | var x => cases x <;> simp | func _ _ ih => simp [ih]

/-- `t.varSetLeft` is the preimage of `t.varSet` under `Sum.inl`. -/
theorem varSetLeft_eq_preimage (t : L.Term (α ⊕ β)) : t.varSetLeft = Sum.inl ⁻¹' t.varSet :=
  Set.ext fun _ ↦ mem_varSetLeft_iff

/-- When `α` has decidable equality, `t.varFinsetLeft` coerces to `t.varSetLeft`. -/
@[simp] theorem coe_varFinsetLeft [DecidableEq α] (t : L.Term (α ⊕ β)) :
    (t.varFinsetLeft : Set α) = t.varSetLeft := by
  induction t with | var x => cases x <;> simp | func _ _ ih => simp [ih]

/-- The left variable support `t.varSetLeft` of every term over `α ⊕ β` is finite. -/
theorem finite_varSetLeft (t : L.Term (α ⊕ β)) : t.varSetLeft.Finite := by
  induction t with
  | var x => cases x with | inl a => exact Set.finite_singleton a | inr _ => exact Set.finite_empty
  | func _ _ ih => exact Set.finite_iUnion ih

/-- Relabeling a term maps `varSet` by image. -/
@[simp, grind =] theorem varSet_relabel (g : α → β) (t : L.Term α) :
    (t.relabel g).varSet = g '' t.varSet := by
  induction t with | var _ => simp | func _ _ ih => simp [ih, Set.image_iUnion]

/-- `varSetLeft` of a relabeled term is the preimage under `Sum.inl` of the image of `varSet`. -/
@[simp, grind =] theorem varSetLeft_relabel (g : α → β ⊕ γ) (t : L.Term α) :
    (t.relabel g).varSetLeft = Sum.inl ⁻¹' (g '' t.varSet) := by
  rw [varSetLeft_eq_preimage, varSet_relabel]

/-- Relabeling both summands via `Sum.map f g` maps `varSetLeft` to `f '' t.varSetLeft`. -/
theorem varSetLeft_relabel_sumMap (f : α → γ) (g : β → δ) (t : L.Term (α ⊕ β)) :
    (t.relabel (Sum.map f g)).varSetLeft = f '' t.varSetLeft := by
  ext c; simp only [varSetLeft_relabel, Set.mem_preimage, Set.mem_image, mem_varSetLeft_iff]
  refine ⟨?_, fun ⟨a, ha, h⟩ ↦ ⟨Sum.inl a, ha, congrArg Sum.inl h⟩⟩
  rintro ⟨a | _, hx, h⟩ <;> cases h; exact ⟨a, hx, rfl⟩

/-- Lifting bound indices leaves `Term.varSetLeft` unchanged. -/
@[simp, grind =] theorem varSetLeft_liftAt {n : ℕ} (n' m : ℕ) (t : L.Term (α ⊕ Fin n)) :
    (t.liftAt n' m).varSetLeft = t.varSetLeft := by
  simpa [Term.liftAt] using varSetLeft_relabel_sumMap id _ t

/-- Substituting variables in a term maps `varSet` to the union of `(σ a).varSet`. -/
@[simp, grind =] theorem varSet_subst (t : L.Term α) (σ : α → L.Term β) :
    (t.subst σ).varSet = ⋃ a ∈ t.varSet, (σ a).varSet := by
  induction t with
  | var _ => simp | func _ _ ih => simp only [subst, varSet_func, ih, ← Set.biUnion_iUnion]

/-- Substituting variables into `α ⊕ γ` maps `varSetLeft` to the union of `(σ a).varSetLeft`. -/
@[simp, grind =] theorem varSetLeft_subst (t : L.Term α) (σ : α → L.Term (β ⊕ γ)) :
    (t.subst σ).varSetLeft = ⋃ a ∈ t.varSet, (σ a).varSetLeft := by
  rw [varSetLeft_eq_preimage, varSet_subst, Set.preimage_iUnion₂]
  simp_rw [← varSetLeft_eq_preimage]

/-- Bound-index lifting `Term.liftAt` preserves the occurring function symbols of a term. -/
@[simp, grind =] theorem functionsIn_liftAt {n : ℕ} (n' m : ℕ) (t : L.Term (α ⊕ Fin n)) :
    (t.liftAt n' m).functionsIn = t.functionsIn := t.functionsIn_relabel _

/-- Free-variable valuation locality for terms (without `DecidableEq α`): if two valuations `v,
v' : α → M` agree on `t.varSet`, then `t.realize v = t.realize v'`. -/
theorem realize_congr_varSet {M : Type w} [L.Structure M] {t : L.Term α} {v v' : α → M}
    (h : Set.EqOn v v' t.varSet) : t.realize v = t.realize v' := by
  induction t with
  | var a => exact h (Set.mem_singleton a)
  | func _ ts ih =>
    simp only [realize_func]; congr 1; funext i
    exact ih i (h.mono (Set.subset_iUnion (fun j ↦ (ts j).varSet) i))

/-- Left-variable valuation locality for terms over `α ⊕ β` (without `DecidableEq α`): if `v, v'
: α → M` agree on `t.varSetLeft`, then `t.realize (Sum.elim v xs)` and `t.realize (Sum.elim v'
xs)` coincide for every `xs : β → M`. -/
theorem realize_congr_varSetLeft {M : Type w} [L.Structure M] {t : L.Term (α ⊕ β)} {v v' : α → M}
    (h : Set.EqOn v v' t.varSetLeft) (xs : β → M) :
    t.realize (Sum.elim v xs) = t.realize (Sum.elim v' xs) := by
  refine t.realize_congr_varSet fun x hx ↦ ?_
  rcases x with a | _
  · exact h (mem_varSetLeft_iff.mpr hx)
  · rfl

end Term

/-! ### Variable and symbol supports of bounded formulas, syntactic stability, and locality -/

namespace BoundedFormula

variable {L : Language.{u, v}} {α : Type uα} {β : Type uβ} {n : ℕ}

/-- The free-variable support $\mathrm{fv}(\varphi) \subseteq \alpha$ of a bounded
$\mathcal{L}$-formula $\varphi$, defined recursively without `[DecidableEq α]`. -/
def freeVarSet : ∀ {n}, L.BoundedFormula α n → Set α
  | _, falsum => ∅ | _, equal t₁ t₂ => t₁.varSetLeft ∪ t₂.varSetLeft
  | _, rel _ ts => ⋃ i, (ts i).varSetLeft | _, imp φ ψ => φ.freeVarSet ∪ ψ.freeVarSet
  | _, all φ => φ.freeVarSet

/-- Recursive characterization of `BoundedFormula.freeVarSet`. -/
theorem freeVarSet_def (φ : L.BoundedFormula α n) :
    φ.freeVarSet = match φ with
      | falsum => ∅ | equal t₁ t₂ => t₁.varSetLeft ∪ t₂.varSetLeft
      | rel _ ts => ⋃ i, (ts i).varSetLeft | imp φ₁ φ₂ => φ₁.freeVarSet ∪ φ₂.freeVarSet
      | all θ => θ.freeVarSet := by cases φ <;> rfl

/-- The arity-tagged function symbols $\mathrm{Func}(\varphi) \subseteq \Sigma^{\mathrm{func}}$
occurring in a bounded $\mathcal{L}$-formula $\varphi$. -/
def functionsIn : ∀ {n}, L.BoundedFormula α n → Set (Σ k, L.Functions k)
  | _, falsum => ∅ | _, equal t₁ t₂ => t₁.functionsIn ∪ t₂.functionsIn
  | _, rel _ ts => ⋃ i, (ts i).functionsIn | _, imp φ ψ => φ.functionsIn ∪ ψ.functionsIn
  | _, all φ => φ.functionsIn

/-- Recursive characterization of `BoundedFormula.functionsIn`. -/
theorem functionsIn_def (φ : L.BoundedFormula α n) :
    φ.functionsIn = match φ with
      | falsum => ∅ | equal t₁ t₂ => t₁.functionsIn ∪ t₂.functionsIn
      | rel _ ts => ⋃ i, (ts i).functionsIn | imp φ₁ φ₂ => φ₁.functionsIn ∪ φ₂.functionsIn
      | all θ => θ.functionsIn := by cases φ <;> rfl

/-- The arity-tagged relation symbols $\mathrm{Rel}(\varphi) \subseteq \Sigma^{\mathrm{rel}}$
occurring in a bounded $\mathcal{L}$-formula $\varphi$ (logical equality contributes none). -/
def relationsIn : ∀ {n}, L.BoundedFormula α n → Set (Σ k, L.Relations k)
  | _, falsum => ∅ | _, equal _ _ => ∅ | _, rel R _ => {⟨_, R⟩}
  | _, imp φ ψ => φ.relationsIn ∪ ψ.relationsIn | _, all φ => φ.relationsIn

/-- Recursive characterization of `BoundedFormula.relationsIn`. -/
theorem relationsIn_def (φ : L.BoundedFormula α n) :
    φ.relationsIn = match φ with
      | falsum => ∅ | equal _ _ => ∅ | rel R _ => {⟨_, R⟩}
      | imp φ₁ φ₂ => φ₁.relationsIn ∪ φ₂.relationsIn | all θ => θ.relationsIn := by
  cases φ <;> rfl

/-- The free-variable support of `falsum` is `∅`. -/
@[simp, grind =] theorem freeVarSet_falsum : (falsum : L.BoundedFormula α n).freeVarSet = ∅ := rfl

/-- The free-variable support of `⊥` is `∅`. -/
@[simp, grind =] theorem freeVarSet_bot : (⊥ : L.BoundedFormula α n).freeVarSet = ∅ := rfl

/-- The free-variable support of `equal t₁ t₂` is `t₁.varSetLeft ∪ t₂.varSetLeft`. -/
@[simp, grind =] theorem freeVarSet_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂ : L.BoundedFormula α n).freeVarSet = t₁.varSetLeft ∪ t₂.varSetLeft := rfl

/-- The free-variable support of `t₁.bdEqual t₂` is `t₁.varSetLeft ∪ t₂.varSetLeft`. -/
@[simp, grind =] theorem freeVarSet_bdEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁.bdEqual t₂).freeVarSet = t₁.varSetLeft ∪ t₂.varSetLeft := rfl

/-- The free-variable support of `t₁.equal t₂` is `t₁.varSet ∪ t₂.varSet`. -/
@[simp, grind =] theorem freeVarSet_termEqual (t₁ t₂ : L.Term α) :
    (t₁.equal t₂).freeVarSet = t₁.varSet ∪ t₂.varSet := by
  simp [Term.equal, Function.Injective.preimage_image Sum.inl_injective]

/-- The free-variable support of `rel R ts` is the union of `(ts i).varSetLeft`. -/
@[simp, grind =] theorem freeVarSet_rel {k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ Fin n)) :
    (rel R ts : L.BoundedFormula α n).freeVarSet = ⋃ i, (ts i).varSetLeft := rfl

/-- The free-variable support of `R.boundedFormula ts` is the union of `(ts i).varSetLeft`. -/
@[simp, grind =] theorem freeVarSet_boundedFormula {k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ Fin n)) :
    (R.boundedFormula ts).freeVarSet = ⋃ i, (ts i).varSetLeft := rfl

/-- The free-variable support of `R.formula ts` is the union of `(ts i).varSet`. -/
@[simp, grind =] theorem freeVarSet_formula {k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term α) :
    (R.formula ts).freeVarSet = ⋃ i, (ts i).varSet := by
  simp [Relations.formula, Function.Injective.preimage_image Sum.inl_injective]

/-- The free-variable support of `φ.imp ψ` is `φ.freeVarSet ∪ ψ.freeVarSet`. -/
@[simp, grind =] theorem freeVarSet_imp (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := rfl

/-- Universal quantification `all` preserves `freeVarSet`. -/
@[simp, grind =] theorem freeVarSet_all (φ : L.BoundedFormula α (n + 1)) :
    φ.all.freeVarSet = φ.freeVarSet := rfl

/-- Negation `not` preserves `freeVarSet`. -/
@[simp, grind =] theorem freeVarSet_not (φ : L.BoundedFormula α n) :
    φ.not.freeVarSet = φ.freeVarSet := by simp [BoundedFormula.not]

/-- The free-variable support of `⊤` is `∅`. -/
@[simp, grind =] theorem freeVarSet_top : (⊤ : L.BoundedFormula α n).freeVarSet = ∅ := by
  change (⊥ : L.BoundedFormula α n).not.freeVarSet = ∅; simp

/-- The free-variable support of `φ ⊓ ψ` is `φ.freeVarSet ∪ ψ.freeVarSet`. -/
@[simp, grind =] theorem freeVarSet_inf (φ ψ : L.BoundedFormula α n) :
    (φ ⊓ ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := by
  change (φ.imp ψ.not).not.freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet; simp

/-- The free-variable support of `φ ⊔ ψ` is `φ.freeVarSet ∪ ψ.freeVarSet`. -/
@[simp, grind =] theorem freeVarSet_sup (φ ψ : L.BoundedFormula α n) :
    (φ ⊔ ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := by
  change (φ.not.imp ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet; simp

/-- The free-variable support of `φ.iff ψ` is `φ.freeVarSet ∪ ψ.freeVarSet`. -/
@[simp, grind =] theorem freeVarSet_iff (φ ψ : L.BoundedFormula α n) :
    (φ.iff ψ).freeVarSet = φ.freeVarSet ∪ ψ.freeVarSet := by
  simp [BoundedFormula.iff, Set.union_comm ψ.freeVarSet]

/-- Existential quantification `ex` preserves `freeVarSet`. -/
@[simp, grind =] theorem freeVarSet_ex (φ : L.BoundedFormula α (n + 1)) :
    φ.ex.freeVarSet = φ.freeVarSet := by simp [BoundedFormula.ex]

/-- Iterated universal quantification `alls` preserves `freeVarSet`. -/
@[simp, grind =] theorem freeVarSet_alls (φ : L.BoundedFormula α n) :
    φ.alls.freeVarSet = φ.freeVarSet := by
  induction n with | zero => rfl | succ _ ih => rw [alls, ih, freeVarSet_all]

/-- Iterated existential quantification `exs` preserves `freeVarSet`. -/
@[simp, grind =] theorem freeVarSet_exs (φ : L.BoundedFormula α n) :
    φ.exs.freeVarSet = φ.freeVarSet := by
  induction n with | zero => rfl | succ _ ih => rw [exs, ih, freeVarSet_ex]

/-- When `α` has decidable equality, `φ.freeVarFinset` coerces to `φ.freeVarSet`. -/
@[simp] theorem coe_freeVarFinset [DecidableEq α] (φ : L.BoundedFormula α n) :
    (φ.freeVarFinset : Set α) = φ.freeVarSet := by
  induction φ with
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ] | all _ ih => simp [ih] | _ => simp

/-- The free-variable support `φ.freeVarSet` of every bounded formula is finite. -/
theorem finite_freeVarSet (φ : L.BoundedFormula α n) : φ.freeVarSet.Finite := by
  induction φ with
  | falsum => exact Set.finite_empty
  | equal t₁ t₂ => exact t₁.finite_varSetLeft.union t₂.finite_varSetLeft
  | rel _ ts => exact Set.finite_iUnion fun i ↦ (ts i).finite_varSetLeft
  | imp _ _ ihφ ihψ => exact ihφ.union ihψ | all _ ih => exact ih

/-- No function symbols occur in `falsum`. -/
@[simp, grind =] theorem functionsIn_falsum : (falsum : L.BoundedFormula α n).functionsIn = ∅ := rfl

/-- No function symbols occur in `⊥`. -/
@[simp, grind =] theorem functionsIn_bot : (⊥ : L.BoundedFormula α n).functionsIn = ∅ := rfl

/-- Function symbols occurring in `equal t₁ t₂` are `t₁.functionsIn ∪ t₂.functionsIn`. -/
@[simp, grind =] theorem functionsIn_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂ : L.BoundedFormula α n).functionsIn = t₁.functionsIn ∪ t₂.functionsIn := rfl

/-- Function symbols occurring in `t₁.bdEqual t₂` are `t₁.functionsIn ∪ t₂.functionsIn`. -/
@[simp, grind =] theorem functionsIn_bdEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁.bdEqual t₂).functionsIn = t₁.functionsIn ∪ t₂.functionsIn := rfl

/-- Function symbols occurring in `t₁.equal t₂` are `t₁.functionsIn ∪ t₂.functionsIn`. -/
@[simp, grind =] theorem functionsIn_termEqual (t₁ t₂ : L.Term α) :
    (t₁.equal t₂).functionsIn = t₁.functionsIn ∪ t₂.functionsIn := by simp [Term.equal]

/-- Function symbols occurring in `rel R ts` are the union of `(ts i).functionsIn`. -/
@[simp, grind =] theorem functionsIn_rel {k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ Fin n)) :
    (rel R ts : L.BoundedFormula α n).functionsIn = ⋃ i, (ts i).functionsIn := rfl

/-- Function symbols occurring in `R.boundedFormula ts` are the union of `(ts i).functionsIn`. -/
@[simp, grind =] theorem functionsIn_boundedFormula {k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ Fin n)) :
    (R.boundedFormula ts).functionsIn = ⋃ i, (ts i).functionsIn := rfl

/-- Function symbols occurring in `R.formula ts` are the union of `(ts i).functionsIn`. -/
@[simp, grind =] theorem functionsIn_formula {k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term α) :
    (R.formula ts).functionsIn = ⋃ i, (ts i).functionsIn := by simp [Relations.formula]

/-- Function symbols occurring in `φ.imp ψ` are `φ.functionsIn ∪ ψ.functionsIn`. -/
@[simp, grind =] theorem functionsIn_imp (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).functionsIn = φ.functionsIn ∪ ψ.functionsIn := rfl

/-- Universal quantification `all` preserves `functionsIn`. -/
@[simp, grind =] theorem functionsIn_all (φ : L.BoundedFormula α (n + 1)) :
    φ.all.functionsIn = φ.functionsIn := rfl

/-- Negation `not` preserves `functionsIn`. -/
@[simp, grind =] theorem functionsIn_not (φ : L.BoundedFormula α n) :
    φ.not.functionsIn = φ.functionsIn := by simp [BoundedFormula.not]

/-- No function symbols occur in `⊤`. -/
@[simp, grind =] theorem functionsIn_top : (⊤ : L.BoundedFormula α n).functionsIn = ∅ := by
  change (⊥ : L.BoundedFormula α n).not.functionsIn = ∅; simp

/-- Function symbols occurring in `φ ⊓ ψ` are `φ.functionsIn ∪ ψ.functionsIn`. -/
@[simp, grind =] theorem functionsIn_inf (φ ψ : L.BoundedFormula α n) :
    (φ ⊓ ψ).functionsIn = φ.functionsIn ∪ ψ.functionsIn := by
  change (φ.imp ψ.not).not.functionsIn = φ.functionsIn ∪ ψ.functionsIn; simp

/-- Function symbols occurring in `φ ⊔ ψ` are `φ.functionsIn ∪ ψ.functionsIn`. -/
@[simp, grind =] theorem functionsIn_sup (φ ψ : L.BoundedFormula α n) :
    (φ ⊔ ψ).functionsIn = φ.functionsIn ∪ ψ.functionsIn := by
  change (φ.not.imp ψ).functionsIn = φ.functionsIn ∪ ψ.functionsIn; simp

/-- Function symbols occurring in `φ.iff ψ` are `φ.functionsIn ∪ ψ.functionsIn`. -/
@[simp, grind =] theorem functionsIn_iff (φ ψ : L.BoundedFormula α n) :
    (φ.iff ψ).functionsIn = φ.functionsIn ∪ ψ.functionsIn := by
  simp [BoundedFormula.iff, Set.union_comm ψ.functionsIn]

/-- Existential quantification `ex` preserves `functionsIn`. -/
@[simp, grind =] theorem functionsIn_ex (φ : L.BoundedFormula α (n + 1)) :
    φ.ex.functionsIn = φ.functionsIn := by simp [BoundedFormula.ex]

/-- Iterated universal quantification `alls` preserves `functionsIn`. -/
@[simp, grind =] theorem functionsIn_alls (φ : L.BoundedFormula α n) :
    φ.alls.functionsIn = φ.functionsIn := by
  induction n with | zero => rfl | succ _ ih => rw [alls, ih, functionsIn_all]

/-- Iterated existential quantification `exs` preserves `functionsIn`. -/
@[simp, grind =] theorem functionsIn_exs (φ : L.BoundedFormula α n) :
    φ.exs.functionsIn = φ.functionsIn := by
  induction n with | zero => rfl | succ _ ih => rw [exs, ih, functionsIn_ex]

/-- Every finitary bounded formula mentions only finitely many function symbols. -/
theorem finite_functionsIn (φ : L.BoundedFormula α n) : φ.functionsIn.Finite := by
  induction φ with
  | falsum => exact Set.finite_empty
  | equal t₁ t₂ => exact t₁.functionsIn_finite.union t₂.functionsIn_finite
  | rel _ ts => exact Set.finite_iUnion fun i ↦ (ts i).functionsIn_finite
  | imp _ _ ihφ ihψ => exact ihφ.union ihψ | all _ ih => exact ih

/-- No relation symbols occur in `falsum`. -/
@[simp, grind =] theorem relationsIn_falsum : (falsum : L.BoundedFormula α n).relationsIn = ∅ := rfl

/-- No relation symbols occur in `⊥`. -/
@[simp, grind =] theorem relationsIn_bot : (⊥ : L.BoundedFormula α n).relationsIn = ∅ := rfl

/-- No relation symbols occur in `equal t₁ t₂`. -/
@[simp, grind =] theorem relationsIn_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂ : L.BoundedFormula α n).relationsIn = ∅ := rfl

/-- No relation symbols occur in `t₁.bdEqual t₂`. -/
@[simp, grind =] theorem relationsIn_bdEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁.bdEqual t₂).relationsIn = ∅ := rfl

/-- No relation symbols occur in `t₁.equal t₂`. -/
@[simp, grind =] theorem relationsIn_termEqual (t₁ t₂ : L.Term α) :
    (t₁.equal t₂).relationsIn = ∅ := rfl

/-- The only relation symbol occurring in `rel R ts` is `⟨k, R⟩`. -/
@[simp, grind =] theorem relationsIn_rel {k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ Fin n)) :
    (rel R ts : L.BoundedFormula α n).relationsIn = {⟨k, R⟩} := rfl

/-- The only relation symbol occurring in `R.boundedFormula ts` is `⟨k, R⟩`. -/
@[simp, grind =] theorem relationsIn_boundedFormula {k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ Fin n)) :
    (R.boundedFormula ts).relationsIn = {⟨k, R⟩} := rfl

/-- The only relation symbol occurring in `R.formula ts` is `⟨k, R⟩`. -/
@[simp, grind =] theorem relationsIn_formula {k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term α) :
    (R.formula ts).relationsIn = {⟨k, R⟩} := rfl

/-- Relation symbols occurring in `φ.imp ψ` are `φ.relationsIn ∪ ψ.relationsIn`. -/
@[simp, grind =] theorem relationsIn_imp (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).relationsIn = φ.relationsIn ∪ ψ.relationsIn := rfl

/-- Universal quantification `all` preserves `relationsIn`. -/
@[simp, grind =] theorem relationsIn_all (φ : L.BoundedFormula α (n + 1)) :
    φ.all.relationsIn = φ.relationsIn := rfl

/-- Negation `not` preserves `relationsIn`. -/
@[simp, grind =] theorem relationsIn_not (φ : L.BoundedFormula α n) :
    φ.not.relationsIn = φ.relationsIn := by simp [BoundedFormula.not]

/-- No relation symbols occur in `⊤`. -/
@[simp, grind =] theorem relationsIn_top : (⊤ : L.BoundedFormula α n).relationsIn = ∅ := by
  change (⊥ : L.BoundedFormula α n).not.relationsIn = ∅; simp

/-- Relation symbols occurring in `φ ⊓ ψ` are `φ.relationsIn ∪ ψ.relationsIn`. -/
@[simp, grind =] theorem relationsIn_inf (φ ψ : L.BoundedFormula α n) :
    (φ ⊓ ψ).relationsIn = φ.relationsIn ∪ ψ.relationsIn := by
  change (φ.imp ψ.not).not.relationsIn = φ.relationsIn ∪ ψ.relationsIn; simp

/-- Relation symbols occurring in `φ ⊔ ψ` are `φ.relationsIn ∪ ψ.relationsIn`. -/
@[simp, grind =] theorem relationsIn_sup (φ ψ : L.BoundedFormula α n) :
    (φ ⊔ ψ).relationsIn = φ.relationsIn ∪ ψ.relationsIn := by
  change (φ.not.imp ψ).relationsIn = φ.relationsIn ∪ ψ.relationsIn; simp

/-- Relation symbols occurring in `φ.iff ψ` are `φ.relationsIn ∪ ψ.relationsIn`. -/
@[simp, grind =] theorem relationsIn_iff (φ ψ : L.BoundedFormula α n) :
    (φ.iff ψ).relationsIn = φ.relationsIn ∪ ψ.relationsIn := by
  simp [BoundedFormula.iff, Set.union_comm ψ.relationsIn]

/-- Existential quantification `ex` preserves `relationsIn`. -/
@[simp, grind =] theorem relationsIn_ex (φ : L.BoundedFormula α (n + 1)) :
    φ.ex.relationsIn = φ.relationsIn := by simp [BoundedFormula.ex]

/-- Iterated universal quantification `alls` preserves `relationsIn`. -/
@[simp, grind =] theorem relationsIn_alls (φ : L.BoundedFormula α n) :
    φ.alls.relationsIn = φ.relationsIn := by
  induction n with | zero => rfl | succ _ ih => rw [alls, ih, relationsIn_all]

/-- Iterated existential quantification `exs` preserves `relationsIn`. -/
@[simp, grind =] theorem relationsIn_exs (φ : L.BoundedFormula α n) :
    φ.exs.relationsIn = φ.relationsIn := by
  induction n with | zero => rfl | succ _ ih => rw [exs, ih, relationsIn_ex]

/-- Every finitary bounded formula mentions only finitely many relation symbols. -/
theorem finite_relationsIn (φ : L.BoundedFormula α n) : φ.relationsIn.Finite := by
  induction φ with
  | falsum | equal _ _ => exact Set.finite_empty
  | rel R _ => exact Set.finite_singleton (⟨_, R⟩ : Σ k, L.Relations k)
  | imp _ _ ihφ ihψ => exact ihφ.union ihψ | all _ ih => exact ih

/-- Bound-variable weakening `castLE` preserves `freeVarSet`. -/
@[simp, grind =] theorem freeVarSet_castLE {m : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m) :
    (φ.castLE h).freeVarSet = φ.freeVarSet := by
  induction φ generalizing n with
  | falsum => rfl
  | equal _ _ => simp only [castLE, freeVarSet_equal, Term.varSetLeft_relabel_sumMap, Set.image_id]
  | rel _ _ =>
    simp only [castLE, freeVarSet_rel, Function.comp_apply, Term.varSetLeft_relabel_sumMap,
      Set.image_id]
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ] | all _ ih => simp [ih]

/-- Bound-variable weakening `castLE` preserves `functionsIn`. -/
@[simp, grind =] theorem functionsIn_castLE {m : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m) :
    (φ.castLE h).functionsIn = φ.functionsIn := by
  induction φ generalizing n with
  | falsum => rfl | equal _ _ => simp | rel _ _ => simp [Function.comp_def]
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ] | all _ ih => simp [ih]

/-- Bound-variable weakening `castLE` preserves `relationsIn`. -/
@[simp, grind =] theorem relationsIn_castLE {m : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m) :
    (φ.castLE h).relationsIn = φ.relationsIn := by
  induction φ generalizing n with
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ] | all _ ih => simp [ih] | _ => rfl

private lemma functionsIn_mapTermRel_id {g : ℕ → ℕ}
    (ft : ∀ k, L.Term (α ⊕ Fin k) → L.Term (β ⊕ Fin (g k)))
    (h : ∀ k, L.BoundedFormula β (g (k + 1)) → L.BoundedFormula β (g k + 1))
    (hft : ∀ k (t : L.Term (α ⊕ Fin k)), (ft k t).functionsIn = t.functionsIn)
    (hh : ∀ k (ψ : L.BoundedFormula β (g (k + 1))), (h k ψ).functionsIn = ψ.functionsIn)
    (φ : L.BoundedFormula α n) :
    (φ.mapTermRel ft (fun _ ↦ id) h).functionsIn = φ.functionsIn := by
  induction φ with
  | falsum => rfl | equal _ _ | rel _ _ => simp [mapTermRel, hft]
  | imp _ _ ihφ ihψ => simp [mapTermRel, ihφ, ihψ] | all _ ih => simp [mapTermRel, hh, ih]

private lemma relationsIn_mapTermRel_id {g : ℕ → ℕ}
    (ft : ∀ k, L.Term (α ⊕ Fin k) → L.Term (β ⊕ Fin (g k)))
    (h : ∀ k, L.BoundedFormula β (g (k + 1)) → L.BoundedFormula β (g k + 1))
    (hh : ∀ k (ψ : L.BoundedFormula β (g (k + 1))), (h k ψ).relationsIn = ψ.relationsIn)
    (φ : L.BoundedFormula α n) :
    (φ.mapTermRel ft (fun _ ↦ id) h).relationsIn = φ.relationsIn := by
  induction φ with
  | imp _ _ ihφ ihψ => simp [mapTermRel, ihφ, ihψ] | all _ ih => simp [mapTermRel, hh, ih]
  | _ => rfl

/-- Bound-index lifting `liftAt` preserves `freeVarSet`. -/
@[simp, grind =] theorem freeVarSet_liftAt (n' m : ℕ) (φ : L.BoundedFormula α n) :
    (φ.liftAt n' m).freeVarSet = φ.freeVarSet := by
  induction φ with
  | falsum => rfl | equal _ _ | rel _ _ => simp [liftAt, mapTermRel]
  | imp _ _ ihφ ihψ => simp only [liftAt, mapTermRel] at *; simp [ihφ, ihψ]
  | all _ ih => simp only [liftAt, mapTermRel] at *; simp [ih]

/-- Bound-index lifting `liftAt` preserves `functionsIn`. -/
@[simp, grind =] theorem functionsIn_liftAt (n' m : ℕ) (φ : L.BoundedFormula α n) :
    (φ.liftAt n' m).functionsIn = φ.functionsIn :=
  functionsIn_mapTermRel_id _ _ (fun _ t ↦ t.functionsIn_liftAt n' m)
    (fun _ ψ ↦ ψ.functionsIn_castLE _) φ

/-- Bound-index lifting `liftAt` preserves `relationsIn`. -/
@[simp, grind =] theorem relationsIn_liftAt (n' m : ℕ) (φ : L.BoundedFormula α n) :
    (φ.liftAt n' m).relationsIn = φ.relationsIn :=
  relationsIn_mapTermRel_id _ _ (fun _ ψ ↦ ψ.relationsIn_castLE _) φ

private lemma varSetLeft_relabel_relabelAux {m k : ℕ} (g : α → β ⊕ Fin m)
    (t : L.Term (α ⊕ Fin k)) :
    (t.relabel (relabelAux g k)).varSetLeft = Sum.inl ⁻¹' (g '' t.varSetLeft) := by
  ext b; simp only [Term.varSetLeft_relabel, Set.mem_preimage, Set.mem_image,
    Term.mem_varSetLeft_iff]
  refine ⟨?_, fun ⟨a, ha, ha_eq⟩ ↦ ⟨Sum.inl a, ha, by simp [relabelAux, ha_eq]⟩⟩
  rintro ⟨a | _, hx, h⟩
  · rcases hg : g a with c | _
    · simp only [relabelAux, Function.comp_apply, Sum.map_inl, hg, Equiv.sumAssoc_apply_inl_inl,
        Sum.inl.injEq] at h; exact ⟨a, hx, hg.trans (congrArg Sum.inl h)⟩
    · simp [relabelAux, hg] at h
  · simp [relabelAux] at h

/-- Free-variable relabeling along `g : α → β ⊕ Fin m` maps `φ.freeVarSet` to `Sum.inl ⁻¹' (g ''
φ.freeVarSet)`. -/
@[simp, grind =] theorem freeVarSet_relabel {m : ℕ} (g : α → β ⊕ Fin m)
    (φ : L.BoundedFormula α n) : (φ.relabel g).freeVarSet = Sum.inl ⁻¹' (g '' φ.freeVarSet) := by
  induction φ with
  | falsum => simp
  | equal _ _ =>
    simp only [relabel, mapTermRel, freeVarSet_equal, varSetLeft_relabel_relabelAux,
      Set.image_union, Set.preimage_union]
  | rel _ _ =>
    simp only [relabel, mapTermRel, freeVarSet_rel, varSetLeft_relabel_relabelAux,
      Set.image_iUnion, Set.preimage_iUnion]
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ, Set.image_union] | all _ ih => simp [ih]

/-- Free-variable relabeling preserves `functionsIn`. -/
@[simp, grind =] theorem functionsIn_relabel {m : ℕ} (g : α → β ⊕ Fin m)
    (φ : L.BoundedFormula α n) : (φ.relabel g).functionsIn = φ.functionsIn :=
  functionsIn_mapTermRel_id _ _ (fun _ t ↦ t.functionsIn_relabel _)
    (fun _ ψ ↦ ψ.functionsIn_castLE _) φ

/-- Free-variable relabeling preserves `relationsIn`. -/
@[simp, grind =] theorem relationsIn_relabel {m : ℕ} (g : α → β ⊕ Fin m)
    (φ : L.BoundedFormula α n) : (φ.relabel g).relationsIn = φ.relationsIn :=
  relationsIn_mapTermRel_id _ _ (fun _ ψ ↦ ψ.relationsIn_castLE _) φ

private lemma varSetLeft_subst_sumElim {k : ℕ} (σ : α → L.Term β) (t : L.Term (α ⊕ Fin k)) :
    (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))).varSetLeft =
      ⋃ a ∈ t.varSetLeft, (σ a).varSet := by
  ext b; simp only [Term.varSetLeft_subst, Set.mem_iUnion, exists_prop, Term.mem_varSetLeft_iff]
  refine ⟨?_, fun ⟨a, ha, hb⟩ ↦ ⟨Sum.inl a, ha, by simp [hb]⟩⟩
  rintro ⟨a | _, hx, h⟩
  · simp only [Sum.elim_inl, Function.comp_apply, Term.varSet_relabel, Set.mem_image,
      Sum.inl.injEq, exists_eq_right] at h; exact ⟨a, hx, h⟩
  · simp at h

private lemma functionsIn_subst_sumElim {k : ℕ} (σ : α → L.Term β) (t : L.Term (α ⊕ Fin k)) :
    (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))).functionsIn =
      t.functionsIn ∪ ⋃ a ∈ t.varSetLeft, (σ a).functionsIn := by
  classical
  rw [Term.functionsIn_subst]; congr 1; ext s
  simp only [Set.mem_iUnion, exists_prop, Term.mem_varSetLeft_iff, ← Finset.mem_coe,
    Term.coe_varFinset]
  refine ⟨?_, fun ⟨a, ha, hs⟩ ↦ ⟨Sum.inl a, ha, by simpa using hs⟩⟩
  rintro ⟨a | _, hx, hs⟩
  · exact ⟨a, hx, by simpa using hs⟩
  · simp at hs

/-- Term substitution replaces each free variable in `φ.freeVarSet` by the variable support of
its substituted term. -/
@[simp, grind =] theorem freeVarSet_subst (φ : L.BoundedFormula α n) (σ : α → L.Term β) :
    (φ.subst σ).freeVarSet = ⋃ a ∈ φ.freeVarSet, (σ a).varSet := by
  induction φ with
  | falsum => simp [subst, mapTermRel]
  | equal _ _ =>
    simp only [subst, mapTermRel, freeVarSet_equal, varSetLeft_subst_sumElim, Set.biUnion_union]
  | rel _ _ =>
    simp only [subst, mapTermRel, freeVarSet_rel, varSetLeft_subst_sumElim, ← Set.biUnion_iUnion]
  | imp _ _ ihφ ihψ =>
    simp only [subst, mapTermRel, freeVarSet_imp] at *; rw [ihφ, ihψ, Set.biUnion_union]
  | all _ ih => simp only [subst, mapTermRel] at *; simpa using ih

/-- Exact occurring function symbol set of a substituted bounded formula `φ.subst σ`. -/
@[simp, grind =] theorem functionsIn_subst (φ : L.BoundedFormula α n) (σ : α → L.Term β) :
    (φ.subst σ).functionsIn = φ.functionsIn ∪ ⋃ a ∈ φ.freeVarSet, (σ a).functionsIn := by
  induction φ with
  | falsum => simp [subst, mapTermRel]
  | equal _ _ =>
    simp only [subst, mapTermRel, functionsIn_equal, freeVarSet_equal, functionsIn_subst_sumElim,
      Set.biUnion_union]; ac_rfl
  | rel _ _ =>
    simp only [subst, mapTermRel, functionsIn_rel, freeVarSet_rel, functionsIn_subst_sumElim,
      Set.iUnion_union_distrib, ← Set.biUnion_iUnion]
  | imp _ _ ihφ ihψ =>
    simp only [subst, mapTermRel, functionsIn_imp, freeVarSet_imp, Set.biUnion_union] at *
    rw [ihφ, ihψ]; ac_rfl
  | all _ ih => simp only [subst, mapTermRel, functionsIn_all, freeVarSet_all] at *; exact ih

/-- Free-variable substitution adds at most the occurring function symbols of the terms
substituted for variables in `φ.freeVarSet`. -/
theorem functionsIn_subst_subset (φ : L.BoundedFormula α n) (σ : α → L.Term β) :
    (φ.subst σ).functionsIn ⊆ φ.functionsIn ∪ ⋃ a ∈ φ.freeVarSet, (σ a).functionsIn :=
  (φ.functionsIn_subst σ).subset

/-- Free-variable substitution preserves all occurring function symbols of `φ`. -/
theorem functionsIn_subset_functionsIn_subst (φ : L.BoundedFormula α n) (σ : α → L.Term β) :
    φ.functionsIn ⊆ (φ.subst σ).functionsIn := by
  rw [functionsIn_subst]; exact Set.subset_union_left

/-- Free-variable substitution preserves `relationsIn`. -/
@[simp, grind =] theorem relationsIn_subst (φ : L.BoundedFormula α n) (σ : α → L.Term β) :
    (φ.subst σ).relationsIn = φ.relationsIn :=
  relationsIn_mapTermRel_id (g := id) _ (fun _ ↦ id) (fun _ _ ↦ rfl) φ

/-- Converting `φ : L.BoundedFormula α n` to `φ.toFormula : L.Formula (α ⊕ Fin n)` has left
free-variable preimage equal to `φ.freeVarSet`. -/
@[simp, grind =] theorem preimage_inl_freeVarSet_toFormula (φ : L.BoundedFormula α n) :
    Sum.inl ⁻¹' φ.toFormula.freeVarSet = φ.freeVarSet := by
  induction φ with
  | falsum => rfl
  | equal _ _ => simp [Set.preimage_union, ← Term.varSetLeft_eq_preimage]
  | rel _ _ => simp [Set.preimage_iUnion, ← Term.varSetLeft_eq_preimage]
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ, Set.preimage_union]
  | all φ ih =>
    ext a; simp only [toFormula, freeVarSet_all, freeVarSet_relabel, Set.mem_preimage,
      Set.mem_image, ← ih]
    refine ⟨?_, fun ha ↦ ⟨Sum.inl a, ha, rfl⟩⟩
    rintro ⟨x | j, hx, h⟩
    · cases h; exact hx
    · rcases hfin : finSumFinEquiv.symm j with _ | _ <;> simp [hfin] at h

/-- Converting `φ` to `φ.toFormula` preserves `functionsIn`. -/
@[simp, grind =] theorem functionsIn_toFormula (φ : L.BoundedFormula α n) :
    φ.toFormula.functionsIn = φ.functionsIn := by
  induction φ with
  | falsum => rfl | equal _ _ | rel _ _ => simp
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ] | all _ ih => simp [ih]

/-- Converting `φ` to `φ.toFormula` preserves `relationsIn`. -/
@[simp, grind =] theorem relationsIn_toFormula (φ : L.BoundedFormula α n) :
    φ.toFormula.relationsIn = φ.relationsIn := by
  induction φ with
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ] | all _ ih => simp [ih] | _ => rfl

/-- Free-variable valuation locality for bounded formulas (without `DecidableEq α`): if `v, v' :
α → M` agree on `φ.freeVarSet`, then `φ.Realize v xs ↔ φ.Realize v' xs` for every bound tuple `xs
: Fin n → M`. -/
theorem realize_congr_freeVarSet {M : Type w} [L.Structure M] {φ : L.BoundedFormula α n}
    {v v' : α → M} (h : Set.EqOn v v' φ.freeVarSet) (xs : Fin n → M) :
    φ.Realize v xs ↔ φ.Realize v' xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [Realize, t₁.realize_congr_varSetLeft (h.mono Set.subset_union_left) xs,
      t₂.realize_congr_varSetLeft (h.mono Set.subset_union_right) xs]
  | rel _ ts =>
    simp only [Realize]
    have hts : (fun i ↦ (ts i).realize (Sum.elim v xs)) = fun i ↦ (ts i).realize (Sum.elim v' xs) :=
      funext fun i ↦ (ts i).realize_congr_varSetLeft
        (h.mono (Set.subset_iUnion (fun j ↦ (ts j).varSetLeft) i)) xs
    rw [hts]
  | imp _ _ ihφ ihψ =>
    exact imp_congr (ihφ (h.mono Set.subset_union_left) xs) (ihψ (h.mono Set.subset_union_right) xs)
  | all _ ih => exact forall_congr' fun m ↦ ih h (Fin.snoc xs m)

/-- Symbol-agreement locality for bounded formulas: two `L`-structures `S₁` and `S₂` on the same
carrier `M` agreeing on all function symbols in `φ.functionsIn` and all relation symbols in
`φ.relationsIn` realize `φ` identically at all free and bound valuations. -/
theorem realize_congr_of_agreeOn {M : Type w} (φ : L.BoundedFormula α n) (S₁ S₂ : L.Structure M)
    (hF : ∀ {k} (f : L.Functions k), ⟨k, f⟩ ∈ φ.functionsIn →
      ∀ xs, @Structure.funMap L M S₁ k f xs = @Structure.funMap L M S₂ k f xs)
    (hR : ∀ {k} (R : L.Relations k), ⟨k, R⟩ ∈ φ.relationsIn →
      ∀ xs, @Structure.RelMap L M S₁ k R xs ↔ @Structure.RelMap L M S₂ k R xs)
    (v : α → M) (xs : Fin n → M) :
    @BoundedFormula.Realize L M S₁ α n φ v xs ↔ @BoundedFormula.Realize L M S₂ α n φ v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [Realize]
    rw [t₁.realize_congr_of_agreeOn S₁ S₂ (fun f hf ↦ hF f (Set.mem_union_left _ hf)),
      t₂.realize_congr_of_agreeOn S₁ S₂ (fun f hf ↦ hF f (Set.mem_union_right _ hf))]
  | rel R ts =>
    simp only [Realize]
    have hts : (fun i ↦ @Term.realize L M S₁ _ (Sum.elim v xs) (ts i)) =
        fun i ↦ @Term.realize L M S₂ _ (Sum.elim v xs) (ts i) :=
      funext fun i ↦ (ts i).realize_congr_of_agreeOn S₁ S₂
        (fun f hf ↦ hF f (Set.mem_iUnion.mpr ⟨i, hf⟩)) _
    rw [hts]; exact hR R (Set.mem_singleton (⟨_, R⟩ : Σ k, L.Relations k)) _
  | imp _ _ ihφ ihψ =>
    exact imp_congr
      (ihφ (fun f hf ↦ hF f (Set.mem_union_left _ hf))
        (fun R hR' ↦ hR R (Set.mem_union_left _ hR')) xs)
      (ihψ (fun f hf ↦ hF f (Set.mem_union_right _ hf))
        (fun R hR' ↦ hR R (Set.mem_union_right _ hR')) xs)
  | all _ ih => exact forall_congr' fun m ↦ ih hF hR (Fin.snoc xs m)

end BoundedFormula

/-! ### Formulas, sentences, theories, and language homomorphisms -/

namespace Formula

variable {L : Language.{u, v}} {α : Type uα} {β : Type uβ}

/-- Free-variable support of `Formula.relabel g φ` equals the image `g '' φ.freeVarSet`. -/
@[simp, grind =] theorem freeVarSet_relabel (g : α → β) (φ : L.Formula α) :
    (φ.relabel g).freeVarSet = g '' φ.freeVarSet := by
  rw [Formula.relabel, BoundedFormula.freeVarSet_relabel, Set.image_comp,
    Function.Injective.preimage_image Sum.inl_injective]

/-- Free-variable valuation locality for formulas (without `DecidableEq α`): if `v, v' : α → M`
agree on `φ.freeVarSet`, then `φ.Realize v ↔ φ.Realize v'`. -/
theorem realize_congr_freeVarSet {M : Type w} [L.Structure M] {φ : L.Formula α} {v v' : α → M}
    (h : Set.EqOn v v' φ.freeVarSet) : φ.Realize v ↔ φ.Realize v' :=
  BoundedFormula.realize_congr_freeVarSet h default

end Formula

/-- Symbol-agreement locality for sentences: two `L`-structures `S₁` and `S₂` on `M` agreeing on
`φ.functionsIn` and `φ.relationsIn` satisfy `φ` identically. -/
theorem Sentence.realize_congr_of_agreeOn {L : Language.{u, v}} {M : Type w} (φ : L.Sentence)
    (S₁ S₂ : L.Structure M)
    (hF : ∀ {k} (f : L.Functions k), ⟨k, f⟩ ∈ φ.functionsIn →
      ∀ xs, @Structure.funMap L M S₁ k f xs = @Structure.funMap L M S₂ k f xs)
    (hR : ∀ {k} (R : L.Relations k), ⟨k, R⟩ ∈ φ.relationsIn →
      ∀ xs, @Structure.RelMap L M S₁ k R xs ↔ @Structure.RelMap L M S₂ k R xs) :
    @Sentence.Realize L M S₁ φ ↔ @Sentence.Realize L M S₂ φ :=
  BoundedFormula.realize_congr_of_agreeOn φ S₁ S₂ hF hR default default

namespace Theory

variable {L : Language.{u, v}}

/-- The arity-tagged function symbols $\mathrm{Func}(T) = \bigcup_{\varphi \in T}
\mathrm{Func}(\varphi)$ occurring in an $\mathcal{L}$-theory $T$. -/
def functionsIn (T : L.Theory) : Set (Σ k, L.Functions k) := ⋃ φ ∈ T, φ.functionsIn

/-- Explicit definition of `Theory.functionsIn` as an indexed union over sentences of `T`. -/
theorem functionsIn_def (T : L.Theory) : T.functionsIn = ⋃ φ ∈ T, φ.functionsIn := rfl

/-- The arity-tagged relation symbols $\mathrm{Rel}(T) = \bigcup_{\varphi \in T}
\mathrm{Rel}(\varphi)$ occurring in an $\mathcal{L}$-theory $T$. -/
def relationsIn (T : L.Theory) : Set (Σ k, L.Relations k) := ⋃ φ ∈ T, φ.relationsIn

/-- Explicit definition of `Theory.relationsIn` as an indexed union over sentences of `T`. -/
theorem relationsIn_def (T : L.Theory) : T.relationsIn = ⋃ φ ∈ T, φ.relationsIn := rfl

@[simp, grind =] theorem mem_functionsIn {T : L.Theory} {s : Σ k, L.Functions k} :
    s ∈ T.functionsIn ↔ ∃ φ ∈ T, s ∈ φ.functionsIn := by simp [functionsIn]

@[simp, grind =] theorem mem_relationsIn {T : L.Theory} {s : Σ k, L.Relations k} :
    s ∈ T.relationsIn ↔ ∃ φ ∈ T, s ∈ φ.relationsIn := by simp [relationsIn]

@[simp, grind =] theorem functionsIn_empty : (∅ : L.Theory).functionsIn = ∅ := by simp [functionsIn]

@[simp, grind =] theorem relationsIn_empty : (∅ : L.Theory).relationsIn = ∅ := by simp [relationsIn]

@[simp, grind =] theorem functionsIn_singleton (φ : L.Sentence) :
    ({φ} : L.Theory).functionsIn = φ.functionsIn := by simp [functionsIn]

@[simp, grind =] theorem relationsIn_singleton (φ : L.Sentence) :
    ({φ} : L.Theory).relationsIn = φ.relationsIn := by simp [relationsIn]

@[simp, grind =] theorem functionsIn_union (T₁ T₂ : L.Theory) :
    (T₁ ∪ T₂).functionsIn = T₁.functionsIn ∪ T₂.functionsIn := Set.biUnion_union _ _ _

/-- Relation symbols occurring in `T₁ ∪ T₂` are `T₁.relationsIn ∪ T₂.relationsIn`. -/
@[simp, grind =] theorem relationsIn_union (T₁ T₂ : L.Theory) :
    (T₁ ∪ T₂).relationsIn = T₁.relationsIn ∪ T₂.relationsIn := Set.biUnion_union _ _ _

/-- Symbol-agreement locality for theories: two `L`-structures `S₁` and `S₂` on the same carrier
`M` agreeing on `T.functionsIn` and `T.relationsIn` model `T` identically. -/
theorem model_iff_of_agreeOn {M : Type w} (T : L.Theory) (S₁ S₂ : L.Structure M)
    (hF : ∀ {k} (f : L.Functions k), ⟨k, f⟩ ∈ T.functionsIn →
      ∀ xs, @Structure.funMap L M S₁ k f xs = @Structure.funMap L M S₂ k f xs)
    (hR : ∀ {k} (R : L.Relations k), ⟨k, R⟩ ∈ T.relationsIn →
      ∀ xs, @Structure.RelMap L M S₁ k R xs ↔ @Structure.RelMap L M S₂ k R xs) :
    @Theory.Model L M S₁ T ↔ @Theory.Model L M S₂ T := by
  simp only [@Theory.model_iff L M S₁ T, @Theory.model_iff L M S₂ T]
  exact forall₂_congr fun φ hφ ↦ φ.realize_congr_of_agreeOn S₁ S₂
    (fun f hf ↦ hF f (Set.subset_biUnion_of_mem hφ hf))
    (fun R hR' ↦ hR R (Set.subset_biUnion_of_mem hφ hR'))

end Theory

namespace LHom

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {α : Type uα} {β : Type uβ} {n : ℕ}

/-- Language homomorphisms preserve `Term.varSet`. -/
@[simp, grind =] theorem varSet_onTerm (g : L →ᴸ L') (t : L.Term α) :
    (g.onTerm t).varSet = t.varSet := by
  induction t with | var _ => rfl | func _ _ ih => simp [ih]

/-- Language homomorphisms preserve `Term.varSetLeft`. -/
@[simp, grind =] theorem varSetLeft_onTerm (g : L →ᴸ L') (t : L.Term (α ⊕ β)) :
    (g.onTerm t).varSetLeft = t.varSetLeft := by
  rw [Term.varSetLeft_eq_preimage, varSet_onTerm, ← Term.varSetLeft_eq_preimage]

/-- Language homomorphisms preserve `freeVarSet` of bounded formulas. -/
@[simp, grind =] theorem freeVarSet_onBoundedFormula (g : L →ᴸ L') (φ : L.BoundedFormula α n) :
    (g.onBoundedFormula φ).freeVarSet = φ.freeVarSet := by
  induction φ with
  | falsum => rfl | equal _ _ | rel _ _ => simp
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ] | all _ ih => simp [ih]

/-- Language homomorphisms map `functionsIn` of a bounded formula to its exact symbol image. -/
@[simp, grind =] theorem functionsIn_onBoundedFormula (g : L →ᴸ L') (φ : L.BoundedFormula α n) :
    (g.onBoundedFormula φ).functionsIn =
      (fun s : Σ k, L.Functions k ↦ (⟨s.1, g.onFunction s.2⟩ : Σ k, L'.Functions k)) ''
        φ.functionsIn := by
  induction φ with
  | falsum => simp | equal _ _ => simp [Set.image_union] | rel _ _ => simp [Set.image_iUnion]
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ, Set.image_union] | all _ ih => simp [ih]

/-- Language homomorphisms map `relationsIn` of a bounded formula to its exact symbol image. -/
@[simp, grind =] theorem relationsIn_onBoundedFormula (g : L →ᴸ L') (φ : L.BoundedFormula α n) :
    (g.onBoundedFormula φ).relationsIn =
      (fun s : Σ k, L.Relations k ↦ (⟨s.1, g.onRelation s.2⟩ : Σ k, L'.Relations k)) ''
        φ.relationsIn := by
  induction φ with
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ, Set.image_union] | all _ ih => simp [ih] | _ => simp

end LHom

/-! ### Sublanguage restriction and language-map pullback -/

section Sublanguage

variable {L : Language.{u, v}} {F : Set (Σ k, L.Functions k)} {R : Set (Σ k, L.Relations k)}

/-- When `F` is finite, `symbSublang F R` has finitely many function symbols across all arities. -/
instance instFiniteSigmaFunctionsSymbSublang [Finite F] :
    Finite (Σ k, (symbSublang F R).Functions k) :=
  Finite.of_injective (fun s : Σ k, (symbSublang F R).Functions k ↦ (⟨⟨s.1, s.2.val⟩,
    s.2.property⟩ : F))
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by cases congrArg Subtype.val h; rfl

/-- When `R` is finite, `symbSublang F R` has finitely many relation symbols across all arities. -/
instance instFiniteSigmaRelationsSymbSublang [Finite R] :
    Finite (Σ k, (symbSublang F R).Relations k) :=
  Finite.of_injective (fun s : Σ k, (symbSublang F R).Relations k ↦ (⟨⟨s.1, s.2.val⟩,
    s.2.property⟩ : R))
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by cases congrArg Subtype.val h; rfl

namespace BoundedFormula

variable {α : Type uα} {n : ℕ}

/-- Restricts a finitary bounded `L`-formula `φ` with `φ.functionsIn ⊆ F` and `φ.relationsIn ⊆ R`
to the symbol sublanguage `symbSublang F R`. -/
def restrictSymbols : ∀ {n} (φ : L.BoundedFormula α n), φ.functionsIn ⊆ F → φ.relationsIn ⊆ R →
    (symbSublang F R).BoundedFormula α n
  | _, falsum, _, _ => falsum
  | _, equal t₁ t₂, hF, _ =>
      equal (t₁.restrictSymbols (Set.subset_union_left.trans hF))
        (t₂.restrictSymbols (Set.subset_union_right.trans hF))
  | _, rel r ts, hF, hR =>
      rel ⟨r, hR (Set.mem_singleton (⟨_, r⟩ : Σ k, L.Relations k))⟩ fun i ↦
        (ts i).restrictSymbols ((Set.subset_iUnion (fun j ↦ (ts j).functionsIn) i).trans hF)
  | _, imp φ ψ, hF, hR =>
      (φ.restrictSymbols (Set.subset_union_left.trans hF) (Set.subset_union_left.trans hR)).imp
        (ψ.restrictSymbols (Set.subset_union_right.trans hF) (Set.subset_union_right.trans hR))
  | _, all φ, hF, hR => (φ.restrictSymbols hF hR).all

/-- Recursive characterization of `BoundedFormula.restrictSymbols`. -/
theorem restrictSymbols_def (φ : L.BoundedFormula α n) (hF : φ.functionsIn ⊆ F)
    (hR : φ.relationsIn ⊆ R) :
    φ.restrictSymbols hF hR = match φ, hF, hR with
      | falsum, _, _ => falsum
      | equal t₁ t₂, hF, _ =>
          equal (t₁.restrictSymbols (Set.subset_union_left.trans hF))
            (t₂.restrictSymbols (Set.subset_union_right.trans hF))
      | rel r ts, hF, hR =>
          rel ⟨r, hR (Set.mem_singleton (⟨_, r⟩ : Σ k, L.Relations k))⟩ fun i ↦
            (ts i).restrictSymbols ((Set.subset_iUnion (fun j ↦ (ts j).functionsIn) i).trans hF)
      | imp φ₁ φ₂, hF, hR =>
          (φ₁.restrictSymbols (Set.subset_union_left.trans hF) (Set.subset_union_left.trans hR)).imp
            (φ₂.restrictSymbols (Set.subset_union_right.trans hF) (Set.subset_union_right.trans hR))
      | all θ, hF, hR => (θ.restrictSymbols hF hR).all := by cases φ <;> rfl

/-- `restrictSymbols` sends `falsum` to `falsum`. -/
@[simp] theorem restrictSymbols_falsum (hF : (falsum : L.BoundedFormula α n).functionsIn ⊆ F)
    (hR : (falsum : L.BoundedFormula α n).relationsIn ⊆ R) :
    (falsum.restrictSymbols hF hR : (symbSublang F R).BoundedFormula α n) = falsum := rfl

/-- `restrictSymbols` commutes with `equal`. -/
@[simp] theorem restrictSymbols_equal (t₁ t₂ : L.Term (α ⊕ Fin n))
    (hF : (equal t₁ t₂ : L.BoundedFormula α n).functionsIn ⊆ F)
    (hR : (equal t₁ t₂ : L.BoundedFormula α n).relationsIn ⊆ R) :
    ((equal t₁ t₂).restrictSymbols hF hR : (symbSublang F R).BoundedFormula α n) =
      equal (t₁.restrictSymbols (Set.subset_union_left.trans hF))
        (t₂.restrictSymbols (Set.subset_union_right.trans hF)) := rfl

/-- `restrictSymbols` commutes with `rel` by restricting `r` to `R`. -/
@[simp] theorem restrictSymbols_rel {k : ℕ} (r : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ Fin n)) (hF : (rel r ts : L.BoundedFormula α n).functionsIn ⊆ F)
    (hR : (rel r ts : L.BoundedFormula α n).relationsIn ⊆ R) :
    ((rel r ts).restrictSymbols hF hR : (symbSublang F R).BoundedFormula α n) =
      rel (⟨r, hR (Set.mem_singleton (⟨k, r⟩ : Σ m, L.Relations m))⟩ :
          (symbSublang F R).Relations k) fun i ↦
        (ts i).restrictSymbols ((Set.subset_iUnion (fun j ↦ (ts j).functionsIn) i).trans hF) := rfl

/-- `restrictSymbols` commutes with `imp`. -/
@[simp] theorem restrictSymbols_imp (φ ψ : L.BoundedFormula α n)
    (hF : (φ.imp ψ).functionsIn ⊆ F) (hR : (φ.imp ψ).relationsIn ⊆ R) :
    ((φ.imp ψ).restrictSymbols hF hR : (symbSublang F R).BoundedFormula α n) =
      (φ.restrictSymbols (Set.subset_union_left.trans hF) (Set.subset_union_left.trans hR)).imp
        (ψ.restrictSymbols (Set.subset_union_right.trans hF)
          (Set.subset_union_right.trans hR)) := rfl

/-- `restrictSymbols` commutes with `all`. -/
@[simp] theorem restrictSymbols_all (φ : L.BoundedFormula α (n + 1))
    (hF : φ.all.functionsIn ⊆ F) (hR : φ.all.relationsIn ⊆ R) :
    (φ.all.restrictSymbols hF hR : (symbSublang F R).BoundedFormula α n) =
      (φ.restrictSymbols hF hR).all := rfl

/-- Translating `φ.restrictSymbols hF hR` back along `symbSublangIncl F R` recovers `φ`. -/
@[simp] theorem onBoundedFormula_restrictSymbols (φ : L.BoundedFormula α n)
    (hF : φ.functionsIn ⊆ F) (hR : φ.relationsIn ⊆ R) :
    (symbSublangIncl F R).onBoundedFormula (φ.restrictSymbols hF hR) = φ := by
  induction φ with
  | falsum => rfl | equal _ _ => simp [Term.bdEqual]
  | rel _ _ => simp [Relations.boundedFormula, Function.comp_def]
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ] | all _ ih => exact congrArg all (ih hF hR)

/-- On any carrier `M` where the `L`-structure expands an `(symbSublang F R)`-structure along
`symbSublangIncl F R`, `φ.restrictSymbols hF hR` is realized identically to `φ`. -/
@[simp] theorem realize_restrictSymbols {M : Type w} [L.Structure M]
    [(symbSublang F R).Structure M] [(symbSublangIncl F R).IsExpansionOn M]
    (φ : L.BoundedFormula α n) (hF : φ.functionsIn ⊆ F) (hR : φ.relationsIn ⊆ R) (v : α → M)
    (xs : Fin n → M) : (φ.restrictSymbols hF hR).Realize v xs ↔ φ.Realize v xs := by
  rw [← LHom.realize_onBoundedFormula (symbSublangIncl F R), onBoundedFormula_restrictSymbols]

/-- On the sublanguage reduct `(symbSublangIncl F R).reduct M` of any `L`-structure `M`,
`φ.restrictSymbols hF hR` is realized identically to `φ` in `M`. -/
theorem realize_restrictSymbols_reduct {M : Type w} [L.Structure M] (φ : L.BoundedFormula α n)
    (hF : φ.functionsIn ⊆ F) (hR : φ.relationsIn ⊆ R) (v : α → M) (xs : Fin n → M) :
    @BoundedFormula.Realize _ M ((symbSublangIncl F R).reduct M) α n
      (φ.restrictSymbols hF hR) v xs ↔ φ.Realize v xs :=
  @realize_restrictSymbols L F R α n M _ ((symbSublangIncl F R).reduct M)
    ((symbSublangIncl F R).isExpansionOn_reduct M) φ hF hR v xs

/-- The canonical symbol sublanguage `symbSublang φ.functionsIn φ.relationsIn` of any finitary
bounded formula `φ` has finitely many symbols. -/
theorem finite_symbols_symbSublang_self (φ : L.BoundedFormula α n) :
    Finite (symbSublang φ.functionsIn φ.relationsIn).Symbols := by
  have : Finite φ.functionsIn := φ.finite_functionsIn.to_subtype
  have : Finite φ.relationsIn := φ.finite_relationsIn.to_subtype
  exact Set.finite_univ_iff.mp (Set.range_inl_union_range_inr ▸
    (Set.finite_range Sum.inl).union (Set.finite_range Sum.inr))

end BoundedFormula

/-- Every first-order sentence `φ` descends to its finite symbol sublanguage `symbSublang
φ.functionsIn φ.relationsIn` with identical satisfaction on every `L`-structure `M`. -/
theorem Sentence.realize_restrictSymbols_self {M : Type w} [L.Structure M] (φ : L.Sentence) :
    @Sentence.Realize _ M ((symbSublangIncl φ.functionsIn φ.relationsIn).reduct M)
      (φ.restrictSymbols subset_rfl subset_rfl) ↔ M ⊨ φ :=
  BoundedFormula.realize_restrictSymbols_reduct φ subset_rfl subset_rfl default default

namespace LHom

variable {L₀ : Language.{u', v'}} {α : Type uα}

/-- Pulling a finitary bounded formula back along an arbitrary (not necessarily injective)
language homomorphism `g : L₀ →ᴸ L`: if `φ.functionsIn` and `φ.relationsIn` lie in the symbol
ranges of `g`, then `φ = g.onBoundedFormula ψ` for some bounded `L₀`-formula `ψ`. -/
theorem exists_eq_onBoundedFormula_of_subset_range (g : L₀ →ᴸ L) {n : ℕ}
    (φ : L.BoundedFormula α n)
    (hF : φ.functionsIn ⊆
      Set.range fun s : Σ k, L₀.Functions k ↦ (⟨s.1, g.onFunction s.2⟩ : Σ k, L.Functions k))
    (hR : φ.relationsIn ⊆
      Set.range fun s : Σ k, L₀.Relations k ↦ (⟨s.1, g.onRelation s.2⟩ : Σ k, L.Relations k)) :
    ∃ ψ : L₀.BoundedFormula α n, g.onBoundedFormula ψ = φ := by
  obtain ⟨h, hh⟩ := g.exists_comp_eq_symbSublangIncl hF hR
  refine ⟨h.onBoundedFormula (φ.restrictSymbols subset_rfl subset_rfl), ?_⟩
  rw [← Function.comp_apply (f := g.onBoundedFormula), ← comp_onBoundedFormula, hh,
    BoundedFormula.onBoundedFormula_restrictSymbols]

/-- Pulling a finitary sentence back along an arbitrary language homomorphism `g : L₀ →ᴸ L` whose
symbol ranges contain `φ.functionsIn` and `φ.relationsIn`. -/
theorem exists_eq_onSentence_of_subset_range (g : L₀ →ᴸ L) (φ : L.Sentence)
    (hF : φ.functionsIn ⊆
      Set.range fun s : Σ k, L₀.Functions k ↦ (⟨s.1, g.onFunction s.2⟩ : Σ k, L.Functions k))
    (hR : φ.relationsIn ⊆
      Set.range fun s : Σ k, L₀.Relations k ↦ (⟨s.1, g.onRelation s.2⟩ : Σ k, L.Relations k)) :
    ∃ ψ : L₀.Sentence, g.onSentence ψ = φ :=
  g.exists_eq_onBoundedFormula_of_subset_range φ hF hR

end LHom

end Sublanguage

/-! ### Nontrivial separation witnesses for variable and symbol locality -/

section NontrivialWitnesses

/-- The formula $\varphi(x_0, x_1) \equiv (x_0 = x_0)$ in `Fin 2` over `Language.empty`. -/
def reflFirstVarFormula : Language.empty.Formula (Fin 2) := (Term.var 0).equal (Term.var 0)

/-- Explicit definition of `reflFirstVarFormula`. -/
theorem reflFirstVarFormula_def :
    reflFirstVarFormula = ((Term.var 0 : Language.empty.Term (Fin 2)).equal (Term.var 0)) := rfl

/-- The formula $\chi(x_0, x_1) \equiv (x_0 = x_1)$ in `Fin 2` over `Language.empty`. -/
def eqTwoVarsFormula : Language.empty.Formula (Fin 2) := (Term.var 0).equal (Term.var 1)

/-- Explicit definition of `eqTwoVarsFormula`. -/
theorem eqTwoVarsFormula_def :
    eqTwoVarsFormula = ((Term.var 0 : Language.empty.Term (Fin 2)).equal (Term.var 1)) := rfl

/-- The free-variable support of $x_0 = x_0$ in `Fin 2` is `{0}`. -/
@[simp, grind =] theorem freeVarSet_reflFirstVarFormula :
    reflFirstVarFormula.freeVarSet = {(0 : Fin 2)} := by simp [reflFirstVarFormula]

/-- The free-variable support of $x_0 = x_0$ in `Fin 2` is strictly proper (`≠ Set.univ`). -/
theorem freeVarSet_reflFirstVarFormula_ne_univ :
    reflFirstVarFormula.freeVarSet ≠ (Set.univ : Set (Fin 2)) := by
  rw [freeVarSet_reflFirstVarFormula]; intro h
  exact absurd (Set.mem_singleton_iff.mp (h.symm ▸ Set.mem_univ (1 : Fin 2))) (by decide)

/-- The free-variable support of $x_0 = x_1$ in `Fin 2` is `Set.univ`. -/
@[simp, grind =] theorem freeVarSet_eqTwoVarsFormula :
    eqTwoVarsFormula.freeVarSet = (Set.univ : Set (Fin 2)) := by
  ext ⟨i, hi⟩; rcases i with _ | _ | i <;> [simp [eqTwoVarsFormula]; simp [eqTwoVarsFormula]; omega]

/-- Nontrivial witness separation for free-variable locality on `Fin 2` over `Language.empty`:
`reflFirstVarFormula` ($x_0 = x_0$) has proper support $\{0\} \subsetneq \mathrm{univ}$ and is
satisfied identically by `![0, 0]` and `![0, 1]` differing at `1`, whereas `eqTwoVarsFormula`
($x_0 = x_1$) has full support $\mathrm{univ}$ and separates `![0, 0]` from `![0, 1]`. -/
theorem exists_freeVarSet_locality_separation_fin_two :
    Nontrivial (Fin 2) ∧ reflFirstVarFormula.freeVarSet ⊂ Set.univ ∧
      Set.EqOn (![(0 : Fin 2), 0] : Fin 2 → Fin 2) ![0, 1] reflFirstVarFormula.freeVarSet ∧
      (![(0 : Fin 2), 0] : Fin 2 → Fin 2) 1 ≠ (![0, 1] : Fin 2 → Fin 2) 1 ∧
      @Formula.Realize _ (Fin 2) Language.emptyStructure _ reflFirstVarFormula ![0, 0] ∧
      @Formula.Realize _ (Fin 2) Language.emptyStructure _ reflFirstVarFormula ![0, 1] ∧
      eqTwoVarsFormula.freeVarSet = Set.univ ∧
      @Formula.Realize _ (Fin 2) Language.emptyStructure _ eqTwoVarsFormula ![0, 0] ∧
      ¬ @Formula.Realize _ (Fin 2) Language.emptyStructure _ eqTwoVarsFormula ![0, 1] := by
  let _ : Language.empty.Structure (Fin 2) := Language.emptyStructure
  refine ⟨inferInstance,
    Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, freeVarSet_reflFirstVarFormula_ne_univ⟩, ?_,
    by decide, by simp [reflFirstVarFormula], by simp [reflFirstVarFormula],
    freeVarSet_eqTwoVarsFormula, by simp [eqTwoVarsFormula], by simp [eqTwoVarsFormula]⟩
  intro i hi; rcases Set.mem_singleton_iff.mp (freeVarSet_reflFirstVarFormula ▸ hi) with rfl; rfl

/-- Relational language with two unary predicates (`Bool`) and no other symbols. -/
def twoUnaryPredLanguage : Language.{0, 0} where
  Functions _ := Empty
  Relations | 1 => Bool | 0 => Empty | _ + 2 => Empty

/-- `twoUnaryPredLanguage` is a relational language. -/
instance instIsRelationalTwoUnaryPredLanguage : twoUnaryPredLanguage.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The sentence $\exists x\, P(x)$ over `twoUnaryPredLanguage`, mentioning only `false` ($P$). -/
def existsFirstUnarySentence : twoUnaryPredLanguage.Sentence :=
  (BoundedFormula.rel (L := twoUnaryPredLanguage) (α := Empty) (n := 1) (l := 1) false
    ![Term.var (Sum.inr 0)]).ex

/-- Explicit definition of `existsFirstUnarySentence`. -/
theorem existsFirstUnarySentence_def :
    existsFirstUnarySentence =
      (BoundedFormula.rel (L := twoUnaryPredLanguage) (α := Empty) (n := 1) (l := 1) false
        ![Term.var (Sum.inr 0)]).ex := rfl

/-- No function symbols occur in `existsFirstUnarySentence`. -/
@[simp, grind =] theorem functionsIn_existsFirstUnarySentence :
    existsFirstUnarySentence.functionsIn = ∅ :=
  Set.eq_empty_of_forall_notMem fun ⟨_, f⟩ ↦ Empty.elim f

/-- The only relation symbol in `existsFirstUnarySentence` is `false`. -/
@[simp, grind =] theorem relationsIn_existsFirstUnarySentence :
    existsFirstUnarySentence.relationsIn = {⟨1, (false : twoUnaryPredLanguage.Relations 1)⟩} := by
  rw [existsFirstUnarySentence, BoundedFormula.relationsIn_ex]; rfl

/-- The sentence $\forall x\, Q(x)$ over `twoUnaryPredLanguage`, mentioning only `true` ($Q$). -/
def forallSecondUnarySentence : twoUnaryPredLanguage.Sentence :=
  (BoundedFormula.rel (L := twoUnaryPredLanguage) (α := Empty) (n := 1) (l := 1) true
    ![Term.var (Sum.inr 0)]).all

/-- Explicit definition of `forallSecondUnarySentence`. -/
theorem forallSecondUnarySentence_def :
    forallSecondUnarySentence =
      (BoundedFormula.rel (L := twoUnaryPredLanguage) (α := Empty) (n := 1) (l := 1) true
        ![Term.var (Sum.inr 0)]).all := rfl

/-- No function symbols occur in `forallSecondUnarySentence`. -/
@[simp, grind =] theorem functionsIn_forallSecondUnarySentence :
    forallSecondUnarySentence.functionsIn = ∅ :=
  Set.eq_empty_of_forall_notMem fun ⟨_, f⟩ ↦ Empty.elim f

/-- The only relation symbol in `forallSecondUnarySentence` is `true`. -/
@[simp, grind =] theorem relationsIn_forallSecondUnarySentence :
    forallSecondUnarySentence.relationsIn = {⟨1, (true : twoUnaryPredLanguage.Relations 1)⟩} := by
  rw [forallSecondUnarySentence, BoundedFormula.relationsIn_all]; rfl

/-- Structure $\mathbf{M}_1$ on `Fin 2` over `twoUnaryPredLanguage` interpreting `false` ($P$) as
$\{0\}$ and `true` ($Q$) as $\{0, 1\} = \mathrm{univ}$. -/
@[instance_reducible] def twoUnaryPredUnivStructure : twoUnaryPredLanguage.Structure (Fin 2) where
  funMap f := Empty.elim f
  RelMap {n} r x := match n, r with
    | 1, false => x 0 = 0 | 1, true => True | 0, r => Empty.elim r | _ + 2, r => Empty.elim r

/-- In `twoUnaryPredUnivStructure`, predicate `false` holds at `x` iff `x 0 = 0`. -/
@[simp, grind =] theorem twoUnaryPredUnivStructure_relMap_false (x : Fin 1 → Fin 2) :
    @Structure.RelMap _ _ twoUnaryPredUnivStructure 1 false x ↔ x 0 = 0 := Iff.rfl

/-- In `twoUnaryPredUnivStructure`, predicate `true` holds identically. -/
@[simp, grind =] theorem twoUnaryPredUnivStructure_relMap_true (x : Fin 1 → Fin 2) :
    @Structure.RelMap _ _ twoUnaryPredUnivStructure 1 true x ↔ True := Iff.rfl

/-- Structure $\mathbf{M}_2$ on `Fin 2` over `twoUnaryPredLanguage` interpreting `false` ($P$) as
$\{0\}$ and `true` ($Q$) as $\emptyset$. -/
@[instance_reducible] def twoUnaryPredEmptyStructure : twoUnaryPredLanguage.Structure (Fin 2) where
  funMap f := Empty.elim f
  RelMap {n} r x := match n, r with
    | 1, false => x 0 = 0 | 1, true => False | 0, r => Empty.elim r | _ + 2, r => Empty.elim r

/-- In `twoUnaryPredEmptyStructure`, predicate `false` holds at `x` iff `x 0 = 0`. -/
@[simp, grind =] theorem twoUnaryPredEmptyStructure_relMap_false (x : Fin 1 → Fin 2) :
    @Structure.RelMap _ _ twoUnaryPredEmptyStructure 1 false x ↔ x 0 = 0 := Iff.rfl

/-- In `twoUnaryPredEmptyStructure`, predicate `true` never holds. -/
@[simp, grind =] theorem twoUnaryPredEmptyStructure_relMap_true (x : Fin 1 → Fin 2) :
    @Structure.RelMap _ _ twoUnaryPredEmptyStructure 1 true x ↔ False := Iff.rfl

/-- Nontrivial witness separation for symbol-agreement locality on `Fin 2` over
`twoUnaryPredLanguage`: `twoUnaryPredUnivStructure` and `twoUnaryPredEmptyStructure` agree on the
occurring symbols of $\exists x\, P(x)$ and both satisfy $\exists x\, P(x)$, whereas $\forall x\,
Q(x)$ holds in `twoUnaryPredUnivStructure` and fails in `twoUnaryPredEmptyStructure`. -/
theorem exists_symbol_locality_separation_fin_two :
    Nontrivial (Fin 2) ∧
      (∀ {k} (f : twoUnaryPredLanguage.Functions k), ⟨k, f⟩ ∈ existsFirstUnarySentence.functionsIn →
        ∀ xs, @Structure.funMap _ _ twoUnaryPredUnivStructure k f xs =
          @Structure.funMap _ _ twoUnaryPredEmptyStructure k f xs) ∧
      (∀ {k} (R : twoUnaryPredLanguage.Relations k), ⟨k, R⟩ ∈ existsFirstUnarySentence.relationsIn →
        ∀ xs, @Structure.RelMap _ _ twoUnaryPredUnivStructure k R xs ↔
          @Structure.RelMap _ _ twoUnaryPredEmptyStructure k R xs) ∧
      @Sentence.Realize _ (Fin 2) twoUnaryPredUnivStructure existsFirstUnarySentence ∧
      @Sentence.Realize _ (Fin 2) twoUnaryPredEmptyStructure existsFirstUnarySentence ∧
      @Sentence.Realize _ (Fin 2) twoUnaryPredUnivStructure forallSecondUnarySentence ∧
      ¬ @Sentence.Realize _ (Fin 2) twoUnaryPredEmptyStructure forallSecondUnarySentence := by
  refine ⟨inferInstance, fun f ↦ Empty.elim f, ?_, ?_, ?_, ?_, ?_⟩
  · intro k R hR xs; rw [relationsIn_existsFirstUnarySentence, Set.mem_singleton_iff] at hR
    cases hR; rfl
  · let _ : twoUnaryPredLanguage.Structure (Fin 2) := twoUnaryPredUnivStructure
    rw [Sentence.Realize, Formula.Realize, existsFirstUnarySentence, BoundedFormula.realize_ex]
    exact ⟨0, rfl⟩
  · let _ : twoUnaryPredLanguage.Structure (Fin 2) := twoUnaryPredEmptyStructure
    rw [Sentence.Realize, Formula.Realize, existsFirstUnarySentence, BoundedFormula.realize_ex]
    exact ⟨0, rfl⟩
  · let _ : twoUnaryPredLanguage.Structure (Fin 2) := twoUnaryPredUnivStructure
    intro _; trivial
  · let _ : twoUnaryPredLanguage.Structure (Fin 2) := twoUnaryPredEmptyStructure
    intro h; exact h 0

end NontrivialWitnesses

end FirstOrder.Language
