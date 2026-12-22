module

public import PaperLib.ModelTheory.UniversalAlgebra.TermAlgebra
public import TauCeti.ModelTheory.Sublanguage

import Mathlib.Topology.Compactness.Compact
import TauCeti.ModelTheory.Term.Substitution

/-!
# Sentential Consequence Relations, Deductive Equivalence, and Logical Matrices

Domain-agnostic foundations of Abstract Algebraic Logic over arbitrary first-order languages `L`
and variable types `Var`: structural sentential consequence relations (`VarSententialLogic`) and
their complete lattice, unary and binary formula substitutions (`substSingle`, `substPair`), the
parameterized Deduction-Detachment Theorem (`HasDDTWith`, `HasDDT`, `HasFiniteDDT`), cross-language
deductive equivalence (`DeductivelyEquivWith`, `IsDeductivelyEquiv`) with its Blok-Jónsson and
Galatos-Tsinakis symmetry and transitivity theorems, logical matrices (`LogicalMatrix`), finitarity
of finite matrices via Tychonoff compactness (`LogicalMatrix.isFinitary_logic`), logic filters,
antitheorems, submatrices, language reducts, conservative matrix extensions, subreducts, and the
two-element classical Boolean benchmark matrix `boolClassicalMatrix`.

## Main declarations

- `FirstOrder.Language.VarSententialLogic`, `VarSententialLogic.Entails`,
`VarSententialLogic.EntailsSet`, `VarSententialLogic.Interderivable`,
`VarSententialLogic.IsTheorem`, `VarSententialLogic.IsNontrivial`, `VarSententialLogic.IsFinitary`:
structural consequence relations, complete lattice, and finitarity.
- `FirstOrder.Language.substSingle`, `FirstOrder.Language.substSingleSet`,
  `FirstOrder.Language.substPair`, `FirstOrder.Language.substPairSet`,
  `VarSententialLogic.HasDDTWith`, `VarSententialLogic.HasDDT`,
  `VarSententialLogic.HasFiniteDDT`: formula substitutions, the Deduction-Detachment Theorem,
  detachment, and reflexive theoremhood.
- `VarSententialLogic.DeductivelyEquivWith`, `VarSententialLogic.IsDeductivelyEquiv`,
  `DeductivelyEquivWith.entailsSet_rho_tau`, `DeductivelyEquivWith.symm`,
  `DeductivelyEquivWith.trans`: deductive equivalence and its reflexivity, symmetry, transitivity.
- `FirstOrder.Language.LogicalMatrix`, `LogicalMatrix.Entails`, `LogicalMatrix.logic`,
  `LogicalMatrix.isFinitary_logic`, `LogicalMatrix.IsModelOf`, `LogicalMatrix.IsCharacteristicFor`,
  `VarSententialLogic.IsLogicFilter`, `VarSententialLogic.IsAntitheoremAt`: matrix consequence,
  homomorphism characterization, finitarity of finite matrices, logic filters, and antitheorems.
- `LogicalMatrix.IsSubmatrix`, `LogicalMatrix.reduct`, `LogicalMatrix.entails_reduct_iff`,
  `FirstOrder.Language.IsSubreduct`, `LogicalMatrix.IsMatrixSubreduct`: submatrices, language-map
  reducts, conservative matrix extensions, and algebraic/matrix subreducts.
- `FirstOrder.Language.ClassicalPropFunc`, `FirstOrder.Language.classicalPropLang`,
  `FirstOrder.Language.boolClassicalMatrix`: classical propositional language `⟨∧, ∨, ¬⟩` and
  two-element Boolean matrix `⟨Bool, {true}⟩`.

## References

* Blok, W. J. & Pigozzi, D. (1989), Algebraizable Logics, Memoirs of the AMS 396 — missing
  bibliographic citation for Blok-Pigozzi algebraizability and defining equation/equivalence
  formula transformers.
* Blok, W. J. & Jónsson, B. (2006), Equivalence of consequence operations, Studia Logica
  83(1-3), 91-110 — missing bibliographic citation for cross-language deductive equivalence
  (DeductivelyEquivWith)
* Czelakowski, J. (2001), Protoalgebraic Logics, Trends in Logic 10, Kluwer — missing
  bibliographic citation for Czelakowski's finite-matrix theorem and deduction-detachment
  theory.
* Massimiliano Carrara, Michele Pra Baldi, *The external version of a subclassical logic*,
  arXiv:2502.08257 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v uV uV' u' v' u'' v'' w w₁ w₂ w₃

open FirstOrder

namespace FirstOrder.Language

/-! ### Structural Sentential Consequence Relations (`VarSententialLogic`) -/

/-- A structural sentential logic over `L` and `Var`, given by a set `rules` of valid pairs
`(Γ, φ)` closed under reflexivity, monotonicity, cut, and uniform term substitution. -/
@[ext]
structure VarSententialLogic (L : Language.{u, v}) (Var : Type uV) : Type (max u uV) where
  /-- The underlying consequence relation as a set of pairs `(Γ, φ)`. -/
  rules : Set (Set (L.Term Var) × L.Term Var)
  /-- Reflexivity: every formula belonging to `Γ` is entailed by `Γ`. -/
  refl' : ∀ {Γ : Set (L.Term Var)} {φ : L.Term Var}, φ ∈ Γ → (Γ, φ) ∈ rules
  /-- Monotonicity: enlarging the premise set preserves consequence. -/
  mono' : ∀ {Γ Δ : Set (L.Term Var)} {φ : L.Term Var}, Γ ⊆ Δ → (Γ, φ) ∈ rules → (Δ, φ) ∈ rules
  /-- Cut (transitivity): if `Γ` entails all of `Δ` and `Δ` entails `φ`, then `Γ` entails `φ`. -/
  cut' : ∀ {Γ Δ : Set (L.Term Var)} {φ : L.Term Var},
    (∀ ψ ∈ Δ, (Γ, ψ) ∈ rules) → (Δ, φ) ∈ rules → (Γ, φ) ∈ rules
  /-- Structurality: consequence is preserved under substitution `s : Var → L.Term Var`. -/
  subst' : ∀ (s : Var → L.Term Var) {Γ : Set (L.Term Var)} {φ : L.Term Var},
    (Γ, φ) ∈ rules → ((fun ψ ↦ ψ.subst s) '' Γ, φ.subst s) ∈ rules

namespace VarSententialLogic

section Consequence

variable {L : Language.{u, v}} {Var : Type uV} {Λ : L.VarSententialLogic Var}
  {Γ Δ Ε Φ Ψ : Set (L.Term Var)} {φ ψ χ : L.Term Var}

/-- Consequence `Γ ⊢_Λ φ` in a sentential logic `Λ`, meaning `(Γ, φ) ∈ Λ.rules`. -/
def Entails (Λ : L.VarSententialLogic Var) (Γ : Set (L.Term Var)) (φ : L.Term Var) : Prop :=
  (Γ, φ) ∈ Λ.rules

/-- Definitional equality for `VarSententialLogic.Entails`. -/
theorem entails_def (Λ : L.VarSententialLogic Var) (Γ : Set (L.Term Var)) (φ : L.Term Var) :
    Λ.Entails Γ φ = ((Γ, φ) ∈ Λ.rules) := rfl

@[simp, grind =] theorem mem_rules_iff : (Γ, φ) ∈ Λ.rules ↔ Λ.Entails Γ φ := Iff.rfl

/-- Two sentential logics are equal whenever they have the same `Entails` relation. -/
theorem ext_entails {Λ₁ Λ₂ : L.VarSententialLogic Var}
    (h : ∀ (Γ : Set (L.Term Var)) (φ : L.Term Var), Λ₁.Entails Γ φ ↔ Λ₂.Entails Γ φ) :
    Λ₁ = Λ₂ := VarSententialLogic.ext <| Set.ext fun ⟨Γ, φ⟩ ↦ h Γ φ

/-- Reflexivity of consequence: `φ ∈ Γ` implies `Λ.Entails Γ φ`. -/
theorem mem_entails (Λ : L.VarSententialLogic Var) (h : φ ∈ Γ) : Λ.Entails Γ φ := Λ.refl' h

@[simp, grind ←] theorem entails_insert_self (Λ : L.VarSententialLogic Var) (Γ : Set (L.Term Var))
    (φ : L.Term Var) : Λ.Entails (insert φ Γ) φ := Λ.mem_entails (Set.mem_insert φ Γ)

@[simp, grind ←] theorem entails_singleton_self (Λ : L.VarSententialLogic Var) (φ : L.Term Var) :
    Λ.Entails {φ} φ := Λ.mem_entails (Set.mem_singleton φ)

/-- Monotonicity of consequence: if `Γ ⊆ Δ` and `Λ.Entails Γ φ`, then `Λ.Entails Δ φ`. -/
theorem entails_mono (hΓΔ : Γ ⊆ Δ) (h : Λ.Entails Γ φ) : Λ.Entails Δ φ := Λ.mono' hΓΔ h

/-- Set-to-set consequence `Γ ⊢_Λ Φ`, asserting `Λ.Entails Γ φ` for every `φ ∈ Φ`. -/
def EntailsSet (Λ : L.VarSententialLogic Var) (Γ Φ : Set (L.Term Var)) : Prop :=
  ∀ φ ∈ Φ, Λ.Entails Γ φ

/-- Definitional equality for `VarSententialLogic.EntailsSet`. -/
theorem entailsSet_def (Λ : L.VarSententialLogic Var) (Γ Φ : Set (L.Term Var)) :
    Λ.EntailsSet Γ Φ = ∀ φ ∈ Φ, Λ.Entails Γ φ := rfl

@[simp, grind =] theorem entailsSet_iff : Λ.EntailsSet Γ Φ ↔ ∀ φ ∈ Φ, Λ.Entails Γ φ := Iff.rfl

/-- Set entailment of `{φ}` reduces to `Λ.Entails Γ φ`. -/
theorem entailsSet_singleton : Λ.EntailsSet Γ {φ} ↔ Λ.Entails Γ φ := by simp

/-- Every premise set `Γ` vacuously entails `∅`. -/
theorem entailsSet_empty (Λ : L.VarSententialLogic Var) (Γ : Set (L.Term Var)) :
    Λ.EntailsSet Γ ∅ := fun _ h ↦ False.elim h

/-- Set entailment of `insert φ Φ` splits into `Λ.Entails Γ φ ∧ Λ.EntailsSet Γ Φ`. -/
theorem entailsSet_insert : Λ.EntailsSet Γ (insert φ Φ) ↔ Λ.Entails Γ φ ∧ Λ.EntailsSet Γ Φ := by
  simp

/-- Set entailment of `Φ ∪ Ψ` splits into `Λ.EntailsSet Γ Φ ∧ Λ.EntailsSet Γ Ψ`. -/
theorem entailsSet_union : Λ.EntailsSet Γ (Φ ∪ Ψ) ↔ Λ.EntailsSet Γ Φ ∧ Λ.EntailsSet Γ Ψ := by
  simp [or_imp, forall_and]

/-- Set entailment of `⋃ i, Φ i` holds iff it holds for every index `i`. -/
theorem entailsSet_iUnion {ι : Sort*} {Φ : ι → Set (L.Term Var)} :
    Λ.EntailsSet Γ (⋃ i, Φ i) ↔ ∀ i, Λ.EntailsSet Γ (Φ i) := by
  simp only [entailsSet_iff, Set.mem_iUnion]
  exact ⟨fun h i φ hφ ↦ h φ ⟨i, hφ⟩, fun h φ ⟨i, hφ⟩ ↦ h i φ hφ⟩

/-- Set entailment of `⋃ x ∈ S, Φ x` holds iff it holds for every `x ∈ S`. -/
theorem entailsSet_biUnion {α : Type*} {S : Set α} {Φ : α → Set (L.Term Var)} :
    Λ.EntailsSet Γ (⋃ x ∈ S, Φ x) ↔ ∀ x ∈ S, Λ.EntailsSet Γ (Φ x) := by
  simp only [entailsSet_iff, Set.mem_iUnion, exists_prop]
  exact ⟨fun h x hx φ hφ ↦ h φ ⟨x, hx, hφ⟩, fun h φ ⟨x, hx, hφ⟩ ↦ h x hx φ hφ⟩

/-- Reflexivity of set-to-set entailment: `Λ.EntailsSet Γ Γ`. -/
theorem entailsSet_self (Λ : L.VarSententialLogic Var) (Γ : Set (L.Term Var)) :
    Λ.EntailsSet Γ Γ := fun _ hφ ↦ Λ.mem_entails hφ

/-- Cut (transitivity): `Λ.EntailsSet Γ Δ` and `Λ.Entails Δ φ` yield `Λ.Entails Γ φ`. -/
theorem entails_trans (hΓΔ : Λ.EntailsSet Γ Δ) (hΔφ : Λ.Entails Δ φ) : Λ.Entails Γ φ :=
  Λ.cut' hΓΔ hΔφ

/-- Transitivity of set-to-set consequence. -/
theorem entailsSet_trans (hΓΔ : Λ.EntailsSet Γ Δ) (hΔΕ : Λ.EntailsSet Δ Ε) : Λ.EntailsSet Γ Ε :=
  fun _ hφ ↦ Λ.entails_trans hΓΔ (hΔΕ _ hφ)

/-- Singleton cut: if `Λ.Entails Γ ψ` and `Λ.Entails (insert ψ Γ) φ`, then `Λ.Entails Γ φ`. -/
theorem entails_cut_singleton (hψ : Λ.Entails Γ ψ) (hφ : Λ.Entails (insert ψ Γ) φ) :
    Λ.Entails Γ φ := Λ.entails_trans (entailsSet_insert.mpr ⟨hψ, Λ.entailsSet_self Γ⟩) hφ

/-- Uniform substitution invariance of `Entails` along `s : Var → L.Term Var`. -/
theorem entails_subst (s : Var → L.Term Var) (h : Λ.Entails Γ φ) :
    Λ.Entails ((fun ψ ↦ ψ.subst s) '' Γ) (φ.subst s) := Λ.subst' s h

/-- Endomorphism invariance of `Entails` along any `σ : L.Term Var →[L] L.Term Var`. -/
theorem entails_subst_hom (σ : L.Term Var →[L] L.Term Var) (h : Λ.Entails Γ φ) :
    Λ.Entails (σ '' Γ) (σ φ) := by
  have hσ : σ = Term.substHom ((σ : L.Term Var → L.Term Var) ∘ Term.var) := by
    rw [Term.substHom_eq_evalHom, Term.evalHom_comp_var_self]
  have hfun : (σ : L.Term Var → L.Term Var) =
      fun ψ ↦ ψ.subst ((σ : L.Term Var → L.Term Var) ∘ Term.var) :=
    funext fun ψ ↦ (DFunLike.congr_fun hσ ψ).trans (Term.substHom_apply _ ψ)
  rw [hfun]; exact Λ.entails_subst _ h

/-- Mutual single-formula interderivability `φ ⊣⊢_Λ ψ` in a sentential logic `Λ`. -/
def Interderivable (Λ : L.VarSententialLogic Var) (φ ψ : L.Term Var) : Prop :=
  Λ.Entails {φ} ψ ∧ Λ.Entails {ψ} φ

/-- Definitional equality for `VarSententialLogic.Interderivable`. -/
theorem interderivable_def (Λ : L.VarSententialLogic Var) (φ ψ : L.Term Var) :
    Λ.Interderivable φ ψ = (Λ.Entails {φ} ψ ∧ Λ.Entails {ψ} φ) := rfl

@[grind =] theorem interderivable_iff : Λ.Interderivable φ ψ ↔ Λ.Entails {φ} ψ ∧ Λ.Entails {ψ} φ :=
  Iff.rfl

/-- Interderivability is reflexive. -/
@[refl] theorem Interderivable.refl (Λ : L.VarSententialLogic Var) (φ : L.Term Var) :
    Λ.Interderivable φ φ := ⟨Λ.entails_singleton_self φ, Λ.entails_singleton_self φ⟩

@[simp] theorem interderivable_self (Λ : L.VarSententialLogic Var) (φ : L.Term Var) :
    Λ.Interderivable φ φ := Interderivable.refl Λ φ

/-- Interderivability is symmetric. -/
@[symm] theorem Interderivable.symm (h : Λ.Interderivable φ ψ) : Λ.Interderivable ψ φ := ⟨h.2, h.1⟩

/-- Interderivability is transitive. -/
theorem Interderivable.trans (h₁ : Λ.Interderivable φ ψ) (h₂ : Λ.Interderivable ψ χ) :
    Λ.Interderivable φ χ :=
  ⟨Λ.entails_trans (entailsSet_singleton.mpr h₁.1) h₂.1,
    Λ.entails_trans (entailsSet_singleton.mpr h₂.2) h₁.2⟩

/-- `Λ.Interderivable` is an equivalence relation on `L.Term Var`. -/
theorem Interderivable.equivalence (Λ : L.VarSententialLogic Var) : Equivalence Λ.Interderivable :=
  ⟨Interderivable.refl Λ, Interderivable.symm, Interderivable.trans⟩

/-- Interderivable conclusions are interchangeable in `Λ.Entails Γ ·`. -/
theorem Interderivable.entails_congr_right (h : Λ.Interderivable φ ψ) (Γ : Set (L.Term Var)) :
    Λ.Entails Γ φ ↔ Λ.Entails Γ ψ :=
  ⟨fun hφ ↦ Λ.entails_trans (entailsSet_singleton.mpr hφ) h.1,
    fun hψ ↦ Λ.entails_trans (entailsSet_singleton.mpr hψ) h.2⟩

/-- Interderivable premises are interchangeable inside `insert · Γ`. -/
theorem Interderivable.entails_congr_insert (h : Λ.Interderivable φ ψ) (Γ : Set (L.Term Var))
    (χ : L.Term Var) : Λ.Entails (insert φ Γ) χ ↔ Λ.Entails (insert ψ Γ) χ :=
  ⟨fun hχ ↦ Λ.entails_cut_singleton
      (Λ.entails_mono (Set.singleton_subset_iff.mpr (Set.mem_insert ψ Γ)) h.2)
      (Λ.entails_mono (Set.insert_subset_insert (Set.subset_insert ψ Γ)) hχ),
    fun hχ ↦ Λ.entails_cut_singleton
      (Λ.entails_mono (Set.singleton_subset_iff.mpr (Set.mem_insert φ Γ)) h.1)
      (Λ.entails_mono (Set.insert_subset_insert (Set.subset_insert φ Γ)) hχ)⟩

/-- Interderivability is preserved under any endomorphism `σ : L.Term Var →[L] L.Term Var`. -/
theorem Interderivable.subst_hom (h : Λ.Interderivable φ ψ) (σ : L.Term Var →[L] L.Term Var) :
    Λ.Interderivable (σ φ) (σ ψ) :=
  ⟨by simpa using Λ.entails_subst_hom σ h.1, by simpa using Λ.entails_subst_hom σ h.2⟩

/-- A formula `φ` is a theorem of `Λ` (`⊢_Λ φ`) when `Λ.Entails ∅ φ`. -/
def IsTheorem (Λ : L.VarSententialLogic Var) (φ : L.Term Var) : Prop := Λ.Entails ∅ φ

/-- Definitional equality for `VarSententialLogic.IsTheorem`. -/
theorem isTheorem_def (Λ : L.VarSententialLogic Var) (φ : L.Term Var) :
    Λ.IsTheorem φ = Λ.Entails ∅ φ := rfl

@[simp, grind =] theorem isTheorem_iff : Λ.IsTheorem φ ↔ Λ.Entails ∅ φ := Iff.rfl

/-- Every theorem of `Λ` is entailed by any premise set `Γ`. -/
theorem IsTheorem.entails (h : Λ.IsTheorem φ) (Γ : Set (L.Term Var)) : Λ.Entails Γ φ :=
  Λ.entails_mono (Set.empty_subset Γ) h

/-- Theorems of `Λ` are closed under any endomorphism `σ : L.Term Var →[L] L.Term Var`. -/
theorem IsTheorem.subst_hom (h : Λ.IsTheorem φ) (σ : L.Term Var →[L] L.Term Var) :
    Λ.IsTheorem (σ φ) := by simpa using Λ.entails_subst_hom σ h

/-- A sentential logic `Λ` is nontrivial when some pair `(Γ, φ)` is not entailed. -/
def IsNontrivial (Λ : L.VarSententialLogic Var) : Prop :=
  ∃ (Γ : Set (L.Term Var)) (φ : L.Term Var), ¬ Λ.Entails Γ φ

/-- Definitional equality for `VarSententialLogic.IsNontrivial`. -/
theorem isNontrivial_def (Λ : L.VarSententialLogic Var) :
    Λ.IsNontrivial = ∃ (Γ : Set (L.Term Var)) (φ : L.Term Var), ¬ Λ.Entails Γ φ := rfl

@[grind =] theorem isNontrivial_iff :
    Λ.IsNontrivial ↔ ∃ (Γ : Set (L.Term Var)) (φ : L.Term Var), ¬ Λ.Entails Γ φ := Iff.rfl

/-- Partial order on `L.VarSententialLogic Var` given by inclusion of consequence relations. -/
instance instPartialOrder : PartialOrder (L.VarSententialLogic Var) :=
  PartialOrder.lift rules fun _ _ ↦ VarSententialLogic.ext

/-- `Λ₁ ≤ Λ₂` holds iff every entailment of `Λ₁` holds in `Λ₂`. -/
theorem le_iff_entails {Λ₁ Λ₂ : L.VarSententialLogic Var} :
    Λ₁ ≤ Λ₂ ↔ ∀ (Γ : Set (L.Term Var)) (φ : L.Term Var), Λ₁.Entails Γ φ → Λ₂.Entails Γ φ :=
  ⟨fun h _ _ hΓφ ↦ h hΓφ, fun h ⟨Γ, φ⟩ hΓφ ↦ h Γ φ hΓφ⟩

/-- Arbitrary infimum `sInf` on `L.VarSententialLogic Var` given by intersection of rules. -/
instance instInfSet : InfSet (L.VarSententialLogic Var) where
  sInf S :=
    { rules := ⋂ Λ ∈ S, Λ.rules
      refl' := fun hφ ↦ Set.mem_iInter₂.mpr fun Λ _ ↦ Λ.refl' hφ
      mono' := fun hΓΔ h ↦ Set.mem_iInter₂.mpr fun Λ hΛ ↦ Λ.mono' hΓΔ (Set.mem_iInter₂.mp h Λ hΛ)
      cut' := fun hΔ hφ ↦ Set.mem_iInter₂.mpr fun Λ hΛ ↦
        Λ.cut' (fun ψ hψ ↦ Set.mem_iInter₂.mp (hΔ ψ hψ) Λ hΛ) (Set.mem_iInter₂.mp hφ Λ hΛ)
      subst' := fun s {_} {_} h ↦
        Set.mem_iInter₂.mpr fun Λ hΛ ↦ Λ.subst' s (Set.mem_iInter₂.mp h Λ hΛ) }

/-- Complete lattice on `L.VarSententialLogic Var`
(`⊤` trivial, `⊥` identity, `sInf` intersection). -/
instance instCompleteLattice : CompleteLattice (L.VarSententialLogic Var) :=
  { completeLatticeOfInf (L.VarSententialLogic Var) fun _ ↦
      ⟨fun _ hΛ _ hp ↦ Set.mem_iInter₂.mp hp _ hΛ,
        fun _ hB _ hp ↦ Set.mem_iInter₂.mpr fun _ hΛ ↦ hB hΛ hp⟩ with
    top := ⟨Set.univ, fun _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
      fun _ {_} {_} _ ↦ trivial⟩
    le_top := fun _ _ _ ↦ trivial
    bot := ⟨{p | p.2 ∈ p.1}, fun h ↦ h, fun hΓΔ h ↦ hΓΔ h, fun hΔ hφ ↦ hΔ _ hφ,
      fun _ {_} {_} h ↦ Set.mem_image_of_mem _ h⟩
    bot_le := fun Λ _ h ↦ Λ.refl' h
    inf := fun Λ₁ Λ₂ ↦
      { rules := Λ₁.rules ∩ Λ₂.rules
        refl' := fun h ↦ ⟨Λ₁.refl' h, Λ₂.refl' h⟩
        mono' := fun hΓΔ h ↦ ⟨Λ₁.mono' hΓΔ h.1, Λ₂.mono' hΓΔ h.2⟩
        cut' := fun hΔ hφ ↦
          ⟨Λ₁.cut' (fun ψ hψ ↦ (hΔ ψ hψ).1) hφ.1, Λ₂.cut' (fun ψ hψ ↦ (hΔ ψ hψ).2) hφ.2⟩
        subst' := fun s {_} {_} h ↦ ⟨Λ₁.subst' s h.1, Λ₂.subst' s h.2⟩ }
    inf_le_left := fun _ _ _ h ↦ h.1
    inf_le_right := fun _ _ _ h ↦ h.2
    le_inf := fun _ _ _ h₁ h₂ _ h ↦ ⟨h₁ h, h₂ h⟩ }

@[simp] theorem top_entails (Γ : Set (L.Term Var)) (φ : L.Term Var) :
    (⊤ : L.VarSententialLogic Var).Entails Γ φ := trivial

@[simp, grind =] theorem bot_entails : (⊥ : L.VarSententialLogic Var).Entails Γ φ ↔ φ ∈ Γ := Iff.rfl

@[simp, grind =] theorem inf_entails {Λ₁ Λ₂ : L.VarSententialLogic Var} :
    (Λ₁ ⊓ Λ₂).Entails Γ φ ↔ Λ₁.Entails Γ φ ∧ Λ₂.Entails Γ φ := Iff.rfl

@[simp, grind =] theorem sInf_entails {S : Set (L.VarSententialLogic Var)} :
    (sInf S).Entails Γ φ ↔ ∀ Λ ∈ S, Λ.Entails Γ φ := by
  change (Γ, φ) ∈ (⋂ Λ ∈ S, Λ.rules) ↔ _; simp

@[simp, grind =] theorem iInf_entails {ι : Sort*} {Λ : ι → L.VarSententialLogic Var} :
    (⨅ i, Λ i).Entails Γ φ ↔ ∀ i, (Λ i).Entails Γ φ := by rw [iInf, sInf_entails]; simp

/-- A sentential logic `Λ` is nontrivial if and only if `Λ ≠ ⊤`. -/
theorem isNontrivial_iff_ne_top : Λ.IsNontrivial ↔ Λ ≠ ⊤ := by
  rw [isNontrivial_iff, ne_eq, ← not_iff_not]; push Not
  exact ⟨fun h ↦ ext_entails fun Γ φ ↦ ⟨fun _ ↦ top_entails Γ φ, fun _ ↦ h Γ φ⟩,
    fun h Γ φ ↦ h ▸ top_entails Γ φ⟩

/-- A sentential logic `Λ` is *finitary* when every valid consequence is witnessed by a `Finset`. -/
def IsFinitary (Λ : L.VarSententialLogic Var) : Prop :=
  ∀ ⦃Γ : Set (L.Term Var)⦄ ⦃φ : L.Term Var⦄,
    Λ.Entails Γ φ → ∃ Δ : Finset (L.Term Var), (↑Δ : Set (L.Term Var)) ⊆ Γ ∧ Λ.Entails (↑Δ) φ

/-- Definitional equality for `VarSententialLogic.IsFinitary`. -/
theorem isFinitary_def (Λ : L.VarSententialLogic Var) :
    Λ.IsFinitary = ∀ ⦃Γ : Set (L.Term Var)⦄ ⦃φ : L.Term Var⦄,
      Λ.Entails Γ φ → ∃ Δ : Finset (L.Term Var), (↑Δ : Set (L.Term Var)) ⊆ Γ ∧ Λ.Entails (↑Δ) φ :=
  rfl

@[grind =] theorem isFinitary_iff :
    Λ.IsFinitary ↔ ∀ ⦃Γ : Set (L.Term Var)⦄ ⦃φ : L.Term Var⦄,
      Λ.Entails Γ φ → ∃ Δ : Finset (L.Term Var), (↑Δ : Set (L.Term Var)) ⊆ Γ ∧ Λ.Entails (↑Δ) φ :=
  Iff.rfl

/-- In a finitary logic, `Λ.Entails Γ φ` holds iff some finite `Δ ⊆ Γ` entails `φ`. -/
theorem IsFinitary.entails_iff_exists_finset (hΛ : Λ.IsFinitary) :
    Λ.Entails Γ φ ↔
      ∃ Δ : Finset (L.Term Var), (↑Δ : Set (L.Term Var)) ⊆ Γ ∧ Λ.Entails (↑Δ) φ :=
  ⟨fun h ↦ hΛ h, fun ⟨_, hΔΓ, hΔφ⟩ ↦ Λ.entails_mono hΔΓ hΔφ⟩

end Consequence

end VarSententialLogic

/-! ### Unary and Binary Formula Substitutions, DDT, and Deductive Equivalence -/

section FormulaSubstitutions

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {Var : Type uV} {Var' : Type uV'}

/-- Substitutes `φ : L.Term Var` into a unary template `t : L.Term (Fin 1)`. -/
def substSingle (t : L.Term (Fin 1)) (φ : L.Term Var) : L.Term Var := t.subst ![φ]

/-- Definitional equality for `substSingle`. -/
theorem substSingle_def (t : L.Term (Fin 1)) (φ : L.Term Var) : substSingle t φ = t.subst ![φ] :=
  rfl

/-- Substituting into `Term.var 0` recovers `φ`. -/
@[simp] theorem substSingle_var_zero (φ : L.Term Var) :
    substSingle (Term.var 0 : L.Term (Fin 1)) φ = φ := rfl

/-- Realization of `substSingle t φ` evaluates `t` at `![φ.realize v]`. -/
@[simp, grind =] theorem realize_substSingle {M : Type w} [L.Structure M] (t : L.Term (Fin 1))
    (φ : L.Term Var) (v : Var → M) :
    (substSingle t φ).realize v = t.realize ![φ.realize v] := by
  rw [substSingle_def, Term.realize_subst]; congr 1; funext i; rw [Fin.eq_zero i]; rfl

/-- `Term.subst` commutes with `substSingle`. -/
@[simp, grind =] theorem subst_substSingle (t : L.Term (Fin 1)) (φ : L.Term Var)
    (s : Var → L.Term Var') : (substSingle t φ).subst s = substSingle t (φ.subst s) := by
  rw [substSingle_def, substSingle_def, Term.subst_subst]
  congr 1; funext i; rw [Fin.eq_zero i]; rfl

/-- Term-algebra homomorphisms commute with `substSingle`. -/
@[simp] theorem hom_substSingle (σ : L.Term Var →[L] L.Term Var') (t : L.Term (Fin 1))
    (φ : L.Term Var) : σ (substSingle t φ) = substSingle t (σ φ) := by
  have hσ : σ = Term.substHom ((σ : L.Term Var → L.Term Var') ∘ Term.var) := by
    rw [Term.substHom_eq_evalHom, Term.evalHom_comp_var_self]
  have happ : ∀ u : L.Term Var, σ u = u.subst ((σ : L.Term Var → L.Term Var') ∘ Term.var) :=
    fun u ↦ (DFunLike.congr_fun hσ u).trans (Term.substHom_apply _ u)
  rw [happ, happ, subst_substSingle]

/-- Language-map term translation commutes with `substSingle`. -/
@[simp] theorem onTerm_substSingle (g : L' →ᴸ L) (t : L'.Term (Fin 1)) (φ : L'.Term Var) :
    g.onTerm (substSingle t φ) = substSingle (g.onTerm t) (g.onTerm φ) := by
  rw [substSingle_def, substSingle_def, LHom.onTerm_subst]
  congr 1; funext i; rw [Fin.eq_zero i]; rfl

/-- Evaluates a set `S` of unary formula templates at `φ : L.Term Var`. -/
def substSingleSet (S : Set (L.Term (Fin 1))) (φ : L.Term Var) : Set (L.Term Var) :=
  (fun t ↦ substSingle t φ) '' S

/-- Definitional equality for `substSingleSet`. -/
theorem substSingleSet_def (S : Set (L.Term (Fin 1))) (φ : L.Term Var) :
    substSingleSet S φ = (fun t ↦ substSingle t φ) '' S := rfl

@[simp, grind =] theorem mem_substSingleSet {S : Set (L.Term (Fin 1))} {φ χ : L.Term Var} :
    χ ∈ substSingleSet S φ ↔ ∃ t ∈ S, substSingle t φ = χ := Iff.rfl

/-- Substitutes `φ, ψ : L.Term Var` into a binary template `t : L.Term (Fin 2)`. -/
def substPair (t : L.Term (Fin 2)) (φ ψ : L.Term Var) : L.Term Var := t.subst ![φ, ψ]

/-- Definitional equality for `substPair`. -/
theorem substPair_def (t : L.Term (Fin 2)) (φ ψ : L.Term Var) :
    substPair t φ ψ = t.subst ![φ, ψ] := rfl

/-- Substituting `(φ, ψ)` into `Term.var 0` yields `φ`. -/
@[simp] theorem substPair_var_zero (φ ψ : L.Term Var) :
    substPair (Term.var 0 : L.Term (Fin 2)) φ ψ = φ := rfl

/-- Substituting `(φ, ψ)` into `Term.var 1` yields `ψ`. -/
@[simp] theorem substPair_var_one (φ ψ : L.Term Var) :
    substPair (Term.var 1 : L.Term (Fin 2)) φ ψ = ψ := rfl

/-- Realization of `substPair t φ ψ` evaluates `t` at `![φ.realize v, ψ.realize v]`. -/
@[simp, grind =] theorem realize_substPair {M : Type w} [L.Structure M] (t : L.Term (Fin 2))
    (φ ψ : L.Term Var) (v : Var → M) :
    (substPair t φ ψ).realize v = t.realize ![φ.realize v, ψ.realize v] := by
  rw [substPair_def, Term.realize_subst]
  congr 1; funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

/-- `Term.subst` commutes with `substPair`. -/
@[simp, grind =] theorem subst_substPair (t : L.Term (Fin 2)) (φ ψ : L.Term Var)
    (s : Var → L.Term Var') :
    (substPair t φ ψ).subst s = substPair t (φ.subst s) (ψ.subst s) := by
  rw [substPair_def, substPair_def, Term.subst_subst]
  congr 1; funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

/-- Term-algebra homomorphisms commute with `substPair`. -/
@[simp] theorem hom_substPair (σ : L.Term Var →[L] L.Term Var') (t : L.Term (Fin 2))
    (φ ψ : L.Term Var) : σ (substPair t φ ψ) = substPair t (σ φ) (σ ψ) := by
  have hσ : σ = Term.substHom ((σ : L.Term Var → L.Term Var') ∘ Term.var) := by
    rw [Term.substHom_eq_evalHom, Term.evalHom_comp_var_self]
  have happ : ∀ u : L.Term Var, σ u = u.subst ((σ : L.Term Var → L.Term Var') ∘ Term.var) :=
    fun u ↦ (DFunLike.congr_fun hσ u).trans (Term.substHom_apply _ u)
  rw [happ, happ, happ, subst_substPair]

/-- Language-map term translation commutes with `substPair`. -/
@[simp] theorem onTerm_substPair (g : L' →ᴸ L) (t : L'.Term (Fin 2)) (φ ψ : L'.Term Var) :
    g.onTerm (substPair t φ ψ) = substPair (g.onTerm t) (g.onTerm φ) (g.onTerm ψ) := by
  rw [substPair_def, substPair_def, LHom.onTerm_subst]
  congr 1; funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

/-- Evaluates a set `I` of binary formula templates at `(φ, ψ)`. -/
def substPairSet (I : Set (L.Term (Fin 2))) (φ ψ : L.Term Var) : Set (L.Term Var) :=
  (fun t ↦ substPair t φ ψ) '' I

/-- Definitional equality for `substPairSet`. -/
theorem substPairSet_def (I : Set (L.Term (Fin 2))) (φ ψ : L.Term Var) :
    substPairSet I φ ψ = (fun t ↦ substPair t φ ψ) '' I := rfl

@[simp, grind =] theorem mem_substPairSet {I : Set (L.Term (Fin 2))} {φ ψ χ : L.Term Var} :
    χ ∈ substPairSet I φ ψ ↔ ∃ t ∈ I, substPair t φ ψ = χ := Iff.rfl

/-- `substPairSet` on a singleton `{t}` produces `{substPair t φ ψ}`. -/
@[simp] theorem substPairSet_singleton (t : L.Term (Fin 2)) (φ ψ : L.Term Var) :
    substPairSet {t} φ ψ = {substPair t φ ψ} := by simp [substPairSet_def]

/-- Uniform term substitution commutes with `substPairSet`. -/
@[simp] theorem image_subst_substPairSet (I : Set (L.Term (Fin 2))) (φ ψ : L.Term Var)
    (s : Var → L.Term Var') :
    (fun χ ↦ χ.subst s) '' substPairSet I φ ψ = substPairSet I (φ.subst s) (ψ.subst s) := by
  ext; simp

end FormulaSubstitutions

namespace VarSententialLogic

section DDT

variable {L : Language.{u, v}} {Var : Type uV} {Λ : L.VarSententialLogic Var}

/-- `Λ` satisfies the Deduction-Detachment Theorem (DDT) with respect to `I` when
`Γ, φ ⊢_Λ ψ ↔ Γ ⊢_Λ I(φ, ψ)` for all `Γ, φ, ψ`. -/
def HasDDTWith (Λ : L.VarSententialLogic Var) (I : Set (L.Term (Fin 2))) : Prop :=
  ∀ (Γ : Set (L.Term Var)) (φ ψ : L.Term Var),
    Λ.Entails (insert φ Γ) ψ ↔ Λ.EntailsSet Γ (substPairSet I φ ψ)

/-- Definitional equality for `VarSententialLogic.HasDDTWith`. -/
theorem hasDDTWith_def (Λ : L.VarSententialLogic Var) (I : Set (L.Term (Fin 2))) :
    Λ.HasDDTWith I = ∀ (Γ : Set (L.Term Var)) (φ ψ : L.Term Var),
      Λ.Entails (insert φ Γ) ψ ↔ Λ.EntailsSet Γ (substPairSet I φ ψ) := rfl

@[grind =] theorem hasDDTWith_iff {I : Set (L.Term (Fin 2))} :
    Λ.HasDDTWith I ↔ ∀ (Γ : Set (L.Term Var)) (φ ψ : L.Term Var),
      Λ.Entails (insert φ Γ) ψ ↔ Λ.EntailsSet Γ (substPairSet I φ ψ) := Iff.rfl

/-- `Λ` has the Deduction-Detachment Theorem when `Λ.HasDDTWith I` holds for some set `I`. -/
def HasDDT (Λ : L.VarSententialLogic Var) : Prop := ∃ I : Set (L.Term (Fin 2)), Λ.HasDDTWith I

/-- Definitional equality for `VarSententialLogic.HasDDT`. -/
theorem hasDDT_def (Λ : L.VarSententialLogic Var) :
    Λ.HasDDT = ∃ I : Set (L.Term (Fin 2)), Λ.HasDDTWith I := rfl

@[grind =] theorem hasDDT_iff : Λ.HasDDT ↔ ∃ I : Set (L.Term (Fin 2)), Λ.HasDDTWith I := Iff.rfl

/-- `Λ` has a finite Deduction-Detachment Theorem when `Λ.HasDDTWith ↑I` holds for a `Finset`. -/
def HasFiniteDDT (Λ : L.VarSententialLogic Var) : Prop :=
  ∃ I : Finset (L.Term (Fin 2)), Λ.HasDDTWith (↑I : Set (L.Term (Fin 2)))

/-- Definitional equality for `VarSententialLogic.HasFiniteDDT`. -/
theorem hasFiniteDDT_def (Λ : L.VarSententialLogic Var) :
    Λ.HasFiniteDDT = ∃ I : Finset (L.Term (Fin 2)), Λ.HasDDTWith (↑I : Set (L.Term (Fin 2))) :=
  rfl

@[grind =] theorem hasFiniteDDT_iff :
    Λ.HasFiniteDDT ↔ ∃ I : Finset (L.Term (Fin 2)), Λ.HasDDTWith (↑I : Set (L.Term (Fin 2))) :=
  Iff.rfl

/-- Every logic with a finite DDT satisfies `HasDDT`. -/
theorem HasFiniteDDT.hasDDT (h : Λ.HasFiniteDDT) : Λ.HasDDT := let ⟨I, hI⟩ := h; ⟨↑I, hI⟩

/-- Detachment (generalized modus ponens) for a DDT set `I`: `I(φ, ψ), φ ⊢_Λ ψ`. -/
theorem entails_detachment_of_hasDDTWith {I : Set (L.Term (Fin 2))} (h : Λ.HasDDTWith I)
    (φ ψ : L.Term Var) : Λ.Entails (insert φ (substPairSet I φ ψ)) ψ :=
  (h (substPairSet I φ ψ) φ ψ).mpr (Λ.entailsSet_self _)

/-- Reflexive theoremhood for a DDT set `I`: `t(φ, φ)` is a theorem of `Λ` for every `t ∈ I`. -/
theorem isTheorem_self_of_hasDDTWith {I : Set (L.Term (Fin 2))} (h : Λ.HasDDTWith I)
    (φ : L.Term Var) : ∀ t ∈ I, Λ.IsTheorem (substPair t φ φ) := fun t ht ↦
  (h ∅ φ φ).mp (Λ.entails_insert_self ∅ φ) (substPair t φ φ) ⟨t, ht, rfl⟩

end DDT

section DeductiveEquivalence

variable {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}} {L₃ : Language.{u'', v''}}
  {Var : Type uV} {Λ₁ : L₁.VarSententialLogic Var} {Λ₂ : L₂.VarSententialLogic Var}
  {Λ₃ : L₃.VarSententialLogic Var}

/-- Explicit deductive equivalence between `Λ₁` and `Λ₂` via set-valued transformers `τ` and `ρ`:
`Γ ⊢_{Λ₁} φ ↔ τ(Γ) ⊢_{Λ₂} τ(φ)` and `{ψ} ⊣⊢_{Λ₂} τ(ρ(ψ))` for every `ψ`. -/
def DeductivelyEquivWith (Λ₁ : L₁.VarSententialLogic Var) (Λ₂ : L₂.VarSententialLogic Var)
    (τ : L₁.Term Var → Set (L₂.Term Var)) (ρ : L₂.Term Var → Set (L₁.Term Var)) : Prop :=
  (∀ (Γ : Set (L₁.Term Var)) (φ : L₁.Term Var),
      Λ₁.Entails Γ φ ↔ Λ₂.EntailsSet (⋃ γ ∈ Γ, τ γ) (τ φ)) ∧
    ∀ ψ : L₂.Term Var,
      Λ₂.EntailsSet {ψ} (⋃ χ ∈ ρ ψ, τ χ) ∧ Λ₂.EntailsSet (⋃ χ ∈ ρ ψ, τ χ) {ψ}

/-- Definitional equality for `VarSententialLogic.DeductivelyEquivWith`. -/
theorem deductivelyEquivWith_def (Λ₁ : L₁.VarSententialLogic Var) (Λ₂ : L₂.VarSententialLogic Var)
    (τ : L₁.Term Var → Set (L₂.Term Var)) (ρ : L₂.Term Var → Set (L₁.Term Var)) :
    DeductivelyEquivWith Λ₁ Λ₂ τ ρ =
      ((∀ (Γ : Set (L₁.Term Var)) (φ : L₁.Term Var),
          Λ₁.Entails Γ φ ↔ Λ₂.EntailsSet (⋃ γ ∈ Γ, τ γ) (τ φ)) ∧
        ∀ ψ : L₂.Term Var,
          Λ₂.EntailsSet {ψ} (⋃ χ ∈ ρ ψ, τ χ) ∧ Λ₂.EntailsSet (⋃ χ ∈ ρ ψ, τ χ) {ψ}) := rfl

@[grind =] theorem deductivelyEquivWith_iff {τ : L₁.Term Var → Set (L₂.Term Var)}
    {ρ : L₂.Term Var → Set (L₁.Term Var)} :
    DeductivelyEquivWith Λ₁ Λ₂ τ ρ ↔
      (∀ (Γ : Set (L₁.Term Var)) (φ : L₁.Term Var),
          Λ₁.Entails Γ φ ↔ Λ₂.EntailsSet (⋃ γ ∈ Γ, τ γ) (τ φ)) ∧
        ∀ ψ : L₂.Term Var,
          Λ₂.EntailsSet {ψ} (⋃ χ ∈ ρ ψ, τ χ) ∧ Λ₂.EntailsSet (⋃ χ ∈ ρ ψ, τ χ) {ψ} := Iff.rfl

/-- Two sentential logics `Λ₁` and `Λ₂` are deductively equivalent when some `τ, ρ` witness it. -/
def IsDeductivelyEquiv (Λ₁ : L₁.VarSententialLogic Var) (Λ₂ : L₂.VarSententialLogic Var) : Prop :=
  ∃ τ ρ, DeductivelyEquivWith Λ₁ Λ₂ τ ρ

/-- Definitional equality for `VarSententialLogic.IsDeductivelyEquiv`. -/
theorem isDeductivelyEquiv_def (Λ₁ : L₁.VarSententialLogic Var) (Λ₂ : L₂.VarSententialLogic Var) :
    IsDeductivelyEquiv Λ₁ Λ₂ = ∃ τ ρ, DeductivelyEquivWith Λ₁ Λ₂ τ ρ := rfl

@[grind =] theorem isDeductivelyEquiv_iff :
    IsDeductivelyEquiv Λ₁ Λ₂ ↔ ∃ τ ρ, DeductivelyEquivWith Λ₁ Λ₂ τ ρ := Iff.rfl

/-- Dual round-trip interderivability `{φ} ⊣⊢_{Λ₁} ρ(τ(φ))` from `DeductivelyEquivWith`. -/
theorem DeductivelyEquivWith.entailsSet_rho_tau {τ : L₁.Term Var → Set (L₂.Term Var)}
    {ρ : L₂.Term Var → Set (L₁.Term Var)} (h : DeductivelyEquivWith Λ₁ Λ₂ τ ρ)
    (φ : L₁.Term Var) :
    Λ₁.EntailsSet {φ} (⋃ ψ ∈ τ φ, ρ ψ) ∧ Λ₁.EntailsSet (⋃ ψ ∈ τ φ, ρ ψ) {φ} := by
  rcases h with ⟨hEq1, hEq2⟩; refine ⟨?_, ?_⟩
  · rw [entailsSet_biUnion]; intro ψ hψ χ hχ; rw [hEq1, Set.biUnion_singleton]
    exact Λ₂.entailsSet_trans (entailsSet_singleton.mpr (Λ₂.mem_entails hψ))
      fun ξ hξ ↦ (hEq2 ψ).1 ξ (Set.mem_biUnion hχ hξ)
  · rw [entailsSet_singleton, hEq1]; intro ψ hψ
    exact Λ₂.entails_mono (fun ξ hξ ↦ let ⟨_, hχ, hξτ⟩ := Set.mem_iUnion₂.mp hξ
      Set.mem_biUnion (Set.mem_biUnion hψ hχ) hξτ) (entailsSet_singleton.mp (hEq2 ψ).2)

/-- Symmetry of `DeductivelyEquivWith`: `(ρ, τ)` witnesses equivalence from `Λ₂` to `Λ₁`. -/
theorem DeductivelyEquivWith.symm {τ : L₁.Term Var → Set (L₂.Term Var)}
    {ρ : L₂.Term Var → Set (L₁.Term Var)} (h : DeductivelyEquivWith Λ₁ Λ₂ τ ρ) :
    DeductivelyEquivWith Λ₂ Λ₁ ρ τ := by
  refine ⟨fun Δ ψ ↦ ?_, h.entailsSet_rho_tau⟩
  have hρψ : Λ₁.EntailsSet (⋃ δ ∈ Δ, ρ δ) (ρ ψ) ↔
      Λ₂.EntailsSet (⋃ γ ∈ (⋃ δ ∈ Δ, ρ δ), τ γ) (⋃ χ ∈ ρ ψ, τ χ) := by
    rw [entailsSet_iff, entailsSet_biUnion]; exact forall₂_congr fun χ _ ↦ h.1 _ χ
  rw [hρψ]
  have hΔ_fwd : Λ₂.EntailsSet Δ (⋃ γ ∈ (⋃ δ ∈ Δ, ρ δ), τ γ) := fun ξ hξ ↦
    let ⟨_, hγ, hξτ⟩ := Set.mem_iUnion₂.mp hξ; let ⟨δ, hδ, hγρ⟩ := Set.mem_iUnion₂.mp hγ
    Λ₂.entails_mono (Set.singleton_subset_iff.mpr hδ) ((h.2 δ).1 ξ (Set.mem_biUnion hγρ hξτ))
  have hΔ_bwd : Λ₂.EntailsSet (⋃ γ ∈ (⋃ δ ∈ Δ, ρ δ), τ γ) Δ := fun δ hδ ↦
    Λ₂.entails_mono (fun ξ hξ ↦ let ⟨_, hχ, hξτ⟩ := Set.mem_iUnion₂.mp hξ
      Set.mem_biUnion (Set.mem_biUnion hδ hχ) hξτ) (entailsSet_singleton.mp (h.2 δ).2)
  exact ⟨fun hψ ↦ Λ₂.entailsSet_trans hΔ_bwd
      (Λ₂.entailsSet_trans (entailsSet_singleton.mpr hψ) (h.2 ψ).1),
    fun hτ ↦ entailsSet_singleton.mp
      (Λ₂.entailsSet_trans hΔ_fwd (Λ₂.entailsSet_trans hτ (h.2 ψ).2))⟩

/-- Identity singleton transformers witness `DeductivelyEquivWith Λ Λ`. -/
theorem DeductivelyEquivWith.refl (Λ : L₁.VarSententialLogic Var) :
    DeductivelyEquivWith Λ Λ (fun φ ↦ {φ}) (fun φ ↦ {φ}) := by
  refine ⟨fun Γ φ ↦ ?_, fun ψ ↦ by simp⟩
  have hU : (⋃ γ ∈ Γ, ({γ} : Set (L₁.Term Var))) = Γ := by ext; simp
  rw [hU, entailsSet_singleton]

/-- Composition of deductive equivalences across three languages. -/
theorem DeductivelyEquivWith.trans {τ₁₂ : L₁.Term Var → Set (L₂.Term Var)}
    {ρ₂₁ : L₂.Term Var → Set (L₁.Term Var)} {τ₂₃ : L₂.Term Var → Set (L₃.Term Var)}
    {ρ₃₂ : L₃.Term Var → Set (L₂.Term Var)} (h₁₂ : DeductivelyEquivWith Λ₁ Λ₂ τ₁₂ ρ₂₁)
    (h₂₃ : DeductivelyEquivWith Λ₂ Λ₃ τ₂₃ ρ₃₂) :
    DeductivelyEquivWith Λ₁ Λ₃ (fun φ ↦ ⋃ ψ ∈ τ₁₂ φ, τ₂₃ ψ) (fun θ ↦ ⋃ ψ ∈ ρ₃₂ θ, ρ₂₁ ψ) := by
  have hU : ∀ S : Set (L₁.Term Var),
      (⋃ γ ∈ S, ⋃ ψ ∈ τ₁₂ γ, τ₂₃ ψ) = ⋃ ψ ∈ (⋃ γ ∈ S, τ₁₂ γ), τ₂₃ ψ := fun S ↦ by
    ext ξ; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨γ, hγ, ψ, hψ, hξ⟩ ↦ ⟨ψ, ⟨γ, hγ, hψ⟩, hξ⟩,
      fun ⟨ψ, ⟨γ, hγ, hψ⟩, hξ⟩ ↦ ⟨γ, hγ, ψ, hψ, hξ⟩⟩
  refine ⟨fun Γ φ ↦ ?_, fun θ ↦ ?_⟩
  · rw [h₁₂.1 Γ φ, hU Γ, entailsSet_biUnion]; exact forall₂_congr fun ψ _ ↦ h₂₃.1 _ ψ
  · rw [hU (⋃ ψ ∈ ρ₃₂ θ, ρ₂₁ ψ)]
    have hmid_fwd : Λ₃.EntailsSet (⋃ ψ ∈ ρ₃₂ θ, τ₂₃ ψ)
        (⋃ ξ ∈ (⋃ χ ∈ (⋃ ψ ∈ ρ₃₂ θ, ρ₂₁ ψ), τ₁₂ χ), τ₂₃ ξ) := by
      rw [entailsSet_biUnion]; intro ξ hξ
      rcases Set.mem_iUnion₂.mp hξ with ⟨χ, hχ, hξτ⟩
      rcases Set.mem_iUnion₂.mp hχ with ⟨ψ, hψ, hχρ⟩
      have h₃ : Λ₃.EntailsSet (τ₂₃ ψ) (τ₂₃ ξ) := by
        simpa using (h₂₃.1 {ψ} ξ).mp ((h₁₂.2 ψ).1 ξ (Set.mem_biUnion hχρ hξτ))
      exact fun ζ hζ ↦ Λ₃.entails_mono (Set.subset_biUnion_of_mem hψ) (h₃ ζ hζ)
    have hmid_bwd : Λ₃.EntailsSet (⋃ ξ ∈ (⋃ χ ∈ (⋃ ψ ∈ ρ₃₂ θ, ρ₂₁ ψ), τ₁₂ χ), τ₂₃ ξ)
        (⋃ ψ ∈ ρ₃₂ θ, τ₂₃ ψ) := by
      rw [entailsSet_biUnion]; intro ψ hψ
      have h₃ : Λ₃.EntailsSet (⋃ ξ ∈ (⋃ χ ∈ ρ₂₁ ψ, τ₁₂ χ), τ₂₃ ξ) (τ₂₃ ψ) :=
        (h₂₃.1 _ ψ).mp (entailsSet_singleton.mp (h₁₂.2 ψ).2)
      have hsub : (⋃ ξ ∈ (⋃ χ ∈ ρ₂₁ ψ, τ₁₂ χ), τ₂₃ ξ) ⊆
          ⋃ ξ ∈ (⋃ χ ∈ (⋃ ψ' ∈ ρ₃₂ θ, ρ₂₁ ψ'), τ₁₂ χ), τ₂₃ ξ := fun ζ hζ ↦
        let ⟨_, hξ, hζτ⟩ := Set.mem_iUnion₂.mp hζ; let ⟨_, hχ, hξτ⟩ := Set.mem_iUnion₂.mp hξ
        Set.mem_biUnion (Set.mem_biUnion (Set.mem_biUnion hψ hχ) hξτ) hζτ
      exact fun ζ hζ ↦ Λ₃.entails_mono hsub (h₃ ζ hζ)
    exact ⟨Λ₃.entailsSet_trans (h₂₃.2 θ).1 hmid_fwd, Λ₃.entailsSet_trans hmid_bwd (h₂₃.2 θ).2⟩

/-- Singleton-translation characterization of `DeductivelyEquivWith`. -/
theorem deductivelyEquivWith_singleton_iff {f : L₁.Term Var → L₂.Term Var}
    {g : L₂.Term Var → L₁.Term Var} :
    DeductivelyEquivWith Λ₁ Λ₂ (fun φ ↦ {f φ}) (fun ψ ↦ {g ψ}) ↔
      (∀ (Γ : Set (L₁.Term Var)) (φ : L₁.Term Var),
          Λ₁.Entails Γ φ ↔ Λ₂.Entails (f '' Γ) (f φ)) ∧
        ∀ ψ : L₂.Term Var, Λ₂.Interderivable ψ (f (g ψ)) := by
  have himg : ∀ Γ : Set (L₁.Term Var), (⋃ γ ∈ Γ, ({f γ} : Set (L₂.Term Var))) = f '' Γ := by
    intro Γ; ext; simp [eq_comm]
  simp [DeductivelyEquivWith, himg, Interderivable]

/-- Constructs `DeductivelyEquivWith` from single-formula translations `f` and `g`. -/
theorem DeductivelyEquivWith.ofSingleFormula {f : L₁.Term Var → L₂.Term Var}
    {g : L₂.Term Var → L₁.Term Var}
    (h_entails : ∀ (Γ : Set (L₁.Term Var)) (φ : L₁.Term Var),
      Λ₁.Entails Γ φ ↔ Λ₂.Entails (f '' Γ) (f φ))
    (h_inter : ∀ ψ : L₂.Term Var, Λ₂.Interderivable ψ (f (g ψ))) :
    DeductivelyEquivWith Λ₁ Λ₂ (fun φ ↦ {f φ}) (fun ψ ↦ {g ψ}) :=
  deductivelyEquivWith_singleton_iff.mpr ⟨h_entails, h_inter⟩

/-- Deductive equivalence is reflexive. -/
@[refl] theorem IsDeductivelyEquiv.refl (Λ : L₁.VarSententialLogic Var) : IsDeductivelyEquiv Λ Λ :=
  ⟨_, _, DeductivelyEquivWith.refl Λ⟩

/-- Deductive equivalence is symmetric. -/
@[symm] theorem IsDeductivelyEquiv.symm (h : IsDeductivelyEquiv Λ₁ Λ₂) :
    IsDeductivelyEquiv Λ₂ Λ₁ := let ⟨τ, ρ, hτρ⟩ := h; ⟨ρ, τ, hτρ.symm⟩

/-- Deductive equivalence is transitive. -/
theorem IsDeductivelyEquiv.trans (h₁₂ : IsDeductivelyEquiv Λ₁ Λ₂)
    (h₂₃ : IsDeductivelyEquiv Λ₂ Λ₃) : IsDeductivelyEquiv Λ₁ Λ₃ :=
  let ⟨_, _, h₁⟩ := h₁₂; let ⟨_, _, h₂⟩ := h₂₃; ⟨_, _, h₁.trans h₂⟩

/-- Single-formula constructor for `IsDeductivelyEquiv`. -/
theorem IsDeductivelyEquiv.ofSingleFormula (f : L₁.Term Var → L₂.Term Var)
    (g : L₂.Term Var → L₁.Term Var)
    (h_entails : ∀ (Γ : Set (L₁.Term Var)) (φ : L₁.Term Var),
      Λ₁.Entails Γ φ ↔ Λ₂.Entails (f '' Γ) (f φ))
    (h_inter : ∀ ψ : L₂.Term Var, Λ₂.Interderivable ψ (f (g ψ))) :
    IsDeductivelyEquiv Λ₁ Λ₂ := ⟨_, _, DeductivelyEquivWith.ofSingleFormula h_entails h_inter⟩

private lemma IsDeductivelyEquiv.isNontrivial_imp (h : IsDeductivelyEquiv Λ₁ Λ₂)
    (hn : Λ₁.IsNontrivial) : Λ₂.IsNontrivial := by
  rcases h with ⟨τ, _, h₁₂, _⟩; rcases hn with ⟨Γ, φ, hΓφ⟩
  rw [h₁₂ Γ φ, entailsSet_iff] at hΓφ; push Not at hΓφ
  rcases hΓφ with ⟨ψ, _, hψ⟩; exact ⟨_, ψ, hψ⟩

/-- Deductively equivalent logics are simultaneously nontrivial or trivial. -/
theorem IsDeductivelyEquiv.isNontrivial_iff (h : IsDeductivelyEquiv Λ₁ Λ₂) :
    Λ₁.IsNontrivial ↔ Λ₂.IsNontrivial := ⟨h.isNontrivial_imp, h.symm.isNontrivial_imp⟩

end DeductiveEquivalence

end VarSententialLogic

/-! ### Logical Matrices, Finite-Matrix Finitarity, Filters, Antitheorems, and Subreducts -/

/-- A logical matrix `⟨A, F⟩` over `L`, pairing an `L`-structure `carrier` with `designated`. -/
structure LogicalMatrix (L : Language.{u, v}) : Type (max u v (w + 1)) where
  /-- The underlying carrier type of the matrix. -/
  carrier : Type w
  /-- The `L`-structure on `carrier`. -/
  [struc : L.Structure carrier]
  /-- The set of designated truth values in `carrier`. -/
  designated : Set carrier

attribute [instance] LogicalMatrix.struc

namespace LogicalMatrix

/-- Coerces a logical matrix `M` to its underlying carrier type `M.carrier`. -/
instance instCoeSort {L : Language.{u, v}} : CoeSort (L.LogicalMatrix.{u, v, w}) (Type w) :=
  ⟨LogicalMatrix.carrier⟩

/-- Bundles an `L`-structure `A` and a designated subset `F : Set A` into `L.LogicalMatrix`. -/
def of (L : Language.{u, v}) (A : Type w) [L.Structure A] (F : Set A) :
    L.LogicalMatrix.{u, v, w} := ⟨A, F⟩

/-- Definitional equality for `LogicalMatrix.of`. -/
theorem of_def (L : Language.{u, v}) (A : Type w) [L.Structure A] (F : Set A) :
    LogicalMatrix.of L A F = ⟨A, F⟩ := rfl

@[simp] theorem coe_of (L : Language.{u, v}) (A : Type w) [L.Structure A] (F : Set A) :
    (LogicalMatrix.of L A F : Type w) = A := rfl

@[simp, grind =] theorem designated_of (L : Language.{u, v}) (A : Type w) [L.Structure A]
    (F : Set A) : (LogicalMatrix.of L A F).designated = F := rfl

/-- `LogicalMatrix.of L A F` inherits `Finite` from `A`. -/
instance instFiniteOf {L : Language.{u, v}} {A : Type w} [L.Structure A] [hA : Finite A]
    (F : Set A) : Finite (LogicalMatrix.of L A F) := hA

section Semantics

variable {L : Language.{u, v}}

/-- Semantic consequence `Γ ⊨_M φ` in a logical matrix `M`. -/
def Entails (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (Γ : Set (L.Term Var)) (φ : L.Term Var) : Prop :=
  ∀ v : Var → M, (∀ γ ∈ Γ, γ.realize v ∈ M.designated) → φ.realize v ∈ M.designated

/-- Definitional equality for `LogicalMatrix.Entails`. -/
theorem entails_def (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (Γ : Set (L.Term Var)) (φ : L.Term Var) : M.Entails Γ φ =
      ∀ v : Var → M, (∀ γ ∈ Γ, γ.realize v ∈ M.designated) → φ.realize v ∈ M.designated := rfl

@[grind =] theorem entails_iff {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Γ : Set (L.Term Var)} {φ : L.Term Var} : M.Entails Γ φ ↔
      ∀ v : Var → M, (∀ γ ∈ Γ, γ.realize v ∈ M.designated) → φ.realize v ∈ M.designated :=
  Iff.rfl

/-- Homomorphism characterization of matrix consequence via `Term.homEquiv` and `Term.evalHom`. -/
theorem entails_iff_hom (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    {Γ : Set (L.Term Var)} {φ : L.Term Var} :
    M.Entails Γ φ ↔ ∀ h : L.Term Var →[L] M, ↑h '' Γ ⊆ M.designated → h φ ∈ M.designated := by
  refine ⟨fun hM h hΓ ↦ ?_, fun hhom v hv ↦ ?_⟩
  · have h_eq : h = Term.evalHom (Term.homEquiv L Var M h) := by
      rw [← Term.homEquiv_symm_apply, _root_.Equiv.symm_apply_apply]
    have hv : ∀ γ ∈ Γ, γ.realize (Term.homEquiv L Var M h) ∈ M.designated := fun γ hγ ↦ by
      have hmem : h γ ∈ M.designated := hΓ (Set.mem_image_of_mem h hγ)
      rwa [h_eq, Term.evalHom_apply] at hmem
    rw [h_eq, Term.evalHom_apply]; exact hM _ hv
  · exact hhom (Term.evalHom v) (by rintro _ ⟨γ, hγ, rfl⟩; exact hv γ hγ)

/-- The structural sentential logic `⊢_M` over `Var` induced by a logical matrix `M`. -/
def logic (M : L.LogicalMatrix.{u, v, w}) (Var : Type uV) : L.VarSententialLogic Var where
  rules := {p | M.Entails p.1 p.2}
  refl' hφ _ hv := hv _ hφ
  mono' hΓΔ h v hv := h v fun γ hγ ↦ hv γ (hΓΔ hγ)
  cut' hΔ hφ v hv := hφ v fun ψ hψ ↦ hΔ ψ hψ v hv
  subst' s {Γ} {φ} h v hv := by
    have hv' : ∀ γ ∈ Γ, γ.realize (fun x ↦ (s x).realize v) ∈ M.designated := fun γ hγ ↦ by
      simpa only [Term.realize_subst] using hv (γ.subst s) (Set.mem_image_of_mem _ hγ)
    simpa only [Term.realize_subst] using h (fun x ↦ (s x).realize v) hv'

/-- Definitional equality for the rules of `LogicalMatrix.logic`. -/
theorem logic_def (M : L.LogicalMatrix.{u, v, w}) (Var : Type uV) :
    (M.logic Var).rules = {p | M.Entails p.1 p.2} := rfl

@[simp, grind =] theorem logic_entails (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    {Γ : Set (L.Term Var)} {φ : L.Term Var} : (M.logic Var).Entails Γ φ ↔ M.Entails Γ φ := Iff.rfl

@[simp, grind =] theorem entails_empty (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    {φ : L.Term Var} :
    M.Entails (∅ : Set (L.Term Var)) φ ↔ ∀ v : Var → M, φ.realize v ∈ M.designated := by
  simp [Entails]

/-- Set-consequence in `M.logic Var` reduces to pointwise consequence in `M`. -/
@[grind =] theorem logic_entailsSet (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    {Γ Φ : Set (L.Term Var)} : (M.logic Var).EntailsSet Γ Φ ↔ ∀ φ ∈ Φ, M.Entails Γ φ := Iff.rfl

/-- Theoremhood in `M.logic Var` holds iff every valuation evaluates `φ` in `M.designated`. -/
@[grind =] theorem logic_isTheorem (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    {φ : L.Term Var} : (M.logic Var).IsTheorem φ ↔ ∀ v : Var → M, φ.realize v ∈ M.designated := by
  simp [VarSententialLogic.IsTheorem]

private structure DiscreteVal (α : Type w) : Type w where
  ofVal ::
  val : α

private instance {α : Type w} : TopologicalSpace (DiscreteVal α) := ⊥

private instance {α : Type w} : DiscreteTopology (DiscreteVal α) := ⟨rfl⟩

private instance {α : Type w} [Finite α] : Finite (DiscreteVal α) :=
  Finite.of_injective DiscreteVal.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg DiscreteVal.ofVal h

private lemma continuous_realize_discreteVal {A : Type w} [L.Structure A] {Var : Type uV} :
    ∀ t : L.Term Var,
      Continuous (fun v : Var → DiscreteVal A ↦ DiscreteVal.ofVal (t.realize (DiscreteVal.val ∘ v)))
  | .var k => continuous_apply k
  | .func f ts =>
    (continuous_of_discreteTopology (f := fun tup : Fin _ → DiscreteVal A ↦
      DiscreteVal.ofVal (Structure.funMap f (DiscreteVal.val ∘ tup)))).comp
      (continuous_pi fun i ↦ continuous_realize_discreteVal (ts i))

/-- Every finite logical matrix `M` induces a finitary sentential logic `M.logic Var`. -/
theorem isFinitary_logic (M : L.LogicalMatrix.{u, v, w}) (Var : Type uV) [Finite M] :
    (M.logic Var).IsFinitary := by
  intro Γ φ hΓφ; rw [logic_entails, entails_iff] at hΓφ
  let S : Set (Var → DiscreteVal M) :=
    (fun v : Var → DiscreteVal M ↦ DiscreteVal.ofVal (φ.realize (DiscreteVal.val ∘ v))) ⁻¹'
      {x | x.val ∉ M.designated}
  let C : Γ → Set (Var → DiscreteVal M) := fun γ ↦
    (fun v : Var → DiscreteVal M ↦ DiscreteVal.ofVal (γ.val.realize (DiscreteVal.val ∘ v))) ⁻¹'
      {x | x.val ∈ M.designated}
  have hS_closed : IsClosed S :=
    (isClosed_discrete _).preimage (continuous_realize_discreteVal φ)
  have hC_closed : ∀ γ : Γ, IsClosed (C γ) := fun γ ↦
    (isClosed_discrete _).preimage (continuous_realize_discreteVal γ.val)
  have hdisj : Disjoint S (⋂ γ : Γ, C γ) := Set.disjoint_left.mpr fun v hvS hvC ↦
    hvS (hΓφ (DiscreteVal.val ∘ v) fun γ hγ ↦ Set.mem_iInter.mp hvC ⟨γ, hγ⟩)
  obtain ⟨u, hu⟩ := hS_closed.isCompact.elim_finite_subfamily_closed C hC_closed hdisj
  classical
  refine ⟨u.image Subtype.val, fun δ hδ ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hδ with ⟨γ, _, rfl⟩; exact γ.property
  · rw [logic_entails, entails_iff]; intro v₀ hv₀; by_contra hφ_not
    have hvC : (DiscreteVal.ofVal ∘ v₀) ∈ ⋂ γ ∈ u, C γ :=
      Set.mem_iInter₂.mpr fun γ hγ ↦ hv₀ γ.val (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hγ))
    exact Set.disjoint_left.mp hu hφ_not hvC

/-- `M` is a matrix model of `Λ` when every rule of `Λ` is valid in `M`. -/
def IsModelOf (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (Λ : L.VarSententialLogic Var) : Prop :=
  ∀ ⦃Γ : Set (L.Term Var)⦄ ⦃φ : L.Term Var⦄, Λ.Entails Γ φ → M.Entails Γ φ

/-- Definitional equality for `LogicalMatrix.IsModelOf`. -/
theorem isModelOf_def (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (Λ : L.VarSententialLogic Var) :
    M.IsModelOf Λ = ∀ ⦃Γ : Set (L.Term Var)⦄ ⦃φ : L.Term Var⦄, Λ.Entails Γ φ → M.Entails Γ φ :=
  rfl

@[grind =] theorem isModelOf_iff {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} :
    M.IsModelOf Λ ↔ ∀ ⦃Γ : Set (L.Term Var)⦄ ⦃φ : L.Term Var⦄, Λ.Entails Γ φ → M.Entails Γ φ :=
  Iff.rfl

/-- `M` is a model of `Λ` if and only if `Λ ≤ M.logic Var`. -/
theorem isModelOf_iff_le_logic {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} : M.IsModelOf Λ ↔ Λ ≤ M.logic Var :=
  ⟨fun h ⟨_, _⟩ hΓφ ↦ h hΓφ, fun h _ _ hΓφ ↦ h hΓφ⟩

@[simp] theorem isModelOf_logic (M : L.LogicalMatrix.{u, v, w}) (Var : Type uV) :
    M.IsModelOf (M.logic Var) := fun _ _ h ↦ h

/-- `M` is *characteristic* for `Λ` when `Λ.Entails` and `M.Entails` coincide everywhere. -/
def IsCharacteristicFor (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (Λ : L.VarSententialLogic Var) : Prop :=
  ∀ (Γ : Set (L.Term Var)) (φ : L.Term Var), Λ.Entails Γ φ ↔ M.Entails Γ φ

/-- Definitional equality for `LogicalMatrix.IsCharacteristicFor`. -/
theorem isCharacteristicFor_def (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (Λ : L.VarSententialLogic Var) : M.IsCharacteristicFor Λ =
      ∀ (Γ : Set (L.Term Var)) (φ : L.Term Var), Λ.Entails Γ φ ↔ M.Entails Γ φ := rfl

@[grind =] theorem isCharacteristicFor_iff {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} : M.IsCharacteristicFor Λ ↔
      ∀ (Γ : Set (L.Term Var)) (φ : L.Term Var), Λ.Entails Γ φ ↔ M.Entails Γ φ := Iff.rfl

/-- `M` is characteristic for `Λ` if and only if `Λ = M.logic Var`. -/
theorem isCharacteristicFor_iff_eq_logic {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} : M.IsCharacteristicFor Λ ↔ Λ = M.logic Var :=
  ⟨fun h ↦ VarSententialLogic.ext_entails h, fun h ↦ h ▸ fun _ _ ↦ Iff.rfl⟩

@[simp] theorem isCharacteristicFor_logic (M : L.LogicalMatrix.{u, v, w}) (Var : Type uV) :
    M.IsCharacteristicFor (M.logic Var) := fun _ _ ↦ Iff.rfl

/-- Every characteristic matrix for `Λ` is a model of `Λ`. -/
theorem IsCharacteristicFor.isModelOf {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} (h : M.IsCharacteristicFor Λ) : M.IsModelOf Λ :=
  fun Γ φ hΓφ ↦ (h Γ φ).mp hΓφ

/-- Any logic admitting a finite characteristic matrix is finitary. -/
theorem IsCharacteristicFor.isFinitary {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} [Finite M] (h : M.IsCharacteristicFor Λ) : Λ.IsFinitary := by
  rw [isCharacteristicFor_iff_eq_logic.mp h]; exact M.isFinitary_logic Var

end Semantics

end LogicalMatrix

/-! ### Logic Filters and Antitheorems -/

namespace VarSententialLogic

section FiltersAndAntitheorems

variable {L : Language.{u, v}} {Var : Type uV} {Λ : L.VarSententialLogic Var}

/-- A subset `F : Set A` is a *`Λ`-filter* on `A` when `⟨A, F⟩` is a matrix model of `Λ`. -/
def IsLogicFilter (Λ : L.VarSententialLogic Var) {A : Type w} [L.Structure A] (F : Set A) : Prop :=
  (LogicalMatrix.of L A F).IsModelOf Λ

/-- Definitional equality for `VarSententialLogic.IsLogicFilter`. -/
theorem isLogicFilter_def (Λ : L.VarSententialLogic Var) {A : Type w} [L.Structure A] (F : Set A) :
    Λ.IsLogicFilter F = (LogicalMatrix.of L A F).IsModelOf Λ := rfl

@[grind =] theorem isLogicFilter_iff {A : Type w} [L.Structure A] {F : Set A} :
    Λ.IsLogicFilter F ↔ ∀ ⦃Γ : Set (L.Term Var)⦄ ⦃φ : L.Term Var⦄,
      Λ.Entails Γ φ → ∀ v : Var → A, (∀ γ ∈ Γ, γ.realize v ∈ F) → φ.realize v ∈ F := Iff.rfl

/-- Homomorphism characterization of `Λ`-filters on `A`. -/
theorem isLogicFilter_iff_hom {A : Type w} [L.Structure A] {F : Set A} :
    Λ.IsLogicFilter F ↔ ∀ ⦃Γ : Set (L.Term Var)⦄ ⦃φ : L.Term Var⦄,
      Λ.Entails Γ φ → ∀ h : L.Term Var →[L] A, ↑h '' Γ ⊆ F → h φ ∈ F := by
  simp only [IsLogicFilter, LogicalMatrix.isModelOf_iff]
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ (LogicalMatrix.of L A F).entails_iff_hom

@[simp] theorem isLogicFilter_univ (Λ : L.VarSententialLogic Var) (A : Type w) [L.Structure A] :
    Λ.IsLogicFilter (Set.univ : Set A) := fun _ _ _ _ _ ↦ trivial

/-- Binary intersection of `Λ`-filters on `A` is a `Λ`-filter. -/
theorem IsLogicFilter.inter {A : Type w} [L.Structure A] {F G : Set A} (hF : Λ.IsLogicFilter F)
    (hG : Λ.IsLogicFilter G) : Λ.IsLogicFilter (F ∩ G) :=
  fun _ _ hΓφ v hv ↦ ⟨hF hΓφ v fun γ hγ ↦ (hv γ hγ).1, hG hΓφ v fun γ hγ ↦ (hv γ hγ).2⟩

/-- Arbitrary set intersection `⋂₀ S` of `Λ`-filters on `A` is a `Λ`-filter. -/
theorem isLogicFilter_sInter {A : Type w} [L.Structure A] {S : Set (Set A)}
    (hS : ∀ F ∈ S, Λ.IsLogicFilter F) : Λ.IsLogicFilter (⋂₀ S) :=
  fun _ _ hΓφ v hv F hFS ↦ hS F hFS hΓφ v fun γ hγ ↦ hv γ hγ F hFS

/-- Arbitrary indexed intersection `⋂ i, F i` of `Λ`-filters on `A` is a `Λ`-filter. -/
theorem isLogicFilter_iInter {ι : Sort*} {A : Type w} [L.Structure A] {F : ι → Set A}
    (hF : ∀ i, Λ.IsLogicFilter (F i)) : Λ.IsLogicFilter (⋂ i, F i) :=
  fun _ _ hΓφ v hv ↦ Set.mem_iInter.mpr fun i ↦
    hF i hΓφ v fun γ hγ ↦ Set.mem_iInter.mp (hv γ hγ) i

/-- For finitary `Λ`, the union `⋃₀ S` of a nonempty directed family of `Λ`-filters is a filter. -/
theorem isLogicFilter_sUnion_of_directedOn (hfin : Λ.IsFinitary) {A : Type w} [L.Structure A]
    {S : Set (Set A)} (hne : S.Nonempty) (hdir : DirectedOn (· ⊆ ·) S)
    (hS : ∀ F ∈ S, Λ.IsLogicFilter F) : Λ.IsLogicFilter (⋃₀ S) := by
  rw [isLogicFilter_iff]; intro Γ φ hΓφ v hv; obtain ⟨Δ, hΔΓ, hΔφ⟩ := hfin hΓφ
  classical
  have hex : ∀ E : Finset (L.Term Var),
      (∀ δ ∈ E, δ.realize v ∈ ⋃₀ S) → ∃ F ∈ S, ∀ δ ∈ E, δ.realize v ∈ F := fun E ↦ by
    induction E using Finset.induction with
    | empty => rcases hne with ⟨F₀, hF₀⟩; exact fun _ ↦ ⟨F₀, hF₀, by simp⟩
    | insert δ E' _ ih =>
      intro hE
      rcases Set.mem_sUnion.mp (hE δ (Finset.mem_insert_self δ E')) with ⟨F₁, hF₁, hδ₁⟩
      rcases ih (fun δ' hδ' ↦ hE δ' (Finset.mem_insert_of_mem hδ')) with ⟨F₂, hF₂, hE₂⟩
      rcases hdir F₁ hF₁ F₂ hF₂ with ⟨F₃, hF₃, h₁₃, h₂₃⟩
      exact ⟨F₃, hF₃, fun δ' hδ' ↦ (Finset.mem_insert.mp hδ').elim
        (fun h ↦ h ▸ h₁₃ hδ₁) (fun h ↦ h₂₃ (hE₂ δ' h))⟩
  rcases hex Δ (fun δ hδ ↦ hv δ (hΔΓ (Finset.mem_coe.mpr hδ))) with ⟨F, hFS, hΔF⟩
  exact Set.mem_sUnion.mpr ⟨F, hFS,
    isLogicFilter_iff.mp (hS F hFS) hΔφ v fun δ hδ ↦ hΔF δ (Finset.mem_coe.mp hδ)⟩

/-- For finitary `Λ`, the indexed union `⋃ i, F i` of a nonempty directed family is a `Λ`-filter. -/
theorem isLogicFilter_iUnion_of_directed {ι : Type*} [Nonempty ι] (hfin : Λ.IsFinitary)
    {A : Type w} [L.Structure A] {F : ι → Set A} (hdir : Directed (· ⊆ ·) F)
    (hF : ∀ i, Λ.IsLogicFilter (F i)) : Λ.IsLogicFilter (⋃ i, F i) := by
  rw [← Set.sUnion_range]
  refine isLogicFilter_sUnion_of_directedOn hfin (Set.range_nonempty F) ?_ ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rcases hdir i j with ⟨k, hik, hjk⟩; exact ⟨F k, ⟨k, rfl⟩, hik, hjk⟩
  · rintro _ ⟨i, rfl⟩; exact hF i

/-- Pulling back a `Λ`-filter along any `f : B →[L] A` yields a `Λ`-filter on `B`. -/
theorem IsLogicFilter.preimage_hom {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    {F : Set A} (hF : Λ.IsLogicFilter F) (f : B →[L] A) : Λ.IsLogicFilter (f ⁻¹' F) := by
  rw [isLogicFilter_iff] at hF ⊢; intro Γ φ hΓφ v hv
  have hv' : ∀ γ ∈ Γ, γ.realize (f ∘ v) ∈ F := fun γ hγ ↦ by
    rw [HomClass.realize_term f]; exact hv γ hγ
  have hφ := hF hΓφ (f ∘ v) hv'; rwa [HomClass.realize_term f] at hφ

/-- `Γ` is an *antitheorem* of `Λ` at universe `w` when no valuation in any non-trivial matrix
model `M : L.LogicalMatrix.{u, v, w}` simultaneously designates all formulas of `Γ`. -/
def IsAntitheoremAt (Λ : L.VarSententialLogic.{u, v, uV} Var) (Γ : Set (L.Term Var)) : Prop :=
  ∀ (M : L.LogicalMatrix.{u, v, w}),
    M.designated ≠ Set.univ → M.IsModelOf Λ → ∀ v : Var → M, ∃ γ ∈ Γ, γ.realize v ∉ M.designated

/-- Definitional equality for `VarSententialLogic.IsAntitheoremAt`. -/
theorem isAntitheoremAt_def (Λ : L.VarSententialLogic.{u, v, uV} Var) (Γ : Set (L.Term Var)) :
    Λ.IsAntitheoremAt.{u, v, uV, w} Γ =
      ∀ (M : L.LogicalMatrix.{u, v, w}),
        M.designated ≠ Set.univ → M.IsModelOf Λ →
          ∀ v : Var → M, ∃ γ ∈ Γ, γ.realize v ∉ M.designated := rfl

@[grind =] theorem isAntitheoremAt_iff {Γ : Set (L.Term Var)} :
    Λ.IsAntitheoremAt.{u, v, uV, w} Γ ↔
      ∀ (M : L.LogicalMatrix.{u, v, w}),
        M.designated ≠ Set.univ → M.IsModelOf Λ →
          ∀ v : Var → M, ∃ γ ∈ Γ, γ.realize v ∉ M.designated := Iff.rfl

/-- Every antitheorem `Γ` of `Λ` at the syntactic universe `max u uV` entails all formulas. -/
theorem IsAntitheoremAt.entails_all {Γ : Set (L.Term Var)}
    (h : Λ.IsAntitheoremAt.{u, v, uV, max u uV} Γ) (φ : L.Term Var) : Λ.Entails Γ φ := by
  by_contra hnot
  let T : Set (L.Term Var) := {ψ | Λ.Entails Γ ψ}
  have hT_ne : T ≠ Set.univ := fun heq ↦ hnot (by
    have hmem : φ ∈ T := heq.symm ▸ Set.mem_univ φ; exact hmem)
  have hT_filt : Λ.IsLogicFilter T := by
    rw [isLogicFilter_iff]; intro Δ χ hΔχ v hv
    have hsub : Λ.EntailsSet Γ ((fun δ ↦ δ.subst v) '' Δ) := by
      rintro _ ⟨δ, hδ, rfl⟩; have hmem : δ.realize v ∈ T := hv δ hδ
      rwa [Term.realize_term_eq_subst] at hmem
    change Λ.Entails Γ (χ.realize v); rw [Term.realize_term_eq_subst]
    exact Λ.entails_trans hsub (Λ.entails_subst v hΔχ)
  rcases h (LogicalMatrix.of L (L.Term Var) T) hT_ne hT_filt Term.var with ⟨γ, hγ, hγ_not⟩
  have hγ_realize : (γ.realize (Term.var : Var → L.Term Var)) ∉ T := hγ_not
  rw [Term.realize_var_id] at hγ_realize; exact hγ_realize (Λ.mem_entails hγ)

/-- Enlarging an antitheorem set `Γ ⊆ Δ` preserves `IsAntitheoremAt`. -/
theorem IsAntitheoremAt.mono {Γ Δ : Set (L.Term Var)} (hΓΔ : Γ ⊆ Δ)
    (h : Λ.IsAntitheoremAt.{u, v, uV, w} Γ) : Λ.IsAntitheoremAt.{u, v, uV, w} Δ := fun M hne hm v ↦
  let ⟨γ, hγ, hnot⟩ := h M hne hm v; ⟨γ, hΓΔ hγ, hnot⟩

end FiltersAndAntitheorems

end VarSententialLogic

/-! ### Submatrices, Language Reducts, Conservative Extensions, and Subreducts -/

namespace LogicalMatrix

section SubmatricesAndReducts

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}

/-- `M` is a submatrix of `N` when `M.designated = e ⁻¹' N.designated` for some `e : M ↪[L] N`. -/
def IsSubmatrix (M : L.LogicalMatrix.{u, v, w₁}) (N : L.LogicalMatrix.{u, v, w₂}) : Prop :=
  ∃ e : M ↪[L] N, M.designated = e ⁻¹' N.designated

/-- Definitional equality for `LogicalMatrix.IsSubmatrix`. -/
theorem isSubmatrix_def (M : L.LogicalMatrix.{u, v, w₁}) (N : L.LogicalMatrix.{u, v, w₂}) :
    M.IsSubmatrix N = ∃ e : M ↪[L] N, M.designated = e ⁻¹' N.designated := rfl

@[grind =] theorem isSubmatrix_iff {M : L.LogicalMatrix.{u, v, w₁}}
    {N : L.LogicalMatrix.{u, v, w₂}} :
    M.IsSubmatrix N ↔ ∃ e : M ↪[L] N, M.designated = e ⁻¹' N.designated := Iff.rfl

/-- Every logical matrix is a submatrix of itself. -/
@[refl] theorem IsSubmatrix.refl (M : L.LogicalMatrix.{u, v, w}) : M.IsSubmatrix M :=
  ⟨Embedding.refl L M, rfl⟩

/-- The submatrix relation is transitive. -/
theorem IsSubmatrix.trans {M : L.LogicalMatrix.{u, v, w₁}} {N : L.LogicalMatrix.{u, v, w₂}}
    {P : L.LogicalMatrix.{u, v, w₃}} (hMN : M.IsSubmatrix N) (hNP : N.IsSubmatrix P) :
    M.IsSubmatrix P :=
  let ⟨e₁, he₁⟩ := hMN; let ⟨e₂, he₂⟩ := hNP; ⟨e₂.comp e₁, by rw [he₁, he₂]; rfl⟩

/-- Matrix entailments transfer from `N` down to any submatrix `M`. -/
theorem IsSubmatrix.entails {M : L.LogicalMatrix.{u, v, w₁}} {N : L.LogicalMatrix.{u, v, w₂}}
    (h : M.IsSubmatrix N) {Var : Type uV} {Γ : Set (L.Term Var)} {φ : L.Term Var}
    (hN : N.Entails Γ φ) : M.Entails Γ φ := by
  rcases h with ⟨e, he⟩; intro v hv
  have hv' : ∀ γ ∈ Γ, γ.realize (e ∘ v) ∈ N.designated := fun γ hγ ↦ by
    rw [HomClass.realize_term e]; exact Set.mem_preimage.mp (he ▸ hv γ hγ)
  have hφ := hN (e ∘ v) hv'; rw [HomClass.realize_term e] at hφ; exact he.symm ▸ hφ

/-- If `M` is a submatrix of `N`, then `N.logic Var ≤ M.logic Var`. -/
theorem IsSubmatrix.logic_le {M : L.LogicalMatrix.{u, v, w₁}} {N : L.LogicalMatrix.{u, v, w₂}}
    (h : M.IsSubmatrix N) (Var : Type uV) : N.logic Var ≤ M.logic Var :=
  VarSententialLogic.le_iff_entails.mpr fun _ _ hN ↦ h.entails hN

/-- Submatrices preserve being a model of any sentential logic `Λ`. -/
theorem IsSubmatrix.isModelOf {M : L.LogicalMatrix.{u, v, w₁}} {N : L.LogicalMatrix.{u, v, w₂}}
    (h : M.IsSubmatrix N) {Var : Type uV} {Λ : L.VarSententialLogic Var} (hN : N.IsModelOf Λ) :
    M.IsModelOf Λ := fun _ _ hΓφ ↦ h.entails (hN hΓφ)

/-- Pulls a logical matrix `M` over `L` back along `g : L' →ᴸ L` to an `L'`-matrix. -/
def reduct (g : L' →ᴸ L) (M : L.LogicalMatrix.{u, v, w}) : L'.LogicalMatrix.{u', v', w} :=
  @LogicalMatrix.of L' M (g.reduct M) M.designated

/-- Definitional equality for `LogicalMatrix.reduct`. -/
theorem reduct_def (g : L' →ᴸ L) (M : L.LogicalMatrix.{u, v, w}) :
    M.reduct g = @LogicalMatrix.of L' M (g.reduct M) M.designated := rfl

@[simp] theorem coe_reduct (g : L' →ᴸ L) (M : L.LogicalMatrix.{u, v, w}) :
    (M.reduct g : Type w) = M := rfl

@[simp, grind =] theorem designated_reduct (g : L' →ᴸ L) (M : L.LogicalMatrix.{u, v, w}) :
    (M.reduct g).designated = M.designated := rfl

@[simp] theorem reduct_id (M : L.LogicalMatrix.{u, v, w}) : M.reduct (LHom.id L) = M := by
  cases M; rfl

/-- Matrix reducts compose contravariantly along `h.comp g`. -/
theorem reduct_comp (h : L' →ᴸ L'') (g : L →ᴸ L') (M : L''.LogicalMatrix.{u'', v'', w}) :
    M.reduct (h.comp g) = (M.reduct h).reduct g := rfl

/-- When `[g.IsExpansionOn A]`, `(LogicalMatrix.of L A F).reduct g = LogicalMatrix.of L' A F`. -/
theorem reduct_of_eq_of_isExpansionOn (g : L' →ᴸ L) (A : Type w) [S' : Language.Structure L' A]
    [Language.Structure L A] [g.IsExpansionOn A] (F : Set A) :
    (LogicalMatrix.of L A F).reduct g = LogicalMatrix.of L' A F := by
  have hS : g.reduct A = S' :=
    Structure.ext (funext fun _ ↦ funext fun f ↦ funext fun xs ↦ g.map_onFunction f xs)
      (funext fun _ ↦ funext fun R ↦ funext fun xs ↦ g.map_onRelation R xs)
  exact congrArg (fun str ↦ @LogicalMatrix.mk L' A str F) hS

/-- Term realization in `M.reduct g` agrees with realizing `g.onTerm t` in `M`. -/
theorem realize_reduct (g : L' →ᴸ L) (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (v : Var → M) (t : L'.Term Var) :
    @Term.realize L' (M.reduct g) (M.reduct g).struc Var v t = (g.onTerm t).realize v := by
  induction t with
  | var _ => rfl
  | func f ts ih => exact congrArg (@Structure.funMap L M M.struc _ (g.onFunction f)) (funext ih)

/-- Conservative extension: `(M.reduct g).Entails Γ φ ↔ M.Entails (g.onTerm '' Γ) (g.onTerm φ)`. -/
@[simp, grind =] theorem entails_reduct_iff (g : L' →ᴸ L) (M : L.LogicalMatrix.{u, v, w})
    {Var : Type uV} {Γ : Set (L'.Term Var)} {φ : L'.Term Var} :
    (M.reduct g).Entails Γ φ ↔ M.Entails (g.onTerm '' Γ) (g.onTerm φ) := by
  change (∀ v : Var → M,
      (∀ γ ∈ Γ, @Term.realize L' (M.reduct g) (M.reduct g).struc Var v γ ∈ M.designated) →
        @Term.realize L' (M.reduct g) (M.reduct g).struc Var v φ ∈ M.designated) ↔
    ∀ v : Var → M, (∀ ψ ∈ g.onTerm '' Γ, ψ.realize v ∈ M.designated) →
      (g.onTerm φ).realize v ∈ M.designated
  refine forall_congr' fun v ↦ imp_congr ?_ (by rw [M.realize_reduct g v φ]; rfl)
  exact ⟨by rintro h _ ⟨γ, hγ, rfl⟩; rw [← M.realize_reduct g v γ]; exact h γ hγ,
    fun h γ hγ ↦ by rw [M.realize_reduct g v γ]; exact h _ (Set.mem_image_of_mem _ hγ)⟩

/-- Restriction of a logical matrix `M` over `L` to the symbol sublanguage `symbSublang F R`. -/
def symbSublangReduct (F : Set (Σ n, L.Functions n)) (R : Set (Σ n, L.Relations n))
    (M : L.LogicalMatrix.{u, v, w}) : (symbSublang F R).LogicalMatrix.{u, v, w} :=
  M.reduct (symbSublangIncl F R)

/-- Definitional equality for `LogicalMatrix.symbSublangReduct`. -/
theorem symbSublangReduct_def (F : Set (Σ n, L.Functions n)) (R : Set (Σ n, L.Relations n))
    (M : L.LogicalMatrix.{u, v, w}) :
    M.symbSublangReduct F R = M.reduct (symbSublangIncl F R) := rfl

/-- Entailment in `M.symbSublangReduct F R` on restricted terms agrees with entailment in `M`. -/
theorem entails_symbSublangReduct_restrictSymbols {F : Set (Σ n, L.Functions n)}
    (R : Set (Σ n, L.Relations n)) (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    {ι : Type*} (γ : ι → L.Term Var) (hγ : ∀ i, (γ i).functionsIn ⊆ F)
    (φ : L.Term Var) (hφ : φ.functionsIn ⊆ F) :
    (M.symbSublangReduct F R).Entails (Set.range fun i ↦ (γ i).restrictSymbols (hγ i))
        (φ.restrictSymbols hφ) ↔ M.Entails (Set.range γ) φ := by
  rw [symbSublangReduct_def, entails_reduct_iff, ← Set.range_comp, Term.onTerm_restrictSymbols]
  have hcomp : ((symbSublangIncl F R).onTerm ∘ fun i ↦ (γ i).restrictSymbols (hγ i)) = γ :=
    funext fun i ↦ Term.onTerm_restrictSymbols (γ i) (hγ i)
  rw [hcomp]

end SubmatricesAndReducts

end LogicalMatrix

section Subreducts

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}

/-- `A` is a *subreduct* of `B` along `g : L' →ᴸ L` when `A` embeds into `g.reduct B` over `L'`. -/
def IsSubreduct (g : L' →ᴸ L) (A : Type w₁) [L'.Structure A] (B : Type w₂) [L.Structure B] :
    Prop := Nonempty (@Language.Embedding L' A B _ (g.reduct B))

/-- Definitional equality for `IsSubreduct`. -/
theorem isSubreduct_def (g : L' →ᴸ L) (A : Type w₁) [L'.Structure A] (B : Type w₂)
    [L.Structure B] :
    IsSubreduct g A B = Nonempty (@Language.Embedding L' A B _ (g.reduct B)) := rfl

@[grind =] theorem isSubreduct_iff {g : L' →ᴸ L} {A : Type w₁} [L'.Structure A] {B : Type w₂}
    [L.Structure B] :
    IsSubreduct g A B ↔ Nonempty (@Language.Embedding L' A B _ (g.reduct B)) := Iff.rfl

/-- Every `L`-structure `A` is a subreduct of itself along `LHom.id L`. -/
theorem IsSubreduct.refl (A : Type w) [L.Structure A] : IsSubreduct (LHom.id L) A A :=
  ⟨@Embedding.refl L A _⟩

/-- Subreducts compose along language maps `g : L'' →ᴸ L'` and `h : L' →ᴸ L`. -/
theorem IsSubreduct.comp {g : L'' →ᴸ L'} {h : L' →ᴸ L} {A : Type w₁} [L''.Structure A]
    {B : Type w₂} [L'.Structure B] {C : Type w₃} [L.Structure C]
    (hAB : IsSubreduct g A B) (hBC : IsSubreduct h B C) : IsSubreduct (h.comp g) A C := by
  rcases hAB with ⟨⟨f₁, hm₁, hr₁⟩⟩; rcases hBC with ⟨⟨f₂, hm₂, hr₂⟩⟩
  exact ⟨@Language.Embedding.mk L'' A C _ ((h.comp g).reduct C) (f₁.trans f₂)
    (fun f x ↦ (congrArg f₂ (hm₁ f x)).trans (hm₂ (g.onFunction f) (f₁ ∘ x)))
    (fun r x ↦ (hr₂ (g.onRelation r) (f₁ ∘ x)).trans (hr₁ r x))⟩

namespace LogicalMatrix

/-- `M` is a *matrix subreduct* of `N` along `g : L' →ᴸ L` when `M` embeds as a submatrix into
`N.reduct g`. -/
def IsMatrixSubreduct (g : L' →ᴸ L) (M : L'.LogicalMatrix.{u', v', w₁})
    (N : L.LogicalMatrix.{u, v, w₂}) : Prop :=
  ∃ e : @Language.Embedding L' M N _ (g.reduct N), M.designated = e ⁻¹' N.designated

/-- Definitional equality for `LogicalMatrix.IsMatrixSubreduct`. -/
theorem isMatrixSubreduct_def (g : L' →ᴸ L) (M : L'.LogicalMatrix.{u', v', w₁})
    (N : L.LogicalMatrix.{u, v, w₂}) :
    IsMatrixSubreduct g M N =
      ∃ e : @Language.Embedding L' M N _ (g.reduct N), M.designated = e ⁻¹' N.designated := rfl

@[grind =] theorem isMatrixSubreduct_iff {g : L' →ᴸ L} {M : L'.LogicalMatrix.{u', v', w₁}}
    {N : L.LogicalMatrix.{u, v, w₂}} :
    IsMatrixSubreduct g M N ↔
      ∃ e : @Language.Embedding L' M N _ (g.reduct N), M.designated = e ⁻¹' N.designated :=
  Iff.rfl

@[simp, grind =] theorem isMatrixSubreduct_iff_isSubmatrix_reduct {g : L' →ᴸ L}
    {M : L'.LogicalMatrix.{u', v', w₁}} {N : L.LogicalMatrix.{u, v, w₂}} :
    IsMatrixSubreduct g M N ↔ M.IsSubmatrix (N.reduct g) := Iff.rfl

/-- Every matrix subreduct induces an underlying algebraic subreduct of carriers. -/
theorem IsMatrixSubreduct.isSubreduct {g : L' →ᴸ L} {M : L'.LogicalMatrix.{u', v', w₁}}
    {N : L.LogicalMatrix.{u, v, w₂}} (h : IsMatrixSubreduct g M N) : IsSubreduct g M N :=
  let ⟨e, _⟩ := h; ⟨e⟩

/-- Entailments in `N` on `g`-translated formulas pull back to any matrix subreduct `M`. -/
theorem IsMatrixSubreduct.entails {g : L' →ᴸ L} {M : L'.LogicalMatrix.{u', v', w₁}}
    {N : L.LogicalMatrix.{u, v, w₂}} (h : IsMatrixSubreduct g M N) {Var : Type uV}
    {Γ : Set (L'.Term Var)} {φ : L'.Term Var}
    (hN : N.Entails (g.onTerm '' Γ) (g.onTerm φ)) : M.Entails Γ φ :=
  (isMatrixSubreduct_iff_isSubmatrix_reduct.mp h).entails ((N.entails_reduct_iff g).mpr hN)

end LogicalMatrix

end Subreducts

/-! ### Classical Propositional Language `⟨∧, ∨, ¬⟩` and Two-Element Boolean Matrix Benchmark -/

/-- Function symbols of the constant-free classical propositional language `⟨2, 2, 1⟩`. -/
inductive ClassicalPropFunc : ℕ → Type
  /-- Binary conjunction symbol `∧`. -/
  | andSym : ClassicalPropFunc 2
  /-- Binary disjunction symbol `∨`. -/
  | orSym : ClassicalPropFunc 2
  /-- Unary negation symbol `¬`. -/
  | negSym : ClassicalPropFunc 1

namespace ClassicalPropFunc

/-- Decidable equality on `ClassicalPropFunc n` for every arity `n`. -/
instance instDecidableEq {n : ℕ} : DecidableEq (ClassicalPropFunc n)
  | .andSym, .andSym => isTrue rfl
  | .andSym, .orSym => isFalse nofun
  | .orSym, .andSym => isFalse nofun
  | .orSym, .orSym => isTrue rfl
  | .negSym, .negSym => isTrue rfl

end ClassicalPropFunc

/-- Constant-free algebraic language of classical propositional logic `⟨∧, ∨, ¬⟩`. -/
abbrev classicalPropLang : Language.{0, 0} where
  Functions := ClassicalPropFunc
  Relations _ := Empty

/-- `classicalPropLang` has no relation symbols. -/
instance instIsAlgebraicClassicalPropLang : classicalPropLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

section ClassicalConnectives

variable {Var : Type uV} {Var' : Type uV'}

/-- Syntactic conjunction `φ ∧ ψ` in `classicalPropLang`. -/
def classicalAnd (φ ψ : classicalPropLang.Term Var) : classicalPropLang.Term Var :=
  Functions.apply₂ ClassicalPropFunc.andSym φ ψ

/-- Definitional equality for `classicalAnd`. -/
theorem classicalAnd_def (φ ψ : classicalPropLang.Term Var) :
    classicalAnd φ ψ = Functions.apply₂ ClassicalPropFunc.andSym φ ψ := rfl

/-- Substitution commutes with `classicalAnd`. -/
@[simp, grind =] theorem subst_classicalAnd (φ ψ : classicalPropLang.Term Var)
    (s : Var → classicalPropLang.Term Var') :
    (classicalAnd φ ψ).subst s = classicalAnd (φ.subst s) (ψ.subst s) := by
  change Term.func _ _ = Term.func _ _
  congr 1; funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

/-- Syntactic disjunction `φ ∨ ψ` in `classicalPropLang`. -/
def classicalOr (φ ψ : classicalPropLang.Term Var) : classicalPropLang.Term Var :=
  Functions.apply₂ ClassicalPropFunc.orSym φ ψ

/-- Definitional equality for `classicalOr`. -/
theorem classicalOr_def (φ ψ : classicalPropLang.Term Var) :
    classicalOr φ ψ = Functions.apply₂ ClassicalPropFunc.orSym φ ψ := rfl

/-- Substitution commutes with `classicalOr`. -/
@[simp, grind =] theorem subst_classicalOr (φ ψ : classicalPropLang.Term Var)
    (s : Var → classicalPropLang.Term Var') :
    (classicalOr φ ψ).subst s = classicalOr (φ.subst s) (ψ.subst s) := by
  change Term.func _ _ = Term.func _ _
  congr 1; funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

/-- Syntactic negation `¬φ` in `classicalPropLang`. -/
def classicalNeg (φ : classicalPropLang.Term Var) : classicalPropLang.Term Var :=
  Functions.apply₁ ClassicalPropFunc.negSym φ

/-- Definitional equality for `classicalNeg`. -/
theorem classicalNeg_def (φ : classicalPropLang.Term Var) :
    classicalNeg φ = Functions.apply₁ ClassicalPropFunc.negSym φ := rfl

/-- Substitution commutes with `classicalNeg`. -/
@[simp, grind =] theorem subst_classicalNeg (φ : classicalPropLang.Term Var)
    (s : Var → classicalPropLang.Term Var') :
    (classicalNeg φ).subst s = classicalNeg (φ.subst s) := by
  change Term.func _ _ = Term.func _ _; congr 1; funext i; rw [Fin.eq_zero i]; rfl

/-- Material implication `φ → ψ := ¬φ ∨ ψ` in `classicalPropLang`. -/
def classicalImp (φ ψ : classicalPropLang.Term Var) : classicalPropLang.Term Var :=
  classicalOr (classicalNeg φ) ψ

/-- Definitional equality for `classicalImp`. -/
theorem classicalImp_def (φ ψ : classicalPropLang.Term Var) :
    classicalImp φ ψ = classicalOr (classicalNeg φ) ψ := rfl

/-- Substitution commutes with `classicalImp`. -/
@[simp, grind =] theorem subst_classicalImp (φ ψ : classicalPropLang.Term Var)
    (s : Var → classicalPropLang.Term Var') :
    (classicalImp φ ψ).subst s = classicalImp (φ.subst s) (ψ.subst s) := by
  rw [classicalImp_def, classicalImp_def, subst_classicalOr, subst_classicalNeg]

end ClassicalConnectives

/-- Standard Boolean `classicalPropLang`-structure on `Bool` (`&&`, `||`, `!`). -/
instance instStructureBoolClassicalPropLang : classicalPropLang.Structure Bool where
  funMap
    | .andSym, xs => xs 0 && xs 1
    | .orSym, xs => xs 0 || xs 1
    | .negSym, xs => !(xs 0)
  RelMap r _ := r.elim

/-- Boolean realization of `classicalAnd` is `&&`. -/
@[simp, grind =] theorem realize_bool_classicalAnd {Var : Type uV}
    (φ ψ : classicalPropLang.Term Var) (v : Var → Bool) :
    (classicalAnd φ ψ).realize v = (φ.realize v && ψ.realize v) := by
  rw [classicalAnd_def, Term.realize_functions_apply₂]; rfl

/-- Boolean realization of `classicalOr` is `||`. -/
@[simp, grind =] theorem realize_bool_classicalOr {Var : Type uV}
    (φ ψ : classicalPropLang.Term Var) (v : Var → Bool) :
    (classicalOr φ ψ).realize v = (φ.realize v || ψ.realize v) := by
  rw [classicalOr_def, Term.realize_functions_apply₂]; rfl

/-- Boolean realization of `classicalNeg` is `!`. -/
@[simp, grind =] theorem realize_bool_classicalNeg {Var : Type uV}
    (φ : classicalPropLang.Term Var) (v : Var → Bool) :
    (classicalNeg φ).realize v = !(φ.realize v) := by
  rw [classicalNeg_def, Term.realize_functions_apply₁]; rfl

/-- Boolean realization of `classicalImp` is `(!· || ·)`. -/
@[simp, grind =] theorem realize_bool_classicalImp {Var : Type uV}
    (φ ψ : classicalPropLang.Term Var) (v : Var → Bool) :
    (classicalImp φ ψ).realize v = (!(φ.realize v) || ψ.realize v) := by
  rw [classicalImp_def, realize_bool_classicalOr, realize_bool_classicalNeg]

/-- The two-element classical Boolean matrix `⟨Bool, {true}⟩` over `classicalPropLang`. -/
def boolClassicalMatrix : classicalPropLang.LogicalMatrix.{0, 0, 0} :=
  LogicalMatrix.of classicalPropLang Bool {true}

/-- Definitional equality for `boolClassicalMatrix`. -/
theorem boolClassicalMatrix_def :
    boolClassicalMatrix = LogicalMatrix.of classicalPropLang Bool {true} := rfl

@[simp] theorem coe_boolClassicalMatrix : (boolClassicalMatrix : Type) = Bool := rfl

@[simp, grind =] theorem designated_boolClassicalMatrix :
    boolClassicalMatrix.designated = {true} := rfl

/-- The carrier of `boolClassicalMatrix` is finite. -/
instance instFiniteBoolClassicalMatrix : Finite boolClassicalMatrix :=
  inferInstanceAs (Finite Bool)

/-- Entailment in `boolClassicalMatrix` expressed directly over `Var → Bool` valuations. -/
theorem boolClassicalMatrix_entails {Var : Type uV} {Γ : Set (classicalPropLang.Term Var)}
    {φ : classicalPropLang.Term Var} :
    boolClassicalMatrix.Entails Γ φ ↔
      ∀ v : Var → Bool, (∀ γ ∈ Γ, γ.realize v = true) → φ.realize v = true := Iff.rfl

/-- Theoremhood in `boolClassicalMatrix.logic Var` expressed over `Var → Bool` valuations. -/
theorem boolClassicalMatrix_isTheorem {Var : Type uV} {φ : classicalPropLang.Term Var} :
    (boolClassicalMatrix.logic Var).IsTheorem φ ↔ ∀ v : Var → Bool, φ.realize v = true := by
  change (boolClassicalMatrix.logic Var).Entails ∅ φ ↔ _
  rw [LogicalMatrix.logic_entails, boolClassicalMatrix_entails]; simp

/-- Classical propositional logic over any variable type `Var` is finitary. -/
theorem isFinitary_boolClassicalLogic (Var : Type uV) :
    (boolClassicalMatrix.logic Var).IsFinitary := boolClassicalMatrix.isFinitary_logic Var

/-- Classical propositional logic over `ℕ` is finitary. -/
theorem isFinitary_boolClassicalLogic_nat : (boolClassicalMatrix.logic ℕ).IsFinitary :=
  isFinitary_boolClassicalLogic ℕ

/-- No propositional variable `Term.var x` is a theorem of `boolClassicalMatrix.logic Var`. -/
theorem not_isTheorem_var_boolClassicalLogic {Var : Type uV} (x : Var) :
    ¬ (boolClassicalMatrix.logic Var).IsTheorem (Term.var x) := by
  rw [boolClassicalMatrix_isTheorem]; exact fun h ↦ Bool.false_ne_true (h fun _ ↦ false)

/-- Variable `Term.var 0` is not a theorem of `boolClassicalMatrix.logic ℕ`. -/
theorem not_isTheorem_var_zero_boolClassicalLogic :
    ¬ (boolClassicalMatrix.logic ℕ).IsTheorem (Term.var 0) :=
  not_isTheorem_var_boolClassicalLogic 0

/-- Classical propositional logic over any nonempty variable type `Var` is nontrivial. -/
theorem isNontrivial_boolClassicalLogic {Var : Type uV} [h : Nonempty Var] :
    (boolClassicalMatrix.logic Var).IsNontrivial :=
  let ⟨x⟩ := h; ⟨∅, Term.var x, not_isTheorem_var_boolClassicalLogic x⟩

/-- Classical propositional logic over `ℕ` is nontrivial. -/
theorem isNontrivial_boolClassicalLogic_nat : (boolClassicalMatrix.logic ℕ).IsNontrivial :=
  isNontrivial_boolClassicalLogic

/-- Excluded middle `φ ∨ ¬φ` is a theorem of `boolClassicalMatrix.logic Var` for every `φ`. -/
theorem isTheorem_em_boolClassicalLogic {Var : Type uV} (φ : classicalPropLang.Term Var) :
    (boolClassicalMatrix.logic Var).IsTheorem (classicalOr φ (classicalNeg φ)) := by
  rw [boolClassicalMatrix_isTheorem]; intro v
  rw [realize_bool_classicalOr, realize_bool_classicalNeg]; cases φ.realize v <;> rfl

/-- Excluded middle `x₀ ∨ ¬x₀` is a theorem of `boolClassicalMatrix.logic ℕ`. -/
theorem isTheorem_var_or_neg_boolClassicalLogic :
    (boolClassicalMatrix.logic ℕ).IsTheorem
      (classicalOr (Term.var 0) (classicalNeg (Term.var 0))) :=
  isTheorem_em_boolClassicalLogic (Term.var 0)

/-- Singleton `{¬x₀ ∨ x₁}` witnesses the DDT for `boolClassicalMatrix.logic Var`. -/
theorem hasDDTWith_boolClassicalLogic (Var : Type uV) :
    (boolClassicalMatrix.logic Var).HasDDTWith {classicalImp (Term.var 0) (Term.var 1)} := by
  intro Γ φ ψ
  have hpair : substPair (classicalImp (Term.var 0) (Term.var 1)) φ ψ = classicalImp φ ψ := by
    rw [substPair_def, subst_classicalImp]; rfl
  rw [substPairSet_singleton, hpair, VarSententialLogic.entailsSet_singleton,
    LogicalMatrix.logic_entails, LogicalMatrix.logic_entails,
    boolClassicalMatrix_entails, boolClassicalMatrix_entails]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [realize_bool_classicalImp]; cases hφ : φ.realize v
    · rfl
    · have hψ : ψ.realize v = true := h v fun γ hγ ↦
        (Set.mem_insert_iff.mp hγ).elim (fun e ↦ e ▸ hφ) (hv γ)
      rw [hψ]; rfl
  · have hφ : φ.realize v = true := hv φ (Set.mem_insert φ Γ)
    have himp : (classicalImp φ ψ).realize v = true :=
      h v fun γ hγ ↦ hv γ (Set.mem_insert_of_mem φ hγ)
    rw [realize_bool_classicalImp, hφ] at himp; exact himp

/-- Classical propositional logic over any variable type `Var` satisfies `HasFiniteDDT`. -/
theorem hasFiniteDDT_boolClassicalLogic (Var : Type uV) :
    (boolClassicalMatrix.logic Var).HasFiniteDDT :=
  ⟨{classicalImp (Term.var 0) (Term.var 1)}, by simpa using hasDDTWith_boolClassicalLogic Var⟩

/-- Classical propositional logic over `ℕ` satisfies `HasFiniteDDT`. -/
theorem hasFiniteDDT_boolClassicalLogic_nat : (boolClassicalMatrix.logic ℕ).HasFiniteDDT :=
  hasFiniteDDT_boolClassicalLogic ℕ

/-- Pair `{x₀, ¬x₀}` is an antitheorem of `boolClassicalMatrix.logic ℕ` at every `w`. -/
theorem isAntitheoremAt_var_and_neg_boolClassicalLogic :
    (boolClassicalMatrix.logic ℕ).IsAntitheoremAt.{0, 0, 0, w}
      {Term.var 0, classicalNeg (Term.var 0)} := by
  intro M hne hmod v
  have hexp : (boolClassicalMatrix.logic ℕ).Entails
      {Term.var 0, classicalNeg (Term.var 0)} (Term.var 1) := by
    rw [LogicalMatrix.logic_entails, boolClassicalMatrix_entails]; intro u hu
    have h₀ : u 0 = true := hu (Term.var 0) (Set.mem_insert _ _)
    have h₁ : (!u 0) = true := by
      simpa [realize_bool_classicalNeg] using hu (classicalNeg (Term.var 0)) (by simp)
    rw [h₀] at h₁; cases h₁
  have hnot_univ : ∃ a : M, a ∉ M.designated := by
    by_contra hall; push Not at hall; exact hne (Set.eq_univ_of_forall hall)
  rcases hnot_univ with ⟨a, ha⟩
  let v' : ℕ → M := fun n ↦ match n with | 0 => v 0 | _ + 1 => a
  have hneg_eq : (classicalNeg (Term.var 0 : classicalPropLang.Term ℕ)).realize v' =
      (classicalNeg (Term.var 0 : classicalPropLang.Term ℕ)).realize v := by
    rw [classicalNeg_def, Term.realize_functions_apply₁, Term.realize_functions_apply₁]; rfl
  by_contra hboth; push Not at hboth
  have hv' : ∀ γ ∈ ({Term.var 0, classicalNeg (Term.var 0)} : Set (classicalPropLang.Term ℕ)),
      γ.realize v' ∈ M.designated := fun γ hγ ↦ by
    rcases Set.mem_insert_iff.mp hγ with rfl | hγ
    · exact hboth (Term.var 0) (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hγ, hneg_eq]
      exact hboth (classicalNeg (Term.var 0)) (by simp)
  exact ha (hmod hexp v' hv')

end FirstOrder.Language
