module

public import PaperLib.Logic.Modal.ScottMontague
public import Mathlib.Data.Finset.Basic

/-!
# Neighborhood Frames, Models, Operations, and Frame Correspondence

This module develops Scott–Montague neighborhood semantics for classical unimodal propositional
logic over an arbitrary propositional-variable type $K$ and an arbitrary world carrier $W$
(equipped with `[Nonempty W]` where frames are required to be nonempty), factoring syntactic
abbreviations, simultaneous substitution, and pointwise neighborhood semantics onto
`PaperLib.Logic.Modal.ScottMontague`:

- **Neighborhood frames and models**: a neighborhood frame is given by a global necessity operator
  $\Box : \mathcal{P}(W) \to \mathcal{P}(W)$ (`NeighborhoodFrame W`), together with the canonical
  equivalence `NeighborhoodFrame.equivLocal` between global box operators $\mathcal{P}(W) \to
  \mathcal{P}(W)$ and local neighborhood functions $W \to \mathcal{P}(\mathcal{P}(W))$.
- **Truth sets, satisfaction, validity, and logical consequence**: recursive neighborhood truth
  sets `ModalFormula.nbhdTruthSet` (definitional alias of `ModalFormula.smTruthSet F.toLocal`),
  pointwise satisfaction `ModalFormula.NbhdSatisfies`, frame validity
  `ModalFormula.NbhdValidOnFrame`, class-based local logical consequence `ModalFormula.NbhdEntails`,
  and finite-frame determination.
- **Frame properties and correspondence**: reflexivity (`NeighborhoodFrame.IsReflexive`),
  regularity (`NeighborhoodFrame.IsRegular`), monotonicity (`NeighborhoodFrame.IsMonotonic`),
  and transitivity (`NeighborhoodFrame.IsTransitive`), finite-intersection regularity, and exact
  frame correspondence for the axioms $\mathrm{T}$, $\mathrm{C}$, $\mathrm{M}$, and $4$.
- **Frame closures**: supplementation (`NeighborhoodFrame.supplement`), intersection closure
  (`NeighborhoodFrame.interClosure`), and their commuting composition
  (`NeighborhoodFrame.rmClosure`) together with preservation of reflexivity, regularity,
  monotonicity, and transitivity.

## Main declarations

- `NeighborhoodFrame`, `NeighborhoodFrame.toLocal`, `NeighborhoodFrame.ofLocal`,
  `NeighborhoodFrame.equivLocal`: Scott–Montague neighborhood frames and global/local bijection.
- `ModalFormula.nbhdTruthSet`, `ModalFormula.NbhdSatisfies`, `ModalFormula.NbhdValidInModel`,
  `ModalFormula.NbhdValidOnFrame`, `ModalFormula.NbhdEntails`: neighborhood semantics.
- `ModalFormula.subst`: simultaneous formula substitution $\overline{\sigma}$ and substitution
  lemma `ModalFormula.nbhdTruthSet_subst`.
- `NeighborhoodFrame.IsReflexive`, `NeighborhoodFrame.IsRegular`, `NeighborhoodFrame.IsMonotonic`,
  `NeighborhoodFrame.IsTransitive`, `NeighborhoodFrame.IsRegular.biInter_subset`,
  `NeighborhoodFrame.IsRegular.iInter_fin_subset`: frame properties and finite-intersection
  regularity.
- `NeighborhoodFrame.isReflexive_iff_valid_axiomT`,
  `NeighborhoodFrame.isRegular_iff_valid_axiomC`,
  `NeighborhoodFrame.isMonotonic_iff_valid_axiomM`,
  `NeighborhoodFrame.isTransitive_iff_valid_axiomFour`: modal frame correspondence.
- `NeighborhoodFrame.supplement`, `NeighborhoodFrame.interClosure`,
  `NeighborhoodFrame.rmClosure`, `NeighborhoodFrame.supplement_interClosure_eq`: supplementation,
  intersection closure, rm-closure, and property preservation.

## References

* Kirill Kopnev (2023), The Finite Model Property of Some Non-normal Modal Logics with the
  Transitivity Axiom, arXiv:2305.08605 (CC-BY-4.0) — originating paper whose system selection
  (S04, EMC4, EK4), separating results (EK4 != EMC4), rm-closure, and operator packaging are
  directly mirrored.
* Eric Pacuit (2017), Neighborhood Semantics for Modal Logic, Springer,
  doi:10.1007/978-3-319-67149-9 — modern monograph for neighborhood frames, supplementation,
  intersection closure, minimal filtrations, and canonical neighborhood models.
* Brian F. Chellas (1980), Modal Logic: An Introduction, Cambridge University Press — classical
  textbook for systems E, EM, EC, ET, and minimal/supplemented canonical neighborhood models.
* Timothy J. Surendonk (1997), Canonicity for intensional logics without iterative axioms,
  Journal of Philosophical Logic 26(4):391-409 — foundational completeness background explicitly
  motivating Kopnev's paper.
-/

public section

universe u w

/-! ### Formula Abbreviations and Simultaneous Substitution -/

namespace ModalFormula

variable {K : Type u}

/-- Derived material implication $\varphi \to \psi := (\neg \varphi) \lor \psi$
(definitional alias of `ModalFormula.imp`). -/
@[expose] def nbhdImp (φ ψ : ModalFormula K) : ModalFormula K := φ.imp ψ

/-- Definitional expansion of `ModalFormula.nbhdImp`. -/
lemma nbhdImp_def (φ ψ : ModalFormula K) : φ.nbhdImp ψ = φ.neg.or ψ := rfl

/-- `ModalFormula.nbhdImp` coincides with `ModalFormula.imp`. -/
theorem nbhdImp_eq_imp (φ ψ : ModalFormula K) : φ.nbhdImp ψ = φ.imp ψ := rfl

/-- Derived material biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land
(\psi \to \varphi)$ (definitional alias of `ModalFormula.biff`). -/
@[expose] def iff (φ ψ : ModalFormula K) : ModalFormula K := φ.biff ψ

/-- Definitional expansion of `ModalFormula.iff`. -/
lemma iff_def (φ ψ : ModalFormula K) : φ.iff ψ = (φ.nbhdImp ψ).and (ψ.nbhdImp φ) := rfl

/-- `ModalFormula.iff` coincides with `ModalFormula.biff`. -/
theorem iff_eq_biff (φ ψ : ModalFormula K) : φ.iff ψ = φ.biff ψ := rfl

/-- Simultaneous substitution $\overline{\sigma}(\varphi)$ extending `σ : K → ModalFormula K`
recursively to all modal formulas (definitional alias of `ModalFormula.bindVar`). -/
@[expose] def subst (σ : K → ModalFormula K) : ModalFormula K → ModalFormula K := bindVar σ

/-- Structural match expansion of `ModalFormula.subst`. -/
lemma subst_def (σ : K → ModalFormula K) (φ : ModalFormula K) :
    φ.subst σ = match φ with
      | .var k => σ k | .top => .top | .bot => .bot
      | .and ψ χ => (ψ.subst σ).and (χ.subst σ)
      | .or ψ χ => (ψ.subst σ).or (χ.subst σ)
      | .neg ψ => (ψ.subst σ).neg | .box ψ => (ψ.subst σ).box
      | .dia ψ => (ψ.subst σ).dia := by cases φ <;> rfl

/-- `ModalFormula.subst` coincides with `ModalFormula.bindVar`. -/
theorem subst_eq_bindVar (σ : K → ModalFormula K) (φ : ModalFormula K) :
    φ.subst σ = φ.bindVar σ := rfl

/-- Substitution on a propositional variable returns `σ k`. -/
@[simp, grind =] theorem subst_var (σ : K → ModalFormula K) (k : K) :
    (var k).subst σ = σ k := rfl

/-- Substitution fixes $\top$. -/
@[simp, grind =] theorem subst_top (σ : K → ModalFormula K) :
    (top : ModalFormula K).subst σ = .top := rfl

/-- Substitution fixes $\bot$. -/
@[simp, grind =] theorem subst_bot (σ : K → ModalFormula K) :
    (bot : ModalFormula K).subst σ = .bot := rfl

/-- Substitution commutes with conjunction. -/
@[simp, grind =] theorem subst_and (σ : K → ModalFormula K) (φ ψ : ModalFormula K) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := rfl

/-- Substitution commutes with disjunction. -/
@[simp, grind =] theorem subst_or (σ : K → ModalFormula K) (φ ψ : ModalFormula K) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := rfl

/-- Substitution commutes with negation. -/
@[simp, grind =] theorem subst_neg (σ : K → ModalFormula K) (φ : ModalFormula K) :
    φ.neg.subst σ = (φ.subst σ).neg := rfl

/-- Substitution commutes with necessity $\Box$. -/
@[simp, grind =] theorem subst_box (σ : K → ModalFormula K) (φ : ModalFormula K) :
    φ.box.subst σ = (φ.subst σ).box := rfl

/-- Substitution commutes with possibility $\Diamond$. -/
@[simp, grind =] theorem subst_dia (σ : K → ModalFormula K) (φ : ModalFormula K) :
    φ.dia.subst σ = (φ.subst σ).dia := rfl

/-- Substitution commutes with derived implication. -/
@[simp, grind =] theorem subst_nbhdImp (σ : K → ModalFormula K) (φ ψ : ModalFormula K) :
    (φ.nbhdImp ψ).subst σ = (φ.subst σ).nbhdImp (ψ.subst σ) := rfl

/-- Substitution commutes with derived biconditional. -/
@[simp, grind =] theorem subst_iff (σ : K → ModalFormula K) (φ ψ : ModalFormula K) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := rfl

/-- Substitution by `ModalFormula.var` is the identity map. -/
@[simp] theorem subst_id (φ : ModalFormula K) : φ.subst var = φ := bindVar_var_left φ

/-- Composition law for simultaneous substitutions. -/
theorem subst_comp (τ σ : K → ModalFormula K) (φ : ModalFormula K) :
    (φ.subst σ).subst τ = φ.subst (fun k ↦ (σ k).subst τ) := bindVar_comp σ τ φ

/-- Predicate asserting that a modal formula contains no propositional variables. -/
@[expose] def IsVarFree : ModalFormula K → Prop
  | .var _ => False
  | .top => True
  | .bot => True
  | .and φ ψ => φ.IsVarFree ∧ ψ.IsVarFree
  | .or φ ψ => φ.IsVarFree ∧ ψ.IsVarFree
  | .neg φ => φ.IsVarFree
  | .box φ => φ.IsVarFree
  | .dia φ => φ.IsVarFree

/-- Definitional match expansion of `ModalFormula.IsVarFree`. -/
lemma isVarFree_def (φ : ModalFormula K) :
    φ.IsVarFree = match φ with
      | .var _ => False | .top => True | .bot => True
      | .and ψ χ => ψ.IsVarFree ∧ χ.IsVarFree
      | .or ψ χ => ψ.IsVarFree ∧ χ.IsVarFree
      | .neg ψ => ψ.IsVarFree | .box ψ => ψ.IsVarFree | .dia ψ => ψ.IsVarFree := by
  cases φ <;> rfl

/-- A propositional variable is not variable-free. -/
@[simp] theorem not_isVarFree_var (k : K) : ¬ (var k).IsVarFree := id

/-- $\top$ is variable-free. -/
@[simp] theorem isVarFree_top : (top : ModalFormula K).IsVarFree := trivial

/-- $\bot$ is variable-free. -/
@[simp] theorem isVarFree_bot : (bot : ModalFormula K).IsVarFree := trivial

/-- Conjunction is variable-free iff both conjuncts are variable-free. -/
@[simp] theorem isVarFree_and {φ ψ : ModalFormula K} :
    (φ.and ψ).IsVarFree ↔ φ.IsVarFree ∧ ψ.IsVarFree := Iff.rfl

/-- Disjunction is variable-free iff both disjuncts are variable-free. -/
@[simp] theorem isVarFree_or {φ ψ : ModalFormula K} :
    (φ.or ψ).IsVarFree ↔ φ.IsVarFree ∧ ψ.IsVarFree := Iff.rfl

/-- Negation is variable-free iff its body is variable-free. -/
@[simp] theorem isVarFree_neg {φ : ModalFormula K} : φ.neg.IsVarFree ↔ φ.IsVarFree := Iff.rfl

/-- Necessity is variable-free iff its body is variable-free. -/
@[simp] theorem isVarFree_box {φ : ModalFormula K} : φ.box.IsVarFree ↔ φ.IsVarFree := Iff.rfl

/-- Possibility is variable-free iff its body is variable-free. -/
@[simp] theorem isVarFree_dia {φ : ModalFormula K} : φ.dia.IsVarFree ↔ φ.IsVarFree := Iff.rfl

/-- Substitution leaves every variable-free formula unchanged. -/
theorem subst_eq_self_of_isVarFree {φ : ModalFormula K} (hφ : φ.IsVarFree)
    (σ : K → ModalFormula K) : φ.subst σ = φ := by
  induction φ with
  | var _ => exact False.elim hφ
  | top | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁ hφ.1, ih₂ hφ.2]
  | neg _ ih | box _ ih | dia _ ih => simp [ih hφ]

end ModalFormula

/-! ### Neighborhood Frames and Global/Local Equivalence -/

/-- A Scott–Montague neighborhood frame on a world carrier `W`, presented globally via the
necessity operator $\bm{\Box} : \mathcal{P}(W) \to \mathcal{P}(W)$. -/
@[ext]
structure NeighborhoodFrame (W : Type w) where
  /-- Global necessity operator $\bm{\Box} : \mathcal{P}(W) \to \mathcal{P}(W)$. -/
  box : Set W → Set W

namespace NeighborhoodFrame

variable {W : Type w}

/-- Local neighborhood function $N(w) = \{X \subseteq W \mid w \in \bm{\Box} X\}$ associated with
a global neighborhood frame. -/
@[expose] def toLocal (F : NeighborhoodFrame W) (w : W) : Set (Set W) := {X : Set W | w ∈ F.box X}

/-- Definitional expansion of `NeighborhoodFrame.toLocal`. -/
lemma toLocal_def (F : NeighborhoodFrame W) (w : W) :
    F.toLocal w = {X : Set W | w ∈ F.box X} := rfl

/-- Membership characterization for `NeighborhoodFrame.toLocal`. -/
@[simp, grind =] theorem mem_toLocal_iff {F : NeighborhoodFrame W} {w : W} {X : Set W} :
    X ∈ F.toLocal w ↔ w ∈ F.box X := Iff.rfl

/-- Global neighborhood frame $\bm{\Box} X = \{w \in W \mid X \in N(w)\}$ induced by a local
neighborhood function $N : W \to \mathcal{P}(\mathcal{P}(W))$. -/
@[expose] def ofLocal (N : W → Set (Set W)) : NeighborhoodFrame W where
  box X := {w : W | X ∈ N w}

/-- Definitional expansion of `NeighborhoodFrame.ofLocal`. -/
lemma ofLocal_def (N : W → Set (Set W)) : ofLocal N = ⟨fun X ↦ {w : W | X ∈ N w}⟩ := rfl

/-- Membership characterization for `(ofLocal N).box`. -/
@[simp, grind =] theorem mem_ofLocal_box_iff {N : W → Set (Set W)} {X : Set W} {w : W} :
    w ∈ (ofLocal N).box X ↔ X ∈ N w := Iff.rfl

/-- Recovering a neighborhood frame from its local neighborhood function yields the same frame. -/
@[simp] theorem ofLocal_toLocal (F : NeighborhoodFrame W) : ofLocal F.toLocal = F := rfl

/-- Converting `ofLocal N` back to a local neighborhood function yields `N`. -/
@[simp] theorem toLocal_ofLocal (N : W → Set (Set W)) : (ofLocal N).toLocal = N := rfl

/-- Canonical bijection between global neighborhood frames `NeighborhoodFrame W` and local
neighborhood functions `W → Set (Set W)`. -/
@[expose] def equivLocal (W : Type w) : NeighborhoodFrame W ≃ (W → Set (Set W)) where
  toFun := toLocal
  invFun := ofLocal
  left_inv := ofLocal_toLocal
  right_inv := toLocal_ofLocal

/-- Forward application of `NeighborhoodFrame.equivLocal`. -/
@[simp, grind =] theorem equivLocal_apply (F : NeighborhoodFrame W) :
    equivLocal W F = F.toLocal := rfl

/-- Inverse application of `NeighborhoodFrame.equivLocal`. -/
@[simp, grind =] theorem equivLocal_symm_apply (N : W → Set (Set W)) :
    (equivLocal W).symm N = ofLocal N := rfl

/-- Every Kripke accessibility relation `R : SetRel W W` induces a neighborhood frame via its
relational core `fun X ↦ R.core X`. -/
@[expose] def ofSetRel (R : SetRel W W) : NeighborhoodFrame W where
  box X := R.core X

/-- Definitional expansion of `NeighborhoodFrame.ofSetRel`. -/
lemma ofSetRel_def (R : SetRel W W) : ofSetRel R = ⟨fun X ↦ R.core X⟩ := rfl

/-- Membership characterization for `(ofSetRel R).box`. -/
@[simp, grind =] theorem mem_ofSetRel_box_iff {R : SetRel W W} {X : Set W} {w : W} :
    w ∈ (ofSetRel R).box X ↔ ∀ v : W, (w, v) ∈ R → v ∈ X := Iff.rfl

/-- The local neighborhood function of `ofSetRel R` coincides with `SetRel.toNbhd R`. -/
theorem toLocal_ofSetRel (R : SetRel W W) : (ofSetRel R).toLocal = R.toNbhd := rfl

/-- Transport of a neighborhood frame along a bijection `e : W₁ ≃ W₂`. -/
@[expose] def mapEquiv {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁) :
    NeighborhoodFrame W₂ where
  box X := e '' F.box (e ⁻¹' X)

/-- Definitional expansion of `NeighborhoodFrame.mapEquiv`. -/
lemma mapEquiv_def {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁) :
    F.mapEquiv e = ⟨fun X ↦ e '' F.box (e ⁻¹' X)⟩ := rfl

/-- Membership characterization for `(F.mapEquiv e).box`. -/
@[simp, grind =] theorem mem_mapEquiv_box_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂)
    (F : NeighborhoodFrame W₁) (X : Set W₂) (w : W₂) :
    w ∈ (F.mapEquiv e).box X ↔ e.symm w ∈ F.box (e ⁻¹' X) := by
  constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro h; exact ⟨e.symm w, h, e.apply_symm_apply w⟩

end NeighborhoodFrame

/-! ### Neighborhood Semantics, Validity, and Logical Consequence -/

namespace ModalFormula

variable {K : Type u} {W : Type w}

/-- Recursive truth set $|\varphi|_M \subseteq W$ of a modal formula $\varphi$ in the neighborhood
model $(F, V)$, interpreting $\Diamond \varphi$ dually as $\neg \Box \neg \varphi$ (definitional
alias of `ModalFormula.smTruthSet F.toLocal`). -/
@[expose] def nbhdTruthSet (F : NeighborhoodFrame W) (V : K → Set W) (φ : ModalFormula K) : Set W :=
  φ.smTruthSet F.toLocal V

/-- Structural match expansion of `ModalFormula.nbhdTruthSet`. -/
lemma nbhdTruthSet_def (F : NeighborhoodFrame W) (V : K → Set W) (φ : ModalFormula K) :
    φ.nbhdTruthSet F V = match φ with
      | .var k => V k | .top => Set.univ | .bot => ∅
      | .and ψ χ => ψ.nbhdTruthSet F V ∩ χ.nbhdTruthSet F V
      | .or ψ χ => ψ.nbhdTruthSet F V ∪ χ.nbhdTruthSet F V
      | .neg ψ => (ψ.nbhdTruthSet F V)ᶜ
      | .box ψ => F.box (ψ.nbhdTruthSet F V)
      | .dia ψ => (F.box (ψ.nbhdTruthSet F V)ᶜ)ᶜ := by cases φ <;> rfl

/-- `ModalFormula.nbhdTruthSet` coincides with `ModalFormula.smTruthSet F.toLocal`. -/
theorem nbhdTruthSet_eq_smTruthSet (F : NeighborhoodFrame W) (V : K → Set W) (φ : ModalFormula K) :
    φ.nbhdTruthSet F V = φ.smTruthSet F.toLocal V := rfl

/-- Truth set of a propositional variable. -/
@[simp, grind =] theorem nbhdTruthSet_var (F : NeighborhoodFrame W) (V : K → Set W) (k : K) :
    (var k).nbhdTruthSet F V = V k := rfl

/-- Truth set of $\top$ is `Set.univ`. -/
@[simp, grind =] theorem nbhdTruthSet_top (F : NeighborhoodFrame W) (V : K → Set W) :
    (top : ModalFormula K).nbhdTruthSet F V = Set.univ := rfl

/-- Truth set of $\bot$ is `∅`. -/
@[simp, grind =] theorem nbhdTruthSet_bot (F : NeighborhoodFrame W) (V : K → Set W) :
    (bot : ModalFormula K).nbhdTruthSet F V = ∅ := rfl

/-- Truth set of conjunction is intersection. -/
@[simp, grind =] theorem nbhdTruthSet_and (F : NeighborhoodFrame W) (V : K → Set W)
    (φ ψ : ModalFormula K) :
    (φ.and ψ).nbhdTruthSet F V = φ.nbhdTruthSet F V ∩ ψ.nbhdTruthSet F V := rfl

/-- Truth set of disjunction is union. -/
@[simp, grind =] theorem nbhdTruthSet_or (F : NeighborhoodFrame W) (V : K → Set W)
    (φ ψ : ModalFormula K) :
    (φ.or ψ).nbhdTruthSet F V = φ.nbhdTruthSet F V ∪ ψ.nbhdTruthSet F V := rfl

/-- Truth set of negation is complement. -/
@[simp, grind =] theorem nbhdTruthSet_neg (F : NeighborhoodFrame W) (V : K → Set W)
    (φ : ModalFormula K) : φ.neg.nbhdTruthSet F V = (φ.nbhdTruthSet F V)ᶜ := rfl

/-- Truth set of $\Box \varphi$ is `F.box (φ.nbhdTruthSet F V)`. -/
@[simp, grind =] theorem nbhdTruthSet_box (F : NeighborhoodFrame W) (V : K → Set W)
    (φ : ModalFormula K) : φ.box.nbhdTruthSet F V = F.box (φ.nbhdTruthSet F V) := rfl

/-- Truth set of $\Diamond \varphi$ is `(F.box (φ.nbhdTruthSet F V)ᶜ)ᶜ`. -/
@[simp, grind =] theorem nbhdTruthSet_dia (F : NeighborhoodFrame W) (V : K → Set W)
    (φ : ModalFormula K) : φ.dia.nbhdTruthSet F V = (F.box (φ.nbhdTruthSet F V)ᶜ)ᶜ := rfl

/-- Truth set of derived implication $\varphi \to \psi$. -/
@[simp, grind =] theorem nbhdTruthSet_nbhdImp (F : NeighborhoodFrame W) (V : K → Set W)
    (φ ψ : ModalFormula K) :
    (φ.nbhdImp ψ).nbhdTruthSet F V = (φ.nbhdTruthSet F V)ᶜ ∪ ψ.nbhdTruthSet F V := rfl

/-- Truth set of a variable-free formula does not depend on the valuation. -/
theorem nbhdTruthSet_eq_of_isVarFree (F : NeighborhoodFrame W) (V₁ V₂ : K → Set W)
    {φ : ModalFormula K} (hφ : φ.IsVarFree) :
    φ.nbhdTruthSet F V₁ = φ.nbhdTruthSet F V₂ := by
  induction φ with
  | var _ => exact False.elim hφ
  | top | bot => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁ hφ.1, ih₂ hφ.2]
  | or _ _ ih₁ ih₂ => simp [ih₁ hφ.1, ih₂ hφ.2]
  | neg _ ih | box _ ih | dia _ ih => simp [ih hφ]

/-- Substitution lemma for neighborhood truth sets: evaluating $\overline{\sigma}(\varphi)$ under
$V$ equals evaluating $\varphi$ under the induced valuation $k \mapsto |\sigma(k)|_{F, V}$. -/
theorem nbhdTruthSet_subst (F : NeighborhoodFrame W) (V : K → Set W) (σ : K → ModalFormula K)
    (φ : ModalFormula K) :
    (φ.subst σ).nbhdTruthSet F V = φ.nbhdTruthSet F (fun k ↦ (σ k).nbhdTruthSet F V) :=
  smTruthSet_bindVar σ φ

/-- Neighborhood truth sets on `NeighborhoodFrame.ofSetRel R` coincide with Kripke truth sets. -/
theorem nbhdTruthSet_ofSetRel (R : SetRel W W) (V : K → Set W) (φ : ModalFormula K) :
    φ.nbhdTruthSet (NeighborhoodFrame.ofSetRel R) V = φ.truthSet R V := by
  rw [nbhdTruthSet_eq_smTruthSet, NeighborhoodFrame.toLocal_ofSetRel, smTruthSet_toNbhd]

/-- Pointwise satisfaction $(F, V), w \models \varphi$ in a neighborhood model (definitional alias
of `ModalFormula.SmSatisfies F.toLocal`). -/
@[expose] def NbhdSatisfies (F : NeighborhoodFrame W) (V : K → Set W) (w : W)
    (φ : ModalFormula K) : Prop :=
  φ.SmSatisfies F.toLocal V w

/-- Definitional expansion of `ModalFormula.NbhdSatisfies`. -/
lemma nbhdSatisfies_def (F : NeighborhoodFrame W) (V : K → Set W) (w : W) (φ : ModalFormula K) :
    φ.NbhdSatisfies F V w = (w ∈ φ.nbhdTruthSet F V) := rfl

/-- Membership characterization of `ModalFormula.NbhdSatisfies`. -/
lemma nbhdSatisfies_iff {F : NeighborhoodFrame W} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    φ.NbhdSatisfies F V w ↔ w ∈ φ.nbhdTruthSet F V := Iff.rfl

/-- `ModalFormula.NbhdSatisfies` coincides with `ModalFormula.SmSatisfies F.toLocal`. -/
theorem nbhdSatisfies_iff_smSatisfies {F : NeighborhoodFrame W} {V : K → Set W} {w : W}
    {φ : ModalFormula K} : φ.NbhdSatisfies F V w ↔ φ.SmSatisfies F.toLocal V w := Iff.rfl

/-- Satisfaction clause for propositional variables. -/
@[simp, grind =] theorem nbhdSatisfies_var {F : NeighborhoodFrame W} {V : K → Set W} {w : W}
    {k : K} : (var k).NbhdSatisfies F V w ↔ w ∈ V k := Iff.rfl

/-- Satisfaction clause for $\top$. -/
@[simp] theorem nbhdSatisfies_top (F : NeighborhoodFrame W) (V : K → Set W) (w : W) :
    (top : ModalFormula K).NbhdSatisfies F V w := trivial

/-- Satisfaction clause for $\bot$. -/
@[simp] theorem nbhdSatisfies_bot (F : NeighborhoodFrame W) (V : K → Set W) (w : W) :
    ¬ (bot : ModalFormula K).NbhdSatisfies F V w := id

/-- Satisfaction clause for conjunction. -/
@[simp, grind =] theorem nbhdSatisfies_and {F : NeighborhoodFrame W} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    (φ.and ψ).NbhdSatisfies F V w ↔ φ.NbhdSatisfies F V w ∧ ψ.NbhdSatisfies F V w := Iff.rfl

/-- Satisfaction clause for disjunction. -/
@[simp, grind =] theorem nbhdSatisfies_or {F : NeighborhoodFrame W} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    (φ.or ψ).NbhdSatisfies F V w ↔ φ.NbhdSatisfies F V w ∨ ψ.NbhdSatisfies F V w := Iff.rfl

/-- Satisfaction clause for negation. -/
@[simp, grind =] theorem nbhdSatisfies_neg {F : NeighborhoodFrame W} {V : K → Set W} {w : W}
    {φ : ModalFormula K} : φ.neg.NbhdSatisfies F V w ↔ ¬ φ.NbhdSatisfies F V w := Iff.rfl

/-- Satisfaction clause for necessity $\Box \varphi$. -/
@[simp, grind =] theorem nbhdSatisfies_box {F : NeighborhoodFrame W} {V : K → Set W} {w : W}
    {φ : ModalFormula K} : φ.box.NbhdSatisfies F V w ↔ w ∈ F.box (φ.nbhdTruthSet F V) := Iff.rfl

/-- Satisfaction clause for possibility $\Diamond \varphi$. -/
@[simp, grind =] theorem nbhdSatisfies_dia {F : NeighborhoodFrame W} {V : K → Set W} {w : W}
    {φ : ModalFormula K} :
    φ.dia.NbhdSatisfies F V w ↔ w ∉ F.box (φ.nbhdTruthSet F V)ᶜ := Iff.rfl

/-- Satisfaction clause for derived implication. -/
@[simp, grind =] theorem nbhdSatisfies_nbhdImp {F : NeighborhoodFrame W} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    (φ.nbhdImp ψ).NbhdSatisfies F V w ↔ (φ.NbhdSatisfies F V w → ψ.NbhdSatisfies F V w) :=
  smSatisfies_imp

/-- Satisfaction clause for derived biconditional. -/
@[simp, grind =] theorem nbhdSatisfies_bicond {F : NeighborhoodFrame W} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    (φ.iff ψ).NbhdSatisfies F V w ↔ (φ.NbhdSatisfies F V w ↔ ψ.NbhdSatisfies F V w) :=
  smSatisfies_biff

/-- Transport of truth sets along a bijection `e : W₁ ≃ W₂`. -/
theorem nbhdTruthSet_mapEquiv {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁)
    (V : K → Set W₁) (φ : ModalFormula K) :
    φ.nbhdTruthSet (F.mapEquiv e) (fun k ↦ e '' V k) = e '' φ.nbhdTruthSet F V := by
  induction φ with
  | var _ => rfl
  | top => simp [Set.image_univ, e.surjective.range_eq]
  | bot => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_inter e.injective]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]
  | neg _ ih => simp [ih, Set.image_compl_eq e.bijective]
  | box _ ih =>
    ext w
    simp [ih, NeighborhoodFrame.mem_mapEquiv_box_iff, Set.preimage_image_eq _ e.injective]
  | dia _ ih =>
    ext w
    simp [ih, NeighborhoodFrame.mem_mapEquiv_box_iff, Set.preimage_image_eq _ e.injective]

/-- Model validity $(F, V) \models \varphi$ (definitional alias of
`ModalFormula.SmValidInModel F.toLocal`). -/
@[expose] def NbhdValidInModel (F : NeighborhoodFrame W) (V : K → Set W) (φ : ModalFormula K) :
    Prop :=
  ∀ w : W, φ.NbhdSatisfies F V w

/-- Definitional expansion of `ModalFormula.NbhdValidInModel`. -/
lemma nbhdValidInModel_def (F : NeighborhoodFrame W) (V : K → Set W) (φ : ModalFormula K) :
    φ.NbhdValidInModel F V = ∀ w : W, φ.NbhdSatisfies F V w := rfl

/-- `ModalFormula.NbhdValidInModel` coincides with `ModalFormula.SmValidInModel F.toLocal`. -/
theorem nbhdValidInModel_iff_smValidInModel {F : NeighborhoodFrame W} {V : K → Set W}
    {φ : ModalFormula K} : φ.NbhdValidInModel F V ↔ φ.SmValidInModel F.toLocal V := Iff.rfl

/-- Characterization of model validity as `φ.nbhdTruthSet F V = Set.univ`. -/
theorem nbhdValidInModel_iff_truthSet_eq_univ {F : NeighborhoodFrame W} {V : K → Set W}
    {φ : ModalFormula K} : φ.NbhdValidInModel F V ↔ φ.nbhdTruthSet F V = Set.univ := by
  simp [NbhdValidInModel, Set.eq_univ_iff_forall, nbhdSatisfies_iff]

/-- Frame validity $F \models \varphi$: for every valuation $V$, $|\varphi|_{F, V} = W$
(definitionally `ModalFormula.SmValidOnFrame F.toLocal`). -/
@[expose] def NbhdValidOnFrame (F : NeighborhoodFrame W) (φ : ModalFormula K) : Prop :=
  ∀ V : K → Set W, φ.NbhdValidInModel F V

/-- Definitional expansion of `ModalFormula.NbhdValidOnFrame`. -/
lemma nbhdValidOnFrame_def (F : NeighborhoodFrame W) (φ : ModalFormula K) :
    φ.NbhdValidOnFrame F = ∀ V : K → Set W, φ.NbhdValidInModel F V := rfl

/-- Unfolding characterization of `ModalFormula.NbhdValidOnFrame`. -/
@[simp, grind =] theorem nbhdValidOnFrame_iff {F : NeighborhoodFrame W} {φ : ModalFormula K} :
    φ.NbhdValidOnFrame F ↔ ∀ (V : K → Set W) (w : W), φ.NbhdSatisfies F V w := Iff.rfl

/-- `ModalFormula.NbhdValidOnFrame` coincides with `ModalFormula.SmValidOnFrame F.toLocal`. -/
theorem nbhdValidOnFrame_iff_smValidOnFrame {F : NeighborhoodFrame W} {φ : ModalFormula K} :
    φ.NbhdValidOnFrame F ↔ φ.SmValidOnFrame F.toLocal := Iff.rfl

/-- Frame validity is preserved by modus ponens. -/
theorem NbhdValidOnFrame.mp {F : NeighborhoodFrame W} {φ ψ : ModalFormula K}
    (himp : (φ.nbhdImp ψ).NbhdValidOnFrame F) (hφ : φ.NbhdValidOnFrame F) :
    ψ.NbhdValidOnFrame F := fun V w ↦ (nbhdSatisfies_nbhdImp.mp (himp V w)) (hφ V w)

/-- Frame validity is preserved by uniform substitution. -/
theorem NbhdValidOnFrame.subst {F : NeighborhoodFrame W} {φ : ModalFormula K}
    (hφ : φ.NbhdValidOnFrame F) (σ : K → ModalFormula K) : (φ.subst σ).NbhdValidOnFrame F := by
  intro V w
  rw [nbhdSatisfies_iff, nbhdTruthSet_subst]
  exact hφ (fun k ↦ (σ k).nbhdTruthSet F V) w

/-- Frame validity is preserved by congruence `(RE)`: if $F \models \varphi \leftrightarrow \psi$,
then $F \models \Box \varphi \leftrightarrow \Box \psi$. -/
theorem NbhdValidOnFrame.re {F : NeighborhoodFrame W} {φ ψ : ModalFormula K}
    (h : (φ.iff ψ).NbhdValidOnFrame F) : (φ.box.iff ψ.box).NbhdValidOnFrame F := by
  intro V w
  have heq : φ.nbhdTruthSet F V = ψ.nbhdTruthSet F V := by
    ext u; exact nbhdSatisfies_bicond.mp (h V u)
  rw [nbhdSatisfies_bicond, nbhdSatisfies_box, nbhdSatisfies_box, heq]

/-- Frame validity is invariant under bijections `e : W₁ ≃ W₂`. -/
theorem nbhdValidOnFrame_mapEquiv_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁)
    (φ : ModalFormula K) : φ.NbhdValidOnFrame (F.mapEquiv e) ↔ φ.NbhdValidOnFrame F := by
  constructor
  · intro h V w
    have := h (fun k ↦ e '' V k) (e w)
    rw [nbhdSatisfies_iff, nbhdTruthSet_mapEquiv] at this
    exact (e.injective.mem_set_image).mp this
  · intro h V w
    have hV : (fun k ↦ e '' (e ⁻¹' V k)) = V := by
      funext k; exact Set.image_preimage_eq _ e.surjective
    rw [nbhdSatisfies_iff, ← hV, nbhdTruthSet_mapEquiv]
    exact ⟨e.symm w, h (fun k ↦ e ⁻¹' V k) (e.symm w), e.apply_symm_apply w⟩

/-- Local logical consequence $\Gamma \models_{\mathbf{F}} \varphi$ with respect to a class
`P : ∀ (W : Type w) [Nonempty W], NeighborhoodFrame W → Prop` of nonempty neighborhood frames. -/
@[expose] def NbhdEntails (P : ∀ (W : Type w) [Nonempty W], NeighborhoodFrame W → Prop)
    (Γ : Set (ModalFormula K)) (φ : ModalFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (F : NeighborhoodFrame W), P W F →
    ∀ (V : K → Set W) (w : W), (∀ ψ ∈ Γ, ψ.NbhdSatisfies F V w) → φ.NbhdSatisfies F V w

/-- Definitional expansion of `ModalFormula.NbhdEntails`. -/
lemma nbhdEntails_def (P : ∀ (W : Type w) [Nonempty W], NeighborhoodFrame W → Prop)
    (Γ : Set (ModalFormula K)) (φ : ModalFormula K) :
    NbhdEntails P Γ φ =
      ∀ (W : Type w) [Nonempty W] (F : NeighborhoodFrame W), P W F →
        ∀ (V : K → Set W) (w : W), (∀ ψ ∈ Γ, ψ.NbhdSatisfies F V w) →
          φ.NbhdSatisfies F V w := rfl

/-- Characterization of `ModalFormula.NbhdEntails`. -/
@[simp, grind =] theorem nbhdEntails_iff
    {P : ∀ (W : Type w) [Nonempty W], NeighborhoodFrame W → Prop}
    {Γ : Set (ModalFormula K)} {φ : ModalFormula K} :
    NbhdEntails P Γ φ ↔
      ∀ (W : Type w) [Nonempty W] (F : NeighborhoodFrame W), P W F →
        ∀ (V : K → Set W) (w : W), (∀ ψ ∈ Γ, ψ.NbhdSatisfies F V w) →
          φ.NbhdSatisfies F V w := Iff.rfl

end ModalFormula

/-! ### Frame Properties and Correspondence -/

namespace NeighborhoodFrame

variable {W : Type w}

/-- A neighborhood frame $(W, \bm{\Box})$ is *reflexive* if $\bm{\Box} X \subseteq X$ for all
$X \subseteq W$. -/
@[expose] def IsReflexive (F : NeighborhoodFrame W) : Prop := ∀ X : Set W, F.box X ⊆ X

/-- Definitional expansion of `NeighborhoodFrame.IsReflexive`. -/
lemma isReflexive_def (F : NeighborhoodFrame W) :
    F.IsReflexive = ∀ X : Set W, F.box X ⊆ X := rfl

/-- Characterization of `NeighborhoodFrame.IsReflexive`. -/
@[simp, grind =] theorem isReflexive_iff {F : NeighborhoodFrame W} :
    F.IsReflexive ↔ ∀ X : Set W, F.box X ⊆ X := Iff.rfl

/-- A neighborhood frame $(W, \bm{\Box})$ is *regular* if $\bm{\Box} X \cap \bm{\Box} Y \subseteq
\bm{\Box}(X \cap Y)$ for all $X, Y \subseteq W$. -/
@[expose] def IsRegular (F : NeighborhoodFrame W) : Prop :=
  ∀ X Y : Set W, F.box X ∩ F.box Y ⊆ F.box (X ∩ Y)

/-- Definitional expansion of `NeighborhoodFrame.IsRegular`. -/
lemma isRegular_def (F : NeighborhoodFrame W) :
    F.IsRegular = ∀ X Y : Set W, F.box X ∩ F.box Y ⊆ F.box (X ∩ Y) := rfl

/-- Characterization of `NeighborhoodFrame.IsRegular`. -/
@[simp, grind =] theorem isRegular_iff {F : NeighborhoodFrame W} :
    F.IsRegular ↔ ∀ X Y : Set W, F.box X ∩ F.box Y ⊆ F.box (X ∩ Y) := Iff.rfl

/-- Regularity extends to every nonempty finite family of subsets:
$\bigcap_{i \in s} \bm{\Box} X_i \subseteq \bm{\Box}(\bigcap_{i \in s} X_i)$ for nonempty
`s : Finset ι`. -/
theorem IsRegular.biInter_subset {ι : Type*} {F : NeighborhoodFrame W} (hreg : F.IsRegular)
    {s : Finset ι} (hs : s.Nonempty) (X : ι → Set W) :
    (⋂ i ∈ s, F.box (X i)) ⊆ F.box (⋂ i ∈ s, X i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro w hw
    have h1 : (⋂ i ∈ ({a} : Finset ι), X i) = X a := by ext u; simp
    rw [h1]
    simp only [Set.mem_iInter] at hw
    exact hw a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    intro w hw
    have hset : (⋂ i ∈ Finset.cons a t ha, X i) = X a ∩ ⋂ i ∈ t, X i := by
      ext u; simp only [Set.mem_iInter, Finset.mem_cons, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨h a (Or.inl rfl), fun i hi ↦ h i (Or.inr hi)⟩,
        fun ⟨h1, h2⟩ i hi ↦ hi.elim (fun e ↦ e ▸ h1) (h2 i)⟩
    rw [hset]
    simp only [Set.mem_iInter] at hw
    have hwa : w ∈ F.box (X a) := hw a (Finset.mem_cons_self a t)
    have hwt : w ∈ ⋂ i ∈ t, F.box (X i) := by
      simp only [Set.mem_iInter]
      exact fun i hi ↦ hw i (Finset.mem_cons_of_mem hi)
    exact hreg (X a) (⋂ i ∈ t, X i) ⟨hwa, ih hwt⟩

/-- Regularity on `Fin (n + 1)`-indexed tuples:
$\bigcap_{i} \bm{\Box} X_i \subseteq \bm{\Box}(\bigcap_{i} X_i)$. -/
theorem IsRegular.iInter_fin_subset {F : NeighborhoodFrame W} (hreg : F.IsRegular)
    {n : ℕ} (X : Fin (n + 1) → Set W) :
    (⋂ i : Fin (n + 1), F.box (X i)) ⊆ F.box (⋂ i : Fin (n + 1), X i) := by
  have h := hreg.biInter_subset (s := Finset.univ) Finset.univ_nonempty X
  intro w hw
  have h1 : (⋂ i ∈ (Finset.univ : Finset (Fin (n + 1))), X i) = ⋂ i : Fin (n + 1), X i := by
    ext u; simp
  rw [← h1]
  apply h
  simp only [Set.mem_iInter]
  exact fun i _ ↦ Set.mem_iInter.mp hw i

/-- A neighborhood frame $(W, \bm{\Box})$ is *monotonic* if $X \subseteq Y \implies
\bm{\Box} X \subseteq \bm{\Box} Y$. -/
@[expose] def IsMonotonic (F : NeighborhoodFrame W) : Prop :=
  ∀ ⦃X Y : Set W⦄, X ⊆ Y → F.box X ⊆ F.box Y

/-- Definitional expansion of `NeighborhoodFrame.IsMonotonic`. -/
lemma isMonotonic_def (F : NeighborhoodFrame W) :
    F.IsMonotonic = ∀ ⦃X Y : Set W⦄, X ⊆ Y → F.box X ⊆ F.box Y := rfl

/-- Characterization of `NeighborhoodFrame.IsMonotonic`. -/
@[simp, grind =] theorem isMonotonic_iff {F : NeighborhoodFrame W} :
    F.IsMonotonic ↔ ∀ ⦃X Y : Set W⦄, X ⊆ Y → F.box X ⊆ F.box Y := Iff.rfl

/-- A neighborhood frame $(W, \bm{\Box})$ is *transitive* if $\bm{\Box} X \subseteq
\bm{\Box} \bm{\Box} X$ for all $X \subseteq W$. -/
@[expose] def IsTransitive (F : NeighborhoodFrame W) : Prop :=
  ∀ X : Set W, F.box X ⊆ F.box (F.box X)

/-- Definitional expansion of `NeighborhoodFrame.IsTransitive`. -/
lemma isTransitive_def (F : NeighborhoodFrame W) :
    F.IsTransitive = ∀ X : Set W, F.box X ⊆ F.box (F.box X) := rfl

/-- Characterization of `NeighborhoodFrame.IsTransitive`. -/
@[simp, grind =] theorem isTransitive_iff {F : NeighborhoodFrame W} :
    F.IsTransitive ↔ ∀ X : Set W, F.box X ⊆ F.box (F.box X) := Iff.rfl

/-- Transport of reflexivity along a bijection `e : W₁ ≃ W₂`. -/
theorem isReflexive_mapEquiv_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁) :
    (F.mapEquiv e).IsReflexive ↔ F.IsReflexive := by
  constructor
  · intro h X w hw
    have hmem : e w ∈ (F.mapEquiv e).box (e '' X) := by
      rw [mem_mapEquiv_box_iff]; simpa [Set.preimage_image_eq _ e.injective] using hw
    exact (e.injective.mem_set_image).mp (h (e '' X) hmem)
  · intro h X w hw
    rw [mem_mapEquiv_box_iff] at hw
    simpa using h (e ⁻¹' X) hw

/-- Transport of regularity along a bijection `e : W₁ ≃ W₂`. -/
theorem isRegular_mapEquiv_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁) :
    (F.mapEquiv e).IsRegular ↔ F.IsRegular := by
  constructor
  · intro h X Y w ⟨hwX, hwY⟩
    have hmem : e w ∈ (F.mapEquiv e).box (e '' X ∩ e '' Y) := h (e '' X) (e '' Y)
      ⟨by rw [mem_mapEquiv_box_iff]; simpa [Set.preimage_image_eq _ e.injective] using hwX,
       by rw [mem_mapEquiv_box_iff]; simpa [Set.preimage_image_eq _ e.injective] using hwY⟩
    rw [mem_mapEquiv_box_iff, Set.preimage_inter, Set.preimage_image_eq _ e.injective,
      Set.preimage_image_eq _ e.injective] at hmem
    simpa using hmem
  · intro h X Y w ⟨hwX, hwY⟩
    rw [mem_mapEquiv_box_iff] at hwX hwY ⊢
    exact h (e ⁻¹' X) (e ⁻¹' Y) ⟨hwX, hwY⟩

/-- Transport of monotonicity along a bijection `e : W₁ ≃ W₂`. -/
theorem isMonotonic_mapEquiv_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁) :
    (F.mapEquiv e).IsMonotonic ↔ F.IsMonotonic := by
  constructor
  · intro h X Y hXY w hw
    have hmem : e w ∈ (F.mapEquiv e).box (e '' Y) := h (Set.image_mono hXY)
      (by rw [mem_mapEquiv_box_iff]; simpa [Set.preimage_image_eq _ e.injective] using hw)
    rw [mem_mapEquiv_box_iff, Set.preimage_image_eq _ e.injective] at hmem
    simpa using hmem
  · intro h X Y hXY w hw
    rw [mem_mapEquiv_box_iff] at hw ⊢
    exact h (Set.preimage_mono hXY) hw

/-- Transport of transitivity along a bijection `e : W₁ ≃ W₂`. -/
theorem isTransitive_mapEquiv_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (F : NeighborhoodFrame W₁) :
    (F.mapEquiv e).IsTransitive ↔ F.IsTransitive := by
  constructor
  · intro h X w hw
    have hmem : e w ∈ (F.mapEquiv e).box ((F.mapEquiv e).box (e '' X)) := h (e '' X)
      (by rw [mem_mapEquiv_box_iff]; simpa [Set.preimage_image_eq _ e.injective] using hw)
    rw [mem_mapEquiv_box_iff] at hmem
    have hpre : e ⁻¹' (F.mapEquiv e).box (e '' X) = F.box X := by
      ext u; simp [mem_mapEquiv_box_iff, Set.preimage_image_eq _ e.injective]
    rw [hpre] at hmem
    simpa using hmem
  · intro h X w hw
    rw [mem_mapEquiv_box_iff] at hw ⊢
    have hpre : e ⁻¹' (F.mapEquiv e).box X = F.box (e ⁻¹' X) := by
      ext u; simp [mem_mapEquiv_box_iff]
    rw [hpre]
    exact h (e ⁻¹' X) hw

/-! #### Modal Frame Correspondence -/

/-- Frame correspondence for axiom $\mathrm{T}$: $F \models \Box p \to p \iff F$ is reflexive. -/
theorem isReflexive_iff_valid_axiomT {K : Type u} (p : K) (F : NeighborhoodFrame W) :
    ((ModalFormula.var p).box.nbhdImp (ModalFormula.var p)).NbhdValidOnFrame F ↔
      F.IsReflexive := by
  constructor
  · intro h X w hw
    exact (ModalFormula.nbhdSatisfies_nbhdImp.mp (h (fun _ ↦ X) w)) hw
  · intro h V w
    rw [ModalFormula.nbhdSatisfies_nbhdImp]
    intro hw
    exact h (V p) hw

/-- Frame correspondence for axiom $\mathrm{C}$:
$F \models (\Box p \land \Box q) \to \Box(p \land q) \iff F$ is regular (for distinct $p \ne q$). -/
theorem isRegular_iff_valid_axiomC {K : Type u} {p q : K} (hpq : p ≠ q) (F : NeighborhoodFrame W) :
    (((ModalFormula.var p).box.and (ModalFormula.var q).box).nbhdImp
      ((ModalFormula.var p).and (ModalFormula.var q)).box).NbhdValidOnFrame F ↔
      F.IsRegular := by
  classical
  constructor
  · intro h X Y w ⟨hwX, hwY⟩
    let V : K → Set W := fun k ↦ if k = p then X else Y
    have hVp : V p = X := by simp [V]
    have hVq : V q = Y := by simp [V, hpq.symm]
    have hv := ModalFormula.nbhdSatisfies_nbhdImp.mp (h V w)
    simp only [ModalFormula.nbhdSatisfies_and, ModalFormula.nbhdSatisfies_box,
      ModalFormula.nbhdTruthSet_and, ModalFormula.nbhdTruthSet_var, hVp, hVq] at hv
    exact hv ⟨hwX, hwY⟩
  · intro h V w
    rw [ModalFormula.nbhdSatisfies_nbhdImp]
    intro hw
    simp only [ModalFormula.nbhdSatisfies_and, ModalFormula.nbhdSatisfies_box,
      ModalFormula.nbhdTruthSet_and, ModalFormula.nbhdTruthSet_var] at hw ⊢
    exact h (V p) (V q) hw

/-- Frame correspondence for axiom $\mathrm{M}$:
$F \models \Box(p \land q) \to (\Box p \land \Box q) \iff F$ is monotonic
(for distinct $p \ne q$). -/
theorem isMonotonic_iff_valid_axiomM {K : Type u} {p q : K} (hpq : p ≠ q)
    (F : NeighborhoodFrame W) :
    (((ModalFormula.var p).and (ModalFormula.var q)).box.nbhdImp
      ((ModalFormula.var p).box.and (ModalFormula.var q).box)).NbhdValidOnFrame F ↔
      F.IsMonotonic := by
  classical
  constructor
  · intro h X Y hXY w hw
    let V : K → Set W := fun k ↦ if k = p then X else Y
    have hVp : V p = X := by simp [V]
    have hVq : V q = Y := by simp [V, hpq.symm]
    have hXY_eq : X ∩ Y = X := Set.inter_eq_left.mpr hXY
    have hv := ModalFormula.nbhdSatisfies_nbhdImp.mp (h V w)
    simp only [ModalFormula.nbhdSatisfies_and, ModalFormula.nbhdSatisfies_box,
      ModalFormula.nbhdTruthSet_and, ModalFormula.nbhdTruthSet_var, hVp, hVq, hXY_eq] at hv
    exact (hv hw).2
  · intro h V w
    rw [ModalFormula.nbhdSatisfies_nbhdImp]
    intro hw
    simp only [ModalFormula.nbhdSatisfies_and, ModalFormula.nbhdSatisfies_box,
      ModalFormula.nbhdTruthSet_and, ModalFormula.nbhdTruthSet_var] at hw ⊢
    exact ⟨h Set.inter_subset_left hw, h Set.inter_subset_right hw⟩

/-- Frame correspondence for axiom $4$:
$F \models \Box p \to \Box \Box p \iff F$ is transitive. -/
theorem isTransitive_iff_valid_axiomFour {K : Type u} (p : K) (F : NeighborhoodFrame W) :
    ((ModalFormula.var p).box.nbhdImp (ModalFormula.var p).box.box).NbhdValidOnFrame F ↔
      F.IsTransitive := by
  constructor
  · intro h X w hw
    exact (ModalFormula.nbhdSatisfies_nbhdImp.mp (h (fun _ ↦ X) w)) hw
  · intro h V w
    rw [ModalFormula.nbhdSatisfies_nbhdImp]
    intro hw
    exact h (V p) hw

/-! ### Supplementation, Intersection Closure, and RM-Closure -/

/-- The supplementation $F^{\#} = (W, \bm{\Box}^{\#})$ of a neighborhood frame $F$, defined by
$\bm{\Box}^{\#} X = \bigcup \{ \bm{\Box} Y \mid Y \subseteq X \}$. -/
@[expose] def supplement (F : NeighborhoodFrame W) : NeighborhoodFrame W where
  box X := ⋃ (Y : Set W) (_ : Y ⊆ X), F.box Y

/-- Definitional expansion of `NeighborhoodFrame.supplement`. -/
lemma supplement_def (F : NeighborhoodFrame W) :
    F.supplement = ⟨fun X ↦ ⋃ (Y : Set W) (_ : Y ⊆ X), F.box Y⟩ := rfl

/-- Membership characterization of `F.supplement.box`:
$w \in \bm{\Box}^{\#} X \iff \exists Y \subseteq X,\, w \in \bm{\Box} Y$. -/
@[simp, grind =] theorem mem_supplement_box_iff {F : NeighborhoodFrame W} {X : Set W} {w : W} :
    w ∈ F.supplement.box X ↔ ∃ Y : Set W, Y ⊆ X ∧ w ∈ F.box Y := by
  simp [supplement]

/-- Every set $X$ satisfies $\bm{\Box} X \subseteq \bm{\Box}^{\#} X$. -/
theorem box_subset_supplement_box (F : NeighborhoodFrame W) (X : Set W) :
    F.box X ⊆ F.supplement.box X := fun _ hw ↦ mem_supplement_box_iff.mpr ⟨X, Set.Subset.rfl, hw⟩

/-- The supplementation $F^{\#}$ of any neighborhood frame $F$ is monotonic. -/
theorem isMonotonic_supplement (F : NeighborhoodFrame W) : F.supplement.IsMonotonic := by
  intro X Y hXY w hw
  rcases mem_supplement_box_iff.mp hw with ⟨Z, hZX, hwZ⟩
  exact mem_supplement_box_iff.mpr ⟨Z, hZX.trans hXY, hwZ⟩

/-- Supplementation preserves reflexivity. -/
theorem IsReflexive.supplement {F : NeighborhoodFrame W} (hrefl : F.IsReflexive) :
    F.supplement.IsReflexive := by
  intro X w hw
  rcases mem_supplement_box_iff.mp hw with ⟨Y, hYX, hwY⟩
  exact hYX (hrefl Y hwY)

/-- Supplementation preserves transitivity. -/
theorem IsTransitive.supplement {F : NeighborhoodFrame W} (htrans : F.IsTransitive) :
    F.supplement.IsTransitive := by
  intro X w hw
  rcases mem_supplement_box_iff.mp hw with ⟨Y, hYX, hwY⟩
  have hw2 : w ∈ F.box (F.box Y) := htrans Y hwY
  have hw3 : w ∈ F.supplement.box (F.box Y) := F.box_subset_supplement_box (F.box Y) hw2
  have hsub1 : F.box Y ⊆ F.supplement.box Y := F.box_subset_supplement_box Y
  have hsub2 : F.supplement.box Y ⊆ F.supplement.box X := F.isMonotonic_supplement hYX
  exact F.isMonotonic_supplement (hsub1.trans hsub2) hw3

/-- Supplementation preserves regularity. -/
theorem IsRegular.supplement {F : NeighborhoodFrame W} (hreg : F.IsRegular) :
    F.supplement.IsRegular := by
  intro X Y w ⟨hwX, hwY⟩
  rcases mem_supplement_box_iff.mp hwX with ⟨X', hX', hwX'⟩
  rcases mem_supplement_box_iff.mp hwY with ⟨Y', hY', hwY'⟩
  exact mem_supplement_box_iff.mpr
    ⟨X' ∩ Y', Set.inter_subset_inter hX' hY', hreg X' Y' ⟨hwX', hwY'⟩⟩

/-- The intersection closure $F^* = (W, \bm{\Box}^*)$ of a neighborhood frame $F$, defined by
$\bm{\Box}^* X = \bigcup \{ \bm{\Box} X_1 \cap \cdots \cap \bm{\Box} X_n \mid
n \ge 1,\; X = X_1 \cap \cdots \cap X_n \}$. -/
@[expose] def interClosure (F : NeighborhoodFrame W) : NeighborhoodFrame W where
  box X :=
    {w : W | ∃ (n : ℕ) (Xs : Fin (n + 1) → Set W),
      (⋂ i : Fin (n + 1), Xs i) = X ∧ ∀ i : Fin (n + 1), w ∈ F.box (Xs i)}

/-- Definitional expansion of `NeighborhoodFrame.interClosure`. -/
lemma interClosure_def (F : NeighborhoodFrame W) :
    F.interClosure = ⟨fun X ↦ {w : W | ∃ (n : ℕ) (Xs : Fin (n + 1) → Set W),
      (⋂ i : Fin (n + 1), Xs i) = X ∧ ∀ i : Fin (n + 1), w ∈ F.box (Xs i)}⟩ := rfl

/-- Membership characterization of `F.interClosure.box`. -/
@[simp, grind =] theorem mem_interClosure_box_iff {F : NeighborhoodFrame W} {X : Set W} {w : W} :
    w ∈ F.interClosure.box X ↔
      ∃ (n : ℕ) (Xs : Fin (n + 1) → Set W),
        (⋂ i : Fin (n + 1), Xs i) = X ∧ ∀ i : Fin (n + 1), w ∈ F.box (Xs i) := Iff.rfl

/-- Every set $X$ satisfies $\bm{\Box} X \subseteq \bm{\Box}^* X$. -/
theorem box_subset_interClosure_box (F : NeighborhoodFrame W) (X : Set W) :
    F.box X ⊆ F.interClosure.box X := by
  intro w hw
  refine ⟨0, fun _ ↦ X, ?_, fun _ ↦ hw⟩
  ext u; simp

/-- The intersection closure $F^*$ of any neighborhood frame $F$ is regular. -/
theorem isRegular_interClosure (F : NeighborhoodFrame W) : F.interClosure.IsRegular := by
  intro X Y w ⟨hwX, hwY⟩
  rcases mem_interClosure_box_iff.mp hwX with ⟨n, Xs, hXs, hwXs⟩
  rcases mem_interClosure_box_iff.mp hwY with ⟨m, Ys, hYs, hwYs⟩
  let Zs : Fin ((n + 1 + m) + 1) → Set W := fun k ↦
    if hk : k.val < n + 1 then Xs ⟨k.val, hk⟩ else Ys ⟨k.val - (n + 1), by omega⟩
  refine ⟨n + 1 + m, Zs, ?_, ?_⟩
  · ext u
    rw [Set.mem_iInter, Set.mem_inter_iff, ← hXs, ← hYs, Set.mem_iInter, Set.mem_iInter]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := h ⟨i.val, by omega⟩
        dsimp only [Zs] at hi
        split_ifs at hi with hlt
        · exact hi
        · exact absurd i.isLt hlt
      · have hj := h ⟨n + 1 + j.val, by omega⟩
        dsimp only [Zs] at hj
        split_ifs at hj with hlt
        · exact absurd hlt (by omega)
        · have hsub : (⟨n + 1 + j.val - (n + 1), by omega⟩ : Fin (m + 1)) = j := by
            ext; dsimp; omega
          rwa [hsub] at hj
    · rintro ⟨h1, h2⟩ k
      dsimp only [Zs]
      split_ifs with hk
      · exact h1 ⟨k.val, hk⟩
      · exact h2 ⟨k.val - (n + 1), by omega⟩
  · intro k
    dsimp only [Zs]
    split_ifs with hk
    · exact hwXs ⟨k.val, hk⟩
    · exact hwYs ⟨k.val - (n + 1), by omega⟩

/-- Supplementation and intersection closure commute on every neighborhood frame:
$(F^*)^{\#} = (F^{\#})^*$. -/
theorem supplement_interClosure_eq (F : NeighborhoodFrame W) :
    F.interClosure.supplement = F.supplement.interClosure := by
  ext X w
  constructor
  · intro hw
    rcases mem_supplement_box_iff.mp hw with ⟨Y, hYX, hwY⟩
    rcases mem_interClosure_box_iff.mp hwY with ⟨n, Ys, hYs, hwYs⟩
    refine mem_interClosure_box_iff.mpr ⟨n, fun i ↦ Ys i ∪ (X \ Y), ?_, fun i ↦ ?_⟩
    · ext u
      simp only [Set.mem_iInter, Set.mem_union, Set.mem_sdiff]
      constructor
      · intro hu
        by_cases huY : u ∈ Y
        · exact hYX huY
        · by_contra huX
          have hall : ∀ i : Fin (n + 1), u ∈ Ys i := fun i ↦
            (hu i).resolve_right (fun h ↦ huX h.1)
          exact huY (hYs ▸ Set.mem_iInter.mpr hall)
      · intro huX i
        by_cases huY : u ∈ Y
        · left; exact Set.mem_iInter.mp (hYs.symm ▸ huY) i
        · right; exact ⟨huX, huY⟩
    · exact mem_supplement_box_iff.mpr ⟨Ys i, Set.subset_union_left, hwYs i⟩
  · intro hw
    rcases mem_interClosure_box_iff.mp hw with ⟨n, Xs, hXs, hwXs⟩
    have hchoose : ∀ i : Fin (n + 1), ∃ Yi : Set W, Yi ⊆ Xs i ∧ w ∈ F.box Yi :=
      fun i ↦ mem_supplement_box_iff.mp (hwXs i)
    choose Ys hYs_sub hwYs using hchoose
    refine mem_supplement_box_iff.mpr ⟨⋂ i : Fin (n + 1), Ys i, ?_, ?_⟩
    · rw [← hXs]
      intro u hu
      exact Set.mem_iInter.mpr fun i ↦ hYs_sub i (Set.mem_iInter.mp hu i)
    · exact mem_interClosure_box_iff.mpr ⟨n, Ys, rfl, hwYs⟩

/-- The rm-closure $F^{\bullet} = (F^*)^{\#} = (F^{\#})^*$ of a neighborhood frame $F$. -/
@[expose] def rmClosure (F : NeighborhoodFrame W) : NeighborhoodFrame W := F.interClosure.supplement

/-- Definitional expansion of `NeighborhoodFrame.rmClosure`. -/
lemma rmClosure_def (F : NeighborhoodFrame W) :
    F.rmClosure = F.interClosure.supplement := rfl

/-- Equivalent presentation of `NeighborhoodFrame.rmClosure` as `(F.supplement).interClosure`. -/
theorem rmClosure_eq_interClosure_supplement (F : NeighborhoodFrame W) :
    F.rmClosure = F.supplement.interClosure := F.supplement_interClosure_eq

/-- Every set $X$ satisfies $\bm{\Box} X \subseteq \bm{\Box}^{\bullet} X$. -/
theorem box_subset_rmClosure_box (F : NeighborhoodFrame W) (X : Set W) :
    F.box X ⊆ F.rmClosure.box X :=
  (F.box_subset_interClosure_box X).trans (F.interClosure.box_subset_supplement_box X)

/-- The rm-closure $F^{\bullet}$ of any neighborhood frame is monotonic. -/
theorem isMonotonic_rmClosure (F : NeighborhoodFrame W) : F.rmClosure.IsMonotonic :=
  F.interClosure.isMonotonic_supplement

/-- The rm-closure $F^{\bullet}$ of any neighborhood frame is regular. -/
theorem isRegular_rmClosure (F : NeighborhoodFrame W) : F.rmClosure.IsRegular :=
  F.isRegular_interClosure.supplement

/-- The rm-closure preserves transitivity (without requiring monotonicity of $F$). -/
theorem IsTransitive.rmClosure {F : NeighborhoodFrame W} (htrans : F.IsTransitive) :
    F.rmClosure.IsTransitive := by
  intro X w hw
  rcases mem_supplement_box_iff.mp hw with ⟨Y, hYX, hwY⟩
  rcases mem_interClosure_box_iff.mp hwY with ⟨n, Ys, hYs, hwYs⟩
  have hw_box2 : ∀ i : Fin (n + 1), w ∈ F.box (F.box (Ys i)) := fun i ↦ htrans (Ys i) (hwYs i)
  have hmem_star : w ∈ F.interClosure.box (⋂ i : Fin (n + 1), F.box (Ys i)) :=
    mem_interClosure_box_iff.mpr ⟨n, fun i ↦ F.box (Ys i), rfl, hw_box2⟩
  have hmem_rm : w ∈ F.rmClosure.box (⋂ i : Fin (n + 1), F.box (Ys i)) :=
    F.interClosure.box_subset_supplement_box _ hmem_star
  have hsub : (⋂ i : Fin (n + 1), F.box (Ys i)) ⊆ F.rmClosure.box X := by
    intro u hu
    exact mem_supplement_box_iff.mpr
      ⟨Y, hYX, mem_interClosure_box_iff.mpr ⟨n, Ys, hYs, Set.mem_iInter.mp hu⟩⟩
  exact F.isMonotonic_rmClosure hsub hmem_rm

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

/-- Non-vacuity witness: a two-world neighborhood frame that is reflexive, monotonic, regular,
and transitive. -/
theorem exists_nontrivial_rmt_frame :
    ∃ (W : Type) (_ : Nontrivial W) (F : NeighborhoodFrame W),
      F.IsReflexive ∧ F.IsMonotonic ∧ F.IsRegular ∧ F.IsTransitive := by
  refine ⟨Bool, inferInstance, ⟨fun X ↦ X⟩, ?_, ?_, ?_, ?_⟩
  · intro X _ h; exact h
  · intro X Y hXY _ h; exact hXY h
  · intro X Y _ h; exact h
  · intro X _ h; exact h

/-- Non-tautology witness: a two-world transitive neighborhood frame that is neither monotonic
nor regular nor reflexive. -/
theorem exists_nontrivial_trans_not_mon_reg_refl :
    ∃ (W : Type) (_ : Nontrivial W) (F : NeighborhoodFrame W),
      F.IsTransitive ∧ ¬ F.IsMonotonic ∧ ¬ F.IsRegular ∧ ¬ F.IsReflexive := by
  classical
  let G : NeighborhoodFrame Bool :=
    ⟨fun X ↦ if X = {true} ∨ X = {false} then {false} else ∅⟩
  have hGt : G.box {true} = {false} := by simp [G]
  have hGf : G.box {false} = {false} := by simp [G]
  have hGu : G.box Set.univ = ∅ := by
    have hnot : ¬ (Set.univ = ({true} : Set Bool) ∨ Set.univ = ({false} : Set Bool)) := by
      rintro (h | h)
      · have : false ∈ ({true} : Set Bool) := h ▸ Set.mem_univ false; simp at this
      · have : true ∈ ({false} : Set Bool) := h ▸ Set.mem_univ true; simp at this
    exact ite_eq_right_iff.mpr (fun hc ↦ False.elim (hnot hc))
  have hGe : G.box ∅ = ∅ := by
    have hnot : ¬ (∅ = ({true} : Set Bool) ∨ ∅ = ({false} : Set Bool)) := by
      rintro (h | h)
      · have : true ∈ (∅ : Set Bool) := h ▸ Set.mem_singleton true; exact this
      · have : false ∈ (∅ : Set Bool) := h ▸ Set.mem_singleton false; exact this
    exact ite_eq_right_iff.mpr (fun hc ↦ False.elim (hnot hc))
  refine ⟨Bool, inferInstance, G, ?_, ?_, ?_, ?_⟩
  · intro X w hw
    by_cases hX : X = {true} ∨ X = {false}
    · have hGX : G.box X = {false} := by simp [G, hX]
      rw [hGX] at hw ⊢; rw [hGf]; exact hw
    · have hGX : G.box X = ∅ := by simp [G, hX]
      rw [hGX] at hw; exact False.elim hw
  · intro hmon
    have hmem : false ∈ G.box Set.univ := hmon (Set.subset_univ {true}) (hGt.symm ▸ rfl)
    rw [hGu] at hmem; exact hmem
  · intro hreg
    have hmem : false ∈ G.box ({true} ∩ {false}) :=
      hreg {true} {false} ⟨hGt.symm ▸ rfl, hGf.symm ▸ rfl⟩
    have hinter : ({true} : Set Bool) ∩ {false} = ∅ := by ext b; cases b <;> simp
    rw [hinter, hGe] at hmem; exact hmem
  · intro hrefl
    have hmem : false ∈ ({true} : Set Bool) := hrefl {true} (hGt.symm ▸ rfl)
    simp at hmem

end NeighborhoodFrame
