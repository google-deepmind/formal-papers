module

public import PaperLib.Logic.Intuitionistic.DnaLogic
public import PaperLib.Logic.TeamSemantics.Inquisitive

/-!
# Propositional Dependence Logic Syntax, Team Semantics, and $\mathsf{InqB}^\otimes$-Algebras

Syntax and team semantics of propositional dependence logic $\mathsf{InqB}^\otimes$ (`DepFormula`,
`DepFormula.TeamModels`, `inqBTensor`), tensor-free propositional dependence atoms
(`IntFormula.propDepAtom`, `DepFormula.propDepAtom`), Nakov–Quadrellaro
$\mathsf{InqB}^\otimes$-algebras (`InqBTensorAlgebra`, `IsEquationalInqBTensorOp`), uniqueness,
associativity, neutrality, and automatic homomorphism preservation of `tensorOp` on regularly
generated algebras, and the team-split tensor on `TeamDownset α`.

## Main declarations

- Syntax & team semantics: `DepFormula`, `DepFormula.ofIntFormula`, `DepFormula.IsStandard`,
  `DepFormula.TeamModels`, `DepFormula.teamModels_tensor_iff_exists_subset`,
  `DepFormula.teamModels_ofIntFormula_iff`, `inqBTensor`, `ofIntFormula_mem_inqBTensor_iff`,
  `IntFormula.propDepAtom`, `DepFormula.propDepAtom`, `DepFormula.teamModels_propDepAtom_iff`.
- $\mathsf{InqB}^\otimes$-algebras: `InqBTensorAlgebra`, `IsEquationalInqBTensorOp`,
  `inqBTensorAlgebraOfEquational`, `regular_sup_unique_of_booleanAlgebra`,
  `subsingleton_of_literal_himp_tensorOp_eq`, `IsInqBTensorHom`,
  `tensorOp_eq_of_isRegularlyGenerated`, `tensorOp_assoc_of_isRegularlyGenerated`,
  `tensorOp_bot_right_of_isRegularlyGenerated`,
  `isInqBTensorHom_of_isHeytingHom_of_isRegularlyGenerated`, `TeamDownset.tensor`,
  `TeamDownset.instInqBTensorAlgebra`.

## References

* Jouko Vaananen (2007), Dependence Logic: A New Approach to Independence Friendly Logic,
  Cambridge University Press — blank metadata in annotations JSONL and missing from module
  docstring.
* Fan Yang & Jouko Vaananen (2016), Propositional logics of dependence, Annals of Pure and
  Applied Logic 167(7):557-589 — blank metadata in annotations JSONL and missing from module
  docstring.
* Ivano Ciardelli & Fausto Barbero (2019), Undefinability in inquisitive logic with tensor,
  Journal of Philosophical Logic 48:291-314 — foundational source for InqB^tensor syntax, team
  semantics, and conservativity over InqB.
* Georgi Nakov & Davide Emilio Quadrellaro (2022/2023), algebraic semantics of inquisitive and
  dependence logics (InqB^tensor-algebras) — named in docstring prose but lacks full
  bibliographic citation and has blank metadata in annotations JSONL.
* Haoyu Wang, Yanjing Wang, Yunsong Wang, *An Epistemic Interpretation of Tensor Disjunction*,
  arXiv:2203.13970 (2022) (source licensed under CC BY 4.0).
-/


@[expose] public section

universe u v w

/-! ### Syntax and Team Semantics of Propositional Dependence Logic $\mathsf{InqB}^\otimes$ -/

/-- Formulas of propositional dependence logic $\mathcal{L}_{\mathsf{IPC}}^\otimes$ over an
arbitrary variable carrier `P : Type u`, extending intuitionistic propositional syntax with the
split disjunction (tensor) connective `tensor` (`⊗`) and primitive `top` (`⊤`). -/
inductive DepFormula (P : Type u) : Type u where
  /-- Atomic propositional variable `p : P`. -/
  | var (p : P) : DepFormula P
  /-- Syntactic falsum constant `⊥`. -/
  | bot : DepFormula P
  /-- Syntactic verum constant `⊤`. -/
  | top : DepFormula P
  /-- Binary conjunction `φ ∧ ψ`. -/
  | and (φ ψ : DepFormula P) : DepFormula P
  /-- Binary split disjunction (tensor) `φ ⊗ ψ`. -/
  | tensor (φ ψ : DepFormula P) : DepFormula P
  /-- Binary inquisitive disjunction `φ ∨ ψ`. -/
  | or (φ ψ : DepFormula P) : DepFormula P
  /-- Binary intuitionistic implication `φ → ψ`. -/
  | imp (φ ψ : DepFormula P) : DepFormula P
  deriving DecidableEq

namespace DepFormula
section Syntax
variable {P : Type u} {Q : Type v} {R : Type w}

/-- Syntactic negation `¬ φ := φ → ⊥`. -/
def neg (φ : DepFormula P) : DepFormula P := imp φ bot

@[grind =] lemma neg_def (φ : DepFormula P) : φ.neg = imp φ bot := rfl

@[simp, grind =] lemma neg_inj {φ ψ : DepFormula P} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ (imp.inj h).1, congrArg neg⟩

/-- Syntactic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def biimp (φ ψ : DepFormula P) : DepFormula P := and (imp φ ψ) (imp ψ φ)

@[grind =] lemma biimp_def (φ ψ : DepFormula P) : φ.biimp ψ = and (imp φ ψ) (imp ψ φ) := rfl

instance instInhabited : Inhabited (DepFormula P) := ⟨bot⟩

theorem bot_ne_top : (bot : DepFormula P) ≠ top := nofun

instance instNontrivial : Nontrivial (DepFormula P) := ⟨⟨bot, top, bot_ne_top⟩⟩

/-- Ordered list of variable occurrences in `φ : DepFormula P`. -/
def varList : DepFormula P → List P
  | var p => [p] | bot | top => []
  | and φ ψ | tensor φ ψ | or φ ψ | imp φ ψ => φ.varList ++ ψ.varList

@[simp, grind =] lemma varList_var (p : P) : (var p).varList = [p] := rfl

@[simp, grind =] lemma varList_bot : (bot : DepFormula P).varList = [] := rfl

@[simp, grind =] lemma varList_top : (top : DepFormula P).varList = [] := rfl

@[simp, grind =] lemma varList_and (φ ψ : DepFormula P) :
    (φ.and ψ).varList = φ.varList ++ ψ.varList := rfl

@[simp, grind =] lemma varList_tensor (φ ψ : DepFormula P) :
    (φ.tensor ψ).varList = φ.varList ++ ψ.varList := rfl

@[simp, grind =] lemma varList_or (φ ψ : DepFormula P) :
    (φ.or ψ).varList = φ.varList ++ ψ.varList := rfl

@[simp, grind =] lemma varList_imp (φ ψ : DepFormula P) :
    (φ.imp ψ).varList = φ.varList ++ ψ.varList := rfl

@[simp, grind =] lemma varList_neg (φ : DepFormula P) : φ.neg.varList = φ.varList := by
  simp [neg_def]

/-- Set of propositional variables occurring in `φ : DepFormula P`. -/
def varSet : DepFormula P → Set P
  | var p => {p} | bot | top => ∅
  | and φ ψ | tensor φ ψ | or φ ψ | imp φ ψ => φ.varSet ∪ ψ.varSet

@[simp, grind =] lemma varSet_var (p : P) : (var p).varSet = {p} := rfl

@[simp, grind =] lemma varSet_bot : (bot : DepFormula P).varSet = ∅ := rfl

@[simp, grind =] lemma varSet_top : (top : DepFormula P).varSet = ∅ := rfl

@[simp, grind =] lemma varSet_and (φ ψ : DepFormula P) :
    (φ.and ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

@[simp, grind =] lemma varSet_tensor (φ ψ : DepFormula P) :
    (φ.tensor ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

@[simp, grind =] lemma varSet_or (φ ψ : DepFormula P) :
    (φ.or ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

@[simp, grind =] lemma varSet_imp (φ ψ : DepFormula P) :
    (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

@[simp, grind =] lemma varSet_neg (φ : DepFormula P) : φ.neg.varSet = φ.varSet := by simp [neg_def]

@[simp, grind =] lemma varSet_biimp (φ ψ : DepFormula P) :
    (φ.biimp ψ).varSet = φ.varSet ∪ ψ.varSet := by simp [biimp_def, Set.union_comm]

theorem mem_varList_iff {φ : DepFormula P} {p : P} : p ∈ φ.varList ↔ p ∈ φ.varSet := by
  induction φ <;> simp [*]

/-- Functorial variable renaming `DepFormula.map f`. -/
def map (f : P → Q) : DepFormula P → DepFormula Q
  | var p => var (f p) | bot => bot | top => top
  | and φ ψ => and (φ.map f) (ψ.map f) | tensor φ ψ => tensor (φ.map f) (ψ.map f)
  | or φ ψ => or (φ.map f) (ψ.map f) | imp φ ψ => imp (φ.map f) (ψ.map f)

@[simp, grind =] lemma map_var (f : P → Q) (p : P) : (var p).map f = var (f p) := rfl

@[simp, grind =] lemma map_bot (f : P → Q) : (bot : DepFormula P).map f = bot := rfl

@[simp, grind =] lemma map_top (f : P → Q) : (top : DepFormula P).map f = top := rfl

@[simp, grind =] lemma map_and (f : P → Q) (φ ψ : DepFormula P) :
    (φ.and ψ).map f = (φ.map f).and (ψ.map f) := rfl

@[simp, grind =] lemma map_tensor (f : P → Q) (φ ψ : DepFormula P) :
    (φ.tensor ψ).map f = (φ.map f).tensor (ψ.map f) := rfl

@[simp, grind =] lemma map_or (f : P → Q) (φ ψ : DepFormula P) :
    (φ.or ψ).map f = (φ.map f).or (ψ.map f) := rfl

@[simp, grind =] lemma map_imp (f : P → Q) (φ ψ : DepFormula P) :
    (φ.imp ψ).map f = (φ.map f).imp (ψ.map f) := rfl

@[simp, grind =] lemma map_neg (f : P → Q) (φ : DepFormula P) : φ.neg.map f = (φ.map f).neg := rfl

@[simp, grind =] lemma map_biimp (f : P → Q) (φ ψ : DepFormula P) :
    (φ.biimp ψ).map f = (φ.map f).biimp (ψ.map f) := rfl

@[simp] theorem map_id (φ : DepFormula P) : φ.map id = φ := by induction φ <;> simp [*]

theorem map_comp (g : Q → R) (f : P → Q) (φ : DepFormula P) :
    (φ.map f).map g = φ.map (g ∘ f) := by induction φ <;> simp [*]

/-- Simultaneous formula substitution `DepFormula.bind σ`. -/
def bind (σ : P → DepFormula Q) : DepFormula P → DepFormula Q
  | var p => σ p | bot => bot | top => top
  | and φ ψ => and (φ.bind σ) (ψ.bind σ) | tensor φ ψ => tensor (φ.bind σ) (ψ.bind σ)
  | or φ ψ => or (φ.bind σ) (ψ.bind σ) | imp φ ψ => imp (φ.bind σ) (ψ.bind σ)

@[simp, grind =] lemma bind_var (σ : P → DepFormula Q) (p : P) : (var p).bind σ = σ p := rfl

@[simp, grind =] lemma bind_bot (σ : P → DepFormula Q) : (bot : DepFormula P).bind σ = bot := rfl

@[simp, grind =] lemma bind_top (σ : P → DepFormula Q) : (top : DepFormula P).bind σ = top := rfl

@[simp, grind =] lemma bind_and (σ : P → DepFormula Q) (φ ψ : DepFormula P) :
    (φ.and ψ).bind σ = (φ.bind σ).and (ψ.bind σ) := rfl

@[simp, grind =] lemma bind_tensor (σ : P → DepFormula Q) (φ ψ : DepFormula P) :
    (φ.tensor ψ).bind σ = (φ.bind σ).tensor (ψ.bind σ) := rfl

@[simp, grind =] lemma bind_or (σ : P → DepFormula Q) (φ ψ : DepFormula P) :
    (φ.or ψ).bind σ = (φ.bind σ).or (ψ.bind σ) := rfl

@[simp, grind =] lemma bind_imp (σ : P → DepFormula Q) (φ ψ : DepFormula P) :
    (φ.imp ψ).bind σ = (φ.bind σ).imp (ψ.bind σ) := rfl

@[simp, grind =] lemma bind_neg (σ : P → DepFormula Q) (φ : DepFormula P) :
    φ.neg.bind σ = (φ.bind σ).neg := rfl

@[simp, grind =] lemma bind_biimp (σ : P → DepFormula Q) (φ ψ : DepFormula P) :
    (φ.biimp ψ).bind σ = (φ.bind σ).biimp (ψ.bind σ) := rfl

@[simp] theorem bind_pure (φ : DepFormula P) : φ.bind var = φ := by induction φ <;> simp [*]

theorem bind_bind (τ : Q → DepFormula R) (σ : P → DepFormula Q) (φ : DepFormula P) :
    (φ.bind σ).bind τ = φ.bind (fun p ↦ (σ p).bind τ) := by induction φ <;> simp [*]

theorem map_eq_bind (f : P → Q) (φ : DepFormula P) : φ.map f = φ.bind (fun p ↦ var (f p)) := by
  induction φ <;> simp [*]

/-- Double-negation-on-atoms ($\mathsf{DNA}$) translation replacing each atom `p` with `¬ p`. -/
def dnaTrans (φ : DepFormula P) : DepFormula P := φ.bind fun p ↦ (var p).neg

lemma dnaTrans_def (φ : DepFormula P) : φ.dnaTrans = φ.bind fun p ↦ (var p).neg := rfl

@[simp] lemma dnaTrans_top : (top : DepFormula P).dnaTrans = top := rfl

/-- Syntactic embedding of intuitionistic / inquisitive formulas `IntFormula P` into
`DepFormula P`. -/
def ofIntFormula : IntFormula P → DepFormula P
  | .var p => .var p | .bot => .bot
  | .and φ ψ => (ofIntFormula φ).and (ofIntFormula ψ)
  | .or φ ψ => (ofIntFormula φ).or (ofIntFormula ψ)
  | .imp φ ψ => (ofIntFormula φ).imp (ofIntFormula ψ)

@[simp, grind =] lemma ofIntFormula_var (p : P) : ofIntFormula (.var p) = .var p := rfl

@[simp, grind =] lemma ofIntFormula_bot : ofIntFormula (.bot : IntFormula P) = .bot := rfl

@[simp, grind =] lemma ofIntFormula_and (φ ψ : IntFormula P) :
    ofIntFormula (φ.and ψ) = (ofIntFormula φ).and (ofIntFormula ψ) := rfl

@[simp, grind =] lemma ofIntFormula_or (φ ψ : IntFormula P) :
    ofIntFormula (φ.or ψ) = (ofIntFormula φ).or (ofIntFormula ψ) := rfl

@[simp, grind =] lemma ofIntFormula_imp (φ ψ : IntFormula P) :
    ofIntFormula (φ.imp ψ) = (ofIntFormula φ).imp (ofIntFormula ψ) := rfl

@[simp, grind =] lemma ofIntFormula_neg (φ : IntFormula P) :
    ofIntFormula φ.neg = (ofIntFormula φ).neg := rfl

@[simp, grind =] lemma ofIntFormula_biimp (φ ψ : IntFormula P) :
    ofIntFormula (φ.biimp ψ) = (ofIntFormula φ).biimp (ofIntFormula ψ) := rfl

lemma ofIntFormula_top : ofIntFormula (.top : IntFormula P) = imp bot bot := rfl

@[simp] theorem ofIntFormula_map (f : P → Q) (φ : IntFormula P) :
    ofIntFormula (φ.map f) = (ofIntFormula φ).map f := by induction φ <;> simp [*]

@[simp] theorem ofIntFormula_bind (σ : P → IntFormula Q) (φ : IntFormula P) :
    ofIntFormula (φ.bind σ) = (ofIntFormula φ).bind (fun p ↦ ofIntFormula (σ p)) := by
  induction φ <;> simp [*]

@[simp] theorem varSet_ofIntFormula (φ : IntFormula P) :
    (ofIntFormula φ).varSet = φ.varSet := by induction φ <;> simp [*]

/-- The syntactic inclusion `DepFormula.ofIntFormula` is injective. -/
theorem ofIntFormula_injective :
    Function.Injective (ofIntFormula : IntFormula P → DepFormula P) := by
  intro φ; induction φ with
  | var _ | bot => intro ψ h; cases ψ <;> cases h; rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    intro ψ h; cases ψ <;> try cases h
    injection h with h₁ h₂; exact congrArg₂ _ (ih₁ h₁) (ih₂ h₂)

@[simp] lemma ofIntFormula_inj {φ ψ : IntFormula P} :
    ofIntFormula φ = ofIntFormula ψ ↔ φ = ψ := ofIntFormula_injective.eq_iff

/-- A formula `φ : DepFormula P` is *standard* ($\lor$-free) if it contains no `.or` constructor. -/
def IsStandard : DepFormula P → Prop
  | var _ | bot | top => True
  | and φ ψ | tensor φ ψ | imp φ ψ => φ.IsStandard ∧ ψ.IsStandard | or _ _ => False

lemma isStandard_def (φ : DepFormula P) :
    φ.IsStandard = match φ with
      | var _ | bot | top => True
      | and ψ χ | tensor ψ χ | imp ψ χ => ψ.IsStandard ∧ χ.IsStandard | or _ _ => False := by
  cases φ <;> rfl

@[simp] lemma isStandard_var (p : P) : (var p).IsStandard := trivial

@[simp] lemma isStandard_bot : (bot : DepFormula P).IsStandard := trivial

@[simp] lemma isStandard_top : (top : DepFormula P).IsStandard := trivial

@[simp, grind =] lemma isStandard_and (φ ψ : DepFormula P) :
    (φ.and ψ).IsStandard ↔ φ.IsStandard ∧ ψ.IsStandard := Iff.rfl

@[simp, grind =] lemma isStandard_tensor (φ ψ : DepFormula P) :
    (φ.tensor ψ).IsStandard ↔ φ.IsStandard ∧ ψ.IsStandard := Iff.rfl

@[simp, grind =] lemma isStandard_or (φ ψ : DepFormula P) : (φ.or ψ).IsStandard ↔ False := Iff.rfl

@[simp, grind =] lemma isStandard_imp (φ ψ : DepFormula P) :
    (φ.imp ψ).IsStandard ↔ φ.IsStandard ∧ ψ.IsStandard := Iff.rfl

@[simp, grind =] lemma isStandard_neg (φ : DepFormula P) : φ.neg.IsStandard ↔ φ.IsStandard := by
  simp [neg_def]

@[simp, grind =] lemma isStandard_ofIntFormula (φ : IntFormula P) :
    (ofIntFormula φ).IsStandard ↔ φ.IsStandard := by induction φ <;> simp [*]

end Syntax

section TeamSemantics
variable {P : Type u} {Q : Type v}

/-- Team semantics `t ⊨ φ` for propositional dependence formulas on a team `t : PropTeam P`. -/
def TeamModels (t : PropTeam P) : DepFormula P → Prop
  | var p => ∀ w ∈ t, w p = true | bot => t = ∅ | top => True
  | and ψ χ => ψ.TeamModels t ∧ χ.TeamModels t
  | tensor ψ χ => ∃ s r : PropTeam P, s ∪ r = t ∧ ψ.TeamModels s ∧ χ.TeamModels r
  | or ψ χ => ψ.TeamModels t ∨ χ.TeamModels t
  | imp ψ χ => ∀ s ⊆ t, ψ.TeamModels s → χ.TeamModels s

@[simp, grind =] lemma teamModels_var (t : PropTeam P) (p : P) :
    (var p).TeamModels t ↔ ∀ w ∈ t, w p = true := Iff.rfl

@[simp, grind =] lemma teamModels_bot (t : PropTeam P) :
    (bot : DepFormula P).TeamModels t ↔ t = ∅ := Iff.rfl

@[simp, grind =] lemma teamModels_top (t : PropTeam P) :
    (top : DepFormula P).TeamModels t ↔ True := Iff.rfl

@[simp, grind =] lemma teamModels_and (t : PropTeam P) (ψ χ : DepFormula P) :
    (ψ.and χ).TeamModels t ↔ ψ.TeamModels t ∧ χ.TeamModels t := Iff.rfl

@[simp, grind =] lemma teamModels_tensor (t : PropTeam P) (ψ χ : DepFormula P) :
    (ψ.tensor χ).TeamModels t ↔
      ∃ s r : PropTeam P, s ∪ r = t ∧ ψ.TeamModels s ∧ χ.TeamModels r := Iff.rfl

@[simp, grind =] lemma teamModels_or (t : PropTeam P) (ψ χ : DepFormula P) :
    (ψ.or χ).TeamModels t ↔ ψ.TeamModels t ∨ χ.TeamModels t := Iff.rfl

@[simp, grind =] lemma teamModels_imp (t : PropTeam P) (ψ χ : DepFormula P) :
    (ψ.imp χ).TeamModels t ↔ ∀ s ⊆ t, ψ.TeamModels s → χ.TeamModels s := Iff.rfl

lemma teamModels_neg (t : PropTeam P) (φ : DepFormula P) :
    φ.neg.TeamModels t ↔ ∀ s ⊆ t, φ.TeamModels s → s = ∅ := by simp [neg_def]

@[simp, grind =] lemma teamModels_biimp (t : PropTeam P) (φ ψ : DepFormula P) :
    (φ.biimp ψ).TeamModels t ↔ ∀ s ⊆ t, (φ.TeamModels s ↔ ψ.TeamModels s) := by
  rw [biimp_def, teamModels_and, teamModels_imp, teamModels_imp]
  exact ⟨fun ⟨h₁, h₂⟩ s hs ↦ ⟨h₁ s hs, h₂ s hs⟩,
    fun h ↦ ⟨fun s hs ↦ (h s hs).mp, fun s hs ↦ (h s hs).mpr⟩⟩

/-- Subset-bounded split-disjunction characterization: `t ⊨ ψ ⊗ χ` iff there exist `s ⊆ t` and
`r ⊆ t` with `s ∪ r = t`, `s ⊨ ψ`, and `r ⊨ χ`. -/
theorem teamModels_tensor_iff_exists_subset (t : PropTeam P) (ψ χ : DepFormula P) :
    (ψ.tensor χ).TeamModels t ↔
      ∃ s ⊆ t, ∃ r ⊆ t, s ∪ r = t ∧ ψ.TeamModels s ∧ χ.TeamModels r := by
  rw [teamModels_tensor]
  exact ⟨fun ⟨s, r, heq, hs, hr⟩ ↦
      ⟨s, heq ▸ Set.subset_union_left, r, heq ▸ Set.subset_union_right, heq, hs, hr⟩,
    fun ⟨s, _, r, _, heq, hs, hr⟩ ↦ ⟨s, r, heq, hs, hr⟩⟩

/-- Downward closure (persistency): if `t ⊨ φ` and `s ⊆ t`, then `s ⊨ φ`. -/
theorem TeamModels.anti {φ : DepFormula P} {s t : PropTeam P}
    (h : φ.TeamModels t) (hst : s ⊆ t) : φ.TeamModels s := by
  induction φ generalizing s t with
  | var _ => exact fun w hw ↦ h w (hst hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hst)
  | top => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | tensor _ _ ih₁ ih₂ =>
    rcases h with ⟨u, v, rfl, hu, hv⟩
    refine ⟨s ∩ u, s ∩ v, ?_, ih₁ hu Set.inter_subset_right, ih₂ hv Set.inter_subset_right⟩
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hst]
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hst)) (fun h₂ ↦ Or.inr (ih₂ h₂ hst))
  | imp _ _ _ _ => exact fun r hrs hrψ ↦ h r (hrs.trans hst) hrψ

/-- Empty-team property: every formula of $\mathcal{L}_{\mathsf{IPC}}^\otimes$ holds on `∅`. -/
@[simp] theorem TeamModels.empty (φ : DepFormula P) : φ.TeamModels ∅ := by
  induction φ with
  | var _ => simp | bot => rfl | top => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | tensor _ _ ih₁ ih₂ => exact ⟨∅, ∅, Set.empty_union ∅, ih₁, ih₂⟩
  | or _ _ ih₁ _ => exact Or.inl ih₁
  | imp _ _ _ ih₂ => exact fun _ hs _ ↦ (Set.subset_empty_iff.mp hs).symm ▸ ih₂

/-- Classical evaluation of `φ : DepFormula P` at a single assignment `w : PropAssignment P`. -/
def evalBool (w : PropAssignment P) : DepFormula P → Bool
  | var p => w p | bot => false | top => true
  | and ψ χ => ψ.evalBool w && χ.evalBool w
  | tensor ψ χ | or ψ χ => ψ.evalBool w || χ.evalBool w
  | imp ψ χ => !ψ.evalBool w || χ.evalBool w

/-- Singleton law: on `{w}`, team semantics reduces to classical Boolean evaluation `evalBool`. -/
@[simp, grind =] theorem teamModels_singleton_iff (w : PropAssignment P) (φ : DepFormula P) :
    φ.TeamModels {w} ↔ φ.evalBool w = true := by
  induction φ with
  | var _ => simp [evalBool] | bot => simp [evalBool]
  | top => simp [evalBool] | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [evalBool, ih₁, ih₂]
  | tensor ψ χ ih₁ ih₂ =>
    rw [teamModels_tensor, evalBool, Bool.or_eq_true, ← ih₁, ← ih₂]
    refine ⟨fun ⟨s, r, hsr, hs, hr⟩ ↦ ?_, fun h ↦ h.elim
      (fun hs ↦ ⟨{w}, ∅, Set.union_empty _, hs, TeamModels.empty χ⟩)
      (fun hr ↦ ⟨∅, {w}, Set.empty_union _, TeamModels.empty ψ, hr⟩)⟩
    exact (hsr ▸ Set.mem_singleton w : w ∈ s ∪ r).elim
      (fun hws ↦ Or.inl (hs.anti (Set.singleton_subset_iff.mpr hws)))
      (fun hwr ↦ Or.inr (hr.anti (Set.singleton_subset_iff.mpr hwr)))
  | imp ψ χ ih₁ ih₂ =>
    rw [teamModels_imp, evalBool, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨fun h ↦ ?_, fun h s hs hψ ↦ ?_⟩
    · by_cases hψv : ψ.evalBool w = true
      · exact Or.inr (ih₂.mp (h {w} Set.Subset.rfl (ih₁.mpr hψv)))
      · exact Or.inl (Bool.eq_false_iff.mpr hψv)
    · rcases Set.subset_singleton_iff_eq.mp hs with rfl | rfl
      · exact TeamModels.empty χ
      · exact ih₂.mpr (h.elim (fun hf ↦ absurd (ih₁.mp hψ) (by simp [hf])) id)

/-- Every negated formula is flat: `t ⊨ ¬ φ` iff no singleton `{w}` (`w ∈ t`) models `φ`. -/
theorem teamModels_neg_iff_forall_singleton (t : PropTeam P) (φ : DepFormula P) :
    φ.neg.TeamModels t ↔ ∀ w ∈ t, ¬ φ.TeamModels {w} := by
  rw [teamModels_neg]
  exact ⟨fun h w hw hwφ ↦
      (Set.singleton_nonempty w).ne_empty (h {w} (Set.singleton_subset_iff.mpr hw) hwφ),
    fun h s hst hsφ ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hws ↦
      h w (hst hws) (hsφ.anti (Set.singleton_subset_iff.mpr hws))⟩

/-- Flatness of standard ($\lor$-free) dependence formulas: `t ⊨ φ ↔ ∀ w ∈ t, {w} ⊨ φ`. -/
theorem IsStandard.teamModels_iff_flat {φ : DepFormula P} (hφ : φ.IsStandard)
    (t : PropTeam P) : φ.TeamModels t ↔ ∀ w ∈ t, φ.TeamModels {w} := by
  induction φ generalizing t with
  | var _ | top => simp | bot => simp [Set.eq_empty_iff_forall_notMem] | or _ _ => exact hφ.elim
  | and _ _ ih₁ ih₂ =>
    simp only [teamModels_and, ih₁ hφ.1 t, ih₂ hφ.2 t]
    exact ⟨fun ⟨h₁, h₂⟩ w hw ↦ ⟨h₁ w hw, h₂ w hw⟩,
      fun h ↦ ⟨fun w hw ↦ (h w hw).1, fun w hw ↦ (h w hw).2⟩⟩
  | tensor ψ χ ih₁ ih₂ =>
    refine ⟨fun h w hw ↦ h.anti (Set.singleton_subset_iff.mpr hw), fun h ↦ ?_⟩
    refine ⟨{w ∈ t | ψ.TeamModels {w}}, {w ∈ t | χ.TeamModels {w}}, Set.Subset.antisymm
      (Set.union_subset (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.1)) fun w hwt ↦ ?_,
      (ih₁ hφ.1 _).mpr fun _ hw ↦ hw.2, (ih₂ hφ.2 _).mpr fun _ hw ↦ hw.2⟩
    have hw := h w hwt
    rw [teamModels_singleton_iff, evalBool, Bool.or_eq_true, ← teamModels_singleton_iff,
      ← teamModels_singleton_iff] at hw
    exact hw.elim (fun h1 ↦ Or.inl ⟨hwt, h1⟩) (fun h2 ↦ Or.inr ⟨hwt, h2⟩)
  | imp _ _ _ ihχ =>
    refine ⟨fun h w hw ↦ h.anti (Set.singleton_subset_iff.mpr hw), fun h s hst hsψ ↦ ?_⟩
    rw [ihχ hφ.2 s]
    exact fun w hws ↦ h w (hst hws) {w} Set.Subset.rfl (hsψ.anti (Set.singleton_subset_iff.mpr hws))

/-- Team semantics under variable renaming `DepFormula.map`. -/
theorem teamModels_map_iff (f : P → Q) (t : PropTeam Q) (φ : DepFormula P) :
    (φ.map f).TeamModels t ↔ φ.TeamModels ((fun w : PropAssignment Q ↦ w ∘ f) '' t) := by
  let π : PropAssignment Q → PropAssignment P := fun w ↦ w ∘ f
  induction φ generalizing t with
  | var _ => simp [Function.comp] | bot | top => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ =>
    simp only [map_tensor, teamModels_tensor, ih₁, ih₂]
    refine ⟨fun ⟨s, r, hsr, hs, hr⟩ ↦ ⟨π '' s, π '' r, by rw [← Set.image_union, hsr], hs, hr⟩,
      fun ⟨u, v, huv, hu, hv⟩ ↦ ?_⟩
    have hs : π '' (t ∩ π ⁻¹' u) = u := by
      rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (huv ▸ Set.subset_union_left)]
    have hr : π '' (t ∩ π ⁻¹' v) = v := by
      rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (huv ▸ Set.subset_union_right)]
    refine ⟨t ∩ π ⁻¹' u, t ∩ π ⁻¹' v, Set.Subset.antisymm
      (Set.union_subset Set.inter_subset_left Set.inter_subset_left) fun w hwt ↦
        (huv.symm ▸ Set.mem_image_of_mem π hwt : π w ∈ u ∪ v).elim
          (fun h1 ↦ Or.inl ⟨hwt, h1⟩) (fun h2 ↦ Or.inr ⟨hwt, h2⟩), hs.symm ▸ hu, hr.symm ▸ hv⟩
  | imp _ _ ih₁ ih₂ =>
    simp only [map_imp, teamModels_imp, ih₁, ih₂]
    refine ⟨fun h s hs hψ ↦ ?_, fun h s hs hψ ↦ h _ (Set.image_mono hs) hψ⟩
    have himg : π '' (t ∩ π ⁻¹' s) = s := by
      rw [Set.image_inter_preimage, Set.inter_eq_right.mpr hs]
    rw [← himg] at hψ ⊢; exact h _ Set.inter_subset_left hψ

/-- Exact conservativity of team semantics along `DepFormula.ofIntFormula`. -/
@[simp, grind =] theorem teamModels_ofIntFormula_iff (t : PropTeam P) (φ : IntFormula P) :
    (ofIntFormula φ).TeamModels t ↔ φ.TeamModels t := by
  induction φ generalizing t with
  | var _ | bot => rfl | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

end TeamSemantics
end DepFormula

/-! ### Propositional Dependence Logic `inqBTensor` and Dependence Atoms -/

section DependenceLogicAndAtoms

/-- Propositional dependence logic $\mathsf{InqB}^\otimes$: all formulas of
$\mathcal{L}_{\mathsf{IPC}}^\otimes$ supported by every propositional team `t : PropTeam ℕ`. -/
def inqBTensor : Set (DepFormula ℕ) := {φ : DepFormula ℕ | ∀ t : PropTeam ℕ, φ.TeamModels t}

lemma inqBTensor_def : inqBTensor = {φ : DepFormula ℕ | ∀ t : PropTeam ℕ, φ.TeamModels t} := rfl

@[simp, grind =] lemma mem_inqBTensor_iff {φ : DepFormula ℕ} :
    φ ∈ inqBTensor ↔ ∀ t : PropTeam ℕ, φ.TeamModels t := Iff.rfl

/-- A formula belongs to `inqBTensor` iff it is supported by the universal team `Set.univ`. -/
theorem mem_inqBTensor_iff_teamModels_univ {φ : DepFormula ℕ} :
    φ ∈ inqBTensor ↔ φ.TeamModels Set.univ :=
  ⟨fun h ↦ h Set.univ, fun h t ↦ h.anti (Set.subset_univ t)⟩

/-- Conservative extension $\mathsf{InqB} \subseteq \mathsf{InqB}^\otimes$ along `ofIntFormula`. -/
@[grind =] theorem ofIntFormula_mem_inqBTensor_iff (φ : IntFormula ℕ) :
    DepFormula.ofIntFormula φ ∈ inqBTensor ↔ φ ∈ inqB :=
  forall_congr' fun t ↦ DepFormula.teamModels_ofIntFormula_iff t φ

/-- Set-level inclusion $\mathrm{ofIntFormula}''(\mathsf{InqB}) \subseteq \mathsf{InqB}^\otimes$. -/
theorem image_ofIntFormula_inqB_subset_inqBTensor : DepFormula.ofIntFormula '' inqB ⊆ inqBTensor :=
  by rintro _ ⟨φ, hφ, rfl⟩; exact (ofIntFormula_mem_inqBTensor_iff φ).mpr hφ

/-- Tensor excluded middle $p \otimes \neg p$ is valid in propositional dependence logic. -/
theorem var_tensor_neg_mem_inqBTensor (p : ℕ) :
    ((DepFormula.var p).tensor (DepFormula.var p).neg) ∈ inqBTensor := fun t ↦ by
  refine ⟨{w ∈ t | w p = true}, {w ∈ t | w p = false}, Set.Subset.antisymm
    (Set.union_subset (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.1)) fun w hwt ↦ by
      cases hwp : w p <;> [exact Or.inr ⟨hwt, hwp⟩; exact Or.inl ⟨hwt, hwp⟩],
    fun _ hw ↦ hw.2, (DepFormula.teamModels_neg_iff_forall_singleton _ _).mpr fun w hw hsing ↦ ?_⟩
  exact Bool.false_ne_true (hw.2.symm.trans (hsing w rfl))

/-- Proper extension witness: $p \otimes \neg p \in \mathsf{InqB}^\otimes$ lies outside the
syntactic image of `IntFormula`. -/
theorem var_tensor_neg_mem_sdiff_image_inqB (p : ℕ) :
    ((DepFormula.var p).tensor (DepFormula.var p).neg) ∈
      inqBTensor \ (DepFormula.ofIntFormula '' inqB) :=
  ⟨var_tensor_neg_mem_inqBTensor p, by rintro ⟨φ, _, hφ⟩; cases φ <;> cases hφ⟩

section DependenceAtoms
variable {P : Type u}

/-- Decided (polarized) atom $p \lor \neg p$ in `IntFormula P`. -/
def IntFormula.decidedAtom (p : P) : IntFormula P := (IntFormula.var p).or (IntFormula.var p).neg

lemma IntFormula.decidedAtom_def (p : P) :
    IntFormula.decidedAtom p = (IntFormula.var p).or (IntFormula.var p).neg := rfl

/-- Propositional dependence atom $=(p_0, \dots, p_{n-1}, q)$ in `IntFormula P`. -/
def IntFormula.propDepAtom (ps : List P) (q : P) : IntFormula P :=
  (ps.foldr (fun p acc ↦ (IntFormula.decidedAtom p).and acc) IntFormula.top).imp
    (IntFormula.decidedAtom q)

lemma IntFormula.propDepAtom_def (ps : List P) (q : P) : IntFormula.propDepAtom ps q =
    (ps.foldr (fun p acc ↦ (IntFormula.decidedAtom p).and acc) IntFormula.top).imp
      (IntFormula.decidedAtom q) := rfl

/-- Decided (polarized) atom $p \lor \neg p$ in `DepFormula P`. -/
def DepFormula.decidedAtom (p : P) : DepFormula P := (DepFormula.var p).or (DepFormula.var p).neg

lemma DepFormula.decidedAtom_def (p : P) :
    DepFormula.decidedAtom p = (DepFormula.var p).or (DepFormula.var p).neg := rfl

/-- Propositional dependence atom $=(p_0, \dots, p_{n-1}, q)$ in `DepFormula P`. -/
def DepFormula.propDepAtom (ps : List P) (q : P) : DepFormula P :=
  (ps.foldr (fun p acc ↦ (DepFormula.decidedAtom p).and acc) (DepFormula.imp .bot .bot)).imp
    (DepFormula.decidedAtom q)

lemma DepFormula.propDepAtom_def (ps : List P) (q : P) : DepFormula.propDepAtom ps q =
    (ps.foldr (fun p acc ↦ (DepFormula.decidedAtom p).and acc) (DepFormula.imp .bot .bot)).imp
      (DepFormula.decidedAtom q) := rfl

@[simp, grind =] lemma DepFormula.ofIntFormula_decidedAtom (p : P) :
    DepFormula.ofIntFormula (IntFormula.decidedAtom p) = DepFormula.decidedAtom p := rfl

/-- Syntactic compatibility: `IntFormula.propDepAtom` embeds directly into `DepFormula.propDepAtom`
without any occurrence of `.tensor`. -/
@[simp, grind =] theorem DepFormula.ofIntFormula_propDepAtom (ps : List P) (q : P) :
    DepFormula.ofIntFormula (IntFormula.propDepAtom ps q) = DepFormula.propDepAtom ps q := by
  rw [IntFormula.propDepAtom_def, DepFormula.propDepAtom_def, DepFormula.ofIntFormula_imp]
  congr 1; induction ps with | nil => rfl | cons _ _ ih => simp [ih]

/-- Team semantics of `decidedAtom p`: `t ⊨ p ∨ ¬ p` iff `w p` is constant across `w ∈ t`. -/
theorem DepFormula.teamModels_decidedAtom_iff (t : PropTeam P) (p : P) :
    (DepFormula.decidedAtom p).TeamModels t ↔ ∀ w₁ ∈ t, ∀ w₂ ∈ t, w₁ p = w₂ p := by
  rw [DepFormula.decidedAtom_def, DepFormula.teamModels_or, DepFormula.teamModels_var,
    DepFormula.teamModels_neg_iff_forall_singleton]
  refine ⟨fun h w₁ hw₁ w₂ hw₂ ↦ h.elim (fun ht ↦ (ht w₁ hw₁).trans (ht w₂ hw₂).symm) fun hf ↦ ?_,
    fun h ↦ ?_⟩
  · have h1 : w₁ p = false := Bool.eq_false_iff.mpr fun h1 ↦ hf w₁ hw₁ (by simp [h1])
    have h2 : w₂ p = false := Bool.eq_false_iff.mpr fun h2 ↦ hf w₂ hw₂ (by simp [h2])
    exact h1.trans h2.symm
  · rcases Set.eq_empty_or_nonempty t with rfl | ⟨w₀, hw₀⟩
    · exact Or.inl fun _ hw ↦ hw.elim
    · cases hw₀p : w₀ p
      · exact Or.inr fun w hw hsing ↦
          Bool.false_ne_true (hw₀p.symm.trans ((h w₀ hw₀ w hw).trans (hsing w rfl)))
      · exact Or.inl fun w hw ↦ (h w hw w₀ hw₀).trans hw₀p

/-- Functional-dependence team characterization of `DepFormula.propDepAtom ps q`. -/
theorem DepFormula.teamModels_propDepAtom_iff (t : PropTeam P) (ps : List P) (q : P) :
    (DepFormula.propDepAtom ps q).TeamModels t ↔
      ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q := by
  have hfold : ∀ s : PropTeam P,
      (ps.foldr (fun p acc ↦ (DepFormula.decidedAtom p).and acc)
        (DepFormula.imp .bot .bot)).TeamModels s ↔
        ∀ p ∈ ps, ∀ w₁ ∈ s, ∀ w₂ ∈ s, w₁ p = w₂ p := fun s ↦ by
    induction ps with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.foldr_cons, DepFormula.teamModels_and,
        DepFormula.teamModels_decidedAtom_iff, ih, List.mem_cons, forall_eq_or_imp]
  rw [DepFormula.propDepAtom_def, DepFormula.teamModels_imp]
  refine ⟨fun h w₁ hw₁ w₂ hw₂ hagree ↦ ?_, fun h s hst hs ↦ ?_⟩
  · have hs := (hfold {w₁, w₂}).mpr fun p hp u hu v hv ↦ by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact hagree p hp
      · exact (hagree p hp).symm
      · rfl
    exact (DepFormula.teamModels_decidedAtom_iff {w₁, w₂} q).mp
      (h {w₁, w₂} (Set.pair_subset hw₁ hw₂) hs) w₁ (Or.inl rfl) w₂ (Or.inr rfl)
  · exact (DepFormula.teamModels_decidedAtom_iff s q).mpr fun w₁ hw₁ w₂ hw₂ ↦
      h w₁ (hst hw₁) w₂ (hst hw₂) fun p hp ↦ (hfold s).mp hs p hp w₁ hw₁ w₂ hw₂

/-- Functional-dependence team characterization of `IntFormula.propDepAtom ps q`. -/
theorem IntFormula.teamModels_propDepAtom_iff (t : PropTeam P) (ps : List P) (q : P) :
    (IntFormula.propDepAtom ps q).TeamModels t ↔
      ∀ w₁ ∈ t, ∀ w₂ ∈ t, (∀ p ∈ ps, w₁ p = w₂ p) → w₁ q = w₂ q := by
  rw [← DepFormula.teamModels_ofIntFormula_iff, DepFormula.ofIntFormula_propDepAtom,
    DepFormula.teamModels_propDepAtom_iff]

end DependenceAtoms
end DependenceLogicAndAtoms

/-! ### Nakov–Quadrellaro $\mathsf{InqB}^\otimes$-Algebras -/

/-- An $\mathsf{InqB}^\otimes$-algebra (Nakov–Quadrellaro): a Heyting algebra validating Medvedev's
logic `mlLogic`, equipped with a commutative binary tensor operation `tensorOp` (`⊗`) that coincides
with Boolean join `(xᶜ ⊓ yᶜ)ᶜ` on regular elements, distributes over `⊔`, and satisfies the
implication congruence law `(x ⇨ z) ⊓ (y ⇨ k) ≤ tensorOp x y ⇨ tensorOp z k`. -/
class InqBTensorAlgebra (A : Type*) extends HeytingAlgebra A where
  /-- Binary split-disjunction (tensor) operation `⊗` on `A`. -/
  tensorOp : A → A → A
  /-- The Heyting reduct validates Medvedev's logic `mlLogic`. -/
  ml_valid : ∀ φ ∈ mlLogic, HeytingValid A φ
  /-- On regular elements, `tensorOp` coincides with the Boolean join `(xᶜ ⊓ yᶜ)ᶜ`. -/
  tensorOp_eq_of_isRegular : ∀ x y : A,
    Heyting.IsRegular x → Heyting.IsRegular y → tensorOp x y = (xᶜ ⊓ yᶜ)ᶜ
  /-- `tensorOp` is commutative. -/
  tensorOp_comm : ∀ x y : A, tensorOp x y = tensorOp y x
  /-- `tensorOp` distributes on the left over binary joins `⊔`. -/
  tensorOp_sup_left : ∀ x y z : A, tensorOp x (y ⊔ z) = tensorOp x y ⊔ tensorOp x z
  /-- Heyting implication congruence law for `tensorOp`. -/
  himp_inf_himp_le_tensorOp : ∀ x y z k : A,
    (x ⇨ z) ⊓ (y ⇨ k) ≤ tensorOp x y ⇨ tensorOp z k

section InqBTensorAlgebraAPI

/-- Recursive evaluation of a `DepFormula P` on any Heyting algebra `A` equipped with an arbitrary
binary operation `op` interpreting `.tensor`. -/
def DepFormula.evalWithOp {P A : Type*} [HeytingAlgebra A] (op : A → A → A) (v : P → A) :
    DepFormula P → A
  | .var p => v p | .bot => ⊥ | .top => ⊤
  | .and ψ χ => ψ.evalWithOp op v ⊓ χ.evalWithOp op v
  | .tensor ψ χ => op (ψ.evalWithOp op v) (χ.evalWithOp op v)
  | .or ψ χ => ψ.evalWithOp op v ⊔ χ.evalWithOp op v
  | .imp ψ χ => ψ.evalWithOp op v ⇨ χ.evalWithOp op v

namespace DepFormula
variable {P A : Type*} [HeytingAlgebra A] (op : A → A → A) (v : P → A)
@[simp, grind =] lemma evalWithOp_var (p : P) : (var p).evalWithOp op v = v p := rfl

@[simp, grind =] lemma evalWithOp_bot : (bot : DepFormula P).evalWithOp op v = ⊥ := rfl

@[simp, grind =] lemma evalWithOp_top : (top : DepFormula P).evalWithOp op v = ⊤ := rfl

@[simp, grind =] lemma evalWithOp_and (ψ χ : DepFormula P) :
    (ψ.and χ).evalWithOp op v = ψ.evalWithOp op v ⊓ χ.evalWithOp op v := rfl

@[simp, grind =] lemma evalWithOp_tensor (ψ χ : DepFormula P) :
    (ψ.tensor χ).evalWithOp op v = op (ψ.evalWithOp op v) (χ.evalWithOp op v) := rfl

@[simp, grind =] lemma evalWithOp_or (ψ χ : DepFormula P) :
    (ψ.or χ).evalWithOp op v = ψ.evalWithOp op v ⊔ χ.evalWithOp op v := rfl

@[simp, grind =] lemma evalWithOp_imp (ψ χ : DepFormula P) :
    (ψ.imp χ).evalWithOp op v = ψ.evalWithOp op v ⇨ χ.evalWithOp op v := rfl

@[simp, grind =] lemma evalWithOp_neg (φ : DepFormula P) :
    φ.neg.evalWithOp op v = (φ.evalWithOp op v)ᶜ := by
  rw [neg_def, evalWithOp_imp, evalWithOp_bot, himp_bot]

@[simp, grind =] lemma evalWithOp_ofIntFormula (φ : IntFormula P) :
    (ofIntFormula φ).evalWithOp op v = φ.eval v := by induction φ <;> simp [*]
end DepFormula

namespace InqBTensorAlgebra
variable {A : Type*} [InqBTensorAlgebra A]

/-- Every `InqBTensorAlgebra` validates all `ndAxiom k` (`k : ℕ`). -/
theorem ndAxiom_valid (k : ℕ) : HeytingValid A (ndAxiom k) :=
  ml_valid (ndAxiom k) (kpLogic_le_mlLogic (ndLogic_le_kpLogic (ndAxiom_mem_ndLogic k)))

/-- `tensorOp` distributes on the right over binary joins `⊔`. -/
theorem tensorOp_sup_right (x y z : A) :
    tensorOp (x ⊔ y) z = tensorOp x z ⊔ tensorOp y z := by
  rw [tensorOp_comm, tensorOp_sup_left, tensorOp_comm z x, tensorOp_comm z y]

/-- `tensorOp` is monotone in both arguments. -/
theorem tensorOp_mono {x₁ x₂ y₁ y₂ : A} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    tensorOp x₁ y₁ ≤ tensorOp x₂ y₂ := by
  have h := himp_inf_himp_le_tensorOp x₁ y₁ x₂ y₂
  rw [himp_eq_top_iff.mpr hx, himp_eq_top_iff.mpr hy, top_inf_eq, top_le_iff,
    himp_eq_top_iff] at h
  exact h

/-- `tensorOp` on regular elements also equals `(x ⊔ y)ᶜᶜ`. -/
theorem tensorOp_eq_sup_compl_compl_of_isRegular {x y : A}
    (hx : Heyting.IsRegular x) (hy : Heyting.IsRegular y) : tensorOp x y = (x ⊔ y)ᶜᶜ := by
  rw [tensorOp_eq_of_isRegular x y hx hy, compl_sup]

/-- For regular `x`, `tensorOp ⊥ x = x`. -/
theorem tensorOp_bot_left {x : A} (hx : Heyting.IsRegular x) : tensorOp ⊥ x = x := by
  rw [tensorOp_eq_sup_compl_compl_of_isRegular Heyting.isRegular_bot hx, bot_sup_eq, hx.eq]

/-- For regular `x`, `tensorOp x ⊥ = x`. -/
theorem tensorOp_bot_right {x : A} (hx : Heyting.IsRegular x) : tensorOp x ⊥ = x := by
  rw [tensorOp_comm, tensorOp_bot_left hx]

/-- `tensorOp ⊤ x = ⊤` for all `x : A`. -/
@[simp] theorem tensorOp_top_left (x : A) : tensorOp ⊤ x = ⊤ :=
  top_unique <| by
    calc (⊤ : A) = tensorOp ⊤ ⊥ := by
          rw [tensorOp_eq_sup_compl_compl_of_isRegular Heyting.isRegular_top Heyting.isRegular_bot,
            top_sup_eq, Heyting.isRegular_top.eq]
      _ ≤ tensorOp ⊤ x := tensorOp_mono le_rfl bot_le

/-- `tensorOp x ⊤ = ⊤` for all `x : A`. -/
@[simp] theorem tensorOp_top_right (x : A) : tensorOp x ⊤ = ⊤ := by
  rw [tensorOp_comm, tensorOp_top_left]

/-- Every Boolean algebra is canonically an `InqBTensorAlgebra` with `tensorOp := (· ⊔ ·)`. -/
@[instance_reducible]
def ofBooleanAlgebra (B : Type*) [BooleanAlgebra B] : InqBTensorAlgebra B where
  tensorOp := (· ⊔ ·)
  ml_valid φ hφ := HeytingValid.of_classicIntProvable
    ((heytingValid_bool_iff_classicIntProvable φ).mp (fun v ↦ by
      have h : HeytingValid Bool φ := by
        have hcpc : φ ∈ cpcLogic := mlLogic_le_cpcLogic hφ
        rw [← HeytAlg.logic_bool] at hcpc
        exact hcpc
      exact h v))
  tensorOp_eq_of_isRegular x y _ _ := by rw [← compl_sup, compl_compl]
  tensorOp_comm := sup_comm
  tensorOp_sup_left x y z := sup_sup_distrib_left x y z
  himp_inf_himp_le_tensorOp x y z k := by
    rw [le_himp_iff, inf_sup_left]
    exact sup_le
      ((inf_le_inf_right x inf_le_left).trans (himp_inf_le.trans le_sup_left))
      ((inf_le_inf_right y inf_le_right).trans (himp_inf_le.trans le_sup_right))

end InqBTensorAlgebra

/-- In `Heyting.Regular A`, any `BooleanAlgebra` structure sharing `⊓` and `ᶜ` necessarily has
join equal to `(xᶜ ⊓ yᶜ)ᶜ`. -/
theorem regular_sup_unique_of_booleanAlgebra {A : Type*} [HeytingAlgebra A]
    (B : BooleanAlgebra (Heyting.Regular A))
    (hinf : ∀ a b : Heyting.Regular A, @Min.min _ B.toMin a b = a ⊓ b)
    (hcompl : ∀ a : Heyting.Regular A, @Compl.compl _ B.toCompl a = aᶜ)
    (x y : Heyting.Regular A) :
    ((@Max.max _ B.toMax x y : Heyting.Regular A) : A) = ((x : A)ᶜ ⊓ (y : A)ᶜ)ᶜ := by
  have hdm : @Max.max _ B.toMax x y = (xᶜ ⊓ yᶜ)ᶜ := by
    calc @Max.max _ B.toMax x y
        = @Compl.compl _ B.toCompl (@Compl.compl _ B.toCompl (@Max.max _ B.toMax x y)) :=
            (@compl_compl _ B _).symm
      _ = @Compl.compl _ B.toCompl
            (@Min.min _ B.toMin (@Compl.compl _ B.toCompl x) (@Compl.compl _ B.toCompl y)) := by
            rw [@compl_sup _ B.toBiheytingAlgebra.toHeytingAlgebra]
      _ = (xᶜ ⊓ yᶜ)ᶜ := by rw [hcompl x, hcompl y, hinf, hcompl]
  rw [hdm]; rfl

/-- Purely equational variety presentation of `InqBTensorAlgebra` on a Heyting algebra `A`
equipped with a binary operation `op : A → A → A`. -/
def IsEquationalInqBTensorOp {A : Type*} [HeytingAlgebra A] (op : A → A → A) : Prop :=
  (∀ φ ∈ mlLogic, HeytingValid A φ) ∧ (∀ x y : A, op x y = op y x) ∧
  (∀ x y : A, op (xᶜᶜ) (yᶜᶜ) = (xᶜ ⊓ yᶜ)ᶜ) ∧
  (∀ x y z : A, op x (y ⊔ z) = op x y ⊔ op x z) ∧
  (∀ x y z k : A, ((x ⇨ z) ⊓ (y ⇨ k)) ⇨ (op x y ⇨ op z k) = ⊤)

@[simp, grind =] lemma isEquationalInqBTensorOp_iff {A : Type*} [HeytingAlgebra A]
    (op : A → A → A) :
    IsEquationalInqBTensorOp op ↔
      (∀ φ ∈ mlLogic, HeytingValid A φ) ∧ (∀ x y : A, op x y = op y x) ∧
      (∀ x y : A, op (xᶜᶜ) (yᶜᶜ) = (xᶜ ⊓ yᶜ)ᶜ) ∧
      (∀ x y z : A, op x (y ⊔ z) = op x y ⊔ op x z) ∧
      (∀ x y z k : A, ((x ⇨ z) ⊓ (y ⇨ k)) ⇨ (op x y ⇨ op z k) = ⊤) := Iff.rfl

/-- Every `InqBTensorAlgebra` satisfies the purely equational characterization. -/
theorem isEquationalInqBTensorOp_tensorOp (A : Type*) [InqBTensorAlgebra A] :
    IsEquationalInqBTensorOp (InqBTensorAlgebra.tensorOp (A := A)) :=
  ⟨InqBTensorAlgebra.ml_valid, InqBTensorAlgebra.tensorOp_comm, fun x y ↦ by
      rw [InqBTensorAlgebra.tensorOp_eq_of_isRegular xᶜᶜ yᶜᶜ (Heyting.isRegular_compl xᶜ)
        (Heyting.isRegular_compl yᶜ), compl_compl_compl, compl_compl_compl],
    InqBTensorAlgebra.tensorOp_sup_left,
    fun x y z k ↦ himp_eq_top_iff.mpr (InqBTensorAlgebra.himp_inf_himp_le_tensorOp x y z k)⟩

/-- Construct an `InqBTensorAlgebra` from `IsEquationalInqBTensorOp`. -/
@[instance_reducible]
def inqBTensorAlgebraOfEquational {A : Type*} [HeytingAlgebra A] (op : A → A → A)
    (hop : IsEquationalInqBTensorOp op) : InqBTensorAlgebra A where
  tensorOp := op
  ml_valid := hop.1
  tensorOp_comm := hop.2.1
  tensorOp_eq_of_isRegular x y hx hy := by rw [← hx.eq, ← hy.eq, hop.2.2.1 x y, hx.eq, hy.eq]
  tensorOp_sup_left := hop.2.2.2.1
  himp_inf_himp_le_tensorOp x y z k := himp_eq_top_iff.mp (hop.2.2.2.2 x y z k)

@[simp] lemma tensorOp_inqBTensorAlgebraOfEquational {A : Type*} [HeytingAlgebra A]
    (op : A → A → A) (hop : IsEquationalInqBTensorOp op) :
    (inqBTensorAlgebraOfEquational op hop).tensorOp = op := rfl

/-- Degeneracy of the literal iterated-implication identity
`(x ⇨ z) ⇨ (y ⇨ k) = op x y ⇨ op z k`: any Heyting algebra satisfying it is trivial. -/
theorem subsingleton_of_literal_himp_tensorOp_eq {A : Type*} [HeytingAlgebra A] (op : A → A → A)
    (h : ∀ x y z k : A, (x ⇨ z) ⇨ (y ⇨ k) = op x y ⇨ op z k) : Subsingleton A := by
  have h1 := h ⊥ ⊤ ⊥ ⊥; have h2 := h ⊥ ⊤ ⊤ ⊤; have h3 := h ⊤ ⊤ ⊥ ⊥
  rw [himp_self, top_himp, top_himp] at h1
  rw [himp_top, himp_self, himp_self] at h2
  have hle : op ⊤ ⊤ ⇨ op ⊥ ⊥ ≤ op ⊥ ⊤ ⇨ op ⊥ ⊥ := himp_le_himp_right (himp_eq_top_iff.mp h2.symm)
  rw [← h3, himp_self, ← h1] at hle
  exact subsingleton_of_top_le_bot hle

/-- Concrete refutation of the literal iterated-implication identity on `Bool`. -/
theorem not_forall_literal_himp_tensorOp_eq_bool :
    ¬ ∀ x y z k : Bool, (x ⇨ z) ⇨ (y ⇨ k) = (x ⊔ y) ⇨ (z ⊔ k) := fun h ↦
  Bool.false_ne_true ((subsingleton_of_literal_himp_tensorOp_eq (· ⊔ ·) h).elim false true)

/-- An unbundled $\mathsf{InqB}^\otimes$-algebra homomorphism: a Heyting algebra homomorphism
preserving `InqBTensorAlgebra.tensorOp`. -/
def IsInqBTensorHom {A B : Type*} [InqBTensorAlgebra A] [InqBTensorAlgebra B] (f : A → B) : Prop :=
  HeytingAlgebra.IsHeytingHom f ∧
    ∀ x y : A, f (InqBTensorAlgebra.tensorOp x y) = InqBTensorAlgebra.tensorOp (f x) (f y)

@[simp, grind =] lemma isInqBTensorHom_iff {A B : Type*} [InqBTensorAlgebra A] [InqBTensorAlgebra B]
    {f : A → B} :
    IsInqBTensorHom f ↔ HeytingAlgebra.IsHeytingHom f ∧
      ∀ x y : A, f (InqBTensorAlgebra.tensorOp x y) = InqBTensorAlgebra.tensorOp (f x) (f y) :=
  Iff.rfl

private lemma exists_nonempty_finset_isRegular_sup_eq {A : Type*} [HeytingAlgebra A]
    (hnd : ∀ k : ℕ, HeytingValid A (ndAxiom k)) (hreg : Heyting.IsRegularlyGenerated A) (x : A) :
    ∃ S : Finset A, S.Nonempty ∧ (∀ r ∈ S, Heyting.IsRegular r) ∧ S.sup id = x := by
  classical
  obtain ⟨S₀, hS₀, hx⟩ := (HeytingSubalgebra.mem_regularClosure_iff_finset_sup_of_ndAxiom hnd x).mp
    (Heyting.isRegularlyGenerated_iff_forall_mem_closure.mp hreg x)
  refine ⟨insert ⊥ S₀, Finset.insert_nonempty ⊥ S₀, fun r hr ↦
    (Finset.mem_insert.mp hr).elim (fun h ↦ h ▸ Heyting.isRegular_bot) (hS₀ r), by
      rw [Finset.sup_insert, id_eq, bot_sup_eq, hx]⟩

/-- Product-join formula for `tensorOp` on nonempty finite joins of regular elements. -/
theorem InqBTensorAlgebra.tensorOp_finset_sup_nonempty {A α β : Type*} [InqBTensorAlgebra A]
    {S : Finset α} {T : Finset β} (hS_ne : S.Nonempty) (hT_ne : T.Nonempty)
    (f : α → A) (g : β → A) (hS : ∀ a ∈ S, Heyting.IsRegular (f a))
    (hT : ∀ b ∈ T, Heyting.IsRegular (g b)) :
    InqBTensorAlgebra.tensorOp (S.sup f) (T.sup g) =
      (S ×ˢ T).sup (fun p ↦ (f p.1 ⊔ g p.2)ᶜᶜ) := by
  classical
  have hright : ∀ x : A, Heyting.IsRegular x → ∀ {U : Finset β}, U.Nonempty →
      (∀ b ∈ U, Heyting.IsRegular (g b)) →
      InqBTensorAlgebra.tensorOp x (U.sup g) = U.sup (fun b ↦ (x ⊔ g b)ᶜᶜ) := by
    intro x hx U; induction U using Finset.induction_on with
    | empty => intro h; exact (Finset.not_nonempty_empty h).elim
    | @insert b U' _ ih =>
      intro _ hU; have hgb := hU b (Finset.mem_insert_self b U')
      rcases U'.eq_empty_or_nonempty with rfl | hU'
      · simpa using InqBTensorAlgebra.tensorOp_eq_sup_compl_compl_of_isRegular hx hgb
      · rw [Finset.sup_insert, InqBTensorAlgebra.tensorOp_sup_left,
          InqBTensorAlgebra.tensorOp_eq_sup_compl_compl_of_isRegular hx hgb,
          ih hU' (fun y hy ↦ hU y (Finset.mem_insert_of_mem hy)), Finset.sup_insert]
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS_ne).elim
  | @insert a S' _ ihS =>
    have hfa := hS a (Finset.mem_insert_self a S')
    have hprod : insert a S' ×ˢ T =
        T.map ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ ∪ S' ×ˢ T := by
      ext ⟨x, y⟩; simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_map]
      refine ⟨by rintro ⟨rfl | hx, hy⟩; exacts [Or.inl ⟨y, hy, rfl⟩, Or.inr ⟨hx, hy⟩], ?_⟩
      rintro (⟨b, hb, h⟩ | ⟨hx, hy⟩)
      · cases h; exact ⟨Or.inl rfl, hb⟩
      · exact ⟨Or.inr hx, hy⟩
    rcases S'.eq_empty_or_nonempty with rfl | hS'
    · rw [hprod, Finset.empty_product, Finset.union_empty, Finset.insert_empty,
        Finset.sup_singleton, hright (f a) hfa hT_ne hT, Finset.sup_map]; rfl
    · rw [Finset.sup_insert, InqBTensorAlgebra.tensorOp_sup_right, hright (f a) hfa hT_ne hT,
        ihS hS' (fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)), hprod, Finset.sup_union,
        Finset.sup_map]; rfl

/-- Uniqueness of `tensorOp` on any regularly generated `InqBTensorAlgebra`. -/
theorem tensorOp_eq_of_isRegularlyGenerated {A : Type*} [H : HeytingAlgebra A]
    (hreg : Heyting.IsRegularlyGenerated A) (inst₁ inst₂ : InqBTensorAlgebra A)
    (h₁ : inst₁.toHeytingAlgebra = H) (h₂ : inst₂.toHeytingAlgebra = H) (x y : A) :
    @InqBTensorAlgebra.tensorOp A inst₁ x y = @InqBTensorAlgebra.tensorOp A inst₂ x y := by
  have hop₁ := @isEquationalInqBTensorOp_tensorOp A inst₁
  have hop₂ := @isEquationalInqBTensorOp_tensorOp A inst₂
  cases inst₁; cases inst₂; cases h₁; cases h₂
  let I₁ : InqBTensorAlgebra A := inqBTensorAlgebraOfEquational _ hop₁
  let I₂ : InqBTensorAlgebra A := inqBTensorAlgebraOfEquational _ hop₂
  obtain ⟨S, hS_ne, hS_reg, rfl⟩ :=
    exists_nonempty_finset_isRegular_sup_eq (@InqBTensorAlgebra.ndAxiom_valid A I₁) hreg x
  obtain ⟨T, hT_ne, hT_reg, rfl⟩ :=
    exists_nonempty_finset_isRegular_sup_eq (@InqBTensorAlgebra.ndAxiom_valid A I₁) hreg y
  exact (@InqBTensorAlgebra.tensorOp_finset_sup_nonempty A _ _ I₁ S T hS_ne hT_ne id id hS_reg
    hT_reg).trans (@InqBTensorAlgebra.tensorOp_finset_sup_nonempty A _ _ I₂ S T hS_ne hT_ne id id
      hS_reg hT_reg).symm

/-- Associativity of `tensorOp` on any regularly generated `InqBTensorAlgebra`. -/
theorem tensorOp_assoc_of_isRegularlyGenerated {A : Type*} [InqBTensorAlgebra A]
    (hreg : Heyting.IsRegularlyGenerated A) (x y z : A) :
    InqBTensorAlgebra.tensorOp (InqBTensorAlgebra.tensorOp x y) z =
      InqBTensorAlgebra.tensorOp x (InqBTensorAlgebra.tensorOp y z) := by
  classical
  have hnd := InqBTensorAlgebra.ndAxiom_valid (A := A)
  obtain ⟨S, hS_ne, hS_reg, rfl⟩ := exists_nonempty_finset_isRegular_sup_eq hnd hreg x
  obtain ⟨T, hT_ne, hT_reg, rfl⟩ := exists_nonempty_finset_isRegular_sup_eq hnd hreg y
  obtain ⟨U, hU_ne, hU_reg, rfl⟩ := exists_nonempty_finset_isRegular_sup_eq hnd hreg z
  rw [InqBTensorAlgebra.tensorOp_finset_sup_nonempty hS_ne hT_ne id id hS_reg hT_reg,
    InqBTensorAlgebra.tensorOp_finset_sup_nonempty (hS_ne.product hT_ne) hU_ne
      (fun p ↦ (id p.1 ⊔ id p.2)ᶜᶜ) id (fun _ _ ↦ Heyting.isRegular_compl _) hU_reg,
    InqBTensorAlgebra.tensorOp_finset_sup_nonempty hT_ne hU_ne id id hT_reg hU_reg,
    InqBTensorAlgebra.tensorOp_finset_sup_nonempty hS_ne (hT_ne.product hU_ne) id
      (fun q ↦ (id q.1 ⊔ id q.2)ᶜᶜ) hS_reg (fun _ _ ↦ Heyting.isRegular_compl _)]
  have hreg_assoc : ∀ a b c : A, ((a ⊔ b)ᶜᶜ ⊔ c)ᶜᶜ = (a ⊔ (b ⊔ c)ᶜᶜ)ᶜᶜ := fun a b c ↦
    congrArg Compl.compl (by rw [compl_sup, compl_compl_compl, compl_sup, compl_sup,
      compl_compl_compl, compl_sup, inf_assoc])
  refine le_antisymm (Finset.sup_le fun ⟨⟨a, b⟩, c⟩ hpq ↦ ?_)
    (Finset.sup_le fun ⟨a, ⟨b, c⟩⟩ hrs ↦ ?_)
  · rcases Finset.mem_product.mp hpq with ⟨hpST, hcU⟩
    rcases Finset.mem_product.mp hpST with ⟨haS, hbT⟩
    dsimp only [id_eq]; rw [hreg_assoc]
    exact Finset.le_sup (f := fun r : A × (A × A) ↦ (r.1 ⊔ (r.2.1 ⊔ r.2.2)ᶜᶜ)ᶜᶜ)
      (b := (a, (b, c))) (Finset.mem_product.mpr ⟨haS, Finset.mem_product.mpr ⟨hbT, hcU⟩⟩)
  · rcases Finset.mem_product.mp hrs with ⟨haS, hsTU⟩
    rcases Finset.mem_product.mp hsTU with ⟨hbT, hcU⟩
    dsimp only [id_eq]; rw [← hreg_assoc]
    exact Finset.le_sup (f := fun pq : (A × A) × A ↦ ((pq.1.1 ⊔ pq.1.2)ᶜᶜ ⊔ pq.2)ᶜᶜ)
      (b := ((a, b), c)) (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨haS, hbT⟩, hcU⟩)

/-- Neutrality `tensorOp x ⊥ = x` on any regularly generated `InqBTensorAlgebra`. -/
theorem tensorOp_bot_right_of_isRegularlyGenerated {A : Type*} [InqBTensorAlgebra A]
    (hreg : Heyting.IsRegularlyGenerated A) (x : A) : InqBTensorAlgebra.tensorOp x ⊥ = x := by
  classical
  obtain ⟨S, hS_ne, hS_reg, rfl⟩ :=
    exists_nonempty_finset_isRegular_sup_eq (InqBTensorAlgebra.ndAxiom_valid (A := A)) hreg x
  rw [show (⊥ : A) = ({⊥} : Finset A).sup id by simp,
    InqBTensorAlgebra.tensorOp_finset_sup_nonempty hS_ne (Finset.singleton_nonempty ⊥) id id hS_reg
      (fun r hr ↦ (Finset.mem_singleton.mp hr) ▸ Heyting.isRegular_bot),
    Finset.product_singleton, Finset.sup_map]
  exact Finset.sup_congr rfl fun r hr ↦ by
    simp only [Function.comp_apply, Function.Embedding.sectL_apply, id_eq, sup_bot_eq]
    exact (hS_reg r hr).eq

/-- Automatic tensor preservation: any Heyting algebra homomorphism out of a regularly generated
`InqBTensorAlgebra` automatically preserves `tensorOp`. -/
theorem isInqBTensorHom_of_isHeytingHom_of_isRegularlyGenerated {A B : Type*}
    [InqBTensorAlgebra A] [InqBTensorAlgebra B] (hreg : Heyting.IsRegularlyGenerated A)
    {f : A → B} (hf : HeytingAlgebra.IsHeytingHom f) : IsInqBTensorHom f := by
  classical
  refine ⟨hf, fun x y ↦ ?_⟩
  let fh : HeytingHom A B := HeytingHom.ofIsHeytingHom hf
  have hfh : f = ⇑fh := (HeytingHom.coe_ofIsHeytingHom hf).symm
  have hnd := InqBTensorAlgebra.ndAxiom_valid (A := A)
  obtain ⟨S, hS_ne, hS_reg, rfl⟩ := exists_nonempty_finset_isRegular_sup_eq hnd hreg x
  obtain ⟨T, hT_ne, hT_reg, rfl⟩ := exists_nonempty_finset_isRegular_sup_eq hnd hreg y
  rw [InqBTensorAlgebra.tensorOp_finset_sup_nonempty hS_ne hT_ne id id hS_reg hT_reg, hfh,
    map_finset_sup, map_finset_sup, map_finset_sup,
    InqBTensorAlgebra.tensorOp_finset_sup_nonempty hS_ne hT_ne (fh ∘ id) (fh ∘ id)
      (fun a ha ↦ (hS_reg a ha).map fh) (fun b hb ↦ (hT_reg b hb).map fh)]
  exact Finset.sup_congr rfl fun p _ ↦ by
    simp only [Function.comp_apply, id_eq, HeytingHomClass.map_compl_compl, map_sup]

end InqBTensorAlgebraAPI

/-! ### Split-Disjunction Tensor on `TeamDownset α` -/

namespace TeamDownset
section Tensor
variable {α : Type*}

/-- Split-disjunction (tensor) operation on `TeamDownset α` for arbitrary `α : Type*`. -/
def tensor (D E : TeamDownset α) : TeamDownset α where
  carrier := {t : Set α | ∃ s r : Set α, s ∪ r = t ∧ s ∈ D ∧ r ∈ E}
  lower' := fun _ s hst ⟨u, v, huv, hu, hv⟩ ↦
    ⟨s ∩ u, s ∩ v, by rw [← Set.inter_union_distrib_left, huv, Set.inter_eq_left.mpr hst],
      D.mem_of_subset hu Set.inter_subset_right, E.mem_of_subset hv Set.inter_subset_right⟩
  empty_mem' := ⟨∅, ∅, Set.empty_union ∅, D.empty_mem, E.empty_mem⟩

@[simp, grind =] lemma mem_tensor {D E : TeamDownset α} {t : Set α} :
    t ∈ D.tensor E ↔ ∃ s r : Set α, s ∪ r = t ∧ s ∈ D ∧ r ∈ E := Iff.rfl

theorem tensor_comm (D E : TeamDownset α) : D.tensor E = E.tensor D := ext fun _ ↦
  ⟨fun ⟨s, r, hsr, hs, hr⟩ ↦ ⟨r, s, Set.union_comm r s ▸ hsr, hr, hs⟩,
   fun ⟨s, r, hsr, hs, hr⟩ ↦ ⟨r, s, Set.union_comm r s ▸ hsr, hr, hs⟩⟩

theorem tensor_assoc (C D E : TeamDownset α) :
    (C.tensor D).tensor E = C.tensor (D.tensor E) := ext fun _ ↦
  ⟨fun ⟨u, c, huc, ⟨a, b, hab, ha, hb⟩, hc⟩ ↦
      ⟨a, b ∪ c, by rw [← Set.union_assoc, hab, huc], ha, ⟨b, c, rfl, hb, hc⟩⟩,
   fun ⟨a, v, hav, ha, ⟨b, c, hbc, hb, hc⟩⟩ ↦
      ⟨a ∪ b, c, by rw [Set.union_assoc, hbc, hav], ⟨a, b, rfl, ha, hb⟩, hc⟩⟩

theorem tensor_sup_left (C D E : TeamDownset α) :
    C.tensor (D ⊔ E) = C.tensor D ⊔ C.tensor E := ext fun _ ↦
  ⟨fun ⟨s, r, hsr, hs, hr⟩ ↦ hr.elim (fun hD ↦ Or.inl ⟨s, r, hsr, hs, hD⟩)
      (fun hE ↦ Or.inr ⟨s, r, hsr, hs, hE⟩),
   fun h ↦ h.elim (fun ⟨s, r, hsr, hs, hD⟩ ↦ ⟨s, r, hsr, hs, Or.inl hD⟩)
      (fun ⟨s, r, hsr, hs, hE⟩ ↦ ⟨s, r, hsr, hs, Or.inr hE⟩)⟩

theorem tensor_eq_of_isRegular {D E : TeamDownset α}
    (hD : Heyting.IsRegular D) (hE : Heyting.IsRegular E) : D.tensor E = (Dᶜ ⊓ Eᶜ)ᶜ := by
  obtain ⟨s, rfl⟩ := isRegular_iff_exists_powerset.mp hD
  obtain ⟨r, rfl⟩ := isRegular_iff_exists_powerset.mp hE
  rw [compl_powerset, compl_powerset, ← powerset_inter, compl_powerset, Set.compl_inter,
    compl_compl, compl_compl]
  refine ext fun t ↦ ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ huv ▸ Set.union_subset_union hu hv, fun ht ↦ ?_⟩
  refine ⟨t ∩ s, t ∩ r, ?_, Set.inter_subset_right, Set.inter_subset_right⟩
  rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr ht]

theorem himp_inf_himp_le_tensor (C D E F : TeamDownset α) :
    (C ⇨ E) ⊓ (D ⇨ F) ≤ C.tensor D ⇨ E.tensor F := fun _ ⟨hCE, hDF⟩ _ hut ⟨s, r, hsr, hs, hr⟩ ↦
  ⟨s, r, hsr, hCE s ((hsr ▸ Set.subset_union_left).trans hut) hs,
    hDF r ((hsr ▸ Set.subset_union_right).trans hut) hr⟩

/-- Exact bridge between `DepFormula.evalWithOp TeamDownset.tensor` under `canonicalValuation P`
and `DepFormula.TeamModels`. -/
theorem mem_evalWithOp_canonicalValuation_iff {P : Type*} (φ : DepFormula P) (t : PropTeam P) :
    t ∈ φ.evalWithOp TeamDownset.tensor (canonicalValuation P) ↔ φ.TeamModels t := by
  induction φ generalizing t with
  | var _ | bot | top => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ =>
    simp only [DepFormula.evalWithOp_tensor, mem_tensor, DepFormula.teamModels_tensor, ih₁, ih₂]

/-- Negative soundness of `inqBTensor` in `TeamDownset α` for arbitrary `α : Type*`. -/
theorem evalWithOp_eq_top_of_mem_inqBTensor {φ : DepFormula ℕ} (hφ : φ ∈ inqBTensor)
    {v : ℕ → TeamDownset α} (hv : IsNegativeValuation v) :
    φ.evalWithOp TeamDownset.tensor v = ⊤ := by
  classical
  let π : α → PropAssignment ℕ := fun x p ↦ decide (({x} : Set α) ∈ v p)
  have hbridge : ∀ (ψ : DepFormula ℕ) (t : Set α),
      t ∈ ψ.evalWithOp TeamDownset.tensor v ↔ ψ.TeamModels (π '' t) := by
    intro ψ; induction ψ with
    | var p =>
      intro t; rw [DepFormula.evalWithOp_var, isRegular_iff_flat.mp (hv p) t,
        DepFormula.teamModels_var]
      exact ⟨by rintro h _ ⟨x, hxt, rfl⟩; exact decide_eq_true (h x hxt),
        fun h x hxt ↦ of_decide_eq_true (h (π x) (Set.mem_image_of_mem π hxt))⟩
    | bot | top => intro t; simp
    | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => intro t; simp [ih₁, ih₂]
    | tensor _ _ ih₁ ih₂ =>
      intro t; simp only [DepFormula.evalWithOp_tensor, mem_tensor, DepFormula.teamModels_tensor,
        ih₁, ih₂]
      refine ⟨fun ⟨s, r, hsr, hs, hr⟩ ↦ ⟨π '' s, π '' r, by rw [← Set.image_union, hsr], hs, hr⟩,
        fun ⟨u, r, hur, hu, hr⟩ ↦ ?_⟩
      have h1 : π '' (t ∩ π ⁻¹' u) = u := by
        rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (hur ▸ Set.subset_union_left)]
      have h2 : π '' (t ∩ π ⁻¹' r) = r := by
        rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (hur ▸ Set.subset_union_right)]
      refine ⟨t ∩ π ⁻¹' u, t ∩ π ⁻¹' r, Set.Subset.antisymm
        (Set.union_subset Set.inter_subset_left Set.inter_subset_left) fun x hxt ↦
          (hur.symm ▸ Set.mem_image_of_mem π hxt : π x ∈ u ∪ r).elim
            (fun h ↦ Or.inl ⟨hxt, h⟩) (fun h ↦ Or.inr ⟨hxt, h⟩), h1.symm ▸ hu, h2.symm ▸ hr⟩
    | imp _ _ ih₁ ih₂ =>
      intro t; simp only [DepFormula.evalWithOp_imp, mem_himp, DepFormula.teamModels_imp, ih₁, ih₂]
      refine ⟨fun h u hut hu ↦ ?_, fun h s hst hs ↦ h (π '' s) (Set.image_mono hst) hs⟩
      have himg : π '' (t ∩ π ⁻¹' u) = u := by
        rw [Set.image_inter_preimage, Set.inter_eq_right.mpr hut]
      rw [← himg] at hu ⊢; exact h _ Set.inter_subset_left hu
  exact ext fun t ↦ by simp [hbridge φ t, hφ (π '' t)]

/-- Every finite `TeamDownset α` (`[Finite α]`) validates `mlLogic`. -/
theorem heytingValid_mlLogic [Finite α] {φ : IntFormula ℕ} (hφ : φ ∈ mlLogic) :
    HeytingValid (TeamDownset α) φ := by
  classical
  cases isEmpty_or_nonempty α with
  | inl _ =>
    have : Subsingleton (TeamDownset α) :=
      ⟨fun D E ↦ ext fun t ↦ by rw [Set.eq_empty_of_isEmpty t]; simp⟩
    exact HeytingValid.of_subsingleton φ
  | inr _ =>
    have := Fintype.ofFinite α
    exact (OrderIso.heytingValid_iff (orderIsoOfEquiv (Fintype.equivFin α)) φ).mpr
      (mem_mlLogic_iff_forall_heytingValid_teamDownset.mp hφ (Fintype.card α) Fintype.card_pos)

/-- Canonical `InqBTensorAlgebra` instance on `TeamDownset α` for every finite `α`. -/
instance instInqBTensorAlgebra [Finite α] : InqBTensorAlgebra (TeamDownset α) where
  tensorOp := tensor
  ml_valid _ hφ := heytingValid_mlLogic hφ
  tensorOp_eq_of_isRegular _ _ hD hE := tensor_eq_of_isRegular hD hE
  tensorOp_comm := tensor_comm
  tensorOp_sup_left := tensor_sup_left
  himp_inf_himp_le_tensorOp := himp_inf_himp_le_tensor

end Tensor
end TeamDownset
