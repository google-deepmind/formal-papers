module

public import PaperLib.Logic.NeighborhoodModal.Syntax
public import Mathlib.Basic.Rel
public import Mathlib.Order.Filter.Basic

import Mathlib.Order.Filter.Map

/-!
# Multimodal Kripke and Filter-Neighborhood Semantics

Relational Kripke semantics (`Formula.kripkeTruthSet`, `Formula.KripkeSatisfies`,
`Formula.KripkeValidOnFrame`, `kripkeFrameLogic`) and filter-neighborhood semantics
(`Formula.nhdTruthSet`, `Formula.NhdSatisfies`, `Formula.NhdValidOnFrame`, `nhdFrameLogic`) for
multimodal propositional logic over arbitrary modality index type $I$ and variable type $P$.
Includes the canonical embedding `kripkeToNhd` of Kripke frames into filter-neighborhood frames,
bundled nonempty frames (`KripkeFrame`, `NeighborhoodFrame`) and frame-class logics
(`kripkeClassLogic`, `nhdClassLogic`, `kripkeFrameClass`, `nhdFrameClass`), soundness of normal
multimodal logics, semantic frame correspondence for $(\mathrm{T})$, $(\mathrm{D})$, $(4)$,
$(\mathrm{sub})$, and $(\mathrm{mix})$, and bounded morphisms (`IsKripkeBoundedMorphism`,
`IsNhdBoundedMorphism`) with satisfaction invariance and logic inclusion under surjections.

## Main declarations

- `MultiModal.Formula.kripkeTruthSet`, `MultiModal.Formula.KripkeSatisfies`,
  `MultiModal.Formula.KripkeValidInModel`, `MultiModal.Formula.KripkeValidOnFrame`,
  `MultiModal.kripkeFrameLogic`: multimodal Kripke satisfaction, validity, and frame logic.
- `MultiModal.Formula.nhdTruthSet`, `MultiModal.Formula.NhdSatisfies`,
  `MultiModal.Formula.NhdValidInModel`, `MultiModal.Formula.NhdValidOnFrame`,
  `MultiModal.nhdFrameLogic`, `MultiModal.isNormalLogic_nhdFrameLogic`: filter-neighborhood
  satisfaction, validity, frame logic, and soundness for normal multimodal logics.
- `MultiModal.kripkeToNhd`, `MultiModal.Formula.nhdTruthSet_kripkeToNhd`,
  `MultiModal.nhdFrameLogic_kripkeToNhd`, `MultiModal.isNormalLogic_kripkeFrameLogic`: principal
  neighborhood embedding of Kripke frames preserving truth sets, validity, and frame logic.
- `MultiModal.KripkeFrame`, `MultiModal.NeighborhoodFrame`, `MultiModal.KripkeFrame.toNeighborhood`,
  `MultiModal.kripkeClassLogic`, `MultiModal.nhdClassLogic`, `MultiModal.kripkeFrameClass`,
  `MultiModal.nhdFrameClass`: bundled nonempty frames and logics/classes of frames.
- `MultiModal.Formula.nhdValidOnFrame_axiomT_iff`, `MultiModal.Formula.nhdValidOnFrame_axiomD_iff`,
  `MultiModal.Formula.nhdValidOnFrame_axiomFour_iff`,
  `MultiModal.Formula.nhdValidOnFrame_axiomSub_iff`,
  `MultiModal.Formula.nhdValidOnFrame_axiomMix_iff`,
  `MultiModal.Formula.kripkeValidOnFrame_axiomT_iff`,
  `MultiModal.Formula.kripkeValidOnFrame_axiomD_iff`,
  `MultiModal.Formula.kripkeValidOnFrame_axiomFour_iff`,
  `MultiModal.Formula.kripkeValidOnFrame_axiomSub_iff`,
  `MultiModal.Formula.kripkeValidOnFrame_axiomMix_iff`: semantic frame correspondence.
- `MultiModal.IsKripkeBoundedMorphism`, `MultiModal.IsNhdBoundedMorphism`,
  `MultiModal.isNhdBoundedMorphism_iff_map_eq`, `MultiModal.isNhdBoundedMorphism_kripkeToNhd_iff`,
  `MultiModal.IsNhdBoundedMorphism.satisfies_iff`,
  `MultiModal.IsNhdBoundedMorphism.logic_subset_of_surjective`,
  `MultiModal.IsKripkeBoundedMorphism.satisfies_iff`,
  `MultiModal.IsKripkeBoundedMorphism.logic_subset_of_surjective`: bounded morphisms and modal
  invariance.

## References

* Rajab Aghamov, Andrey Kudinov, Maik Thanh Nguyen, Jakob Piribauer (2026), On Modal Logics of
  Full Products of Neighborhood Frames, arXiv:2606.31852 (CC-BY-4.0) — originating paper
  introducing the (mix) interaction axiom, (sub)/(mix) equivalence over S4^3, mix-augmented
  filtrations, and FMP for trimodal K/D/T + (mix)
-/

@[expose] public section

universe u v w w₁ w₂ w₃

namespace MultiModal

section KripkeSemantics

namespace Formula

variable {I : Type u} {P : Type v} {W : Type w}

/-- The Kripke truth set $\llbracket \varphi \rrbracket_{R, V} \subseteq W$ of a multimodal
formula $\varphi$ with respect to accessibility relations `R : I → SetRel W W` and atomic
valuation `V : P → Set W`. -/
@[simp, grind =]
def kripkeTruthSet (R : I → SetRel W W) (V : P → Set W) : Formula I P → Set W
  | .bot => ∅
  | .var p => V p
  | .neg φ => (kripkeTruthSet R V φ)ᶜ
  | .and φ ψ => kripkeTruthSet R V φ ∩ kripkeTruthSet R V ψ
  | .box i φ => {w : W | ∀ v : W, (w, v) ∈ R i → v ∈ kripkeTruthSet R V φ}

/-- Structural match expansion of `Formula.kripkeTruthSet`. -/
lemma kripkeTruthSet_def (R : I → SetRel W W) (V : P → Set W) (φ : Formula I P) :
    φ.kripkeTruthSet R V = match φ with
      | .bot => ∅ | .var p => V p | .neg ψ => (ψ.kripkeTruthSet R V)ᶜ
      | .and ψ χ => ψ.kripkeTruthSet R V ∩ χ.kripkeTruthSet R V
      | .box i ψ => {w : W | ∀ v : W, (w, v) ∈ R i → v ∈ ψ.kripkeTruthSet R V} := by
  cases φ <;> rfl

@[simp, grind =] theorem kripkeTruthSet_top (R : I → SetRel W W) (V : P → Set W) :
    (Formula.top : Formula I P).kripkeTruthSet R V = Set.univ := by simp [top_def]

@[simp, grind =] theorem kripkeTruthSet_or (R : I → SetRel W W) (V : P → Set W)
    (φ ψ : Formula I P) :
    (φ.or ψ).kripkeTruthSet R V = φ.kripkeTruthSet R V ∪ ψ.kripkeTruthSet R V := by
  simp [or_def]

@[simp, grind =] theorem kripkeTruthSet_imp (R : I → SetRel W W) (V : P → Set W)
    (φ ψ : Formula I P) :
    (φ.imp ψ).kripkeTruthSet R V = (φ.kripkeTruthSet R V)ᶜ ∪ ψ.kripkeTruthSet R V := by
  simp [imp_def]

@[simp, grind =] theorem kripkeTruthSet_iff (R : I → SetRel W W) (V : P → Set W)
    (φ ψ : Formula I P) :
    (φ.iff ψ).kripkeTruthSet R V =
      ((φ.kripkeTruthSet R V)ᶜ ∪ ψ.kripkeTruthSet R V) ∩
        ((ψ.kripkeTruthSet R V)ᶜ ∪ φ.kripkeTruthSet R V) := by simp [iff_def]

@[simp, grind =] theorem kripkeTruthSet_dia (R : I → SetRel W W) (V : P → Set W) (i : I)
    (φ : Formula I P) :
    (Formula.dia i φ).kripkeTruthSet R V =
      {w : W | ∃ v : W, (w, v) ∈ R i ∧ v ∈ φ.kripkeTruthSet R V} := by
  ext w; simp [dia_def]

/-- Kripke satisfaction $(W, R, V), w \models \varphi$, defined as $w \in \llbracket \varphi
\rrbracket_{R, V}$. -/
def KripkeSatisfies (R : I → SetRel W W) (V : P → Set W) (w : W) (φ : Formula I P) : Prop :=
  w ∈ φ.kripkeTruthSet R V

lemma kripkeSatisfies_def (R : I → SetRel W W) (V : P → Set W) (w : W) (φ : Formula I P) :
    φ.KripkeSatisfies R V w = (w ∈ φ.kripkeTruthSet R V) := rfl

lemma mem_kripkeTruthSet_iff {R : I → SetRel W W} {V : P → Set W} {w : W} {φ : Formula I P} :
    w ∈ φ.kripkeTruthSet R V ↔ φ.KripkeSatisfies R V w := Iff.rfl

@[simp, grind =] theorem kripkeSatisfies_bot {R : I → SetRel W W} {V : P → Set W} {w : W} :
    (Formula.bot : Formula I P).KripkeSatisfies R V w ↔ False := Iff.rfl

@[simp, grind =] theorem kripkeSatisfies_var {R : I → SetRel W W} {V : P → Set W} {w : W}
    {p : P} : (Formula.var p : Formula I P).KripkeSatisfies R V w ↔ w ∈ V p := Iff.rfl

@[simp, grind =] theorem kripkeSatisfies_neg {R : I → SetRel W W} {V : P → Set W} {w : W}
    {φ : Formula I P} : φ.neg.KripkeSatisfies R V w ↔ ¬ φ.KripkeSatisfies R V w := Iff.rfl

@[simp, grind =] theorem kripkeSatisfies_and {R : I → SetRel W W} {V : P → Set W} {w : W}
    {φ ψ : Formula I P} :
    (φ.and ψ).KripkeSatisfies R V w ↔ φ.KripkeSatisfies R V w ∧ ψ.KripkeSatisfies R V w := Iff.rfl

@[simp, grind =] theorem kripkeSatisfies_box {R : I → SetRel W W} {V : P → Set W} {w : W}
    {i : I} {φ : Formula I P} :
    (Formula.box i φ).KripkeSatisfies R V w ↔ ∀ v : W, (w, v) ∈ R i → φ.KripkeSatisfies R V v :=
  Iff.rfl

@[simp, grind =] theorem kripkeSatisfies_top {R : I → SetRel W W} {V : P → Set W} {w : W} :
    (Formula.top : Formula I P).KripkeSatisfies R V w ↔ True := by simp [kripkeSatisfies_def]

@[simp, grind =] theorem kripkeSatisfies_or {R : I → SetRel W W} {V : P → Set W} {w : W}
    {φ ψ : Formula I P} :
    (φ.or ψ).KripkeSatisfies R V w ↔ φ.KripkeSatisfies R V w ∨ ψ.KripkeSatisfies R V w := by
  simp [kripkeSatisfies_def]

@[simp, grind =] theorem kripkeSatisfies_imp {R : I → SetRel W W} {V : P → Set W} {w : W}
    {φ ψ : Formula I P} :
    (φ.imp ψ).KripkeSatisfies R V w ↔ (φ.KripkeSatisfies R V w → ψ.KripkeSatisfies R V w) := by
  simp [kripkeSatisfies_def, imp_iff_not_or]

@[simp, grind =] theorem kripkeSatisfies_iff {R : I → SetRel W W} {V : P → Set W} {w : W}
    {φ ψ : Formula I P} :
    (φ.iff ψ).KripkeSatisfies R V w ↔
      (φ.KripkeSatisfies R V w ↔ ψ.KripkeSatisfies R V w) := by
  simp [iff_def, iff_iff_implies_and_implies]

@[simp, grind =] theorem kripkeSatisfies_dia {R : I → SetRel W W} {V : P → Set W} {w : W}
    {i : I} {φ : Formula I P} :
    (Formula.dia i φ).KripkeSatisfies R V w ↔
      ∃ v : W, (w, v) ∈ R i ∧ φ.KripkeSatisfies R V v := by simp [kripkeSatisfies_def]

@[simp, grind =] theorem kripkeSatisfies_conjList {R : I → SetRel W W} {V : P → Set W} {w : W}
    {l : List (Formula I P)} :
    (conjList l).KripkeSatisfies R V w ↔ ∀ φ ∈ l, φ.KripkeSatisfies R V w := by
  induction l with | nil => simp | cons ψ tl ih => simp [ih]

@[simp, grind =] theorem kripkeSatisfies_disjList {R : I → SetRel W W} {V : P → Set W} {w : W}
    {l : List (Formula I P)} :
    (disjList l).KripkeSatisfies R V w ↔ ∃ φ ∈ l, φ.KripkeSatisfies R V w := by
  induction l with | nil => simp | cons ψ tl ih => simp [ih]

/-- Kripke model validity $(R, V) \models \varphi$: $\varphi$ holds at every world $w \in W$. -/
def KripkeValidInModel (R : I → SetRel W W) (V : P → Set W) (φ : Formula I P) : Prop :=
  ∀ w : W, φ.KripkeSatisfies R V w

lemma kripkeValidInModel_def (R : I → SetRel W W) (V : P → Set W) (φ : Formula I P) :
    φ.KripkeValidInModel R V = ∀ w : W, φ.KripkeSatisfies R V w := rfl

@[simp, grind =] theorem kripkeValidInModel_iff {R : I → SetRel W W} {V : P → Set W}
    {φ : Formula I P} : φ.KripkeValidInModel R V ↔ ∀ w : W, φ.KripkeSatisfies R V w := Iff.rfl

/-- Kripke model validity holds iff $\llbracket \varphi \rrbracket_{R, V} = W$. -/
theorem kripkeValidInModel_iff_truthSet_eq_univ {R : I → SetRel W W} {V : P → Set W}
    {φ : Formula I P} : φ.KripkeValidInModel R V ↔ φ.kripkeTruthSet R V = Set.univ := by
  simp [Set.eq_univ_iff_forall, kripkeSatisfies_def]

/-- Kripke frame validity $R \models \varphi$: $\varphi$ holds in $(W, R, V)$ for all valuations
$V : P \to \mathcal{P}(W)$. -/
def KripkeValidOnFrame (R : I → SetRel W W) (φ : Formula I P) : Prop :=
  ∀ V : P → Set W, φ.KripkeValidInModel R V

lemma kripkeValidOnFrame_def (R : I → SetRel W W) (φ : Formula I P) :
    φ.KripkeValidOnFrame R = ∀ V : P → Set W, φ.KripkeValidInModel R V := rfl

@[simp, grind =] theorem kripkeValidOnFrame_iff {R : I → SetRel W W} {φ : Formula I P} :
    φ.KripkeValidOnFrame R ↔ ∀ (V : P → Set W) (w : W), φ.KripkeSatisfies R V w := Iff.rfl

/-- Truth sets commute with simultaneous uniform substitution via the pullback valuation
$p \mapsto \llbracket \sigma(p) \rrbracket_{R, V}$. -/
theorem kripkeTruthSet_subst {P' : Type*} (R : I → SetRel W W) (V : P' → Set W)
    (σ : P → Formula I P') (φ : Formula I P) :
    (φ.subst σ).kripkeTruthSet R V = φ.kripkeTruthSet R (fun p ↦ (σ p).kripkeTruthSet R V) := by
  induction φ with
  | bot | var _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]

/-- Kripke satisfaction under simultaneous substitution equals satisfaction under the pullback
valuation $p \mapsto \llbracket \sigma(p) \rrbracket_{R, V}$. -/
theorem kripkeSatisfies_subst {P' : Type*} {R : I → SetRel W W} {V : P' → Set W} {w : W}
    {σ : P → Formula I P'} {φ : Formula I P} :
    (φ.subst σ).KripkeSatisfies R V w ↔
      φ.KripkeSatisfies R (fun p ↦ (σ p).kripkeTruthSet R V) w := by
  simp only [kripkeSatisfies_def, kripkeTruthSet_subst]

/-- Kripke truth sets commute with modality relabelling `Formula.mapModality`. -/
theorem kripkeTruthSet_mapModality {I₁ I₂ : Type*} (R : I₂ → SetRel W W) (V : P → Set W)
    (f : I₁ → I₂) (φ : Formula I₁ P) :
    (φ.mapModality f).kripkeTruthSet R V = φ.kripkeTruthSet (fun i ↦ R (f i)) V := by
  induction φ with
  | bot | var _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]

/-- Kripke satisfaction of `φ.mapModality f` over `R` equals satisfaction of `φ` over
`fun i ↦ R (f i)`. -/
theorem kripkeSatisfies_mapModality {I₁ I₂ : Type*} {R : I₂ → SetRel W W} {V : P → Set W} {w : W}
    {f : I₁ → I₂} {φ : Formula I₁ P} :
    (φ.mapModality f).KripkeSatisfies R V w ↔ φ.KripkeSatisfies (fun i ↦ R (f i)) V w := by
  simp only [kripkeSatisfies_def, kripkeTruthSet_mapModality]

/-- Frame validity of `φ.mapModality f` over `R` is equivalent to frame validity of `φ` over
`fun i ↦ R (f i)`. -/
theorem kripkeValidOnFrame_mapModality_iff {I₁ I₂ : Type*} {R : I₂ → SetRel W W}
    {f : I₁ → I₂} {φ : Formula I₁ P} :
    (φ.mapModality f).KripkeValidOnFrame R ↔ φ.KripkeValidOnFrame (fun i ↦ R (f i)) := by
  simp [kripkeSatisfies_mapModality]

end Formula

variable {I : Type u} {P : Type v} {W : Type w}

/-- The Kripke frame logic $\mathrm{Log}(W, R) := \{\varphi \mid R \models \varphi\}$ over
modality indices $I$ and variables $P$. -/
def kripkeFrameLogic (R : I → SetRel W W) : Set (Formula I P) :=
  {φ : Formula I P | φ.KripkeValidOnFrame R}

lemma kripkeFrameLogic_def (R : I → SetRel W W) :
    (kripkeFrameLogic R : Set (Formula I P)) = {φ : Formula I P | φ.KripkeValidOnFrame R} := rfl

@[simp, grind =] theorem mem_kripkeFrameLogic_iff {R : I → SetRel W W} {φ : Formula I P} :
    φ ∈ (kripkeFrameLogic R : Set (Formula I P)) ↔ φ.KripkeValidOnFrame R := Iff.rfl

end KripkeSemantics

section NeighborhoodSemantics

namespace Formula

variable {I : Type u} {P : Type v} {W : Type w}

/-- The filter-neighborhood truth set $\llbracket \varphi \rrbracket_{\tau, V} \subseteq W$ of a
multimodal formula $\varphi$ under neighborhood maps `τ : I → W → Filter W` and atomic valuation
`V : P → Set W`. -/
@[simp, grind =]
def nhdTruthSet (τ : I → W → Filter W) (V : P → Set W) : Formula I P → Set W
  | .bot => ∅
  | .var p => V p
  | .neg φ => (nhdTruthSet τ V φ)ᶜ
  | .and φ ψ => nhdTruthSet τ V φ ∩ nhdTruthSet τ V ψ
  | .box i φ => {w : W | nhdTruthSet τ V φ ∈ τ i w}

/-- Structural match expansion of `Formula.nhdTruthSet`. -/
lemma nhdTruthSet_def (τ : I → W → Filter W) (V : P → Set W) (φ : Formula I P) :
    φ.nhdTruthSet τ V = match φ with
      | .bot => ∅ | .var p => V p | .neg ψ => (ψ.nhdTruthSet τ V)ᶜ
      | .and ψ χ => ψ.nhdTruthSet τ V ∩ χ.nhdTruthSet τ V
      | .box i ψ => {w : W | ψ.nhdTruthSet τ V ∈ τ i w} := by cases φ <;> rfl

@[simp, grind =] theorem nhdTruthSet_top (τ : I → W → Filter W) (V : P → Set W) :
    (Formula.top : Formula I P).nhdTruthSet τ V = Set.univ := by simp [top_def]

@[simp, grind =] theorem nhdTruthSet_or (τ : I → W → Filter W) (V : P → Set W)
    (φ ψ : Formula I P) :
    (φ.or ψ).nhdTruthSet τ V = φ.nhdTruthSet τ V ∪ ψ.nhdTruthSet τ V := by simp [or_def]

@[simp, grind =] theorem nhdTruthSet_imp (τ : I → W → Filter W) (V : P → Set W)
    (φ ψ : Formula I P) :
    (φ.imp ψ).nhdTruthSet τ V = (φ.nhdTruthSet τ V)ᶜ ∪ ψ.nhdTruthSet τ V := by simp [imp_def]

@[simp, grind =] theorem nhdTruthSet_iff (τ : I → W → Filter W) (V : P → Set W)
    (φ ψ : Formula I P) :
    (φ.iff ψ).nhdTruthSet τ V =
      ((φ.nhdTruthSet τ V)ᶜ ∪ ψ.nhdTruthSet τ V) ∩
        ((ψ.nhdTruthSet τ V)ᶜ ∪ φ.nhdTruthSet τ V) := by simp [iff_def]

@[simp, grind =] theorem nhdTruthSet_dia (τ : I → W → Filter W) (V : P → Set W) (i : I)
    (φ : Formula I P) :
    (Formula.dia i φ).nhdTruthSet τ V = {w : W | (φ.nhdTruthSet τ V)ᶜ ∉ τ i w} := rfl

/-- Filter-neighborhood satisfaction $(W, \tau, V), w \models \varphi$, defined as $w \in
\llbracket \varphi \rrbracket_{\tau, V}$. -/
def NhdSatisfies (τ : I → W → Filter W) (V : P → Set W) (w : W) (φ : Formula I P) : Prop :=
  w ∈ φ.nhdTruthSet τ V

lemma nhdSatisfies_def (τ : I → W → Filter W) (V : P → Set W) (w : W) (φ : Formula I P) :
    φ.NhdSatisfies τ V w = (w ∈ φ.nhdTruthSet τ V) := rfl

lemma mem_nhdTruthSet_iff {τ : I → W → Filter W} {V : P → Set W} {w : W} {φ : Formula I P} :
    w ∈ φ.nhdTruthSet τ V ↔ φ.NhdSatisfies τ V w := Iff.rfl

@[simp, grind =] theorem nhdSatisfies_bot {τ : I → W → Filter W} {V : P → Set W} {w : W} :
    (Formula.bot : Formula I P).NhdSatisfies τ V w ↔ False := Iff.rfl

@[simp, grind =] theorem nhdSatisfies_var {τ : I → W → Filter W} {V : P → Set W} {w : W}
    {p : P} : (Formula.var p : Formula I P).NhdSatisfies τ V w ↔ w ∈ V p := Iff.rfl

@[simp, grind =] theorem nhdSatisfies_neg {τ : I → W → Filter W} {V : P → Set W} {w : W}
    {φ : Formula I P} : φ.neg.NhdSatisfies τ V w ↔ ¬ φ.NhdSatisfies τ V w := Iff.rfl

@[simp, grind =] theorem nhdSatisfies_and {τ : I → W → Filter W} {V : P → Set W} {w : W}
    {φ ψ : Formula I P} :
    (φ.and ψ).NhdSatisfies τ V w ↔ φ.NhdSatisfies τ V w ∧ ψ.NhdSatisfies τ V w := Iff.rfl

@[simp, grind =] theorem nhdSatisfies_box {τ : I → W → Filter W} {V : P → Set W} {w : W}
    {i : I} {φ : Formula I P} :
    (Formula.box i φ).NhdSatisfies τ V w ↔ φ.nhdTruthSet τ V ∈ τ i w := Iff.rfl

@[simp, grind =] theorem nhdSatisfies_top {τ : I → W → Filter W} {V : P → Set W} {w : W} :
    (Formula.top : Formula I P).NhdSatisfies τ V w ↔ True := by simp [nhdSatisfies_def]

@[simp, grind =] theorem nhdSatisfies_or {τ : I → W → Filter W} {V : P → Set W} {w : W}
    {φ ψ : Formula I P} :
    (φ.or ψ).NhdSatisfies τ V w ↔ φ.NhdSatisfies τ V w ∨ ψ.NhdSatisfies τ V w := by
  simp [nhdSatisfies_def]

@[simp, grind =] theorem nhdSatisfies_imp {τ : I → W → Filter W} {V : P → Set W} {w : W}
    {φ ψ : Formula I P} :
    (φ.imp ψ).NhdSatisfies τ V w ↔ (φ.NhdSatisfies τ V w → ψ.NhdSatisfies τ V w) := by
  simp [nhdSatisfies_def, imp_iff_not_or]

@[simp, grind =] theorem nhdSatisfies_iff {τ : I → W → Filter W} {V : P → Set W} {w : W}
    {φ ψ : Formula I P} :
    (φ.iff ψ).NhdSatisfies τ V w ↔ (φ.NhdSatisfies τ V w ↔ ψ.NhdSatisfies τ V w) := by
  simp [iff_def, iff_iff_implies_and_implies]

@[simp, grind =] theorem nhdSatisfies_dia {τ : I → W → Filter W} {V : P → Set W} {w : W}
    {i : I} {φ : Formula I P} :
    (Formula.dia i φ).NhdSatisfies τ V w ↔ (φ.nhdTruthSet τ V)ᶜ ∉ τ i w := Iff.rfl

@[simp, grind =] theorem nhdSatisfies_conjList {τ : I → W → Filter W} {V : P → Set W} {w : W}
    {l : List (Formula I P)} :
    (conjList l).NhdSatisfies τ V w ↔ ∀ φ ∈ l, φ.NhdSatisfies τ V w := by
  induction l with | nil => simp | cons ψ tl ih => simp [ih]

@[simp, grind =] theorem nhdSatisfies_disjList {τ : I → W → Filter W} {V : P → Set W} {w : W}
    {l : List (Formula I P)} :
    (disjList l).NhdSatisfies τ V w ↔ ∃ φ ∈ l, φ.NhdSatisfies τ V w := by
  induction l with | nil => simp | cons ψ tl ih => simp [ih]

/-- Filter-neighborhood model validity $(\tau, V) \models \varphi$: $\varphi$ holds at every
world $w \in W$. -/
def NhdValidInModel (τ : I → W → Filter W) (V : P → Set W) (φ : Formula I P) : Prop :=
  ∀ w : W, φ.NhdSatisfies τ V w

lemma nhdValidInModel_def (τ : I → W → Filter W) (V : P → Set W) (φ : Formula I P) :
    φ.NhdValidInModel τ V = ∀ w : W, φ.NhdSatisfies τ V w := rfl

@[simp, grind =] theorem nhdValidInModel_iff {τ : I → W → Filter W} {V : P → Set W}
    {φ : Formula I P} : φ.NhdValidInModel τ V ↔ ∀ w : W, φ.NhdSatisfies τ V w := Iff.rfl

/-- Filter-neighborhood model validity holds iff $\llbracket \varphi \rrbracket_{\tau, V} = W$. -/
theorem nhdValidInModel_iff_truthSet_eq_univ {τ : I → W → Filter W} {V : P → Set W}
    {φ : Formula I P} : φ.NhdValidInModel τ V ↔ φ.nhdTruthSet τ V = Set.univ := by
  simp [Set.eq_univ_iff_forall, nhdSatisfies_def]

/-- Filter-neighborhood frame validity $\tau \models \varphi$: $\varphi$ holds in $(W, \tau, V)$
for all valuations $V : P \to \mathcal{P}(W)$. -/
def NhdValidOnFrame (τ : I → W → Filter W) (φ : Formula I P) : Prop :=
  ∀ V : P → Set W, φ.NhdValidInModel τ V

lemma nhdValidOnFrame_def (τ : I → W → Filter W) (φ : Formula I P) :
    φ.NhdValidOnFrame τ = ∀ V : P → Set W, φ.NhdValidInModel τ V := rfl

@[simp, grind =] theorem nhdValidOnFrame_iff {τ : I → W → Filter W} {φ : Formula I P} :
    φ.NhdValidOnFrame τ ↔ ∀ (V : P → Set W) (w : W), φ.NhdSatisfies τ V w := Iff.rfl

/-- Filter-neighborhood truth sets commute with simultaneous uniform substitution via the pullback
valuation $p \mapsto \llbracket \sigma(p) \rrbracket_{\tau, V}$. -/
theorem nhdTruthSet_subst {P' : Type*} (τ : I → W → Filter W) (V : P' → Set W)
    (σ : P → Formula I P') (φ : Formula I P) :
    (φ.subst σ).nhdTruthSet τ V = φ.nhdTruthSet τ (fun p ↦ (σ p).nhdTruthSet τ V) := by
  induction φ with
  | bot | var _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]

/-- Filter-neighborhood satisfaction under simultaneous substitution equals satisfaction under the
pullback valuation $p \mapsto \llbracket \sigma(p) \rrbracket_{\tau, V}$. -/
theorem nhdSatisfies_subst {P' : Type*} {τ : I → W → Filter W} {V : P' → Set W} {w : W}
    {σ : P → Formula I P'} {φ : Formula I P} :
    (φ.subst σ).NhdSatisfies τ V w ↔
      φ.NhdSatisfies τ (fun p ↦ (σ p).nhdTruthSet τ V) w := by
  simp only [nhdSatisfies_def, nhdTruthSet_subst]

/-- Filter-neighborhood truth sets commute with modality relabelling `Formula.mapModality`. -/
theorem nhdTruthSet_mapModality {I₁ I₂ : Type*} (τ : I₂ → W → Filter W) (V : P → Set W)
    (f : I₁ → I₂) (φ : Formula I₁ P) :
    (φ.mapModality f).nhdTruthSet τ V = φ.nhdTruthSet (fun i ↦ τ (f i)) V := by
  induction φ with
  | bot | var _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]

/-- Filter-neighborhood satisfaction of `φ.mapModality f` over `τ` equals satisfaction of `φ`
over `fun i ↦ τ (f i)`. -/
theorem nhdSatisfies_mapModality {I₁ I₂ : Type*} {τ : I₂ → W → Filter W} {V : P → Set W} {w : W}
    {f : I₁ → I₂} {φ : Formula I₁ P} :
    (φ.mapModality f).NhdSatisfies τ V w ↔ φ.NhdSatisfies (fun i ↦ τ (f i)) V w := by
  simp only [nhdSatisfies_def, nhdTruthSet_mapModality]

/-- Frame validity of `φ.mapModality f` over `τ` is equivalent to frame validity of `φ` over
`fun i ↦ τ (f i)`. -/
theorem nhdValidOnFrame_mapModality_iff {I₁ I₂ : Type*} {τ : I₂ → W → Filter W}
    {f : I₁ → I₂} {φ : Formula I₁ P} :
    (φ.mapModality f).NhdValidOnFrame τ ↔ φ.NhdValidOnFrame (fun i ↦ τ (f i)) := by
  simp [nhdSatisfies_mapModality]

private lemma nhdSatisfies_iff_propEval (τ : I → W → Filter W) (V : P → Set W) (w : W)
    (φ : Formula I P) :
    φ.NhdSatisfies τ V w ↔ φ.propEval (fun ψ ↦ ψ.NhdSatisfies τ V w) := by
  induction φ with
  | bot | var _ | box _ _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Every classical propositional tautology is satisfied at every world of every
filter-neighborhood model. -/
theorem nhdSatisfies_of_isPropositionalTautology {τ : I → W → Filter W} {V : P → Set W}
    {w : W} {φ : Formula I P} (hφ : φ.IsPropositionalTautology) : φ.NhdSatisfies τ V w :=
  (nhdSatisfies_iff_propEval τ V w φ).mpr (hφ fun ψ ↦ ψ.NhdSatisfies τ V w)

end Formula

variable {I : Type u} {P : Type v} {W : Type w}

/-- The filter-neighborhood frame logic $\mathrm{Log}(W, \tau) := \{\varphi \mid \tau \models
\varphi\}$ over modality indices $I$ and variables $P$. -/
def nhdFrameLogic (τ : I → W → Filter W) : Set (Formula I P) :=
  {φ : Formula I P | φ.NhdValidOnFrame τ}

lemma nhdFrameLogic_def (τ : I → W → Filter W) :
    (nhdFrameLogic τ : Set (Formula I P)) = {φ : Formula I P | φ.NhdValidOnFrame τ} := rfl

@[simp, grind =] theorem mem_nhdFrameLogic_iff {τ : I → W → Filter W} {φ : Formula I P} :
    φ ∈ (nhdFrameLogic τ : Set (Formula I P)) ↔ φ.NhdValidOnFrame τ := Iff.rfl

/-- Soundness for filter-neighborhood semantics: the logic of any filter-neighborhood frame
`(W, τ)` is a normal multimodal logic. -/
theorem isNormalLogic_nhdFrameLogic (τ : I → W → Filter W) :
    IsNormalLogic (nhdFrameLogic τ : Set (Formula I P)) where
  taut _ h _ _ := Formula.nhdSatisfies_of_isPropositionalTautology h
  k_axiom i φ ψ V w := by
    simp only [Formula.axiomK_def, Formula.nhdSatisfies_imp, Formula.nhdSatisfies_box]
    intro himp hφ
    refine Filter.mem_of_superset (Filter.inter_mem himp hφ) fun v ⟨hv1, hv2⟩ ↦ ?_
    exact (Formula.nhdSatisfies_imp.mp hv1) hv2
  mp hφ himp V w := (Formula.nhdSatisfies_imp.mp (himp V w)) (hφ V w)
  nec i _ hφ V w := by
    rw [Formula.nhdSatisfies_box]
    exact Filter.univ_mem' fun v ↦ hφ V v
  subst_closed hφ σ V w :=
    Formula.nhdSatisfies_subst.mpr (hφ (fun p ↦ (σ p).nhdTruthSet τ V) w)

end NeighborhoodSemantics

section KripkeToNeighborhood

variable {I : Type u} {P : Type v} {W : Type w}

/-- Induced filter-neighborhood map $N(R)_i(w) := \mathcal{P}\text{-principal}\{v \mid
(w, v) \in R_i\}$ associated with Kripke accessibility relations `R : I → SetRel W W`. -/
def kripkeToNhd (R : I → SetRel W W) : I → W → Filter W :=
  fun i w ↦ Filter.principal {v : W | (w, v) ∈ R i}

lemma kripkeToNhd_def (R : I → SetRel W W) :
    kripkeToNhd R = fun i w ↦ Filter.principal {v : W | (w, v) ∈ R i} := rfl

lemma kripkeToNhd_apply (R : I → SetRel W W) (i : I) (w : W) :
    kripkeToNhd R i w = Filter.principal {v : W | (w, v) ∈ R i} := rfl

@[simp, grind =] theorem mem_kripkeToNhd_iff {R : I → SetRel W W} {i : I} {w : W} {U : Set W} :
    U ∈ kripkeToNhd R i w ↔ ∀ v : W, (w, v) ∈ R i → v ∈ U := by
  simp [kripkeToNhd_apply, Set.subset_def]

namespace Formula

/-- Truth sets in a Kripke model coincide identically with truth sets in its induced
filter-neighborhood model. -/
@[simp, grind =] theorem nhdTruthSet_kripkeToNhd (R : I → SetRel W W) (V : P → Set W)
    (φ : Formula I P) : φ.nhdTruthSet (kripkeToNhd R) V = φ.kripkeTruthSet R V := by
  induction φ with
  | bot | var _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box i ψ ih => ext w; simp [ih]

/-- Kripke satisfaction coincides with filter-neighborhood satisfaction in `kripkeToNhd R`. -/
@[simp, grind =] theorem nhdSatisfies_kripkeToNhd_iff {R : I → SetRel W W} {V : P → Set W}
    {w : W} {φ : Formula I P} :
    φ.NhdSatisfies (kripkeToNhd R) V w ↔ φ.KripkeSatisfies R V w := by
  simp only [nhdSatisfies_def, kripkeSatisfies_def, nhdTruthSet_kripkeToNhd]

/-- Kripke model validity coincides with filter-neighborhood model validity in `kripkeToNhd R`. -/
@[grind =] theorem nhdValidInModel_kripkeToNhd_iff {R : I → SetRel W W} {V : P → Set W}
    {φ : Formula I P} : φ.NhdValidInModel (kripkeToNhd R) V ↔ φ.KripkeValidInModel R V := by
  simp [nhdSatisfies_kripkeToNhd_iff]

/-- Kripke frame validity coincides with filter-neighborhood frame validity in `kripkeToNhd R`. -/
@[grind =] theorem nhdValidOnFrame_kripkeToNhd_iff {R : I → SetRel W W}
    {φ : Formula I P} : φ.NhdValidOnFrame (kripkeToNhd R) ↔ φ.KripkeValidOnFrame R := by
  simp [nhdSatisfies_kripkeToNhd_iff]

end Formula

/-- The filter-neighborhood frame logic of `kripkeToNhd R` equals the Kripke frame logic of `R`. -/
@[simp, grind =] theorem nhdFrameLogic_kripkeToNhd (R : I → SetRel W W) :
    (nhdFrameLogic (kripkeToNhd R) : Set (Formula I P)) = kripkeFrameLogic R := by ext φ; simp

/-- Soundness for Kripke semantics: the logic of any Kripke frame `(W, R)` is a normal
multimodal logic. -/
theorem isNormalLogic_kripkeFrameLogic (R : I → SetRel W W) :
    IsNormalLogic (kripkeFrameLogic R : Set (Formula I P)) :=
  (nhdFrameLogic_kripkeToNhd R) ▸ isNormalLogic_nhdFrameLogic (kripkeToNhd R)

end KripkeToNeighborhood

section BundledFrames

/-- A bundled $I$-indexed Kripke frame $(W, (R_i)_{i \in I})$ with nonempty world carrier $W$. -/
structure KripkeFrame (I : Type u) : Type (max u (w + 1)) where
  /-- Underlying nonempty set of worlds. -/
  World : Type w
  /-- Witness that the world carrier is nonempty. -/
  [nonempty : Nonempty World]
  /-- Family of accessibility relations indexed by `I`. -/
  rel : I → SetRel World World

attribute [instance] KripkeFrame.nonempty

/-- A bundled $I$-indexed filter-neighborhood frame $(W, (\tau_i)_{i \in I})$ with nonempty world
carrier $W$. -/
structure NeighborhoodFrame (I : Type u) : Type (max u (w + 1)) where
  /-- Underlying nonempty set of worlds. -/
  World : Type w
  /-- Witness that the world carrier is nonempty. -/
  [nonempty : Nonempty World]
  /-- World-indexed filter-neighborhood map for each modality in `I`. -/
  nhds : I → World → Filter World

attribute [instance] NeighborhoodFrame.nonempty

namespace KripkeFrame

/-- The induced filter-neighborhood frame $N(F)$ of a bundled Kripke frame $F$. -/
def toNeighborhood {I : Type u} (F : KripkeFrame.{u, w} I) : NeighborhoodFrame.{u, w} I where
  World := F.World
  nonempty := F.nonempty
  nhds := kripkeToNhd F.rel

lemma toNeighborhood_world {I : Type u} (F : KripkeFrame.{u, w} I) :
    F.toNeighborhood.World = F.World := rfl

@[simp] theorem toNeighborhood_nhds {I : Type u} (F : KripkeFrame.{u, w} I) :
    F.toNeighborhood.nhds = kripkeToNhd F.rel := rfl

/-- The logic $\mathrm{Log}(F) \subseteq \mathcal{L}(I, P)$ of a bundled Kripke frame $F$. -/
def logic {I : Type u} {P : Type v} (F : KripkeFrame.{u, w} I) : Set (Formula I P) :=
  kripkeFrameLogic F.rel

lemma logic_def {I : Type u} {P : Type v} (F : KripkeFrame.{u, w} I) :
    (F.logic : Set (Formula I P)) = kripkeFrameLogic F.rel := rfl

@[simp, grind =] theorem mem_logic_iff {I : Type u} {P : Type v} {F : KripkeFrame.{u, w} I}
    {φ : Formula I P} : φ ∈ (F.logic : Set (Formula I P)) ↔ φ.KripkeValidOnFrame F.rel := Iff.rfl

/-- The logic of any bundled Kripke frame is a normal multimodal logic. -/
theorem isNormalLogic_logic {I : Type u} {P : Type v} (F : KripkeFrame.{u, w} I) :
    IsNormalLogic (F.logic : Set (Formula I P)) := isNormalLogic_kripkeFrameLogic F.rel

end KripkeFrame

namespace NeighborhoodFrame

/-- The logic $\mathrm{Log}(\mathcal{X}) \subseteq \mathcal{L}(I, P)$ of a bundled
filter-neighborhood frame $\mathcal{X}$. -/
def logic {I : Type u} {P : Type v} (F : NeighborhoodFrame.{u, w} I) : Set (Formula I P) :=
  nhdFrameLogic F.nhds

lemma logic_def {I : Type u} {P : Type v} (F : NeighborhoodFrame.{u, w} I) :
    (F.logic : Set (Formula I P)) = nhdFrameLogic F.nhds := rfl

@[simp, grind =] theorem mem_logic_iff {I : Type u} {P : Type v}
    {F : NeighborhoodFrame.{u, w} I} {φ : Formula I P} :
    φ ∈ (F.logic : Set (Formula I P)) ↔ φ.NhdValidOnFrame F.nhds := Iff.rfl

/-- The logic of any bundled filter-neighborhood frame is a normal multimodal logic. -/
theorem isNormalLogic_logic {I : Type u} {P : Type v} (F : NeighborhoodFrame.{u, w} I) :
    IsNormalLogic (F.logic : Set (Formula I P)) := isNormalLogic_nhdFrameLogic F.nhds

end NeighborhoodFrame

/-- Passing from a bundled Kripke frame $F$ to its induced neighborhood frame $N(F)$ preserves
the frame logic: $\mathrm{Log}(N(F)) = \mathrm{Log}(F)$. -/
@[simp] theorem KripkeFrame.logic_toNeighborhood {I : Type u} {P : Type v}
    (F : KripkeFrame.{u, w} I) : (F.toNeighborhood.logic : Set (Formula I P)) = F.logic :=
  nhdFrameLogic_kripkeToNhd F.rel

section FrameClasses

variable {I : Type u} {P : Type v}

/-- The logic $\mathrm{Log}(\mathcal{C})$ of a class $\mathcal{C}$ of bundled Kripke frames. -/
def kripkeClassLogic (C : Set (KripkeFrame.{u, w} I)) : Set (Formula I P) :=
  {φ : Formula I P | ∀ F ∈ C, φ.KripkeValidOnFrame F.rel}

lemma kripkeClassLogic_def (C : Set (KripkeFrame.{u, w} I)) :
    (kripkeClassLogic C : Set (Formula I P)) =
      {φ : Formula I P | ∀ F ∈ C, φ.KripkeValidOnFrame F.rel} := rfl

@[simp, grind =] theorem mem_kripkeClassLogic_iff {C : Set (KripkeFrame.{u, w} I)}
    {φ : Formula I P} :
    φ ∈ (kripkeClassLogic C : Set (Formula I P)) ↔ ∀ F ∈ C, φ.KripkeValidOnFrame F.rel := Iff.rfl

/-- The logic $\mathrm{Log}(\mathcal{C})$ of any class $\mathcal{C}$ of Kripke frames is a
normal multimodal logic. -/
theorem isNormalLogic_kripkeClassLogic (C : Set (KripkeFrame.{u, w} I)) :
    IsNormalLogic (kripkeClassLogic C : Set (Formula I P)) where
  taut := fun φ h F _ ↦ F.isNormalLogic_logic.taut φ h
  k_axiom := fun i φ ψ F _ ↦ F.isNormalLogic_logic.k_axiom i φ ψ
  mp := fun hφ himp F hF ↦ F.isNormalLogic_logic.mp (hφ F hF) (himp F hF)
  nec := fun i _ hφ F hF ↦ F.isNormalLogic_logic.nec i (hφ F hF)
  subst_closed := fun hφ σ F hF ↦ F.isNormalLogic_logic.subst_closed (hφ F hF) σ

@[simp] theorem kripkeClassLogic_singleton (F : KripkeFrame.{u, w} I) :
    (kripkeClassLogic {F} : Set (Formula I P)) = F.logic := by ext φ; simp

/-- Antitonicity of `kripkeClassLogic` under frame-class inclusion. -/
theorem kripkeClassLogic_antitone {C₁ C₂ : Set (KripkeFrame.{u, w} I)} (h : C₁ ⊆ C₂) :
    (kripkeClassLogic C₂ : Set (Formula I P)) ⊆ kripkeClassLogic C₁ :=
  fun _ hφ F hF ↦ hφ F (h hF)

/-- The logic $\mathrm{Log}(\mathcal{C})$ of a class $\mathcal{C}$ of bundled
filter-neighborhood frames. -/
def nhdClassLogic (C : Set (NeighborhoodFrame.{u, w} I)) : Set (Formula I P) :=
  {φ : Formula I P | ∀ F ∈ C, φ.NhdValidOnFrame F.nhds}

lemma nhdClassLogic_def (C : Set (NeighborhoodFrame.{u, w} I)) :
    (nhdClassLogic C : Set (Formula I P)) =
      {φ : Formula I P | ∀ F ∈ C, φ.NhdValidOnFrame F.nhds} := rfl

@[simp, grind =] theorem mem_nhdClassLogic_iff {C : Set (NeighborhoodFrame.{u, w} I)}
    {φ : Formula I P} :
    φ ∈ (nhdClassLogic C : Set (Formula I P)) ↔ ∀ F ∈ C, φ.NhdValidOnFrame F.nhds := Iff.rfl

/-- The logic $\mathrm{Log}(\mathcal{C})$ of any class $\mathcal{C}$ of filter-neighborhood
frames is a normal multimodal logic. -/
theorem isNormalLogic_nhdClassLogic (C : Set (NeighborhoodFrame.{u, w} I)) :
    IsNormalLogic (nhdClassLogic C : Set (Formula I P)) where
  taut := fun φ h F _ ↦ F.isNormalLogic_logic.taut φ h
  k_axiom := fun i φ ψ F _ ↦ F.isNormalLogic_logic.k_axiom i φ ψ
  mp := fun hφ himp F hF ↦ F.isNormalLogic_logic.mp (hφ F hF) (himp F hF)
  nec := fun i _ hφ F hF ↦ F.isNormalLogic_logic.nec i (hφ F hF)
  subst_closed := fun hφ σ F hF ↦ F.isNormalLogic_logic.subst_closed (hφ F hF) σ

@[simp] theorem nhdClassLogic_singleton (F : NeighborhoodFrame.{u, w} I) :
    (nhdClassLogic {F} : Set (Formula I P)) = F.logic := by ext φ; simp

/-- Antitonicity of `nhdClassLogic` under frame-class inclusion. -/
theorem nhdClassLogic_antitone {C₁ C₂ : Set (NeighborhoodFrame.{u, w} I)} (h : C₁ ⊆ C₂) :
    (nhdClassLogic C₂ : Set (Formula I P)) ⊆ nhdClassLogic C₁ :=
  fun _ hφ F hF ↦ hφ F (h hF)

/-- The class $\mathrm{KF}(\Gamma)$ of all bundled Kripke frames validating every formula in
$\Gamma$. -/
def kripkeFrameClass (Γ : Set (Formula I P)) : Set (KripkeFrame.{u, w} I) :=
  {F : KripkeFrame.{u, w} I | Γ ⊆ F.logic}

lemma kripkeFrameClass_def (Γ : Set (Formula I P)) :
    (kripkeFrameClass Γ : Set (KripkeFrame.{u, w} I)) =
      {F : KripkeFrame.{u, w} I | Γ ⊆ F.logic} := rfl

@[simp, grind =] theorem mem_kripkeFrameClass_iff {Γ : Set (Formula I P)}
    {F : KripkeFrame.{u, w} I} :
    F ∈ (kripkeFrameClass Γ : Set (KripkeFrame.{u, w} I)) ↔ Γ ⊆ F.logic := Iff.rfl

/-- Antitonicity of `kripkeFrameClass` under axiom-set inclusion. -/
theorem kripkeFrameClass_antitone {Γ₁ Γ₂ : Set (Formula I P)} (h : Γ₁ ⊆ Γ₂) :
    (kripkeFrameClass.{u, v, w} Γ₂) ⊆ kripkeFrameClass Γ₁ := fun _ hF ↦ h.trans hF

/-- Every generator set $\Gamma$ is contained in $\mathrm{Log}(\mathrm{KF}(\Gamma))$. -/
theorem subset_kripkeClassLogic_kripkeFrameClass (Γ : Set (Formula I P)) :
    Γ ⊆ kripkeClassLogic (kripkeFrameClass.{u, v, w} Γ) := fun _ hφ _ hF ↦ hF hφ

/-- The normal multimodal logic generated by $\Gamma$ is sound with respect to
$\mathrm{KF}(\Gamma)$. -/
theorem normalLogicClosure_subset_kripkeClassLogic_kripkeFrameClass (Γ : Set (Formula I P)) :
    normalLogicClosure Γ ⊆ kripkeClassLogic (kripkeFrameClass.{u, v, w} Γ) :=
  normalLogicClosure_minimal (subset_kripkeClassLogic_kripkeFrameClass Γ)
    (isNormalLogic_kripkeClassLogic _)

/-- The class $\mathrm{NF}(\Gamma)$ of all bundled filter-neighborhood frames validating every
formula in $\Gamma$. -/
def nhdFrameClass (Γ : Set (Formula I P)) : Set (NeighborhoodFrame.{u, w} I) :=
  {F : NeighborhoodFrame.{u, w} I | Γ ⊆ F.logic}

lemma nhdFrameClass_def (Γ : Set (Formula I P)) :
    (nhdFrameClass Γ : Set (NeighborhoodFrame.{u, w} I)) =
      {F : NeighborhoodFrame.{u, w} I | Γ ⊆ F.logic} := rfl

@[simp, grind =] theorem mem_nhdFrameClass_iff {Γ : Set (Formula I P)}
    {F : NeighborhoodFrame.{u, w} I} :
    F ∈ (nhdFrameClass Γ : Set (NeighborhoodFrame.{u, w} I)) ↔ Γ ⊆ F.logic := Iff.rfl

/-- Antitonicity of `nhdFrameClass` under axiom-set inclusion. -/
theorem nhdFrameClass_antitone {Γ₁ Γ₂ : Set (Formula I P)} (h : Γ₁ ⊆ Γ₂) :
    (nhdFrameClass.{u, v, w} Γ₂) ⊆ nhdFrameClass Γ₁ := fun _ hF ↦ h.trans hF

/-- Every generator set $\Gamma$ is contained in $\mathrm{Log}(\mathrm{NF}(\Gamma))$. -/
theorem subset_nhdClassLogic_nhdFrameClass (Γ : Set (Formula I P)) :
    Γ ⊆ nhdClassLogic (nhdFrameClass.{u, v, w} Γ) := fun _ hφ _ hF ↦ hF hφ

/-- The normal multimodal logic generated by $\Gamma$ is sound with respect to
$\mathrm{NF}(\Gamma)$. -/
theorem normalLogicClosure_subset_nhdClassLogic_nhdFrameClass (Γ : Set (Formula I P)) :
    normalLogicClosure Γ ⊆ nhdClassLogic (nhdFrameClass.{u, v, w} Γ) :=
  normalLogicClosure_minimal (subset_nhdClassLogic_nhdFrameClass Γ)
    (isNormalLogic_nhdClassLogic _)

/-- A bundled Kripke frame $F$ validates $\Gamma$ iff its induced neighborhood frame $N(F)$
validates $\Gamma$. -/
theorem KripkeFrame.toNeighborhood_mem_nhdFrameClass_iff {Γ : Set (Formula I P)}
    {F : KripkeFrame.{u, w} I} : F.toNeighborhood ∈ nhdFrameClass Γ ↔ F ∈ kripkeFrameClass Γ := by
  simp

/-- The logic of a class $\mathcal{C}$ of Kripke frames equals the logic of its image under the
neighborhood embedding $N$. -/
theorem kripkeClassLogic_image_toNeighborhood (C : Set (KripkeFrame.{u, w} I)) :
    (kripkeClassLogic C : Set (Formula I P)) = nhdClassLogic (KripkeFrame.toNeighborhood '' C) := by
  ext φ
  refine ⟨fun h _ ⟨F, hF, hFeq⟩ ↦ hFeq ▸ Formula.nhdValidOnFrame_kripkeToNhd_iff.mpr (h F hF),
    fun h F hF ↦ Formula.nhdValidOnFrame_kripkeToNhd_iff.mp (h F.toNeighborhood ⟨F, hF, rfl⟩)⟩

end FrameClasses

end BundledFrames

section Correspondence

section NeighborhoodCorrespondence

namespace Formula

variable {I : Type u} {P : Type v} {W : Type w}

/-- Soundness of $(\mathrm{T}_i)$ on a neighborhood frame whose filters contain the base world. -/
theorem nhdValidOnFrame_axiomT_of_mem_self {τ : I → W → Filter W} {i : I}
    (hτ : ∀ w : W, ∀ U ∈ τ i w, w ∈ U) (φ : Formula I P) : (axiomT i φ).NhdValidOnFrame τ :=
  fun V w ↦ by simp only [axiomT_def, nhdSatisfies_imp, nhdSatisfies_box]; exact fun hU ↦ hτ w _ hU

/-- Neighborhood correspondence for $(\mathrm{T}_i)$: $\tau \models \Box_i p \to p$ iff $w \in U$
for every $w \in W$ and every $U \in \tau_i(w)$. -/
theorem nhdValidOnFrame_axiomT_iff {τ : I → W → Filter W} {i : I} (p : P) :
    (axiomT i (.var p)).NhdValidOnFrame τ ↔ ∀ w : W, ∀ U ∈ τ i w, w ∈ U := by
  refine ⟨fun h w U hU ↦ ?_, fun h ↦ nhdValidOnFrame_axiomT_of_mem_self h (.var p)⟩
  have hw := h (fun _ ↦ U) w
  simp only [axiomT_def, nhdSatisfies_imp, nhdSatisfies_box, nhdSatisfies_var, nhdTruthSet] at hw
  exact hw hU

/-- Soundness of $(\mathrm{D}_i)$ on a neighborhood frame with proper filters
($\emptyset \notin \tau_i(w)$). -/
theorem nhdValidOnFrame_axiomD_of_empty_notMem {τ : I → W → Filter W} {i : I}
    (hτ : ∀ w : W, (∅ : Set W) ∉ τ i w) (φ : Formula I P) :
    (axiomD i φ).NhdValidOnFrame τ := fun V w ↦ by
  simp only [axiomD_def, nhdSatisfies_imp, nhdSatisfies_box, nhdSatisfies_dia]
  exact fun h1 h2 ↦ hτ w (by simpa [Set.inter_compl_self] using Filter.inter_mem h1 h2)

/-- Neighborhood correspondence for $(\mathrm{D}_i)$: $\tau \models \Box_i p \to \Diamond_i p$ iff
$\emptyset \notin \tau_i(w)$ for every $w \in W$. -/
theorem nhdValidOnFrame_axiomD_iff {τ : I → W → Filter W} {i : I} (p : P) :
    (axiomD i (.var p)).NhdValidOnFrame τ ↔ ∀ w : W, (∅ : Set W) ∉ τ i w := by
  refine ⟨fun h w hmem ↦ ?_, fun h ↦ nhdValidOnFrame_axiomD_of_empty_notMem h (.var p)⟩
  have hw := h (fun _ ↦ ∅) w
  simp only [axiomD_def, nhdSatisfies_imp, nhdSatisfies_box, nhdSatisfies_dia, nhdTruthSet,
    Set.compl_empty] at hw
  exact hw hmem Filter.univ_mem

/-- Variable-free neighborhood correspondence for properness: $\tau \models \Diamond_i \top$ iff
$\emptyset \notin \tau_i(w)$ for every $w \in W$. -/
theorem nhdValidOnFrame_dia_top_iff (P : Type v) {τ : I → W → Filter W} {i : I} :
    (dia i .top : Formula I P).NhdValidOnFrame τ ↔ ∀ w : W, (∅ : Set W) ∉ τ i w := by
  simp [nhdSatisfies_dia]

/-- Soundness of $(4_i)$ on a neighborhood frame satisfying positive introspection. -/
theorem nhdValidOnFrame_axiomFour_of_mem_setOf {τ : I → W → Filter W} {i : I}
    (hτ : ∀ w : W, ∀ U ∈ τ i w, {v : W | U ∈ τ i v} ∈ τ i w) (φ : Formula I P) :
    (axiomFour i φ).NhdValidOnFrame τ := fun V w ↦ by
  simp only [axiomFour_def, nhdSatisfies_imp, nhdSatisfies_box, nhdTruthSet]
  exact hτ w _

/-- Neighborhood correspondence for $(4_i)$: $\tau \models \Box_i p \to \Box_i \Box_i p$ iff
for all $w \in W$ and $U \in \tau_i(w)$, $\{v \in W \mid U \in \tau_i(v)\} \in \tau_i(w)$. -/
theorem nhdValidOnFrame_axiomFour_iff {τ : I → W → Filter W} {i : I} (p : P) :
    (axiomFour i (.var p)).NhdValidOnFrame τ ↔
      ∀ w : W, ∀ U ∈ τ i w, {v : W | U ∈ τ i v} ∈ τ i w := by
  refine ⟨fun h w U hU ↦ ?_, fun h ↦ nhdValidOnFrame_axiomFour_of_mem_setOf h (.var p)⟩
  have hw := h (fun _ ↦ U) w
  simp only [axiomFour_def, nhdSatisfies_imp, nhdSatisfies_box, nhdTruthSet] at hw
  exact hw hU

/-- Soundness of $(\mathrm{sub}_{i_0, i_1, i_2})$ on a neighborhood frame with
$\tau_{i_0}(w) \subseteq \tau_{i_1}(w) \cap \tau_{i_2}(w)$. -/
theorem nhdValidOnFrame_axiomSub_of_subset {τ : I → W → Filter W} {i₀ i₁ i₂ : I}
    (hτ : ∀ w : W, ∀ U : Set W, U ∈ τ i₀ w → U ∈ τ i₁ w ∧ U ∈ τ i₂ w) (φ : Formula I P) :
    (axiomSub i₀ i₁ i₂ φ).NhdValidOnFrame τ := fun V w ↦ by
  simp only [axiomSub_def, nhdSatisfies_imp, nhdSatisfies_and, nhdSatisfies_box]
  exact hτ w _

/-- Neighborhood correspondence for $(\mathrm{sub}_{i_0, i_1, i_2})$:
$\tau \models \Box_{i_0} p \to (\Box_{i_1} p \land \Box_{i_2} p)$ iff
$\tau_{i_0}(w) \subseteq \tau_{i_1}(w) \cap \tau_{i_2}(w)$ for every $w \in W$. -/
theorem nhdValidOnFrame_axiomSub_iff {τ : I → W → Filter W} {i₀ i₁ i₂ : I} (p : P) :
    (axiomSub i₀ i₁ i₂ (.var p)).NhdValidOnFrame τ ↔
      ∀ w : W, ∀ U : Set W, U ∈ τ i₀ w → U ∈ τ i₁ w ∧ U ∈ τ i₂ w := by
  refine ⟨fun h w U hU ↦ ?_, fun h ↦ nhdValidOnFrame_axiomSub_of_subset h (.var p)⟩
  have hw := h (fun _ ↦ U) w
  simp only [axiomSub_def, nhdSatisfies_imp, nhdSatisfies_and, nhdSatisfies_box, nhdTruthSet] at hw
  exact hw hU

/-- Soundness of $(\mathrm{mix}_{i_0, i_1, i_2})$ on a neighborhood frame satisfying the
mixing condition. -/
theorem nhdValidOnFrame_axiomMix_of_mem_setOf {τ : I → W → Filter W} {i₀ i₁ i₂ : I}
    (hτ : ∀ w : W, ∀ U ∈ τ i₀ w,
      {v : W | U ∈ τ i₂ v} ∈ τ i₁ w ∧ {v : W | U ∈ τ i₁ v} ∈ τ i₂ w)
    (φ : Formula I P) : (axiomMix i₀ i₁ i₂ φ).NhdValidOnFrame τ := fun V w ↦ by
  simp only [axiomMix_def, nhdSatisfies_imp, nhdSatisfies_and, nhdSatisfies_box, nhdTruthSet]
  exact hτ w _

/-- Neighborhood correspondence for $(\mathrm{mix}_{i_0, i_1, i_2})$:
$\tau \models \Box_{i_0} p \to (\Box_{i_1} \Box_{i_2} p \land \Box_{i_2} \Box_{i_1} p)$ iff for
every $w \in W$ and $U \in \tau_{i_0}(w)$, both $\{v \mid U \in \tau_{i_2}(v)\} \in \tau_{i_1}(w)$
and $\{v \mid U \in \tau_{i_1}(v)\} \in \tau_{i_2}(w)$. -/
theorem nhdValidOnFrame_axiomMix_iff {τ : I → W → Filter W} {i₀ i₁ i₂ : I} (p : P) :
    (axiomMix i₀ i₁ i₂ (.var p)).NhdValidOnFrame τ ↔
      ∀ w : W, ∀ U ∈ τ i₀ w,
        {v : W | U ∈ τ i₂ v} ∈ τ i₁ w ∧ {v : W | U ∈ τ i₁ v} ∈ τ i₂ w := by
  refine ⟨fun h w U hU ↦ ?_, fun h ↦ nhdValidOnFrame_axiomMix_of_mem_setOf h (.var p)⟩
  have hw := h (fun _ ↦ U) w
  simp only [axiomMix_def, nhdSatisfies_imp, nhdSatisfies_and, nhdSatisfies_box, nhdTruthSet] at hw
  exact hw hU

end Formula

variable {P : Type v} {W : Type w}

/-- A unimodal filter-neighborhood frame `(W, τ)` validates $\mathbf{T}$ iff $w \in U$ for every
$w \in W$ and every $U \in \tau(())(w)$. -/
theorem logicUniT_subset_nhdFrameLogic_iff [Nonempty P] {τ : Unit → W → Filter W} :
    (logicUniT : Set (Formula Unit P)) ⊆ nhdFrameLogic τ ↔
      ∀ w : W, ∀ U ∈ τ () w, w ∈ U := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let p : P := Classical.arbitrary P
    exact (Formula.nhdValidOnFrame_axiomT_iff p).mp
      (h (subset_normalLogicClosure _ ⟨.var p, rfl⟩))
  · rw [logicUniT_def]
    refine normalLogicClosure_minimal ?_ (isNormalLogic_nhdFrameLogic τ)
    rintro _ ⟨ψ, rfl⟩
    exact Formula.nhdValidOnFrame_axiomT_of_mem_self h ψ

/-- A unimodal filter-neighborhood frame `(W, τ)` validates $\mathbf{D}$ iff $\emptyset \notin
\tau(())(w)$ for every $w \in W$ (valid for any, possibly empty, variable type $P$). -/
theorem logicUniD_subset_nhdFrameLogic_iff {τ : Unit → W → Filter W} :
    (logicUniD : Set (Formula Unit P)) ⊆ nhdFrameLogic τ ↔ ∀ w : W, (∅ : Set W) ∉ τ () w := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htop : Formula.axiomD () (.top : Formula Unit P) ∈ (logicUniD : Set (Formula Unit P)) :=
      subset_normalLogicClosure _ ⟨.top, rfl⟩
    have hval := h htop
    rw [← Formula.nhdValidOnFrame_dia_top_iff P]
    intro V w
    have hw := hval V w
    rw [Formula.axiomD_def, Formula.nhdSatisfies_imp, Formula.nhdSatisfies_box,
      Formula.nhdTruthSet_top] at hw
    exact hw Filter.univ_mem
  · rw [logicUniD_def]
    refine normalLogicClosure_minimal ?_ (isNormalLogic_nhdFrameLogic τ)
    rintro _ ⟨ψ, rfl⟩
    exact Formula.nhdValidOnFrame_axiomD_of_empty_notMem h ψ

/-- A unimodal filter-neighborhood frame `(W, τ)` validates $\mathbf{K4}$ iff for every $w \in W$
and every $U \in \tau(())(w)$, $\{v \in W \mid U \in \tau(())(v)\} \in \tau(())(w)$. -/
theorem logicUniK4_subset_nhdFrameLogic_iff [Nonempty P] {τ : Unit → W → Filter W} :
    (logicUniK4 : Set (Formula Unit P)) ⊆ nhdFrameLogic τ ↔
      ∀ w : W, ∀ U ∈ τ () w, {v : W | U ∈ τ () v} ∈ τ () w := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let p : P := Classical.arbitrary P
    exact (Formula.nhdValidOnFrame_axiomFour_iff p).mp
      (h (subset_normalLogicClosure _ ⟨.var p, rfl⟩))
  · rw [logicUniK4_def]
    refine normalLogicClosure_minimal ?_ (isNormalLogic_nhdFrameLogic τ)
    rintro _ ⟨ψ, rfl⟩
    exact Formula.nhdValidOnFrame_axiomFour_of_mem_setOf h ψ

end NeighborhoodCorrespondence

section KripkeCorrespondence

namespace Formula

variable {I : Type u} {P : Type v} {W : Type w}

/-- Soundness of $(\mathrm{T}_i)$ on any Kripke frame where $R_i$ is reflexive. -/
theorem kripkeValidOnFrame_axiomT_of_refl {R : I → SetRel W W} {i : I}
    (hR : ∀ w : W, (w, w) ∈ R i) (φ : Formula I P) : (axiomT i φ).KripkeValidOnFrame R := by
  rw [← nhdValidOnFrame_kripkeToNhd_iff]
  exact nhdValidOnFrame_axiomT_of_mem_self (fun w _ hU ↦ mem_kripkeToNhd_iff.mp hU w (hR w)) φ

/-- Kripke correspondence for $(\mathrm{T}_i)$: $R \models \Box_i p \to p$ iff $R_i$ is
reflexive. -/
theorem kripkeValidOnFrame_axiomT_iff {R : I → SetRel W W} {i : I} (p : P) :
    (axiomT i (.var p)).KripkeValidOnFrame R ↔ ∀ w : W, (w, w) ∈ R i := by
  rw [← nhdValidOnFrame_kripkeToNhd_iff, nhdValidOnFrame_axiomT_iff p]
  exact ⟨fun h w ↦ h w {v | (w, v) ∈ R i} (mem_kripkeToNhd_iff.mpr fun _ hv ↦ hv),
    fun h w U hU ↦ mem_kripkeToNhd_iff.mp hU w (h w)⟩

/-- Soundness of $(\mathrm{D}_i)$ on any Kripke frame where $R_i$ is serial. -/
theorem kripkeValidOnFrame_axiomD_of_serial {R : I → SetRel W W} {i : I}
    (hR : ∀ w : W, ∃ v : W, (w, v) ∈ R i) (φ : Formula I P) :
    (axiomD i φ).KripkeValidOnFrame R := by
  rw [← nhdValidOnFrame_kripkeToNhd_iff]
  refine nhdValidOnFrame_axiomD_of_empty_notMem (fun w hmem ↦ ?_) φ
  obtain ⟨v, hwv⟩ := hR w
  exact mem_kripkeToNhd_iff.mp hmem v hwv

/-- Kripke correspondence for $(\mathrm{D}_i)$: $R \models \Box_i p \to \Diamond_i p$ iff $R_i$ is
serial. -/
theorem kripkeValidOnFrame_axiomD_iff {R : I → SetRel W W} {i : I} (p : P) :
    (axiomD i (.var p)).KripkeValidOnFrame R ↔ ∀ w : W, ∃ v : W, (w, v) ∈ R i := by
  rw [← nhdValidOnFrame_kripkeToNhd_iff, nhdValidOnFrame_axiomD_iff p]
  refine ⟨fun h w ↦ ?_, fun h w hmem ↦ ?_⟩
  · by_contra hno
    exact h w (mem_kripkeToNhd_iff.mpr fun v hwv ↦ hno ⟨v, hwv⟩)
  · obtain ⟨v, hwv⟩ := h w
    exact mem_kripkeToNhd_iff.mp hmem v hwv

/-- Variable-free Kripke correspondence for seriality: $R \models \Diamond_i \top$ iff $R_i$ is
serial. -/
theorem kripkeValidOnFrame_dia_top_iff (P : Type v) {R : I → SetRel W W} {i : I} :
    (dia i .top : Formula I P).KripkeValidOnFrame R ↔ ∀ w : W, ∃ v : W, (w, v) ∈ R i := by
  simp [kripkeSatisfies_dia]

/-- Soundness of $(4_i)$ on any Kripke frame where $R_i$ is transitive ($R_i \circ R_i \subseteq
R_i$). -/
theorem kripkeValidOnFrame_axiomFour_of_comp_subset {R : I → SetRel W W} {i : I}
    (hR : (R i).comp (R i) ⊆ R i) (φ : Formula I P) : (axiomFour i φ).KripkeValidOnFrame R := by
  rw [← nhdValidOnFrame_kripkeToNhd_iff]
  refine nhdValidOnFrame_axiomFour_of_mem_setOf (fun w U hU ↦ ?_) φ
  refine mem_kripkeToNhd_iff.mpr fun v hwv ↦ mem_kripkeToNhd_iff.mpr fun u hvu ↦ ?_
  exact mem_kripkeToNhd_iff.mp hU u (hR ⟨v, hwv, hvu⟩)

/-- Kripke correspondence for $(4_i)$: $R \models \Box_i p \to \Box_i \Box_i p$ iff
$R_i \circ R_i \subseteq R_i$. -/
theorem kripkeValidOnFrame_axiomFour_iff {R : I → SetRel W W} {i : I} (p : P) :
    (axiomFour i (.var p)).KripkeValidOnFrame R ↔ (R i).comp (R i) ⊆ R i := by
  rw [← nhdValidOnFrame_kripkeToNhd_iff, nhdValidOnFrame_axiomFour_iff p]
  refine ⟨fun h ⟨w, u⟩ ⟨v, hwv, hvu⟩ ↦ ?_, fun h w U hU ↦ ?_⟩
  · have hset := h w {z | (w, z) ∈ R i} (mem_kripkeToNhd_iff.mpr fun _ hz ↦ hz)
    exact mem_kripkeToNhd_iff.mp (mem_kripkeToNhd_iff.mp hset v hwv) u hvu
  · exact mem_kripkeToNhd_iff.mpr fun v hwv ↦ mem_kripkeToNhd_iff.mpr fun u hvu ↦
      mem_kripkeToNhd_iff.mp hU u (h ⟨v, hwv, hvu⟩)

/-- Soundness of $(\mathrm{sub}_{i_0, i_1, i_2})$ on any Kripke frame satisfying
$R_{i_1} \subseteq R_{i_0}$ and $R_{i_2} \subseteq R_{i_0}$. -/
theorem kripkeValidOnFrame_axiomSub_of_subset {R : I → SetRel W W} {i₀ i₁ i₂ : I}
    (h1 : R i₁ ⊆ R i₀) (h2 : R i₂ ⊆ R i₀) (φ : Formula I P) :
    (axiomSub i₀ i₁ i₂ φ).KripkeValidOnFrame R := by
  rw [← nhdValidOnFrame_kripkeToNhd_iff]
  refine nhdValidOnFrame_axiomSub_of_subset (fun w U hU ↦ ?_) φ
  exact ⟨mem_kripkeToNhd_iff.mpr fun v hv ↦ mem_kripkeToNhd_iff.mp hU v (h1 hv),
    mem_kripkeToNhd_iff.mpr fun v hv ↦ mem_kripkeToNhd_iff.mp hU v (h2 hv)⟩

/-- Kripke correspondence for $(\mathrm{sub}_{i_0, i_1, i_2})$:
$R \models \Box_{i_0} p \to (\Box_{i_1} p \land \Box_{i_2} p)$ iff
$R_{i_1} \subseteq R_{i_0}$ and $R_{i_2} \subseteq R_{i_0}$. -/
theorem kripkeValidOnFrame_axiomSub_iff {R : I → SetRel W W} {i₀ i₁ i₂ : I} (p : P) :
    (axiomSub i₀ i₁ i₂ (.var p)).KripkeValidOnFrame R ↔ R i₁ ⊆ R i₀ ∧ R i₂ ⊆ R i₀ := by
  rw [← nhdValidOnFrame_kripkeToNhd_iff, nhdValidOnFrame_axiomSub_iff p]
  refine ⟨fun h ↦ ⟨fun ⟨w, v⟩ hwv ↦ ?_, fun ⟨w, v⟩ hwv ↦ ?_⟩,
    fun ⟨h1, h2⟩ w U hU ↦
      ⟨mem_kripkeToNhd_iff.mpr fun v hv ↦ mem_kripkeToNhd_iff.mp hU v (h1 hv),
        mem_kripkeToNhd_iff.mpr fun v hv ↦ mem_kripkeToNhd_iff.mp hU v (h2 hv)⟩⟩
  · have hmem := (h w {u | (w, u) ∈ R i₀} (mem_kripkeToNhd_iff.mpr fun _ hu ↦ hu)).1
    exact mem_kripkeToNhd_iff.mp hmem v hwv
  · have hmem := (h w {u | (w, u) ∈ R i₀} (mem_kripkeToNhd_iff.mpr fun _ hu ↦ hu)).2
    exact mem_kripkeToNhd_iff.mp hmem v hwv

/-- Soundness of $(\mathrm{mix}_{i_0, i_1, i_2})$ on any Kripke frame satisfying
$(R_{i_1} \circ R_{i_2}) \subseteq R_{i_0}$ and $(R_{i_2} \circ R_{i_1}) \subseteq R_{i_0}$. -/
theorem kripkeValidOnFrame_axiomMix_of_comp_subset {R : I → SetRel W W} {i₀ i₁ i₂ : I}
    (h12 : (R i₁).comp (R i₂) ⊆ R i₀) (h21 : (R i₂).comp (R i₁) ⊆ R i₀) (φ : Formula I P) :
    (axiomMix i₀ i₁ i₂ φ).KripkeValidOnFrame R := by
  rw [← nhdValidOnFrame_kripkeToNhd_iff]
  refine nhdValidOnFrame_axiomMix_of_mem_setOf (fun w U hU ↦ ?_) φ
  exact ⟨mem_kripkeToNhd_iff.mpr fun v hwv ↦ mem_kripkeToNhd_iff.mpr fun u hvu ↦
      mem_kripkeToNhd_iff.mp hU u (h12 ⟨v, hwv, hvu⟩),
    mem_kripkeToNhd_iff.mpr fun v hwv ↦ mem_kripkeToNhd_iff.mpr fun u hvu ↦
      mem_kripkeToNhd_iff.mp hU u (h21 ⟨v, hwv, hvu⟩)⟩

/-- Kripke correspondence for $(\mathrm{mix}_{i_0, i_1, i_2})$:
$R \models \Box_{i_0} p \to (\Box_{i_1} \Box_{i_2} p \land \Box_{i_2} \Box_{i_1} p)$ iff
$R_{i_1} \circ R_{i_2} \subseteq R_{i_0}$ and $R_{i_2} \circ R_{i_1} \subseteq R_{i_0}$. -/
theorem kripkeValidOnFrame_axiomMix_iff {R : I → SetRel W W} {i₀ i₁ i₂ : I} (p : P) :
    (axiomMix i₀ i₁ i₂ (.var p)).KripkeValidOnFrame R ↔
      (R i₁).comp (R i₂) ⊆ R i₀ ∧ (R i₂).comp (R i₁) ⊆ R i₀ := by
  rw [← nhdValidOnFrame_kripkeToNhd_iff, nhdValidOnFrame_axiomMix_iff p]
  refine ⟨fun h ↦ ⟨fun ⟨w, u⟩ ⟨v, hwv, hvu⟩ ↦ ?_, fun ⟨w, u⟩ ⟨v, hwv, hvu⟩ ↦ ?_⟩,
    fun ⟨h12, h21⟩ w U hU ↦
      ⟨mem_kripkeToNhd_iff.mpr fun v hwv ↦ mem_kripkeToNhd_iff.mpr fun u hvu ↦
          mem_kripkeToNhd_iff.mp hU u (h12 ⟨v, hwv, hvu⟩),
        mem_kripkeToNhd_iff.mpr fun v hwv ↦ mem_kripkeToNhd_iff.mpr fun u hvu ↦
          mem_kripkeToNhd_iff.mp hU u (h21 ⟨v, hwv, hvu⟩)⟩⟩
  · have hmem := (h w {z | (w, z) ∈ R i₀} (mem_kripkeToNhd_iff.mpr fun _ hz ↦ hz)).1
    exact mem_kripkeToNhd_iff.mp (mem_kripkeToNhd_iff.mp hmem v hwv) u hvu
  · have hmem := (h w {z | (w, z) ∈ R i₀} (mem_kripkeToNhd_iff.mpr fun _ hz ↦ hz)).2
    exact mem_kripkeToNhd_iff.mp (mem_kripkeToNhd_iff.mp hmem v hwv) u hvu

end Formula

variable {P : Type v} {W : Type w}

/-- A unimodal Kripke frame `(W, R)` validates $\mathbf{T}$ iff `R ()` is reflexive. -/
theorem logicUniT_subset_kripkeFrameLogic_iff [Nonempty P] {R : Unit → SetRel W W} :
    (logicUniT : Set (Formula Unit P)) ⊆ kripkeFrameLogic R ↔ ∀ w : W, (w, w) ∈ R () := by
  rw [← nhdFrameLogic_kripkeToNhd, logicUniT_subset_nhdFrameLogic_iff]
  exact ⟨fun h w ↦ h w {v | (w, v) ∈ R ()} (mem_kripkeToNhd_iff.mpr fun _ hv ↦ hv),
    fun h w U hU ↦ mem_kripkeToNhd_iff.mp hU w (h w)⟩

/-- A unimodal Kripke frame `(W, R)` validates $\mathbf{D}$ iff `R ()` is serial (valid for any,
possibly empty, variable type $P$). -/
theorem logicUniD_subset_kripkeFrameLogic_iff {R : Unit → SetRel W W} :
    (logicUniD : Set (Formula Unit P)) ⊆ kripkeFrameLogic R ↔ ∀ w : W, ∃ v : W, (w, v) ∈ R () := by
  rw [← nhdFrameLogic_kripkeToNhd, logicUniD_subset_nhdFrameLogic_iff]
  refine ⟨fun h w ↦ ?_, fun h w hmem ↦ ?_⟩
  · by_contra hno
    exact h w (mem_kripkeToNhd_iff.mpr fun v hwv ↦ hno ⟨v, hwv⟩)
  · obtain ⟨v, hwv⟩ := h w
    exact mem_kripkeToNhd_iff.mp hmem v hwv

/-- A unimodal Kripke frame `(W, R)` validates $\mathbf{K4}$ iff `R ()` is transitive. -/
theorem logicUniK4_subset_kripkeFrameLogic_iff [Nonempty P] {R : Unit → SetRel W W} :
    (logicUniK4 : Set (Formula Unit P)) ⊆ kripkeFrameLogic R ↔ (R ()).comp (R ()) ⊆ R () := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let p : P := Classical.arbitrary P
    exact (Formula.kripkeValidOnFrame_axiomFour_iff p).mp
      (h (subset_normalLogicClosure _ ⟨.var p, rfl⟩))
  · rw [logicUniK4_def]
    refine normalLogicClosure_minimal ?_ (isNormalLogic_kripkeFrameLogic R)
    rintro _ ⟨ψ, rfl⟩
    exact Formula.kripkeValidOnFrame_axiomFour_of_comp_subset h ψ

end KripkeCorrespondence

end Correspondence

section BoundedMorphisms

variable {I : Type u} {P : Type v} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}

/-- A map $f : W_1 \to W_2$ is a *Kripke bounded morphism* (or *$p$-morphism*) from
$(W_1, R_1)$ to $(W_2, R_2)$ if it preserves accessibility (`forth`) and lifts target
accessibility steps back to the source (`back`) in every modality $i \in I$. -/
structure IsKripkeBoundedMorphism (R₁ : I → SetRel W₁ W₁) (R₂ : I → SetRel W₂ W₂)
    (f : W₁ → W₂) : Prop where
  /-- Forth condition: $(w, v) \in R_{1,i} \implies (f(w), f(v)) \in R_{2,i}$. -/
  forth : ∀ (i : I) (w v : W₁), (w, v) ∈ R₁ i → (f w, f v) ∈ R₂ i
  /-- Back condition: $(f(w), u) \in R_{2,i} \implies \exists v \in W_1,\,
  (w, v) \in R_{1,i} \land f(v) = u$. -/
  back : ∀ (i : I) (w : W₁) (u : W₂), (f w, u) ∈ R₂ i → ∃ v : W₁, (w, v) ∈ R₁ i ∧ f v = u

lemma isKripkeBoundedMorphism_def (R₁ : I → SetRel W₁ W₁) (R₂ : I → SetRel W₂ W₂)
    (f : W₁ → W₂) :
    IsKripkeBoundedMorphism R₁ R₂ f ↔
      (∀ (i : I) (w v : W₁), (w, v) ∈ R₁ i → (f w, f v) ∈ R₂ i) ∧
        (∀ (i : I) (w : W₁) (u : W₂), (f w, u) ∈ R₂ i → ∃ v : W₁, (w, v) ∈ R₁ i ∧ f v = u) :=
  ⟨fun h ↦ ⟨h.forth, h.back⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

@[simp, grind =] theorem isKripkeBoundedMorphism_iff {R₁ : I → SetRel W₁ W₁}
    {R₂ : I → SetRel W₂ W₂} {f : W₁ → W₂} :
    IsKripkeBoundedMorphism R₁ R₂ f ↔
      (∀ (i : I) (w v : W₁), (w, v) ∈ R₁ i → (f w, f v) ∈ R₂ i) ∧
        (∀ (i : I) (w : W₁) (u : W₂), (f w, u) ∈ R₂ i → ∃ v : W₁, (w, v) ∈ R₁ i ∧ f v = u) :=
  isKripkeBoundedMorphism_def R₁ R₂ f

/-- Characterization of Kripke bounded morphisms via successor-set images:
$f(R_{1,i}(w)) = R_{2,i}(f(w))$ for all $i \in I$ and $w \in W_1$. -/
theorem isKripkeBoundedMorphism_iff_image_eq {R₁ : I → SetRel W₁ W₁} {R₂ : I → SetRel W₂ W₂}
    {f : W₁ → W₂} :
    IsKripkeBoundedMorphism R₁ R₂ f ↔
      ∀ (i : I) (w : W₁), f '' {v : W₁ | (w, v) ∈ R₁ i} = {u : W₂ | (f w, u) ∈ R₂ i} := by
  refine ⟨fun hf i w ↦ ?_, fun h ↦ ⟨fun i w v hv ↦ ?_, fun i w u hu ↦ ?_⟩⟩
  · ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨v, hv, hfv⟩ ↦ hfv ▸ hf.forth i w v hv, fun hu ↦ hf.back i w u hu⟩
  · have hmem : f v ∈ f '' {v' : W₁ | (w, v') ∈ R₁ i} := Set.mem_image_of_mem f hv
    rw [h i w] at hmem
    exact hmem
  · have hmem : u ∈ {u' : W₂ | (f w, u') ∈ R₂ i} := hu
    rw [← h i w] at hmem
    exact hmem

/-- The identity map is a Kripke bounded morphism on every Kripke frame. -/
theorem isKripkeBoundedMorphism_id (R : I → SetRel W W) : IsKripkeBoundedMorphism R R id :=
  ⟨fun _ _ _ h ↦ h, fun _ _ u h ↦ ⟨u, h, rfl⟩⟩

/-- Kripke bounded morphisms are closed under function composition. -/
theorem IsKripkeBoundedMorphism.comp {R₁ : I → SetRel W₁ W₁} {R₂ : I → SetRel W₂ W₂}
    {R₃ : I → SetRel W₃ W₃} {f : W₁ → W₂} {g : W₂ → W₃}
    (hg : IsKripkeBoundedMorphism R₂ R₃ g) (hf : IsKripkeBoundedMorphism R₁ R₂ f) :
    IsKripkeBoundedMorphism R₁ R₃ (g ∘ f) := by
  refine ⟨fun i w v h ↦ hg.forth i (f w) (f v) (hf.forth i w v h), fun i w u h ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := hg.back i (f w) u h
  obtain ⟨v, hv, rfl⟩ := hf.back i w y hy
  exact ⟨v, hv, rfl⟩

/-- A map $f : W_1 \to W_2$ is a *neighborhood bounded morphism* (or *neighborhood
$p$-morphism*) from $(W_1, \tau_1)$ to $(W_2, \tau_2)$ if forward images of
$\tau_{1,i}(w)$-neighborhoods belong to $\tau_{2,i}(f(w))$ (`forth`) and every
$\tau_{2,i}(f(w))$-neighborhood contains the forward image of some
$\tau_{1,i}(w)$-neighborhood (`back`). -/
structure IsNhdBoundedMorphism (τ₁ : I → W₁ → Filter W₁) (τ₂ : I → W₂ → Filter W₂)
    (f : W₁ → W₂) : Prop where
  /-- Forth condition: $U \in \tau_{1,i}(w) \implies f(U) \in \tau_{2,i}(f(w))$. -/
  forth : ∀ (i : I) (w : W₁) (U : Set W₁), U ∈ τ₁ i w → f '' U ∈ τ₂ i (f w)
  /-- Back condition: $V \in \tau_{2,i}(f(w)) \implies \exists U \in \tau_{1,i}(w),\,
  f(U) \subseteq V$. -/
  back : ∀ (i : I) (w : W₁) (V : Set W₂), V ∈ τ₂ i (f w) → ∃ U ∈ τ₁ i w, f '' U ⊆ V

lemma isNhdBoundedMorphism_def (τ₁ : I → W₁ → Filter W₁) (τ₂ : I → W₂ → Filter W₂)
    (f : W₁ → W₂) :
    IsNhdBoundedMorphism τ₁ τ₂ f ↔
      (∀ (i : I) (w : W₁) (U : Set W₁), U ∈ τ₁ i w → f '' U ∈ τ₂ i (f w)) ∧
        (∀ (i : I) (w : W₁) (V : Set W₂), V ∈ τ₂ i (f w) → ∃ U ∈ τ₁ i w, f '' U ⊆ V) :=
  ⟨fun h ↦ ⟨h.forth, h.back⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

@[simp, grind =] theorem isNhdBoundedMorphism_iff {τ₁ : I → W₁ → Filter W₁}
    {τ₂ : I → W₂ → Filter W₂} {f : W₁ → W₂} :
    IsNhdBoundedMorphism τ₁ τ₂ f ↔
      (∀ (i : I) (w : W₁) (U : Set W₁), U ∈ τ₁ i w → f '' U ∈ τ₂ i (f w)) ∧
        (∀ (i : I) (w : W₁) (V : Set W₂), V ∈ τ₂ i (f w) → ∃ U ∈ τ₁ i w, f '' U ⊆ V) :=
  isNhdBoundedMorphism_def τ₁ τ₂ f

/-- Equivalence between `IsNhdBoundedMorphism` and filter pushforward equality:
$f_*(\tau_{1,i}(w)) = \tau_{2,i}(f(w))$ for all $i \in I$ and $w \in W_1$. -/
theorem isNhdBoundedMorphism_iff_map_eq {τ₁ : I → W₁ → Filter W₁} {τ₂ : I → W₂ → Filter W₂}
    {f : W₁ → W₂} :
    IsNhdBoundedMorphism τ₁ τ₂ f ↔ ∀ (i : I) (w : W₁), Filter.map f (τ₁ i w) = τ₂ i (f w) := by
  refine ⟨fun hf i w ↦ Filter.ext fun V ↦ ?_, fun h ↦ ⟨fun i w U hU ↦ ?_, fun i w V hV ↦ ?_⟩⟩
  · rw [Filter.mem_map]
    refine ⟨fun hV ↦ Filter.mem_of_superset (hf.forth i w (f ⁻¹' V) hV)
        (Set.image_preimage_subset f V), fun hV ↦ ?_⟩
    obtain ⟨U, hU, hsub⟩ := hf.back i w V hV
    exact Filter.mem_of_superset hU (Set.image_subset_iff.mp hsub)
  · rw [← h i w]
    exact Filter.image_mem_map hU
  · rw [← h i w, Filter.mem_map_iff_exists_image] at hV
    exact hV

/-- Preimage characterization of neighborhood bounded morphisms:
$V \in \tau_{2,i}(f(w)) \iff f^{-1}(V) \in \tau_{1,i}(w)$ for all $i \in I$, $w \in W_1$, and
$V \subseteq W_2$. -/
theorem isNhdBoundedMorphism_iff_preimage {τ₁ : I → W₁ → Filter W₁} {τ₂ : I → W₂ → Filter W₂}
    {f : W₁ → W₂} :
    IsNhdBoundedMorphism τ₁ τ₂ f ↔
      ∀ (i : I) (w : W₁) (V : Set W₂), V ∈ τ₂ i (f w) ↔ f ⁻¹' V ∈ τ₁ i w := by
  rw [isNhdBoundedMorphism_iff_map_eq]
  simp only [Filter.ext_iff, Filter.mem_map, eq_comm]

/-- Preimage membership invariance along a neighborhood bounded morphism. -/
theorem IsNhdBoundedMorphism.preimage_mem_iff {τ₁ : I → W₁ → Filter W₁}
    {τ₂ : I → W₂ → Filter W₂} {f : W₁ → W₂} (hf : IsNhdBoundedMorphism τ₁ τ₂ f)
    (i : I) (w : W₁) (V : Set W₂) : f ⁻¹' V ∈ τ₁ i w ↔ V ∈ τ₂ i (f w) :=
  (isNhdBoundedMorphism_iff_preimage.mp hf i w V).symm

/-- The identity map is a neighborhood bounded morphism on every filter-neighborhood frame. -/
theorem isNhdBoundedMorphism_id (τ : I → W → Filter W) : IsNhdBoundedMorphism τ τ id :=
  isNhdBoundedMorphism_iff_map_eq.mpr fun _ _ ↦ Filter.map_id

/-- Neighborhood bounded morphisms are closed under function composition. -/
theorem IsNhdBoundedMorphism.comp {τ₁ : I → W₁ → Filter W₁} {τ₂ : I → W₂ → Filter W₂}
    {τ₃ : I → W₃ → Filter W₃} {f : W₁ → W₂} {g : W₂ → W₃}
    (hg : IsNhdBoundedMorphism τ₂ τ₃ g) (hf : IsNhdBoundedMorphism τ₁ τ₂ f) :
    IsNhdBoundedMorphism τ₁ τ₃ (g ∘ f) := by
  rw [isNhdBoundedMorphism_iff_map_eq] at hg hf ⊢
  intro i w
  rw [← Filter.map_map, hf i w, hg i (f w)]
  rfl

/-- Full faithfulness of `kripkeToNhd`: $f$ is a neighborhood bounded morphism from
`kripkeToNhd R₁` to `kripkeToNhd R₂` iff $f$ is a Kripke bounded morphism from `R₁` to `R₂`. -/
theorem isNhdBoundedMorphism_kripkeToNhd_iff {R₁ : I → SetRel W₁ W₁} {R₂ : I → SetRel W₂ W₂}
    {f : W₁ → W₂} :
    IsNhdBoundedMorphism (kripkeToNhd R₁) (kripkeToNhd R₂) f ↔
      IsKripkeBoundedMorphism R₁ R₂ f := by
  rw [isNhdBoundedMorphism_iff_map_eq, isKripkeBoundedMorphism_iff_image_eq]
  simp only [kripkeToNhd_apply, Filter.map_principal, Filter.principal_eq_iff_eq]

/-- Every Kripke bounded morphism induces a neighborhood bounded morphism between the induced
filter-neighborhood frames. -/
theorem IsKripkeBoundedMorphism.toNhd {R₁ : I → SetRel W₁ W₁} {R₂ : I → SetRel W₂ W₂}
    {f : W₁ → W₂} (hf : IsKripkeBoundedMorphism R₁ R₂ f) :
    IsNhdBoundedMorphism (kripkeToNhd R₁) (kripkeToNhd R₂) f :=
  isNhdBoundedMorphism_kripkeToNhd_iff.mpr hf

/-- Truth-set invariance for neighborhood bounded morphisms:
$\llbracket \varphi \rrbracket_{\tau_1, f^* V_2} = f^{-1}(\llbracket \varphi
\rrbracket_{\tau_2, V_2})$. -/
theorem IsNhdBoundedMorphism.preimage_nhdTruthSet {τ₁ : I → W₁ → Filter W₁}
    {τ₂ : I → W₂ → Filter W₂} {f : W₁ → W₂} (hf : IsNhdBoundedMorphism τ₁ τ₂ f)
    (V₂ : P → Set W₂) (φ : Formula I P) :
    f ⁻¹' φ.nhdTruthSet τ₂ V₂ = φ.nhdTruthSet τ₁ (fun p ↦ f ⁻¹' V₂ p) := by
  induction φ with
  | bot | var _ => rfl
  | neg _ ih => simp [Set.preimage_compl, ih]
  | and _ _ ih₁ ih₂ => simp [Set.preimage_inter, ih₁, ih₂]
  | box i ψ ih =>
    ext w
    simp only [Set.mem_preimage, Formula.nhdTruthSet, Set.mem_ofPred_eq, ← ih]
    exact (hf.preimage_mem_iff i w _).symm

/-- Satisfaction invariance for neighborhood bounded morphisms:
$(\tau_1, f^* V_2), w \models \varphi \iff (\tau_2, V_2), f(w) \models \varphi$. -/
theorem IsNhdBoundedMorphism.satisfies_iff {τ₁ : I → W₁ → Filter W₁} {τ₂ : I → W₂ → Filter W₂}
    {f : W₁ → W₂} (hf : IsNhdBoundedMorphism τ₁ τ₂ f) (V₂ : P → Set W₂) (w : W₁)
    (φ : Formula I P) :
    φ.NhdSatisfies τ₁ (fun p ↦ f ⁻¹' V₂ p) w ↔ φ.NhdSatisfies τ₂ V₂ (f w) := by
  simpa only [Formula.nhdSatisfies_def, Set.mem_preimage] using
    (Set.ext_iff.mp (hf.preimage_nhdTruthSet V₂ φ) w).symm

/-- Surjective neighborhood bounded morphisms preserve frame validity. -/
theorem IsNhdBoundedMorphism.validOnFrame_of_surjective {τ₁ : I → W₁ → Filter W₁}
    {τ₂ : I → W₂ → Filter W₂} {f : W₁ → W₂} (hf : IsNhdBoundedMorphism τ₁ τ₂ f)
    (hsurj : Function.Surjective f) {φ : Formula I P} (hφ : φ.NhdValidOnFrame τ₁) :
    φ.NhdValidOnFrame τ₂ := fun V₂ w₂ ↦ by
  obtain ⟨w₁, rfl⟩ := hsurj w₂
  exact (hf.satisfies_iff V₂ w₁ φ).mp (hφ (fun p ↦ f ⁻¹' V₂ p) w₁)

/-- Surjective neighborhood bounded morphisms preserve frame logics:
$\mathrm{Log}(\tau_1) \subseteq \mathrm{Log}(\tau_2)$. -/
theorem IsNhdBoundedMorphism.logic_subset_of_surjective {τ₁ : I → W₁ → Filter W₁}
    {τ₂ : I → W₂ → Filter W₂} {f : W₁ → W₂} (hf : IsNhdBoundedMorphism τ₁ τ₂ f)
    (hsurj : Function.Surjective f) :
    (nhdFrameLogic τ₁ : Set (Formula I P)) ⊆ nhdFrameLogic τ₂ :=
  fun _ hφ ↦ hf.validOnFrame_of_surjective hsurj hφ

/-- Truth-set invariance for Kripke bounded morphisms:
$\llbracket \varphi \rrbracket_{R_1, f^* V_2} = f^{-1}(\llbracket \varphi
\rrbracket_{R_2, V_2})$. -/
theorem IsKripkeBoundedMorphism.preimage_kripkeTruthSet {R₁ : I → SetRel W₁ W₁}
    {R₂ : I → SetRel W₂ W₂} {f : W₁ → W₂} (hf : IsKripkeBoundedMorphism R₁ R₂ f)
    (V₂ : P → Set W₂) (φ : Formula I P) :
    f ⁻¹' φ.kripkeTruthSet R₂ V₂ = φ.kripkeTruthSet R₁ (fun p ↦ f ⁻¹' V₂ p) := by
  simpa only [Formula.nhdTruthSet_kripkeToNhd] using hf.toNhd.preimage_nhdTruthSet V₂ φ

/-- Satisfaction invariance for Kripke bounded morphisms:
$(R_1, f^* V_2), w \models \varphi \iff (R_2, V_2), f(w) \models \varphi$. -/
theorem IsKripkeBoundedMorphism.satisfies_iff {R₁ : I → SetRel W₁ W₁} {R₂ : I → SetRel W₂ W₂}
    {f : W₁ → W₂} (hf : IsKripkeBoundedMorphism R₁ R₂ f) (V₂ : P → Set W₂) (w : W₁)
    (φ : Formula I P) :
    φ.KripkeSatisfies R₁ (fun p ↦ f ⁻¹' V₂ p) w ↔ φ.KripkeSatisfies R₂ V₂ (f w) := by
  simpa only [Formula.nhdSatisfies_kripkeToNhd_iff] using hf.toNhd.satisfies_iff V₂ w φ

/-- Surjective Kripke bounded morphisms preserve Kripke frame validity. -/
theorem IsKripkeBoundedMorphism.validOnFrame_of_surjective {R₁ : I → SetRel W₁ W₁}
    {R₂ : I → SetRel W₂ W₂} {f : W₁ → W₂} (hf : IsKripkeBoundedMorphism R₁ R₂ f)
    (hsurj : Function.Surjective f) {φ : Formula I P} (hφ : φ.KripkeValidOnFrame R₁) :
    φ.KripkeValidOnFrame R₂ := fun V₂ w₂ ↦ by
  obtain ⟨w₁, rfl⟩ := hsurj w₂
  exact (hf.satisfies_iff V₂ w₁ φ).mp (hφ (fun p ↦ f ⁻¹' V₂ p) w₁)

/-- Surjective Kripke bounded morphisms preserve frame logics:
$\mathrm{Log}(R_1) \subseteq \mathrm{Log}(R_2)$. -/
theorem IsKripkeBoundedMorphism.logic_subset_of_surjective {R₁ : I → SetRel W₁ W₁}
    {R₂ : I → SetRel W₂ W₂} {f : W₁ → W₂} (hf : IsKripkeBoundedMorphism R₁ R₂ f)
    (hsurj : Function.Surjective f) :
    (kripkeFrameLogic R₁ : Set (Formula I P)) ⊆ kripkeFrameLogic R₂ :=
  fun _ hφ ↦ hf.validOnFrame_of_surjective hsurj hφ

end BoundedMorphisms

section NonVacuity

/-- Non-vacuity and separation witness for Kripke semantics: the shift Kripke frame on $\mathbb{Z}$
is a bundled `KripkeFrame` that validates $\mathbf{D}$ and refutes $(\mathrm{T})$. -/
theorem exists_nontrivial_kripkeFrame_not_axiomT :
    ∃ (F : KripkeFrame.{0, 0} Unit) (_ : Nontrivial F.World),
      (logicUniD : Set (Formula Unit ℕ)) ⊆ F.logic ∧
        ¬ (Formula.axiomT () (.var 0) : Formula Unit ℕ).KripkeValidOnFrame F.rel := by
  let F : KripkeFrame.{0, 0} Unit :=
    { World := ℤ, nonempty := ⟨0⟩, rel := fun _ ↦ {p : ℤ × ℤ | p.2 = p.1 + 1} }
  refine ⟨F, inferInstance, ?_, ?_⟩
  · rw [KripkeFrame.logic_def, logicUniD_subset_kripkeFrameLogic_iff]
    exact fun z ↦ ⟨z + 1, rfl⟩
  · rw [Formula.kripkeValidOnFrame_axiomT_iff 0]
    intro h
    have h0 : (0, 0) ∈ F.rel () := h 0
    simp only [F, Set.mem_ofPred_eq] at h0
    omega

/-- Non-Kripke filter-neighborhood frame witness: the tail filter on $\mathbb{N}$ yields a
nontrivial unimodal `NeighborhoodFrame` validating $\mathbf{D}$ and refuting $(\mathrm{T})$ that
cannot arise from any Kripke relation via `kripkeToNhd`. -/
theorem exists_nontrivial_nhdFrame_not_kripke :
    ∃ (X : NeighborhoodFrame.{0, 0} Unit) (_ : Nontrivial X.World),
      (logicUniD : Set (Formula Unit ℕ)) ⊆ X.logic ∧
        ¬ (Formula.axiomT () (.var 0) : Formula Unit ℕ).NhdValidOnFrame X.nhds ∧
        ∀ R : Unit → SetRel X.World X.World, X.nhds ≠ kripkeToNhd R := by
  let tailFilter : Filter ℕ :=
    { sets := {U : Set ℕ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ∈ U}
      univ_sets := ⟨0, fun _ _ ↦ Set.mem_univ _⟩
      sets_of_superset := fun ⟨N, hN⟩ hsub ↦ ⟨N, fun n hn ↦ hsub (hN n hn)⟩
      inter_sets := fun ⟨N₁, h1⟩ ⟨N₂, h2⟩ ↦
        ⟨max N₁ N₂, fun n hn ↦ ⟨h1 n ((le_max_left N₁ N₂).trans hn),
          h2 n ((le_max_right N₁ N₂).trans hn)⟩⟩ }
  let X : NeighborhoodFrame.{0, 0} Unit :=
    { World := ℕ, nonempty := ⟨0⟩, nhds := fun _ _ ↦ tailFilter }
  refine ⟨X, inferInstance, ?_, ?_, fun R heq ↦ ?_⟩
  · rw [NeighborhoodFrame.logic_def, logicUniD_subset_nhdFrameLogic_iff]
    rintro _ ⟨N, hN⟩
    exact hN N (le_refl N)
  · rw [Formula.nhdValidOnFrame_axiomT_iff 0]
    intro h
    have hmem : {n : ℕ | 1 ≤ n} ∈ X.nhds () 0 := ⟨1, fun n hn ↦ hn⟩
    have h0 : (0 : ℕ) ∈ {n : ℕ | 1 ≤ n} := h 0 _ hmem
    simp only [Set.mem_ofPred_eq] at h0
    omega
  · have hfn : X.nhds () 0 = kripkeToNhd R () 0 := congrFun (congrFun heq ()) 0
    let S : Set ℕ := {v : ℕ | (0, v) ∈ R ()}
    have hS : S ∈ X.nhds () 0 := by rw [hfn]; exact mem_kripkeToNhd_iff.mpr fun _ hv ↦ hv
    rcases hS with ⟨N, hN⟩
    have hNmem : N ∈ S := hN N (le_refl N)
    have hSdiff : S \ {N} ∈ X.nhds () 0 :=
      ⟨N + 1, fun n hn ↦ ⟨hN n (by omega), fun heqN ↦ by
        simp only [Set.mem_singleton_iff] at heqN; omega⟩⟩
    rw [hfn] at hSdiff
    exact (mem_kripkeToNhd_iff.mp hSdiff N hNmem).2 rfl

/-- Non-vacuity witness for surjective bounded morphisms: parity projection $\mathbb{Z} \to
\mathrm{Bool}$ from the integer shift frame onto the 2-cycle is a surjective non-injective
`IsKripkeBoundedMorphism` (and hence `IsNhdBoundedMorphism`). -/
theorem exists_nontrivial_surjective_kripkeBoundedMorphism :
    ∃ (W₁ W₂ : Type) (_ : Nontrivial W₁) (_ : Nontrivial W₂)
      (R₁ : Unit → SetRel W₁ W₁) (R₂ : Unit → SetRel W₂ W₂) (f : W₁ → W₂),
      Function.Surjective f ∧ ¬ Function.Injective f ∧
        IsKripkeBoundedMorphism R₁ R₂ f ∧
        IsNhdBoundedMorphism (kripkeToNhd R₁) (kripkeToNhd R₂) f := by
  let R₁ : Unit → SetRel ℤ ℤ := fun _ ↦ {p : ℤ × ℤ | p.2 = p.1 + 1}
  let R₂ : Unit → SetRel Bool Bool := fun _ ↦ {p : Bool × Bool | p.2 = !p.1}
  let f : ℤ → Bool := fun z ↦ decide (z % 2 = 0)
  have hf_succ : ∀ z : ℤ, f (z + 1) = !f z := fun z ↦ by
    by_cases hz : z % 2 = 0
    · have h1 : (z + 1) % 2 ≠ 0 := by omega
      simp [f, hz, h1]
    · have h1 : (z + 1) % 2 = 0 := by omega
      simp [f, hz, h1]
  have hbm : IsKripkeBoundedMorphism R₁ R₂ f := by
    refine ⟨fun _ w v hwv ↦ ?_, fun _ w u hu ↦ ⟨w + 1, rfl, ?_⟩⟩
    · simp only [R₁, R₂, Set.mem_ofPred_eq] at hwv ⊢
      rw [hwv, hf_succ]
    · simp only [R₂, Set.mem_ofPred_eq] at hu
      rw [hf_succ, hu]
  refine ⟨ℤ, Bool, inferInstance, inferInstance, R₁, R₂, f, fun b ↦ ?_, fun hinj ↦ ?_, hbm,
    hbm.toNhd⟩
  · cases b
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · have heq : f 0 = f 2 := by decide
    have h02 : (0 : ℤ) = 2 := hinj heq
    omega

/-- Negative benchmark witness: a map between neighborhood frames that fails to be a neighborhood
bounded morphism. -/
theorem exists_nontrivial_not_isNhdBoundedMorphism :
    ∃ (W₁ W₂ : Type) (_ : Nontrivial W₁) (_ : Nontrivial W₂)
      (τ₁ : Unit → W₁ → Filter W₁) (τ₂ : Unit → W₂ → Filter W₂) (f : W₁ → W₂),
      ¬ IsNhdBoundedMorphism τ₁ τ₂ f := by
  let τ₁ : Unit → ℕ → Filter ℕ := fun _ _ ↦ ⊤
  let τ₂ : Unit → Bool → Filter Bool := fun _ _ ↦ ⊥
  refine ⟨ℕ, Bool, inferInstance, inferInstance, τ₁, τ₂, (fun _ ↦ true), fun hf ↦ ?_⟩
  obtain ⟨U, hU, hsub⟩ := hf.back () 0 ∅ Filter.mem_bot
  have huniv : U = Set.univ := Filter.mem_top.mp hU
  have hmem : true ∈ (fun _ : ℕ ↦ true) '' U := ⟨0, huniv ▸ Set.mem_univ 0, rfl⟩
  exact hsub hmem

end NonVacuity

end MultiModal
