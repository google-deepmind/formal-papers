module

public import PaperLib.Logic.Modal.Defs
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Digraph.Basic

/-!
# Frame Validity, Modal Correspondence, Generated Subframes, and Filtrations

Model validity, frame validity, normal modal principles, classical first-order modal frame
correspondence ($\mathrm{T}$, $4$, $\mathrm{B}$, $\mathrm{D}$, $5$), generated subframes, subformula
filtrations, and the finite model property of minimal normal modal logic over arbitrary $K$.

## Main declarations

- `ModalFormula.imp`, `ModalFormula.ValidInModel`, `ModalFormula.ValidOnFrame`,
  `Digraph.ValidInModel`, `Digraph.ValidOnFrame`, `SetRel.IsSerial`, `SetRel.IsEuclidean`,
  `SetRel.IsFrameBoundedMorphism`, `Digraph.IsFrameBoundedMorphism`.
- `SetRel.isRefl_iff_validOnFrame_axiomT_var`, `SetRel.isTrans_iff_validOnFrame_axiomFour_var`,
  `SetRel.isSymm_iff_validOnFrame_axiomB_var`, `SetRel.isSerial_iff_validOnFrame_axiomD_var`,
  `SetRel.isSerial_iff_validOnFrame_dia_top`, `SetRel.isEuclidean_iff_validOnFrame_axiomFive_var`.
- `SetRel.IsUpwardClosed`, `SetRel.induce`, `SetRel.restrictVal`, `SetRel.generatedSubcarrier`,
  `SetRel.isLeast_generatedSubcarrier`, `ModalFormula.IsSubformulaClosed`,
  `ModalFormula.subformulaList`, `SetRel.FiltrationQuotient`, `SetRel.IsFiltration`,
  `SetRel.minFiltration`, `SetRel.maxFiltration`, `SetRel.IsFiltration.satisfies_iff`,
  `SetRel.card_filtrationQuotient_le`, `ModalFormula.exists_finite_model_of_satisfies`,
  `ModalFormula.validOnAllFrames_iff_validOnFiniteFrames`.

## References

* Patrick Blackburn, Maarten de Rijke, and Yde Venema (2001), Modal Logic, Cambridge University
  Press (standard textbook for frame correspondence, bounded morphisms, generated subframes, and
  filtrations.
* Alexander Chagrov and Michael Zakharyaschev (1997), Modal Logic, Oxford University Press
  (standard textbook for Kripke correspondence and the finite model property via filtrations.
* E. J. Lemmon and Dana Scott (1977), An Introduction to Modal Logic, Blackwell (classical
  source for normal modal logic correspondence and filtrations.
* Saul A. Kripke (1963), Semantical Analysis of Modal Logic I: Normal Modal Propositional
  Calculi, Zeitschrift für mathematische Logik und Grundlagen der Mathematik 9(5–6):67–96
  (foundational reference for Kripke frame validity.
* Filip D. Jevtić, Slobodan Vujošević, *Logic of the Ontological Argument*, arXiv:2205.10632
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

section FrameValidityAndNormalPrinciples
universe u w w₁ w₂ w₃
namespace ModalFormula
variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Derived material implication $\varphi \to \psi := (\neg \varphi) \lor \psi$. -/
def imp (φ ψ : ModalFormula K) : ModalFormula K := φ.neg.or ψ

/-- Definitional expansion of `ModalFormula.imp`. -/
lemma imp_def (φ ψ : ModalFormula K) : φ.imp ψ = φ.neg.or ψ := rfl

/-- Satisfaction clause for material implication. -/
@[simp, grind =] theorem satisfies_imp {R : SetRel W W} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    (φ.imp ψ).Satisfies R V w ↔ (φ.Satisfies R V w → ψ.Satisfies R V w) := by
  classical simp [imp_def, imp_iff_not_or]

/-- Modal depth of a material implication $\varphi \to \psi$ equals
$\max(\mathrm{md}(\varphi), \mathrm{md}(\psi))$. -/
@[simp, grind =] theorem modalDepth_imp (φ ψ : ModalFormula K) :
    (φ.imp ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl

/-- Model validity $(R, V) \models \varphi$: $\varphi$ holds at every world $w \in W$. -/
def ValidInModel (R : SetRel W W) (V : K → Set W) (φ : ModalFormula K) : Prop :=
  ∀ w : W, φ.Satisfies R V w

/-- Definitional expansion of `ModalFormula.ValidInModel`. -/
lemma validInModel_def (R : SetRel W W) (V : K → Set W) (φ : ModalFormula K) :
    φ.ValidInModel R V = ∀ w : W, φ.Satisfies R V w := rfl

/-- Unfolding characterization of `ModalFormula.ValidInModel`. -/
@[simp, grind =] theorem validInModel_iff {R : SetRel W W} {V : K → Set W} {φ : ModalFormula K} :
    φ.ValidInModel R V ↔ ∀ w : W, φ.Satisfies R V w := Iff.rfl

/-- Model validity holds iff $\llbracket \varphi \rrbracket_{R, V} = W$. -/
theorem validInModel_iff_truthSet_eq_univ {R : SetRel W W} {V : K → Set W} {φ : ModalFormula K} :
    φ.ValidInModel R V ↔ φ.truthSet R V = Set.univ := by
  simp [Set.eq_univ_iff_forall, satisfies_iff]

/-- Frame validity $R \models \varphi$: $\varphi$ holds in $(W, R, V)$ for all valuations $V$. -/
def ValidOnFrame (R : SetRel W W) (φ : ModalFormula K) : Prop := ∀ V : K → Set W, φ.ValidInModel R V

/-- Definitional expansion of `ModalFormula.ValidOnFrame`. -/
lemma validOnFrame_def (R : SetRel W W) (φ : ModalFormula K) :
    φ.ValidOnFrame R = ∀ V : K → Set W, φ.ValidInModel R V := rfl

/-- Unfolding characterization of `ModalFormula.ValidOnFrame`. -/
@[simp, grind =] theorem validOnFrame_iff {R : SetRel W W} {φ : ModalFormula K} :
    φ.ValidOnFrame R ↔ ∀ (V : K → Set W) (w : W), φ.Satisfies R V w := Iff.rfl

/-- Normal distribution axiom $\Box(\varphi \to \psi) \to (\Box\varphi \to \Box\psi)$ is valid on
every frame $(W, R)$. -/
theorem validOnFrame_box_imp_dist (R : SetRel W W) (φ ψ : ModalFormula K) :
    ((φ.imp ψ).box.imp (φ.box.imp ψ.box)).ValidOnFrame R := by
  intro V w; simp only [satisfies_imp, satisfies_box]; exact fun hfg hf v hwv ↦ hfg v hwv (hf v hwv)

/-- Modus ponens for model validity. -/
theorem ValidInModel.mp {R : SetRel W W} {V : K → Set W} {φ ψ : ModalFormula K}
    (himp : (φ.imp ψ).ValidInModel R V) (hφ : φ.ValidInModel R V) : ψ.ValidInModel R V :=
  fun w ↦ satisfies_imp.mp (himp w) (hφ w)

/-- Modus ponens for frame validity. -/
theorem ValidOnFrame.mp {R : SetRel W W} {φ ψ : ModalFormula K}
    (himp : (φ.imp ψ).ValidOnFrame R) (hφ : φ.ValidOnFrame R) : ψ.ValidOnFrame R :=
  fun V ↦ ValidInModel.mp (himp V) (hφ V)

/-- Model necessitation: $(R, V) \models \varphi \implies (R, V) \models \Box\varphi$. -/
theorem ValidInModel.box {R : SetRel W W} {V : K → Set W} {φ : ModalFormula K}
    (hφ : φ.ValidInModel R V) : φ.box.ValidInModel R V := fun _ v _ ↦ hφ v

/-- Necessitation for frame validity: $R \models \varphi \implies R \models \Box\varphi$. -/
theorem ValidOnFrame.box {R : SetRel W W} {φ : ModalFormula K}
    (hφ : φ.ValidOnFrame R) : φ.box.ValidOnFrame R := fun V ↦ (hφ V).box

/-- Frame validity on $R_1 \sqcup R_2$ holds iff it holds on both $R_1$ and $R_2$. -/
@[grind =] theorem validOnFrame_disjUnion_iff {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {φ : ModalFormula K} :
    φ.ValidOnFrame (R₁.disjUnion R₂) ↔ φ.ValidOnFrame R₁ ∧ φ.ValidOnFrame R₂ := by
  refine ⟨fun h ↦ ⟨fun V₁ w₁ ↦ ?_, fun V₂ w₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ V z ↦ ?_⟩
  · exact (satisfies_disjUnion_inl R₁ V₁ R₂ (fun _ ↦ ∅) w₁ φ).mp
      (h (SetRel.disjUnionVal V₁ (fun _ ↦ ∅)) (Sum.inl w₁))
  · exact (satisfies_disjUnion_inr R₁ (fun _ ↦ ∅) R₂ V₂ w₂ φ).mp
      (h (SetRel.disjUnionVal (fun _ ↦ ∅) V₂) (Sum.inr w₂))
  · let V₁ : K → Set W₁ := fun k ↦ Sum.inl ⁻¹' V k
    let V₂ : K → Set W₂ := fun k ↦ Sum.inr ⁻¹' V k
    have hV : SetRel.disjUnionVal V₁ V₂ = V := by
      funext k; ext (x | y); exacts [SetRel.inl_mem_disjUnionVal, SetRel.inr_mem_disjUnionVal]
    cases z with
    | inl w₁ => exact hV ▸ (satisfies_disjUnion_inl R₁ V₁ R₂ V₂ w₁ φ).mpr (h₁ V₁ w₁)
    | inr w₂ => exact hV ▸ (satisfies_disjUnion_inr R₁ V₁ R₂ V₂ w₂ φ).mpr (h₂ V₂ w₂)

/-- Non-vacuity witness for `ModalFormula.ValidOnFrame` on $\mathbb{Z}$. -/
theorem exists_nontrivial_validOnFrame :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (_ : R.Nonempty) (φ : ModalFormula ℕ)
      (_ : 0 < φ.modalDepth), φ.ValidOnFrame R :=
  ⟨ℤ, inferInstance, {p : ℤ × ℤ | p.2 = p.1 + 1}, ⟨(0, 1), rfl⟩,
    ((var 0).imp (var 1)).box.imp ((var 0).box.imp (var 1).box), by simp,
    validOnFrame_box_imp_dist _ (var 0) (var 1)⟩

/-- Non-tautology witness for `ModalFormula.ValidOnFrame` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_validOnFrame :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (_ : R.Nonempty) (φ : ModalFormula ℕ),
      ¬ φ.ValidOnFrame R := by
  let R : SetRel ℤ ℤ := {p : ℤ × ℤ | p.2 = p.1 + 1}
  let V : ℕ → Set ℤ := fun _ ↦ {z : ℤ | 0 < z}
  refine ⟨ℤ, inferInstance, R, ⟨(0, 1), rfl⟩, (var 0).box.imp (var 0), fun h ↦ ?_⟩
  have h0 := satisfies_var.mp (satisfies_imp.mp (h V 0) (satisfies_box.mpr fun v hv ↦ by
    rw [satisfies_var]; simp only [R, V, Set.mem_ofPred_eq] at hv ⊢; omega))
  simp only [V, Set.mem_ofPred_eq] at h0; omega

end ModalFormula
namespace Digraph
variable {K : Type u} {W : Type w}

/-- Model validity $(G, V) \models \varphi$ on a directed graph `G : Digraph W`. -/
def ValidInModel (G : Digraph W) (V : K → Set W) (φ : ModalFormula K) : Prop :=
  φ.ValidInModel G.toSetRel V

/-- Definitional expansion of `Digraph.ValidInModel` via `Digraph.toSetRel`. -/
lemma validInModel_def (G : Digraph W) (V : K → Set W) (φ : ModalFormula K) :
    G.ValidInModel V φ = φ.ValidInModel G.toSetRel V := rfl

/-- Unfolding characterization of `Digraph.ValidInModel` via `Digraph.toSetRel`. -/
@[simp, grind =] theorem validInModel_iff {G : Digraph W} {V : K → Set W} {φ : ModalFormula K} :
    G.ValidInModel V φ ↔ φ.ValidInModel G.toSetRel V := Iff.rfl

/-- Frame validity $G \models \varphi$ on a directed graph `G : Digraph W`. -/
def ValidOnFrame (G : Digraph W) (φ : ModalFormula K) : Prop := φ.ValidOnFrame G.toSetRel

/-- Definitional expansion of `Digraph.ValidOnFrame` via `Digraph.toSetRel`. -/
lemma validOnFrame_def (G : Digraph W) (φ : ModalFormula K) :
    G.ValidOnFrame φ = φ.ValidOnFrame G.toSetRel := rfl

/-- Unfolding characterization of `Digraph.ValidOnFrame` via `Digraph.toSetRel`. -/
@[simp, grind =] theorem validOnFrame_iff {G : Digraph W} {φ : ModalFormula K} :
    G.ValidOnFrame φ ↔ φ.ValidOnFrame G.toSetRel := Iff.rfl

end Digraph
namespace SetRel
variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}

/-- A homogeneous relation `R : SetRel W W` is *serial* if every world has an $R$-successor. -/
def IsSerial (R : SetRel W W) : Prop := ∀ w : W, ∃ v : W, (w, v) ∈ R

/-- Definitional expansion of `SetRel.IsSerial`. -/
lemma isSerial_def (R : SetRel W W) : R.IsSerial = ∀ w : W, ∃ v : W, (w, v) ∈ R := rfl

/-- Unfolding characterization of `SetRel.IsSerial`. -/
@[simp, grind =] theorem isSerial_iff {R : SetRel W W} :
    R.IsSerial ↔ ∀ w : W, ∃ v : W, (w, v) ∈ R := Iff.rfl

/-- Every reflexive homogeneous binary relation is serial. -/
theorem isSerial_of_isRefl (R : SetRel W W) [R.IsRefl] : R.IsSerial := fun w ↦ ⟨w, R.refl w⟩

/-- A homogeneous relation `R : SetRel W W` is *Euclidean* if $(w, v), (w, u) \in R \implies
(v, u) \in R$. -/
def IsEuclidean (R : SetRel W W) : Prop := ∀ ⦃w v u : W⦄, (w, v) ∈ R → (w, u) ∈ R → (v, u) ∈ R

/-- Definitional expansion of `SetRel.IsEuclidean`. -/
lemma isEuclidean_def (R : SetRel W W) :
    R.IsEuclidean = ∀ ⦃w v u : W⦄, (w, v) ∈ R → (w, u) ∈ R → (v, u) ∈ R := rfl

/-- Unfolding characterization of `SetRel.IsEuclidean`. -/
@[simp, grind =] theorem isEuclidean_iff {R : SetRel W W} :
    R.IsEuclidean ↔ ∀ ⦃w v u : W⦄, (w, v) ∈ R → (w, u) ∈ R → (v, u) ∈ R := Iff.rfl

/-- Every symmetric and transitive homogeneous binary relation is Euclidean. -/
theorem isEuclidean_of_isSymm_of_isTrans (R : SetRel W W) [R.IsSymm] [R.IsTrans] :
    R.IsEuclidean := fun _ _ _ hwv hwu ↦ R.trans (R.symm hwv) hwu

/-- A map $f : W_1 \to W_2$ is a *frame bounded morphism* from $(W_1, R_1)$ to $(W_2, R_2)$ if it
satisfies relational forth and back conditions. -/
def IsFrameBoundedMorphism (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂) (f : W₁ → W₂) : Prop :=
  (∀ w v : W₁, (w, v) ∈ R₁ → (f w, f v) ∈ R₂) ∧
    (∀ (w : W₁) (u : W₂), (f w, u) ∈ R₂ → ∃ v : W₁, (w, v) ∈ R₁ ∧ f v = u)

/-- Definitional expansion of `SetRel.IsFrameBoundedMorphism`. -/
lemma isFrameBoundedMorphism_def (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂) (f : W₁ → W₂) :
    R₁.IsFrameBoundedMorphism R₂ f = ((∀ w v : W₁, (w, v) ∈ R₁ → (f w, f v) ∈ R₂) ∧
      (∀ (w : W₁) (u : W₂), (f w, u) ∈ R₂ → ∃ v : W₁, (w, v) ∈ R₁ ∧ f v = u)) := rfl

/-- Unfolding characterization of `SetRel.IsFrameBoundedMorphism`. -/
@[simp, grind =] theorem isFrameBoundedMorphism_iff {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {f : W₁ → W₂} : R₁.IsFrameBoundedMorphism R₂ f ↔ (∀ w v : W₁, (w, v) ∈ R₁ → (f w, f v) ∈ R₂) ∧
      (∀ (w : W₁) (u : W₂), (f w, u) ∈ R₂ → ∃ v : W₁, (w, v) ∈ R₁ ∧ f v = u) := Iff.rfl

/-- Forth condition for a frame bounded morphism: accessibility in $R_1$ maps to accessibility in
$R_2$. -/
lemma IsFrameBoundedMorphism.forth {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {f : W₁ → W₂}
    (hf : R₁.IsFrameBoundedMorphism R₂ f) {w v : W₁} (h : (w, v) ∈ R₁) : (f w, f v) ∈ R₂ :=
  hf.1 w v h

/-- Back condition for a frame bounded morphism: every $R_2$-successor of $f(w)$ lifts to an
$R_1$-successor of $w$. -/
lemma IsFrameBoundedMorphism.back {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {f : W₁ → W₂}
    (hf : R₁.IsFrameBoundedMorphism R₂ f) {w : W₁} {u : W₂} (h : (f w, u) ∈ R₂) :
    ∃ v : W₁, (w, v) ∈ R₁ ∧ f v = u := hf.2 w u h

/-- The identity map on $W$ is a frame bounded morphism. -/
theorem isFrameBoundedMorphism_id (R : SetRel W W) : R.IsFrameBoundedMorphism R id :=
  ⟨fun _ _ h ↦ h, fun _ u h ↦ ⟨u, h, rfl⟩⟩

/-- Frame bounded morphisms are closed under composition. -/
theorem IsFrameBoundedMorphism.comp {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {R₃ : SetRel W₃ W₃}
    {f : W₁ → W₂} {g : W₂ → W₃} (hg : R₂.IsFrameBoundedMorphism R₃ g)
    (hf : R₁.IsFrameBoundedMorphism R₂ f) : R₁.IsFrameBoundedMorphism R₃ (g ∘ f) := by
  refine ⟨fun w v h ↦ hg.forth (hf.forth h), fun w u h ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := hg.back h; obtain ⟨v, hv, rfl⟩ := hf.back hy; exact ⟨v, hv, rfl⟩

/-- Pulling back any valuation $V_2 : K \to \mathcal{P}(W_2)$ along a frame bounded morphism yields
a model bounded morphism from $(W_1, R_1, f^* V_2)$ to $(W_2, R_2, V_2)$. -/
theorem IsFrameBoundedMorphism.isBoundedMorphism_preimage {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {f : W₁ → W₂} (hf : R₁.IsFrameBoundedMorphism R₂ f) (V₂ : K → Set W₂) :
    R₁.IsBoundedMorphism (fun k ↦ f ⁻¹' V₂ k) R₂ V₂ f :=
  SetRel.isBoundedMorphism_iff.mpr ⟨fun _ _ ↦ Iff.rfl, hf.1, hf.2⟩

/-- $f$ is a frame bounded morphism iff it is a bounded morphism for every pullback valuation over
$K$ (even when $K$ is empty). -/
theorem isFrameBoundedMorphism_iff_forall_isBoundedMorphism (K : Type u)
    {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {f : W₁ → W₂} :
    R₁.IsFrameBoundedMorphism R₂ f ↔
      ∀ V₂ : K → Set W₂, R₁.IsBoundedMorphism (fun k ↦ f ⁻¹' V₂ k) R₂ V₂ f :=
  ⟨fun hf V₂ ↦ hf.isBoundedMorphism_preimage V₂,
    fun h ↦ let h0 := SetRel.isBoundedMorphism_iff.mp (h (fun _ ↦ ∅)); ⟨h0.2.1, h0.2.2⟩⟩

/-- Surjective frame bounded morphisms preserve frame validity. -/
theorem IsFrameBoundedMorphism.validOnFrame_of_surjective {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {f : W₁ → W₂} (hf : R₁.IsFrameBoundedMorphism R₂ f) (hsurj : Function.Surjective f)
    {φ : ModalFormula K} (hφ : φ.ValidOnFrame R₁) : φ.ValidOnFrame R₂ := fun V₂ w₂ ↦
  let ⟨w₁, hw₁⟩ := hsurj w₂
  hw₁ ▸ ((hf.isBoundedMorphism_preimage V₂).satisfies_iff w₁ φ).mp (hφ (fun k ↦ f ⁻¹' V₂ k) w₁)

/-- Non-vacuity witness for `SetRel.IsFrameBoundedMorphism` on $\mathbb{Z}$. -/
theorem exists_nontrivial_isFrameBoundedMorphism :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (_ : R.Nonempty) (f : W → W)
      (_ : f ≠ id) (_ : Function.Surjective f), R.IsFrameBoundedMorphism R f := by
  let R : SetRel ℤ ℤ := {p : ℤ × ℤ | p.2 = p.1 + 1}
  refine ⟨ℤ, inferInstance, R, ⟨(0, 1), rfl⟩, (· + 1),
    fun h ↦ by have h0 : (0 : ℤ) + 1 = 0 := congr_fun h 0; omega,
    fun y ↦ ⟨y - 1, Int.sub_add_cancel y 1⟩, ?_⟩
  refine ⟨fun w v h ↦ ?_, fun w u h ↦ ⟨u - 1, ?_, Int.sub_add_cancel u 1⟩⟩ <;>
    · simp only [R, Set.mem_ofPred_eq] at h ⊢; omega

/-- Non-tautology witness for `SetRel.IsFrameBoundedMorphism` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isFrameBoundedMorphism :
    ∃ (W : Type) (_ : Nontrivial W) (R₁ R₂ : SetRel W W) (f : W → W),
      ¬ R₁.IsFrameBoundedMorphism R₂ f := by
  refine ⟨ℤ, inferInstance, ∅, {(0, 1)}, id, fun h ↦ ?_⟩
  obtain ⟨_, hv, -⟩ := h.back (w := 0) (u := 1) (Set.mem_singleton _); exact hv

end SetRel
namespace Digraph
variable {K : Type u} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Frame bounded morphism between directed graphs (`Digraph`). -/
def IsFrameBoundedMorphism (G₁ : Digraph W₁) (G₂ : Digraph W₂) (f : W₁ → W₂) : Prop :=
  G₁.toSetRel.IsFrameBoundedMorphism G₂.toSetRel f

/-- Definitional expansion of `Digraph.IsFrameBoundedMorphism` via `Digraph.toSetRel`. -/
lemma isFrameBoundedMorphism_def (G₁ : Digraph W₁) (G₂ : Digraph W₂) (f : W₁ → W₂) :
    G₁.IsFrameBoundedMorphism G₂ f = G₁.toSetRel.IsFrameBoundedMorphism G₂.toSetRel f := rfl

/-- Explicit characterization of `Digraph.IsFrameBoundedMorphism` in terms of `Digraph.Adj`. -/
@[simp, grind =] theorem isFrameBoundedMorphism_iff {G₁ : Digraph W₁} {G₂ : Digraph W₂}
    {f : W₁ → W₂} : G₁.IsFrameBoundedMorphism G₂ f ↔
      (∀ w v : W₁, G₁.Adj w v → G₂.Adj (f w) (f v)) ∧
        (∀ (w : W₁) (u : W₂), G₂.Adj (f w) u → ∃ v : W₁, G₁.Adj w v ∧ f v = u) := Iff.rfl

/-- Surjective frame bounded morphisms between directed graphs preserve `Digraph.ValidOnFrame`. -/
theorem IsFrameBoundedMorphism.validOnFrame_of_surjective {G₁ : Digraph W₁} {G₂ : Digraph W₂}
    {f : W₁ → W₂} (hf : G₁.IsFrameBoundedMorphism G₂ f) (hsurj : Function.Surjective f)
    {φ : ModalFormula K} (hφ : G₁.ValidOnFrame φ) : G₂.ValidOnFrame φ :=
  SetRel.IsFrameBoundedMorphism.validOnFrame_of_surjective hf hsurj hφ

/-- Non-vacuity witness for `Digraph.IsFrameBoundedMorphism` on an infinite nontrivial vertex
carrier with a non-identity surjective morphism and nonempty edge relation. -/
theorem exists_nontrivial_isFrameBoundedMorphism :
    ∃ (W : Type) (_ : Nontrivial W) (G : Digraph W) (_ : ∃ u v, G.Adj u v) (f : W → W)
      (_ : f ≠ id) (_ : Function.Surjective f), G.IsFrameBoundedMorphism G f := by
  obtain ⟨W, hnt, R, ⟨⟨u, v⟩, huv⟩, f, hne, hsurj, hf⟩ :=
    SetRel.exists_nontrivial_isFrameBoundedMorphism
  exact ⟨W, hnt, ofSetRel R, ⟨u, v, huv⟩, f, hne, hsurj, hf⟩

/-- Non-tautology witness for `Digraph.IsFrameBoundedMorphism` on a nontrivial vertex carrier. -/
theorem exists_nontrivial_not_isFrameBoundedMorphism :
    ∃ (W : Type) (_ : Nontrivial W) (G₁ G₂ : Digraph W) (f : W → W),
      ¬ G₁.IsFrameBoundedMorphism G₂ f := by
  obtain ⟨W, hnt, R₁, R₂, f, hnot⟩ := SetRel.exists_nontrivial_not_isFrameBoundedMorphism
  exact ⟨W, hnt, ofSetRel R₁, ofSetRel R₂, f, hnot⟩

end Digraph
end FrameValidityAndNormalPrinciples

section ModalFrameCorrespondence
universe u w
namespace ModalFormula
variable {K : Type u} {W : Type w}

/-- Soundness of axiom $\mathrm{T}$ ($\Box\varphi \to \varphi$) on any reflexive frame $(W, R)$. -/
theorem validOnFrame_axiomT_of_isRefl (R : SetRel W W) [R.IsRefl] (φ : ModalFormula K) :
    (φ.box.imp φ).ValidOnFrame R :=
  fun _ w ↦ satisfies_imp.mpr fun hbox ↦ satisfies_box.mp hbox w (R.refl w)

/-- Soundness of axiom $4$ ($\Box\varphi \to \Box\Box\varphi$) on any transitive frame $(W, R)$. -/
theorem validOnFrame_axiomFour_of_isTrans (R : SetRel W W) [R.IsTrans] (φ : ModalFormula K) :
    (φ.box.imp φ.box.box).ValidOnFrame R :=
  fun _ _ ↦ satisfies_imp.mpr fun hbox ↦ satisfies_box.mpr fun _ hwv ↦ satisfies_box.mpr
    fun u hvu ↦ satisfies_box.mp hbox u (R.trans hwv hvu)

/-- Soundness of axiom $\mathrm{B}$ ($\varphi \to \Box\Diamond\varphi$) on any symmetric frame. -/
theorem validOnFrame_axiomB_of_isSymm (R : SetRel W W) [R.IsSymm] (φ : ModalFormula K) :
    (φ.imp φ.dia.box).ValidOnFrame R :=
  fun _ w ↦ satisfies_imp.mpr fun hφ ↦ satisfies_box.mpr
    fun _ hwv ↦ satisfies_dia.mpr ⟨w, R.symm hwv, hφ⟩

/-- Soundness of axiom $\mathrm{D}$ ($\Box\varphi \to \Diamond\varphi$) on any serial frame. -/
theorem validOnFrame_axiomD_of_isSerial {R : SetRel W W} (hR : R.IsSerial) (φ : ModalFormula K) :
    (φ.box.imp φ.dia).ValidOnFrame R :=
  fun _ w ↦ satisfies_imp.mpr fun hbox ↦
    let ⟨v, hwv⟩ := hR w; satisfies_dia.mpr ⟨v, hwv, satisfies_box.mp hbox v hwv⟩

/-- Soundness of $\Diamond\top$ on any serial frame $(W, R)$. -/
theorem validOnFrame_dia_top_of_isSerial {R : SetRel W W} (hR : R.IsSerial) :
    (ModalFormula.top : ModalFormula K).dia.ValidOnFrame R :=
  fun V w ↦ let ⟨v, hwv⟩ := hR w; satisfies_dia.mpr ⟨v, hwv, satisfies_top R V v⟩

/-- Soundness of axiom $5$ ($\Diamond\varphi \to \Box\Diamond\varphi$) on any Euclidean frame. -/
theorem validOnFrame_axiomFive_of_isEuclidean {R : SetRel W W} (hR : R.IsEuclidean)
    (φ : ModalFormula K) : (φ.dia.imp φ.dia.box).ValidOnFrame R :=
  fun _ _ ↦ satisfies_imp.mpr fun hdia ↦ let ⟨u, hwu, hφ⟩ := satisfies_dia.mp hdia
    satisfies_box.mpr fun _ hwv ↦ satisfies_dia.mpr ⟨u, hR hwv hwu, hφ⟩

end ModalFormula
namespace SetRel
variable {K : Type u} {W : Type w}

/-- Sharp correspondence for axiom $\mathrm{T}$ at $k \in K$: $R$ is reflexive iff
$R \models \Box p_k \to p_k$. -/
theorem isRefl_iff_validOnFrame_axiomT_var {R : SetRel W W} (k : K) :
    R.IsRefl ↔ ((ModalFormula.var k).box.imp (ModalFormula.var k)).ValidOnFrame R := by
  refine ⟨fun hR ↦ @ModalFormula.validOnFrame_axiomT_of_isRefl K W R hR (ModalFormula.var k),
    fun h ↦ ⟨fun w ↦ ?_⟩⟩
  have hw := h (fun _ ↦ R.succ w) w
  simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_box, ModalFormula.satisfies_var,
    mem_succ_iff] at hw
  exact hw fun _ hv ↦ hv

/-- Universal schematic correspondence for axiom $\mathrm{T}$ when $K$ is inhabited by $k$. -/
theorem isRefl_iff_forall_validOnFrame_axiomT {R : SetRel W W} (k : K) :
    R.IsRefl ↔ ∀ φ : ModalFormula K, (φ.box.imp φ).ValidOnFrame R :=
  ⟨fun hR φ ↦ @ModalFormula.validOnFrame_axiomT_of_isRefl K W R hR φ,
    fun h ↦ (isRefl_iff_validOnFrame_axiomT_var k).mpr (h (ModalFormula.var k))⟩

/-- Sharp correspondence for axiom $4$ at $k \in K$: $R$ is transitive iff
$R \models \Box p_k \to \Box\Box p_k$. -/
theorem isTrans_iff_validOnFrame_axiomFour_var {R : SetRel W W} (k : K) :
    R.IsTrans ↔ ((ModalFormula.var k).box.imp (ModalFormula.var k).box.box).ValidOnFrame R := by
  refine ⟨fun hR ↦ @ModalFormula.validOnFrame_axiomFour_of_isTrans K W R hR (ModalFormula.var k),
    fun h ↦ ⟨fun w v u hwv hvu ↦ ?_⟩⟩
  have hw := h (fun _ ↦ R.succ w) w
  simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_box, ModalFormula.satisfies_var,
    mem_succ_iff] at hw
  exact hw (fun _ hz ↦ hz) v hwv u hvu

/-- Universal schematic correspondence for axiom $4$ when $K$ is inhabited by $k$. -/
theorem isTrans_iff_forall_validOnFrame_axiomFour {R : SetRel W W} (k : K) :
    R.IsTrans ↔ ∀ φ : ModalFormula K, (φ.box.imp φ.box.box).ValidOnFrame R :=
  ⟨fun hR φ ↦ @ModalFormula.validOnFrame_axiomFour_of_isTrans K W R hR φ,
    fun h ↦ (isTrans_iff_validOnFrame_axiomFour_var k).mpr (h (ModalFormula.var k))⟩

/-- Sharp correspondence for axiom $\mathrm{B}$ at $k \in K$: $R$ is symmetric iff
$R \models p_k \to \Box\Diamond p_k$. -/
theorem isSymm_iff_validOnFrame_axiomB_var {R : SetRel W W} (k : K) :
    R.IsSymm ↔ ((ModalFormula.var k).imp (ModalFormula.var k).dia.box).ValidOnFrame R := by
  refine ⟨fun hR ↦ @ModalFormula.validOnFrame_axiomB_of_isSymm K W R hR (ModalFormula.var k),
    fun h ↦ ⟨fun w v hwv ↦ ?_⟩⟩
  have hbox := ModalFormula.satisfies_box.mp
    (ModalFormula.satisfies_imp.mp (h (fun _ ↦ {w}) w) (ModalFormula.satisfies_var.mpr rfl))
  obtain ⟨z, hvz, hz⟩ := ModalFormula.satisfies_dia.mp (hbox v hwv)
  rw [ModalFormula.satisfies_var, Set.mem_singleton_iff] at hz; exact hz ▸ hvz

/-- Universal schematic correspondence for axiom $\mathrm{B}$ when $K$ is inhabited by $k$. -/
theorem isSymm_iff_forall_validOnFrame_axiomB {R : SetRel W W} (k : K) :
    R.IsSymm ↔ ∀ φ : ModalFormula K, (φ.imp φ.dia.box).ValidOnFrame R :=
  ⟨fun hR φ ↦ @ModalFormula.validOnFrame_axiomB_of_isSymm K W R hR φ,
    fun h ↦ (isSymm_iff_validOnFrame_axiomB_var k).mpr (h (ModalFormula.var k))⟩

/-- Sharp correspondence for axiom $\mathrm{D}$ at $k \in K$: $R$ is serial iff
$R \models \Box p_k \to \Diamond p_k$. -/
theorem isSerial_iff_validOnFrame_axiomD_var {R : SetRel W W} (k : K) :
    R.IsSerial ↔ ((ModalFormula.var k).box.imp (ModalFormula.var k).dia).ValidOnFrame R := by
  refine ⟨fun hR ↦ ModalFormula.validOnFrame_axiomD_of_isSerial hR (ModalFormula.var k),
    fun h w ↦ ?_⟩
  have hw := h (fun _ ↦ Set.univ) w
  rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_box, ModalFormula.satisfies_dia] at hw
  obtain ⟨v, hwv, -⟩ := hw fun _ _ ↦ Set.mem_univ _; exact ⟨v, hwv⟩

/-- Variable-free correspondence for seriality over any (possibly empty) $K$: $R$ is serial iff
$R \models \Diamond\top$. -/
theorem isSerial_iff_validOnFrame_dia_top (K : Type u) {R : SetRel W W} :
    R.IsSerial ↔ (ModalFormula.top : ModalFormula K).dia.ValidOnFrame R :=
  ⟨fun hR ↦ ModalFormula.validOnFrame_dia_top_of_isSerial hR, fun h w ↦ by
    simpa only [ModalFormula.satisfies_dia, ModalFormula.satisfies_top, and_true] using
      h (fun _ ↦ ∅) w⟩

/-- Universal schematic correspondence for axiom $\mathrm{D}$ over any (possibly empty) $K$. -/
theorem isSerial_iff_forall_validOnFrame_axiomD (K : Type u) {R : SetRel W W} :
    R.IsSerial ↔ ∀ φ : ModalFormula K, (φ.box.imp φ.dia).ValidOnFrame R := by
  refine ⟨fun hR φ ↦ ModalFormula.validOnFrame_axiomD_of_isSerial hR φ, fun h ↦ ?_⟩
  rw [isSerial_iff_validOnFrame_dia_top K]; intro V w
  have hw := h ModalFormula.top V w
  rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_box] at hw
  exact hw fun _ _ ↦ ModalFormula.satisfies_top R V _

/-- Sharp correspondence for axiom $5$ at $k \in K$: $R$ is Euclidean iff
$R \models \Diamond p_k \to \Box\Diamond p_k$. -/
theorem isEuclidean_iff_validOnFrame_axiomFive_var {R : SetRel W W} (k : K) :
    R.IsEuclidean ↔ ((ModalFormula.var k).dia.imp (ModalFormula.var k).dia.box).ValidOnFrame R := by
  refine ⟨fun hR ↦ ModalFormula.validOnFrame_axiomFive_of_isEuclidean hR (ModalFormula.var k),
    fun h w v u hwv hwu ↦ ?_⟩
  have hbox := ModalFormula.satisfies_box.mp (ModalFormula.satisfies_imp.mp (h (fun _ ↦ {u}) w)
    (ModalFormula.satisfies_dia.mpr ⟨u, hwu, ModalFormula.satisfies_var.mpr rfl⟩))
  obtain ⟨z, hvz, hz⟩ := ModalFormula.satisfies_dia.mp (hbox v hwv)
  rw [ModalFormula.satisfies_var, Set.mem_singleton_iff] at hz; exact hz ▸ hvz

/-- Universal schematic correspondence for axiom $5$ when $K$ is inhabited by $k$. -/
theorem isEuclidean_iff_forall_validOnFrame_axiomFive {R : SetRel W W} (k : K) :
    R.IsEuclidean ↔ ∀ φ : ModalFormula K, (φ.dia.imp φ.dia.box).ValidOnFrame R :=
  ⟨fun hR φ ↦ ModalFormula.validOnFrame_axiomFive_of_isEuclidean hR φ,
    fun h ↦ (isEuclidean_iff_validOnFrame_axiomFive_var k).mpr (h (ModalFormula.var k))⟩

/-- Non-vacuity witness for `SetRel.IsSerial` on $\mathbb{Z}$ (irreflexive yet serial). -/
theorem exists_nontrivial_isSerial :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (_ : ¬ R.IsRefl), R.IsSerial := by
  refine ⟨ℤ, inferInstance, {p : ℤ × ℤ | p.2 = p.1 + 1}, fun hR ↦ ?_, fun z ↦ ⟨z + 1, rfl⟩⟩
  have h0 := hR.refl 0; simp only [Set.mem_ofPred_eq] at h0; omega

/-- Non-tautology witness for `SetRel.IsSerial` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isSerial :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (_ : R.Nonempty), ¬ R.IsSerial := by
  refine ⟨ℤ, inferInstance, {(0, 1)}, ⟨(0, 1), Set.mem_singleton _⟩, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := h 1; simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hv; omega

/-- Non-vacuity witness for `SetRel.IsEuclidean` on $\mathbb{Z}$ (non-symmetric yet Euclidean). -/
theorem exists_nontrivial_isEuclidean :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (_ : ¬ R.IsSymm), R.IsEuclidean := by
  refine ⟨ℤ, inferInstance, {p : ℤ × ℤ | p.2 = 0}, fun hR ↦ ?_, fun _ _ _ _ h ↦ h⟩
  have h01 := hR.symm 1 0 rfl; simp only [Set.mem_ofPred_eq] at h01; omega

/-- Non-tautology witness for `SetRel.IsEuclidean` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isEuclidean :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (_ : R.Nonempty), ¬ R.IsEuclidean := by
  refine ⟨ℤ, inferInstance, {(0, 1), (0, 2)}, ⟨(0, 1), Or.inl rfl⟩, fun h ↦ ?_⟩
  have h12 := h (Or.inl rfl) (Or.inr rfl)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h12; omega

end SetRel
end ModalFrameCorrespondence

section GeneratedSubframesAndFiltrations
universe u w
namespace SetRel
variable {K : Type u} {W : Type w}

/-- A subset $U \subseteq W$ is *$R$-upward closed* if $(w, v) \in R$ and $w \in U$ imply $v \in U$.
-/
def IsUpwardClosed (R : SetRel W W) (U : Set W) : Prop := ∀ ⦃w v : W⦄, w ∈ U → (w, v) ∈ R → v ∈ U

/-- Definitional expansion of `SetRel.IsUpwardClosed`. -/
lemma isUpwardClosed_def (R : SetRel W W) (U : Set W) :
    R.IsUpwardClosed U = ∀ ⦃w v : W⦄, w ∈ U → (w, v) ∈ R → v ∈ U := rfl

/-- Unfolding characterization of `SetRel.IsUpwardClosed`. -/
@[simp, grind =] theorem isUpwardClosed_iff {R : SetRel W W} {U : Set W} :
    R.IsUpwardClosed U ↔ ∀ ⦃w v : W⦄, w ∈ U → (w, v) ∈ R → v ∈ U := Iff.rfl

/-- Homogeneous binary relation $R \upharpoonright U$ induced on a subset $U \subseteq W$. -/
def induce (R : SetRel W W) (U : Set W) : SetRel U U := {p : U × U | (p.1.val, p.2.val) ∈ R}

/-- Definitional expansion of `SetRel.induce`. -/
lemma induce_def (R : SetRel W W) (U : Set W) :
    R.induce U = {p : U × U | (p.1.val, p.2.val) ∈ R} := rfl

/-- Two elements $u, v \in U$ are related in `R.induce U` iff `(u.1, v.1) ∈ R`. -/
@[simp, grind =] theorem mem_induce_iff {R : SetRel W W} {U : Set W} {u v : U} :
    (u, v) ∈ R.induce U ↔ (u.val, v.val) ∈ R := Iff.rfl

/-- Atomic valuation $V \upharpoonright U$ restricted to $U \subseteq W$ via subtype coercion. -/
def restrictVal (U : Set W) (V : K → Set W) (k : K) : Set U := Subtype.val ⁻¹' V k

/-- Definitional expansion of `SetRel.restrictVal`. -/
lemma restrictVal_def (U : Set W) (V : K → Set W) (k : K) :
    restrictVal U V k = Subtype.val ⁻¹' V k := rfl

/-- An element $u \in U$ satisfies atom $k$ under `SetRel.restrictVal U V` iff $u \in V(k)$. -/
@[simp, grind =] theorem mem_restrictVal_iff {U : Set W} {V : K → Set W} {k : K} {u : U} :
    u ∈ restrictVal U V k ↔ u.val ∈ V k := Iff.rfl

/-- Subtype inclusion $\iota_U : U \hookrightarrow W$ is a frame bounded morphism when $U$ is
$R$-upward closed. -/
theorem IsUpwardClosed.isFrameBoundedMorphism_subtypeVal {R : SetRel W W} {U : Set W}
    (hU : R.IsUpwardClosed U) : (R.induce U).IsFrameBoundedMorphism R Subtype.val :=
  ⟨fun _ _ h ↦ h, fun u v h ↦ ⟨⟨v, hU u.property h⟩, h, rfl⟩⟩

/-- Subtype inclusion $\iota_U : U \hookrightarrow W$ is a bounded morphism when $U$ is $R$-upward
closed. -/
theorem IsUpwardClosed.isBoundedMorphism_subtypeVal {R : SetRel W W} {U : Set W}
    (hU : R.IsUpwardClosed U) (V : K → Set W) :
    (R.induce U).IsBoundedMorphism (restrictVal U V) R V Subtype.val :=
  hU.isFrameBoundedMorphism_subtypeVal.isBoundedMorphism_preimage V

/-- Satisfaction invariance for $R$-upward closed subframes. -/
theorem IsUpwardClosed.satisfies_induce_iff {R : SetRel W W} {U : Set W}
    (hU : R.IsUpwardClosed U) (V : K → Set W) (u : U) (φ : ModalFormula K) :
    φ.Satisfies (R.induce U) (restrictVal U V) u ↔ φ.Satisfies R V u.val :=
  (hU.isBoundedMorphism_subtypeVal V).satisfies_iff u φ

/-- Frame validity is preserved under passing to any $R$-upward closed induced subframe. -/
theorem IsUpwardClosed.validOnFrame_induce {R : SetRel W W} {U : Set W}
    (hU : R.IsUpwardClosed U) {φ : ModalFormula K} (hφ : φ.ValidOnFrame R) :
    φ.ValidOnFrame (R.induce U) := by
  intro V_U u
  let V₁ : K → Set W := fun k ↦ Subtype.val '' V_U k
  have hres : restrictVal U V₁ = V_U := by funext k; ext x; simp [V₁]
  exact hres ▸ (hU.satisfies_induce_iff V₁ u φ).mpr (hφ V₁ u.val)

/-- Carrier $R^*(X) = \{v \in W \mid \exists w \in X,\, (w, v) \in R^*\}$ of the subframe generated
by $X \subseteq W$. -/
def generatedSubcarrier (R : SetRel W W) (X : Set W) : Set W :=
  {v : W | ∃ w ∈ X, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ R) w v}

/-- Definitional expansion of `SetRel.generatedSubcarrier`. -/
lemma generatedSubcarrier_def (R : SetRel W W) (X : Set W) : R.generatedSubcarrier X =
      {v : W | ∃ w ∈ X, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ R) w v} := rfl

/-- A world $v$ lies in `R.generatedSubcarrier X` iff it is reachable from some $w \in X$ via
`Relation.ReflTransGen`. -/
@[simp, grind =] theorem mem_generatedSubcarrier_iff {R : SetRel W W} {X : Set W} {v : W} :
    v ∈ R.generatedSubcarrier X ↔
      ∃ w ∈ X, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ R) w v := Iff.rfl

/-- Every subset $X \subseteq W$ is contained in `R.generatedSubcarrier X`. -/
theorem subset_generatedSubcarrier (R : SetRel W W) (X : Set W) : X ⊆ R.generatedSubcarrier X :=
  fun w hw ↦ ⟨w, hw, .refl⟩

/-- `R.generatedSubcarrier X` is $R$-upward closed for every $X \subseteq W$. -/
theorem isUpwardClosed_generatedSubcarrier (R : SetRel W W) (X : Set W) :
    R.IsUpwardClosed (R.generatedSubcarrier X) :=
  fun _ _ ⟨w₀, hw₀, hpath⟩ hstep ↦ ⟨w₀, hw₀, hpath.tail hstep⟩

/-- Minimality of `R.generatedSubcarrier X` among $R$-upward closed supersets of $X$. -/
theorem generatedSubcarrier_minimal {R : SetRel W W} {X U : Set W} (hXU : X ⊆ U)
    (hU : R.IsUpwardClosed U) : R.generatedSubcarrier X ⊆ U := by
  rintro v ⟨w, hw, hpath⟩
  induction hpath with
  | refl => exact hXU hw
  | tail _ hstep ih => exact hU ih hstep

/-- `R.generatedSubcarrier X` is the least $R$-upward closed subset of $W$ containing $X$. -/
theorem isLeast_generatedSubcarrier (R : SetRel W W) (X : Set W) :
    IsLeast {U : Set W | X ⊆ U ∧ R.IsUpwardClosed U} (R.generatedSubcarrier X) :=
  ⟨⟨R.subset_generatedSubcarrier X, R.isUpwardClosed_generatedSubcarrier X⟩,
    fun _ ⟨hXU, hU⟩ ↦ generatedSubcarrier_minimal hXU hU⟩

/-- Non-vacuity witness for `SetRel.IsUpwardClosed` on $\mathbb{Z}$. -/
theorem exists_nontrivial_isUpwardClosed :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (U : Set W) (_ : U.Nonempty)
      (_ : U ≠ Set.univ), R.IsUpwardClosed U := by
  refine ⟨ℤ, inferInstance, {p : ℤ × ℤ | p.2 = p.1 + 1}, {z : ℤ | 0 ≤ z},
    ⟨0, Int.le_refl 0⟩, fun hU ↦ ?_, fun w v hw hv ↦ ?_⟩
  · have hm1 : (-1 : ℤ) ∈ {z : ℤ | 0 ≤ z} := hU ▸ Set.mem_univ (-1)
    simp only [Set.mem_ofPred_eq] at hm1; omega
  · simp only [Set.mem_ofPred_eq] at hw hv ⊢; omega

/-- Non-tautology witness for `SetRel.IsUpwardClosed` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isUpwardClosed :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (U : Set W) (_ : U.Nonempty),
      ¬ R.IsUpwardClosed U := by
  refine ⟨ℤ, inferInstance, {p : ℤ × ℤ | p.2 = p.1 + 1}, {0}, ⟨0, rfl⟩, fun h ↦ ?_⟩
  have h1 : (1 : ℤ) ∈ ({0} : Set ℤ) := h (w := 0) (v := 1) rfl rfl
  simp only [Set.mem_singleton_iff] at h1; omega

end SetRel
namespace Digraph

/-- `Digraph.toSetRel` commutes with vertex-subset induction (`Digraph.induce` vs
`SetRel.induce`). -/
@[simp] theorem toSetRel_induce {W : Type w} (G : Digraph W) (U : Set W) :
    (G.induce U).toSetRel = G.toSetRel.induce U := by ext ⟨u, v⟩; simp

end Digraph
namespace ModalFormula
variable {K : Type u} {W : Type w}

/-- A set $S$ of modal formulas is *subformula-closed* if membership of any compound formula in $S$
implies membership of its immediate subformulas in $S$. -/
def IsSubformulaClosed (S : Set (ModalFormula K)) : Prop :=
  (∀ φ ψ : ModalFormula K, φ.and ψ ∈ S → φ ∈ S ∧ ψ ∈ S) ∧
    (∀ φ ψ : ModalFormula K, φ.or ψ ∈ S → φ ∈ S ∧ ψ ∈ S) ∧
    (∀ φ : ModalFormula K, φ.neg ∈ S → φ ∈ S) ∧
    (∀ φ : ModalFormula K, φ.box ∈ S → φ ∈ S) ∧ (∀ φ : ModalFormula K, φ.dia ∈ S → φ ∈ S)

/-- Definitional expansion of `ModalFormula.IsSubformulaClosed`. -/
lemma isSubformulaClosed_def (S : Set (ModalFormula K)) :
    IsSubformulaClosed S = ((∀ φ ψ : ModalFormula K, φ.and ψ ∈ S → φ ∈ S ∧ ψ ∈ S) ∧
      (∀ φ ψ : ModalFormula K, φ.or ψ ∈ S → φ ∈ S ∧ ψ ∈ S) ∧
      (∀ φ : ModalFormula K, φ.neg ∈ S → φ ∈ S) ∧ (∀ φ : ModalFormula K, φ.box ∈ S → φ ∈ S) ∧
      (∀ φ : ModalFormula K, φ.dia ∈ S → φ ∈ S)) := rfl

/-- Unfolding characterization of `ModalFormula.IsSubformulaClosed`. -/
@[simp, grind =] theorem isSubformulaClosed_iff {S : Set (ModalFormula K)} :
    IsSubformulaClosed S ↔ (∀ φ ψ : ModalFormula K, φ.and ψ ∈ S → φ ∈ S ∧ ψ ∈ S) ∧
      (∀ φ ψ : ModalFormula K, φ.or ψ ∈ S → φ ∈ S ∧ ψ ∈ S) ∧
      (∀ φ : ModalFormula K, φ.neg ∈ S → φ ∈ S) ∧ (∀ φ : ModalFormula K, φ.box ∈ S → φ ∈ S) ∧
      (∀ φ : ModalFormula K, φ.dia ∈ S → φ ∈ S) := Iff.rfl

/-- Left conjunct extraction for a subformula-closed set of modal formulas. -/
lemma IsSubformulaClosed.and_left {S : Set (ModalFormula K)} (hS : IsSubformulaClosed S)
    {φ ψ : ModalFormula K} (h : φ.and ψ ∈ S) : φ ∈ S := (hS.1 φ ψ h).1

/-- Right conjunct extraction for a subformula-closed set of modal formulas. -/
lemma IsSubformulaClosed.and_right {S : Set (ModalFormula K)} (hS : IsSubformulaClosed S)
    {φ ψ : ModalFormula K} (h : φ.and ψ ∈ S) : ψ ∈ S := (hS.1 φ ψ h).2

/-- Left disjunct extraction for a subformula-closed set of modal formulas. -/
lemma IsSubformulaClosed.or_left {S : Set (ModalFormula K)} (hS : IsSubformulaClosed S)
    {φ ψ : ModalFormula K} (h : φ.or ψ ∈ S) : φ ∈ S := (hS.2.1 φ ψ h).1

/-- Right disjunct extraction for a subformula-closed set of modal formulas. -/
lemma IsSubformulaClosed.or_right {S : Set (ModalFormula K)} (hS : IsSubformulaClosed S)
    {φ ψ : ModalFormula K} (h : φ.or ψ ∈ S) : ψ ∈ S := (hS.2.1 φ ψ h).2

/-- Subformula extraction under negation for a subformula-closed set of modal formulas. -/
lemma IsSubformulaClosed.of_neg {S : Set (ModalFormula K)} (hS : IsSubformulaClosed S)
    {φ : ModalFormula K} (h : φ.neg ∈ S) : φ ∈ S := hS.2.2.1 φ h

/-- Subformula extraction under necessity $\Box$ for a subformula-closed set of modal formulas. -/
lemma IsSubformulaClosed.of_box {S : Set (ModalFormula K)} (hS : IsSubformulaClosed S)
    {φ : ModalFormula K} (h : φ.box ∈ S) : φ ∈ S := hS.2.2.2.1 φ h

/-- Subformula extraction under possibility $\Diamond$ for a subformula-closed set of modal
formulas. -/
lemma IsSubformulaClosed.of_dia {S : Set (ModalFormula K)} (hS : IsSubformulaClosed S)
    {φ : ModalFormula K} (h : φ.dia ∈ S) : φ ∈ S := hS.2.2.2.2 φ h

/-- Finite recursive subformula list $\mathrm{subf}(\varphi)$ of a modal formula $\varphi$. -/
@[simp, grind =] def subformulaList : ModalFormula K → List (ModalFormula K)
  | .var k => [.var k] | .top => [.top] | .bot => [.bot]
  | .and φ ψ => (.and φ ψ) :: (φ.subformulaList ++ ψ.subformulaList)
  | .or φ ψ => (.or φ ψ) :: (φ.subformulaList ++ ψ.subformulaList)
  | .neg φ => (.neg φ) :: φ.subformulaList
  | .box φ => (.box φ) :: φ.subformulaList
  | .dia φ => (.dia φ) :: φ.subformulaList

/-- Structural match expansion of `ModalFormula.subformulaList`. -/
lemma subformulaList_def (φ : ModalFormula K) : φ.subformulaList = match φ with
      | .var k => [.var k] | .top => [.top] | .bot => [.bot]
      | .and ψ χ => (.and ψ χ) :: (ψ.subformulaList ++ χ.subformulaList)
      | .or ψ χ => (.or ψ χ) :: (ψ.subformulaList ++ χ.subformulaList)
      | .neg ψ => (.neg ψ) :: ψ.subformulaList | .box ψ => (.box ψ) :: ψ.subformulaList
      | .dia ψ => (.dia ψ) :: ψ.subformulaList := by cases φ <;> rfl

/-- Every modal formula $\varphi$ belongs to `φ.subformulaList`. -/
theorem self_mem_subformulaList (φ : ModalFormula K) : φ ∈ φ.subformulaList := by cases φ <;> simp

private lemma subformulaList_subset_of_mem {φ χ : ModalFormula K}
    (h : χ ∈ φ.subformulaList) : χ.subformulaList ⊆ φ.subformulaList := by
  induction φ with
  | var _ | top | bot => simp only [subformulaList, List.mem_singleton] at h; exact h ▸ .refl _
  | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact .refl _
    · exact (List.mem_append.mp hmem).elim
        (fun h₁ _ hθ ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ h₁ hθ)))
        (fun h₂ _ hθ ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ h₂ hθ)))
  | neg ψ ih | box ψ ih | dia ψ ih =>
    exact (List.mem_cons.mp h).elim (fun e ↦ e ▸ .refl _)
      fun hψ _ hθ ↦ List.mem_cons_of_mem _ (ih hψ hθ)

/-- The set of entries of `φ.subformulaList` is subformula-closed for every $\varphi$. -/
theorem isSubformulaClosed_setOf_mem_subformulaList (φ : ModalFormula K) :
    IsSubformulaClosed {ψ : ModalFormula K | ψ ∈ φ.subformulaList} :=
  ⟨fun ψ₁ ψ₂ h ↦ ⟨subformulaList_subset_of_mem h
      (List.mem_cons_of_mem _ (List.mem_append_left _ ψ₁.self_mem_subformulaList)),
      subformulaList_subset_of_mem h
      (List.mem_cons_of_mem _ (List.mem_append_right _ ψ₂.self_mem_subformulaList))⟩,
    fun ψ₁ ψ₂ h ↦ ⟨subformulaList_subset_of_mem h
      (List.mem_cons_of_mem _ (List.mem_append_left _ ψ₁.self_mem_subformulaList)),
      subformulaList_subset_of_mem h
      (List.mem_cons_of_mem _ (List.mem_append_right _ ψ₂.self_mem_subformulaList))⟩,
    fun ψ h ↦ subformulaList_subset_of_mem h (List.mem_cons_of_mem _ ψ.self_mem_subformulaList),
    fun ψ h ↦ subformulaList_subset_of_mem h (List.mem_cons_of_mem _ ψ.self_mem_subformulaList),
    fun ψ h ↦ subformulaList_subset_of_mem h (List.mem_cons_of_mem _ ψ.self_mem_subformulaList)⟩

/-- The set of entries of `φ.subformulaList` is finite. -/
theorem finite_setOf_mem_subformulaList (φ : ModalFormula K) :
    {ψ : ModalFormula K | ψ ∈ φ.subformulaList}.Finite := φ.subformulaList.finite_toSet

/-- Non-vacuity witness for `ModalFormula.IsSubformulaClosed` over $K = \mathbb{N}$. -/
theorem exists_nontrivial_isSubformulaClosed :
    ∃ (S : Set (ModalFormula ℕ)) (_ : S.Nonempty) (_ : S ≠ Set.univ), IsSubformulaClosed S := by
  let φ : ModalFormula ℕ := (var 0).box
  refine ⟨{ψ | ψ ∈ φ.subformulaList}, ⟨φ, φ.self_mem_subformulaList⟩, fun hS ↦ ?_,
    isSubformulaClosed_setOf_mem_subformulaList φ⟩
  have htop : (top : ModalFormula ℕ) ∈ {ψ | ψ ∈ φ.subformulaList} := hS ▸ Set.mem_univ _
  simp [φ] at htop

/-- Non-tautology witness for `ModalFormula.IsSubformulaClosed` over $K = \mathbb{N}$. -/
theorem exists_nontrivial_not_isSubformulaClosed :
    ∃ (S : Set (ModalFormula ℕ)) (_ : S.Nonempty), ¬ IsSubformulaClosed S := by
  refine ⟨{(var 0).box}, ⟨(var 0).box, rfl⟩, fun hS ↦ ?_⟩
  have h0 : (var 0 : ModalFormula ℕ) ∈ ({(var 0).box} : Set (ModalFormula ℕ)) := hS.of_box rfl
  simp at h0

end ModalFormula
namespace SetRel
variable {K : Type u} {W : Type w}

/-- Equivalence setoid $\sim_S$ on $W$ identifying worlds agreeing on $S$ under $(R, V)$. -/
def filtrationSetoid (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K)) : Setoid W where
  r w v := ∀ φ ∈ S, φ.Satisfies R V w ↔ φ.Satisfies R V v
  iseqv := ⟨fun _ _ _ ↦ Iff.rfl, fun h φ hφ ↦ (h φ hφ).symm,
    fun h₁ h₂ φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ)⟩

/-- Two worlds are related under `SetRel.filtrationSetoid` iff they agree on every formula in $S$.
-/
theorem filtrationSetoid_r_iff {R : SetRel W W} {V : K → Set W} {S : Set (ModalFormula K)}
    {w v : W} :
    (R.filtrationSetoid V S).r w v ↔ ∀ φ ∈ S, φ.Satisfies R V w ↔ φ.Satisfies R V v := Iff.rfl

/-- Quotient world carrier $W / {\sim_S}$ modulo modal agreement on $S$. -/
def FiltrationQuotient (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K)) : Type w :=
  Quotient (R.filtrationSetoid V S)

/-- Canonical quotient projection $\pi_S : W \to W / {\sim_S}$. -/
def filtrationProj (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K)) (w : W) :
    R.FiltrationQuotient V S := Quotient.mk (R.filtrationSetoid V S) w

/-- Definitional expansion of `SetRel.filtrationProj`. -/
lemma filtrationProj_def (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K)) (w : W) :
    R.filtrationProj V S w = Quotient.mk (R.filtrationSetoid V S) w := rfl

/-- Two worlds have equal images under `SetRel.filtrationProj` iff they agree on every formula in
$S$. -/
@[simp, grind =] theorem filtrationProj_eq_iff {R : SetRel W W} {V : K → Set W}
    {S : Set (ModalFormula K)} {w v : W} :
    R.filtrationProj V S w = R.filtrationProj V S v ↔
      ∀ φ ∈ S, φ.Satisfies R V w ↔ φ.Satisfies R V v := Quotient.eq

/-- The canonical quotient projection `SetRel.filtrationProj` is surjective. -/
theorem filtrationProj_surjective (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K)) :
    Function.Surjective (R.filtrationProj V S) := Quotient.mk_surjective

/-- Quotient atomic valuation $V_S : K \to \mathcal{P}(W / {\sim_S})$. -/
def filtrationVal (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K)) (k : K) :
    Set (R.FiltrationQuotient V S) := {q | ∃ w ∈ V k, R.filtrationProj V S w = q}

/-- Definitional expansion of `SetRel.filtrationVal`. -/
lemma filtrationVal_def (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K)) (k : K) :
    R.filtrationVal V S k = {q | ∃ w ∈ V k, R.filtrationProj V S w = q} := rfl

/-- Membership characterization for the quotient valuation `SetRel.filtrationVal`. -/
@[simp, grind =] theorem mem_filtrationVal_iff {R : SetRel W W} {V : K → Set W}
    {S : Set (ModalFormula K)} {k : K} {q : R.FiltrationQuotient V S} :
    q ∈ R.filtrationVal V S k ↔ ∃ w ∈ V k, R.filtrationProj V S w = q := Iff.rfl

/-- Well-definedness of `filtrationVal` at variables $p_k \in S$:
$\pi_S(w) \in V_S(k) \iff w \in V(k)$. -/
theorem filtrationProj_mem_filtrationVal_iff {R : SetRel W W} {V : K → Set W}
    {S : Set (ModalFormula K)} {k : K} (hk : ModalFormula.var k ∈ S) (w : W) :
    R.filtrationProj V S w ∈ R.filtrationVal V S k ↔ w ∈ V k :=
  ⟨fun ⟨_, hw', heq⟩ ↦ ((filtrationProj_eq_iff.mp heq) (ModalFormula.var k) hk).mp hw',
    fun hw ↦ ⟨w, hw, rfl⟩⟩

/-- A relation $R'$ on $W / {\sim_S}$ is a *filtration* of $(W, R, V)$ through $S$ if it satisfies
forth, $\Box$-back, and $\Diamond$-back for formulas in $S$. -/
def IsFiltration (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K))
    (R' : SetRel (R.FiltrationQuotient V S) (R.FiltrationQuotient V S)) : Prop :=
  (∀ w v : W, (w, v) ∈ R → (R.filtrationProj V S w, R.filtrationProj V S v) ∈ R') ∧
    (∀ w v : W, (R.filtrationProj V S w, R.filtrationProj V S v) ∈ R' →
      ∀ φ : ModalFormula K, φ.box ∈ S → φ.box.Satisfies R V w → φ.Satisfies R V v) ∧
    (∀ w v : W, (R.filtrationProj V S w, R.filtrationProj V S v) ∈ R' →
      ∀ φ : ModalFormula K, φ.dia ∈ S → φ.Satisfies R V v → φ.dia.Satisfies R V w)

/-- Definitional expansion of `SetRel.IsFiltration`. -/
lemma isFiltration_def (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K))
    (R' : SetRel (R.FiltrationQuotient V S) (R.FiltrationQuotient V S)) :
    R.IsFiltration V S R' =
      ((∀ w v : W, (w, v) ∈ R → (R.filtrationProj V S w, R.filtrationProj V S v) ∈ R') ∧
        (∀ w v : W, (R.filtrationProj V S w, R.filtrationProj V S v) ∈ R' →
          ∀ φ : ModalFormula K, φ.box ∈ S → φ.box.Satisfies R V w → φ.Satisfies R V v) ∧
        (∀ w v : W, (R.filtrationProj V S w, R.filtrationProj V S v) ∈ R' →
          ∀ φ : ModalFormula K, φ.dia ∈ S → φ.Satisfies R V v → φ.dia.Satisfies R V w)) := rfl

/-- Unfolding characterization of `SetRel.IsFiltration`. -/
@[simp, grind =] theorem isFiltration_iff {R : SetRel W W} {V : K → Set W}
    {S : Set (ModalFormula K)} {R' : SetRel (R.FiltrationQuotient V S) (R.FiltrationQuotient V S)} :
    R.IsFiltration V S R' ↔
      (∀ w v : W, (w, v) ∈ R → (R.filtrationProj V S w, R.filtrationProj V S v) ∈ R') ∧
        (∀ w v : W, (R.filtrationProj V S w, R.filtrationProj V S v) ∈ R' →
          ∀ φ : ModalFormula K, φ.box ∈ S → φ.box.Satisfies R V w → φ.Satisfies R V v) ∧
        (∀ w v : W, (R.filtrationProj V S w, R.filtrationProj V S v) ∈ R' →
          ∀ φ : ModalFormula K, φ.dia ∈ S → φ.Satisfies R V v → φ.dia.Satisfies R V w) := Iff.rfl

/-- Smallest filtration relation $R^{\min}_S = \{(\pi_S(w), \pi_S(v)) \mid (w, v) \in R\}$. -/
def minFiltration (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K)) :
    SetRel (R.FiltrationQuotient V S) (R.FiltrationQuotient V S) :=
  {p | ∃ w v : W, (w, v) ∈ R ∧ R.filtrationProj V S w = p.1 ∧ R.filtrationProj V S v = p.2}

/-- Definitional expansion of `SetRel.minFiltration`. -/
lemma minFiltration_def (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K)) :
    R.minFiltration V S =
      {p | ∃ w v : W, (w, v) ∈ R ∧ R.filtrationProj V S w = p.1 ∧ R.filtrationProj V S v = p.2} :=
  rfl

/-- Membership characterization for the smallest filtration relation `SetRel.minFiltration`. -/
@[simp, grind =] theorem mem_minFiltration_iff {R : SetRel W W} {V : K → Set W}
    {S : Set (ModalFormula K)} {q₁ q₂ : R.FiltrationQuotient V S} :
    (q₁, q₂) ∈ R.minFiltration V S ↔
      ∃ w v : W, (w, v) ∈ R ∧ R.filtrationProj V S w = q₁ ∧ R.filtrationProj V S v = q₂ := Iff.rfl

/-- Largest filtration relation $R^{\max}_S$ on $W / {\sim_S}$. -/
def maxFiltration (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K)) :
    SetRel (R.FiltrationQuotient V S) (R.FiltrationQuotient V S) :=
  {p | ∀ w v : W, R.filtrationProj V S w = p.1 → R.filtrationProj V S v = p.2 →
    (∀ φ : ModalFormula K, φ.box ∈ S → φ.box.Satisfies R V w → φ.Satisfies R V v) ∧
      (∀ φ : ModalFormula K, φ.dia ∈ S → φ.Satisfies R V v → φ.dia.Satisfies R V w)}

/-- Definitional expansion of `SetRel.maxFiltration`. -/
lemma maxFiltration_def (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K)) :
    R.maxFiltration V S =
      {p | ∀ w v : W, R.filtrationProj V S w = p.1 → R.filtrationProj V S v = p.2 →
        (∀ φ : ModalFormula K, φ.box ∈ S → φ.box.Satisfies R V w → φ.Satisfies R V v) ∧
          (∀ φ : ModalFormula K, φ.dia ∈ S → φ.Satisfies R V v → φ.dia.Satisfies R V w)} := rfl

/-- Membership characterization for the largest filtration relation `SetRel.maxFiltration`. -/
@[simp, grind =] theorem mem_maxFiltration_iff {R : SetRel W W} {V : K → Set W}
    {S : Set (ModalFormula K)} {q₁ q₂ : R.FiltrationQuotient V S} :
    (q₁, q₂) ∈ R.maxFiltration V S ↔
      ∀ w v : W, R.filtrationProj V S w = q₁ → R.filtrationProj V S v = q₂ →
        (∀ φ : ModalFormula K, φ.box ∈ S → φ.box.Satisfies R V w → φ.Satisfies R V v) ∧
          (∀ φ : ModalFormula K, φ.dia ∈ S → φ.Satisfies R V v → φ.dia.Satisfies R V w) := Iff.rfl

/-- When $S$ is subformula-closed, `R.minFiltration V S` is a filtration through $S$. -/
theorem isFiltration_minFiltration {R : SetRel W W} {V : K → Set W} {S : Set (ModalFormula K)}
    (hS : ModalFormula.IsSubformulaClosed S) : R.IsFiltration V S (R.minFiltration V S) :=
  ⟨fun w v hwv ↦ ⟨w, v, hwv, rfl, rfl⟩,
    fun _ _ ⟨_, v₀, hw₀v₀, hw, hv⟩ φ hbox hsatw ↦
      (filtrationProj_eq_iff.mp hv φ (hS.of_box hbox)).mp
        (((filtrationProj_eq_iff.mp hw φ.box hbox).mpr hsatw) v₀ hw₀v₀),
    fun _ _ ⟨_, v₀, hw₀v₀, hw, hv⟩ φ hdia hsatv ↦
      (filtrationProj_eq_iff.mp hw φ.dia hdia).mp
        ⟨v₀, hw₀v₀, (filtrationProj_eq_iff.mp hv φ (hS.of_dia hdia)).mpr hsatv⟩⟩

/-- When $S$ is subformula-closed, `R.minFiltration V S ⊆ R.maxFiltration V S`. -/
theorem minFiltration_subset_maxFiltration {R : SetRel W W} {V : K → Set W}
    {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S) :
    R.minFiltration V S ⊆ R.maxFiltration V S := by
  have hmin := R.isFiltration_minFiltration (V := V) hS
  rintro ⟨_, _⟩ hmem w v rfl rfl; exact ⟨hmin.2.1 w v hmem, hmin.2.2 w v hmem⟩

/-- When $S$ is subformula-closed, `R.maxFiltration V S` is a filtration through $S$. -/
theorem isFiltration_maxFiltration {R : SetRel W W} {V : K → Set W} {S : Set (ModalFormula K)}
    (hS : ModalFormula.IsSubformulaClosed S) : R.IsFiltration V S (R.maxFiltration V S) :=
  ⟨fun w v hwv ↦ minFiltration_subset_maxFiltration hS ⟨w, v, hwv, rfl, rfl⟩,
    fun w v hmem ↦ (hmem w v rfl rfl).1, fun w v hmem ↦ (hmem w v rfl rfl).2⟩

/-- Sandwich characterization of filtrations: when $S$ is subformula-closed, $R'$ is a filtration
through $S$ iff $R^{\min}_S \subseteq R' \subseteq R^{\max}_S$. -/
theorem isFiltration_iff_subset_min_max {R : SetRel W W} {V : K → Set W}
    {S : Set (ModalFormula K)} (hS : ModalFormula.IsSubformulaClosed S)
    {R' : SetRel (R.FiltrationQuotient V S) (R.FiltrationQuotient V S)} :
    R.IsFiltration V S R' ↔ R.minFiltration V S ⊆ R' ∧ R' ⊆ R.maxFiltration V S := by
  refine ⟨fun hR' ↦ ⟨?_, ?_⟩, fun ⟨hmin, hmax⟩ ↦ ⟨fun w v hwv ↦ hmin ⟨w, v, hwv, rfl, rfl⟩,
    fun w v h ↦ (isFiltration_maxFiltration hS).2.1 w v (hmax h),
    fun w v h ↦ (isFiltration_maxFiltration hS).2.2 w v (hmax h)⟩⟩
  · rintro ⟨_, _⟩ ⟨w, v, hwv, rfl, rfl⟩; exact hR'.1 w v hwv
  · rintro ⟨_, _⟩ hmem w v rfl rfl; exact ⟨hR'.2.1 w v hmem, hR'.2.2 w v hmem⟩

/-- Filtration Fundamental Theorem: for any subformula-closed $S$, any filtration $R'$ through $S$,
any $\varphi \in S$, and any $w \in W$,
$(R', V_S), \pi_S(w) \models \varphi \iff (R, V), w \models \varphi$. -/
theorem IsFiltration.satisfies_iff {R : SetRel W W} {V : K → Set W} {S : Set (ModalFormula K)}
    {R' : SetRel (R.FiltrationQuotient V S) (R.FiltrationQuotient V S)}
    (hS : ModalFormula.IsSubformulaClosed S) (hR' : R.IsFiltration V S R')
    {φ : ModalFormula K} (hφ : φ ∈ S) (w : W) :
    φ.Satisfies R' (R.filtrationVal V S) (R.filtrationProj V S w) ↔ φ.Satisfies R V w := by
  induction φ generalizing w with
  | var k => exact filtrationProj_mem_filtrationVal_iff hφ w
  | top | bot => simp
  | and ψ₁ ψ₂ ih₁ ih₂ => exact and_congr (ih₁ (hS.and_left hφ) w) (ih₂ (hS.and_right hφ) w)
  | or ψ₁ ψ₂ ih₁ ih₂ => exact or_congr (ih₁ (hS.or_left hφ) w) (ih₂ (hS.or_right hφ) w)
  | neg ψ ih => simp only [ModalFormula.satisfies_neg]; exact not_congr (ih (hS.of_neg hφ) w)
  | box ψ ih =>
    simp only [ModalFormula.satisfies_box]
    refine ⟨fun h v hwv ↦ (ih (hS.of_box hφ) v).mp (h _ (hR'.1 w v hwv)), fun h q hq ↦ ?_⟩
    obtain ⟨v, rfl⟩ := R.filtrationProj_surjective V S q
    exact (ih (hS.of_box hφ) v).mpr (hR'.2.1 w v hq ψ hφ h)
  | dia ψ ih =>
    simp only [ModalFormula.satisfies_dia]
    refine ⟨fun ⟨q, hq, hsatq⟩ ↦ ?_,
      fun ⟨v, hwv, hsatv⟩ ↦ ⟨R.filtrationProj V S v, hR'.1 w v hwv,
        (ih (hS.of_dia hφ) v).mpr hsatv⟩⟩
    obtain ⟨v, rfl⟩ := R.filtrationProj_surjective V S q
    exact hR'.2.2 w v hq ψ hφ ((ih (hS.of_dia hφ) v).mp hsatq)

/-- Truth-assignment map $W / {\sim_S} \to \mathcal{P}(S)$ sending $\pi_S(w)$ to the subset of
formulas in $S$ satisfied at $w$. -/
def filtrationTruthAssignment (R : SetRel W W) (V : K → Set W) (S : Set (ModalFormula K)) :
    R.FiltrationQuotient V S → Set S :=
  Quotient.lift (fun w ↦ {φ : S | φ.val.Satisfies R V w}) fun _ _ h ↦
    by ext φ; exact h φ.val φ.property

/-- Evaluating `SetRel.filtrationTruthAssignment` on `R.filtrationProj V S w` yields the subset of
formulas in $S$ satisfied at $w$. -/
@[simp, grind =] theorem filtrationTruthAssignment_proj (R : SetRel W W) (V : K → Set W)
    (S : Set (ModalFormula K)) (w : W) :
    R.filtrationTruthAssignment V S (R.filtrationProj V S w) = {φ : S | φ.val.Satisfies R V w} :=
      rfl

/-- `SetRel.filtrationTruthAssignment` is injective for every set $S$ of modal formulas. -/
theorem filtrationTruthAssignment_injective (R : SetRel W W) (V : K → Set W)
    (S : Set (ModalFormula K)) : Function.Injective (R.filtrationTruthAssignment V S) := by
  intro q₁ q₂ heq
  obtain ⟨w₁, rfl⟩ := R.filtrationProj_surjective V S q₁
  obtain ⟨w₂, rfl⟩ := R.filtrationProj_surjective V S q₂
  refine filtrationProj_eq_iff.mpr fun φ hφ ↦ ?_
  simpa only [filtrationTruthAssignment_proj, Set.mem_ofPred_eq] using Set.ext_iff.mp heq ⟨φ, hφ⟩

/-- Whenever $S$ is finite, `R.FiltrationQuotient V S` is finite. -/
theorem finite_filtrationQuotient_of_finite (R : SetRel W W) (V : K → Set W)
    {S : Set (ModalFormula K)} (hS : S.Finite) : Finite (R.FiltrationQuotient V S) := by
  have _ : Finite S := hS.to_subtype
  exact Finite.of_injective (R.filtrationTruthAssignment V S)
    (R.filtrationTruthAssignment_injective V S)

/-- Cardinality bound for finite filtrations: when $S$ is finite, $|W / {\sim_S}| \le 2^{|S|}$. -/
theorem card_filtrationQuotient_le (R : SetRel W W) (V : K → Set W)
    {S : Set (ModalFormula K)} (hS : S.Finite) :
    Nat.card (R.FiltrationQuotient V S) ≤ 2 ^ S.ncard := by
  classical
  let _ : Fintype S := hS.fintype
  have hle : Nat.card (R.FiltrationQuotient V S) ≤ Nat.card (Set S) :=
    Nat.card_le_card_of_injective (R.filtrationTruthAssignment V S)
      (R.filtrationTruthAssignment_injective V S)
  have hset : Nat.card (Set S) = 2 ^ S.ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_set, Set.fintypeCard_eq_ncard]
  exact hle.trans_eq hset

/-- Non-vacuity witness for `SetRel.IsFiltration` on $\mathbb{Z}$. -/
theorem exists_nontrivial_isFiltration :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (_ : R.Nonempty) (V : ℕ → Set W)
      (S : Set (ModalFormula ℕ)) (_ : S.Nonempty)
      (R' : SetRel (R.FiltrationQuotient V S) (R.FiltrationQuotient V S)), R.IsFiltration V S R' :=
  let R : SetRel ℤ ℤ := {p : ℤ × ℤ | p.2 = p.1 + 1}
  let φ : ModalFormula ℕ := (ModalFormula.var 0).dia
  ⟨ℤ, inferInstance, R, ⟨(0, 1), rfl⟩, fun _ ↦ {z : ℤ | z % 2 = 0}, {ψ | ψ ∈ φ.subformulaList},
    ⟨φ, φ.self_mem_subformulaList⟩, _,
    R.isFiltration_minFiltration (ModalFormula.isSubformulaClosed_setOf_mem_subformulaList φ)⟩

/-- Non-tautology witness for `SetRel.IsFiltration` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isFiltration :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (_ : R.Nonempty) (V : ℕ → Set W)
      (S : Set (ModalFormula ℕ)) (R' : SetRel (R.FiltrationQuotient V S) _),
      ¬ R.IsFiltration V S R' :=
  ⟨ℤ, inferInstance, {p : ℤ × ℤ | p.2 = p.1 + 1}, ⟨(0, 1), rfl⟩, fun _ ↦ ∅,
    {ModalFormula.var 0}, ∅, fun h ↦ h.1 0 1 rfl⟩

end SetRel
namespace ModalFormula
variable {K : Type u} {W : Type w}

/-- Finite Model Property of minimal normal modal logic (quotient form in `Type w`): if
$(R, V), w \models \varphi$, then $\varphi$ is satisfied in a finite Kripke model of world
cardinality at most $2^{|\mathrm{subf}(\varphi)|}$. -/
theorem exists_finite_model_of_satisfies {R : SetRel W W} {V : K → Set W} {w : W}
    {φ : ModalFormula K} (hφ : φ.Satisfies R V w) :
    ∃ (W₀ : Type w) (_ : Finite W₀) (R₀ : SetRel W₀ W₀) (V₀ : K → Set W₀) (w₀ : W₀),
      Nat.card W₀ ≤ 2 ^ {ψ : ModalFormula K | ψ ∈ φ.subformulaList}.ncard ∧
        φ.Satisfies R₀ V₀ w₀ := by
  let S : Set (ModalFormula K) := {ψ | ψ ∈ φ.subformulaList}
  have hSc : IsSubformulaClosed S := isSubformulaClosed_setOf_mem_subformulaList φ
  have hSf : S.Finite := finite_setOf_mem_subformulaList φ
  exact ⟨R.FiltrationQuotient V S, R.finite_filtrationQuotient_of_finite V hSf,
    R.minFiltration V S, R.filtrationVal V S, R.filtrationProj V S w,
    R.card_filtrationQuotient_le V hSf,
    ((R.isFiltration_minFiltration hSc).satisfies_iff hSc φ.self_mem_subformulaList w).mpr hφ⟩

private theorem satisfies_of_equiv {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    (e : W₁ ≃ W₂) (w₁ : W₁) (φ : ModalFormula K) :
    φ.Satisfies R₁ V₁ w₁ ↔
      φ.Satisfies {p | (e.symm p.1, e.symm p.2) ∈ R₁} (fun k ↦ {z | e.symm z ∈ V₁ k}) (e w₁) := by
  refine SetRel.IsBoundedMorphism.satisfies_iff ?_ w₁ φ
  exact SetRel.isBoundedMorphism_iff.mpr ⟨fun _ _ ↦ by simp, fun _ _ hxy ↦ by simp [hxy],
    fun _ j hxj ↦ ⟨e.symm j, by simpa using hxj, e.apply_symm_apply j⟩⟩

/-- Finite Model Property of minimal normal modal logic (`Fin n` form in `Type`): if
$(R, V), w \models \varphi$ in any universe `Type w`, then $\varphi$ is satisfied on `Fin n` for
some $n \le 2^{|\mathrm{subf}(\varphi)|}$. -/
theorem exists_fin_model_of_satisfies {R : SetRel W W} {V : K → Set W} {w : W}
    {φ : ModalFormula K} (hφ : φ.Satisfies R V w) :
    ∃ (n : ℕ) (R₀ : SetRel (Fin n) (Fin n)) (V₀ : K → Set (Fin n)) (w₀ : Fin n),
      n ≤ 2 ^ {ψ : ModalFormula K | ψ ∈ φ.subformulaList}.ncard ∧ φ.Satisfies R₀ V₀ w₀ := by
  classical
  obtain ⟨W₀, hfin₀, R₀, V₀, w₀, hcard, hsat⟩ := exists_finite_model_of_satisfies hφ
  let _ : Fintype W₀ := Fintype.ofFinite W₀
  let e : W₀ ≃ Fin (Nat.card W₀) := Fintype.equivFinOfCardEq Fintype.card_eq_nat_card
  exact ⟨Nat.card W₀, _, _, e w₀, hcard, (satisfies_of_equiv e w₀ φ).mp hsat⟩

/-- Completeness with respect to finite frames across arbitrary universes: a modal formula
$\varphi$ is valid on all frames in `Type w` iff it is valid on all finite frames in `Type`. -/
theorem validOnAllFrames_univ_iff_validOnFiniteFrames (φ : ModalFormula K) :
    (∀ (W' : Type w) (R : SetRel W' W'), φ.ValidOnFrame R) ↔
      (∀ (W₀ : Type) [Finite W₀] (R₀ : SetRel W₀ W₀), φ.ValidOnFrame R₀) := by
  refine ⟨fun h W₀ _ R₀ V₀ w₀ ↦ ?_, fun h W' R V x ↦ ?_⟩
  · classical
    let _ : Fintype W₀ := Fintype.ofFinite W₀
    let e : W₀ ≃ ULift.{w} (Fin (Fintype.card W₀)) := (Fintype.equivFin W₀).trans Equiv.ulift.symm
    exact (satisfies_of_equiv e w₀ φ).mpr (h _ _ _ (e w₀))
  · by_contra hnot
    obtain ⟨n, R₀, V₀, w₀, -, hsat₀⟩ := exists_fin_model_of_satisfies (satisfies_neg.mpr hnot)
    exact (satisfies_neg.mp hsat₀) (h (Fin n) R₀ V₀ w₀)

/-- A modal formula $\varphi$ is valid on all frames in `Type` iff it is valid on all finite frames
in `Type`. -/
theorem validOnAllFrames_iff_validOnFiniteFrames (φ : ModalFormula K) :
    (∀ (W₀ : Type) (R : SetRel W₀ W₀), φ.ValidOnFrame R) ↔
      (∀ (W₀ : Type) [Finite W₀] (R₀ : SetRel W₀ W₀), φ.ValidOnFrame R₀) :=
  validOnAllFrames_univ_iff_validOnFiniteFrames.{u, 0} φ

end ModalFormula
end GeneratedSubframesAndFiltrations

