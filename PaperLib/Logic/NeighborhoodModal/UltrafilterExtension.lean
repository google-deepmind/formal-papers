module

public import PaperLib.Logic.NeighborhoodModal.Semantics
public import Mathlib.Order.Filter.Ultrafilter.Defs

import PaperLib.Logic.Modal.UltrafilterExtension
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Multimodal Kripke Ultrafilter Extensions, Saturation, and Subframes/Disjoint Unions

Ultrafilter extensions of multimodal Kripke frames, modal equivalence and saturation, generated
subframes, and arbitrary disjoint unions over arbitrary modality index type $I$ and variable type
$P$, working with standard Lean axioms.

## Main declarations

- `MultiModal.ultrafilterRel`, `MultiModal.ultrafilterVal`,
  `MultiModal.KripkeFrame.ultrafilterExtension`: ultrafilter accessibility, valuation, and frame.
- `MultiModal.Formula.kripkeTruthSet_ultrafilterRel`,
  `MultiModal.Formula.kripkeSatisfies_ultrafilterRel_iff`,
  `MultiModal.Formula.kripkeSatisfies_ultrafilterRel_pure_iff`,
  `MultiModal.KripkeFrame.kripkeSatisfies_ultrafilterExtension_iff`: Ultrafilter Truth Lemma.
- `MultiModal.Formula.kripkeValidOnFrame_of_ultrafilterRel`,
  `MultiModal.KripkeFrame.validOnFrame_of_ultrafilterExtension`,
  `MultiModal.KripkeFrame.logic_ultrafilterExtension_subset`: reflection of validity and logics.
- `MultiModal.Formula.KripkeModalEquiv`, `MultiModal.IsKripkeBoundedMorphism.kripkeModalEquiv`,
  `MultiModal.Formula.KripkeSatisfiableIn`, `MultiModal.Formula.KripkeFinitelySatisfiableIn`,
  `MultiModal.IsKripkeModallySaturated`, `MultiModal.isKripkeModallySaturated_ultrafilterRel`,
  `MultiModal.KripkeFrame.isKripkeModallySaturated_ultrafilterExtension`: modal equivalence and
  saturation of ultrafilter extensions.
- `MultiModal.IsKripkeUpwardClosed`, `MultiModal.induceRel`, `MultiModal.restrictVal`,
  `MultiModal.KripkeFrame.induce`, `MultiModal.IsKripkeUpwardClosed.satisfies_induceRel_iff`,
  `MultiModal.KripkeFrame.validOnFrame_induce`: generated subframes and validity preservation.
- `MultiModal.sigmaRel`, `MultiModal.sigmaVal`, `MultiModal.KripkeFrame.sigma`,
  `MultiModal.sigmaRel_isKripkeBoundedMorphism_sigma_mk`,
  `MultiModal.Formula.kripkeSatisfies_sigmaRel_iff`,
  `MultiModal.Formula.kripkeValidOnFrame_sigmaRel_iff`,
  `MultiModal.KripkeFrame.validOnFrame_sigma_iff`: arbitrary disjoint unions.
- `MultiModal.Formula.axiomLob`, `MultiModal.natGtKripkeFrame`,
  `MultiModal.not_logic_natGtKripkeFrame_subset_ultrafilterExtension`,
  `MultiModal.exists_nontrivial_isKripkeModallySaturated_ultrafilterRel`,
  `MultiModal.exists_nontrivial_validOnFrame_sigma_iff`: non-vacuity and sharpness witnesses.

## References

* Blackburn, de Rijke, and Venema (2001), Modal Logic, Cambridge University Press,
  doi:10.1017/cbo9781107050884.
* Chagrov and Zakharyaschev (1997), Modal Logic, Oxford University Press,
  doi:10.1093/oso/9780198537793.001.0001.
* Fèlix Frigola González, Joost J. Joosten, Vicent Navarro Arroyo, Cosimo Perini Brogi,
  *Ultrafilter Extensions for Veltman Semantics*, arXiv:2603.16754 (2026) (source licensed under
  CC BY 4.0).
-/

public section

universe u v w w₁ w₂

namespace MultiModal

section UltrafilterExtension

variable {I : Type u} {P : Type v} {W : Type w}

/-- The ultrafilter extension accessibility relation family `(ultrafilterRel R)_i` on
`Ultrafilter W`: $(f, g) \in R_i^{\mathrm{ue}}$ iff $\forall X \in g,\, R_i^{-1}[X] \in f$. -/
def ultrafilterRel (R : I → SetRel W W) : I → SetRel (Ultrafilter W) (Ultrafilter W) :=
  fun i ↦ (R i).ultrafilterExtension

/-- Definitional expansion of `MultiModal.ultrafilterRel`. -/
lemma ultrafilterRel_def (R : I → SetRel W W) :
    ultrafilterRel R = fun i ↦
      {(f, g) : Ultrafilter W × Ultrafilter W | ∀ X : Set W, X ∈ g → (R i).preimage X ∈ f} := by
  rfl

/-- Application of `MultiModal.ultrafilterRel` at a modality index `i`. -/
lemma ultrafilterRel_apply (R : I → SetRel W W) (i : I) :
    ultrafilterRel R i =
      {(f, g) : Ultrafilter W × Ultrafilter W | ∀ X : Set W, X ∈ g → (R i).preimage X ∈ f} := by
  rfl

/-- Membership characterization for `MultiModal.ultrafilterRel`. -/
@[simp, grind =] theorem mem_ultrafilterRel_iff {R : I → SetRel W W} {i : I}
    {f g : Ultrafilter W} :
    (f, g) ∈ ultrafilterRel R i ↔ ∀ X : Set W, X ∈ g → (R i).preimage X ∈ f := by rfl

/-- Dual box-core characterization of `MultiModal.ultrafilterRel`: $(f, g) \in R_i^{\mathrm{ue}}$
iff for every $X \subseteq W$, $(R_i).\mathrm{core}(X) \in f \implies X \in g$. -/
theorem mem_ultrafilterRel_iff_core {R : I → SetRel W W} {i : I} {f g : Ultrafilter W} :
    (f, g) ∈ ultrafilterRel R i ↔ ∀ X : Set W, (R i).core X ∈ f → X ∈ g := by
  refine ⟨fun h X hcore ↦ SetRel.forall_ultrafilterExtension_mem_iff.mpr hcore g h, fun h X hX ↦ ?_⟩
  by_contra hnot
  have hcore : (R i).core Xᶜ ∈ f := by
    rw [SetRel.core_eq_compl_pred_compl, compl_compl]
    exact Ultrafilter.compl_mem_iff_notMem.mpr hnot
  exact Ultrafilter.compl_mem_iff_notMem.mp (h Xᶜ hcore) hX

/-- Characterization of edges out of a principal ultrafilter `pure w` in `ultrafilterRel R i`. -/
theorem pure_mem_ultrafilterRel_iff {R : I → SetRel W W} {i : I} {w : W} {g : Ultrafilter W} :
    (pure w, g) ∈ ultrafilterRel R i ↔ {v : W | (w, v) ∈ R i} ∈ g :=
  SetRel.mem_ultrafilterExtension_pure_left

/-- The canonical embedding `w ↦ pure w` preserves and reflects accessibility into
`ultrafilterRel R`. -/
theorem pure_mem_ultrafilterRel_pure_iff {R : I → SetRel W W} {i : I} {w v : W} :
    ((pure w : Ultrafilter W), (pure v : Ultrafilter W)) ∈ ultrafilterRel R i ↔ (w, v) ∈ R i :=
  SetRel.pure_mem_ultrafilterExtension_iff

/-- The lifted valuation `ultrafilterVal V p := {f : Ultrafilter W | V p ∈ f}` on `Ultrafilter W`.
-/
def ultrafilterVal (V : P → Set W) : P → Set (Ultrafilter W) :=
  Ultrafilter.modalVal V

/-- Definitional expansion of `MultiModal.ultrafilterVal`. -/
lemma ultrafilterVal_def (V : P → Set W) :
    ultrafilterVal V = fun p ↦ {f : Ultrafilter W | V p ∈ f} := by rfl

/-- Application of `MultiModal.ultrafilterVal` at a propositional variable `p`. -/
lemma ultrafilterVal_apply (V : P → Set W) (p : P) :
    ultrafilterVal V p = {f : Ultrafilter W | V p ∈ f} := by rfl

/-- Membership characterization for `MultiModal.ultrafilterVal`. -/
@[simp, grind =] theorem mem_ultrafilterVal_iff {V : P → Set W} {p : P} {f : Ultrafilter W} :
    f ∈ ultrafilterVal V p ↔ V p ∈ f := by rfl

namespace KripkeFrame

/-- The ultrafilter extension `F.ultrafilterExtension` of a bundled multimodal Kripke frame `F`,
with world carrier `Ultrafilter F.World` and accessibility relations `ultrafilterRel F.rel`. -/
@[expose] def ultrafilterExtension {I : Type u} (F : KripkeFrame.{u, w} I) :
    KripkeFrame.{u, w} I where
  World := Ultrafilter F.World
  nonempty := Nonempty.map pure F.nonempty
  rel := ultrafilterRel F.rel

/-- The world type of `F.ultrafilterExtension` is `Ultrafilter F.World`. -/
lemma ultrafilterExtension_world {I : Type u} (F : KripkeFrame.{u, w} I) :
    F.ultrafilterExtension.World = Ultrafilter F.World := rfl

/-- The accessibility relation family of `F.ultrafilterExtension` is `ultrafilterRel F.rel`. -/
@[simp] theorem ultrafilterExtension_rel {I : Type u} (F : KripkeFrame.{u, w} I) :
    F.ultrafilterExtension.rel = ultrafilterRel F.rel := rfl

end KripkeFrame

namespace Formula

/-- **Ultrafilter Truth Lemma** (truth-set form): for every formula `φ`, its truth set in the
ultrafilter extension model `(ultrafilterRel R, ultrafilterVal V)` consists precisely of those
ultrafilters containing `φ.kripkeTruthSet R V`. -/
theorem kripkeTruthSet_ultrafilterRel (R : I → SetRel W W) (V : P → Set W) (φ : Formula I P) :
    φ.kripkeTruthSet (ultrafilterRel R) (ultrafilterVal V) =
      {f : Ultrafilter W | φ.kripkeTruthSet R V ∈ f} := by
  induction φ with
  | bot => rw [kripkeTruthSet_def, kripkeTruthSet_def]; ext f; simp [Ultrafilter.empty_notMem]
  | var p => rw [kripkeTruthSet_def, kripkeTruthSet_def]; ext f; simp
  | neg ψ ih =>
    rw [kripkeTruthSet_def, kripkeTruthSet_def]; dsimp only; rw [ih]; ext f
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact Ultrafilter.compl_mem_iff_notMem.symm
  | and ψ χ ih₁ ih₂ =>
    rw [kripkeTruthSet_def, kripkeTruthSet_def]; dsimp only; rw [ih₁, ih₂]; ext f
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact Filter.inter_mem_iff.symm
  | box i ψ ih =>
    rw [kripkeTruthSet_def, kripkeTruthSet_def]; dsimp only; ext f
    simp only [ih, Set.mem_ofPred_eq]
    have hcore : {w : W | ∀ v : W, (w, v) ∈ R i → v ∈ ψ.kripkeTruthSet R V} =
        (R i).core (ψ.kripkeTruthSet R V) := rfl
    rw [hcore]
    exact SetRel.forall_ultrafilterExtension_mem_iff

/-- **Ultrafilter Truth Lemma** (satisfaction form): `φ` holds at `f : Ultrafilter W` under
`(ultrafilterRel R, ultrafilterVal V)` iff `φ.kripkeTruthSet R V ∈ f`. -/
@[simp, grind =] theorem kripkeSatisfies_ultrafilterRel_iff {R : I → SetRel W W} {V : P → Set W}
    {f : Ultrafilter W} {φ : Formula I P} :
    φ.KripkeSatisfies (ultrafilterRel R) (ultrafilterVal V) f ↔ φ.kripkeTruthSet R V ∈ f := by
  rw [kripkeSatisfies_def, kripkeTruthSet_ultrafilterRel]; rfl

/-- At `pure w`, satisfaction in `(ultrafilterRel R, ultrafilterVal V)` agrees with `w` in
`(R, V)`. -/
theorem kripkeSatisfies_ultrafilterRel_pure_iff {R : I → SetRel W W} {V : P → Set W} {w : W}
    {φ : Formula I P} :
    φ.KripkeSatisfies (ultrafilterRel R) (ultrafilterVal V) (pure w) ↔
      φ.KripkeSatisfies R V w := by
  rw [kripkeSatisfies_ultrafilterRel_iff, Ultrafilter.mem_pure, kripkeSatisfies_def]

/-- Frame validity reflects from `ultrafilterRel R` down to `R`. -/
theorem kripkeValidOnFrame_of_ultrafilterRel {R : I → SetRel W W} {φ : Formula I P}
    (hφ : φ.KripkeValidOnFrame (ultrafilterRel R)) : φ.KripkeValidOnFrame R :=
  fun V w ↦ kripkeSatisfies_ultrafilterRel_pure_iff.mp (hφ (ultrafilterVal V) (pure w))

end Formula

namespace KripkeFrame

/-- Bundled Ultrafilter Truth Lemma for `F.ultrafilterExtension`. -/
theorem kripkeSatisfies_ultrafilterExtension_iff {F : KripkeFrame.{u, w} I} {V : P → Set F.World}
    {f : Ultrafilter F.World} {φ : Formula I P} :
    φ.KripkeSatisfies F.ultrafilterExtension.rel (ultrafilterVal V) f ↔
      φ.kripkeTruthSet F.rel V ∈ f := by
  rw [ultrafilterExtension_rel]; exact Formula.kripkeSatisfies_ultrafilterRel_iff

/-- Bundled principal-ultrafilter satisfaction equivalence on `F.ultrafilterExtension`. -/
theorem kripkeSatisfies_ultrafilterExtension_pure_iff {F : KripkeFrame.{u, w} I}
    {V : P → Set F.World} {w : F.World} {φ : Formula I P} :
    φ.KripkeSatisfies F.ultrafilterExtension.rel (ultrafilterVal V) (pure w) ↔
      φ.KripkeSatisfies F.rel V w := by
  rw [ultrafilterExtension_rel]; exact Formula.kripkeSatisfies_ultrafilterRel_pure_iff

/-- Frame validity reflects from `F.ultrafilterExtension` down to `F`. -/
theorem validOnFrame_of_ultrafilterExtension {F : KripkeFrame.{u, w} I} {φ : Formula I P}
    (hφ : φ.KripkeValidOnFrame F.ultrafilterExtension.rel) : φ.KripkeValidOnFrame F.rel :=
  Formula.kripkeValidOnFrame_of_ultrafilterRel (F.ultrafilterExtension_rel ▸ hφ)

/-- The frame logic of `F.ultrafilterExtension` is contained in the frame logic of `F`:
$\mathrm{Log}(\mathfrak{ue}(F)) \subseteq \mathrm{Log}(F)$. -/
theorem logic_ultrafilterExtension_subset (F : KripkeFrame.{u, w} I) :
    (F.ultrafilterExtension.logic : Set (Formula I P)) ⊆ F.logic :=
  fun _ hφ ↦ F.validOnFrame_of_ultrafilterExtension hφ

end KripkeFrame

end UltrafilterExtension

section ModalEquivAndSaturation

variable {I : Type u} {P : Type v} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

namespace Formula

/-- Modal equivalence `(R₁, V₁), w₁ ↭ (R₂, V₂), w₂` for multimodal Kripke models: `w₁` and `w₂`
satisfy the same formulas in `Formula I P`. -/
def KripkeModalEquiv (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁) (w₁ : W₁)
    (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) (w₂ : W₂) : Prop :=
  ∀ φ : Formula I P, φ.KripkeSatisfies R₁ V₁ w₁ ↔ φ.KripkeSatisfies R₂ V₂ w₂

/-- Definitional expansion of `Formula.KripkeModalEquiv`. -/
lemma kripkeModalEquiv_def (R₁ : I → SetRel W₁ W₁) (V₁ : P → Set W₁) (w₁ : W₁)
    (R₂ : I → SetRel W₂ W₂) (V₂ : P → Set W₂) (w₂ : W₂) :
    KripkeModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ =
      ∀ φ : Formula I P, φ.KripkeSatisfies R₁ V₁ w₁ ↔ φ.KripkeSatisfies R₂ V₂ w₂ := by rfl

/-- Characterization of `Formula.KripkeModalEquiv`. -/
@[simp, grind =] theorem kripkeModalEquiv_iff {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {w₁ : W₁} {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂} :
    KripkeModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ ↔
      ∀ φ : Formula I P, φ.KripkeSatisfies R₁ V₁ w₁ ↔ φ.KripkeSatisfies R₂ V₂ w₂ := by rfl

/-- Reflexivity of `Formula.KripkeModalEquiv`. -/
theorem KripkeModalEquiv.refl (R : I → SetRel W W) (V : P → Set W) (w : W) :
    KripkeModalEquiv R V w R V w := fun _ ↦ Iff.rfl

/-- Symmetry of `Formula.KripkeModalEquiv`. -/
theorem KripkeModalEquiv.symm {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : KripkeModalEquiv R₁ V₁ w₁ R₂ V₂ w₂) : KripkeModalEquiv R₂ V₂ w₂ R₁ V₁ w₁ :=
  fun φ ↦ (h φ).symm

/-- Transitivity of `Formula.KripkeModalEquiv`. -/
theorem KripkeModalEquiv.trans {W₃ : Type*} {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    {R₃ : I → SetRel W₃ W₃} {V₃ : P → Set W₃} {w₃ : W₃}
    (h₁ : KripkeModalEquiv R₁ V₁ w₁ R₂ V₂ w₂) (h₂ : KripkeModalEquiv R₂ V₂ w₂ R₃ V₃ w₃) :
    KripkeModalEquiv R₁ V₁ w₁ R₃ V₃ w₃ := fun φ ↦ (h₁ φ).trans (h₂ φ)

/-- Every world `w` is modally equivalent to `pure w` in the ultrafilter extension. -/
theorem kripkeModalEquiv_ultrafilterRel_pure (R : I → SetRel W W) (V : P → Set W) (w : W) :
    KripkeModalEquiv R V w (ultrafilterRel R) (ultrafilterVal V) (pure w) :=
  fun _ ↦ kripkeSatisfies_ultrafilterRel_pure_iff.symm

/-- A set `Δ : Set (Formula I P)` is *satisfiable in `U ⊆ W`* with respect to `(R, V)`. -/
def KripkeSatisfiableIn (R : I → SetRel W W) (V : P → Set W) (U : Set W)
    (Δ : Set (Formula I P)) : Prop :=
  ∃ u ∈ U, ∀ φ ∈ Δ, φ.KripkeSatisfies R V u

/-- Definitional expansion of `Formula.KripkeSatisfiableIn`. -/
lemma kripkeSatisfiableIn_def (R : I → SetRel W W) (V : P → Set W) (U : Set W)
    (Δ : Set (Formula I P)) :
    KripkeSatisfiableIn R V U Δ = (∃ u ∈ U, ∀ φ ∈ Δ, φ.KripkeSatisfies R V u) := by rfl

/-- Characterization of `Formula.KripkeSatisfiableIn`. -/
@[simp, grind =] theorem kripkeSatisfiableIn_iff {R : I → SetRel W W} {V : P → Set W} {U : Set W}
    {Δ : Set (Formula I P)} :
    KripkeSatisfiableIn R V U Δ ↔ ∃ u ∈ U, ∀ φ ∈ Δ, φ.KripkeSatisfies R V u := by rfl

/-- A set `Δ : Set (Formula I P)` is *finitely satisfiable in `U ⊆ W`* under `(R, V)`. -/
def KripkeFinitelySatisfiableIn (R : I → SetRel W W) (V : P → Set W) (U : Set W)
    (Δ : Set (Formula I P)) : Prop :=
  ∀ s : Finset (Formula I P), (s : Set (Formula I P)) ⊆ Δ →
    KripkeSatisfiableIn R V U (s : Set (Formula I P))

/-- Definitional expansion of `Formula.KripkeFinitelySatisfiableIn`. -/
lemma kripkeFinitelySatisfiableIn_def (R : I → SetRel W W) (V : P → Set W) (U : Set W)
    (Δ : Set (Formula I P)) :
    KripkeFinitelySatisfiableIn R V U Δ =
      (∀ s : Finset (Formula I P), (s : Set (Formula I P)) ⊆ Δ →
        KripkeSatisfiableIn R V U (s : Set (Formula I P))) := by rfl

/-- Characterization of `Formula.KripkeFinitelySatisfiableIn`. -/
@[simp, grind =] theorem kripkeFinitelySatisfiableIn_iff {R : I → SetRel W W} {V : P → Set W}
    {U : Set W} {Δ : Set (Formula I P)} :
    KripkeFinitelySatisfiableIn R V U Δ ↔
      ∀ s : Finset (Formula I P), (s : Set (Formula I P)) ⊆ Δ →
        KripkeSatisfiableIn R V U (s : Set (Formula I P)) := by rfl

/-- Characterization of `Formula.KripkeFinitelySatisfiableIn` via `Set.Finite` subsets. -/
theorem kripkeFinitelySatisfiableIn_iff_forall_finite {R : I → SetRel W W} {V : P → Set W}
    {U : Set W} {Δ : Set (Formula I P)} :
    KripkeFinitelySatisfiableIn R V U Δ ↔
      ∀ Δ₀ : Set (Formula I P), Δ₀ ⊆ Δ → Δ₀.Finite → KripkeSatisfiableIn R V U Δ₀ := by
  refine ⟨fun h Δ₀ hsub hfin ↦ ?_, fun h s hs ↦ h s hs s.finite_toSet⟩
  simpa only [Set.Finite.coe_toFinset] using h hfin.toFinset (by simpa using hsub)

/-- Every set of formulas satisfiable in `U` is finitely satisfiable in `U`. -/
theorem KripkeSatisfiableIn.kripkeFinitelySatisfiableIn {R : I → SetRel W W} {V : P → Set W}
    {U : Set W} {Δ : Set (Formula I P)} (h : KripkeSatisfiableIn R V U Δ) :
    KripkeFinitelySatisfiableIn R V U Δ :=
  let ⟨u, hu, hsat⟩ := h; fun _ hs ↦ ⟨u, hu, fun φ hφ ↦ hsat φ (hs hφ)⟩

end Formula

/-- Every Kripke bounded morphism yields modal equivalence between `w` (with pulled-back
valuation) and `f w`. -/
theorem IsKripkeBoundedMorphism.kripkeModalEquiv {R₁ : I → SetRel W₁ W₁}
    {R₂ : I → SetRel W₂ W₂} {f : W₁ → W₂} (hf : IsKripkeBoundedMorphism R₁ R₂ f)
    (V₂ : P → Set W₂) (w : W₁) :
    Formula.KripkeModalEquiv R₁ (fun p ↦ f ⁻¹' V₂ p) w R₂ V₂ (f w) :=
  fun φ ↦ hf.satisfies_iff V₂ w φ

/-- A multimodal Kripke model `(W, R, V)` is *modally saturated* if for every `i : I` and `w : W`,
every set `Δ` of formulas finitely satisfiable in `{v | (w, v) ∈ R i}` is satisfiable in
`{v | (w, v) ∈ R i}`. -/
def IsKripkeModallySaturated (R : I → SetRel W W) (V : P → Set W) : Prop :=
  ∀ (i : I) (w : W) (Δ : Set (Formula I P)),
    Formula.KripkeFinitelySatisfiableIn R V {v | (w, v) ∈ R i} Δ →
      Formula.KripkeSatisfiableIn R V {v | (w, v) ∈ R i} Δ

/-- Definitional expansion of `MultiModal.IsKripkeModallySaturated`. -/
lemma isKripkeModallySaturated_def (R : I → SetRel W W) (V : P → Set W) :
    IsKripkeModallySaturated R V =
      ∀ (i : I) (w : W) (Δ : Set (Formula I P)),
        Formula.KripkeFinitelySatisfiableIn R V {v | (w, v) ∈ R i} Δ →
          Formula.KripkeSatisfiableIn R V {v | (w, v) ∈ R i} Δ := by rfl

/-- Characterization of `MultiModal.IsKripkeModallySaturated`. -/
@[simp, grind =] theorem isKripkeModallySaturated_iff {R : I → SetRel W W} {V : P → Set W} :
    IsKripkeModallySaturated R V ↔
      ∀ (i : I) (w : W) (Δ : Set (Formula I P)),
        Formula.KripkeFinitelySatisfiableIn R V {v | (w, v) ∈ R i} Δ →
          Formula.KripkeSatisfiableIn R V {v | (w, v) ∈ R i} Δ := by rfl

/-- Every ultrafilter extension model `(ultrafilterRel R, ultrafilterVal V)` is modally
saturated. -/
theorem isKripkeModallySaturated_ultrafilterRel (R : I → SetRel W W) (V : P → Set W) :
    IsKripkeModallySaturated (ultrafilterRel R) (ultrafilterVal V) := by
  classical
  intro i f Δ hfin
  let S : Set (Set W) :=
    {X : Set W | (R i).core X ∈ f} ∪ (fun φ : Formula I P ↦ φ.kripkeTruthSet R V) '' Δ
  have hfin_inter : ∀ T : Finset (Set W), (T : Set (Set W)) ⊆ S →
      (⋂₀ (T : Set (Set W))).Nonempty := by
    intro T hTS
    let T₂ := (T.filter (fun X ↦ (R i).core X ∉ f)).attach
    have hex : ∀ X : {X : Set W // X ∈ T.filter (fun X ↦ (R i).core X ∉ f)},
        ∃ φ ∈ Δ, φ.kripkeTruthSet R V = X.val := by
      rintro ⟨X, hX⟩
      have hXT : X ∈ T := (Finset.mem_filter.mp hX).1
      have hnot : (R i).core X ∉ f := (Finset.mem_filter.mp hX).2
      rcases hTS hXT with hcore | ⟨φ, hφ, hφeq⟩
      · exact absurd hcore hnot
      · exact ⟨φ, hφ, hφeq⟩
    choose pick hpick_mem hpick_eq using hex
    let s : Finset (Formula I P) := T₂.image pick
    have hsΔ : (s : Set (Formula I P)) ⊆ Δ := by
      intro φ hφ
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hφ) with ⟨X, _, rfl⟩
      exact hpick_mem X
    obtain ⟨g, hfg, hsat⟩ := hfin s hsΔ
    have hmem_g : ∀ X ∈ T, X ∈ (g : Filter W) := by
      intro X hXT
      by_cases hcore : (R i).core X ∈ f
      · exact mem_ultrafilterRel_iff_core.mp hfg X hcore
      · let X' : {X : Set W // X ∈ T.filter (fun X ↦ (R i).core X ∉ f)} :=
          ⟨X, Finset.mem_filter.mpr ⟨hXT, hcore⟩⟩
        have hmem_s : pick X' ∈ (s : Set (Formula I P)) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem pick (Finset.mem_attach _ X'))
        have hsat_pick := hsat (pick X') hmem_s
        rw [Formula.kripkeSatisfies_ultrafilterRel_iff, hpick_eq X'] at hsat_pick
        exact hsat_pick
    have hsInter : ⋂₀ (T : Set (Set W)) ∈ (g : Filter W) :=
      (Filter.sInter_mem T.finite_toSet).mpr fun X hXT ↦ hmem_g X hXT
    exact Ultrafilter.nonempty_of_mem hsInter
  obtain ⟨g, hgS⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hfin_inter
  refine ⟨g, mem_ultrafilterRel_iff_core.mpr fun X hX ↦ hgS (Or.inl hX), fun φ hφ ↦ ?_⟩
  exact Formula.kripkeSatisfies_ultrafilterRel_iff.mpr (hgS (Or.inr ⟨φ, hφ, rfl⟩))

/-- The ultrafilter extension of any bundled Kripke frame is modally saturated with respect to any
lifted valuation `ultrafilterVal V`. -/
theorem KripkeFrame.isKripkeModallySaturated_ultrafilterExtension (F : KripkeFrame.{u, w} I)
    (V : P → Set F.World) :
    IsKripkeModallySaturated F.ultrafilterExtension.rel (ultrafilterVal V) :=
  isKripkeModallySaturated_ultrafilterRel F.rel V

end ModalEquivAndSaturation

section GeneratedSubframes

variable {I : Type u} {P : Type v} {W : Type w}

/-- A subset `U ⊆ W` is *upward closed* (a generated subframe carrier) under `R : I → SetRel W W`
if every `R i`-successor of a world in `U` remains in `U`. -/
def IsKripkeUpwardClosed (R : I → SetRel W W) (U : Set W) : Prop :=
  ∀ (i : I) ⦃w v : W⦄, w ∈ U → (w, v) ∈ R i → v ∈ U

/-- Definitional expansion of `MultiModal.IsKripkeUpwardClosed`. -/
lemma isKripkeUpwardClosed_def (R : I → SetRel W W) (U : Set W) :
    IsKripkeUpwardClosed R U = ∀ (i : I) ⦃w v : W⦄, w ∈ U → (w, v) ∈ R i → v ∈ U := by rfl

/-- Characterization of `MultiModal.IsKripkeUpwardClosed`. -/
@[simp, grind =] theorem isKripkeUpwardClosed_iff {R : I → SetRel W W} {U : Set W} :
    IsKripkeUpwardClosed R U ↔ ∀ (i : I) ⦃w v : W⦄, w ∈ U → (w, v) ∈ R i → v ∈ U := by rfl

/-- Restriction of a multimodal Kripke accessibility family `R` to a subset `U ⊆ W`. -/
def induceRel (R : I → SetRel W W) (U : Set W) : I → SetRel U U :=
  fun i ↦ {(u, v) : U × U | (u.val, v.val) ∈ R i}

/-- Definitional expansion of `MultiModal.induceRel`. -/
lemma induceRel_def (R : I → SetRel W W) (U : Set W) :
    induceRel R U = fun i ↦ {(u, v) : U × U | (u.val, v.val) ∈ R i} := by rfl

/-- Application of `MultiModal.induceRel` at a modality index `i`. -/
lemma induceRel_apply (R : I → SetRel W W) (U : Set W) (i : I) :
    induceRel R U i = {(u, v) : U × U | (u.val, v.val) ∈ R i} := by rfl

/-- Membership characterization for `MultiModal.induceRel`. -/
@[simp, grind =] theorem mem_induceRel_iff {R : I → SetRel W W} {U : Set W} {i : I} {u v : U} :
    (u, v) ∈ induceRel R U i ↔ (u.val, v.val) ∈ R i := by rfl

/-- Restriction of a valuation `V : P → Set W` to a subset `U ⊆ W`. -/
def restrictVal (U : Set W) (V : P → Set W) : P → Set U :=
  fun p ↦ Subtype.val ⁻¹' V p

/-- Definitional expansion of `MultiModal.restrictVal`. -/
lemma restrictVal_def (U : Set W) (V : P → Set W) :
    restrictVal U V = fun p ↦ Subtype.val ⁻¹' V p := by rfl

/-- Application of `MultiModal.restrictVal` at a propositional variable `p`. -/
lemma restrictVal_apply (U : Set W) (V : P → Set W) (p : P) :
    restrictVal U V p = Subtype.val ⁻¹' V p := by rfl

/-- Membership characterization for `MultiModal.restrictVal`. -/
@[simp, grind =] theorem mem_restrictVal_iff {U : Set W} {V : P → Set W} {p : P} {u : U} :
    u ∈ restrictVal U V p ↔ u.val ∈ V p := by rfl

namespace KripkeFrame

/-- The induced bundled Kripke subframe `F.induce U` on a nonempty subset `U ⊆ F.World`. -/
@[expose] def induce (F : KripkeFrame.{u, w} I) (U : Set F.World) [Nonempty U] :
    KripkeFrame.{u, w} I where
  World := U
  rel := induceRel F.rel U

/-- The world type of `F.induce U` is `U`. -/
lemma induce_world (F : KripkeFrame.{u, w} I) (U : Set F.World) [Nonempty U] :
    (F.induce U).World = U := rfl

/-- The accessibility relation family of `F.induce U` is `induceRel F.rel U`. -/
@[simp] theorem induce_rel (F : KripkeFrame.{u, w} I) (U : Set F.World) [Nonempty U] :
    (F.induce U).rel = induceRel F.rel U := rfl

end KripkeFrame

/-- For any `R`-upward closed subset `U ⊆ W`, `Subtype.val : U → W` is a Kripke bounded morphism
from `induceRel R U` to `R`. -/
theorem IsKripkeUpwardClosed.isKripkeBoundedMorphism_subtypeVal {R : I → SetRel W W} {U : Set W}
    (hU : IsKripkeUpwardClosed R U) : IsKripkeBoundedMorphism (induceRel R U) R Subtype.val :=
  ⟨fun _ _ _ h ↦ h, fun i w v hwv ↦ ⟨⟨v, hU i w.property hwv⟩, hwv, rfl⟩⟩

/-- Satisfaction in an upward-closed induced submodel agrees with satisfaction in the ambient
model. -/
theorem IsKripkeUpwardClosed.satisfies_induceRel_iff {R : I → SetRel W W} {U : Set W}
    (hU : IsKripkeUpwardClosed R U) (V : P → Set W) (u : U) (φ : Formula I P) :
    φ.KripkeSatisfies (induceRel R U) (restrictVal U V) u ↔ φ.KripkeSatisfies R V u.val :=
  (hU.isKripkeBoundedMorphism_subtypeVal).satisfies_iff V u φ

/-- Frame validity is preserved under passing to any `R`-upward closed induced subframe. -/
theorem IsKripkeUpwardClosed.validOnFrame_induceRel {R : I → SetRel W W} {U : Set W}
    (hU : IsKripkeUpwardClosed R U) {φ : Formula I P} (hφ : φ.KripkeValidOnFrame R) :
    φ.KripkeValidOnFrame (induceRel R U) := by
  intro V_U u
  let V : P → Set W := fun p ↦ Subtype.val '' V_U p
  have hres : restrictVal U V = V_U := by funext p; ext x; simp [V, mem_restrictVal_iff]
  exact hres ▸ (hU.satisfies_induceRel_iff V u φ).mpr (hφ V u.val)

/-- Frame validity on a bundled Kripke frame `F` passes to `F.induce U` when `U` is upward
closed. -/
theorem KripkeFrame.validOnFrame_induce {F : KripkeFrame.{u, w} I} {U : Set F.World} [Nonempty U]
    (hU : IsKripkeUpwardClosed F.rel U) {φ : Formula I P} (hφ : φ.KripkeValidOnFrame F.rel) :
    φ.KripkeValidOnFrame (F.induce U).rel :=
  hU.validOnFrame_induceRel hφ

/-- Logic inclusion for upward-closed induced subframes:
$\mathrm{Log}(F) \subseteq \mathrm{Log}(F|_U)$. -/
theorem KripkeFrame.logic_subset_logic_induce {F : KripkeFrame.{u, w} I} {U : Set F.World}
    [Nonempty U] (hU : IsKripkeUpwardClosed F.rel U) :
    (F.logic : Set (Formula I P)) ⊆ (F.induce U).logic :=
  fun _ hφ ↦ F.validOnFrame_induce hU hφ

end GeneratedSubframes

section DisjointUnions

variable {I : Type u} {P : Type v}

/-- Accessibility relation family on the disjoint union `Σ j : J, W j` of a family of Kripke
frames. -/
def sigmaRel {J : Type w₁} {W : J → Type w} (R : ∀ j : J, I → SetRel (W j) (W j)) :
    I → SetRel (Σ j : J, W j) (Σ j : J, W j) :=
  fun i ↦ {p : (Σ j : J, W j) × (Σ j : J, W j) |
    ∃ h : p.1.1 = p.2.1, (h ▸ p.1.2, p.2.2) ∈ R p.2.1 i}

/-- Definitional expansion of `MultiModal.sigmaRel`. -/
lemma sigmaRel_def {J : Type w₁} {W : J → Type w} (R : ∀ j : J, I → SetRel (W j) (W j)) :
    sigmaRel R = fun i ↦ {p : (Σ j : J, W j) × (Σ j : J, W j) |
      ∃ h : p.1.1 = p.2.1, (h ▸ p.1.2, p.2.2) ∈ R p.2.1 i} := by rfl

/-- Application of `MultiModal.sigmaRel` at a modality index `i`. -/
lemma sigmaRel_apply {J : Type w₁} {W : J → Type w} (R : ∀ j : J, I → SetRel (W j) (W j))
    (i : I) :
    sigmaRel R i = {p : (Σ j : J, W j) × (Σ j : J, W j) |
      ∃ h : p.1.1 = p.2.1, (h ▸ p.1.2, p.2.2) ∈ R p.2.1 i} := by rfl

/-- Membership characterization for `MultiModal.sigmaRel` on sigma constructors. -/
@[simp, grind =] theorem sigma_mk_mem_sigmaRel_iff {J : Type w₁} {W : J → Type w}
    {R : ∀ j : J, I → SetRel (W j) (W j)} {i : I} {j₁ j₂ : J} {w₁ : W j₁} {w₂ : W j₂} :
    (⟨j₁, w₁⟩, ⟨j₂, w₂⟩) ∈ sigmaRel R i ↔ ∃ h : j₁ = j₂, (h ▸ w₁, w₂) ∈ R j₂ i := by rfl

/-- Same-component membership characterization for `MultiModal.sigmaRel`. -/
theorem sigma_mk_mem_sigmaRel_same_iff {J : Type w₁} {W : J → Type w}
    {R : ∀ j : J, I → SetRel (W j) (W j)} {i : I} {j : J} {w₁ w₂ : W j} :
    (⟨j, w₁⟩, ⟨j, w₂⟩) ∈ sigmaRel R i ↔ (w₁, w₂) ∈ R j i := by simp

/-- Disjoint union valuation on `Σ j : J, W j` assembled from component valuations `V j`. -/
def sigmaVal {J : Type w₁} {W : J → Type w} (V : ∀ j : J, P → Set (W j)) :
    P → Set (Σ j : J, W j) :=
  fun p ↦ {x : Σ j : J, W j | x.2 ∈ V x.1 p}

/-- Definitional expansion of `MultiModal.sigmaVal`. -/
lemma sigmaVal_def {J : Type w₁} {W : J → Type w} (V : ∀ j : J, P → Set (W j)) :
    sigmaVal V = fun p ↦ {x : Σ j : J, W j | x.2 ∈ V x.1 p} := by rfl

/-- Application of `MultiModal.sigmaVal` at a propositional variable `p`. -/
lemma sigmaVal_apply {J : Type w₁} {W : J → Type w} (V : ∀ j : J, P → Set (W j)) (p : P) :
    sigmaVal V p = {x : Σ j : J, W j | x.2 ∈ V x.1 p} := by rfl

/-- Membership characterization for `MultiModal.sigmaVal`. -/
@[simp, grind =] theorem mem_sigmaVal_iff {J : Type w₁} {W : J → Type w}
    {V : ∀ j : J, P → Set (W j)} {p : P} {x : Σ j : J, W j} :
    x ∈ sigmaVal V p ↔ x.2 ∈ V x.1 p := by rfl

/-- Component membership characterization for `MultiModal.sigmaVal`. -/
theorem sigma_mk_mem_sigmaVal_iff {J : Type w₁} {W : J → Type w}
    {V : ∀ j : J, P → Set (W j)} {p : P} {j : J} {w : W j} :
    ⟨j, w⟩ ∈ sigmaVal V p ↔ w ∈ V j p := by rfl

namespace KripkeFrame

/-- Arbitrary disjoint union `KripkeFrame.sigma F` of a nonempty-indexed family of bundled
multimodal Kripke frames. -/
@[expose] def sigma {J : Type w₁} [Nonempty J] (F : J → KripkeFrame.{u, w} I) :
    KripkeFrame.{u, max w₁ w} I where
  World := Σ j : J, (F j).World
  nonempty := Nonempty.elim ‹Nonempty J› fun j ↦ ⟨⟨j, (F j).nonempty.some⟩⟩
  rel := sigmaRel fun j ↦ (F j).rel

/-- The world type of `KripkeFrame.sigma F` is `Σ j : J, (F j).World`. -/
lemma sigma_world {J : Type w₁} [Nonempty J] (F : J → KripkeFrame.{u, w} I) :
    (KripkeFrame.sigma F).World = Σ j : J, (F j).World := rfl

/-- The accessibility relation family of `KripkeFrame.sigma F` is `sigmaRel`. -/
@[simp] theorem sigma_rel {J : Type w₁} [Nonempty J] (F : J → KripkeFrame.{u, w} I) :
    (KripkeFrame.sigma F).rel = sigmaRel fun j ↦ (F j).rel := rfl

end KripkeFrame

/-- Each component embedding `Sigma.mk j : W j → Σ k : J, W k` is a Kripke bounded morphism into
`sigmaRel R`. -/
theorem sigmaRel_isKripkeBoundedMorphism_sigma_mk {J : Type w₁} {W : J → Type w}
    (R : ∀ j : J, I → SetRel (W j) (W j)) (j : J) :
    IsKripkeBoundedMorphism (R j) (sigmaRel R) (Sigma.mk j) := by
  refine ⟨fun i w v hwv ↦ ⟨rfl, hwv⟩, fun i w ⟨j', u⟩ h ↦ ?_⟩
  rw [sigma_mk_mem_sigmaRel_iff] at h
  obtain ⟨rfl, hu⟩ := h
  exact ⟨u, hu, rfl⟩

namespace Formula

/-- Kripke satisfaction in the disjoint union `(sigmaRel R, sigmaVal V)` at `⟨j, w⟩` coincides
with satisfaction in component `j` at `w`. -/
theorem kripkeSatisfies_sigmaRel_iff {J : Type w₁} {W : J → Type w}
    (R : ∀ j : J, I → SetRel (W j) (W j)) (V : ∀ j : J, P → Set (W j)) (j : J) (w : W j)
    (φ : Formula I P) :
    φ.KripkeSatisfies (sigmaRel R) (sigmaVal V) ⟨j, w⟩ ↔ φ.KripkeSatisfies (R j) (V j) w := by
  have hval : (fun p ↦ Sigma.mk j ⁻¹' sigmaVal V p) = V j := rfl
  exact (hval ▸ (sigmaRel_isKripkeBoundedMorphism_sigma_mk R j).satisfies_iff
    (sigmaVal V) w φ).symm

/-- Frame validity on a disjoint union `sigmaRel R` holds iff it holds on every component `R j`.
-/
theorem kripkeValidOnFrame_sigmaRel_iff {J : Type w₁} {W : J → Type w}
    (R : ∀ j : J, I → SetRel (W j) (W j)) {φ : Formula I P} :
    φ.KripkeValidOnFrame (sigmaRel R) ↔ ∀ j : J, φ.KripkeValidOnFrame (R j) := by
  refine ⟨fun h j Vj w ↦ ?_, fun h V ⟨j, w⟩ ↦ ?_⟩
  · let V : P → Set (Σ k : J, W k) := fun p ↦ Sigma.mk j '' Vj p
    have hpre : (fun p ↦ Sigma.mk j ⁻¹' V p) = Vj := by funext p; ext x; simp [V]
    have hsat := (sigmaRel_isKripkeBoundedMorphism_sigma_mk R j).satisfies_iff V w φ
    rw [hpre] at hsat
    exact hsat.mpr (h V ⟨j, w⟩)
  · exact ((sigmaRel_isKripkeBoundedMorphism_sigma_mk R j).satisfies_iff V w φ).mp
      (h j (fun p ↦ Sigma.mk j ⁻¹' V p) w)

end Formula

namespace KripkeFrame

/-- Frame validity on `KripkeFrame.sigma F` holds iff it holds on every component frame `F j`. -/
theorem validOnFrame_sigma_iff {J : Type w₁} [Nonempty J] (F : J → KripkeFrame.{u, w} I)
    {φ : Formula I P} :
    φ.KripkeValidOnFrame (KripkeFrame.sigma F).rel ↔ ∀ j : J, φ.KripkeValidOnFrame (F j).rel :=
  Formula.kripkeValidOnFrame_sigmaRel_iff (fun j ↦ (F j).rel)

/-- The frame logic of `KripkeFrame.sigma F` equals the intersection of the component logics
$\bigcap_{j \in J} \mathrm{Log}(F_j)$. -/
theorem logic_sigma_eq_iInter {J : Type w₁} [Nonempty J] (F : J → KripkeFrame.{u, w} I) :
    ((KripkeFrame.sigma F).logic : Set (Formula I P)) = ⋂ j : J, (F j).logic := by
  ext φ; simp only [KripkeFrame.mem_logic_iff, Set.mem_iInter]; exact validOnFrame_sigma_iff F

end KripkeFrame

end DisjointUnions

section NonVacuityAndSharpness

namespace Formula

/-- The Löb axiom schema $\mathrm{GL}_i(\varphi) := \Box_i(\Box_i \varphi \to \varphi) \to
\Box_i \varphi$. -/
def axiomLob {I : Type u} {P : Type v} (i : I) (φ : Formula I P) : Formula I P :=
  (box i ((box i φ).imp φ)).imp (box i φ)

/-- Definitional expansion of `Formula.axiomLob`. -/
lemma axiomLob_def {I : Type u} {P : Type v} (i : I) (φ : Formula I P) :
    axiomLob i φ = (box i ((box i φ).imp φ)).imp (box i φ) := by rfl

end Formula

/-- The unimodal Kripke frame $(\mathbb{N}, >)$ with accessibility `{(n, m) | m < n}`. -/
@[expose] def natGtKripkeFrame : KripkeFrame.{0, 0} Unit where
  World := ℕ
  nonempty := ⟨0⟩
  rel := fun _ ↦ {p : ℕ × ℕ | p.2 < p.1}

/-- The world type of `natGtKripkeFrame` is $\mathbb{N}$. -/
lemma natGtKripkeFrame_world : natGtKripkeFrame.World = ℕ := rfl

/-- The accessibility relation of `natGtKripkeFrame` is `{(n, m) | m < n}`. -/
@[simp] theorem natGtKripkeFrame_rel :
    natGtKripkeFrame.rel () = {p : ℕ × ℕ | p.2 < p.1} := rfl

/-- `natGtKripkeFrame` is converse well-founded: `(natGtKripkeFrame.rel ()).inv` is well-founded.
-/
theorem natGtKripkeFrame_inv_wellFounded : SetRel.IsWellFounded (natGtKripkeFrame.rel ()).inv :=
  Nat.lt_wfRel.wf

/-- `natGtKripkeFrame` validates every instance of the Löb axiom schema
$\Box_0(\Box_0 \varphi \to \varphi) \to \Box_0 \varphi$. -/
theorem natGtKripkeFrame_validOnFrame_axiomLob {P : Type v} (φ : Formula Unit P) :
    (Formula.axiomLob () φ).KripkeValidOnFrame natGtKripkeFrame.rel := by
  intro V n
  rw [Formula.axiomLob_def, Formula.kripkeSatisfies_imp]
  intro h
  change ∀ m : ℕ, m < n → φ.KripkeSatisfies natGtKripkeFrame.rel V m
  have h' : ∀ m : ℕ, m < n →
      (∀ k : ℕ, k < m → φ.KripkeSatisfies natGtKripkeFrame.rel V k) →
        φ.KripkeSatisfies natGtKripkeFrame.rel V m := fun m hm hbox ↦
    (Formula.kripkeSatisfies_imp.mp (Formula.kripkeSatisfies_box.mp h m hm))
      (Formula.kripkeSatisfies_box.mpr hbox)
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih => exact h' m hm fun k hk ↦ ih k hk (hk.trans hm)

/-- The ultrafilter extension of `natGtKripkeFrame` contains a non-principal ultrafilter `u`
with a reflexive self-loop `(u, u) ∈ natGtKripkeFrame.ultrafilterExtension.rel ()`. -/
theorem exists_nonprincipal_selfLoop_natGtKripkeFrame_ultrafilterExtension :
    ∃ u : Ultrafilter ℕ, (∀ n : ℕ, u ≠ pure n) ∧
      (u, u) ∈ natGtKripkeFrame.ultrafilterExtension.rel () :=
  SetRel.exists_nonprincipal_self_mem_ultrafilterExtension_gt

/-- The ultrafilter extension of `natGtKripkeFrame` refutes the Löb axiom
$\Box_0(\Box_0 p_0 \to p_0) \to \Box_0 p_0$. -/
theorem not_validOnFrame_axiomLob_natGtKripkeFrame_ultrafilterExtension :
    ¬ (Formula.axiomLob () (.var 0) : Formula Unit ℕ).KripkeValidOnFrame
      natGtKripkeFrame.ultrafilterExtension.rel := by
  obtain ⟨u, _, huu⟩ := exists_nonprincipal_selfLoop_natGtKripkeFrame_ultrafilterExtension
  intro hval
  let R : Unit → SetRel ℕ ℕ := fun _ ↦ {p : ℕ × ℕ | p.2 < p.1}
  have hval' : (Formula.axiomLob () (.var 0) : Formula Unit ℕ).KripkeValidOnFrame
      (ultrafilterRel R) := hval
  have huu' : (u, u) ∈ ultrafilterRel R () := huu
  let V : ℕ → Set (Ultrafilter ℕ) := fun _ ↦ ({u} : Set (Ultrafilter ℕ))ᶜ
  have hu := hval' V u
  rw [Formula.axiomLob_def, Formula.kripkeSatisfies_imp] at hu
  have hant : (Formula.box () ((Formula.box () (.var 0)).imp (.var 0))).KripkeSatisfies
      (ultrafilterRel R) V u := by
    simp only [Formula.kripkeSatisfies_box, Formula.kripkeSatisfies_imp,
      Formula.kripkeSatisfies_var]
    intro v _ hbox
    by_cases hvu : v = u
    · subst v; exact hbox u huu'
    · exact hvu
  have hnot : ¬ (Formula.box () (.var 0)).KripkeSatisfies (ultrafilterRel R) V u := by
    rw [Formula.kripkeSatisfies_box]
    intro hbox
    exact (Formula.kripkeSatisfies_var.mp (hbox u huu')) rfl
  exact hnot (hu hant)

/-- Sharpness witness for validity reflection: `natGtKripkeFrame.logic` is not contained in
`natGtKripkeFrame.ultrafilterExtension.logic`. -/
theorem not_logic_natGtKripkeFrame_subset_ultrafilterExtension :
    ¬ ((natGtKripkeFrame.logic : Set (Formula Unit ℕ)) ⊆
      natGtKripkeFrame.ultrafilterExtension.logic) := by
  intro hsub
  exact not_validOnFrame_axiomLob_natGtKripkeFrame_ultrafilterExtension
    (hsub (natGtKripkeFrame_validOnFrame_axiomLob (.var 0)))

/-- Non-vacuity and separation witness for `isKripkeModallySaturated_ultrafilterRel`: on
$(\mathbb{N}, <)$, the base model fails modal saturation for the family `{var p | p : ℕ}` at `0`,
whereas its ultrafilter extension is modally saturated and satisfies the whole family at
`Filter.hyperfilter ℕ` (reachable from `pure 0`). -/
theorem exists_nontrivial_isKripkeModallySaturated_ultrafilterRel :
    ∃ (W : Type) (_ : Nontrivial W) (R : Unit → SetRel W W) (V : ℕ → Set W),
      ¬ IsKripkeModallySaturated R V ∧
      IsKripkeModallySaturated (ultrafilterRel R) (ultrafilterVal V) ∧
      ∃ (w : W) (Δ : Set (Formula Unit ℕ)),
        Formula.KripkeFinitelySatisfiableIn R V {v | (w, v) ∈ R ()} Δ ∧
        ¬ Formula.KripkeSatisfiableIn R V {v | (w, v) ∈ R ()} Δ ∧
        Formula.KripkeSatisfiableIn (ultrafilterRel R) (ultrafilterVal V)
          {g | (pure w, g) ∈ ultrafilterRel R ()} Δ := by
  let R : Unit → SetRel ℕ ℕ := fun _ ↦ {p : ℕ × ℕ | p.1 < p.2}
  let V : ℕ → Set ℕ := fun p ↦ {n : ℕ | p < n}
  let Δ : Set (Formula Unit ℕ) := Set.range Formula.var
  have hfin : Formula.KripkeFinitelySatisfiableIn R V {v | (0, v) ∈ R ()} Δ := by
    intro s hs
    let m : ℕ := s.sup (fun φ ↦ match φ with | .var p => p | _ => 0)
    refine ⟨m + 1, ?_, fun φ hφ ↦ ?_⟩
    · simp only [R, Set.mem_ofPred_eq]; omega
    · rcases hs hφ with ⟨p, rfl⟩
      have hp_le : p ≤ m := Finset.le_sup (f := fun φ : Formula Unit ℕ ↦
        match φ with | .var q => q | _ => 0) hφ
      simp only [Formula.kripkeSatisfies_var, V, Set.mem_ofPred_eq]; omega
  have hnot : ¬ Formula.KripkeSatisfiableIn R V {v | (0, v) ∈ R ()} Δ := by
    rintro ⟨n, _, hn⟩
    have hn' := hn (.var n) ⟨n, rfl⟩
    simp only [Formula.kripkeSatisfies_var, V, Set.mem_ofPred_eq] at hn'
    omega
  refine ⟨ℕ, inferInstance, R, V, fun hsat ↦ hnot (hsat () 0 Δ hfin),
    isKripkeModallySaturated_ultrafilterRel R V, 0, Δ, hfin, hnot, ?_⟩
  refine ⟨Filter.hyperfilter ℕ, pure_mem_ultrafilterRel_iff.mpr ?_, fun φ hφ ↦ ?_⟩
  · have hfin0 : ({0} : Set ℕ).Finite := Set.finite_singleton 0
    refine Filter.mem_of_superset (Filter.compl_mem_hyperfilter_of_finite hfin0) fun n hn ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hn
    simp only [R, Set.mem_ofPred_eq]; omega
  · rcases hφ with ⟨p, rfl⟩
    rw [Formula.kripkeSatisfies_ultrafilterRel_iff]
    have hfinp : ((Finset.range (p + 1) : Finset ℕ) : Set ℕ).Finite := Finset.finite_toSet _
    refine Filter.mem_of_superset (Filter.compl_mem_hyperfilter_of_finite hfinp) fun n hn ↦ ?_
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at hn
    rw [Formula.kripkeTruthSet_def]; simp only [V, Set.mem_ofPred_eq]; omega

/-- Non-vacuity witness for `KripkeFrame.validOnFrame_sigma_iff`: combining the reflexive frame
$(\mathbb{N}, \le)$ and the serial irreflexive shift frame $(\mathbb{Z}, \mathrm{succ})$ yields a
disjoint union validating $\mathbf{D}$ and refuting $(\mathrm{T})$. -/
theorem exists_nontrivial_validOnFrame_sigma_iff :
    ∃ (F : Bool → KripkeFrame.{0, 0} Unit),
      (∀ b : Bool, Nontrivial (F b).World) ∧
      Nontrivial (KripkeFrame.sigma F).World ∧
      (Formula.axiomD () (.var 0) : Formula Unit ℕ).KripkeValidOnFrame (KripkeFrame.sigma F).rel ∧
      (Formula.axiomT () (.var 0) : Formula Unit ℕ).KripkeValidOnFrame (F true).rel ∧
      ¬ (Formula.axiomT () (.var 0) : Formula Unit ℕ).KripkeValidOnFrame (F false).rel ∧
      ¬ (Formula.axiomT () (.var 0) : Formula Unit ℕ).KripkeValidOnFrame
        (KripkeFrame.sigma F).rel := by
  let Ftrue : KripkeFrame.{0, 0} Unit :=
    { World := ℕ, nonempty := ⟨0⟩, rel := fun _ ↦ {p : ℕ × ℕ | p.1 ≤ p.2} }
  let Ffalse : KripkeFrame.{0, 0} Unit :=
    { World := ℤ, nonempty := ⟨0⟩, rel := fun _ ↦ {p : ℤ × ℤ | p.2 = p.1 + 1} }
  let F : Bool → KripkeFrame.{0, 0} Unit
    | true => Ftrue
    | false => Ffalse
  have hD : ∀ b : Bool, (Formula.axiomD () (.var 0) : Formula Unit ℕ).KripkeValidOnFrame
      (F b).rel := by
    intro b; rw [Formula.kripkeValidOnFrame_axiomD_iff 0]
    cases b
    · exact fun (z : ℤ) ↦ ⟨z + 1, by simp [F, Ffalse]⟩
    · exact fun (n : ℕ) ↦ ⟨n, by simp [F, Ftrue]⟩
  have hTtrue : (Formula.axiomT () (.var 0) : Formula Unit ℕ).KripkeValidOnFrame
      (F true).rel := by
    rw [Formula.kripkeValidOnFrame_axiomT_iff 0]
    exact fun (n : ℕ) ↦ by simp [F, Ftrue]
  have hTfalse : ¬ (Formula.axiomT () (.var 0) : Formula Unit ℕ).KripkeValidOnFrame
      (F false).rel := by
    rw [Formula.kripkeValidOnFrame_axiomT_iff 0]
    intro h
    have h0 : ((0 : ℤ), (0 : ℤ)) ∈ (F false).rel () := h (0 : ℤ)
    simp only [F, Ffalse, Set.mem_ofPred_eq] at h0; omega
  refine ⟨F, ?_, ?_, (KripkeFrame.validOnFrame_sigma_iff F).mpr hD, hTtrue, hTfalse, ?_⟩
  · intro b; cases b
    · exact inferInstanceAs (Nontrivial ℤ)
    · exact inferInstanceAs (Nontrivial ℕ)
  · exact ⟨⟨⟨true, (0 : ℕ)⟩, ⟨false, (0 : ℤ)⟩, by intro h; cases h⟩⟩
  · intro h; exact hTfalse ((KripkeFrame.validOnFrame_sigma_iff F).mp h false)

end NonVacuityAndSharpness

end MultiModal
