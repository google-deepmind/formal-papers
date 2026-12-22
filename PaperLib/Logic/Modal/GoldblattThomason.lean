module

public import PaperLib.Logic.Modal.PolyadicFrame
public import PaperLib.Order.BooleanAlgebra.OperatorDuality
public import Mathlib.ModelTheory.Semantics

import PaperLib.ModelTheory.Saturation.ElementaryExtension
import Mathlib.ModelTheory.LanguageMap
import Mathlib.Order.BooleanSubalgebra

/-!
# The Polyadic Goldblatt–Thomason Theorem and Sufficiency Counterpart

This module proves the Goldblatt–Thomason theorem for polyadic modal similarity types
$\tau \colon I \to \mathbb{N}$ under standard Lean axioms, following Goldblatt and Thomason,
Blackburn, de Rijke, and Venema, and Düntsch and Orłowska:

1. **Canonical frames and ultrafilter extensions (`PolyadicModal.Frame.canonical`,
   `PolyadicModal.Frame.ultrafilterExt`)**: Jónsson–Tarski canonical polyadic frames on
   `StoneSpectrum A`, ultrafilter extensions of relational frames via power-set possibility
   complex operators, basic-set truth-set intertwining, and reflection of modal frame validity
   from `F.ultrafilterExt` to `F`.
2. **Nonempty bundled frames and elementary classes
   (`FirstOrder.Language.polyadicFrameLanguage`, `PolyadicModal.NonemptyBundledFrame`,
   `PolyadicModal.Frame.toStructure`, `PolyadicModal.IsFirstOrderDefinable`)**:
   universe-polymorphic nonempty bundled $\tau$-frames, first-order relational semantics in the
   $(\tau(i) + 1)$-ary frame signature, and invariance of elementary definability under relational
   complementation via atomic-negation translation.
3. **Modal and sufficiency definability and closure properties (`PolyadicModal.IsModalDefinable`,
   `PolyadicModal.IsSufficiencyModalDefinable`, `PolyadicModal.ClosedUnderBoundedImages`,
   `PolyadicModal.ClosedUnderGeneratedSubframes`, `PolyadicModal.ClosedUnderDisjointUnions`,
   `PolyadicModal.ReflectsUltrafilterExt`)**: equivalence of sufficiency definability on nonempty
   frames with modal definability of the complementary class, and closure of modal classes under
   surjective bounded morphic images, nonempty generated subframes, nonempty indexed disjoint
   unions, and ultrafilter-extension reflection.
4. **Saturation bridge and the polyadic Goldblatt–Thomason theorem
   (`PolyadicModal.isModalDefinable_iff_goldblattThomason`,
   `PolyadicModal.isSufficiencyModalDefinable_iff_goldblattThomason_compl`)**: $\aleph_0$-saturated
   elementary extensions of predicate-expanded frames yielding surjective bounded morphisms onto
   ultrafilter extensions, Boolean subalgebra and homomorphic-image duality over `StoneSpectrum`,
   and the characterization of elementary modal and sufficiency frame classes.
5. **Examples (`PolyadicModal.binarySymmetricClass`, `PolyadicModal.finiteCarrierClass`)**:
   an elementary binary-modal class satisfying all Goldblatt–Thomason conditions jointly, and the
   class of finite-carrier frames satisfying three of the four structural conditions while failing
   disjoint-union closure and modal definability.

## Main declarations

- `FirstOrder.Language.polyadicFrameLanguage`: first-order relational language of $\tau$-frames.
- `PolyadicModal.Frame.canonical`, `PolyadicModal.Frame.ultrafilterExt`,
  `PolyadicModal.Formula.truthSet_ultrafilterExt_basicSet`,
  `PolyadicModal.Formula.ValidOnFrame.of_ultrafilterExt`: canonical frames, ultrafilter extensions,
  and reflection of modal validity.
- `PolyadicModal.NonemptyBundledFrame`, `PolyadicModal.complNonemptyClass`,
  `PolyadicModal.Frame.toStructure`, `PolyadicModal.IsFirstOrderDefinable`,
  `PolyadicModal.IsFirstOrderDefinable.complNonemptyClass`: nonempty bundled frames, first-order
  frame structures, and elementary closure under frame complementation.
- `PolyadicModal.IsModalDefinable`, `PolyadicModal.IsSufficiencyModalDefinable`,
  `PolyadicModal.isSufficiencyModalDefinable_iff_complNonemptyClass`,
  `PolyadicModal.ClosedUnderBoundedImages`, `PolyadicModal.ClosedUnderGeneratedSubframes`,
  `PolyadicModal.ClosedUnderDisjointUnions`, `PolyadicModal.ReflectsUltrafilterExt`: modal and
  sufficiency definability and Goldblatt–Thomason closure predicates.
- `PolyadicModal.isModalDefinable_iff_goldblattThomason`,
  `PolyadicModal.isSufficiencyModalDefinable_iff_goldblattThomason_compl`: the polyadic
  Goldblatt–Thomason theorem and its sufficiency counterpart.
- `PolyadicModal.binarySymmetricClass`, `PolyadicModal.finiteCarrierClass`:
  binary-symmetric and finite-carrier examples illustrating the Goldblatt–Thomason hypotheses.

## References

* Goldblatt, R. I. & Thomason, S. K. (1975), 'Axiomatic classes in propositional modal logic',
  Algebra and Logic (LNM 450), pp. 163-173 — named in docstring without full bibliographic
  reference or JSONL metadata.
* Blackburn, P., de Rijke, M., & Venema, Y. (2001), Modal Logic, Cambridge University Press
  (Sec. 3.6) — named in docstring without full bibliographic reference or JSONL metadata.
* Gargov, G., Passy, S., & Tinchev, T. (1987), 'Modal environment for Boolean speculations',
  Mathematical Logic and Its Applications, pp. 253-263 — named in docstring without full
  bibliographic reference or JSONL metadata.
* Düntsch, I. & Orłowska, E. (2001), 'Beyond modalities: sufficiency and mixed algebras',
  Relational Methods for Computer Science Applications, pp. 263-286 — named in docstring without
  full bibliographic reference or JSONL metadata.
* Ivo Düntsch, Rafał Gruszczyński, Paula Menchón, *Betweenness algebras*, arXiv:2309.00159
  (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace FirstOrder.Language

/-- First-order relational language of polyadic frames of similarity type `τ : I → ℕ`, having no
function symbols and an `(τ i + 1)`-ary relation symbol for each modal index `i : I`. -/
@[expose, reducible] def polyadicFrameLanguage {I : Type u} (τ : I → ℕ) :
    FirstOrder.Language.{0, u} where
  Functions _ := PEmpty
  Relations m := {i : I // τ i + 1 = m}

lemma polyadicFrameLanguage_def {I : Type u} (τ : I → ℕ) :
    polyadicFrameLanguage τ = ⟨fun _ ↦ PEmpty, fun m ↦ {i : I // τ i + 1 = m}⟩ := by rfl

theorem polyadicFrameLanguage_functions {I : Type u} (τ : I → ℕ) (n : ℕ) :
    (polyadicFrameLanguage τ).Functions n = PEmpty := by rfl

theorem polyadicFrameLanguage_relations {I : Type u} (τ : I → ℕ) (m : ℕ) :
    (polyadicFrameLanguage τ).Relations m = {i : I // τ i + 1 = m} := by rfl

end FirstOrder.Language

namespace PolyadicModal

/-! ### 1. Canonical Frames and Ultrafilter Extensions -/

section UltrafilterExtension
variable {I : Type u} {τ : I → ℕ} {K : Type v} {W : Type w}

/-- The canonical polyadic frame on `StoneSpectrum A` associated to an indexed family of operators
`f : ∀ i : I, (Fin (τ i) → A) → A` via `StoneSpectrum.possCanonicalRel`. -/
def Frame.canonical {A : Type*} [BooleanAlgebra A] (f : ∀ i : I, (Fin (τ i) → A) → A) :
    Frame τ (StoneSpectrum A) :=
  ⟨fun i U V ↦ StoneSpectrum.possCanonicalRel (f i) U V⟩

lemma Frame.canonical_def {A : Type*} [BooleanAlgebra A] (f : ∀ i : I, (Fin (τ i) → A) → A) :
    Frame.canonical f = ⟨fun i U V ↦ StoneSpectrum.possCanonicalRel (f i) U V⟩ := by rfl

@[simp, grind =] theorem Frame.canonical_rel {A : Type*} [BooleanAlgebra A]
    (f : ∀ i : I, (Fin (τ i) → A) → A) (i : I) (U : Fin (τ i) → StoneSpectrum A)
    (V : StoneSpectrum A) :
    (Frame.canonical f).rel i U V ↔ StoneSpectrum.possCanonicalRel (f i) U V := by rfl

/-- The ultrafilter extension of a polyadic frame `F : Frame τ W`, defined as the canonical frame
of the power-set Boolean algebra `Set W` equipped with its possibility complex operators. -/
def Frame.ultrafilterExt (F : Frame τ W) : Frame τ (StoneSpectrum (Set W)) :=
  Frame.canonical (fun i ↦ BooleanAlgebra.possComplexOp (F.rel i))

lemma Frame.ultrafilterExt_def (F : Frame τ W) :
    F.ultrafilterExt = Frame.canonical (fun i ↦ BooleanAlgebra.possComplexOp (F.rel i)) := by rfl

@[simp, grind =] theorem Frame.ultrafilterExt_rel (F : Frame τ W) (i : I)
    (U : Fin (τ i) → StoneSpectrum (Set W)) (V : StoneSpectrum (Set W)) :
    F.ultrafilterExt.rel i U V ↔
      StoneSpectrum.possCanonicalRel (BooleanAlgebra.possComplexOp (F.rel i)) U V := by rfl

private lemma setOf_exists_rel_eq_possComplexOp {α : Type*} {n : ℕ}
    (R : (Fin n → α) → α → Prop) (X : Fin n → Set α) :
    {w : α | ∃ xs : Fin n → α, (∀ j, xs j ∈ X j) ∧ R xs w} = BooleanAlgebra.possComplexOp R X := by
  ext w; simp

/-- Evaluating any polyadic possibility formula `φ` on `F.ultrafilterExt` under the clopen
valuation `k ↦ StoneSpectrum.basicSet (val k)` equals `StoneSpectrum.basicSet (φ.truthSet F val)`.
-/
theorem Formula.truthSet_ultrafilterExt_basicSet {F : Frame τ W} (val : K → Set W)
    (φ : Formula τ K) :
    φ.truthSet F.ultrafilterExt (fun k ↦ StoneSpectrum.basicSet (val k)) =
      StoneSpectrum.basicSet (φ.truthSet F val) := by
  induction φ with
  | var _ => simp
  | top => rw [Formula.truthSet_top, Formula.truthSet_top]; exact StoneSpectrum.basicSet_top.symm
  | bot => rw [Formula.truthSet_bot, Formula.truthSet_bot]; exact StoneSpectrum.basicSet_bot.symm
  | neg _ ih =>
    rw [Formula.truthSet_neg, Formula.truthSet_neg, ih]; exact (StoneSpectrum.basicSet_compl _).symm
  | and _ _ ih₁ ih₂ =>
    rw [Formula.truthSet_and, Formula.truthSet_and, ih₁, ih₂]
    exact (StoneSpectrum.basicSet_inf _ _).symm
  | or _ _ ih₁ ih₂ =>
    rw [Formula.truthSet_or, Formula.truthSet_or, ih₁, ih₂]
    exact (StoneSpectrum.basicSet_sup _ _).symm
  | dia i args ih =>
    have hrel : F.ultrafilterExt.rel i =
        StoneSpectrum.possCanonicalRel (BooleanAlgebra.possComplexOp (F.rel i)) :=
      funext fun U ↦ funext fun V ↦ propext (F.ultrafilterExt_rel i U V)
    rw [Formula.truthSet_dia, Formula.truthSet_dia, setOf_exists_rel_eq_possComplexOp,
      setOf_exists_rel_eq_possComplexOp, funext ih, hrel,
      StoneSpectrum.basicSet_apply_of_isPossibilityOp
        (BooleanAlgebra.isPossibilityOp_possComplexOp (F.rel i))]

/-- Polyadic possibility formulas reflect validity from `F.ultrafilterExt` back to `F`. -/
theorem Formula.ValidOnFrame.of_ultrafilterExt {F : Frame τ W} {φ : Formula τ K}
    (h : φ.ValidOnFrame F.ultrafilterExt) : φ.ValidOnFrame F := by
  rw [Formula.validOnFrame_iff] at h ⊢
  intro val; apply StoneSpectrum.basicSet_injective
  rw [← Formula.truthSet_ultrafilterExt_basicSet val φ, h]; exact StoneSpectrum.basicSet_top.symm

end UltrafilterExtension

/-! ### 2. Nonempty Bundled Frames, First-Order Frame Language, and Elementary Definability -/

/-- A nonempty bundled polyadic frame of similarity type `τ : I → ℕ` packages a world carrier
`Carrier : Type w`, a `Nonempty Carrier` witness, and a relational structure `Frame τ Carrier`. -/
structure NonemptyBundledFrame {I : Type u} (τ : I → ℕ) : Type (max u (w + 1)) where
  /-- Underlying world carrier of the nonempty bundled frame. -/
  Carrier : Type w
  /-- Nonemptiness witness for `Carrier`. -/
  nonempty : Nonempty Carrier
  /-- Polyadic relational frame structure on `Carrier`. -/
  toFrame : Frame τ Carrier

attribute [instance] NonemptyBundledFrame.nonempty

section NonemptyBundled
variable {I : Type u} {τ : I → ℕ}

/-- Bundle an explicit nonempty carrier `W` and polyadic frame `F : Frame τ W`. -/
@[expose] def NonemptyBundledFrame.of (W : Type w) [hW : Nonempty W] (F : Frame τ W) :
    NonemptyBundledFrame.{u, w} τ := ⟨W, hW, F⟩

lemma NonemptyBundledFrame.of_def (W : Type w) [hW : Nonempty W] (F : Frame τ W) :
    NonemptyBundledFrame.of W F = ⟨W, hW, F⟩ := by rfl

@[simp] theorem NonemptyBundledFrame.of_carrier (W : Type w) [Nonempty W] (F : Frame τ W) :
    (NonemptyBundledFrame.of W F).Carrier = W := by rfl

@[simp] theorem NonemptyBundledFrame.of_toFrame (W : Type w) [Nonempty W] (F : Frame τ W) :
    (NonemptyBundledFrame.of W F).toFrame = F := by rfl

/-- Relational complement of a nonempty bundled polyadic frame on the same carrier. -/
@[expose] def NonemptyBundledFrame.compl (B : NonemptyBundledFrame.{u, w} τ) :
    NonemptyBundledFrame.{u, w} τ := ⟨B.Carrier, B.nonempty, B.toFrame.compl⟩

lemma NonemptyBundledFrame.compl_def (B : NonemptyBundledFrame.{u, w} τ) :
    B.compl = ⟨B.Carrier, B.nonempty, B.toFrame.compl⟩ := by rfl

@[simp] theorem NonemptyBundledFrame.compl_carrier (B : NonemptyBundledFrame.{u, w} τ) :
    B.compl.Carrier = B.Carrier := by rfl

@[simp] theorem NonemptyBundledFrame.compl_toFrame (B : NonemptyBundledFrame.{u, w} τ) :
    B.compl.toFrame = B.toFrame.compl := by rfl

@[simp] theorem NonemptyBundledFrame.compl_of (W : Type w) [Nonempty W] (F : Frame τ W) :
    (NonemptyBundledFrame.of W F).compl = NonemptyBundledFrame.of W F.compl := by rfl

/-- Relational complementation on nonempty bundled frames is an involution. -/
@[simp] theorem NonemptyBundledFrame.compl_compl (B : NonemptyBundledFrame.{u, w} τ) :
    B.compl.compl = B := by cases B; simp [NonemptyBundledFrame.compl]

/-- Ultrafilter extension of a nonempty bundled polyadic frame in the same carrier universe. -/
@[expose] def NonemptyBundledFrame.ultrafilterExt (B : NonemptyBundledFrame.{u, w} τ) :
    NonemptyBundledFrame.{u, w} τ :=
  ⟨StoneSpectrum (Set B.Carrier),
    let ⟨w⟩ := B.nonempty; ⟨StoneSpectrum.principalPoint w⟩, B.toFrame.ultrafilterExt⟩

lemma NonemptyBundledFrame.ultrafilterExt_def (B : NonemptyBundledFrame.{u, w} τ) :
    B.ultrafilterExt = ⟨StoneSpectrum (Set B.Carrier),
      let ⟨w⟩ := B.nonempty; ⟨StoneSpectrum.principalPoint w⟩, B.toFrame.ultrafilterExt⟩ := by rfl

@[simp] theorem NonemptyBundledFrame.ultrafilterExt_carrier (B : NonemptyBundledFrame.{u, w} τ) :
    B.ultrafilterExt.Carrier = StoneSpectrum (Set B.Carrier) := by rfl

@[simp] theorem NonemptyBundledFrame.ultrafilterExt_toFrame (B : NonemptyBundledFrame.{u, w} τ) :
    B.ultrafilterExt.toFrame = B.toFrame.ultrafilterExt := by rfl

/-- Nonempty indexed disjoint union of a family of nonempty bundled polyadic frames. -/
@[expose] def NonemptyBundledFrame.sigma {α : Type w} [hα : Nonempty α]
    (F : α → NonemptyBundledFrame.{u, w} τ) : NonemptyBundledFrame.{u, w} τ :=
  ⟨Σ a : α, (F a).Carrier, let ⟨a⟩ := hα; let ⟨w⟩ := (F a).nonempty; ⟨⟨a, w⟩⟩,
    Frame.sigma (fun a ↦ (F a).toFrame)⟩

lemma NonemptyBundledFrame.sigma_def {α : Type w} [hα : Nonempty α]
    (F : α → NonemptyBundledFrame.{u, w} τ) :
    NonemptyBundledFrame.sigma F = ⟨Σ a : α, (F a).Carrier,
      let ⟨a⟩ := hα; let ⟨w⟩ := (F a).nonempty; ⟨⟨a, w⟩⟩,
      Frame.sigma (fun a ↦ (F a).toFrame)⟩ := by rfl

@[simp] theorem NonemptyBundledFrame.sigma_carrier {α : Type w} [Nonempty α]
    (F : α → NonemptyBundledFrame.{u, w} τ) :
    (NonemptyBundledFrame.sigma F).Carrier = (Σ a : α, (F a).Carrier) := by rfl

@[simp] theorem NonemptyBundledFrame.sigma_toFrame {α : Type w} [Nonempty α]
    (F : α → NonemptyBundledFrame.{u, w} τ) :
    (NonemptyBundledFrame.sigma F).toFrame = Frame.sigma (fun a ↦ (F a).toFrame) := by rfl

/-- Complementary class `{B | B.compl ∈ C}` of nonempty bundled polyadic frames. -/
def complNonemptyClass (C : Set (NonemptyBundledFrame.{u, w} τ)) :
    Set (NonemptyBundledFrame.{u, w} τ) := {B | B.compl ∈ C}

lemma complNonemptyClass_def (C : Set (NonemptyBundledFrame.{u, w} τ)) :
    complNonemptyClass C = {B | B.compl ∈ C} := by rfl

@[simp, grind =] theorem mem_complNonemptyClass_iff {C : Set (NonemptyBundledFrame.{u, w} τ)}
    {B : NonemptyBundledFrame.{u, w} τ} : B ∈ complNonemptyClass C ↔ B.compl ∈ C := by rfl

/-- Taking the complementary class of nonempty bundled frames twice recovers the original class. -/
@[simp] theorem complNonemptyClass_complNonemptyClass
    (C : Set (NonemptyBundledFrame.{u, w} τ)) :
    complNonemptyClass (complNonemptyClass C) = C := by ext B; simp

/-- Canonical first-order structure on `W` over `FirstOrder.Language.polyadicFrameLanguage τ`
associated to a polyadic frame `F : Frame τ W`. -/
@[instance_reducible] def Frame.toStructure {W : Type w} (F : Frame τ W) :
    (FirstOrder.Language.polyadicFrameLanguage τ).Structure W where
  funMap f _ := PEmpty.elim f
  RelMap r xs := F.rel r.val (fun j : Fin (τ r.val) ↦ xs (Fin.cast r.property (Fin.castSucc j)))
    (xs (Fin.cast r.property (Fin.last (τ r.val))))

lemma Frame.toStructure_def {W : Type w} (F : Frame τ W) :
    F.toStructure =
      { funMap := fun f _ ↦ PEmpty.elim f
        RelMap := fun r xs ↦ F.rel r.val
          (fun j : Fin (τ r.val) ↦ xs (Fin.cast r.property (Fin.castSucc j)))
          (xs (Fin.cast r.property (Fin.last (τ r.val)))) } := by rfl

/-- On `Fin.snoc ys w`, the `(τ i + 1)`-ary relation symbol `⟨i, rfl⟩` in `F.toStructure`
evaluates to `F.rel i ys w`. -/
theorem Frame.toStructure_relMap_snoc {W : Type w} (F : Frame τ W) (i : I)
    (ys : Fin (τ i) → W) (w : W) :
    @FirstOrder.Language.Structure.RelMap (FirstOrder.Language.polyadicFrameLanguage τ) W
      F.toStructure (τ i + 1) ⟨i, rfl⟩ (Fin.snoc ys w) ↔ F.rel i ys w := by
  change F.rel i (fun j ↦ @Fin.snoc _ (fun _ ↦ W) ys w (Fin.castSucc j))
      (@Fin.snoc _ (fun _ ↦ W) ys w (Fin.last (τ i))) ↔ F.rel i ys w
  simp

/-- A class `C` of nonempty bundled `τ`-frames is first-order (elementary) definable if it is the
class of models of some first-order theory in `FirstOrder.Language.polyadicFrameLanguage τ`. -/
def IsFirstOrderDefinable (C : Set (NonemptyBundledFrame.{u, w} τ)) : Prop :=
  ∃ T : (FirstOrder.Language.polyadicFrameLanguage τ).Theory,
    C = {B | @FirstOrder.Language.Theory.Model _ B.Carrier B.toFrame.toStructure T}

lemma isFirstOrderDefinable_def (C : Set (NonemptyBundledFrame.{u, w} τ)) :
    IsFirstOrderDefinable C = (∃ T : (FirstOrder.Language.polyadicFrameLanguage τ).Theory,
      C = {B | @FirstOrder.Language.Theory.Model _ B.Carrier B.toFrame.toStructure T}) := by rfl

@[grind =] theorem isFirstOrderDefinable_iff {C : Set (NonemptyBundledFrame.{u, w} τ)} :
    IsFirstOrderDefinable C ↔ ∃ T : (FirstOrder.Language.polyadicFrameLanguage τ).Theory,
      C = {B | @FirstOrder.Language.Theory.Model _ B.Carrier B.toFrame.toStructure T} := by rfl

private lemma realize_term_polyadicFrameLanguage {W : Type w}
    (S₁ S₂ : (FirstOrder.Language.polyadicFrameLanguage τ).Structure W) {β : Type*} (v : β → W)
    (t : (FirstOrder.Language.polyadicFrameLanguage τ).Term β) :
    @FirstOrder.Language.Term.realize _ W S₁ β v t =
      @FirstOrder.Language.Term.realize _ W S₂ β v t := by
  cases t with | var _ => rfl | func f _ => exact PEmpty.elim f

private def complBoundedFormula {α : Type*} :
    ∀ {n : ℕ}, (FirstOrder.Language.polyadicFrameLanguage τ).BoundedFormula α n →
      (FirstOrder.Language.polyadicFrameLanguage τ).BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => (FirstOrder.Language.BoundedFormula.rel R ts).not
  | _, .imp φ₁ φ₂ => .imp (complBoundedFormula φ₁) (complBoundedFormula φ₂)
  | _, .all φ => .all (complBoundedFormula φ)

private lemma realize_complBoundedFormula_iff {W : Type w} (F : Frame τ W) {α : Type*} {n : ℕ}
    (φ : (FirstOrder.Language.polyadicFrameLanguage τ).BoundedFormula α n)
    (v : α → W) (xs : Fin n → W) :
    @FirstOrder.Language.BoundedFormula.Realize _ W F.compl.toStructure α n
        (complBoundedFormula φ) v xs ↔
      @FirstOrder.Language.BoundedFormula.Realize _ W F.toStructure α n φ v xs := by
  let L₀ := FirstOrder.Language.polyadicFrameLanguage τ
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change @FirstOrder.Language.Term.realize L₀ W F.compl.toStructure _ (Sum.elim v xs) t₁ =
        @FirstOrder.Language.Term.realize L₀ W F.compl.toStructure _ (Sum.elim v xs) t₂ ↔ _
    rw [realize_term_polyadicFrameLanguage F.compl.toStructure F.toStructure _ t₁,
      realize_term_polyadicFrameLanguage F.compl.toStructure F.toStructure _ t₂]; rfl
  | @rel l m R ts =>
    let pts : Fin m → W := fun k ↦
      @FirstOrder.Language.Term.realize L₀ W F.toStructure (α ⊕ Fin l) (Sum.elim v xs) (ts k)
    have hts : (fun k : Fin m ↦ @FirstOrder.Language.Term.realize L₀ W F.compl.toStructure
        (α ⊕ Fin l) (Sum.elim v xs) (ts k)) = pts :=
      funext fun k ↦ realize_term_polyadicFrameLanguage F.compl.toStructure F.toStructure _ (ts k)
    change ¬ @FirstOrder.Language.Structure.RelMap L₀ W F.compl.toStructure m R
        (fun k : Fin m ↦ @FirstOrder.Language.Term.realize L₀ W F.compl.toStructure
          (α ⊕ Fin l) (Sum.elim v xs) (ts k)) ↔
      @FirstOrder.Language.Structure.RelMap L₀ W F.toStructure m R pts
    rw [hts]
    change ¬ F.compl.rel R.val (fun j ↦ pts (Fin.cast R.property (Fin.castSucc j)))
        (pts (Fin.cast R.property (Fin.last (τ R.val)))) ↔
      F.rel R.val (fun j ↦ pts (Fin.cast R.property (Fin.castSucc j)))
        (pts (Fin.cast R.property (Fin.last (τ R.val))))
    simp
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ xs) (ih₂ xs)
  | all _ ih => exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

/-- First-order definability of nonempty frame classes is preserved under `complNonemptyClass`. -/
theorem IsFirstOrderDefinable.complNonemptyClass {C : Set (NonemptyBundledFrame.{u, w} τ)}
    (hC : IsFirstOrderDefinable C) :
    IsFirstOrderDefinable (PolyadicModal.complNonemptyClass C) := by
  obtain ⟨T, rfl⟩ := hC
  refine ⟨(fun σ ↦ complBoundedFormula σ) '' T, ?_⟩
  ext B
  simp only [mem_complNonemptyClass_iff, Set.mem_ofPred_eq, FirstOrder.Language.Theory.model_iff,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun σ _ ↦ ?_
  have h := realize_complBoundedFormula_iff B.toFrame.compl σ default Fin.elim0
  rw [Frame.compl_compl] at h; exact h.symm

/-- A class `C` of nonempty frames is first-order definable iff `complNonemptyClass C` is. -/
theorem isFirstOrderDefinable_complNonemptyClass_iff
    {C : Set (NonemptyBundledFrame.{u, w} τ)} :
    IsFirstOrderDefinable (complNonemptyClass C) ↔ IsFirstOrderDefinable C :=
  ⟨fun h ↦ complNonemptyClass_complNonemptyClass C ▸ h.complNonemptyClass,
    fun h ↦ h.complNonemptyClass⟩

end NonemptyBundled

/-! ### 3. Modal Definability, Sufficiency Definability, and Closure Conditions -/

section ClosureAndDefinability
variable {I : Type u} {τ : I → ℕ}

/-- A class `C` of nonempty bundled `τ`-frames is possibility (modal) definable if some set `Φ`
of `ℕ`-variable possibility formulas defines `C`. -/
def IsModalDefinable (C : Set (NonemptyBundledFrame.{u, w} τ)) : Prop :=
  ∃ Φ : Set (Formula τ ℕ),
    C = {B : NonemptyBundledFrame.{u, w} τ | ∀ φ ∈ Φ, φ.ValidOnFrame B.toFrame}

lemma isModalDefinable_def (C : Set (NonemptyBundledFrame.{u, w} τ)) :
    IsModalDefinable C =
      (∃ Φ : Set (Formula τ ℕ),
        C = {B : NonemptyBundledFrame.{u, w} τ | ∀ φ ∈ Φ, φ.ValidOnFrame B.toFrame}) := by rfl

@[grind =] theorem isModalDefinable_iff {C : Set (NonemptyBundledFrame.{u, w} τ)} :
    IsModalDefinable C ↔
      ∃ Φ : Set (Formula τ ℕ),
        C = {B : NonemptyBundledFrame.{u, w} τ | ∀ φ ∈ Φ, φ.ValidOnFrame B.toFrame} := by rfl

/-- A class `C` of nonempty bundled `τ`-frames is sufficiency definable if some set `Ψ` of
`ℕ`-variable sufficiency formulas defines `C`. -/
def IsSufficiencyModalDefinable (C : Set (NonemptyBundledFrame.{u, w} τ)) : Prop :=
  ∃ Ψ : Set (SuffFormula τ ℕ),
    C = {B : NonemptyBundledFrame.{u, w} τ | ∀ ψ ∈ Ψ, ψ.ValidOnFrame B.toFrame}

lemma isSufficiencyModalDefinable_def (C : Set (NonemptyBundledFrame.{u, w} τ)) :
    IsSufficiencyModalDefinable C =
      (∃ Ψ : Set (SuffFormula τ ℕ),
        C = {B : NonemptyBundledFrame.{u, w} τ | ∀ ψ ∈ Ψ, ψ.ValidOnFrame B.toFrame}) := by rfl

@[grind =] theorem isSufficiencyModalDefinable_iff
    {C : Set (NonemptyBundledFrame.{u, w} τ)} :
    IsSufficiencyModalDefinable C ↔
      ∃ Ψ : Set (SuffFormula τ ℕ),
        C = {B : NonemptyBundledFrame.{u, w} τ | ∀ ψ ∈ Ψ, ψ.ValidOnFrame B.toFrame} := by rfl

/-- **Düntsch–Orłowska Equivalence on Nonempty Frames**: `C` is sufficiency definable if and only
if `complNonemptyClass C` is possibility (modal) definable. -/
theorem isSufficiencyModalDefinable_iff_complNonemptyClass
    {C : Set (NonemptyBundledFrame.{u, w} τ)} :
    IsSufficiencyModalDefinable C ↔ IsModalDefinable (complNonemptyClass C) := by
  constructor
  · rintro ⟨Ψ, rfl⟩
    refine ⟨SuffFormula.toComplFormula '' Ψ, ?_⟩
    ext B
    simp only [mem_complNonemptyClass_iff, Set.mem_ofPred_eq, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun ψ _ ↦ ?_
    change ψ.ValidOnFrame B.toFrame.compl ↔ ψ.toComplFormula.ValidOnFrame B.toFrame
    rw [SuffFormula.validOnFrame_iff_toComplFormula, Frame.compl_compl]
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Formula.toComplSuffFormula '' Φ, ?_⟩
    ext B
    have hmem : B ∈ C ↔ B.compl ∈ complNonemptyClass C := by simp
    rw [hmem, hΦ]
    simp only [Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun φ _ ↦ ?_
    change φ.ValidOnFrame B.toFrame.compl ↔ φ.toComplSuffFormula.ValidOnFrame B.toFrame
    rw [Formula.validOnFrame_iff_toComplSuffFormula, Frame.compl_compl]

/-- Dual Düntsch–Orłowska equivalence: `C` is possibility definable iff `complNonemptyClass C` is
sufficiency definable. -/
theorem isModalDefinable_iff_complNonemptyClass {C : Set (NonemptyBundledFrame.{u, w} τ)} :
    IsModalDefinable C ↔ IsSufficiencyModalDefinable (complNonemptyClass C) := by
  rw [isSufficiencyModalDefinable_iff_complNonemptyClass, complNonemptyClass_complNonemptyClass]

/-- Closure of a nonempty frame class `C` under surjective bounded morphic images. -/
def ClosedUnderBoundedImages (C : Set (NonemptyBundledFrame.{u, w} τ)) : Prop :=
  ∀ ⦃B₁ B₂ : NonemptyBundledFrame.{u, w} τ⦄ (f : B₁.Carrier → B₂.Carrier),
    Function.Surjective f → B₁.toFrame.IsBoundedMorphism B₂.toFrame f → B₁ ∈ C → B₂ ∈ C

lemma closedUnderBoundedImages_def (C : Set (NonemptyBundledFrame.{u, w} τ)) :
    ClosedUnderBoundedImages C =
      (∀ ⦃B₁ B₂ : NonemptyBundledFrame.{u, w} τ⦄ (f : B₁.Carrier → B₂.Carrier),
        Function.Surjective f → B₁.toFrame.IsBoundedMorphism B₂.toFrame f →
          B₁ ∈ C → B₂ ∈ C) := by rfl

@[simp, grind =] theorem closedUnderBoundedImages_iff {C : Set (NonemptyBundledFrame.{u, w} τ)} :
    ClosedUnderBoundedImages C ↔
      ∀ ⦃B₁ B₂ : NonemptyBundledFrame.{u, w} τ⦄ (f : B₁.Carrier → B₂.Carrier),
        Function.Surjective f → B₁.toFrame.IsBoundedMorphism B₂.toFrame f →
          B₁ ∈ C → B₂ ∈ C := by rfl

/-- Closure of a nonempty frame class `C` under nonempty generated subframes. -/
def ClosedUnderGeneratedSubframes (C : Set (NonemptyBundledFrame.{u, w} τ)) : Prop :=
  ∀ ⦃B : NonemptyBundledFrame.{u, w} τ⦄ (S : Set B.Carrier) (hS : S.Nonempty),
    B.toFrame.IsGeneratedSubframe S → B ∈ C →
      @NonemptyBundledFrame.of I τ S hS.to_subtype (B.toFrame.induce S) ∈ C

lemma closedUnderGeneratedSubframes_def (C : Set (NonemptyBundledFrame.{u, w} τ)) :
    ClosedUnderGeneratedSubframes C =
      (∀ ⦃B : NonemptyBundledFrame.{u, w} τ⦄ (S : Set B.Carrier) (hS : S.Nonempty),
        B.toFrame.IsGeneratedSubframe S → B ∈ C →
          @NonemptyBundledFrame.of I τ S hS.to_subtype (B.toFrame.induce S) ∈ C) := by rfl

@[simp, grind =] theorem closedUnderGeneratedSubframes_iff
    {C : Set (NonemptyBundledFrame.{u, w} τ)} :
    ClosedUnderGeneratedSubframes C ↔
      ∀ ⦃B : NonemptyBundledFrame.{u, w} τ⦄ (S : Set B.Carrier) (hS : S.Nonempty),
        B.toFrame.IsGeneratedSubframe S → B ∈ C →
          @NonemptyBundledFrame.of I τ S hS.to_subtype (B.toFrame.induce S) ∈ C := by rfl

/-- Closure of a nonempty frame class `C` under nonempty indexed disjoint unions. -/
def ClosedUnderDisjointUnions (C : Set (NonemptyBundledFrame.{u, w} τ)) : Prop :=
  ∀ ⦃α : Type w⦄ [Nonempty α] (F : α → NonemptyBundledFrame.{u, w} τ),
    (∀ a, F a ∈ C) → NonemptyBundledFrame.sigma F ∈ C

lemma closedUnderDisjointUnions_def (C : Set (NonemptyBundledFrame.{u, w} τ)) :
    ClosedUnderDisjointUnions C =
      (∀ ⦃α : Type w⦄ [Nonempty α] (F : α → NonemptyBundledFrame.{u, w} τ),
        (∀ a, F a ∈ C) → NonemptyBundledFrame.sigma F ∈ C) := by rfl

@[simp, grind =] theorem closedUnderDisjointUnions_iff
    {C : Set (NonemptyBundledFrame.{u, w} τ)} :
    ClosedUnderDisjointUnions C ↔
      ∀ ⦃α : Type w⦄ [Nonempty α] (F : α → NonemptyBundledFrame.{u, w} τ),
        (∀ a, F a ∈ C) → NonemptyBundledFrame.sigma F ∈ C := by rfl

/-- Reflection of ultrafilter extensions by a nonempty frame class `C`: `B.ultrafilterExt ∈ C`
implies `B ∈ C`. -/
def ReflectsUltrafilterExt (C : Set (NonemptyBundledFrame.{u, w} τ)) : Prop :=
  ∀ ⦃B : NonemptyBundledFrame.{u, w} τ⦄, B.ultrafilterExt ∈ C → B ∈ C

lemma reflectsUltrafilterExt_def (C : Set (NonemptyBundledFrame.{u, w} τ)) :
    ReflectsUltrafilterExt C =
      (∀ ⦃B : NonemptyBundledFrame.{u, w} τ⦄, B.ultrafilterExt ∈ C → B ∈ C) := by rfl

@[simp, grind =] theorem reflectsUltrafilterExt_iff {C : Set (NonemptyBundledFrame.{u, w} τ)} :
    ReflectsUltrafilterExt C ↔
      ∀ ⦃B : NonemptyBundledFrame.{u, w} τ⦄, B.ultrafilterExt ∈ C → B ∈ C := by rfl

/-- Every modal-definable class of nonempty frames is closed under surjective bounded images. -/
theorem IsModalDefinable.closedUnderBoundedImages {C : Set (NonemptyBundledFrame.{u, w} τ)}
    (hC : IsModalDefinable C) : ClosedUnderBoundedImages C := by
  obtain ⟨Φ, rfl⟩ := hC
  exact fun _ _ _ hsurj hf hB₁ φ hφ ↦ hf.validOnFrame_of_surjective hsurj (hB₁ φ hφ)

/-- Every modal-definable class of nonempty frames is closed under nonempty generated subframes. -/
theorem IsModalDefinable.closedUnderGeneratedSubframes {C : Set (NonemptyBundledFrame.{u, w} τ)}
    (hC : IsModalDefinable C) : ClosedUnderGeneratedSubframes C := by
  obtain ⟨Φ, rfl⟩ := hC
  exact fun _ _ _ hgen hB φ hφ ↦ hgen.validOnFrame_induce (hB φ hφ)

/-- Every modal-definable class of nonempty frames is closed under nonempty disjoint unions. -/
theorem IsModalDefinable.closedUnderDisjointUnions {C : Set (NonemptyBundledFrame.{u, w} τ)}
    (hC : IsModalDefinable C) : ClosedUnderDisjointUnions C := by
  obtain ⟨Φ, rfl⟩ := hC
  exact fun _ _ F hF φ hφ ↦
    (Formula.validOnFrame_sigma_iff (fun a ↦ (F a).toFrame) φ).mpr fun a ↦ hF a φ hφ

/-- Every modal-definable class of nonempty frames reflects ultrafilter extensions. -/
theorem IsModalDefinable.reflectsUltrafilterExt {C : Set (NonemptyBundledFrame.{u, w} τ)}
    (hC : IsModalDefinable C) : ReflectsUltrafilterExt C := by
  obtain ⟨Φ, rfl⟩ := hC
  exact fun _ hB φ hφ ↦ Formula.ValidOnFrame.of_ultrafilterExt (hB φ hφ)

end ClosureAndDefinability

/-! ### 4. Saturation Bridge and the Polyadic Goldblatt–Thomason Theorem -/

section SaturationBridge
open scoped FirstOrder
variable {I : Type u} {τ : I → ℕ}

private def iterAll {L : FirstOrder.Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → L.BoundedFormula α 0
  | 0, φ => φ
  | _ + 1, φ => iterAll φ.all

private lemma realize_iterAll {L : FirstOrder.Language} {M : Type*} [L.Structure M] {α : Type*} :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (v : α → M) (xs₀ : Fin 0 → M),
      (iterAll φ).Realize v xs₀ ↔ ∀ ys : Fin n → M, φ.Realize v ys
  | 0, _, _, xs₀ => ⟨fun h ys ↦ Subsingleton.elim xs₀ ys ▸ h, fun h ↦ h xs₀⟩
  | _ + 1, φ, _, _ => by
    rw [iterAll, realize_iterAll]
    simp only [FirstOrder.Language.BoundedFormula.realize_all]
    exact ⟨fun h ys ↦ Fin.snoc_init_self ys ▸ h (Fin.init ys) (ys (Fin.last _)),
      fun h zs a ↦ h (Fin.snoc zs a)⟩

private def appendFin {M : Type*} :
    ∀ {r m : ℕ}, (Fin r → M) → (Fin m → M) → (Fin (r + m) → M)
  | _, 0, ys, _ => ys
  | _, _ + 1, ys, zs => Fin.snoc (appendFin ys (Fin.init zs)) (zs (Fin.last _))

private lemma appendFin_castAdd {M : Type*} {r : ℕ} (ys : Fin r → M) :
    ∀ {m : ℕ} (zs : Fin m → M) (i : Fin r), appendFin ys zs (Fin.castAdd m i) = ys i
  | 0, _, _ => rfl
  | m + 1, zs, i => by
    have hcast : Fin.castAdd (m + 1) i = Fin.castSucc (Fin.castAdd m i) := rfl
    rw [appendFin, hcast, Fin.snoc_castSucc, appendFin_castAdd]

private lemma appendFin_natAdd {M : Type*} {r : ℕ} (ys : Fin r → M) :
    ∀ {m : ℕ} (zs : Fin m → M) (j : Fin m), appendFin ys zs (Fin.natAdd r j) = zs j
  | 0, _, j => Fin.elim0 j
  | m + 1, zs, j => by
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hlast : Fin.natAdd r (Fin.last m) = Fin.last (r + m) := rfl
      rw [appendFin, hlast]
      exact @Fin.snoc_last (r + m) (fun _ ↦ M) (zs (Fin.last m)) (appendFin ys (Fin.init zs))
    · have hcast : Fin.natAdd r (Fin.castSucc j') = Fin.castSucc (Fin.natAdd r j') := rfl
      rw [appendFin, hcast, Fin.snoc_castSucc, appendFin_natAdd, Fin.init_def]

private lemma appendFin_zero_cast {M : Type*} {m : ℕ} (ys₀ : Fin 0 → M) (zs : Fin m → M)
    (h : m = 0 + m) (j : Fin m) : appendFin ys₀ zs (Fin.cast h j) = zs j := by
  have hj : Fin.cast h j = Fin.natAdd 0 j := Fin.ext (by simp)
  rw [hj, appendFin_natAdd]

private def iterExAfter {L : FirstOrder.Language} {α : Type*} (r : ℕ) :
    ∀ {m : ℕ}, L.BoundedFormula α (r + m) → L.BoundedFormula α r
  | 0, φ => φ
  | _ + 1, φ => iterExAfter r φ.ex

private lemma realize_iterExAfter {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α : Type*} (r : ℕ) :
    ∀ {m : ℕ} (φ : L.BoundedFormula α (r + m)) (v : α → M) (ys : Fin r → M),
      (iterExAfter r φ).Realize v ys ↔ ∃ zs : Fin m → M, φ.Realize v (appendFin ys zs)
  | 0, _, _, _ => ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | _ + 1, φ, _, _ => by
    rw [iterExAfter, realize_iterExAfter]
    simp only [FirstOrder.Language.BoundedFormula.realize_ex]
    refine ⟨fun ⟨ws, a, h⟩ ↦ ⟨Fin.snoc ws a, ?_⟩,
      fun ⟨zs, h⟩ ↦ ⟨Fin.init zs, zs (Fin.last _), h⟩⟩
    simpa [appendFin] using h

private def predLang (τ : I → ℕ) (W : Type v) : FirstOrder.Language.{0, max u v} where
  Functions _ := PEmpty
  Relations m := (PLift (m = 1) × Set W) ⊕ ULift.{v} {i : I // τ i + 1 = m}

private def predRel {W : Type v} (X : Set W) : (predLang τ W).Relations 1 :=
  Sum.inl (⟨rfl⟩, X)

private def frameRel (W : Type v) (i : I) : (predLang τ W).Relations (τ i + 1) :=
  Sum.inr (ULift.up ⟨i, rfl⟩)

@[instance_reducible] private def predStruct {W : Type v} (F : Frame τ W) :
    (predLang τ W).Structure W where
  funMap f _ := PEmpty.elim f
  RelMap
    | Sum.inl (⟨hm⟩, X), xs => xs (Fin.cast hm.symm 0) ∈ X
    | Sum.inr ⟨r⟩, xs => F.rel r.val (fun j ↦ xs (Fin.cast r.property (Fin.castSucc j)))
        (xs (Fin.cast r.property (Fin.last (τ r.val))))

private def toPredLangLHom (τ : I → ℕ) (W : Type v) :
    FirstOrder.Language.polyadicFrameLanguage τ →ᴸ predLang τ W where
  onFunction _ f := PEmpty.elim f
  onRelation _ r := Sum.inr (ULift.up r)

private def predUnaryBF {W : Type v} (X : Set W) :
    (predLang τ W).BoundedFormula Empty 1 :=
  FirstOrder.Language.Relations.boundedFormula (predRel (τ := τ) X)
    (fun _ : Fin 1 ↦ FirstOrder.Language.Term.var (Sum.inr 0))

private lemma realize_predUnaryBF {W : Type v} {M : Type*} [(predLang τ W).Structure M]
    (X : Set W) (xs : Fin 1 → M) :
    (predUnaryBF (τ := τ) X).Realize default xs ↔
      FirstOrder.Language.Structure.RelMap (predRel (τ := τ) X) (fun _ : Fin 1 ↦ xs 0) := by
  simp [predUnaryBF, FirstOrder.Language.BoundedFormula.realize_rel]

private lemma fin1_snoc_default {α : Type*} (a : α) :
    (Fin.snoc (default : Fin 0 → α) a : Fin 1 → α) = fun _ ↦ a := by
  ext i; fin_cases i; rfl

private lemma transfer_forall_one {L : FirstOrder.Language} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) (φ : L.BoundedFormula Empty 1)
    (hM : ∀ y : M, φ.Realize default (fun _ : Fin 1 ↦ y)) (z : N) :
    φ.Realize default (fun _ : Fin 1 ↦ z) := by
  have hsent : M ⊨ φ.all := by
    rw [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_all]
    intro y; rw [fin1_snoc_default]; exact hM y
  have hN := (e.map_sentence φ.all).mp hsent
  rw [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_all] at hN
  simpa only [fin1_snoc_default] using hN z

/-- Model-theoretic saturation bridge: every nonempty frame `F : Frame τ W` in `Type (max u w)`
admits an elementarily equivalent nonempty frame `FStar : Frame τ WStar` in `Type (max u w)` and a
surjective bounded morphism `π : WStar → StoneSpectrum (Set W)` onto `F.ultrafilterExt`. -/
private theorem exists_surjective_boundedMorphism_ultrafilterExt
    {W : Type (max u w)} [Nonempty W] (F : Frame τ W) :
    ∃ (WStar : Type (max u w)) (_ : Nonempty WStar) (FStar : Frame τ WStar)
      (π : WStar → StoneSpectrum (Set W)),
      (∀ σ : (FirstOrder.Language.polyadicFrameLanguage τ).Sentence,
        @FirstOrder.Language.Sentence.Realize _ WStar FStar.toStructure σ ↔
          @FirstOrder.Language.Sentence.Realize _ W F.toStructure σ) ∧
      Function.Surjective π ∧ FStar.IsBoundedMorphism F.ultrafilterExt π := by
  let L := predLang τ W
  let _ : L.Structure W := predStruct F
  let WStar : Type (max u w) :=
    FirstOrder.Language.Aleph0SaturatedExtension.{0, max u w, max u w} L W
  let e : W ↪ₑ[L] WStar :=
    FirstOrder.Language.aleph0SaturatedEmbedding.{0, max u w, max u w} L W
  have hsat : L.IsLambdaSaturated WStar (Cardinal.aleph0 : Cardinal.{max u w}) :=
    FirstOrder.Language.isLambdaSaturated_aleph0SaturatedExtension.{0, max u w, max u w} L W
  let FStar : Frame τ WStar :=
    ⟨fun i xs w ↦ FirstOrder.Language.Structure.RelMap (frameRel W i) (Fin.snoc xs w)⟩
  let _ : (FirstOrder.Language.polyadicFrameLanguage τ).Structure W := F.toStructure
  let _ : (FirstOrder.Language.polyadicFrameLanguage τ).Structure WStar := FStar.toStructure
  have hexpW : (toPredLangLHom τ W).IsExpansionOn W := ⟨fun f _ ↦ PEmpty.elim f, fun _ _ ↦ rfl⟩
  have hexpStar : (toPredLangLHom τ W).IsExpansionOn WStar := by
    refine ⟨fun f _ ↦ PEmpty.elim f, fun r xs ↦ propext ?_⟩
    rcases r with ⟨i, rfl⟩
    have hxs : Fin.snoc (fun j : Fin (τ i) ↦ xs j.castSucc) (xs (Fin.last (τ i))) = xs :=
      Fin.snoc_init_self xs
    change FirstOrder.Language.Structure.RelMap (frameRel W i) xs ↔
      FirstOrder.Language.Structure.RelMap (frameRel W i)
        (Fin.snoc (fun j : Fin (τ i) ↦ xs j.castSucc) (xs (Fin.last (τ i))))
    rw [hxs]
  have helem : ∀ σ : (FirstOrder.Language.polyadicFrameLanguage τ).Sentence,
      @FirstOrder.Language.Sentence.Realize _ WStar FStar.toStructure σ ↔
        @FirstOrder.Language.Sentence.Realize _ W F.toStructure σ := fun σ ↦ by
    have h₁ := @FirstOrder.Language.LHom.realize_onSentence _ L W
      F.toStructure (predStruct F) (toPredLangLHom τ W) hexpW σ
    have h₂ := @FirstOrder.Language.LHom.realize_onSentence _ L WStar
      FStar.toStructure inferInstance (toPredLangLHom τ W) hexpStar σ
    exact h₂.symm.trans ((e.map_sentence _).symm.trans h₁)
  let holds (X : Set W) (z : WStar) : Prop :=
    FirstOrder.Language.Structure.RelMap (predRel (τ := τ) X) (fun _ : Fin 1 ↦ z)
  have htop_holds (z : WStar) : holds Set.univ z := by
    have hz := transfer_forall_one e (predUnaryBF (τ := τ) (Set.univ : Set W))
      (fun y ↦ by rw [realize_predUnaryBF]; trivial) z
    simpa [realize_predUnaryBF, holds] using hz
  have hbot_holds (z : WStar) : ¬ holds ∅ z := by
    have hz := transfer_forall_one e (predUnaryBF (τ := τ) (∅ : Set W)).not
      (fun y ↦ by
        rw [FirstOrder.Language.BoundedFormula.realize_not, realize_predUnaryBF]; exact id) z
    simpa [FirstOrder.Language.BoundedFormula.realize_not, realize_predUnaryBF, holds] using hz
  have hmono_holds {X Y : Set W} (hXY : X ⊆ Y) (z : WStar) (hX : holds X z) : holds Y z := by
    have hz := transfer_forall_one e ((predUnaryBF (τ := τ) X).imp (predUnaryBF (τ := τ) Y))
      (fun y ↦ by
        rw [FirstOrder.Language.BoundedFormula.realize_imp, realize_predUnaryBF,
          realize_predUnaryBF]
        exact fun h ↦ hXY h) z
    rw [FirstOrder.Language.BoundedFormula.realize_imp] at hz
    simpa [realize_predUnaryBF, holds] using hz (by simpa [realize_predUnaryBF, holds] using hX)
  have hinter_holds (X Y : Set W) (z : WStar) (hX : holds X z) (hY : holds Y z) :
      holds (X ∩ Y) z := by
    have hz := transfer_forall_one e
      ((predUnaryBF (τ := τ) X ⊓ predUnaryBF (τ := τ) Y).imp (predUnaryBF (τ := τ) (X ∩ Y)))
      (fun y ↦ by
        rw [FirstOrder.Language.BoundedFormula.realize_imp,
          FirstOrder.Language.BoundedFormula.realize_inf,
          realize_predUnaryBF, realize_predUnaryBF, realize_predUnaryBF]
        exact id) z
    rw [FirstOrder.Language.BoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_inf] at hz
    simpa [realize_predUnaryBF, holds] using
      hz ⟨by simpa [realize_predUnaryBF, holds] using hX,
        by simpa [realize_predUnaryBF, holds] using hY⟩
  have hcompl_holds (X : Set W) (z : WStar) : holds X z ∨ holds Xᶜ z := by
    have hz := transfer_forall_one e (predUnaryBF (τ := τ) X ⊔ predUnaryBF (τ := τ) Xᶜ)
      (fun y ↦ by
        rw [FirstOrder.Language.BoundedFormula.realize_sup, realize_predUnaryBF,
          realize_predUnaryBF]
        exact Classical.em (y ∈ X)) z
    rw [FirstOrder.Language.BoundedFormula.realize_sup] at hz
    simpa [realize_predUnaryBF, holds] using hz
  let π : WStar → StoneSpectrum (Set W) := fun z ↦
    { toPFilter := Order.IsPFilter.toPFilter <|
        Order.IsPFilter.of_def (F := {X : Set W | holds X z}) ⟨Set.univ, htop_holds z⟩
          (fun X hX Y hY ↦ ⟨X ∩ Y, hinter_holds X Y z hX hY,
            Set.inter_subset_left, Set.inter_subset_right⟩)
          (fun hXY hX ↦ hmono_holds hXY z hX)
      isPrime := Order.PFilter.IsUltrafilter.isPrime
        ⟨Order.PFilter.isProper_iff_bot_notMem.mpr (hbot_holds z), fun X ↦ hcompl_holds X z⟩ }
  have hmem_π (X : Set W) (z : WStar) : X ∈ π z ↔ holds X z := Iff.rfl
  have hsurj : Function.Surjective π := by
    intro U
    let J := ULift.{max u w} Empty
    let a0 : J → WStar := fun j ↦ Empty.elim j.down
    let p : Set (L.Formula (J ⊕ Unit)) :=
      {φ | ∃ X ∈ U, ∀ z : WStar, holds X z → φ.Realize (Sum.elim a0 (fun _ : Unit ↦ z))}
    obtain ⟨z, hz⟩ :=
      (FirstOrder.Language.isLambdaSaturated_iff_forall_isDirectedOneType.mp hsat)
        (Cardinal.mk_lt_aleph0 J) a0 p <|
      FirstOrder.Language.isDirectedOneType_iff.mpr
        ⟨⟨Set.univ, U.top_mem, fun _ _ ↦ by simp⟩,
          fun φ₁ ⟨X₁, hX₁, h₁⟩ φ₂ ⟨X₂, hX₂, h₂⟩ ↦
            ⟨X₁ ∩ X₂, U.inf_mem_iff.mpr ⟨hX₁, hX₂⟩, fun z hzX ↦
              FirstOrder.Language.Formula.realize_inf.mpr
                ⟨h₁ z (hmono_holds Set.inter_subset_left z hzX),
                  h₂ z (hmono_holds Set.inter_subset_right z hzX)⟩⟩,
          fun φ ⟨X, hX, hφ⟩ ↦ by
            obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.mp fun (he : X = ∅) ↦ by
              rw [he] at hX; exact U.bot_notMem hX
            exact ⟨e w, hφ (e w) ((e.map_rel (predRel (τ := τ) X)
              (fun _ : Fin 1 ↦ w)).mpr hw)⟩⟩
    refine ⟨z, StoneSpectrum.ext ?_⟩
    refine (Order.PFilter.eq_of_le_of_isPrime U.isPrime (π z).isPrime.isProper fun X hX ↦ ?_).symm
    let θX : L.Formula (J ⊕ Unit) := FirstOrder.Language.Relations.formula (predRel (τ := τ) X)
      (fun _ : Fin 1 ↦ FirstOrder.Language.Term.var (Sum.inr ()))
    have hθ := hz θX ⟨X, hX, fun c hc ↦ by simpa [θX, FirstOrder.Language.Formula.realize_rel]
      using hc⟩
    simpa [hmem_π, holds, θX, FirstOrder.Language.Formula.realize_rel] using hθ
  refine ⟨WStar, inferInstance, FStar, π, helem, hsurj, Frame.isBoundedMorphism_iff.mpr ⟨?_, ?_⟩⟩
  · intro i xs wStar hrel
    rw [Frame.ultrafilterExt_rel, StoneSpectrum.possCanonicalRel_iff]
    intro X hX
    let n := τ i
    let relAtom : L.BoundedFormula Empty (n + 1) :=
      FirstOrder.Language.BoundedFormula.rel (frameRel W i)
        (fun l : Fin (n + 1) ↦ FirstOrder.Language.Term.var (Sum.inr l))
    let coordsConj : L.BoundedFormula Empty (n + 1) :=
      ((List.finRange n).map fun j : Fin n ↦
        FirstOrder.Language.BoundedFormula.rel (predRel (τ := τ) (X j))
          (fun _ : Fin 1 ↦
            FirstOrder.Language.Term.var (Sum.inr (Fin.castSucc j)))).foldr (· ⊓ ·) ⊤
    let concl : L.BoundedFormula Empty (n + 1) :=
      FirstOrder.Language.BoundedFormula.rel
        (predRel (τ := τ) (BooleanAlgebra.possComplexOp (F.rel i) X))
        (fun _ : Fin 1 ↦ FirstOrder.Language.Term.var (Sum.inr (Fin.last n)))
    let σ : L.Sentence := iterAll ((relAtom ⊓ coordsConj).imp concl)
    have hW : W ⊨ σ := by
      rw [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
        realize_iterAll]
      intro zs
      rw [FirstOrder.Language.BoundedFormula.realize_imp,
        FirstOrder.Language.BoundedFormula.realize_inf,
        FirstOrder.Language.BoundedFormula.realize_foldr_inf]
      rintro ⟨hr, hc⟩
      have hrelW : F.rel i (Fin.init zs) (zs (Fin.last n)) := hr
      have hxW : ∀ j : Fin n, Fin.init zs j ∈ X j :=
        fun j ↦ hc _ (List.mem_map_of_mem (List.mem_finRange j))
      exact BooleanAlgebra.mem_possComplexOp_iff.mpr ⟨Fin.init zs, hxW, hrelW⟩
    have hS := (e.map_sentence σ).mp hW
    rw [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      realize_iterAll] at hS
    have hspec := hS (Fin.snoc xs wStar)
    rw [FirstOrder.Language.BoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_foldr_inf] at hspec
    have hprem₁ : relAtom.Realize (default : Empty → WStar) (Fin.snoc xs wStar) := hrel
    have hprem₂ : ∀ φ ∈ (List.finRange n).map (fun j : Fin n ↦
        FirstOrder.Language.BoundedFormula.rel (predRel (τ := τ) (X j))
          (fun _ : Fin 1 ↦ FirstOrder.Language.Term.var (Sum.inr (Fin.castSucc j)))),
        φ.Realize (default : Empty → WStar) (Fin.snoc xs wStar) := by
      intro φ hφ
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hφ
      change FirstOrder.Language.Structure.RelMap (predRel (τ := τ) (X j))
        (fun _ : Fin 1 ↦ @Fin.snoc n (fun _ ↦ WStar) xs wStar j.castSucc)
      simpa [hmem_π, holds] using hX j
    have hconcl : FirstOrder.Language.Structure.RelMap
        (predRel (τ := τ) (BooleanAlgebra.possComplexOp (F.rel i) X))
        (fun _ : Fin 1 ↦ @Fin.snoc n (fun _ ↦ WStar) xs wStar (Fin.last n)) :=
      hspec ⟨hprem₁, hprem₂⟩
    simpa [hmem_π, holds] using hconcl
  · intro i U wStar hrel
    let n := τ i
    suffices hstep : ∀ k : ℕ, k ≤ n →
        ∃ pref : (j : Fin n) → j.val < k → WStar,
          (∀ (j : Fin n) (hj : j.val < k), π (pref j hj) = U j) ∧
          ∀ Y : Fin n → Set W, (∀ j : Fin n, k ≤ j.val → Y j ∈ U j) →
            ∃ xs : Fin n → WStar,
              (∀ (j : Fin n) (hj : j.val < k), xs j = pref j hj) ∧
              (∀ j : Fin n, k ≤ j.val → Y j ∈ π (xs j)) ∧ FStar.rel i xs wStar by
      obtain ⟨pref, hprefU, hlast⟩ := hstep n le_rfl
      obtain ⟨xs, hxs_pref, -, hxs_rel⟩ :=
        hlast (fun _ ↦ Set.univ) (fun j hj ↦ absurd j.isLt (not_lt.mpr hj))
      exact ⟨xs, fun j ↦ (hxs_pref j j.isLt) ▸ hprefU j j.isLt, hxs_rel⟩
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j.val),
        fun j hj ↦ absurd hj (Nat.not_lt_zero j.val), fun Y hY ↦ ?_⟩
      have hcomplex : BooleanAlgebra.possComplexOp (F.rel i) Y ∈ π wStar :=
        (StoneSpectrum.possCanonicalRel_iff.mp ((F.ultrafilterExt_rel i U (π wStar)).mp hrel)) Y
          (fun j ↦ hY j (Nat.zero_le j.val))
      let relTerms : Fin (n + 1) → L.Term (Empty ⊕ Fin (1 + n)) :=
        Fin.snoc (fun j : Fin n ↦ FirstOrder.Language.Term.var (Sum.inr (Fin.natAdd 1 j)))
          (FirstOrder.Language.Term.var (Sum.inr (Fin.castAdd n 0)))
      let relBody : L.BoundedFormula Empty (1 + n) :=
        FirstOrder.Language.BoundedFormula.rel (frameRel W i) relTerms
      let coordsBody : L.BoundedFormula Empty (1 + n) :=
        ((List.finRange n).map fun j : Fin n ↦
          FirstOrder.Language.BoundedFormula.rel (predRel (τ := τ) (Y j))
            (fun _ : Fin 1 ↦
              FirstOrder.Language.Term.var (Sum.inr (Fin.natAdd 1 j)))).foldr (· ⊓ ·) ⊤
      have hterms_eval {M : Type (max u w)} [L.Structure M]
          (v : Empty → M) (y : M) (xs : Fin n → M) :
          (fun l : Fin (n + 1) ↦
            (relTerms l).realize (Sum.elim v (appendFin (fun _ : Fin 1 ↦ y) xs))) =
          Fin.snoc xs y := by
        ext l; refine Fin.lastCases ?_ (fun j ↦ ?_) l
        · simp [relTerms, appendFin_castAdd]
        · simp [relTerms, appendFin_natAdd]
      have hw := transfer_forall_one e
        ((predUnaryBF (τ := τ) (BooleanAlgebra.possComplexOp (F.rel i) Y)).imp
          (iterExAfter 1 (relBody ⊓ coordsBody)))
        (fun y ↦ by
          rw [FirstOrder.Language.BoundedFormula.realize_imp, realize_predUnaryBF,
            realize_iterExAfter]
          intro hy
          obtain ⟨xs, hxsY, hrelW⟩ := BooleanAlgebra.mem_possComplexOp_iff.mp hy
          refine ⟨xs, FirstOrder.Language.BoundedFormula.realize_inf.mpr ⟨?_, ?_⟩⟩
          · change FirstOrder.Language.Structure.RelMap (frameRel W i)
              (fun l ↦ (relTerms l).realize (Sum.elim default (appendFin (fun _ : Fin 1 ↦ y) xs)))
            rw [hterms_eval _ y xs]
            change F.rel i (fun j ↦ @Fin.snoc n (fun _ ↦ W) xs y j.castSucc)
              (@Fin.snoc n (fun _ ↦ W) xs y (Fin.last n))
            simpa using hrelW
          · rw [FirstOrder.Language.BoundedFormula.realize_foldr_inf]
            intro φ hφ
            obtain ⟨j, -, rfl⟩ := List.mem_map.mp hφ
            change appendFin (fun _ : Fin 1 ↦ y) xs (Fin.natAdd 1 j) ∈ Y j
            rw [appendFin_natAdd]; exact hxsY j) wStar
      rw [FirstOrder.Language.BoundedFormula.realize_imp, realize_predUnaryBF,
        realize_iterExAfter] at hw
      obtain ⟨xs, hxs⟩ := hw (by simpa [hmem_π, holds] using hcomplex)
      rw [FirstOrder.Language.BoundedFormula.realize_inf,
        FirstOrder.Language.BoundedFormula.realize_foldr_inf] at hxs
      have hxs1 : FirstOrder.Language.Structure.RelMap (frameRel W i) (fun l ↦
          (relTerms l).realize (Sum.elim default (appendFin (fun _ : Fin 1 ↦ wStar) xs))) := hxs.1
      rw [hterms_eval _ wStar xs] at hxs1
      refine ⟨xs, fun j hj ↦ absurd hj (Nat.not_lt_zero j.val), fun j _ ↦ ?_, hxs1⟩
      have hm : FirstOrder.Language.Structure.RelMap (predRel (τ := τ) (Y j))
          (fun _ : Fin 1 ↦ appendFin (fun _ : Fin 1 ↦ wStar) xs (Fin.natAdd 1 j)) :=
        hxs.2 _ (List.mem_map_of_mem (List.mem_finRange j))
      simpa [appendFin_natAdd, hmem_π, holds] using hm
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      obtain ⟨pref, hprefU, hIH⟩ := ih (Nat.le_of_succ_le hk)
      let jk : Fin n := ⟨k, hk_lt⟩
      let ParamIdx := ULift.{max u w} (Fin k ⊕ Unit)
      let param : ParamIdx → WStar := fun
        | ⟨Sum.inl r⟩ => pref ⟨r.val, Nat.lt_trans r.isLt hk_lt⟩ r.isLt
        | ⟨Sum.inr ()⟩ => wStar
      let goalTerms : Fin (n + 1) → L.Term ((ParamIdx ⊕ Unit) ⊕ Fin (0 + n)) :=
        Fin.snoc (fun j : Fin n ↦ FirstOrder.Language.Term.var (Sum.inr (Fin.natAdd 0 j)))
          (FirstOrder.Language.Term.var (Sum.inl (Sum.inl ⟨Sum.inr ()⟩)))
      let stepFormula (Y : Fin n → Set W) : L.Formula (ParamIdx ⊕ Unit) :=
        let eqPref : L.BoundedFormula (ParamIdx ⊕ Unit) (0 + n) :=
          ((List.finRange k).map fun r : Fin k ↦
            (FirstOrder.Language.Term.var
              (Sum.inr (Fin.natAdd 0 ⟨r.val, Nat.lt_trans r.isLt hk_lt⟩))).bdEqual
              (FirstOrder.Language.Term.var (Sum.inl (Sum.inl ⟨Sum.inl r⟩)))).foldr (· ⊓ ·) ⊤
        let eqCand : L.BoundedFormula (ParamIdx ⊕ Unit) (0 + n) :=
          (FirstOrder.Language.Term.var (Sum.inr (Fin.natAdd 0 jk))).bdEqual
            (FirstOrder.Language.Term.var (Sum.inl (Sum.inr ())))
        let coordsTail : L.BoundedFormula (ParamIdx ⊕ Unit) (0 + n) :=
          (((List.finRange n).filter fun j : Fin n ↦ decide (k ≤ j.val)).map fun j : Fin n ↦
            FirstOrder.Language.BoundedFormula.rel (predRel (τ := τ) (Y j))
              (fun _ : Fin 1 ↦
                FirstOrder.Language.Term.var (Sum.inr (Fin.natAdd 0 j)))).foldr (· ⊓ ·) ⊤
        let relGoal : L.BoundedFormula (ParamIdx ⊕ Unit) (0 + n) :=
          FirstOrder.Language.BoundedFormula.rel (frameRel W i) goalTerms
        iterExAfter 0 (eqPref ⊓ (eqCand ⊓ (coordsTail ⊓ relGoal)))
      have hreal_step (Y : Fin n → Set W) (c : WStar) :
          (stepFormula Y).Realize (Sum.elim param (fun _ : Unit ↦ c)) ↔
            ∃ xs : Fin n → WStar,
              (∀ (j : Fin n) (hj : j.val < k), xs j = pref j hj) ∧ xs jk = c ∧
              (∀ j : Fin n, k ≤ j.val → Y j ∈ π (xs j)) ∧ FStar.rel i xs wStar := by
        rw [FirstOrder.Language.Formula.Realize]
        dsimp only [stepFormula]
        rw [realize_iterExAfter]
        refine exists_congr fun xs ↦ ?_
        rw [FirstOrder.Language.BoundedFormula.realize_inf,
          FirstOrder.Language.BoundedFormula.realize_inf,
          FirstOrder.Language.BoundedFormula.realize_inf,
          FirstOrder.Language.BoundedFormula.realize_foldr_inf,
          FirstOrder.Language.BoundedFormula.realize_bdEqual,
          FirstOrder.Language.BoundedFormula.realize_foldr_inf]
        have hterms : (fun l : Fin (n + 1) ↦
            (goalTerms l).realize
              (Sum.elim (Sum.elim param (fun _ : Unit ↦ c)) (appendFin default xs))) =
            Fin.snoc xs wStar := by
          ext l; refine Fin.lastCases ?_ (fun j ↦ ?_) l
          · simp [goalTerms, param]
          · simp [goalTerms, appendFin_zero_cast]
        refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
        · refine ⟨fun h j hj ↦ ?_, ?_⟩
          · have hm := h _ (List.mem_map_of_mem (List.mem_finRange ⟨j.val, hj⟩))
            simpa [FirstOrder.Language.BoundedFormula.realize_bdEqual, appendFin_zero_cast, param]
              using hm
          · intro h φ hφ
            obtain ⟨r, -, rfl⟩ := List.mem_map.mp hφ
            rw [FirstOrder.Language.BoundedFormula.realize_bdEqual]
            change appendFin default xs (Fin.natAdd 0 ⟨r.val, Nat.lt_trans r.isLt hk_lt⟩) =
              pref ⟨r.val, Nat.lt_trans r.isLt hk_lt⟩ r.isLt
            rw [appendFin_natAdd]
            exact h ⟨r.val, Nat.lt_trans r.isLt hk_lt⟩ r.isLt
        · simp [appendFin_zero_cast]
        · refine ⟨fun h j hj ↦ ?_, ?_⟩
          · have hfilt : j ∈ (List.finRange n).filter (fun j : Fin n ↦ decide (k ≤ j.val)) :=
              List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hj⟩
            have hm : FirstOrder.Language.Structure.RelMap (predRel (τ := τ) (Y j))
                (fun _ : Fin 1 ↦ appendFin default xs (Fin.natAdd 0 j)) :=
              h _ (List.mem_map_of_mem hfilt)
            simpa [appendFin_zero_cast, hmem_π, holds] using hm
          · intro h φ hφ
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hφ
            have hj_le : k ≤ j.val := of_decide_eq_true (List.mem_filter.mp hj).2
            change FirstOrder.Language.Structure.RelMap (predRel (τ := τ) (Y j))
              (fun _ : Fin 1 ↦ appendFin default xs (Fin.natAdd 0 j))
            simpa [appendFin_zero_cast, hmem_π, holds] using h j hj_le
        · change FirstOrder.Language.Structure.RelMap (frameRel W i)
            (fun l ↦ (goalTerms l).realize
              (Sum.elim (Sum.elim param (fun _ : Unit ↦ c)) (appendFin default xs))) ↔ _
          rw [hterms]; rfl
      let ValidY (Y : Fin n → Set W) : Prop := ∀ j : Fin n, k ≤ j.val → Y j ∈ U j
      let p : Set (L.Formula (ParamIdx ⊕ Unit)) :=
        {φ | ∃ Y : Fin n → Set W, ValidY Y ∧
          ∀ c : WStar, (stepFormula Y).Realize (Sum.elim param (fun _ : Unit ↦ c)) →
            φ.Realize (Sum.elim param (fun _ : Unit ↦ c))}
      obtain ⟨c, hc⟩ :=
        (FirstOrder.Language.isLambdaSaturated_iff_forall_isDirectedOneType.mp hsat)
          (Cardinal.mk_lt_aleph0 ParamIdx) param p <|
        FirstOrder.Language.isDirectedOneType_iff.mpr
          ⟨⟨fun _ ↦ Set.univ, fun j _ ↦ (U j).top_mem, fun _ _ ↦ by simp⟩,
            fun φ₁ ⟨Y₁, hY₁, h₁⟩ φ₂ ⟨Y₂, hY₂, h₂⟩ ↦
              ⟨fun j ↦ Y₁ j ∩ Y₂ j, fun j hj ↦ (U j).inf_mem_iff.mpr ⟨hY₁ j hj, hY₂ j hj⟩,
                fun d hd ↦ by
                  obtain ⟨xs, hpref_xs, hjk_xs, htail_xs, hrel_xs⟩ := (hreal_step _ d).mp hd
                  exact FirstOrder.Language.Formula.realize_inf.mpr
                    ⟨h₁ d ((hreal_step Y₁ d).mpr ⟨xs, hpref_xs, hjk_xs,
                        fun j hj ↦ (π (xs j)).mem_of_le Set.inter_subset_left (htail_xs j hj),
                        hrel_xs⟩),
                      h₂ d ((hreal_step Y₂ d).mpr ⟨xs, hpref_xs, hjk_xs,
                        fun j hj ↦ (π (xs j)).mem_of_le Set.inter_subset_right (htail_xs j hj),
                        hrel_xs⟩)⟩⟩,
            fun φ ⟨Y, hY, hφ⟩ ↦ by
              obtain ⟨xs, hpref_xs, htail_xs, hrel_xs⟩ := hIH Y hY
              exact ⟨xs jk, hφ (xs jk) ((hreal_step Y (xs jk)).mpr
                ⟨xs, hpref_xs, rfl, htail_xs, hrel_xs⟩)⟩⟩
      have hc_all : ∀ Y : Fin n → Set W, ValidY Y →
          ∃ xs : Fin n → WStar, (∀ (j : Fin n) (hj : j.val < k), xs j = pref j hj) ∧ xs jk = c ∧
            (∀ j : Fin n, k ≤ j.val → Y j ∈ π (xs j)) ∧ FStar.rel i xs wStar := fun Y hY ↦
        (hreal_step Y c).mp (hc (stepFormula Y) ⟨Y, hY, fun _ hd ↦ hd⟩)
      have hπc : π c = U jk := by
        refine StoneSpectrum.ext ((Order.PFilter.eq_of_le_of_isPrime (U jk).isPrime
          (π c).isPrime.isProper fun X hX ↦ ?_).symm)
        classical
        let Y : Fin n → Set W := Function.update (fun _ ↦ Set.univ) jk X
        have hY : ValidY Y := fun j _ ↦ by
          by_cases hj : j = jk
          · subst hj; simpa [Y] using hX
          · dsimp only [Y]; rw [Function.update_of_ne hj]; exact (U j).top_mem
        obtain ⟨xs, -, hjk_xs, htail_xs, -⟩ := hc_all Y hY
        simpa [Y, hjk_xs] using htail_xs jk le_rfl
      let pref' : (j : Fin n) → j.val < k + 1 → WStar := fun j _ ↦
        if h : j.val < k then pref j h else c
      refine ⟨pref', fun j hj ↦ ?_, fun Z hZ ↦ ?_⟩
      · dsimp only [pref']; split_ifs with h
        · exact hprefU j h
        · have hjeq : j = jk := Fin.ext (show j.val = k by omega)
          subst hjeq; exact hπc
      · classical
        let Y : Fin n → Set W := Function.update Z jk Set.univ
        have hY : ValidY Y := fun j hj ↦ by
          by_cases hjeq : j = jk
          · subst hjeq; dsimp only [Y]; rw [Function.update_self]; exact (U jk).top_mem
          · have hne : j.val ≠ k := fun he ↦ hjeq (Fin.ext he)
            simpa [Y, hjeq] using hZ j (by omega)
        obtain ⟨xs, hpref_xs, hjk_xs, htail_xs, hrel_xs⟩ := hc_all Y hY
        refine ⟨xs, fun j hj ↦ ?_, fun j hj ↦ ?_, hrel_xs⟩
        · dsimp only [pref']; split_ifs with h
          · exact hpref_xs j h
          · have hjeq : j = jk := Fin.ext (show j.val = k by omega)
            subst hjeq; exact hjk_xs
        · have hjeq : j ≠ jk := fun he ↦ Nat.not_lt.mpr hj (he ▸ Nat.lt_succ_self k)
          simpa [Y, hjeq] using htail_xs j (Nat.le_of_succ_le hj)

private lemma iff_truthSet_eq_univ_iff {W : Type*} (F : Frame τ W) {K : Type*} (val : K → Set W)
    (φ ψ : Formula τ K) :
    (φ.iff ψ).truthSet F val = Set.univ ↔ φ.truthSet F val = ψ.truthSet F val := by
  rw [Formula.truthSet_iff]
  refine ⟨fun h ↦ ?_, fun heq ↦ by rw [heq]; ext w; simp⟩
  ext w
  have hw : w ∈ ((φ.truthSet F val)ᶜ ∪ ψ.truthSet F val) ∩
      ((ψ.truthSet F val)ᶜ ∪ φ.truthSet F val) := h ▸ trivial
  exact ⟨fun hφ ↦ hw.1.resolve_left (not_not.mpr hφ),
    fun hψ ↦ hw.2.resolve_left (not_not.mpr hψ)⟩

/-- **Polyadic Goldblatt–Thomason Theorem**: an elementary (first-order definable) class `C` of
nonempty bundled `τ`-frames in `Type (max u w)` is possibility (modal) definable if and only if it
is closed under surjective bounded morphic images, nonempty generated subframes, nonempty indexed
disjoint unions, and reflects ultrafilter extensions. -/
theorem isModalDefinable_iff_goldblattThomason
    {C : Set (NonemptyBundledFrame.{u, max u w} τ)} (hFO : IsFirstOrderDefinable C) :
    IsModalDefinable C ↔
      ClosedUnderBoundedImages C ∧ ClosedUnderGeneratedSubframes C ∧
      ClosedUnderDisjointUnions C ∧ ReflectsUltrafilterExt C := by
  refine ⟨fun hM ↦ ⟨hM.closedUnderBoundedImages, hM.closedUnderGeneratedSubframes,
    hM.closedUnderDisjointUnions, hM.reflectsUltrafilterExt⟩, ?_⟩
  rintro ⟨hImg, hSub, hDisj, hRefl⟩
  let Φ : Set (Formula τ ℕ) := {φ | ∀ B ∈ C, φ.ValidOnFrame B.toFrame}
  refine ⟨Φ, ?_⟩; ext G
  refine ⟨fun hGC φ hφ ↦ hφ G hGC, fun hGΦ ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty C with rfl | ⟨B₀, hB₀⟩
  · have hbot : (Formula.bot : Formula τ ℕ) ∈ Φ := fun _ hmem ↦ False.elim hmem
    have huniv : (Formula.bot : Formula τ ℕ).truthSet G.toFrame (fun _ ↦ ∅) = Set.univ :=
      Formula.validOnFrame_iff.mp (hGΦ .bot hbot) (fun _ ↦ ∅)
    rw [Formula.truthSet_bot] at huniv
    obtain ⟨w₀⟩ := G.nonempty
    exact False.elim (huniv ▸ trivial : w₀ ∈ (∅ : Set G.Carrier))
  · classical
    let W : Type (max u w) := G.Carrier
    let FG : Frame τ W := G.toFrame
    have hG_valid_setW (θ : Formula τ (Set W))
        (hθ : ∀ B ∈ C, θ.ValidOnFrame B.toFrame) : θ.ValidOnFrame FG := by
      obtain ⟨ψ, hψ_iff, -⟩ :=
        Formula.exists_nat_formula_validOnFrame_iff.{u, max u w, max u w} θ
      exact (hψ_iff FG).mp (hGΦ ψ fun B hBC ↦ (hψ_iff B.toFrame).mpr (hθ B hBC))
    let Idx : Type (max u w) := Formula τ (Set W)
    have _ : Nonempty Idx := ⟨.bot⟩
    have hex_comp (θ : Idx) :
        ∃ (B : NonemptyBundledFrame.{u, max u w} τ) (val : Set W → Set B.Carrier),
          B ∈ C ∧ (θ.truthSet B.toFrame val = Set.univ → ∀ B' ∈ C, θ.ValidOnFrame B'.toFrame) := by
      by_cases hall : ∀ B' ∈ C, θ.ValidOnFrame B'.toFrame
      · exact ⟨B₀, fun _ ↦ ∅, hB₀, fun _ ↦ hall⟩
      · push Not at hall; obtain ⟨B₁, hB₁, hnot⟩ := hall
        rw [Formula.validOnFrame_iff] at hnot; push Not at hnot; obtain ⟨val₁, hne⟩ := hnot
        exact ⟨B₁, val₁, hB₁, fun heq ↦ absurd heq hne⟩
    let compFrame (θ : Idx) : NonemptyBundledFrame.{u, max u w} τ := (hex_comp θ).choose
    let compVal (θ : Idx) : Set W → Set (compFrame θ).Carrier := (hex_comp θ).choose_spec.choose
    have hcomp_mem (θ : Idx) : compFrame θ ∈ C := (hex_comp θ).choose_spec.choose_spec.1
    have hcomp_refute (θ : Idx) :
        θ.truthSet (compFrame θ).toFrame (compVal θ) = Set.univ →
          ∀ B' ∈ C, θ.ValidOnFrame B'.toFrame := (hex_comp θ).choose_spec.choose_spec.2
    let DFrame : NonemptyBundledFrame.{u, max u w} τ := NonemptyBundledFrame.sigma compFrame
    have hDC : DFrame ∈ C := hDisj compFrame hcomp_mem
    let D : Type (max u w) := DFrame.Carrier
    let FD : Frame τ D := DFrame.toFrame
    let VD : Set W → Set D := fun X ↦ {p : D | p.2 ∈ compVal p.1 X}
    let evalD (θ : Formula τ (Set W)) : Set D := θ.truthSet FD VD
    let evalG (θ : Formula τ (Set W)) : Set W := θ.truthSet FG id
    have hevalD_univ_imp (θ : Formula τ (Set W)) (hu : evalD θ = Set.univ) :
        evalG θ = Set.univ := by
      have hpre : Sigma.mk θ ⁻¹' (evalD θ) = θ.truthSet (compFrame θ).toFrame (compVal θ) :=
        (Frame.isBoundedMorphism_sigmaMk (fun a ↦ (compFrame a).toFrame) θ).preimage_truthSet VD θ
      have hcomp_univ : θ.truthSet (compFrame θ).toFrame (compVal θ) = Set.univ := by
        rw [← hpre, hu]; rfl
      exact Formula.validOnFrame_iff.mp (hG_valid_setW θ (hcomp_refute θ hcomp_univ)) id
    have hevalD_eq_imp {θ₁ θ₂ : Formula τ (Set W)} (heq : evalD θ₁ = evalD θ₂) :
        evalG θ₁ = evalG θ₂ :=
      (iff_truthSet_eq_univ_iff FG id θ₁ θ₂).mp
        (hevalD_univ_imp (θ₁.iff θ₂) ((iff_truthSet_eq_univ_iff FD VD θ₁ θ₂).mpr heq))
    let A : BooleanSubalgebra (Set D) :=
      { carrier := Set.range evalD
        supClosed' := by rintro _ ⟨θ₁, rfl⟩ _ ⟨θ₂, rfl⟩; exact ⟨θ₁.or θ₂, Formula.truthSet_or ..⟩
        infClosed' := by rintro _ ⟨θ₁, rfl⟩ _ ⟨θ₂, rfl⟩; exact ⟨θ₁.and θ₂, Formula.truthSet_and ..⟩
        compl_mem' := by rintro _ ⟨θ, rfl⟩; exact ⟨θ.neg, Formula.truthSet_neg FD VD θ⟩
        bot_mem' := ⟨.bot, Formula.truthSet_bot FD VD⟩ }
    have hposs_mem (i : I) (x : Fin (τ i) → A) :
        BooleanAlgebra.possComplexOp (FD.rel i) (Subtype.val ∘ x) ∈ A := by
      choose args hargs using fun j ↦ (x j).property
      refine ⟨Formula.dia i args, ?_⟩
      dsimp [evalD]; rw [Formula.truthSet_dia, setOf_exists_rel_eq_possComplexOp, funext hargs]; rfl
    let fA (i : I) (x : Fin (τ i) → A) : A :=
      ⟨BooleanAlgebra.possComplexOp (FD.rel i) (Subtype.val ∘ x), hposs_mem i x⟩
    have hcomm_sub (i : I) (x : Fin (τ i) → A) :
        A.subtype (fA i x) = BooleanAlgebra.possComplexOp (FD.rel i) (A.subtype ∘ x) := rfl
    let qFun (a : A) : Set W := evalG a.property.choose
    have hq_spec (a : A) (θ : Formula τ (Set W)) (hθ : evalD θ = a.val) : qFun a = evalG θ :=
      hevalD_eq_imp (a.property.choose_spec.trans hθ.symm)
    let q : BoundedLatticeHom A (Set W) :=
      { toFun := qFun
        map_sup' := fun a b ↦ by
          obtain ⟨θ₁, h₁⟩ := a.property; obtain ⟨θ₂, h₂⟩ := b.property
          have hor : evalD (θ₁.or θ₂) = (a ⊔ b).val :=
            (Formula.truthSet_or FD VD θ₁ θ₂).trans (congrArg₂ (· ∪ ·) h₁ h₂)
          rw [hq_spec a θ₁ h₁, hq_spec b θ₂ h₂, hq_spec (a ⊔ b) (θ₁.or θ₂) hor]
          exact Formula.truthSet_or FG id θ₁ θ₂
        map_inf' := fun a b ↦ by
          obtain ⟨θ₁, h₁⟩ := a.property; obtain ⟨θ₂, h₂⟩ := b.property
          have hand : evalD (θ₁.and θ₂) = (a ⊓ b).val :=
            (Formula.truthSet_and FD VD θ₁ θ₂).trans (congrArg₂ (· ∩ ·) h₁ h₂)
          rw [hq_spec a θ₁ h₁, hq_spec b θ₂ h₂, hq_spec (a ⊓ b) (θ₁.and θ₂) hand]
          exact Formula.truthSet_and FG id θ₁ θ₂
        map_top' := (hq_spec ⊤ .top (Formula.truthSet_top FD VD)).trans
          (Formula.truthSet_top FG id)
        map_bot' := (hq_spec ⊥ .bot (Formula.truthSet_bot FD VD)).trans
          (Formula.truthSet_bot FG id) }
    have hq_surj : Function.Surjective q := fun X ↦
      ⟨⟨evalD (.var X), ⟨.var X, rfl⟩⟩,
        (hq_spec _ (.var X) rfl).trans (Formula.truthSet_var FG id X)⟩
    have hcomm_q (i : I) (x : Fin (τ i) → A) :
        q (fA i x) = BooleanAlgebra.possComplexOp (FG.rel i) (q ∘ x) := by
      choose args hargs using fun j ↦ (x j).property
      have hdia : evalD (Formula.dia i args) = (fA i x).val := by
        dsimp [evalD, fA]
        rw [Formula.truthSet_dia, setOf_exists_rel_eq_possComplexOp, funext hargs]; rfl
      have hq_args : (fun j ↦ evalG (args j)) = q ∘ x :=
        funext fun j ↦ (hq_spec (x j) (args j) (hargs j)).symm
      change qFun (fA i x) = _; rw [hq_spec (fA i x) (Formula.dia i args) hdia]
      dsimp [evalG]; rw [Formula.truthSet_dia, setOf_exists_rel_eq_possComplexOp, hq_args]
    obtain ⟨T, hC_eq⟩ := hFO
    obtain ⟨DStar, hDStar_ne, FDStar, πD, helemD, hπD_surj, hπD_bm⟩ :=
      exists_surjective_boundedMorphism_ultrafilterExt FD
    have hDStar_mem : NonemptyBundledFrame.of DStar FDStar ∈ C := by
      have hmodD : @FirstOrder.Language.Theory.Model _ D FD.toStructure T := by
        have hmem := hDC; rw [hC_eq] at hmem; exact hmem
      rw [hC_eq]; change @FirstOrder.Language.Theory.Model _ DStar FDStar.toStructure T
      let _ := FD.toStructure; let _ := FDStar.toStructure
      rw [FirstOrder.Language.Theory.model_iff]
      exact fun σ hσ ↦ (helemD σ).mpr (hmodD.realize_of_mem σ hσ)
    have hDUlt_mem : DFrame.ultrafilterExt ∈ C :=
      hImg (B₁ := NonemptyBundledFrame.of DStar FDStar) (B₂ := DFrame.ultrafilterExt)
        πD hπD_surj hπD_bm hDStar_mem
    let g := StoneSpectrum.comap A.subtype
    have hg_surj : Function.Surjective g :=
      (StoneSpectrum.surjective_comap_iff_injective A.subtype).mpr A.subtype_injective
    have _ : Nonempty (StoneSpectrum A) := let ⟨u₀⟩ := DFrame.ultrafilterExt.nonempty; ⟨g u₀⟩
    let BCanon : NonemptyBundledFrame.{u, max u w} τ :=
      NonemptyBundledFrame.of (StoneSpectrum A) (Frame.canonical fA)
    have hg_bm : DFrame.ultrafilterExt.toFrame.IsBoundedMorphism BCanon.toFrame g :=
      Frame.isBoundedMorphism_iff.mpr
        ⟨fun i U V h ↦ StoneSpectrum.possCanonicalRel_comap_forth A.subtype (hcomm_sub i) h,
          fun i U₀ V h ↦ StoneSpectrum.possCanonicalRel_comap_back A.subtype (hcomm_sub i)
            (BooleanAlgebra.isPossibilityOp_possComplexOp (FD.rel i)) h⟩
    have hBCanon_mem : BCanon ∈ C := hImg g hg_surj hg_bm hDUlt_mem
    let emb := StoneSpectrum.comap q
    have hemb_inj : Function.Injective emb :=
      (StoneSpectrum.injective_comap_iff_surjective q).mpr hq_surj
    let S : Set (StoneSpectrum A) := Set.range emb
    have hS_ne : S.Nonempty := let ⟨u₀⟩ := G.ultrafilterExt.nonempty; ⟨emb u₀, u₀, rfl⟩
    have hS_gen : (Frame.canonical fA).IsGeneratedSubframe S := by
      rw [Frame.isGeneratedSubframe_iff]
      rintro i U _ ⟨V, rfl⟩ hrel j
      exact StoneSpectrum.exists_comap_eq_of_possCanonicalRel_of_surjective q (hcomm_q i)
        (BooleanAlgebra.isPossibilityOp_possComplexOp (FG.rel i)) hq_surj hrel j
    let BSub : NonemptyBundledFrame.{u, max u w} τ :=
      @NonemptyBundledFrame.of I τ S hS_ne.to_subtype ((Frame.canonical fA).induce S)
    have hBSub_mem : BSub ∈ C := hSub S hS_ne hS_gen hBCanon_mem
    let eIso : FG.ultrafilterExt.Equiv ((Frame.canonical fA).induce S) :=
      { toEquiv := _root_.Equiv.ofInjective emb hemb_inj
        map_rel_iff' := fun i U V ↦ by
          rw [Frame.induce_rel, Frame.canonical_rel, Frame.ultrafilterExt_rel]
          exact StoneSpectrum.possCanonicalRel_comap_iff_of_surjective q (hcomm_q i) hq_surj }
    have hGUlt_mem : G.ultrafilterExt ∈ C :=
      hImg (B₁ := BSub) (B₂ := G.ultrafilterExt)
        eIso.symm eIso.symm.surjective eIso.symm.isBoundedMorphism hBSub_mem
    exact hRefl hGUlt_mem

/-- **Sufficiency Goldblatt–Thomason Theorem**: an elementary (first-order definable) class `C` of
nonempty bundled `τ`-frames in `Type (max u w)` is sufficiency definable if and only if its
complementary frame class `complNonemptyClass C` is closed under surjective bounded morphic images,
nonempty generated subframes, nonempty indexed disjoint unions, and reflects ultrafilter
extensions. -/
theorem isSufficiencyModalDefinable_iff_goldblattThomason_compl
    {C : Set (NonemptyBundledFrame.{u, max u w} τ)} (hFO : IsFirstOrderDefinable C) :
    IsSufficiencyModalDefinable C ↔
      ClosedUnderBoundedImages (complNonemptyClass C) ∧
      ClosedUnderGeneratedSubframes (complNonemptyClass C) ∧
      ClosedUnderDisjointUnions (complNonemptyClass C) ∧
      ReflectsUltrafilterExt (complNonemptyClass C) :=
  isSufficiencyModalDefinable_iff_complNonemptyClass.trans
    (isModalDefinable_iff_goldblattThomason hFO.complNonemptyClass)

end SaturationBridge

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

/-- Canonical binary modal similarity type `PUnit → ℕ` assigning operator arity `2` (ternary
accessibility relations). -/
@[expose, reducible] def binaryArity : PUnit.{u + 1} → ℕ := fun _ ↦ 2

/-- Class of nonempty ternary frames whose single accessibility relation is symmetric in its two
argument coordinates: `∀ x y w, R(![x, y], w) → R(![y, x], w)`. -/
def binarySymmetricClass : Set (NonemptyBundledFrame.{u, max u w} binaryArity) :=
  {B | ∀ x y w : B.Carrier,
    B.toFrame.rel PUnit.unit ![x, y] w → B.toFrame.rel PUnit.unit ![y, x] w}

@[simp, grind =] theorem mem_binarySymmetricClass_iff
    {B : NonemptyBundledFrame.{u, max u w} binaryArity} :
    B ∈ binarySymmetricClass.{u, w} ↔
      ∀ x y w : B.Carrier,
        B.toFrame.rel PUnit.unit ![x, y] w → B.toFrame.rel PUnit.unit ![y, x] w := by rfl

/-- `binarySymmetricClass` is first-order definable in `polyadicFrameLanguage binaryArity`. -/
theorem isFirstOrderDefinable_binarySymmetricClass :
    IsFirstOrderDefinable (binarySymmetricClass.{u, w}) := by
  let L₀ := FirstOrder.Language.polyadicFrameLanguage binaryArity.{u}
  let r : L₀.Relations 3 := ⟨PUnit.unit, rfl⟩
  let t0 : L₀.Term (Empty ⊕ Fin 3) := FirstOrder.Language.Term.var (Sum.inr 0)
  let t1 : L₀.Term (Empty ⊕ Fin 3) := FirstOrder.Language.Term.var (Sum.inr 1)
  let t2 : L₀.Term (Empty ⊕ Fin 3) := FirstOrder.Language.Term.var (Sum.inr 2)
  let θ : L₀.BoundedFormula Empty 3 :=
    (FirstOrder.Language.Relations.boundedFormula r ![t0, t1, t2]).imp
      (FirstOrder.Language.Relations.boundedFormula r ![t1, t0, t2])
  refine ⟨{θ.all.all.all}, ?_⟩; ext B
  let _ := B.toFrame.toStructure
  simp only [mem_binarySymmetricClass_iff, Set.mem_ofPred_eq,
    FirstOrder.Language.Theory.model_iff, Set.mem_singleton_iff, forall_eq,
    FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.realize_all]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun z ↦ ?_
  dsimp only [θ]
  rw [FirstOrder.Language.BoundedFormula.realize_imp,
    FirstOrder.Language.BoundedFormula.realize_rel,
    FirstOrder.Language.BoundedFormula.realize_rel]
  have h₁ : (fun k : Fin 3 ↦ (![t0, t1, t2] k).realize
      (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) y) z))) = ![x, y, z] := by
    ext k; fin_cases k <;> rfl
  have h₂ : (fun k : Fin 3 ↦ (![t1, t0, t2] k).realize
      (Sum.elim default (Fin.snoc (Fin.snoc (Fin.snoc default x) y) z))) = ![y, x, z] := by
    ext k; fin_cases k <;> rfl
  have hs₁ : Fin.snoc ![x, y] z = ![x, y, z] := by ext k; fin_cases k <;> rfl
  have hs₂ : Fin.snoc ![y, x] z = ![y, x, z] := by ext k; fin_cases k <;> rfl
  rw [h₁, h₂, ← hs₁, ← hs₂,
    Frame.toStructure_relMap_snoc B.toFrame PUnit.unit ![x, y] z,
    Frame.toStructure_relMap_snoc B.toFrame PUnit.unit ![y, x] z]

/-- `binarySymmetricClass` is possibility definable, axiomatized by `◇(p₀, p₁) → ◇(p₁, p₀)`. -/
theorem isModalDefinable_binarySymmetricClass :
    IsModalDefinable (binarySymmetricClass.{u, w}) := by
  let ax : Formula binaryArity.{u} ℕ :=
    (Formula.dia PUnit.unit ![.var 0, .var 1]).imp (Formula.dia PUnit.unit ![.var 1, .var 0])
  refine ⟨{ax}, ?_⟩; ext B
  simp only [mem_binarySymmetricClass_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq,
    Formula.validOnFrame_iff]
  constructor
  · intro hsym val; ext w
    rw [Formula.truthSet_imp, Formula.truthSet_dia, Formula.truthSet_dia]
    simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    by_cases hw : ∃ xs : Fin 2 → B.Carrier,
        (∀ j : Fin 2, xs j ∈ (![Formula.var 0, Formula.var 1] j).truthSet B.toFrame val) ∧
          B.toFrame.rel PUnit.unit xs w
    · obtain ⟨xs, hxs, hrel⟩ := hw
      have hxs_eq : ![xs 0, xs 1] = xs := by ext j; fin_cases j <;> rfl
      refine Or.inr ⟨![xs 1, xs 0], fun j ↦ ?_, hsym (xs 0) (xs 1) w (hxs_eq.symm ▸ hrel)⟩
      fin_cases j
      · simpa using hxs 1
      · simpa using hxs 0
    · exact Or.inl hw
  · intro hval x y w hrel
    let val : ℕ → Set B.Carrier := fun n ↦ if n = 0 then {x} else if n = 1 then {y} else ∅
    have hw : w ∈ ax.truthSet B.toFrame val := by rw [hval val]; trivial
    rw [Formula.truthSet_imp, Formula.truthSet_dia, Formula.truthSet_dia,
      Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hw
    rcases hw with hnot | ⟨xs, hxs, hrel'⟩
    · exfalso; apply hnot
      refine ⟨![x, y], fun j ↦ ?_, hrel⟩
      fin_cases j <;> simp [val]
    · have hx0 : xs 0 = y := by simpa [val] using hxs 0
      have hx1 : xs 1 = x := by simpa [val] using hxs 1
      have hxs_eq : xs = ![y, x] := by ext j; fin_cases j <;> simp [hx0, hx1]
      rwa [← hxs_eq]

/-- Non-vacuity witness for the polyadic Goldblatt–Thomason theorem: `binarySymmetricClass` is a
nonempty, proper, first-order definable, and modal-definable polyadic frame class satisfying all
four Goldblatt–Thomason closure and reflection properties jointly. -/
example :
    (binarySymmetricClass.{u, w}).Nonempty ∧
    binarySymmetricClass.{u, w} ≠ Set.univ ∧
    IsFirstOrderDefinable (binarySymmetricClass.{u, w}) ∧
    IsModalDefinable (binarySymmetricClass.{u, w}) ∧
    ClosedUnderBoundedImages (binarySymmetricClass.{u, w}) ∧
    ClosedUnderGeneratedSubframes (binarySymmetricClass.{u, w}) ∧
    ClosedUnderDisjointUnions (binarySymmetricClass.{u, w}) ∧
    ReflectsUltrafilterExt (binarySymmetricClass.{u, w}) := by
  have hFO := isFirstOrderDefinable_binarySymmetricClass.{u, w}
  have hM := isModalDefinable_binarySymmetricClass.{u, w}
  obtain ⟨hImg, hSub, hDisj, hRefl⟩ := (isModalDefinable_iff_goldblattThomason hFO).mp hM
  refine ⟨⟨NonemptyBundledFrame.of (ULift.{max u w} (Fin 2)) ⟨fun _ xs _ ↦ xs 0 ≠ xs 1⟩,
      fun _ _ _ hne ↦ Ne.symm hne⟩, ?_, hFO, hM, hImg, hSub, hDisj, hRefl⟩
  intro huniv
  let BAsym : NonemptyBundledFrame.{u, max u w} binaryArity :=
    NonemptyBundledFrame.of (ULift.{max u w} (Fin 2))
      ⟨fun _ xs _ ↦ (xs 0).down = 0 ∧ (xs 1).down = 1⟩
  have hmem : BAsym ∈ binarySymmetricClass.{u, w} := huniv ▸ trivial
  have hbad := hmem (ULift.up 0) (ULift.up 1) (ULift.up 0) ⟨rfl, rfl⟩
  exact absurd hbad.1 (by decide)

/-- Class of nonempty bundled `τ`-frames whose world carrier is finite. -/
def finiteCarrierClass {I : Type u} (τ : I → ℕ) : Set (NonemptyBundledFrame.{u, w} τ) :=
  {B | Finite B.Carrier}

@[simp, grind =] theorem mem_finiteCarrierClass_iff {I : Type u} {τ : I → ℕ}
    {B : NonemptyBundledFrame.{u, w} τ} :
    B ∈ finiteCarrierClass.{u, w} τ ↔ Finite B.Carrier := by rfl

/-- Sharpness witness for the Goldblatt–Thomason closure conditions: for every similarity type
`τ : I → ℕ`, `finiteCarrierClass τ` is closed under surjective bounded morphic images, nonempty
generated subframes, and reflects ultrafilter extensions, yet fails closure under nonempty
disjoint unions and is not modal definable. -/
theorem finiteCarrierClass_sharpness {I : Type u} (τ : I → ℕ) :
    ClosedUnderBoundedImages (finiteCarrierClass.{u, w} τ) ∧
    ClosedUnderGeneratedSubframes (finiteCarrierClass.{u, w} τ) ∧
    ReflectsUltrafilterExt (finiteCarrierClass.{u, w} τ) ∧
    ¬ ClosedUnderDisjointUnions (finiteCarrierClass.{u, w} τ) ∧
    ¬ IsModalDefinable (finiteCarrierClass.{u, w} τ) := by
  have hDisj : ¬ ClosedUnderDisjointUnions (finiteCarrierClass.{u, w} τ) := by
    intro hD
    let F : ULift.{w} ℕ → NonemptyBundledFrame.{u, w} τ := fun _ ↦
      NonemptyBundledFrame.of (ULift.{w} Unit) ⟨fun _ _ _ ↦ False⟩
    have hF : ∀ a : ULift.{w} ℕ, F a ∈ finiteCarrierClass.{u, w} τ := fun _ ↦
      mem_finiteCarrierClass_iff.mpr (inferInstanceAs (Finite (ULift.{w} Unit)))
    have hfinSig : Finite (Σ a : ULift.{w} ℕ, (F a).Carrier) :=
      mem_finiteCarrierClass_iff.mp (hD F hF)
    have hinj : Function.Injective
        (fun n : ℕ ↦ (⟨ULift.up n, ULift.up ()⟩ : Σ a : ULift.{w} ℕ, (F a).Carrier)) := by
      intro m n h; injection h with h'; exact ULift.up.inj h'
    have _ : Finite ℕ := @Finite.of_injective _ _ hfinSig _ hinj
    exact not_finite ℕ
  refine ⟨fun _ _ f hsurj _ hfin ↦ mem_finiteCarrierClass_iff.mpr
      (@Finite.of_surjective _ _ (mem_finiteCarrierClass_iff.mp hfin) f hsurj),
    fun B S _ _ hfin ↦ by
      rw [mem_finiteCarrierClass_iff] at hfin ⊢; exact @Subtype.finite B.Carrier hfin (· ∈ S),
    fun B hult ↦ mem_finiteCarrierClass_iff.mpr
      (@Finite.of_injective _ _ (mem_finiteCarrierClass_iff.mp hult) _
        (StoneSpectrum.principalPoint_injective B.Carrier)),
    hDisj, fun hM ↦ hDisj hM.closedUnderDisjointUnions⟩

end PolyadicModal
