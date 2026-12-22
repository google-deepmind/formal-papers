module

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Fintype.Basic

/-!
# Polyadic Modal Frames, Sufficiency Operators, and Complement Duality

This module develops the relational frame theory of polyadic modal logic for an arbitrary
similarity type $\tau \colon I \to \mathbb{N}$ under standard Lean axioms, following classical
algebraic and relational treatments (Gargov, Passy, and Tinchev; Blackburn, de Rijke, and Venema;
Düntsch and Orłowska):

1. **Polyadic frames and complementary frame classes (`PolyadicModal.Frame`,
   `PolyadicModal.BundledFrame`)**: relational frames equipping a carrier $W$ with an
   $(\tau(i) + 1)$-ary relation $R_i \subseteq W^{\tau(i)} \times W$ for each modal index
   $i \in I$, involutive relational complementation $F^{\mathrm{c}}$, universe-polymorphic bundled
   frames, and complementary frame classes $\mathrm{complClass}(\mathcal{C})$.
2. **Morphisms, generated subframes, and disjoint unions (`PolyadicModal.Frame.Equiv`,
   `PolyadicModal.Frame.IsBoundedMorphism`, `PolyadicModal.Frame.IsCoBoundedMorphism`,
   `PolyadicModal.Frame.IsGeneratedSubframe`, `PolyadicModal.Frame.sigma`)**: frame isomorphisms,
   polyadic bounded and co-bounded morphisms, equivalence between co-bounded morphisms on $F$ and
   bounded morphisms on $F^{\mathrm{c}}$, characterization of generated subframes via boundedness
   of the subtype inclusion, and indexed disjoint unions $\bigsqcup_{a \in \alpha} F_a$.
3. **Polyadic possibility and sufficiency languages (`PolyadicModal.Formula`,
   `PolyadicModal.SuffFormula`)**: propositional syntax and Tarskian truth-set semantics for
   $\tau(i)$-ary possibility operators $\Diamond_i$ and window/sufficiency operators
   $[\![ \cdot ]\!]_{i}$, variable renaming and finite-variable reduction from arbitrary variable
   types $K$ to $\mathbb{N}$, preservation of validity along surjective bounded/co-bounded
   morphisms, generated subframes, and disjoint unions, and mutual syntactic translations
   identifying sufficiency semantics on $F$ with possibility semantics on $F^{\mathrm{c}}$.
4. **Definability equivalence and strict separation (`PolyadicModal.IsPossibilityDefinable`,
   `PolyadicModal.IsSufficiencyDefinable`)**: the Düntsch--Orłowska theorem equating sufficiency
   definability of $\mathcal{C}$ with possibility definability of
   $\mathrm{complClass}(\mathcal{C})$, Goldblatt--Thomason closure conditions, and strict
   incomparability witnessed by unary reflexive and irreflexive frame classes.

## Main declarations

- `PolyadicModal.Frame`, `PolyadicModal.Frame.compl`, `PolyadicModal.BundledFrame`,
  `PolyadicModal.complClass`: polyadic frames, relational complements, bundled frames, and
  complementary frame classes.
- `PolyadicModal.Frame.Equiv`, `PolyadicModal.Frame.IsBoundedMorphism`,
  `PolyadicModal.Frame.IsCoBoundedMorphism`, `PolyadicModal.Frame.IsGeneratedSubframe`,
  `PolyadicModal.Frame.induce`, `PolyadicModal.Frame.sigma`: frame equivalences, bounded and
  co-bounded morphisms, generated subframes, induced subframes, and indexed disjoint unions.
- `PolyadicModal.Formula`, `PolyadicModal.Formula.truthSet`, `PolyadicModal.Formula.ValidOnFrame`,
  `PolyadicModal.Formula.mapVars`, `PolyadicModal.Formula.varList`,
  `PolyadicModal.Formula.exists_nat_formula_validOnFrame_iff`: polyadic possibility formulas,
  frame semantics, variable renaming, and reduction to $\mathbb{N}$-indexed variables.
- `PolyadicModal.Frame.IsBoundedMorphism.preimage_truthSet`,
  `PolyadicModal.Frame.IsBoundedMorphism.validOnFrame_of_surjective`,
  `PolyadicModal.Frame.IsGeneratedSubframe.validOnFrame_induce`,
  `PolyadicModal.Formula.validOnFrame_sigma_iff`: preservation of possibility validity.
- `PolyadicModal.SuffFormula`, `PolyadicModal.SuffFormula.toComplFormula`,
  `PolyadicModal.Formula.toComplSuffFormula`,
  `PolyadicModal.SuffFormula.truthSet_toComplFormula`,
  `PolyadicModal.Formula.truthSet_toComplSuffFormula`: polyadic sufficiency formulas and exact
  syntactic duality over complementary frames.
- `PolyadicModal.IsPossibilityDefinable`, `PolyadicModal.IsSufficiencyDefinable`,
  `PolyadicModal.isSufficiencyDefinable_iff_complClass`,
  `PolyadicModal.isPossibilityDefinable_reflexiveClass`,
  `PolyadicModal.not_isSufficiencyDefinable_reflexiveClass`: frame-class definability,
  complement equivalence, closure properties, and strict separation witnesses.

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

namespace PolyadicModal

universe u v v₁ v₂ w w₁ w₂ w₃

/-! ### 1. Polyadic Frames, Complements, and Bundled Frame Classes -/

/-- A polyadic relational frame of similarity type `τ : I → ℕ` on a carrier `W` assigns to each
modal index `i : I` an accessibility relation relating argument tuples `Fin (τ i) → W` to target
worlds `W`. -/
inductive Frame {I : Type u} (τ : I → ℕ) (W : Type w) : Type (max u w)
  /-- Build a polyadic frame from its family of `(τ i + 1)`-ary accessibility relations. -/
  | mk (rel : ∀ i : I, (Fin (τ i) → W) → W → Prop)

/-- The `(τ i + 1)`-ary accessibility relation associated with modal index `i`. -/
@[expose] def Frame.rel {I : Type u} {τ : I → ℕ} {W : Type w} :
    Frame τ W → ∀ i : I, (Fin (τ i) → W) → W → Prop
  | .mk r => r

/-- Projection simplification for `Frame.rel` on `Frame.mk`. -/
@[simp] theorem Frame.rel_mk {I : Type u} {τ : I → ℕ} {W : Type w}
    (r : ∀ i : I, (Fin (τ i) → W) → W → Prop) : (Frame.mk r).rel = r := rfl

/-- Extensionality for polyadic frames: two frames are equal iff their relations coincide. -/
@[ext] theorem Frame.ext {I : Type u} {τ : I → ℕ} {W : Type w} {F₁ F₂ : Frame τ W}
    (h : ∀ i xs w, F₁.rel i xs w ↔ F₂.rel i xs w) : F₁ = F₂ := by
  cases F₁; cases F₂; congr; funext i xs w; exact propext (h i xs w)

section FrameCompl
variable {I : Type u} {τ : I → ℕ} {W : Type w}

/-- The complementary polyadic frame negating each accessibility relation of `F` pointwise. -/
def Frame.compl (F : Frame τ W) : Frame τ W := ⟨fun i xs w ↦ ¬ F.rel i xs w⟩

lemma Frame.compl_def (F : Frame τ W) : F.compl = ⟨fun i xs w ↦ ¬ F.rel i xs w⟩ := (rfl)

@[simp, grind =] theorem Frame.compl_rel (F : Frame τ W) (i : I) (xs : Fin (τ i) → W) (w : W) :
    F.compl.rel i xs w ↔ ¬ F.rel i xs w := Iff.rfl

/-- Relational complementation on polyadic frames is an involution. -/
@[simp] theorem Frame.compl_compl (F : Frame τ W) : F.compl.compl = F := by ext i xs w; simp
end FrameCompl

/-- A bundled polyadic frame of similarity type `τ` packages a carrier type `Carrier : Type w`
with a polyadic frame structure `Frame τ Carrier`. -/
structure BundledFrame {I : Type u} (τ : I → ℕ) : Type (max u (w + 1)) where
  /-- Underlying world carrier of the bundled frame. -/
  Carrier : Type w
  /-- Polyadic relational structure on `Carrier`. -/
  toFrame : Frame τ Carrier

section Bundled
variable {I : Type u} {τ : I → ℕ}

/-- Bundle an explicit carrier type `W` and polyadic frame `F : Frame τ W`. -/
@[expose] def BundledFrame.of (W : Type w) (F : Frame τ W) : BundledFrame.{u, w} τ := ⟨W, F⟩

lemma BundledFrame.of_def (W : Type w) (F : Frame τ W) : BundledFrame.of W F = ⟨W, F⟩ := (rfl)

@[simp] theorem BundledFrame.of_carrier (W : Type w) (F : Frame τ W) :
    (BundledFrame.of W F).Carrier = W := (rfl)

@[simp] theorem BundledFrame.of_toFrame (W : Type w) (F : Frame τ W) :
    (BundledFrame.of W F).toFrame = F := (rfl)

/-- Complementary bundled frame preserving the carrier and complementing each relation. -/
@[expose] def BundledFrame.compl (B : BundledFrame.{u, w} τ) : BundledFrame.{u, w} τ :=
  ⟨B.Carrier, B.toFrame.compl⟩

lemma BundledFrame.compl_def (B : BundledFrame.{u, w} τ) :
    B.compl = ⟨B.Carrier, B.toFrame.compl⟩ := (rfl)

@[simp] theorem BundledFrame.compl_carrier (B : BundledFrame.{u, w} τ) :
    B.compl.Carrier = B.Carrier := (rfl)

@[simp] theorem BundledFrame.compl_toFrame (B : BundledFrame.{u, w} τ) :
    B.compl.toFrame = B.toFrame.compl := (rfl)

@[simp] theorem BundledFrame.compl_of (W : Type w) (F : Frame τ W) :
    (BundledFrame.of W F).compl = BundledFrame.of W F.compl := (rfl)

/-- Bundled frame complementation is an involution. -/
@[simp] theorem BundledFrame.compl_compl (B : BundledFrame.{u, w} τ) : B.compl.compl = B := by
  cases B; simp [BundledFrame.compl]

/-- The complementary class of bundled frames `{B | B.compl ∈ C}`. -/
def complClass (C : Set (BundledFrame.{u, w} τ)) : Set (BundledFrame.{u, w} τ) :=
  {B | B.compl ∈ C}

lemma complClass_def (C : Set (BundledFrame.{u, w} τ)) :
    complClass C = {B | B.compl ∈ C} := (rfl)

@[simp, grind =] theorem mem_complClass_iff {C : Set (BundledFrame.{u, w} τ)}
    {B : BundledFrame.{u, w} τ} : B ∈ complClass C ↔ B.compl ∈ C := Iff.rfl

/-- Taking the complementary class of bundled frames twice recovers the original class. -/
@[simp] theorem complClass_complClass (C : Set (BundledFrame.{u, w} τ)) :
    complClass (complClass C) = C := by ext B; simp
end Bundled

/-! ### 2. Frame Equivalences, Morphisms, Generated Subframes, and Disjoint Unions -/

section Morphisms
variable {I : Type u} {τ : I → ℕ} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}

/-- An isomorphism of polyadic frames is a bijection preserving and reflecting all relations. -/
structure Frame.Equiv (F₁ : Frame τ W₁) (F₂ : Frame τ W₂) extends W₁ ≃ W₂ where
  /-- Every `(τ i + 1)`-ary relation is preserved and reflected along `toFun`. -/
  map_rel_iff' : ∀ (i : I) (xs : Fin (τ i) → W₁) (w : W₁),
    F₂.rel i (toFun ∘ xs) (toFun w) ↔ F₁.rel i xs w

/-- Coercion of a polyadic frame equivalence to its underlying function on worlds. -/
instance Frame.Equiv.instCoeFun {F₁ : Frame τ W₁} {F₂ : Frame τ W₂} :
    CoeFun (F₁.Equiv F₂) (fun _ ↦ W₁ → W₂) := ⟨fun e ↦ e.toEquiv⟩

@[simp] theorem Frame.Equiv.map_rel_iff {F₁ : Frame τ W₁} {F₂ : Frame τ W₂} (e : F₁.Equiv F₂)
    (i : I) (xs : Fin (τ i) → W₁) (w : W₁) :
    F₂.rel i (e ∘ xs) (e w) ↔ F₁.rel i xs w := e.map_rel_iff' i xs w

/-- Identity isomorphism of a polyadic frame. -/
def Frame.Equiv.refl (F : Frame τ W) : F.Equiv F := ⟨_root_.Equiv.refl W, fun _ _ _ ↦ Iff.rfl⟩

/-- Inverse isomorphism of a polyadic frame isomorphism. -/
def Frame.Equiv.symm {F₁ : Frame τ W₁} {F₂ : Frame τ W₂} (e : F₁.Equiv F₂) : F₂.Equiv F₁ where
  toEquiv := e.toEquiv.symm
  map_rel_iff' i ys w := by
    have h := (e.map_rel_iff i (e.toEquiv.symm ∘ ys) (e.toEquiv.symm w)).symm
    have hcomp : (e ∘ (e.toEquiv.symm ∘ ys)) = ys :=
      funext fun j ↦ e.toEquiv.apply_symm_apply (ys j)
    rwa [hcomp, e.toEquiv.apply_symm_apply w] at h

/-- Composition of polyadic frame isomorphisms. -/
def Frame.Equiv.trans {F₁ : Frame τ W₁} {F₂ : Frame τ W₂} {F₃ : Frame τ W₃}
    (e₁ : F₁.Equiv F₂) (e₂ : F₂.Equiv F₃) : F₁.Equiv F₃ :=
  ⟨e₁.toEquiv.trans e₂.toEquiv,
    fun i xs w ↦ (e₂.map_rel_iff i (e₁ ∘ xs) (e₁ w)).trans (e₁.map_rel_iff i xs w)⟩

/-- A frame isomorphism induces an isomorphism between the complementary frames. -/
def Frame.Equiv.compl {F₁ : Frame τ W₁} {F₂ : Frame τ W₂} (e : F₁.Equiv F₂) :
    F₁.compl.Equiv F₂.compl :=
  ⟨e.toEquiv, fun i xs w ↦ not_congr (e.map_rel_iff i xs w)⟩

/-- Every polyadic frame isomorphism is surjective. -/
theorem Frame.Equiv.surjective {F₁ : Frame τ W₁} {F₂ : Frame τ W₂} (e : F₁.Equiv F₂) :
    Function.Surjective e := e.toEquiv.surjective

/-- A map `f : W₁ → W₂` is a bounded morphism ($p$-morphism) of polyadic frames if it satisfies
both the forth and polyadic back conditions for every modal index `i : I`. -/
def Frame.IsBoundedMorphism (F₁ : Frame τ W₁) (F₂ : Frame τ W₂) (f : W₁ → W₂) : Prop :=
  (∀ (i : I) (xs : Fin (τ i) → W₁) (w : W₁), F₁.rel i xs w → F₂.rel i (f ∘ xs) (f w)) ∧
    (∀ (i : I) (ys : Fin (τ i) → W₂) (w : W₁), F₂.rel i ys (f w) →
      ∃ xs : Fin (τ i) → W₁, (∀ j, f (xs j) = ys j) ∧ F₁.rel i xs w)

lemma Frame.isBoundedMorphism_def (F₁ : Frame τ W₁) (F₂ : Frame τ W₂) (f : W₁ → W₂) :
    F₁.IsBoundedMorphism F₂ f =
      ((∀ (i : I) (xs : Fin (τ i) → W₁) (w : W₁), F₁.rel i xs w → F₂.rel i (f ∘ xs) (f w)) ∧
        (∀ (i : I) (ys : Fin (τ i) → W₂) (w : W₁), F₂.rel i ys (f w) →
          ∃ xs : Fin (τ i) → W₁, (∀ j, f (xs j) = ys j) ∧ F₁.rel i xs w)) := (rfl)

@[simp, grind =] theorem Frame.isBoundedMorphism_iff {F₁ : Frame τ W₁} {F₂ : Frame τ W₂}
    {f : W₁ → W₂} :
    F₁.IsBoundedMorphism F₂ f ↔
      (∀ (i : I) (xs : Fin (τ i) → W₁) (w : W₁), F₁.rel i xs w → F₂.rel i (f ∘ xs) (f w)) ∧
        (∀ (i : I) (ys : Fin (τ i) → W₂) (w : W₁), F₂.rel i ys (f w) →
          ∃ xs : Fin (τ i) → W₁, (∀ j, f (xs j) = ys j) ∧ F₁.rel i xs w) := Iff.rfl

/-- Forth condition of a polyadic bounded morphism. -/
theorem Frame.IsBoundedMorphism.forth {F₁ : Frame τ W₁} {F₂ : Frame τ W₂} {f : W₁ → W₂}
    (hf : F₁.IsBoundedMorphism F₂ f) {i : I} {xs : Fin (τ i) → W₁} {w : W₁}
    (h : F₁.rel i xs w) : F₂.rel i (f ∘ xs) (f w) := hf.1 i xs w h

/-- Polyadic back condition of a bounded morphism. -/
theorem Frame.IsBoundedMorphism.back {F₁ : Frame τ W₁} {F₂ : Frame τ W₂} {f : W₁ → W₂}
    (hf : F₁.IsBoundedMorphism F₂ f) {i : I} {ys : Fin (τ i) → W₂} {w : W₁}
    (h : F₂.rel i ys (f w)) :
    ∃ xs : Fin (τ i) → W₁, (∀ j, f (xs j) = ys j) ∧ F₁.rel i xs w := hf.2 i ys w h

/-- The identity map on any polyadic frame is a bounded morphism. -/
theorem Frame.isBoundedMorphism_id (F : Frame τ W) : F.IsBoundedMorphism F id :=
  ⟨fun _ _ _ h ↦ h, fun _ ys _ h ↦ ⟨ys, fun _ ↦ rfl, h⟩⟩

/-- Bounded morphisms of polyadic frames are closed under composition. -/
theorem Frame.IsBoundedMorphism.comp {F₁ : Frame τ W₁} {F₂ : Frame τ W₂} {F₃ : Frame τ W₃}
    {g : W₂ → W₃} {f : W₁ → W₂}
    (hg : F₂.IsBoundedMorphism F₃ g) (hf : F₁.IsBoundedMorphism F₂ f) :
    F₁.IsBoundedMorphism F₃ (g ∘ f) := by
  refine ⟨fun i xs w h ↦ hg.forth (hf.forth h), fun i zs w h ↦ ?_⟩
  obtain ⟨ys, hys, hrel₂⟩ := hg.back h
  obtain ⟨xs, hxs, hrel₁⟩ := hf.back hrel₂
  exact ⟨xs, fun j ↦ by simp [hxs j, hys j], hrel₁⟩

/-- Every polyadic frame isomorphism is a bounded morphism. -/
theorem Frame.Equiv.isBoundedMorphism {F₁ : Frame τ W₁} {F₂ : Frame τ W₂} (e : F₁.Equiv F₂) :
    F₁.IsBoundedMorphism F₂ e := by
  refine ⟨fun i xs w h ↦ (e.map_rel_iff i xs w).mpr h, fun i ys w h ↦ ?_⟩
  refine ⟨e.toEquiv.symm ∘ ys, fun j ↦ e.toEquiv.apply_symm_apply (ys j), ?_⟩
  apply (e.map_rel_iff i (e.toEquiv.symm ∘ ys) w).mp
  have hcomp : (e ∘ (e.toEquiv.symm ∘ ys)) = ys :=
    funext fun j ↦ e.toEquiv.apply_symm_apply (ys j)
  rwa [hcomp]

/-- A map `f : W₁ → W₂` is a co-bounded morphism of polyadic frames if it satisfies the forth and
back conditions with respect to the negated accessibility relations. -/
def Frame.IsCoBoundedMorphism (F₁ : Frame τ W₁) (F₂ : Frame τ W₂) (f : W₁ → W₂) : Prop :=
  (∀ (i : I) (xs : Fin (τ i) → W₁) (w : W₁), ¬ F₁.rel i xs w → ¬ F₂.rel i (f ∘ xs) (f w)) ∧
    (∀ (i : I) (ys : Fin (τ i) → W₂) (w : W₁), ¬ F₂.rel i ys (f w) →
      ∃ xs : Fin (τ i) → W₁, (∀ j, f (xs j) = ys j) ∧ ¬ F₁.rel i xs w)

lemma Frame.isCoBoundedMorphism_def (F₁ : Frame τ W₁) (F₂ : Frame τ W₂) (f : W₁ → W₂) :
    F₁.IsCoBoundedMorphism F₂ f =
      ((∀ (i : I) (xs : Fin (τ i) → W₁) (w : W₁), ¬ F₁.rel i xs w → ¬ F₂.rel i (f ∘ xs) (f w)) ∧
        (∀ (i : I) (ys : Fin (τ i) → W₂) (w : W₁), ¬ F₂.rel i ys (f w) →
          ∃ xs : Fin (τ i) → W₁, (∀ j, f (xs j) = ys j) ∧ ¬ F₁.rel i xs w)) := (rfl)

@[simp, grind =] theorem Frame.isCoBoundedMorphism_iff {F₁ : Frame τ W₁} {F₂ : Frame τ W₂}
    {f : W₁ → W₂} :
    F₁.IsCoBoundedMorphism F₂ f ↔
      (∀ (i : I) (xs : Fin (τ i) → W₁) (w : W₁), ¬ F₁.rel i xs w → ¬ F₂.rel i (f ∘ xs) (f w)) ∧
        (∀ (i : I) (ys : Fin (τ i) → W₂) (w : W₁), ¬ F₂.rel i ys (f w) →
          ∃ xs : Fin (τ i) → W₁, (∀ j, f (xs j) = ys j) ∧ ¬ F₁.rel i xs w) := Iff.rfl

/-- Co-bounded morphisms `F₁ → F₂` coincide with bounded morphisms `F₁.compl → F₂.compl` between
the complementary frames. -/
theorem Frame.isCoBoundedMorphism_iff_compl {F₁ : Frame τ W₁} {F₂ : Frame τ W₂} {f : W₁ → W₂} :
    F₁.IsCoBoundedMorphism F₂ f ↔ F₁.compl.IsBoundedMorphism F₂.compl f := Iff.rfl

/-- A subset `S ⊆ W` is a generated subframe carrier of `F` if `w ∈ S` and `F.rel i xs w` imply
`xs j ∈ S` for every coordinate `j`. -/
def Frame.IsGeneratedSubframe (F : Frame τ W) (S : Set W) : Prop :=
  ∀ (i : I) (xs : Fin (τ i) → W) (w : W), w ∈ S → F.rel i xs w → ∀ j, xs j ∈ S

lemma Frame.isGeneratedSubframe_def (F : Frame τ W) (S : Set W) :
    F.IsGeneratedSubframe S =
      (∀ (i : I) (xs : Fin (τ i) → W) (w : W), w ∈ S → F.rel i xs w → ∀ j, xs j ∈ S) := (rfl)

@[simp, grind =] theorem Frame.isGeneratedSubframe_iff {F : Frame τ W} {S : Set W} :
    F.IsGeneratedSubframe S ↔
      ∀ (i : I) (xs : Fin (τ i) → W) (w : W), w ∈ S → F.rel i xs w → ∀ j, xs j ∈ S := Iff.rfl

/-- Induced polyadic subframe on `S : Set W` restricting each relation of `F` to `S`. -/
def Frame.induce (F : Frame τ W) (S : Set W) : Frame τ S :=
  ⟨fun i xs w ↦ F.rel i (Subtype.val ∘ xs) w.val⟩

lemma Frame.induce_def (F : Frame τ W) (S : Set W) :
    F.induce S = ⟨fun i xs w ↦ F.rel i (Subtype.val ∘ xs) w.val⟩ := (rfl)

@[simp, grind =] theorem Frame.induce_rel (F : Frame τ W) (S : Set W) (i : I)
    (xs : Fin (τ i) → S) (w : S) :
    (F.induce S).rel i xs w ↔ F.rel i (Subtype.val ∘ xs) w.val := Iff.rfl

/-- The canonical inclusion `Subtype.val : S → W` from `F.induce S` is a bounded morphism if and
only if `S` is a generated subframe of `F`. -/
theorem Frame.isBoundedMorphism_subtypeVal_iff {F : Frame τ W} {S : Set W} :
    (F.induce S).IsBoundedMorphism F Subtype.val ↔ F.IsGeneratedSubframe S := by
  refine ⟨fun hb i xs w hw hrel j ↦ ?_, fun hS ↦ ⟨fun _ _ _ h ↦ h, fun i ys w hrel ↦
    ⟨fun j ↦ ⟨ys j, hS i ys w.val w.property hrel j⟩, fun _ ↦ rfl, hrel⟩⟩⟩
  obtain ⟨xs', hxs', _⟩ := hb.back (w := ⟨w, hw⟩) hrel
  exact hxs' j ▸ (xs' j).property

/-- Indexed disjoint union `Frame.sigma F` of `F : ∀ a : α, Frame τ (W a)` on `Σ a : α, W a`. -/
def Frame.sigma {α : Type w₁} {W : α → Type w₂} (F : ∀ a : α, Frame τ (W a)) :
    Frame τ (Σ a : α, W a) :=
  ⟨fun i xs p ↦ ∃ x : Fin (τ i) → W p.1, (∀ j, xs j = ⟨p.1, x j⟩) ∧ (F p.1).rel i x p.2⟩

lemma Frame.sigma_def {α : Type w₁} {W : α → Type w₂} (F : ∀ a : α, Frame τ (W a)) :
    Frame.sigma F =
      ⟨fun i xs p ↦ ∃ x : Fin (τ i) → W p.1, (∀ j, xs j = ⟨p.1, x j⟩) ∧ (F p.1).rel i x p.2⟩ :=
  (rfl)

/-- Within a single summand `a : α`, the accessibility relation of `Frame.sigma F` agrees with
that of `F a`. -/
@[simp] theorem Frame.sigma_rel_mk {α : Type w₁} {W : α → Type w₂} (F : ∀ a : α, Frame τ (W a))
    (i : I) (a : α) (x : Fin (τ i) → W a) (w : W a) :
    (Frame.sigma F).rel i (fun j ↦ ⟨a, x j⟩) ⟨a, w⟩ ↔ (F a).rel i x w := by
  refine ⟨fun ⟨x', hx', hrel⟩ ↦ ?_, fun hrel ↦ ⟨x, fun _ ↦ rfl, hrel⟩⟩
  have hxeq : x' = x := funext fun j ↦ (eq_of_heq (Sigma.mk.inj (hx' j)).2).symm
  rwa [← hxeq]

/-- Each summand injection `Sigma.mk a` is a bounded morphism into `Frame.sigma F`. -/
theorem Frame.isBoundedMorphism_sigmaMk {α : Type w₁} {W : α → Type w₂}
    (F : ∀ a : α, Frame τ (W a)) (a : α) :
    (F a).IsBoundedMorphism (Frame.sigma F) (Sigma.mk a) :=
  ⟨fun _ xs _ h ↦ ⟨xs, fun _ ↦ rfl, h⟩, fun _ _ _ ⟨xs, hxs, hrel⟩ ↦
    ⟨xs, fun j ↦ (hxs j).symm, hrel⟩⟩

/-- The image of each summand `Sigma.mk a` is a generated subframe of `Frame.sigma F`. -/
theorem Frame.isGeneratedSubframe_range_sigmaMk {α : Type w₁} {W : α → Type w₂}
    (F : ∀ a : α, Frame τ (W a)) (a : α) :
    (Frame.sigma F).IsGeneratedSubframe (Set.range (Sigma.mk a)) := by
  rintro i xs _ ⟨w, rfl⟩ ⟨x, hx, _⟩ j; exact ⟨x j, (hx j).symm⟩
end Morphisms

/-! ### 3. Polyadic Possibility Formulas, Semantics, Renaming, and Preservation -/

/-- Propositional polyadic modal formulas of similarity type `τ : I → ℕ` over variable type `K`
equipped with `τ i`-ary possibility connectives `dia i`. -/
inductive Formula {I : Type u} (τ : I → ℕ) (K : Type v) : Type (max u v) where
  /-- Propositional variable `k : K`. -/
  | var (k : K) : Formula τ K
  /-- Verum constant `⊤`. -/
  | top : Formula τ K
  /-- Falsum constant `⊥`. -/
  | bot : Formula τ K
  /-- Classical negation `¬ φ`. -/
  | neg (φ : Formula τ K) : Formula τ K
  /-- Classical conjunction `φ ∧ ψ`. -/
  | and (φ ψ : Formula τ K) : Formula τ K
  /-- Classical disjunction `φ ∨ ψ`. -/
  | or (φ ψ : Formula τ K) : Formula τ K
  /-- Polyadic `τ i`-ary possibility modality `◇_i(args_0, ..., args_{τ(i)-1})`. -/
  | dia (i : I) (args : Fin (τ i) → Formula τ K) : Formula τ K

section PossibilitySemantics
variable {I : Type u} {τ : I → ℕ} {K : Type v} {K₁ : Type v₁} {K₂ : Type v₂}
  {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Classical material implication `φ → ψ` defined as `(¬ φ) ∨ ψ`. -/
def Formula.imp (φ ψ : Formula τ K) : Formula τ K := φ.neg.or ψ

lemma Formula.imp_def (φ ψ : Formula τ K) : φ.imp ψ = φ.neg.or ψ := (rfl)

/-- Classical bi-implication `φ ↔ ψ` defined as `(φ → ψ) ∧ (ψ → φ)`. -/
def Formula.iff (φ ψ : Formula τ K) : Formula τ K := (φ.imp ψ).and (ψ.imp φ)

lemma Formula.iff_def (φ ψ : Formula τ K) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := (rfl)

/-- Tarskian truth set of a polyadic possibility formula `φ` in `F` under `val : K → Set W`. -/
def Formula.truthSet (F : Frame τ W) (val : K → Set W) : Formula τ K → Set W
  | .var k => val k
  | .top => Set.univ
  | .bot => ∅
  | .neg φ => (φ.truthSet F val)ᶜ
  | .and φ ψ => φ.truthSet F val ∩ ψ.truthSet F val
  | .or φ ψ => φ.truthSet F val ∪ ψ.truthSet F val
  | .dia i args =>
      {w : W | ∃ xs : Fin (τ i) → W, (∀ j, xs j ∈ (args j).truthSet F val) ∧ F.rel i xs w}

@[simp, grind =] theorem Formula.truthSet_var (F : Frame τ W) (val : K → Set W) (k : K) :
    (.var k : Formula τ K).truthSet F val = val k := (rfl)

@[simp, grind =] theorem Formula.truthSet_top (F : Frame τ W) (val : K → Set W) :
    (.top : Formula τ K).truthSet F val = Set.univ := (rfl)

@[simp, grind =] theorem Formula.truthSet_bot (F : Frame τ W) (val : K → Set W) :
    (.bot : Formula τ K).truthSet F val = ∅ := (rfl)

@[simp, grind =] theorem Formula.truthSet_neg (F : Frame τ W) (val : K → Set W) (φ : Formula τ K) :
    φ.neg.truthSet F val = (φ.truthSet F val)ᶜ := (rfl)

@[simp, grind =] theorem Formula.truthSet_and (F : Frame τ W) (val : K → Set W)
    (φ ψ : Formula τ K) : (φ.and ψ).truthSet F val = φ.truthSet F val ∩ ψ.truthSet F val := (rfl)

@[simp, grind =] theorem Formula.truthSet_or (F : Frame τ W) (val : K → Set W)
    (φ ψ : Formula τ K) : (φ.or ψ).truthSet F val = φ.truthSet F val ∪ ψ.truthSet F val := (rfl)

@[simp, grind =] theorem Formula.truthSet_dia (F : Frame τ W) (val : K → Set W) (i : I)
    (args : Fin (τ i) → Formula τ K) :
    (Formula.dia i args).truthSet F val =
      {w : W | ∃ xs : Fin (τ i) → W, (∀ j, xs j ∈ (args j).truthSet F val) ∧ F.rel i xs w} := (rfl)

@[simp, grind =] theorem Formula.truthSet_imp (F : Frame τ W) (val : K → Set W)
    (φ ψ : Formula τ K) : (φ.imp ψ).truthSet F val = (φ.truthSet F val)ᶜ ∪ ψ.truthSet F val := (rfl)

@[simp, grind =] theorem Formula.truthSet_iff (F : Frame τ W) (val : K → Set W)
    (φ ψ : Formula τ K) :
    (φ.iff ψ).truthSet F val =
      ((φ.truthSet F val)ᶜ ∪ ψ.truthSet F val) ∩ ((ψ.truthSet F val)ᶜ ∪ φ.truthSet F val) := (rfl)

/-- Validity of a polyadic possibility formula `φ` on `F` across all valuations `K → Set W`. -/
def Formula.ValidOnFrame (F : Frame τ W) (φ : Formula τ K) : Prop :=
  ∀ val : K → Set W, φ.truthSet F val = Set.univ

lemma Formula.validOnFrame_def (F : Frame τ W) (φ : Formula τ K) :
    φ.ValidOnFrame F = (∀ val : K → Set W, φ.truthSet F val = Set.univ) := (rfl)

@[simp, grind =] theorem Formula.validOnFrame_iff {F : Frame τ W} {φ : Formula τ K} :
    φ.ValidOnFrame F ↔ ∀ val : K → Set W, φ.truthSet F val = Set.univ := Iff.rfl

/-- Functorial renaming of propositional variables inside a polyadic possibility formula. -/
def Formula.mapVars (ρ : K₁ → K₂) : Formula τ K₁ → Formula τ K₂
  | .var k => .var (ρ k)
  | .top => .top
  | .bot => .bot
  | .neg φ => .neg (φ.mapVars ρ)
  | .and φ ψ => .and (φ.mapVars ρ) (ψ.mapVars ρ)
  | .or φ ψ => .or (φ.mapVars ρ) (ψ.mapVars ρ)
  | .dia i args => .dia i (fun j ↦ (args j).mapVars ρ)

@[simp] theorem Formula.mapVars_var (ρ : K₁ → K₂) (k : K₁) :
    (.var k : Formula τ K₁).mapVars ρ = .var (ρ k) := (rfl)

@[simp] theorem Formula.mapVars_top (ρ : K₁ → K₂) : (.top : Formula τ K₁).mapVars ρ = .top := (rfl)

@[simp] theorem Formula.mapVars_bot (ρ : K₁ → K₂) : (.bot : Formula τ K₁).mapVars ρ = .bot := (rfl)

@[simp] theorem Formula.mapVars_neg (ρ : K₁ → K₂) (φ : Formula τ K₁) :
    φ.neg.mapVars ρ = (φ.mapVars ρ).neg := (rfl)

@[simp] theorem Formula.mapVars_and (ρ : K₁ → K₂) (φ ψ : Formula τ K₁) :
    (φ.and ψ).mapVars ρ = (φ.mapVars ρ).and (ψ.mapVars ρ) := (rfl)

@[simp] theorem Formula.mapVars_or (ρ : K₁ → K₂) (φ ψ : Formula τ K₁) :
    (φ.or ψ).mapVars ρ = (φ.mapVars ρ).or (ψ.mapVars ρ) := (rfl)

@[simp] theorem Formula.mapVars_dia (ρ : K₁ → K₂) (i : I) (args : Fin (τ i) → Formula τ K₁) :
    (Formula.dia i args).mapVars ρ = .dia i (fun j ↦ (args j).mapVars ρ) := (rfl)

/-- Evaluating `φ.mapVars ρ` under `val` equals evaluating `φ` under `val ∘ ρ`. -/
@[simp] theorem Formula.truthSet_mapVars (ρ : K₁ → K₂) (F : Frame τ W) (val : K₂ → Set W)
    (φ : Formula τ K₁) : (φ.mapVars ρ).truthSet F val = φ.truthSet F (val ∘ ρ) := by
  induction φ with
  | var _ | top | bot => rfl
  | neg _ ih | dia _ _ ih => simp [ih]
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ => simp [ihφ, ihψ]

/-- Ordered list of propositional variable occurrences appearing syntactically in `φ`. -/
def Formula.varList : Formula τ K → List K
  | .var k => [k]
  | .top => []
  | .bot => []
  | .neg φ => φ.varList
  | .and φ ψ => φ.varList ++ ψ.varList
  | .or φ ψ => φ.varList ++ ψ.varList
  | .dia i args => (List.finRange (τ i)).flatMap (fun j ↦ (args j).varList)

@[simp] theorem Formula.varList_var (k : K) : (.var k : Formula τ K).varList = [k] := (rfl)

@[simp] theorem Formula.varList_top : (.top : Formula τ K).varList = [] := (rfl)

@[simp] theorem Formula.varList_bot : (.bot : Formula τ K).varList = [] := (rfl)

@[simp] theorem Formula.varList_neg (φ : Formula τ K) : φ.neg.varList = φ.varList := (rfl)

@[simp] theorem Formula.varList_and (φ ψ : Formula τ K) :
    (φ.and ψ).varList = φ.varList ++ ψ.varList := (rfl)

@[simp] theorem Formula.varList_or (φ ψ : Formula τ K) :
    (φ.or ψ).varList = φ.varList ++ ψ.varList := (rfl)

@[simp] theorem Formula.varList_dia (i : I) (args : Fin (τ i) → Formula τ K) :
    (Formula.dia i args).varList = (List.finRange (τ i)).flatMap (fun j ↦ (args j).varList) := (rfl)

/-- The truth set of `φ` depends only on the valuation values assigned to `φ.varList`. -/
theorem Formula.truthSet_congr {F : Frame τ W} {val₁ val₂ : K → Set W} {φ : Formula τ K}
    (h : ∀ k ∈ φ.varList, val₁ k = val₂ k) : φ.truthSet F val₁ = φ.truthSet F val₂ := by
  induction φ with
  | var k => exact h k (by simp)
  | top | bot => rfl
  | neg _ ih => simp [ih h]
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ =>
    simp [ihφ (fun k hk ↦ h k (List.mem_append_left _ hk)),
      ihψ (fun k hk ↦ h k (List.mem_append_right _ hk))]
  | dia i args ih =>
    have hargs : ∀ j : Fin (τ i), (args j).truthSet F val₁ = (args j).truthSet F val₂ :=
      fun j ↦ ih j (fun k hk ↦ h k (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hk⟩))
    simp [hargs]

/-- Every polyadic possibility formula `φ : Formula τ K` over an arbitrary variable type `K`
admits a variable-renamed formula `ψ : Formula τ ℕ` with identical frame validity across all
frames and matching truth sets for every valuation. -/
theorem Formula.exists_nat_formula_validOnFrame_iff (φ : Formula τ K) :
    ∃ ψ : Formula τ ℕ,
      (∀ {W' : Type w} (F : Frame τ W'), ψ.ValidOnFrame F ↔ φ.ValidOnFrame F) ∧
        ∀ {W' : Type w} (F : Frame τ W') (val : K → Set W'),
          ∃ valNat : ℕ → Set W', ψ.truthSet F valNat = φ.truthSet F val := by
  classical
  let L := φ.varList
  refine ⟨φ.mapVars (fun k ↦ L.idxOf k), ?_⟩
  have hsim : ∀ {W' : Type w} (F : Frame τ W') (val : K → Set W'),
      ∃ valNat : ℕ → Set W', (φ.mapVars (fun k ↦ L.idxOf k)).truthSet F valNat =
        φ.truthSet F val := by
    intro W' F val
    refine ⟨fun n ↦ if h : n < L.length then val L[n] else ∅, ?_⟩
    rw [Formula.truthSet_mapVars]
    refine Formula.truthSet_congr fun k hk ↦ ?_
    have hlt : L.idxOf k < L.length := List.idxOf_lt_length_of_mem hk
    simp [Function.comp_apply, hlt, List.getElem_idxOf hlt]
  refine ⟨fun F ↦ ⟨fun hψ val ↦ ?_, fun hφ valNat ↦ ?_⟩, hsim⟩
  · obtain ⟨valNat, hval⟩ := hsim F val; exact hval ▸ hψ valNat
  · rw [Formula.truthSet_mapVars]; exact hφ (valNat ∘ fun k ↦ L.idxOf k)

/-- Bounded morphisms commute with polyadic possibility truth sets under preimages. -/
theorem Frame.IsBoundedMorphism.preimage_truthSet {F₁ : Frame τ W₁} {F₂ : Frame τ W₂}
    {f : W₁ → W₂} (hf : F₁.IsBoundedMorphism F₂ f) (val : K → Set W₂) (φ : Formula τ K) :
    f ⁻¹' (φ.truthSet F₂ val) = φ.truthSet F₁ (fun k ↦ f ⁻¹' val k) := by
  induction φ with
  | var _ | top | bot => rfl
  | neg _ ih => simp [ih]
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ => simp [ihφ, ihψ]
  | dia i args ih =>
    ext w
    simp only [Set.mem_preimage, Formula.truthSet_dia, Set.mem_ofPred_eq, ← ih]
    refine ⟨?_, fun ⟨xs, hxs, hrel₁⟩ ↦ ⟨f ∘ xs, hxs, hf.forth hrel₁⟩⟩
    rintro ⟨ys, hys, hrel⟩
    obtain ⟨xs, hxs, hrel₁⟩ := hf.back hrel
    exact ⟨xs, fun j ↦ by simpa [hxs j] using hys j, hrel₁⟩

/-- Surjective bounded morphisms preserve frame validity of polyadic possibility formulas. -/
theorem Frame.IsBoundedMorphism.validOnFrame_of_surjective {F₁ : Frame τ W₁} {F₂ : Frame τ W₂}
    {f : W₁ → W₂} (hf : F₁.IsBoundedMorphism F₂ f) (hsurj : Function.Surjective f)
    {φ : Formula τ K} (hφ : φ.ValidOnFrame F₁) : φ.ValidOnFrame F₂ := by
  intro val; ext y; simp only [Set.mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := hsurj y
  change x ∈ f ⁻¹' (φ.truthSet F₂ val)
  rw [hf.preimage_truthSet, hφ]; trivial

/-- Frame isomorphisms preserve and reflect validity of polyadic possibility formulas. -/
theorem Frame.Equiv.validOnFrame_iff {F₁ : Frame τ W₁} {F₂ : Frame τ W₂}
    (e : F₁.Equiv F₂) (φ : Formula τ K) :
    φ.ValidOnFrame F₁ ↔ φ.ValidOnFrame F₂ :=
  ⟨e.isBoundedMorphism.validOnFrame_of_surjective e.surjective,
    e.symm.isBoundedMorphism.validOnFrame_of_surjective e.symm.surjective⟩

/-- Generated subframes inherit validity of polyadic possibility formulas. -/
theorem Frame.IsGeneratedSubframe.validOnFrame_induce {F : Frame τ W} {S : Set W}
    (hS : F.IsGeneratedSubframe S) {φ : Formula τ K} (hφ : φ.ValidOnFrame F) :
    φ.ValidOnFrame (F.induce S) := by
  intro val
  have hb := Frame.isBoundedMorphism_subtypeVal_iff.mpr hS
  have hpre : (fun k ↦ Subtype.val ⁻¹' (Subtype.val '' val k)) = val :=
    funext fun k ↦ Set.preimage_image_eq (val k) Subtype.val_injective
  rw [← hpre, ← hb.preimage_truthSet, hφ]; rfl

/-- A polyadic possibility formula is valid on `Frame.sigma F` iff it is valid on every `F a`. -/
theorem Formula.validOnFrame_sigma_iff {α : Type w₁} {W : α → Type w₂}
    (F : ∀ a : α, Frame τ (W a)) (φ : Formula τ K) :
    φ.ValidOnFrame (Frame.sigma F) ↔ ∀ a : α, φ.ValidOnFrame (F a) := by
  constructor
  · intro h a val
    have hpre : (fun k ↦ Sigma.mk a ⁻¹' (Sigma.mk a '' val k)) = val :=
      funext fun k ↦ Set.preimage_image_eq (val k) sigma_mk_injective
    rw [← hpre, ← (Frame.isBoundedMorphism_sigmaMk F a).preimage_truthSet, h]; rfl
  · intro h val; ext ⟨a, w⟩; simp only [Set.mem_univ, iff_true]
    change w ∈ Sigma.mk a ⁻¹' (φ.truthSet (Frame.sigma F) val)
    rw [(Frame.isBoundedMorphism_sigmaMk F a).preimage_truthSet, h a]; trivial
end PossibilitySemantics

/-! ### 4. Polyadic Sufficiency Formulas and Complement-Frame Duality -/

/-- Propositional polyadic modal formulas of similarity type `τ : I → ℕ` over variable type `K`
equipped with `τ i`-ary sufficiency (window) connectives `suff i`. -/
inductive SuffFormula {I : Type u} (τ : I → ℕ) (K : Type v) : Type (max u v) where
  /-- Propositional variable `k : K`. -/
  | var (k : K) : SuffFormula τ K
  /-- Verum constant `⊤`. -/
  | top : SuffFormula τ K
  /-- Falsum constant `⊥`. -/
  | bot : SuffFormula τ K
  /-- Classical negation `¬ ψ`. -/
  | neg (ψ : SuffFormula τ K) : SuffFormula τ K
  /-- Classical conjunction `ψ₁ ∧ ψ₂`. -/
  | and (ψ₁ ψ₂ : SuffFormula τ K) : SuffFormula τ K
  /-- Classical disjunction `ψ₁ ∨ ψ₂`. -/
  | or (ψ₁ ψ₂ : SuffFormula τ K) : SuffFormula τ K
  /-- Polyadic `τ i`-ary sufficiency modality `⟦args_0, ..., args_{τ(i)-1}⟧_i`. -/
  | suff (i : I) (args : Fin (τ i) → SuffFormula τ K) : SuffFormula τ K

section SufficiencySemantics
variable {I : Type u} {τ : I → ℕ} {K : Type v} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Classical material implication `ψ₁ → ψ₂` in the sufficiency language. -/
def SuffFormula.imp (ψ₁ ψ₂ : SuffFormula τ K) : SuffFormula τ K := ψ₁.neg.or ψ₂

lemma SuffFormula.imp_def (ψ₁ ψ₂ : SuffFormula τ K) : ψ₁.imp ψ₂ = ψ₁.neg.or ψ₂ := (rfl)

/-- Classical bi-implication `ψ₁ ↔ ψ₂` in the sufficiency language. -/
def SuffFormula.iff (ψ₁ ψ₂ : SuffFormula τ K) : SuffFormula τ K := (ψ₁.imp ψ₂).and (ψ₂.imp ψ₁)

lemma SuffFormula.iff_def (ψ₁ ψ₂ : SuffFormula τ K) :
    ψ₁.iff ψ₂ = (ψ₁.imp ψ₂).and (ψ₂.imp ψ₁) := (rfl)

/-- Tarskian truth set of a polyadic sufficiency formula `ψ` in `F` under `val : K → Set W`. -/
def SuffFormula.truthSet (F : Frame τ W) (val : K → Set W) : SuffFormula τ K → Set W
  | .var k => val k
  | .top => Set.univ
  | .bot => ∅
  | .neg ψ => (ψ.truthSet F val)ᶜ
  | .and ψ₁ ψ₂ => ψ₁.truthSet F val ∩ ψ₂.truthSet F val
  | .or ψ₁ ψ₂ => ψ₁.truthSet F val ∪ ψ₂.truthSet F val
  | .suff i args =>
      {w : W | ∀ xs : Fin (τ i) → W, (∀ j, xs j ∈ (args j).truthSet F val) → F.rel i xs w}

@[simp, grind =] theorem SuffFormula.truthSet_var (F : Frame τ W) (val : K → Set W) (k : K) :
    (.var k : SuffFormula τ K).truthSet F val = val k := (rfl)

@[simp, grind =] theorem SuffFormula.truthSet_top (F : Frame τ W) (val : K → Set W) :
    (.top : SuffFormula τ K).truthSet F val = Set.univ := (rfl)

@[simp, grind =] theorem SuffFormula.truthSet_bot (F : Frame τ W) (val : K → Set W) :
    (.bot : SuffFormula τ K).truthSet F val = ∅ := (rfl)

@[simp, grind =] theorem SuffFormula.truthSet_neg (F : Frame τ W) (val : K → Set W)
    (ψ : SuffFormula τ K) : ψ.neg.truthSet F val = (ψ.truthSet F val)ᶜ := (rfl)

@[simp, grind =] theorem SuffFormula.truthSet_and (F : Frame τ W) (val : K → Set W)
    (ψ₁ ψ₂ : SuffFormula τ K) :
    (ψ₁.and ψ₂).truthSet F val = ψ₁.truthSet F val ∩ ψ₂.truthSet F val := (rfl)

@[simp, grind =] theorem SuffFormula.truthSet_or (F : Frame τ W) (val : K → Set W)
    (ψ₁ ψ₂ : SuffFormula τ K) :
    (ψ₁.or ψ₂).truthSet F val = ψ₁.truthSet F val ∪ ψ₂.truthSet F val := (rfl)

@[simp, grind =] theorem SuffFormula.truthSet_suff (F : Frame τ W) (val : K → Set W) (i : I)
    (args : Fin (τ i) → SuffFormula τ K) :
    (SuffFormula.suff i args).truthSet F val =
      {w : W | ∀ xs : Fin (τ i) → W, (∀ j, xs j ∈ (args j).truthSet F val) → F.rel i xs w} := (rfl)

@[simp, grind =] theorem SuffFormula.truthSet_imp (F : Frame τ W) (val : K → Set W)
    (ψ₁ ψ₂ : SuffFormula τ K) :
    (ψ₁.imp ψ₂).truthSet F val = (ψ₁.truthSet F val)ᶜ ∪ ψ₂.truthSet F val := (rfl)

@[simp, grind =] theorem SuffFormula.truthSet_iff (F : Frame τ W) (val : K → Set W)
    (ψ₁ ψ₂ : SuffFormula τ K) :
    (ψ₁.iff ψ₂).truthSet F val =
      ((ψ₁.truthSet F val)ᶜ ∪ ψ₂.truthSet F val) ∩
        ((ψ₂.truthSet F val)ᶜ ∪ ψ₁.truthSet F val) := (rfl)

/-- Validity of a polyadic sufficiency formula `ψ` on `F` across all valuations `K → Set W`. -/
def SuffFormula.ValidOnFrame (F : Frame τ W) (ψ : SuffFormula τ K) : Prop :=
  ∀ val : K → Set W, ψ.truthSet F val = Set.univ

lemma SuffFormula.validOnFrame_def (F : Frame τ W) (ψ : SuffFormula τ K) :
    ψ.ValidOnFrame F = (∀ val : K → Set W, ψ.truthSet F val = Set.univ) := (rfl)

@[simp, grind =] theorem SuffFormula.validOnFrame_iff {F : Frame τ W} {ψ : SuffFormula τ K} :
    ψ.ValidOnFrame F ↔ ∀ val : K → Set W, ψ.truthSet F val = Set.univ := Iff.rfl

/-- Syntactic translation from sufficiency formulas to possibility formulas interpreting
`suff i args` as `¬ dia i (toComplFormula ∘ args)` over the complementary frame. -/
def SuffFormula.toComplFormula : SuffFormula τ K → Formula τ K
  | .var k => .var k
  | .top => .top
  | .bot => .bot
  | .neg ψ => .neg ψ.toComplFormula
  | .and ψ₁ ψ₂ => .and ψ₁.toComplFormula ψ₂.toComplFormula
  | .or ψ₁ ψ₂ => .or ψ₁.toComplFormula ψ₂.toComplFormula
  | .suff i args => .neg (.dia i (fun j ↦ (args j).toComplFormula))

@[simp] theorem SuffFormula.toComplFormula_var (k : K) :
    (.var k : SuffFormula τ K).toComplFormula = .var k := (rfl)

@[simp] theorem SuffFormula.toComplFormula_top :
    (.top : SuffFormula τ K).toComplFormula = .top := (rfl)

@[simp] theorem SuffFormula.toComplFormula_bot :
    (.bot : SuffFormula τ K).toComplFormula = .bot := (rfl)

@[simp] theorem SuffFormula.toComplFormula_neg (ψ : SuffFormula τ K) :
    ψ.neg.toComplFormula = ψ.toComplFormula.neg := (rfl)

@[simp] theorem SuffFormula.toComplFormula_and (ψ₁ ψ₂ : SuffFormula τ K) :
    (ψ₁.and ψ₂).toComplFormula = ψ₁.toComplFormula.and ψ₂.toComplFormula := (rfl)

@[simp] theorem SuffFormula.toComplFormula_or (ψ₁ ψ₂ : SuffFormula τ K) :
    (ψ₁.or ψ₂).toComplFormula = ψ₁.toComplFormula.or ψ₂.toComplFormula := (rfl)

@[simp] theorem SuffFormula.toComplFormula_suff (i : I) (args : Fin (τ i) → SuffFormula τ K) :
    (SuffFormula.suff i args).toComplFormula =
      (Formula.dia i (fun j ↦ (args j).toComplFormula)).neg := (rfl)

/-- Syntactic translation from possibility formulas to sufficiency formulas interpreting
`dia i args` as `¬ suff i (toComplSuffFormula ∘ args)` over the complementary frame. -/
def Formula.toComplSuffFormula : Formula τ K → SuffFormula τ K
  | .var k => .var k
  | .top => .top
  | .bot => .bot
  | .neg φ => .neg φ.toComplSuffFormula
  | .and φ ψ => .and φ.toComplSuffFormula ψ.toComplSuffFormula
  | .or φ ψ => .or φ.toComplSuffFormula ψ.toComplSuffFormula
  | .dia i args => .neg (.suff i (fun j ↦ (args j).toComplSuffFormula))

@[simp] theorem Formula.toComplSuffFormula_var (k : K) :
    (.var k : Formula τ K).toComplSuffFormula = .var k := (rfl)

@[simp] theorem Formula.toComplSuffFormula_top :
    (.top : Formula τ K).toComplSuffFormula = .top := (rfl)

@[simp] theorem Formula.toComplSuffFormula_bot :
    (.bot : Formula τ K).toComplSuffFormula = .bot := (rfl)

@[simp] theorem Formula.toComplSuffFormula_neg (φ : Formula τ K) :
    φ.neg.toComplSuffFormula = φ.toComplSuffFormula.neg := (rfl)

@[simp] theorem Formula.toComplSuffFormula_and (φ ψ : Formula τ K) :
    (φ.and ψ).toComplSuffFormula = φ.toComplSuffFormula.and ψ.toComplSuffFormula := (rfl)

@[simp] theorem Formula.toComplSuffFormula_or (φ ψ : Formula τ K) :
    (φ.or ψ).toComplSuffFormula = φ.toComplSuffFormula.or ψ.toComplSuffFormula := (rfl)

@[simp] theorem Formula.toComplSuffFormula_dia (i : I) (args : Fin (τ i) → Formula τ K) :
    (Formula.dia i args).toComplSuffFormula =
      (SuffFormula.suff i (fun j ↦ (args j).toComplSuffFormula)).neg := (rfl)

/-- Evaluating `ψ.toComplFormula` on `F.compl` yields the exact truth set of `ψ` on `F`. -/
@[simp] theorem SuffFormula.truthSet_toComplFormula (F : Frame τ W) (val : K → Set W)
    (ψ : SuffFormula τ K) : ψ.toComplFormula.truthSet F.compl val = ψ.truthSet F val := by
  induction ψ with
  | var _ | top | bot => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | suff i args ih =>
    ext w
    simp only [SuffFormula.toComplFormula_suff, Formula.truthSet_neg, Formula.truthSet_dia,
      SuffFormula.truthSet_suff, Set.mem_compl_iff, Set.mem_ofPred_eq, Frame.compl_rel, ih]
    push Not; rfl

/-- Evaluating `φ.toComplSuffFormula` on `F.compl` yields the exact truth set of `φ` on `F`. -/
@[simp] theorem Formula.truthSet_toComplSuffFormula (F : Frame τ W) (val : K → Set W)
    (φ : Formula τ K) : φ.toComplSuffFormula.truthSet F.compl val = φ.truthSet F val := by
  induction φ with
  | var _ | top | bot => rfl
  | neg _ ih => simp [ih]
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ => simp [ihφ, ihψ]
  | dia i args ih =>
    ext w
    simp only [Formula.toComplSuffFormula_dia, SuffFormula.truthSet_neg,
      SuffFormula.truthSet_suff, Formula.truthSet_dia, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Frame.compl_rel, ih]
    push Not; rfl

/-- A sufficiency formula `ψ` is valid on `F` iff `ψ.toComplFormula` is valid on `F.compl`. -/
theorem SuffFormula.validOnFrame_iff_toComplFormula {F : Frame τ W} {ψ : SuffFormula τ K} :
    ψ.ValidOnFrame F ↔ ψ.toComplFormula.ValidOnFrame F.compl := by simp

/-- A possibility formula `φ` is valid on `F` iff `φ.toComplSuffFormula` is valid on `F.compl`. -/
theorem Formula.validOnFrame_iff_toComplSuffFormula {F : Frame τ W} {φ : Formula τ K} :
    φ.ValidOnFrame F ↔ φ.toComplSuffFormula.ValidOnFrame F.compl := by simp

/-- Co-bounded morphisms commute with polyadic sufficiency truth sets under preimages. -/
theorem Frame.IsCoBoundedMorphism.preimage_truthSet_suff {F₁ : Frame τ W₁} {F₂ : Frame τ W₂}
    {f : W₁ → W₂} (hf : F₁.IsCoBoundedMorphism F₂ f) (val : K → Set W₂)
    (ψ : SuffFormula τ K) :
    f ⁻¹' (ψ.truthSet F₂ val) = ψ.truthSet F₁ (fun k ↦ f ⁻¹' val k) := by
  rw [← SuffFormula.truthSet_toComplFormula F₂ val ψ,
    ← SuffFormula.truthSet_toComplFormula F₁ (fun k ↦ f ⁻¹' val k) ψ]
  exact (Frame.isCoBoundedMorphism_iff_compl.mp hf).preimage_truthSet val ψ.toComplFormula

/-- Surjective co-bounded morphisms preserve frame validity of polyadic sufficiency formulas. -/
theorem Frame.IsCoBoundedMorphism.validOnFrame_suff_of_surjective {F₁ : Frame τ W₁}
    {F₂ : Frame τ W₂} {f : W₁ → W₂} (hf : F₁.IsCoBoundedMorphism F₂ f)
    (hsurj : Function.Surjective f) {ψ : SuffFormula τ K} (hψ : ψ.ValidOnFrame F₁) :
    ψ.ValidOnFrame F₂ :=
  SuffFormula.validOnFrame_iff_toComplFormula.mpr <|
    (Frame.isCoBoundedMorphism_iff_compl.mp hf).validOnFrame_of_surjective hsurj
      (SuffFormula.validOnFrame_iff_toComplFormula.mp hψ)
end SufficiencySemantics

/-! ### 5. Frame Class Definability, Complement Equivalence, Closure, and Separation -/

section Definability
variable {I : Type u} {τ : I → ℕ}

/-- A class `C` of bundled polyadic frames is possibility-definable if some set `Φ` of
`ℕ`-variable possibility formulas defines `C`. -/
def IsPossibilityDefinable (C : Set (BundledFrame.{u, w} τ)) : Prop :=
  ∃ Φ : Set (Formula τ ℕ), C = {B : BundledFrame.{u, w} τ | ∀ φ ∈ Φ, φ.ValidOnFrame B.toFrame}

lemma isPossibilityDefinable_def (C : Set (BundledFrame.{u, w} τ)) :
    IsPossibilityDefinable C =
      (∃ Φ : Set (Formula τ ℕ),
        C = {B : BundledFrame.{u, w} τ | ∀ φ ∈ Φ, φ.ValidOnFrame B.toFrame}) := (rfl)

@[simp, grind =] theorem isPossibilityDefinable_iff {C : Set (BundledFrame.{u, w} τ)} :
    IsPossibilityDefinable C ↔
      ∃ Φ : Set (Formula τ ℕ),
        C = {B : BundledFrame.{u, w} τ | ∀ φ ∈ Φ, φ.ValidOnFrame B.toFrame} := Iff.rfl

/-- A class `C` of bundled polyadic frames is sufficiency-definable if some set `Ψ` of
`ℕ`-variable sufficiency formulas defines `C`. -/
def IsSufficiencyDefinable (C : Set (BundledFrame.{u, w} τ)) : Prop :=
  ∃ Ψ : Set (SuffFormula τ ℕ),
    C = {B : BundledFrame.{u, w} τ | ∀ ψ ∈ Ψ, ψ.ValidOnFrame B.toFrame}

lemma isSufficiencyDefinable_def (C : Set (BundledFrame.{u, w} τ)) :
    IsSufficiencyDefinable C =
      (∃ Ψ : Set (SuffFormula τ ℕ),
        C = {B : BundledFrame.{u, w} τ | ∀ ψ ∈ Ψ, ψ.ValidOnFrame B.toFrame}) := (rfl)

@[simp, grind =] theorem isSufficiencyDefinable_iff {C : Set (BundledFrame.{u, w} τ)} :
    IsSufficiencyDefinable C ↔
      ∃ Ψ : Set (SuffFormula τ ℕ),
        C = {B : BundledFrame.{u, w} τ | ∀ ψ ∈ Ψ, ψ.ValidOnFrame B.toFrame} := Iff.rfl

/-- **Düntsch--Orłowska Sufficiency--Complement Equivalence**: a class `C` of polyadic frames is
sufficiency-definable iff `complClass C` is possibility-definable. -/
theorem isSufficiencyDefinable_iff_complClass {C : Set (BundledFrame.{u, w} τ)} :
    IsSufficiencyDefinable C ↔ IsPossibilityDefinable (complClass C) := by
  constructor
  · rintro ⟨Ψ, rfl⟩
    refine ⟨SuffFormula.toComplFormula '' Ψ, ?_⟩
    ext ⟨W, F⟩
    simp only [mem_complClass_iff, BundledFrame.compl_def, Set.mem_ofPred_eq, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      SuffFormula.validOnFrame_iff_toComplFormula, Frame.compl_compl]
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Formula.toComplSuffFormula '' Φ, ?_⟩
    ext ⟨W, F⟩
    have hmem : (⟨W, F⟩ : BundledFrame.{u, w} τ) ∈ C ↔
        (⟨W, F⟩ : BundledFrame.{u, w} τ).compl ∈ complClass C := by simp
    rw [hmem, hΦ]
    simp only [BundledFrame.compl_def, Set.mem_ofPred_eq, Set.mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, Formula.validOnFrame_iff_toComplSuffFormula,
      Frame.compl_compl]

/-- Dual form of the Düntsch--Orłowska equivalence: `C` is possibility-definable iff
`complClass C` is sufficiency-definable. -/
theorem isPossibilityDefinable_iff_complClass {C : Set (BundledFrame.{u, w} τ)} :
    IsPossibilityDefinable C ↔ IsSufficiencyDefinable (complClass C) := by
  rw [isSufficiencyDefinable_iff_complClass, complClass_complClass]

/-- Any frame class defined by possibility formulas over an arbitrary variable type `K` is
`IsPossibilityDefinable` over `ℕ`. -/
theorem isPossibilityDefinable_of_formulaSet {K : Type v} (Φ : Set (Formula τ K)) :
    IsPossibilityDefinable {B : BundledFrame.{u, w} τ | ∀ φ ∈ Φ, φ.ValidOnFrame B.toFrame} := by
  classical
  refine ⟨(fun φ : Formula τ K ↦
    (Formula.exists_nat_formula_validOnFrame_iff.{u, v, w} φ).choose) '' Φ, ?_⟩
  ext B
  simp only [Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun φ _ ↦
    ((Formula.exists_nat_formula_validOnFrame_iff.{u, v, w} φ).choose_spec.1 B.toFrame).symm

/-- Any frame class defined by sufficiency formulas over an arbitrary variable type `K` is
`IsSufficiencyDefinable` over `ℕ`. -/
theorem isSufficiencyDefinable_of_suffFormulaSet {K : Type v} (Ψ : Set (SuffFormula τ K)) :
    IsSufficiencyDefinable
      {B : BundledFrame.{u, w} τ | ∀ ψ ∈ Ψ, ψ.ValidOnFrame B.toFrame} := by
  rw [isSufficiencyDefinable_iff_complClass]
  have heq : complClass {B : BundledFrame.{u, w} τ | ∀ ψ ∈ Ψ, ψ.ValidOnFrame B.toFrame} =
      {B : BundledFrame.{u, w} τ |
        ∀ φ ∈ SuffFormula.toComplFormula '' Ψ, φ.ValidOnFrame B.toFrame} := by
    ext ⟨W, F⟩
    simp only [mem_complClass_iff, BundledFrame.compl_def, Set.mem_ofPred_eq, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      SuffFormula.validOnFrame_iff_toComplFormula, Frame.compl_compl]
  rw [heq]
  exact isPossibilityDefinable_of_formulaSet (SuffFormula.toComplFormula '' Ψ)

/-- Possibility-definable frame classes are closed under surjective bounded morphic images. -/
theorem IsPossibilityDefinable.mem_of_isBoundedMorphism_surjective
    {C : Set (BundledFrame.{u, w} τ)} (hC : IsPossibilityDefinable C)
    {B₁ B₂ : BundledFrame.{u, w} τ} {f : B₁.Carrier → B₂.Carrier}
    (hf : B₁.toFrame.IsBoundedMorphism B₂.toFrame f) (hsurj : Function.Surjective f)
    (hB₁ : B₁ ∈ C) : B₂ ∈ C := by
  obtain ⟨Φ, rfl⟩ := hC; exact fun φ hφ ↦ hf.validOnFrame_of_surjective hsurj (hB₁ φ hφ)

/-- Possibility-definable frame classes are closed under generated subframes. -/
theorem IsPossibilityDefinable.induce_mem_of_isGeneratedSubframe
    {C : Set (BundledFrame.{u, w} τ)} (hC : IsPossibilityDefinable C)
    {B : BundledFrame.{u, w} τ} {S : Set B.Carrier}
    (hS : B.toFrame.IsGeneratedSubframe S) (hB : B ∈ C) :
    BundledFrame.of S (B.toFrame.induce S) ∈ C := by
  obtain ⟨Φ, rfl⟩ := hC; exact fun φ hφ ↦ hS.validOnFrame_induce (hB φ hφ)

/-- Membership of an indexed disjoint union in a possibility-definable class is equivalent to
membership of all component frames. -/
theorem IsPossibilityDefinable.sigma_mem_iff {C : Set (BundledFrame.{u, w} τ)}
    (hC : IsPossibilityDefinable C) {α : Type w} {W : α → Type w}
    {F : ∀ a : α, Frame τ (W a)} :
    BundledFrame.of (Σ a : α, W a) (Frame.sigma F) ∈ C ↔
      ∀ a : α, BundledFrame.of (W a) (F a) ∈ C := by
  obtain ⟨Φ, rfl⟩ := hC
  exact ⟨fun h a φ hφ ↦ (Formula.validOnFrame_sigma_iff F φ).mp (h φ hφ) a,
    fun h φ hφ ↦ (Formula.validOnFrame_sigma_iff F φ).mpr fun a ↦ h a φ hφ⟩

/-- Possibility-definable frame classes are closed under indexed disjoint unions. -/
theorem IsPossibilityDefinable.sigma_mem {C : Set (BundledFrame.{u, w} τ)}
    (hC : IsPossibilityDefinable C) {α : Type w} {W : α → Type w}
    {F : ∀ a : α, Frame τ (W a)} (hF : ∀ a : α, BundledFrame.of (W a) (F a) ∈ C) :
    BundledFrame.of (Σ a : α, W a) (Frame.sigma F) ∈ C :=
  hC.sigma_mem_iff.mpr hF

/-- Sufficiency-definable frame classes are closed under surjective co-bounded morphic images. -/
theorem IsSufficiencyDefinable.mem_of_isCoBoundedMorphism_surjective
    {C : Set (BundledFrame.{u, w} τ)} (hC : IsSufficiencyDefinable C)
    {B₁ B₂ : BundledFrame.{u, w} τ} {f : B₁.Carrier → B₂.Carrier}
    (hf : B₁.toFrame.IsCoBoundedMorphism B₂.toFrame f) (hsurj : Function.Surjective f)
    (hB₁ : B₁ ∈ C) : B₂ ∈ C := by
  obtain ⟨Ψ, rfl⟩ := hC; exact fun ψ hψ ↦ hf.validOnFrame_suff_of_surjective hsurj (hB₁ ψ hψ)
end Definability

/-! ### 6. Separation of Possibility and Sufficiency Frame Definability -/

/-- Canonical unary similarity type `PUnit → ℕ` assigning operator arity `1`. -/
@[expose] def unaryArity : PUnit.{u + 1} → ℕ := fun _ ↦ 1

/-- The class of reflexive unary frames `{B | ∀ w, R(w, w)}`. -/
def reflexiveClass : Set (BundledFrame.{u, w} unaryArity) :=
  {B | ∀ w : B.Carrier, B.toFrame.rel PUnit.unit (fun _ ↦ w) w}

@[simp, grind =] theorem mem_reflexiveClass_iff {B : BundledFrame.{u, w} unaryArity} :
    B ∈ reflexiveClass.{u, w} ↔ ∀ w : B.Carrier, B.toFrame.rel PUnit.unit (fun _ ↦ w) w := Iff.rfl

/-- The class of irreflexive unary frames `{B | ∀ w, ¬ R(w, w)}`. -/
def irreflexiveClass : Set (BundledFrame.{u, w} unaryArity) :=
  {B | ∀ w : B.Carrier, ¬ B.toFrame.rel PUnit.unit (fun _ ↦ w) w}

@[simp, grind =] theorem mem_irreflexiveClass_iff {B : BundledFrame.{u, w} unaryArity} :
    B ∈ irreflexiveClass.{u, w} ↔
      ∀ w : B.Carrier, ¬ B.toFrame.rel PUnit.unit (fun _ ↦ w) w := Iff.rfl

/-- The complementary frame class of unary reflexive frames is unary irreflexive frames. -/
@[simp] theorem complClass_reflexiveClass :
    complClass (reflexiveClass.{u, w}) = irreflexiveClass.{u, w} := by
  ext ⟨W, F⟩; simp [BundledFrame.compl_def]

/-- The class of unary reflexive frames is possibility-definable, axiomatized by `p₀ → ◇ p₀`. -/
theorem isPossibilityDefinable_reflexiveClass :
    IsPossibilityDefinable (reflexiveClass.{u, w}) := by
  refine ⟨{(Formula.var 0).imp (.dia PUnit.unit (fun _ ↦ .var 0))}, ?_⟩
  ext B
  simp only [mem_reflexiveClass_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq,
    Formula.validOnFrame_iff, Formula.truthSet_imp, Formula.truthSet_var, Formula.truthSet_dia]
  constructor
  · intro hrefl val; ext w
    simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    by_cases hw : w ∈ val 0
    · exact Or.inr ⟨fun _ ↦ w, fun _ ↦ hw, hrefl w⟩
    · exact Or.inl hw
  · intro hval w
    have hw : w ∈ (Set.univ : Set B.Carrier) := trivial
    rw [← hval (fun _ ↦ {w})] at hw
    rcases hw with hw_not | ⟨xs, hxs, hrel⟩
    · exact False.elim (hw_not rfl)
    · have hxeq : xs = fun _ ↦ w := funext fun j ↦ hxs j
      rwa [← hxeq]

/-- The class of unary reflexive frames is not sufficiency-definable, witnessed by the
surjective co-bounded morphism from the two-element discrete reflexive frame onto the
one-element empty frame. -/
theorem not_isSufficiencyDefinable_reflexiveClass :
    ¬ IsSufficiencyDefinable (reflexiveClass.{u, w}) := by
  intro hSuff
  let F₁ : Frame unaryArity.{u} (ULift.{w} Bool) :=
    ⟨fun _ xs x ↦ xs ⟨0, Nat.zero_lt_one⟩ = x⟩
  let F₂ : Frame unaryArity.{u} (ULift.{w} Unit) := ⟨fun _ _ _ ↦ False⟩
  let f : ULift.{w} Bool → ULift.{w} Unit := fun _ ↦ ULift.up ()
  have hco : F₁.IsCoBoundedMorphism F₂ f := by
    refine ⟨fun _ _ _ _ h ↦ h, fun _ ys w _ ↦ ?_⟩
    refine ⟨fun _ ↦ ULift.up (!w.down), fun j ↦ ?_, fun heq ↦ ?_⟩
    · cases ys j; rfl
    · have hbd : (!w.down) = w.down := congrArg ULift.down heq
      cases hb : w.down <;> simp_all
  have hsurj : Function.Surjective f := fun ⟨()⟩ ↦ ⟨ULift.up false, rfl⟩
  have hmem₁ : BundledFrame.of (ULift.{w} Bool) F₁ ∈ reflexiveClass.{u, w} := fun _ ↦ rfl
  have hmem₂ := hSuff.mem_of_isCoBoundedMorphism_surjective
    (B₁ := BundledFrame.of (ULift.{w} Bool) F₁)
    (B₂ := BundledFrame.of (ULift.{w} Unit) F₂) hco hsurj hmem₁
  exact hmem₂ (ULift.up ())

/-- The class of unary irreflexive frames is sufficiency-definable. -/
theorem isSufficiencyDefinable_irreflexiveClass :
    IsSufficiencyDefinable (irreflexiveClass.{u, w}) := by
  rw [← complClass_reflexiveClass, ← isPossibilityDefinable_iff_complClass]
  exact isPossibilityDefinable_reflexiveClass

/-- The class of unary irreflexive frames is not possibility-definable. -/
theorem not_isPossibilityDefinable_irreflexiveClass :
    ¬ IsPossibilityDefinable (irreflexiveClass.{u, w}) := by
  rw [← complClass_reflexiveClass, ← isSufficiencyDefinable_iff_complClass]
  exact not_isSufficiencyDefinable_reflexiveClass

end PolyadicModal
