module

public import PaperLib.Analysis.CStarModelTheory.ContinuousSyntax

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Quantifier Hierarchy, Elementary and Existential Embeddings, and Directed Subalgebra Closure

This module defines quantifier-free, existential, and $\forall\exists$ formulas in the continuous
first-order logic of unital $C^*$-algebras, elementary embeddings, closed elementary subalgebras,
existential embeddings, existentially closed unital $C^*$-algebras, closure of classes under
directed unions of closed $*$-subalgebras, and concrete witnesses on $\mathbb{C}$ and
$M_2(\mathbb{C})$.

## Main declarations

- `CStarAlgebra.CStarFormula.IsQuantifierFree`, `CStarAlgebra.CStarFormula.IsExistential`,
  `CStarAlgebra.CStarFormula.IsForallExists`, `CStarAlgebra.IsForallExistsAxiomatizableClass`:
  quantifier hierarchy and $\forall\exists$-axiomatizability.
- `CStarAlgebra.IsElementaryCStarEmbedding`, `CStarAlgebra.IsElementarySubalgebra`,
  `CStarAlgebra.IsExistentialCStarEmbedding`, `CStarAlgebra.IsExistentiallyClosedCStarAlgebra`:
  elementary and existential embeddings, elementary subalgebras, and existentially closed
  unital $C^*$-algebras.
- `CStarAlgebra.IsCommutativeCStarAlgebra`,
  `CStarAlgebra.isForallExistsAxiomatizableClass_isCommutativeCStarAlgebra`,
  `CStarAlgebra.not_isExistentialCStarEmbedding_complexToCStarMatrixTwo`,
  `CStarAlgebra.not_isExistentiallyClosedCStarAlgebra_complex`: concrete witnesses.
- `CStarAlgebra.IsClosedUnderDirectedSubalgebras`,
  `CStarAlgebra.IsForallExistsAxiomatizableClass.isClosedUnderDirectedSubalgebras`,
  `CStarAlgebra.isClosedUnderDirectedSubalgebras_isCommutativeCStarAlgebra`: directed-subalgebra
  closure predicate, preservation for $\forall\exists$-axiomatizable classes, and witness.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CStarAlgebra

section SyntacticFragments

namespace CStarFormula

/-- A continuous logic formula is quantifier-free if it uses no `sSup` or `sInf` quantifiers. -/
inductive IsQuantifierFree : ∀ {n : ℕ}, CStarFormula n → Prop
  /-- Every atomic norm formula is quantifier-free. -/
  | norm {n : ℕ} (t : CStarTerm n) : IsQuantifierFree (.norm t)
  /-- A continuous connective applied to quantifier-free formulas is quantifier-free. -/
  | connective {n m : ℕ} (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)
      (φ : Fin m → CStarFormula n) :
      (∀ i, IsQuantifierFree (φ i)) → IsQuantifierFree (.connective f hf φ)

@[simp] lemma isQuantifierFree_norm {n : ℕ} (t : CStarTerm n) :
    (CStarFormula.norm t).IsQuantifierFree := .norm t

@[simp] lemma isQuantifierFree_connective_iff {n m : ℕ} (f : (Fin m → ℝ) → ℝ)
    (hf : Continuous f) (φ : Fin m → CStarFormula n) :
    (CStarFormula.connective f hf φ).IsQuantifierFree ↔ ∀ i, (φ i).IsQuantifierFree :=
  ⟨fun h ↦ by cases h; assumption, .connective f hf φ⟩

@[simp] lemma not_isQuantifierFree_sSup {n : ℕ} (φ : CStarFormula (n + 1)) :
    ¬ (CStarFormula.sSup φ).IsQuantifierFree := fun h ↦ by cases h

@[simp] lemma not_isQuantifierFree_sInf {n : ℕ} (φ : CStarFormula (n + 1)) :
    ¬ (CStarFormula.sInf φ).IsQuantifierFree := fun h ↦ by cases h

/-- A continuous logic formula is existential ($\inf$-prefix over a quantifier-free formula). -/
inductive IsExistential : ∀ {n : ℕ}, CStarFormula n → Prop
  /-- Every quantifier-free formula is existential. -/
  | of_isQuantifierFree {n : ℕ} {φ : CStarFormula n} : φ.IsQuantifierFree → IsExistential φ
  /-- Prepending an `sInf` quantifier preserves `IsExistential`. -/
  | sInf {n : ℕ} {φ : CStarFormula (n + 1)} : φ.IsExistential → IsExistential (.sInf φ)

/-- A continuous logic formula is $\forall\exists$ ($\sup$-prefix over an existential formula). -/
inductive IsForallExists : ∀ {n : ℕ}, CStarFormula n → Prop
  /-- Every existential formula is $\forall\exists$. -/
  | of_isExistential {n : ℕ} {φ : CStarFormula n} : φ.IsExistential → IsForallExists φ
  /-- Prepending an `sSup` quantifier preserves `IsForallExists`. -/
  | sSup {n : ℕ} {φ : CStarFormula (n + 1)} : φ.IsForallExists → IsForallExists (.sSup φ)

/-- Every injective unital $*$-algebra homomorphism preserves quantifier-free formula
evaluations. -/
theorem eval_starAlgHom_of_isQuantifierFree {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (Φ : A →⋆ₐ[ℂ] B) (hΦ : Function.Injective Φ) {n : ℕ} {φ : CStarFormula n}
    (hφ : φ.IsQuantifierFree) (ρ : Fin n → A) :
    φ.eval B (Φ ∘ ρ) = φ.eval A ρ := by
  induction hφ with
  | norm t => simp only [eval_norm, ← t.map_eval Φ ρ]; exact NonUnitalStarAlgHom.norm_map Φ hΦ _
  | connective _ _ _ _ ih => simp only [eval_connective, ih]

/-- Every injective unital $*$-algebra homomorphism decreases (or preserves) the evaluation of
existential formulas on unit-ball assignments. -/
theorem eval_starAlgHom_le_of_isExistential {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (Φ : A →⋆ₐ[ℂ] B) (hΦ : Function.Injective Φ) {n : ℕ} {φ : CStarFormula n}
    (hφ : φ.IsExistential) {ρ : Fin n → A} (hρ : ∀ k, ‖ρ k‖ ≤ 1) :
    φ.eval B (Φ ∘ ρ) ≤ φ.eval A ρ := by
  induction hφ with
  | of_isQuantifierFree hqf => exact (eval_starAlgHom_of_isQuantifierFree Φ hΦ hqf ρ).le
  | @sInf _ ψ _ ih =>
    refine le_csInf (image_unitBall_nonempty A _) ?_
    rintro _ ⟨a, ha, rfl⟩
    have hΦa : ‖Φ a‖ ≤ 1 := by rwa [NonUnitalStarAlgHom.norm_map Φ hΦ]
    have hΦρ : ∀ k, ‖(Φ ∘ ρ) k‖ ≤ 1 := fun k ↦ by
      simpa [NonUnitalStarAlgHom.norm_map Φ hΦ] using hρ k
    have hcons : Fin.cons (Φ a) (Φ ∘ ρ) = Φ ∘ Fin.cons a ρ := by
      ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
    have hle := csInf_le (ψ.bddBelow_image_unitBall B hΦρ) (Set.mem_image_of_mem _ hΦa)
    rw [hcons] at hle
    exact hle.trans (ih (norm_finCons_le hρ ha))

end CStarFormula

/-- A class `P` of unital C*-algebras in `Type u` is $\forall\exists$-axiomatizable if it is
axiomatized by a set of nonnegative $\forall\exists$ continuous sentences (representing the
continuous-logic $\forall\exists$ conditions $\sup_{\bar{x}} \inf_{\bar{y}} \varphi \le 0$). -/
def IsForallExistsAxiomatizableClass.{u} (P : ∀ (A : Type u) [CStarAlgebra A], Prop) : Prop :=
  ∃ T : Set CStarSentence,
    (∀ σ ∈ T, σ.IsForallExists ∧ ∀ (A : Type u) [CStarAlgebra A], 0 ≤ σ.eval A) ∧
    IsAxiomatizedBy P T

/-- Definitional unfolding of `CStarAlgebra.IsForallExistsAxiomatizableClass`. -/
theorem isForallExistsAxiomatizableClass_def.{u} {P : ∀ (A : Type u) [CStarAlgebra A], Prop} :
    IsForallExistsAxiomatizableClass P =
      (∃ T : Set CStarSentence,
        (∀ σ ∈ T, σ.IsForallExists ∧ ∀ (A : Type u) [CStarAlgebra A], 0 ≤ σ.eval A) ∧
        IsAxiomatizedBy P T) := rfl

@[simp] lemma isForallExistsAxiomatizableClass_iff.{u}
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop} :
    IsForallExistsAxiomatizableClass P ↔
      ∃ T : Set CStarSentence,
        (∀ σ ∈ T, σ.IsForallExists ∧ ∀ (A : Type u) [CStarAlgebra A], 0 ≤ σ.eval A) ∧
        IsAxiomatizedBy P T := Iff.rfl

/-- Every $\forall\exists$-axiomatizable class of unital C*-algebras is axiomatizable. -/
theorem IsForallExistsAxiomatizableClass.isAxiomatizableClass.{u}
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop} (hP : IsForallExistsAxiomatizableClass P) :
    IsAxiomatizableClass P :=
  let ⟨T, _, hT⟩ := hP; ⟨T, hT⟩

end SyntacticFragments

section Embeddings

universe u

/-- A unital $*$-algebra homomorphism `ι : A →⋆ₐ[ℂ] B` is an elementary embedding if it preserves
all continuous logic formulas on unit-ball assignments. -/
def IsElementaryCStarEmbedding {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) : Prop :=
  ∀ (n : ℕ) (φ : CStarFormula n) (ρ : Fin n → A),
    (∀ k, ‖ρ k‖ ≤ 1) → φ.eval A ρ = φ.eval B (ι ∘ ρ)

/-- Definitional unfolding of `CStarAlgebra.IsElementaryCStarEmbedding`. -/
theorem isElementaryCStarEmbedding_def {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) :
    IsElementaryCStarEmbedding ι =
      (∀ (n : ℕ) (φ : CStarFormula n) (ρ : Fin n → A),
        (∀ k, ‖ρ k‖ ≤ 1) → φ.eval A ρ = φ.eval B (ι ∘ ρ)) := rfl

@[simp] lemma isElementaryCStarEmbedding_iff {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} :
    IsElementaryCStarEmbedding ι ↔
      ∀ (n : ℕ) (φ : CStarFormula n) (ρ : Fin n → A),
        (∀ k, ‖ρ k‖ ≤ 1) → φ.eval A ρ = φ.eval B (ι ∘ ρ) := Iff.rfl

/-- A unital $*$-subalgebra `S : StarSubalgebra ℂ A` is an elementary subalgebra if it is closed
in `A` and its inclusion `S.subtype : S →⋆ₐ[ℂ] A` is an elementary embedding. -/
def IsElementarySubalgebra {A : Type*} [CStarAlgebra A] (S : StarSubalgebra ℂ A) : Prop :=
  IsClosed (S : Set A) ∧ ∀ [IsClosed (S : Set A)], IsElementaryCStarEmbedding S.subtype

/-- Definitional unfolding of `CStarAlgebra.IsElementarySubalgebra`. -/
theorem isElementarySubalgebra_def {A : Type*} [CStarAlgebra A] (S : StarSubalgebra ℂ A) :
    IsElementarySubalgebra S =
      (IsClosed (S : Set A) ∧ ∀ [IsClosed (S : Set A)], IsElementaryCStarEmbedding S.subtype) := rfl

@[simp] lemma isElementarySubalgebra_iff {A : Type*} [CStarAlgebra A] {S : StarSubalgebra ℂ A} :
    IsElementarySubalgebra S ↔
      IsClosed (S : Set A) ∧ ∀ [IsClosed (S : Set A)], IsElementaryCStarEmbedding S.subtype :=
  Iff.rfl

/-- Every elementary subalgebra of a unital C*-algebra is closed. -/
lemma IsElementarySubalgebra.isClosed {A : Type*} [CStarAlgebra A] {S : StarSubalgebra ℂ A}
    (hS : IsElementarySubalgebra S) : IsClosed (S : Set A) := hS.1

/-- The inclusion `S.subtype` of a closed elementary subalgebra is an elementary embedding. -/
lemma IsElementarySubalgebra.isElementaryCStarEmbedding {A : Type*} [CStarAlgebra A]
    {S : StarSubalgebra ℂ A} [IsClosed (S : Set A)] (hS : IsElementarySubalgebra S) :
    IsElementaryCStarEmbedding S.subtype := hS.2

/-- A unital $*$-algebra homomorphism `ι : A →⋆ₐ[ℂ] B` is an existential embedding if it is
injective and preserves all existential formulas on unit-ball assignments. -/
def IsExistentialCStarEmbedding {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) : Prop :=
  Function.Injective ι ∧
    ∀ (n : ℕ) (φ : CStarFormula n), φ.IsExistential →
      ∀ (ρ : Fin n → A), (∀ k, ‖ρ k‖ ≤ 1) → φ.eval A ρ = φ.eval B (ι ∘ ρ)

/-- Definitional unfolding of `CStarAlgebra.IsExistentialCStarEmbedding`. -/
theorem isExistentialCStarEmbedding_def {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ι : A →⋆ₐ[ℂ] B) :
    IsExistentialCStarEmbedding ι =
      (Function.Injective ι ∧
        ∀ (n : ℕ) (φ : CStarFormula n), φ.IsExistential →
          ∀ (ρ : Fin n → A), (∀ k, ‖ρ k‖ ≤ 1) → φ.eval A ρ = φ.eval B (ι ∘ ρ)) := rfl

@[simp] lemma isExistentialCStarEmbedding_iff {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} :
    IsExistentialCStarEmbedding ι ↔
      Function.Injective ι ∧
        ∀ (n : ℕ) (φ : CStarFormula n), φ.IsExistential →
          ∀ (ρ : Fin n → A), (∀ k, ‖ρ k‖ ≤ 1) → φ.eval A ρ = φ.eval B (ι ∘ ρ) := Iff.rfl

/-- Every existential embedding of unital C*-algebras is injective. -/
lemma IsExistentialCStarEmbedding.injective {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} (hι : IsExistentialCStarEmbedding ι) : Function.Injective ι := hι.1

/-- An existential embedding preserves the evaluation of every existential formula on unit-ball
assignments. -/
lemma IsExistentialCStarEmbedding.eval_eq {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} (hι : IsExistentialCStarEmbedding ι) {n : ℕ} {φ : CStarFormula n}
    (hφ : φ.IsExistential) {ρ : Fin n → A} (hρ : ∀ k, ‖ρ k‖ ≤ 1) :
    φ.eval A ρ = φ.eval B (ι ∘ ρ) := hι.2 n φ hφ ρ hρ

/-- A unital C*-algebra `A : Type u` is existentially closed if it is nontrivial and every
injective unital $*$-homomorphism `ι : A →⋆ₐ[ℂ] B` into `B : Type u` is existential. -/
def IsExistentiallyClosedCStarAlgebra (A : Type u) [CStarAlgebra A] : Prop :=
  Nontrivial A ∧
    ∀ (B : Type u) [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B),
      Function.Injective ι → IsExistentialCStarEmbedding ι

/-- Definitional unfolding of `CStarAlgebra.IsExistentiallyClosedCStarAlgebra`. -/
theorem isExistentiallyClosedCStarAlgebra_def (A : Type u) [CStarAlgebra A] :
    IsExistentiallyClosedCStarAlgebra A =
      (Nontrivial A ∧
        ∀ (B : Type u) [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B),
          Function.Injective ι → IsExistentialCStarEmbedding ι) := rfl

@[simp] lemma isExistentiallyClosedCStarAlgebra_iff {A : Type u} [CStarAlgebra A] :
    IsExistentiallyClosedCStarAlgebra A ↔
      Nontrivial A ∧
        ∀ (B : Type u) [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B),
          Function.Injective ι → IsExistentialCStarEmbedding ι := Iff.rfl

/-- Every existentially closed unital C*-algebra is nontrivial. -/
lemma IsExistentiallyClosedCStarAlgebra.nontrivial {A : Type u} [CStarAlgebra A]
    (hA : IsExistentiallyClosedCStarAlgebra A) : Nontrivial A := hA.1

/-- Every injective unital $*$-homomorphism out of an existentially closed unital C*-algebra is an
existential embedding. -/
lemma IsExistentiallyClosedCStarAlgebra.isExistentialCStarEmbedding {A B : Type u}
    [CStarAlgebra A] [CStarAlgebra B] (hA : IsExistentiallyClosedCStarAlgebra A)
    {ι : A →⋆ₐ[ℂ] B} (hι : Function.Injective ι) : IsExistentialCStarEmbedding ι := hA.2 B ι hι

namespace IsElementaryCStarEmbedding

/-- Every elementary embedding of unital C*-algebras is injective. -/
theorem injective {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {ι : A →⋆ₐ[ℂ] B}
    (hι : IsElementaryCStarEmbedding ι) : Function.Injective ι := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  let c : ℝ := (max ‖a‖ 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (lt_max_of_lt_right zero_lt_one)
  have h_eq := hι 1 (.norm (.var 0)) (fun _ ↦ c • a)
    (fun _ ↦ CStarUltraproduct.norm_inv_max_norm_one_smul_le A a)
  have h_map : ι (c • a) = 0 := by rw [← Complex.coe_smul, map_smul, ha, smul_zero]
  have h_zero : ‖c • a‖ = 0 := by simpa [Function.comp_apply, h_map] using h_eq
  rw [norm_eq_zero, smul_eq_zero] at h_zero
  exact h_zero.resolve_left hc_pos.ne'

/-- Every elementary embedding induces an elementary equivalence between domain and codomain. -/
theorem elementarilyEquivalent {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {ι : A →⋆ₐ[ℂ] B}
    (hι : IsElementaryCStarEmbedding ι) : ElementarilyEquivalent A B := fun σ ↦ by
  have h : (ι ∘ Fin.elim0) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [CStarSentence.eval_def, h] using hι 0 σ Fin.elim0 (fun k ↦ Fin.elim0 k)

/-- Every elementary embedding is an existential embedding. -/
theorem isExistentialCStarEmbedding {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} (hι : IsElementaryCStarEmbedding ι) : IsExistentialCStarEmbedding ι :=
  ⟨hι.injective, fun n φ _ ρ hρ ↦ hι n φ ρ hρ⟩

/-- The identity $*$-homomorphism is an elementary embedding. -/
theorem id (A : Type*) [CStarAlgebra A] : IsElementaryCStarEmbedding (StarAlgHom.id ℂ A) :=
  fun _ _ _ _ ↦ rfl

/-- Composition of elementary embeddings is an elementary embedding. -/
theorem comp {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    {ι₁ : A →⋆ₐ[ℂ] B} {ι₂ : B →⋆ₐ[ℂ] C}
    (h₂ : IsElementaryCStarEmbedding ι₂) (h₁ : IsElementaryCStarEmbedding ι₁) :
    IsElementaryCStarEmbedding (ι₂.comp ι₁) := fun n φ ρ hρ ↦ by
  have h₁ρ : ∀ k, ‖(ι₁ ∘ ρ) k‖ ≤ 1 := fun k ↦ by
    simpa [NonUnitalStarAlgHom.norm_map ι₁ h₁.injective] using hρ k
  exact (h₁ n φ ρ hρ).trans (h₂ n φ (ι₁ ∘ ρ) h₁ρ)

/-- Every unital $*$-algebra isomorphism is an elementary embedding. -/
theorem of_starAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (Φ : A ≃⋆ₐ[ℂ] B) :
    IsElementaryCStarEmbedding Φ.toStarAlgHom := fun _ φ ρ _ ↦ (φ.eval_starAlgEquiv Φ ρ).symm

end IsElementaryCStarEmbedding

/-- The diagonal embedding `diagStarAlgHom ω A : A →⋆ₐ[ℂ] CStarUltrapower ω A` is elementary. -/
theorem CStarUltrapower.isElementaryCStarEmbedding_diagStarAlgHom {I : Type*} (ω : Ultrafilter I)
    (A : Type*) [CStarAlgebra A] :
    IsElementaryCStarEmbedding (CStarUltrapower.diagStarAlgHom ω A) :=
  fun _ φ _ hρ ↦ (CStarUltrapower.eval_formula_diagStarAlgHom ω A φ hρ).symm

/-- The top $*$-subalgebra `⊤ : StarSubalgebra ℂ A` is an elementary subalgebra of `A`. -/
theorem isElementarySubalgebra_top (A : Type*) [CStarAlgebra A] :
    IsElementarySubalgebra (⊤ : StarSubalgebra ℂ A) := by
  refine ⟨isClosed_univ, fun {_} ↦ ?_⟩
  let Φ : (⊤ : StarSubalgebra ℂ A) ≃⋆ₐ[ℂ] A :=
    StarAlgEquiv.ofBijective (⊤ : StarSubalgebra ℂ A).subtype
      ⟨Subtype.val_injective, fun a ↦ ⟨⟨a, trivial⟩, rfl⟩⟩
  exact IsElementaryCStarEmbedding.of_starAlgEquiv Φ

/-- A closed elementary subalgebra is elementarily equivalent to the ambient C*-algebra. -/
theorem IsElementarySubalgebra.elementarilyEquivalent {A : Type*} [CStarAlgebra A]
    {S : StarSubalgebra ℂ A} [IsClosed (S : Set A)] (hS : IsElementarySubalgebra S) :
    ElementarilyEquivalent S A := hS.isElementaryCStarEmbedding.elementarilyEquivalent

namespace IsExistentialCStarEmbedding

/-- The identity $*$-homomorphism is an existential embedding. -/
theorem id (A : Type*) [CStarAlgebra A] : IsExistentialCStarEmbedding (StarAlgHom.id ℂ A) :=
  (IsElementaryCStarEmbedding.id A).isExistentialCStarEmbedding

/-- Composition of existential embeddings is an existential embedding. -/
theorem comp {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    {ι₁ : A →⋆ₐ[ℂ] B} {ι₂ : B →⋆ₐ[ℂ] C}
    (h₂ : IsExistentialCStarEmbedding ι₂) (h₁ : IsExistentialCStarEmbedding ι₁) :
    IsExistentialCStarEmbedding (ι₂.comp ι₁) :=
  ⟨h₂.injective.comp h₁.injective, fun n φ hφ ρ hρ ↦ by
    have h₁ρ : ∀ k, ‖(ι₁ ∘ ρ) k‖ ≤ 1 := fun k ↦ by
      simpa [NonUnitalStarAlgHom.norm_map ι₁ h₁.injective] using hρ k
    exact (h₁.eval_eq hφ hρ).trans (h₂.eval_eq hφ h₁ρ)⟩

end IsExistentialCStarEmbedding

end Embeddings

section Witnesses

universe u

/-- The commutator term `x * y - y * x` in two de Bruijn variables. -/
def commutatorTerm : CStarTerm 2 :=
  .add (.mul (.var 1) (.var 0)) (.neg (.mul (.var 0) (.var 1)))

@[simp] lemma eval_commutatorTerm (A : Type*) [CStarAlgebra A] (x y : A) :
    commutatorTerm.eval A (Fin.cons y (Fin.cons x Fin.elim0)) = x * y - y * x := by
  simp [commutatorTerm, sub_eq_add_neg]

/-- The $\forall\exists$ sentence $\sup_{\|x\| \le 1} \sup_{\|y\| \le 1} \|xy - yx\|$. -/
def commutatorSentence : CStarSentence := .sSup (.sSup (.norm commutatorTerm))

lemma isForallExists_commutatorSentence : commutatorSentence.IsForallExists :=
  .sSup (.sSup (.of_isExistential (.of_isQuantifierFree (.norm _))))

/-- The class predicate of commutative unital C*-algebras. -/
def IsCommutativeCStarAlgebra (A : Type u) [CStarAlgebra A] : Prop :=
  ∀ x y : A, x * y = y * x

@[simp] lemma isCommutativeCStarAlgebra_iff (A : Type u) [CStarAlgebra A] :
    IsCommutativeCStarAlgebra A ↔ ∀ x y : A, x * y = y * x := Iff.rfl

private lemma norm_commutator_le_eval_commutatorSentence {A : Type*} [CStarAlgebra A]
    {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x * y - y * x‖ ≤ commutatorSentence.eval A := by
  let ψ₁ : CStarFormula 2 := .norm commutatorTerm
  let ψ₀ : CStarFormula 1 := .sSup ψ₁
  have hx' : ∀ k : Fin 1, ‖(Fin.cons x Fin.elim0 : Fin 1 → A) k‖ ≤ 1 :=
    CStarFormula.norm_finCons_le (fun k ↦ Fin.elim0 k) hx
  have h₁ : ‖x * y - y * x‖ ≤ ψ₀.eval A (Fin.cons x Fin.elim0) := by
    rw [← eval_commutatorTerm A x y, ← CStarFormula.eval_norm]
    exact le_csSup (ψ₁.bddAbove_image_unitBall A hx') (Set.mem_image_of_mem _ hy)
  have h₂ : ψ₀.eval A (Fin.cons x Fin.elim0) ≤ commutatorSentence.eval A :=
    le_csSup (ψ₀.bddAbove_image_unitBall A fun k ↦ Fin.elim0 k) (Set.mem_image_of_mem _ hx)
  exact h₁.trans h₂

/-- `commutatorSentence` evaluates nonnegatively on every unital C*-algebra. -/
lemma eval_commutatorSentence_nonneg (A : Type*) [CStarAlgebra A] :
    0 ≤ commutatorSentence.eval A := by
  have h0 : (0 : ℝ) ≤ ‖(0 : A) * 0 - 0 * 0‖ := norm_nonneg _
  exact h0.trans (norm_commutator_le_eval_commutatorSentence (by simp) (by simp))

/-- A unital C*-algebra `A` is commutative iff `commutatorSentence ∈ cstarTheory A`. -/
theorem isCommutativeCStarAlgebra_iff_mem_cstarTheory (A : Type u) [CStarAlgebra A] :
    IsCommutativeCStarAlgebra A ↔ commutatorSentence ∈ cstarTheory A := by
  rw [mem_cstarTheory_iff]
  constructor
  · intro hcomm
    have hzero : ∀ (g : A → ℝ), (∀ a, g a = 0) →
        SupSet.sSup (g '' { a : A | ‖a‖ ≤ 1 }) = 0 := fun g hg ↦ by
      have heq : g '' { a : A | ‖a‖ ≤ 1 } = {0} := by
        ext r; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_singleton_iff, hg]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, by simp, hr.symm⟩⟩
      rw [heq, csSup_singleton]
    refine hzero _ fun x ↦ hzero _ fun y ↦ ?_
    rw [CStarFormula.eval_norm, eval_commutatorTerm, hcomm x y, sub_self, norm_zero]
  · intro h_zero x y
    let cx : ℝ := (max ‖x‖ 1)⁻¹
    let cy : ℝ := (max ‖y‖ 1)⁻¹
    have hcx : 0 < max ‖x‖ 1 := lt_max_of_lt_right zero_lt_one
    have hcy : 0 < max ‖y‖ 1 := lt_max_of_lt_right zero_lt_one
    have h_comm : (cx • x) * (cy • y) - (cy • y) * (cx • x) = 0 := by
      rw [← norm_le_zero_iff]
      exact (norm_commutator_le_eval_commutatorSentence
        (CStarUltraproduct.norm_inv_max_norm_one_smul_le A x)
        (CStarUltraproduct.norm_inv_max_norm_one_smul_le A y)).trans h_zero.le
    have h_smul : (cx • x) * (cy • y) - (cy • y) * (cx • x) = (cx * cy) • (x * y - y * x) := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm cy cx, ← smul_sub]
    rw [h_smul, smul_eq_zero] at h_comm
    exact sub_eq_zero.mp (h_comm.resolve_left
      (mul_ne_zero (inv_ne_zero hcx.ne') (inv_ne_zero hcy.ne')))

/-- `IsCommutativeCStarAlgebra` is axiomatized by `{commutatorSentence}`. -/
theorem isAxiomatizedBy_commutatorSentence :
    IsAxiomatizedBy IsCommutativeCStarAlgebra.{u} {commutatorSentence} := fun A _ ↦ by
  rw [Set.singleton_subset_iff]; exact isCommutativeCStarAlgebra_iff_mem_cstarTheory A

/-- `IsCommutativeCStarAlgebra` is $\forall\exists$-axiomatizable. -/
theorem isForallExistsAxiomatizableClass_isCommutativeCStarAlgebra :
    IsForallExistsAxiomatizableClass IsCommutativeCStarAlgebra.{u} :=
  ⟨{commutatorSentence},
    fun _ hσ ↦ (Set.mem_singleton_iff.mp hσ) ▸
      ⟨isForallExists_commutatorSentence, fun A _ ↦ eval_commutatorSentence_nonneg A⟩,
    isAxiomatizedBy_commutatorSentence⟩

/-- `IsCommutativeCStarAlgebra` is axiomatizable. -/
theorem isAxiomatizableClass_isCommutativeCStarAlgebra :
    IsAxiomatizableClass IsCommutativeCStarAlgebra.{u} :=
  isForallExistsAxiomatizableClass_isCommutativeCStarAlgebra.isAxiomatizableClass

/-- `IsCommutativeCStarAlgebra` is semantically axiomatizable. -/
theorem isSemanticallyAxiomatizableClass_isCommutativeCStarAlgebra :
    IsSemanticallyAxiomatizableClass IsCommutativeCStarAlgebra.{u} :=
  isAxiomatizableClass_isCommutativeCStarAlgebra.isSemanticallyAxiomatizableClass

/-- Positive witness: `ℂ` is commutative. -/
theorem isCommutativeCStarAlgebra_complex : IsCommutativeCStarAlgebra ℂ := mul_comm

/-- Negative witness: $M_2(\mathbb{C})$ is not commutative. -/
theorem not_isCommutativeCStarAlgebra_cstarMatrix_two :
    ¬ IsCommutativeCStarAlgebra (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  let e₀₁ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 0 1 1)
  let e₁₀ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 1 0 1)
  have h_eq := congr_arg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (h e₀₁ e₁₀)
  simp [e₀₁, e₁₀, CStarMatrix.mul_apply, Fin.sum_univ_two] at h_eq

/-- Non-tautology witness: `ℂ` and $M_2(\mathbb{C})$ are not elementarily equivalent. -/
theorem not_elementarilyEquivalent_complex_cstarMatrix_two :
    ¬ ElementarilyEquivalent ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  fun h ↦ not_isCommutativeCStarAlgebra_cstarMatrix_two
    ((isAxiomatizableClass_isCommutativeCStarAlgebra.of_elementarilyEquivalent h).mp
      isCommutativeCStarAlgebra_complex)

/-- Non-tautology witness: `IsCommutativeCStarAlgebra` is not axiomatized by `∅`. -/
theorem not_isAxiomatizedBy_isCommutativeCStarAlgebra_empty :
    ¬ IsAxiomatizedBy IsCommutativeCStarAlgebra.{0} ∅ :=
  fun h ↦ not_isCommutativeCStarAlgebra_cstarMatrix_two
    ((h (CStarMatrix (Fin 2) (Fin 2) ℂ)).mpr (Set.empty_subset _))

/-- The canonical scalar unital $*$-algebra embedding
$\mathbb{C} \hookrightarrow M_2(\mathbb{C})$. -/
noncomputable def complexToCStarMatrixTwo : ℂ →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ where
  toFun c := algebraMap ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) c
  map_one' := map_one _
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' _ := rfl
  map_star' c := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [CStarMatrix.star_apply, CStarMatrix.algebraMap_apply]

/-- The scalar embedding $\mathbb{C} \hookrightarrow M_2(\mathbb{C})$ is injective. -/
theorem injective_complexToCStarMatrixTwo : Function.Injective complexToCStarMatrixTwo := by
  intro c₁ c₂ h
  have h00 := congr_arg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simpa [complexToCStarMatrixTwo, CStarMatrix.algebraMap_apply] using h00

private def nilpotentUnitBody : CStarFormula 1 :=
  let x : CStarTerm 1 := .var 0
  let t₁ : CStarTerm 1 := .mul x x
  let t₂ : CStarTerm 1 := .add (.add (.mul (.star x) x) (.mul x (.star x))) (.neg .one)
  .connective (fun v : Fin 2 → ℝ ↦ v 0 + v 1) (by fun_prop) ![.norm t₁, .norm t₂]

private def nilpotentUnitSentence : CStarSentence := .sInf nilpotentUnitBody

private lemma isExistential_nilpotentUnitSentence : nilpotentUnitSentence.IsExistential :=
  .sInf (.of_isQuantifierFree (.connective _ _ _ fun i ↦ by fin_cases i <;> simp))

private lemma eval_nilpotentUnitSentence_complex_ge :
    (1 / 2 : ℝ) ≤ nilpotentUnitSentence.eval ℂ := by
  refine le_csInf (CStarFormula.image_unitBall_nonempty ℂ _) ?_
  rintro _ ⟨z, _, rfl⟩
  have hmul : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hmul' : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h_inner : star z * z + z * star z + -(1 : ℂ) = ((2 * ‖z‖ ^ 2 - 1 : ℝ) : ℂ) := by
    rw [hmul, hmul']; push_cast; ring
  change (1 / 2 : ℝ) ≤ ‖z * z‖ + ‖star z * z + z * star z + -(1 : ℂ)‖
  rw [norm_mul, ← sq, h_inner, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt (2 * ‖z‖ ^ 2 - 1) 0 with h | h
  · rw [abs_of_nonpos h]; linarith
  · rw [abs_of_pos h]; linarith

private lemma eval_nilpotentUnitSentence_cstarMatrix_two_le :
    nilpotentUnitSentence.eval (CStarMatrix (Fin 2) (Fin 2) ℂ) ≤ 0 := by
  let e₀₁ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 0 1 1)
  let e₁₁ : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 1 1 1)
  have he₁₁_star : star e₁₁ = e₁₁ := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [e₁₁, CStarMatrix.star_apply]
  have he₁₁_sq : e₁₁ * e₁₁ = e₁₁ := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [e₁₁, CStarMatrix.mul_apply, Fin.sum_univ_two]
  have he₁₁_norm : ‖e₁₁‖ ≤ 1 := by
    have hsq : ‖e₁₁‖ * ‖e₁₁‖ = ‖e₁₁‖ := by rw [← CStarRing.norm_star_mul_self, he₁₁_star, he₁₁_sq]
    nlinarith [norm_nonneg e₁₁]
  have he₀₁_star_mul : star e₀₁ * e₀₁ = e₁₁ := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [e₀₁, e₁₁, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two]
  have he₀₁_norm : ‖e₀₁‖ ≤ 1 := by
    have hsq : ‖e₀₁‖ * ‖e₀₁‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, he₀₁_star_mul]; exact he₁₁_norm
    nlinarith [norm_nonneg e₀₁]
  have he₀₁_sq : e₀₁ * e₀₁ = 0 := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [e₀₁, CStarMatrix.mul_apply, Fin.sum_univ_two]
  have he₀₁_sum : star e₀₁ * e₀₁ + e₀₁ * star e₀₁ + -(1 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [e₀₁, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two]
  have hle : nilpotentUnitSentence.eval (CStarMatrix (Fin 2) (Fin 2) ℂ) ≤
      nilpotentUnitBody.eval (CStarMatrix (Fin 2) (Fin 2) ℂ) (Fin.cons e₀₁ Fin.elim0) :=
    csInf_le (nilpotentUnitBody.bddBelow_image_unitBall (CStarMatrix (Fin 2) (Fin 2) ℂ)
      (ρ := Fin.elim0) fun k ↦ Fin.elim0 k) (Set.mem_image_of_mem _ he₀₁_norm)
  have hval : ‖e₀₁ * e₀₁‖ + ‖star e₀₁ * e₀₁ + e₀₁ * star e₀₁ + -(1 : _)‖ = 0 := by
    rw [he₀₁_sq, he₀₁_sum, norm_zero, add_zero]
  exact hle.trans (by simpa [nilpotentUnitBody] using hval.le)

/-- Non-tautology witness: $\mathbb{C} \hookrightarrow M_2(\mathbb{C})$ is not an existential
embedding. -/
theorem not_isExistentialCStarEmbedding_complexToCStarMatrixTwo :
    ¬ IsExistentialCStarEmbedding complexToCStarMatrixTwo := by
  intro h
  have h_eq := h.2 0 nilpotentUnitSentence isExistential_nilpotentUnitSentence Fin.elim0
    (fun k ↦ Fin.elim0 k)
  have h_elim : (complexToCStarMatrixTwo ∘ Fin.elim0) = Fin.elim0 := Subsingleton.elim _ _
  rw [h_elim] at h_eq
  have h1 := eval_nilpotentUnitSentence_complex_ge
  have h2 := eval_nilpotentUnitSentence_cstarMatrix_two_le
  change nilpotentUnitSentence.eval ℂ =
    nilpotentUnitSentence.eval (CStarMatrix (Fin 2) (Fin 2) ℂ) at h_eq
  linarith

/-- Non-tautology witness: `ℂ` is not an existentially closed unital C*-algebra. -/
theorem not_isExistentiallyClosedCStarAlgebra_complex :
    ¬ IsExistentiallyClosedCStarAlgebra ℂ :=
  fun h ↦ not_isExistentialCStarEmbedding_complexToCStarMatrixTwo
    (h.2 (CStarMatrix (Fin 2) (Fin 2) ℂ) complexToCStarMatrixTwo
      injective_complexToCStarMatrixTwo)

end Witnesses


section DirectedSubalgebras

universe u

/-- A class `P` of unital $C^*$-algebras in `Type u` is closed under directed unions of closed
$*$-subalgebras if whenever `ℱ` is a directed family of closed $*$-subalgebras of `A` with dense
union whose members all satisfy `P`, then `A` satisfies `P`. -/
def IsClosedUnderDirectedSubalgebras (P : ∀ (A : Type u) [CStarAlgebra A], Prop) : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (ℱ : Set (StarSubalgebra ℂ A)),
    DirectedOn (· ≤ ·) ℱ →
    Dense (⋃ C ∈ ℱ, (C : Set A)) →
    (∀ C ∈ ℱ, ∃ hC : IsClosed (C : Set A),
      @P C (StarSubalgebra.cstarAlgebra C (h_closed := hC))) →
    P A

@[simp]
lemma isClosedUnderDirectedSubalgebras_iff {P : ∀ (A : Type u) [CStarAlgebra A], Prop} :
    IsClosedUnderDirectedSubalgebras P ↔
      ∀ (A : Type u) [CStarAlgebra A] (ℱ : Set (StarSubalgebra ℂ A)),
        DirectedOn (· ≤ ·) ℱ → Dense (⋃ C ∈ ℱ, (C : Set A)) →
        (∀ C ∈ ℱ, ∃ hC : IsClosed (C : Set A),
          @P C (StarSubalgebra.cstarAlgebra C (h_closed := hC))) → P A := Iff.rfl

private lemma exists_unitBall_mem_of_dense_directed {A : Type u} [CStarAlgebra A]
    {ℱ : Set (StarSubalgebra ℂ A)} (hdir : DirectedOn (· ≤ ·) ℱ)
    (hdense : Dense (⋃ C ∈ ℱ, (C : Set A))) {n : ℕ} (ρ : Fin n → A) (hρ : ∀ k, ‖ρ k‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ∈ ℱ, ∃ ρ' : Fin n → C, (∀ k, ‖ρ' k‖ ≤ 1) ∧ ∀ k, ‖(ρ' k : A) - ρ k‖ < δ := by
  have hℱ_ne : ℱ.Nonempty := by
    obtain ⟨_, hx⟩ := hdense.nonempty
    rcases Set.mem_iUnion₂.mp hx with ⟨C, hC, _⟩
    exact ⟨C, hC⟩
  have hex : ∀ k : Fin n, ∃ C ∈ ℱ, ∃ x : C, ‖x‖ ≤ 1 ∧ ‖(x : A) - ρ k‖ < δ := fun k ↦ by
    obtain ⟨y, hy_dist, hy_mem⟩ := Metric.dense_iff.mp hdense (ρ k) (δ / 2) (half_pos hδ)
    rcases Set.mem_iUnion₂.mp hy_mem with ⟨C, hC, hyC⟩
    let c : ℝ := (max ‖y‖ 1)⁻¹
    let x : C := ⟨c • y, C.smul_mem hyC (c : ℂ)⟩
    have hx_norm : ‖x‖ ≤ 1 := by
      simpa [x, c] using CStarUltraproduct.norm_inv_max_norm_one_smul_le A y
    have hy_close : ‖y - ρ k‖ < δ / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy_dist
    have hxy : ‖(x : A) - y‖ ≤ max ‖y‖ 1 - 1 := by
      have hm_pos : 0 < max ‖y‖ 1 := lt_max_of_lt_right zero_lt_one
      have hdiff : (x : A) - y = (c - 1) • y := by
        change c • y - y = (c - 1) • y; rw [sub_smul, one_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      have hc_le : c ≤ 1 := inv_le_one_of_one_le₀ (le_max_right _ _)
      rw [abs_of_nonpos (sub_nonpos.mpr hc_le), neg_sub]
      calc (1 - c) * ‖y‖ ≤ (1 - c) * max ‖y‖ 1 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hc_le)
        _ = max ‖y‖ 1 - 1 := by
            rw [sub_mul, one_mul, inv_mul_cancel₀ hm_pos.ne']
    have hmax_sub : max ‖y‖ 1 - 1 < δ / 2 := by
      have hy_le : ‖y‖ ≤ 1 + ‖y - ρ k‖ := by
        calc ‖y‖ = ‖(y - ρ k) + ρ k‖ := by abel_nf
          _ ≤ ‖y - ρ k‖ + ‖ρ k‖ := norm_add_le _ _
          _ ≤ 1 + ‖y - ρ k‖ := by linarith [hρ k]
      have : max ‖y‖ 1 ≤ 1 + ‖y - ρ k‖ := max_le hy_le (by linarith [norm_nonneg (y - ρ k)])
      linarith
    have hx_close : ‖(x : A) - ρ k‖ < δ := by
      calc ‖(x : A) - ρ k‖ = ‖((x : A) - y) + (y - ρ k)‖ := by abel_nf
        _ ≤ ‖(x : A) - y‖ + ‖y - ρ k‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add (hxy.trans_lt hmax_sub) hy_close
        _ = δ := add_halves δ
    exact ⟨C, hC, x, hx_norm, hx_close⟩
  choose Ck hCk_mem xk hxk_norm hxk_close using hex
  have hfin : ∀ s : Finset (Fin n), ∃ C ∈ ℱ, ∀ k ∈ s, Ck k ≤ C := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · obtain ⟨C₀, hC₀⟩ := hℱ_ne; exact ⟨C₀, hC₀, fun _ h ↦ nomatch h⟩
    · intro a s _ ⟨C₀, hC₀, hle⟩
      obtain ⟨C, hC, h1, h2⟩ := hdir (Ck a) (hCk_mem a) C₀ hC₀
      refine ⟨C, hC, fun k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact h1
      · exact (hle k hks).trans h2
  obtain ⟨C, hC, hle⟩ := hfin Finset.univ
  refine ⟨C, hC, fun k ↦ ⟨(xk k : A), hle k (Finset.mem_univ k) (xk k).property⟩,
    fun k ↦ hxk_norm k, fun k ↦ hxk_close k⟩

private lemma eval_le_of_isForallExists_directed {A : Type u} [CStarAlgebra A]
    {ℱ : Set (StarSubalgebra ℂ A)} (hdir : DirectedOn (· ≤ ·) ℱ)
    (hdense : Dense (⋃ C ∈ ℱ, (C : Set A)))
    (hclosed : ∀ C ∈ ℱ, IsClosed (C : Set A)) {n : ℕ} {φ : CStarFormula n}
    (hφ : φ.IsForallExists) {b : ℝ}
    (hb : ∀ C (hC : C ∈ ℱ), ∀ (ρ : Fin n → C), (∀ k, ‖ρ k‖ ≤ 1) →
      @CStarFormula.eval C (StarSubalgebra.cstarAlgebra C (h_closed := hclosed C hC)) n ρ φ ≤ b) :
    ∀ (ρ : Fin n → A), (∀ k, ‖ρ k‖ ≤ 1) → φ.eval A ρ ≤ b := by
  induction hφ generalizing b with
  | @of_isExistential n ψ hψ =>
    intro ρ hρ
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, huc⟩ := ψ.exists_delta_eval_sub_lt.{u} hε
    obtain ⟨C, hC, ρ', hρ', hclose⟩ := exists_unitBall_mem_of_dense_directed hdir hdense ρ hρ hδ
    let _ : IsClosed (C : Set A) := hclosed C hC
    have hdiff : |ψ.eval A ρ - ψ.eval A (C.subtype ∘ ρ')| < ε :=
      huc A hρ (fun k ↦ hρ' k) fun k ↦ by
        rw [norm_sub_rev]; exact hclose k
    have hex_le : ψ.eval A (C.subtype ∘ ρ') ≤ ψ.eval C ρ' :=
      ψ.eval_starAlgHom_le_of_isExistential C.subtype Subtype.val_injective hψ hρ'
    have hC_le : ψ.eval C ρ' ≤ b := hb C hC ρ' hρ'
    linarith [(abs_sub_le_iff.mp hdiff.le).1]
  | @sSup n ψ _ ih =>
    intro ρ hρ
    refine csSup_le (CStarFormula.image_unitBall_nonempty A _) ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ih (fun C hC ρ' hρ' ↦ ?_) (Fin.cons a ρ) (CStarFormula.norm_finCons_le hρ ha)
    let _ : IsClosed (C : Set A) := hclosed C hC
    have hmem : ψ.eval C ρ' ∈
        (fun x : C ↦ ψ.eval C (Fin.cons x (Fin.tail ρ'))) '' { x : C | ‖x‖ ≤ 1 } :=
      ⟨ρ' 0, hρ' 0, by simp [Fin.cons_self_tail]⟩
    have hle_sSup : ψ.eval C ρ' ≤ (CStarFormula.sSup ψ).eval C (Fin.tail ρ') :=
      le_csSup (ψ.bddAbove_image_unitBall C fun k ↦ hρ' k.succ) hmem
    exact hle_sSup.trans (hb C hC (Fin.tail ρ') fun k ↦ hρ' k.succ)

/-- **Converse of Continuous Chang–Łoś–Suszko**: every $\forall\exists$-axiomatizable class of
unital $C^*$-algebras in `Type u` is closed under directed unions of closed $*$-subalgebras. -/
theorem IsForallExistsAxiomatizableClass.isClosedUnderDirectedSubalgebras
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop} (hP : IsForallExistsAxiomatizableClass P) :
    IsClosedUnderDirectedSubalgebras P := by
  obtain ⟨T, hT_fe, hT_ax⟩ := hP
  intro A _ ℱ hdir hdense hℱ
  rw [hT_ax A]
  intro σ hσ
  rw [mem_cstarTheory_iff]
  obtain ⟨hσ_fe, hσ_nonneg⟩ := hT_fe σ hσ
  have hclosed : ∀ C ∈ ℱ, IsClosed (C : Set A) := fun C hC ↦ (hℱ C hC).1
  have hle : σ.eval A ≤ 0 := by
    have hsub : ∀ C (hC : C ∈ ℱ), ∀ (ρ : Fin 0 → C), (∀ k, ‖ρ k‖ ≤ 1) →
        @CStarFormula.eval C (StarSubalgebra.cstarAlgebra C (h_closed := hclosed C hC)) 0 ρ σ ≤
          0 := by
      intro C hC ρ _
      have hρ_eq : ρ = Fin.elim0 := Subsingleton.elim _ _
      rw [hρ_eq]
      obtain ⟨hC_closed, hPC⟩ := hℱ C hC
      let _ : CStarAlgebra C := StarSubalgebra.cstarAlgebra C (h_closed := hC_closed)
      exact (mem_cstarTheory_iff.mp (((hT_ax C).mp hPC) hσ)).le
    exact eval_le_of_isForallExists_directed hdir hdense hclosed hσ_fe hsub Fin.elim0
      (fun k ↦ Fin.elim0 k)
  exact le_antisymm hle (hσ_nonneg A)

/-- Concrete witness: `IsCommutativeCStarAlgebra` is closed under directed unions of closed
$*$-subalgebras. -/
theorem isClosedUnderDirectedSubalgebras_isCommutativeCStarAlgebra :
    IsClosedUnderDirectedSubalgebras IsCommutativeCStarAlgebra.{u} :=
  isForallExistsAxiomatizableClass_isCommutativeCStarAlgebra.isClosedUnderDirectedSubalgebras

end DirectedSubalgebras

end CStarAlgebra
