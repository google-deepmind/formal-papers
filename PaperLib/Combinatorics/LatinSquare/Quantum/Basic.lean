module

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Quantum Latin Squares, Isotopism, Classicality, and Orthogonality

This module develops the foundational theory of quantum Latin squares (`QuantumLatinSquareOn α`)
over arbitrary finite carriers `α`, including row and column orthonormal bases, canonical
embedding of classical Latin squares, quantum isotopisms and single-square classicality
characterizations, classicality for carriers of cardinality at most two, and pairwise and
mutual orthogonality via tensor products of complex Euclidean spaces. All declarations rely
only on standard Lean axioms.

## Main declarations

- `QuantumLatinSquareOn`, `QuantumLatinSquareOn.rowBasis`, `QuantumLatinSquareOn.colBasis`,
  `QuantumLatinSquareOn.ofLatinSquare`: bundled quantum Latin squares, row and column orthonormal
  bases, and canonical classical Latin square embedding.
- `QuantumLatinSquareOn.Isotopism`, `QuantumLatinSquareOn.Isotopic`,
  `QuantumLatinSquareOn.isotopicMap`, `QuantumLatinSquareOn.IsClassical`,
  `QuantumLatinSquareOn.isClassical_iff_exists_unitary`,
  `QuantumLatinSquareOn.isClassical_iff_exists_latinSquare`,
  `QuantumLatinSquareOn.isClassical_iff_forall_mem_row`,
  `QuantumLatinSquareOn.isClassical_of_card_le_one`,
  `QuantumLatinSquareOn.isClassical_of_card_le_two`: isotopisms, isotopy equivalence, and
  single-square classicality characterizations and small-order automatic classicality.
- `QuantumLatinSquareOn.Orthogonal`, `QuantumLatinSquareOn.orthogonal_iff_inner`,
  `QuantumLatinSquareOn.orthogonal_iff_orthonormalBasis`,
  `QuantumLatinSquareOn.not_orthogonal_self`, `QuantumLatinSquareOn.orthogonal_ofLatinSquare_iff`,
  `QuantumLatinSquareOn.AreMutuallyOrthogonal`,
  `QuantumLatinSquareOn.areMutuallyOrthogonal_ofLatinSquare_iff`,
  `QuantumLatinSquareOn.AreMutuallyOrthogonal.isotopicMap`: orthogonality of quantum Latin squares
  and mutually orthogonal families.

## References

* Simeon Ball, Robin Simoens, *Large sets of mutually orthogonal quantum Latin squares*,
  arXiv:2607.12933 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate

/-! ### Core `QuantumLatinSquareOn` structure and orthonormal basis API -/

/-- A quantum Latin square on a finite carrier `α` is an `α × α` array of unit vectors in
`EuclideanSpace ℂ α` such that every row and every column forms an orthonormal family. -/
structure QuantumLatinSquareOn (α : Type*) [Fintype α] where
  /-- The underlying matrix of vectors in `EuclideanSpace ℂ α`. -/
  toFun : α → α → EuclideanSpace ℂ α
  /-- Every row `j ↦ toFun i j` is an orthonormal family in `EuclideanSpace ℂ α`. -/
  row_orthonormal : ∀ i : α, Orthonormal ℂ (toFun i)
  /-- Every column `i ↦ toFun i j` is an orthonormal family in `EuclideanSpace ℂ α`. -/
  col_orthonormal : ∀ j : α, Orthonormal ℂ (fun i ↦ toFun i j)

namespace QuantumLatinSquareOn

section Basic

variable {α : Type*} [Fintype α]

/-- Coercion of a `QuantumLatinSquareOn α` to its underlying array `α → α → EuclideanSpace ℂ α`. -/
instance instCoeFun :
    CoeFun (QuantumLatinSquareOn α) (fun _ ↦ α → α → EuclideanSpace ℂ α) :=
  ⟨QuantumLatinSquareOn.toFun⟩

/-- Two quantum Latin squares are equal if and only if they agree at every entry. -/
@[ext]
lemma ext {Ψ₁ Ψ₂ : QuantumLatinSquareOn α} (h : ∀ i j, Ψ₁ i j = Ψ₂ i j) : Ψ₁ = Ψ₂ := by
  cases Ψ₁; cases Ψ₂; congr; ext i j : 2; exact h i j

/-- Evaluating a constructed `QuantumLatinSquareOn` at `(i, j)` returns `f i j`. -/
@[simp]
lemma mk_apply (f : α → α → EuclideanSpace ℂ α) (hrow : ∀ i, Orthonormal ℂ (f i))
    (hcol : ∀ j, Orthonormal ℂ (fun i ↦ f i j)) (i j : α) :
    (⟨f, hrow, hcol⟩ : QuantumLatinSquareOn α) i j = f i j := (rfl)

/-- Every entry of a quantum Latin square has unit norm. -/
@[simp, grind =]
theorem norm_apply (Ψ : QuantumLatinSquareOn α) (i j : α) : ‖Ψ i j‖ = 1 :=
  (Ψ.row_orthonormal i).1 j

/-- Every entry of a quantum Latin square has unit self-inner-product. -/
theorem inner_self_apply (Ψ : QuantumLatinSquareOn α) (i j : α) :
    inner ℂ (Ψ i j) (Ψ i j) = 1 := by
  classical
  simp

/-- Distinct entries in the same row of a quantum Latin square are orthogonal. -/
theorem inner_row_eq_zero (Ψ : QuantumLatinSquareOn α) {i j₁ j₂ : α} (h : j₁ ≠ j₂) :
    inner ℂ (Ψ i j₁) (Ψ i j₂) = 0 :=
  (Ψ.row_orthonormal i).2 h

/-- Distinct entries in the same column of a quantum Latin square are orthogonal. -/
theorem inner_col_eq_zero (Ψ : QuantumLatinSquareOn α) {i₁ i₂ j : α} (h : i₁ ≠ i₂) :
    inner ℂ (Ψ i₁ j) (Ψ i₂ j) = 0 :=
  (Ψ.col_orthonormal j).2 h

/-- Kronecker-delta formula for inner products within a row of a quantum Latin square. -/
theorem inner_row_eq_ite [DecidableEq α] (Ψ : QuantumLatinSquareOn α) (i j₁ j₂ : α) :
    inner ℂ (Ψ i j₁) (Ψ i j₂) = if j₁ = j₂ then (1 : ℂ) else 0 :=
  orthonormal_iff_ite.mp (Ψ.row_orthonormal i) j₁ j₂

/-- Kronecker-delta formula for inner products within a column of a quantum Latin square. -/
theorem inner_col_eq_ite [DecidableEq α] (Ψ : QuantumLatinSquareOn α) (i₁ i₂ j : α) :
    inner ℂ (Ψ i₁ j) (Ψ i₂ j) = if i₁ = i₂ then (1 : ℂ) else 0 :=
  orthonormal_iff_ite.mp (Ψ.col_orthonormal j) i₁ i₂

private lemma span_range_eq_top {v : α → EuclideanSpace ℂ α} (hv : Orthonormal ℂ v) :
    Submodule.span ℂ (Set.range v) = ⊤ :=
  Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hv.linearIndependent).trans finrank_euclideanSpace.symm)

/-- The `i`-th row of `Ψ` packaged as an orthonormal basis of `EuclideanSpace ℂ α`. -/
noncomputable def rowBasis (Ψ : QuantumLatinSquareOn α) (i : α) :
    OrthonormalBasis α ℂ (EuclideanSpace ℂ α) :=
  OrthonormalBasis.mk (Ψ.row_orthonormal i) (span_range_eq_top (Ψ.row_orthonormal i)).ge

/-- Definitional unfolding of `QuantumLatinSquareOn.rowBasis`. -/
lemma rowBasis_def (Ψ : QuantumLatinSquareOn α) (i : α) :
    Ψ.rowBasis i = OrthonormalBasis.mk (Ψ.row_orthonormal i)
      (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card
        (Ψ.row_orthonormal i).linearIndependent).trans finrank_euclideanSpace.symm)).ge := (rfl)

/-- Evaluating `Ψ.rowBasis i` at `j` returns `Ψ i j`. -/
@[simp, grind =]
lemma rowBasis_apply (Ψ : QuantumLatinSquareOn α) (i j : α) : Ψ.rowBasis i j = Ψ i j := by
  rw [rowBasis_def]; exact congrFun (OrthonormalBasis.coe_mk (Ψ.row_orthonormal i) _) j

/-- The `j`-th column of `Ψ` packaged as an orthonormal basis of `EuclideanSpace ℂ α`. -/
noncomputable def colBasis (Ψ : QuantumLatinSquareOn α) (j : α) :
    OrthonormalBasis α ℂ (EuclideanSpace ℂ α) :=
  OrthonormalBasis.mk (Ψ.col_orthonormal j) (span_range_eq_top (Ψ.col_orthonormal j)).ge

/-- Definitional unfolding of `QuantumLatinSquareOn.colBasis`. -/
lemma colBasis_def (Ψ : QuantumLatinSquareOn α) (j : α) :
    Ψ.colBasis j = OrthonormalBasis.mk (Ψ.col_orthonormal j)
      (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card
        (Ψ.col_orthonormal j).linearIndependent).trans finrank_euclideanSpace.symm)).ge := (rfl)

/-- Evaluating `Ψ.colBasis j` at `i` returns `Ψ i j`. -/
@[simp, grind =]
lemma colBasis_apply (Ψ : QuantumLatinSquareOn α) (j i : α) : Ψ.colBasis j i = Ψ i j := by
  rw [colBasis_def]; exact congrFun (OrthonormalBasis.coe_mk (Ψ.col_orthonormal j) _) i

end Basic

/-! ### Classical Latin square embedding and phase/unitary transformations -/

section HelpersAndEmbedding

private lemma orthonormal_circle_smul {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ι → E} (hv : Orthonormal ℂ v) (c : ι → Circle) :
    Orthonormal ℂ (fun i ↦ (c i : ℂ) • v i) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [norm_smul, Circle.norm_coe, one_mul, hv.1 i]
  · simp only [inner_smul_left, inner_smul_right, hv.2 hij, mul_zero]

/-- Canonical embedding of a classical `LatinSquare α` into `QuantumLatinSquareOn α` sending
`(i, j)` to the standard basis vector `EuclideanSpace.basisFun α ℂ (L i j)`. -/
noncomputable def ofLatinSquare {α : Type*} [Fintype α] (L : LatinSquare α) :
    QuantumLatinSquareOn α where
  toFun i j := EuclideanSpace.basisFun α ℂ (L i j)
  row_orthonormal i := (EuclideanSpace.basisFun α ℂ).orthonormal.comp (L i) (L.row_injective i)
  col_orthonormal j :=
    (EuclideanSpace.basisFun α ℂ).orthonormal.comp (fun i ↦ L i j) (L.col_injective j)

/-- Definitional unfolding of `QuantumLatinSquareOn.ofLatinSquare`. -/
lemma ofLatinSquare_def {α : Type*} [Fintype α] (L : LatinSquare α) :
    ofLatinSquare L = ⟨fun i j ↦ EuclideanSpace.basisFun α ℂ (L i j),
      fun i ↦ (EuclideanSpace.basisFun α ℂ).orthonormal.comp (L i) (L.row_injective i),
      fun j ↦ (EuclideanSpace.basisFun α ℂ).orthonormal.comp
        (fun i ↦ L i j) (L.col_injective j)⟩ := (rfl)

/-- Evaluating `ofLatinSquare L` at `(i, j)` returns `EuclideanSpace.basisFun α ℂ (L i j)`. -/
@[simp, grind =]
lemma ofLatinSquare_apply {α : Type*} [Fintype α] (L : LatinSquare α) (i j : α) :
    ofLatinSquare L i j = EuclideanSpace.basisFun α ℂ (L i j) := (rfl)

/-- Pushforward of a quantum Latin square `Ψ` on `α` along row and column bijections
`σR σC : α ≃ β`, a unitary equivalence `U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β`,
and entrywise phase factors `c : β → β → Circle`. -/
noncomputable def isotopicMap {α β : Type*} [Fintype α] [Fintype β]
    (Ψ : QuantumLatinSquareOn α) (σR σC : α ≃ β)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) (c : β → β → Circle) :
    QuantumLatinSquareOn β where
  toFun i j := (c i j : ℂ) • U (Ψ (σR.symm i) (σC.symm j))
  row_orthonormal i := orthonormal_circle_smul
    (((Ψ.row_orthonormal (σR.symm i)).comp σC.symm σC.symm.injective).comp_linearIsometryEquiv U)
    (c i)
  col_orthonormal j := orthonormal_circle_smul
    (((Ψ.col_orthonormal (σC.symm j)).comp σR.symm σR.symm.injective).comp_linearIsometryEquiv U)
    (fun i ↦ c i j)

/-- Definitional unfolding of `QuantumLatinSquareOn.isotopicMap`. -/
lemma isotopicMap_def {α β : Type*} [Fintype α] [Fintype β]
    (Ψ : QuantumLatinSquareOn α) (σR σC : α ≃ β)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) (c : β → β → Circle) :
    (Ψ.isotopicMap σR σC U c).toFun =
      fun i j ↦ (c i j : ℂ) • U (Ψ (σR.symm i) (σC.symm j)) := (rfl)

/-- Evaluating `Ψ.isotopicMap σR σC U c` at `(i, j)` returns
`(c i j : ℂ) • U (Ψ (σR.symm i) (σC.symm j))`. -/
@[simp, grind =]
lemma isotopicMap_apply {α β : Type*} [Fintype α] [Fintype β]
    (Ψ : QuantumLatinSquareOn α) (σR σC : α ≃ β)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) (c : β → β → Circle) (i j : β) :
    Ψ.isotopicMap σR σC U c i j = (c i j : ℂ) • U (Ψ (σR.symm i) (σC.symm j)) := (rfl)

end HelpersAndEmbedding

/-! ### Isotopisms and single-square classicality -/

section IsotopismAndClassical

/-- An isotopism from `Ψ₁ : QuantumLatinSquareOn α` to `Ψ₂ : QuantumLatinSquareOn β` consists of
row and column bijections `rowEquiv, colEquiv : α ≃ β`, a unitary transformation
`unitary : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β`, and entrywise phase factors
`phase : β → β → Circle` intertwining `Ψ₁` and `Ψ₂`. -/
structure Isotopism {α β : Type*} [Fintype α] [Fintype β]
    (Ψ₁ : QuantumLatinSquareOn α) (Ψ₂ : QuantumLatinSquareOn β) where
  /-- Bijection between row indices. -/
  rowEquiv : α ≃ β
  /-- Bijection between column indices. -/
  colEquiv : α ≃ β
  /-- Unitary equivalence between ambient Hilbert spaces. -/
  unitary : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β
  /-- Entrywise unit-modulus phase factors on `β × β`. -/
  phase : β → β → Circle
  /-- Entrywise intertwining condition along `(rowEquiv, colEquiv)`, `unitary`, and `phase`. -/
  map_apply : ∀ i j : α,
    Ψ₂ (rowEquiv i) (colEquiv j) = (phase (rowEquiv i) (colEquiv j) : ℂ) • unitary (Ψ₁ i j)

namespace Isotopism

/-- The identity isotopism of a quantum Latin square `Ψ`. -/
noncomputable def refl {α : Type*} [Fintype α] (Ψ : QuantumLatinSquareOn α) : Isotopism Ψ Ψ where
  rowEquiv := Equiv.refl α
  colEquiv := Equiv.refl α
  unitary := LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ α)
  phase _ _ := 1
  map_apply _ _ := by simp

@[simp] lemma refl_rowEquiv {α : Type*} [Fintype α] (Ψ : QuantumLatinSquareOn α) :
    (Isotopism.refl Ψ).rowEquiv = Equiv.refl α := (rfl)

@[simp] lemma refl_colEquiv {α : Type*} [Fintype α] (Ψ : QuantumLatinSquareOn α) :
    (Isotopism.refl Ψ).colEquiv = Equiv.refl α := (rfl)

@[simp] lemma refl_unitary {α : Type*} [Fintype α] (Ψ : QuantumLatinSquareOn α) :
    (Isotopism.refl Ψ).unitary = LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ α) := (rfl)

@[simp] lemma refl_phase {α : Type*} [Fintype α] (Ψ : QuantumLatinSquareOn α) (i j : α) :
    (Isotopism.refl Ψ).phase i j = 1 := (rfl)

/-- Inverse of an isotopism between quantum Latin squares. -/
noncomputable def symm {α β : Type*} [Fintype α] [Fintype β]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β}
    (φ : Isotopism Ψ₁ Ψ₂) : Isotopism Ψ₂ Ψ₁ where
  rowEquiv := φ.rowEquiv.symm
  colEquiv := φ.colEquiv.symm
  unitary := φ.unitary.symm
  phase u v := (φ.phase (φ.rowEquiv u) (φ.colEquiv v))⁻¹
  map_apply i j := by
    have h := congrArg (fun v ↦ ((φ.phase i j : ℂ)⁻¹) • φ.unitary.symm v)
      (φ.map_apply (φ.rowEquiv.symm i) (φ.colEquiv.symm j))
    simp only [Equiv.apply_symm_apply, map_smul, LinearIsometryEquiv.symm_apply_apply,
      smul_smul, inv_mul_cancel₀ (φ.phase i j).coe_ne_zero, one_smul] at h
    simpa only [Equiv.apply_symm_apply, Circle.coe_inv] using h.symm

@[simp] lemma symm_rowEquiv {α β : Type*} [Fintype α] [Fintype β]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β} (φ : Isotopism Ψ₁ Ψ₂) :
    φ.symm.rowEquiv = φ.rowEquiv.symm := (rfl)

@[simp] lemma symm_colEquiv {α β : Type*} [Fintype α] [Fintype β]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β} (φ : Isotopism Ψ₁ Ψ₂) :
    φ.symm.colEquiv = φ.colEquiv.symm := (rfl)

@[simp] lemma symm_unitary {α β : Type*} [Fintype α] [Fintype β]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β} (φ : Isotopism Ψ₁ Ψ₂) :
    φ.symm.unitary = φ.unitary.symm := (rfl)

@[simp] lemma symm_phase {α β : Type*} [Fintype α] [Fintype β]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β} (φ : Isotopism Ψ₁ Ψ₂) (u v : α) :
    φ.symm.phase u v = (φ.phase (φ.rowEquiv u) (φ.colEquiv v))⁻¹ := (rfl)

/-- Composition of isotopisms in diagram order. -/
noncomputable def trans {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β} {Ψ₃ : QuantumLatinSquareOn γ}
    (φ : Isotopism Ψ₁ Ψ₂) (ψ : Isotopism Ψ₂ Ψ₃) : Isotopism Ψ₁ Ψ₃ where
  rowEquiv := φ.rowEquiv.trans ψ.rowEquiv
  colEquiv := φ.colEquiv.trans ψ.colEquiv
  unitary := φ.unitary.trans ψ.unitary
  phase r c := ψ.phase r c * φ.phase (ψ.rowEquiv.symm r) (ψ.colEquiv.symm c)
  map_apply i j := by
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, LinearIsometryEquiv.trans_apply,
      Circle.coe_mul, ψ.map_apply, φ.map_apply, map_smul, smul_smul]

@[simp] lemma trans_rowEquiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β} {Ψ₃ : QuantumLatinSquareOn γ}
    (φ : Isotopism Ψ₁ Ψ₂) (ψ : Isotopism Ψ₂ Ψ₃) :
    (φ.trans ψ).rowEquiv = φ.rowEquiv.trans ψ.rowEquiv := (rfl)

@[simp] lemma trans_colEquiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β} {Ψ₃ : QuantumLatinSquareOn γ}
    (φ : Isotopism Ψ₁ Ψ₂) (ψ : Isotopism Ψ₂ Ψ₃) :
    (φ.trans ψ).colEquiv = φ.colEquiv.trans ψ.colEquiv := (rfl)

@[simp] lemma trans_unitary {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β} {Ψ₃ : QuantumLatinSquareOn γ}
    (φ : Isotopism Ψ₁ Ψ₂) (ψ : Isotopism Ψ₂ Ψ₃) :
    (φ.trans ψ).unitary = φ.unitary.trans ψ.unitary := (rfl)

@[simp] lemma trans_phase {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β} {Ψ₃ : QuantumLatinSquareOn γ}
    (φ : Isotopism Ψ₁ Ψ₂) (ψ : Isotopism Ψ₂ Ψ₃) (r c : γ) :
    (φ.trans ψ).phase r c = ψ.phase r c * φ.phase (ψ.rowEquiv.symm r) (ψ.colEquiv.symm c) := (rfl)

/-- Lift a classical `LatinSquare.Isotopism` to a quantum `Isotopism`. -/
noncomputable def ofLatinSquare {α β : Type*} [Fintype α] [Fintype β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (φ : LatinSquare.Isotopism L₁ L₂) :
    Isotopism (ofLatinSquare L₁) (ofLatinSquare L₂) where
  rowEquiv := φ.rowEquiv
  colEquiv := φ.colEquiv
  unitary := (EuclideanSpace.basisFun α ℂ).equiv (EuclideanSpace.basisFun β ℂ) φ.symEquiv
  phase _ _ := 1
  map_apply i j := by
    simp only [Circle.coe_one, one_smul, ofLatinSquare_apply,
      OrthonormalBasis.equiv_apply_basis, φ.map_apply]

end Isotopism

/-- Canonical isotopism from `Ψ` to `Ψ.isotopicMap σR σC U c`. -/
noncomputable def isotopismIsotopicMap {α β : Type*} [Fintype α] [Fintype β]
    (Ψ : QuantumLatinSquareOn α) (σR σC : α ≃ β)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) (c : β → β → Circle) :
    Isotopism Ψ (Ψ.isotopicMap σR σC U c) where
  rowEquiv := σR; colEquiv := σC; unitary := U; phase := c; map_apply _ _ := by simp

/-- Two quantum Latin squares `Ψ₁` and `Ψ₂` are isotopic when an `Isotopism Ψ₁ Ψ₂` exists. -/
def Isotopic {α β : Type*} [Fintype α] [Fintype β]
    (Ψ₁ : QuantumLatinSquareOn α) (Ψ₂ : QuantumLatinSquareOn β) : Prop :=
  Nonempty (Isotopism Ψ₁ Ψ₂)

/-- Definitional equality for `QuantumLatinSquareOn.Isotopic`. -/
lemma isotopic_def {α β : Type*} [Fintype α] [Fintype β]
    (Ψ₁ : QuantumLatinSquareOn α) (Ψ₂ : QuantumLatinSquareOn β) :
    Ψ₁.Isotopic Ψ₂ = Nonempty (Isotopism Ψ₁ Ψ₂) := (rfl)

@[simp, grind =]
lemma isotopic_iff {α β : Type*} [Fintype α] [Fintype β]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β} :
    Ψ₁.Isotopic Ψ₂ ↔ Nonempty (Isotopism Ψ₁ Ψ₂) := (Iff.rfl)

/-- Isotopy of quantum Latin squares is reflexive. -/
theorem Isotopic.refl {α : Type*} [Fintype α] (Ψ : QuantumLatinSquareOn α) : Ψ.Isotopic Ψ :=
  ⟨Isotopism.refl Ψ⟩

/-- Isotopy of quantum Latin squares is symmetric. -/
theorem Isotopic.symm {α β : Type*} [Fintype α] [Fintype β]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β}
    (h : Ψ₁.Isotopic Ψ₂) : Ψ₂.Isotopic Ψ₁ := h.map Isotopism.symm

/-- Isotopy of quantum Latin squares is transitive. -/
theorem Isotopic.trans {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β} {Ψ₃ : QuantumLatinSquareOn γ}
    (h₁₂ : Ψ₁.Isotopic Ψ₂) (h₂₃ : Ψ₂.Isotopic Ψ₃) : Ψ₁.Isotopic Ψ₃ :=
  Nonempty.map2 Isotopism.trans h₁₂ h₂₃

/-- Isotopy is an equivalence relation on `QuantumLatinSquareOn α`. -/
theorem isotopic_equivalence (α : Type*) [Fintype α] : Equivalence (Isotopic (α := α)) :=
  ⟨Isotopic.refl, Isotopic.symm, Isotopic.trans⟩

/-- Every quantum Latin square `Ψ` is isotopic to `Ψ.isotopicMap σR σC U c`. -/
theorem isotopic_isotopicMap {α β : Type*} [Fintype α] [Fintype β]
    (Ψ : QuantumLatinSquareOn α) (σR σC : α ≃ β)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) (c : β → β → Circle) :
    Ψ.Isotopic (Ψ.isotopicMap σR σC U c) := ⟨Ψ.isotopismIsotopicMap σR σC U c⟩

/-- Classical isotopy implies quantum isotopy of the embedded classical Latin squares. -/
theorem Isotopic.ofLatinSquare {α β : Type*} [Fintype α] [Fintype β]
    {L₁ : LatinSquare α} {L₂ : LatinSquare β} (h : L₁.Isotopic L₂) :
    (ofLatinSquare L₁).Isotopic (ofLatinSquare L₂) := h.map Isotopism.ofLatinSquare

/-- A quantum Latin square `Ψ` on `α` is classical when it is isotopic to a quantum Latin square
whose entries all belong to the standard orthonormal basis `{EuclideanSpace.basisFun α ℂ k}`. -/
def IsClassical {α : Type*} [Fintype α] (Ψ : QuantumLatinSquareOn α) : Prop :=
  ∃ Ψ' : QuantumLatinSquareOn α, Ψ.Isotopic Ψ' ∧
    ∀ i j : α, ∃ k : α, Ψ' i j = EuclideanSpace.basisFun α ℂ k

/-- Definitional unfolding of `QuantumLatinSquareOn.IsClassical`. -/
lemma isClassical_def {α : Type*} [Fintype α] {Ψ : QuantumLatinSquareOn α} :
    Ψ.IsClassical ↔ ∃ Ψ' : QuantumLatinSquareOn α, Ψ.Isotopic Ψ' ∧
      ∀ i j : α, ∃ k : α, Ψ' i j = EuclideanSpace.basisFun α ℂ k := (Iff.rfl)

/-- Characterization of single-square classicality via a unitary sending every entry to a
standard basis vector up to phase. -/
theorem isClassical_iff_exists_unitary {α : Type*} [Fintype α] {Ψ : QuantumLatinSquareOn α} :
    Ψ.IsClassical ↔
      ∃ U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α,
        ∀ i j : α, ∃ (k : α) (c : Circle),
          U (Ψ i j) = (c : ℂ) • EuclideanSpace.basisFun α ℂ k := by
  constructor
  · rintro ⟨Ψ', ⟨φ⟩, hΨ'⟩
    refine ⟨φ.unitary, fun i j ↦ ?_⟩
    obtain ⟨k, hk⟩ := hΨ' (φ.rowEquiv i) (φ.colEquiv j)
    refine ⟨k, (φ.phase (φ.rowEquiv i) (φ.colEquiv j))⁻¹, ?_⟩
    have hm := congrArg (fun v ↦ ((φ.phase (φ.rowEquiv i) (φ.colEquiv j) : ℂ)⁻¹) • v)
      (φ.map_apply i j)
    simp only [smul_smul, inv_mul_cancel₀ (φ.phase (φ.rowEquiv i) (φ.colEquiv j)).coe_ne_zero,
      one_smul] at hm
    rw [Circle.coe_inv, ← hm, hk]
  · rintro ⟨U, hU⟩
    choose k c hkc using hU
    refine ⟨Ψ.isotopicMap (Equiv.refl α) (Equiv.refl α) U (fun i j ↦ (c i j)⁻¹),
      Ψ.isotopic_isotopicMap _ _ _ _, fun i j ↦ ⟨k i j, ?_⟩⟩
    simp only [isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply, hkc i j, smul_smul,
      Circle.coe_inv, inv_mul_cancel₀ (c i j).coe_ne_zero, one_smul]

private lemma exists_latinSquare_of_basis {α : Type*} [Fintype α] {Ψ' : QuantumLatinSquareOn α}
    (hBasis : ∀ i j : α, ∃ k : α, Ψ' i j = EuclideanSpace.basisFun α ℂ k) :
    ∃ L : LatinSquare α, Ψ' = ofLatinSquare L := by
  choose L₀ hL₀ using hBasis
  have hrow : ∀ i, Function.Injective (L₀ i) := fun i j₁ j₂ hj ↦
    (Ψ'.row_orthonormal i).linearIndependent.injective (by rw [hL₀ i j₁, hL₀ i j₂, hj])
  have hcol : ∀ j, Function.Injective (fun i ↦ L₀ i j) := fun j i₁ i₂ hi ↦
    (Ψ'.col_orthonormal j).linearIndependent.injective (by
      dsimp only at hi; rw [hL₀ i₁ j, hL₀ i₂ j, hi])
  exact ⟨⟨L₀, fun i ↦ Finite.injective_iff_bijective.mp (hrow i),
    fun j ↦ Finite.injective_iff_bijective.mp (hcol j)⟩,
    QuantumLatinSquareOn.ext fun i j ↦ hL₀ i j⟩

/-- Characterization of single-square classicality as isotopy to an embedded `LatinSquare α`. -/
theorem isClassical_iff_exists_latinSquare {α : Type*} [Fintype α]
    {Ψ : QuantumLatinSquareOn α} :
    Ψ.IsClassical ↔ ∃ L : LatinSquare α, Ψ.Isotopic (ofLatinSquare L) := by
  constructor
  · rintro ⟨Ψ', hIso, hBasis⟩
    obtain ⟨L, rfl⟩ := exists_latinSquare_of_basis hBasis
    exact ⟨L, hIso⟩
  · rintro ⟨L, hIso⟩
    exact ⟨ofLatinSquare L, hIso, fun i j ↦ ⟨L i j, rfl⟩⟩

/-- Every embedded classical Latin square is classical as a quantum Latin square. -/
theorem isClassical_ofLatinSquare {α : Type*} [Fintype α] (L : LatinSquare α) :
    (ofLatinSquare L).IsClassical :=
  isClassical_iff_exists_latinSquare.mpr ⟨L, Isotopic.refl _⟩

/-- Characterization of single-square classicality relative to any fixed row `i₀`: `Ψ` is
classical if and only if every entry `Ψ i j` is a unit-modulus scalar multiple of some entry
`Ψ i₀ j'` in row `i₀`. -/
theorem isClassical_iff_forall_mem_row {α : Type*} [Fintype α] {Ψ : QuantumLatinSquareOn α}
    (i₀ : α) :
    Ψ.IsClassical ↔
      ∀ i j : α, ∃ (j' : α) (c : Circle), Ψ i j = (c : ℂ) • Ψ i₀ j' := by
  constructor
  · intro hC
    obtain ⟨U, hU⟩ := isClassical_iff_exists_unitary.mp hC
    choose k₀ c₀ hkc₀ using hU i₀
    have hk₀_inj : Function.Injective k₀ := by
      intro j₁ j₂ hj; by_contra hne
      have h0 : inner ℂ (U (Ψ i₀ j₁)) (U (Ψ i₀ j₂)) = 0 := by
        rw [LinearIsometryEquiv.inner_map_map]; exact Ψ.inner_row_eq_zero hne
      have hb : inner ℂ (EuclideanSpace.basisFun α ℂ (k₀ j₂))
          (EuclideanSpace.basisFun α ℂ (k₀ j₂)) = 1 := by
        classical
        simp
      rw [hkc₀ j₁, hkc₀ j₂, hj, inner_smul_left, inner_smul_right, hb, mul_one] at h0
      exact mul_ne_zero (star_ne_zero.mpr (c₀ j₁).coe_ne_zero) (c₀ j₂).coe_ne_zero h0
    have hk₀_surj := (Finite.injective_iff_bijective.mp hk₀_inj).surjective
    intro i j
    obtain ⟨k, c, hkc⟩ := hU i j
    obtain ⟨j', hj'⟩ := hk₀_surj k
    refine ⟨j', c * (c₀ j')⁻¹, U.injective ?_⟩
    rw [map_smul, hkc, hkc₀ j', hj', smul_smul, Circle.coe_mul, Circle.coe_inv,
      mul_assoc, inv_mul_cancel₀ (c₀ j').coe_ne_zero, mul_one]
  · intro hrow
    rw [isClassical_iff_exists_unitary]
    refine ⟨(Ψ.rowBasis i₀).equiv (EuclideanSpace.basisFun α ℂ) (Equiv.refl α), fun i j ↦ ?_⟩
    obtain ⟨j', c, hjc⟩ := hrow i j
    refine ⟨j', c, ?_⟩
    rw [hjc, map_smul, ← Ψ.rowBasis_apply i₀ j', OrthonormalBasis.equiv_apply_basis,
      Equiv.refl_apply]

private theorem isClassical_of_isotopic {γ δ : Type*} [Fintype γ] [Fintype δ]
    {Φ₁ : QuantumLatinSquareOn γ} {Φ₂ : QuantumLatinSquareOn δ}
    (h : Φ₁.Isotopic Φ₂) (hC : Φ₁.IsClassical) : Φ₂.IsClassical := by
  obtain ⟨φ⟩ := h
  obtain ⟨U₁, hU₁⟩ := isClassical_iff_exists_unitary.mp hC
  let E : EuclideanSpace ℂ γ ≃ₗᵢ[ℂ] EuclideanSpace ℂ δ :=
    (EuclideanSpace.basisFun γ ℂ).equiv (EuclideanSpace.basisFun δ ℂ) φ.rowEquiv
  rw [isClassical_iff_exists_unitary]
  refine ⟨(φ.unitary.symm.trans U₁).trans E, fun i' j' ↦ ?_⟩
  have hm : Φ₂ i' j' =
      (φ.phase i' j' : ℂ) • φ.unitary (Φ₁ (φ.rowEquiv.symm i') (φ.colEquiv.symm j')) := by
    simpa using φ.map_apply (φ.rowEquiv.symm i') (φ.colEquiv.symm j')
  obtain ⟨k, c, hkc⟩ := hU₁ (φ.rowEquiv.symm i') (φ.colEquiv.symm j')
  refine ⟨φ.rowEquiv k, φ.phase i' j' * c, ?_⟩
  simp only [LinearIsometryEquiv.trans_apply, hm, map_smul,
    LinearIsometryEquiv.symm_apply_apply, hkc, smul_smul, Circle.coe_mul, E,
    OrthonormalBasis.equiv_apply_basis]

/-- Isotopic quantum Latin squares are either both classical or both non-classical. -/
theorem Isotopic.isClassical_iff {α β : Type*} [Fintype α] [Fintype β]
    {Ψ₁ : QuantumLatinSquareOn α} {Ψ₂ : QuantumLatinSquareOn β} (h : Ψ₁.Isotopic Ψ₂) :
    Ψ₁.IsClassical ↔ Ψ₂.IsClassical :=
  ⟨isClassical_of_isotopic h, isClassical_of_isotopic h.symm⟩

/-- Every quantum Latin square on a carrier of cardinality at most `1` is classical. -/
theorem isClassical_of_card_le_one {α : Type*} [Fintype α] (h : Fintype.card α ≤ 1)
    (Ψ : QuantumLatinSquareOn α) : Ψ.IsClassical := by
  rcases isEmpty_or_nonempty α with _ | ⟨⟨i₀⟩⟩
  · exact ⟨Ψ, Isotopic.refl Ψ, fun i ↦ (IsEmpty.false i).elim⟩
  · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp h
    rw [isClassical_iff_forall_mem_row i₀]
    exact fun i j ↦ ⟨j, 1, by simp [Subsingleton.elim i i₀]⟩

/-- Every quantum Latin square on a carrier of cardinality at most `2` is classical. -/
theorem isClassical_of_card_le_two {α : Type*} [Fintype α] (h : Fintype.card α ≤ 2)
    (Ψ : QuantumLatinSquareOn α) : Ψ.IsClassical := by
  rcases Nat.lt_or_eq_of_le h with hlt | hcard
  · exact isClassical_of_card_le_one (Nat.lt_succ_iff.mp hlt) Ψ
  · classical
    let e : α ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
    let i₀ : α := e.symm 0
    rw [isClassical_iff_forall_mem_row i₀]
    intro i j
    rcases eq_or_ne i i₀ with rfl | hi
    · exact ⟨j, 1, by simp⟩
    · let j' : α := e.symm (1 - e j)
      have hjj' : j ≠ j' := by
        intro heq
        have hfin : e j = 1 - e j := by simpa [j'] using congrArg e heq
        revert hfin; generalize e j = a; fin_cases a <;> decide
      have heq_univ : (Finset.univ : Finset α) = {j, j'} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases eq_or_ne (e k) (e j) with hek | hek
        · exact Or.inl (e.injective hek)
        · refine Or.inr (e.injective ?_)
          simp only [j', Equiv.apply_symm_apply]
          revert hek; generalize e k = a; generalize e j = b
          fin_cases a <;> fin_cases b <;> decide
      have hsum : Ψ i j = inner ℂ (Ψ i₀ j') (Ψ i j) • Ψ i₀ j' := by
        conv_lhs => rw [← (Ψ.rowBasis i₀).sum_repr' (Ψ i j), heq_univ, Finset.sum_pair hjj']
        simp only [rowBasis_apply, Ψ.inner_col_eq_zero hi.symm, zero_smul, zero_add]
      have hnorm : ‖inner ℂ (Ψ i₀ j') (Ψ i j)‖ = 1 := by
        have hn := congrArg norm hsum
        rw [Ψ.norm_apply, norm_smul, Ψ.norm_apply, mul_one] at hn
        exact hn.symm
      exact ⟨j', ⟨inner ℂ (Ψ i₀ j') (Ψ i j), mem_sphere_zero_iff_norm.mpr hnorm⟩, hsum⟩

end IsotopismAndClassical

/-! ### Orthogonality and mutually orthogonal families -/

section OrthogonalityAndFamilies

open scoped TensorProduct

/-- Two quantum Latin squares `Ψ` and `Φ` on `α` are orthogonal when the tensor products
`Ψ i j ⊗ₜ[ℂ] Φ i j` form an orthonormal family indexed by `α × α`. -/
def Orthogonal {α : Type*} [Fintype α] (Ψ Φ : QuantumLatinSquareOn α) : Prop :=
  Orthonormal ℂ (fun p : α × α ↦ Ψ p.1 p.2 ⊗ₜ[ℂ] Φ p.1 p.2)

/-- Definitional equality for `QuantumLatinSquareOn.Orthogonal`. -/
lemma orthogonal_def {α : Type*} [Fintype α] (Ψ Φ : QuantumLatinSquareOn α) :
    Ψ.Orthogonal Φ = Orthonormal ℂ (fun p : α × α ↦ Ψ p.1 p.2 ⊗ₜ[ℂ] Φ p.1 p.2) := (rfl)

@[simp, grind =]
lemma orthogonal_iff {α : Type*} [Fintype α] {Ψ Φ : QuantumLatinSquareOn α} :
    Ψ.Orthogonal Φ ↔ Orthonormal ℂ (fun p : α × α ↦ Ψ p.1 p.2 ⊗ₜ[ℂ] Φ p.1 p.2) := (Iff.rfl)

/-- Inner-product characterization of orthogonality between `Ψ` and `Φ`. -/
theorem orthogonal_iff_inner {α : Type*} [Fintype α] {Ψ Φ : QuantumLatinSquareOn α} :
    Ψ.Orthogonal Φ ↔
      ∀ i₁ j₁ i₂ j₂ : α, (i₁, j₁) ≠ (i₂, j₂) →
        inner ℂ (Ψ i₁ j₁) (Ψ i₂ j₂) * inner ℂ (Φ i₁ j₁) (Φ i₂ j₂) = 0 := by
  constructor
  · intro h i₁ j₁ i₂ j₂ hpq
    simpa only [TensorProduct.inner_tmul] using h.2 (i := (i₁, j₁)) (j := (i₂, j₂)) hpq
  · intro h
    refine ⟨fun ⟨i, j⟩ ↦ ?_, fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpq ↦ ?_⟩
    · simp [TensorProduct.norm_tmul, Ψ.norm_apply, Φ.norm_apply]
    · simpa only [TensorProduct.inner_tmul] using h i₁ j₁ i₂ j₂ hpq

/-- Package the orthonormal basis `(i, j) ↦ Ψ i j ⊗ₜ[ℂ] Φ i j` from `Ψ.Orthogonal Φ`. -/
noncomputable def Orthogonal.orthonormalBasis {α : Type*} [Fintype α]
    {Ψ Φ : QuantumLatinSquareOn α} (h : Ψ.Orthogonal Φ) :
    OrthonormalBasis (α × α) ℂ (EuclideanSpace ℂ α ⊗[ℂ] EuclideanSpace ℂ α) := by
  let bstd := (EuclideanSpace.basisFun α ℂ).tensorProduct (EuclideanSpace.basisFun α ℂ)
  have _ : FiniteDimensional ℂ (EuclideanSpace ℂ α ⊗[ℂ] EuclideanSpace ℂ α) :=
    Module.Finite.of_basis bstd.toBasis
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ α ⊗[ℂ] EuclideanSpace ℂ α) =
      Fintype.card (α × α) := Module.finrank_eq_card_basis bstd.toBasis
  exact OrthonormalBasis.mk h
    (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card h.linearIndependent).trans hfin.symm)).ge

@[simp, grind =]
lemma Orthogonal.orthonormalBasis_apply {α : Type*} [Fintype α]
    {Ψ Φ : QuantumLatinSquareOn α} (h : Ψ.Orthogonal Φ) (i j : α) :
    h.orthonormalBasis (i, j) = Ψ i j ⊗ₜ[ℂ] Φ i j := by
  simp only [Orthogonal.orthonormalBasis]
  exact congrFun (OrthonormalBasis.coe_mk h _) (i, j)

/-- Characterization of `Ψ.Orthogonal Φ` via an orthonormal basis of tensor entries. -/
theorem orthogonal_iff_orthonormalBasis {α : Type*} [Fintype α]
    {Ψ Φ : QuantumLatinSquareOn α} :
    Ψ.Orthogonal Φ ↔
      ∃ b : OrthonormalBasis (α × α) ℂ (EuclideanSpace ℂ α ⊗[ℂ] EuclideanSpace ℂ α),
        ∀ i j, b (i, j) = Ψ i j ⊗ₜ[ℂ] Φ i j := by
  constructor
  · exact fun h ↦ ⟨h.orthonormalBasis, h.orthonormalBasis_apply⟩
  · rintro ⟨b, hb⟩
    rw [orthogonal_iff, show (fun p : α × α ↦ Ψ p.1 p.2 ⊗ₜ[ℂ] Φ p.1 p.2) = b from
      funext fun ⟨i, j⟩ ↦ (hb i j).symm]
    exact b.orthonormal

/-- Orthogonality of quantum Latin squares is symmetric. -/
theorem Orthogonal.symm {α : Type*} [Fintype α] {Ψ Φ : QuantumLatinSquareOn α}
    (h : Ψ.Orthogonal Φ) : Φ.Orthogonal Ψ := by
  rw [orthogonal_iff_inner] at h ⊢
  intro i₁ j₁ i₂ j₂ hpq; rw [mul_comm]; exact h i₁ j₁ i₂ j₂ hpq

/-- Symmetry equivalence for orthogonality of quantum Latin squares. -/
theorem orthogonal_comm {α : Type*} [Fintype α] {Ψ Φ : QuantumLatinSquareOn α} :
    Ψ.Orthogonal Φ ↔ Φ.Orthogonal Ψ := ⟨Orthogonal.symm, Orthogonal.symm⟩

/-- On a nontrivial carrier `α`, no quantum Latin square is orthogonal to itself. -/
theorem not_orthogonal_self {α : Type*} [Fintype α] [Nontrivial α]
    (Ψ : QuantumLatinSquareOn α) : ¬ Ψ.Orthogonal Ψ := by
  intro h
  rw [orthogonal_iff_inner] at h
  have horth : Orthonormal ℂ (fun p : α × α ↦ Ψ p.1 p.2) :=
    ⟨fun p ↦ Ψ.norm_apply p.1 p.2, fun p q hpq ↦
      sq_eq_zero_iff.mp (by simpa [sq] using h p.1 p.2 q.1 q.2 hpq)⟩
  have hle : Fintype.card (α × α) ≤ Module.finrank ℂ (EuclideanSpace ℂ α) := by
    simpa [finrank_span_eq_card horth.linearIndependent] using
      (Submodule.span ℂ (Set.range (fun p : α × α ↦ Ψ p.1 p.2))).finrank_le
  rw [Fintype.card_prod, finrank_euclideanSpace] at hle
  have hcard : 2 ≤ Fintype.card α := Fintype.one_lt_card
  nlinarith

/-- Two embedded classical Latin squares are orthogonal as quantum Latin squares if and only if
they are orthogonal as classical Latin squares. -/
theorem orthogonal_ofLatinSquare_iff {α : Type*} [Fintype α] {L₁ L₂ : LatinSquare α} :
    (ofLatinSquare L₁).Orthogonal (ofLatinSquare L₂) ↔ L₁.Orthogonal L₂ := by
  classical
  rw [orthogonal_iff_inner, LatinSquare.orthogonal_iff_injective]
  have hbasis_ite : ∀ a b : α,
      inner ℂ (EuclideanSpace.basisFun α ℂ a) (EuclideanSpace.basisFun α ℂ b) =
        if a = b then (1 : ℂ) else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun α ℂ).orthonormal
  constructor
  · intro h ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    by_contra hne
    have h0 := h i₁ j₁ i₂ j₂ hne
    simp only [ofLatinSquare_apply, hbasis_ite] at h0
    have h1 : L₁ i₁ j₁ = L₁ i₂ j₂ := congrArg Prod.fst heq
    have h2 : L₂ i₁ j₁ = L₂ i₂ j₂ := congrArg Prod.snd heq
    simp [h1, h2] at h0
  · intro hinj i₁ j₁ i₂ j₂ hne
    simp only [ofLatinSquare_apply, hbasis_ite]
    split_ifs with h1 h2
    · exact (hne (hinj (Prod.ext h1 h2))).elim
    · simp
    · simp
    · simp

/-- Orthogonality transfer via inner-product zero preservation. -/
theorem orthogonal_of_orthogonal_of_inner_eq_zero {α : Type*} [Fintype α]
    {Ψ Ψ' Φ : QuantumLatinSquareOn α} (h : Ψ.Orthogonal Φ)
    (hinner : ∀ i₁ j₁ i₂ j₂ : α, (i₁, j₁) ≠ (i₂, j₂) →
      inner ℂ (Ψ i₁ j₁) (Ψ i₂ j₂) = 0 → inner ℂ (Ψ' i₁ j₁) (Ψ' i₂ j₂) = 0) :
    Ψ'.Orthogonal Φ := by
  rw [orthogonal_iff_inner] at h ⊢
  intro i₁ j₁ i₂ j₂ hne
  rcases mul_eq_zero.mp (h i₁ j₁ i₂ j₂ hne) with hΨ | hΦ
  · rw [hinner i₁ j₁ i₂ j₂ hne hΨ, zero_mul]
  · rw [hΦ, mul_zero]

/-- Orthogonality is preserved under `isotopicMap` with shared row/column bijections. -/
theorem Orthogonal.isotopicMap {α β : Type*} [Fintype α] [Fintype β]
    {Ψ₁ Ψ₂ : QuantumLatinSquareOn α} (h : Ψ₁.Orthogonal Ψ₂)
    (σR σC : α ≃ β) (U₁ U₂ : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (c₁ c₂ : β → β → Circle) :
    (Ψ₁.isotopicMap σR σC U₁ c₁).Orthogonal (Ψ₂.isotopicMap σR σC U₂ c₂) := by
  let T := TensorProduct.congrIsometry U₁ U₂
  have hT : Orthonormal ℂ (fun p : α × α ↦ (U₁ (Ψ₁ p.1 p.2)) ⊗ₜ[ℂ] (U₂ (Ψ₂ p.1 p.2))) := by
    have hEq : (fun p : α × α ↦ (U₁ (Ψ₁ p.1 p.2)) ⊗ₜ[ℂ] (U₂ (Ψ₂ p.1 p.2))) =
        ⇑T ∘ fun p : α × α ↦ Ψ₁ p.1 p.2 ⊗ₜ[ℂ] Ψ₂ p.1 p.2 :=
      funext fun p ↦ by simp [T, TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul]
    rw [hEq]; exact h.comp_linearIsometryEquiv T
  let σ : β × β → α × α := fun p ↦ (σR.symm p.1, σC.symm p.2)
  have hσ_inj : Function.Injective σ := fun p q hpq ↦
    Prod.ext (σR.symm.injective (congrArg Prod.fst hpq))
      (σC.symm.injective (congrArg Prod.snd hpq))
  have hPhase := orthonormal_circle_smul (hT.comp σ hσ_inj) (fun p ↦ c₁ p.1 p.2 * c₂ p.1 p.2)
  rw [orthogonal_iff]
  convert hPhase using 1
  ext p
  simp only [isotopicMap_apply, Function.comp_apply, σ, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, smul_smul, Circle.coe_mul, mul_comm]

/-- Applying independent unitary equivalences preserves orthogonality of quantum Latin squares. -/
theorem Orthogonal.comp_linearIsometryEquiv {α : Type*} [Fintype α]
    {Ψ Φ : QuantumLatinSquareOn α} (h : Ψ.Orthogonal Φ)
    (U V : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    (Ψ.isotopicMap (Equiv.refl α) (Equiv.refl α) U (fun _ _ ↦ 1)).Orthogonal
      (Φ.isotopicMap (Equiv.refl α) (Equiv.refl α) V (fun _ _ ↦ 1)) :=
  h.isotopicMap (Equiv.refl α) (Equiv.refl α) U V _ _

/-- An indexed family `F : ι → QuantumLatinSquareOn α` is mutually orthogonal when `(F r).Orthogonal
(F s)` holds for all distinct indices `r ≠ s`. -/
def AreMutuallyOrthogonal {ι α : Type*} [Fintype α] (F : ι → QuantumLatinSquareOn α) : Prop :=
  Pairwise fun r s ↦ (F r).Orthogonal (F s)

/-- Definitional equality for `QuantumLatinSquareOn.AreMutuallyOrthogonal`. -/
lemma areMutuallyOrthogonal_def {ι α : Type*} [Fintype α] (F : ι → QuantumLatinSquareOn α) :
    AreMutuallyOrthogonal F = Pairwise (fun r s ↦ (F r).Orthogonal (F s)) := (rfl)

lemma areMutuallyOrthogonal_iff {ι α : Type*} [Fintype α] {F : ι → QuantumLatinSquareOn α} :
    AreMutuallyOrthogonal F ↔ ∀ ⦃r s : ι⦄, r ≠ s → (F r).Orthogonal (F s) := (Iff.rfl)

/-- On a nontrivial carrier `α`, the squares in a mutually orthogonal family are pairwise
distinct. -/
theorem AreMutuallyOrthogonal.injective {ι α : Type*} [Fintype α] [Nontrivial α]
    {F : ι → QuantumLatinSquareOn α} (hF : AreMutuallyOrthogonal F) : Function.Injective F := by
  intro r s hrs; by_contra hne
  have h0 := hF hne; dsimp only at h0; rw [← hrs] at h0
  exact not_orthogonal_self (F r) h0

/-- A family of embedded classical Latin squares is mutually orthogonal iff the underlying Latin
squares are mutually orthogonal. -/
theorem areMutuallyOrthogonal_ofLatinSquare_iff {ι α : Type*} [Fintype α]
    {L : ι → LatinSquare α} :
    AreMutuallyOrthogonal (fun r ↦ ofLatinSquare (L r)) ↔
      LatinSquare.AreMutuallyOrthogonal L := by
  simp only [areMutuallyOrthogonal_iff, LatinSquare.areMutuallyOrthogonal_iff,
    orthogonal_ofLatinSquare_iff]

/-- Simultaneous row/column bijections and per-square unitaries/phases preserve mutual
orthogonality. -/
theorem AreMutuallyOrthogonal.isotopicMap {ι α β : Type*} [Fintype α] [Fintype β]
    {F : ι → QuantumLatinSquareOn α} (hF : AreMutuallyOrthogonal F)
    (σR σC : α ≃ β) (U : ι → EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (c : ι → β → β → Circle) :
    AreMutuallyOrthogonal (fun r ↦ (F r).isotopicMap σR σC (U r) (c r)) :=
  fun _ _ hrs ↦ (hF hrs).isotopicMap σR σC (U _) (U _) (c _) (c _)

end OrthogonalityAndFamilies

end QuantumLatinSquareOn
