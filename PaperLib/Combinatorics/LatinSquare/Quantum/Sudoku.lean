module

public import PaperLib.Combinatorics.LatinSquare.Quantum.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Family Isotopisms, Quantum Sudoku Rules, and MOQLS Bounds

This module develops simultaneous family isotopisms and classicality for indexed families of
quantum Latin squares, coordinate supports and weights in `EuclideanSpace ℂ α`, standard form at
a fixed row and the three quantum sudoku rules, the Musto--Vicary upper bound on the size of a
mutually orthogonal family, and the maximal non-classical family size invariant
`maxNonclassicalMOQLS` together with an explicit order-`4` non-classical Hadamard-block witness. All
proved theorems rely only on standard Lean axioms.

## Main declarations

- `QuantumLatinSquareOn.FamilyIsotopism`, `QuantumLatinSquareOn.FamilyIsotopic`,
  `QuantumLatinSquareOn.IsClassicalFamily`,
  `QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical`,
  `QuantumLatinSquareOn.isClassicalFamily_iff_exists_latinSquare`,
  `QuantumLatinSquareOn.FamilyIsotopic.areMutuallyOrthogonal`,
  `QuantumLatinSquareOn.FamilyIsotopic.isClassicalFamily_iff`: simultaneous family isotopisms,
  family classicality characterizations, and invariance theorems.
- `QuantumLatinSquareOn.vecSupport`, `QuantumLatinSquareOn.vecWeight`,
  `QuantumLatinSquareOn.vecWeight_eq_one_iff`, `QuantumLatinSquareOn.IsStandardFormAt`,
  `QuantumLatinSquareOn.exists_familyIsotopic_isStandardFormAt`,
  `QuantumLatinSquareOn.IsStandardFormAt.not_mem_vecSupport_of_ne`,
  `QuantumLatinSquareOn.Orthogonal.disjoint_vecSupport_of_isStandardFormAt`: coordinate supports,
  weights, standard form, and the three quantum sudoku rules.
- `QuantumLatinSquareOn.ExistsMOQLS`, `QuantumLatinSquareOn.ExistsNonclassicalMOQLS`,
  `QuantumLatinSquareOn.maxNonclassicalMOQLS`,
  `QuantumLatinSquareOn.card_le_card_sub_one_of_areMutuallyOrthogonal`,
  `QuantumLatinSquareOn.hadamardBlockFour`,
  `QuantumLatinSquareOn.not_isClassical_hadamardBlockFour`,
  `QuantumLatinSquareOn.existsNonclassicalMOQLS_one_four`,
  `QuantumLatinSquareOn.one_le_maxNonclassicalMOQLS_four`: order-`n` existence predicates,
  Musto--Vicary bound, `M(n)`, and the order-`4` Hadamard-block witness.

## References

* Simeon Ball, Robin Simoens, *Large sets of mutually orthogonal quantum Latin squares*,
  arXiv:2607.12933 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate

namespace QuantumLatinSquareOn

/-! ### Family isotopisms and classical families -/

section FamilyIsotopismAndClassical

/-- A family isotopism from `F₁ : ι → QuantumLatinSquareOn α` to `F₂ : ι → QuantumLatinSquareOn β`
consists of simultaneous row and column bijections `rowEquiv, colEquiv : α ≃ β`, per-square
unitary equivalences `unitary r`, and per-square entrywise phases `phase r`. -/
structure FamilyIsotopism {ι α β : Type*} [Fintype α] [Fintype β]
    (F₁ : ι → QuantumLatinSquareOn α) (F₂ : ι → QuantumLatinSquareOn β) where
  /-- Simultaneous bijection between row indices. -/
  rowEquiv : α ≃ β
  /-- Simultaneous bijection between column indices. -/
  colEquiv : α ≃ β
  /-- Per-square unitary equivalence between ambient Hilbert spaces. -/
  unitary : ι → EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β
  /-- Per-square entrywise unit-modulus phase factors on `β × β`. -/
  phase : ι → β → β → Circle
  /-- Entrywise intertwining condition for each square `r : ι`. -/
  map_apply : ∀ (r : ι) (i j : α),
    F₂ r (rowEquiv i) (colEquiv j) =
      (phase r (rowEquiv i) (colEquiv j) : ℂ) • unitary r (F₁ r i j)

namespace FamilyIsotopism

/-- Project a family isotopism at index `r` to a single-square `Isotopism`. -/
def toIsotopism {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (φ : FamilyIsotopism F₁ F₂) (r : ι) : Isotopism (F₁ r) (F₂ r) where
  rowEquiv := φ.rowEquiv; colEquiv := φ.colEquiv; unitary := φ.unitary r
  phase := φ.phase r; map_apply := φ.map_apply r

@[simp] lemma toIsotopism_rowEquiv {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (φ : FamilyIsotopism F₁ F₂) (r : ι) : (φ.toIsotopism r).rowEquiv = φ.rowEquiv := (rfl)

@[simp] lemma toIsotopism_colEquiv {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (φ : FamilyIsotopism F₁ F₂) (r : ι) : (φ.toIsotopism r).colEquiv = φ.colEquiv := (rfl)

@[simp] lemma toIsotopism_unitary {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (φ : FamilyIsotopism F₁ F₂) (r : ι) : (φ.toIsotopism r).unitary = φ.unitary r := (rfl)

@[simp] lemma toIsotopism_phase {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (φ : FamilyIsotopism F₁ F₂) (r : ι) : (φ.toIsotopism r).phase = φ.phase r := (rfl)

/-- The identity family isotopism. -/
noncomputable def refl {ι α : Type*} [Fintype α] (F : ι → QuantumLatinSquareOn α) :
    FamilyIsotopism F F where
  rowEquiv := Equiv.refl α; colEquiv := Equiv.refl α
  unitary _ := LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ α)
  phase _ _ _ := 1; map_apply _ _ _ := by simp

@[simp] lemma refl_rowEquiv {ι α : Type*} [Fintype α] (F : ι → QuantumLatinSquareOn α) :
    (FamilyIsotopism.refl F).rowEquiv = Equiv.refl α := (rfl)

@[simp] lemma refl_colEquiv {ι α : Type*} [Fintype α] (F : ι → QuantumLatinSquareOn α) :
    (FamilyIsotopism.refl F).colEquiv = Equiv.refl α := (rfl)

@[simp] lemma refl_unitary {ι α : Type*} [Fintype α] (F : ι → QuantumLatinSquareOn α) (r : ι) :
    (FamilyIsotopism.refl F).unitary r = LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ α) := (rfl)

@[simp] lemma refl_phase {ι α : Type*} [Fintype α] (F : ι → QuantumLatinSquareOn α)
    (r : ι) (i j : α) : (FamilyIsotopism.refl F).phase r i j = 1 := (rfl)

/-- Inverse of a family isotopism. -/
noncomputable def symm {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (φ : FamilyIsotopism F₁ F₂) : FamilyIsotopism F₂ F₁ where
  rowEquiv := φ.rowEquiv.symm; colEquiv := φ.colEquiv.symm; unitary r := (φ.unitary r).symm
  phase r u v := (φ.phase r (φ.rowEquiv u) (φ.colEquiv v))⁻¹
  map_apply r i j := by
    have h := congrArg (fun v ↦ ((φ.phase r i j : ℂ)⁻¹) • (φ.unitary r).symm v)
      (φ.map_apply r (φ.rowEquiv.symm i) (φ.colEquiv.symm j))
    simp only [Equiv.apply_symm_apply, map_smul, LinearIsometryEquiv.symm_apply_apply,
      smul_smul, inv_mul_cancel₀ (φ.phase r i j).coe_ne_zero, one_smul] at h
    simpa only [Equiv.apply_symm_apply, Circle.coe_inv] using h.symm

@[simp] lemma symm_rowEquiv {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (φ : FamilyIsotopism F₁ F₂) : φ.symm.rowEquiv = φ.rowEquiv.symm := (rfl)

@[simp] lemma symm_colEquiv {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (φ : FamilyIsotopism F₁ F₂) : φ.symm.colEquiv = φ.colEquiv.symm := (rfl)

@[simp] lemma symm_unitary {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (φ : FamilyIsotopism F₁ F₂) (r : ι) : φ.symm.unitary r = (φ.unitary r).symm := (rfl)

@[simp] lemma symm_phase {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (φ : FamilyIsotopism F₁ F₂) (r : ι) (u v : α) :
    φ.symm.phase r u v = (φ.phase r (φ.rowEquiv u) (φ.colEquiv v))⁻¹ := (rfl)

/-- Composition of family isotopisms in diagram order. -/
noncomputable def trans {ι α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    {F₃ : ι → QuantumLatinSquareOn γ}
    (φ : FamilyIsotopism F₁ F₂) (ψ : FamilyIsotopism F₂ F₃) : FamilyIsotopism F₁ F₃ where
  rowEquiv := φ.rowEquiv.trans ψ.rowEquiv; colEquiv := φ.colEquiv.trans ψ.colEquiv
  unitary r := (φ.unitary r).trans (ψ.unitary r)
  phase r u v := ψ.phase r u v * φ.phase r (ψ.rowEquiv.symm u) (ψ.colEquiv.symm v)
  map_apply r i j := by
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, LinearIsometryEquiv.trans_apply,
      Circle.coe_mul, ψ.map_apply, φ.map_apply, map_smul, smul_smul]

@[simp] lemma trans_rowEquiv {ι α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    {F₃ : ι → QuantumLatinSquareOn γ}
    (φ : FamilyIsotopism F₁ F₂) (ψ : FamilyIsotopism F₂ F₃) :
    (φ.trans ψ).rowEquiv = φ.rowEquiv.trans ψ.rowEquiv := (rfl)

@[simp] lemma trans_colEquiv {ι α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    {F₃ : ι → QuantumLatinSquareOn γ}
    (φ : FamilyIsotopism F₁ F₂) (ψ : FamilyIsotopism F₂ F₃) :
    (φ.trans ψ).colEquiv = φ.colEquiv.trans ψ.colEquiv := (rfl)

@[simp] lemma trans_unitary {ι α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    {F₃ : ι → QuantumLatinSquareOn γ}
    (φ : FamilyIsotopism F₁ F₂) (ψ : FamilyIsotopism F₂ F₃) (r : ι) :
    (φ.trans ψ).unitary r = (φ.unitary r).trans (ψ.unitary r) := (rfl)

@[simp] lemma trans_phase {ι α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    {F₃ : ι → QuantumLatinSquareOn γ}
    (φ : FamilyIsotopism F₁ F₂) (ψ : FamilyIsotopism F₂ F₃) (r : ι) (u v : γ) :
    (φ.trans ψ).phase r u v =
      ψ.phase r u v * φ.phase r (ψ.rowEquiv.symm u) (ψ.colEquiv.symm v) := (rfl)

end FamilyIsotopism

/-- Two families `F₁` and `F₂` of quantum Latin squares are isotopic when a `FamilyIsotopism`
exists between them. -/
def FamilyIsotopic {ι α β : Type*} [Fintype α] [Fintype β]
    (F₁ : ι → QuantumLatinSquareOn α) (F₂ : ι → QuantumLatinSquareOn β) : Prop :=
  Nonempty (FamilyIsotopism F₁ F₂)

/-- Definitional equality for `QuantumLatinSquareOn.FamilyIsotopic`. -/
lemma familyIsotopic_def {ι α β : Type*} [Fintype α] [Fintype β]
    (F₁ : ι → QuantumLatinSquareOn α) (F₂ : ι → QuantumLatinSquareOn β) :
    FamilyIsotopic F₁ F₂ = Nonempty (FamilyIsotopism F₁ F₂) := (rfl)

/-- Characterization of `QuantumLatinSquareOn.FamilyIsotopic` via `Nonempty`. -/
lemma familyIsotopic_iff {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β} :
    FamilyIsotopic F₁ F₂ ↔ Nonempty (FamilyIsotopism F₁ F₂) := (Iff.rfl)

/-- Family isotopy is reflexive. -/
theorem FamilyIsotopic.refl {ι α : Type*} [Fintype α] (F : ι → QuantumLatinSquareOn α) :
    FamilyIsotopic F F := ⟨FamilyIsotopism.refl F⟩

/-- Family isotopy is symmetric. -/
theorem FamilyIsotopic.symm {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (h : FamilyIsotopic F₁ F₂) : FamilyIsotopic F₂ F₁ := h.map FamilyIsotopism.symm

/-- Family isotopy is transitive. -/
theorem FamilyIsotopic.trans {ι α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    {F₃ : ι → QuantumLatinSquareOn γ}
    (h₁₂ : FamilyIsotopic F₁ F₂) (h₂₃ : FamilyIsotopic F₂ F₃) : FamilyIsotopic F₁ F₃ :=
  Nonempty.map2 FamilyIsotopism.trans h₁₂ h₂₃

/-- Family isotopy is an equivalence relation on `ι → QuantumLatinSquareOn α`. -/
theorem familyIsotopic_equivalence (ι α : Type*) [Fintype α] :
    Equivalence (FamilyIsotopic (ι := ι) (α := α)) :=
  ⟨FamilyIsotopic.refl, FamilyIsotopic.symm, FamilyIsotopic.trans⟩

/-- Family isotopy implies componentwise single-square isotopy. -/
theorem FamilyIsotopic.isotopic {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (h : FamilyIsotopic F₁ F₂) (r : ι) : (F₁ r).Isotopic (F₂ r) :=
  isotopic_iff.mpr ⟨h.some.toIsotopism r⟩

/-- Family isotopy preserves mutual orthogonality. -/
theorem FamilyIsotopic.areMutuallyOrthogonal {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (hIso : FamilyIsotopic F₁ F₂) (h₁ : AreMutuallyOrthogonal F₁) :
    AreMutuallyOrthogonal F₂ := by
  obtain ⟨φ⟩ := hIso
  have hF₂ : F₂ = fun r ↦ (F₁ r).isotopicMap φ.rowEquiv φ.colEquiv (φ.unitary r) (φ.phase r) :=
    funext fun r ↦ QuantumLatinSquareOn.ext fun i' j' ↦ by
      simpa [isotopicMap_apply] using φ.map_apply r (φ.rowEquiv.symm i') (φ.colEquiv.symm j')
  rw [hF₂]; exact h₁.isotopicMap φ.rowEquiv φ.colEquiv φ.unitary φ.phase

/-- Family isotopy preserves mutual orthogonality in both directions. -/
theorem FamilyIsotopic.areMutuallyOrthogonal_iff {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (hIso : FamilyIsotopic F₁ F₂) :
    AreMutuallyOrthogonal F₁ ↔ AreMutuallyOrthogonal F₂ :=
  ⟨hIso.areMutuallyOrthogonal, hIso.symm.areMutuallyOrthogonal⟩

/-- A family `F : ι → QuantumLatinSquareOn α` is classical when it is family-isotopic to a family
all of whose entries belong to the standard orthonormal basis `{EuclideanSpace.basisFun α ℂ k}`.
-/
def IsClassicalFamily {ι α : Type*} [Fintype α] (F : ι → QuantumLatinSquareOn α) : Prop :=
  ∃ F' : ι → QuantumLatinSquareOn α, FamilyIsotopic F F' ∧
    ∀ r : ι, ∀ i j : α, ∃ k : α, F' r i j = EuclideanSpace.basisFun α ℂ k

/-- Definitional unfolding of `QuantumLatinSquareOn.IsClassicalFamily`. -/
lemma isClassicalFamily_def {ι α : Type*} [Fintype α] {F : ι → QuantumLatinSquareOn α} :
    IsClassicalFamily F ↔ ∃ F' : ι → QuantumLatinSquareOn α, FamilyIsotopic F F' ∧
      ∀ r : ι, ∀ i j : α, ∃ k : α, F' r i j = EuclideanSpace.basisFun α ℂ k := (Iff.rfl)

/-- A family of quantum Latin squares is classical iff each member square is classical. -/
theorem isClassicalFamily_iff_forall_isClassical {ι α : Type*} [Fintype α]
    {F : ι → QuantumLatinSquareOn α} :
    IsClassicalFamily F ↔ ∀ r : ι, (F r).IsClassical := by
  constructor
  · rintro ⟨F', hIso, hBasis⟩ r
    exact isClassical_def.mpr ⟨F' r, hIso.isotopic r, hBasis r⟩
  · intro h
    choose U hU using fun r ↦ isClassical_iff_exists_unitary.mp (h r)
    choose k c hkc using hU
    refine ⟨fun r ↦ (F r).isotopicMap (Equiv.refl α) (Equiv.refl α) (U r) (fun i j ↦ (c r i j)⁻¹),
      ⟨⟨Equiv.refl α, Equiv.refl α, U, fun r i j ↦ (c r i j)⁻¹, fun r i j ↦ by simp⟩⟩,
      fun r i j ↦ ⟨k r i j, ?_⟩⟩
    simp only [isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply, hkc r i j, smul_smul,
      Circle.coe_inv, inv_mul_cancel₀ (c r i j).coe_ne_zero, one_smul]

private lemma exists_latinSquare_of_basis {α : Type*} [Fintype α] {Ψ' : QuantumLatinSquareOn α}
    (hBasis : ∀ i j : α, ∃ k : α, Ψ' i j = EuclideanSpace.basisFun α ℂ k) :
    ∃ L : LatinSquare α, Ψ' = ofLatinSquare L := by
  choose L₀ hL₀ using hBasis
  have hrow : ∀ i, Function.Injective (L₀ i) := fun i j₁ j₂ hj ↦
    (Ψ'.row_orthonormal i).linearIndependent.injective (by rw [hL₀ i j₁, hL₀ i j₂, hj])
  have hcol : ∀ j, Function.Injective (fun i ↦ L₀ i j) := fun j i₁ i₂ hi ↦
    (Ψ'.col_orthonormal j).linearIndependent.injective (by
      dsimp only at hi; rw [hL₀ i₁ j, hL₀ i₂ j, hi])
  let L : LatinSquare α := ⟨L₀, fun i ↦ Finite.injective_iff_bijective.mp (hrow i),
    fun j ↦ Finite.injective_iff_bijective.mp (hcol j)⟩
  exact ⟨L, QuantumLatinSquareOn.ext fun i j ↦ (hL₀ i j).trans (ofLatinSquare_apply L i j).symm⟩

/-- A family of quantum Latin squares is classical iff it is family-isotopic to embedded classical
Latin squares. -/
theorem isClassicalFamily_iff_exists_latinSquare {ι α : Type*} [Fintype α]
    {F : ι → QuantumLatinSquareOn α} :
    IsClassicalFamily F ↔
      ∃ L : ι → LatinSquare α, FamilyIsotopic F (fun r ↦ ofLatinSquare (L r)) := by
  constructor
  · rintro ⟨F', hIso, hBasis⟩
    choose L hL using fun r ↦ exists_latinSquare_of_basis (hBasis r)
    exact ⟨L, (show F' = fun r ↦ ofLatinSquare (L r) from funext hL) ▸ hIso⟩
  · rintro ⟨L, hIso⟩
    exact ⟨fun r ↦ ofLatinSquare (L r), hIso, fun r i j ↦ ⟨L r i j, ofLatinSquare_apply (L r) i j⟩⟩

/-- Every family of embedded classical Latin squares is a classical family. -/
theorem isClassicalFamily_ofLatinSquare {ι α : Type*} [Fintype α] (L : ι → LatinSquare α) :
    IsClassicalFamily (fun r ↦ ofLatinSquare (L r)) :=
  isClassicalFamily_iff_exists_latinSquare.mpr ⟨L, FamilyIsotopic.refl _⟩

/-- Family isotopy preserves family classicality. -/
theorem FamilyIsotopic.isClassicalFamily_iff {ι α β : Type*} [Fintype α] [Fintype β]
    {F₁ : ι → QuantumLatinSquareOn α} {F₂ : ι → QuantumLatinSquareOn β}
    (hIso : FamilyIsotopic F₁ F₂) :
    IsClassicalFamily F₁ ↔ IsClassicalFamily F₂ := by
  simp only [isClassicalFamily_iff_forall_isClassical]
  exact ⟨fun h r ↦ ((hIso.isotopic r).isClassical_iff).mp (h r),
    fun h r ↦ ((hIso.isotopic r).isClassical_iff).mpr (h r)⟩

end FamilyIsotopismAndClassical

/-! ### Supports, weights, standard form, and the three quantum sudoku rules -/

section SupportWeightAndSudoku

variable {α : Type*} [Fintype α]

/-- The coordinate support of a vector `v : EuclideanSpace ℂ α` with respect to the standard
basis. -/
noncomputable def vecSupport (v : EuclideanSpace ℂ α) : Finset α :=
  @Finset.filter α (fun k ↦ v k ≠ 0) (fun k ↦ Classical.propDecidable (v k ≠ 0)) Finset.univ

/-- Membership in `vecSupport v` is equivalent to non-vanishing of that coordinate. -/
@[simp, grind =]
lemma mem_vecSupport {v : EuclideanSpace ℂ α} {k : α} : k ∈ vecSupport v ↔ v k ≠ 0 := by
  classical
  simp [vecSupport]

/-- Definitional characterization of `QuantumLatinSquareOn.vecSupport` as a filtered `Finset`. -/
lemma vecSupport_def (v : EuclideanSpace ℂ α) [DecidablePred (fun k : α ↦ v k ≠ 0)] :
    vecSupport v = Finset.univ.filter (fun k ↦ v k ≠ 0) := by
  ext k; simp

/-- The weight of a vector `v : EuclideanSpace ℂ α`, defined as the cardinality of its support. -/
noncomputable def vecWeight (v : EuclideanSpace ℂ α) : ℕ := (vecSupport v).card

/-- Definitional unfolding of `QuantumLatinSquareOn.vecWeight`. -/
lemma vecWeight_def (v : EuclideanSpace ℂ α) : vecWeight v = (vecSupport v).card := (rfl)

@[simp] lemma vecSupport_zero : vecSupport (0 : EuclideanSpace ℂ α) = ∅ := by ext k; simp

@[simp] lemma vecWeight_zero : vecWeight (0 : EuclideanSpace ℂ α) = 0 := by
  rw [vecWeight_def, vecSupport_zero, Finset.card_empty]

@[simp] lemma vecSupport_smul_ne_zero {c : ℂ} (hc : c ≠ 0) (v : EuclideanSpace ℂ α) :
    vecSupport (c • v) = vecSupport v := by ext k; simp [hc]

@[simp] lemma vecWeight_smul_ne_zero {c : ℂ} (hc : c ≠ 0) (v : EuclideanSpace ℂ α) :
    vecWeight (c • v) = vecWeight v := by
  rw [vecWeight_def, vecSupport_smul_ne_zero hc, ← vecWeight_def]

lemma vecSupport_smul_circle (c : Circle) (v : EuclideanSpace ℂ α) :
    vecSupport ((c : ℂ) • v) = vecSupport v := vecSupport_smul_ne_zero c.coe_ne_zero v

lemma vecWeight_smul_circle (c : Circle) (v : EuclideanSpace ℂ α) :
    vecWeight ((c : ℂ) • v) = vecWeight v := vecWeight_smul_ne_zero c.coe_ne_zero v

@[simp] lemma vecSupport_basisFun (k : α) :
    vecSupport (EuclideanSpace.basisFun α ℂ k) = {k} := by
  classical
  ext j; simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

@[simp] lemma vecWeight_basisFun (k : α) :
    vecWeight (EuclideanSpace.basisFun α ℂ k) = 1 := by
  rw [vecWeight_def, vecSupport_basisFun, Finset.card_singleton]

lemma vecSupport_eq_empty_iff {v : EuclideanSpace ℂ α} : vecSupport v = ∅ ↔ v = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_vecSupport, not_not, PiLp.ext_iff]
  rfl

lemma vecWeight_eq_zero_iff {v : EuclideanSpace ℂ α} : vecWeight v = 0 ↔ v = 0 := by
  rw [vecWeight_def, Finset.card_eq_zero, vecSupport_eq_empty_iff]

lemma vecSupport_nonempty_of_ne_zero {v : EuclideanSpace ℂ α} (hv : v ≠ 0) :
    (vecSupport v).Nonempty :=
  Finset.ne_empty_iff_nonempty.mp (vecSupport_eq_empty_iff.not.mpr hv)

lemma vecSupport_nonempty_of_norm_eq_one {v : EuclideanSpace ℂ α} (hv : ‖v‖ = 1) :
    (vecSupport v).Nonempty :=
  vecSupport_nonempty_of_ne_zero (fun h ↦ by simp [h] at hv)

/-- Every unit vector has positive weight. -/
theorem vecWeight_pos_of_norm_eq_one {v : EuclideanSpace ℂ α} (hv : ‖v‖ = 1) :
    0 < vecWeight v :=
  Finset.card_pos.mpr (vecSupport_nonempty_of_norm_eq_one hv)

lemma vecWeight_le_card (v : EuclideanSpace ℂ α) : vecWeight v ≤ Fintype.card α := by
  rw [vecWeight_def]; exact (vecSupport v).card_le_univ

lemma eq_sum_vecSupport (v : EuclideanSpace ℂ α) :
    v = ∑ k ∈ vecSupport v, v k • EuclideanSpace.basisFun α ℂ k := by
  have hsub : ∑ k ∈ vecSupport v, v k • EuclideanSpace.basisFun α ℂ k =
      ∑ k : α, v k • EuclideanSpace.basisFun α ℂ k :=
    Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      simp [not_not.mp (mem_vecSupport.not.mp hk)]
  rw [hsub]
  simpa [EuclideanSpace.basisFun_repr] using ((EuclideanSpace.basisFun α ℂ).sum_repr' v).symm

lemma inner_eq_sum_inter_vecSupport [DecidableEq α] (u v : EuclideanSpace ℂ α) :
    inner ℂ u v = ∑ k ∈ vecSupport u ∩ vecSupport v, starRingEnd ℂ (u k) * v k := by
  have h1 : inner ℂ u v = ∑ k : α, starRingEnd ℂ (u k) * v k := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [h1]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
  rw [Finset.mem_inter, mem_vecSupport, mem_vecSupport, not_and_or, not_not, not_not] at hk
  rcases hk with h0 | h0 <;> simp [h0]

/-- Vectors with disjoint coordinate supports are orthogonal. -/
theorem inner_eq_zero_of_disjoint_vecSupport {u v : EuclideanSpace ℂ α}
    (h : Disjoint (vecSupport u) (vecSupport v)) : inner ℂ u v = 0 := by
  have hterm : ∀ k : α, v k * starRingEnd ℂ (u k) = 0 := fun k ↦ by
    by_cases hu : u k = 0
    · simp [hu]
    · have hv : v k = 0 := by
        by_contra hv0
        exact Finset.disjoint_left.mp h (mem_vecSupport.mpr hu) (mem_vecSupport.mpr hv0)
      simp [hv]
  simp [PiLp.inner_apply, RCLike.inner_apply, hterm]

/-- Characterization of weight `1` as having singleton support. -/
theorem vecWeight_eq_one_iff_vecSupport_eq_singleton {v : EuclideanSpace ℂ α} :
    vecWeight v = 1 ↔ ∃ k : α, vecSupport v = {k} := by
  rw [vecWeight_def, Finset.card_eq_one]

/-- A unit vector has weight `1` if and only if it is a phase multiple of a standard basis
vector. -/
theorem vecWeight_eq_one_iff {v : EuclideanSpace ℂ α} (hv : ‖v‖ = 1) :
    vecWeight v = 1 ↔ ∃ (k : α) (c : Circle), v = (c : ℂ) • EuclideanSpace.basisFun α ℂ k := by
  constructor
  · intro hw
    obtain ⟨k, hk⟩ := vecWeight_eq_one_iff_vecSupport_eq_singleton.mp hw
    have hvk_eq : v = v k • EuclideanSpace.basisFun α ℂ k := by
      conv_lhs => rw [eq_sum_vecSupport v, hk, Finset.sum_singleton]
    have hnorm : ‖v k‖ = 1 := by
      have hn := congrArg norm hvk_eq
      rw [hv, norm_smul, (EuclideanSpace.basisFun α ℂ).orthonormal.1 k, mul_one] at hn
      exact hn.symm
    exact ⟨k, ⟨v k, mem_sphere_zero_iff_norm.mpr hnorm⟩, hvk_eq⟩
  · rintro ⟨k, c, rfl⟩
    rw [vecWeight_smul_circle, vecWeight_basisFun]

/-- If every entry of `Ψ` has weight `1`, then `Ψ` is classical. -/
theorem isClassical_of_forall_vecWeight_eq_one {Ψ : QuantumLatinSquareOn α}
    (hw : ∀ i j : α, vecWeight (Ψ i j) = 1) : Ψ.IsClassical := by
  rw [isClassical_iff_exists_unitary]
  refine ⟨LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ α), fun i j ↦ ?_⟩
  simpa using (vecWeight_eq_one_iff (Ψ.norm_apply i j)).mp (hw i j)

/-- Unitary-pattern exclusion for singleton-support vectors: if `vecSupport u = {k}` and
`inner ℂ u v = 0`, then `k ∉ vecSupport v`. -/
theorem not_mem_vecSupport_of_inner_eq_zero {u v : EuclideanSpace ℂ α} {k : α}
    (hu : vecSupport u = {k}) (hinner : inner ℂ u v = 0) : k ∉ vecSupport v := by
  classical
  intro hk
  have hk_u : k ∈ vecSupport u := by rw [hu]; exact Finset.mem_singleton_self k
  have hsum : inner ℂ u v = starRingEnd ℂ (u k) * v k := by
    rw [inner_eq_sum_inter_vecSupport, show vecSupport u ∩ vecSupport v = {k} from
      hu ▸ Finset.singleton_inter_of_mem hk, Finset.sum_singleton]
  rw [hsum] at hinner
  rcases mul_eq_zero.mp hinner with hu0 | hv0
  · exact (mem_vecSupport.mp hk_u) (star_eq_zero.mp hu0)
  · exact (mem_vecSupport.mp hk) hv0

/-- General weight-`1` exclusion: if `vecWeight u = 1`, `k ∈ vecSupport u`, and
`inner ℂ u v = 0`, then `k ∉ vecSupport v`. -/
theorem not_mem_vecSupport_of_vecWeight_eq_one_of_inner_eq_zero {u v : EuclideanSpace ℂ α} {k : α}
    (hw : vecWeight u = 1) (hk : k ∈ vecSupport u) (hinner : inner ℂ u v = 0) :
    k ∉ vecSupport v := by
  obtain ⟨k₀, hk₀⟩ := vecWeight_eq_one_iff_vecSupport_eq_singleton.mp hw
  obtain rfl : k = k₀ := Finset.mem_singleton.mp (hk₀ ▸ hk)
  exact not_mem_vecSupport_of_inner_eq_zero hk₀ hinner

/-- Quantum sudoku rule #2 along a row: a weight-`1` entry `Ψ i j₀` supported at `{k}` forces
`k ∉ vecSupport (Ψ i j)` for all `j ≠ j₀`. -/
theorem not_mem_vecSupport_row_of_vecSupport_eq_singleton {Ψ : QuantumLatinSquareOn α}
    {i j₀ j k : α} (hsupp : vecSupport (Ψ i j₀) = {k}) (hj : j ≠ j₀) :
    k ∉ vecSupport (Ψ i j) :=
  not_mem_vecSupport_of_inner_eq_zero hsupp (Ψ.inner_row_eq_zero hj.symm)

/-- Quantum sudoku rule #2 along a column: a weight-`1` entry `Ψ i₀ j` supported at `{k}` forces
`k ∉ vecSupport (Ψ i j)` for all `i ≠ i₀`. -/
theorem not_mem_vecSupport_col_of_vecSupport_eq_singleton {Ψ : QuantumLatinSquareOn α}
    {i₀ i j k : α} (hsupp : vecSupport (Ψ i₀ j) = {k}) (hi : i ≠ i₀) :
    k ∉ vecSupport (Ψ i j) :=
  not_mem_vecSupport_of_inner_eq_zero hsupp (Ψ.inner_col_eq_zero hi.symm)

/-- A quantum Latin square `Ψ` is in standard form at row `i₀` when row `i₀` equals the standard
orthonormal basis `j ↦ EuclideanSpace.basisFun α ℂ j`. -/
def IsStandardFormAt (Ψ : QuantumLatinSquareOn α) (i₀ : α) : Prop :=
  ∀ j : α, Ψ i₀ j = EuclideanSpace.basisFun α ℂ j

/-- Definitional equality for `QuantumLatinSquareOn.IsStandardFormAt`. -/
lemma isStandardFormAt_def (Ψ : QuantumLatinSquareOn α) (i₀ : α) :
    Ψ.IsStandardFormAt i₀ = ∀ j : α, Ψ i₀ j = EuclideanSpace.basisFun α ℂ j := (rfl)

/-- Characterization of `QuantumLatinSquareOn.IsStandardFormAt` entrywise on row `i₀`. -/
lemma isStandardFormAt_iff {Ψ : QuantumLatinSquareOn α} {i₀ : α} :
    Ψ.IsStandardFormAt i₀ ↔ ∀ j : α, Ψ i₀ j = EuclideanSpace.basisFun α ℂ j := (Iff.rfl)

/-- Every quantum Latin square `Ψ` is isotopic to one in standard form at row `i₀`. -/
theorem exists_isotopic_isStandardFormAt (Ψ : QuantumLatinSquareOn α) (i₀ : α) :
    ∃ Ψ' : QuantumLatinSquareOn α, Ψ.Isotopic Ψ' ∧ Ψ'.IsStandardFormAt i₀ := by
  let U := (Ψ.rowBasis i₀).equiv (EuclideanSpace.basisFun α ℂ) (Equiv.refl α)
  refine ⟨Ψ.isotopicMap (Equiv.refl α) (Equiv.refl α) U (fun _ _ ↦ 1),
    Ψ.isotopic_isotopicMap _ _ _ _, fun j ↦ ?_⟩
  simp only [isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply, Circle.coe_one, one_smul]
  rw [← Ψ.rowBasis_apply i₀ j, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]

/-- Quantum sudoku rule #1 (Standard form): every family `F : ι → QuantumLatinSquareOn α` is
family-isotopic to a family all of whose squares are in standard form at row `i₀`. -/
theorem exists_familyIsotopic_isStandardFormAt {ι : Type*} (F : ι → QuantumLatinSquareOn α)
    (i₀ : α) :
    ∃ F' : ι → QuantumLatinSquareOn α,
      FamilyIsotopic F F' ∧ ∀ r : ι, (F' r).IsStandardFormAt i₀ := by
  let U : ι → EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
    fun r ↦ ((F r).rowBasis i₀).equiv (EuclideanSpace.basisFun α ℂ) (Equiv.refl α)
  let F' : ι → QuantumLatinSquareOn α :=
    fun r ↦ (F r).isotopicMap (Equiv.refl α) (Equiv.refl α) (U r) (fun _ _ ↦ 1)
  refine ⟨F', ⟨⟨Equiv.refl α, Equiv.refl α, U, fun _ _ _ ↦ 1, fun r i j ↦ by simp [F']⟩⟩,
    fun r ↦ isStandardFormAt_iff.mpr fun j ↦ ?_⟩
  simp only [F', isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply, Circle.coe_one, one_smul]
  rw [← (F r).rowBasis_apply i₀ j, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]

/-- Coordinate vanishing from standard form (Rule #2): if `Ψ` is in standard form at `i₀` and
`i ≠ i₀`, then `Ψ i j j = 0`. -/
theorem IsStandardFormAt.apply_self_eq_zero_of_ne {Ψ : QuantumLatinSquareOn α} {i₀ : α}
    (h : Ψ.IsStandardFormAt i₀) {i : α} (hi : i ≠ i₀) (j : α) : Ψ i j j = 0 := by
  have h0 : inner ℂ (Ψ i₀ j) (Ψ i j) = 0 := Ψ.inner_col_eq_zero hi.symm
  rwa [h j, EuclideanSpace.basisFun_inner] at h0

/-- Quantum sudoku rule #2 (Unitary patterns): if `Ψ` is in standard form at `i₀` and `i ≠ i₀`,
then `j ∉ vecSupport (Ψ i j)`. -/
theorem IsStandardFormAt.not_mem_vecSupport_of_ne {Ψ : QuantumLatinSquareOn α} {i₀ : α}
    (h : Ψ.IsStandardFormAt i₀) {i : α} (hi : i ≠ i₀) (j : α) :
    j ∉ vecSupport (Ψ i j) := by
  rw [mem_vecSupport, not_not]; exact h.apply_self_eq_zero_of_ne hi j

/-- If `Ψ` is in standard form at `i₀` and `i ≠ i₀`, then `vecSupport (Ψ i j)` is contained in
`Finset.univ.erase j`. -/
theorem IsStandardFormAt.vecSupport_subset_erase [DecidableEq α] {Ψ : QuantumLatinSquareOn α}
    {i₀ : α} (h : Ψ.IsStandardFormAt i₀) {i : α} (hi : i ≠ i₀) (j : α) :
    vecSupport (Ψ i j) ⊆ Finset.univ.erase j := by
  intro k hk
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩
  rintro rfl; exact h.not_mem_vecSupport_of_ne hi k hk

/-- Coordinatewise zero-product form of quantum sudoku rule #3. -/
theorem Orthogonal.apply_mul_apply_eq_zero_of_isStandardFormAt {Ψ Φ : QuantumLatinSquareOn α}
    {i₀ : α} (horth : Ψ.Orthogonal Φ) (hΨ : Ψ.IsStandardFormAt i₀)
    (hΦ : Φ.IsStandardFormAt i₀) {i : α} (hi : i ≠ i₀) (j k : α) :
    Ψ i j k * Φ i j k = 0 := by
  have hne : (i₀, k) ≠ (i, j) := fun heq ↦ hi (congrArg Prod.fst heq).symm
  have h0 := (orthogonal_iff_inner.mp horth) i₀ k i j hne
  rwa [hΨ k, hΦ k, EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_inner] at h0

/-- Quantum sudoku rule #3 (Zero overlap): if `Ψ` and `Φ` are orthogonal and both in standard
form at `i₀`, then `vecSupport (Ψ i j)` and `vecSupport (Φ i j)` are disjoint for all `i ≠ i₀`.
-/
theorem Orthogonal.disjoint_vecSupport_of_isStandardFormAt {Ψ Φ : QuantumLatinSquareOn α}
    {i₀ : α} (horth : Ψ.Orthogonal Φ) (hΨ : Ψ.IsStandardFormAt i₀)
    (hΦ : Φ.IsStandardFormAt i₀) {i : α} (hi : i ≠ i₀) (j : α) :
    Disjoint (vecSupport (Ψ i j)) (vecSupport (Φ i j)) := by
  rw [Finset.disjoint_left]
  intro k hkΨ hkΦ
  rcases mul_eq_zero.mp (horth.apply_mul_apply_eq_zero_of_isStandardFormAt hΨ hΦ hi j k) with
    h0 | h0
  · exact (mem_vecSupport.mp hkΨ) h0
  · exact (mem_vecSupport.mp hkΦ) h0

end SupportWeightAndSudoku

/-! ### Order-`n` existence, Musto--Vicary bound, `M(n)`, and concrete witnesses -/

section BoundsAndWitnesses

/-- `ExistsMOQLS t n` holds when there exists a family of `t` mutually orthogonal quantum Latin
squares of order `n`. -/
def ExistsMOQLS (t n : ℕ) : Prop :=
  ∃ F : Fin t → QuantumLatinSquareOn (Fin n), AreMutuallyOrthogonal F

/-- Definitional unfolding of `QuantumLatinSquareOn.ExistsMOQLS`. -/
lemma existsMOQLS_def (t n : ℕ) :
    ExistsMOQLS t n ↔ ∃ F : Fin t → QuantumLatinSquareOn (Fin n), AreMutuallyOrthogonal F :=
  (Iff.rfl)

/-- Downward monotonicity of `ExistsMOQLS` in the number of squares `t`. -/
theorem ExistsMOQLS.mono {s t n : ℕ} (hst : s ≤ t) (h : ExistsMOQLS t n) : ExistsMOQLS s n := by
  obtain ⟨F, hF⟩ := h
  exact ⟨fun i ↦ F (Fin.castLE hst i), areMutuallyOrthogonal_iff.mpr fun i j hij ↦
    areMutuallyOrthogonal_iff.mp hF ((Fin.castLE_injective hst).ne hij)⟩

/-- `ExistsNonclassicalMOQLS t n` holds when there exists a non-classical family of `t` mutually
orthogonal quantum Latin squares of order `n`. -/
def ExistsNonclassicalMOQLS (t n : ℕ) : Prop :=
  ∃ F : Fin t → QuantumLatinSquareOn (Fin n), AreMutuallyOrthogonal F ∧ ¬ IsClassicalFamily F

/-- Definitional unfolding of `QuantumLatinSquareOn.ExistsNonclassicalMOQLS`. -/
lemma existsNonclassicalMOQLS_def (t n : ℕ) :
    ExistsNonclassicalMOQLS t n ↔
      ∃ F : Fin t → QuantumLatinSquareOn (Fin n), AreMutuallyOrthogonal F ∧ ¬ IsClassicalFamily F :=
  (Iff.rfl)

/-- Every non-classical MOQLS family witnesses `ExistsMOQLS`. -/
theorem ExistsNonclassicalMOQLS.existsMOQLS {t n : ℕ} (h : ExistsNonclassicalMOQLS t n) :
    ExistsMOQLS t n := ⟨h.choose, h.choose_spec.1⟩

/-- `maxNonclassicalMOQLS n` (`M(n)`) is the maximum `t` such that a non-classical set of `t`
mutually orthogonal quantum Latin squares of order `n` exists (or `0` when none exists). -/
noncomputable def maxNonclassicalMOQLS (n : ℕ) : ℕ :=
  sSup {t : ℕ | ExistsNonclassicalMOQLS t n}

/-- Definitional unfolding of `QuantumLatinSquareOn.maxNonclassicalMOQLS`. -/
lemma maxNonclassicalMOQLS_def (n : ℕ) :
    maxNonclassicalMOQLS n = sSup {t : ℕ | ExistsNonclassicalMOQLS t n} := (rfl)

/-- Musto--Vicary upper bound: on a finite carrier `α` with `|α| ≥ 2` (`[Nontrivial α]`), any
finite `ι`-indexed family of mutually orthogonal quantum Latin squares satisfies
`Fintype.card ι ≤ Fintype.card α - 1`. -/
theorem card_le_card_sub_one_of_areMutuallyOrthogonal {ι α : Type*} [Fintype ι] [Fintype α]
    [Nontrivial α] {F : ι → QuantumLatinSquareOn α} (hF : AreMutuallyOrthogonal F) :
    Fintype.card ι ≤ Fintype.card α - 1 := by
  classical
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne α
  obtain ⟨F', hIso, hStd⟩ := exists_familyIsotopic_isStandardFormAt F i₀
  have hF' : AreMutuallyOrthogonal F' := hIso.areMutuallyOrthogonal hF
  have hne : ∀ r : ι, (vecSupport (F' r i₁ i₀)).Nonempty :=
    fun r ↦ vecSupport_nonempty_of_norm_eq_one ((F' r).norm_apply i₁ i₀)
  choose g hg using hne
  let f : ι → {k : α // k ≠ i₀} := fun r ↦ ⟨g r, fun h0 ↦ by
    have hm : i₀ ∈ vecSupport (F' r i₁ i₀) := h0 ▸ hg r
    exact (hStd r).not_mem_vecSupport_of_ne hi.symm i₀ hm⟩
  have hf_inj : Function.Injective f := fun r s hrs ↦ by
    by_contra hrs_ne
    have hdisj := (areMutuallyOrthogonal_iff.mp hF' hrs_ne).disjoint_vecSupport_of_isStandardFormAt
      (hStd r) (hStd s) hi.symm i₀
    have hgrs : g r = g s := congrArg Subtype.val hrs
    have hms : g r ∈ vecSupport (F' s i₁ i₀) := by rw [hgrs]; exact hg s
    exact Finset.disjoint_left.mp hdisj (hg r) hms
  have hcard : Fintype.card {k : α // k ≠ i₀} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  exact (Fintype.card_le_of_injective f hf_inj).trans_eq hcard

/-- No `0`-element family of quantum Latin squares is non-classical. -/
theorem not_existsNonclassicalMOQLS_zero (n : ℕ) : ¬ ExistsNonclassicalMOQLS 0 n := by
  rintro ⟨F, -, hnc⟩
  exact hnc (isClassicalFamily_iff_forall_isClassical.mpr fun r ↦ Fin.elim0 r)

/-- For `n ≤ 1`, no non-classical MOQLS family of order `n` exists. -/
theorem not_existsNonclassicalMOQLS_of_le_one {n : ℕ} (hn : n ≤ 1) (t : ℕ) :
    ¬ ExistsNonclassicalMOQLS t n := by
  rintro ⟨F, -, hnc⟩
  exact hnc (isClassicalFamily_iff_forall_isClassical.mpr fun r ↦
    isClassical_of_card_le_one (by simpa using hn) (F r))

/-- For `n ≤ 2`, no non-classical MOQLS family of order `n` exists. -/
theorem not_existsNonclassicalMOQLS_of_le_two {n : ℕ} (hn : n ≤ 2) (t : ℕ) :
    ¬ ExistsNonclassicalMOQLS t n := by
  rintro ⟨F, -, hnc⟩
  exact hnc (isClassicalFamily_iff_forall_isClassical.mpr fun r ↦
    isClassical_of_card_le_two (by simpa using hn) (F r))

/-- For `2 ≤ n`, no MOQLS family of size exceeding `n - 1` exists. -/
theorem not_existsMOQLS_of_sub_one_lt {t n : ℕ} (hn : 2 ≤ n) (ht : n - 1 < t) :
    ¬ ExistsMOQLS t n := by
  rintro ⟨F, hF⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hle := card_le_card_sub_one_of_areMutuallyOrthogonal hF
  simp only [Fintype.card_fin] at hle; omega

/-- For every `n : ℕ`, the set `{t : ℕ | ExistsNonclassicalMOQLS t n}` is bounded above. -/
theorem bddAbove_existsNonclassicalMOQLS (n : ℕ) :
    BddAbove {t : ℕ | ExistsNonclassicalMOQLS t n} := by
  by_cases hn : n ≤ 1
  · exact ⟨0, fun t ht ↦ (not_existsNonclassicalMOQLS_of_le_one hn t ht).elim⟩
  · refine ⟨n - 1, fun t ⟨F, hF, _⟩ ↦ ?_⟩
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    simpa only [Fintype.card_fin] using card_le_card_sub_one_of_areMutuallyOrthogonal hF

/-- Musto--Vicary upper bound on `M(n)`: `maxNonclassicalMOQLS n ≤ n - 1` for every `n : ℕ`. -/
theorem maxNonclassicalMOQLS_le_sub_one (n : ℕ) : maxNonclassicalMOQLS n ≤ n - 1 := by
  rcases Set.eq_empty_or_nonempty {t : ℕ | ExistsNonclassicalMOQLS t n} with he | hne
  · rw [maxNonclassicalMOQLS_def, he, sSup_empty]; exact Nat.zero_le _
  · refine csSup_le hne fun t ⟨F, hF, hnc⟩ ↦ ?_
    by_cases hn : n ≤ 1
    · exact (not_existsNonclassicalMOQLS_of_le_one hn t ⟨F, hF, hnc⟩).elim
    · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      simpa only [Fintype.card_fin] using card_le_card_sub_one_of_areMutuallyOrthogonal hF

/-- Downward classicality transfer: if `1 ≤ m ≤ t` and every `m`-MOQLS of order `n` is classical,
then every `t`-MOQLS of order `n` is classical. -/
theorem not_existsNonclassicalMOQLS_of_le {m t n : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t)
    (h : ¬ ExistsNonclassicalMOQLS m n) : ¬ ExistsNonclassicalMOQLS t n := by
  rintro ⟨F, hF, hnc⟩
  rw [isClassicalFamily_iff_forall_isClassical, not_forall] at hnc
  obtain ⟨r₀, hr₀⟩ := hnc
  let σ : Equiv.Perm (Fin t) := Equiv.swap ⟨0, by omega⟩ r₀
  let ιMap : Fin m → Fin t := fun i ↦ σ (Fin.castLE hmt i)
  have hιMap_inj : Function.Injective ιMap := σ.injective.comp (Fin.castLE_injective hmt)
  refine h ⟨fun i ↦ F (ιMap i), areMutuallyOrthogonal_iff.mpr fun i j hij ↦
    areMutuallyOrthogonal_iff.mp hF (hιMap_inj.ne hij), fun hc ↦ hr₀ ?_⟩
  have h0 := (isClassicalFamily_iff_forall_isClassical.mp hc) ⟨0, by omega⟩
  simpa [ιMap, σ] using h0

/-- If every MOQLS family of order `n` with size `> k` is classical, then `maxNonclassicalMOQLS n
≤ k`. -/
theorem maxNonclassicalMOQLS_le_of_forall_classical {n k : ℕ}
    (h : ∀ t : ℕ, k < t → ∀ F : Fin t → QuantumLatinSquareOn (Fin n),
      AreMutuallyOrthogonal F → IsClassicalFamily F) :
    maxNonclassicalMOQLS n ≤ k := by
  rcases Set.eq_empty_or_nonempty {t : ℕ | ExistsNonclassicalMOQLS t n} with he | hne
  · rw [maxNonclassicalMOQLS_def, he, sSup_empty]; exact Nat.zero_le _
  · refine csSup_le hne fun t ⟨F, hF, hnc⟩ ↦ ?_
    by_contra hlt; exact hnc (h t (Nat.lt_of_not_le hlt) F hF)

/-- Any witness of `ExistsNonclassicalMOQLS t n` yields `t ≤ maxNonclassicalMOQLS n`. -/
theorem le_maxNonclassicalMOQLS {t n : ℕ} (h : ExistsNonclassicalMOQLS t n) :
    t ≤ maxNonclassicalMOQLS n := le_csSup (bddAbove_existsNonclassicalMOQLS n) h

/-- Whenever `1 ≤ maxNonclassicalMOQLS n`, the maximum `maxNonclassicalMOQLS n` is attained. -/
theorem existsNonclassicalMOQLS_maxNonclassicalMOQLS {n : ℕ}
    (h : 1 ≤ maxNonclassicalMOQLS n) : ExistsNonclassicalMOQLS (maxNonclassicalMOQLS n) n := by
  have hne : {t : ℕ | ExistsNonclassicalMOQLS t n}.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    rw [maxNonclassicalMOQLS_def, he, sSup_empty, Nat.bot_eq_zero] at h
    omega
  exact Nat.sSup_mem hne (bddAbove_existsNonclassicalMOQLS n)

@[simp] theorem maxNonclassicalMOQLS_zero : maxNonclassicalMOQLS 0 = 0 :=
  Nat.eq_zero_of_le_zero (maxNonclassicalMOQLS_le_sub_one 0)

@[simp] theorem maxNonclassicalMOQLS_one : maxNonclassicalMOQLS 1 = 0 :=
  Nat.eq_zero_of_le_zero (maxNonclassicalMOQLS_le_sub_one 1)

@[simp] theorem maxNonclassicalMOQLS_two : maxNonclassicalMOQLS 2 = 0 :=
  Nat.eq_zero_of_le_zero <| maxNonclassicalMOQLS_le_of_forall_classical fun _ _ _ _ ↦
    isClassicalFamily_iff_forall_isClassical.mpr fun _ ↦ isClassical_of_card_le_two (by simp) _

/-- Classical existence witness: there exist `2` mutually orthogonal quantum Latin squares of
order `3` (which form a classical family). -/
theorem existsMOQLS_two_three :
    ∃ F : Fin 2 → QuantumLatinSquareOn (Fin 3),
      AreMutuallyOrthogonal F ∧ IsClassicalFamily F := by
  obtain ⟨⟨L, hL⟩, -⟩ := LatinSquare.exists_areMutuallyOrthogonal_and_not_zmodThree
  let e : ZMod 3 ≃ Fin 3 := Fintype.equivFinOfCardEq (ZMod.card 3)
  let U : EuclideanSpace ℂ (ZMod 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (EuclideanSpace.basisFun (ZMod 3) ℂ).equiv (EuclideanSpace.basisFun (Fin 3) ℂ) e
  let F : Fin 2 → QuantumLatinSquareOn (Fin 3) := fun r ↦
    (ofLatinSquare (L r)).isotopicMap e e U (fun _ _ ↦ 1)
  refine ⟨F, (areMutuallyOrthogonal_ofLatinSquare_iff.mpr hL).isotopicMap e e _ _, ?_⟩
  have hIso : FamilyIsotopic (fun r ↦ ofLatinSquare (L r)) F :=
    ⟨⟨e, e, fun _ ↦ U, fun _ _ _ ↦ 1, fun r i j ↦ by simp [F]⟩⟩
  exact hIso.isClassicalFamily_iff.mp (isClassicalFamily_ofLatinSquare L)

section HadamardBlockFour

private noncomputable def hadamardScalar : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)

private lemma hadamardScalar_ne_zero : hadamardScalar ≠ 0 := by
  simp only [hadamardScalar, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
  exact Real.sqrt_ne_zero'.mpr (by norm_num)

private lemma hadamardScalar_mul_self : hadamardScalar * hadamardScalar = (2 : ℂ)⁻¹ := by
  rw [hadamardScalar, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

private noncomputable def hadamardVec (s : ℝ) : EuclideanSpace ℂ (Fin 4) :=
  hadamardScalar •
    (EuclideanSpace.basisFun (Fin 4) ℂ 0 + (s : ℂ) • EuclideanSpace.basisFun (Fin 4) ℂ 1)

private lemma inner_basis_four (a b : Fin 4) :
    inner ℂ (EuclideanSpace.basisFun (Fin 4) ℂ a) (EuclideanSpace.basisFun (Fin 4) ℂ b) =
      if a = b then (1 : ℂ) else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal a b

private lemma inner_hadamardVec {s₁ s₂ : ℝ} (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1) :
    inner ℂ (hadamardVec s₁) (hadamardVec s₂) = if s₁ = s₂ then (1 : ℂ) else 0 := by
  have hstar : starRingEnd ℂ hadamardScalar = hadamardScalar := by
    rw [hadamardScalar, ← Complex.ofReal_inv, Complex.conj_ofReal]
  have hst : ∀ {x : ℝ}, starRingEnd ℂ (x : ℂ) = (x : ℂ) := fun {x} ↦ Complex.conj_ofReal x
  simp only [hadamardVec, inner_smul_left, inner_smul_right, hstar, inner_add_left,
    inner_add_right, hst, inner_basis_four]
  have h01 : ((0 : Fin 4) = 1) = False := by decide
  have h10 : ((1 : Fin 4) = 0) = False := by decide
  simp only [h01, h10, ↓reduceIte]
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · norm_num
    calc hadamardScalar * (hadamardScalar + hadamardScalar)
        = 2 * (hadamardScalar * hadamardScalar) := by ring
      _ = 1 := by rw [hadamardScalar_mul_self]; norm_num
  · norm_num
  · norm_num
  · norm_num
    calc hadamardScalar * (hadamardScalar + hadamardScalar)
        = 2 * (hadamardScalar * hadamardScalar) := by ring
      _ = 1 := by rw [hadamardScalar_mul_self]; norm_num

private lemma inner_hadamardVec_basis (s : ℝ) (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    inner ℂ (hadamardVec s) (EuclideanSpace.basisFun (Fin 4) ℂ k) = 0 := by
  rw [hadamardVec, inner_smul_left, inner_add_left, inner_smul_left,
    inner_basis_four 0 k, inner_basis_four 1 k,
    ite_eq_right_iff.mpr (fun h ↦ (hk0 h.symm).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hk1 h.symm).elim)]
  simp

private lemma inner_basis_hadamardVec (s : ℝ) (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    inner ℂ (EuclideanSpace.basisFun (Fin 4) ℂ k) (hadamardVec s) = 0 := by
  rw [← inner_conj_symm, inner_hadamardVec_basis s k hk0 hk1, map_zero]

private noncomputable def hadamardRow (i j : Fin 4) : EuclideanSpace ℂ (Fin 4) :=
  let e := EuclideanSpace.basisFun (Fin 4) ℂ
  match i, j with
  | 0, j => e j
  | 1, 0 => e 1 | 1, 1 => e 0 | 1, 2 => e 3 | 1, 3 => e 2
  | 2, 0 => e 2 | 2, 1 => e 3 | 2, 2 => hadamardVec 1 | 2, 3 => hadamardVec (-1)
  | 3, 0 => e 3 | 3, 1 => e 2 | 3, 2 => hadamardVec (-1) | 3, 3 => hadamardVec 1

private lemma hadamardRow_symm (i j : Fin 4) : hadamardRow i j = hadamardRow j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma hadamardRow_orthonormal (i : Fin 4) : Orthonormal ℂ (hadamardRow i) := by
  have h11 : inner ℂ (hadamardVec 1) (hadamardVec 1) = 1 := by
    simpa using inner_hadamardVec (Or.inl rfl) (Or.inl rfl)
  have h1n : inner ℂ (hadamardVec 1) (hadamardVec (-1)) = 0 := by
    rw [inner_hadamardVec (Or.inl rfl) (Or.inr rfl)]; norm_num
  have hn1 : inner ℂ (hadamardVec (-1)) (hadamardVec 1) = 0 := by
    rw [inner_hadamardVec (Or.inr rfl) (Or.inl rfl)]; norm_num
  have hnn : inner ℂ (hadamardVec (-1)) (hadamardVec (-1)) = 1 := by
    simpa using inner_hadamardVec (Or.inr rfl) (Or.inr rfl)
  have hb2 : ∀ s, inner ℂ (hadamardVec s) (EuclideanSpace.basisFun (Fin 4) ℂ 2) = 0 :=
    fun s ↦ inner_hadamardVec_basis s 2 (by decide) (by decide)
  have hb3 : ∀ s, inner ℂ (hadamardVec s) (EuclideanSpace.basisFun (Fin 4) ℂ 3) = 0 :=
    fun s ↦ inner_hadamardVec_basis s 3 (by decide) (by decide)
  have h2b : ∀ s, inner ℂ (EuclideanSpace.basisFun (Fin 4) ℂ 2) (hadamardVec s) = 0 :=
    fun s ↦ inner_basis_hadamardVec s 2 (by decide) (by decide)
  have h3b : ∀ s, inner ℂ (EuclideanSpace.basisFun (Fin 4) ℂ 3) (hadamardVec s) = 0 :=
    fun s ↦ inner_basis_hadamardVec s 3 (by decide) (by decide)
  have hrow2 : Orthonormal ℂ (hadamardRow 2) := by
    rw [orthonormal_iff_ite]; intro j₁ j₂
    fin_cases j₁ <;> fin_cases j₂
    all_goals
      dsimp only [hadamardRow]
      try rw [inner_basis_four]
      try rw [h11]
      try rw [h1n]
      try rw [hn1]
      try rw [hnn]
      try rw [hb2]
      try rw [hb3]
      try rw [h2b]
      try rw [h3b]
      norm_num
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  fin_cases i
  · exact (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal
  · change Orthonormal ℂ (hadamardRow 1)
    have hEq : hadamardRow 1 = (EuclideanSpace.basisFun (Fin 4) ℂ) ∘ σ := by
      ext j k; fin_cases j <;> rfl
    rw [hEq]
    exact (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal.comp σ σ.injective
  · exact hrow2
  · change Orthonormal ℂ (hadamardRow 3)
    have hEq : hadamardRow 3 = hadamardRow 2 ∘ σ := by
      ext j k; fin_cases j <;> rfl
    rw [hEq]
    exact hrow2.comp σ σ.injective

private lemma hadamardRow_col_orthonormal (j : Fin 4) :
    Orthonormal ℂ (fun i ↦ hadamardRow i j) := by
  simpa only [hadamardRow_symm] using hadamardRow_orthonormal j

/-- Explicit `4 × 4` non-classical quantum Latin square with a `2 × 2` Hadamard block
`1/√2 (|0⟩ ± |1⟩)` in the lower-right `2 × 2` corner. -/
noncomputable def hadamardBlockFour : QuantumLatinSquareOn (Fin 4) where
  toFun := hadamardRow
  row_orthonormal := hadamardRow_orthonormal
  col_orthonormal := hadamardRow_col_orthonormal

/-- Evaluating `hadamardBlockFour` at `(0, j)` returns the `j`-th standard basis vector. -/
lemma hadamardBlockFour_zero (j : Fin 4) :
    hadamardBlockFour 0 j = EuclideanSpace.basisFun (Fin 4) ℂ j := by
  simp [hadamardBlockFour, hadamardRow]

/-- Evaluating `hadamardBlockFour` at `(2, 2)` returns `1/√2 (|0⟩ + |1⟩)`. -/
lemma hadamardBlockFour_two_two :
    hadamardBlockFour 2 2 =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        (EuclideanSpace.basisFun (Fin 4) ℂ 0 + EuclideanSpace.basisFun (Fin 4) ℂ 1) := by
  simp [hadamardBlockFour, hadamardRow, hadamardVec, hadamardScalar]

/-- The `4 × 4` Hadamard-block quantum Latin square `hadamardBlockFour` is non-classical. -/
theorem not_isClassical_hadamardBlockFour : ¬ hadamardBlockFour.IsClassical := by
  intro hC
  obtain ⟨j', c, hj'⟩ := (isClassical_iff_forall_mem_row (0 : Fin 4)).mp hC 2 2
  rw [hadamardBlockFour_two_two, hadamardBlockFour_zero] at hj'
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 0) hj'
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 1) hj'
  simp only [PiLp.smul_apply, PiLp.add_apply, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, smul_eq_mul] at h0 h1
  have hne : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ≠ 0 := hadamardScalar_ne_zero
  have hj0 : j' = 0 := by by_contra h; simp [Ne.symm h, hne] at h0
  have hj1 : j' = 1 := by by_contra h; simp [Ne.symm h, hne] at h1
  exact absurd (hj0.symm.trans hj1) (by decide)

/-- There exists a non-classical `1`-element MOQLS of order `4`. -/
theorem existsNonclassicalMOQLS_one_four : ExistsNonclassicalMOQLS 1 4 :=
  ⟨fun _ ↦ hadamardBlockFour, areMutuallyOrthogonal_iff.mpr Subsingleton.pairwise, fun hC ↦
    not_isClassical_hadamardBlockFour ((isClassicalFamily_iff_forall_isClassical.mp hC) 0)⟩

/-- At least one non-classical MOQLS of order `4` exists: `1 ≤ M(4)`. -/
theorem one_le_maxNonclassicalMOQLS_four : 1 ≤ maxNonclassicalMOQLS 4 :=
  le_maxNonclassicalMOQLS existsNonclassicalMOQLS_one_four

end HadamardBlockFour

end BoundsAndWitnesses

end QuantumLatinSquareOn
