/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Isogeny
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Period Matrices, Matrix Equations of Homomorphisms, Dual Complex Tori, and CM Quadraticity

This module develops normalized period matrices `τ ∈ M_g(ℂ)` (`det(Im τ) ≠ 0`) for complex tori
under standard Lean axioms, establishing:

1. Real and imaginary part matrices (`reMatrix`, `imMatrix`), period-matrix nondegeneracy
   (`IsPeriodMatrix`), equivalence with `ℝ`-basis independence of the `2g` period columns
   `periodColumn τ`, and concrete period-matrix complex tori `ofPeriodMatrix τ hτ`.
2. Intrinsic normalized period matrices `X.HasPeriodMatrix g τ` on universe-polymorphic complex
   tori `X : ComplexTorus.{u}`, existence of normalized period matrices `exists_hasPeriodMatrix`,
   invariance under isomorphism, and block-diagonal / diagonal period matrices of products and
   powers (`HasPeriodMatrix.prod`, `HasPeriodMatrix.finPi_one`, `HasPeriodMatrix.pow_one`).
3. Kernel finiteness and surjectivity characterizations of holomorphic homomorphisms via their
   analytic representations (`Hom.finite_ker_iff_injective_analyticRep`,
   `Hom.surjective_iff_surjective_analyticRep`), together with the integral matrix equation
   `P = σ B + D`, `P τ = σ A + C` (`Hom.exists_periodMatrix_representation`).
4. The dual complex torus `X.dual = Hom_{ℂ-anti}(V, ℂ) / Λ^∨`, contravariant dual homomorphisms
   `Hom.dual`, and the transpose period matrix theorem `HasPeriodMatrix.dual`.
5. Equivalence of complex multiplication on an elliptic curve with period matrix `(τ₀)` and
   `[ℚ(τ₀) : ℚ] = 2` (`hasComplexMultiplication_iff_degree_two`), with concrete positive and
   negative period-matrix witnesses.

## Main declarations

- `PaperLib.AlgebraicGeometry.ComplexTorus.imMatrix`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.reMatrix`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.IsPeriodMatrix`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.periodColumn`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.periodLattice`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.ofPeriodMatrix`.
- `PaperLib.AlgebraicGeometry.ComplexTorus.HasPeriodMatrix`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.exists_hasPeriodMatrix`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.HasPeriodMatrix.prod`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.HasPeriodMatrix.finPi_one`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.HasPeriodMatrix.pow_one`.
- `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.finite_ker_iff_injective_analyticRep`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.surjective_iff_surjective_analyticRep`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.exists_periodMatrix_representation`.
- `PaperLib.AlgebraicGeometry.ComplexTorus.AntilinearDual`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.dualLattice`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.dual`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.Hom.dual`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.HasPeriodMatrix.dual`.
- `PaperLib.AlgebraicGeometry.ComplexTorus.hasComplexMultiplication_iff_degree_two`.

## References

* Robert Auffarth, Jorge Duque Franco, *On the Picard number and the extension degree of period
  matrices of complex tori*, arXiv:2503.21642 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Module Set Topology
open scoped IntermediateField Matrix TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry

namespace ComplexTorus

/-! ### 1. Real and imaginary part matrices, period columns, and `ofPeriodMatrix` -/

/-- Entrywise imaginary part `Im(τ) ∈ M_{m × n}(ℝ)` of a complex matrix `τ`. -/
@[expose] def imMatrix {m n : Type*} (τ : Matrix m n ℂ) : Matrix m n ℝ :=
  τ.map Complex.im

theorem imMatrix_def {m n : Type*} (τ : Matrix m n ℂ) : imMatrix τ = τ.map Complex.im := rfl

@[simp, grind =] theorem imMatrix_apply {m n : Type*} (τ : Matrix m n ℂ) (i : m) (j : n) :
    imMatrix τ i j = (τ i j).im := rfl

@[simp, grind =] theorem imMatrix_transpose {m n : Type*} (τ : Matrix m n ℂ) :
    imMatrix τ.transpose = (imMatrix τ).transpose := rfl

/-- Entrywise real part `Re(τ) ∈ M_{m × n}(ℝ)` of a complex matrix `τ`. -/
@[expose] def reMatrix {m n : Type*} (τ : Matrix m n ℂ) : Matrix m n ℝ :=
  τ.map Complex.re

theorem reMatrix_def {m n : Type*} (τ : Matrix m n ℂ) : reMatrix τ = τ.map Complex.re := rfl

@[simp, grind =] theorem reMatrix_apply {m n : Type*} (τ : Matrix m n ℂ) (i : m) (j : n) :
    reMatrix τ i j = (τ i j).re := rfl

@[simp, grind =] theorem reMatrix_transpose {m n : Type*} (τ : Matrix m n ℂ) :
    reMatrix τ.transpose = (reMatrix τ).transpose := rfl

/-- A complex `g × g` matrix `τ` is a **normalized period matrix** if `det(Im τ) ≠ 0`. -/
@[expose] def IsPeriodMatrix {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  (imMatrix τ).det ≠ 0

theorem isPeriodMatrix_def {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    IsPeriodMatrix τ = ((imMatrix τ).det ≠ 0) := rfl

@[simp, grind =] theorem isPeriodMatrix_iff {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    IsPeriodMatrix τ ↔ (imMatrix τ).det ≠ 0 := Iff.rfl

/-- Period-matrix nondegeneracy is preserved under matrix transposition. -/
theorem IsPeriodMatrix.transpose {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMatrix τ) :
    IsPeriodMatrix τ.transpose := by
  rwa [isPeriodMatrix_iff, imMatrix_transpose, Matrix.det_transpose]

/-- Matrix transposition preserves `IsPeriodMatrix` as an equivalence. -/
@[grind =] theorem isPeriodMatrix_transpose_iff {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    IsPeriodMatrix τ.transpose ↔ IsPeriodMatrix τ :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- The `2g` period columns `(τ_{•,1}, …, τ_{•,g}, e_1, …, e_g)` in `Fin g → ℂ` associated to
`τ : Matrix (Fin g) (Fin g) ℂ`. -/
@[expose] def periodColumn {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : Fin g ⊕ Fin g → (Fin g → ℂ)
  | Sum.inl j => fun i ↦ τ i j
  | Sum.inr j => Pi.single j 1

@[simp, grind =] theorem periodColumn_inl {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (j i : Fin g) :
    periodColumn τ (Sum.inl j) i = τ i j := rfl

@[simp, grind =] theorem periodColumn_inr {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (j : Fin g) :
    periodColumn τ (Sum.inr j) = Pi.single j 1 := rfl

/-- The `ℝ`-linear coordinate isomorphism `(Fin g → ℂ) ≃ₗ[ℝ] (Fin g ⊕ Fin g → ℝ)` splitting real
and imaginary parts. -/
@[expose] def complexPiRealEquiv (g : ℕ) : (Fin g → ℂ) ≃ₗ[ℝ] (Fin g ⊕ Fin g → ℝ) where
  toFun z := Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)
  invFun u i := ⟨u (Sum.inl i), u (Sum.inr i)⟩
  left_inv z := funext fun i ↦ Complex.ext rfl rfl
  right_inv u := funext fun s ↦ by cases s <;> rfl
  map_add' _ _ := funext fun s ↦ by cases s <;> rfl
  map_smul' _ _ := funext fun s ↦ by cases s <;> simp

/-- The real `(Fin g ⊕ Fin g) × (Fin g ⊕ Fin g)` coordinate block matrix of `periodColumn τ`. -/
@[expose] def periodRealBlockMatrix {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ :=
  Matrix.fromBlocks (reMatrix τ) 1 (imMatrix τ) 0

private lemma complexPiRealEquiv_periodColumn {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (s : Fin g ⊕ Fin g) :
    complexPiRealEquiv g (periodColumn τ s) =
      (periodRealBlockMatrix τ).mulVecLin (Pi.single s 1) := by
  ext t
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases s with
  | inl j =>
    cases t with
    | inl i => rfl
    | inr i => rfl
  | inr j =>
    cases t with
    | inl i =>
      change ((Pi.single j (1 : ℂ) : Fin g → ℂ) i).re = (1 : Matrix (Fin g) (Fin g) ℝ) i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij, Matrix.one_apply_ne hij]
    | inr i =>
      change ((Pi.single j (1 : ℂ) : Fin g → ℂ) i).im = 0
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]

private lemma complexPiRealEquiv_sum_periodColumn {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Fin g ⊕ Fin g → ℝ) :
    complexPiRealEquiv g (∑ s : Fin g ⊕ Fin g, c s • periodColumn τ s) =
      (periodRealBlockMatrix τ).mulVecLin c := by
  calc complexPiRealEquiv g (∑ s : Fin g ⊕ Fin g, c s • periodColumn τ s)
      = ∑ s : Fin g ⊕ Fin g, c s • complexPiRealEquiv g (periodColumn τ s) := by simp
    _ = ∑ s : Fin g ⊕ Fin g, c s • (periodRealBlockMatrix τ).mulVecLin (Pi.single s 1) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [complexPiRealEquiv_periodColumn]
    _ = (periodRealBlockMatrix τ).mulVecLin (∑ s : Fin g ⊕ Fin g, c s • Pi.single s 1) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ (map_smul _ _ _).symm
    _ = (periodRealBlockMatrix τ).mulVecLin c := by
          congr 1
          ext s
          simp [Pi.single_apply]

/-- Nonvanishing of `det(periodRealBlockMatrix τ)` is equivalent to `IsPeriodMatrix τ`. -/
theorem det_periodRealBlockMatrix_ne_zero_iff {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    (periodRealBlockMatrix τ).det ≠ 0 ↔ IsPeriodMatrix τ := by
  let J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ := Matrix.fromBlocks 0 1 1 0
  have hJ_sq : J * J = 1 := by
    simp [J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hJ_det_ne : J.det ≠ 0 := fun h0 ↦ by
    have h1 : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ).det := Matrix.det_one.symm
        _ = (J * J).det := by rw [hJ_sq]
        _ = J.det * J.det := Matrix.det_mul J J
        _ = 0 := by rw [h0, mul_zero]
    exact one_ne_zero h1
  have hJM : J * periodRealBlockMatrix τ = Matrix.fromBlocks (imMatrix τ) 0 (reMatrix τ) 1 := by
    simp [J, periodRealBlockMatrix, Matrix.fromBlocks_multiply]
  have hdet : J.det * (periodRealBlockMatrix τ).det = (imMatrix τ).det := by
    calc J.det * (periodRealBlockMatrix τ).det
        = (J * periodRealBlockMatrix τ).det := (Matrix.det_mul J _).symm
      _ = (Matrix.fromBlocks (imMatrix τ) 0 (reMatrix τ) 1).det := by rw [hJM]
      _ = (imMatrix τ).det * (1 : Matrix (Fin g) (Fin g) ℝ).det :=
          Matrix.det_fromBlocks_zero₁₂ _ _ _
      _ = (imMatrix τ).det := by rw [Matrix.det_one, mul_one]
  rw [IsPeriodMatrix, ← hdet, mul_ne_zero_iff]
  exact ⟨fun h ↦ ⟨hJ_det_ne, h⟩, fun h ↦ h.2⟩

/-- The `2g` vectors `periodColumn τ` are `ℝ`-linearly independent in `Fin g → ℂ` iff
`IsPeriodMatrix τ`. -/
theorem linearIndependent_periodColumn_iff {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    LinearIndependent ℝ (periodColumn τ) ↔ IsPeriodMatrix τ := by
  rw [← det_periodRealBlockMatrix_ne_zero_iff, Fintype.linearIndependent_iff]
  have hinj : Injective (periodRealBlockMatrix τ).mulVecLin ↔
      (periodRealBlockMatrix τ).det ≠ 0 := by
    change Injective (periodRealBlockMatrix τ).mulVec ↔ _
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [← hinj, injective_iff_map_eq_zero]
  refine forall_congr' fun c ↦ ?_
  rw [← (complexPiRealEquiv g).map_eq_zero_iff, complexPiRealEquiv_sum_periodColumn]
  exact imp_congr_right fun _ ↦ ⟨fun h ↦ funext h, fun h s ↦ congrFun h s⟩

/-- `IsPeriodMatrix τ` holds iff `periodColumn τ` is `ℝ`-linearly independent and spans
`Fin g → ℂ` over `ℝ`. -/
theorem isPeriodMatrix_iff_linearIndependent_and_span {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    IsPeriodMatrix τ ↔
      LinearIndependent ℝ (periodColumn τ) ∧
        Submodule.span ℝ (Set.range (periodColumn τ)) = ⊤ := by
  rw [← linearIndependent_periodColumn_iff]
  refine ⟨fun hli ↦ ⟨hli, ?_⟩, fun h ↦ h.1⟩
  have hinj : Injective (periodRealBlockMatrix τ).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext s
    refine Fintype.linearIndependent_iff.mp hli c ?_ s
    apply (complexPiRealEquiv g).injective
    rw [complexPiRealEquiv_sum_periodColumn, hc, map_zero]
  have hsurj : Surjective (periodRealBlockMatrix τ).mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  rw [eq_top_iff]
  intro z _
  obtain ⟨c, hc⟩ := hsurj (complexPiRealEquiv g z)
  have hz : z = ∑ s : Fin g ⊕ Fin g, c s • periodColumn τ s :=
    (complexPiRealEquiv g).injective ((complexPiRealEquiv_sum_periodColumn τ c).trans hc).symm
  rw [hz]
  exact sum_mem fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- The `ℝ`-basis `periodColumn τ` of `Fin g → ℂ` associated to `hτ : IsPeriodMatrix τ`. -/
@[expose] def periodRealBasis {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : IsPeriodMatrix τ) :
    Module.Basis (Fin g ⊕ Fin g) ℝ (Fin g → ℂ) :=
  let h := (isPeriodMatrix_iff_linearIndependent_and_span τ).mp hτ
  Module.Basis.mk h.1 h.2.ge

@[simp, grind =] theorem coe_periodRealBasis {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : IsPeriodMatrix τ) : ⇑(periodRealBasis τ hτ) = periodColumn τ :=
  Module.Basis.coe_mk ((isPeriodMatrix_iff_linearIndependent_and_span τ).mp hτ).1
    ((isPeriodMatrix_iff_linearIndependent_and_span τ).mp hτ).2.ge

/-- The `ℤ`-lattice `Λ_τ = τ ℤ^g + ℤ^g ⊆ Fin g → ℂ` spanned by `periodColumn τ`. -/
@[expose] def periodLattice {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : Submodule ℤ (Fin g → ℂ) :=
  Submodule.span ℤ (Set.range (periodColumn τ))

theorem periodLattice_def {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    periodLattice τ = Submodule.span ℤ (Set.range (periodColumn τ)) := rfl

/-- The `g`-dimensional complex torus `ℂ^g / (τ ℤ^g + ℤ^g)` for `hτ : IsPeriodMatrix τ`. -/
@[expose] def ofPeriodMatrix {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : IsPeriodMatrix τ) :
    ComplexTorus.{0} :=
  let b := periodRealBasis τ hτ
  have hlat : periodLattice τ = Submodule.span ℤ (Set.range b) := by
    rw [periodLattice_def, coe_periodRealBasis]
  let _ : DiscreteTopology (periodLattice τ) :=
    hlat ▸ (inferInstance : DiscreteTopology (Submodule.span ℤ (Set.range b)))
  { space := Fin g → ℂ
    lattice := periodLattice τ
    isZLattice := ⟨by rw [hlat, Submodule.span_span_of_tower, b.span_eq]⟩ }

@[simp, grind =] theorem dim_ofPeriodMatrix {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : IsPeriodMatrix τ) : (ofPeriodMatrix τ hτ).dim = g := by
  simp [dim_def, ofPeriodMatrix]

/-! ### 2. Intrinsic normalized period matrices on `X : ComplexTorus.{u}` -/

/-- `X.HasPeriodMatrix g τ` asserts that `X` admits a `ℂ`-basis `v : Basis (Fin g) ℂ X.space`
and a `ℤ`-basis `b : Basis (Fin g ⊕ Fin g) ℤ X.lattice` with `b(inr i) = v_i` and
`b(inl j) = ∑_k τ_{kj} v_k` (`(τ, I_g)` in coordinates). -/
@[expose]
def HasPeriodMatrix (X : ComplexTorus.{u}) (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ (v : Module.Basis (Fin g) ℂ X.space) (b : Module.Basis (Fin g ⊕ Fin g) ℤ X.lattice),
    (∀ i, (b (Sum.inr i) : X.space) = v i) ∧
    (∀ j, (b (Sum.inl j) : X.space) = ∑ k : Fin g, τ k j • v k)

theorem hasPeriodMatrix_def (X : ComplexTorus.{u}) (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    X.HasPeriodMatrix g τ =
      ∃ (v : Module.Basis (Fin g) ℂ X.space) (b : Module.Basis (Fin g ⊕ Fin g) ℤ X.lattice),
        (∀ i, (b (Sum.inr i) : X.space) = v i) ∧
        (∀ j, (b (Sum.inl j) : X.space) = ∑ k : Fin g, τ k j • v k) := rfl

@[grind =] theorem hasPeriodMatrix_iff (X : ComplexTorus.{u}) (g : ℕ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    X.HasPeriodMatrix g τ ↔
      ∃ (v : Module.Basis (Fin g) ℂ X.space) (b : Module.Basis (Fin g ⊕ Fin g) ℤ X.lattice),
        (∀ i, (b (Sum.inr i) : X.space) = v i) ∧
        (∀ j, (b (Sum.inl j) : X.space) = ∑ k : Fin g, τ k j • v k) := Iff.rfl

/-- If `X.HasPeriodMatrix g τ`, then `X.dim = g`. -/
theorem HasPeriodMatrix.dim_eq {X : ComplexTorus.{u}} {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : X.HasPeriodMatrix g τ) : X.dim = g := by
  obtain ⟨v, _, _, _⟩ := h
  rw [dim_def, Module.finrank_eq_card_basis v, Fintype.card_fin]

/-- Any matrix witnessing `X.HasPeriodMatrix g τ` satisfies `IsPeriodMatrix τ`. -/
theorem HasPeriodMatrix.isPeriodMatrix {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (h : X.HasPeriodMatrix g τ) : IsPeriodMatrix τ := by
  obtain ⟨v, b, hinr, hinl⟩ := h
  rw [← linearIndependent_periodColumn_iff]
  let bR := b.ofZLatticeBasis ℝ X.lattice
  let bMap := bR.map (v.equivFun.restrictScalars ℝ)
  have hcoe : ⇑bMap = periodColumn τ := by
    ext s i
    simp only [bMap, bR, Module.Basis.map_apply, LinearEquiv.restrictScalars_apply,
      Module.Basis.ofZLatticeBasis_apply]
    cases s with
    | inl j =>
      rw [hinl j]
      simp [Module.Basis.equivFun_apply, Finsupp.single_apply]
    | inr j =>
      rw [hinr j]
      simp [Pi.single_apply, eq_comm]
  exact hcoe ▸ bMap.linearIndependent

/-- The model complex torus `ofPeriodMatrix τ hτ` has normalized period matrix `τ`. -/
theorem hasPeriodMatrix_ofPeriodMatrix {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : IsPeriodMatrix τ) : (ofPeriodMatrix τ hτ).HasPeriodMatrix g τ := by
  let bR := periodRealBasis τ hτ
  have hliZ : LinearIndependent ℤ (periodColumn τ) :=
    coe_periodRealBasis τ hτ ▸ bR.linearIndependent.restrict_scalars' ℤ
  let v : Module.Basis (Fin g) ℂ (Fin g → ℂ) := Pi.basisFun ℂ (Fin g)
  let b : Module.Basis (Fin g ⊕ Fin g) ℤ (periodLattice τ) :=
    Module.Basis.span (R := ℤ) (M := Fin g → ℂ) hliZ
  have h_inr : ∀ i : Fin g, ((b (Sum.inr i)).val : Fin g → ℂ) = v i := fun i ↦
    (congrArg Subtype.val (Module.Basis.span_apply hliZ (Sum.inr i))).trans
      (Pi.basisFun_apply ℂ (Fin g) i).symm
  have h_inl : ∀ j : Fin g,
      ((b (Sum.inl j)).val : Fin g → ℂ) = ∑ m : Fin g, τ m j • v m := fun j ↦
    (congrArg Subtype.val (Module.Basis.span_apply hliZ (Sum.inl j))).trans <| funext fun k ↦ by
      simp [v, Pi.basisFun_apply, Pi.single_apply]
  exact ⟨v, b, h_inr, h_inl⟩

/-- Isomorphic complex tori admit the exact same normalized period matrices. -/
theorem Iso.hasPeriodMatrix_iff {X Y : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (e : X.Iso Y) :
    X.HasPeriodMatrix g τ ↔ Y.HasPeriodMatrix g τ := by
  suffices ∀ {A B : ComplexTorus.{u}} (f : A.Iso B),
      A.HasPeriodMatrix g τ → B.HasPeriodMatrix g τ from ⟨this e, this e.symm⟩
  intro A B f ⟨v, b, hinr, hinl⟩
  refine ⟨v.map f.analyticLinearEquiv, b.map f.latticeEquiv, fun i ↦ ?_, fun j ↦ ?_⟩
  · change (f.hom.integralRep (b (Sum.inr i)) : B.space) = f.analyticLinearEquiv (v i)
    rw [coe_integralRep_apply, hinr i, Iso.analyticLinearEquiv_apply]
  · change (f.hom.integralRep (b (Sum.inl j)) : B.space) =
        ∑ k : Fin g, τ k j • f.analyticLinearEquiv (v k)
    rw [coe_integralRep_apply, hinl j, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Iso.analyticLinearEquiv_apply]

/-- A `1 × 1` complex matrix `(τ₀)` is a period matrix iff `τ₀.im ≠ 0`. -/
theorem isPeriodMatrix_fin_one_iff (τ₀ : ℂ) :
    IsPeriodMatrix (Matrix.of fun _ _ : Fin 1 ↦ τ₀) ↔ τ₀.im ≠ 0 := by
  simp [IsPeriodMatrix]

/-- Canonical isomorphism between the `1 × 1` period-matrix torus
`ofPeriodMatrix (Matrix.of fun _ _ ↦ τ₀)` and `ofUpperHalfPlane τ₀`. -/
@[expose] def ofPeriodMatrixOneIsoOfUpperHalfPlane (τ₀ : ℂ) (hτ₀ : τ₀.im ≠ 0) :
    (ofPeriodMatrix (Matrix.of fun _ _ : Fin 1 ↦ τ₀)
      ((isPeriodMatrix_fin_one_iff τ₀).mpr hτ₀)).Iso (ofUpperHalfPlane τ₀ hτ₀) :=
  let M : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ τ₀
  let e : (Fin 1 → ℂ) ≃ₗ[ℂ] ℂ := LinearEquiv.funUnique (Fin 1) ℂ ℂ
  Iso.ofAnalyticEquiv e
    (fun (v : Fin 1 → ℂ) hv ↦ by
      have hv' : v ∈ periodLattice M := hv
      have hle : periodLattice M ≤
          (upperHalfPlaneLattice τ₀).comap (e.toLinearMap.restrictScalars ℤ) := by
        rw [periodLattice_def, Submodule.span_le]
        rintro _ ⟨s, rfl⟩
        change e (periodColumn M s) ∈ upperHalfPlaneLattice τ₀
        rcases s with i | i <;> fin_cases i
        · exact (mem_upperHalfPlaneLattice_iff hτ₀).mpr ⟨1, 0, by simp [e, M]⟩
        · exact (mem_upperHalfPlaneLattice_iff hτ₀).mpr ⟨0, 1, by simp [e]⟩
      exact hle hv')
    (fun (w : ℂ) hw ↦ by
      obtain ⟨a, c, rfl⟩ := (mem_upperHalfPlaneLattice_iff hτ₀).mp hw
      have hcol : e.symm ((a : ℂ) * τ₀ + (c : ℂ)) =
          a • periodColumn M (Sum.inl 0) + c • periodColumn M (Sum.inr 0) := by
        ext i; fin_cases i; simp [e, M, zsmul_eq_mul]
      change e.symm ((a : ℂ) * τ₀ + (c : ℂ)) ∈ periodLattice M
      rw [hcol]
      exact add_mem (Submodule.smul_mem _ a (Submodule.subset_span ⟨Sum.inl 0, rfl⟩))
        (Submodule.smul_mem _ c (Submodule.subset_span ⟨Sum.inr 0, rfl⟩)))

/-- The `1`-dimensional upper-half-plane torus `ofUpperHalfPlane τ hτ` has `1 × 1` period matrix
`(τ)`. -/
theorem hasPeriodMatrix_ofUpperHalfPlane (τ : ℂ) (hτ : τ.im ≠ 0) :
    (ofUpperHalfPlane τ hτ).HasPeriodMatrix 1 (Matrix.of fun _ _ ↦ τ) :=
  (ofPeriodMatrixOneIsoOfUpperHalfPlane τ hτ).hasPeriodMatrix_iff.mp
    (hasPeriodMatrix_ofPeriodMatrix (Matrix.of fun _ _ ↦ τ) ((isPeriodMatrix_fin_one_iff τ).mpr hτ))

/-- A complex torus has a `0 × 0` period matrix iff its dimension is zero. -/
theorem hasPeriodMatrix_zero_iff {X : ComplexTorus.{u}} {τ : Matrix (Fin 0) (Fin 0) ℂ} :
    X.HasPeriodMatrix 0 τ ↔ X.dim = 0 := by
  refine ⟨HasPeriodMatrix.dim_eq, fun h0 ↦ ?_⟩
  have : Subsingleton X.space := finrank_zero_iff.mp h0
  have : Subsingleton X.lattice := Subtype.coe_injective.subsingleton
  exact ⟨Module.Basis.empty X.space, Module.Basis.empty X.lattice,
    fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩

/-- **Existence of normalized period matrices**: every complex torus `X` admits a normalized
period matrix `τ ∈ M_{X.dim}(ℂ)`. -/
theorem exists_hasPeriodMatrix (X : ComplexTorus.{u}) :
    ∃ τ : Matrix (Fin X.dim) (Fin X.dim) ℂ, X.HasPeriodMatrix X.dim τ := by
  classical
  let g := X.dim
  let bZ₀ := Module.Free.chooseBasis ℤ X.lattice
  have hcard₀ : Fintype.card (Module.Free.ChooseBasisIndex ℤ X.lattice) = 2 * g := by
    rw [← Module.finrank_eq_card_basis bZ₀, X.finrank_lattice]
  let w : Module.Basis (Fin (2 * g)) ℤ X.lattice := bZ₀.reindex (Fintype.equivFinOfCardEq hcard₀)
  let u : Fin (2 * g) → X.space := fun k ↦ (w k : X.space)
  have hu_inj : Injective u := Subtype.coe_injective.comp w.injective
  have hcoe_w : ⇑(w.ofZLatticeBasis ℝ X.lattice) = u :=
    funext fun k ↦ w.ofZLatticeBasis_apply ℝ X.lattice k
  have hspanR : Submodule.span ℝ (Set.range u) = ⊤ :=
    hcoe_w ▸ (w.ofZLatticeBasis ℝ X.lattice).span_eq
  have hspanC : Submodule.span ℂ (Set.range u) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hxR : x ∈ (⊤ : Submodule ℝ X.space) := Submodule.mem_top
    rw [← hspanR] at hxR
    exact Submodule.span_le (p := (Submodule.span ℂ (Set.range u)).restrictScalars ℝ).mpr
      (Submodule.subset_span (R := ℂ)) hxR
  obtain ⟨t, ht_sub, ht_span, hli_t⟩ := exists_linearIndependent ℂ (Set.range u)
  rw [hspanC] at ht_span
  let S : Finset (Fin (2 * g)) := Finset.univ.filter fun k ↦ u k ∈ t
  let eSt : S ≃ t :=
    { toFun k := ⟨u k.val, (Finset.mem_filter.mp k.property).2⟩
      invFun y := ⟨(ht_sub y.property).choose,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (ht_sub y.property).choose_spec.symm ▸ y.property⟩⟩
      left_inv k := Subtype.ext (hu_inj (ht_sub (Finset.mem_filter.mp k.property).2).choose_spec)
      right_inv y := Subtype.ext (ht_sub y.property).choose_spec }
  have hliS : LinearIndependent ℂ (fun k : S ↦ u k.val) := by
    simpa [Function.comp_def, eSt] using hli_t.comp eSt eSt.injective
  have hrangeS : Set.range (fun k : S ↦ u k.val) = t := by
    ext x
    simp only [S, Set.mem_range, Subtype.exists, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨k, hk, rfl⟩; exact hk, fun hx ↦ ⟨(ht_sub hx).choose,
      (ht_sub hx).choose_spec.symm ▸ hx, (ht_sub hx).choose_spec⟩⟩
  let vS : Module.Basis S ℂ X.space := Module.Basis.mk hliS (by rw [hrangeS]; exact ht_span.ge)
  have hcardS : Fintype.card S = g := (Module.finrank_eq_card_basis vS).symm
  have hcardSc : Fintype.card (Sᶜ : Finset (Fin (2 * g))) = g := by
    have hsum : S.card + Sᶜ.card = 2 * g := by simp
    have h1 : Fintype.card S = S.card := Fintype.card_coe S
    have h2 : Fintype.card (Sᶜ : Finset (Fin (2 * g))) = Sᶜ.card := Fintype.card_coe Sᶜ
    omega
  let eR : S ≃ Fin g := Fintype.equivFinOfCardEq hcardS
  let eL : (Sᶜ : Finset (Fin (2 * g))) ≃ Fin g := Fintype.equivFinOfCardEq hcardSc
  let eCompl : {k : Fin (2 * g) // k ∈ S} ⊕ {k : Fin (2 * g) // k ∉ S} ≃ Fin (2 * g) :=
    Equiv.sumCompl (· ∈ S)
  let eNot : (Sᶜ : Finset (Fin (2 * g))) ≃ {k : Fin (2 * g) // k ∉ S} :=
    { toFun k := ⟨k.val, Finset.mem_compl.mp k.property⟩, invFun k :=
        ⟨k.val, Finset.mem_compl.mpr k.property⟩
      left_inv _ := rfl, right_inv _ := rfl }
  let eSum : Fin (2 * g) ≃ Fin g ⊕ Fin g :=
    eCompl.symm.trans ((eR.sumCongr (eNot.symm.trans eL)).trans (Equiv.sumComm _ _))
  let v : Module.Basis (Fin g) ℂ X.space := vS.reindex eR
  let b : Module.Basis (Fin g ⊕ Fin g) ℤ X.lattice := w.reindex eSum
  refine ⟨fun k j ↦ v.repr (b (Sum.inl j) : X.space) k, v, b, fun i ↦ ?_, fun j ↦ by simp⟩
  rw [show b (Sum.inr i) = w (eR.symm i).val by simp [b, eSum, eCompl],
    show v i = u (eR.symm i).val by simp [v, vS]]

/-- Binary product of normalized period matrices yields the block-diagonal period matrix
`diag(τ₁, τ₂)`. -/
theorem HasPeriodMatrix.prod {X₁ X₂ : ComplexTorus.{u}} {g₁ g₂ : ℕ}
    {τ₁ : Matrix (Fin g₁) (Fin g₁) ℂ} {τ₂ : Matrix (Fin g₂) (Fin g₂) ℂ}
    (h₁ : X₁.HasPeriodMatrix g₁ τ₁) (h₂ : X₂.HasPeriodMatrix g₂ τ₂) :
    (X₁.prod X₂).HasPeriodMatrix (g₁ + g₂)
      ((Matrix.fromBlocks τ₁ 0 0 τ₂).reindex finSumFinEquiv finSumFinEquiv) := by
  obtain ⟨v₁, b₁, hinr₁, hinl₁⟩ := h₁; obtain ⟨v₂, b₂, hinr₂, hinl₂⟩ := h₂
  let v : Module.Basis (Fin (g₁ + g₂)) ℂ (X₁.space × X₂.space) :=
    (v₁.prod v₂).reindex finSumFinEquiv
  let eLat : (X₁.lattice × X₂.lattice) ≃ₗ[ℤ] (X₁.prod X₂).lattice :=
    { toFun x := ⟨(x.1.val, x.2.val), ⟨x.1.property, x.2.property⟩⟩
      invFun y := (⟨y.val.1, y.property.1⟩, ⟨y.val.2, y.property.2⟩)
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let eIdx : (Fin g₁ ⊕ Fin g₁) ⊕ (Fin g₂ ⊕ Fin g₂) ≃ Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂) :=
    (Equiv.sumSumSumComm (Fin g₁) (Fin g₁) (Fin g₂) (Fin g₂)).trans
      (finSumFinEquiv.sumCongr finSumFinEquiv)
  let b : Module.Basis (Fin (g₁ + g₂) ⊕ Fin (g₁ + g₂)) ℤ (X₁.prod X₂).lattice :=
    ((b₁.prod b₂).map eLat).reindex eIdx
  have hv_inl : ∀ i₁ : Fin g₁, v (Fin.castAdd g₂ i₁) = (v₁ i₁, 0) := fun i₁ ↦ by
    rw [← finSumFinEquiv_apply_left]; dsimp only [v]
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]; simp
  have hv_inr : ∀ i₂ : Fin g₂, v (Fin.natAdd g₁ i₂) = (0, v₂ i₂) := fun i₂ ↦ by
    rw [← finSumFinEquiv_apply_right]; dsimp only [v]
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]; simp
  have hb_inl : ∀ s₁ : Fin g₁ ⊕ Fin g₁,
      ((b (eIdx (Sum.inl s₁))).val : X₁.space × X₂.space) = ((b₁ s₁).val, 0) := fun s₁ ↦ by
    have h1 : b (eIdx (Sum.inl s₁)) = eLat ((b₁.prod b₂) (Sum.inl s₁)) := by
      dsimp only [b]
      rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply]
    rw [h1, show (b₁.prod b₂) (Sum.inl s₁) = (b₁ s₁, 0) by simp]; rfl
  have hb_inr : ∀ s₂ : Fin g₂ ⊕ Fin g₂,
      ((b (eIdx (Sum.inr s₂))).val : X₁.space × X₂.space) = (0, (b₂ s₂).val) := fun s₂ ↦ by
    have h1 : b (eIdx (Sum.inr s₂)) = eLat ((b₁.prod b₂) (Sum.inr s₂)) := by
      dsimp only [b]
      rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply]
    rw [h1, show (b₁.prod b₂) (Sum.inr s₂) = (0, b₂ s₂) by simp]; rfl
  have h_inr : ∀ i : Fin (g₁ + g₂), ((b (Sum.inr i)).val : X₁.space × X₂.space) = v i := fun i ↦ by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl i₁ =>
      change ((b (eIdx (Sum.inl (Sum.inr i₁)))).val : X₁.space × X₂.space) = _
      rw [hb_inl, hinr₁, finSumFinEquiv_apply_left, hv_inl]
    | inr i₂ =>
      change ((b (eIdx (Sum.inr (Sum.inr i₂)))).val : X₁.space × X₂.space) = _
      rw [hb_inr, hinr₂, finSumFinEquiv_apply_right, hv_inr]
  have h_inl : ∀ j : Fin (g₁ + g₂),
      ((b (Sum.inl j)).val : X₁.space × X₂.space) =
        ∑ k : Fin (g₁ + g₂),
          ((Matrix.fromBlocks τ₁ 0 0 τ₂).reindex finSumFinEquiv finSumFinEquiv) k j • v k :=
    fun j ↦ by
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      cases s with
      | inl j₁ =>
        refine (hb_inl (Sum.inl j₁)).trans ?_
        exact Prod.ext (by simp [hv_inl, hinl₁ j₁, Prod.smul_mk, Prod.fst_sum])
          (by simp [hv_inl, Prod.smul_mk, Prod.snd_sum])
      | inr j₂ =>
        refine (hb_inr (Sum.inl j₂)).trans ?_
        exact Prod.ext (by simp [hv_inr, Prod.smul_mk, Prod.fst_sum])
          (by simp [hv_inr, hinl₂ j₂, Prod.smul_mk, Prod.snd_sum])
  exact ⟨v, b, h_inr, h_inl⟩

/-- A finite product of `1`-dimensional complex tori with `1 × 1` period matrices `(σ_i)` has
diagonal period matrix `Matrix.diagonal σ`. -/
theorem HasPeriodMatrix.finPi_one {g : ℕ} {E : Fin g → ComplexTorus.{u}} {σ : Fin g → ℂ}
    (hE : ∀ i : Fin g, (E i).HasPeriodMatrix 1 (Matrix.of fun _ _ ↦ σ i)) :
    (finPi E).HasPeriodMatrix g (Matrix.diagonal σ) := by
  let vE : ∀ i : Fin g, Module.Basis (Fin 1) ℂ (E i).space := fun i ↦ (hE i).choose
  let bE : ∀ i : Fin g, Module.Basis (Fin 1 ⊕ Fin 1) ℤ (E i).lattice :=
    fun i ↦ (hE i).choose_spec.choose
  have hinr : ∀ i : Fin g, (bE i (Sum.inr 0) : (E i).space) = vE i 0 :=
    fun i ↦ (hE i).choose_spec.choose_spec.1 0
  have hinl : ∀ i : Fin g, (bE i (Sum.inl 0) : (E i).space) = σ i • vE i 0 :=
    fun i ↦ by simpa [vE, bE] using (hE i).choose_spec.choose_spec.2 0
  let eV : (∀ i : Fin g, (E i).space) ≃ₗ[ℂ] (Fin g → ℂ) :=
    (LinearEquiv.piCongrRight fun i ↦ (vE i).equivFun).trans
      { toFun f i := f i 0, invFun c i _ := c i
        left_inv f := funext fun i ↦ funext fun k ↦ by fin_cases k; rfl
        right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let eSub : (finPi E).lattice ≃ₗ[ℤ] ∀ i : Fin g, (E i).lattice :=
    { toFun x i := ⟨x.val i, x.property i trivial⟩, invFun y :=
        ⟨fun i ↦ (y i).val, fun i _ ↦ (y i).property⟩
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let eSumZ : (Fin g → Fin 1 ⊕ Fin 1 → ℤ) ≃ₗ[ℤ] (Fin g ⊕ Fin g → ℤ) :=
    { toFun f := Sum.elim (fun i ↦ f i (Sum.inl 0)) (fun i ↦ f i (Sum.inr 0))
      invFun c i := Sum.elim (fun _ ↦ c (Sum.inl i)) (fun _ ↦ c (Sum.inr i))
      left_inv f := funext fun i ↦ funext fun s ↦ by rcases s with k | k <;> fin_cases k <;> rfl
      right_inv c := funext fun s ↦ by cases s <;> rfl
      map_add' _ _ := funext fun s ↦ by cases s <;> rfl
      map_smul' _ _ := funext fun s ↦ by cases s <;> rfl }
  let eL : (finPi E).lattice ≃ₗ[ℤ] (Fin g ⊕ Fin g → ℤ) :=
    eSub.trans ((LinearEquiv.piCongrRight fun i ↦ (bE i).equivFun).trans eSumZ)
  let v : Module.Basis (Fin g) ℂ (∀ i : Fin g, (E i).space) := (Pi.basisFun ℂ (Fin g)).map eV.symm
  let b : Module.Basis (Fin g ⊕ Fin g) ℤ (finPi E).lattice :=
    (Pi.basisFun ℤ (Fin g ⊕ Fin g)).map eL.symm
  have hv_apply : ∀ (i m : Fin g), v i m = if m = i then vE m 0 else 0 := fun i m ↦ by
    dsimp only [v]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
    by_cases hmi : m = i
    · subst hmi; simp [eV, LinearEquiv.piCongrRight, Module.Basis.equivFun_symm_apply]
    · simp [eV, LinearEquiv.piCongrRight, Module.Basis.equivFun_symm_apply, hmi]
  have hb_inr : ∀ (i m : Fin g),
      ((b (Sum.inr i)).val : ∀ k, (E k).space) m = if m = i then vE m 0 else 0 := fun i m ↦ by
    have hb_eq : b (Sum.inr i) = eL.symm (Pi.single (Sum.inr i) 1) := by
      dsimp only [b]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
    rw [hb_eq]; by_cases hmi : m = i
    · subst hmi
      simp [eL, eSub, eSumZ, LinearEquiv.piCongrRight, Module.Basis.equivFun_symm_apply,
        Fintype.sum_sum_type, hinr]
    · simp [eL, eSub, eSumZ, LinearEquiv.piCongrRight, Module.Basis.equivFun_symm_apply,
        Fintype.sum_sum_type, Pi.single_apply, hmi]
  have hb_inl : ∀ (j m : Fin g),
      ((b (Sum.inl j)).val : ∀ k, (E k).space) m =
        if m = j then σ m • vE m 0 else 0 := fun j m ↦ by
    have hb_eq : b (Sum.inl j) = eL.symm (Pi.single (Sum.inl j) 1) := by
      dsimp only [b]; rw [Module.Basis.map_apply, Pi.basisFun_apply]
    rw [hb_eq]; by_cases hmj : m = j
    · subst hmj
      simp [eL, eSub, eSumZ, LinearEquiv.piCongrRight, Module.Basis.equivFun_symm_apply,
        Fintype.sum_sum_type, hinl]
    · simp [eL, eSub, eSumZ, LinearEquiv.piCongrRight, Module.Basis.equivFun_symm_apply,
        Fintype.sum_sum_type, Pi.single_apply, hmj]
  have h_inr : ∀ i : Fin g, ((b (Sum.inr i)).val : ∀ k, (E k).space) = v i :=
    fun i ↦ funext fun m ↦ (hb_inr i m).trans (hv_apply i m).symm
  have h_inl : ∀ j : Fin g, ((b (Sum.inl j)).val : ∀ k, (E k).space) =
      ∑ k : Fin g, Matrix.diagonal σ k j • v k := fun j ↦ funext fun m ↦ by
    rw [hb_inl j m, Finset.sum_apply, Finset.sum_eq_single j]
    · simp only [Pi.smul_apply, Matrix.diagonal_apply_eq, hv_apply j m]
      split_ifs with hmj <;> simp [hmj]
    · intro k _ hkj; simp [Matrix.diagonal_apply_ne _ hkj]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  exact ⟨v, b, h_inr, h_inl⟩

/-- The `g`-fold power `E^g` of a `1`-dimensional complex torus `E` with `1 × 1` period matrix
`(σ)` has scalar period matrix `Matrix.diagonal (fun _ ↦ σ)`. -/
theorem HasPeriodMatrix.pow_one {E : ComplexTorus.{u}} {σ : ℂ}
    (hE : E.HasPeriodMatrix 1 (Matrix.of fun _ _ ↦ σ)) (g : ℕ) :
    (E.pow g).HasPeriodMatrix g (Matrix.diagonal fun _ : Fin g ↦ σ) :=
  HasPeriodMatrix.finPi_one fun _ ↦ hE

/-! ### 3. Kernel/surjectivity characterizations and matrix equation of homomorphisms -/

/-- A homomorphism `f : X.Hom Y` has finite kernel iff its analytic representation
`f.analyticRep : X.space →ₗ[ℂ] Y.space` is injective. -/
theorem Hom.finite_ker_iff_injective_analyticRep {X Y : ComplexTorus.{u}} (f : X.Hom Y) :
    Finite (AddMonoidHom.ker f.toAddMonoidHom) ↔ Injective f.analyticRep := by
  let A := f.analyticRep
  constructor
  · intro hfin
    let K := X.subtorus (LinearMap.ker A) f.isSubtorusSubspace_ker
    let ι : K.Hom X := X.subtorusIncl (LinearMap.ker A) f.isSubtorusSubspace_ker
    have hι_ker : ∀ z : K, ι z ∈ AddMonoidHom.ker f.toAddMonoidHom := fun z ↦ by
      obtain ⟨w, rfl⟩ := K.mk_surjective z
      change f (ι (K.mk w)) = 0
      let w' : LinearMap.ker A := w
      have hw : A w'.val = 0 := w'.property
      have hmk : ι (K.mk w) = X.mk w'.val := rfl
      rw [hmk, ← mk_analyticRep]
      simp [A, hw]
    let toKer : K → AddMonoidHom.ker f.toAddMonoidHom := fun z ↦ ⟨ι z, hι_ker z⟩
    have htoKer_inj : Injective toKer := fun _ _ h ↦
      X.subtorusIncl_injective _ _ (congrArg Subtype.val h)
    have hfinK : Finite K := Finite.of_injective toKer htoKer_inj
    have hdim0 : Module.finrank ℂ (LinearMap.ker A) = 0 := by
      have hzd := (finite_iff_dim_eq_zero K).mp hfinK
      rwa [dim_subtorus] at hzd
    have : Subsingleton (LinearMap.ker A) := finrank_zero_iff.mp hdim0
    exact LinearMap.ker_eq_bot.mp Submodule.eq_bot_of_subsingleton
  · intro hinj
    have hclosed : IsClosed (AddMonoidHom.ker f.toAddMonoidHom : Set X) :=
      isClosed_singleton.preimage f.continuous
    have hcomp_ker : IsCompact (AddMonoidHom.ker f.toAddMonoidHom : Set X) := hclosed.isCompact
    have hdisc : DiscreteTopology (AddMonoidHom.ker f.toAddMonoidHom) := by
      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨x, hx⟩
      obtain ⟨v, rfl⟩ := X.mk_surjective x
      obtain ⟨φY, hvY, hφY⟩ := Y.isLocalHomeomorph_mk (A v)
      let U : Set X.space := A.toContinuousLinearMap ⁻¹' φY.source
      have hU_open : IsOpen U := φY.open_source.preimage A.toContinuousLinearMap.continuous
      have hvU : v ∈ U := hvY
      rw [isOpen_induced_iff]
      refine ⟨X.mk '' U, X.isOpenMap_mk U hU_open, ?_⟩
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_singleton_iff, Subtype.ext_iff]
      constructor
      · rintro ⟨u, huU, rfl⟩
        have hf_eq : Y.mk (A u) = Y.mk (A v) := by
          rw [mk_analyticRep, mk_analyticRep]
          exact hz.trans hx.symm
        have hAu : A u = A v := φY.injOn huU hvY (by simpa [hφY] using hf_eq)
        rw [hinj hAu]
      · rintro rfl; exact ⟨v, hvU, rfl⟩
    have _ : DiscreteTopology (AddMonoidHom.ker f.toAddMonoidHom) := hdisc
    have _ : CompactSpace (AddMonoidHom.ker f.toAddMonoidHom) :=
      isCompact_iff_compactSpace.mp hcomp_ker
    exact finite_of_compact_of_discrete

/-- A homomorphism `f : X.Hom Y` is surjective iff its analytic representation
`f.analyticRep : X.space →ₗ[ℂ] Y.space` is surjective. -/
theorem Hom.surjective_iff_surjective_analyticRep {X Y : ComplexTorus.{u}} (f : X.Hom Y) :
    Surjective f ↔ Surjective f.analyticRep := by
  let A := f.analyticRep
  constructor
  · intro hsurj
    rw [← LinearMap.range_eq_top]
    by_contra hran_ne
    let W := LinearMap.range A
    have hcov : Surjective (fun μ : Y.lattice ↦ W.mkQ (μ : Y.space)) := fun q ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective W q
      obtain ⟨x, hx⟩ := hsurj (Y.mk y)
      obtain ⟨v, rfl⟩ := X.mk_surjective x
      rw [← mk_analyticRep] at hx
      refine ⟨⟨y - A v, Y.mk_eq_mk_iff.mp hx.symm⟩, ?_⟩
      simp [W, map_sub, (Submodule.Quotient.mk_eq_zero W).mpr ⟨v, rfl⟩]
    have _ : Countable Y.lattice :=
      (Module.Free.chooseBasis ℤ Y.lattice).equivFun.toEquiv.injective.countable
    have _ : Countable (Y.space ⧸ W) := hcov.countable
    have hex : ∃ y : Y.space, y ∉ W := by
      by_contra hall; push Not at hall; exact hran_ne (eq_top_iff.mpr fun y _ ↦ hall y)
    obtain ⟨y₀, hy₀⟩ := hex
    have hq₀ : W.mkQ y₀ ≠ 0 := fun h0 ↦ hy₀ ((Submodule.Quotient.mk_eq_zero W).mp h0)
    have hinjR : Injective (fun r : ℝ ↦ (r : ℂ) • W.mkQ y₀) := fun _ _ hr ↦
      Complex.ofReal_injective (smul_left_injective ℂ hq₀ hr)
    have _ : Countable ℝ := hinjR.countable
    exact not_countable_univ (α := ℝ) (Set.countable_univ_iff.mpr inferInstance)
  · intro hsurj y
    obtain ⟨w, rfl⟩ := Y.mk_surjective y
    obtain ⟨v, rfl⟩ := hsurj w
    exact ⟨X.mk v, (mk_analyticRep f v).symm⟩

/-- **Matrix equation of a homomorphism**: in normalized period coordinates
`hX : X.HasPeriodMatrix gX τ` and `hY : Y.HasPeriodMatrix gY σ`, every homomorphism `f : X.Hom Y`
is represented by a complex matrix `P` and integer matrices `A, B, C, D` satisfying
`P = σ B + D` and `P τ = σ A + C`, with injectivity and surjectivity of `f.analyticRep` matching
`P.mulVecLin`. -/
theorem Hom.exists_periodMatrix_representation {X Y : ComplexTorus.{u}} {gX gY : ℕ}
    {τ : Matrix (Fin gX) (Fin gX) ℂ} {σ : Matrix (Fin gY) (Fin gY) ℂ}
    (hX : X.HasPeriodMatrix gX τ) (hY : Y.HasPeriodMatrix gY σ) (f : X.Hom Y) :
    ∃ (P : Matrix (Fin gY) (Fin gX) ℂ) (A B C D : Matrix (Fin gY) (Fin gX) ℤ),
      P = σ * B.map Int.cast + D.map Int.cast ∧
      P * τ = σ * A.map Int.cast + C.map Int.cast ∧
      (Injective f.analyticRep ↔ Injective P.mulVecLin) ∧
      (Surjective f.analyticRep ↔ Surjective P.mulVecLin) := by
  obtain ⟨vX, bX, hbX_inr, hbX_inl⟩ := hX
  obtain ⟨vY, bY, hbY_inr, hbY_inl⟩ := hY
  let P : Matrix (Fin gY) (Fin gX) ℂ := LinearMap.toMatrix vX vY f.analyticRep
  let R : Matrix (Fin gY ⊕ Fin gY) (Fin gX ⊕ Fin gX) ℤ :=
    LinearMap.toMatrix bX bY f.integralRep
  let A : Matrix (Fin gY) (Fin gX) ℤ := R.toBlocks₁₁
  let B : Matrix (Fin gY) (Fin gX) ℤ := R.toBlocks₁₂
  let C : Matrix (Fin gY) (Fin gX) ℤ := R.toBlocks₂₁
  let D : Matrix (Fin gY) (Fin gX) ℤ := R.toBlocks₂₂
  have hP_col : ∀ j : Fin gX, f.analyticRep (vX j) = ∑ i : Fin gY, P i j • vY i := fun j ↦ by
    simp [P, LinearMap.toMatrix_apply]
  have hR_col : ∀ s : Fin gX ⊕ Fin gX,
      f.analyticRep (bX s : X.space) =
        ∑ t : Fin gY ⊕ Fin gY, R t s • (bY t : Y.space) := fun s ↦ by
    have hlat : f.integralRep (bX s) = ∑ t : Fin gY ⊕ Fin gY, R t s • bY t := by
      simp [R, LinearMap.toMatrix_apply]
    simpa [map_sum] using congrArg (Subtype.val : Y.lattice → Y.space) hlat
  have hR_exp : ∀ s : Fin gX ⊕ Fin gX,
      f.analyticRep (bX s : X.space) =
        ∑ k : Fin gY, (∑ m : Fin gY, σ k m * (R (Sum.inl m) s : ℂ) + (R (Sum.inr k) s : ℂ)) •
          vY k := fun s ↦ by
    rw [hR_col s, Fintype.sum_sum_type]
    simp only [hbY_inl, hbY_inr, add_smul, Finset.sum_add_distrib]
    congr 1
    · calc ∑ m : Fin gY, R (Sum.inl m) s • ∑ k : Fin gY, σ k m • vY k
          = ∑ m : Fin gY, ∑ k : Fin gY, ((R (Sum.inl m) s : ℂ) * σ k m) • vY k :=
              Finset.sum_congr rfl fun m _ ↦ by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul]
        _ = ∑ k : Fin gY, (∑ m : Fin gY, σ k m * (R (Sum.inl m) s : ℂ)) • vY k := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ by
                rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← Int.cast_smul_eq_zsmul ℂ]
  have hP_fn : ⇑P.mulVecLin = vY.equivFun ∘ f.analyticRep ∘ vX.equivFun.symm := funext fun c ↦ by
    ext i; simp [P, Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply,
      Module.Basis.equivFun_apply, Module.Basis.equivFun_symm_apply, mul_comm]
  refine ⟨P, A, B, C, D, ?_, ?_, ?_, ?_⟩
  · ext i j
    have h1 : f.analyticRep (bX (Sum.inr j) : X.space) = ∑ k : Fin gY, P k j • vY k := by
      rw [hbX_inr j, hP_col j]
    have heq := congrFun (congrArg vY.equivFun (h1.symm.trans (hR_exp (Sum.inr j)))) i
    simpa [B, D, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply,
      Module.Basis.equivFun_apply, Finsupp.single_apply] using heq
  · ext i j
    have h1 : f.analyticRep (bX (Sum.inl j) : X.space) = ∑ k : Fin gY, (P * τ) k j • vY k := by
      rw [hbX_inl j, map_sum]
      calc ∑ m : Fin gX, f.analyticRep (τ m j • vX m)
          = ∑ m : Fin gX, τ m j • ∑ k : Fin gY, P k m • vY k :=
              Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, hP_col m]
        _ = ∑ k : Fin gY, (P * τ) k j • vY k := by
              simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ by
                rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm]
    have heq := congrFun (congrArg vY.equivFun (h1.symm.trans (hR_exp (Sum.inl j)))) i
    simpa [A, C, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.mul_apply,
      Module.Basis.equivFun_apply, Finsupp.single_apply] using heq
  · constructor
    · intro hinj u w huw
      have h1 : (⇑P.mulVecLin) u = (⇑P.mulVecLin) w := huw
      rw [hP_fn] at h1
      exact vX.equivFun.symm.injective (hinj (vY.equivFun.injective h1))
    · intro hinj x y hxy
      have h1 : (⇑P.mulVecLin) (vX.equivFun x) = (⇑P.mulVecLin) (vX.equivFun y) := by
        rw [hP_fn]; simp [hxy]
      exact vX.equivFun.injective (hinj h1)
  · constructor
    · intro hsurj c
      obtain ⟨x, hx⟩ := hsurj (vY.equivFun.symm c)
      refine ⟨vX.equivFun x, (congrFun hP_fn (vX.equivFun x)).trans ?_⟩
      dsimp only [Function.comp_apply]
      rw [vX.equivFun.symm_apply_apply, hx, vY.equivFun.apply_symm_apply]
    · intro hsurj y
      obtain ⟨c, hc⟩ := hsurj (vY.equivFun y)
      refine ⟨vX.equivFun.symm c, vY.equivFun.injective ?_⟩
      change vY.equivFun (f.analyticRep (vX.equivFun.symm c)) = vY.equivFun y
      exact (congrFun hP_fn c).symm.trans hc

/-! ### 4. Dual complex torus and transpose period matrix -/

/-- The `ℂ`-antilinear continuous dual space `V →SL[starRingEnd ℂ] ℂ` of a complex normed space
`V`. -/
abbrev AntilinearDual (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] : Type u :=
  V →SL[starRingEnd ℂ] ℂ

private lemma complex_smul_eq_re_add_im_I {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (z : ℂ) (v : V) : z • v = z.re • v + z.im • (Complex.I • v) := by
  calc z • v = ((z.re : ℂ) + (z.im : ℂ) * Complex.I) • v := by rw [Complex.re_add_im]
    _ = (z.re : ℂ) • v + ((z.im : ℂ) * Complex.I) • v := add_smul _ _ v
    _ = z.re • v + z.im • (Complex.I • v) := by
          rw [← algebraMap_smul ℂ z.re v, mul_smul, ← algebraMap_smul ℂ z.im (Complex.I • v)]
          rfl

private lemma I_smul_real_smul {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : ℝ) (v : V) : Complex.I • (r • v) = r • (Complex.I • v) := by
  rw [← algebraMap_smul ℂ r v, smul_smul, mul_comm, ← smul_smul, algebraMap_smul]

/-- Taking the imaginary part `ℓ ↦ (v ↦ Im(ℓ v))` defines an `ℝ`-linear equivalence between the
`ℂ`-antilinear continuous dual `AntilinearDual V` and the real continuous dual `V →L[ℝ] ℝ`, with
inverse `α ↦ (v ↦ -α(i v) + i α(v))`. -/
@[expose] def antilinearImEquiv (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    AntilinearDual V ≃ₗ[ℝ] (V →L[ℝ] ℝ) where
  toFun ℓ :=
    { toLinearMap :=
        { toFun v := (ℓ v).im
          map_add' u v := by simp
          map_smul' r v := by
            change (ℓ (r • v)).im = r * (ℓ v).im
            rw [← algebraMap_smul ℂ r v, ℓ.map_smulₛₗ]; simp }
      cont := Complex.continuous_im.comp ℓ.continuous }
  invFun α :=
    { toLinearMap :=
        { toFun v := -(α (Complex.I • v) : ℂ) + (α v : ℂ) * Complex.I
          map_add' u v := by simp [smul_add]; ring
          map_smul' z v := by
            have hz1 : α (z • v) = z.re * α v + z.im * α (Complex.I • v) := by
              rw [complex_smul_eq_re_add_im_I z v, map_add, α.map_smul, α.map_smul]; rfl
            have hz2 : α (Complex.I • (z • v)) = z.re * α (Complex.I • v) - z.im * α v := by
              have hIz : Complex.I • (z • v) = z.re • (Complex.I • v) - z.im • v := by
                rw [complex_smul_eq_re_add_im_I z v, smul_add, I_smul_real_smul,
                  I_smul_real_smul, ← mul_smul, Complex.I_mul_I, neg_one_smul, smul_neg,
                  sub_eq_add_neg]
              rw [hIz, map_sub, α.map_smul, α.map_smul]; rfl
            change -(α (Complex.I • (z • v)) : ℂ) + (α (z • v) : ℂ) * Complex.I =
              starRingEnd ℂ z * (-(α (Complex.I • v) : ℂ) + (α v : ℂ) * Complex.I)
            rw [hz1, hz2]
            exact Complex.ext (by simp; ring) (by simp) }
      cont := (Complex.continuous_ofReal.comp
        (α.continuous.comp (continuous_const_smul Complex.I))).neg.add
          ((Complex.continuous_ofReal.comp α.continuous).mul continuous_const) }
  left_inv ℓ := ContinuousLinearMap.ext fun v ↦
    Complex.ext (by simp [ℓ.map_smulₛₗ]) (by simp)
  right_inv α := ContinuousLinearMap.ext fun v ↦ by
    change (-(α (Complex.I • v) : ℂ) + (α v : ℂ) * Complex.I).im = α v; simp
  map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ rfl
  map_smul' r ℓ := ContinuousLinearMap.ext fun v ↦ by
    change ((r • ℓ) v).im = r * (ℓ v).im
    rw [← algebraMap_smul ℂ r ℓ, smul_apply]; simp

@[simp, grind =] theorem antilinearImEquiv_apply {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (ℓ : AntilinearDual V) (v : V) :
    antilinearImEquiv V ℓ v = (ℓ v).im := rfl

@[simp, grind =] theorem antilinearImEquiv_symm_apply {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (α : V →L[ℝ] ℝ) (v : V) :
    (antilinearImEquiv V).symm α v = -(α (Complex.I • v) : ℂ) + (α v : ℂ) * Complex.I := rfl

/-- The dual lattice `Λ^∨ = { ℓ ∈ AntilinearDual X.space | Im(ℓ(Λ)) ⊆ ℤ }` of a complex torus
`X`. -/
@[expose] def dualLattice (X : ComplexTorus.{u}) : Submodule ℤ (AntilinearDual X.space) where
  carrier := {ℓ | ∀ v ∈ X.lattice, ∃ n : ℤ, (ℓ v).im = n}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' h₁ h₂ v hv := by
    obtain ⟨n₁, hn₁⟩ := h₁ v hv; obtain ⟨n₂, hn₂⟩ := h₂ v hv
    exact ⟨n₁ + n₂, by push_cast; simp [hn₁, hn₂]⟩
  smul_mem' c ℓ h v hv := by
    obtain ⟨n, hn⟩ := h v hv
    refine ⟨c * n, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_apply, smul_eq_mul]; simp [hn]

@[grind =] theorem mem_dualLattice_iff {X : ComplexTorus.{u}}
    {ℓ : AntilinearDual X.space} :
    ℓ ∈ dualLattice X ↔ ∀ v ∈ X.lattice, ∃ n : ℤ, (ℓ v).im = n := Iff.rfl

/-- Canonical `ℝ`-basis of `AntilinearDual X.space` dual to `Module.Free.chooseBasis ℤ X.lattice`
under `(ℓ, v) ↦ Im(ℓ v)`. -/
@[expose] def dualRealBasis (X : ComplexTorus.{u}) :
    Module.Basis (Module.Free.ChooseBasisIndex ℤ X.lattice) ℝ (AntilinearDual X.space) := by
  classical
  let bZ := Module.Free.chooseBasis ℤ X.lattice
  let bR := bZ.ofZLatticeBasis ℝ X.lattice
  exact bR.dualBasis.map (LinearMap.toContinuousLinearMap.trans (antilinearImEquiv X.space).symm)

private lemma dualLattice_eq_span_dualRealBasis (X : ComplexTorus.{u}) :
    dualLattice X = Submodule.span ℤ (Set.range (dualRealBasis X)) := by
  classical
  let bZ := Module.Free.chooseBasis ℤ X.lattice
  let bR := bZ.ofZLatticeBasis ℝ X.lattice
  let eDual : Module.Dual ℝ X.space ≃ₗ[ℝ] AntilinearDual X.space :=
    LinearMap.toContinuousLinearMap.trans (antilinearImEquiv X.space).symm
  let bDual := bR.dualBasis.map eDual
  have hbDual_eq : dualRealBasis X = bDual := by simp [dualRealBasis, bZ, bR, eDual, bDual]
  rw [hbDual_eq]
  have hrepr : ∀ (ℓ : AntilinearDual X.space) i,
      bDual.repr ℓ i = (ℓ (bZ i : X.space)).im := fun ℓ i ↦ by
    have h1 : bDual.repr ℓ i = bR.dualBasis.repr (eDual.symm ℓ) i := by simp [bDual]
    rw [h1, Module.Basis.dualBasis_repr]
    change (LinearMap.toContinuousLinearMap.symm (antilinearImEquiv X.space ℓ)) (bR i) = _
    rw [bZ.ofZLatticeBasis_apply ℝ X.lattice i]; rfl
  apply le_antisymm
  · intro ℓ hℓ
    choose n hn using fun i ↦ hℓ (bZ i : X.space) (bZ i).property
    have hsum : ℓ = ∑ i, n i • bDual i := by
      conv_lhs => rw [← bDual.sum_repr ℓ]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hrepr ℓ i, hn i, Int.cast_smul_eq_zsmul ℝ]
    rw [hsum]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩ v hv
    let c := bZ.repr ⟨v, hv⟩
    have hv_eq : v = ∑ i, c i • (bZ i : X.space) := by
      calc v = ((∑ i, c i • bZ i : X.lattice) : X.space) :=
              congrArg Subtype.val (bZ.sum_repr ⟨v, hv⟩).symm
        _ = ∑ i, c i • (bZ i : X.space) := by simp
    have him_basis : ∀ i, (bDual j (bZ i : X.space)).im = if i = j then (1 : ℝ) else 0 :=
      fun i ↦ by rw [← hrepr (bDual j) i, bDual.repr_self, Finsupp.single_apply]
    refine ⟨∑ i, c i * (if i = j then 1 else 0), ?_⟩
    let α := antilinearImEquiv X.space (bDual j)
    change α v = _
    rw [hv_eq, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, α.map_smul, smul_eq_mul]
    exact congrArg ((c i : ℝ) * ·) ((him_basis i).trans (by simp))

/-- `dualLattice X` carries the discrete subspace topology inside `AntilinearDual X.space`. -/
instance instDiscreteTopologyDualLattice (X : ComplexTorus.{u}) :
    DiscreteTopology (dualLattice X) :=
  dualLattice_eq_span_dualRealBasis X ▸
    (inferInstance : DiscreteTopology (Submodule.span ℤ (Set.range (dualRealBasis X))))

/-- `dualLattice X` is a full-rank `ℤ`-lattice over `ℝ` in `AntilinearDual X.space`. -/
instance instIsZLatticeDualLattice (X : ComplexTorus.{u}) :
    IsZLattice ℝ (dualLattice X) :=
  ⟨by rw [dualLattice_eq_span_dualRealBasis X, Submodule.span_span_of_tower,
        (dualRealBasis X).span_eq]⟩

/-- The **dual complex torus** `X^∨ = AntilinearDual X.space / dualLattice X`. -/
@[expose] def dual (X : ComplexTorus.{u}) : ComplexTorus.{u} where
  space := AntilinearDual X.space
  lattice := dualLattice X
  finiteDimensional :=
    have _ : FiniteDimensional ℝ (AntilinearDual X.space) :=
      Module.Finite.of_basis (dualRealBasis X)
    Module.Finite.of_restrictScalars_finite ℝ ℂ (AntilinearDual X.space)

/-- The dual complex torus `X.dual` has the same dimension as `X`. -/
@[simp, grind =] theorem dim_dual (X : ComplexTorus.{u}) : X.dual.dim = X.dim := by
  have _ : FiniteDimensional ℝ (AntilinearDual X.space) :=
    Module.Finite.of_basis (dualRealBasis X)
  have _ : FiniteDimensional ℂ (AntilinearDual X.space) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ (AntilinearDual X.space)
  have hR_dual := Module.finrank_eq_card_basis (dualRealBasis X)
  have hR_orig := Module.finrank_eq_card_basis
    ((Module.Free.chooseBasis ℤ X.lattice).ofZLatticeBasis ℝ X.lattice)
  have hmul_dual : Module.finrank ℝ ℂ * X.dual.dim = Module.finrank ℝ (AntilinearDual X.space) :=
    dim_def X.dual ▸ Module.finrank_mul_finrank ℝ ℂ (AntilinearDual X.space)
  have hmul_orig : Module.finrank ℝ ℂ * X.dim = Module.finrank ℝ X.space :=
    dim_def X ▸ Module.finrank_mul_finrank ℝ ℂ X.space
  have h2 : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI]; simp
  rw [h2] at hmul_dual hmul_orig; omega

/-- The contravariant **dual homomorphism** `f.dual : Y.dual.Hom X.dual` induced by precomposition
with `f.analyticRep`. -/
@[expose] def Hom.dual {X Y : ComplexTorus.{u}} (f : X.Hom Y) : Y.dual.Hom X.dual :=
  let φ : X.space →L[ℂ] Y.space := LinearMap.toContinuousLinearMap f.analyticRep
  let L : Y.dual.space →ₗ[ℂ] X.dual.space :=
    { toFun (ℓ : AntilinearDual Y.space) := (ℓ.comp φ : AntilinearDual X.space)
      map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ rfl
      map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ rfl }
  Hom.ofAnalytic L fun _ hℓ v hv ↦ hℓ (f.analyticRep v) (analyticRep_mem_lattice f hv)

@[simp, grind =] theorem Hom.analyticRep_dual_apply {X Y : ComplexTorus.{u}} (f : X.Hom Y)
    (ℓ : AntilinearDual Y.space) :
    (f.dual.analyticRep ℓ : AntilinearDual X.space) =
      ℓ.comp (LinearMap.toContinuousLinearMap f.analyticRep) :=
  congrArg (fun M : Y.dual.space →ₗ[ℂ] X.dual.space ↦ (M ℓ : AntilinearDual X.space))
    (analyticRep_ofAnalytic _ _)

@[simp, grind =] theorem Hom.dual_id (X : ComplexTorus.{u}) :
    (Hom.id X).dual = Hom.id X.dual := by
  apply analyticRep_injective
  refine LinearMap.ext fun (ℓ : AntilinearDual X.space) ↦ ?_
  rw [Hom.analyticRep_dual_apply, analyticRep_id, analyticRep_id]
  exact ContinuousLinearMap.ext fun _ ↦ rfl

@[simp, grind =] theorem Hom.dual_comp {X Y Z : ComplexTorus.{u}} (g : Y.Hom Z) (f : X.Hom Y) :
    (g.comp f).dual = f.dual.comp g.dual := by
  apply analyticRep_injective
  refine LinearMap.ext fun (ℓ : AntilinearDual Z.space) ↦ ?_
  have hcomp : ((f.dual.comp g.dual).analyticRep ℓ : AntilinearDual X.space) =
      (f.dual.analyticRep (g.dual.analyticRep ℓ) : AntilinearDual X.space) :=
    congrArg (fun M : Z.dual.space →ₗ[ℂ] X.dual.space ↦ (M ℓ : AntilinearDual X.space))
      (analyticRep_comp f.dual g.dual)
  rw [Hom.analyticRep_dual_apply, hcomp, Hom.analyticRep_dual_apply, Hom.analyticRep_dual_apply,
    analyticRep_comp]
  exact ContinuousLinearMap.ext fun _ ↦ rfl

/-- If `f : X.Hom Y` is surjective, then `f.dual.analyticRep` is injective. -/
theorem Hom.injective_analyticRep_dual_of_surjective {X Y : ComplexTorus.{u}} {f : X.Hom Y}
    (hf : Surjective f) : Injective f.dual.analyticRep := by
  have hsurj : Surjective f.analyticRep := f.surjective_iff_surjective_analyticRep.mp hf
  intro (ℓ₁ : AntilinearDual Y.space) (ℓ₂ : AntilinearDual Y.space) h
  rw [Hom.analyticRep_dual_apply, Hom.analyticRep_dual_apply] at h
  refine ContinuousLinearMap.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj y
  exact congrArg (fun ω : AntilinearDual X.space ↦ ω x) h

/-- If `f : X.Hom Y` is surjective, then its dual homomorphism `f.dual` has finite kernel. -/
theorem Hom.finite_ker_dual_of_surjective {X Y : ComplexTorus.{u}} {f : X.Hom Y}
    (hf : Surjective f) : Finite (AddMonoidHom.ker f.dual.toAddMonoidHom) :=
  f.dual.finite_ker_iff_injective_analyticRep.mpr (f.injective_analyticRep_dual_of_surjective hf)

/-- **Period matrix of the dual complex torus**: if `X` has normalized period matrix `τ`, then the
dual complex torus `X.dual` has normalized period matrix `τ.transpose`. -/
theorem HasPeriodMatrix.dual {X : ComplexTorus.{u}} {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : X.HasPeriodMatrix g τ) : X.dual.HasPeriodMatrix g τ.transpose := by
  have hτ_pm : IsPeriodMatrix τ := HasPeriodMatrix.isPeriodMatrix h
  obtain ⟨v, b, hb_inr, hb_inl⟩ := h
  let R := reMatrix τ
  let Y := imMatrix τ
  have hY_det : IsUnit Y.det := isUnit_iff_ne_zero.mpr hτ_pm
  have hYYinv : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y hY_det
  have hYinvY : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y hY_det
  let conjSL : ℂ →SL[starRingEnd ℂ] ℂ :=
    { toLinearMap := { toFun := starRingEnd ℂ, map_add' := map_add _, map_smul' := by simp }
      cont := Complex.continuous_conj }
  let ℓ : Fin g → AntilinearDual X.space :=
    fun k ↦ conjSL.comp (LinearMap.toContinuousLinearMap (v.coord k))
  have hℓ_apply : ∀ (k : Fin g) (x : X.space), ℓ k x = starRingEnd ℂ (v.repr x k) := fun _ _ ↦ rfl
  have hℓ_v : ∀ k m : Fin g, ℓ k (v m) = if m = k then 1 else 0 := fun k m ↦ by
    rw [hℓ_apply, v.repr_self, Finsupp.single_apply]
    by_cases h : m = k
    · subst h; simp
    · simp [h, Ne.symm h]
  have hℓ_u : ∀ k m : Fin g,
      ℓ k (b (Sum.inl m) : X.space) = (R k m : ℂ) - (Y k m : ℂ) * Complex.I := fun k m ↦ by
    have hcoord : (v.coord k) (b (Sum.inl m) : X.space) = τ k m := by
      rw [hb_inl m, map_sum, Finset.sum_eq_single k]
      · simp
      · intro p _ hpk; simp [Finsupp.single_eq_of_ne (Ne.symm hpk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hℓ_apply, show v.repr (b (Sum.inl m) : X.space) k = (v.coord k) (b (Sum.inl m) : X.space)
      from rfl, hcoord]
    calc starRingEnd ℂ (τ k m)
        = starRingEnd ℂ (((τ k m).re : ℂ) + ((τ k m).im : ℂ) * Complex.I) := by
            rw [Complex.re_add_im]
      _ = (R k m : ℂ) - (Y k m : ℂ) * Complex.I :=
            Complex.ext (by simp [R]) (by simp [Y])
  let eEval : AntilinearDual X.space ≃ₗ[ℂ] (Fin g → ℂ) :=
    { toFun ω k := ω (v k)
      invFun c := ∑ k : Fin g, c k • ℓ k
      left_inv ω := ContinuousLinearMap.ext fun x ↦ by
        conv_rhs => rw [← v.sum_repr x]
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_apply, hℓ_apply, ω.map_smulₛₗ, smul_eq_mul, smul_eq_mul, mul_comm]
      right_inv c := funext fun m ↦ by
        change (∑ k : Fin g, c k • ℓ k) (v m) = c m
        rw [sum_apply]; simp [hℓ_v]
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let φ : Fin g → AntilinearDual X.space := fun j ↦ ∑ k : Fin g, ((Y⁻¹ j k : ℝ) : ℂ) • ℓ k
  let ψ : Fin g → AntilinearDual X.space := fun j ↦ ∑ k : Fin g, τ j k • φ k
  have hℓ_from_φ : ∀ k : Fin g, ∑ j : Fin g, ((Y k j : ℝ) : ℂ) • φ j = ℓ k := fun k ↦ by
    simp only [φ, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    calc ∑ m : Fin g, ∑ j : Fin g, (((Y k j : ℝ) : ℂ) * ((Y⁻¹ j m : ℝ) : ℂ)) • ℓ m
        = ∑ m : Fin g, (((Y * Y⁻¹) k m : ℝ) : ℂ) • ℓ m :=
            Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_smul]; simp [Matrix.mul_apply]
      _ = ℓ k := by
            rw [hYYinv, Finset.sum_eq_single k]
            · simp
            · intro m _ hmk; simp [Matrix.one_apply_ne (Ne.symm hmk)]
            · intro hk; exact absurd (Finset.mem_univ k) hk
  have hli_φ : LinearIndependent ℂ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    have hcℓ : ∀ k : Fin g, ∑ j : Fin g, c j * ((Y⁻¹ j k : ℝ) : ℂ) = 0 := fun k ↦ by
      simpa [eEval, φ, sum_apply, hℓ_v, eq_comm] using congrFun (congrArg eEval hc) k
    calc c j₀ = ∑ m : Fin g, c m * (((Y⁻¹ * Y) m j₀ : ℝ) : ℂ) := by
          rw [hYinvY, Finset.sum_eq_single j₀]
          · simp
          · intro m _ hm; simp [Matrix.one_apply_ne hm]
          · intro hj; exact absurd (Finset.mem_univ j₀) hj
      _ = ∑ k : Fin g, (∑ m : Fin g, c m * ((Y⁻¹ m k : ℝ) : ℂ)) * ((Y k j₀ : ℝ) : ℂ) := by
          simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
            Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ = 0 := by simp [hcℓ]
  have hspan_φ : Submodule.span ℂ (Set.range φ) = ⊤ := eq_top_iff.mpr fun ω _ ↦ by
    have hω : ω = ∑ k : Fin g, ω (v k) • ℓ k := (eEval.left_inv ω).symm
    rw [hω]
    refine sum_mem fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [← hℓ_from_φ k]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let vDual : Module.Basis (Fin g) ℂ (AntilinearDual X.space) := Module.Basis.mk hli_φ hspan_φ.ge
  have hφ_v : ∀ j m : Fin g, φ j (v m) = ((Y⁻¹ j m : ℝ) : ℂ) := fun j m ↦ by simp [φ, hℓ_v]
  have hφ_u : ∀ j m : Fin g,
      φ j (b (Sum.inl m) : X.space) =
        (((Y⁻¹ * R) j m : ℝ) : ℂ) - (((1 : Matrix (Fin g) (Fin g) ℝ) j m : ℝ) : ℂ) * Complex.I :=
    fun j m ↦ by
      calc φ j (b (Sum.inl m) : X.space)
          = ∑ k : Fin g,
              ((Y⁻¹ j k : ℝ) : ℂ) * (((R k m : ℝ) : ℂ) - ((Y k m : ℝ) : ℂ) * Complex.I) := by
              simp [φ, hℓ_u]
        _ = (∑ k : Fin g, ((Y⁻¹ j k : ℝ) : ℂ) * ((R k m : ℝ) : ℂ)) -
              (∑ k : Fin g, ((Y⁻¹ j k : ℝ) : ℂ) * ((Y k m : ℝ) : ℂ)) * Complex.I := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (((Y⁻¹ * R) j m : ℝ) : ℂ) - (((Y⁻¹ * Y) j m : ℝ) : ℂ) * Complex.I := by
              simp [Matrix.mul_apply]
        _ = _ := by rw [hYinvY]
  have hφ_im_v : ∀ j m : Fin g, (φ j (v m)).im = 0 := fun j m ↦ by simp [hφ_v]
  have hφ_im_u : ∀ j m : Fin g,
      (φ j (b (Sum.inl m) : X.space)).im = -((1 : Matrix (Fin g) (Fin g) ℝ) j m) :=
    fun j m ↦ by simp [hφ_u]
  have hψ_im_v : ∀ j m : Fin g,
      (ψ j (v m)).im = (1 : Matrix (Fin g) (Fin g) ℝ) j m := fun j m ↦ by
    have hval : ψ j (v m) = ∑ k : Fin g, τ j k * ((Y⁻¹ k m : ℝ) : ℂ) := by simp [ψ, hφ_v]
    have him : (ψ j (v m)).im = ∑ k : Fin g, Y j k * Y⁻¹ k m := by
      rw [hval, Complex.im_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [Y]
    rw [him, ← Matrix.mul_apply, hYYinv]
  have hψ_im_u : ∀ j m : Fin g, (ψ j (b (Sum.inl m) : X.space)).im = 0 := fun j m ↦ by
    have hval : ψ j (b (Sum.inl m) : X.space) =
        ∑ k : Fin g, τ j k * φ k (b (Sum.inl m) : X.space) := by simp [ψ]
    have him : (ψ j (b (Sum.inl m) : X.space)).im =
        ∑ k : Fin g, (R j k * -((1 : Matrix (Fin g) (Fin g) ℝ) k m) +
          Y j k * (Y⁻¹ * R) k m) := by
      rw [hval, Complex.im_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hφ_u k m]; simp [R, Y, Complex.mul_im]
    rw [him, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin g, R j k * -((1 : Matrix (Fin g) (Fin g) ℝ) k m) = -R j m := by
      calc ∑ k : Fin g, R j k * -((1 : Matrix (Fin g) (Fin g) ℝ) k m)
          = -(∑ k : Fin g, R j k * (1 : Matrix (Fin g) (Fin g) ℝ) k m) := by
              simp [mul_neg, Finset.sum_neg_distrib]
        _ = -((R * (1 : Matrix (Fin g) (Fin g) ℝ)) j m) := rfl
        _ = -R j m := by rw [Matrix.mul_one]
    have h2 : ∑ k : Fin g, Y j k * (Y⁻¹ * R) k m = R j m := by
      calc ∑ k : Fin g, Y j k * (Y⁻¹ * R) k m = (Y * (Y⁻¹ * R)) j m := rfl
        _ = ((Y * Y⁻¹) * R) j m := by rw [Matrix.mul_assoc]
        _ = R j m := by rw [hYYinv, Matrix.one_mul]
    linarith
  have hmem_dual_of_basis : ∀ ω : AntilinearDual X.space,
      (∀ t : Fin g ⊕ Fin g, ∃ n : ℤ, (ω (b t : X.space)).im = n) → ω ∈ dualLattice X := by
    intro ω hω x hx
    choose n hn using hω
    let c := b.repr ⟨x, hx⟩
    have hx_eq : x = ∑ t : Fin g ⊕ Fin g, c t • (b t : X.space) := by
      calc x = ((∑ t : Fin g ⊕ Fin g, c t • b t : X.lattice) : X.space) :=
              congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm
        _ = ∑ t : Fin g ⊕ Fin g, c t • (b t : X.space) := by simp
    refine ⟨∑ t : Fin g ⊕ Fin g, c t * n t, ?_⟩
    let α := antilinearImEquiv X.space ω
    change α x = _
    rw [hx_eq, map_sum]; push_cast
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, α.map_smul, smul_eq_mul]
    exact congrArg ((c t : ℝ) * ·) (hn t)
  have hφ_mem : ∀ j : Fin g, φ j ∈ dualLattice X := fun j ↦
    hmem_dual_of_basis (φ j) fun
      | Sum.inl m =>
          ⟨if j = m then -1 else 0, by rw [hφ_im_u j m, Matrix.one_apply]; split_ifs <;> simp⟩
      | Sum.inr m => ⟨0, by simp [hb_inr m, hφ_im_v j m]⟩
  have hψ_mem : ∀ j : Fin g, ψ j ∈ dualLattice X := fun j ↦
    hmem_dual_of_basis (ψ j) fun
      | Sum.inl m => ⟨0, by simp [hψ_im_u j m]⟩
      | Sum.inr m =>
          ⟨if j = m then 1 else 0,
            by rw [hb_inr m, hψ_im_v j m, Matrix.one_apply]; split_ifs <;> simp⟩
  let wDual : Fin g ⊕ Fin g → dualLattice X
    | Sum.inl j => ⟨ψ j, hψ_mem j⟩
    | Sum.inr j => ⟨φ j, hφ_mem j⟩
  have hext_im : ∀ ω₁ ω₂ : AntilinearDual X.space,
      (∀ t : Fin g ⊕ Fin g, (ω₁ (b t : X.space)).im = (ω₂ (b t : X.space)).im) → ω₁ = ω₂ := by
    intro ω₁ ω₂ hEq
    apply (antilinearImEquiv X.space).injective
    apply ContinuousLinearMap.coe_injective
    refine (b.ofZLatticeBasis ℝ X.lattice).ext fun t ↦ ?_
    simpa [b.ofZLatticeBasis_apply ℝ X.lattice t] using hEq t
  have hsmul_im : ∀ (n : ℤ) (ω : AntilinearDual X.space) (x : X.space),
      ((n • ω) x).im = (n : ℝ) * (ω x).im := fun n ω x ↦ by
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_apply, smul_eq_mul]; simp
  have hsum_im_v : ∀ (c : Fin g ⊕ Fin g → ℤ) (m : Fin g),
      (((∑ s : Fin g ⊕ Fin g, c s • wDual s : dualLattice X) : AntilinearDual X.space)
        (v m)).im = (c (Sum.inl m) : ℝ) := fun c m ↦ by
    have hcoe : ((∑ s : Fin g ⊕ Fin g, c s • wDual s : dualLattice X) : AntilinearDual X.space) =
        ∑ j : Fin g, c (Sum.inl j) • ψ j + ∑ j : Fin g, c (Sum.inr j) • φ j := by
      simp [wDual, Fintype.sum_sum_type]
    rw [hcoe]; simp only [add_apply, sum_apply, Complex.add_im, Complex.im_sum, hsmul_im,
      hφ_im_v, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single m]
    · simp [hψ_im_v]
    · intro j _ hjm; simp [hψ_im_v, Matrix.one_apply_ne hjm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hsum_im_u : ∀ (c : Fin g ⊕ Fin g → ℤ) (m : Fin g),
      (((∑ s : Fin g ⊕ Fin g, c s • wDual s : dualLattice X) : AntilinearDual X.space)
        (b (Sum.inl m) : X.space)).im = -(c (Sum.inr m) : ℝ) := fun c m ↦ by
    have hcoe : ((∑ s : Fin g ⊕ Fin g, c s • wDual s : dualLattice X) : AntilinearDual X.space) =
        ∑ j : Fin g, c (Sum.inl j) • ψ j + ∑ j : Fin g, c (Sum.inr j) • φ j := by
      simp [wDual, Fintype.sum_sum_type]
    rw [hcoe]; simp only [add_apply, sum_apply, Complex.add_im, Complex.im_sum, hsmul_im,
      hψ_im_u, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single m]
    · simp [hφ_im_u]
    · intro j _ hjm; simp [hφ_im_u, Matrix.one_apply_ne hjm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hli_w : LinearIndependent ℤ wDual := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    cases s with
    | inl m =>
      have hm := hsum_im_v c m; rw [hc] at hm
      simp only [Submodule.coe_zero, zero_apply, Complex.zero_im] at hm
      exact Int.cast_eq_zero.mp hm.symm
    | inr m =>
      have hm := hsum_im_u c m; rw [hc] at hm
      simp only [Submodule.coe_zero, zero_apply, Complex.zero_im, zero_eq_neg] at hm
      exact Int.cast_eq_zero.mp hm
  have hspan_w : Submodule.span ℤ (Set.range wDual) = ⊤ := eq_top_iff.mpr fun ⟨ω, hω⟩ _ ↦ by
    choose nv hnv using fun m ↦ hb_inr m ▸ hω (b (Sum.inr m) : X.space) (b (Sum.inr m)).property
    choose nu hnu using fun m ↦ hω (b (Sum.inl m) : X.space) (b (Sum.inl m)).property
    let c : Fin g ⊕ Fin g → ℤ := Sum.elim nv (fun m ↦ -nu m)
    have hEq : (⟨ω, hω⟩ : dualLattice X) = ∑ s : Fin g ⊕ Fin g, c s • wDual s :=
      Subtype.ext <| hext_im ω _ fun
        | Sum.inl m => by rw [hnu m, hsum_im_u c m]; simp [c]
        | Sum.inr m => by rw [hb_inr m, hnv m, hsum_im_v c m]; simp [c]
    rw [hEq]
    exact sum_mem fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  let bDual : Module.Basis (Fin g ⊕ Fin g) ℤ (dualLattice X) := Module.Basis.mk hli_w hspan_w.ge
  have h_inr : ∀ i : Fin g, ((bDual (Sum.inr i)).val : AntilinearDual X.space) = vDual i :=
    fun i ↦ by simp [bDual, wDual, vDual]
  have h_inl : ∀ j : Fin g,
      ((bDual (Sum.inl j)).val : AntilinearDual X.space) =
        ∑ k : Fin g, τ.transpose k j • vDual k := fun j ↦ by simp [bDual, wDual, vDual, ψ]
  exact ⟨vDual, bDual, h_inr, h_inl⟩

/-! ### 5. CM elliptic curve period-entry quadraticity and benchmark witnesses -/

/-- **Quadraticity of CM period entries**: an elliptic curve `E` with normalized `1 × 1` period
matrix `τ` has complex multiplication if and only if `[ℚ(τ 0 0) : ℚ] = 2`. -/
theorem hasComplexMultiplication_iff_degree_two {E : ComplexTorus.{u}}
    {τ : Matrix (Fin 1) (Fin 1) ℂ} (hτ : E.HasPeriodMatrix 1 τ) :
    E.HasComplexMultiplication ↔ Module.finrank ℚ ℚ⟮τ 0 0⟯ = 2 := by
  let τ₀ : ℂ := τ 0 0
  have hE : E.IsEllipticCurve := hτ.dim_eq
  have hτ₀_im : τ₀.im ≠ 0 := by
    have hpm : IsPeriodMatrix τ := HasPeriodMatrix.isPeriodMatrix hτ
    simpa [IsPeriodMatrix, τ₀] using hpm
  obtain ⟨v, b, hb_inr, hb_inl⟩ := hτ
  let v₀ : E.space := v 0
  have hv₀_ne : v₀ ≠ 0 := v.ne_zero 0
  have hb_inr0 : (b (Sum.inr 0) : E.space) = v₀ := hb_inr 0
  have hb_inl0 : (b (Sum.inl 0) : E.space) = τ₀ • v₀ := by simpa [τ₀, v₀] using hb_inl 0
  have hlat_expand : ∀ w : E.lattice,
      (w : E.space) =
        ((b.repr w (Sum.inl 0) : ℂ) * τ₀ + (b.repr w (Sum.inr 0) : ℂ)) • v₀ := fun w ↦ by
    have hw_eq : w = b.repr w (Sum.inl 0) • b (Sum.inl 0) +
        b.repr w (Sum.inr 0) • b (Sum.inr 0) := by
      conv_lhs => rw [← b.sum_repr w]
      rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    calc (w : E.space)
        = b.repr w (Sum.inl 0) • (b (Sum.inl 0) : E.space) +
            b.repr w (Sum.inr 0) • (b (Sum.inr 0) : E.space) := by
          conv_lhs => rw [hw_eq]
          rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
      _ = ((b.repr w (Sum.inl 0) : ℂ) * τ₀ + (b.repr w (Sum.inr 0) : ℂ)) • v₀ := by
          rw [hb_inl0, hb_inr0, ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ,
            smul_smul, add_smul]
  constructor
  · intro hCM
    have hex_non_id : ∃ f : E.End, ∀ d : ℤ, f ≠ d • Hom.id E := by
      by_contra! hall
      let zMap : ℤ →ₗ[ℤ] E.End :=
        { toFun d := d • Hom.id E, map_add' := add_zsmul _, map_smul' := mul_zsmul _ }
      have hsurj : LinearMap.range zMap = ⊤ := eq_top_iff.mpr fun f _ ↦ by
        obtain ⟨d, rfl⟩ := hall f; exact ⟨d, rfl⟩
      have hle : Module.finrank ℤ E.End ≤ 1 := by
        rw [← finrank_top, ← hsurj]; exact (LinearMap.finrank_range_le zMap).trans (by simp)
      exact absurd (hCM.2.symm.le.trans hle) (by decide)
    obtain ⟨f, hf_ne⟩ := hex_non_id
    let w_inr := f.integralRep (b (Sum.inr 0))
    let w_inl := f.integralRep (b (Sum.inl 0))
    let b₁ : ℤ := b.repr w_inr (Sum.inl 0)
    let d₁ : ℤ := b.repr w_inr (Sum.inr 0)
    let a₁ : ℤ := b.repr w_inl (Sum.inl 0)
    let c₁ : ℤ := b.repr w_inl (Sum.inr 0)
    have hfv₀ : f.analyticRep v₀ = ((b₁ : ℂ) * τ₀ + (d₁ : ℂ)) • v₀ := by
      conv_lhs => rw [← hb_inr0, ← coe_integralRep_apply]
      exact hlat_expand w_inr
    have hb₁_ne : b₁ ≠ 0 := fun hb0 ↦ hf_ne d₁ <| analyticRep_injective E E <|
      v.ext fun i ↦ by
        rw [Subsingleton.elim i 0]
        change f.analyticRep v₀ = (d₁ • Hom.id E).analyticRep v₀
        rw [hfv₀, hb0, map_zsmul, analyticRep_id, LinearMap.smul_apply, LinearMap.id_apply,
          ← Int.cast_smul_eq_zsmul ℂ]; simp
    have hfu₀ : f.analyticRep (τ₀ • v₀) = ((a₁ : ℂ) * τ₀ + (c₁ : ℂ)) • v₀ := by
      conv_lhs => rw [← hb_inl0, ← coe_integralRep_apply]
      exact hlat_expand w_inl
    have hquadC : (b₁ : ℂ) * τ₀ ^ 2 + ((d₁ - a₁ : ℤ) : ℂ) * τ₀ - (c₁ : ℂ) = 0 := by
      have heq_v : (τ₀ * ((b₁ : ℂ) * τ₀ + (d₁ : ℂ))) • v₀ = ((a₁ : ℂ) * τ₀ + (c₁ : ℂ)) • v₀ := by
        rw [← smul_smul, ← hfv₀, ← f.analyticRep.map_smul, hfu₀]
      have heq := smul_left_injective ℂ hv₀_ne heq_v
      push_cast; linear_combination heq
    let q₁ : ℚ := ((d₁ - a₁ : ℤ) : ℚ) / (b₁ : ℚ)
    let q₀ : ℚ := -(c₁ : ℚ) / (b₁ : ℚ)
    let p : Polynomial ℚ := Polynomial.X ^ 2 + (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀)
    have hp_monic : p.Monic := Polynomial.monic_X_pow_add (by compute_degree!)
    have hp_deg : p.natDegree = 2 := by
      rw [show p = Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀ from
        (add_assoc _ _ _).symm]; compute_degree!
    have hb₁C_ne : (b₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb₁_ne
    have hp_aeval : Polynomial.aeval τ₀ p = 0 := by
      simp only [p, q₁, q₀, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        eq_ratCast, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast]
      apply mul_left_cancel₀ hb₁C_ne; rw [mul_zero]
      exact (by field_simp [hb₁C_ne]; ring :
        (b₁ : ℂ) * (τ₀ ^ 2 + (((d₁ - a₁ : ℤ) : ℂ) / (b₁ : ℂ) * τ₀ + -(c₁ : ℂ) / (b₁ : ℂ))) =
          (b₁ : ℂ) * τ₀ ^ 2 + ((d₁ - a₁ : ℤ) : ℂ) * τ₀ - (c₁ : ℂ)).trans hquadC
    have hInt : IsIntegral ℚ τ₀ := ⟨p, hp_monic, hp_aeval⟩
    have hdeg_le : (minpoly ℚ τ₀).natDegree ≤ 2 :=
      hp_deg ▸ Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ τ₀ hp_aeval) hp_monic.ne_zero
    have hdeg_pos : 0 < (minpoly ℚ τ₀).natDegree := minpoly.natDegree_pos hInt
    have hdeg_ne_one : (minpoly ℚ τ₀).natDegree ≠ 1 := fun h1 ↦ by
      have hm_eq := Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
      have hm_lead : (minpoly ℚ τ₀).coeff 1 = 1 := by rw [← h1]; exact minpoly.monic hInt
      have haev := minpoly.aeval ℚ τ₀
      rw [hm_eq, hm_lead] at haev
      simp only [map_add, Polynomial.aeval_C, Polynomial.aeval_X, map_one, one_mul, eq_ratCast]
        at haev
      have him0 : (τ₀ + (((minpoly ℚ τ₀).coeff 0 : ℚ) : ℂ)).im = 0 := by rw [haev]; simp
      simp [hτ₀_im] at him0
    rw [IntermediateField.adjoin.finrank hInt]; omega
  · intro hdeg
    have hdeg' : Module.finrank ℚ ℚ⟮τ₀⟯ = 2 := hdeg
    have : FiniteDimensional ℚ ℚ⟮τ₀⟯ :=
      FiniteDimensional.of_finrank_pos (by rw [hdeg']; decide)
    have : Algebra.IsIntegral ℚ ℚ⟮τ₀⟯ := Algebra.IsIntegral.of_finite ℚ ℚ⟮τ₀⟯
    have hInt : IsIntegral ℚ τ₀ := by
      simpa using
        (Algebra.IsIntegral.isIntegral (IntermediateField.AdjoinSimple.gen ℚ τ₀)).map ℚ⟮τ₀⟯.val
    have hmin_deg : (minpoly ℚ τ₀).natDegree = 2 := by
      rw [← IntermediateField.adjoin.finrank hInt]; exact hdeg'
    have hmin_monic : (minpoly ℚ τ₀).Monic := minpoly.monic hInt
    let p₁ : ℚ := (minpoly ℚ τ₀).coeff 1
    let p₀ : ℚ := (minpoly ℚ τ₀).coeff 0
    have hmin_eq : minpoly ℚ τ₀ =
        Polynomial.C p₀ + Polynomial.C p₁ * Polynomial.X + Polynomial.X ^ 2 := by
      have hsum := Polynomial.as_sum_range' (minpoly ℚ τ₀) 3 (by omega)
      have hc2 : (minpoly ℚ τ₀).coeff 2 = 1 := by rw [← hmin_deg]; exact hmin_monic
      rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hc2,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      simp [p₀, p₁]
    have haev := minpoly.aeval ℚ τ₀
    rw [hmin_eq] at haev
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
      at haev
    let m : ℕ := p₁.den * p₀.den
    have hm_pos : 0 < m := Nat.mul_pos p₁.den_pos p₀.den_pos
    let a : ℤ := -(p₁.num * (p₀.den : ℤ))
    let c : ℤ := -(p₀.num * (p₁.den : ℤ))
    have hmul_τ₀ : ((m : ℂ) * τ₀) * τ₀ = (a : ℂ) * τ₀ + (c : ℂ) := by
      have hsq : τ₀ ^ 2 = -(p₁ : ℂ) * τ₀ - (p₀ : ℂ) := by linear_combination haev
      have hd1 : (p₁.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p₁.den_pos.ne'
      have hd0 : (p₀.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p₀.den_pos.ne'
      have hp1C : (p₁ : ℂ) = (p₁.num : ℂ) / (p₁.den : ℂ) := by
        exact_mod_cast (Rat.num_div_den p₁).symm
      have hp0C : (p₀ : ℂ) = (p₀.num : ℂ) / (p₀.den : ℂ) := by
        exact_mod_cast (Rat.num_div_den p₀).symm
      calc ((m : ℂ) * τ₀) * τ₀ = (m : ℂ) * τ₀ ^ 2 := by ring
        _ = ((p₁.den : ℂ) * (p₀.den : ℂ)) * (-(p₁ : ℂ) * τ₀ - (p₀ : ℂ)) := by simp [m, hsq]
        _ = (a : ℂ) * τ₀ + (c : ℂ) := by
              rw [hp1C, hp0C]; push_cast [a, c]; field_simp [hd1, hd0]; ring
    let A : E.space →ₗ[ℂ] E.space := ((m : ℂ) * τ₀) • LinearMap.id
    have hA_lat : ∀ x ∈ E.lattice, A x ∈ E.lattice := fun x hx ↦ by
      have hx' : x = ((b.repr ⟨x, hx⟩ (Sum.inl 0) : ℂ) * τ₀ +
          (b.repr ⟨x, hx⟩ (Sum.inr 0) : ℂ)) • v₀ := hlat_expand ⟨x, hx⟩
      let r₁ := b.repr ⟨x, hx⟩ (Sum.inl 0)
      let r₂ := b.repr ⟨x, hx⟩ (Sum.inr 0)
      have hexp : A x = (r₁ * a + r₂ * (m : ℤ)) • (b (Sum.inl 0) : E.space) +
          (r₁ * c) • (b (Sum.inr 0) : E.space) := by
        rw [hx', hb_inl0, hb_inr0]
        dsimp only [A]
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
          ← Int.cast_smul_eq_zsmul ℂ, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← add_smul]
        congr 1; push_cast
        calc ((m : ℂ) * τ₀) * ((r₁ : ℂ) * τ₀ + (r₂ : ℂ))
            = (r₁ : ℂ) * (((m : ℂ) * τ₀) * τ₀) + (r₂ : ℂ) * (m : ℂ) * τ₀ := by ring
          _ = ((r₁ : ℂ) * (a : ℂ) + (r₂ : ℂ) * (m : ℂ)) * τ₀ + (r₁ : ℂ) * (c : ℂ) := by
                rw [hmul_τ₀]; ring
      rw [hexp]
      exact add_mem (Submodule.smul_mem _ _ (b (Sum.inl 0)).property)
        (Submodule.smul_mem _ _ (b (Sum.inr 0)).property)
    let f : E.End := Hom.ofAnalytic A hA_lat
    refine ⟨hE, le_antisymm hE.finrank_end_le_two ?_⟩
    let φ : (Fin 2 → ℤ) →ₗ[ℤ] E.End :=
      { toFun k := k 0 • f + k 1 • Hom.id E
        map_add' k₁ k₂ := by simp [add_smul]; abel
        map_smul' n k := by simp [mul_smul, smul_add] }
    have hinj : Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro k hk
      have h0 : (φ k).analyticRep v₀ = 0 := by rw [hk]; simp
      have hf_rep : f.analyticRep = A := analyticRep_ofAnalytic A hA_lat
      have hval : (((k 0 : ℂ) * (m : ℂ) * τ₀ + (k 1 : ℂ)) : ℂ) • v₀ = 0 := by
        change (k 0 • f + k 1 • Hom.id E).analyticRep v₀ = 0 at h0
        rw [map_add, map_zsmul, map_zsmul, hf_rep, analyticRep_id] at h0
        simpa [A, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, add_smul, mul_assoc] using h0
      have hscal : (k 0 : ℂ) * (m : ℂ) * τ₀ + (k 1 : ℂ) = 0 := by
        simpa using smul_left_injective ℂ hv₀_ne (hval.trans (zero_smul ℂ v₀).symm)
      have him0 : (k 0 : ℝ) * (m : ℝ) * τ₀.im = 0 := by simpa using congrArg Complex.im hscal
      have hmR_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hk0 : k 0 = 0 := Int.cast_eq_zero.mp <|
        (mul_eq_zero.mp (mul_eq_zero.mp him0 |>.resolve_right hτ₀_im)).resolve_right hmR_ne
      have hk1 : k 1 = 0 := by
        rw [hk0] at hscal
        exact Int.cast_eq_zero.mp (by simpa using hscal : ((k 1 : ℤ) : ℂ) = 0)
      ext i; fin_cases i <;> assumption
    simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- **Positive CM witness on `ofPeriodMatrix`**: the `1 × 1` period-matrix elliptic curve with
entry `i` has complex multiplication. -/
theorem hasComplexMultiplication_ofPeriodMatrix_I :
    (ofPeriodMatrix (Matrix.of fun _ _ : Fin 1 ↦ Complex.I)
      ((isPeriodMatrix_fin_one_iff Complex.I).mpr (by simp))).HasComplexMultiplication :=
  (ofPeriodMatrixOneIsoOfUpperHalfPlane Complex.I
    (by simp)).areIsogenous.hasComplexMultiplication_iff.mpr
      hasComplexMultiplication_ofUpperHalfPlane_I

/-- **Negative non-CM witness on `ofPeriodMatrix`**: the `1 × 1` period-matrix elliptic curve with
entry `2^(1/3) i` does not have complex multiplication. -/
theorem not_hasComplexMultiplication_ofPeriodMatrix_cbrt_two_mul_I :
    have hτ : ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I).im ≠ 0 := by simp
    ¬ (ofPeriodMatrix (Matrix.of fun _ _ : Fin 1 ↦ (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I)
        ((isPeriodMatrix_fin_one_iff _).mpr hτ)).HasComplexMultiplication := by
  intro hτ
  rw [(ofPeriodMatrixOneIsoOfUpperHalfPlane _ hτ).areIsogenous.hasComplexMultiplication_iff]
  exact not_hasComplexMultiplication_ofUpperHalfPlane_cbrt_two_mul_I

end ComplexTorus

end PaperLib.AlgebraicGeometry
