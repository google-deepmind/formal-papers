/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import PaperLib.Analysis.NormaloidOperator.StrongDirectIntegral
public import PaperLib.Analysis.Toeplitz.GammaCirculant
public import TauCeti.Analysis.Fourier.Hardy.Toeplitz
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Vector-Valued Hardy Spaces, Operator-Valued Toeplitz Operators, and Block Diagonalization

This module develops vector-valued Hardy spaces `H²(𝕋; E)`, operator-valued Toeplitz operators
for strongly measurable essentially bounded operator fields, matrix-symbol block Toeplitz
operators, and simultaneous unitary DFT diagonalization of row-circulant block Toeplitz operators
under `namespace PaperLib.BlockToeplitz`:

1. **Vector-valued Hardy space `H²(E)`**:
   - `PaperLib.BlockToeplitz.vecHardySubmodule` and `PaperLib.BlockToeplitz.VecHardySpace`:
     the closed Hardy subspace of `L²(UnitAddCircle, E)` consisting of functions with vanishing
     negative Fourier coefficients, identified unitarily with `TauCeti.HardySpace` for `E = ℂ`
     (`PaperLib.BlockToeplitz.vecHardyComplexEquiv`), and stable under postcomposition by
     continuous linear maps (`PaperLib.BlockToeplitz.compLpL_mem_vecHardySubmodule`).
2. **Operator-valued Toeplitz operators**:
   - `PaperLib.BlockToeplitz.vecToeplitz`: compression of a strongly measurable essentially
     bounded operator field `Φ : UnitAddCircle → E →L[ℂ] E` (`strongDecomposableOp`) to
     `VecHardySpace E`, with linearity, adjoint, essential-supremum norm bound, and constant-symbol
     formulas.
3. **Matrix-symbol block Toeplitz operators and unitary diagonalization**:
   - `PaperLib.BlockToeplitz.matrixOpField` and `PaperLib.BlockToeplitz.blockToeplitz`:
     matrix-symbol block Toeplitz operators on `VecHardySpace (EuclideanSpace ℂ (Fin n))`,
     canonical unitary identifications `PaperLib.BlockToeplitz.vecHardyFinEquiv` and
     `PaperLib.BlockToeplitz.vecHardyFinTwoEquiv`, diagonal and `2 × 2` block formulas, and
     unitary DFT diagonalization of row-circulant block Toeplitz operators
     (`PaperLib.BlockToeplitz.unitaryConj_blockToeplitz_rowCirculant`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.BlockToeplitz.vecHardySubmodule`: the Hardy submodule `H²(E)` of
  `L²(UnitAddCircle, E)` with vanishing negative Fourier coefficients.
* `PaperLib.BlockToeplitz.VecHardySpace`: the vector-valued boundary Hardy Hilbert space `H²(E)`.
* `PaperLib.BlockToeplitz.vecHardyComplexEquiv`: canonical unitary equivalence identifying
  `VecHardySpace ℂ` with `TauCeti.HardySpace`.
* `PaperLib.BlockToeplitz.vecToeplitz`: operator-valued Toeplitz operator on `VecHardySpace E`.
* `PaperLib.BlockToeplitz.matrixOpField`: strongly measurable operator field induced by a matrix
  of `L∞` scalar symbols.
* `PaperLib.BlockToeplitz.blockToeplitz`: block Toeplitz operator on
  `VecHardySpace (EuclideanSpace ℂ (Fin n))`.
* `PaperLib.BlockToeplitz.vecHardyFinEquiv`: canonical unitary equivalence between
  `VecHardySpace (EuclideanSpace ℂ (Fin n))` and `lp (fun _ : Fin n ↦ HardySpace) 2`.
* `PaperLib.BlockToeplitz.vecHardyFinTwoEquiv`: canonical unitary equivalence between
  `VecHardySpace (EuclideanSpace ℂ (Fin 2))` and `WithLp 2 (HardySpace × HardySpace)`.
* `PaperLib.BlockToeplitz.vecHardyUnitaryOfMatrix`: unitary operator on
  `VecHardySpace (EuclideanSpace ℂ (Fin n))` induced pointwise by a unitary matrix.
* `PaperLib.BlockToeplitz.circulantSymbolEigenvalues`: `k`-th eigenvalue symbol of a
  row-circulant `n × n` `L∞` symbol matrix.

## Main results

* `PaperLib.BlockToeplitz.isClosed_vecHardySubmodule`: closedness of `vecHardySubmodule E`.
* `PaperLib.BlockToeplitz.compLpL_mem_vecHardySubmodule`: preservation of vector Hardy membership
  under postcomposition by continuous linear maps.
* `PaperLib.BlockToeplitz.adjoint_vecToeplitz`, `PaperLib.BlockToeplitz.norm_vecToeplitz_le`,
  `PaperLib.BlockToeplitz.coe_vecToeplitz_const_apply`: adjoint, operator-norm bound, and
  constant-symbol action of `vecToeplitz`.
* `PaperLib.BlockToeplitz.isStronglyMeasurableOpField_matrixOpField`,
  `PaperLib.BlockToeplitz.adjoint_blockToeplitz`, `PaperLib.BlockToeplitz.blockToeplitz_const`:
  strong measurability, adjoint, and constant-symbol formula for `blockToeplitz`.
* `PaperLib.BlockToeplitz.vecHardyFinEquiv_blockToeplitz_apply`,
  `PaperLib.BlockToeplitz.unitaryConj_blockToeplitz_diagonal`,
  `PaperLib.BlockToeplitz.unitaryConj_blockToeplitz_finTwo`: coordinate, diagonal, and `2 × 2`
  block-operator formulas for `blockToeplitz`.
* `PaperLib.BlockToeplitz.unitaryConj_blockToeplitz_rowCirculant`: simultaneous unitary DFT
  diagonalization of row-circulant block Toeplitz operators.

## References

* A. Brown and P. R. Halmos, *Algebraic Properties of Toeplitz Operators*, J. Reine Angew. Math.
  213 (1964), 89–102, doi:10.1515/crll.1964.213.89.
* R. M. Gray, *Toeplitz and Circulant Matrices: A Review*, Now Publishers, 2005,
  doi:10.1561/9781933019680.
* A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, Springer, 2006,
  doi:10.1007/3-540-32436-4.
* B. Sz.-Nagy, C. Foias, H. Bercovici, and L. Kérchy, *Harmonic Analysis of Operators on Hilbert
  Space*, Springer, 2010, doi:10.1007/978-1-4419-6094-8.
* K. Monkman, J. Sirker, *Hidden zero modes and topology of multiband non-Hermitian systems*,
  arXiv:2405.09728 (2024) (source licensed under CC BY 4.0).

## Tags

vector Hardy space, operator-valued Toeplitz operator, block Toeplitz operator, circulant block
matrix, discrete Fourier transform, unitary diagonalization
-/

public section

open MeasureTheory Submodule TauCeti
open _root_ (Matrix)
open scoped BigOperators ENNReal InnerProductSpace Matrix

namespace PaperLib.BlockToeplitz

noncomputable section

/-! ### Vector-valued Hardy spaces on the unit circle -/

section VecHardySpace

private def vecHardyFourierCoeffCLM (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℤ) :
    Lp E 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun f := AddCircle.fourierCoeff (f : UnitAddCircle → E) n
      map_add' f g := by
        rw [AddCircle.fourierCoeff_congr_ae (Lp.coeFn_add f g)]
        exact congrFun (AddCircle.fourierCoeff_add ((Lp.memLp f).integrable one_le_two)
          ((Lp.memLp g).integrable one_le_two)) n
      map_smul' c f := by
        rw [AddCircle.fourierCoeff_congr_ae (Lp.coeFn_smul c f), RingHom.id_apply]
        exact AddCircle.fourierCoeff_const_smul (f : UnitAddCircle → E) c n }
    1 fun f ↦ by
      rw [one_mul]; dsimp only [AddCircle.fourierCoeff]
      calc ‖∫ t : UnitAddCircle, AddCircle.fourier (-n) t • f t ∂AddCircle.haarAddCircle‖
          ≤ ∫ t : UnitAddCircle, ‖AddCircle.fourier (-n) t • f t‖ ∂AddCircle.haarAddCircle :=
            norm_integral_le_integral_norm _
        _ = ∫ t : UnitAddCircle, ‖f t‖ ∂AddCircle.haarAddCircle :=
            integral_congr_ae (.of_forall fun t ↦ by
              dsimp only; rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul])
        _ ≤ _ := Lp.integral_norm_le_mul_norm f
        _ = ‖f‖ := by simp

private theorem vecHardyFourierCoeffCLM_apply (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (n : ℤ)
    (f : Lp E 2 (AddCircle.haarAddCircle (T := 1))) :
    vecHardyFourierCoeffCLM E n f = AddCircle.fourierCoeff (f : UnitAddCircle → E) n := rfl

/-- The vector-valued Hardy subspace `H²(E)` of `L²(UnitAddCircle, E)`, consisting of functions
whose negative Fourier coefficients vanish. -/
@[expose] def vecHardySubmodule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Submodule ℂ (Lp E 2 (AddCircle.haarAddCircle (T := 1))) where
  carrier := {f : Lp E 2 (AddCircle.haarAddCircle (T := 1)) |
    ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f : UnitAddCircle → E) n = 0}
  zero_mem' n _ := by rw [← vecHardyFourierCoeffCLM_apply, map_zero]
  add_mem' {f g} hf hg n hn := by
    rw [← vecHardyFourierCoeffCLM_apply, map_add, vecHardyFourierCoeffCLM_apply,
      vecHardyFourierCoeffCLM_apply, hf n hn, hg n hn, add_zero]
  smul_mem' c {f} hf n hn := by
    rw [← vecHardyFourierCoeffCLM_apply, map_smul, vecHardyFourierCoeffCLM_apply, hf n hn,
      smul_zero]

/-- The vector-valued boundary Hardy Hilbert space `H²(E)`. -/
abbrev VecHardySpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  ↥(vecHardySubmodule E)

/-- Definitional characterization of the carrier of `PaperLib.BlockToeplitz.vecHardySubmodule`. -/
theorem vecHardySubmodule_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    (vecHardySubmodule E : Set (Lp E 2 (AddCircle.haarAddCircle (T := 1)))) =
      {f : Lp E 2 (AddCircle.haarAddCircle (T := 1)) |
        ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f : UnitAddCircle → E) n = 0} := rfl

/-- Membership characterization for `PaperLib.BlockToeplitz.vecHardySubmodule`. -/
@[grind =]
theorem mem_vecHardySubmodule_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : Lp E 2 (AddCircle.haarAddCircle (T := 1))) :
    f ∈ vecHardySubmodule E ↔
        ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f : UnitAddCircle → E) n = 0 :=
  Iff.rfl

/-- The vector-valued Hardy subspace `H²(E)` is closed in `L²(UnitAddCircle, E)`. -/
theorem isClosed_vecHardySubmodule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    IsClosed (vecHardySubmodule E : Set (Lp E 2 (AddCircle.haarAddCircle (T := 1)))) := by
  have hset : (vecHardySubmodule E : Set (Lp E 2 (AddCircle.haarAddCircle (T := 1)))) =
      ⋂ n : ℤ, ⋂ (_ : n < 0), (vecHardyFourierCoeffCLM E n) ⁻¹' {0} := by
    ext f; simp [mem_vecHardySubmodule_iff, vecHardyFourierCoeffCLM_apply]
  rw [hset]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (vecHardyFourierCoeffCLM E n).continuous

/-- The vector-valued Hardy space `VecHardySpace E` is a complete Hilbert space. -/
instance instCompleteSpaceVecHardySpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : CompleteSpace (VecHardySpace E) :=
  (isClosed_vecHardySubmodule E).completeSpace_coe

/-- For `E = ℂ`, `PaperLib.BlockToeplitz.vecHardySubmodule ℂ` coincides with
`TauCeti.hardySubmodule`. -/
theorem vecHardySubmodule_complex_eq : vecHardySubmodule ℂ = hardySubmodule := by
  ext f; rw [mem_vecHardySubmodule_iff, mem_hardySubmodule_iff]

/-- Canonical unitary equivalence identifying `VecHardySpace ℂ` with `TauCeti.HardySpace`. -/
@[expose] def vecHardyComplexEquiv : VecHardySpace ℂ ≃ₗᵢ[ℂ] HardySpace where
  toFun f := ⟨f.val, vecHardySubmodule_complex_eq ▸ f.property⟩
  invFun f := ⟨f.val, vecHardySubmodule_complex_eq.symm ▸ f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- Coercion of `PaperLib.BlockToeplitz.vecHardyComplexEquiv f` to `L²(UnitAddCircle, ℂ)`. -/
@[grind =]
theorem coe_vecHardyComplexEquiv (f : VecHardySpace ℂ) :
    (vecHardyComplexEquiv f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := rfl

/-- Coercion of `PaperLib.BlockToeplitz.vecHardyComplexEquiv.symm f` to `L²(UnitAddCircle, ℂ)`. -/
@[grind =]
theorem coe_vecHardyComplexEquiv_symm (f : HardySpace) :
    (vecHardyComplexEquiv.symm f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := rfl

/-- Postcomposition by a continuous linear map preserves vector-valued Hardy membership. -/
theorem compLpL_mem_vecHardySubmodule {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : Lp E 2 (AddCircle.haarAddCircle (T := 1))}
    (hf : f ∈ vecHardySubmodule E) :
    L.compLpL 2 (AddCircle.haarAddCircle (T := 1)) f ∈ vecHardySubmodule F := by
  rw [mem_vecHardySubmodule_iff] at hf ⊢
  intro n hn
  rw [AddCircle.fourierCoeff_congr_ae (L.coeFn_compLpL f),
    L.fourierCoeff_comp ((Lp.memLp f).integrable one_le_two), hf n hn, map_zero]

private lemma adjoint_compLpL {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (L : E →L[ℂ] F) :
    (L.compLpL 2 (AddCircle.haarAddCircle (T := 1))).adjoint =
      L.adjoint.compLpL 2 (AddCircle.haarAddCircle (T := 1)) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [L.adjoint.coeFn_compLpL f, L.coeFn_compLpL g] with t hf hg
  rw [hf, hg, ContinuousLinearMap.adjoint_inner_left]

private lemma commute_starProjection_compLpL {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (L : E →L[ℂ] E) :
    Commute (vecHardySubmodule E).starProjection
      (L.compLpL 2 (AddCircle.haarAddCircle (T := 1))) := by
  refine Submodule.isReducing_coe_iff_commute_starProjection.mp ?_
  rw [Submodule.isReducing_iff]
  refine ⟨(Module.End.mem_invtSubmodule _).mpr fun _ hf ↦ compLpL_mem_vecHardySubmodule L hf,
    (Module.End.mem_invtSubmodule _).mpr fun g hg x hx ↦ ?_⟩
  change ⟪x, L.compLpL 2 (AddCircle.haarAddCircle (T := 1)) g⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_compLpL]
  exact (Submodule.mem_orthogonal _ _).mp hg _ (compLpL_mem_vecHardySubmodule L.adjoint hx)

end VecHardySpace

/-! ### Operator-valued Toeplitz operators on `VecHardySpace E` -/

section VecToeplitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Operator-valued Toeplitz operator `T_Φ` on `VecHardySpace E`, compressing `strongDecomposableOp`
of a strongly measurable essentially bounded field `Φ : UnitAddCircle → E →L[ℂ] E` to `H²(E)`. -/
@[expose] def vecToeplitz (Φ : UnitAddCircle → E →L[ℂ] E)
    (hΦ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Φ) :
    VecHardySpace E →L[ℂ] VecHardySpace E :=
  (vecHardySubmodule E).orthogonalProjectionOnto ∘L
    ContinuousLinearMap.strongDecomposableOp (AddCircle.haarAddCircle (T := 1)) Φ hΦ ∘L
    (vecHardySubmodule E).subtypeL

/-- Definitional decomposition of `PaperLib.BlockToeplitz.vecToeplitz`. -/
theorem vecToeplitz_def (Φ : UnitAddCircle → E →L[ℂ] E)
    (hΦ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Φ) :
    vecToeplitz Φ hΦ = (vecHardySubmodule E).orthogonalProjectionOnto ∘L
      ContinuousLinearMap.strongDecomposableOp (AddCircle.haarAddCircle (T := 1)) Φ hΦ ∘L
      (vecHardySubmodule E).subtypeL := rfl

/-- Pointwise action of `PaperLib.BlockToeplitz.vecToeplitz` via orthogonal projection. -/
@[grind =]
theorem vecToeplitz_apply (Φ : UnitAddCircle → E →L[ℂ] E)
    (hΦ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Φ)
    (f : VecHardySpace E) :
    vecToeplitz Φ hΦ f = (vecHardySubmodule E).orthogonalProjectionOnto
      (ContinuousLinearMap.strongDecomposableOp (AddCircle.haarAddCircle (T :=
          1)) Φ hΦ f.val) := rfl

/-- Coercion of `vecToeplitz Φ hΦ f` to `L²(UnitAddCircle, E)` via `starProjection`. -/
theorem coe_vecToeplitz_apply (Φ : UnitAddCircle → E →L[ℂ] E)
    (hΦ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Φ)
    (f : VecHardySpace E) :
    (vecToeplitz Φ hΦ f : Lp E 2 (AddCircle.haarAddCircle (T := 1))) =
      (vecHardySubmodule E).starProjection
        (ContinuousLinearMap.strongDecomposableOp (AddCircle.haarAddCircle (T := 1)) Φ hΦ f.val) :=
  rfl

/-- Inner product formula for `PaperLib.BlockToeplitz.vecToeplitz`. -/
theorem inner_vecToeplitz_apply (Φ : UnitAddCircle → E →L[ℂ] E)
    (hΦ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Φ)
    (f g : VecHardySpace E) :
    ⟪f, vecToeplitz Φ hΦ g⟫_ℂ = ⟪(f : Lp E 2 (AddCircle.haarAddCircle (T := 1))),
      ContinuousLinearMap.strongDecomposableOp (AddCircle.haarAddCircle (T :=
          1)) Φ hΦ g.val⟫_ℂ := by
  rw [vecToeplitz_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- Almost-everywhere equal operator fields define the same `vecToeplitz` operator. -/
theorem vecToeplitz_congr_ae {Φ Ψ : UnitAddCircle → E →L[ℂ] E}
    (hΦ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Φ)
    (hΨ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Ψ)
    (h : Φ =ᵐ[AddCircle.haarAddCircle (T := 1)] Ψ) :
    vecToeplitz Φ hΦ = vecToeplitz Ψ hΨ := by
  rw [vecToeplitz_def, vecToeplitz_def, ContinuousLinearMap.strongDecomposableOp_congr_ae hΦ hΨ h]

/-- The Toeplitz operator of the zero operator field is zero. -/
@[simp]
theorem vecToeplitz_zero :
    vecToeplitz (0 : UnitAddCircle → E →L[ℂ] E)
      ContinuousLinearMap.isStronglyMeasurableOpField_zero = 0 := by simp [vecToeplitz_def]

/-- The Toeplitz operator of the constant identity operator field is the identity. -/
@[simp]
theorem vecToeplitz_one :
    vecToeplitz (fun _ : UnitAddCircle ↦ (1 : E →L[ℂ] E))
      ContinuousLinearMap.isStronglyMeasurableOpField_one = 1 := by
  ext f : 1; apply Subtype.ext
  rw [coe_vecToeplitz_apply, ContinuousLinearMap.strongDecomposableOp_one,
    one_apply_eq_self, one_apply_eq_self, Submodule.starProjection_eq_self_iff.mpr f.property]

/-- Additivity of `PaperLib.BlockToeplitz.vecToeplitz` in the operator-field symbol. -/
theorem vecToeplitz_add {Φ Ψ : UnitAddCircle → E →L[ℂ] E}
    (hΦ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Φ)
    (hΨ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Ψ) :
    vecToeplitz (fun t ↦ Φ t + Ψ t) (hΦ.add hΨ) = vecToeplitz Φ hΦ + vecToeplitz Ψ hΨ := by
  rw [vecToeplitz_def, vecToeplitz_def, vecToeplitz_def,
    ← ContinuousLinearMap.strongDecomposableOp_add hΦ hΨ]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- Subtractivity of `PaperLib.BlockToeplitz.vecToeplitz` in the operator-field symbol. -/
theorem vecToeplitz_sub {Φ Ψ : UnitAddCircle → E →L[ℂ] E}
    (hΦ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Φ)
    (hΨ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Ψ) :
    vecToeplitz (fun t ↦ Φ t - Ψ t) (hΦ.sub hΨ) = vecToeplitz Φ hΦ - vecToeplitz Ψ hΨ := by
  rw [vecToeplitz_def, vecToeplitz_def, vecToeplitz_def,
    ← ContinuousLinearMap.strongDecomposableOp_sub hΦ hΨ]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

/-- Scalar homogeneity of `PaperLib.BlockToeplitz.vecToeplitz` in the operator-field symbol. -/
theorem vecToeplitz_smul (c : ℂ) {Φ : UnitAddCircle → E →L[ℂ] E}
    (hΦ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Φ) :
    vecToeplitz (fun t ↦ c • Φ t) (hΦ.smul c) = c • vecToeplitz Φ hΦ := by
  rw [vecToeplitz_def, vecToeplitz_def, ← ContinuousLinearMap.strongDecomposableOp_smul c hΦ]
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

/-- Adjoint of `PaperLib.BlockToeplitz.vecToeplitz` on a separable Hilbert space `E`. -/
@[simp]
theorem adjoint_vecToeplitz [TopologicalSpace.SeparableSpace E] (Φ : UnitAddCircle → E →L[ℂ] E)
    (hΦ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Φ) :
    (vecToeplitz Φ hΦ).adjoint = vecToeplitz (fun t ↦ (Φ t).adjoint) hΦ.adjoint := by
  rw [vecToeplitz_def, vecToeplitz_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.adjoint_strongDecomposableOp,
    ContinuousLinearMap.comp_assoc]

/-- Norm bound for `PaperLib.BlockToeplitz.vecToeplitz` by the `L∞` essential supremum of fiber
operator norms. -/
theorem norm_vecToeplitz_le [TopologicalSpace.SeparableSpace E] (Φ : UnitAddCircle → E →L[ℂ] E)
    (hΦ : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) Φ) :
    ‖vecToeplitz Φ hΦ‖ ≤
      (eLpNorm (fun t ↦ ‖Φ t‖) ⊤ (AddCircle.haarAddCircle (T := 1))).toReal := by
  rw [vecToeplitz_def]
  calc ‖(vecHardySubmodule E).orthogonalProjectionOnto ∘L
          ContinuousLinearMap.strongDecomposableOp (AddCircle.haarAddCircle (T := 1)) Φ hΦ ∘L
          (vecHardySubmodule E).subtypeL‖
      ≤ ‖(vecHardySubmodule E).orthogonalProjectionOnto‖ *
          (‖ContinuousLinearMap.strongDecomposableOp (AddCircle.haarAddCircle (T := 1)) Φ hΦ‖ *
            ‖(vecHardySubmodule E).subtypeL‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * ((eLpNorm (fun t ↦ ‖Φ t‖) ⊤ (AddCircle.haarAddCircle (T := 1))).toReal * 1) := by
        gcongr
        · exact (vecHardySubmodule E).orthogonalProjectionOnto_norm_le
        · exact ContinuousLinearMap.norm_strongDecomposableOp_le Φ hΦ
        · exact Submodule.norm_subtypeL_le _
    _ = (eLpNorm (fun t ↦ ‖Φ t‖) ⊤ (AddCircle.haarAddCircle (T := 1))).toReal := by ring

/-- Constant-symbol `PaperLib.BlockToeplitz.vecToeplitz` acts on `H²(E)` as `T.compLpL 2`. -/
theorem coe_vecToeplitz_const_apply (T : E →L[ℂ] E)
    (hT : ContinuousLinearMap.IsStronglyMeasurableOpField
      (AddCircle.haarAddCircle (T := 1)) (fun _ ↦ T))
    (f : VecHardySpace E) :
    (vecToeplitz (fun _ ↦ T) hT f : Lp E 2 (AddCircle.haarAddCircle (T := 1))) =
      T.compLpL 2 (AddCircle.haarAddCircle (T := 1)) f.val := by
  have hde : ContinuousLinearMap.strongDecomposableOp (AddCircle.haarAddCircle (T := 1))
      (fun _ ↦ T) hT f.val = T.compLpL 2 (AddCircle.haarAddCircle (T := 1)) f.val := by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.strongDecomposableOp_apply_ae (fun _ ↦ T) hT f.val,
      T.coeFn_compLpL f.val] with t h1 h2; rw [h1, h2]
  rw [coe_vecToeplitz_apply, hde]
  exact Submodule.starProjection_eq_self_iff.mpr (compLpL_mem_vecHardySubmodule T f.property)

end VecToeplitz

/-! ### Matrix-symbol operator fields and block Toeplitz operators -/

section BlockToeplitz

/-- The operator field on `UnitAddCircle` associated to a matrix `Φ` of `L∞` scalar symbols, acting
at `t` by `(Matrix.of fun i j ↦ Φ i j t).toEuclideanCLM`. -/
@[expose] def matrixOpField {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (t : UnitAddCircle) : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun i j ↦ Φ i j t)

/-- Definitional formula for `PaperLib.BlockToeplitz.matrixOpField`. -/
theorem matrixOpField_def {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    matrixOpField Φ = fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun i j ↦ Φ i j t) :=
  rfl

/-- Pointwise evaluation of `PaperLib.BlockToeplitz.matrixOpField`. -/
@[grind =]
theorem matrixOpField_apply {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) (t : UnitAddCircle) :
    matrixOpField Φ t = Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun i j ↦ Φ i j t) := rfl

private lemma opNorm_toEuclideanCLM_le_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set y : EuclideanSpace ℂ (Fin n) := Matrix.toEuclideanCLM (𝕜 := ℂ) A x
  have hy : ‖y‖ ≤ ∑ i : Fin n, ‖y.ofLp i‖ := by
    have hsq : ‖y‖ ^ 2 ≤ (∑ i : Fin n, ‖y.ofLp i‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith [norm_nonneg y,
      Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (y.ofLp i)]
  have hcoord (i : Fin n) : ‖y.ofLp i‖ ≤ (∑ j : Fin n, ‖A i j‖) * ‖x‖ := by
    have hmul : y.ofLp i = ∑ j : Fin n, A i j * x.ofLp j := by simp [y, Matrix.mulVec, dotProduct]
    rw [hmul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
  calc ‖y‖ ≤ ∑ i : Fin n, ‖y.ofLp i‖ := hy
    _ ≤ ∑ i : Fin n, (∑ j : Fin n, ‖A i j‖) * ‖x‖ := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm

/-- Every matrix symbol `Φ` induces a strongly measurable essentially bounded operator field. -/
theorem isStronglyMeasurableOpField_matrixOpField {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1))
      (matrixOpField Φ) := by
  refine ⟨fun x ↦ ?_, ∑ i : Fin n, ∑ j : Fin n, ‖Φ i j‖, ?_⟩
  · rw [show (fun t ↦ matrixOpField Φ t x) =
        ∑ i : Fin n, ∑ j : Fin n, fun t ↦ (Φ i j t * x j) • EuclideanSpace.single i (1 : ℂ) by
      ext t k
      simp only [matrixOpField_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Finset.sum_apply, WithLp.ofLp_sum, PiLp.smul_apply,
        EuclideanSpace.single, PiLp.ofLp_single, smul_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      symm
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik.symm])
        (fun hk ↦ absurd (Finset.mem_univ _) hk)]
      simp]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
        ((Lp.aestronglyMeasurable (Φ i j)).mul_const (x j)).smul_const _
  · filter_upwards [ae_all_iff.mpr fun p : Fin n × Fin n ↦ Lp.ae_norm_le_norm_top (Φ p.1 p.2)]
      with t ht
    exact (opNorm_toEuclideanCLM_le_sum _).trans
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ht (i, j))

/-- The block Toeplitz operator `T_Φ` on `VecHardySpace (EuclideanSpace ℂ (Fin n))`. -/
@[expose] def blockToeplitz {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ] VecHardySpace (EuclideanSpace ℂ (Fin n)) :=
  vecToeplitz (matrixOpField Φ) (isStronglyMeasurableOpField_matrixOpField Φ)

/-- Definitional expansion of `PaperLib.BlockToeplitz.blockToeplitz` via `vecToeplitz`. -/
theorem blockToeplitz_def {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    blockToeplitz Φ =
      vecToeplitz (matrixOpField Φ) (isStronglyMeasurableOpField_matrixOpField Φ) := rfl

/-- Pointwise action of `PaperLib.BlockToeplitz.blockToeplitz`. -/
@[grind =]
theorem blockToeplitz_apply {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    blockToeplitz Φ f = (vecHardySubmodule (EuclideanSpace ℂ (Fin n))).orthogonalProjectionOnto
      (ContinuousLinearMap.strongDecomposableOp (AddCircle.haarAddCircle (T := 1))
        (matrixOpField Φ) (isStronglyMeasurableOpField_matrixOpField Φ) f.val) := rfl

private lemma matrixOpField_ae_of {n : ℕ}
    {Φ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))}
    {Ψ : UnitAddCircle → Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j : Fin n, ⇑(Φ i j) =ᵐ[AddCircle.haarAddCircle (T := 1)] fun t ↦ Ψ t i j) :
    matrixOpField Φ =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Ψ t) := by
  filter_upwards [ae_all_iff.mpr fun p : Fin n × Fin n ↦ h p.1 p.2] with t ht
  rw [matrixOpField_apply, show (Matrix.of fun i j ↦ Φ i j t) = Ψ t from
    Matrix.ext fun i j ↦ ht (i, j)]

/-- The block Toeplitz operator of the zero matrix symbol is zero. -/
@[simp]
theorem blockToeplitz_zero {n : ℕ} :
    blockToeplitz (0 : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) =
      0 := by
  rw [blockToeplitz_def]
  refine (vecToeplitz_congr_ae _ ContinuousLinearMap.isStronglyMeasurableOpField_zero ?_).trans
    vecToeplitz_zero
  filter_upwards [matrixOpField_ae_of (Φ := (0 : Matrix (Fin n) (Fin n) _))
    (Ψ := fun _ ↦ 0) fun _ _ ↦ Lp.coeFn_zero ℂ ∞ _] with t ht
  rw [ht, map_zero, Pi.zero_apply]

/-- Additivity of `PaperLib.BlockToeplitz.blockToeplitz` in the matrix symbol. -/
theorem blockToeplitz_add {n : ℕ}
    (Φ Ψ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    blockToeplitz (Φ + Ψ) = blockToeplitz Φ + blockToeplitz Ψ := by
  rw [blockToeplitz_def, blockToeplitz_def, blockToeplitz_def, ← vecToeplitz_add]
  refine vecToeplitz_congr_ae _ _ ?_
  filter_upwards [matrixOpField_ae_of (Φ := Φ + Ψ)
    (Ψ := fun t ↦ Matrix.of (fun i j ↦ Φ i j t) + Matrix.of (fun i j ↦ Ψ i j t))
    fun i j ↦ Lp.coeFn_add (Φ i j) (Ψ i j)] with t ht
  rw [ht, map_add]; rfl

/-- Scalar homogeneity of `PaperLib.BlockToeplitz.blockToeplitz` in the matrix symbol. -/
theorem blockToeplitz_smul {n : ℕ} (c : ℂ)
    (Φ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    blockToeplitz (c • Φ) = c • blockToeplitz Φ := by
  rw [blockToeplitz_def, blockToeplitz_def, ← vecToeplitz_smul c]
  refine vecToeplitz_congr_ae _ _ ?_
  filter_upwards [matrixOpField_ae_of (Φ := c • Φ)
    (Ψ := fun t ↦ c • Matrix.of (fun i j ↦ Φ i j t))
    fun i j ↦ Lp.coeFn_smul c (Φ i j)] with t ht
  rw [ht, map_smul]; rfl

/-- Negation compatibility of `PaperLib.BlockToeplitz.blockToeplitz` in the matrix symbol. -/
theorem blockToeplitz_neg {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    blockToeplitz (-Φ) = -blockToeplitz Φ := by
  rw [show (-Φ) = (-1 : ℂ) • Φ from (neg_one_smul ℂ Φ).symm, blockToeplitz_smul,
    neg_one_smul ℂ (blockToeplitz Φ)]

/-- Subtractivity of `PaperLib.BlockToeplitz.blockToeplitz` in the matrix symbol. -/
theorem blockToeplitz_sub {n : ℕ}
    (Φ Ψ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    blockToeplitz (Φ - Ψ) = blockToeplitz Φ - blockToeplitz Ψ := by
  rw [sub_eq_add_neg Φ Ψ, blockToeplitz_add, blockToeplitz_neg]
  exact (sub_eq_add_neg (blockToeplitz Φ) (blockToeplitz Ψ)).symm

/-- The adjoint of `blockToeplitz Φ` is `blockToeplitz Φᴴ`. -/
@[simp]
theorem adjoint_blockToeplitz {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    (blockToeplitz Φ).adjoint = blockToeplitz Φᴴ := by
  rw [blockToeplitz_def, blockToeplitz_def, adjoint_vecToeplitz]
  refine vecToeplitz_congr_ae _ _ ?_
  filter_upwards [matrixOpField_ae_of (Φ := Φᴴ)
    (Ψ := fun t ↦ (Matrix.of fun i j ↦ Φ i j t)ᴴ) fun i j ↦ Lp.coeFn_star (Φ j i)] with t ht
  rw [matrixOpField_apply, Matrix.adjoint_toEuclideanCLM, ht]

/-- A constant matrix symbol acts on `VecHardySpace` by pointwise application of
`Matrix.toEuclideanCLM A`. -/
theorem blockToeplitz_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    blockToeplitz (A.map (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)))) =
      vecToeplitz (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) A)
        ⟨fun _ ↦ aestronglyMeasurable_const,
          ⟨‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖, .of_forall fun _ ↦ le_rfl⟩⟩ := by
  rw [blockToeplitz_def]
  exact vecToeplitz_congr_ae _ _ (matrixOpField_ae_of fun i j ↦ Lp.coeFn_const ∞ _ (A i j))

end BlockToeplitz

/-! ### Canonical unitary identifications and diagonal / 2×2 block Toeplitz formulas -/

section BlockToeplitzEquivs

private lemma coordInclCLM_apply {n : ℕ} (i : Fin n) (z : ℂ) :
    ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ)) z =
      EuclideanSpace.single i z := by
  ext j; simp [EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]

private lemma sum_coordInclCLM_proj {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    ∑ i : Fin n, ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))
      (EuclideanSpace.proj i x) = x := by
  ext j; simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]

private lemma vecHardyProjCLM_ae (n : ℕ) (i : Fin n)
    (f : Lp (EuclideanSpace ℂ (Fin n)) 2 (AddCircle.haarAddCircle (T := 1))) :
    (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
        (AddCircle.haarAddCircle (T := 1)) f =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ f t i :=
  ContinuousLinearMap.coeFn_compLpL
    (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) f

private lemma vecHardyInclCLM_ae (n : ℕ) (i : Fin n)
    (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))).compLpL 2
        (AddCircle.haarAddCircle (T := 1)) u =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ)) (u t) :=
  (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))).coeFn_compLpL u

private lemma sum_vecHardyInclCLM_vecHardyProjCLM (n : ℕ)
    (f : Lp (EuclideanSpace ℂ (Fin n)) 2 (AddCircle.haarAddCircle (T := 1))) :
    ∑ i : Fin n, (ContinuousLinearMap.toSpanSingleton ℂ
        (EuclideanSpace.single i (1 : ℂ))).compLpL 2 (AddCircle.haarAddCircle (T := 1))
        ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
          (AddCircle.haarAddCircle (T := 1)) f) = f := by
  apply Lp.ext
  have hinc (i : Fin n) :
      (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))).compLpL 2
          (AddCircle.haarAddCircle (T := 1))
          ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
            (AddCircle.haarAddCircle (T := 1)) f) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun t ↦ ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))
          (f t i) := by
    filter_upwards [vecHardyInclCLM_ae n i _, vecHardyProjCLM_ae n i f] with t h1 h2
    rw [h1, h2]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin n ↦
    (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i (1 : ℂ))).compLpL 2
      (AddCircle.haarAddCircle (T := 1))
      ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
        (AddCircle.haarAddCircle (T := 1)) f)),
    ae_all_iff.mpr hinc] with t hsum ht
  simp only [hsum, ht]; exact sum_coordInclCLM_proj (f t)

private lemma vecHardyProjCLM_sum_vecHardyInclCLM (n : ℕ)
    (g : Fin n → Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (j : Fin n) :
    (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
        (AddCircle.haarAddCircle (T := 1))
        (∑ i : Fin n, (ContinuousLinearMap.toSpanSingleton ℂ
          (EuclideanSpace.single i (1 : ℂ))).compLpL 2 (AddCircle.haarAddCircle (T := 1))
          (g i)) = g j := by
  apply Lp.ext
  filter_upwards [vecHardyProjCLM_ae n j _, Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : Fin n ↦ (ContinuousLinearMap.toSpanSingleton ℂ
      (EuclideanSpace.single i (1 : ℂ))).compLpL 2 (AddCircle.haarAddCircle (T := 1)) (g i)),
    ae_all_iff.mpr fun i ↦ vecHardyInclCLM_ae n i (g i)] with t hp hsum ht
  rw [hp, hsum, Finset.sum_congr rfl fun i _ ↦ ht i]
  simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]

private lemma sum_norm_sq_vecHardyProjCLM (n : ℕ)
    (f : Lp (EuclideanSpace ℂ (Fin n)) 2 (AddCircle.haarAddCircle (T := 1))) :
    ∑ i : Fin n, ‖(EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
        (AddCircle.haarAddCircle (T := 1)) f‖ ^ 2 = ‖f‖ ^ 2 := by
  have hterm (i : Fin n) :
      ‖(EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
          (AddCircle.haarAddCircle (T := 1)) f‖ ^ 2 =
        ∫ t : UnitAddCircle, ‖f t i‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [vecHardyProjCLM_ae n i f] with t ht; rw [ht]
  have hint (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun t : UnitAddCircle ↦ ‖f t i‖ ^ 2) (AddCircle.haarAddCircle (T := 1)) :=
    ((Lp.memLp ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
      (AddCircle.haarAddCircle (T := 1)) f)).integrable_norm_pow two_ne_zero).congr (by
      filter_upwards [vecHardyProjCLM_ae n i f] with t ht; rw [ht])
  simp_rw [hterm, ← integral_finsetSum _ hint]
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  exact (EuclideanSpace.norm_sq_eq (f t)).symm

/-- Canonical unitary equivalence identifying `VecHardySpace (EuclideanSpace ℂ (Fin n))` with the
`ℓ²`-direct sum `lp (fun _ : Fin n ↦ HardySpace) 2`. -/
@[expose] def vecHardyFinEquiv (n : ℕ) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℂ] lp (fun _ : Fin n ↦ HardySpace) 2 where
  toFun f := ⟨fun i ↦ ⟨(EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
      (AddCircle.haarAddCircle (T := 1)) f.val,
    by rw [← vecHardySubmodule_complex_eq]; exact compLpL_mem_vecHardySubmodule _ f.property⟩,
    Memℓp.all _⟩
  invFun g := ⟨∑ i : Fin n, (ContinuousLinearMap.toSpanSingleton ℂ
      (EuclideanSpace.single i (1 : ℂ))).compLpL 2 (AddCircle.haarAddCircle (T := 1))
      (g i : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
    Submodule.sum_mem _ fun i _ ↦ compLpL_mem_vecHardySubmodule _
      (vecHardySubmodule_complex_eq.symm ▸ (g i).property)⟩
  map_add' _ _ := lp.ext <| funext fun i ↦ Subtype.ext
    (map_add ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
      (AddCircle.haarAddCircle (T := 1))) _ _)
  map_smul' c _ := lp.ext <| funext fun i ↦ Subtype.ext
    (map_smul ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
      (AddCircle.haarAddCircle (T := 1))) c _)
  left_inv f := by exact Subtype.ext (sum_vecHardyInclCLM_vecHardyProjCLM n f.val)
  right_inv g := by
    exact lp.ext <| funext fun j ↦ Subtype.ext
      (vecHardyProjCLM_sum_vecHardyInclCLM n (fun i ↦ (g i).val) j)
  norm_map' f := by
    let v : lp (fun _ : Fin n ↦ HardySpace) 2 :=
      ⟨fun i ↦ ⟨(EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
        (AddCircle.haarAddCircle (T := 1)) f.val,
        by rw [← vecHardySubmodule_complex_eq]; exact compLpL_mem_vecHardySubmodule _ f.property⟩,
        Memℓp.all _⟩
    have hv : ‖v‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      simpa [tsum_fintype] using lp.norm_rpow_eq_tsum hp v
    have hnorm : ‖v‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [hv]; exact sum_norm_sq_vecHardyProjCLM n f.val
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm

/-- Coordinate formula for `PaperLib.BlockToeplitz.vecHardyFinEquiv`. -/
@[grind =]
theorem coe_vecHardyFinEquiv_apply (n : ℕ)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    (vecHardyFinEquiv n f i : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
        (AddCircle.haarAddCircle (T := 1)) f.val := rfl

/-- Reconstruction formula for `(PaperLib.BlockToeplitz.vecHardyFinEquiv n).symm`. -/
@[grind =]
theorem coe_vecHardyFinEquiv_symm_apply (n : ℕ) (g : lp (fun _ : Fin n ↦ HardySpace) 2) :
    ((vecHardyFinEquiv n).symm g : Lp (EuclideanSpace ℂ (Fin n)) 2
        (AddCircle.haarAddCircle (T := 1))) =
      ∑ i : Fin n, (ContinuousLinearMap.toSpanSingleton ℂ
          (EuclideanSpace.single i (1 : ℂ))).compLpL 2 (AddCircle.haarAddCircle (T := 1))
        (g i : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := rfl

/-- Almost-everywhere pointwise coordinate equality for
`PaperLib.BlockToeplitz.vecHardyFinEquiv`. -/
theorem vecHardyFinEquiv_apply_ae (n : ℕ)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ((vecHardyFinEquiv n f i : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) = f.val t i :=
  vecHardyProjCLM_ae n i f.val

/-- Canonical unitary equivalence identifying `VecHardySpace (EuclideanSpace ℂ (Fin 2))` with
`WithLp 2 (HardySpace × HardySpace)`. -/
@[expose] def vecHardyFinTwoEquiv :
    VecHardySpace (EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℂ] WithLp 2 (HardySpace × HardySpace) :=
  (vecHardyFinEquiv 2).trans
    { toFun g := WithLp.toLp 2 (g 0, g 1)
      invFun p := ⟨![p.fst, p.snd], Memℓp.all _⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv g := by ext i; fin_cases i <;> rfl
      right_inv p := WithLp.ofLp_injective 2 (by ext <;> rfl)
      norm_map' g := by
        have h1 : ‖WithLp.toLp 2 (g 0, g 1)‖ ^ 2 = ‖g 0‖ ^ 2 + ‖g 1‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
        have h2 : ‖g‖ ^ 2 = ‖g 0‖ ^ 2 + ‖g 1‖ ^ 2 := by
          have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
          simpa [tsum_fintype, Fin.sum_univ_two] using lp.norm_rpow_eq_tsum hp g
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm) }

/-- Evaluation formula for `PaperLib.BlockToeplitz.vecHardyFinTwoEquiv`. -/
@[grind =]
theorem vecHardyFinTwoEquiv_apply (f : VecHardySpace (EuclideanSpace ℂ (Fin 2))) :
    vecHardyFinTwoEquiv f =
      WithLp.toLp 2 (vecHardyFinEquiv 2 f 0, vecHardyFinEquiv 2 f 1) := rfl

/-- Evaluation formula for `PaperLib.BlockToeplitz.vecHardyFinTwoEquiv.symm`. -/
@[grind =]
theorem vecHardyFinTwoEquiv_symm_apply (p : WithLp 2 (HardySpace × HardySpace)) :
    vecHardyFinTwoEquiv.symm p =
      (vecHardyFinEquiv 2).symm ⟨![p.fst, p.snd], Memℓp.all _⟩ := rfl

private lemma vecHardyProjCLM_starProjection {n : ℕ} (i : Fin n)
    (v : Lp (EuclideanSpace ℂ (Fin n)) 2 (AddCircle.haarAddCircle (T := 1))) :
    (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
        (AddCircle.haarAddCircle (T := 1))
        ((vecHardySubmodule (EuclideanSpace ℂ (Fin n))).starProjection v) =
      hardySubmodule.starProjection
        ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
          (AddCircle.haarAddCircle (T := 1)) v) := by
  let P_E := (vecHardySubmodule (EuclideanSpace ℂ (Fin n))).starProjection
  let proj_i := (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).compLpL 2
    (AddCircle.haarAddCircle (T := 1))
  have hmem : proj_i (P_E v) ∈ hardySubmodule := by
    rw [← vecHardySubmodule_complex_eq]
    exact compLpL_mem_vecHardySubmodule _ ((vecHardySubmodule _).starProjection_apply_mem v)
  have horth : proj_i (v - P_E v) ∈ hardySubmoduleᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    let u_vec := (ContinuousLinearMap.toSpanSingleton ℂ
      (EuclideanSpace.single i (1 : ℂ))).compLpL 2 (AddCircle.haarAddCircle (T := 1)) u
    have hu_vec : u_vec ∈ vecHardySubmodule (EuclideanSpace ℂ (Fin n)) :=
      compLpL_mem_vecHardySubmodule _ (vecHardySubmodule_complex_eq.symm ▸ hu)
    have hzero : ⟪u_vec, v - P_E v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp
        ((vecHardySubmodule (EuclideanSpace ℂ (Fin n))).sub_starProjection_mem_orthogonal v)
        _ hu_vec
    rw [← hzero, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [vecHardyInclCLM_ae n i u, vecHardyProjCLM_ae n i (v - P_E v)] with t hu_t hv_t
    rw [hu_t, hv_t, coordInclCLM_apply, PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro j _ hji; simp [EuclideanSpace.single, hji]
    · intro hmem_i; exact absurd (Finset.mem_univ _) hmem_i
  have hzero_p : hardySubmodule.starProjection (proj_i (v - P_E v)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (K := hardySubmodule)).mpr horth
  calc proj_i (P_E v) = hardySubmodule.starProjection (proj_i (P_E v)) :=
        (Submodule.starProjection_eq_self_iff.mpr hmem).symm
    _ = hardySubmodule.starProjection (proj_i (P_E v)) +
          hardySubmodule.starProjection (proj_i (v - P_E v)) := by rw [hzero_p, add_zero]
    _ = hardySubmodule.starProjection (proj_i v) := by
        rw [← map_add, ← map_add, add_sub_cancel]

/-- **Master coordinate formula** for `PaperLib.BlockToeplitz.blockToeplitz` under
`PaperLib.BlockToeplitz.vecHardyFinEquiv`. -/
theorem vecHardyFinEquiv_blockToeplitz_apply {n : ℕ}
    (Φ : Matrix (Fin n) (Fin n) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    vecHardyFinEquiv n (blockToeplitz Φ f) i =
      ∑ j : Fin n, toeplitz (Φ i j) (vecHardyFinEquiv n f j) := by
  apply Subtype.ext
  rw [coe_vecHardyFinEquiv_apply, blockToeplitz_def, coe_vecToeplitz_apply,
    vecHardyProjCLM_starProjection, Submodule.coe_sum]
  simp_rw [coe_toeplitz_apply, ← map_sum]
  congr 1; apply Lp.ext
  have hcoord (j : Fin n) :
      (Φ i j • (vecHardyFinEquiv n f j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun t ↦ Φ i j t * f.val t j := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (Φ i j)
        (vecHardyFinEquiv n f j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
      vecHardyFinEquiv_apply_ae n f j] with t h1 h2; rw [h1, Pi.smul_apply', h2, smul_eq_mul]
  filter_upwards [vecHardyProjCLM_ae n i _,
    ContinuousLinearMap.strongDecomposableOp_apply_ae (matrixOpField Φ)
      (isStronglyMeasurableOpField_matrixOpField Φ) f.val,
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin n ↦
      (Φ i j • (vecHardyFinEquiv n f j : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))),
    ae_all_iff.mpr hcoord] with t hp hdt hsum hcj
  rw [hp, hdt, hsum]
  simp only [matrixOpField_apply, Matrix.toEuclideanCLM_apply_apply, hcj]
  rfl

/-- Conjugating a diagonal block Toeplitz operator by `PaperLib.BlockToeplitz.vecHardyFinEquiv`
gives the `ℓ²` direct sum of the scalar Toeplitz operators `toeplitz (lam k)`. -/
theorem unitaryConj_blockToeplitz_diagonal {n : ℕ}
    (lam : Fin n → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ k, ‖toeplitz (lam k)‖ ≤ K) :
    LinearIsometryEquiv.unitaryConj (vecHardyFinEquiv n)
        (blockToeplitz (Matrix.diagonal lam)) =
      lp.mapCLM 2 (fun k ↦ toeplitz (lam k)) hK hTK := by
  refine ContinuousLinearMap.ext fun g ↦ lp.ext <| funext fun i ↦ ?_
  rw [LinearIsometryEquiv.unitaryConj_apply, vecHardyFinEquiv_blockToeplitz_apply,
    (vecHardyFinEquiv n).apply_symm_apply]
  have hdiag (j : Fin n) : toeplitz (Matrix.diagonal lam i j) (g j) =
      if j = i then toeplitz (lam i) (g i) else 0 := by
    by_cases hji : j = i
    · subst hji; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji),
        Matrix.diagonal_apply_ne lam (Ne.symm hji), map_zero, zero_apply]
  simp [hdiag]

/-- Conjugating a `2 × 2` block Toeplitz operator by `PaperLib.BlockToeplitz.vecHardyFinTwoEquiv`
gives the explicit `2 × 2` block operator `blockOp (T_{Φ₀₀}) (T_{Φ₀₁}) (T_{Φ₁₀}) (T_{Φ₁₁})`. -/
theorem unitaryConj_blockToeplitz_finTwo
    (Φ : Matrix (Fin 2) (Fin 2) (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :
    LinearIsometryEquiv.unitaryConj vecHardyFinTwoEquiv (blockToeplitz Φ) =
      ContinuousLinearMap.blockOp (toeplitz (Φ 0 0)) (toeplitz (Φ 0 1))
        (toeplitz (Φ 1 0)) (toeplitz (Φ 1 1)) := by
  have hf (i : Fin 2) (p : WithLp 2 (HardySpace × HardySpace)) :
      vecHardyFinEquiv 2 ((vecHardyFinEquiv 2).symm ⟨![p.fst, p.snd], Memℓp.all _⟩) i =
        ![p.fst, p.snd] i := by
    rw [(vecHardyFinEquiv 2).apply_symm_apply, lp.coe_mk]
  refine ContinuousLinearMap.ext fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · change vecHardyFinEquiv 2 (blockToeplitz Φ (vecHardyFinTwoEquiv.symm p)) 0 =
      toeplitz (Φ 0 0) p.fst + toeplitz (Φ 0 1) p.snd
    rw [vecHardyFinEquiv_blockToeplitz_apply, Fin.sum_univ_two, vecHardyFinTwoEquiv_symm_apply,
      hf 0, hf 1]
    rfl
  · change vecHardyFinEquiv 2 (blockToeplitz Φ (vecHardyFinTwoEquiv.symm p)) 1 =
      toeplitz (Φ 1 0) p.fst + toeplitz (Φ 1 1) p.snd
    rw [vecHardyFinEquiv_blockToeplitz_apply, Fin.sum_univ_two, vecHardyFinTwoEquiv_symm_apply,
      hf 0, hf 1]
    rfl

end BlockToeplitzEquivs

/-! ### Unitary matrix actions on `H²(ℂⁿ)` and DFT diagonalization of circulant block Toeplitz -/

section CirculantBlockToeplitz

private lemma compLpL_norm_of_linearIsometry {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : E ≃ₗᵢ[ℂ] F) (f : Lp E 2 (AddCircle.haarAddCircle (T := 1))) :
    ‖(u : E →L[ℂ] F).compLpL 2 (AddCircle.haarAddCircle (T := 1)) f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(u : E →L[ℂ] F).coeFn_compLpL f] with t ht
  rw [ht]; exact u.norm_map (f t)

/-- The unitary operator on `VecHardySpace (EuclideanSpace ℂ (Fin n))` induced by pointwise
multiplication by a constant unitary matrix `U : unitaryGroup (Fin n) ℂ`. -/
@[expose] def vecHardyUnitaryOfMatrix {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℂ] VecHardySpace (EuclideanSpace ℂ (Fin n)) where
  toFun f := ⟨(Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)).compLpL 2
      (AddCircle.haarAddCircle (T := 1)) f.val,
    compLpL_mem_vecHardySubmodule _ f.property⟩
  invFun f := ⟨(Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).compLpL 2
      (AddCircle.haarAddCircle (T := 1)) f.val,
    compLpL_mem_vecHardySubmodule _ f.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv f := by
    apply Subtype.ext; apply Lp.ext
    have hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
    filter_upwards [
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).coeFn_compLpL
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)).compLpL 2
          (AddCircle.haarAddCircle (T := 1)) f.val),
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)).coeFn_compLpL f.val]
      with t h1 h2
    rw [h1, h2, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hU,
      map_one, one_apply_eq_self]
  right_inv f := by
    apply Subtype.ext; apply Lp.ext
    have hU : (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
    filter_upwards [
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)).coeFn_compLpL
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).compLpL 2
          (AddCircle.haarAddCircle (T := 1)) f.val),
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).coeFn_compLpL f.val]
      with t h1 h2
    rw [h1, h2, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hU,
      map_one, one_apply_eq_self]
  norm_map' f := by
    let u := Matrix.UnitaryGroup.toLinearIsometryEquiv U
    have hu : (u : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ) := by
      ext x i; simp [u, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    change ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)).compLpL 2
        (AddCircle.haarAddCircle (T := 1)) f.val‖ = ‖f‖
    rw [← hu]; exact compLpL_norm_of_linearIsometry u f.val

/-- Definitional coercion of `PaperLib.BlockToeplitz.vecHardyUnitaryOfMatrix`. -/
theorem vecHardyUnitaryOfMatrix_def {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    (vecHardyUnitaryOfMatrix U f :
        Lp (EuclideanSpace ℂ (Fin n)) 2 (AddCircle.haarAddCircle (T := 1))) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)).compLpL 2
        (AddCircle.haarAddCircle (T := 1)) f.val := rfl

/-- Coercion of `PaperLib.BlockToeplitz.vecHardyUnitaryOfMatrix U f` to `L²`. -/
@[grind =]
theorem coe_vecHardyUnitaryOfMatrix_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    (vecHardyUnitaryOfMatrix U f :
        Lp (EuclideanSpace ℂ (Fin n)) 2 (AddCircle.haarAddCircle (T := 1))) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)).compLpL 2
        (AddCircle.haarAddCircle (T := 1)) f.val := rfl

/-- Coercion of `(PaperLib.BlockToeplitz.vecHardyUnitaryOfMatrix U).symm f` to `L²`. -/
@[grind =]
theorem coe_vecHardyUnitaryOfMatrix_symm_apply {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    ((vecHardyUnitaryOfMatrix U).symm f :
        Lp (EuclideanSpace ℂ (Fin n)) 2 (AddCircle.haarAddCircle (T := 1))) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).compLpL 2
        (AddCircle.haarAddCircle (T := 1)) f.val := rfl

private lemma unitaryConj_vecHardyUnitaryOfMatrix_symm_vecToeplitz {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ)
    (T : UnitAddCircle → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hT : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1)) T) :
    let AU : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)
    let hUT : ContinuousLinearMap.IsStronglyMeasurableOpField (AddCircle.haarAddCircle (T := 1))
        (fun t ↦ AU.adjoint ∘L T t ∘L AU) :=
      (ContinuousLinearMap.IsStronglyMeasurableOpField.mul
        ⟨fun _ ↦ aestronglyMeasurable_const, ⟨‖AU.adjoint‖, .of_forall fun _ ↦ le_rfl⟩⟩
        (hT.mul ⟨fun _ ↦ aestronglyMeasurable_const, ⟨‖AU‖, .of_forall fun _ ↦ le_rfl⟩⟩))
    LinearIsometryEquiv.unitaryConj (vecHardyUnitaryOfMatrix U).symm (vecToeplitz T hT) =
      vecToeplitz (fun t ↦ AU.adjoint ∘L T t ∘L AU) hUT := by
  intro AU hUT; ext f : 1; apply Subtype.ext
  rw [LinearIsometryEquiv.unitaryConj_apply, LinearIsometryEquiv.symm_symm,
    coe_vecHardyUnitaryOfMatrix_symm_apply, coe_vecToeplitz_apply, coe_vecToeplitz_apply,
    coe_vecHardyUnitaryOfMatrix_apply, ← Matrix.adjoint_toEuclideanCLM]
  change (AU.adjoint.compLpL 2 (AddCircle.haarAddCircle (T := 1)))
      ((vecHardySubmodule (EuclideanSpace ℂ (Fin n))).starProjection
        (ContinuousLinearMap.strongDecomposableOp (AddCircle.haarAddCircle (T := 1)) T hT
          (AU.compLpL 2 (AddCircle.haarAddCircle (T := 1)) f.val))) = _
  have hcomm := DFunLike.congr_fun (commute_starProjection_compLpL AU.adjoint).eq
    (ContinuousLinearMap.strongDecomposableOp (AddCircle.haarAddCircle (T := 1)) T hT
      (AU.compLpL 2 (AddCircle.haarAddCircle (T := 1)) f.val))
  change (vecHardySubmodule (EuclideanSpace ℂ (Fin n))).starProjection
      (AU.adjoint.compLpL 2 (AddCircle.haarAddCircle (T := 1)) _) =
    AU.adjoint.compLpL 2 (AddCircle.haarAddCircle (T := 1))
      ((vecHardySubmodule (EuclideanSpace ℂ (Fin n))).starProjection _) at hcomm
  rw [← hcomm]; congr 1; apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) AU.adjoint _,
    ContinuousLinearMap.strongDecomposableOp_apply_ae T hT
      (AU.compLpL 2 (AddCircle.haarAddCircle (T := 1)) f.val),
    ContinuousLinearMap.coeFn_compLpL AU f.val,
    ContinuousLinearMap.strongDecomposableOp_apply_ae
      (fun t ↦ AU.adjoint ∘L T t ∘L AU) hUT f.val]
    with t h1 h2 h3 h4
  rw [h1, h2, h3, h4]; rfl

/-- The `k`-th eigenvalue symbol of a row-circulant `n × n` matrix symbol
`Matrix.rowCirculant φ`. -/
@[expose] def circulantSymbolEigenvalues {n : ℕ}
    (φ : Fin n → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (k : Fin n) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  ∑ j : Fin n,
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ)) • φ j

/-- Definitional formula for `PaperLib.BlockToeplitz.circulantSymbolEigenvalues`. -/
theorem circulantSymbolEigenvalues_def {n : ℕ}
    (φ : Fin n → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circulantSymbolEigenvalues φ = fun k ↦ ∑ j : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ)) • φ j := rfl

/-- Pointwise evaluation of `PaperLib.BlockToeplitz.circulantSymbolEigenvalues`. -/
@[grind =]
theorem circulantSymbolEigenvalues_apply {n : ℕ}
    (φ : Fin n → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (k : Fin n) :
    circulantSymbolEigenvalues φ k = ∑ j : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ)) • φ j := rfl

/-- The eigenvalue symbols of the zero symbol tuple vanish identically. -/
@[simp]
theorem circulantSymbolEigenvalues_zero {n : ℕ} :
    circulantSymbolEigenvalues (0 : Fin n → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = 0 := by
  ext k; simp [circulantSymbolEigenvalues_apply]

/-- Additivity of `PaperLib.BlockToeplitz.circulantSymbolEigenvalues`. -/
theorem circulantSymbolEigenvalues_add {n : ℕ}
    (φ ψ : Fin n → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circulantSymbolEigenvalues (φ + ψ) =
      circulantSymbolEigenvalues φ + circulantSymbolEigenvalues ψ := by
  ext k; simp [circulantSymbolEigenvalues_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PaperLib.BlockToeplitz.circulantSymbolEigenvalues`. -/
theorem circulantSymbolEigenvalues_smul {n : ℕ} (c : ℂ)
    (φ : Fin n → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    circulantSymbolEigenvalues (c • φ) = c • circulantSymbolEigenvalues φ := by
  ext k; simp [circulantSymbolEigenvalues_apply, smul_comm c, Finset.smul_sum]

/-- **DFT simultaneous diagonalization of row-circulant block Toeplitz operators**. -/
theorem unitaryConj_blockToeplitz_rowCirculant {n : ℕ} [NeZero n]
    (φ : Fin n → Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    LinearIsometryEquiv.unitaryConj
        (vecHardyUnitaryOfMatrix (PaperLib.Matrix.dftUnitary n)).symm
        (blockToeplitz (Matrix.rowCirculant φ)) =
      blockToeplitz (Matrix.diagonal (circulantSymbolEigenvalues φ)) := by
  rw [blockToeplitz_def, unitaryConj_vecHardyUnitaryOfMatrix_symm_vecToeplitz, blockToeplitz_def]
  refine vecToeplitz_congr_ae _ _ ?_
  have hcoord (k : Fin n) :
      ⇑(circulantSymbolEigenvalues φ k) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        fun t ↦ PaperLib.Matrix.circulantEigenvalues (fun j ↦ φ j t) k := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin n ↦
        Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ)) • φ j),
      ae_all_iff.mpr fun j : Fin n ↦ Lp.coeFn_smul
        (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (n : ℂ))) (φ j)]
      with t hsum hts
    rw [circulantSymbolEigenvalues_apply, hsum]
    simp_rw [hts, Pi.smul_apply, smul_eq_mul]
    simp only [PaperLib.Matrix.circulantEigenvalues_apply, mul_comm]
  filter_upwards [ae_all_iff.mpr hcoord,
    Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t ht h0
  have hdiag : (Matrix.of fun i j : Fin n ↦
      Matrix.diagonal (circulantSymbolEigenvalues φ) i j t) =
      Matrix.diagonal (PaperLib.Matrix.circulantEigenvalues (fun j ↦ φ j t)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simpa using ht i
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, h0]; rfl
  have hrc : (Matrix.of fun i j : Fin n ↦ Matrix.rowCirculant φ i j t) =
      Matrix.rowCirculant (fun j ↦ φ j t) := by
    ext i j; simp [Matrix.rowCirculant_apply]
  have hU := PaperLib.Matrix.dftUnitary_conjTranspose_mul_rowCirculant_mul (fun j ↦ φ j t)
  simp only [matrixOpField_apply]
  rw [hdiag, ← hU, map_mul, map_mul, ← Matrix.adjoint_toEuclideanCLM,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, hrc]
  rfl

end CirculantBlockToeplitz

end

end PaperLib.BlockToeplitz
