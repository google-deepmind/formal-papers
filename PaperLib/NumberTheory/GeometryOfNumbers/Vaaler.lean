module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.CubeSlice

/-!
# Vaaler's Matrix Cube-Slicing Inequality

This module formalizes J. D. Vaaler's matrix cube-slicing inequality (1979) on top of `TauCeti`'s
subspace cube-slicing theorem (`Submodule.two_pow_finrank_le_volume_setOf_forall_abs_le_one`),
Gram-determinant Haar volume normalization (`Module.Basis.volume_eq_smul_addHaar`), and
basis-coordinate volume transport
(`Module.Basis.addHaar_eq_measure_fundamentalDomain_mul_volume_image`).

For finite index sets `κ` and `ι` and any matrix `A : Matrix κ ι ℝ` with linearly independent
columns (equivalently `A.rank = Fintype.card ι`), pulling back the centered unit cube
`[-1/2, 1/2]^κ` along `x ↦ A *ᵥ x` produces a compact convex symmetric slice of `ι → ℝ` whose
Lebesgue volume is at least `1 / Real.sqrt (Aᵀ * A).det` (including the empty-column case
`IsEmpty ι`, where both sides equal `1`). Equality holds for `1 : Matrix (Fin 2) (Fin 2) ℝ`, while
the column vector `Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)` witnesses strict inequality
`1 / Real.sqrt 2 < 1`.

## Main declarations

- **Centered unit cube**: `Matrix.halfUnitCube`, `Matrix.halfUnitCube_def`,
  `Matrix.mem_halfUnitCube_iff`, `Matrix.halfUnitCube_eq_Icc`, `Matrix.convex_halfUnitCube`,
  `Matrix.isCompact_halfUnitCube`, `Matrix.measurableSet_halfUnitCube`,
  `Matrix.neg_mem_halfUnitCube`, `Matrix.zero_mem_halfUnitCube`, `Matrix.volume_halfUnitCube`,
  `Matrix.volume_real_halfUnitCube`.
- **Full column rank and Gram determinant positivity**:
  `Matrix.rank_eq_card_iff_linearIndependent_col`, `Matrix.det_transpose_mul_pos`,
  `Matrix.isCompact_preimage_halfUnitCube`.
- **Vaaler's matrix cube-slicing inequality**:
  `Matrix.one_le_ofReal_sqrt_det_transpose_mul_mul_volume_halfUnitCube`,
  `Matrix.one_le_sqrt_det_transpose_mul_mul_volume_real_halfUnitCube`,
  `Matrix.inv_sqrt_det_transpose_mul_le_volume_real_preimage_halfUnitCube`,
  `Matrix.inv_sqrt_det_transpose_mul_le_volume_real_preimage_halfUnitCube_of_rank_eq`,
  `Matrix.inv_sqrt_det_transpose_mul_le_integral_indicator_halfUnitCube`,
  `Matrix.inv_sqrt_det_transpose_mul_le_integral_indicator_halfUnitCube_of_rank_eq`.
- **Concrete equality and strict inequality witnesses**:
  `Matrix.vaaler_identity_fin_two_witness`, `Matrix.allOnesCol`, `Matrix.allOnesCol_def`,
  `Matrix.allOnesCol_apply`, `Matrix.vaaler_strict_fin_two_witness`.

## References

* Afonso S. Bandeira, Antoine Maillard, Nikita Zhivotovskiy, *A remark on Kashin's discrepancy
  argument and partial coloring in the Koml\'{o}s conjecture*, arXiv:2206.08734 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Module Set
open scoped ENNReal Pointwise

namespace Matrix

/-! ## Centered Unit Cube `[-1/2, 1/2]^κ` -/

section HalfUnitCube

/-- The centered unit cube `[-1/2, 1/2]^κ` in `κ → ℝ`. -/
noncomputable def halfUnitCube (κ : Type*) : Set (κ → ℝ) :=
  Set.pi Set.univ fun _ : κ ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)

/-- Definitional unfolding of `Matrix.halfUnitCube`. -/
theorem halfUnitCube_def (κ : Type*) :
    halfUnitCube κ = Set.pi Set.univ fun _ : κ ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
  (rfl)

/-- Membership in `Matrix.halfUnitCube κ` characterizes points with all coordinates in
`[-1/2, 1/2]`. -/
@[simp, grind =]
theorem mem_halfUnitCube_iff {κ : Type*} {y : κ → ℝ} :
    y ∈ halfUnitCube κ ↔ ∀ i, |y i| ≤ 1 / 2 := by
  rw [halfUnitCube_def, Set.mem_univ_pi]
  simp only [Set.mem_Icc, abs_le]

/-- `Matrix.halfUnitCube κ` expressed as a closed function-space interval `Set.Icc`. -/
theorem halfUnitCube_eq_Icc (κ : Type*) :
    halfUnitCube κ = Set.Icc (fun _ : κ ↦ -(1 / 2 : ℝ)) (fun _ : κ ↦ (1 / 2 : ℝ)) :=
  Set.pi_univ_Icc (fun _ : κ ↦ -(1 / 2 : ℝ)) (fun _ : κ ↦ (1 / 2 : ℝ))

/-- `Matrix.halfUnitCube κ` is convex over `ℝ`. -/
theorem convex_halfUnitCube (κ : Type*) : Convex ℝ (halfUnitCube κ) := by
  rw [halfUnitCube_def]
  exact convex_pi fun _ _ ↦ convex_Icc _ _

/-- `Matrix.halfUnitCube κ` is compact in the product topology on `κ → ℝ`. -/
theorem isCompact_halfUnitCube (κ : Type*) : IsCompact (halfUnitCube κ) := by
  rw [halfUnitCube_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `Matrix.halfUnitCube κ` is Borel measurable whenever `κ` is countable. -/
theorem measurableSet_halfUnitCube (κ : Type*) [Countable κ] : MeasurableSet (halfUnitCube κ) := by
  rw [halfUnitCube_def]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- `Matrix.halfUnitCube κ` is symmetric about the origin. -/
theorem neg_mem_halfUnitCube {κ : Type*} {y : κ → ℝ} (hy : y ∈ halfUnitCube κ) :
    -y ∈ halfUnitCube κ :=
  mem_halfUnitCube_iff.mpr fun i ↦ by simpa using mem_halfUnitCube_iff.mp hy i

/-- The origin belongs to `Matrix.halfUnitCube κ`. -/
theorem zero_mem_halfUnitCube (κ : Type*) : (0 : κ → ℝ) ∈ halfUnitCube κ :=
  mem_halfUnitCube_iff.mpr fun _ ↦ by norm_num

/-- The centered unit cube `[-1/2, 1/2]^κ` has Lebesgue volume `1`. -/
@[simp]
theorem volume_halfUnitCube (κ : Type*) [Fintype κ] :
    volume (halfUnitCube κ) = 1 := by
  rw [halfUnitCube_eq_Icc, Real.volume_Icc_pi]
  norm_num

/-- The centered unit cube `[-1/2, 1/2]^κ` has real Lebesgue volume `1`. -/
@[simp]
theorem volume_real_halfUnitCube (κ : Type*) [Fintype κ] :
    volume.real (halfUnitCube κ) = 1 := by
  simp [measureReal_def]

end HalfUnitCube

/-! ## Full Column Rank, Gram Positivity, and Vaaler's Cube-Slicing Inequality -/

section RankAndGram

/-- Over a nontrivial commutative semiring satisfying the Orzech property, a matrix with finitely
many columns has rank equal to its column count if and only if its columns are linearly
independent. -/
theorem rank_eq_card_iff_linearIndependent_col {R κ ι : Type*} [CommSemiring R]
    [OrzechProperty R] [Nontrivial R] [Fintype ι] (A : Matrix κ ι R) :
    A.rank = Fintype.card ι ↔ LinearIndependent R A.col := by
  rw [← finrank_span_range_col, linearIndependent_iff_card_eq_finrank_span, Set.finrank, eq_comm]

private lemma gram_toLp_col {κ ι : Type*} [Fintype κ] (A : Matrix κ ι ℝ) :
    Matrix.gram ℝ (fun j : ι ↦ (WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ κ)) = Aᵀ * A := by
  ext i j
  rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
  simp [dotProduct, mul_comm]

private lemma linearIndependent_toLp_col {κ ι : Type*} {A : Matrix κ ι ℝ}
    (hA : LinearIndependent ℝ A.col) :
    LinearIndependent ℝ (fun j : ι ↦ (WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ κ)) :=
  hA.map' (WithLp.linearEquiv 2 ℝ (κ → ℝ)).symm.toLinearMap (LinearEquiv.ker _)

/-- If `A : Matrix κ ι ℝ` has linearly independent columns, then its Gram matrix `Aᵀ * A` has
strictly positive determinant. -/
theorem det_transpose_mul_pos {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {A : Matrix κ ι ℝ} (hA : LinearIndependent ℝ A.col) : 0 < (Aᵀ * A).det := by
  rw [← gram_toLp_col A]
  have hli : LinearIndependent ℝ (fun j : ι ↦ (WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ κ)) :=
    linearIndependent_toLp_col hA
  have hpd : (Matrix.gram ℝ (fun j : ι ↦ (WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ κ))).PosDef :=
    Matrix.posDef_gram_of_linearIndependent hli
  exact hpd.det_pos

/-- If `A : Matrix κ ι ℝ` has linearly independent columns, the linear preimage of
`Matrix.halfUnitCube κ` under `x ↦ A *ᵥ x` is compact. -/
theorem isCompact_preimage_halfUnitCube {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℝ}
    (hA : LinearIndependent ℝ A.col) :
    IsCompact {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} := by
  have hset : {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} = A.mulVecLin ⁻¹' halfUnitCube κ := by
    ext x
    rfl
  rw [hset]
  have hinj : LinearMap.ker A.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff.mpr hA)
  exact (A.mulVecLin.isClosedEmbedding_of_injective hinj).isCompact_preimage
    (isCompact_halfUnitCube κ)

end RankAndGram

section VaalerMatrix

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- **Vaaler's matrix cube-slicing inequality** in extended nonnegative reals: for any real matrix
`A : Matrix κ ι ℝ` with linearly independent columns,
`1 ≤ ENNReal.ofReal (Real.sqrt (Aᵀ * A).det) * volume {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ}`. -/
theorem one_le_ofReal_sqrt_det_transpose_mul_mul_volume_halfUnitCube {A : Matrix κ ι ℝ}
    (hA : LinearIndependent ℝ A.col) :
    1 ≤ ENNReal.ofReal (Real.sqrt (Aᵀ * A).det) *
      volume {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} := by
  let v : ι → EuclideanSpace ℝ κ := fun j ↦ WithLp.toLp 2 (A.col j)
  let V : Submodule ℝ (EuclideanSpace ℝ κ) := Submodule.span ℝ (Set.range v)
  have hv : LinearIndependent ℝ v := linearIndependent_toLp_col hA
  let bA : Basis ι ℝ V := Basis.span hv
  have hbA_apply (j : ι) : ((bA j : V) : EuclideanSpace ℝ κ) = WithLp.toLp 2 (A.col j) :=
    congrArg Subtype.val (Basis.span_apply hv j)
  have hgram : Matrix.gram ℝ bA = Aᵀ * A := by
    ext i j
    change inner ℝ ((bA i : V) : EuclideanSpace ℝ κ) ((bA j : V) : EuclideanSpace ℝ κ) =
      (Aᵀ * A) i j
    rw [hbA_apply i, hbA_apply j]
    simpa [Matrix.gram_apply] using congrFun (congrFun (gram_toLp_col A) i) j
  let S_V : Set V := {x : V | ∀ i, |(x : EuclideanSpace ℝ κ) i| ≤ 1 / 2}
  have hscale : {x : V | ∀ i, |(x : EuclideanSpace ℝ κ) i| ≤ 1} = (2 : ℝ) • S_V := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ two_ne_zero]
    simp only [mem_ofPred_eq, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_two, S_V]
    refine forall_congr' fun i ↦ ?_
    constructor <;> intro h <;> linarith
  have hslice : 2 ^ finrank ℝ V ≤ 2 ^ finrank ℝ V * volume S_V := by
    have h2 := V.two_pow_finrank_le_volume_setOf_forall_abs_le_one
    rwa [hscale, Measure.addHaar_smul, abs_of_nonneg (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat] at h2
  have hS_V_ge_one : 1 ≤ volume S_V := by
    have hpow_ne0 : (2 : ℝ≥0∞) ^ finrank ℝ V ≠ 0 := pow_ne_zero _ two_ne_zero
    have hpow_ne_top : (2 : ℝ≥0∞) ^ finrank ℝ V ≠ ⊤ :=
      ENNReal.pow_ne_top (by simp)
    exact (ENNReal.mul_le_mul_iff_right hpow_ne0 hpow_ne_top).mp (by simpa using hslice)
  have hequiv_symm (x : ι → ℝ) :
      ((bA.equivFun.symm x : V) : EuclideanSpace ℝ κ) = WithLp.toLp 2 (A *ᵥ x) := by
    rw [Basis.equivFun_symm_apply]
    simp only [Submodule.coe_sum, SetLike.val_smul, hbA_apply]
    ext i
    simp [mulVec, dotProduct, mul_comm]
  have himg : bA.equivFun '' S_V = {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} := by
    ext x
    rw [LinearEquiv.image_eq_preimage_symm]
    simp only [mem_preimage, mem_ofPred_eq, S_V, hequiv_symm, mem_halfUnitCube_iff]
  have hfund : bA.addHaar (ZSpan.fundamentalDomain bA) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped bA bA.addHaar), bA.addHaar_self]
  have hvol_S_V : volume S_V =
      ENNReal.ofReal (Real.sqrt (Aᵀ * A).det) *
        volume {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} := by
    calc
      volume S_V = (ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ bA).det) • bA.addHaar) S_V := by
        rw [← Module.Basis.volume_eq_smul_addHaar bA]
      _ = ENNReal.ofReal (Real.sqrt (Aᵀ * A).det) * bA.addHaar S_V := by
        simp [hgram]
      _ = ENNReal.ofReal (Real.sqrt (Aᵀ * A).det) *
            volume {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} := by
        rw [bA.addHaar_eq_measure_fundamentalDomain_mul_volume_image bA.addHaar S_V, hfund,
          one_mul, himg]
  exact hvol_S_V ▸ hS_V_ge_one

/-- **Vaaler's matrix cube-slicing inequality** in product form: for any real matrix
`A : Matrix κ ι ℝ` with linearly independent columns,
`1 ≤ Real.sqrt (Aᵀ * A).det * volume.real {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ}`. -/
theorem one_le_sqrt_det_transpose_mul_mul_volume_real_halfUnitCube {A : Matrix κ ι ℝ}
    (hA : LinearIndependent ℝ A.col) :
    1 ≤ Real.sqrt (Aᵀ * A).det * volume.real {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} := by
  have htop : volume {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} ≠ ⊤ :=
    (isCompact_preimage_halfUnitCube hA).measure_lt_top.ne
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop)
    (one_le_ofReal_sqrt_det_transpose_mul_mul_volume_halfUnitCube hA)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), measureReal_def]
    using hreal

/-- **Vaaler's matrix cube-slicing inequality**: for any real matrix `A : Matrix κ ι ℝ` with
linearly independent columns,
`1 / Real.sqrt (Aᵀ * A).det ≤ volume.real {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ}`. -/
theorem inv_sqrt_det_transpose_mul_le_volume_real_preimage_halfUnitCube {A : Matrix κ ι ℝ}
    (hA : LinearIndependent ℝ A.col) :
    1 / Real.sqrt (Aᵀ * A).det ≤ volume.real {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} := by
  have hpos : 0 < Real.sqrt (Aᵀ * A).det := Real.sqrt_pos.mpr (det_transpose_mul_pos hA)
  exact (div_le_iff₀' hpos).mpr
    (one_le_sqrt_det_transpose_mul_mul_volume_real_halfUnitCube hA)

/-- **Vaaler's matrix cube-slicing inequality** (full-column-rank hypothesis `A.rank = |ι|`):
`1 / Real.sqrt (Aᵀ * A).det ≤ volume.real {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ}`. -/
theorem inv_sqrt_det_transpose_mul_le_volume_real_preimage_halfUnitCube_of_rank_eq
    {A : Matrix κ ι ℝ} (hA : A.rank = Fintype.card ι) :
    1 / Real.sqrt (Aᵀ * A).det ≤ volume.real {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} :=
  inv_sqrt_det_transpose_mul_le_volume_real_preimage_halfUnitCube
    ((rank_eq_card_iff_linearIndependent_col A).mp hA)

/-- **Vaaler's matrix cube-slicing inequality** in Bochner indicator-integral form: for any real
matrix `A : Matrix κ ι ℝ` with linearly independent columns,
`1 / Real.sqrt (Aᵀ * A).det ≤ ∫ x : ι → ℝ, {x | A *ᵥ x ∈ halfUnitCube κ}.indicator (fun _ ↦ 1) x`.
-/
theorem inv_sqrt_det_transpose_mul_le_integral_indicator_halfUnitCube {A : Matrix κ ι ℝ}
    (hA : LinearIndependent ℝ A.col) :
    1 / Real.sqrt (Aᵀ * A).det ≤
      ∫ x : ι → ℝ, Set.indicator {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} (fun _ ↦ (1 : ℝ)) x := by
  have hmeas : MeasurableSet {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} :=
    (isCompact_preimage_halfUnitCube hA).measurableSet
  rw [integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one]
  exact inv_sqrt_det_transpose_mul_le_volume_real_preimage_halfUnitCube hA

/-- **Vaaler's matrix cube-slicing inequality** in Bochner indicator-integral form under
full-column-rank hypothesis `A.rank = |ι|`. -/
theorem inv_sqrt_det_transpose_mul_le_integral_indicator_halfUnitCube_of_rank_eq
    {A : Matrix κ ι ℝ} (hA : A.rank = Fintype.card ι) :
    1 / Real.sqrt (Aᵀ * A).det ≤
      ∫ x : ι → ℝ, Set.indicator {x : ι → ℝ | A *ᵥ x ∈ halfUnitCube κ} (fun _ ↦ (1 : ℝ)) x :=
  inv_sqrt_det_transpose_mul_le_integral_indicator_halfUnitCube
    ((rank_eq_card_iff_linearIndependent_col A).mp hA)

end VaalerMatrix

/-! ## Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Equality witness for Vaaler's matrix cube-slicing inequality on the `2 × 2` identity matrix:
`1` has linearly independent columns, `1 / Real.sqrt ((1ᵀ * 1).det) = 1`, and
`volume.real {x : Fin 2 → ℝ | 1 *ᵥ x ∈ halfUnitCube (Fin 2)} = 1`. -/
theorem vaaler_identity_fin_two_witness :
    LinearIndependent ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ).col ∧
      1 / Real.sqrt (((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1).det) = 1 ∧
      volume.real {x : Fin 2 → ℝ |
        (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x ∈ halfUnitCube (Fin 2)} = 1 := by
  have hli : LinearIndependent ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ).col :=
    linearIndependent_cols_of_det_ne_zero (by simp)
  have hpre : {x : Fin 2 → ℝ | (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x ∈ halfUnitCube (Fin 2)} =
      halfUnitCube (Fin 2) := by
    ext x
    simp
  refine ⟨hli, by simp, ?_⟩
  rw [hpre, volume_real_halfUnitCube]

/-- The `m × 1` all-ones column matrix `Matrix.of fun _ _ ↦ 1`, whose column is `[1, ..., 1]ᵀ`. -/
noncomputable def allOnesCol (m : ℕ) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `Matrix.allOnesCol`. -/
theorem allOnesCol_def (m : ℕ) :
    allOnesCol m = Matrix.of fun (_ : Fin m) (_ : Fin 1) ↦ (1 : ℝ) :=
  (rfl)

/-- Entry evaluation of `Matrix.allOnesCol`. -/
@[simp, grind =]
theorem allOnesCol_apply (m : ℕ) (i : Fin m) (j : Fin 1) :
    allOnesCol m i j = 1 :=
  (rfl)

/-- Strict inequality witness for Vaaler's matrix cube-slicing inequality on the `2 × 1` column
matrix `Matrix.allOnesCol 2` (`(1, 1)ᵀ`): its column is linearly independent,
`1 / Real.sqrt (((allOnesCol 2)ᵀ * allOnesCol 2).det) = 1 / Real.sqrt 2`, the preimage of
`halfUnitCube (Fin 2)` has real Lebesgue volume `1`, and `1 / Real.sqrt 2 < 1`. -/
theorem vaaler_strict_fin_two_witness :
    LinearIndependent ℝ (allOnesCol 2).col ∧
      1 / Real.sqrt (((allOnesCol 2)ᵀ * allOnesCol 2).det) = 1 / Real.sqrt 2 ∧
      volume.real {x : Fin 1 → ℝ | allOnesCol 2 *ᵥ x ∈ halfUnitCube (Fin 2)} = 1 ∧
      1 / Real.sqrt (((allOnesCol 2)ᵀ * allOnesCol 2).det) <
        volume.real {x : Fin 1 → ℝ | allOnesCol 2 *ᵥ x ∈ halfUnitCube (Fin 2)} := by
  have hli : LinearIndependent ℝ (allOnesCol 2).col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj := congrFun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col_apply,
      allOnesCol_apply, mul_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      at hj
    rwa [Fin.eq_zero j]
  have hdet : ((allOnesCol 2)ᵀ * allOnesCol 2).det = 2 := by
    have hmul : (allOnesCol 2)ᵀ * allOnesCol 2 = Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hmul, Matrix.det_fin_one]
    rfl
  have hpre :
      {x : Fin 1 → ℝ | allOnesCol 2 *ᵥ x ∈ halfUnitCube (Fin 2)} = halfUnitCube (Fin 1) := by
    ext x
    simp only [mem_ofPred_eq, mem_halfUnitCube_iff, mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, allOnesCol_apply, one_mul, Finset.sum_singleton]
    exact ⟨fun h j ↦ by rw [Fin.eq_zero j]; exact h 0, fun h _ ↦ h 0⟩
  have hvol : volume.real {x : Fin 1 → ℝ | allOnesCol 2 *ᵥ x ∈ halfUnitCube (Fin 2)} = 1 := by
    rw [hpre, volume_real_halfUnitCube]
  have hlt : 1 / Real.sqrt 2 < 1 := by
    have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
      simpa using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)
    rw [one_div]
    exact inv_lt_one_of_one_lt₀ h1lt2
  refine ⟨hli, by rw [hdet], hvol, ?_⟩
  rw [hdet, hvol]
  exact hlt

end Witnesses

end Matrix
