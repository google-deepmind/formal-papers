module

public import PaperLib.Geometry.MetricLieGroup.Milnor

/-!
# Quadratic Riemann Curvature, Einstein Tensor, and 3D Milnor-Basis Formulas

Algebraic four-tensor Riemann curvature $\mathrm{Rm}$, quadratic Riemann contraction
$\mathrm{Rm}^2$, scalar curvature $\mathrm{Scal}$, Einstein tensor $G = \mathrm{Ric} -
\frac{1}{2}\mathrm{Scal}\, g$, sectional curvature $K$, manifold bridge to left-invariant
Riemannian metrics in `TauCeti`, and exact three-dimensional Milnor-basis formulas including
Plücker biquadratic representations of the sectional curvature.

## Main declarations

* `LieAlgebra.metricRiemann4`, `LieAlgebra.metricRiemann4_swap_left`,
  `LieAlgebra.metricRiemann4_swap_right`, `LieAlgebra.metricRiemann4_swap_pairs`,
  `LieAlgebra.metricRiemann4_cyclic_eq_zero`, `LieAlgebra.map_metricRiemann4`.
* `LieAlgebra.metricQuadRiemann`, `LieAlgebra.metricQuadRiemann_eq_sum`,
  `LieAlgebra.metricQuadRiemann_symm`, `LieAlgebra.metricQuadRiemann_self_nonneg`,
  `LieAlgebra.metricQuadRiemann_self_eq_zero_iff`, `LieAlgebra.map_metricQuadRiemann`,
  `LieAlgebra.metricRicciBilin`, `LieAlgebra.metricQuadRiemannBilin`.
* `LieAlgebra.metricScalarCurv`, `LieAlgebra.metricScalarCurv_eq_sum`,
  `LieAlgebra.map_metricScalarCurv`, `LieAlgebra.metricEinstein`,
  `LieAlgebra.metricEinstein_symm`, `LieAlgebra.map_metricEinstein`,
  `LieAlgebra.metricEinsteinBilin`.
* `LieAlgebra.metricAreaForm`, `LieAlgebra.metricAreaForm_nonneg`,
  `LieAlgebra.metricAreaForm_orthonormal_eq_one`, `LieAlgebra.map_metricAreaForm`,
  `LieAlgebra.metricSectionalCurv`, `LieAlgebra.metricSectionalCurv_comm`,
  `LieAlgebra.metricSectionalCurv_of_orthonormal`, `LieAlgebra.map_metricSectionalCurv`.
* `CovariantDerivative.IsLeviCivitaConnection`:
  `quadRiemann_mulInvariantVectorField_eq_metricQuadRiemann`,
  `scalarCurvature_eq_metricScalarCurv`.
* `LieAlgebra.milnorSecCurv`, `LieAlgebra.milnorSecCurv_neg`, `LieAlgebra.milnorSecCurv_smul`,
  `LieAlgebra.milnorSecCurv_cyclic`, `LieAlgebra.milnorSecCurv_swap_one_two`.
* `LieAlgebra.IsMilnorBasis`: `metricSectionalNum_{one_two,two_zero,zero_one}_eq`,
  `metricSectionalCurv_{one_two,two_zero,zero_one}`, `metricRicci_diag`, `metricScalarCurv_eq`,
  `metricEinstein_eq_zero_of_ne`, `neg_metricEinstein_diag`, `neg_metricEinstein_apply`,
  `metricQuadRiemann_eq_zero_of_ne`, `metricQuadRiemann_diag`, `metricAreaForm_eq_plucker`,
  `metricSectionalNum_eq_plucker`, `forall_metricSectionalCurv_eq_iff`.
* `LieAlgebra.Milnor3`: `su2_metricQuadRiemann_diag`, `su2_metricQuadRiemann_ne_zero`,
  `flat_metricQuadRiemann_eq_zero`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace LieAlgebra

section BasisChange

private theorem sum_apply_mul_apply_eq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f g : W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W) (c : OrthonormalBasis κ ℝ W) :
    ∑ i, f (b i) * g (b i) = ∑ k, f (c k) * g (c k) := by
  classical
  have hb (i : ι) : b i = ∑ k, ⟪c k, b i⟫ • c k := (c.sum_repr' (b i)).symm
  have horth (k l : κ) : ∑ i, ⟪c k, b i⟫ * ⟪c l, b i⟫ = ⟪c k, c l⟫ := by
    simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner (c k) (c l)
  calc
    ∑ i, f (b i) * g (b i)
        = ∑ k, ∑ l, f (c k) * g (c l) * ∑ i, ⟪c k, b i⟫ * ⟪c l, b i⟫ := by
          trans ∑ i, (∑ k, ⟪c k, b i⟫ * f (c k)) * (∑ l, ⟪c l, b i⟫ * g (c l))
          · exact Finset.sum_congr rfl fun i _ ↦ by
              conv_lhs => rw [hb i]
              simp only [map_sum, map_smul, smul_eq_mul]
          · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm.trans
              (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring)
    _ = ∑ k, f (c k) * g (c k) := by
          simp only [horth, orthonormal_iff_ite.mp c.orthonormal, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end BasisChange

section AreaForm

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- Squared parallelogram area form $A(X, Y) = \|X\|^2 \|Y\|^2 - \langle X, Y \rangle^2$ on a real
inner product space. -/
def metricAreaForm (X Y : L) : ℝ := ‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫ ^ 2

/-- Definitional unfolding of `LieAlgebra.metricAreaForm`. -/
theorem metricAreaForm_def (X Y : L) :
    metricAreaForm X Y = ‖X‖ ^ 2 * ‖Y‖ ^ 2 - ⟪X, Y⟫ ^ 2 := rfl

/-- Symmetry of the squared parallelogram area form. -/
theorem metricAreaForm_comm (X Y : L) : metricAreaForm X Y = metricAreaForm Y X := by
  rw [metricAreaForm_def, metricAreaForm_def, mul_comm (‖X‖ ^ 2), real_inner_comm]

/-- Nonnegativity of `metricAreaForm` by Cauchy--Schwarz. -/
theorem metricAreaForm_nonneg (X Y : L) : 0 ≤ metricAreaForm X Y := by
  rw [metricAreaForm_def]
  have hsq : ⟪X, Y⟫ ^ 2 ≤ (‖X‖ * ‖Y‖) ^ 2 := by
    rw [← sq_abs ⟪X, Y⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm X Y) 2
  nlinarith [mul_pow ‖X‖ ‖Y‖ 2]

/-- On an orthonormal pair of vectors, `metricAreaForm X Y = 1`. -/
theorem metricAreaForm_orthonormal_eq_one {X Y : L} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hXY : ⟪X, Y⟫ = 0) : metricAreaForm X Y = 1 := by
  rw [metricAreaForm_def, hX, hY, hXY]; norm_num

/-- Invariance of `metricAreaForm` under linear isometry equivalences. -/
theorem map_metricAreaForm {L₂ : Type*} [NormedAddCommGroup L₂] [InnerProductSpace ℝ L₂]
    (e : L ≃ₗᵢ[ℝ] L₂) (X Y : L) : metricAreaForm (e X) (e Y) = metricAreaForm X Y := by
  rw [metricAreaForm_def, metricAreaForm_def, e.norm_map, e.norm_map, e.inner_map_map]

end AreaForm

section MetricLieAlgebra

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- Equivariance of `metricCurvature` under isometric Lie algebra equivalences. -/
theorem map_metricCurvature {L₂ : Type*} [PaperLib.NormedLieRing L₂] [InnerProductLieAlgebra ℝ L₂]
    [FiniteDimensional ℝ L₂] (e : L ≃ₗᵢ[ℝ] L₂) (he : ∀ X Y, e ⁅X, Y⁆ = ⁅e X, e Y⁆)
    (X Y Z : L) : e (metricCurvature X Y Z) = metricCurvature (e X) (e Y) (e Z) := by
  simp only [metricCurvature_def, map_sub, map_metricLeviCivita e he, he]

/-- The algebraic Riemann $(0, 4)$ curvature tensor
$\mathrm{Rm}(X, Y, Z, W) = \langle R(X, Y) Z, W \rangle$. -/
def metricRiemann4 (X Y Z W : L) : ℝ := ⟪metricCurvature X Y Z, W⟫

/-- Definitional unfolding of `LieAlgebra.metricRiemann4`. -/
theorem metricRiemann4_def (X Y Z W : L) :
    metricRiemann4 X Y Z W = ⟪metricCurvature X Y Z, W⟫ := rfl

/-- Antisymmetry of `metricRiemann4` in the first two slots. -/
theorem metricRiemann4_swap_left (X Y Z W : L) :
    metricRiemann4 X Y Z W = -metricRiemann4 Y X Z W := by
  rw [metricRiemann4_def, metricRiemann4_def, metricCurvature_swap X Y, inner_neg_left]

/-- Antisymmetry of `metricRiemann4` in the last two slots. -/
theorem metricRiemann4_swap_right (X Y Z W : L) :
    metricRiemann4 X Y Z W = -metricRiemann4 X Y W Z :=
  inner_metricCurvature_swap_right X Y Z W

/-- Pair-interchange symmetry of `metricRiemann4`. -/
theorem metricRiemann4_swap_pairs (X Y Z W : L) :
    metricRiemann4 X Y Z W = metricRiemann4 Z W X Y :=
  inner_metricCurvature_swap_pairs X Y Z W

/-- First Bianchi identity for `metricRiemann4`. -/
theorem metricRiemann4_cyclic_eq_zero (X Y Z W : L) :
    metricRiemann4 X Y Z W + metricRiemann4 Y Z X W + metricRiemann4 Z X Y W = 0 := by
  simpa only [metricRiemann4_def, inner_add_left, inner_zero_left] using
    congrArg (fun q ↦ ⟪q, W⟫) (metricCurvature_cyclic_eq_zero X Y Z)

/-- Invariance of `metricRiemann4` under isometric Lie algebra equivalences. -/
theorem map_metricRiemann4 {L₂ : Type*} [PaperLib.NormedLieRing L₂] [InnerProductLieAlgebra ℝ L₂]
    [FiniteDimensional ℝ L₂] (e : L ≃ₗᵢ[ℝ] L₂) (he : ∀ X Y, e ⁅X, Y⁆ = ⁅e X, e Y⁆)
    (X Y Z W : L) : metricRiemann4 (e X) (e Y) (e Z) (e W) = metricRiemann4 X Y Z W := by
  rw [metricRiemann4_def, metricRiemann4_def, ← map_metricCurvature e he, e.inner_map_map]

@[simp] theorem metricRiemann4_self_left (X Z W : L) : metricRiemann4 X X Z W = 0 := by
  rw [metricRiemann4_def, metricCurvature_self, inner_zero_left]

@[simp] theorem metricRiemann4_self_right (X Y Z : L) : metricRiemann4 X Y Z Z = 0 := by
  rw [metricRiemann4_swap_pairs, metricRiemann4_self_left]

@[simp] theorem metricRiemann4_add_first (X₁ X₂ Y Z W : L) :
    metricRiemann4 (X₁ + X₂) Y Z W = metricRiemann4 X₁ Y Z W + metricRiemann4 X₂ Y Z W := by
  rw [metricRiemann4_def, metricCurvature_add_first, inner_add_left,
    metricRiemann4_def, metricRiemann4_def]

@[simp] theorem metricRiemann4_smul_first (c : ℝ) (X Y Z W : L) :
    metricRiemann4 (c • X) Y Z W = c * metricRiemann4 X Y Z W := by
  rw [metricRiemann4_def, metricCurvature_smul_first, real_inner_smul_left, metricRiemann4_def]

@[simp] theorem metricRiemann4_add_second (X Y₁ Y₂ Z W : L) :
    metricRiemann4 X (Y₁ + Y₂) Z W = metricRiemann4 X Y₁ Z W + metricRiemann4 X Y₂ Z W := by
  rw [metricRiemann4_swap_left X (Y₁ + Y₂), metricRiemann4_add_first, neg_add,
    ← metricRiemann4_swap_left X Y₁, ← metricRiemann4_swap_left X Y₂]

@[simp] theorem metricRiemann4_smul_second (c : ℝ) (X Y Z W : L) :
    metricRiemann4 X (c • Y) Z W = c * metricRiemann4 X Y Z W := by
  rw [metricRiemann4_swap_left X (c • Y), metricRiemann4_smul_first, ← mul_neg,
    ← metricRiemann4_swap_left X Y]

@[simp] theorem metricRiemann4_add_third (X Y Z₁ Z₂ W : L) :
    metricRiemann4 X Y (Z₁ + Z₂) W = metricRiemann4 X Y Z₁ W + metricRiemann4 X Y Z₂ W := by
  rw [metricRiemann4_swap_pairs X Y (Z₁ + Z₂), metricRiemann4_add_first,
    metricRiemann4_swap_pairs Z₁ W, metricRiemann4_swap_pairs Z₂ W]

@[simp] theorem metricRiemann4_smul_third (c : ℝ) (X Y Z W : L) :
    metricRiemann4 X Y (c • Z) W = c * metricRiemann4 X Y Z W := by
  rw [metricRiemann4_swap_pairs, metricRiemann4_smul_first, metricRiemann4_swap_pairs]

@[simp] theorem metricRiemann4_add_fourth (X Y Z W₁ W₂ : L) :
    metricRiemann4 X Y Z (W₁ + W₂) = metricRiemann4 X Y Z W₁ + metricRiemann4 X Y Z W₂ := by
  rw [metricRiemann4_def, inner_add_right, metricRiemann4_def, metricRiemann4_def]

@[simp] theorem metricRiemann4_smul_fourth (c : ℝ) (X Y Z W : L) :
    metricRiemann4 X Y Z (c • W) = c * metricRiemann4 X Y Z W := by
  rw [metricRiemann4_def, real_inner_smul_right, metricRiemann4_def]

/-- Algebraic sectional curvature $K(X, Y) = \langle R(X, Y) Y, X \rangle / A(X, Y)$ of a
finite-dimensional real metric Lie algebra, meaningful when `metricAreaForm X Y ≠ 0`. -/
def metricSectionalCurv (X Y : L) : ℝ := metricSectionalNum X Y / metricAreaForm X Y

/-- Definitional unfolding of `LieAlgebra.metricSectionalCurv`. -/
theorem metricSectionalCurv_def (X Y : L) :
    metricSectionalCurv X Y = metricSectionalNum X Y / metricAreaForm X Y := rfl

/-- Symmetry of algebraic sectional curvature in its two spanning vectors. -/
theorem metricSectionalCurv_comm (X Y : L) :
    metricSectionalCurv X Y = metricSectionalCurv Y X := by
  rw [metricSectionalCurv_def, metricSectionalCurv_def, metricSectionalNum_comm,
    metricAreaForm_comm]

/-- On an orthonormal pair of vectors, sectional curvature equals `metricSectionalNum`. -/
theorem metricSectionalCurv_of_orthonormal {X Y : L} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1)
    (hXY : ⟪X, Y⟫ = 0) : metricSectionalCurv X Y = metricSectionalNum X Y := by
  rw [metricSectionalCurv_def, metricAreaForm_orthonormal_eq_one hX hY hXY, div_one]

/-- Invariance of `metricSectionalCurv` under isometric Lie algebra equivalences. -/
theorem map_metricSectionalCurv {L₂ : Type*} [PaperLib.NormedLieRing L₂]
    [InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂] (e : L ≃ₗᵢ[ℝ] L₂)
    (he : ∀ X Y, e ⁅X, Y⁆ = ⁅e X, e Y⁆) (X Y : L) :
    metricSectionalCurv (e X) (e Y) = metricSectionalCurv X Y := by
  rw [metricSectionalCurv_def, metricSectionalCurv_def, metricSectionalNum_def,
    metricSectionalNum_def, ← metricRiemann4_def, ← metricRiemann4_def,
    map_metricRiemann4 e he, map_metricAreaForm e]

/-! ### Ricci Bilinear Form, Scalar Curvature, and Einstein Tensor -/

@[simp] theorem metricRicci_add_left (X₁ X₂ Y : L) :
    metricRicci (X₁ + X₂) Y = metricRicci X₁ Y + metricRicci X₂ Y := by
  let b := stdOrthonormalBasis ℝ L
  rw [metricRicci_eq_sum_inner b, metricRicci_eq_sum_inner b, metricRicci_eq_sum_inner b,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (metricCurvature (b i) (X₁ + X₂) Y),
    real_inner_comm (metricCurvature (b i) X₁ Y), real_inner_comm (metricCurvature (b i) X₂ Y)]
  exact metricRiemann4_add_second (b i) X₁ X₂ Y (b i)

@[simp] theorem metricRicci_smul_left (c : ℝ) (X Y : L) :
    metricRicci (c • X) Y = c * metricRicci X Y := by
  let b := stdOrthonormalBasis ℝ L
  rw [metricRicci_eq_sum_inner b, metricRicci_eq_sum_inner b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (metricCurvature (b i) (c • X) Y),
    real_inner_comm (metricCurvature (b i) X Y)]
  exact metricRiemann4_smul_second c (b i) X Y (b i)

@[simp] theorem metricRicci_add_right (X Y₁ Y₂ : L) :
    metricRicci X (Y₁ + Y₂) = metricRicci X Y₁ + metricRicci X Y₂ := by
  rw [metricRicci_symm X (Y₁ + Y₂), metricRicci_add_left, metricRicci_symm Y₁ X,
    metricRicci_symm Y₂ X]

@[simp] theorem metricRicci_smul_right (c : ℝ) (X Y : L) :
    metricRicci X (c • Y) = c * metricRicci X Y := by
  rw [metricRicci_symm X (c • Y), metricRicci_smul_left, metricRicci_symm Y X]

/-- Invariance of `metricRicci` under isometric Lie algebra equivalences. -/
theorem map_metricRicci {L₂ : Type*} [PaperLib.NormedLieRing L₂] [InnerProductLieAlgebra ℝ L₂]
    [FiniteDimensional ℝ L₂] (e : L ≃ₗᵢ[ℝ] L₂) (he : ∀ X Y, e ⁅X, Y⁆ = ⁅e X, e Y⁆)
    (X Y : L) : metricRicci (e X) (e Y) = metricRicci X Y := by
  let b := stdOrthonormalBasis ℝ L
  rw [metricRicci_eq_sum_inner (b.map e), metricRicci_eq_sum_inner b]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [OrthonormalBasis.map_apply, ← map_metricCurvature e he, e.inner_map_map]

/-- The algebraic Ricci curvature bundled as a `LinearMap.BilinForm ℝ L`. -/
def metricRicciBilin : LinearMap.BilinForm ℝ L :=
  LinearMap.mk₂ ℝ metricRicci metricRicci_add_left metricRicci_smul_left
    metricRicci_add_right metricRicci_smul_right

/-- Definitional unfolding of `LieAlgebra.metricRicciBilin`. -/
theorem metricRicciBilin_def :
    metricRicciBilin (L := L) = LinearMap.mk₂ ℝ metricRicci metricRicci_add_left
      metricRicci_smul_left metricRicci_add_right metricRicci_smul_right := rfl

@[simp, grind =] theorem metricRicciBilin_apply (X Y : L) :
    metricRicciBilin X Y = metricRicci X Y := rfl

end MetricLieAlgebra

/-- The algebraic scalar curvature $\mathrm{Scal}(L) = \sum_i \mathrm{Ric}(e_i, e_i)$ of a
finite-dimensional real metric Lie algebra, independent of the orthonormal basis
(`metricScalarCurv_eq_sum`). -/
def metricScalarCurv (L : Type*) [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] : ℝ :=
  ∑ i, metricRicci (stdOrthonormalBasis ℝ L i) (stdOrthonormalBasis ℝ L i)

section MetricLieAlgebraCurv

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- Definitional unfolding of `LieAlgebra.metricScalarCurv`. -/
theorem metricScalarCurv_def :
    metricScalarCurv L =
      ∑ i, metricRicci (stdOrthonormalBasis ℝ L i) (stdOrthonormalBasis ℝ L i) := rfl

/-- Orthonormal-basis trace formula for `metricScalarCurv`. -/
theorem metricScalarCurv_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ L) :
    metricScalarCurv L = ∑ i, metricRicci (b i) (b i) :=
  (LinearMap.BilinMap.metricTrace_eq_sum (metricRicciBilin (L := L))
    (stdOrthonormalBasis ℝ L)).symm.trans (LinearMap.BilinMap.metricTrace_eq_sum _ b)

/-- Invariance of `metricScalarCurv` under isometric Lie algebra equivalences. -/
theorem map_metricScalarCurv {L₂ : Type*} [PaperLib.NormedLieRing L₂]
    [InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂] (e : L ≃ₗᵢ[ℝ] L₂)
    (he : ∀ X Y, e ⁅X, Y⁆ = ⁅e X, e Y⁆) : metricScalarCurv L₂ = metricScalarCurv L := by
  let b := stdOrthonormalBasis ℝ L
  rw [metricScalarCurv_eq_sum (b.map e), metricScalarCurv_eq_sum b]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [OrthonormalBasis.map_apply, map_metricRicci e he]

/-- The algebraic Einstein tensor $G(X, Y) = \mathrm{Ric}(X, Y) -
\frac{\mathrm{Scal}(L)}{2} \langle X, Y \rangle$. -/
def metricEinstein (X Y : L) : ℝ := metricRicci X Y - (metricScalarCurv L / 2) * ⟪X, Y⟫

/-- Definitional unfolding of `LieAlgebra.metricEinstein`. -/
theorem metricEinstein_def (X Y : L) :
    metricEinstein X Y = metricRicci X Y - (metricScalarCurv L / 2) * ⟪X, Y⟫ := rfl

/-- Symmetry of the algebraic Einstein tensor. -/
theorem metricEinstein_symm (X Y : L) : metricEinstein X Y = metricEinstein Y X := by
  rw [metricEinstein_def, metricEinstein_def, metricRicci_symm, real_inner_comm]

@[simp] theorem metricEinstein_add_left (X₁ X₂ Y : L) :
    metricEinstein (X₁ + X₂) Y = metricEinstein X₁ Y + metricEinstein X₂ Y := by
  simp only [metricEinstein_def, metricRicci_add_left, inner_add_left]; ring

@[simp] theorem metricEinstein_smul_left (c : ℝ) (X Y : L) :
    metricEinstein (c • X) Y = c * metricEinstein X Y := by
  simp only [metricEinstein_def, metricRicci_smul_left, real_inner_smul_left]; ring

@[simp] theorem metricEinstein_add_right (X Y₁ Y₂ : L) :
    metricEinstein X (Y₁ + Y₂) = metricEinstein X Y₁ + metricEinstein X Y₂ := by
  simp only [metricEinstein_def, metricRicci_add_right, inner_add_right]; ring

@[simp] theorem metricEinstein_smul_right (c : ℝ) (X Y : L) :
    metricEinstein X (c • Y) = c * metricEinstein X Y := by
  simp only [metricEinstein_def, metricRicci_smul_right, real_inner_smul_right]; ring

/-- Invariance of `metricEinstein` under isometric Lie algebra equivalences. -/
theorem map_metricEinstein {L₂ : Type*} [PaperLib.NormedLieRing L₂] [InnerProductLieAlgebra ℝ L₂]
    [FiniteDimensional ℝ L₂] (e : L ≃ₗᵢ[ℝ] L₂) (he : ∀ X Y, e ⁅X, Y⁆ = ⁅e X, e Y⁆)
    (X Y : L) : metricEinstein (e X) (e Y) = metricEinstein X Y := by
  rw [metricEinstein_def, metricEinstein_def, map_metricRicci e he, map_metricScalarCurv e he,
    e.inner_map_map]

/-- The algebraic Einstein tensor bundled as a `LinearMap.BilinForm ℝ L`. -/
def metricEinsteinBilin : LinearMap.BilinForm ℝ L :=
  LinearMap.mk₂ ℝ metricEinstein metricEinstein_add_left metricEinstein_smul_left
    metricEinstein_add_right metricEinstein_smul_right

/-- Definitional unfolding of `LieAlgebra.metricEinsteinBilin`. -/
theorem metricEinsteinBilin_def :
    metricEinsteinBilin (L := L) = LinearMap.mk₂ ℝ metricEinstein metricEinstein_add_left
      metricEinstein_smul_left metricEinstein_add_right metricEinstein_smul_right := rfl

@[simp, grind =] theorem metricEinsteinBilin_apply (X Y : L) :
    metricEinsteinBilin X Y = metricEinstein X Y := rfl

/-! ### Quadratic Riemann Contraction $\mathrm{Rm}^2$ -/

/-- The quadratic Riemann contraction
$\mathrm{Rm}^2(X, Y) = \sum_{i, j, k} \mathrm{Rm}(X, e_i, e_j, e_k)\,\mathrm{Rm}(Y, e_i, e_j, e_k)$,
independent of the orthonormal basis (`metricQuadRiemann_eq_sum`). -/
def metricQuadRiemann (X Y : L) : ℝ :=
  ∑ i, ∑ j, ∑ k,
    metricRiemann4 X (stdOrthonormalBasis ℝ L i) (stdOrthonormalBasis ℝ L j)
      (stdOrthonormalBasis ℝ L k) *
    metricRiemann4 Y (stdOrthonormalBasis ℝ L i) (stdOrthonormalBasis ℝ L j)
      (stdOrthonormalBasis ℝ L k)

/-- Definitional unfolding of `LieAlgebra.metricQuadRiemann`. -/
theorem metricQuadRiemann_def (X Y : L) :
    metricQuadRiemann X Y =
      ∑ i, ∑ j, ∑ k,
        metricRiemann4 X (stdOrthonormalBasis ℝ L i) (stdOrthonormalBasis ℝ L j)
          (stdOrthonormalBasis ℝ L k) *
        metricRiemann4 Y (stdOrthonormalBasis ℝ L i) (stdOrthonormalBasis ℝ L j)
          (stdOrthonormalBasis ℝ L k) := rfl

private def riemann4Fourth (X Y Z : L) : L →ₗ[ℝ] ℝ :=
  { toFun := fun W ↦ metricRiemann4 X Y Z W
    map_add' := metricRiemann4_add_fourth X Y Z
    map_smul' := fun c W ↦ by
      simp only [metricRiemann4_smul_fourth, RingHom.id_apply, smul_eq_mul] }

private def riemann4Third (X Y W : L) : L →ₗ[ℝ] ℝ :=
  { toFun := fun Z ↦ metricRiemann4 X Y Z W
    map_add' := fun Z₁ Z₂ ↦ metricRiemann4_add_third X Y Z₁ Z₂ W
    map_smul' := fun c Z ↦ by
      simp only [metricRiemann4_smul_third, RingHom.id_apply, smul_eq_mul] }

private def riemann4Second (X Z W : L) : L →ₗ[ℝ] ℝ :=
  { toFun := fun Y ↦ metricRiemann4 X Y Z W
    map_add' := fun Y₁ Y₂ ↦ metricRiemann4_add_second X Y₁ Y₂ Z W
    map_smul' := fun c Y ↦ by
      simp only [metricRiemann4_smul_second, RingHom.id_apply, smul_eq_mul] }

/-- Basis-independence of the quadratic Riemann contraction `metricQuadRiemann`. -/
theorem metricQuadRiemann_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ L) (X Y : L) :
    metricQuadRiemann X Y =
      ∑ i, ∑ j, ∑ k,
        metricRiemann4 X (b i) (b j) (b k) * metricRiemann4 Y (b i) (b j) (b k) := by
  let e := stdOrthonormalBasis ℝ L
  calc
    metricQuadRiemann X Y
        = ∑ i, ∑ j, ∑ k, metricRiemann4 X (e i) (e j) (b k) *
            metricRiemann4 Y (e i) (e j) (b k) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            sum_apply_mul_apply_eq (riemann4Fourth X (e i) (e j))
              (riemann4Fourth Y (e i) (e j)) e b
    _ = ∑ i, ∑ j, ∑ k, metricRiemann4 X (e i) (b j) (b k) *
            metricRiemann4 Y (e i) (b j) (b k) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans
            ((Finset.sum_congr rfl fun k _ ↦ sum_apply_mul_apply_eq (riemann4Third X (e i) (b k))
              (riemann4Third Y (e i) (b k)) e b).trans Finset.sum_comm)
    _ = ∑ i, ∑ j, ∑ k, metricRiemann4 X (b i) (b j) (b k) *
            metricRiemann4 Y (b i) (b j) (b k) := by
          refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_comm)
          exact Finset.sum_comm.trans ((Finset.sum_congr rfl fun k _ ↦
            sum_apply_mul_apply_eq (riemann4Second X (b j) (b k))
              (riemann4Second Y (b j) (b k)) e b).trans Finset.sum_comm)

/-- Symmetry of the quadratic Riemann contraction. -/
theorem metricQuadRiemann_symm (X Y : L) : metricQuadRiemann X Y = metricQuadRiemann Y X :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Positive semidefiniteness of `metricQuadRiemann` on the diagonal. -/
theorem metricQuadRiemann_self_nonneg (X : L) : 0 ≤ metricQuadRiemann X X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_self_nonneg _

/-- Vanishing of `metricQuadRiemann X X` characterizes vanishing of `metricRiemann4 X`. -/
theorem metricQuadRiemann_self_eq_zero_iff (X : L) :
    metricQuadRiemann X X = 0 ↔ ∀ Y Z W : L, metricRiemann4 X Y Z W = 0 := by
  let b := stdOrthonormalBasis ℝ L
  refine ⟨fun h Y Z W ↦ ?_, fun h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ by rw [h, zero_mul]⟩
  rw [metricQuadRiemann_eq_sum b] at h
  have hijk : ∀ i j k, metricRiemann4 X (b i) (b j) (b k) = 0 := fun i j k ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).mp h i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_self_nonneg _).mp hi j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      mul_self_nonneg _).mp hij k (Finset.mem_univ k))
  have hlin (f : L →ₗ[ℝ] ℝ) (hf : ∀ i, f (b i) = 0) (v : L) : f v = 0 := by
    rw [← b.sum_repr' v, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, smul_eq_mul, hf i, mul_zero]
  exact hlin (riemann4Second X Z W) (fun i ↦ hlin (riemann4Third X (b i) W)
    (fun j ↦ hlin (riemann4Fourth X (b i) (b j)) (hijk i j) W) Z) Y

@[simp] theorem metricQuadRiemann_add_left (X₁ X₂ Y : L) :
    metricQuadRiemann (X₁ + X₂) Y = metricQuadRiemann X₁ Y + metricQuadRiemann X₂ Y := by
  simp only [metricQuadRiemann_def, metricRiemann4_add_first, add_mul, Finset.sum_add_distrib]

@[simp] theorem metricQuadRiemann_add_right (X Y₁ Y₂ : L) :
    metricQuadRiemann X (Y₁ + Y₂) = metricQuadRiemann X Y₁ + metricQuadRiemann X Y₂ := by
  rw [metricQuadRiemann_symm X (Y₁ + Y₂), metricQuadRiemann_add_left,
    metricQuadRiemann_symm Y₁ X, metricQuadRiemann_symm Y₂ X]

@[simp] theorem metricQuadRiemann_smul_left (c : ℝ) (X Y : L) :
    metricQuadRiemann (c • X) Y = c * metricQuadRiemann X Y := by
  simp only [metricQuadRiemann_def, metricRiemann4_smul_first, mul_assoc, Finset.mul_sum]

@[simp] theorem metricQuadRiemann_smul_right (c : ℝ) (X Y : L) :
    metricQuadRiemann X (c • Y) = c * metricQuadRiemann X Y := by
  rw [metricQuadRiemann_symm X (c • Y), metricQuadRiemann_smul_left, metricQuadRiemann_symm Y X]

@[simp] theorem metricQuadRiemann_zero_left (Y : L) : metricQuadRiemann (0 : L) Y = 0 := by
  simpa only [zero_smul, zero_mul] using metricQuadRiemann_smul_left (0 : ℝ) (0 : L) Y

@[simp] theorem metricQuadRiemann_zero_right (X : L) : metricQuadRiemann X (0 : L) = 0 := by
  rw [metricQuadRiemann_symm, metricQuadRiemann_zero_left]

/-- Invariance of `metricQuadRiemann` under isometric Lie algebra equivalences. -/
theorem map_metricQuadRiemann {L₂ : Type*} [PaperLib.NormedLieRing L₂]
    [InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂] (e : L ≃ₗᵢ[ℝ] L₂)
    (he : ∀ X Y, e ⁅X, Y⁆ = ⁅e X, e Y⁆) (X Y : L) :
    metricQuadRiemann (e X) (e Y) = metricQuadRiemann X Y := by
  let b := stdOrthonormalBasis ℝ L
  rw [metricQuadRiemann_eq_sum (b.map e), metricQuadRiemann_eq_sum b]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [OrthonormalBasis.map_apply, map_metricRiemann4 e he]

/-- The quadratic Riemann contraction bundled as a `LinearMap.BilinForm ℝ L`. -/
def metricQuadRiemannBilin : LinearMap.BilinForm ℝ L :=
  LinearMap.mk₂ ℝ metricQuadRiemann metricQuadRiemann_add_left metricQuadRiemann_smul_left
    metricQuadRiemann_add_right metricQuadRiemann_smul_right

/-- Definitional unfolding of `LieAlgebra.metricQuadRiemannBilin`. -/
theorem metricQuadRiemannBilin_def :
    metricQuadRiemannBilin (L := L) = LinearMap.mk₂ ℝ metricQuadRiemann
      metricQuadRiemann_add_left metricQuadRiemann_smul_left metricQuadRiemann_add_right
      metricQuadRiemann_smul_right := rfl

@[simp, grind =] theorem metricQuadRiemannBilin_apply (X Y : L) :
    metricQuadRiemannBilin X Y = metricQuadRiemann X Y := rfl

end MetricLieAlgebraCurv

end LieAlgebra

/-! ### Manifold Bridge to Left-Invariant Riemannian Metrics in `TauCeti` -/

open Bundle Manifold VectorField
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace CovariantDerivative.IsLeviCivitaConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

section QuadraticCurvatureBridge

variable [LieGroup I ∞ G] [T2Space G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]
  {cov : CovariantDerivative I E (fun g : G ↦ TangentSpace I g)}
  [ContMDiffCovariantDerivative cov ∞]

private def mulInvariantLinearIsometryEquiv
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (g : G) : TangentSpace I (1 : G) ≃ₗᵢ[ℝ] TangentSpace I g :=
  ({ toFun := fun u ↦ mulInvariantVectorField u g
     map_add' := fun u v ↦ by
       simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_add]; rfl
     map_smul' := fun c u ↦ by
       simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_smul, RingHom.id_apply]; rfl
     invFun := fun v ↦ mfderiv I I (g⁻¹ * ·) g v
     left_inv := fun u ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField u g
     right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v } :
    TangentSpace I (1 : G) ≃ₗ[ℝ] TangentSpace I g).isometryOfInner fun u v ↦ hL g u v

/-- On a smooth finite-dimensional real Lie group with a left-invariant Riemannian metric, the
pointwise quadratic Riemann contraction on left-invariant vector fields in any orthonormal basis
agrees with `LieAlgebra.metricQuadRiemann`. -/
theorem quadRiemann_mulInvariantVectorField_eq_metricQuadRiemann
    (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    {ι : Type*} [Fintype ι] (g : G) (b : OrthonormalBasis ι ℝ (TangentSpace I g))
    (a c : TangentSpace I (1 : G)) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    ∑ i, ∑ j, ∑ k,
        ⟪cov.curvatureTensor g (mulInvariantVectorField a g) (b i) (b j), b k⟫ *
        ⟪cov.curvatureTensor g (mulInvariantVectorField c g) (b i) (b j), b k⟫ =
      LieAlgebra.metricQuadRiemann a c := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  let eIso := mulInvariantLinearIsometryEquiv (I := I) hL g
  let b₁ : OrthonormalBasis ι ℝ (TangentSpace I (1 : G)) := b.map eIso.symm
  have hb (i : ι) : b i = mulInvariantVectorField (b₁ i) g := by
    change b i = eIso (eIso.symm (b i)); rw [eIso.apply_symm_apply]
  dsimp only
  rw [LieAlgebra.metricQuadRiemann_eq_sum b₁]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hb i, hb j, hb k, hcov.curvatureTensor_mulInvariantVectorField_eq_metricCurvature hL,
    hcov.curvatureTensor_mulInvariantVectorField_eq_metricCurvature hL, hL, hL,
    LieAlgebra.metricRiemann4_def, LieAlgebra.metricRiemann4_def]

/-- On a smooth finite-dimensional real Lie group with a left-invariant Riemannian metric, the
scalar curvature is constant and equals `LieAlgebra.metricScalarCurv`. -/
theorem scalarCurvature_eq_metricScalarCurv (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a g, mulInvariantVectorField b g⟫ = ⟪a, b⟫)
    (g : G) :
    let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
    let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
    have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
    cov.scalarCurvature g = LieAlgebra.metricScalarCurv (TangentSpace I (1 : G)) := by
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  let eIso := mulInvariantLinearIsometryEquiv (I := I) hL g
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I (1 : G))
  dsimp only
  rw [cov.scalarCurvature_eq_sum g (b₀.map eIso), LieAlgebra.metricScalarCurv_eq_sum b₀]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change cov.ricciTensor g (mulInvariantVectorField (b₀ i) g)
      (mulInvariantVectorField (b₀ i) g) = LieAlgebra.metricRicci (b₀ i) (b₀ i)
  exact hcov.ricciTensor_mulInvariantVectorField_eq_metricRicci hL (b₀ i) (b₀ i) g

end QuadraticCurvatureBridge

end CovariantDerivative.IsLeviCivitaConnection

/-! ### Exact 3D Milnor-Basis Curvature Formulas and Plücker Identities -/

namespace LieAlgebra

section MilnorSecCurv

/-- Principal sectional curvature $K_i = K(e_{i+1}, e_{i+2})$ of a 3D unimodular metric Lie algebra
with Milnor structure constants $a = (a_0, a_1, a_2)$:
$$K_i = \frac{(a_{i+1} - a_{i+2})^2 - 3 a_i^2 + 2 a_i a_{i+1} + 2 a_i a_{i+2}}{4}.$$ -/
def milnorSecCurv (a : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ((a (i + 1) - a (i + 2)) ^ 2 - 3 * a i ^ 2 + 2 * a i * a (i + 1) + 2 * a i * a (i + 2)) / 4

/-- Definitional unfolding of `LieAlgebra.milnorSecCurv`. -/
theorem milnorSecCurv_def (a : Fin 3 → ℝ) (i : Fin 3) :
    milnorSecCurv a i = ((a (i + 1) - a (i + 2)) ^ 2 - 3 * a i ^ 2 + 2 * a i * a (i + 1) +
      2 * a i * a (i + 2)) / 4 := rfl

@[simp, grind =] theorem milnorSecCurv_zero (a : Fin 3 → ℝ) :
    milnorSecCurv a 0 = ((a 1 - a 2) ^ 2 - 3 * a 0 ^ 2 + 2 * a 0 * a 1 + 2 * a 0 * a 2) / 4 := rfl

@[simp, grind =] theorem milnorSecCurv_one (a : Fin 3 → ℝ) :
    milnorSecCurv a 1 = ((a 2 - a 0) ^ 2 - 3 * a 1 ^ 2 + 2 * a 1 * a 2 + 2 * a 1 * a 0) / 4 := rfl

@[simp, grind =] theorem milnorSecCurv_two (a : Fin 3 → ℝ) :
    milnorSecCurv a 2 = ((a 0 - a 1) ^ 2 - 3 * a 2 ^ 2 + 2 * a 2 * a 0 + 2 * a 2 * a 1) / 4 := rfl

/-- Evenness of `milnorSecCurv` under sign flip of all three structure constants. -/
theorem milnorSecCurv_neg (a : Fin 3 → ℝ) (i : Fin 3) :
    milnorSecCurv (-a) i = milnorSecCurv a i := by
  simp only [milnorSecCurv_def, Pi.neg_apply]; ring

/-- Quadratic homogeneity of `milnorSecCurv` under scalar multiplication of structure constants. -/
theorem milnorSecCurv_smul (c : ℝ) (a : Fin 3 → ℝ) (i : Fin 3) :
    milnorSecCurv (c • a) i = c ^ 2 * milnorSecCurv a i := by
  simp only [milnorSecCurv_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Cyclic equivariance of `milnorSecCurv` under shifts of the index `Fin 3`. -/
theorem milnorSecCurv_cyclic (a : Fin 3 → ℝ) (i j : Fin 3) :
    milnorSecCurv (fun k ↦ a (k + j)) i = milnorSecCurv a (i + j) := by
  simp only [milnorSecCurv_def, add_right_comm]

/-- Equivariance of `milnorSecCurv` under swapping indices `1` and `2`. -/
theorem milnorSecCurv_swap_one_two (a : Fin 3 → ℝ) (i : Fin 3) :
    milnorSecCurv (a ∘ Equiv.swap (1 : Fin 3) 2) i =
      milnorSecCurv a (Equiv.swap (1 : Fin 3) 2 i) := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, milnorSecCurv_zero, milnorSecCurv_one,
      milnorSecCurv_two, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)] <;>
    ring

end MilnorSecCurv

namespace IsMilnorBasis

section PluckerArea

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]

/-- Lagrange's identity for `metricAreaForm` in an orthonormal basis of a 3D real inner product
space: the squared parallelogram area equals the sum of squares of the three Plücker $2$-minors. -/
theorem metricAreaForm_eq_plucker (e : OrthonormalBasis (Fin 3) ℝ L) (u w : L) :
    metricAreaForm u w =
      ∑ i : Fin 3,
        (⟪u, e (i + 1)⟫ * ⟪w, e (i + 2)⟫ - ⟪u, e (i + 2)⟫ * ⟪w, e (i + 1)⟫) ^ 2 := by
  have hinner (x y : L) :
      ⟪x, y⟫ = ⟪x, e 0⟫ * ⟪y, e 0⟫ + ⟪x, e 1⟫ * ⟪y, e 1⟫ + ⟪x, e 2⟫ * ⟪y, e 2⟫ := by
    have h := e.sum_inner_mul_inner x y
    rw [Fin.sum_univ_three] at h
    simpa only [real_inner_comm (e _)] using h.symm
  rw [metricAreaForm_def, ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq w,
    hinner u u, hinner w w, hinner u w, Fin.sum_univ_three]
  simp only [Fin.reduceAdd]
  ring

end PluckerArea

section Milnor3DQuadratic

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L] {e : OrthonormalBasis (Fin 3) ℝ L} {a : Fin 3 → ℝ}

/-- Sectional curvature numerator $K(e_1, e_2) = K_0$ in terms of `milnorSecCurv`. -/
theorem metricSectionalNum_one_two_eq (h : IsMilnorBasis e (a 0) (a 1) (a 2)) :
    metricSectionalNum (e 1) (e 2) = milnorSecCurv a 0 := by
  rw [h.metricSectionalNum_one_two]
  simp only [milnorMu_zero, milnorMu_one, milnorMu_two, milnorSecCurv_zero]; ring

/-- Sectional curvature numerator $K(e_2, e_0) = K_1$ in terms of `milnorSecCurv`. -/
theorem metricSectionalNum_two_zero_eq (h : IsMilnorBasis e (a 0) (a 1) (a 2)) :
    metricSectionalNum (e 2) (e 0) = milnorSecCurv a 1 := by
  rw [h.metricSectionalNum_two_zero]
  simp only [milnorMu_zero, milnorMu_one, milnorMu_two, milnorSecCurv_one]; ring

/-- Sectional curvature numerator $K(e_0, e_1) = K_2$ in terms of `milnorSecCurv`. -/
theorem metricSectionalNum_zero_one_eq (h : IsMilnorBasis e (a 0) (a 1) (a 2)) :
    metricSectionalNum (e 0) (e 1) = milnorSecCurv a 2 := by
  rw [h.metricSectionalNum_zero_one]
  simp only [milnorMu_zero, milnorMu_one, milnorMu_two, milnorSecCurv_two]; ring

/-- Sectional curvature $K(e_1, e_2) = K_0$ in a Milnor basis. -/
theorem metricSectionalCurv_one_two (h : IsMilnorBasis e (a 0) (a 1) (a 2)) :
    metricSectionalCurv (e 1) (e 2) = milnorSecCurv a 0 := by
  rw [metricSectionalCurv_of_orthonormal (e.orthonormal.1 1) (e.orthonormal.1 2)
    (e.inner_eq_zero (by decide)), h.metricSectionalNum_one_two_eq]

/-- Sectional curvature $K(e_2, e_0) = K_1$ in a Milnor basis. -/
theorem metricSectionalCurv_two_zero (h : IsMilnorBasis e (a 0) (a 1) (a 2)) :
    metricSectionalCurv (e 2) (e 0) = milnorSecCurv a 1 := by
  rw [metricSectionalCurv_of_orthonormal (e.orthonormal.1 2) (e.orthonormal.1 0)
    (e.inner_eq_zero (by decide)), h.metricSectionalNum_two_zero_eq]

/-- Sectional curvature $K(e_0, e_1) = K_2$ in a Milnor basis. -/
theorem metricSectionalCurv_zero_one (h : IsMilnorBasis e (a 0) (a 1) (a 2)) :
    metricSectionalCurv (e 0) (e 1) = milnorSecCurv a 2 := by
  rw [metricSectionalCurv_of_orthonormal (e.orthonormal.1 0) (e.orthonormal.1 1)
    (e.inner_eq_zero (by decide)), h.metricSectionalNum_zero_one_eq]

/-- Diagonal Ricci curvature $\mathrm{Ric}(e_i, e_i) = K_{i+1} + K_{i+2}$ in a Milnor basis. -/
theorem metricRicci_diag (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (i : Fin 3) :
    metricRicci (e i) (e i) = milnorSecCurv a (i + 1) + milnorSecCurv a (i + 2) := by
  fin_cases i
  · change metricRicci (e 0) (e 0) = milnorSecCurv a 1 + milnorSecCurv a 2
    rw [h.metricRicci_zero_zero]
    simp only [milnorMu_one, milnorMu_two, milnorSecCurv_one, milnorSecCurv_two]; ring
  · change metricRicci (e 1) (e 1) = milnorSecCurv a 2 + milnorSecCurv a 0
    rw [h.metricRicci_one_one]
    simp only [milnorMu_two, milnorMu_zero, milnorSecCurv_two, milnorSecCurv_zero]; ring
  · change metricRicci (e 2) (e 2) = milnorSecCurv a 0 + milnorSecCurv a 1
    rw [h.metricRicci_two_two]
    simp only [milnorMu_zero, milnorMu_one, milnorSecCurv_zero, milnorSecCurv_one]; ring

/-- Scalar curvature $\mathrm{Scal}(L) = 2(K_0 + K_1 + K_2)$ in a Milnor basis. -/
theorem metricScalarCurv_eq (h : IsMilnorBasis e (a 0) (a 1) (a 2)) :
    metricScalarCurv L = 2 * (milnorSecCurv a 0 + milnorSecCurv a 1 + milnorSecCurv a 2) := by
  rw [metricScalarCurv_eq_sum e, Fin.sum_univ_three,
    h.metricRicci_diag 0, h.metricRicci_diag 1, h.metricRicci_diag 2]
  simp only [Fin.reduceAdd]
  ring

/-- A Milnor basis diagonalizes the Einstein tensor: $G(e_i, e_j) = 0$ for $i \ne j$. -/
theorem metricEinstein_eq_zero_of_ne (h : IsMilnorBasis e (a 0) (a 1) (a 2)) {i j : Fin 3}
    (hij : i ≠ j) : metricEinstein (e i) (e j) = 0 := by
  rw [metricEinstein_def, h.metricRicci_eq_zero_of_ne hij, e.inner_eq_zero hij, mul_zero, sub_zero]

/-- Diagonal negative Einstein curvature $-G(e_i, e_i) = K_i$ in a Milnor basis. -/
theorem neg_metricEinstein_diag (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (i : Fin 3) :
    -metricEinstein (e i) (e i) = milnorSecCurv a i := by
  rw [metricEinstein_def, h.metricRicci_diag i, h.metricScalarCurv_eq, e.inner_eq_one i]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd] <;> ring

omit [FiniteDimensional ℝ L] in
private theorem bilin_eq_diag_sum (B : LinearMap.BilinForm ℝ L)
    (hdiag : ∀ {i j : Fin 3}, i ≠ j → B (e i) (e j) = 0) (x y : L) :
    B x y = ∑ i : Fin 3, B (e i) (e i) * ⟪x, e i⟫ * ⟪y, e i⟫ := by
  conv_lhs => rw [← e.sum_repr' x, ← e.sum_repr' y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [real_inner_comm (e i) x, real_inner_comm (e i) y]; ring
  · intro j _ hji; rw [hdiag hji, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Spectral expansion of the negative Einstein tensor in a Milnor basis:
$-G(x, y) = \sum_{i=0}^2 K_i \langle x, e_i \rangle \langle y, e_i \rangle$. -/
theorem neg_metricEinstein_apply (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (x y : L) :
    -metricEinstein x y = ∑ i : Fin 3, milnorSecCurv a i * ⟪x, e i⟫ * ⟪y, e i⟫ := by
  have hE := bilin_eq_diag_sum (e := e) metricEinsteinBilin
    (fun hij ↦ h.metricEinstein_eq_zero_of_ne hij) x y
  rw [metricEinsteinBilin_apply] at hE
  rw [hE, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [metricEinsteinBilin_apply, ← h.neg_metricEinstein_diag i]; ring

private def thirdIdx : Fin 3 → Fin 3 → Fin 3
  | 0, 1 | 1, 0 => 2
  | 1, 2 | 2, 1 => 0
  | 2, 0 | 0, 2 => 1
  | _, _ => 0

private theorem metricSectionalNum_basis (h : IsMilnorBasis e (a 0) (a 1) (a 2))
    {i j : Fin 3} (hij : i ≠ j) :
    metricSectionalNum (e i) (e j) = milnorSecCurv a (thirdIdx i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact h.metricSectionalNum_zero_one_eq
    | exact h.metricSectionalNum_one_two_eq
    | exact h.metricSectionalNum_two_zero_eq
    | exact (metricSectionalNum_comm (e _) (e _)).trans h.metricSectionalNum_zero_one_eq
    | exact (metricSectionalNum_comm (e _) (e _)).trans h.metricSectionalNum_one_two_eq
    | exact (metricSectionalNum_comm (e _) (e _)).trans h.metricSectionalNum_two_zero_eq

private theorem metricRiemann4_basis (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (i j k l : Fin 3) :
    metricRiemann4 (e i) (e j) (e k) (e l) =
      (if i = l ∧ j = k ∧ i ≠ j then milnorSecCurv a (thirdIdx i j) else 0) -
      (if i = k ∧ j = l ∧ i ≠ j then milnorSecCurv a (thirdIdx i j) else 0) := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hkl : k = l
    · subst hkl
      have h1 : ¬ (i = k ∧ j = k ∧ i ≠ j) := fun ⟨h1, h2, h3⟩ ↦ h3 (h1.trans h2.symm)
      simp [h1]
    · by_cases hki : k = i
      · by_cases hlj : l = j
        · rw [hki, hlj, metricRiemann4_swap_right]
          simp only [hij, false_and, ↓reduceIte, true_and, ne_eq, not_false_eq_true, zero_sub]
          exact congrArg Neg.neg (h.metricSectionalNum_basis hij)
        · have hil : i ≠ l := hki ▸ hkl
          rw [metricRiemann4_swap_right, metricRiemann4_def,
            h.metricCurvature_eq_zero_of_distinct hij (Ne.symm hlj) (Ne.symm hil),
            inner_zero_left, neg_zero]
          simp [hil, Ne.symm hlj]
      · by_cases hkj : k = j
        · by_cases hli : l = i
          · rw [hkj, hli]
            simp only [hij, false_and, ↓reduceIte, true_and, ne_eq, not_false_eq_true, sub_zero]
            exact h.metricSectionalNum_basis hij
          · have hjl : j ≠ l := hkj ▸ hkl
            rw [metricRiemann4_swap_right, metricRiemann4_def,
              h.metricCurvature_eq_zero_of_distinct hij hjl hli, inner_zero_left, neg_zero]
            simp [Ne.symm hli, Ne.symm hki]
        · rw [metricRiemann4_def,
            h.metricCurvature_eq_zero_of_distinct hij (Ne.symm hkj) hki, inner_zero_left]
          simp [Ne.symm hkj, Ne.symm hki]

/-- A Milnor basis diagonalizes the quadratic Riemann contraction:
$\mathrm{Rm}^2(e_i, e_j) = 0$ for $i \ne j$. -/
theorem metricQuadRiemann_eq_zero_of_ne (h : IsMilnorBasis e (a 0) (a 1) (a 2)) {i j : Fin 3}
    (hij : i ≠ j) : metricQuadRiemann (e i) (e j) = 0 := by
  rw [metricQuadRiemann_eq_sum e]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun k _ ↦
    Finset.sum_eq_zero fun l _ ↦ ?_
  rw [h.metricRiemann4_basis i p k l, h.metricRiemann4_basis j p k l]
  by_cases h1 : i = l ∧ p = k ∧ i ≠ p
  · have h2 : ¬ (j = l ∧ p = k ∧ j ≠ p) := fun ⟨hj, _, _⟩ ↦ hij (h1.1.trans hj.symm)
    have h3 : ¬ (j = k ∧ p = l ∧ j ≠ p) := fun ⟨_, hp, _⟩ ↦ h1.2.2 (h1.1.trans hp.symm)
    simp [h2, h3]
  · by_cases h2 : i = k ∧ p = l ∧ i ≠ p
    · have h3 : ¬ (j = l ∧ p = k ∧ j ≠ p) := fun ⟨_, hp, _⟩ ↦ h2.2.2 (h2.1.trans hp.symm)
      have h4 : ¬ (j = k ∧ p = l ∧ j ≠ p) := fun ⟨hj, _, _⟩ ↦ hij (h2.1.trans hj.symm)
      simp [h3, h4]
    · simp [h1, h2]

/-- Diagonal quadratic Riemann curvature in a Milnor basis:
$\mathrm{Rm}^2(e_i, e_i) = 2 (K_{i+1}^2 + K_{i+2}^2)$. -/
theorem metricQuadRiemann_diag (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (i : Fin 3) :
    metricQuadRiemann (e i) (e i) =
      2 * (milnorSecCurv a (i + 1) ^ 2 + milnorSecCurv a (i + 2) ^ 2) := by
  rw [metricQuadRiemann_eq_sum e]
  simp_rw [h.metricRiemann4_basis i]
  fin_cases i <;>
    simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      Fin.reduceAdd, ne_eq, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte,
      thirdIdx] <;>
    ring

/-- Spectral expansion of the quadratic Riemann contraction in a Milnor basis. -/
theorem metricQuadRiemann_apply (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (x y : L) :
    metricQuadRiemann x y =
      ∑ i : Fin 3, 2 * (milnorSecCurv a (i + 1) ^ 2 + milnorSecCurv a (i + 2) ^ 2) *
        ⟪x, e i⟫ * ⟪y, e i⟫ := by
  have hQ := bilin_eq_diag_sum (e := e) metricQuadRiemannBilin
    (fun hij ↦ h.metricQuadRiemann_eq_zero_of_ne hij) x y
  rw [metricQuadRiemannBilin_apply] at hQ
  rw [hQ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [metricQuadRiemannBilin_apply, h.metricQuadRiemann_diag i]

/-- Plücker biquadratic identity for the sectional curvature numerator in a Milnor basis:
$\langle R(u, w) w, u \rangle = \sum_{i=0}^2 K_i (u_{i+1} w_{i+2} - u_{i+2} w_{i+1})^2$. -/
theorem metricSectionalNum_eq_plucker (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (u w : L) :
    metricSectionalNum u w =
      ∑ i : Fin 3, milnorSecCurv a i *
        (⟪u, e (i + 1)⟫ * ⟪w, e (i + 2)⟫ - ⟪u, e (i + 2)⟫ * ⟪w, e (i + 1)⟫) ^ 2 := by
  rw [metricSectionalNum_def, ← metricRiemann4_def]
  have hu : u = ∑ i : Fin 3, ⟪u, e i⟫ • e i := by
    simpa only [real_inner_comm (e _)] using (e.sum_repr' u).symm
  have hw : w = ∑ j : Fin 3, ⟪w, e j⟫ • e j := by
    simpa only [real_inner_comm (e _)] using (e.sum_repr' w).symm
  conv_lhs => rw [hu, hw]
  simp only [Fin.sum_univ_three, metricRiemann4_add_first, metricRiemann4_add_second,
    metricRiemann4_add_third, metricRiemann4_add_fourth, metricRiemann4_smul_first,
    metricRiemann4_smul_second, metricRiemann4_smul_third, metricRiemann4_smul_fourth,
    h.metricRiemann4_basis, Fin.reduceEq, Fin.reduceAdd, ne_eq, not_false_eq_true,
    and_self, and_false, false_and, ↓reduceIte, thirdIdx]
  ring

/-- In a 3D unimodular metric Lie algebra with Milnor basis `e`, constant sectional curvature
equals `κ` on all nondegenerate two-planes if and only if all three principal sectional curvatures
equal `κ`. -/
theorem forall_metricSectionalCurv_eq_iff (h : IsMilnorBasis e (a 0) (a 1) (a 2)) (κ : ℝ) :
    (∀ u w : L, metricAreaForm u w ≠ 0 → metricSectionalCurv u w = κ) ↔
      ∀ i : Fin 3, milnorSecCurv a i = κ := by
  have hA_on {i j : Fin 3} (hij : i ≠ j) : metricAreaForm (e i) (e j) ≠ 0 := by
    rw [metricAreaForm_orthonormal_eq_one (e.orthonormal.1 i) (e.orthonormal.1 j)
      (e.inner_eq_zero hij)]
    exact one_ne_zero
  refine ⟨fun hK i ↦ ?_, fun hκ u w hA ↦ ?_⟩
  · fin_cases i
    · change milnorSecCurv a 0 = κ
      rw [← h.metricSectionalCurv_one_two]; exact hK (e 1) (e 2) (hA_on (by decide))
    · change milnorSecCurv a 1 = κ
      rw [← h.metricSectionalCurv_two_zero]; exact hK (e 2) (e 0) (hA_on (by decide))
    · change milnorSecCurv a 2 = κ
      rw [← h.metricSectionalCurv_zero_one]; exact hK (e 0) (e 1) (hA_on (by decide))
  · rw [metricSectionalCurv_def, h.metricSectionalNum_eq_plucker, metricAreaForm_eq_plucker e]
    have hnum :
        ∑ i : Fin 3, milnorSecCurv a i *
            (⟪u, e (i + 1)⟫ * ⟪w, e (i + 2)⟫ - ⟪u, e (i + 2)⟫ * ⟪w, e (i + 1)⟫) ^ 2 =
          κ * ∑ i : Fin 3,
            (⟪u, e (i + 1)⟫ * ⟪w, e (i + 2)⟫ - ⟪u, e (i + 2)⟫ * ⟪w, e (i + 1)⟫) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hκ i]
    rw [hnum, mul_div_cancel_right₀ κ (by rwa [metricAreaForm_eq_plucker e] at hA)]

end Milnor3DQuadratic

end IsMilnorBasis

/-! ### Positive-Curvature and Flat `[Nontrivial]` Witnesses on `Milnor3` -/

namespace Milnor3

private theorem isMilnorBasis_vec (l₁ l₂ l₃ : ℝ) :
    IsMilnorBasis (orthonormalBasis l₁ l₂ l₃) ((![l₁, l₂, l₃] : Fin 3 → ℝ) 0)
      ((![l₁, l₂, l₃] : Fin 3 → ℝ) 1) ((![l₁, l₂, l₃] : Fin 3 → ℝ) 2) :=
  isMilnorBasis l₁ l₂ l₃

private theorem su2_milnorSecCurv (i : Fin 3) : milnorSecCurv ![2, 2, 2] i = 1 := by
  fin_cases i <;> norm_num [milnorSecCurv_zero, milnorSecCurv_one, milnorSecCurv_two]

private theorem flat_milnorSecCurv (i : Fin 3) : milnorSecCurv ![1, 1, 0] i = 0 := by
  fin_cases i <;> norm_num [milnorSecCurv_zero, milnorSecCurv_one, milnorSecCurv_two]

/-- On bi-invariant $\mathrm{SU}(2)$ (`Milnor3 2 2 2`), the scalar curvature is $+6$. -/
theorem su2_metricScalarCurv : metricScalarCurv (Milnor3 2 2 2) = 6 := by
  rw [(isMilnorBasis_vec 2 2 2).metricScalarCurv_eq, su2_milnorSecCurv 0, su2_milnorSecCurv 1,
    su2_milnorSecCurv 2]
  norm_num

/-- On bi-invariant $\mathrm{SU}(2)$ (`Milnor3 2 2 2`), the diagonal quadratic Riemann curvature
equals $+4$. -/
theorem su2_metricQuadRiemann_diag (i : Fin 3) :
    metricQuadRiemann (orthonormalBasis 2 2 2 i) (orthonormalBasis 2 2 2 i) = 4 := by
  rw [(isMilnorBasis_vec 2 2 2).metricQuadRiemann_diag i, su2_milnorSecCurv, su2_milnorSecCurv]
  norm_num

/-- Non-vanishing witness: `Milnor3 2 2 2` has nonzero `metricQuadRiemann` on its basis. -/
theorem su2_metricQuadRiemann_ne_zero (i : Fin 3) :
    metricQuadRiemann (orthonormalBasis 2 2 2 i) (orthonormalBasis 2 2 2 i) ≠ 0 := by
  rw [su2_metricQuadRiemann_diag i]; norm_num

/-- On the flat Euclidean cover $\widetilde{E}_2$ (`Milnor3 1 1 0`), scalar curvature vanishes. -/
theorem flat_metricScalarCurv : metricScalarCurv (Milnor3 1 1 0) = 0 := by
  rw [(isMilnorBasis_vec 1 1 0).metricScalarCurv_eq, flat_milnorSecCurv 0, flat_milnorSecCurv 1,
    flat_milnorSecCurv 2]
  norm_num

/-- Flatness witness: on `Milnor3 1 1 0`, `metricQuadRiemann` vanishes identically. -/
theorem flat_metricQuadRiemann_eq_zero (x y : Milnor3 1 1 0) : metricQuadRiemann x y = 0 := by
  rw [(isMilnorBasis_vec 1 1 0).metricQuadRiemann_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [flat_milnorSecCurv, flat_milnorSecCurv]; norm_num

end Milnor3

end LieAlgebra
