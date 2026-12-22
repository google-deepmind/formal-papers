module

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Pullback
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic

/-!
# Christoffel Symbols, Surface Divergence, and Normal Variations on Parametric Surfaces

Intrinsic and variational coordinate calculus for parametrized surfaces $\sigma : \mathbb{R}^2 \to
\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`):

1. **Area element & inverse first fundamental form**: `areaElement` ($\sqrt{\det I} =
   \|\partial_0\sigma \times \partial_1\sigma\|$), `invFirstFundForm` ($I^{-1}$), symmetry,
   positive definiteness, curve-inverse differentiation, and entrywise partial derivatives.
2. **Christoffel symbols, Gauss decomposition, & Koszul formula**: `christoffelFirst`
   ($\Gamma_{ij,k}$), `christoffelSecond` ($\Gamma^k_{ij}$), symmetry at $C^2$ points, Gauss
   decomposition of $\partial_i\partial_j\sigma$, metric derivative identity, and Koszul formula.
3. **Curve variations**: differentiation along $\gamma : \mathbb{R} \to \mathbb{R}^2$ of
   coordinate tangents, metric entries, metric determinant (Jacobi's formula), area element
   (trace and partial-derivative forms), and unit normal, plus normal-variation orthogonality.
4. **Surface divergence & speed-method transport**: `surfaceDiv` ($\mathrm{div}_\sigma\vartheta$),
   product-rule expansion, and `hasDerivAt_areaElement_mul_jacobianDet_zero`.
5. **Concrete witnesses**: `flatPlaneParam` (flat metric, zero Christoffel symbols, Euclidean
   surface divergence) and `parabolicCylinderParam` (regular everywhere, area element
   $\sqrt{1 + u_0^2}$, $\Gamma^0_{00}(1, 0) = 1/2 \neq 0$, nonzero normal variation at $0$).

## Main declarations

- `ParametricSurface.areaElement`, `ParametricSurface.invFirstFundForm`,
  `ParametricSurface.hasDerivAt_invFirstFundForm_comp`,
  `ParametricSurface.partialDeriv_invFirstFundForm_entry`.
- `ParametricSurface.christoffelFirst`, `ParametricSurface.christoffelSecond`,
  `ParametricSurface.paramSecondDeriv_eq_sum_christoffel_add_secondFundForm`,
  `ParametricSurface.partialDeriv_firstFundForm_eq`,
  `ParametricSurface.christoffelSecond_eq_koszul`.
- `ParametricSurface.hasDerivAt_paramTangent_comp`,
  `ParametricSurface.hasDerivAt_firstFundForm_comp`,
  `ParametricSurface.hasDerivAt_det_firstFundForm_comp`,
  `ParametricSurface.hasDerivAt_areaElement_comp`,
  `ParametricSurface.hasDerivAt_areaElement_comp_eq_sum_partialDeriv`,
  `ParametricSurface.hasDerivAt_unitNormal_comp`,
  `ParametricSurface.inner_unitNormal_deriv_eq_zero`.
- `ParametricSurface.surfaceDiv`,
  `ParametricSurface.surfaceDiv_eq_divergence_add_sum_partialDeriv`,
  `ParametricSurface.hasDerivAt_areaElement_mul_jacobianDet_zero`.
- `ParametricSurface.flatPlaneParam`, `ParametricSurface.parabolicCylinderParam`.

## References

* Farzam Dadgar-Rad, Mokarram Hossain, *A micropolar shell model for hard-magnetic soft
  materials*, arXiv:2207.10480 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix PaperLib WithLp
open scoped ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Area element and inverse first fundamental form -/

section AreaElementAndInverseMetric

/-- Surface area element `√(det (firstFundForm σ p))` of `σ : ℝ² → ℝ³` at `p`. -/
def areaElement (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ := √((firstFundForm σ p).det)

theorem areaElement_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    areaElement σ p = √((firstFundForm σ p).det) := rfl

/-- The area element equals the Euclidean norm of `normalCross σ p`. -/
theorem areaElement_eq_norm_normalCross (σ : ℝ² → ℝ³) (p : ℝ²) :
    areaElement σ p = ‖normalCross σ p‖ := (norm_normalCross_eq_sqrt_det σ p).symm

/-- The area element is always nonnegative. -/
theorem areaElement_nonneg (σ : ℝ² → ℝ³) (p : ℝ²) : 0 ≤ areaElement σ p := Real.sqrt_nonneg _

@[simp]
theorem areaElement_sq (σ : ℝ² → ℝ³) (p : ℝ²) :
    (areaElement σ p) ^ 2 = (firstFundForm σ p).det := Real.sq_sqrt (firstFundForm_det_nonneg σ p)

theorem areaElement_pos_iff (σ : ℝ² → ℝ³) (p : ℝ²) :
    0 < areaElement σ p ↔ normalCross σ p ≠ 0 := by
  rw [areaElement_eq_norm_normalCross, norm_pos_iff]

theorem areaElement_ne_zero_iff (σ : ℝ² → ℝ³) (p : ℝ²) :
    areaElement σ p ≠ 0 ↔ normalCross σ p ≠ 0 := by
  rw [areaElement_eq_norm_normalCross, ne_eq, norm_eq_zero]

/-- Inverse first fundamental form `I(p)⁻¹` of `σ : ℝ² → ℝ³` at `p` (`0` when singular). -/
def invFirstFundForm (σ : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ := (firstFundForm σ p)⁻¹

theorem invFirstFundForm_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    invFirstFundForm σ p = (firstFundForm σ p)⁻¹ := rfl

/-- `invFirstFundForm σ p` is a symmetric `2 × 2` real matrix. -/
theorem invFirstFundForm_isSymm (σ : ℝ² → ℝ³) (p : ℝ²) : (invFirstFundForm σ p).IsSymm :=
  (firstFundForm_isSymm σ p).inv

/-- At a regular point (`normalCross σ p ≠ 0`), `firstFundForm σ p * invFirstFundForm σ p = 1`. -/
theorem firstFundForm_mul_invFirstFundForm {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    firstFundForm σ p * invFirstFundForm σ p = 1 :=
  Matrix.mul_nonsing_inv _ ((isUnit_firstFundForm_det_iff σ p).mpr hnc)

/-- At a regular point (`normalCross σ p ≠ 0`), `invFirstFundForm σ p * firstFundForm σ p = 1`. -/
theorem invFirstFundForm_mul_firstFundForm {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    invFirstFundForm σ p * firstFundForm σ p = 1 :=
  Matrix.nonsing_inv_mul _ ((isUnit_firstFundForm_det_iff σ p).mpr hnc)

/-- At a regular point (`normalCross σ p ≠ 0`), `invFirstFundForm σ p` is positive definite. -/
theorem invFirstFundForm_posDef {σ : ℝ² → ℝ³} {p : ℝ²} (hnc : normalCross σ p ≠ 0) :
    (invFirstFundForm σ p).PosDef :=
  Matrix.posDef_inv_iff.mpr ((firstFundForm_posDef_iff_normalCross_ne_zero σ p).mpr hnc)

end AreaElementAndInverseMetric

/-! ### Christoffel symbols, Gauss decomposition, and Koszul formula -/

section ChristoffelSymbols

/-- Christoffel symbols of the first kind `Γ_{ij,k}(p) = ⟨∂²σ/(∂uⁱ ∂uʲ)(p), ∂_k σ(p)⟩`. -/
def christoffelFirst (σ : ℝ² → ℝ³) (p : ℝ²) (i j k : Fin 2) : ℝ :=
  inner ℝ (paramSecondDeriv σ p i j) (paramTangent σ p k)

theorem christoffelFirst_def (σ : ℝ² → ℝ³) (p : ℝ²) (i j k : Fin 2) :
    christoffelFirst σ p i j k = inner ℝ (paramSecondDeriv σ p i j) (paramTangent σ p k) := rfl

/-- Christoffel symbols of the second kind `Γᵏ_{ij}(p) = ∑_l I^{kl}(p) Γ_{ij,l}(p)`. -/
def christoffelSecond (σ : ℝ² → ℝ³) (p : ℝ²) (k i j : Fin 2) : ℝ :=
  ∑ l : Fin 2, invFirstFundForm σ p k l * christoffelFirst σ p i j l

theorem christoffelSecond_def (σ : ℝ² → ℝ³) (p : ℝ²) (k i j : Fin 2) :
    christoffelSecond σ p k i j =
      ∑ l : Fin 2, invFirstFundForm σ p k l * christoffelFirst σ p i j l := rfl

/-- At a `C²` point, `christoffelFirst σ p i j k` is symmetric in `i` and `j`. -/
theorem christoffelFirst_comm {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) (i j k : Fin 2) :
    christoffelFirst σ p i j k = christoffelFirst σ p j i k := by
  simp only [christoffelFirst_def, paramSecondDeriv_comm hσ i j]

/-- At a `C²` point, `christoffelSecond σ p k i j` is symmetric in `i` and `j`. -/
theorem christoffelSecond_comm {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p) (k i j : Fin 2) :
    christoffelSecond σ p k i j = christoffelSecond σ p k j i := by
  simp only [christoffelSecond_def, christoffelFirst_comm hσ i j]

/-- **Gauss decomposition.** At a regular point (`normalCross σ p ≠ 0`), the coordinate second
derivative splits into its tangential Christoffel combination and normal second fundamental form
component:
`∂_i ∂_j σ(p) = ∑_k Γᵏ_{ij}(p) ∂_k σ(p) + II_{ij}(p) N(p)`. -/
theorem paramSecondDeriv_eq_sum_christoffel_add_secondFundForm {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) (i j : Fin 2) :
    paramSecondDeriv σ p i j =
      (∑ k : Fin 2, christoffelSecond σ p k i j • paramTangent σ p k) +
        secondFundFormMat σ p i j • unitNormal σ p := by
  set T : ℝ³ := ∑ k : Fin 2, christoffelSecond σ p k i j • paramTangent σ p k
  set ν : ℝ³ := paramSecondDeriv σ p i j - T
  have hν_tang : ∀ m : Fin 2, inner ℝ (paramTangent σ p m) ν = 0 := by
    intro m
    have hinnerT : inner ℝ (paramTangent σ p m) T = christoffelFirst σ p i j m := by
      calc
        inner ℝ (paramTangent σ p m) T
          = ∑ k : Fin 2, christoffelSecond σ p k i j * firstFundForm σ p m k := by
              simp only [T, inner_sum, real_inner_smul_right, firstFundForm_apply]
        _ = ∑ l : Fin 2, (∑ k : Fin 2, firstFundForm σ p m k * invFirstFundForm σ p k l) *
              christoffelFirst σ p i j l := by
              simp_rw [christoffelSecond_def, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ l : Fin 2, (if m = l then (1 : ℝ) else 0) * christoffelFirst σ p i j l := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              have hmul := congrFun (congrFun (firstFundForm_mul_invFirstFundForm hnc) m) l
              simpa [Matrix.mul_apply, Matrix.one_apply] using
                congrArg (· * christoffelFirst σ p i j l) hmul
        _ = christoffelFirst σ p i j m := by simp
    rw [inner_sub_right, hinnerT, real_inner_comm, christoffelFirst_def, sub_self]
  have hν_orth : ν ∈ (fderiv ℝ σ p).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_eq_sum_paramTangent, sum_inner]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [real_inner_smul_left, hν_tang m, mul_zero]
  have hν_eq : ν = inner ℝ (unitNormal σ p) ν • unitNormal σ p :=
    eq_smul_unitNormal_of_mem_orthogonal hnc hν_orth
  have hν_N : inner ℝ (unitNormal σ p) ν = secondFundFormMat σ p i j := by
    have hTN : inner ℝ (unitNormal σ p) T = 0 := by
      simp only [T, inner_sum, real_inner_smul_right, inner_unitNormal_paramTangent, mul_zero,
        Finset.sum_const_zero]
    rw [inner_sub_right, hTN, sub_zero, real_inner_comm, secondFundFormMat_apply]
  rw [hν_N] at hν_eq
  exact eq_add_of_sub_eq' hν_eq

end ChristoffelSymbols

/-! ### Differentiability helpers and metric partial derivatives -/

section MetricDerivatives

private theorem hasFDerivAt_paramTangent {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p)
    (i : Fin 2) :
    HasFDerivAt (fun q ↦ paramTangent σ q i)
      ((fderiv ℝ (fderiv ℝ σ) p).flip (EuclideanSpace.single i 1)) p := by
  simpa only [paramTangent_def] using
    hσ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)

private theorem differentiableAt_paramTangent {σ : ℝ² → ℝ³} {p : ℝ²} (hσ : ContDiffAt ℝ 2 σ p)
    (i : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ paramTangent σ q i) p :=
  (hasFDerivAt_paramTangent hσ i).differentiableAt

private theorem fderiv_paramTangent_apply (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) (v : ℝ²) :
    fderiv ℝ (fun q ↦ paramTangent σ q i) p v =
      ∑ l : Fin 2, v l • paramSecondDeriv σ p l i := by
  have hv : ∑ l : Fin 2, v l • EuclideanSpace.single l (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  calc
    fderiv ℝ (fun q ↦ paramTangent σ q i) p v
      = fderiv ℝ (fun q ↦ paramTangent σ q i) p
          (∑ l : Fin 2, v l • EuclideanSpace.single l 1) := by rw [hv]
    _ = ∑ l : Fin 2, v l • paramSecondDeriv σ p l i := by
          simp [map_smul, paramSecondDeriv_def]

private theorem differentiableAt_firstFundForm_entry {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (i j : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ firstFundForm σ q i j) p := by
  have hfun : (fun q ↦ firstFundForm σ q i j) =
      fun q ↦ inner ℝ (paramTangent σ q i) (paramTangent σ q j) := rfl
  rw [hfun]
  exact (differentiableAt_paramTangent hσ i).inner ℝ (differentiableAt_paramTangent hσ j)

private theorem differentiableAt_firstFundForm {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    DifferentiableAt ℝ (firstFundForm σ) p := by
  let rowsToMatrix : (Fin 2 → Fin 2 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : Fin 2 → Fin 2 → ℝ ↦ M)).matrixOf }
  have rowsToMatrix_apply (M : Fin 2 → Fin 2 → ℝ) : rowsToMatrix M = Matrix.of M := by
    simpa only [LinearEquiv.coe_toLinearMap, Matrix.coe_ofLinearEquiv] using
      congrFun (ContinuousLinearMap.coe_mk' (Matrix.ofLinearEquiv ℝ).toLinearMap _) M
  have hpi : DifferentiableAt ℝ (fun q i j ↦ firstFundForm σ q i j) p :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
      differentiableAt_firstFundForm_entry hσ i j
  have hcomp := rowsToMatrix.differentiableAt.comp p hpi
  have hfun : (rowsToMatrix ∘ fun q i j ↦ firstFundForm σ q i j) = firstFundForm σ := by
    funext q
    exact (rowsToMatrix_apply (fun i j ↦ firstFundForm σ q i j)).trans (by ext i j; rfl)
  rwa [hfun] at hcomp

private theorem differentiableAt_det_firstFundForm {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    DifferentiableAt ℝ (fun q ↦ (firstFundForm σ q).det) p :=
  (Matrix.differentiable_det (firstFundForm σ p)).comp p (differentiableAt_firstFundForm hσ)

private theorem differentiableAt_areaElement {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    DifferentiableAt ℝ (areaElement σ) p := by
  have hdet_ne : (firstFundForm σ p).det ≠ 0 := ((firstFundForm_det_pos_iff σ p).mpr hnc).ne'
  have hfun : areaElement σ = fun q ↦ √((firstFundForm σ q).det) := rfl
  rw [hfun]
  exact ((Real.hasDerivAt_sqrt hdet_ne).comp_hasFDerivAt p
    (differentiableAt_det_firstFundForm hσ).hasFDerivAt).differentiableAt

private theorem fderiv_scalar_apply_eq_sum_partialDeriv {f : ℝ² → ℝ} {p : ℝ²}
    (v : ℝ²) :
    fderiv ℝ f p v = ∑ l : Fin 2, Curvilinear.partialDeriv l f p * v l := by
  have hv : ∑ l : Fin 2, v l • EuclideanSpace.single l (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  calc
    fderiv ℝ f p v
      = fderiv ℝ f p (∑ l : Fin 2, v l • EuclideanSpace.single l 1) := by rw [hv]
    _ = ∑ l : Fin 2, Curvilinear.partialDeriv l f p * v l := by
          simp [map_smul, Curvilinear.partialDeriv_eq_fderiv, mul_comm]

/-- **Metric derivative identity.** At a `C²` point, each coordinate partial derivative of the first
fundamental form splits as `∂_k I_{ij} = Γ_{ik,j} + Γ_{jk,i}`. -/
theorem partialDeriv_firstFundForm_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (k i j : Fin 2) :
    Curvilinear.partialDeriv k (fun q ↦ firstFundForm σ q i j) p =
      christoffelFirst σ p i k j + christoffelFirst σ p j k i := by
  rw [Curvilinear.partialDeriv_eq_fderiv]
  have hd := ((differentiableAt_paramTangent hσ i).hasFDerivAt.inner ℝ
    (differentiableAt_paramTangent hσ j).hasFDerivAt).fderiv
  have hfun : (fun q ↦ firstFundForm σ q i j) =
      fun q ↦ inner ℝ (paramTangent σ q i) (paramTangent σ q j) := rfl
  rw [hfun, hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply]
  change inner ℝ (paramTangent σ p i) (paramSecondDeriv σ p k j) +
      inner ℝ (paramSecondDeriv σ p k i) (paramTangent σ p j) = _
  rw [real_inner_comm (paramSecondDeriv σ p k j), paramSecondDeriv_comm hσ k i,
    paramSecondDeriv_comm hσ k j, christoffelFirst_def, christoffelFirst_def, add_comm]

/-- **Koszul formula for Christoffel symbols of the second kind.** At any `C²` point,
`Γᵏ_{ij} = (1 / 2) ∑_l I^{kl} (∂_i I_{jl} + ∂_j I_{il} - ∂_l I_{ij})`. -/
theorem christoffelSecond_eq_koszul {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (k i j : Fin 2) :
    christoffelSecond σ p k i j =
      (1 / 2 : ℝ) * ∑ l : Fin 2, invFirstFundForm σ p k l *
        (Curvilinear.partialDeriv i (fun q ↦ firstFundForm σ q j l) p +
          Curvilinear.partialDeriv j (fun q ↦ firstFundForm σ q i l) p -
          Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q i j) p) := by
  rw [christoffelSecond_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [partialDeriv_firstFundForm_eq hσ i j l,
    partialDeriv_firstFundForm_eq hσ j i l,
    partialDeriv_firstFundForm_eq hσ l i j,
    christoffelFirst_comm hσ j i l,
    christoffelFirst_comm hσ l i j,
    christoffelFirst_comm hσ l j i]
  ring

end MetricDerivatives

/-! ### Curve variations of tangents, metric, inverse metric, area element, and unit normal -/

section CurveVariations

private def crossBL : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ toLp 2 (ofLp u ⨯₃ ofLp v)
          map_add' := fun v w ↦ by
            ext k; fin_cases k <;> simp [cross_apply] <;> ring
          map_smul' := fun c v ↦ by
            ext k; fin_cases k <;> simp [cross_apply] }
      map_add' := fun u₁ u₂ ↦ by
        ext v k; fin_cases k <;> simp [cross_apply]
      map_smul' := fun c u ↦ by
        ext v k; fin_cases k <;> simp [cross_apply] }
    1
    fun u v ↦ by
      have hsq : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          cross_dot_cross]
        have hu : ofLp u ⬝ᵥ ofLp u = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hv : ofLp v ⬝ᵥ ofLp v = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hvu : ofLp v ⬝ᵥ ofLp u = ofLp u ⬝ᵥ ofLp v := dotProduct_comm _ _
        rw [hu, hv, hvu]
        nlinarith [sq_nonneg (ofLp u ⬝ᵥ ofLp v)]
      have hle : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ≤ ‖u‖ * ‖v‖ := by
        nlinarith [norm_nonneg (toLp 2 (ofLp u ⨯₃ ofLp v)),
          mul_nonneg (norm_nonneg u) (norm_nonneg v)]
      change ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ≤ 1 * ‖u‖ * ‖v‖
      simpa only [one_mul] using hle

private lemma crossBL_apply (u v : ℝ³) : crossBL u v = toLp 2 (ofLp u ⨯₃ ofLp v) := rfl

/-- Curve variation of a coordinate tangent vector `t ↦ ∂_i σ(γ t)` along a curve `γ` with
`γ 0 = p` and `γ'(0) = v` at a `C²` point `p`. -/
theorem hasDerivAt_paramTangent_comp {σ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {p v : ℝ²}
    (hγ0 : γ 0 = p) (hγ : HasDerivAt γ v 0) (hσ : ContDiffAt ℝ 2 σ p) (i : Fin 2) :
    HasDerivAt (fun t ↦ paramTangent σ (γ t) i)
      (∑ l : Fin 2, v l • paramSecondDeriv σ p l i) 0 := by
  have hd := (differentiableAt_paramTangent hσ i).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  rwa [fderiv_paramTangent_apply σ p i v] at hd

/-- Entrywise curve variation of the first fundamental form `t ↦ I_{ij}(γ t)` along a curve `γ`
with `γ 0 = p` and `γ'(0) = v` at a `C²` point `p`. -/
theorem hasDerivAt_firstFundForm_comp {σ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {p v : ℝ²}
    (hγ0 : γ 0 = p) (hγ : HasDerivAt γ v 0) (hσ : ContDiffAt ℝ 2 σ p) (i j : Fin 2) :
    HasDerivAt (fun t ↦ firstFundForm σ (γ t) i j)
      (∑ l : Fin 2, Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q i j) p * v l) 0 := by
  have hd := (differentiableAt_firstFundForm_entry hσ i j).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hγ hγ0.symm
  rwa [fderiv_scalar_apply_eq_sum_partialDeriv v] at hd

/-- Matrix-valued curve variation of `t ↦ invFirstFundForm σ (γ t)` along a curve `γ` with
`γ 0 = p` and `γ'(0) = v` at a `C²` regular point `p`. -/
theorem hasDerivAt_invFirstFundForm_comp {σ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {p v : ℝ²}
    (hγ0 : γ 0 = p) (hγ : HasDerivAt γ v 0) (hσ : ContDiffAt ℝ 2 σ p)
    (hnc : normalCross σ p ≠ 0) :
    HasDerivAt (fun t ↦ invFirstFundForm σ (γ t))
      (-invFirstFundForm σ p *
        (Matrix.of fun a b ↦
          ∑ l : Fin 2, Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q a b) p * v l) *
        invFirstFundForm σ p) 0 := by
  have hdet : (firstFundForm σ (γ 0)).det ≠ 0 := by
    rw [hγ0]; exact ((firstFundForm_det_pos_iff σ p).mpr hnc).ne'
  have hinv := hasDerivAt_matrix_inv_of_entrywise
    (A := fun t ↦ firstFundForm σ (γ t))
    (A' := Matrix.of fun a b ↦
      ∑ l : Fin 2, Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q a b) p * v l)
    (s := 0)
    (fun a b ↦ hasDerivAt_firstFundForm_comp hγ0 hγ hσ a b)
    hdet
  simpa only [invFirstFundForm_def, hγ0] using hinv

/-- **Coordinate partial derivative of the inverse first fundamental form.** At a `C²` regular
point (`normalCross σ p ≠ 0`),
`∂_l (I⁻¹)_{ij} = -∑_{a,b} I^{ia} (∂_l I_{ab}) I^{bj}`. -/
theorem partialDeriv_invFirstFundForm_entry {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (l i j : Fin 2) :
    Curvilinear.partialDeriv l (fun q ↦ invFirstFundForm σ q i j) p =
      -∑ a : Fin 2, ∑ b : Fin 2,
        invFirstFundForm σ p i a *
          Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q a b) p *
          invFirstFundForm σ p b j := by
  let e : ℝ² := EuclideanSpace.single l 1
  let γ : ℝ → ℝ² := fun t ↦ p + t • e
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ : HasDerivAt γ e 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have hmat := hasDerivAt_invFirstFundForm_comp hγ0 hγ hσ hnc
  have hentry := (hasDerivAt_matrix_iff_entrywise.mp hmat) i j
  have hdiff_inv : DifferentiableAt ℝ (fun q ↦ invFirstFundForm σ q i j) p := by
    have hdet_ne : (firstFundForm σ p).det ≠ 0 := ((firstFundForm_det_pos_iff σ p).mpr hnc).ne'
    have hdet_diff := differentiableAt_det_firstFundForm hσ
    have hadj_diff : DifferentiableAt ℝ (fun q ↦ (firstFundForm σ q).adjugate i j) p :=
      Matrix.differentiableAt_adjugate_apply (firstFundForm σ) p
        (differentiableAt_firstFundForm_entry hσ) i j
    have hfun : (fun q ↦ invFirstFundForm σ q i j) =
        fun q ↦ ((firstFundForm σ q).det)⁻¹ * (firstFundForm σ q).adjugate i j := by
      funext q
      rw [invFirstFundForm_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
        Ring.inverse_eq_inv]
    rw [hfun]
    exact (hdet_diff.fun_inv hdet_ne).fun_mul hadj_diff
  have hdir : HasDerivAt (fun t ↦ invFirstFundForm σ (γ t) i j)
      (Curvilinear.partialDeriv l (fun q ↦ invFirstFundForm σ q i j) p) 0 := by
    have hcomp := hdiff_inv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
    rw [Curvilinear.partialDeriv_eq_fderiv]
    exact hcomp
  rw [hdir.unique hentry]
  have he_eval : ∀ a b : Fin 2,
      (∑ m : Fin 2, Curvilinear.partialDeriv m (fun q ↦ firstFundForm σ q a b) p * e m) =
        Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q a b) p := by
    intro a b
    simp [e, PiLp.single_apply]
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply, he_eval, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **Jacobi's formula along a parameter curve.** At a `C²` regular point (`normalCross σ p ≠ 0`),
the derivative of `t ↦ det (firstFundForm σ (γ t))` at `0` equals
`det I(p) * ∑_{a,b,l} I^{ab}(p) (∂_l I_{ba}(p)) v_l`. -/
theorem hasDerivAt_det_firstFundForm_comp {σ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {p v : ℝ²}
    (hγ0 : γ 0 = p) (hγ : HasDerivAt γ v 0) (hσ : ContDiffAt ℝ 2 σ p)
    (hnc : normalCross σ p ≠ 0) :
    HasDerivAt (fun t ↦ (firstFundForm σ (γ t)).det)
      ((firstFundForm σ p).det *
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ l : Fin 2,
          invFirstFundForm σ p a b *
            Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q b a) p * v l) 0 := by
  let M' : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun a b ↦
      ∑ l : Fin 2, Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q a b) p * v l
  have hM : HasDerivAt (fun t ↦ firstFundForm σ (γ t)) M' 0 :=
    hasDerivAt_matrix_iff_entrywise.mpr fun a b ↦ hasDerivAt_firstFundForm_comp hγ0 hγ hσ a b
  have hunit : IsUnit (firstFundForm σ p).det := (isUnit_firstFundForm_det_iff σ p).mpr hnc
  have hdet := (Matrix.hasFDerivAt_det hunit).comp_hasDerivAt_of_eq 0 hM
    (congrArg (firstFundForm σ) hγ0.symm)
  have heval :
      ((firstFundForm σ p).det •
        (⟨Matrix.traceLinearMap (Fin 2) ℝ ℝ, continuous_id.matrix_trace⟩ :
            Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ).comp
          (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) (firstFundForm σ p)⁻¹)) M' =
        (firstFundForm σ p).det *
          ∑ a : Fin 2, ∑ b : Fin 2, ∑ l : Fin 2,
            invFirstFundForm σ p a b *
              Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q b a) p * v l := by
    change (firstFundForm σ p).det *
      Matrix.trace ((firstFundForm σ p)⁻¹ * M') = _
    congr 1
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ((firstFundForm σ p)⁻¹ * M') a a = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change invFirstFundForm σ p a b *
      (∑ l : Fin 2, Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q b a) p * v l) = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simpa only [Function.comp_def, heval] using hdet

/-- **Area-element curve variation (trace form).** At a `C²` regular point
(`normalCross σ p ≠ 0`),
`d/dt|_{t=0} areaElement σ (γ t) = (1 / 2) * areaElement σ p *
∑_{a,b,l} I^{ab}(p) (∂_l I_{ba}(p)) v_l`. -/
theorem hasDerivAt_areaElement_comp {σ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {p v : ℝ²}
    (hγ0 : γ 0 = p) (hγ : HasDerivAt γ v 0) (hσ : ContDiffAt ℝ 2 σ p)
    (hnc : normalCross σ p ≠ 0) :
    HasDerivAt (fun t ↦ areaElement σ (γ t))
      ((1 / 2 : ℝ) * areaElement σ p *
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ l : Fin 2,
          invFirstFundForm σ p a b *
            Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q b a) p * v l) 0 := by
  have hdet_pos : 0 < (firstFundForm σ p).det := (firstFundForm_det_pos_iff σ p).mpr hnc
  have harea_ne : areaElement σ p ≠ 0 := (areaElement_ne_zero_iff σ p).mpr hnc
  have hdet := hasDerivAt_det_firstFundForm_comp hγ0 hγ hσ hnc
  have hsqrt := (Real.hasDerivAt_sqrt (by rw [hγ0]; exact hdet_pos.ne')).comp 0 hdet
  have hcoeff :
      1 / (2 * √((firstFundForm σ (γ 0)).det)) *
        ((firstFundForm σ p).det *
          ∑ a : Fin 2, ∑ b : Fin 2, ∑ l : Fin 2,
            invFirstFundForm σ p a b *
              Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q b a) p * v l) =
      (1 / 2 : ℝ) * areaElement σ p *
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ l : Fin 2,
          invFirstFundForm σ p a b *
            Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q b a) p * v l := by
    rw [hγ0, ← areaElement_def, ← areaElement_sq σ p]
    field_simp [harea_ne]
  simpa only [Function.comp_def, areaElement_def, hcoeff] using hsqrt

/-- **Area-element curve variation (partial-derivative form).** At a `C²` regular point
(`normalCross σ p ≠ 0`), the derivative of `t ↦ areaElement σ (γ t)` at `0` equals
`∑_l ∂_l (areaElement σ)(p) * v_l`. -/
theorem hasDerivAt_areaElement_comp_eq_sum_partialDeriv {σ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {p v : ℝ²}
    (hγ0 : γ 0 = p) (hγ : HasDerivAt γ v 0) (hσ : ContDiffAt ℝ 2 σ p)
    (hnc : normalCross σ p ≠ 0) :
    HasDerivAt (fun t ↦ areaElement σ (γ t))
      (∑ l : Fin 2, Curvilinear.partialDeriv l (areaElement σ) p * v l) 0 := by
  have hd := (differentiableAt_areaElement hσ hnc).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hγ hγ0.symm
  rwa [fderiv_scalar_apply_eq_sum_partialDeriv v] at hd

/-- **Curve variation of the unit normal.** At a `C²` regular point (`normalCross σ p ≠ 0`),
differentiating `t ↦ unitNormal σ (γ t)` at `0` yields the quotient-rule combination of the
cross-product derivative and the logarithmic area-element variation. -/
theorem hasDerivAt_unitNormal_comp {σ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {p v : ℝ²}
    (hγ0 : γ 0 = p) (hγ : HasDerivAt γ v 0) (hσ : ContDiffAt ℝ 2 σ p)
    (hnc : normalCross σ p ≠ 0) :
    HasDerivAt (fun t ↦ unitNormal σ (γ t))
      (‖normalCross σ p‖⁻¹ •
          (toLp 2 (ofLp (∑ l : Fin 2, v l • paramSecondDeriv σ p l 0) ⨯₃
              ofLp (paramTangent σ p 1)) +
            toLp 2 (ofLp (paramTangent σ p 0) ⨯₃
              ofLp (∑ l : Fin 2, v l • paramSecondDeriv σ p l 1))) -
        ((1 / 2 : ℝ) *
          ∑ a : Fin 2, ∑ b : Fin 2, ∑ l : Fin 2,
            invFirstFundForm σ p a b *
              Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q b a) p * v l) •
          unitNormal σ p) 0 := by
  let S : ℝ :=
    ∑ a : Fin 2, ∑ b : Fin 2, ∑ l : Fin 2,
      invFirstFundForm σ p a b *
        Curvilinear.partialDeriv l (fun q ↦ firstFundForm σ q b a) p * v l
  let T0' : ℝ³ := ∑ l : Fin 2, v l • paramSecondDeriv σ p l 0
  let T1' : ℝ³ := ∑ l : Fin 2, v l • paramSecondDeriv σ p l 1
  have hT0 : HasDerivAt (fun t ↦ paramTangent σ (γ t) 0) T0' 0 :=
    hasDerivAt_paramTangent_comp hγ0 hγ hσ 0
  have hT1 : HasDerivAt (fun t ↦ paramTangent σ (γ t) 1) T1' 0 :=
    hasDerivAt_paramTangent_comp hγ0 hγ hσ 1
  have hcross :
      HasDerivAt (fun t ↦ normalCross σ (γ t))
        (toLp 2 (ofLp T0' ⨯₃ ofLp (paramTangent σ p 1)) +
          toLp 2 (ofLp (paramTangent σ p 0) ⨯₃ ofLp T1')) 0 := by
    have hbl := crossBL.hasDerivAt_of_bilinear (fun _ ↦ hT0) (fun _ ↦ hT1)
    have hfn : (fun t ↦ crossBL (paramTangent σ (γ t) 0) (paramTangent σ (γ t) 1)) =
        fun t ↦ normalCross σ (γ t) := by
      funext t; rw [crossBL_apply, normalCross_def]
    have hval : crossBL (paramTangent σ (γ 0) 0) T1' + crossBL T0' (paramTangent σ (γ 0) 1) =
        toLp 2 (ofLp T0' ⨯₃ ofLp (paramTangent σ p 1)) +
          toLp 2 (ofLp (paramTangent σ p 0) ⨯₃ ofLp T1') := by
      rw [hγ0, add_comm, crossBL_apply, crossBL_apply]
    rwa [hfn, hval] at hbl
  have harea : HasDerivAt (fun t ↦ ‖normalCross σ (γ t)‖)
      ((1 / 2 : ℝ) * ‖normalCross σ p‖ * S) 0 := by
    simpa only [areaElement_eq_norm_normalCross] using
      hasDerivAt_areaElement_comp hγ0 hγ hσ hnc
  have hnorm_ne : ‖normalCross σ p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
  have hinv : HasDerivAt (fun t ↦ ‖normalCross σ (γ t)‖⁻¹)
      (-((1 / 2 : ℝ) * ‖normalCross σ p‖ * S) / ‖normalCross σ p‖ ^ 2) 0 := by
    have h := harea.fun_inv (by rw [hγ0]; exact hnorm_ne)
    rwa [hγ0] at h
  have hprod := hinv.fun_smul hcross
  have hfn : (fun t ↦ ‖normalCross σ (γ t)‖⁻¹ • normalCross σ (γ t)) =
      fun t ↦ unitNormal σ (γ t) := by
    funext t; rw [unitNormal_def]
  have hsimp :
      (-((1 / 2 : ℝ) * ‖normalCross σ p‖ * S) / ‖normalCross σ p‖ ^ 2) • normalCross σ (γ 0) +
        ‖normalCross σ (γ 0)‖⁻¹ •
          (toLp 2 (ofLp T0' ⨯₃ ofLp (paramTangent σ p 1)) +
            toLp 2 (ofLp (paramTangent σ p 0) ⨯₃ ofLp T1')) =
      ‖normalCross σ p‖⁻¹ •
          (toLp 2 (ofLp T0' ⨯₃ ofLp (paramTangent σ p 1)) +
            toLp 2 (ofLp (paramTangent σ p 0) ⨯₃ ofLp T1')) -
        ((1 / 2 : ℝ) * S) • unitNormal σ p := by
    rw [hγ0, unitNormal_def, smul_smul, sub_eq_add_neg, add_comm, ← neg_smul]
    congr 2
    field_simp [hnorm_ne]
  rwa [hfn, add_comm, hsimp] at hprod

/-- **Orthogonality of unit-normal variations.** At a `C²` regular point (`normalCross σ p ≠ 0`),
any derivative vector `N'` of `t ↦ unitNormal σ (γ t)` at `0` is orthogonal to `unitNormal σ p`.
-/
theorem inner_unitNormal_deriv_eq_zero {σ : ℝ² → ℝ³} {γ : ℝ → ℝ²} {p v : ℝ²} {N' : ℝ³}
    (hγ0 : γ 0 = p) (hγ : HasDerivAt γ v 0) (hσ : ContDiffAt ℝ 2 σ p)
    (hnc : normalCross σ p ≠ 0)
    (hN : HasDerivAt (fun t ↦ unitNormal σ (γ t)) N' 0) :
    inner ℝ (unitNormal σ p) N' = 0 := by
  have harea_cont : ContinuousAt (fun t ↦ areaElement σ (γ t)) 0 :=
    (hasDerivAt_areaElement_comp hγ0 hγ hσ hnc).continuousAt
  have hev_ne : ∀ᶠ t in 𝓝 (0 : ℝ), normalCross σ (γ t) ≠ 0 := by
    have h0 : areaElement σ (γ 0) ≠ 0 := by
      rw [hγ0]; exact (areaElement_ne_zero_iff σ p).mpr hnc
    exact (harea_cont.eventually_ne h0).mono fun t ht ↦ (areaElement_ne_zero_iff σ (γ t)).mp ht
  have hev_one : (fun t ↦ inner ℝ (unitNormal σ (γ t)) (unitNormal σ (γ t))) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ (1 : ℝ) :=
    hev_ne.mono fun t ht ↦ inner_self_unitNormal_of_ne_zero ht
  have hd_inner : HasDerivAt (fun t ↦ inner ℝ (unitNormal σ (γ t)) (unitNormal σ (γ t)))
      (inner ℝ (unitNormal σ p) N' + inner ℝ N' (unitNormal σ p)) 0 := by
    simpa only [hγ0] using hN.inner ℝ hN
  have hd_zero : inner ℝ (unitNormal σ p) N' + inner ℝ N' (unitNormal σ p) = 0 :=
    hd_inner.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev_one)
  rw [real_inner_comm (unitNormal σ p) N'] at hd_zero
  linarith

end CurveVariations

/-! ### Surface divergence and speed-method area-element transport -/

section SurfaceDivergence

/-- Intrinsic surface divergence
`div_σ ϑ (p) = (areaElement σ p)⁻¹ * Curvilinear.divergence (fun α q ↦ areaElement σ q * ϑ q α) p`.
-/
def surfaceDiv (σ : ℝ² → ℝ³) (ϑ : ℝ² → ℝ²) (p : ℝ²) : ℝ :=
  (areaElement σ p)⁻¹ * Curvilinear.divergence (fun α q ↦ areaElement σ q * ϑ q α) p

theorem surfaceDiv_def (σ : ℝ² → ℝ³) (ϑ : ℝ² → ℝ²) (p : ℝ²) :
    surfaceDiv σ ϑ p =
      (areaElement σ p)⁻¹ * Curvilinear.divergence (fun α q ↦ areaElement σ q * ϑ q α) p := rfl

/-- **Product-rule expansion of the surface divergence.** At a `C²` regular point
(`normalCross σ p ≠ 0`) where `ϑ` is differentiable,
`surfaceDiv σ ϑ p = div ϑ(p) + (areaElement σ p)⁻¹ ∑_α ∂_α(areaElement σ)(p) * ϑ(p)_α`. -/
theorem surfaceDiv_eq_divergence_add_sum_partialDeriv {σ : ℝ² → ℝ³} {ϑ : ℝ² → ℝ²} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (hϑ : DifferentiableAt ℝ ϑ p) :
    surfaceDiv σ ϑ p =
      Curvilinear.divergence (fun α q ↦ ϑ q α) p +
        (areaElement σ p)⁻¹ *
          ∑ α : Fin 2, Curvilinear.partialDeriv α (areaElement σ) p * ϑ p α := by
  have harea_diff := differentiableAt_areaElement hσ hnc
  have harea_ne : areaElement σ p ≠ 0 := (areaElement_ne_zero_iff σ p).mpr hnc
  have hϑ_coord : ∀ α : Fin 2, DifferentiableAt ℝ (fun q ↦ ϑ q α) p := fun α ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) α).differentiableAt.comp p hϑ
  rw [surfaceDiv_def, Curvilinear.divergence_def, Curvilinear.divergence_def]
  have hsum :
      ∑ α : Fin 2, Curvilinear.partialDeriv α (fun q ↦ areaElement σ q * ϑ q α) p =
        (∑ α : Fin 2, Curvilinear.partialDeriv α (areaElement σ) p * ϑ p α) +
          areaElement σ p * ∑ α : Fin 2, Curvilinear.partialDeriv α (fun q ↦ ϑ q α) p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ Curvilinear.partialDeriv_mul harea_diff (hϑ_coord α) α
  rw [hsum, mul_add, ← mul_assoc, inv_mul_cancel₀ harea_ne, one_mul, add_comm]

/-- **Speed-method area-element transport derivative.** For a parameter-domain flow
`T : ℝ → ℝ² → ℝ²` with `T 0 p = p`, `J_{T 0}(p) = 1`, `∂_t|_{0} (T t p) = ϑ p`, and
`∂_t|_{0} J_{T t}(p) = J_ϑ(p)` at a `C²` regular point `p` with `ϑ` differentiable at `p`,
`d/dt|_{t=0} (areaElement σ (T t p) * jacobianDet (T t) p) = surfaceDiv σ ϑ p * areaElement σ p`.
-/
theorem hasDerivAt_areaElement_mul_jacobianDet_zero
    {σ : ℝ² → ℝ³} {T : ℝ → ℝ² → ℝ²} {ϑ : ℝ² → ℝ²} {p : ℝ²}
    (hT0 : T 0 p = p) (hJ0 : Curvilinear.jacobianMatrix (T 0) p = 1)
    (hT : HasDerivAt (fun t ↦ T t p) (ϑ p) 0)
    (hJ : HasDerivAt (fun t ↦ Curvilinear.jacobianMatrix (T t) p)
      (Curvilinear.jacobianMatrix ϑ p) 0)
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) (hϑ : DifferentiableAt ℝ ϑ p) :
    HasDerivAt (fun t ↦ areaElement σ (T t p) * Curvilinear.jacobianDet (T t) p)
      (surfaceDiv σ ϑ p * areaElement σ p) 0 := by
  have harea := hasDerivAt_areaElement_comp_eq_sum_partialDeriv hT0 hT hσ hnc
  have hdetJ : HasDerivAt (fun t ↦ Curvilinear.jacobianDet (T t) p)
      (Curvilinear.divergence (fun α q ↦ ϑ q α) p) 0 := by
    have hcomp := (Matrix.hasFDerivAt_det_one (n := Fin 2) (𝕜 := ℝ)).comp_hasDerivAt_of_eq 0
      hJ hJ0.symm
    have hfn : (Matrix.det ∘ fun t ↦ Curvilinear.jacobianMatrix (T t) p) =
        fun t ↦ Curvilinear.jacobianDet (T t) p :=
      funext fun t ↦ (Curvilinear.jacobianDet_eq_det (T t) p).symm
    rw [hfn] at hcomp
    refine hcomp.congr_deriv ?_
    change Matrix.trace (Curvilinear.jacobianMatrix ϑ p) = _
    rw [Matrix.trace, Curvilinear.divergence_def]
    exact Finset.sum_congr rfl fun α _ ↦ Curvilinear.jacobianMatrix_apply ϑ p α α
  have hprod := harea.mul hdetJ
  have hJdet0 : Curvilinear.jacobianDet (T 0) p = 1 := by
    rw [Curvilinear.jacobianDet_eq_det, hJ0, Matrix.det_one]
  have harea_ne : areaElement σ p ≠ 0 := (areaElement_ne_zero_iff σ p).mpr hnc
  refine hprod.congr_deriv ?_
  rw [hT0, hJdet0, mul_one, surfaceDiv_eq_divergence_add_sum_partialDeriv hσ hnc hϑ]
  field_simp [harea_ne]; ring

end SurfaceDivergence

/-! ### Concrete `ℝ² → ℝ³` witnesses -/

section Witnesses

/-- Standard flat horizontal plane parametrization `(u₀, u₁) ↦ (u₀, u₁, 0)` in `ℝ³`. -/
def flatPlaneParam (p : ℝ²) : ℝ³ := toLp 2 ![p 0, p 1, 0]

theorem flatPlaneParam_def (p : ℝ²) : flatPlaneParam p = toLp 2 ![p 0, p 1, 0] := rfl

private lemma fderiv_flatPlaneParam (q : ℝ²) :
    fderiv ℝ flatPlaneParam q =
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hfun : flatPlaneParam = fun p ↦
      P0 p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        P1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    funext p; ext k; fin_cases k <;> simp [flatPlaneParam_def, P0, P1]
  have h0 := (P0.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := (P1.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  rw [hfun, (h0.fun_add h1).fderiv]

private lemma paramTangent_flatPlaneParam (q : ℝ²) (i : Fin 2) :
    paramTangent flatPlaneParam q i =
      if i = 0 then EuclideanSpace.single (0 : Fin 3) 1
      else EuclideanSpace.single (1 : Fin 3) 1 := by
  rw [paramTangent_def, fderiv_flatPlaneParam]; fin_cases i <;> ext k <;> simp

private lemma paramSecondDeriv_flatPlaneParam (q : ℝ²) (i j : Fin 2) :
    paramSecondDeriv flatPlaneParam q i j = 0 := by
  rw [paramSecondDeriv_def]
  have hconst : (fun r ↦ paramTangent flatPlaneParam r j) =
      fun _ ↦ if j = 0 then EuclideanSpace.single (0 : Fin 3) 1
        else EuclideanSpace.single (1 : Fin 3) 1 :=
    funext fun r ↦ paramTangent_flatPlaneParam r j
  rw [hconst, (hasFDerivAt_const _ q).fderiv]; simp

/-- The flat plane has constant area element `1` everywhere. -/
@[simp]
theorem areaElement_flatPlaneParam (p : ℝ²) : areaElement flatPlaneParam p = 1 := by
  have hI : firstFundForm flatPlaneParam p = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [firstFundForm_apply, paramTangent_flatPlaneParam, EuclideanSpace.inner_single_left,
        EuclideanSpace.single]
  rw [areaElement_def, hI, Matrix.det_one, Real.sqrt_one]

/-- All Christoffel symbols of the second kind vanish on the flat plane. -/
@[simp]
theorem christoffelSecond_flatPlaneParam (p : ℝ²) (k i j : Fin 2) :
    christoffelSecond flatPlaneParam p k i j = 0 := by
  simp [christoffelSecond_def, christoffelFirst_def, paramSecondDeriv_flatPlaneParam]

/-- On the flat plane, `surfaceDiv` coincides with the Euclidean `Curvilinear.divergence`. -/
theorem surfaceDiv_flatPlaneParam (ϑ : ℝ² → ℝ²) (p : ℝ²) :
    surfaceDiv flatPlaneParam ϑ p = Curvilinear.divergence (fun α q ↦ ϑ q α) p := by
  simp [surfaceDiv_def, areaElement_flatPlaneParam]

/-- Parabolic cylinder parametrization `(u₀, u₁) ↦ (u₀, u₁, (1 / 2) u₀²)` in `ℝ³`. -/
def parabolicCylinderParam (p : ℝ²) : ℝ³ := toLp 2 ![p 0, p 1, (1 / 2 : ℝ) * (p 0) ^ 2]

theorem parabolicCylinderParam_def (p : ℝ²) :
    parabolicCylinderParam p = toLp 2 ![p 0, p 1, (1 / 2 : ℝ) * (p 0) ^ 2] := rfl

private lemma parabolicCylinderParam_eq_sum :
    parabolicCylinderParam = fun p ↦
      PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 p •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1 p •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        ((1 / 2 : ℝ) * (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 p *
          PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0 p)) •
          EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  funext p; ext k; fin_cases k <;> simp [parabolicCylinderParam_def, sq]

/-- The parabolic cylinder parametrization is smooth everywhere. -/
theorem contDiff_parabolicCylinderParam : ContDiff ℝ (2 : ℕ) parabolicCylinderParam := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  rw [parabolicCylinderParam_eq_sum]
  exact ((P0.contDiff.smul contDiff_const).add (P1.contDiff.smul contDiff_const)).add
    ((contDiff_const.mul (P0.contDiff.mul P0.contDiff)).smul contDiff_const)

private lemma fderiv_parabolicCylinderParam (q : ℝ²) :
    fderiv ℝ parabolicCylinderParam q =
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) +
        ((q 0 • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (2 : Fin 3) 1)) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have h0 := (P0.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := (P1.hasFDerivAt (x := q)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have hq0 : HasFDerivAt (fun p ↦ (1 / 2 : ℝ) * (P0 p * P0 p)) (q 0 • P0) q := by
    convert ((P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q))).const_mul (1 / 2 : ℝ) using 1
    ext v; simp [P0]; ring
  rw [parabolicCylinderParam_eq_sum,
    ((h0.fun_add h1).fun_add (hq0.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).fderiv]

private lemma paramTangent_parabolicCylinderParam (q : ℝ²) (i : Fin 2) :
    paramTangent parabolicCylinderParam q i =
      if i = 0 then
        EuclideanSpace.single (0 : Fin 3) 1 + q 0 • EuclideanSpace.single (2 : Fin 3) 1
      else EuclideanSpace.single (1 : Fin 3) 1 := by
  rw [paramTangent_def, fderiv_parabolicCylinderParam]
  fin_cases i <;> ext k <;> simp

private lemma paramSecondDeriv_parabolicCylinderParam (q : ℝ²) (i j : Fin 2) :
    paramSecondDeriv parabolicCylinderParam q i j =
      if i = 0 ∧ j = 0 then EuclideanSpace.single (2 : Fin 3) 1 else 0 := by
  rw [paramSecondDeriv_def]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  fin_cases j <;> dsimp
  · have hfun : (fun r ↦ paramTangent parabolicCylinderParam r 0) = fun r ↦ e0 + P0 r • e2 := by
      funext r; simp [paramTangent_parabolicCylinderParam, e0, e2, P0]
    have hd : HasFDerivAt (fun r ↦ e0 + P0 r • e2) (P0.smulRight e2) q := by
      simpa using (hasFDerivAt_const e0 q).fun_add ((P0.hasFDerivAt (x := q)).smul_const e2)
    rw [hfun, hd.fderiv]
    fin_cases i <;> simp [P0, e2]
  · have hfun : (fun r ↦ paramTangent parabolicCylinderParam r 1) = fun _ ↦ e1 := by
      funext r; simp [paramTangent_parabolicCylinderParam, e1]
    rw [hfun, (hasFDerivAt_const e1 q).fderiv]
    fin_cases i <;> simp

/-- Explicit cross-product normal of the parabolic cylinder at any `p : ℝ²`. -/
theorem normalCross_parabolicCylinderParam (p : ℝ²) :
    normalCross parabolicCylinderParam p = toLp 2 ![-p 0, 0, 1] := by
  rw [normalCross_def, paramTangent_parabolicCylinderParam, paramTangent_parabolicCylinderParam]
  ext k; fin_cases k <;> simp [cross_apply]

/-- The parabolic cylinder is regular (`normalCross ≠ 0`) at every point `p : ℝ²`. -/
theorem normalCross_parabolicCylinderParam_ne_zero (p : ℝ²) :
    normalCross parabolicCylinderParam p ≠ 0 := by
  rw [normalCross_parabolicCylinderParam]
  intro h; have h2 := congrArg (fun x : ℝ³ ↦ x 2) h; simp at h2

/-- Explicit first fundamental form of the parabolic cylinder: `diag(1 + (p 0)^2, 1)`. -/
theorem firstFundForm_parabolicCylinderParam (p : ℝ²) :
    firstFundForm parabolicCylinderParam p =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 1 + (p 0) ^ 2
        else if i = 1 ∧ j = 1 then 1
        else 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [firstFundForm_apply, paramTangent_parabolicCylinderParam,
      Matrix.of_apply, and_self, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    simp [EuclideanSpace.single, sq]
  · simp [firstFundForm_apply, paramTangent_parabolicCylinderParam, inner_add_left,
      real_inner_smul_left, EuclideanSpace.inner_single_left, EuclideanSpace.single]
  · simp [firstFundForm_apply, paramTangent_parabolicCylinderParam, inner_add_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.single]
  · simp [firstFundForm_apply, paramTangent_parabolicCylinderParam, EuclideanSpace.single]

/-- The parabolic cylinder has area element `√(1 + (p 0)^2)` at every `p : ℝ²`. -/
theorem areaElement_parabolicCylinderParam (p : ℝ²) :
    areaElement parabolicCylinderParam p = √(1 + (p 0) ^ 2) := by
  rw [areaElement_def, firstFundForm_parabolicCylinderParam, Matrix.det_fin_two]; simp

/-- **Nonzero Christoffel symbol witness.** On the parabolic cylinder at `(1, 0)`,
`christoffelSecond parabolicCylinderParam (toLp 2 ![1, 0]) 0 0 0 = 1 / 2`. -/
theorem christoffelSecond_parabolicCylinderParam_one_zero :
    christoffelSecond parabolicCylinderParam (toLp 2 ![1, 0]) 0 0 0 = 1 / 2 := by
  let p0 : ℝ² := toLp 2 ![1, 0]
  have hI : firstFundForm parabolicCylinderParam p0 =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (2 : ℝ) else if i = 1 ∧ j = 1 then 1 else 0 := by
    rw [firstFundForm_parabolicCylinderParam]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [p0]
  have hinv_eq : invFirstFundForm parabolicCylinderParam p0 =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (1 / 2 : ℝ) else if i = 1 ∧ j = 1 then 1 else 0 := by
    rw [invFirstFundForm_def]
    refine Matrix.inv_eq_left_inv ?_
    rw [hI]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [christoffelSecond_def, Fin.sum_univ_two, hinv_eq]
  simp [christoffelFirst_def, paramSecondDeriv_parabolicCylinderParam,
    paramTangent_parabolicCylinderParam, inner_add_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.single]

/-- **Nonzero Christoffel witness (inequality form).** -/
theorem christoffelSecond_parabolicCylinderParam_one_zero_ne_zero :
    christoffelSecond parabolicCylinderParam (toLp 2 ![1, 0]) 0 0 0 ≠ 0 := by
  rw [christoffelSecond_parabolicCylinderParam_one_zero]; norm_num

/-- **Nonzero unit-normal curve variation witness.** Along `t ↦ t • e₀` through `0`, the unit
normal of the parabolic cylinder has derivative `(-1, 0, 0) ≠ 0` at `t = 0`. -/
theorem hasDerivAt_unitNormal_parabolicCylinderParam_zero :
    HasDerivAt
      (fun t : ℝ ↦ unitNormal parabolicCylinderParam (t • EuclideanSpace.single (0 : Fin 2) 1))
      (toLp 2 ![-1, 0, 0]) 0 := by
  let e0 : ℝ² := EuclideanSpace.single 0 1
  have hγ : HasDerivAt (fun t : ℝ ↦ t • e0) e0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e0
  have hσ : ContDiffAt ℝ 2 parabolicCylinderParam 0 := contDiff_parabolicCylinderParam.contDiffAt
  have hN := hasDerivAt_unitNormal_comp (zero_smul ℝ e0) hγ hσ
    (normalCross_parabolicCylinderParam_ne_zero 0)
  have hnorm : ‖normalCross parabolicCylinderParam 0‖ = 1 := by
    rw [← areaElement_eq_norm_normalCross, areaElement_parabolicCylinderParam]; simp
  have hpd : ∀ l a b : Fin 2,
      Curvilinear.partialDeriv l (fun q ↦ firstFundForm parabolicCylinderParam q b a) 0 = 0 := by
    intro l a b
    rw [partialDeriv_firstFundForm_eq hσ l b a]
    simp only [christoffelFirst_def, paramSecondDeriv_parabolicCylinderParam,
      paramTangent_parabolicCylinderParam]
    fin_cases l <;> fin_cases a <;> fin_cases b <;>
      simp [EuclideanSpace.inner_single_left, EuclideanSpace.single]
  have hT0' : ∑ l : Fin 2, e0 l • paramSecondDeriv parabolicCylinderParam 0 l 0 =
      EuclideanSpace.single (2 : Fin 3) 1 := by
    rw [Fin.sum_univ_two]; simp [e0, paramSecondDeriv_parabolicCylinderParam]
  have hT1' : ∑ l : Fin 2, e0 l • paramSecondDeriv parabolicCylinderParam 0 l 1 = 0 := by
    rw [Fin.sum_univ_two]; simp [e0, paramSecondDeriv_parabolicCylinderParam]
  refine hN.congr_deriv ?_
  rw [hnorm, inv_one, one_smul, hT0', hT1']
  simp only [hpd, mul_zero, zero_mul, Finset.sum_const_zero, zero_smul, sub_zero,
    paramTangent_parabolicCylinderParam, ↓reduceIte, Fin.isValue, one_ne_zero]
  ext k; fin_cases k <;> simp [cross_apply, EuclideanSpace.single]

end Witnesses

end ParametricSurface

end
