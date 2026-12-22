module

public import PaperLib.Analysis.ContinuousFrame.Measurable
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosSemidef.Basic
/-!
# Euclidean Continuous Frames, Gramians, and Frame Topology

Coordinate isomorphism `Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ ≃ₗᵢ[𝕜] PiLp 2 (fun _ : Fin n ↦ Lp 𝕜 2 μ)`,
Gramian representations of Euclidean and extended Rayleigh quotients, Richter PSD trace bounds,
characterizations of Euclidean continuous frames and Parseval frames, diagonal dominance in
`Fin 2`, Hilbert-space tuple topology, Euclidean frame-set topology, and `Fin 2` witnesses.

## Main declarations

- Coordinate isomorphism & Gramians (`InnerProductSpace`): `lpEuclideanEquiv`,
  `lpEuclideanEquiv_apply`, `lpEuclideanEquiv_symm_apply`, `coeFn_lpEuclideanEquiv_apply`,
  `coeFn_lpEuclideanEquiv_symm`, `lpCoord`, `continuous_lpCoord`, `lpGram`, `continuous_lpGram`,
  `isHermitian_lpGram`, `posSemidef_lpGram`, `continuous_det_lpGram`.
- Rayleigh quotients & Richter trace bounds (`InnerProductSpace`): `continuousFrameQuotient`,
  `lpFrameQuotient`, `lpExtendedFrameQuotient`, `lpFrameQuotient_eq_sum_div`,
  `lpFrameQuotient_eq_re_trace_div`, `ofReal_lpFrameQuotient_eq_trace_div`,
  `lpFrameQuotient_eq_norm_sum_conj_smul_sq_div`, `lpExtendedFrameQuotient_eq_sum_div`,
  `lpExtendedFrameQuotient_eq_re_trace_div`, `ofReal_lpExtendedFrameQuotient_eq_trace_div`,
  `minEigenvalue`, `maxEigenvalue`, `re_trace_mul_nonneg_of_posSemidef`,
  `minEigenvalue_mul_re_trace_le_re_trace_mul`, `re_trace_mul_le_maxEigenvalue_mul_re_trace`,
  `minEigenvalue_le_lpFrameQuotient`, `minEigenvalue_le_lpExtendedFrameQuotient`,
  `minEigenvalue_pos_of_posSemidef_of_det_ne_zero`.
- Characterizations of Euclidean frames (`InnerProductSpace`):
  `forall_measurable_inner_euclidean_iff_measurable`,
    `isMeasurableContinuousBessel_euclidean_iff_memLp`,
  `isMeasurableContinuousFrame_euclidean_iff_memLp_and_quotient`,
  `isMeasurableContinuousFrame_euclidean_iff_linearIndependent`,
  `isMeasurableContinuousFrame_coeFn_iff_linearIndependent`,
    `isMeasurableContinuousFrame_coeFn_iff_det_ne_zero`,
  `isMeasurableContinuousFrame_coeFn_iff_re_det_pos`,
    `isMeasurableContinuousParsevalFrame_euclidean_iff_gram_eq_one`,
  `isMeasurableContinuousParsevalFrame_coeFn_iff_lpGram_eq_one`,
  `isMeasurableContinuousFrame_finTwo_of_norm_inner_lt_min`.
- Topology & witnesses (`InnerProductSpace`): `exists_linearIndependent_of_le_rank`,
  `exists_orthonormal_of_le_rank`, `exists_orthonormal_mem_orthogonal_of_add_le_rank`,
  `continuous_gram`, `isOpen_setOf_linearIndependent_fin`, `isClosed_setOf_orthonormal_fin`,
  `dense_setOf_linearIndependent_fin_of_le_rank`,
  `polygonal_connected_setOf_linearIndependent_fin_of_three_mul_le_rank`,
  `joinedIn_polygonal_setOf_linearIndependent_fin_of_three_mul_le_rank`,
  `isPathConnected_setOf_linearIndependent_fin_of_three_mul_le_rank`,
  `isPathConnected_setOf_orthonormal_fin_of_three_mul_le_rank`, `continuousFrameSetLp`,
  `continuousParsevalFrameSetLp`, `isOpen_continuousFrameSetLp`,
  `nonempty_continuousFrameSetLp_of_le_rank`, `dense_continuousFrameSetLp_of_le_rank`,
  `polygonal_connected_continuousFrameSetLp_of_three_mul_le_rank`,
  `isPathConnected_continuousFrameSetLp_of_three_mul_le_rank`,
  `isClosed_continuousParsevalFrameSetLp`, `isBounded_continuousParsevalFrameSetLp`,
  `nonempty_continuousParsevalFrameSetLp_of_le_rank`,
  `isPathConnected_continuousParsevalFrameSetLp_of_three_mul_le_rank`, `continuousParsevalUnitLp`,
  `continuousParsevalUnitLp_mem_continuousParsevalFrameSetLp`, `finTwoSharpFrame`,
  `finTwoSharpFrame_mem_continuousFrameSetLp`, `not_norm_inner_lt_min_finTwoSharpFrame`,
  `continuousFrameSetLp_unit_eq_empty`, `not_isConnected_continuousFrameSetLp_finTwo_count`,
  `not_isConnected_continuousParsevalFrameSetLp_finTwo_count`.

## References

* Nizar El Idrissi, *The topology of finite and infinite-dimensional Stiefel manifolds and the
  relation to Grassmannians*, arXiv:2311.11800 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap Matrix
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate ComplexOrder

namespace InnerProductSpace

open PaperLib.InnerProductSpace

/-! ### Coordinate isomorphism and Gramians on `L²(X, μ; 𝕜ⁿ)` -/
section CoordinateEquiv
variable {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {n : ℕ}

private def lpEuclideanFun (μ : Measure X) (n : ℕ) :
    Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ →ₗ[𝕜] PiLp 2 (fun _ : Fin n ↦ Lp 𝕜 2 μ) where
  toFun u := WithLp.toLp 2 fun k ↦ (EuclideanSpace.proj (𝕜 := 𝕜) k).compLpL 2 μ u
  map_add' _ _ := PiLp.ext fun _ ↦ by simp
  map_smul' _ _ := PiLp.ext fun _ ↦ by simp

private def lpEuclideanInv (μ : Measure X) (n : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ Lp 𝕜 2 μ) →ₗ[𝕜] Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ where
  toFun f := ∑ k : Fin n,
    (ContinuousLinearMap.toSpanSingleton 𝕜 (EuclideanSpace.single k (1 : 𝕜))).compLpL 2 μ (f k)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

private lemma coeFn_lpEuclideanInv_aux (f : PiLp 2 (fun _ : Fin n ↦ Lp 𝕜 2 μ)) :
    ⇑(lpEuclideanInv (𝕜 := 𝕜) μ n f) =ᵐ[μ] fun x ↦ WithLp.toLp 2 fun k ↦ f k x := by
  let g : Fin n → Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ := fun k ↦
    (ContinuousLinearMap.toSpanSingleton 𝕜 (EuclideanSpace.single k (1 : 𝕜))).compLpL 2 μ (f k)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ g, Filter.eventually_all.mpr fun k : Fin n ↦
    ((ContinuousLinearMap.toSpanSingleton 𝕜 (EuclideanSpace.single k (1 : 𝕜))).coeFn_compLpL
      (f k)).mono fun _ hx ↦ by simpa [toSpanSingleton_apply] using hx] with x hxs hxt
  change (⇑(∑ k : Fin n, g k)) x = _; rw [hxs]; refine PiLp.ext fun j ↦ ?_
  rw [Finset.sum_apply, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp [g, hxt, PiLp.single_apply]

private lemma lpEuclidean_left_inv (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :
    lpEuclideanInv (𝕜 := 𝕜) μ n (lpEuclideanFun (𝕜 := 𝕜) μ n u) = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpEuclideanInv_aux (lpEuclideanFun (𝕜 := 𝕜) μ n u),
    Filter.eventually_all.mpr fun k : Fin n ↦ (EuclideanSpace.proj (𝕜 := 𝕜) k).coeFn_compLpL u]
    with x hx1 hx2
  rw [hx1]; exact PiLp.ext fun k ↦ by simpa [lpEuclideanFun] using hx2 k

private lemma lpEuclidean_right_inv (f : PiLp 2 (fun _ : Fin n ↦ Lp 𝕜 2 μ)) :
    lpEuclideanFun (𝕜 := 𝕜) μ n (lpEuclideanInv (𝕜 := 𝕜) μ n f) = f := by
  refine PiLp.ext fun k ↦ Lp.ext ?_
  filter_upwards [(EuclideanSpace.proj (𝕜 := 𝕜) k).coeFn_compLpL (lpEuclideanInv (𝕜 := 𝕜) μ n f),
    coeFn_lpEuclideanInv_aux f] with x hx1 hx2
  change ((EuclideanSpace.proj (𝕜 := 𝕜) k).compLpL 2 μ (lpEuclideanInv (𝕜 := 𝕜) μ n f)) x = f k x
  rw [hx1, hx2]; simp

private lemma lpEuclidean_inner_map (u v : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :
    ⟪lpEuclideanFun (𝕜 := 𝕜) μ n u, lpEuclideanFun (𝕜 := 𝕜) μ n v⟫_𝕜 = ⟪u, v⟫_𝕜 := by
  rw [PiLp.inner_apply, L2.inner_def]
  have hae : ∀ k : Fin n, (fun x ↦ ⟪lpEuclideanFun (𝕜 := 𝕜) μ n u k x,
      lpEuclideanFun (𝕜 := 𝕜) μ n v k x⟫_𝕜) =ᵐ[μ] fun x ↦ ⟪u x k, v x k⟫_𝕜 := fun k ↦ by
    filter_upwards [(EuclideanSpace.proj (𝕜 := 𝕜) k).coeFn_compLpL u,
      (EuclideanSpace.proj (𝕜 := 𝕜) k).coeFn_compLpL v] with x hxu hxv
    simp [lpEuclideanFun, hxu, hxv]
  simp_rw [L2.inner_def]
  rw [Finset.sum_congr rfl fun k _ ↦ integral_congr_ae (hae k), ← integral_finsetSum _ fun k _ ↦
    (L2.integrable_inner (lpEuclideanFun (𝕜 := 𝕜) μ n u k)
      (lpEuclideanFun (𝕜 := 𝕜) μ n v k)).congr (hae k)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (PiLp.inner_apply (u x) (v x)).symm)

variable (𝕜 μ n) in
/-- Linear isometric equivalence `Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ ≃ₗᵢ[𝕜] PiLp 2 ...`. -/
def lpEuclideanEquiv :
    Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ ≃ₗᵢ[𝕜] PiLp 2 (fun _ : Fin n ↦ Lp 𝕜 2 μ) :=
  LinearEquiv.isometryOfInner
    { toLinearMap := lpEuclideanFun (𝕜 := 𝕜) μ n, invFun := lpEuclideanInv (𝕜 := 𝕜) μ n
      left_inv := lpEuclidean_left_inv, right_inv := lpEuclidean_right_inv }
    lpEuclidean_inner_map
/-- Forward coordinate evaluation of `lpEuclideanEquiv`. -/
@[simp] theorem lpEuclideanEquiv_apply (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (k : Fin n) :
    lpEuclideanEquiv 𝕜 μ n u k = (EuclideanSpace.proj (𝕜 := 𝕜) k).compLpL 2 μ u := by rfl
/-- Inverse evaluation of `lpEuclideanEquiv`. -/
theorem lpEuclideanEquiv_symm_apply (f : PiLp 2 (fun _ : Fin n ↦ Lp 𝕜 2 μ)) :
    (lpEuclideanEquiv 𝕜 μ n).symm f = ∑ k : Fin n,
      (ContinuousLinearMap.toSpanSingleton 𝕜 (EuclideanSpace.single k (1 : 𝕜))).compLpL 2 μ
        (f k) := by rfl
/-- Almost-everywhere coordinate evaluation of `lpEuclideanEquiv`. -/
theorem coeFn_lpEuclideanEquiv_apply (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (k : Fin n) :
    ⇑(lpEuclideanEquiv 𝕜 μ n u k) =ᵐ[μ] fun x ↦ u x k :=
  ((EuclideanSpace.proj (𝕜 := 𝕜) k).coeFn_compLpL u).mono fun _ hx ↦ by simpa using hx
/-- Almost-everywhere evaluation of `(lpEuclideanEquiv 𝕜 μ n).symm f`. -/
theorem coeFn_lpEuclideanEquiv_symm (f : PiLp 2 (fun _ : Fin n ↦ Lp 𝕜 2 μ)) :
    ⇑((lpEuclideanEquiv 𝕜 μ n).symm f) =ᵐ[μ] fun x ↦ WithLp.toLp 2 fun k ↦ f k x :=
  coeFn_lpEuclideanInv_aux f

/-- The `k`-th `L²` scalar coordinate of `u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ`. -/
def lpCoord (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (k : Fin n) : Lp 𝕜 2 μ :=
  lpEuclideanEquiv 𝕜 μ n u k
/-- Definitional equation for `InnerProductSpace.lpCoord`. -/
theorem lpCoord_def (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (k : Fin n) :
    lpCoord u k = lpEuclideanEquiv 𝕜 μ n u k := by rfl
/-- `lpCoord` of zero is zero. -/
@[simp] theorem lpCoord_zero (k : Fin n) : lpCoord (0 : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) k = 0 :=
  by simp [lpCoord_def]
/-- `lpCoord` preserves addition. -/
@[simp] theorem lpCoord_add (u v : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (k : Fin n) :
    lpCoord (u + v) k = lpCoord u k + lpCoord v k := by simp [lpCoord_def]
/-- `lpCoord` preserves subtraction. -/
@[simp] theorem lpCoord_sub (u v : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (k : Fin n) :
    lpCoord (u - v) k = lpCoord u k - lpCoord v k := by simp [lpCoord_def]
/-- `lpCoord` preserves negation. -/
@[simp] theorem lpCoord_neg (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (k : Fin n) :
    lpCoord (-u) k = -lpCoord u k := by simp [lpCoord_def]
/-- `lpCoord` preserves scalar multiplication. -/
@[simp] theorem lpCoord_smul (c : 𝕜) (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (k : Fin n) :
    lpCoord (c • u) k = c • lpCoord u k := by simp [lpCoord_def]
/-- `lpCoord` is right-inverse to `(lpEuclideanEquiv 𝕜 μ n).symm`. -/
@[simp] theorem lpCoord_lpEuclideanEquiv_symm (f : PiLp 2 (fun _ : Fin n ↦ Lp 𝕜 2 μ))
    (k : Fin n) : lpCoord ((lpEuclideanEquiv 𝕜 μ n).symm f) k = f k := by
  rw [lpCoord_def, LinearIsometryEquiv.apply_symm_apply]
/-- Almost-everywhere evaluation of `lpCoord u k`. -/
theorem coeFn_lpCoord (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (k : Fin n) :
    ⇑(lpCoord u k) =ᵐ[μ] fun x ↦ u x k := coeFn_lpEuclideanEquiv_apply u k
/-- Continuity of `u ↦ lpCoord u k`. -/
theorem continuous_lpCoord (k : Fin n) :
    Continuous fun u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ ↦ lpCoord u k :=
  ((EuclideanSpace.proj (𝕜 := 𝕜) k).compLpL 2 μ).continuous
/-- Pythagorean decomposition `‖u‖ ^ 2 = ∑ k, ‖lpCoord u k‖ ^ 2` in `L²`. -/
theorem norm_sq_eq_sum_norm_lpCoord_sq (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :
    ‖u‖ ^ 2 = ∑ k : Fin n, ‖lpCoord u k‖ ^ 2 := by
  rw [← (lpEuclideanEquiv 𝕜 μ n).norm_map u, PiLp.norm_sq_eq_of_L2]; rfl
/-- Squared `L²` norm equals the integral of pointwise squared norms. -/
theorem integral_norm_sq_coeFn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (u : Lp E 2 μ) : (∫ x, ‖u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), show ⟪u, u⟫_𝕜 = ((∫ x, ‖u x‖ ^ 2 ∂μ : ℝ) : 𝕜) by
    rw [L2.inner_def, integral_congr_ae (Eventually.of_forall fun x ↦ by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]), integral_ofReal], RCLike.ofReal_re]
/-- Gramian matrix `lpGram u := Matrix.gram 𝕜 (lpCoord u)`. -/
def lpGram (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.gram 𝕜 (lpCoord u)
/-- Definitional equation for `InnerProductSpace.lpGram`. -/
theorem lpGram_def (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) : lpGram u = Matrix.gram 𝕜 (lpCoord u) :=
  by rfl
/-- Entrywise evaluation of `lpGram`. -/
@[simp] theorem lpGram_apply (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (i j : Fin n) :
    lpGram u i j = ⟪lpCoord u i, lpCoord u j⟫_𝕜 := by rfl
/-- `lpGram u` is Hermitian. -/
theorem isHermitian_lpGram (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) : (lpGram u).IsHermitian :=
  Matrix.isHermitian_gram 𝕜 (lpCoord u)
/-- `lpGram u` is positive semidefinite. -/
theorem posSemidef_lpGram (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) : (lpGram u).PosSemidef :=
  Matrix.posSemidef_gram 𝕜 (lpCoord u)
/-- Continuity of `u ↦ lpGram u`. -/
theorem continuous_lpGram :
    Continuous (lpGram : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ → Matrix (Fin n) (Fin n) 𝕜) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_inner.comp₂ (continuous_lpCoord i) (continuous_lpCoord j)
/-- Continuity of `u ↦ (lpGram u).det`. -/
theorem continuous_det_lpGram :
    Continuous fun u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ ↦ (lpGram u).det :=
  continuous_lpGram.matrix_det
/-- Trace of `lpGram u` equals `‖u‖ ^ 2` in `𝕜`. -/
theorem trace_lpGram (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :
    (lpGram u).trace = ((‖u‖ ^ 2 : ℝ) : 𝕜) := by
  rw [Matrix.trace, norm_sq_eq_sum_norm_lpCoord_sq]; push_cast
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.diag_apply, inner_self_eq_norm_sq_to_K]
/-- Real part of the trace of `lpGram u` equals `‖u‖ ^ 2`. -/
theorem re_trace_lpGram (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :
    RCLike.re (lpGram u).trace = ‖u‖ ^ 2 := by rw [trace_lpGram, RCLike.ofReal_re]
end CoordinateEquiv
/-! ### Rayleigh quotients, Gramian formulas, and Richter's PSD trace lower bound -/

section QuotientsAndRichter
variable {𝕜 X Y : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {n : ℕ}

variable (𝕜) in
/-- Rayleigh quotient `N(v; u) = (∫ x, ‖⟪v, u x⟫_𝕜‖ ^ 2 ∂μ) / ‖v‖ ^ 2`. -/
def continuousFrameQuotient (u : X → EuclideanSpace 𝕜 (Fin n)) (μ : Measure X)
    (v : EuclideanSpace 𝕜 (Fin n)) : ℝ := (∫ x, ‖⟪v, u x⟫_𝕜‖ ^ 2 ∂μ) / ‖v‖ ^ 2
variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.continuousFrameQuotient`. -/
theorem continuousFrameQuotient_def (u : X → EuclideanSpace 𝕜 (Fin n)) (μ : Measure X)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    continuousFrameQuotient 𝕜 u μ v = (∫ x, ‖⟪v, u x⟫_𝕜‖ ^ 2 ∂μ) / ‖v‖ ^ 2 := by rfl
/-- Rayleigh quotient `N(v; u)` for `u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ`. -/
def lpFrameQuotient (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (v : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  (∫ x, ‖⟪v, u x⟫_𝕜‖ ^ 2 ∂μ) / ‖v‖ ^ 2
/-- Definitional equation for `InnerProductSpace.lpFrameQuotient`. -/
theorem lpFrameQuotient_def (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    lpFrameQuotient u v = (∫ x, ‖⟪v, u x⟫_𝕜‖ ^ 2 ∂μ) / ‖v‖ ^ 2 := by rfl
/-- Coincidence of `continuousFrameQuotient` and `lpFrameQuotient` on `Lp` representatives. -/
@[simp] theorem continuousFrameQuotient_coeFn (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    continuousFrameQuotient 𝕜 u μ v = lpFrameQuotient u v := by rfl
/-- Extended test-space Rayleigh quotient `N(vY; u)` against `vY`. -/
def lpExtendedFrameQuotient (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ)
    (vY : Lp (EuclideanSpace 𝕜 (Fin n)) 2 ν) : ℝ :=
  (∫ p : X × Y, ‖⟪vY p.2, u p.1⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) / (∫ y, ‖vY y‖ ^ 2 ∂ν)
/-- Definitional equation for `InnerProductSpace.lpExtendedFrameQuotient`. -/
theorem lpExtendedFrameQuotient_def (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ)
    (vY : Lp (EuclideanSpace 𝕜 (Fin n)) 2 ν) :
    lpExtendedFrameQuotient u vY =
      (∫ p : X × Y, ‖⟪vY p.2, u p.1⟫_𝕜‖ ^ 2 ∂(μ.prod ν)) / (∫ y, ‖vY y‖ ^ 2 ∂ν) := by rfl

private lemma ofReal_norm_inner_sq_expand (w z : EuclideanSpace 𝕜 (Fin n)) :
    ((‖⟪w, z⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) =
      ∑ k : Fin n, ∑ l : Fin n, (star (w k) * w l) * (star (z l) * z k) := by
  rw [show ((‖⟪w, z⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) = ⟪w, z⟫_𝕜 * star ⟪w, z⟫_𝕜 by
    rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow], PiLp.inner_apply, star_sum]
  simp_rw [RCLike.inner_apply, RCLike.star_def, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma ofReal_integral_norm_inner_sq_eq_sum (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    ((∫ x, ‖⟪v, u x⟫_𝕜‖ ^ 2 ∂μ : ℝ) : 𝕜) =
      ∑ k : Fin n, ∑ l : Fin n, star (v k) * v l * ⟪lpCoord u l, lpCoord u k⟫_𝕜 := by
  rw [← integral_ofReal]
  have hae : (fun x ↦ ((‖⟪v, u x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) =ᵐ[μ] fun x ↦
      ∑ k : Fin n, ∑ l : Fin n, star (v k) * v l * ⟪lpCoord u l x, lpCoord u k x⟫_𝕜 := by
    filter_upwards [Filter.eventually_all.mpr (coeFn_lpCoord u)] with x hx
    rw [ofReal_norm_inner_sq_expand]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [hx k, hx l, RCLike.inner_apply', RCLike.star_def, mul_assoc]
  rw [integral_congr_ae hae, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
    (L2.integrable_inner (lpCoord u l) (lpCoord u k)).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ (L2.integrable_inner (lpCoord u l) (lpCoord u k)).const_mul _]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, ← L2.inner_def]

private lemma ofReal_integral_norm_inner_sq_eq_trace (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    ((∫ x, ‖⟪v, u x⟫_𝕜‖ ^ 2 ∂μ : ℝ) : 𝕜) = (Matrix.gram 𝕜 (fun k ↦ v k) * lpGram u).trace := by
  rw [ofReal_integral_norm_inner_sq_eq_sum, Matrix.trace]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Matrix.gram_apply, lpGram_apply, RCLike.inner_apply', RCLike.star_def]

/-- Synthesized `L²`-norm numerator formula for `∫ x, ‖⟪v, u x⟫_𝕜‖ ^ 2 ∂μ`. -/
theorem integral_norm_inner_sq_eq_norm_sum_conj_smul_sq (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ)
    (v : EuclideanSpace 𝕜 (Fin n)) :
    (∫ x, ‖⟪v, u x⟫_𝕜‖ ^ 2 ∂μ) = ‖∑ k : Fin n, star (v k) • lpCoord u k‖ ^ 2 := by
  have h1 : ((‖∑ k : Fin n, star (v k) • lpCoord u k‖ ^ 2 : ℝ) : 𝕜) =
      ∑ k : Fin n, ∑ l : Fin n, star (v k) * v l * ⟪lpCoord u l, lpCoord u k⟫_𝕜 := by
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.star_def, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [← RCLike.star_def, star_star]; ring
  have h2 := congrArg RCLike.re (ofReal_integral_norm_inner_sq_eq_sum u v)
  have h3 := congrArg RCLike.re h1
  rw [RCLike.ofReal_re] at h2 h3; exact h2.trans h3.symm

private lemma re_trace_gram_vec (v : EuclideanSpace 𝕜 (Fin n)) :
    RCLike.re (Matrix.gram 𝕜 (fun k ↦ v k)).trace = ‖v‖ ^ 2 := by
  rw [Matrix.trace, map_sum, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp [Matrix.diag_apply, Matrix.gram_apply, inner_self_eq_norm_sq_to_K]

/-- Gramian sum-form formula for `lpFrameQuotient` when `v ≠ 0`. -/
theorem lpFrameQuotient_eq_sum_div (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ)
    {v : EuclideanSpace 𝕜 (Fin n)} (_hv : v ≠ 0) :
    lpFrameQuotient u v =
      RCLike.re (∑ k : Fin n, ∑ l : Fin n, star (v k) * v l * ⟪lpCoord u l, lpCoord u k⟫_𝕜) /
        ∑ k : Fin n, ‖v k‖ ^ 2 := by
  rw [lpFrameQuotient_def, ← RCLike.ofReal_re (K := 𝕜) (∫ x, ‖⟪v, u x⟫_𝕜‖ ^ 2 ∂μ),
    ofReal_integral_norm_inner_sq_eq_sum, EuclideanSpace.norm_sq_eq]
/-- Trace-quotient formula for `lpFrameQuotient` when `v ≠ 0`. -/
theorem lpFrameQuotient_eq_re_trace_div (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ)
    {v : EuclideanSpace 𝕜 (Fin n)} (_hv : v ≠ 0) :
    lpFrameQuotient u v =
      RCLike.re ((Matrix.gram 𝕜 (fun k ↦ v k) * lpGram u).trace) /
        RCLike.re (Matrix.gram 𝕜 (fun k ↦ v k)).trace := by
  rw [lpFrameQuotient_def, ← RCLike.ofReal_re (K := 𝕜) (∫ x, ‖⟪v, u x⟫_𝕜‖ ^ 2 ∂μ),
    ofReal_integral_norm_inner_sq_eq_trace, re_trace_gram_vec]
/-- `𝕜`-valued trace-quotient formula for `lpFrameQuotient` when `v ≠ 0`. -/
theorem ofReal_lpFrameQuotient_eq_trace_div (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ)
    {v : EuclideanSpace 𝕜 (Fin n)} (_hv : v ≠ 0) :
    ((lpFrameQuotient u v : ℝ) : 𝕜) =
      (Matrix.gram 𝕜 (fun k ↦ v k) * lpGram u).trace / (Matrix.gram 𝕜 (fun k ↦ v k)).trace := by
  rw [lpFrameQuotient_def, RCLike.ofReal_div, ofReal_integral_norm_inner_sq_eq_trace,
    show (Matrix.gram 𝕜 (fun k ↦ v k)).trace = ((‖v‖ ^ 2 : ℝ) : 𝕜) by
      rw [Matrix.trace, EuclideanSpace.norm_sq_eq]; push_cast
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp [Matrix.diag_apply, Matrix.gram_apply, inner_self_eq_norm_sq_to_K]]
/-- Synthesized `L²`-norm form for `lpFrameQuotient` when `v ≠ 0`. -/
theorem lpFrameQuotient_eq_norm_sum_conj_smul_sq_div (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ)
    {v : EuclideanSpace 𝕜 (Fin n)} (_hv : v ≠ 0) :
    lpFrameQuotient u v = ‖∑ k : Fin n, star (v k) • lpCoord u k‖ ^ 2 / ‖v‖ ^ 2 := by
  rw [lpFrameQuotient_def, integral_norm_inner_sq_eq_norm_sum_conj_smul_sq]

private lemma ofReal_integral_norm_inner_prod_sq_eq_sum [SFinite μ] [SFinite ν]
    (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (vY : Lp (EuclideanSpace 𝕜 (Fin n)) 2 ν) :
    ((∫ p : X × Y, ‖⟪vY p.2, u p.1⟫_𝕜‖ ^ 2 ∂(μ.prod ν) : ℝ) : 𝕜) =
      ∑ k : Fin n, ∑ l : Fin n, ⟪lpCoord vY k, lpCoord vY l⟫_𝕜 * ⟪lpCoord u l, lpCoord u k⟫_𝕜 := by
  let term : Fin n → Fin n → X × Y → 𝕜 := fun k l p ↦
    ⟪lpCoord u l p.1, lpCoord u k p.1⟫_𝕜 * ⟪lpCoord vY k p.2, lpCoord vY l p.2⟫_𝕜
  have hterm : ∀ k l : Fin n, Integrable (term k l) (μ.prod ν) := fun k l ↦
    (L2.integrable_inner (lpCoord u l) (lpCoord u k)).mul_prod
      (L2.integrable_inner (lpCoord vY k) (lpCoord vY l))
  have hae : (fun p : X × Y ↦ ((‖⟪vY p.2, u p.1⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)) =ᵐ[μ.prod ν]
      fun p ↦ ∑ k : Fin n, ∑ l : Fin n, term k l p := by
    filter_upwards [Filter.eventually_all.mpr fun k ↦
        Measure.quasiMeasurePreserving_fst.ae_eq_comp (coeFn_lpCoord u k),
      Filter.eventually_all.mpr fun k ↦
        Measure.quasiMeasurePreserving_snd.ae_eq_comp (coeFn_lpCoord vY k)] with p hp1 hp2
    rw [ofReal_norm_inner_sq_expand]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      have h1 : lpCoord u l p.1 = u p.1 l := hp1 l; have h2 : lpCoord u k p.1 = u p.1 k := hp1 k
      have h3 : lpCoord vY k p.2 = vY p.2 k := hp2 k
      have h4 : lpCoord vY l p.2 = vY p.2 l := hp2 l
      simp only [term, h1, h2, h3, h4, RCLike.inner_apply', RCLike.star_def]; ring
  rw [← integral_ofReal, integral_congr_ae hae,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hterm k l]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hterm k l]
  exact Finset.sum_congr rfl fun l _ ↦ by
    dsimp only [term]; rw [integral_prod_mul (fun x ↦ ⟪lpCoord u l x, lpCoord u k x⟫_𝕜)
      (fun y ↦ ⟪lpCoord vY k y, lpCoord vY l y⟫_𝕜), ← L2.inner_def, ← L2.inner_def, mul_comm]

/-- `𝕜`-valued trace identity for the numerator of `lpExtendedFrameQuotient`. -/
theorem ofReal_integral_norm_inner_prod_sq_eq_trace [SFinite μ] [SFinite ν]
    (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) (vY : Lp (EuclideanSpace 𝕜 (Fin n)) 2 ν) :
    ((∫ p : X × Y, ‖⟪vY p.2, u p.1⟫_𝕜‖ ^ 2 ∂(μ.prod ν) : ℝ) : 𝕜) =
      (lpGram vY * lpGram u).trace := by
  rw [ofReal_integral_norm_inner_prod_sq_eq_sum u vY, Matrix.trace]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [lpGram_apply, lpGram_apply]
/-- Gramian sum-form formula for `lpExtendedFrameQuotient` when `vY ≠ 0`. -/
theorem lpExtendedFrameQuotient_eq_sum_div [SFinite μ] [SFinite ν]
    (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) {vY : Lp (EuclideanSpace 𝕜 (Fin n)) 2 ν}
    (_hvY : vY ≠ 0) :
    lpExtendedFrameQuotient u vY =
      RCLike.re (∑ k : Fin n, ∑ l : Fin n,
        ⟪lpCoord vY k, lpCoord vY l⟫_𝕜 * ⟪lpCoord u l, lpCoord u k⟫_𝕜) /
        ∑ k : Fin n, ‖lpCoord vY k‖ ^ 2 := by
  rw [lpExtendedFrameQuotient_def, ← RCLike.ofReal_re (K := 𝕜) (∫ p : X × Y,
    ‖⟪vY p.2, u p.1⟫_𝕜‖ ^ 2 ∂(μ.prod ν)), ofReal_integral_norm_inner_prod_sq_eq_sum,
    integral_norm_sq_coeFn (𝕜 := 𝕜), norm_sq_eq_sum_norm_lpCoord_sq]
/-- Trace-quotient formula for `lpExtendedFrameQuotient` when `vY ≠ 0`. -/
theorem lpExtendedFrameQuotient_eq_re_trace_div [SFinite μ] [SFinite ν]
    (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) {vY : Lp (EuclideanSpace 𝕜 (Fin n)) 2 ν}
    (_hvY : vY ≠ 0) :
    lpExtendedFrameQuotient u vY =
      RCLike.re ((lpGram vY * lpGram u).trace) / RCLike.re (lpGram vY).trace := by
  rw [lpExtendedFrameQuotient_def, ← RCLike.ofReal_re (K := 𝕜) (∫ p : X × Y,
    ‖⟪vY p.2, u p.1⟫_𝕜‖ ^ 2 ∂(μ.prod ν)), ofReal_integral_norm_inner_prod_sq_eq_trace,
    integral_norm_sq_coeFn (𝕜 := 𝕜), re_trace_lpGram]
/-- `𝕜`-valued trace-quotient formula for `lpExtendedFrameQuotient` when `vY ≠ 0`. -/
theorem ofReal_lpExtendedFrameQuotient_eq_trace_div [SFinite μ] [SFinite ν]
    (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) {vY : Lp (EuclideanSpace 𝕜 (Fin n)) 2 ν}
    (_hvY : vY ≠ 0) :
    ((lpExtendedFrameQuotient u vY : ℝ) : 𝕜) =
      (lpGram vY * lpGram u).trace / (lpGram vY).trace := by
  rw [lpExtendedFrameQuotient_def, RCLike.ofReal_div,
    ofReal_integral_norm_inner_prod_sq_eq_trace, integral_norm_sq_coeFn (𝕜 := 𝕜), trace_lpGram]

/-- Smallest eigenvalue of a Hermitian matrix on `Fin n` (`[NeZero n]`). -/
def minEigenvalue {n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues
/-- Largest eigenvalue of a Hermitian matrix on `Fin n` (`[NeZero n]`). -/
def maxEigenvalue {n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hB.eigenvalues
/-- Definitional equation for `InnerProductSpace.minEigenvalue`. -/
theorem minEigenvalue_def {n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.IsHermitian) :
    minEigenvalue hB = Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues := by rfl
/-- Definitional equation for `InnerProductSpace.maxEigenvalue`. -/
theorem maxEigenvalue_def {n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.IsHermitian) :
    maxEigenvalue hB = Finset.univ.sup' Finset.univ_nonempty hB.eigenvalues := by rfl
/-- Every eigenvalue of `B` is at least `minEigenvalue hB`. -/
theorem minEigenvalue_le_eigenvalues {n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) 𝕜}
    (hB : B.IsHermitian) (i : Fin n) : minEigenvalue hB ≤ hB.eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)
/-- Every eigenvalue of `B` is at most `maxEigenvalue hB`. -/
theorem eigenvalues_le_maxEigenvalue {n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) 𝕜}
    (hB : B.IsHermitian) (i : Fin n) : hB.eigenvalues i ≤ maxEigenvalue hB :=
  Finset.le_sup' _ (Finset.mem_univ i)
/-- Ordering `minEigenvalue hB ≤ maxEigenvalue hB`. -/
theorem minEigenvalue_le_maxEigenvalue {n : ℕ} [NeZero n] {B : Matrix (Fin n) (Fin n) 𝕜}
    (hB : B.IsHermitian) : minEigenvalue hB ≤ maxEigenvalue hB :=
  (minEigenvalue_le_eigenvalues hB 0).trans (eigenvalues_le_maxEigenvalue hB 0)
/-- A positive-semidefinite matrix with `B.det ≠ 0` has `0 < minEigenvalue`. -/
theorem minEigenvalue_pos_of_posSemidef_of_det_ne_zero {n : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.PosSemidef) (hdet : B.det ≠ 0) :
    0 < minEigenvalue hB.isHermitian := by
  rw [minEigenvalue_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ (hB.isHermitian.posDef_iff_eigenvalues_pos.mp
    (hB.posDef_iff_det_ne_zero.mpr hdet)) i

/-- Nonnegativity of `RCLike.re (A * B).trace` for positive-semidefinite `A` and `B`. -/
theorem re_trace_mul_nonneg_of_posSemidef {m : Type*} [Fintype m]
    {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  obtain ⟨X, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA
  obtain ⟨Y, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hB
  rw [show (Xᴴ * X * (Yᴴ * Y)).trace = ((Y * Xᴴ)ᴴ * (Y * Xᴴ)).trace by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.trace_mul_comm Xᴴ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]]
  exact (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (Y * Xᴴ)).trace_nonneg).1

private lemma re_trace_mul_spectral_bound {n : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.PosSemidef) (hB : B.IsHermitian) (s c : ℝ)
    (hf : ∀ i, 0 ≤ s * (hB.eigenvalues i - c)) :
    0 ≤ s * (RCLike.re (A * B).trace - c * RCLike.re A.trace) := by
  have hd : (diagonal fun i ↦ ((s * (hB.eigenvalues i - c) : ℝ) : 𝕜)) =
      (s : 𝕜) • (diagonal (RCLike.ofReal ∘ hB.eigenvalues) -
        (c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.one_apply, ↓reduceIte, smul_eq_mul, Function.comp_apply, mul_one,
        RCLike.ofReal_mul, RCLike.ofReal_sub]
    · simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        hij, ↓reduceIte, smul_eq_mul, mul_zero, sub_zero]
  have hP : ((s : 𝕜) • (B - (c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜))).PosSemidef := by
    rw [show (s : 𝕜) • (B - (c : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) =
        Unitary.conjStarAlgAut 𝕜 _ hB.eigenvectorUnitary
          (diagonal fun i ↦ ((s * (hB.eigenvalues i - c) : ℝ) : 𝕜)) by
      rw [hd, map_smul, map_sub, map_smul, map_one, ← hB.spectral_theorem]]
    rw [Unitary.conjStarAlgAut_apply, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff,
      Matrix.posSemidef_diagonal_iff]
    exact fun i ↦ RCLike.ofReal_nonneg.mpr (hf i)
  have hnonneg := re_trace_mul_nonneg_of_posSemidef hA hP
  rwa [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.smul_re,
    map_sub, ← RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.smul_re] at hnonneg

/-- **Richter's trace lower bound**:
`minEigenvalue hB * RCLike.re A.trace ≤ RCLike.re (A * B).trace`. -/
theorem minEigenvalue_mul_re_trace_le_re_trace_mul {n : ℕ} [NeZero n]
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    minEigenvalue hB * RCLike.re A.trace ≤ RCLike.re (A * B).trace := by
  have h := re_trace_mul_spectral_bound hA hB 1 (minEigenvalue hB) fun i ↦ by
    simpa using minEigenvalue_le_eigenvalues hB i
  linarith

/-- **Richter's trace upper bound**:
`RCLike.re (A * B).trace ≤ maxEigenvalue hB * RCLike.re A.trace`. -/
theorem re_trace_mul_le_maxEigenvalue_mul_re_trace {n : ℕ} [NeZero n]
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosSemidef) (hB : B.IsHermitian) :
    RCLike.re (A * B).trace ≤ maxEigenvalue hB * RCLike.re A.trace := by
  have h := re_trace_mul_spectral_bound hA hB (-1) (maxEigenvalue hB) fun i ↦ by
    nlinarith [eigenvalues_le_maxEigenvalue hB i]
  linarith

/-- Richter eigenvalue lower bound for `lpFrameQuotient`. -/
theorem minEigenvalue_le_lpFrameQuotient {n : ℕ} [NeZero n]
    (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) {v : EuclideanSpace 𝕜 (Fin n)} (hv : v ≠ 0) :
    minEigenvalue (isHermitian_lpGram u) ≤ lpFrameQuotient u v := by
  rw [lpFrameQuotient_eq_re_trace_div u hv, le_div_iff₀ (by
    rw [re_trace_gram_vec]; exact sq_pos_of_pos (norm_pos_iff.mpr hv))]
  exact minEigenvalue_mul_re_trace_le_re_trace_mul
    (Matrix.posSemidef_gram 𝕜 (fun k ↦ v k)) (isHermitian_lpGram u)
/-- Richter eigenvalue upper bound for `lpFrameQuotient`. -/
theorem lpFrameQuotient_le_maxEigenvalue {n : ℕ} [NeZero n]
    (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) {v : EuclideanSpace 𝕜 (Fin n)} (hv : v ≠ 0) :
    lpFrameQuotient u v ≤ maxEigenvalue (isHermitian_lpGram u) := by
  rw [lpFrameQuotient_eq_re_trace_div u hv, div_le_iff₀ (by
    rw [re_trace_gram_vec]; exact sq_pos_of_pos (norm_pos_iff.mpr hv))]
  exact re_trace_mul_le_maxEigenvalue_mul_re_trace
    (Matrix.posSemidef_gram 𝕜 (fun k ↦ v k)) (isHermitian_lpGram u)
/-- Richter eigenvalue lower bound for `lpExtendedFrameQuotient`. -/
theorem minEigenvalue_le_lpExtendedFrameQuotient {n : ℕ} [NeZero n] [SFinite μ] [SFinite ν]
    (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) {vY : Lp (EuclideanSpace 𝕜 (Fin n)) 2 ν}
    (hvY : vY ≠ 0) :
    minEigenvalue (isHermitian_lpGram u) ≤ lpExtendedFrameQuotient u vY := by
  rw [lpExtendedFrameQuotient_eq_re_trace_div u hvY, le_div_iff₀ (by
    rw [re_trace_lpGram]; exact sq_pos_of_pos (norm_pos_iff.mpr hvY))]
  exact minEigenvalue_mul_re_trace_le_re_trace_mul (posSemidef_lpGram vY) (isHermitian_lpGram u)
/-- Richter eigenvalue upper bound for `lpExtendedFrameQuotient`. -/
theorem lpExtendedFrameQuotient_le_maxEigenvalue {n : ℕ} [NeZero n] [SFinite μ] [SFinite ν]
    (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) {vY : Lp (EuclideanSpace 𝕜 (Fin n)) 2 ν}
    (hvY : vY ≠ 0) :
    lpExtendedFrameQuotient u vY ≤ maxEigenvalue (isHermitian_lpGram u) := by
  rw [lpExtendedFrameQuotient_eq_re_trace_div u hvY, div_le_iff₀ (by
    rw [re_trace_lpGram]; exact sq_pos_of_pos (norm_pos_iff.mpr hvY))]
  exact re_trace_mul_le_maxEigenvalue_mul_re_trace (posSemidef_lpGram vY) (isHermitian_lpGram u)
end QuotientsAndRichter

/-! ### Characterizations of Euclidean continuous frames and Parseval frames -/

section EuclideanCharacterizations
variable {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- A family `u : X → EuclideanSpace 𝕜 (Fin n)` is weakly measurable iff it is measurable. -/
theorem forall_measurable_inner_euclidean_iff_measurable {u : X → EuclideanSpace 𝕜 (Fin n)} :
    (∀ v : EuclideanSpace 𝕜 (Fin n), Measurable fun x ↦ ⟪u x, v⟫_𝕜) ↔ Measurable u := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  refine ⟨fun hmeas ↦ ?_, fun hu v ↦ (continuous_id.inner continuous_const).measurable.comp hu⟩
  refine (WithLp.measurable_toLp 2 (Fin n → 𝕜)).comp (measurable_pi_iff.mpr fun k ↦ ?_)
  rw [show (fun x ↦ u x k) = fun x ↦ star ⟪u x, EuclideanSpace.single k (1 : 𝕜)⟫_𝕜 from
    funext fun x ↦ by simp [EuclideanSpace.inner_single_right, RCLike.star_def]]
  exact RCLike.continuous_conj.measurable.comp (hmeas (EuclideanSpace.single k (1 : 𝕜)))

/-- Coordinatewise `L²` characterization of `MemLp u 2 μ` in `EuclideanSpace 𝕜 (Fin n)`. -/
theorem memLp_euclidean_iff_forall_memLp_coord {u : X → EuclideanSpace 𝕜 (Fin n)} :
    MemLp u 2 μ ↔ ∀ k : Fin n, MemLp (fun x ↦ u x k) 2 μ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  refine ⟨fun hu k ↦ ?_, fun hcoord ↦ ?_⟩
  · have hae : AEStronglyMeasurable (fun x ↦ u x k) μ :=
      (EuclideanSpace.proj (𝕜 := 𝕜) k).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hae).mpr
      (((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu).mono'
        (hae.norm.pow 2) (Eventually.of_forall fun x ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u x j‖) (Finset.mem_univ k)
  · have hae : AEStronglyMeasurable u μ :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        (hcoord k).aestronglyMeasurable.smul_const (EuclideanSpace.single k (1 : 𝕜))).congr
          (Eventually.of_forall fun x ↦ PiLp.ext fun j ↦ by
            rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply])
    exact (memLp_two_iff_integrable_sq_norm hae).mpr
      ((integrable_finsetSum _ fun k _ ↦ (memLp_two_iff_integrable_sq_norm
        (hcoord k).aestronglyMeasurable).mp (hcoord k)).congr
          (Eventually.of_forall fun x ↦ (EuclideanSpace.norm_sq_eq (u x)).symm))

end EuclideanCharacterizations

end InnerProductSpace

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

/-- Every continuous Bessel family in `EuclideanSpace 𝕜 (Fin n)` belongs to `L²(μ)`. -/
theorem IsMeasurableContinuousBessel.memLp_euclidean {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} {u : X → EuclideanSpace 𝕜 (Fin n)}
    (hu : IsMeasurableContinuousBessel 𝕜 u μ) : MemLp u 2 μ := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨B, hB⟩ := isMeasurableContinuousBessel_iff.mp hu
  refine memLp_euclidean_iff_forall_memLp_coord.mpr fun k ↦ ?_
  have hmk := hB.memLp (EuclideanSpace.single k (1 : 𝕜))
  have hae : AEStronglyMeasurable (fun x ↦ u x k) μ :=
    ((EuclideanSpace.proj (𝕜 := 𝕜) k).continuous.measurable.comp
      (forall_measurable_inner_euclidean_iff_measurable.mp
        hB.measurable)).stronglyMeasurable.aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hae).mpr
    (((memLp_two_iff_integrable_sq_norm hmk.aestronglyMeasurable).mp hmk).congr
      (Eventually.of_forall fun x ↦ by simp [EuclideanSpace.inner_single_right]))

end PaperLib.InnerProductSpace

namespace InnerProductSpace

open PaperLib.InnerProductSpace

section EuclideanCharacterizations
variable {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- Every `U : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ` is a continuous `‖U‖²`-Bessel family. -/
theorem isMeasurableContinuousBesselWithBound_coeFn (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :
    IsMeasurableContinuousBesselWithBound 𝕜 u μ (‖u‖ ^ 2) := by
  refine isMeasurableContinuousBesselWithBound_iff.mpr ⟨sq_nonneg _,
    forall_measurable_inner_euclidean_iff_measurable.mpr (Lp.stronglyMeasurable u).measurable,
    fun v ↦ ?_⟩
  have hnorm := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hint : Integrable (fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2) μ :=
    (hnorm.mul_const (‖v‖ ^ 2)).mono'
      (((Lp.aestronglyMeasurable u).inner aestronglyMeasurable_const).norm.pow 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (u x) v) 2)
  exact ⟨hint, (integral_mono hint (hnorm.mul_const _) fun x ↦ by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (u x) v) 2).trans_eq
      (by rw [integral_mul_const, integral_norm_sq_coeFn (𝕜 := 𝕜)])⟩
/-- Every `U : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ` is a continuous Bessel family. -/
theorem isMeasurableContinuousBessel_coeFn (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :
    IsMeasurableContinuousBessel 𝕜 u μ := (isMeasurableContinuousBesselWithBound_coeFn
      u).isMeasurableContinuousBessel

/-- Weakly measurable `u : X → EuclideanSpace 𝕜 (Fin n)` is Bessel iff `MemLp u 2 μ`. -/
theorem isMeasurableContinuousBessel_euclidean_iff_memLp {u : X → EuclideanSpace 𝕜 (Fin n)}
    (hmeas : ∀ v : EuclideanSpace 𝕜 (Fin n), Measurable fun x ↦ ⟪u x, v⟫_𝕜) :
    IsMeasurableContinuousBessel 𝕜 u μ ↔ MemLp u 2 μ := by
  refine ⟨fun hu ↦ hu.memLp_euclidean, fun hu ↦ ?_⟩
  set U := hu.toLp u; have hB := isMeasurableContinuousBesselWithBound_coeFn U
  refine isMeasurableContinuousBessel_iff.mpr ⟨‖U‖ ^ 2,
    isMeasurableContinuousBesselWithBound_iff.mpr
    ⟨sq_nonneg _, hmeas, fun v ↦ ?_⟩⟩
  have hae : (fun x ↦ ‖⟪U x, v⟫_𝕜‖ ^ 2) =ᵐ[μ] fun x ↦ ‖⟪u x, v⟫_𝕜‖ ^ 2 :=
    hu.coeFn_toLp.mono fun x hx ↦ by dsimp only [U]; rw [hx]
  exact ⟨(hB.integrable v).congr hae, (integral_congr_ae hae).symm.trans_le (hB.integral_le v)⟩
/-- Unguarded equivalence `IsMeasurableContinuousBessel 𝕜 u μ ↔ Measurable u ∧ MemLp u 2 μ`. -/
theorem isMeasurableContinuousBessel_euclidean_iff_measurable_and_memLp
    {u : X → EuclideanSpace 𝕜 (Fin n)} :
    IsMeasurableContinuousBessel 𝕜 u μ ↔ Measurable u ∧ MemLp u 2 μ :=
  ⟨fun hu ↦ ⟨forall_measurable_inner_euclidean_iff_measurable.mp hu.measurable, hu.memLp_euclidean⟩,
    fun ⟨hm, hmem⟩ ↦ (isMeasurableContinuousBessel_euclidean_iff_memLp
      (forall_measurable_inner_euclidean_iff_measurable.mpr hm)).mpr hmem⟩

private lemma isMeasurableContinuousFrameWithBounds_toLp_iff {u : X → EuclideanSpace 𝕜 (Fin n)}
    (hu : MemLp u 2 μ) (hmeas : ∀ v : EuclideanSpace 𝕜 (Fin n), Measurable fun x ↦ ⟪u x, v⟫_𝕜)
    {A B : ℝ} :
    IsMeasurableContinuousFrameWithBounds 𝕜 u μ A B ↔ IsMeasurableContinuousFrameWithBounds 𝕜
      (hu.toLp u) μ A B :=
  PaperLib.InnerProductSpace.isMeasurableContinuousFrameWithBounds_congr_ae hmeas
    (isMeasurableContinuousBesselWithBound_coeFn (hu.toLp u)).measurable hu.coeFn_toLp.symm

/-- Characterization of Euclidean continuous frames by `MemLp` and a positive lower bound on
`continuousFrameQuotient` (Remark 2). -/
theorem isMeasurableContinuousFrame_euclidean_iff_memLp_and_quotient {u : X → EuclideanSpace 𝕜 (Fin
    n)}
    (hmeas : ∀ v : EuclideanSpace 𝕜 (Fin n), Measurable fun x ↦ ⟪u x, v⟫_𝕜) :
    IsMeasurableContinuousFrame 𝕜 u μ ↔ MemLp u 2 μ ∧ ∃ A > 0, ∀ v : EuclideanSpace 𝕜 (Fin n), v ≠ 0
      →
      A ≤ continuousFrameQuotient 𝕜 u μ v := by
  rw [isMeasurableContinuousFrame_iff]
  refine ⟨fun ⟨A, _, hf⟩ ↦
    ⟨hf.isMeasurableContinuousFrame.isMeasurableContinuousBessel.memLp_euclidean, A,
      hf.lower_pos, fun v hv ↦ ?_⟩, fun ⟨hu, A, hA, hquot⟩ ↦ ?_⟩
  · rw [continuousFrameQuotient_def, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))]
    simpa [norm_inner_symm] using hf.lower_le v
  · obtain ⟨B, hB⟩ :=
      isMeasurableContinuousBessel_iff.mp ((isMeasurableContinuousBessel_euclidean_iff_memLp
        hmeas).mpr hu)
    refine ⟨A, max A B, isMeasurableContinuousFrameWithBounds_iff.mpr ⟨hA, le_max_left A B, hmeas,
      fun v ↦ ⟨hB.integrable v, ?_, (hB.integral_le v).trans
        (mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg _))⟩⟩⟩
    by_cases hv : v = 0
    · simp [hv]
    · simpa [continuousFrameQuotient_def, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv)),
        norm_inner_symm] using hquot v hv

/-- `Lp`-level characterization: `u` is a continuous frame iff `lpCoord u` is
linearly independent. -/
theorem isMeasurableContinuousFrame_coeFn_iff_linearIndependent (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2
    μ) :
    IsMeasurableContinuousFrame 𝕜 u μ ↔ LinearIndependent 𝕜 (lpCoord u) := by
  rw [isMeasurableContinuousFrame_iff]
  refine ⟨fun ⟨A, _, hf⟩ ↦ Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_, fun hli ↦ ?_⟩
  · let v : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 fun k ↦ star (c k)
    have hint0 : ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ = 0 := by
      simp_rw [norm_inner_symm (u _), integral_norm_inner_sq_eq_norm_sum_conj_smul_sq,
        show ∑ k : Fin n, star (v k) • lpCoord u k = 0 by
          simpa [v, PiLp.toLp_apply, star_star] using hc, norm_zero, zero_pow two_ne_zero]
    have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (hint0 ▸ hf.lower_le v) hf.lower_pos) (sq_nonneg _)))
    intro k; have hvk : v k = 0 := by rw [hv0]; rfl
    simpa [v, PiLp.toLp_apply] using congrArg star hvk
  · by_cases hn : n = 0
    · subst hn; refine ⟨1, 1, isMeasurableContinuousFrameWithBounds_iff.mpr
        ⟨zero_lt_one, le_rfl, (isMeasurableContinuousBesselWithBound_coeFn u).measurable, fun v ↦
          ?_⟩⟩
      have hv : v = 0 := Subsingleton.elim v 0; simp [hv]
    · have : NeZero n := ⟨hn⟩
      have hA := minEigenvalue_pos_of_posSemidef_of_det_ne_zero (posSemidef_lpGram u)
        (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hli)
      have hB := isMeasurableContinuousBesselWithBound_coeFn u
      refine ⟨minEigenvalue (isHermitian_lpGram u), maxEigenvalue (isHermitian_lpGram u),
        isMeasurableContinuousFrameWithBounds_iff.mpr ⟨hA, minEigenvalue_le_maxEigenvalue _,
          hB.measurable,
          fun v ↦ ⟨hB.integrable v, ?_, ?_⟩⟩⟩
      · by_cases hv : v = 0
        · simp [hv]
        · simpa [lpFrameQuotient_def, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv)),
            norm_inner_symm] using minEigenvalue_le_lpFrameQuotient u hv
      · by_cases hv : v = 0
        · simp [hv]
        · simpa [lpFrameQuotient_def, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv)),
            norm_inner_symm] using lpFrameQuotient_le_maxEigenvalue u hv

/-- `Lp`-level determinant characterization: `u` is a continuous frame iff `(lpGram u).det ≠ 0`. -/
theorem isMeasurableContinuousFrame_coeFn_iff_det_ne_zero (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :
    IsMeasurableContinuousFrame 𝕜 u μ ↔ (lpGram u).det ≠ 0 := by
  rw [isMeasurableContinuousFrame_coeFn_iff_linearIndependent, lpGram_def,
    Matrix.det_gram_ne_zero_iff_linearIndependent]
/-- `Lp`-level positive-determinant characterization of continuous frames. -/
theorem isMeasurableContinuousFrame_coeFn_iff_re_det_pos (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :
    IsMeasurableContinuousFrame 𝕜 u μ ↔ 0 < RCLike.re (lpGram u).det := by
  rw [isMeasurableContinuousFrame_coeFn_iff_det_ne_zero]
  exact ⟨fun hne ↦ lt_of_le_of_ne (posSemidef_lpGram u).re_det_nonneg
      fun h0 ↦ hne (by rw [← (isHermitian_lpGram u).ofReal_re_det, ← h0, RCLike.ofReal_zero]),
    fun hpos hdet ↦ by rw [hdet, map_zero] at hpos; exact lt_irrefl 0 hpos⟩
/-- `Lp`-level positive-definite Gramian characterization of Euclidean continuous frames. -/
theorem isMeasurableContinuousFrame_coeFn_iff_posDef (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :
    IsMeasurableContinuousFrame 𝕜 u μ ↔ (lpGram u).PosDef := by
  rw [isMeasurableContinuousFrame_coeFn_iff_linearIndependent, lpGram_def,
    Matrix.posDef_gram_iff_linearIndependent]

/-- Weakly measurable `u` is a continuous frame iff `u ∈ L²(μ)` and `lpCoord` is independent. -/
theorem isMeasurableContinuousFrame_euclidean_iff_linearIndependent {u : X → EuclideanSpace 𝕜 (Fin
    n)}
    (hmeas : ∀ v : EuclideanSpace 𝕜 (Fin n), Measurable fun x ↦ ⟪u x, v⟫_𝕜) :
    IsMeasurableContinuousFrame 𝕜 u μ ↔ ∃ hu : MemLp u 2 μ, LinearIndependent 𝕜 (lpCoord (hu.toLp
      u)) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hu, hli⟩ ↦ ?_⟩
  · have hu := hf.isMeasurableContinuousBessel.memLp_euclidean
    obtain ⟨A, B, hAB⟩ := isMeasurableContinuousFrame_iff.mp hf
    exact ⟨hu, (isMeasurableContinuousFrame_coeFn_iff_linearIndependent _).mp
  (isMeasurableContinuousFrame_iff.mpr ⟨A, B, (isMeasurableContinuousFrameWithBounds_toLp_iff hu
        hmeas).mp hAB⟩)⟩
  · obtain ⟨A, B, hAB⟩ := isMeasurableContinuousFrame_iff.mp
      ((isMeasurableContinuousFrame_coeFn_iff_linearIndependent (hu.toLp u)).mpr hli)
    exact isMeasurableContinuousFrame_iff.mpr
      ⟨A, B, (isMeasurableContinuousFrameWithBounds_toLp_iff hu hmeas).mpr hAB⟩
/-- Weakly measurable `u` is a continuous frame iff `u ∈ L²(μ)` and
`(lpGram (hu.toLp u)).det ≠ 0`. -/
theorem isMeasurableContinuousFrame_euclidean_iff_det_ne_zero {u : X → EuclideanSpace 𝕜 (Fin n)}
    (hmeas : ∀ v : EuclideanSpace 𝕜 (Fin n), Measurable fun x ↦ ⟪u x, v⟫_𝕜) :
    IsMeasurableContinuousFrame 𝕜 u μ ↔ ∃ hu : MemLp u 2 μ, (lpGram (hu.toLp u)).det ≠ 0 := by
  simp only [isMeasurableContinuousFrame_euclidean_iff_linearIndependent hmeas, lpGram_def,
    Matrix.det_gram_ne_zero_iff_linearIndependent]
/-- Unguarded characterization of Euclidean continuous frames. -/
theorem isMeasurableContinuousFrame_euclidean_iff_measurable_and_linearIndependent
    {u : X → EuclideanSpace 𝕜 (Fin n)} :
    IsMeasurableContinuousFrame 𝕜 u μ ↔
      (∀ v : EuclideanSpace 𝕜 (Fin n), Measurable fun x ↦ ⟪u x, v⟫_𝕜) ∧
        ∃ hu : MemLp u 2 μ, LinearIndependent 𝕜 (lpCoord (hu.toLp u)) :=
  ⟨fun hf ↦
      ⟨hf.measurable, (isMeasurableContinuousFrame_euclidean_iff_linearIndependent hf.measurable).mp
        hf⟩,
    fun ⟨hm, h⟩ ↦ (isMeasurableContinuousFrame_euclidean_iff_linearIndependent hm).mpr h⟩

/-- `Lp`-level characterization of continuous `A`-tight frames: `0 < A` and `lpGram u = A • 1`. -/
theorem isMeasurableContinuousTightFrameWithBound_coeFn_iff_lpGram_eq_smul
    (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) {A : ℝ} :
    IsMeasurableContinuousTightFrameWithBound 𝕜 u μ A ↔
      0 < A ∧ lpGram u = (A : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) := by
  rw [isMeasurableContinuousTightFrameWithBound_iff]
  refine ⟨fun ht ↦ ⟨ht.lower_pos, ?_⟩, fun ⟨hA, hG⟩ ↦ ?_⟩
  · let M : Matrix (Fin n) (Fin n) 𝕜 := lpGram u - (A : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)
    have hzero : M.toEuclideanLin = 0 := by
      rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr ((isHermitian_lpGram u).sub
        (Matrix.isHermitian_one.smul (RCLike.conj_ofReal A)))).inner_map_self_eq_zero]
      intro w; let v : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 fun k ↦ star (w k)
      have hv_norm : ‖v‖ = ‖w‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [v, EuclideanSpace.norm_sq_eq])
      have hw_gram : ⟪w, (lpGram u).toEuclideanLin w⟫_𝕜 = ((‖v‖ ^ 2 * A : ℝ) : 𝕜) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        change star w.ofLp ⬝ᵥ (lpGram u) *ᵥ w.ofLp = _
        rw [lpGram_def, Matrix.star_dotProduct_gram_mulVec, show ∑ k : Fin n, w k • lpCoord u k =
          ∑ k : Fin n, star (v k) • lpCoord u k from Finset.sum_congr rfl fun k _ ↦ by simp [v],
          inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
          ← integral_norm_inner_sq_eq_norm_sum_conj_smul_sq]
        have heq := (isMeasurableContinuousTightFrameWithBound_iff.mpr ht).integral_eq v
        simp_rw [norm_inner_symm (u _)] at heq; rw [heq, mul_comm]
      have hw_id : ⟪w, ((A : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)).toEuclideanLin w⟫_𝕜 =
          ((‖v‖ ^ 2 * A : ℝ) : 𝕜) := by
        rw [map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
          inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hv_norm,
          ← RCLike.ofReal_mul, mul_comm A]
      rw [← inner_conj_symm, show ⟪w, M.toEuclideanLin w⟫_𝕜 = 0 by
        dsimp only [M]
        rw [map_sub, LinearMap.sub_apply, inner_sub_right, hw_gram, hw_id, sub_self], map_zero]
    exact sub_eq_zero.mp (Matrix.toEuclideanLin.injective (hzero.trans (map_zero _).symm))
  · have hB := isMeasurableContinuousBesselWithBound_coeFn u
    refine isMeasurableContinuousFrameWithBounds_iff.mpr ⟨hA, le_rfl, hB.measurable, fun v ↦ ?_⟩
    have hnum := congrArg RCLike.re (ofReal_integral_norm_inner_sq_eq_trace u v)
    rw [RCLike.ofReal_re, hG, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.smul_re, re_trace_gram_vec] at hnum
    refine ⟨hB.integrable v, ?_, ?_⟩
    all_goals simp_rw [norm_inner_symm (u _), hnum, le_rfl]

/-- `Lp`-level Gramian characterization of continuous Parseval frames (`lpGram u = 1`). -/
theorem isMeasurableContinuousParsevalFrame_coeFn_iff_lpGram_eq_one
    (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :
    IsMeasurableContinuousParsevalFrame 𝕜 u μ ↔ lpGram u = 1 := by
  rw [isMeasurableContinuousParsevalFrame_iff, ← isMeasurableContinuousTightFrameWithBound_iff,
    isMeasurableContinuousTightFrameWithBound_coeFn_iff_lpGram_eq_smul]; simp [zero_lt_one]
/-- `Lp`-level orthonormality characterization of continuous Parseval frames. -/
theorem isMeasurableContinuousParsevalFrame_coeFn_iff_orthonormal
    (u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :
    IsMeasurableContinuousParsevalFrame 𝕜 u μ ↔ Orthonormal 𝕜 (lpCoord u) := by
  rw [isMeasurableContinuousParsevalFrame_coeFn_iff_lpGram_eq_one, lpGram_def,
    Matrix.gram_eq_one_iff_orthonormal]
/-- Weakly measurable `u` is a continuous Parseval frame iff `u ∈ L²(μ)` and `lpGram = 1`. -/
theorem isMeasurableContinuousParsevalFrame_euclidean_iff_gram_eq_one
    {u : X → EuclideanSpace 𝕜 (Fin n)}
    (hmeas : ∀ v : EuclideanSpace 𝕜 (Fin n), Measurable fun x ↦ ⟪u x, v⟫_𝕜) :
    IsMeasurableContinuousParsevalFrame 𝕜 u μ ↔ ∃ hu : MemLp u 2 μ, lpGram (hu.toLp u) = 1 := by
  refine ⟨fun hp ↦ ?_, fun ⟨hu, hG⟩ ↦ ?_⟩
  · have hu := hp.isMeasurableContinuousFrame.isMeasurableContinuousBessel.memLp_euclidean
    exact ⟨hu, (isMeasurableContinuousParsevalFrame_coeFn_iff_lpGram_eq_one (hu.toLp u)).mp
      (isMeasurableContinuousParsevalFrame_iff.mpr
        ((isMeasurableContinuousFrameWithBounds_toLp_iff hu hmeas).mp
          (isMeasurableContinuousParsevalFrame_iff.mp hp)))⟩
  · exact isMeasurableContinuousParsevalFrame_iff.mpr
      ((isMeasurableContinuousFrameWithBounds_toLp_iff hu hmeas).mpr
        (isMeasurableContinuousParsevalFrame_iff.mp
          ((isMeasurableContinuousParsevalFrame_coeFn_iff_lpGram_eq_one (hu.toLp u)).mpr hG)))
/-- Unguarded characterization of Euclidean continuous Parseval frames. -/
theorem isMeasurableContinuousParsevalFrame_euclidean_iff_measurable_and_gram_eq_one
    {u : X → EuclideanSpace 𝕜 (Fin n)} :
    IsMeasurableContinuousParsevalFrame 𝕜 u μ ↔
      (∀ v : EuclideanSpace 𝕜 (Fin n), Measurable fun x ↦ ⟪u x, v⟫_𝕜) ∧
        ∃ hu : MemLp u 2 μ, lpGram (hu.toLp u) = 1 :=
  ⟨fun hp ↦ ⟨hp.isMeasurableContinuousFrame.measurable,
      (isMeasurableContinuousParsevalFrame_euclidean_iff_gram_eq_one
        hp.isMeasurableContinuousFrame.measurable).mp hp⟩,
    fun ⟨hm, h⟩ ↦ (isMeasurableContinuousParsevalFrame_euclidean_iff_gram_eq_one hm).mpr h⟩

/-- Quantitative diagonal-dominance criterion in `Fin 2`. -/
theorem isMeasurableContinuousFrameWithBounds_finTwo_of_norm_inner_lt_min
    (u : Lp (EuclideanSpace 𝕜 (Fin 2)) 2 μ)
    (h : ‖⟪lpCoord u 0, lpCoord u 1⟫_𝕜‖ < min (‖lpCoord u 0‖ ^ 2) (‖lpCoord u 1‖ ^ 2)) :
    IsMeasurableContinuousFrameWithBounds 𝕜 u μ
      (min (‖lpCoord u 0‖ ^ 2) (‖lpCoord u 1‖ ^ 2) - ‖⟪lpCoord u 0, lpCoord u 1⟫_𝕜‖)
      (‖u‖ ^ 2) := by
  set m := min (‖lpCoord u 0‖ ^ 2) (‖lpCoord u 1‖ ^ 2)
  set c := ‖⟪lpCoord u 0, lpCoord u 1⟫_𝕜‖
  have hAB : m - c ≤ ‖u‖ ^ 2 := by
    have hnorm : ‖lpCoord u 0‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_sq_eq_sum_norm_lpCoord_sq, Fin.sum_univ_two]
      exact le_add_of_nonneg_right (sq_nonneg _)
    linarith [min_le_left (‖lpCoord u 0‖ ^ 2) (‖lpCoord u 1‖ ^ 2),
      norm_nonneg ⟪lpCoord u 0, lpCoord u 1⟫_𝕜]
  have hB := isMeasurableContinuousBesselWithBound_coeFn u
  refine isMeasurableContinuousFrameWithBounds_iff.mpr
    ⟨sub_pos.mpr h, hAB, hB.measurable, fun v ↦ ⟨hB.integrable v, ?_, hB.integral_le v⟩⟩
  have hexp : ∫ x, ‖⟪u x, v⟫_𝕜‖ ^ 2 ∂μ =
      ‖v 0‖ ^ 2 * ‖lpCoord u 0‖ ^ 2 + ‖v 1‖ ^ 2 * ‖lpCoord u 1‖ ^ 2 +
        2 * RCLike.re (star (v 0) * v 1 * ⟪lpCoord u 1, lpCoord u 0⟫_𝕜) := by
    have h1 := congrArg RCLike.re (ofReal_integral_norm_inner_sq_eq_sum u v)
    simp only [RCLike.ofReal_re, Fin.sum_univ_two, map_add, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow] at h1
    have hre_cross : RCLike.re (star (v 1) * v 0 * ⟪lpCoord u 0, lpCoord u 1⟫_𝕜) =
        RCLike.re (star (v 0) * v 1 * ⟪lpCoord u 1, lpCoord u 0⟫_𝕜) := by
      rw [← RCLike.conj_re, ← RCLike.star_def, star_mul, star_mul, star_star, RCLike.star_def,
        inner_conj_symm]; ring_nf
    have hd : ∀ i : Fin 2, RCLike.re (star (v i) * v i * ((‖lpCoord u i‖ ^ 2 : ℝ) : 𝕜)) =
        ‖v i‖ ^ 2 * ‖lpCoord u i‖ ^ 2 := fun i ↦ by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
        RCLike.ofReal_re]
    simp_rw [norm_inner_symm (u _)]; rw [h1, hd 0, hd 1, hre_cross]; ring
  have hdiag : m * ‖v‖ ^ 2 ≤ ‖v 0‖ ^ 2 * ‖lpCoord u 0‖ ^ 2 + ‖v 1‖ ^ 2 * ‖lpCoord u 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans_eq
      (mul_comm _ _)) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans_eq
      (mul_comm _ _))
  have hab : |2 * RCLike.re (star (v 0) * v 1 * ⟪lpCoord u 1, lpCoord u 0⟫_𝕜)| ≤ c * ‖v‖ ^ 2 := by
    calc |2 * RCLike.re (star (v 0) * v 1 * ⟪lpCoord u 1, lpCoord u 0⟫_𝕜)|
        = 2 * |RCLike.re (star (v 0) * v 1 * ⟪lpCoord u 1, lpCoord u 0⟫_𝕜)| := by
          rw [abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * ‖star (v 0) * v 1 * ⟪lpCoord u 1, lpCoord u 0⟫_𝕜‖ := by
          gcongr; exact RCLike.abs_re_le_norm _
      _ = (2 * ‖v 0‖ * ‖v 1‖) * c := by rw [norm_mul, norm_mul, norm_star, norm_inner_symm]; ring
      _ ≤ (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) * c := by gcongr; exact two_mul_le_add_sq ‖v 0‖ ‖v 1‖
      _ = c * ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_comm]
  rw [hexp]; linarith [(abs_le.mp hab).1]
/-- Diagonal-dominance sufficient condition for continuous frames in `Fin 2`. -/
theorem isMeasurableContinuousFrame_finTwo_of_norm_inner_lt_min
    (u : Lp (EuclideanSpace 𝕜 (Fin 2)) 2 μ)
    (h : ‖⟪lpCoord u 0, lpCoord u 1⟫_𝕜‖ < min (‖lpCoord u 0‖ ^ 2) (‖lpCoord u 1‖ ^ 2)) :
    IsMeasurableContinuousFrame 𝕜 u μ :=
  (isMeasurableContinuousFrameWithBounds_finTwo_of_norm_inner_lt_min u
    h).isMeasurableContinuousFrame
end EuclideanCharacterizations

/-! ### Topological properties of frame and Stiefel tuple spaces -/

section HilbertTupleTopology
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Any inner product space of rank at least `n` admits a linearly independent `n`-tuple. -/
theorem exists_linearIndependent_of_le_rank (n : ℕ) (hn : (n : Cardinal) ≤ Module.rank 𝕜 E) :
    ∃ a : Fin n → E, LinearIndependent 𝕜 a := _root_.exists_linearIndependent_of_le_rank hn
/-- Any inner product space of rank at least `n` admits an orthonormal `n`-tuple. -/
theorem exists_orthonormal_of_le_rank (n : ℕ) (hn : (n : Cardinal) ≤ Module.rank 𝕜 E) :
    ∃ a : Fin n → E, Orthonormal 𝕜 a := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (𝕜 := 𝕜) (E := E) n hn
  exact ⟨gramSchmidtNormed 𝕜 v, gramSchmidtNormed_orthonormal hv⟩

/-- In a Hilbert space `E`, if `n + finrank 𝕜 W ≤ rank 𝕜 E`, then `Wᗮ` admits an orthonormal
`n`-tuple. -/
theorem exists_orthonormal_mem_orthogonal_of_add_le_rank
    (n : ℕ) (W : Submodule 𝕜 E) [FiniteDimensional 𝕜 W]
    (hdim : (n : Cardinal) + Module.finrank 𝕜 W ≤ Module.rank 𝕜 E) :
    ∃ a : Fin n → E, Orthonormal 𝕜 a ∧ ∀ k, a k ∈ Wᗮ := by
  have hrank : (n : Cardinal) ≤ Module.rank 𝕜 Wᗮ := by
    by_cases hfin : FiniteDimensional 𝕜 E
    · have hadd := W.finrank_add_finrank_orthogonal
      have hnat : n + Module.finrank 𝕜 W ≤ Module.finrank 𝕜 E := by
        rw [← Module.finrank_eq_rank 𝕜 E] at hdim; exact_mod_cast hdim
      rw [← Module.finrank_eq_rank 𝕜 Wᗮ]; exact_mod_cast (by omega : n ≤ Module.finrank 𝕜 Wᗮ)
    · have hinf : ¬ FiniteDimensional 𝕜 Wᗮ := fun hWperp ↦ by
        have htop : (⊤ : Submodule 𝕜 E) = W ⊔ Wᗮ :=
          (Submodule.sup_orthogonal_of_hasOrthogonalProjection).symm
        have hfinTop : Module.Finite 𝕜 (⊤ : Submodule 𝕜 E) := htop ▸ inferInstance
        exact hfin (Module.Finite.equiv (Submodule.topEquiv (R := 𝕜) (M := E)))
      exact (Cardinal.natCast_lt_aleph0).le.trans
        (le_of_not_gt fun hlt ↦ hinf (Module.rank_lt_aleph0_iff.mp hlt))
  obtain ⟨b, hb⟩ := exists_orthonormal_of_le_rank (𝕜 := 𝕜) (E := Wᗮ) n hrank
  exact ⟨fun k ↦ (b k : E), (Wᗮ.subtypeₗᵢ).orthonormal_comp_iff.mpr hb, fun k ↦ (b k).property⟩

/-- Continuity of the Gramian map `w ↦ Matrix.gram 𝕜 w` on `Fin n → E`. -/
theorem continuous_gram (n : ℕ) : Continuous fun w : Fin n → E ↦ Matrix.gram 𝕜 w :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_inner.comp₂ (continuous_apply i) (continuous_apply j)
/-- The set of linearly independent `n`-tuples is open in `Fin n → E`. -/
theorem isOpen_setOf_linearIndependent_fin (n : ℕ) :
    IsOpen {w : Fin n → E | LinearIndependent 𝕜 w} := by
  rw [show {w : Fin n → E | LinearIndependent 𝕜 w} =
    (fun w : Fin n → E ↦ (Matrix.gram 𝕜 w).det) ⁻¹' {0}ᶜ by
    ext w; simp [Matrix.det_gram_ne_zero_iff_linearIndependent]]
  exact isOpen_compl_singleton.preimage (continuous_gram n).matrix_det
/-- The Stiefel set of orthonormal `n`-tuples is closed in `Fin n → E`. -/
theorem isClosed_setOf_orthonormal_fin (n : ℕ) : IsClosed {w : Fin n → E | Orthonormal 𝕜 w} := by
  rw [show {w : Fin n → E | Orthonormal 𝕜 w} = (fun w : Fin n → E ↦ Matrix.gram 𝕜 w) ⁻¹' {1} by
    ext w; simp [Matrix.gram_eq_one_iff_orthonormal]]
  exact isClosed_singleton.preimage (continuous_gram n)

/-- When `n ≤ rank 𝕜 E`, linearly independent `n`-tuples are dense in `Fin n → E`. -/
theorem dense_setOf_linearIndependent_fin_of_le_rank (n : ℕ)
    (hn : (n : Cardinal) ≤ Module.rank 𝕜 E) : Dense {w : Fin n → E | LinearIndependent 𝕜 w} := by
  obtain ⟨a, ha⟩ := exists_linearIndependent_of_le_rank (𝕜 := 𝕜) (E := E) n hn
  rw [Metric.dense_iff]; intro u ε hε
  let P : Matrix (Fin n) (Fin n) (Polynomial 𝕜) := Matrix.of fun i j ↦
    Polynomial.C ⟪u i, u j⟫_𝕜 +
      Polynomial.C (⟪u i, a j - u j⟫_𝕜 + ⟪a i - u i, u j⟫_𝕜) * Polynomial.X +
      Polynomial.C ⟪a i - u i, a j - u j⟫_𝕜 * Polynomial.X ^ 2
  let p : Polynomial 𝕜 := P.det
  have hp_eval : ∀ t : ℝ, p.eval (t : 𝕜) =
      (Matrix.gram 𝕜 fun k ↦ u k + (t : 𝕜) • (a k - u k)).det := fun t ↦ by
    change Polynomial.evalRingHom (t : 𝕜) P.det = _
    rw [RingHom.map_det]; congr 1; ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    simp only [P, Matrix.of_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
      Matrix.gram_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_ofReal]; ring
  have hp_ne : p ≠ 0 := fun h0 ↦ (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr ha) <| by
    simpa [h0] using (hp_eval 1).symm
  let δ : ℝ := min 1 (ε / (‖a - u‖ + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (add_pos_of_nonneg_of_pos (norm_nonneg _)
    zero_lt_one))
  obtain ⟨t, htI, htroot⟩ := ((Set.Ioo_infinite hδ).sdiff
    ((p.roots.toFinset.finite_toSet).preimage RCLike.ofReal_injective.injOn)).nonempty
  have hdet : (Matrix.gram 𝕜 fun k ↦ u k + (t : 𝕜) • (a k - u k)).det ≠ 0 := by
    rw [← hp_eval t]; exact fun hev ↦ htroot (by simpa [Polynomial.mem_roots hp_ne] using hev)
  refine ⟨fun k ↦ u k + (t : 𝕜) • (a k - u k), ?_,
    Matrix.det_gram_ne_zero_iff_linearIndependent.mp hdet⟩
  rw [Metric.mem_ball, dist_eq_norm, show (fun k ↦ u k + (t : 𝕜) • (a k - u k)) - u =
    (t : 𝕜) • (a - u) by ext k; simp, norm_smul, RCLike.norm_ofReal, abs_of_pos htI.1]
  by_cases hau : ‖a - u‖ = 0
  · rw [hau, mul_zero]; exact hε
  · calc t * ‖a - u‖ < (ε / (‖a - u‖ + 1)) * ‖a - u‖ := mul_lt_mul_of_pos_right
          (htI.2.trans_le (min_le_right _ _)) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hau))
      _ ≤ (ε / (‖a - u‖ + 1)) * (‖a - u‖ + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ ε (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one).ne'

private lemma exists_orthonormal_orthogonal_sum_elim {n : ℕ}
    (hdim : ((3 * n : ℕ) : Cardinal) ≤ Module.rank 𝕜 E) (u v : Fin n → E) :
    ∃ a : Fin n → E, Orthonormal 𝕜 a ∧
      (∀ k, u k ∈ Submodule.span 𝕜 (Set.range (Sum.elim u v))) ∧
      (∀ k, v k ∈ Submodule.span 𝕜 (Set.range (Sum.elim u v))) ∧
      (∀ k, a k ∈ (Submodule.span 𝕜 (Set.range (Sum.elim u v)))ᗮ) := by
  let W : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range (Sum.elim u v))
  have : FiniteDimensional 𝕜 W :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range (Sum.elim u v))
  have hfinW : Module.finrank 𝕜 W ≤ 2 * n := by
    have hle := LinearMap.finrank_range_le (Fintype.linearCombination 𝕜 (Sum.elim u v))
    rw [Fintype.range_linearCombination] at hle; exact hle.trans_eq (by simp [two_mul])
  have hadd : (n : Cardinal) + Module.finrank 𝕜 W ≤ Module.rank 𝕜 E :=
    (show (n : Cardinal) + Module.finrank 𝕜 W ≤ ((3 * n : ℕ) : Cardinal) by
      norm_cast; omega).trans hdim
  obtain ⟨a, ha, haW⟩ := exists_orthonormal_mem_orthogonal_of_add_le_rank n W hadd
  exact ⟨a, ha, fun k ↦ Submodule.subset_span ⟨Sum.inl k, rfl⟩,
    fun k ↦ Submodule.subset_span ⟨Sum.inr k, rfl⟩, haW⟩

private lemma linearIndependent_segment_orthogonal {n : ℕ} (W : Submodule 𝕜 E)
    {u a : Fin n → E} (hu : LinearIndependent 𝕜 u) (ha : LinearIndependent 𝕜 a)
    (huW : ∀ k, u k ∈ W) (haW : ∀ k, a k ∈ Wᗮ) {t : ℝ} :
    LinearIndependent 𝕜 fun k ↦ (1 - (t : 𝕜)) • u k + (t : 𝕜) • a k := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hcomb : (1 - (t : 𝕜)) • ∑ k : Fin n, c k • u k + (t : 𝕜) • ∑ k : Fin n, c k • a k = 0 := by
    simpa only [Finset.smul_sum, smul_add, smul_smul, mul_comm (1 - (t : 𝕜)), mul_comm (t : 𝕜),
      ← Finset.sum_add_distrib] using hc
  have hsplit := eq_neg_of_add_eq_zero_left hcomb
  have hzero : (1 - (t : 𝕜)) • ∑ k : Fin n, c k • u k = 0 :=
    inner_self_eq_zero.mp (Submodule.inner_left_of_mem_orthogonal
      (W.smul_mem _ (W.sum_mem fun k _ ↦ W.smul_mem _ (huW k)))
      (hsplit ▸ Wᗮ.neg_mem (Wᗮ.smul_mem _ (Wᗮ.sum_mem fun k _ ↦ Wᗮ.smul_mem _ (haW k)))))
  by_cases ht : t = 0
  · rw [ht, RCLike.ofReal_zero, sub_zero, one_smul] at hzero
    exact Fintype.linearIndependent_iff.mp hu c hzero
  · exact Fintype.linearIndependent_iff.mp ha c ((smul_eq_zero_iff_right
      (fun h0 ↦ ht (RCLike.ofReal_eq_zero.mp h0))).mp (neg_eq_zero.mp (hsplit.symm.trans hzero)))

/-- Two-segment polygonal join via an orthogonal orthonormal tuple when `3 * n ≤ rank 𝕜 E`. -/
theorem polygonal_connected_setOf_linearIndependent_fin_of_three_mul_le_rank
    (n : ℕ) (hdim : ((3 * n : ℕ) : Cardinal) ≤ Module.rank 𝕜 E)
    {u v : Fin n → E} (hu : LinearIndependent 𝕜 u) (hv : LinearIndependent 𝕜 v) :
    ∃ a : Fin n → E, Orthonormal 𝕜 a ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        LinearIndependent 𝕜 fun k ↦ (1 - (t : 𝕜)) • u k + (t : 𝕜) • a k) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        LinearIndependent 𝕜 fun k ↦ (1 - (t : 𝕜)) • a k + (t : 𝕜) • v k) := by
  obtain ⟨a, ha_orth, huW, hvW, haW⟩ := exists_orthonormal_orthogonal_sum_elim hdim u v
  refine ⟨a, ha_orth, fun t _ ↦ linearIndependent_segment_orthogonal _ hu
      ha_orth.linearIndependent huW haW, fun t _ ↦ ?_⟩
  convert linearIndependent_segment_orthogonal _ hv ha_orth.linearIndependent hvW haW (t := 1 - t)
    using 2 with k
  simp only [RCLike.ofReal_sub, RCLike.ofReal_one, sub_sub_cancel, add_comm]

/-- Any two linearly independent `n`-tuples are `JoinedIn` when `3 * n ≤ rank 𝕜 E`. -/
theorem joinedIn_polygonal_setOf_linearIndependent_fin_of_three_mul_le_rank
    (n : ℕ) (hdim : ((3 * n : ℕ) : Cardinal) ≤ Module.rank 𝕜 E)
    {u v : Fin n → E} (hu : LinearIndependent 𝕜 u) (hv : LinearIndependent 𝕜 v) :
    JoinedIn {w : Fin n → E | LinearIndependent 𝕜 w} u v := by
  obtain ⟨a, _, h1, h2⟩ :=
    polygonal_connected_setOf_linearIndependent_fin_of_three_mul_le_rank n hdim hu hv
  have hseg : ∀ (p q : Fin n → E),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, LinearIndependent 𝕜 fun k ↦ (1 - (t : 𝕜)) • p k + (t : 𝕜) • q k) →
      JoinedIn {w : Fin n → E | LinearIndependent 𝕜 w} p q := fun p q hq ↦
    JoinedIn.ofLine (f := fun t : ℝ ↦ fun k ↦ (1 - (t : 𝕜)) • p k + (t : 𝕜) • q k)
      ((continuous_pi fun _ ↦ ((continuous_const.sub RCLike.continuous_ofReal).smul
        continuous_const).add (RCLike.continuous_ofReal.smul continuous_const)).continuousOn)
      (by ext k; simp) (by ext k; simp) (by rintro _ ⟨t, ht, rfl⟩; exact hq t ht)
  exact (hseg u a h1).trans (hseg a v h2)

/-- Path-connectedness of linearly independent `n`-tuples when `3 * n ≤ rank 𝕜 E`. -/
theorem isPathConnected_setOf_linearIndependent_fin_of_three_mul_le_rank
    (n : ℕ) (hdim : ((3 * n : ℕ) : Cardinal) ≤ Module.rank 𝕜 E) :
    IsPathConnected {w : Fin n → E | LinearIndependent 𝕜 w} := by
  rw [isPathConnected_iff]
  have hle : (n : Cardinal) ≤ Module.rank 𝕜 E :=
    (show (n : Cardinal) ≤ ((3 * n : ℕ) : Cardinal) by norm_cast; omega).trans hdim
  obtain ⟨u₀, hu₀⟩ := exists_linearIndependent_of_le_rank (𝕜 := 𝕜) (E := E) n hle
  exact ⟨⟨u₀, hu₀⟩, fun _ hu _ hv ↦
    joinedIn_polygonal_setOf_linearIndependent_fin_of_three_mul_le_rank n hdim hu hv⟩

private lemma joinedIn_orthonormal_via_orthogonal {n : ℕ} (W : Submodule 𝕜 E)
    {u a : Fin n → E} (hu : Orthonormal 𝕜 u) (ha : Orthonormal 𝕜 a)
    (huW : ∀ k, u k ∈ W) (haW : ∀ k, a k ∈ Wᗮ) :
    JoinedIn {w : Fin n → E | Orthonormal 𝕜 w} a u := by
  have hpos : ∀ t : ℝ, 0 < 2 * t ^ 2 - 2 * t + 1 := fun t ↦ by nlinarith [sq_nonneg (t - 1 / 2)]
  have hden_ne : ∀ t : ℝ, √(2 * t ^ 2 - 2 * t + 1) ≠ 0 := fun t ↦ (Real.sqrt_pos.mpr (hpos t)).ne'
  let γ : ℝ → Fin n → E := fun t k ↦
    (((√(2 * t ^ 2 - 2 * t + 1))⁻¹ : ℝ) : 𝕜) • ((t : 𝕜) • u k + ((1 - t : ℝ) : 𝕜) • a k)
  refine JoinedIn.ofLine (f := γ) ?_ (by ext k; simp [γ]) (by ext k; simp [γ]) ?_
  · refine (continuous_pi fun k ↦ ?_).continuousOn
    exact (RCLike.continuous_ofReal.comp ((Continuous.sqrt
      (by fun_prop : Continuous fun t : ℝ ↦ 2 * t ^ 2 - 2 * t + 1)).inv₀ hden_ne)).smul
      ((RCLike.continuous_ofReal.smul continuous_const).add
        ((RCLike.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
          continuous_const))
  · rintro _ ⟨t, _, rfl⟩
    classical
    rw [Set.mem_ofPred_eq, orthonormal_iff_ite]; intro k l
    have h_ua : ⟪u k, a l⟫_𝕜 = 0 := Submodule.inner_right_of_mem_orthogonal (huW k) (haW l)
    have h_au : ⟪a k, u l⟫_𝕜 = 0 := Submodule.inner_left_of_mem_orthogonal (huW l) (haW k)
    have h_uu : ⟪u k, u l⟫_𝕜 = if k = l then (1 : 𝕜) else 0 := orthonormal_iff_ite.mp hu k l
    have h_aa : ⟪a k, a l⟫_𝕜 = if k = l then (1 : 𝕜) else 0 := orthonormal_iff_ite.mp ha k l
    have hscale : (((√(2 * t ^ 2 - 2 * t + 1))⁻¹ : ℝ) : 𝕜) *
        (((√(2 * t ^ 2 - 2 * t + 1))⁻¹ : ℝ) : 𝕜) *
        ((t : 𝕜) * (t : 𝕜) + ((1 - t : ℝ) : 𝕜) * ((1 - t : ℝ) : 𝕜)) = 1 := by
      exact_mod_cast (show (√(2 * t ^ 2 - 2 * t + 1))⁻¹ * (√(2 * t ^ 2 - 2 * t + 1))⁻¹ *
          (t * t + (1 - t) * (1 - t)) = 1 by
        have hsq : √(2 * t ^ 2 - 2 * t + 1) * √(2 * t ^ 2 - 2 * t + 1) =
            t * t + (1 - t) * (1 - t) := by rw [← pow_two, Real.sq_sqrt (hpos t).le]; ring
        rw [← hsq, ← mul_assoc, mul_assoc ((√(2 * t ^ 2 - 2 * t + 1))⁻¹),
          inv_mul_cancel₀ (hden_ne t), mul_one, inv_mul_cancel₀ (hden_ne t)])
    simp only [γ, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      RCLike.conj_ofReal, h_ua, h_au, mul_zero, add_zero, zero_add, h_uu, h_aa]
    rw [show (((√(2 * t ^ 2 - 2 * t + 1))⁻¹ : ℝ) : 𝕜) *
          ((t : 𝕜) * ((((√(2 * t ^ 2 - 2 * t + 1))⁻¹ : ℝ) : 𝕜) * ((t : 𝕜) *
              if k = l then 1 else 0)) +
            ((1 - t : ℝ) : 𝕜) * ((((√(2 * t ^ 2 - 2 * t + 1))⁻¹ : ℝ) : 𝕜) *
              (((1 - t : ℝ) : 𝕜) * if k = l then 1 else 0))) =
        ((((√(2 * t ^ 2 - 2 * t + 1))⁻¹ : ℝ) : 𝕜) *
          (((√(2 * t ^ 2 - 2 * t + 1))⁻¹ : ℝ) : 𝕜) *
          ((t : 𝕜) * (t : 𝕜) + ((1 - t : ℝ) : 𝕜) * ((1 - t : ℝ) : 𝕜))) *
          (if k = l then (1 : 𝕜) else 0) by ring, hscale, one_mul]

/-- Path-connectedness of orthonormal `n`-tuples when `3 * n ≤ rank 𝕜 E`. -/
theorem isPathConnected_setOf_orthonormal_fin_of_three_mul_le_rank
    (n : ℕ) (hdim : ((3 * n : ℕ) : Cardinal) ≤ Module.rank 𝕜 E) :
    IsPathConnected {w : Fin n → E | Orthonormal 𝕜 w} := by
  rw [isPathConnected_iff]
  have hle : (n : Cardinal) ≤ Module.rank 𝕜 E :=
    (show (n : Cardinal) ≤ ((3 * n : ℕ) : Cardinal) by norm_cast; omega).trans hdim
  obtain ⟨u₀, hu₀⟩ := exists_orthonormal_of_le_rank (𝕜 := 𝕜) (E := E) n hle
  refine ⟨⟨u₀, hu₀⟩, fun u hu v hv ↦ ?_⟩
  obtain ⟨a, ha, huW, hvW, haW⟩ := exists_orthonormal_orthogonal_sum_elim hdim u v
  exact (joinedIn_orthonormal_via_orthogonal _ hu ha huW haW).symm.trans
    (joinedIn_orthonormal_via_orthogonal _ hv ha hvW haW)
end HilbertTupleTopology

section FrameSetTopology
variable {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} {n : ℕ}

variable (𝕜 μ n) in
/-- The set of `L²(μ; 𝕜ⁿ)` continuous frames for `EuclideanSpace 𝕜 (Fin n)`. -/
def continuousFrameSetLp : Set (Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :=
  {u | IsMeasurableContinuousFrame 𝕜 u μ}
variable (𝕜 μ n) in
/-- Definitional equation for `InnerProductSpace.continuousFrameSetLp`. -/
theorem continuousFrameSetLp_def :
    continuousFrameSetLp 𝕜 μ n =
      {u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ | IsMeasurableContinuousFrame 𝕜 u μ} := by rfl
/-- Membership characterization for `InnerProductSpace.continuousFrameSetLp`. -/
@[simp, grind =] theorem mem_continuousFrameSetLp_iff {u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ} :
    u ∈ continuousFrameSetLp 𝕜 μ n ↔ IsMeasurableContinuousFrame 𝕜 u μ := by rfl
variable (𝕜 μ n) in
/-- The set of `L²(μ; 𝕜ⁿ)` continuous Parseval frames for `EuclideanSpace 𝕜 (Fin n)`. -/
def continuousParsevalFrameSetLp : Set (Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ) :=
  {u | IsMeasurableContinuousParsevalFrame 𝕜 u μ}
variable (𝕜 μ n) in
/-- Definitional equation for `InnerProductSpace.continuousParsevalFrameSetLp`. -/
theorem continuousParsevalFrameSetLp_def :
    continuousParsevalFrameSetLp 𝕜 μ n =
      {u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ | IsMeasurableContinuousParsevalFrame 𝕜 u μ} := by rfl
/-- Membership characterization for `InnerProductSpace.continuousParsevalFrameSetLp`. -/
@[simp, grind =] theorem mem_continuousParsevalFrameSetLp_iff
    {u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ} :
    u ∈ continuousParsevalFrameSetLp 𝕜 μ n ↔ IsMeasurableContinuousParsevalFrame 𝕜 u μ := by rfl
/-- Every continuous Parseval frame lies in `continuousFrameSetLp`. -/
theorem continuousParsevalFrameSetLp_subset_continuousFrameSetLp :
    continuousParsevalFrameSetLp 𝕜 μ n ⊆ continuousFrameSetLp 𝕜 μ n :=
  fun _ hu ↦ hu.isMeasurableContinuousFrame

private def lpEuclideanTupleEquiv (μ : Measure X) (n : ℕ) :
    Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ ≃L[𝕜] (Fin n → Lp 𝕜 2 μ) :=
  (lpEuclideanEquiv 𝕜 μ n).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 𝕜 fun _ : Fin n ↦ Lp 𝕜 2 μ)

private lemma lpEuclideanTupleEquiv_apply_symm (w : Fin n → Lp 𝕜 2 μ) :
    lpCoord ((lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n).symm w) = w := by
  funext k
  change lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n ((lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n).symm w) k = w k
  simp

private lemma continuousFrameSetLp_eq_preimage :
    continuousFrameSetLp 𝕜 μ n = (lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n).toHomeomorph ⁻¹'
      {w : Fin n → Lp 𝕜 2 μ | LinearIndependent 𝕜 w} :=
  Set.ext fun u ↦ isMeasurableContinuousFrame_coeFn_iff_linearIndependent u

private lemma continuousParsevalFrameSetLp_eq_preimage :
    continuousParsevalFrameSetLp 𝕜 μ n = (lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n).toHomeomorph ⁻¹'
      {w : Fin n → Lp 𝕜 2 μ | Orthonormal 𝕜 w} :=
  Set.ext fun u ↦ isMeasurableContinuousParsevalFrame_coeFn_iff_orthonormal u

variable (𝕜 μ n) in
/-- `continuousFrameSetLp 𝕜 μ n` is open in `Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ`. -/
theorem isOpen_continuousFrameSetLp : IsOpen (continuousFrameSetLp 𝕜 μ n) := by
  rw [continuousFrameSetLp_eq_preimage]
  exact (isOpen_setOf_linearIndependent_fin n).preimage
    (lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n).toHomeomorph.continuous
/-- `continuousFrameSetLp 𝕜 μ n` is nonempty iff `n ≤ rank 𝕜 (Lp 𝕜 2 μ)`. -/
theorem nonempty_continuousFrameSetLp_iff :
    (continuousFrameSetLp 𝕜 μ n).Nonempty ↔ (n : Cardinal) ≤ Module.rank 𝕜 (Lp 𝕜 2 μ) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hn ↦ ?_⟩
  · simpa using ((isMeasurableContinuousFrame_coeFn_iff_linearIndependent u).mp
    hu).cardinal_lift_le_rank
  · obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_rank (𝕜 := 𝕜) (E := Lp 𝕜 2 μ) n hn
    refine ⟨(lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n).symm w, ?_⟩
    rw [mem_continuousFrameSetLp_iff, isMeasurableContinuousFrame_coeFn_iff_linearIndependent,
      lpEuclideanTupleEquiv_apply_symm]; exact hw
/-- Nonemptiness of `continuousFrameSetLp 𝕜 μ n` when `n ≤ rank 𝕜 (Lp 𝕜 2 μ)`. -/
theorem nonempty_continuousFrameSetLp_of_le_rank
    (hn : (n : Cardinal) ≤ Module.rank 𝕜 (Lp 𝕜 2 μ)) : (continuousFrameSetLp 𝕜 μ n).Nonempty :=
  nonempty_continuousFrameSetLp_iff.mpr hn
/-- Density of `continuousFrameSetLp 𝕜 μ n` when `n ≤ rank 𝕜 (Lp 𝕜 2 μ)`. -/
theorem dense_continuousFrameSetLp_of_le_rank
    (hn : (n : Cardinal) ≤ Module.rank 𝕜 (Lp 𝕜 2 μ)) : Dense (continuousFrameSetLp 𝕜 μ n) := by
  rw [continuousFrameSetLp_eq_preimage]
  exact (dense_setOf_linearIndependent_fin_of_le_rank n hn).preimage
    (lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n).toHomeomorph.isOpenMap

/-- Polygonal connectedness of `continuousFrameSetLp` through a Parseval midpoint when
`3 * n ≤ rank 𝕜 (Lp 𝕜 2 μ)`. -/
theorem polygonal_connected_continuousFrameSetLp_of_three_mul_le_rank
    (hdim : ((3 * n : ℕ) : Cardinal) ≤ Module.rank 𝕜 (Lp 𝕜 2 μ))
    {u v : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ}
    (hu : u ∈ continuousFrameSetLp 𝕜 μ n) (hv : v ∈ continuousFrameSetLp 𝕜 μ n) :
    ∃ a ∈ continuousParsevalFrameSetLp 𝕜 μ n,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - (t : 𝕜)) • u + (t : 𝕜) • a ∈ continuousFrameSetLp 𝕜 μ n) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - (t : 𝕜)) • a + (t : 𝕜) • v ∈ continuousFrameSetLp 𝕜 μ n) := by
  obtain ⟨wa, hwa_orth, h1, h2⟩ :=
    polygonal_connected_setOf_linearIndependent_fin_of_three_mul_le_rank n hdim
      ((isMeasurableContinuousFrame_coeFn_iff_linearIndependent u).mp hu)
      ((isMeasurableContinuousFrame_coeFn_iff_linearIndependent v).mp hv)
  let e := lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n
  refine ⟨e.symm wa, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [mem_continuousParsevalFrameSetLp_iff,
    isMeasurableContinuousParsevalFrame_coeFn_iff_orthonormal,
      lpEuclideanTupleEquiv_apply_symm]; exact hwa_orth
  · rw [mem_continuousFrameSetLp_iff, isMeasurableContinuousFrame_coeFn_iff_linearIndependent]
    convert h1 t ht using 1; funext k
    change e ((1 - (t : 𝕜)) • u + (t : 𝕜) • e.symm wa) k = _
    rw [e.map_add, e.map_smul, e.map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      e.apply_symm_apply]; rfl
  · rw [mem_continuousFrameSetLp_iff, isMeasurableContinuousFrame_coeFn_iff_linearIndependent]
    convert h2 t ht using 1; funext k
    change e ((1 - (t : 𝕜)) • e.symm wa + (t : 𝕜) • v) k = _
    rw [e.map_add, e.map_smul, e.map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      e.apply_symm_apply]; rfl
/-- Path-connectedness of `continuousFrameSetLp 𝕜 μ n` when `3 * n ≤ rank 𝕜 (Lp 𝕜 2 μ)`. -/
theorem isPathConnected_continuousFrameSetLp_of_three_mul_le_rank
    (hdim : ((3 * n : ℕ) : Cardinal) ≤ Module.rank 𝕜 (Lp 𝕜 2 μ)) :
    IsPathConnected (continuousFrameSetLp 𝕜 μ n) := by
  rw [continuousFrameSetLp_eq_preimage,
    (lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n).toHomeomorph.isPathConnected_preimage]
  exact isPathConnected_setOf_linearIndependent_fin_of_three_mul_le_rank n hdim

variable (𝕜 μ n) in
/-- `continuousParsevalFrameSetLp 𝕜 μ n` is closed in `Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ`. -/
theorem isClosed_continuousParsevalFrameSetLp : IsClosed (continuousParsevalFrameSetLp 𝕜 μ n) := by
  rw [continuousParsevalFrameSetLp_eq_preimage]
  exact (isClosed_setOf_orthonormal_fin n).preimage
    (lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n).toHomeomorph.continuous
/-- Every continuous Parseval frame in `Lp` has norm `√n`. -/
theorem norm_eq_sqrt_of_mem_continuousParsevalFrameSetLp
    {u : Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ} (hu : u ∈ continuousParsevalFrameSetLp 𝕜 μ n) :
    ‖u‖ = √n := by
  have horth := (isMeasurableContinuousParsevalFrame_coeFn_iff_orthonormal u).mp hu
  exact ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg n) (norm_nonneg u)).mpr
    (by rw [norm_sq_eq_sum_norm_lpCoord_sq]; simp [horth.norm_eq_one])).symm
variable (𝕜 μ n) in
/-- `continuousParsevalFrameSetLp 𝕜 μ n` is bounded in `Lp (EuclideanSpace 𝕜 (Fin n)) 2 μ`. -/
theorem isBounded_continuousParsevalFrameSetLp :
    Bornology.IsBounded (continuousParsevalFrameSetLp 𝕜 μ n) :=
  Metric.isBounded_sphere.subset fun _ hu ↦
    mem_sphere_zero_iff_norm.mpr (norm_eq_sqrt_of_mem_continuousParsevalFrameSetLp hu)
/-- `continuousParsevalFrameSetLp 𝕜 μ n` is nonempty iff `n ≤ rank 𝕜 (Lp 𝕜 2 μ)`. -/
theorem nonempty_continuousParsevalFrameSetLp_iff :
    (continuousParsevalFrameSetLp 𝕜 μ n).Nonempty ↔ (n : Cardinal) ≤ Module.rank 𝕜 (Lp 𝕜 2 μ) := by
  refine ⟨fun ⟨u, hu⟩ ↦ nonempty_continuousFrameSetLp_iff.mp
      ⟨u, continuousParsevalFrameSetLp_subset_continuousFrameSetLp hu⟩, fun hn ↦ ?_⟩
  obtain ⟨w, hw⟩ := exists_orthonormal_of_le_rank (𝕜 := 𝕜) (E := Lp 𝕜 2 μ) n hn
  refine ⟨(lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n).symm w, ?_⟩
  rw [mem_continuousParsevalFrameSetLp_iff,
    isMeasurableContinuousParsevalFrame_coeFn_iff_orthonormal,
    lpEuclideanTupleEquiv_apply_symm]; exact hw
/-- Nonemptiness of `continuousParsevalFrameSetLp 𝕜 μ n` when `n ≤ rank 𝕜 (Lp 𝕜 2 μ)`. -/
theorem nonempty_continuousParsevalFrameSetLp_of_le_rank
    (hn : (n : Cardinal) ≤ Module.rank 𝕜 (Lp 𝕜 2 μ)) :
    (continuousParsevalFrameSetLp 𝕜 μ n).Nonempty :=
  nonempty_continuousParsevalFrameSetLp_iff.mpr hn
/-- Path-connectedness of `continuousParsevalFrameSetLp 𝕜 μ n` when
`3 * n ≤ rank 𝕜 (Lp 𝕜 2 μ)`. -/
theorem isPathConnected_continuousParsevalFrameSetLp_of_three_mul_le_rank
    (hdim : ((3 * n : ℕ) : Cardinal) ≤ Module.rank 𝕜 (Lp 𝕜 2 μ)) :
    IsPathConnected (continuousParsevalFrameSetLp 𝕜 μ n) := by
  rw [continuousParsevalFrameSetLp_eq_preimage,
    (lpEuclideanTupleEquiv (𝕜 := 𝕜) μ n).toHomeomorph.isPathConnected_preimage]
  exact isPathConnected_setOf_orthonormal_fin_of_three_mul_le_rank n hdim
end FrameSetTopology

/-! ### Concrete `Fin 2` witnesses and sharpness obstructions -/

section Witnesses

private lemma memLp_continuousParsevalUnit :
    MemLp Examples.continuousParsevalUnit 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  Examples.isMeasurableContinuousParsevalFrame_continuousParsevalUnit.isMeasurableContinuousFrame
    |>.isMeasurableContinuousBessel.memLp_euclidean

/-- `L²` lift of `Examples.continuousParsevalUnit` on `[0, 1]`. -/
def continuousParsevalUnitLp :
    Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_continuousParsevalUnit.toLp Examples.continuousParsevalUnit
/-- `continuousParsevalUnitLp` belongs to `continuousParsevalFrameSetLp`. -/
theorem continuousParsevalUnitLp_mem_continuousParsevalFrameSetLp :
    continuousParsevalUnitLp ∈
      continuousParsevalFrameSetLp ℂ (volume.restrict (Set.Icc (0 : ℝ) 1)) 2 := by
  rw [mem_continuousParsevalFrameSetLp_iff, isMeasurableContinuousParsevalFrame_iff]
  exact (PaperLib.InnerProductSpace.isMeasurableContinuousFrameWithBounds_congr_ae
    (Examples.isMeasurableContinuousParsevalFrame_continuousParsevalUnit
      |>.isMeasurableContinuousFrame.measurable)
    (isMeasurableContinuousBesselWithBound_coeFn continuousParsevalUnitLp).measurable
    memLp_continuousParsevalUnit.coeFn_toLp.symm).mp
    (isMeasurableContinuousParsevalFrame_iff.mp
      Examples.isMeasurableContinuousParsevalFrame_continuousParsevalUnit)
/-- The Gramian of `continuousParsevalUnitLp` is `1`. -/
theorem lpGram_continuousParsevalUnitLp : lpGram continuousParsevalUnitLp = 1 :=
  (isMeasurableContinuousParsevalFrame_coeFn_iff_lpGram_eq_one continuousParsevalUnitLp).mp
    continuousParsevalUnitLp_mem_continuousParsevalFrameSetLp

private lemma memLp_finCount {𝕜 X : Type*} [RCLike 𝕜] [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} (f : X → EuclideanSpace 𝕜 (Fin n)) :
    MemLp f 2 Measure.count :=
  (memLp_two_iff_integrable_sq_norm
    (measurable_of_finite f).stronglyMeasurable.aestronglyMeasurable).mpr
    (integrable_count_iff.mpr Summable.of_finite)

private def countFinTwoFrame (a b c d : ℝ) :
    Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure (Fin 2)) :=
  (memLp_finCount
    (fun i : Fin 2 ↦ WithLp.toLp 2 (if i = 0 then ![a, b] else ![c, d]))).toLp _

private lemma lpCoord_countFinTwoFrame (a b c d : ℝ) (k i : Fin 2) :
    lpCoord (countFinTwoFrame a b c d) k i = (if i = 0 then ![a, b] else ![c, d]) k := by
  have hae : ∀ᵐ x ∂(Measure.count : Measure (Fin 2)),
      lpCoord (countFinTwoFrame a b c d) k x = (if x = 0 then ![a, b] else ![c, d]) k := by
    filter_upwards [coeFn_lpCoord (countFinTwoFrame a b c d) k,
      (MemLp.coeFn_toLp (memLp_finCount (𝕜 := ℝ) fun x : Fin 2 ↦
        WithLp.toLp 2 (if x = 0 then ![a, b] else ![c, d])))] with x hx1 hx2
    dsimp only [countFinTwoFrame] at hx1 ⊢
    rw [hx1, hx2, PiLp.toLp_apply]
  exact (Measure.ae_count_iff.mp hae) i

private lemma lpGram_countFinTwoFrame (a b c d : ℝ) :
    lpGram (countFinTwoFrame a b c d) =
      Matrix.of ![![a ^ 2 + c ^ 2, a * b + c * d], ![a * b + c * d, b ^ 2 + d ^ 2]] := by
  ext j k; rw [lpGram_apply, L2.inner_def, MeasureTheory.integral_count]
  simp_rw [RCLike.inner_apply, conj_trivial, lpCoord_countFinTwoFrame]
  fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_two] <;> ring

/-- Discrete `Fin 2` family `u 0 = (1, 1)`, `u 1 = (0, 2)` in `L²(Fin 2, #; ℝ²)` witnessing
non-necessity of `isMeasurableContinuousFrame_finTwo_of_norm_inner_lt_min`. -/
def finTwoSharpFrame : Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure (Fin 2)) :=
  countFinTwoFrame 1 1 0 2
/-- `finTwoSharpFrame` belongs to `continuousFrameSetLp`. -/
theorem finTwoSharpFrame_mem_continuousFrameSetLp :
    finTwoSharpFrame ∈ continuousFrameSetLp ℝ (Measure.count : Measure (Fin 2)) 2 := by
  rw [mem_continuousFrameSetLp_iff, isMeasurableContinuousFrame_coeFn_iff_det_ne_zero,
    finTwoSharpFrame,
    lpGram_countFinTwoFrame, Matrix.det_fin_two]; norm_num
/-- `finTwoSharpFrame` violates the strict diagonal-dominance condition. -/
theorem not_norm_inner_lt_min_finTwoSharpFrame :
    ¬ (‖⟪lpCoord finTwoSharpFrame 0, lpCoord finTwoSharpFrame 1⟫_ℝ‖ <
      min (‖lpCoord finTwoSharpFrame 0‖ ^ 2) (‖lpCoord finTwoSharpFrame 1‖ ^ 2)) := by
  have hG := lpGram_countFinTwoFrame 1 1 0 2
  have h00 : ‖lpCoord finTwoSharpFrame 0‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ)]
    simpa [finTwoSharpFrame, hG] using congrFun (congrFun hG 0) 0
  have h11 : ‖lpCoord finTwoSharpFrame 1‖ ^ 2 = 5 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ)]
    have h := congrFun (congrFun hG 1) 1; norm_num at h; simpa [finTwoSharpFrame] using h
  have h01 : ⟪lpCoord finTwoSharpFrame 0, lpCoord finTwoSharpFrame 1⟫_ℝ = 1 := by
    simpa [finTwoSharpFrame, hG] using congrFun (congrFun hG 0) 1
  rw [h00, h11, h01, norm_one]; norm_num

/-- On `(Unit, Measure.count)`, `continuousFrameSetLp 𝕜 Measure.count 2` is empty. -/
theorem continuousFrameSetLp_unit_eq_empty (𝕜 : Type*) [RCLike 𝕜] :
    continuousFrameSetLp 𝕜 (Measure.count : Measure Unit) 2 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro u hu
  have hle : ((2 : ℕ) : Cardinal) ≤ Module.rank 𝕜 (Lp 𝕜 2 (Measure.count : Measure Unit)) :=
    nonempty_continuousFrameSetLp_iff.mp ⟨u, hu⟩
  let eval : Lp 𝕜 2 (Measure.count : Measure Unit) →ₗ[𝕜] 𝕜 :=
    { toFun := fun f ↦ f ()
      map_add' := fun f g ↦ (Measure.ae_count_iff.mp (Lp.coeFn_add f g)) ()
      map_smul' := fun c f ↦ (Measure.ae_count_iff.mp (Lp.coeFn_smul c f)) () }
  have hinj : Function.Injective eval := fun f g hfg ↦
    Lp.ext (Measure.ae_count_iff.mpr fun ⟨⟩ ↦ hfg)
  have h21 : ((2 : ℕ) : Cardinal) ≤ 1 :=
    hle.trans ((LinearMap.rank_le_of_injective eval hinj).trans_eq (Module.rank_self 𝕜))
  norm_num at h21

private def finTwoMatrixMap
    (u : Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure (Fin 2))) :
    Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ lpCoord u j i

private lemma continuous_finTwoMatrixMap :
    Continuous (finTwoMatrixMap :
      Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure (Fin 2)) →
        Matrix (Fin 2) (Fin 2) ℝ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have heval : Continuous fun f : Lp ℝ 2 (Measure.count : Measure (Fin 2)) ↦ f i := by
    let φ : Lp ℝ 2 (Measure.count : Measure (Fin 2)) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ f i
        map_add' := fun f g ↦ (Measure.ae_count_iff.mp (Lp.coeFn_add f g)) i
        map_smul' := fun c f ↦ (Measure.ae_count_iff.mp (Lp.coeFn_smul c f)) i }
    exact (φ.mkContinuous 1 fun f ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← integral_norm_sq_coeFn (𝕜 := ℝ) f, MeasureTheory.integral_count]
      simpa [φ] using Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖f x‖)
        (Finset.mem_univ i)).continuous
  exact heval.comp (continuous_lpCoord j)

private lemma finTwoMatrixMap_transpose_mul_self
    (u : Lp (EuclideanSpace ℝ (Fin 2)) 2 (Measure.count : Measure (Fin 2))) :
    (finTwoMatrixMap u)ᵀ * finTwoMatrixMap u = lpGram u := by
  ext j k; rw [Matrix.mul_apply, lpGram_apply, L2.inner_def, MeasureTheory.integral_count]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [finTwoMatrixMap, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma countFinTwoFrame_diag_mem_parseval (a d : ℝ) (ha : a ^ 2 = 1) (hd : d ^ 2 = 1) :
    countFinTwoFrame a 0 0 d ∈
      continuousParsevalFrameSetLp ℝ (Measure.count : Measure (Fin 2)) 2 := by
  rw [mem_continuousParsevalFrameSetLp_iff,
    isMeasurableContinuousParsevalFrame_coeFn_iff_lpGram_eq_one,
    lpGram_countFinTwoFrame, ha, hd]
  ext j k; fin_cases j <;> fin_cases k <;> simp

private lemma not_isConnected_of_finTwoMatrixMap {S : Set (Lp (EuclideanSpace ℝ (Fin 2)) 2
    (Measure.count : Measure (Fin 2)))}
    (hS : S ⊆ continuousFrameSetLp ℝ (Measure.count : Measure (Fin 2)) 2)
    (hPos : countFinTwoFrame 1 0 0 1 ∈ S) (hNeg : countFinTwoFrame (-1) 0 0 1 ∈ S) :
    ¬ IsConnected S := by
  intro hconn
  have hdPos : 0 < (finTwoMatrixMap (countFinTwoFrame 1 0 0 1)).det := by
    rw [Matrix.det_fin_two]; simp [finTwoMatrixMap, lpCoord_countFinTwoFrame]
  have hdNeg : (finTwoMatrixMap (countFinTwoFrame (-1) 0 0 1)).det < 0 := by
    rw [Matrix.det_fin_two]; simp [finTwoMatrixMap, lpCoord_countFinTwoFrame]
  obtain ⟨w, hwS, hw0⟩ := (hconn.isPreconnected.image _
    continuous_finTwoMatrixMap.matrix_det.continuousOn).Icc_subset
    ⟨_, hNeg, rfl⟩ ⟨_, hPos, rfl⟩ ⟨hdNeg.le, hdPos.le⟩
  dsimp only at hw0
  have hdet : (lpGram w).det ≠ 0 := (isMeasurableContinuousFrame_coeFn_iff_det_ne_zero w).mp (hS
    hwS)
  rw [← finTwoMatrixMap_transpose_mul_self, Matrix.det_mul, Matrix.det_transpose, hw0,
    mul_zero] at hdet
  exact hdet rfl

/-- When `dim (L²) = 2 = n`, `continuousParsevalFrameSetLp ℝ Measure.count 2` is disconnected. -/
theorem not_isConnected_continuousParsevalFrameSetLp_finTwo_count :
    ¬ IsConnected (continuousParsevalFrameSetLp ℝ (Measure.count : Measure (Fin 2)) 2) :=
  not_isConnected_of_finTwoMatrixMap continuousParsevalFrameSetLp_subset_continuousFrameSetLp
    (countFinTwoFrame_diag_mem_parseval 1 1 (by norm_num) (by norm_num))
    (countFinTwoFrame_diag_mem_parseval (-1) 1 (by norm_num) (by norm_num))
/-- When `dim (L²) = 2 = n`, `continuousFrameSetLp ℝ Measure.count 2` is disconnected. -/
theorem not_isConnected_continuousFrameSetLp_finTwo_count :
    ¬ IsConnected (continuousFrameSetLp ℝ (Measure.count : Measure (Fin 2)) 2) :=
  not_isConnected_of_finTwoMatrixMap subset_rfl
    (continuousParsevalFrameSetLp_subset_continuousFrameSetLp
      (countFinTwoFrame_diag_mem_parseval 1 1 (by norm_num) (by norm_num)))
    (continuousParsevalFrameSetLp_subset_continuousFrameSetLp
      (countFinTwoFrame_diag_mem_parseval (-1) 1 (by norm_num) (by norm_num)))
end Witnesses

end InnerProductSpace
