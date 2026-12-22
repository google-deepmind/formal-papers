module

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Geometry.Riemannian.WeightedStiefel
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.Instances.Stiefel.Homogeneous
import TauCeti.Topology.Grassmannian.StiefelFibration.ForgetLast

/-!
# The Stiefel Manifold under the One-Parameter $\beta$-Riemannian Metric Family

Develops the topological, matrix-coordinate, and Riemannian geometry of the real Stiefel manifold
$\mathrm{St}(E, k) = \{v : \mathrm{Fin}\, k \to E \mid \mathrm{Orthonormal}\; \mathbb{R}\; v\}$
(`TauCeti.stiefel`) and its Euclidean matrix model $\mathrm{St}(\iota, p) = \{U \in
\mathbb{R}^{\iota \times p} \mid U^\top U = I_p\}$ equipped with the one-parameter family of
$\beta$-Riemannian metrics ($\beta > 0$): $$ g_\beta(\Delta_1, \Delta_2) =
\mathrm{tr}\!\left(\Delta_1^\top (I - (1 - \beta) U U^\top) \Delta_2\right) = \beta \langle U^\top
\Delta_1, U^\top \Delta_2 \rangle_F + \langle (I - U U^\top) \Delta_1, (I - U U^\top) \Delta_2
\rangle_F, $$ interpolating between the canonical homogeneous metric at $\beta = 1/2$ and the
induced ambient Euclidean (Frobenius) metric at $\beta = 1$ (Edelman, Arias, and Smith 1998; Absil,
Mahony, and Sepulchre 2008; Hüper, Markina, and Silva Leite 2021; Zimmermann and Hüper 2022;
Mataigne, Absil, and Miolane 2026).

## Main declarations

* `Stiefel.modelSpace`, `Stiefel.modelCorners`, `Stiefel.finrank_modelSpace`.
* `Stiefel.isPathConnected_stiefel`, `Stiefel.pathConnectedSpace_of_lt`,
  `Stiefel.preconnectedSpace_of_lt`, `Stiefel.preconnectedSpace_stiefel_euclidean`.
* `Stiefel.toMatrix`, `Stiefel.ofMatrix`, `Stiefel.ambientMatrixEquiv`,
  `Stiefel.contMDiff_toMatrix`, `Stiefel.injective_mfderiv_toMatrix`, `Stiefel.tangentToMatrix`,
  `Stiefel.transpose_toMatrix_mul_tangentToMatrix_add`, `Stiefel.mem_range_tangentToMatrix_iff`,
  `Stiefel.codRestrict_stiefel_of_matrix`, `Stiefel.tangentToMatrix_curveVelocity_ofMatrix`.
* `Stiefel.betaFrameBilin`, `Stiefel.betaFrameBilinearSection`, `Stiefel.betaFrameMetric`,
  `Stiefel.betaFrameMetric_inner`, `Stiefel.betaAmbientBilin`, `Stiefel.betaAmbientBilinDeriv`,
  `Stiefel.hasFDerivAt_betaAmbientBilin`, `Stiefel.betaAmbientBilin_self_eq`,
  `Stiefel.betaAmbientBilin_self_bounds`, `Stiefel.betaMetric`, `Stiefel.WithBetaMetric`,
  `Stiefel.toWithBeta`, `Stiefel.ofWithBeta`, `Stiefel.withBetaTangentToMatrix`,
  `Stiefel.inner_withBetaMetric`, `Stiefel.norm_sq_withBetaMetric`,
  `Stiefel.norm_withBetaMetric_one`.
* `Stiefel.betaPathELength`, `Stiefel.betaEDist`, `Stiefel.betaDist`, `Stiefel.betaCurveLength`,
  `Stiefel.betaPathELength_eq_ofReal_betaCurveLength`.

## References

* Simon Mataigne, P.-A. Absil, Nina Miolane, *Bounds on geodesic distances on the Stiefel
  manifold for a family of Riemannian metrics*, arXiv:2408.07072 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Bundle Function Manifold MeasureTheory Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

namespace Stiefel

/-- Scoped topology aligning `TopologicalSpace (Matrix m n α)` syntactically with the topology
underlying `Matrix.frobeniusSeminormedAddCommGroup` (which is definitionally the entrywise product
topology), analogous to `Matrix.linftyOpTopologicalSpace`. -/
scoped instance instMatrixFrobeniusTopologicalSpace (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  Matrix.frobeniusTopologicalSpace m n α

/-! ### 1. Model space and boundaryless corners for `TauCeti.stiefel` -/

section Model

/-- Canonical Euclidean model space $\mathbb{R}^{k \dim E - \binom{k+1}{2}}$ underlying the
smooth level-set manifold structure on `TauCeti.stiefel E k`. -/
abbrev modelSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) : Type :=
  Fin (k * Module.finrank ℝ E - (k + 1).choose 2) → ℝ

/-- Trivial boundaryless model with corners on `Stiefel.modelSpace E k`, definitionally matching
`TauCeti.stiefel.instChartedSpace` and `TauCeti.stiefel.instIsManifold`. -/
abbrev modelCorners (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) :
    ModelWithCorners ℝ (modelSpace E k) (modelSpace E k) :=
  𝓘(ℝ, modelSpace E k)

/-- Real dimension of `Stiefel.modelSpace E k`. -/
theorem finrank_modelSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) :
    Module.finrank ℝ (modelSpace E k) = k * Module.finrank ℝ E - (k + 1).choose 2 :=
  Module.finrank_fin_fun ℝ

end Model

/-! ### 2. Path-connectedness of `TauCeti.stiefel E k` when `k < finrank ℝ E` -/

section PathConnected

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When $k < \dim_{\mathbb{R}} E$, the Stiefel manifold `TauCeti.stiefel E k` is a
`PathConnectedSpace`. -/
theorem pathConnectedSpace_of_lt [FiniteDimensional ℝ E] {k : ℕ} (hk : k < Module.finrank ℝ E) :
    PathConnectedSpace (TauCeti.stiefel E k) := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let hE :
      TauCeti.stiefel E k ≃ₜ TauCeti.stiefel (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) k :=
    (Homeomorph.piCongrRight fun _ ↦ e.toHomeomorph).subtype fun v ↦ by
      simp [TauCeti.mem_stiefel_iff, orthonormal_iff_ite, e.inner_map_map]
  let h := hE.trans (TauCeti.stiefel.finiteOrthonormalFrameHomeomorph k (Module.finrank ℝ E))
  let _ := TauCeti.finiteOrthonormalFrame.pathConnectedSpace (𝕜 := ℝ) hk
  exact h.symm.surjective.pathConnectedSpace h.symm.continuous

/-- When $k < \dim_{\mathbb{R}} E$, the Stiefel set `TauCeti.stiefel E k` is path-connected in
`Fin k → E`. -/
theorem isPathConnected_stiefel [FiniteDimensional ℝ E] {k : ℕ} (hk : k < Module.finrank ℝ E) :
    IsPathConnected (TauCeti.stiefel E k) :=
  isPathConnected_iff_pathConnectedSpace.mpr (pathConnectedSpace_of_lt hk)

/-- When $k < \dim_{\mathbb{R}} E$, the Stiefel manifold `TauCeti.stiefel E k` is a
`PreconnectedSpace`. -/
theorem preconnectedSpace_of_lt [FiniteDimensional ℝ E] {k : ℕ} (hk : k < Module.finrank ℝ E) :
    PreconnectedSpace (TauCeti.stiefel E k) := by
  let _ := pathConnectedSpace_of_lt hk; infer_instance

/-- For $p < n$, the Euclidean Stiefel manifold `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p` is
path-connected. -/
theorem pathConnectedSpace_stiefel_euclidean {n p : ℕ} (hpn : p < n) :
    PathConnectedSpace (TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :=
  pathConnectedSpace_of_lt (by simpa [finrank_euclideanSpace_fin] using hpn)

/-- For $p < n$, the Euclidean Stiefel manifold `TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p` is
preconnected. -/
theorem preconnectedSpace_stiefel_euclidean {n p : ℕ} (hpn : p < n) :
    PreconnectedSpace (TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :=
  preconnectedSpace_of_lt (by simpa [finrank_euclideanSpace_fin] using hpn)

end PathConnected

/-! ### 3. Matrix representation, immersion into $\mathbb{R}^{\iota \times p}$, and tangent space -/

section MatrixModel

open scoped Matrix.Norms.Frobenius

/-- Column-matrix representation $U \in \mathbb{R}^{\iota \times p}$ of an orthonormal $p$-frame
in `EuclideanSpace ℝ ι`. -/
def toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : Matrix ι (Fin p) ℝ :=
  Matrix.of fun i j ↦ (U.val j).ofLp i

theorem toMatrix_def {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    toMatrix U = Matrix.of fun i j ↦ (U.val j).ofLp i := by rfl

@[simp, grind =]
theorem toMatrix_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) (i : ι) (j : Fin p) :
    toMatrix U i j = (U.val j).ofLp i := by rfl

/-- Orthonormal $p$-frame in `EuclideanSpace ℝ ι` constructed from a matrix
$M \in \mathbb{R}^{\iota \times p}$ satisfying $M^\top M = I_p$. -/
def ofMatrix {ι : Type*} [Fintype ι] {p : ℕ} (M : Matrix ι (Fin p) ℝ) (hM : Mᵀ * M = 1) :
    TauCeti.stiefel (EuclideanSpace ℝ ι) p :=
  ⟨fun j ↦ WithLp.toLp 2 fun i ↦ M i j, by
    rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite]
    intro j₁ j₂
    simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm] using
      congr_fun (congr_fun hM j₁) j₂⟩

theorem ofMatrix_def {ι : Type*} [Fintype ι] {p : ℕ} (M : Matrix ι (Fin p) ℝ) (hM : Mᵀ * M = 1) :
    (ofMatrix M hM : Fin p → EuclideanSpace ℝ ι) = fun j ↦ WithLp.toLp 2 fun i ↦ M i j := by rfl

@[simp]
theorem coe_ofMatrix_apply {ι : Type*} [Fintype ι] {p : ℕ} (M : Matrix ι (Fin p) ℝ)
    (hM : Mᵀ * M = 1) (j : Fin p) (i : ι) : ((ofMatrix M hM).val j).ofLp i = M i j := by rfl

@[simp]
theorem toMatrix_ofMatrix {ι : Type*} [Fintype ι] {p : ℕ} (M : Matrix ι (Fin p) ℝ)
    (hM : Mᵀ * M = 1) : toMatrix (ofMatrix M hM) = M := by ext i j; rfl

/-- Every Stiefel frame matrix satisfies $U^\top U = I_p$. -/
@[simp]
theorem transpose_toMatrix_mul_self {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : (toMatrix U)ᵀ * toMatrix U = 1 := by
  have hU := orthonormal_iff_ite.mp (TauCeti.mem_stiefel_iff.mp U.property)
  ext j₁ j₂
  simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm] using
    hU j₁ j₂

@[simp]
theorem ofMatrix_toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    ofMatrix (toMatrix U) (transpose_toMatrix_mul_self U) = U :=
  Subtype.ext <| funext fun _ ↦ (WithLp.ext_iff 2).mpr <| funext fun _ ↦ rfl

/-- `Stiefel.toMatrix` is injective. -/
theorem toMatrix_injective {ι : Type*} [Fintype ι] {p : ℕ} :
    Function.Injective (toMatrix (ι := ι) (p := p)) := fun U V h ↦ by
  rw [← ofMatrix_toMatrix U, ← ofMatrix_toMatrix V]; congr 1

@[simp]
theorem toMatrix_inj {ι : Type*} [Fintype ι] {p : ℕ}
    {U V : TauCeti.stiefel (EuclideanSpace ℝ ι) p} :
    toMatrix U = toMatrix V ↔ U = V := toMatrix_injective.eq_iff

/-- Every Stiefel frame matrix has orthonormal columns. -/
theorem isOrthonormalCols_toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : (toMatrix U).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (transpose_toMatrix_mul_self U)

/-- Every Stiefel frame matrix belongs to `Matrix.stiefelMatrixSet ι (Fin p)`. -/
theorem toMatrix_mem_stiefelMatrixSet {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    toMatrix U ∈ Matrix.stiefelMatrixSet ι (Fin p) := isOrthonormalCols_toMatrix U

/-- Entrywise squared Frobenius norm of a Stiefel frame matrix equals $p$. -/
theorem frobenius_norm_sq_toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    (∑ i : ι, ∑ j : Fin p, (toMatrix U i j) ^ 2) = p := by
  have hmem := Matrix.mem_unitColNormSet_iff.mp <|
    Matrix.stiefelMatrixSet_subset_unitColNormSet ι (Fin p) (toMatrix_mem_stiefelMatrixSet U)
  rw [Finset.sum_comm]
  simp only [hmem, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Squared Frobenius norm `‖toMatrix U‖ ^ 2` equals $p$. -/
@[simp]
theorem norm_sq_toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : ‖toMatrix U‖ ^ 2 = p := by
  simpa using Matrix.frobenius_norm_sq_of_mem_unitColNormSet
    (Matrix.stiefelMatrixSet_subset_unitColNormSet ι (Fin p) (toMatrix_mem_stiefelMatrixSet U))

/-- Frobenius norm `‖toMatrix U‖` equals $\sqrt{p}$. -/
theorem norm_toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : ‖toMatrix U‖ = √(p : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toMatrix]

/-- Continuous linear equivalence identifying ambient $p$-tuples `(Fin p → EuclideanSpace ℝ ι)`
with real matrices `Matrix ι (Fin p) ℝ` carrying the Frobenius norm. -/
def ambientMatrixEquiv (ι : Type*) [Fintype ι] (p : ℕ) :
    (Fin p → EuclideanSpace ℝ ι) ≃L[ℝ] Matrix ι (Fin p) ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ Matrix.of fun i j ↦ (v j).ofLp i
      invFun := fun M j ↦ WithLp.toLp 2 fun i ↦ M i j
      map_add' := fun _ _ ↦ Matrix.ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ Matrix.ext fun _ _ ↦ rfl
      left_inv := fun _ ↦ funext fun _ ↦ (WithLp.ext_iff 2).mpr rfl
      right_inv := fun _ ↦ Matrix.ext fun _ _ ↦ rfl }

@[simp]
theorem ambientMatrixEquiv_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (v : Fin p → EuclideanSpace ℝ ι) (i : ι) (j : Fin p) :
    ambientMatrixEquiv ι p v i j = (v j).ofLp i := by rfl

@[simp]
theorem ambientMatrixEquiv_symm_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (M : Matrix ι (Fin p) ℝ) (j : Fin p) :
    (ambientMatrixEquiv ι p).symm M j = WithLp.toLp 2 fun i ↦ M i j := by rfl

theorem toMatrix_eq_ambientMatrixEquiv_coe {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    toMatrix U = ambientMatrixEquiv ι p (U : Fin p → EuclideanSpace ℝ ι) := by rfl

/-- `Stiefel.toMatrix` is `C^r` for every smoothness order `r : ℕ∞ω` (including analytic `ω`). -/
theorem contMDiff_toMatrix {ι : Type*} [Fintype ι] {p : ℕ} {r : ℕ∞ω} :
    ContMDiff (modelCorners (EuclideanSpace ℝ ι) p) 𝓘(ℝ, Matrix ι (Fin p) ℝ) r
      (toMatrix (ι := ι) (p := p)) :=
  (ambientMatrixEquiv ι p).contDiff.contMDiff.comp
    (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ ι) p)

private lemma mvfderiv_toMatrix_eq {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) toMatrix U =
      (ambientMatrixEquiv ι p).toContinuousLinearMap.comp
        (mvfderiv (modelCorners (EuclideanSpace ℝ ι) p)
          ((↑) : TauCeti.stiefel (EuclideanSpace ℝ ι) p → Fin p → EuclideanSpace ℝ ι) U) := by
  ext v : 1
  have hd : MDifferentiableAt (modelCorners (EuclideanSpace ℝ ι) p)
      𝓘(ℝ, Fin p → EuclideanSpace ℝ ι)
      ((↑) : TauCeti.stiefel (EuclideanSpace ℝ ι) p → Fin p → EuclideanSpace ℝ ι) U :=
    (TauCeti.contMDiff_coe_stiefel (EuclideanSpace ℝ ι) p (r := 1)).mdifferentiableAt one_ne_zero
  have hc := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (ambientMatrixEquiv ι p).differentiableAt hd v
  rw [show toMatrix (ι := ι) (p := p) =
      ⇑(ambientMatrixEquiv ι p) ∘ ((↑) : TauCeti.stiefel (EuclideanSpace ℝ ι) p → _) from rfl,
    hc, (ambientMatrixEquiv ι p).fderiv]; rfl

/-- The manifold differential of `Stiefel.toMatrix` is injective at every point (`toMatrix` is a
smooth immersion). -/
theorem injective_mfderiv_toMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    Function.Injective
      (mfderiv (modelCorners (EuclideanSpace ℝ ι) p) 𝓘(ℝ, Matrix ι (Fin p) ℝ) toMatrix U) := by
  rw [← TauCeti.injective_mvfderiv_iff, mvfderiv_toMatrix_eq]
  exact (ambientMatrixEquiv ι p).injective.comp <|
    (TauCeti.injective_mvfderiv_iff).mpr (TauCeti.injective_mfderiv_coe_stiefel U)

/-- Ambient matrix representation
$\Delta = d(\mathrm{toMatrix})_U(v) \in \mathbb{R}^{\iota \times p}$
of a tangent vector $v \in T_U \mathrm{St}(\iota, p)$. -/
def tangentToMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) : Matrix ι (Fin p) ℝ :=
  mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) toMatrix U v

theorem tangentToMatrix_def {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    tangentToMatrix U v = mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) toMatrix U v := by rfl

/-- Linear-map bundling of `Stiefel.tangentToMatrix U`. -/
def tangentToMatrixCLM {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U →L[ℝ] Matrix ι (Fin p) ℝ :=
  mvfderiv (modelCorners (EuclideanSpace ℝ ι) p) toMatrix U

@[simp]
theorem tangentToMatrixCLM_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    tangentToMatrixCLM U v = tangentToMatrix U v := by rfl

@[simp]
theorem tangentToMatrix_zero {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : tangentToMatrix U 0 = 0 :=
  map_zero (tangentToMatrixCLM U)

@[simp]
theorem tangentToMatrix_add {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v w : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    tangentToMatrix U (v + w) = tangentToMatrix U v + tangentToMatrix U w :=
  map_add (tangentToMatrixCLM U) v w

@[simp]
theorem tangentToMatrix_smul {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) (c : ℝ)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    tangentToMatrix U (c • v) = c • tangentToMatrix U v :=
  map_smul (tangentToMatrixCLM U) c v

/-- `Stiefel.tangentToMatrix U` is injective on `TangentSpace (modelCorners ...) U`. -/
theorem tangentToMatrix_injective {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    Function.Injective (tangentToMatrix U) :=
  (TauCeti.injective_mvfderiv_iff).mpr (injective_mfderiv_toMatrix U)

@[simp]
theorem tangentToMatrix_eq_zero_iff {ι : Type*} [Fintype ι] {p : ℕ}
    {U : TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    {v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U} :
    tangentToMatrix U v = 0 ↔ v = 0 :=
  map_eq_zero_iff (tangentToMatrixCLM U) (tangentToMatrix_injective U)

private lemma gramSym2Deriv_ambientMatrixEquiv_symm_iff {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) (Δ : Matrix ι (Fin p) ℝ) :
    TauCeti.gramSym2Deriv (EuclideanSpace ℝ ι) p U.val ((ambientMatrixEquiv ι p).symm Δ) = 0 ↔
      (toMatrix U)ᵀ * Δ + Δᵀ * toMatrix U = 0 := by
  rw [funext_iff, Sym2.forall]
  refine ⟨fun h ↦ Matrix.ext fun j₁ j₂ ↦ ?_, fun h j₁ j₂ ↦ ?_⟩
  · have hij := h j₁ j₂
    rw [TauCeti.gramSym2Deriv_apply_mk, Pi.zero_apply] at hij
    simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, mul_comm] using hij
  · have hij := congr_fun (congr_fun h j₁) j₂
    rw [TauCeti.gramSym2Deriv_apply_mk, Pi.zero_apply]
    simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, mul_comm] using hij

/-- Every tangent matrix $\Delta = d(\mathrm{toMatrix})_U(v)$ satisfies the first-order Stiefel
tangent equation $U^\top \Delta + \Delta^\top U = 0$. -/
theorem transpose_toMatrix_mul_tangentToMatrix_add {ι : Type*} [Fintype ι] {p : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    (toMatrix U)ᵀ * tangentToMatrix U v + (tangentToMatrix U v)ᵀ * toMatrix U = 0 := by
  rw [← gramSym2Deriv_ambientMatrixEquiv_symm_iff, tangentToMatrix_def, mvfderiv_toMatrix_eq,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]
  exact TauCeti.gramSym2Deriv_mfderiv_coe_stiefel U v

/-- Characterization of the tangent space in matrix coordinates:
$\Delta \in \mathbb{R}^{\iota \times p}$ is in the range of `Stiefel.tangentToMatrix U` if and
only if $U^\top \Delta + \Delta^\top U = 0$. -/
theorem mem_range_tangentToMatrix_iff {ι : Type*} [Fintype ι] {p : ℕ}
    {U : TauCeti.stiefel (EuclideanSpace ℝ ι) p} {Δ : Matrix ι (Fin p) ℝ} :
    (∃ v, tangentToMatrix U v = Δ) ↔ (toMatrix U)ᵀ * Δ + Δᵀ * toMatrix U = 0 := by
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ transpose_toMatrix_mul_tangentToMatrix_add U v, fun hΔ ↦ ?_⟩
  have hker : (ambientMatrixEquiv ι p).symm Δ ∈
      LinearMap.ker (TauCeti.gramSym2Deriv (EuclideanSpace ℝ ι) p U.val).toLinearMap :=
    (gramSym2Deriv_ambientMatrixEquiv_symm_iff U Δ).mpr hΔ
  rw [← TauCeti.range_mfderiv_coe_stiefel U] at hker
  rcases hker with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [tangentToMatrix_def, mvfderiv_toMatrix_eq, ContinuousLinearMap.comp_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  change ambientMatrixEquiv ι p
    ((mfderiv (modelCorners (EuclideanSpace ℝ ι) p) 𝓘(ℝ, Fin p → EuclideanSpace ℝ ι)
      Subtype.val U).toLinearMap v) = Δ
  rw [hv, ContinuousLinearEquiv.apply_symm_apply]

/-- Smooth codomain restriction into `TauCeti.stiefel (EuclideanSpace ℝ ι) p` for matrix-valued
maps satisfying $g(x)^\top g(x) = I_p$. -/
theorem codRestrict_stiefel_of_matrix {E' H N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace N] [ChartedSpace H N]
    {r : ℕ∞ω} {ι : Type*} [Fintype ι] {p : ℕ} {g : N → Matrix ι (Fin p) ℝ}
    (hg : ContMDiff I 𝓘(ℝ, Matrix ι (Fin p) ℝ) r g) (hgk : ∀ x, (g x)ᵀ * g x = 1) :
    ContMDiff I (modelCorners (EuclideanSpace ℝ ι) p) r (fun x ↦ ofMatrix (g x) (hgk x)) :=
  ContMDiff.codRestrict_stiefel ((ambientMatrixEquiv ι p).symm.contDiff.contMDiff.comp hg)
    fun x ↦ (ofMatrix (g x) (hgk x)).property

/-- For a `C^1` curve $\gamma : \mathbb{R} \to \mathbb{R}^{\iota \times p}$ with
$\gamma(t)^\top \gamma(t) = I_p$, the velocity of the lifted Stiefel curve `t ↦ ofMatrix (γ t) _`
reads in matrix coordinates as `deriv γ t`. -/
theorem tangentToMatrix_curveVelocity_ofMatrix {ι : Type*} [Fintype ι] {p : ℕ}
    {γ : ℝ → Matrix ι (Fin p) ℝ} (hγ : ContDiff ℝ 1 γ) (horth : ∀ t, (γ t)ᵀ * γ t = 1)
    (t : ℝ) :
    tangentToMatrix (ofMatrix (γ t) (horth t))
      (TauCeti.Manifold.curveVelocity (modelCorners (EuclideanSpace ℝ ι) p)
        (fun s ↦ ofMatrix (γ s) (horth s)) t) = deriv γ t := by
  set c : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p := fun s ↦ ofMatrix (γ s) (horth s)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1 c :=
    codRestrict_stiefel_of_matrix hγ.contMDiff horth
  have hcomp : HasDerivAt (toMatrix ∘ c)
      (tangentToMatrix (c t)
        (TauCeti.Manifold.curveVelocity (modelCorners (EuclideanSpace ℝ ι) p) c t)) t :=
    TauCeti.Manifold.hasDerivAt_comp_curve
      ((contMDiff_toMatrix (ι := ι) (p := p) (r := 1)).mdifferentiableAt one_ne_zero)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hc.mdifferentiable one_ne_zero t))
  have heq : toMatrix ∘ c = γ := funext fun s ↦ toMatrix_ofMatrix (γ s) (horth s)
  rw [heq] at hcomp
  exact hcomp.unique (hγ.differentiable one_ne_zero t).hasDerivAt

end MatrixModel

/-! ### 4. The $\beta$-Riemannian metric family on Stiefel manifolds -/

section BetaMetric

open scoped Matrix.Norms.Frobenius

private local instance instStiefelCLMNormedAddCommGroup {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance instStiefelCLMNormedSpace {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedSpace

private def frobTraceBilin (ι : Type*) [Fintype ι] (p : ℕ) :
    Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Δ₁ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun Δ₂ ↦ (Δ₁ᵀ * Δ₂).trace
          map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
          map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul] }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [Matrix.transpose_smul, Matrix.smul_mul] }

private def outerQuadBilin (ι : Type*) [Fintype ι] (p : ℕ) :
    Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ]
      Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M₁ ↦ LinearMap.toContinuousLinearMap
        { toFun := fun M₂ ↦ LinearMap.toContinuousLinearMap
            { toFun := fun Δ₁ ↦ LinearMap.toContinuousLinearMap
                { toFun := fun Δ₂ ↦ (Δ₁ᵀ * (M₁ * M₂ᵀ) * Δ₂).trace
                  map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
                  map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul] }
              map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
                simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
              map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
                simp [Matrix.transpose_smul, Matrix.smul_mul] }
          map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
            simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
          map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
            simp [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul] }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦
        ContinuousLinearMap.ext fun _ ↦ by simp [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦
        ContinuousLinearMap.ext fun _ ↦ by simp [Matrix.smul_mul, Matrix.mul_smul] }

@[simp]
private lemma frobTraceBilin_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    frobTraceBilin ι p Δ₁ Δ₂ = (Δ₁ᵀ * Δ₂).trace := rfl

@[simp]
private lemma outerQuadBilin_apply {ι : Type*} [Fintype ι] {p : ℕ}
    (M₁ M₂ Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    outerQuadBilin ι p M₁ M₂ Δ₁ Δ₂ = (Δ₁ᵀ * (M₁ * M₂ᵀ) * Δ₂).trace := rfl

/-- Ambient symmetric bilinear form
$B_\beta(M)(\Delta_1, \Delta_2) = \mathrm{tr}(\Delta_1^\top (I - (1 - \beta) M M^\top) \Delta_2)$
generating the Stiefel $\beta$-metric family. -/
def betaAmbientBilin (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ)
    (M : Matrix ι (Fin p) ℝ) : Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] ℝ :=
  frobTraceBilin ι p - (1 - β) • outerQuadBilin ι p M M

@[simp, grind =]
theorem betaAmbientBilin_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (β : ℝ)
    (M Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilin ι p β M Δ₁ Δ₂ =
      (Δ₁ᵀ * (1 - (1 - β) • (M * Mᵀ)) * Δ₂).trace := by
  simp only [betaAmbientBilin, sub_apply, smul_apply, frobTraceBilin_apply,
    outerQuadBilin_apply, smul_eq_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

theorem betaAmbientBilin_def {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (β : ℝ)
    (M Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilin ι p β M Δ₁ Δ₂ =
      (Δ₁ᵀ * (1 - (1 - β) • (M * Mᵀ)) * Δ₂).trace :=
  betaAmbientBilin_apply β M Δ₁ Δ₂

/-- Fréchet derivative of `Stiefel.betaAmbientBilin` at $M \in \mathbb{R}^{\iota \times p}$,
sending $H$ to $(\Delta_1, \Delta_2) \mapsto -(1 - \beta)\,\mathrm{tr}(\Delta_1^\top (H M^\top +
M H^\top) \Delta_2)$. -/
def betaAmbientBilinDeriv (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ)
    (M : Matrix ι (Fin p) ℝ) :
    Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] Matrix ι (Fin p) ℝ →L[ℝ] ℝ :=
  -((1 - β) • ((outerQuadBilin ι p).flip M + outerQuadBilin ι p M))

@[simp]
theorem betaAmbientBilinDeriv_apply {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    (M H Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilinDeriv ι p β M H Δ₁ Δ₂ =
      -(1 - β) * (Δ₁ᵀ * (H * Mᵀ + M * Hᵀ) * Δ₂).trace := by
  change -((1 - β) * (outerQuadBilin ι p H M Δ₁ Δ₂ + outerQuadBilin ι p M H Δ₁ Δ₂)) = _
  simp only [outerQuadBilin_apply]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  ring

/-- `Stiefel.betaAmbientBilin` is `C^r` (including real-analytic `r = ω`) in the base matrix $M$. -/
theorem contDiff_betaAmbientBilin {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    {r : WithTop ℕ∞} : ContDiff ℝ r (betaAmbientBilin ι p β) :=
  contDiff_const.sub ((outerQuadBilin ι p).contDiff_apply_self.const_smul (1 - β))

/-- Exact Fréchet derivative of `Stiefel.betaAmbientBilin` at $M$. -/
theorem hasFDerivAt_betaAmbientBilin {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    (M : Matrix ι (Fin p) ℝ) :
    HasFDerivAt (betaAmbientBilin ι p β) (betaAmbientBilinDeriv ι p β M) M :=
  (((outerQuadBilin ι p).hasFDerivAt_apply_self M).const_smul (1 - β)).const_sub
    (frobTraceBilin ι p)

/-- Symmetry of `Stiefel.betaAmbientBilin`. -/
theorem betaAmbientBilin_symm {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    (M Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilin ι p β M Δ₁ Δ₂ = betaAmbientBilin ι p β M Δ₂ Δ₁ := by
  classical
  rw [betaAmbientBilin_apply, ← Matrix.trace_transpose, betaAmbientBilin_apply]
  congr 1
  simp [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.mul_assoc]

/-- Symmetry of `Stiefel.betaAmbientBilinDeriv` in its last two arguments. -/
theorem betaAmbientBilinDeriv_symm {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    (M H Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilinDeriv ι p β M H Δ₁ Δ₂ = betaAmbientBilinDeriv ι p β M H Δ₂ Δ₁ := by
  rw [betaAmbientBilinDeriv_apply, betaAmbientBilinDeriv_apply]
  congr 1
  rw [← Matrix.trace_transpose]
  congr 1
  simp [Matrix.transpose_mul, Matrix.transpose_add, add_comm, Matrix.mul_assoc]

/-- At $\beta = 1$, `Stiefel.betaAmbientBilin` reduces to the Frobenius inner product. -/
theorem betaAmbientBilin_one {ι : Type*} [Fintype ι] {p : ℕ}
    (M Δ₁ Δ₂ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilin ι p 1 M Δ₁ Δ₂ = ⟪Δ₁, Δ₂⟫_ℝ := by
  simp only [betaAmbientBilin, frobTraceBilin_apply, sub_self, zero_smul,
    sub_zero, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma frob_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) : ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Orthogonal vertical-horizontal splitting of the $\beta$-quadratic form at any Stiefel matrix
$U$ ($U^\top U = I_p$):
$B_\beta(U)(\Delta, \Delta) = \beta \|U^\top \Delta\|_F^2 + \|(I - U U^\top) \Delta\|_F^2$. -/
theorem betaAmbientBilin_self_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (β : ℝ)
    {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1) (Δ : Matrix ι (Fin p) ℝ) :
    betaAmbientBilin ι p β U Δ Δ = β * ‖Uᵀ * Δ‖ ^ 2 + ‖(1 - U * Uᵀ) * Δ‖ ^ 2 := by
  rw [betaAmbientBilin_apply, frob_norm_sq_eq_trace_transpose_mul,
    frob_norm_sq_eq_trace_transpose_mul]
  have hproj : ((1 - U * Uᵀ) * Δ)ᵀ * ((1 - U * Uᵀ) * Δ) = Δᵀ * (1 - U * Uᵀ) * Δ := by
    have hP : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
      calc (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * Uᵀ := by rw [hU, Matrix.mul_one]
    calc ((1 - U * Uᵀ) * Δ)ᵀ * ((1 - U * Uᵀ) * Δ)
        = Δᵀ * ((1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ)) * Δ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Δᵀ * (1 - U * Uᵀ) * Δ := by
            congr 2
            simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
              Matrix.transpose_transpose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
              Matrix.mul_one, hP]
            abel
  have hvert : (Uᵀ * Δ)ᵀ * (Uᵀ * Δ) = Δᵀ * (U * Uᵀ) * Δ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hproj, hvert, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.trace_add]
  congr 1
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Pythagorean Frobenius norm identity $\|U^\top \Delta\|_F^2 + \|(I - U U^\top)\Delta\|_F^2 =
\|\Delta\|_F^2$ when $U^\top U = I_p$. -/
theorem norm_sq_eq_vertical_add_horizontal {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1) (Δ : Matrix ι (Fin p) ℝ) :
    ‖Uᵀ * Δ‖ ^ 2 + ‖(1 - U * Uᵀ) * Δ‖ ^ 2 = ‖Δ‖ ^ 2 := by
  have h1 := betaAmbientBilin_self_eq 1 hU Δ
  rw [betaAmbientBilin_one, real_inner_self_eq_norm_sq, one_mul] at h1
  exact h1.symm

/-- Along any orthogonal factorization $(I - U U^\top) \Delta = Q B$ with $Q^\top Q = I_\kappa$,
$B_\beta(U)(\Delta, \Delta) = \beta \|U^\top \Delta\|_F^2 + \|B\|_F^2$. -/
theorem betaAmbientBilin_self_eq_of_orth_decomp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {p : ℕ} (β : ℝ) {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1)
    {Δ : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ} {B : Matrix κ (Fin p) ℝ}
    (hQ : Qᵀ * Q = 1) (hQB : (1 - U * Uᵀ) * Δ = Q * B) :
    betaAmbientBilin ι p β U Δ Δ = β * ‖Uᵀ * Δ‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [betaAmbientBilin_self_eq β hU Δ, hQB, frob_norm_sq_eq_trace_transpose_mul (Q * B),
    frob_norm_sq_eq_trace_transpose_mul B]
  congr 2
  calc (Q * B)ᵀ * (Q * B) = Bᵀ * (Qᵀ * Q) * B := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Bᵀ * B := by rw [hQ, Matrix.mul_one]

/-- Sharp two-sided comparison between the $\beta$-quadratic form and the ambient Frobenius norm:
$\min(1, \beta)\,\|\Delta\|_F^2 \le B_\beta(U)(\Delta, \Delta) \le
\max(1, \beta)\,\|\Delta\|_F^2$. -/
theorem betaAmbientBilin_self_bounds {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1) (Δ : Matrix ι (Fin p) ℝ) :
    min 1 β * ‖Δ‖ ^ 2 ≤ betaAmbientBilin ι p β U Δ Δ ∧
      betaAmbientBilin ι p β U Δ Δ ≤ max 1 β * ‖Δ‖ ^ 2 := by
  classical
  rw [betaAmbientBilin_self_eq β hU Δ, ← norm_sq_eq_vertical_add_horizontal hU Δ]
  have ha : 0 ≤ ‖Uᵀ * Δ‖ ^ 2 := sq_nonneg _
  have hb : 0 ≤ ‖(1 - U * Uᵀ) * Δ‖ ^ 2 := sq_nonneg _
  refine ⟨?_, ?_⟩
  · nlinarith [min_le_left 1 β, min_le_right 1 β]
  · nlinarith [le_max_left 1 β, le_max_right 1 β]

/-- Strict positivity of `Stiefel.betaAmbientBilin` at any Stiefel matrix when $\beta > 0$. -/
theorem betaAmbientBilin_self_pos {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    (hβ : 0 < β) {U : Matrix ι (Fin p) ℝ} (hU : Uᵀ * U = 1) {Δ : Matrix ι (Fin p) ℝ}
    (hΔ : Δ ≠ 0) : 0 < betaAmbientBilin ι p β U Δ Δ := by
  have hmin : 0 < min 1 β := lt_min zero_lt_one hβ
  have hnorm : 0 < ‖Δ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΔ)
  exact (mul_pos hmin hnorm).trans_le (betaAmbientBilin_self_bounds β hU Δ).1

private local instance instStiefelIsNormableSpaceTangentSpace {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (y : F) :
    IsNormableSpace ℝ (TangentSpace 𝓘(ℝ, F) y) :=
  instIsNormableSpaceTangentSpace 𝓘(ℝ, F) y

private def ambientTangentBilin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : F → F →L[ℝ] F →L[ℝ] ℝ) (y : F) :
    TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ :=
  (b y).bilinearComp (NormedSpace.fromTangentSpace y).toContinuousLinearMap
    (NormedSpace.fromTangentSpace y).toContinuousLinearMap

private lemma contMDiffAt_ambient_bilinear_section {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ∞ω} {b : F → F →L[ℝ] F →L[ℝ] ℝ} (hb : ContDiff ℝ n b) (y₀ : F) :
    ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun y : F ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : F ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ)
        y (ambientTangentBilin b y)) y₀ := by
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have htriv : (fun y : F ↦ (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
      (fun z : F ↦ TangentSpace 𝓘(ℝ, F) z →L[ℝ] TangentSpace 𝓘(ℝ, F) z →L[ℝ] ℝ) y₀
      ⟨y, ambientTangentBilin b y⟩).2) = b := by
    ext y v w
    rw [Bundle.trivializationAt_bilinearForm_apply (I := 𝓘(ℝ, F))
      (show y ∈ (chartAt F y₀).source by simp)]
    simp [ambientTangentBilin]
    rfl
  rw [htriv]
  exact hb.contMDiff.contMDiffAt

section FrameBetaMetric

private def realInnerBilin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ where
  toFun v := innerSL ℝ (E := E) v
  map_add' _ _ := by ext z; simp
  map_smul' _ _ := by ext z; simp
  cont := (innerSL ℝ (E := E)).continuous

@[simp]
private lemma realInnerBilin_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) : realInnerBilin E v w = inner ℝ v w := rfl

private def stiefelProjCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (j : Fin k) : (Fin k → E) →L[ℝ] E :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ E) j

private def stiefelFrobBilin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ) :
    (Fin k → E) →L[ℝ] (Fin k → E) →L[ℝ] ℝ :=
  ∑ j : Fin k, (realInnerBilin E).bilinearComp (stiefelProjCLM E k j) (stiefelProjCLM E k j)

private def stiefelPairLin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (i j : Fin k) : (Fin k → E) →L[ℝ] ((Fin k → E) →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ (Fin k → E) E ℝ).flip (stiefelProjCLM E k j)).comp
    ((realInnerBilin E).comp (stiefelProjCLM E k i))

/-- Ambient symmetric $\beta$-bilinear form on `Fin k → E` for any real inner product space `E`:
$B_\beta^{\mathrm{frame}}(x)(u, w) = \sum_j \langle u_j, w_j \rangle -
(1 - \beta)\sum_{i,j} \langle x_i, u_j \rangle \langle x_i, w_j \rangle$. -/
def betaFrameBilin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ)
    (β : ℝ) (x : Fin k → E) : (Fin k → E) →L[ℝ] (Fin k → E) →L[ℝ] ℝ :=
  stiefelFrobBilin E k - (1 - β) • ∑ i : Fin k, ∑ j : Fin k,
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (stiefelPairLin E i j x) (stiefelPairLin E i j x)

@[simp]
theorem betaFrameBilin_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (β : ℝ) (x u w : Fin k → E) :
    betaFrameBilin E k β x u w = (∑ j : Fin k, inner ℝ (u j) (w j)) -
      (1 - β) * ∑ i : Fin k, ∑ j : Fin k, inner ℝ (x i) (u j) * inner ℝ (x i) (w j) := by
  simp only [betaFrameBilin, stiefelFrobBilin, stiefelPairLin, stiefelProjCLM, sub_apply,
    smul_apply, sum_apply, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, realInnerBilin_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, Finset.mul_sum]

theorem betaFrameBilin_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (β : ℝ) (x u w : Fin k → E) :
    betaFrameBilin E k β x u w = betaFrameBilin E k β x w u := by
  simp only [betaFrameBilin_apply]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem betaFrameBilin_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (x u w : Fin k → E) :
    betaFrameBilin E k 1 x u w = ∑ j : Fin k, inner ℝ (u j) (w j) := by simp

theorem contDiff_betaFrameBilin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (β : ℝ) {r : WithTop ℕ∞} : ContDiff ℝ r (betaFrameBilin E k β) := by
  refine contDiff_const.sub ((contDiff_const (c := (1 - β))).smul (ContDiff.sum fun i _ ↦
    ContDiff.sum fun j _ ↦ ?_))
  rw [← contDiffOn_univ]
  exact ContDiffOn.clm_bilinearComp contDiffOn_const
    (stiefelPairLin E i j).contDiff.contDiffOn (stiefelPairLin E i j).contDiff.contDiffOn

private lemma sum_inner_sq_le_norm_sq_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {x : Fin k → E} (hx : Orthonormal ℝ x) (v : E) :
    ∑ i : Fin k, inner ℝ (x i) v ^ 2 ≤ ‖v‖ ^ 2 := by
  have h0 : 0 ≤ ‖v - ∑ i : Fin k, inner ℝ (x i) v • x i‖ ^ 2 := sq_nonneg _
  have hsum : inner ℝ v (∑ i : Fin k, inner ℝ (x i) v • x i) =
      ∑ i : Fin k, inner ℝ (x i) v ^ 2 := by
    simp only [inner_sum, real_inner_smul_right, real_inner_comm v]
    exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  have hnorm : ‖∑ i : Fin k, inner ℝ (x i) v • x i‖ ^ 2 = ∑ i : Fin k, inner ℝ (x i) v ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, inner_sum]
    simp [real_inner_smul_right, orthonormal_iff_ite.1 hx i, sq]
  rw [norm_sub_sq_real, hsum, hnorm] at h0; linarith

private lemma norm_sq_le_sum_norm_sq_pi {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (u : Fin k → E) : ‖u‖ ^ 2 ≤ ∑ j : Fin k, ‖u j‖ ^ 2 := by
  have hsqrt : ‖u‖ ≤ √(∑ j : Fin k, ‖u j‖ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    fun j ↦ Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖u i‖) (Finset.mem_univ j))
  calc ‖u‖ ^ 2 ≤ (√(∑ j : Fin k, ‖u j‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsqrt 2
    _ = ∑ j : Fin k, ‖u j‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Sharp two-sided bounds on `Stiefel.betaFrameBilin` at any orthonormal frame
`x ∈ TauCeti.stiefel E k`. -/
theorem betaFrameBilin_self_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (β : ℝ) {x : Fin k → E} (hx : x ∈ TauCeti.stiefel E k) (u : Fin k → E) :
    min 1 β * (∑ j : Fin k, ‖u j‖ ^ 2) ≤ betaFrameBilin E k β x u u ∧
      betaFrameBilin E k β x u u ≤ max 1 β * (∑ j : Fin k, ‖u j‖ ^ 2) := by
  have hle : ∑ i : Fin k, ∑ j : Fin k, inner ℝ (x i) (u j) * inner ℝ (x i) (u j) ≤
      ∑ j : Fin k, ‖u j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [sq] using
      sum_inner_sq_le_norm_sq_of_orthonormal (TauCeti.mem_stiefel_iff.1 hx) (u j)
  have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, inner ℝ (x i) (u j) * inner ℝ (x i) (u j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hnorm : ∑ j : Fin k, inner ℝ (u j) (u j) = ∑ j : Fin k, ‖u j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ real_inner_self_eq_norm_sq (u j)
  rw [betaFrameBilin_apply, hnorm]
  set S := ∑ j : Fin k, ‖u j‖ ^ 2
  set V := ∑ i : Fin k, ∑ j : Fin k, inner ℝ (x i) (u j) * inner ℝ (x i) (u j)
  rw [show S - (1 - β) * V = (S - V) + β * V by ring]
  exact ⟨by nlinarith [min_le_left 1 β, min_le_right 1 β, sub_nonneg.mpr hle],
    by nlinarith [le_max_left 1 β, le_max_right 1 β, sub_nonneg.mpr hle]⟩

/-- Strict positivity of `Stiefel.betaFrameBilin` at any orthonormal frame when $\beta > 0$. -/
theorem betaFrameBilin_self_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {β : ℝ} (hβ : 0 < β) {x : Fin k → E} (hx : x ∈ TauCeti.stiefel E k)
    {u : Fin k → E} (hu : u ≠ 0) : 0 < betaFrameBilin E k β x u u := by
  have hmin : 0 < min 1 β := lt_min zero_lt_one hβ
  exact (mul_pos hmin (sq_pos_of_pos (norm_pos_iff.mpr hu))).trans_le
    ((mul_le_mul_of_nonneg_left (norm_sq_le_sum_norm_sq_pi u) hmin.le).trans
      (betaFrameBilin_self_bounds β hx u).1)

/-- Smooth bilinear section on `TauCeti.stiefel E k` obtained by pulling back
`Stiefel.betaFrameBilin` along the subtype inclusion `(↑) : TauCeti.stiefel E k → Fin k → E`. -/
def betaFrameBilinearSection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) (β : ℝ) :
    TauCeti.Manifold.BilinearSection (modelCorners E k) (modelSpace E k)
      (fun U : TauCeti.stiefel E k ↦ TangentSpace (modelCorners E k) U) ℝ (∞ : ℕ∞ω) where
  toFun U :=
    (ContinuousLinearMap.precomp ℝ
      (mfderiv (modelCorners E k) 𝓘(ℝ, Fin k → E) ((↑) : TauCeti.stiefel E k → Fin k → E) U)).comp
      ((ambientTangentBilin (betaFrameBilin E k β) U.val).comp
        (mfderiv (modelCorners E k) 𝓘(ℝ, Fin k → E) ((↑) : TauCeti.stiefel E k → Fin k → E) U))
  contMDiff_toFun U₀ := Bundle.contMDiffAt_bilinearForm_pullback
    (contMDiffAt_ambient_bilinear_section (contDiff_betaFrameBilin β) U₀.val)
    ((TauCeti.contMDiff_coe_stiefel E k).contMDiffAt)

@[simp]
theorem betaFrameBilinearSection_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (β : ℝ) (U : TauCeti.stiefel E k)
    (v w : TangentSpace (modelCorners E k) U) :
    betaFrameBilinearSection E k β U v w =
      betaFrameBilin E k β U.val
        (mvfderiv (modelCorners E k) ((↑) : TauCeti.stiefel E k → Fin k → E) U v)
        (mvfderiv (modelCorners E k) ((↑) : TauCeti.stiefel E k → Fin k → E) U w) := by rfl

/-- Smooth one-parameter $\beta$-Riemannian metric (`ContMDiffRiemannianMetric ... ∞`) on
`TauCeti.stiefel E k` for any finite-dimensional real inner product space `E` and $\beta > 0$. -/
def betaFrameMetric (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) (β : ℝ) (hβ : 0 < β) :
    ContMDiffRiemannianMetric (modelCorners E k) ∞ (modelSpace E k)
      (fun U : TauCeti.stiefel E k ↦ TangentSpace (modelCorners E k) U) :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection (betaFrameBilinearSection E k β) <| by
    rw [TauCeti.Manifold.mem_positiveDefiniteBilinearSections]
    refine ⟨?_, fun U v hv ↦ ?_⟩
    · rw [TauCeti.Manifold.mem_symmetricBilinearSections]
      intro U v w
      rw [betaFrameBilinearSection_apply, betaFrameBilinearSection_apply, betaFrameBilin_symm]
    · rw [betaFrameBilinearSection_apply]
      exact betaFrameBilin_self_pos hβ U.property
        ((map_ne_zero_iff _ (TauCeti.injective_mfderiv_coe_stiefel U)).2 hv)

@[simp]
theorem betaFrameMetric_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} {β : ℝ} (hβ : 0 < β) (U : TauCeti.stiefel E k)
    (v w : TangentSpace (modelCorners E k) U) :
    (betaFrameMetric E k β hβ).inner U v w =
      betaFrameBilin E k β U.val
        (mvfderiv (modelCorners E k) ((↑) : TauCeti.stiefel E k → Fin k → E) U v)
        (mvfderiv (modelCorners E k) ((↑) : TauCeti.stiefel E k → Fin k → E) U w) := by
  rw [betaFrameMetric, Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner,
    betaFrameBilinearSection_apply]

/-- On `EuclideanSpace ℝ ι`, `Stiefel.betaFrameBilin` coincides with `Stiefel.betaAmbientBilin`
under `Stiefel.ambientMatrixEquiv`. -/
theorem betaFrameBilin_euclidean_eq_betaAmbientBilin {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    (x u w : Fin p → EuclideanSpace ℝ ι) :
    betaFrameBilin (EuclideanSpace ℝ ι) p β x u w =
      betaAmbientBilin ι p β (ambientMatrixEquiv ι p x)
        (ambientMatrixEquiv ι p u) (ambientMatrixEquiv ι p w) := by
  classical
  rw [betaFrameBilin_apply, betaAmbientBilin_apply]
  have h1 : ((ambientMatrixEquiv ι p u)ᵀ * (ambientMatrixEquiv ι p w)).trace =
      ∑ j : Fin p, inner ℝ (u j) (w j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      ambientMatrixEquiv_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 :
      ((ambientMatrixEquiv ι p u)ᵀ * (ambientMatrixEquiv ι p x * (ambientMatrixEquiv ι p x)ᵀ) *
        ambientMatrixEquiv ι p w).trace =
      ∑ i : Fin p, ∑ j : Fin p, inner ℝ (x i) (u j) * inner ℝ (x i) (w j) := by
    rw [show (ambientMatrixEquiv ι p u)ᵀ *
        (ambientMatrixEquiv ι p x * (ambientMatrixEquiv ι p x)ᵀ) * ambientMatrixEquiv ι p w =
        ((ambientMatrixEquiv ι p u)ᵀ * ambientMatrixEquiv ι p x) *
          ((ambientMatrixEquiv ι p x)ᵀ * ambientMatrixEquiv ι p w) by simp [Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      ambientMatrixEquiv_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, h1, h2]

end FrameBetaMetric

/-- Smooth bilinear section on `TauCeti.stiefel (EuclideanSpace ℝ ι) p` obtained by pulling back
`Stiefel.betaAmbientBilin` along `Stiefel.toMatrix`. -/
def betaBilinearSection (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) :
    TauCeti.Manifold.BilinearSection (modelCorners (EuclideanSpace ℝ ι) p)
      (modelSpace (EuclideanSpace ℝ ι) p)
      (fun U : TauCeti.stiefel (EuclideanSpace ℝ ι) p ↦
        TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) ℝ (∞ : ℕ∞ω) where
  toFun U :=
    (ContinuousLinearMap.precomp ℝ
      (mfderiv (modelCorners (EuclideanSpace ℝ ι) p) 𝓘(ℝ, Matrix ι (Fin p) ℝ) toMatrix U)).comp
      ((ambientTangentBilin (betaAmbientBilin ι p β) (toMatrix U)).comp
        (mfderiv (modelCorners (EuclideanSpace ℝ ι) p) 𝓘(ℝ, Matrix ι (Fin p) ℝ) toMatrix U))
  contMDiff_toFun U₀ := Bundle.contMDiffAt_bilinearForm_pullback
    (contMDiffAt_ambient_bilinear_section (contDiff_betaAmbientBilin β (r := (∞ : WithTop ℕ∞)))
      (toMatrix U₀))
    (contMDiff_toMatrix (ι := ι) (p := p) (r := (∞ : ℕ∞ω) + 1) U₀)

@[simp]
theorem betaBilinearSection_apply {ι : Type*} [Fintype ι] {p : ℕ} (β : ℝ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v w : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    betaBilinearSection ι p β U v w =
      betaAmbientBilin ι p β (toMatrix U) (tangentToMatrix U v) (tangentToMatrix U w) := by rfl

/-- Smooth one-parameter $\beta$-Riemannian metric (`ContMDiffRiemannianMetric ... ∞`) on the
Euclidean Stiefel manifold `TauCeti.stiefel (EuclideanSpace ℝ ι) p` for $\beta > 0$. -/
def betaMetric (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β) :
    ContMDiffRiemannianMetric (modelCorners (EuclideanSpace ℝ ι) p) ∞
      (modelSpace (EuclideanSpace ℝ ι) p)
      (fun U : TauCeti.stiefel (EuclideanSpace ℝ ι) p ↦
        TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :=
  betaFrameMetric (EuclideanSpace ℝ ι) p β hβ

theorem betaMetric_eq_betaFrameMetric (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β) :
    betaMetric ι p β hβ = betaFrameMetric (EuclideanSpace ℝ ι) p β hβ := by rfl

@[simp]
theorem betaMetric_inner {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p)
    (v w : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) U) :
    (betaMetric ι p β hβ).inner U v w =
      betaAmbientBilin ι p β (toMatrix U) (tangentToMatrix U v) (tangentToMatrix U w) := by
  rw [betaMetric, betaFrameMetric_inner, betaFrameBilin_euclidean_eq_betaAmbientBilin,
    toMatrix_eq_ambientMatrixEquiv_coe]
  simp only [tangentToMatrix_def, mvfderiv_toMatrix_eq, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

/-- The Stiefel manifold equipped with the chosen $\beta$-Riemannian metric via
`TauCeti.WithMetric`. -/
abbrev WithBetaMetric (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β) : Type _ :=
  TauCeti.WithMetric (betaMetric ι p β hβ)

/-- Wrap a Stiefel frame $U$ as a point of `Stiefel.WithBetaMetric ι p β hβ`. -/
def toWithBeta {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : WithBetaMetric ι p β hβ :=
  TauCeti.WithMetric.toWithMetric (betaMetric ι p β hβ) U

/-- Underlying Stiefel frame of a point in `Stiefel.WithBetaMetric ι p β hβ`. -/
def ofWithBeta {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} {hβ : 0 < β}
    (x : WithBetaMetric ι p β hβ) : TauCeti.stiefel (EuclideanSpace ℝ ι) p := x.ofWithMetric

theorem toWithBeta_def {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    toWithBeta hβ U = TauCeti.WithMetric.toWithMetric (betaMetric ι p β hβ) U := by rfl

theorem ofWithBeta_def {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} {hβ : 0 < β}
    (x : WithBetaMetric ι p β hβ) : ofWithBeta x = x.ofWithMetric := by rfl

@[simp]
theorem ofWithBeta_toWithBeta {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    (hβ : 0 < β) (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    ofWithBeta (toWithBeta hβ U) = U := by rfl

@[simp]
theorem ofWithMetric_toWithBeta {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    (hβ : 0 < β) (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    (toWithBeta hβ U).ofWithMetric = U := by rfl

@[simp]
theorem toWithBeta_ofWithBeta {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    {hβ : 0 < β} (x : WithBetaMetric ι p β hβ) : toWithBeta hβ (ofWithBeta x) = x := by rfl

@[simp]
theorem toWithBeta_ofWithMetric {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    {hβ : 0 < β} (x : WithBetaMetric ι p β hβ) : toWithBeta hβ x.ofWithMetric = x := by rfl

@[simp]
theorem toWithBeta_inj {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} {hβ : 0 < β}
    {U V : TauCeti.stiefel (EuclideanSpace ℝ ι) p} :
    toWithBeta hβ U = toWithBeta hβ V ↔ U = V :=
  TauCeti.WithMetric.toWithMetric_inj (betaMetric ι p β hβ)

@[simp]
theorem ofWithBeta_inj {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} {hβ : 0 < β}
    {x y : WithBetaMetric ι p β hβ} : ofWithBeta x = ofWithBeta y ↔ x = y :=
  TauCeti.WithMetric.ofWithMetric_inj

instance instT3SpaceWithBetaMetric (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ)
    (hβ : 0 < β) : T3Space (WithBetaMetric ι p β hβ) :=
  (TauCeti.WithMetric.homeomorph (betaMetric ι p β hβ)).isEmbedding.t3Space

/-- When $p < |\iota|$, `Stiefel.WithBetaMetric ι p β hβ` is path-connected. -/
theorem pathConnectedSpace_withBetaMetric {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : p < Fintype.card ι) (β : ℝ) (hβ : 0 < β) :
    PathConnectedSpace (WithBetaMetric ι p β hβ) := by
  let _ : PathConnectedSpace (TauCeti.stiefel (EuclideanSpace ℝ ι) p) :=
    pathConnectedSpace_of_lt (by simpa [finrank_euclideanSpace] using hp)
  exact (TauCeti.WithMetric.homeomorph (betaMetric ι p β hβ)).symm.surjective.pathConnectedSpace
    (TauCeti.WithMetric.homeomorph (betaMetric ι p β hβ)).symm.continuous

/-- When $p < |\iota|$, `Stiefel.WithBetaMetric ι p β hβ` is preconnected. -/
theorem preconnectedSpace_withBetaMetric {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : p < Fintype.card ι) (β : ℝ) (hβ : 0 < β) :
    PreconnectedSpace (WithBetaMetric ι p β hβ) := by
  let _ := pathConnectedSpace_withBetaMetric hp β hβ
  infer_instance

/-- Ambient tangent matrix associated to a tangent vector $v$ at `x : WithBetaMetric ι p β hβ`. -/
def withBetaTangentToMatrix {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} {hβ : 0 < β}
    (x : WithBetaMetric ι p β hβ)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x) : Matrix ι (Fin p) ℝ :=
  tangentToMatrix x.ofWithMetric
    (mfderiv (modelCorners (EuclideanSpace ℝ ι) p) (modelCorners (EuclideanSpace ℝ ι) p)
      TauCeti.WithMetric.ofWithMetric x v)

theorem withBetaTangentToMatrix_def {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    {hβ : 0 < β} (x : WithBetaMetric ι p β hβ)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x) :
    withBetaTangentToMatrix x v = tangentToMatrix x.ofWithMetric
      (mfderiv (modelCorners (EuclideanSpace ℝ ι) p) (modelCorners (EuclideanSpace ℝ ι) p)
        TauCeti.WithMetric.ofWithMetric x v) := by rfl

theorem withBetaTangentToMatrix_eq_mvfderiv {ι : Type*} [Fintype ι] {p : ℕ}
    {β : ℝ} {hβ : 0 < β} (x : WithBetaMetric ι p β hβ)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x) :
    withBetaTangentToMatrix x v = mvfderiv (modelCorners (EuclideanSpace ℝ ι) p)
      (toMatrix ∘ TauCeti.WithMetric.ofWithMetric) x v := by
  rw [withBetaTangentToMatrix_def, tangentToMatrix_def,
    TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]

/-- `Stiefel.withBetaTangentToMatrix x` is injective on tangent vectors at `x`. -/
theorem withBetaTangentToMatrix_injective {ι : Type*} [Fintype ι] {p : ℕ}
    {β : ℝ} {hβ : 0 < β} (x : WithBetaMetric ι p β hβ) :
    Function.Injective (withBetaTangentToMatrix x) :=
  (tangentToMatrix_injective x.ofWithMetric).comp <| by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric]; exact Function.injective_id

/-- Characterization of the image of `Stiefel.withBetaTangentToMatrix x`. -/
theorem mem_range_withBetaTangentToMatrix_iff {ι : Type*} [Fintype ι] {p : ℕ}
    {β : ℝ} {hβ : 0 < β} {x : WithBetaMetric ι p β hβ} {Δ : Matrix ι (Fin p) ℝ} :
    (∃ v, withBetaTangentToMatrix x v = Δ) ↔
      (toMatrix x.ofWithMetric)ᵀ * Δ + Δᵀ * toMatrix x.ofWithMetric = 0 := by
  rw [← mem_range_tangentToMatrix_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨_, hv⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  refine ⟨mfderiv (modelCorners (EuclideanSpace ℝ ι) p) (modelCorners (EuclideanSpace ℝ ι) p)
      (TauCeti.WithMetric.toWithMetric (betaMetric ι p β hβ)) x.ofWithMetric u, ?_⟩
  rw [withBetaTangentToMatrix_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_toWithMetric_apply, hu]

/-- Inner product on `Stiefel.WithBetaMetric ι p β hβ` read in ambient matrix coordinates. -/
theorem inner_withBetaMetric {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    {hβ : 0 < β} (x : WithBetaMetric ι p β hβ)
    (v w : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x) :
    inner ℝ v w = betaAmbientBilin ι p β (toMatrix x.ofWithMetric)
      (withBetaTangentToMatrix x v) (withBetaTangentToMatrix x w) := by
  rw [TauCeti.WithMetric.inner_def, betaMetric_inner, withBetaTangentToMatrix_def,
    withBetaTangentToMatrix_def]

/-- Squared norm on `Stiefel.WithBetaMetric ι p β hβ` decomposed into vertical and horizontal
Frobenius components. -/
theorem norm_sq_withBetaMetric {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} {β : ℝ}
    {hβ : 0 < β} (x : WithBetaMetric ι p β hβ)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x) :
    ‖v‖ ^ 2 = β * ‖(toMatrix x.ofWithMetric)ᵀ * withBetaTangentToMatrix x v‖ ^ 2 +
      ‖(1 - toMatrix x.ofWithMetric * (toMatrix x.ofWithMetric)ᵀ) *
        withBetaTangentToMatrix x v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_withBetaMetric,
    betaAmbientBilin_self_eq β (transpose_toMatrix_mul_self x.ofWithMetric)]

/-- At $\beta = 1$, the Riemannian tangent norm on `Stiefel.WithBetaMetric ι p 1 zero_lt_one`
equals the ambient Frobenius norm of `withBetaTangentToMatrix x v`. -/
@[simp]
theorem norm_withBetaMetric_one {ι : Type*} [Fintype ι] {p : ℕ}
    (x : WithBetaMetric ι p 1 zero_lt_one)
    (v : TangentSpace (modelCorners (EuclideanSpace ℝ ι) p) x) :
    ‖v‖ = ‖withBetaTangentToMatrix x v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_withBetaMetric, betaAmbientBilin_one,
    real_inner_self_eq_norm_sq]

end BetaMetric

/-! ### 5. $\beta$-Riemannian path length, extended distance, and real distance -/

section BetaDistance

open scoped Matrix.Norms.Frobenius

/-- Extended Riemannian arc length of a curve $\gamma : \mathbb{R} \to \mathrm{St}(\iota, p)$
on $[a, b]$ under the $\beta$-metric. -/
def betaPathELength (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β)
    (γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p) (a b : ℝ) : ℝ≥0∞ :=
  Manifold.pathELength (modelCorners (EuclideanSpace ℝ ι) p) (fun t ↦ toWithBeta hβ (γ t)) a b

theorem betaPathELength_def (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β)
    (γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p) (a b : ℝ) :
    betaPathELength ι p β hβ γ a b =
      Manifold.pathELength (modelCorners (EuclideanSpace ℝ ι) p)
        (fun t ↦ toWithBeta hβ (γ t)) a b := by rfl

/-- Extended Riemannian geodesic distance $d_\beta^{\mathrm{ext}}(U, \tilde{U}) \in [0, \infty]$
on $\mathrm{St}(\iota, p)$. -/
def betaEDist (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : ℝ≥0∞ :=
  Manifold.riemannianEDist (modelCorners (EuclideanSpace ℝ ι) p) (toWithBeta hβ U) (toWithBeta hβ Ũ)

theorem betaEDist_def (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    betaEDist ι p β hβ U Ũ =
      Manifold.riemannianEDist (modelCorners (EuclideanSpace ℝ ι) p)
        (toWithBeta hβ U) (toWithBeta hβ Ũ) := by rfl

/-- Real-valued $\beta$-Riemannian geodesic distance $d_\beta(U, \tilde{U}) \in \mathbb{R}$ on
$\mathrm{St}(\iota, p)$ (`(betaEDist ...).toReal`). -/
def betaDist (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : ℝ :=
  (betaEDist ι p β hβ U Ũ).toReal

theorem betaDist_def (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    betaDist ι p β hβ U Ũ = (betaEDist ι p β hβ U Ũ).toReal := by rfl

/-- Ambient interval-integral arc-length functional
$\int_0^1 \sqrt{B_\beta(\gamma(t))(\gamma'(t), \gamma'(t))}\,dt$ for matrix curves on $[0, 1]$. -/
def betaCurveLength (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (γ : ℝ → Matrix ι (Fin p) ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, √(betaAmbientBilin ι p β (γ t) (deriv γ t) (deriv γ t))

theorem betaCurveLength_def (ι : Type*) [Fintype ι] (p : ℕ) (β : ℝ) (γ : ℝ → Matrix ι (Fin p) ℝ) :
    betaCurveLength ι p β γ =
      ∫ t in (0 : ℝ)..1, √(betaAmbientBilin ι p β (γ t) (deriv γ t) (deriv γ t)) := by rfl

@[simp]
theorem betaEDist_self {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : betaEDist ι p β hβ U U = 0 := by
  rw [betaEDist_def]; exact Manifold.riemannianEDist_self

theorem betaEDist_comm {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    betaEDist ι p β hβ U Ũ = betaEDist ι p β hβ Ũ U := by
  rw [betaEDist_def, betaEDist_def]; exact Manifold.riemannianEDist_comm

theorem betaEDist_triangle {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U V W : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    betaEDist ι p β hβ U W ≤ betaEDist ι p β hβ U V + betaEDist ι p β hβ V W := by
  rw [betaEDist_def, betaEDist_def, betaEDist_def]; exact Manifold.riemannianEDist_triangle

@[simp]
theorem betaDist_self {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : betaDist ι p β hβ U U = 0 := by
  simp [betaDist_def]

theorem betaDist_comm {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) :
    betaDist ι p β hβ U Ũ = betaDist ι p β hβ Ũ U := by
  rw [betaDist_def, betaEDist_comm, ← betaDist_def]

theorem betaDist_nonneg {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : 0 ≤ betaDist ι p β hβ U Ũ :=
  ENNReal.toReal_nonneg

/-- Two Stiefel frames joined by a continuous path lie at finite $\beta$-extended distance. -/
theorem betaEDist_lt_top_of_joined {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    (hβ : 0 < β) {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p} (hJ : Joined U Ũ) :
    betaEDist ι p β hβ U Ũ < ⊤ := by
  rw [betaEDist_def, TauCeti.Manifold.riemannianEDist_lt_top_iff_mem_connectedComponent]
  exact pathComponent_subset_component _
    (hJ.map (TauCeti.WithMetric.continuous_toWithMetric (g := betaMetric ι p β hβ)))

/-- Conversely, finite $\beta$-extended distance implies `Joined U Ũ`. -/
theorem joined_of_betaEDist_lt_top {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    {hβ : 0 < β} {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    (h : betaEDist ι p β hβ U Ũ < ⊤) : Joined U Ũ := by
  rw [betaEDist_def] at h
  have hJ := TauCeti.Manifold.joined_of_riemannianEDist_lt_top h
  simpa using hJ.map (TauCeti.WithMetric.continuous_ofWithMetric (g := betaMetric ι p β hβ))

/-- When $p < |\iota|$, `betaEDist` is finite between all pairs of Stiefel frames. -/
theorem betaEDist_lt_top_of_card_gt {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : p < Fintype.card ι) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p) : betaEDist ι p β hβ U Ũ < ⊤ := by
  let _ := preconnectedSpace_withBetaMetric hp β hβ
  rw [betaEDist_def]
  exact TauCeti.Manifold.riemannianEDist_lt_top (modelCorners (EuclideanSpace ℝ ι) p)
    (toWithBeta hβ U) (toWithBeta hβ Ũ)

/-- Any `C^1` curve on $[0, 1]$ joining $U$ to $\tilde{U}$ bounds `betaEDist` above. -/
theorem betaEDist_le_betaPathELength {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    (hβ : 0 < β) {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1 γ (Icc 0 1))
    (h0 : γ 0 = U) (h1 : γ 1 = Ũ) :
    betaEDist ι p β hβ U Ũ ≤ betaPathELength ι p β hβ γ 0 1 := by
  rw [betaEDist_def, betaPathELength_def]
  exact Manifold.riemannianEDist_le_pathELength
    ((TauCeti.WithMetric.contMDiff_toWithMetric (g := betaMetric ι p β hβ)).comp_contMDiffOn hγ)
    (congrArg (toWithBeta hβ) h0) (congrArg (toWithBeta hβ) h1) zero_le_one

/-- Equivalence between `Stiefel.betaPathELength` on $[0, 1]$ for a `C^1` Stiefel curve $\gamma$
and the Bochner interval integral `Stiefel.betaCurveLength` of its matrix trajectory
`toMatrix ∘ γ`. -/
theorem betaPathELength_eq_ofReal_betaCurveLength {ι : Type*} [Fintype ι]
    {p : ℕ} {β : ℝ} (hβ : 0 < β) {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1 γ (Icc 0 1)) :
    betaPathELength ι p β hβ γ 0 1 = ENNReal.ofReal (betaCurveLength ι p β (toMatrix ∘ γ)) := by
  set γW : ℝ → WithBetaMetric ι p β hβ := fun t ↦ toWithBeta hβ (γ t)
  have hγW : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1 γW (Icc 0 1) :=
    (TauCeti.WithMetric.contMDiff_toWithMetric (g := betaMetric ι p β hβ)).comp_contMDiffOn hγ
  rw [betaPathELength_def,
    hγW.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl, betaCurveLength_def]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  have hvelW : TauCeti.Manifold.curveVelocityWithin (modelCorners (EuclideanSpace ℝ ι) p)
      γW (Icc 0 1) t = TauCeti.Manifold.curveVelocity (modelCorners (EuclideanSpace ℝ ι) p) γW t :=
    TauCeti.Manifold.curveVelocityWithin_of_mem_nhds hnhds
  have hderiv : deriv (toMatrix ∘ γ) t = withBetaTangentToMatrix (γW t)
      (TauCeti.Manifold.curveVelocity (modelCorners (EuclideanSpace ℝ ι) p) γW t) := by
    have hc := TauCeti.Manifold.hasDerivAt_comp_curve
      (((contMDiff_toMatrix (ι := ι) (p := p) (r := 1)).comp
        TauCeti.WithMetric.contMDiff_ofWithMetric).mdifferentiableAt one_ne_zero)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity
        ((hγW.contMDiffAt hnhds).mdifferentiableAt one_ne_zero))
    rw [withBetaTangentToMatrix_eq_mvfderiv]; exact hc.deriv
  rw [hvelW, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_withBetaMetric,
    hderiv]; rfl

/-- Real-valued counterpart of `Stiefel.betaPathELength_eq_ofReal_betaCurveLength`. -/
theorem toReal_betaPathELength_eq_betaCurveLength {ι : Type*} [Fintype ι]
    {p : ℕ} {β : ℝ} (hβ : 0 < β) {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1 γ (Icc 0 1)) :
    (betaPathELength ι p β hβ γ 0 1).toReal = betaCurveLength ι p β (toMatrix ∘ γ) := by
  rw [betaPathELength_eq_ofReal_betaCurveLength hβ hγ, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _

/-- Any `C^1` curve on $[0, 1]$ joining $U$ to $\tilde{U}$ bounds `betaDist` above by
`betaCurveLength`. -/
theorem betaDist_le_betaCurveLength {ι : Type*} [Fintype ι] {p : ℕ} {β : ℝ}
    (hβ : 0 < β) {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ ι) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ ι) p) 1 γ (Icc 0 1))
    (h0 : γ 0 = U) (h1 : γ 1 = Ũ) :
    betaDist ι p β hβ U Ũ ≤ betaCurveLength ι p β (toMatrix ∘ γ) := by
  rw [betaDist_def, ← toReal_betaPathELength_eq_betaCurveLength hβ hγ]
  refine ENNReal.toReal_mono ?_ (betaEDist_le_betaPathELength hβ hγ h0 h1)
  rw [betaPathELength_eq_ofReal_betaCurveLength hβ hγ]; exact ENNReal.ofReal_ne_top

end BetaDistance

/-! ### 6. Concrete witnesses on $\mathrm{St}(3, 2)$ comparing $\beta = 1$ and $\beta = 1/2$ -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Standard $3 \times 2$ orthonormal frame $U_0 = [e_1, e_2] \in \mathrm{St}(3, 2)$. -/
def standardFrameFin32 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]

/-- Nonzero vertical tangent matrix $\Delta_{\mathrm{vert}} = U_0 \begin{pmatrix} 0 & -1 \\ 1 & 0
\end{pmatrix}$ at `standardFrameFin32`. -/
def verticalTangentFin32 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0], ![0, 0]]

/-- Nonzero horizontal tangent matrix $\Delta_{\mathrm{horiz}} = e_3 e_1^\top$ at
`standardFrameFin32`. -/
def horizontalTangentFin32 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 0], ![1, 0]]

theorem transpose_standardFrameFin32_mul_self : standardFrameFin32ᵀ * standardFrameFin32 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [standardFrameFin32, Matrix.mul_apply, Fin.sum_univ_three]

/-- On the vertical direction `verticalTangentFin32`, $B_\beta(U_0)(\Delta, \Delta) = 2\beta$,
distinguishing the canonical metric ($\beta = 1/2$, value $1$) from the Euclidean metric
($\beta = 1$, value $2$). -/
theorem betaAmbientBilin_vertical_fin32 (β : ℝ) :
    betaAmbientBilin (Fin 3) 2 β standardFrameFin32 verticalTangentFin32 verticalTangentFin32 =
      2 * β := by
  rw [betaAmbientBilin_apply]
  simp only [standardFrameFin32, verticalTangentFin32, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_two, smul_eq_mul]
  norm_num; ring

/-- On the horizontal direction `horizontalTangentFin32`, $B_\beta(U_0)(\Delta, \Delta) = 1$
independently of $\beta$. -/
theorem betaAmbientBilin_horizontal_fin32 (β : ℝ) :
    betaAmbientBilin (Fin 3) 2 β standardFrameFin32 horizontalTangentFin32
      horizontalTangentFin32 = 1 := by
  rw [betaAmbientBilin_apply]
  simp only [standardFrameFin32, horizontalTangentFin32, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, Fin.sum_univ_two, smul_eq_mul]
  norm_num

private theorem norm_sq_withBetaMetric_witness_fin32 :
    let hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    let U₀ : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 :=
      ofMatrix standardFrameFin32 transpose_standardFrameFin32_mul_self
    (∃ v₁ v₂ : TangentSpace (modelCorners (EuclideanSpace ℝ (Fin 3)) 2) (toWithBeta hhalf U₀),
      ‖v₁‖ ^ 2 = 1 ∧ ‖v₂‖ ^ 2 = 1 ∧ v₁ ≠ v₂) ∧
    (∃ w₁ w₂ : TangentSpace (modelCorners (EuclideanSpace ℝ (Fin 3)) 2)
        (toWithBeta zero_lt_one U₀), ‖w₁‖ ^ 2 = 2 ∧ ‖w₂‖ ^ 2 = 1) := by
  intro hhalf U₀
  have hvert_tan :
      (toMatrix U₀)ᵀ * verticalTangentFin32 + verticalTangentFin32ᵀ * toMatrix U₀ = 0 := by
    rw [toMatrix_ofMatrix]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [standardFrameFin32, verticalTangentFin32, Matrix.mul_apply, Fin.sum_univ_three]
  have hhoriz_tan :
      (toMatrix U₀)ᵀ * horizontalTangentFin32 + horizontalTangentFin32ᵀ * toMatrix U₀ = 0 := by
    rw [toMatrix_ofMatrix]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [standardFrameFin32, horizontalTangentFin32, Matrix.mul_apply, Fin.sum_univ_three]
  obtain ⟨v₁, hv₁⟩ := (mem_range_withBetaTangentToMatrix_iff
    (x := toWithBeta hhalf U₀) (Δ := verticalTangentFin32)).mpr hvert_tan
  obtain ⟨v₂, hv₂⟩ := (mem_range_withBetaTangentToMatrix_iff
    (x := toWithBeta hhalf U₀) (Δ := horizontalTangentFin32)).mpr hhoriz_tan
  obtain ⟨w₁, hw₁⟩ := (mem_range_withBetaTangentToMatrix_iff
    (x := toWithBeta zero_lt_one U₀) (Δ := verticalTangentFin32)).mpr hvert_tan
  obtain ⟨w₂, hw₂⟩ := (mem_range_withBetaTangentToMatrix_iff
    (x := toWithBeta zero_lt_one U₀) (Δ := horizontalTangentFin32)).mpr hhoriz_tan
  refine ⟨⟨v₁, v₂, ?_, ?_, fun heq ↦ ?_⟩, ⟨w₁, w₂, ?_, ?_⟩⟩
  · rw [← real_inner_self_eq_norm_sq, inner_withBetaMetric, hv₁, ofWithMetric_toWithBeta,
      toMatrix_ofMatrix, betaAmbientBilin_vertical_fin32]; norm_num
  · rw [← real_inner_self_eq_norm_sq, inner_withBetaMetric, hv₂, ofWithMetric_toWithBeta,
      toMatrix_ofMatrix, betaAmbientBilin_horizontal_fin32]
  · have hmat : verticalTangentFin32 = horizontalTangentFin32 := hv₁ ▸ hv₂ ▸ congrArg _ heq
    have h20 := congr_fun (congr_fun hmat 2) 0
    simp [verticalTangentFin32, horizontalTangentFin32] at h20
  · rw [← real_inner_self_eq_norm_sq, inner_withBetaMetric, hw₁, ofWithMetric_toWithBeta,
      toMatrix_ofMatrix, betaAmbientBilin_vertical_fin32]; norm_num
  · rw [← real_inner_self_eq_norm_sq, inner_withBetaMetric, hw₂, ofWithMetric_toWithBeta,
      toMatrix_ofMatrix, betaAmbientBilin_horizontal_fin32]

end Witnesses

end Stiefel

end
