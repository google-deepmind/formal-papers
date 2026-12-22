module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicMetric
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Rigidity.Descent

import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProduct.Covers
import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProduct.LinearLift
import PaperLib.Dynamics.TopologicalAnosovRigidity.LocalProduct.IndexConstancy
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Covering.Clopen

/-!
# Base Cases and Hypothesis-Sharpness Counterexamples for Topological Anosov Rigidity

This module provides completely unconditional (under standard Lean axioms) base-case witnesses and
hypothesis-sharpness counterexamples accompanying the topological Anosov rigidity library:

1. **Base cases**: codimension-one uniform local product structure and codimension-one
   global-product covers for arbitrary $2$-dimensional Euclidean hyperbolic toral automorphisms,
   Arnold's cat map $F_P$ and its inverse $F_{P^\sharp}$ on $\mathbb{T}^2$, the transported cat map
   on `UnitAddTorus (Fin 2)` (including compatible hyperbolic-metric witnesses), and aspherical
   toral rigidity witnesses for `UnitAddTorus (Fin d)`.
2. **Non-hyperbolic unimodular toral automorphisms**: the parabolic shear
   $S = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and the elliptic quarter-turn
   $R = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ in $\mathrm{SL}_2(\mathbb{Z})$, neither of
   which is Euclidean hyperbolic, two-sided expansive, topological Anosov, conjugate to a linear
   Anosov toral automorphism in any dimension, endowed with uniform local product structure, or
   capable of admitting a compatible hyperbolic metric.
3. **Hypothesis-sharpness counterexamples**: witnesses refuting the conclusions of the three
   rigidity theorems when individual critical hypotheses are dropped — dimension $n = 0$ on
   $\mathbb{T}^0$, non-toral full shift $\{0, 1\}^{\mathbb{Z}}$, noncompact Euclidean linear lift
   $\widetilde{F}_P$ on $E_2$, simply connected spaces including $S^n$ ($n \ge 2$) and $E_n$
   ($n \ge 1$), disconnected $\mathrm{Bool} \times \mathbb{T}^n$, and mismatched torus dimensions
   $\mathbb{T}^m \not\simeq \mathbb{T}^n$ ($m \neq n$).

## Main declarations

- `Dynamics.IsEuclideanHyperbolicMatrix.hasCodimensionOneUniformLocalProduct_two`,
  `Dynamics.IsEuclideanHyperbolicMatrix.admitsCodimensionOneGlobalProductCover_two`,
  `Dynamics.isTopologicalAnosov_toralAuto_catMap`,
  `Dynamics.admitsHyperbolicMetric_toralAuto_catMap`,
  `Dynamics.hasUniformLocalProduct_toralAuto_catMap`,
  `Dynamics.isTopologicalAnosov_and_isConjugateToLinearAnosov_catMap`,
  `Dynamics.isTopologicalAnosov_toralAuto_catMap_inv`,
  `Dynamics.admitsHyperbolicMetric_toralAuto_catMap_inv`,
  `Dynamics.isConjugateToLinearAnosov_toralAuto_catMap_inv`,
  `Dynamics.catMapUnitTorusAuto`,
  `Dynamics.isTopologicalAnosov_catMapUnitTorusAuto`,
  `Dynamics.admitsHyperbolicMetric_catMapUnitTorusAuto`,
  `Dynamics.isConjugateToLinearAnosov_catMapUnitTorusAuto`,
  `Dynamics.hasCodimensionOneUniformLocalProduct_catMapUnitTorusAuto`,
  `Dynamics.admitsCodimensionOneGlobalProductCover_catMapUnitTorusAuto`,
  `Dynamics.aspherical_toral_rigidity_unitAddTorus`: proved under standard Lean axioms, base-case
  witnesses.
- `Dynamics.shearMatrix`, `Dynamics.not_isEuclideanHyperbolicMatrix_shearMatrix`,
  `Dynamics.not_isTwoSidedExpansive_toralAuto_shearMatrix`,
  `Dynamics.not_isTopologicalAnosov_toralAuto_shearMatrix`,
  `Dynamics.not_admitsHyperbolicMetric_toralAuto_shearMatrix`,
  `Dynamics.not_isConjugateToLinearAnosov_toralAuto_shearMatrix`,
  `Dynamics.not_hasUniformLocalProductSplit_toralAuto_shearMatrix`,
  `Dynamics.not_hasUniformLocalProduct_toralAuto_shearMatrix`,
  `Dynamics.not_hasCodimensionOneUniformLocalProduct_toralAuto_shearMatrix`,
  `Dynamics.quarterTurnMatrix`, `Dynamics.not_isEuclideanHyperbolicMatrix_quarterTurnMatrix`,
  `Dynamics.not_isTwoSidedExpansive_toralAuto_quarterTurnMatrix`,
  `Dynamics.not_isTopologicalAnosov_toralAuto_quarterTurnMatrix`,
  `Dynamics.not_admitsHyperbolicMetric_toralAuto_quarterTurnMatrix`,
  `Dynamics.not_isConjugateToLinearAnosov_toralAuto_quarterTurnMatrix`,
  `Dynamics.not_hasUniformLocalProductSplit_toralAuto_quarterTurnMatrix`,
  `Dynamics.not_hasUniformLocalProduct_toralAuto_quarterTurnMatrix`,
  `Dynamics.not_hasCodimensionOneUniformLocalProduct_toralAuto_quarterTurnMatrix`: parabolic shear
  and elliptic quarter-turn non-hyperbolic toral automorphism counterexamples.
- `Dynamics.not_isConjugateToLinearAnosov_refl_euclideanTorus_zero`,
  `Dynamics.sharpness_franks_manning_hiraide_dim_zero`,
  `Dynamics.sharpness_franks_manning_hiraide_nonToral`,
  `Dynamics.sharpness_franks_newhouse_hiraide_nonCompact`,
  `Dynamics.not_admitsCodimensionOneGlobalProductCover_of_simplyConnectedSpace`,
  `Dynamics.not_nonempty_homeomorph_euclideanTorus_of_simplyConnectedSpace`,
  `Dynamics.not_nonempty_homeomorph_euclideanTorus_sphere`,
  `Dynamics.not_admitsCodimensionOneGlobalProductCover_sphere`,
  `Dynamics.not_nonempty_homeomorph_euclideanTorus_sphere_two`,
  `Dynamics.not_admitsCodimensionOneGlobalProductCover_sphere_two`,
  `Dynamics.not_nonempty_homeomorph_euclideanTorus_euclideanSpace`,
  `Dynamics.not_nonempty_homeomorph_euclideanTorus_bool_prod`,
  `Dynamics.not_nonempty_homeomorph_euclideanTorus_of_ne`: hypothesis-sharpness counterexamples.

## References

* Keonhee Lee, Seunghee Lee, C. A. Morales, *Topological stability from a measurable viewpoint*,
  arXiv:2510.22246 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Function Metric Set Topology

/-! ### 1. Base cases (under standard Lean axioms) -/

section BaseCases

/-- Every $2$-dimensional Euclidean hyperbolic toral automorphism satisfies codimension-one
uniform local product structure in dimension $2$. -/
theorem IsEuclideanHyperbolicMatrix.hasCodimensionOneUniformLocalProduct_two
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsEuclideanHyperbolicMatrix A) :
    HasCodimensionOneUniformLocalProduct 2 (toralAuto hA.abs_det_eq_one) := by
  obtain ⟨Fs, Fu, C, lam, h⟩ := hA
  have h1 : Module.finrank ℝ Fs = 1 := by
    have hsum := h.finrank_add_finrank
    have hl := h.one_le_finrank_left
    have hr := h.one_le_finrank_right
    omega
  exact hasCodimensionOneUniformLocalProduct_iff.mpr
    ⟨by norm_num, Or.inl (h1 ▸ h.hasUniformLocalProductIndex_toralAuto)⟩

/-- Every $2$-dimensional Euclidean hyperbolic toral automorphism admits a codimension-one
global-product cover of rank $2$ via its linear lift on $E_2$. -/
theorem IsEuclideanHyperbolicMatrix.admitsCodimensionOneGlobalProductCover_two
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsEuclideanHyperbolicMatrix A) :
    AdmitsCodimensionOneGlobalProductCover 2 (toralAuto hA.abs_det_eq_one) := by
  obtain ⟨Fs, Fu, C, lam, h⟩ := hA
  have hsum := h.finrank_add_finrank
  have hl := h.one_le_finrank_left
  have hr := h.one_le_finrank_right
  have h1 : Module.finrank ℝ Fs = 1 := by omega
  have h2 : Module.finrank ℝ Fu = 1 := by omega
  refine admitsCodimensionOneGlobalProductCover_iff.mpr
    ⟨1, by norm_num, Or.inl rfl, EuclideanSpace ℝ (Fin 2), inferInstance, ⟨0⟩, euclideanTorusMk 2,
      euclideanLinearHomeomorph h.abs_det_eq_one, isCoveringMap_euclideanTorusMk 2,
      semiconj_euclideanTorusMk_toralAuto h.abs_det_eq_one, ?_,
      ⟨(euclideanTorusDeckMulEquiv 2).symm⟩⟩
  simpa only [h1, h2] using h.hasGlobalProductSplit_euclideanLinearHomeomorph

/-- Arnold's cat map on `EuclideanTorus 2` is a topological Anosov homeomorphism. -/
theorem isTopologicalAnosov_toralAuto_catMap :
    IsTopologicalAnosov (toralAuto abs_det_catMap) :=
  isEuclideanHyperbolicMatrix_catMap.isTopologicalAnosov_toralAuto

/-- Arnold's cat map on `EuclideanTorus 2` admits a compatible hyperbolic metric. -/
theorem admitsHyperbolicMetric_toralAuto_catMap :
    AdmitsHyperbolicMetric (toralAuto abs_det_catMap) :=
  isTopologicalAnosov_toralAuto_catMap.admitsHyperbolicMetric

/-- Arnold's cat map on `EuclideanTorus 2` has $2$-dimensional uniform local product structure. -/
theorem hasUniformLocalProduct_toralAuto_catMap :
    HasUniformLocalProduct 2 (toralAuto abs_det_catMap) :=
  isEuclideanHyperbolicMatrix_catMap.hasUniformLocalProduct_toralAuto

/-- Arnold's cat map on `EuclideanTorus 2` is simultaneously topological Anosov and topologically
conjugate to a linear Anosov toral automorphism in dimension $2$. -/
theorem isTopologicalAnosov_and_isConjugateToLinearAnosov_catMap :
    IsTopologicalAnosov (toralAuto abs_det_catMap) ∧
      IsConjugateToLinearAnosov 2 (toralAuto abs_det_catMap) :=
  ⟨isTopologicalAnosov_toralAuto_catMap, isConjugateToLinearAnosov_toralAuto_catMap⟩

/-- The inverse of Arnold's cat map on `EuclideanTorus 2` is a topological Anosov homeomorphism. -/
theorem isTopologicalAnosov_toralAuto_catMap_inv :
    IsTopologicalAnosov (toralAuto (abs_det_unimodularInvMatrix abs_det_catMap)) :=
  toralAuto_symm abs_det_catMap ▸ isTopologicalAnosov_toralAuto_catMap.symm

/-- The inverse of Arnold's cat map on `EuclideanTorus 2` admits a compatible hyperbolic metric. -/
theorem admitsHyperbolicMetric_toralAuto_catMap_inv :
    AdmitsHyperbolicMetric (toralAuto (abs_det_unimodularInvMatrix abs_det_catMap)) :=
  isTopologicalAnosov_toralAuto_catMap_inv.admitsHyperbolicMetric

/-- The inverse of Arnold's cat map on `EuclideanTorus 2` is topologically conjugate to a linear
Anosov toral automorphism in dimension $2$. -/
theorem isConjugateToLinearAnosov_toralAuto_catMap_inv :
    IsConjugateToLinearAnosov 2 (toralAuto (abs_det_unimodularInvMatrix abs_det_catMap)) :=
  isConjugateToLinearAnosov_iff.mpr
    ⟨unimodularInvMatrix TauCeti.catMap,
      ⟨catUnstableSubmodule, catStableSubmodule, 1, (3 - Real.sqrt 5) / 2,
        isEuclideanHyperbolicMatrixWith_catMap.unimodularInvMatrix⟩,
      Homeomorph.refl (EuclideanTorus 2), fun _ ↦ rfl⟩

/-- Arnold's cat map transported to `UnitAddTorus (Fin 2)` via
`Dynamics.euclideanTorusHomeomorphUnitAddTorus 2`. -/
noncomputable def catMapUnitTorusAuto : UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 2) :=
  (euclideanTorusHomeomorphUnitAddTorus 2).symm.trans
    ((toralAuto abs_det_catMap).trans (euclideanTorusHomeomorphUnitAddTorus 2))

/-- Definitional unfolding of `Dynamics.catMapUnitTorusAuto`. -/
lemma catMapUnitTorusAuto_def :
    catMapUnitTorusAuto =
      (euclideanTorusHomeomorphUnitAddTorus 2).symm.trans
        ((toralAuto abs_det_catMap).trans (euclideanTorusHomeomorphUnitAddTorus 2)) := rfl

/-- Evaluation of `Dynamics.catMapUnitTorusAuto` on `UnitAddTorus (Fin 2)`. -/
@[simp, grind =] lemma catMapUnitTorusAuto_apply (x : UnitAddTorus (Fin 2)) :
    catMapUnitTorusAuto x =
      euclideanTorusHomeomorphUnitAddTorus 2
        (toralAuto abs_det_catMap ((euclideanTorusHomeomorphUnitAddTorus 2).symm x)) := rfl

/-- The canonical homeomorphism `euclideanTorusHomeomorphUnitAddTorus 2` conjugates Arnold's cat
map on `EuclideanTorus 2` to `Dynamics.catMapUnitTorusAuto` on `UnitAddTorus (Fin 2)`. -/
theorem semiconj_catMapUnitTorusAuto :
    Function.Semiconj (euclideanTorusHomeomorphUnitAddTorus 2)
      (toralAuto abs_det_catMap) catMapUnitTorusAuto := fun x ↦ by
  simp only [catMapUnitTorusAuto_apply, Homeomorph.symm_apply_apply]

/-- `Dynamics.catMapUnitTorusAuto` on `UnitAddTorus (Fin 2)` is a topological Anosov
homeomorphism. -/
theorem isTopologicalAnosov_catMapUnitTorusAuto :
    IsTopologicalAnosov catMapUnitTorusAuto :=
  (isTopologicalAnosov_iff_of_homeomorph_compactSpace semiconj_catMapUnitTorusAuto).mp
    isTopologicalAnosov_toralAuto_catMap

/-- `Dynamics.catMapUnitTorusAuto` on `UnitAddTorus (Fin 2)` admits a compatible hyperbolic
metric. -/
theorem admitsHyperbolicMetric_catMapUnitTorusAuto :
    AdmitsHyperbolicMetric catMapUnitTorusAuto :=
  isTopologicalAnosov_catMapUnitTorusAuto.admitsHyperbolicMetric

/-- `Dynamics.catMapUnitTorusAuto` on `UnitAddTorus (Fin 2)` is topologically conjugate to a linear
Anosov toral automorphism in dimension $2$. -/
theorem isConjugateToLinearAnosov_catMapUnitTorusAuto :
    IsConjugateToLinearAnosov 2 catMapUnitTorusAuto :=
  (isConjugateToLinearAnosov_iff_of_homeomorph semiconj_catMapUnitTorusAuto).mp
    isConjugateToLinearAnosov_toralAuto_catMap

/-- `Dynamics.catMapUnitTorusAuto` on `UnitAddTorus (Fin 2)` satisfies codimension-one uniform
local product structure in dimension $2$. -/
theorem hasCodimensionOneUniformLocalProduct_catMapUnitTorusAuto :
    HasCodimensionOneUniformLocalProduct 2 catMapUnitTorusAuto := by
  have h1 : HasUniformLocalProductIndex 2 1 (toralAuto abs_det_catMap) := by
    simpa only [finrank_catStableSubmodule] using
      isEuclideanHyperbolicMatrixWith_catMap.hasUniformLocalProductIndex_toralAuto
  exact hasCodimensionOneUniformLocalProduct_iff.mpr
    ⟨by norm_num, Or.inl ((hasUniformLocalProductIndex_iff_of_homeomorph_compactSpace
      semiconj_catMapUnitTorusAuto).mp h1)⟩

/-- `Dynamics.catMapUnitTorusAuto` on `UnitAddTorus (Fin 2)` admits a codimension-one
global-product cover of rank $2$. -/
theorem admitsCodimensionOneGlobalProductCover_catMapUnitTorusAuto :
    AdmitsCodimensionOneGlobalProductCover 2 catMapUnitTorusAuto := by
  let e := euclideanTorusHomeomorphUnitAddTorus 2
  have hU : TopologicalSpace.IsUniversalCoveringMap (e ∘ euclideanTorusMk 2) :=
    (isUniversalCoveringMap_euclideanTorusMk 2).homeomorph_comp e
  have hdeck : Nonempty (deck (e ∘ euclideanTorusMk 2) ≃* Multiplicative (Fin 2 → ℤ)) :=
    hU.hasFreeAbelianFundamentalGroup_iff.mp (hasFreeAbelianFundamentalGroup_unitAddTorus 2)
  refine admitsCodimensionOneGlobalProductCover_iff.mpr
    ⟨1, by norm_num, Or.inl rfl, EuclideanSpace ℝ (Fin 2), inferInstance, ⟨0⟩,
      e ∘ euclideanTorusMk 2, euclideanLinearHomeomorph abs_det_catMap, hU.1,
      semiconj_catMapUnitTorusAuto.comp_left (semiconj_euclideanTorusMk_toralAuto abs_det_catMap),
      ?_, hdeck⟩
  simpa only [finrank_catStableSubmodule, finrank_catUnstableSubmodule] using
    isEuclideanHyperbolicMatrixWith_catMap.hasGlobalProductSplit_euclideanLinearHomeomorph

/-- Unconditional aspherical toral rigidity witness for `UnitAddTorus (Fin d)` in every dimension
`d : ℕ`: `UnitAddTorus (Fin d)` admits a contractible universal cover, has free abelian fundamental
group of rank `d`, and is homeomorphic to `EuclideanTorus d`. -/
theorem aspherical_toral_rigidity_unitAddTorus (d : ℕ) :
    TopologicalSpace.AdmitsContractibleUniversalCover (UnitAddTorus (Fin d)) ∧
      TopologicalSpace.HasFreeAbelianFundamentalGroup d (UnitAddTorus (Fin d)) ∧
      Nonempty (UnitAddTorus (Fin d) ≃ₜ EuclideanTorus d) :=
  ⟨admitsContractibleUniversalCover_unitAddTorus d,
    hasFreeAbelianFundamentalGroup_unitAddTorus d,
    ⟨(euclideanTorusHomeomorphUnitAddTorus d).symm⟩⟩

end BaseCases

/-! ### 2. Non-hyperbolic unimodular toral automorphism counterexamples -/

section NonHyperbolicToralCounterexamples

private lemma toralAuto_pow_apply_eq_toralEndo {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (k : ℕ) (x : EuclideanTorus d) :
    ((toralAuto hA) ^ k) x = toralEndo (A ^ k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, coe_toralAuto, pow_succ', toralEndo_mul,
      AddMonoidHom.comp_apply]

private lemma not_isTwoSidedExpansive_toralAuto_of_fixed_ne_zero {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1) {v : EuclideanSpace ℝ (Fin d)}
    (hv0 : v ≠ 0) (hfix : euclideanMatrixCLM A v = v) :
    ¬ IsTwoSidedExpansive (toralAuto hA) := by
  rw [isTwoSidedExpansive_iff]
  rintro ⟨c, hc⟩
  rw [isTwoSidedExpansiveWith_iff] at hc
  obtain ⟨hc_pos, hexp⟩ := hc
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := min c (1 / 4) / (2 * ‖v‖)
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  let w : EuclideanSpace ℝ (Fin d) := t • v
  have hw_norm : ‖w‖ = min c (1 / 4) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp only [t]
    field_simp [hvn_pos.ne']
  have hw_pos : 0 < ‖w‖ := by
    rw [hw_norm]
    exact half_pos (lt_min hc_pos (by norm_num))
  have hw_lt_quarter : ‖w‖ < 1 / 4 := by
    rw [hw_norm]
    linarith [min_le_right c (1 / 4)]
  have hw_le_c : ‖w‖ ≤ c := by
    rw [hw_norm]
    linarith [min_le_left c (1 / 4)]
  have hfix_w : toralAuto hA (euclideanTorusMk d w) = euclideanTorusMk d w := by
    rw [toralAuto_mk, map_smul, hfix]
  have hfix_zero : toralAuto hA (0 : EuclideanTorus d) = 0 := by
    rw [← map_zero (euclideanTorusMk d), toralAuto_mk, map_zero]
  have hdist : dist (euclideanTorusMk d w) (0 : EuclideanTorus d) = ‖w‖ := by
    rw [← map_zero (euclideanTorusMk d),
      dist_euclideanTorusMk_eq_of_mem_ball le_rfl
        (by rw [Metric.mem_ball, dist_zero_right]; exact hw_lt_quarter)
        (Metric.mem_ball_self (by norm_num)),
      dist_zero_right]
  have heq : euclideanTorusMk d w = 0 := hexp fun n ↦ by
    rw [homeomorph_zpow_fixed_of_fixed hfix_w n, homeomorph_zpow_fixed_of_fixed hfix_zero n, hdist]
    exact hw_le_c
  rw [heq, dist_self] at hdist
  linarith

/-- The parabolic unimodular shear matrix $S = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{SL}_2(\mathbb{Z})$. -/
def shearMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0

/-- Definitional unfolding of `Dynamics.shearMatrix`. -/
lemma shearMatrix_def :
    shearMatrix = Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `Dynamics.shearMatrix`. -/
@[simp, grind =] lemma shearMatrix_apply (i j : Fin 2) :
    shearMatrix i j = if i = 0 then 1 else if j = 1 then 1 else 0 := rfl

/-- The parabolic shear matrix has determinant $1$. -/
theorem det_shearMatrix : shearMatrix.det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- Unimodularity $|\det(\mathrm{shearMatrix})| = 1$. -/
theorem abs_det_shearMatrix : |shearMatrix.det| = 1 := by
  rw [det_shearMatrix, abs_one]

/-- The parabolic shear matrix is distinct from the $2 \times 2$ identity matrix. -/
theorem shearMatrix_ne_one : shearMatrix ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

/-- The toral automorphism induced by `Dynamics.shearMatrix` is not two-sided expansive (as it
fixes every point on the first coordinate circle). -/
theorem not_isTwoSidedExpansive_toralAuto_shearMatrix :
    ¬ IsTwoSidedExpansive (toralAuto abs_det_shearMatrix) := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hv0 : v ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h
    norm_num [v] at h0
  have hfix : euclideanMatrixCLM shearMatrix v = v := by
    ext i; fin_cases i <;>
      simp [v, euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact not_isTwoSidedExpansive_toralAuto_of_fixed_ne_zero abs_det_shearMatrix hv0 hfix

/-- The parabolic shear matrix `Dynamics.shearMatrix` is not a Euclidean hyperbolic integer
matrix. -/
theorem not_isEuclideanHyperbolicMatrix_shearMatrix :
    ¬ IsEuclideanHyperbolicMatrix shearMatrix :=
  fun h ↦ not_isTwoSidedExpansive_toralAuto_shearMatrix h.isTwoSidedExpansive_toralAuto

/-- The toral automorphism induced by `Dynamics.shearMatrix` is not topological Anosov. -/
theorem not_isTopologicalAnosov_toralAuto_shearMatrix :
    ¬ IsTopologicalAnosov (toralAuto abs_det_shearMatrix) :=
  fun h ↦ not_isTwoSidedExpansive_toralAuto_shearMatrix h.isTwoSidedExpansive

/-- The toral automorphism induced by `Dynamics.shearMatrix` admits no compatible hyperbolic
metric. -/
theorem not_admitsHyperbolicMetric_toralAuto_shearMatrix :
    ¬ AdmitsHyperbolicMetric (toralAuto abs_det_shearMatrix) :=
  fun h ↦ not_isTopologicalAnosov_toralAuto_shearMatrix h.isTopologicalAnosov

/-- The toral automorphism induced by `Dynamics.shearMatrix` is not topologically conjugate to a
linear Anosov toral automorphism in any dimension `d : ℕ`. -/
theorem not_isConjugateToLinearAnosov_toralAuto_shearMatrix (d : ℕ) :
    ¬ IsConjugateToLinearAnosov d (toralAuto abs_det_shearMatrix) :=
  fun h ↦ not_isTopologicalAnosov_toralAuto_shearMatrix h.isTopologicalAnosov

/-- The toral automorphism induced by `Dynamics.shearMatrix` fails uniform local product structure
for every split `(r, u)`. -/
theorem not_hasUniformLocalProductSplit_toralAuto_shearMatrix (r u : ℕ) :
    ¬ HasUniformLocalProductSplit r u (toralAuto abs_det_shearMatrix) :=
  fun h ↦ not_isTwoSidedExpansive_toralAuto_shearMatrix h.isTwoSidedExpansive

/-- The toral automorphism induced by `Dynamics.shearMatrix` fails `n`-dimensional uniform local
product structure in every dimension `n : ℕ`. -/
theorem not_hasUniformLocalProduct_toralAuto_shearMatrix (n : ℕ) :
    ¬ HasUniformLocalProduct n (toralAuto abs_det_shearMatrix) :=
  fun h ↦ not_isTopologicalAnosov_toralAuto_shearMatrix h.isTopologicalAnosov

/-- The toral automorphism induced by `Dynamics.shearMatrix` fails codimension-one uniform local
product structure in every dimension `n : ℕ`. -/
theorem not_hasCodimensionOneUniformLocalProduct_toralAuto_shearMatrix (n : ℕ) :
    ¬ HasCodimensionOneUniformLocalProduct n (toralAuto abs_det_shearMatrix) :=
  fun h ↦ not_isTopologicalAnosov_toralAuto_shearMatrix h.isTopologicalAnosov

/-- The elliptic quarter-turn matrix $R = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ in
$\mathrm{SL}_2(\mathbb{Z})$. -/
def quarterTurnMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 1 then -1 else 0) else (if j = 0 then 1 else 0)

/-- Definitional unfolding of `Dynamics.quarterTurnMatrix`. -/
lemma quarterTurnMatrix_def :
    quarterTurnMatrix =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 1 then -1 else 0) else (if j = 0 then 1 else 0) := rfl

/-- Entrywise evaluation of `Dynamics.quarterTurnMatrix`. -/
@[simp, grind =] lemma quarterTurnMatrix_apply (i j : Fin 2) :
    quarterTurnMatrix i j =
      if i = 0 then (if j = 1 then -1 else 0) else (if j = 0 then 1 else 0) := rfl

/-- The elliptic quarter-turn matrix has determinant $1$. -/
theorem det_quarterTurnMatrix : quarterTurnMatrix.det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- Unimodularity $|\det(\mathrm{quarterTurnMatrix})| = 1$. -/
theorem abs_det_quarterTurnMatrix : |quarterTurnMatrix.det| = 1 := by
  rw [det_quarterTurnMatrix, abs_one]

/-- The elliptic quarter-turn matrix has order dividing $4$: $R^4 = I_2$. -/
theorem quarterTurnMatrix_pow_four : quarterTurnMatrix ^ 4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The toral automorphism induced by `Dynamics.quarterTurnMatrix` is not two-sided expansive
(since its fourth power is the identity on `EuclideanTorus 2`). -/
theorem not_isTwoSidedExpansive_toralAuto_quarterTurnMatrix :
    ¬ IsTwoSidedExpansive (toralAuto abs_det_quarterTurnMatrix) := by
  intro hexp
  have hpow : (toralAuto abs_det_quarterTurnMatrix) ^ 4 = Homeomorph.refl (EuclideanTorus 2) := by
    ext x
    rw [toralAuto_pow_apply_eq_toralEndo abs_det_quarterTurnMatrix 4 x, quarterTurnMatrix_pow_four,
      toralEndo_one]
    rfl
  have hexp4 : IsTwoSidedExpansive ((toralAuto abs_det_quarterTurnMatrix) ^ 4) :=
    (isTwoSidedExpansive_pow_iff_of_compactSpace (k := 4) (by norm_num)).mpr hexp
  rw [hpow] at hexp4
  exact not_isTwoSidedExpansive_refl hexp4

/-- The elliptic quarter-turn matrix `Dynamics.quarterTurnMatrix` is not a Euclidean hyperbolic
integer matrix. -/
theorem not_isEuclideanHyperbolicMatrix_quarterTurnMatrix :
    ¬ IsEuclideanHyperbolicMatrix quarterTurnMatrix :=
  fun h ↦ not_isTwoSidedExpansive_toralAuto_quarterTurnMatrix h.isTwoSidedExpansive_toralAuto

/-- The toral automorphism induced by `Dynamics.quarterTurnMatrix` is not topological Anosov. -/
theorem not_isTopologicalAnosov_toralAuto_quarterTurnMatrix :
    ¬ IsTopologicalAnosov (toralAuto abs_det_quarterTurnMatrix) :=
  fun h ↦ not_isTwoSidedExpansive_toralAuto_quarterTurnMatrix h.isTwoSidedExpansive

/-- The toral automorphism induced by `Dynamics.quarterTurnMatrix` admits no compatible hyperbolic
metric. -/
theorem not_admitsHyperbolicMetric_toralAuto_quarterTurnMatrix :
    ¬ AdmitsHyperbolicMetric (toralAuto abs_det_quarterTurnMatrix) :=
  fun h ↦ not_isTopologicalAnosov_toralAuto_quarterTurnMatrix h.isTopologicalAnosov

/-- The toral automorphism induced by `Dynamics.quarterTurnMatrix` is not topologically conjugate
to a linear Anosov toral automorphism in any dimension `d : ℕ`. -/
theorem not_isConjugateToLinearAnosov_toralAuto_quarterTurnMatrix (d : ℕ) :
    ¬ IsConjugateToLinearAnosov d (toralAuto abs_det_quarterTurnMatrix) :=
  fun h ↦ not_isTopologicalAnosov_toralAuto_quarterTurnMatrix h.isTopologicalAnosov

/-- The toral automorphism induced by `Dynamics.quarterTurnMatrix` fails uniform local product
structure for every split `(r, u)`. -/
theorem not_hasUniformLocalProductSplit_toralAuto_quarterTurnMatrix (r u : ℕ) :
    ¬ HasUniformLocalProductSplit r u (toralAuto abs_det_quarterTurnMatrix) :=
  fun h ↦ not_isTwoSidedExpansive_toralAuto_quarterTurnMatrix h.isTwoSidedExpansive

/-- The toral automorphism induced by `Dynamics.quarterTurnMatrix` fails `n`-dimensional uniform
local product structure in every dimension `n : ℕ`. -/
theorem not_hasUniformLocalProduct_toralAuto_quarterTurnMatrix (n : ℕ) :
    ¬ HasUniformLocalProduct n (toralAuto abs_det_quarterTurnMatrix) :=
  fun h ↦ not_isTopologicalAnosov_toralAuto_quarterTurnMatrix h.isTopologicalAnosov

/-- The toral automorphism induced by `Dynamics.quarterTurnMatrix` fails codimension-one uniform
local product structure in every dimension `n : ℕ`. -/
theorem not_hasCodimensionOneUniformLocalProduct_toralAuto_quarterTurnMatrix (n : ℕ) :
    ¬ HasCodimensionOneUniformLocalProduct n (toralAuto abs_det_quarterTurnMatrix) :=
  fun h ↦ not_isTopologicalAnosov_toralAuto_quarterTurnMatrix h.isTopologicalAnosov

end NonHyperbolicToralCounterexamples

/-! ### 3. Hypothesis-sharpness counterexamples for all three rigidity theorems -/

section MegatheoremSharpness

private lemma not_hasFreeAbelianFundamentalGroup_of_simplyConnectedSpace {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M] :
    ¬ TopologicalSpace.HasFreeAbelianFundamentalGroup n M := by
  intro hfg
  obtain ⟨-, hπ⟩ := TopologicalSpace.hasFreeAbelianFundamentalGroup_iff.mp hfg
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨e⟩ := hπ x₀
  have : Subsingleton (Multiplicative (Fin n → ℤ)) := e.symm.injective.subsingleton
  have hne : Multiplicative.ofAdd (fun _ : Fin n ↦ (0 : ℤ)) ≠
      Multiplicative.ofAdd (fun _ : Fin n ↦ (1 : ℤ)) := fun heq ↦ by
    have hc := congrFun (Multiplicative.ofAdd.injective heq) ⟨0, hn⟩
    omega
  exact hne (Subsingleton.elim _ _)

/-- On the zero-dimensional torus `EuclideanTorus 0`, the identity homeomorphism is vacuously
topological Anosov. -/
theorem isTopologicalAnosov_refl_euclideanTorus_zero :
    IsTopologicalAnosov (Homeomorph.refl (EuclideanTorus 0)) := by
  refine isTopologicalAnosov_iff.mpr ⟨?_, ?_⟩
  · exact isTwoSidedExpansive_iff.mpr
      ⟨1, isTwoSidedExpansiveWith_iff.mpr ⟨one_pos, fun x y _ ↦ Subsingleton.elim x y⟩⟩
  · refine hasTwoSidedShadowing_iff.mpr fun ε hε ↦ ⟨1, one_pos, fun ξ _ ↦ ?_⟩
    refine ⟨ξ 0, twoSidedShadows_iff.mpr ⟨hε, fun n ↦ ?_⟩⟩
    rw [Subsingleton.elim ((Homeomorph.refl (EuclideanTorus 0) ^ n) (ξ 0)) (ξ n), dist_self]
    exact hε

/-- On `EuclideanTorus 0`, the identity homeomorphism is not topologically conjugate to a linear
Anosov toral automorphism in any dimension `d : ℕ` (since `2 ≤ d` forces `EuclideanTorus d` to be
nontrivial, whereas `EuclideanTorus 0` is a singleton). -/
theorem not_isConjugateToLinearAnosov_refl_euclideanTorus_zero (d : ℕ) :
    ¬ IsConjugateToLinearAnosov d (Homeomorph.refl (EuclideanTorus 0)) := by
  intro hf
  have h2 : 2 ≤ d := hf.two_le_dim
  obtain ⟨e⟩ := hf.nonempty_homeomorph_euclideanTorus
  have hfg := hasFreeAbelianFundamentalGroup_euclideanTorus d
  have hfg0 := hfg.of_homeomorph e.symm
  have h0d := (hasFreeAbelianFundamentalGroup_euclideanTorus 0).eq_of_hasFreeAbelianFundamentalGroup
    hfg0
  omega

/-- Dimension sharpness ($n \ge 1$) for Franks–Manning–Hiraide classification: on
`EuclideanTorus 0`, the identity homeomorphism is topological Anosov yet not conjugate to any
linear Anosov toral automorphism in any dimension `d : ℕ`. -/
theorem sharpness_franks_manning_hiraide_dim_zero :
    Nonempty (EuclideanTorus 0 ≃ₜ EuclideanTorus 0) ∧
      IsTopologicalAnosov (Homeomorph.refl (EuclideanTorus 0)) ∧
      ∀ d : ℕ, ¬ IsConjugateToLinearAnosov d (Homeomorph.refl (EuclideanTorus 0)) :=
  ⟨⟨Homeomorph.refl _⟩, isTopologicalAnosov_refl_euclideanTorus_zero,
    not_isConjugateToLinearAnosov_refl_euclideanTorus_zero⟩

/-- For every dimension `n : ℕ`, the bilateral full shift on `ℤ → Fin 2` is not topologically
conjugate to a linear Anosov toral automorphism in dimension `n` (as `ℤ → Fin 2` is disconnected
whereas `EuclideanTorus n` is connected). -/
theorem not_isConjugateToLinearAnosov_twoSidedShift_fin_two (n : ℕ) :
    ¬ IsConjugateToLinearAnosov n (twoSidedShift (Fin 2)) := by
  intro hf
  obtain ⟨e⟩ := hf.nonempty_homeomorph_euclideanTorus
  have : PathConnectedSpace (ℤ → Fin 2) := e.symm.pathConnectedSpace
  let U : Set (ℤ → Fin 2) := {x | x 0 = 0}
  have hU_clopen : IsClopen U := by
    have hpre : U = (fun x : ℤ → Fin 2 ↦ x 0) ⁻¹' ({0} : Set (Fin 2)) := rfl
    rw [hpre]
    exact ⟨(isClosed_discrete _).preimage (continuous_apply 0),
      (isOpen_discrete _).preimage (continuous_apply 0)⟩
  rcases isClopen_iff.mp hU_clopen with hempty | huniv
  · have hmem : (fun _ : ℤ ↦ (0 : Fin 2)) ∈ U := rfl
    rw [hempty] at hmem
    exact hmem
  · have hmem : (fun _ : ℤ ↦ (1 : Fin 2)) ∈ U := huniv ▸ Set.mem_univ _
    exact (by decide : (1 : Fin 2) ≠ 0) hmem

section ShiftSharpness

attribute [local instance] twoSidedShiftMetricSpace

/-- Toral-domain sharpness for Franks–Manning–Hiraide classification: equipped with
`Dynamics.twoSidedShiftMetricSpace (Fin 2)`, the bilateral full shift `twoSidedShift (Fin 2)` on
the compact Cantor space `ℤ → Fin 2` is topological Anosov, yet is not conjugate to any linear
Anosov toral automorphism in any dimension `n : ℕ`. -/
theorem sharpness_franks_manning_hiraide_nonToral (n : ℕ) :
    IsTopologicalAnosov (twoSidedShift (Fin 2)) ∧
      ¬ IsConjugateToLinearAnosov n (twoSidedShift (Fin 2)) :=
  ⟨isTopologicalAnosov_twoSidedShift (Fin 2),
    not_isConjugateToLinearAnosov_twoSidedShift_fin_two n⟩

end ShiftSharpness

/-- The noncompact Euclidean linear lift of Arnold's cat map on `EuclideanSpace ℝ (Fin 2)`
satisfies codimension-one uniform local product structure in dimension $2$. -/
theorem hasCodimensionOneUniformLocalProduct_euclideanLinearHomeomorph_catMap :
    HasCodimensionOneUniformLocalProduct 2 (euclideanLinearHomeomorph abs_det_catMap) := by
  have hsplit : HasUniformLocalProductSplit 1 (2 - 1)
      (euclideanLinearHomeomorph abs_det_catMap) := by
    simpa only [finrank_catStableSubmodule, finrank_catUnstableSubmodule] using
      isEuclideanHyperbolicMatrixWith_catMap.hasGlobalProductSplit_euclideanLinearHomeomorph
        |>.hasUniformLocalProductSplit
  exact hasCodimensionOneUniformLocalProduct_iff.mpr
    ⟨by norm_num, Or.inl (hasUniformLocalProductIndex_iff.mpr ⟨by norm_num, hsplit⟩)⟩

/-- No homeomorphism of a simply connected topological space `M` admits a codimension-one
global-product cover of rank `n ≥ 2`. -/
theorem not_admitsCodimensionOneGlobalProductCover_of_simplyConnectedSpace {n : ℕ} (hn : 2 ≤ n)
    {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M] (f : M ≃ₜ M) :
    ¬ AdmitsCodimensionOneGlobalProductCover n f := by
  intro hf
  obtain ⟨r, -, -, X, mX, hneX, P, ftilde, hP, -, hglob, ⟨edeck⟩⟩ :=
    admitsCodimensionOneGlobalProductCover_iff.mp hf
  let : MetricSpace X := mX
  have : Nonempty X := hneX
  have hsurj : Function.Surjective P := IsCoveringMap.surjective hP
  have hU := hglob.isUniversalCoveringMap hP hsurj
  have hfg : TopologicalSpace.HasFreeAbelianFundamentalGroup n M :=
    hU.hasFreeAbelianFundamentalGroup_iff.mpr ⟨edeck⟩
  exact not_hasFreeAbelianFundamentalGroup_of_simplyConnectedSpace (by omega) hfg

/-- The noncompact Euclidean linear lift of Arnold's cat map on `EuclideanSpace ℝ (Fin 2)` does not
admit a codimension-one global-product cover of rank $2$. -/
theorem not_admitsCodimensionOneGlobalProductCover_euclideanLinearHomeomorph_catMap :
    ¬ AdmitsCodimensionOneGlobalProductCover 2 (euclideanLinearHomeomorph abs_det_catMap) :=
  not_admitsCodimensionOneGlobalProductCover_of_simplyConnectedSpace le_rfl _

/-- Compactness sharpness for Franks–Newhouse–Hiraide global-product cover existence: the linear
cat map on noncompact `EuclideanSpace ℝ (Fin 2)` has codimension-one uniform local product
structure in dimension $2$, yet admits no codimension-one global-product cover of rank $2$. -/
theorem sharpness_franks_newhouse_hiraide_nonCompact :
    HasCodimensionOneUniformLocalProduct 2 (euclideanLinearHomeomorph abs_det_catMap) ∧
      ¬ AdmitsCodimensionOneGlobalProductCover 2 (euclideanLinearHomeomorph abs_det_catMap) :=
  ⟨hasCodimensionOneUniformLocalProduct_euclideanLinearHomeomorph_catMap,
    not_admitsCodimensionOneGlobalProductCover_euclideanLinearHomeomorph_catMap⟩

/-- No simply connected topological space `M` is homeomorphic to `EuclideanTorus n` for `1 ≤ n`. -/
theorem not_nonempty_homeomorph_euclideanTorus_of_simplyConnectedSpace {n : ℕ} (hn : 1 ≤ n)
    {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M] :
    ¬ Nonempty (M ≃ₜ EuclideanTorus n) :=
  fun ⟨e⟩ ↦ not_hasFreeAbelianFundamentalGroup_of_simplyConnectedSpace hn
    ((hasFreeAbelianFundamentalGroup_euclideanTorus n).of_homeomorph e.symm)

/-- Fundamental-group sharpness for aspherical toral rigidity: for every `n ≥ 2`, the compact
connected unit $n$-sphere $S^n \subset E_{n+1}$ is not homeomorphic to `EuclideanTorus n`. -/
theorem not_nonempty_homeomorph_euclideanTorus_sphere {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ EuclideanTorus n) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := n) hn
  exact not_nonempty_homeomorph_euclideanTorus_of_simplyConnectedSpace (by omega)

/-- For every `n ≥ 2`, no homeomorphism of the unit $n$-sphere $S^n \subset E_{n+1}$ admits a
codimension-one global-product cover of rank `n`. -/
theorem not_admitsCodimensionOneGlobalProductCover_sphere {n : ℕ} (hn : 2 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ¬ AdmitsCodimensionOneGlobalProductCover n f := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := n) hn
  exact not_admitsCodimensionOneGlobalProductCover_of_simplyConnectedSpace hn f

/-- Fundamental-group sharpness for aspherical toral rigidity: the compact connected $2$-sphere
$S^2 \subset E_3$ is not homeomorphic to `EuclideanTorus 2`. -/
theorem not_nonempty_homeomorph_euclideanTorus_sphere_two :
    ¬ Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ EuclideanTorus 2) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  exact not_nonempty_homeomorph_euclideanTorus_of_simplyConnectedSpace (by norm_num)

/-- No homeomorphism of the unit $2$-sphere $S^2 \subset E_3$ admits a codimension-one
global-product cover of rank $2$. -/
theorem not_admitsCodimensionOneGlobalProductCover_sphere_two
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ¬ AdmitsCodimensionOneGlobalProductCover 2 f := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  exact not_admitsCodimensionOneGlobalProductCover_of_simplyConnectedSpace le_rfl f

/-- Compactness and fundamental-group sharpness: for every `1 ≤ n`, noncompact `EuclideanSpace ℝ
(Fin n)` is not homeomorphic to `EuclideanTorus n`. -/
theorem not_nonempty_homeomorph_euclideanTorus_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    ¬ Nonempty (EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanTorus n) :=
  not_nonempty_homeomorph_euclideanTorus_of_simplyConnectedSpace hn

/-- Connectedness sharpness for aspherical toral rigidity: for every `n : ℕ`, the disconnected
compact $n$-manifold `Bool × EuclideanTorus n` is not homeomorphic to `EuclideanTorus n`. -/
theorem not_nonempty_homeomorph_euclideanTorus_bool_prod (n : ℕ) :
    ¬ Nonempty (Bool × EuclideanTorus n ≃ₜ EuclideanTorus n) := by
  rintro ⟨e⟩
  have : PathConnectedSpace (Bool × EuclideanTorus n) := e.symm.pathConnectedSpace
  let U : Set (Bool × EuclideanTorus n) := Prod.fst ⁻¹' ({true} : Set Bool)
  have hU_clopen : IsClopen U :=
    ⟨(isClosed_discrete _).preimage continuous_fst, (isOpen_discrete _).preimage continuous_fst⟩
  rcases isClopen_iff.mp hU_clopen with hempty | huniv
  · have hmem : (true, (0 : EuclideanTorus n)) ∈ U := rfl
    rw [hempty] at hmem
    exact hmem
  · have hmem : (false, (0 : EuclideanTorus n)) ∈ U := huniv ▸ Set.mem_univ _
    exact Bool.false_ne_true hmem

/-- Dimension-matching sharpness: for distinct dimensions `m ≠ n`, `EuclideanTorus m` is not
homeomorphic to `EuclideanTorus n`. -/
theorem not_nonempty_homeomorph_euclideanTorus_of_ne {m n : ℕ} (hmn : m ≠ n) :
    ¬ Nonempty (EuclideanTorus m ≃ₜ EuclideanTorus n) :=
  fun ⟨e⟩ ↦ hmn
    ((hasFreeAbelianFundamentalGroup_euclideanTorus m).eq_of_hasFreeAbelianFundamentalGroup
      ((hasFreeAbelianFundamentalGroup_euclideanTorus n).of_homeomorph e.symm))

end MegatheoremSharpness

end Dynamics
