module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TorusStratumModel

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnipotentFlow
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Linear Translation-Surface Model for the Genus-$1$ Torus Stratum

This (under standard Lean axioms) companion module to
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TorusStratumModel` constructs the marked
linear-deformed translation-surface moduli model on the square Gaussian torus
`Dynamics.GaussianTorus` ($\mathbb{C} / \mathbb{Z}[i]$) parameterized by
`Dynamics.TorusPeriodCone`, laying the groundwork for
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.TorusUniformization`:

1. **Topological instances and affine invariant measure on `TorusStratum`**:
   Hausdorff separation, local compactness, and second countability of `UnitAreaTorusStratum`,
   local compactness of `{r : ℝ // 0 < r}`, and the full-support affine invariant probability
   measure witness `Dynamics.isAffineInvariantMeasure_torusStratum`.
2. **Linear-deformed torus translation structures (`Dynamics.torusTranslationStructure`)**:
   post-composing the quotient complex atlas of `GaussianTorus` with the orientation-preserving
   $\mathbb{R}$-linear equivalence associated to `p : TorusPeriodCone` yields a canonical marked
   translation structure whose real covector transforms by the period matrix of `p`.
3. **Marked diffeomorphism classification & homology loop periods**:
   two period-cone points yield marked $C^1$-diffeomorphism equivalent translation structures if and
   only if they lie in the same $\mathrm{SL}_2(\mathbb{Z})$-orbit, together with
   continuous-family regularity and period realization along the standard homology loops
   `Dynamics.torusLoop`.

## Main declarations

- `Dynamics.isAffineInvariantMeasure_torusStratum`, `Dynamics.torusPeriodMatrix`,
  `Dynamics.matRealLM`, `Dynamics.matRealCLM`, `Dynamics.matRealCLE`, `Dynamics.torusPeriodCLE`,
  `Dynamics.torusDeformedCharts`, `Dynamics.torusTranslationStructure`,
  `Dynamics.torusTranslationStructure_complexCovector`,
  `Dynamics.torusTranslationStructure_realCovector`, `Dynamics.torusLoop`,
  `Dynamics.torusTranslationStructure_pathPeriod_torusLoop`,
  `Dynamics.isMarkedDiffeoEquiv_torusTranslationStructure_iff`.
-/

@[expose] public section

noncomputable section

open Filter IsManifold MeasureTheory Set Topology
open scoped Dynamics ENNReal Manifold Matrix MatrixGroups Pointwise

namespace Dynamics

/-! ### 1. Topological instances on `TorusStratum` -/

section TorusStratumInstances

/-- Hausdorff separation of `Dynamics.UnitAreaTorusStratum`. -/
scoped instance instT2SpaceUnitAreaTorusStratum : T2Space UnitAreaTorusStratum := by
  have _ : IsClosed (TauCeti.Lie.integralSL2Subgroup : Set SL(2, ℝ)) := isClosed_integralSL2Subgroup
  exact QuotientGroup.instT2Space

/-- Local compactness of `Dynamics.UnitAreaTorusStratum`. -/
scoped instance instLocallyCompactSpaceUnitAreaTorusStratum :
    LocallyCompactSpace UnitAreaTorusStratum := by
  have _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  have hcl : IsClosed {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1} :=
    isClosed_eq (Continuous.matrix_det continuous_id) continuous_const
  have _ : LocallyCompactSpace SL(2, ℝ) :=
    hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace

/-- Second countability of `Dynamics.UnitAreaTorusStratum`. -/
scoped instance instSecondCountableTopologyUnitAreaTorusStratum :
    SecondCountableTopology UnitAreaTorusStratum := by
  have _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have _ : SecondCountableTopology SL(2, ℝ) :=
    TopologicalSpace.secondCountableTopology_induced SL(2, ℝ) (Matrix (Fin 2) (Fin 2) ℝ) Subtype.val
  exact QuotientGroup.isOpenQuotientMap_mk.secondCountableTopology

/-- Local compactness of `{r : ℝ // 0 < r}`. -/
scoped instance instLocallyCompactSpacePosReal : LocallyCompactSpace {r : ℝ // 0 < r} :=
  isOpen_Ioi.locallyCompactSpace

end TorusStratumInstances

/-! ### 2. Linear-deformed torus translation structures and covector formulas -/

section LinearTorusStructures

/-- Real $2 \times 2$ period matrix of a point `p : TorusPeriodCone`, with columns
`(p.1.1 0, p.1.2 0)` and `(p.1.1 1, p.1.2 1)`. -/
def torusPeriodMatrix (p : TorusPeriodCone) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then p.val.1 j else p.val.2 j

/-- Definitional formula for `Dynamics.torusPeriodMatrix`. -/
lemma torusPeriodMatrix_def (p : TorusPeriodCone) :
    torusPeriodMatrix p = Matrix.of fun i j : Fin 2 ↦ if i = 0 then p.val.1 j else p.val.2 j := rfl

/-- The determinant of `Dynamics.torusPeriodMatrix p` equals `Dynamics.torusConeArea p`. -/
@[simp] lemma torusPeriodMatrix_det (p : TorusPeriodCone) :
    (torusPeriodMatrix p).det = torusConeArea p := by
  rw [Matrix.det_fin_two]; rfl

/-- Left $\mathrm{SL}_2(\mathbb{R})$-equivariance of `Dynamics.torusPeriodMatrix`. -/
@[simp] lemma torusPeriodMatrix_sl2_smul (B : SL(2, ℝ)) (p : TorusPeriodCone) :
    torusPeriodMatrix (B • p) = B.val * torusPeriodMatrix p := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [torusPeriodMatrix, prodMatTwoRealAct_apply, HSMul.hSMul, SMul.smul]

/-- Positive-scalar equivariance of `Dynamics.torusPeriodMatrix`. -/
@[simp] lemma torusPeriodMatrix_posReal_smul (r : {r : ℝ // 0 < r}) (p : TorusPeriodCone) :
    torusPeriodMatrix (r • p) =
      ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * torusPeriodMatrix p := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [torusPeriodMatrix, Matrix.smul_apply] <;> rfl

/-- Real-linear map $\mathbb{C} \to \mathbb{C}$ induced by a real $2 \times 2$ matrix. -/
def matRealLM (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ((M 0 0 * z.re + M 0 1 * z.im : ℝ) : ℂ) +
    ((M 1 0 * z.re + M 1 1 * z.im : ℝ) : ℂ) * Complex.I
  map_add' z w := by apply Complex.ext <;> simp <;> ring
  map_smul' c z := by apply Complex.ext <;> simp <;> ring

/-- Real part of `Dynamics.matRealLM M z`. -/
@[simp] lemma matRealLM_re (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (matRealLM M z).re = M 0 0 * z.re + M 0 1 * z.im := by simp [matRealLM]

/-- Imaginary part of `Dynamics.matRealLM M z`. -/
@[simp] lemma matRealLM_im (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (matRealLM M z).im = M 1 0 * z.re + M 1 1 * z.im := by simp [matRealLM]

/-- Continuous $\mathbb{R}$-linear map $\mathbb{C} \to \mathbb{C}$ induced by a real
$2 \times 2$ matrix. -/
def matRealCLM (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ →L[ℝ] ℂ :=
  (matRealLM M).toContinuousLinearMap

/-- Definitional formula for `Dynamics.matRealCLM`. -/
lemma matRealCLM_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matRealCLM M = (matRealLM M).toContinuousLinearMap := rfl

/-- Real part of `Dynamics.matRealCLM M z`. -/
@[simp] lemma matRealCLM_re (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (matRealCLM M z).re = M 0 0 * z.re + M 0 1 * z.im := by simp [matRealCLM, matRealLM]

/-- Imaginary part of `Dynamics.matRealCLM M z`. -/
@[simp] lemma matRealCLM_im (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (matRealCLM M z).im = M 1 0 * z.re + M 1 1 * z.im := by simp [matRealCLM, matRealLM]

/-- Coordinate-vector formula for `Dynamics.matRealCLM M z`. -/
lemma matRealCLM_vec (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    ![(matRealCLM M z).re, (matRealCLM M z).im] = M.mulVec ![z.re, z.im] := by
  ext i; fin_cases i <;>
    simp [matRealCLM_re, matRealCLM_im, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma matRealCLM_one : matRealCLM 1 = ContinuousLinearMap.id ℝ ℂ := by
  ext z : 1; apply Complex.ext <;> simp [matRealCLM_re, matRealCLM_im]

private lemma matRealCLM_mul (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    matRealCLM (M₁ * M₂) = (matRealCLM M₁).comp (matRealCLM M₂) := by
  ext z : 1; apply Complex.ext <;>
    simp [matRealCLM_re, matRealCLM_im, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Continuous $\mathbb{R}$-linear equivalence $\mathbb{C} \simeq_{\mathbb{R}} \mathbb{C}$
induced by an invertible real $2 \times 2$ matrix. -/
def matRealCLE (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := matRealLM M, invFun := matRealLM M⁻¹
      left_inv := fun z ↦ by
        change (matRealCLM M⁻¹).comp (matRealCLM M) z = z
        rw [← matRealCLM_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),
          matRealCLM_one]; rfl
      right_inv := fun z ↦ by
        change (matRealCLM M).comp (matRealCLM M⁻¹) z = z
        rw [← matRealCLM_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
          matRealCLM_one]; rfl }

/-- Evaluation formula for `Dynamics.matRealCLE`. -/
lemma matRealCLE_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) (z : ℂ) :
    matRealCLE M hM z = matRealCLM M z := rfl

/-- Inverse evaluation formula for `Dynamics.matRealCLE`. -/
lemma matRealCLE_symm_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) (z : ℂ) :
    (matRealCLE M hM).symm z = matRealCLM M⁻¹ z := rfl

/-- Real part of `Dynamics.matRealCLE M hM z`. -/
@[simp] lemma matRealCLE_re (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) (z : ℂ) :
    (matRealCLE M hM z).re = M 0 0 * z.re + M 0 1 * z.im := matRealCLM_re M z

/-- Imaginary part of `Dynamics.matRealCLE M hM z`. -/
@[simp] lemma matRealCLE_im (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0) (z : ℂ) :
    (matRealCLE M hM z).im = M 1 0 * z.re + M 1 1 * z.im := matRealCLM_im M z

/-- Orientation-preserving $\mathbb{R}$-linear equivalence $\mathbb{C} \simeq_{\mathbb{R}}
\mathbb{C}$ associated to `p : TorusPeriodCone`. -/
def torusPeriodCLE (p : TorusPeriodCone) : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := matRealLM (torusPeriodMatrix p)
      invFun := matRealLM (torusPeriodMatrix p)⁻¹
      left_inv := fun z ↦ by
        have hM : (torusPeriodMatrix p).det ≠ 0 := by
            rw [torusPeriodMatrix_det]; exact p.property.ne'
        change (matRealCLM (torusPeriodMatrix p)⁻¹).comp (matRealCLM (torusPeriodMatrix p)) z = z
        rw [← matRealCLM_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),
          matRealCLM_one]; rfl
      right_inv := fun z ↦ by
        have hM : (torusPeriodMatrix p).det ≠ 0 := by
            rw [torusPeriodMatrix_det]; exact p.property.ne'
        change (matRealCLM (torusPeriodMatrix p)).comp (matRealCLM (torusPeriodMatrix p)⁻¹) z = z
        rw [← matRealCLM_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
          matRealCLM_one]; rfl }

/-- Real part of `Dynamics.torusPeriodCLE p z`. -/
@[simp] lemma torusPeriodCLE_re (p : TorusPeriodCone) (z : ℂ) :
    (torusPeriodCLE p z).re = p.val.1 0 * z.re + p.val.1 1 * z.im := by
  change (matRealCLM (torusPeriodMatrix p) z).re = _
  simp [torusPeriodMatrix]

/-- Imaginary part of `Dynamics.torusPeriodCLE p z`. -/
@[simp] lemma torusPeriodCLE_im (p : TorusPeriodCone) (z : ℂ) :
    (torusPeriodCLE p z).im = p.val.2 0 * z.re + p.val.2 1 * z.im := by
  change (matRealCLM (torusPeriodMatrix p) z).im = _
  simp [torusPeriodMatrix]

/-- Action formula for `Dynamics.torusPeriodCLE`. -/
lemma torusPeriodCLE_apply (p : TorusPeriodCone) (z : ℂ) :
    torusPeriodCLE p z = matRealCLM (torusPeriodMatrix p) z := rfl

/-- Inverse action formula for `Dynamics.torusPeriodCLE`. -/
lemma torusPeriodCLE_symm_apply (p : TorusPeriodCone) (z : ℂ) :
    (torusPeriodCLE p).symm z = matRealCLM (torusPeriodMatrix p)⁻¹ z := rfl

/-- Complex charted space on `Dynamics.GaussianTorus` obtained by post-composing every quotient
chart with an $\mathbb{R}$-linear homeomorphism `L : ℂ ≃L[ℝ] ℂ`. -/
@[instance_reducible]
def torusDeformedCharts (L : ℂ ≃L[ℝ] ℂ) : ChartedSpace ℂ GaussianTorus where
  atlas := (fun c : OpenPartialHomeomorph GaussianTorus ℂ ↦ c.transHomeomorph L.toHomeomorph) ''
    atlas ℂ GaussianTorus
  chartAt x := (chartAt ℂ x).transHomeomorph L.toHomeomorph
  mem_chart_source x := mem_chart_source ℂ x
  chart_mem_atlas x := ⟨chartAt ℂ x, chart_mem_atlas ℂ x, rfl⟩

/-- Atlas formula for `Dynamics.torusDeformedCharts`. -/
@[simp] lemma torusDeformedCharts_atlas (L : ℂ ≃L[ℝ] ℂ) :
    (torusDeformedCharts L).atlas =
      (fun c : OpenPartialHomeomorph GaussianTorus ℂ ↦ c.transHomeomorph L.toHomeomorph) ''
        atlas ℂ GaussianTorus := rfl

/-- Chart evaluation formula for `Dynamics.torusDeformedCharts`. -/
@[simp] lemma torusDeformedCharts_chartAt (L : ℂ ≃L[ℝ] ℂ) (x : GaussianTorus) :
    (torusDeformedCharts L).chartAt x = (chartAt ℂ x).transHomeomorph L.toHomeomorph := rfl

private lemma eventually_eq_const_of_mem_gaussianLattice {f : ℂ → ℂ} {w : ℂ}
    (hf : ContinuousAt f w) (hmem : ∀ᶠ u in 𝓝 w, f u ∈ gaussianLattice) :
    ∃ l : ℂ, l ∈ gaussianLattice ∧ f =ᶠ[𝓝 w] fun _ ↦ l := by
  have hdisc : IsDiscrete (gaussianLattice : Set ℂ) :=
    isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology gaussianLattice))
  obtain ⟨U, hU_open, hU_eq⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.mp hdisc (f w) hmem.self_of_nhds
  refine ⟨f w, hmem.self_of_nhds, ?_⟩
  filter_upwards [hf.preimage_mem_nhds (hU_open.mem_nhds
    (show f w ∈ U ∩ (gaussianLattice : Set ℂ) from hU_eq.symm ▸ rfl).1), hmem] with u huU huL
  exact Set.mem_singleton_iff.mp (hU_eq ▸ ⟨huU, huL⟩)

private lemma chart_trans_eventually_add_const
    {c₁ c₂ : OpenPartialHomeomorph GaussianTorus ℂ}
    (hc₁ : c₁ ∈ atlas ℂ GaussianTorus) (hc₂ : c₂ ∈ atlas ℂ GaussianTorus)
    {w : ℂ} (hw : w ∈ (c₁.symm.trans c₂).source) :
    ∃ l : ℂ, l ∈ gaussianLattice ∧ (c₂ ∘ c₁.symm) =ᶠ[𝓝 w] fun u : ℂ ↦ u + l := by
  obtain ⟨_, h1⟩ := TauCeti.exists_symm_eq_addQuotientMk_of_mem_atlas_addQuotient hc₁
  obtain ⟨_, h2⟩ := TauCeti.exists_symm_eq_addQuotientMk_of_mem_atlas_addQuotient hc₂
  have hmem : ∀ᶠ u in 𝓝 w, c₂ (c₁.symm u) - u ∈ gaussianLattice := by
    filter_upwards [c₁.open_target.mem_nhds hw.1,
      (c₁.continuousAt_symm hw.1).preimage_mem_nhds (c₂.open_source.mem_nhds hw.2)] with u hu1 hu2
    have hs1 : c₁.symm u = Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) u := (h1 u hu1).2
    have hs2 : c₂.symm (c₂ (c₁.symm u)) =
        Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) (c₂ (c₁.symm u)) :=
      (h2 _ (c₂.map_source hu2)).2
    rw [← gaussianLattice.orbitRelQuotient_mk_eq_mk_iff, ← hs1, ← hs2, c₂.left_inv hu2]
  obtain ⟨l, hl, hev⟩ := eventually_eq_const_of_mem_gaussianLattice
    (((c₂.continuousAt hw.2).comp (c₁.continuousAt_symm hw.1)).sub continuousAt_id) hmem
  exact ⟨l, hl, hev.mono fun u hu ↦ by
    change c₂ (c₁.symm u) - u = l at hu; change c₂ (c₁.symm u) = u + l; linear_combination hu⟩

/-- On a neighborhood of `z : ℂ`, every quotient chart of `GaussianTorus` composed with the
covering projection agrees with translation by a lattice vector in `gaussianLattice`. -/
lemma chart_comp_torusProj_eventually_add_const
    {c : OpenPartialHomeomorph GaussianTorus ℂ} (hc : c ∈ atlas ℂ GaussianTorus)
    {z : ℂ} (hz : Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) z ∈ c.source) :
    ∃ l : ℂ, l ∈ gaussianLattice ∧
      (c ∘ Quotient.mk (AddAction.orbitRel gaussianLattice ℂ)) =ᶠ[𝓝 z] fun u : ℂ ↦ u + l := by
  obtain ⟨_, hc_symm⟩ := TauCeti.exists_symm_eq_addQuotientMk_of_mem_atlas_addQuotient hc
  have hmem : ∀ᶠ u in 𝓝 z,
      c (Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) u) - u ∈ gaussianLattice := by
    filter_upwards [continuous_quotient_mk'.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds hz)] with u hu
    have hs : c.symm (c (Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) u)) =
        Quotient.mk (AddAction.orbitRel gaussianLattice ℂ)
          (c (Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) u)) :=
      (hc_symm _ (c.map_source hu)).2
    rw [← gaussianLattice.orbitRelQuotient_mk_eq_mk_iff, ← hs]
    exact c.left_inv hu
  obtain ⟨l, hl, hev⟩ := eventually_eq_const_of_mem_gaussianLattice
    (((c.continuousAt hz).comp continuous_quotient_mk'.continuousAt).sub continuousAt_id) hmem
  exact ⟨l, hl, hev.mono fun u hu ↦ by
    change c (Quotient.mk _ u) - u = l at hu; change c (Quotient.mk _ u) = u + l
    linear_combination hu⟩

private lemma torusDeformedCharts_isManifold (L : ℂ ≃L[ℝ] ℂ) :
    @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 GaussianTorus _ (torusDeformedCharts L) := by
  have hside (a b : OpenPartialHomeomorph GaussianTorus ℂ)
      (ha : a ∈ atlas ℂ GaussianTorus) (hb : b ∈ atlas ℂ GaussianTorus) :
      ContDiffOn ℂ 1 ((a.transHomeomorph L.toHomeomorph).symm.trans
        (b.transHomeomorph L.toHomeomorph))
        ((a.transHomeomorph L.toHomeomorph).symm.trans
          (b.transHomeomorph L.toHomeomorph)).source := fun w hw ↦ by
    obtain ⟨l, -, hev⟩ := chart_trans_eventually_add_const ha hb
      (by simpa [OpenPartialHomeomorph.transHomeomorph] using hw)
    have hevL : ((a.transHomeomorph L.toHomeomorph).symm.trans
        (b.transHomeomorph L.toHomeomorph)) =ᶠ[𝓝 w] fun u : ℂ ↦ u + L l := by
      filter_upwards [L.symm.continuous.continuousAt.tendsto.eventually hev] with u hu
      change L (b (a.symm (L.symm u))) = u + L l
      change b (a.symm (L.symm u)) = L.symm u + l at hu
      rw [hu, map_add, L.apply_symm_apply]
    exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hevL).contDiffWithinAt
  let _ : ChartedSpace ℂ GaussianTorus := torusDeformedCharts L
  refine { compatible := ?_ }
  rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  exact ⟨by simpa using hside c₁ c₂ hc₁ hc₂, by simpa using hside c₂ c₁ hc₂ hc₁⟩

private lemma torusDeformedCharts_contMDiff_id_to (L : ℂ ≃L[ℝ] ℂ) :
    @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _
      (torusDeformedCharts L) 1 id := fun x ↦ by
  rw [@contMDiffAt_iff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _
    (torusDeformedCharts L) 1 id x]
  refine ⟨continuousAt_id, ?_⟩
  have hev : (fun u : ℂ ↦ L (chartAt ℂ x ((chartAt ℂ x).symm u))) =ᶠ[𝓝 (chartAt ℂ x x)] L := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with u hu
    rw [(chartAt ℂ x).right_inv hu]
  exact (L.contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma torusDeformedCharts_contMDiff_id_from (L : ℂ ≃L[ℝ] ℂ) :
    @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _ (torusDeformedCharts L) ℂ _ _ ℂ _ 𝓘(ℝ, ℂ)
      GaussianTorus _ _ 1 id := fun x ↦ by
  rw [@contMDiffAt_iff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _ (torusDeformedCharts L) ℂ _ _ ℂ _
    𝓘(ℝ, ℂ) GaussianTorus _ _ 1 id x]
  refine ⟨continuousAt_id, ?_⟩
  have hev : (fun u : ℂ ↦ chartAt ℂ x ((chartAt ℂ x).symm (L.symm u))) =ᶠ[𝓝 (L (chartAt ℂ x x))]
      L.symm := by
    filter_upwards [L.symm.continuous.continuousAt.preimage_mem_nhds
      ((chartAt ℂ x).open_target.mem_nhds
        (by simp [(chartAt ℂ x).map_source (mem_chart_source ℂ x)]))] with u hu
    rw [(chartAt ℂ x).right_inv hu]
  exact (L.symm.contDiff.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma torusDeformedCharts_deriv_trans (L : ℂ ≃L[ℝ] ℂ)
    {e e' : OpenPartialHomeomorph GaussianTorus ℂ}
    (he : e ∈ (torusDeformedCharts L).atlas) (he' : e' ∈ (torusDeformedCharts L).atlas)
    {y : GaussianTorus} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    deriv (e ∘ e'.symm) (e' y) = 1 := by
  obtain ⟨c₁, hc₁, rfl⟩ := he; obtain ⟨c₂, hc₂, rfl⟩ := he'
  obtain ⟨l, -, hev⟩ := chart_trans_eventually_add_const hc₂ hc₁
    ⟨c₂.map_source hy', by simpa [c₂.left_inv hy'] using hy⟩
  have hevL : ((c₁.transHomeomorph L.toHomeomorph) ∘
      (c₂.transHomeomorph L.toHomeomorph).symm) =ᶠ[𝓝 (L (c₂ y))] fun u : ℂ ↦ u + L l := by
    filter_upwards [L.symm.continuous.continuousAt.tendsto.eventually
      (show (c₁ ∘ c₂.symm) =ᶠ[𝓝 (L.symm (L (c₂ y)))] fun w ↦ w + l by
        simpa [L.symm_apply_apply] using hev)] with u hu
    change L (c₁ (c₂.symm (L.symm u))) = u + L l
    change c₁ (c₂.symm (L.symm u)) = L.symm u + l at hu
    rw [hu, map_add, L.apply_symm_apply]
  change deriv ((c₁.transHomeomorph L.toHomeomorph) ∘
    (c₂.transHomeomorph L.toHomeomorph).symm) (L (c₂ y)) = 1
  rw [hevL.deriv_eq, deriv_add_const, deriv_id'']

private lemma torusDeformedCharts_dz_coeff_eventually (L : ℂ ≃L[ℝ] ℂ) (x : GaussianTorus) :
    let _ : ChartedSpace ℂ GaussianTorus := torusDeformedCharts L
    let _ : IsManifold 𝓘(ℂ) 1 GaussianTorus := torusDeformedCharts_isManifold L
    let ω : TauCeti.RiemannSurface.OneForm GaussianTorus := fun y ↦ mvfderiv 𝓘(ℂ) (chartAt ℂ y) y
    ω.coeff (chartAt ℂ x) =ᶠ[𝓝 (chartAt ℂ x x)] fun _ ↦ (1 : ℂ) := by
  let _ : ChartedSpace ℂ GaussianTorus := torusDeformedCharts L
  let _ : IsManifold 𝓘(ℂ) 1 GaussianTorus := torusDeformedCharts_isManifold L
  let ω : TauCeti.RiemannSurface.OneForm GaussianTorus := fun y ↦ mvfderiv 𝓘(ℂ) (chartAt ℂ y) y
  let e := chartAt ℂ x
  have he : e ∈ atlas ℂ GaussianTorus := chart_mem_atlas ℂ x
  have he_max : e ∈ maximalAtlas 𝓘(ℂ) 1 GaussianTorus := subset_maximalAtlas (I := 𝓘(ℂ)) (n := 1) he
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ x))] with z hz
  have hy_src : e.symm z ∈ e.source := e.map_target hz
  have hc := (TauCeti.RiemannSurface.OneForm.coeff_eq_iff ω he_max hy_src (c := 1)).mpr <| by
    rw [one_smul]; symm
    change mvfderiv 𝓘(ℂ) (chartAt ℂ (e.symm z)) (e.symm z) = mvfderiv 𝓘(ℂ) e (e.symm z)
    rw [TauCeti.RiemannSurface.OneForm.mvfderiv_eq_deriv_smul he_max hy_src,
      torusDeformedCharts_deriv_trans L (chart_mem_atlas ℂ (e.symm z)) he
        (mem_chart_source ℂ (e.symm z)) hy_src, one_smul]
  rwa [e.right_inv hz] at hc

/-- Linear-deformed marked translation structure on `Dynamics.GaussianTorus` associated to a point
`p : Dynamics.TorusPeriodCone`, obtained by post-composing the quotient complex atlas with
`Dynamics.torusPeriodCLE p` and equipping it with the invariant holomorphic $1$-form $dz$. -/
def torusTranslationStructure (p : TorusPeriodCone) :
    TranslationStructure GaussianTorus
      (fun _ : Fin 1 ↦ Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) (0 : ℂ))
      (![0] : Fin 1 → ℕ) where
  complexCharts := torusDeformedCharts (torusPeriodCLE p)
  isRiemannSurface := by exact torusDeformedCharts_isManifold (torusPeriodCLE p)
  contMDiff_id_toComplex := by exact torusDeformedCharts_contMDiff_id_to (torusPeriodCLE p)
  contMDiff_id_fromComplex := by exact torusDeformedCharts_contMDiff_id_from (torusPeriodCLE p)
  ω := fun x ↦
    @mvfderiv ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) GaussianTorus _ (torusDeformedCharts (torusPeriodCLE p)) ℂ _ _
      (@chartAt ℂ _ GaussianTorus _ (torusDeformedCharts (torusPeriodCLE p)) x) x
  holomorphic := fun x ↦ by
    let _ : ChartedSpace ℂ GaussianTorus := torusDeformedCharts (torusPeriodCLE p)
    let _ : IsManifold 𝓘(ℂ) 1 GaussianTorus := torusDeformedCharts_isManifold (torusPeriodCLE p)
    rw [TauCeti.RiemannSurface.OneForm.holomorphicAt_def]
    exact analyticAt_const.congr (torusDeformedCharts_dz_coeff_eventually (torusPeriodCLE p) x).symm
  ne_zero := by
    let _ : ChartedSpace ℂ GaussianTorus := torusDeformedCharts (torusPeriodCLE p)
    let _ : IsManifold 𝓘(ℂ) 1 GaussianTorus := torusDeformedCharts_isManifold (torusPeriodCLE p)
    exact ⟨Quotient.mk _ (0 : ℂ), TauCeti.RiemannSurface.OneForm.mvfderiv_ne_zero
      (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) _) (mem_chart_source ℂ _)⟩
  divisor_eq := by
    let _ : ChartedSpace ℂ GaussianTorus := torusDeformedCharts (torusPeriodCLE p)
    let _ : IsManifold 𝓘(ℂ) 1 GaussianTorus := torusDeformedCharts_isManifold (torusPeriodCLE p)
    let ω : TauCeti.RiemannSurface.OneForm GaussianTorus := fun y ↦ mvfderiv 𝓘(ℂ) (chartAt ℂ y) y
    have hhol : ∀ y, ω.HolomorphicAt y := fun y ↦ by
      rw [TauCeti.RiemannSurface.OneForm.holomorphicAt_def]
      exact analyticAt_const.congr
        (torusDeformedCharts_dz_coeff_eventually (torusPeriodCLE p) y).symm
    have hdiv : ω.divisor = 0 := TauCeti.AlgebraicGeometry.WeilDivisor.ext fun x ↦ by
      rw [TauCeti.RiemannSurface.OneForm.coeff_divisor (fun y ↦ (hhol y).meromorphicAt) x]
      have hord : ω.order x = 0 := by
        rw [TauCeti.RiemannSurface.OneForm.order_def,
          meromorphicOrderAt_congr
            ((torusDeformedCharts_dz_coeff_eventually (torusPeriodCLE p) x).filter_mono
              nhdsWithin_le_nhds),
          (analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_eq,
          (analyticOrderAt_eq_zero (f := fun _ : ℂ ↦ (1 : ℂ))).mpr (Or.inr one_ne_zero)]; rfl
      rw [hord]; simp
    change ω.divisor = _; rw [hdiv]; simp

private lemma mvfderiv_chartAt_apply {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) 1 S] (x : S) (v : TangentSpace 𝓘(ℂ) x) :
    mvfderiv 𝓘(ℂ) (chartAt ℂ x) x v = tangentSpaceCastModel 𝓘(ℂ) x v := by
  have hev : ((chartAt ℂ x : S → ℂ) ∘ (chartAt ℂ x).symm) =ᶠ[𝓝 (chartAt ℂ x x)] id := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with u hu
    exact (chartAt ℂ x).right_inv hu
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ x) x :=
    (contMDiffAt_of_mem_maximalAtlas (n := (1 : WithTop ℕ∞)) (chart_mem_maximalAtlas x)
      (mem_chart_source ℂ x)).mdifferentiableAt one_ne_zero
  simp [mvfderiv, mfderiv, hmd, hev.deriv_eq, NormedSpace.fromTangentSpace]

/-- Exact complex covector formula for `Dynamics.torusTranslationStructure`. -/
@[simp] theorem torusTranslationStructure_complexCovector (p : TorusPeriodCone) (x : GaussianTorus)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (torusTranslationStructure p).complexCovector x v =
      torusPeriodCLE p (tangentSpaceCastModel 𝓘(ℝ, ℂ) x v) := by
  rw [TranslationStructure.complexCovector_def]
  change (@mvfderiv ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) GaussianTorus _
      (torusDeformedCharts (torusPeriodCLE p)) ℂ _ _
      (@chartAt ℂ _ GaussianTorus _ (torusDeformedCharts (torusPeriodCLE p)) x) x)
    ((@tangentSpaceCastModel ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) GaussianTorus _
      (torusDeformedCharts (torusPeriodCLE p)) x).symm
      ((@tangentSpaceCastModel ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _
        (torusDeformedCharts (torusPeriodCLE p)) x)
        (@mfderiv ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _
          (torusDeformedCharts (torusPeriodCLE p)) id x v))) =
    torusPeriodCLE p (tangentSpaceCastModel 𝓘(ℝ, ℂ) x v)
  have hm := torusDeformedCharts_isManifold (torusPeriodCLE p)
  rw [@mvfderiv_chartAt_apply GaussianTorus _ (torusDeformedCharts (torusPeriodCLE p)) hm x,
    ContinuousLinearEquiv.apply_symm_apply]
  have hmd : @MDifferentiableAt ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) GaussianTorus _ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ)
      GaussianTorus _ (torusDeformedCharts (torusPeriodCLE p)) id x :=
    @ContMDiffAt.mdifferentiableAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (torusDeformedCharts (torusPeriodCLE p)) _ _ _
      (torusDeformedCharts_contMDiff_id_to (torusPeriodCLE p) x) one_ne_zero
  have hev : (fun u : ℂ ↦ torusPeriodCLE p (chartAt ℂ x ((chartAt ℂ x).symm u))) =ᶠ[
      𝓝 (chartAt ℂ x x)] torusPeriodCLE p := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with u hu
    rw [(chartAt ℂ x).right_inv hu]
  simp only [mfderiv, hmd, ↓reduceIte]
  change (fderivWithin ℝ (fun u : ℂ ↦ torusPeriodCLE p (chartAt ℂ x ((chartAt ℂ x).symm u)))
      (range (𝓘(ℝ, ℂ) : ℂ → ℂ)) (chartAt ℂ x x)) (tangentSpaceCastModel 𝓘(ℝ, ℂ) x v) =
    torusPeriodCLE p (tangentSpaceCastModel 𝓘(ℝ, ℂ) x v)
  rw [show range (𝓘(ℝ, ℂ) : ℂ → ℂ) = Set.univ from Set.range_id, fderivWithin_univ,
    hev.fderiv_eq, (torusPeriodCLE p).fderiv]; rfl

/-- Exact real covector formula for `Dynamics.torusTranslationStructure`. -/
@[simp] theorem torusTranslationStructure_realCovector (p : TorusPeriodCone) (x : GaussianTorus)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (torusTranslationStructure p).realCovector x v =
      (torusPeriodMatrix p).mulVec ![(tangentSpaceCastModel 𝓘(ℝ, ℂ) x v).re,
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) x v).im] := by
  rw [TranslationStructure.realCovector_def, torusTranslationStructure_complexCovector,
    torusPeriodCLE_apply]
  exact matRealCLM_vec (torusPeriodMatrix p) (tangentSpaceCastModel 𝓘(ℝ, ℂ) x v)

end LinearTorusStructures

/-! ### 3. $\mathrm{SL}_2(\mathbb{Z})$ classification, equivariance, and period-chart realization -/

section TorusClassificationAndCharts

/-- Covering projection $\mathbb{C} \to \mathbb{C} / \mathbb{Z}[i]$ onto
`Dynamics.GaussianTorus`. -/
abbrev torusProj : ℂ → GaussianTorus :=
  Quotient.mk (AddAction.orbitRel gaussianLattice ℂ)

/-- Characterization of membership in `Dynamics.gaussianLattice` as integer Gaussian
combinations. -/
lemma mem_gaussianLattice_iff {z : ℂ} :
    z ∈ gaussianLattice ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * Complex.I := by
  constructor
  · intro hz
    refine Submodule.span_induction (p := fun w _ ↦ ∃ m n : ℤ, w = (m : ℂ) + (n : ℂ) * Complex.I)
      ?_ ⟨0, 0, by simp⟩ ?_ ?_ hz
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, 0, by simp [Complex.basisOneI]⟩
      · exact ⟨0, 1, by simp [Complex.basisOneI]⟩
    · rintro x y - - ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
      exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; ring⟩
    · rintro a x - ⟨m, n, rfl⟩
      exact ⟨a * m, a * n, by simp only [zsmul_eq_mul]; push_cast; ring⟩
  · rintro ⟨m, n, rfl⟩
    have h1 : (1 : ℂ) ∈ gaussianLattice :=
      Submodule.subset_span ⟨0, by simp [Complex.basisOneI]⟩
    have hI : Complex.I ∈ gaussianLattice :=
      Submodule.subset_span ⟨1, by simp [Complex.basisOneI]⟩
    simpa [zsmul_eq_mul] using
      gaussianLattice.add_mem (gaussianLattice.smul_mem m h1) (gaussianLattice.smul_mem n hI)

/-- Smoothness ($C^1$) of the covering projection `Dynamics.torusProj`. -/
lemma contMDiff_torusProj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 torusProj :=
  (TauCeti.isLocalDiffeomorph_addQuotientMk (G := gaussianLattice) (M := ℂ)
    (I := 𝓘(ℝ, ℂ)) (n := (1 : WithTop ℕ∞))).contMDiff

/-- The differential of `Dynamics.torusProj` is the identity in quotient-chart tangent
coordinates. -/
lemma tangentSpaceCastModel_mfderiv_torusProj (z w : ℂ) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (torusProj z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj z ((NormedSpace.fromTangentSpace z).symm w)) = w := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj z :=
    (contMDiff_torusProj z).mdifferentiableAt one_ne_zero
  obtain ⟨l, -, hev⟩ := chart_comp_torusProj_eventually_add_const
    (chart_mem_atlas ℂ (torusProj z)) (mem_chart_source ℂ (torusProj z))
  simp only [mfderiv, hmd, ↓reduceIte, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    NormedSpace.fromTangentSpace, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    writtenInExtChartAt, extChartAt_self_apply, Function.comp_def, extChartAt_coe, id_eq]
  change (fderiv ℝ (chartAt ℂ (torusProj z) ∘ torusProj) z) w = w
  rw [hev.fderiv_eq, fderiv_add_const, fderiv_fun_id]
  rfl

private lemma torusTranslationStructure_complexCovector_torusProj (p : TorusPeriodCone) (z w : ℂ) :
    (torusTranslationStructure p).complexCovector (torusProj z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj z ((NormedSpace.fromTangentSpace z).symm w)) =
      torusPeriodCLE p w := by
  rw [torusTranslationStructure_complexCovector, tangentSpaceCastModel_mfderiv_torusProj]

private lemma tangentSpaceCastModel_mfderiv_chartSymm
    {c : OpenPartialHomeomorph GaussianTorus ℂ} (hc : c ∈ atlas ℂ GaussianTorus)
    {z : ℂ} (hz : z ∈ c.target) (w : ℂ) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (c.symm z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z ((NormedSpace.fromTangentSpace z).symm w)) = w := by
  obtain ⟨_, hc_symm⟩ := TauCeti.exists_symm_eq_addQuotientMk_of_mem_atlas_addQuotient hc
  have hcs : c.symm z = torusProj z := (hc_symm z hz).2
  have hev : (c.symm : ℂ → GaussianTorus) =ᶠ[𝓝 z] torusProj :=
    Filter.eventually_of_mem (c.open_target.mem_nhds hz) fun u hu ↦ (hc_symm u hu).2
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z :=
    ((contMDiff_torusProj z).mdifferentiableAt one_ne_zero).congr_of_eventuallyEq hev
  have hsrc : torusProj z ∈ (chartAt ℂ (c.symm z)).source := by
    rw [← hcs]; exact mem_chart_source ℂ (c.symm z)
  obtain ⟨l, -, hcomp⟩ := chart_comp_torusProj_eventually_add_const
    (chart_mem_atlas ℂ (c.symm z)) hsrc
  have hcomp' : (chartAt ℂ (c.symm z) ∘ c.symm) =ᶠ[𝓝 z] fun u : ℂ ↦ u + l := by
    filter_upwards [hev, hcomp] with u hu1 hu2
    change chartAt ℂ (c.symm z) (c.symm u) = u + l; rw [hu1]; exact hu2
  simp only [mfderiv, hmd, ↓reduceIte, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    NormedSpace.fromTangentSpace, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    writtenInExtChartAt, extChartAt_self_apply, Function.comp_def, extChartAt_coe, id_eq]
  change (fderiv ℝ (chartAt ℂ (c.symm z) ∘ c.symm) z) w = w
  rw [hcomp'.fderiv_eq, fderiv_add_const, fderiv_fun_id]
  rfl

private lemma torusTranslationStructure_realCovector_chartSymm (p : TorusPeriodCone)
    {c : OpenPartialHomeomorph GaussianTorus ℂ} (hc : c ∈ atlas ℂ GaussianTorus)
    {z : ℂ} (hz : z ∈ c.target) (w : ℂ) :
    (torusTranslationStructure p).realCovector (c.symm z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z ((NormedSpace.fromTangentSpace z).symm w)) =
      (torusPeriodMatrix p).mulVec ![w.re, w.im] := by
  rw [torusTranslationStructure_realCovector, tangentSpaceCastModel_mfderiv_chartSymm hc hz w]

/-- Pulling back `Dynamics.torusTranslationStructure` along any continuous map into
`Dynamics.TorusPeriodCone` yields a continuous family of translation structures. -/
lemma isContinuousFamily_torusTranslationStructure {T : Type*} [TopologicalSpace T]
    {φ : T → TorusPeriodCone} (hφ : Continuous φ) :
    TranslationStructure.IsContinuousFamily (fun t ↦ torusTranslationStructure (φ t)) := by
  rw [TranslationStructure.isContinuousFamily_iff]
  intro c hc v
  refine ContinuousOn.congr ?_ fun tz htz ↦
    torusTranslationStructure_realCovector_chartSymm (φ tz.1) hc htz.2 v
  have h1 : Continuous fun tz : T × ℂ ↦ (φ tz.1).val.1 0 :=
    (continuous_apply 0).comp (continuous_fst.comp (continuous_subtypeVal.comp
      (hφ.comp continuous_fst)))
  have h2 : Continuous fun tz : T × ℂ ↦ (φ tz.1).val.1 1 :=
    (continuous_apply 1).comp (continuous_fst.comp (continuous_subtypeVal.comp
      (hφ.comp continuous_fst)))
  have h3 : Continuous fun tz : T × ℂ ↦ (φ tz.1).val.2 0 :=
    (continuous_apply 0).comp (continuous_snd.comp (continuous_subtypeVal.comp
      (hφ.comp continuous_fst)))
  have h4 : Continuous fun tz : T × ℂ ↦ (φ tz.1).val.2 1 :=
    (continuous_apply 1).comp (continuous_snd.comp (continuous_subtypeVal.comp
      (hφ.comp continuous_fst)))
  refine (continuous_pi fun i ↦ ?_).continuousOn
  fin_cases i
  · have heq : (fun tz : T × ℂ ↦ (torusPeriodMatrix (φ tz.1)).mulVec ![v.re, v.im] 0) =
        fun tz ↦ (φ tz.1).val.1 0 * v.re + (φ tz.1).val.1 1 * v.im := by
      ext tz; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, torusPeriodMatrix]
    rw [Fin.zero_eta, heq]; fun_prop
  · have heq : (fun tz : T × ℂ ↦ (torusPeriodMatrix (φ tz.1)).mulVec ![v.re, v.im] 1) =
        fun tz ↦ (φ tz.1).val.2 0 * v.re + (φ tz.1).val.2 1 * v.im := by
      ext tz; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, torusPeriodMatrix]
    rw [Fin.mk_one, heq]; fun_prop

/-- Descent soundness for maps `ℂ → ℂ` preserving `Dynamics.gaussianLattice` modulo shifts. -/
lemma descend_torusProj_sound {Φ : ℂ → ℂ}
    (hlat : ∀ z l, l ∈ gaussianLattice → Φ (z + l) - Φ z ∈ gaussianLattice)
    {z₁ z₂ : ℂ} (h : (AddAction.orbitRel gaussianLattice ℂ) z₁ z₂) :
    torusProj (Φ z₁) = torusProj (Φ z₂) := by
  obtain ⟨l, hl⟩ := h
  have hzeq : z₁ = z₂ + l.val := by change l.val + z₂ = z₁ at hl; linear_combination -hl
  rw [hzeq, gaussianLattice.orbitRelQuotient_mk_eq_mk_iff]
  exact hlat z₂ l.val l.property

/-- Smoothness ($C^1$) of a lattice-equivariant map `ℂ → ℂ` descended to
`Dynamics.GaussianTorus`. -/
lemma contMDiff_descend_torusProj {Φ : ℂ → ℂ} (hΦ : ContDiff ℝ 1 Φ)
    (hlat : ∀ z l, l ∈ gaussianLattice → Φ (z + l) - Φ z ∈ gaussianLattice) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
      (Quotient.lift (fun z : ℂ ↦ torusProj (Φ z)) (fun _ _ h ↦ descend_torusProj_sound hlat h)) :=
  fun x ↦ by
    let f : GaussianTorus → GaussianTorus :=
      Quotient.lift (fun z : ℂ ↦ torusProj (Φ z)) (fun _ _ h ↦ descend_torusProj_sound hlat h)
    let c := chartAt ℂ x
    obtain ⟨_, hc_symm⟩ := TauCeti.exists_symm_eq_addQuotientMk_of_mem_atlas_addQuotient
      (chart_mem_atlas ℂ x)
    have hev : f =ᶠ[𝓝 x] fun y ↦ torusProj (Φ (c y)) := by
      filter_upwards [c.open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
      have hy_symm : c.symm (c y) = torusProj (c y) := (hc_symm (c y) (c.map_source hy)).2
      have hy_eq : y = torusProj (c y) := by rw [← hy_symm, c.left_inv hy]
      conv_lhs => rw [hy_eq]
      rfl
    have hc_md : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c x :=
      contMDiffAt_of_mem_maximalAtlas (n := (1 : WithTop ℕ∞))
        (chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := (1 : WithTop ℕ∞)) x) (mem_chart_source ℂ x)
    exact ((contMDiff_torusProj (Φ (c x))).comp x
      (((contMDiff_iff_contDiff.mpr hΦ).contMDiffAt).comp x hc_md)).congr_of_eventuallyEq hev

/-- Descend a lattice-preserving $C^1$-diffeomorphism `Φ : ℂ ≃ₜ ℂ` to a $C^1$-diffeomorphism of
`Dynamics.GaussianTorus`. -/
def torusDiffeoOfLift (Φ : ℂ ≃ₜ ℂ)
    (hΦ : ContDiff ℝ 1 Φ) (hΦ_inv : ContDiff ℝ 1 Φ.symm)
    (hlat : ∀ z l, l ∈ gaussianLattice → Φ (z + l) - Φ z ∈ gaussianLattice)
    (hlat_inv : ∀ z l, l ∈ gaussianLattice → Φ.symm (z + l) - Φ.symm z ∈ gaussianLattice) :
    GaussianTorus ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ GaussianTorus where
  toFun := Quotient.lift (fun z : ℂ ↦ torusProj (Φ z)) (fun _ _ h ↦ descend_torusProj_sound hlat h)
  invFun := Quotient.lift (fun z : ℂ ↦ torusProj (Φ.symm z))
    (fun _ _ h ↦ descend_torusProj_sound hlat_inv h)
  left_inv x := Quotient.inductionOn x fun z ↦ by
    change torusProj (Φ.symm (Φ z)) = torusProj z; rw [Φ.symm_apply_apply]
  right_inv x := Quotient.inductionOn x fun z ↦ by
    change torusProj (Φ (Φ.symm z)) = torusProj z; rw [Φ.apply_symm_apply]
  contMDiff_toFun := contMDiff_descend_torusProj hΦ hlat
  contMDiff_invFun := contMDiff_descend_torusProj hΦ_inv hlat_inv

/-- Evaluation of `Dynamics.torusDiffeoOfLift` on a quotient coset `torusProj z`. -/
@[simp] lemma torusDiffeoOfLift_apply_torusProj (Φ : ℂ ≃ₜ ℂ)
    (hΦ : ContDiff ℝ 1 Φ) (hΦ_inv : ContDiff ℝ 1 Φ.symm)
    (hlat : ∀ z l, l ∈ gaussianLattice → Φ (z + l) - Φ z ∈ gaussianLattice)
    (hlat_inv : ∀ z l, l ∈ gaussianLattice → Φ.symm (z + l) - Φ.symm z ∈ gaussianLattice)
    (z : ℂ) :
    torusDiffeoOfLift Φ hΦ hΦ_inv hlat hlat_inv (torusProj z) = torusProj (Φ z) := rfl

/-- Inverse evaluation of `Dynamics.torusDiffeoOfLift` on a quotient coset `torusProj z`. -/
@[simp] lemma torusDiffeoOfLift_symm_apply_torusProj (Φ : ℂ ≃ₜ ℂ)
    (hΦ : ContDiff ℝ 1 Φ) (hΦ_inv : ContDiff ℝ 1 Φ.symm)
    (hlat : ∀ z l, l ∈ gaussianLattice → Φ (z + l) - Φ z ∈ gaussianLattice)
    (hlat_inv : ∀ z l, l ∈ gaussianLattice → Φ.symm (z + l) - Φ.symm z ∈ gaussianLattice)
    (z : ℂ) :
    (torusDiffeoOfLift Φ hΦ hΦ_inv hlat hlat_inv).symm (torusProj z) = torusProj (Φ.symm z) := rfl

/-- Tangent-coordinate differential formula for `Dynamics.torusDiffeoOfLift`. -/
lemma tangentSpaceCastModel_mfderiv_torusDiffeoOfLift (Φ : ℂ ≃ₜ ℂ)
    (hΦ : ContDiff ℝ 1 Φ) (hΦ_inv : ContDiff ℝ 1 Φ.symm)
    (hlat : ∀ z l, l ∈ gaussianLattice → Φ (z + l) - Φ z ∈ gaussianLattice)
    (hlat_inv : ∀ z l, l ∈ gaussianLattice → Φ.symm (z + l) - Φ.symm z ∈ gaussianLattice)
    (z w : ℂ) :
    let f := torusDiffeoOfLift Φ hΦ hΦ_inv hlat hlat_inv
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (f (torusProj z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (torusProj z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj z ((NormedSpace.fromTangentSpace z).symm w))) =
      fderiv ℝ Φ z w := by
  intro f
  have hΦ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z :=
    ((contMDiff_iff_contDiff.mpr hΦ) z).mdifferentiableAt one_ne_zero
  have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (torusProj z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj z ((NormedSpace.fromTangentSpace z).symm w)) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusProj ∘ Φ) z ((NormedSpace.fromTangentSpace z).symm w) := by
    rw [show torusProj ∘ Φ = (f : GaussianTorus → GaussianTorus) ∘ torusProj from rfl,
      mfderiv_comp_apply z ((f.contMDiff (torusProj z)).mdifferentiableAt one_ne_zero)
        ((contMDiff_torusProj z).mdifferentiableAt one_ne_zero)]
  have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusProj ∘ Φ) z ((NormedSpace.fromTangentSpace z).symm w) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj (Φ z)
        ((NormedSpace.fromTangentSpace (Φ z)).symm (fderiv ℝ Φ z w)) := by
    rw [mfderiv_comp_apply z ((contMDiff_torusProj (Φ z)).mdifferentiableAt one_ne_zero) hΦ_md]
    congr 1; simp [mfderiv, hΦ_md, NormedSpace.fromTangentSpace]
  rw [h1, h2]
  exact tangentSpaceCastModel_mfderiv_torusProj (Φ z) (fderiv ℝ Φ z w)

private lemma torusPeriodMatrix_eq_smul_posSL2 (p : TorusPeriodCone) :
    torusPeriodMatrix p =
      ((torusPeriodConeToPosSL2 p).1 : ℝ) • (torusPeriodConeToPosSL2 p).2.val := by
  have hsymm := torusPeriodConeToPosSL2.symm_apply_apply p
  have hcol (j : Fin 2) :
      p.val.1 j = (torusPeriodConeToPosSL2 p).1 * (torusPeriodConeToPosSL2 p).2.val 0 j ∧
      p.val.2 j = (torusPeriodConeToPosSL2 p).1 * (torusPeriodConeToPosSL2 p).2.val 1 j := by
    have h1 := congrArg (fun q : TorusPeriodCone ↦ q.val.1 j) hsymm
    have h2 := congrArg (fun q : TorusPeriodCone ↦ q.val.2 j) hsymm
    fin_cases j <;> exact ⟨h1.symm, h2.symm⟩
  ext i j; fin_cases i <;> [exact (hcol j).1; exact (hcol j).2]

private lemma torusPeriodConeProj_eq_iff {p₁ p₂ : TorusPeriodCone} :
    torusPeriodConeProj p₁ = torusPeriodConeProj p₂ ↔
      ∃ γ : SL(2, ℤ), torusPeriodMatrix p₂ = torusPeriodMatrix p₁ * γ.val.map Int.cast := by
  constructor
  · intro h
    have hr : (torusPeriodConeToPosSL2 p₁).1 = (torusPeriodConeToPosSL2 p₂).1 :=
      congrArg (Prod.fst : TorusStratum → _) h
    obtain ⟨γ, hγ⟩ := (TauCeti.Lie.mem_integralSL2Subgroup _).mp
      (QuotientGroup.eq.mp (congrArg (Prod.snd : TorusStratum → _) h))
    refine ⟨γ, ?_⟩
    have hg : (torusPeriodConeToPosSL2 p₂).2 = (torusPeriodConeToPosSL2 p₁).2 * (γ : SL(2, ℝ)) := by
      simpa [mul_inv_cancel_left] using (congrArg ((torusPeriodConeToPosSL2 p₁).2 * ·) hγ).symm
    rw [torusPeriodMatrix_eq_smul_posSL2 p₂, torusPeriodMatrix_eq_smul_posSL2 p₁, ← hr, hg,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul]; rfl
  · rintro ⟨γ, hγ⟩
    have hdet : torusConeArea p₂ = torusConeArea p₁ := by
      rw [← torusPeriodMatrix_det, ← torusPeriodMatrix_det, hγ, Matrix.det_mul,
        show (γ.val.map (Int.cast : ℤ → ℝ)).det = ((γ.val.det : ℤ) : ℝ) from
          (RingHom.map_det (Int.castRingHom ℝ) γ.val).symm, γ.property, Int.cast_one, mul_one]
    have hr : (torusPeriodConeToPosSL2 p₁).1 = (torusPeriodConeToPosSL2 p₂).1 :=
      Subtype.ext (by change √(torusConeArea p₁) = √(torusConeArea p₂); rw [hdet])
    refine Prod.ext hr (QuotientGroup.eq.mpr ?_)
    rw [TauCeti.Lie.mem_integralSL2Subgroup]
    refine ⟨γ, Subtype.ext ?_⟩
    have hpos : (0 : ℝ) < (torusPeriodConeToPosSL2 p₁).1 := (torusPeriodConeToPosSL2 p₁).1.property
    have hmul : (torusPeriodConeToPosSL2 p₂).2.val =
        (torusPeriodConeToPosSL2 p₁).2.val * γ.val.map Int.cast := by
      have h1 : ((torusPeriodConeToPosSL2 p₁).1 : ℝ) • (torusPeriodConeToPosSL2 p₂).2.val =
          ((torusPeriodConeToPosSL2 p₁).1 : ℝ) •
            ((torusPeriodConeToPosSL2 p₁).2.val * γ.val.map Int.cast) := by
        rw [← Matrix.smul_mul, ← torusPeriodMatrix_eq_smul_posSL2 p₁, ← hγ,
          torusPeriodMatrix_eq_smul_posSL2 p₂, ← hr]
      exact smul_right_injective _ hpos.ne' h1
    change (γ : SL(2, ℝ)).val =
      (torusPeriodConeToPosSL2 p₁).2⁻¹.val * (torusPeriodConeToPosSL2 p₂).2.val
    rw [hmul, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]; rfl

private lemma matRealCLM_int_maps_lattice (A : Matrix (Fin 2) (Fin 2) ℤ)
    {z : ℂ} (hz : z ∈ gaussianLattice) :
    matRealCLM (A.map Int.cast) z ∈ gaussianLattice := by
  obtain ⟨m, n, rfl⟩ := mem_gaussianLattice_iff.mp hz
  rw [mem_gaussianLattice_iff]
  refine ⟨A 0 0 * m + A 0 1 * n, A 1 0 * m + A 1 1 * n, ?_⟩
  apply Complex.ext <;> simp [matRealCLM_re, matRealCLM_im]

private lemma exists_int_matrix_of_maps_lattice {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hlat : ∀ l ∈ gaussianLattice, matRealCLM M l ∈ gaussianLattice) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, M = A.map Int.cast := by
  obtain ⟨a00, a10, ha0⟩ := mem_gaussianLattice_iff.mp
    (hlat 1 (mem_gaussianLattice_iff.mpr ⟨1, 0, by simp⟩))
  obtain ⟨a01, a11, ha1⟩ := mem_gaussianLattice_iff.mp
    (hlat Complex.I (mem_gaussianLattice_iff.mpr ⟨0, 1, by simp⟩))
  refine ⟨Matrix.of ![![a00, a01], ![a10, a11]], ?_⟩
  have hre0 := congrArg Complex.re ha0; have him0 := congrArg Complex.im ha0
  have hre1 := congrArg Complex.re ha1; have him1 := congrArg Complex.im ha1
  rw [matRealCLM_re] at hre0 hre1; rw [matRealCLM_im] at him0 him1
  ext i j; fin_cases i <;> fin_cases j <;> simp at hre0 him0 hre1 him1 ⊢ <;> linarith

/-- Two points of `TorusPeriodCone` induce marked $C^1$-diffeomorphism equivalent linear torus
translation structures if and only if they have the same image in `Dynamics.TorusStratum`. -/
theorem isMarkedDiffeoEquiv_torusTranslationStructure_iff {p₁ p₂ : TorusPeriodCone} :
    (torusTranslationStructure p₁).IsMarkedDiffeoEquiv (torusTranslationStructure p₂) ↔
      torusPeriodConeProj p₁ = torusPeriodConeProj p₂ := by
  rw [torusPeriodConeProj_eq_iff]
  constructor
  · rintro ⟨f, hfp, hfω⟩
    have hf0 : f (torusProj 0) = torusProj 0 := hfp 0
    have hcov :=
      (AddSubgroup.isAddQuotientCoveringMap_quotientMk gaussianLattice.toAddSubgroup).isCoveringMap
    obtain ⟨F, ⟨hF0, hFπ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
      ⟨f ∘ torusProj, f.continuous.comp continuous_quotient_mk'⟩ 0 0 hf0.symm
    have hF_eq (z : ℂ) : torusProj (F z) = f (torusProj z) := congrFun hFπ z
    have hF_md : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F :=
      ((TauCeti.isLocalDiffeomorph_addQuotientMk (G := gaussianLattice) (M := ℂ)
        (I := 𝓘(ℝ, ℂ)) (n := (1 : WithTop ℕ∞))).comp_contMDiff_iff F.continuous).mp
        (by rw [show torusProj ∘ F = f ∘ torusProj from funext hF_eq]
            exact f.contMDiff.comp contMDiff_torusProj)
    have hF_diff : Differentiable ℝ F :=
      (contMDiff_iff_contDiff.mp hF_md).differentiable one_ne_zero
    let L : ℂ →L[ℝ] ℂ :=
      (torusPeriodCLE p₂).symm.toContinuousLinearMap.comp (torusPeriodCLE p₁).toContinuousLinearMap
    have hF_deriv : ∀ z : ℂ, fderiv ℝ F z = L := fun z ↦ by
      ext w
      have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torusProj ∘ F) z
            ((NormedSpace.fromTangentSpace z).symm w) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj (F z)
            ((NormedSpace.fromTangentSpace (F z)).symm (fderiv ℝ F z w)) := by
        rw [mfderiv_comp_apply z ((contMDiff_torusProj (F z)).mdifferentiableAt one_ne_zero)
          ((hF_md z).mdifferentiableAt one_ne_zero)]
        congr 1
        simp [mfderiv, (hF_md z).mdifferentiableAt one_ne_zero, NormedSpace.fromTangentSpace]
      have h2 := mfderiv_comp_apply z ((f.contMDiff (torusProj z)).mdifferentiableAt one_ne_zero)
        ((contMDiff_torusProj z).mdifferentiableAt one_ne_zero)
        ((NormedSpace.fromTangentSpace z).symm w)
      have hcc := hfω (torusProj z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj z ((NormedSpace.fromTangentSpace z).symm w))
      have hcc_c : (torusTranslationStructure p₂).complexCovector (f (torusProj z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (torusProj z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj z ((NormedSpace.fromTangentSpace z).symm w))) =
          (torusTranslationStructure p₁).complexCovector (torusProj z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj z ((NormedSpace.fromTangentSpace z).symm w)) :=
        Complex.ext (congrFun hcc 0) (congrFun hcc 1)
      rw [← h2, ← show torusProj ∘ F = f ∘ torusProj from funext hF_eq, h1, ← hF_eq z,
        torusTranslationStructure_complexCovector_torusProj,
        torusTranslationStructure_complexCovector_torusProj] at hcc_c
      exact (torusPeriodCLE p₂).injective (by simpa [L] using hcc_c)
    have hF_lin : ∀ z : ℂ, F z = L z := fun z ↦ by
      have hconst := is_const_of_fderiv_eq_zero (f := fun u : ℂ ↦ F u - L u)
        (hF_diff.sub L.differentiable) (fun u ↦ by
          rw [fderiv_fun_sub (hF_diff u) (L.differentiable u), hF_deriv u, L.fderiv, sub_self]) z 0
      simp only [hF0, map_zero, sub_self] at hconst
      exact sub_eq_zero.mp hconst
    let M : Matrix (Fin 2) (Fin 2) ℝ := (torusPeriodMatrix p₂)⁻¹ * torusPeriodMatrix p₁
    let Minv : Matrix (Fin 2) (Fin 2) ℝ := (torusPeriodMatrix p₁)⁻¹ * torusPeriodMatrix p₂
    have hL_mat : L = matRealCLM M := by
      ext z : 1; change (torusPeriodCLE p₂).symm (torusPeriodCLE p₁ z) = matRealCLM M z
      rw [torusPeriodCLE_apply, torusPeriodCLE_symm_apply, ← ContinuousLinearMap.comp_apply,
        ← matRealCLM_mul]
    have hL_lat : ∀ l ∈ gaussianLattice, matRealCLM M l ∈ gaussianLattice := fun l hl ↦ by
      rw [← hL_mat]
      have h0 : torusProj (L l) = torusProj 0 := by
        rw [← hF_lin l, hF_eq l, show torusProj l = torusProj 0 from
          gaussianLattice.orbitRelQuotient_mk_eq_mk_iff.mpr (by simpa using hl), hf0]
      simpa using gaussianLattice.orbitRelQuotient_mk_eq_mk_iff.mp h0
    have hLinv_lat : ∀ l ∈ gaussianLattice, matRealCLM Minv l ∈ gaussianLattice := fun l hl ↦ by
      have hL_Linv : L (matRealCLM Minv l) = l := by
        rw [hL_mat, ← ContinuousLinearMap.comp_apply, ← matRealCLM_mul]
        have hdet1 : (torusPeriodMatrix p₁).det ≠ 0 := by
            rw [torusPeriodMatrix_det]; exact p₁.property.ne'
        have hdet2 : (torusPeriodMatrix p₂).det ≠ 0 := by
            rw [torusPeriodMatrix_det]; exact p₂.property.ne'
        have h1 : M * Minv = 1 := by
          dsimp [M, Minv]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (torusPeriodMatrix p₁),
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet1), Matrix.one_mul,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet2)]
        rw [h1, matRealCLM_one]; rfl
      have h0 : torusProj (matRealCLM Minv l) = torusProj 0 := f.injective <| by
        change f (torusProj (matRealCLM Minv l)) = f (torusProj 0)
        rw [← hF_eq, hF_lin, hL_Linv, hf0, gaussianLattice.orbitRelQuotient_mk_eq_mk_iff]
        simpa using hl
      simpa using gaussianLattice.orbitRelQuotient_mk_eq_mk_iff.mp h0
    obtain ⟨A, hMA⟩ := exists_int_matrix_of_maps_lattice hL_lat
    obtain ⟨B, hMB⟩ := exists_int_matrix_of_maps_lattice hLinv_lat
    have hdet1 : (torusPeriodMatrix p₁).det ≠ 0 := by
        rw [torusPeriodMatrix_det]; exact p₁.property.ne'
    have hdet2 : (torusPeriodMatrix p₂).det ≠ 0 := by
        rw [torusPeriodMatrix_det]; exact p₂.property.ne'
    have hAB_real : (A.map (Int.cast : ℤ → ℝ)) * (B.map Int.cast) = 1 := by
      rw [← hMA, ← hMB]; dsimp [M, Minv]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (torusPeriodMatrix p₁),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet1), Matrix.one_mul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet2)]
    have hdetA_cast : (A.map (Int.cast : ℤ → ℝ)).det = ((A.det : ℤ) : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) A).symm
    have hdet_mul : A.det * B.det = 1 := Int.cast_injective (α := ℝ) <| by
      push_cast; rw [← Matrix.det_mul, hAB_real, Matrix.det_one]
    have hdetA_pos : 0 < A.det := Int.cast_pos.mp <| by
      rw [← hdetA_cast, ← hMA]; dsimp [M]
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        torusPeriodMatrix_det, torusPeriodMatrix_det]
      exact mul_pos (inv_pos.mpr p₂.property) p₁.property
    have hdetB_eq : B.det = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · omega
    refine ⟨⟨B, hdetB_eq⟩, ?_⟩
    rw [← hMB]; dsimp [Minv]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet1), Matrix.one_mul]
  · rintro ⟨γ, hγ⟩
    let γInv : SL(2, ℤ) := γ⁻¹
    have hdetInv : (γInv.val.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      rw [show (γInv.val.map (Int.cast : ℤ → ℝ)).det = ((γInv.val.det : ℤ) : ℝ) from
        (RingHom.map_det (Int.castRingHom ℝ) γInv.val).symm, γInv.property]; norm_num
    have hmul : (γ.val.map (Int.cast : ℤ → ℝ)) * (γInv.val.map Int.cast) = 1 := by
      change ((Int.castRingHom ℝ).mapMatrix γ.val) * ((Int.castRingHom ℝ).mapMatrix γInv.val) = 1
      rw [← map_mul, show γ.val * γInv.val = (γ * γ⁻¹).val from rfl, mul_inv_cancel]; simp
    let L := matRealCLE (γInv.val.map Int.cast) hdetInv
    have hL_lat : ∀ z l, l ∈ gaussianLattice → L (z + l) - L z ∈ gaussianLattice := fun z l hl ↦ by
      rw [map_add, add_sub_cancel_left]; exact matRealCLM_int_maps_lattice γInv.val hl
    have hLinv_lat : ∀ z l, l ∈ gaussianLattice → L.symm (z + l) - L.symm z ∈ gaussianLattice :=
      fun z l hl ↦ by
        rw [map_add, add_sub_cancel_left]
        change matRealCLM (γInv.val.map (Int.cast : ℤ → ℝ))⁻¹ l ∈ gaussianLattice
        rw [Matrix.inv_eq_left_inv hmul]; exact matRealCLM_int_maps_lattice γ.val hl
    let f := torusDiffeoOfLift L.toHomeomorph L.contDiff L.symm.contDiff hL_lat hLinv_lat
    refine ⟨f, fun i ↦ by
      fin_cases i; change torusProj (L 0) = torusProj 0; rw [map_zero], fun x v ↦ ?_⟩
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    let w := tangentSpaceCastModel 𝓘(ℝ, ℂ) (torusProj z) v
    have hv_eq : v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj z
        ((NormedSpace.fromTangentSpace z).symm w) :=
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) (torusProj z)).injective
        (tangentSpaceCastModel_mfderiv_torusProj z w).symm
    have hcast_f := tangentSpaceCastModel_mfderiv_torusDiffeoOfLift L.toHomeomorph
      L.contDiff L.symm.contDiff hL_lat hLinv_lat z w
    have hfderivL : fderiv ℝ (L.toHomeomorph : ℂ →
        ℂ) z w = matRealCLM (γInv.val.map Int.cast) w := by
      change fderiv ℝ L z w = _; rw [L.fderiv]; rfl
    rw [hv_eq, torusTranslationStructure_realCovector, torusTranslationStructure_realCovector]
    dsimp only [f] at hcast_f ⊢
    rw [hcast_f, hfderivL, tangentSpaceCastModel_mfderiv_torusProj, matRealCLM_vec,
      Matrix.mulVec_mulVec, hγ, Matrix.mul_assoc, hmul, Matrix.mul_one]

/-- Standard coordinate direction `1` or `I` on $\mathbb{C}$ generating the homology basis of
`Dynamics.GaussianTorus`. -/
def torusDir (j : Fin 2) : ℂ := if j = 0 then 1 else Complex.I

/-- `Dynamics.torusDir 0 = 1`. -/
@[simp] lemma torusDir_zero : torusDir 0 = 1 := rfl

/-- `Dynamics.torusDir 1 = Complex.I`. -/
@[simp] lemma torusDir_one : torusDir 1 = Complex.I := rfl

/-- Standard $C^1$ homology basis loop on `Dynamics.GaussianTorus` based at `torusProj 0`. -/
def torusLoop (j : Fin 2) (t : ℝ) : GaussianTorus := torusProj (t • torusDir j)

/-- Evaluation formula for `Dynamics.torusLoop`. -/
@[simp] lemma torusLoop_apply (j : Fin 2) (t : ℝ) :
    torusLoop j t = torusProj (t • torusDir j) := rfl

/-- Smoothness ($C^1$) of `Dynamics.torusLoop j`. -/
lemma contMDiff_torusLoop (j : Fin 2) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (torusLoop j) :=
  contMDiff_torusProj.comp (contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const))

/-- Both endpoints of `Dynamics.torusLoop j` on `[0, 1]` equal the marked basepoint
`torusProj 0`. -/
lemma torusLoop_zero_one (j : Fin 2) :
    torusLoop j 0 = torusProj 0 ∧ torusLoop j 1 = torusProj 0 := by
  refine ⟨by simp [torusLoop], ?_⟩
  rw [torusLoop, one_smul, gaussianLattice.orbitRelQuotient_mk_eq_mk_iff, sub_zero]
  fin_cases j
  · exact mem_gaussianLattice_iff.mpr ⟨1, 0, by simp [torusDir]⟩
  · exact mem_gaussianLattice_iff.mpr ⟨0, 1, by simp [torusDir]⟩

/-- Tangent velocity of `Dynamics.torusLoop j` at time `t`. -/
lemma mfderiv_torusLoop (j : Fin 2) (t : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (torusLoop j) t ((NormedSpace.fromTangentSpace t).symm 1) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj (t • torusDir j)
        ((NormedSpace.fromTangentSpace (t • torusDir j)).symm (torusDir j)) := by
  have hlin : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun s : ℝ ↦ s • torusDir j) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
  rw [show torusLoop j = torusProj ∘ (fun s : ℝ ↦ s • torusDir j) from rfl,
    mfderiv_comp_apply t ((contMDiff_torusProj _).mdifferentiableAt one_ne_zero)
      ((hlin t).mdifferentiableAt one_ne_zero)]
  congr 1
  have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ ↦ s • torusDir j) t :=
    (hlin t).mdifferentiableAt one_ne_zero
  have hd : HasFDerivAt (fun s : ℝ ↦ s • torusDir j)
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (torusDir j)) t :=
    (hasFDerivAt_id t).smul_const (torusDir j)
  have hcast : NormedSpace.fromTangentSpace (t • torusDir j)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ ↦ s • torusDir j) t
        ((NormedSpace.fromTangentSpace t).symm 1)) = torusDir j := by
    simp only [mfderiv, hmd, ↓reduceIte, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      NormedSpace.fromTangentSpace, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
      writtenInExtChartAt, extChartAt_self_apply, Function.comp_def, id_eq]
    change (fderiv ℝ (fun s : ℝ ↦ s • torusDir j) t) 1 = torusDir j
    rw [hd.fderiv]; simp
  exact (NormedSpace.fromTangentSpace (t • torusDir j)).injective (by simpa using hcast)

/-- The period of `Dynamics.torusTranslationStructure p` along `Dynamics.torusLoop j` equals the
`j`-th complex period coordinate of `p`. -/
theorem torusTranslationStructure_pathPeriod_torusLoop (p : TorusPeriodCone) (j : Fin 2) :
    (torusTranslationStructure p).pathPeriod (torusLoop j) = periodSpaceToComplex 2 p.val j := by
  rw [TranslationStructure.pathPeriod_def]
  have hfun : ∀ t : ℝ, (torusTranslationStructure p).complexCovector (torusLoop j t)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (torusLoop j) t ((NormedSpace.fromTangentSpace t).symm 1)) =
      periodSpaceToComplex 2 p.val j := fun t ↦ by
    rw [mfderiv_torusLoop]
    change (torusTranslationStructure p).complexCovector (torusProj (t • torusDir j))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) torusProj (t • torusDir j)
        ((NormedSpace.fromTangentSpace (t • torusDir j)).symm (torusDir j))) = _
    rw [torusTranslationStructure_complexCovector_torusProj, torusPeriodCLE_apply]
    fin_cases j <;> apply Complex.ext <;>
      simp [torusDir, matRealCLM_re, matRealCLM_im, torusPeriodMatrix]
  simp_rw [hfun]
  simp

/-- **Positive `[Nontrivial]` witness for `Dynamics.IsAffineInvariantMeasure`**: on the genus-$1$
torus stratum `Dynamics.TorusStratum`, the normalized Masur–Veech measure
`Dynamics.torusStratumMasurVeechProb` is a full-support affine invariant probability measure. -/
theorem isAffineInvariantMeasure_torusStratum :
    IsAffineInvariantMeasure 2 torusStratumArea torusStratumMasurVeechProb ∧
      torusStratumMasurVeechProb.support = Set.univ := by
  have _ := IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2) (A := torusStratumArea)
  have _ := (IsIntegralPeriodManifold.isQuadraticConeScaling (d := 2)
    (A := torusStratumArea)).continuousSMul
  have _ : SecondCountableTopology TorusStratum := inferInstance
  have _ : BorelSpace TorusStratum := Prod.borelSpace
  have _ : BorelSpace (unitAreaLocus torusStratumArea) := Subtype.borelSpace _
  have _ : (volume : Measure (PeriodSpace 2)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let _ := unitAreaSpecialLinearAct torusStratumArea
    (IsIntegralPeriodManifold.area_sl2_invariant (d := 2) (A := torusStratumArea))
  have _ := torusStratumMasurVeechProb_isProbabilityMeasure_and_sl2_mp.1
  have hSL2_inv :
      SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus torusStratumArea)
        torusStratumMasurVeechProb :=
    ⟨fun g A hA ↦
      (torusStratumMasurVeechProb_isProbabilityMeasure_and_sl2_mp.2 g).measure_preimage
        hA.nullMeasurableSet⟩
  let νCone := homogeneousConeMeasure torusStratumArea 2 torusStratumMasurVeechProb
  have hsupp : torusStratumMasurVeechProb.support = Set.univ := by
    rw [eq_univ_iff_forall]; intro y; rw [Measure.mem_support_iff_forall]; intro N hN
    obtain ⟨V, hV_sub, hV, hyV⟩ := mem_nhds_iff.mp hN
    let W₀ : Set TorusStratum := radialConeHomeomorph torusStratumArea ''
      (Set.Ioo (⟨1 / 2, by norm_num⟩ : {r : ℝ // 0 < r}) ⟨1, one_pos⟩ ×ˢ V)
    let x₀ : TorusStratum := (⟨3 / 4, by norm_num⟩ : {r : ℝ // 0 < r}) • (y : TorusStratum)
    obtain ⟨U₀, hU₀_open, hx₀_U₀, hU₀_sub, hU₀_map⟩ :=
      local_chart_map_homogeneousConeMeasure_torusStratum x₀
    let e := chartAt (PeriodSpace 2) x₀; let U : Set TorusStratum := U₀ ∩ W₀
    have hU_open : IsOpen U := hU₀_open.inter
      ((radialConeHomeomorph torusStratumArea).isOpenMap _ (isOpen_Ioo.prod hV))
    have hx₀_U : x₀ ∈ U := ⟨hx₀_U₀, ⟨(⟨3 / 4, by norm_num⟩, y),
      ⟨⟨by change (1 / 2 : ℝ) < 3 / 4; norm_num,
        by change (3 / 4 : ℝ) < 1; norm_num⟩, hyV⟩, rfl⟩⟩
    have heU_open : IsOpen (e '' U) :=
      e.isOpen_image_of_subset_source hU_open (inter_subset_left.trans hU₀_sub)
    have hνU_eq : νCone U =
        ENNReal.ofReal (12 / Real.pi ^ 2) * (volume : Measure (PeriodSpace 2)) (e '' U) := by
      have hmap := congrArg (fun μ : Measure (PeriodSpace 2) ↦ μ (e '' U)) hU₀_map
      rw [Measure.map_apply_of_aemeasurable
          ((e.continuousOn.mono hU₀_sub).aemeasurable hU₀_open.measurableSet)
          heU_open.measurableSet, Measure.restrict_apply' hU₀_open.measurableSet,
        Measure.restrict_apply heU_open.measurableSet,
        inter_eq_left.mpr (image_mono inter_subset_left), smul_apply, smul_eq_mul] at hmap
      rwa [show e ⁻¹' (e '' U) ∩ U₀ = U by
        ext z; exact ⟨fun ⟨⟨w, hwU, hwe⟩, hzU₀⟩ ↦
          (e.injOn (hU₀_sub hwU.1) (hU₀_sub hzU₀) hwe) ▸ hwU,
          fun hzU ↦ ⟨⟨z, hzU, rfl⟩, hzU.1⟩⟩] at hmap
    have hνU_pos : (0 : ℝ≥0∞) < νCone U := by
      rw [hνU_eq]; exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (heU_open.measure_pos volume ⟨e x₀, ⟨x₀, hx₀_U, rfl⟩⟩).ne'
    have hle : νCone U ≤ torusStratumMasurVeechProb V := by
      rw [← homogeneousConeMeasure_truncatedCone_one torusStratumArea (by decide : 1 ≤ 2)
        torusStratumMasurVeechProb V]
      exact measure_mono (inter_subset_right.trans <| by
        rintro _ ⟨⟨r, y'⟩, ⟨hr, hy'V⟩, rfl⟩; exact ⟨r, hr.2.le, y', hy'V, rfl⟩)
    exact (hνU_pos.trans_le hle).trans_le (measure_mono hV_sub)
  refine ⟨⟨inferInstance, inferInstance, hSL2_inv,
    hsupp ▸ isAffineInvariantSubmanifold_univ 2 (by decide) torusStratumArea,
    2, by decide, le_rfl, fun x _ ↦ ?_⟩, hsupp⟩
  obtain ⟨U, hU_open, hxU, hU_sub, hU_map⟩ := local_chart_map_homogeneousConeMeasure_torusStratum x
  let topEquiv : complexifiedSubspace (⊤ : Submodule ℝ (Fin 2 → ℝ)) ≃L[ℝ] PeriodSpace 2 :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := Subtype.val, invFun := fun z ↦ ⟨z, ⟨trivial, trivial⟩⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let μTop : Measure (complexifiedSubspace (⊤ : Submodule ℝ (Fin 2 → ℝ))) :=
    Measure.map topEquiv.symm (volume : Measure (PeriodSpace 2))
  have hμTop_map : Measure.map Subtype.val μTop = (volume : Measure (PeriodSpace 2)) := by
    rw [Measure.map_map continuous_subtypeVal.measurable topEquiv.symm.continuous.measurable,
      show (Subtype.val ∘ topEquiv.symm : PeriodSpace 2 → PeriodSpace 2) = id from rfl,
      Measure.map_id]
  have hcone_univ : radialConeMap torusStratumArea ''
      (Set.univ ×ˢ torusStratumMasurVeechProb.support) = Set.univ := by
    rw [hsupp, univ_prod_univ, image_univ, ← radialConeHomeomorph_def]
    exact (radialConeHomeomorph torusStratumArea).surjective.range_eq
  refine ⟨chartAt (PeriodSpace 2) x, chart_mem_atlas _ x, mem_chart_source _ x,
    1, fun _ ↦ ⊤, U, fun _ ↦ ENNReal.ofReal (12 / Real.pi ^ 2), fun _ ↦ μTop,
    Nat.zero_lt_one, fun _ ↦ by rw [finrank_top, Module.finrank_fin_fun], hU_open, hxU, hU_sub,
    fun _ ↦ ⟨(ENNReal.ofReal_pos.mpr (by positivity)).ne', ENNReal.ofReal_ne_top,
      topEquiv.symm.isAddHaarMeasure_map (volume : Measure (PeriodSpace 2))⟩,
    by rw [hcone_univ,
      show (⋃ _ : Fin 1, (complexifiedSubspace (⊤ : Submodule ℝ (Fin 2 → ℝ)) :
        Set (PeriodSpace 2))) = Set.univ by ext z; simp, inter_univ, inter_univ], ?_⟩
  rw [Fin.sum_univ_one, hμTop_map, ← Measure.restrict_smul]; exact hU_map

end TorusClassificationAndCharts

end Dynamics
end
