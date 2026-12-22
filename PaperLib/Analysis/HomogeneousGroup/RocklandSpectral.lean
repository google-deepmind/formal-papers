module

public import PaperLib.Analysis.HomogeneousGroup.Calculus
public import PaperLib.Analysis.HomogeneousGroup.MeasureConvolution
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence

/-!
# Unitary Representations, Group Fourier Transform, and Rockland Spectral Calculus

Strongly continuous unitary representations, group and measure Fourier transforms, Plancherel and
positive Rockland spectral families, (under standard Lean axioms) smooth dyadic partition of unity,
$L^2$ Littlewood–
Paley reconstruction, fractional Rockland power bounds, and $\ell^2(\mathbb{Z})$ / signed-sum $L^2$
spectral decay bounds.

## Main declarations
- `IsStronglyContinuousUnitary`, `dilateRep`, `dilatedKernel`, `dyadicKernel`,
  `groupFourierTransform`, `measureFourierTransform`, `IsPlancherelFamily`,
  `IsRocklandSpectralFamily`, `pvm_intertwine_integral`,
  `groupFourierTransform_dilated_spectralKernel`, `dyadicBump`, `dyadicBumpSymbol`, `truncPow`,
  `dyadicSpectralInterval`, `SatisfiesRocklandPowerBound`,
  `tendsto_sum_Icc_haarConv_dyadicKernel_L2`, `opNorm_dyadicSpectral_comp_dilatedMeasure_le`,
  `tsum_l2_smoothed_dilated_le`, `smoothedDyadicVecCLM`, `opNorm_smoothedDyadicVecCLM_le`,
  `opNorm_weightedSum_smoothedDyadic_L2_le`.

## References

* Duván Cardona, Julio Delgado, Michael Ruzhansky, *Boundedness of the dyadic maximal function
  on graded Lie groups*, arXiv:2301.08964 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open ContinuousLinearMap (adjoint opNorm_comp_le adjoint_comp hilbertSchmidtNorm_nonneg
  hilbertSchmidtNorm_adjoint hilbertSchmidtEnergy_def hilbertSchmidtEnergy_adjoint
  ofReal_sq_hilbertSchmidtNorm isHilbertSchmidt_adjoint_iff)
open TauCeti (ProjValMeasure BoundedBorelFunction)
open scoped ENNReal NNReal Topology InnerProductSpace
namespace HomogeneousGroup
/-! ### Strongly Continuous Unitary Representations and Dilations -/
section UnitaryReps
variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- A group homomorphism $\pi : G \to \mathcal{B}(H)$ is **strongly continuous unitary** if
$\pi(x)^* = \pi(x^{-1})$ for all $x \in G$ and every orbit $x \mapsto \pi(x) v$ is continuous. -/
def IsStronglyContinuousUnitary (π : G →* (H →L[ℂ] H)) : Prop :=
  (∀ x : G, adjoint (π x) = π x⁻¹) ∧ ∀ v : H, Continuous (fun x : G ↦ π x v)
@[simp, grind =] theorem isStronglyContinuousUnitary_iff {π : G →* (H →L[ℂ] H)} :
    IsStronglyContinuousUnitary π ↔
      (∀ x : G, adjoint (π x) = π x⁻¹) ∧ ∀ v : H, Continuous (fun x : G ↦ π x v) := Iff.rfl
theorem IsStronglyContinuousUnitary.adjoint_eq {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) (x : G) : adjoint (π x) = π x⁻¹ := hπ.1 x
theorem IsStronglyContinuousUnitary.continuous_apply {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) (v : H) : Continuous (fun x : G ↦ π x v) := hπ.2 v
/-- Every unitary representation acts isometrically: $\|\pi(x) v\| = \|v\|$. -/
theorem IsStronglyContinuousUnitary.norm_apply {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) (x : G) (v : H) : ‖π x v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    ← ContinuousLinearMap.adjoint_inner_right, hπ.adjoint_eq x, show π x⁻¹ (π x v) = v by
      change (π x⁻¹ * π x) v = v; rw [← map_mul, inv_mul_cancel, map_one]; rfl]
/-- Operator norm bound $\|\pi(x)\|_{\mathrm{op}} \le 1$ for a unitary representation. -/
theorem IsStronglyContinuousUnitary.opNorm_le_one {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) (x : G) : ‖π x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [one_mul, hπ.norm_apply]
theorem IsStronglyContinuousUnitary.continuous_apply_inv [IsTopologicalGroup G]
    {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π) (v : H) :
    Continuous (fun x : G ↦ π x⁻¹ v) := (hπ.continuous_apply v).comp continuous_inv
end UnitaryReps
section DilateRepAndKernel
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
/-- Anisotropically dilated representation $(r \cdot \pi)(x) := \pi(\delta_r(x))$ for $r > 0$. -/
noncomputable def dilateRep {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (r : ℝ)
    (hr : 0 < r) (π : G →* (H →L[ℂ] H)) : G →* (H →L[ℂ] H) :=
  π.comp (dilationMulAut r hr).toMonoidHom
@[simp, grind =] theorem dilateRep_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (r : ℝ) (hr : 0 < r) (π : G →* (H →L[ℂ] H)) (x : G) :
    dilateRep r hr π x = π (dilation r x) := rfl
/-- Dilation preserves strong continuity and unitarity of representations. -/
theorem IsStronglyContinuousUnitary.dilateRep {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) {r : ℝ} (hr : 0 < r) :
    IsStronglyContinuousUnitary (HomogeneousGroup.dilateRep r hr π) :=
  ⟨fun x ↦ by rw [dilateRep_apply, dilateRep_apply, hπ.adjoint_eq, dilation_inv hr],
   fun v ↦ (hπ.continuous_apply v).comp (continuous_dilation r)⟩
/-- $L^1$-normalized anisotropic kernel dilation $f_r(x) = r^{-Q} f(\delta_{r^{-1}}(x))$. -/
noncomputable def dilatedKernel (r : ℝ) (f : G → ℂ) (x : G) : ℂ :=
  ((r ^ (-homDim G) : ℝ) : ℂ) * f (dilation r⁻¹ x)
@[simp, grind =] theorem dilatedKernel_apply (r : ℝ) (f : G → ℂ) (x : G) :
    dilatedKernel r f x = ((r ^ (-homDim G) : ℝ) : ℂ) * f (dilation r⁻¹ x) := rfl
/-- Dyadic kernel dilation $\Phi_j(x) := 2^{-j Q} \Phi(\delta_{2^{-j}}(x))$. -/
noncomputable def dyadicKernel (φ : G → ℂ) (j : ℤ) : G → ℂ := dilatedKernel ((2 : ℝ) ^ j) φ
theorem dyadicKernel_def (φ : G → ℂ) (j : ℤ) :
    dyadicKernel φ j = dilatedKernel ((2 : ℝ) ^ j) φ := rfl
@[simp, grind =] theorem dyadicKernel_apply (φ : G → ℂ) (j : ℤ) (x : G) : dyadicKernel φ j x =
    ((((2 : ℝ) ^ j) ^ (-homDim G) : ℝ) : ℂ) * φ (dilation ((2 : ℝ) ^ j)⁻¹ x) := rfl
/-- Positive dilation preserves Haar integrability of kernels. -/
theorem integrable_dilatedKernel {r : ℝ} (hr : 0 < r) {f : G → ℂ}
    (hf : Integrable f (haarMeasure G)) : Integrable (dilatedKernel r f) (haarMeasure G) := by
  let e : G ≃ᵐ G := (dilationHomeomorph r⁻¹ (inv_pos.mpr hr)).toMeasurableEquiv
  refine ((integrable_map_equiv e f).mp ?_).const_mul _
  rw [show Measure.map e (haarMeasure G) = ENNReal.ofReal ((r⁻¹) ^ (-homDim G)) • haarMeasure G from
    map_dilation_haarMeasure (inv_pos.mpr hr)]
  exact hf.smul_measure ENNReal.ofReal_lt_top.ne
/-- Dyadic kernel dilation preserves Haar integrability. -/
theorem integrable_dyadicKernel {φ : G → ℂ} (hφ : Integrable φ (haarMeasure G)) (j : ℤ) :
    Integrable (dyadicKernel φ j) (haarMeasure G) :=
  integrable_dilatedKernel (zpow_pos zero_lt_two j) hφ
end DilateRepAndKernel

/-! ### Group Fourier Transform and Measure Fourier Transform -/

section FourierTransforms
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem integrable_smul_rep_inv {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    {f : G → ℂ} (hf : Integrable f (haarMeasure G)) (v : H) :
    Integrable (fun x : G ↦ f x • π x⁻¹ v) (haarMeasure G) :=
  have := secondCountableTopology G
  (hf.norm.mul_const ‖v‖).mono' (hf.1.smul (hπ.continuous_apply_inv v).aestronglyMeasurable)
    (.of_forall fun x ↦ by rw [norm_smul, hπ.norm_apply])
private theorem integrable_rep_inv_measure {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) (μ : Measure G) [IsFiniteMeasure μ] (v : H) :
    Integrable (fun x : G ↦ π x⁻¹ v) μ :=
  have := secondCountableTopology G
  .of_bound (hπ.continuous_apply_inv v).aestronglyMeasurable ‖v‖
    (.of_forall fun x ↦ (hπ.norm_apply x⁻¹ v).le)
private noncomputable def leftShearEquiv : G × G ≃ᵐ G × G where
  toFun p := (p.2⁻¹ * p.1, p.2); invFun p := (p.2 * p.1, p.2)
  left_inv := fun ⟨_, _⟩ ↦ (by simp); right_inv := fun ⟨_, _⟩ ↦ by simp
  measurable_toFun := have := secondCountableTopology G
    (continuous_snd.inv.mul continuous_fst).measurable.prodMk continuous_snd.measurable
  measurable_invFun := have := secondCountableTopology G
    (continuous_snd.mul continuous_fst).measurable.prodMk continuous_snd.measurable
private theorem measurePreserving_leftShear (μ : Measure G) [SigmaFinite μ] :
    MeasurePreserving (leftShearEquiv (G := G)) ((haarMeasure G).prod μ)
      ((haarMeasure G).prod μ) := by
  refine ⟨leftShearEquiv.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply leftShearEquiv.measurable (hs.prod ht),
    Measure.prod_apply_symm (leftShearEquiv.measurable (hs.prod ht))]
  simp_rw [show ∀ y : G, haarMeasure G ((fun x ↦ (x, y)) ⁻¹' (leftShearEquiv ⁻¹' (s ×ˢ t))) =
      Set.indicator t (fun _ ↦ haarMeasure G s) y from fun y ↦ by
    by_cases hy : y ∈ t
    · rw [Set.indicator_of_mem hy, show (fun x ↦ (x, y)) ⁻¹' (leftShearEquiv ⁻¹' (s ×ˢ t)) =
        (fun x ↦ y⁻¹ * x) ⁻¹' s by ext; simp [leftShearEquiv, hy], measure_preimage_mul]
    · rw [Set.indicator_of_notMem hy, show (fun x ↦ (x, y)) ⁻¹' (leftShearEquiv ⁻¹' (s ×ˢ t)) = ∅ by
        ext; simp [leftShearEquiv, hy], measure_empty], lintegral_indicator_const ht]
/-- The **group Fourier transform** $\widehat{f}(\pi) = \int_G f(x)\,\pi(x)^*\,dx \in
\mathcal{B}(H)$ for a strongly continuous unitary representation $\pi$ and $f \in L^1(G)$. -/
noncomputable def groupFourierTransform (π : G →* (H →L[ℂ] H)) (f : G → ℂ) : H →L[ℂ] H := by
  classical
  exact if h : IsStronglyContinuousUnitary π ∧ Integrable f (haarMeasure G) then
    LinearMap.mkContinuous
      { toFun := fun v ↦ ∫ x : G, f x • π x⁻¹ v ∂haarMeasure G
        map_add' := fun u v ↦ by
          simp_rw [map_add, smul_add]
          exact integral_add (integrable_smul_rep_inv h.1 h.2 u) (integrable_smul_rep_inv h.1 h.2 v)
        map_smul' := fun c v ↦ by
          simp_rw [map_smul, smul_comm (f _) c, RingHom.id_apply]; exact integral_smul c _ }
      (∫ x : G, ‖f x‖ ∂haarMeasure G) fun v ↦ (norm_integral_le_integral_norm _).trans_eq <|
        (integral_congr_ae (.of_forall fun x ↦ by rw [norm_smul, h.1.norm_apply])).trans
          (integral_mul_const _ _)
  else 0
/-- Pointwise evaluation of `groupFourierTransform`. -/
theorem groupFourierTransform_apply {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    {f : G → ℂ} (hf : Integrable f (haarMeasure G)) (v : H) :
    groupFourierTransform π f v = ∫ x : G, f x • π x⁻¹ v ∂haarMeasure G := by
  classical simp only [groupFourierTransform, hπ, hf, and_self, ↓reduceDIte]; rfl
/-- Operator-norm bound $\|\widehat{f}(\pi)\|_{\mathrm{op}} \le \|f\|_{L^1(G)}$. -/
theorem opNorm_groupFourierTransform_le (π : G →* (H →L[ℂ] H)) (f : G → ℂ) :
    ‖groupFourierTransform π f‖ ≤ ∫ x : G, ‖f x‖ ∂haarMeasure G := by
  classical rw [groupFourierTransform]; split_ifs
  · exact LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _
  · rw [norm_zero]; exact integral_nonneg fun _ ↦ norm_nonneg _
/-- Almost-everywhere congruence of `groupFourierTransform`. -/
theorem groupFourierTransform_congr_ae {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    {f g : G → ℂ} (hf : Integrable f (haarMeasure G)) (hfg : f =ᵐ[haarMeasure G] g) :
    groupFourierTransform π f = groupFourierTransform π g := by
  ext v; rw [groupFourierTransform_apply hπ hf, groupFourierTransform_apply hπ (hf.congr hfg)]
  exact integral_congr_ae (hfg.mono fun _ hx ↦ by dsimp only; rw [hx])
/-- Additivity of `groupFourierTransform`. -/
theorem groupFourierTransform_add {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    {f g : G → ℂ} (hf : Integrable f (haarMeasure G)) (hg : Integrable g (haarMeasure G)) :
    groupFourierTransform π (fun x ↦ f x + g x) =
      groupFourierTransform π f + groupFourierTransform π g := by
  have hfg : Integrable (fun x ↦ f x + g x) (haarMeasure G) := hf.add hg
  ext v; rw [add_apply, groupFourierTransform_apply hπ hfg, groupFourierTransform_apply hπ hf,
    groupFourierTransform_apply hπ hg]; simp_rw [add_smul]
  exact integral_add (integrable_smul_rep_inv hπ hf v) (integrable_smul_rep_inv hπ hg v)
/-- Scalar homogeneity of `groupFourierTransform`. -/
theorem groupFourierTransform_smul {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    (c : ℂ) {f : G → ℂ} (hf : Integrable f (haarMeasure G)) :
    groupFourierTransform π (fun x ↦ c * f x) = c • groupFourierTransform π f := by
  ext v; rw [smul_apply, groupFourierTransform_apply hπ (hf.const_mul c),
    groupFourierTransform_apply hπ hf]; simp_rw [mul_smul]; exact integral_smul c _
/-- **Adjoint involution**: $\widehat{f}(\pi)^* = \widehat{f^*}(\pi)$ where
$f^*(x) = \overline{f(x^{-1})}$. -/
theorem adjoint_groupFourierTransform {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    {f : G → ℂ} (hf : Integrable f (haarMeasure G)) :
    adjoint (groupFourierTransform π f) =
      groupFourierTransform π (fun x ↦ starRingEnd ℂ (f x⁻¹)) := by
  have hfs : Integrable (fun x ↦ starRingEnd ℂ (f x⁻¹)) (haarMeasure G) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.comp_inv
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  rw [groupFourierTransform_apply hπ hfs, groupFourierTransform_apply hπ hf, ← inner_conj_symm _ v,
    ← integral_inner (integrable_smul_rep_inv hπ hfs u), ← integral_conj,
    ← integral_inner (integrable_smul_rep_inv hπ hf v), ← integral_inv_eq_self _ (haarMeasure G)]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only; rw [inner_conj_symm, inv_inv, inner_smul_left, inner_smul_right,
      RingHomCompTriple.comp_apply, RingHom.id_apply, ← ContinuousLinearMap.adjoint_inner_right,
      hπ.adjoint_eq])
/-- **Kernel dilation law**: $\widehat{f_r}(\pi) = \widehat{f}(r \cdot \pi)$ for $r > 0$. -/
theorem groupFourierTransform_dilatedKernel {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) {r : ℝ} (hr : 0 < r)
    {f : G → ℂ} (hf : Integrable f (haarMeasure G)) :
    groupFourierTransform π (dilatedKernel r f) = groupFourierTransform (dilateRep r hr π) f := by
  ext v; rw [groupFourierTransform_apply hπ (integrable_dilatedKernel hr hf),
    groupFourierTransform_apply (hπ.dilateRep hr) hf]
  have hcomp := integral_comp_dilation (G := G) hr (fun x : G ↦ dilatedKernel r f x • π x⁻¹ v)
  rw [show (fun x : G ↦ dilatedKernel r f (dilation r x) • π (dilation r x)⁻¹ v) =
      fun x : G ↦ (r ^ (-homDim G) : ℝ) • (f x • dilateRep r hr π x⁻¹ v) from funext fun x ↦ by
        rw [dilatedKernel_apply, dilation_inv_dilation hr, ← dilation_inv hr,
          ← Complex.coe_smul, mul_smul]; rfl, integral_smul] at hcomp
  exact (smul_right_injective H (Real.rpow_pos_of_pos hr _).ne' hcomp).symm
/-- Dyadic kernel dilation law: $\widehat{\Phi_j}(\pi) = \widehat{\Phi}(2^j \cdot \pi)$. -/
theorem groupFourierTransform_dyadicKernel {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) {φ : G → ℂ} (hφ : Integrable φ (haarMeasure G)) (j : ℤ) :
    groupFourierTransform π (dyadicKernel φ j) =
      groupFourierTransform (dilateRep ((2 : ℝ) ^ j) (zpow_pos zero_lt_two j) π) φ :=
  groupFourierTransform_dilatedKernel hπ (zpow_pos zero_lt_two j) hφ
/-- The **measure Fourier transform** $\widehat{d\sigma}(\pi) = \int_G \pi(x)^*\,d\sigma(x) \in
\mathcal{B}(H)$ for a strongly continuous unitary representation $\pi$ and complex measure
$\sigma$. -/
noncomputable def measureFourierTransform (π : G →* (H →L[ℂ] H)) (σ : ComplexMeasure G) :
    H →L[ℂ] H := by
  classical
  exact if hπ : IsStronglyContinuousUnitary π then
    LinearMap.mkContinuous
      { toFun := fun v ↦ complexIntegral σ (fun x : G ↦ π x⁻¹ v)
        map_add' := fun u v ↦ by
          simp_rw [map_add]
          exact complexIntegral_add (integrable_rep_inv_measure hπ (complexMeasureVar σ) u)
            (integrable_rep_inv_measure hπ (complexMeasureVar σ) v)
        map_smul' := fun c v ↦ by
          simp_rw [map_smul, RingHom.id_apply]; exact complexIntegral_smul σ c _ }
      (complexMeasureMass σ) fun v ↦ by
        exact (norm_complexIntegral_le (integrable_rep_inv_measure hπ (complexMeasureVar σ) v)
          ).trans_eq ((integral_congr_ae (.of_forall fun x ↦ hπ.norm_apply x⁻¹ v)).trans (by
            rw [integral_const, smul_eq_mul, measureReal_def, complexMeasureMass_def]))
  else 0
/-- Pointwise evaluation of `measureFourierTransform`. -/
theorem measureFourierTransform_apply {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    (σ : ComplexMeasure G) (v : H) :
    measureFourierTransform π σ v = complexIntegral σ (fun x : G ↦ π x⁻¹ v) := by
  classical simp only [measureFourierTransform, hπ, ↓reduceDIte]; rfl
/-- Operator-norm bound $\|\widehat{d\sigma}(\pi)\|_{\mathrm{op}} \le |\sigma|_J(G)$. -/
theorem opNorm_measureFourierTransform_le (π : G →* (H →L[ℂ] H)) (σ : ComplexMeasure G) :
    ‖measureFourierTransform π σ‖ ≤ complexMeasureMass σ := by
  classical rw [measureFourierTransform]; split_ifs
  · exact LinearMap.mkContinuous_norm_le _ (complexMeasureMass_nonneg σ) _
  · rw [norm_zero]; exact complexMeasureMass_nonneg σ
/-- Compatibility of `measureFourierTransform` with `ofIntegrable`. -/
theorem measureFourierTransform_ofIntegrable {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) {K : G → ℂ} (hK : Integrable K (haarMeasure G)) :
    measureFourierTransform π (ofIntegrable K hK) = groupFourierTransform π K := by
  ext v; rw [measureFourierTransform_apply hπ, groupFourierTransform_apply hπ hK,
    complexIntegral_ofIntegrable hK (integrable_smul_rep_inv hπ hK v)]
/-- **Measure dilation law**: $\widehat{d\sigma_r}(\pi) = \widehat{d\sigma}(r \cdot \pi)$
for $r > 0$. -/
theorem measureFourierTransform_dilated {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    {r : ℝ} (hr : 0 < r) (σ : ComplexMeasure G) :
    measureFourierTransform π (dilatedComplexMeasure r σ) =
      measureFourierTransform (dilateRep r hr π) σ := by
  ext v; rw [measureFourierTransform_apply hπ, measureFourierTransform_apply (hπ.dilateRep hr),
    complexIntegral_dilatedComplexMeasure hr]
  congr 1; ext y; rw [dilateRep_apply, dilation_inv hr]
private theorem integral_leftMeasureConv_rep_inv {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) (μ : Measure G) [IsFiniteMeasure μ]
    {Φ : G → ℂ} (hΦ : Integrable Φ (haarMeasure G)) (v : H) :
    ∫ x : G, leftMeasureConv μ Φ x • π x⁻¹ v ∂haarMeasure G =
      groupFourierTransform π Φ (∫ y : G, π y⁻¹ v ∂μ) := by
  have := secondCountableTopology G
  have hF : Integrable (fun p : G × G ↦ Φ p.1 • π (p.2 * p.1)⁻¹ v) ((haarMeasure G).prod μ) := by
    have hm : AEStronglyMeasurable (fun p : G × G ↦ Φ p.1 • π (p.2 * p.1)⁻¹ v)
        ((haarMeasure G).prod μ) := hΦ.1.comp_fst.smul
      ((hπ.continuous_apply_inv v).comp (continuous_snd.mul continuous_fst)).aestronglyMeasurable
    refine ⟨hm, ?_⟩; rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
    simp_rw [show ∀ u : G, ∫⁻ y : G, ‖Φ u • π (y * u)⁻¹ v‖ₑ ∂μ = ‖Φ u‖ₑ * (μ Set.univ * ‖v‖ₑ) from
      fun u ↦ by simp_rw [eNorm_smul, ← ofReal_norm (π _ v), hπ.norm_apply, ofReal_norm,
        lintegral_const]; ring,
      lintegral_mul_const' _ _ (ENNReal.mul_ne_top (measure_ne_top μ _) eNorm_ne_top)]
    exact ENNReal.mul_lt_top hΦ.2 (ENNReal.mul_lt_top (measure_lt_top μ _) eNorm_lt_top)
  have hcomp : (fun p : G × G ↦ Φ p.1 • π (p.2 * p.1)⁻¹ v) ∘ leftShearEquiv =
      fun p : G × G ↦ Φ (p.2⁻¹ * p.1) • π p.1⁻¹ v :=
    funext fun ⟨_, _⟩ ↦ by dsimp [leftShearEquiv]; rw [mul_inv_cancel_left]
  have hG := hcomp ▸ ((measurePreserving_leftShear μ).integrable_comp_emb
    leftShearEquiv.measurableEmbedding).mpr hF
  calc ∫ x : G, leftMeasureConv μ Φ x • π x⁻¹ v ∂haarMeasure G
    _ = ∫ x : G, ∫ y : G, Φ (y⁻¹ * x) • π x⁻¹ v ∂μ ∂haarMeasure G := integral_congr_ae (.of_forall
          fun _ ↦ by dsimp only; rw [leftMeasureConv_def, ← integral_smul_const])
    _ = ∫ y : G, ∫ x : G, Φ (y⁻¹ * x) • π x⁻¹ v ∂haarMeasure G ∂μ := integral_integral_swap hG
    _ = ∫ y : G, groupFourierTransform π Φ (π y⁻¹ v) ∂μ := integral_congr_ae (.of_forall fun y ↦ by
          dsimp only; rw [← integral_mul_left_eq_self (fun u ↦ Φ (y⁻¹ * u) • π u⁻¹ v) y,
            groupFourierTransform_apply hπ hΦ]
          exact integral_congr_ae (.of_forall fun _ ↦ by
            dsimp only; rw [inv_mul_cancel_left, mul_inv_rev, map_mul]; rfl))
    _ = groupFourierTransform π Φ (∫ y : G, π y⁻¹ v ∂μ) :=
        ContinuousLinearMap.integral_comp_comm _ (integrable_rep_inv_measure hπ μ v)
/-- **Measure–kernel smoothing law**: $\widehat{\sigma * \Phi}(\pi) = \widehat{\Phi}(\pi) \circ
\widehat{d\sigma}(\pi)$ for any complex Borel measure $\sigma$ and $\Phi \in L^1(G)$. -/
theorem groupFourierTransform_smoothedKernel {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) (σ : ComplexMeasure G)
    {Φ : G → ℂ} (hΦ : Integrable Φ (haarMeasure G)) :
    groupFourierTransform π (smoothedKernel σ Φ) =
      (groupFourierTransform π Φ).comp (measureFourierTransform π σ) := by
  ext v; let part (μ : Measure G) : G → H := fun x ↦ leftMeasureConv μ Φ x • π x⁻¹ v
  have hint : ∀ (μ : Measure G) [IsFiniteMeasure μ], Integrable (part μ) (haarMeasure G) :=
    fun μ _ ↦ integrable_smul_rep_inv hπ (memLp_one_iff_integrable.mp
      (memLp_leftMeasureConv μ le_rfl (memLp_one_iff_integrable.mpr hΦ))) v
  let rp := σ.re.toJordanDecomposition.posPart; let rn := σ.re.toJordanDecomposition.negPart
  let ip := σ.im.toJordanDecomposition.posPart; let in_ := σ.im.toJordanDecomposition.negPart
  have hre : Integrable (fun x ↦ part rp x - part rn x) (haarMeasure G) := (hint rp).sub (hint rn)
  have him : Integrable (fun x ↦ Complex.I • (part ip x - part in_ x)) (haarMeasure G) :=
    ((hint ip).sub (hint in_)).smul Complex.I
  rw [groupFourierTransform_apply hπ (integrable_smoothedKernel σ hΦ),
    ContinuousLinearMap.comp_apply, measureFourierTransform_apply hπ, complexIntegral_def,
    map_add, map_sub, map_smul, map_sub, ← integral_leftMeasureConv_rep_inv hπ rp hΦ,
    ← integral_leftMeasureConv_rep_inv hπ rn hΦ, ← integral_leftMeasureConv_rep_inv hπ ip hΦ,
    ← integral_leftMeasureConv_rep_inv hπ in_ hΦ, ← integral_sub (hint rp) (hint rn),
    ← integral_sub (hint ip) (hint in_), ← integral_smul, ← integral_add hre him]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only [part, rp, rn, ip, in_]
    rw [smoothedKernel_def, leftComplexMeasureConv_def, complexIntegral_def]
    simp only [leftMeasureConv_def, add_smul, sub_smul, smul_sub, smul_assoc])

/-- **Convolution anti-homomorphism**: $\widehat{f * g}(\pi) = \widehat{g}(\pi) \circ
\widehat{f}(\pi)$ for $f, g \in L^1(G)$. -/
theorem groupFourierTransform_haarConv {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    {f g : G → ℂ} (hf : Integrable f (haarMeasure G)) (hg : Integrable g (haarMeasure G)) :
    groupFourierTransform π (haarConv f g) =
      (groupFourierTransform π g).comp (groupFourierTransform π f) := by
  have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have hg1 := memLp_one_iff_integrable.mpr hg; let gLp := hg1.toLp g
  have hae : smoothedKernel (ofIntegrable f hf) g =ᵐ[haarMeasure G] haarConv f g := by
    have h1 := leftComplexMeasureConvCLM_coeFn (ofIntegrable f hf) 1 gLp
    rw [DFunLike.congr_fun (leftComplexMeasureConvCLM_ofIntegrable (E := ℂ) f hf 1) gLp] at h1
    filter_upwards [h1, haarConvCLM_coeFn f hf 1 gLp,
      leftComplexMeasureConv_congr_ae (ofIntegrable f hf) hg1.coeFn_toLp,
      haarConv_congr_ae f hg1.coeFn_toLp] with _ hx1 hx2 hx3 hx4
    rw [smoothedKernel_def, ← hx3, ← hx1, hx2, hx4]
  rw [← groupFourierTransform_congr_ae hπ (integrable_smoothedKernel _ hg) hae,
    groupFourierTransform_smoothedKernel hπ _ hg, measureFourierTransform_ofIntegrable hπ hf]
end FourierTransforms

/-! ### Plancherel Families and Rockland Spectral Resolutions -/

section PlancherelAndRockland
/-- Pullback of a bounded Borel symbol along scaling $t \mapsto c \cdot t$. -/
noncomputable def dilateSymbol (c : ℝ) (m : BoundedBorelFunction ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.compStarAlgHom' (fun t : ℝ ↦ c * t) (measurable_const.mul measurable_id) m
@[simp, grind =] theorem dilateSymbol_apply (c : ℝ) (m : BoundedBorelFunction ℝ) (t : ℝ) :
    dilateSymbol c m t = m (c * t) := BoundedBorelFunction.compStarAlgHom'_apply _ _ m t
private theorem continuous_dilateSymbol (c : ℝ) : Continuous (dilateSymbol c) :=
  continuous_iff_continuousAt.mpr fun m ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun m' hm' ↦ by
      rw [dist_eq_norm] at hm' ⊢
      exact lt_of_le_of_lt ((BoundedBorelFunction.norm_le (norm_nonneg _)).mpr fun t ↦ by
        simpa [dilateSymbol_apply] using BoundedBorelFunction.norm_coe_le_norm (m' - m) (c * t))
        hm'⟩
/-- Bundle a compactly supported continuous real function as a `BoundedBorelFunction ℝ`. -/
noncomputable def boundedBorelOfCompactContinuous (m : ℝ → ℝ) (hm_cont : Continuous m)
    (hm_supp : HasCompactSupport m) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun t ↦ (m t : ℂ))
    (Complex.continuous_ofReal.comp hm_cont).measurable <| by
      obtain ⟨C, hC⟩ := hm_supp.exists_bound_of_continuous hm_cont
      exact ⟨max 0 C, le_max_left 0 C, fun t ↦ by
        rw [Complex.norm_real]; exact (hC t).trans (le_max_right 0 C)⟩
@[simp, grind =] theorem boundedBorelOfCompactContinuous_apply (m : ℝ → ℝ) (hm_cont : Continuous m)
    (hm_supp : HasCompactSupport m) (t : ℝ) :
    boundedBorelOfCompactContinuous m hm_cont hm_supp t = (m t : ℂ) :=
  BoundedBorelFunction.ofFunction_apply _ _ _ t
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type*} [MeasurableSpace X] {H : X → Type*}
  [∀ ξ, NormedAddCommGroup (H ξ)] [∀ ξ, InnerProductSpace ℂ (H ξ)] [∀ ξ, CompleteSpace (H ξ)]
/-- A measurable family of strongly continuous unitary representations $(\pi_\xi)_{\xi \in X}$
with a $\sigma$-finite Plancherel measure $\mu_{\mathrm{Pl}}$ forms a **Plancherel family** for
$G$ if for all $f \in L^1(G) \cap L^2(G)$, $\widehat{f}(\pi_\xi)$ is Hilbert–Schmidt a.e. and
$\int_G \|f\|^2 = \int_X \|\widehat{f}(\pi_\xi)\|_{\mathrm{HS}}^2\,d\mu_{\mathrm{Pl}}$. -/
def IsPlancherelFamily [HomogeneousGroup G] (μPl : Measure X)
    (π : ∀ ξ : X, G →* (H ξ →L[ℂ] H ξ)) : Prop :=
  SigmaFinite μPl ∧ (∀ ξ : X, IsStronglyContinuousUnitary (π ξ)) ∧
    ∀ f : G → ℂ, Integrable f (haarMeasure G) → MemLp f 2 (haarMeasure G) →
      (∀ᵐ ξ ∂μPl, (groupFourierTransform (π ξ) f).IsHilbertSchmidt) ∧
      Integrable (fun ξ : X ↦ (groupFourierTransform (π ξ) f).hilbertSchmidtNorm ^ 2) μPl ∧
      ∫ x : G, ‖f x‖ ^ 2 ∂haarMeasure G =
        ∫ ξ : X, (groupFourierTransform (π ξ) f).hilbertSchmidtNorm ^ 2 ∂μPl
@[simp, grind =] theorem isPlancherelFamily_iff [HomogeneousGroup G] {μPl : Measure X}
    {π : ∀ ξ : X, G →* (H ξ →L[ℂ] H ξ)} : IsPlancherelFamily μPl π ↔
      SigmaFinite μPl ∧ (∀ ξ : X, IsStronglyContinuousUnitary (π ξ)) ∧
        ∀ f : G → ℂ, Integrable f (haarMeasure G) → MemLp f 2 (haarMeasure G) →
          (∀ᵐ ξ ∂μPl, (groupFourierTransform (π ξ) f).IsHilbertSchmidt) ∧
          Integrable (fun ξ : X ↦ (groupFourierTransform (π ξ) f).hilbertSchmidtNorm ^ 2) μPl ∧
          ∫ x : G, ‖f x‖ ^ 2 ∂haarMeasure G =
            ∫ ξ : X, (groupFourierTransform (π ξ) f).hilbertSchmidtNorm ^ 2 ∂μPl := Iff.rfl
/-- A **positive Rockland spectral family** of homogeneous degree $\nu > 0$ on a smooth
homogeneous group $G$: a Plancherel family $(\mu_{\mathrm{Pl}}, \pi_\xi)$ with spectral PVMs
$E_\xi$ on $[0, \infty)$, Plancherel-a.e. trivial kernel at $0$, unitary dilation covariance, and
smooth functional calculus for $m \in C_c^\infty((0, \infty))$. -/
def IsRocklandSpectralFamily [SmoothHomogeneousGroup G] (μPl : Measure X)
    (π : ∀ ξ : X, G →* (H ξ →L[ℂ] H ξ)) (E : ∀ ξ : X, ProjValMeasure ℝ (H ξ)) (ν : ℝ) : Prop :=
  0 < ν ∧ IsPlancherelFamily μPl π ∧
    (∀ ξ : X, (E ξ).proj (Set.Iio (0 : ℝ)) measurableSet_Iio = 0) ∧
    (∀ᵐ ξ ∂μPl, (E ξ).proj {0} (measurableSet_singleton (0 : ℝ)) = 0) ∧
    (∀ (ξ : X) {r : ℝ}, 0 < r → ∃ (ξ' : X) (U : H ξ ≃ₗᵢ[ℂ] H ξ'),
      (∀ x : G, U.toLinearIsometry.toContinuousLinearMap.comp (π ξ (dilation r x)) =
        (π ξ' x).comp U.toLinearIsometry.toContinuousLinearMap) ∧
      ∀ (s : Set ℝ) (hs : MeasurableSet s), U.toLinearIsometry.toContinuousLinearMap.comp
        ((E ξ).proj ((fun t : ℝ ↦ r ^ ν * t) ⁻¹' s) ((measurable_const.mul measurable_id) hs)) =
          ((E ξ').proj s hs).comp U.toLinearIsometry.toContinuousLinearMap) ∧
    (∀ (m : ℝ → ℝ) (hm_cd : ContDiff ℝ (⊤ : ℕ∞) m) (hm_supp : HasCompactSupport m),
      tsupport m ⊆ Set.Ioi (0 : ℝ) → ∃ φ : G → ℂ, IsSmoothRapidDecay φ ∧
        ∀ ξ : X, groupFourierTransform (π ξ) φ =
          (E ξ).integral (boundedBorelOfCompactContinuous m hm_cd.continuous hm_supp))
@[simp, grind =] theorem isRocklandSpectralFamily_iff [SmoothHomogeneousGroup G] {μPl : Measure X}
    {π : ∀ ξ : X, G →* (H ξ →L[ℂ] H ξ)} {E : ∀ ξ : X, ProjValMeasure ℝ (H ξ)} {ν : ℝ} :
    IsRocklandSpectralFamily μPl π E ν ↔ 0 < ν ∧ IsPlancherelFamily μPl π ∧
      (∀ ξ : X, (E ξ).proj (Set.Iio (0 : ℝ)) measurableSet_Iio = 0) ∧
      (∀ᵐ ξ ∂μPl, (E ξ).proj {0} (measurableSet_singleton (0 : ℝ)) = 0) ∧
      (∀ (ξ : X) {r : ℝ}, 0 < r → ∃ (ξ' : X) (U : H ξ ≃ₗᵢ[ℂ] H ξ'),
        (∀ x : G, U.toLinearIsometry.toContinuousLinearMap.comp (π ξ (dilation r x)) =
          (π ξ' x).comp U.toLinearIsometry.toContinuousLinearMap) ∧
        ∀ (s : Set ℝ) (hs : MeasurableSet s), U.toLinearIsometry.toContinuousLinearMap.comp
          ((E ξ).proj ((fun t : ℝ ↦ r ^ ν * t) ⁻¹' s) ((measurable_const.mul measurable_id) hs)) =
            ((E ξ').proj s hs).comp U.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ (m : ℝ → ℝ) (hm_cd : ContDiff ℝ (⊤ : ℕ∞) m) (hm_supp : HasCompactSupport m),
        tsupport m ⊆ Set.Ioi (0 : ℝ) → ∃ φ : G → ℂ, IsSmoothRapidDecay φ ∧
          ∀ ξ : X, groupFourierTransform (π ξ) φ =
            (E ξ).integral (boundedBorelOfCompactContinuous m hm_cd.continuous hm_supp)) := Iff.rfl
section Intertwine
variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
private abbrev lieCLM (U : H₁ ≃ₗᵢ[ℂ] H₂) : H₁ →L[ℂ] H₂ := U.toLinearIsometry.toContinuousLinearMap
/-- Unitary intertwining of projection-valued measures transfers to dilated bounded Borel
functional calculus integrals. -/
theorem pvm_intertwine_integral (P₁ : ProjValMeasure ℝ H₁) (P₂ : ProjValMeasure ℝ H₂)
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (c : ℝ)
    (hproj : ∀ (s : Set ℝ) (hs : MeasurableSet s),
      U.toLinearIsometry.toContinuousLinearMap.comp
        (P₁.proj ((fun t : ℝ ↦ c * t) ⁻¹' s) ((measurable_const.mul measurable_id) hs)) =
        (P₂.proj s hs).comp U.toLinearIsometry.toContinuousLinearMap)
    (m : BoundedBorelFunction ℝ) :
    U.toLinearIsometry.toContinuousLinearMap.comp (P₁.integral (dilateSymbol c m)) =
      (P₂.integral m).comp U.toLinearIsometry.toContinuousLinearMap := by
  let L := U.toLinearIsometry.toContinuousLinearMap
  induction m using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp =>
    exact isClosed_eq ((ContinuousLinearMap.compL ℂ H₁ H₁ H₂ L).continuous.comp
      (P₁.continuous_integral.comp (continuous_dilateSymbol c)))
      (((ContinuousLinearMap.compL ℂ H₁ H₂ H₂).flip L).continuous.comp P₂.continuous_integral)
  | ih s =>
    induction s using SimpleFunc.induction with
    | @const a B hB =>
      rw [SimpleFunc.const_zero, BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
        show dilateSymbol c (a • BoundedBorelFunction.indicator B hB 1) =
          a • BoundedBorelFunction.indicator ((fun t : ℝ ↦ c * t) ⁻¹' B)
            ((measurable_const.mul measurable_id) hB) 1 by
          ext t; by_cases ht : c * t ∈ B <;> simp [ht], map_smul, map_smul, P₁.integral_indicator,
        P₂.integral_indicator, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
        hproj B hB]
    | add _ hs₁ hs₂ =>
      rw [map_add, show ∀ m₁ m₂, dilateSymbol c (m₁ + m₂) = dilateSymbol c m₁ + dilateSymbol c m₂
          from fun _ _ ↦ by ext; simp, map_add, map_add, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.add_comp, hs₁, hs₂]
private theorem groupFourierTransform_intertwine [HomogeneousGroup G]
    {π₁ : G →* (H₁ →L[ℂ] H₁)} {π₂ : G →* (H₂ →L[ℂ] H₂)} (hπ₁ : IsStronglyContinuousUnitary π₁)
    (hπ₂ : IsStronglyContinuousUnitary π₂) (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (hU : ∀ x : G, (lieCLM U).comp (π₁ x) = (π₂ x).comp (lieCLM U)) {f : G → ℂ}
    (hf : Integrable f (haarMeasure G)) :
    (lieCLM U).comp (groupFourierTransform π₁ f) =
      (groupFourierTransform π₂ f).comp (lieCLM U) := by
  ext v; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    groupFourierTransform_apply hπ₁ hf, groupFourierTransform_apply hπ₂ hf,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_rep_inv hπ₁ hf v)]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [map_smul]; congr 1; exact DFunLike.congr_fun (hU x⁻¹) v)
private theorem measureFourierTransform_intertwine [HomogeneousGroup G]
    {π₁ : G →* (H₁ →L[ℂ] H₁)} {π₂ : G →* (H₂ →L[ℂ] H₂)} (hπ₁ : IsStronglyContinuousUnitary π₁)
    (hπ₂ : IsStronglyContinuousUnitary π₂) (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (hU : ∀ x : G, (lieCLM U).comp (π₁ x) = (π₂ x).comp (lieCLM U)) (σ : ComplexMeasure G) :
    (lieCLM U).comp (measureFourierTransform π₁ σ) =
      (measureFourierTransform π₂ σ).comp (lieCLM U) := by
  ext v; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    measureFourierTransform_apply hπ₁, measureFourierTransform_apply hπ₂, complexIntegral_def,
    complexIntegral_def, map_add, map_sub, map_smul, map_sub]
  have hp : ∀ (μ : Measure G) [IsFiniteMeasure μ], lieCLM U (∫ x : G, π₁ x⁻¹ v ∂μ) =
      ∫ x : G, π₂ x⁻¹ (lieCLM U v) ∂μ := fun μ _ ↦
    (ContinuousLinearMap.integral_comp_comm _ (integrable_rep_inv_measure hπ₁ μ v)).symm.trans
      (integral_congr_ae (.of_forall fun x ↦ DFunLike.congr_fun (hU x⁻¹) v))
  rw [hp, hp, hp, hp]
private theorem adjoint_intertwine (U : H₁ ≃ₗᵢ[ℂ] H₂) {A₁ : H₁ →L[ℂ] H₁} {A₂ : H₂ →L[ℂ] H₂}
    (h : (lieCLM U).comp A₁ = A₂.comp (lieCLM U)) :
    (lieCLM U).comp (adjoint A₁) = (adjoint A₂).comp (lieCLM U) := by
  ext v; refine ext_inner_left ℂ fun w ↦ ?_
  have h1 : ⟪w, U (adjoint A₁ v)⟫_ℂ = ⟪U.symm w, adjoint A₁ v⟫_ℂ := by
    simpa [U.apply_symm_apply] using U.inner_map_map (U.symm w) (adjoint A₁ v)
  have h2 : U (A₁ (U.symm w)) = A₂ w := by
    simpa [U.apply_symm_apply] using DFunLike.congr_fun h (U.symm w)
  change ⟪w, U (adjoint A₁ v)⟫_ℂ = ⟪w, adjoint A₂ (U v)⟫_ℂ
  rw [h1, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← U.inner_map_map (A₁ (U.symm w)) v, h2]
omit [CompleteSpace H₁] [CompleteSpace H₂] in
private theorem opNorm_eq_of_intertwine (U : H₁ ≃ₗᵢ[ℂ] H₂) {A₁ : H₁ →L[ℂ] H₁} {A₂ : H₂ →L[ℂ] H₂}
    (h : (lieCLM U).comp A₁ = A₂.comp (lieCLM U)) : ‖A₁‖ = ‖A₂‖ := le_antisymm
  (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A₂) fun v ↦ by
    have hv : U (A₁ v) = A₂ (U v) := DFunLike.congr_fun h v
    rw [← U.norm_map (A₁ v), hv]; exact (A₂.le_opNorm (U v)).trans_eq (by rw [U.norm_map]))
  (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A₁) fun w ↦ by
    have hw : U (A₁ (U.symm w)) = A₂ w := by
      simpa [U.apply_symm_apply] using DFunLike.congr_fun h (U.symm w)
    rw [← hw, U.norm_map]; exact (A₁.le_opNorm (U.symm w)).trans_eq (by rw [U.symm.norm_map]))
end Intertwine
/-- **Spectral dilation law**: if $\varphi \in L^1(G)$ represents $m(\pi_\xi(\mathcal{R}))$, then
$\varphi_r(x) = r^{-Q} \varphi(\delta_{r^{-1}}(x))$ ($r > 0$) represents
$m(r^\nu \pi_\xi(\mathcal{R}))$. -/
theorem groupFourierTransform_dilated_spectralKernel [SmoothHomogeneousGroup G]
    {μPl : Measure X} {π : ∀ ξ : X, G →* (H ξ →L[ℂ] H ξ)} {E : ∀ ξ : X, ProjValMeasure ℝ (H ξ)}
    {ν : ℝ} (hR : IsRocklandSpectralFamily μPl π E ν) {m : BoundedBorelFunction ℝ} {φ : G → ℂ}
    (hφ : Integrable φ (haarMeasure G))
    (hrep : ∀ ξ : X, groupFourierTransform (π ξ) φ = (E ξ).integral m) {r : ℝ} (hr : 0 < r)
    (ξ : X) : groupFourierTransform (π ξ) (dilatedKernel r φ) =
      (E ξ).integral (dilateSymbol (r ^ ν) m) := by
  obtain ⟨ξ', U, hUπ, hUE⟩ := hR.2.2.2.2.1 ξ hr
  have h1 : (lieCLM U).comp (groupFourierTransform (π ξ) (dilatedKernel r φ)) =
      ((E ξ').integral m).comp (lieCLM U) := by
    rw [groupFourierTransform_dilatedKernel (hR.2.1.2.1 ξ) hr hφ,
      groupFourierTransform_intertwine ((hR.2.1.2.1 ξ).dilateRep hr) (hR.2.1.2.1 ξ') U hUπ hφ,
      hrep ξ']
  ext v; exact U.injective (by
    simpa [ContinuousLinearMap.comp_apply] using (DFunLike.congr_fun h1 v).trans
      (DFunLike.congr_fun (pvm_intertwine_integral (E ξ) (E ξ') U (r ^ ν) hUE m) v).symm)
end PlancherelAndRockland

/-! ### standard Lean axioms Smooth Dyadic Partition of Unity on `(0, ∞)` -/

section DyadicPartition
private noncomputable def unitBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
private noncomputable def unitBumpSum (s : ℝ) : ℝ := ∑' j : ℤ, unitBump (s - (j : ℝ))
private theorem unitBump_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ |s|) : unitBump s = 0 := by
  by_contra hne; have hmem : s ∈ Function.support unitBump := hne
  rw [unitBump.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  exact not_lt.mpr hs hmem
private theorem unitBump_shift_eq_zero {s : ℝ} {j : ℤ} (hj : j ≠ ⌊s⌋ ∧ j ≠ ⌊s⌋ + 1) :
    unitBump (s - (j : ℝ)) = 0 := by
  refine unitBump_eq_zero_of_one_le ?_; have := Int.floor_le s; have := Int.lt_floor_add_one s
  rcases lt_or_gt_of_ne hj.1 with h1 | h2
  · have : (j : ℝ) ≤ (⌊s⌋ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt h1
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (⌊s⌋ : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast (by omega : ⌊s⌋ + 2 ≤ j)
    rw [abs_of_neg (by linarith)]; linarith
private theorem unitBumpSum_eq_finset (s : ℝ) {F : Finset ℤ}
    (h1 : ⌊s⌋ ∈ F) (h2 : ⌊s⌋ + 1 ∈ F) : unitBumpSum s = ∑ j ∈ F, unitBump (s - (j : ℝ)) :=
  tsum_eq_sum fun _ hj ↦ unitBump_shift_eq_zero ⟨fun h ↦ hj (h ▸ h1), fun h ↦ hj (h ▸ h2)⟩
private theorem one_le_unitBumpSum (s : ℝ) : 1 ≤ unitBumpSum s := by
  rw [unitBumpSum_eq_finset s (F := {⌊s⌋, ⌊s⌋ + 1}) (by simp) (by simp), Finset.sum_pair (by omega)]
  have := Int.floor_le s; have := Int.lt_floor_add_one s; have hrIn : unitBump.rIn = 1 / 2 := rfl
  by_cases hmid : s - (⌊s⌋ : ℝ) ≤ 1 / 2
  · linarith [unitBump.nonneg (x := s - ((⌊s⌋ + 1 : ℤ) : ℝ)), unitBump.one_of_mem_closedBall
      (x := s - (⌊s⌋ : ℝ)) (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hrIn,
          abs_of_nonneg (by linarith)]; exact hmid)]
  · linarith [unitBump.nonneg (x := s - (⌊s⌋ : ℝ)), unitBump.one_of_mem_closedBall
      (x := s - ((⌊s⌋ + 1 : ℤ) : ℝ)) (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hrIn]
        push_cast; rw [abs_of_neg (by linarith)]; linarith)]
private theorem unitBumpSum_add_int (s : ℝ) (k : ℤ) : unitBumpSum (s + (k : ℝ)) = unitBumpSum s :=
  (Equiv.addRight k).tsum_eq _ |>.symm.trans <| tsum_congr fun _ ↦ by
    simp only [Equiv.coe_addRight, Int.cast_add]; ring_nf
private theorem contDiff_unitBumpSum : ContDiff ℝ (⊤ : ℕ∞) unitBumpSum := by
  rw [contDiff_iff_contDiffAt]; intro s₀
  refine (ContDiff.sum fun (j : ℤ) (_ : j ∈ Finset.Icc (⌊s₀⌋ - 1) (⌊s₀⌋ + 2)) ↦
    unitBump.contDiff.comp (contDiff_id.sub (contDiff_const (c := (j : ℝ))))
    ).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : s₀ - 1 / 2 < s₀) (by linarith : s₀ < s₀ + 1 / 2)]
    with s hs
  have := Int.floor_le s₀; have := Int.lt_floor_add_one s₀
  have hlow : ⌊s₀⌋ - 1 ≤ ⌊s⌋ := Int.le_floor.mpr (by push_cast; linarith [hs.1])
  have hhi : ⌊s⌋ ≤ ⌊s₀⌋ + 1 := Int.floor_le_iff.mpr (by push_cast; linarith [hs.2])
  exact unitBumpSum_eq_finset s (Finset.mem_Icc.mpr ⟨hlow, by omega⟩)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
/-- Explicit $C^\infty$ **dyadic partition-of-unity bump** on $(0, \infty)$ adapted to $\nu > 0$,
supported in $[2^{-\nu}, 2^\nu]$ with $\sum_{j \in \mathbb{Z}} \Phi(2^{j\nu} t) = 1$ ($t > 0$). -/
noncomputable def dyadicBump (ν t : ℝ) : ℝ :=
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  if 0 < t then b (Real.log t / (ν * Real.log 2)) /
    ∑' j : ℤ, b (Real.log t / (ν * Real.log 2) - (j : ℝ)) else 0
/-- Definitional unfolding of `dyadicBump`. -/
theorem dyadicBump_def (ν t : ℝ) : dyadicBump ν t =
    let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    if 0 < t then b (Real.log t / (ν * Real.log 2)) /
      ∑' j : ℤ, b (Real.log t / (ν * Real.log 2) - (j : ℝ)) else 0 := rfl
private theorem dyadicBump_eq (ν t : ℝ) : dyadicBump ν t = if 0 < t then
    unitBump (Real.log t / (ν * Real.log 2)) / unitBumpSum (Real.log t / (ν * Real.log 2))
  else 0 := rfl
/-- Nonnegativity of `dyadicBump`. -/
theorem dyadicBump_nonneg (ν t : ℝ) : 0 ≤ dyadicBump ν t := by
  rw [dyadicBump_eq]; split_ifs
  · exact div_nonneg unitBump.nonneg (zero_le_one.trans (one_le_unitBumpSum _))
  · exact le_rfl
/-- Upper bound `dyadicBump ν t ≤ 1`. -/
theorem dyadicBump_le_one (ν t : ℝ) : dyadicBump ν t ≤ 1 := by
  rw [dyadicBump_eq]; split_ifs
  · refine (div_le_one (zero_lt_one.trans_le (one_le_unitBumpSum _))).mpr ?_
    simpa [unitBumpSum] using (summable_of_ne_finset_zero (f := fun j : ℤ ↦
      unitBump (Real.log t / (ν * Real.log 2) - (j : ℝ))) (s := {⌊Real.log t / (ν * Real.log 2)⌋,
        ⌊Real.log t / (ν * Real.log 2)⌋ + 1}) fun j hj ↦ unitBump_shift_eq_zero
      ⟨fun h ↦ hj (by simp [h]), fun h ↦ hj (by simp [h])⟩).le_tsum (0 : ℤ)
      (fun _ _ ↦ unitBump.nonneg)
  · exact zero_le_one
/-- `dyadicBump ν` vanishes outside the open dyadic interval $(2^{-\nu}, 2^\nu)$. -/
theorem dyadicBump_eq_zero_of_notMem_Ioo {ν t : ℝ} (hν : 0 < ν)
    (ht : t ∉ Set.Ioo ((2 : ℝ) ^ (-ν)) ((2 : ℝ) ^ ν)) : dyadicBump ν t = 0 := by
  rw [dyadicBump_eq]; split_ifs with hpos
  · suffices 1 ≤ |Real.log t / (ν * Real.log 2)| by rw [unitBump_eq_zero_of_one_le this, zero_div]
    have hd : 0 < ν * Real.log 2 := mul_pos hν (Real.log_pos one_lt_two)
    rw [abs_div, abs_of_pos hd, one_le_div hd]; by_cases hle : t ≤ (2 : ℝ) ^ (-ν)
    · have := (Real.log_le_log hpos hle).trans_eq (Real.log_rpow zero_lt_two (-ν))
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hge : (2 : ℝ) ^ ν ≤ t := by by_contra hlt; exact ht ⟨not_le.mp hle, not_le.mp hlt⟩
      have := (Real.log_rpow zero_lt_two ν).symm.trans_le
        (Real.log_le_log (Real.rpow_pos_of_pos zero_lt_two _) hge)
      rw [abs_of_nonneg (by linarith)]; exact this
  · rfl
/-- The topological support of `dyadicBump ν` lies inside $[2^{-\nu}, 2^\nu]$. -/
theorem tsupport_dyadicBump_subset {ν : ℝ} (hν : 0 < ν) :
    tsupport (dyadicBump ν) ⊆ Set.Icc ((2 : ℝ) ^ (-ν)) ((2 : ℝ) ^ ν) :=
  closure_minimal (fun _ ht ↦ Ioo_subset_Icc_self (by
    by_contra hnot; exact ht (dyadicBump_eq_zero_of_notMem_Ioo hν hnot))) isClosed_Icc
/-- `dyadicBump ν` has compact support for every $\nu > 0$. -/
theorem hasCompactSupport_dyadicBump {ν : ℝ} (hν : 0 < ν) : HasCompactSupport (dyadicBump ν) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_dyadicBump_subset hν)
/-- `dyadicBump ν` is $C^\infty$ on $\mathbb{R}$ for every $\nu > 0$. -/
theorem contDiff_dyadicBump {ν : ℝ} (hν : 0 < ν) : ContDiff ℝ (⊤ : ℕ∞) (dyadicBump ν) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ unitBump s / unitBumpSum s) := unitBump.contDiff.div
    contDiff_unitBumpSum fun s ↦ (zero_lt_one.trans_le (one_le_unitBumpSum s)).ne'
  rw [contDiff_iff_contDiffAt]; intro t; by_cases ht : 0 < t
  · exact (hcd.contDiffAt.comp t ((Real.contDiffAt_log.mpr ht.ne').div_const (ν * Real.log 2))
      ).congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds ht] with u hu
                                  simp [dyadicBump_eq, show 0 < u from hu])
  · exact contDiffAt_const.congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds
        (lt_of_le_of_lt (not_lt.mp ht) (Real.rpow_pos_of_pos zero_lt_two (-ν)))] with u hu
      exact dyadicBump_eq_zero_of_notMem_Ioo hν fun hm ↦ not_lt.mpr hm.1.le hu)
private theorem dyadicBump_dilate_eq {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (j : ℤ) :
    dyadicBump ν ((2 : ℝ) ^ ((j : ℝ) * ν) * t) =
      unitBump (Real.log t / (ν * Real.log 2) + (j : ℝ)) /
        unitBumpSum (Real.log t / (ν * Real.log 2)) := by
  have hpos := mul_pos (Real.rpow_pos_of_pos zero_lt_two ((j : ℝ) * ν)) ht
  have hd : ν * Real.log 2 ≠ 0 := mul_ne_zero hν.ne' (Real.log_pos one_lt_two).ne'
  have harg : Real.log ((2 : ℝ) ^ ((j : ℝ) * ν) * t) / (ν * Real.log 2) =
      Real.log t / (ν * Real.log 2) + (j : ℝ) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos zero_lt_two _).ne' ht.ne', Real.log_rpow zero_lt_two]
    field_simp [hd]; ring
  simp only [dyadicBump_eq, hpos, ↓reduceIte, harg, unitBumpSum_add_int]
/-- **Exact smooth dyadic partition of unity**: $\sum_{j \in \mathbb{Z}} \Phi(2^{j\nu} t) = 1$
for every $\nu > 0$ and $t > 0$. -/
theorem tsum_dyadicBump_eq_one {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    ∑' j : ℤ, dyadicBump ν ((2 : ℝ) ^ ((j : ℝ) * ν) * t) = 1 := by
  simp_rw [dyadicBump_dilate_eq hν ht, tsum_div_const]
  rw [show ∑' j : ℤ, unitBump (Real.log t / (ν * Real.log 2) + (j : ℝ)) =
      unitBumpSum (Real.log t / (ν * Real.log 2)) by
    rw [unitBumpSum, ← (Equiv.neg ℤ).tsum_eq]; exact tsum_congr fun _ ↦ by simp [sub_eq_add_neg],
    div_self (zero_lt_one.trans_le (one_le_unitBumpSum _)).ne']
/-- `dyadicBump ν` bundled as a `BoundedBorelFunction ℝ`. -/
noncomputable def dyadicBumpSymbol (ν : ℝ) (hν : 0 < ν) : BoundedBorelFunction ℝ :=
  boundedBorelOfCompactContinuous (dyadicBump ν) (contDiff_dyadicBump hν).continuous
    (hasCompactSupport_dyadicBump hν)
@[simp, grind =] theorem dyadicBumpSymbol_apply (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    dyadicBumpSymbol ν hν t = (dyadicBump ν t : ℂ) := boundedBorelOfCompactContinuous_apply _ _ _ t
end DyadicPartition

/-! ### Fractional Rockland Power Bounds, Spectral Decay, and $L^2$ Bounds -/

section SpectralDecayAndSquareFunction
/-- Truncated spectral power symbol $\lambda \mapsto \mathbf{1}_{[\varepsilon, R]}(\lambda)
\lambda^\alpha$ ($\varepsilon > 0$) as a `BoundedBorelFunction ℝ`. -/
noncomputable def truncPow (α : ℝ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction ((Set.Icc ε R).indicator fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ))
    ((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const α)).indicator
      measurableSet_Icc)
    ⟨max (ε ^ α) (max 0 R ^ α), by positivity, fun t ↦ by
      by_cases ht : t ∈ Set.Icc ε R
      · rw [Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (hε.le.trans ht.1) α)]
        by_cases hα : 0 ≤ α
        · exact (Real.rpow_le_rpow (hε.le.trans ht.1) (ht.2.trans (le_max_right 0 R)) hα).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hε ht.1 (le_of_not_ge hα)).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem ht, norm_zero]; positivity⟩
/-- Pointwise evaluation of `truncPow`. -/
theorem truncPow_def (α : ℝ) {ε : ℝ} (hε : 0 < ε) (R t : ℝ) :
    truncPow α hε R t = (Set.Icc ε R).indicator (fun u : ℝ ↦ ((u ^ α : ℝ) : ℂ)) t :=
  BoundedBorelFunction.ofFunction_apply _ _ _ t
theorem truncPow_apply_of_mem (α : ℝ) {ε R t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Icc ε R) :
    truncPow α hε R t = ((t ^ α : ℝ) : ℂ) := by simp [truncPow, Set.indicator_of_mem ht]
theorem truncPow_apply_of_notMem (α : ℝ) {ε R t : ℝ} (hε : 0 < ε) (ht : t ∉ Set.Icc ε R) :
    truncPow α hε R t = 0 := by simp [truncPow, Set.indicator_of_notMem ht]
/-- Open dyadic spectral interval $I_m = (2^{-(m+1)\nu}, 2^{-(m-1)\nu})$. -/
noncomputable def dyadicSpectralInterval (ν : ℝ) (m : ℤ) : Set ℝ :=
  Set.Ioo ((2 : ℝ) ^ (-(((m : ℝ) + 1) * ν))) ((2 : ℝ) ^ (-(((m : ℝ) - 1) * ν)))
/-- Definitional unfolding of `dyadicSpectralInterval`. -/
theorem dyadicSpectralInterval_def (ν : ℝ) (m : ℤ) : dyadicSpectralInterval ν m =
    Set.Ioo ((2 : ℝ) ^ (-(((m : ℝ) + 1) * ν))) ((2 : ℝ) ^ (-(((m : ℝ) - 1) * ν))) := rfl
theorem measurableSet_dyadicSpectralInterval (ν : ℝ) (m : ℤ) :
    MeasurableSet (dyadicSpectralInterval ν m) := measurableSet_Ioo
private noncomputable def dyadicSym (ν : ℝ) (hν : 0 < ν) (m : ℤ) : BoundedBorelFunction ℝ :=
  dilateSymbol ((2 : ℝ) ^ ((m : ℝ) * ν)) (dyadicBumpSymbol ν hν)
private theorem rpow_two_sq (r : ℝ) : ((2 : ℝ) ^ r) ^ 2 = (2 : ℝ) ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
private theorem mem_dyadicSpectralInterval_of_dilate_ne_zero {ν : ℝ} (hν : 0 < ν) (m : ℤ)
    {t : ℝ} (ht : dyadicSym ν hν m t ≠ 0) : t ∈ dyadicSpectralInterval ν m := by
  have hm : (2 : ℝ) ^ ((m : ℝ) * ν) * t ∈ Set.Ioo ((2 : ℝ) ^ (-ν)) ((2 : ℝ) ^ ν) := by
    by_contra hnot; exact ht (by simp [dyadicSym, dyadicBump_eq_zero_of_notMem_Ioo hν hnot])
  have hp : 0 < (2 : ℝ) ^ ((m : ℝ) * ν) := Real.rpow_pos_of_pos zero_lt_two _
  exact ⟨(mul_lt_mul_iff_right₀ hp).mp ((by rw [← Real.rpow_add zero_lt_two]; congr 1; ring :
    (2 : ℝ) ^ ((m : ℝ) * ν) * (2 : ℝ) ^ (-(((m : ℝ) + 1) * ν)) = (2 : ℝ) ^ (-ν)).trans_lt hm.1),
    (mul_lt_mul_iff_right₀ hp).mp (hm.2.trans_eq (by
      rw [← Real.rpow_add zero_lt_two]; congr 1; ring :
      (2 : ℝ) ^ ((m : ℝ) * ν) * (2 : ℝ) ^ (-(((m : ℝ) - 1) * ν)) = (2 : ℝ) ^ ν).symm)⟩
private theorem sum_geom_zabs_le {a : ℝ} (ha : 0 < a) (F : Finset ℤ) :
    ∑ d ∈ F, (2 : ℝ) ^ (-(a / 2) * |(d : ℝ)|) ≤ 2 / (1 - (2 : ℝ) ^ (-(a / 2))) := by
  let q : ℝ := (2 : ℝ) ^ (-(a / 2)); have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_two _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hpart : ∀ G : Finset ℤ, Set.InjOn Int.natAbs G →
      ∑ d ∈ G, (2 : ℝ) ^ (-(a / 2) * |(d : ℝ)|) ≤ (1 - q)⁻¹ := fun G hinj ↦ by
    classical
    rw [Finset.sum_congr rfl fun d _ ↦ by
        rw [show |(d : ℝ)| = (d.natAbs : ℝ) by rw [← Int.cast_abs, ← Int.natCast_natAbs,
          Int.cast_natCast], Real.rpow_mul zero_le_two, Real.rpow_natCast],
      ← Finset.sum_image (f := fun n : ℕ ↦ q ^ n) (g := Int.natAbs) fun _ hx _ hy h ↦ hinj hx hy h]
    exact ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hq0 _
      ).trans_eq (tsum_geometric_of_lt_one hq0 hq1)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun d : ℤ ↦ 0 ≤ d)]
  have h1 := hpart (F.filter fun d : ℤ ↦ 0 ≤ d) fun _ hx _ hy h ↦ by
    have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega
  have h2 := hpart (F.filter fun d : ℤ ↦ ¬ 0 ≤ d) fun _ hx _ hy h ↦ by
    have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega
  linarith [show (1 - q)⁻¹ + (1 - q)⁻¹ = 2 / (1 - q) by ring]
section SingleHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private noncomputable def dyadicProj (P : ProjValMeasure ℝ H) (ν : ℝ) (m : ℤ) : H →L[ℂ] H :=
  P.proj (dyadicSpectralInterval ν m) (measurableSet_dyadicSpectralInterval ν m)
private theorem hsNorm_comp_right_le {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) (B : H →L[ℂ] H) :
    (A.comp B).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm * ‖B‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H
  have h := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le (ContinuousLinearMap.id ℂ H) A B b
    (hA.hilbertSchmidtEnergy_ne_top b); rw [ContinuousLinearMap.id_comp] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hilbertSchmidtNorm_nonneg A)
    (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H))) (norm_nonneg B))
/-- Spectral-measure formulation of $\|R^\alpha A\|_{\mathrm{op}} \le M$:
$\left\|\left(\int_{[\varepsilon, R]} \lambda^\alpha\,dE(\lambda)\right) A\right\|_{\mathrm{op}}
\le M$ for all $\varepsilon > 0$ and $R \in \mathbb{R}$. -/
def SatisfiesRocklandPowerBound (E : ProjValMeasure ℝ H) (α M : ℝ) (A : H →L[ℂ] H) : Prop :=
  0 ≤ M ∧ ∀ {ε R : ℝ} (hε : 0 < ε), ‖(E.integral (truncPow α hε R)).comp A‖ ≤ M
@[simp, grind =] theorem satisfiesRocklandPowerBound_iff {E : ProjValMeasure ℝ H} {α M : ℝ}
    {A : H →L[ℂ] H} : SatisfiesRocklandPowerBound E α M A ↔
      0 ≤ M ∧ ∀ {ε R : ℝ} (hε : 0 < ε), ‖(E.integral (truncPow α hε R)).comp A‖ ≤ M := Iff.rfl
/-- The zero operator satisfies `SatisfiesRocklandPowerBound` for every nonnegative bound $M$. -/
theorem satisfiesRocklandPowerBound_zero (E : ProjValMeasure ℝ H) (α : ℝ)
    {M : ℝ} (hM : 0 ≤ M) : SatisfiesRocklandPowerBound E α M 0 := ⟨hM, fun _ ↦ by simpa using hM⟩
private theorem opNorm_dilateDyadic_comp_le (P : ProjValMeasure ℝ H) {ν a M : ℝ} (hν : 0 < ν)
    (ha : 0 < a) {A : H →L[ℂ] H} (hpos : SatisfiesRocklandPowerBound P (a / ν) M A)
    (hneg : SatisfiesRocklandPowerBound P (-(a / ν)) M A) (k : ℤ) :
    ‖(P.integral (dyadicSym ν hν k)).comp A‖ ≤ (2 : ℝ) ^ a * M * (2 : ℝ) ^ (-a * |(k : ℝ)|) := by
  let ε : ℝ := (2 : ℝ) ^ (-(((k : ℝ) + 1) * ν)); let R : ℝ := (2 : ℝ) ^ (-(((k : ℝ) - 1) * ν))
  have hε : 0 < ε := Real.rpow_pos_of_pos zero_lt_two _
  have hf : ∀ (α : ℝ) (hB : SatisfiesRocklandPowerBound P α M A) (C : ℝ) (hC : 0 ≤ C),
      (∀ t ∈ Set.Icc ε R, t ^ (-α) ≤ C) → ‖(P.integral (dyadicSym ν hν k)).comp A‖ ≤ C * M :=
    fun α hB C hC hbd ↦ by
      let g := dyadicSym ν hν k * truncPow (-α) hε R
      rw [show dyadicSym ν hν k = g * truncPow α hε R by
            ext t; by_cases ht : t ∈ Set.Icc ε R
            · simp only [g, mul_apply, truncPow_apply_of_mem _ hε ht]
              rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (hε.trans_le ht.1),
                neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, mul_one]
            · simp [g, truncPow_apply_of_notMem _ hε ht, show dyadicSym ν hν k t = 0 by
                by_contra hne; exact ht (Ioo_subset_Icc_self
                  (mem_dyadicSpectralInterval_of_dilate_ne_zero hν k hne))],
        map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      refine (opNorm_comp_le _ _).trans (mul_le_mul (P.norm_integral_le hC fun t ↦ ?_) (hB.2 hε)
        (norm_nonneg _) hC)
      by_cases ht : t ∈ Set.Icc ε R
      · have hp := hε.trans_le ht.1
        simp only [g, dyadicSym, mul_apply, dilateSymbol_apply, dyadicBumpSymbol_apply,
          truncPow_apply_of_mem _ hε ht, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (dyadicBump_nonneg _ _), abs_of_nonneg (Real.rpow_nonneg hp.le _)]
        exact (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) (dyadicBump_le_one _ _)).trans
          (hbd t ht)
      · simp [g, truncPow_apply_of_notMem _ hε ht, hC]
  by_cases hk : 0 ≤ k
  · refine (hf (-(a / ν)) hneg (R ^ (a / ν)) (by positivity) fun t ht ↦ by
      rw [neg_neg]; exact Real.rpow_le_rpow (hε.le.trans ht.1) ht.2 (div_nonneg ha.le hν.le)
    ).trans_eq ?_
    rw [show R ^ (a / ν) = (2 : ℝ) ^ a * (2 : ℝ) ^ (-a * |(k : ℝ)|) by
      rw [abs_of_nonneg (by exact_mod_cast hk : (0 : ℝ) ≤ k), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two]; congr 1; field_simp [hν.ne']; ring]; ring
  · refine (hf (a / ν) hpos (ε ^ (-(a / ν))) (by positivity) fun t ht ↦
      Real.rpow_le_rpow_of_nonpos hε ht.1 (neg_nonpos.mpr (div_nonneg ha.le hν.le))).trans_eq ?_
    rw [show ε ^ (-(a / ν)) = (2 : ℝ) ^ a * (2 : ℝ) ^ (-a * |(k : ℝ)|) by
      rw [abs_of_neg (by exact_mod_cast (not_le.mp hk) : (k : ℝ) < 0), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two]; congr 1; field_simp [hν.ne']; ring]; ring
private theorem pairwise_disjoint_dyadicSpectralInterval_parity {ν : ℝ} (hν : 0 < ν) (p : ℤ) :
    Pairwise (Disjoint on fun m : ℤ ↦ if m % 2 = p then dyadicSpectralInterval ν m else ∅) := by
  have hlt : ∀ {m₁ m₂ : ℤ}, m₁ < m₂ → m₁ % 2 = p → m₂ % 2 = p →
      Disjoint (dyadicSpectralInterval ν m₁) (dyadicSpectralInterval ν m₂) :=
    fun {m₁ m₂} _ _ _ ↦ Set.disjoint_left.mpr fun _ ht₁ ht₂ ↦ by
      have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) - 1 := by exact_mod_cast (by omega : m₁ + 1 ≤ m₂ - 1)
      linarith [ht₁.1, ht₂.2, Real.rpow_le_rpow_of_exponent_le one_le_two
        (show -(((m₂ : ℝ) - 1) * ν) ≤ -(((m₁ : ℝ) + 1) * ν) by nlinarith)]
  intro m₁ m₂ hne; dsimp only [Function.onFun]; split_ifs with h1 h2
  · rcases lt_or_gt_of_ne hne with h | h; exacts [hlt h h1 h2, (hlt h h2 h1).symm]
  all_goals simp
private theorem tsum_diag_dyadicSpectralInterval_le (P : ProjValMeasure ℝ H) {ν : ℝ} (hν : 0 < ν)
    (w : H) : ∑' m : ℤ, P.diag w (dyadicSpectralInterval ν m) ≤ 2 * ‖w‖ₑ ^ 2 := by
  have hp : ∀ p : ℤ, ∑' m : ℤ, P.diag w (if m % 2 = p then dyadicSpectralInterval ν m else ∅) ≤
      ‖w‖ₑ ^ 2 := fun p ↦ by
    rw [← measure_iUnion (pairwise_disjoint_dyadicSpectralInterval_parity hν p) fun m ↦ by
      split_ifs <;> [exact measurableSet_dyadicSpectralInterval ν m; exact .empty], ← P.diag_univ w]
    exact measure_mono (Set.subset_univ _)
  simp_rw [show ∀ m : ℤ, P.diag w (dyadicSpectralInterval ν m) =
      P.diag w (if m % 2 = 0 then dyadicSpectralInterval ν m else ∅) +
      P.diag w (if m % 2 = 1 then dyadicSpectralInterval ν m else ∅) from fun m ↦ by
        rcases Int.emod_two_eq_zero_or_one m with h | h <;> simp [h]]
  rw [tsum_add]; exact (add_le_add (hp 0) (hp 1)).trans_eq (two_mul _).symm
private theorem sum_norm_sq_dyadicProj_le (P : ProjValMeasure ℝ H) {ν : ℝ} (hν : 0 < ν)
    (F : Finset ℤ) (w : H) : ∑ m ∈ F, ‖dyadicProj P ν m w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [fun m ↦ show ENNReal.ofReal (‖dyadicProj P ν m w‖ ^ 2) =
      P.diag w (dyadicSpectralInterval ν m) by
    rw [dyadicProj, P.norm_sq_proj_apply, ENNReal.ofReal_toReal (measure_ne_top _ _)]]
  exact (sum_le_tsum F).trans (tsum_diag_dyadicSpectralInterval_le P hν w)
private theorem proj_comp_dilateDyadic (P : ProjValMeasure ℝ H) {ν : ℝ} (hν : 0 < ν) (m : ℤ) :
    (dyadicProj P ν m).comp (P.integral (dyadicSym ν hν m)) = P.integral (dyadicSym ν hν m) := by
  rw [dyadicProj, ← P.integral_indicator (measurableSet_dyadicSpectralInterval ν m),
    ← ContinuousLinearMap.mul_def, ← map_mul]
  congr 1; ext t; by_cases ht : t ∈ dyadicSpectralInterval ν m
  · simp [ht]
  · simp [ht, show dyadicSym ν hν m t = 0 by
      by_contra hne; exact ht (mem_dyadicSpectralInterval_of_dilate_ne_zero hν m hne)]
private theorem dilateDyadic_comp_proj (P : ProjValMeasure ℝ H) {ν : ℝ} (hν : 0 < ν) (m : ℤ) :
    (P.integral (dyadicSym ν hν m)).comp (dyadicProj P ν m) = P.integral (dyadicSym ν hν m) := by
  rw [dyadicProj, ← P.integral_indicator (measurableSet_dyadicSpectralInterval ν m),
    ← ContinuousLinearMap.mul_def, ← map_mul, mul_comm, map_mul, ContinuousLinearMap.mul_def,
    P.integral_indicator]; exact proj_comp_dilateDyadic P hν m
private noncomputable def dyadicRemSymbol (ν : ℝ) (hν : 0 < ν) (N : ℕ) : BoundedBorelFunction ℝ :=
  1 - ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dyadicSym ν hν m
private theorem dyadicRemSymbol_apply (ν : ℝ) (hν : 0 < ν) (N : ℕ) (t : ℝ) :
    dyadicRemSymbol ν hν N t = ((1 - ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        dyadicBump ν ((2 : ℝ) ^ ((m : ℝ) * ν) * t) : ℝ) : ℂ) := by
  have hsum : ∀ (F : Finset ℤ) (g : ℤ → BoundedBorelFunction ℝ), (∑ m ∈ F, g m) t =
      ∑ m ∈ F, g m t := fun F g ↦ by
    classical induction F using Finset.induction_on with
      | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  simp only [dyadicRemSymbol, sub_apply, one_apply, hsum,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum]
  exact congrArg (1 - ·) (Finset.sum_congr rfl fun _ _ ↦ by simp [dyadicSym])
private theorem dyadicBump_dilate_eq_zero_of_ne {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) {m : ℤ}
    (hm : m ≠ -⌊Real.log t / (ν * Real.log 2)⌋ ∧ m ≠ -⌊Real.log t / (ν * Real.log 2)⌋ - 1) :
    dyadicBump ν ((2 : ℝ) ^ ((m : ℝ) * ν) * t) = 0 := by
  rw [dyadicBump_dilate_eq hν ht]
  have hz := unitBump_shift_eq_zero (s := Real.log t / (ν * Real.log 2)) (j := -m)
    ⟨by omega, by omega⟩
  rw [Int.cast_neg, sub_neg_eq_add] at hz; rw [hz, zero_div]
private theorem norm_dyadicRemSymbol_le_one (ν : ℝ) (hν : 0 < ν) (N : ℕ) (t : ℝ) :
    ‖dyadicRemSymbol ν hν N t‖ ≤ 1 := by
  rw [dyadicRemSymbol_apply, Complex.norm_real, Real.norm_eq_abs]
  have hnn := Finset.sum_nonneg (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
    fun m _ ↦ dyadicBump_nonneg ν ((2 : ℝ) ^ ((m : ℝ) * ν) * t)
  have hle : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dyadicBump ν ((2 : ℝ) ^ ((m : ℝ) * ν) * t) ≤ 1 :=
    by by_cases ht : 0 < t
       · set s := Real.log t / (ν * Real.log 2)
         exact ((summable_of_ne_finset_zero (s := {-⌊s⌋, -⌊s⌋ - 1}) fun m hm ↦
           dyadicBump_dilate_eq_zero_of_ne hν ht ⟨fun h ↦ hm (by simp [s, h]),
             fun h ↦ hm (by simp [s, h])⟩).sum_le_tsum _ fun _ _ ↦ dyadicBump_nonneg ..).trans_eq
           (tsum_dyadicBump_eq_one hν ht)
       · simp [fun m : ℤ ↦ show dyadicBump ν ((2 : ℝ) ^ ((m : ℝ) * ν) * t) = 0 by
           rw [dyadicBump_eq]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr
             (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg zero_le_two _) (not_lt.mp ht)))]
  rw [abs_of_nonneg (by linarith)]; linarith
private theorem tendsto_integral_dyadicRemSymbol_apply (P : ProjValMeasure ℝ H) {ν : ℝ}
    (hν : 0 < ν) (hneg : P.proj (Set.Iio (0 : ℝ)) measurableSet_Iio = 0)
    (hzero : P.proj {0} (measurableSet_singleton (0 : ℝ)) = 0) (v : H) :
    Tendsto (fun N : ℕ ↦ P.integral (dyadicRemSymbol ν hν N) v) atTop (𝓝 0) := by
  have hIic : P.proj (Set.Iic (0 : ℝ)) measurableSet_Iic = 0 := by
    rw [← P.proj_congr Set.Iio_union_right (measurableSet_Iio.union (measurableSet_singleton 0))
        measurableSet_Iic, P.proj_union measurableSet_Iio (measurableSet_singleton 0)
        (Set.disjoint_singleton_right.mpr (lt_irrefl 0)), hneg, hzero, add_zero]
  have hae : ∀ᶠ t in P.ae, 0 < t := Filter.mem_of_superset
    ((P.proj_eq_zero_iff_compl_mem_ae (Set.Iic 0) measurableSet_Iic).mp hIic)
    fun _ ht ↦ lt_of_not_ge ht
  refine (P.tendsto_integral_apply_filter_of_dominated_convergence (f := 0) (M := 1) v
    (.of_forall fun N ↦ .of_forall fun t ↦ norm_dyadicRemSymbol_le_one ν hν N t)
    ((P.ae_diag_of_ae v hae).mono fun t ht ↦ tendsto_atTop_of_eventually_const
      (i₀ := Int.natAbs ⌊Real.log t / (ν * Real.log 2)⌋ + 1) fun N hN ↦ by
        rw [dyadicRemSymbol_apply, show ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            dyadicBump ν ((2 : ℝ) ^ ((m : ℝ) * ν) * t) = 1 by
          rw [← tsum_dyadicBump_eq_one hν ht]
          refine (tsum_eq_sum fun m hm ↦ dyadicBump_dilate_eq_zero_of_ne hν ht ?_).symm
          have : (Int.natAbs ⌊Real.log t / (ν * Real.log 2)⌋ : ℤ) + 1 ≤ N := by exact_mod_cast hN
          exact ⟨fun h ↦ hm (Finset.mem_Icc.mpr (by rw [h]; omega)),
            fun h ↦ hm (Finset.mem_Icc.mpr (by rw [h]; omega))⟩]; simp)).trans (by simp)
private theorem opNorm_weightedSum_dyadic_le (P : ProjValMeasure ℝ H) {ν a M : ℝ}
    (hν : 0 < ν) (ha : 0 < a) (hM : 0 ≤ M) (hneg : P.proj (Set.Iio (0 : ℝ)) measurableSet_Iio = 0)
    (hzero : P.proj {0} (measurableSet_singleton (0 : ℝ)) = 0) (S : ℤ → H →L[ℂ] H) (k : ℤ)
    (s : Finset ℤ) {ε : ℤ → ℂ} (hε : ∀ j, ‖ε j‖ ≤ 1)
    (hleft : ∀ j, ‖(P.integral (dyadicSym ν hν (j + k))).comp (S j)‖ ≤
      (2 : ℝ) ^ a * M * (2 : ℝ) ^ (-a * |(k : ℝ)|))
    (hright : ∀ j m, ‖(P.integral (dyadicSym ν hν m)).comp (adjoint (S j))‖ ≤
      (2 : ℝ) ^ a * M * (2 : ℝ) ^ (-a * |((m - j : ℤ) : ℝ)|)) :
    ‖∑ j ∈ s, ε j • ((P.integral (dyadicSym ν hν (j + k))).comp (S j))‖ ≤
      (4 * (2 : ℝ) ^ a / (1 - (2 : ℝ) ^ (-(a / 2)))) * M * (2 : ℝ) ^ (-(a / 2) * |(k : ℝ)|) := by
  have hd : 0 < 1 - (2 : ℝ) ^ (-(a / 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let W := 2 / (1 - (2 : ℝ) ^ (-(a / 2)))
  let w (d : ℤ) := (2 : ℝ) ^ (-(a / 2) * |(d : ℝ)|); let α := (2 : ℝ) ^ a * M * w k
  let C := (4 * (2 : ℝ) ^ a / (1 - (2 : ℝ) ^ (-(a / 2)))) * M * w k
  let Φ (m : ℤ) := P.integral (dyadicSym ν hν m); let Q (m : ℤ) := dyadicProj P ν m
  let B := ∑ j ∈ s, ε j • ((Φ (j + k)).comp (S j))
  have hΦ_le : ∀ m, ‖Φ m‖ ≤ 1 := fun m ↦ P.norm_integral_le zero_le_one fun t ↦ by
    simp only [dyadicSym, dilateSymbol_apply, dyadicBumpSymbol_apply, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (dyadicBump_nonneg _ _)]; exact dyadicBump_le_one _ _
  have hΦ_adj : ∀ m, adjoint (Φ m) = Φ m := fun m ↦ by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]; congr 1; ext t
    simp [dyadicSym, BoundedBorelFunction.star_apply]
  have hjm : ∀ j m, ‖(Φ (j + k)).comp ((S j).comp (Φ m))‖ ≤ α * w (m - j) := fun j m ↦ by
    have hL : ‖(Φ (j + k)).comp ((S j).comp (Φ m))‖ ≤
        (2 : ℝ) ^ a * M * (2 : ℝ) ^ (-a * |(k : ℝ)|) := by
      rw [← ContinuousLinearMap.comp_assoc]; exact (opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hΦ_le m)).trans (hleft j))
    have hR : ‖(Φ (j + k)).comp ((S j).comp (Φ m))‖ ≤
        (2 : ℝ) ^ a * M * (2 : ℝ) ^ (-a * |((m - j : ℤ) : ℝ)|) := by
      rw [← LinearIsometryEquiv.norm_map adjoint, adjoint_comp, adjoint_comp, hΦ_adj m,
        hΦ_adj (j + k)]
      exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (hΦ_le (j + k))).trans (hright j m))
    exact le_of_sq_le_sq (by
      rw [sq]; refine (mul_le_mul hL hR (norm_nonneg _) (by positivity)).trans_eq ?_
      dsimp [α, w]; rw [mul_pow, mul_pow, mul_pow, rpow_two_sq (-(a / 2) * _),
        rpow_two_sq (-(a / 2) * _)]; ring_nf) (by positivity)
  refine ContinuousLinearMap.opNorm_le_bound B (by positivity) fun v ↦ ?_
  by_cases hv : v = 0; · simp [hv]
  by_cases hBv : B v = 0; · rw [hBv, norm_zero]; positivity
  have hv_pos := norm_pos_iff.mpr hv; have hBv_pos := norm_pos_iff.mpr hBv
  let u₀ : H := ((‖B v‖⁻¹ : ℝ) : ℂ) • B v; let v₀ : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hunit : ∀ {x : H}, 0 < ‖x‖ → ‖(((‖x‖⁻¹ : ℝ) : ℂ) • x)‖ = 1 := fun hx ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx),
      inv_mul_cancel₀ hx.ne']
  have hratio : ‖B v‖ / ‖v‖ = ‖⟪u₀, B v₀⟫_ℂ‖ := by
    simp only [u₀, v₀, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBv_pos), abs_of_pos (inv_pos.mpr hv_pos),
      abs_of_pos hBv_pos]; field_simp [hBv_pos.ne', hv_pos.ne']
  have hvN : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Φ m v₀) atTop (𝓝 v₀) := by
    have hrem := tendsto_integral_dyadicRemSymbol_apply P hν hneg hzero v₀
    simp_rw [show ∀ N : ℕ, P.integral (dyadicRemSymbol ν hν N) v₀ =
        v₀ - ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Φ m v₀ from fun N ↦ by
      rw [dyadicRemSymbol, map_sub, map_one, map_sum, sub_apply, sum_apply]; rfl] at hrem
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      ((tendsto_iff_norm_sub_tendsto_zero.mp hrem).congr fun _ ↦ by rw [sub_zero, norm_sub_rev])
  have hinner : ‖⟪u₀, B v₀⟫_ℂ‖ ≤ C := by
    have hc : Continuous (fun x : H ↦ ‖⟪u₀, B x⟫_ℂ‖) := (continuous_const.inner B.continuous).norm
    refine le_of_tendsto ((hc.tendsto v₀).comp hvN) (.of_forall fun N ↦ ?_)
    let F_N := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hdec : ⟪u₀, B (∑ m ∈ F_N, Φ m v₀)⟫_ℂ = ∑ j ∈ s, ∑ m ∈ F_N,
        ε j * ⟪Q (j + k) u₀, ((Φ (j + k)).comp ((S j).comp (Φ m))) (Q m v₀)⟫_ℂ := by
      rw [show B (∑ m ∈ F_N, Φ m v₀) = ∑ j ∈ s, ε j • ((Φ (j + k)).comp (S j)) (∑ m ∈ F_N, Φ m v₀)
        by simp only [B, sum_apply, smul_apply], inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [inner_smul_right, map_sum, inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ congrArg (ε j * ·) ?_
        rw [show (Φ (j + k)).comp (S j) (Φ m v₀) =
            Q (j + k) (((Φ (j + k)).comp ((S j).comp (Φ m))) (Q m v₀)) from
          (DFunLike.congr_fun (proj_comp_dilateDyadic P hν (j + k)).symm (S j (Φ m v₀))).trans
            (by rw [DFunLike.congr_fun (dilateDyadic_comp_proj P hν m).symm v₀]; rfl),
          ← ContinuousLinearMap.adjoint_inner_left]
        dsimp only [Q, dyadicProj]; rw [(P.isSelfAdjoint_proj _ _).adjoint_eq]
    dsimp only [Function.comp_apply]; rw [hdec]
    have h1 : ‖∑ j ∈ s, ∑ m ∈ F_N,
        ε j * ⟪Q (j + k) u₀, ((Φ (j + k)).comp ((S j).comp (Φ m))) (Q m v₀)⟫_ℂ‖ ≤
        ∑ j ∈ s, ∑ m ∈ F_N, α * w (m - j) * ((‖Q (j + k) u₀‖ ^ 2 + ‖Q m v₀‖ ^ 2) / 2) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ by
          rw [norm_mul]
          refine (((mul_le_of_le_one_left (norm_nonneg _) (hε j)).trans
            ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
              ((((Φ (j + k)).comp ((S j).comp (Φ m))).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hjm j m) (norm_nonneg _)))
              (norm_nonneg _)))).trans_eq
            (show _ = α * w (m - j) * (‖Q (j + k) u₀‖ * ‖Q m v₀‖) by ring)).trans
            (mul_le_mul_of_nonneg_left
              (by nlinarith [sq_nonneg (‖Q (j + k) u₀‖ - ‖Q m v₀‖)]) (by positivity))))
    have hschur : ∀ (I J : Finset ℤ) (g : ℤ → ℤ) (c : ℤ → ℤ → ℤ) (x : H), ‖x‖ = 1 →
        Function.Injective g → (∀ i, Function.Injective (c i)) →
        ∑ i ∈ I, ‖Q (g i) x‖ ^ 2 * ∑ l ∈ J, w (c i l) ≤ 2 * W := fun I J g c x hx hg hc ↦ by
      refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (show ∑ l ∈ J, w (c i l) ≤ W by
          rw [← Finset.sum_image (f := w) (g := c i) fun _ _ _ _ h ↦ hc i h]
          exact sum_geom_zabs_le ha _) (sq_nonneg _)).trans ?_
      rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← Finset.sum_image (f := fun m ↦ ‖Q m x‖ ^ 2) (g := g) fun _ _ _ _ h ↦ hg h]
      exact (sum_norm_sq_dyadicProj_le P hν _ x).trans_eq (by rw [hx]; norm_num)
    have hA1 := hschur s F_N (· + k) (fun j m ↦ m - j) u₀ (hunit hBv_pos)
      (add_left_injective k) fun _ ↦ sub_left_injective
    have hA2 := hschur F_N s (fun m ↦ m) (fun m j ↦ m - j) v₀ (hunit hv_pos)
      Function.injective_id fun _ ↦ sub_right_injective
    have hsplit : ∑ j ∈ s, ∑ m ∈ F_N, α * w (m - j) * ((‖Q (j + k) u₀‖ ^ 2 + ‖Q m v₀‖ ^ 2) / 2) =
        (α / 2) * (∑ j ∈ s, ‖Q (j + k) u₀‖ ^ 2 * ∑ m ∈ F_N, w (m - j)) +
        (α / 2) * (∑ m ∈ F_N, ‖Q m v₀‖ ^ 2 * ∑ j ∈ s, w (m - j)) := by
      rw [show (∑ j ∈ s, ∑ m ∈ F_N, α * w (m - j) * ((‖Q (j + k) u₀‖ ^ 2 + ‖Q m v₀‖ ^ 2) / 2)) =
        (∑ j ∈ s, ∑ m ∈ F_N, (α / 2) * (‖Q (j + k) u₀‖ ^ 2 * w (m - j))) +
        ∑ j ∈ s, ∑ m ∈ F_N, (α / 2) * (‖Q m v₀‖ ^ 2 * w (m - j)) by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      congr 1; · simp_rw [← Finset.mul_sum]
      · rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    have hα_nn : 0 ≤ α := by positivity
    exact (h1.trans (hsplit.trans_le (show _ ≤ 2 * W * α by nlinarith))).trans_eq
      (by dsimp [C, W, α]; ring)
  rwa [← hratio, div_le_iff₀ hv_pos] at hinner
/-- **Hilbert–Schmidt dyadic spectral-projection orthogonality**:
$\sum_{m \in \mathbb{Z}} \|T \circ P(I_m)\|_{\mathrm{HS}}^2 \le 2 \|T\|_{\mathrm{HS}}^2$. -/
theorem tsum_hilbertSchmidtNorm_sq_comp_dyadicProj_le (P : ProjValMeasure ℝ H)
    {ν : ℝ} (hν : 0 < ν) {T : H →L[ℂ] H} (hT : T.IsHilbertSchmidt) :
    Summable (fun m : ℤ ↦ (T.comp (P.proj (dyadicSpectralInterval ν m)
        (measurableSet_dyadicSpectralInterval ν m))).hilbertSchmidtNorm ^ 2) ∧
    ∑' m : ℤ, (T.comp (P.proj (dyadicSpectralInterval ν m)
        (measurableSet_dyadicSpectralInterval ν m))).hilbertSchmidtNorm ^ 2 ≤
        2 * T.hilbertSchmidtNorm ^ 2 := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H
  have hterm : ∀ m, (T.comp (dyadicProj P ν m)).hilbertSchmidtEnergy b =
      ∑' i : ι, P.diag (adjoint T (b i)) (dyadicSpectralInterval ν m) := fun m ↦ by
    rw [← hilbertSchmidtEnergy_adjoint _ b b, adjoint_comp, dyadicProj,
      (P.isSelfAdjoint_proj _ _).adjoint_eq, hilbertSchmidtEnergy_def]
    exact tsum_congr fun i ↦ by
      rw [ContinuousLinearMap.comp_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        P.norm_sq_proj_apply, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hfin : ∑' m : ℤ, ENNReal.ofReal ((T.comp (dyadicProj P ν m)).hilbertSchmidtNorm ^ 2) ≤
      ENNReal.ofReal (2 * T.hilbertSchmidtNorm ^ 2) := by
    simp_rw [fun m ↦ ofReal_sq_hilbertSchmidtNorm _ b
      ((hT.comp_right _).hilbertSchmidtEnergy_ne_top b), hterm]
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ofReal_sq_hilbertSchmidtNorm T b (hT.hilbertSchmidtEnergy_ne_top b), tsum_comm]
    exact (tsum_le_tsum fun i ↦ tsum_diag_dyadicSpectralInterval_le P hν _).trans_eq (by
      rw [ENNReal.tsum_mul_left, ← hilbertSchmidtEnergy_def, hilbertSchmidtEnergy_adjoint T b b])
  have hs : Summable (fun m : ℤ ↦ (T.comp (dyadicProj P ν m)).hilbertSchmidtNorm ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) fun s ↦ (ENNReal.ofReal_le_ofReal_iff
      (by positivity)).mp <| (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm ▸
        (sum_le_tsum s).trans hfin
  exact ⟨hs, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <|
    (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs).symm ▸ hfin⟩
end SingleHilbert
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SmoothHomogeneousGroup G]
  {X : Type*} [MeasurableSpace X] {μPl : Measure X} {H : X → Type*}
  [∀ ξ, NormedAddCommGroup (H ξ)] [∀ ξ, InnerProductSpace ℂ (H ξ)] [∀ ξ, CompleteSpace (H ξ)]
  {π : ∀ ξ : X, G →* (H ξ →L[ℂ] H ξ)} {E : ∀ ξ : X, ProjValMeasure ℝ (H ξ)} {ν : ℝ}
private noncomputable abbrev smDyad (σ : ComplexMeasure G) (φ : G → ℂ) (k j : ℤ) : G → ℂ :=
  smoothedKernel (dilatedComplexMeasure ((2 : ℝ) ^ j) σ) (dyadicKernel φ (j + k))
private theorem integrable_smDyad (σ : ComplexMeasure G) {φ : G → ℂ}
    (hφ : Integrable φ (haarMeasure G)) (k j : ℤ) : Integrable (smDyad σ φ k j) (haarMeasure G) :=
  integrable_smoothedKernel _ (integrable_dyadicKernel hφ (j + k))
private theorem integrable_haarConv_of_L1 {K f : G → ℂ} (hK : Integrable K (haarMeasure G))
    (hf : Integrable f (haarMeasure G)) : Integrable (haarConv K f) (haarMeasure G) :=
  memLp_one_iff_integrable.mp (memLp_haarConv hK le_rfl (memLp_one_iff_integrable.mpr hf))
private theorem lp_norm_sq_eq_integral {F : Type*} [NormedAddCommGroup F]
    (u : Lp F 2 (haarMeasure G)) : ‖u‖ ^ 2 = ∫ x : G, ‖(u : G → F) x‖ ^ 2 ∂haarMeasure G := by
  have hu := Lp.memLp u
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hu.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div, ← ENNReal.toReal_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg, Nat.cast_ofNat,
    inv_mul_cancel₀ two_ne_zero, Real.rpow_one,
    lintegral_congr fun x ↦ show ‖(u : G → F) x‖ₑ ^ (2 : ℝ) = ‖‖(u : G → F) x‖ ^ 2‖ₑ by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm,
        Real.norm_of_nonneg (sq_nonneg _)],
    ← ofReal_integral_norm_eq_lintegral_eNorm
      ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact integral_congr_ae (.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
private theorem opNorm_le_of_integrable_L2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : Lp ℂ 2 (haarMeasure G) →L[ℂ] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : Lp ℂ 2 (haarMeasure G), Integrable (f : G → ℂ) (haarMeasure G) → ‖T f‖ ≤ C * ‖f‖) :
    ‖T‖ ≤ C := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  refine ContinuousLinearMap.opNorm_le_bound T hC fun f ↦
    (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)).closure_subset_iff.mpr
      (fun g hg ↦ ?_) (Lp.simpleFunc.dense (E := ℂ) (p := 2) ENNReal.ofNat_ne_top f)
  lift g to Lp.simpleFunc ℂ 2 (haarMeasure G) using hg
  exact h g (((SimpleFunc.memLp_iff_integrable (p := 2) ENNReal.ofNat_ne_top).mp
    ((Lp.memLp (g : Lp ℂ 2 (haarMeasure G))).ae_eq (Lp.simpleFunc.toSimpleFunc_eq_toFun g).symm)
    ).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun g))
private theorem nonempty_of_isPlancherelFamily (hPl : IsPlancherelFamily (G := G) μPl π) :
    Nonempty X := by
  by_contra hne; rw [not_nonempty_iff] at hne
  let f : G → ℂ := (homBall (1 : G) 1).indicator (fun _ ↦ 1)
  have hm := measurableSet_homBall (1 : G) 1; have hf := unitBallVol_ne_top (G := G)
  have hpl := (hPl.2.2 f ((integrable_indicator_iff hm).mpr (integrableOn_const hf))
    (memLp_indicator_const 2 hm.nullMeasurableSet (1 : ℂ) (Or.inr hf))).2.2
  rw [integral_eq_zero_of_ae (μ := μPl) (.of_forall fun ξ : X ↦ (IsEmpty.false ξ).elim),
    integral_congr_ae (.of_forall fun x ↦ show ‖f x‖ ^ 2 =
      (homBall (1 : G) 1).indicator (fun _ ↦ (1 : ℝ)) x by
      by_cases hx : x ∈ homBall (1 : G) 1 <;> simp [f, hx]),
    integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one, measureReal_def, ← unitBallVol_def]
    at hpl
  linarith [ENNReal.toReal_pos (unitBallVol_pos (G := G)).ne' hf]
private theorem groupFourierTransform_finset_sum {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] {π₀ : G →* (H₀ →L[ℂ] H₀)}
    (hπ₀ : IsStronglyContinuousUnitary π₀) {α : Type*} (s : Finset α) (f : α → G → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) (haarMeasure G)) :
    groupFourierTransform π₀ (fun x ↦ ∑ i ∈ s, f i x) =
      ∑ i ∈ s, groupFourierTransform π₀ (f i) := by
  classical induction s using Finset.induction_on with
  | empty => ext v; rw [groupFourierTransform_apply hπ₀ (by simp)]; simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (groupFourierTransform_add hπ₀ (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))).trans
      (by rw [ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)])
private theorem lp_coeFn_finset_sum {α F : Type*} [NormedAddCommGroup F] (s : Finset α)
    (u : α → Lp F 2 (haarMeasure G)) : ((∑ i ∈ s, u i : Lp F 2 (haarMeasure G)) : G → F)
      =ᵐ[haarMeasure G] fun x ↦ ∑ i ∈ s, (u i : G → F) x := by
  classical induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero F 2 (haarMeasure G)] with _ _; simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), ih] with _ h1 h2; rw [h1, Pi.add_apply, h2]
private theorem gft_dyadicKernel (hR : IsRocklandSpectralFamily μPl π E ν) {φ : G → ℂ}
    (hφ : Integrable φ (haarMeasure G))
    (hrep : ∀ ξ : X, groupFourierTransform (π ξ) φ = (E ξ).integral (dyadicBumpSymbol ν hR.1))
    (m : ℤ) (ξ : X) :
    groupFourierTransform (π ξ) (dyadicKernel φ m) = (E ξ).integral (dyadicSym ν hR.1 m) := by
  rw [dyadicKernel_def, groupFourierTransform_dilated_spectralKernel hR hφ hrep
    (zpow_pos zero_lt_two m) ξ, dyadicSym, ← Real.rpow_intCast (2 : ℝ) m,
    ← Real.rpow_mul zero_le_two]
/-- **$L^2$ dyadic Littlewood–Paley reconstruction**: if $\varphi \in L^1(G)$ represents
$\Phi(\pi_\xi(\mathcal{R}))$ for the dyadic partition bump $\Phi$, then the symmetric dyadic
partial sums $\sum_{|m| \le N} \Phi_m * g$ converge to $g$ in $L^2(G)$ for every
$g \in L^1(G) \cap L^2(G)$. -/
theorem tendsto_sum_Icc_haarConv_dyadicKernel_L2 (hR : IsRocklandSpectralFamily μPl π E ν)
    {φ : G → ℂ} (hφ : Integrable φ (haarMeasure G))
    (hrep : ∀ ξ : X, groupFourierTransform (π ξ) φ = (E ξ).integral (dyadicBumpSymbol ν hR.1))
    {g : G → ℂ} (hg : Integrable g (haarMeasure G)) (hg2 : MemLp g 2 (haarMeasure G)) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      haarConvCLM (dyadicKernel φ m) (integrable_dyadicKernel hφ m) 2 (hg2.toLp g))
      atTop (𝓝 (hg2.toLp g)) := by
  let S (N : ℕ) := ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    haarConvCLM (dyadicKernel φ m) (integrable_dyadicKernel hφ m) 2 (hg2.toLp g)
  let f (N : ℕ) (x : G) :=
    g x - ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), haarConv (dyadicKernel φ m) g x
  have ht1 := fun m ↦ integrable_haarConv_of_L1 (integrable_dyadicKernel hφ m) hg
  have hf1 : ∀ N, Integrable (f N) (haarMeasure G) := fun _ ↦
    hg.sub (integrable_finsetSum _ fun m _ ↦ ht1 m)
  have hf2 : ∀ N, MemLp (f N) 2 (haarMeasure G) := fun _ ↦
    hg2.sub (memLp_finsetSum _ fun m _ ↦ memLp_haarConv (integrable_dyadicKernel hφ m) one_le_two
      hg2)
  have hae : ∀ N, ((hg2.toLp g - S N : Lp ℂ 2 (haarMeasure G)) : G → ℂ) =ᵐ[haarMeasure G] f N :=
    fun N ↦ by
      have hfin := (ae_ball_iff (Finset.Icc (-(N : ℤ)) (N : ℤ)).countable_toSet).mpr fun m _ ↦
        (haarConvCLM_coeFn (dyadicKernel φ m) (integrable_dyadicKernel hφ m) 2 (hg2.toLp g)).trans
          (haarConv_congr_ae (dyadicKernel φ m) hg2.coeFn_toLp)
      filter_upwards [Lp.coeFn_sub (hg2.toLp g) (S N), hg2.coeFn_toLp,
        lp_coeFn_finset_sum (F := ℂ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) _, hfin] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3]; exact congrArg (g x - ·) (Finset.sum_congr rfl h4)
  have hFT : ∀ ξ N, groupFourierTransform (π ξ) (f N) =
      (groupFourierTransform (π ξ) g).comp ((E ξ).integral (dyadicRemSymbol ν hR.1 N)) :=
    fun ξ N ↦ by
      have hπξ := hR.2.1.2.1 ξ
      have hs1 := integrable_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun m _ ↦ ht1 m
      rw [show f N = fun x ↦ g x + (-1 : ℂ) * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            haarConv (dyadicKernel φ m) g x from funext fun _ ↦ by simp [f, sub_eq_add_neg],
        groupFourierTransform_add hπξ hg (hs1.const_mul (-1)),
        groupFourierTransform_smul hπξ (-1) hs1, groupFourierTransform_finset_sum hπξ _ _
          fun m _ ↦ ht1 m, neg_one_smul, ← sub_eq_add_neg, dyadicRemSymbol, map_sub, map_one,
        map_sum, ← ContinuousLinearMap.mul_def, mul_sub, mul_one, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by
        rw [ContinuousLinearMap.mul_def, groupFourierTransform_haarConv hπξ
          (integrable_dyadicKernel hφ m) hg, gft_dyadicKernel hR hφ hrep m ξ])
  have hPl := hR.2.1.2.2; have hPlg := hPl g hg hg2
  have hsq : Tendsto (fun N : ℕ ↦ ‖hg2.toLp g - S N‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [fun N ↦ show ‖hg2.toLp g - S N‖ ^ 2 =
        ∫ ξ : X, (groupFourierTransform (π ξ) (f N)).hilbertSchmidtNorm ^ 2 ∂μPl by
      rw [lp_norm_sq_eq_integral, integral_congr_ae ((hae N).mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx),
        (hPl (f N) (hf1 N) (hf2 N)).2.2]]
    rw [← integral_zero X ℝ (μ := μPl)]
    refine tendsto_integral_of_dominated_convergence
      (fun ξ ↦ (groupFourierTransform (π ξ) g).hilbertSchmidtNorm ^ 2)
      (fun N ↦ (hPl (f N) (hf1 N) (hf2 N)).2.1.aestronglyMeasurable) hPlg.2.1 (fun N ↦ ?_) ?_
    · filter_upwards [hPlg.1] with ξ hξ_hs
      rw [Real.norm_of_nonneg (sq_nonneg _), hFT ξ N]
      exact pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) ((hsNorm_comp_right_le hξ_hs _).trans
        (mul_le_of_le_one_right (hilbertSchmidtNorm_nonneg _)
          ((E ξ).norm_integral_le zero_le_one (norm_dyadicRemSymbol_le_one ν hR.1 N)))) 2
    · filter_upwards [hPlg.1, hR.2.2.2.1] with ξ hξ_hs hξ_zero
      let A := groupFourierTransform (π ξ) g; obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (H ξ)
      have hAs := (isHilbertSchmidt_adjoint_iff A).mpr hξ_hs
      simp_rw [fun N ↦ show (groupFourierTransform (π ξ) (f N)).hilbertSchmidtNorm ^ 2 =
          ∑' i : ι, ‖(E ξ).integral (dyadicRemSymbol ν hR.1 N) (adjoint A (b i))‖ ^ 2 by
        have hadj : adjoint ((E ξ).integral (dyadicRemSymbol ν hR.1 N)) =
            (E ξ).integral (dyadicRemSymbol ν hR.1 N) := by
          rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
          congr 1; ext t; simp [BoundedBorelFunction.star_apply, dyadicRemSymbol_apply]
        rw [hFT ξ N, ← hilbertSchmidtNorm_adjoint, adjoint_comp, hadj]
        simpa [ContinuousLinearMap.comp_apply, A] using
          ((hAs.comp_left _).tsum_norm_sq_apply b).symm]
      simpa using tendsto_tsum_of_dominated_convergence (g := fun _ : ι ↦ (0 : ℝ))
        (hAs.summable_norm_sq_apply b) (fun i ↦ by
          simpa using (tendsto_integral_dyadicRemSymbol_apply (E ξ) hR.1 (hR.2.2.1 ξ) hξ_zero
            (adjoint A (b i))).norm.pow 2)
        (.of_forall fun N i ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((((E ξ).integral _).le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _)
              ((E ξ).norm_integral_le zero_le_one (norm_dyadicRemSymbol_le_one ν hR.1 N)))) 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _), norm_sub_rev] using hsq.sqrt
private theorem opNorm_dyadicSym_comp_of_intertwine (hR : IsRocklandSpectralFamily μPl π E ν)
    {a M : ℝ} (ha : 0 < a) (j d : ℤ) (ξ : X) {S : H ξ →L[ℂ] H ξ}
    (hinter : ∀ (ξ' : X) (U : H ξ ≃ₗᵢ[ℂ] H ξ'),
      (∀ x : G, (lieCLM U).comp (π ξ (dilation ((2 : ℝ) ^ j) x)) = (π ξ' x).comp (lieCLM U)) →
      ∃ S' : H ξ' →L[ℂ] H ξ', (lieCLM U).comp S = S'.comp (lieCLM U) ∧
        SatisfiesRocklandPowerBound (E ξ') (a / ν) M S' ∧
        SatisfiesRocklandPowerBound (E ξ') (-(a / ν)) M S') :
    ‖((E ξ).integral (dyadicSym ν hR.1 (j + d))).comp S‖ ≤
      (2 : ℝ) ^ a * M * (2 : ℝ) ^ (-a * |(d : ℝ)|) := by
  obtain ⟨ξ', U, hUπ, hUE⟩ := hR.2.2.2.2.1 ξ (zpow_pos zero_lt_two j)
  obtain ⟨S', hUS, hpos, hneg⟩ := hinter ξ' U hUπ
  rw [show dyadicSym ν hR.1 (j + d) = dilateSymbol (((2 : ℝ) ^ j) ^ ν) (dyadicSym ν hR.1 d) by
      ext t; simp only [dyadicSym, dilateSymbol_apply, ← mul_assoc]; congr 2
      rw [← Real.rpow_intCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      congr 1; push_cast; ring,
    opNorm_eq_of_intertwine U (by rw [← ContinuousLinearMap.comp_assoc,
      pvm_intertwine_integral (E ξ) (E ξ') U _ hUE, ContinuousLinearMap.comp_assoc, hUS,
      ← ContinuousLinearMap.comp_assoc])]
  exact opNorm_dilateDyadic_comp_le (E ξ') hR.1 ha hpos hneg d
/-- **Dyadic spectral decay estimate**: under the two-sided fractional Rockland power bound
$\|\pi_\xi(\mathcal{R})^{\pm a / \nu} \widehat{d\sigma}(\pi_\xi)\|_{\mathrm{op}} \le M$,
$\|\widehat{\Phi_{j+k}}(\pi_\xi) \circ \widehat{d\sigma_j}(\pi_\xi)\|_{\mathrm{op}} \le
2^a M \cdot 2^{-a |k|}$. -/
theorem opNorm_dyadicSpectral_comp_dilatedMeasure_le (hR : IsRocklandSpectralFamily μPl π E ν)
    (σ : ComplexMeasure G) {a M : ℝ} (ha : 0 < a)
    (hσ : ∀ ξ : X, SatisfiesRocklandPowerBound (E ξ) (a / ν) M (measureFourierTransform (π ξ) σ) ∧
      SatisfiesRocklandPowerBound (E ξ) (-(a / ν)) M (measureFourierTransform (π ξ) σ))
    {φ : G → ℂ} (hφ : Integrable φ (haarMeasure G))
    (hrep : ∀ ξ : X, groupFourierTransform (π ξ) φ = (E ξ).integral (dyadicBumpSymbol ν hR.1))
    (j k : ℤ) (ξ : X) :
    ‖(groupFourierTransform (π ξ) (dyadicKernel φ (j + k))).comp
        (measureFourierTransform (π ξ) (dilatedComplexMeasure ((2 : ℝ) ^ j) σ))‖ ≤
      (2 : ℝ) ^ a * M * (2 : ℝ) ^ (-a * |(k : ℝ)|) := by
  rw [gft_dyadicKernel hR hφ hrep (j + k) ξ]
  refine opNorm_dyadicSym_comp_of_intertwine hR ha j k ξ fun ξ' U hUπ ↦
    ⟨_, ?_, (hσ ξ').1, (hσ ξ').2⟩
  rw [measureFourierTransform_dilated (hR.2.1.2.1 ξ) (zpow_pos zero_lt_two j) σ]
  exact measureFourierTransform_intertwine ((hR.2.1.2.1 ξ).dilateRep _) (hR.2.1.2.1 ξ') U hUπ σ
/-- **Hilbert-valued $\ell^2(\mathbb{Z})$ Plancherel square-function bound**:
$\sum_{j \in \mathbb{Z}} \|(\sigma_j * \Phi_{j+k}) * f\|_{L^2(G)}^2 \le
2 (2^a M)^2 2^{-2 a |k|} \|f\|_{L^2(G)}^2$. -/
theorem tsum_l2_smoothed_dilated_le (hR : IsRocklandSpectralFamily μPl π E ν) (σ : ComplexMeasure G)
    {a M : ℝ} (ha : 0 < a)
    (hσ : ∀ ξ : X, SatisfiesRocklandPowerBound (E ξ) (a / ν) M (measureFourierTransform (π ξ) σ) ∧
      SatisfiesRocklandPowerBound (E ξ) (-(a / ν)) M (measureFourierTransform (π ξ) σ))
    {φ : G → ℂ} (hφ : Integrable φ (haarMeasure G))
    (hrep : ∀ ξ : X, groupFourierTransform (π ξ) φ = (E ξ).integral (dyadicBumpSymbol ν hR.1))
    (k : ℤ) {f : G → ℂ} (hf : Integrable f (haarMeasure G)) (hf2 : MemLp f 2 (haarMeasure G)) :
    Summable (fun j : ℤ ↦ ∫ x : G, ‖haarConv (smoothedKernel (dilatedComplexMeasure ((2 : ℝ) ^ j) σ)
        (dyadicKernel φ (j + k))) f x‖ ^ 2 ∂haarMeasure G) ∧
    ∑' j : ℤ, ∫ x : G, ‖haarConv (smoothedKernel (dilatedComplexMeasure ((2 : ℝ) ^ j) σ)
        (dyadicKernel φ (j + k))) f x‖ ^ 2 ∂haarMeasure G ≤
      (2 * ((2 : ℝ) ^ a * M) ^ 2 * (2 : ℝ) ^ (-2 * a * |(k : ℝ)|)) *
        ∫ x : G, ‖f x‖ ^ 2 ∂haarMeasure G := by
  let B := (2 : ℝ) ^ a * M * (2 : ℝ) ^ (-a * |(k : ℝ)|)
  have hB2 : 2 * B ^ 2 = 2 * ((2 : ℝ) ^ a * M) ^ 2 * (2 : ℝ) ^ (-2 * a * |(k : ℝ)|) := by
    dsimp [B]; rw [mul_pow, rpow_two_sq]; ring_nf
  have hKf1 := fun j ↦ integrable_haarConv_of_L1 (integrable_smDyad σ hφ k j) hf
  have hKf2 := fun j ↦ memLp_haarConv (integrable_smDyad σ hφ k j) one_le_two hf2
  have hPl := hR.2.1.2.2; have hPlf := hPl f hf hf2
  have hfin : ∀ s : Finset ℤ, ∑ j ∈ s, ∫ x : G, ‖haarConv (smDyad σ φ k j) f x‖ ^ 2 ∂haarMeasure G ≤
      (2 * B ^ 2) * ∫ x : G, ‖f x‖ ^ 2 ∂haarMeasure G := fun s ↦ by
    rw [show ∑ j ∈ s, ∫ x : G, ‖haarConv (smDyad σ φ k j) f x‖ ^ 2 ∂haarMeasure G = ∫ ξ : X,
        ∑ j ∈ s, (groupFourierTransform (π ξ) (haarConv (smDyad σ φ k j) f)).hilbertSchmidtNorm ^ 2
          ∂μPl by rw [integral_finsetSum s fun j _ ↦ (hPl _ (hKf1 j) (hKf2 j)).2.1]
                  exact Finset.sum_congr rfl fun j _ ↦ (hPl _ (hKf1 j) (hKf2 j)).2.2,
      hPlf.2.2, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum s fun j _ ↦ (hPl _ (hKf1 j) (hKf2 j)).2.1)
      (hPlf.2.1.const_mul (2 * B ^ 2)) ?_
    filter_upwards [hPlf.1] with ξ hξ_hs
    let A := groupFourierTransform (π ξ) f; let P (m : ℤ) := dyadicProj (E ξ) ν m
    have hpt : ∀ j, (groupFourierTransform (π ξ) (haarConv (smDyad σ φ k j) f)).hilbertSchmidtNorm
        ^ 2 ≤ B ^ 2 * (A.comp (P (j + k))).hilbertSchmidtNorm ^ 2 := fun j ↦ by
      have hπξ := hR.2.1.2.1 ξ
      rw [show groupFourierTransform (π ξ) (haarConv (smDyad σ φ k j) f) = (A.comp (P (j + k))).comp
          ((groupFourierTransform (π ξ) (dyadicKernel φ (j + k))).comp
            (measureFourierTransform (π ξ) (dilatedComplexMeasure ((2 : ℝ) ^ j) σ))) by
        dsimp only [A]; rw [groupFourierTransform_haarConv hπξ (integrable_smDyad σ hφ k j) hf,
          groupFourierTransform_smoothedKernel hπξ _ (integrable_dyadicKernel hφ (j + k)),
          ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (P (j + k)),
          gft_dyadicKernel hR hφ hrep (j + k) ξ, proj_comp_dilateDyadic (E ξ) hR.1 (j + k)]]
      exact (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _)
        (((hsNorm_comp_right_le (hξ_hs.comp_right _) _).trans (mul_le_mul_of_nonneg_left
          (opNorm_dyadicSpectral_comp_dilatedMeasure_le hR σ ha hσ hφ hrep j k ξ)
          (hilbertSchmidtNorm_nonneg _))).trans_eq (mul_comm _ _)) 2).trans_eq (mul_pow _ _ 2)
    obtain ⟨hsumm_m, htsum_m⟩ := tsum_hilbertSchmidtNorm_sq_comp_dyadicProj_le (E ξ) hR.1 hξ_hs
    have hshift : ∑ j ∈ s, (A.comp (P (j + k))).hilbertSchmidtNorm ^ 2 ≤
        ∑' m : ℤ, (A.comp (P m)).hilbertSchmidtNorm ^ 2 := by
      rw [← Finset.sum_image (f := fun m : ℤ ↦ (A.comp (P m)).hilbertSchmidtNorm ^ 2)
        (g := (· + k)) fun _ _ _ _ h ↦ add_left_injective k h]
      exact hsumm_m.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    exact ((Finset.sum_le_sum fun j _ ↦ hpt j).trans_eq (Finset.mul_sum ..).symm).trans
      ((mul_le_mul_of_nonneg_left (hshift.trans htsum_m) (sq_nonneg B)).trans_eq (by ring))
  have hsumm := summable_of_sum_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsumm, hB2 ▸ hsumm.tsum_le_of_sum_le hfin⟩
/-- Finite-sum $L^2$ square-function bound for smoothed dilated measures. -/
theorem l2_finset_sum_smoothed_dilated_le (hR : IsRocklandSpectralFamily μPl π E ν)
    (σ : ComplexMeasure G) {a M : ℝ} (ha : 0 < a)
    (hσ : ∀ ξ : X, SatisfiesRocklandPowerBound (E ξ) (a / ν) M (measureFourierTransform (π ξ) σ) ∧
      SatisfiesRocklandPowerBound (E ξ) (-(a / ν)) M (measureFourierTransform (π ξ) σ))
    {φ : G → ℂ} (hφ : Integrable φ (haarMeasure G))
    (hrep : ∀ ξ : X, groupFourierTransform (π ξ) φ = (E ξ).integral (dyadicBumpSymbol ν hR.1))
    (k : ℤ) (s : Finset ℤ) {f : G → ℂ} (hf : Integrable f (haarMeasure G))
    (hf2 : MemLp f 2 (haarMeasure G)) :
    ∑ j ∈ s, ∫ x : G, ‖haarConv (smoothedKernel (dilatedComplexMeasure ((2 : ℝ) ^ j) σ)
        (dyadicKernel φ (j + k))) f x‖ ^ 2 ∂haarMeasure G ≤
      (2 * ((2 : ℝ) ^ a * M) ^ 2 * (2 : ℝ) ^ (-2 * a * |(k : ℝ)|)) *
        ∫ x : G, ‖f x‖ ^ 2 ∂haarMeasure G := by
  obtain ⟨hsumm, htsum⟩ := tsum_l2_smoothed_dilated_le hR σ ha hσ hφ hrep k hf hf2
  exact (hsumm.sum_le_tsum s fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans htsum
/-- Bundled finite-vector $L^2$ smoothed dyadic convolution operator
$f \mapsto \bigl((\sigma_j * \Phi_{j+k}) * f\bigr)_{j \in s}$ taking values in
$L^2(G; \ell^2(s))$. -/
noncomputable def smoothedDyadicVecCLM (σ : ComplexMeasure G) {φ : G → ℂ}
    (hφ : Integrable φ (haarMeasure G)) (k : ℤ) (s : Finset ℤ) :
    Lp ℂ 2 (haarMeasure G) →L[ℂ] Lp (EuclideanSpace ℂ s) 2 (haarMeasure G) :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  ∑ j : s, (((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single j (1 : ℂ))).compLpL
      2 (haarMeasure G)).comp (haarConvCLM (smoothedKernel (dilatedComplexMeasure
        ((2 : ℝ) ^ (j : ℤ)) σ) (dyadicKernel φ ((j : ℤ) + k)))
        (integrable_smoothedKernel _ (integrable_dyadicKernel hφ ((j : ℤ) + k))) 2)
/-- Definitional unfolding of `smoothedDyadicVecCLM`. -/
theorem smoothedDyadicVecCLM_def (σ : ComplexMeasure G) {φ : G → ℂ}
    (hφ : Integrable φ (haarMeasure G)) (k : ℤ) (s : Finset ℤ) : smoothedDyadicVecCLM σ hφ k s =
      have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
      ∑ j : s, (((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single j (1 : ℂ))).compLpL
        2 (haarMeasure G)).comp (haarConvCLM (smoothedKernel (dilatedComplexMeasure
          ((2 : ℝ) ^ (j : ℤ)) σ) (dyadicKernel φ ((j : ℤ) + k)))
          (integrable_smoothedKernel _ (integrable_dyadicKernel hφ ((j : ℤ) + k))) 2) := rfl
/-- Almost-everywhere coordinate characterization of `smoothedDyadicVecCLM`. -/
theorem smoothedDyadicVecCLM_coeFn (σ : ComplexMeasure G) {φ : G → ℂ}
    (hφ : Integrable φ (haarMeasure G)) (k : ℤ) (s : Finset ℤ) (f : Lp ℂ 2 (haarMeasure G)) :
    (smoothedDyadicVecCLM σ hφ k s f : G → EuclideanSpace ℂ s) =ᵐ[haarMeasure G]
      fun x ↦ WithLp.toLp 2 (fun j : s ↦ haarConv (smoothedKernel (dilatedComplexMeasure
        ((2 : ℝ) ^ (j : ℤ)) σ) (dyadicKernel φ ((j : ℤ) + k))) (f : G → ℂ) x) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let L (j : s) := (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single j (1 : ℂ))
  have hsum : smoothedDyadicVecCLM σ hφ k s f = ∑ j : s, (L j).compLpL 2 (haarMeasure G)
      (haarConvCLM (smDyad σ φ k j) (integrable_smDyad σ hφ k j) 2 f) := by
    simp [smoothedDyadicVecCLM, L, smDyad]
  have hall : ∀ᵐ x ∂haarMeasure G, ∀ j : s, (((L j).compLpL 2 (haarMeasure G)
      (haarConvCLM (smDyad σ φ k j) (integrable_smDyad σ hφ k j) 2 f) :
        Lp (EuclideanSpace ℂ s) 2 (haarMeasure G)) : G → EuclideanSpace ℂ s) x =
      haarConv (smDyad σ φ k j) (f : G → ℂ) x • EuclideanSpace.single j (1 : ℂ) :=
    ae_all_iff.mpr fun j ↦ by
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (L j)
        (haarConvCLM (smDyad σ φ k j) (integrable_smDyad σ hφ k j) 2 f),
        haarConvCLM_coeFn (smDyad σ φ k j) (integrable_smDyad σ hφ k j) 2 f] with _ h1 h2
      rw [h1, h2]; simp [L]
  filter_upwards [hsum ▸ lp_coeFn_finset_sum Finset.univ _, hall] with _ hx1 hxj
  rw [hx1, Finset.sum_congr rfl fun j _ ↦ hxj j]; ext j; simp [Pi.single_apply]
/-- **Vector-valued $L^2$ operator-norm decay bound** for `smoothedDyadicVecCLM`:
$\|f \mapsto ((\sigma_j * \Phi_{j+k}) * f)_{j \in s}\|_{L^2 \to L^2(\ell^2(s))} \le
\sqrt{2}\, 2^a M \cdot 2^{-a |k|}$ uniformly in `s`. -/
theorem opNorm_smoothedDyadicVecCLM_le (hR : IsRocklandSpectralFamily μPl π E ν)
    (σ : ComplexMeasure G) {a M : ℝ} (ha : 0 < a)
    (hσ : ∀ ξ : X, SatisfiesRocklandPowerBound (E ξ) (a / ν) M (measureFourierTransform (π ξ) σ) ∧
      SatisfiesRocklandPowerBound (E ξ) (-(a / ν)) M (measureFourierTransform (π ξ) σ))
    {φ : G → ℂ} (hφ : Integrable φ (haarMeasure G))
    (hrep : ∀ ξ : X, groupFourierTransform (π ξ) φ = (E ξ).integral (dyadicBumpSymbol ν hR.1))
    (k : ℤ) (s : Finset ℤ) : ‖smoothedDyadicVecCLM σ hφ k s‖ ≤
      Real.sqrt 2 * ((2 : ℝ) ^ a * M) * (2 : ℝ) ^ (-a * |(k : ℝ)|) := by
  obtain ⟨ξ₀⟩ := nonempty_of_isPlancherelFamily hR.2.1; have hM : 0 ≤ M := (hσ ξ₀).1.1
  let C := Real.sqrt 2 * ((2 : ℝ) ^ a * M) * (2 : ℝ) ^ (-a * |(k : ℝ)|)
  refine opNorm_le_of_integrable_L2 _ (by positivity) fun f hf_int ↦ ?_
  have hC2 : C ^ 2 = 2 * ((2 : ℝ) ^ a * M) ^ 2 * (2 : ℝ) ^ (-2 * a * |(k : ℝ)|) := by
    dsimp [C]; rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, rpow_two_sq]; ring_nf
  have hsq : ‖smoothedDyadicVecCLM σ hφ k s f‖ ^ 2 =
      ∑ j ∈ s, ∫ x : G, ‖haarConv (smDyad σ φ k j) (f : G → ℂ) x‖ ^ 2 ∂haarMeasure G := by
    rw [lp_norm_sq_eq_integral,
      integral_congr_ae ((smoothedDyadicVecCLM_coeFn σ hφ k s f).mono fun x hx ↦
        (congrArg (‖·‖ ^ 2) hx).trans <|
          (PiLp.norm_sq_eq_of_L2 (β := fun _ : s ↦ ℂ) _).trans
            (Finset.sum_attach s fun j ↦ ‖haarConv (smDyad σ φ k j) (f : G → ℂ) x‖ ^ 2)),
      integral_finsetSum s fun j _ ↦
        (memLp_two_iff_integrable_sq_norm (memLp_haarConv (integrable_smDyad σ hφ k j) one_le_two
          (Lp.memLp f)).aestronglyMeasurable).mp
          (memLp_haarConv (integrable_smDyad σ hφ k j) one_le_two (Lp.memLp f))]
  have hbd := l2_finset_sum_smoothed_dilated_le hR σ ha hσ hφ hrep k s hf_int (Lp.memLp f)
  rw [← hsq, ← hC2, ← lp_norm_sq_eq_integral f, ← mul_pow] at hbd
  exact le_of_sq_le_sq hbd (by positivity)
/-- **Two-sided scalar signed-sum $L^2$ spectral decay bound**: under both left and right
fractional Rockland power bounds on $\widehat{d\sigma}(\pi_\xi)$, any bounded-coefficient sum
$\sum_{j \in s} \varepsilon_j (\sigma_j * \Phi_{j+k})$ ($|\varepsilon_j| \le 1$) has $L^2(G)$
operator norm at most $\frac{4 \cdot 2^a}{1 - 2^{-a/2}}\, M \cdot 2^{-(a/2)|k|}$, independent of
$s$ and $\varepsilon$. -/
theorem opNorm_weightedSum_smoothedDyadic_L2_le (hR : IsRocklandSpectralFamily μPl π E ν)
    (σ : ComplexMeasure G) {a M : ℝ} (ha : 0 < a)
    (hσ_left : ∀ ξ : X,
      SatisfiesRocklandPowerBound (E ξ) (a / ν) M (measureFourierTransform (π ξ) σ) ∧
      SatisfiesRocklandPowerBound (E ξ) (-(a / ν)) M (measureFourierTransform (π ξ) σ))
    (hσ_right : ∀ ξ : X,
      SatisfiesRocklandPowerBound (E ξ) (a / ν) M (adjoint (measureFourierTransform (π ξ) σ)) ∧
      SatisfiesRocklandPowerBound (E ξ) (-(a / ν)) M (adjoint (measureFourierTransform (π ξ) σ)))
    {φ : G → ℂ} (hφ : Integrable φ (haarMeasure G))
    (hrep : ∀ ξ : X, groupFourierTransform (π ξ) φ = (E ξ).integral (dyadicBumpSymbol ν hR.1))
    (k : ℤ) (s : Finset ℤ) {ε : ℤ → ℂ} (hε : ∀ j : ℤ, ‖ε j‖ ≤ 1) :
    ‖∑ j ∈ s, ε j • haarConvCLM (E := ℂ)
        (smoothedKernel (dilatedComplexMeasure ((2 : ℝ) ^ j) σ) (dyadicKernel φ (j + k)))
        (integrable_smoothedKernel _ (integrable_dyadicKernel hφ (j + k))) 2‖ ≤
      (4 * (2 : ℝ) ^ a / (1 - (2 : ℝ) ^ (-(a / 2)))) * M * (2 : ℝ) ^ (-(a / 2) * |(k : ℝ)|) := by
  obtain ⟨ξ₀⟩ := nonempty_of_isPlancherelFamily hR.2.1; have hM : 0 ≤ M := (hσ_left ξ₀).1.1
  have hd : 0 < 1 - (2 : ℝ) ^ (-(a / 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let C := (4 * (2 : ℝ) ^ a / (1 - (2 : ℝ) ^ (-(a / 2)))) * M * (2 : ℝ) ^ (-(a / 2) * |(k : ℝ)|)
  let K := smDyad σ φ k; let hK := integrable_smDyad σ hφ k
  let T : Lp ℂ 2 (haarMeasure G) →L[ℂ] Lp ℂ 2 (haarMeasure G) :=
    ∑ j ∈ s, ε j • haarConvCLM (E := ℂ) (K j) (hK j) 2
  refine opNorm_le_of_integrable_L2 T (by positivity) fun f hf_int ↦ ?_
  let F (x : G) := ∑ j ∈ s, ε j * haarConv (K j) (f : G → ℂ) x
  have ht1 (j : ℤ) := (integrable_haarConv_of_L1 (hK j) hf_int).const_mul (ε j)
  have hF1 : Integrable F (haarMeasure G) := integrable_finsetSum s fun j _ ↦ ht1 j
  have hF2 : MemLp F 2 (haarMeasure G) := memLp_finsetSum s fun j _ ↦
    (memLp_haarConv (hK j) one_le_two (Lp.memLp f)).const_mul _
  have hae : ((T f : Lp ℂ 2 (haarMeasure G)) : G → ℂ) =ᵐ[haarMeasure G] F := by
    have hsum : T f = ∑ j ∈ s, ε j • haarConvCLM (E := ℂ) (K j) (hK j) 2 f := by simp [T]
    have hfin : ∀ᵐ x ∂haarMeasure G, ∀ j ∈ s, ((ε j • haarConvCLM (E := ℂ) (K j) (hK j) 2 f :
        Lp ℂ 2 (haarMeasure G)) : G → ℂ) x = ε j * haarConv (K j) (f : G → ℂ) x :=
      (ae_ball_iff s.countable_toSet).mpr fun j _ ↦ by
        filter_upwards [Lp.coeFn_smul (ε j) (haarConvCLM (E := ℂ) (K j) (hK j) 2 f),
          haarConvCLM_coeFn (E := ℂ) (K j) (hK j) 2 f] with _ h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [hsum ▸ lp_coeFn_finset_sum (F := ℂ) s _, hfin] with _ hx1 hx2
    exact hx1.trans (Finset.sum_congr rfl hx2)
  have hPl := hR.2.1.2.2; have hPlf := hPl f hf_int (Lp.memLp f)
  have hsq : ‖T f‖ ^ 2 ≤ C ^ 2 * ‖f‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral (T f), integral_congr_ae (hae.mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx),
      (hPl F hF1 hF2).2.2, lp_norm_sq_eq_integral f, hPlf.2.2, ← integral_const_mul]
    refine integral_mono_ae (hPl F hF1 hF2).2.1 (hPlf.2.1.const_mul (C ^ 2)) ?_
    filter_upwards [hPlf.1, hR.2.2.2.1] with ξ hξ_hs hξ_zero
    let A := groupFourierTransform (π ξ) (f : G → ℂ); have hπξ := hR.2.1.2.1 ξ
    let S (j : ℤ) := measureFourierTransform (π ξ) (dilatedComplexMeasure ((2 : ℝ) ^ j) σ)
    let B := ∑ j ∈ s, ε j • (((E ξ).integral (dyadicSym ν hR.1 (j + k))).comp (S j))
    have hFT : groupFourierTransform (π ξ) F = A.comp B := by
      rw [groupFourierTransform_finset_sum hπξ s _ fun j _ ↦ ht1 j, ← ContinuousLinearMap.mul_def,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [ContinuousLinearMap.mul_def, groupFourierTransform_smul hπξ (ε j)
            (integrable_haarConv_of_L1 (hK j) hf_int), groupFourierTransform_haarConv hπξ (hK j)
            hf_int, groupFourierTransform_smoothedKernel hπξ _ (integrable_dyadicKernel hφ (j + k)),
          ContinuousLinearMap.comp_smul, gft_dyadicKernel hR hφ hrep (j + k) ξ]
    have hB : ‖B‖ ≤ C := opNorm_weightedSum_dyadic_le (E ξ) hR.1 ha hM (hR.2.2.1 ξ) hξ_zero S k s
      hε (fun j ↦ (gft_dyadicKernel hR hφ hrep (j + k) ξ) ▸
          opNorm_dyadicSpectral_comp_dilatedMeasure_le hR σ ha hσ_left hφ hrep j k ξ)
        (fun j m ↦ by
          conv_lhs => rw [show m = j + (m - j) by omega]
          refine opNorm_dyadicSym_comp_of_intertwine hR ha j (m - j) ξ fun ξ' U hUπ ↦
            ⟨_, ?_, (hσ_right ξ').1, (hσ_right ξ').2⟩
          dsimp only [S]; rw [measureFourierTransform_dilated hπξ (zpow_pos zero_lt_two j) σ]
          exact adjoint_intertwine U (measureFourierTransform_intertwine (hπξ.dilateRep _)
            (hR.2.1.2.1 ξ') U hUπ σ))
    rw [hFT]
    exact (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) (((hsNorm_comp_right_le hξ_hs B).trans
      (mul_le_mul_of_nonneg_left hB (hilbertSchmidtNorm_nonneg A))).trans_eq (mul_comm _ _)) 2
      ).trans_eq (mul_pow C _ 2)
  exact le_of_sq_le_sq (hsq.trans_eq (mul_pow C ‖f‖ 2).symm) (by positivity)

end SpectralDecayAndSquareFunction
end HomogeneousGroup
