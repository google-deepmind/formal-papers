module

public import PaperLib.Geometry.Convex.VolumeProduct
public import PaperLib.Geometry.IsotropicConvex.Isotropic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth Parametric Polar Integrals and Santaló Variations

This module develops $C^\infty$ smoothness and exact first- and second-order Fréchet variation
formulas for two-variable parametric polar integrals and translated polar volumes:

- **Two-variable parametric polar family (`Convex.parametricPolarFactor`)**:
  $F_S(x, \xi) = \int_S (1 + \langle x, z + \xi\rangle)^{-(\dim E + 1)}\,\mathrm{d}z$ on any
  compact subset $S \subseteq E$. We prove openness of the positivity domain, $C^\infty$
  regularity (`ContDiffOn ℝ ∞`), and exact first and second Fréchet derivatives at $(0, 0)$.
- **Santaló first- and second-order variations**: $C^\infty$ smoothness of
  $v \mapsto |(v + A)^\circ|$ on $\{v \mid -v \in \mathrm{int}(A)\}$ for an origin-interior
  convex body $A$, its exact first Fréchet derivative everywhere on this open domain, Santaló's
  first-variation formula at $0$ in terms of the barycenter of $A^\circ$, and the exact second
  Fréchet derivative at $0$ as
  $(\dim E + 1)(\dim E + 2)
  \int_{A^\circ} \langle w_1, z\rangle \langle w_2, z\rangle\,\mathrm{d}z$.

## Main declarations

- `Convex.parametricPolarFactor`, `Convex.parametricPolarFactor_def`,
  `Convex.contDiffOn_parametricPolarFactor`, `Convex.hasFDerivAt_parametricPolarFactor`,
  `Convex.hasFDerivAt_parametricPolarFactor_zero`,
  `Convex.hasFDerivAt_fderiv_parametricPolarFactor_zero`,
  `Convex.fderiv_fderiv_parametricPolarFactor_zero`
- `Convex.contDiffOn_volumeReal_oneSidedPolar_vadd`,
  `Convex.hasFDerivAt_volumeReal_oneSidedPolar_vadd`,
  `Convex.hasFDerivAt_volumeReal_oneSidedPolar_vadd_zero`,
  `Convex.fderiv_volumeReal_oneSidedPolar_vadd_zero`,
  `Convex.hasDerivAt_volumeReal_oneSidedPolar_sub_smul`,
  `Convex.hasFDerivAt_fderiv_volumeReal_oneSidedPolar_vadd_zero`,
  `Convex.fderiv_fderiv_volumeReal_oneSidedPolar_vadd_zero`

## References

* Florent Balacheff, Gil Solanes, Kroum Tzanev, *Projective transformations of convex bodies and
  volume product*, arXiv:2303.17794 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set MeasureTheory
open scoped Pointwise Topology RealInnerProductSpace ContDiff

namespace Convex

/-! ### 3. Smooth parametric integral family and Santaló first/second variations -/

section ParametricPolarHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isOpen_parametricPolarDomain {S : Set E} (hS : IsCompact S) :
    IsOpen {p : E × E | ∀ z ∈ S, 0 < 1 + ⟪p.1, z + p.2⟫} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hopen : IsOpen {q : (E × E) × E | 0 < 1 + ⟪q.1.1, q.2 + q.1.2⟫} :=
    isOpen_lt continuous_const (continuous_const.add
      ((continuous_fst.comp continuous_fst).inner
        (continuous_snd.add (continuous_snd.comp continuous_fst))))
  have htube : {p} ×ˢ S ⊆ {q : (E × E) × E | 0 < 1 + ⟪q.1.1, q.2 + q.1.2⟫} := by
    rintro ⟨q, z⟩ ⟨hq, hz⟩
    rw [mem_singleton_iff] at hq
    subst hq
    exact hp z hz
  obtain ⟨u, v, hu, -, hpu, hSv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hS hopen htube
  exact Filter.mem_of_superset (hu.mem_nhds (hpu rfl)) fun q hq z hz ↦
    huv (show (q, z) ∈ u ×ˢ v from ⟨hq, hSv hz⟩)

private noncomputable def linFstCLM : E →L[ℝ] (E × E) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.fst ℝ E E)).comp
    (innerSL ℝ (E := E))

private noncomputable def linSndCLM : E →L[ℝ] (E × E) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip (ContinuousLinearMap.snd ℝ E E)).comp
    (innerSL ℝ (E := E))

private lemma linFstCLM_apply (u : E) (h : E × E) : linFstCLM u h = ⟪u, h.1⟫ := rfl

private lemma linSndCLM_apply (u : E) (h : E × E) : linSndCLM u h = ⟪u, h.2⟫ := rfl

private lemma hasFDerivAt_inv_pow_inner_pair (d : ℕ) (p : E × E) (z : E)
    (hpz : 1 + ⟪p.1, z + p.2⟫ ≠ 0) :
    HasFDerivAt (fun q : E × E ↦ (1 + ⟪q.1, z + q.2⟫)⁻¹ ^ (d + 1))
      (-((d + 1 : ℝ) * (1 + ⟪p.1, z + p.2⟫)⁻¹ ^ (d + 2)) •
        (linFstCLM (z + p.2) + linSndCLM p.1)) p := by
  have h1 : HasFDerivAt (fun q : E × E ↦ q.1) (ContinuousLinearMap.fst ℝ E E) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : E × E ↦ z + q.2) (ContinuousLinearMap.snd ℝ E E) p :=
    (hasFDerivAt_const_add_iff z).mpr hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : E × E ↦ 1 + ⟪q.1, z + q.2⟫)
      (linFstCLM (z + p.2) + linSndCLM p.1) p := by
    refine ((hasFDerivAt_const_add_iff (1 : ℝ)).mpr (h1.inner ℝ h2)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ?_
    change ⟪p.1, h.2⟫ + ⟪h.1, z + p.2⟫ = ⟪z + p.2, h.1⟫ + ⟪p.1, h.2⟫
    rw [real_inner_comm (z + p.2) h.1, add_comm]
  have hinv : HasFDerivAt (fun q : E × E ↦ (1 + ⟪q.1, z + q.2⟫)⁻¹)
      (-((1 + ⟪p.1, z + p.2⟫) ^ 2)⁻¹ • (linFstCLM (z + p.2) + linSndCLM p.1)) p :=
    (hasDerivAt_inv hpz).comp_hasFDerivAt p h3
  refine (hinv.pow (d + 1)).congr_fderiv ?_
  have halg : ((d + 1 : ℕ) : ℝ) * (1 + ⟪p.1, z + p.2⟫)⁻¹ ^ d *
      (-((1 + ⟪p.1, z + p.2⟫) ^ 2)⁻¹) =
      -((d + 1 : ℝ) * (1 + ⟪p.1, z + p.2⟫)⁻¹ ^ (d + 2)) := by
    push_cast; rw [inv_pow, inv_pow, pow_add, pow_two]; field_simp [hpz]
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [← halg]
  ring

end ParametricPolarHelpers

section ParametricPolarFactor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- General two-variable parametric polar integral on a set $S \subseteq E$:
$F_S(x, \xi) = \int_S (1 + \langle x, z + \xi\rangle)^{-(\dim E + 1)}\,\mathrm{d}z$. -/
noncomputable def parametricPolarFactor (S : Set E) (p : E × E) : ℝ :=
  ∫ z in S, (1 + ⟪p.1, z + p.2⟫)⁻¹ ^ (Module.finrank ℝ E + 1)

/-- Definitional unfolding of `Convex.parametricPolarFactor`. -/
theorem parametricPolarFactor_def (S : Set E) (p : E × E) :
    parametricPolarFactor S p =
      ∫ z in S, (1 + ⟪p.1, z + p.2⟫)⁻¹ ^ (Module.finrank ℝ E + 1) := (rfl)

/-- Smoothness (`ContDiffOn ℝ ∞`) of the two-variable parametric polar integral
$(x, \xi) \mapsto \int_S (1 + \langle x, z + \xi\rangle)^{-(\dim E + 1)}\,\mathrm{d}z$ on the open
domain $\{(x, \xi) \mid \forall z \in S,\; 1 + \langle x, z + \xi\rangle > 0\}$ for any compact
$S \subseteq E$. -/
theorem contDiffOn_parametricPolarFactor {S : Set E} (hS : IsCompact S) :
    ContDiffOn ℝ ∞ (parametricPolarFactor S)
      {p : E × E | ∀ z ∈ S, 0 < 1 + ⟪p.1, z + p.2⟫} := by
  set U : Set (E × E) := {p : E × E | ∀ z ∈ S, 0 < 1 + ⟪p.1, z + p.2⟫}
  have hU : IsOpen U := isOpen_parametricPolarDomain hS
  have hf : ContDiffOn ℝ ∞
      (Function.uncurry fun (p : E × E) (z : E) ↦
        (1 + ⟪p.1, z + p.2⟫)⁻¹ ^ (Module.finrank ℝ E + 1)) (U ×ˢ S) := by
    have hinner : ContDiffOn ℝ ∞
        (fun q : (E × E) × E ↦ 1 + ⟪q.1.1, q.2 + q.1.2⟫) (U ×ˢ S) :=
      contDiffOn_const.add ((contDiff_fst.comp contDiff_fst).contDiffOn.inner ℝ
        (contDiff_snd.add (contDiff_snd.comp contDiff_fst)).contDiffOn)
    exact (hinner.inv fun q hq ↦ (hq.1 q.2 hq.2).ne').pow (Module.finrank ℝ E + 1)
  exact hf.parametric_integral (μ := volume) hU hS Subset.rfl hS.measure_lt_top.ne

/-- Exact first Fréchet derivative of `Convex.parametricPolarFactor S` at any point $p = (x, \xi)$
in the open domain $\{(x, \xi) \mid \forall z \in S,\; 1 + \langle x, z + \xi\rangle > 0\}$. -/
theorem hasFDerivAt_parametricPolarFactor {S : Set E} (hS : IsCompact S) {p : E × E}
    (hp : ∀ z ∈ S, 0 < 1 + ⟪p.1, z + p.2⟫) :
    HasFDerivAt (parametricPolarFactor S)
      (∫ z in S, -((Module.finrank ℝ E + 1 : ℝ) *
        (1 + ⟪p.1, z + p.2⟫)⁻¹ ^ (Module.finrank ℝ E + 2)) •
        ((innerSL ℝ (z + p.2)).comp (ContinuousLinearMap.fst ℝ E E) +
          (innerSL ℝ p.1).comp (ContinuousLinearMap.snd ℝ E E))) p := by
  set d := Module.finrank ℝ E
  set U : Set (E × E) := {q : E × E | ∀ z ∈ S, 0 < 1 + ⟪q.1, z + q.2⟫}
  have hU : IsOpen U := isOpen_parametricPolarDomain hS
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  have hcb_sub : Metric.closedBall p (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  let F : (E × E) → E → ℝ := fun q z ↦ (1 + ⟪q.1, z + q.2⟫)⁻¹ ^ (d + 1)
  let F' : (E × E) → E → (E × E) →L[ℝ] ℝ := fun q z ↦
    -((d + 1 : ℝ) * (1 + ⟪q.1, z + q.2⟫)⁻¹ ^ (d + 2)) •
      (linFstCLM (z + q.2) + linSndCLM q.1)
  have hcontF' : ContinuousOn (fun w : (E × E) × E ↦ F' w.1 w.2)
      (Metric.closedBall p (r / 2) ×ˢ S) := by
    have hden : ContinuousOn (fun w : (E × E) × E ↦ 1 + ⟪w.1.1, w.2 + w.1.2⟫)
        (Metric.closedBall p (r / 2) ×ˢ S) :=
      continuousOn_const.add
        ((continuous_fst.comp continuous_fst).inner
          (continuous_snd.add (continuous_snd.comp continuous_fst))).continuousOn
    have hcoeff : ContinuousOn
        (fun w : (E × E) × E ↦ -((d + 1 : ℝ) * (1 + ⟪w.1.1, w.2 + w.1.2⟫)⁻¹ ^ (d + 2)))
        (Metric.closedBall p (r / 2) ×ˢ S) :=
      (continuousOn_const.mul ((hden.inv₀ fun w hw ↦ (hcb_sub hw.1 w.2 hw.2).ne').pow _)).neg
    have hlin : Continuous (fun w : (E × E) × E ↦
        linFstCLM (w.2 + w.1.2) + linSndCLM w.1.1) :=
      (linFstCLM.continuous.comp (continuous_snd.add (continuous_snd.comp continuous_fst))).add
        (linSndCLM.continuous.comp (continuous_fst.comp continuous_fst))
    exact hcoeff.smul hlin.continuousOn
  have hcpt_prod : IsCompact (Metric.closedBall p (r / 2) ×ˢ S) :=
    (isCompact_closedBall p (r / 2)).prod hS
  obtain ⟨C, hC⟩ := (hcpt_prod.image_of_continuousOn hcontF'.norm).isBounded.exists_norm_le
  have hF_meas : ∀ᶠ q in 𝓝 p, AEStronglyMeasurable (F q) (volume.restrict S) := by
    filter_upwards [Metric.closedBall_mem_nhds p (half_pos hr)] with q hq
    have hc : ContinuousOn (F q) S :=
      ((continuousOn_const.add
        (continuous_const.inner (continuous_id.add continuous_const)).continuousOn).inv₀
        fun z hz ↦ (hcb_sub hq z hz).ne').pow _
    exact hc.aestronglyMeasurable hS.measurableSet
  have hF_int : Integrable (F p) (volume.restrict S) :=
    (((continuousOn_const.add
      (continuous_const.inner (continuous_id.add continuous_const)).continuousOn).inv₀
      fun z hz ↦ (hp z hz).ne').pow _).integrableOn_compact hS
  have hF'_meas : AEStronglyMeasurable (F' p) (volume.restrict S) :=
    (hcontF'.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z hz ↦ ⟨Metric.mem_closedBall_self (half_pos hr).le, hz⟩).aestronglyMeasurable
      hS.measurableSet
  have hbound : ∀ᵐ z ∂(volume.restrict S), ∀ q ∈ Metric.closedBall p (r / 2), ‖F' q z‖ ≤ C := by
    refine (ae_restrict_iff' hS.measurableSet).mpr (ae_of_all _ fun z hz q hq ↦ ?_)
    have h := hC ‖F' q z‖ ⟨(q, z), ⟨hq, hz⟩, rfl⟩
    simpa [Real.norm_eq_abs, abs_norm] using h
  have hdiff : ∀ᵐ z ∂(volume.restrict S), ∀ q ∈ Metric.closedBall p (r / 2),
      HasFDerivAt (F · z) (F' q z) q :=
    (ae_restrict_iff' hS.measurableSet).mpr (ae_of_all _ fun z hz q hq ↦
      hasFDerivAt_inv_pow_inner_pair d q z (hcb_sub hq z hz).ne')
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.closedBall_mem_nhds p (half_pos hr)) hF_meas hF_int hF'_meas hbound
    (integrableOn_const hS.measure_lt_top.ne) hdiff

/-- Exact first Fréchet derivative of `Convex.parametricPolarFactor S` at $(0, 0)$:
$DF_S(0, 0)(h_1, h_2) = -(\dim E + 1) \int_S \langle z, h_1\rangle\,\mathrm{d}z$. -/
theorem hasFDerivAt_parametricPolarFactor_zero {S : Set E} (hS : IsCompact S) :
    HasFDerivAt (parametricPolarFactor S)
      (-((Module.finrank ℝ E + 1 : ℝ)) •
        ((innerSL ℝ (∫ z in S, z)).comp (ContinuousLinearMap.fst ℝ E E))) (0, 0) := by
  have h0 : ∀ z ∈ S, (0 : ℝ) < 1 + ⟪(0 : E), z + (0 : E)⟫ := fun _ _ ↦ by simp
  refine (hasFDerivAt_parametricPolarFactor hS h0).congr_fderiv ?_
  have hint : IntegrableOn (fun z : E ↦
      -((Module.finrank ℝ E + 1 : ℝ) *
        (1 + ⟪(0 : E), z + (0 : E)⟫)⁻¹ ^ (Module.finrank ℝ E + 2)) •
      ((innerSL ℝ (z + (0 : E))).comp (ContinuousLinearMap.fst ℝ E E) +
        (innerSL ℝ (0 : E)).comp (ContinuousLinearMap.snd ℝ E E))) S := by
    have hc : Continuous (fun z : E ↦
        (-(Module.finrank ℝ E + 1 : ℝ)) • linFstCLM z) :=
      continuous_const.smul (f := fun _ : E ↦ -(Module.finrank ℝ E + 1 : ℝ)) linFstCLM.continuous
    refine (hc.continuousOn.integrableOn_compact hS).congr_fun (fun z _ ↦ ?_) hS.measurableSet
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [linFstCLM_apply]
  have hint_id : IntegrableOn (fun z : E ↦ z) S := continuousOn_id.integrableOn_compact hS
  refine ContinuousLinearMap.ext fun h ↦ ?_
  have hlin := (ContinuousLinearMap.apply ℝ ℝ h).integral_comp_comm hint
  change ((ContinuousLinearMap.apply ℝ ℝ h) _) = _
  rw [← hlin]
  have hcomm : ⟪h.1, ∫ z in S, z⟫ = ∫ z in S, ⟪h.1, z⟫ :=
    ((innerSL ℝ h.1).integral_comp_comm hint_id).symm
  have hpt : ∀ z : E,
      ((ContinuousLinearMap.apply ℝ ℝ h)
        (-((Module.finrank ℝ E + 1 : ℝ) *
            (1 + ⟪(0 : E), z + (0 : E)⟫)⁻¹ ^ (Module.finrank ℝ E + 2)) •
          ((innerSL ℝ (z + (0 : E))).comp (ContinuousLinearMap.fst ℝ E E) +
            (innerSL ℝ (0 : E)).comp (ContinuousLinearMap.snd ℝ E E)))) =
        -((Module.finrank ℝ E + 1 : ℝ) * ⟪h.1, z⟫) := fun z ↦ by
    change -((Module.finrank ℝ E + 1 : ℝ) *
        (1 + ⟪(0 : E), z + (0 : E)⟫)⁻¹ ^ (Module.finrank ℝ E + 2)) *
        (⟪z + 0, h.1⟫ + ⟪(0 : E), h.2⟫) = _
    simp only [inner_zero_left, add_zero, inv_one, one_pow, mul_one, real_inner_comm z h.1]
    ring
  simp_rw [hpt]
  rw [integral_neg, integral_const_mul]
  change -((Module.finrank ℝ E + 1 : ℝ) * ∫ z in S, ⟪h.1, z⟫) =
    -((Module.finrank ℝ E + 1 : ℝ)) * ⟪∫ z in S, z, h.1⟫
  rw [← hcomm, real_inner_comm (∫ z in S, z) h.1]
  ring

/-- Exact second Fréchet derivative of `Convex.parametricPolarFactor S` at $(0, 0)$:
for $(h_1, h_2)$ and $(k_1, k_2)$ in $E \times E$,
$D^2 F_S(0, 0)(h_1, h_2)(k_1, k_2)
= (\dim E + 1)(\dim E + 2) \int_S \langle z, h_1\rangle \langle z, k_1\rangle\,\mathrm{d}z
- (\dim E + 1) |S| (\langle h_1, k_2\rangle + \langle k_1, h_2\rangle)$. -/
theorem hasFDerivAt_fderiv_parametricPolarFactor_zero {S : Set E} (hS : IsCompact S) :
    HasFDerivAt (fderiv ℝ (parametricPolarFactor S))
      (∫ z in S,
        ((Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ)) •
          ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × E) ((E × E) →L[ℝ] ℝ)
              ((innerSL ℝ z).comp (ContinuousLinearMap.fst ℝ E E)))
            ((innerSL ℝ z).comp (ContinuousLinearMap.fst ℝ E E))) -
        (Module.finrank ℝ E + 1 : ℝ) •
          (((((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip
              (ContinuousLinearMap.fst ℝ E E)).comp (innerSL ℝ (E := E))) :
              E →L[ℝ] (E × E) →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E E) +
            ((((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip
              (ContinuousLinearMap.snd ℝ E E)).comp (innerSL ℝ (E := E))) :
              E →L[ℝ] (E × E) →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E E))) (0, 0) := by
  set d := Module.finrank ℝ E
  set U : Set (E × E) := {q : E × E | ∀ z ∈ S, 0 < 1 + ⟪q.1, z + q.2⟫}
  have hU : IsOpen U := isOpen_parametricPolarDomain hS
  have h0U : ((0 : E), (0 : E)) ∈ U := fun _ _ ↦ by simp
  let A : (E × E) → E → (E × E) →L[ℝ] ℝ := fun q z ↦ linFstCLM (z + q.2) + linSndCLM q.1
  let dA : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ :=
    linFstCLM.comp (ContinuousLinearMap.snd ℝ E E) +
      linSndCLM.comp (ContinuousLinearMap.fst ℝ E E)
  let cfun : (E × E) → E → ℝ := fun q z ↦
    -((d + 1 : ℝ) * (1 + ⟪q.1, z + q.2⟫)⁻¹ ^ (d + 2))
  let dcfun : (E × E) → E → (E × E) →L[ℝ] ℝ := fun q z ↦
    ((d + 1 : ℝ) * (d + 2 : ℝ) * (1 + ⟪q.1, z + q.2⟫)⁻¹ ^ (d + 3)) • A q z
  let G : (E × E) → E → (E × E) →L[ℝ] ℝ := fun q z ↦ cfun q z • A q z
  let G' : (E × E) → E → (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ := fun q z ↦
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × E) ((E × E) →L[ℝ] ℝ) (dcfun q z)) (A q z) +
      cfun q z • dA
  have hfderiv_eq : fderiv ℝ (parametricPolarFactor S) =ᶠ[𝓝 (0, 0)]
      fun q ↦ ∫ z in S, G q z := by
    filter_upwards [hU.mem_nhds h0U] with q hq
    exact (hasFDerivAt_parametricPolarFactor hS hq).fderiv
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (0, 0) h0U
  have hcb_sub : Metric.closedBall ((0 : E), (0 : E)) (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hG_diff : ∀ q ∈ Metric.closedBall ((0 : E), (0 : E)) (r / 2), ∀ z ∈ S,
      HasFDerivAt (G · z) (G' q z) q := by
    intro q hq z hz
    have hqz : 1 + ⟪q.1, z + q.2⟫ ≠ 0 := (hcb_sub hq z hz).ne'
    have hc_fd : HasFDerivAt (cfun · z) (dcfun q z) q := by
      have hpow := hasFDerivAt_inv_pow_inner_pair (d + 1) q z hqz
      refine ((hpow.const_mul (d + 1 : ℝ)).neg).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun h ↦ ?_
      change -((d + 1 : ℝ) * (-((↑(d + 1) + 1) * (1 + ⟪q.1, z + q.2⟫)⁻¹ ^ (d + 1 + 2)) *
          A q z h)) =
        ((d + 1 : ℝ) * (d + 2 : ℝ) * (1 + ⟪q.1, z + q.2⟫)⁻¹ ^ (d + 3)) * A q z h
      push_cast
      ring
    have hA_fd : HasFDerivAt (A · z) dA q := by
      have h1 : HasFDerivAt (fun p : E × E ↦ linFstCLM (z + p.2))
          (linFstCLM.comp (ContinuousLinearMap.snd ℝ E E)) q :=
        ContinuousLinearMap.hasFDerivAt (linFstCLM (E := E)) |>.comp q
          ((hasFDerivAt_const_add_iff z).mpr hasFDerivAt_snd)
      have h2 : HasFDerivAt (fun p : E × E ↦ linSndCLM p.1)
          (linSndCLM.comp (ContinuousLinearMap.fst ℝ E E)) q :=
        ContinuousLinearMap.hasFDerivAt (linSndCLM (E := E)) |>.comp q hasFDerivAt_fst
      exact h1.add h2
    refine (hc_fd.smul hA_fd).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ContinuousLinearMap.ext fun k ↦ ?_
    change cfun q z * dA h k + dcfun q z h * A q z k =
      dcfun q z h * A q z k + cfun q z * dA h k
    ring
  have hA_cont : Continuous (fun w : (E × E) × E ↦ A w.1 w.2) :=
    (linFstCLM.continuous.comp (continuous_snd.add (continuous_snd.comp continuous_fst))).add
      (linSndCLM.continuous.comp (continuous_fst.comp continuous_fst))
  have hcontG' : ContinuousOn (fun w : (E × E) × E ↦ G' w.1 w.2)
      (Metric.closedBall ((0 : E), (0 : E)) (r / 2) ×ˢ S) := by
    have hden : ContinuousOn (fun w : (E × E) × E ↦ 1 + ⟪w.1.1, w.2 + w.1.2⟫)
        (Metric.closedBall ((0 : E), (0 : E)) (r / 2) ×ˢ S) :=
      continuousOn_const.add
        ((continuous_fst.comp continuous_fst).inner
          (continuous_snd.add (continuous_snd.comp continuous_fst))).continuousOn
    have hc_cont : ContinuousOn (fun w : (E × E) × E ↦ cfun w.1 w.2)
        (Metric.closedBall ((0 : E), (0 : E)) (r / 2) ×ˢ S) :=
      (continuousOn_const.mul ((hden.inv₀ fun w hw ↦ (hcb_sub hw.1 w.2 hw.2).ne').pow _)).neg
    have hdc_cont : ContinuousOn (fun w : (E × E) × E ↦ dcfun w.1 w.2)
        (Metric.closedBall ((0 : E), (0 : E)) (r / 2) ×ˢ S) :=
      (continuousOn_const.mul ((hden.inv₀ fun w hw ↦ (hcb_sub hw.1 w.2 hw.2).ne').pow _)).smul
        hA_cont.continuousOn
    have hbil : Continuous (fun p : ((E × E) →L[ℝ] ℝ) × ((E × E) →L[ℝ] ℝ) ↦
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × E) ((E × E) →L[ℝ] ℝ) p.1) p.2) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × E)
        ((E × E) →L[ℝ] ℝ)).isBoundedBilinearMap.continuous
    exact (hbil.comp_continuousOn (hdc_cont.prodMk hA_cont.continuousOn)).add
      (hc_cont.smul continuousOn_const)
  have hcpt_prod : IsCompact (Metric.closedBall ((0 : E), (0 : E)) (r / 2) ×ˢ S) :=
    (isCompact_closedBall ((0 : E), (0 : E)) (r / 2)).prod hS
  obtain ⟨C, hC⟩ := (hcpt_prod.image_of_continuousOn hcontG'.norm).isBounded.exists_norm_le
  have hG_meas : ∀ᶠ q in 𝓝 ((0 : E), (0 : E)),
      AEStronglyMeasurable (G q) (volume.restrict S) := by
    filter_upwards [Metric.closedBall_mem_nhds ((0 : E), (0 : E)) (half_pos hr)] with q hq
    have hden : ContinuousOn (fun z : E ↦ 1 + ⟪q.1, z + q.2⟫) S :=
      continuousOn_const.add
        (continuous_const.inner (continuous_id.add continuous_const)).continuousOn
    have hc : ContinuousOn (G q) S :=
      ((continuousOn_const.mul ((hden.inv₀ fun z hz ↦ (hcb_sub hq z hz).ne').pow _)).neg).smul
        (hA_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact hc.aestronglyMeasurable hS.measurableSet
  have hG_int : Integrable (G (0, 0)) (volume.restrict S) := by
    have hden0 : ContinuousOn (fun z : E ↦ 1 + ⟪(0 : E), z + (0 : E)⟫) S :=
      continuousOn_const.add
        (continuous_const.inner (continuous_id.add continuous_const)).continuousOn
    have h0A : ContinuousOn (fun z : E ↦ A (0, 0) z) S :=
      (hA_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hc : ContinuousOn (G (0, 0)) S :=
      ((continuousOn_const.mul
        ((hden0.inv₀ fun z hz ↦ (h0U z hz).ne').pow _)).neg).smul h0A
    exact hc.integrableOn_compact hS
  have hG'_meas : AEStronglyMeasurable (G' (0, 0)) (volume.restrict S) :=
    (hcontG'.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z hz ↦ ⟨Metric.mem_closedBall_self (half_pos hr).le, hz⟩).aestronglyMeasurable
      hS.measurableSet
  have hbound : ∀ᵐ z ∂(volume.restrict S),
      ∀ q ∈ Metric.closedBall ((0 : E), (0 : E)) (r / 2), ‖G' q z‖ ≤ C := by
    refine (ae_restrict_iff' hS.measurableSet).mpr (ae_of_all _ fun z hz q hq ↦ ?_)
    have h := hC ‖G' q z‖ ⟨(q, z), ⟨hq, hz⟩, rfl⟩
    simpa [Real.norm_eq_abs, abs_norm] using h
  have hdiff_ae : ∀ᵐ z ∂(volume.restrict S),
      ∀ q ∈ Metric.closedBall ((0 : E), (0 : E)) (r / 2), HasFDerivAt (G · z) (G' q z) q :=
    (ae_restrict_iff' hS.measurableSet).mpr (ae_of_all _ fun z hz q hq ↦ hG_diff q hq z hz)
  have hres := (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.closedBall_mem_nhds ((0 : E), (0 : E)) (half_pos hr)) hG_meas hG_int hG'_meas hbound
    (integrableOn_const hS.measure_lt_top.ne) hdiff_ae).congr_of_eventuallyEq hfderiv_eq
  refine hres.congr_fderiv ?_
  refine setIntegral_congr_fun hS.measurableSet fun z _ ↦ ?_
  refine ContinuousLinearMap.ext fun h ↦ ContinuousLinearMap.ext fun k ↦ ?_
  have hA0 : ∀ u : E × E, A (0, 0) z u = ⟪z, u.1⟫ := fun u ↦ by
    change ⟪z + 0, u.1⟫ + ⟪(0 : E), u.2⟫ = ⟪z, u.1⟫
    simp
  have hc0 : cfun (0, 0) z = -(d + 1 : ℝ) := by simp [cfun]
  have hdc0 : ∀ u : E × E, dcfun (0, 0) z u = (d + 1 : ℝ) * (d + 2 : ℝ) * ⟪z, u.1⟫ := fun u ↦ by
    change ((d + 1 : ℝ) * (d + 2 : ℝ) * (1 + ⟪(0 : E), z + (0 : E)⟫)⁻¹ ^ (d + 3)) * A (0, 0) z u = _
    rw [hA0 u]; simp
  have hdA0 : dA h k = ⟪h.2, k.1⟫ + ⟪h.1, k.2⟫ := rfl
  change dcfun (0, 0) z h * A (0, 0) z k + cfun (0, 0) z * dA h k =
    ((d + 1 : ℝ) * (d + 2 : ℝ)) * (⟪z, h.1⟫ * ⟪z, k.1⟫) -
      (d + 1 : ℝ) * (⟪h.2, k.1⟫ + ⟪h.1, k.2⟫)
  rw [hdc0 h, hA0 k, hc0, hdA0]
  ring

private lemma integrableOn_parametricPolarHessian {S : Set E} (hS : IsCompact S) :
    IntegrableOn (fun z : E ↦
      ((Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ)) •
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × E) ((E × E) →L[ℝ] ℝ)
            (linFstCLM z)) (linFstCLM z)) -
      (Module.finrank ℝ E + 1 : ℝ) •
        (linFstCLM.comp (ContinuousLinearMap.snd ℝ E E) +
          linSndCLM.comp (ContinuousLinearMap.fst ℝ E E))) S := by
  have hbil :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × E) ((E × E) →L[ℝ] ℝ)).isBoundedBilinearMap
  exact ((continuous_const.smul
    (f := fun _ : E ↦ (Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ))
    (hbil.continuous.comp (linFstCLM.continuous.prodMk linFstCLM.continuous))).sub
      continuous_const).continuousOn.integrableOn_compact hS

/-- Bilinear evaluation of the second Fréchet derivative of `Convex.parametricPolarFactor S` at
$(0, 0)$:
$D^2 F_S(0, 0)(h_1, h_2)(k_1, k_2)
= (\dim E + 1)(\dim E + 2) \int_S \langle z, h_1\rangle \langle z, k_1\rangle\,\mathrm{d}z
- (\dim E + 1) |S| (\langle h_2, k_1\rangle + \langle h_1, k_2\rangle)$. -/
theorem fderiv_fderiv_parametricPolarFactor_zero {S : Set E} (hS : IsCompact S)
    (h k : E × E) :
    fderiv ℝ (fderiv ℝ (parametricPolarFactor S)) (0, 0) h k =
      (Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ) *
          (∫ z in S, ⟪z, h.1⟫ * ⟪z, k.1⟫) -
        (Module.finrank ℝ E + 1 : ℝ) * volume.real S * (⟪h.2, k.1⟫ + ⟪h.1, k.2⟫) := by
  rw [(hasFDerivAt_fderiv_parametricPolarFactor_zero hS).fderiv]
  let ev : ((E × E) →L[ℝ] (E × E) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ k).comp (ContinuousLinearMap.apply ℝ ((E × E) →L[ℝ] ℝ) h)
  have hcomm := ev.integral_comp_comm (integrableOn_parametricPolarHessian hS)
  change ev (∫ z in S,
      ((Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ)) •
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × E) ((E × E) →L[ℝ] ℝ)
            (linFstCLM z)) (linFstCLM z)) -
      (Module.finrank ℝ E + 1 : ℝ) •
        (linFstCLM.comp (ContinuousLinearMap.snd ℝ E E) +
          linSndCLM.comp (ContinuousLinearMap.fst ℝ E E))) = _
  rw [← hcomm]
  have hi1 : IntegrableOn (fun z : E ↦
      ((Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ)) * (⟪z, h.1⟫ * ⟪z, k.1⟫)) S :=
    (continuous_const.mul ((continuous_id.inner continuous_const).mul
      (continuous_id.inner continuous_const))).continuousOn.integrableOn_compact hS
  change (∫ z in S,
      ((Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ)) * (⟪z, h.1⟫ * ⟪z, k.1⟫) -
        (Module.finrank ℝ E + 1 : ℝ) * (⟪h.2, k.1⟫ + ⟪h.1, k.2⟫)) = _
  rw [integral_sub hi1 (integrableOn_const hS.measure_lt_top.ne), integral_const_mul,
    setIntegral_const, smul_eq_mul]
  ring

end ParametricPolarFactor

section SantaloVariations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volumeReal_oneSidedPolar_vadd_eq_parametric (A : ConvexBody E)
    (hA : (0 : E) ∈ interior (A : Set E)) {v : E} (hv : -v ∈ interior (A : Set E)) :
    volume.real (InnerProductSpace.oneSidedPolar (v +ᵥ (A : Set E))) =
      parametricPolarFactor (InnerProductSpace.oneSidedPolar (A : Set E)) (v, 0) := by
  rw [volumeReal_oneSidedPolar_vadd_eq_integral A hA hv, parametricPolarFactor_def]
  simp only [add_zero]

/-- $C^\infty$ smoothness (`ContDiffOn ℝ ∞`) of the translated polar volume
$v \mapsto |(v + A)^\circ|$ on the open set $\{v \in E \mid -v \in \mathrm{int}(A)\}$. -/
theorem contDiffOn_volumeReal_oneSidedPolar_vadd (A : ConvexBody E)
    (hA : (0 : E) ∈ interior (A : Set E)) :
    ContDiffOn ℝ ∞
      (fun v : E ↦ volume.real (InnerProductSpace.oneSidedPolar (v +ᵥ (A : Set E))))
      {v : E | -v ∈ interior (A : Set E)} := by
  have hS : IsCompact (InnerProductSpace.oneSidedPolar (A : Set E)) := A.isCompact_oneSidedPolar hA
  have hcomp : ContDiffOn ℝ ∞
      (fun v : E ↦ parametricPolarFactor (InnerProductSpace.oneSidedPolar (A : Set E)) (v, 0))
      {v : E | -v ∈ interior (A : Set E)} := by
    refine (contDiffOn_parametricPolarFactor hS).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun v hv ↦ ?_
    intro z hz
    simpa using (neg_mem_interior_iff_forall_one_add_inner_pos hA v).mp hv z hz
  exact hcomp.congr fun v hv ↦ volumeReal_oneSidedPolar_vadd_eq_parametric A hA hv

/-- Exact Fréchet derivative of $v \mapsto |(v + A)^\circ|$ at any $v$ with
$-v \in \mathrm{int}(A)$:
$D_v |(v + A)^\circ|(w) = -(\dim E + 1) \int_{A^\circ} (1 + \langle v, z\rangle)^{-(\dim E + 2)}
\langle z, w\rangle\,\mathrm{d}z$. -/
theorem hasFDerivAt_volumeReal_oneSidedPolar_vadd (A : ConvexBody E)
    (hA : (0 : E) ∈ interior (A : Set E)) {v : E} (hv : -v ∈ interior (A : Set E)) :
    HasFDerivAt
      (fun u : E ↦ volume.real (InnerProductSpace.oneSidedPolar (u +ᵥ (A : Set E))))
      (∫ z in InnerProductSpace.oneSidedPolar (A : Set E),
        -((Module.finrank ℝ E + 1 : ℝ) *
          (1 + ⟪v, z⟫)⁻¹ ^ (Module.finrank ℝ E + 2)) • innerSL ℝ z) v := by
  have hS : IsCompact (InnerProductSpace.oneSidedPolar (A : Set E)) := A.isCompact_oneSidedPolar hA
  have hopen : IsOpen {u : E | -u ∈ interior (A : Set E)} := isOpen_interior.preimage continuous_neg
  have hev : (fun u : E ↦ volume.real (InnerProductSpace.oneSidedPolar (u +ᵥ (A : Set E)))) =ᶠ[𝓝 v]
      fun u : E ↦ parametricPolarFactor (InnerProductSpace.oneSidedPolar (A : Set E)) (u, 0) := by
    filter_upwards [hopen.mem_nhds hv] with u hu
    exact volumeReal_oneSidedPolar_vadd_eq_parametric A hA hu
  have hvp : ∀ z ∈ InnerProductSpace.oneSidedPolar (A : Set E), 0 < 1 + ⟪v, z + (0 : E)⟫ := by
    intro z hz
    simpa using (neg_mem_interior_iff_forall_one_add_inner_pos hA v).mp hv z hz
  have hcomp := (hasFDerivAt_parametricPolarFactor hS hvp).comp v
    (ContinuousLinearMap.inl ℝ E E).hasFDerivAt
  refine (hcomp.congr_of_eventuallyEq hev).congr_fderiv ?_
  have hint : IntegrableOn (fun z : E ↦
      -((Module.finrank ℝ E + 1 : ℝ) *
        (1 + ⟪v, z + (0 : E)⟫)⁻¹ ^ (Module.finrank ℝ E + 2)) •
      ((innerSL ℝ (z + (0 : E))).comp (ContinuousLinearMap.fst ℝ E E) +
        (innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ E E)))
      (InnerProductSpace.oneSidedPolar (A : Set E)) := by
    have hden : ContinuousOn (fun z : E ↦ 1 + ⟪v, z + (0 : E)⟫)
        (InnerProductSpace.oneSidedPolar (A : Set E)) :=
      continuousOn_const.add
        (continuous_const.inner (continuous_id.add continuous_const)).continuousOn
    have hc : ContinuousOn (fun z : E ↦
        -((Module.finrank ℝ E + 1 : ℝ) *
          (1 + ⟪v, z + (0 : E)⟫)⁻¹ ^ (Module.finrank ℝ E + 2)) •
        (linFstCLM (z + (0 : E)) + linSndCLM v))
        (InnerProductSpace.oneSidedPolar (A : Set E)) :=
      ((continuousOn_const.mul ((hden.inv₀ fun z hz ↦ (hvp z hz).ne').pow _)).neg).smul
        ((linFstCLM.continuous.comp (continuous_id.add continuous_const)).add
          continuous_const).continuousOn
    exact hc.integrableOn_compact hS
  have hpre := ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
    (ContinuousLinearMap.inl ℝ E E)).integral_comp_comm hint
  change ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E))
      (∫ z in InnerProductSpace.oneSidedPolar (A : Set E),
        -((Module.finrank ℝ E + 1 : ℝ) *
          (1 + ⟪v, z + (0 : E)⟫)⁻¹ ^ (Module.finrank ℝ E + 2)) •
        ((innerSL ℝ (z + (0 : E))).comp (ContinuousLinearMap.fst ℝ E E) +
          (innerSL ℝ v).comp (ContinuousLinearMap.snd ℝ E E))) = _
  rw [← hpre]
  refine setIntegral_congr_fun hS.measurableSet fun z _ ↦ ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp

/-- **Santaló's First-Variation Formula** at $v = 0$: for a convex body $A$ with
$0 \in \mathrm{int}(A)$,
$D_0 \bigl(v \mapsto |(v + A)^\circ|\bigr)
= -(\dim E + 1) |A^\circ| \, \langle b(A^\circ), \cdot\rangle$. -/
theorem hasFDerivAt_volumeReal_oneSidedPolar_vadd_zero (A : ConvexBody E)
    (hA : (0 : E) ∈ interior (A : Set E)) :
    HasFDerivAt
      (fun v : E ↦ volume.real (InnerProductSpace.oneSidedPolar (v +ᵥ (A : Set E))))
      (-((Module.finrank ℝ E + 1 : ℝ) *
          volume.real (InnerProductSpace.oneSidedPolar (A : Set E))) •
        (InnerProductSpace.toDual ℝ E
          (Convex.barycenter (InnerProductSpace.oneSidedPolar (A : Set E))))) 0 := by
  have hS : IsCompact (InnerProductSpace.oneSidedPolar (A : Set E)) := A.isCompact_oneSidedPolar hA
  have h0 : -(0 : E) ∈ interior (A : Set E) := by simpa using hA
  refine (hasFDerivAt_volumeReal_oneSidedPolar_vadd A hA h0).congr_fderiv ?_
  have hvol_pos : 0 < volume.real (InnerProductSpace.oneSidedPolar (A : Set E)) := by
    rw [← ConvexBody.coe_polarBody A hA]
    exact volumeReal_pos_of_zero_mem_interior (A.polarBody hA) (A.zero_mem_interior_polarBody hA)
  have hint_id : IntegrableOn (fun z : E ↦ z) (InnerProductSpace.oneSidedPolar (A : Set E)) :=
    continuousOn_id.integrableOn_compact hS
  have hint_sl : IntegrableOn (fun z : E ↦
      -((Module.finrank ℝ E + 1 : ℝ) *
        (1 + ⟪(0 : E), z⟫)⁻¹ ^ (Module.finrank ℝ E + 2)) • innerSL ℝ z)
      (InnerProductSpace.oneSidedPolar (A : Set E)) := by
    have hc : Continuous (fun z : E ↦ (-(Module.finrank ℝ E + 1 : ℝ)) • innerSL ℝ z) :=
      continuous_const.smul (f := fun _ : E ↦ -(Module.finrank ℝ E + 1 : ℝ))
        (innerSL ℝ (E := E)).continuous
    refine (hc.continuousOn.integrableOn_compact hS).congr_fun (fun z _ ↦ ?_) hS.measurableSet
    simp
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hcomm_apply := (ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hint_sl
  have hcomm_in : ⟪w, ∫ z in InnerProductSpace.oneSidedPolar (A : Set E), z⟫ =
      ∫ z in InnerProductSpace.oneSidedPolar (A : Set E), ⟪w, z⟫ :=
    ((innerSL ℝ w).integral_comp_comm hint_id).symm
  change (ContinuousLinearMap.apply ℝ ℝ w) _ = _
  rw [← hcomm_apply]
  have hpt : ∀ z : E,
      ((ContinuousLinearMap.apply ℝ ℝ w)
        (-((Module.finrank ℝ E + 1 : ℝ) *
            (1 + ⟪(0 : E), z⟫)⁻¹ ^ (Module.finrank ℝ E + 2)) • innerSL ℝ z)) =
        -((Module.finrank ℝ E + 1 : ℝ) * ⟪w, z⟫) := fun z ↦ by
    simp only [ContinuousLinearMap.apply_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, inner_zero_left, add_zero, inv_one, one_pow, mul_one,
      smul_eq_mul, neg_mul]
    rw [real_inner_comm z w]
  simp_rw [hpt]
  rw [integral_neg, integral_const_mul]
  change -((Module.finrank ℝ E + 1 : ℝ) *
      ∫ z in InnerProductSpace.oneSidedPolar (A : Set E), ⟪w, z⟫) =
    -((Module.finrank ℝ E + 1 : ℝ) * volume.real (InnerProductSpace.oneSidedPolar (A : Set E))) *
      ⟪Convex.barycenter (InnerProductSpace.oneSidedPolar (A : Set E)), w⟫
  rw [Convex.barycenter_def, inner_smul_left, conj_trivial, ← hcomm_in,
    real_inner_comm w (∫ z in InnerProductSpace.oneSidedPolar (A : Set E), z)]
  field_simp [hvol_pos.ne']

/-- Directional evaluation of Santaló's first-variation formula at $v = 0$:
$D_0 \bigl(v \mapsto |(v + A)^\circ|\bigr)(w)
= -(\dim E + 1) |A^\circ| \langle b(A^\circ), w\rangle$. -/
theorem fderiv_volumeReal_oneSidedPolar_vadd_zero (A : ConvexBody E)
    (hA : (0 : E) ∈ interior (A : Set E)) (w : E) :
    fderiv ℝ (fun v : E ↦ volume.real (InnerProductSpace.oneSidedPolar (v +ᵥ (A : Set E)))) 0 w =
      -(Module.finrank ℝ E + 1 : ℝ) *
        volume.real (InnerProductSpace.oneSidedPolar (A : Set E)) *
        ⟪Convex.barycenter (InnerProductSpace.oneSidedPolar (A : Set E)), w⟫ := by
  rw [(hasFDerivAt_volumeReal_oneSidedPolar_vadd_zero A hA).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  ring

/-- One-dimensional Santaló directional derivative along $t \mapsto |((-t w) + A)^\circ|$ at
$t = 0$:
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t = 0} |((-t w) + A)^\circ|
= (\dim E + 1) |A^\circ| \langle b(A^\circ), w\rangle$. -/
theorem hasDerivAt_volumeReal_oneSidedPolar_sub_smul (A : ConvexBody E)
    (hA : (0 : E) ∈ interior (A : Set E)) (w : E) :
    HasDerivAt
      (fun t : ℝ ↦ volume.real (InnerProductSpace.oneSidedPolar ((-t • w) +ᵥ (A : Set E))))
      ((Module.finrank ℝ E + 1 : ℝ) *
        volume.real (InnerProductSpace.oneSidedPolar (A : Set E)) *
        ⟪Convex.barycenter (InnerProductSpace.oneSidedPolar (A : Set E)), w⟫) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ -t • w) (-w) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).neg).smul_const w
    simpa [neg_smul] using h1
  have hfd0 : HasFDerivAt
      (fun v : E ↦ volume.real (InnerProductSpace.oneSidedPolar (v +ᵥ (A : Set E))))
      (-((Module.finrank ℝ E + 1 : ℝ) *
          volume.real (InnerProductSpace.oneSidedPolar (A : Set E))) •
        InnerProductSpace.toDual ℝ E
          (Convex.barycenter (InnerProductSpace.oneSidedPolar (A : Set E))))
      ((-0 : ℝ) • w) := by
    simpa using hasFDerivAt_volumeReal_oneSidedPolar_vadd_zero A hA
  have hcomp := hfd0.comp_hasDerivAt 0 hline
  have hval : (-((Module.finrank ℝ E + 1 : ℝ) *
        volume.real (InnerProductSpace.oneSidedPolar (A : Set E))) •
      InnerProductSpace.toDual ℝ E
        (Convex.barycenter (InnerProductSpace.oneSidedPolar (A : Set E)))) (-w) =
      (Module.finrank ℝ E + 1 : ℝ) *
        volume.real (InnerProductSpace.oneSidedPolar (A : Set E)) *
        ⟪Convex.barycenter (InnerProductSpace.oneSidedPolar (A : Set E)), w⟫ := by
    simp [InnerProductSpace.toDual_apply_apply, inner_neg_right, mul_assoc]
  exact hval ▸ hcomp

/-- Exact second Fréchet derivative of $v \mapsto |(v + A)^\circ|$ at $v = 0$. -/
theorem hasFDerivAt_fderiv_volumeReal_oneSidedPolar_vadd_zero (A : ConvexBody E)
    (hA : (0 : E) ∈ interior (A : Set E)) :
    HasFDerivAt
      (fderiv ℝ (fun v : E ↦ volume.real (InnerProductSpace.oneSidedPolar (v +ᵥ (A : Set E)))))
      (∫ z in InnerProductSpace.oneSidedPolar (A : Set E),
        ((Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ)) •
          ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E (E →L[ℝ] ℝ) (innerSL ℝ z))
            (innerSL ℝ z))) 0 := by
  have hS : IsCompact (InnerProductSpace.oneSidedPolar (A : Set E)) := A.isCompact_oneSidedPolar hA
  have hopen : IsOpen {u : E | -u ∈ interior (A : Set E)} := isOpen_interior.preimage continuous_neg
  have h0 : -(0 : E) ∈ interior (A : Set E) := by simpa using hA
  have hfderiv_ev : fderiv ℝ
      (fun v : E ↦ volume.real (InnerProductSpace.oneSidedPolar (v +ᵥ (A : Set E)))) =ᶠ[𝓝 0]
      fun v : E ↦ (fderiv ℝ (parametricPolarFactor (InnerProductSpace.oneSidedPolar (A : Set E)))
        (v, 0)).comp (ContinuousLinearMap.inl ℝ E E) := by
    filter_upwards [hopen.mem_nhds h0] with v hv
    have hev : (fun u : E ↦ volume.real (InnerProductSpace.oneSidedPolar (u +ᵥ (A : Set E))))
        =ᶠ[𝓝 v] fun u : E ↦
          parametricPolarFactor (InnerProductSpace.oneSidedPolar (A : Set E)) (u, 0) := by
      filter_upwards [hopen.mem_nhds hv] with u hu
      exact volumeReal_oneSidedPolar_vadd_eq_parametric A hA hu
    have hvp : ∀ z ∈ InnerProductSpace.oneSidedPolar (A : Set E), 0 < 1 + ⟪v, z + (0 : E)⟫ := by
      intro z hz
      simpa using (neg_mem_interior_iff_forall_one_add_inner_pos hA v).mp hv z hz
    have hfd := (hasFDerivAt_parametricPolarFactor hS hvp).comp v
      (ContinuousLinearMap.inl ℝ E E).hasFDerivAt
    rw [(hfd.congr_of_eventuallyEq hev).fderiv, (hasFDerivAt_parametricPolarFactor hS hvp).fderiv]
    rfl
  let postComp : ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E)
  have hcomp1 := postComp.hasFDerivAt.comp ((ContinuousLinearMap.inl ℝ E E) (0 : E))
    (hasFDerivAt_fderiv_parametricPolarFactor_zero hS)
  have hcomp := hcomp1.comp (0 : E)
    (ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.inl ℝ E E) (x := (0 : E)))
  refine (hcomp.congr_of_eventuallyEq hfderiv_ev).congr_fderiv ?_
  let mapOp : ((E × E) →L[ℝ] (E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ E (E × E) (E →L[ℝ] ℝ)).flip
      (ContinuousLinearMap.inl ℝ E E)).comp
      ((ContinuousLinearMap.compL ℝ (E × E) ((E × E) →L[ℝ] ℝ) (E →L[ℝ] ℝ)) postComp)
  have hcomm := mapOp.integral_comp_comm (integrableOn_parametricPolarHessian hS)
  change mapOp (∫ z in InnerProductSpace.oneSidedPolar (A : Set E),
      ((Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ)) •
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × E) ((E × E) →L[ℝ] ℝ)
            (linFstCLM z)) (linFstCLM z)) -
      (Module.finrank ℝ E + 1 : ℝ) •
        (linFstCLM.comp (ContinuousLinearMap.snd ℝ E E) +
          linSndCLM.comp (ContinuousLinearMap.fst ℝ E E))) = _
  rw [← hcomm]
  refine setIntegral_congr_fun hS.measurableSet fun z _ ↦ ?_
  refine ContinuousLinearMap.ext fun w₁ ↦ ContinuousLinearMap.ext fun w₂ ↦ ?_
  change (((Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ)) *
      (⟪z, w₁⟫ * ⟪z, w₂⟫) -
      (Module.finrank ℝ E + 1 : ℝ) * (⟪(0 : E), w₂⟫ + ⟪w₁, (0 : E)⟫)) =
    ((Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ)) * (⟪z, w₁⟫ * ⟪z, w₂⟫)
  simp

/-- Bilinear evaluation of the second Fréchet derivative of $v \mapsto |(v + A)^\circ|$ at
$v = 0$:
$D^2_0 \bigl(v \mapsto |(v + A)^\circ|\bigr)(w_1, w_2)
= (\dim E + 1)(\dim E + 2)
\int_{A^\circ} \langle w_1, z\rangle \langle w_2, z\rangle\,\mathrm{d}z$. -/
theorem fderiv_fderiv_volumeReal_oneSidedPolar_vadd_zero (A : ConvexBody E)
    (hA : (0 : E) ∈ interior (A : Set E)) (w₁ w₂ : E) :
    fderiv ℝ (fderiv ℝ
      (fun v : E ↦ volume.real (InnerProductSpace.oneSidedPolar (v +ᵥ (A : Set E))))) 0 w₁ w₂ =
      (Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ) *
        ∫ z in InnerProductSpace.oneSidedPolar (A : Set E), ⟪w₁, z⟫ * ⟪w₂, z⟫ := by
  have hS : IsCompact (InnerProductSpace.oneSidedPolar (A : Set E)) := A.isCompact_oneSidedPolar hA
  rw [(hasFDerivAt_fderiv_volumeReal_oneSidedPolar_vadd_zero A hA).fderiv]
  have hint : IntegrableOn (fun z : E ↦
      ((Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ)) •
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E (E →L[ℝ] ℝ) (innerSL ℝ z)) (innerSL ℝ z)))
      (InnerProductSpace.oneSidedPolar (A : Set E)) := by
    have hbil := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E (E →L[ℝ] ℝ)).isBoundedBilinearMap
    exact (continuous_const.smul
      (f := fun _ : E ↦ (Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ))
      (hbil.continuous.comp
        ((innerSL ℝ (E := E)).continuous.prodMk (innerSL ℝ (E := E)).continuous))).continuousOn
      |>.integrableOn_compact hS
  let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w₂).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) w₁)
  have hcomm := ev.integral_comp_comm hint
  change ev _ = _
  rw [← hcomm]
  change (∫ z in InnerProductSpace.oneSidedPolar (A : Set E),
      ((Module.finrank ℝ E + 1 : ℝ) * (Module.finrank ℝ E + 2 : ℝ)) * (⟪z, w₁⟫ * ⟪z, w₂⟫)) = _
  rw [integral_const_mul]
  congr 1
  exact setIntegral_congr_fun hS.measurableSet fun z _ ↦ by
    rw [real_inner_comm z w₁, real_inner_comm z w₂]

end SantaloVariations

end Convex
