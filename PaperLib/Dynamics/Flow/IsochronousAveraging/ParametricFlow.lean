module

public import PaperLib.Dynamics.Flow.IsochronousAveraging.Volterra
public import Mathlib.Analysis.Calculus.ImplicitContDiff

import Mathlib.Analysis.Calculus.TangentCone.Prod
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic

/-!
# Isochronous Averaging: Parametric Picard Flow and First-Order Variational Jets

Local $C^2$ parametric flow, stroboscopic Poincaré return map, periodic-orbit gluing equivalence,
and first-order variational jets for time-dependent perturbed differential equations on Banach
spaces:

1. **Unit-rescaled Picard residual and $C^2$ implicit path family**: applying the Banach-space $C^2$
   Implicit Function Theorem to `PaperLib.Dynamics.picardPerturbedResidual` around
   $((x_0(0), 0), 0)$ using `PaperLib.Dynamics.volterraEquiv` produces
   `PaperLib.Dynamics.parametricPerturbedPath`, `PaperLib.Dynamics.parametricPerturbedCurve`, and
   the time-$T$ return map `PaperLib.Dynamics.poincareEndpoint`.
2. **Unified local flow, uniqueness, periodic equivalence, and variational jets**:
   `PaperLib.Dynamics.exists_isOpen_poincareEndpoint` establishes $C^2$ smoothness on an open
   product $W_0 \times (-\varepsilon_1, \varepsilon_1)$, uniqueness on $[0, T]$, exact $T$-periodic
   gluing equivalence with global $C^2$ periodic solutions in $U$, and first-order spatial and
   parameter derivatives at $\varepsilon = 0$ via `PaperLib.Dynamics.variationalPropagator` and
   `PaperLib.Dynamics.malkinFullBifurcationMap`.
3. **Smooth dependence of inverse monodromy operators**:
   `PaperLib.Dynamics.contDiffOn_one_variationalPropagatorInv_family` proves that along a $C^1$
   family $x_0 : P \to \mathbb{R} \to U$ of unperturbed trajectories on $V \times [0, T]$, the
   inverse propagator $\alpha \mapsto \mathcal{M}_{x_0(\alpha)}(T)^{-1}$ is of class $C^1$ on $V$.

## Main declarations

- `PaperLib.Dynamics.picardPerturbedResidual`, `PaperLib.Dynamics.parametricPerturbedPath`,
  `PaperLib.Dynamics.parametricPerturbedCurve`, `PaperLib.Dynamics.poincareEndpoint`:
  unit-rescaled Picard residual, implicit $C^2$ path family, rescaled trajectory on $[0, T]$, and
  time-$T$ return map.
- `PaperLib.Dynamics.contDiffOn_two_picardPerturbedResidual`,
  `PaperLib.Dynamics.hasFDerivAt_picardPerturbedResidual_zero_right`,
  `PaperLib.Dynamics.picardPerturbedResidual_base`: $C^2$ regularity, full linearization along
  $\varepsilon = 0$, and base-point vanishing of the Picard residual.
- `PaperLib.Dynamics.exists_isOpen_poincareEndpoint`: unified $C^2$ local parametric flow,
  uniqueness on $[0, T]$, $T$-periodic orbit equivalence, and exact first-order variational jets
  at $\varepsilon = 0$.
- `PaperLib.Dynamics.contDiffOn_one_variationalPropagatorInv_family`: $C^1$ dependence of the
  inverse monodromy operator $\alpha \mapsto \mathcal{M}_{x_0(\alpha)}(T)^{-1}$ along a $C^1$
  family of unperturbed trajectories.

## References

* Clara Cufí-Cabré, Jaume Llibre, *Limit cycles of linear vector fields on $(\mathbb{S}^2)^m
  \times \mathbb{R}^n$*, arXiv:2207.07006 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set intervalIntegral
open scoped ContinuousMap ContDiff NNReal Topology

namespace PaperLib.Dynamics

noncomputable section ParametricPerturbedFlow

section ResidualNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unit-rescaled Picard residual around a reference trajectory $x_0$: for parameter
$(z, \varepsilon) \in E \times \mathbb{R}$ and perturbation path $u \in C([0, 1], E)$ representing
the curve $t \mapsto x_0(t) + u(t / T)$ on $[0, T]$, this evaluates to
$s \mapsto x_0(s T) + u(s) - z -
  \int_0^s T \cdot F\bigl(r T, x_0(r T) + u(r), \varepsilon\bigr)\,dr$
whenever the curve remains in $U$. -/
def picardPerturbedResidual (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (T : ℝ) (x₀ : ℝ → E) (p : (E × ℝ) × C(Icc (0 : ℝ) 1, E)) : C(Icc (0 : ℝ) 1, E) :=
  ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ x₀ ((s : ℝ) * T)) 0 + p.2 -
    ContinuousMap.const _ p.1.1 -
    ContinuousMap.unitIntervalIntegral
      (ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦
        T • symmetrizedPerturbedField F₀ F₁ F₂
          ((s : ℝ) * T, x₀ ((s : ℝ) * T) + p.2 s, p.1.2)) 0)

/-- Definitional unfolding of `PaperLib.Dynamics.picardPerturbedResidual`. -/
theorem picardPerturbedResidual_def (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (T : ℝ) (x₀ : ℝ → E) (p : (E × ℝ) × C(Icc (0 : ℝ) 1, E)) :
    picardPerturbedResidual F₀ F₁ F₂ T x₀ p =
      ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ x₀ ((s : ℝ) * T)) 0 + p.2 -
        ContinuousMap.const _ p.1.1 -
        ContinuousMap.unitIntervalIntegral
          (ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦
            T • symmetrizedPerturbedField F₀ F₁ F₂
              ((s : ℝ) * T, x₀ ((s : ℝ) * T) + p.2 s, p.1.2)) 0) := by rfl

private def picardLinearInput :
    ((E × ℝ) × C(Icc (0 : ℝ) 1, E)) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ × E × ℝ) :=
  ((((ContinuousLinearMap.inr ℝ ℝ (E × ℝ)).comp
    (ContinuousLinearMap.inr ℝ E ℝ)).compLeftContinuous ℝ (Icc (0 : ℝ) 1)).comp
      ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).comp
        ((ContinuousLinearMap.snd ℝ E ℝ).comp
          (ContinuousLinearMap.fst ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E))))) +
    ((((ContinuousLinearMap.inr ℝ ℝ (E × ℝ)).comp
      (ContinuousLinearMap.inl ℝ E ℝ)).compLeftContinuous ℝ (Icc (0 : ℝ) 1)).comp
        (ContinuousLinearMap.snd ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E)))

private lemma picardLinearInput_apply (p : (E × ℝ) × C(Icc (0 : ℝ) 1, E))
    (s : Icc (0 : ℝ) 1) : picardLinearInput p s = (0, p.2 s, p.1.2) := by
  simp [picardLinearInput]

omit [NormedSpace ℝ E] in
private lemma isOpen_picardPerturbedDomain {U : Set E} (hU : IsOpen U) {T ε₀ : ℝ}
    (hT : 0 ≤ T) {x₀ : ℝ → E} (hx₀ : ContinuousOn x₀ (Icc 0 T)) :
    IsOpen {p : (E × ℝ) × C(Icc (0 : ℝ) 1, E) |
      p.1.2 ∈ Ioo (-ε₀) ε₀ ∧ ∀ s : Icc (0 : ℝ) 1, x₀ ((s : ℝ) * T) + p.2 s ∈ U} := by
  let S_ε : Set ((E × ℝ) × C(Icc (0 : ℝ) 1, E)) :=
    (fun p : (E × ℝ) × C(Icc (0 : ℝ) 1, E) ↦ p.1.2) ⁻¹' Ioo (-ε₀) ε₀
  have hS_ε : IsOpen S_ε := isOpen_Ioo.preimage (continuous_snd.comp continuous_fst)
  let Φ : (E × ℝ) × C(Icc (0 : ℝ) 1, E) → C(Icc (0 : ℝ) 1, E) := fun p ↦
    ⟨fun s ↦ x₀ ((s : ℝ) * T), hx₀.comp_continuous (continuous_subtypeVal.mul continuous_const)
      fun s ↦ ⟨mul_nonneg s.property.1 hT, mul_le_of_le_one_left hT s.property.2⟩⟩ + p.2
  have hS_U : IsOpen {p : (E × ℝ) × C(Icc (0 : ℝ) 1, E) | ∀ s : Icc (0 : ℝ) 1, Φ p s ∈ U} := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hnear := (continuous_const.add continuous_snd : Continuous Φ).continuousAt.eventually
      (ContinuousMap.eventually_mapsTo isCompact_univ hU fun s _ ↦ hp s)
    exact hnear.mono fun q hq s ↦ hq (mem_univ s)
  exact hS_ε.inter hS_U

private lemma picardPerturbedResidual_eq_zero_iff {U : Set E} {T ε₀ : ℝ}
    {F₀ F₁ : ℝ × E → E} {F₂ : ℝ × E × ℝ → E} {x₀ : ℝ → E}
    (hU : IsOpen U) (hT : 0 ≤ T) (hε₀ : 0 < ε₀)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀))
    (hx₀ : ContinuousOn x₀ (Icc 0 T))
    {p : E × ℝ} {u : C(Icc (0 : ℝ) 1, E)}
    (hε : p.2 ∈ Ioo (-ε₀) ε₀) (hu : ∀ s : Icc (0 : ℝ) 1, x₀ ((s : ℝ) * T) + u s ∈ U) :
    picardPerturbedResidual F₀ F₁ F₂ T x₀ (p, u) = 0 ↔
      ∀ s : Icc (0 : ℝ) 1, x₀ ((s : ℝ) * T) + u s = p.1 + ∫ r in (0 : ℝ)..s,
        T • symmetrizedPerturbedField F₀ F₁ F₂
          ((projIcc 0 1 zero_le_one r : ℝ) * T,
            x₀ ((projIcc 0 1 zero_le_one r : ℝ) * T) + u (projIcc 0 1 zero_le_one r), p.2) := by
  have hx₀_cm : Continuous fun s : Icc (0 : ℝ) 1 ↦ x₀ ((s : ℝ) * T) :=
    hx₀.comp_continuous (continuous_subtypeVal.mul continuous_const)
      fun s ↦ ⟨mul_nonneg s.property.1 hT, mul_le_of_le_one_left hT s.property.2⟩
  have hinner_cont : Continuous fun s : Icc (0 : ℝ) 1 ↦
      T • symmetrizedPerturbedField F₀ F₁ F₂ ((s : ℝ) * T, x₀ ((s : ℝ) * T) + u s, p.2) :=
    continuous_const.smul
      ((contDiffOn_two_symmetrizedPerturbedField hU hε₀ hF₀ hF₁ hF₂).continuousOn.comp_continuous
        ((continuous_subtypeVal.mul continuous_const).prodMk
          ((hx₀_cm.add u.continuous).prodMk continuous_const)) fun s ↦ ⟨trivial, hu s, hε⟩)
  rw [picardPerturbedResidual, ContinuousMap.mkD_of_continuous hx₀_cm,
    ContinuousMap.mkD_of_continuous hinner_cont]
  simp only [ContinuousMap.ext_iff, sub_apply, add_apply,
    ContinuousMap.coe_mk, ContinuousMap.const_apply, ContinuousMap.unitIntervalIntegral_apply,
    sub_eq_zero]
  exact ⟨fun h s ↦ by rw [← h s]; abel, fun h s ↦ by rw [h s]; abel⟩

/-- $C^2$ regularity of `PaperLib.Dynamics.picardPerturbedResidual` on the open domain of
parameter-path pairs remaining inside $U \times (-\varepsilon_0, \varepsilon_0)$. -/
theorem contDiffOn_two_picardPerturbedResidual {U : Set E} {T ε₀ : ℝ}
    {F₀ F₁ : ℝ × E → E} {F₂ : ℝ × E × ℝ → E} {x₀ : ℝ → E}
    (hU : IsOpen U) (hT : 0 ≤ T) (hε₀ : 0 < ε₀)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀))
    (hx₀ : ContinuousOn x₀ (Icc 0 T)) :
    ContDiffOn ℝ 2 (picardPerturbedResidual F₀ F₁ F₂ T x₀)
      {p : (E × ℝ) × C(Icc (0 : ℝ) 1, E) |
        p.1.2 ∈ Ioo (-ε₀) ε₀ ∧ ∀ s : Icc (0 : ℝ) 1, x₀ ((s : ℝ) * T) + p.2 s ∈ U} := by
  let c₀ : C(Icc (0 : ℝ) 1, ℝ × E × ℝ) :=
    ⟨fun s ↦ ((s : ℝ) * T, x₀ ((s : ℝ) * T), 0),
      (continuous_subtypeVal.mul continuous_const).prodMk
        ((hx₀.comp_continuous (continuous_subtypeVal.mul continuous_const)
          fun s ↦ ⟨mul_nonneg s.property.1 hT,
            mul_le_of_le_one_left hT s.property.2⟩).prodMk continuous_const)⟩
  let Ω : Set (ℝ × E × ℝ) := univ ×ˢ U ×ˢ Ioo (-ε₀) ε₀
  have hΩ : IsOpen Ω := isOpen_univ.prod (hU.prod isOpen_Ioo)
  have hTF : ContDiffOn ℝ 2 (fun w ↦ T • symmetrizedPerturbedField F₀ F₁ F₂ w) Ω :=
    contDiffOn_const.smul (contDiffOn_two_symmetrizedPerturbedField hU hε₀ hF₀ hF₁ hF₂)
  intro p hp
  have hp_Ω : ∀ s : Icc (0 : ℝ) 1, (c₀ + picardLinearInput p) s ∈ Ω := fun s ↦ by
    simp only [add_apply, c₀, ContinuousMap.coe_mk, picardLinearInput_apply,
      Prod.mk_add_mk, add_zero, zero_add]
    exact ⟨trivial, hp.2 s, hp.1⟩
  have hsuper : ContDiffAt ℝ 2
      (fun q : (E × ℝ) × C(Icc (0 : ℝ) 1, E) ↦
        ContinuousMap.mkD (fun s ↦ T • symmetrizedPerturbedField F₀ F₁ F₂
          ((c₀ + picardLinearInput q) s)) 0) p :=
    (ContinuousMap.contDiffAt_mkD_comp 2 hΩ hTF hp_Ω 0).comp p
      (contDiff_const.add picardLinearInput.contDiff).contDiffAt
  have hconst_z : ContDiffAt ℝ 2
      (fun q : (E × ℝ) × C(Icc (0 : ℝ) 1, E) ↦ ContinuousMap.const (Icc (0 : ℝ) 1) q.1.1) p :=
    ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).comp
      ((ContinuousLinearMap.fst ℝ E ℝ).comp
        (ContinuousLinearMap.fst ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E)))).contDiff.contDiffAt
  let x₀_cm : C(Icc (0 : ℝ) 1, E) :=
    ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ x₀ ((s : ℝ) * T)) 0
  have htotal := (((contDiffAt_const (c := x₀_cm)).add contDiffAt_snd).sub hconst_z).sub
    ((ContinuousMap.unitIntervalIntegral (E := E)).contDiff.contDiffAt.comp p hsuper)
  refine htotal.contDiffWithinAt.congr (fun q _ ↦ ?_) ?_
  · ext s; simp [picardPerturbedResidual, x₀_cm, c₀, picardLinearInput_apply]
  · ext s; simp [picardPerturbedResidual, x₀_cm, c₀, picardLinearInput_apply]

/-- Continuity of the rescaled spatial Jacobian $s \mapsto T \cdot D_x F_0(s T, x_0(s T) + u(s))$
on $[0, 1]$ when $x_0(s T) + u(s) \in U$. -/
lemma continuous_rescaled_spatial_fderiv {U : Set E} {T : ℝ}
    {F₀ : ℝ × E → E} {x₀ : ℝ → E} (hU : IsOpen U) (hT : 0 ≤ T)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U)) (hx₀ : ContinuousOn x₀ (Icc 0 T))
    (u : C(Icc (0 : ℝ) 1, E))
    (hu : ∀ s : Icc (0 : ℝ) 1, x₀ ((s : ℝ) * T) + u s ∈ U) :
    Continuous fun s : Icc (0 : ℝ) 1 ↦
      T • fderiv ℝ (fun x ↦ F₀ ((s : ℝ) * T, x)) (x₀ ((s : ℝ) * T) + u s) := by
  have hy_cont : Continuous fun s : Icc (0 : ℝ) 1 ↦ x₀ ((s : ℝ) * T) + u s :=
    (hx₀.comp_continuous (continuous_subtypeVal.mul continuous_const)
      fun s ↦ ⟨mul_nonneg s.property.1 hT,
        mul_le_of_le_one_left hT s.property.2⟩).add u.continuous
  have hDF₀ : ContinuousOn (fderiv ℝ F₀) (univ ×ˢ U) :=
    (hF₀.fderiv_of_isOpen (isOpen_univ.prod hU) (m := 0) (by simp)).continuousOn
  have hpt : ∀ s : Icc (0 : ℝ) 1,
      fderiv ℝ (fun x ↦ F₀ ((s : ℝ) * T, x)) (x₀ ((s : ℝ) * T) + u s) =
        (fderiv ℝ F₀ ((s : ℝ) * T, x₀ ((s : ℝ) * T) + u s)).comp
          (ContinuousLinearMap.inr ℝ ℝ E) := fun s ↦ by
    have hd : DifferentiableAt ℝ F₀ ((s : ℝ) * T, x₀ ((s : ℝ) * T) + u s) :=
      (hF₀.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hu s⟩)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp (x₀ ((s : ℝ) * T) + u s)
      ((hasFDerivAt_const ((s : ℝ) * T) _).prodMk (hasFDerivAt_id _))).fderiv
  simp_rw [hpt]
  exact Continuous.const_smul
    (((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp
        (hDF₀.comp_continuous
          ((continuous_subtypeVal.mul continuous_const).prodMk hy_cont)
          fun s ↦ ⟨trivial, hu s⟩)) T

/-- Continuity of the rescaled perturbation field $s \mapsto T \cdot F_1(s T, x_0(s T) + u(s))$ on
$[0, 1]$ when $x_0(s T) + u(s) \in U$. -/
lemma continuous_rescaled_F₁ {U : Set E} {T : ℝ}
    {F₁ : ℝ × E → E} {x₀ : ℝ → E} (hT : 0 ≤ T)
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U)) (hx₀ : ContinuousOn x₀ (Icc 0 T))
    (u : C(Icc (0 : ℝ) 1, E))
    (hu : ∀ s : Icc (0 : ℝ) 1, x₀ ((s : ℝ) * T) + u s ∈ U) :
    Continuous fun s : Icc (0 : ℝ) 1 ↦ T • F₁ ((s : ℝ) * T, x₀ ((s : ℝ) * T) + u s) := by
  have hy_cont : Continuous fun s : Icc (0 : ℝ) 1 ↦ x₀ ((s : ℝ) * T) + u s :=
    (hx₀.comp_continuous (continuous_subtypeVal.mul continuous_const)
      fun s ↦ ⟨mul_nonneg s.property.1 hT,
        mul_le_of_le_one_left hT s.property.2⟩).add u.continuous
  exact Continuous.const_smul (hF₁.continuousOn.comp_continuous
    ((continuous_subtypeVal.mul continuous_const).prodMk hy_cont)
    fun s ↦ ⟨trivial, hu s⟩) T

/-- Full Fréchet derivative of `PaperLib.Dynamics.picardPerturbedResidual` at $((z, 0), u)$
whenever $s \mapsto x_0(s T) + u(s)$ stays in $U$: the path derivative is
`PaperLib.Dynamics.volterraOperator` along $s \mapsto T \cdot D_x F_0(s T, x_0(s T) + u(s))$, the
$z$-derivative is $-\mathrm{const}$, and the $\varepsilon$-derivative is
$-\int_0^\cdot T \cdot F_1(r T, x_0(r T) + u(r))\,dr$. -/
theorem hasFDerivAt_picardPerturbedResidual_zero_right {U : Set E} {T ε₀ : ℝ}
    {F₀ F₁ : ℝ × E → E} {F₂ : ℝ × E × ℝ → E} {x₀ : ℝ → E}
    (hU : IsOpen U) (hT : 0 ≤ T) (hε₀ : 0 < ε₀)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀))
    (hx₀ : ContinuousOn x₀ (Icc 0 T))
    (z : E) {u : C(Icc (0 : ℝ) 1, E)}
    (hu : ∀ s : Icc (0 : ℝ) 1, x₀ ((s : ℝ) * T) + u s ∈ U) :
    HasFDerivAt (picardPerturbedResidual F₀ F₁ F₂ T x₀)
      ((volterraOperator ⟨fun s ↦ T • fderiv ℝ (fun x ↦ F₀ ((s : ℝ) * T, x))
          (x₀ ((s : ℝ) * T) + u s),
          continuous_rescaled_spatial_fderiv hU hT hF₀ hx₀ u hu⟩).comp
          (ContinuousLinearMap.snd ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E)) -
        (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).comp
          ((ContinuousLinearMap.fst ℝ E ℝ).comp
            (ContinuousLinearMap.fst ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E))) -
        (((ContinuousLinearMap.snd ℝ E ℝ).comp
          (ContinuousLinearMap.fst ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E))).smulRight
            (ContinuousMap.unitIntervalIntegral ⟨fun s ↦ T • F₁ ((s : ℝ) * T,
              x₀ ((s : ℝ) * T) + u s),
              continuous_rescaled_F₁ hT hF₁ hx₀ u hu⟩)))
      ((z, 0), u) := by
  let A_u : C(Icc (0 : ℝ) 1, E →L[ℝ] E) :=
    ⟨fun s ↦ T • fderiv ℝ (fun x ↦ F₀ ((s : ℝ) * T, x)) (x₀ ((s : ℝ) * T) + u s),
      continuous_rescaled_spatial_fderiv hU hT hF₀ hx₀ u hu⟩
  let f₁_u : C(Icc (0 : ℝ) 1, E) :=
    ⟨fun s ↦ T • F₁ ((s : ℝ) * T, x₀ ((s : ℝ) * T) + u s),
      continuous_rescaled_F₁ hT hF₁ hx₀ u hu⟩
  let c₀ : C(Icc (0 : ℝ) 1, ℝ × E × ℝ) :=
    ⟨fun s ↦ ((s : ℝ) * T, x₀ ((s : ℝ) * T), 0),
      (continuous_subtypeVal.mul continuous_const).prodMk
        ((hx₀.comp_continuous (continuous_subtypeVal.mul continuous_const)
          fun s ↦ ⟨mul_nonneg s.property.1 hT,
            mul_le_of_le_one_left hT s.property.2⟩).prodMk continuous_const)⟩
  let p₀ : (E × ℝ) × C(Icc (0 : ℝ) 1, E) := ((z, 0), u)
  let g₀ : C(Icc (0 : ℝ) 1, ℝ × E × ℝ) := c₀ + picardLinearInput p₀
  let Ω : Set (ℝ × E × ℝ) := univ ×ˢ U ×ˢ Ioo (-ε₀) ε₀
  have hΩ : IsOpen Ω := isOpen_univ.prod (hU.prod isOpen_Ioo)
  have hTF₁ : ContDiffOn ℝ 1 (fun w ↦ T • symmetrizedPerturbedField F₀ F₁ F₂ w) Ω :=
    contDiffOn_const.smul
      ((contDiffOn_two_symmetrizedPerturbedField hU hε₀ hF₀ hF₁ hF₂).of_le (by norm_num))
  have hg₀_Ω : ∀ s : Icc (0 : ℝ) 1, g₀ s ∈ Ω := fun s ↦ by
    simp only [g₀, add_apply, c₀, ContinuousMap.coe_mk, picardLinearInput_apply,
      p₀, Prod.mk_add_mk, add_zero]
    exact ⟨trivial, hu s, neg_lt_zero.2 hε₀, hε₀⟩
  let Θ : C(Icc (0 : ℝ) 1, ℝ × E × ℝ) → C(Icc (0 : ℝ) 1, E) :=
    fun h ↦ ContinuousMap.mkD (fun s ↦ T • symmetrizedPerturbedField F₀ F₁ F₂ (h s)) 0
  have hΘ_ev : ∀ᶠ h in 𝓝 g₀, ∀ s, Θ h s = T • symmetrizedPerturbedField F₀ F₁ F₂ (h s) := by
    filter_upwards [ContinuousMap.eventually_mapsTo isCompact_univ hΩ
      fun s _ ↦ hg₀_Ω s] with h hh s
    exact ContinuousMap.mkD_apply_of_continuous
      (hTF₁.continuousOn.comp_continuous h.continuous fun r ↦ hh (mem_univ r))
  have hΘ_deriv := ContinuousMap.hasFDerivAt_of_eventually_apply_eq hΩ hTF₁ hg₀_Ω hΘ_ev
  have hin_deriv : HasFDerivAt (fun q ↦ c₀ + picardLinearInput q) picardLinearInput p₀ :=
    picardLinearInput.hasFDerivAt.const_add c₀
  let D_Θ : C(Icc (0 : ℝ) 1, (ℝ × E × ℝ) →L[ℝ] E) :=
    ⟨fun t ↦ fderiv ℝ (fun w ↦ T • symmetrizedPerturbedField F₀ F₁ F₂ w) (g₀ t),
      (hTF₁.fderiv_of_isOpen hΩ (m := 0) (by simp)).continuousOn.comp_continuous g₀.continuous
        hg₀_Ω⟩
  have hΘ_deriv' : HasFDerivAt Θ (ContinuousMap.applyContinuousLinearMap D_Θ)
      (c₀ + picardLinearInput p₀) := hΘ_deriv
  have h1 : HasFDerivAt (Θ ∘ fun q ↦ c₀ + picardLinearInput q)
      ((ContinuousMap.applyContinuousLinearMap D_Θ).comp picardLinearInput) p₀ :=
    HasFDerivAt.comp p₀ hΘ_deriv' hin_deriv
  have hcomp_deriv : HasFDerivAt (ContinuousMap.unitIntervalIntegral ∘ (Θ ∘ fun q ↦
        c₀ + picardLinearInput q))
      (ContinuousMap.unitIntervalIntegral.comp
        ((ContinuousMap.applyContinuousLinearMap D_Θ).comp picardLinearInput)) p₀ :=
    (ContinuousMap.unitIntervalIntegral (E := E)).hasFDerivAt.comp p₀ h1
  have hconst_z : HasFDerivAt
      (fun q : (E × ℝ) × C(Icc (0 : ℝ) 1, E) ↦ ContinuousMap.const (Icc (0 : ℝ) 1) q.1.1)
      ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).comp
        ((ContinuousLinearMap.fst ℝ E ℝ).comp
          (ContinuousLinearMap.fst ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E)))) p₀ :=
    ((ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1)).comp
      ((ContinuousLinearMap.fst ℝ E ℝ).comp
        (ContinuousLinearMap.fst ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E)))).hasFDerivAt
  let x₀_cm : C(Icc (0 : ℝ) 1, E) :=
    ContinuousMap.mkD (fun s : Icc (0 : ℝ) 1 ↦ x₀ ((s : ℝ) * T)) 0
  have hfull := (((hasFDerivAt_const x₀_cm p₀).add
    (ContinuousLinearMap.snd ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E)).hasFDerivAt).sub hconst_z).sub
      hcomp_deriv
  have hfun_eq :
      (fun q : (E × ℝ) × C(Icc (0 : ℝ) 1, E) ↦
        ((fun _ : (E × ℝ) × C(Icc (0 : ℝ) 1, E) ↦ x₀_cm) q + q.2 -
          ContinuousMap.const (Icc (0 : ℝ) 1) q.1.1) -
          (ContinuousMap.unitIntervalIntegral ∘ (Θ ∘ fun r ↦ c₀ + picardLinearInput r)) q) =
      picardPerturbedResidual F₀ F₁ F₂ T x₀ := by
    ext q s; simp [picardPerturbedResidual, x₀_cm, Θ, c₀, picardLinearInput_apply]
  change HasFDerivAt
      (fun q : (E × ℝ) × C(Icc (0 : ℝ) 1, E) ↦
        ((fun _ : (E × ℝ) × C(Icc (0 : ℝ) 1, E) ↦ x₀_cm) q + q.2 -
          ContinuousMap.const (Icc (0 : ℝ) 1) q.1.1) -
          (ContinuousMap.unitIntervalIntegral ∘ (Θ ∘ fun r ↦ c₀ + picardLinearInput r)) q)
      _ p₀ at hfull
  rw [hfun_eq] at hfull
  refine hfull.congr_fderiv ?_
  have hpt_eval : ∀ (s : Icc (0 : ℝ) 1) (v : E) (r : ℝ),
      fderiv ℝ (fun w ↦ T • symmetrizedPerturbedField F₀ F₁ F₂ w) (g₀ s) (0, v, r) =
        A_u s v + r • f₁_u s := by
    intro s v r
    have hg₀_s : g₀ s = ((s : ℝ) * T, x₀ ((s : ℝ) * T) + u s, 0) := by
      simp [g₀, c₀, picardLinearInput_apply, p₀]
    rw [hg₀_s]
    have hTF_diff : DifferentiableAt ℝ (fun w ↦ T • symmetrizedPerturbedField F₀ F₁ F₂ w)
        ((s : ℝ) * T, x₀ ((s : ℝ) * T) + u s, 0) :=
      (hTF₁.contDiffAt (hΩ.mem_nhds ⟨trivial, hu s, neg_lt_zero.2 hε₀, hε₀⟩)).differentiableAt
        one_ne_zero
    have hlhs : HasFDerivAt
        (fun q : E × ℝ ↦ T • symmetrizedPerturbedField F₀ F₁ F₂ ((s : ℝ) * T, q))
        ((fderiv ℝ (fun w ↦ T • symmetrizedPerturbedField F₀ F₁ F₂ w)
          ((s : ℝ) * T, x₀ ((s : ℝ) * T) + u s, 0)).comp
            (ContinuousLinearMap.inr ℝ ℝ (E × ℝ))) (x₀ ((s : ℝ) * T) + u s, 0) :=
      hTF_diff.hasFDerivAt.comp (x₀ ((s : ℝ) * T) + u s, 0)
        ((hasFDerivAt_const ((s : ℝ) * T) (x₀ ((s : ℝ) * T) + u s, (0 : ℝ))).prodMk
          (hasFDerivAt_id (x₀ ((s : ℝ) * T) + u s, (0 : ℝ))))
    have hrhs := (hasFDerivAt_symmetrizedPerturbedField_zero_right hU hε₀ hF₀ hF₁ hF₂
      ((s : ℝ) * T) (hu s)).const_smul T
    simpa [A_u, f₁_u, smul_add, smul_comm r T] using DFunLike.congr_fun (hlhs.unique hrhs) (v, r)
  refine ContinuousLinearMap.ext fun ⟨⟨dz, dε⟩, du⟩ ↦ ContinuousMap.ext fun s ↦ ?_
  have hL : (0 + ContinuousLinearMap.snd ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E) -
      ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1) ∘L ContinuousLinearMap.fst ℝ E ℝ ∘L
        ContinuousLinearMap.fst ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E) -
      ContinuousMap.unitIntervalIntegral ∘L
        (ContinuousMap.applyContinuousLinearMap D_Θ ∘L picardLinearInput)) ((dz, dε), du) s =
      du s - dz - ∫ r in (0 : ℝ)..(s : ℝ),
        D_Θ (projIcc 0 1 zero_le_one r) (0, du (projIcc 0 1 zero_le_one r), dε) := by
    simp only [sub_apply, zero_add, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.const_apply_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst',
      ContinuousMap.unitIntervalIntegral_apply, ContinuousMap.applyContinuousLinearMap_apply,
      picardLinearInput_apply]
  have hR : (volterraOperator A_u ∘L ContinuousLinearMap.snd ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E) -
      ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1) ∘L ContinuousLinearMap.fst ℝ E ℝ ∘L
        ContinuousLinearMap.fst ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E) -
      (ContinuousLinearMap.snd ℝ E ℝ ∘L
        ContinuousLinearMap.fst ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E)).smulRight
          (ContinuousMap.unitIntervalIntegral f₁_u)) ((dz, dε), du) s =
      du s - dz - ((∫ r in (0 : ℝ)..(s : ℝ),
        A_u (projIcc 0 1 zero_le_one r) (du (projIcc 0 1 zero_le_one r))) +
        dε • ∫ r in (0 : ℝ)..(s : ℝ), f₁_u (projIcc 0 1 zero_le_one r)) := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.const_apply_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.smulRight_apply, volterraOperator_apply,
      smul_apply, ContinuousMap.unitIntervalIntegral_apply]
    abel
  have hint_split : (∫ r in (0 : ℝ)..(s : ℝ),
      D_Θ (projIcc 0 1 zero_le_one r) (0, du (projIcc 0 1 zero_le_one r), dε)) =
      (∫ r in (0 : ℝ)..(s : ℝ),
        A_u (projIcc 0 1 zero_le_one r) (du (projIcc 0 1 zero_le_one r))) +
        dε • ∫ r in (0 : ℝ)..(s : ℝ), f₁_u (projIcc 0 1 zero_le_one r) := by
    change (∫ r in (0 : ℝ)..(s : ℝ),
      fderiv ℝ (fun w ↦ T • symmetrizedPerturbedField F₀ F₁ F₂ w)
        (g₀ (projIcc 0 1 zero_le_one r)) (0, du (projIcc 0 1 zero_le_one r), dε)) = _
    simp_rw [hpt_eval]
    have hA_int : IntervalIntegrable (fun r : ℝ ↦
        A_u (projIcc 0 1 zero_le_one r) (du (projIcc 0 1 zero_le_one r))) volume 0 (s : ℝ) :=
      (A_u.continuous.comp continuous_projIcc).clm_apply
        (du.continuous.comp continuous_projIcc) |>.intervalIntegrable _ _
    have hf_int : IntervalIntegrable (fun r : ℝ ↦
        dε • f₁_u (projIcc 0 1 zero_le_one r)) volume 0 (s : ℝ) :=
      (continuous_const.smul (f₁_u.continuous.comp continuous_projIcc)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hA_int hf_int, intervalIntegral.integral_smul]
  rw [hL, hR, hint_split]

end ResidualNormed

section FlowAndPoincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Vanishing of `PaperLib.Dynamics.picardPerturbedResidual` at the unperturbed base point
$((x_0(0), 0), 0)$. -/
theorem picardPerturbedResidual_base {U : Set E} {T ε₀ : ℝ}
    {F₀ F₁ : ℝ × E → E} {F₂ : ℝ × E × ℝ → E} {x₀ : ℝ → E}
    (hU : IsOpen U) (hT : 0 ≤ T) (hε₀ : 0 < ε₀)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀))
    (hx₀_mem : ∀ t ∈ Icc 0 T, x₀ t ∈ U)
    (hx₀_deriv : ∀ t ∈ Icc 0 T, HasDerivAt x₀ (F₀ (t, x₀ t)) t) :
    picardPerturbedResidual F₀ F₁ F₂ T x₀ ((x₀ 0, 0), 0) = 0 := by
  have hx₀_cont : ContinuousOn x₀ (Icc 0 T) := HasDerivAt.continuousOn hx₀_deriv
  apply (picardPerturbedResidual_eq_zero_iff hU hT hε₀ hF₀ hF₁ hF₂ hx₀_cont
    ⟨neg_lt_zero.2 hε₀, hε₀⟩
    (fun s ↦ by
      simpa using hx₀_mem ((s : ℝ) * T)
        ⟨mul_nonneg s.property.1 hT, mul_le_of_le_one_left hT s.property.2⟩)).2
  intro s
  have hscaled_deriv : ∀ r ∈ uIcc (0 : ℝ) (s : ℝ),
      HasDerivAt (fun τ ↦ x₀ (τ * T)) (T • F₀ (r * T, x₀ (r * T))) r := fun r hr ↦ by
    rw [uIcc_of_le s.property.1] at hr
    have hd := (hx₀_deriv (r * T) ⟨mul_nonneg hr.1 hT,
      mul_le_of_le_one_left hT (hr.2.trans s.property.2)⟩).scomp r ((hasDerivAt_id r).mul_const T)
    change HasDerivAt (x₀ ∘ fun τ ↦ τ * T) _ r at hd
    simpa [Function.comp_def, one_mul] using hd
  have hint_eq : (∫ r in (0 : ℝ)..(s : ℝ),
      T • symmetrizedPerturbedField F₀ F₁ F₂
        ((projIcc 0 1 zero_le_one r : ℝ) * T,
          x₀ ((projIcc 0 1 zero_le_one r : ℝ) * T) + (0 : C(Icc (0 : ℝ) 1, E))
            (projIcc 0 1 zero_le_one r), 0)) =
      ∫ r in (0 : ℝ)..(s : ℝ), T • F₀ (r * T, x₀ (r * T)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le s.property.1] at hr
    simp [projIcc_of_mem zero_le_one ⟨hr.1, hr.2.trans s.property.2⟩]
  have hcont_rhs : ContinuousOn (fun r : ℝ ↦ T • F₀ (r * T, x₀ (r * T))) (uIcc 0 (s : ℝ)) := by
    rw [uIcc_of_le s.property.1]
    exact continuousOn_const.smul (hF₀.continuousOn.comp
      ((continuous_id.mul continuous_const).continuousOn.prodMk
        (hx₀_cont.comp (continuous_id.mul continuous_const).continuousOn
          fun r hr ↦ ⟨mul_nonneg hr.1 hT, mul_le_of_le_one_left hT (hr.2.trans s.property.2)⟩))
      fun r hr ↦ ⟨trivial, hx₀_mem (r * T)
        ⟨mul_nonneg hr.1 hT, mul_le_of_le_one_left hT (hr.2.trans s.property.2)⟩⟩)
  rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hscaled_deriv
    hcont_rhs.intervalIntegrable]
  simp

/-- Implicit unit-rescaled perturbation path family
$\gamma : E \times \mathbb{R} \to C([0, 1], E)$ solving
`picardPerturbedResidual F₀ F₁ F₂ T x₀ (p, γ p) = 0` near $(x_0(0), 0)$, obtained via the $C^2$
Banach-space Implicit Function Theorem and totalized by $0$ when the regularity/invertibility
condition at $((x_0(0), 0), 0)$ does not hold. -/
def parametricPerturbedPath (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (T : ℝ) (x₀ : ℝ → E) (p : E × ℝ) : C(Icc (0 : ℝ) 1, E) := by
  classical
  exact if h : ContDiffAt ℝ (2 : ℕ∞ω) (picardPerturbedResidual F₀ F₁ F₂ T x₀) ((x₀ 0, 0), 0) ∧
      (fderiv ℝ (picardPerturbedResidual F₀ F₁ F₂ T x₀) ((x₀ 0, 0), 0) ∘L
        ContinuousLinearMap.inr ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E)).IsInvertible then
    ContDiffAt.implicitFunction h.1 (by simp) h.2 p
  else 0

/-- Definitional unfolding of `PaperLib.Dynamics.parametricPerturbedPath`. -/
theorem parametricPerturbedPath_def (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (T : ℝ) (x₀ : ℝ → E) (p : E × ℝ) :
    parametricPerturbedPath F₀ F₁ F₂ T x₀ p = by
      classical
      exact if h : ContDiffAt ℝ (2 : ℕ∞ω) (picardPerturbedResidual F₀ F₁ F₂ T x₀)
            ((x₀ 0, 0), 0) ∧
          (fderiv ℝ (picardPerturbedResidual F₀ F₁ F₂ T x₀) ((x₀ 0, 0), 0) ∘L
            ContinuousLinearMap.inr ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E)).IsInvertible then
        ContDiffAt.implicitFunction h.1 (by simp) h.2 p
      else 0 := by rfl

/-- Local parametric perturbed trajectory
$x(t; z, \varepsilon) = x_0(t) + \gamma(z, \varepsilon)(\pi_{[0,1]}(t / T))$ on $[0, T]$. -/
def parametricPerturbedCurve (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (T : ℝ) (x₀ : ℝ → E) (p : E × ℝ) (t : ℝ) : E :=
  x₀ t + parametricPerturbedPath F₀ F₁ F₂ T x₀ p (projIcc 0 1 zero_le_one (t / T))

/-- Definitional unfolding of `PaperLib.Dynamics.parametricPerturbedCurve`. -/
theorem parametricPerturbedCurve_def (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (T : ℝ) (x₀ : ℝ → E) (p : E × ℝ) (t : ℝ) :
    parametricPerturbedCurve F₀ F₁ F₂ T x₀ p t =
      x₀ t + parametricPerturbedPath F₀ F₁ F₂ T x₀ p (projIcc 0 1 zero_le_one (t / T)) := by rfl

@[simp, grind =]
theorem parametricPerturbedCurve_apply (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (T : ℝ) (x₀ : ℝ → E) (p : E × ℝ) (t : ℝ) :
    parametricPerturbedCurve F₀ F₁ F₂ T x₀ p t =
      x₀ t + parametricPerturbedPath F₀ F₁ F₂ T x₀ p (projIcc 0 1 zero_le_one (t / T)) := by rfl

/-- Stroboscopic time-$T$ Poincaré return/endpoint map
$P(z, \varepsilon) = x_0(T) + \gamma(z, \varepsilon)(1)$. -/
def poincareEndpoint (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (T : ℝ) (x₀ : ℝ → E) (p : E × ℝ) : E :=
  x₀ T + parametricPerturbedPath F₀ F₁ F₂ T x₀ p ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- Definitional unfolding of `PaperLib.Dynamics.poincareEndpoint`. -/
theorem poincareEndpoint_def (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (T : ℝ) (x₀ : ℝ → E) (p : E × ℝ) :
    poincareEndpoint F₀ F₁ F₂ T x₀ p =
      x₀ T + parametricPerturbedPath F₀ F₁ F₂ T x₀ p ⟨1, right_mem_Icc.2 zero_le_one⟩ := by rfl

@[simp, grind =]
theorem poincareEndpoint_apply (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E)
    (T : ℝ) (x₀ : ℝ → E) (p : E × ℝ) :
    poincareEndpoint F₀ F₁ F₂ T x₀ p =
      x₀ T + parametricPerturbedPath F₀ F₁ F₂ T x₀ p ⟨1, right_mem_Icc.2 zero_le_one⟩ := by rfl

/-- For any positive period $T > 0$, `PaperLib.Dynamics.parametricPerturbedCurve` at $t = T$ equals
`PaperLib.Dynamics.poincareEndpoint`. -/
theorem parametricPerturbedCurve_period_eq_poincareEndpoint
    (F₀ F₁ : ℝ × E → E) (F₂ : ℝ × E × ℝ → E) {T : ℝ} (hT : 0 < T)
    (x₀ : ℝ → E) (p : E × ℝ) :
    parametricPerturbedCurve F₀ F₁ F₂ T x₀ p T = poincareEndpoint F₀ F₁ F₂ T x₀ p := by
  simp [parametricPerturbedCurve, poincareEndpoint, div_self hT.ne']

private lemma trajectory_properties_of_picard_zero {U : Set E} {T ε₀ : ℝ}
    {F₀ F₁ : ℝ × E → E} {F₂ : ℝ × E × ℝ → E} {x₀ : ℝ → E}
    (hU : IsOpen U) (hT : 0 < T) (hε₀ : 0 < ε₀)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀))
    (hx₀_cont : ContinuousOn x₀ (Icc 0 T))
    {p : E × ℝ} (hε : p.2 ∈ Ioo (-ε₀) ε₀)
    (hu_mem : ∀ s : Icc (0 : ℝ) 1,
      x₀ ((s : ℝ) * T) + parametricPerturbedPath F₀ F₁ F₂ T x₀ p s ∈ U)
    (hpic : picardPerturbedResidual F₀ F₁ F₂ T x₀
      (p, parametricPerturbedPath F₀ F₁ F₂ T x₀ p) = 0) :
    let x := parametricPerturbedCurve F₀ F₁ F₂ T x₀ p
    x 0 = p.1 ∧
      x T = poincareEndpoint F₀ F₁ F₂ T x₀ p ∧
      (∀ t ∈ Icc 0 T, x t ∈ U) ∧
      ContinuousOn x (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt x (symmetrizedPerturbedField F₀ F₁ F₂ (t, x t, p.2)) t) ∧
      ∀ t ∈ Ico 0 T,
        HasDerivWithinAt x (symmetrizedPerturbedField F₀ F₁ F₂ (t, x t, p.2)) (Ici t) t := by
  intro x
  let u := parametricPerturbedPath F₀ F₁ F₂ T x₀ p
  have hpic_eq := (picardPerturbedResidual_eq_zero_iff hU hT.le hε₀ hF₀ hF₁ hF₂ hx₀_cont hε
    hu_mem).1 hpic
  have hx0 : x 0 = p.1 := by
    have h0 := hpic_eq ⟨0, left_mem_Icc.2 zero_le_one⟩
    simpa [x, u, projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)] using h0
  have hxT : x T = poincareEndpoint F₀ F₁ F₂ T x₀ p :=
    parametricPerturbedCurve_period_eq_poincareEndpoint F₀ F₁ F₂ hT x₀ p
  have hx_mem : ∀ t ∈ Icc 0 T, x t ∈ U := by
    intro t ht
    have htT : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
    have hxt : x t = x₀ ((⟨t / T, htT⟩ : Icc (0 : ℝ) 1) * T) + u ⟨t / T, htT⟩ := by
      simp [x, u, projIcc_of_mem zero_le_one htT, div_mul_cancel₀ t hT.ne']
    rw [hxt]
    exact hu_mem ⟨t / T, htT⟩
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    hx₀_cont.add (u.continuous.comp
      (continuous_projIcc.comp (continuous_id.div_const T))).continuousOn
  let g_ext : ℝ → E := fun r ↦ T • symmetrizedPerturbedField F₀ F₁ F₂
    ((projIcc 0 1 zero_le_one r : ℝ) * T,
      x₀ ((projIcc 0 1 zero_le_one r : ℝ) * T) + u (projIcc 0 1 zero_le_one r), p.2)
  have hg_cont : Continuous g_ext := by
    have hx₀_cm : Continuous fun s : Icc (0 : ℝ) 1 ↦ x₀ ((s : ℝ) * T) :=
      hx₀_cont.comp_continuous (continuous_subtypeVal.mul continuous_const)
        fun s ↦ ⟨mul_nonneg s.property.1 hT.le, mul_le_of_le_one_left hT.le s.property.2⟩
    exact continuous_const.smul
      ((contDiffOn_two_symmetrizedPerturbedField hU hε₀ hF₀ hF₁ hF₂).continuousOn.comp_continuous
        (((continuous_subtypeVal.comp continuous_projIcc).mul continuous_const).prodMk
          (((hx₀_cm.comp continuous_projIcc).add (u.continuous.comp continuous_projIcc)).prodMk
            continuous_const)) fun r ↦ ⟨trivial, hu_mem (projIcc 0 1 zero_le_one r), hε⟩)
  let X : ℝ → E := fun t ↦ p.1 + ∫ r in (0 : ℝ)..(t / T), g_ext r
  have heq_xX : EqOn x X (Icc 0 T) := by
    intro t ht
    have htT : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
    have hp_t := hpic_eq ⟨t / T, htT⟩
    simpa [x, X, g_ext, u, projIcc_of_mem zero_le_one htT, div_mul_cancel₀ t hT.ne'] using hp_t
  have hX_deriv : ∀ t ∈ Icc 0 T,
      HasDerivAt X (symmetrizedPerturbedField F₀ F₁ F₂ (t, x t, p.2)) t := by
    intro t ht
    have htT : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
    have hd_raw := ((hg_cont.integral_hasStrictDerivAt 0 (t / T)).hasDerivAt.scomp t
      ((hasDerivAt_id t).div_const T)).const_add p.1
    refine hd_raw.congr_deriv ?_
    have hgt : g_ext (t / T) = T • symmetrizedPerturbedField F₀ F₁ F₂ (t, x t, p.2) := by
      simp [g_ext, x, u, projIcc_of_mem zero_le_one htT, div_mul_cancel₀ t hT.ne']
    rw [one_div, hgt, inv_smul_smul₀ hT.ne']
  exact ⟨hx0, hxT, hx_mem, hx_cont,
    fun t ht ↦ (hX_deriv t ⟨ht.1.le, ht.2.le⟩).congr_of_eventuallyEq
      (heq_xX.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2)),
    fun t ht ↦ (hX_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt.congr_of_eventuallyEq
      ((heq_xX.mono (Icc_subset_Icc_left ht.1)).eventuallyEq_of_mem (Icc_mem_nhdsGE ht.2))
      (heq_xX ⟨ht.1, ht.2.le⟩)⟩

omit [CompleteSpace E] in
private lemma clamped_propagator_eq_of_global_cont {F₀ : ℝ × E → E} {xz : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T)
    (hxz_cont_global : Continuous fun τ ↦ fderiv ℝ (fun x ↦ F₀ (τ, x)) (xz τ)) :
    let M : ℝ → E →L[ℝ] E := fun τ ↦
      fderiv ℝ (fun x ↦ F₀ ((projIcc 0 T hT τ : ℝ), x)) (xz (projIcc 0 T hT τ))
    Continuous M ∧
      (∀ t ∈ Icc 0 T, TauCeti.dysonSeriesLeft M t = variationalPropagator F₀ xz t) ∧
      ∀ t ∈ Icc 0 T, TauCeti.dysonSeries (-M) t = variationalPropagatorInv F₀ xz t := by
  intro M
  have hM_cont : Continuous M :=
    hxz_cont_global.comp (continuous_subtypeVal.comp continuous_projIcc)
  have heq : EqOn M (fun τ ↦ fderiv ℝ (fun x ↦ F₀ (τ, x)) (xz τ)) (Icc 0 T) := fun τ hτ ↦ by
    simp [M, projIcc_of_mem hT hτ]
  refine ⟨hM_cont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [variationalPropagator_def]
    exact dysonSeriesLeft_congr (heq.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2))
  · rw [variationalPropagatorInv_def]
    exact TauCeti.dysonSeries_congr fun r hr ↦ by
      rw [uIcc_of_le ht.1] at hr
      simp [heq ⟨hr.1, hr.2.trans ht.2⟩]

private lemma variational_jets_of_unperturbed {U : Set E} {T ε₀ : ℝ}
    {F₀ F₁ : ℝ × E → E} {F₂ : ℝ × E × ℝ → E} {x₀ : ℝ → E}
    (hU : IsOpen U) (hT : 0 < T) (hε₀ : 0 < ε₀)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀))
    (hx₀_cont : ContinuousOn x₀ (Icc 0 T))
    {W₀ : Set E} {ε₁ : ℝ} (hW₀_open : IsOpen W₀) (hε₁ : ε₁ ∈ Ioo 0 ε₀)
    (hγ_smooth : ContDiffOn ℝ 2 (parametricPerturbedPath F₀ F₁ F₂ T x₀)
      (W₀ ×ˢ Ioo (-ε₁) ε₁))
    (hu_mem : ∀ p ∈ W₀ ×ˢ Ioo (-ε₁) ε₁, ∀ s : Icc (0 : ℝ) 1,
      x₀ ((s : ℝ) * T) + parametricPerturbedPath F₀ F₁ F₂ T x₀ p s ∈ U)
    (hpic : ∀ p ∈ W₀ ×ˢ Ioo (-ε₁) ε₁,
      picardPerturbedResidual F₀ F₁ F₂ T x₀ (p, parametricPerturbedPath F₀ F₁ F₂ T x₀ p) = 0)
    {z : E} (hz : z ∈ W₀) {xz : ℝ → E}
    (hxz0 : xz 0 = z) (hxz_cont : ContinuousOn xz (Icc 0 T))
    (hxz_mem : ∀ t ∈ Icc 0 T, xz t ∈ U)
    (hxz_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt xz (F₀ (t, xz t)) (Ici t) t)
    (hxz_cont_global : Continuous fun τ ↦ fderiv ℝ (fun x ↦ F₀ (τ, x)) (xz τ)) :
    EqOn xz (parametricPerturbedCurve F₀ F₁ F₂ T x₀ (z, 0)) (Icc 0 T) ∧
      poincareEndpoint F₀ F₁ F₂ T x₀ (z, 0) = xz T ∧
      HasFDerivAt (fun z' ↦ poincareEndpoint F₀ F₁ F₂ T x₀ (z', 0))
        (variationalPropagator F₀ xz T) z ∧
      HasDerivAt (fun ε ↦ poincareEndpoint F₀ F₁ F₂ T x₀ (z, ε))
        (variationalPropagator F₀ xz T (malkinFullBifurcationMap F₀ F₁ T (fun _ ↦ xz) z)) 0 := by
  let γ := parametricPerturbedPath F₀ F₁ F₂ T x₀
  have hp_mem : (z, (0 : ℝ)) ∈ W₀ ×ˢ Ioo (-ε₁) ε₁ := ⟨hz, neg_lt_zero.2 hε₁.1, hε₁.1⟩
  have h0_ε₀ : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨neg_lt_zero.2 hε₀, hε₀⟩
  obtain ⟨hx0, hxT, hx_mem, hx_cont, -, hx_rderiv⟩ :=
    trajectory_properties_of_picard_zero hU hT hε₀ hF₀ hF₁ hF₂ hx₀_cont h0_ε₀
      (hu_mem (z, 0) hp_mem) (hpic (z, 0) hp_mem)
  have heq_xz : EqOn xz (parametricPerturbedCurve F₀ F₁ F₂ T x₀ (z, 0)) (Icc 0 T) :=
    eqOn_of_hasDerivWithinAt_Ici hU (hF₀.of_le (by norm_num)) hx_cont hxz_cont
      (fun t ht ↦ hx_mem t ⟨ht.1, ht.2.le⟩)
      (fun t ht ↦ by simpa using hx_rderiv t ht) hxz_deriv (hxz0.trans hx0.symm)
  have hP_z0 : poincareEndpoint F₀ F₁ F₂ T x₀ (z, 0) = xz T :=
    hxT.symm.trans (heq_xz ⟨hT.le, le_rfl⟩).symm
  have hγ_diff : DifferentiableAt ℝ γ (z, 0) :=
    (hγ_smooth.contDiffAt ((hW₀_open.prod isOpen_Ioo).mem_nhds hp_mem)).differentiableAt (by simp)
  have hR_fderiv := hasFDerivAt_picardPerturbedResidual_zero_right hU hT.le hε₀ hF₀ hF₁ hF₂
    hx₀_cont z (hu_mem (z, 0) hp_mem)
  let A_u : C(Icc (0 : ℝ) 1, E →L[ℝ] E) :=
    ⟨fun s ↦ T • fderiv ℝ (fun x ↦ F₀ ((s : ℝ) * T, x)) (x₀ ((s : ℝ) * T) + γ (z, 0) s),
      continuous_rescaled_spatial_fderiv hU hT.le hF₀ hx₀_cont (γ (z, 0)) (hu_mem (z, 0) hp_mem)⟩
  let f₁_u : C(Icc (0 : ℝ) 1, E) :=
    ⟨fun s ↦ T • F₁ ((s : ℝ) * T, x₀ ((s : ℝ) * T) + γ (z, 0) s),
      continuous_rescaled_F₁ hT.le hF₁ hx₀_cont (γ (z, 0)) (hu_mem (z, 0) hp_mem)⟩
  have himp_eq : ∀ dp : E × ℝ,
      volterraOperator A_u (fderiv ℝ γ (z, 0) dp) =
        ContinuousMap.const _ dp.1 + dp.2 • ContinuousMap.unitIntervalIntegral f₁_u := by
    intro dp
    have hcomp := hR_fderiv.comp (z, 0) ((hasFDerivAt_id (z, (0 : ℝ))).prodMk hγ_diff.hasFDerivAt)
    have hev_zero : (picardPerturbedResidual F₀ F₁ F₂ T x₀ ∘ fun p ↦ (id p, γ p)) =ᶠ[𝓝 (z, 0)]
        fun _ : E × ℝ ↦ (0 : C(Icc (0 : ℝ) 1, E)) := by
      filter_upwards [(hW₀_open.prod isOpen_Ioo).mem_nhds hp_mem] with p hp
      exact hpic p hp
    have hzero_clm :=
      (hcomp.congr_of_eventuallyEq hev_zero.symm).unique (hasFDerivAt_const 0 (z, 0))
    have happ := DFunLike.congr_fun hzero_clm dp
    simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      zero_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst'] at happ
    have happ' : volterraOperator A_u (fderiv ℝ γ (z, 0) dp) -
        ContinuousMap.const _ dp.1 - dp.2 • ContinuousMap.unitIntervalIntegral f₁_u = 0 :=
      happ
    exact eq_of_sub_eq_zero (by rw [← happ']; abel)
  obtain ⟨hM_cont, hML_eq, hMR_eq⟩ := clamped_propagator_eq_of_global_cont hT.le hxz_cont_global
  let M : ℝ → E →L[ℝ] E := fun τ ↦
    fderiv ℝ (fun x ↦ F₀ ((projIcc 0 T hT.le τ : ℝ), x)) (xz (projIcc 0 T hT.le τ))
  let A_ext : ℝ → E →L[ℝ] E := fun r ↦ A_u (projIcc 0 1 zero_le_one r)
  have hxy_s : ∀ s : Icc (0 : ℝ) 1, x₀ ((s : ℝ) * T) + γ (z, 0) s = xz ((s : ℝ) * T) := fun s ↦ by
    have hsT : (s : ℝ) * T ∈ Icc 0 T :=
      ⟨mul_nonneg s.property.1 hT.le, mul_le_of_le_one_left hT.le s.property.2⟩
    have hcurve : parametricPerturbedCurve F₀ F₁ F₂ T x₀ (z, 0) ((s : ℝ) * T) =
        x₀ ((s : ℝ) * T) + γ (z, 0) s := by
      simp [γ, mul_div_cancel_right₀ (s : ℝ) hT.ne', projIcc_val zero_le_one s]
    exact hcurve.symm.trans (heq_xz hsT).symm
  have hA_eq_M : ∀ r ∈ Icc (0 : ℝ) 1, A_ext r = T • M (r * T) := fun r hr ↦ by
    have hrT : r * T ∈ Icc 0 T := ⟨mul_nonneg hr.1 hT.le, mul_le_of_le_one_left hT.le hr.2⟩
    simp [A_ext, A_u, M, projIcc_of_mem zero_le_one hr, projIcc_of_mem hT.le hrT,
      hxy_s ⟨r, hr⟩]
  have hM_speed_cont : Continuous fun r ↦ T • M (r * T) :=
    Continuous.const_smul (hM_cont.comp (continuous_id.mul continuous_const)) T
  let eval1 : C(Icc (0 : ℝ) 1, E) →L[ℝ] E :=
    ContinuousMap.evalCLM ℝ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)
  have hP_fderiv : HasFDerivAt (fun p ↦ poincareEndpoint F₀ F₁ F₂ T x₀ p)
      (eval1.comp (fderiv ℝ γ (z, 0))) (z, 0) :=
    (eval1.hasFDerivAt.comp (z, 0) hγ_diff.hasFDerivAt).const_add (x₀ T)
  have h_spatial : HasFDerivAt (fun z' ↦ poincareEndpoint F₀ F₁ F₂ T x₀ (z', 0))
      (variationalPropagator F₀ xz T) z := by
    have hcomp := (hP_fderiv.comp z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z)) :
      HasFDerivAt ((fun p ↦ poincareEndpoint F₀ F₁ F₂ T x₀ p) ∘ fun z' ↦ (id z', 0)) _ z)
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    let h_v : C(Icc (0 : ℝ) 1, E) :=
      ⟨fun s ↦ TauCeti.dysonSeriesLeft M ((s : ℝ) * T) v,
        ((TauCeti.continuous_dysonSeriesLeft hM_cont).comp
          (continuous_subtypeVal.mul continuous_const)).clm_apply continuous_const⟩
    have hLh_v : volterraOperator A_u h_v = ContinuousMap.const _ v := by
      ext s
      rw [volterraOperator_apply, ContinuousMap.const_apply]
      have hderiv : ∀ r, HasDerivAt (fun τ ↦ TauCeti.dysonSeriesLeft M (τ * T) v)
          ((T • M (r * T)) (TauCeti.dysonSeriesLeft M (r * T) v)) r := fun r ↦ by
        have hd := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hM_cont v (r * T)).scomp r
          ((hasDerivAt_id r).mul_const T)
        exact hd.congr_deriv (by
          change (1 * T) • M (r * T) (TauCeti.dysonSeriesLeft M (r * T) v) =
            (T • M (r * T)) (TauCeti.dysonSeriesLeft M (r * T) v)
          simp)
      have hint_eq : (∫ r in (0 : ℝ)..(s : ℝ),
          A_u (projIcc 0 1 zero_le_one r) (h_v (projIcc 0 1 zero_le_one r))) =
          ∫ r in (0 : ℝ)..(s : ℝ), (T • M (r * T)) (TauCeti.dysonSeriesLeft M (r * T) v) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le s.property.1] at hr
        have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans s.property.2⟩
        have hA_r := hA_eq_M r hr1
        simp only [A_ext, projIcc_of_mem zero_le_one hr1] at hA_r
        simp [h_v, projIcc_of_mem zero_le_one hr1, hA_r]
      have hint_ftc : (∫ r in (0 : ℝ)..(s : ℝ),
          (T • M (r * T)) (TauCeti.dysonSeriesLeft M (r * T) v)) =
          TauCeti.dysonSeriesLeft M ((s : ℝ) * T) v - TauCeti.dysonSeriesLeft M (0 * T) v :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
          ((hM_speed_cont.clm_apply ((TauCeti.continuous_dysonSeriesLeft hM_cont).comp
            (continuous_id.mul continuous_const) |>.clm_apply
            continuous_const)).intervalIntegrable _ _)
      rw [hint_eq, hint_ftc]
      simp [h_v]
    have hsol : fderiv ℝ γ (z, 0) (v, 0) = h_v := by
      have hLv := himp_eq (v, 0)
      rw [zero_smul, add_zero, ← hLh_v] at hLv
      have hdiff : volterraOperator A_u (fderiv ℝ γ (z, 0) (v, 0) - h_v) = 0 := by
        rw [map_sub, hLv, sub_self]
      exact sub_eq_zero.1 (volterraOperator_eq_zero_imp A_u hdiff)
    change eval1 (fderiv ℝ γ (z, 0) (v, 0)) = variationalPropagator F₀ xz T v
    rw [hsol]
    simp only [eval1, ContinuousMap.evalCLM_apply, h_v, ContinuousMap.coe_mk, one_mul]
    rw [hML_eq T ⟨hT.le, le_rfl⟩]
  have h_param : HasDerivAt (fun ε ↦ poincareEndpoint F₀ F₁ F₂ T x₀ (z, ε))
      (variationalPropagator F₀ xz T (malkinFullBifurcationMap F₀ F₁ T (fun _ ↦ xz) z)) 0 := by
    have hcomp := (hP_fderiv.comp (0 : ℝ)
      ((hasFDerivAt_const z (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ)))).hasDerivAt
    refine hcomp.congr_deriv ?_
    let f₁_c : ℝ → E := fun τ ↦ F₁ (projIcc 0 T hT.le τ, xz (projIcc 0 T hT.le τ))
    have hf₁_c_cont : Continuous f₁_c :=
      hF₁.continuousOn.comp_continuous
        ((continuous_subtypeVal.comp continuous_projIcc).prodMk
          (hxz_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
            fun τ ↦ (projIcc 0 T hT.le τ).property))
        fun τ ↦ ⟨trivial, hxz_mem _ (projIcc 0 T hT.le τ).property⟩
    let w : ℝ → E := fun τ ↦ TauCeti.dysonSeriesLeft M τ
      (∫ σ in (0 : ℝ)..τ, TauCeti.dysonSeries (-M) σ (f₁_c σ))
    have hw_deriv : ∀ τ, HasDerivAt w (M τ (w τ) + f₁_c τ) τ := fun τ ↦ by
      have hd := TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hM_cont hf₁_c_cont 0 τ
      have hwd : w = fun r ↦ TauCeti.dysonSeriesLeft M r
          (0 + ∫ σ in (0 : ℝ)..r, TauCeti.dysonSeries (-M) σ (f₁_c σ)) := by
        ext r; simp [w]
      have hd' : HasDerivAt (fun r ↦ TauCeti.dysonSeriesLeft M r
          (0 + ∫ σ in (0 : ℝ)..r, TauCeti.dysonSeries (-M) σ (f₁_c σ)))
          (M τ (w τ) + f₁_c τ) τ := by
        refine hd.congr_deriv ?_
        simp only [w, zero_add]
        rfl
      rwa [← hwd] at hd'
    let h_ε : C(Icc (0 : ℝ) 1, E) :=
      ⟨fun s ↦ w ((s : ℝ) * T),
        (continuous_iff_continuousAt.2 fun τ ↦ (hw_deriv τ).continuousAt).comp
          (continuous_subtypeVal.mul continuous_const)⟩
    have hLh_ε : volterraOperator A_u h_ε = ContinuousMap.unitIntervalIntegral f₁_u := by
      ext s
      rw [volterraOperator_apply, ContinuousMap.unitIntervalIntegral_apply]
      have hw_scale : ∀ r, HasDerivAt (fun τ ↦ w (τ * T))
          ((T • M (r * T)) (w (r * T)) + T • f₁_c (r * T)) r := fun r ↦ by
        have hd := (hw_deriv (r * T)).scomp r ((hasDerivAt_id r).mul_const T)
        exact hd.congr_deriv (by
          change (1 * T) • (M (r * T) (w (r * T)) + f₁_c (r * T)) = _
          simp [smul_add])
      have hint_L : (∫ r in (0 : ℝ)..(s : ℝ),
          A_u (projIcc 0 1 zero_le_one r) (h_ε (projIcc 0 1 zero_le_one r))) =
          ∫ r in (0 : ℝ)..(s : ℝ), (T • M (r * T)) (w (r * T)) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le s.property.1] at hr
        have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans s.property.2⟩
        have hA_r := hA_eq_M r hr1
        simp only [A_ext, projIcc_of_mem zero_le_one hr1] at hA_r
        simp [h_ε, projIcc_of_mem zero_le_one hr1, hA_r]
      have hint_R : (∫ r in (0 : ℝ)..(s : ℝ), f₁_u (projIcc 0 1 zero_le_one r)) =
          ∫ r in (0 : ℝ)..(s : ℝ), T • f₁_c (r * T) := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le s.property.1] at hr
        have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans s.property.2⟩
        have hrT : r * T ∈ Icc 0 T := ⟨mul_nonneg hr.1 hT.le, mul_le_of_le_one_left hT.le hr1.2⟩
        simp [f₁_u, f₁_c, projIcc_of_mem zero_le_one hr1, projIcc_of_mem hT.le hrT,
          hxy_s ⟨r, hr1⟩]
      have hftc : (∫ r in (0 : ℝ)..(s : ℝ), ((T • M (r * T)) (w (r * T)) + T • f₁_c (r * T))) =
          w ((s : ℝ) * T) - w (0 * T) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hw_scale r)
          (((hM_speed_cont.clm_apply ((continuous_iff_continuousAt.2
            fun τ ↦ (hw_deriv τ).continuousAt).comp
              (continuous_id.mul continuous_const))).add
              (Continuous.const_smul (hf₁_c_cont.comp (continuous_id.mul continuous_const))
                T)).intervalIntegrable 0 (s : ℝ))
      have h1_int : IntervalIntegrable (fun r : ℝ ↦ (T • M (r * T)) (w (r * T))) volume 0 (s : ℝ) :=
        (hM_speed_cont.clm_apply ((continuous_iff_continuousAt.2
          fun τ ↦ (hw_deriv τ).continuousAt).comp
            (continuous_id.mul continuous_const))).intervalIntegrable 0 (s : ℝ)
      have h2_int : IntervalIntegrable (fun r : ℝ ↦ T • f₁_c (r * T)) volume 0 (s : ℝ) :=
        (Continuous.const_smul (hf₁_c_cont.comp (continuous_id.mul continuous_const))
          T).intervalIntegrable 0 (s : ℝ)
      have h_add := intervalIntegral.integral_add h1_int h2_int
      rw [h_add] at hftc
      have hw0 : w (0 * T) = 0 := by simp [w]
      rw [hw0, sub_zero] at hftc
      rw [hint_L, hint_R, show h_ε s = w ((s : ℝ) * T) from rfl, ← hftc]
      abel
    have hsol : fderiv ℝ γ (z, 0) (0, 1) = h_ε := by
      have hLε := himp_eq (0, 1)
      rw [ContinuousMap.const_zero, zero_add, one_smul, ← hLh_ε] at hLε
      have hdiff : volterraOperator A_u (fderiv ℝ γ (z, 0) (0, 1) - h_ε) = 0 := by
        rw [map_sub, hLε, sub_self]
      exact sub_eq_zero.1 (volterraOperator_eq_zero_imp A_u hdiff)
    change eval1 (fderiv ℝ γ (z, 0) (0, 1)) =
      variationalPropagator F₀ xz T (malkinFullBifurcationMap F₀ F₁ T (fun _ ↦ xz) z)
    rw [hsol]
    simp only [eval1, ContinuousMap.evalCLM_apply, h_ε, ContinuousMap.coe_mk, one_mul, w,
      malkinFullBifurcationMap_def]
    rw [hML_eq T ⟨hT.le, le_rfl⟩]
    congr 1
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le hT.le] at hσ
    rw [hMR_eq σ hσ]
    simp [f₁_c, projIcc_of_mem hT.le hσ]
  exact ⟨heq_xz, hP_z0, h_spatial, h_param⟩

/-- **$C^2$ Local Parametric Flow, Poincaré Return Map, Periodic Equivalence, and Variational
Jets.** Around any base solution $x_0 : \mathbb{R} \to U$ on $[0, T]$ ($T > 0$) of
$\dot{x} = F_0(t, x)$ with initial value $z_0 := x_0(0)$, there exist an open neighborhood
$W_0 \subseteq U$ of $z_0$ and $\varepsilon_1 \in (0, \varepsilon_0)$ such that on
$W_0 \times (-\varepsilon_1, \varepsilon_1)$:
1. Both `PaperLib.Dynamics.parametricPerturbedPath` and the stroboscopic Poincaré map
   `PaperLib.Dynamics.poincareEndpoint` are of class $C^2$.
2. For every $(z, \varepsilon) \in W_0 \times [0, \varepsilon_1)$,
   `PaperLib.Dynamics.parametricPerturbedCurve` solves the perturbed ODE
   $\dot{x} = F_0 + \varepsilon F_1 + \varepsilon^2 F_2$ on $[0, T]$ with $x(0) = z$ and
   $x(T) = P(z, \varepsilon)$, and is the unique right-differentiable solution in $U$ with initial
   value $z$.
3. When $F_0, F_1, F_2$ are $T$-periodic in time, $P(z, \varepsilon) = z$ holds if and only if
   the perturbed system admits a global $T$-periodic $C^2$ solution in $U$ starting at $z$, which
   is moreover unique among all $T$-periodic continuous right-differentiable curves in $U$ starting
   at $z$.
4. For any $z \in W_0$ admitting a global unperturbed solution $x_z$ of $\dot{x} = F_0(t, x)$ in
   $U$, $P(z, 0) = x_z(T)$, $\partial_z P(z, 0) = \mathcal{M}_{x_z}(T)$, and
   $\partial_\varepsilon P(z, 0) = \mathcal{M}_{x_z}(T)\,\mathcal{F}_{\mathrm{full}}(z)$. -/
theorem exists_isOpen_poincareEndpoint {U : Set E} {T ε₀ : ℝ}
    {F₀ F₁ : ℝ × E → E} {F₂ : ℝ × E × ℝ → E} {x₀ : ℝ → E}
    (hU : IsOpen U) (hT : 0 < T) (hε₀ : 0 < ε₀)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hF₁ : ContDiffOn ℝ 2 F₁ (univ ×ˢ U))
    (hF₂ : ContDiffOn ℝ 2 F₂ (univ ×ˢ U ×ˢ Ico 0 ε₀))
    (hx₀_mem : ∀ t, x₀ t ∈ U) (hx₀_deriv : ∀ t, HasDerivAt x₀ (F₀ (t, x₀ t)) t) :
    ∃ (W₀ : Set E) (ε₁ : ℝ), IsOpen W₀ ∧ x₀ 0 ∈ W₀ ∧ W₀ ⊆ U ∧ ε₁ ∈ Ioo 0 ε₀ ∧
      ContDiffOn ℝ 2 (parametricPerturbedPath F₀ F₁ F₂ T x₀) (W₀ ×ˢ Ioo (-ε₁) ε₁) ∧
      ContDiffOn ℝ 2 (poincareEndpoint F₀ F₁ F₂ T x₀) (W₀ ×ˢ Ioo (-ε₁) ε₁) ∧
      (∀ (z : E) (ε : ℝ), z ∈ W₀ → ε ∈ Ico 0 ε₁ →
        let x := parametricPerturbedCurve F₀ F₁ F₂ T x₀ (z, ε)
        x 0 = z ∧ x T = poincareEndpoint F₀ F₁ F₂ T x₀ (z, ε) ∧
          (∀ t ∈ Icc 0 T, x t ∈ U) ∧ ContinuousOn x (Icc 0 T) ∧
          (∀ t ∈ Ioo 0 T,
            HasDerivAt x (F₀ (t, x t) + ε • F₁ (t, x t) + ε ^ 2 • F₂ (t, x t, ε)) t) ∧
          (∀ t ∈ Ico 0 T,
            HasDerivWithinAt x (F₀ (t, x t) + ε • F₁ (t, x t) + ε ^ 2 • F₂ (t, x t, ε))
              (Ici t) t) ∧
          (∀ y : ℝ → E, y 0 = z → ContinuousOn y (Icc 0 T) →
            (∀ t ∈ Icc 0 T, y t ∈ U) →
            (∀ t ∈ Ico 0 T,
              HasDerivWithinAt y (F₀ (t, y t) + ε • F₁ (t, y t) + ε ^ 2 • F₂ (t, y t, ε))
                (Ici t) t) →
            EqOn y x (Icc 0 T) ∧ y T = poincareEndpoint F₀ F₁ F₂ T x₀ (z, ε))) ∧
      ((∀ x ∈ U, Function.Periodic (fun t ↦ F₀ (t, x)) T) →
        (∀ x ∈ U, Function.Periodic (fun t ↦ F₁ (t, x)) T) →
        (∀ x ∈ U, ∀ ε ∈ Ico 0 ε₀, Function.Periodic (fun t ↦ F₂ (t, x, ε)) T) →
        ∀ (z : E) (ε : ℝ), z ∈ W₀ → ε ∈ Ico 0 ε₁ →
          (poincareEndpoint F₀ F₁ F₂ T x₀ (z, ε) = z ↔
            ∃ y : ℝ → E, y 0 = z ∧ Function.Periodic y T ∧ (∀ t, y t ∈ U) ∧
              ∀ t, HasDerivAt y (F₀ (t, y t) + ε • F₁ (t, y t) + ε ^ 2 • F₂ (t, y t, ε)) t) ∧
          ∀ y₁ y₂ : ℝ → E, y₁ 0 = z → Function.Periodic y₁ T → (∀ t, y₁ t ∈ U) →
            ContinuousOn y₁ (Icc 0 T) →
            (∀ t ∈ Ico 0 T, HasDerivWithinAt y₁
              (F₀ (t, y₁ t) + ε • F₁ (t, y₁ t) + ε ^ 2 • F₂ (t, y₁ t, ε)) (Ici t) t) →
            y₂ 0 = z → Function.Periodic y₂ T → (∀ t, y₂ t ∈ U) →
            ContinuousOn y₂ (Icc 0 T) →
            (∀ t ∈ Ico 0 T, HasDerivWithinAt y₂
              (F₀ (t, y₂ t) + ε • F₁ (t, y₂ t) + ε ^ 2 • F₂ (t, y₂ t, ε)) (Ici t) t) →
            y₁ = y₂) ∧
      (∀ z ∈ W₀, ∀ xz : ℝ → E, xz 0 = z → (∀ t, xz t ∈ U) →
        (∀ t, HasDerivAt xz (F₀ (t, xz t)) t) →
        poincareEndpoint F₀ F₁ F₂ T x₀ (z, 0) = xz T ∧
          HasFDerivAt (fun z' ↦ poincareEndpoint F₀ F₁ F₂ T x₀ (z', 0))
            (variationalPropagator F₀ xz T) z ∧
          HasDerivAt (fun ε ↦ poincareEndpoint F₀ F₁ F₂ T x₀ (z, ε))
            (variationalPropagator F₀ xz T
              (malkinFullBifurcationMap F₀ F₁ T (fun _ ↦ xz) z)) 0) := by
  let R := picardPerturbedResidual F₀ F₁ F₂ T x₀
  let S := {p : (E × ℝ) × C(Icc (0 : ℝ) 1, E) |
    p.1.2 ∈ Ioo (-ε₀) ε₀ ∧ ∀ s : Icc (0 : ℝ) 1, x₀ ((s : ℝ) * T) + p.2 s ∈ U}
  have hx₀_cont : ContinuousOn x₀ (Icc 0 T) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hx₀_deriv t).continuousAt).continuousOn
  have hS_open : IsOpen S := isOpen_picardPerturbedDomain hU hT.le hx₀_cont
  have hbase_mem : ((x₀ 0, (0 : ℝ)), (0 : C(Icc (0 : ℝ) 1, E))) ∈ S :=
    ⟨⟨neg_lt_zero.2 hε₀, hε₀⟩, fun s ↦ by simpa using hx₀_mem ((s : ℝ) * T)⟩
  have hR_on : ContDiffOn ℝ 2 R S :=
    contDiffOn_two_picardPerturbedResidual hU hT.le hε₀ hF₀ hF₁ hF₂ hx₀_cont
  have hR_at : ContDiffAt ℝ (2 : ℕ∞ω) R ((x₀ 0, 0), 0) :=
    hR_on.contDiffAt (hS_open.mem_nhds hbase_mem)
  have hR_fderiv := hasFDerivAt_picardPerturbedResidual_zero_right hU hT.le hε₀ hF₀ hF₁ hF₂
    hx₀_cont (x₀ 0) (u := 0) (fun s ↦ by simpa using hx₀_mem ((s : ℝ) * T))
  let A₀ : C(Icc (0 : ℝ) 1, E →L[ℝ] E) :=
    ⟨fun s ↦ T • fderiv ℝ (fun x ↦ F₀ ((s : ℝ) * T, x)) (x₀ ((s : ℝ) * T) +
        (0 : C(Icc (0 : ℝ) 1, E)) s),
      continuous_rescaled_spatial_fderiv hU hT.le hF₀ hx₀_cont 0
        (fun s ↦ by simpa using hx₀_mem ((s : ℝ) * T))⟩
  have hpart_eq : fderiv ℝ R ((x₀ 0, 0), 0) ∘L
      ContinuousLinearMap.inr ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E) = volterraOperator A₀ := by
    have hp := (hR_at.differentiableAt (by simp)).hasFDerivAt.unique hR_fderiv
    rw [hp]
    ext du s
    simp [A₀]
  have hinv : (fderiv ℝ R ((x₀ 0, 0), 0) ∘L
      ContinuousLinearMap.inr ℝ (E × ℝ) C(Icc (0 : ℝ) 1, E)).IsInvertible := by
    rw [hpart_eq]
    exact ⟨volterraEquiv A₀, coe_volterraEquiv A₀⟩
  have hγ_eq : ∀ p, parametricPerturbedPath F₀ F₁ F₂ T x₀ p =
      hR_at.implicitFunction (by simp) hinv p := fun p ↦ by
    classical
    dsimp only [parametricPerturbedPath]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hR_at, hinv⟩)]
  obtain ⟨O, hO_open, hbase_O, hγ_O⟩ := ContDiffOn.exists_isOpen_contDiffOn_implicitFunction
    hR_on hS_open hbase_mem (by simp) hinv
  have hγ_O' : ContDiffOn ℝ 2 (parametricPerturbedPath F₀ F₁ F₂ T x₀) O :=
    hγ_O.congr fun p _ ↦ hγ_eq p
  have hR_base_zero : R ((x₀ 0, 0), 0) = 0 :=
    picardPerturbedResidual_base hU hT.le hε₀ hF₀ hF₁ hF₂ (fun t _ ↦ hx₀_mem t)
      (fun t _ ↦ hx₀_deriv t)
  have hγ_base : parametricPerturbedPath F₀ F₁ F₂ T x₀ (x₀ 0, 0) = 0 := by
    rw [hγ_eq]
    exact hR_at.implicitFunction_apply_self (by simp) hinv
  have hγ_cont : ContinuousAt (parametricPerturbedPath F₀ F₁ F₂ T x₀) (x₀ 0, 0) :=
    (hγ_O'.contDiffAt (hO_open.mem_nhds hbase_O)).continuousAt
  have hev_sol : ∀ᶠ p in 𝓝 (x₀ 0, (0 : ℝ)),
      p ∈ O ∧ (p, parametricPerturbedPath F₀ F₁ F₂ T x₀ p) ∈ S ∧
        R (p, parametricPerturbedPath F₀ F₁ F₂ T x₀ p) = 0 := by
    have h1 : ∀ᶠ p in 𝓝 (x₀ 0, (0 : ℝ)), p ∈ O := hO_open.mem_nhds hbase_O
    have h2 : ∀ᶠ p in 𝓝 (x₀ 0, (0 : ℝ)),
        (p, parametricPerturbedPath F₀ F₁ F₂ T x₀ p) ∈ S :=
      (continuousAt_id.prodMk hγ_cont).eventually
        (hS_open.mem_nhds (by simpa [hγ_base] using hbase_mem))
    have h3 : ∀ᶠ p in 𝓝 (x₀ 0, (0 : ℝ)),
        R (p, parametricPerturbedPath F₀ F₁ F₂ T x₀ p) = 0 := by
      filter_upwards [hR_at.eventually_apply_implicitFunction (by simp) hinv] with p hp
      rw [hγ_eq, hp, hR_base_zero]
    exact h1.and (h2.and h3)
  rw [nhds_prod_eq] at hev_sol
  obtain ⟨W₁, hW₁, E₁, hE₁, hW₁E₁⟩ := Filter.mem_prod_iff.mp hev_sol
  obtain ⟨W₀, hW₀_sub, hW₀_open, hx₀_W₀⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem hW₁ (hU.mem_nhds (hx₀_mem 0)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hE₁
  let ε₁ := min δ (ε₀ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hδ_pos (half_pos hε₀)
  have hε₁_lt : ε₁ < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
  have hsub_prod : W₀ ×ˢ Ioo (-ε₁) ε₁ ⊆ O := fun p hp ↦ by
    have hpE : p.2 ∈ E₁ := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(neg_le_neg (min_le_left _ _)).trans_lt hp.2.1, hp.2.2.trans_le (min_le_left _ _)⟩)
    exact (hW₁E₁ ⟨(hW₀_sub hp.1).1, hpE⟩).1
  have hγ_smooth : ContDiffOn ℝ 2 (parametricPerturbedPath F₀ F₁ F₂ T x₀)
      (W₀ ×ˢ Ioo (-ε₁) ε₁) := hγ_O'.mono hsub_prod
  have hP_smooth : ContDiffOn ℝ 2 (poincareEndpoint F₀ F₁ F₂ T x₀) (W₀ ×ˢ Ioo (-ε₁) ε₁) := by
    let eval1 : C(Icc (0 : ℝ) 1, E) →L[ℝ] E :=
      ContinuousMap.evalCLM ℝ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)
    exact contDiffOn_const.add (eval1.contDiff.comp_contDiffOn hγ_smooth)
  have hu_mem : ∀ p ∈ W₀ ×ˢ Ioo (-ε₁) ε₁, ∀ s : Icc (0 : ℝ) 1,
      x₀ ((s : ℝ) * T) + parametricPerturbedPath F₀ F₁ F₂ T x₀ p s ∈ U := fun p hp s ↦ by
    have hpE : p.2 ∈ E₁ := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(neg_le_neg (min_le_left _ _)).trans_lt hp.2.1, hp.2.2.trans_le (min_le_left _ _)⟩)
    exact (hW₁E₁ ⟨(hW₀_sub hp.1).1, hpE⟩).2.1.2 s
  have hpic : ∀ p ∈ W₀ ×ˢ Ioo (-ε₁) ε₁,
      R (p, parametricPerturbedPath F₀ F₁ F₂ T x₀ p) = 0 := fun p hp ↦ by
    have hpE : p.2 ∈ E₁ := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(neg_le_neg (min_le_left _ _)).trans_lt hp.2.1, hp.2.2.trans_le (min_le_left _ _)⟩)
    exact (hW₁E₁ ⟨(hW₀_sub hp.1).1, hpE⟩).2.2
  have h_traj : ∀ (z : E) (ε : ℝ), z ∈ W₀ → ε ∈ Ico 0 ε₁ →
      let x := parametricPerturbedCurve F₀ F₁ F₂ T x₀ (z, ε)
      x 0 = z ∧ x T = poincareEndpoint F₀ F₁ F₂ T x₀ (z, ε) ∧
        (∀ t ∈ Icc 0 T, x t ∈ U) ∧ ContinuousOn x (Icc 0 T) ∧
        (∀ t ∈ Ioo 0 T,
          HasDerivAt x (F₀ (t, x t) + ε • F₁ (t, x t) + ε ^ 2 • F₂ (t, x t, ε)) t) ∧
        (∀ t ∈ Ico 0 T,
          HasDerivWithinAt x (F₀ (t, x t) + ε • F₁ (t, x t) + ε ^ 2 • F₂ (t, x t, ε))
            (Ici t) t) ∧
        (∀ y : ℝ → E, y 0 = z → ContinuousOn y (Icc 0 T) →
          (∀ t ∈ Icc 0 T, y t ∈ U) →
          (∀ t ∈ Ico 0 T,
            HasDerivWithinAt y (F₀ (t, y t) + ε • F₁ (t, y t) + ε ^ 2 • F₂ (t, y t, ε))
              (Ici t) t) →
          EqOn y x (Icc 0 T) ∧ y T = poincareEndpoint F₀ F₁ F₂ T x₀ (z, ε)) := by
    intro z ε hz hε
    have hp_mem : (z, ε) ∈ W₀ ×ˢ Ioo (-ε₁) ε₁ :=
      ⟨hz, (neg_lt_zero.2 hε₁_pos).trans_le hε.1, hε.2⟩
    have hε₀_mem : ε ∈ Ioo (-ε₀) ε₀ :=
      ⟨(neg_lt_zero.2 hε₀).trans_le hε.1, hε.2.trans hε₁_lt⟩
    obtain ⟨hx0, hxT, hx_mem, hx_cont, hx_deriv, hx_rderiv⟩ :=
      trajectory_properties_of_picard_zero hU hT hε₀ hF₀ hF₁ hF₂ hx₀_cont hε₀_mem
        (hu_mem (z, ε) hp_mem) (hpic (z, ε) hp_mem)
    have hfield_eq : ∀ t w, symmetrizedPerturbedField F₀ F₁ F₂ (t, w, ε) =
        F₀ (t, w) + ε • F₁ (t, w) + ε ^ 2 • F₂ (t, w, ε) :=
      fun t w ↦ symmetrizedPerturbedField_of_nonneg F₀ F₁ F₂ t w hε.1
    simp_rw [hfield_eq] at hx_deriv hx_rderiv
    refine ⟨hx0, hxT, hx_mem, hx_cont, hx_deriv, hx_rderiv, fun y hy0 hy_cont hy_mem hy_rderiv ↦ ?_⟩
    let Vε : ℝ × E → E := fun q ↦ symmetrizedPerturbedField F₀ F₁ F₂ (q.1, q.2, ε)
    have hVε_smooth : ContDiffOn ℝ 1 Vε (univ ×ˢ U) :=
      ((contDiffOn_two_symmetrizedPerturbedField hU hε₀ hF₀ hF₁ hF₂).of_le (by norm_num)).comp
        (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
        fun q hq ↦ ⟨hq.1, hq.2, hε₀_mem⟩
    have heq_yx : EqOn y (parametricPerturbedCurve F₀ F₁ F₂ T x₀ (z, ε)) (Icc 0 T) :=
      eqOn_of_hasDerivWithinAt_Ici hU hVε_smooth hx_cont hy_cont
        (fun t ht ↦ hx_mem t ⟨ht.1, ht.2.le⟩)
        (fun t ht ↦ by simpa [Vε, hfield_eq] using hx_rderiv t ht)
        (fun t ht ↦ by simpa [Vε, hfield_eq] using hy_rderiv t ht)
        (hy0.trans hx0.symm)
    exact ⟨heq_yx, (heq_yx ⟨hT.le, le_rfl⟩).trans hxT⟩
  refine ⟨W₀, ε₁, hW₀_open, hx₀_W₀, fun z hz ↦ (hW₀_sub hz).2, ⟨hε₁_pos, hε₁_lt⟩,
    hγ_smooth, hP_smooth, h_traj, ?_, ?_⟩
  · intro hF₀_per hF₁_per hF₂_per z ε hz hε
    have hε₀_mem : ε ∈ Ioo (-ε₀) ε₀ :=
      ⟨(neg_lt_zero.2 hε₀).trans_le hε.1, hε.2.trans hε₁_lt⟩
    let Vε : ℝ × E → E := fun q ↦ symmetrizedPerturbedField F₀ F₁ F₂ (q.1, q.2, ε)
    have hVε_c2 : ContDiffOn ℝ 2 Vε (univ ×ˢ U) :=
      (contDiffOn_two_symmetrizedPerturbedField hU hε₀ hF₀ hF₁ hF₂).comp
        (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const))
        fun q hq ↦ ⟨hq.1, hq.2, hε₀_mem⟩
    have hVε_per : ∀ w ∈ U, Function.Periodic (fun t ↦ Vε (t, w)) T := fun w hw ↦
      symmetrizedPerturbedField_periodic hF₀_per hF₁_per hF₂_per hw hε₀_mem
    have hfield_eq : ∀ t w, Vε (t, w) = F₀ (t, w) + ε • F₁ (t, w) + ε ^ 2 • F₂ (t, w, ε) :=
      fun t w ↦ symmetrizedPerturbedField_of_nonneg F₀ F₁ F₂ t w hε.1
    obtain ⟨hx0, hxT, hx_mem, hx_cont, -, hx_rderiv, hx_uniq⟩ := h_traj z ε hz hε
    constructor
    · constructor
      · intro hfix
        obtain ⟨y, -, hy_per, hy_eq, hy_mem, hy_deriv⟩ :=
          exists_periodic_c2_of_hasDerivWithinAt_Ici hT hVε_c2 hVε_per hx_cont hx_mem
            (fun t ht ↦ by simpa [Vε, hfield_eq] using hx_rderiv t ht)
            (hxT.trans (hfix.trans hx0.symm))
        have hy0 : y 0 = z := (hy_eq ⟨le_rfl, hT.le⟩).trans hx0
        exact ⟨y, hy0, hy_per, hy_mem, fun t ↦ by simpa [Vε, hfield_eq] using hy_deriv t⟩
      · rintro ⟨y, hy0, hy_per, hy_mem, hy_deriv⟩
        have huniq := (hx_uniq y hy0 (continuous_iff_continuousAt.2 fun t ↦
          (hy_deriv t).continuousAt).continuousOn (fun t _ ↦ hy_mem t)
          (fun t _ ↦ (hy_deriv t).hasDerivWithinAt)).2
        have hyT : y T = z := by simpa [hy0] using hy_per 0
        exact huniq.symm.trans hyT
    · intro y₁ y₂ hy₁0 hy₁_per hy₁_mem hy₁_cont hy₁_rderiv hy₂0 hy₂_per hy₂_mem hy₂_cont hy₂_rderiv
      have heq1 := (hx_uniq y₁ hy₁0 hy₁_cont (fun t _ ↦ hy₁_mem t) hy₁_rderiv).1
      have heq2 := (hx_uniq y₂ hy₂0 hy₂_cont (fun t _ ↦ hy₂_mem t) hy₂_rderiv).1
      ext t
      let k : ℤ := ⌊t / T⌋
      let s : ℝ := t - (k : ℝ) * T
      have hs_Icc : s ∈ Icc 0 T := by
        have hk_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).1 (Int.floor_le (t / T))
        have hk_lt : t < (k : ℝ) * T + T := by
          have h1 := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (t / T))
          linarith
        exact ⟨sub_nonneg.2 hk_le, (sub_lt_iff_lt_add'.2 hk_lt).le⟩
      have h1_per : y₁ s = y₁ t := by
        simpa [s, zsmul_eq_mul] using (hy₁_per.sub_zsmul_eq (x := t) k)
      have h2_per : y₂ s = y₂ t := by
        simpa [s, zsmul_eq_mul] using (hy₂_per.sub_zsmul_eq (x := t) k)
      rw [← h1_per, ← h2_per, heq1 hs_Icc, heq2 hs_Icc]
  · intro z hz xz hxz0 hxz_mem hxz_deriv
    have hxz_cont : Continuous xz :=
      continuous_iff_continuousAt.2 fun t ↦ (hxz_deriv t).continuousAt
    have hDF₀ : ContinuousOn (fderiv ℝ F₀) (univ ×ˢ U) :=
      (hF₀.fderiv_of_isOpen (isOpen_univ.prod hU) (m := 0) (by simp)).continuousOn
    have hpt : ∀ τ : ℝ, fderiv ℝ (fun x ↦ F₀ (τ, x)) (xz τ) =
        (fderiv ℝ F₀ (τ, xz τ)).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun τ ↦ by
      have hd : DifferentiableAt ℝ F₀ (τ, xz τ) :=
        (hF₀.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hxz_mem τ⟩)).differentiableAt
          (by simp)
      exact (hd.hasFDerivAt.comp (xz τ)
        ((hasFDerivAt_const τ (xz τ)).prodMk (hasFDerivAt_id _))).fderiv
    have hxz_cont_global : Continuous fun τ ↦ fderiv ℝ (fun x ↦ F₀ (τ, x)) (xz τ) := by
      simp_rw [hpt]
      exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
        (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp
          (hDF₀.comp_continuous (continuous_id.prodMk hxz_cont) fun τ ↦ ⟨trivial, hxz_mem τ⟩)
    obtain ⟨-, hP, h_sp, h_par⟩ := variational_jets_of_unperturbed hU hT hε₀ hF₀ hF₁ hF₂
      hx₀_cont hW₀_open ⟨hε₁_pos, hε₁_lt⟩ hγ_smooth hu_mem hpic hz hxz0 hxz_cont.continuousOn
      (fun t _ ↦ hxz_mem t) (fun t _ ↦ (hxz_deriv t).hasDerivWithinAt) hxz_cont_global
    exact ⟨hP, h_sp, h_par⟩

/-- **$C^1$ Regularity of the Inverse Monodromy Family.** Let $F_0 : \mathbb{R} \times E \to E$
be $C^2$ on $\mathbb{R} \times U$ and let $x_0 : P \to \mathbb{R} \to E$ be a $C^1$-parametrized
family on $V \times [0, T]$ ($V \subseteq P$ open, $T > 0$) taking global values in $U$ and
continuous in time. Then the inverse monodromy operator map
$\alpha \mapsto \mathcal{M}_{x_0(\alpha)}(T)^{-1} \in \mathcal{L}(E, E)$ is of class $C^1$ on
$V$. -/
theorem contDiffOn_one_variationalPropagatorInv_family {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {U : Set E} {T : ℝ}
    {F₀ : ℝ × E → E} {x₀ : P → ℝ → E}
    (hV : IsOpen V) (hU : IsOpen U) (hT : 0 < T)
    (hF₀ : ContDiffOn ℝ 2 F₀ (univ ×ˢ U))
    (hx₀_smooth : ContDiffOn ℝ 1 (Function.uncurry x₀) (V ×ˢ Icc 0 T))
    (hx₀_mem_global : ∀ α ∈ V, ∀ t, x₀ α t ∈ U)
    (hx₀_cont_global : ∀ α ∈ V, Continuous (x₀ α)) :
    ContDiffOn ℝ 1 (fun α ↦ variationalPropagatorInv F₀ (x₀ α) T) V := by
  classical
  let _ : NormedAddCommGroup (P →L[ℝ] (E →L[ℝ] E)) := inferInstance
  let _ : NormedSpace ℝ (P →L[ℝ] (E →L[ℝ] E)) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  let _ : NormedAddCommGroup C(Icc (0 : ℝ) 1, E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ C(Icc (0 : ℝ) 1, E →L[ℝ] E) := inferInstance
  let G : P × ℝ → E →L[ℝ] E := fun q ↦
    T • ((fderiv ℝ F₀ (q.2 * T, x₀ q.1 (q.2 * T))).comp (ContinuousLinearMap.inr ℝ ℝ E))
  have hDF₀ : ContDiffOn ℝ 1 (fderiv ℝ F₀) (univ ×ˢ U) :=
    hF₀.fderiv_of_isOpen (isOpen_univ.prod hU) (m := 1) (by norm_num)
  have hinner : ContDiffOn ℝ 1 (fun q : P × ℝ ↦ (q.2 * T, x₀ q.1 (q.2 * T))) (V ×ˢ Icc 0 1) :=
    (contDiffOn_snd.mul contDiffOn_const).prodMk
      (hx₀_smooth.comp (contDiffOn_fst.prodMk (contDiffOn_snd.mul contDiffOn_const))
        fun q hq ↦ ⟨hq.1, mul_nonneg hq.2.1 hT.le, mul_le_of_le_one_left hT.le hq.2.2⟩)
  have hcomp := hDF₀.comp hinner fun q hq ↦
    ⟨trivial, hx₀_mem_global q.1 hq.1 (q.2 * T)⟩
  have hG : ContDiffOn ℝ 1 G (V ×ˢ Icc 0 1) :=
    (((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.comp_contDiffOn hcomp).const_smul T
  have hS : UniqueDiffOn ℝ (V ×ˢ Icc (0 : ℝ) 1) :=
    hV.uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)
  have hG' := (contDiffOn_succ_iff_fderivWithin (n := (0 : WithTop ℕ∞)) hS).1 (by simpa using hG)
  have hDG_cont : ContinuousOn (fderivWithin ℝ G (V ×ˢ Icc 0 1)) (V ×ˢ Icc 0 1) :=
    contDiffOn_zero.1 hG'.2.2
  let Φ : P → C(Icc (0 : ℝ) 1, E →L[ℝ] E) := fun α ↦
    if hα : α ∈ V then
      ⟨fun s ↦ G (α, (s : ℝ)),
        (hG.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtypeVal)
          fun s ↦ ⟨hα, s.property⟩)⟩
    else 0
  have hΦ_eval : ∀ {α} (hα : α ∈ V) (s : Icc (0 : ℝ) 1), Φ α s = G (α, (s : ℝ)) := fun {α} hα s ↦ by
    dsimp only [Φ]
    rw [dite_eq_left_of_eq_true (eq_true hα)]
    rfl
  let K : P × Icc (0 : ℝ) 1 → P →L[ℝ] (E →L[ℝ] E) := fun q ↦
    (fderivWithin ℝ G (V ×ˢ Icc 0 1) (q.1, (q.2 : ℝ))).comp (ContinuousLinearMap.inl ℝ P ℝ)
  have hK_cont : ContinuousOn K (V ×ˢ univ) :=
    (((ContinuousLinearMap.compL ℝ P (P × ℝ) (E →L[ℝ] E)).flip
      (ContinuousLinearMap.inl ℝ P ℝ)).continuous.comp_continuousOn
        (hDG_cont.comp
          (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousOn
          fun q hq ↦ ⟨hq.1, q.2.property⟩))
  let D : P → C(Icc (0 : ℝ) 1, P →L[ℝ] (E →L[ℝ] E)) := fun α ↦
    if hα : α ∈ V then
      ⟨fun s ↦ K (α, s), hK_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun s ↦ ⟨hα, mem_univ s⟩⟩
    else 0
  have hD_eval : ∀ {α} (hα : α ∈ V) (s : Icc (0 : ℝ) 1), D α s = K (α, s) := fun {α} hα s ↦ by
    dsimp only [D]
    rw [dite_eq_left_of_eq_true (eq_true hα)]
    rfl
  have hD_cont : ContinuousOn D V := by
    intro α hα
    rw [ContinuousWithinAt, nhdsWithin_eq_nhds.2 (hV.mem_nhds hα)]
    refine (Metric.nhds_basis_ball.tendsto_iff
      (Metric.nhds_basis_closedBall (x := D α))).2 fun ε hε ↦ ?_
    have htube : ∀ᶠ α' in nhds α, ∀ s ∈ (univ : Set (Icc (0 : ℝ) 1)),
        ‖K (α', s) - K (α, s)‖ < ε / 2 :=
      isCompact_univ.eventually_forall_of_forall_eventually fun s _ ↦ by
        have hcat : ContinuousAt K (α, s) :=
          hK_cont.continuousAt ((hV.prod isOpen_univ).mem_nhds
            (⟨hα, mem_univ s⟩ : (α, s) ∈ V ×ˢ univ))
        have hcat₂ : ContinuousAt (fun q : P × Icc (0 : ℝ) 1 ↦ K q - K (α, q.2)) (α, s) :=
          hcat.sub ((hK_cont.comp_continuous (continuous_const.prodMk continuous_id)
            fun r ↦ ⟨hα, mem_univ r⟩).continuousAt.comp continuousAt_snd)
        exact hcat₂.norm.eventually (gt_mem_nhds (by simp [half_pos hε]))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.1
      (Filter.eventually_and.2 ⟨hV.mem_nhds hα, htube⟩)
    refine ⟨δ, hδ, fun α' hα'_ball ↦ ?_⟩
    have hα' := hδ_sub α' hα'_ball
    rw [Metric.mem_closedBall]
    refine (ContinuousMap.dist_le hε.le).2 fun s ↦ ?_
    rw [dist_eq_norm, hD_eval hα'.1 s, hD_eval hα s]
    exact (hα'.2 s (mem_univ s)).le.trans (half_le_self hε.le)
  have hΦ_deriv : ∀ α ∈ V, HasFDerivAt Φ
      ((ContinuousMap.applyContinuousLinearMap (D α)).comp
        (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1))) α := by
    intro α hα
    refine ContinuousMap.hasFDerivAt_of_apply ?_ ((hD_cont α hα).continuousAt (hV.mem_nhds hα))
    filter_upwards [hV.mem_nhds hα] with α' hα' s
    have hd_G : HasFDerivWithinAt G (fderivWithin ℝ G (V ×ˢ Icc 0 1) (α', (s : ℝ)))
        (V ×ˢ Icc 0 1) (α', (s : ℝ)) :=
      (hG'.1 (α', (s : ℝ)) ⟨hα', s.property⟩).hasFDerivWithinAt
    have h_inner : HasFDerivWithinAt (fun β : P ↦ (β, (s : ℝ)))
        (ContinuousLinearMap.inl ℝ P ℝ) V α' :=
      (hasFDerivWithinAt_id α' V).prodMk (hasFDerivWithinAt_const ((s : ℝ)) α' V)
    have hmaps : MapsTo (fun β : P ↦ (β, (s : ℝ))) V (V ×ˢ Icc 0 1) :=
      fun β hβ ↦ ⟨hβ, s.property⟩
    have hslice : HasFDerivAt (fun β ↦ G (β, (s : ℝ))) (K (α', s)) α' :=
      (hd_G.comp α' h_inner hmaps).hasFDerivAt (hV.mem_nhds hα')
    have heq_f : (fun β ↦ Φ β s) =ᶠ[nhds α'] fun β ↦ G (β, (s : ℝ)) := by
      filter_upwards [hV.mem_nhds hα'] with β hβ using hΦ_eval hβ s
    simpa [hD_eval hα' s] using hslice.congr_of_eventuallyEq heq_f
  have hΦ_c1 : ContDiffOn ℝ 1 Φ V := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun α hα ↦ (hΦ_deriv α hα).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    let B : (C(Icc (0 : ℝ) 1, P) →L[ℝ] C(Icc (0 : ℝ) 1, E →L[ℝ] E)) →L[ℝ]
        (P →L[ℝ] C(Icc (0 : ℝ) 1, E →L[ℝ] E)) :=
      (ContinuousLinearMap.compL ℝ P (C(Icc (0 : ℝ) 1, P))
        (C(Icc (0 : ℝ) 1, E →L[ℝ] E))).flip
          (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1))
    exact ((B.comp (ContinuousMap.applyContinuousLinearMap (K := Icc (0 : ℝ) 1) (𝕜 := ℝ)
      (E := P) (F := E →L[ℝ] E))).continuous.comp_continuousOn hD_cont).congr
        fun α hα ↦ (hΦ_deriv α hα).fderiv
  have h_comp : ContDiffOn ℝ 1 (fun α ↦
      TauCeti.dysonSeries (-(fun r ↦ Φ α (projIcc 0 1 zero_le_one r))) 1) V :=
    (contDiff_dysonSeries_neg_unit (E := E)).of_le (by simp) |>.comp_contDiffOn hΦ_c1
  refine h_comp.congr fun α hα ↦ ?_
  have hDF₀_cont : ContinuousOn (fderiv ℝ F₀) (univ ×ˢ U) :=
    (hF₀.fderiv_of_isOpen (isOpen_univ.prod hU) (m := 0) (by simp)).continuousOn
  have h_gl_cont : Continuous fun τ ↦ fderiv ℝ (fun x ↦ F₀ (τ, x)) (x₀ α τ) := by
    have hpt : ∀ τ : ℝ, fderiv ℝ (fun x ↦ F₀ (τ, x)) (x₀ α τ) =
        (fderiv ℝ F₀ (τ, x₀ α τ)).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun τ ↦ by
      have hd : DifferentiableAt ℝ F₀ (τ, x₀ α τ) :=
        (hF₀.contDiffAt ((isOpen_univ.prod hU).mem_nhds
          ⟨trivial, hx₀_mem_global α hα τ⟩)).differentiableAt (by simp)
      exact (hd.hasFDerivAt.comp (x₀ α τ)
        ((hasFDerivAt_const τ (x₀ α τ)).prodMk (hasFDerivAt_id _))).fderiv
    simp_rw [hpt]
    exact ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp
        (hDF₀_cont.comp_continuous (continuous_id.prodMk (hx₀_cont_global α hα))
          fun τ ↦ ⟨trivial, hx₀_mem_global α hα τ⟩)
  let M : ℝ → E →L[ℝ] E := fun τ ↦
    fderiv ℝ (fun x ↦ F₀ ((projIcc 0 T hT.le τ : ℝ), x)) (x₀ α (projIcc 0 T hT.le τ))
  have hM_cont : Continuous M :=
    h_gl_cont.comp (continuous_subtypeVal.comp continuous_projIcc)
  have hM_speed_cont : Continuous fun r ↦ T • M (r * T) :=
    Continuous.const_smul (hM_cont.comp (continuous_id.mul continuous_const)) T
  have heq_on : EqOn (-(fun r ↦ Φ α (projIcc 0 1 zero_le_one r)))
      (-(fun r ↦ T • M (r * T))) (uIcc 0 1) := by
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    have hrT : r * T ∈ Icc 0 T := ⟨mul_nonneg hr.1 hT.le, mul_le_of_le_one_left hT.le hr.2⟩
    simp only [Pi.neg_apply, neg_inj, projIcc_of_mem zero_le_one hr]
    rw [hΦ_eval hα ⟨r, hr⟩]
    have hd : DifferentiableAt ℝ F₀ (r * T, x₀ α (r * T)) :=
      (hF₀.contDiffAt ((isOpen_univ.prod hU).mem_nhds
        ⟨trivial, hx₀_mem_global α hα (r * T)⟩)).differentiableAt (by simp)
    have hf := (hd.hasFDerivAt.comp (x₀ α (r * T))
      ((hasFDerivAt_const (r * T) (x₀ α (r * T))).prodMk (hasFDerivAt_id _))).fderiv
    change T • ((fderiv ℝ F₀ (r * T, x₀ α (r * T))).comp (ContinuousLinearMap.inr ℝ ℝ E)) =
      T • fderiv ℝ (fun x ↦ F₀ (projIcc 0 T hT.le (r * T), x))
        (x₀ α (projIcc 0 T hT.le (r * T)))
    rw [projIcc_of_mem hT.le hrT]
    change T • ((fderiv ℝ F₀ (r * T, x₀ α (r * T))).comp (ContinuousLinearMap.inr ℝ ℝ E)) =
      T • fderiv ℝ (F₀ ∘ Prod.mk (r * T)) (x₀ α (r * T))
    rw [hf]
    rfl
  rw [TauCeti.dysonSeries_congr heq_on]
  have hrescale :
      TauCeti.dysonSeries (-(fun r ↦ T • M (r * T))) 1 = TauCeti.dysonSeries (-M) T := by
    let g : ℝ → E →L[ℝ] E := fun r ↦ TauCeti.dysonSeries (-M) (r * T)
    have hg_deriv : ∀ r, HasDerivAt g (g r * (-(T • M (r * T)))) r := fun r ↦ by
      have hd := (TauCeti.hasDerivAt_dysonSeries hM_cont.neg (r * T)).scomp r
        ((hasDerivAt_id r).mul_const T)
      exact hd.congr_deriv (by
        change (1 * T) • (g r * (-M (r * T))) = g r * (-(T • M (r * T)))
        simp)
    simpa [g] using (TauCeti.eq_mul_dysonSeries hM_speed_cont.neg hg_deriv 1).symm
  rw [hrescale, variationalPropagatorInv_def]
  exact TauCeti.dysonSeries_congr fun τ hτ ↦ by
    rw [uIcc_of_le hT.le] at hτ
    simp [M, projIcc_of_mem hT.le hτ]

end FlowAndPoincare

end ParametricPerturbedFlow

end PaperLib.Dynamics
