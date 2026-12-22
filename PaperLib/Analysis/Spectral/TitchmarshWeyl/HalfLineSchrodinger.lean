/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Spectral.TitchmarshWeyl.Fundamental
public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Distribution.TestFunction.Lp

import PaperLib.Analysis.StokesOseenExterior.NormalFourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.LinearAlgebra.LinearPMap.CommonDomain
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Minimal 1D Schrödinger Operator on the Half-Line $(0, \infty)$

Constructs the minimal 1D Schrödinger operator $T_0 = -\frac{d^2}{dx^2} + V(x)$ on smooth
compactly supported test functions $\mathcal{D}((0, \infty), \mathbb{C}) \subset L^2((0, \infty))$
for any measurable real potential $V \in L^2_{\mathrm{loc}}((0, \infty))$, proves density and
formal self-adjointness of $T_0$, and characterizes the deficiency subspaces
$\ker(T_0^* - \lambda I)$ in terms of Carathéodory $L^2((0, \infty))$ solutions of
$-v'' + V v = \lambda v$.

## Main declarations

* `TitchmarshWeyl.posHalfLine`, `TitchmarshWeyl.posHalfLineTestSubmodule`,
  `TitchmarshWeyl.dense_posHalfLineTestSubmodule`: complex test-function domain on
  $(0, \infty)$ and its dense embedding in $L^2((0, \infty); \mathbb{C})$.
* `TitchmarshWeyl.locallyIntegrableOn_of_sq`,
  `TitchmarshWeyl.memLp_posHalfLineSchrodingerApply`,
  `TitchmarshWeyl.posHalfLineSchrodingerOp`,
  `TitchmarshWeyl.posHalfLineSchrodingerOp_domain`,
  `TitchmarshWeyl.dense_posHalfLineSchrodingerOp_domain`,
  `TitchmarshWeyl.isFormalAdjoint_posHalfLineSchrodingerOp`: minimal Schrödinger operator
  $T_0 = -\partial_x^2 + V$ on $\mathcal{D}((0, \infty), \mathbb{C})$, dense domain, and symmetry.
* `TitchmarshWeyl.isSchrodingerSolOn_of_mem_deficiencySubspace`,
  `TitchmarshWeyl.mem_deficiencySubspace_of_isSchrodingerSolOn`: exact identification of the
  deficiency subspaces $\ker(T_0^* - \lambda I)$ with $L^2((0, \infty))$ Carathéodory solutions.

## References

* Eugenio Pozzoli, *Quantum confinement in $\alpha$-Grushin planes*, arXiv:2101.04412 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv LinearPMap SchwartzMap
  Topology

namespace TitchmarshWeyl

/-! ### 1. Test Functions on $(0, \infty)$ and $L^2((0, \infty); \mathbb{C})$ Embedding -/

section TestSpace

/-- The open positive half-line `(0, ∞)` as an element of `TopologicalSpace.Opens ℝ`. -/
def posHalfLine : Opens ℝ :=
  ⟨Ioi (0 : ℝ), isOpen_Ioi⟩

/-- Definitional unfolding of `TitchmarshWeyl.posHalfLine`. -/
theorem posHalfLine_def : posHalfLine = ⟨Ioi (0 : ℝ), isOpen_Ioi⟩ := by rfl

@[simp]
theorem posHalfLine_coe : (posHalfLine : Set ℝ) = Ioi (0 : ℝ) := by rfl

/-- Membership characterization for `TitchmarshWeyl.posHalfLine`. -/
theorem mem_posHalfLine_iff (x : ℝ) : x ∈ posHalfLine ↔ 0 < x := Iff.rfl

/-- The complex submodule of `Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))` spanned by images of test
functions in `𝓓(posHalfLine, ℂ)`. -/
def posHalfLineTestSubmodule : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :=
  LinearMap.range
    (TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :
      𝓓(posHalfLine, ℂ) →L[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))).toLinearMap

/-- Definitional carrier characterization of `TitchmarshWeyl.posHalfLineTestSubmodule`. -/
theorem posHalfLineTestSubmodule_def :
    (posHalfLineTestSubmodule : Set (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) =
      Set.range (TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :
        𝓓(posHalfLine, ℂ) → Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :=
  LinearMap.coe_range _

@[simp]
theorem mem_posHalfLineTestSubmodule_iff (u : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    u ∈ posHalfLineTestSubmodule ↔
      ∃ φ : 𝓓(posHalfLine, ℂ),
        TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ = u :=
  LinearMap.mem_range

/-- `posHalfLineTestSubmodule` is dense in `Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))`. -/
theorem dense_posHalfLineTestSubmodule :
    Dense (posHalfLineTestSubmodule : Set (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) := by
  rw [posHalfLineTestSubmodule_def]
  have heq : (TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :
        𝓓(posHalfLine, ℂ) → Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) =
      (TestFunction.ambientToLp ℝ 2 (volume.restrict (Ioi (0 : ℝ))) :
        𝓓(posHalfLine, ℂ) → Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :=
    funext fun φ ↦ by rw [TestFunction.ambientToLp_apply, TestFunction.ambientToLp_apply]
  rw [heq]
  exact TestFunction.denseRange_ambientToLp_restrict (n := ⊤) (Ω := posHalfLine) (F := ℂ) (p := 2)
    (μ := volume) (by norm_num)

end TestSpace

/-! ### 2. Minimal 1D Schrödinger Operator on $C_c^\infty((0, \infty))$ -/

section MinimalOperator

private lemma exists_interval_subset_Ioi_of_tsupport {F : Type*} [Zero F] {f : ℝ → F}
    (hf_cs : HasCompactSupport f) (hf_sub : tsupport f ⊆ Ioi (0 : ℝ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport f ⊆ Ioo a b := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨t_min, ht_min, hmin⟩ := hf_cs.exists_isMinOn hne continuousOn_id
    obtain ⟨t_max, ht_max, hmax⟩ := hf_cs.exists_isMaxOn hne continuousOn_id
    have ht_min_pos : 0 < t_min := hf_sub ht_min
    have hmin_le : ∀ t ∈ tsupport f, t_min ≤ t := fun t ht ↦ hmin ht
    have hmax_ge : ∀ t ∈ tsupport f, t ≤ t_max := fun t ht ↦ hmax ht
    exact ⟨t_min / 2, t_max + 1, half_pos ht_min_pos,
      by linarith [hmin_le t_max ht_max],
      fun t ht ↦ ⟨by linarith [hmin_le t ht], by linarith [hmax_ge t ht]⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, 2, one_pos, by norm_num, by simp [hne]⟩

private lemma locallyIntegrableOn_of_sq_inner {V : ℝ → ℝ}
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume) :
    LocallyIntegrableOn V (Ioi (0 : ℝ)) volume := by
  intro x hx
  obtain ⟨U, hU_nhds, hU_int⟩ := hV x hx
  have hIoo_mem : Ioo (x / 2) (x + 1) ∈ 𝓝[Ioi (0 : ℝ)] x :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (half_lt_self hx) (by linarith))
  refine ⟨U ∩ Ioo (x / 2) (x + 1), inter_mem hU_nhds hIoo_mem, ?_⟩
  have hIoo_sub : U ∩ Ioo (x / 2) (x + 1) ⊆ Ioi (0 : ℝ) := fun t ht ↦
    lt_trans (half_pos hx) ht.2.1
  have hmeas : AEStronglyMeasurable V (volume.restrict (U ∩ Ioo (x / 2) (x + 1))) :=
    hVm.mono_measure (Measure.restrict_mono hIoo_sub le_rfl)
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (U ∩ Ioo (x / 2) (x + 1)) volume :=
    integrableOn_const (hs := (measure_mono inter_subset_right |>.trans_lt
      measure_Ioo_lt_top).ne)
  have hdom : IntegrableOn (fun t : ℝ ↦ 1 + V t ^ 2) (U ∩ Ioo (x / 2) (x + 1)) volume :=
    hconst.add (hU_int.mono_set inter_subset_left)
  refine hdom.mono' hmeas (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (V t), sq_nonneg (|V t| - 1)]

/-- Every measurable potential `V` whose square `V ^ 2` is locally integrable on `(0, ∞)` is itself
locally integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_of_sq {V : ℝ → ℝ}
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume) :
    LocallyIntegrableOn V (Ioi (0 : ℝ)) volume :=
  locallyIntegrableOn_of_sq_inner hVm hV

private lemma contDiff_deriv_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : 𝓓(posHalfLine, F)) : ContDiff ℝ (⊤ : ℕ∞) (deriv (φ : ℝ → F)) := by
  have heq : deriv (φ : ℝ → F) = fun x ↦ fderiv ℝ (φ : ℝ → F) x 1 := rfl
  rw [heq]
  exact (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_secondDeriv_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : 𝓓(posHalfLine, F)) : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (φ : ℝ → F))) := by
  have heq : deriv (deriv (φ : ℝ → F)) = fun x ↦ fderiv ℝ (deriv (φ : ℝ → F)) x 1 := rfl
  rw [heq]
  exact ((contDiff_deriv_test φ).fderiv_right (by simp)).clm_apply contDiff_const

private lemma hasCompactSupport_secondDeriv_test {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : 𝓓(posHalfLine, F)) :
    HasCompactSupport (deriv (deriv (φ : ℝ → F))) :=
  φ.hasCompactSupport.deriv.deriv

private lemma tsupport_secondDeriv_test_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : 𝓓(posHalfLine, F)) :
    tsupport (deriv (deriv (φ : ℝ → F))) ⊆ Ioi (0 : ℝ) :=
  tsupport_deriv_subset.trans (tsupport_deriv_subset.trans φ.tsupport_subset)

/-- For `φ : 𝓓(posHalfLine, ℂ)`, `x ↦ -φ''(x) + V(x) φ(x)` lies in
`L²(volume.restrict (Ioi (0 : ℝ)))`. -/
theorem memLp_posHalfLineSchrodingerApply {V : ℝ → ℝ}
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume)
    (φ : 𝓓(posHalfLine, ℂ)) :
    MemLp (fun x : ℝ ↦ -(deriv (deriv (φ : ℝ → ℂ)) x) + (V x : ℂ) * φ x)
      2 (volume.restrict (Ioi (0 : ℝ))) := by
  have h1 : MemLp (fun x : ℝ ↦ -(deriv (deriv (φ : ℝ → ℂ)) x))
      2 (volume.restrict (Ioi (0 : ℝ))) :=
    (contDiff_secondDeriv_test φ).continuous.neg.memLp_of_hasCompactSupport
      (hasCompactSupport_secondDeriv_test φ).neg
  have h2 : MemLp (fun x : ℝ ↦ (V x : ℂ) * φ x) 2 (volume.restrict (Ioi (0 : ℝ))) := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (V x : ℂ) * φ x)
        (volume.restrict (Ioi (0 : ℝ))) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hVm).mul
        φ.continuous.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    let K : Set ℝ := tsupport (φ : ℝ → ℂ)
    have hK_cpct : IsCompact K := φ.hasCompactSupport
    have hK_sub : K ⊆ Ioi (0 : ℝ) := φ.tsupport_subset
    obtain ⟨C, hC⟩ := hK_cpct.exists_bound_of_continuousOn φ.continuous.continuousOn
    have hVK : IntegrableOn (fun x : ℝ ↦ V x ^ 2) K volume :=
      hV.integrableOn_compact_subset hK_sub hK_cpct
    have hmul_int : IntegrableOn (fun x : ℝ ↦ C ^ 2 * V x ^ 2) K volume :=
      hVK.const_mul (C ^ 2)
    have hIoi_int : IntegrableOn (fun x : ℝ ↦ ‖(V x : ℂ) * φ x‖ ^ 2) (Ioi (0 : ℝ)) volume := by
      have hind : Integrable (K.indicator fun x : ℝ ↦ C ^ 2 * V x ^ 2) volume :=
        (integrable_indicator_iff hK_cpct.isClosed.measurableSet).mpr hmul_int
      refine (hind.mono_measure Measure.restrict_le_self).mono' (hmeas.norm.pow 2) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, mul_comm (C ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (hC x hx) 2) (sq_nonneg _)
      · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, indicator_of_notMem hx]
    exact hIoi_int
  exact h1.add h2

private lemma deriv_secondDeriv_add (φ₁ φ₂ : 𝓓(posHalfLine, ℂ)) (x : ℝ) :
    deriv (deriv ((φ₁ + φ₂ : 𝓓(posHalfLine, ℂ)) : ℝ → ℂ)) x =
      deriv (deriv (φ₁ : ℝ → ℂ)) x + deriv (deriv (φ₂ : ℝ → ℂ)) x := by
  have hd1 : deriv ((φ₁ + φ₂ : 𝓓(posHalfLine, ℂ)) : ℝ → ℂ) =
      fun t ↦ deriv (φ₁ : ℝ → ℂ) t + deriv (φ₂ : ℝ → ℂ) t := funext fun t ↦
    deriv_add (φ₁.contDiff.differentiable (by simp)).differentiableAt
      (φ₂.contDiff.differentiable (by simp)).differentiableAt
  rw [hd1]
  exact deriv_add ((contDiff_deriv_test φ₁).differentiable (by simp)).differentiableAt
    ((contDiff_deriv_test φ₂).differentiable (by simp)).differentiableAt

private lemma deriv_secondDeriv_smul (c : ℂ) (φ : 𝓓(posHalfLine, ℂ)) (x : ℝ) :
    deriv (deriv ((c • φ : 𝓓(posHalfLine, ℂ)) : ℝ → ℂ)) x = c * deriv (deriv (φ : ℝ → ℂ)) x := by
  have hd1 : deriv ((c • φ : 𝓓(posHalfLine, ℂ)) : ℝ → ℂ) =
      fun t ↦ c * deriv (φ : ℝ → ℂ) t := funext fun t ↦ by
    change deriv (fun s ↦ c * φ s) t = _
    exact deriv_const_mul c (φ.contDiff.differentiable (by simp)).differentiableAt
  rw [hd1]
  exact deriv_const_mul c ((contDiff_deriv_test φ).differentiable (by simp)).differentiableAt

private def posHalfLineSchrodingerLinear (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume) :
    𝓓(posHalfLine, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) where
  toFun φ :=
    (memLp_posHalfLineSchrodingerApply hVm hV φ).toLp
      (fun x ↦ -(deriv (deriv (φ : ℝ → ℂ)) x) + (V x : ℂ) * φ x)
  map_add' φ₁ φ₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_eq (funext fun x ↦ ?_))
    rw [deriv_secondDeriv_add, FunLike.coe_add]
    simp only [Pi.add_apply]
    ring
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (.of_eq (funext fun x ↦ ?_))
    rw [deriv_secondDeriv_smul, Pi.smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring

/-- The minimal 1D Schrödinger operator `T₀ = -d²/dx² + V(x)` on `C_c^∞((0, ∞))`, realized as a
`ℂ`-partial linear map on `Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))`. -/
def posHalfLineSchrodingerOp (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume) :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗ.[ℂ]
      Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :
    𝓓(posHalfLine, ℂ) →L[ℂ] Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))).toLinearMap.domainOperator
    (posHalfLineSchrodingerLinear V hVm hV)
    TestFunction.ambientToLp_restrict_injective

/-- The domain of `posHalfLineSchrodingerOp` equals `posHalfLineTestSubmodule`. -/
theorem posHalfLineSchrodingerOp_domain (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume) :
    (posHalfLineSchrodingerOp V hVm hV).domain = posHalfLineTestSubmodule :=
  LinearMap.domain_domainOperator _ _ _

/-- Domain membership characterization for `posHalfLineSchrodingerOp`. -/
theorem mem_posHalfLineSchrodingerOp_domain_iff (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume)
    (u : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    u ∈ (posHalfLineSchrodingerOp V hVm hV).domain ↔
      ∃ φ : 𝓓(posHalfLine, ℂ),
        TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ = u :=
  LinearMap.mem_domain_domainOperator_iff _ _ _

/-- Every test function `φ : 𝓓(posHalfLine, ℂ)` embeds into the domain of
`posHalfLineSchrodingerOp`. -/
theorem ambientToLp_mem_posHalfLineSchrodingerOp_domain (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume)
    (φ : 𝓓(posHalfLine, ℂ)) :
    TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ ∈
      (posHalfLineSchrodingerOp V hVm hV).domain :=
  LinearMap.apply_mem_domain_domainOperator _ _ _ φ

/-- Explicit action of `posHalfLineSchrodingerOp` on an embedded test function `φ`. -/
theorem posHalfLineSchrodingerOp_apply_ambientToLp (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume)
    (φ : 𝓓(posHalfLine, ℂ)) :
    posHalfLineSchrodingerOp V hVm hV
        ⟨TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ,
          ambientToLp_mem_posHalfLineSchrodingerOp_domain V hVm hV φ⟩ =
      (memLp_posHalfLineSchrodingerApply hVm hV φ).toLp
        (fun x ↦ -(deriv (deriv (φ : ℝ → ℂ)) x) + (V x : ℂ) * φ x) :=
  LinearMap.domainOperator_apply_mk _ _ _ φ _

/-- Almost-everywhere representative of `posHalfLineSchrodingerOp` applied to a test function `φ`.
-/
theorem posHalfLineSchrodingerOp_apply_ambientToLp_ae (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume)
    (φ : 𝓓(posHalfLine, ℂ)) :
    ⇑(posHalfLineSchrodingerOp V hVm hV
        ⟨TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ,
          ambientToLp_mem_posHalfLineSchrodingerOp_domain V hVm hV φ⟩)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x ↦ -(deriv (deriv (φ : ℝ → ℂ)) x) + (V x : ℂ) * φ x := by
  rw [posHalfLineSchrodingerOp_apply_ambientToLp]
  exact MemLp.coeFn_toLp _

/-- `posHalfLineSchrodingerOp` is densely defined in `Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))`. -/
theorem dense_posHalfLineSchrodingerOp_domain (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume) :
    Dense ((posHalfLineSchrodingerOp V hVm hV).domain :
      Set (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) := by
  rw [posHalfLineSchrodingerOp_domain]
  exact dense_posHalfLineTestSubmodule

private lemma intervalIntegral_conj_secondDeriv_mul (φ ψ : 𝓓(posHalfLine, ℂ))
    {a b : ℝ} (_hab : a ≤ b)
    (hφ_sub : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b)
    (hψ_sub : tsupport (ψ : ℝ → ℂ) ⊆ Ioo a b) :
    (∫ t in a..b, starRingEnd ℂ (deriv (deriv (φ : ℝ → ℂ)) t) * ψ t) =
      ∫ t in a..b, starRingEnd ℂ (φ t) * deriv (deriv (ψ : ℝ → ℂ)) t := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hφ_a : φ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl a (hφ_sub h).1
  have hφ_b : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl b (hφ_sub h).2
  have hψ_a : ψ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl a (hψ_sub h).1
  have hψ_b : ψ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl b (hψ_sub h).2
  have hφ'_a : deriv (φ : ℝ → ℂ) a = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl a (hφ_sub (tsupport_deriv_subset h)).1
  have hφ'_b : deriv (φ : ℝ → ℂ) b = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl b (hφ_sub (tsupport_deriv_subset h)).2
  have hψ'_a : deriv (ψ : ℝ → ℂ) a = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl a (hψ_sub (tsupport_deriv_subset h)).1
  have hψ'_b : deriv (ψ : ℝ → ℂ) b = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl b (hψ_sub (tsupport_deriv_subset h)).2
  have hφ_d : ∀ t : ℝ, HasDerivAt (fun s ↦ starRingEnd ℂ (φ s))
      (starRingEnd ℂ (deriv (φ : ℝ → ℂ) t)) t := fun t ↦
    L.hasFDerivAt.comp_hasDerivAt t
      (φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
  have hφ'_d : ∀ t : ℝ, HasDerivAt (fun s ↦ starRingEnd ℂ (deriv (φ : ℝ → ℂ) s))
      (starRingEnd ℂ (deriv (deriv (φ : ℝ → ℂ)) t)) t := fun t ↦
    L.hasFDerivAt.comp_hasDerivAt t
      ((contDiff_deriv_test φ).differentiable (by simp)).differentiableAt.hasDerivAt
  have hψ_d : ∀ t : ℝ, HasDerivAt (ψ : ℝ → ℂ) (deriv (ψ : ℝ → ℂ) t) t := fun t ↦
    (ψ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
  have hψ'_d : ∀ t : ℝ, HasDerivAt (deriv (ψ : ℝ → ℂ)) (deriv (deriv (ψ : ℝ → ℂ)) t) t :=
    fun t ↦ ((contDiff_deriv_test ψ).differentiable (by simp)).differentiableAt.hasDerivAt
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t ↦ starRingEnd ℂ (deriv (φ : ℝ → ℂ) t))
    (u' := fun t ↦ starRingEnd ℂ (deriv (deriv (φ : ℝ → ℂ)) t))
    (v := (ψ : ℝ → ℂ)) (v' := deriv (ψ : ℝ → ℂ))
    (fun t _ ↦ hφ'_d t) (fun t _ ↦ hψ_d t)
    ((Complex.continuous_conj.comp (contDiff_secondDeriv_test φ).continuous).intervalIntegrable a b)
    ((contDiff_deriv_test ψ).continuous.intervalIntegrable a b)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t ↦ starRingEnd ℂ (φ t))
    (u' := fun t ↦ starRingEnd ℂ (deriv (φ : ℝ → ℂ) t))
    (v := deriv (ψ : ℝ → ℂ)) (v' := deriv (deriv (ψ : ℝ → ℂ)))
    (fun t _ ↦ hφ_d t) (fun t _ ↦ hψ'_d t)
    ((Complex.continuous_conj.comp (contDiff_deriv_test φ).continuous).intervalIntegrable a b)
    ((contDiff_secondDeriv_test ψ).continuous.intervalIntegrable a b)
  rw [hφ'_b, hψ_b, hφ'_a, hψ_a, map_zero, zero_mul, sub_zero] at hibp1
  rw [hφ_b, hψ'_b, hφ_a, hψ'_a, map_zero, zero_mul, sub_zero] at hibp2
  linear_combination hibp1 - hibp2

/-- `posHalfLineSchrodingerOp` is formally self-adjoint (symmetric) on its domain. -/
theorem isFormalAdjoint_posHalfLineSchrodingerOp (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume) :
    (posHalfLineSchrodingerOp V hVm hV).IsFormalAdjoint
      (posHalfLineSchrodingerOp V hVm hV) := by
  intro x y
  obtain ⟨φ, hx⟩ := (mem_posHalfLineSchrodingerOp_domain_iff V hVm hV x.val).mp x.property
  obtain ⟨ψ, hy⟩ := (mem_posHalfLineSchrodingerOp_domain_iff V hVm hV y.val).mp y.property
  have hx_eq : x = ⟨TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ,
      ambientToLp_mem_posHalfLineSchrodingerOp_domain V hVm hV φ⟩ := Subtype.ext hx.symm
  have hy_eq : y = ⟨TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ψ,
      ambientToLp_mem_posHalfLineSchrodingerOp_domain V hVm hV ψ⟩ := Subtype.ext hy.symm
  rw [hx_eq, hy_eq, L2.inner_def, L2.inner_def]
  have hL : (fun t : ℝ ↦ ⟪(posHalfLineSchrodingerOp V hVm hV
        ⟨TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ,
          ambientToLp_mem_posHalfLineSchrodingerOp_domain V hVm hV φ⟩) t,
        (TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ψ) t⟫_ℂ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ -(starRingEnd ℂ (deriv (deriv (φ : ℝ → ℂ)) t) * ψ t) +
        starRingEnd ℂ (φ t) * ((V t : ℂ) * ψ t) := by
    filter_upwards [posHalfLineSchrodingerOp_apply_ambientToLp_ae V hVm hV φ,
      TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2) (ν := volume.restrict (Ioi (0 : ℝ))) ψ]
      with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, mul_comm (ψ t)]
    simp only [map_add, map_neg, map_mul, Complex.conj_ofReal]
    ring
  have hR : (fun t : ℝ ↦ ⟪(TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ) t,
        (posHalfLineSchrodingerOp V hVm hV
          ⟨TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ψ,
            ambientToLp_mem_posHalfLineSchrodingerOp_domain V hVm hV ψ⟩) t⟫_ℂ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ -(starRingEnd ℂ (φ t) * deriv (deriv (ψ : ℝ → ℂ)) t) +
        starRingEnd ℂ (φ t) * ((V t : ℂ) * ψ t) := by
    filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2)
        (ν := volume.restrict (Ioi (0 : ℝ))) φ,
      posHalfLineSchrodingerOp_apply_ambientToLp_ae V hVm hV ψ]
      with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, mul_comm _ (starRingEnd ℂ (φ t))]
    ring
  rw [integral_congr_ae hL, integral_congr_ae hR]
  have hV_loc : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume :=
    locallyIntegrableOn_of_sq hVm hV
  have hV_int : Integrable (fun t : ℝ ↦ starRingEnd ℂ (φ t) * ((V t : ℂ) * ψ t))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ starRingEnd ℂ (φ t) * ((V t : ℂ) * ψ t))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (Complex.continuous_conj.comp φ.continuous).aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hVm).mul
          ψ.continuous.aestronglyMeasurable)
    let K : Set ℝ := tsupport (ψ : ℝ → ℂ)
    have hK_cpct : IsCompact K := ψ.hasCompactSupport
    obtain ⟨Cφ, hCφ⟩ := hK_cpct.exists_bound_of_continuousOn φ.continuous.continuousOn
    obtain ⟨Cψ, hCψ⟩ := hK_cpct.exists_bound_of_continuousOn ψ.continuous.continuousOn
    have hVK : IntegrableOn V K volume :=
      hV_loc.integrableOn_compact_subset ψ.tsupport_subset hK_cpct
    have hdom : Integrable (K.indicator fun t : ℝ ↦ (Cφ * Cψ) * ‖V t‖) volume :=
      (integrable_indicator_iff hK_cpct.isClosed.measurableSet).mpr
        (hVK.norm.const_mul (Cφ * Cψ))
    refine (hdom.mono_measure Measure.restrict_le_self).mono' hmeas ?_
    filter_upwards with t
    by_cases ht : t ∈ K
    · rw [indicator_of_mem ht, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real]
      calc ‖φ t‖ * (‖V t‖ * ‖ψ t‖)
          = (‖φ t‖ * ‖ψ t‖) * ‖V t‖ := by ring
        _ ≤ (Cφ * Cψ) * ‖V t‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hCφ t ht) (hCψ t ht) (norm_nonneg _)
                ((norm_nonneg (φ t)).trans (hCφ t ht))) (norm_nonneg _)
    · have h0 : ψ t = 0 := image_eq_zero_of_notMem_tsupport ht
      rw [h0, mul_zero, mul_zero, norm_zero, indicator_of_notMem ht]
  obtain ⟨a₁, b₁, ha₁, hab₁, hφ_sub⟩ :=
    exists_interval_subset_Ioi_of_tsupport φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨a₂, b₂, ha₂, _, hψ_sub⟩ :=
    exists_interval_subset_Ioi_of_tsupport ψ.hasCompactSupport ψ.tsupport_subset
  let a := min a₁ a₂
  let b := max b₁ b₂
  have ha : 0 < a := lt_min ha₁ ha₂
  have hab : a ≤ b := (min_le_left a₁ a₂).trans (hab₁.le.trans (le_max_left b₁ b₂))
  have hφ_sub' : tsupport (φ : ℝ → ℂ) ⊆ Ioo a b := hφ_sub.trans fun t ht ↦
    ⟨lt_of_le_of_lt (min_le_left _ _) ht.1, lt_of_lt_of_le ht.2 (le_max_left _ _)⟩
  have hψ_sub' : tsupport (ψ : ℝ → ℂ) ⊆ Ioo a b := hψ_sub.trans fun t ht ↦
    ⟨lt_of_le_of_lt (min_le_right _ _) ht.1, lt_of_lt_of_le ht.2 (le_max_right _ _)⟩
  have hD₁_cs : HasCompactSupport
      (fun t : ℝ ↦ -(starRingEnd ℂ (deriv (deriv (φ : ℝ → ℂ)) t) * ψ t)) :=
    ((hasCompactSupport_secondDeriv_test φ).comp_left Complex.conjCLE.map_zero).mul_right.neg
  have hD₁_int : Integrable (fun t : ℝ ↦ -(starRingEnd ℂ (deriv (deriv (φ : ℝ → ℂ)) t) * ψ t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((Complex.continuous_conj.comp (contDiff_secondDeriv_test φ).continuous).mul
      ψ.continuous).neg.integrable_of_hasCompactSupport hD₁_cs).mono_measure
        Measure.restrict_le_self
  have hD₂_cs : HasCompactSupport
      (fun t : ℝ ↦ -(starRingEnd ℂ (φ t) * deriv (deriv (ψ : ℝ → ℂ)) t)) :=
    ((hasCompactSupport_secondDeriv_test ψ).mul_left).neg
  have hD₂_int : Integrable (fun t : ℝ ↦ -(starRingEnd ℂ (φ t) * deriv (deriv (ψ : ℝ → ℂ)) t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((Complex.continuous_conj.comp φ.continuous).mul
      (contDiff_secondDeriv_test ψ).continuous).neg.integrable_of_hasCompactSupport
        hD₂_cs).mono_measure Measure.restrict_le_self
  rw [integral_add hD₁_int hV_int, integral_add hD₂_int hV_int]
  congr 1
  have hsupp₁ : ∀ t ∉ Ioo a b, -(starRingEnd ℂ (deriv (deriv (φ : ℝ → ℂ)) t) * ψ t) = 0 := by
    intro t ht
    have hψ0 : ψ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hψ_sub' hm)
    simp [hψ0]
  have hsupp₂ : ∀ t ∉ Ioo a b, -(starRingEnd ℂ (φ t) * deriv (deriv (ψ : ℝ → ℂ)) t) = 0 := by
    intro t ht
    have hφ0 : φ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hφ_sub' hm)
    simp [hφ0]
  have hIoo_Ioi : Ioo a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_trans ha ht.1
  have hIoo_Ioc : Ioo a b ⊆ Ioc a b := Ioo_subset_Ioc_self
  have h1_eq : (∫ t in Ioi (0 : ℝ), -(starRingEnd ℂ (deriv (deriv (φ : ℝ → ℂ)) t) * ψ t)) =
      -(∫ t in a..b, starRingEnd ℂ (deriv (deriv (φ : ℝ → ℂ)) t) * ψ t) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht ↦ hsupp₁ t fun h ↦ ht (hIoo_Ioi h)),
      ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hab,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht ↦ hsupp₁ t fun h ↦ ht (hIoo_Ioc h))]
  have h2_eq : (∫ t in Ioi (0 : ℝ), -(starRingEnd ℂ (φ t) * deriv (deriv (ψ : ℝ → ℂ)) t)) =
      -(∫ t in a..b, starRingEnd ℂ (φ t) * deriv (deriv (ψ : ℝ → ℂ)) t) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht ↦ hsupp₂ t fun h ↦ ht (hIoo_Ioi h)),
      ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hab,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht ↦ hsupp₂ t fun h ↦ ht (hIoo_Ioc h))]
  rw [h1_eq, h2_eq, intervalIntegral_conj_secondDeriv_mul φ ψ hab hφ_sub' hψ_sub']

end MinimalOperator

/-! ### 3. Deficiency Subspace Characterization -/

section DeficiencyCharacterization

private lemma locallyIntegrableOn_potential_sub_mul {V : ℝ → ℝ}
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume)
    (lam : ℂ) (u : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    LocallyIntegrableOn (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) (Ioi (0 : ℝ)) volume := by
  intro x hx
  have hx0 : 0 < x := hx
  let r : ℝ := x / 2
  have hr : 0 < r := half_pos hx0
  let K : Set ℝ := Icc (x - r) (x + r)
  have hK_sub : K ⊆ Ioi (0 : ℝ) := fun t ht ↦ by
    have : 0 < x - r := by dsimp [r]; linarith [hx0]
    exact lt_of_lt_of_le this ht.1
  have hK_cpct : IsCompact K := isCompact_Icc
  have hV_K : IntegrableOn (fun t : ℝ ↦ V t ^ 2) K volume :=
    hV.integrableOn_compact_subset hK_sub hK_cpct
  have hVm_K : AEStronglyMeasurable V (volume.restrict K) :=
    hVm.mono_measure (Measure.restrict_mono hK_sub le_rfl)
  have hV_memLp : MemLp (fun t : ℝ ↦ (V t : ℂ)) 2 (volume.restrict K) := by
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hVm_K)).mpr ?_
    refine hV_K.congr_fun (fun t _ ↦ ?_) hK_cpct.measurableSet
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_cpct.measure_lt_top⟩
  have hlam_memLp : MemLp (fun _ : ℝ ↦ lam) 2 (volume.restrict K) := memLp_const lam
  have hu_memLp : MemLp (u : ℝ → ℂ) 2 (volume.restrict K) :=
    (Lp.memLp u).mono_measure (Measure.restrict_mono hK_sub le_rfl)
  have hK_int : IntegrableOn (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) K volume :=
    (hV_memLp.sub hlam_memLp).integrable_mul hu_memLp
  refine ⟨Ioo (x - r) (x + r), nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)),
    hK_int.mono_set Ioo_subset_Icc_self⟩

private lemma secondDeriv_postcomp_ofReal (φ : 𝓓(posHalfLine, ℝ)) (t : ℝ) :
    deriv (deriv ((TestFunction.postcompCLM Complex.ofRealCLM φ : 𝓓(posHalfLine, ℂ)) : ℝ → ℂ))
        t =
      Complex.ofReal (deriv (deriv (φ : ℝ → ℝ)) t) := by
  have hd1 : deriv ((TestFunction.postcompCLM Complex.ofRealCLM φ : 𝓓(posHalfLine, ℂ)) : ℝ → ℂ) =
      fun s ↦ Complex.ofReal (deriv (φ : ℝ → ℝ) s) := funext fun s ↦ by
    have h := (Complex.ofRealCLM.hasDerivAt (x := φ s)).scomp s
      (φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    simpa [Function.comp_def, Complex.real_smul, TestFunction.postcompCLM_apply] using h.deriv
  rw [hd1]
  have h2 := (Complex.ofRealCLM.hasDerivAt (x := deriv (φ : ℝ → ℝ) t)).scomp t
    ((contDiff_deriv_test φ).differentiable (by simp)).differentiableAt.hasDerivAt
  simpa [Function.comp_def, Complex.real_smul] using h2.deriv

private lemma integral_secondDeriv_realTest_mul_eq {V : ℝ → ℝ}
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume)
    {lam : ℂ} {u : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))}
    (hu : u ∈ (posHalfLineSchrodingerOp V hVm hV).deficiencySubspace lam)
    (φ : 𝓓(posHalfLine, ℝ)) :
    (∫ t : ℝ, Complex.ofReal (deriv (deriv (φ : ℝ → ℝ)) t) * u t) =
      ∫ t : ℝ, (φ t : ℂ) * (((V t : ℂ) - lam) * u t) := by
  let T := posHalfLineSchrodingerOp V hVm hV
  obtain ⟨hu_dom, hTu⟩ := (LinearPMap.mem_deficiencySubspace_iff_adjoint
    (dense_posHalfLineSchrodingerOp_domain V hVm hV)).mp hu
  let φC : 𝓓(posHalfLine, ℂ) := TestFunction.postcompCLM Complex.ofRealCLM φ
  let x : T.domain := ⟨TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φC,
    ambientToLp_mem_posHalfLineSchrodingerOp_domain V hVm hV φC⟩
  have hadj := LinearPMap.adjoint_isFormalAdjoint
    (dense_posHalfLineSchrodingerOp_domain V hVm hV) ⟨u, hu_dom⟩ x
  rw [hTu] at hadj
  have hconj := congrArg (starRingEnd ℂ) hadj
  rw [inner_conj_symm, inner_conj_symm, L2.inner_def, L2.inner_def] at hconj
  have hL : (fun t : ℝ ↦ ⟪(x.val : ℝ → ℂ) t, (lam • u) t⟫_ℂ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ (φ t : ℂ) * (lam * u t) := by
    filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2)
        (ν := volume.restrict (Ioi (0 : ℝ))) φC,
      Lp.coeFn_smul lam u] with t h1 h2
    rw [RCLike.inner_apply, mul_comm]
    change starRingEnd ℂ (x.val t) * (lam • u) t = _
    rw [show x.val = TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φC from rfl,
      h1, h2, Pi.smul_apply, smul_eq_mul]
    simp only [φC, TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply,
      Complex.conj_ofReal]
  have hR : (fun t : ℝ ↦ ⟪(T x) t, u t⟫_ℂ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ (-Complex.ofReal (deriv (deriv (φ : ℝ → ℝ)) t) + (V t : ℂ) * (φ t : ℂ)) * u t := by
    filter_upwards [posHalfLineSchrodingerOp_apply_ambientToLp_ae V hVm hV φC] with t ht
    rw [RCLike.inner_apply, mul_comm]
    change starRingEnd ℂ ((T x) t) * u t = _
    rw [show x = ⟨TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φC,
      ambientToLp_mem_posHalfLineSchrodingerOp_domain V hVm hV φC⟩ from rfl,
      ht, secondDeriv_postcomp_ofReal φ t]
    simp only [φC, TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply,
      map_add, map_neg, map_mul, Complex.conj_ofReal]
  rw [integral_congr_ae hL, integral_congr_ae hR] at hconj
  have hD_int : Integrable (fun t : ℝ ↦ Complex.ofReal (deriv (deriv (φ : ℝ → ℝ)) t) * u t)
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hφ''_L2 : MemLp (fun t : ℝ ↦ Complex.ofReal (deriv (deriv (φ : ℝ → ℝ)) t))
        2 (volume.restrict (Ioi (0 : ℝ))) :=
      (Complex.continuous_ofReal.comp
        (contDiff_secondDeriv_test φ).continuous).memLp_of_hasCompactSupport
        ((hasCompactSupport_secondDeriv_test φ).comp_left Complex.ofReal_zero)
    exact hφ''_L2.integrable_mul (Lp.memLp u)
  have hV_int : Integrable (fun t : ℝ ↦ (φ t : ℂ) * ((V t : ℂ) * u t))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hVφ_L2 : MemLp (fun t : ℝ ↦ (V t : ℂ) * (φ t : ℂ))
        2 (volume.restrict (Ioi (0 : ℝ))) :=
      ((memLp_posHalfLineSchrodingerApply hVm hV φC).add
        ((contDiff_secondDeriv_test φC).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_secondDeriv_test φC))).ae_eq
        (Eventually.of_forall fun t ↦ by
          simp only [Pi.add_apply, φC, TestFunction.postcompCLM_apply, Function.comp_apply,
            Complex.ofRealCLM_apply]
          ring)
    refine (hVφ_L2.integrable_mul (Lp.memLp u)).congr
      (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)
  have hlam_int : Integrable (fun t : ℝ ↦ (φ t : ℂ) * (lam * u t))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hφ_L2 : MemLp (fun t : ℝ ↦ (φ t : ℂ) * lam) 2 (volume.restrict (Ioi (0 : ℝ))) :=
      ((Complex.continuous_ofReal.comp φ.continuous).mul
        continuous_const).memLp_of_hasCompactSupport
        ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)
    exact (hφ_L2.integrable_mul (Lp.memLp u)).congr
      (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)
  have hdiff_eq : (∫ t in Ioi (0 : ℝ), Complex.ofReal (deriv (deriv (φ : ℝ → ℝ)) t) * u t) =
      ∫ t in Ioi (0 : ℝ), (φ t : ℂ) * (((V t : ℂ) - lam) * u t) := by
    have hsum : (fun t : ℝ ↦
          (-Complex.ofReal (deriv (deriv (φ : ℝ → ℝ)) t) + (V t : ℂ) * (φ t : ℂ)) * u t) =
        fun t ↦ -(Complex.ofReal (deriv (deriv (φ : ℝ → ℝ)) t) * u t) +
          (φ t : ℂ) * ((V t : ℂ) * u t) := funext fun t ↦ by ring
    have hsub : (fun t : ℝ ↦ (φ t : ℂ) * (((V t : ℂ) - lam) * u t)) =
        fun t ↦ (φ t : ℂ) * ((V t : ℂ) * u t) - (φ t : ℂ) * (lam * u t) := funext fun t ↦ by ring
    rw [hsum, integral_add
        (f := fun t ↦ -(Complex.ofReal (deriv (deriv (φ : ℝ → ℝ)) t) * u t))
        (g := fun t ↦ (φ t : ℂ) * ((V t : ℂ) * u t)) hD_int.neg hV_int,
      integral_neg (f := fun t ↦ Complex.ofReal (deriv (deriv (φ : ℝ → ℝ)) t) * u t)] at hconj
    rw [hsub, integral_sub
        (f := fun t ↦ (φ t : ℂ) * ((V t : ℂ) * u t))
        (g := fun t ↦ (φ t : ℂ) * (lam * u t)) hV_int hlam_int]
    linear_combination hconj
  have hcompl1 : ∀ t ∉ Ioi (0 : ℝ), Complex.ofReal (deriv (deriv (φ : ℝ → ℝ)) t) * u t = 0 := by
    intro t ht
    have h0 : deriv (deriv (φ : ℝ → ℝ)) t = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ ht (tsupport_secondDeriv_test_subset φ hm)
    simp [h0]
  have hcompl2 : ∀ t ∉ Ioi (0 : ℝ), (φ t : ℂ) * (((V t : ℂ) - lam) * u t) = 0 := by
    intro t ht
    have h0 : φ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (φ.tsupport_subset hm)
    simp [h0]
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hcompl2] at hdiff_eq

/-- Every vector in the deficiency subspace `ker(T₀† - lam I)` has a Carathéodory representative
solving `-v'' + V v = lam * v` on `(0, ∞)`. -/
theorem isSchrodingerSolOn_of_mem_deficiencySubspace {V : ℝ → ℝ}
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume)
    {lam : ℂ} {u : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))}
    (hu : u ∈ (posHalfLineSchrodingerOp V hVm hV).deficiencySubspace lam) :
    ∃ v v' : ℝ → ℂ, IsSchrodingerSolOn V lam v v' (Ioi (0 : ℝ)) ∧
      (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] v := by
  let g : ℝ → ℂ := fun t ↦ ((V t : ℂ) - lam) * u t
  have hg_loc : LocallyIntegrableOn g (Ioi (0 : ℝ)) volume :=
    locallyIntegrableOn_potential_sub_mul hVm hV lam u
  have huIcc_Ioi : ∀ {t : ℝ}, t ∈ Ioi (0 : ℝ) → Set.uIcc (1 : ℝ) t ⊆ Ioi (0 : ℝ) :=
    fun {t} ht s hs ↦ by
      rcases le_total 1 t with h1t | ht1
      · rw [Set.uIcc_of_le h1t] at hs; exact mem_Ioi.2 (by linarith [hs.1])
      · rw [Set.uIcc_of_ge ht1] at hs; exact mem_Ioi.2 (by linarith [hs.1, ht.out])
  let G₁ : ℝ → ℂ := fun t ↦ ∫ r in (1 : ℝ)..t, g r
  let G₂ : ℝ → ℂ := fun t ↦ ∫ s in (1 : ℝ)..t, G₁ s
  have hG₁_cont : ContinuousOn G₁ (Ioi (0 : ℝ)) := by
    intro t ht
    let a := min (t / 2) (1 / 2)
    let b := max (t + 1) 2
    have ha0 : 0 < a := lt_min (half_pos ht) (by norm_num)
    have ha1 : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have h1b : 1 ≤ b := le_trans (by norm_num) (le_max_right _ _)
    have hab : a ≤ b := le_trans ha1 h1b
    have hg_ab : IntegrableOn g (Icc a b) volume :=
      (hg_loc.mono_set (fun s (hs : s ∈ Icc a b) ↦ lt_of_lt_of_le ha0 hs.1)).integrableOn_isCompact
        isCompact_Icc
    have hint_ab : IntervalIntegrable g volume a b :=
      (hg_ab.mono_set (by rw [Set.uIcc_of_le hab])).intervalIntegrable
    have hcont := intervalIntegral.continuousOn_primitive_interval' hint_ab
      (a := (1 : ℝ)) (by rw [Set.uIcc_of_le hab]; exact ⟨ha1, h1b⟩)
    rw [Set.uIcc_of_le hab] at hcont
    exact (hcont.continuousAt (Icc_mem_nhds
      (lt_of_le_of_lt (min_le_left _ _) (by linarith [ht.out]))
      (lt_of_lt_of_le (by linarith) (le_max_left _ _)))).continuousWithinAt
  have hG₂_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G₂ (G₁ t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hG₁_cont.mono (huIcc_Ioi ht)).intervalIntegrable)
      (hG₁_cont.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hG₁_cont.continuousAt (isOpen_Ioi.mem_nhds ht))
  have hG₂_cont : ContinuousOn G₂ (Ioi (0 : ℝ)) := fun t ht ↦
    (hG₂_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨η₁, hη₁_supp, hη₁_nn, hη₁_int⟩ :=
    TestFunction.exists_nonneg_integral_eq_one (n := ⊤) (Ω := posHalfLine) (μ := volume)
      isOpen_Ioo ⟨3 / 2, by norm_num, by norm_num⟩
      (fun t ht ↦ lt_trans (by norm_num) ht.1 : Ioo (1 : ℝ) 2 ⊆ posHalfLine)
  obtain ⟨η₂, hη₂_supp, hη₂_nn, hη₂_int⟩ :=
    TestFunction.exists_nonneg_integral_eq_one (n := ⊤) (Ω := posHalfLine) (μ := volume)
      isOpen_Ioo ⟨5 / 2, by norm_num, by norm_num⟩
      (fun t ht ↦ lt_trans (by norm_num) ht.1 : Ioo (2 : ℝ) 3 ⊆ posHalfLine)
  let μ₁ : ℝ := ∫ t : ℝ, t * η₁ t
  let μ₂ : ℝ := ∫ t : ℝ, t * η₂ t
  have hμ_lt : μ₁ < μ₂ := by
    have hbound_mean : ∀ (η : 𝓓(posHalfLine, ℝ)) (c : ℝ) (hnn : ∀ t, 0 ≤ η t)
        (hint1 : ∫ t : ℝ, η t = 1),
        (tsupport (η : ℝ → ℝ) ⊆ Ioo (c - 1) c → ∫ t : ℝ, t * η t < c) ∧
        (tsupport (η : ℝ → ℝ) ⊆ Ioo c (c + 1) → c < ∫ t : ℝ, t * η t) := by
      intro η c hnn hint1
      have h1 : Integrable (fun t : ℝ ↦ t * η t) volume :=
        (continuous_id.mul η.contDiff.continuous).integrable_of_hasCompactSupport
          η.hasCompactSupport.mul_left
      have h2 : Integrable (fun t : ℝ ↦ c * η t) volume :=
        (η.contDiff.continuous.integrable_of_hasCompactSupport η.hasCompactSupport).const_mul c
      have hex : ∃ t₀, η t₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have : (1 : ℝ) = 0 := by rw [← hint1]; simp [hall]
        norm_num at this
      obtain ⟨t₀, ht₀⟩ := hex
      refine ⟨fun hsupp ↦ ?_, fun hsupp ↦ ?_⟩
      · have hpos : 0 < ∫ t : ℝ, (c - t) * η t :=
          MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := t₀)
            ((continuous_const.sub continuous_id).mul η.contDiff.continuous)
            ((h2.sub h1).congr (Eventually.of_forall fun t ↦ by dsimp only [Pi.sub_apply]; ring))
            (fun t ↦ by
              by_cases ht : η t = 0
              · simp [ht]
              · exact mul_nonneg (by linarith [(hsupp (subset_tsupport _ ht)).2]) (hnn t))
            (mul_ne_zero (by linarith [(hsupp (subset_tsupport _ ht₀)).2]) ht₀)
        have hsub : ∫ t : ℝ, (c - t) * η t = c - ∫ t : ℝ, t * η t := by
          rw [show (fun t : ℝ ↦ (c - t) * η t) = fun t ↦ c * η t - t * η t from
            funext fun t ↦ by ring, integral_sub h2 h1, integral_const_mul, hint1, mul_one]
        linarith
      · have hpos : 0 < ∫ t : ℝ, (t - c) * η t :=
          MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := t₀)
            ((continuous_id.sub continuous_const).mul η.contDiff.continuous)
            ((h1.sub h2).congr (Eventually.of_forall fun t ↦ by dsimp only [Pi.sub_apply]; ring))
            (fun t ↦ by
              by_cases ht : η t = 0
              · simp [ht]
              · exact mul_nonneg (by linarith [(hsupp (subset_tsupport _ ht)).1]) (hnn t))
            (mul_ne_zero (by linarith [(hsupp (subset_tsupport _ ht₀)).1]) ht₀)
        have hsub : ∫ t : ℝ, (t - c) * η t = (∫ t : ℝ, t * η t) - c := by
          rw [show (fun t : ℝ ↦ (t - c) * η t) = fun t ↦ t * η t - c * η t from
            funext fun t ↦ by ring, integral_sub h1 h2, integral_const_mul, hint1, mul_one]
        linarith
    have h1 : μ₁ < 2 := (hbound_mean η₁ 2 hη₁_nn hη₁_int).1 (by norm_num; exact hη₁_supp)
    have h2 : 2 < μ₂ := (hbound_mean η₂ 2 hη₂_nn hη₂_int).2 (by norm_num; exact hη₂_supp)
    linarith
  have hμ_ne : ((μ₂ - μ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hμ_lt.ne')
  let w : ℝ → ℂ := fun t ↦ (u : ℝ → ℂ) t - G₂ t
  have hu_loc : LocallyIntegrableOn (u : ℝ → ℂ) (Ioi (0 : ℝ)) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp u).locallyIntegrable one_le_two)
  have hw_loc : LocallyIntegrableOn w (Ioi (0 : ℝ)) volume :=
    hu_loc.sub (hG₂_cont.locallyIntegrableOn measurableSet_Ioi)
  let W₁ : ℂ := ∫ t : ℝ, (η₁ t : ℂ) * w t
  let W₂ : ℂ := ∫ t : ℝ, (η₂ t : ℂ) * w t
  let A : ℂ := (W₂ - W₁) / ((μ₂ - μ₁ : ℝ) : ℂ)
  let B : ℂ := ((μ₂ : ℂ) * W₁ - (μ₁ : ℂ) * W₂) / ((μ₂ - μ₁ : ℝ) : ℂ)
  let v : ℝ → ℂ := fun t ↦ G₂ t + A * (t : ℂ) + B
  let v' : ℝ → ℂ := fun t ↦ G₁ t + A
  have hv_ae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] v := by
    let F : ℝ → ℂ := fun t ↦ w t - A * (t : ℂ) - B
    have hF_loc : LocallyIntegrableOn F (Ioi (0 : ℝ)) volume :=
      (hw_loc.sub ((continuous_const.mul Complex.continuous_ofReal).continuousOn.locallyIntegrableOn
        measurableSet_Ioi)).sub (continuousOn_const.locallyIntegrableOn measurableSet_Ioi)
    have hF_ae : ∀ᵐ t ∂volume, t ∈ Ioi (0 : ℝ) → F t = 0 := by
      refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hF_loc ?_
      intro f hf_cd hf_cs hf_supp
      let φ : 𝓓(posHalfLine, ℝ) := ⟨f, hf_cd, hf_cs, hf_supp⟩
      let Iφ0 : ℝ := ∫ t : ℝ, φ t
      let Iφ1 : ℝ := ∫ t : ℝ, t * φ t
      let c₁ : ℝ := (μ₂ * Iφ0 - Iφ1) / (μ₂ - μ₁)
      let c₂ : ℝ := (Iφ1 - μ₁ * Iφ0) / (μ₂ - μ₁)
      let hfun : 𝓓(posHalfLine, ℝ) := φ - c₁ • η₁ - c₂ • η₂
      have hφ0_int : Integrable (fun t : ℝ ↦ φ t) volume :=
        φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      have hφ1_int : Integrable (fun t : ℝ ↦ t * φ t) volume :=
        (continuous_id.mul φ.contDiff.continuous).integrable_of_hasCompactSupport
          φ.hasCompactSupport.mul_left
      have hη₁_0 : Integrable (fun t : ℝ ↦ η₁ t) volume :=
        η₁.contDiff.continuous.integrable_of_hasCompactSupport η₁.hasCompactSupport
      have hη₂_0 : Integrable (fun t : ℝ ↦ η₂ t) volume :=
        η₂.contDiff.continuous.integrable_of_hasCompactSupport η₂.hasCompactSupport
      have hη₁_1 : Integrable (fun t : ℝ ↦ t * η₁ t) volume :=
        (continuous_id.mul η₁.contDiff.continuous).integrable_of_hasCompactSupport
          η₁.hasCompactSupport.mul_left
      have hη₂_1 : Integrable (fun t : ℝ ↦ t * η₂ t) volume :=
        (continuous_id.mul η₂.contDiff.continuous).integrable_of_hasCompactSupport
          η₂.hasCompactSupport.mul_left
      have hh0 : ∫ t : ℝ, hfun t = 0 := by
        have hsub1 : Integrable (fun t : ℝ ↦ φ t - c₁ * η₁ t) volume :=
          hφ0_int.sub (hη₁_0.const_mul c₁)
        have heq : (fun t : ℝ ↦ hfun t) = fun t ↦ (φ t - c₁ * η₁ t) - c₂ * η₂ t :=
          funext fun t ↦ by simp [hfun]
        rw [heq, integral_sub hsub1 (hη₂_0.const_mul c₂),
          integral_sub hφ0_int (hη₁_0.const_mul c₁), integral_const_mul, integral_const_mul,
          hη₁_int, hη₂_int]
        have hne : μ₂ - μ₁ ≠ 0 := sub_ne_zero.2 hμ_lt.ne'
        simp only [c₁, c₂, Iφ0]
        field_simp [hne]; ring
      have hh1 : ∫ t : ℝ, t * hfun t = 0 := by
        have hsub1 : Integrable (fun t : ℝ ↦ t * φ t - c₁ * (t * η₁ t)) volume :=
          hφ1_int.sub (hη₁_1.const_mul c₁)
        have heq : (fun t : ℝ ↦ t * hfun t) =
            fun t ↦ (t * φ t - c₁ * (t * η₁ t)) - c₂ * (t * η₂ t) :=
          funext fun t ↦ by simp [hfun]; ring
        rw [heq, integral_sub hsub1 (hη₂_1.const_mul c₂),
          integral_sub hφ1_int (hη₁_1.const_mul c₁), integral_const_mul, integral_const_mul]
        change Iφ1 - c₁ * μ₁ - c₂ * μ₂ = 0
        have hne : μ₂ - μ₁ ≠ 0 := sub_ne_zero.2 hμ_lt.ne'
        simp only [c₁, c₂]
        field_simp [hne]; ring
      obtain ⟨ψ, hψ_supp, hψ_cs, hψ_eq⟩ :=
        TauCeti.PDE.exists_doubleAntideriv_testFunction hh0 hh1
      let ψ_test : 𝓓(posHalfLine, ℝ) := ⟨ψ, ψ.smooth _, hψ_cs, hψ_supp⟩
      have hd1_eq : ∀ t : ℝ, (∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) t = deriv (ψ : ℝ → ℝ) t := fun t ↦ by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
          ψ.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
        simp
      have hd2_eq : ∀ t : ℝ, (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t =
          deriv (deriv (ψ_test : ℝ → ℝ)) t := fun t ↦ by
        have h1 : (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} ψ) : 𝓢(ℝ, ℝ)) t =
            deriv ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)) : ℝ → ℝ) t := by
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
            ((∂_{(1 : ℝ)} ψ : 𝓢(ℝ, ℝ)).differentiableAt).hasDerivAt.hasFDerivAt.fderiv]
          simp
        rw [h1]
        exact congrArg (fun fn ↦ deriv fn t) (funext hd1_eq)
      have hu_ibp := integral_secondDeriv_realTest_mul_eq hVm hV hu ψ_test
      have hG₂_ibp := TauCeti.PDE.integral_secondDeriv_mul_doubleAntideriv hg_loc ψ hψ_supp hψ_cs
      have hw_hfun : ∫ t : ℝ, (hfun t : ℂ) * w t = 0 := by
        have hu_int_h : Integrable (fun t : ℝ ↦ (hfun t : ℂ) * (u : ℝ → ℂ) t) volume := by
          have hcomp : ∀ t : ℝ, (hfun t : ℂ) * (u : ℝ → ℂ) t =
              (tsupport (hfun : ℝ → ℝ)).indicator (fun s ↦ (hfun s : ℂ) * (u : ℝ → ℂ) s) t :=
            fun t ↦ by
              by_cases ht : t ∈ tsupport (hfun : ℝ → ℝ)
              · simp [ht]
              · simp [ht, image_eq_zero_of_notMem_tsupport ht]
          rw [funext hcomp, integrable_indicator_iff hfun.hasCompactSupport.isClosed.measurableSet]
          exact (hu_loc.integrableOn_compact_subset hfun.tsupport_subset
            hfun.hasCompactSupport).continuousOn_mul
              (Complex.continuous_ofReal.comp hfun.continuous).continuousOn hfun.hasCompactSupport
        have hG₂_int_h : Integrable (fun t : ℝ ↦ (hfun t : ℂ) * G₂ t) volume := by
          have hcomp : ∀ t : ℝ, (hfun t : ℂ) * G₂ t =
              (tsupport (hfun : ℝ → ℝ)).indicator (fun s ↦ (hfun s : ℂ) * G₂ s) t :=
            fun t ↦ by
              by_cases ht : t ∈ tsupport (hfun : ℝ → ℝ)
              · simp [ht]
              · simp [ht, image_eq_zero_of_notMem_tsupport ht]
          rw [funext hcomp, integrable_indicator_iff hfun.hasCompactSupport.isClosed.measurableSet]
          exact ContinuousOn.integrableOn_compact hfun.hasCompactSupport
            ((Complex.continuous_ofReal.comp hfun.continuous).continuousOn.mul
              (hG₂_cont.mono hfun.tsupport_subset))
        have hw_split : (fun t : ℝ ↦ (hfun t : ℂ) * w t) =
            fun t ↦ (hfun t : ℂ) * (u : ℝ → ℂ) t - (hfun t : ℂ) * G₂ t :=
          funext fun t ↦ by dsimp [w]; ring
        rw [hw_split, integral_sub hu_int_h hG₂_int_h]
        have hu_h : ∫ t : ℝ, (hfun t : ℂ) * (u : ℝ → ℂ) t = ∫ t : ℝ, (ψ t : ℂ) * g t := by
          refine (integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans hu_ibp
          congr 2; exact (hψ_eq t).symm.trans (hd2_eq t)
        have hG₂_h : ∫ t : ℝ, (hfun t : ℂ) * G₂ t = ∫ t : ℝ, (ψ t : ℂ) * g t := by
          refine (integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans hG₂_ibp
          congr 2; exact (hψ_eq t).symm
        rw [hu_h, hG₂_h, sub_self]
      have hint_w : ∀ (χ : 𝓓(posHalfLine, ℝ)), Integrable (fun t : ℝ ↦ (χ t : ℂ) * w t) volume :=
        fun χ ↦ by
          have hcomp : ∀ t : ℝ, (χ t : ℂ) * w t =
              (tsupport (χ : ℝ → ℝ)).indicator (fun s ↦ (χ s : ℂ) * w s) t := fun t ↦ by
            by_cases ht : t ∈ tsupport (χ : ℝ → ℝ)
            · simp [ht]
            · simp [ht, image_eq_zero_of_notMem_tsupport ht]
          rw [funext hcomp, integrable_indicator_iff χ.hasCompactSupport.isClosed.measurableSet]
          exact (hw_loc.integrableOn_compact_subset χ.tsupport_subset
            χ.hasCompactSupport).continuousOn_mul
              (Complex.continuous_ofReal.comp χ.continuous).continuousOn χ.hasCompactSupport
      have hφ_w := hint_w φ
      have hη₁_w := hint_w η₁
      have hη₂_w := hint_w η₂
      have hsub_w : Integrable (fun t : ℝ ↦ (φ t : ℂ) * w t - (c₁ : ℂ) * ((η₁ t : ℂ) * w t))
          volume := hφ_w.sub (hη₁_w.const_mul (c₁ : ℂ))
      have hlin_w : (fun t : ℝ ↦ (hfun t : ℂ) * w t) =
          fun t ↦ ((φ t : ℂ) * w t - (c₁ : ℂ) * ((η₁ t : ℂ) * w t)) -
            (c₂ : ℂ) * ((η₂ t : ℂ) * w t) := funext fun t ↦ by simp [hfun]; ring
      rw [hlin_w, integral_sub hsub_w (hη₂_w.const_mul (c₂ : ℂ)),
        integral_sub hφ_w (hη₁_w.const_mul (c₁ : ℂ)), integral_const_mul,
        integral_const_mul] at hw_hfun
      have hφ_1c : Integrable (fun t : ℝ ↦ (φ t : ℂ) * (A * (t : ℂ))) volume := by
        have h := (Complex.ofRealCLM.integrable_comp hφ1_int).const_mul A
        exact h.congr (Eventually.of_forall fun t ↦ by
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]; ring)
      have hφ_0c : Integrable (fun t : ℝ ↦ (φ t : ℂ) * B) volume := by
        have h := (Complex.ofRealCLM.integrable_comp hφ0_int).const_mul B
        exact h.congr (Eventually.of_forall fun t ↦ by simp only [Complex.ofRealCLM_apply]; ring)
      have hsmul_eq : (fun t : ℝ ↦ f t • F t) =
          fun t ↦ ((φ t : ℂ) * w t - (φ t : ℂ) * (A * (t : ℂ))) - (φ t : ℂ) * B :=
        funext fun t ↦ by
          rw [Complex.real_smul]
          have hφt : φ t = f t := rfl
          simp only [F, hφt]
          ring
      rw [hsmul_eq, integral_sub (f := fun t ↦ (φ t : ℂ) * w t - (φ t : ℂ) * (A * (t : ℂ)))
          (g := fun t ↦ (φ t : ℂ) * B) (hφ_w.sub hφ_1c) hφ_0c,
        integral_sub (f := fun t ↦ (φ t : ℂ) * w t)
          (g := fun t ↦ (φ t : ℂ) * (A * (t : ℂ))) hφ_w hφ_1c]
      have heq1 : ∫ t : ℝ, (φ t : ℂ) * (A * (t : ℂ)) = A * (Iφ1 : ℂ) := by
        have : (fun t : ℝ ↦ (φ t : ℂ) * (A * (t : ℂ))) = fun t ↦ A * ((t * φ t : ℝ) : ℂ) :=
          funext fun t ↦ by push_cast; ring
        rw [this, integral_const_mul, integral_complex_ofReal]
      have heq0 : ∫ t : ℝ, (φ t : ℂ) * B = B * (Iφ0 : ℂ) := by
        have : (fun t : ℝ ↦ (φ t : ℂ) * B) = fun t ↦ B * (φ t : ℂ) :=
          funext fun t ↦ mul_comm _ _
        rw [this, integral_const_mul, integral_complex_ofReal]
      rw [heq1, heq0]
      change (∫ t : ℝ, (φ t : ℂ) * w t) - (c₁ : ℂ) * W₁ - (c₂ : ℂ) * W₂ = 0 at hw_hfun
      simp only [A, B, c₁, c₂] at hw_hfun ⊢
      push_cast at hw_hfun ⊢
      have hμ_ne' : (μ₂ : ℂ) - (μ₁ : ℂ) ≠ 0 := by simpa using hμ_ne
      have h1 : ((∫ t : ℝ, (φ t : ℂ) * w t) -
            ((μ₂ : ℂ) * Iφ0 - Iφ1) / ((μ₂ : ℂ) - μ₁) * W₁ -
            ((Iφ1 : ℂ) - μ₁ * Iφ0) / ((μ₂ : ℂ) - μ₁) * W₂) * ((μ₂ : ℂ) - μ₁) = 0 := by
        rw [hw_hfun, zero_mul]
      have hd1 : ((μ₂ : ℂ) * Iφ0 - Iφ1) / ((μ₂ : ℂ) - μ₁) * W₁ * ((μ₂ : ℂ) - μ₁) =
          ((μ₂ : ℂ) * Iφ0 - Iφ1) * W₁ := by field_simp [hμ_ne']
      have hd2 : ((Iφ1 : ℂ) - μ₁ * Iφ0) / ((μ₂ : ℂ) - μ₁) * W₂ * ((μ₂ : ℂ) - μ₁) =
          ((Iφ1 : ℂ) - μ₁ * Iφ0) * W₂ := by field_simp [hμ_ne']
      have hd3 : (W₂ - W₁) / ((μ₂ : ℂ) - μ₁) * Iφ1 * ((μ₂ : ℂ) - μ₁) =
          (W₂ - W₁) * Iφ1 := by field_simp [hμ_ne']
      have hd4 : ((μ₂ : ℂ) * W₁ - μ₁ * W₂) / ((μ₂ : ℂ) - μ₁) * Iφ0 * ((μ₂ : ℂ) - μ₁) =
          ((μ₂ : ℂ) * W₁ - μ₁ * W₂) * Iφ0 := by field_simp [hμ_ne']
      have h2 : ((∫ t : ℝ, (φ t : ℂ) * w t) - (W₂ - W₁) / ((μ₂ : ℂ) - μ₁) * Iφ1 -
            ((μ₂ : ℂ) * W₁ - μ₁ * W₂) / ((μ₂ : ℂ) - μ₁) * Iφ0) * ((μ₂ : ℂ) - μ₁) = 0 := by
        linear_combination h1 + hd1 + hd2 - hd3 - hd4
      exact (mul_eq_zero.mp h2).resolve_right hμ_ne'
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mpr hF_ae] with t ht
    have h0 : F t = 0 := ht
    dsimp [F, w, v] at h0 ⊢
    linear_combination h0
  refine ⟨v, v', ?_, hv_ae⟩
  rw [isSchrodingerSolOn_iff]
  refine ⟨hG₁_cont.add continuousOn_const, fun x hx ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · have hd_lin : HasDerivAt (fun s : ℝ ↦ A * (s : ℂ)) A x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul A
    exact (((hG₂_deriv x hx).add hd_lin).add_const B).hasDerivWithinAt
  · have hIcc_sub : Icc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha ht.1
    have hIoc_sub : Ioc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_trans ha ht.1
    have hg_Icc : IntegrableOn g (Icc a b) volume :=
      hg_loc.integrableOn_compact_subset hIcc_sub isCompact_Icc
    have hg_ii : IntervalIntegrable g volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg_Icc
    have hae_ab : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioc a b)] v :=
      ae_restrict_of_ae_restrict_of_subset hIoc_sub hv_ae
    have hg_eq : (fun t : ℝ ↦ ((V t : ℂ) - lam) * v t) =ᵐ[volume.restrict (uIoc a b)] g := by
      rw [uIoc_of_le hab]
      filter_upwards [hae_ab] with t ht
      dsimp [g]; rw [ht]
    have hv_ii : IntervalIntegrable (fun t : ℝ ↦ ((V t : ℂ) - lam) * v t) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine hg_ii.1.congr ?_
      rw [uIoc_of_le hab] at hg_eq
      exact hg_eq.symm
    refine ⟨hv_ii, ?_⟩
    have hG₁_diff : G₁ b - G₁ a = ∫ t in a..b, g t :=
      intervalIntegral.integral_interval_sub_left
        (hg_loc.integrableOn_compact_subset (huIcc_Ioi hb) isCompact_uIcc |>.intervalIntegrable)
        (hg_loc.integrableOn_compact_subset (huIcc_Ioi ha) isCompact_uIcc |>.intervalIntegrable)
    have hint_eq : (∫ t in a..b, ((V t : ℂ) - lam) * v t) = ∫ t in a..b, g t :=
      intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hg_eq)
    rw [hint_eq]
    simpa only [v', add_sub_add_right_eq_sub] using hG₁_diff

private lemma ac_and_ae_deriv_of_sol {V : ℝ → ℝ} {lam : ℂ} {u u' : ℝ → ℂ} {a b : ℝ}
    (hu : IsSchrodingerSolOn V lam u u' (Ioi (0 : ℝ))) (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval u a b ∧ AbsolutelyContinuousOnInterval u' a b ∧
      (∀ᵐ t, t ∈ uIoc a b → HasDerivAt u (u' t) t) ∧
      (∀ᵐ t, t ∈ uIoc a b → HasDerivAt u' (((V t : ℂ) - lam) * u t) t) := by
  have hS : Icc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha ht.1
  have huIcc : uIcc a b ⊆ Ioi (0 : ℝ) := uIcc_of_le hab ▸ hS
  have hu_d : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t := fun t ht ↦
    hu.hasDerivAt_of_mem_nhds
      (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) (Ioo_subset_Icc_self.trans hS))
  have hu_ac := ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
    (hu.continuousOn.mono huIcc) countable_empty
    (fun t ht ↦ hu_d t (by simpa [min_eq_left hab, max_eq_right hab] using ht.1))
    (hu.continuousOn_deriv.mono huIcc).intervalIntegrable
  have hg_int : IntegrableOn (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (hu.intervalIntegrable_of_le (hS (left_mem_Icc.mpr hab)) (hS (right_mem_Icc.mpr hab)) hab)
  obtain ⟨hu'_ac, hu'_ae⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      hg_int).mpr fun t ht ↦ eq_add_of_sub_eq'
        (hu.deriv_sub_eq_integral_of_le (hS (left_mem_Icc.mpr hab)) (hS ht) ht.1)
  have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  refine ⟨hu_ac, hu'_ac, ?_, ?_⟩
  · filter_upwards [hne_b] with t htb ht
    rw [uIoc_of_le hab] at ht; exact hu_d t ⟨ht.1, ht.2.lt_of_ne htb⟩
  · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu'_ae] with t ht hmem
    exact ht (uIcc_of_le hab ▸ uIoc_subset_uIcc hmem)

/-- Every Carathéodory solution `(v, v')` of `-v'' + V v = lam * v` on `(0, ∞)` with
`v ∈ L²((0, ∞))` belongs to the deficiency subspace `ker(T₀† - lam I)`. -/
theorem mem_deficiencySubspace_of_isSchrodingerSolOn {V : ℝ → ℝ}
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume)
    {lam : ℂ} {v v' : ℝ → ℂ}
    (hv : IsSchrodingerSolOn V lam v v' (Ioi (0 : ℝ)))
    (hv_Lp : MemLp v 2 (volume.restrict (Ioi (0 : ℝ)))) :
    hv_Lp.toLp v ∈ (posHalfLineSchrodingerOp V hVm hV).deficiencySubspace lam := by
  let T := posHalfLineSchrodingerOp V hVm hV
  rw [LinearPMap.mem_deficiencySubspace_iff]
  intro x
  obtain ⟨φ, hx⟩ := (mem_posHalfLineSchrodingerOp_domain_iff V hVm hV x.val).mp x.property
  have hx_eq : x = ⟨TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ,
      ambientToLp_mem_posHalfLineSchrodingerOp_domain V hVm hV φ⟩ := Subtype.ext hx.symm
  rw [hx_eq, L2.inner_def]
  have hae : (fun t : ℝ ↦ ⟪(hv_Lp.toLp v) t,
        ((starRingEnd ℂ lam) •
          TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ -
          T ⟨TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ,
            ambientToLp_mem_posHalfLineSchrodingerOp_domain V hVm hV φ⟩) t⟫_ℂ)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ starRingEnd ℂ (v t) * deriv (deriv (φ : ℝ → ℂ)) t -
        starRingEnd ℂ (((V t : ℂ) - lam) * v t) * φ t := by
    have hsub := Lp.coeFn_sub
      ((starRingEnd ℂ lam) • TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ)
      (T ⟨TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ,
        ambientToLp_mem_posHalfLineSchrodingerOp_domain V hVm hV φ⟩)
    have hsmul := Lp.coeFn_smul (starRingEnd ℂ lam)
      (TestFunction.ambientToLp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) φ)
    filter_upwards [hv_Lp.coeFn_toLp, hsub, hsmul,
      TestFunction.coeFn_ambientToLp (𝕜 := ℂ) (p := 2) (ν := volume.restrict (Ioi (0 : ℝ))) φ,
      posHalfLineSchrodingerOp_apply_ambientToLp_ae V hVm hV φ]
      with t hvt hsub_t hsmul_t hφt hTt
    rw [RCLike.inner_apply, mul_comm, hvt, hsub_t, Pi.sub_apply, hsmul_t, Pi.smul_apply,
      smul_eq_mul, hφt, hTt]
    simp only [map_mul, map_sub, Complex.conj_ofReal]
    ring
  rw [integral_congr_ae hae]
  obtain ⟨a, b, ha0, hab, hφ_sub⟩ :=
    exists_interval_subset_Ioi_of_tsupport φ.hasCompactSupport φ.tsupport_subset
  have hIoo_Ioi : Ioo a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_trans ha0 ht.1
  have hIoo_Ioc : Ioo a b ⊆ Ioc a b := Ioo_subset_Ioc_self
  have hzero : ∀ t ∉ Ioo a b, starRingEnd ℂ (v t) * deriv (deriv (φ : ℝ → ℂ)) t -
      starRingEnd ℂ (((V t : ℂ) - lam) * v t) * φ t = 0 := fun t ht ↦ by
    have h1 : deriv (deriv (φ : ℝ → ℂ)) t = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        ht (hφ_sub (tsupport_deriv_subset (tsupport_deriv_subset hm)))
    have h2 : φ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hφ_sub hm)
    rw [h1, h2, mul_zero, mul_zero, sub_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      fun t ht ↦ hzero t fun hm ↦ ht (hIoo_Ioi hm),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) fun t ht ↦
      hzero t fun hm ↦ ht (hIoo_Ioc hm),
    ← intervalIntegral.integral_of_le hab.le]
  obtain ⟨hvc_ac, hvc'_ac, hvc_d, hvc'_d⟩ := ac_and_ae_deriv_of_sol hv.conj ha0 hab.le
  have hφ_ac : AbsolutelyContinuousOnInterval (φ : ℝ → ℂ) a b :=
    ((φ.contDiff.of_le (by simp)).contDiffOn).absolutelyContinuousOnInterval
  have hφ'_ac : AbsolutelyContinuousOnInterval (deriv (φ : ℝ → ℂ)) a b :=
    (((contDiff_deriv_test φ).of_le (by simp)).contDiffOn).absolutelyContinuousOnInterval
  have hφ_d : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (φ : ℝ → ℂ) (deriv (φ : ℝ → ℂ) t) t :=
    Eventually.of_forall fun t _ ↦
      (φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
  have hφ'_d : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (deriv (φ : ℝ → ℂ)) (deriv (deriv (φ : ℝ → ℂ)) t) t :=
    Eventually.of_forall fun t _ ↦
      ((contDiff_deriv_test φ).differentiable (by simp)).differentiableAt.hasDerivAt
  have hibp1 := hvc_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hφ'_ac hvc_d hφ'_d
  have hibp2 := hvc'_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hφ_ac hvc'_d hφ_d
  have hφ_a : φ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl a (hφ_sub h).1
  have hφ_b : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl b (hφ_sub h).2
  have hφ'_a : deriv (φ : ℝ → ℂ) a = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl a (hφ_sub (tsupport_deriv_subset h)).1
  have hφ'_b : deriv (φ : ℝ → ℂ) b = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl b (hφ_sub (tsupport_deriv_subset h)).2
  rw [hφ'_b, hφ'_a, mul_zero, mul_zero, sub_zero] at hibp1
  rw [hφ_b, hφ_a, mul_zero, mul_zero, sub_zero] at hibp2
  have hV_conj : (fun t : ℝ ↦ ((V t : ℂ) - starRingEnd ℂ lam) * starRingEnd ℂ (v t) * φ t) =
      fun t ↦ starRingEnd ℂ (((V t : ℂ) - lam) * v t) * φ t := funext fun t ↦ by
    simp only [map_mul, map_sub, Complex.conj_ofReal]
  rw [hV_conj] at hibp2
  have hIcc : Icc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha0 ht.1
  have hhi1 : IntervalIntegrable (fun t : ℝ ↦ starRingEnd ℂ (v t) * deriv (deriv (φ : ℝ → ℂ)) t)
      volume a b :=
    (((Complex.continuous_conj.comp_continuousOn (hv.continuousOn.mono hIcc)).mul
      (contDiff_secondDeriv_test φ).continuous.continuousOn).mono
        (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have hhi2 : IntervalIntegrable
      (fun t : ℝ ↦ starRingEnd ℂ (((V t : ℂ) - lam) * v t) * φ t) volume a b := by
    have hci := (hv.conj.intervalIntegrable_of_le (hIcc (left_mem_Icc.mpr hab.le))
      (hIcc (right_mem_Icc.mpr hab.le)) hab.le).mul_continuousOn φ.continuous.continuousOn
    exact ⟨hci.1.congr_fun (fun t _ ↦ by simp [map_mul, map_sub, Complex.conj_ofReal])
        measurableSet_Ioc,
      hci.2.congr_fun (fun t _ ↦ by simp [map_mul, map_sub, Complex.conj_ofReal])
        measurableSet_Ioc⟩
  rw [intervalIntegral.integral_sub hhi1 hhi2]
  linear_combination hibp1 - hibp2

end DeficiencyCharacterization

end TitchmarshWeyl

end

