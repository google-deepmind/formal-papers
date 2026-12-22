module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Fredholm.SemiFredholm
public import PaperLib.Analysis.GeneralizedFrame.Shift
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.DerivedSet
public import TauCeti.Analysis.Normed.Module.Dual.Adjoint

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Transpose
import TauCeti.Analysis.LocallyConvex.Transpose
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Quotient
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp

/-!
# Single-Valued Extension Property, Transpose Duality, and Semi-Fredholm Index Bounds

Local and global single-valued extension property (SVEP) for bounded linear operators on complex
normed and Banach spaces, Banach-transpose semi-Fredholm duality, Aiena's finite-descent
spectral characterizations, semi-Fredholm extended-index bounds under primal and dual SVEP, and
concrete unilateral-shift witnesses on $\ell^2(\mathbb{N}; \mathbb{C})$ and
$\ell^2(\mathbb{N} \times \mathbb{N}; \mathbb{C})$.

## Main declarations

* `ContinuousLinearMap.HasSVEPAt`, `ContinuousLinearMap.HasSVEP`,
  `ContinuousLinearMap.svepDefectSet`
* `ContinuousLinearMap.hasSVEPAt_iff_differentiableOn`,
  `ContinuousLinearMap.isOpen_setOf_hasSVEPAt`, `ContinuousLinearMap.isClosed_svepDefectSet`,
  `ContinuousLinearMap.hasSVEPAt_of_not_accPt_spectrum`,
  `ContinuousLinearMap.hasSVEPAt_of_isGeneralizedDrazinInvertible`,
  `ContinuousLinearMap.hasSVEPAt_of_isDrazinInvertible`,
  `ContinuousLinearMap.svepDefectSet_subset_drazinSpectrum`, `ContinuousLinearMap.HasSVEPAt.conj`
* `ContinuousLinearMap.IsUpperSemiFredholm.precomp_iff`,
  `ContinuousLinearMap.HasClosedFiniteCoker.precomp_iff`,
  `ContinuousLinearMap.IsFredholm.precomp_iff`, `ContinuousLinearMap.extendedIndex_precomp`,
  `ContinuousLinearMap.IsWeyl.precomp_iff`
* `ContinuousLinearMap.HasFiniteDescent.hasSVEPAt_iff_hasFiniteAscent`,
  `ContinuousLinearMap.HasFiniteDescent.hasSVEPAt_tfae`
* `ContinuousLinearMap.IsUpperSemiFredholm.extendedIndex_le_zero_of_hasSVEPAt`,
  `ContinuousLinearMap.HasClosedFiniteCoker.extendedIndex_le_zero_of_hasSVEPAt`,
  `ContinuousLinearMap.IsUpperSemiFredholm.zero_le_extendedIndex_of_hasSVEPAt_precomp`,
  `ContinuousLinearMap.HasClosedFiniteCoker.zero_le_extendedIndex_of_hasSVEPAt_precomp`

## References

* Zhang Shifang, Zhong Huaijie, Wu Junde, *Spectra of Upper-triangular Operator Matrix*,
  arXiv:0906.5055 (2009) (source licensed under CC BY 3.0).
-/

open Filter Set Submodule Module.End Metric
open scoped Topology ENNReal InnerProductSpace Pointwise

namespace ContinuousLinearMap

public noncomputable section

/-! ### 1. SVEP Definitions and Basic Properties -/

section BasicSVEP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Local (neighborhood) single-valued extension property (SVEP) at $z_0 \in \mathbb{C}$: there
exists $r > 0$ such that for every open $V \subseteq B(z_0, r)$ and every analytic
$f \colon V \to E$ satisfying $(T - \mu I) f(\mu) = 0$ on $V$, one has $f \equiv 0$ on $V$.

This formalizes neighborhood SVEP (the complement of the analytic residuum $\mathfrak{S}(T)$, so
the SVEP locus is open); it is in general stronger than pointwise SVEP on disks centered at
$z_0$, though equivalent globally and on semi-Fredholm or finite-descent regions. -/
def HasSVEPAt (T : E →L[ℂ] E) (z₀ : ℂ) : Prop :=
  ∃ r > 0, ∀ V : Set ℂ, IsOpen V → V ⊆ Metric.ball z₀ r →
    ∀ f : ℂ → E, AnalyticOnNhd ℂ f V →
      (∀ μ ∈ V, (T - μ • ContinuousLinearMap.id ℂ E) (f μ) = 0) →
      ∀ μ ∈ V, f μ = 0

/-- Definitional unfolding of `ContinuousLinearMap.HasSVEPAt`. -/
theorem hasSVEPAt_def (T : E →L[ℂ] E) (z₀ : ℂ) :
    T.HasSVEPAt z₀ =
      (∃ r > 0, ∀ V : Set ℂ, IsOpen V → V ⊆ Metric.ball z₀ r →
        ∀ f : ℂ → E, AnalyticOnNhd ℂ f V →
          (∀ μ ∈ V, (T - μ • ContinuousLinearMap.id ℂ E) (f μ) = 0) →
          ∀ μ ∈ V, f μ = 0) :=
  (rfl)

/-- Characterization of `ContinuousLinearMap.HasSVEPAt`. -/
theorem hasSVEPAt_iff {T : E →L[ℂ] E} {z₀ : ℂ} :
    T.HasSVEPAt z₀ ↔
      ∃ r > 0, ∀ V : Set ℂ, IsOpen V → V ⊆ Metric.ball z₀ r →
        ∀ f : ℂ → E, AnalyticOnNhd ℂ f V →
          (∀ μ ∈ V, (T - μ • ContinuousLinearMap.id ℂ E) (f μ) = 0) →
          ∀ μ ∈ V, f μ = 0 :=
  Iff.rfl

/-- Global single-valued extension property: $T$ has SVEP at every $z_0 \in \mathbb{C}$. -/
def HasSVEP (T : E →L[ℂ] E) : Prop := ∀ z₀ : ℂ, T.HasSVEPAt z₀

/-- Definitional unfolding of `ContinuousLinearMap.HasSVEP`. -/
theorem hasSVEP_def (T : E →L[ℂ] E) : T.HasSVEP = ∀ z₀ : ℂ, T.HasSVEPAt z₀ := (rfl)

/-- Characterization of `ContinuousLinearMap.HasSVEP`. -/
theorem hasSVEP_iff {T : E →L[ℂ] E} : T.HasSVEP ↔ ∀ z₀ : ℂ, T.HasSVEPAt z₀ :=
  Iff.rfl

/-- The SVEP defect set
$\mathfrak{S}(T) = \{z_0 \in \mathbb{C} \mid \neg\, T.\mathrm{HasSVEPAt}(z_0)\}$. -/
def svepDefectSet (T : E →L[ℂ] E) : Set ℂ := {z₀ : ℂ | ¬ T.HasSVEPAt z₀}

/-- Definitional unfolding of `ContinuousLinearMap.svepDefectSet`. -/
theorem svepDefectSet_def (T : E →L[ℂ] E) : T.svepDefectSet = {z₀ : ℂ | ¬ T.HasSVEPAt z₀} :=
  (rfl)

/-- Membership characterization for `ContinuousLinearMap.svepDefectSet`. -/
@[simp, grind =] theorem mem_svepDefectSet_iff {T : E →L[ℂ] E} {z₀ : ℂ} :
    z₀ ∈ T.svepDefectSet ↔ ¬ T.HasSVEPAt z₀ :=
  Iff.rfl

/-- `T` has global SVEP if and only if its SVEP defect set is empty. -/
theorem hasSVEP_iff_svepDefectSet_eq_empty (T : E →L[ℂ] E) :
    T.HasSVEP ↔ T.svepDefectSet = ∅ := by
  simp only [hasSVEP_iff, svepDefectSet_def, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq,
    not_not]

/-- On a complex Banach space, `HasSVEPAt` may be tested using complex differentiability on open
subsets instead of `AnalyticOnNhd`. -/
theorem hasSVEPAt_iff_differentiableOn [CompleteSpace E] {T : E →L[ℂ] E} {z₀ : ℂ} :
    T.HasSVEPAt z₀ ↔
      ∃ r > 0, ∀ V : Set ℂ, IsOpen V → V ⊆ Metric.ball z₀ r →
        ∀ f : ℂ → E, DifferentiableOn ℂ f V →
          (∀ μ ∈ V, (T - μ • ContinuousLinearMap.id ℂ E) (f μ) = 0) →
          ∀ μ ∈ V, f μ = 0 := by
  rw [hasSVEPAt_iff]
  constructor <;> rintro ⟨r, hr, h⟩ <;> refine ⟨r, hr, fun V hV hsub f hf hker μ hμ ↦ ?_⟩
  · exact h V hV hsub f ((Complex.analyticOnNhd_iff_differentiableOn hV).mpr hf) hker μ hμ
  · exact h V hV hsub f ((Complex.analyticOnNhd_iff_differentiableOn hV).mp hf) hker μ hμ

/-- The locus where `T` has SVEP is open in $\mathbb{C}$. -/
theorem isOpen_setOf_hasSVEPAt (T : E →L[ℂ] E) : IsOpen {z₀ : ℂ | T.HasSVEPAt z₀} := by
  rw [Metric.isOpen_iff]; rintro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := hasSVEPAt_iff.mp hz₀
  refine ⟨r, hr, fun z₁ hz₁ ↦ hasSVEPAt_iff.mpr
    ⟨r - dist z₁ z₀, sub_pos.mpr (Metric.mem_ball.mp hz₁), fun V hV hVsub f hf hker μ hμ ↦ ?_⟩⟩
  refine hball V hV (fun w hw ↦ Metric.mem_ball.mpr ?_) f hf hker μ hμ
  exact (dist_triangle w z₁ z₀).trans_lt (by linarith [Metric.mem_ball.mp (hVsub hw)])

/-- The SVEP defect set $\mathfrak{S}(T)$ is closed in $\mathbb{C}$. -/
theorem isClosed_svepDefectSet (T : E →L[ℂ] E) : IsClosed T.svepDefectSet := by
  rw [svepDefectSet_def]; exact (isOpen_setOf_hasSVEPAt T).isClosed_compl

/-- If $\ker(T - \mu I) = \bot$ on a punctured neighborhood of $z_0$, then `T` has SVEP at
$z_0$. -/
theorem hasSVEPAt_of_eventually_ker_eq_bot {T : E →L[ℂ] E} {z₀ : ℂ}
    (hker : ∀ᶠ μ in 𝓝[≠] z₀, (T - μ • ContinuousLinearMap.id ℂ E).ker = ⊥) :
    T.HasSVEPAt z₀ := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hker
  obtain ⟨r, hr, hball⟩ := hker
  refine hasSVEPAt_iff.mpr ⟨r, hr, fun V hV hVsub f hf hfker μ hμ ↦ ?_⟩
  have hzero (ν : ℂ) (hν : ν ∈ V) (hνne : ν ≠ z₀) : f ν = 0 :=
    (Submodule.eq_bot_iff _).mp (hball (Metric.mem_ball.mp (hVsub hν)) hνne) (f ν) (hfker ν hν)
  by_cases hne : μ ≠ z₀
  · exact hzero μ hμ hne
  · push Not at hne; subst hne
    have hev : f =ᶠ[𝓝[≠] μ] fun _ ↦ (0 : E) := by
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [hV.mem_nhds hμ] with ν hν hνne
      exact hzero ν hν hνne
    exact tendsto_nhds_unique (hf μ hμ).continuousAt.continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' hev.symm)

/-- If $\ker(T - \mu I) = \bot$ on an open disk around $z_0$, then `T` has SVEP at $z_0$. -/
theorem hasSVEPAt_of_ball_ker_eq_bot {T : E →L[ℂ] E} (z₀ : ℂ) {r : ℝ} (hr : 0 < r)
    (hker : ∀ μ ∈ Metric.ball z₀ r, (T - μ • ContinuousLinearMap.id ℂ E).ker = ⊥) :
    T.HasSVEPAt z₀ :=
  hasSVEPAt_of_eventually_ker_eq_bot <| eventually_nhdsWithin_iff.mpr
    (Metric.eventually_nhds_iff.mpr ⟨r, hr, fun _ hμ _ ↦ hker _ hμ⟩)

/-- If $\ker(T - \mu I) = \bot$ for every $\mu \in \mathbb{C}$, then `T` has SVEP at $z_0$. -/
theorem hasSVEPAt_of_forall_ker_eq_bot {T : E →L[ℂ] E}
    (hker : ∀ μ : ℂ, (T - μ • ContinuousLinearMap.id ℂ E).ker = ⊥) (z₀ : ℂ) :
    T.HasSVEPAt z₀ :=
  hasSVEPAt_of_ball_ker_eq_bot z₀ zero_lt_one fun μ _ ↦ hker μ

/-- If $\ker(T - \mu I) = \bot$ for every $\mu \in \mathbb{C}$, then `T` has global SVEP. -/
theorem hasSVEP_of_forall_ker_eq_bot {T : E →L[ℂ] E}
    (hker : ∀ μ : ℂ, (T - μ • ContinuousLinearMap.id ℂ E).ker = ⊥) :
    T.HasSVEP :=
  hasSVEPAt_of_forall_ker_eq_bot hker

/-- If $z_0$ is not an accumulation point of $\sigma(T)$, then `T` has SVEP at $z_0$. -/
theorem hasSVEPAt_of_not_accPt_spectrum {T : E →L[ℂ] E} {z₀ : ℂ}
    (hacc : ¬ AccPt z₀ (𝓟 (spectrum ℂ T))) :
    T.HasSVEPAt z₀ := by
  rw [accPt_iff_frequently, Filter.not_frequently] at hacc
  refine hasSVEPAt_of_eventually_ker_eq_bot ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hacc] with μ hμ hne
  have hnot : μ ∉ spectrum ℂ T := fun hm ↦ hμ ⟨hne, hm⟩
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hnot
  obtain ⟨u, hu⟩ : IsUnit (T - μ • ContinuousLinearMap.id ℂ E) := by
    simpa only [neg_sub, ← ContinuousLinearMap.one_def] using hnot.neg
  have hinv : (↑u⁻¹ : E →L[ℂ] E).comp (T - μ • ContinuousLinearMap.id ℂ E) =
      ContinuousLinearMap.id ℂ E := by
    rw [← hu, ← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def]
  exact LinearMap.ker_eq_bot.mpr fun x y hxy ↦ by
    have hx : (↑u⁻¹ : E →L[ℂ] E) ((T - μ • ContinuousLinearMap.id ℂ E) x) = x := by
      rw [← comp_apply, hinv, id_apply]
    have hy : (↑u⁻¹ : E →L[ℂ] E) ((T - μ • ContinuousLinearMap.id ℂ E) y) = y := by
      rw [← comp_apply, hinv, id_apply]
    exact hx.symm.trans ((congrArg (↑u⁻¹ : E →L[ℂ] E) hxy).trans hy)

/-- Every point outside $\sigma(T)$ is a point of SVEP for `T` on a complex Banach space. -/
theorem hasSVEPAt_of_notMem_spectrum [CompleteSpace E] {T : E →L[ℂ] E} {z₀ : ℂ}
    (hz₀ : z₀ ∉ spectrum ℂ T) :
    T.HasSVEPAt z₀ := by
  refine hasSVEPAt_of_not_accPt_spectrum ?_
  rw [accPt_iff_frequently, Filter.not_frequently]
  filter_upwards [(spectrum.isClosed ℂ T).isOpen_compl.mem_nhds hz₀] with _ hμ hpair
  exact hμ hpair.2

/-- On a complex Banach space, the SVEP defect set is contained in the spectrum. -/
theorem svepDefectSet_subset_spectrum [CompleteSpace E] (T : E →L[ℂ] E) :
    T.svepDefectSet ⊆ spectrum ℂ T := fun _ hz₀ ↦ by
  by_contra hz; exact (mem_svepDefectSet_iff.mp hz₀) (hasSVEPAt_of_notMem_spectrum hz)

/-- On a complex Banach space, if $T - z_0 I$ is generalized Drazin invertible, then `T` has SVEP
at $z_0$. -/
theorem hasSVEPAt_of_isGeneralizedDrazinInvertible [CompleteSpace E] {T : E →L[ℂ] E} {z₀ : ℂ}
    (hgd : (T - z₀ • ContinuousLinearMap.id ℂ E).IsGeneralizedDrazinInvertible) :
    T.HasSVEPAt z₀ := by
  obtain ⟨ε, hε, hunit⟩ := hgd.exists_isUnit_smul_sub
  refine hasSVEPAt_of_not_accPt_spectrum ?_
  rw [accPt_iff_frequently, Filter.not_frequently, Metric.eventually_nhds_iff]
  refine ⟨ε, hε, fun μ hμ ⟨hne, hm⟩ ↦ ?_⟩
  have hu := hunit (μ - z₀) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    (by simpa only [dist_eq_norm] using hμ)
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hm
  exact hm
    (by simpa only [sub_smul, sub_sub_sub_cancel_right, ContinuousLinearMap.one_def] using hu)

/-- On a complex Banach space, if $T - z_0 I$ is Drazin invertible, then `T` has SVEP at $z_0$. -/
theorem hasSVEPAt_of_isDrazinInvertible [CompleteSpace E] {T : E →L[ℂ] E} {z₀ : ℂ}
    (hd : IsDrazinInvertible (T - z₀ • ContinuousLinearMap.id ℂ E)) :
    T.HasSVEPAt z₀ :=
  hasSVEPAt_of_isGeneralizedDrazinInvertible hd.isGeneralizedDrazinInvertible

/-- On a complex Banach space, the SVEP defect set is contained in the Drazin spectrum. -/
theorem svepDefectSet_subset_drazinSpectrum [CompleteSpace E] (T : E →L[ℂ] E) :
    T.svepDefectSet ⊆ drazinSpectrum ℂ T := by
  intro z₀ hz₀
  rw [mem_drazinSpectrum_iff, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
  exact fun hd ↦ (mem_svepDefectSet_iff.mp hz₀) (hasSVEPAt_of_isDrazinInvertible hd)

/-- SVEP at $z_0$ is preserved under topological linear conjugation `e ∘L T ∘L e.symm`. -/
theorem HasSVEPAt.conj {T : E →L[ℂ] E} {z₀ : ℂ} (hT : T.HasSVEPAt z₀) (e : E ≃L[ℂ] F) :
    ((e : E →L[ℂ] F).comp (T.comp (e.symm : F →L[ℂ] E))).HasSVEPAt z₀ := by
  obtain ⟨r, hr, hball⟩ := hasSVEPAt_iff.mp hT
  refine hasSVEPAt_iff.mpr ⟨r, hr, fun V hV hVsub f hf hker μ hμ ↦ ?_⟩
  let g : ℂ → E := fun ν ↦ e.symm (f ν)
  have hgker : ∀ ν ∈ V, (T - ν • ContinuousLinearMap.id ℂ E) (g ν) = 0 := fun ν hν ↦ by
    have h0 := congrArg (e.symm : F →L[ℂ] E) (hker ν hν)
    simpa [g, sub_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul] using h0
  have hg0 : g μ = 0 := hball V hV hVsub g
    (fun ν hν ↦ ((e.symm : F →L[ℂ] E).analyticAt _).comp (hf ν hν)) hgker μ hμ
  simpa [g] using congrArg (e : E →L[ℂ] F) hg0

/-- SVEP at $z_0$ is invariant under conjugation by a continuous linear equivalence. -/
theorem hasSVEPAt_conjContinuousAlgEquiv_iff {T : E →L[ℂ] E} {z₀ : ℂ} (e : E ≃L[ℂ] F) :
    (e.conjContinuousAlgEquiv T).HasSVEPAt z₀ ↔ T.HasSVEPAt z₀ := by
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj e⟩
  have hconj := h.conj e.symm
  have heq : (e.symm : F →L[ℂ] E).comp ((e : E →L[ℂ] F).comp (T.comp (e.symm : F →L[ℂ] E))
      |>.comp (e.symm.symm : E →L[ℂ] F)) = T := by ext x; simp
  simpa only [heq] using hconj

/-- Negating an operator negates the SVEP point: $(-T).\mathrm{HasSVEPAt}(z_0) \iff
T.\mathrm{HasSVEPAt}(-z_0)$. -/
theorem hasSVEPAt_neg_iff {T : E →L[ℂ] E} {z₀ : ℂ} :
    (-T).HasSVEPAt z₀ ↔ T.HasSVEPAt (-z₀) := by
  have himp : ∀ (S : E →L[ℂ] E) (w : ℂ), S.HasSVEPAt (-w) → (-S).HasSVEPAt w := by
    intro S w hS
    obtain ⟨r, hr, hball⟩ := hasSVEPAt_iff.mp hS
    refine hasSVEPAt_iff.mpr ⟨r, hr, fun V hV hVsub f hf hker μ hμ ↦ ?_⟩
    let W : Set ℂ := -V
    have hWsub : W ⊆ Metric.ball (-w) r := fun ν hν ↦ by
      rw [Metric.mem_ball, dist_eq_norm, show ν - (-w) = -((-ν) - w) by ring, norm_neg,
        ← dist_eq_norm]
      exact Metric.mem_ball.mp (hVsub (Set.mem_neg.mp hν))
    let g : ℂ → E := fun ν ↦ f (-ν)
    have hg : AnalyticOnNhd ℂ g W := fun ν hν ↦
      (hf (-ν) (Set.mem_neg.mp hν)).comp_of_eq analyticAt_id.neg rfl
    have hgker : ∀ ν ∈ W, (S - ν • ContinuousLinearMap.id ℂ E) (g ν) = 0 := fun ν hν ↦ by
      have h0 := hker (-ν) (Set.mem_neg.mp hν)
      rw [sub_apply, neg_apply, smul_apply, id_apply, neg_smul, sub_neg_eq_add] at h0
      rw [sub_apply, smul_apply, id_apply]; dsimp only [g]
      have hneg : S (f (-ν)) - ν • f (-ν) = -(-S (f (-ν)) + ν • f (-ν)) := by abel
      rw [hneg, h0, neg_zero]
    have hnegμ : -μ ∈ W := Set.mem_neg.mpr (by simpa only [neg_neg] using hμ)
    simpa only [g, neg_neg] using hball W hV.neg hWsub g hg hgker (-μ) hnegμ
  exact ⟨fun h ↦ neg_neg T ▸ himp (-T) (-z₀) (by simpa only [neg_neg] using h), himp T z₀⟩

end BasicSVEP

/-! ### 2. Banach Transpose (`precomp`) Semi-Fredholm Duality -/

section PrecompDuality

/-- Banach transpose distributes over spectral shifts: `precomp 𝕜 (T - μ • id) = precomp 𝕜 T -
μ • id`. -/
theorem precomp_sub_smul_id {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (T : E →L[𝕜] E) (μ : 𝕜) :
    (ContinuousLinearMap.precomp 𝕜 (T - μ • ContinuousLinearMap.id 𝕜 E) :
        StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) =
      (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) -
        μ • ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E) := by
  ext φ x; simp

private lemma precomp_pow {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (T : E →L[𝕜] E) (n : ℕ) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) ^ n =
      (ContinuousLinearMap.precomp 𝕜 (T ^ n) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.one_def, precomp_id]
  | succ n ih =>
    rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ih,
      ← precomp_comp]

section BanachPrecomp

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

private lemma finiteDimensional_of_finiteDimensional_strongDual
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (hdual : FiniteDimensional 𝕜 (StrongDual 𝕜 V)) : FiniteDimensional 𝕜 V := by
  let _ := IsRCLikeNormedField.rclike 𝕜; let _ := hdual
  let φ : V →ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 V) :=
    (ContinuousLinearMap.coeLM 𝕜).comp (NormedSpace.inclusionInDoubleDual 𝕜 V).toLinearMap
  exact Module.Finite.of_injective φ fun x y hxy ↦
    (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun f ↦ LinearMap.congr_fun hxy f

private lemma cofg_range_precomp_of_closed_finite_ker (T : E →L[𝕜] F)
    (hclosed : IsClosed (T.range : Set F)) [FiniteDimensional 𝕜 T.ker] :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range.CoFG := by
  let res : StrongDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 T.ker :=
    (ContinuousLinearMap.precomp 𝕜 T.ker.subtypeL :
      StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 T.ker).toLinearMap
  have heq : (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range =
      LinearMap.ker res := by
    rw [T.range_precomp_eq_orthogonalBilin_ker hclosed]; ext φ
    simp only [Submodule.mem_orthogonalBilin, LinearMap.flip_apply, topDualPairing_apply,
      LinearMap.mem_ker, ContinuousLinearMap.ext_iff, res, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, zero_apply, Subtype.forall]
  have : Module.Finite 𝕜 (StrongDual 𝕜 T.ker) :=
    Module.Finite.of_injective (ContinuousLinearMap.coeLM 𝕜) fun _ _ h ↦ coe_injective h
  rw [Submodule.CoFG, heq]
  exact Module.Finite.equiv (LinearMap.quotKerEquivRange res).symm

/-- **Banach transpose duality ($\Phi_+$ / $\widetilde{\Phi}_-$)**: `precomp 𝕜 T` is upper
semi-Fredholm if and only if `T` has closed finite-codimension range. -/
theorem IsUpperSemiFredholm.precomp_iff (T : E →L[𝕜] F) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsUpperSemiFredholm ↔
      T.HasClosedFiniteCoker := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  rw [isUpperSemiFredholm_iff_isClosed_range_and_finite_ker, hasClosedFiniteCoker_iff_cofg_range,
    isClosed_range_precomp_iff T]
  constructor
  · rintro ⟨_, hker'⟩
    have : FiniteDimensional 𝕜
        (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).ker := hker'
    have hdual : FiniteDimensional 𝕜 (StrongDual 𝕜 (F ⧸ T.range)) :=
      Module.Finite.equiv
        (T.range.quotientDualEquivAnnihilator.toLinearEquiv.trans
          (LinearEquiv.ofEq _ _ T.ker_precomp_eq_orthogonalBilin_range.symm)).symm
    exact finiteDimensional_of_finiteDimensional_strongDual hdual
  · intro hcoker
    have : FiniteDimensional 𝕜 (F ⧸ T.range) := hcoker
    refine ⟨T.isClosed_range_of_finite_coker, ?_⟩
    have : Module.Finite 𝕜 (StrongDual 𝕜 (F ⧸ T.range)) :=
      Module.Finite.of_injective (ContinuousLinearMap.coeLM 𝕜) fun _ _ h ↦ coe_injective h
    exact Module.Finite.equiv
      (T.range.quotientDualEquivAnnihilator.toLinearEquiv.trans
        (LinearEquiv.ofEq _ _ T.ker_precomp_eq_orthogonalBilin_range.symm))

/-- **Banach transpose duality ($\widetilde{\Phi}_-$ / $\Phi_+$)**: `precomp 𝕜 T` has closed
finite-codimension range if and only if `T` is upper semi-Fredholm. -/
theorem HasClosedFiniteCoker.precomp_iff (T : E →L[𝕜] F) :
    (ContinuousLinearMap.precomp 𝕜 T :
        StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).HasClosedFiniteCoker ↔
      T.IsUpperSemiFredholm := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  rw [hasClosedFiniteCoker_iff_cofg_range, isUpperSemiFredholm_iff_isClosed_range_and_finite_ker]
  constructor
  · intro hcoker'
    have : FiniteDimensional 𝕜
        (StrongDual 𝕜 E ⧸
          (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range) :=
      hcoker'
    have hclosed' : IsClosed
        ((ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range :
          Set (StrongDual 𝕜 E)) :=
      (ContinuousLinearMap.precomp 𝕜 T :
        StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).isClosed_range_of_finite_coker
    refine ⟨(isClosed_range_precomp_iff T).mp hclosed', ?_⟩
    let evalKer : T.ker →ₗ[𝕜] Module.Dual 𝕜
        (StrongDual 𝕜 E ⧸
          (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range) :=
      { toFun := fun x ↦
          (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).range.liftQ
            ((ContinuousLinearMap.coeLM 𝕜).comp
              (NormedSpace.inclusionInDoubleDual 𝕜 E).toLinearMap (x : E))
            fun θ hθ ↦ by
              obtain ⟨ψ, rfl⟩ := hθ
              simp [LinearMap.mem_ker, precomp_apply, comp_apply,
                show T (x : E) = 0 from x.property]
        map_add' := fun x y ↦ LinearMap.ext fun q ↦ by
          obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp
        map_smul' := fun c x ↦ LinearMap.ext fun q ↦ by
          obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp }
    exact Module.Finite.of_injective evalKer fun x y hxy ↦ Subtype.ext <|
      (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun θ ↦ by
        have h1 := LinearMap.congr_fun hxy (Submodule.Quotient.mk θ); simpa [evalKer] using h1
  · rintro ⟨hclosed, hker⟩; exact cofg_range_precomp_of_closed_finite_ker T hclosed

/-- **Banach transpose Fredholm duality**: `precomp 𝕜 T` is Fredholm if and only if `T` is
Fredholm. -/
theorem IsFredholm.precomp_iff (T : E →L[𝕜] F) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsFredholm ↔
      T.IsFredholm := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  rw [isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker,
    isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker,
    IsUpperSemiFredholm.precomp_iff, HasClosedFiniteCoker.precomp_iff, and_comm]

/-- For a closed-range bounded operator between Banach spaces, taking the Banach transpose negates
the extended Fredholm index:
$\mathrm{ind}_{\mathrm{ext}}(T') = -\mathrm{ind}_{\mathrm{ext}}(T)$. -/
theorem extendedIndex_precomp (T : E →L[𝕜] F) (hclosed : IsClosed (T.range : Set F)) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).extendedIndex =
      -T.extendedIndex := by
  let _ := IsRCLikeNormedField.rclike 𝕜; classical
  set T' : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E := ContinuousLinearMap.precomp 𝕜 T
  have hclosed' : IsClosed (T'.range : Set (StrongDual 𝕜 E)) :=
    (isClosed_range_precomp_iff T).mpr hclosed
  have hker_iff : FiniteDimensional 𝕜 T'.ker ↔ T.range.CoFG := by
    have h1 := IsUpperSemiFredholm.precomp_iff T
    rw [isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
      hasClosedFiniteCoker_iff_cofg_range] at h1
    exact ⟨fun hk ↦ h1.mp ⟨hclosed', hk⟩, fun hc ↦ (h1.mpr hc).2⟩
  have hcoker_iff : T'.range.CoFG ↔ FiniteDimensional 𝕜 T.ker := by
    have h1 := HasClosedFiniteCoker.precomp_iff T
    rw [hasClosedFiniteCoker_iff_cofg_range,
      isUpperSemiFredholm_iff_isClosed_range_and_finite_ker] at h1
    exact ⟨fun hc ↦ (h1.mp hc).2, fun hk ↦ h1.mpr ⟨hclosed, hk⟩⟩
  by_cases hker : FiniteDimensional 𝕜 T.ker <;> by_cases hcoker : T.range.CoFG
  · have hfred : T.IsFredholm := .of_finite_ker_coker T hker hcoker
    rw [extendedIndex_of_isFredholm hfred, extendedIndex_of_isFredholm hfred.precomp,
      index_precomp hfred]; push_cast; rfl
  · rw [(extendedIndex_eq_bot_iff T).mpr ⟨hker, hcoker⟩,
      (extendedIndex_eq_top_iff _).mpr ⟨mt hker_iff.mp hcoker, hcoker_iff.mpr hker⟩,
      EReal.neg_bot]
  · rw [(extendedIndex_eq_top_iff T).mpr ⟨hker, hcoker⟩,
      (extendedIndex_eq_bot_iff _).mpr ⟨hker_iff.mpr hcoker, mt hcoker_iff.mp hker⟩,
      EReal.neg_top]
  · simp [extendedIndex_def, hker, hcoker, mt hker_iff.mp hcoker, mt hcoker_iff.mp hker]

/-- **Banach transpose Weyl duality**: `precomp 𝕜 T` is a Weyl operator if and only if `T` is a
Weyl operator. -/
theorem IsWeyl.precomp_iff (T : E →L[𝕜] F) :
    (ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).IsWeyl ↔
      T.IsWeyl := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  rw [isWeyl_iff, isWeyl_iff, IsFredholm.precomp_iff]
  refine ⟨fun ⟨hF, hidx⟩ ↦ ⟨hF, ?_⟩, fun ⟨hF, hidx⟩ ↦ ⟨hF, ?_⟩⟩
  · rw [index_precomp hF, neg_eq_zero] at hidx; exact hidx
  · rw [index_precomp hF, hidx, neg_zero]

end BanachPrecomp

end PrecompDuality

/-! ### 3. Analytic Core Disjointness and Finite-Descent SVEP Characterization -/

section AnalyticCoreAndDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma disjoint_ker_analyticCore_of_hasSVEPAt [CompleteSpace E]
    {T : E →L[ℂ] E} {z₀ : ℂ} (hSVEP : T.HasSVEPAt z₀) :
    Disjoint (T - z₀ • ContinuousLinearMap.id ℂ E).ker
      (T - z₀ • ContinuousLinearMap.id ℂ E).analyticCore := by
  set A := T - z₀ • ContinuousLinearMap.id ℂ E
  rw [Submodule.disjoint_def]
  rintro x hxker hxcore
  rw [LinearMap.mem_ker] at hxker
  obtain ⟨u, c, hc, hu0, huA, hub⟩ := mem_analyticCore_iff.mp hxcore
  obtain ⟨r, hr, hball⟩ := hasSVEPAt_iff.mp hSVEP
  set δ : ℝ := min r (2 * c)⁻¹
  have hδ : 0 < δ := lt_min hr (by positivity)
  let f : ℂ → E := fun μ ↦ ∑' n : ℕ, (μ - z₀) ^ n • u n
  have hmul_lt (μ : ℂ) (hμ : μ ∈ Metric.ball z₀ δ) : ‖μ - z₀‖ * c < 2⁻¹ := by
    have hnorm : ‖μ - z₀‖ < (2 * c)⁻¹ :=
      (dist_eq_norm μ z₀ ▸ Metric.mem_ball.mp hμ).trans_le (min_le_right _ _)
    calc ‖μ - z₀‖ * c < (2 * c)⁻¹ * c := mul_lt_mul_of_pos_right hnorm hc
      _ = 2⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  have hsumm (μ : ℂ) (hμ : μ ∈ Metric.ball z₀ δ) :
      Summable fun n : ℕ ↦ (μ - z₀) ^ n • u n := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹)
      (by positivity) (by norm_num)).mul_right ‖x‖) fun n ↦ ?_
    rw [norm_smul, norm_pow]
    calc ‖μ - z₀‖ ^ n * ‖u n‖ ≤ ‖μ - z₀‖ ^ n * (c ^ n * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hub n) (by positivity)
      _ = (‖μ - z₀‖ * c) ^ n * ‖x‖ := by rw [mul_pow, mul_assoc]
      _ ≤ (2 : ℝ)⁻¹ ^ n * ‖x‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hmul_lt μ hμ).le n)
            (norm_nonneg _)
  let P : ℕ → ℂ → E := fun N μ ↦ ∑ n ∈ Finset.range N, (μ - z₀) ^ n • u n
  have hunif : TendstoUniformlyOn P f atTop (Metric.ball z₀ δ) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hgeom : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N * (2 * ‖x‖)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const (2 * ‖x‖)
    filter_upwards [hgeom.eventually (gt_mem_nhds hε)] with N hN μ hμ
    rw [dist_eq_norm]
    have hsub : f μ - P N μ = ∑' k : ℕ, (μ - z₀) ^ (N + k) • u (N + k) := by
      dsimp only [f, P]; rw [← (hsumm μ hμ).sum_add_tsum_nat_add N, add_sub_cancel_left]
      exact tsum_congr fun k ↦ by rw [add_comm k N]
    rw [hsub]
    have htail : Summable fun k : ℕ ↦ (μ - z₀) ^ (N + k) • u (N + k) := by
      simpa only [add_comm _ N] using (summable_nat_add_iff N).mpr (hsumm μ hμ)
    have hbd (k : ℕ) : ‖(μ - z₀) ^ (N + k) • u (N + k)‖ ≤ (2 : ℝ)⁻¹ ^ (N + k) * ‖x‖ := by
      rw [norm_smul, norm_pow]
      calc ‖μ - z₀‖ ^ (N + k) * ‖u (N + k)‖
          ≤ ‖μ - z₀‖ ^ (N + k) * (c ^ (N + k) * ‖x‖) :=
            mul_le_mul_of_nonneg_left (hub (N + k)) (by positivity)
        _ = (‖μ - z₀‖ * c) ^ (N + k) * ‖x‖ := by rw [mul_pow, mul_assoc]
        _ ≤ (2 : ℝ)⁻¹ ^ (N + k) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hmul_lt μ hμ).le _)
              (norm_nonneg _)
    have hsum_bd : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (N + k) * ‖x‖ := by
      simpa only [add_comm _ N] using (summable_nat_add_iff N).mpr
        ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)).mul_right
          ‖x‖)
    have htail_norm : Summable fun k : ℕ ↦ ‖(μ - z₀) ^ (N + k) • u (N + k)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsum_bd
    calc ‖∑' k : ℕ, (μ - z₀) ^ (N + k) • u (N + k)‖
        ≤ ∑' k : ℕ, ‖(μ - z₀) ^ (N + k) • u (N + k)‖ := norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (N + k) * ‖x‖ := htail_norm.tsum_le_tsum hbd hsum_bd
      _ = (2 : ℝ)⁻¹ ^ N * (2 * ‖x‖) := by
          simp_rw [pow_add, mul_assoc, tsum_mul_left, tsum_mul_right]
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num [← mul_assoc]
      _ < ε := hN
  have hfan : AnalyticOnNhd ℂ f (Metric.ball z₀ δ) :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr
      (hunif.differentiableOn (.of_forall fun N μ _ ↦
        DifferentiableAt.differentiableWithinAt (by fun_prop)) Metric.isOpen_ball)
  have hfker : ∀ μ ∈ Metric.ball z₀ δ, (T - μ • ContinuousLinearMap.id ℂ E) (f μ) = 0 := by
    intro μ hμ; have hs := hsumm μ hμ
    have hTμ : T - μ • ContinuousLinearMap.id ℂ E =
        A - (μ - z₀) • ContinuousLinearMap.id ℂ E := by ext y; simp [A, sub_smul]
    have hAs : Summable fun n : ℕ ↦ A ((μ - z₀) ^ n • u n) := hs.map A A.continuous
    have hsm : (μ - z₀) • f μ = ∑' n : ℕ, (μ - z₀) ^ (n + 1) • u n := by
      have h1 := ((μ - z₀) • ContinuousLinearMap.id ℂ E).map_tsum hs
      simp only [smul_apply, id_apply] at h1
      rw [h1]; exact tsum_congr fun n ↦ by rw [smul_smul, pow_succ']
    have hterm : (∑' n : ℕ, A ((μ - z₀) ^ (n + 1) • u (n + 1))) =
        ∑' n : ℕ, (μ - z₀) ^ (n + 1) • u n := tsum_congr fun n ↦ by rw [map_smul, huA n]
    rw [hTμ, sub_apply, smul_apply, id_apply, A.map_tsum hs, hAs.tsum_eq_zero_add,
      pow_zero, one_smul, hu0, show A x = 0 from hxker, zero_add, hterm, hsm, sub_self]
  have hf0 : f z₀ = 0 :=
    hball (Metric.ball z₀ δ) Metric.isOpen_ball (Metric.ball_subset_ball (min_le_left _ _))
      f hfan hfker z₀ (Metric.mem_ball_self hδ)
  have hfz₀ : f z₀ = x := by
    dsimp [f]; rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
    simpa only [sub_self, pow_zero, one_smul] using hu0
  exact hfz₀ ▸ hf0

/-- **Aiena's finite-descent characterization of SVEP**: if $T - z_0 I$ has finite descent on a
complex Banach space, then `T` has SVEP at $z_0$ if and only if $T - z_0 I$ has finite ascent. -/
theorem HasFiniteDescent.hasSVEPAt_iff_hasFiniteAscent [CompleteSpace E]
    {T : E →L[ℂ] E} {z₀ : ℂ}
    (hdsc : Module.End.HasFiniteDescent (T - z₀ • ContinuousLinearMap.id ℂ E).toLinearMap) :
    T.HasSVEPAt z₀ ↔
      Module.End.HasFiniteAscent (T - z₀ • ContinuousLinearMap.id ℂ E).toLinearMap := by
  set A := T - z₀ • ContinuousLinearMap.id ℂ E
  constructor
  · intro hSVEP
    obtain ⟨d, hd⟩ := hdsc
    let K : Submodule ℂ E := LinearMap.ker (A ^ d).toLinearMap
    have hK_closed : IsClosed (K : Set E) := (A ^ d).isClosed_ker
    have : CompleteSpace (E ⧸ K) := inferInstance
    have hK_inv : K ≤ (K.mkQL.comp A).ker := fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢
      change Submodule.Quotient.mk (A x) = 0
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
      change (A ^ d) (A x) = 0; change (A ^ d) x = 0 at hx
      rw [← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ, pow_succ',
        ContinuousLinearMap.mul_def, comp_apply, hx, map_zero]
    let φ : (E ⧸ K) →L[ℂ] (E ⧸ K) := K.liftQL (K.mkQL.comp A) hK_inv
    let J : (E ⧸ K) →L[ℂ] E := K.liftQL (A ^ d) le_rfl
    have hJ_inj : Function.Injective J := fun q₁ q₂ hq ↦ by
      rw [← sub_eq_zero, ← map_sub] at hq
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (q₁ - q₂)
      rw [← sub_eq_zero, ← hx] at hq ⊢; rw [Submodule.Quotient.mk_eq_zero]; rwa [sub_zero] at hq
    have hAJ : A.comp J = J.comp φ := by
      refine ContinuousLinearMap.ext fun q ↦ ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      change A ((A ^ d) x) = (A ^ d) (A x)
      rw [← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ', pow_succ,
        ContinuousLinearMap.mul_def, comp_apply]
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨v, hv⟩ : (A.toLinearMap ^ d) u ∈ LinearMap.range (A.toLinearMap ^ (d + 1)) :=
        hd ▸ ⟨u, rfl⟩
      rw [← toLinearMap_pow, ← toLinearMap_pow] at hv
      refine ⟨K.mkQ v, ?_⟩
      change Submodule.Quotient.mk (A v) = Submodule.Quotient.mk u
      rw [Submodule.Quotient.eq, LinearMap.mem_ker]; change (A ^ d) (A v - u) = 0
      rwa [map_sub, sub_eq_zero, ← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
    obtain ⟨C, hC, hpre⟩ := φ.exists_preimage_norm_le hφ_surj
    have hφ_ker : φ.ker = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro w₀ hw₀; rw [LinearMap.mem_ker] at hw₀
      choose next hnext_eq hnext_norm using hpre
      let w : ℕ → E ⧸ K := Nat.rec w₀ (fun _ prev ↦ next prev)
      have hw_norm (n : ℕ) : ‖w n‖ ≤ C ^ n * ‖w₀‖ := by
        induction n with
        | zero => simp [w]
        | succ n ih =>
          calc ‖w (n + 1)‖ ≤ C * ‖w n‖ := hnext_norm (w n)
            _ ≤ C * (C ^ n * ‖w₀‖) := mul_le_mul_of_nonneg_left ih hC.le
            _ = C ^ (n + 1) * ‖w₀‖ := by rw [pow_succ', mul_assoc]
      have hJw_core : J w₀ ∈ A.analyticCore := by
        refine mem_analyticCore_iff_exists_const.mpr
          ⟨fun n ↦ J (w n), ‖J‖ * ‖w₀‖, C, by positivity, hC, rfl, fun n ↦ ?_, fun n ↦ ?_⟩
        · have h1 := DFunLike.congr_fun hAJ (w (n + 1))
          simp only [ContinuousLinearMap.comp_apply] at h1; rw [h1, hnext_eq (w n)]
        · calc ‖J (w n)‖ ≤ ‖J‖ * ‖w n‖ := J.le_opNorm _
            _ ≤ ‖J‖ * (C ^ n * ‖w₀‖) := mul_le_mul_of_nonneg_left (hw_norm n) (norm_nonneg _)
            _ = (‖J‖ * ‖w₀‖) * C ^ n := by ring
      have hJw_ker : J w₀ ∈ A.ker := by
        rw [LinearMap.mem_ker]; change A (J w₀) = 0
        have h1 := DFunLike.congr_fun hAJ w₀
        simp only [ContinuousLinearMap.comp_apply] at h1; change φ w₀ = 0 at hw₀
        rw [h1, hw₀, map_zero]
      exact hJ_inj ((Submodule.disjoint_def.mp
        (disjoint_ker_analyticCore_of_hasSVEPAt hSVEP) (J w₀) hJw_ker hJw_core).trans
          (map_zero J).symm)
    refine ⟨d, le_antisymm (A.toLinearMap.iterateKer.monotone (Nat.le_succ d)) fun x hx ↦ ?_⟩
    rw [LinearMap.mem_ker, ← toLinearMap_pow] at hx ⊢
    change (A ^ d) x = 0; change (A ^ (d + 1)) x = 0 at hx
    have hmkQ : φ (K.mkQ x) = 0 := by
      change Submodule.Quotient.mk (A x) = 0
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]; change (A ^ d) (A x) = 0
      rwa [← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
    have hxk : K.mkQ x = 0 := LinearMap.ker_eq_bot.mp hφ_ker (hmkQ.trans (map_zero φ).symm)
    change Submodule.Quotient.mk x = 0 at hxk; rwa [Submodule.Quotient.mk_eq_zero] at hxk
  · intro hasc
    exact hasSVEPAt_of_isDrazinInvertible
      (isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr ⟨hasc, hdsc⟩)

private lemma isUnit_and_ringInverse_of_isTopCompl_restrict {M N : Submodule ℂ E}
    (hMN : M.IsTopCompl N) {B : E →L[ℂ] E} (hM : ∀ x ∈ M, B x ∈ M) (hN : ∀ x ∈ N, B x ∈ N)
    (huM : IsUnit (B.restrict hM)) (huN : IsUnit (B.restrict hN)) :
    IsUnit B ∧ Ring.inverse B =
      M.subtypeL.comp ((Ring.inverse (B.restrict hM)).comp (M.projectionOntoL N hMN)) +
        N.subtypeL.comp ((Ring.inverse (B.restrict hN)).comp (N.projectionOntoL M hMN.symm)) := by
  let R : E →L[ℂ] E :=
    M.subtypeL.comp ((Ring.inverse (B.restrict hM)).comp (M.projectionOntoL N hMN)) +
      N.subtypeL.comp ((Ring.inverse (B.restrict hN)).comp (N.projectionOntoL M hMN.symm))
  have hRM (m : M) : R (m : E) = (Ring.inverse (B.restrict hM) m : E) := by
    simp [R, Submodule.projectionOntoL_apply_left, Submodule.projectionOntoL_apply_right]
  have hRN (n : N) : R (n : E) = (Ring.inverse (B.restrict hN) n : E) := by
    simp [R, Submodule.projectionOntoL_apply_left, Submodule.projectionOntoL_apply_right]
  have hmul_inv {K : Submodule ℂ E} (hK : ∀ x ∈ K, B x ∈ K) (huK : IsUnit (B.restrict hK))
      (k : K) : B (Ring.inverse (B.restrict hK) k : E) = k := by
    have h := DFunLike.congr_fun (Ring.mul_inverse_cancel (B.restrict hK) huK) k
    rw [ContinuousLinearMap.mul_def, comp_apply, ContinuousLinearMap.one_def, id_apply] at h
    exact congrArg Subtype.val h
  have hinv_mul {K : Submodule ℂ E} (hK : ∀ x ∈ K, B x ∈ K) (huK : IsUnit (B.restrict hK))
      (k : K) : ((Ring.inverse (B.restrict hK) (B.restrict hK k) : K) : E) = k := by
    have h := DFunLike.congr_fun (Ring.inverse_mul_cancel (B.restrict hK) huK) k
    rw [ContinuousLinearMap.mul_def, comp_apply, ContinuousLinearMap.one_def, id_apply] at h
    exact congrArg Subtype.val h
  have hBR : B * R = 1 := by
    ext x
    obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ M ⊔ N by rw [hMN.isCompl.sup_eq_top]; trivial)
    rw [ContinuousLinearMap.mul_def, comp_apply, ContinuousLinearMap.one_def, id_apply, map_add,
      map_add, hRM ⟨m, hm⟩, hRN ⟨n, hn⟩, hmul_inv hM huM ⟨m, hm⟩, hmul_inv hN huN ⟨n, hn⟩]
  have hRB : R * B = 1 := by
    ext x
    obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ M ⊔ N by rw [hMN.isCompl.sup_eq_top]; trivial)
    rw [ContinuousLinearMap.mul_def, comp_apply, ContinuousLinearMap.one_def, id_apply, map_add,
      map_add, show B m = ((B.restrict hM ⟨m, hm⟩ : M) : E) from rfl,
      show B n = ((B.restrict hN ⟨n, hn⟩ : N) : E) from rfl, hRM _, hRN _,
      hinv_mul hM huM ⟨m, hm⟩, hinv_mul hN huN ⟨n, hn⟩]
  let u : (E →L[ℂ] E)ˣ := ⟨B, R, hBR, hRB⟩
  exact ⟨⟨u, rfl⟩, Ring.inverse_unit u⟩

private lemma isUnit_sub_nilpotent_and_inverse {N : Type*} [NormedAddCommGroup N]
    [NormedSpace ℂ N] (B : N →L[ℂ] N) {k : ℕ} (hk : B ^ k = 0) {c : ℂ} (hc : c ≠ 0) :
    IsUnit (c • ContinuousLinearMap.id ℂ N - B) ∧
      Ring.inverse (c • ContinuousLinearMap.id ℂ N - B) =
        ∑ i ∈ Finset.range k, (c ^ (i + 1))⁻¹ • (B ^ i) := by
  let L : N →L[ℂ] N := c • ContinuousLinearMap.id ℂ N - B
  let invL : N →L[ℂ] N := ∑ i ∈ Finset.range k, (c ^ (i + 1))⁻¹ • (B ^ i)
  have hL1 : L * invL = 1 := by
    dsimp [L, invL]; rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : (∑ i ∈ Finset.range k,
        (c • ContinuousLinearMap.id ℂ N) * ((c ^ (i + 1))⁻¹ • B ^ i)) =
        ∑ i ∈ Finset.range k, (c ^ i)⁻¹ • B ^ i := Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_mul_smul_comm, ← ContinuousLinearMap.one_def, one_mul, pow_succ', mul_inv,
        ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    have h2 : (∑ i ∈ Finset.range k, B * ((c ^ (i + 1))⁻¹ • B ^ i)) =
        ∑ i ∈ Finset.range k, (c ^ (i + 1))⁻¹ • B ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, ← pow_succ']
    rw [h1, h2, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun i ↦ (c ^ i)⁻¹ • B ^ i) k, hk, smul_zero, pow_zero, inv_one,
      pow_zero, one_smul, sub_zero]
  have h1L : invL * L = 1 := by
    dsimp [L, invL]; rw [mul_sub, Finset.sum_mul, Finset.sum_mul]
    have h1 : (∑ i ∈ Finset.range k,
        ((c ^ (i + 1))⁻¹ • B ^ i) * (c • ContinuousLinearMap.id ℂ N)) =
        ∑ i ∈ Finset.range k, (c ^ i)⁻¹ • B ^ i := Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_mul_smul_comm, ← ContinuousLinearMap.one_def, mul_one, pow_succ', mul_inv,
        mul_right_comm, inv_mul_cancel₀ hc, one_mul]
    have h2 : (∑ i ∈ Finset.range k, ((c ^ (i + 1))⁻¹ • B ^ i) * B) =
        ∑ i ∈ Finset.range k, (c ^ (i + 1))⁻¹ • B ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, ← pow_succ]
    rw [h1, h2, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun i ↦ (c ^ i)⁻¹ • B ^ i) k, hk, smul_zero, pow_zero, inv_one,
      pow_zero, one_smul, sub_zero]
  let u : (N →L[ℂ] N)ˣ := ⟨L, invL, hL1, h1L⟩
  exact ⟨⟨u, rfl⟩, Ring.inverse_unit u⟩

/-- **Aiena's finite-descent spectral TFAE**: for $\lambda_0 \in \sigma(T)$ such that $T -
\lambda_0 I$ has finite descent on a complex Banach space, the following are equivalent:
(i) $T$ has SVEP at $\lambda_0$,
(ii) $T - \lambda_0 I$ has finite ascent,
(iii) the resolvent $\mu \mapsto (\mu I - T)^{-1}$ is meromorphic at $\lambda_0$ of strictly
negative order, and
(iv) $\lambda_0$ is not an accumulation point of $\sigma(T)$. -/
theorem HasFiniteDescent.hasSVEPAt_tfae [CompleteSpace E] {T : E →L[ℂ] E} {z₀ : ℂ}
    (hz : z₀ ∈ spectrum ℂ T)
    (hdsc : Module.End.HasFiniteDescent (T - z₀ • ContinuousLinearMap.id ℂ E).toLinearMap) :
    [ T.HasSVEPAt z₀,
      Module.End.HasFiniteAscent (T - z₀ • ContinuousLinearMap.id ℂ E).toLinearMap,
      MeromorphicAt (fun μ : ℂ ↦ Ring.inverse (μ • ContinuousLinearMap.id ℂ E - T)) z₀ ∧
        meromorphicOrderAt (fun μ : ℂ ↦ Ring.inverse (μ • ContinuousLinearMap.id ℂ E - T)) z₀ < 0,
      ¬ AccPt z₀ (𝓟 (spectrum ℂ T)) ].TFAE := by
  set A := T - z₀ • ContinuousLinearMap.id ℂ E
  let R : ℂ → E →L[ℂ] E := fun μ ↦ Ring.inverse (μ • ContinuousLinearMap.id ℂ E - T)
  tfae_have 1 → 2 := (HasFiniteDescent.hasSVEPAt_iff_hasFiniteAscent hdsc).mp
  tfae_have 2 → 3 := fun hasc ↦ by
    obtain ⟨M, N, hMN, hM, hN, huM, k, hk⟩ :=
      isDrazinInvertible_iff_exists_isTopCompl_isUnit_isNilpotent.mp
        (isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr ⟨hasc, hdsc⟩)
    have : CompleteSpace M := hMN.isClosed.completeSpace_coe
    have : CompleteSpace N := hMN.isClosed'.completeSpace_coe
    let B_M : M →L[ℂ] M := A.restrict hM; let B_N : N →L[ℂ] N := A.restrict hN
    let gM : ℂ → M →L[ℂ] M := fun μ ↦ (μ - z₀) • ContinuousLinearMap.id ℂ M - B_M
    have hgM_an : AnalyticAt ℂ gM z₀ :=
      (((analyticAt_id.sub analyticAt_const).smul analyticAt_const).sub analyticAt_const)
    obtain ⟨u₀, hu₀⟩ := huM.neg
    have hinvM_an : AnalyticAt ℂ (fun μ ↦ Ring.inverse (gM μ)) z₀ :=
      (analyticAt_inverse (𝕜 := ℂ) u₀).comp_of_eq hgM_an
        (by simpa only [gM, sub_self, zero_smul, zero_sub] using hu₀.symm)
    have hgM_unit : ∀ᶠ μ in 𝓝 z₀, IsUnit (gM μ) :=
      hgM_an.continuousAt.eventually_mem (Units.isOpen.mem_nhds
        ⟨u₀, by simpa only [gM, sub_self, zero_smul, zero_sub] using hu₀⟩)
    have hM_inv (μ : ℂ) : ∀ x ∈ M, (μ • ContinuousLinearMap.id ℂ E - T) x ∈ M := fun x hx ↦
      M.sub_mem (M.smul_mem μ hx) (by
        have h1 := hM x hx; simp only [A, sub_apply, smul_apply, id_apply] at h1
        simpa using M.add_mem h1 (M.smul_mem z₀ hx))
    have hN_inv (μ : ℂ) : ∀ x ∈ N, (μ • ContinuousLinearMap.id ℂ E - T) x ∈ N := fun x hx ↦
      N.sub_mem (N.smul_mem μ hx) (by
        have h1 := hN x hx; simp only [A, sub_apply, smul_apply, id_apply] at h1
        simpa using N.add_mem h1 (N.smul_mem z₀ hx))
    have hresM (μ : ℂ) : (μ • ContinuousLinearMap.id ℂ E - T).restrict (hM_inv μ) = gM μ := by
      ext ⟨x, hx⟩; simp [gM, B_M, A, sub_smul]
    have hresN (μ : ℂ) : (μ • ContinuousLinearMap.id ℂ E - T).restrict (hN_inv μ) =
        (μ - z₀) • ContinuousLinearMap.id ℂ N - B_N := by ext ⟨x, hx⟩; simp [B_N, A, sub_smul]
    let RM : ℂ → E →L[ℂ] E := fun μ ↦
      M.subtypeL.comp ((Ring.inverse (gM μ)).comp (M.projectionOntoL N hMN))
    let RN : ℂ → E →L[ℂ] E := fun μ ↦
      ∑ i ∈ Finset.range k, ((μ - z₀) ^ (i + 1))⁻¹ •
        (N.subtypeL.comp ((B_N ^ i).comp (N.projectionOntoL M hMN.symm)))
    have hR_eq : R =ᶠ[𝓝[≠] z₀] fun μ ↦ RM μ + RN μ := by
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [hgM_unit] with μ hμM hne
      obtain ⟨hNu, hNinv⟩ := isUnit_sub_nilpotent_and_inverse B_N hk (sub_ne_zero.mpr hne)
      obtain ⟨_, hsplit⟩ :=
        isUnit_and_ringInverse_of_isTopCompl_restrict hMN (hM_inv μ) (hN_inv μ)
          ((hresM μ).symm ▸ hμM) ((hresN μ).symm ▸ hNu)
      rw [show R μ = Ring.inverse (μ • ContinuousLinearMap.id ℂ E - T) from rfl, hsplit, hresM μ,
        hresN μ, hNinv]
      exact congrArg (RM μ + ·) (by ext x; simp [RN])
    have hRM_an : AnalyticAt ℂ RM z₀ :=
      ((ContinuousLinearMap.compL ℂ E M E M.subtypeL).analyticAt _).comp
        (((ContinuousLinearMap.compL ℂ E M M).flip (M.projectionOntoL N hMN)).analyticAt _
          |>.comp hinvM_an)
    have hRN_mero : MeromorphicAt RN z₀ := MeromorphicAt.fun_sum fun i _ ↦
      (MeromorphicAt.inv (((analyticAt_id.sub analyticAt_const).pow (i + 1)).meromorphicAt) :
        MeromorphicAt (fun μ : ℂ ↦ ((μ - z₀) ^ (i + 1))⁻¹) z₀).smul
        (AnalyticAt.meromorphicAt analyticAt_const)
    have hR_mero : MeromorphicAt R z₀ := (hRM_an.meromorphicAt.add hRN_mero).congr hR_eq.symm
    refine ⟨hR_mero, ?_⟩
    by_contra hnot; push Not at hnot
    obtain ⟨G, hG_an, hRG⟩ := (hR_mero.meromorphicOrderAt_nonneg_iff).mp hnot
    have hR_unit : ∀ᶠ μ in 𝓝[≠] z₀, IsUnit (μ • ContinuousLinearMap.id ℂ E - T) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hgM_unit] with μ hμM hne
      obtain ⟨hNu, _⟩ := isUnit_sub_nilpotent_and_inverse B_N hk (sub_ne_zero.mpr hne)
      exact (isUnit_and_ringInverse_of_isTopCompl_restrict hMN (hM_inv μ) (hN_inv μ)
        ((hresM μ).symm ▸ hμM) ((hresN μ).symm ▸ hNu)).1
    have hmul1 : (fun μ ↦ (μ • ContinuousLinearMap.id ℂ E - T) * G μ) =ᶠ[𝓝[≠] z₀] fun _ ↦ 1 := by
      filter_upwards [hR_unit, hRG] with μ hμ hGμ; rw [← hGμ]; exact Ring.mul_inverse_cancel _ hμ
    have hmul2 : (fun μ ↦ G μ * (μ • ContinuousLinearMap.id ℂ E - T)) =ᶠ[𝓝[≠] z₀] fun _ ↦ 1 := by
      filter_upwards [hR_unit, hRG] with μ hμ hGμ; rw [← hGμ]; exact Ring.inverse_mul_cancel _ hμ
    have hcontL : Continuous (fun μ : ℂ ↦ μ • ContinuousLinearMap.id ℂ E - T) := by fun_prop
    have heq1 : (z₀ • ContinuousLinearMap.id ℂ E - T) * G z₀ = 1 := tendsto_nhds_unique
      (hcontL.continuousAt.mul hG_an.continuousAt).continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' hmul1.symm)
    have heq2 : G z₀ * (z₀ • ContinuousLinearMap.id ℂ E - T) = 1 := tendsto_nhds_unique
      (hG_an.continuousAt.mul hcontL.continuousAt).continuousWithinAt.tendsto
      (tendsto_const_nhds.congr' hmul2.symm)
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def] at hz
    exact hz ⟨⟨z₀ • ContinuousLinearMap.id ℂ E - T, G z₀, heq1, heq2⟩, rfl⟩
  tfae_have 3 → 4 := fun ⟨_, hord⟩ ↦ by
    have hcob := tendsto_cobounded_of_meromorphicOrderAt_neg hord
    rw [← tendsto_norm_atTop_iff_cobounded] at hcob
    have hev : ∀ᶠ μ in 𝓝[≠] z₀, μ ∉ spectrum ℂ T := by
      filter_upwards [hcob (Filter.Ioi_mem_atTop (0 : ℝ))] with μ hμ
      have hRne : R μ ≠ 0 := fun h0 ↦ by
        have hpos : (0 : ℝ) < ‖R μ‖ := hμ; rw [h0, norm_zero] at hpos; exact lt_irrefl 0 hpos
      have hunit : IsUnit (μ • ContinuousLinearMap.id ℂ E - T) := by
        by_contra hnot; exact hRne (Ring.inverse_non_unit _ hnot)
      rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
      exact hunit
    rw [accPt_iff_frequently, Filter.not_frequently, eventually_nhdsWithin_iff] at *
    filter_upwards [hev] with μ hμ ⟨hne, hm⟩; exact hμ hne hm
  tfae_have 4 → 1 := hasSVEPAt_of_not_accPt_spectrum
  tfae_finish

end AnalyticCoreAndDescent

/-! ### 4. Semi-Fredholm Extended-Index Bounds under SVEP -/

section SemiFredholmIndexBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma isClosed_sup_ker_of_cofg {A : E →L[ℂ] E} (hcoker : A.range.CoFG)
    (hclosed : IsClosed (A.range : Set E)) (n : ℕ) :
    IsClosed ((A.range ⊔ (A ^ n).ker : Submodule ℂ E) : Set E) := by
  let S := A.range ⊔ (A ^ n).ker
  have : IsClosed (A.range : Set E) := hclosed
  have : FiniteDimensional ℂ (E ⧸ A.range) := hcoker
  have : T2Space (E ⧸ A.range) := inferInstance
  have hS_pre : (S : Set E) = A.range.mkQL ⁻¹' (S.map A.range.mkQ : Set (E ⧸ A.range)) := by
    ext x; simp only [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_map, Submodule.mkQL_apply]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨s, hs, hsq⟩ ↦ by
      have hsub : x - s ∈ A.range := by
        rw [← Submodule.Quotient.mk_eq_zero]; change A.range.mkQ (x - s) = 0
        rw [map_sub, hsq, sub_self]
      exact (sub_add_cancel x s) ▸ S.add_mem (Submodule.mem_sup_left hsub) hs⟩
  rw [hS_pre]
  exact (S.map A.range.mkQ).isClosed_of_finiteDimensional.preimage A.range.mkQL.continuous

private lemma hasClosedFiniteCoker_pow {A : E →L[ℂ] E} (hA : A.HasClosedFiniteCoker) :
    ∀ n : ℕ, (A ^ n).HasClosedFiniteCoker
  | 0 => by
    rw [pow_zero, ContinuousLinearMap.one_def]; refine HasClosedFiniteCoker.of_cofg_range _ ?_
    rw [Submodule.CoFG, ContinuousLinearMap.coe_id, LinearMap.range_id]; infer_instance
  | n + 1 => by
    rw [pow_succ', ContinuousLinearMap.mul_def]; exact hA.comp (hasClosedFiniteCoker_pow hA n)

private lemma hasFiniteAscent_of_hasClosedFiniteCoker_of_disjoint {A : E →L[ℂ] E}
    (hA : A.HasClosedFiniteCoker) (hdisj : Disjoint A.ker A.analyticCore) :
    Module.End.HasFiniteAscent A.toLinearMap := by
  let A' : StrongDual ℂ E →L[ℂ] StrongDual ℂ E := ContinuousLinearMap.precomp ℂ A
  have hA'_upper : A'.IsUpperSemiFredholm := (IsUpperSemiFredholm.precomp_iff A).mpr hA
  have hA'_fin : FiniteDimensional ℂ A'.ker := hA'_upper.finite_ker
  let dimFn : ℕ → ℕ := fun n ↦ Module.finrank ℂ (A'.ker ⊓ (A' ^ n).range : Submodule ℂ _)
  obtain ⟨_, ⟨d, rfl⟩, hd_min_w⟩ :=
    wellFounded_lt.has_min (Set.range dimFn) (Set.range_nonempty dimFn)
  have hd_min (n : ℕ) : dimFn d ≤ dimFn n := not_lt.mp (hd_min_w (dimFn n) ⟨n, rfl⟩)
  have hstab' : ∀ n ≥ d, A'.ker ⊓ (A' ^ n).range = A'.ker ⊓ (A' ^ d).range := fun n hdn ↦ by
    have hle : A'.ker ⊓ (A' ^ n).range ≤ A'.ker ⊓ (A' ^ d).range := by
      refine inf_le_inf_left _ ?_; rw [toLinearMap_pow, toLinearMap_pow]
      exact A'.toLinearMap.iterateRange.monotone hdn
    have : FiniteDimensional ℂ (A'.ker ⊓ (A' ^ d).range : Submodule ℂ (StrongDual ℂ E)) :=
      Submodule.finiteDimensional_inf_left _ _
    exact Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (hd_min n))
  have hstab : ∀ n ≥ d, A.range ⊔ (A ^ n).ker = A.range ⊔ (A ^ d).ker := fun n hdn ↦ by
    refine le_antisymm ?_ (sup_le_sup_left (by
      rw [toLinearMap_pow, toLinearMap_pow]
      exact A.toLinearMap.iterateKer.monotone hdn) _)
    let S₁ := A.range ⊔ (A ^ d).ker
    have : IsClosed (S₁ : Set E) := isClosed_sup_ker_of_cofg hA.finite_coker hA.isClosed_range d
    intro x hx; by_contra hx1
    have hx_ne : S₁.mkQ x ≠ 0 := fun h0 ↦ hx1 ((Submodule.Quotient.mk_eq_zero S₁).mp h0)
    obtain ⟨ψ, hψ⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hx_ne
    let φ : StrongDual ℂ E := ψ.comp S₁.mkQL
    have hφ_S₁ : ∀ y ∈ S₁, φ y = 0 := fun y hy ↦ by
      rw [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply]
      change ψ (Submodule.Quotient.mk y) = 0
      rw [(Submodule.Quotient.mk_eq_zero S₁).mpr hy, map_zero]
    have hφ_ker : φ ∈ A'.ker := by
      rw [A.ker_precomp_eq_orthogonalBilin_range, Submodule.mem_orthogonalBilin]
      exact fun y hy ↦ hφ_S₁ y (Submodule.mem_sup_left hy)
    have hφ_ran_d : φ ∈ (A' ^ d).range := by
      rw [precomp_pow, (A ^ d).range_precomp_eq_orthogonalBilin_ker
        (hasClosedFiniteCoker_pow hA d).isClosed_range, Submodule.mem_orthogonalBilin]
      exact fun y hy ↦ hφ_S₁ y (Submodule.mem_sup_right hy)
    have hφ_ran_n : φ ∈ (A' ^ n).range := by
      have hmem : φ ∈ A'.ker ⊓ (A' ^ d).range := ⟨hφ_ker, hφ_ran_d⟩
      rw [← hstab' n hdn] at hmem; exact hmem.2
    rw [precomp_pow] at hφ_ran_n
    have hφ_orth := (A ^ n).range_precomp_le_orthogonalBilin_ker hφ_ran_n
    have hφ_S₂ : ∀ y ∈ A.range ⊔ (A ^ n).ker, φ y = 0 := fun y hy ↦ by
      obtain ⟨r, hr, k, hk, rfl⟩ := Submodule.mem_sup.mp hy
      have hk0 : φ k = 0 := Submodule.mem_orthogonalBilin.mp hφ_orth k hk
      rw [map_add, hφ_S₁ r (Submodule.mem_sup_left hr), hk0, add_zero]
    exact hψ (hφ_S₂ x hx)
  have hker_le_sup (n : ℕ) (hdn : d ≤ n) : (A ^ (n + 1)).ker ≤ A.range ⊔ (A ^ n).ker := by
    calc (A ^ (n + 1)).ker ≤ A.range ⊔ (A ^ (n + 1)).ker := le_sup_right
      _ = A.range ⊔ (A ^ d).ker := hstab (n + 1) (hdn.trans (Nat.le_succ n))
      _ ≤ A.range ⊔ (A ^ n).ker := sup_le_sup_left (by
          rw [toLinearMap_pow, toLinearMap_pow]
          exact A.toLinearMap.iterateKer.monotone hdn) _
  have hR_closed : IsClosed (A.hyperrange : Set E) := by
    rw [hyperrange_def, Submodule.coe_iInf]
    exact isClosed_iInter fun n ↦ by
      rw [← toLinearMap_pow]; exact (hasClosedFiniteCoker_pow hA n).isClosed_range
  have : CompleteSpace A.hyperrange := hR_closed.completeSpace_coe
  have hR_surj : Function.Surjective (A.restrict A.mapsTo_hyperrange) := fun ⟨z, hz⟩ ↦ by
    have hz' := mem_hyperrange_iff.mp hz
    obtain ⟨u₀, hu₀⟩ := hz' (d + 1)
    let x₀ : E := (A ^ d) u₀
    have hAx₀ : A x₀ = z := by
      dsimp [x₀]; rw [← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ', hu₀]
    have hx₀_pow (k : ℕ) : ∃ v : E, (A ^ (d + k)) v = x₀ := by
      induction k with
      | zero => exact ⟨u₀, rfl⟩
      | succ k ih =>
        obtain ⟨v, hv⟩ := ih; obtain ⟨u, hu⟩ := hz' (d + k + 2)
        have hdiff : A u - v ∈ (A ^ (d + k + 1)).ker := by
          rw [LinearMap.mem_ker]; change (A ^ (d + k + 1)) (A u - v) = 0
          rw [map_sub, sub_eq_zero, ← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ, hu,
            pow_succ', ContinuousLinearMap.mul_def, comp_apply, hv, hAx₀]
        obtain ⟨w, hw_ran, r, hr_ker, hsplit⟩ := Submodule.mem_sup.mp
          (hker_le_sup (d + k) (Nat.le_add_right d k) hdiff)
        obtain ⟨w', rfl⟩ := hw_ran
        have hv_eq : v + r = A (u - w') := by
          rw [map_sub]; have hs : A w' + r = A u - v := hsplit
          calc v + r = v + (A w' + r) - A w' := by abel
            _ = v + (A u - v) - A w' := by rw [hs]
            _ = A u - A w' := by abel
        have hr0 : (A ^ (d + k)) r = 0 := LinearMap.mem_ker.mp hr_ker
        refine ⟨u - w', ?_⟩
        rw [← add_assoc, pow_succ, ContinuousLinearMap.mul_def, comp_apply, ← hv_eq, map_add,
          hr0, add_zero, hv]
    have hle_r {n : ℕ} (hnd : n < d) : (A ^ d).toLinearMap.range ≤ (A ^ n).toLinearMap.range := by
      rw [toLinearMap_pow, toLinearMap_pow]
      exact A.toLinearMap.iterateRange.monotone hnd.le
    have hx₀_hr : x₀ ∈ A.hyperrange := mem_hyperrange_iff.mpr fun n ↦ by
      rcases le_or_gt d n with hdn | hnd
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdn; exact hx₀_pow k
      · obtain ⟨v, hv⟩ := hle_r hnd ⟨u₀, rfl⟩; exact ⟨v, hv⟩
    exact ⟨⟨x₀, hx₀_hr⟩, Subtype.ext hAx₀⟩
  obtain ⟨C, hC, hpre⟩ := (A.restrict A.mapsTo_hyperrange).exists_preimage_norm_le hR_surj
  have hR_le_core : A.hyperrange ≤ A.analyticCore := fun x hx ↦ by
    choose next hnext_eq hnext_norm using hpre
    let seq : ℕ → A.hyperrange := Nat.rec ⟨x, hx⟩ (fun _ prev ↦ next prev)
    let u : ℕ → E := fun n ↦ (seq n).val
    refine mem_analyticCore_iff.mpr ⟨u, C, hC, rfl, fun n ↦ ?_, fun n ↦ ?_⟩
    · exact congrArg Subtype.val (hnext_eq (seq n))
    · induction n with
      | zero => simp [u, seq]
      | succ n ih =>
        calc ‖u (n + 1)‖ = ‖next (seq n)‖ := rfl
          _ ≤ C * ‖seq n‖ := hnext_norm (seq n)
          _ ≤ C * (C ^ n * ‖x‖) := mul_le_mul_of_nonneg_left ih hC.le
          _ = C ^ (n + 1) * ‖x‖ := by rw [pow_succ', mul_assoc]
  have hker_d_le_hr : A.ker ⊓ (A ^ d).range ≤ A.hyperrange := by
    intro x ⟨hxker, hxran⟩
    have hx_pow (k : ℕ) : x ∈ (A ^ (d + k)).range := by
      induction k with
      | zero => simpa using hxran
      | succ k ih =>
        obtain ⟨v, hv⟩ := ih
        have hvker : v ∈ (A ^ (d + k + 1)).ker := by
          rw [LinearMap.mem_ker, toLinearMap_pow, pow_succ', _root_.mul_apply_eq_comp,
            ← toLinearMap_pow, hv]; exact hxker
        obtain ⟨w, hw_ran, r, hr_ker, hsplit⟩ := Submodule.mem_sup.mp
          (hker_le_sup (d + k) (Nat.le_add_right d k) hvker)
        obtain ⟨w', rfl⟩ := hw_ran
        have hr0 : (A ^ (d + k)) r = 0 := LinearMap.mem_ker.mp hr_ker
        have h1 : (A ^ (d + k)) v = (A ^ (d + k)) (A w' + r) := congrArg (A ^ (d + k)) hsplit.symm
        rw [map_add, hr0, add_zero, ← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
          at h1
        refine ⟨w', ?_⟩
        rw [← add_assoc]; exact h1.symm.trans hv
    refine mem_hyperrange_iff.mpr fun n ↦ ?_
    rcases le_or_gt d n with hdn | hnd
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdn; obtain ⟨v, hv⟩ := hx_pow k; exact ⟨v, hv⟩
    · have hle_r : (A ^ d).toLinearMap.range ≤ (A ^ n).toLinearMap.range := by
        rw [toLinearMap_pow, toLinearMap_pow]
        exact A.toLinearMap.iterateRange.monotone hnd.le
      obtain ⟨v, hv⟩ := hle_r hxran; exact ⟨v, hv⟩
  have hker_d_bot : A.ker ⊓ (A ^ d).range = ⊥ := by
    rw [eq_bot_iff]
    calc A.ker ⊓ (A ^ d).range ≤ A.ker ⊓ A.hyperrange := le_inf inf_le_left hker_d_le_hr
      _ ≤ A.ker ⊓ A.analyticCore := inf_le_inf (le_refl _) hR_le_core
      _ = ⊥ := hdisj.eq_bot
  refine ⟨d, le_antisymm (A.toLinearMap.iterateKer.monotone (Nat.le_succ d)) fun x hx ↦ ?_⟩
  rw [LinearMap.mem_ker, ← toLinearMap_pow] at hx ⊢
  have hmem : (A ^ d) x ∈ A.ker ⊓ (A ^ d).range :=
    ⟨by change A ((A ^ d) x) = 0; rwa [← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ'],
      ⟨x, rfl⟩⟩
  rw [hker_d_bot, Submodule.mem_bot] at hmem; exact hmem

/-- If $A = T - z_0 I$ has closed finite-codimension range and `T` has SVEP at $z_0$ on a
complex Banach space, then $A$ has finite ascent (and is in fact Fredholm of index $\le 0$). -/
theorem HasClosedFiniteCoker.hasFiniteAscent_of_hasSVEPAt {T : E →L[ℂ] E} {z₀ : ℂ}
    (hA : (T - z₀ • ContinuousLinearMap.id ℂ E).HasClosedFiniteCoker) (hSVEP : T.HasSVEPAt z₀) :
    Module.End.HasFiniteAscent (T - z₀ • ContinuousLinearMap.id ℂ E).toLinearMap :=
  hasFiniteAscent_of_hasClosedFiniteCoker_of_disjoint hA
    (disjoint_ker_analyticCore_of_hasSVEPAt hSVEP)

/-- **Semi-Fredholm extended-index bound ($\widetilde{\Phi}_-$ + SVEP)**: if $T - z_0 I$ has
closed finite-codimension range and `T` has SVEP at $z_0$ on a complex Banach space, then
$\mathrm{ind}_{\mathrm{ext}}(T - z_0 I) \le 0$. -/
theorem HasClosedFiniteCoker.extendedIndex_le_zero_of_hasSVEPAt {T : E →L[ℂ] E} {z₀ : ℂ}
    (hA : (T - z₀ • ContinuousLinearMap.id ℂ E).HasClosedFiniteCoker) (hSVEP : T.HasSVEPAt z₀) :
    (T - z₀ • ContinuousLinearMap.id ℂ E).extendedIndex ≤ 0 := by
  set A := T - z₀ • ContinuousLinearMap.id ℂ E
  have hasc : Module.End.HasFiniteAscent A.toLinearMap := hA.hasFiniteAscent_of_hasSVEPAt hSVEP
  have hfred : A.IsFredholm := .of_finite_ker_coker A
    (LinearMap.hasFiniteKernel_of_hasFiniteCokernel_of_hasFiniteAscent hA.finite_coker hasc)
    hA.finite_coker
  rw [extendedIndex_of_isFredholm hfred]
  have hnul : A.toLinearMap.nullity ≤ A.toLinearMap.deficiency :=
    LinearMap.nullity_le_deficiency_of_hasFiniteAscent hasc
  have hle_fin : Module.finrank ℂ A.ker ≤ Module.finrank ℂ (E ⧸ A.range) := by
    rw [← LinearMap.toNat_nullity_eq_finrank, ← LinearMap.toNat_deficiency_eq_finrank]
    exact ENat.toNat_le_of_le_natCast (by
      simpa only [ENat.natCast_toNat ((LinearMap.deficiency_lt_top_iff _).mpr hA.finite_coker).ne]
        using hnul)
  have hle : A.index ≤ 0 := by
    rw [index_eq_finrank_sub]; exact sub_nonpos.mpr (Int.ofNat_le.mpr hle_fin)
  exact_mod_cast hle

/-- **Semi-Fredholm extended-index bound ($\Phi_+$ + SVEP)**: if $T - z_0 I$ is upper
semi-Fredholm and `T` has SVEP at $z_0$ on a complex Banach space, then
$\mathrm{ind}_{\mathrm{ext}}(T - z_0 I) \le 0$. -/
theorem IsUpperSemiFredholm.extendedIndex_le_zero_of_hasSVEPAt {T : E →L[ℂ] E} {z₀ : ℂ}
    (hA : (T - z₀ • ContinuousLinearMap.id ℂ E).IsUpperSemiFredholm) (hSVEP : T.HasSVEPAt z₀) :
    (T - z₀ • ContinuousLinearMap.id ℂ E).extendedIndex ≤ 0 := by
  set A := T - z₀ • ContinuousLinearMap.id ℂ E
  by_cases hcoker : A.range.CoFG
  · exact (HasClosedFiniteCoker.of_cofg_range A hcoker).extendedIndex_le_zero_of_hasSVEPAt hSVEP
  · rw [(extendedIndex_eq_bot_iff A).mpr ⟨hA.finite_ker, hcoker⟩]; exact bot_le

/-- **Dual semi-Fredholm extended-index bound ($\Phi_+$ + dual SVEP)**: if $T - z_0 I$ is upper
semi-Fredholm and its Banach transpose $T'$ has SVEP at $z_0$ on a complex Banach space, then
$0 \le \mathrm{ind}_{\mathrm{ext}}(T - z_0 I)$. -/
theorem IsUpperSemiFredholm.zero_le_extendedIndex_of_hasSVEPAt_precomp {T : E →L[ℂ] E} {z₀ : ℂ}
    (hA : (T - z₀ • ContinuousLinearMap.id ℂ E).IsUpperSemiFredholm)
    (hSVEP : (ContinuousLinearMap.precomp ℂ T :
        StrongDual ℂ E →L[ℂ] StrongDual ℂ E).HasSVEPAt z₀) :
    0 ≤ (T - z₀ • ContinuousLinearMap.id ℂ E).extendedIndex := by
  set A := T - z₀ • ContinuousLinearMap.id ℂ E
  have hA'_coker := (HasClosedFiniteCoker.precomp_iff A).mpr hA
  rw [precomp_sub_smul_id] at hA'_coker
  have hle := hA'_coker.extendedIndex_le_zero_of_hasSVEPAt hSVEP
  rw [← precomp_sub_smul_id, extendedIndex_precomp A hA.isClosed_range] at hle
  simpa only [neg_neg] using EReal.neg_nonneg.mpr hle

/-- **Dual semi-Fredholm extended-index bound ($\widetilde{\Phi}_-$ + dual SVEP)**: if $T - z_0 I$
has closed finite-codimension range and its Banach transpose $T'$ has SVEP at $z_0$ on a complex
Banach space, then $0 \le \mathrm{ind}_{\mathrm{ext}}(T - z_0 I)$. -/
theorem HasClosedFiniteCoker.zero_le_extendedIndex_of_hasSVEPAt_precomp {T : E →L[ℂ] E} {z₀ : ℂ}
    (hA : (T - z₀ • ContinuousLinearMap.id ℂ E).HasClosedFiniteCoker)
    (hSVEP : (ContinuousLinearMap.precomp ℂ T :
        StrongDual ℂ E →L[ℂ] StrongDual ℂ E).HasSVEPAt z₀) :
    0 ≤ (T - z₀ • ContinuousLinearMap.id ℂ E).extendedIndex := by
  set A := T - z₀ • ContinuousLinearMap.id ℂ E
  have hA'_upper := (IsUpperSemiFredholm.precomp_iff A).mpr hA
  rw [precomp_sub_smul_id] at hA'_upper
  have hle := hA'_upper.extendedIndex_le_zero_of_hasSVEPAt hSVEP
  rw [← precomp_sub_smul_id, extendedIndex_precomp A hA.isClosed_range] at hle
  simpa only [neg_neg] using EReal.neg_nonneg.mpr hle

end SemiFredholmIndexBounds

/-! ### 5. Non-Vacuity and Sharpness Shift Witnesses -/

section ShiftWitnesses

private def lpGeomSeq (μ : ℂ) (hμ : ‖μ‖ < 1) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ μ ^ n, by
    refine memℓp_gen ⟨(1 - ‖μ‖ ^ 2)⁻¹, ?_⟩
    refine (hasSum_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg μ])).congr_fun
      fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow]
    rw [← pow_mul, mul_comm n 2, pow_mul]⟩

private lemma lpGeomSeq_apply (μ : ℂ) (hμ : ‖μ‖ < 1) (n : ℕ) : lpGeomSeq μ hμ n = μ ^ n := rfl

private lemma lp_smul_apply (a : ℂ) (c : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (a • c) n = a * c n := by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma lp_add_apply (c₁ c₂ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (c₁ + c₂) n = c₁ n + c₂ n := by rw [FunLike.coe_add, Pi.add_apply]

private lemma lp_norm_geom_le (μ : ℂ) (c : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    ‖μ ^ n * c n‖ ≤ ‖μ‖ ^ n * ‖c‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) c n) (by positivity)

private lemma lp_summable_geom (μ : ℂ) (hμ : ‖μ‖ < 1) (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable fun n : ℕ ↦ μ ^ n * c n :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hμ).mul_right ‖c‖)
    (lp_norm_geom_le μ c)

private def lpCoord0 : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] ℂ where
  toFun c := c 0
  map_add' c₁ c₂ := lp_add_apply c₁ c₂ 0
  map_smul' a c := lp_smul_apply a c 0

private lemma lp_ball_shrink {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ‖z₀‖ < ρ ∧ 0 < min r (ρ - ‖z₀‖) ∧
      Metric.ball z₀ (min r (ρ - ‖z₀‖)) ⊆ Metric.ball (0 : ℂ) ρ := by
  have hz_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let ρ : ℝ := (‖z₀‖ + 1) / 2
  have hz_ρ : ‖z₀‖ < ρ := by dsimp [ρ]; linarith
  refine ⟨ρ, by dsimp [ρ]; positivity, by dsimp [ρ]; linarith, hz_ρ,
    lt_min hr (sub_pos.mpr hz_ρ), fun μ hμ ↦ ?_⟩
  rw [mem_ball_zero_iff]
  have h1 : ‖μ - z₀‖ < ρ - ‖z₀‖ :=
    (dist_eq_norm μ z₀ ▸ Metric.mem_ball.mp hμ).trans_le (min_le_right _ _)
  calc ‖μ‖ = ‖(μ - z₀) + z₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖μ - z₀‖ + ‖z₀‖ := norm_add_le _ _
    _ < (ρ - ‖z₀‖) + ‖z₀‖ := by linarith
    _ = ρ := sub_add_cancel _ _

private lemma analyticOnNhd_lpGeomSeq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    AnalyticOnNhd ℂ (fun μ ↦ if h : ‖μ‖ < 1 then lpGeomSeq μ h else 0) (Metric.ball 0 r) := by
  let f : ℂ → lp (fun _ : ℕ ↦ ℂ) 2 := fun μ ↦ if h : ‖μ‖ < 1 then lpGeomSeq μ h else 0
  let P : ℕ → ℂ → lp (fun _ : ℕ ↦ ℂ) 2 :=
    fun N μ ↦ ∑ n ∈ Finset.range N, (μ ^ n) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)
  have hunif : TendstoUniformlyOn P f atTop (Metric.ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hgeom : Tendsto (fun N : ℕ ↦ r ^ N / Real.sqrt (1 - r ^ 2)) atTop (𝓝 0) := by
      simpa only [zero_div] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).div_const (Real.sqrt (1 - r ^ 2))
    filter_upwards [hgeom.eventually (gt_mem_nhds hε)] with N hN μ hμ
    have hμr : ‖μ‖ < r := by simpa only [mem_ball_zero_iff] using hμ
    have hμ1 : ‖μ‖ < 1 := hμr.trans hr1
    rw [dist_eq_norm]
    have hP_eval (n : ℕ) : P N μ n = if n < N then μ ^ n else 0 := by
      simp only [P, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        lp.single_apply, smul_eq_mul]
      by_cases hn : n < N
      · rw [Finset.sum_eq_single n (fun m _ hm ↦ by simp [hm.symm])
          (fun hnot ↦ (hnot (Finset.mem_range.mpr hn)).elim)]; simp [hn]
      · simp only [hn, ↓reduceIte]
        exact Finset.sum_eq_zero fun m hm ↦ by
          have hmn : m ≠ n := fun h ↦ hn (h ▸ Finset.mem_range.mp hm); simp [hmn.symm]
    have hdiff_norm : ‖f μ - P N μ‖ ≤ r ^ N / Real.sqrt (1 - r ^ 2) := by
      refine lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        (by positivity) fun s ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, div_pow, Real.sq_sqrt (sub_pos.mpr hr2).le,
        ← pow_mul]
      have hsub_le (n : ℕ) : ‖(f μ - P N μ) n‖ ^ 2 ≤ if n < N then 0 else (r ^ 2) ^ n := by
        rw [FunLike.coe_sub, Pi.sub_apply]
        have hfμ : f μ n = μ ^ n := by simp [f, hμ1, lpGeomSeq_apply]
        by_cases hn : n < N
        · simp [hfμ, hP_eval n, hn]
        · rw [hfμ, hP_eval n]; simp only [hn, ↓reduceIte, sub_zero, norm_pow]
          rw [← pow_mul, mul_comm n 2, pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg μ, hμr.le]) n
      let tailSeq : ℕ → ℝ := fun i ↦ if i < N then 0 else (r ^ 2) ^ i
      have htailSeq : Summable tailSeq := (summable_nat_add_iff N).mp <|
        ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (by positivity) hr2)).congr
          fun k ↦ by simp [tailSeq, Nat.not_lt.mpr (Nat.le_add_left N k)]
      calc ∑ i ∈ s, ‖(f μ - P N μ) i‖ ^ 2
          ≤ ∑ i ∈ s, tailSeq i := Finset.sum_le_sum fun i _ ↦ hsub_le i
        _ ≤ ∑' i : ℕ, tailSeq i :=
            htailSeq.sum_le_tsum s (fun i _ ↦ by dsimp [tailSeq]; split_ifs <;> positivity)
        _ = ∑ i ∈ Finset.range N, tailSeq i + ∑' k : ℕ, tailSeq (k + N) :=
            (htailSeq.sum_add_tsum_nat_add N).symm
        _ = ∑' k : ℕ, (r ^ 2) ^ (k + N) := by
            rw [Finset.sum_eq_zero fun i hi ↦ by simp [tailSeq, Finset.mem_range.mp hi], zero_add]
            exact tsum_congr fun k ↦ by simp [tailSeq, Nat.not_lt.mpr (Nat.le_add_left N k)]
        _ = r ^ (N * 2) / (1 - r ^ 2) := by
            simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hr2,
              ← pow_mul, mul_comm 2 N, div_eq_mul_inv, mul_comm]
    exact hdiff_norm.trans_lt hN
  exact (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr
    (hunif.differentiableOn (.of_forall fun N μ _ ↦
      DifferentiableAt.differentiableWithinAt (by fun_prop)) Metric.isOpen_ball)

private def lpCoordDual (n : ℕ) : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ c n
      map_add' := fun c₁ c₂ ↦ lp_add_apply c₁ c₂ n
      map_smul' := fun a c ↦ lp_smul_apply a c n }
    1 fun c ↦ (lp.norm_apply_le_norm (by norm_num) c n).trans_eq (one_mul _).symm

private lemma lpCoordDual_apply (n : ℕ) (c : lp (fun _ : ℕ ↦ ℂ) 2) : lpCoordDual n c = c n := rfl

private def lpEvalDual (μ : ℂ) : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  if h : ‖μ‖ < 1 then
    LinearMap.mkContinuous
      { toFun := fun c ↦ ∑' n : ℕ, μ ^ n * c n
        map_add' := fun c₁ c₂ ↦ by
          simp_rw [fun n ↦ show μ ^ n * (c₁ + c₂) n = μ ^ n * c₁ n + μ ^ n * c₂ n by
            rw [lp_add_apply, mul_add]]
          exact (lp_summable_geom μ h c₁).tsum_add (lp_summable_geom μ h c₂)
        map_smul' := fun a c ↦ by
          simp_rw [fun n ↦ show μ ^ n * (a • c) n = a * (μ ^ n * c n) by rw [lp_smul_apply]; ring]
          exact tsum_mul_left }
      (1 - ‖μ‖)⁻¹ fun c ↦ by
        have hcs := lp_summable_geom μ h c
        have hg : Summable fun n : ℕ ↦ ‖μ‖ ^ n * ‖c‖ :=
          (summable_geometric_of_lt_one (norm_nonneg _) h).mul_right ‖c‖
        calc ‖∑' n : ℕ, μ ^ n * c n‖ ≤ ∑' n : ℕ, ‖μ ^ n * c n‖ := norm_tsum_le_tsum_norm hcs.norm
          _ ≤ ∑' n : ℕ, ‖μ‖ ^ n * ‖c‖ := hcs.norm.tsum_le_tsum (lp_norm_geom_le μ c) hg
          _ = (1 - ‖μ‖)⁻¹ * ‖c‖ := by
              rw [tsum_mul_right, tsum_geometric_of_lt_one (norm_nonneg _) h]
  else 0

private lemma lpEvalDual_apply {μ : ℂ} (hμ : ‖μ‖ < 1) (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpEvalDual μ c = ∑' n : ℕ, μ ^ n * c n := by simp [lpEvalDual, hμ]

private lemma analyticOnNhd_lpEvalDual {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    AnalyticOnNhd ℂ lpEvalDual (Metric.ball 0 r) := by
  let Q : ℕ → ℂ → StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    fun N μ ↦ ∑ n ∈ Finset.range N, (μ ^ n) • lpCoordDual n
  have hunif : TendstoUniformlyOn Q lpEvalDual atTop (Metric.ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hgeom : Tendsto (fun N : ℕ ↦ r ^ N / (1 - r)) atTop (𝓝 0) := by
      simpa only [zero_div] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).div_const (1 - r)
    filter_upwards [hgeom.eventually (gt_mem_nhds hε)] with N hN μ hμ
    have hμr : ‖μ‖ < r := by simpa only [mem_ball_zero_iff] using hμ
    have hμ1 : ‖μ‖ < 1 := hμr.trans hr1
    rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c ↦ ?_).trans_lt hN
    have hQ_eval : Q N μ c = ∑ n ∈ Finset.range N, μ ^ n * c n := by
      change (ContinuousLinearMap.apply ℂ ℂ c) (∑ n ∈ Finset.range N, (μ ^ n) • lpCoordDual n) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ by simp [lpCoordDual_apply]
    have hdiff_c : (lpEvalDual μ - Q N μ) c = ∑' k : ℕ, μ ^ (N + k) * c (N + k) := by
      rw [sub_apply, lpEvalDual_apply hμ1, hQ_eval,
        ← (lp_summable_geom μ hμ1 c).sum_add_tsum_nat_add N, add_sub_cancel_left]
      exact tsum_congr fun k ↦ by rw [add_comm k N]
    rw [hdiff_c]
    have htail : Summable fun k : ℕ ↦ μ ^ (N + k) * c (N + k) := by
      simpa only [add_comm _ N] using (summable_nat_add_iff N).mpr (lp_summable_geom μ hμ1 c)
    have hsum_r : Summable fun k : ℕ ↦ r ^ (N + k) * ‖c‖ := by
      simpa only [add_comm _ N] using
        (summable_nat_add_iff N).mpr ((summable_geometric_of_lt_one hr0.le hr1).mul_right ‖c‖)
    have hpt (k : ℕ) : ‖μ ^ (N + k) * c (N + k)‖ ≤ r ^ (N + k) * ‖c‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hμr.le _)
        (lp.norm_apply_le_norm (by norm_num) c _) (norm_nonneg _) (by positivity)
    calc ‖∑' k : ℕ, μ ^ (N + k) * c (N + k)‖ ≤ ∑' k : ℕ, ‖μ ^ (N + k) * c (N + k)‖ :=
          norm_tsum_le_tsum_norm htail.norm
      _ ≤ ∑' k : ℕ, r ^ (N + k) * ‖c‖ := htail.norm.tsum_le_tsum hpt hsum_r
      _ = r ^ N / (1 - r) * ‖c‖ := by
          simp_rw [pow_add, mul_assoc, tsum_mul_left, tsum_mul_right,
            tsum_geometric_of_lt_one hr0.le hr1, div_eq_mul_inv, mul_assoc]
  exact (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr
    (hunif.differentiableOn (.of_forall fun N μ _ ↦
      DifferentiableAt.differentiableWithinAt (by fun_prop)) Metric.isOpen_ball)

/-- The unilateral right shift `InnerProductSpace.lpRightShift ℂ ℂ` has global SVEP. -/
theorem hasSVEP_lpRightShift : (InnerProductSpace.lpRightShift ℂ ℂ).HasSVEP := by
  refine hasSVEP_of_forall_ker_eq_bot fun μ ↦ ?_
  rw [Submodule.eq_bot_iff]; intro c hc; rw [LinearMap.mem_ker] at hc
  change (InnerProductSpace.lpRightShift ℂ ℂ -
    μ • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) c = 0 at hc
  rw [sub_apply, smul_apply, id_apply, sub_eq_zero] at hc
  by_cases hμ : μ = 0
  · subst hμ; rw [zero_smul] at hc
    exact (InnerProductSpace.injective_lpRightShift (𝕜 := ℂ) (E := ℂ))
      (hc.trans (map_zero _).symm)
  · refine lp.ext (funext fun n ↦ ?_)
    induction n with
    | zero =>
      have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) hc
      rw [InnerProductSpace.lpRightShift_apply_zero, lp_smul_apply] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hμ
    | succ n ih =>
      have h1 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x (n + 1)) hc
      rw [InnerProductSpace.lpRightShift_apply_succ, ih, lp_smul_apply] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hμ

/-- The unilateral right shift `InnerProductSpace.lpRightShift ℂ ℂ` is Fredholm with extended
index $-1 \le 0$ and global SVEP, yet fails finite descent at $0 \in \sigma(R)$. -/
theorem lpRightShift_svep_witness :
    (InnerProductSpace.lpRightShift ℂ ℂ).HasSVEP ∧
      (InnerProductSpace.lpRightShift ℂ ℂ).IsUpperSemiFredholm ∧
      (InnerProductSpace.lpRightShift ℂ ℂ).IsFredholm ∧
      (InnerProductSpace.lpRightShift ℂ ℂ).extendedIndex = -1 ∧
      ¬ Module.End.HasFiniteDescent
        (InnerProductSpace.lpRightShift ℂ ℂ).toLinearMap := by
  let R := InnerProductSpace.lpRightShift ℂ ℂ
  have hker : R.ker = ⊥ := InnerProductSpace.ker_lpRightShift (𝕜 := ℂ) (E := ℂ)
  have hcoker_eq : (lp (fun _ : ℕ ↦ ℂ) 2 ⧸ R.range) ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofBijective (R.range.liftQ lpCoord0 fun c hc ↦
        (InnerProductSpace.mem_range_lpRightShift_iff c).mp hc)
      ⟨LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun q hq ↦ by
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [Submodule.Quotient.mk_eq_zero]
        exact (InnerProductSpace.mem_range_lpRightShift_iff c).mpr hq,
       fun z ↦ ⟨Submodule.Quotient.mk (lp.single 2 0 z), by simp [lpCoord0]⟩⟩
  have hfred : R.IsFredholm :=
    .of_finite_ker_coker R (by rw [hker]; infer_instance) hcoker_eq.symm.finiteDimensional
  have hidx : R.index = -1 := by
    rw [index_eq_finrank_sub, hker, finrank_bot, hcoker_eq.finrank_eq, Module.finrank_self]
    norm_num
  have hext : R.extendedIndex = -1 := by rw [extendedIndex_of_isFredholm hfred, hidx]; norm_num
  have hnot_dsc : ¬ Module.End.HasFiniteDescent R.toLinearMap := fun hd ↦
    InnerProductSpace.not_surjective_lpRightShift (𝕜 := ℂ) (E := ℂ)
      (hd.bijective_of_injective (InnerProductSpace.injective_lpRightShift (𝕜 := ℂ) (E := ℂ))).2
  exact ⟨hasSVEP_lpRightShift, hfred.isUpperSemiFredholm, hfred, hext, hnot_dsc⟩

/-- The unilateral left shift `InnerProductSpace.lpLeftShift ℂ ℂ` is surjective (hence has finite
descent) and Fredholm of index $+1$, yet fails SVEP on the entire open unit disk (in particular at
$0$), and therefore has infinite ascent. -/
theorem lpLeftShift_nonSVEP_witness :
    (∀ z₀ ∈ Metric.ball (0 : ℂ) 1, ¬ (InnerProductSpace.lpLeftShift ℂ ℂ).HasSVEPAt z₀) ∧
      Metric.ball (0 : ℂ) 1 ⊆ (InnerProductSpace.lpLeftShift ℂ ℂ).svepDefectSet ∧
      (InnerProductSpace.lpLeftShift ℂ ℂ).HasClosedFiniteCoker ∧
      (InnerProductSpace.lpLeftShift ℂ ℂ).IsFredholm ∧
      (InnerProductSpace.lpLeftShift ℂ ℂ).extendedIndex = 1 ∧
      Module.End.HasFiniteDescent (InnerProductSpace.lpLeftShift ℂ ℂ).toLinearMap ∧
      ¬ Module.End.HasFiniteAscent (InnerProductSpace.lpLeftShift ℂ ℂ).toLinearMap := by
  let L := InnerProductSpace.lpLeftShift ℂ ℂ
  have hnot_svep : ∀ z₀ ∈ Metric.ball (0 : ℂ) 1, ¬ L.HasSVEPAt z₀ := by
    intro z₀ hz₀ hSVEP
    obtain ⟨r, hr, hball⟩ := hasSVEPAt_iff.mp hSVEP
    obtain ⟨ρ, hρ0, hρ1, _, hδ, hV_sub_ρ⟩ := lp_ball_shrink hz₀ hr
    let V := Metric.ball z₀ (min r (ρ - ‖z₀‖))
    let f : ℂ → lp (fun _ : ℕ ↦ ℂ) 2 := fun μ ↦ if h : ‖μ‖ < 1 then lpGeomSeq μ h else 0
    have hf_ker : ∀ μ ∈ V,
        (L - μ • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (f μ) = 0 := fun μ hμ ↦ by
      have hμ1 : ‖μ‖ < 1 := (mem_ball_zero_iff.mp (hV_sub_ρ hμ)).trans hρ1
      refine lp.ext (funext fun n ↦ ?_)
      simp only [f, hμ1, ↓reduceDIte, sub_apply, smul_apply, id_apply, FunLike.coe_zero,
        Pi.zero_apply]
      rw [InnerProductSpace.lpLeftShift_apply, lpGeomSeq_apply, lpGeomSeq_apply, pow_succ',
        smul_eq_mul, sub_self]
    have hf0 := hball V Metric.isOpen_ball (Metric.ball_subset_ball (min_le_left _ _))
      f ((analyticOnNhd_lpGeomSeq hρ0 hρ1).mono hV_sub_ρ) hf_ker z₀ (Metric.mem_ball_self hδ)
    have h0_eval := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) hf0
    simp only [f, mem_ball_zero_iff.mp hz₀, ↓reduceDIte, lpGeomSeq_apply, pow_zero,
      FunLike.coe_zero, Pi.zero_apply] at h0_eval
    exact one_ne_zero h0_eval
  have hsurj : Function.Surjective L := InnerProductSpace.surjective_lpLeftShift (𝕜 := ℂ) (E := ℂ)
  have hrange : L.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker_eq : L.ker ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofBijective (lpCoord0.domRestrict L.ker)
      ⟨LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun ⟨c, hc⟩ h0 ↦ by
        have hc_eq := (InnerProductSpace.mem_ker_lpLeftShift_iff_eq_single c).mp hc
        have hc0 : c 0 = 0 := h0; rw [hc0, lp.single_zero] at hc_eq; exact Subtype.ext hc_eq,
       fun z ↦ ⟨⟨lp.single 2 0 z, (InnerProductSpace.mem_ker_lpLeftShift_iff_eq_single _).mpr
          (by simp)⟩, by simp [lpCoord0]⟩⟩
  have hfred : L.IsFredholm :=
    .of_finite_ker_coker L hker_eq.symm.finiteDimensional (by rw [hrange]; infer_instance)
  have hidx : L.index = 1 := by
    have : Subsingleton (lp (fun _ : ℕ ↦ ℂ) 2 ⧸ L.range) := by rw [hrange]; infer_instance
    rw [index_eq_finrank_sub, hker_eq.finrank_eq, Module.finrank_self,
      Module.finrank_zero_of_subsingleton]; norm_num
  have hext : L.extendedIndex = 1 := by rw [extendedIndex_of_isFredholm hfred, hidx]; norm_num
  have hdsc : Module.End.HasFiniteDescent L.toLinearMap := .of_surjective hsurj
  have hnot_asc : ¬ Module.End.HasFiniteAscent L.toLinearMap := fun hasc ↦ by
    have hdsc0 : Module.End.HasFiniteDescent
        (L - (0 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).toLinearMap := by
      simpa only [zero_smul, sub_zero] using hdsc
    have hasc0 : Module.End.HasFiniteAscent
        (L - (0 : ℂ) • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).toLinearMap := by
      simpa only [zero_smul, sub_zero] using hasc
    exact hnot_svep 0 (Metric.mem_ball_self zero_lt_one)
      ((HasFiniteDescent.hasSVEPAt_iff_hasFiniteAscent hdsc0).mpr hasc0)
  exact ⟨hnot_svep, fun z hz ↦ mem_svepDefectSet_iff.mpr (hnot_svep z hz),
    hfred.hasClosedFiniteCoker, hfred, hext, hdsc, hnot_asc⟩

/-- The Banach transpose `precomp ℂ (lpRightShift ℂ ℂ)` has closed finite-codimension range and
extended index $+1$, while failing SVEP on the open unit disk (in particular at $0$). -/
theorem precomp_lpRightShift_nonSVEP_witness :
    (∀ z₀ ∈ Metric.ball (0 : ℂ) 1,
      ¬ (ContinuousLinearMap.precomp ℂ (InnerProductSpace.lpRightShift ℂ ℂ) :
          StrongDual ℂ _ →L[ℂ] StrongDual ℂ _).HasSVEPAt z₀) ∧
      (ContinuousLinearMap.precomp ℂ (InnerProductSpace.lpRightShift ℂ ℂ) :
          StrongDual ℂ _ →L[ℂ] StrongDual ℂ _).HasClosedFiniteCoker ∧
      (ContinuousLinearMap.precomp ℂ (InnerProductSpace.lpRightShift ℂ ℂ) :
          StrongDual ℂ _ →L[ℂ] StrongDual ℂ _).extendedIndex = 1 := by
  let R := InnerProductSpace.lpRightShift ℂ ℂ
  let R' : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    ContinuousLinearMap.precomp ℂ R
  have hcoker' : R'.HasClosedFiniteCoker :=
    (HasClosedFiniteCoker.precomp_iff R).mpr lpRightShift_svep_witness.2.1
  have hext' : R'.extendedIndex = 1 := by
    rw [extendedIndex_precomp R lpRightShift_svep_witness.2.1.isClosed_range,
      lpRightShift_svep_witness.2.2.2.1, neg_neg]
  have hnot_svep : ∀ z₀ ∈ Metric.ball (0 : ℂ) 1, ¬ R'.HasSVEPAt z₀ := by
    intro z₀ hz₀ hSVEP
    obtain ⟨r, hr, hball⟩ := hasSVEPAt_iff.mp hSVEP
    obtain ⟨ρ, hρ0, hρ1, _, hδ, hV_sub_ρ⟩ := lp_ball_shrink hz₀ hr
    let V := Metric.ball z₀ (min r (ρ - ‖z₀‖))
    have hΦ_ker : ∀ μ ∈ V,
        (R' - μ • ContinuousLinearMap.id ℂ (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))
          (lpEvalDual μ) = 0 := fun μ hμ ↦ by
      have hμ1 : ‖μ‖ < 1 := (mem_ball_zero_iff.mp (hV_sub_ρ hμ)).trans hρ1
      ext c; rw [sub_apply, smul_apply, id_apply, zero_apply]
      change lpEvalDual μ (R c) - μ * lpEvalDual μ c = 0
      rw [lpEvalDual_apply hμ1, lpEvalDual_apply hμ1,
        (lp_summable_geom μ hμ1 (R c)).tsum_eq_zero_add,
        InnerProductSpace.lpRightShift_apply_zero, mul_zero, zero_add]
      have hshift : (∑' n : ℕ, μ ^ (n + 1) * R c (n + 1)) = μ * ∑' n : ℕ, μ ^ n * c n := by
        rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
        rw [InnerProductSpace.lpRightShift_apply_succ, pow_succ', mul_assoc]
      rw [hshift, sub_self]
    have hΦ0 := hball V Metric.isOpen_ball (Metric.ball_subset_ball (min_le_left _ _))
      lpEvalDual ((analyticOnNhd_lpEvalDual hρ0 hρ1).mono hV_sub_ρ) hΦ_ker z₀
      (Metric.mem_ball_self hδ)
    have h0_eval := DFunLike.congr_fun hΦ0 (lp.single 2 0 (1 : ℂ))
    rw [lpEvalDual_apply (mem_ball_zero_iff.mp hz₀), zero_apply,
      tsum_eq_single 0 (fun n hn ↦ by simp [lp.single_apply, hn])] at h0_eval
    simp at h0_eval
  exact ⟨hnot_svep, hcoker', hext'⟩

/-- The infinite-multiplicity unilateral shift `ContinuousLinearMap.lpDoubleShift` is upper
semi-Fredholm with extended index $-\infty$ and global SVEP. -/
theorem hasSVEP_lpDoubleShift :
    lpDoubleShift.HasSVEP ∧ lpDoubleShift.IsUpperSemiFredholm ∧
      lpDoubleShift.extendedIndex = ⊥ := by
  have hsvep : lpDoubleShift.HasSVEP := by
    refine hasSVEP_of_forall_ker_eq_bot fun μ ↦ ?_
    rw [Submodule.eq_bot_iff]; intro f hf; rw [LinearMap.mem_ker] at hf
    change (lpDoubleShift - μ • ContinuousLinearMap.id ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2)) f = 0 at hf
    rw [sub_apply, smul_apply, id_apply, sub_eq_zero] at hf
    by_cases hμ : μ = 0
    · subst hμ; rw [zero_smul] at hf
      exact lp.ext <| funext fun ⟨i, j⟩ ↦ by
        have h := congrArg (fun x : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ↦ x (i, j + 1)) hf
        simpa only [lpDoubleShift_apply_succ, FunLike.coe_zero, Pi.zero_apply] using h
    · refine lp.ext (funext fun ⟨i, j⟩ ↦ ?_)
      induction j with
      | zero =>
        have h0 := congrArg (fun x : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ↦ x (i, 0)) hf
        rw [lpDoubleShift_apply_zero, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left hμ
      | succ j ih =>
        have h1 := congrArg (fun x : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 ↦ x (i, j + 1)) hf
        rw [lpDoubleShift_apply_succ, ih, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hμ
  exact ⟨hsvep, isUpperSemiFredholm_lpDoubleShift, extendedIndex_lpDoubleShift⟩

end ShiftWitnesses

end

end ContinuousLinearMap
