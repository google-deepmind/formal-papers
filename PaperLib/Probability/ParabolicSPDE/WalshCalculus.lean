/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Walsh Stochastic Calculus, Centered Gaussian Moments, and Independent White-Noise Families

Extends the whole-line space-time Walsh stochastic integral framework of
`PaperLib.Probability.SingularSPDE.WholeLineSHE` with Burkholder--Davis--Gundy (BDG) $L^p$
moment bounds, adaptedness on sub-horizons, factorization of adapted deterministic-kernel
integrands, centered Gaussian quartic moment identities, independent families of auxiliary
space-time white noises, and $L^p$ Cauchy completeness with almost-sure convergence.

## Main declarations

* `IsWalshIntegralBDG`, `isWalshIntegralBDG_iff`: whole-line Walsh stochastic integral with
  sub-horizon adaptedness, BDG $L^p$ inequalities ($p \ge 2$), and adapted-factor pull-out.
* `IsWalshIntegralBDG.isometry_iterated`, `IsWalshIntegralBDG.inner_isometry_iterated`,
  `IsWalshIntegralBDG.bdg_lp_iterated`, `IsWalshIntegralBDG.isLinePredictableWalshIntegrand_det`:
  iterated-integral isometry, polarized isometry, and BDG bounds on $(0, \infty) \times \mathbb{R}$.
* `isLinePredictableWalshIntegrand_add`, `isLinePredictableWalshIntegrand_sub`,
  `isLinePredictableWalshIntegrand_smul`, `isLinePredictableWalshIntegrand_congr_ae`,
  `isLinePredictableWalshIntegrand_ite_fst_le`, `isLinePredictableWalshIntegrand_ite_fst_gt`,
  `isLinePredictableWalshIntegrand_ite_fst_Ioc`, `walsh_map_sub`,
  `IsLineWalshIntegralFor.congr_ae`, `IsLineWalshIntegralFor.indep_future_comap`: closure of
  predictable Walsh integrands under arithmetic, almost-everywhere congruence, and time slicing,
  subtraction/congruence of Walsh integrals, and filtration independence of future white-noise
  evaluations.
* `not_isWalshIntegralBDG_zero`, `exists_isWalshIntegralBDG_zero_horizon`: non-tautology and
  nontrivial positive witnesses for `IsWalshIntegralBDG`.
* `IsLineSpaceTimeWhiteNoise.hasLaw_gaussianReal`,
  `IsLineWalshIntegralFor.hasLaw_det_gaussianReal`, `HasLaw.add_gaussianReal_of_indepFun`:
  exact centered Gaussian law of white-noise, deterministic Walsh integrals, and independent sums.
* `integral_pow_two_mul_of_hasLaw_gaussianReal_zero`,
  `integral_pow_four_of_hasLaw_gaussianReal_zero`,
  `integral_pow_eight_of_hasLaw_gaussianReal_zero`,
  `integral_pow_sixteen_of_hasLaw_gaussianReal_zero`,
  `integral_pow_four_sub_const_of_hasLaw_gaussianReal_zero`,
  `integral_pow_four_sub_sq_of_hasLaw_gaussianReal_zero`,
  `integral_pow_four_sub_pow_four_le_of_hasLaw_gaussianReal_zero`: centered Gaussian higher
  moment identities and quartic residual bounds.
* `whiteNoiseSigma`, `filtrationSup`, `IsIndepWhiteNoiseFamily`, `isIndepWhiteNoiseFamily_iff`,
  `IsIndepWhiteNoiseFamily.indep_aux_base_aux`,
  `IsIndepWhiteNoiseFamily.indep_sup_aux_of_indep_future`,
  `integral_mul_eq_mul_integral_of_indep`,
  `not_isIndepWhiteNoiseFamily_const_one`, `exists_isIndepWhiteNoiseFamily_nontrivial`:
  independent auxiliary white-noise families, decoupling across disjoint indices, and witnesses.
* `exists_limit_of_summable_eLpNorm_diff`: $L^p$ Cauchy completeness yielding simultaneous $L^p$
  and almost-sure convergence along summable $L^p$-increment sequences.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Walsh Stochastic Integral with BDG Moment Estimates -/

section WalshBDG

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Whole-line Walsh stochastic integral operator on $(0, T] \times \mathbb{R}$ equipped with
sub-horizon adaptedness, Burkholder--Davis--Gundy $L^p$ moment inequalities for $p \ge 2$, and
factorization of adapted $L^2$ multipliers against deterministic future kernels. -/
structure IsWalshIntegralBDG (P : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) : Prop
    extends IsLineWalshIntegralFor P ℱ T W J where
  /-- A predictable Walsh integrand vanishing after time $t$ integrates to an almost surely
  $\mathcal{F}_t$-measurable random variable. -/
  adapted_of_support : ∀ (t : ℝ), 0 ≤ t → ∀ H : ℝ × ℝ → Ω → ℝ,
    IsLinePredictableWalshIntegrand P ℱ T H →
    (∀ z : ℝ × ℝ, t < z.1 → ∀ ω, H z ω = 0) →
    ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ J H =ᵐ[P] Y
  /-- Burkholder--Davis--Gundy and Minkowski $L^p$ inequality for every $p \ge 2$. -/
  bdg_lp : ∀ p : ℝ, 2 ≤ p → ∃ C > (0 : ℝ), ∀ H : ℝ × ℝ → Ω → ℝ,
    IsLinePredictableWalshIntegrand P ℱ T H →
    (∀ z : ℝ × ℝ, MemLp (H z) (ENNReal.ofReal p) P) →
    Integrable (fun z : ℝ × ℝ ↦ (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p))
      posHalfLineSpaceTimeMeasure →
    MemLp (J H) (ENNReal.ofReal p) P ∧
      (∫ ω, |J H ω| ^ p ∂P) ^ (2 / p) ≤
        C * ∫ z, (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p) ∂posHalfLineSpaceTimeMeasure
  /-- Factorization of an $\mathcal{F}_a$-measurable square-integrable factor against a
  deterministic $L^2((a, T] \times \mathbb{R})$ kernel. -/
  pull_out_factor : ∀ (a : ℝ), 0 ≤ a → a ≤ T → ∀ ψ : ℝ × ℝ → ℝ,
    MemLp ψ 2 posHalfLineSpaceTimeMeasure →
    (∀ z : ℝ × ℝ, z.1 ∉ Ioc a T → ψ z = 0) →
    ∀ Y : Ω → ℝ, Measurable[ℱ a] Y → MemLp Y 2 P →
      IsLinePredictableWalshIntegrand P ℱ T (fun z ω ↦ ψ z * Y ω) ∧
        J (fun z ω ↦ ψ z * Y ω) =ᵐ[P] fun ω ↦ Y ω * W ψ ω

/-- Unpacking characterization of `IsWalshIntegralBDG`. -/
@[simp, grind =]
lemma isWalshIntegralBDG_iff (P : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) :
    IsWalshIntegralBDG P ℱ T W J ↔
      IsLineWalshIntegralFor P ℱ T W J ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ H : ℝ × ℝ → Ω → ℝ,
        IsLinePredictableWalshIntegrand P ℱ T H →
        (∀ z : ℝ × ℝ, t < z.1 → ∀ ω, H z ω = 0) →
        ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ J H =ᵐ[P] Y) ∧
      (∀ p : ℝ, 2 ≤ p → ∃ C > (0 : ℝ), ∀ H : ℝ × ℝ → Ω → ℝ,
        IsLinePredictableWalshIntegrand P ℱ T H →
        (∀ z : ℝ × ℝ, MemLp (H z) (ENNReal.ofReal p) P) →
        Integrable (fun z : ℝ × ℝ ↦ (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p))
          posHalfLineSpaceTimeMeasure →
        MemLp (J H) (ENNReal.ofReal p) P ∧
          (∫ ω, |J H ω| ^ p ∂P) ^ (2 / p) ≤
            C * ∫ z, (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p) ∂posHalfLineSpaceTimeMeasure) ∧
      (∀ (a : ℝ), 0 ≤ a → a ≤ T → ∀ ψ : ℝ × ℝ → ℝ,
        MemLp ψ 2 posHalfLineSpaceTimeMeasure →
        (∀ z : ℝ × ℝ, z.1 ∉ Ioc a T → ψ z = 0) →
        ∀ Y : Ω → ℝ, Measurable[ℱ a] Y → MemLp Y 2 P →
          IsLinePredictableWalshIntegrand P ℱ T (fun z ω ↦ ψ z * Y ω) ∧
            J (fun z ω ↦ ψ z * Y ω) =ᵐ[P] fun ω ↦ Y ω * W ψ ω) :=
  ⟨fun h ↦ ⟨h.toIsLineWalshIntegralFor, h.adapted_of_support, h.bdg_lp, h.pull_out_factor⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Every deterministic kernel in $L^2((0, \infty) \times \mathbb{R})$ supported in
$(0, T] \times \mathbb{R}$ is a predictable Walsh integrand. -/
theorem IsWalshIntegralBDG.isLinePredictableWalshIntegrand_det
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsWalshIntegralBDG P ℱ T W J) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) :
    IsLinePredictableWalshIntegrand P ℱ T (fun z _ ↦ ψ z) := by
  have : IsProbabilityMeasure P := hJ.whiteNoise.isProbabilityMeasure
  have h_lp : MemLp (Function.uncurry fun (z : ℝ × ℝ) (_ : Ω) ↦ ψ z) 2
      (posHalfLineSpaceTimeMeasure.prod P) := hψ.comp_fst P
  exact ⟨h_lp, Submodule.le_topologicalClosure _
    (Submodule.subset_span (Or.inl ⟨ψ, hψ, h_lp, hsupp, rfl⟩))⟩

/-- Iterated space-time form of the Itô--Walsh $L^2$-isometry for predictable integrands. -/
theorem IsWalshIntegralBDG.isometry_iterated
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsWalshIntegralBDG P ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand P ℱ T H) :
    ∫ ω, (J H ω) ^ 2 ∂P =
      ∫ s in Ioi (0 : ℝ), ∫ y, ∫ ω, (H (s, y) ω) ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hJ.whiteNoise.isProbabilityMeasure
  have hint : Integrable (fun zω : (ℝ × ℝ) × Ω ↦ (H zω.1 zω.2) ^ 2)
      (posHalfLineSpaceTimeMeasure.prod P) := hH.1.integrable_sq
  rw [(hJ.isometry H hH).2.2, integral_prod _ hint, posHalfLineSpaceTimeMeasure_def,
    integral_prod _ (by simpa [posHalfLineSpaceTimeMeasure_def] using hint.integral_prod_left)]

/-- Iterated space-time form of the Burkholder--Davis--Gundy $L^p$ inequality ($p \ge 2$). -/
theorem IsWalshIntegralBDG.bdg_lp_iterated
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsWalshIntegralBDG P ℱ T W J) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C > (0 : ℝ), ∀ H : ℝ × ℝ → Ω → ℝ,
      IsLinePredictableWalshIntegrand P ℱ T H →
      (∀ z : ℝ × ℝ, MemLp (H z) (ENNReal.ofReal p) P) →
      Integrable (fun z : ℝ × ℝ ↦ (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p))
        posHalfLineSpaceTimeMeasure →
      MemLp (J H) (ENNReal.ofReal p) P ∧
        (∫ ω, |J H ω| ^ p ∂P) ^ (2 / p) ≤
          C * ∫ s in Ioi (0 : ℝ), ∫ y, (∫ ω, |H (s, y) ω| ^ p ∂P) ^ (2 / p) := by
  obtain ⟨C, hC, hbdg⟩ := hJ.bdg_lp p hp
  refine ⟨C, hC, fun H hH hHp hint ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hbdg H hH hHp hint
  refine ⟨hmem, ?_⟩
  have hprod : ∫ z, (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p) ∂posHalfLineSpaceTimeMeasure =
      ∫ s in Ioi (0 : ℝ), ∫ y, (∫ ω, |H (s, y) ω| ^ p ∂P) ^ (2 / p) := by
    rw [posHalfLineSpaceTimeMeasure_def,
      integral_prod _ (by simpa [posHalfLineSpaceTimeMeasure_def] using hint)]
  rwa [hprod] at hle

/-- Non-tautology witness: for every positive horizon $T > 0$, the zero operator does not satisfy
`IsWalshIntegralBDG`. -/
theorem not_isWalshIntegralBDG_zero (P : Measure Ω) (ℱ : Filtration ℝ mΩ) {T : ℝ} (hT : 0 < T)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) : ¬ IsWalshIntegralBDG P ℱ T W (fun _ _ ↦ 0) :=
  fun hJ ↦ not_isLineWalshIntegralFor_zero P ℱ hT W hJ.toIsLineWalshIntegralFor

private lemma exists_isLineSpaceTimeWhiteNoise_measurable_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : (ℝ × ℝ → ℝ) → Ω → ℝ),
      IsLineSpaceTimeWhiteNoise P W ∧ ∀ φ : ℝ × ℝ → ℝ, Measurable (W φ) := by
  obtain ⟨Ω, hN, mΩ, P, W, hW⟩ := exists_isLineSpaceTimeWhiteNoise_nontrivial
  let W' : (ℝ × ℝ → ℝ) → Ω → ℝ := fun φ ↦ (hW.memLp_two φ).aestronglyMeasurable.mk (W φ)
  have hcongr : ∀ φ, W φ =ᵐ[P] W' φ := fun φ ↦ (hW.memLp_two φ).aestronglyMeasurable.ae_eq_mk
  exact ⟨Ω, hN, mΩ, P, W', hW.congr hcongr,
    fun φ ↦ (hW.memLp_two φ).aestronglyMeasurable.stronglyMeasurable_mk.measurable⟩

private lemma lineWalshPredictableSubspace_zero_eq_bot (P : Measure Ω) (ℱ : Filtration ℝ mΩ) :
    lineWalshPredictableSubspace P ℱ 0 = ⊥ := by
  have hclosed : IsClosed ((⊥ : Submodule ℝ (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod P))) :
      Set (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod P))) := by
    simp [Submodule.bot_coe]
  refine eq_bot_iff.2
    (Submodule.topologicalClosure_minimal (s := _) (t := ⊥) (Submodule.span_le.2 ?_) hclosed)
  rintro u (⟨ψ, _, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hb, _, _, _, rfl⟩)
  · simp only [SetLike.mem_coe, Submodule.mem_bot]
    rw [Lp.ext_iff]
    filter_upwards [h_lp.coeFn_toLp, Lp.coeFn_zero ℝ 2 (posHalfLineSpaceTimeMeasure.prod P)]
      with p hp1 hp2
    rw [hp1, hp2, Pi.zero_apply]
    exact hsupp p.1 (by simp)
  · simp only [SetLike.mem_coe, Submodule.mem_bot]
    rw [Lp.ext_iff]
    filter_upwards [h_lp.coeFn_toLp, Lp.coeFn_zero ℝ 2 (posHalfLineSpaceTimeMeasure.prod P)]
      with p hp1 hp2
    rw [hp1, hp2, Pi.zero_apply]
    have ha0 : a = 0 := le_antisymm (hab.trans hb) ha
    have hb0 : b = 0 := le_antisymm hb (ha.trans hab)
    subst ha0; subst hb0
    simp [show ∀ x : ℝ, ¬ (0 < x ∧ x ≤ 0) from fun x h ↦ not_lt_of_ge h.2 h.1]

/-- Positive `[Nontrivial]` witness: a canonical whole-line space-time white noise equipped with
its natural causal filtration satisfies `IsWalshIntegralBDG` at horizon $T = 0$. -/
theorem exists_isWalshIntegralBDG_zero_horizon :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ),
      IsWalshIntegralBDG P ℱ 0 W J := by
  obtain ⟨Ω, hN, mΩ, P, W, hW, hWmeas⟩ := exists_isLineSpaceTimeWhiteNoise_measurable_nontrivial
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let Past (t : ℝ) : Type :=
    {φ : ℝ × ℝ → ℝ // MemLp φ 2 posHalfLineSpaceTimeMeasure ∧ ∀ z : ℝ × ℝ, t < z.1 → φ z = 0}
  let ℱ : Filtration ℝ mΩ :=
    { seq := fun t ↦ ⨆ φ : Past t, MeasurableSpace.comap (W φ.val) inferInstance
      mono' := fun t₁ t₂ hle ↦ iSup_le fun φ ↦
        le_iSup_of_le (⟨φ.val, φ.property.1, fun z hz ↦ φ.property.2 z
            (hle.trans_lt hz)⟩ : Past t₂) le_rfl
      le' := fun t ↦ iSup_le fun φ ↦ (hWmeas φ.val).comap_le }
  have hline : IsLineWalshIntegralFor P ℱ 0 W (fun _ _ ↦ 0) :=
    { whiteNoise := hW
      causal_past := fun t _ ψ hψ hsupp ↦
        ⟨W ψ, Measurable.of_comap_le (le_iSup_of_le (⟨ψ, hψ, hsupp⟩ : Past t) le_rfl),
          EventuallyEq.rfl⟩
      indep_future := fun t _ ψ hψ hsupp A hA ↦ by
        have hcomp_eq : (W ∘ Sum.elim (fun _ : Unit ↦ ψ) fun φ : Past t ↦ φ.val) =
            Sum.elim (fun _ : Unit ↦ W ψ) (fun φ : Past t ↦ W φ.val) := by
          ext x
          cases x <;> rfl
        have hgp :
            IsGaussianProcess (Sum.elim (fun _ : Unit ↦ W ψ) (fun φ : Past t ↦ W φ.val)) P := by
          rw [← hcomp_eq]
          exact hW.isGaussianProcess.comp_right (Sum.elim (fun _ : Unit ↦ ψ) fun φ : Past t ↦ φ.val)
        have hind : IndepFun (fun ω (_ : Unit) ↦ W ψ ω) (fun ω (φ : Past t) ↦ W φ.val ω) P :=
          hgp.indepFun_of_covariance_eq_zero (fun _ ↦ (hWmeas ψ).aemeasurable)
            (fun φ ↦ (hWmeas φ.val).aemeasurable) fun _ φ ↦ by
              rw [hW.covariance_eq hψ φ.property.1]
              have hzero : (fun z : ℝ × ℝ ↦ ψ z * φ.val z) = 0 := funext fun z ↦ by
                by_cases hz : z.1 ≤ t
                · simp [hsupp z hz]
                · simp [φ.property.2 z (lt_of_not_ge hz)]
              simp [hzero]
        have hind_eval : IndepFun (W ψ) (fun ω (φ : Past t) ↦ W φ.val ω) P :=
          hind.comp (measurable_pi_apply ()) measurable_id
        have hle_comap :
            ℱ t ≤ MeasurableSpace.comap (fun ω (φ : Past t) ↦ W φ.val ω) inferInstance := by
          refine iSup_le fun φ ↦ ?_
          change MeasurableSpace.comap
            ((fun f : Past t → ℝ ↦ f φ) ∘ (fun ω (g : Past t) ↦ W g.val ω))
            inferInstance ≤ _
          rw [← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_pi_apply φ).comap_le
        have hInd : Indep (MeasurableSpace.comap (W ψ) inferInstance) (ℱ t) P :=
          indep_of_indep_of_le_right hind_eval hle_comap
        exact indep_of_indep_of_le_right hInd
          ((measurable_const.indicator hA).comap_le)
      det_eq := fun ψ _ hsupp ↦ by
        have hψ0 : ψ = 0 := funext fun z ↦ hsupp z (by simp)
        subst hψ0
        exact hW.map_zero.symm
      rect_eq := fun a b ha hab hb φ _ Y _ _ ↦ by
        have ha0 : a = 0 := le_antisymm (hab.trans hb) ha
        have hb0 : b = 0 := le_antisymm hb (ha.trans hab)
        subst ha0; subst hb0
        have hker : (fun z : ℝ × ℝ ↦ if (0 : ℝ) < z.1 ∧ z.1 ≤ 0 then φ z.2 else 0) = 0 :=
          funext fun z ↦ by simp [show ¬ ((0 : ℝ) < z.1 ∧ z.1 ≤ 0) by intro h; linarith]
        rw [hker]
        filter_upwards [hW.map_zero] with ω hω
        simp [hω]
      map_add := fun _ _ _ _ ↦ EventuallyEq.of_eq (by ext; simp)
      map_smul := fun _ _ _ ↦ EventuallyEq.of_eq (by ext; simp)
      isometry := fun H hH ↦ by
        refine ⟨MemLp.zero, by simp, ?_⟩
        have hmem := hH.2
        rw [lineWalshPredictableSubspace_zero_eq_bot, Submodule.mem_bot] at hmem
        have hae : Function.uncurry H =ᵐ[posHalfLineSpaceTimeMeasure.prod P] 0 := by
          filter_upwards [hH.1.coeFn_toLp,
            (Lp.ext_iff.1 hmem), Lp.coeFn_zero ℝ 2 (posHalfLineSpaceTimeMeasure.prod P)]
            with zω h1 h2 h3
          exact h1.symm.trans (h2.trans h3)
        have hsq : (fun zω : (ℝ × ℝ) × Ω ↦ (H zω.1 zω.2) ^ 2) =ᵐ[posHalfLineSpaceTimeMeasure.prod P]
            0 := by
          filter_upwards [hae] with zω hzω
          change H zω.1 zω.2 = 0 at hzω
          simp [hzω]
        rw [integral_congr_ae hsq]
        simp }
  refine ⟨Ω, hN, mΩ, P, ℱ, W, fun _ _ ↦ 0, hline,
    fun t _ _ _ _ ↦ ⟨0, measurable_const, EventuallyEq.rfl⟩,
    fun p hp ↦ ⟨1, one_pos, fun H _ _ _ ↦ ⟨MemLp.zero, ?_⟩⟩,
    fun a ha ha0 ψ _ hsupp Y _ _ ↦ ?_⟩
  · have hpos : 0 < 2 / p := div_pos two_pos (by linarith)
    have hnonneg : 0 ≤ ∫ z, (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p) ∂posHalfLineSpaceTimeMeasure :=
      integral_nonneg fun z ↦ Real.rpow_nonneg
        (integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    have hzero : (∫ _ : Ω, |(0 : ℝ)| ^ p ∂P) ^ (2 / p) = 0 := by
      simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow hpos.ne']
    linarith
  · have hψ0 : ψ = 0 := funext fun z ↦ hsupp z (by
      intro hz; exact absurd (hz.1.trans_le hz.2) (by linarith))
    subst hψ0
    have hfun0 : (fun (z : ℝ × ℝ) (ω : Ω) ↦ (0 : ℝ × ℝ → ℝ) z * Y ω) = 0 := by
      ext z ω; simp
    refine ⟨hfun0 ▸ isLinePredictableWalshIntegrand_zero P ℱ 0, ?_⟩
    filter_upwards [hW.map_zero] with ω hω
    simp [hω]

/-- Sum of two predictable whole-line Walsh integrands is predictable. -/
theorem isLinePredictableWalshIntegrand_add {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hH₁ : IsLinePredictableWalshIntegrand P ℱ T H₁)
    (hH₂ : IsLinePredictableWalshIntegrand P ℱ T H₂) :
    IsLinePredictableWalshIntegrand P ℱ T (H₁ + H₂) :=
  ⟨hH₁.1.add hH₂.1, by
    rw [show (hH₁.1.add hH₂.1).toLp (Function.uncurry (H₁ + H₂)) =
        hH₁.1.toLp (Function.uncurry H₁) + hH₂.1.toLp (Function.uncurry H₂) from
      MemLp.toLp_add hH₁.1 hH₂.1]
    exact (lineWalshPredictableSubspace P ℱ T).add_mem hH₁.2 hH₂.2⟩

/-- Difference of two predictable whole-line Walsh integrands is predictable. -/
theorem isLinePredictableWalshIntegrand_sub {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hH₁ : IsLinePredictableWalshIntegrand P ℱ T H₁)
    (hH₂ : IsLinePredictableWalshIntegrand P ℱ T H₂) :
    IsLinePredictableWalshIntegrand P ℱ T (H₁ - H₂) :=
  ⟨hH₁.1.sub hH₂.1, by
    rw [show (hH₁.1.sub hH₂.1).toLp (Function.uncurry (H₁ - H₂)) =
        hH₁.1.toLp (Function.uncurry H₁) - hH₂.1.toLp (Function.uncurry H₂) from
      MemLp.toLp_sub hH₁.1 hH₂.1]
    exact (lineWalshPredictableSubspace P ℱ T).sub_mem hH₁.2 hH₂.2⟩

/-- Scalar multiple of a predictable whole-line Walsh integrand is predictable. -/
theorem isLinePredictableWalshIntegrand_smul {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} (c : ℝ) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand P ℱ T H) :
    IsLinePredictableWalshIntegrand P ℱ T (c • H) :=
  ⟨hH.1.const_smul c, by
    rw [show (hH.1.const_smul c).toLp (Function.uncurry (c • H)) =
        c • hH.1.toLp (Function.uncurry H) from MemLp.toLp_const_smul c hH.1]
    exact (lineWalshPredictableSubspace P ℱ T).smul_mem c hH.2⟩

/-- Almost-everywhere congruence on the product space-time-probability space preserves
`IsLinePredictableWalshIntegrand`. -/
theorem isLinePredictableWalshIntegrand_congr_ae {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hH₁ : IsLinePredictableWalshIntegrand P ℱ T H₁)
    (hae : Function.uncurry H₁ =ᵐ[posHalfLineSpaceTimeMeasure.prod P] Function.uncurry H₂) :
    IsLinePredictableWalshIntegrand P ℱ T H₂ := by
  have hmem₂ : MemLp (Function.uncurry H₂) 2 (posHalfLineSpaceTimeMeasure.prod P) :=
    hH₁.1.ae_eq hae
  refine ⟨hmem₂, ?_⟩
  rw [show hmem₂.toLp (Function.uncurry H₂) = hH₁.1.toLp (Function.uncurry H₁) from
    Lp.ext (hmem₂.coeFn_toLp.trans (hae.symm.trans hH₁.1.coeFn_toLp.symm))]
  exact hH₁.2

/-- Almost-sure linearity of the Walsh integral under subtraction. -/
theorem walsh_map_sub {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor P ℱ T W J) {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hH₁ : IsLinePredictableWalshIntegrand P ℱ T H₁)
    (hH₂ : IsLinePredictableWalshIntegrand P ℱ T H₂) :
    J (H₁ - H₂) =ᵐ[P] J H₁ - J H₂ := by
  have hneg : IsLinePredictableWalshIntegrand P ℱ T (-H₂) := by
    simpa [neg_one_smul] using isLinePredictableWalshIntegrand_smul (-1 : ℝ) hH₂
  have hadd := hJ.map_add H₁ (-H₂) hH₁ hneg
  rw [← sub_eq_add_neg] at hadd
  filter_upwards [hadd, show J (-H₂) =ᵐ[P] -J H₂ from by
    simpa [neg_one_smul] using hJ.map_smul (-1 : ℝ) H₂ hH₂] with ω h1 h2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at h1 h2 ⊢
  linarith

/-- Two predictable Walsh integrands that agree almost everywhere on $(0, \infty) \times \mathbb{R}
\times \Omega$ have almost-surely equal Walsh stochastic integrals. -/
theorem IsLineWalshIntegralFor.congr_ae {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor P ℱ T W J) {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hH₁ : IsLinePredictableWalshIntegrand P ℱ T H₁)
    (hae : Function.uncurry H₁ =ᵐ[posHalfLineSpaceTimeMeasure.prod P] Function.uncurry H₂) :
    J H₁ =ᵐ[P] J H₂ := by
  have hH₂ : IsLinePredictableWalshIntegrand P ℱ T H₂ :=
    isLinePredictableWalshIntegrand_congr_ae hH₁ hae
  have hsub := walsh_map_sub hJ hH₁ hH₂
  have hiso := (hJ.isometry (H₁ - H₂) (isLinePredictableWalshIntegrand_sub hH₁ hH₂)).2.2
  have hzero_int : ∫ ω, (J (H₁ - H₂) ω) ^ 2 ∂P = 0 := by
    rw [hiso]
    calc ∫ q, ((H₁ - H₂) q.1 q.2) ^ 2 ∂posHalfLineSpaceTimeMeasure.prod P
        = ∫ _ : (ℝ × ℝ) × Ω, (0 : ℝ) ∂posHalfLineSpaceTimeMeasure.prod P :=
          integral_congr_ae (hae.mono fun q hq ↦ by
            change (H₁ q.1 q.2 - H₂ q.1 q.2) ^ 2 = 0
            change H₁ q.1 q.2 = H₂ q.1 q.2 at hq
            simp [hq])
      _ = 0 := integral_zero _ _
  have hsq_ae : (fun ω ↦ (J (H₁ - H₂) ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hJ.isometry (H₁ - H₂) (isLinePredictableWalshIntegrand_sub hH₁ hH₂)).1.integrable_sq).mp
      hzero_int
  filter_upwards [hsub, hsq_ae] with ω hω h0
  have hdiff : J (H₁ - H₂) ω = 0 := sq_eq_zero_iff.mp h0
  rw [hdiff] at hω
  exact sub_eq_zero.mp hω.symm

/-- Restricting a predictable Walsh integrand to the past time region $\{s \le t_0\}$ preserves
predictability. -/
theorem isLinePredictableWalshIntegrand_ite_fst_le {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T t₀ : ℝ} {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand P ℱ T H) :
    IsLinePredictableWalshIntegrand P ℱ T (fun z ω ↦ if z.1 ≤ t₀ then H z ω else 0) := by
  let μ := posHalfLineSpaceTimeMeasure.prod P
  let S : Set ((ℝ × ℝ) × Ω) := {q | q.1.1 ≤ t₀}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.comp measurable_fst) measurable_const
  let Rfun : Lp ℝ 2 μ → Lp ℝ 2 μ :=
    fun u ↦ ((Lp.memLp u).indicator hS.nullMeasurableSet).toLp _
  have hR_coe : ∀ u : Lp ℝ 2 μ, (Rfun u : (ℝ × ℝ) × Ω → ℝ) =ᵐ[μ] S.indicator u := fun u ↦
    ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp
  have hR_apply : ∀ (f : (ℝ × ℝ) × Ω → ℝ) (hf : MemLp f 2 μ),
      Rfun (hf.toLp f) = (hf.indicator hS.nullMeasurableSet).toLp (S.indicator f) := fun f hf ↦
    Lp.ext <| (hR_coe (hf.toLp f)).mp <| ((hf.indicator hS.nullMeasurableSet).coeFn_toLp).mp <|
      hf.coeFn_toLp.mono fun q h3 h2 h1 ↦ by
        rw [h1, h2]; by_cases hq : q ∈ S <;> simp [hq, h3]
  have hR_add : ∀ u v : Lp ℝ 2 μ, Rfun (u + v) = Rfun u + Rfun v := fun u v ↦ Lp.ext <| by
    filter_upwards [hR_coe (u + v), hR_coe u, hR_coe v, Lp.coeFn_add (Rfun u) (Rfun v),
      Lp.coeFn_add u v] with q h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3]
    by_cases hq : q ∈ S <;>
      [simpa only [Set.indicator_of_mem hq, Pi.add_apply] using h5; simp [hq]]
  have hR_smul : ∀ (c : ℝ) (u : Lp ℝ 2 μ), Rfun (c • u) = c • Rfun u := fun c u ↦ Lp.ext <| by
    filter_upwards [hR_coe (c • u), hR_coe u, Lp.coeFn_smul c (Rfun u),
      Lp.coeFn_smul c u] with q h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h2]
    by_cases hq : q ∈ S <;>
      [simpa only [Set.indicator_of_mem hq, Pi.smul_apply] using h4; simp [hq]]
  let R : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    LinearMap.mkContinuous ⟨⟨Rfun, hR_add⟩, hR_smul⟩ 1 fun u ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top ?_
      rw [eLpNorm_congr_ae (hR_coe u)]
      exact eLpNorm_mono_ae ((Lp.aestronglyMeasurable u).indicator hS) (.of_forall fun q ↦ by
        by_cases hq : q ∈ S <;> simp [hq])
  have hR_mem : ∀ u ∈ lineWalshPredictableSubspace P ℱ T,
      R u ∈ lineWalshPredictableSubspace P ℱ T := fun u hu ↦ by
    let G := {v : Lp ℝ 2 μ |
      (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
        (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 μ),
        (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ v = h_lp.toLp _) ∨
      ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
        (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
          if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2 μ),
        0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧ Measurable[ℱ a] Y ∧
          MemLp Y ⊤ P ∧ v = h_lp.toLp _}
    have hgen : ∀ v ∈ G, R v ∈ lineWalshPredictableSubspace P ℱ T := by
      rintro v (⟨ψ, hψ, hlp, hsupp, rfl⟩ | ⟨a, b, φ, Y, hlp, ha, hab, hbT, hφ, hYm, hYtop, rfl⟩)
      · let ψ' : ℝ × ℝ → ℝ := fun z ↦ if z.1 ≤ t₀ then ψ z else 0
        have hψ' : MemLp ψ' 2 posHalfLineSpaceTimeMeasure :=
          (hψ.indicator (measurableSet_le measurable_fst
            (measurable_const (a := t₀))).nullMeasurableSet).ae_eq
            (.of_forall fun z ↦ by by_cases hz : z.1 ≤ t₀ <;> simp [ψ', hz])
        have hlp' : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ' p.1) 2 μ :=
          (hlp.indicator hS.nullMeasurableSet).ae_eq
            (.of_forall fun p ↦ by by_cases hp : p.1.1 ≤ t₀ <;> simp [ψ', S, hp])
        change Rfun (hlp.toLp _) ∈ _
        rw [hR_apply _ hlp, show (hlp.indicator hS.nullMeasurableSet).toLp _ =
            hlp'.toLp (fun p ↦ ψ' p.1) from Lp.ext (by
              filter_upwards [(hlp.indicator hS.nullMeasurableSet).coeFn_toLp, hlp'.coeFn_toLp]
                with p hp1 hp2
              rw [hp1, hp2]; by_cases hp : p.1.1 ≤ t₀ <;> simp [ψ', S, hp])]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨ψ', hψ', hlp',
          fun z hz ↦ by simp [ψ', hsupp z hz], rfl⟩))
      · change Rfun (hlp.toLp _) ∈ _
        by_cases hat : a < t₀
        · let b' := min b t₀
          have hlp' : MemLp (fun p : (ℝ × ℝ) × Ω ↦
              if a < p.1.1 ∧ p.1.1 ≤ b' then φ p.1.2 * Y p.2 else 0) 2 μ :=
            (hlp.indicator hS.nullMeasurableSet).ae_eq (.of_forall fun p ↦ by
              by_cases h1 : p.1.1 ≤ t₀ <;> by_cases h2 : a < p.1.1 <;>
                by_cases h3 : p.1.1 ≤ b <;> simp [S, b', h1, h2, h3])
          rw [hR_apply _ hlp, show (hlp.indicator hS.nullMeasurableSet).toLp _ = hlp'.toLp _ from
            Lp.ext (by
              filter_upwards [(hlp.indicator hS.nullMeasurableSet).coeFn_toLp, hlp'.coeFn_toLp]
                with p hp1 hp2
              rw [hp1, hp2]; by_cases h1 : p.1.1 ≤ t₀ <;> by_cases h2 : a < p.1.1 <;>
                by_cases h3 : p.1.1 ≤ b <;> simp [S, b', h1, h2, h3])]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr
            ⟨a, b', φ, Y, hlp', ha, le_min hab hat.le, (min_le_left _ _).trans hbT, hφ, hYm,
              hYtop, rfl⟩))
        · rw [hR_apply _ hlp, show (hlp.indicator hS.nullMeasurableSet).toLp _ = 0 from Lp.ext (by
            filter_upwards [(hlp.indicator hS.nullMeasurableSet).coeFn_toLp, Lp.coeFn_zero ℝ 2 μ]
              with p hp h0
            rw [hp, h0]; by_cases h1 : p.1.1 ≤ t₀
            · simp [S, h1, show ¬ a < p.1.1 by linarith]
            · simp [S, h1])]
          exact (lineWalshPredictableSubspace P ℱ T).zero_mem
    have hspan : (Submodule.span ℝ G).map R.toLinearMap ≤ lineWalshPredictableSubspace P ℱ T :=
      Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr hgen)
    exact (Submodule.isClosed_topologicalClosure _).closure_subset_iff.mpr
      (by rintro _ ⟨x, hx, rfl⟩; exact hspan ⟨x, hx, rfl⟩)
      (image_closure_subset_closure_image R.continuous ⟨u, hu, rfl⟩)
  have hmem : MemLp (Function.uncurry fun z ω ↦ if z.1 ≤ t₀ then H z ω else 0) 2 μ :=
    (hH.1.indicator hS.nullMeasurableSet).ae_eq (.of_forall fun p ↦ by
      by_cases hp : p.1.1 ≤ t₀ <;> simp [S, hp, Function.uncurry])
  refine ⟨hmem, ?_⟩
  rw [show hmem.toLp _ = R (hH.1.toLp (Function.uncurry H)) from by
    change _ = Rfun _; rw [hR_apply _ hH.1]
    exact Lp.ext (by
      filter_upwards [hmem.coeFn_toLp, (hH.1.indicator hS.nullMeasurableSet).coeFn_toLp]
        with p hp1 hp2
      rw [hp1, hp2]; by_cases hp : p.1.1 ≤ t₀ <;> simp [S, hp, Function.uncurry])]
  exact hR_mem _ hH.2

/-- Restricting a predictable Walsh integrand to the future time region $\{t_0 < s\}$ preserves
predictability. -/
theorem isLinePredictableWalshIntegrand_ite_fst_gt {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T t₀ : ℝ} {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand P ℱ T H) :
    IsLinePredictableWalshIntegrand P ℱ T (fun z ω ↦ if t₀ < z.1 then H z ω else 0) := by
  convert isLinePredictableWalshIntegrand_sub hH
    (isLinePredictableWalshIntegrand_ite_fst_le (t₀ := t₀) hH) using 1
  ext z ω; by_cases hz : t₀ < z.1
  · simp [hz, not_le.mpr hz]
  · simp [hz, not_lt.mp hz]

/-- Restricting a predictable Walsh integrand to a half-open time slab $(a, b]$ preserves
predictability. -/
theorem isLinePredictableWalshIntegrand_ite_fst_Ioc {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T a b : ℝ} {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand P ℱ T H) :
    IsLinePredictableWalshIntegrand P ℱ T
      (fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then H z ω else 0) := by
  convert isLinePredictableWalshIntegrand_ite_fst_gt (t₀ := a)
    (isLinePredictableWalshIntegrand_ite_fst_le (t₀ := b) hH) using 1
  ext z ω
  by_cases ha : a < z.1 <;> by_cases hb : z.1 ≤ b <;> simp [ha, hb]

/-- Polarized Itô--Walsh $L^2$-isometry for predictable Walsh integrands:
$\mathbb{E}[J(H_1) J(H_2)] =
\int_0^\infty \int_{\mathbb{R}} \mathbb{E}[H_1(s, y) H_2(s, y)]\,dy\,ds$. -/
theorem IsWalshIntegralBDG.inner_isometry_iterated {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsWalshIntegralBDG P ℱ T W J) {H₁ H₂ : ℝ × ℝ → Ω → ℝ}
    (hH₁ : IsLinePredictableWalshIntegrand P ℱ T H₁)
    (hH₂ : IsLinePredictableWalshIntegrand P ℱ T H₂) :
    ∫ ω, J H₁ ω * J H₂ ω ∂P =
      ∫ s in Ioi (0 : ℝ), ∫ y, ∫ ω, H₁ (s, y) ω * H₂ (s, y) ω ∂P := by
  have : IsProbabilityMeasure P := hJ.whiteNoise.isProbabilityMeasure
  let μ := posHalfLineSpaceTimeMeasure.prod P
  have h1 := (hJ.isometry H₁ hH₁).1
  have h2 := (hJ.isometry H₂ hH₂).1
  have hprod_int : Integrable (fun q : (ℝ × ℝ) × Ω ↦ H₁ q.1 q.2 * H₂ q.1 q.2) μ :=
    hH₁.1.integrable_mul hH₂.1
  have hadd_eq : ∫ ω, (J H₁ ω + J H₂ ω) ^ 2 ∂P = ∫ q, (H₁ q.1 q.2 + H₂ q.1 q.2) ^ 2 ∂μ :=
    (integral_congr_ae ((hJ.map_add H₁ H₂ hH₁ hH₂).symm.mono
      fun _ hω ↦ congrArg (· ^ 2) hω)).trans
      (hJ.isometry (H₁ + H₂) (isLinePredictableWalshIntegrand_add hH₁ hH₂)).2.2
  have hsub_eq : ∫ ω, (J H₁ ω - J H₂ ω) ^ 2 ∂P = ∫ q, (H₁ q.1 q.2 - H₂ q.1 q.2) ^ 2 ∂μ :=
    (integral_congr_ae ((walsh_map_sub hJ.toIsLineWalshIntegralFor hH₁ hH₂).symm.mono
      fun _ hω ↦ congrArg (· ^ 2) hω)).trans
      (hJ.isometry (H₁ - H₂) (isLinePredictableWalshIntegrand_sub hH₁ hH₂)).2.2
  have hLHS : 4 * ∫ ω, J H₁ ω * J H₂ ω ∂P =
      ∫ ω, (J H₁ ω + J H₂ ω) ^ 2 ∂P - ∫ ω, (J H₁ ω - J H₂ ω) ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_sub
      (show Integrable (fun ω ↦ (J H₁ ω + J H₂ ω) ^ 2) P from (h1.add h2).integrable_sq)
      (show Integrable (fun ω ↦ (J H₁ ω - J H₂ ω) ^ 2) P from (h1.sub h2).integrable_sq)]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hRHS : 4 * ∫ q, H₁ q.1 q.2 * H₂ q.1 q.2 ∂μ =
      ∫ q, (H₁ q.1 q.2 + H₂ q.1 q.2) ^ 2 ∂μ - ∫ q, (H₁ q.1 q.2 - H₂ q.1 q.2) ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_sub
      (show Integrable (fun q : (ℝ × ℝ) × Ω ↦ (H₁ q.1 q.2 + H₂ q.1 q.2) ^ 2) μ from
        (hH₁.1.add hH₂.1).integrable_sq)
      (show Integrable (fun q : (ℝ × ℝ) × Ω ↦ (H₁ q.1 q.2 - H₂ q.1 q.2) ^ 2) μ from
        (hH₁.1.sub hH₂.1).integrable_sq)]
    exact integral_congr_ae (.of_forall fun q ↦ by ring)
  have hμ : ∫ ω, J H₁ ω * J H₂ ω ∂P = ∫ q, H₁ q.1 q.2 * H₂ q.1 q.2 ∂μ := by linarith
  rw [hμ, integral_prod _ hprod_int, posHalfLineSpaceTimeMeasure_def,
    integral_prod _ (by simpa [posHalfLineSpaceTimeMeasure_def] using hprod_int.integral_prod_left)]

/-- Any white-noise evaluation `W ψ` supported strictly after time $t$ is independent of the
past filtration $\sigma$-algebra $\mathcal{F}_t$. -/
theorem IsLineWalshIntegralFor.indep_future_comap {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor P ℱ T W J) {t : ℝ} (ht : 0 ≤ t) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) :
    Indep (MeasurableSpace.comap (W ψ) inferInstance) (ℱ t) P := by
  have : IsProbabilityMeasure P := hJ.whiteNoise.isProbabilityMeasure
  rw [Indep_iff]
  rintro _ A ⟨B, hB, rfl⟩ hA
  have hind := hJ.indep_future t ht ψ hψ hsupp A hA
  have hA_eq : (A.indicator (fun _ : Ω ↦ (1 : ℝ))) ⁻¹' ({1} : Set ℝ) = A := by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  have h := hind.measure_inter_preimage_eq_mul B ({1} : Set ℝ) hB (measurableSet_singleton 1)
  rwa [hA_eq] at h

end WalshBDG

/-! ### Deterministic Gaussian Law and Centered Higher Moments -/

section GaussianMoments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Every $L^2((0, \infty) \times \mathbb{R})$ test-function evaluation of a whole-line space-time
white noise has exact centered real Gaussian law with variance $\int \varphi^2$. -/
theorem IsLineSpaceTimeWhiteNoise.hasLaw_gaussianReal {P : Measure Ω}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsLineSpaceTimeWhiteNoise P W)
    {φ : ℝ × ℝ → ℝ} (hφ : MemLp φ 2 posHalfLineSpaceTimeMeasure) :
    HasLaw (W φ)
      (gaussianReal 0 (∫ z, φ z ^ 2 ∂posHalfLineSpaceTimeMeasure).toNNReal) P where
  aemeasurable := (hW.isGaussianProcess.hasGaussianLaw_eval φ).aemeasurable
  map_eq := by
    have hG := hW.isGaussianProcess.hasGaussianLaw_eval φ
    have hmean : P[W φ] = 0 := hW.integral_eq_zero φ hφ
    have hvar : Var[W φ; P] = ∫ z, φ z ^ 2 ∂posHalfLineSpaceTimeMeasure := by
      rw [← covariance_self hG.aemeasurable, hW.covariance_eq hφ hφ]
      simp_rw [sq]
    rw [hG.map_eq_gaussianReal, hmean, hvar]

/-- A deterministic Walsh stochastic integral on $(0, T] \times \mathbb{R}$ has exact centered real
Gaussian law with variance $\int \varphi^2$. -/
theorem IsLineWalshIntegralFor.hasLaw_det_gaussianReal {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor P ℱ T W J) {φ : ℝ × ℝ → ℝ}
    (hφ : MemLp φ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → φ z = 0) :
    HasLaw (J (fun z _ ↦ φ z))
      (gaussianReal 0 (∫ z, φ z ^ 2 ∂posHalfLineSpaceTimeMeasure).toNNReal) P :=
  (hJ.whiteNoise.hasLaw_gaussianReal hφ).congr (hJ.det_eq φ hφ hsupp)

/-- Sum of two independent real Gaussian random variables is Gaussian with summed mean and
variance. -/
theorem HasLaw.add_gaussianReal_of_indepFun {P : Measure Ω} {X Y : Ω → ℝ}
    {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0}
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P)
    (hind : IndepFun X Y P) :
    HasLaw (X + Y) (gaussianReal (m₁ + m₂) (v₁ + v₂)) P :=
  ⟨hX.aemeasurable.add hY.aemeasurable, gaussianReal_add_gaussianReal_of_indepFun hind hX hY⟩

/-- Every finite $L^p$ moment of a real Gaussian random variable is finite. -/
lemma HasLaw.memLp_of_gaussianReal {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) P) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp X p P :=
  hX.memLp (memLp_id_gaussianReal' p hp)

/-- Every integer power of a real Gaussian random variable is integrable. -/
lemma HasLaw.integrable_pow_of_gaussianReal {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) P) (k : ℕ) : Integrable (fun ω ↦ X ω ^ k) P := by
  by_cases hk : k = 0
  · subst hk
    have : IsProbabilityMeasure P := hX.isProbabilityMeasure
    simp
  · have hmem := hX.memLp_of_gaussianReal (p := (k : ℝ≥0∞)) (ENNReal.natCast_ne_top k)
    have hnorm := hmem.integrable_norm_pow (Nat.pos_of_ne_zero hk).ne'
    refine hnorm.mono' (hX.aemeasurable.pow_const k).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦ by simp [norm_pow]

/-- Even raw moment identity $\mathbb{E}[X^{2n}] = v^n (2n - 1)!!$ for $X \sim \mathcal{N}(0, v)$.
-/
theorem integral_pow_two_mul_of_hasLaw_gaussianReal_zero {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (n : ℕ) :
    ∫ ω, X ω ^ (2 * n) ∂P = (v : ℝ) ^ n * (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  have hcomp : ∫ ω, X ω ^ (2 * n) ∂P = ∫ x, x ^ (2 * n) ∂gaussianReal 0 v :=
    hX.integral_comp (f := fun x : ℝ ↦ x ^ (2 * n)) (by fun_prop)
  rw [hcomp]
  simpa only [sub_zero] using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v n

/-- Fourth moment $\mathbb{E}[X^4] = 3 v^2$ for $X \sim \mathcal{N}(0, v)$. -/
theorem integral_pow_four_of_hasLaw_gaussianReal_zero {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
  have h := integral_pow_two_mul_of_hasLaw_gaussianReal_zero hX 2
  have hdf : Nat.doubleFactorial (2 * 2 - 1) = 3 := by decide
  rw [hdf] at h
  simpa [mul_comm] using h

/-- Eighth moment $\mathbb{E}[X^8] = 105 v^4$ for $X \sim \mathcal{N}(0, v)$. -/
theorem integral_pow_eight_of_hasLaw_gaussianReal_zero {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 8 ∂P = 105 * (v : ℝ) ^ 4 := by
  have h := integral_pow_two_mul_of_hasLaw_gaussianReal_zero hX 4
  have hdf : Nat.doubleFactorial (2 * 4 - 1) = 105 := by decide
  rw [hdf] at h
  simpa [mul_comm] using h

/-- Sixteenth moment $\mathbb{E}[X^{16}] = 2027025 v^8$ for $X \sim \mathcal{N}(0, v)$. -/
theorem integral_pow_sixteen_of_hasLaw_gaussianReal_zero {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫ ω, X ω ^ 16 ∂P = 2027025 * (v : ℝ) ^ 8 := by
  have h := integral_pow_two_mul_of_hasLaw_gaussianReal_zero hX 8
  have hdf : Nat.doubleFactorial (2 * 8 - 1) = 2027025 := by decide
  rw [hdf] at h
  simpa [mul_comm] using h

/-- Expectation of the shifted quartic residual $X^4 - c$ for $X \sim \mathcal{N}(0, v)$. -/
theorem integral_pow_four_sub_const_of_hasLaw_gaussianReal_zero {P : Measure Ω} {X : Ω → ℝ}
    {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (c : ℝ) :
    ∫ ω, (X ω ^ 4 - c) ∂P = 3 * (v : ℝ) ^ 2 - c := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [integral_sub (hX.integrable_pow_of_gaussianReal 4) (integrable_const c),
    integral_pow_four_of_hasLaw_gaussianReal_zero hX, integral_const]
  simp

/-- Second moment of the shifted quartic residual $X^4 - c$ for $X \sim \mathcal{N}(0, v)$. -/
theorem integral_pow_four_sub_sq_of_hasLaw_gaussianReal_zero {P : Measure Ω} {X : Ω → ℝ}
    {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (c : ℝ) :
    ∫ ω, (X ω ^ 4 - c) ^ 2 ∂P = 105 * (v : ℝ) ^ 4 - 6 * c * (v : ℝ) ^ 2 + c ^ 2 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have h8 : Integrable (fun ω ↦ X ω ^ 8) P := hX.integrable_pow_of_gaussianReal 8
  have h4 : Integrable (fun ω ↦ 2 * c * X ω ^ 4) P :=
    (hX.integrable_pow_of_gaussianReal 4).const_mul (2 * c)
  have hsub : Integrable (fun ω ↦ X ω ^ 8 - 2 * c * X ω ^ 4) P := h8.sub h4
  have hexp : (fun ω ↦ (X ω ^ 4 - c) ^ 2) =
      fun ω ↦ (X ω ^ 8 - 2 * c * X ω ^ 4) + c ^ 2 := funext fun ω ↦ by ring
  rw [hexp,
    integral_add hsub (integrable_const (c ^ 2)),
    integral_sub h8 h4,
    integral_const_mul,
    integral_pow_eight_of_hasLaw_gaussianReal_zero hX,
    integral_pow_four_of_hasLaw_gaussianReal_zero hX, integral_const]
  simp
  ring

/-- Fourth absolute moment bound $\mathbb{E}|X^4 - c|^4 \le 8(2027025 v^8 + |c|^4)$ for
$X \sim \mathcal{N}(0, v)$. -/
theorem integral_pow_four_sub_pow_four_le_of_hasLaw_gaussianReal_zero {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (c : ℝ) :
    ∫ ω, |X ω ^ 4 - c| ^ 4 ∂P ≤ 8 * (2027025 * (v : ℝ) ^ 8 + |c| ^ 4) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hdom : ∀ ω, |X ω ^ 4 - c| ^ 4 ≤ 8 * (X ω ^ 16 + |c| ^ 4) := fun ω ↦ by
    have htri : |X ω ^ 4 - c| ≤ X ω ^ 4 + |c| := by
      have h1 : |X ω ^ 4 - c| ≤ |X ω ^ 4| + |c| := abs_sub (X ω ^ 4) c
      have hnonneg : 0 ≤ X ω ^ 4 := by positivity
      rwa [abs_of_nonneg hnonneg] at h1
    have hpow : |X ω ^ 4 - c| ^ 4 ≤ (X ω ^ 4 + |c|) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) htri 4
    have hconv : (X ω ^ 4 + |c|) ^ 4 ≤ 8 * (X ω ^ 16 + |c| ^ 4) := by
      have hid : 8 * (X ω ^ 16 + |c| ^ 4) - (X ω ^ 4 + |c|) ^ 4 =
          (X ω ^ 4 - |c|) ^ 2 * (5 * (X ω ^ 4 + |c|) ^ 2 + 2 * (X ω ^ 4) ^ 2 + 2 * |c| ^ 2) := by
        ring
      have hnn : 0 ≤ (X ω ^ 4 - |c|) ^ 2 *
          (5 * (X ω ^ 4 + |c|) ^ 2 + 2 * (X ω ^ 4) ^ 2 + 2 * |c| ^ 2) := by positivity
      linarith
    exact hpow.trans hconv
  have hint_rhs : Integrable (fun ω ↦ 8 * (X ω ^ 16 + |c| ^ 4)) P :=
    ((hX.integrable_pow_of_gaussianReal 16).add (integrable_const (|c| ^ 4))).const_mul 8
  have hmeas_lhs : AEStronglyMeasurable (fun ω ↦ |X ω ^ 4 - c| ^ 4) P := by
    have h1 : AEMeasurable (fun ω ↦ X ω ^ 4 - c) P :=
      (hX.aemeasurable.pow_const 4).sub aemeasurable_const
    exact ((continuous_abs.measurable.comp_aemeasurable h1).pow_const 4).aestronglyMeasurable
  have hint_lhs : Integrable (fun ω ↦ |X ω ^ 4 - c| ^ 4) P := by
    refine hint_rhs.mono' hmeas_lhs ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hdom ω
  calc
    ∫ ω, |X ω ^ 4 - c| ^ 4 ∂P ≤ ∫ ω, 8 * (X ω ^ 16 + |c| ^ 4) ∂P :=
      integral_mono hint_lhs hint_rhs hdom
    _ = 8 * (∫ ω, X ω ^ 16 ∂P + ∫ _ : Ω, |c| ^ 4 ∂P) := by
      rw [integral_const_mul,
        integral_add (hX.integrable_pow_of_gaussianReal 16) (integrable_const _)]
    _ = 8 * (2027025 * (v : ℝ) ^ 8 + |c| ^ 4) := by
      rw [integral_pow_sixteen_of_hasLaw_gaussianReal_zero hX, integral_const]
      simp

end GaussianMoments

/-! ### Independent Families of Auxiliary Space-Time White Noises -/

section IndependentWhiteNoiseFamily

/-- The $\sigma$-algebra generated by all test-function evaluations of a space-time white noise. -/
@[instance_reducible]
def whiteNoiseSigma {Ω : Type*} (W : (ℝ × ℝ → ℝ) → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ φ : ℝ × ℝ → ℝ, MeasurableSpace.comap (W φ) inferInstance

/-- Definitional formula for `whiteNoiseSigma`. -/
lemma whiteNoiseSigma_def {Ω : Type*} (W : (ℝ × ℝ → ℝ) → Ω → ℝ) :
    whiteNoiseSigma W = ⨆ φ : ℝ × ℝ → ℝ, MeasurableSpace.comap (W φ) inferInstance := rfl

/-- Every test-function evaluation `W φ` is measurable with respect to `whiteNoiseSigma W`. -/
lemma measurable_whiteNoiseSigma {Ω : Type*} (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (φ : ℝ × ℝ → ℝ) :
    Measurable[whiteNoiseSigma W] (W φ) :=
  Measurable.of_comap_le (le_iSup_of_le φ le_rfl)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- If every test-function evaluation of `W` is measurable, then `whiteNoiseSigma W` is a
sub-$\sigma$-algebra of the ambient space. -/
lemma whiteNoiseSigma_le {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : ∀ φ, Measurable (W φ)) :
    whiteNoiseSigma W ≤ mΩ :=
  iSup_le fun φ ↦ (hW φ).comap_le

/-- The terminal $\sigma$-algebra $\mathcal{F}_\infty = \bigvee_{t \in \mathbb{R}} \mathcal{F}_t$
of a filtration. -/
@[instance_reducible]
def filtrationSup (ℱ : Filtration ℝ mΩ) : MeasurableSpace Ω :=
  ⨆ t : ℝ, ℱ t

/-- Definitional formula for `filtrationSup`. -/
lemma filtrationSup_def (ℱ : Filtration ℝ mΩ) :
    filtrationSup ℱ = ⨆ t : ℝ, ℱ t := rfl

/-- The terminal $\sigma$-algebra of a filtration is bounded by the ambient $\sigma$-algebra. -/
lemma filtrationSup_le (ℱ : Filtration ℝ mΩ) : filtrationSup ℱ ≤ mΩ :=
  iSup_le fun t ↦ ℱ.le t

/-- Each filtration level $\mathcal{F}_t$ is contained in `filtrationSup ℱ`. -/
lemma le_filtrationSup (ℱ : Filtration ℝ mΩ) (t : ℝ) : ℱ t ≤ filtrationSup ℱ :=
  le_iSup (fun s ↦ ℱ s) t

/-- A sequence of auxiliary whole-line space-time white noises
$\{\widetilde{W}_n\}_{n \in \mathbb{N}}$ that are mutually independent and jointly independent of
the driving filtration and white noise $(\mathcal{F}, W)$. -/
structure IsIndepWhiteNoiseFamily (P : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (Waux : ℕ → (ℝ × ℝ → ℝ) → Ω → ℝ) : Prop where
  /-- The base driving noise $W$ is a whole-line space-time white noise. -/
  whiteNoise_base : IsLineSpaceTimeWhiteNoise P W
  /-- Each auxiliary noise $\widetilde{W}_n$ is a whole-line space-time white noise. -/
  whiteNoise_aux : ∀ n : ℕ, IsLineSpaceTimeWhiteNoise P (Waux n)
  /-- Every test-function evaluation of the base noise is measurable. -/
  measurable_base : ∀ φ : ℝ × ℝ → ℝ, Measurable (W φ)
  /-- Every test-function evaluation of each auxiliary noise is measurable. -/
  measurable_aux : ∀ (n : ℕ) (φ : ℝ × ℝ → ℝ), Measurable (Waux n φ)
  /-- Joint mutual independence of $(\mathcal{F}_\infty \vee \sigma(W))$ and
  $(\sigma(\widetilde{W}_n))_{n \in \mathbb{N}}$. -/
  iIndep_family : iIndep (Option.elim' (filtrationSup ℱ ⊔ whiteNoiseSigma W)
    (fun n ↦ whiteNoiseSigma (Waux n))) P

/-- Unpacking characterization of `IsIndepWhiteNoiseFamily`. -/
@[simp, grind =]
lemma isIndepWhiteNoiseFamily_iff (P : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (Waux : ℕ → (ℝ × ℝ → ℝ) → Ω → ℝ) :
    IsIndepWhiteNoiseFamily P ℱ W Waux ↔
      IsLineSpaceTimeWhiteNoise P W ∧
      (∀ n : ℕ, IsLineSpaceTimeWhiteNoise P (Waux n)) ∧
      (∀ φ : ℝ × ℝ → ℝ, Measurable (W φ)) ∧
      (∀ (n : ℕ) (φ : ℝ × ℝ → ℝ), Measurable (Waux n φ)) ∧
      iIndep (Option.elim' (filtrationSup ℱ ⊔ whiteNoiseSigma W)
        (fun n ↦ whiteNoiseSigma (Waux n))) P :=
  ⟨fun h ↦ ⟨h.whiteNoise_base, h.whiteNoise_aux, h.measurable_base, h.measurable_aux,
      h.iIndep_family⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

private lemma iIndep_of_le {ι : Type*} {P : Measure Ω} {m₁ m₂ : ι → MeasurableSpace Ω}
    (hle : ∀ i, m₁ i ≤ m₂ i) (h : iIndep m₂ P) : iIndep m₁ P :=
  (iIndep_iff _ _).2 fun s _ hf ↦ (iIndep_iff _ _).1 h s fun i hi ↦ hle i _ (hf i hi)

private lemma indep_sup_sup_of_three_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {m₁ m₂ m₃ m₄ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ) (hm₄ : m₄ ≤ mΩ)
    (h1234 : iIndep (![m₁, m₂ ⊔ m₃, m₄] : Fin 3 → MeasurableSpace Ω) P)
    (h23 : Indep m₂ m₃ P) :
    Indep (m₁ ⊔ m₂) (m₃ ⊔ m₄) P := by
  let p₁ : Set (Set Ω) := {s | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ s = A ∩ B}
  let p₂ : Set (Set Ω) := {t | ∃ C D, MeasurableSet[m₃] C ∧ MeasurableSet[m₄] D ∧ t = C ∩ D}
  have hp₁_pi : IsPiSystem p₁ := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by
      ext x; simp only [Set.mem_inter_iff]; tauto⟩
  have hp₂_pi : IsPiSystem p₂ := by
    rintro _ ⟨C₁, D₁, hC₁, hD₁, rfl⟩ _ ⟨C₂, D₂, hC₂, hD₂, rfl⟩ _
    exact ⟨C₁ ∩ C₂, D₁ ∩ D₂, hC₁.inter hC₂, hD₁.inter hD₂, by
      ext x; simp only [Set.mem_inter_iff]; tauto⟩
  have hp₁_gen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom p₁ := by
    refine le_antisymm (sup_le (fun A hA ↦ ?_) (fun B hB ↦ ?_))
      (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, univ, hA, MeasurableSet.univ, (inter_univ A).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨univ, B, MeasurableSet.univ, hB, (univ_inter B).symm⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) A hA).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) B hB)
  have hp₂_gen : m₃ ⊔ m₄ = MeasurableSpace.generateFrom p₂ := by
    refine le_antisymm (sup_le (fun C hC ↦ ?_) (fun D hD ↦ ?_))
      (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨C, univ, hC, MeasurableSet.univ, (inter_univ C).symm⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨univ, D, MeasurableSet.univ, hD, (univ_inter D).symm⟩
    · rintro _ ⟨C, D, hC, hD, rfl⟩
      exact ((le_sup_left : m₃ ≤ m₃ ⊔ m₄) C hC).inter ((le_sup_right : m₄ ≤ m₃ ⊔ m₄) D hD)
  have h12 : Indep m₁ m₂ P :=
    indep_of_indep_of_le_right (h1234.indep (by decide : (0 : Fin 3) ≠ 1)) le_sup_left
  have h34 : Indep m₃ m₄ P :=
    indep_of_indep_of_le_left (h1234.indep (by decide : (1 : Fin 3) ≠ 2)) le_sup_right
  have hindSets : IndepSets p₁ p₂ P := by
    rw [IndepSets_iff]
    rintro _ _ ⟨A, B, hA, hB, rfl⟩ ⟨C, D, hC, hD, rfl⟩
    have hBC : MeasurableSet[m₂ ⊔ m₃] (B ∩ C) :=
      ((le_sup_left : m₂ ≤ m₂ ⊔ m₃) B hB).inter ((le_sup_right : m₃ ≤ m₂ ⊔ m₃) C hC)
    have htriple : P (A ∩ (B ∩ C) ∩ D) = P A * P (B ∩ C) * P D := by
      let S : Fin 3 → Set Ω := ![A, B ∩ C, D]
      have hS : ∀ i : Fin 3, MeasurableSet[(![m₁, m₂ ⊔ m₃, m₄] : Fin 3 → MeasurableSpace Ω) i]
          (S i) := fun i ↦ by
        fin_cases i
        · exact hA
        · exact hBC
        · exact hD
      have hprod := h1234.meas_iInter hS
      simp only [Fin.prod_univ_three, S, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hprod
      have hinter : (⋂ i : Fin 3, ![A, B ∩ C, D] i) = A ∩ (B ∩ C) ∩ D := by
        ext x
        constructor
        · intro hx
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · exact Set.mem_iInter.1 hx 0
          · exact Set.mem_iInter.1 hx 1
          · exact Set.mem_iInter.1 hx 2
        · rintro ⟨⟨hxA, hxBC⟩, hxD⟩
          refine Set.mem_iInter.2 fun i ↦ ?_
          fin_cases i
          · exact hxA
          · exact hxBC
          · exact hxD
      rw [← hinter, hprod, mul_assoc]
    have hset : (A ∩ B) ∩ (C ∩ D) = A ∩ (B ∩ C) ∩ D := by
      ext x; simp only [Set.mem_inter_iff]; tauto
    rw [hset, htriple,
      (Indep_iff m₂ m₃ P).1 h23 B C hB hC,
      (Indep_iff m₁ m₂ P).1 h12 A B hA hB,
      (Indep_iff m₃ m₄ P).1 h34 C D hC hD]
    ring
  rw [hp₁_gen, hp₂_gen]
  exact IndepSets.indep' (fun _ ⟨A, B, hA, hB, h⟩ ↦ h ▸ (hm₁ _ hA).inter (hm₂ _ hB))
    (fun _ ⟨C, D, hC, hD, h⟩ ↦ h ▸ (hm₃ _ hC).inter (hm₄ _ hD)) hp₁_pi hp₂_pi hindSets

/-- For distinct indices $i \ne j$, the auxiliary noise $\sigma(\widetilde{W}_i)$ is independent of
the joint $\sigma$-algebra $\mathcal{F}_\infty \vee \sigma(W) \vee \sigma(\widetilde{W}_j)$. -/
theorem IsIndepWhiteNoiseFamily.indep_aux_base_aux
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {Waux : ℕ → (ℝ × ℝ → ℝ) → Ω → ℝ} (hF : IsIndepWhiteNoiseFamily P ℱ W Waux)
    {i j : ℕ} (hij : i ≠ j) :
    Indep (whiteNoiseSigma (Waux i))
      ((filtrationSup ℱ ⊔ whiteNoiseSigma W) ⊔ whiteNoiseSigma (Waux j)) P := by
  let m : Option ℕ → MeasurableSpace Ω :=
    Option.elim' (filtrationSup ℱ ⊔ whiteNoiseSigma W) (fun n ↦ whiteNoiseSigma (Waux n))
  have hm_le : ∀ o : Option ℕ, m o ≤ mΩ := by
    rintro (_ | n)
    · exact sup_le (filtrationSup_le ℱ) (whiteNoiseSigma_le hF.measurable_base)
    · exact whiteNoiseSigma_le (hF.measurable_aux n)
  have hdisj : Disjoint ({some i} : Set (Option ℕ)) {none, some j} := by
    rw [Set.disjoint_singleton_left]
    simp [hij]
  have hind := indep_iSup_of_disjoint hm_le hF.iIndep_family hdisj
  have hl : (⨆ o ∈ ({some i} : Set (Option ℕ)), m o) = whiteNoiseSigma (Waux i) := by
    simp [m]
  have hr : (⨆ o ∈ ({none, some j} : Set (Option ℕ)), m o) =
      (filtrationSup ℱ ⊔ whiteNoiseSigma W) ⊔ whiteNoiseSigma (Waux j) := by
    rw [iSup_insert, iSup_singleton]
    rfl
  rwa [hl, hr] at hind

/-- Decoupling lemma for off-diagonal sums: for $i \ne j$, if a $\sigma(W)$-measurable random
variable $U$ is independent of $\mathcal{F}_t$, then the joint $\sigma$-algebra
$\sigma(\widetilde{W}_i) \vee \sigma(U)$ is independent of
$\mathcal{F}_t \vee \sigma(\widetilde{W}_j)$. -/
theorem IsIndepWhiteNoiseFamily.indep_sup_aux_of_indep_future
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {Waux : ℕ → (ℝ × ℝ → ℝ) → Ω → ℝ} (hF : IsIndepWhiteNoiseFamily P ℱ W Waux)
    {i j : ℕ} (hij : i ≠ j) {t : ℝ} {U : Ω → ℝ}
    (hU_meas : Measurable[whiteNoiseSigma W] U)
    (hU_indep : Indep (MeasurableSpace.comap U inferInstance) (ℱ t) P) :
    Indep (whiteNoiseSigma (Waux i) ⊔ MeasurableSpace.comap U inferInstance)
      (ℱ t ⊔ whiteNoiseSigma (Waux j)) P := by
  have : IsProbabilityMeasure P := hF.whiteNoise_base.isProbabilityMeasure
  let m : Option ℕ → MeasurableSpace Ω :=
    Option.elim' (filtrationSup ℱ ⊔ whiteNoiseSigma W) (fun n ↦ whiteNoiseSigma (Waux n))
  let idx : Fin 3 → Option ℕ := ![some i, none, some j]
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [idx, hij, hij.symm] at hab ⊢
  have h3base : iIndep (m ∘ idx) P := hF.iIndep_family.precomp hidx_inj
  have h3 : iIndep (![whiteNoiseSigma (Waux i),
      MeasurableSpace.comap U inferInstance ⊔ ℱ t,
      whiteNoiseSigma (Waux j)] : Fin 3 → MeasurableSpace Ω) P := by
    refine iIndep_of_le (m₂ := m ∘ idx) ?_ h3base
    intro k
    fin_cases k
    · exact le_rfl
    · exact sup_le (hU_meas.comap_le.trans le_sup_right) ((le_filtrationSup ℱ t).trans le_sup_left)
    · exact le_rfl
  exact indep_sup_sup_of_three_indep
    (whiteNoiseSigma_le (hF.measurable_aux i))
    (hU_meas.comap_le.trans (whiteNoiseSigma_le hF.measurable_base))
    (ℱ.le t)
    (whiteNoiseSigma_le (hF.measurable_aux j))
    h3 hU_indep

/-- Factorization of expectations $\mathbb{E}[A \cdot Z] = \mathbb{E}[A]\,\mathbb{E}[Z]$ when
$A$ and $Z$ are measurable with respect to independent sub-$\sigma$-algebras. -/
theorem integral_mul_eq_mul_integral_of_indep {P : Measure Ω}
    {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hind : Indep m₁ m₂ P) {A Z : Ω → ℝ}
    (hA : Measurable[m₁] A) (hZ : Measurable[m₂] Z) :
    ∫ ω, A ω * Z ω ∂P = (∫ ω, A ω ∂P) * (∫ ω, Z ω ∂P) := by
  have hindFun : IndepFun A Z P :=
    indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hA.comap_le) hZ.comap_le
  exact hindFun.integral_fun_mul_eq_mul_integral
    (hA.mono hm₁ le_rfl).aestronglyMeasurable (hZ.mono hm₂ le_rfl).aestronglyMeasurable

/-- Non-tautology witness: the constant-$1$ functional cannot serve as the base white noise in an
independent white-noise family. -/
theorem not_isIndepWhiteNoiseFamily_const_one (P : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (Waux : ℕ → (ℝ × ℝ → ℝ) → Ω → ℝ) :
    ¬ IsIndepWhiteNoiseFamily P ℱ (fun _ _ ↦ 1) Waux :=
  fun hF ↦ not_isLineSpaceTimeWhiteNoise_const_one P hF.whiteNoise_base

/-- Positive `[Nontrivial]` witness: countable product of canonical whole-line space-time white
noises via `Measure.infinitePi`. -/
theorem exists_isIndepWhiteNoiseFamily_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (Waux : ℕ → (ℝ × ℝ → ℝ) → Ω → ℝ),
      IsIndepWhiteNoiseFamily P ℱ W Waux := by
  obtain ⟨Ω₀, hN₀, mΩ₀, P₀, W₀, hW₀, hW₀meas⟩ :=
    exists_isLineSpaceTimeWhiteNoise_measurable_nontrivial
  have : IsProbabilityMeasure P₀ := hW₀.isProbabilityMeasure
  let Ω := Option ℕ → Ω₀
  let P : Measure Ω := Measure.infinitePi (fun _ : Option ℕ ↦ P₀)
  have hmp : ∀ o : Option ℕ, MeasurePreserving (fun ω : Ω ↦ ω o) P P₀ := fun o ↦
    { measurable := measurable_pi_apply o
      map_eq := Measure.infinitePi_map_eval (fun _ : Option ℕ ↦ P₀) o }
  have hlift : ∀ o : Option ℕ, IsLineSpaceTimeWhiteNoise P (fun φ ω ↦ W₀ φ (ω o)) := fun o ↦
    { isGaussianProcess := ⟨fun I ↦
        { aemeasurable :=
            (Measurable.of_eval fun i : I ↦ (hW₀meas i.val).comp
                (measurable_pi_apply o)).aemeasurable
          isGaussian_map := by
            have hI := hW₀.isGaussianProcess.hasGaussianLaw I
            have hmeas : Measurable (fun ω₀ : Ω₀ ↦ I.restrict (fun x ↦ W₀ x ω₀)) :=
              Measurable.of_eval fun i : I ↦ hW₀meas i.val
            have hmap : P.map (fun ω ↦ I.restrict (fun x ↦ W₀ x (ω o))) =
                P₀.map (fun ω₀ ↦ I.restrict (fun x ↦ W₀ x ω₀)) := by
              rw [← (hmp o).map_eq, Measure.map_map hmeas (measurable_pi_apply o)]
              rfl
            rw [hmap]
            exact hI.isGaussian_map }⟩
      map_zero := (hmp o).quasiMeasurePreserving.ae_eq_comp hW₀.map_zero
      map_add := fun φ₁ φ₂ h₁ h₂ ↦
        (hmp o).quasiMeasurePreserving.ae_eq_comp (hW₀.map_add φ₁ φ₂ h₁ h₂)
      map_smul := fun c φ hφ ↦
        (hmp o).quasiMeasurePreserving.ae_eq_comp (hW₀.map_smul c φ hφ)
      integral_eq_zero := fun φ hφ ↦ by
        have hint : ∫ om, W₀ φ (om o) ∂P = ∫ ω₀, W₀ φ ω₀ ∂P₀ := by
          rw [← (hmp o).map_eq,
            integral_map (measurable_pi_apply o).aemeasurable (hW₀meas φ).aestronglyMeasurable]
        rw [hint]
        exact hW₀.integral_eq_zero φ hφ
      integral_mul_eq := fun φ₁ φ₂ h₁ h₂ ↦ by
        have hint : ∫ om, W₀ φ₁ (om o) * W₀ φ₂ (om o) ∂P =
            ∫ ω₀, W₀ φ₁ ω₀ * W₀ φ₂ ω₀ ∂P₀ := by
          rw [← (hmp o).map_eq,
            integral_map (measurable_pi_apply o).aemeasurable
              ((hW₀meas φ₁).mul (hW₀meas φ₂)).aestronglyMeasurable]
        rw [hint]
        exact hW₀.integral_mul_eq φ₁ φ₂ h₁ h₂ }
  let W : (ℝ × ℝ → ℝ) → Ω → ℝ := fun φ ω ↦ W₀ φ (ω none)
  let Waux : ℕ → (ℝ × ℝ → ℝ) → Ω → ℝ := fun n φ ω ↦ W₀ φ (ω (some n))
  let ℱ : Filtration ℝ inferInstance :=
    { seq := fun _ ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω none) mΩ₀
      mono' := fun _ _ _ ↦ le_rfl
      le' := fun _ ↦ (measurable_pi_apply (none : Option ℕ)).comap_le }
  have hcoord_indep : iIndepFun (fun (o : Option ℕ) (ω : Ω) ↦ ω o) P :=
    iIndepFun_infinitePi (X := fun _ ω₀ ↦ ω₀) (fun _ ↦ measurable_id)
  have hfam_indep : iIndep (Option.elim' (filtrationSup ℱ ⊔ whiteNoiseSigma W)
      (fun n ↦ whiteNoiseSigma (Waux n))) P := by
    refine iIndep_of_le ?_ hcoord_indep
    rintro (_ | n)
    · refine sup_le (iSup_le fun _ ↦ le_rfl) (iSup_le fun φ ↦ ?_)
      change MeasurableSpace.comap (W₀ φ ∘ fun ω : Ω ↦ ω none) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hW₀meas φ).comap_le
    · refine iSup_le fun φ ↦ ?_
      change MeasurableSpace.comap (W₀ φ ∘ fun ω : Ω ↦ ω (some n)) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hW₀meas φ).comap_le
  have hN : Nontrivial Ω :=
    Function.Surjective.nontrivial (f := fun ω : Ω ↦ ω none) fun x ↦ ⟨fun _ ↦ x, rfl⟩
  exact ⟨Ω, hN, inferInstance, P, ℱ, W, Waux, hlift none, fun n ↦ hlift (some n),
    fun φ ↦ (hW₀meas φ).comp (measurable_pi_apply none),
    fun n φ ↦ (hW₀meas φ).comp (measurable_pi_apply (some n)), hfam_indep⟩

end IndependentWhiteNoiseFamily

/-! ### $L^p$ Completeness from Summable Increments -/

section LpCompleteness

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- If a sequence $(u_n)_{n \in \mathbb{N}}$ in $L^p(P)$ ($1 \le p$) has summable adjacent
$L^p$-increments, then it converges both in $L^p(P)$ and $P$-almost surely to a limit
$v \in L^p(P)$. -/
theorem exists_limit_of_summable_eLpNorm_diff {P : Measure Ω} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {u : ℕ → Ω → ℝ}
    (hu : ∀ n, MemLp (u n) p P)
    (hsum : Summable fun n ↦ (eLpNorm (u (n + 1) - u n) p P).toReal) :
    ∃ v : Ω → ℝ, MemLp v p P ∧
      Tendsto (fun n ↦ eLpNorm (u n - v) p P) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (v ω))) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let U : ℕ → Lp ℝ p P := fun n ↦ (hu n).toLp (u n)
  have hdist : ∀ n, dist (U n) (U (n + 1)) = (eLpNorm (u (n + 1) - u n) p P).toReal := fun n ↦ by
    rw [dist_comm, Lp.dist_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hu (n + 1)).coeFn_toLp, (hu n).coeFn_toLp] with ω h2 h3
    simp [U, h2, h3]
  have hU_cauchy : CauchySeq U :=
    cauchySeq_of_summable_dist (by simpa [hdist] using hsum)
  obtain ⟨V, hUV⟩ := cauchySeq_tendsto_of_complete hU_cauchy
  have hconv_lp : Tendsto (fun n ↦ eLpNorm (u n - ⇑V) p P) atTop (𝓝 0) := by
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' U V).1 hUV
    refine h1.congr fun n ↦ eLpNorm_congr_ae ?_
    filter_upwards [(hu n).coeFn_toLp] with ω hω
    simp [U, hω]
  have htsum_ne_top : (∑' n, eLpNorm (u (n + 1) - u n) p P) ≠ ∞ := by
    have hfin : ∀ n, eLpNorm (u (n + 1) - u n) p P ≠ ∞ := fun n ↦
      ((hu (n + 1)).sub (hu n)).eLpNorm_ne_top
    have heq : (fun n ↦ eLpNorm (u (n + 1) - u n) p P) =
        fun n ↦ ENNReal.ofReal (eLpNorm (u (n + 1) - u n) p P).toReal := funext fun n ↦
      (ENNReal.ofReal_toReal (hfin n)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ ENNReal.toReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  have hae_sum : ∀ᵐ ω ∂P, Summable fun n ↦ ‖(u (n + 1) - u n) ω‖ :=
    summable_norm_of_tsum_eLpNorm_ne_top hp htsum_ne_top
  have htim : TendstoInMeasure P u atTop (⇑V) :=
    tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le hp).ne' hconv_lp
  obtain ⟨ns, hns, hsub_ae⟩ := htim.exists_seq_tendsto_ae
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (V ω)) := by
    filter_upwards [hae_sum, hsub_ae] with ω hω_sum hω_sub
    have hω_cauchy : CauchySeq (fun n ↦ u n ω) := by
      refine cauchySeq_of_summable_dist ?_
      simpa [Real.dist_eq, abs_sub_comm] using hω_sum
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hω_cauchy
    have hLeq : L = V ω := tendsto_nhds_unique (hL.comp hns.tendsto_atTop) hω_sub
    rwa [hLeq] at hL
  exact ⟨⇑V, Lp.memLp V, hconv_lp, hae_lim⟩

end LpCompleteness

end ProbabilityTheory
