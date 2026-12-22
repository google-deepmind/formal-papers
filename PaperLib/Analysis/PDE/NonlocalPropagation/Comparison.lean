module

public import PaperLib.Analysis.PDE.NonlocalPropagation.Barrier
public import PaperLib.Analysis.PDE.NonlocalPropagation.Viscosity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Comparison Principles for Nonlocal Dispersal Viscosity Solutions

Parabolic comparison principles for Barles--Imbert viscosity subsolutions and supersolutions of
one-dimensional nonlocal reaction-dispersal equations
$\partial_t u - \mathcal{D}_J[u] - \tilde{f}(u) = 0$
associated with a symmetric nonnegative Lévy kernel $J \colon \mathbb{R} \to [0, \infty)$ and a
reaction $f$ that is Lipschitz on $[0, 1]$, together with global uniqueness, order preservation,
invariant range $[0, 1]$, spatial antitonicity, spatial translation invariance, and forward
time-shift invariance.

The comparison proof follows the doubling-of-variables method with exponential time rescaling
$w(t, x) = e^{-\lambda t} u(t, x)$ ($\lambda = L_f + 1$) and the smooth even coercive subadditive
Lévy barrier $\psi \in C^\infty(\mathbb{R})$ constructed in
`PaperLib.Analysis.PDE.NonlocalPropagation.Barrier`. Evaluating the doubled functional at
simultaneously translated spatial points $(x - h, y - h)$ cancels the quadratic coupling penalty,
isolates the outer nonlocal jumps via the uniform tail bound on $\psi$, and lets the inner scale
$r \to 0^+$ vanish by dominated convergence. All theorems are proved under standard Lean axioms.

## Main declarations

* `NonlocalPropagation.nonlocal_viscosity_comparison_on`: parabolic comparison principle on any
  relatively open parabolic domain $\Omega \subseteq (0, T] \times \mathbb{R}$.
* `NonlocalPropagation.nonlocal_viscosity_comparison`: whole-space parabolic comparison principle
  on $(0, T] \times \mathbb{R}$.
* `NonlocalPropagation.IsGlobalNonlocalViscositySol.le_of_init_le`: comparison between global
  viscosity solutions with ordered initial data and reactions.
* `NonlocalPropagation.IsGlobalNonlocalViscositySol.unique`: uniqueness of global viscosity
  solutions.
* `NonlocalPropagation.IsGlobalNonlocalViscositySol.mem_Icc_zero_one`: $[0, 1]$-invariance when
  $f(0) = f(1) = 0$.
* `NonlocalPropagation.IsGlobalNonlocalViscositySol.translate_space`: spatial translation
  invariance of global viscosity solutions.
* `NonlocalPropagation.IsGlobalNonlocalViscositySol.shift_time`: forward time-shift invariance
  of global viscosity solutions.
* `NonlocalPropagation.IsGlobalNonlocalViscositySol.antitone_x`: preservation of spatial
  antitonicity.
* `NonlocalPropagation.IsGlobalNonlocalViscositySol.le_of_supersol_on`,
  `NonlocalPropagation.IsGlobalNonlocalViscositySol.ge_of_subsol_on`: domain comparison wrappers
  against viscosity supersolutions and subsolutions.

## References

* Emeric Bouin, Jérôme Coville, Xi Zhang, *Acceleration or finite speed propagation in
  integro-differential equations with logarithmic Allee effect*, arXiv:2412.06505 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPropagation

open Filter _root_.MeasureTheory Set
open scoped ContDiff NNReal Topology

/-! ### Private auxiliary lemmas for doubling of variables and nonlocal bounds -/

private lemma measurableSet_le_abs (r : ℝ) : MeasurableSet {y : ℝ | r ≤ |y|} :=
  measurableSet_le measurable_const continuous_abs.measurable

private lemma tendsto_integral_sq_Ioo_nhdsGT_zero {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) :
    Tendsto (fun r : ℝ ↦ ∫ y in Set.Ioo (-r) r, y ^ 2 * J y) (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → ℝ := fun y ↦ y ^ 2 * J y
  have heq : (fun r : ℝ ↦ ∫ y in Set.Ioo (-r) r, F y) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ ∫ y in Set.Icc (-1) 1, (Set.Ioo (-r) r).indicator F y := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hsub : Set.Ioo (-r) r ⊆ Set.Icc (-1) 1 := fun y hy ↦
      ⟨by linarith [hr.2, hy.1], by linarith [hr.2, hy.2]⟩
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
  have hzero_int : (0 : ℝ) = ∫ _ : ℝ in Set.Icc (-1) 1, (0 : ℝ) := by simp
  refine Tendsto.congr' heq.symm ?_
  refine (tendsto_integral_filter_of_dominated_convergence (fun y ↦ F y) ?_ ?_
    hJ.integrableOn_sq_Icc ?_).trans (by rw [← hzero_int])
  · exact Eventually.of_forall fun r ↦
      hJ.integrableOn_sq_Icc.aestronglyMeasurable.indicator measurableSet_Ioo
  · refine Eventually.of_forall fun r ↦ Eventually.of_forall fun y ↦ ?_
    have hFnn : 0 ≤ F y := mul_nonneg (sq_nonneg y) (hJ.nonneg y)
    rw [Real.norm_eq_abs]
    by_cases hy : y ∈ Set.Ioo (-r) r
    · simp [hy, abs_of_nonneg hFnn]
    · simp [hy, hFnn]
  · have hzero : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hzero] with y hy0 _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hy0)] with r hr
    have hnot : y ∉ Set.Ioo (-r) r := fun hy ↦ (abs_lt.mpr hy).not_ge hr.2.le
    simp [hnot]

private lemma barrier_outer_integrableOn {J ψ : ℝ → ℝ} {L₁ : ℝ} (hJ : IsSymmetricLevyKernel J)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hL₁ : ∀ x, |deriv ψ x| ≤ L₁)
    (hout_int : ∀ x, IntegrableOn (fun y ↦ |ψ (x - y) - ψ x| * J y) {y : ℝ | 1 ≤ |y|} volume)
    (x : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y ↦ (ψ (x - y) - ψ x) * J y) {y : ℝ | r ≤ |y|} volume := by
  have hmeas : AEStronglyMeasurable (fun y ↦ (ψ (x - y) - ψ x) * J y) volume :=
    (((hψ_cd.continuous.comp (continuous_const.sub continuous_id)).sub
      continuous_const).measurable.mul hJ.measurable).aestronglyMeasurable
  have hL₁_nn : 0 ≤ L₁ := (abs_nonneg _).trans (hL₁ 0)
  have hlip : ∀ y, |ψ (x - y) - ψ x| ≤ L₁ * |y| := by
    intro y
    have hdiff : ∀ z, DifferentiableAt ℝ ψ z := fun z ↦
      (hψ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable
        (by norm_num) z
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun z _ ↦ hdiff z) (fun z _ ↦ by simpa [Real.norm_eq_abs] using hL₁ z)
      convex_univ (Set.mem_univ x) (Set.mem_univ (x - y))
    simpa [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg] using hmv
  have hmid_int : IntegrableOn (fun y ↦ (ψ (x - y) - ψ x) * J y)
      ({y : ℝ | r ≤ |y|} ∩ {y : ℝ | |y| < 1}) volume := by
    have hsub1 : ({y : ℝ | r ≤ |y|} ∩ {y : ℝ | |y| < 1}) ⊆ Set.Icc (-1) 1 :=
      fun y hy ↦ abs_le.mp hy.2.le
    have hmaj : IntegrableOn (fun y ↦ (L₁ / r) * (y ^ 2 * J y))
        ({y : ℝ | r ≤ |y|} ∩ {y : ℝ | |y| < 1}) volume :=
      (hJ.integrableOn_sq_Icc.mono_set hsub1).const_mul (L₁ / r)
    refine hmaj.mono' hmeas.restrict ?_
    rw [ae_restrict_iff' ((measurableSet_le_abs r).inter
      (measurableSet_lt continuous_abs.measurable measurable_const))]
    refine Eventually.of_forall fun y ⟨hyr, _⟩ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
    have h1 : |y| ≤ y ^ 2 / r := by
      have hmul : r * |y| ≤ |y| * |y| := mul_le_mul_of_nonneg_right hyr (abs_nonneg y)
      rw [← sq, sq_abs] at hmul
      exact (le_div_iff₀ hr).mpr (by linarith)
    calc |ψ (x - y) - ψ x| * J y
      _ ≤ (L₁ * |y|) * J y := mul_le_mul_of_nonneg_right (hlip y) (hJ.nonneg y)
      _ ≤ (L₁ * (y ^ 2 / r)) * J y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hL₁_nn) (hJ.nonneg y)
      _ = (L₁ / r) * (y ^ 2 * J y) := by ring
  have htail_int : IntegrableOn (fun y ↦ (ψ (x - y) - ψ x) * J y)
      {y : ℝ | 1 ≤ |y|} volume := by
    refine (hout_int x).mono' hmeas.restrict ?_
    rw [ae_restrict_iff' (measurableSet_le_abs 1)]
    exact Eventually.of_forall fun y _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
  exact (hmid_int.union htail_int).mono_set fun y hy ↦
    (lt_or_ge |y| 1).imp (fun hlt ↦ ⟨hy, hlt⟩) id

private lemma abs_secondDiff_le_of_contDiff {ψ : ℝ → ℝ} {L₂ : ℝ}
    (hψ_c2 : ContDiff ℝ 2 ψ) (hL₂ : ∀ z, |deriv (deriv ψ) z| ≤ L₂) (x y : ℝ) :
    |ψ (x + y) + ψ (x - y) - 2 * ψ x| ≤ L₂ * y ^ 2 := by
  have hL₂_nn : 0 ≤ L₂ := (abs_nonneg _).trans (hL₂ 0)
  by_cases hy0 : y = 0
  · subst hy0; simp [show ψ x + ψ x - 2 * ψ x = 0 by ring]
  · have hpos : 0 < |y| := abs_pos.mpr hy0
    have hd1 : ∀ z, DifferentiableAt ℝ ψ z := fun z ↦
      hψ_c2.differentiable (by norm_num) z
    have hd2 : ∀ z, DifferentiableAt ℝ (deriv ψ) z := fun z ↦
      ((hψ_c2.contDiffAt (x := z)).derivWithin
        (show (1 + 1 : WithTop ℕ∞) ≤ 2 by norm_num)).differentiableAt (by norm_num)
    let g : ℝ → ℝ := fun t ↦ ψ (x + t) + ψ (x - t) - 2 * ψ x
    let g' : ℝ → ℝ := fun t ↦ deriv ψ (x + t) - deriv ψ (x - t)
    have hgc : ContinuousOn g (Set.Icc 0 |y|) :=
      (((hψ_c2.continuous.comp (continuous_const.add continuous_id)).add
        (hψ_c2.continuous.comp (continuous_const.sub continuous_id))).sub
          continuous_const).continuousOn
    have hgg' : ∀ t ∈ Set.Ioo 0 |y|, HasDerivAt g (g' t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s ↦ ψ (x + s)) (deriv ψ (x + t)) t := by
        simpa only [Function.comp_def, id_eq, mul_one] using
          (hd1 (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
      have h2 : HasDerivAt (fun s ↦ ψ (x - s)) (-deriv ψ (x - t)) t := by
        simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
          (hd1 (x - t)).hasDerivAt.comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t))
      simpa [g, g', sub_eq_add_neg] using (h1.add h2).sub_const (2 * ψ x)
    obtain ⟨t₁, ht₁, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hpos hgc hgg'
      (fun t ↦ t ^ 2) (fun t ↦ 2 * t) (continuous_pow 2).continuousOn
      fun t _ ↦ by simpa using hasDerivAt_pow 2 t
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (deriv ψ) (deriv (deriv ψ))
      (show x - t₁ < x + t₁ by linarith [ht₁.1])
      (fun z _ ↦ (hd2 z).continuousAt.continuousWithinAt)
      fun z _ ↦ (hd2 z).hasDerivAt
    have hg0 : g 0 = 0 := by dsimp [g]; rw [add_zero, sub_zero]; ring
    have hgy : g |y| = ψ (x + y) + ψ (x - y) - 2 * ψ x := by
      rcases le_or_gt 0 y with hnn | hneg
      · simp [g, abs_of_nonneg hnn]
      · dsimp [g]; rw [abs_of_neg hneg, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    rw [eq_div_iff (by linarith [ht₁.1] : (x + t₁) - (x - t₁) ≠ 0)] at hslope
    have hslope' : g' t₁ = deriv (deriv ψ) ξ * (2 * t₁) := by dsimp [g']; linarith
    rw [hg0, hgy, sq_abs, hslope'] at hratio
    have heq : ψ (x + y) + ψ (x - y) - 2 * ψ x = deriv (deriv ψ) ξ * y ^ 2 :=
      mul_right_cancel₀ (by linarith [ht₁.1] : 2 * t₁ ≠ 0) (by linarith)
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg y)]
    exact mul_le_mul_of_nonneg_right (hL₂ ξ) (sq_nonneg y)

private lemma barrier_inner_add_outer_le {J ψ : ℝ → ℝ} {L₁ L₂ C_J : ℝ}
    (hJ : IsSymmetricLevyKernel J) (hψ_cd : ContDiff ℝ ∞ ψ)
    (hL₁ : ∀ x, |deriv ψ x| ≤ L₁) (hL₂ : ∀ x, |deriv (deriv ψ) x| ≤ L₂)
    (hout_int : ∀ x, IntegrableOn (fun y ↦ |ψ (x - y) - ψ x| * J y) {y : ℝ | 1 ≤ |y|} volume)
    (hout_bd : ∀ x, ∫ y in {y : ℝ | 1 ≤ |y|}, |ψ (x - y) - ψ x| * J y ≤ C_J)
    (x : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    nonlocalInnerOp J r ψ x + nonlocalOuterOp J r ψ x ≤
      L₂ * (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) + C_J := by
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    hψ_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hL₂_nn : 0 ≤ L₂ := (abs_nonneg _).trans (hL₂ 0)
  have hin_le : nonlocalInnerOp J r ψ x ≤
      (L₂ / 2) * ∫ y in Set.Icc (-1) 1, y ^ 2 * J y := by
    have h1 := (le_abs_self _).trans
      (hJ.abs_nonlocalInnerOp_le x hr0 hψ_c2.contDiffOn fun z _ ↦ hL₂ z)
    have hmono : (∫ y in Set.Icc (-r) r, y ^ 2 * J y) ≤ ∫ y in Set.Icc (-1) 1, y ^ 2 * J y :=
      setIntegral_mono_set hJ.integrableOn_sq_Icc
        (Eventually.of_forall fun y ↦ mul_nonneg (sq_nonneg y) (hJ.nonneg y))
        (Eventually.of_forall fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    exact h1.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  let A : Set ℝ := Set.Ioo (-1) 1 ∩ {y : ℝ | r ≤ |y|}
  have hmeasA : MeasurableSet A := measurableSet_Ioo.inter (measurableSet_le_abs r)
  have hpreA : Neg.neg ⁻¹' A = A := by
    ext y
    simp only [A, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, abs_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hunion : {y : ℝ | r ≤ |y|} = A ∪ {y : ℝ | 1 ≤ |y|} := by
    ext y; simp only [A, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioo]
    exact ⟨fun h ↦ (lt_or_ge |y| 1).imp (fun hlt ↦ ⟨abs_lt.mp hlt, h⟩) id,
      fun h ↦ h.elim And.right (le_trans hr1)⟩
  have hdisj : Disjoint A {y : ℝ | 1 ≤ |y|} :=
    Set.disjoint_iff.mpr fun y ⟨⟨hy1, _⟩, hy2⟩ ↦ (abs_lt.mpr hy1).not_ge hy2
  have hout_r := barrier_outer_integrableOn hJ hψ_cd hL₁ hout_int x hr0
  have hint_Am : IntegrableOn (fun y ↦ (ψ (x - y) - ψ x) * J y) A volume :=
    hout_r.mono_set Set.inter_subset_right
  have hint_tail : IntegrableOn (fun y ↦ (ψ (x - y) - ψ x) * J y) {y : ℝ | 1 ≤ |y|} volume :=
    hout_r.mono_set fun y hy ↦ hr1.trans hy
  have hmp_neg : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hint_Ap : IntegrableOn (fun y ↦ (ψ (x + y) - ψ x) * J y) A volume := by
    have hcomp := (hmp_neg.integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_Am
    rw [hpreA] at hcomp
    exact hcomp.congr_fun (fun y _ ↦ by dsimp; rw [sub_neg_eq_add, hJ.symm y]) hmeasA
  have hsym_A : (∫ y in A, (ψ (x + y) - ψ x) * J y) = ∫ y in A, (ψ (x - y) - ψ x) * J y := by
    have h1 := hmp_neg.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y ↦ (ψ (x - y) - ψ x) * J y) A
    rw [hpreA] at h1
    rw [← h1]
    exact setIntegral_congr_fun hmeasA fun y _ ↦ by rw [sub_neg_eq_add, hJ.symm y]
  have hsplit : nonlocalOuterOp J r ψ x =
      (∫ y in A, (ψ (x - y) - ψ x) * J y) + nonlocalOuterOp J 1 ψ x := by
    rw [nonlocalOuterOp_def, nonlocalOuterOp_def, hunion]
    exact setIntegral_union hdisj (measurableSet_le_abs 1) hint_Am hint_tail
  have havg : (∫ y in A, (ψ (x - y) - ψ x) * J y) =
      (1 / 2) * ∫ y in A, (ψ (x + y) + ψ (x - y) - 2 * ψ x) * J y := by
    have hadd := integral_add hint_Ap hint_Am
    have heq : (fun y ↦ (ψ (x + y) - ψ x) * J y + (ψ (x - y) - ψ x) * J y) =
        fun y ↦ (ψ (x + y) + ψ (x - y) - 2 * ψ x) * J y := by ext y; ring
    rw [heq, hsym_A] at hadd; linarith
  have hA_le : ∫ y in A, (ψ (x - y) - ψ x) * J y ≤
      (L₂ / 2) * ∫ y in Set.Icc (-1) 1, y ^ 2 * J y := by
    rw [havg]
    have hdiff_le : ∀ y ∈ A, (ψ (x + y) + ψ (x - y) - 2 * ψ x) * J y ≤ L₂ * (y ^ 2 * J y) := by
      intro y _
      have h1 := (le_abs_self _).trans (abs_secondDiff_le_of_contDiff hψ_c2 hL₂ x y)
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (hJ.nonneg y)
    have hA_int : IntegrableOn (fun y ↦ (ψ (x + y) + ψ (x - y) - 2 * ψ x) * J y) A volume :=
      (hJ.integrableOn_inner_of_contDiffOn_Icc zero_lt_one hψ_c2.contDiffOn).mono_set
        Set.inter_subset_left
    have hA_sub_Icc : A ⊆ Set.Icc (-1) 1 := fun y hy ↦ ⟨hy.1.1.le, hy.1.2.le⟩
    have hsq_A : IntegrableOn (fun y ↦ L₂ * (y ^ 2 * J y)) A volume :=
      (hJ.integrableOn_sq_Icc.mono_set hA_sub_Icc).const_mul L₂
    have hmono1 : (∫ y in A, (ψ (x + y) + ψ (x - y) - 2 * ψ x) * J y) ≤
        L₂ * ∫ y in A, y ^ 2 * J y := by
      rw [← integral_const_mul]; exact setIntegral_mono_on hA_int hsq_A hmeasA hdiff_le
    have hmono2 : (∫ y in A, y ^ 2 * J y) ≤ ∫ y in Set.Icc (-1) 1, y ^ 2 * J y :=
      setIntegral_mono_set hJ.integrableOn_sq_Icc
        (Eventually.of_forall fun y ↦ mul_nonneg (sq_nonneg y) (hJ.nonneg y))
        (Eventually.of_forall hA_sub_Icc)
    linarith [mul_le_mul_of_nonneg_left hmono2 hL₂_nn]
  have hout1_le : nonlocalOuterOp J 1 ψ x ≤ C_J := by
    rw [nonlocalOuterOp_def]
    refine (setIntegral_mono_on hint_tail (hout_int x) (measurableSet_le_abs 1) fun y _ ↦ ?_).trans
      (hout_bd x)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (hJ.nonneg y)
  linarith

/-- Rescaled viscosity subsolution inequality for $w(t, x) = e^{-\lambda t} u(t, x)$ at a global
maximum $(t_0, x_0) \in \Omega$ of $w - \varphi$. -/
private lemma exp_rescaled_subsol_ineq {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)}
    {u φ : ℝ → ℝ → ℝ} {lam : ℝ} {t₀ x₀ : ℝ}
    (hΩ_sub : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (hu : IsNonlocalViscositySubsolOn J f T Ω u)
    (hφ : IsViscosityTestFn T φ) (hmem : (t₀, x₀) ∈ Ω)
    (hmax : ∀ t ∈ Set.Icc 0 T, ∀ x,
      Real.exp (-lam * t) * u t x - φ t x ≤ Real.exp (-lam * t₀) * u t₀ x₀ - φ t₀ x₀)
    {r : ℝ} (hr : 0 < r) :
    deriv (fun s ↦ φ s x₀) t₀ + lam * (Real.exp (-lam * t₀) * u t₀ x₀) -
      nonlocalInnerOp J r (φ t₀) x₀ -
      nonlocalOuterOp J r (fun z ↦ Real.exp (-lam * t₀) * u t₀ z) x₀ -
      Real.exp (-lam * t₀) * reactionExt f (u t₀ x₀) ≤ 0 := by
  let c : ℝ := Real.exp (-lam * t₀) * u t₀ x₀ - φ t₀ x₀
  let ψ : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (lam * t) * (φ t x + c)
  have hcancel : ∀ t a : ℝ, Real.exp (lam * t) * (Real.exp (-lam * t) * a) = a := fun t a ↦ by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have hψ_test : IsViscosityTestFn T ψ :=
    (hφ.add (isViscosityTestFn_const T c)).mul_time ((contDiff_const.mul contDiff_id).exp)
  have hψ_max : ∀ t ∈ Set.Icc 0 T, ∀ x, u t x - ψ t x ≤ u t₀ x₀ - ψ t₀ x₀ := by
    intro t ht x
    have hmul := mul_le_mul_of_nonneg_left (show Real.exp (-lam * t) * u t x ≤ φ t x + c by
      linarith [hmax t ht x]) (Real.exp_pos (lam * t)).le
    rw [hcancel] at hmul
    have h0 : u t₀ x₀ - ψ t₀ x₀ = 0 := by dsimp [ψ, c]; linarith [hcancel t₀ (u t₀ x₀)]
    dsimp [ψ] at h0 ⊢; linarith
  have hineq := (isNonlocalViscositySubsolOn_iff.mp hu).2.2.2 ψ hψ_test t₀ x₀ hmem hψ_max r hr
  have hdt_φ : HasDerivAt (fun s ↦ φ s x₀ + c) (deriv (fun s ↦ φ s x₀) t₀) t₀ :=
    ((isViscosityTestFn_iff.mp hφ).2.1 t₀ (hΩ_sub hmem).1 x₀).hasDerivAt.add_const c
  have hdt_exp : HasDerivAt (fun s ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t₀)) t₀ := by
    simpa [mul_comm] using ((hasDerivAt_id t₀).const_mul lam).exp
  have hdt_ψ : deriv (fun s ↦ ψ s x₀) t₀ =
      Real.exp (lam * t₀) *
        (deriv (fun s ↦ φ s x₀) t₀ + lam * (Real.exp (-lam * t₀) * u t₀ x₀)) := by
    have hprod : HasDerivAt (fun s ↦ ψ s x₀)
        (lam * Real.exp (lam * t₀) * (φ t₀ x₀ + c) +
          Real.exp (lam * t₀) * deriv (fun s ↦ φ s x₀) t₀) t₀ := hdt_exp.mul hdt_φ
    rw [hprod.deriv]; dsimp [c]; ring
  have hin_ψ : nonlocalInnerOp J r (ψ t₀) x₀ =
      Real.exp (lam * t₀) * nonlocalInnerOp J r (φ t₀) x₀ := by
    rw [show ψ t₀ = Real.exp (lam * t₀) • (fun x ↦ φ t₀ x + c) from rfl, nonlocalInnerOp_smul]
    congr 1; rw [nonlocalInnerOp_def, nonlocalInnerOp_def]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by ring
  rw [hdt_ψ, hin_ψ] at hineq
  rw [show (fun z ↦ Real.exp (-lam * t₀) * u t₀ z) = Real.exp (-lam * t₀) • u t₀ from rfl,
    nonlocalOuterOp_smul]
  have hmul := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-lam * t₀)).le hineq
  have hec : Real.exp (-lam * t₀) * Real.exp (lam * t₀) = 1 := by rw [← Real.exp_add]; simp
  linarith [show Real.exp (-lam * t₀) *
      (Real.exp (lam * t₀) * (deriv (fun s ↦ φ s x₀) t₀ +
        lam * (Real.exp (-lam * t₀) * u t₀ x₀)) -
        Real.exp (lam * t₀) * nonlocalInnerOp J r (φ t₀) x₀ -
        nonlocalOuterOp J r (u t₀) x₀ - reactionExt f (u t₀ x₀)) =
      deriv (fun s ↦ φ s x₀) t₀ + lam * (Real.exp (-lam * t₀) * u t₀ x₀) -
        nonlocalInnerOp J r (φ t₀) x₀ -
        Real.exp (-lam * t₀) * nonlocalOuterOp J r (u t₀) x₀ -
        Real.exp (-lam * t₀) * reactionExt f (u t₀ x₀) by
    linear_combination
      (deriv (fun s ↦ φ s x₀) t₀ + lam * (Real.exp (-lam * t₀) * u t₀ x₀) -
        nonlocalInnerOp J r (φ t₀) x₀) * hec]

/-- Rescaled viscosity supersolution inequality for $z(s, y) = e^{-\lambda s} v(s, y)$ at a global
minimum $(s_0, y_0) \in \Omega$ of $z - \varphi$. -/
private lemma exp_rescaled_supersol_ineq {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)}
    {v φ : ℝ → ℝ → ℝ} {lam : ℝ} {s₀ y₀ : ℝ}
    (hΩ_sub : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (hv : IsNonlocalViscositySupersolOn J f T Ω v)
    (hφ : IsViscosityTestFn T φ) (hmem : (s₀, y₀) ∈ Ω)
    (hmin : ∀ s ∈ Set.Icc 0 T, ∀ y,
      Real.exp (-lam * s₀) * v s₀ y₀ - φ s₀ y₀ ≤ Real.exp (-lam * s) * v s y - φ s y)
    {r : ℝ} (hr : 0 < r) :
    0 ≤ deriv (fun s ↦ φ s y₀) s₀ + lam * (Real.exp (-lam * s₀) * v s₀ y₀) -
      nonlocalInnerOp J r (φ s₀) y₀ -
      nonlocalOuterOp J r (fun z ↦ Real.exp (-lam * s₀) * v s₀ z) y₀ -
      Real.exp (-lam * s₀) * reactionExt f (v s₀ y₀) := by
  let c : ℝ := Real.exp (-lam * s₀) * v s₀ y₀ - φ s₀ y₀
  let ψ : ℝ → ℝ → ℝ := fun s y ↦ Real.exp (lam * s) * (φ s y + c)
  have hcancel : ∀ s a : ℝ, Real.exp (lam * s) * (Real.exp (-lam * s) * a) = a := fun s a ↦ by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have hψ_test : IsViscosityTestFn T ψ :=
    (hφ.add (isViscosityTestFn_const T c)).mul_time ((contDiff_const.mul contDiff_id).exp)
  have hψ_min : ∀ s ∈ Set.Icc 0 T, ∀ y, v s₀ y₀ - ψ s₀ y₀ ≤ v s y - ψ s y := by
    intro s hs y
    have hmul := mul_le_mul_of_nonneg_left (show φ s y + c ≤ Real.exp (-lam * s) * v s y by
      linarith [hmin s hs y]) (Real.exp_pos (lam * s)).le
    rw [hcancel] at hmul
    have h0 : v s₀ y₀ - ψ s₀ y₀ = 0 := by dsimp [ψ, c]; linarith [hcancel s₀ (v s₀ y₀)]
    dsimp [ψ] at h0 ⊢; linarith
  have hineq := (isNonlocalViscositySupersolOn_iff.mp hv).2.2.2 ψ hψ_test s₀ y₀ hmem hψ_min r hr
  have hdt_φ : HasDerivAt (fun s ↦ φ s y₀ + c) (deriv (fun s ↦ φ s y₀) s₀) s₀ :=
    ((isViscosityTestFn_iff.mp hφ).2.1 s₀ (hΩ_sub hmem).1 y₀).hasDerivAt.add_const c
  have hdt_exp : HasDerivAt (fun s ↦ Real.exp (lam * s)) (lam * Real.exp (lam * s₀)) s₀ := by
    simpa [mul_comm] using ((hasDerivAt_id s₀).const_mul lam).exp
  have hdt_ψ : deriv (fun s ↦ ψ s y₀) s₀ =
      Real.exp (lam * s₀) *
        (deriv (fun s ↦ φ s y₀) s₀ + lam * (Real.exp (-lam * s₀) * v s₀ y₀)) := by
    have hprod : HasDerivAt (fun s ↦ ψ s y₀)
        (lam * Real.exp (lam * s₀) * (φ s₀ y₀ + c) +
          Real.exp (lam * s₀) * deriv (fun s ↦ φ s y₀) s₀) s₀ := hdt_exp.mul hdt_φ
    rw [hprod.deriv]; dsimp [c]; ring
  have hin_ψ : nonlocalInnerOp J r (ψ s₀) y₀ =
      Real.exp (lam * s₀) * nonlocalInnerOp J r (φ s₀) y₀ := by
    rw [show ψ s₀ = Real.exp (lam * s₀) • (fun y ↦ φ s₀ y + c) from rfl, nonlocalInnerOp_smul]
    congr 1; rw [nonlocalInnerOp_def, nonlocalInnerOp_def]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by ring
  rw [hdt_ψ, hin_ψ] at hineq
  rw [show (fun z ↦ Real.exp (-lam * s₀) * v s₀ z) = Real.exp (-lam * s₀) • v s₀ from rfl,
    nonlocalOuterOp_smul]
  have hmul := mul_nonneg (Real.exp_pos (-lam * s₀)).le hineq
  have hec : Real.exp (-lam * s₀) * Real.exp (lam * s₀) = 1 := by rw [← Real.exp_add]; simp
  linarith [show Real.exp (-lam * s₀) *
      (Real.exp (lam * s₀) * (deriv (fun s ↦ φ s y₀) s₀ +
        lam * (Real.exp (-lam * s₀) * v s₀ y₀)) -
        Real.exp (lam * s₀) * nonlocalInnerOp J r (φ s₀) y₀ -
        nonlocalOuterOp J r (v s₀) y₀ - reactionExt f (v s₀ y₀)) =
      deriv (fun s ↦ φ s y₀) s₀ + lam * (Real.exp (-lam * s₀) * v s₀ y₀) -
        nonlocalInnerOp J r (φ s₀) y₀ -
        Real.exp (-lam * s₀) * nonlocalOuterOp J r (v s₀) y₀ -
        Real.exp (-lam * s₀) * reactionExt f (v s₀ y₀) by
    linear_combination
      (deriv (fun s ↦ φ s y₀) s₀ + lam * (Real.exp (-lam * s₀) * v s₀ y₀) -
        nonlocalInnerOp J r (φ s₀) y₀) * hec]

private lemma upperSemicontinuousOn_exp_mul {T lam : ℝ} {u : ℝ → ℝ → ℝ}
    (husc : UpperSemicontinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ)) :
    UpperSemicontinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-lam * p.1) * u p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  intro p hp y hy
  have hexp_pos : 0 < Real.exp (-lam * p.1) := Real.exp_pos _
  let δ₁ : ℝ := (y - Real.exp (-lam * p.1) * u p.1 p.2) / 2
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; linarith
  have hu_lt : u p.1 p.2 < u p.1 p.2 + δ₁ / Real.exp (-lam * p.1) := by
    linarith [div_pos hδ₁ hexp_pos]
  have h_ev1 : ∀ᶠ q in 𝓝[Set.Icc 0 T ×ˢ Set.univ] p,
      u q.1 q.2 < u p.1 p.2 + δ₁ / Real.exp (-lam * p.1) := husc p hp _ hu_lt
  have hcont_exp : Continuous (fun q : ℝ × ℝ ↦ Real.exp (-lam * q.1)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  let c₀ : ℝ := |u p.1 p.2 + δ₁ / Real.exp (-lam * p.1)| + 1
  have hc₀ : 0 < c₀ := by positivity
  have h_ev2 : ∀ᶠ q in 𝓝[Set.Icc 0 T ×ˢ Set.univ] p,
      |Real.exp (-lam * q.1) - Real.exp (-lam * p.1)| < δ₁ / c₀ :=
    Metric.tendsto_nhds.mp (hcont_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (δ₁ / c₀) (div_pos hδ₁ hc₀)
  filter_upwards [h_ev1, h_ev2] with q hq1 hq2
  have hbound1 : Real.exp (-lam * q.1) * u q.1 q.2 <
      Real.exp (-lam * q.1) * (u p.1 p.2 + δ₁ / Real.exp (-lam * p.1)) :=
    mul_lt_mul_of_pos_left hq1 (Real.exp_pos _)
  have hbound2 :
      (Real.exp (-lam * q.1) - Real.exp (-lam * p.1)) *
        (u p.1 p.2 + δ₁ / Real.exp (-lam * p.1)) < δ₁ := by
    calc (Real.exp (-lam * q.1) - Real.exp (-lam * p.1)) *
          (u p.1 p.2 + δ₁ / Real.exp (-lam * p.1))
      _ ≤ |Real.exp (-lam * q.1) - Real.exp (-lam * p.1)| *
          |u p.1 p.2 + δ₁ / Real.exp (-lam * p.1)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |Real.exp (-lam * q.1) - Real.exp (-lam * p.1)| * c₀ :=
          mul_le_mul_of_nonneg_left (by dsimp [c₀]; linarith) (abs_nonneg _)
      _ < (δ₁ / c₀) * c₀ := mul_lt_mul_of_pos_right hq2 hc₀
      _ = δ₁ := div_mul_cancel₀ δ₁ hc₀.ne'
  have hmul_cancel : Real.exp (-lam * p.1) * (u p.1 p.2 + δ₁ / Real.exp (-lam * p.1)) =
      Real.exp (-lam * p.1) * u p.1 p.2 + δ₁ := by
    rw [mul_add, mul_div_cancel₀ _ hexp_pos.ne']
  dsimp [δ₁] at hbound2 hmul_cancel ⊢
  linarith

private lemma upperSemicontinuousOn_neg_exp_mul {T lam : ℝ} {v : ℝ → ℝ → ℝ}
    (hlsc : LowerSemicontinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ)) :
    UpperSemicontinuousOn (fun p : ℝ × ℝ ↦ -(Real.exp (-lam * p.1) * v p.1 p.2))
      (Set.Icc 0 T ×ˢ Set.univ) := by
  have husc_neg : UpperSemicontinuousOn (Function.uncurry fun t x ↦ -v t x)
      (Set.Icc 0 T ×ˢ Set.univ) := fun p hp y hy ↦ by
    have hy' : -v p.1 p.2 < y := hy
    have hlt : -y < v p.1 p.2 := by linarith
    filter_upwards [hlsc p hp (-y) hlt] with q hq
    have hq' : -y < v q.1 q.2 := hq
    change -v q.1 q.2 < y; linarith
  have h := upperSemicontinuousOn_exp_mul (lam := lam) husc_neg
  have heq : (fun p : ℝ × ℝ ↦ -(Real.exp (-lam * p.1) * v p.1 p.2)) =
      fun p : ℝ × ℝ ↦ Real.exp (-lam * p.1) * (-v p.1 p.2) := by ext p; ring
  rwa [heq]

private lemma doubling_contradiction_step {J f ψ : ℝ → ℝ} {Lf : ℝ≥0}
    {T M Mf lam θ η ε L₁ L₂ C_J K_J t₀ x₀ s₀ y₀ : ℝ} {Ω : Set (ℝ × ℝ)} {u v : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hΩ_sub : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (hu : IsNonlocalViscositySubsolOn J f T Ω u)
    (hv : IsNonlocalViscositySupersolOn J f T Ω v)
    (hψ_cd : ContDiff ℝ ∞ ψ)
    (hL₁ : ∀ x, |deriv ψ x| ≤ L₁) (hL₂ : ∀ x, |deriv (deriv ψ) x| ≤ L₂)
    (hψ_out_int : ∀ x, IntegrableOn (fun y ↦ |ψ (x - y) - ψ x| * J y) {y : ℝ | 1 ≤ |y|} volume)
    (hψ_out_bd : ∀ x, ∫ y in {y : ℝ | 1 ≤ |y|}, |ψ (x - y) - ψ x| * J y ≤ C_J)
    (hlam : lam = (Lf : ℝ) + 1) (hθ : 0 < θ) (hη : 0 < η) (hε : 0 < ε)
    (hKJ_def : K_J = L₂ * (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) + C_J + 1)
    (hη_KJ : 2 * η * K_J ≤ θ / 2)
    (hM_bd : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M ∧ |v t x| ≤ M)
    (hMf : ∀ s, |reactionExt f s| ≤ Mf)
    (ht₀_Icc : t₀ ∈ Set.Icc 0 T) (hs₀_Icc : s₀ ∈ Set.Icc 0 T)
    (hk1Ω : (t₀, x₀) ∈ Ω) (hk2Ω : (s₀, y₀) ∈ Ω)
    (herr : |Real.exp (-lam * t₀) - Real.exp (-lam * s₀)| * ((Lf : ℝ) * M + Mf + 1) < θ / 4)
    (hwz_gap : θ ≤ Real.exp (-lam * t₀) * u t₀ x₀ - Real.exp (-lam * s₀) * v s₀ y₀)
    (hmax : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y,
      Real.exp (-lam * t) * u t x - Real.exp (-lam * s) * v s y -
        (x - y) ^ 2 / (2 * ε) - (t - s) ^ 2 / (2 * ε) - η * (ψ x + ψ y) ≤
      Real.exp (-lam * t₀) * u t₀ x₀ - Real.exp (-lam * s₀) * v s₀ y₀ -
        (x₀ - y₀) ^ 2 / (2 * ε) - (t₀ - s₀) ^ 2 / (2 * ε) - η * (ψ x₀ + ψ y₀)) :
    False := by
  let w : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-lam * t) * u t x
  let z : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-lam * t) * v t x
  have hmeas_u := (isNonlocalViscositySubsolOn_iff.mp hu).2.2.1
  have hmeas_v := (isNonlocalViscositySupersolOn_iff.mp hv).2.2.1
  have hlam_pos : 0 < lam := by rw [hlam]; positivity
  have hwz_bd : ∀ t ∈ Set.Icc 0 T, ∀ x, |w t x| ≤ M ∧ |z t x| ≤ M := fun t ht x ↦ by
    have he1 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    refine ⟨?_, ?_⟩
    · dsimp [w]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul he1 (hM_bd t ht x).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
    · dsimp [z]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul he1 (hM_bd t ht x).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  let φ₁ : ℝ → ℝ → ℝ := fun t x ↦ (x - y₀) ^ 2 / (2 * ε) + (t - s₀) ^ 2 / (2 * ε) + η * ψ x
  let φ₂ : ℝ → ℝ → ℝ := fun s y ↦ -((x₀ - y) ^ 2 / (2 * ε)) - (t₀ - s) ^ 2 / (2 * ε) - η * ψ y
  have hψ_c2 : ContDiff ℝ 2 ψ := hψ_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hφ₁_test : IsViscosityTestFn T φ₁ :=
    ((isViscosityTestFn_of_space T (((contDiff_id.sub contDiff_const).pow 2).div_const _)).add
      (isViscosityTestFn_of_time T (((contDiff_id.sub contDiff_const).pow 2).div_const _))).add
      (isViscosityTestFn_of_space T (contDiff_const.mul hψ_c2))
  have hφ₂_test : IsViscosityTestFn T φ₂ :=
    (((isViscosityTestFn_of_space T
      (((contDiff_const.sub contDiff_id).pow 2).div_const _)).neg).sub
      (isViscosityTestFn_of_time T (((contDiff_const.sub contDiff_id).pow 2).div_const _))).sub
      (isViscosityTestFn_of_space T (contDiff_const.mul hψ_c2))
  have hφ₁_max : ∀ t ∈ Set.Icc 0 T, ∀ x, w t x - φ₁ t x ≤ w t₀ x₀ - φ₁ t₀ x₀ := fun t ht x ↦ by
    have h := hmax t ht s₀ hs₀_Icc x y₀; dsimp [w, φ₁] at *; linarith
  have hφ₂_min : ∀ s ∈ Set.Icc 0 T, ∀ y, z s₀ y₀ - φ₂ s₀ y₀ ≤ z s y - φ₂ s y := fun s hs y ↦ by
    have h := hmax t₀ ht₀_Icc s hs x₀ y; dsimp [z, φ₂] at *; linarith
  have hdt_φ₁ : deriv (fun t ↦ φ₁ t x₀) t₀ = (t₀ - s₀) / ε := by
    have hsq := ((by simpa using (hasDerivAt_id t₀).sub_const s₀ :
      HasDerivAt (fun t : ℝ ↦ t - s₀) 1 t₀).pow 2).div_const (2 * ε)
    have hdiv : HasDerivAt (fun t : ℝ ↦ (t - s₀) ^ 2 / (2 * ε)) ((t₀ - s₀) / ε) t₀ :=
      (show 2 * (t₀ - s₀) ^ (2 - 1) * 1 / (2 * ε) = (t₀ - s₀) / ε by
        field_simp [hε.ne']; ring) ▸ hsq
    exact ((hdiv.const_add ((x₀ - y₀) ^ 2 / (2 * ε))).add_const (η * ψ x₀)).deriv
  have hdt_φ₂ : deriv (fun s ↦ φ₂ s y₀) s₀ = (t₀ - s₀) / ε := by
    have hsq := ((by simpa using (hasDerivAt_id s₀).const_sub t₀ :
      HasDerivAt (fun s : ℝ ↦ t₀ - s) (-1) s₀).pow 2).div_const (2 * ε)
    have hdiv : HasDerivAt (fun s : ℝ ↦ (t₀ - s) ^ 2 / (2 * ε)) (-((t₀ - s₀) / ε)) s₀ :=
      (show 2 * (t₀ - s₀) ^ (2 - 1) * (-1) / (2 * ε) = -((t₀ - s₀) / ε) by
        field_simp [hε.ne']; ring) ▸ hsq
    have htot := (hdiv.const_sub (-((x₀ - y₀) ^ 2 / (2 * ε)))).sub_const (η * ψ y₀)
    exact ((neg_neg ((t₀ - s₀) / ε)) ▸ htot).deriv
  -- Reaction + damping lower bound: ≥ 3θ/4.
  have hreact_ge : 3 * θ / 4 ≤
      lam * (w t₀ x₀ - z s₀ y₀) -
        (Real.exp (-lam * t₀) * reactionExt f (u t₀ x₀) -
          Real.exp (-lam * s₀) * reactionExt f (v s₀ y₀)) := by
    have hlip_f := abs_reactionExt_sub_le hLf (u t₀ x₀) (v s₀ y₀)
    have hdiff_split :
        Real.exp (-lam * t₀) * reactionExt f (u t₀ x₀) -
          Real.exp (-lam * s₀) * reactionExt f (v s₀ y₀) =
        Real.exp (-lam * t₀) * (reactionExt f (u t₀ x₀) - reactionExt f (v s₀ y₀)) +
          (Real.exp (-lam * t₀) - Real.exp (-lam * s₀)) * reactionExt f (v s₀ y₀) := by ring
    have h2_le : (Real.exp (-lam * t₀) - Real.exp (-lam * s₀)) * reactionExt f (v s₀ y₀) ≤
        |Real.exp (-lam * t₀) - Real.exp (-lam * s₀)| * Mf :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hMf _) (abs_nonneg _)))
    have huv_eq : Real.exp (-lam * t₀) * (u t₀ x₀ - v s₀ y₀) =
        (w t₀ x₀ - z s₀ y₀) + (Real.exp (-lam * s₀) - Real.exp (-lam * t₀)) * v s₀ y₀ := by
      dsimp [w, z]; ring
    have hterm_uv : |(Real.exp (-lam * s₀) - Real.exp (-lam * t₀)) * v s₀ y₀| ≤
        |Real.exp (-lam * t₀) - Real.exp (-lam * s₀)| * M := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hM_bd s₀ hs₀_Icc y₀).2 (abs_nonneg _)
    have htri := abs_add_le (w t₀ x₀ - z s₀ y₀)
      ((Real.exp (-lam * s₀) - Real.exp (-lam * t₀)) * v s₀ y₀)
    rw [abs_of_pos (lt_of_lt_of_le hθ hwz_gap)] at htri
    have hterm1 :
        Real.exp (-lam * t₀) * (reactionExt f (u t₀ x₀) - reactionExt f (v s₀ y₀)) ≤
          (Lf : ℝ) * (w t₀ x₀ - z s₀ y₀) +
            (Lf : ℝ) * |Real.exp (-lam * t₀) - Real.exp (-lam * s₀)| * M := by
      calc Real.exp (-lam * t₀) * (reactionExt f (u t₀ x₀) - reactionExt f (v s₀ y₀))
        _ ≤ Real.exp (-lam * t₀) * ((Lf : ℝ) * |u t₀ x₀ - v s₀ y₀|) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlip_f) (Real.exp_pos _).le
        _ = (Lf : ℝ) * |Real.exp (-lam * t₀) * (u t₀ x₀ - v s₀ y₀)| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]; ring
        _ ≤ (Lf : ℝ) * (w t₀ x₀ - z s₀ y₀ +
            |Real.exp (-lam * t₀) - Real.exp (-lam * s₀)| * M) := by
            rw [huv_eq]
            exact mul_le_mul_of_nonneg_left
              (htri.trans (add_le_add_right hterm_uv (w t₀ x₀ - z s₀ y₀))) Lf.coe_nonneg
        _ = (Lf : ℝ) * (w t₀ x₀ - z s₀ y₀) +
            (Lf : ℝ) * |Real.exp (-lam * t₀) - Real.exp (-lam * s₀)| * M := by ring
    have herr_tot :
        (Lf : ℝ) * |Real.exp (-lam * t₀) - Real.exp (-lam * s₀)| * M +
          |Real.exp (-lam * t₀) - Real.exp (-lam * s₀)| * Mf ≤ θ / 4 := by
      nlinarith [abs_nonneg (Real.exp (-lam * t₀) - Real.exp (-lam * s₀))]
    have hwz_w : θ ≤ w t₀ x₀ - z s₀ y₀ := hwz_gap
    have hlam_mul : lam * (w t₀ x₀ - z s₀ y₀) =
        (Lf : ℝ) * (w t₀ x₀ - z s₀ y₀) + (w t₀ x₀ - z s₀ y₀) := by rw [hlam]; ring
    linarith [hdiff_split, hlam_mul]
  -- Subtract the rescaled viscosity inequalities for every r ∈ (0, 1].
  have hbound_r : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      3 * θ / 4 ≤ (1 / ε) * (∫ y in Set.Ioo (-r) r, y ^ 2 * J y) + θ / 2 := by
    intro r ⟨hr0, hr1⟩
    have hsub := exp_rescaled_subsol_ineq hΩ_sub hu hφ₁_test hk1Ω hφ₁_max hr0
    have hsup := exp_rescaled_supersol_ineq hΩ_sub hv hφ₂_test hk2Ω hφ₂_min hr0
    rw [hdt_φ₁] at hsub
    rw [hdt_φ₂] at hsup
    have hin_φ₁ : nonlocalInnerOp J r (φ₁ t₀) x₀ =
        (1 / (2 * ε)) * (∫ y in Set.Ioo (-r) r, y ^ 2 * J y) +
          η * nonlocalInnerOp J r ψ x₀ := by
      rw [nonlocalInnerOp_def, nonlocalInnerOp_def]
      have hsq_int : IntegrableOn (fun y ↦ (1 / ε) * (y ^ 2 * J y)) (Set.Ioo (-r) r) volume :=
        (hJ.integrableOn_sq_Ioo hr0).const_mul (1 / ε)
      have hψ_int : IntegrableOn (fun y ↦ η * ((ψ (x₀ + y) + ψ (x₀ - y) - 2 * ψ x₀) * J y))
          (Set.Ioo (-r) r) volume :=
        (hJ.integrableOn_inner_of_contDiffOn_Icc (x := x₀) hr0 hψ_c2.contDiffOn).const_mul η
      have hcongr :
          (∫ y in Set.Ioo (-r) r, (φ₁ t₀ (x₀ + y) + φ₁ t₀ (x₀ - y) - 2 * φ₁ t₀ x₀) * J y) =
          ∫ y in Set.Ioo (-r) r, ((1 / ε) * (y ^ 2 * J y) +
            η * ((ψ (x₀ + y) + ψ (x₀ - y) - 2 * ψ x₀) * J y)) :=
        setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by
          dsimp [φ₁]; field_simp [hε.ne']; ring
      rw [hcongr, integral_add hsq_int hψ_int, integral_const_mul, integral_const_mul]; ring
    have hin_φ₂ : nonlocalInnerOp J r (φ₂ s₀) y₀ =
        -((1 / (2 * ε)) * (∫ y in Set.Ioo (-r) r, y ^ 2 * J y)) -
          η * nonlocalInnerOp J r ψ y₀ := by
      rw [nonlocalInnerOp_def, nonlocalInnerOp_def]
      have hsq_int : IntegrableOn (fun y ↦ (-(1 / ε)) * (y ^ 2 * J y)) (Set.Ioo (-r) r) volume :=
        (hJ.integrableOn_sq_Ioo hr0).const_mul (-(1 / ε))
      have hψ_int : IntegrableOn (fun y ↦ (-η) * ((ψ (y₀ + y) + ψ (y₀ - y) - 2 * ψ y₀) * J y))
          (Set.Ioo (-r) r) volume :=
        (hJ.integrableOn_inner_of_contDiffOn_Icc (x := y₀) hr0 hψ_c2.contDiffOn).const_mul (-η)
      have hcongr :
          (∫ y in Set.Ioo (-r) r, (φ₂ s₀ (y₀ + y) + φ₂ s₀ (y₀ - y) - 2 * φ₂ s₀ y₀) * J y) =
          ∫ y in Set.Ioo (-r) r, ((-(1 / ε)) * (y ^ 2 * J y) +
            (-η) * ((ψ (y₀ + y) + ψ (y₀ - y) - 2 * ψ y₀) * J y)) :=
        setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by
          dsimp [φ₂]; field_simp [hε.ne']; ring
      rw [hcongr, integral_add hsq_int hψ_int, integral_const_mul, integral_const_mul]; ring
    have hout_w_int : IntegrableOn (fun h ↦ (w t₀ (x₀ - h) - w t₀ x₀) * J h)
        {h : ℝ | r ≤ |h|} volume :=
      hJ.integrableOn_outer_diff x₀ hr0
        ((hmeas_u t₀ (hΩ_sub hk1Ω).1).const_mul (Real.exp (-lam * t₀)))
        ⟨M, fun x ↦ (hwz_bd t₀ ht₀_Icc x).1⟩
    have hout_z_int : IntegrableOn (fun h ↦ (z s₀ (y₀ - h) - z s₀ y₀) * J h)
        {h : ℝ | r ≤ |h|} volume :=
      hJ.integrableOn_outer_diff y₀ hr0
        ((hmeas_v s₀ (hΩ_sub hk2Ω).1).const_mul (Real.exp (-lam * s₀)))
        ⟨M, fun y ↦ (hwz_bd s₀ hs₀_Icc y).2⟩
    have hout_ψx_int := barrier_outer_integrableOn hJ hψ_cd hL₁ hψ_out_int x₀ hr0
    have hout_ψy_int := barrier_outer_integrableOn hJ hψ_cd hL₁ hψ_out_int y₀ hr0
    have hout_diff : nonlocalOuterOp J r (w t₀) x₀ - nonlocalOuterOp J r (z s₀) y₀ ≤
        η * (nonlocalOuterOp J r ψ x₀ + nonlocalOuterOp J r ψ y₀) := by
      rw [nonlocalOuterOp_def, nonlocalOuterOp_def, nonlocalOuterOp_def, nonlocalOuterOp_def,
        ← integral_sub hout_w_int hout_z_int, ← integral_add hout_ψx_int hout_ψy_int,
        ← integral_const_mul]
      refine setIntegral_mono_on (hout_w_int.sub hout_z_int)
        ((hout_ψx_int.add hout_ψy_int).const_mul η) (measurableSet_le_abs r) fun h _ ↦ ?_
      have hjump := hmax t₀ ht₀_Icc s₀ hs₀_Icc (x₀ - h) (y₀ - h)
      have hcancel : (x₀ - h - (y₀ - h)) ^ 2 = (x₀ - y₀) ^ 2 := by ring
      rw [hcancel] at hjump
      have hpt : (w t₀ (x₀ - h) - w t₀ x₀) - (z s₀ (y₀ - h) - z s₀ y₀) ≤
          η * ((ψ (x₀ - h) - ψ x₀) + (ψ (y₀ - h) - ψ y₀)) := by dsimp [w, z]; linarith
      have hmul := mul_le_mul_of_nonneg_right hpt (hJ.nonneg h)
      linarith
    have hψx_le : nonlocalInnerOp J r ψ x₀ + nonlocalOuterOp J r ψ x₀ ≤ K_J := by
      have h := barrier_inner_add_outer_le hJ hψ_cd hL₁ hL₂ hψ_out_int hψ_out_bd x₀ hr0 hr1
      linarith
    have hψy_le : nonlocalInnerOp J r ψ y₀ + nonlocalOuterOp J r ψ y₀ ≤ K_J := by
      have h := barrier_inner_add_outer_le hJ hψ_cd hL₁ hL₂ hψ_out_int hψ_out_bd y₀ hr0 hr1
      linarith
    have hsub_sup :
        lam * (w t₀ x₀ - z s₀ y₀) -
          (Real.exp (-lam * t₀) * reactionExt f (u t₀ x₀) -
            Real.exp (-lam * s₀) * reactionExt f (v s₀ y₀)) ≤
        (nonlocalInnerOp J r (φ₁ t₀) x₀ - nonlocalInnerOp J r (φ₂ s₀) y₀) +
          (nonlocalOuterOp J r (w t₀) x₀ - nonlocalOuterOp J r (z s₀) y₀) := by
      change lam * (Real.exp (-lam * t₀) * u t₀ x₀ - Real.exp (-lam * s₀) * v s₀ y₀) -
          (Real.exp (-lam * t₀) * reactionExt f (u t₀ x₀) -
            Real.exp (-lam * s₀) * reactionExt f (v s₀ y₀)) ≤
        (nonlocalInnerOp J r (φ₁ t₀) x₀ - nonlocalInnerOp J r (φ₂ s₀) y₀) +
          (nonlocalOuterOp J r (fun z ↦ Real.exp (-lam * t₀) * u t₀ z) x₀ -
            nonlocalOuterOp J r (fun z ↦ Real.exp (-lam * s₀) * v s₀ z) y₀)
      linarith
    rw [hin_φ₁, hin_φ₂] at hsub_sup
    have hhalf : (1 / (2 * ε)) * (∫ y in Set.Ioo (-r) r, y ^ 2 * J y) -
        -((1 / (2 * ε)) * (∫ y in Set.Ioo (-r) r, y ^ 2 * J y)) =
        (1 / ε) * (∫ y in Set.Ioo (-r) r, y ^ 2 * J y) := by ring
    have hη_bound :
        η * ((nonlocalInnerOp J r ψ x₀ + nonlocalOuterOp J r ψ x₀) +
          (nonlocalInnerOp J r ψ y₀ + nonlocalOuterOp J r ψ y₀)) ≤ θ / 2 := by
      calc η * ((nonlocalInnerOp J r ψ x₀ + nonlocalOuterOp J r ψ x₀) +
            (nonlocalInnerOp J r ψ y₀ + nonlocalOuterOp J r ψ y₀))
        _ ≤ η * (K_J + K_J) := mul_le_mul_of_nonneg_left (add_le_add hψx_le hψy_le) hη.le
        _ = 2 * η * K_J := by ring
        _ ≤ θ / 2 := hη_KJ
    linarith
  have htend : Tendsto (fun r : ℝ ↦ (1 / ε) * (∫ y in Set.Ioo (-r) r, y ^ 2 * J y) + θ / 2)
      (𝓝[>] 0) (𝓝 (θ / 2)) := by
    simpa using ((tendsto_integral_sq_Ioo_nhdsGT_zero hJ).const_mul (1 / ε)).add
      (tendsto_const_nhds (x := θ / 2))
  have hcontra : 3 * θ / 4 ≤ θ / 2 :=
    ge_of_tendsto htend (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
      exact hbound_r r hr)
  linarith

/-! ### Main parabolic comparison principles -/

/-- Parabolic comparison principle on a relatively open domain $\Omega \subseteq (0, T] \times
\mathbb{R}$: if $u$ is a viscosity subsolution and $v$ is a viscosity supersolution on $\Omega$
with $u(0, \cdot) \le v(0, \cdot)$ and $u \le v$ on $((0, T] \times \mathbb{R}) \setminus \Omega$,
then $u \le v$ on $[0, T] \times \mathbb{R}$. -/
theorem nonlocal_viscosity_comparison_on {J f : ℝ → ℝ} {Lf : ℝ≥0} {T : ℝ}
    {Ω : Set (ℝ × ℝ)} {u v : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hΩ_sub : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (hΩ_closed : IsClosed ((Set.Icc 0 T ×ˢ Set.univ) \ Ω))
    (hu : IsNonlocalViscositySubsolOn J f T Ω u)
    (hv : IsNonlocalViscositySupersolOn J f T Ω v)
    (hinit : ∀ x, u 0 x ≤ v 0 x)
    (hcomp : ∀ t ∈ Set.Ioc 0 T, ∀ x, (t, x) ∉ Ω → u t x ≤ v t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u t x ≤ v t x := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t_star, ht_star, x_star, hgt⟩ := hnot
  let lam : ℝ := (Lf : ℝ) + 1
  have hlam_pos : 0 < lam := by positivity
  let w : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-lam * t) * u t x
  let z : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-lam * t) * v t x
  obtain ⟨husc_u, ⟨Mu, hMu⟩, _, _⟩ := isNonlocalViscositySubsolOn_iff.mp hu
  obtain ⟨hlsc_v, ⟨Mv, hMv⟩, _, _⟩ := isNonlocalViscositySupersolOn_iff.mp hv
  let M : ℝ := max (max Mu Mv) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bd : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M ∧ |v t x| ≤ M := fun t ht x ↦
    ⟨(hMu t ht x).trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hMv t ht x).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hwz_bd : ∀ t ∈ Set.Icc 0 T, ∀ x, |w t x| ≤ M ∧ |z t x| ≤ M := fun t ht x ↦ by
    have he1 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    refine ⟨?_, ?_⟩
    · dsimp [w]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul he1 (hM_bd t ht x).1 (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
    · dsimp [z]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul he1 (hM_bd t ht x).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hwz_le_comp : ∀ t ∈ Set.Icc 0 T, ∀ x, (t, x) ∉ Ω → w t x ≤ z t x := fun t ht x hnotΩ ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · exact hinit x
    · exact hcomp t ⟨htpos, ht.2⟩ x hnotΩ
  let θ : ℝ := (w t_star x_star - z t_star x_star) / 2
  have hθ_pos : 0 < θ := by
    dsimp [θ, w, z]; linarith [mul_pos (Real.exp_pos (-lam * t_star)) (sub_pos.mpr hgt)]
  obtain ⟨ψ, hψ_cd, hψ_nn, hψ_even, hψ_coerc, ⟨L₁, L₂, hL₁, hL₂⟩, _, C_J, hCJ_nn, _,
    hψ_out_int, hψ_out_bd⟩ := exists_subadditive_levy_barrier hJ
  have hL₂_nn : 0 ≤ L₂ := (abs_nonneg _).trans (hL₂ 0)
  let K_J : ℝ := L₂ * (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) + C_J + 1
  have hKJ_pos : 0 < K_J := by
    have hint_nn : 0 ≤ ∫ y in Set.Icc (-1) 1, y ^ 2 * J y :=
      integral_nonneg fun y ↦ mul_nonneg (sq_nonneg y) (hJ.nonneg y)
    dsimp [K_J]; nlinarith
  let η : ℝ := min (θ / (4 * (ψ x_star + 1))) (θ / (4 * K_J))
  have hη_pos : 0 < η := lt_min (by positivity [hψ_nn x_star]) (by positivity)
  have hη_star : 2 * η * ψ x_star ≤ θ / 2 := by
    have h2 : 0 < ψ x_star + 1 := by linarith [hψ_nn x_star]
    have h3 : η * (4 * (ψ x_star + 1)) ≤ θ := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    nlinarith [hψ_nn x_star]
  have hη_KJ : 2 * η * K_J ≤ θ / 2 := by
    have h2 : η * (4 * K_J) ≤ θ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (hψ_coerc.eventually_gt_atTop (2 * M / η))
  let R : ℝ := max (max |x_star| 1) (max R₀ 0)
  have hR_big : ∀ x, R < |x| → 2 * M / η < ψ x := fun x hx ↦ by
    have hge : R₀ ≤ |x| := by
      linarith [le_trans (le_max_left R₀ 0) (le_max_right (max |x_star| 1) (max R₀ 0))]
    rcases le_total 0 x with hnn | hnp
    · simpa [abs_of_nonneg hnn] using hR₀ |x| hge
    · simpa [abs_of_nonpos hnp, hψ_even] using hR₀ |x| hge
  let K_box : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Set.Icc 0 T ×ˢ Set.Icc (-R) R) ×ˢ (Set.Icc 0 T ×ˢ Set.Icc (-R) R)
  have hK_compact : IsCompact K_box :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hstar_mem : ((t_star, x_star), (t_star, x_star)) ∈ K_box := by
    have hxR : x_star ∈ Set.Icc (-R) R :=
      abs_le.mp (le_trans (le_max_left |x_star| 1) (le_max_left _ _))
    exact ⟨⟨ht_star, hxR⟩, ⟨ht_star, hxR⟩⟩
  have husc_w : UpperSemicontinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ) :=
    upperSemicontinuousOn_exp_mul husc_u
  have husc_neg_z : UpperSemicontinuousOn (fun p : ℝ × ℝ ↦ -z p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ) := upperSemicontinuousOn_neg_exp_mul hlsc_v
  let Ψ : ℝ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ε P ↦
    w P.1.1 P.1.2 - z P.2.1 P.2.2 - (P.1.2 - P.2.2) ^ 2 / (2 * ε) -
      (P.1.1 - P.2.1) ^ 2 / (2 * ε) - η * (ψ P.1.2 + ψ P.2.2)
  have hexists_max : ∀ ε > 0, ∃ P ∈ K_box,
      (∀ Q : (ℝ × ℝ) × (ℝ × ℝ), Q.1.1 ∈ Set.Icc 0 T → Q.2.1 ∈ Set.Icc 0 T → Ψ ε Q ≤ Ψ ε P) ∧
      θ ≤ Ψ ε P := by
    intro ε hε
    have husc_Ψ : UpperSemicontinuousOn (Ψ ε) K_box := by
      have h1 := husc_w.comp continuous_fst.continuousOn (t := K_box) fun P hP ↦ ⟨hP.1.1, trivial⟩
      have h2 := husc_neg_z.comp continuous_snd.continuousOn (t := K_box)
        fun P hP ↦ ⟨hP.2.1, trivial⟩
      have hpx : Continuous (fun P : (ℝ × ℝ) × (ℝ × ℝ) ↦ P.1.2) :=
        continuous_snd.comp continuous_fst
      have hpy : Continuous (fun P : (ℝ × ℝ) × (ℝ × ℝ) ↦ P.2.2) :=
        continuous_snd.comp continuous_snd
      have hpt : Continuous (fun P : (ℝ × ℝ) × (ℝ × ℝ) ↦ P.1.1) :=
        continuous_fst.comp continuous_fst
      have hps : Continuous (fun P : (ℝ × ℝ) × (ℝ × ℝ) ↦ P.2.1) :=
        continuous_fst.comp continuous_snd
      have h3 : UpperSemicontinuousOn (fun P : (ℝ × ℝ) × (ℝ × ℝ) ↦
          -((P.1.2 - P.2.2) ^ 2 / (2 * ε)) - (P.1.1 - P.2.1) ^ 2 / (2 * ε) -
            η * (ψ P.1.2 + ψ P.2.2)) K_box :=
        ((((((hpx.sub hpy).pow 2).div_const (2 * ε)).neg).sub
          (((hpt.sub hps).pow 2).div_const (2 * ε))).sub
          (continuous_const.mul ((hψ_cd.continuous.comp hpx).add
            (hψ_cd.continuous.comp hpy)))).continuousOn.upperSemicontinuousOn
      have hsum := (h1.add h2).add h3
      have hfun_eq : (fun P : (ℝ × ℝ) × (ℝ × ℝ) ↦
          ((fun p : ℝ × ℝ ↦ w p.1 p.2) ∘ Prod.fst) P +
            ((fun p : ℝ × ℝ ↦ -z p.1 p.2) ∘ Prod.snd) P +
            (-((P.1.2 - P.2.2) ^ 2 / (2 * ε)) - (P.1.1 - P.2.1) ^ 2 / (2 * ε) -
              η * (ψ P.1.2 + ψ P.2.2))) = Ψ ε := by
        ext P; dsimp [Ψ]; ring
      rwa [hfun_eq] at hsum
    obtain ⟨P, hP_mem, hP_max⟩ := husc_Ψ.exists_isMaxOn ⟨_, hstar_mem⟩ hK_compact
    have hP_ge : θ ≤ Ψ ε P := by
      have hdiag : Ψ ε ((t_star, x_star), (t_star, x_star)) =
          w t_star x_star - z t_star x_star - 2 * η * ψ x_star := by dsimp [Ψ]; ring
      have htw : w t_star x_star - z t_star x_star = 2 * θ := by dsimp [θ]; ring
      have hle : θ ≤ Ψ ε ((t_star, x_star), (t_star, x_star)) := by
        rw [hdiag, htw]; linarith [hη_star, hθ_pos]
      exact hle.trans (hP_max hstar_mem)
    refine ⟨P, hP_mem, fun Q hQt hQs ↦ ?_, hP_ge⟩
    by_cases hQ_mem : Q ∈ K_box
    · exact hP_max hQ_mem
    · have hout : R < |Q.1.2| ∨ R < |Q.2.2| := by
        by_contra hboth; push Not at hboth
        exact hQ_mem ⟨⟨hQt, abs_le.mp hboth.1⟩, ⟨hQs, abs_le.mp hboth.2⟩⟩
      have hψ_big : 2 * M < η * (ψ Q.1.2 + ψ Q.2.2) := hout.elim
        (fun hx ↦ by nlinarith [(div_lt_iff₀ hη_pos).mp (hR_big Q.1.2 hx), hψ_nn Q.2.2])
        (fun hy ↦ by nlinarith [(div_lt_iff₀ hη_pos).mp (hR_big Q.2.2 hy), hψ_nn Q.1.2])
      have h1 : w Q.1.1 Q.1.2 ≤ M := (le_abs_self _).trans (hwz_bd Q.1.1 hQt Q.1.2).1
      have h2 : -z Q.2.1 Q.2.2 ≤ M := (neg_le_abs _).trans (hwz_bd Q.2.1 hQs Q.2.2).2
      have h3 : 0 ≤ (Q.1.2 - Q.2.2) ^ 2 / (2 * ε) := by positivity
      have h4 : 0 ≤ (Q.1.1 - Q.2.1) ^ 2 / (2 * ε) := by positivity
      dsimp [Ψ] at *; linarith
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ by dsimp [εSeq]; positivity
  choose P hP_mem hP_max hP_ge using fun n : ℕ ↦ hexists_max (εSeq n) (hε_pos n)
  obtain ⟨Pbar, hPbar_mem, φ_sub, hφ_mono, hP_tend⟩ := hK_compact.tendsto_subseq hP_mem
  have hε_sub_zero : Tendsto (fun k ↦ εSeq (φ_sub k)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
  have hdist_sq : ∀ n : ℕ,
      ((P n).1.2 - (P n).2.2) ^ 2 + ((P n).1.1 - (P n).2.1) ^ 2 ≤ 4 * M * εSeq n := fun n ↦ by
    have hge := hP_ge n
    have h1 : w (P n).1.1 (P n).1.2 ≤ M :=
      (le_abs_self _).trans (hwz_bd (P n).1.1 (hP_mem n).1.1 (P n).1.2).1
    have h2 : -z (P n).2.1 (P n).2.2 ≤ M :=
      (neg_le_abs _).trans (hwz_bd (P n).2.1 (hP_mem n).2.1 (P n).2.2).2
    have h3 : 0 ≤ η * (ψ (P n).1.2 + ψ (P n).2.2) :=
      mul_nonneg hη_pos.le (add_nonneg (hψ_nn _) (hψ_nn _))
    dsimp [Ψ] at hge
    have hpen : (((P n).1.2 - (P n).2.2) ^ 2 + ((P n).1.1 - (P n).2.1) ^ 2) / (2 * εSeq n) ≤
        2 * M := by rw [add_div]; linarith
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * εSeq n)).mp hpen]
  have hPbar_eq : Pbar.1 = Pbar.2 := by
    have ht_diff := (((continuous_fst.comp continuous_fst).sub
      (continuous_fst.comp continuous_snd)).pow 2).continuousAt.tendsto.comp hP_tend
    have hx_diff := (((continuous_snd.comp continuous_fst).sub
      (continuous_snd.comp continuous_snd)).pow 2).continuousAt.tendsto.comp hP_tend
    have hle_zero : (Pbar.1.2 - Pbar.2.2) ^ 2 + (Pbar.1.1 - Pbar.2.1) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto (hx_diff.add ht_diff)
        (by simpa using hε_sub_zero.const_mul (4 * M))
        (Eventually.of_forall fun k ↦ hdist_sq (φ_sub k))
    have ht0 : Pbar.1.1 = Pbar.2.1 := by
      linarith [sq_eq_zero_iff.mp (show (Pbar.1.1 - Pbar.2.1) ^ 2 = 0 by
        nlinarith [sq_nonneg (Pbar.1.2 - Pbar.2.2)])]
    have hx0 : Pbar.1.2 = Pbar.2.2 := by
      linarith [sq_eq_zero_iff.mp (show (Pbar.1.2 - Pbar.2.2) ^ 2 = 0 by
        nlinarith [sq_nonneg (Pbar.1.1 - Pbar.2.1)])]
    exact Prod.ext ht0 hx0
  have hPbar_in_Ω : Pbar.1 ∈ Ω := by
    by_contra hnotΩ
    have hle_bar := sub_nonpos.mpr (hwz_le_comp Pbar.1.1 hPbar_mem.1.1 Pbar.1.2 hnotΩ)
    have hP1_tend : Tendsto (fun k ↦ (P (φ_sub k)).1) atTop
        (𝓝[Set.Icc 0 T ×ˢ Set.univ] Pbar.1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_fst.continuousAt.tendsto.comp hP_tend)
        (Eventually.of_forall fun k ↦ ⟨(hP_mem (φ_sub k)).1.1, Set.mem_univ _⟩)
    have hP2_tend : Tendsto (fun k ↦ (P (φ_sub k)).2) atTop
        (𝓝[Set.Icc 0 T ×ˢ Set.univ] Pbar.2) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_snd.continuousAt.tendsto.comp hP_tend)
        (Eventually.of_forall fun k ↦ ⟨(hP_mem (φ_sub k)).2.1, Set.mem_univ _⟩)
    have hev1 : ∀ᶠ k in atTop, w (P (φ_sub k)).1.1 (P (φ_sub k)).1.2 <
        w Pbar.1.1 Pbar.1.2 + θ / 3 :=
      hP1_tend (husc_w Pbar.1 ⟨hPbar_mem.1.1, Set.mem_univ _⟩ _ (by linarith))
    have hev2 : ∀ᶠ k in atTop, -z (P (φ_sub k)).2.1 (P (φ_sub k)).2.2 <
        -z Pbar.2.1 Pbar.2.2 + θ / 3 :=
      hP2_tend (husc_neg_z Pbar.2 ⟨hPbar_mem.2.1, Set.mem_univ _⟩ _ (by linarith))
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have hge_k := hP_ge (φ_sub k)
    have hnn1 : 0 ≤ ((P (φ_sub k)).1.2 - (P (φ_sub k)).2.2) ^ 2 / (2 * εSeq (φ_sub k)) := by
      positivity [hε_pos (φ_sub k)]
    have hnn2 : 0 ≤ ((P (φ_sub k)).1.1 - (P (φ_sub k)).2.1) ^ 2 / (2 * εSeq (φ_sub k)) := by
      positivity [hε_pos (φ_sub k)]
    have hnn3 : 0 ≤ η * (ψ (P (φ_sub k)).1.2 + ψ (P (φ_sub k)).2.2) :=
      mul_nonneg hη_pos.le (add_nonneg (hψ_nn _) (hψ_nn _))
    have hz_eq : z Pbar.2.1 Pbar.2.2 = z Pbar.1.1 Pbar.1.2 := by rw [← hPbar_eq]
    dsimp [Ψ] at hge_k; linarith
  have hP1_in_Ω : ∀ᶠ k in atTop, (P (φ_sub k)).1 ∈ Ω := by
    filter_upwards [(continuous_fst.continuousAt.tendsto.comp hP_tend)
      (hΩ_closed.isOpen_compl.mem_nhds fun h ↦ h.2 hPbar_in_Ω)] with k hk
    by_contra hnot_k; exact hk ⟨⟨(hP_mem (φ_sub k)).1.1, trivial⟩, hnot_k⟩
  have hP2_in_Ω : ∀ᶠ k in atTop, (P (φ_sub k)).2 ∈ Ω := by
    filter_upwards [(continuous_snd.continuousAt.tendsto.comp hP_tend)
      (hΩ_closed.isOpen_compl.mem_nhds fun h ↦ h.2 (hPbar_eq ▸ hPbar_in_Ω))] with k hk
    by_contra hnot_k; exact hk ⟨⟨(hP_mem (φ_sub k)).2.1, trivial⟩, hnot_k⟩
  obtain ⟨Mf_raw, hMf_raw⟩ := exists_bound_reactionExt hLf.continuousOn
  let Mf : ℝ := max Mf_raw 1
  have hMf_pos : 0 < Mf := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMf : ∀ s, |reactionExt f s| ≤ Mf := fun s ↦ (hMf_raw s).trans (le_max_left _ _)
  have hexp_diff_zero : Tendsto
      (fun k ↦ |Real.exp (-lam * (P (φ_sub k)).1.1) - Real.exp (-lam * (P (φ_sub k)).2.1)|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ Real.exp (-lam * (P (φ_sub k)).1.1))
        atTop (𝓝 (Real.exp (-lam * Pbar.1.1))) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.comp continuous_fst))).continuousAt.tendsto.comp
        hP_tend
    have h2 : Tendsto (fun k ↦ Real.exp (-lam * (P (φ_sub k)).2.1))
        atTop (𝓝 (Real.exp (-lam * Pbar.1.1))) := by
      rw [hPbar_eq]
      exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_fst.comp continuous_snd))).continuousAt.tendsto.comp
        hP_tend
    simpa using (h1.sub h2).abs
  let C_err : ℝ := (Lf : ℝ) * M + Mf + 1
  have hCerr_pos : 0 < C_err := by positivity
  have hev_err : ∀ᶠ k in atTop,
      |Real.exp (-lam * (P (φ_sub k)).1.1) - Real.exp (-lam * (P (φ_sub k)).2.1)| * C_err <
        θ / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp hexp_diff_zero (θ / (4 * C_err)) (by positivity)]
      with k hk
    have hk' : |Real.exp (-lam * (P (φ_sub k)).1.1) - Real.exp (-lam * (P (φ_sub k)).2.1)| <
        θ / (4 * C_err) := by simpa [Real.dist_eq, abs_abs] using hk
    have := mul_lt_mul_of_pos_right hk' hCerr_pos
    rwa [show θ / (4 * C_err) * C_err = θ / 4 by field_simp [hCerr_pos.ne']] at this
  obtain ⟨k, hk1Ω, hk2Ω, hk_err⟩ := (hP1_in_Ω.and (hP2_in_Ω.and hev_err)).exists
  have hwz_gap : θ ≤ Real.exp (-lam * (P (φ_sub k)).1.1) * u (P (φ_sub k)).1.1 (P (φ_sub k)).1.2 -
      Real.exp (-lam * (P (φ_sub k)).2.1) * v (P (φ_sub k)).2.1 (P (φ_sub k)).2.2 := by
    have hge := hP_ge (φ_sub k)
    have hnn1 : 0 ≤ ((P (φ_sub k)).1.2 - (P (φ_sub k)).2.2) ^ 2 / (2 * εSeq (φ_sub k)) := by
      positivity [hε_pos (φ_sub k)]
    have hnn2 : 0 ≤ ((P (φ_sub k)).1.1 - (P (φ_sub k)).2.1) ^ 2 / (2 * εSeq (φ_sub k)) := by
      positivity [hε_pos (φ_sub k)]
    have hnn3 : 0 ≤ η * (ψ (P (φ_sub k)).1.2 + ψ (P (φ_sub k)).2.2) :=
      mul_nonneg hη_pos.le (add_nonneg (hψ_nn _) (hψ_nn _))
    dsimp [Ψ, w, z] at hge; linarith
  exact doubling_contradiction_step hJ hLf hΩ_sub hu hv hψ_cd hL₁ hL₂ hψ_out_int hψ_out_bd
    rfl hθ_pos hη_pos (hε_pos (φ_sub k)) rfl hη_KJ hM_bd hMf
    (hP_mem (φ_sub k)).1.1 (hP_mem (φ_sub k)).2.1 hk1Ω hk2Ω hk_err hwz_gap
    fun t ht s hs x y ↦ hP_max (φ_sub k) ((t, x), (s, y)) ht hs

/-- Whole-space parabolic comparison principle on $(0, T] \times \mathbb{R}$: if $u$ is a
viscosity subsolution and $v$ is a viscosity supersolution on $(0, T] \times \mathbb{R}$ with
$u(0, \cdot) \le v(0, \cdot)$, then $u \le v$ on $[0, T] \times \mathbb{R}$. -/
theorem nonlocal_viscosity_comparison {J f : ℝ → ℝ} {Lf : ℝ≥0} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1)) (hT : 0 < T)
    (hu : IsNonlocalViscositySubsol J f T u) (hv : IsNonlocalViscositySupersol J f T v)
    (hinit : ∀ x, u 0 x ≤ v 0 x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u t x ≤ v t x := by
  have hclosed : IsClosed ((Set.Icc 0 T ×ˢ (Set.univ : Set ℝ)) \ (Set.Ioc 0 T ×ˢ Set.univ)) := by
    rw [show (Set.Icc 0 T ×ˢ (Set.univ : Set ℝ)) \ (Set.Ioc 0 T ×ˢ Set.univ) =
        ({(0 : ℝ)} ×ˢ Set.univ) by
      ext ⟨t, x⟩; simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioc, Set.mem_univ,
        and_true, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨h0, hT'⟩, hnot⟩ ↦ le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨hlt, hT'⟩) h0,
        fun h ↦ by subst h; exact ⟨⟨le_rfl, hT.le⟩, fun h1 ↦ lt_irrefl 0 h1.1⟩⟩]
    exact isClosed_singleton.prod isClosed_univ
  exact nonlocal_viscosity_comparison_on hJ hLf Set.Subset.rfl hclosed
    (isNonlocalViscositySubsol_iff.mp hu) (isNonlocalViscositySupersol_iff.mp hv)
    hinit fun t ht x hnot ↦ absurd ⟨ht, Set.mem_univ x⟩ hnot

/-! ### Uniqueness, monotonicity, and symmetry corollaries for global viscosity solutions -/

/-- Order preservation for global viscosity solutions: if $f_1 \le f_2$ on $[0, 1]$ (with $f_2$
Lipschitz on $[0, 1]$) and $u_0 \le v_0$, then $u(t, x) \le v(t, x)$ for all $t \ge 0$ and
$x \in \mathbb{R}$. -/
theorem IsGlobalNonlocalViscositySol.le_of_init_le {J f₁ f₂ u₀ v₀ : ℝ → ℝ} {Lf : ℝ≥0}
    {u v : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f₂ (Set.Icc 0 1))
    (hf : ∀ s ∈ Set.Icc 0 1, f₁ s ≤ f₂ s)
    (hu : IsGlobalNonlocalViscositySol J f₁ u₀ u)
    (hv : IsGlobalNonlocalViscositySol J f₂ v₀ v)
    (hinit : ∀ x, u₀ x ≤ v₀ x) :
    ∀ t ≥ 0, ∀ x, u t x ≤ v t x := fun t ht x ↦ by
  obtain ⟨_, _, hu0, hu_visc⟩ := isGlobalNonlocalViscositySol_iff.mp hu
  obtain ⟨_, _, hv0, hv_visc⟩ := isGlobalNonlocalViscositySol_iff.mp hv
  have hT : 0 < t + 1 := by linarith
  exact nonlocal_viscosity_comparison hJ hLf hT ((hu_visc (t + 1) hT).1.of_le_reaction hf)
    (hv_visc (t + 1) hT).2 (fun y ↦ by rw [hu0 y, hv0 y]; exact hinit y) t ⟨ht, by linarith⟩ x

/-- Uniqueness of global viscosity solutions with given initial datum $u_0$. -/
theorem IsGlobalNonlocalViscositySol.unique {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0} {u v : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hv : IsGlobalNonlocalViscositySol J f u₀ v) :
    ∀ t ≥ 0, ∀ x, u t x = v t x := fun t ht x ↦
  le_antisymm
    (hu.le_of_init_le hJ hLf (fun _ _ ↦ le_rfl) hv (fun _ ↦ le_rfl) t ht x)
    (hv.le_of_init_le hJ hLf (fun _ _ ↦ le_rfl) hu (fun _ ↦ le_rfl) t ht x)

/-- Range invariance in $[0, 1]$: if $f(0) = f(1) = 0$ and $u_0(x) \in [0, 1]$ for all $x$, then
$u(t, x) \in [0, 1]$ for all $t \ge 0$ and $x \in \mathbb{R}$. -/
theorem IsGlobalNonlocalViscositySol.mem_Icc_zero_one {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0}
    {u : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hinit : ∀ x, u₀ x ∈ Set.Icc 0 1) :
    ∀ t ≥ 0, ∀ x, u t x ∈ Set.Icc 0 1 := by
  intro t ht x
  refine ⟨?_, ?_⟩
  · exact (isGlobalNonlocalViscositySol_const_zero hJ hf0).le_of_init_le hJ hLf
      (fun _ _ ↦ le_rfl) hu (fun y ↦ (hinit y).1) t ht x
  · exact hu.le_of_init_le hJ hLf (fun _ _ ↦ le_rfl)
      (isGlobalNonlocalViscositySol_const_one hJ hf1) (fun y ↦ (hinit y).2) t ht x

/-- Spatial translation invariance of global viscosity solutions. -/
theorem IsGlobalNonlocalViscositySol.translate_space {J f u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsGlobalNonlocalViscositySol J f u₀ u) (h : ℝ) :
    IsGlobalNonlocalViscositySol J f (fun x ↦ u₀ (x + h)) (fun t x ↦ u t (x + h)) := by
  obtain ⟨hcont, hbdd, hu0, hvisc⟩ := isGlobalNonlocalViscositySol_iff.mp hu
  rw [isGlobalNonlocalViscositySol_iff]
  refine ⟨?_, ?_, fun x ↦ hu0 (x + h), fun T hT ↦
    ⟨(hvisc T hT).1.translate_space h, (hvisc T hT).2.translate_space h⟩⟩
  · have hshift : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2 + h)) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    exact hcont.comp hshift.continuousOn fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩
  · intro T hT
    obtain ⟨M, hM⟩ := hbdd T hT
    exact ⟨M, fun t ht x ↦ hM t ht (x + h)⟩

/-- Forward time-shift invariance of global viscosity solutions: for $\tau \ge 0$, the shifted
function $(t, x) \mapsto u(t + \tau, x)$ is a global viscosity solution with initial datum
$u(\tau, \cdot)$. -/
theorem IsGlobalNonlocalViscositySol.shift_time {J f u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsGlobalNonlocalViscositySol J f u₀ u) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsGlobalNonlocalViscositySol J f (u τ) (fun t x ↦ u (t + τ) x) := by
  obtain ⟨hcont, hbdd, _, hvisc⟩ := isGlobalNonlocalViscositySol_iff.mp hu
  rw [isGlobalNonlocalViscositySol_iff]
  refine ⟨?_, ?_, fun x ↦ by simp, fun T hT ↦ ?_⟩
  · have hshift : Continuous (fun p : ℝ × ℝ ↦ (p.1 + τ, p.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    refine hcont.comp hshift.continuousOn fun p hp ↦ ?_
    have hp1 : 0 ≤ p.1 := hp.1
    exact ⟨by change (0 : ℝ) ≤ p.1 + τ; linarith, Set.mem_univ _⟩
  · intro T hT
    obtain ⟨M, hM⟩ := hbdd (T + τ) (by linarith)
    exact ⟨M, fun t ht x ↦ hM (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x⟩
  · exact ⟨(hvisc (T + τ) (by linarith)).1.shift_time hτ,
      (hvisc (T + τ) (by linarith)).2.shift_time hτ⟩

/-- Preservation of spatial antitonicity: if $u_0$ is antitone on $\mathbb{R}$, then $u(t, \cdot)$
is antitone on $\mathbb{R}$ for every $t \ge 0$. -/
theorem IsGlobalNonlocalViscositySol.antitone_x {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0} {u : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1))
    (hu : IsGlobalNonlocalViscositySol J f u₀ u) (hanti : Antitone u₀) :
    ∀ t ≥ 0, Antitone (u t) := by
  intro t ht x y hxy
  have hshift := hu.translate_space (y - x)
  have hinit : ∀ z, u₀ (z + (y - x)) ≤ u₀ z := fun z ↦ hanti (by linarith)
  have hle := hshift.le_of_init_le hJ hLf (fun _ _ ↦ le_rfl) hu hinit t ht x
  simpa using hle

/-- Comparing a global viscosity solution $u$ against a viscosity supersolution $v$ on a relatively
open domain $\Omega \subseteq (0, T] \times \mathbb{R}$. -/
theorem IsGlobalNonlocalViscositySol.le_of_supersol_on {J f u₀ : ℝ → ℝ} {Lf : ℝ≥0} {T : ℝ}
    {Ω : Set (ℝ × ℝ)} {u v : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1)) (hT : 0 < T)
    (hΩ_sub : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (hΩ_closed : IsClosed ((Set.Icc 0 T ×ˢ Set.univ) \ Ω))
    (hu : IsGlobalNonlocalViscositySol J f u₀ u)
    (hv : IsNonlocalViscositySupersolOn J f T Ω v)
    (hinit : ∀ x, u₀ x ≤ v 0 x)
    (hcomp : ∀ t ∈ Set.Ioc 0 T, ∀ x, (t, x) ∉ Ω → u t x ≤ v t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u t x ≤ v t x := by
  obtain ⟨_, _, hu0, hvisc⟩ := isGlobalNonlocalViscositySol_iff.mp hu
  exact nonlocal_viscosity_comparison_on hJ hLf hΩ_sub hΩ_closed
    ((isNonlocalViscositySubsol_iff.mp (hvisc T hT).1).mono_domain hΩ_sub) hv
    (fun x ↦ by rw [hu0 x]; exact hinit x) hcomp

/-- Comparing a global viscosity solution $v$ against a viscosity subsolution $u$ on a relatively
open domain $\Omega \subseteq (0, T] \times \mathbb{R}$. -/
theorem IsGlobalNonlocalViscositySol.ge_of_subsol_on {J f v₀ : ℝ → ℝ} {Lf : ℝ≥0} {T : ℝ}
    {Ω : Set (ℝ × ℝ)} {u v : ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hLf : LipschitzOnWith Lf f (Set.Icc 0 1)) (hT : 0 < T)
    (hΩ_sub : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (hΩ_closed : IsClosed ((Set.Icc 0 T ×ˢ Set.univ) \ Ω))
    (hu : IsNonlocalViscositySubsolOn J f T Ω u)
    (hv : IsGlobalNonlocalViscositySol J f v₀ v)
    (hinit : ∀ x, u 0 x ≤ v₀ x)
    (hcomp : ∀ t ∈ Set.Ioc 0 T, ∀ x, (t, x) ∉ Ω → u t x ≤ v t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u t x ≤ v t x := by
  obtain ⟨_, _, hv0, hvisc⟩ := isGlobalNonlocalViscositySol_iff.mp hv
  exact nonlocal_viscosity_comparison_on hJ hLf hΩ_sub hΩ_closed
    hu ((isNonlocalViscositySupersol_iff.mp (hvisc T hT).2).mono_domain hΩ_sub)
    (fun x ↦ by rw [hv0 x]; exact hinit x) hcomp

end NonlocalPropagation
