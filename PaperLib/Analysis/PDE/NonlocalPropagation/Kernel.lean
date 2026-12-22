module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Symmetric Lévy Dispersal Kernels and Principal-Value Operators

One-dimensional nonlocal dispersal calculus for symmetric nonnegative Lévy jump kernels
$J \colon \mathbb{R} \to [0, \infty)$ satisfying $\int_{[-1, 1]} y^2 J(y)\,\mathrm{d}y < \infty$
and $\int_{|y| \ge 1} J(y)\,\mathrm{d}y < \infty$: truncated, inner second-difference, outer tail,
and principal-value operators; principal-value convergence, scale invariance, $L^1$ representations,
pointwise maximum/contact principles, translation equivariance, and $C^2$ bounds; and positive and
negative kernel benchmarks.

## Main declarations

* `NonlocalPropagation.IsSymmetricLevyKernel`,
  `NonlocalPropagation.IsNontrivialSymmetricLevyKernel`: symmetric
  nonnegative Lévy kernels, $\min(y^2, 1) J(y)$ integrability, shifted-scale integrability, and
  positive-measure nontriviality characterizations.
* `NonlocalPropagation.nonlocalTruncOp`, `NonlocalPropagation.nonlocalInnerOp`,
  `NonlocalPropagation.nonlocalOuterOp`,
  `NonlocalPropagation.nonlocalPVOp`: truncated, inner singular, outer tail, and principal-value
  nonlocal
  dispersal operators, tail splittings, linearity, and translation equivariance.
* `NonlocalPropagation.IsSymmetricLevyKernel.tendsto_nonlocalTruncOp_nhdsGT_zero`,
  `NonlocalPropagation.IsSymmetricLevyKernel.nonlocalPVOp_eq_add_scale`,
  `NonlocalPropagation.IsSymmetricLevyKernel.nonlocalPVOp_eq_integral_of_integrable`,
  `NonlocalPropagation.IsSymmetricLevyKernel.nonlocalPVOp_mono_of_contact`,
  `NonlocalPropagation.IsSymmetricLevyKernel.abs_nonlocalPVOp_le`: principal-value limit, scale
  invariance,
  $L^1$ representation, contact-point monotonicity, and global $C^2_b$ bounds.
* `NonlocalPropagation.gaussianLevyKernel`, `NonlocalPropagation.fractionalLevyKernel`,
  `NonlocalPropagation.isNontrivialSymmetricLevyKernel_gaussianLevyKernel`,
  `NonlocalPropagation.isNontrivialSymmetricLevyKernel_fractionalLevyKernel`,
  `NonlocalPropagation.not_isNontrivialSymmetricLevyKernel_zero`,
  `NonlocalPropagation.not_isSymmetricLevyKernel_id`,
  `NonlocalPropagation.not_isSymmetricLevyKernel_abs_rpow_neg_three`: Gaussian and fractional ($0
  < s < 1$)
  benchmarks alongside non-examples.

## References

* Emeric Bouin, Jérôme Coville, Xi Zhang, *Acceleration or finite speed propagation in
  integro-differential equations with logarithmic Allee effect*, arXiv:2412.06505 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace NonlocalPropagation

open Filter _root_.MeasureTheory Set
open scoped ContDiff ENNReal Topology

private lemma measurableSet_le_abs (r : ℝ) : MeasurableSet {y : ℝ | r ≤ |y|} :=
  measurableSet_le measurable_const continuous_abs.measurable

private lemma setIntegral_comp_neg (s : Set ℝ) (g : ℝ → ℝ) :
    ∫ y in Neg.neg ⁻¹' s, g (-y) = ∫ y in s, g y :=
  (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding g s

private lemma aestronglyMeasurable_comp_sub_left {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u volume) (x : ℝ) :
    AEStronglyMeasurable (fun y ↦ u (x - y)) volume :=
  hu.comp_measurePreserving (volume.measurePreserving_sub_left x)

private lemma aestronglyMeasurable_comp_add_left {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u volume) (x : ℝ) :
    AEStronglyMeasurable (fun y ↦ u (x + y)) volume :=
  hu.comp_measurePreserving (measurePreserving_add_left volume x)

private lemma setOf_le_abs_eq_Iic_union_Ici (r : ℝ) :
    {y : ℝ | r ≤ |y|} = Set.Iic (-r) ∪ Set.Ici r := by
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs']

private lemma secondDiff_eq_deriv_deriv_mul_sq {u : ℝ → ℝ} {x η y : ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc (x - η) (x + η))) (hy0 : y ≠ 0) (hy : |y| ≤ η) :
    ∃ ξ ∈ Set.Ioo (x - |y|) (x + |y|),
      u (x + y) + u (x - y) - 2 * u x = deriv (deriv u) ξ * y ^ 2 := by
  have hpos : 0 < |y| := abs_pos.mpr hy0
  have hcd : ∀ z ∈ Set.Ioo (x - η) (x + η), ContDiffAt ℝ 2 u z := fun z hz ↦
    hu.contDiffAt (Icc_mem_nhds hz.1 hz.2)
  have hd1 : ∀ z ∈ Set.Ioo (x - η) (x + η), DifferentiableAt ℝ u z := fun z hz ↦
    (hcd z hz).differentiableAt (by norm_num)
  have hd2 : ∀ z ∈ Set.Ioo (x - η) (x + η), DifferentiableAt ℝ (deriv u) z := fun z hz ↦
    ((hcd z hz).derivWithin (show (1 + 1 : ℕ∞ω) ≤ 2 by norm_num)).differentiableAt (by norm_num)
  let g : ℝ → ℝ := fun t ↦ u (x + t) + u (x - t) - 2 * u x
  let g' : ℝ → ℝ := fun t ↦ deriv u (x + t) - deriv u (x - t)
  have hgc : ContinuousOn g (Set.Icc 0 |y|) :=
    ((hu.continuousOn.comp (f := fun t ↦ x + t) (continuous_const.add continuous_id).continuousOn
      fun t ht ↦ ⟨by linarith [ht.1, hy], by linarith [ht.2, hy]⟩).add
    (hu.continuousOn.comp (f := fun t ↦ x - t) (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ⟨by linarith [ht.2, hy], by linarith [ht.1, hy]⟩)).sub continuousOn_const
  have hgg' : ∀ t ∈ Set.Ioo 0 |y|, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ u (x + s)) (deriv u (x + t)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hd1 (x + t) ⟨by linarith [ht.1, hy], by linarith [ht.2, hy]⟩).hasDerivAt.comp t
          ((hasDerivAt_id t).const_add x)
    have h2 : HasDerivAt (fun s ↦ u (x - s)) (-deriv u (x - t)) t := by
      simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
        (hd1 (x - t) ⟨by linarith [ht.2, hy], by linarith [ht.1, hy]⟩).hasDerivAt.comp t
          ((hasDerivAt_const t x).sub (hasDerivAt_id t))
    simpa [g, g', sub_eq_add_neg] using (h1.add h2).sub_const (2 * u x)
  obtain ⟨t₁, ht₁, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hpos hgc hgg'
    (fun t ↦ t ^ 2) (fun t ↦ 2 * t) (continuous_pow 2).continuousOn
    fun t _ ↦ by simpa using hasDerivAt_pow 2 t
  have hsub : Set.Icc (x - t₁) (x + t₁) ⊆ Set.Ioo (x - η) (x + η) := fun z hz ↦
    ⟨by linarith [hz.1, ht₁.2, hy], by linarith [hz.2, ht₁.2, hy]⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv u) (deriv (deriv u))
    (by linarith [ht₁.1]) (fun z hz ↦ (hd2 z (hsub hz)).continuousAt.continuousWithinAt)
    fun z hz ↦ (hd2 z (hsub (Set.Ioo_subset_Icc_self hz))).hasDerivAt
  refine ⟨ξ, ⟨by linarith [hξ.1, ht₁.2], by linarith [hξ.2, ht₁.2]⟩, ?_⟩
  have hg0 : g 0 = 0 := by dsimp [g]; rw [add_zero, sub_zero]; ring
  have hgy : g |y| = u (x + y) + u (x - y) - 2 * u x := by
    rcases le_or_gt 0 y with hnn | hneg
    · simp [g, abs_of_nonneg hnn]
    · dsimp [g]; rw [abs_of_neg hneg, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  rw [eq_div_iff (by linarith [ht₁.1] : (x + t₁) - (x - t₁) ≠ 0)] at hslope
  have hslope' : g' t₁ = deriv (deriv u) ξ * (2 * t₁) := by dsimp [g']; linarith
  rw [hg0, hgy, sq_abs, hslope'] at hratio
  exact mul_right_cancel₀ (by linarith [ht₁.1] : 2 * t₁ ≠ 0) (by linarith)

/-! ### Symmetric nonnegative Lévy kernels and nontriviality -/

/-- A Borel measurable function $J \colon \mathbb{R} \to \mathbb{R}$ is a symmetric nonnegative
Lévy kernel if $J(y) \ge 0$, $J(-y) = J(y)$, $\int_{[-1, 1]} y^2 J(y)\,\mathrm{d}y < \infty$, and
$\int_{|y| \ge 1} J(y)\,\mathrm{d}y < \infty$. -/
def IsSymmetricLevyKernel (J : ℝ → ℝ) : Prop :=
  Measurable J ∧ (∀ y, 0 ≤ J y) ∧ (∀ y, J (-y) = J y) ∧
    IntegrableOn (fun y ↦ y ^ 2 * J y) (Set.Icc (-1) 1) volume ∧
    IntegrableOn J {y : ℝ | 1 ≤ |y|} volume

theorem isSymmetricLevyKernel_def (J : ℝ → ℝ) :
    IsSymmetricLevyKernel J = (Measurable J ∧ (∀ y, 0 ≤ J y) ∧ (∀ y, J (-y) = J y) ∧
      IntegrableOn (fun y ↦ y ^ 2 * J y) (Set.Icc (-1) 1) volume ∧
      IntegrableOn J {y : ℝ | 1 ≤ |y|} volume) := rfl

@[grind =] theorem isSymmetricLevyKernel_iff {J : ℝ → ℝ} :
    IsSymmetricLevyKernel J ↔ Measurable J ∧ (∀ y, 0 ≤ J y) ∧ (∀ y, J (-y) = J y) ∧
      IntegrableOn (fun y ↦ y ^ 2 * J y) (Set.Icc (-1) 1) volume ∧
      IntegrableOn J {y : ℝ | 1 ≤ |y|} volume := Iff.rfl

/-- Borel measurability of a symmetric nonnegative Lévy kernel. -/
theorem IsSymmetricLevyKernel.measurable {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) :
    Measurable J := hJ.1

/-- Strong a.e.-measurability of a symmetric nonnegative Lévy kernel with respect to Lebesgue
measure. -/
theorem IsSymmetricLevyKernel.aestronglyMeasurable {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) :
    AEStronglyMeasurable J volume := hJ.1.aestronglyMeasurable

/-- Pointwise nonnegativity $J(y) \ge 0$ of a symmetric nonnegative Lévy kernel. -/
theorem IsSymmetricLevyKernel.nonneg {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) (y : ℝ) :
    0 ≤ J y := hJ.2.1 y

/-- Pointwise evenness $J(-y) = J(y)$ of a symmetric nonnegative Lévy kernel. -/
theorem IsSymmetricLevyKernel.symm {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) (y : ℝ) :
    J (-y) = J y := hJ.2.2.1 y

/-- Local second-moment integrability $\int_{[-1, 1]} y^2 J(y)\,\mathrm{d}y < \infty$. -/
theorem IsSymmetricLevyKernel.integrableOn_sq_Icc {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) :
    IntegrableOn (fun y ↦ y ^ 2 * J y) (Set.Icc (-1) 1) volume := hJ.2.2.2.1

/-- Outer tail integrability $\int_{|y| \ge 1} J(y)\,\mathrm{d}y < \infty$. -/
theorem IsSymmetricLevyKernel.integrableOn_outer {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) :
    IntegrableOn J {y : ℝ | 1 ≤ |y|} volume := hJ.2.2.2.2

/-- The identically zero kernel is a symmetric nonnegative Lévy kernel. -/
theorem isSymmetricLevyKernel_zero : IsSymmetricLevyKernel 0 :=
  ⟨measurable_const, fun _ ↦ le_rfl, fun _ ↦ rfl, by simp [IntegrableOn], integrableOn_zero⟩

/-- Any globally integrable Borel measurable symmetric nonnegative kernel is a symmetric
nonnegative Lévy kernel. -/
theorem isSymmetricLevyKernel_of_integrable {J : ℝ → ℝ}
    (hm : Measurable J) (hnn : ∀ y, 0 ≤ J y) (hsym : ∀ y, J (-y) = J y)
    (hint : Integrable J volume) : IsSymmetricLevyKernel J := by
  refine ⟨hm, hnn, hsym, hint.integrableOn.mono'
    ((measurable_id.pow_const 2).mul hm).aestronglyMeasurable.restrict ?_, hint.integrableOn⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun y hy ↦
    (Real.norm_of_nonneg (mul_nonneg (sq_nonneg y) (hnn y))).le.trans
      (mul_le_of_le_one_left (hnn y) (by nlinarith [hy.1, hy.2]))

/-- Equivalence of the split Lévy integrability conditions with global integrability of
$y \mapsto \min(y^2, 1) J(y)$. -/
theorem isSymmetricLevyKernel_iff_integrable_min_sq {J : ℝ → ℝ} :
    IsSymmetricLevyKernel J ↔ Measurable J ∧ (∀ y, 0 ≤ J y) ∧ (∀ y, J (-y) = J y) ∧
      Integrable (fun y ↦ min (y ^ 2) 1 * J y) volume := by
  have hmeas_out := measurableSet_le_abs 1
  have heq_in : Set.EqOn (fun y ↦ min (y ^ 2) 1 * J y) (fun y ↦ y ^ 2 * J y) (Set.Icc (-1) 1) :=
    fun y hy ↦ by simp [min_eq_left (by nlinarith [hy.1, hy.2] : y ^ 2 ≤ 1)]
  have heq_out : Set.EqOn (fun y ↦ min (y ^ 2) 1 * J y) J {y : ℝ | 1 ≤ |y|} :=
    fun y (hy : 1 ≤ |y|) ↦ by
      have hy2 : 1 ≤ y ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hy 2
      simp [min_eq_right hy2]
  refine ⟨fun hJ ↦ ⟨hJ.measurable, hJ.nonneg, hJ.symm, ?_⟩, fun ⟨hm, hnn, hsym, hint⟩ ↦
    ⟨hm, hnn, hsym, hint.integrableOn.congr_fun heq_in measurableSet_Icc,
      hint.integrableOn.congr_fun heq_out hmeas_out⟩⟩
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Icc (-1) 1 ∪ {y : ℝ | 1 ≤ |y|} by
    ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, true_iff]
    exact (le_or_gt |y| 1).imp abs_le.mp le_of_lt]
  exact (hJ.integrableOn_sq_Icc.congr_fun heq_in.symm measurableSet_Icc).union
    (hJ.integrableOn_outer.congr_fun heq_out.symm hmeas_out)

/-- Global integrability of $y \mapsto \min(y^2, 1) J(y)$ for a symmetric nonnegative Lévy
kernel. -/
theorem IsSymmetricLevyKernel.integrable_min_sq {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) :
    Integrable (fun y ↦ min (y ^ 2) 1 * J y) volume :=
  (isSymmetricLevyKernel_iff_integrable_min_sq.mp hJ).2.2.2

/-- Outer tail integrability $\int_{|y| \ge r} J(y)\,\mathrm{d}y < \infty$ for any $r > 0$. -/
theorem IsSymmetricLevyKernel.integrableOn_outer_of_pos {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {r : ℝ} (hr : 0 < r) :
    IntegrableOn J {y : ℝ | r ≤ |y|} volume := by
  have hintA : IntegrableOn J (Set.Icc (-1) 1 ∩ {y : ℝ | r ≤ |y|}) volume := by
    refine ((hJ.integrableOn_sq_Icc.mono_set Set.inter_subset_left).const_mul ((r ^ 2)⁻¹)).mono'
      hJ.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' (measurableSet_Icc.inter (measurableSet_le_abs r))]
    refine Eventually.of_forall fun y hy ↦ ?_
    rw [Real.norm_of_nonneg (hJ.nonneg y), inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hr),
      mul_comm (J y)]
    have hr2 : r ^ 2 ≤ y ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hr.le hy.2 2
    exact mul_le_mul_of_nonneg_right hr2 (hJ.nonneg y)
  exact (hintA.union hJ.integrableOn_outer).mono_set fun y hy ↦
    (le_or_gt |y| 1).imp (fun h ↦ ⟨abs_le.mp h, hy⟩) le_of_lt

/-- Integrability of $J$ on $[r, \infty)$ for any $r > 0$. -/
theorem IsSymmetricLevyKernel.integrableOn_Ici_of_pos {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {r : ℝ} (hr : 0 < r) : IntegrableOn J (Set.Ici r) volume :=
  (hJ.integrableOn_outer_of_pos hr).mono_set fun _ hy ↦ le_trans hy (le_abs_self _)

/-- Integrability of $J$ on $(r, \infty)$ for any $r > 0$. -/
theorem IsSymmetricLevyKernel.integrableOn_Ioi_of_pos {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {r : ℝ} (hr : 0 < r) : IntegrableOn J (Set.Ioi r) volume :=
  (hJ.integrableOn_Ici_of_pos hr).mono_set Set.Ioi_subset_Ici_self

/-- Integrability of $J$ on $(-\infty, -r]$ for any $r > 0$. -/
theorem IsSymmetricLevyKernel.integrableOn_Iic_neg_of_pos {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {r : ℝ} (hr : 0 < r) : IntegrableOn J (Set.Iic (-r)) volume :=
  (hJ.integrableOn_outer_of_pos hr).mono_set fun y (hy : y ≤ -r) ↦ by
    change r ≤ |y|; rw [abs_of_nonpos (by linarith)]; linarith

/-- Local second-moment integrability $\int_{[-r, r]} y^2 J(y)\,\mathrm{d}y < \infty$ for
$r > 0$. -/
theorem IsSymmetricLevyKernel.integrableOn_sq_Icc_of_pos {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y ↦ y ^ 2 * J y) (Set.Icc (-r) r) volume := by
  have hintB : IntegrableOn (fun y ↦ y ^ 2 * J y) (Set.Icc (-r) r ∩ {y : ℝ | 1 ≤ |y|}) volume := by
    refine ((hJ.integrableOn_outer.mono_set Set.inter_subset_right).const_mul (r ^ 2)).mono'
      ((measurable_id.pow_const 2).mul hJ.measurable).aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' (measurableSet_Icc.inter (measurableSet_le_abs 1))]
    refine Eventually.of_forall fun y hy ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg y) (hJ.nonneg y))]
    have hy2 : y ^ 2 ≤ r ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy.1) 2
    exact mul_le_mul_of_nonneg_right hy2 (hJ.nonneg y)
  have hr_nn : 0 ≤ r := hr.le
  exact (hJ.integrableOn_sq_Icc.union hintB).mono_set fun y hy ↦
    (le_or_gt |y| 1).imp abs_le.mp fun h ↦
      ⟨⟨by linarith [hy.1, hr_nn], by linarith [hy.2, hr_nn]⟩, h.le⟩

/-- Local second-moment integrability $\int_{(-r, r)} y^2 J(y)\,\mathrm{d}y < \infty$ for
$r > 0$. -/
theorem IsSymmetricLevyKernel.integrableOn_sq_Ioo {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y ↦ y ^ 2 * J y) (Set.Ioo (-r) r) volume :=
  (hJ.integrableOn_sq_Icc_of_pos hr).mono_set Set.Ioo_subset_Icc_self

/-- A symmetric nonnegative Lévy kernel $J$ is nontrivial if
$\int_{\mathbb{R}} \min(y^2, 1) J(y)\,\mathrm{d}y > 0$. -/
def IsNontrivialSymmetricLevyKernel (J : ℝ → ℝ) : Prop :=
  IsSymmetricLevyKernel J ∧ 0 < ∫ y, min (y ^ 2) 1 * J y

theorem isNontrivialSymmetricLevyKernel_def (J : ℝ → ℝ) :
    IsNontrivialSymmetricLevyKernel J = (IsSymmetricLevyKernel J ∧ 0 < ∫ y, min (y ^ 2) 1 * J y) :=
  rfl

@[grind =] theorem isNontrivialSymmetricLevyKernel_iff {J : ℝ → ℝ} :
    IsNontrivialSymmetricLevyKernel J ↔ IsSymmetricLevyKernel J ∧ 0 < ∫ y, min (y ^ 2) 1 * J y :=
  Iff.rfl

/-- Underlying symmetric nonnegative Lévy kernel of a nontrivial kernel. -/
theorem IsNontrivialSymmetricLevyKernel.isSymmetricLevyKernel {J : ℝ → ℝ}
    (hJ : IsNontrivialSymmetricLevyKernel J) : IsSymmetricLevyKernel J := hJ.1

/-- Strict positivity $\int_{\mathbb{R}} \min(y^2, 1) J(y)\,\mathrm{d}y > 0$ of the Lévy moment
for a nontrivial kernel. -/
theorem IsNontrivialSymmetricLevyKernel.pos_integral {J : ℝ → ℝ}
    (hJ : IsNontrivialSymmetricLevyKernel J) : 0 < ∫ y, min (y ^ 2) 1 * J y := hJ.2

/-- A symmetric nonnegative Lévy kernel is nontrivial if and only if $\{y : J(y) > 0\}$ has
positive Lebesgue measure. -/
theorem isNontrivialSymmetricLevyKernel_iff_measure_pos {J : ℝ → ℝ} :
    IsNontrivialSymmetricLevyKernel J ↔ IsSymmetricLevyKernel J ∧ 0 < volume {y : ℝ | 0 < J y} := by
  refine ⟨fun ⟨hJ, hpos⟩ ↦ ⟨hJ, ?_⟩, fun ⟨hJ, hmeas⟩ ↦ ⟨hJ, ?_⟩⟩
  · rw [integral_pos_iff_support_of_nonneg
      (fun y ↦ mul_nonneg (le_min (sq_nonneg y) zero_le_one) (hJ.nonneg y))
      hJ.integrable_min_sq] at hpos
    exact hpos.trans_le (measure_mono fun y hy ↦
      lt_of_le_of_ne (hJ.nonneg y) (fun h0 ↦ hy (by simp [← h0])))
  · rw [integral_pos_iff_support_of_nonneg
      (fun y ↦ mul_nonneg (le_min (sq_nonneg y) zero_le_one) (hJ.nonneg y))
      hJ.integrable_min_sq]
    have hsub : {y : ℝ | 0 < J y} \ {0} ⊆ Function.support (fun y ↦ min (y ^ 2) 1 * J y) :=
      fun y ⟨hyJ, hy0⟩ ↦ (mul_pos (lt_min (sq_pos_of_ne_zero hy0) zero_lt_one) hyJ).ne'
    have hdiff : volume ({y : ℝ | 0 < J y} \ {0}) = volume {y : ℝ | 0 < J y} :=
      measure_sdiff_null (measure_singleton (0 : ℝ))
    exact (hdiff ▸ hmeas).trans_le (measure_mono hsub)

/-- For any nontrivial symmetric nonnegative Lévy kernel, $\{y : J(y) > 0\}$ has positive Lebesgue
measure. -/
theorem measure_pos_of_isNontrivialSymmetricLevyKernel {J : ℝ → ℝ}
    (hJ : IsNontrivialSymmetricLevyKernel J) : 0 < volume {y : ℝ | 0 < J y} :=
  (isNontrivialSymmetricLevyKernel_iff_measure_pos.mp hJ).2

/-- Any symmetric nonnegative Lévy kernel whose positivity set $\{y : J(y) > 0\}$ has positive
Lebesgue measure is nontrivial. -/
theorem isNontrivialSymmetricLevyKernel_of_measure_pos {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hpos : 0 < volume {y : ℝ | 0 < J y}) :
    IsNontrivialSymmetricLevyKernel J :=
  isNontrivialSymmetricLevyKernel_iff_measure_pos.mpr ⟨hJ, hpos⟩

/-- Every nontrivial symmetric nonnegative Lévy kernel has strictly positive finite mass on some
bounded open interval $(a, b) \subset (0, \infty)$ bounded away from the origin. -/
theorem exists_pos_integral_Ioo_of_isNontrivial {J : ℝ → ℝ}
    (hJ : IsNontrivialSymmetricLevyKernel J) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ IntegrableOn J (Set.Ioo a b) volume ∧
      0 < ∫ y in Set.Ioo a b, J y := by
  have hpos_all := measure_pos_of_isNontrivialSymmetricLevyKernel hJ
  let Ppos : Set ℝ := {y : ℝ | 0 < y ∧ 0 < J y}
  have hPpos_meas : MeasurableSet Ppos :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const hJ.1.measurable)
  have hPpos : 0 < volume Ppos := by
    by_contra! hzero
    have hzero' : volume Ppos = 0 := nonpos_iff_eq_zero.mp hzero
    have hneg_eq : Neg.neg ⁻¹' Ppos = {y : ℝ | y < 0 ∧ 0 < J y} := by
      ext y; simp [Ppos, hJ.1.symm y]
    have hPneg : volume {y : ℝ | y < 0 ∧ 0 < J y} = 0 := by
      rw [← hneg_eq, (Measure.measurePreserving_neg volume).measure_preimage
        hPpos_meas.nullMeasurableSet, hzero']
    have hcov : {y : ℝ | 0 < J y} ⊆ {y : ℝ | y < 0 ∧ 0 < J y} ∪ {(0 : ℝ)} ∪ Ppos := fun y hy ↦ by
      rcases lt_trichotomy y 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hlt, hy⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hgt, hy⟩
    exact not_le_of_gt hpos_all ((measure_mono hcov).trans <| (measure_union_le _ _).trans <|
      (add_le_add (measure_union_le _ _) le_rfl).trans <| by simp [hPneg, hzero'])
  have hunion : Ppos = ⋃ n : ℕ, (Set.Ioo ((n + 1 : ℝ)⁻¹) (n + 2 : ℝ) ∩ {y : ℝ | 0 < J y}) := by
    ext y; simp only [Ppos, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioo]
    refine ⟨fun ⟨hy, hyJ⟩ ↦ ?_, fun ⟨n, ⟨⟨h1, _⟩, hyJ⟩⟩ ↦
      ⟨lt_trans (inv_pos.mpr (by positivity)) h1, hyJ⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (y⁻¹) y)
    have hinv_lt : y⁻¹ < (n : ℝ) + 1 := (le_max_left _ _).trans_lt (hn.trans (by linarith))
    exact ⟨n, ⟨(inv_lt_comm₀ hy (by positivity)).mp hinv_lt,
      by linarith [lt_of_le_of_lt (le_max_right _ _) hn]⟩, hyJ⟩
  have hex : ∃ n : ℕ, 0 < volume (Set.Ioo ((n + 1 : ℝ)⁻¹) (n + 2 : ℝ) ∩ {y : ℝ | 0 < J y}) := by
    by_contra! hall
    exact hPpos.ne' (hunion ▸ measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n))
  obtain ⟨n, hn⟩ := hex
  have ha : 0 < ((n + 1 : ℝ)⁻¹) := inv_pos.mpr (by positivity)
  have hab : ((n + 1 : ℝ)⁻¹) < (n + 2 : ℝ) := by
    linarith [inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)] :
      (1 : ℝ) ≤ n + 1), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hint : IntegrableOn J (Set.Ioo ((n + 1 : ℝ)⁻¹) (n + 2)) volume :=
    (hJ.1.integrableOn_Ioi_of_pos ha).mono_set fun _ hy ↦ hy.1
  refine ⟨(n + 1 : ℝ)⁻¹, n + 2, ha, hab, hint, ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ hJ.1.nonneg y) hint,
    Measure.restrict_apply' measurableSet_Ioo]
  exact hn.trans_le (measure_mono fun y ⟨hy_mem, hyJ⟩ ↦ ⟨hyJ.ne', hy_mem⟩)

/-! ### Truncated, inner, outer, and principal-value dispersal operators -/

/-- Truncated nonlocal dispersal operator
$\mathcal{D}_{J, \delta}[u](x) = \int_{|y| \ge \delta} (u(x - y) - u(x)) J(y)\,\mathrm{d}y$. -/
def nonlocalTruncOp (J : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in {y : ℝ | δ ≤ |y|}, (u (x - y) - u x) * J y

theorem nonlocalTruncOp_def (J : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalTruncOp J δ u x = ∫ y in {y : ℝ | δ ≤ |y|}, (u (x - y) - u x) * J y := rfl

/-- Inner symmetric second-difference dispersal operator at scale $r$:
$\mathcal{D}_J^{< r}[u](x) =
\frac{1}{2} \int_{(-r, r)} (u(x + y) + u(x - y) - 2 u(x)) J(y)\,\mathrm{d}y$. -/
def nonlocalInnerOp (J : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * ∫ y in Set.Ioo (-r) r, (u (x + y) + u (x - y) - 2 * u x) * J y

theorem nonlocalInnerOp_def (J : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalInnerOp J r u x =
      (1 / 2) * ∫ y in Set.Ioo (-r) r, (u (x + y) + u (x - y) - 2 * u x) * J y := rfl

/-- Outer tail nonlocal dispersal operator at scale $r$:
$\mathcal{D}_J^{\ge r}[u](x) = \int_{|y| \ge r} (u(x - y) - u(x)) J(y)\,\mathrm{d}y$. -/
def nonlocalOuterOp (J : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in {y : ℝ | r ≤ |y|}, (u (x - y) - u x) * J y

theorem nonlocalOuterOp_def (J : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalOuterOp J r u x = ∫ y in {y : ℝ | r ≤ |y|}, (u (x - y) - u x) * J y := rfl

/-- Principal-value (symmetric second-difference) nonlocal dispersal operator
$\mathcal{D}_J[u](x) = \mathcal{D}_J^{< 1}[u](x) + \mathcal{D}_J^{\ge 1}[u](x)$. -/
def nonlocalPVOp (J : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  nonlocalInnerOp J 1 u x + nonlocalOuterOp J 1 u x

theorem nonlocalPVOp_def (J : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalPVOp J u x = nonlocalInnerOp J 1 u x + nonlocalOuterOp J 1 u x := rfl

/-- Identification of `nonlocalOuterOp` with `nonlocalTruncOp` at the same cutoff scale. -/
theorem nonlocalOuterOp_eq_nonlocalTruncOp (J : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalOuterOp J r u x = nonlocalTruncOp J r u x := rfl

/-- On $\mathbb{R}$ with Lebesgue measure, `nonlocalInnerOp` over $(-r, r)$ coincides with the
integral over $[-r, r]$. -/
theorem nonlocalInnerOp_eq_Icc (J : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalInnerOp J r u x =
      (1 / 2) * ∫ y in Set.Icc (-r) r, (u (x + y) + u (x - y) - 2 * u x) * J y := by
  rw [nonlocalInnerOp_def, MeasureTheory.integral_Icc_eq_integral_Ioo]

@[simp, grind =] theorem nonlocalTruncOp_zero_kernel (δ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalTruncOp 0 δ u x = 0 := by simp [nonlocalTruncOp_def]

@[simp, grind =] theorem nonlocalTruncOp_zero (J : ℝ → ℝ) (δ x : ℝ) :
    nonlocalTruncOp J δ 0 x = 0 := by simp [nonlocalTruncOp_def]

@[simp] theorem nonlocalTruncOp_const (J : ℝ → ℝ) (δ c x : ℝ) :
    nonlocalTruncOp J δ (fun _ ↦ c) x = 0 := by simp [nonlocalTruncOp_def]

@[simp, grind =] theorem nonlocalInnerOp_zero_kernel (r : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalInnerOp 0 r u x = 0 := by simp [nonlocalInnerOp_def]

@[simp, grind =] theorem nonlocalInnerOp_zero (J : ℝ → ℝ) (r x : ℝ) :
    nonlocalInnerOp J r 0 x = 0 := by simp [nonlocalInnerOp_def]

@[simp] theorem nonlocalInnerOp_const (J : ℝ → ℝ) (r c x : ℝ) :
    nonlocalInnerOp J r (fun _ ↦ c) x = 0 := by
  rw [nonlocalInnerOp_def]
  have h0 : (fun y : ℝ ↦ (c + c - 2 * c) * J y) = fun _ ↦ 0 := by ext y; ring
  simp [h0]

@[simp, grind =] theorem nonlocalOuterOp_zero_kernel (r : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalOuterOp 0 r u x = 0 := by simp [nonlocalOuterOp_def]

@[simp, grind =] theorem nonlocalOuterOp_zero (J : ℝ → ℝ) (r x : ℝ) :
    nonlocalOuterOp J r 0 x = 0 := by simp [nonlocalOuterOp_def]

@[simp] theorem nonlocalOuterOp_const (J : ℝ → ℝ) (r c x : ℝ) :
    nonlocalOuterOp J r (fun _ ↦ c) x = 0 := by simp [nonlocalOuterOp_def]

@[simp, grind =] theorem nonlocalPVOp_zero_kernel (u : ℝ → ℝ) (x : ℝ) :
    nonlocalPVOp 0 u x = 0 := by simp [nonlocalPVOp_def]

@[simp, grind =] theorem nonlocalPVOp_zero (J : ℝ → ℝ) (x : ℝ) :
    nonlocalPVOp J 0 x = 0 := by simp [nonlocalPVOp_def]

@[simp] theorem nonlocalPVOp_const (J : ℝ → ℝ) (c x : ℝ) :
    nonlocalPVOp J (fun _ ↦ c) x = 0 := by simp [nonlocalPVOp_def]

/-- For an even kernel $J(-y) = J(y)$, replacing $u(x - y)$ by $u(x + y)$ leaves
`nonlocalOuterOp J r u x` unchanged. -/
theorem nonlocalOuterOp_eq_add_symm {J : ℝ → ℝ} (hJ : ∀ y, J (-y) = J y)
    (r : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    (∫ y in {y : ℝ | r ≤ |y|}, (u (x + y) - u x) * J y) = nonlocalOuterOp J r u x := by
  rw [nonlocalOuterOp_def, ← setIntegral_comp_neg {y : ℝ | r ≤ |y|}]
  have hpre : Neg.neg ⁻¹' {y : ℝ | r ≤ |y|} = {y : ℝ | r ≤ |y|} := by ext y; simp [abs_neg]
  rw [hpre]
  exact setIntegral_congr_fun (measurableSet_le_abs r) fun y _ ↦ by rw [← sub_eq_add_neg, hJ y]

/-- Decomposition of `nonlocalOuterOp J r u x` for $r > 0$ into left $(-\infty, -r]$ and right
$[r, \infty)$ tail integrals. -/
theorem nonlocalOuterOp_eq_Iic_add_Ici {J : ℝ → ℝ} {r : ℝ} {u : ℝ → ℝ} {x : ℝ} (hr : 0 < r)
    (hint : IntegrableOn (fun y ↦ (u (x - y) - u x) * J y) {y : ℝ | r ≤ |y|} volume) :
    nonlocalOuterOp J r u x =
      (∫ y in Set.Iic (-r), (u (x - y) - u x) * J y) +
        ∫ y in Set.Ici r, (u (x - y) - u x) * J y := by
  have heq := setOf_le_abs_eq_Iic_union_Ici r
  rw [nonlocalOuterOp_def, heq]
  exact setIntegral_union (Set.disjoint_iff.mpr fun y ⟨(h1 : y ≤ -r), (h2 : r ≤ y)⟩ ↦ by linarith)
    measurableSet_Ici (hint.mono_set (heq ▸ Set.subset_union_left))
    (hint.mono_set (heq ▸ Set.subset_union_right))

/-- Decomposition of `nonlocalOuterOp J r u x` for $r > 0$ into open left $(-\infty, -r)$ and
right $(r, \infty)$ tail integrals. -/
theorem nonlocalOuterOp_eq_Iio_add_Ioi {J : ℝ → ℝ} {r : ℝ} {u : ℝ → ℝ} {x : ℝ} (hr : 0 < r)
    (hint : IntegrableOn (fun y ↦ (u (x - y) - u x) * J y) {y : ℝ | r ≤ |y|} volume) :
    nonlocalOuterOp J r u x =
      (∫ y in Set.Iio (-r), (u (x - y) - u x) * J y) +
        ∫ y in Set.Ioi r, (u (x - y) - u x) * J y := by
  rw [nonlocalOuterOp_eq_Iic_add_Ici hr hint, MeasureTheory.integral_Iic_eq_integral_Iio,
    MeasureTheory.integral_Ici_eq_integral_Ioi]

/-- Scalar homogeneity of `nonlocalTruncOp`. -/
theorem nonlocalTruncOp_smul (J : ℝ → ℝ) (δ c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalTruncOp J δ (c • u) x = c * nonlocalTruncOp J δ u x := by
  simp only [nonlocalTruncOp_def, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1; ext y; ring

/-- Scalar homogeneity of `nonlocalInnerOp`. -/
theorem nonlocalInnerOp_smul (J : ℝ → ℝ) (r c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalInnerOp J r (c • u) x = c * nonlocalInnerOp J r u x := by
  simp only [nonlocalInnerOp_def, Pi.smul_apply, smul_eq_mul]
  have heq : (fun y ↦ (c * u (x + y) + c * u (x - y) - 2 * (c * u x)) * J y) =
      fun y ↦ c * ((u (x + y) + u (x - y) - 2 * u x) * J y) := by ext y; ring
  rw [heq, integral_const_mul]; ring

/-- Scalar homogeneity of `nonlocalOuterOp`. -/
theorem nonlocalOuterOp_smul (J : ℝ → ℝ) (r c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalOuterOp J r (c • u) x = c * nonlocalOuterOp J r u x :=
  nonlocalTruncOp_smul J r c u x

/-- Scalar homogeneity of `nonlocalPVOp`. -/
theorem nonlocalPVOp_smul (J : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlocalPVOp J (c • u) x = c * nonlocalPVOp J u x := by
  rw [nonlocalPVOp_def, nonlocalInnerOp_smul, nonlocalOuterOp_smul, ← mul_add, nonlocalPVOp_def]

/-- Additivity of `nonlocalTruncOp` under integrability of both truncated difference integrands. -/
theorem nonlocalTruncOp_add {J : ℝ → ℝ} {δ : ℝ} {u v : ℝ → ℝ} {x : ℝ}
    (hu : IntegrableOn (fun y ↦ (u (x - y) - u x) * J y) {y : ℝ | δ ≤ |y|} volume)
    (hv : IntegrableOn (fun y ↦ (v (x - y) - v x) * J y) {y : ℝ | δ ≤ |y|} volume) :
    nonlocalTruncOp J δ (u + v) x = nonlocalTruncOp J δ u x + nonlocalTruncOp J δ v x := by
  simp only [nonlocalTruncOp_def, Pi.add_apply]
  have heq : (fun y ↦ (u (x - y) + v (x - y) - (u x + v x)) * J y) =
      fun y ↦ (u (x - y) - u x) * J y + (v (x - y) - v x) * J y := by ext y; ring
  rw [heq]; exact integral_add hu hv

/-- Additivity of `nonlocalInnerOp` under integrability of both second-difference integrands. -/
theorem nonlocalInnerOp_add {J : ℝ → ℝ} {r : ℝ} {u v : ℝ → ℝ} {x : ℝ}
    (hu : IntegrableOn (fun y ↦ (u (x + y) + u (x - y) - 2 * u x) * J y) (Set.Ioo (-r) r) volume)
    (hv : IntegrableOn (fun y ↦ (v (x + y) + v (x - y) - 2 * v x) * J y) (Set.Ioo (-r) r) volume) :
    nonlocalInnerOp J r (u + v) x = nonlocalInnerOp J r u x + nonlocalInnerOp J r v x := by
  simp only [nonlocalInnerOp_def, Pi.add_apply]
  have heq : (fun y ↦ (u (x + y) + v (x + y) + (u (x - y) + v (x - y)) - 2 * (u x + v x)) * J y) =
      fun y ↦ (u (x + y) + u (x - y) - 2 * u x) * J y +
        (v (x + y) + v (x - y) - 2 * v x) * J y := by ext y; ring
  rw [heq, integral_add hu hv, mul_add]

/-- Additivity of `nonlocalOuterOp` under integrability of both outer tail integrands. -/
theorem nonlocalOuterOp_add {J : ℝ → ℝ} {r : ℝ} {u v : ℝ → ℝ} {x : ℝ}
    (hu : IntegrableOn (fun y ↦ (u (x - y) - u x) * J y) {y : ℝ | r ≤ |y|} volume)
    (hv : IntegrableOn (fun y ↦ (v (x - y) - v x) * J y) {y : ℝ | r ≤ |y|} volume) :
    nonlocalOuterOp J r (u + v) x = nonlocalOuterOp J r u x + nonlocalOuterOp J r v x :=
  nonlocalTruncOp_add hu hv

/-- Additivity of `nonlocalPVOp` under integrability of the inner and outer integrands. -/
theorem nonlocalPVOp_add {J : ℝ → ℝ} {u v : ℝ → ℝ} {x : ℝ}
    (hu_in : IntegrableOn (fun y ↦ (u (x + y) + u (x - y) - 2 * u x) * J y) (Set.Ioo (-1) 1) volume)
    (hv_in : IntegrableOn (fun y ↦ (v (x + y) + v (x - y) - 2 * v x) * J y) (Set.Ioo (-1) 1) volume)
    (hu_out : IntegrableOn (fun y ↦ (u (x - y) - u x) * J y) {y : ℝ | 1 ≤ |y|} volume)
    (hv_out : IntegrableOn (fun y ↦ (v (x - y) - v x) * J y) {y : ℝ | 1 ≤ |y|} volume) :
    nonlocalPVOp J (u + v) x = nonlocalPVOp J u x + nonlocalPVOp J v x := by
  rw [nonlocalPVOp_def, nonlocalInnerOp_add hu_in hv_in, nonlocalOuterOp_add hu_out hv_out,
    nonlocalPVOp_def, nonlocalPVOp_def]; ring

/-- Translation equivariance of `nonlocalTruncOp`:
$\mathcal{D}_{J, \delta}[u(\cdot + h)](x) = \mathcal{D}_{J, \delta}[u](x + h)$. -/
theorem nonlocalTruncOp_translate (J : ℝ → ℝ) (δ : ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    nonlocalTruncOp J δ (fun z ↦ u (z + h)) x = nonlocalTruncOp J δ u (x + h) := by
  simp only [nonlocalTruncOp_def]; congr 1; ext y; rw [sub_add_eq_add_sub]

/-- Translation equivariance of `nonlocalInnerOp`:
$\mathcal{D}_J^{< r}[u(\cdot + h)](x) = \mathcal{D}_J^{< r}[u](x + h)$. -/
theorem nonlocalInnerOp_translate (J : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    nonlocalInnerOp J r (fun z ↦ u (z + h)) x = nonlocalInnerOp J r u (x + h) := by
  simp only [nonlocalInnerOp_def]
  have heq : (fun y ↦ (u (x + y + h) + u (x - y + h) - 2 * u (x + h)) * J y) =
      fun y ↦ (u (x + h + y) + u (x + h - y) - 2 * u (x + h)) * J y := by
    ext y; rw [sub_add_eq_add_sub, add_right_comm x y h]
  rw [heq]

/-- Translation equivariance of `nonlocalOuterOp`:
$\mathcal{D}_J^{\ge r}[u(\cdot + h)](x) = \mathcal{D}_J^{\ge r}[u](x + h)$. -/
theorem nonlocalOuterOp_translate (J : ℝ → ℝ) (r : ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    nonlocalOuterOp J r (fun z ↦ u (z + h)) x = nonlocalOuterOp J r u (x + h) :=
  nonlocalTruncOp_translate J r u h x

/-- Translation equivariance of `nonlocalPVOp`:
$\mathcal{D}_J[u(\cdot + h)](x) = \mathcal{D}_J[u](x + h)$. -/
theorem nonlocalPVOp_translate (J : ℝ → ℝ) (u : ℝ → ℝ) (h x : ℝ) :
    nonlocalPVOp J (fun z ↦ u (z + h)) x = nonlocalPVOp J u (x + h) := by
  rw [nonlocalPVOp_def, nonlocalInnerOp_translate, nonlocalOuterOp_translate, nonlocalPVOp_def]

/-! ### Principal-value convergence, scale invariance, $L^1$ form, and maximum principle -/

/-- Outer tail integrability of $(u(x - y) - u(x)) J(y)$ on $\{|y| \ge r\}$ for any $r > 0$ and
bounded a.e.-measurable $u$. -/
theorem IsSymmetricLevyKernel.integrableOn_outer_diff {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {u : ℝ → ℝ} (x : ℝ) {r : ℝ} (hr : 0 < r)
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M) :
    IntegrableOn (fun y ↦ (u (x - y) - u x) * J y) {y : ℝ | r ≤ |y|} volume := by
  obtain ⟨M, hM⟩ := hu_bdd
  refine ((hJ.integrableOn_outer_of_pos hr).const_mul (2 * M)).mono'
    (((aestronglyMeasurable_comp_sub_left hu_meas x).sub aestronglyMeasurable_const).mul
      hJ.aestronglyMeasurable).restrict ?_
  rw [ae_restrict_iff' (measurableSet_le_abs r)]
  refine Eventually.of_forall fun y _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
  exact mul_le_mul_of_nonneg_right
    ((abs_sub _ _).trans (by linarith [hM (x - y), hM x])) (hJ.nonneg y)

/-- Local integrability of $(u(x + y) + u(x - y) - 2 u(x)) J(y)$ on $(-r, r)$ whenever
$u \in C^2([x - r, x + r])$ ($r > 0$). -/
theorem IsSymmetricLevyKernel.integrableOn_inner_of_contDiffOn_Icc {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {u : ℝ → ℝ} {x r : ℝ} (hr : 0 < r)
    (hu : ContDiffOn ℝ 2 u (Set.Icc (x - r) (x + r))) :
    IntegrableOn (fun y ↦ (u (x + y) + u (x - y) - 2 * u x) * J y) (Set.Ioo (-r) r) volume := by
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδ_lt : δ < r := half_lt_self hr
  have hd2_cont : ContinuousOn (deriv (deriv u)) (Set.Icc (x - δ) (x + δ)) :=
    (((hu.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn_deriv_of_isOpen isOpen_Ioo
      le_rfl).mono fun z hz ↦ ⟨by linarith [hz.1, hδ_lt], by linarith [hz.2, hδ_lt]⟩
  obtain ⟨K₂, hK₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_cont
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  let C : ℝ := max (max K₂ 0) (4 * max K₀ 0 / δ ^ 2)
  have hcont_in : ContinuousOn (fun y ↦ u (x + y) + u (x - y) - 2 * u x) (Set.Ioo (-r) r) :=
    ((hu.continuousOn.comp (f := fun y ↦ x + y) (continuous_const.add continuous_id).continuousOn
      fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩).add
    (hu.continuousOn.comp (f := fun y ↦ x - y) (continuous_const.sub continuous_id).continuousOn
      fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩)).sub continuousOn_const
  refine ((hJ.integrableOn_sq_Ioo hr).const_mul C).mono'
    ((hcont_in.aestronglyMeasurable measurableSet_Ioo).mul hJ.aestronglyMeasurable.restrict) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun y hy ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hJ.nonneg y)
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [add_zero, sub_zero, show u x + u x - 2 * u x = 0 by ring]; simp
  rcases le_or_gt |y| δ with hle | hgt
  · obtain ⟨ξ, hξ, heq⟩ := secondDiff_eq_deriv_deriv_mul_sq hu hy0 (hle.trans hδ_lt.le)
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg y)]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_eq_abs _ ▸ hK₂ ξ ⟨by linarith [hξ.1, hle], by linarith [hξ.2, hle]⟩).trans
        ((le_max_left _ _).trans (le_max_left _ _))) (sq_nonneg y)
  · have h1 : |u (x + y)| ≤ max K₀ 0 :=
      (Real.norm_eq_abs _ ▸ hK₀ _ ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans (le_max_left _ _)
    have h2 : |u (x - y)| ≤ max K₀ 0 :=
      (Real.norm_eq_abs _ ▸ hK₀ _ ⟨by linarith [hy.2], by linarith [hy.1]⟩).trans (le_max_left _ _)
    have h3 : |u x| ≤ max K₀ 0 :=
      (Real.norm_eq_abs _ ▸ hK₀ _ ⟨by linarith, by linarith⟩).trans (le_max_left _ _)
    have hbnd : |u (x + y) + u (x - y) - 2 * u x| ≤ 4 * max K₀ 0 := by
      have htri := (abs_sub (u (x + y) + u (x - y)) (2 * u x)).trans
        (add_le_add (abs_add_le _ _) (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]))
      linarith
    have hy2 : δ ^ 2 ≤ y ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hδ.le hgt.le 2
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    calc |u (x + y) + u (x - y) - 2 * u x|
      _ ≤ (4 * max K₀ 0 / δ ^ 2) * δ ^ 2 := by rw [div_mul_cancel₀ _ hδ2.ne']; exact hbnd
      _ ≤ (4 * max K₀ 0 / δ ^ 2) * y ^ 2 :=
          mul_le_mul_of_nonneg_left hy2 (div_nonneg (by positivity) hδ2.le)
      _ ≤ C * y ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg y)

/-- Integrability of the inner second-difference integrand on $(-r, r)$ at any scale $r > 0$ when
$u$ is bounded a.e.-measurable and $C^2$ on $[x - \eta, x + \eta]$ ($\eta > 0$). -/
theorem IsSymmetricLevyKernel.integrableOn_inner {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {u : ℝ → ℝ} {x r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M)
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc (x - η) (x + η))) :
    IntegrableOn (fun y ↦ (u (x + y) + u (x - y) - 2 * u x) * J y) (Set.Ioo (-r) r) volume := by
  let ρ := min r η
  have hρ : 0 < ρ := lt_min hr hη
  have hinner_ρ := hJ.integrableOn_inner_of_contDiffOn_Icc hρ
    (hu_c2.mono fun z hz ↦ ⟨by linarith [hz.1, min_le_right r η],
      by linarith [hz.2, min_le_right r η]⟩)
  obtain ⟨M, hM⟩ := hu_bdd
  have houter_A : IntegrableOn (fun y ↦ (u (x + y) + u (x - y) - 2 * u x) * J y)
      (Set.Ioo (-r) r ∩ {y : ℝ | ρ ≤ |y|}) volume := by
    refine (((hJ.integrableOn_outer_of_pos hρ).mono_set Set.inter_subset_right).const_mul
      (4 * M)).mono'
      ((((aestronglyMeasurable_comp_add_left hu_meas x).add
        (aestronglyMeasurable_comp_sub_left hu_meas x)).sub aestronglyMeasurable_const).mul
        hJ.aestronglyMeasurable).restrict ?_
    rw [ae_restrict_iff' (measurableSet_Ioo.inter (measurableSet_le_abs ρ))]
    refine Eventually.of_forall fun y _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
    have htri := (abs_sub (u (x + y) + u (x - y)) (2 * u x)).trans
      (add_le_add (abs_add_le _ _) (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]))
    exact mul_le_mul_of_nonneg_right (by linarith [hM (x + y), hM (x - y), hM x]) (hJ.nonneg y)
  exact (hinner_ρ.union houter_A).mono_set fun y hy ↦
    (lt_or_ge |y| ρ).imp abs_lt.mp fun h ↦ ⟨hy, h⟩

private lemma tendsto_nonlocalTruncOp_scale_aux {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {u : ℝ → ℝ} {x r : ℝ} (hr : 0 < r)
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M)
    (hu_in : IntegrableOn (fun y ↦ (u (x + y) + u (x - y) - 2 * u x) * J y)
      (Set.Ioo (-r) r) volume) :
    Tendsto (fun δ ↦ nonlocalTruncOp J δ u x) (𝓝[>] 0)
      (𝓝 (nonlocalInnerOp J r u x + nonlocalOuterOp J r u x)) := by
  let F : ℝ → ℝ := fun y ↦ (u (x + y) + u (x - y) - 2 * u x) * J y
  let A : ℝ → Set ℝ := fun δ ↦ Set.Ioo (-r) r ∩ {y : ℝ | δ ≤ |y|}
  have hmeasA : ∀ δ, MeasurableSet (A δ) := fun δ ↦ measurableSet_Ioo.inter (measurableSet_le_abs δ)
  have hpreA : ∀ δ, Neg.neg ⁻¹' A δ = A δ := fun δ ↦ by
    ext y
    simp only [A, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, abs_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have heq_ev : (fun δ ↦ nonlocalTruncOp J δ u x) =ᶠ[𝓝[>] 0]
      fun δ ↦ (1 / 2) * (∫ y in Set.Ioo (-r) r, (A δ).indicator F y) +
        nonlocalOuterOp J r u x := by
    filter_upwards [Ioo_mem_nhdsGT hr] with δ (hδ : δ ∈ Set.Ioo 0 r)
    have hunion : {y : ℝ | δ ≤ |y|} = A δ ∪ {y : ℝ | r ≤ |y|} := by
      ext y; simp only [A, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun h ↦ (lt_or_ge |y| r).imp (fun hlt ↦ ⟨abs_lt.mp hlt, h⟩) id,
        fun h ↦ h.elim And.right (le_trans hδ.2.le)⟩
    have hdisj : Disjoint (A δ) {y : ℝ | r ≤ |y|} :=
      Set.disjoint_iff.mpr fun y ⟨⟨hy1, _⟩, hy2⟩ ↦ (abs_lt.mpr hy1).not_ge hy2
    have hint_Am : IntegrableOn (fun y ↦ (u (x - y) - u x) * J y) (A δ) volume :=
      (hJ.integrableOn_outer_diff x hδ.1 hu_meas hu_bdd).mono_set Set.inter_subset_right
    have hint_Ap : IntegrableOn (fun y ↦ (u (x + y) - u x) * J y) (A δ) volume := by
      have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_Am
      rw [hpreA δ] at hcomp
      exact hcomp.congr_fun (fun y _ ↦ by dsimp; rw [sub_neg_eq_add, hJ.symm y]) (hmeasA δ)
    have hsym_A : (∫ y in A δ, (u (x + y) - u x) * J y) = ∫ y in A δ, (u (x - y) - u x) * J y := by
      rw [← setIntegral_comp_neg (A δ), hpreA δ]
      exact setIntegral_congr_fun (hmeasA δ) fun y _ ↦ by rw [← sub_eq_add_neg, hJ.symm y]
    have hsplit : nonlocalTruncOp J δ u x =
        (∫ y in A δ, (u (x - y) - u x) * J y) + nonlocalOuterOp J r u x := by
      rw [nonlocalTruncOp_def, nonlocalOuterOp_def, hunion]
      exact setIntegral_union hdisj (measurableSet_le_abs r)
        hint_Am (hJ.integrableOn_outer_diff x hr hu_meas hu_bdd)
    have havg : (∫ y in A δ, (u (x - y) - u x) * J y) = (1 / 2) * ∫ y in A δ, F y := by
      have hadd := integral_add hint_Ap hint_Am
      have hF_eq : (fun y ↦ (u (x + y) - u x) * J y + (u (x - y) - u x) * J y) = F := by
        ext y; dsimp [F]; ring
      rw [hF_eq, hsym_A] at hadd; linarith
    rw [hsplit, havg, setIntegral_indicator (hmeasA δ),
      Set.inter_eq_right.mpr Set.inter_subset_left]
  refine Tendsto.congr' heq_ev.symm ?_
  rw [nonlocalInnerOp_def]
  refine (tendsto_const_nhds.mul ?_).add tendsto_const_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖F y‖) ?_ ?_ hu_in.norm ?_
  · exact Eventually.of_forall fun δ ↦ hu_in.aestronglyMeasurable.indicator (hmeasA δ)
  · exact Eventually.of_forall fun δ ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self F y
  · have hzero : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hzero] with y hy0 hy_mem
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hy0)] with δ (hδ : δ ∈ Set.Ioo 0 |y|)
    exact (Set.indicator_of_mem (show y ∈ A δ from ⟨hy_mem, hδ.2.le⟩) F).symm

/-- Principal-value convergence: if $u$ is bounded a.e.-measurable and $C^2$ on a neighborhood
$[x - \eta, x + \eta]$ ($\eta > 0$), then $\lim_{\delta \to 0^+} \mathcal{D}_{J, \delta}[u](x) =
\mathcal{D}_J[u](x)$. -/
theorem IsSymmetricLevyKernel.tendsto_nonlocalTruncOp_nhdsGT_zero {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {u : ℝ → ℝ} {x η : ℝ} (hη : 0 < η)
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M)
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc (x - η) (x + η))) :
    Tendsto (fun δ ↦ nonlocalTruncOp J δ u x) (𝓝[>] 0) (𝓝 (nonlocalPVOp J u x)) :=
  nonlocalPVOp_def J u x ▸ tendsto_nonlocalTruncOp_scale_aux hJ zero_lt_one hu_meas hu_bdd
    (hJ.integrableOn_inner zero_lt_one hη hu_meas hu_bdd hu_c2)

/-- Scale invariance: for every $r > 0$, if $u$ is bounded a.e.-measurable and $C^2$ on
$[x - \eta, x + \eta]$ ($\eta > 0$), then $\mathcal{D}_J[u](x) = \mathcal{D}_J^{< r}[u](x) +
\mathcal{D}_J^{\ge r}[u](x)$. -/
theorem IsSymmetricLevyKernel.nonlocalPVOp_eq_add_scale {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {u : ℝ → ℝ} {x r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M)
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc (x - η) (x + η))) :
    nonlocalPVOp J u x = nonlocalInnerOp J r u x + nonlocalOuterOp J r u x :=
  tendsto_nhds_unique (hJ.tendsto_nonlocalTruncOp_nhdsGT_zero hη hu_meas hu_bdd hu_c2)
    (tendsto_nonlocalTruncOp_scale_aux hJ hr hu_meas hu_bdd
      (hJ.integrableOn_inner hr hη hu_meas hu_bdd hu_c2))

/-- $L^1$ integral representation: when $J \in L^1(\mathbb{R})$ and $u$ is bounded a.e.-measurable,
$\mathcal{D}_J[u](x) = \int_{\mathbb{R}} (u(x - y) - u(x)) J(y)\,\mathrm{d}y$. -/
theorem IsSymmetricLevyKernel.nonlocalPVOp_eq_integral_of_integrable {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hJ_int : Integrable J volume) {u : ℝ → ℝ} {x : ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M) :
    nonlocalPVOp J u x = ∫ y, (u (x - y) - u x) * J y := by
  obtain ⟨M, hM⟩ := hu_bdd
  have hint_minus : Integrable (fun y ↦ (u (x - y) - u x) * J y) volume := by
    refine (hJ_int.const_mul (2 * M)).mono'
      (((aestronglyMeasurable_comp_sub_left hu_meas x).sub aestronglyMeasurable_const).mul
        hJ.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [hM (x - y), hM x])) (hJ.nonneg y)
  have hint_plus : Integrable (fun y ↦ (u (x + y) - u x) * J y) volume := by
    refine (hJ_int.const_mul (2 * M)).mono'
      (((aestronglyMeasurable_comp_add_left hu_meas x).sub aestronglyMeasurable_const).mul
        hJ.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (by linarith [hM (x + y), hM x])) (hJ.nonneg y)
  have hsym : (∫ y in Set.Ioo (-1) 1, (u (x + y) - u x) * J y) =
      ∫ y in Set.Ioo (-1) 1, (u (x - y) - u x) * J y := by
    rw [← setIntegral_comp_neg (Set.Ioo (-1) 1)]
    have hpre : Neg.neg ⁻¹' Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1) 1 := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre]
    exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by rw [← sub_eq_add_neg, hJ.symm y]
  have hin : nonlocalInnerOp J 1 u x = ∫ y in Set.Ioo (-1) 1, (u (x - y) - u x) * J y := by
    rw [nonlocalInnerOp_def]
    have heq : (fun y ↦ (u (x + y) + u (x - y) - 2 * u x) * J y) =
        fun y ↦ (u (x + y) - u x) * J y + (u (x - y) - u x) * J y := by ext y; ring
    rw [heq, integral_add hint_plus.integrableOn hint_minus.integrableOn, hsym]; ring
  rw [nonlocalPVOp_def, hin, nonlocalOuterOp_def]
  have huniv : (Set.univ : Set ℝ) = Set.Ioo (-1) 1 ∪ {y : ℝ | 1 ≤ |y|} := by
    ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Ioo, Set.mem_ofPred_eq, true_iff]
    exact (lt_or_ge |y| 1).imp abs_lt.mp id
  have hdisj : Disjoint (Set.Ioo (-1 : ℝ) 1) {y : ℝ | 1 ≤ |y|} :=
    Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ (abs_lt.mpr h1).not_ge h2
  rw [← setIntegral_union hdisj (measurableSet_le_abs 1)
    hint_minus.integrableOn hint_minus.integrableOn, ← huniv, setIntegral_univ]

/-- Convolution-minus-mass representation when $J \in L^1(\mathbb{R})$:
$\mathcal{D}_J[u](x) = \int_{\mathbb{R}} J(y) u(x - y)\,\mathrm{d}y -
(\int_{\mathbb{R}} J(y)\,\mathrm{d}y) u(x)$. -/
theorem IsSymmetricLevyKernel.nonlocalPVOp_eq_conv_sub_of_integrable {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hJ_int : Integrable J volume) {u : ℝ → ℝ} {x : ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : ∃ M, ∀ y, |u y| ≤ M) :
    nonlocalPVOp J u x = (∫ y, J y * u (x - y)) - (∫ y, J y) * u x := by
  rw [hJ.nonlocalPVOp_eq_integral_of_integrable hJ_int hu_meas hu_bdd]
  obtain ⟨M, hM⟩ := hu_bdd
  have hint_conv : Integrable (fun y ↦ J y * u (x - y)) volume := by
    refine (hJ_int.const_mul (max M 0)).mono'
      (hJ.aestronglyMeasurable.mul (aestronglyMeasurable_comp_sub_left hu_meas x))
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM (x - y)).trans (le_max_left _ _)) (hJ.nonneg y)
  have heq : (fun y ↦ (u (x - y) - u x) * J y) =
      fun y ↦ J y * u (x - y) - J y * u x := by ext y; ring
  rw [heq, integral_sub hint_conv (hJ_int.mul_const (u x)), integral_mul_const]

/-- Pointwise maximum principle for `nonlocalInnerOp`: at a global maximum $u \le u(x)$ with
$J \ge 0$, $\mathcal{D}_J^{< r}[u](x) \le 0$. -/
theorem nonlocalInnerOp_nonpos_of_le {J : ℝ → ℝ} (hJ : ∀ y, 0 ≤ J y)
    {u : ℝ → ℝ} {r x : ℝ} (hmax : ∀ y, u y ≤ u x) : nonlocalInnerOp J r u x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (by norm_num) (integral_nonpos fun y ↦
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hmax (x + y), hmax (x - y)]) (hJ y))

/-- Pointwise minimum principle for `nonlocalInnerOp`: at a global minimum $u(x) \le u$ with
$J \ge 0$, $\mathcal{D}_J^{< r}[u](x) \ge 0$. -/
theorem nonlocalInnerOp_nonneg_of_ge {J : ℝ → ℝ} (hJ : ∀ y, 0 ≤ J y)
    {u : ℝ → ℝ} {r x : ℝ} (hmin : ∀ y, u x ≤ u y) : 0 ≤ nonlocalInnerOp J r u x :=
  mul_nonneg (by norm_num) (integral_nonneg fun y ↦
    mul_nonneg (by linarith [hmin (x + y), hmin (x - y)]) (hJ y))

/-- Pointwise maximum principle for `nonlocalOuterOp`: at a global maximum $u \le u(x)$ with
$J \ge 0$, $\mathcal{D}_J^{\ge r}[u](x) \le 0$. -/
theorem nonlocalOuterOp_nonpos_of_le {J : ℝ → ℝ} (hJ : ∀ y, 0 ≤ J y)
    {u : ℝ → ℝ} {r x : ℝ} (hmax : ∀ y, u y ≤ u x) : nonlocalOuterOp J r u x ≤ 0 :=
  integral_nonpos fun y ↦
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax (x - y))) (hJ y)

/-- Pointwise minimum principle for `nonlocalOuterOp`: at a global minimum $u(x) \le u$ with
$J \ge 0$, $\mathcal{D}_J^{\ge r}[u](x) \ge 0$. -/
theorem nonlocalOuterOp_nonneg_of_ge {J : ℝ → ℝ} (hJ : ∀ y, 0 ≤ J y)
    {u : ℝ → ℝ} {r x : ℝ} (hmin : ∀ y, u x ≤ u y) : 0 ≤ nonlocalOuterOp J r u x :=
  integral_nonneg fun y ↦ mul_nonneg (sub_nonneg.mpr (hmin (x - y))) (hJ y)

/-- Pointwise maximum principle for `nonlocalPVOp`: if $J \ge 0$ and $u(y) \le u(x)$ for all
$y \in \mathbb{R}$, then $\mathcal{D}_J[u](x) \le 0$. -/
theorem nonlocalPVOp_nonpos_of_le {J : ℝ → ℝ} (hJ : ∀ y, 0 ≤ J y)
    {u : ℝ → ℝ} {x : ℝ} (hmax : ∀ y, u y ≤ u x) : nonlocalPVOp J u x ≤ 0 :=
  add_nonpos (nonlocalInnerOp_nonpos_of_le hJ hmax) (nonlocalOuterOp_nonpos_of_le hJ hmax)

/-- Pointwise minimum principle for `nonlocalPVOp`: if $J \ge 0$ and $u(x) \le u(y)$ for all
$y \in \mathbb{R}$, then $\mathcal{D}_J[u](x) \ge 0$. -/
theorem nonlocalPVOp_nonneg_of_ge {J : ℝ → ℝ} (hJ : ∀ y, 0 ≤ J y)
    {u : ℝ → ℝ} {x : ℝ} (hmin : ∀ y, u x ≤ u y) : 0 ≤ nonlocalPVOp J u x :=
  add_nonneg (nonlocalInnerOp_nonneg_of_ge hJ hmin) (nonlocalOuterOp_nonneg_of_ge hJ hmin)

/-- Contact-point monotonicity of `nonlocalInnerOp` on $(-r, r)$ when $u_1 \le u_2$ on
$(x - r, x + r)$ and $u_1(x) = u_2(x)$. -/
theorem nonlocalInnerOp_mono_of_contact {J : ℝ → ℝ} (hJ : ∀ y, 0 ≤ J y)
    {u₁ u₂ : ℝ → ℝ} {r x : ℝ}
    (hu₁ : IntegrableOn (fun y ↦ (u₁ (x + y) + u₁ (x - y) - 2 * u₁ x) * J y)
      (Set.Ioo (-r) r) volume)
    (hu₂ : IntegrableOn (fun y ↦ (u₂ (x + y) + u₂ (x - y) - 2 * u₂ x) * J y)
      (Set.Ioo (-r) r) volume)
    (hle : ∀ y ∈ Set.Ioo (-r) r, u₁ (x + y) ≤ u₂ (x + y) ∧ u₁ (x - y) ≤ u₂ (x - y))
    (hcontact : u₁ x = u₂ x) :
    nonlocalInnerOp J r u₁ x ≤ nonlocalInnerOp J r u₂ x :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_on hu₁ hu₂ measurableSet_Ioo fun y hy ↦
    mul_le_mul_of_nonneg_right (by linarith [(hle y hy).1, (hle y hy).2, hcontact]) (hJ y))
    (by norm_num)

/-- Contact-point monotonicity of `nonlocalOuterOp` when $u_1 \le u_2$ and $u_1(x) = u_2(x)$. -/
theorem nonlocalOuterOp_mono_of_contact {J : ℝ → ℝ} (hJ : ∀ y, 0 ≤ J y)
    {u₁ u₂ : ℝ → ℝ} {r x : ℝ}
    (hu₁ : IntegrableOn (fun y ↦ (u₁ (x - y) - u₁ x) * J y) {y : ℝ | r ≤ |y|} volume)
    (hu₂ : IntegrableOn (fun y ↦ (u₂ (x - y) - u₂ x) * J y) {y : ℝ | r ≤ |y|} volume)
    (hle : ∀ y, u₁ y ≤ u₂ y) (hcontact : u₁ x = u₂ x) :
    nonlocalOuterOp J r u₁ x ≤ nonlocalOuterOp J r u₂ x :=
  setIntegral_mono_on hu₁ hu₂ (measurableSet_le_abs r)
    fun y _ ↦ mul_le_mul_of_nonneg_right (by linarith [hle (x - y), hcontact]) (hJ y)

/-- Contact-point monotonicity of `nonlocalPVOp` for bounded a.e.-measurable functions $u_1 \le u_2$
with $u_1(x) = u_2(x)$ that are both $C^2$ near $x$. -/
theorem IsSymmetricLevyKernel.nonlocalPVOp_mono_of_contact {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {u₁ u₂ : ℝ → ℝ} {x η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂)
    (hu₁_meas : AEStronglyMeasurable u₁ volume) (hu₁_bdd : ∃ M₁, ∀ y, |u₁ y| ≤ M₁)
    (hu₁_c2 : ContDiffOn ℝ 2 u₁ (Set.Icc (x - η₁) (x + η₁)))
    (hu₂_meas : AEStronglyMeasurable u₂ volume) (hu₂_bdd : ∃ M₂, ∀ y, |u₂ y| ≤ M₂)
    (hu₂_c2 : ContDiffOn ℝ 2 u₂ (Set.Icc (x - η₂) (x + η₂)))
    (hle : ∀ y, u₁ y ≤ u₂ y) (hcontact : u₁ x = u₂ x) :
    nonlocalPVOp J u₁ x ≤ nonlocalPVOp J u₂ x :=
  add_le_add
    (nonlocalInnerOp_mono_of_contact hJ.nonneg
      (hJ.integrableOn_inner zero_lt_one hη₁ hu₁_meas hu₁_bdd hu₁_c2)
      (hJ.integrableOn_inner zero_lt_one hη₂ hu₂_meas hu₂_bdd hu₂_c2)
      (fun y _ ↦ ⟨hle (x + y), hle (x - y)⟩) hcontact)
    (nonlocalOuterOp_mono_of_contact hJ.nonneg
      (hJ.integrableOn_outer_diff x zero_lt_one hu₁_meas hu₁_bdd)
      (hJ.integrableOn_outer_diff x zero_lt_one hu₂_meas hu₂_bdd) hle hcontact)

/-! ### Second-difference, convexity, and $C^2$ bounds -/

/-- Upper bound on `nonlocalInnerOp J r u x` from a quadratic upper bound on the symmetric second
difference on $(-r, r)$. -/
theorem nonlocalInnerOp_le_of_secondDiff_le {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    {u : ℝ → ℝ} {r x K : ℝ} (hr : 0 < r)
    (hu : IntegrableOn (fun y ↦ (u (x + y) + u (x - y) - 2 * u x) * J y) (Set.Ioo (-r) r) volume)
    (hdiff : ∀ y ∈ Set.Ioo (-r) r, u (x + y) + u (x - y) - 2 * u x ≤ K * y ^ 2) :
    nonlocalInnerOp J r u x ≤ (K / 2) * ∫ y in Set.Ioo (-r) r, y ^ 2 * J y := by
  rw [nonlocalInnerOp_def]
  have hmono : (∫ y in Set.Ioo (-r) r, (u (x + y) + u (x - y) - 2 * u x) * J y) ≤
      ∫ y in Set.Ioo (-r) r, K * (y ^ 2 * J y) :=
    setIntegral_mono_on hu ((hJ.integrableOn_sq_Ioo hr).const_mul K) measurableSet_Ioo fun y hy ↦ by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hdiff y hy) (hJ.nonneg y)
  rw [integral_const_mul] at hmono; linarith

/-- Lower bound on `nonlocalInnerOp J r u x` from a quadratic lower bound on the symmetric second
difference on $(-r, r)$. -/
theorem nonlocalInnerOp_ge_of_secondDiff_ge {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J)
    {u : ℝ → ℝ} {r x K : ℝ} (hr : 0 < r)
    (hu : IntegrableOn (fun y ↦ (u (x + y) + u (x - y) - 2 * u x) * J y) (Set.Ioo (-r) r) volume)
    (hdiff : ∀ y ∈ Set.Ioo (-r) r, K * y ^ 2 ≤ u (x + y) + u (x - y) - 2 * u x) :
    (K / 2) * (∫ y in Set.Ioo (-r) r, y ^ 2 * J y) ≤ nonlocalInnerOp J r u x := by
  rw [nonlocalInnerOp_def]
  have hmono : (∫ y in Set.Ioo (-r) r, K * (y ^ 2 * J y)) ≤
      ∫ y in Set.Ioo (-r) r, (u (x + y) + u (x - y) - 2 * u x) * J y :=
    setIntegral_mono_on ((hJ.integrableOn_sq_Ioo hr).const_mul K) hu measurableSet_Ioo fun y hy ↦ by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hdiff y hy) (hJ.nonneg y)
  rw [integral_const_mul] at hmono; linarith

/-- Nonnegativity of `nonlocalInnerOp J r u x` whenever $J \ge 0$ and $u$ is convex on
$(x - r, x + r)$. -/
theorem nonlocalInnerOp_nonneg_of_convexOn {J : ℝ → ℝ} (hJ : ∀ y, 0 ≤ J y)
    {u : ℝ → ℝ} {r x : ℝ} (hconv : ConvexOn ℝ (Set.Ioo (x - r) (x + r)) u) :
    0 ≤ nonlocalInnerOp J r u x := by
  rw [nonlocalInnerOp_def]
  refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioo fun y hy ↦ ?_)
  have hxp : x + y ∈ Set.Ioo (x - r) (x + r) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hxm : x - y ∈ Set.Ioo (x - r) (x + r) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hmid := hconv.2 hxp hxm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show 1 / 2 * (x + y) + 1 / 2 * (x - y) = x by ring] at hmid
  exact mul_nonneg (by linarith) (hJ y)

/-- Modulus bound on `nonlocalInnerOp J r u x` for $u \in C^2([x - r, x + r])$ ($r > 0$) with
$|u''| \le M_2$ on $(x - r, x + r)$. -/
theorem IsSymmetricLevyKernel.abs_nonlocalInnerOp_le {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {u : ℝ → ℝ} {r : ℝ} (x : ℝ) {M₂ : ℝ} (hr : 0 < r)
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Icc (x - r) (x + r)))
    (hM₂ : ∀ z ∈ Set.Ioo (x - r) (x + r), |deriv (deriv u) z| ≤ M₂) :
    |nonlocalInnerOp J r u x| ≤ (M₂ / 2) * ∫ y in Set.Icc (-r) r, y ^ 2 * J y := by
  have hdiff_abs : ∀ y ∈ Set.Ioo (-r) r, |u (x + y) + u (x - y) - 2 * u x| ≤ M₂ * y ^ 2 := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [add_zero, sub_zero, show u x + u x - 2 * u x = 0 by ring]; simp
    · obtain ⟨ξ, hξ, heq⟩ := secondDiff_eq_deriv_deriv_mul_sq hu_c2 hy0 (abs_lt.mpr hy).le
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg y)]
      exact mul_le_mul_of_nonneg_right
        (hM₂ ξ ⟨by linarith [hξ.1, (abs_lt.mpr hy).le],
          by linarith [hξ.2, (abs_lt.mpr hy).le]⟩) (sq_nonneg y)
  have hu_int := hJ.integrableOn_inner_of_contDiffOn_Icc hr hu_c2
  have hup := nonlocalInnerOp_le_of_secondDiff_le hJ hr hu_int
    fun y hy ↦ (le_abs_self _).trans (hdiff_abs y hy)
  have hlo := nonlocalInnerOp_ge_of_secondDiff_ge (K := -M₂) hJ hr hu_int fun y hy ↦ by
    linarith [neg_le_of_abs_le (hdiff_abs y hy)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
  exact abs_le.mpr ⟨by linarith, hup⟩

/-- Global $C^2_b(\mathbb{R})$ bound on the principal-value dispersal operator:
$|\mathcal{D}_J[u](x)| \le \frac{M_2}{2} \int_{[-1, 1]} y^2 J(y)\,\mathrm{d}y +
2 M_0 \int_{|y| \ge 1} J(y)\,\mathrm{d}y$. -/
theorem IsSymmetricLevyKernel.abs_nonlocalPVOp_le {J : ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) {u : ℝ → ℝ} {x M₀ M₂ : ℝ}
    (hu_c2 : ContDiff ℝ 2 u) (hM₀ : ∀ y, |u y| ≤ M₀) (hM₂ : ∀ y, |deriv (deriv u) y| ≤ M₂) :
    |nonlocalPVOp J u x| ≤
      (M₂ / 2) * (∫ y in Set.Icc (-1) 1, y ^ 2 * J y) +
        2 * M₀ * ∫ y in {y : ℝ | 1 ≤ |y|}, J y := by
  have hin := hJ.abs_nonlocalInnerOp_le (r := 1) x zero_lt_one hu_c2.contDiffOn fun z _ ↦ hM₂ z
  have hout_int := hJ.integrableOn_outer_diff x zero_lt_one
    hu_c2.continuous.aestronglyMeasurable ⟨M₀, hM₀⟩
  have hout : |nonlocalOuterOp J 1 u x| ≤ 2 * M₀ * ∫ y in {y : ℝ | 1 ≤ |y|}, J y := by
    rw [nonlocalOuterOp_def, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hout_int.norm
      (hJ.integrableOn_outer.const_mul (2 * M₀)) (measurableSet_le_abs 1) fun y _ ↦ ?_).trans_eq
        (integral_const_mul _ _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hM₀ (x - y), hM₀ x]))
      (hJ.nonneg y)
  rw [nonlocalPVOp_def]; exact (abs_add_le _ _).trans (add_le_add hin hout)

/-! ### Standard kernel benchmarks and negative witnesses -/

/-- Normalized one-dimensional Gaussian Lévy kernel $J_G(y) = \pi^{-1/2} e^{-y^2}$. -/
def gaussianLevyKernel (y : ℝ) : ℝ := (Real.pi)⁻¹.sqrt * Real.exp (-y ^ 2)

theorem gaussianLevyKernel_def (y : ℝ) :
    gaussianLevyKernel y = (Real.pi)⁻¹.sqrt * Real.exp (-y ^ 2) := rfl

@[simp, grind =] theorem gaussianLevyKernel_apply (y : ℝ) :
    gaussianLevyKernel y = (Real.pi)⁻¹.sqrt * Real.exp (-y ^ 2) := rfl

/-- The Gaussian kernel $J_G$ is strictly positive everywhere on $\mathbb{R}$. -/
theorem gaussianLevyKernel_pos (y : ℝ) : 0 < gaussianLevyKernel y :=
  mul_pos (Real.sqrt_pos.mpr (inv_pos.mpr Real.pi_pos)) (Real.exp_pos _)

/-- Global integrability of the Gaussian Lévy kernel $J_G \in L^1(\mathbb{R})$. -/
theorem integrable_gaussianLevyKernel : Integrable gaussianLevyKernel volume :=
  ((integrable_exp_neg_mul_sq (b := 1) zero_lt_one).const_mul (Real.pi)⁻¹.sqrt).congr
    (Eventually.of_forall fun _ ↦ by simp)

/-- Unit total mass $\int_{\mathbb{R}} J_G(y)\,\mathrm{d}y = 1$ of the Gaussian Lévy kernel. -/
theorem integral_gaussianLevyKernel : ∫ y, gaussianLevyKernel y = 1 := by
  simp only [gaussianLevyKernel_def, integral_const_mul]
  have h := integral_gaussian (1 : ℝ)
  simp only [neg_one_mul, div_one] at h
  rw [h, ← Real.sqrt_mul (inv_nonneg.mpr Real.pi_pos.le), inv_mul_cancel₀ Real.pi_pos.ne',
    Real.sqrt_one]

/-- The Gaussian kernel $J_G(y) = \pi^{-1/2} e^{-y^2}$ is a symmetric nonnegative Lévy kernel. -/
theorem isSymmetricLevyKernel_gaussianLevyKernel : IsSymmetricLevyKernel gaussianLevyKernel :=
  isSymmetricLevyKernel_of_integrable (measurable_const.mul (measurable_id.pow_const 2).neg.exp)
    (fun y ↦ (gaussianLevyKernel_pos y).le) (fun _ ↦ by simp) integrable_gaussianLevyKernel

/-- The Gaussian kernel $J_G(y) = \pi^{-1/2} e^{-y^2}$ is a nontrivial symmetric nonnegative Lévy
kernel. -/
theorem isNontrivialSymmetricLevyKernel_gaussianLevyKernel :
    IsNontrivialSymmetricLevyKernel gaussianLevyKernel := by
  refine isNontrivialSymmetricLevyKernel_of_measure_pos isSymmetricLevyKernel_gaussianLevyKernel ?_
  have huniv : {y : ℝ | 0 < gaussianLevyKernel y} = Set.univ :=
    Set.eq_univ_of_forall gaussianLevyKernel_pos
  rw [huniv]; simp

/-- One-dimensional fractional Lévy kernel $J_s(y) = |y|^{-(1 + 2 s)}$ for $y \ne 0$ (and $0$ at
$y = 0$). -/
def fractionalLevyKernel (s : ℝ) (y : ℝ) : ℝ := if y = 0 then 0 else |y| ^ (-(1 + 2 * s))

theorem fractionalLevyKernel_def (s y : ℝ) :
    fractionalLevyKernel s y = if y = 0 then 0 else |y| ^ (-(1 + 2 * s)) := rfl

@[simp, grind =] theorem fractionalLevyKernel_zero (s : ℝ) : fractionalLevyKernel s 0 = 0 := by
  simp [fractionalLevyKernel_def]

theorem fractionalLevyKernel_of_ne_zero (s : ℝ) {y : ℝ} (hy : y ≠ 0) :
    fractionalLevyKernel s y = |y| ^ (-(1 + 2 * s)) := by simp [fractionalLevyKernel_def, hy]

/-- For every $s \in (0, 1)$, the fractional kernel $J_s$ is a symmetric nonnegative Lévy
kernel. -/
theorem isSymmetricLevyKernel_fractionalLevyKernel {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    IsSymmetricLevyKernel (fractionalLevyKernel s) := by
  have hm : Measurable (fractionalLevyKernel s) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (continuous_abs.measurable.pow_const (-(1 + 2 * s)))
  have hnn : ∀ y, 0 ≤ fractionalLevyKernel s y := fun y ↦ by
    dsimp [fractionalLevyKernel]; split_ifs <;> positivity
  have hsym : ∀ y, fractionalLevyKernel s (-y) = fractionalLevyKernel s y := fun y ↦ by
    dsimp [fractionalLevyKernel]; simp [neg_eq_zero]
  have hint_pos_in : IntegrableOn (fun y ↦ y ^ 2 * fractionalLevyKernel s y)
      (Set.Ioo 0 1) volume := by
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith :
      -1 < 1 - 2 * s)).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    dsimp; rw [fractionalLevyKernel_of_ne_zero s hy.1.ne', abs_of_pos hy.1,
      ← Real.rpow_natCast y 2, ← Real.rpow_add hy.1]
    congr 1; push_cast; ring
  have hint_neg_in : IntegrableOn (fun y ↦ y ^ 2 * fractionalLevyKernel s y)
      (Set.Ioo (-1) 0) volume := by
    have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1) 0 := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_pos_in
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun y _ ↦ by dsimp; simp [hsym y]) measurableSet_Ioo
  have hint_sq : IntegrableOn (fun y ↦ y ^ 2 * fractionalLevyKernel s y)
      (Set.Icc (-1) 1) volume := by
    have hunion : Set.Icc (-1 : ℝ) 1 = Set.Icc (-1) 0 ∪ Set.Icc 0 1 := by
      ext y; simp only [Set.mem_Icc, Set.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ (le_total y 0).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩) (fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩)⟩
    rw [hunion]
    exact (hint_neg_in.congr_set_ae Ioo_ae_eq_Icc.symm).union
      (hint_pos_in.congr_set_ae Ioo_ae_eq_Icc.symm)
  have hint_Ici : IntegrableOn (fractionalLevyKernel s) (Set.Ici 1) volume :=
    ((integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (by linarith) zero_lt_one).congr_fun
      (fun y (hy : 1 < y) ↦ by
        rw [fractionalLevyKernel_of_ne_zero s (by linarith), abs_of_pos (by linarith)])
      measurableSet_Ioi).congr_set_ae Ioi_ae_eq_Ici.symm
  have hint_Iic : IntegrableOn (fractionalLevyKernel s) (Set.Iic (-1)) volume := by
    have hpre : Neg.neg ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (-1) := by ext y; simp [le_neg]
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hint_Ici
    rw [hpre] at hcomp; exact hcomp.congr_fun (fun y _ ↦ hsym y) measurableSet_Iic
  have hint_out : IntegrableOn (fractionalLevyKernel s) {y : ℝ | 1 ≤ |y|} volume := by
    rw [setOf_le_abs_eq_Iic_union_Ici 1]; exact hint_Iic.union hint_Ici
  exact ⟨hm, hnn, hsym, hint_sq, hint_out⟩

/-- For every $s \in (0, 1)$, the fractional kernel $J_s(y) = |y|^{-(1 + 2 s)}$ ($y \ne 0$) is a
nontrivial symmetric nonnegative Lévy kernel. -/
theorem isNontrivialSymmetricLevyKernel_fractionalLevyKernel {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    IsNontrivialSymmetricLevyKernel (fractionalLevyKernel s) := by
  refine isNontrivialSymmetricLevyKernel_of_measure_pos
    (isSymmetricLevyKernel_fractionalLevyKernel hs₀ hs₁) ?_
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ {y : ℝ | 0 < fractionalLevyKernel s y} := fun y hy ↦ by
    change 0 < fractionalLevyKernel s y
    rw [fractionalLevyKernel_of_ne_zero s (by linarith [hy.1])]
    exact Real.rpow_pos_of_pos (abs_pos.mpr (by linarith [hy.1])) _
  have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo (1 : ℝ) 2) := by simp
  exact hpos.trans_le (measure_mono hsub)

/-- Negative benchmark: the identically zero kernel fails `IsNontrivialSymmetricLevyKernel`. -/
theorem not_isNontrivialSymmetricLevyKernel_zero : ¬ IsNontrivialSymmetricLevyKernel 0 := by
  rw [isNontrivialSymmetricLevyKernel_iff]; simp

/-- Negative benchmark: the signed odd kernel $y \mapsto y$ fails `IsSymmetricLevyKernel`. -/
theorem not_isSymmetricLevyKernel_id : ¬ IsSymmetricLevyKernel (fun y : ℝ ↦ y) := fun h ↦ by
  linarith [h.nonneg (-1)]

/-- Negative benchmark: the hypersingular kernel $y \mapsto |y|^{-3}$ ($y \ne 0$) fails
`IsSymmetricLevyKernel` because $y^2 |y|^{-3} = |y|^{-1}$ is not integrable on $[-1, 1]$. -/
theorem not_isSymmetricLevyKernel_abs_rpow_neg_three :
    ¬ IsSymmetricLevyKernel (fun y : ℝ ↦ if y = 0 then 0 else |y| ^ (-3 : ℝ)) := by
  intro h
  have hrpow : IntegrableOn (fun y : ℝ ↦ y ^ (-1 : ℝ)) (Set.Ioo 0 1) volume := by
    refine (h.integrableOn_sq_Icc.mono_set
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl))).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioo
    dsimp; rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hy.1.ne' h0), abs_of_pos hy.1,
      ← Real.rpow_natCast y 2, ← Real.rpow_add hy.1]
    congr 1; norm_num
  exact lt_irrefl (-1 : ℝ) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow)

end NonlocalPropagation
