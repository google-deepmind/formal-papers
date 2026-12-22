module

public import PaperLib.InformationTheory.RateDistortion.RateDistortionPerception.Basic
public import Mathlib.Topology.Semicontinuity.Basic

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.Covariance
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Scalar Gaussian Rate–Distortion–Perception Function

This module establishes the closed-form rate–distortion–perception function (RDPF), jointly Gaussian
optimality, monotonicity, joint convexity, and continuity/semicontinuity properties for univariate
real Gaussian sources `ProbabilityTheory.gaussianReal mX lam` under squared-error distortion
`(x, y) ↦ ‖x - y‖ₑ ^ 2` and squared quadratic Wasserstein perception
`(μ, ν) ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ)`:

1. **Threshold, optimal reconstruction variance, and closed-form rate**: `scalarGaussianDMax`,
   `scalarGaussianOptVar`, and `scalarGaussianRdpfFormula`.
2. **Scalar Gelbrich bound and univariate Gaussian $W_2^2$ identity**: covariance Cauchy–Schwarz
   bound on square-integrable couplings and `wassersteinEDist_gaussianReal_sq`.
3. **Linear Gaussian Markov channel and jointly Gaussian attainment**: `linearGaussianKernel`,
   joint Banach-space Gaussianity, and `exists_jointlyGaussian_achieving_rdpf_gaussianReal`.
4. **Converse via conditional relative-entropy projection and exact RDPF identity**: disintegration
   of swapped couplings, Csiszár's Gaussian KL bound, and `rdpf_gaussianReal_eq` (with metric-cost
   companion `rdpf_gaussianReal_edist_sq_eq`).
5. **Monotonicity, joint convexity, continuity, and lower semicontinuity**:
   `scalarGaussianRdpfFormula_mono`, `scalarGaussianRdpfFormula_convex`,
   `continuousOn_scalarGaussianRdpfFormula_Ioi`, `continuousOn_scalarGaussianRdpfFormula`, and
   `lowerSemicontinuousOn_rdpf_gaussianReal`.
6. **Worked examples**: `rdpf_gaussianReal_four_one_zero` and
   `rdpf_gaussianReal_four_one_one`.

## Main definitions

* `PaperLib.InformationTheory.scalarGaussianDMax`: zero-rate distortion threshold
  $D_{\max}(P; \lambda)$.
* `PaperLib.InformationTheory.scalarGaussianOptVar`: optimal reconstruction variance
  $\nu^*(D, P; \lambda)$.
* `PaperLib.InformationTheory.scalarGaussianRdpfFormula`: closed-form scalar Gaussian RDPF
  expression $R^{\mathrm{G}}(D, P; \lambda)$.
* `PaperLib.InformationTheory.linearGaussianKernel`: affine univariate Gaussian Markov channel.

## Main results

* `PaperLib.InformationTheory.wassersteinEDist_gaussianReal_sq`: univariate Gelbrich $W_2^2$
  identity for real Gaussians.
* `PaperLib.InformationTheory.isGaussian_compProd_linearGaussianKernel`,
  `PaperLib.InformationTheory.exists_jointlyGaussian_achieving_rdpf_gaussianReal`: jointly Gaussian
  attainment of the scalar Gaussian RDPF.
* `PaperLib.InformationTheory.rdpf_gaussianReal_eq`,
  `PaperLib.InformationTheory.rdpf_gaussianReal_edist_sq_eq`: exact closed-form scalar Gaussian
  RDPF identity.
* `PaperLib.InformationTheory.scalarGaussianRdpfFormula_mono`,
  `PaperLib.InformationTheory.scalarGaussianRdpfFormula_convex`,
  `PaperLib.InformationTheory.continuousOn_scalarGaussianRdpfFormula_Ioi`,
  `PaperLib.InformationTheory.continuousOn_scalarGaussianRdpfFormula`,
  `PaperLib.InformationTheory.lowerSemicontinuousOn_rdpf_gaussianReal`: monotonicity, joint
  convexity, continuity, and lower semicontinuity.

## References

* M. Gelbrich, *On a Formula for the L2 Wasserstein Metric between Measures on Euclidean and
  Hilbert Spaces*, Math. Nachr. 147 (1990), 185–203, DOI `10.1002/mana.19901470121`.
* Y. Blau and T. Michaeli, *Rethinking Lossy Compression: The Rate-Distortion-Perception Tradeoff*,
  ICML 2019, `arXiv:1901.07821`, DOI `10.48550/arxiv.1901.07821`.
* J. Chen, L. Yu, J. Wang, W. Shi, Y. Ge, and W. Tong, *On the Rate-Distortion-Perception
  Function*, IEEE J. Sel. Areas Inf. Theory 3 (2022), 664–673, DOI `10.1109/jsait.2022.3231820`.
* G. Zhang, J. Qian, J. Chen, and A. Khisti, *Universal Rate-Distortion-Perception Representations
  for Lossy Compression*, IEEE Trans. Inform. Theory 71 (2025), 8633–8653,
  DOI `10.1109/tit.2025.3584291`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, ISBN `978-0-471-24195-9`, DOI `10.1002/047174882x`.
* C. Villani, *Optimal Transport: Old and New*, Springer-Verlag, 2008,
  DOI `10.1007/978-3-540-71050-9`.
* Giuseppe Serra, Photios A. Stavrou, Marios Kountouris, *On the Rate-Distortion-Perception
  Function for Gaussian Processes*, arXiv:2501.06363 (2025) (source licensed under CC BY 4.0).
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Closed-Form Parameters, Regime Lemmas, and Algebraic Bounds -/

section ParametersAndFormula

/-- Zero-rate distortion threshold $D_{\max}(P; \lambda) = \lambda + (\max(\sqrt{\lambda} -
\sqrt{P}, 0))^2$ for a univariate Gaussian source with variance $\lambda$ under squared $W_2$
perception budget $P$. -/
noncomputable def scalarGaussianDMax (P lam : ℝ) : ℝ :=
  lam + (max (√lam - √P) 0) ^ 2

/-- Definitional unfolding of `PaperLib.InformationTheory.scalarGaussianDMax`. -/
theorem scalarGaussianDMax_def (P lam : ℝ) :
    scalarGaussianDMax P lam = lam + (max (√lam - √P) 0) ^ 2 := by rfl

/-- The zero-rate threshold is always at least the source variance `lam`. -/
theorem le_scalarGaussianDMax (P lam : ℝ) : lam ≤ scalarGaussianDMax P lam := by
  rw [scalarGaussianDMax_def]; linarith [sq_nonneg (max (√lam - √P) 0)]

/-- Nonnegativity of `scalarGaussianDMax P lam` for nonnegative source variance `0 ≤ lam`. -/
theorem scalarGaussianDMax_nonneg {P lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ scalarGaussianDMax P lam :=
  hlam.trans (le_scalarGaussianDMax P lam)

/-- At zero source variance, `scalarGaussianDMax P 0 = 0` for every `P`. -/
@[simp, grind =]
theorem scalarGaussianDMax_zero_right (P : ℝ) : scalarGaussianDMax P 0 = 0 := by
  simp [scalarGaussianDMax_def]

/-- When the perception budget satisfies `lam ≤ P`, the zero-rate threshold reduces to `lam`. -/
theorem scalarGaussianDMax_eq_self_of_le {P lam : ℝ} (h : lam ≤ P) :
    scalarGaussianDMax P lam = lam := by
  simp [scalarGaussianDMax_def, max_eq_right (sub_nonpos.mpr (Real.sqrt_le_sqrt h))]

/-- When `0 ≤ P < lam`, `scalarGaussianDMax P lam = lam + (√lam - √P) ^ 2`. -/
theorem scalarGaussianDMax_of_lt {P lam : ℝ} (hP : 0 ≤ P) (h : P < lam) :
    scalarGaussianDMax P lam = lam + (√lam - √P) ^ 2 := by
  rw [scalarGaussianDMax_def, max_eq_left (sub_pos.mpr (Real.sqrt_lt_sqrt hP h)).le]

/-- Optimal reconstruction variance $\nu^*(D, P; \lambda)$ attaining the scalar Gaussian RDPF at
distortion budget $D$, perception budget $P$, and source variance $\lambda$. -/
noncomputable def scalarGaussianOptVar (D P lam : ℝ) : ℝ :=
  if D ≤ lam ∧ √lam - √(lam - D) ≤ √P then lam - D else (max (√lam - √P) 0) ^ 2

/-- Definitional unfolding of `PaperLib.InformationTheory.scalarGaussianOptVar`. -/
theorem scalarGaussianOptVar_def (D P lam : ℝ) :
    scalarGaussianOptVar D P lam =
      if D ≤ lam ∧ √lam - √(lam - D) ≤ √P then lam - D else (max (√lam - √P) 0) ^ 2 := by rfl

/-- Nonnegativity of `scalarGaussianOptVar D P lam`. -/
theorem scalarGaussianOptVar_nonneg {D P lam : ℝ} : 0 ≤ scalarGaussianOptVar D P lam := by
  rw [scalarGaussianOptVar_def]; split_ifs with h
  · exact sub_nonneg.mpr h.1
  · exact sq_nonneg _

/-- `scalarGaussianOptVar D P lam` coincides everywhere with the continuous envelope
`max (lam - D) ((max (√lam - √P) 0) ^ 2)`. -/
theorem scalarGaussianOptVar_eq_max (D P lam : ℝ) :
    scalarGaussianOptVar D P lam = max (lam - D) ((max (√lam - √P) 0) ^ 2) := by
  rw [scalarGaussianOptVar_def]
  set m := max (√lam - √P) 0
  have hm : 0 ≤ m := le_max_right _ _
  split_ifs with h
  · have hle : m ≤ √(lam - D) := max_le (by linarith [h.2]) (Real.sqrt_nonneg _)
    exact (max_eq_left ((pow_le_pow_left₀ hm hle 2).trans_eq
      (Real.sq_sqrt (sub_nonneg.mpr h.1)))).symm
  · refine (max_eq_right ?_).symm
    by_cases hDl : D ≤ lam
    · have hp : √P < √lam - √(lam - D) := lt_of_not_ge fun hge ↦ h ⟨hDl, hge⟩
      have hlt : √(lam - D) < m := lt_of_lt_of_le (by linarith [hp]) (le_max_left _ _)
      exact (Real.sq_sqrt (sub_nonneg.mpr hDl)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt.le 2)
    · linarith [sq_nonneg m]

/-- Closed-form scalar Gaussian rate–distortion–perception function $R^{\mathrm{G}}(D, P; \lambda)$
valued in `ℝ≥0∞`. -/
noncomputable def scalarGaussianRdpfFormula (D P lam : ℝ) : ℝ≥0∞ :=
  if scalarGaussianDMax P lam ≤ D then 0
  else if D ≤ 0 then ∞
  else if D ≤ lam ∧ √lam - √(lam - D) ≤ √P then
    ENNReal.ofReal (2⁻¹ * Real.log (lam / D))
  else
    let ν := (max (√lam - √P) 0) ^ 2
    ENNReal.ofReal (2⁻¹ * Real.log ((4 * lam * ν) / (4 * lam * ν - (lam + ν - D) ^ 2)))

/-- Definitional unfolding of `PaperLib.InformationTheory.scalarGaussianRdpfFormula`. -/
theorem scalarGaussianRdpfFormula_def (D P lam : ℝ) :
    scalarGaussianRdpfFormula D P lam =
      if scalarGaussianDMax P lam ≤ D then 0
      else if D ≤ 0 then ∞
      else if D ≤ lam ∧ √lam - √(lam - D) ≤ √P then
        ENNReal.ofReal (2⁻¹ * Real.log (lam / D))
      else
        let ν := (max (√lam - √P) 0) ^ 2
        ENNReal.ofReal
          (2⁻¹ * Real.log ((4 * lam * ν) / (4 * lam * ν - (lam + ν - D) ^ 2))) := by rfl

/-- Above the zero-rate distortion threshold `scalarGaussianDMax P lam`, the closed-form scalar
Gaussian RDPF vanishes. -/
theorem scalarGaussianRdpfFormula_of_ge_dMax {D P lam : ℝ} (h : scalarGaussianDMax P lam ≤ D) :
    scalarGaussianRdpfFormula D P lam = 0 := by
  simp only [scalarGaussianRdpfFormula_def, h, ↓reduceIte]

/-- At zero distortion `D = 0`, any positive-variance Gaussian source (`0 < lam`) has infinite
rate. -/
@[simp, grind =]
theorem scalarGaussianRdpfFormula_zero_left {P lam : ℝ} (hlam : 0 < lam) :
    scalarGaussianRdpfFormula 0 P lam = ∞ := by
  have hlt : ¬ scalarGaussianDMax P lam ≤ 0 :=
    not_le_of_gt (hlam.trans_le (le_scalarGaussianDMax P lam))
  simp only [scalarGaussianRdpfFormula_def, hlt, le_refl, ↓reduceIte]

/-- For a degenerate zero-variance source (`lam = 0`), the closed-form rate vanishes for every
`0 ≤ D`. -/
@[simp, grind =]
theorem scalarGaussianRdpfFormula_zero_var {D P : ℝ} (hD : 0 ≤ D) :
    scalarGaussianRdpfFormula D P 0 = 0 :=
  scalarGaussianRdpfFormula_of_ge_dMax (by simpa using hD)

/-- Inactive-perception (classical rate–distortion) branch of `scalarGaussianRdpfFormula` for
`0 < D < scalarGaussianDMax P lam`. -/
theorem scalarGaussianRdpfFormula_of_pos_lt_dMax_rd {D P lam : ℝ} (hD : 0 < D)
    (hlt : D < scalarGaussianDMax P lam) (hrd : D ≤ lam ∧ √lam - √(lam - D) ≤ √P) :
    scalarGaussianRdpfFormula D P lam = ENNReal.ofReal (2⁻¹ * Real.log (lam / D)) := by
  simp only [scalarGaussianRdpfFormula_def, not_le.mpr hlt, not_le.mpr hD, hrd, and_self,
    ↓reduceIte]

/-- Active-perception branch of `scalarGaussianRdpfFormula` for
`0 < D < scalarGaussianDMax P lam`. -/
theorem scalarGaussianRdpfFormula_of_pos_lt_dMax_rdp {D P lam : ℝ} (hD : 0 < D)
    (hlt : D < scalarGaussianDMax P lam) (hrdp : ¬ (D ≤ lam ∧ √lam - √(lam - D) ≤ √P)) :
    scalarGaussianRdpfFormula D P lam =
      let ν := (max (√lam - √P) 0) ^ 2
      ENNReal.ofReal (2⁻¹ * Real.log ((4 * lam * ν) / (4 * lam * ν - (lam + ν - D) ^ 2))) := by
  simp only [scalarGaussianRdpfFormula_def, not_le.mpr hlt, not_le.mpr hD, hrdp, ↓reduceIte]

/-- For every strictly positive distortion `0 < D`, `scalarGaussianRdpfFormula D P lam` is
finite. -/
theorem scalarGaussianRdpfFormula_ne_top_of_pos {D P lam : ℝ} (hD : 0 < D) :
    scalarGaussianRdpfFormula D P lam ≠ ∞ := by
  rw [scalarGaussianRdpfFormula_def]; split_ifs
  · exact ENNReal.zero_ne_top
  · linarith
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.ofReal_ne_top

private lemma lam_pos_of_lt_dMax {D P lam : ℝ} (hD : 0 ≤ D) (hlam : 0 ≤ lam)
    (hlt : D < scalarGaussianDMax P lam) : 0 < lam := by
  rcases hlam.eq_or_lt with rfl | hpos; · simp at hlt; linarith
  exact hpos

private lemma rdp_branch_bounds {D P lam : ℝ} (hD : 0 < D) (hP : 0 ≤ P) (hlam : 0 ≤ lam)
    (hlt : D < scalarGaussianDMax P lam) (hrdp : ¬ (D ≤ lam ∧ √lam - √(lam - D) ≤ √P)) :
    0 < √lam - √P ∧ P < D ∧ |lam - D| < (max (√lam - √P) 0) ^ 2 := by
  by_cases hDl : D ≤ lam
  · have hp : √P < √lam - √(lam - D) := lt_of_not_ge fun hge ↦ hrdp ⟨hDl, hge⟩
    have hsub_nn : 0 ≤ lam - D := sub_nonneg.mpr hDl
    have hsqrt_le : √(lam - D) ≤ √lam := Real.sqrt_le_sqrt (by linarith)
    have hdiff_pos : 0 < √lam - √P := by linarith [Real.sqrt_nonneg (lam - D)]
    have hP_lt_sq : P < (√lam - √(lam - D)) ^ 2 :=
      (Real.sq_sqrt hP).symm.trans_lt (pow_lt_pow_left₀ hp (Real.sqrt_nonneg P) two_ne_zero)
    have hsq_le_D : (√lam - √(lam - D)) ^ 2 ≤ D := by
      have hprod : 0 ≤ √(lam - D) * (√lam - √(lam - D)) :=
        mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hsqrt_le)
      nlinarith [Real.sq_sqrt hlam, Real.sq_sqrt hsub_nn]
    have hlt_m : √(lam - D) < max (√lam - √P) 0 := by rw [max_eq_left hdiff_pos.le]; linarith
    have habs : |lam - D| < (max (√lam - √P) 0) ^ 2 := by
      rw [abs_of_nonneg hsub_nn, ← Real.sq_sqrt hsub_nn]
      exact pow_lt_pow_left₀ hlt_m (Real.sqrt_nonneg _) two_ne_zero
    exact ⟨hdiff_pos, hP_lt_sq.trans_le hsq_le_D, habs⟩
  · push Not at hDl; rw [scalarGaussianDMax_def] at hlt
    have hsq_pos : 0 < (max (√lam - √P) 0) ^ 2 := by linarith
    have hdiff_pos : 0 < √lam - √P := by
      by_contra hle; push Not at hle; rw [max_eq_right hle] at hsq_pos; norm_num at hsq_pos
    have hP_lt_lam : P < lam := by
      calc P = (√P) ^ 2 := (Real.sq_sqrt hP).symm
        _ < (√lam) ^ 2 := pow_lt_pow_left₀ (sub_pos.mp hdiff_pos) (Real.sqrt_nonneg P) two_ne_zero
        _ = lam := Real.sq_sqrt hlam
    exact ⟨hdiff_pos, hP_lt_lam.trans hDl, by rw [abs_of_neg (by linarith)]; linarith⟩

private lemma optVar_pos_and_denom_pos {D P lam : ℝ} (hD : 0 < D) (hP : 0 ≤ P) (hlam : 0 ≤ lam)
    (hlt : D < scalarGaussianDMax P lam) :
    0 < scalarGaussianOptVar D P lam ∧
      0 < lam + scalarGaussianOptVar D P lam - D ∧
      0 < 4 * lam * scalarGaussianOptVar D P lam -
        (lam + scalarGaussianOptVar D P lam - D) ^ 2 ∧
      (√lam - √(scalarGaussianOptVar D P lam)) ^ 2 ≤ P := by
  rw [scalarGaussianOptVar_def]
  split_ifs with hrd
  · have hD_lt_lam : D < lam := by
      rcases hrd.1.eq_or_lt with heq | hlt'
      · have hle : √lam - √P ≤ 0 := by rw [heq] at hrd; simpa using hrd.2
        rw [heq, scalarGaussianDMax_def, max_eq_right hle] at hlt; linarith
      · exact hlt'
    have h2 : 4 * lam * (lam - D) - (lam + (lam - D) - D) ^ 2 = 4 * (lam - D) * D := by ring
    have h3 : (√lam - √(lam - D)) ^ 2 ≤ P :=
      (pow_le_pow_left₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))) hrd.2 2).trans_eq
        (Real.sq_sqrt hP)
    exact ⟨sub_pos.mpr hD_lt_lam, by linarith, by rw [h2]; positivity, h3⟩
  · obtain ⟨hdiff_pos, hP_lt_D, _⟩ := rdp_branch_bounds hD hP hlam hlt hrd
    set s := max (√lam - √P) 0
    have hs_eq : s = √lam - √P := max_eq_left hdiff_pos.le
    have hs_pos : 0 < s := hs_eq ▸ hdiff_pos
    have h1 : 0 < lam + s ^ 2 - D := by rw [scalarGaussianDMax_def] at hlt; linarith
    have hsqrt_ν : √(s ^ 2) = s := Real.sqrt_sq hs_pos.le
    have hsub_sq : (√lam - √(s ^ 2)) ^ 2 = P := by
      rw [hsqrt_ν, hs_eq, sub_sub_cancel, Real.sq_sqrt hP]
    have h_upper : lam + s ^ 2 - D < 2 * √lam * s := by
      have h_lt : (√lam - s) ^ 2 < D := by rwa [← hsqrt_ν, hsub_sq]
      nlinarith [Real.sq_sqrt hlam]
    have h2 : 0 < 4 * lam * s ^ 2 - (lam + s ^ 2 - D) ^ 2 := by
      have hsq_lt := pow_lt_pow_left₀ h_upper h1.le two_ne_zero
      nlinarith [Real.sq_sqrt hlam]
    exact ⟨sq_pos_of_pos hs_pos, h1, h2, hsub_sq.le⟩

private lemma scalarGaussianRdpfFormula_eq_unified {D P lam : ℝ} (hD : 0 < D) (hP : 0 ≤ P)
    (hlam : 0 ≤ lam) (hlt : D < scalarGaussianDMax P lam) :
    scalarGaussianRdpfFormula D P lam =
      ENNReal.ofReal (2⁻¹ * Real.log ((4 * lam * scalarGaussianOptVar D P lam) /
        (4 * lam * scalarGaussianOptVar D P lam -
          (lam + scalarGaussianOptVar D P lam - D) ^ 2))) := by
  obtain ⟨hν_pos, _, _, _⟩ := optVar_pos_and_denom_pos hD hP hlam hlt
  by_cases hrd : D ≤ lam ∧ √lam - √(lam - D) ≤ √P
  · rw [scalarGaussianRdpfFormula_of_pos_lt_dMax_rd hD hlt hrd]
    have hν_eq : scalarGaussianOptVar D P lam = lam - D := by
      simp only [scalarGaussianOptVar_def, hrd, and_self, ↓reduceIte]
    rw [hν_eq] at hν_pos ⊢
    have hden : 4 * lam * (lam - D) - (lam + (lam - D) - D) ^ 2 = 4 * (lam - D) * D := by ring
    have hne : 4 * (lam - D) ≠ 0 := by positivity
    rw [hden, show (4 * lam * (lam - D)) / (4 * (lam - D) * D) = lam / D by
      field_simp [hne, hD.ne']]
  · rw [scalarGaussianRdpfFormula_of_pos_lt_dMax_rdp hD hlt hrd]
    have hν_eq : scalarGaussianOptVar D P lam = (max (√lam - √P) 0) ^ 2 := by
      simp only [scalarGaussianOptVar_def, hrd, ↓reduceIte]
    rw [hν_eq]

private lemma rd_le_scalarGaussianRdpfFormula {D P lam : ℝ} (hD : 0 < D) (hP : 0 ≤ P)
    (hDl : D < lam) :
    ENNReal.ofReal (2⁻¹ * Real.log (lam / D)) ≤ scalarGaussianRdpfFormula D P lam := by
  have hlam : 0 ≤ lam := by linarith
  have hlt : D < scalarGaussianDMax P lam := hDl.trans_le (le_scalarGaussianDMax P lam)
  obtain ⟨_, _, hden_pos, _⟩ := optVar_pos_and_denom_pos hD hP hlam hlt
  rw [scalarGaussianRdpfFormula_eq_unified hD hP hlam hlt]
  set ν := scalarGaussianOptVar D P lam
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos (by linarith) hD) ?_) (by positivity))
  rw [div_le_div_iff₀ hD hden_pos]
  have hid : D * (4 * lam * ν) - lam * (4 * lam * ν - (lam + ν - D) ^ 2) =
      lam * (ν - (lam - D)) ^ 2 := by ring
  nlinarith [sq_nonneg (ν - (lam - D)), hid]

end ParametersAndFormula

/-! ### Scalar Gelbrich Inequality and Exact Univariate Gaussian $W_2^2$ Distance -/

section ScalarGelbrichAndWasserstein

private lemma enorm_sub_sq_eq_ofReal (x y : ℝ) :
    ‖x - y‖ₑ ^ 2 = ENNReal.ofReal ((x - y) ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private lemma edist_rpow_two_eq_enorm_sq (x y : ℝ) :
    edist x y ^ (2 : ℝ) = ‖x - y‖ₑ ^ 2 := by
  rw [eDist_eq_eNorm_sub, ENNReal.rpow_ofNat]

private lemma memLp_snd_of_coupling_enorm_sq_ne_top {μ ν : Measure ℝ} {ρ : Measure (ℝ × ℝ)}
    (hcoup : TauCeti.IsCoupling ρ μ ν) (hμ : MemLp id 2 μ)
    (hfin : ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ^ 2 ∂ρ ≠ ∞) :
    MemLp Prod.fst 2 ρ ∧ MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) 2 ρ ∧
      MemLp Prod.snd 2 ρ ∧ MemLp id 2 ν := by
  have hfst : MemLp Prod.fst 2 ρ := by
    change MemLp (id ∘ Prod.fst) 2 ρ
    rwa [← memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable,
      ← Measure.fst, hcoup.fst_eq]
  have hdiff : MemLp (fun z : ℝ × ℝ ↦ z.1 - z.2) 2 ρ := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top (by fun_prop)]
    simpa [ENNReal.rpow_ofNat] using hfin.lt_top
  have hsnd : MemLp Prod.snd 2 ρ := by
    have heq : (Prod.snd : ℝ × ℝ → ℝ) = fun z ↦ z.1 - (z.1 - z.2) := by ext z; ring
    exact heq ▸ hfst.sub hdiff
  have hν : MemLp id 2 ν := by
    rwa [← hcoup.snd_eq, Measure.snd,
      memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable]
  exact ⟨hfst, hdiff, hsnd, hν⟩

private lemma coupling_moments_and_quadratic {μ ν : Measure ℝ} {ρ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] (hcoup : TauCeti.IsCoupling ρ μ ν)
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (∫ z, (z.1 - z.2) ^ 2 ∂ρ =
      (∫ x, x ∂μ - ∫ y, y ∂ν) ^ 2 + Var[id; μ] + Var[id; ν] -
        2 * cov[Prod.fst, Prod.snd; ρ]) ∧
      (∀ t : ℝ, ∫ z, ((z.1 - ∫ x, x ∂μ) - t * (z.2 - ∫ y, y ∂ν)) ^ 2 ∂ρ =
        Var[id; μ] - 2 * t * cov[Prod.fst, Prod.snd; ρ] + t ^ 2 * Var[id; ν]) ∧
      cov[Prod.fst, Prod.snd; ρ] ^ 2 ≤ Var[id; μ] * Var[id; ν] ∧
      cov[Prod.fst, Prod.snd; ρ] ≤ √(Var[id; μ]) * √(Var[id; ν]) := by
  have hprob : IsProbabilityMeasure ρ :=
    ⟨by rw [← preimage_univ (f := Prod.fst), ← Measure.fst_apply MeasurableSet.univ,
      hcoup.fst_eq, measure_univ]⟩
  have hfst : MemLp Prod.fst 2 ρ := by
    change MemLp (id ∘ Prod.fst) 2 ρ
    rwa [← memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable,
      ← Measure.fst, hcoup.fst_eq]
  have hsnd : MemLp Prod.snd 2 ρ := by
    change MemLp (id ∘ Prod.snd) 2 ρ
    rwa [← memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable,
      ← Measure.snd, hcoup.snd_eq]
  have hm₁ : ∫ z, z.1 ∂ρ = ∫ x, x ∂μ := by
    rw [← hcoup.fst_eq, Measure.fst]
    exact (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
  have hm₂ : ∫ z, z.2 ∂ρ = ∫ y, y ∂ν := by
    rw [← hcoup.snd_eq, Measure.snd]
    exact (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm
  have hv₁ : Var[Prod.fst; ρ] = Var[id; μ] := by
    rw [← hcoup.fst_eq, Measure.fst, variance_map aemeasurable_id measurable_fst.aemeasurable]; rfl
  have hv₂ : Var[Prod.snd; ρ] = Var[id; ν] := by
    rw [← hcoup.snd_eq, Measure.snd, variance_map aemeasurable_id measurable_snd.aemeasurable]; rfl
  have hquad_t : ∀ t : ℝ,
      ∫ z, ((z.1 - ∫ x, x ∂μ) - t * (z.2 - ∫ y, y ∂ν)) ^ 2 ∂ρ =
        Var[id; μ] - 2 * t * cov[Prod.fst, Prod.snd; ρ] + t ^ 2 * Var[id; ν] := by
    intro t
    let W : ℝ × ℝ → ℝ := Prod.fst - t • Prod.snd
    have hW_mean : ∫ z, W z ∂ρ = ∫ x, x ∂μ - t * ∫ y, y ∂ν := by
      change ∫ z : ℝ × ℝ, z.1 - t * z.2 ∂ρ = _
      rw [integral_sub (hfst.integrable one_le_two) ((hsnd.integrable one_le_two).const_mul t),
        integral_const_mul, hm₁, hm₂]
    have hW_int : ∫ z, ((z.1 - ∫ x, x ∂μ) - t * (z.2 - ∫ y, y ∂ν)) ^ 2 ∂ρ = Var[W; ρ] := by
      rw [variance_eq_integral (by fun_prop : Measurable W).aemeasurable]
      congr 1 with z
      change _ = (z.1 - t * z.2 - ∫ w, W w ∂ρ) ^ 2
      rw [hW_mean]; ring
    rw [hW_int, ← covariance_self (by fun_prop : Measurable W).aemeasurable,
      covariance_sub_sub hfst (hsnd.const_smul t) hfst (hsnd.const_smul t),
      covariance_smul_left, covariance_smul_right, covariance_smul_left, covariance_smul_right,
      covariance_comm Prod.snd Prod.fst,
      covariance_self measurable_fst.aemeasurable, covariance_self measurable_snd.aemeasurable,
      hv₁, hv₂]
    ring
  have hmse : ∫ z, (z.1 - z.2) ^ 2 ∂ρ =
      (∫ x, x ∂μ - ∫ y, y ∂ν) ^ 2 + Var[id; μ] + Var[id; ν] -
        2 * cov[Prod.fst, Prod.snd; ρ] := by
    let D_rv : ℝ × ℝ → ℝ := fun z ↦ z.1 - z.2
    have hdiff : MemLp D_rv 2 ρ := hfst.sub hsnd
    have hmean : ∫ z, D_rv z ∂ρ = ∫ x, x ∂μ - ∫ y, y ∂ν := by
      change ∫ z : ℝ × ℝ, z.1 - z.2 ∂ρ = _
      rw [integral_sub (hfst.integrable one_le_two) (hsnd.integrable one_le_two), hm₁, hm₂]
    have hvar_eq : Var[D_rv; ρ] =
        ∫ z, ((z.1 - ∫ x, x ∂μ) - 1 * (z.2 - ∫ y, y ∂ν)) ^ 2 ∂ρ := by
      rw [variance_eq_integral (by fun_prop : Measurable D_rv).aemeasurable]
      congr 1 with z
      rw [hmean]; simp [D_rv]; ring
    have hsub := variance_eq_sub hdiff
    simp only [Pi.pow_apply, hmean] at hsub
    linarith [hquad_t 1]
  have hcs_sq : cov[Prod.fst, Prod.snd; ρ] ^ 2 ≤ Var[id; μ] * Var[id; ν] := by
    set c := cov[Prod.fst, Prod.snd; ρ]
    set v₁ := Var[id; μ]
    set v₂ := Var[id; ν]
    have hv₂_nn : 0 ≤ v₂ := variance_nonneg _ _
    have hquad_nn : ∀ t : ℝ, 0 ≤ v₁ - 2 * t * c + t ^ 2 * v₂ := fun t ↦ by
      rw [← hquad_t t]; exact integral_nonneg fun _ ↦ sq_nonneg _
    rcases hv₂_nn.eq_or_lt with hv₂0 | hv₂_pos
    · have hc0 : c = 0 := by
        by_contra hne
        have hbad := hquad_nn ((v₁ + 1) / (2 * c))
        rw [← hv₂0, mul_zero, add_zero] at hbad
        have hsimp : (v₁ + 1) / (2 * c) * c = (v₁ + 1) / 2 := by field_simp [hne]
        linarith
      rw [hc0, ← hv₂0]; norm_num
    · have hopt := hquad_nn (c / v₂)
      have hsimp : v₁ - 2 * (c / v₂) * c + (c / v₂) ^ 2 * v₂ = v₁ - c ^ 2 / v₂ := by
        field_simp [hv₂_pos.ne']; ring
      rwa [hsimp, sub_nonneg, div_le_iff₀ hv₂_pos] at hopt
  have hcs : cov[Prod.fst, Prod.snd; ρ] ≤ √(Var[id; μ]) * √(Var[id; ν]) := by
    have hsq_eq : (√(Var[id; μ]) * √(Var[id; ν])) ^ 2 = Var[id; μ] * Var[id; ν] := by
      rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)]
    exact (abs_le_of_sq_le_sq' (hsq_eq ▸ hcs_sq) (by positivity)).2
  exact ⟨hmse, hquad_t, hcs_sq, hcs⟩

private lemma gelbrich_le_wassersteinEDist_sq_real {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hfin : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) ≠ ∞) :
    MemLp id 2 ν ∧
      ENNReal.ofReal (((∫ x, x ∂μ) - ∫ y, y ∂ν) ^ 2 + (√(Var[id; μ]) - √(Var[id; ν])) ^ 2) ≤
        TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
  have hd : Measurable fun z : ℝ × ℝ ↦ edist z.1 z.2 := measurable_edist
  rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    TauCeti.wassersteinEDist_rpow_eq_transportCost hd two_ne_zero ENNReal.ofNat_ne_top,
    TauCeti.transportCost_def] at hfin ⊢
  simp only [ENNReal.toReal_ofNat] at hfin ⊢
  have hex : ∃ ρ, TauCeti.IsCoupling ρ μ ν ∧ ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂ρ < ∞ := by
    by_contra hall; push Not at hall
    exact hfin (iInf_eq_top.mpr fun ρ ↦ iInf_eq_top.mpr fun hρ ↦ top_unique (hall ρ hρ))
  obtain ⟨ρ₀, hρ₀, hρ₀_lt⟩ := hex
  have hν : MemLp id 2 ν := (memLp_snd_of_coupling_enorm_sq_ne_top hρ₀ hμ (by
    simp_rw [← edist_rpow_two_eq_enorm_sq]; exact hρ₀_lt.ne)).2.2.2
  refine ⟨hν, le_iInf₂ fun ρ hρ ↦ ?_⟩
  by_cases hlt : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂ρ = ∞
  · rw [hlt]; exact le_top
  · simp_rw [edist_rpow_two_eq_enorm_sq, enorm_sub_sq_eq_ofReal]
    obtain ⟨_, hdiff, _, _⟩ := memLp_snd_of_coupling_enorm_sq_ne_top hρ hμ (by
      simp_rw [← edist_rpow_two_eq_enorm_sq]; exact hlt)
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff.integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hmse, _, _, hcs⟩ := coupling_moments_and_quadratic hρ hμ hν
    have hu : √(Var[id; μ]) ^ 2 = Var[id; μ] := Real.sq_sqrt (variance_nonneg _ _)
    have hw : √(Var[id; ν]) ^ 2 = Var[id; ν] := Real.sq_sqrt (variance_nonneg _ _)
    linarith

/-- **Closed-form squared quadratic Wasserstein distance between univariate real Gaussian laws**:
for all `m₁ m₂ : ℝ` and `v₁ v₂ : ℝ≥0`,
`TauCeti.wassersteinEDist 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ^ (2 : ℝ) =
  ENNReal.ofReal ((m₁ - m₂) ^ 2 + (√v₁ - √v₂) ^ 2)`. -/
theorem wassersteinEDist_gaussianReal_sq (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    TauCeti.wassersteinEDist 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ^ (2 : ℝ) =
      ENNReal.ofReal ((m₁ - m₂) ^ 2 + (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2) := by
  have hd : Measurable fun z : ℝ × ℝ ↦ edist z.1 z.2 := measurable_edist
  have hub : TauCeti.wassersteinEDist 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((m₁ - m₂) ^ 2 + (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2) := by
    let φ : ℝ → ℝ × ℝ := fun z ↦ (m₁ + √(v₁ : ℝ) * z, m₂ + √(v₂ : ℝ) * z)
    have hφ : Measurable φ := by fun_prop
    let ρ : Measure (ℝ × ℝ) := (gaussianReal 0 1).map φ
    have hlaw_id : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hmap_aff : ∀ (m : ℝ) (v : ℝ≥0),
        (gaussianReal 0 1).map (fun z : ℝ ↦ m + √(v : ℝ) * z) = gaussianReal m v := fun m v ↦ by
      have h1 := gaussianReal_const_add (gaussianReal_const_mul hlaw_id (√(v : ℝ))) m
      have hm : √(v : ℝ) * 0 + m = m := by ring
      have hv : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) * 1 = v := by
        ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
      simpa [hm, hv] using h1.map_eq
    have hcoup : TauCeti.IsCoupling ρ (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst hφ]; exact hmap_aff m₁ v₁,
       by rw [Measure.snd, Measure.map_map measurable_snd hφ]; exact hmap_aff m₂ v₂⟩
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
      TauCeti.wassersteinEDist_rpow_eq_transportCost hd two_ne_zero ENNReal.ofNat_ne_top]
    refine (TauCeti.transportCost_le_lintegral hcoup _).trans_eq ?_
    simp only [ENNReal.toReal_ofNat]
    rw [lintegral_map (by fun_prop) hφ]
    have hcongr : ∀ z : ℝ, edist (φ z).1 (φ z).2 ^ (2 : ℝ) =
        ENNReal.ofReal (((m₁ - m₂) + (√(v₁ : ℝ) - √(v₂ : ℝ)) * z) ^ 2) := fun z ↦ by
      rw [edist_rpow_two_eq_enorm_sq, enorm_sub_sq_eq_ofReal]
      congr 1; dsimp [φ]; ring
    rw [lintegral_congr hcongr]
    have hint_z : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable one_le_two
    have hint_z2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    have hexp : (fun z : ℝ ↦ ((m₁ - m₂) + (√(v₁ : ℝ) - √(v₂ : ℝ)) * z) ^ 2) =
        fun z ↦ ((m₁ - m₂) ^ 2 + 2 * (m₁ - m₂) * (√(v₁ : ℝ) - √(v₂ : ℝ)) * z) +
          (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2 * z ^ 2 := by ext z; ring
    have hint_all : Integrable (fun z : ℝ ↦ ((m₁ - m₂) + (√(v₁ : ℝ) - √(v₂ : ℝ)) * z) ^ 2)
        (gaussianReal 0 1) := by
      rw [hexp]
      exact ((integrable_const _).add (hint_z.const_mul _)).add (hint_z2.const_mul _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_all (ae_of_all _ fun _ ↦ sq_nonneg _), hexp]
    congr 1
    have hi1 : Integrable
        (fun z : ℝ ↦ (m₁ - m₂) ^ 2 + 2 * (m₁ - m₂) * (√(v₁ : ℝ) - √(v₂ : ℝ)) * z)
        (gaussianReal 0 1) := (integrable_const _).add (hint_z.const_mul _)
    have hi2 : Integrable (fun z : ℝ ↦ (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2 * z ^ 2) (gaussianReal 0 1) :=
      hint_z2.const_mul _
    have hi0 : Integrable (fun z : ℝ ↦ 2 * (m₁ - m₂) * (√(v₁ : ℝ) - √(v₂ : ℝ)) * z)
        (gaussianReal 0 1) := hint_z.const_mul _
    rw [integral_add hi1 hi2, integral_add (integrable_const _) hi0,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul,
      integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal, NNReal.coe_one]
    ring
  refine le_antisymm hub ?_
  have hfin : TauCeti.wassersteinEDist 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ^ (2 : ℝ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hub
  obtain ⟨_, hlb⟩ := gelbrich_le_wassersteinEDist_sq_real (memLp_id_gaussianReal 2) hfin
  simpa [integral_id_gaussianReal, variance_id_gaussianReal] using hlb

end ScalarGelbrichAndWasserstein

/-! ### Linear Gaussian Markov Channel and Jointly Gaussian Attainment -/

section LinearGaussianChannel

/-- Affine univariate Gaussian Markov kernel
$\kappa(x) = \mathcal{N}(m_X + a (x - m_X), v_0)$ constructed as the pushforward of
`Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v₀)` along `(x, z) ↦ mX + a * (x - mX) + z`. -/
noncomputable def linearGaussianKernel (mX a : ℝ) (v₀ : ℝ≥0) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v₀)).map fun p : ℝ × ℝ ↦ mX + a * (p.1 - mX) + p.2

/-- Definitional unfolding of `PaperLib.InformationTheory.linearGaussianKernel`. -/
theorem linearGaussianKernel_def (mX a : ℝ) (v₀ : ℝ≥0) :
    linearGaussianKernel mX a v₀ =
      (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v₀)).map
        fun p : ℝ × ℝ ↦ mX + a * (p.1 - mX) + p.2 := by rfl

/-- `linearGaussianKernel mX a v₀` is a Markov kernel for all parameters `mX, a, v₀`. -/
instance instIsMarkovKernelScalarLinearGaussianKernel (mX a : ℝ) (v₀ : ℝ≥0) :
    IsMarkovKernel (linearGaussianKernel mX a v₀) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Fiberwise evaluation of `linearGaussianKernel`: at each `x : ℝ`, the conditional distribution
is `gaussianReal (mX + a * (x - mX)) v₀`. -/
@[simp, grind =]
theorem linearGaussianKernel_apply (mX a : ℝ) (v₀ : ℝ≥0) (x : ℝ) :
    linearGaussianKernel mX a v₀ x = gaussianReal (mX + a * (x - mX)) v₀ := by
  have hm : Measurable fun p : ℝ × ℝ ↦ mX + a * (p.1 - mX) + p.2 := by fun_prop
  rw [linearGaussianKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  have hfun : ((fun p : ℝ × ℝ ↦ mX + a * (p.1 - mX) + p.2) ∘ Prod.mk x) =
      ((mX + a * (x - mX)) + ·) := by ext z; simp
  rw [hfun, gaussianReal_map_const_add, zero_add]

private lemma compProd_linearGaussianKernel_eq_map (mX a : ℝ) (lam v₀ : ℝ≥0) :
    gaussianReal mX lam ⊗ₘ linearGaussianKernel mX a v₀ =
      ((gaussianReal mX lam).prod (gaussianReal 0 v₀)).map
        fun p : ℝ × ℝ ↦ (p.1, mX + a * (p.1 - mX) + p.2) := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, mX + a * (p.1 - mX) + p.2)
  have hΦ : Measurable Φ := by fun_prop
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs)]
  congr 1 with x
  have hshift : Measurable fun z : ℝ ↦ (mX + a * (x - mX)) + z := by fun_prop
  rw [linearGaussianKernel_apply, ← zero_add (mX + a * (x - mX)), ← gaussianReal_map_const_add,
    Measure.map_apply hshift (measurable_prodMk_left hs)]
  rfl

/-- Composing a univariate Gaussian source `gaussianReal mX lam` with `linearGaussianKernel mX a v₀`
yields a jointly Gaussian measure on `ℝ × ℝ`. -/
theorem isGaussian_compProd_linearGaussianKernel (mX a : ℝ) (lam v₀ : ℝ≥0) :
    IsGaussian (gaussianReal mX lam ⊗ₘ linearGaussianKernel mX a v₀) := by
  rw [compProd_linearGaussianKernel_eq_map]
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  let c : ℝ × ℝ := (0, mX - a * mX)
  have haff : (fun p : ℝ × ℝ ↦ (p.1, mX + a * (p.1 - mX) + p.2)) =
      (fun w : ℝ × ℝ ↦ w + c) ∘ L := by ext p <;> simp [L, c]; ring
  rw [haff, ← Measure.map_map (by fun_prop) L.measurable]
  infer_instance

private lemma map_affine_prod_gaussianReal (mX c₀ c₁ c₂ : ℝ) (lam v₀ : ℝ≥0) :
    ((gaussianReal mX lam).prod (gaussianReal 0 v₀)).map
        (fun p : ℝ × ℝ ↦ c₀ + c₁ * (p.1 - mX) + c₂ * p.2) =
      gaussianReal c₀ (NNReal.mk (c₁ ^ 2) (sq_nonneg c₁) * lam +
        NNReal.mk (c₂ ^ 2) (sq_nonneg c₂) * v₀) := by
  let P : Measure (ℝ × ℝ) := (gaussianReal mX lam).prod (gaussianReal 0 v₀)
  have hind₀ : IndepFun Prod.fst Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [P, show (fun p : ℝ × ℝ ↦ (p.1, p.2)) = id from funext Prod.eta]
  let f₁ : ℝ → ℝ := fun x ↦ c₀ + c₁ * (x - mX)
  let f₂ : ℝ → ℝ := fun z ↦ c₂ * z
  have hind : IndepFun (f₁ ∘ Prod.fst) (f₂ ∘ Prod.snd) P :=
    hind₀.comp (by dsimp [f₁]; fun_prop) (by dsimp [f₂]; fun_prop)
  have hX₀ : HasLaw Prod.fst (gaussianReal mX lam) P := ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hZ₀ : HasLaw Prod.snd (gaussianReal 0 v₀) P := ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have h₁ : HasLaw (f₁ ∘ Prod.fst)
      (gaussianReal c₀ (NNReal.mk (c₁ ^ 2) (sq_nonneg c₁) * lam)) P := by
    have h := gaussianReal_const_add (gaussianReal_const_mul (gaussianReal_sub_const hX₀ mX) c₁) c₀
    rwa [show c₁ * (mX - mX) + c₀ = c₀ by ring] at h
  have h₂ : HasLaw (f₂ ∘ Prod.snd) (gaussianReal 0 (NNReal.mk (c₂ ^ 2) (sq_nonneg c₂) * v₀)) P := by
    have h := gaussianReal_const_mul hZ₀ c₂; rwa [mul_zero] at h
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind h₁ h₂
  rwa [add_zero] at hsum

private lemma comp_linearGaussianKernel_gaussianReal (mX a : ℝ) (lam v₀ : ℝ≥0) :
    linearGaussianKernel mX a v₀ ∘ₘ gaussianReal mX lam =
      gaussianReal mX (NNReal.mk (a ^ 2) (sq_nonneg a) * lam + v₀) := by
  rw [← Measure.snd_compProd, compProd_linearGaussianKernel_eq_map, Measure.snd,
    Measure.map_map measurable_snd (by fun_prop)]
  have hfun : (Prod.snd ∘ fun p : ℝ × ℝ ↦ (p.1, mX + a * (p.1 - mX) + p.2)) =
      fun p : ℝ × ℝ ↦ mX + a * (p.1 - mX) + 1 * p.2 := by ext p; simp
  have hv : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) * v₀ = v₀ := by ext; simp
  rw [hfun, map_affine_prod_gaussianReal mX mX a 1 lam v₀, hv]

private lemma lintegral_enorm_sub_sq_compProd_linearGaussianKernel (mX a : ℝ) (lam v₀ : ℝ≥0) :
    ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ^ 2 ∂(gaussianReal mX lam ⊗ₘ linearGaussianKernel mX a v₀) =
      ENNReal.ofReal ((1 - a) ^ 2 * (lam : ℝ) + v₀) := by
  let P : Measure (ℝ × ℝ) := (gaussianReal mX lam).prod (gaussianReal 0 v₀)
  set w : ℝ≥0 := NNReal.mk ((1 - a) ^ 2) (sq_nonneg (1 - a)) * lam +
    NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg (-1)) * v₀
  have hmap_err : P.map (fun p : ℝ × ℝ ↦ p.1 - (mX + a * (p.1 - mX) + p.2)) =
      gaussianReal 0 w := by
    rw [show (fun p : ℝ × ℝ ↦ p.1 - (mX + a * (p.1 - mX) + p.2)) =
      fun p : ℝ × ℝ ↦ 0 + (1 - a) * (p.1 - mX) + (-1) * p.2 by ext p; ring]
    exact map_affine_prod_gaussianReal mX 0 (1 - a) (-1) lam v₀
  rw [compProd_linearGaussianKernel_eq_map, lintegral_map (by fun_prop) (by fun_prop)]
  change ∫⁻ p : ℝ × ℝ, ‖p.1 - (mX + a * (p.1 - mX) + p.2)‖ₑ ^ 2 ∂P = _
  rw [show (∫⁻ p : ℝ × ℝ, ‖p.1 - (mX + a * (p.1 - mX) + p.2)‖ₑ ^ 2 ∂P) =
      ∫⁻ u : ℝ, ‖u‖ₑ ^ 2 ∂(gaussianReal 0 w) by
    rw [← hmap_err, lintegral_map (by fun_prop) (by fun_prop)]]
  have hcongr : ∀ u : ℝ, ‖u‖ₑ ^ 2 = ENNReal.ofReal (u ^ 2) :=
    fun u ↦ by simpa using enorm_sub_sq_eq_ofReal u 0
  have hint_sq : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 w) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [lintegral_congr hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
    TauCeti.Probability.integral_sq_gaussianReal]
  simp [w]

private lemma mutualInfo_compProd_linearGaussianKernel_pos (mX a : ℝ) (lam : ℝ≥0) {v₀ : ℝ≥0}
    (hv₀ : v₀ ≠ 0) :
    mutualInfo (gaussianReal mX lam ⊗ₘ linearGaussianKernel mX a v₀) =
      ENNReal.ofReal (2⁻¹ * Real.log ((a ^ 2 * (lam : ℝ) + v₀) / v₀)) := by
  set ν_nn : ℝ≥0 := NNReal.mk (a ^ 2) (sq_nonneg a) * lam + v₀
  have hν_ne : ν_nn ≠ 0 := fun h0 ↦ hv₀ (le_antisymm (h0 ▸ le_add_left le_rfl) zero_le)
  rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd,
    comp_linearGaussianKernel_gaussianReal, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
  let g : ℝ → ℝ := fun x ↦
    2⁻¹ * (Real.log ((ν_nn : ℝ) / v₀) + ((v₀ : ℝ) + (a * (x - mX)) ^ 2) / ν_nn - 1)
  have hfiber : ∀ x : ℝ,
      klDiv (linearGaussianKernel mX a v₀ x) (Kernel.const ℝ (gaussianReal mX ν_nn) x) =
        ENNReal.ofReal (g x) := fun x ↦ by
    rw [linearGaussianKernel_apply, Kernel.const_apply, klDiv_gaussianReal _ _ hv₀ hν_ne]
    congr 1; dsimp [g]; ring
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
    have htr := toReal_klDiv_gaussianReal (mX + a * (x - mX)) mX hv₀ hν_ne
    rw [show (mX + a * (x - mX)) - mX = a * (x - mX) by ring] at htr
    have hnn := ENNReal.toReal_nonneg (a :=
      klDiv (gaussianReal (mX + a * (x - mX)) v₀) (gaussianReal mX ν_nn))
    rw [htr] at hnn; dsimp [g]; linarith
  have hint_sq : Integrable (fun x : ℝ ↦ (x - mX) ^ 2) (gaussianReal mX lam) :=
    integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) mX
  have hexp : g = fun x ↦ 2⁻¹ * (Real.log ((ν_nn : ℝ) / v₀) - 1 + (v₀ : ℝ) / ν_nn) +
      (2⁻¹ * a ^ 2 / ν_nn) * (x - mX) ^ 2 := by ext x; dsimp [g]; ring
  have hint_g : Integrable g (gaussianReal mX lam) := by
    rw [hexp]; exact (integrable_const _).add (hint_sq.const_mul _)
  rw [lintegral_congr hfiber, ← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hg_nn)]
  congr 1; rw [hexp]
  rw [integral_add (integrable_const _) (hint_sq.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) mX,
    variance_id_gaussianReal, integral_id_gaussianReal]
  have hν_pos : (0 : ℝ) < ν_nn := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hν_ne)
  have hν_coe : (ν_nn : ℝ) = a ^ 2 * (lam : ℝ) + v₀ := by simp [ν_nn]
  rw [hν_coe] at hν_pos ⊢
  field_simp [hν_pos.ne']; ring

/-- **Jointly Gaussian attainment of the scalar Gaussian RDPF**: for every univariate Gaussian
source `gaussianReal mX lam` and budgets `0 ≤ D`, `0 ≤ P`, there exists a Markov kernel `κ`
inducing a jointly Gaussian pair `gaussianReal mX lam ⊗ₘ κ` on `ℝ × ℝ` with target marginal
`gaussianReal mX ⟨scalarGaussianOptVar D P lam, _⟩`, expected squared distortion at most `D`,
squared $W_2$ perception at most `P`, and mutual information equal to
`scalarGaussianRdpfFormula D P lam`. -/
theorem exists_jointlyGaussian_achieving_rdpf_gaussianReal (mX : ℝ) {lam : ℝ≥0} {D P : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧
      IsGaussian (gaussianReal mX lam ⊗ₘ κ) ∧
      κ ∘ₘ gaussianReal mX lam =
        gaussianReal mX (NNReal.mk (scalarGaussianOptVar D P lam) scalarGaussianOptVar_nonneg) ∧
      ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ^ 2 ∂(gaussianReal mX lam ⊗ₘ κ) ≤ ENNReal.ofReal D ∧
      TauCeti.wassersteinEDist 2 (gaussianReal mX lam) (κ ∘ₘ gaussianReal mX lam) ^ (2 : ℝ) ≤
        ENNReal.ofReal P ∧
      mutualInfo (gaussianReal mX lam ⊗ₘ κ) = scalarGaussianRdpfFormula D P lam := by
  have hlam_nn : 0 ≤ (lam : ℝ) := NNReal.coe_nonneg lam
  by_cases hdmax : scalarGaussianDMax P lam ≤ D
  · let ν_nn : ℝ≥0 := NNReal.mk (scalarGaussianOptVar D P lam) scalarGaussianOptVar_nonneg
    have hν_eq : (ν_nn : ℝ) = (max (√(lam : ℝ) - √P) 0) ^ 2 := by
      change scalarGaussianOptVar D P lam = _; rw [scalarGaussianOptVar_def]
      split_ifs with hrd
      · have hDl : D = lam := le_antisymm hrd.1 ((le_scalarGaussianDMax P lam).trans hdmax)
        have hle : √(lam : ℝ) - √P ≤ 0 := by rw [hDl] at hrd; simpa using hrd.2
        rw [hDl, sub_self, max_eq_right hle]; ring
      · rfl
    refine ⟨linearGaussianKernel mX 0 ν_nn, inferInstance,
      isGaussian_compProd_linearGaussianKernel mX 0 lam ν_nn, ?_, ?_, ?_, ?_⟩
    · rw [comp_linearGaussianKernel_gaussianReal]; congr 1; ext; simp [ν_nn]
    · rw [lintegral_enorm_sub_sq_compProd_linearGaussianKernel]
      exact ENNReal.ofReal_le_ofReal (by rw [hν_eq]; simpa [scalarGaussianDMax_def] using hdmax)
    · rw [comp_linearGaussianKernel_gaussianReal, wassersteinEDist_gaussianReal_sq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hν_simp : ((NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) * lam + ν_nn : ℝ≥0) : ℝ) =
          (max (√(lam : ℝ) - √P) 0) ^ 2 := by simp [hν_eq]
      rw [hν_simp, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (le_max_right _ _)]
      by_cases hlt : √P < √(lam : ℝ)
      · rw [max_eq_left (sub_pos.mpr hlt).le, sub_sub_cancel, Real.sq_sqrt hP]
      · push Not at hlt; rw [max_eq_right (sub_nonpos.mpr hlt), sub_zero]
        exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt 2).trans_eq (Real.sq_sqrt hP)
    · rw [scalarGaussianRdpfFormula_of_ge_dMax hdmax]
      have hconst : linearGaussianKernel mX 0 ν_nn = Kernel.const ℝ (gaussianReal mX ν_nn) := by
        ext x : 1; simp
      rw [hconst, Measure.compProd_const, mutualInfo_prod]
  · push Not at hdmax
    have hlam_pos : 0 < (lam : ℝ) := lam_pos_of_lt_dMax hD hlam_nn hdmax
    have hlam_ne : lam ≠ 0 := by exact_mod_cast hlam_pos.ne'
    rcases hD.eq_or_lt with rfl | hD_pos
    · refine ⟨linearGaussianKernel mX 1 0, inferInstance,
        isGaussian_compProd_linearGaussianKernel mX 1 lam 0, ?_, ?_, ?_, ?_⟩
      · rw [comp_linearGaussianKernel_gaussianReal]; congr 1; ext
        have hrd0 : (0 : ℝ) ≤ lam ∧ √(lam : ℝ) - √((lam : ℝ) - 0) ≤ √P :=
          ⟨hlam_nn, by simp [Real.sqrt_nonneg P]⟩
        simp [scalarGaussianOptVar_def, hrd0]
      · rw [lintegral_enorm_sub_sq_compProd_linearGaussianKernel]; simp
      · rw [comp_linearGaussianKernel_gaussianReal, wassersteinEDist_gaussianReal_sq]; simp
      · rw [scalarGaussianRdpfFormula_zero_left hlam_pos]
        have hsnd : (gaussianReal mX lam ⊗ₘ linearGaussianKernel mX 1 0).snd =
            gaussianReal mX lam := by
          rw [Measure.snd_compProd, comp_linearGaussianKernel_gaussianReal]; congr 1; ext; simp
        rw [mutualInfo_def, Measure.fst_compProd, hsnd, ← Measure.compProd_const,
          TauCeti.klDiv_compProd_right]
        have htop : ∀ x : ℝ,
            klDiv (linearGaussianKernel mX 1 0 x)
              (Kernel.const ℝ (gaussianReal mX lam) x) = ∞ := fun x ↦ by
          rw [linearGaussianKernel_apply, Kernel.const_apply]
          exact klDiv_gaussianReal_zero_left _ _ hlam_ne
        rw [lintegral_congr htop, lintegral_const, measure_univ, mul_one]
    · obtain ⟨hν_pos, _, hden_pos, hperc_le⟩ :=
        optVar_pos_and_denom_pos hD_pos hP hlam_nn hdmax
      set ν := scalarGaussianOptVar D P lam
      let a : ℝ := ((lam : ℝ) + ν - D) / (2 * (lam : ℝ))
      have hσ_eq : ν - a ^ 2 * (lam : ℝ) =
          (4 * (lam : ℝ) * ν - ((lam : ℝ) + ν - D) ^ 2) / (4 * (lam : ℝ)) := by
        dsimp [a]; field_simp [hlam_pos.ne']; ring
      have hσ_pos : 0 < ν - a ^ 2 * (lam : ℝ) := by
        rw [hσ_eq]; exact div_pos hden_pos (by positivity)
      let v₀ : ℝ≥0 := NNReal.mk (ν - a ^ 2 * (lam : ℝ)) hσ_pos.le
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
        hσ_pos.ne' (by simpa [v₀] using congrArg NNReal.toReal h0)
      have hsum_var : NNReal.mk (a ^ 2) (sq_nonneg a) * lam + v₀ =
          NNReal.mk ν scalarGaussianOptVar_nonneg := by ext; simp [v₀]
      refine ⟨linearGaussianKernel mX a v₀, inferInstance,
        isGaussian_compProd_linearGaussianKernel mX a lam v₀, ?_, ?_, ?_, ?_⟩
      · rw [comp_linearGaussianKernel_gaussianReal, hsum_var]
      · rw [lintegral_enorm_sub_sq_compProd_linearGaussianKernel]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        change (1 - a) ^ 2 * (lam : ℝ) + (ν - a ^ 2 * (lam : ℝ)) = D
        dsimp [a]; field_simp [hlam_pos.ne']; ring
      · rw [comp_linearGaussianKernel_gaussianReal, hsum_var, wassersteinEDist_gaussianReal_sq]
        exact ENNReal.ofReal_le_ofReal (by simpa using hperc_le)
      · rw [mutualInfo_compProd_linearGaussianKernel_pos mX a lam hv₀_ne,
          scalarGaussianRdpfFormula_eq_unified hD_pos hP hlam_nn hdmax]
        congr 3
        have hnum : a ^ 2 * (lam : ℝ) + (v₀ : ℝ) = ν := by simp [v₀]
        have hv₀_coe : (v₀ : ℝ) = ν - a ^ 2 * (lam : ℝ) := rfl
        rw [hnum, hv₀_coe, hσ_eq]
        field_simp [hlam_pos.ne', hden_pos.ne']; ring

end LinearGaussianChannel

/-! ### Converse via Conditional Relative-Entropy Projection and Exact RDPF Identity -/

section ConverseAndMainTheorem

private lemma eq_dirac_of_ae_eq_const {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    (h : ∀ᵐ x ∂μ, x = c) : μ = gaussianReal c 0 := by
  have hid : μ = μ.map (fun _ : ℝ ↦ c) := Measure.map_id.symm.trans (Measure.map_congr h)
  rw [hid, Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]

private lemma scalarGaussianRdpfFormula_le_rdpf (mX : ℝ) {lam : ℝ≥0} {D P : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) :
    scalarGaussianRdpfFormula D P lam ≤
      rdpf (gaussianReal mX lam) (fun x y : ℝ ↦ ‖x - y‖ₑ ^ 2)
        (fun μ ν : Measure ℝ ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ))
        (ENNReal.ofReal D) (ENNReal.ofReal P) := by
  have hlam_nn : 0 ≤ (lam : ℝ) := NNReal.coe_nonneg lam
  refine le_rdpf_iff.mpr fun κ _ hdist hperc ↦ ?_
  dsimp only [Function.uncurry] at hdist
  set P_X : Measure ℝ := gaussianReal mX lam
  set ρ : Measure (ℝ × ℝ) := P_X ⊗ₘ κ
  set P_Y : Measure ℝ := κ ∘ₘ P_X
  by_cases hdmax : scalarGaussianDMax P lam ≤ D
  · rw [scalarGaussianRdpfFormula_of_ge_dMax hdmax]; exact zero_le
  push Not at hdmax
  have hlam_pos : 0 < (lam : ℝ) := lam_pos_of_lt_dMax hD hlam_nn hdmax
  have hlam_ne : lam ≠ 0 := by exact_mod_cast hlam_pos.ne'
  rcases hD.eq_or_lt with rfl | hD_pos
  · rw [scalarGaussianRdpfFormula_zero_left hlam_pos]
    have hzero : ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ^ 2 ∂ρ = 0 :=
      nonpos_iff_eq_zero.mp (by simpa using hdist)
    have hae_eq : ∀ᵐ z ∂ρ, z.1 = z.2 := by
      filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).mp hzero] with z hz
      rw [pow_two] at hz
      rcases mul_eq_zero.mp hz with h0 | h0 <;> exact sub_eq_zero.mp (eNorm_eq_zero.mp h0)
    have hPY_eq : P_Y = P_X := by
      calc P_Y = ρ.map Prod.snd := (Measure.snd_compProd P_X κ).symm
        _ = ρ.map Prod.fst := Measure.map_congr (hae_eq.mono fun _ h ↦ h.symm)
        _ = P_X := Measure.fst_compProd P_X κ
    have hfib_dirac : ∀ᵐ x ∂P_X, κ x = gaussianReal x 0 := by
      filter_upwards [Measure.ae_ae_of_ae_compProd hae_eq] with x hx
      exact eq_dirac_of_ae_eq_const (hx.mono fun _ h ↦ h.symm)
    have hmi : mutualInfo ρ = ∞ := by
      rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd,
        show κ ∘ₘ P_X = P_Y from rfl, hPY_eq, ← Measure.compProd_const,
        TauCeti.klDiv_compProd_right]
      have hae_top : ∀ᵐ x ∂P_X, klDiv (κ x) (Kernel.const ℝ P_X x) = ∞ := by
        filter_upwards [hfib_dirac] with x hx
        rw [hx, Kernel.const_apply]
        exact klDiv_gaussianReal_zero_left x mX hlam_ne
      rw [lintegral_congr_ae hae_top, lintegral_const, measure_univ, mul_one]
    rw [hmi]
  · by_cases hI_top : mutualInfo ρ = ∞
    · rw [hI_top]; exact le_top
    have hcoup : TauCeti.IsCoupling ρ P_X P_Y := TauCeti.isCoupling_compProd P_X κ
    have hdist_fin : ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ^ 2 ∂ρ ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist
    have hperc_fin : TauCeti.wassersteinEDist 2 P_X P_Y ^ (2 : ℝ) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hperc
    obtain ⟨hfst_lp, hdiff_lp, hsnd_lp, hPY_lp⟩ :=
      memLp_snd_of_coupling_enorm_sq_ne_top hcoup (memLp_id_gaussianReal 2) hdist_fin
    obtain ⟨_, hgelb⟩ :=
      gelbrich_le_wassersteinEDist_sq_real (memLp_id_gaussianReal 2) hperc_fin
    obtain ⟨hmse_eq, hquad_t, hcs_sq, _⟩ :=
      coupling_moments_and_quadratic hcoup (memLp_id_gaussianReal 2) hPY_lp
    set mY := ∫ y, y ∂P_Y
    set ν := Var[id; P_Y]
    set c := cov[Prod.fst, Prod.snd; ρ]
    have hPX_mean : ∫ x, x ∂P_X = mX := integral_id_gaussianReal
    have hPX_var : Var[id; P_X] = (lam : ℝ) := variance_id_gaussianReal
    rw [hPX_mean] at hgelb hmse_eq hquad_t
    rw [hPX_var] at hgelb hmse_eq hquad_t hcs_sq
    have hmse_le : (mX - mY) ^ 2 + (lam : ℝ) + ν - 2 * c ≤ D := by
      have hl : ENNReal.ofReal (∫ z, (z.1 - z.2) ^ 2 ∂ρ) ≤ ENNReal.ofReal D := by
        rw [ofReal_integral_eq_lintegral_ofReal hdiff_lp.integrable_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _)]
        simpa [enorm_sub_sq_eq_ofReal] using hdist
      linarith [(ENNReal.ofReal_le_ofReal_iff hD).mp hl]
    have hgelb_le : (mX - mY) ^ 2 + (√(lam : ℝ) - √ν) ^ 2 ≤ P :=
      (ENNReal.ofReal_le_ofReal_iff hP).mp (hgelb.trans hperc)
    have hν_nn : 0 ≤ ν := variance_nonneg _ _
    have hν_ge_min : (max (√(lam : ℝ) - √P) 0) ^ 2 ≤ ν := by
      have hsq : (√(lam : ℝ) - √ν) ^ 2 ≤ (√P) ^ 2 := by
        rw [Real.sq_sqrt hP]; linarith [sq_nonneg (mX - mY)]
      have hle_sqrt : √(lam : ℝ) - √ν ≤ √P :=
        (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg P)).2
      have hmax_le : max (√(lam : ℝ) - √P) 0 ≤ √ν :=
        max_le (by linarith) (Real.sqrt_nonneg ν)
      exact (pow_le_pow_left₀ (le_max_right _ _) hmax_le 2).trans_eq (Real.sq_sqrt hν_nn)
    have hc_lower : (lam : ℝ) + ν - D ≤ 2 * c := by linarith [sq_nonneg (mX - mY)]
    have hc_pos : 0 < c := by rw [scalarGaussianDMax_def] at hdmax; linarith
    have hν_pos : 0 < ν := by
      rcases hν_nn.eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero] at hcs_sq; nlinarith
      · exact hpos
    -- Disintegrate `ρ' = ρ.map Prod.swap` along `P_Y`
    set ρ' : Measure (ℝ × ℝ) := ρ.map Prod.swap
    have hcoup' : TauCeti.IsCoupling ρ' P_Y P_X :=
      ⟨by rw [Measure.fst_map_swap, hcoup.snd_eq], by rw [Measure.snd_map_swap, hcoup.fst_eq]⟩
    let η : Kernel ℝ ℝ := ρ'.condKernel
    have hdisint : P_Y ⊗ₘ η = ρ' := hcoup'.compProd_condKernel
    have hmi_eq : mutualInfo ρ = ∫⁻ y, klDiv (η y) (Kernel.const ℝ P_X y) ∂P_Y := by
      rw [← mutualInfo_swap ρ, show ρ.map Prod.swap = ρ' from rfl, mutualInfo_def,
        hcoup'.fst_eq, hcoup'.snd_eq, ← Measure.compProd_const, ← hdisint,
        TauCeti.klDiv_compProd_right]
    have hkl_meas : Measurable fun y ↦ klDiv (η y) (Kernel.const ℝ P_X y) :=
      Kernel.measurable_klDiv η (Kernel.const ℝ P_X)
    have hkl_fin_ae : ∀ᵐ y ∂P_Y, klDiv (η y) P_X < ∞ := by
      simpa using ae_lt_top hkl_meas (hmi_eq ▸ hI_top)
    have hint_sq_ρ' : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (P_Y ⊗ₘ η) := by
      rw [hdisint]
      have h1 : Integrable (id ^ 2 : ℝ → ℝ) P_X := (memLp_id_gaussianReal 2).integrable_sq
      rwa [← hcoup'.snd_eq, Measure.snd,
        integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable] at h1
    have hae_lp : ∀ᵐ y ∂P_Y, MemLp id 2 (η y) := by
      filter_upwards [((Measure.integrable_compProd_iff (by fun_prop)).mp hint_sq_ρ').1] with y hy
      exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hy
    let mCond : ℝ → ℝ := fun y ↦ ∫ x, x ∂(η y)
    have hmCond_meas : Measurable mCond :=
      (StronglyMeasurable.integral_kernel_prod_right
        (f := fun (_ : ℝ) (x : ℝ) ↦ x) measurable_snd.stronglyMeasurable).measurable
    let vCond : ℝ → ℝ := fun y ↦ Var[id; η y]
    have hvCond_meas : Measurable vCond := by
      have hv_eq : vCond = fun y ↦ ∫ x, (x - mCond y) ^ 2 ∂(η y) := by
        ext y; dsimp only [vCond]; rw [variance_eq_integral aemeasurable_id]; rfl
      rw [hv_eq]
      exact (StronglyMeasurable.integral_kernel_prod_right
        (f := fun y x : ℝ ↦ (x - mCond y) ^ 2)
        (((measurable_snd.sub (hmCond_meas.comp measurable_fst)).pow_const 2
          ).stronglyMeasurable)).measurable
    have hvCond_nn : ∀ y, 0 ≤ vCond y := fun _ ↦ variance_nonneg _ _
    have hvCond_pos_ae : ∀ᵐ y ∂P_Y, 0 < vCond y := by
      filter_upwards [hkl_fin_ae, hae_lp] with y hfin_y hlp_y
      rcases (hvCond_nn y).eq_or_lt with hv0 | hvpos
      · exfalso
        have hdir : η y = gaussianReal (mCond y) 0 :=
          eq_dirac_of_ae_eq_const (ae_eq_integral_of_variance_eq_zero hlp_y hv0.symm)
        rw [hdir, klDiv_gaussianReal_zero_left _ mX hlam_ne] at hfin_y
        exact lt_irrefl ∞ hfin_y
      · exact hvpos
    -- Total variance identity `∫ (vCond y + (mCond y - mX) ^ 2) dP_Y = lam`
    have hint_sub_ρ' : Integrable (fun p : ℝ × ℝ ↦ (p.2 - mX) ^ 2) (P_Y ⊗ₘ η) := by
      rw [hdisint]
      have h1 : Integrable (fun x : ℝ ↦ (x - mX) ^ 2) P_X :=
        integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) mX
      rwa [← hcoup'.snd_eq, Measure.snd,
        integrable_map_measure h1.aestronglyMeasurable measurable_snd.aemeasurable] at h1
    have htotSq_ae : (fun y ↦ ∫ x, (x - mX) ^ 2 ∂(η y)) =ᵐ[P_Y]
        fun y ↦ vCond y + (mCond y - mX) ^ 2 := by
      filter_upwards [hae_lp] with y hlp_y using integral_sub_sq_eq_variance_add_sq hlp_y mX
    have htotSq_sum_int : Integrable (fun y ↦ vCond y + (mCond y - mX) ^ 2) P_Y :=
      hint_sub_ρ'.integral_compProd.congr htotSq_ae
    have htotSq_integral : ∫ y, (vCond y + (mCond y - mX) ^ 2) ∂P_Y = (lam : ℝ) := by
      rw [← integral_congr_ae htotSq_ae, ← Measure.integral_compProd hint_sub_ρ', hdisint]
      have hpush : ∫ p : ℝ × ℝ, (p.2 - mX) ^ 2 ∂ρ' = ∫ x : ℝ, (x - mX) ^ 2 ∂P_X := by
        rw [← hcoup'.snd_eq, Measure.snd,
          integral_map measurable_snd.aemeasurable (by fun_prop)]
      rw [hpush, integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) mX,
        hPX_var, hPX_mean, sub_self, zero_pow two_ne_zero, add_zero]
    have hvCond_int : Integrable vCond P_Y :=
      htotSq_sum_int.mono' hvCond_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (hvCond_nn y)]; linarith [sq_nonneg (mCond y - mX)])
    set V := ∫ y, vCond y ∂P_Y
    have hV_pos : 0 < V := by
      rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hvCond_nn) hvCond_int]
      have hsupp_meas : MeasurableSet (Function.support vCond) :=
        hvCond_meas (measurableSet_singleton 0).compl
      have hcompl0 : P_Y (Function.support vCond)ᶜ = 0 :=
        measure_mono_null (fun y hy ↦ by simp [Function.notMem_support.mp hy])
          (ae_iff.mp hvCond_pos_ae)
      simp [(prob_compl_eq_zero_iff hsupp_meas).mp hcompl0]
    -- Conditional expectation optimality `V ≤ lam - c ^ 2 / ν`
    have hV_le : V ≤ (lam : ℝ) - c ^ 2 / ν := by
      let linErr : ℝ × ℝ → ℝ := fun p ↦ (p.2 - mX) - (c / ν) * (p.1 - mY)
      have hlinErr_ρ : Integrable (fun z : ℝ × ℝ ↦ ((z.1 - mX) - (c / ν) * (z.2 - mY)) ^ 2) ρ :=
        ((hfst_lp.sub (memLp_const mX)).sub
          ((hsnd_lp.sub (memLp_const mY)).const_mul (c / ν))).integrable_sq
      have hlinErr_int : Integrable (fun p ↦ linErr p ^ 2) (P_Y ⊗ₘ η) := by
        rw [hdisint]
        exact (integrable_map_measure (by fun_prop) measurable_swap.aemeasurable).mpr hlinErr_ρ
      have hfib_le : ∀ᵐ y ∂P_Y, vCond y ≤ ∫ x, linErr (y, x) ^ 2 ∂(η y) := by
        filter_upwards [hae_lp] with y hlp_y
        rw [show (fun x : ℝ ↦ linErr (y, x) ^ 2) =
            fun x ↦ (x - (mX + (c / ν) * (y - mY))) ^ 2 by ext x; simp [linErr]; ring,
          integral_sub_sq_eq_variance_add_sq hlp_y]
        linarith [sq_nonneg (mCond y - (mX + (c / ν) * (y - mY)))]
      calc V ≤ ∫ y, (∫ x, linErr (y, x) ^ 2 ∂(η y)) ∂P_Y :=
            integral_mono_ae hvCond_int hlinErr_int.integral_compProd hfib_le
        _ = ∫ z, ((z.1 - mX) - (c / ν) * (z.2 - mY)) ^ 2 ∂ρ := by
            rw [← Measure.integral_compProd hlinErr_int, hdisint,
              integral_map measurable_swap.aemeasurable (by fun_prop)]; rfl
        _ = (lam : ℝ) - 2 * (c / ν) * c + (c / ν) ^ 2 * ν := hquad_t (c / ν)
        _ = (lam : ℝ) - c ^ 2 / ν := by field_simp [hν_pos.ne']; ring
    -- Tangent bound `log (v / V) ≤ v / V - 1` + Csiszár projection
    let gKL : ℝ → ℝ := fun y ↦ (klDiv (η y) (Kernel.const ℝ P_X y)).toReal
    have hgKL_int : Integrable gKL P_Y :=
      integrable_toReal_of_lintegral_ne_top hkl_meas.aemeasurable (hmi_eq ▸ hI_top)
    let hAff : ℝ → ℝ := fun y ↦
      2⁻¹ * (Real.log ((lam : ℝ) / V) - vCond y / V + (vCond y + (mCond y - mX) ^ 2) / lam)
    have hhAff_int : Integrable hAff P_Y :=
      (((integrable_const _).sub (hvCond_int.div_const V)).add
        (htotSq_sum_int.div_const (lam : ℝ))).const_mul 2⁻¹
    have hhAff_le : hAff ≤ᵐ[P_Y] gKL := by
      filter_upwards [hkl_fin_ae, hae_lp, hvCond_pos_ae] with y hfin_y hlp_y hv_pos
      have htoReal := ENNReal.toReal_mono hfin_y.ne
        (klDiv_gaussianReal_variance_le_klDiv hlp_y hv_pos mX hlam_ne)
      rw [toReal_klDiv_gaussianReal _ _ (Real.toNNReal_pos.mpr hv_pos).ne' hlam_ne,
        Real.coe_toNNReal _ hv_pos.le] at htoReal
      have hlog_tan := Real.log_le_sub_one_of_pos (div_pos hv_pos hV_pos)
      have hlog_split : Real.log ((lam : ℝ) / vCond y) =
          Real.log ((lam : ℝ) / V) - Real.log (vCond y / V) := by
        rw [← Real.log_div (div_pos hlam_pos hV_pos).ne' (div_pos hv_pos hV_pos).ne']
        congr 1; field_simp [hV_pos.ne', hv_pos.ne']
      change 2⁻¹ * (Real.log ((lam : ℝ) / V) - vCond y / V +
          (vCond y + (mCond y - mX) ^ 2) / lam) ≤ (klDiv (η y) P_X).toReal
      linarith
    have hint_aff_eq : ∫ y, hAff y ∂P_Y = 2⁻¹ * Real.log ((lam : ℝ) / V) := by
      have hi1 : Integrable (fun y ↦ Real.log ((lam : ℝ) / V) - vCond y / V) P_Y :=
        (integrable_const _).sub (hvCond_int.div_const V)
      have hi2 : Integrable (fun y ↦ (vCond y + (mCond y - mX) ^ 2) / (lam : ℝ)) P_Y :=
        htotSq_sum_int.div_const (lam : ℝ)
      dsimp only [hAff]
      rw [integral_const_mul, integral_add hi1 hi2,
        integral_sub (integrable_const _) (hvCond_int.div_const V),
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_div, integral_div, htotSq_integral,
        div_self hV_pos.ne', div_self hlam_pos.ne']
      ring
    have hmi_ge_V : ENNReal.ofReal (2⁻¹ * Real.log ((lam : ℝ) / V)) ≤ mutualInfo ρ := by
      calc ENNReal.ofReal (2⁻¹ * Real.log ((lam : ℝ) / V))
          ≤ ENNReal.ofReal (∫ y, gKL y ∂P_Y) :=
            ENNReal.ofReal_le_ofReal (hint_aff_eq ▸ integral_mono_ae hhAff_int hgKL_int hhAff_le)
        _ = ∫⁻ y, ENNReal.ofReal (gKL y) ∂P_Y :=
            ofReal_integral_eq_lintegral_ofReal hgKL_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
        _ = ∫⁻ y, klDiv (η y) (Kernel.const ℝ P_X y) ∂P_Y :=
            lintegral_congr_ae (hkl_fin_ae.mono fun _ hy ↦ ENNReal.ofReal_toReal hy.ne)
        _ = mutualInfo ρ := hmi_eq.symm
    refine le_trans ?_ hmi_ge_V
    have h_diff_pos : 0 < (lam : ℝ) * ν - c ^ 2 := by
      have hp := mul_pos (hV_pos.trans_le hV_le) hν_pos
      rwa [show ((lam : ℝ) - c ^ 2 / ν) * ν = (lam : ℝ) * ν - c ^ 2 by
        field_simp [hν_pos.ne']] at hp
    have hpos_l : 0 < (lam : ℝ) + ν - D := by rw [scalarGaussianDMax_def] at hdmax; linarith
    have hsq_4c : ((lam : ℝ) + ν - D) ^ 2 ≤ 4 * c ^ 2 :=
      (pow_le_pow_left₀ hpos_l.le hc_lower 2).trans_eq (by ring)
    have hden_ν_pos : 0 < 4 * (lam : ℝ) * ν - ((lam : ℝ) + ν - D) ^ 2 := by
      linarith [h_diff_pos, hsq_4c]
    have hratio_c : (4 * (lam : ℝ) * ν) / (4 * (lam : ℝ) * ν - ((lam : ℝ) + ν - D) ^ 2) ≤
        (lam : ℝ) / V := by
      have h1 : (4 * (lam : ℝ) * ν) / (4 * (lam : ℝ) * ν - ((lam : ℝ) + ν - D) ^ 2) ≤
          ((lam : ℝ) * ν) / ((lam : ℝ) * ν - c ^ 2) := by
        rw [div_le_div_iff₀ hden_ν_pos h_diff_pos]
        have heq : 4 * (lam : ℝ) * ν * ((lam : ℝ) * ν - c ^ 2) -
            (lam : ℝ) * ν * (4 * (lam : ℝ) * ν - ((lam : ℝ) + ν - D) ^ 2) =
            (lam : ℝ) * ν * (((lam : ℝ) + ν - D) ^ 2 - 4 * c ^ 2) := by ring
        have hle0 : (lam : ℝ) * ν * (((lam : ℝ) + ν - D) ^ 2 - 4 * c ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam_nn hν_nn) (sub_nonpos.mpr hsq_4c)
        exact sub_nonpos.mp (heq.trans_le hle0)
      have h2 : ((lam : ℝ) * ν) / ((lam : ℝ) * ν - c ^ 2) ≤ (lam : ℝ) / V := by
        have hV_upper : V ≤ ((lam : ℝ) * ν - c ^ 2) / ν :=
          hV_le.trans_eq (by field_simp [hν_pos.ne'])
        rw [show ((lam : ℝ) * ν) / ((lam : ℝ) * ν - c ^ 2) =
          (lam : ℝ) / (((lam : ℝ) * ν - c ^ 2) / ν) by field_simp [hν_pos.ne', h_diff_pos.ne']]
        exact div_le_div_of_nonneg_left hlam_pos.le hV_pos hV_upper
      exact h1.trans h2
    by_cases hrd : D ≤ (lam : ℝ) ∧ √(lam : ℝ) - √((lam : ℝ) - D) ≤ √P
    · rw [scalarGaussianRdpfFormula_of_pos_lt_dMax_rd hD_pos hdmax hrd]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos hlam_pos hD_pos) (le_trans ?_ hratio_c)) (by positivity))
      rw [div_le_div_iff₀ hD_pos hden_ν_pos]
      have hid : 4 * (lam : ℝ) * ν * D -
          (lam : ℝ) * (4 * (lam : ℝ) * ν - ((lam : ℝ) + ν - D) ^ 2) =
          (lam : ℝ) * (ν - ((lam : ℝ) - D)) ^ 2 := by ring
      exact sub_nonneg.mp (hid.symm ▸ mul_nonneg hlam_nn (sq_nonneg _))
    · rw [scalarGaussianRdpfFormula_of_pos_lt_dMax_rdp hD_pos hdmax hrd]
      set νStar := (max (√(lam : ℝ) - √P) 0) ^ 2
      obtain ⟨hνStar_pos, _, hdenStar_pos, _⟩ :=
        optVar_pos_and_denom_pos hD_pos hP hlam_nn hdmax
      have hνStar_eq : scalarGaussianOptVar D P lam = νStar := by
        simp only [scalarGaussianOptVar_def, hrd, ↓reduceIte]; rfl
      rw [hνStar_eq] at hνStar_pos hdenStar_pos
      obtain ⟨_, _, habs_lt⟩ := rdp_branch_bounds hD_pos hP hlam_nn hdmax hrd
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos (by positivity) hdenStar_pos) (le_trans ?_ hratio_c))
        (by positivity))
      rw [div_le_div_iff₀ hdenStar_pos hden_ν_pos]
      have hsq_lt : ((lam : ℝ) - D) ^ 2 < νStar ^ 2 :=
        (sq_abs ((lam : ℝ) - D)).symm.trans_lt
          (pow_lt_pow_left₀ habs_lt (abs_nonneg _) two_ne_zero)
      have hprod_ge : ((lam : ℝ) - D) ^ 2 ≤ ν * νStar :=
        hsq_lt.le.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hν_ge_min hνStar_pos.le)
      have hid : (4 * (lam : ℝ) * ν) * (4 * (lam : ℝ) * νStar - ((lam : ℝ) + νStar - D) ^ 2) -
          (4 * (lam : ℝ) * νStar) * (4 * (lam : ℝ) * ν - ((lam : ℝ) + ν - D) ^ 2) =
          4 * (lam : ℝ) * (ν - νStar) * (ν * νStar - ((lam : ℝ) - D) ^ 2) := by ring
      have hnonneg : 0 ≤ 4 * (lam : ℝ) * (ν - νStar) * (ν * νStar - ((lam : ℝ) - D) ^ 2) :=
        mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hν_ge_min))
          (sub_nonneg.mpr hprod_ge)
      exact sub_nonneg.mp (hid.symm ▸ hnonneg)

/-- **Exact closed-form scalar Gaussian rate–distortion–perception function** (squared extended-norm
distortion form): for every mean `mX : ℝ`, variance `lam : ℝ≥0`, and budgets `0 ≤ D`, `0 ≤ P`,
`rdpf (gaussianReal mX lam) (fun x y ↦ ‖x - y‖ₑ ^ 2) (fun μ ν ↦ W_2^2(μ, ν)) D P` equals
`scalarGaussianRdpfFormula D P lam`. -/
theorem rdpf_gaussianReal_eq (mX : ℝ) {lam : ℝ≥0} {D P : ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P) :
    rdpf (gaussianReal mX lam) (fun x y : ℝ ↦ ‖x - y‖ₑ ^ 2)
        (fun μ ν : Measure ℝ ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ))
        (ENNReal.ofReal D) (ENNReal.ofReal P) =
      scalarGaussianRdpfFormula D P lam := by
  refine le_antisymm ?_ (scalarGaussianRdpfFormula_le_rdpf mX hD hP)
  obtain ⟨κ, hκ, _, _, hdist, hperc, hmi⟩ :=
    exists_jointlyGaussian_achieving_rdpf_gaussianReal mX hD hP
  exact hmi ▸ @rdpf_le_of_feasible _ _ _ _ (gaussianReal mX lam) _ _ _ _ κ hκ hdist hperc

/-- Metric-cost companion to `PaperLib.InformationTheory.rdpf_gaussianReal_eq` stated with
`(fun x y : ℝ ↦ edist x y ^ (2 : ℝ))`. -/
theorem rdpf_gaussianReal_edist_sq_eq (mX : ℝ) {lam : ℝ≥0} {D P : ℝ}
    (hD : 0 ≤ D) (hP : 0 ≤ P) :
    rdpf (gaussianReal mX lam) (fun x y : ℝ ↦ edist x y ^ (2 : ℝ))
        (fun μ ν : Measure ℝ ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ))
        (ENNReal.ofReal D) (ENNReal.ofReal P) =
      scalarGaussianRdpfFormula D P lam := by
  have hcost : (fun x y : ℝ ↦ edist x y ^ (2 : ℝ)) = fun x y : ℝ ↦ ‖x - y‖ₑ ^ 2 := by
    ext x y; exact edist_rpow_two_eq_enorm_sq x y
  rw [hcost, rdpf_gaussianReal_eq mX hD hP]

end ConverseAndMainTheorem

/-! ### Monotonicity, Joint Convexity, Continuity, and Lower Semicontinuity -/

section RegularityAndConvexity

/-- `scalarGaussianRdpfFormula` is jointly non-increasing in `(D, P)` on `[0, ∞)²` for every
`0 ≤ lam`. -/
theorem scalarGaussianRdpfFormula_mono {D₁ D₂ P₁ P₂ lam : ℝ} (hD₀ : 0 ≤ D₁) (hD : D₁ ≤ D₂)
    (hP₀ : 0 ≤ P₁) (hP : P₁ ≤ P₂) (hlam : 0 ≤ lam) :
    scalarGaussianRdpfFormula D₂ P₂ lam ≤ scalarGaussianRdpfFormula D₁ P₁ lam := by
  let lam_nn : ℝ≥0 := NNReal.mk lam hlam
  change scalarGaussianRdpfFormula D₂ P₂ lam_nn ≤ scalarGaussianRdpfFormula D₁ P₁ lam_nn
  rw [← rdpf_gaussianReal_eq 0 (hD₀.trans hD) (hP₀.trans hP), ← rdpf_gaussianReal_eq 0 hD₀ hP₀]
  exact rdpf_mono _ _ _ (ENNReal.ofReal_le_ofReal hD) (ENNReal.ofReal_le_ofReal hP)

/-- `scalarGaussianRdpfFormula` is jointly convex in `(D, P)` on `[0, ∞)²` for every `0 ≤ lam`. -/
theorem scalarGaussianRdpfFormula_convex {D₁ D₂ P₁ P₂ lam p q : ℝ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hlam : 0 ≤ lam)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    scalarGaussianRdpfFormula (p * D₁ + q * D₂) (p * P₁ + q * P₂) lam ≤
      ENNReal.ofReal p * scalarGaussianRdpfFormula D₁ P₁ lam +
        ENNReal.ofReal q * scalarGaussianRdpfFormula D₂ P₂ lam := by
  let lam_nn : ℝ≥0 := NNReal.mk lam hlam
  have hpq_enn : ENNReal.ofReal p + ENNReal.ofReal q = 1 := by
    rw [← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one]
  have hD_enn : ENNReal.ofReal (p * D₁ + q * D₂) =
      ENNReal.ofReal p * ENNReal.ofReal D₁ + ENNReal.ofReal q * ENNReal.ofReal D₂ := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hq]
  have hP_enn : ENNReal.ofReal (p * P₁ + q * P₂) =
      ENNReal.ofReal p * ENNReal.ofReal P₁ + ENNReal.ofReal q * ENNReal.ofReal P₂ := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hq]
  change scalarGaussianRdpfFormula (p * D₁ + q * D₂) (p * P₁ + q * P₂) lam_nn ≤
    ENNReal.ofReal p * scalarGaussianRdpfFormula D₁ P₁ lam_nn +
      ENNReal.ofReal q * scalarGaussianRdpfFormula D₂ P₂ lam_nn
  rw [← rdpf_gaussianReal_eq 0 (by positivity) (by positivity),
    ← rdpf_gaussianReal_eq 0 hD₁ hP₁, ← rdpf_gaussianReal_eq 0 hD₂ hP₂, hD_enn, hP_enn]
  exact rdpf_wassersteinSq_convex measurable_edist (gaussianReal 0 lam_nn)
    (fun x y : ℝ ↦ ‖x - y‖ₑ ^ 2) _ _ _ _ hpq_enn

private lemma continuousAt_ofReal_half_log_ratio {f g : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ}
    (hf : ContinuousAt f p₀) (hg : ContinuousAt g p₀) (hf₀ : 0 < f p₀) (hg₀ : 0 < g p₀) :
    ContinuousAt (fun p ↦ ENNReal.ofReal (2⁻¹ * Real.log (f p / g p))) p₀ := by
  have hdiv : ContinuousAt (fun p ↦ f p / g p) p₀ := hf.div hg hg₀.ne'
  have hlog : ContinuousAt (fun p ↦ Real.log (f p / g p)) p₀ :=
    ContinuousAt.comp (f := fun p ↦ f p / g p)
      (Real.continuousAt_log (div_pos hf₀ hg₀).ne') hdiv
  exact ContinuousAt.comp (f := fun p ↦ 2⁻¹ * Real.log (f p / g p))
    ENNReal.continuous_ofReal.continuousAt (continuousAt_const.mul hlog)

/-- Continuity of `(D, P) ↦ scalarGaussianRdpfFormula D P lam` on the positive-distortion domain
`(0, ∞) × [0, ∞)` for every `0 ≤ lam`. -/
theorem continuousOn_scalarGaussianRdpfFormula_Ioi {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousOn (fun p : ℝ × ℝ ↦ scalarGaussianRdpfFormula p.1 p.2 lam)
      (Ioi 0 ×ˢ Ici 0) := by
  set S_pos : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ici 0
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · exact continuousOn_const.congr fun p hp ↦ scalarGaussianRdpfFormula_zero_var (le_of_lt hp.1)
  intro p₀ hp₀
  have hD₀ : 0 < p₀.1 := hp₀.1
  have hP₀ : 0 ≤ p₀.2 := hp₀.2
  have hdmax_cont : Continuous fun p : ℝ × ℝ ↦ scalarGaussianDMax p.2 lam := by
    simp only [scalarGaussianDMax_def]; fun_prop
  rcases lt_trichotomy p₀.1 (scalarGaussianDMax p₀.2 lam) with hlt | heq | hgt
  · let νMax : ℝ × ℝ → ℝ := fun p ↦ max (lam - p.1) ((max (√lam - √p.2) 0) ^ 2)
    let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
      (2⁻¹ * Real.log ((4 * lam * νMax p) / (4 * lam * νMax p - (lam + νMax p - p.1) ^ 2)))
    have hν₀_eq : νMax p₀ = scalarGaussianOptVar p₀.1 p₀.2 lam :=
      (scalarGaussianOptVar_eq_max p₀.1 p₀.2 lam).symm
    obtain ⟨hν₀_pos, _, hden₀_pos, _⟩ := optVar_pos_and_denom_pos hD₀ hP₀ hlam hlt
    rw [← hν₀_eq] at hν₀_pos hden₀_pos
    have hF_contAt : ContinuousAt F p₀ :=
      continuousAt_ofReal_half_log_ratio (by fun_prop) (by fun_prop) (by positivity) hden₀_pos
    have hU_open : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < scalarGaussianDMax p.2 lam} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst hdmax_cont)
    have heq_on : (fun p : ℝ × ℝ ↦ scalarGaussianRdpfFormula p.1 p.2 lam) =ᶠ[𝓝[S_pos] p₀] F := by
      filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hU_open.mem_nhds ⟨hD₀, hlt⟩)] with p hpS hpU
      rw [scalarGaussianRdpfFormula_eq_unified hpU.1 hpS.2 hlam hpU.2,
        scalarGaussianOptVar_eq_max p.1 p.2 lam]
    exact hF_contAt.continuousWithinAt.congr_of_eventuallyEq heq_on
      (by rw [scalarGaussianRdpfFormula_eq_unified hD₀ hP₀ hlam hlt, ← hν₀_eq])
  · rw [ContinuousWithinAt, scalarGaussianRdpfFormula_of_ge_dMax heq.symm.le]
    let νB : ℝ × ℝ → ℝ := fun p ↦ (max (√lam - √p.2) 0) ^ 2
    have hνB_cont : Continuous νB := by dsimp [νB]; fun_prop
    by_cases hP_lt : p₀.2 < lam
    · have hdiff₀ : 0 < √lam - √p₀.2 := sub_pos.mpr (Real.sqrt_lt_sqrt hP₀ hP_lt)
      have hνB₀_pos : 0 < νB p₀ := by
        dsimp [νB]; rw [max_eq_left hdiff₀.le]; exact sq_pos_of_pos hdiff₀
      have hD₀_gt : lam < p₀.1 := by
        rw [heq, scalarGaussianDMax_def]; change lam < lam + νB p₀; linarith
      let U : Set (ℝ × ℝ) := {p | lam < p.1 ∧ p.2 < lam}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_snd continuous_const)
      let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
        (2⁻¹ * Real.log ((4 * lam * νB p) / (4 * lam * νB p - (lam + νB p - p.1) ^ 2)))
      have hG_tendsto : Tendsto G (𝓝[S_pos] p₀) (𝓝 0) := by
        have hden₀ : 4 * lam * νB p₀ - (lam + νB p₀ - p₀.1) ^ 2 = 4 * lam * νB p₀ := by
          rw [show lam + νB p₀ - p₀.1 = 0 by rw [heq, scalarGaussianDMax_def]; dsimp [νB]; ring]
          ring
        have hG_cont : ContinuousAt G p₀ :=
          continuousAt_ofReal_half_log_ratio (by fun_prop) (by fun_prop)
            (by positivity) (by rw [hden₀]; positivity)
        have hG₀ : G p₀ = 0 := by simp [G, hden₀, div_self (by positivity : 4 * lam * νB p₀ ≠ 0)]
        exact hG₀ ▸ hG_cont.continuousWithinAt
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG_tendsto
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hU_open.mem_nhds ⟨hD₀_gt, hP_lt⟩)] with p hpS hpU
      by_cases hge : scalarGaussianDMax p.2 lam ≤ p.1
      · rw [scalarGaussianRdpfFormula_of_ge_dMax hge]; exact zero_le
      · push Not at hge
        rw [scalarGaussianRdpfFormula_of_pos_lt_dMax_rdp hpS.1 hge
          (fun h ↦ (not_le_of_gt hpU.1) h.1)]
    · push Not at hP_lt
      have hD₀_eq : p₀.1 = lam := by rw [heq, scalarGaussianDMax_eq_self_of_le hP_lt]
      have hνB₀ : νB p₀ = 0 := by
        dsimp [νB]; rw [max_eq_right (sub_nonpos.mpr (Real.sqrt_le_sqrt hP_lt))]; ring
      let U : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ νB p < lam / 2}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt hνB_cont continuous_const)
      let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦
        max (ENNReal.ofReal (2⁻¹ * Real.log (lam / p.1)))
          (ENNReal.ofReal (2⁻¹ * Real.log (lam / (lam - νB p))))
      have hH_tendsto : Tendsto H (𝓝[S_pos] p₀) (𝓝 0) := by
        have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ ENNReal.ofReal (2⁻¹ * Real.log (lam / p.1))) p₀ :=
          continuousAt_ofReal_half_log_ratio continuousAt_const
            continuous_fst.continuousAt hlam_pos hD₀
        have h2 : ContinuousAt
            (fun p : ℝ × ℝ ↦ ENNReal.ofReal (2⁻¹ * Real.log (lam / (lam - νB p)))) p₀ :=
          continuousAt_ofReal_half_log_ratio continuousAt_const
            (continuousAt_const.sub hνB_cont.continuousAt) hlam_pos (by rw [hνB₀]; linarith)
        have hH₀ : H p₀ = 0 := by simp [H, hD₀_eq, hνB₀, div_self hlam_pos.ne']
        exact hH₀ ▸ (h1.tendsto.max h2.tendsto).mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH_tendsto
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hU_open.mem_nhds ⟨hD₀, by rw [hνB₀]; positivity⟩)] with p hpS hpU
      by_cases hge : scalarGaussianDMax p.2 lam ≤ p.1
      · rw [scalarGaussianRdpfFormula_of_ge_dMax hge]; exact zero_le
      · push Not at hge
        by_cases hrd : p.1 ≤ lam ∧ √lam - √(lam - p.1) ≤ √p.2
        · rw [scalarGaussianRdpfFormula_of_pos_lt_dMax_rd hpS.1 hge hrd]
          exact le_max_left _ _
        · rw [scalarGaussianRdpfFormula_of_pos_lt_dMax_rdp hpS.1 hge hrd]
          refine le_trans ?_ (le_max_right _ _)
          obtain ⟨_, _, habs⟩ := rdp_branch_bounds hpS.1 hpS.2 hlam hge hrd
          obtain ⟨_, hpos_sum, hden_pos, _⟩ := optVar_pos_and_denom_pos hpS.1 hpS.2 hlam hge
          have hν_eq : scalarGaussianOptVar p.1 p.2 lam = νB p := by
            simp only [scalarGaussianOptVar_def, hrd, ↓reduceIte]; rfl
          rw [hν_eq] at hpos_sum hden_pos
          change ENNReal.ofReal
            (2⁻¹ * Real.log ((4 * lam * νB p) / (4 * lam * νB p - (lam + νB p - p.1) ^ 2))) ≤ _
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (Real.log_le_log (div_pos (by positivity) hden_pos) ?_) (by positivity))
          rw [div_le_div_iff₀ hden_pos (by linarith [hpU.2])]
          have hsum_lt : lam + νB p - p.1 < 2 * νB p := by linarith [(abs_lt.mp habs).2]
          nlinarith [pow_lt_pow_left₀ hsum_lt hpos_sum.le two_ne_zero]
  · have hU_open : IsOpen {p : ℝ × ℝ | scalarGaussianDMax p.2 lam < p.1} :=
      isOpen_lt hdmax_cont continuous_fst
    have heq_zero : (fun p : ℝ × ℝ ↦ scalarGaussianRdpfFormula p.1 p.2 lam) =ᶠ[𝓝[S_pos] p₀] 0 := by
      filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hgt)] with p hpU
      exact scalarGaussianRdpfFormula_of_ge_dMax hpU.le
    rw [ContinuousWithinAt, scalarGaussianRdpfFormula_of_ge_dMax hgt.le]
    exact tendsto_const_nhds.congr' heq_zero.symm

/-- Continuity of `(D, P) ↦ scalarGaussianRdpfFormula D P lam` into `ℝ≥0∞` on the full quadrant
`[0, ∞) × [0, ∞)` for every `0 ≤ lam`. -/
theorem continuousOn_scalarGaussianRdpfFormula {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousOn (fun p : ℝ × ℝ ↦ scalarGaussianRdpfFormula p.1 p.2 lam)
      (Ici 0 ×ˢ Ici 0) := by
  set S : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · exact continuousOn_const.congr fun p hp ↦ scalarGaussianRdpfFormula_zero_var hp.1
  intro p₀ hp₀
  rcases (hp₀.1 : 0 ≤ p₀.1).eq_or_lt with hD0 | hD_pos
  · rw [ContinuousWithinAt, ← hD0, scalarGaussianRdpfFormula_zero_left hlam_pos, ENNReal.nhds_top]
    refine tendsto_iInf.mpr fun a ↦ tendsto_iInf.mpr fun ha ↦ tendsto_principal.mpr ?_
    let δ : ℝ := min (lam / 2) (lam * Real.exp (-2 * (a.toReal + 1)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hU_open : IsOpen {p : ℝ × ℝ | p.1 < δ} := isOpen_lt continuous_fst continuous_const
    filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hU_open.mem_nhds (by simp [← hD0, hδ_pos]))] with p hpS hpU
    rcases (hpS.1 : 0 ≤ p.1).eq_or_lt with hp0 | hp_pos
    · rw [← hp0, scalarGaussianRdpfFormula_zero_left hlam_pos]; exact ha.lt_top
    · have hp_lt_lam : p.1 < lam := lt_of_lt_of_le hpU ((min_le_left _ _).trans (by linarith))
      refine lt_of_lt_of_le ?_ (rd_le_scalarGaussianRdpfFormula hp_pos hpS.2 hp_lt_lam)
      have hp_lt_exp : p.1 < lam * Real.exp (-2 * (a.toReal + 1)) :=
        lt_of_lt_of_le hpU (min_le_right _ _)
      have hexp_lt : Real.exp (2 * (a.toReal + 1)) < lam / p.1 := by
        rw [lt_div_iff₀ hp_pos]
        have heq_exp : Real.exp (2 * (a.toReal + 1)) * Real.exp (-2 * (a.toReal + 1)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        nlinarith [Real.exp_pos (2 * (a.toReal + 1))]
      have hlt_log := Real.log_lt_log (Real.exp_pos _) hexp_lt
      rw [Real.log_exp] at hlt_log; rw [← ENNReal.ofReal_toReal ha]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (by linarith [ENNReal.toReal_nonneg (a := a)])).mpr (by linarith)
  · have hcont_pos := continuousOn_scalarGaussianRdpfFormula_Ioi hlam p₀ ⟨hD_pos, hp₀.2⟩
    have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    refine hcont_pos.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds hD_pos)]
      with p hpS hpD using ⟨hpD, hpS.2⟩

/-- **Lower semicontinuity of the scalar Gaussian RDPF** on `[0, ∞) × [0, ∞)` for every
`0 ≤ lam`. -/
theorem lowerSemicontinuousOn_rdpf_gaussianReal {lam : ℝ} (hlam : 0 ≤ lam) :
    LowerSemicontinuousOn (fun p : ℝ × ℝ ↦ scalarGaussianRdpfFormula p.1 p.2 lam)
      (Ici 0 ×ˢ Ici 0) :=
  (continuousOn_scalarGaussianRdpfFormula hlam).lowerSemicontinuousOn

end RegularityAndConvexity

/-! ### Domain-Authentic Non-Vacuity Witnesses -/

section Witnesses

/-- **Active-perception (perfect realism) witness**: at `lam = 4`, `D = 1`, `P = 0`, the optimal
reconstruction variance equals `4`, and the scalar Gaussian RDPF evaluates to
`ENNReal.ofReal (2⁻¹ * log (64 / 15))`. -/
theorem rdpf_gaussianReal_four_one_zero :
    scalarGaussianOptVar 1 0 4 = 4 ∧
      rdpf (gaussianReal 0 4) (fun x y : ℝ ↦ ‖x - y‖ₑ ^ 2)
          (fun μ ν : Measure ℝ ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ))
          (ENNReal.ofReal 1) (ENNReal.ofReal 0) =
        ENNReal.ofReal (2⁻¹ * Real.log (64 / 15)) := by
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnot_rd : ¬ ((1 : ℝ) ≤ 4 ∧ √(4 : ℝ) - √((4 : ℝ) - 1) ≤ √(0 : ℝ)) := by
    intro h
    have hlt3 : √(3 : ℝ) < 2 := by
      rw [← hsqrt4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 := h.2; rw [show (4 : ℝ) - 1 = 3 by norm_num, hsqrt4, Real.sqrt_zero] at h2; linarith
  have hdmax : (1 : ℝ) < scalarGaussianDMax 0 4 := by
    rw [scalarGaussianDMax_def, hsqrt4]; norm_num
  refine ⟨by rw [scalarGaussianOptVar_def]; simp only [hnot_rd, ↓reduceIte]; rw [hsqrt4]; norm_num,
    ?_⟩
  rw [show (4 : ℝ) = ((4 : ℝ≥0) : ℝ) by norm_num] at hdmax hnot_rd
  rw [rdpf_gaussianReal_eq 0 (lam := 4) (by norm_num) (by norm_num),
    scalarGaussianRdpfFormula_of_pos_lt_dMax_rdp (by norm_num) hdmax hnot_rd]
  norm_num [hsqrt4]

/-- **Inactive-perception (classical rate–distortion) witness**: at `lam = 4`, `D = 1`, `P = 1`,
the perception budget is slack (`2 - √3 ≤ 1`), the optimal reconstruction variance is `3`, and the
scalar Gaussian RDPF evaluates to `ENNReal.ofReal (Real.log 2)`. -/
theorem rdpf_gaussianReal_four_one_one :
    scalarGaussianOptVar 1 1 4 = 3 ∧
      rdpf (gaussianReal 0 4) (fun x y : ℝ ↦ ‖x - y‖ₑ ^ 2)
          (fun μ ν : Measure ℝ ↦ TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ))
          (ENNReal.ofReal 1) (ENNReal.ofReal 1) =
        ENNReal.ofReal (Real.log 2) := by
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrd : (1 : ℝ) ≤ 4 ∧ √(4 : ℝ) - √((4 : ℝ) - 1) ≤ √(1 : ℝ) := by
    refine ⟨by norm_num, ?_⟩
    have hge1 : (1 : ℝ) ≤ √(3 : ℝ) := by
      rw [show (1 : ℝ) = √(1 : ℝ) by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [show (4 : ℝ) - 1 = 3 by norm_num, hsqrt4, Real.sqrt_one]; linarith
  have hdmax : (1 : ℝ) < scalarGaussianDMax 1 4 := by
    rw [scalarGaussianDMax_def, hsqrt4]; norm_num
  refine ⟨by rw [scalarGaussianOptVar_def]; simp only [hrd, and_self, ↓reduceIte]; norm_num, ?_⟩
  rw [show (4 : ℝ) = ((4 : ℝ≥0) : ℝ) by norm_num] at hdmax hrd
  rw [rdpf_gaussianReal_eq 0 (lam := 4) (by norm_num) (by norm_num),
    scalarGaussianRdpfFormula_of_pos_lt_dMax_rd (by norm_num) hdmax hrd]
  congr 1; rw [NNReal.coe_ofNat, div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

end Witnesses

end PaperLib.InformationTheory
