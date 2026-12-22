module

public import PaperLib.Probability.Diffusion.AffineResolvent.Wronskian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Speed Measure and Green Kernel for Affine Diffusions

This module constructs the canonical Feller speed density, symmetric Wronskian Green kernel, and
$\lambda$-resolvent integral operator for the one-dimensional affine-coefficient diffusion
generator $\mathcal{L}^0\psi(u) = \frac{1}{2}\sigma^2 u^2 \psi''(u) + (a u + c)\psi'(u)$ on
$(0, \infty)$ under standard Lean axioms, for all drift parameters $a, c \in \mathbb{R}$,
volatility $\sigma > 0$, and resolvent parameter $\lambda > 0$:

1. **Speed weight and Green kernel** (`affineSpeedWeight`, `affineGreenKernel`,
   `affineResolventOp`): Liouville representation of the speed density, strict positivity and
   continuity on $(0, \infty)$, and global integrability of $v \mapsto G_\lambda(u, v) f(v)$ on
   $(0, \infty)$ for every drift sign $c \in \mathbb{R}$ and bounded a.e.-measurable $f$, together
   with the two-integral Wronskian decomposition (`affineResolventOp_eq_split`).
2. **Constant-input resolvent and negative-drift boundary vanishing**
   (`affineResolventOp_const_one_of_neg`, `affineResolventOp_const_one_of_nonneg`,
   `affineResolventOp_const_one_le`, `affineResolventOp_abs_le`,
   `tendsto_affineResolventOp_zero_of_neg`): exact closed-form evaluations of $K_\lambda[1]$ for
   $c < 0$ and $c \ge 0$, uniform bound $|K_\lambda[f](u)| \le \|f\|_\infty / \lambda$, and
   vanishing $K_\lambda[f](u) \to 0$ as $u \to 0^+$ when $c < 0$.

## Main declarations

* `ProbabilityTheory.affineSpeedWeight`, `ProbabilityTheory.affineGreenKernel`,
  `ProbabilityTheory.affineResolventOp`.
* `ProbabilityTheory.affineSpeedWeight_pos`, `ProbabilityTheory.affineGreenKernel_pos`,
  `ProbabilityTheory.integrableOn_affineGreenKernel_mul`,
  `ProbabilityTheory.affineResolventOp_eq_split`.
* `ProbabilityTheory.affineResolventOp_const_one_of_neg`,
  `ProbabilityTheory.affineResolventOp_const_one_of_nonneg`,
  `ProbabilityTheory.affineResolventOp_const_one_le`,
  `ProbabilityTheory.affineResolventOp_abs_le`,
  `ProbabilityTheory.tendsto_affineResolventOp_zero_of_neg`.
* `ProbabilityTheory.affineGreen_zero_drift_witness`.

## References

* Platon Promyslov, *Smoothness of the survival probability in models with a random environment:
  the annuity and mixed cases*, arXiv:2608.06565 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Speed weight, Green kernel, and basic positivity/continuity -/

section DefinitionsAndBasic

/-- Feller speed weight $m(v) = \frac{2}{\sigma^2 v^2 |\mathcal{W}(v)|}$ for the affine resolvent
operator on $(0, \infty)$. -/
def affineSpeedWeight (a c σ lam v : ℝ) : ℝ :=
  2 / (σ ^ 2 * v ^ 2 *
    |affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) v|)

/-- Definitional function equality for `ProbabilityTheory.affineSpeedWeight`. -/
lemma affineSpeedWeight_def (a c σ lam : ℝ) :
    affineSpeedWeight a c σ lam = fun v ↦
      2 / (σ ^ 2 * v ^ 2 *
        |affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) v|) := by
  ext v; rw [affineSpeedWeight.eq_1]

/-- Pointwise evaluation of `ProbabilityTheory.affineSpeedWeight`. -/
@[grind =]
lemma affineSpeedWeight_apply (a c σ lam v : ℝ) :
    affineSpeedWeight a c σ lam v =
      2 / (σ ^ 2 * v ^ 2 *
        |affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) v|) := by
  rw [affineSpeedWeight.eq_1]

/-- Symmetric Wronskian Green kernel $G_\lambda(u, v) = m(v)\,\psi_\uparrow(u \wedge v)\,
\psi_\downarrow(u \vee v)$ on $(0, \infty)^2$. -/
def affineGreenKernel (a c σ lam u v : ℝ) : ℝ :=
  affineSpeedWeight a c σ lam v *
    if u ≤ v then affineEigenUp a c σ lam u * affineEigenDown a c σ lam v
    else affineEigenUp a c σ lam v * affineEigenDown a c σ lam u

/-- Definitional function equality for `ProbabilityTheory.affineGreenKernel`. -/
lemma affineGreenKernel_def (a c σ lam : ℝ) :
    affineGreenKernel a c σ lam = fun u v ↦
      affineSpeedWeight a c σ lam v *
        if u ≤ v then affineEigenUp a c σ lam u * affineEigenDown a c σ lam v
        else affineEigenUp a c σ lam v * affineEigenDown a c σ lam u := by
  ext u v; rw [affineGreenKernel.eq_1]

/-- Pointwise evaluation of `ProbabilityTheory.affineGreenKernel`. -/
@[grind =]
lemma affineGreenKernel_apply (a c σ lam u v : ℝ) :
    affineGreenKernel a c σ lam u v =
      affineSpeedWeight a c σ lam v *
        if u ≤ v then affineEigenUp a c σ lam u * affineEigenDown a c σ lam v
        else affineEigenUp a c σ lam v * affineEigenDown a c σ lam u := by
  rw [affineGreenKernel.eq_1]

/-- Affine $\lambda$-resolvent integral operator
$K_\lambda[f](u) = \int_0^\infty G_\lambda(u, v) f(v)\,\mathrm{d}v$. -/
def affineResolventOp (a c σ lam : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), affineGreenKernel a c σ lam u v * f v

/-- Definitional function equality for `ProbabilityTheory.affineResolventOp`. -/
lemma affineResolventOp_def (a c σ lam : ℝ) (f : ℝ → ℝ) :
    affineResolventOp a c σ lam f =
      fun u ↦ ∫ v in Ioi (0 : ℝ), affineGreenKernel a c σ lam u v * f v := by
  ext u; rw [affineResolventOp.eq_1]

/-- Pointwise evaluation of `ProbabilityTheory.affineResolventOp`. -/
@[simp, grind =]
lemma affineResolventOp_apply (a c σ lam : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    affineResolventOp a c σ lam f u =
      ∫ v in Ioi (0 : ℝ), affineGreenKernel a c σ lam u v * f v := by
  rw [affineResolventOp.eq_1]

/-- The affine resolvent operator maps the zero function to zero. -/
@[simp]
lemma affineResolventOp_zero (a c σ lam : ℝ) :
    affineResolventOp a c σ lam 0 = 0 := by
  ext u; simp [affineResolventOp_apply]

/-- Liouville closed form for the speed weight on $(0, \infty)$:
$m(v) = \frac{2}{\sigma^2 (-C_{\mathcal{W}})}\,v^{2a/\sigma^2 - 2} e^{-2c/(\sigma^2 v)}$. -/
theorem affineSpeedWeight_eq_liouville (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {v : ℝ} (hv : 0 < v) :
    affineSpeedWeight a c σ lam v =
      (2 / (σ ^ 2 * (-affineWronskianConst a c σ lam))) *
        v ^ (2 * a / σ ^ 2 - 2) * Real.exp (-affineDriftParam c σ / v) := by
  rw [affineSpeedWeight_apply, affineWronskian_eq_liouville a c σ lam hσ hlam hv]
  have hCW_neg := affineWronskianConst_neg a c σ lam hσ hlam
  rw [abs_mul, abs_mul, abs_of_neg hCW_neg, abs_of_pos (rpow_pos_of_pos hv _),
    abs_of_pos (exp_pos _)]
  have hv2 : v ^ 2 = v ^ (2 : ℝ) := (rpow_two v).symm
  have hpow : (v ^ (2 : ℝ) * v ^ (-2 * a / σ ^ 2))⁻¹ = v ^ (2 * a / σ ^ 2 - 2) := by
    rw [← rpow_add hv, ← rpow_neg hv.le]; ring_nf
  have hexp : (Real.exp (affineDriftParam c σ / v))⁻¹ =
      Real.exp (-affineDriftParam c σ / v) := by
    rw [← Real.exp_neg]; ring_nf
  rw [hv2, ← hpow, ← hexp]; ring

/-- Strict positivity of the affine speed weight on $(0, \infty)$. -/
theorem affineSpeedWeight_pos (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {v : ℝ} (hv : 0 < v) :
    0 < affineSpeedWeight a c σ lam v := by
  rw [affineSpeedWeight_apply]
  have hW_ne : affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) v ≠ 0 :=
    (affineWronskian_neg a c σ lam hσ hlam hv).ne
  positivity

/-- Continuity of `affineSpeedWeight` on $(0, \infty)$. -/
theorem continuousOn_affineSpeedWeight (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    ContinuousOn (affineSpeedWeight a c σ lam) (Ioi 0) := by
  have hcont : ContinuousOn (fun v : ℝ ↦
      (2 / (σ ^ 2 * (-affineWronskianConst a c σ lam))) *
        v ^ (2 * a / σ ^ 2 - 2) * Real.exp (-affineDriftParam c σ / v)) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hv ↦ Or.inl (mem_Ioi.mp hv).ne')).mul
      ((continuousOn_const.div continuousOn_id fun _ hv ↦ (mem_Ioi.mp hv).ne').rexp)
  exact hcont.congr fun _ hv ↦ affineSpeedWeight_eq_liouville a c σ lam hσ hlam hv

/-- Left-region factorization of `affineGreenKernel` for $v \le u$. -/
lemma affineGreenKernel_eq_left (a c σ lam : ℝ) {u v : ℝ} (hvu : v ≤ u) :
    affineGreenKernel a c σ lam u v =
      affineEigenDown a c σ lam u *
        (affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v) := by
  rw [affineGreenKernel_apply]
  rcases hvu.eq_or_lt with rfl | hlt
  · simp; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]; ring

/-- Right-region factorization of `affineGreenKernel` for $u \le v$. -/
lemma affineGreenKernel_eq_right (a c σ lam : ℝ) {u v : ℝ} (huv : u ≤ v) :
    affineGreenKernel a c σ lam u v =
      affineEigenUp a c σ lam u *
        (affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v) := by
  rw [affineGreenKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd huv h]; ring

/-- Strict positivity of `affineGreenKernel` on $(0, \infty)^2$. -/
theorem affineGreenKernel_pos (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 < affineGreenKernel a c σ lam u v := by
  rw [affineGreenKernel_apply]
  refine mul_pos (affineSpeedWeight_pos a c σ lam hσ hlam hv) ?_
  split_ifs
  · exact mul_pos (affineEigenUp_pos a c σ lam hσ hlam hu)
      (affineEigenDown_pos a c σ lam hσ hlam hv)
  · exact mul_pos (affineEigenUp_pos a c σ lam hσ hlam hv)
      (affineEigenDown_pos a c σ lam hσ hlam hu)

/-- Nonnegativity of `affineGreenKernel` on $(0, \infty)^2$. -/
theorem affineGreenKernel_nonneg (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ affineGreenKernel a c σ lam u v :=
  (affineGreenKernel_pos a c σ lam hσ hlam hu hv).le

private lemma affineGreenKernel_eq_min_max (a c σ lam u v : ℝ) :
    affineGreenKernel a c σ lam u v =
      affineSpeedWeight a c σ lam v *
        (affineEigenUp a c σ lam (min u v) * affineEigenDown a c σ lam (max u v)) := by
  rw [affineGreenKernel_apply]
  by_cases huv : u ≤ v
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h, min_eq_left huv, max_eq_right huv]
  · have hvu : v ≤ u := (not_le.mp huv).le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv, min_eq_right hvu, max_eq_left hvu]

/-- Continuity of $v \mapsto G_\lambda(u, v)$ on $(0, \infty)$ for every $u > 0$. -/
theorem continuousOn_affineGreenKernel (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) :
    ContinuousOn (affineGreenKernel a c σ lam u) (Ioi 0) := by
  have hup : ContinuousOn (fun v ↦ affineEigenUp a c σ lam (min u v)) (Ioi 0) :=
    (contDiffOn_affineEigenUp a c σ lam hσ hlam).continuousOn.comp
      (continuous_const.min continuous_id).continuousOn fun _ hv ↦ lt_min hu hv
  have hdown : ContinuousOn (fun v ↦ affineEigenDown a c σ lam (max u v)) (Ioi 0) :=
    (contDiffOn_affineEigenDown a c σ lam hσ hlam).continuousOn.comp
      (continuous_const.max continuous_id).continuousOn fun _ _ ↦ lt_max_of_lt_left hu
  exact ((continuousOn_affineSpeedWeight a c σ lam hσ hlam).mul (hup.mul hdown)).congr
    fun v _ ↦ affineGreenKernel_eq_min_max a c σ lam u v

end DefinitionsAndBasic

/-! ### 2. Integrability and Wronskian splitting for all drift signs -/

section IntegrabilityAndSplitting

private lemma tendsto_rpow_mul_exp_neg_div_zero' {β κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun v : ℝ ↦ v ^ β * Real.exp (-κ / v)) (𝓝[>] 0) (𝓝 0) := by
  have hmul := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-β) 1 zero_lt_one).comp
    (Filter.Tendsto.const_mul_atTop hκ tendsto_inv_nhdsGT_zero)).const_mul (κ ^ β)
  rw [mul_zero] at hmul
  refine hmul.congr' (eventually_mem_nhdsWithin.mono fun v (hv : 0 < v) ↦ ?_)
  dsimp only [Function.comp_def]
  rw [neg_one_mul, ← div_eq_mul_inv, ← neg_div, rpow_neg (div_pos hκ hv).le,
    div_rpow hκ.le hv.le, inv_div, ← mul_assoc, mul_div_cancel₀ _ (rpow_pos_of_pos hκ _).ne']

private lemma integrableOn_bounded_on_Ioc {g : ℝ → ℝ} {a b C : ℝ}
    (hcont : ContinuousOn g (Ioo a b)) (hbdd : ∀ v ∈ Ioo a b, ‖g v‖ ≤ C) :
    IntegrableOn g (Ioc a b) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ((ae_restrict_mem measurableSet_Ioo).mono hbdd)

/-- Integrability of $\psi_\uparrow(v) m(v)$ near the origin on $(0, u]$ for every
$c \in \mathbb{R}$. -/
theorem integrableOn_Ioc_affineEigenUp_mul_affineSpeedWeight (a c σ lam : ℝ)
    (hσ : 0 < σ) (hlam : 0 < lam) (u : ℝ) :
    IntegrableOn (fun v ↦ affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v)
      (Ioc 0 u) := by
  rcases le_or_gt u 0 with hu_le | hu_pos
  · rw [Ioc_eq_empty (not_lt.mpr hu_le)]; exact integrableOn_empty
  let Cm : ℝ := 2 / (σ ^ 2 * (-affineWronskianConst a c σ lam))
  have hCm_pos : 0 < Cm := div_pos two_pos
    (mul_pos (sq_pos_of_pos hσ) (neg_pos.mpr (affineWronskianConst_neg a c σ lam hσ hlam)))
  have hcont : ContinuousOn (fun v ↦ affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v)
      (Ioi 0) :=
    (contDiffOn_affineEigenUp a c σ lam hσ hlam).continuousOn.mul
      (continuousOn_affineSpeedWeight a c σ lam hσ hlam)
  have hcont_Icc : ∀ δ : ℝ, 0 < δ → δ ≤ u → IntegrableOn
      (fun v ↦ affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v) (Ioc δ u) :=
    fun δ hδ _ ↦
      ((hcont.mono fun _ hv ↦ hδ.trans_le (mem_Icc.mp hv).1).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
  by_cases hc_neg : c < 0
  · let κ : ℝ := affineDriftScale c σ
    let C_up : ℝ := affineUpConst a c σ lam
    have hC_up : 0 < C_up := (affineConsts_pos a c σ lam hσ hlam).1 hc_neg.ne
    have hlim_ratio : Tendsto (fun v ↦ affineEigenUp a c σ lam v /
        (C_up * v ^ affineBoundaryExp a σ * Real.exp (-κ / v))) (𝓝[>] 0) (𝓝 1) := by
      have h0 := (isBigO_affineEigenUp_zero_of_neg a c σ lam hσ hlam hc_neg).1.trans_tendsto
        (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa [C_up, κ] using h0.add_const 1
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (hlim_ratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
    let δ : ℝ := min δ₁ u
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hu_pos
    have hIoc1 : IntegrableOn (fun v ↦ affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v)
        (Ioc 0 δ) := by
      refine integrableOn_bounded_on_Ioc (C := 2 * C_up * Cm)
        (hcont.mono fun _ hv ↦ (mem_Ioo.mp hv).1) fun v hv ↦ ?_
      have hv0 : 0 < v := hv.1
      have hm_eq : affineSpeedWeight a c σ lam v =
          Cm * v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v) := by
        rw [affineSpeedWeight_eq_liouville a c σ lam hσ hlam hv0]
        have hparam : -affineDriftParam c σ = κ := by
          dsimp [κ]; rw [affineDriftParam_def, affineDriftScale_def, abs_of_neg hc_neg]; ring
        rw [hparam]
      have hpre_pos : 0 < C_up * v ^ affineBoundaryExp a σ * Real.exp (-κ / v) :=
        mul_pos (mul_pos hC_up (rpow_pos_of_pos hv0 _)) (exp_pos _)
      have hup_le : affineEigenUp a c σ lam v ≤
          2 * (C_up * v ^ affineBoundaryExp a σ * Real.exp (-κ / v)) :=
        (div_le_iff₀ hpre_pos).mp (hδ₁ ⟨hv0, hv.2.le.trans (min_le_left _ _)⟩).le
      have hpow_cancel : v ^ affineBoundaryExp a σ * v ^ (2 * a / σ ^ 2 - 2) = 1 := by
        rw [affineBoundaryExp_def, ← rpow_add hv0]; ring_nf; exact rpow_zero v
      have hexp_cancel : Real.exp (-κ / v) * Real.exp (κ / v) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (affineEigenUp_pos a c σ lam hσ hlam hv0).le
        (affineSpeedWeight_pos a c σ lam hσ hlam hv0).le), hm_eq]
      calc affineEigenUp a c σ lam v * (Cm * v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v))
          ≤ 2 * (C_up * v ^ affineBoundaryExp a σ * Real.exp (-κ / v)) *
              (Cm * v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v)) := by gcongr
        _ = 2 * C_up * Cm * ((v ^ affineBoundaryExp a σ * v ^ (2 * a / σ ^ 2 - 2)) *
              (Real.exp (-κ / v) * Real.exp (κ / v))) := by ring
        _ = 2 * C_up * Cm := by rw [hpow_cancel, hexp_cancel, mul_one, mul_one]
    rw [← Ioc_union_Ioc_eq_Ioc hδ_pos.le (min_le_right _ _)]
    exact hIoc1.union (hcont_Icc δ hδ_pos (min_le_right _ _))
  · by_cases hc0 : c = 0
    · subst hc0
      have hstar := affineCharRootNeg_add_affineCharRootPos a hσ.ne' lam
      rw [affineCharRootStar_def] at hstar
      have hexp_gt : -1 < -affineCharRootNeg a σ lam - 1 := by
        linarith [affineCharRootNeg_lt_zero a hσ hlam]
      have hint_rpow : IntegrableOn (fun v : ℝ ↦ Cm * v ^ (-affineCharRootNeg a σ lam - 1))
          (Ioc 0 u) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu_pos.le).mp
          (intervalIntegral.intervalIntegrable_rpow' hexp_gt)).const_mul Cm
      refine hint_rpow.congr_fun (fun v hv ↦ ?_) measurableSet_Ioc
      have hv0 : 0 < v := hv.1
      rw [affineEigenUp_zero_drift, affineSpeedWeight_eq_liouville a 0 σ lam hσ hlam hv0,
        affineDriftParam_def, mul_zero, zero_div, neg_zero, zero_div, Real.exp_zero, mul_one]
      have hexp_eq : affineCharRootPos a σ lam + (2 * a / σ ^ 2 - 2) =
          -affineCharRootNeg a σ lam - 1 := by linarith
      dsimp only [Cm]; rw [← hexp_eq, rpow_add hv0]; ring
    · have hc_pos : 0 < c := lt_of_le_of_ne (not_lt.mp hc_neg) (Ne.symm hc0)
      let κ : ℝ := affineDriftScale c σ
      have hκ_pos : 0 < κ := div_pos (mul_pos two_pos (abs_pos.mpr hc0)) (sq_pos_of_pos hσ)
      let C₀ : ℝ := affineZeroLimitConst a c σ lam
      have hC₀_pos : 0 < C₀ := (affineConsts_pos a c σ lam hσ hlam).2.2 hc0
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
        (((tendsto_affineEigenUp_zero_of_pos a c σ lam hσ hlam hc_pos).eventually
          (Iio_mem_nhds (lt_two_mul_self hC₀_pos))).and
          ((tendsto_rpow_mul_exp_neg_div_zero' hκ_pos).eventually (Iio_mem_nhds zero_lt_one)))
      let δ : ℝ := min δ₁ u
      have hδ_pos : 0 < δ := lt_min hδ₁_pos hu_pos
      have hIoc1 : IntegrableOn
          (fun v ↦ affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v) (Ioc 0 δ) := by
        refine integrableOn_bounded_on_Ioc (C := 2 * C₀ * Cm)
          (hcont.mono fun _ hv ↦ (mem_Ioo.mp hv).1) fun v hv ↦ ?_
        have hv0 : 0 < v := hv.1
        obtain ⟨hup_bd, hm_bd⟩ := hδ₁ ⟨hv0, hv.2.le.trans (min_le_left _ _)⟩
        have hm_eq : affineSpeedWeight a c σ lam v =
            Cm * (v ^ (2 * a / σ ^ 2 - 2) * Real.exp (-κ / v)) := by
          rw [affineSpeedWeight_eq_liouville a c σ lam hσ hlam hv0]
          have hparam : affineDriftParam c σ = κ := by
            dsimp [κ]; rw [affineDriftParam_def, affineDriftScale_def, abs_of_pos hc_pos]
          rw [hparam]; ring
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (affineEigenUp_pos a c σ lam hσ hlam hv0).le
          (affineSpeedWeight_pos a c σ lam hσ hlam hv0).le), hm_eq]
        have hm_nn : 0 ≤ Cm * (v ^ (2 * a / σ ^ 2 - 2) * Real.exp (-κ / v)) :=
          mul_nonneg hCm_pos.le (mul_nonneg (rpow_nonneg hv0.le _) (exp_pos _).le)
        calc affineEigenUp a c σ lam v * (Cm * (v ^ (2 * a / σ ^ 2 - 2) * Real.exp (-κ / v)))
            ≤ (2 * C₀) * (Cm * 1) := mul_le_mul hup_bd.le
                (mul_le_mul_of_nonneg_left hm_bd.le hCm_pos.le) hm_nn (by positivity)
          _ = 2 * C₀ * Cm := by ring
      rw [← Ioc_union_Ioc_eq_Ioc hδ_pos.le (min_le_right _ _)]
      exact hIoc1.union (hcont_Icc δ hδ_pos (min_le_right _ _))

/-- Integrability of $\psi_\uparrow(v) m(v)$ on $(0, u)$ for every $c \in \mathbb{R}$. -/
theorem integrableOn_Ioo_affineEigenUp_mul_affineSpeedWeight (a c σ lam : ℝ)
    (hσ : 0 < σ) (hlam : 0 < lam) (u : ℝ) :
    IntegrableOn (fun v ↦ affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v)
      (Ioo 0 u) :=
  (integrableOn_Ioc_affineEigenUp_mul_affineSpeedWeight a c σ lam hσ hlam u).mono_set
    Ioo_subset_Ioc_self

/-- Integrability of $\psi_\downarrow(v) m(v)$ on $(u, \infty)$ for every $u > 0$ and
$c \in \mathbb{R}$. -/
theorem integrableOn_Ioi_affineEigenDown_mul_affineSpeedWeight (a c σ lam : ℝ)
    (hσ : 0 < σ) (hlam : 0 < lam) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun v ↦ affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v)
      (Ioi u) := by
  let Cm : ℝ := 2 / (σ ^ 2 * (-affineWronskianConst a c σ lam))
  have hCm_pos : 0 < Cm := div_pos two_pos
    (mul_pos (sq_pos_of_pos hσ) (neg_pos.mpr (affineWronskianConst_neg a c σ lam hσ hlam)))
  let C_down : ℝ := affineDownConst a c σ lam
  have hC_down_pos : 0 < C_down := (affineConsts_pos a c σ lam hσ hlam).2.1
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_affineEigenDown_atTop a c σ lam hσ hlam).eventually
      (Iio_mem_nhds (lt_two_mul_self hC_down_pos)))
  let R : ℝ := max u (max 1 R₀)
  have hu_le_R : u ≤ R := le_max_left _ _
  have h1_le_R : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one h1_le_R
  have hcont : ContinuousOn
      (fun v ↦ affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v) (Ioi 0) :=
    (contDiffOn_affineEigenDown a c σ lam hσ hlam).continuousOn.mul
      (continuousOn_affineSpeedWeight a c σ lam hσ hlam)
  have hcont_Ioc : IntegrableOn
      (fun v ↦ affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v) (Ioc u R) :=
    ((hcont.mono fun _ hv ↦ hu.trans_le (mem_Icc.mp hv).1).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hstar := affineCharRootNeg_add_affineCharRootPos a hσ.ne' lam
  rw [affineCharRootStar_def] at hstar
  have hexp_eq : affineCharRootNeg a σ lam + (2 * a / σ ^ 2 - 2) =
      -affineCharRootPos a σ lam - 1 := by linarith
  have hexp_lt : -affineCharRootPos a σ lam - 1 < -1 := by
    linarith [affineCharRootPos_pos a hσ hlam]
  let K : ℝ := 2 * C_down * Cm * Real.exp |affineDriftParam c σ|
  have hIoi_R : IntegrableOn
      (fun v ↦ affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v) (Ioi R) := by
    refine ((integrableOn_Ioi_rpow_of_lt hexp_lt hR_pos).const_mul K).mono'
      ((hcont.mono fun _ hx ↦ hR_pos.trans hx).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hvR ↦ ?_)
    have hv0 : 0 < v := hR_pos.trans hvR
    have hdown_le : affineEigenDown a c σ lam v ≤ 2 * C_down * v ^ affineCharRootNeg a σ lam :=
      ((div_lt_iff₀ (rpow_pos_of_pos hv0 _)).mp
        (hR₀ v (((le_max_right _ _).trans (le_max_right _ _)).trans hvR.le))).le
    have hexp_le : Real.exp (-affineDriftParam c σ / v) ≤ Real.exp |affineDriftParam c σ| :=
      Real.exp_le_exp.mpr ((div_le_div_of_nonneg_right (neg_le_abs _) hv0.le).trans
        (div_le_self (abs_nonneg _) (h1_le_R.trans hvR.le)))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (affineEigenDown_pos a c σ lam hσ hlam hv0).le
      (affineSpeedWeight_pos a c σ lam hσ hlam hv0).le),
      affineSpeedWeight_eq_liouville a c σ lam hσ hlam hv0]
    have hpow_nn : 0 ≤ v ^ (2 * a / σ ^ 2 - 2) := rpow_nonneg hv0.le _
    calc affineEigenDown a c σ lam v *
          (Cm * v ^ (2 * a / σ ^ 2 - 2) * Real.exp (-affineDriftParam c σ / v))
        ≤ (2 * C_down * v ^ affineCharRootNeg a σ lam) *
            (Cm * v ^ (2 * a / σ ^ 2 - 2) * Real.exp |affineDriftParam c σ|) := by gcongr
      _ = K * (v ^ affineCharRootNeg a σ lam * v ^ (2 * a / σ ^ 2 - 2)) := by dsimp [K]; ring
      _ = K * v ^ (-affineCharRootPos a σ lam - 1) := by rw [← rpow_add hv0, hexp_eq]
  rw [← Ioc_union_Ioi_eq_Ioi hu_le_R]
  exact hcont_Ioc.union hIoi_R

/-- Integrability of $\psi_\downarrow(v) m(v)$ on $[u, \infty)$ for every $u > 0$ and
$c \in \mathbb{R}$. -/
theorem integrableOn_Ici_affineEigenDown_mul_affineSpeedWeight (a c σ lam : ℝ)
    (hσ : 0 < σ) (hlam : 0 < lam) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun v ↦ affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v)
      (Ici u) :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    (integrableOn_Ioi_affineEigenDown_mul_affineSpeedWeight a c σ lam hσ hlam hu)

/-- Global integrability of $v \mapsto G_\lambda(u, v)$ on $(0, \infty)$ for every $u > 0$ and
$c \in \mathbb{R}$. -/
theorem integrableOn_affineGreenKernel (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) :
    IntegrableOn (affineGreenKernel a c σ lam u) (Ioi 0) := by
  have hleft : IntegrableOn (affineGreenKernel a c σ lam u) (Ioo 0 u) :=
    IntegrableOn.congr_fun
      ((integrableOn_Ioo_affineEigenUp_mul_affineSpeedWeight a c σ lam hσ hlam u).const_mul
        (affineEigenDown a c σ lam u))
      (fun _ hv ↦ (affineGreenKernel_eq_left a c σ lam hv.2.le).symm) measurableSet_Ioo
  have hright : IntegrableOn (affineGreenKernel a c σ lam u) (Ici u) :=
    IntegrableOn.congr_fun
      ((integrableOn_Ici_affineEigenDown_mul_affineSpeedWeight a c σ lam hσ hlam hu).const_mul
        (affineEigenUp a c σ lam u))
      (fun _ hv ↦ (affineGreenKernel_eq_right a c σ lam hv).symm) measurableSet_Ici
  rw [← Ioo_union_Ici_eq_Ioi hu]
  exact hleft.union hright

/-- Global integrability of $v \mapsto G_\lambda(u, v) f(v)$ on $(0, \infty)$ for any bounded
a.e.-strongly-measurable function $f$ on $(0, \infty)$. -/
theorem integrableOn_affineGreenKernel_mul (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    IntegrableOn (fun v ↦ affineGreenKernel a c σ lam u v * f v) (Ioi 0) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hG_meas : AEStronglyMeasurable (affineGreenKernel a c σ lam u) (volume.restrict (Ioi 0)) :=
    (continuousOn_affineGreenKernel a c σ lam hσ hlam hu).aestronglyMeasurable measurableSet_Ioi
  refine ((integrableOn_affineGreenKernel a c σ lam hσ hlam hu).const_mul M).mono'
    (hG_meas.mul hf_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hM] with v hv hfv
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (affineGreenKernel_nonneg a c σ lam hσ hlam hu hv),
    mul_comm M]
  exact mul_le_mul_of_nonneg_left hfv (affineGreenKernel_nonneg a c σ lam hσ hlam hu hv)

/-- Wronskian splitting of the affine resolvent operator for any bounded measurable $f$:
$K_\lambda[f](u) = \psi_\downarrow(u)\int_0^u \psi_\uparrow(v) f(v) m(v)\,\mathrm{d}v +
\psi_\uparrow(u)\int_u^\infty \psi_\downarrow(v) f(v) m(v)\,\mathrm{d}v$. -/
theorem affineResolventOp_eq_split (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    affineResolventOp a c σ lam f u =
      affineEigenDown a c σ lam u *
          (∫ v in Ioo (0 : ℝ) u,
            affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v) +
        affineEigenUp a c σ lam u *
          (∫ v in Ioi u,
            affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v) := by
  have hint := integrableOn_affineGreenKernel_mul a c σ lam hσ hlam hu hf_meas hf_bdd
  have hint_left : IntegrableOn (fun v ↦ affineGreenKernel a c σ lam u v * f v) (Ioo 0 u) :=
    hint.mono_set Ioo_subset_Ioi_self
  have hint_right : IntegrableOn (fun v ↦ affineGreenKernel a c σ lam u v * f v) (Ici u) :=
    hint.mono_set (Ici_subset_Ioi.mpr hu)
  have hdisj : Disjoint (Ioo (0 : ℝ) u) (Ici u) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  rw [affineResolventOp_apply, ← Ioo_union_Ici_eq_Ioi hu,
    setIntegral_union hdisj measurableSet_Ici hint_left hint_right, integral_Ici_eq_integral_Ioi]
  have hL : ∫ v in Ioo (0 : ℝ) u, affineGreenKernel a c σ lam u v * f v =
      affineEigenDown a c σ lam u *
        ∫ v in Ioo (0 : ℝ) u, affineEigenUp a c σ lam v * f v * affineSpeedWeight a c σ lam v := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    rw [affineGreenKernel_eq_left a c σ lam hv.2.le]; ring
  have hR : ∫ v in Ioi u, affineGreenKernel a c σ lam u v * f v =
      affineEigenUp a c σ lam u *
        ∫ v in Ioi u, affineEigenDown a c σ lam v * f v * affineSpeedWeight a c σ lam v := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    rw [affineGreenKernel_eq_right a c σ lam (le_of_lt hv)]; ring
  rw [hL, hR]

end IntegrabilityAndSplitting

/-! ### 3. Constant-input resolvent, uniform bounds, and negative-drift vanishing at zero -/

section ConstOneAndBoundaryLimit

private lemma integral_Ioc_tendsto_Ioo_left {g : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hg : IntegrableOn g (Ioo 0 u)) :
    Tendsto (fun ε : ℝ ↦ ∫ v in ε..u, g v) (𝓝[>] 0) (𝓝 (∫ v in Ioo (0 : ℝ) u, g v)) := by
  have hg_ioc : IntegrableOn g (Ioc 0 u) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (μ := volume)).mpr hg
  have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable ((Ioc ε u).indicator g) (volume.restrict (Ioc 0 u)) :=
    Filter.Eventually.of_forall fun _ ↦ hg_ioc.aestronglyMeasurable.indicator measurableSet_Ioc
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ v ∂(volume.restrict (Ioc 0 u)),
      ‖(Ioc ε u).indicator g v‖ ≤ ‖g v‖ :=
    Filter.Eventually.of_forall fun ε ↦ ae_of_all _ fun v ↦ norm_indicator_le_norm_self g v
  have hlim : ∀ᵐ v ∂(volume.restrict (Ioc 0 u)),
      Tendsto (fun ε : ℝ ↦ (Ioc ε u).indicator g v) (𝓝[>] 0) (𝓝 (g v)) := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun v hv ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hv.1] with ε hε
    rw [indicator_of_mem (show v ∈ Ioc ε u from ⟨hε.2, hv.2⟩)]
  have ht := tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖g v‖)
    hmeas hbound hg_ioc.norm hlim
  rw [integral_Ioc_eq_integral_Ioo] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hu] with ε hε
  have hsub : Ioc ε u ⊆ Ioc 0 u := Ioc_subset_Ioc_left hε.1.le
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
    intervalIntegral.integral_of_le hε.2.le]

private lemma affineScaleFactor_mul_deriv_hasDerivAt {a c σ lam : ℝ} (hσ : 0 < σ)
    (hlam : 0 < lam) {ψ : ℝ → ℝ} (hψ_cd : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψ_ode : ∀ v ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ v - lam * ψ v = 0)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt
      (fun x : ℝ ↦ (x ^ (2 * a / σ ^ 2) * Real.exp (-affineDriftParam c σ / x)) * deriv ψ x)
      (lam * (-affineWronskianConst a c σ lam) * (ψ v * affineSpeedWeight a c σ lam v)) v := by
  let p : ℝ := 2 * a / σ ^ 2
  let ϑ : ℝ := affineDriftParam c σ
  let μ : ℝ → ℝ := fun x ↦ x ^ p * Real.exp (-ϑ / x)
  have hμ₁ : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * v ^ (p - 1)) v :=
    hasDerivAt_rpow_const (Or.inl hv.ne')
  have hμ₂ : HasDerivAt (fun x : ℝ ↦ Real.exp (-ϑ / x))
      ((ϑ / v ^ 2) * Real.exp (-ϑ / v)) v := by
    have harg : HasDerivAt (fun x : ℝ ↦ -ϑ * x⁻¹) (ϑ / v ^ 2) v := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_inv hv.ne').const_mul (-ϑ)).congr_deriv (by ring)
    have heq : (fun x : ℝ ↦ Real.exp (-ϑ / x)) = fun x ↦ Real.exp (-ϑ * x⁻¹) := by
      ext x; rw [div_eq_mul_inv]
    rw [heq]; simpa [mul_comm, div_eq_mul_inv] using harg.exp
  have hμ : HasDerivAt μ ((2 * (a * v + c) / (σ ^ 2 * v ^ 2)) * μ v) v := by
    refine (hμ₁.mul hμ₂).congr_deriv ?_
    have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    have hcoef : p / v + ϑ / v ^ 2 = 2 * (a * v + c) / (σ ^ 2 * v ^ 2) := by
      dsimp [p, ϑ]; rw [affineDriftParam_def]; field_simp [hσ2, hv.ne']
    rw [rpow_sub_one hv.ne' p]; dsimp [μ]
    calc p * (v ^ p / v) * Real.exp (-ϑ / v) + v ^ p * (ϑ / v ^ 2 * Real.exp (-ϑ / v))
        = (p / v + ϑ / v ^ 2) * (v ^ p * Real.exp (-ϑ / v)) := by ring
      _ = 2 * (a * v + c) / (σ ^ 2 * v ^ 2) * (v ^ p * Real.exp (-ϑ / v)) := by rw [hcoef]
  have hdψ_cd : ContDiffOn ℝ 1 (deriv ψ) (Ioi 0) :=
    hψ_cd.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hd2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) v) v :=
    ((hdψ_cd.differentiableOn one_ne_zero v hv).differentiableAt
      (isOpen_Ioi.mem_nhds hv)).hasDerivAt
  refine (hμ.mul hd2).congr_deriv ?_
  have hode := hψ_ode v hv; rw [affineDiffOp_apply] at hode
  have hCW_ne0 : affineWronskianConst a c σ lam ≠ 0 :=
    (affineWronskianConst_neg a c σ lam hσ hlam).ne
  have hCW_ne : -affineWronskianConst a c σ lam ≠ 0 := neg_ne_zero.mpr hCW_ne0
  have hσ2v2 : σ ^ 2 * v ^ 2 ≠ 0 := by positivity
  have hpow : v ^ (2 * a / σ ^ 2) / v ^ (2 : ℝ) = v ^ (2 * a / σ ^ 2 - 2) := by
    rw [← rpow_sub hv]
  have hv2 : v ^ 2 = v ^ (2 : ℝ) := (rpow_two v).symm
  rw [affineSpeedWeight_eq_liouville a c σ lam hσ hlam hv]
  have hode' : (1 / 2 : ℝ) * σ ^ 2 * v ^ 2 * deriv (deriv ψ) v + (a * v + c) * deriv ψ v =
      lam * ψ v := by linarith
  have hcoeff : 2 * (v ^ (2 * a / σ ^ 2) * Real.exp (-affineDriftParam c σ / v)) /
      (σ ^ 2 * v ^ 2) =
      (-affineWronskianConst a c σ lam) *
        ((2 / (σ ^ 2 * (-affineWronskianConst a c σ lam))) *
          v ^ (2 * a / σ ^ 2 - 2) * Real.exp (-affineDriftParam c σ / v)) := by
    rw [← hpow, hv2]; field_simp [hCW_ne, hCW_ne0, hσ2v2]
  dsimp [μ, p, ϑ]
  calc (2 * (a * v + c) / (σ ^ 2 * v ^ 2) *
          (v ^ (2 * a / σ ^ 2) * Real.exp (-affineDriftParam c σ / v))) * deriv ψ v +
        (v ^ (2 * a / σ ^ 2) * Real.exp (-affineDriftParam c σ / v)) * deriv (deriv ψ) v
      = (2 * (v ^ (2 * a / σ ^ 2) * Real.exp (-affineDriftParam c σ / v)) / (σ ^ 2 * v ^ 2)) *
          ((1 / 2 : ℝ) * σ ^ 2 * v ^ 2 * deriv (deriv ψ) v + (a * v + c) * deriv ψ v) := by
          field_simp [hσ2v2]; ring
    _ = _ := by rw [hode', hcoeff]; ring

private lemma intervalIntegral_affineEigen_mul_speedWeight {a c σ lam : ℝ} (hσ : 0 < σ)
    (hlam : 0 < lam) {ψ : ℝ → ℝ} (hψ_cd : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hψ_ode : ∀ v ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ v - lam * ψ v = 0)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hint : IntegrableOn (fun v ↦ ψ v * affineSpeedWeight a c σ lam v) (Ioc p q)) :
    ∫ v in p..q, ψ v * affineSpeedWeight a c σ lam v =
      ((q ^ (2 * a / σ ^ 2) * Real.exp (-affineDriftParam c σ / q)) * deriv ψ q -
        (p ^ (2 * a / σ ^ 2) * Real.exp (-affineDriftParam c σ / p)) * deriv ψ p) /
        (lam * (-affineWronskianConst a c σ lam)) := by
  let cK : ℝ := lam * (-affineWronskianConst a c σ lam)
  have hcK_pos : 0 < cK :=
    mul_pos hlam (neg_pos.mpr (affineWronskianConst_neg a c σ lam hσ hlam))
  have hderiv_on : ∀ v ∈ uIcc p q, HasDerivAt
      (fun x ↦ (x ^ (2 * a / σ ^ 2) * Real.exp (-affineDriftParam c σ / x)) * deriv ψ x)
      (cK * (ψ v * affineSpeedWeight a c σ lam v)) v := fun v hv ↦ by
    rw [uIcc_of_le hpq] at hv
    exact affineScaleFactor_mul_deriv_hasDerivAt hσ hlam hψ_cd hψ_ode (hp.trans_le hv.1)
  have hint_iv : IntervalIntegrable (fun v ↦ cK * (ψ v * affineSpeedWeight a c σ lam v))
      volume p q := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mpr (hint.const_mul cK)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on hint_iv
  rw [intervalIntegral.integral_const_mul] at hftc
  refine (eq_div_iff hcK_pos.ne').mpr ?_
  dsimp [cK] at hftc ⊢; linarith

private lemma tendsto_affineScaleFactor_mul_deriv_down_atTop (a c σ lam : ℝ)
    (hσ : 0 < σ) (hlam : 0 < lam) :
    Tendsto (fun R : ℝ ↦
        (R ^ (2 * a / σ ^ 2) * Real.exp (-affineDriftParam c σ / R)) *
          deriv (affineEigenDown a c σ lam) R)
      atTop (𝓝 0) := by
  have hp : 0 < -affineCharRootNeg a σ lam := neg_pos.mpr (affineCharRootNeg_lt_zero a hσ hlam)
  have hq : 0 < affineCharRootPos a σ lam := affineCharRootPos_pos a hσ hlam
  have hstar := affineCharRootNeg_add_affineCharRootPos a hσ.ne' lam
  rw [affineCharRootStar_def] at hstar
  by_cases hc0 : c = 0
  · subst hc0
    have hpow_lim :
        Tendsto (fun R : ℝ ↦ affineCharRootNeg a σ lam * R ^ (-affineCharRootPos a σ lam))
          atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hq).const_mul (affineCharRootNeg a σ lam)
    refine hpow_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
    have hev : affineEigenDown a 0 σ lam =ᶠ[𝓝 R] fun s : ℝ ↦ s ^ affineCharRootNeg a σ lam :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds hR) fun _ _ ↦ affineEigenDown_zero_drift _ _ _ _
    dsimp only
    rw [hev.deriv_eq, (hasDerivAt_rpow_const (Or.inl hR.ne')).deriv,
      affineDriftParam_def, mul_zero, zero_div, neg_zero, zero_div, Real.exp_zero, mul_one]
    have hexp : affineCharRootNeg a σ lam - 1 + 2 * a / σ ^ 2 = -affineCharRootPos a σ lam := by
      linarith
    rw [mul_comm (R ^ (2 * a / σ ^ 2)), mul_assoc, ← rpow_add hR, hexp]
  · let ε : ℝ := if c < 0 then -1 else 1
    let p : ℝ := -affineCharRootNeg a σ lam
    let q : ℝ := affineCharRootPos a σ lam
    let κ : ℝ := affineDriftScale c σ
    have hdiv_top : Tendsto (fun R : ℝ ↦ κ / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hm0_lim : Tendsto (fun R : ℝ ↦ kummerBetaMom 0 ε p q (κ / R)) atTop
        (𝓝 (kummerBetaMom 0 ε p q 0)) :=
      ((hasDerivAt_kummerBetaMom 0 ε hp (by linarith) 0).continuousAt.tendsto).comp hdiv_top
    have hm1_lim : Tendsto (fun R : ℝ ↦ kummerBetaMom 1 ε p q (κ / R)) atTop
        (𝓝 (kummerBetaMom 1 ε p q 0)) :=
      ((hasDerivAt_kummerBetaMom 1 ε hp (by linarith) 0).continuousAt.tendsto).comp hdiv_top
    have hexp_lim : Tendsto (fun R : ℝ ↦ Real.exp (-affineDriftParam c σ / R)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R ↦ -affineDriftParam c σ / R)
            atTop (𝓝 0)))
    have hrq_lim : Tendsto (fun R : ℝ ↦ R ^ (-q)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hq
    have hrq1_lim : Tendsto (fun R : ℝ ↦ R ^ (-q - 1)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < q + 1)).congr fun R ↦ by
        rw [show -(q + 1) = -q - 1 by ring]
    have hlim_tot : Tendsto (fun R : ℝ ↦ Real.exp (-affineDriftParam c σ / R) *
        (-p * (R ^ (-q) * kummerBetaMom 0 ε p q (κ / R)) -
          ε * κ * (R ^ (-q - 1) * kummerBetaMom 1 ε p q (κ / R)))) atTop (𝓝 0) := by
      simpa using hexp_lim.mul
        (((hrq_lim.mul hm0_lim).const_mul (-p)).sub ((hrq1_lim.mul hm1_lim).const_mul (ε * κ)))
    refine hlim_tot.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
    have hev : affineEigenDown a c σ lam =ᶠ[𝓝 R]
        fun s : ℝ ↦ s ^ (-p) * kummerBetaMom 0 ε p q (κ / s) :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds hR) fun s _ ↦ by
        by_cases hc_neg : c < 0
        · simp [affineEigenDown_def, hc_neg, ε, p, q, κ]
        · simp [affineEigenDown_def, hc_neg, hc0, ε, p, q, κ]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (-p)) (-p * R ^ (-p - 1)) R :=
      hasDerivAt_rpow_const (Or.inl hR.ne')
    have hd_inv : HasDerivAt (fun s : ℝ ↦ κ * s⁻¹) (-κ / R ^ 2) R := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_inv hR.ne').const_mul κ).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ kummerBetaMom 0 ε p q (κ / s))
        ((ε * kummerBetaMom 1 ε p q (κ / R)) * (-κ / R ^ 2)) R := by
      have heq_f : (fun s : ℝ ↦ kummerBetaMom 0 ε p q (κ / s)) =
          fun s ↦ kummerBetaMom 0 ε p q (κ * s⁻¹) := by ext s; rw [div_eq_mul_inv]
      rw [heq_f]; exact (hasDerivAt_kummerBetaMom 0 ε hp (by linarith) (κ / R)).comp R hd_inv
    have hd12 : HasDerivAt (fun s : ℝ ↦ s ^ (-p) * kummerBetaMom 0 ε p q (κ / s))
        (-p * R ^ (-p - 1) * kummerBetaMom 0 ε p q (κ / R) +
          R ^ (-p) * (ε * kummerBetaMom 1 ε p q (κ / R) * (-κ / R ^ 2))) R := hd1.mul hd2
    dsimp only; rw [hev.deriv_eq, hd12.deriv]
    have hp1 : R ^ (2 * a / σ ^ 2) * R ^ (-p - 1) = R ^ (-q) := by
      rw [← rpow_add hR, show 2 * a / σ ^ 2 + (-p - 1) = -q by dsimp [p, q]; linarith]
    have hp2 : R ^ (2 * a / σ ^ 2) * (R ^ (-p) / R ^ (2 : ℝ)) = R ^ (-q - 1) := by
      rw [← rpow_sub hR, ← rpow_add hR,
        show 2 * a / σ ^ 2 + (-p - 2) = -q - 1 by dsimp [p, q]; linarith]
    have hR2 : R ^ 2 = R ^ (2 : ℝ) := (rpow_two R).symm
    symm
    calc (R ^ (2 * a / σ ^ 2) * Real.exp (-affineDriftParam c σ / R)) *
          (-p * R ^ (-p - 1) * kummerBetaMom 0 ε p q (κ / R) +
            R ^ (-p) * (ε * kummerBetaMom 1 ε p q (κ / R) * (-κ / R ^ 2)))
        = Real.exp (-affineDriftParam c σ / R) *
            (-p * (R ^ (2 * a / σ ^ 2) * R ^ (-p - 1)) * kummerBetaMom 0 ε p q (κ / R) -
              ε * κ * (R ^ (2 * a / σ ^ 2) * (R ^ (-p) / R ^ (2 : ℝ))) *
                kummerBetaMom 1 ε p q (κ / R)) := by rw [hR2]; ring
      _ = _ := by rw [hp1, hp2]; ring

private lemma tendsto_affineResolventOp_const_one_zero_of_neg (a c σ lam : ℝ)
    (hσ : 0 < σ) (hlam : 0 < lam) (hc : c < 0) :
    Tendsto (affineResolventOp a c σ lam (fun _ ↦ 1)) (𝓝[>] 0) (𝓝 0) := by
  let Cm : ℝ := 2 / (σ ^ 2 * (-affineWronskianConst a c σ lam))
  have hCm_pos : 0 < Cm := div_pos two_pos
    (mul_pos (sq_pos_of_pos hσ) (neg_pos.mpr (affineWronskianConst_neg a c σ lam hσ hlam)))
  let κ : ℝ := affineDriftScale c σ
  have hκ_pos : 0 < κ := div_pos (mul_pos two_pos (abs_pos.mpr hc.ne)) (sq_pos_of_pos hσ)
  let C_up : ℝ := affineUpConst a c σ lam
  have hC_up : 0 < C_up := (affineConsts_pos a c σ lam hσ hlam).1 hc.ne
  let C₀ : ℝ := affineZeroLimitConst a c σ lam
  have hC₀ : 0 < C₀ := (affineConsts_pos a c σ lam hσ hlam).2.2 hc.ne
  have hsplit_ev : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      affineResolventOp a c σ lam (fun _ ↦ 1) u =
        affineEigenDown a c σ lam u *
            (∫ v in Ioo (0 : ℝ) u, affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v) +
          affineEigenUp a c σ lam u *
            (∫ v in Ioi u, affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v) := by
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    simpa only [mul_one] using affineResolventOp_eq_split a c σ lam hσ hlam hu (f := fun _ ↦ 1)
      aestronglyMeasurable_const ⟨1, Filter.Eventually.of_forall fun _ ↦ by norm_num⟩
  have hA_zero : Tendsto (fun u ↦ ∫ v in Ioo (0 : ℝ) u,
      affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v) (𝓝[>] 0) (𝓝 0) := by
    let g := fun v ↦ affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v
    have hint1 : IntegrableOn g (Ioo 0 1) :=
      integrableOn_Ioo_affineEigenUp_mul_affineSpeedWeight a c σ lam hσ hlam 1
    have ht := tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖g v‖)
      (Filter.Eventually.of_forall fun _ ↦ hint1.aestronglyMeasurable.indicator measurableSet_Ioo)
      (Filter.Eventually.of_forall fun _ ↦ ae_of_all _ fun v ↦ norm_indicator_le_norm_self _ v)
      hint1.norm ((ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hv.1] with u hu
          rw [indicator_of_notMem fun (h : v ∈ Ioo 0 u) ↦ not_lt_of_ge hu.2.le h.2]))
    rw [integral_zero] at ht
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo_right hu.2.le)]
  have hterm1 : Tendsto (fun u ↦ affineEigenDown a c σ lam u *
      ∫ v in Ioo (0 : ℝ) u, affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_affineEigenDown_zero_of_neg a c σ lam hσ hlam hc).mul hA_zero
  have hlim_ratio : Tendsto (fun v ↦ affineEigenUp a c σ lam v /
      (C_up * v ^ affineBoundaryExp a σ * Real.exp (-κ / v))) (𝓝[>] 0) (𝓝 1) := by
    have h0 := (isBigO_affineEigenUp_zero_of_neg a c σ lam hσ hlam hc).1.trans_tendsto
      (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa [C_up, κ] using h0.add_const 1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hlim_ratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
      ((tendsto_affineEigenDown_zero_of_neg a c σ lam hσ hlam hc).eventually
        (Iio_mem_nhds (lt_two_mul_self hC₀))))
  let δ : ℝ := min δ₁ (if a = 0 then 1 else κ / (2 * |2 * a / σ ^ 2|))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by
    split_ifs with ha0
    · exact zero_lt_one
    · have : 0 < |2 * a / σ ^ 2| :=
        abs_pos.mpr (div_ne_zero (mul_ne_zero two_ne_zero ha0) (sq_pos_of_pos hσ).ne')
      positivity)
  have hδ_cond : |2 * a / σ ^ 2| * δ ≤ κ / 2 := by
    have hδ_le2 : δ ≤ if a = 0 then 1 else κ / (2 * |2 * a / σ ^ 2|) := min_le_right _ _
    split_ifs at hδ_le2 with ha0
    · rw [ha0, mul_zero, zero_div, abs_zero, zero_mul]; exact (half_pos hκ_pos).le
    · have habs : 0 < |2 * a / σ ^ 2| :=
        abs_pos.mpr (div_ne_zero (mul_ne_zero two_ne_zero ha0) (sq_pos_of_pos hσ).ne')
      calc |2 * a / σ ^ 2| * δ ≤ |2 * a / σ ^ 2| * (κ / (2 * |2 * a / σ ^ 2|)) :=
            mul_le_mul_of_nonneg_left hδ_le2 habs.le
        _ = κ / 2 := by field_simp [habs.ne']
  have hB_tail : Tendsto (fun u ↦ affineEigenUp a c σ lam u *
      ∫ v in Ioi δ, affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v)
      (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_mul] using (isBigO_affineEigenUp_zero_of_neg a c σ lam hσ hlam hc).2.mul_const _
  have hB_head : Tendsto (fun u ↦ affineEigenUp a c σ lam u *
      ∫ v in Ioc u δ, affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v)
      (𝓝[>] 0) (𝓝 0) := by
    let Chead : ℝ := 8 * C_up * C₀ * Cm / κ
    have hsq : Tendsto (fun u : ℝ ↦ Chead * u ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.const_mul
        Chead).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    refine squeeze_zero' (eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun u hu ↦
      mul_nonneg (affineEigenUp_pos a c σ lam hσ hlam hu.1).le
        (setIntegral_nonneg measurableSet_Ioc fun v hv ↦ mul_nonneg
          (affineEigenDown_pos a c σ lam hσ hlam (hu.1.trans hv.1)).le
          (affineSpeedWeight_pos a c σ lam hσ hlam (hu.1.trans hv.1)).le))
      (eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun u hu ↦ ?_) hsq
    have hu0 : 0 < u := hu.1; have huδ : u < δ := hu.2
    have hsub_pos : Icc u δ ⊆ Ioi 0 := fun _ hv ↦ hu0.trans_le hv.1
    have hint_ioc := (integrableOn_Ioi_affineEigenDown_mul_affineSpeedWeight
      a c σ lam hσ hlam hu0).mono_set (fun _ hv ↦ hv.1 : Ioc u δ ⊆ Ioi u)
    let F : ℝ → ℝ := fun v ↦ v ^ (2 * a / σ ^ 2) * Real.exp (κ / v)
    let gF : ℝ → ℝ := fun v ↦
      v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v) * (-κ + (2 * a / σ ^ 2) * v)
    have hF_deriv : ∀ v ∈ uIcc u δ, HasDerivAt F (gF v) v := fun v hv ↦ by
      rw [uIcc_of_le huδ.le] at hv; have hv0 : 0 < v := hu0.trans_le hv.1
      have harg : HasDerivAt (fun x : ℝ ↦ κ * x⁻¹) (-κ / v ^ 2) v := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_inv hv0.ne').const_mul κ).congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (κ / x)) ((-κ / v ^ 2) * Real.exp (κ / v)) v := by
        have heq : (fun x : ℝ ↦ Real.exp (κ / x)) = fun x ↦ Real.exp (κ * x⁻¹) := by
          ext x; rw [div_eq_mul_inv]
        rw [heq]; simpa [mul_comm, div_eq_mul_inv] using harg.exp
      refine ((hasDerivAt_rpow_const (Or.inl hv0.ne')).mul h2).congr_deriv ?_
      have hv2 : v ^ (2 * a / σ ^ 2 - 2) = v ^ (2 * a / σ ^ 2) / v ^ 2 := by
        rw [← rpow_two v, ← rpow_sub hv0]
      dsimp [gF]; rw [rpow_sub_one hv0.ne', hv2]; field_simp [hv0.ne']; ring
    have hcont_exp : ContinuousOn (fun v : ℝ ↦ v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v))
        (Icc u δ) :=
      (continuousOn_id.rpow_const fun _ hv ↦ Or.inl (hsub_pos hv).ne').mul
        ((continuousOn_const.div continuousOn_id fun _ hv ↦ (hsub_pos hv).ne').rexp)
    have hgF_cont : ContinuousOn gF (Icc u δ) :=
      hcont_exp.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hgF_cont.intervalIntegrable_of_Icc huδ.le)
    have hint_exp : IntegrableOn (fun v : ℝ ↦ v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v))
        (Ioc u δ) := hcont_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hmono_int : ∫ v in Ioc u δ, (κ / 2) * (v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v)) ≤
        ∫ v in Ioc u δ, -gF v := by
      refine setIntegral_mono_on (hint_exp.const_mul _)
        ((hgF_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).neg) measurableSet_Ioc
        fun v hv ↦ ?_
      have hv0 : 0 < v := hu0.trans hv.1
      have hv_abs : 2 * a / σ ^ 2 * v ≤ |2 * a / σ ^ 2| * δ := (le_abs_self _).trans (by
        rw [abs_mul, abs_of_pos hv0]; exact mul_le_mul_of_nonneg_left hv.2 (abs_nonneg _))
      dsimp [gF]; nlinarith [mul_pos (rpow_pos_of_pos hv0 (2 * a / σ ^ 2 - 2)) (exp_pos (κ / v))]
    have hF_bd : ∫ v in Ioc u δ, v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v) ≤
        (2 / κ) * (u ^ (2 * a / σ ^ 2) * Real.exp (κ / u)) := by
      have h_int_eq : ∫ v in Ioc u δ, -gF v = F u - F δ := by
        rw [integral_neg, ← intervalIntegral.integral_of_le huδ.le, hftc]; ring
      rw [integral_const_mul, h_int_eq] at hmono_int
      have hFδ : 0 < F δ := mul_pos (rpow_pos_of_pos (hu0.trans huδ) _) (exp_pos _)
      have hle0 : (κ / 2) * ∫ v in Ioc u δ, v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v) ≤ F u := by
        linarith
      have hle1 := (le_div_iff₀' (half_pos hκ_pos)).mpr hle0
      refine hle1.trans_eq ?_; dsimp [F]; field_simp [hκ_pos.ne']
    have hker_bd : ∫ v in Ioc u δ, affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v ≤
        (2 * C₀ * Cm) * (2 / κ) * (u ^ (2 * a / σ ^ 2) * Real.exp (κ / u)) := by
      have hle1 : ∫ v in Ioc u δ, affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v ≤
          ∫ v in Ioc u δ, (2 * C₀ * Cm) * (v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v)) := by
        refine setIntegral_mono_on hint_ioc (hint_exp.const_mul _) measurableSet_Ioc fun v hv ↦ ?_
        have hv0 : 0 < v := hu0.trans hv.1
        have hdown := (hδ₁ ⟨hv0, hv.2.trans (min_le_left _ _)⟩).2
        have hparam : -affineDriftParam c σ = κ := by
          dsimp [κ]; rw [affineDriftParam_def, affineDriftScale_def, abs_of_neg hc]; ring
        rw [affineSpeedWeight_eq_liouville a c σ lam hσ hlam hv0, hparam]
        have hnn : 0 ≤ v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v) :=
          mul_nonneg (rpow_nonneg hv0.le _) (exp_pos _).le
        calc affineEigenDown a c σ lam v *
              (Cm * v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v))
            ≤ (2 * C₀) * (Cm * (v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v))) := by
                rw [mul_assoc Cm]
                exact mul_le_mul_of_nonneg_right hdown.le (mul_nonneg hCm_pos.le hnn)
          _ = (2 * C₀ * Cm) * (v ^ (2 * a / σ ^ 2 - 2) * Real.exp (κ / v)) := by ring
      rw [integral_const_mul] at hle1
      exact hle1.trans ((mul_le_mul_of_nonneg_left hF_bd
        (mul_nonneg (mul_nonneg two_pos.le hC₀.le) hCm_pos.le)).trans_eq (by ring))
    have hup_bd : affineEigenUp a c σ lam u ≤
        2 * C_up * u ^ affineBoundaryExp a σ * Real.exp (-κ / u) := by
      have h1 := (hδ₁ ⟨hu0, huδ.le.trans (min_le_left _ _)⟩).1
      rw [div_lt_iff₀ (mul_pos (mul_pos hC_up (rpow_pos_of_pos hu0 _)) (exp_pos _))] at h1
      linarith
    have hpow_u : u ^ affineBoundaryExp a σ * u ^ (2 * a / σ ^ 2) = u ^ 2 := by
      rw [affineBoundaryExp_def, ← rpow_add hu0, ← rpow_two u]; ring_nf
    have hexp_u : Real.exp (-κ / u) * Real.exp (κ / u) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc affineEigenUp a c σ lam u *
          ∫ v in Ioc u δ, affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v
        ≤ (2 * C_up * u ^ affineBoundaryExp a σ * Real.exp (-κ / u)) *
            ((2 * C₀ * Cm) * (2 / κ) * (u ^ (2 * a / σ ^ 2) * Real.exp (κ / u))) :=
            mul_le_mul hup_bd hker_bd (setIntegral_nonneg measurableSet_Ioc fun v hv ↦
              mul_nonneg (affineEigenDown_pos a c σ lam hσ hlam (hu0.trans hv.1)).le
                (affineSpeedWeight_pos a c σ lam hσ hlam (hu0.trans hv.1)).le) (by positivity)
      _ = Chead * ((u ^ affineBoundaryExp a σ * u ^ (2 * a / σ ^ 2)) *
            (Real.exp (-κ / u) * Real.exp (κ / u))) := by dsimp [Chead]; ring
      _ = Chead * u ^ 2 := by rw [hpow_u, hexp_u, mul_one]
  have hterm2 : Tendsto (fun u ↦ affineEigenUp a c σ lam u *
      ∫ v in Ioi u, affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v)
      (𝓝[>] 0) (𝓝 0) := by
    have hcomb := hB_head.add hB_tail; rw [add_zero] at hcomb
    refine hcomb.congr' (eventually_of_mem (Ioo_mem_nhdsGT hδ_pos) fun u hu ↦ ?_)
    have hint_u := integrableOn_Ioi_affineEigenDown_mul_affineSpeedWeight a c σ lam hσ hlam hu.1
    have hsplit_u : ∫ v in Ioi u,
          affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v =
        (∫ v in Ioc u δ, affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v) +
          (∫ v in Ioi δ, affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v) := by
      rw [← Ioc_union_Ioi_eq_Ioi hu.2.le]
      exact setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2)
        measurableSet_Ioi (hint_u.mono_set Ioc_subset_Ioi_self)
        (hint_u.mono_set (Ioi_subset_Ioi hu.2.le))
    dsimp only; rw [hsplit_u, mul_add]
  simpa [add_zero] using (hterm1.add hterm2).congr' (hsplit_ev.mono fun _ h ↦ h.symm)

private lemma affineResolventOp_const_one_linear (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ u ∈ Ioi (0 : ℝ),
      affineResolventOp a c σ lam (fun _ ↦ 1) u =
        1 / lam - (L₀ / (lam * (-affineWronskianConst a c σ lam))) *
          affineEigenDown a c σ lam u := by
  have hCW_neg := affineWronskianConst_neg a c σ lam hσ hlam
  have hCW_pos : 0 < -affineWronskianConst a c σ lam := neg_pos.mpr hCW_neg
  let cK : ℝ := lam * (-affineWronskianConst a c σ lam)
  let μ : ℝ → ℝ := fun x ↦ x ^ (2 * a / σ ^ 2) * Real.exp (-affineDriftParam c σ / x)
  have hA1 : ∀ u ∈ Ioi (0 : ℝ), ∃ L₀ : ℝ,
      Tendsto (fun ε : ℝ ↦ μ ε * deriv (affineEigenUp a c σ lam) ε) (𝓝[>] 0) (𝓝 L₀) ∧
      ∫ v in Ioo (0 : ℝ) u, affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v =
        (μ u * deriv (affineEigenUp a c σ lam) u - L₀) / cK := by
    intro u (hu0 : 0 < u)
    have hint_u := integrableOn_Ioo_affineEigenUp_mul_affineSpeedWeight a c σ lam hσ hlam u
    let L₀ := μ u * deriv (affineEigenUp a c σ lam) u -
      cK * ∫ v in Ioo (0 : ℝ) u, affineEigenUp a c σ lam v * affineSpeedWeight a c σ lam v
    have ht_lim :
        Tendsto (fun ε : ℝ ↦ μ ε * deriv (affineEigenUp a c σ lam) ε) (𝓝[>] 0) (𝓝 L₀) := by
      refine (tendsto_const_nhds.sub
        ((integral_Ioc_tendsto_Ioo_left hu0 hint_u).const_mul cK)).congr'
        (eventually_of_mem (Ioo_mem_nhdsGT hu0) fun ε hε ↦ ?_)
      have hftc := intervalIntegral_affineEigen_mul_speedWeight hσ hlam
        (contDiffOn_affineEigenUp a c σ lam hσ hlam)
        (fun _ hx ↦ affineDiffOp_affineEigenUp a c σ lam hσ hlam hx) hε.1 hε.2.le
        ((integrableOn_Ioc_affineEigenUp_mul_affineSpeedWeight a c σ lam hσ hlam u).mono_set
          (Ioc_subset_Ioc_left hε.1.le))
      dsimp [cK, μ] at hftc ⊢; rw [hftc]; field_simp [hCW_neg.ne, hlam.ne']; ring
    exact ⟨L₀, ht_lim, by dsimp [L₀, cK]; field_simp [hCW_neg.ne, hlam.ne']; ring⟩
  obtain ⟨L₀, hL₀_lim, _⟩ := hA1 1 zero_lt_one
  refine ⟨L₀, ge_of_tendsto hL₀_lim (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦
    mul_nonneg (mul_nonneg (rpow_nonneg hε.le _) (exp_pos _).le)
      (deriv_affineEigenUp_pos a c σ lam hσ hlam hε).le), fun u (hu0 : 0 < u) ↦ ?_⟩
  obtain ⟨Lu, hLu_lim, hAu⟩ := hA1 u hu0
  rw [tendsto_nhds_unique hLu_lim hL₀_lim] at hAu
  have hB_int := integrableOn_Ioi_affineEigenDown_mul_affineSpeedWeight a c σ lam hσ hlam hu0
  have hB_ftc : ∀ᶠ R in atTop, ∫ v in u..R,
      affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v =
      (μ R * deriv (affineEigenDown a c σ lam) R -
        μ u * deriv (affineEigenDown a c σ lam) u) / cK := by
    filter_upwards [eventually_ge_atTop u] with R hR
    exact intervalIntegral_affineEigen_mul_speedWeight hσ hlam
      (contDiffOn_affineEigenDown a c σ lam hσ hlam)
      (fun _ hx ↦ affineDiffOp_affineEigenDown a c σ lam hσ hlam hx) hu0 hR
      (hB_int.mono_set Ioc_subset_Ioi_self)
  have hB_rhs_lim : Tendsto (fun R : ℝ ↦
      (μ R * deriv (affineEigenDown a c σ lam) R -
        μ u * deriv (affineEigenDown a c σ lam) u) / cK)
      atTop (𝓝 ((-μ u * deriv (affineEigenDown a c σ lam) u) / cK)) := by
    simpa [zero_sub] using
      ((tendsto_affineScaleFactor_mul_deriv_down_atTop a c σ lam hσ hlam).sub_const
      (μ u * deriv (affineEigenDown a c σ lam) u)).div_const cK
  have hBu : ∫ v in Ioi u, affineEigenDown a c σ lam v * affineSpeedWeight a c σ lam v =
      (-μ u * deriv (affineEigenDown a c σ lam) u) / cK :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi u hB_int tendsto_id)
      (hB_rhs_lim.congr' (hB_ftc.mono fun _ h ↦ h.symm))
  have hsp := affineResolventOp_eq_split a c σ lam hσ hlam hu0 (f := fun _ ↦ 1)
    aestronglyMeasurable_const ⟨1, Filter.Eventually.of_forall fun _ ↦ by norm_num⟩
  simp only [mul_one] at hsp; rw [hsp, hAu, hBu]
  have hμW : μ u * (-affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) u) =
      -affineWronskianConst a c σ lam := by
    rw [affineWronskian_eq_liouville a c σ lam hσ hlam hu0]
    have hpow : u ^ (2 * a / σ ^ 2) * u ^ (-2 * a / σ ^ 2) = 1 := by
      rw [← rpow_add hu0]; ring_nf; exact rpow_zero u
    have hexp : Real.exp (-affineDriftParam c σ / u) * Real.exp (affineDriftParam c σ / u) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    dsimp [μ]
    calc (u ^ (2 * a / σ ^ 2) * Real.exp (-affineDriftParam c σ / u)) *
          (-(affineWronskianConst a c σ lam * u ^ (-2 * a / σ ^ 2) *
            Real.exp (affineDriftParam c σ / u)))
        = -affineWronskianConst a c σ lam * ((u ^ (2 * a / σ ^ 2) * u ^ (-2 * a / σ ^ 2)) *
            (Real.exp (-affineDriftParam c σ / u) * Real.exp (affineDriftParam c σ / u))) := by ring
      _ = -affineWronskianConst a c σ lam := by rw [hpow, hexp, mul_one, mul_one]
  have hW_eq : affineEigenDown a c σ lam u * deriv (affineEigenUp a c σ lam) u -
      affineEigenUp a c σ lam u * deriv (affineEigenDown a c σ lam) u =
      -affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) u := by
    rw [affineWronskian_apply]; ring
  calc affineEigenDown a c σ lam u * ((μ u * deriv (affineEigenUp a c σ lam) u - L₀) / cK) +
        affineEigenUp a c σ lam u * ((-μ u * deriv (affineEigenDown a c σ lam) u) / cK)
      = (μ u * (affineEigenDown a c σ lam u * deriv (affineEigenUp a c σ lam) u -
            affineEigenUp a c σ lam u * deriv (affineEigenDown a c σ lam) u) -
          L₀ * affineEigenDown a c σ lam u) / cK := by ring
    _ = (-affineWronskianConst a c σ lam - L₀ * affineEigenDown a c σ lam u) / cK := by
          rw [hW_eq, hμW]
    _ = 1 / lam - (L₀ / cK) * affineEigenDown a c σ lam u := by
          dsimp [cK]; field_simp [hlam.ne', hCW_pos.ne', hCW_neg.ne]; ring

/-- Closed-form evaluation of $K_\lambda[1]$ for negative drift $c < 0$:
$K_\lambda[1](u) = \frac{1}{\lambda}\bigl(1 - \psi_\downarrow(u)/\psi_\downarrow(0^+)\bigr)$. -/
theorem affineResolventOp_const_one_of_neg (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : c < 0) {u : ℝ} (hu : 0 < u) :
    affineResolventOp a c σ lam (fun _ ↦ 1) u =
      (1 - affineEigenDown a c σ lam u / affineZeroLimitConst a c σ lam) / lam := by
  obtain ⟨L₀, _, hlin⟩ := affineResolventOp_const_one_linear a c σ lam hσ hlam
  let α : ℝ := L₀ / (lam * (-affineWronskianConst a c σ lam))
  have hC₀_pos : 0 < affineZeroLimitConst a c σ lam :=
    (affineConsts_pos a c σ lam hσ hlam).2.2 hc.ne
  have hlim_rhs : Tendsto (fun v : ℝ ↦ 1 / lam - α * affineEigenDown a c σ lam v)
      (𝓝[>] 0) (𝓝 (1 / lam - α * affineZeroLimitConst a c σ lam)) :=
    tendsto_const_nhds.sub
      ((tendsto_affineEigenDown_zero_of_neg a c σ lam hσ hlam hc).const_mul α)
  have hlim_lhs : Tendsto (fun v : ℝ ↦ 1 / lam - α * affineEigenDown a c σ lam v)
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_affineResolventOp_const_one_zero_of_neg a c σ lam hσ hlam hc).congr'
      (eventually_mem_nhdsWithin.mono fun v (hv : 0 < v) ↦ hlin v hv)
  have heq0 : 1 / lam - α * affineZeroLimitConst a c σ lam = 0 :=
    tendsto_nhds_unique hlim_rhs hlim_lhs
  have hα : α = 1 / (lam * affineZeroLimitConst a c σ lam) := by
    have : α * affineZeroLimitConst a c σ lam = 1 / lam := by linarith
    field_simp [hlam.ne', hC₀_pos.ne'] at this ⊢; linarith
  rw [hlin u hu]
  change 1 / lam - α * affineEigenDown a c σ lam u = _
  rw [hα]; ring

/-- Closed-form evaluation of $K_\lambda[1]$ for non-negative drift $c \ge 0$:
$K_\lambda[1](u) = 1/\lambda$ for all $u > 0$. -/
theorem affineResolventOp_const_one_of_nonneg (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : 0 ≤ c) {u : ℝ} (hu : 0 < u) :
    affineResolventOp a c σ lam (fun _ ↦ 1) u = 1 / lam := by
  obtain ⟨L₀, hL₀_nn, hlin⟩ := affineResolventOp_const_one_linear a c σ lam hσ hlam
  have hCW_pos : 0 < -affineWronskianConst a c σ lam :=
    neg_pos.mpr (affineWronskianConst_neg a c σ lam hσ hlam)
  have hL₀_zero : L₀ = 0 := by
    rcases hL₀_nn.eq_or_lt with h0 | hpos
    · exact h0.symm
    · exfalso
      let α : ℝ := L₀ / (lam * (-affineWronskianConst a c σ lam))
      have hα_pos : 0 < α := div_pos hpos (mul_pos hlam hCW_pos)
      have hev_neg : ∀ᶠ v in 𝓝[>] (0 : ℝ), 1 / lam < α * affineEigenDown a c σ lam v :=
        ((tendsto_affineEigenDown_zero_of_nonneg a c σ lam hσ hlam hc).const_mul_atTop hα_pos
          ).eventually (eventually_gt_atTop (1 / lam))
      obtain ⟨v, hv_pos, hv_gt⟩ := (eventually_mem_nhdsWithin.and hev_neg).exists
      have hK_nn : 0 ≤ affineResolventOp a c σ lam (fun _ ↦ 1) v := by
        rw [affineResolventOp_apply]
        refine setIntegral_nonneg measurableSet_Ioi fun w hw ↦ ?_
        rw [mul_one]; exact affineGreenKernel_nonneg a c σ lam hσ hlam hv_pos hw
      have hv_eq := hlin v hv_pos
      change affineResolventOp a c σ lam (fun _ ↦ 1) v = 1 / lam - α * affineEigenDown a c σ lam v
        at hv_eq
      linarith
  rw [hlin u hu, hL₀_zero, zero_div, zero_mul, sub_zero]

/-- Uniform bound $K_\lambda[1](u) \le 1/\lambda$ for all $c \in \mathbb{R}$ and $u > 0$. -/
theorem affineResolventOp_const_one_le (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) :
    affineResolventOp a c σ lam (fun _ ↦ 1) u ≤ 1 / lam := by
  by_cases hc : c < 0
  · rw [affineResolventOp_const_one_of_neg a c σ lam hσ hlam hc hu]
    have hC₀_pos : 0 < affineZeroLimitConst a c σ lam :=
      (affineConsts_pos a c σ lam hσ hlam).2.2 hc.ne
    have hdiv_pos : 0 ≤ affineEigenDown a c σ lam u / affineZeroLimitConst a c σ lam :=
      div_nonneg (affineEigenDown_pos a c σ lam hσ hlam hu).le hC₀_pos.le
    exact div_le_div_of_nonneg_right (by linarith) hlam.le
  · rw [affineResolventOp_const_one_of_nonneg a c σ lam hσ hlam (not_lt.mp hc) hu]

private lemma abs_affineResolventOp_le_mul_const_one (a c σ lam : ℝ) (hσ : 0 < σ)
    (hlam : 0 < lam) {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    |affineResolventOp a c σ lam f u| ≤ M * affineResolventOp a c σ lam (fun _ ↦ 1) u := by
  have hint_f := integrableOn_affineGreenKernel_mul a c σ lam hσ hlam hu hf_meas ⟨M, hf_bdd⟩
  have hint_G := integrableOn_affineGreenKernel a c σ lam hσ hlam hu
  have h1 : |affineResolventOp a c σ lam f u| ≤
      ∫ v in Ioi (0 : ℝ), M * affineGreenKernel a c σ lam u v := by
    rw [affineResolventOp_apply]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hint_f.norm (hint_G.const_mul M) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hf_bdd] with v hv hfv
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (affineGreenKernel_nonneg a c σ lam hσ hlam hu hv)]
    exact (mul_le_mul_of_nonneg_left hfv
      (affineGreenKernel_nonneg a c σ lam hσ hlam hu hv)).trans_eq (mul_comm _ M)
  refine h1.trans_eq ?_
  rw [integral_const_mul, affineResolventOp_apply]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [mul_one]

/-- Pointwise bound $|K_\lambda[f](u)| \le M / \lambda$ for any a.e.-strongly-measurable $f$
satisfying $|f| \le M$ a.e. on $(0, \infty)$ with $0 \le M$. -/
theorem affineResolventOp_abs_le (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    |affineResolventOp a c σ lam f u| ≤ M / lam :=
  (abs_affineResolventOp_le_mul_const_one a c σ lam hσ hlam hu hf_meas hf_bdd).trans
    ((mul_le_mul_of_nonneg_left (affineResolventOp_const_one_le a c σ lam hσ hlam hu)
      hM_nn).trans_eq (by ring))

/-- Boundary vanishing $K_\lambda[f](u) \to 0$ as $u \to 0^+$ when $c < 0$ for every bounded
a.e.-strongly-measurable function $f$ on $(0, \infty)$. -/
theorem tendsto_affineResolventOp_zero_of_neg (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam)
    (hc : c < 0) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bdd : ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    Tendsto (affineResolventOp a c σ lam f) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hf_bdd
  let M' : ℝ := max M 0
  have hM' : ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M' :=
    hM.mono fun _ hv ↦ hv.trans (le_max_left M 0)
  have hlim : Tendsto (fun u ↦ M' * affineResolventOp a c σ lam (fun _ ↦ 1) u) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_affineResolventOp_const_one_zero_of_neg a c σ lam hσ hlam hc).const_mul M'
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun u (hu : 0 < u) ↦ ?_) hlim)
  simpa only [Real.norm_eq_abs] using
    abs_affineResolventOp_le_mul_const_one a c σ lam hσ hlam hu hf_meas hM'

/-- Euler--Cauchy non-vacuity witness at $(a, c, \sigma, \lambda) = (1, 0, 1, 1)$ evaluating the
speed weight, Green kernel, and constant-input resolvent. -/
theorem affineGreen_zero_drift_witness :
    affineSpeedWeight 1 0 1 1 2 = 2 / 3 ∧
      affineGreenKernel 1 0 1 1 1 2 = 1 / 6 ∧
      affineResolventOp 1 0 1 1 (fun _ ↦ 1) 1 = 1 := by
  have hw := affineWronskian_zero_drift_witness
  have hu := affineEigenUp_zero_drift_witness
  have hm2 : affineSpeedWeight 1 0 1 1 2 = 2 / 3 := by
    rw [affineSpeedWeight_apply, hw.2.2.2]; norm_num
  have hG12 : affineGreenKernel 1 0 1 1 1 2 = 1 / 6 := by
    rw [affineGreenKernel_eq_right 1 0 1 1 (by norm_num), hm2, affineEigenUp_zero_drift,
      affineEigenDown_zero_drift, hu.1, hu.2.1]; norm_num
  have hK1 : affineResolventOp 1 0 1 1 (fun _ ↦ 1) 1 = 1 := by
    simpa using affineResolventOp_const_one_of_nonneg 1 0 1 1 zero_lt_one zero_lt_one le_rfl
      zero_lt_one
  exact ⟨hm2, hG12, hK1⟩

end ConstOneAndBoundaryLimit

end ProbabilityTheory
end
end
