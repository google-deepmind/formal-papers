module

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Weighted Generalized Nonsingular-Kernel Fractional Operators and Integration by Parts

Weighted generalized nonsingular-kernel fractional integrals and derivatives (Caputo–Fabrizio,
Atangana–Baleanu, and weighted Atangana–Baleanu), real interval Sobolev space $H^1(a, b)$,
Volterra second-kind representations, two-sided inversion on $C([a, b])$, boundary-free weighted
integration by parts, and explicit benchmark and sharpness witnesses.

## Main declarations
- `MeasureTheory.genFracPhi`, `MeasureTheory.genFracPsi`, `MeasureTheory.genFracMu`,
  `MeasureTheory.MemIntervalH1`, `MeasureTheory.memIntervalH1_iff_w1p`,
  `MeasureTheory.memIntervalH1_iff_isInH1Interval_ofReal`,
  `MeasureTheory.memIntervalH1_iff_absolutelyContinuousOnInterval`,
  `MeasureTheory.eqOn_zero_Icc_of_integral_mul_contDiff_compactSupport`,
  `MeasureTheory.leftWeightedRLIntegral`, `MeasureTheory.rightWeightedRLIntegral`,
  `MeasureTheory.leftWeightedGenFracIntegral`, `MeasureTheory.rightWeightedGenFracIntegral`,
  `MeasureTheory.leftWeightedGenFracDeriv`, `MeasureTheory.rightWeightedGenFracDeriv`,
  `MeasureTheory.leftWeightedGenFracDeriv_eq_volterra`,
  `MeasureTheory.rightWeightedGenFracDeriv_eq_volterra`,
  `MeasureTheory.leftWeightedGenFracIntegral_leftWeightedGenFracDeriv`,
  `MeasureTheory.leftWeightedGenFracDeriv_leftWeightedGenFracIntegral`,
  `MeasureTheory.rightWeightedGenFracIntegral_rightWeightedGenFracDeriv`,
  `MeasureTheory.rightWeightedGenFracDeriv_rightWeightedGenFracIntegral`,
  `MeasureTheory.integral_mul_leftWeightedGenFracDeriv`,
  `MeasureTheory.integral_mul_rightWeightedGenFracDeriv`.

## References

* Houssine Zine, El Mehdi Lotfi, Delfim F. M. Torres, Noura Yousfi, *A Necessary Optimality
  Condition for Extended Weighted Generalized Fractional Optimal Control Problems*,
  arXiv:2312.10086 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Nat Real Topology

namespace MeasureTheory

/-! ### Normalization Weights -/
section NormalizationWeights
/-- Normalization coefficient $\phi(\alpha) = (1 - \alpha) / B(\alpha)$. -/
noncomputable def genFracPhi (B : ℝ → ℝ) (α : ℝ) : ℝ := (1 - α) / B α
/-- Definitional unfolding of `MeasureTheory.genFracPhi`. -/
lemma genFracPhi_def (B : ℝ → ℝ) (α : ℝ) : genFracPhi B α = (1 - α) / B α := rfl
/-- Normalization coefficient $\psi(\alpha) = \alpha / B(\alpha)$. -/
noncomputable def genFracPsi (B : ℝ → ℝ) (α : ℝ) : ℝ := α / B α
/-- Definitional unfolding of `MeasureTheory.genFracPsi`. -/
lemma genFracPsi_def (B : ℝ → ℝ) (α : ℝ) : genFracPsi B α = α / B α := rfl
/-- Rate ratio $\mu_\alpha = \alpha / (1 - \alpha)$. -/
noncomputable def genFracMu (α : ℝ) : ℝ := α / (1 - α)
/-- Definitional unfolding of `MeasureTheory.genFracMu`. -/
lemma genFracMu_def (α : ℝ) : genFracMu α = α / (1 - α) := rfl
/-- At $\alpha = 0$, $\psi(0) = 0$. -/
@[simp, grind =] theorem genFracPsi_zero (B : ℝ → ℝ) : genFracPsi B 0 = 0 := by
  simp [genFracPsi_def]
/-- At $\alpha = 0$, $\mu_0 = 0$. -/
@[simp, grind =] theorem genFracMu_zero : genFracMu 0 = 0 := by simp [genFracMu_def]
/-- At $\alpha = 0$ with $B(0) = 1$, $\phi(0) = 1$. -/
theorem genFracPhi_zero_of_eq_one {B : ℝ → ℝ} (hB : B 0 = 1) : genFracPhi B 0 = 1 := by
  simp [genFracPhi_def, hB]
/-- Positivity of $\phi(\alpha)$ for $\alpha < 1$ and $B(\alpha) > 0$. -/
theorem genFracPhi_pos {B : ℝ → ℝ} {α : ℝ} (hα : α < 1) (hB : 0 < B α) : 0 < genFracPhi B α :=
  div_pos (sub_pos.mpr hα) hB
/-- Nonvanishing of $\phi(\alpha)$ when $\alpha \ne 1$ and $B(\alpha) \ne 0$. -/
theorem genFracPhi_ne_zero {B : ℝ → ℝ} {α : ℝ} (hα : α ≠ 1) (hB : B α ≠ 0) : genFracPhi B α ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hα.symm) hB
/-- Nonnegativity of $\psi(\alpha)$ for $\alpha \ge 0$ and $B(\alpha) \ge 0$. -/
theorem genFracPsi_nonneg {B : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) (hB : 0 ≤ B α) : 0 ≤ genFracPsi B α :=
  div_nonneg hα hB
/-- Nonnegativity of $\mu_\alpha$ for $\alpha \in [0, 1)$. -/
theorem genFracMu_nonneg {α : ℝ} (hα : α ∈ Ico 0 1) : 0 ≤ genFracMu α :=
  div_nonneg hα.1 (sub_pos.mpr hα.2).le
/-- Strict positivity of $\mu_\alpha$ for $\alpha \in (0, 1)$. -/
theorem genFracMu_pos {α : ℝ} (hα : α ∈ Ioo 0 1) : 0 < genFracMu α :=
  div_pos hα.1 (sub_pos.mpr hα.2)
/-- Quotient relation $\psi(\alpha) / \phi(\alpha) = \mu_\alpha$ when $B(\alpha) \ne 0$. -/
theorem genFracPsi_div_genFracPhi {B : ℝ → ℝ} {α : ℝ} (hB : B α ≠ 0) :
    genFracPsi B α / genFracPhi B α = genFracMu α := by
  rw [genFracPsi_def, genFracPhi_def, genFracMu_def]; field_simp [hB]
/-- Product relation $\phi(\alpha) \cdot \mu_\alpha = \psi(\alpha)$ when $\alpha \ne 1$. -/
theorem genFracPhi_mul_genFracMu {B : ℝ → ℝ} {α : ℝ} (hα : α ≠ 1) :
    genFracPhi B α * genFracMu α = genFracPsi B α := by
  rw [genFracPhi_def, genFracMu_def, genFracPsi_def]; field_simp [sub_ne_zero.mpr hα.symm]
end NormalizationWeights

/-! ### Real Interval Sobolev Space $H^1(a, b)$ and Du Bois–Reymond Lemma -/
section IntervalH1
/-- Membership predicate for the real interval Sobolev space $H^1(a, b)$: functions continuous on
$[a, b]$ belonging to $L^2(a, b)$ with a weak derivative in $L^2(a, b)$. -/
def MemIntervalH1 (a b : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Icc a b) ∧ ∃ y' : ℝ → ℝ,
    MemLp y 2 (volume.restrict (Ioo a b)) ∧ MemLp y' 2 (volume.restrict (Ioo a b)) ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ y y' 1
/-- Definitional unfolding equivalence for `MeasureTheory.MemIntervalH1`. -/
theorem memIntervalH1_iff {a b : ℝ} {y : ℝ → ℝ} :
    MemIntervalH1 a b y ↔ ContinuousOn y (Icc a b) ∧ ∃ y' : ℝ → ℝ,
      MemLp y 2 (volume.restrict (Ioo a b)) ∧ MemLp y' 2 (volume.restrict (Ioo a b)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ y y' 1 := Iff.rfl
private lemma memLp_of_continuousOn_Icc_real {a b : ℝ} {y : ℝ → ℝ} (hy : ContinuousOn y (Icc a b)) :
    MemLp y 2 (volume.restrict (Ioo a b)) := by
  rw [memLp_two_iff_integrable_sq_norm
    ((hy.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
  exact ((hy.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
private lemma memLp_ofReal_iff {μ : Measure ℝ} {f : ℝ → ℝ} :
    MemLp (fun t ↦ (f t : ℂ)) 2 μ ↔ MemLp f 2 μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm : AEStronglyMeasurable f μ :=
      Complex.reCLM.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    simpa only [Complex.norm_real] using
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  · have hm : AEStronglyMeasurable (fun t ↦ (f t : ℂ)) μ :=
      Complex.ofRealCLM.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    simpa only [Complex.norm_real] using
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
/-- Real-to-complex compatibility bridge: $y \in H^1(a, b)$ iff its complexification
$t \mapsto (y(t) : \mathbb{C})$ belongs to `TauCeti.IsInH1Interval a b`. -/
theorem memIntervalH1_iff_isInH1Interval_ofReal {a b : ℝ} {y : ℝ → ℝ} :
    MemIntervalH1 a b y ↔ TauCeti.IsInH1Interval a b (fun t ↦ (y t : ℂ)) := by
  rw [memIntervalH1_iff, TauCeti.isInH1Interval_iff]; constructor
  · rintro ⟨hyc, y', _, hy'lp, hwd⟩
    refine ⟨Complex.continuous_ofReal.comp_continuousOn hyc, fun t ↦ (y' t : ℂ), ?_,
      memLp_ofReal_iff.mpr hy'lp⟩
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hwd.clm_comp Complex.ofRealCLM
  · rintro ⟨hyc, w', hwd, hw'lp⟩
    have hyc_re : ContinuousOn y (Icc a b) := by
      simpa only [Function.comp_def, Complex.ofReal_re] using
        Complex.continuous_re.comp_continuousOn hyc
    refine ⟨hyc_re, fun t ↦ (w' t).re, memLp_of_continuousOn_Icc_real hyc_re, ?_, ?_⟩
    · have hm : AEStronglyMeasurable (fun t ↦ (w' t).re) (volume.restrict (Ioo a b)) :=
        Complex.reCLM.continuous.comp_aestronglyMeasurable hw'lp.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hm]
      refine ((memLp_two_iff_integrable_sq_norm hw'lp.aestronglyMeasurable).1 hw'lp).mono'
        (hm.norm.pow 2) (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (w' t)) 2).trans_eq'
        (by rw [sq_abs])
    · simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
        hwd.clm_comp Complex.reCLM
/-- Continuous-representative bridge for $a < b$: $y \in H^1(a, b)$ iff $y$ is continuous on
$[a, b]$ and agrees on $[a, b]$ with `TauCeti.W1p.intervalRepresentativeL hab u` for some
$u \in W^{1, 2}(a, b)$. -/
theorem memIntervalH1_iff_w1p {a b : ℝ} (hab : a < b) {y : ℝ → ℝ} :
    MemIntervalH1 a b y ↔ ContinuousOn y (Icc a b) ∧
      ∃ u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
        ∀ t : Icc a b, TauCeti.W1p.intervalRepresentativeL hab u t = y t.val := by
  constructor
  · rintro ⟨hyc, y', hylp, hy'lp, hwd⟩
    refine ⟨hyc, ?_⟩
    let D : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (y' t)
    have hD_lp : MemLp D 2 (volume.restrict (Ioo a b)) := by
      have hm : AEStronglyMeasurable D (volume.restrict (Ioo a b)) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ 1).continuous.comp_aestronglyMeasurable
          hy'lp.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hm]
      exact ((memLp_two_iff_integrable_sq_norm hy'lp.aestronglyMeasurable).1 hy'lp).congr
        (Eventually.of_forall fun t ↦ by simp [D])
    have hwf : TauCeti.HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ y D := by
      rw [TauCeti.hasWeakFDerivOn_iff]; intro v; have hs := hwd.smul_direction v
      change TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ y
        (fun x ↦ v * y' x) (v * 1) at hs
      rw [mul_one] at hs
      simpa only [D, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
        mul_comm v] using hs
    obtain ⟨u, hu, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hylp hD_lp hwf
    let w : C(Icc a b, ℝ) := ⟨fun s ↦ y s.val, hyc.domRestrict⟩
    have heq : TauCeti.W1p.intervalRepresentativeL hab u = w :=
      (TauCeti.W1p.intervalRepresentativeL_eq_iff hab u w).2 <| by
        filter_upwards [hu, ae_restrict_mem measurableSet_Ioo] with s hs hm
        rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hm)]; exact hs
    exact ⟨u, fun t ↦ congrArg (fun g : C(Icc a b, ℝ) ↦ g t) heq⟩
  · rintro ⟨hyc, u, hu⟩
    have hwd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ y
        (TauCeti.W1p.gradient u) 1 := by
      have hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          (TauCeti.W1p.value u) (TauCeti.W1p.gradient u) 1 := by
        simpa using (TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
      refine hw.congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u,
        ae_restrict_mem measurableSet_Ioo] with t ht hm
      rw [ht]; simpa only [projIcc_of_mem hab.le (Ioo_subset_Icc_self hm)] using
        hu ⟨t, Ioo_subset_Icc_self hm⟩
    exact ⟨hyc, TauCeti.W1p.gradient u, memLp_of_continuousOn_Icc_real hyc, Lp.memLp _, hwd⟩
/-- Absolute-continuity bridge for $a \le b$: $y \in H^1(a, b)$ iff $y$ is absolutely continuous
on $[a, b]$ and `deriv y` belongs to $L^2(a, b)$. -/
theorem memIntervalH1_iff_absolutelyContinuousOnInterval {a b : ℝ} (hab : a ≤ b) {y : ℝ → ℝ} :
    MemIntervalH1 a b y ↔
      AbsolutelyContinuousOnInterval y a b ∧ MemLp (deriv y) 2 (volume.restrict (Ioo a b)) := by
  rw [memIntervalH1_iff_isInH1Interval_ofReal,
    TauCeti.isInH1Interval_iff_absolutelyContinuousOnInterval hab]
  have hderiv : deriv (fun t ↦ (y t : ℂ)) = fun t ↦ Complex.ofReal (deriv y t) := by
    ext t; by_cases hy : DifferentiableAt ℝ y t
    · simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hy.hasDerivAt).deriv
    · have hcy : ¬ DifferentiableAt ℝ (fun s ↦ (y s : ℂ)) t := fun hc ↦ hy (by
        simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
          Complex.reCLM.differentiableAt.comp t hc)
      rw [deriv_zero_of_not_differentiableAt hcy, deriv_zero_of_not_differentiableAt hy,
        Complex.ofReal_zero]
  rw [← Complex.isometry_ofReal.absolutelyContinuousOnInterval_comp_iff, hderiv, memLp_ofReal_iff]
  rfl
/-- Every function in $H^1(a, b)$ is continuous on $[a, b]$. -/
theorem MemIntervalH1.continuousOn {a b : ℝ} {y : ℝ → ℝ} (hy : MemIntervalH1 a b y) :
    ContinuousOn y (Icc a b) := hy.1
/-- Every function in $H^1(a, b)$ belongs to $L^2(a, b)$. -/
theorem MemIntervalH1.memLp {a b : ℝ} {y : ℝ → ℝ} (hy : MemIntervalH1 a b y) :
    MemLp y 2 (volume.restrict (Ioo a b)) := memLp_of_continuousOn_Icc_real hy.1
/-- Every function in $H^1(a, b)$ is integrable on $(a, b)$. -/
theorem MemIntervalH1.integrableOn {a b : ℝ} {y : ℝ → ℝ} (hy : MemIntervalH1 a b y) :
    IntegrableOn y (Ioo a b) volume := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  exact hy.memLp.integrable one_le_two
/-- For $a \le b$, every function in $H^1(a, b)$ is interval integrable on $a..b$. -/
theorem MemIntervalH1.intervalIntegrable {a b : ℝ} (hab : a ≤ b) {y : ℝ → ℝ}
    (hy : MemIntervalH1 a b y) : IntervalIntegrable y volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hy.integrableOn
/-- The zero function belongs to $H^1(a, b)$. -/
theorem memIntervalH1_zero (a b : ℝ) : MemIntervalH1 a b 0 :=
  memIntervalH1_iff_isInH1Interval_ofReal.mpr (TauCeti.isInH1Interval_zero a b)
/-- Every constant function belongs to $H^1(a, b)$. -/
theorem memIntervalH1_const (a b c : ℝ) : MemIntervalH1 a b (fun _ ↦ c) :=
  memIntervalH1_iff_isInH1Interval_ofReal.mpr (TauCeti.isInH1Interval_const a b c)
/-- $H^1(a, b)$ is closed under addition. -/
theorem MemIntervalH1.add {a b : ℝ} {u v : ℝ → ℝ}
    (hu : MemIntervalH1 a b u) (hv : MemIntervalH1 a b v) : MemIntervalH1 a b (u + v) := by
  rw [memIntervalH1_iff_isInH1Interval_ofReal] at hu hv ⊢
  rw [show (fun t ↦ ((u + v) t : ℂ)) = (fun t ↦ (u t : ℂ)) + fun t ↦ (v t : ℂ) from
    funext fun _ ↦ by simp]; exact hu.add hv
/-- $H^1(a, b)$ is closed under negation. -/
theorem MemIntervalH1.neg {a b : ℝ} {u : ℝ → ℝ} (hu : MemIntervalH1 a b u) :
    MemIntervalH1 a b (-u) := by
  rw [memIntervalH1_iff_isInH1Interval_ofReal] at hu ⊢
  rw [show (fun t ↦ ((-u) t : ℂ)) = -fun t ↦ (u t : ℂ) from funext fun _ ↦ by simp]; exact hu.neg
/-- $H^1(a, b)$ is closed under subtraction. -/
theorem MemIntervalH1.sub {a b : ℝ} {u v : ℝ → ℝ}
    (hu : MemIntervalH1 a b u) (hv : MemIntervalH1 a b v) : MemIntervalH1 a b (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg
/-- $H^1(a, b)$ is closed under real scalar multiplication. -/
theorem MemIntervalH1.const_smul {a b : ℝ} {u : ℝ → ℝ} (hu : MemIntervalH1 a b u) (c : ℝ) :
    MemIntervalH1 a b (c • u) := by
  rw [memIntervalH1_iff_isInH1Interval_ofReal] at hu ⊢
  rw [show (fun t ↦ ((c • u) t : ℂ)) = (c : ℂ) • fun t ↦ (u t : ℂ) from
    funext fun _ ↦ by simp]; exact hu.const_smul (c : ℂ)
/-- Every $C^1$ function on $[a, b]$ belongs to $H^1(a, b)$. -/
theorem memIntervalH1_of_contDiffOn {a b : ℝ} {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Icc a b)) :
    MemIntervalH1 a b y := memIntervalH1_iff_isInH1Interval_ofReal.mpr <|
  TauCeti.isInH1Interval_of_contDiffOn (Complex.ofRealCLM.contDiff.comp_contDiffOn hy)
/-- Every globally $C^1$ function $\mathbb{R} \to \mathbb{R}$ belongs to $H^1(a, b)$. -/
theorem memIntervalH1_of_contDiff {a b : ℝ} {y : ℝ → ℝ} (hy : ContDiff ℝ 1 y) :
    MemIntervalH1 a b y := memIntervalH1_of_contDiffOn hy.contDiffOn
private lemma memLp_mul_of_memLp_continuousOn {a b : ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hg : ContinuousOn g (Icc a b)) :
    MemLp (fun x ↦ f x * g x) 2 (volume.restrict (Ioo a b)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hm : AEStronglyMeasurable (fun x ↦ f x * g x) (volume.restrict (Ioo a b)) :=
    hf.aestronglyMeasurable.mul
      ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf |>.const_mul
    (M ^ 2)).mono' (hm.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, mul_comm (M ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hM x (Ioo_subset_Icc_self hx)) 2) (sq_nonneg _)
/-- For $a \le b$, $H^1(a, b)$ is closed under pointwise multiplication. -/
theorem MemIntervalH1.mul {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu : MemIntervalH1 a b u) (hv : MemIntervalH1 a b v) :
    MemIntervalH1 a b (fun x ↦ u x * v x) := by
  rw [memIntervalH1_iff_isInH1Interval_ofReal] at hu hv ⊢
  rw [TauCeti.isInH1Interval_iff_absolutelyContinuousOnInterval hab]
  have hprod : AbsolutelyContinuousOnInterval (fun x ↦ ((u x * v x : ℝ) : ℂ)) a b := by
    rw [show (fun x ↦ ((u x * v x : ℝ) : ℂ)) =
      (fun p : ℂ × ℂ ↦ p.1 * p.2) ∘ fun x ↦ ((u x : ℂ), (v x : ℂ)) from funext fun _ ↦ by simp]
    exact ((hu.absolutelyContinuousOnInterval hab).prodMk
      (hv.absolutelyContinuousOnInterval hab)).comp_of_contDiffAt fun _ _ ↦ contDiff_mul.contDiffAt
  refine ⟨hprod, ?_⟩
  have hae : deriv (fun x ↦ ((u x * v x : ℝ) : ℂ)) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ deriv (fun t ↦ (u t : ℂ)) x * (v x : ℂ) +
        deriv (fun t ↦ (v t : ℂ)) x * (u x : ℂ) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hu.ae_hasDerivAt hab, hv.ae_hasDerivAt hab] with x hxu hxv hxI
    have hx_uoc : x ∈ uIoc a b := uIoc_of_le hab ▸ Ioo_subset_Ioc_self hxI
    rw [show (fun t ↦ ((u t * v t : ℝ) : ℂ)) = ((fun t ↦ (u t : ℂ)) * fun t ↦ (v t : ℂ)) from
      funext fun _ ↦ by simp, ((hxu hx_uoc).mul (hxv hx_uoc)).deriv]; ring
  exact ((memLp_mul_of_memLp_continuousOn hu.memLp_deriv hv.continuousOn).add
    (memLp_mul_of_memLp_continuousOn hv.memLp_deriv hu.continuousOn)).ae_eq hae.symm
/-- For $a \le b$, $f \in H^1(a, b)$, and $w \in C^1([a, b])$ strictly positive on $[a, b]$, the
quotient $f / w^2$ belongs to $H^1(a, b)$. -/
theorem MemIntervalH1.div_sq_of_contDiffOn_pos {a b : ℝ} (hab : a ≤ b) {f w : ℝ → ℝ}
    (hf : MemIntervalH1 a b f) (hw : ContDiffOn ℝ 1 w (Icc a b))
    (hwpos : ∀ x ∈ Icc a b, 0 < w x) : MemIntervalH1 a b (fun x ↦ f x / w x ^ 2) := by
  have hinv : MemIntervalH1 a b (fun x ↦ (w x ^ 2)⁻¹) :=
    memIntervalH1_of_contDiffOn ((hw.pow 2).inv fun x hx ↦ pow_ne_zero 2 (hwpos x hx).ne')
  simpa only [div_eq_mul_inv] using hf.mul hab hinv
/-- **Fundamental lemma of the calculus of variations on $[a, b]$**: if $a < b$, $F$ is
continuous on $[a, b]$, and $\int_a^b F(t)\,\eta(t)\,\mathrm{d}t = 0$ for every
$\eta \in C^1(\mathbb{R})$ vanishing outside $(a, b)$, then $F(t) = 0$ for all $t \in [a, b]$. -/
theorem eqOn_zero_Icc_of_integral_mul_contDiff_compactSupport {a b : ℝ} (hab : a < b)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a b))
    (horth : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → (∀ t ∉ Ioo a b, η t = 0) →
      ∫ t in a..b, F t * η t = 0) :
    ∀ t ∈ Icc a b, F t = 0 := by
  have hF_Ioo : ∀ y ∈ Ioo a b, F y = 0 := fun y hy ↦ by
    by_contra hne
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.1 <|
      ((hF.continuousAt (Icc_mem_nhds hy.1 hy.2)).mul continuousAt_const).eventually
        (Ioi_mem_nhds (a := (0 : ℝ)) (mul_self_pos.mpr hne))
    set r := min (δ / 2) (min ((y - a) / 2) ((b - y) / 2))
    have hrpos : 0 < r := lt_min (by linarith) (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
    set x₁ := y - r; set x₂ := y + r
    have hr1 : r ≤ (y - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr2 : r ≤ (b - y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    let η : ℝ → ℝ := fun t ↦ F y * (TauCeti.quarticBump x₁ x₂ t).re
    have hη_cd : ContDiff ℝ 1 η :=
      contDiff_const.mul (Complex.reCLM.contDiff.comp (TauCeti.contDiff_quarticBump (by linarith)))
    have hzero : ∫ t in a..b, F t * η t = 0 := horth η hη_cd fun t ht ↦ by
      have hnot : t ∉ Icc x₁ x₂ := fun hm ↦ ht ⟨by linarith [hy.1, hm.1], by linarith [hy.2, hm.2]⟩
      simp only [η, TauCeti.quarticBump_eq_zero_of_notMem hnot, Complex.zero_re, mul_zero]
    have hnonneg : ∀ t ∈ Ioc a b, 0 ≤ F t * η t := fun t _ ↦ by
      by_cases ht : t ∈ Icc x₁ x₂
      · have hdist : dist t y < δ := by
          rw [Real.dist_eq, abs_lt]; have : r ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [ht.1, ht.2]
        have hre_nn : 0 ≤ (TauCeti.quarticBump x₁ x₂ t).re := by
          rw [TauCeti.quarticBump_apply, ite_eq_left_iff.2 (fun hn ↦ (hn ht).elim),
            Complex.ofReal_re]; exact sq_nonneg _
        calc 0 ≤ (F t * F y) * (TauCeti.quarticBump x₁ x₂ t).re := mul_nonneg (hδ hdist).le hre_nn
          _ = F t * η t := by simp only [η]; ring
      · simp only [η, TauCeti.quarticBump_eq_zero_of_notMem ht, Complex.zero_re, mul_zero, le_refl]
    have hstrict : 0 < ∫ t in a..b, F t * η t :=
      intervalIntegral.integral_pos hab (hF.mul hη_cd.continuous.continuousOn) hnonneg
        ⟨y, Ioo_subset_Icc_self hy, by
          calc 0 < (F y * F y) * (TauCeti.quarticBump x₁ x₂ y).re := mul_pos (mul_self_pos.mpr hne)
                (TauCeti.quarticBump_re_pos ⟨by linarith, by linarith⟩)
            _ = F y * η y := by simp only [η]; ring⟩
    linarith
  exact fun t ht ↦ by
    by_cases ht_oo : t ∈ Ioo a b
    · exact hF_Ioo t ht_oo
    · have hne : (𝓝[Ioo a b] t).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ht)
      exact tendsto_nhds_unique (((hF t ht).mono_left
        (nhdsWithin_mono t Ioo_subset_Icc_self)).congr'
        (eventually_nhdsWithin_of_forall hF_Ioo)) tendsto_const_nhds
end IntervalH1

/-! ### Weighted Generalized Fractional Operators -/
section WeightedGenFracDefs
/-- Left-weighted Riemann–Liouville fractional integral of order $\beta$ with weight $w$. -/
noncomputable def leftWeightedRLIntegral (β a : ℝ) (w f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.Gamma β)⁻¹ * (w x)⁻¹ * ∫ s in Ioo a x, (x - s) ^ (β - 1) * (w s * f s)
/-- Definitional unfolding of `MeasureTheory.leftWeightedRLIntegral`. -/
lemma leftWeightedRLIntegral_def (β a : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    leftWeightedRLIntegral β a w f x =
      (Real.Gamma β)⁻¹ * (w x)⁻¹ * ∫ s in Ioo a x, (x - s) ^ (β - 1) * (w s * f s) := rfl
/-- Right-weighted Riemann–Liouville fractional integral of order $\beta$ with weight $w$. -/
noncomputable def rightWeightedRLIntegral (β b : ℝ) (w f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.Gamma β)⁻¹ * (w x)⁻¹ * ∫ s in Ioo x b, (s - x) ^ (β - 1) * (w s * f s)
/-- Definitional unfolding of `MeasureTheory.rightWeightedRLIntegral`. -/
lemma rightWeightedRLIntegral_def (β b : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    rightWeightedRLIntegral β b w f x =
      (Real.Gamma β)⁻¹ * (w x)⁻¹ * ∫ s in Ioo x b, (s - x) ^ (β - 1) * (w s * f s) := rfl
/-- Left-weighted generalized fractional integral of parameters $(\alpha, \beta)$. -/
noncomputable def leftWeightedGenFracIntegral (B : ℝ → ℝ) (α β a : ℝ) (w f : ℝ → ℝ) (x : ℝ) : ℝ :=
  genFracPhi B α * f x + genFracPsi B α * leftWeightedRLIntegral β a w f x
/-- Definitional unfolding of `MeasureTheory.leftWeightedGenFracIntegral`. -/
lemma leftWeightedGenFracIntegral_def (B : ℝ → ℝ) (α β a : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    leftWeightedGenFracIntegral B α β a w f x =
      genFracPhi B α * f x + genFracPsi B α * leftWeightedRLIntegral β a w f x := rfl
/-- Right-weighted generalized fractional integral of parameters $(\alpha, \beta)$. -/
noncomputable def rightWeightedGenFracIntegral (B : ℝ → ℝ) (α β b : ℝ) (w f : ℝ → ℝ) (x : ℝ) : ℝ :=
  genFracPhi B α * f x + genFracPsi B α * rightWeightedRLIntegral β b w f x
/-- Definitional unfolding of `MeasureTheory.rightWeightedGenFracIntegral`. -/
lemma rightWeightedGenFracIntegral_def (B : ℝ → ℝ) (α β b : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    rightWeightedGenFracIntegral B α β b w f x =
      genFracPhi B α * f x + genFracPsi B α * rightWeightedRLIntegral β b w f x := rfl
/-- Left-weighted generalized fractional derivative in the Riemann–Liouville sense on $[a, b]$. -/
noncomputable def leftWeightedGenFracDeriv (B : ℝ → ℝ) (α β a b : ℝ) (w f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (genFracPhi B α)⁻¹ * (w x)⁻¹ * derivWithin (fun y ↦ ∫ s in a..y,
    w s * f s * Real.mittagLefflerOne β (-genFracMu α * (y - s) ^ β)) (Icc a b) x
/-- Definitional unfolding of `MeasureTheory.leftWeightedGenFracDeriv`. -/
lemma leftWeightedGenFracDeriv_def (B : ℝ → ℝ) (α β a b : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    leftWeightedGenFracDeriv B α β a b w f x = (genFracPhi B α)⁻¹ * (w x)⁻¹ * derivWithin
      (fun y ↦ ∫ s in a..y, w s * f s * Real.mittagLefflerOne β (-genFracMu α * (y - s) ^ β))
      (Icc a b) x := rfl
/-- Right-weighted generalized fractional derivative in the Riemann–Liouville sense on $[a, b]$. -/
noncomputable def rightWeightedGenFracDeriv (B : ℝ → ℝ) (α β a b : ℝ) (w f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(genFracPhi B α)⁻¹ * (w x)⁻¹ * derivWithin (fun y ↦ ∫ s in y..b,
    w s * f s * Real.mittagLefflerOne β (-genFracMu α * (s - y) ^ β)) (Icc a b) x
/-- Definitional unfolding of `MeasureTheory.rightWeightedGenFracDeriv`. -/
lemma rightWeightedGenFracDeriv_def (B : ℝ → ℝ) (α β a b : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    rightWeightedGenFracDeriv B α β a b w f x = -(genFracPhi B α)⁻¹ * (w x)⁻¹ * derivWithin
      (fun y ↦ ∫ s in y..b, w s * f s * Real.mittagLefflerOne β (-genFracMu α * (s - y) ^ β))
      (Icc a b) x := rfl
end WeightedGenFracDefs

/-! ### Basic Properties, Time-Reversal Duality, Linearity, and Specializations -/
section BasicProperties
private lemma rev_mem_Icc {a b t : ℝ} (ht : t ∈ Icc a b) : a + b - t ∈ Icc a b :=
  ⟨by linarith [ht.2], by linarith [ht.1]⟩
private lemma continuousOn_rev_Icc {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t ↦ f (a + b - t)) (Icc a b) :=
  hf.comp (continuous_const.sub continuous_id).continuousOn fun _ ht ↦ rev_mem_Icc ht
/-- Rewrite of `leftWeightedRLIntegral` in terms of `riemannLiouvilleIntegral`. -/
theorem leftWeightedRLIntegral_eq_riemannLiouvilleIntegral (β a : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    leftWeightedRLIntegral β a w f x =
      (w x)⁻¹ * riemannLiouvilleIntegral β a (fun s ↦ w s * f s) x := by
  rw [leftWeightedRLIntegral_def, riemannLiouvilleIntegral_def,
    mul_comm (Real.Gamma β)⁻¹ (w x)⁻¹, mul_assoc (w x)⁻¹]
  congr 1; rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [smul_eq_mul, div_eq_mul_inv]; ring
/-- Vanishing of `leftWeightedRLIntegral` for $x \le a$. -/
theorem leftWeightedRLIntegral_of_le {β a x : ℝ} (h : x ≤ a) (w f : ℝ → ℝ) :
    leftWeightedRLIntegral β a w f x = 0 := by
  rw [leftWeightedRLIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty, mul_zero]
/-- Vanishing of `leftWeightedRLIntegral` at the left endpoint $x = a$. -/
@[simp, grind =] theorem leftWeightedRLIntegral_same (β a : ℝ) (w f : ℝ → ℝ) :
    leftWeightedRLIntegral β a w f a = 0 := leftWeightedRLIntegral_of_le le_rfl w f
/-- Vanishing of `rightWeightedRLIntegral` for $b \le x$. -/
theorem rightWeightedRLIntegral_of_le {β b x : ℝ} (h : b ≤ x) (w f : ℝ → ℝ) :
    rightWeightedRLIntegral β b w f x = 0 := by
  rw [rightWeightedRLIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty, mul_zero]
/-- Vanishing of `rightWeightedRLIntegral` at the right endpoint $x = b$. -/
@[simp, grind =] theorem rightWeightedRLIntegral_same (β b : ℝ) (w f : ℝ → ℝ) :
    rightWeightedRLIntegral β b w f b = 0 := rightWeightedRLIntegral_of_le le_rfl w f
/-- Interval-integral rewrite of `leftWeightedRLIntegral` for $a \le x$. -/
theorem leftWeightedRLIntegral_eq_intervalIntegral {β a x : ℝ} (hax : a ≤ x) (w f : ℝ → ℝ) :
    leftWeightedRLIntegral β a w f x =
      (Real.Gamma β)⁻¹ * (w x)⁻¹ * ∫ s in a..x, (x - s) ^ (β - 1) * (w s * f s) := by
  rw [leftWeightedRLIntegral_def, intervalIntegral.integral_of_le hax, integral_Ioc_eq_integral_Ioo]
/-- Interval-integral rewrite of `rightWeightedRLIntegral` for $x \le b$. -/
theorem rightWeightedRLIntegral_eq_intervalIntegral {β b x : ℝ} (hxb : x ≤ b) (w f : ℝ → ℝ) :
    rightWeightedRLIntegral β b w f x =
      (Real.Gamma β)⁻¹ * (w x)⁻¹ * ∫ s in x..b, (s - x) ^ (β - 1) * (w s * f s) := by
  rw [rightWeightedRLIntegral_def, intervalIntegral.integral_of_le hxb,
    integral_Ioc_eq_integral_Ioo]
/-- On $(a, b)$, `leftWeightedGenFracDeriv` agrees with the ordinary derivative. -/
theorem leftWeightedGenFracDeriv_eq_deriv_of_mem_Ioo {B : ℝ → ℝ} {α β a b x : ℝ}
    (hx : x ∈ Ioo a b) (w f : ℝ → ℝ) :
    leftWeightedGenFracDeriv B α β a b w f x = (genFracPhi B α)⁻¹ * (w x)⁻¹ *
      deriv (fun y ↦ ∫ s in a..y,
        w s * f s * Real.mittagLefflerOne β (-genFracMu α * (y - s) ^ β)) x := by
  rw [leftWeightedGenFracDeriv_def, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
/-- On $(a, b)$, `rightWeightedGenFracDeriv` agrees with the ordinary derivative. -/
theorem rightWeightedGenFracDeriv_eq_deriv_of_mem_Ioo {B : ℝ → ℝ} {α β a b x : ℝ}
    (hx : x ∈ Ioo a b) (w f : ℝ → ℝ) :
    rightWeightedGenFracDeriv B α β a b w f x = -(genFracPhi B α)⁻¹ * (w x)⁻¹ *
      deriv (fun y ↦ ∫ s in y..b,
        w s * f s * Real.mittagLefflerOne β (-genFracMu α * (s - y) ^ β)) x := by
  rw [rightWeightedGenFracDeriv_def, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
/-- Congruence on $[a, b]$ for `leftWeightedGenFracIntegral`. -/
theorem leftWeightedGenFracIntegral_congrOn {B : ℝ → ℝ} {α β a b x : ℝ} {w f₁ f₂ : ℝ → ℝ}
    (h : EqOn f₁ f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    leftWeightedGenFracIntegral B α β a w f₁ x = leftWeightedGenFracIntegral B α β a w f₂ x := by
  rw [leftWeightedGenFracIntegral_def, leftWeightedGenFracIntegral_def, h hx,
    leftWeightedRLIntegral_def, leftWeightedRLIntegral_def]
  congr 3; exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [h ⟨hs.1.le, hs.2.le.trans hx.2⟩]
/-- Congruence on $[a, b]$ for `rightWeightedGenFracIntegral`. -/
theorem rightWeightedGenFracIntegral_congrOn {B : ℝ → ℝ} {α β a b x : ℝ} {w f₁ f₂ : ℝ → ℝ}
    (h : EqOn f₁ f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    rightWeightedGenFracIntegral B α β b w f₁ x = rightWeightedGenFracIntegral B α β b w f₂ x := by
  rw [rightWeightedGenFracIntegral_def, rightWeightedGenFracIntegral_def, h hx,
    rightWeightedRLIntegral_def, rightWeightedRLIntegral_def]
  congr 3; exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [h ⟨hx.1.trans hs.1.le, hs.2.le⟩]
/-- Congruence on $[a, b]$ for `leftWeightedGenFracDeriv`. -/
theorem leftWeightedGenFracDeriv_congrOn {B : ℝ → ℝ} {α β a b x : ℝ} {w f₁ f₂ : ℝ → ℝ}
    (h : EqOn f₁ f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    leftWeightedGenFracDeriv B α β a b w f₁ x = leftWeightedGenFracDeriv B α β a b w f₂ x := by
  rw [leftWeightedGenFracDeriv_def, leftWeightedGenFracDeriv_def]; congr 1
  refine derivWithin_congr (fun y (hy : y ∈ Icc a b) ↦ ?_) ?_
  · exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hy.1] at hs; rw [h ⟨hs.1, hs.2.trans hy.2⟩]
  · exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs; rw [h ⟨hs.1, hs.2.trans hx.2⟩]
/-- Congruence on $[a, b]$ for `rightWeightedGenFracDeriv`. -/
theorem rightWeightedGenFracDeriv_congrOn {B : ℝ → ℝ} {α β a b x : ℝ} {w f₁ f₂ : ℝ → ℝ}
    (h : EqOn f₁ f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    rightWeightedGenFracDeriv B α β a b w f₁ x = rightWeightedGenFracDeriv B α β a b w f₂ x := by
  rw [rightWeightedGenFracDeriv_def, rightWeightedGenFracDeriv_def]; congr 1
  refine derivWithin_congr (fun y (hy : y ∈ Icc a b) ↦ ?_) ?_
  · exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hy.2] at hs; rw [h ⟨hy.1.trans hs.1, hs.2⟩]
  · exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.2] at hs; rw [h ⟨hx.1.trans hs.1, hs.2⟩]
/-- Time-reversal duality for weighted Riemann–Liouville fractional integrals. -/
theorem rightWeightedRLIntegral_eq_leftWeightedRLIntegral_rev (β a b : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    rightWeightedRLIntegral β b w f x =
      leftWeightedRLIntegral β a (fun t ↦ w (a + b - t)) (fun t ↦ f (a + b - t)) (a + b - x) := by
  rw [rightWeightedRLIntegral_def, leftWeightedRLIntegral_def, show a + b - (a + b - x) = x by ring]
  rcases le_or_gt b x with hbx | hxb
  · rw [Ioo_eq_empty_of_le hbx, Ioo_eq_empty_of_le (by linarith), setIntegral_empty,
      setIntegral_empty]
  · congr 1; rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hxb.le,
      ← intervalIntegral.integral_of_le (by linarith : a ≤ a + b - x)]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ (u - x) ^ (β - 1) * (w u * f u)) (a + b) (a := a) (b := a + b - x)
    simp only [add_sub_cancel_left, sub_sub_cancel] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [show a + b - x - s = a + b - s - x by ring]
/-- Time-reversal duality for weighted generalized fractional integrals. -/
theorem rightWeightedGenFracIntegral_eq_leftWeightedGenFracIntegral_rev (B : ℝ → ℝ) (α β a b : ℝ)
    (w f : ℝ → ℝ) (x : ℝ) : rightWeightedGenFracIntegral B α β b w f x =
      leftWeightedGenFracIntegral B α β a
        (fun t ↦ w (a + b - t)) (fun t ↦ f (a + b - t)) (a + b - x) := by
  rw [rightWeightedGenFracIntegral_def, leftWeightedGenFracIntegral_def,
    rightWeightedRLIntegral_eq_leftWeightedRLIntegral_rev β a b w f x,
    show a + b - (a + b - x) = x by ring]
private lemma derivWithin_comp_rev_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) {Φ : ℝ → ℝ} :
    derivWithin (fun y ↦ Φ (a + b - y)) (Icc a b) x = -derivWithin Φ (Icc a b) (a + b - x) := by
  let τ : ℝ → ℝ := fun y ↦ a + b - y
  have hτ_diff : HasDerivAt τ (-1) x := ((hasDerivAt_id' x).const_sub (a + b)).congr_deriv (by ring)
  have hτ_mem : ∀ y ∈ Icc a b, τ y ∈ Icc a b := fun y hy ↦
    ⟨by dsimp [τ]; linarith [hy.2], by dsimp [τ]; linarith [hy.1]⟩
  by_cases hd : DifferentiableWithinAt ℝ Φ (Icc a b) (τ x)
  · have hcomp : HasDerivWithinAt (fun y ↦ Φ (τ y)) (derivWithin Φ (Icc a b) (τ x) * (-1))
        (Icc a b) x := hd.hasDerivWithinAt.comp x hτ_diff.hasDerivWithinAt hτ_mem
    rw [hcomp.derivWithin (uniqueDiffOn_Icc hab x hx)]; ring
  · have hnot : ¬ DifferentiableWithinAt ℝ (fun y ↦ Φ (τ y)) (Icc a b) x := fun hc ↦ hd <| by
      have hτ2 : DifferentiableWithinAt ℝ τ (Icc a b) (τ x) :=
        (((hasDerivAt_id' (τ x)).const_sub (a + b)).differentiableAt).differentiableWithinAt
      have heq : (fun y ↦ Φ (τ y)) ∘ τ = Φ := funext fun y ↦ by dsimp [τ]; ring_nf
      exact heq ▸ DifferentiableWithinAt.comp (τ x)
        (by rwa [show τ (τ x) = x by dsimp [τ]; ring]) hτ2 hτ_mem
    rw [derivWithin_zero_of_not_differentiableWithinAt hnot,
      derivWithin_zero_of_not_differentiableWithinAt hd, neg_zero]
/-- Time-reversal duality for weighted generalized fractional derivatives on $[a, b]$ ($a < b$). -/
theorem rightWeightedGenFracDeriv_eq_leftWeightedGenFracDeriv_rev {B : ℝ → ℝ} {α β a b x : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) (w f : ℝ → ℝ) :
    rightWeightedGenFracDeriv B α β a b w f x = leftWeightedGenFracDeriv B α β a b
      (fun t ↦ w (a + b - t)) (fun t ↦ f (a + b - t)) (a + b - x) := by
  let ΦL : ℝ → ℝ := fun z ↦ ∫ s in a..z,
    w (a + b - s) * f (a + b - s) * Real.mittagLefflerOne β (-genFracMu α * (z - s) ^ β)
  have hΦ_eq : ∀ y : ℝ,
      (∫ s in y..b, w s * f s * Real.mittagLefflerOne β (-genFracMu α * (s - y) ^ β)) =
      ΦL (a + b - y) := fun y ↦ by
    dsimp only [ΦL]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ w u * f u * Real.mittagLefflerOne β (-genFracMu α * (u - y) ^ β))
      (a + b) (a := a) (b := a + b - y)
    simp only [add_sub_cancel_left, sub_sub_cancel] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [show a + b - y - s = a + b - s - y by ring]
  rw [rightWeightedGenFracDeriv_def, leftWeightedGenFracDeriv_def,
    show (fun y ↦ ∫ s in y..b, w s * f s * Real.mittagLefflerOne β (-genFracMu α * (s - y) ^ β)) =
      fun y ↦ ΦL (a + b - y) from funext hΦ_eq,
    derivWithin_comp_rev_Icc hab hx, show a + b - (a + b - x) = x by ring]; dsimp only [ΦL]; ring
/-- `leftWeightedRLIntegral` maps `0` to `0`. -/
@[simp, grind =] theorem leftWeightedRLIntegral_zero (β a : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    leftWeightedRLIntegral β a w 0 x = 0 := by simp [leftWeightedRLIntegral_def]
/-- `rightWeightedRLIntegral` maps `0` to `0`. -/
@[simp, grind =] theorem rightWeightedRLIntegral_zero (β b : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    rightWeightedRLIntegral β b w 0 x = 0 := by simp [rightWeightedRLIntegral_def]
/-- `leftWeightedGenFracIntegral` maps `0` to `0`. -/
@[simp, grind =] theorem leftWeightedGenFracIntegral_zero (B : ℝ → ℝ) (α β a : ℝ) (w : ℝ → ℝ)
    (x : ℝ) : leftWeightedGenFracIntegral B α β a w 0 x = 0 := by
  simp [leftWeightedGenFracIntegral_def]
/-- `rightWeightedGenFracIntegral` maps `0` to `0`. -/
@[simp, grind =] theorem rightWeightedGenFracIntegral_zero (B : ℝ → ℝ) (α β b : ℝ) (w : ℝ → ℝ)
    (x : ℝ) : rightWeightedGenFracIntegral B α β b w 0 x = 0 := by
  simp [rightWeightedGenFracIntegral_def]
/-- `leftWeightedGenFracDeriv` maps `0` to `0`. -/
@[simp, grind =] theorem leftWeightedGenFracDeriv_zero (B : ℝ → ℝ) (α β a b : ℝ) (w : ℝ → ℝ)
    (x : ℝ) : leftWeightedGenFracDeriv B α β a b w 0 x = 0 := by simp [leftWeightedGenFracDeriv_def]
/-- `rightWeightedGenFracDeriv` maps `0` to `0`. -/
@[simp, grind =] theorem rightWeightedGenFracDeriv_zero (B : ℝ → ℝ) (α β a b : ℝ) (w : ℝ → ℝ)
    (x : ℝ) : rightWeightedGenFracDeriv B α β a b w 0 x = 0 := by
  simp [rightWeightedGenFracDeriv_def]
/-- `leftWeightedRLIntegral` commutes with scalar multiplication. -/
theorem leftWeightedRLIntegral_const_smul (β a c : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    leftWeightedRLIntegral β a w (c • f) x = c * leftWeightedRLIntegral β a w f x := by
  simp only [leftWeightedRLIntegral_def, Pi.smul_apply, smul_eq_mul]
  rw [show (fun s ↦ (x - s) ^ (β - 1) * (w s * (c * f s))) =
    fun s ↦ c * ((x - s) ^ (β - 1) * (w s * f s)) from funext fun _ ↦ by ring,
    integral_const_mul]; ring
/-- `rightWeightedRLIntegral` commutes with scalar multiplication. -/
theorem rightWeightedRLIntegral_const_smul (β b c : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    rightWeightedRLIntegral β b w (c • f) x = c * rightWeightedRLIntegral β b w f x := by
  simp only [rightWeightedRLIntegral_def, Pi.smul_apply, smul_eq_mul]
  rw [show (fun s ↦ (s - x) ^ (β - 1) * (w s * (c * f s))) =
    fun s ↦ c * ((s - x) ^ (β - 1) * (w s * f s)) from funext fun _ ↦ by ring,
    integral_const_mul]; ring
/-- `leftWeightedGenFracIntegral` commutes with scalar multiplication. -/
theorem leftWeightedGenFracIntegral_const_smul (B : ℝ → ℝ) (α β a c : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    leftWeightedGenFracIntegral B α β a w (c • f) x =
      c * leftWeightedGenFracIntegral B α β a w f x := by
  rw [leftWeightedGenFracIntegral_def, leftWeightedGenFracIntegral_def, Pi.smul_apply, smul_eq_mul,
    leftWeightedRLIntegral_const_smul]; ring
/-- `rightWeightedGenFracIntegral` commutes with scalar multiplication. -/
theorem rightWeightedGenFracIntegral_const_smul (B : ℝ → ℝ) (α β b c : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    rightWeightedGenFracIntegral B α β b w (c • f) x =
      c * rightWeightedGenFracIntegral B α β b w f x := by
  rw [rightWeightedGenFracIntegral_def, rightWeightedGenFracIntegral_def, Pi.smul_apply,
    smul_eq_mul, rightWeightedRLIntegral_const_smul]; ring
/-- `leftWeightedGenFracDeriv` commutes with scalar multiplication. -/
theorem leftWeightedGenFracDeriv_const_smul (B : ℝ → ℝ) (α β a b c : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    leftWeightedGenFracDeriv B α β a b w (c • f) x =
      c * leftWeightedGenFracDeriv B α β a b w f x := by
  rw [leftWeightedGenFracDeriv_def, leftWeightedGenFracDeriv_def, show (fun y ↦ ∫ s in a..y,
      w s * (c • f) s * Real.mittagLefflerOne β (-genFracMu α * (y - s) ^ β)) = c • fun y ↦
      ∫ s in a..y, w s * f s * Real.mittagLefflerOne β (-genFracMu α * (y - s) ^ β) from
      funext fun y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
    derivWithin_const_smul_field]; ring
/-- `rightWeightedGenFracDeriv` commutes with scalar multiplication. -/
theorem rightWeightedGenFracDeriv_const_smul (B : ℝ → ℝ) (α β a b c : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    rightWeightedGenFracDeriv B α β a b w (c • f) x =
      c * rightWeightedGenFracDeriv B α β a b w f x := by
  rw [rightWeightedGenFracDeriv_def, rightWeightedGenFracDeriv_def, show (fun y ↦ ∫ s in y..b,
      w s * (c • f) s * Real.mittagLefflerOne β (-genFracMu α * (s - y) ^ β)) = c • fun y ↦
      ∫ s in y..b, w s * f s * Real.mittagLefflerOne β (-genFracMu α * (s - y) ^ β) from
      funext fun y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
    derivWithin_const_smul_field]; ring
/-- `leftWeightedRLIntegral` commutes with negation. -/
theorem leftWeightedRLIntegral_neg (β a : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    leftWeightedRLIntegral β a w (-f) x = -leftWeightedRLIntegral β a w f x := by
  simpa using leftWeightedRLIntegral_const_smul β a (-1) w f x
/-- `rightWeightedRLIntegral` commutes with negation. -/
theorem rightWeightedRLIntegral_neg (β b : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    rightWeightedRLIntegral β b w (-f) x = -rightWeightedRLIntegral β b w f x := by
  simpa using rightWeightedRLIntegral_const_smul β b (-1) w f x
/-- `leftWeightedGenFracIntegral` commutes with negation. -/
theorem leftWeightedGenFracIntegral_neg (B : ℝ → ℝ) (α β a : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    leftWeightedGenFracIntegral B α β a w (-f) x = -leftWeightedGenFracIntegral B α β a w f x := by
  simpa using leftWeightedGenFracIntegral_const_smul B α β a (-1) w f x
/-- `rightWeightedGenFracIntegral` commutes with negation. -/
theorem rightWeightedGenFracIntegral_neg (B : ℝ → ℝ) (α β b : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    rightWeightedGenFracIntegral B α β b w (-f) x =
      -rightWeightedGenFracIntegral B α β b w f x := by
  simpa using rightWeightedGenFracIntegral_const_smul B α β b (-1) w f x
/-- `leftWeightedGenFracDeriv` commutes with negation. -/
theorem leftWeightedGenFracDeriv_neg (B : ℝ → ℝ) (α β a b : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    leftWeightedGenFracDeriv B α β a b w (-f) x = -leftWeightedGenFracDeriv B α β a b w f x := by
  simpa using leftWeightedGenFracDeriv_const_smul B α β a b (-1) w f x
/-- `rightWeightedGenFracDeriv` commutes with negation. -/
theorem rightWeightedGenFracDeriv_neg (B : ℝ → ℝ) (α β a b : ℝ) (w f : ℝ → ℝ) (x : ℝ) :
    rightWeightedGenFracDeriv B α β a b w (-f) x = -rightWeightedGenFracDeriv B α β a b w f x := by
  simpa using rightWeightedGenFracDeriv_const_smul B α β a b (-1) w f x
/-- Additivity of `leftWeightedRLIntegral` on $[a, b]$. -/
theorem leftWeightedRLIntegral_add {β a b x : ℝ} {w f₁ f₂ : ℝ → ℝ} (hβ : 0 < β)
    (hw : ContinuousOn w (Icc a b)) (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₂ : ContinuousOn f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    leftWeightedRLIntegral β a w (f₁ + f₂) x =
      leftWeightedRLIntegral β a w f₁ x + leftWeightedRLIntegral β a w f₂ x := by
  have h1 : RiemannLiouvilleIntegrable β a (fun s ↦ w s * f₁ s) x :=
    ((hw.mul hf₁).mono (Icc_subset_Icc_right hx.2)).riemannLiouvilleIntegrable hβ
  have h2 : RiemannLiouvilleIntegrable β a (fun s ↦ w s * f₂ s) x :=
    ((hw.mul hf₂).mono (Icc_subset_Icc_right hx.2)).riemannLiouvilleIntegrable hβ
  rw [leftWeightedRLIntegral_eq_riemannLiouvilleIntegral,
    leftWeightedRLIntegral_eq_riemannLiouvilleIntegral,
    leftWeightedRLIntegral_eq_riemannLiouvilleIntegral,
    show (fun s ↦ w s * (f₁ + f₂) s) = (fun s ↦ w s * f₁ s) + (fun s ↦ w s * f₂ s) from
      funext fun s ↦ by simp [mul_add], riemannLiouvilleIntegral_add h1 h2, mul_add]
/-- Additivity of `rightWeightedRLIntegral` on $[a, b]$. -/
theorem rightWeightedRLIntegral_add {β a b x : ℝ} {w f₁ f₂ : ℝ → ℝ} (hβ : 0 < β)
    (hw : ContinuousOn w (Icc a b)) (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₂ : ContinuousOn f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    rightWeightedRLIntegral β b w (f₁ + f₂) x =
      rightWeightedRLIntegral β b w f₁ x + rightWeightedRLIntegral β b w f₂ x := by
  rw [rightWeightedRLIntegral_eq_leftWeightedRLIntegral_rev β a b,
    rightWeightedRLIntegral_eq_leftWeightedRLIntegral_rev β a b,
    rightWeightedRLIntegral_eq_leftWeightedRLIntegral_rev β a b]
  exact leftWeightedRLIntegral_add hβ (continuousOn_rev_Icc hw) (continuousOn_rev_Icc hf₁)
    (continuousOn_rev_Icc hf₂) (rev_mem_Icc hx)
/-- Additivity of `leftWeightedGenFracIntegral` on $[a, b]$. -/
theorem leftWeightedGenFracIntegral_add {B : ℝ → ℝ} {α β a b x : ℝ} {w f₁ f₂ : ℝ → ℝ}
    (hβ : 0 < β) (hw : ContinuousOn w (Icc a b)) (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₂ : ContinuousOn f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    leftWeightedGenFracIntegral B α β a w (f₁ + f₂) x =
      leftWeightedGenFracIntegral B α β a w f₁ x + leftWeightedGenFracIntegral B α β a w f₂ x := by
  rw [leftWeightedGenFracIntegral_def, leftWeightedGenFracIntegral_def,
    leftWeightedGenFracIntegral_def, leftWeightedRLIntegral_add hβ hw hf₁ hf₂ hx, Pi.add_apply]
  ring
/-- Subtractivity of `leftWeightedGenFracIntegral` on $[a, b]$. -/
theorem leftWeightedGenFracIntegral_sub {B : ℝ → ℝ} {α β a b x : ℝ} {w f₁ f₂ : ℝ → ℝ}
    (hβ : 0 < β) (hw : ContinuousOn w (Icc a b)) (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₂ : ContinuousOn f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    leftWeightedGenFracIntegral B α β a w (f₁ - f₂) x =
      leftWeightedGenFracIntegral B α β a w f₁ x - leftWeightedGenFracIntegral B α β a w f₂ x := by
  rw [sub_eq_add_neg, leftWeightedGenFracIntegral_add hβ hw hf₁ hf₂.neg hx,
    leftWeightedGenFracIntegral_neg, sub_eq_add_neg]
/-- Additivity of `rightWeightedGenFracIntegral` on $[a, b]$. -/
theorem rightWeightedGenFracIntegral_add {B : ℝ → ℝ} {α β a b x : ℝ} {w f₁ f₂ : ℝ → ℝ}
    (hβ : 0 < β) (hw : ContinuousOn w (Icc a b)) (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₂ : ContinuousOn f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    rightWeightedGenFracIntegral B α β b w (f₁ + f₂) x =
      rightWeightedGenFracIntegral B α β b w f₁ x +
        rightWeightedGenFracIntegral B α β b w f₂ x := by
  rw [rightWeightedGenFracIntegral_def, rightWeightedGenFracIntegral_def,
    rightWeightedGenFracIntegral_def, rightWeightedRLIntegral_add hβ hw hf₁ hf₂ hx, Pi.add_apply]
  ring
/-- Subtractivity of `rightWeightedGenFracIntegral` on $[a, b]$. -/
theorem rightWeightedGenFracIntegral_sub {B : ℝ → ℝ} {α β a b x : ℝ} {w f₁ f₂ : ℝ → ℝ}
    (hβ : 0 < β) (hw : ContinuousOn w (Icc a b)) (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₂ : ContinuousOn f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    rightWeightedGenFracIntegral B α β b w (f₁ - f₂) x =
      rightWeightedGenFracIntegral B α β b w f₁ x -
        rightWeightedGenFracIntegral B α β b w f₂ x := by
  rw [sub_eq_add_neg, rightWeightedGenFracIntegral_add hβ hw hf₁ hf₂.neg hx,
    rightWeightedGenFracIntegral_neg, sub_eq_add_neg]
/-- At $\alpha = 0$ with $B(0) = 1$, `leftWeightedGenFracIntegral` reduces to the identity. -/
theorem leftWeightedGenFracIntegral_zero_order {B : ℝ → ℝ} (hB : B 0 = 1) (β a : ℝ)
    (w f : ℝ → ℝ) (x : ℝ) : leftWeightedGenFracIntegral B 0 β a w f x = f x := by
  simp [leftWeightedGenFracIntegral_def, genFracPhi_zero_of_eq_one hB]
/-- At $\alpha = 0$ with $B(0) = 1$, `rightWeightedGenFracIntegral` reduces to the identity. -/
theorem rightWeightedGenFracIntegral_zero_order {B : ℝ → ℝ} (hB : B 0 = 1) (β b : ℝ)
    (w f : ℝ → ℝ) (x : ℝ) : rightWeightedGenFracIntegral B 0 β b w f x = f x := by
  simp [rightWeightedGenFracIntegral_def, genFracPhi_zero_of_eq_one hB]
/-- Caputo–Fabrizio specialization ($\beta = 1$, $w \equiv 1$) of `leftWeightedGenFracIntegral`. -/
theorem leftWeightedGenFracIntegral_caputoFabrizio (B : ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    leftWeightedGenFracIntegral B α 1 a (fun _ ↦ 1) f x =
      genFracPhi B α * f x + genFracPsi B α * ∫ s in Ioo a x, f s := by
  simp [leftWeightedGenFracIntegral_def, leftWeightedRLIntegral_def]
/-- Caputo–Fabrizio specialization ($\beta = 1$, $w \equiv 1$) of `rightWeightedGenFracIntegral`. -/
theorem rightWeightedGenFracIntegral_caputoFabrizio (B : ℝ → ℝ) (α b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rightWeightedGenFracIntegral B α 1 b (fun _ ↦ 1) f x =
      genFracPhi B α * f x + genFracPsi B α * ∫ s in Ioo x b, f s := by
  simp [rightWeightedGenFracIntegral_def, rightWeightedRLIntegral_def]
/-- Atangana–Baleanu case ($\beta = \alpha$, $w \equiv 1$) of `leftWeightedGenFracIntegral`. -/
theorem leftWeightedGenFracIntegral_atanganaBaleanu (B : ℝ → ℝ) (α a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    leftWeightedGenFracIntegral B α α a (fun _ ↦ 1) f x = genFracPhi B α * f x +
      genFracPsi B α * ((Real.Gamma α)⁻¹ * ∫ s in Ioo a x, (x - s) ^ (α - 1) * f s) := by
  simp [leftWeightedGenFracIntegral_def, leftWeightedRLIntegral_def]
/-- Weighted Atangana–Baleanu specialization ($\beta = \alpha$) of `leftWeightedGenFracIntegral`. -/
theorem leftWeightedGenFracIntegral_weightedAtanganaBaleanu (B : ℝ → ℝ) (α a : ℝ)
    (w f : ℝ → ℝ) (x : ℝ) : leftWeightedGenFracIntegral B α α a w f x =
      genFracPhi B α * f x + genFracPsi B α * leftWeightedRLIntegral α a w f x := rfl
end BasicProperties

/-! ### Volterra Second-Kind Representations, Continuity, and Endpoint Evaluations -/
section VolterraRepresentation
private lemma exists_continuous_eqOn_Icc_real {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) : ∃ gext : ℝ → ℝ, Continuous gext ∧ EqOn gext g (Icc a b) :=
  ⟨fun t ↦ g (max a (min b t)),
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
    fun _ ht ↦ by simp [min_eq_right ht.2, max_eq_right ht.1]⟩
private lemma mittagLefflerOne_neg_mul_rpow_eq {α β : ℝ} (hβ : 0 < β) (t : ℝ) :
    Real.mittagLefflerOne β (-genFracMu α * t ^ β) =
      1 - genFracMu α * Real.prabhakarKernel β (β + 1) (-genFracMu α) 1 t := by
  have hshift := Real.mul_mittagLeffler_add_left hβ 1 (-genFracMu α * t ^ β)
  rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def, add_comm β 1] at hshift
  rw [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, add_sub_cancel_right]
  have h1 : (-genFracMu α * t ^ β) * Real.mittagLeffler β (β + 1) (-genFracMu α * t ^ β) =
      -(genFracMu α * (t ^ β * Real.mittagLeffler β (β + 1) (-genFracMu α * t ^ β))) := by ring
  rw [add_comm 1 β] at hshift; linarith [hshift, h1]
private lemma left_ml_primitive_eq_integral {α β a b : ℝ} (hβ : 0 < β)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) {y : ℝ} (hy : y ∈ Icc a b) :
    (∫ s in a..y, g s * Real.mittagLefflerOne β (-genFracMu α * (y - s) ^ β)) =
      ∫ u in a..y, (g u - genFracMu α * prabhakarIntegral β β (-genFracMu α) 1 a g u) := by
  have hhg : IntervalIntegrable g volume a y :=
    (hg.mono (uIcc_of_le hy.1 ▸ Icc_subset_Icc_right hy.2)).intervalIntegrable
  have hML_int : (∫ s in a..y, g s * Real.mittagLefflerOne β (-genFracMu α * (y - s) ^ β)) =
      (∫ s in a..y, g s) - genFracMu α * prabhakarIntegral β (β + 1) (-genFracMu α) 1 a g y := by
    have hpk : IntervalIntegrable
        (fun s ↦ Real.prabhakarKernel β (β + 1) (-genFracMu α) 1 (y - s) * g s) volume a y := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1]
      simpa only [smul_eq_mul] using integrableOn_prabhakarKernel_smul_of_continuousOn
        hβ (by linarith : 0 < β + 1) (hg.mono (Icc_subset_Icc_right hy.2))
    have hsplit : ∀ s ∈ uIcc a y,
        g s * Real.mittagLefflerOne β (-genFracMu α * (y - s) ^ β) =
          g s - genFracMu α * (Real.prabhakarKernel β (β + 1) (-genFracMu α) 1 (y - s) * g s) :=
      fun s _ ↦ by rw [mittagLefflerOne_neg_mul_rpow_eq hβ (y - s)]; ring
    rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_sub hhg (hpk.const_mul _),
      intervalIntegral.integral_const_mul, prabhakarIntegral_eq_intervalIntegral hy.1]
    simp only [smul_eq_mul]
  have hsemi : prabhakarIntegral β (β + 1) (-genFracMu α) 1 a g y =
      ∫ u in a..y, prabhakarIntegral β β (-genFracMu α) 1 a g u := by
    have hs := prabhakarIntegral_prabhakarIntegral (ρ := β) (μ := 1) (ν := β)
      (ω := -genFracMu α) (γ := 0) (σ := 1) (a := a) (b := b) (x := y) hβ zero_lt_one hβ hg hy
    rw [zero_add, add_comm 1 β, prabhakarIntegral_zero_gamma, riemannLiouvilleIntegral_one,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1] at hs; exact hs.symm
  have hH : IntervalIntegrable (prabhakarIntegral β β (-genFracMu α) 1 a g) volume a y :=
    ((continuousOn_prabhakarIntegral hβ hβ (hy.1.trans hy.2) hg).mono
      (uIcc_of_le hy.1 ▸ Icc_subset_Icc_right hy.2)).intervalIntegrable
  rw [hML_int, hsemi, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hhg (hH.const_mul _)]
private lemma prabhakarIntegral_eq_intervalIntegral_mul {ρ μ ω γ a x : ℝ} (hax : a ≤ x)
    (f : ℝ → ℝ) :
    prabhakarIntegral ρ μ ω γ a f x =
      ∫ s in a..x, f s * (x - s) ^ (μ - 1) * Real.prabhakar ρ μ γ (ω * (x - s) ^ ρ) := by
  rw [prabhakarIntegral_eq_intervalIntegral hax]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [smul_eq_mul, Real.prabhakarKernel_def]; ring
private lemma hasDerivWithinAt_left_ml_primitive {α β a b x : ℝ} (hab : a < b) (hβ : 0 < β)
    {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hx : x ∈ Icc a b) :
    HasDerivWithinAt
      (fun y ↦ ∫ s in a..y, w s * f s * Real.mittagLefflerOne β (-genFracMu α * (y - s) ^ β))
      (w x * f x - genFracMu α * prabhakarIntegral β β (-genFracMu α) 1 a (fun s ↦ w s * f s) x)
      (Icc a b) x := by
  let g : ℝ → ℝ := fun s ↦ w s * f s
  have hg : ContinuousOn g (Icc a b) := hw.mul hf
  obtain ⟨Hext, hHext_cont, hHext_eq⟩ := exists_continuous_eqOn_Icc_real hab.le
    (hg.sub (continuousOn_const.mul (continuousOn_prabhakarIntegral hβ hβ hab.le hg)))
  have hd_ext : HasDerivWithinAt (fun y ↦ ∫ u in a..y, Hext u) (Hext x) (Icc a b) x :=
    (intervalIntegral.integral_hasDerivAt_right (hHext_cont.intervalIntegrable a x)
      (hHext_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hHext_cont.continuousAt).hasDerivWithinAt
  have heq : EqOn (fun y ↦ ∫ u in a..y, Hext u)
      (fun y ↦ ∫ s in a..y, w s * f s * Real.mittagLefflerOne β (-genFracMu α * (y - s) ^ β))
      (Icc a b) := fun y hy ↦ by
    change ∫ u in a..y, Hext u =
      ∫ s in a..y, w s * f s * Real.mittagLefflerOne β (-genFracMu α * (y - s) ^ β)
    rw [left_ml_primitive_eq_integral hβ hg hy]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hy.1] at hu; exact hHext_eq ⟨hu.1, hu.2.trans hy.2⟩
  exact (hd_ext.congr (fun y hy ↦ (heq hy).symm) (heq hx).symm).congr_deriv (hHext_eq hx)
/-- **Volterra second-kind representation** for `leftWeightedGenFracDeriv` on $[a, b]$. -/
theorem leftWeightedGenFracDeriv_eq_volterra {B : ℝ → ℝ} {α β a b x : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    leftWeightedGenFracDeriv B α β a b w f x = (genFracPhi B α)⁻¹ * (f x - genFracMu α * (w x)⁻¹ *
      ∫ s in a..x, w s * f s * (x - s) ^ (β - 1) *
        Real.mittagLeffler β β (-genFracMu α * (x - s) ^ β)) := by
  have hα_mem : α ∈ Ico 0 1 := hα; have hB_nz : B α ≠ 0 := hB; rcases hα_mem, hB_nz with ⟨_, _⟩
  rw [leftWeightedGenFracDeriv_def, (hasDerivWithinAt_left_ml_primitive (α := α)
      hab hβ hw hf hx).derivWithin (uniqueDiffOn_Icc hab x hx),
    prabhakarIntegral_eq_intervalIntegral_mul hx.1]
  simp_rw [Real.prabhakar_one_gamma]; field_simp [hw0 x hx]
/-- **Volterra second-kind representation** for `rightWeightedGenFracDeriv` on $[a, b]$. -/
theorem rightWeightedGenFracDeriv_eq_volterra {B : ℝ → ℝ} {α β a b x : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    rightWeightedGenFracDeriv B α β a b w f x = (genFracPhi B α)⁻¹ * (f x - genFracMu α * (w x)⁻¹ *
      ∫ s in x..b, w s * f s * (s - x) ^ (β - 1) *
        Real.mittagLeffler β β (-genFracMu α * (s - x) ^ β)) := by
  rw [rightWeightedGenFracDeriv_eq_leftWeightedGenFracDeriv_rev hab hx w f]
  have hL := leftWeightedGenFracDeriv_eq_volterra (B := B) (α := α) (β := β) hab hα hβ hB
    (continuousOn_rev_Icc hw) (fun _ ht ↦ hw0 _ (rev_mem_Icc ht))
    (continuousOn_rev_Icc hf) (rev_mem_Icc hx)
  change leftWeightedGenFracDeriv B α β a b (fun t ↦ w (a + b - t))
      (fun t ↦ f (a + b - t)) (a + b - x) = _ at hL
  rw [hL, show a + b - (a + b - x) = x by ring]; congr 2
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u ↦ w u * f u * (u - x) ^ (β - 1) *
      Real.mittagLeffler β β (-genFracMu α * (u - x) ^ β)) (a + b) (a := a) (b := a + b - x)
  simp only [add_sub_cancel_left, sub_sub_cancel] at hcomp; rw [← hcomp]; congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [show a + b - x - s = a + b - s - x by ring]
/-- Continuity preservation for `leftWeightedGenFracDeriv` on $[a, b]$. -/
theorem continuousOn_leftWeightedGenFracDeriv {B : ℝ → ℝ} {α β a b : ℝ} (hab : a < b) (hβ : 0 < β)
    {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (leftWeightedGenFracDeriv B α β a b w f) (Icc a b) := by
  have hc : ContinuousOn (fun x ↦ (genFracPhi B α)⁻¹ * (w x)⁻¹ *
      (w x * f x - genFracMu α * prabhakarIntegral β β (-genFracMu α) 1 a (fun s ↦ w s * f s) x))
      (Icc a b) := (continuousOn_const.mul (hw.inv₀ hw0)).mul ((hw.mul hf).sub
    (continuousOn_const.mul (continuousOn_prabhakarIntegral hβ hβ hab.le (hw.mul hf))))
  exact hc.congr fun x hx ↦ by
    rw [leftWeightedGenFracDeriv_def, (hasDerivWithinAt_left_ml_primitive (α := α)
      hab hβ hw hf hx).derivWithin (uniqueDiffOn_Icc hab x hx)]
/-- Continuity preservation for `rightWeightedGenFracDeriv` on $[a, b]$. -/
theorem continuousOn_rightWeightedGenFracDeriv {B : ℝ → ℝ} {α β a b : ℝ} (hab : a < b) (hβ : 0 < β)
    {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (rightWeightedGenFracDeriv B α β a b w f) (Icc a b) :=
  (continuousOn_rev_Icc <| continuousOn_leftWeightedGenFracDeriv (B := B) (α := α) hab hβ
    (continuousOn_rev_Icc hw) (fun _ ht ↦ hw0 _ (rev_mem_Icc ht))
    (continuousOn_rev_Icc hf)).congr
    fun _ hx ↦ rightWeightedGenFracDeriv_eq_leftWeightedGenFracDeriv_rev hab hx w f
/-- Continuity preservation for `leftWeightedGenFracIntegral` on $[a, b]$. -/
theorem continuousOn_leftWeightedGenFracIntegral {B : ℝ → ℝ} {α β a b : ℝ} (hab : a ≤ b)
    (hβ : 0 < β) {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (leftWeightedGenFracIntegral B α β a w f) (Icc a b) :=
  (continuousOn_const.mul hf).add (continuousOn_const.mul <|
    ((hw.inv₀ hw0).mul (continuousOn_riemannLiouvilleIntegral hβ hab (hw.mul hf))).congr fun x _ ↦
      by rw [Pi.mul_apply, Pi.inv_apply, leftWeightedRLIntegral_eq_riemannLiouvilleIntegral]; rfl)
/-- Continuity preservation for `rightWeightedGenFracIntegral` on $[a, b]$. -/
theorem continuousOn_rightWeightedGenFracIntegral {B : ℝ → ℝ} {α β a b : ℝ} (hab : a ≤ b)
    (hβ : 0 < β) {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (rightWeightedGenFracIntegral B α β b w f) (Icc a b) :=
  (continuousOn_rev_Icc <| continuousOn_leftWeightedGenFracIntegral (B := B) (α := α) hab hβ
    (continuousOn_rev_Icc hw) (fun _ ht ↦ hw0 _ (rev_mem_Icc ht))
    (continuousOn_rev_Icc hf)).congr
    fun x _ ↦ rightWeightedGenFracIntegral_eq_leftWeightedGenFracIntegral_rev B α β a b w f x
/-- Additivity of `leftWeightedGenFracDeriv` on $[a, b]$ ($a < b$, $\beta > 0$). -/
theorem leftWeightedGenFracDeriv_add {B : ℝ → ℝ} {α β a b x : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f₁ f₂ : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    leftWeightedGenFracDeriv B α β a b w (f₁ + f₂) x =
      leftWeightedGenFracDeriv B α β a b w f₁ x + leftWeightedGenFracDeriv B α β a b w f₂ x := by
  rw [leftWeightedGenFracDeriv_eq_volterra hab hα hβ hB hw hw0 (hf₁.add hf₂) hx,
    leftWeightedGenFracDeriv_eq_volterra hab hα hβ hB hw hw0 hf₁ hx,
    leftWeightedGenFracDeriv_eq_volterra hab hα hβ hB hw hw0 hf₂ hx]
  have hint (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b)) :
      IntervalIntegrable (fun s ↦ w s * g s * (x - s) ^ (β - 1) *
        Real.mittagLeffler β β (-genFracMu α * (x - s) ^ β)) volume a x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1]
    refine (integrableOn_prabhakarKernel_smul_of_continuousOn (ω := -genFracMu α) (γ := 1)
      hβ hβ ((hw.mul hg).mono (Icc_subset_Icc_right hx.2))).congr_fun (fun s _ ↦ by
        dsimp only [Pi.mul_apply]; rw [smul_eq_mul, Real.prabhakarKernel_def,
          Real.prabhakar_one_gamma]; ring) measurableSet_Ioo
  have hadd := intervalIntegral.integral_add (hint f₁ hf₁) (hint f₂ hf₂)
  rw [show (fun s ↦ w s * (f₁ + f₂) s * (x - s) ^ (β - 1) *
      Real.mittagLeffler β β (-genFracMu α * (x - s) ^ β)) =
    fun s ↦ (w s * f₁ s * (x - s) ^ (β - 1) * Real.mittagLeffler β β (-genFracMu α * (x - s) ^ β)) +
      (w s * f₂ s * (x - s) ^ (β - 1) * Real.mittagLeffler β β (-genFracMu α * (x - s) ^ β)) from
    funext fun s ↦ by simp only [Pi.add_apply]; ring]
  dsimp only [Pi.add_apply] at hadd ⊢; rw [hadd]; ring
/-- Subtractivity of `leftWeightedGenFracDeriv` on $[a, b]$. -/
theorem leftWeightedGenFracDeriv_sub {B : ℝ → ℝ} {α β a b x : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f₁ f₂ : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    leftWeightedGenFracDeriv B α β a b w (f₁ - f₂) x =
      leftWeightedGenFracDeriv B α β a b w f₁ x - leftWeightedGenFracDeriv B α β a b w f₂ x := by
  rw [sub_eq_add_neg, leftWeightedGenFracDeriv_add hab hα hβ hB hw hw0 hf₁ hf₂.neg hx,
    leftWeightedGenFracDeriv_neg, sub_eq_add_neg]
/-- Additivity of `rightWeightedGenFracDeriv` on $[a, b]$. -/
theorem rightWeightedGenFracDeriv_add {B : ℝ → ℝ} {α β a b x : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f₁ f₂ : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    rightWeightedGenFracDeriv B α β a b w (f₁ + f₂) x =
      rightWeightedGenFracDeriv B α β a b w f₁ x + rightWeightedGenFracDeriv B α β a b w f₂ x := by
  rw [rightWeightedGenFracDeriv_eq_leftWeightedGenFracDeriv_rev hab hx w (f₁ + f₂),
    rightWeightedGenFracDeriv_eq_leftWeightedGenFracDeriv_rev hab hx w f₁,
    rightWeightedGenFracDeriv_eq_leftWeightedGenFracDeriv_rev hab hx w f₂]
  exact leftWeightedGenFracDeriv_add hab hα hβ hB (continuousOn_rev_Icc hw)
    (fun _ ht ↦ hw0 _ (rev_mem_Icc ht)) (continuousOn_rev_Icc hf₁)
    (continuousOn_rev_Icc hf₂) (rev_mem_Icc hx)
/-- Subtractivity of `rightWeightedGenFracDeriv` on $[a, b]$. -/
theorem rightWeightedGenFracDeriv_sub {B : ℝ → ℝ} {α β a b x : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f₁ f₂ : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc a b)) (hx : x ∈ Icc a b) :
    rightWeightedGenFracDeriv B α β a b w (f₁ - f₂) x =
      rightWeightedGenFracDeriv B α β a b w f₁ x - rightWeightedGenFracDeriv B α β a b w f₂ x := by
  rw [sub_eq_add_neg, rightWeightedGenFracDeriv_add hab hα hβ hB hw hw0 hf₁ hf₂.neg hx,
    rightWeightedGenFracDeriv_neg, sub_eq_add_neg]
/-- At $\alpha = 0$ with $B(0) = 1$, `leftWeightedGenFracDeriv` reduces to the identity. -/
theorem leftWeightedGenFracDeriv_zero_order {B : ℝ → ℝ} (hB : B 0 = 1) {β a b x : ℝ}
    (hab : a < b) (hβ : 0 < β) {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b))
    (hw0 : ∀ t ∈ Icc a b, w t ≠ 0) (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    leftWeightedGenFracDeriv B 0 β a b w f x = f x := by
  rw [leftWeightedGenFracDeriv_eq_volterra hab ⟨le_rfl, zero_lt_one⟩ hβ (by simp [hB]) hw hw0 hf hx,
    genFracPhi_zero_of_eq_one hB, genFracMu_zero]; simp
/-- At $\alpha = 0$ with $B(0) = 1$, `rightWeightedGenFracDeriv` reduces to the identity. -/
theorem rightWeightedGenFracDeriv_zero_order {B : ℝ → ℝ} (hB : B 0 = 1) {β a b x : ℝ}
    (hab : a < b) (hβ : 0 < β) {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b))
    (hw0 : ∀ t ∈ Icc a b, w t ≠ 0) (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    rightWeightedGenFracDeriv B 0 β a b w f x = f x := by
  rw [rightWeightedGenFracDeriv_eq_volterra hab ⟨le_rfl, zero_lt_one⟩ hβ (by simp [hB]) hw hw0 hf
    hx, genFracPhi_zero_of_eq_one hB, genFracMu_zero]; simp
/-- Left endpoint evaluation: $({}^R_{a, w} D^{\alpha, \beta} f)(a) = f(a) / \phi(\alpha)$. -/
theorem leftWeightedGenFracDeriv_left_endpoint {B : ℝ → ℝ} {α β a b : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0) {w f : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0) (hf : ContinuousOn f (Icc a b)) :
    leftWeightedGenFracDeriv B α β a b w f a = (genFracPhi B α)⁻¹ * f a := by
  rw [leftWeightedGenFracDeriv_eq_volterra hab hα hβ hB hw hw0 hf (left_mem_Icc.mpr hab.le)]; simp
/-- Right endpoint evaluation: $({}^R D^{\alpha, \beta}_{b, w} f)(b) = f(b) / \phi(\alpha)$. -/
theorem rightWeightedGenFracDeriv_right_endpoint {B : ℝ → ℝ} {α β a b : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0) {w f : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0) (hf : ContinuousOn f (Icc a b)) :
    rightWeightedGenFracDeriv B α β a b w f b = (genFracPhi B α)⁻¹ * f b := by
  rw [rightWeightedGenFracDeriv_eq_volterra hab hα hβ hB hw hw0 hf (right_mem_Icc.mpr hab.le)]; simp
/-- Caputo–Fabrizio Volterra formula ($\beta = 1$, $w \equiv 1$) for `leftWeightedGenFracDeriv`. -/
theorem leftWeightedGenFracDeriv_caputoFabrizio_volterra {B : ℝ → ℝ} {α a b x : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hB : B α ≠ 0) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    leftWeightedGenFracDeriv B α 1 a b (fun _ ↦ 1) f x = (genFracPhi B α)⁻¹ *
      (f x - genFracMu α * ∫ s in a..x, f s * Real.exp (-genFracMu α * (x - s))) := by
  rw [leftWeightedGenFracDeriv_eq_volterra hab hα zero_lt_one hB continuousOn_const
    (fun _ _ ↦ one_ne_zero) hf hx]; simp [Real.mittagLeffler_one_one]
/-- Caputo–Fabrizio Volterra formula ($\beta = 1$, $w \equiv 1$) for `rightWeightedGenFracDeriv`. -/
theorem rightWeightedGenFracDeriv_caputoFabrizio_volterra {B : ℝ → ℝ} {α a b x : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hB : B α ≠ 0) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    rightWeightedGenFracDeriv B α 1 a b (fun _ ↦ 1) f x = (genFracPhi B α)⁻¹ *
      (f x - genFracMu α * ∫ s in x..b, f s * Real.exp (-genFracMu α * (s - x))) := by
  rw [rightWeightedGenFracDeriv_eq_volterra hab hα zero_lt_one hB continuousOn_const
    (fun _ _ ↦ one_ne_zero) hf hx]; simp [Real.mittagLeffler_one_one]
end VolterraRepresentation

/-! ### Two-Sided Inversion Theorems on Compact Intervals -/
section InversionTheorems
private lemma prabhakarKernel_resolvent_id {β ω : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 < t) :
    Real.prabhakarKernel β β ω 1 t - ω * Real.prabhakarKernel β (β + β) ω 1 t =
      Real.prabhakarKernel β β ω 0 t := by
  have hshift := Real.mul_mittagLeffler_add_left hβ β (ω * t ^ β)
  rw [← Real.prabhakar_one_gamma] at hshift
  rw [Real.prabhakarKernel_def, Real.prabhakarKernel_def, Real.prabhakarKernel_zero_gamma,
    div_eq_mul_inv, show t ^ (β + β - 1) = t ^ (β - 1) * t ^ β by
      rw [← Real.rpow_add ht]; congr 1; ring, Real.prabhakar_one_gamma]
  linear_combination -(t ^ (β - 1)) * hshift
private lemma prabhakarIntegral_resolvent_add {β ω a b x : ℝ} (hβ : 0 < β)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc a b)) (hx : x ∈ Icc a b) :
    prabhakarIntegral β β ω 1 a h x - ω * prabhakarIntegral β (β + β) ω 1 a h x =
      prabhakarIntegral β β ω 0 a h x := by
  have hi1 := integrableOn_prabhakarKernel_smul_of_continuousOn (ω := ω) (γ := 1) hβ hβ
    (hh.mono (Icc_subset_Icc_right hx.2))
  have hi2 := integrableOn_prabhakarKernel_smul_of_continuousOn (ω := ω) (γ := 1) hβ (add_pos hβ hβ)
    (hh.mono (Icc_subset_Icc_right hx.2))
  rw [prabhakarIntegral_def, prabhakarIntegral_def, prabhakarIntegral_def, ← integral_const_mul,
    ← integral_sub hi1 (hi2.const_mul ω)]
  exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, ← prabhakarKernel_resolvent_id hβ (sub_pos.mpr hu.2)]
    ring
private lemma prabhakarIntegral_add_smul {ρ μ ω γ ν σ a b x : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (hν : 0 < ν) (hab : a ≤ b) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc a b))
    (hx : x ∈ Icc a b) (c : ℝ) :
    prabhakarIntegral ρ μ ω γ a (fun t ↦ h t + c * prabhakarIntegral ρ ν ω σ a h t) x =
      prabhakarIntegral ρ μ ω γ a h x + c * prabhakarIntegral ρ (μ + ν) ω (γ + σ) a h x := by
  have h1 := integrableOn_prabhakarKernel_smul_of_continuousOn (ω := ω) (γ := γ) hρ hμ
    (hh.mono (Icc_subset_Icc_right hx.2))
  have hH := continuousOn_prabhakarIntegral (ω := ω) (γ := σ) hρ hν hab hh
  have h2 := (integrableOn_prabhakarKernel_smul_of_continuousOn (ω := ω) (γ := γ) hρ hμ
    (hH.mono (Icc_subset_Icc_right hx.2))).const_mul c
  rw [← prabhakarIntegral_prabhakarIntegral hρ hμ hν hh hx, prabhakarIntegral_def,
    prabhakarIntegral_def, prabhakarIntegral_def, ← integral_const_mul, ← integral_add h1 h2]
  exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
/-- **Left-sided inversion (integral after derivative)** on $[a, b]$. -/
theorem leftWeightedGenFracIntegral_leftWeightedGenFracDeriv {B : ℝ → ℝ} {α β a b x : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    leftWeightedGenFracIntegral B α β a w (leftWeightedGenFracDeriv B α β a b w f) x = f x := by
  let h : ℝ → ℝ := fun s ↦ w s * f s
  have hh : ContinuousOn h (Icc a b) := hw.mul hf
  let Td : (ℝ → ℝ) → ℝ → ℝ := fun g t ↦
    g t - genFracMu α * prabhakarIntegral β β (-genFracMu α) 1 a g t
  have hD_eq : ∀ t ∈ Icc a b, w t * leftWeightedGenFracDeriv B α β a b w f t =
      (genFracPhi B α)⁻¹ * Td h t := fun t ht ↦ by
    have hml : prabhakarIntegral β β (-genFracMu α) 1 a (fun s ↦ w s * f s) t =
        ∫ s in a..t, w s * f s * (t - s) ^ (β - 1) *
          Real.mittagLeffler β β (-genFracMu α * (t - s) ^ β) := by
      rw [prabhakarIntegral_eq_intervalIntegral_mul ht.1]
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [Real.prabhakar_one_gamma]
    rw [leftWeightedGenFracDeriv_eq_volterra hab hα hβ hB hw hw0 hf ht, ← hml]
    dsimp only [Td, h]; field_simp [hw0 t ht]
  have hPhi_ne : genFracPhi B α ≠ 0 := genFracPhi_ne_zero hα.2.ne hB
  rw [leftWeightedGenFracIntegral_congrOn (f₂ := fun t ↦ (w t)⁻¹ * ((genFracPhi B α)⁻¹ * Td h t))
      (fun t ht ↦ by dsimp only; rw [← hD_eq t ht, inv_mul_cancel_left₀ (hw0 t ht)]) hx,
    leftWeightedGenFracIntegral_def, leftWeightedRLIntegral_eq_riemannLiouvilleIntegral]
  have hrl : riemannLiouvilleIntegral β a
      (fun s ↦ w s * ((w s)⁻¹ * ((genFracPhi B α)⁻¹ * Td h s))) x =
      (genFracPhi B α)⁻¹ * prabhakarIntegral β β (-genFracMu α) 0 a (Td h) x := by
    rw [riemannLiouvilleIntegral_congr fun s hs ↦
        mul_inv_cancel_left₀ (hw0 s ⟨hs.1.le, hs.2.le.trans hx.2⟩) _,
      ← prabhakarIntegral_zero_gamma β β (-genFracMu α) a]
    change prabhakarIntegral β β (-genFracMu α) 0 a ((genFracPhi B α)⁻¹ • Td h) x = _
    rw [prabhakarIntegral_const_smul, smul_eq_mul]
  have hlin := prabhakarIntegral_add_smul (ω := -genFracMu α) (γ := 0) (σ := 1) hβ hβ hβ hab.le
    hh hx (-genFracMu α)
  simp only [zero_add, neg_mul] at hlin
  have hres := prabhakarIntegral_resolvent_add (ω := -genFracMu α) hβ hh hx
  simp only [neg_mul, sub_neg_eq_add] at hres
  have hvol : Td h x + genFracMu α * prabhakarIntegral β β (-genFracMu α) 0 a (Td h) x = h x := by
    dsimp only [Td]
    rw [show (fun t ↦ h t - genFracMu α * prabhakarIntegral β β (-genFracMu α) 1 a h t) =
      fun t ↦ h t + -(genFracMu α * prabhakarIntegral β β (-genFracMu α) 1 a h t) from by
        ext t; ring,
      hlin]; linear_combination -genFracMu α * hres
  rw [hrl, ← genFracPhi_mul_genFracMu hα.2.ne]
  calc genFracPhi B α * ((w x)⁻¹ * ((genFracPhi B α)⁻¹ * Td h x)) +
        genFracPhi B α * genFracMu α * ((w x)⁻¹ * ((genFracPhi B α)⁻¹ *
          prabhakarIntegral β β (-genFracMu α) 0 a (Td h) x))
      = (w x)⁻¹ * (Td h x + genFracMu α * prabhakarIntegral β β (-genFracMu α) 0 a (Td h) x) := by
          field_simp [hPhi_ne, hw0 x hx]
    _ = (w x)⁻¹ * (w x * f x) := by rw [hvol]
    _ = f x := inv_mul_cancel_left₀ (hw0 x hx) (f x)
/-- **Left-sided inversion (derivative after integral)** on $[a, b]$. -/
theorem leftWeightedGenFracDeriv_leftWeightedGenFracIntegral {B : ℝ → ℝ} {α β a b x : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    leftWeightedGenFracDeriv B α β a b w (leftWeightedGenFracIntegral B α β a w f) x = f x := by
  let h : ℝ → ℝ := fun s ↦ w s * f s
  have hh : ContinuousOn h (Icc a b) := hw.mul hf
  let Ti : (ℝ → ℝ) → ℝ → ℝ := fun g t ↦
    g t + genFracMu α * prabhakarIntegral β β (-genFracMu α) 0 a g t
  have hPhi_ne : genFracPhi B α ≠ 0 := genFracPhi_ne_zero hα.2.ne hB
  have hI_eq : ∀ t ∈ Icc a b, w t * leftWeightedGenFracIntegral B α β a w f t =
      genFracPhi B α * Ti h t := fun t ht ↦ by
    rw [leftWeightedGenFracIntegral_def, leftWeightedRLIntegral_eq_riemannLiouvilleIntegral,
      ← prabhakarIntegral_zero_gamma β β (-genFracMu α) a, ← genFracPhi_mul_genFracMu hα.2.ne]
    dsimp only [Ti, h]; field_simp [hw0 t ht]
  have hg_cont : ContinuousOn (fun t ↦ (w t)⁻¹ * (genFracPhi B α * Ti h t)) (Icc a b) :=
    (hw.inv₀ hw0).mul (continuousOn_const.mul
      (hh.add (continuousOn_const.mul (continuousOn_prabhakarIntegral hβ hβ hab.le hh))))
  rw [leftWeightedGenFracDeriv_congrOn (f₂ := fun t ↦ (w t)⁻¹ * (genFracPhi B α * Ti h t))
      (fun t ht ↦ by dsimp only; rw [← hI_eq t ht, inv_mul_cancel_left₀ (hw0 t ht)]) hx,
    leftWeightedGenFracDeriv_eq_volterra hab hα hβ hB hw hw0 hg_cont hx]
  have hint : (∫ s in a..x, w s * ((w s)⁻¹ * (genFracPhi B α * Ti h s)) * (x - s) ^ (β - 1) *
        Real.mittagLeffler β β (-genFracMu α * (x - s) ^ β)) =
      genFracPhi B α * prabhakarIntegral β β (-genFracMu α) 1 a (Ti h) x := by
    rw [prabhakarIntegral_eq_intervalIntegral_mul hx.1, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs
      rw [Real.prabhakar_one_gamma, mul_inv_cancel_left₀ (hw0 s ⟨hs.1, hs.2.trans hx.2⟩)]; ring
  have hlin := prabhakarIntegral_add_smul (ω := -genFracMu α) (γ := 1) (σ := 0) hβ hβ hβ hab.le
    hh hx (genFracMu α)
  rw [add_zero] at hlin; have hres := prabhakarIntegral_resolvent_add (ω := -genFracMu α) hβ hh hx
  simp only [neg_mul, sub_neg_eq_add] at hres
  have hvol : Ti h x - genFracMu α * prabhakarIntegral β β (-genFracMu α) 1 a (Ti h) x = h x := by
    dsimp only [Ti] at hlin ⊢; rw [hlin]; linear_combination -genFracMu α * hres
  rw [hint]
  calc (genFracPhi B α)⁻¹ * ((w x)⁻¹ * (genFracPhi B α * Ti h x) -
        genFracMu α * (w x)⁻¹ *
          (genFracPhi B α * prabhakarIntegral β β (-genFracMu α) 1 a (Ti h) x))
      = (w x)⁻¹ * (Ti h x - genFracMu α * prabhakarIntegral β β (-genFracMu α) 1 a (Ti h) x) := by
          field_simp [hPhi_ne, hw0 x hx]
    _ = (w x)⁻¹ * (w x * f x) := by rw [hvol]
    _ = f x := inv_mul_cancel_left₀ (hw0 x hx) (f x)
/-- **Right-sided inversion (integral after derivative)** on $[a, b]$. -/
theorem rightWeightedGenFracIntegral_rightWeightedGenFracDeriv {B : ℝ → ℝ} {α β a b x : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    rightWeightedGenFracIntegral B α β b w (rightWeightedGenFracDeriv B α β a b w f) x = f x := by
  let w' : ℝ → ℝ := fun t ↦ w (a + b - t); let f' : ℝ → ℝ := fun t ↦ f (a + b - t)
  rw [rightWeightedGenFracIntegral_eq_leftWeightedGenFracIntegral_rev B α β a b w _ x,
    leftWeightedGenFracIntegral_congrOn (f₂ := leftWeightedGenFracDeriv B α β a b w' f')
      (fun t ht ↦ by
        rw [rightWeightedGenFracDeriv_eq_leftWeightedGenFracDeriv_rev hab (rev_mem_Icc ht) w f]
        simp only [w', f', show ∀ u : ℝ, a + b - (a + b - u) = u by intro u; ring])
      (rev_mem_Icc hx)]
  have hinv := leftWeightedGenFracIntegral_leftWeightedGenFracDeriv (B := B) (α := α) (β := β)
    hab hα hβ hB (continuousOn_rev_Icc hw) (fun _ ht ↦ hw0 _ (rev_mem_Icc ht))
    (continuousOn_rev_Icc hf) (rev_mem_Icc hx)
  change leftWeightedGenFracIntegral B α β a w' (leftWeightedGenFracDeriv B α β a b w' f')
      (a + b - x) = f' (a + b - x) at hinv
  simpa only [f', show a + b - (a + b - x) = x by ring] using hinv
/-- **Right-sided inversion (derivative after integral)** on $[a, b]$. -/
theorem rightWeightedGenFracDeriv_rightWeightedGenFracIntegral {B : ℝ → ℝ} {α β a b x : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    rightWeightedGenFracDeriv B α β a b w (rightWeightedGenFracIntegral B α β b w f) x = f x := by
  let w' : ℝ → ℝ := fun t ↦ w (a + b - t); let f' : ℝ → ℝ := fun t ↦ f (a + b - t)
  rw [rightWeightedGenFracDeriv_eq_leftWeightedGenFracDeriv_rev hab hx w _,
    leftWeightedGenFracDeriv_congrOn (f₂ := leftWeightedGenFracIntegral B α β a w' f')
      (fun t ht ↦ by
        rw [rightWeightedGenFracIntegral_eq_leftWeightedGenFracIntegral_rev B α β a b w f
          (a + b - t)]
        simp only [w', f', show ∀ u : ℝ, a + b - (a + b - u) = u by intro u; ring])
      (rev_mem_Icc hx)]
  have hinv := leftWeightedGenFracDeriv_leftWeightedGenFracIntegral (B := B) (α := α) (β := β)
    hab hα hβ hB (continuousOn_rev_Icc hw) (fun _ ht ↦ hw0 _ (rev_mem_Icc ht))
    (continuousOn_rev_Icc hf) (rev_mem_Icc hx)
  change leftWeightedGenFracDeriv B α β a b w' (leftWeightedGenFracIntegral B α β a w' f')
      (a + b - x) = f' (a + b - x) at hinv
  simpa only [f', show a + b - (a + b - x) = x by ring] using hinv
end InversionTheorems

/-! ### Boundary-Free Weighted Integration by Parts -/
section WeightedIntegrationByParts
private lemma integrable_simplex_mittagLeffler {α β a b : ℝ} (hab : a < b) (hβ : 0 < β)
    {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    Integrable ({p : ℝ × ℝ | p.1 < p.2}.indicator fun p : ℝ × ℝ ↦
      u p.1 * v p.2 * (p.2 - p.1) ^ (β - 1) *
        Real.mittagLeffler β β (-genFracMu α * (p.2 - p.1) ^ β))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let K : ℝ × ℝ → ℝ := fun p ↦ u p.1 * v p.2 * (p.2 - p.1) ^ (β - 1) *
    Real.mittagLeffler β β (-genFracMu α * (p.2 - p.1) ^ β)
  have hu_int : IntegrableOn u (Ioo a b) :=
    (hu.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hv_int : IntegrableOn v (Ioo a b) :=
    (hv.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hml_meas : Measurable fun p : ℝ × ℝ ↦
      (p.2 - p.1) ^ (β - 1) * Real.mittagLeffler β β (-genFracMu α * (p.2 - p.1) ^ β) :=
    ((measurable_id.pow_const (β - 1)).mul (((Real.contDiff_mittagLeffler hβ β).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const
        fun _ ↦ Or.inr hβ.le))).measurable)).comp (measurable_snd.sub measurable_fst)
  have hK_meas : AEStronglyMeasurable (S.indicator K)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) :=
    (((hu_int.1.comp_fst.mul hv_int.1.comp_snd).mul hml_meas.aestronglyMeasurable).congr
      (Eventually.of_forall fun p ↦ by dsimp only [K, Pi.mul_apply]; ring)).indicator
      (isOpen_lt continuous_fst continuous_snd).measurableSet
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  obtain ⟨Mm, hMm⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Real.contDiff_mittagLeffler hβ β).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hβ.le))).continuousOn
    (s := Icc (0 : ℝ) (b - a))
  have hMu_nn : 0 ≤ Mu := (abs_nonneg _).trans (hMu a ⟨le_rfl, hab.le⟩)
  have hMv_nn : 0 ≤ Mv := (abs_nonneg _).trans (hMv a ⟨le_rfl, hab.le⟩)
  have hMm_nn : 0 ≤ Mm := (abs_nonneg _).trans (hMm 0 ⟨le_rfl, sub_nonneg.mpr hab.le⟩)
  have hbound : ∀ x ∈ Ioo a b, ∀ s ∈ Ioo x b, ‖K (x, s)‖ ≤ (Mu * Mv * Mm) * (s - x) ^ (β - 1) :=
    fun x hx s hs ↦ by
      have hxs : 0 < s - x := sub_pos.mpr hs.1
      have hux : |u x| ≤ Mu := hMu x (Ioo_subset_Icc_self hx)
      have hvs : |v s| ≤ Mv := hMv s ⟨hx.1.le.trans hs.1.le, hs.2.le⟩
      have hml : |Real.mittagLeffler β β (-genFracMu α * (s - x) ^ β)| ≤ Mm :=
        hMm (s - x) ⟨hxs.le, by linarith [hx.1, hs.2]⟩
      rw [Real.norm_eq_abs]; dsimp only [K]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hxs _)]
      calc |u x| * |v s| * (s - x) ^ (β - 1) * |Real.mittagLeffler β β (-genFracMu α * (s - x) ^ β)|
          ≤ (Mu * Mv) * (s - x) ^ (β - 1) * Mm := by gcongr
        _ = (Mu * Mv * Mm) * (s - x) ^ (β - 1) := by ring
  have hdom (x : ℝ) (hx : x ∈ Ioo a b) : IntegrableOn (fun s ↦ (Mu * Mv * Mm) * (s - x) ^ (β - 1))
      (Ioo x b) := by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (s - x) ^ (β - 1)) volume x b := by
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := b - x) (by linarith)).comp_sub_right x
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2.le).mp h1).const_mul _
  have hslice (x : ℝ) (hx : x ∈ Ioo a b) : IntegrableOn (fun s ↦ K (x, s)) (Ioo x b) := by
    have h1 : ContinuousOn (fun s ↦ u x * v s) (Ioo x b) :=
      continuousOn_const.mul (hv.mono fun s hs ↦ ⟨hx.1.le.trans hs.1.le, hs.2.le⟩)
    have h2 : ContinuousOn (fun s ↦ (s - x) ^ (β - 1)) (Ioo x b) :=
      (continuousOn_id.sub continuousOn_const).rpow_const
        fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.1.ne')
    have h3 : ContinuousOn
        (fun s ↦ Real.mittagLeffler β β (-genFracMu α * (s - x) ^ β)) (Ioo x b) :=
      ((Real.contDiff_mittagLeffler hβ β).continuous.comp (continuous_const.mul
        ((continuous_id.sub continuous_const).rpow_const (p := β)
          fun _ ↦ Or.inr hβ.le))).continuousOn
    exact (hdom x hx).mono' (((h1.mul h2).mul h3).aestronglyMeasurable measurableSet_Ioo)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hbound x hx s hs)
  rw [integrable_prod_iff hK_meas]; refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine ((integrable_indicator_iff measurableSet_Ioo).mpr (by
      rw [IntegrableOn, Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hx.1.le)]
      exact hslice x hx)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    by_cases hlt : x < s <;> simp [S, hlt, hs.2]
  · refine (integrableOn_const (C := (Mu * Mv * Mm) * ((b - a) ^ β / β))
      (measure_Ioo_lt_top (a := a) (b := b)).ne).mono' hK_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), show
      (∫ s in Ioo a b, ‖S.indicator K (x, s)‖) = ∫ s in Ioo x b, ‖K (x, s)‖ by
        rw [← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hx.1.le),
          ← integral_indicator (s := Ioo x b) measurableSet_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          by_cases hlt : x < s <;> simp [S, hlt, hs.2]]
    refine (setIntegral_mono_on (hslice x hx).norm (hdom x hx) measurableSet_Ioo
      (hbound x hx)).trans ?_
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.2.le,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t ^ (β - 1)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]
    have : (b - x) ^ β ≤ (b - a) ^ β :=
      Real.rpow_le_rpow (sub_nonneg.mpr hx.2.le) (by linarith [hx.1]) hβ.le
    gcongr
/-- Boundary-free weighted generalized fractional IBP for continuous functions on $[a, b]$. -/
theorem integral_mul_rightWeightedGenFracDeriv_of_continuousOn {B : ℝ → ℝ} {α β a b : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∫ x in a..b, f x * rightWeightedGenFracDeriv B α β a b w g x =
      ∫ x in a..b, w x ^ 2 * g x *
        leftWeightedGenFracDeriv B α β a b w (fun t ↦ f t / w t ^ 2) x := by
  have hfw2 : ContinuousOn (fun t ↦ f t / w t ^ 2) (Icc a b) :=
    hf.div (hw.pow 2) fun t ht ↦ pow_ne_zero 2 (hw0 t ht)
  let K : ℝ × ℝ → ℝ := fun p ↦ (f p.1 / w p.1) * (w p.2 * g p.2) * (p.2 - p.1) ^ (β - 1) *
    Real.mittagLeffler β β (-genFracMu α * (p.2 - p.1) ^ β)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hK_prod := integrable_simplex_mittagLeffler (α := α) hab hβ (hf.div hw hw0) (hw.mul hg)
  have hK_int : IntegrableOn (S.indicator K) (Ioo a b ×ˢ Ioo a b) (volume.prod volume) := by
    rwa [IntegrableOn, ← Measure.prod_restrict]
  have hlhs : ∀ x ∈ Ioo a b, (∫ s in Ioo a b, S.indicator K (x, s)) =
      f x * (w x)⁻¹ * ∫ s in x..b, w s * g s * (s - x) ^ (β - 1) *
        Real.mittagLeffler β β (-genFracMu α * (s - x) ^ β) := fun x hx ↦ by
    rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
      ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hx.1.le),
      ← integral_indicator (s := Ioo x b) measurableSet_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      by_cases hxs : x < s
      · rw [indicator_of_mem (show (x, s) ∈ S from hxs),
          indicator_of_mem (show s ∈ Ioo x b from ⟨hxs, hs.2⟩)]
        dsimp only [K]; rw [div_eq_mul_inv]; ring
      · simp [S, hxs]
  have hrhs : ∀ s ∈ Ioo a b, (∫ x in Ioo a b, S.indicator K (x, s)) =
      w s * g s * ∫ x in a..s, w x * (f x / w x ^ 2) * (s - x) ^ (β - 1) *
        Real.mittagLeffler β β (-genFracMu α * (s - x) ^ β) := fun s hs ↦ by
    rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
      ← Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le),
      ← integral_indicator (s := Ioo a s) measurableSet_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      by_cases hxs : x < s
      · rw [indicator_of_mem (show (x, s) ∈ S from hxs),
          indicator_of_mem (show x ∈ Ioo a s from ⟨hx.1, hxs⟩)]; dsimp only [K]
        field_simp [hw0 x (Ioo_subset_Icc_self hx)]
      · simp [S, hxs]
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    ((hf.mul hg).mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have hLi : IntervalIntegrable (fun x ↦ f x * (w x)⁻¹ * ∫ s in x..b, w s * g s *
      (s - x) ^ (β - 1) * Real.mittagLeffler β β (-genFracMu α * (s - x) ^ β)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr <| hK_prod.integral_prod_left.congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact hlhs x hx)
  have hRi : IntervalIntegrable (fun s ↦ w s * g s * ∫ x in a..s, w x * (f x / w x ^ 2) *
      (s - x) ^ (β - 1) * Real.mittagLeffler β β (-genFracMu α * (s - x) ^ β)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr <| hK_prod.integral_prod_right.congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hrhs s hs)
  have hL : (∫ x in a..b, f x * rightWeightedGenFracDeriv B α β a b w g x) =
      (genFracPhi B α)⁻¹ * ((∫ x in a..b, f x * g x) - genFracMu α *
        ∫ x in a..b, f x * (w x)⁻¹ * ∫ s in x..b, w s * g s * (s - x) ^ (β - 1) *
          Real.mittagLeffler β β (-genFracMu α * (s - x) ^ β)) := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ (genFracPhi B α)⁻¹ * (f x * g x -
        genFracMu α * (f x * (w x)⁻¹ * ∫ s in x..b, w s * g s * (s - x) ^ (β - 1) *
          Real.mittagLeffler β β (-genFracMu α * (s - x) ^ β)))) (fun x hx ↦ by
        rw [rightWeightedGenFracDeriv_eq_volterra hab hα hβ hB hw hw0 hg
          (by rwa [uIcc_of_le hab.le] at hx)]; ring),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hfg (hLi.const_mul _),
      intervalIntegral.integral_const_mul]
  have hR : (∫ s in a..b, w s ^ 2 * g s *
        leftWeightedGenFracDeriv B α β a b w (fun t ↦ f t / w t ^ 2) s) =
      (genFracPhi B α)⁻¹ * ((∫ s in a..b, f s * g s) - genFracMu α *
        ∫ s in a..b, w s * g s * ∫ x in a..s, w x * (f x / w x ^ 2) * (s - x) ^ (β - 1) *
          Real.mittagLeffler β β (-genFracMu α * (s - x) ^ β)) := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ (genFracPhi B α)⁻¹ * (f s * g s -
        genFracMu α * (w s * g s * ∫ x in a..s, w x * (f x / w x ^ 2) * (s - x) ^ (β - 1) *
          Real.mittagLeffler β β (-genFracMu α * (s - x) ^ β)))) (fun s hs ↦ by
        rw [uIcc_of_le hab.le] at hs
        rw [leftWeightedGenFracDeriv_eq_volterra hab hα hβ hB hw hw0 hfw2 hs]
        field_simp [hw0 s hs]),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hfg (hRi.const_mul _),
      intervalIntegral.integral_const_mul]
  rw [hL, hR]; congr 3
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← setIntegral_congr_fun measurableSet_Ioo hlhs, ← setIntegral_congr_fun measurableSet_Ioo hrhs,
    ← setIntegral_prod _ hK_int, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ S.indicator K p.swap) hK_int.swap]; rfl
/-- Boundary-free weighted generalized fractional IBP (left-to-right) on $C([a, b])$. -/
theorem integral_mul_leftWeightedGenFracDeriv_of_continuousOn {B : ℝ → ℝ} {α β a b : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f g : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ t ∈ Icc a b, w t ≠ 0)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∫ x in a..b, f x * leftWeightedGenFracDeriv B α β a b w g x =
      ∫ x in a..b, w x ^ 2 * g x *
        rightWeightedGenFracDeriv B α β a b w (fun t ↦ f t / w t ^ 2) x := by
  have hsymm := integral_mul_rightWeightedGenFracDeriv_of_continuousOn
    (B := B) (f := fun t ↦ w t ^ 2 * g t) (g := fun t ↦ f t / w t ^ 2) hab hα hβ hB hw hw0
    ((hw.pow 2).mul hg) (hf.div (hw.pow 2) fun t ht ↦ pow_ne_zero 2 (hw0 t ht))
  rw [hsymm]; exact (intervalIntegral.integral_congr fun x hx ↦ by
    rw [uIcc_of_le hab.le] at hx
    rw [leftWeightedGenFracDeriv_congrOn (f₂ := g) (fun t ht ↦
      mul_div_cancel_left₀ _ (pow_ne_zero 2 (hw0 t ht))) hx,
      mul_div_cancel₀ _ (pow_ne_zero 2 (hw0 x hx))]).symm
/-- Boundary-free weighted generalized fractional IBP (right-to-left) on $H^1(a, b)$. -/
theorem integral_mul_rightWeightedGenFracDeriv {B : ℝ → ℝ} {α β a b : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f g : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwpos : ∀ t ∈ Icc a b, 0 < w t)
    (hf : MemIntervalH1 a b f) (hg : MemIntervalH1 a b g) :
    ∫ x in a..b, f x * rightWeightedGenFracDeriv B α β a b w g x =
      ∫ x in a..b, w x ^ 2 * g x *
        leftWeightedGenFracDeriv B α β a b w (fun t ↦ f t / w t ^ 2) x :=
  integral_mul_rightWeightedGenFracDeriv_of_continuousOn hab hα hβ hB hw.continuousOn
    (fun t ht ↦ (hwpos t ht).ne') hf.continuousOn hg.continuousOn
/-- Boundary-free weighted generalized fractional IBP (left-to-right) on $H^1(a, b)$. -/
theorem integral_mul_leftWeightedGenFracDeriv {B : ℝ → ℝ} {α β a b : ℝ}
    (hab : a < b) (hα : α ∈ Ico 0 1) (hβ : 0 < β) (hB : B α ≠ 0)
    {w f g : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc a b)) (hwpos : ∀ t ∈ Icc a b, 0 < w t)
    (hf : MemIntervalH1 a b f) (hg : MemIntervalH1 a b g) :
    ∫ x in a..b, f x * leftWeightedGenFracDeriv B α β a b w g x =
      ∫ x in a..b, w x ^ 2 * g x *
        rightWeightedGenFracDeriv B α β a b w (fun t ↦ f t / w t ^ 2) x :=
  integral_mul_leftWeightedGenFracDeriv_of_continuousOn hab hα hβ hB hw.continuousOn
    (fun t ht ↦ (hwpos t ht).ne') hf.continuousOn hg.continuousOn
end WeightedIntegrationByParts

/-! ### Benchmark Evaluations and Sharpness Witnesses -/
section Witnesses
/-- Caputo–Fabrizio left-derivative witness: $({}^R_{0, 1} D^{1/2, 1} 1)(x) = 2\mathrm{e}^{-x}$. -/
theorem leftWeightedGenFracDeriv_caputoFabrizio_half_const_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) (fun _ ↦ 1) x =
      2 * Real.exp (-x) := by
  rw [leftWeightedGenFracDeriv_caputoFabrizio_volterra zero_lt_one ⟨by norm_num, by norm_num⟩
    (by norm_num) continuousOn_const hx]
  have hphi : genFracPhi (fun _ ↦ 1) (1 / 2) = 1 / 2 := by rw [genFracPhi_def]; norm_num
  have hmu : genFracMu (1 / 2) = 1 := by rw [genFracMu_def]; norm_num
  have hint : ∫ s in (0 : ℝ)..x, 1 * Real.exp (-(1 : ℝ) * (x - s)) = 1 - Real.exp (-x) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ Real.exp (s - x)) (f' := fun s : ℝ ↦ 1 * Real.exp (-(1 : ℝ) * (x - s)))
      (fun s _ ↦ ((hasDerivAt_id' s).sub_const x).exp.congr_deriv (by
        rw [one_mul, mul_one, neg_one_mul, neg_sub]))
      (Continuous.intervalIntegrable (by fun_prop) 0 x)
    rw [sub_self, zero_sub, Real.exp_zero] at hftc; linarith [hftc]
  rw [hphi, hmu, hint]; ring
/-- Caputo–Fabrizio right-derivative witness:
$({}^R D^{1/2, 1}_{1, 1} (-1))(x) = -2\mathrm{e}^{-(1 - x)}$. -/
theorem rightWeightedGenFracDeriv_caputoFabrizio_half_const_neg_one {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    rightWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 (fun _ ↦ 1) (fun _ ↦ -1) x =
      -2 * Real.exp (-(1 - x)) := by
  rw [show (fun _ : ℝ ↦ (-1 : ℝ)) = (-1 : ℝ) • fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp,
    rightWeightedGenFracDeriv_const_smul,
    rightWeightedGenFracDeriv_eq_leftWeightedGenFracDeriv_rev zero_lt_one hx]
  have hL := leftWeightedGenFracDeriv_caputoFabrizio_half_const_one
    (x := 0 + 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [hL, zero_add]; ring
/-- Sharpness witness for $w^2$ conjugation in weighted IBP on $H^1(0, 1)$ with $w(x) = x + 1$. -/
theorem integral_mul_rightWeightedGenFracDeriv_lt_left_weight_witness :
    let w : ℝ → ℝ := fun x ↦ x + 1
    MemIntervalH1 0 1 w ∧ ContDiffOn ℝ 1 w (Icc 0 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 < w x) ∧
    (∫ x in (0 : ℝ)..1, w x * rightWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 w w x) <
      ∫ x in (0 : ℝ)..1, w x * leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 w w x := by
  let w : ℝ → ℝ := fun x ↦ x + 1
  have hw_cont : Continuous w := continuous_id.add continuous_const
  have hw_cd : ContDiffOn ℝ 1 w (Icc 0 1) := (contDiff_id.add contDiff_const).contDiffOn
  have hw_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < w x := fun x hx ↦ by dsimp [w]; linarith [hx.1]
  have hw_ne : ∀ x ∈ Icc (0 : ℝ) 1, w x ≠ 0 := fun x hx ↦ (hw_pos x hx).ne'
  refine ⟨memIntervalH1_of_contDiffOn hw_cd, hw_cd, hw_pos, ?_⟩
  have hphi : (genFracPhi (fun _ ↦ 1) (1 / 2))⁻¹ = 2 := by rw [genFracPhi_def]; norm_num
  have hmu : genFracMu (1 / 2) = 1 := by rw [genFracMu_def]; norm_num
  have hfw : ContinuousOn (fun t ↦ w t / w t ^ 2) (Icc 0 1) :=
    hw_cont.continuousOn.div (hw_cont.pow 2).continuousOn fun t ht ↦ pow_ne_zero 2 (hw_ne t ht)
  have hdiff_pt : ∀ x ∈ Icc (0 : ℝ) 1,
      w x * leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 w w x -
        w x ^ 2 * w x * leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 w
          (fun t ↦ w t / w t ^ 2) x =
      2 * ∫ s in (0 : ℝ)..x, (w x ^ 2 - w s ^ 2) * Real.exp (-(x - s)) := fun x hx ↦ by
    rw [leftWeightedGenFracDeriv_eq_volterra zero_lt_one ⟨by norm_num, by norm_num⟩ zero_lt_one
        one_ne_zero hw_cont.continuousOn hw_ne hw_cont.continuousOn hx,
      leftWeightedGenFracDeriv_eq_volterra zero_lt_one ⟨by norm_num, by norm_num⟩ zero_lt_one
        one_ne_zero hw_cont.continuousOn hw_ne hfw hx, hphi, hmu]
    simp only [sub_self, Real.rpow_zero, Real.rpow_one, Real.mittagLeffler_one_one, one_mul,
      mul_one]
    have hcongr2 : ∫ s in (0 : ℝ)..x, w s * (w s / w s ^ 2) * Real.exp (-1 * (x - s)) =
        ∫ s in (0 : ℝ)..x, Real.exp (-1 * (x - s)) := intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs; field_simp [hw_ne s ⟨hs.1, hs.2.trans hx.2⟩]
    rw [hcongr2]
    set I1 := ∫ s in (0 : ℝ)..x, w s * w s * Real.exp (-1 * (x - s))
    set I2 := ∫ s in (0 : ℝ)..x, Real.exp (-1 * (x - s))
    have h1 : w x * (2 * (w x - (w x)⁻¹ * I1)) -
        w x ^ 2 * w x * (2 * (w x / w x ^ 2 - (w x)⁻¹ * I2)) =
        2 * (w x ^ 2 * I2 - I1) := by field_simp [hw_ne x hx]; ring
    rw [h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 x)
      (Continuous.intervalIntegrable (by fun_prop) 0 x)]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by rw [neg_one_mul]; ring
  have hc1 : ContinuousOn (fun x ↦ w x * leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 w w x)
      (Icc 0 1) := hw_cont.continuousOn.mul (continuousOn_leftWeightedGenFracDeriv
    zero_lt_one zero_lt_one hw_cont.continuousOn hw_ne hw_cont.continuousOn)
  have hc2 : ContinuousOn (fun x ↦ w x ^ 2 * w x *
      leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 w (fun t ↦ w t / w t ^ 2) x) (Icc 0 1) :=
    ((hw_cont.pow 2).mul hw_cont).continuousOn.mul (continuousOn_leftWeightedGenFracDeriv
      zero_lt_one zero_lt_one hw_cont.continuousOn hw_ne hfw)
  have hpos_int : 0 < ∫ x in (0 : ℝ)..1,
      (w x * leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 w w x -
        w x ^ 2 * w x * leftWeightedGenFracDeriv (fun _ ↦ 1) (1 / 2) 1 0 1 w
          (fun t ↦ w t / w t ^ 2) x) :=
    intervalIntegral.integral_pos zero_lt_one (hc1.sub hc2) (fun x hx ↦ by
      rw [hdiff_pt x ⟨hx.1.le, hx.2⟩]
      exact mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hx.1.le fun s hs ↦
        mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by dsimp [w]; linarith [hs.1])
          (by dsimp [w]; linarith [hs.2]) 2)) (Real.exp_pos _).le))
      ⟨1, right_mem_Icc.mpr zero_le_one, by
        rw [hdiff_pt 1 ⟨zero_le_one, le_rfl⟩]
        exact mul_pos zero_lt_two (intervalIntegral.integral_pos zero_lt_one
          (((continuous_const.sub (hw_cont.pow 2)).mul (Real.continuous_exp.comp
            ((continuous_const.sub continuous_id).neg))).continuousOn)
          (fun s hs ↦ mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by dsimp [w]; linarith [hs.1])
            (by dsimp [w]; linarith [hs.2]) 2)) (Real.exp_pos _).le)
          ⟨0, left_mem_Icc.mpr zero_le_one, mul_pos (by dsimp [w]; norm_num) (Real.exp_pos _)⟩)⟩
  rw [intervalIntegral.integral_sub ((hc1.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable)
    ((hc2.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable),
    ← integral_mul_rightWeightedGenFracDeriv_of_continuousOn (B := fun _ ↦ 1) (α := 1 / 2)
      (β := 1) zero_lt_one ⟨by norm_num, by norm_num⟩ zero_lt_one one_ne_zero hw_cont.continuousOn
      hw_ne hw_cont.continuousOn hw_cont.continuousOn] at hpos_int
  linarith
/-- Negative witness: `TauCeti.intervalZeroMeanStep 0 1` does not belong to `MemIntervalH1 0 1`. -/
theorem not_memIntervalH1_step :
    ¬ MemIntervalH1 0 1 (fun t ↦ (TauCeti.intervalZeroMeanStep 0 1 t).re) := by
  intro h; rw [memIntervalH1_iff_isInH1Interval_ofReal] at h
  rw [show (fun t ↦ ((TauCeti.intervalZeroMeanStep 0 1 t).re : ℂ)) =
    TauCeti.intervalZeroMeanStep 0 1 from funext fun t ↦ by
      rw [TauCeti.intervalZeroMeanStep_apply]; split_ifs <;> simp] at h
  exact TauCeti.not_isInH1Interval_step zero_lt_one h
end Witnesses
end MeasureTheory
