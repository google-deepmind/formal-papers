module

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Hornik Compact $C^k$ Density and Polynomial Synthesis for Shallow Networks

Pure-proof under standard Lean axioms of Hornik's (1991) compact $C^k$ universal approximation
theorem for shallow neural
networks on `EuclideanSpace ℝ (Fin d)` with bounded non-constant $C^k(\mathbb{R})$ activations,
plus the smooth non-polynomial variant and `Real.tanh` specialization, using `iteratedFDeriv ℝ j`.

## Main declarations

* `ShallowNetwork.exists_iteratedDeriv_ne_zero_of_bounded_nonconstant`,
  `ShallowNetwork.exists_smooth_mollification_approx_iteratedDeriv`: nonvanishing derivatives and
  smooth mollification.
* `ShallowNetwork.exists_span_approx_monomial_iteratedDeriv`: 1D `C^k([-R, R])` monomial synthesis.
* `ShallowNetwork.exists_eval_iteratedFDeriv_sub_inner_pow_lt_of_iteratedDeriv_ne_zero`,
  `ShallowNetwork.exists_eval_iteratedFDeriv_sub_mvPoly_lt_of_iteratedDeriv_ne_zero`,
  `ShallowNetwork.exists_eval_iteratedFDeriv_sub_inner_pow_lt`,
  `ShallowNetwork.exists_eval_iteratedFDeriv_sub_mvPoly_lt`: ridge-power and polynomial synthesis.
* `ShallowNetwork.exists_mvPolynomial_iteratedFDeriv_sub_lt_of_contDiffOn`,
  `ShallowNetwork.exists_mvPolynomial_iteratedFDeriv_sub_lt`: multivariate `C^k` Weierstrass.
* `ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt_of_iteratedDeriv_ne_zero`,
  `ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn`,
  `ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt`,
  `ShallowNetwork.exists_mem_hypothesisSpace_iteratedFDeriv_sub_lt`,
  `ShallowNetwork.exists_eval_tanh_iteratedFDeriv_sub_lt`: Hornik (1991) compact `C^k` density.
* `ShallowNetwork.witness_tanh_approx_coord_fin2`,
  `ShallowNetwork.witness_const_activation_not_dense`,
  `ShallowNetwork.witness_sq_activation_not_dense_C3`: positive and sharpness witnesses.

## References

* Mingxing Weng, Zhiping Mao, Jie Shen, *Deep collocation method: A framework for solving PDEs
  using neural networks with error control*, arXiv:2502.17203 (2025) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution InnerProductSpace Interval Real

namespace ShallowNetwork

private lemma cdOfTop {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) {n : ℕ∞} :
    ContDiff ℝ (n : WithTop ℕ∞) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma iteratedDeriv_comp_iteratedDeriv (f : ℝ → ℝ) (j m : ℕ) :
    iteratedDeriv j (iteratedDeriv m f) = iteratedDeriv (j + m) f := by
  induction j with | zero => simp | succ j ih => simp [iteratedDeriv_succ, ih, Nat.succ_add]

private lemma contDiff_iteratedDeriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) :=
  contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞)) fun j _ ↦ by
    rw [iteratedDeriv_comp_iteratedDeriv]
    exact hf.differentiable_iteratedDeriv _ (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))

/-! ### Section 1: Non-polynomiality of bounded non-constant smooth functions -/

/-- Every `C^∞` bounded non-constant real function has a nonzero `m`-th derivative for all `m`. -/
theorem exists_iteratedDeriv_ne_zero_of_bounded_nonconstant {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |ρ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, ρ t₁ ≠ ρ t₂) (m : ℕ) : ∃ b : ℝ, iteratedDeriv m ρ b ≠ 0 := by
  by_contra h; push Not at h; obtain ⟨M, hM⟩ := hbdd; obtain ⟨t₁, t₂, hne⟩ := hnc
  cases m with
  | zero => exact hne (by simpa [iteratedDeriv_zero] using (h t₁).trans (h t₂).symm)
  | succ n =>
    let P : Polynomial ℝ := ∑ i ∈ Finset.range (n + 1),
      Polynomial.C ((i.factorial : ℝ)⁻¹ * iteratedDeriv i ρ 0) * Polynomial.X ^ i
    have hP (t : ℝ) : ρ t = P.eval t := by
      have hev : P.eval t = ∑ i ∈ Finset.range (n + 1),
          (i.factorial : ℝ)⁻¹ * iteratedDeriv i ρ 0 * t ^ i := by
        change Polynomial.evalRingHom t P = _
        simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
      rw [hev]; rcases eq_or_ne (0 : ℝ) t with rfl | ht
      · rw [Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [zero_pow hi])
          (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)]; simp [iteratedDeriv_zero]
      · obtain ⟨x', _, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ht
          (cdOfTop (n := (n + 1 : ℕ)) hρ).contDiffOn
        rw [h x', zero_mul, zero_div, sub_eq_zero, taylor_within_apply] at hx'
        rw [hx']; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
          (cdOfTop (n := (i : ℕ)) hρ).contDiffAt left_mem_uIcc]; simp [smul_eq_mul]; ring
    have hdeg : P.degree ≤ 0 := Polynomial.isBoundedUnder_abs_atTop_iff.mp
      ⟨M, eventually_map.mpr (Eventually.of_forall fun t ↦ by rw [← hP t]; exact hM t)⟩
    exact hne (by rw [hP t₁, hP t₂, Polynomial.eq_C_of_degree_le_zero hdeg]; simp)

/-! ### Section 2: Parametric interval integrals and 1D mollification -/

private lemma abs_intervalIntegral_lt_mul {a b C : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hbound : ∀ x ∈ Icc a b, |f x| < C) :
    |∫ x in a..b, f x| < C * (b - a) := by
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont.abs
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := |f xm|)
    (f := f) fun x hx ↦ by
      simpa [Real.norm_eq_abs] using
        hmax ⟨(uIoc_of_le hab.le ▸ hx).1.le, (uIoc_of_le hab.le ▸ hx).2⟩
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at hint
  exact hint.trans_lt (mul_lt_mul_of_pos_right (hbound xm hxm) (sub_pos.mpr hab))

private lemma iteratedDeriv_intervalIntegral_eq {a b : ℝ} {k : ℕ} {G : ℝ → ℝ → ℝ}
    (hG : ∀ s, ContDiff ℝ (k : ℕ∞) (G s))
    (hcont : ∀ j ≤ k, Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv j (G p.1) p.2))
    {j : ℕ} (hj : j ≤ k) (t : ℝ) :
    iteratedDeriv j (fun u ↦ ∫ s in a..b, G s u) t = ∫ s in a..b, iteratedDeriv j (G s) t := by
  induction j generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun u ↦ ∫ s in a..b, G s u) =
      fun u ↦ ∫ s in a..b, iteratedDeriv j (G s) u from funext fun u ↦ ih (by omega) u]
    obtain ⟨C, hC⟩ := (isCompact_uIcc.prod (isCompact_closedBall t 1)).exists_bound_of_continuousOn
      (hcont (j + 1) hj).continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u s ↦ iteratedDeriv j (G s) u) (F' := fun u s ↦ iteratedDeriv (j + 1) (G s) u)
      (ball_mem_nhds t one_pos)
      (Eventually.of_forall fun _ ↦
        ((hcont j (by omega)).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (((hcont j (by omega)).comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)
      (((hcont (j + 1) hj).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun s hs u hu ↦
        hC (s, u) ⟨uIoc_subset_uIcc hs, ball_subset_closedBall hu⟩) intervalIntegrable_const
      (Eventually.of_forall fun s _ u _ ↦ by
        rw [iteratedDeriv_succ]
        have hGs : ContDiff ℝ (j + 1 : ℕ) (G s) := (hG s).of_le (by exact_mod_cast hj)
        exact (hGs.differentiable_iteratedDeriv j
          (by exact_mod_cast Nat.lt_succ_self j) u).hasDerivAt)).2.deriv

private lemma exists_common_delta_uniformContinuousOn {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : Set X} (hK : IsCompact K) {k : ℕ} (F : ℕ → X → Y)
    (hF : ∀ j ≤ k, ContinuousOn (F j) K) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j ≤ k, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (F j x) (F j y) < η := by
  choose d hd hdb using fun j : Fin (k + 1) ↦ Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hF j.val (Nat.lt_succ_iff.mp j.isLt))) η hη
  exact ⟨Finset.univ.inf' Finset.univ_nonempty d,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hd j, fun j hj x hx y hy hxy ↦
      hdb ⟨j, Nat.lt_succ_of_le hj⟩ x hx y hy (hxy.trans_le (Finset.inf'_le d (Finset.mem_univ _)))⟩

private lemma exists_riemann_sum_iteratedDeriv_sub_lt {k : ℕ} {r : ℝ} (hr : 0 < r)
    {φ σ : ℝ → ℝ} (hφ : Continuous φ) (hσ : ContDiff ℝ (k : ℕ∞) σ)
    (hρ_cd : ContDiff ℝ (k : ℕ∞) (fun u ↦ ∫ y in (-r)..r, φ y * σ (u - y))) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ (N : ℕ) (c s : Fin N → ℝ), ∀ j ≤ k, ∀ t ∈ Icc (-R) R,
      |iteratedDeriv j (fun u ↦ (∑ i : Fin N, c i * σ (u - s i)) -
        ∫ y in (-r)..r, φ y * σ (u - y)) t| < ε := by
  let G : ℝ → ℝ → ℝ := fun y u ↦ φ y * σ (u - y)
  have hGcd (y : ℝ) : ContDiff ℝ (k : ℕ∞) (G y) :=
    contDiff_const.mul (hσ.comp (contDiff_id.sub contDiff_const))
  have hGderiv (j : ℕ) (y u : ℝ) : iteratedDeriv j (G y) u = φ y * iteratedDeriv j σ (u - y) := by
    rw [show G y = fun x ↦ φ y * σ (x - y) from rfl, iteratedDeriv_const_mul_field (φ y),
      iteratedDeriv_comp_sub_const]
  have hGcont (j : ℕ) (hj : j ≤ k) : Continuous fun p : ℝ × ℝ ↦ iteratedDeriv j (G p.1) p.2 := by
    rw [show (fun p : ℝ × ℝ ↦ iteratedDeriv j (G p.1) p.2) = fun p ↦
        φ p.1 * iteratedDeriv j σ (p.2 - p.1) from funext fun p ↦ hGderiv j p.1 p.2]
    exact (hφ.comp continuous_fst).mul ((hσ.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp
      (continuous_snd.sub continuous_fst))
  let K : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-max R 0) (max R 0)
  obtain ⟨δ, hδpos, hδ⟩ := exists_common_delta_uniformContinuousOn (K := K)
    (isCompact_Icc.prod isCompact_Icc) (fun j (p : ℝ × ℝ) ↦ iteratedDeriv j (G p.1) p.2)
    (fun j hj ↦ (hGcont j hj).continuousOn) (by positivity : 0 < ε / (2 * r))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * r / δ)
  let N := N₀ + 1; let h := 2 * r / (N : ℝ)
  have hNpos : 0 < N := Nat.succ_pos N₀; have hhpos : 0 < h := by positivity
  have hhlt : h < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).mpr
    (by linarith [(div_lt_iff₀ hδpos).mp (hN₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self N₀)))])
  let pt (i : ℕ) : ℝ := -r + (i : ℝ) * h
  have hpt_sub (i : ℕ) : pt (i + 1) - pt i = h := by simp [pt, Nat.cast_add]; ring
  have hptN : pt N = r := by simp only [pt, h]; field_simp [Nat.cast_ne_zero.mpr hNpos.ne']; ring
  refine ⟨N, fun i ↦ h * φ (pt i.val), fun i ↦ pt i.val, fun j hj t ht ↦ ?_⟩
  have ht' : t ∈ Icc (-max R 0) (max R 0) :=
    ⟨by linarith [ht.1, le_max_left R 0], ht.2.trans (le_max_left R 0)⟩
  have hcd_i (i : Fin N) : ContDiffAt ℝ j (fun u ↦ h * φ (pt i.val) * σ (u - pt i.val)) t :=
    contDiffAt_const.mul ((hσ.comp (contDiff_id.sub contDiff_const)).of_le
      (by exact_mod_cast hj)).contDiffAt
  have hint_g (a b : ℝ) : IntervalIntegrable (fun y ↦ iteratedDeriv j (G y) t) volume a b :=
    ((hGcont j hj).comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hsub : iteratedDeriv j (fun u ↦ (∑ i : Fin N, h * φ (pt i.val) * σ (u - pt i.val)) -
        ∫ y in (-r)..r, G y u) t = ∑ i : Fin N, ∫ y in pt i.val..pt (i.val + 1),
        (iteratedDeriv j (G (pt i.val)) t - iteratedDeriv j (G y) t) := by
    rw [iteratedDeriv_fun_sub (ContDiffAt.sum fun i _ ↦ hcd_i i)
      (hρ_cd.of_le (by exact_mod_cast hj)).contDiffAt,
      iteratedDeriv_intervalIntegral_eq hGcd hGcont hj t, iteratedDeriv_fun_sum fun i _ ↦ hcd_i i]
    have hsp : ∫ y in (-r)..r, iteratedDeriv j (G y) t =
        ∑ i : Fin N, ∫ y in pt i.val..pt (i.val + 1), iteratedDeriv j (G y) t := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∫ y in pt i..pt (i + 1), iteratedDeriv j (G y) t),
        intervalIntegral.sum_integral_adjacent_intervals fun i _ ↦ hint_g _ _]; simp [pt, hptN]
    rw [hsp, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const,
      intervalIntegral.integral_sub intervalIntegrable_const (hint_g _ _),
      intervalIntegral.integral_const, smul_eq_mul, hpt_sub, hGderiv j (pt i.val) t]; ring
  change |iteratedDeriv j (fun u ↦
    (∑ i : Fin N, h * φ (pt i.val) * σ (u - pt i.val)) - ∫ y in (-r)..r, G y u) t| < ε
  rw [hsub]; refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc ∑ i : Fin N, |∫ y in pt i.val..pt (i.val + 1),
          (iteratedDeriv j (G (pt i.val)) t - iteratedDeriv j (G y) t)|
      < ∑ _i : Fin N, (ε / (2 * r)) * h := Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hNpos⟩⟩) fun i _ ↦ by
        have hlt_pt : pt i.val < pt (i.val + 1) := by linarith [hpt_sub i.val]
        have hmem {u : ℝ} (h1 : pt i.val ≤ u) (h2 : u ≤ pt (i.val + 1)) : (u, t) ∈ K := by
          have hiN : (i.val + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt
          have : -r ≤ pt i.val := by simp only [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
          have : -r + (N : ℝ) * h = r := by simpa [pt] using hptN
          have : pt (i.val + 1) = -r + (i.val + 1 : ℝ) * h := by simp [pt]
          exact ⟨⟨by linarith, by nlinarith⟩, ht'⟩
        have hlt_i := abs_intervalIntegral_lt_mul hlt_pt (continuous_const.sub ((hGcont j hj).comp
          (continuous_id.prodMk continuous_const))).continuousOn fun y hy ↦ by
            have hd : dist (pt i.val, t) (y, t) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
              exact (abs_le.mpr ⟨by linarith [hy.2, hpt_sub i.val],
                by linarith [hy.1]⟩).trans_lt hhlt
            simpa [Real.dist_eq] using
              hδ j hj (pt i.val, t) (hmem le_rfl hlt_pt.le) (y, t) (hmem hy.1 hy.2) hd
        rwa [hpt_sub i.val] at hlt_i
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
        field_simp [Nat.cast_ne_zero.mpr hNpos.ne', (show (2 * r : ℝ) ≠ 0 by linarith)]

/-- **Smooth mollification of a `C^k` bounded non-constant activation.** -/
theorem exists_smooth_mollification_approx_iteratedDeriv {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∃ M : ℝ, ∀ t : ℝ, |ρ t| ≤ M) ∧
      (∃ t₁ t₂ : ℝ, ρ t₁ ≠ ρ t₂) ∧
      ∀ (R : ℝ) {ε : ℝ}, 0 < ε → ∃ (N : ℕ) (c s : Fin N → ℝ), ∀ j ≤ k, ∀ t ∈ Icc (-R) R,
        |iteratedDeriv j (fun u ↦ (∑ i : Fin N, c i * σ (u - s i)) - ρ u) t| < ε := by
  obtain ⟨M, hM⟩ := hbdd; obtain ⟨t₁, t₂, hne⟩ := hnc
  have hev (t : ℝ) := (Metric.tendsto_nhds.mp (ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := volume) (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ)) one_pos) hσ.continuous t))
    (|σ t₁ - σ t₂| / 2) (by positivity [sub_ne_zero.mpr hne])
  obtain ⟨n₀, hn1, hn2⟩ := ((hev t₁).and (hev t₂)).exists
  let b : ContDiffBump (0 : ℝ) := ContDiffBump.shrinking one_pos n₀
  let ρ : ℝ → ℝ := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] σ
  have hρ_cd : ContDiff ℝ ∞ ρ := b.hasCompactSupport_normed.contDiff_convolution_left _
    b.contDiff_normed hσ.continuous.locallyIntegrable
  have hρ_bdd (t : ℝ) : |ρ t| ≤ M := by
    simpa [Real.norm_eq_abs] using b.norm_normed_convolution_le (μ := volume) (g := σ)
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x) t
  have hρ_ne : ρ t₁ ≠ ρ t₂ := fun heq ↦ by
    have h1 : |ρ t₁ - σ t₁| < |σ t₁ - σ t₂| / 2 := by simpa [Real.dist_eq, ρ, b] using hn1
    have h2 : |ρ t₂ - σ t₂| < |σ t₁ - σ t₂| / 2 := by simpa [Real.dist_eq, ρ, b] using hn2
    have htri : |σ t₁ - σ t₂| ≤ |ρ t₁ - σ t₁| + |ρ t₂ - σ t₂| := by
      rw [show σ t₁ - σ t₂ = (σ t₁ - ρ t₁) + (ρ t₂ - σ t₂) by linarith]
      exact (abs_add_le _ _).trans (by rw [abs_sub_comm])
    linarith
  have hρ_fun : ρ = fun u ↦ ∫ y in (-b.rOut)..b.rOut, b.normed volume y * σ (u - y) :=
    funext fun u ↦ by
      rw [intervalIntegral.integral_of_le (by linarith [b.rOut_pos])]; symm
      have hsupp : Function.support (fun y ↦ b.normed volume y * σ (u - y)) ⊆
          Ioc (-b.rOut) b.rOut := fun y hy ↦ by
        have hb : y ∈ ball (0 : ℝ) b.rOut := b.support_normed_eq.subset (left_ne_zero_of_mul hy)
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hb; exact ⟨hb.1, hb.2.le⟩
      simpa [ρ, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy ↦ by_contra fun h ↦ hy (hsupp h)
  refine ⟨ρ, hρ_cd, ⟨M, hρ_bdd⟩, ⟨t₁, t₂, hρ_ne⟩, fun R {ε} hε ↦ ?_⟩
  simpa [hρ_fun] using exists_riemann_sum_iteratedDeriv_sub_lt b.rOut_pos
    (b.contDiff_normed (n := (0 : ℕ∞))).continuous hσ (hρ_fun ▸ cdOfTop hρ_cd) R hε

/-! ### Section 3: 1D monomial synthesis via iterated difference quotients -/

private def shiftedDerivAtom (ρ : ℝ → ℝ) (b : ℝ) (m : ℕ) (w t : ℝ) : ℝ :=
  t ^ m * iteratedDeriv m ρ (w * t + b)

private lemma contDiff_shiftedDerivAtom {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (b : ℝ) (m : ℕ)
    (w : ℝ) : ContDiff ℝ ∞ (shiftedDerivAtom ρ b m w) :=
  (contDiff_id.pow m).mul ((contDiff_iteratedDeriv_top hρ m).comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))

private lemma continuous_sub_shift_fst {F : ℝ × ℝ → ℝ} (hF : Continuous F) (w h : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ F (w + p.1 * h, p.2) - F (w, p.2)) :=
  (hF.comp ((continuous_const.add (continuous_fst.mul continuous_const)).prodMk continuous_snd)).sub
    (hF.comp (continuous_const.prodMk continuous_snd))

private lemma iteratedDeriv_shiftedDerivAtom_continuous {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (b : ℝ) (m j : ℕ) :
    Continuous fun p : ℝ × ℝ ↦ iteratedDeriv j (shiftedDerivAtom ρ b m p.1) p.2 := by
  have heq (p : ℝ × ℝ) : iteratedDeriv j (shiftedDerivAtom ρ b m p.1) p.2 =
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (m.descFactorial i * p.2 ^ (m - i)) *
        (p.1 ^ (j - i) * iteratedDeriv (j - i) (iteratedDeriv m ρ) (p.1 * p.2 + b)) := by
    have hf : ContDiffAt ℝ j (fun x : ℝ ↦ x ^ m) p.2 := (cdOfTop (contDiff_id.pow m)).contDiffAt
    have hg : ContDiffAt ℝ j (fun x : ℝ ↦ iteratedDeriv m ρ (p.1 * x + b)) p.2 :=
      (cdOfTop ((contDiff_iteratedDeriv_top hρ m).comp
        ((contDiff_const.mul contDiff_id).add contDiff_const))).contDiffAt
    rw [show shiftedDerivAtom ρ b m p.1 = (fun x : ℝ ↦ x ^ m) *
        (fun x : ℝ ↦ iteratedDeriv m ρ (p.1 * x + b)) from rfl, iteratedDeriv_mul hf hg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [iteratedDeriv_pow]; congr 1
    have hs : ContDiff ℝ (j - i : ℕ) (fun z ↦ iteratedDeriv m ρ (z + b)) :=
      cdOfTop ((contDiff_iteratedDeriv_top hρ m).comp (contDiff_id.add contDiff_const))
    simpa [iteratedDeriv_comp_add_const] using congrFun (iteratedDeriv_comp_const_mul hs p.1) p.2
  rw [show (fun p : ℝ × ℝ ↦ iteratedDeriv j (shiftedDerivAtom ρ b m p.1) p.2) = _ from funext heq]
  have hterm (i : ℕ) : Continuous fun p : ℝ × ℝ ↦ (j.choose i : ℝ) *
      (m.descFactorial i * p.2 ^ (m - i)) *
        (p.1 ^ (j - i) * iteratedDeriv (j - i) (iteratedDeriv m ρ) (p.1 * p.2 + b)) :=
    (continuous_const.mul (continuous_const.mul (continuous_snd.pow _))).mul
      ((continuous_fst.pow _).mul ((contDiff_iteratedDeriv_top (contDiff_iteratedDeriv_top hρ m)
        (j - i)).continuous.comp ((continuous_fst.mul continuous_snd).add continuous_const)))
  fun_prop

private lemma shiftedDerivAtom_diffQuot_eq_integral {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (b : ℝ) (m : ℕ) (w h : ℝ) (hh : h ≠ 0) (t : ℝ) :
    h⁻¹ * (shiftedDerivAtom ρ b m (w + h) t - shiftedDerivAtom ρ b m w t) =
      ∫ u in (0 : ℝ)..1, shiftedDerivAtom ρ b (m + 1) (w + u * h) t := by
  have hderiv (u : ℝ) : HasDerivAt (fun s : ℝ ↦ shiftedDerivAtom ρ b m (w + s * h) t)
      (h * shiftedDerivAtom ρ b (m + 1) (w + u * h) t) u := by
    have hin : HasDerivAt (fun s : ℝ ↦ (w + s * h) * t + b) (h * t) u := by
      simpa using ((((hasDerivAt_id u).mul_const h).const_add w).mul_const t).add_const b
    have hdρ : HasDerivAt (iteratedDeriv m ρ)
        (iteratedDeriv (m + 1) ρ ((w + u * h) * t + b)) ((w + u * h) * t + b) := by
      rw [iteratedDeriv_succ]
      exact ((contDiff_iteratedDeriv_top hρ m).differentiable (by simp) _).hasDerivAt
    change HasDerivAt (fun s ↦ t ^ m * (iteratedDeriv m ρ ∘ fun s ↦ (w + s * h) * t + b) s) _ u
    convert (hdρ.comp u hin).const_mul (t ^ m) using 1; simp only [shiftedDerivAtom, pow_succ]; ring
  have hcont : Continuous fun u : ℝ ↦ h * shiftedDerivAtom ρ b (m + 1) (w + u * h) t :=
    continuous_const.mul (continuous_const.mul
      ((contDiff_iteratedDeriv_top hρ (m + 1)).continuous.comp (by fun_prop)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    (hcont.intervalIntegrable 0 1)
  rw [show w + 1 * h = w + h by ring, show w + 0 * h = w by ring,
    intervalIntegral.integral_const_mul] at hftc
  have := congrArg (h⁻¹ * ·) hftc; rw [← mul_assoc, inv_mul_cancel₀ hh, one_mul] at this
  exact this.symm

private lemma exists_shiftedDerivAtom_diffQuot_approx {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (b : ℝ) (k m : ℕ) (w R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ h : ℝ, 0 < h ∧ ∀ j ≤ k, ∀ t ∈ Icc (-R) R, |iteratedDeriv j (fun x ↦
      h⁻¹ * (shiftedDerivAtom ρ b m (w + h) x - shiftedDerivAtom ρ b m w x) -
        shiftedDerivAtom ρ b (m + 1) w x) t| < η := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_common_delta_uniformContinuousOn
    (K := Icc (w - 1) (w + 1) ×ˢ Icc (-max R 0) (max R 0)) (isCompact_Icc.prod isCompact_Icc)
    (fun j (p : ℝ × ℝ) ↦ iteratedDeriv j (shiftedDerivAtom ρ b (m + 1) p.1) p.2)
    (fun j _ ↦ (iteratedDeriv_shiftedDerivAtom_continuous hρ b (m + 1) j).continuousOn) hη
  let h := min (1 / 2) (δ / 2); have hhpos : 0 < h := lt_min (by norm_num) (half_pos hδpos)
  have hh1 : h ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hhδ : h < δ := (min_le_right _ _).trans_lt (half_lt_self hδpos)
  refine ⟨h, hhpos, fun j hj t ht ↦ ?_⟩
  have ht' : t ∈ Icc (-max R 0) (max R 0) :=
    ⟨by linarith [ht.1, le_max_left R 0], ht.2.trans (le_max_left R 0)⟩
  let G : ℝ → ℝ → ℝ := fun u x ↦
    shiftedDerivAtom ρ b (m + 1) (w + u * h) x - shiftedDerivAtom ρ b (m + 1) w x
  have hGcd (u : ℝ) : ContDiff ℝ (k : ℕ∞) (G u) :=
    cdOfTop ((contDiff_shiftedDerivAtom hρ b (m + 1) _).sub (contDiff_shiftedDerivAtom hρ b _ _))
  have hGsub (j' : ℕ) (u x : ℝ) : iteratedDeriv j' (G u) x =
      iteratedDeriv j' (shiftedDerivAtom ρ b (m + 1) (w + u * h)) x -
        iteratedDeriv j' (shiftedDerivAtom ρ b (m + 1) w) x :=
    iteratedDeriv_fun_sub (cdOfTop (contDiff_shiftedDerivAtom hρ b (m + 1) _)).contDiffAt
      (cdOfTop (contDiff_shiftedDerivAtom hρ b (m + 1) _)).contDiffAt
  have hGcont (j' : ℕ) (_ : j' ≤ k) :
      Continuous fun p : ℝ × ℝ ↦ iteratedDeriv j' (G p.1) p.2 := by
    rw [show (fun p : ℝ × ℝ ↦ iteratedDeriv j' (G p.1) p.2) = fun p ↦
        iteratedDeriv j' (shiftedDerivAtom ρ b (m + 1) (w + p.1 * h)) p.2 -
          iteratedDeriv j' (shiftedDerivAtom ρ b (m + 1) w) p.2 from
      funext fun p ↦ hGsub j' p.1 p.2]
    exact continuous_sub_shift_fst (iteratedDeriv_shiftedDerivAtom_continuous hρ b (m + 1) j') w h
  have hfun_eq : (fun x ↦ h⁻¹ * (shiftedDerivAtom ρ b m (w + h) x - shiftedDerivAtom ρ b m w x) -
        shiftedDerivAtom ρ b (m + 1) w x) = fun x ↦ ∫ u in (0 : ℝ)..1, G u x := funext fun x ↦ by
    rw [shiftedDerivAtom_diffQuot_eq_integral hρ b m w h hhpos.ne' x]
    have hint : IntervalIntegrable (fun u ↦ shiftedDerivAtom ρ b (m + 1) (w + u * h) x)
        volume 0 1 := (continuous_const.mul ((contDiff_iteratedDeriv_top hρ (m + 1)).continuous.comp
      (by fun_prop))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const]; simp
  rw [hfun_eq, iteratedDeriv_intervalIntegral_eq hGcd hGcont hj t]
  simpa using abs_intervalIntegral_lt_mul zero_lt_one
    ((hGcont j hj).comp (continuous_id.prodMk continuous_const)).continuousOn fun u hu ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [hGsub j u t]
      have hdist : dist (w + u * h, t) (w, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          add_sub_cancel_left, abs_of_nonneg (mul_nonneg hu.1 hhpos.le)]; nlinarith [hu.2]
      simpa [Real.dist_eq] using hδ j hj (w + u * h, t)
        ⟨⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, ht'⟩
        (w, t) ⟨⟨by linarith, by linarith⟩, ht'⟩ hdist

private lemma exists_span_approx_shiftedDerivAtom {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (b : ℝ) (k m : ℕ) : ∀ (w R : ℝ) {ε : ℝ}, 0 < ε →
      ∃ g ∈ Submodule.span ℝ {f : ℝ → ℝ | ∃ a : ℝ, f = fun u ↦ ρ (a * u + b)},
        ∀ j ≤ k, ∀ t ∈ Icc (-R) R,
          |iteratedDeriv j (fun u ↦ g u - shiftedDerivAtom ρ b m w u) t| < ε := by
  have hVcd : ∀ {g : ℝ → ℝ}, g ∈ Submodule.span ℝ {f | ∃ a : ℝ, f = fun u ↦ ρ (a * u + b)} →
      ContDiff ℝ ∞ g := fun hg ↦ by
    induction hg using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, rfl⟩
                 exact hρ.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    | zero => exact contDiff_const | add _ _ _ _ h1 h2 => exact h1.add h2
    | smul _ _ _ ih => exact contDiff_const.mul ih
  induction m with
  | zero =>
    intro w R ε hε; refine ⟨fun u ↦ ρ (w * u + b), Submodule.subset_span ⟨w, rfl⟩, fun j _ t _ ↦ ?_⟩
    have h0 : (fun u ↦ ρ (w * u + b) - shiftedDerivAtom ρ b 0 w u) = fun _ ↦ 0 :=
      funext fun u ↦ by simp [shiftedDerivAtom]
    rw [h0, iteratedDeriv_fun_const_zero, abs_zero]; exact hε
  | succ m ih =>
    intro w R ε hε
    obtain ⟨h, hhpos, hdiff⟩ := exists_shiftedDerivAtom_diffQuot_approx hρ b k m w R (half_pos hε)
    obtain ⟨g₁, hg₁, h1⟩ := ih (w + h) R (by positivity : 0 < h * ε / 4)
    obtain ⟨g₂, hg₂, h2⟩ := ih w R (by positivity : 0 < h * ε / 4)
    refine ⟨h⁻¹ • (g₁ - g₂), Submodule.smul_mem _ _ (sub_mem hg₁ hg₂), fun j hj t ht ↦ ?_⟩
    set f1 := shiftedDerivAtom ρ b m (w + h); set f2 := shiftedDerivAtom ρ b m w
    set f3 := shiftedDerivAtom ρ b (m + 1) w
    have hf1 := (hVcd hg₁).sub (contDiff_shiftedDerivAtom hρ b m (w + h))
    have hf2 := (hVcd hg₂).sub (contDiff_shiftedDerivAtom hρ b m w)
    have hf3 : ContDiff ℝ ∞ (fun u ↦ h⁻¹ * (f1 u - f2 u) - f3 u) :=
      ((contDiff_const (c := h⁻¹)).mul ((contDiff_shiftedDerivAtom hρ b m (w + h)).sub
        (contDiff_shiftedDerivAtom hρ b m w))).sub (contDiff_shiftedDerivAtom hρ b (m + 1) w)
    rw [show (fun u ↦ (h⁻¹ • (g₁ - g₂)) u - f3 u) = fun u ↦
        (h⁻¹ * (g₁ u - f1 u) + -(h⁻¹ * (g₂ u - f2 u))) + (h⁻¹ * (f1 u - f2 u) - f3 u) from
        funext fun u ↦ by simp [smul_eq_mul]; ring,
      iteratedDeriv_fun_add (cdOfTop (((contDiff_const (c := h⁻¹)).mul hf1).add
        ((contDiff_const (c := h⁻¹)).mul hf2).neg)).contDiffAt (cdOfTop hf3).contDiffAt,
      iteratedDeriv_fun_add (cdOfTop ((contDiff_const (c := h⁻¹)).mul hf1)).contDiffAt
        (cdOfTop ((contDiff_const (c := h⁻¹)).mul hf2).neg).contDiffAt,
      iteratedDeriv_const_mul_field h⁻¹, iteratedDeriv_fun_neg, iteratedDeriv_const_mul_field h⁻¹]
    have htri : ∀ x y z : ℝ, |(x + y) + z| ≤ |x| + |y| + |z| := fun x y z ↦ by
      linarith [abs_add_le (x + y) z, abs_add_le x y]
    have hbd := htri (h⁻¹ * iteratedDeriv j (fun u ↦ g₁ u - f1 u) t)
      (-(h⁻¹ * iteratedDeriv j (fun u ↦ g₂ u - f2 u) t))
      (iteratedDeriv j (fun u ↦ h⁻¹ * (f1 u - f2 u) - f3 u) t)
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hhpos)] at hbd
    have h1' := mul_lt_mul_of_pos_left (h1 j hj t ht) (inv_pos.mpr hhpos)
    have h2' := mul_lt_mul_of_pos_left (h2 j hj t ht) (inv_pos.mpr hhpos)
    have hmul : h⁻¹ * (h * ε / 4) = ε / 4 := by field_simp [hhpos.ne']
    linarith [hdiff j hj t ht]

/-- **1D monomial synthesis in `C^k([-R, R])`.** -/
theorem exists_span_approx_monomial_iteratedDeriv {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {m : ℕ} {b : ℝ} (hb : iteratedDeriv m ρ b ≠ 0) (k : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ Submodule.span ℝ {f : ℝ → ℝ | ∃ w : ℝ, f = fun u ↦ ρ (w * u + b)},
      ∀ j ≤ k, ∀ t ∈ Icc (-R) R, |iteratedDeriv j (fun u ↦ g u - u ^ m) t| < ε := by
  set α := iteratedDeriv m ρ b
  obtain ⟨g, hg, happrox⟩ :=
    exists_span_approx_shiftedDerivAtom hρ b k m 0 R (mul_pos (abs_pos.mpr hb) hε)
  refine ⟨α⁻¹ • g, Submodule.smul_mem _ _ hg, fun j hj t ht ↦ ?_⟩
  have heq : (fun u : ℝ ↦ (α⁻¹ • g) u - u ^ m) =
      fun u ↦ α⁻¹ * (g u - shiftedDerivAtom ρ b m 0 u) := funext fun u ↦ by
    simp only [shiftedDerivAtom, zero_mul, zero_add, Pi.smul_apply, smul_eq_mul]
    have hα : α ≠ 0 := hb; change α⁻¹ * g u - u ^ m = α⁻¹ * (g u - u ^ m * α); field_simp [hα]
  rw [heq, iteratedDeriv_const_mul_field α⁻¹, abs_mul, abs_inv]
  have hlt := mul_lt_mul_of_pos_left (happrox j hj t ht) (inv_pos.mpr (abs_pos.mpr hb))
  rwa [inv_mul_cancel_left₀ (abs_ne_zero.mpr hb)] at hlt

/-! ### Section 4: Ridge-power and multivariate polynomial synthesis -/

section Multivariate
variable {d : ℕ}

private lemma ridge_approx_transfer {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (k : ℕ∞) f)
    {K : Set (EuclideanSpace ℝ (Fin d))} (w : EuclideanSpace ℝ (Fin d)) (b R ε : ℝ)
    (hR : ∀ x ∈ K, ⟪w, x⟫_ℝ + b ∈ Icc (-R) R)
    (h1 : ∀ j ≤ k, ∀ t ∈ Icc (-R) R, |iteratedDeriv j f t| < ε / (max 1 ‖w‖) ^ k) :
    ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ f (⟪w, y⟫_ℝ + b)) x‖ < ε := by
  set Cw : ℝ := (max 1 ‖w‖) ^ k
  have hCw : 0 < Cw := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖w‖)) k
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ w
  have hL : ‖L‖ ≤ ‖w‖ := (ContinuousLinearMap.opNorm_le_iff (norm_nonneg w)).mpr fun y ↦ by
    simpa [L, Real.norm_eq_abs] using abs_real_inner_le_norm w y
  intro j hj x hx
  have hcomp := L.norm_iteratedFDeriv_comp_right_le (f := fun t ↦ f (t + b))
    (hf.comp (contDiff_id.add contDiff_const)) x (by exact_mod_cast hj)
  have hnm : iteratedDeriv j (fun t ↦ f (t + b)) (L x) = iteratedDeriv j f (⟪w, x⟫_ℝ + b) := by
    simp [L, iteratedDeriv_comp_add_const]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, hnm] at hcomp
  have hpow : ‖L‖ ^ j ≤ Cw := (pow_le_pow_left₀ (norm_nonneg L) hL j).trans
    ((pow_le_pow_left₀ (norm_nonneg w) (le_max_right 1 ‖w‖) j).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖w‖) hj))
  calc ‖iteratedFDeriv ℝ j (fun y ↦ f (⟪w, y⟫_ℝ + b)) x‖
      ≤ |iteratedDeriv j f (⟪w, x⟫_ℝ + b)| * ‖L‖ ^ j := hcomp
    _ ≤ |iteratedDeriv j f (⟪w, x⟫_ℝ + b)| * Cw := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ < (ε / Cw) * Cw := mul_lt_mul_of_pos_right (h1 j hj _ (hR x hx)) hCw
    _ = ε := div_mul_cancel₀ ε hCw.ne'

private lemma compact_inner_add_bound {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ⟪w, x⟫_ℝ + b ∈ Icc (-R) R := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    ((continuous_const.inner continuous_id).add continuous_const : Continuous
      fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b).continuousOn
  exact ⟨max R 0, le_max_right _ _, fun x hx ↦
    abs_le.mp (by simpa [Real.norm_eq_abs] using (hR x hx).trans (le_max_left R 0))⟩

private lemma norm_iteratedFDeriv_sub_triangle {j : ℕ}
    {f g h : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hfg : ContDiffAt ℝ j (fun y ↦ f y - g y) x) (hgh : ContDiffAt ℝ j (fun y ↦ g y - h y) x)
    {ε₁ ε₂ : ℝ} (h1 : ‖iteratedFDeriv ℝ j (fun y ↦ f y - g y) x‖ < ε₁)
    (h2 : ‖iteratedFDeriv ℝ j (fun y ↦ g y - h y) x‖ < ε₂) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f y - h y) x‖ < ε₁ + ε₂ := by
  rw [show (fun y ↦ f y - h y) = (fun y ↦ f y - g y) + (fun y ↦ g y - h y) from
    funext fun _ ↦ by simp only [Pi.add_apply]; ring, iteratedFDeriv_add_apply hfg hgh]
  exact (norm_add_le _ _).trans_lt (add_lt_add h1 h2)

private lemma exists_mem_hypothesisSpace_approx_span {k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ)
    {S : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (hS_cd : ∀ f ∈ S, ContDiff ℝ (k : ℕ∞) f)
    (hS_approx : ∀ f ∈ S, ∀ ε > 0, ∃ g ∈ hypothesisSpace d σ,
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ g y - f y) x‖ < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ Submodule.span ℝ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ hypothesisSpace d σ,
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ g y - f y) x‖ < ε := by
  have hmem_cd : ∀ {u}, u ∈ Submodule.span ℝ S → ContDiff ℝ (k : ℕ∞) u := fun hu ↦ by
    induction hu using Submodule.span_induction with
    | mem v hv => exact hS_cd v hv | zero => exact contDiff_const
    | add _ _ _ _ h1 h2 => exact h1.add h2 | smul _ _ _ ih => exact contDiff_const.mul ih
  have hhyp_cd : ∀ {g}, g ∈ hypothesisSpace d σ → ContDiff ℝ (k : ℕ∞) g := fun hg ↦ by
    obtain ⟨N, P, rfl⟩ := mem_hypothesisSpace_iff_exists_params.mp hg; exact contDiff_eval hσ P
  induction hf using Submodule.span_induction generalizing ε with
  | mem v hv => exact hS_approx v hv ε hε
  | zero =>
    refine ⟨0, zero_mem _, fun j _ x _ ↦ ?_⟩
    change ‖iteratedFDeriv ℝ j (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ) - (0 : ℝ)) x‖ < ε
    rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ) - (0 : ℝ)) = fun _ ↦ 0 from
      funext fun _ ↦ sub_self 0, iteratedFDeriv_fun_zero]
    dsimp only; rw [norm_zero]; exact hε
  | add v₁ v₂ hv₁ hv₂ ih₁ ih₂ =>
    obtain ⟨g₁, hg₁, h1⟩ := ih₁ (half_pos hε); obtain ⟨g₂, hg₂, h2⟩ := ih₂ (half_pos hε)
    refine ⟨g₁ + g₂, add_mem hg₁ hg₂, fun j hj x hx ↦ ?_⟩
    rw [show (fun y ↦ (g₁ + g₂) y - (v₁ + v₂) y) = (fun y ↦ g₁ y - v₁ y) + (fun y ↦ g₂ y - v₂ y)
        from funext fun _ ↦ by simp; ring,
      iteratedFDeriv_add_apply
        (((hhyp_cd hg₁).sub (hmem_cd hv₁)).of_le (by exact_mod_cast hj)).contDiffAt
        (((hhyp_cd hg₂).sub (hmem_cd hv₂)).of_le (by exact_mod_cast hj)).contDiffAt]
    exact (norm_add_le _ _).trans_lt (by linarith [h1 j hj x hx, h2 j hj x hx])
  | smul c v hv ih =>
    have hcden : 0 < |c| + 1 := by positivity
    obtain ⟨g, hg, h1⟩ := ih (div_pos hε hcden)
    refine ⟨c • g, Submodule.smul_mem _ c hg, fun j hj x hx ↦ ?_⟩
    rw [show (fun y ↦ (c • g) y - (c • v) y) = c • (fun y ↦ g y - v y) from
        funext fun _ ↦ by simp [smul_eq_mul]; ring,
      iteratedFDeriv_const_smul_apply
        (((hhyp_cd hg).sub (hmem_cd hv)).of_le (by exact_mod_cast hj)).contDiffAt,
      norm_smul, Real.norm_eq_abs]
    calc |c| * ‖iteratedFDeriv ℝ j (fun y ↦ g y - v y) x‖
        ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left (h1 j hj x hx).le (abs_nonneg c)
      _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_right (lt_add_one |c|) (div_pos hε hcden)
      _ = ε := mul_div_cancel₀ ε hcden.ne'

/-- **Ridge-power synthesis for smooth non-polynomial activations.** -/
theorem exists_eval_iteratedFDeriv_sub_inner_pow_lt_of_iteratedDeriv_ne_zero
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {m : ℕ} (hm : ∃ b : ℝ, iteratedDeriv m ρ b ≠ 0)
    (k : ℕ) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (w : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N),
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ eval ρ P y - ⟪w, y⟫_ℝ ^ m) x‖ < ε := by
  obtain ⟨b, hb⟩ := hm; obtain ⟨R, _, hR⟩ := compact_inner_add_bound hK w 0
  have hlift : ∀ {g : ℝ → ℝ},
      g ∈ Submodule.span ℝ {f : ℝ → ℝ | ∃ a : ℝ, f = fun u ↦ ρ (a * u + b)} →
        (fun y : EuclideanSpace ℝ (Fin d) ↦ g ⟪w, y⟫_ℝ) ∈ hypothesisSpace d ρ ∧
          ContDiff ℝ ∞ g := fun hg ↦ by
    induction hg using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, rfl⟩
      refine ⟨?_, hρ.comp ((contDiff_const.mul contDiff_id).add contDiff_const)⟩
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (a * ⟪w, y⟫_ℝ + b)) =
          ridgeAtom ρ (a • w) b := funext fun _ ↦ by simp [ridgeAtom_def, inner_smul_left]
      rw [heq, hypothesisSpace_def]; exact Submodule.subset_span ⟨a • w, b, rfl⟩
    | zero => exact ⟨zero_mem _, contDiff_const⟩
    | add _ _ _ _ h1 h2 => exact ⟨add_mem h1.1 h2.1, h1.2.add h2.2⟩
    | smul c _ _ ih => exact ⟨Submodule.smul_mem _ c ih.1, contDiff_const.mul ih.2⟩
  obtain ⟨g, hg, happrox⟩ := exists_span_approx_monomial_iteratedDeriv hρ hb k R
    (div_pos hε (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖w‖)) k))
  obtain ⟨N, P, hP⟩ := mem_hypothesisSpace_iff_exists_params.mp (hlift hg).1
  refine ⟨N, P, fun j hj x hx ↦ ?_⟩
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ eval ρ P y - ⟪w, y⟫_ℝ ^ m) =
      fun y ↦ (fun u : ℝ ↦ g u - u ^ m) (⟪w, y⟫_ℝ + 0) :=
    funext fun y ↦ by simp [congrFun hP y]
  rw [heq]; exact ridge_approx_transfer (cdOfTop ((hlift hg).2.sub (contDiff_id.pow m)))
    w 0 R ε hR happrox j hj x hx

private lemma mvPoly_eval_linComb (v : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval x.ofLp (∑ i : Fin d, v i • MvPolynomial.X i) = ⟪WithLp.toLp 2 v, x⟫_ℝ := by
  rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, mul_comm]

private lemma mvPoly_eval_ridgePoly (w : EuclideanSpace ℝ (Fin d)) (M : ℕ) (a : ℕ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : MvPolynomial.eval y.ofLp (∑ m ∈ Finset.range M,
      MvPolynomial.C (a m) * (∑ i : Fin d, w.ofLp i • MvPolynomial.X i) ^ m) =
      ∑ m ∈ Finset.range M, a m * ⟪w, y⟫_ℝ ^ m := by
  rw [map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_pow, mvPoly_eval_linComb w.ofLp y]

private lemma mvPoly_mem_span_ridgePowers (p : MvPolynomial (Fin d) ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) ∈
      Submodule.span ℝ {f : EuclideanSpace ℝ (Fin d) → ℝ |
        ∃ (w : EuclideanSpace ℝ (Fin d)) (m : ℕ), f = fun x ↦ ⟪w, x⟫_ℝ ^ m} := by
  let ev : MvPolynomial (Fin d) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) :=
    { toFun := fun q x ↦ MvPolynomial.eval x.ofLp q
      map_add' := fun q₁ q₂ ↦ funext fun _ ↦ map_add _ q₁ q₂
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  change ev p ∈ _; rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  have hdense : ∀ q : MvPolynomial (Fin d) ℝ,
      (∀ x ∈ (Set.univ : Set (Fin d → ℝ)), MvPolynomial.eval x q = 0) → q = 0 :=
    fun q hq ↦ MvPolynomial.funext fun x ↦ by simpa using hq x (mem_univ x)
  have hmem : MvPolynomial.homogeneousComponent m p ∈ Submodule.span ℝ
      ((fun v : Fin d → ℝ ↦ (∑ i : Fin d, v i • MvPolynomial.X i) ^ m) '' Set.univ) := by
    rw [TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule Set.univ hdense m]
    exact MvPolynomial.homogeneousComponent_isHomogeneous m p
  have hmap := Submodule.mem_map_of_mem (f := ev) hmem; rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap; rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
  exact ⟨WithLp.toLp 2 v, m, funext fun x ↦ by
    change MvPolynomial.eval x.ofLp ((∑ i : Fin d, v i • MvPolynomial.X i) ^ m) = _
    rw [map_pow, mvPoly_eval_linComb]⟩

private lemma contDiff_mvPoly (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) ↦ a))
  | add _ _ h1 h2 => simpa [map_add] using h1.add h2
  | mul_X _ i ih =>
    simpa [map_mul, MvPolynomial.eval_X] using ih.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- **Multivariate polynomial synthesis for smooth non-polynomial activations.** -/
theorem exists_eval_iteratedFDeriv_sub_mvPoly_lt_of_iteratedDeriv_ne_zero
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hnp : ∀ m : ℕ, ∃ b : ℝ, iteratedDeriv m ρ b ≠ 0)
    (k : ℕ) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (p : MvPolynomial (Fin d) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ j ≤ k, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y ↦ eval ρ P y - MvPolynomial.eval y.ofLp p) x‖ < ε := by
  obtain ⟨g, hg, happrox⟩ := exists_mem_hypothesisSpace_approx_span (cdOfTop hρ)
    (by rintro _ ⟨w, m, rfl⟩; exact cdOfTop ((contDiff_const.inner ℝ contDiff_id).pow m))
    (by rintro _ ⟨w, m, rfl⟩ η hη
        obtain ⟨N, P, hP⟩ := exists_eval_iteratedFDeriv_sub_inner_pow_lt_of_iteratedDeriv_ne_zero
          hρ (hnp m) k hK w hη
        exact ⟨eval ρ P, eval_mem_hypothesisSpace ρ P, hP⟩)
    (mvPoly_mem_span_ridgePowers p) hε
  obtain ⟨N, P, rfl⟩ := mem_hypothesisSpace_iff_exists_params.mp hg; exact ⟨N, P, happrox⟩

/-! ### Section 5: Multivariate `C^k` Weierstrass theorem via Fourier expansion & Taylor series -/

private lemma iteratedDeriv_taylorWithinEval_univ (f : ℝ → ℝ) (M j : ℕ) :
    iteratedDeriv j (taylorWithinEval f (M + j) univ 0) =
      taylorWithinEval (iteratedDeriv j f) M univ 0 := by
  induction j generalizing f with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    have hd : deriv (taylorWithinEval f (M + (j + 1)) univ 0) =
        taylorWithinEval (deriv f) (M + j) univ 0 := funext fun x ↦ by
      rw [show M + (j + 1) = (M + j) + 1 by omega]
      simpa [derivWithin_univ] using
        (hasDerivAt_taylorWithinEval_succ (s := univ) (x₀ := 0) (x := x) f (M + j)).deriv
    rw [iteratedDeriv_succ', hd, ih (deriv f), ← iteratedDeriv_succ']

private lemma iteratedDeriv_re_mul_cexp (c : ℂ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun u : ℝ ↦ (c * Complex.exp (I * (u : ℂ))).re) t =
      (c * I ^ m * Complex.exp (I * (t : ℂ))).re := by
  induction m generalizing c t with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    have hd : deriv (fun u : ℝ ↦ (c * Complex.exp (I * (u : ℂ))).re) =
        fun u : ℝ ↦ (c * I * Complex.exp (I * (u : ℂ))).re := funext fun u ↦ by
      have hI : HasDerivAt (fun x : ℝ ↦ I * (x : ℂ)) I u := by
        simpa using (hasDerivAt_id u).ofReal_comp.const_mul I
      have h1 : HasDerivAt (fun x : ℝ ↦ c * Complex.exp (I * (x : ℂ)))
          (c * (I * Complex.exp (I * (u : ℂ)))) u := by simpa [mul_comm] using hI.cexp.const_mul c
      have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h1).deriv
      change deriv (Complex.reCLM ∘ fun x : ℝ ↦ c * Complex.exp (I * (x : ℂ))) u = _
      rw [h2]; simp [Complex.reCLM_apply, mul_assoc]
    rw [iteratedDeriv_succ', hd, ih (c * I) t]; congr 1; ring

private lemma exists_poly_approx_re_mul_cexp (c : ℂ) (k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (a : ℕ → ℝ), ∀ j ≤ k, ∀ t ∈ Icc (-R) R,
      |iteratedDeriv j (fun u : ℝ ↦ (∑ m ∈ Finset.range M, a m * u ^ m) -
        (c * Complex.exp (I * (u : ℂ))).re) t| < ε := by
  let f : ℝ → ℝ := fun u ↦ (c * Complex.exp (I * (u : ℂ))).re
  have hf_cd : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp
    (contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp))
  set η : ℝ := ε / (‖c‖ + 1); have hη : 0 < η := by positivity
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
    (Real.summable_pow_div_factorial R).tendsto_atTop_zero) η hη
  let M := N₀ + k; let a (m : ℕ) : ℝ := (m.factorial : ℝ)⁻¹ * iteratedDeriv m f 0
  refine ⟨M + 1, a, fun j hj t ht ↦ ?_⟩
  have hpoly_eq : (fun u : ℝ ↦ ∑ m ∈ Finset.range (M + 1), a m * u ^ m) =
      taylorWithinEval f M univ 0 := funext fun u ↦ by
    rw [taylor_within_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [a, smul_eq_mul]; ring
  have hpoly_cd : ContDiff ℝ ∞ (taylorWithinEval f M univ 0) := by
    rw [← hpoly_eq]; exact ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_id.pow m)
  rw [show (fun u ↦ (∑ m ∈ Finset.range (M + 1), a m * u ^ m) - f u) =
      fun u ↦ taylorWithinEval f M univ 0 u - f u from by simp_rw [← hpoly_eq],
    iteratedDeriv_fun_sub (cdOfTop hpoly_cd).contDiffAt (cdOfTop hf_cd).contDiffAt]
  have hMsplit : M = (M - j) + j := (Nat.sub_add_cancel (hj.trans (Nat.le_add_left k N₀))).symm
  have hTD : iteratedDeriv j (taylorWithinEval f M univ 0) t =
      taylorWithinEval (iteratedDeriv j f) (M - j) univ 0 t := by
    conv_lhs => rw [hMsplit]
    exact congrFun (iteratedDeriv_taylorWithinEval_univ f (M - j) j) t
  rw [hTD]; rcases eq_or_ne (0 : ℝ) t with rfl | hne
  · simpa using hε
  · obtain ⟨x', _, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := iteratedDeriv j f)
      (n := M - j) hne (cdOfTop (contDiff_iteratedDeriv_top hf_cd j)).contDiffOn
    have hteq : taylorWithinEval (iteratedDeriv j f) (M - j) (uIcc 0 t) 0 t =
        taylorWithinEval (iteratedDeriv j f) (M - j) univ 0 t := by
      rw [taylor_within_apply, taylor_within_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedDerivWithin_univ, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        (cdOfTop (contDiff_iteratedDeriv_top hf_cd j)).contDiffAt left_mem_uIcc]
    rw [hteq] at hx'; rw [abs_sub_comm, hx', sub_zero]
    have hderiv_le : |iteratedDeriv (M - j + 1) (iteratedDeriv j f) x'| ≤ ‖c‖ := by
      rw [iteratedDeriv_comp_iteratedDeriv, iteratedDeriv_re_mul_cexp]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_exp]; simp
    have ht_le : |t| ≤ R := abs_le.mpr ht
    have htail : R ^ (M - j + 1) / ((M - j + 1).factorial : ℝ) < η := by
      have hd := hN₀ (M - j + 1) (by omega)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    calc |iteratedDeriv (M - j + 1) (iteratedDeriv j f) x' * t ^ (M - j + 1) /
            ((M - j + 1).factorial : ℝ)|
        = |iteratedDeriv (M - j + 1) (iteratedDeriv j f) x'| *
            (|t| ^ (M - j + 1) / ((M - j + 1).factorial : ℝ)) := by
          rw [abs_div, abs_mul, abs_pow, Nat.abs_cast, mul_div_assoc]
      _ ≤ ‖c‖ * (R ^ (M - j + 1) / ((M - j + 1).factorial : ℝ)) := by gcongr
      _ ≤ ‖c‖ * η := mul_le_mul_of_nonneg_left htail.le (norm_nonneg c)
      _ < (‖c‖ + 1) * η := mul_lt_mul_of_pos_right (lt_add_one ‖c‖) hη
      _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma eventually_forall_le {ι : Type*} {l : Filter ι} {k : ℕ}
    (P : ℕ → ι → Prop) (h : ∀ j ≤ k, ∀ᶠ a in l, P j a) : ∀ᶠ a in l, ∀ j ≤ k, P j a :=
  ((Filter.eventually_all_finset (Finset.range (k + 1))).mpr fun j hj ↦
    h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mono fun _ ha j hj ↦
      ha j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private lemma exists_trigSum_approx_of_contDiff_hasCompactSupport {k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
      (freq : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)),
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦
        (∑ n ∈ s, (c n * Complex.exp (I * (⟪freq n, y⟫_ℝ : ℂ))).re) - φ y) x‖ < η := by
  obtain ⟨B, hB⟩ := (hK.union hφ_supp.isCompact).exists_bound_of_continuousOn
    continuous_id.continuousOn
  let B' := max B 0; let r := 1 / (2 * (B' + 1)); have hrpos : 0 < r := by positivity
  let e := (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearEquiv
  let S_lin : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) := r • e.toContinuousLinearMap
  let S_inv : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) := r⁻¹ • e.symm.toContinuousLinearMap
  have hS_li (x : EuclideanSpace ℝ (Fin d)) : S_inv (S_lin x) = x := by
    ext i; simp [S_inv, S_lin, e, hrpos.ne']
  have hS_ri (y : Fin d → ℝ) : S_lin (S_inv y) = y := by ext i; simp [S_inv, S_lin, e, hrpos.ne']
  have hS_ball : ∀ x ∈ K ∪ tsupport φ, S_lin x ∈ ball (0 : Fin d → ℝ) (1 / 2) := fun x hx ↦ by
    rw [mem_ball_zero_iff]; refine (pi_norm_lt_iff (by norm_num)).mpr fun i ↦ ?_
    have hxi : |x.ofLp i| ≤ B' :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x.ofLp i| ≤ ‖x‖).trans
        ((hB x hx).trans (le_max_left _ _))
    change |r * x.ofLp i| < 1 / 2; rw [abs_mul, abs_of_pos hrpos]
    calc r * |x.ofLp i| ≤ r * B' := mul_le_mul_of_nonneg_left hxi hrpos.le
      _ < r * (B' + 1) := mul_lt_mul_of_pos_left (lt_add_one B') hrpos
      _ = 1 / 2 := by simp only [r]; field_simp [(by positivity : B' + 1 ≠ 0)]
  let g : (Fin d → ℝ) → ℂ := fun y ↦ (φ (S_inv y) : ℂ)
  have hg_cd : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (hφ_cd.comp S_inv.contDiff)
  have hg_supp : Function.support g ⊆ ball (0 : Fin d → ℝ) (1 / 2) := fun y hy ↦ by
    simpa [hS_ri y] using hS_ball (S_inv y) (Or.inr (subset_tsupport φ (by simpa [g] using hy)))
  obtain ⟨c, hc⟩ :=
    TauCeti.UnitAddTorus.exists_tendstoUniformlyOn_iteratedFDeriv_sum_cexp hg_cd hg_supp
  set CS : ℝ := (max 1 ‖S_lin‖) ^ k
  have hCS : 0 < CS := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) k
  obtain ⟨s, hs⟩ := (eventually_forall_le (k := k)
    (fun j (s : Finset (Fin d → ℤ)) ↦ ∀ y ∈ ball (0 : Fin d → ℝ) (1 / 2),
      dist (iteratedFDeriv ℝ j (fun z ↦ ∑ n ∈ s,
        c n * Complex.exp (2 * π * I * ∑ i, (n i : ℂ) * z i)) y)
        (iteratedFDeriv ℝ j g y) < η / CS)
    fun j _ ↦ (Metric.tendstoUniformlyOn_iff.mp (hc j) (η / CS) (by positivity)).mono
      fun _ h' y hy ↦ by rw [dist_comm]; exact h' y hy).exists
  let freq (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ 2 * π * r * (n i : ℝ)
  let Q_s : (Fin d → ℝ) → ℂ := fun z ↦
    ∑ n ∈ s, c n * Complex.exp (2 * π * I * ∑ i, (n i : ℂ) * z i)
  have hQs_cd : ContDiff ℝ ∞ Q_s := ContDiff.sum fun _ _ ↦ contDiff_const.mul
    ((contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)))).cexp)
  have htrig_eq (x : EuclideanSpace ℝ (Fin d)) :
      (∑ n ∈ s, (c n * Complex.exp (I * (⟪freq n, x⟫_ℝ : ℂ))).re) = (Q_s (S_lin x)).re := by
    simp only [Q_s, Complex.re_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 2; apply congrArg Complex.exp
    have hin : ⟪freq n, x⟫_ℝ = ∑ i : Fin d, 2 * π * r * (n i : ℝ) * x.ofLp i := by
      simp [freq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hin]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hSx : S_lin x i = r * x.ofLp i := rfl; rw [hSx]; push_cast; ring
  refine ⟨s, c, freq, fun j hj x hx ↦ ?_⟩
  have hdiff : (fun y ↦ (∑ n ∈ s, (c n * Complex.exp (I * (⟪freq n, y⟫_ℝ : ℂ))).re) - φ y) =
      Complex.reCLM ∘ ((Q_s - g) ∘ S_lin) :=
    funext fun y ↦ by rw [htrig_eq y]; simp [g, hS_li y]
  rw [hdiff]; have hQg_cd : ContDiff ℝ ∞ (Q_s - g) := hQs_cd.sub hg_cd
  have hre_le : ‖iteratedFDeriv ℝ j (Complex.reCLM ∘ ((Q_s - g) ∘ S_lin)) x‖ ≤
      ‖iteratedFDeriv ℝ j ((Q_s - g) ∘ S_lin) x‖ := by
    rw [Complex.reCLM.iteratedFDeriv_comp_left
      (hQg_cd.comp S_lin.contDiff).contDiffAt (WithTop.coe_le_coe.mpr le_top)]
    simpa using (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_le_iff zero_le_one).mpr
        fun z ↦ by simpa using Complex.abs_re_le_norm z) (norm_nonneg _))
  have hdist : ‖iteratedFDeriv ℝ j (Q_s - g) (S_lin x)‖ < η / CS := by
    rw [iteratedFDeriv_sub_apply (cdOfTop hQs_cd).contDiffAt (cdOfTop hg_cd).contDiffAt,
      ← dist_eq_norm]
    exact hs j hj (S_lin x) (hS_ball x (Or.inl hx))
  calc ‖iteratedFDeriv ℝ j (Complex.reCLM ∘ ((Q_s - g) ∘ S_lin)) x‖
      ≤ ‖iteratedFDeriv ℝ j (Q_s - g) (S_lin x)‖ * ‖S_lin‖ ^ j :=
        hre_le.trans (S_lin.norm_iteratedFDeriv_comp_right_le (i := j) (hQs_cd.sub hg_cd) x
          (WithTop.coe_le_coe.mpr le_top))
    _ ≤ ‖iteratedFDeriv ℝ j (Q_s - g) (S_lin x)‖ * CS := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖S_lin‖) j).trans
          (pow_le_pow_right₀ (le_max_left 1 ‖S_lin‖) hj)) (norm_nonneg _)
    _ < (η / CS) * CS := mul_lt_mul_of_pos_right hdist hCS
    _ = η := div_mul_cancel₀ _ hCS.ne'

/-- **Multivariate `C^k` Weierstrass approximation (open-neighborhood version).** -/
theorem exists_mvPolynomial_iteratedFDeriv_sub_lt_of_contDiffOn {k : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiffOn ℝ (k : ℕ∞) ψ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin d) ℝ, ∀ j ≤ k, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y ↦ MvPolynomial.eval y.ofLp p - ψ y) x‖ < ε := by
  obtain ⟨gseq, L, hL, _, hg_smooth, hg_lim⟩ :=
    hψ.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv hU hK hKU
  obtain ⟨n₀, hn₀⟩ := (eventually_forall_le (k := k)
    (fun j n ↦ ∀ x ∈ K, dist (iteratedFDeriv ℝ j (gseq n) x) (iteratedFDeriv ℝ j ψ x) < ε / 3)
    fun j hj ↦ (Metric.tendstoUniformlyOn_iff.mp (hg_lim j (by exact_mod_cast hj)) (ε / 3)
      (by positivity)).mono fun _ hn x hx ↦ by rw [dist_comm]; exact hn x hx).exists
  let φ := gseq n₀; have hφ_cd : ContDiff ℝ ∞ φ := (hg_smooth n₀).1
  have hφ_supp : HasCompactSupport φ :=
    hL.of_isClosed_subset (isClosed_tsupport φ) (hg_smooth n₀).2
  have hφ_approx (j : ℕ) (hj : j ≤ k) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) :
      ‖iteratedFDeriv ℝ j (fun y ↦ φ y - ψ y) x‖ < ε / 3 := by
    change ‖iteratedFDeriv ℝ j (φ - ψ) x‖ < ε / 3
    rw [iteratedFDeriv_sub_apply (cdOfTop hφ_cd).contDiffAt
      ((hψ.of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds (hKU hx))), ← dist_eq_norm]
    exact hn₀ j hj x hx
  obtain ⟨s, c, freq, htrig_approx⟩ :=
    exists_trigSum_approx_of_contDiff_hasCompactSupport hK hφ_cd hφ_supp (div_pos hε three_pos)
  let trigTerm (n : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (c n * Complex.exp (I * (⟪freq n, y⟫_ℝ : ℂ))).re
  have hterm_cd (n : Fin d → ℤ) : ContDiff ℝ ∞ (trigTerm n) := Complex.reCLM.contDiff.comp
    (contDiff_const.mul ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.inner ℝ contDiff_id))).cexp))
  have htrig_cd : ContDiff ℝ ∞ (fun y ↦ ∑ n ∈ s, trigTerm n y) := ContDiff.sum fun n _ ↦ hterm_cd n
  have hpoly_term (n : Fin d → ℤ) : ∃ q : MvPolynomial (Fin d) ℝ, ∀ j ≤ k, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y ↦ MvPolynomial.eval y.ofLp q - trigTerm n y) x‖ <
        (ε / 3) / ((s.card : ℝ) + 1) := by
    obtain ⟨Rn, hRn0, hRn⟩ := compact_inner_add_bound hK (freq n) 0
    have hε' : 0 < (ε / 3) / ((s.card : ℝ) + 1) :=
      div_pos (div_pos hε three_pos) (Nat.cast_add_one_pos s.card)
    obtain ⟨M, a, hM⟩ := exists_poly_approx_re_mul_cexp (c n) k hRn0 (div_pos hε'
      (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖freq n‖)) k))
    refine ⟨∑ m ∈ Finset.range M,
      MvPolynomial.C (a m) * (∑ i : Fin d, (freq n).ofLp i • MvPolynomial.X i) ^ m,
      fun j hj x hx ↦ ?_⟩
    let f1 : ℝ → ℝ := fun u ↦ (∑ m ∈ Finset.range M, a m * u ^ m) -
      (c n * Complex.exp (I * (u : ℂ))).re
    have hf1_cd : ContDiff ℝ (k : ℕ∞) f1 := cdOfTop ((ContDiff.sum fun m _ ↦ contDiff_const.mul
      (contDiff_id.pow m)).sub (Complex.reCLM.contDiff.comp (contDiff_const.mul
        ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp))))
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp
          (∑ m ∈ Finset.range M, MvPolynomial.C (a m) *
            (∑ i : Fin d, (freq n).ofLp i • MvPolynomial.X i) ^ m) - trigTerm n y) =
        fun y ↦ f1 (⟪freq n, y⟫_ℝ + 0) :=
      funext fun y ↦ by rw [mvPoly_eval_ridgePoly (freq n) M a y, add_zero]
    rw [heq]; exact ridge_approx_transfer hf1_cd (freq n) 0 Rn _ hRn hM j hj x hx
  choose q hq using hpoly_term
  refine ⟨∑ n ∈ s, q n, fun j hj x hx ↦ ?_⟩
  have hp_trig : ‖iteratedFDeriv ℝ j (fun y ↦ MvPolynomial.eval y.ofLp (∑ n ∈ s, q n) -
      ∑ n ∈ s, trigTerm n y) x‖ < ε / 3 := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp (∑ n ∈ s, q n) -
        ∑ n ∈ s, trigTerm n y) = fun y ↦ ∑ n ∈ s, (MvPolynomial.eval y.ofLp (q n) - trigTerm n y) :=
      funext fun _ ↦ by simp [map_sum, Finset.sum_sub_distrib]
    rw [heq, iteratedFDeriv_fun_sum_apply fun n _ ↦
      (cdOfTop ((contDiff_mvPoly (q n)).sub (hterm_cd n))).contDiffAt]
    calc ‖∑ n ∈ s, iteratedFDeriv ℝ j (fun y ↦ MvPolynomial.eval y.ofLp (q n) - trigTerm n y) x‖
        ≤ ∑ n ∈ s, ‖iteratedFDeriv ℝ j (fun y ↦ MvPolynomial.eval y.ofLp (q n) - trigTerm n y) x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ s, (ε / 3) / ((s.card : ℝ) + 1) := Finset.sum_le_sum fun n _ ↦ (hq n j hj x hx).le
      _ = (s.card : ℝ) * ((ε / 3) / ((s.card : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ((s.card : ℝ) + 1) * ((ε / 3) / ((s.card : ℝ) + 1)) := mul_lt_mul_of_pos_right
          (lt_add_one _) (div_pos (div_pos hε three_pos) (Nat.cast_add_one_pos s.card))
      _ = ε / 3 := mul_div_cancel₀ _ (Nat.cast_add_one_pos s.card).ne'
  have hmid := norm_iteratedFDeriv_sub_triangle
    (cdOfTop ((contDiff_mvPoly _).sub htrig_cd)).contDiffAt
    (cdOfTop (htrig_cd.sub hφ_cd)).contDiffAt hp_trig (htrig_approx j hj x hx)
  have hfin := norm_iteratedFDeriv_sub_triangle (cdOfTop ((contDiff_mvPoly _).sub hφ_cd)).contDiffAt
    ((cdOfTop hφ_cd).contDiffAt.sub
      ((hψ.of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds (hKU hx))))
    hmid (hφ_approx j hj x hx)
  linarith

/-- **Multivariate `C^k` Weierstrass approximation.** -/
theorem exists_mvPolynomial_iteratedFDeriv_sub_lt {k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (k : ℕ∞) ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin d) ℝ, ∀ j ≤ k, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y ↦ MvPolynomial.eval y.ofLp p - ψ y) x‖ < ε :=
  exists_mvPolynomial_iteratedFDeriv_sub_lt_of_contDiffOn isOpen_univ hK (subset_univ K)
    hψ.contDiffOn hε

/-! ### Section 6: Hornik (1991) compact `C^k` density and corollaries -/

/-- **Hornik compact `C^k` density for smooth non-polynomial activations.** -/
theorem exists_eval_iteratedFDeriv_sub_lt_of_iteratedDeriv_ne_zero {k : ℕ}
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hnp : ∀ m : ℕ, ∃ b : ℝ, iteratedDeriv m ρ b ≠ 0)
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiffOn ℝ (k : ℕ∞) ψ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N),
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ eval ρ P y - ψ y) x‖ < ε := by
  obtain ⟨p, hp⟩ :=
    exists_mvPolynomial_iteratedFDeriv_sub_lt_of_contDiffOn hU hK hKU hψ (half_pos hε)
  obtain ⟨N, P, hP⟩ :=
    exists_eval_iteratedFDeriv_sub_mvPoly_lt_of_iteratedDeriv_ne_zero hρ hnp k hK p (half_pos hε)
  refine ⟨N, P, fun j hj x hx ↦ ?_⟩
  simpa [add_halves] using norm_iteratedFDeriv_sub_triangle
    (cdOfTop ((contDiff_eval hρ P).sub (contDiff_mvPoly p))).contDiffAt
    ((cdOfTop (contDiff_mvPoly p)).contDiffAt.sub
      ((hψ.of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds (hKU hx))))
    (hP j hj x hx) (hp j hj x hx)

/-- **Hornik (1991) compact `C^k` density (open-neighborhood version).** -/
theorem exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiffOn ℝ (k : ℕ∞) ψ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N),
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ eval σ P y - ψ y) x‖ < ε := by
  obtain ⟨ρ, hρ_cd, hρ_bdd, hρ_nc, hρ_approx⟩ :=
    exists_smooth_mollification_approx_iteratedDeriv hσ hbdd hnc
  obtain ⟨N₁, P₁, hP₁⟩ := exists_eval_iteratedFDeriv_sub_lt_of_iteratedDeriv_ne_zero hρ_cd
    (exists_iteratedDeriv_ne_zero_of_bounded_nonconstant hρ_cd hρ_bdd hρ_nc)
    hU hK hKU hψ (half_pos hε)
  have hS_approx : ∀ g ∈ {g | ∃ (v : EuclideanSpace ℝ (Fin d)) (b : ℝ), g = ridgeAtom ρ v b},
      ∀ η > 0, ∃ u ∈ hypothesisSpace d σ,
        ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ u y - g y) x‖ < η := by
    rintro _ ⟨v, b, rfl⟩ η hη; obtain ⟨R, _, hR⟩ := compact_inner_add_bound hK v b
    obtain ⟨M, c, s, hM⟩ := hρ_approx R (div_pos hη
      (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖v‖)) k))
    let Q : Params d M := ⟨c, fun _ ↦ v, fun i ↦ b - s i⟩
    refine ⟨eval σ Q, eval_mem_hypothesisSpace σ Q, fun j hj x hx ↦ ?_⟩
    have hdiff_cd : ContDiff ℝ (k : ℕ∞) (fun u ↦ (∑ i : Fin M, c i * σ (u - s i)) - ρ u) :=
      (ContDiff.sum fun i _ ↦ contDiff_const.mul (hσ.comp (contDiff_id.sub contDiff_const))).sub
        (cdOfTop hρ_cd)
    have heq : (fun y ↦ eval σ Q y - ridgeAtom ρ v b y) =
        fun y ↦ (fun u ↦ (∑ i : Fin M, c i * σ (u - s i)) - ρ u) (⟪v, y⟫_ℝ + b) :=
      funext fun y ↦ by
        simp only [eval_def, ridgeAtom_def, Q]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf
    rw [heq]; exact ridge_approx_transfer hdiff_cd v b R η hR hM j hj x hx
  have hmem : eval ρ P₁ ∈ Submodule.span ℝ
      {g | ∃ (v : EuclideanSpace ℝ (Fin d)) (b : ℝ), g = ridgeAtom ρ v b} := by
    rw [← hypothesisSpace_def]; exact eval_mem_hypothesisSpace ρ P₁
  obtain ⟨u, hu, happrox⟩ := exists_mem_hypothesisSpace_approx_span hσ
    (by rintro _ ⟨v, b, rfl⟩; exact cdOfTop (contDiff_ridgeAtom hρ_cd v b))
    hS_approx hmem (half_pos hε)
  obtain ⟨N, P, rfl⟩ := mem_hypothesisSpace_iff_exists_params.mp hu
  refine ⟨N, P, fun j hj x hx ↦ ?_⟩
  simpa [add_halves] using norm_iteratedFDeriv_sub_triangle
    (((contDiff_eval hσ P).sub (cdOfTop (contDiff_eval hρ_cd P₁))).of_le
      (by exact_mod_cast hj)).contDiffAt
    ((cdOfTop (contDiff_eval hρ_cd P₁)).contDiffAt.sub
      ((hψ.of_le (by exact_mod_cast hj)).contDiffAt (hU.mem_nhds (hKU hx))))
    (happrox j hj x hx) (hP₁ j hj x hx)

/-- **Hornik (1991) compact `C^k` universal approximation theorem.** -/
theorem exists_eval_iteratedFDeriv_sub_lt {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (k : ℕ∞) ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N),
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ eval σ P y - ψ y) x‖ < ε :=
  exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn hσ hbdd hnc isOpen_univ hK (subset_univ K)
    hψ.contDiffOn hε

/-- **Ridge-power synthesis for bounded non-constant `C^k` activations.** -/
theorem exists_eval_iteratedFDeriv_sub_inner_pow_lt {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (w : EuclideanSpace ℝ (Fin d)) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N),
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ eval σ P y - ⟪w, y⟫_ℝ ^ m) x‖ < ε :=
  exists_eval_iteratedFDeriv_sub_lt hσ hbdd hnc hK
    (cdOfTop ((contDiff_const.inner ℝ contDiff_id).pow m)) hε

/-- **Multivariate polynomial synthesis for bounded non-constant `C^k` activations.** -/
theorem exists_eval_iteratedFDeriv_sub_mvPoly_lt {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (p : MvPolynomial (Fin d) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ j ≤ k, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y ↦ eval σ P y - MvPolynomial.eval y.ofLp p) x‖ < ε :=
  exists_eval_iteratedFDeriv_sub_lt hσ hbdd hnc hK (cdOfTop (contDiff_mvPoly p)) hε

/-- Submodule formulation: `hypothesisSpace d σ` is dense in `C^k(K)`. -/
theorem exists_mem_hypothesisSpace_iteratedFDeriv_sub_lt {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (k : ℕ∞) ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ hypothesisSpace d σ,
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ g y - ψ y) x‖ < ε := by
  obtain ⟨N, P, hP⟩ := exists_eval_iteratedFDeriv_sub_lt hσ hbdd hnc hK hψ hε
  exact ⟨eval σ P, eval_mem_hypothesisSpace σ P, hP⟩

/-- **Hornik compact `C^k` density specialized to `Real.tanh`.** -/
theorem exists_eval_tanh_iteratedFDeriv_sub_lt {k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (k : ℕ∞) ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N),
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ eval Real.tanh P y - ψ y) x‖ < ε :=
  exists_eval_iteratedFDeriv_sub_lt (cdOfTop contDiff_tanh)
    ⟨1, abs_tanh_le_one⟩ ⟨0, 1, tanh_nonconstant⟩ hK hψ hε

end Multivariate

/-! ### Section 7: Positive and sharpness counterexample witnesses -/

/-- Positive witness: `Real.tanh` shallow networks approximate `x ↦ x.ofLp 0` in `C^1`. -/
theorem witness_tanh_approx_coord_fin2 :
    ∃ (N : ℕ) (P : Params 2 N), ∀ j ≤ 1, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖iteratedFDeriv ℝ j (fun y ↦ eval Real.tanh P y - y.ofLp 0) x‖ < 1 / 10 :=
  exists_eval_tanh_iteratedFDeriv_sub_lt (k := 1) (isCompact_closedBall 0 1)
    (cdOfTop (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff) (by norm_num)

/-- Sharpness witness for non-constancy: constant activation cannot approximate `x ↦ x.ofLp 0`. -/
theorem witness_const_activation_not_dense (c : ℝ) :
    ¬ ∃ (N : ℕ) (P : Params 1 N), ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ‖iteratedFDeriv ℝ 0 (fun y ↦ eval (fun _ ↦ c) P y - y.ofLp 0) x‖ < 1 / 2 := by
  rintro ⟨N, P, hP⟩; let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have h1 := hP 0 (mem_closedBall_self zero_le_one)
  have h2 := hP e₀ (by rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]; simp [e₀])
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 h2
  have hval : eval (fun _ ↦ c) P e₀ = eval (fun _ ↦ c) P 0 := by simp [eval_def, ridgeAtom_def]
  rw [show (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 0 from rfl, sub_zero] at h1
  rw [show e₀.ofLp 0 = 1 from rfl, hval] at h2
  have htri : (1 : ℝ) ≤ |eval (fun _ ↦ c) P 0| + |eval (fun _ ↦ c) P 0 - 1| := by
    calc (1 : ℝ) = |eval (fun _ ↦ c) P 0 - (eval (fun _ ↦ c) P 0 - 1)| := by norm_num
      _ ≤ |eval (fun _ ↦ c) P 0| + |eval (fun _ ↦ c) P 0 - 1| := abs_sub _ _
  linarith

/-- Sharpness witness for boundedness / non-polynomiality: `t ↦ t ^ 2` cannot approximate
`x ↦ (x.ofLp 0) ^ 3` within `6` in `C^3` at `0`. -/
theorem witness_sq_activation_not_dense_C3 :
    ¬ ∃ (N : ℕ) (P : Params 1 N), ∀ j ≤ 3, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ‖iteratedFDeriv ℝ j (fun y ↦ eval (fun t ↦ t ^ 2) P y - (y.ofLp 0) ^ 3) x‖ < 6 := by
  rintro ⟨N, P, hP⟩
  have hlt := hP 3 le_rfl 0 (mem_closedBall_self zero_le_one)
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀
  have hL : ‖L‖ ≤ 1 := (ContinuousLinearMap.opNorm_le_iff zero_le_one).mpr
    fun t ↦ by simp [L, norm_smul, he₀]
  have hnet : ContDiff ℝ ∞ (eval (fun t : ℝ ↦ t ^ 2) P) := contDiff_eval (contDiff_id.pow 2) P
  have hcube : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y.ofLp 0) ^ 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 3
  let g : ℝ → ℝ := fun t ↦ eval (fun s ↦ s ^ 2) P (t • e₀) - ((t • e₀).ofLp 0) ^ 3
  have hnorm_g : |iteratedDeriv 3 g 0| ≤
      ‖iteratedFDeriv ℝ 3 (fun y ↦ eval (fun s ↦ s ^ 2) P y - (y.ofLp 0) ^ 3) 0‖ := by
    have hcomp : g = (fun y ↦ eval (fun s ↦ s ^ 2) P y - (y.ofLp 0) ^ 3) ∘ L :=
      funext fun t ↦ by simp [g, L]
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hcomp]
    have h1 := L.norm_iteratedFDeriv_comp_right_le (i := 3) (hnet.sub hcube) 0 (by simp)
    rw [map_zero L] at h1
    have hp : ‖L‖ ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg L) hL 3
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  have hg_zero : iteratedDeriv 3 (fun t : ℝ ↦ eval (fun s ↦ s ^ 2) P (t • e₀)) 0 = 0 := by
    have hsum : (fun t : ℝ ↦ eval (fun s ↦ s ^ 2) P (t • e₀)) = fun t : ℝ ↦
        ∑ i : Fin N, P.weights i * (⟪P.dirs i, e₀⟫_ℝ * t + P.biases i) ^ 2 := funext fun t ↦ by
      simp only [eval_def, ridgeAtom_def, inner_smul_right]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcd_term (i : Fin N) : ContDiffAt ℝ 3
        (fun t : ℝ ↦ P.weights i * (⟪P.dirs i, e₀⟫_ℝ * t + P.biases i) ^ 2) 0 :=
      (cdOfTop (contDiff_const.mul
        (((contDiff_const.mul contDiff_id).add contDiff_const).pow 2))).contDiffAt
    rw [hsum, iteratedDeriv_fun_sum fun i _ ↦ hcd_term i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsq : ContDiff ℝ (3 : ℕ) (fun z : ℝ ↦ (z + P.biases i) ^ 2) :=
      cdOfTop ((contDiff_id.add contDiff_const).pow 2)
    rw [iteratedDeriv_const_mul_field,
      congrFun (iteratedDeriv_comp_const_mul hsq ⟪P.dirs i, e₀⟫_ℝ) 0,
      iteratedDeriv_comp_add_const (f := fun z : ℝ ↦ z ^ 2)]
    dsimp only; rw [iteratedDeriv_pow]; norm_num
  have hg_cube : iteratedDeriv 3 (fun t : ℝ ↦ ((t • e₀).ofLp 0) ^ 3) 0 = 6 := by
    have heq : (fun t : ℝ ↦ ((t • e₀).ofLp 0) ^ 3) = fun t ↦ t ^ 3 :=
      funext fun t ↦ by simp [e₀]
    rw [heq, iteratedDeriv_pow]; norm_num
  have hg_val : iteratedDeriv 3 g 0 = -6 := by
    have hnet_cd : ContDiffAt ℝ 3 (fun t : ℝ ↦ eval (fun s ↦ s ^ 2) P (t • e₀)) 0 :=
      (cdOfTop (hnet.comp L.contDiff)).contDiffAt
    have hcube_cd : ContDiffAt ℝ 3 (fun t : ℝ ↦ ((t • e₀).ofLp 0) ^ 3) 0 :=
      (cdOfTop (hcube.comp L.contDiff)).contDiffAt
    rw [show g = fun t ↦ eval (fun s ↦ s ^ 2) P (t • e₀) - ((t • e₀).ofLp 0) ^ 3 from rfl,
      iteratedDeriv_fun_sub hnet_cd hcube_cd, hg_zero, hg_cube]; norm_num
  rw [hg_val] at hnorm_g; norm_num at hnorm_g; linarith

end ShallowNetwork
