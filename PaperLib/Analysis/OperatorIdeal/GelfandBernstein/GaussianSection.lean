/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import PaperLib.Analysis.BanachLocalTheory.Dvoretzky
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Gaussian Random Sections for High-Codimension $\ell_p^N / \ell_q^N$ Widths

This module constructs deterministic injective linear sections
$S: (\mathrm{Fin}\,k \to \mathbb{R}) \to (\mathrm{Fin}\,N \to \mathbb{R})$ in the
high-codimension regime $1 \le k \le N / K_0$ (for $1 < p \le 2 \le q < \infty$) whose images
simultaneously satisfy a sharp lower bound in $\ell_p^N$ and upper bound in $\ell_q^N$. The
construction uses Gaussian Lipschitz concentration (`Dvoretzky.lean`) and volumetric sphere
nets (`TauCeti.Analysis.Normed.Module.CoveringNumber`), under standard Lean axioms.

## Main results

* `PaperLib.NormedSpace.exists_gaussian_section_lp_lq`: for $1 < p \le 2 \le q < \infty$,
  existence of $K_0 \ge 1$ and $C > 0$ such that whenever $1 \le k$ and $K_0 k \le N$, there
  exists an injective linear map $S$ obeying
  $\|S a\|_q \le C \max(N^{1/q - 1/p}, \sqrt{k} N^{-1/p}) \|S a\|_p$.

*:
  * `exists_gaussian_section_lp_lq`.

## References

* E. D. Gluskin, *Norms of random matrices and widths of finite-dimensional sets* (1983),
  Mat. Sb. (N.S.) 120(162), no. 2, 180–189 / Math. USSR-Sb. 48 (1984), no. 1, 173–182,
  Theorem 1, doi:10.1070/SM1984v048n01ABEH002667.
* J. Vybíral, *Widths of embeddings in function spaces* (2008), J. Complexity 24(4), 545–570,
  Lemma 4.7, doi:10.1016/j.jco.2008.01.002.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace PaperLib.NormedSpace

private lemma lpFin_real_norm_eq_sum_rpow {N : ℕ} {p : ℝ≥0∞}
    (hp0 : 0 < p.toReal) (x : Fin N → ℝ) :
    ‖(⟨x, Memℓp.all x⟩ : lp (fun _ : Fin N ↦ ℝ) p)‖ =
      (∑ i : Fin N, |x i| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [lp.norm_eq_tsum_rpow hp0, tsum_fintype]
  simp only [lp.coe_mk, Real.norm_eq_abs]

private lemma finset_sum_rpow_le_card_mul_rpow_aux {ι : Type*} (s : Finset ι)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    (∑ i ∈ s, a i ^ r) ^ (1 / r) ≤
      (s.card : ℝ) ^ (1 / r - 1 / t) * (∑ i ∈ s, a i ^ t) ^ (1 / t) := by
  have ht : 0 < t := hr.trans_le hrt
  rcases eq_or_lt_of_le hrt with rfl | hlt
  · simp [sub_self, Real.rpow_zero]
  · set u := t / r
    have hu : 1 < u := (one_lt_div hr).mpr hlt
    set v := u / (u - 1)
    have hconj : u.HolderConjugate v := Real.holderConjugate_iff.mpr ⟨hu, by
      dsimp [v]; field_simp [(sub_pos.mpr hu).ne']; ring⟩
    have hholder := Real.inner_le_Lp_mul_Lq s (fun i ↦ a i ^ r) (fun _ ↦ (1 : ℝ)) hconj
    have hsum_le : ∑ i ∈ s, a i ^ r ≤
        (∑ i ∈ s, a i ^ t) ^ (1 / u) * (s.card : ℝ) ^ (1 / v) := by
      calc ∑ i ∈ s, a i ^ r
          = ∑ i ∈ s, a i ^ r * 1 := by simp
        _ ≤ (∑ i ∈ s, |a i ^ r| ^ u) ^ (1 / u) *
              (∑ _ ∈ s, |(1 : ℝ)| ^ v) ^ (1 / v) := hholder
        _ = (∑ i ∈ s, a i ^ t) ^ (1 / u) * (s.card : ℝ) ^ (1 / v) := by
            congr 1
            · congr 1
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [abs_of_nonneg (Real.rpow_nonneg (ha i hi) _), ← Real.rpow_mul (ha i hi)]
              congr 1; dsimp [u]; field_simp [hr.ne']
            · simp
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _) hsum_le
      (one_div_nonneg.mpr hr.le)
    rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦
        Real.rpow_nonneg (ha i hi) _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) _),
      ← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
    have he1 : (1 / u) * (1 / r) = 1 / t := by dsimp [u]; field_simp [hr.ne', ht.ne']
    have he2 : (1 / v) * (1 / r) = 1 / r - 1 / t := by
      dsimp [v, u]; field_simp [hr.ne', ht.ne', (sub_pos.mpr hlt).ne']
    rw [he1, he2, mul_comm] at hpow
    exact hpow

private lemma lpFin_real_norm_le_of_le {N : ℕ} {p q : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hpq : p ≤ q) (hq_top : q ≠ ⊤) (x : Fin N → ℝ) :
    ‖(⟨x, Memℓp.all x⟩ : lp (fun _ : Fin N ↦ ℝ) q)‖ ≤
      ‖(⟨x, Memℓp.all x⟩ : lp (fun _ : Fin N ↦ ℝ) p)‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp1.trans hpq)).ne'
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top hq_top hpq
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpq_r : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
  rw [lpFin_real_norm_eq_sum_rpow hq_pos, lpFin_real_norm_eq_sum_rpow hp_pos]
  set S := (∑ i : Fin N, |x i| ^ p.toReal) ^ (1 / p.toReal)
  by_cases hS : S = 0
  · have hsum0 : ∑ i : Fin N, |x i| ^ p.toReal = 0 := by
      by_contra hne
      have hpos : 0 < ∑ i : Fin N, |x i| ^ p.toReal :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos _).ne' hS
    have hx0 : ∀ i : Fin N, x i = 0 := fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) ↦
        Real.rpow_nonneg (abs_nonneg (x j)) _).mp hsum0 i (Finset.mem_univ i)
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp_pos.ne').mp hi)
    simp only [hx0, abs_zero, Real.zero_rpow hq_pos.ne', Finset.sum_const_zero,
      Real.zero_rpow (one_div_ne_zero hq_pos.ne'), hS, le_refl]
  · have hS_pos : 0 < S :=
      lt_of_le_of_ne (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) _) (Ne.symm hS)
    have hSp : S ^ p.toReal = ∑ i : Fin N, |x i| ^ p.toReal := by
      dsimp [S]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hterm : ∀ i : Fin N, (|x i| / S) ^ q.toReal ≤ (|x i| / S) ^ p.toReal := fun i ↦ by
      have hle1 : |x i| / S ≤ 1 := by
        rw [div_le_one hS_pos]
        have hle : |x i| ^ p.toReal ≤ S ^ p.toReal := by
          rw [hSp]
          exact Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (Finset.mem_univ i)
        exact (Real.rpow_le_rpow_iff (abs_nonneg _) hS_pos.le hp_pos).mp hle
      exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hS_pos.le) hle1
        hp_pos.le hpq_r
    have hdiv : (∑ i : Fin N, |x i| ^ q.toReal) / S ^ q.toReal ≤ 1 := by
      calc (∑ i : Fin N, |x i| ^ q.toReal) / S ^ q.toReal
          = ∑ i : Fin N, (|x i| / S) ^ q.toReal := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ (Real.div_rpow (abs_nonneg _) hS_pos.le _).symm
        _ ≤ ∑ i : Fin N, (|x i| / S) ^ p.toReal := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin N, |x i| ^ p.toReal) / S ^ p.toReal := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ Real.div_rpow (abs_nonneg _) hS_pos.le _
        _ = 1 := by rw [← hSp, div_self (Real.rpow_pos_of_pos hS_pos _).ne']
    have hsum_le : ∑ i : Fin N, |x i| ^ q.toReal ≤ S ^ q.toReal :=
      (div_le_one (Real.rpow_pos_of_pos hS_pos _)).mp hdiv
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_le
      (one_div_nonneg.mpr hq_pos.le)
    rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hpow
    exact hpow

/-- Pushforward of `stdGaussian` along a coisometry between finite-dimensional real inner product
spaces is again `stdGaussian`. -/
private lemma map_coisometry_stdGaussian {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Φ : W →L[ℝ] E) (hΦ : ∀ x : E, ‖Φ.adjoint x‖ = ‖x‖) :
    (stdGaussian W).map Φ = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_map, charFun_eq_charFunDual_toDualMap]
  have hcomp : (InnerProductSpace.toDualMap ℝ E z).comp Φ = innerSL ℝ (Φ.adjoint z) := by
    ext w
    simp [InnerProductSpace.toDualMap_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hcomp, charFunDual_stdGaussian, charFunDual_stdGaussian]
  simp [hΦ z]

/-- Standard `1/2`-net operator-norm doubling lemma for any seminormed target space `F`. -/
private lemma opNorm_le_double_of_half_net {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (N : Finset E)
    (hcov : ∀ u : E, ‖u‖ = 1 → ∃ v ∈ N, ‖u - v‖ ≤ 1 / 2)
    {B : ℝ} (hB : 0 ≤ B) (hnet : ∀ v ∈ N, ‖T v‖ ≤ B) :
    ‖T‖ ≤ 2 * B := by
  have hle : ‖T‖ ≤ B + (1 / 2 : ℝ) * ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (by positivity) fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : E := ‖x‖⁻¹ • x
      have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      obtain ⟨v, hv, huv⟩ := hcov u hu1
      have hTu : ‖T u‖ ≤ B + (1 / 2 : ℝ) * ‖T‖ := by
        have hdecomp : T u = T v + T (u - v) := by rw [map_sub]; abel
        calc ‖T u‖ = ‖T v + T (u - v)‖ := by rw [hdecomp]
          _ ≤ ‖T v‖ + ‖T (u - v)‖ := norm_add_le _ _
          _ ≤ B + ‖T‖ * ‖u - v‖ := add_le_add (hnet v hv) (T.le_opNorm _)
          _ ≤ B + ‖T‖ * (1 / 2 : ℝ) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left huv (norm_nonneg T))
          _ = B + (1 / 2 : ℝ) * ‖T‖ := by ring
      have hscale : ‖T x‖ = ‖x‖ * ‖T u‖ := by
        have hx' : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']
        conv_lhs => rw [hx']
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos]
      rw [hscale, mul_comm]
      exact mul_le_mul_of_nonneg_right hTu hx_pos.le
  linarith

/-- Positive first absolute Gaussian moment `∫ t, |t| ∂(gaussianReal 0 1) > 0`. -/
private lemma integral_abs_gaussianReal_pos :
    0 < ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
  have hnn : 0 ≤ ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := integral_nonneg fun _ ↦ abs_nonneg _
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hint_abs : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
  have hae : ∀ᵐ t ∂(gaussianReal 0 1), |t| = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_abs).mp h0.symm
  have hsq0 : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 0 := by
    have hae2 : (fun t : ℝ ↦ t ^ 2) =ᵐ[gaussianReal 0 1] fun _ ↦ (0 : ℝ) :=
      hae.mono fun t ht ↦ by simp [abs_eq_zero.mp ht]
    rw [integral_congr_ae hae2, integral_zero]
  have hvar : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hv
    simp only [id_eq, NNReal.coe_one] at hv
    rw [integral_id_gaussianReal] at hv
    simpa using hv
  linarith

/-- Gaussian expectation lower bound for the `ℓ_p^N` norm (`1 < p ≤ 2`):
`(∫ t, |t| ∂γ₁) * N^(1/p) ≤ ∫ x, ‖J_p x‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin N)))`. -/
private lemma integral_stdGaussian_lp_ge {p : ℝ} (hp1 : 1 < p) (N : ℕ) (hN : 1 ≤ N) :
    (∫ t : ℝ, |t| ∂(gaussianReal 0 1)) * (N : ℝ) ^ (1 / p) ≤
      ∫ x : EuclideanSpace ℝ (Fin N),
        ‖(⟨x.ofLp, Memℓp.all x.ofLp⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖
        ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hptoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpenn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hpenn⟩
  let E := EuclideanSpace ℝ (Fin N)
  let Fp := lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p)
  let Jp : E →L[ℝ] Fp :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ ⟨x.ofLp, Memℓp.all x.ofLp⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hlip : LipschitzWith ‖Jp‖₊ (fun x : E ↦ ‖Jp x‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact (abs_norm_sub_norm_le (Jp x) (Jp y)).trans
        ((map_sub Jp x y).symm ▸ Jp.le_opNorm (x - y))
  have hint_Jp : Integrable (fun x : E ↦ ‖Jp x‖) (stdGaussian E) :=
    hlip.integrable_stdGaussian
  let μpi : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)
  have hmap : μpi.map (WithLp.toLp 2) = stdGaussian E := map_pi_eq_stdGaussian
  have hmeas_toLp : AEMeasurable (WithLp.toLp 2 : (Fin N → ℝ) → E) μpi :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).measurable.aemeasurable
  have hint1 : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
  have hint_coord : ∀ i : Fin N, Integrable (fun y : Fin N → ℝ ↦ |y i|) μpi := fun i ↦ by
    simpa [Function.comp_def] using
      (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
        hint1
  have hint_l1_pi : Integrable (fun y : Fin N → ℝ ↦ ∑ i : Fin N, |y i|) μpi :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i
  have hcont_l1 : Continuous (fun x : E ↦ ∑ i : Fin N, |x i|) :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin N ↦ ℝ))).abs
  have hI_l1 : ∫ x : E, (∑ i : Fin N, |x i|) ∂(stdGaussian E) =
      (N : ℝ) * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    rw [← hmap, integral_map hmeas_toLp hcont_l1.aestronglyMeasurable]
    have heq : (fun y : Fin N → ℝ ↦ ∑ i : Fin N, |(WithLp.toLp 2 y) i|) =
        fun y : Fin N → ℝ ↦ ∑ i : Fin N, |y i| := rfl
    rw [heq, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
    have hterm : ∀ i : Fin N, ∫ y : Fin N → ℝ, |y i| ∂μpi =
        ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i
      have hmeas : Measurable (Function.eval i : (Fin N → ℝ) → ℝ) := measurable_pi_apply i
      rw [← hmp.map_eq, integral_map hmeas.aemeasurable continuous_abs.aestronglyMeasurable]
    simp_rw [hterm]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hint_l1 : Integrable (fun x : E ↦ ∑ i : Fin N, |x i|) (stdGaussian E) := by
    rw [← hmap]
    exact (integrable_map_measure hcont_l1.aestronglyMeasurable hmeas_toLp).mpr hint_l1_pi
  have hpoint : ∀ x : E, ∑ i : Fin N, |x i| ≤ (N : ℝ) ^ (1 - 1 / p) * ‖Jp x‖ := fun x ↦ by
    have hh := finset_sum_rpow_le_card_mul_rpow_aux (Finset.univ : Finset (Fin N))
      (fun i _ ↦ abs_nonneg (x i)) zero_lt_one hp1.le
    simp only [Real.rpow_one, div_one, Finset.card_univ, Fintype.card_fin] at hh
    have hJp_eq : ‖Jp x‖ = (∑ i : Fin N, |x i| ^ p) ^ (1 / p) := by
      change ‖(⟨x.ofLp, Memℓp.all x.ofLp⟩ : Fp)‖ = _
      rw [lpFin_real_norm_eq_sum_rpow (by rw [hptoReal]; exact hp0), hptoReal]
    rw [hJp_eq]
    exact hh
  have hint_le : (N : ℝ) * (∫ t : ℝ, |t| ∂(gaussianReal 0 1)) ≤
      (N : ℝ) ^ (1 - 1 / p) * ∫ x : E, ‖Jp x‖ ∂(stdGaussian E) := by
    rw [← hI_l1, ← integral_const_mul]
    exact integral_mono hint_l1 (hint_Jp.const_mul _) hpoint
  have hNpow_pos : 0 < (N : ℝ) ^ (1 - 1 / p) := Real.rpow_pos_of_pos hN_pos _
  have hsplit : (N : ℝ) = (N : ℝ) ^ (1 - 1 / p) * (N : ℝ) ^ (1 / p) := by
    rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_one]
  have hrew : (N : ℝ) * (∫ t : ℝ, |t| ∂(gaussianReal 0 1)) =
      (N : ℝ) ^ (1 - 1 / p) * ((∫ t : ℝ, |t| ∂(gaussianReal 0 1)) * (N : ℝ) ^ (1 / p)) := by
    conv_lhs => rw [hsplit]
    ring
  rw [hrew] at hint_le
  exact le_of_mul_le_mul_left hint_le hNpow_pos

/-- Gaussian expectation upper bound for the `ℓ_q^N` norm (`2 ≤ q < ∞`):
`∫ x, ‖J_q x‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) ≤ (∫ |t|^q ∂γ₁)^(1/q) * N^(1/q)`. -/
private lemma integral_stdGaussian_lq_le {q : ℝ≥0∞} (hq2 : 2 ≤ q) (hq_top : q ≠ ⊤) (N : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin N),
        ‖(⟨x.ofLp, Memℓp.all x.ofLp⟩ : lp (fun _ : Fin N ↦ ℝ) q)‖
        ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) ≤
      (∫ t : ℝ, |t| ^ q.toReal ∂(gaussianReal 0 1)) ^ (1 / q.toReal) *
        (N : ℝ) ^ (1 / q.toReal) := by
  have hqR_ge2 : 2 ≤ q.toReal := by
    have := ENNReal.toReal_mono hq_top hq2; simpa using this
  have hqR_pos : 0 < q.toReal := by linarith
  have hqR_ge1 : 1 ≤ q.toReal := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ q := le_trans (by norm_num) hq2
  have : Fact (1 ≤ q) := ⟨hq1⟩
  let E := EuclideanSpace ℝ (Fin N)
  let Fq := lp (fun _ : Fin N ↦ ℝ) q
  let Jq : E →L[ℝ] Fq :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ ⟨x.ofLp, Memℓp.all x.ofLp⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hlip : LipschitzWith ‖Jq‖₊ (fun x : E ↦ ‖Jq x‖) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact (abs_norm_sub_norm_le (Jq x) (Jq y)).trans
        ((map_sub Jq x y).symm ▸ Jq.le_opNorm (x - y))
  have hint_Jq : Integrable (fun x : E ↦ ‖Jq x‖) (stdGaussian E) :=
    hlip.integrable_stdGaussian
  let μpi : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)
  have hmap : μpi.map (WithLp.toLp 2) = stdGaussian E := map_pi_eq_stdGaussian
  have hmeas_toLp : AEMeasurable (WithLp.toLp 2 : (Fin N → ℝ) → E) μpi :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).measurable.aemeasurable
  have hint_1d : Integrable (fun t : ℝ ↦ |t| ^ q.toReal) (gaussianReal 0 1) := by
    let qnn : ℝ≥0 := ⟨q.toReal, hqR_pos.le⟩
    have hmem := memLp_id_gaussianReal (μ := 0) (v := 1) qnn
    have hqnn_ne : (qnn : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hint_pow := hmem.integrable_norm_rpow (by
      intro h0
      have : (qnn : ℝ) = 0 := by exact_mod_cast h0
      exact hqR_pos.ne' this) hqnn_ne
    have htoReal : (qnn : ℝ≥0∞).toReal = q.toReal := ENNReal.coe_toReal qnn
    have hfun : (fun x : ℝ ↦ ‖id x‖ ^ (qnn : ℝ≥0∞).toReal) = fun t : ℝ ↦ |t| ^ q.toReal := by
      ext t; simp [Real.norm_eq_abs, htoReal]
    rwa [hfun] at hint_pow
  have hint_coord_pow : ∀ i : Fin N, Integrable (fun y : Fin N → ℝ ↦ |y i| ^ q.toReal) μpi :=
    fun i ↦ by
      simpa [Function.comp_def] using
        (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
          hint_1d
  have hint_sum_pi : Integrable (fun y : Fin N → ℝ ↦ ∑ i : Fin N, |y i| ^ q.toReal) μpi :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_coord_pow i
  have hcont_pow : Continuous (fun x : E ↦ ∑ i : Fin N, |x i| ^ q.toReal) :=
    continuous_finsetSum _ fun i _ ↦
      (((continuous_apply i).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin N ↦ ℝ))).abs).rpow_const fun _ ↦ Or.inr hqR_pos.le
  have hpow_eq : ∀ x : E, ‖Jq x‖ ^ q.toReal = ∑ i : Fin N, |x i| ^ q.toReal := fun x ↦ by
    change ‖(⟨x.ofLp, Memℓp.all x.ofLp⟩ : Fq)‖ ^ q.toReal = _
    rw [lpFin_real_norm_eq_sum_rpow hqR_pos,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hqR_pos.ne', Real.rpow_one]
  have hint_Jq_pow : Integrable (fun x : E ↦ ‖Jq x‖ ^ q.toReal) (stdGaussian E) := by
    simp_rw [hpow_eq]
    rw [← hmap]
    exact (integrable_map_measure hcont_pow.aestronglyMeasurable hmeas_toLp).mpr hint_sum_pi
  have hI_pow : ∫ x : E, ‖Jq x‖ ^ q.toReal ∂(stdGaussian E) =
      (N : ℝ) * ∫ t : ℝ, |t| ^ q.toReal ∂(gaussianReal 0 1) := by
    simp_rw [hpow_eq]
    rw [← hmap, integral_map hmeas_toLp hcont_pow.aestronglyMeasurable]
    have heq : (fun y : Fin N → ℝ ↦ ∑ i : Fin N, |(WithLp.toLp 2 y) i| ^ q.toReal) =
        fun y : Fin N → ℝ ↦ ∑ i : Fin N, |y i| ^ q.toReal := rfl
    rw [heq, integral_finsetSum Finset.univ fun i _ ↦ hint_coord_pow i]
    have hcont_1d : Continuous (fun t : ℝ ↦ |t| ^ q.toReal) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hqR_pos.le
    have hterm : ∀ i : Fin N, ∫ y : Fin N → ℝ, |y i| ^ q.toReal ∂μpi =
        ∫ t : ℝ, |t| ^ q.toReal ∂(gaussianReal 0 1) := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i
      have hmeas : Measurable (Function.eval i : (Fin N → ℝ) → ℝ) := measurable_pi_apply i
      rw [← hmp.map_eq, integral_map hmeas.aemeasurable hcont_1d.aestronglyMeasurable]
    simp_rw [hterm]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hjensen : (∫ x : E, ‖Jq x‖ ∂(stdGaussian E)) ^ q.toReal ≤
      ∫ x : E, ‖Jq x‖ ^ q.toReal ∂(stdGaussian E) := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ q.toReal) :=
      convexOn_rpow hqR_ge1
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q.toReal) (Set.Ici (0 : ℝ)) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hqR_pos.le).continuousOn
    exact hconv.map_integral_le hcont isClosed_Ici
      (Filter.Eventually.of_forall fun x ↦ norm_nonneg (Jq x)) hint_Jq hint_Jq_pow
  rw [hI_pow] at hjensen
  have hM_nn : 0 ≤ ∫ x : E, ‖Jq x‖ ∂(stdGaussian E) := integral_nonneg fun _ ↦ norm_nonneg _
  have h1d_nn : 0 ≤ ∫ t : ℝ, |t| ^ q.toReal ∂(gaussianReal 0 1) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hM_nn _) hjensen
    (one_div_nonneg.mpr hqR_pos.le)
  rw [← Real.rpow_mul hM_nn, mul_one_div_cancel hqR_pos.ne', Real.rpow_one,
    Real.mul_rpow (Nat.cast_nonneg N) h1d_nn, mul_comm] at hpow_le
  exact hpow_le

/-- Algebraic combination of the lower `ℓ_p` and upper `ℓ_q` bounds on a Gaussian section. -/
private lemma gaussian_section_ratio_bound {p qR c_abs Mq u_norm jp jq : ℝ} {N k : ℕ}
    (hN_pos : 0 < (N : ℝ)) (hc_pos : 0 < c_abs) (hMq_nn : 0 ≤ Mq) (hjp_nn : 0 ≤ jp)
    (hup : jq ≤ 2 * (Mq * (N : ℝ) ^ (1 / qR) + 10 * Real.sqrt k) * u_norm)
    (hlow : (7 / 10 : ℝ) * c_abs * (N : ℝ) ^ (1 / p) * u_norm ≤ jp) :
    jq ≤ ((20 / (7 * c_abs)) * (Mq + 10)) *
      max ((N : ℝ) ^ (1 / qR - 1 / p)) (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) * jp := by
  have hNp_pos : 0 < (N : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hN_pos _
  have hu_le : u_norm ≤ ((7 / 10 : ℝ) * c_abs)⁻¹ * (N : ℝ) ^ (-(1 / p)) * jp := by
    rw [Real.rpow_neg hN_pos.le]
    have hpos : 0 < (7 / 10 : ℝ) * c_abs * (N : ℝ) ^ (1 / p) := by positivity
    have h1 := (le_div_iff₀' hpos).mpr hlow
    have h2 : jp / ((7 / 10 : ℝ) * c_abs * (N : ℝ) ^ (1 / p)) =
        ((7 / 10 : ℝ) * c_abs)⁻¹ * ((N : ℝ) ^ (1 / p))⁻¹ * jp := by
      field_simp [hc_pos.ne', hNp_pos.ne']
    exact h1.trans_eq h2
  have hM_le : (Mq * (N : ℝ) ^ (1 / qR) + 10 * Real.sqrt k) * (N : ℝ) ^ (-(1 / p)) ≤
      (Mq + 10) * max ((N : ℝ) ^ (1 / qR - 1 / p)) (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) := by
    have hmul1 : (N : ℝ) ^ (1 / qR) * (N : ℝ) ^ (-(1 / p)) = (N : ℝ) ^ (1 / qR - 1 / p) := by
      rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
    have h1 : Mq * ((N : ℝ) ^ (1 / qR) * (N : ℝ) ^ (-(1 / p))) ≤
        Mq * max ((N : ℝ) ^ (1 / qR - 1 / p)) (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) := by
      rw [hmul1]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hMq_nn
    have h2 : 10 * (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) ≤
        10 * max ((N : ℝ) ^ (1 / qR - 1 / p)) (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    calc (Mq * (N : ℝ) ^ (1 / qR) + 10 * Real.sqrt k) * (N : ℝ) ^ (-(1 / p))
        = Mq * ((N : ℝ) ^ (1 / qR) * (N : ℝ) ^ (-(1 / p))) +
            10 * (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) := by ring
      _ ≤ Mq * max ((N : ℝ) ^ (1 / qR - 1 / p)) (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) +
            10 * max ((N : ℝ) ^ (1 / qR - 1 / p)) (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) :=
          add_le_add h1 h2
      _ = (Mq + 10) * max ((N : ℝ) ^ (1 / qR - 1 / p)) (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) := by
          ring
  have h20 : (2 : ℝ) * ((7 / 10 : ℝ) * c_abs)⁻¹ = 20 / (7 * c_abs) := by
    field_simp [hc_pos.ne']
    ring
  calc jq
      ≤ 2 * (Mq * (N : ℝ) ^ (1 / qR) + 10 * Real.sqrt k) * u_norm := hup
    _ ≤ 2 * (Mq * (N : ℝ) ^ (1 / qR) + 10 * Real.sqrt k) *
          (((7 / 10 : ℝ) * c_abs)⁻¹ * (N : ℝ) ^ (-(1 / p)) * jp) :=
        mul_le_mul_of_nonneg_left hu_le (by positivity)
    _ = (20 / (7 * c_abs)) *
          ((Mq * (N : ℝ) ^ (1 / qR) + 10 * Real.sqrt k) * (N : ℝ) ^ (-(1 / p))) * jp := by
        rw [← h20]; ring
    _ ≤ (20 / (7 * c_abs)) *
          ((Mq + 10) * max ((N : ℝ) ^ (1 / qR - 1 / p)) (Real.sqrt k * (N : ℝ) ^ (-(1 / p)))) *
          jp :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by positivity)) hjp_nn
    _ = ((20 / (7 * c_abs)) * (Mq + 10)) *
          max ((N : ℝ) ^ (1 / qR - 1 / p)) (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) * jp := by
        ring

/-- **High-codimension Gaussian random section for `1 < p ≤ 2 ≤ q < ∞`**: when `K₀ * k ≤ N`
(with `K₀` depending only on the universal constant `∫ |t| ∂γ₁`), there exists an injective linear
section `S : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ)` satisfying
`‖S a‖_q ≤ C * max (N^(1/q - 1/p)) (√k * N^(-1/p)) * ‖S a‖_p` for all `a`. -/
theorem exists_gaussian_section_lp_lq {p : ℝ} {q : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hq2 : 2 ≤ q) (hq_top : q ≠ ⊤) :
    ∃ (K₀ : ℕ) (C : ℝ), 1 ≤ K₀ ∧ 0 < C ∧
      ∀ (N k : ℕ), 1 ≤ k → K₀ * k ≤ N →
        ∃ S : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ),
          Function.Injective S ∧
          ∀ a : Fin k → ℝ,
            ‖(⟨S a, Memℓp.all (S a)⟩ : lp (fun _ : Fin N ↦ ℝ) q)‖ ≤
              C * max ((N : ℝ) ^ (1 / q.toReal - 1 / p))
                (Real.sqrt k * (N : ℝ) ^ (-(1 / p))) *
                ‖(⟨S a, Memℓp.all (S a)⟩ : lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p))‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hqR_ge2 : 2 ≤ q.toReal := by
    have := ENNReal.toReal_mono hq_top hq2; simpa using this
  have hqR_pos : 0 < q.toReal := by linarith
  have hptoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpenn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hqenn : (1 : ℝ≥0∞) ≤ q := le_trans (by norm_num) hq2
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hpenn⟩
  have : Fact (1 ≤ q) := ⟨hqenn⟩
  set c_abs : ℝ := ∫ t : ℝ, |t| ∂(gaussianReal 0 1)
  have hc_pos : 0 < c_abs := integral_abs_gaussianReal_pos
  set Mq : ℝ := (∫ t : ℝ, |t| ^ q.toReal ∂(gaussianReal 0 1)) ^ (1 / q.toReal)
  have hMq_nn : 0 ≤ Mq :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  set α : ℝ := c_abs ^ 2 / (50 * Real.pi ^ 2)
  have hα_pos : 0 < α := by positivity
  set K₀ : ℕ := max 1 (Nat.ceil ((Real.log 25 + Real.log 4 + 1) / α))
  have hK₀_ge1 : 1 ≤ K₀ := le_max_left _ _
  have hK₀_bound : Real.log 25 + Real.log 4 + 1 ≤ (K₀ : ℝ) * α := by
    have hceil : (Real.log 25 + Real.log 4 + 1) / α ≤
        (Nat.ceil ((Real.log 25 + Real.log 4 + 1) / α) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil ((Real.log 25 + Real.log 4 + 1) / α) : ℝ) ≤ (K₀ : ℝ) := by
      exact_mod_cast le_max_right 1 _
    exact (div_le_iff₀ hα_pos).mp (hceil.trans hle)
  set C : ℝ := (20 / (7 * c_abs)) * (Mq + 10)
  have hC_pos : 0 < C := by positivity
  refine ⟨K₀, C, hK₀_ge1, hC_pos, fun N k hk1 hK₀k ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hN1 : 1 ≤ N := by
    have : 1 * 1 ≤ K₀ * k := Nat.mul_le_mul hK₀_ge1 hk1
    omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let E := EuclideanSpace ℝ (Fin N)
  let Fp := lp (fun _ : Fin N ↦ ℝ) (ENNReal.ofReal p)
  let Fq := lp (fun _ : Fin N ↦ ℝ) q
  let Jp : E →L[ℝ] Fp :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ ⟨x.ofLp, Memℓp.all x.ofLp⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  let Jq : E →L[ℝ] Fq :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ ⟨x.ofLp, Memℓp.all x.ofLp⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  -- Operator norm bounds `‖Jp‖ ≤ N^(1/p - 1/2)` and `‖Jq‖ ≤ 1`
  set Lp : ℝ := (N : ℝ) ^ (1 / p - 1 / 2)
  have hLp_pos : 0 < Lp := Real.rpow_pos_of_pos hN_pos _
  have hJp_norm : ‖Jp‖ ≤ Lp := by
    refine ContinuousLinearMap.opNorm_le_bound Jp hLp_pos.le fun x ↦ ?_
    change ‖(⟨x.ofLp, Memℓp.all x.ofLp⟩ : Fp)‖ ≤ _
    rw [lpFin_real_norm_eq_sum_rpow (by rw [hptoReal]; exact hp0), hptoReal]
    have hh := finset_sum_rpow_le_card_mul_rpow_aux (Finset.univ : Finset (Fin N))
      (fun i _ ↦ abs_nonneg (x i)) hp0 hp2
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    have h2 : (∑ i : Fin N, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖x‖ := by
      rw [← Real.sqrt_eq_rpow, EuclideanSpace.norm_eq]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.rpow_two, Real.norm_eq_abs]
    rw [h2] at hh
    exact hh
  have hJq_norm : ‖Jq‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound Jq zero_le_one fun x ↦ ?_
    rw [one_mul]
    have h2_eq : ‖(⟨x.ofLp, Memℓp.all x.ofLp⟩ : lp (fun _ : Fin N ↦ ℝ) 2)‖ = ‖x‖ := by
      rw [lpFin_real_norm_eq_sum_rpow (by norm_num), ENNReal.toReal_ofNat,
        EuclideanSpace.norm_eq, ← Real.sqrt_eq_rpow]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.rpow_two, Real.norm_eq_abs]
    rw [← h2_eq]
    exact lpFin_real_norm_le_of_le (by norm_num) hq2 hq_top x.ofLp
  -- Gaussian expectations `M_p ≥ c_abs * N^(1/p)` and `M_q ≤ Mq * N^(1/q)`
  set Mp : ℝ := ∫ x : E, ‖Jp x‖ ∂(stdGaussian E)
  set M_q : ℝ := ∫ x : E, ‖Jq x‖ ∂(stdGaussian E)
  have hMp_ge : c_abs * (N : ℝ) ^ (1 / p) ≤ Mp := integral_stdGaussian_lp_ge hp1 N hN1
  have hMp_pos : 0 < Mp := lt_of_lt_of_le (by positivity) hMp_ge
  have hMq_le : M_q ≤ Mq * (N : ℝ) ^ (1 / q.toReal) := integral_stdGaussian_lq_le hq2 hq_top N
  -- Sphere nets: `N₁` at scale `1/12`, `N₂` at scale `1/2`
  let η₁ : ℝ≥0 := ⟨1 / 12, by norm_num⟩
  let η₂ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hη₁ : η₁ ≠ 0 := by
    intro h
    have : (1 / 12 : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
    norm_num at this
  have hη₂ : η₂ ≠ 0 := by
    intro h
    have : (1 / 2 : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
    norm_num at this
  obtain ⟨N₁, hN₁_sub, hN₁_cov, hN₁_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin k)) hη₁
  obtain ⟨N₂, hN₂_sub, hN₂_cov, hN₂_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin k)) hη₂
  rw [finrank_euclideanSpace_fin] at hN₁_card hN₂_card
  have hN₁_card' : (N₁.card : ℝ) ≤ (25 : ℝ) ^ k := by
    have heq : (1 + 2 / (η₁ : ℝ)) = 25 := by change 1 + 2 / (1 / 12 : ℝ) = 25; norm_num
    rwa [heq] at hN₁_card
  have hN₂_card' : (N₂.card : ℝ) ≤ (5 : ℝ) ^ k := by
    have heq : (1 + 2 / (η₂ : ℝ)) = 5 := by change 1 + 2 / (1 / 2 : ℝ) = 5; norm_num
    rwa [heq] at hN₂_card
  -- Gaussian matrix space `W = (Fin k → E)` with `Φ a g = ∑ j, a j • g j`
  let W := PiLp 2 (fun _ : Fin k ↦ E)
  let Φ : EuclideanSpace ℝ (Fin k) → W →L[ℝ] E := fun a ↦
    ∑ j : Fin k, a j • PiLp.proj 2 (fun _ : Fin k ↦ E) j
  have hΦ_apply : ∀ (a : EuclideanSpace ℝ (Fin k)) (g : W),
      Φ a g = ∑ j : Fin k, a j • g j := by
    intro a g
    simp only [Φ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    rfl
  have hΦ_adj : ∀ a : EuclideanSpace ℝ (Fin k), ‖a‖ = 1 →
      ∀ x : E, ‖(Φ a).adjoint x‖ = ‖x‖ := by
    intro a ha x
    have hadj_eq : (Φ a).adjoint x = WithLp.toLp 2 (fun j : Fin k ↦ a j • x) := by
      apply ext_inner_left ℝ
      intro g
      rw [ContinuousLinearMap.adjoint_inner_right, hΦ_apply, sum_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
    rw [hadj_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul,
      ← EuclideanSpace.real_norm_sq_eq, ha, one_pow, one_mul]
  -- Event 1: `bad1 a = {g | (1/10) * Mp ≤ |‖Jp (Φ a g)‖ - Mp|}`
  let bad1 : EuclideanSpace ℝ (Fin k) → Set W :=
    fun a ↦ {g : W | (1 / 10 : ℝ) * Mp ≤ |‖Jp (Φ a g)‖ - Mp|}
  have hbad1_prob : ∀ a ∈ N₁, (stdGaussian W).real (bad1 a) ≤
      2 * Real.exp (-(α * (N : ℝ))) := by
    intro a ha
    have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (hN₁_sub ha)
    have hmap := map_coisometry_stdGaussian (Φ a) (hΦ_adj a ha1)
    have hpre : bad1 a = (Φ a) ⁻¹' {x : E | (1 / 10 : ℝ) * Mp ≤ |‖Jp x‖ - Mp|} := rfl
    have hmeasE : MeasurableSet {x : E | (1 / 10 : ℝ) * Mp ≤ |‖Jp x‖ - Mp|} :=
      (isClosed_le continuous_const (by fun_prop)).measurableSet
    have hreal : (stdGaussian W).real (bad1 a) =
        (stdGaussian E).real {x : E | (1 / 10 : ℝ) * Mp ≤ |‖Jp x‖ - Mp|} := by
      rw [← hmap, hpre, Measure.real, Measure.real, Measure.map_apply (Φ a).measurable hmeasE]
    rw [hreal]
    have hconc :=
      TauCeti.Probability.measureReal_stdGaussian_setOf_mul_le_abs_norm_comp_sub_integral_le
        Jp hJp_norm hLp_pos (δ := (1 / 10 : ℝ)) (by norm_num)
    refine hconc.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hratio : c_abs * Real.sqrt N ≤ Mp / Lp := by
      rw [le_div_iff₀ hLp_pos]
      have hmul : c_abs * Real.sqrt N * Lp = c_abs * (N : ℝ) ^ (1 / p) := by
        dsimp [Lp]
        rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hN_pos]
        congr 2; ring
      rw [hmul]
      exact hMp_ge
    have hsq : c_abs ^ 2 * (N : ℝ) ≤ (Mp / Lp) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hratio 2
      rwa [mul_pow, Real.sq_sqrt hN_pos.le] at this
    have hexp_eq : -2 * (1 / 10 : ℝ) ^ 2 * Mp ^ 2 / (Real.pi ^ 2 * Lp ^ 2) =
        -((Mp / Lp) ^ 2 / (50 * Real.pi ^ 2)) := by
      field_simp [hLp_pos.ne', Real.pi_ne_zero]
      norm_num
    rw [hexp_eq]
    have hαN : α * (N : ℝ) = (c_abs ^ 2 * (N : ℝ)) / (50 * Real.pi ^ 2) := by
      dsimp [α]; ring
    rw [hαN, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  have hunion1 : (stdGaussian W).real (⋃ a ∈ N₁, bad1 a) < 1 / 2 := by
    have hN_ge : (K₀ : ℝ) * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hK₀k
    calc (stdGaussian W).real (⋃ a ∈ N₁, bad1 a)
        ≤ ∑ a ∈ N₁, (stdGaussian W).real (bad1 a) := measureReal_biUnion_finset_le N₁ bad1
      _ ≤ ∑ _a ∈ N₁, 2 * Real.exp (-(α * (N : ℝ))) := Finset.sum_le_sum hbad1_prob
      _ = (N₁.card : ℝ) * (2 * Real.exp (-(α * (N : ℝ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (25 : ℝ) ^ k * (2 * Real.exp (-(α * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_right hN₁_card' (by positivity)
      _ = 2 * Real.exp ((k : ℝ) * Real.log 25 - α * (N : ℝ)) := by
          have h25 : (25 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 25) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 25),
              mul_comm]
          rw [h25, mul_left_comm, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ 2 * Real.exp (-(Real.log 4 + 1)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have h1 : (k : ℝ) * (Real.log 25 + Real.log 4 + 1) ≤ α * (N : ℝ) := by
            calc (k : ℝ) * (Real.log 25 + Real.log 4 + 1)
                ≤ (k : ℝ) * ((K₀ : ℝ) * α) :=
                  mul_le_mul_of_nonneg_left hK₀_bound hk_pos.le
              _ = α * ((K₀ : ℝ) * (k : ℝ)) := by ring
              _ ≤ α * (N : ℝ) := mul_le_mul_of_nonneg_left hN_ge hα_pos.le
          have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hlog4_pos : 0 < Real.log 4 + 1 := by
            have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
            linarith only [h4]
          have h2 : Real.log 4 + 1 ≤ (k : ℝ) * (Real.log 4 + 1) :=
            le_mul_of_one_le_left hlog4_pos.le hk_ge1
          linarith only [h1, h2]
      _ < 1 / 2 := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
          have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          linarith only [hexp1]
  -- Event 2: `bad2 a = {g | 10 * √k ≤ |‖Jq (Φ a g)‖ - M_q|}`
  let bad2 : EuclideanSpace ℝ (Fin k) → Set W :=
    fun a ↦ {g : W | 10 * Real.sqrt k ≤ |‖Jq (Φ a g)‖ - M_q|}
  have hbad2_prob : ∀ a ∈ N₂, (stdGaussian W).real (bad2 a) ≤
      2 * Real.exp (-200 * (k : ℝ) / Real.pi ^ 2) := by
    intro a ha
    have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (hN₂_sub ha)
    have hmap := map_coisometry_stdGaussian (Φ a) (hΦ_adj a ha1)
    have hpre : bad2 a = (Φ a) ⁻¹' {x : E | 10 * Real.sqrt k ≤ |‖Jq x‖ - M_q|} := rfl
    have hmeasE : MeasurableSet {x : E | 10 * Real.sqrt k ≤ |‖Jq x‖ - M_q|} :=
      (isClosed_le continuous_const (by fun_prop)).measurableSet
    have hreal : (stdGaussian W).real (bad2 a) =
        (stdGaussian E).real {x : E | 10 * Real.sqrt k ≤ |‖Jq x‖ - M_q|} := by
      rw [← hmap, hpre, Measure.real, Measure.real, Measure.map_apply (Φ a).measurable hmeasE]
    rw [hreal]
    have hlip_Jq : LipschitzWith 1 (fun x : E ↦ ‖Jq x‖) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
        exact (abs_norm_sub_norm_le (Jq x) (Jq y)).trans
          ((map_sub Jq x y).symm ▸ (Jq.le_of_opNorm_le hJq_norm (x - y)).trans (by simp))
    have hconc :=
      TauCeti.Probability.measureReal_stdGaussian_setOf_le_abs_sub_integral_le_of_lipschitz
        hlip_Jq (by norm_num : (0 : ℝ≥0) < 1) (by positivity : (0 : ℝ) ≤ 10 * Real.sqrt k)
    have heq : -2 * (10 * Real.sqrt k) ^ 2 / (Real.pi ^ 2 * ((1 : ℝ≥0) : ℝ) ^ 2) =
        -200 * (k : ℝ) / Real.pi ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hk_pos.le, NNReal.coe_one]
      ring
    rwa [heq] at hconc
  have hunion2 : (stdGaussian W).real (⋃ a ∈ N₂, bad2 a) < 1 / 2 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h5_lt : (5 : ℝ) ≤ Real.exp 2 := by
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      rw [hsq]; nlinarith
    have hpi_sq : Real.pi ^ 2 < 16 := by
      have hpi4 := Real.pi_lt_four
      have hpi0 := Real.pi_pos
      nlinarith
    have hcoef_gt : (4 : ℝ) ≤ 200 / Real.pi ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
      linarith
    calc (stdGaussian W).real (⋃ a ∈ N₂, bad2 a)
        ≤ ∑ a ∈ N₂, (stdGaussian W).real (bad2 a) := measureReal_biUnion_finset_le N₂ bad2
      _ ≤ ∑ _a ∈ N₂, 2 * Real.exp (-200 * (k : ℝ) / Real.pi ^ 2) :=
          Finset.sum_le_sum hbad2_prob
      _ = (N₂.card : ℝ) * (2 * Real.exp (-200 * (k : ℝ) / Real.pi ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 : ℝ) ^ k * (2 * Real.exp (-200 * (k : ℝ) / Real.pi ^ 2)) :=
          mul_le_mul_of_nonneg_right hN₂_card' (by positivity)
      _ ≤ (Real.exp 2) ^ k * (2 * Real.exp (-(4 * (k : ℝ)))) := by
          refine mul_le_mul (pow_le_pow_left₀ (by norm_num) h5_lt k)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
            (by positivity) (by positivity)
          have h1 : 4 * (k : ℝ) ≤ (200 / Real.pi ^ 2) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef_gt hk_pos.le
          have h2 : -200 * (k : ℝ) / Real.pi ^ 2 = -((200 / Real.pi ^ 2) * (k : ℝ)) := by ring
          rw [h2]
          linarith
      _ = 2 * Real.exp (-(2 * (k : ℝ))) := by
          rw [← exp_natCast_mul, mul_left_comm, ← Real.exp_add]
          congr 2; ring
      _ ≤ 2 * Real.exp (-2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
      _ < 1 / 2 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos 2) (by norm_num)]
          nlinarith
  -- Extract a good realization `g : W` avoiding both bad unions
  have hgood_ne : (univ \ ((⋃ a ∈ N₁, bad1 a) ∪ (⋃ a ∈ N₂, bad2 a))).Nonempty := by
    by_contra hempty
    have hsub : (univ : Set W) ⊆ (⋃ a ∈ N₁, bad1 a) ∪ (⋃ a ∈ N₂, bad2 a) := fun x hx ↦ by
      by_contra hx'; exact hempty ⟨x, hx, hx'⟩
    have h1 : (1 : ℝ) ≤ (stdGaussian W).real ((⋃ a ∈ N₁, bad1 a) ∪ (⋃ a ∈ N₂, bad2 a)) := by
      rw [← probReal_univ (μ := stdGaussian W)]
      exact measureReal_mono hsub (measure_ne_top _ _)
    have h2 : (stdGaussian W).real ((⋃ a ∈ N₁, bad1 a) ∪ (⋃ a ∈ N₂, bad2 a)) ≤
        (stdGaussian W).real (⋃ a ∈ N₁, bad1 a) + (stdGaussian W).real (⋃ a ∈ N₂, bad2 a) :=
      measureReal_union_le _ _
    linarith
  obtain ⟨g, -, hg_not_bad⟩ := hgood_ne
  rw [mem_union, not_or] at hg_not_bad
  have hg1 : ∀ v ∈ N₁, |‖Jp (Φ v g)‖ - Mp| < (1 / 10 : ℝ) * Mp := fun v hv ↦
    lt_of_not_ge fun h ↦ hg_not_bad.1 (mem_biUnion hv h)
  have hg2 : ∀ v ∈ N₂, |‖Jq (Φ v g)‖ - M_q| < 10 * Real.sqrt k := fun v hv ↦
    lt_of_not_ge fun h ↦ hg_not_bad.2 (mem_biUnion hv h)
  -- Construct `Sclm : EuclideanSpace ℝ (Fin k) →L[ℝ] E` with `Sclm a = Φ a g`
  let Sclm : EuclideanSpace ℝ (Fin k) →L[ℝ] E :=
    ∑ j : Fin k, (EuclideanSpace.proj j).smulRight (g j)
  have hSclm_apply : ∀ a : EuclideanSpace ℝ (Fin k), Sclm a = Φ a g := fun a ↦ by
    rw [hΦ_apply]
    simp [Sclm]
  -- Lower bound `‖Jp (Sclm a)‖ ≥ (7 / 10) * Mp * ‖a‖` via `norm_apply_bounds_of_net`
  let T1 : EuclideanSpace ℝ (Fin k) →L[ℝ] Fp := Mp⁻¹ • (Jp.comp Sclm)
  have hT1_norm : ∀ a : EuclideanSpace ℝ (Fin k), ‖T1 a‖ = Mp⁻¹ * ‖Jp (Sclm a)‖ := fun a ↦ by
    change ‖Mp⁻¹ • Jp (Sclm a)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMp_pos)]
  have hnear1 : ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ = 1 →
      ∃ v ∈ (N₁ : Set (EuclideanSpace ℝ (Fin k))), ‖w - v‖ < (1 / 10 : ℝ) := by
    intro w hw
    have hw_cov := isCover_iff_subset_iUnion_closedBall.mp hN₁_cov
      (mem_sphere_zero_iff_norm.mpr hw)
    simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hw_cov
    obtain ⟨v, hv, hwv⟩ := hw_cov
    exact ⟨v, hv, hwv.trans_lt (by change (1 / 12 : ℝ) < 1 / 10; norm_num)⟩
  have hnet1 : ∀ v ∈ (N₁ : Set (EuclideanSpace ℝ (Fin k))),
      1 - (1 / 10 : ℝ) < ‖T1 v‖ ∧ ‖T1 v‖ < 1 + (1 / 10 : ℝ) := by
    intro v hv
    have hv_good := abs_sub_lt_iff.mp (hg1 v hv)
    rw [hT1_norm v, hSclm_apply v]
    constructor
    · rw [lt_inv_mul_iff₀ hMp_pos]; linarith [hv_good.2]
    · rw [inv_mul_lt_iff₀ hMp_pos]; linarith [hv_good.1]
  have hT1_bounds := T1.norm_apply_bounds_of_net hnear1
    (fun v hv ↦ (hnet1 v hv).1) (fun v hv ↦ (hnet1 v hv).2) (by norm_num : (1 / 10 : ℝ) ≤ 1 / 6)
  have hJp_low : ∀ a : EuclideanSpace ℝ (Fin k),
      (7 / 10 : ℝ) * c_abs * (N : ℝ) ^ (1 / p) * ‖a‖ ≤ ‖Jp (Sclm a)‖ := fun a ↦ by
    have h1 := hT1_bounds.1 a
    rw [hT1_norm a] at h1
    have h2 : (7 / 10 : ℝ) * Mp * ‖a‖ ≤ ‖Jp (Sclm a)‖ := by
      have hm := mul_le_mul_of_nonneg_left h1 hMp_pos.le
      have hl : Mp * ((1 - 3 * (1 / 10 : ℝ)) * ‖a‖) = (7 / 10 : ℝ) * Mp * ‖a‖ := by ring
      have hr : Mp * (Mp⁻¹ * ‖Jp (Sclm a)‖) = ‖Jp (Sclm a)‖ := by
        rw [← mul_assoc, mul_inv_cancel₀ hMp_pos.ne', one_mul]
      linarith
    have h3 : (7 / 10 : ℝ) * c_abs * (N : ℝ) ^ (1 / p) * ‖a‖ ≤ (7 / 10 : ℝ) * Mp * ‖a‖ := by
      have hmul := mul_le_mul_of_nonneg_left hMp_ge (by norm_num : (0 : ℝ) ≤ 7 / 10)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (norm_nonneg a)
      linarith
    exact h3.trans h2
  -- Upper bound `‖Jq (Sclm a)‖ ≤ 2 * (Mq * N^(1/q) + 10 * √k) * ‖a‖` via `1/2`-net
  have hcov2 : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → ∃ v ∈ N₂, ‖u - v‖ ≤ 1 / 2 := by
    intro u hu
    have hu_cov := isCover_iff_subset_iUnion_closedBall.mp hN₂_cov
      (mem_sphere_zero_iff_norm.mpr hu)
    simp only [mem_iUnion, exists_prop, mem_closedBall, dist_eq_norm] at hu_cov
    obtain ⟨v, hv, huv⟩ := hu_cov
    exact ⟨v, hv, huv⟩
  have hnet2 : ∀ v ∈ N₂,
      ‖(Jq.comp Sclm) v‖ ≤ Mq * (N : ℝ) ^ (1 / q.toReal) + 10 * Real.sqrt k := by
    intro v hv
    have hv_good := (abs_sub_lt_iff.mp (hg2 v hv)).1
    rw [ContinuousLinearMap.comp_apply, hSclm_apply]
    linarith
  have hJq_op : ‖Jq.comp Sclm‖ ≤ 2 * (Mq * (N : ℝ) ^ (1 / q.toReal) + 10 * Real.sqrt k) :=
    opNorm_le_double_of_half_net (Jq.comp Sclm) N₂ hcov2 (by positivity) hnet2
  -- Package as `S : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ)`
  let e_k : (Fin k → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm
  let e_N : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] (Fin N → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin N → ℝ)
  let S : (Fin k → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    e_N.toLinearMap.comp (Sclm.toLinearMap.comp e_k.toLinearMap)
  have hS_inj : Function.Injective S := by
    intro a b hab
    have hdiff : S (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hS0 : Sclm (e_k (a - b)) = 0 := e_N.injective (by simpa [S] using hdiff)
    have hlow := hJp_low (e_k (a - b))
    rw [hS0, map_zero, norm_zero] at hlow
    have hcoef_pos : 0 < (7 / 10 : ℝ) * c_abs * (N : ℝ) ^ (1 / p) := by positivity
    have hnorm0 : ‖e_k (a - b)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hlow hcoef_pos) (norm_nonneg _)
    have heq0 : a - b = 0 := e_k.injective (by simpa using norm_eq_zero.mp hnorm0)
    exact sub_eq_zero.mp heq0
  refine ⟨S, hS_inj, fun a ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin k) := e_k a
  have hJp_eq : ‖(⟨S a, Memℓp.all (S a)⟩ : Fp)‖ = ‖Jp (Sclm u)‖ := rfl
  have hJq_eq : ‖(⟨S a, Memℓp.all (S a)⟩ : Fq)‖ = ‖Jq (Sclm u)‖ := rfl
  rw [hJp_eq, hJq_eq]
  have hup : ‖Jq (Sclm u)‖ ≤
      2 * (Mq * (N : ℝ) ^ (1 / q.toReal) + 10 * Real.sqrt k) * ‖u‖ :=
    ((Jq.comp Sclm).le_opNorm u).trans (mul_le_mul_of_nonneg_right hJq_op (norm_nonneg u))
  exact gaussian_section_ratio_bound hN_pos hc_pos hMq_nn (norm_nonneg _) hup (hJp_low u)

end PaperLib.NormedSpace
