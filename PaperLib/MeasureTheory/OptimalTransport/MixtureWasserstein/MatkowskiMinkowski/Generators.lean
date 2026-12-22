/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.MeasureTheory.OptimalTransport.MixtureWasserstein.MatkowskiMinkowski.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Matkowski–Minkowski Metric-Preserving Generators: Second-Order Criterion and Examples

This module proves the second-order ($C^2$) criterion for `Real.IsMatkowskiMinkowski`, verifies
canonical concrete Matkowski–Minkowski generator families (`id`, `x ^ p` for `1 ≤ p`, positive
scalar multiples, `x ^ 2 / (x + 1)`, `x * exp (-1 / x)`, integral-exponential generators from any
superadditive function `ϕ : (0, ∞) → (0, ∞]`, and the piecewise quadratic-linear Huber-type
generator `φ_{2, x₀}`), and records the negative and boundary-weight sharpness examples via
`Real.sqrt`.

## Main results

- `Real.isMatkowskiMinkowski_of_deriv2`: second-order ($C^2$) criterion via superadditivity of
  `deriv φ / deriv (deriv φ)` on `(0, ∞)`.
- `Real.isMatkowskiMinkowski_id`, `Real.isMatkowskiMinkowski_rpow`,
  `Real.isMatkowskiMinkowski_smul`, `Real.isMatkowskiMinkowski_const_mul`,
  `Real.isMatkowskiMinkowski_sq_div_add_one`, `Real.isMatkowskiMinkowski_mul_exp_neg_inv`,
  `Real.isMatkowskiMinkowski_integral_exp_inv`, `Real.isMatkowskiMinkowski_piecewiseQuadLinear`:
  membership of the canonical generator families in `Real.IsMatkowskiMinkowski`.
- `Real.not_isMatkowskiMinkowski_sqrt`,
  `Real.exists_finTwo_isWeightVec_minkowski_of_not_isMatkowskiMinkowski`: counterexample and
  boundary-weight sharpness example via `Real.sqrt`.

## References

- J. Matkowski, *The converse of the Minkowski's inequality theorem and its generalization*, Proc.
  Amer. Math. Soc. **109** (1990), 663–675, `doi:10.1090/s0002-9939-1990-1009994-0`.
- J. Delon and A. Desolneux, *A Wasserstein-type distance in the space of Gaussian mixture models*,
  SIAM J. Imaging Sci. **13** (2020), 936–970, `doi:10.1137/19m1301047`.
* Songyan Luo, Yunxin Zhang, *Minkowski-Type Wasserstein Metrics and Barycenters for
  Location-Scale Mixtures with Application to Domain Adaptation*, arXiv:2606.26482 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Real

/-! ### 1. Second-Order ($C^2$) Criterion -/

section SecondOrder

private lemma concaveOn_Ici_prod_of_concaveOn_Ioi_prod {F : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn F (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    (hconc : ConcaveOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) F) :
    ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) F := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), fun p hp q hq a b ha hb hab ↦ ?_⟩
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have heps : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hshift_tendsto : ∀ r : ℝ × ℝ,
      Tendsto (fun n ↦ (r.1 + eps n, r.2 + eps n)) atTop (𝓝 r) := fun r ↦ by
    have h1 : Tendsto (fun n ↦ r.1 + eps n) atTop (𝓝 r.1) := by
      simpa only [add_zero] using tendsto_const_nhds (x := r.1).add heps
    have h2 : Tendsto (fun n ↦ r.2 + eps n) atTop (𝓝 r.2) := by
      simpa only [add_zero] using tendsto_const_nhds (x := r.2).add heps
    exact h1.prodMk_nhds h2
  have hshift_mem : ∀ {r : ℝ × ℝ}, r ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) →
      ∀ n, (r.1 + eps n, r.2 + eps n) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun hr n ↦
    ⟨lt_add_of_le_of_pos hr.1 (by positivity), lt_add_of_le_of_pos hr.2 (by positivity)⟩
  let pseq : ℕ → ℝ × ℝ := fun n ↦ (p.1 + eps n, p.2 + eps n)
  let qseq : ℕ → ℝ × ℝ := fun n ↦ (q.1 + eps n, q.2 + eps n)
  have hp_mem : ∀ n, pseq n ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := hshift_mem hp
  have hq_mem : ∀ n, qseq n ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := hshift_mem hq
  have hp_t : Tendsto pseq atTop (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] p) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hshift_tendsto p, Eventually.of_forall fun n ↦ ⟨(hp_mem n).1.le, (hp_mem n).2.le⟩⟩
  have hq_t : Tendsto qseq atTop (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] q) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hshift_tendsto q, Eventually.of_forall fun n ↦ ⟨(hq_mem n).1.le, (hq_mem n).2.le⟩⟩
  have harg_t : Tendsto (fun n ↦ a • pseq n + b • qseq n) atTop
      (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (a • p + b • q)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_const_nhds.smul (hshift_tendsto p)).add
          (tendsto_const_nhds.smul (hshift_tendsto q)),
        Eventually.of_forall fun n ↦ ((convex_Ici 0).prod (convex_Ici 0))
          ⟨(hp_mem n).1.le, (hp_mem n).2.le⟩ ⟨(hq_mem n).1.le, (hq_mem n).2.le⟩ ha hb hab⟩
  exact le_of_tendsto_of_tendsto'
    (((hcont p hp).tendsto.comp hp_t).const_mul a |>.add
      (((hcont q hq).tendsto.comp hq_t).const_mul b))
    ((hcont _ (((convex_Ici 0).prod (convex_Ici 0)) hp hq ha hb hab)).tendsto.comp harg_t)
    fun n ↦ hconc.2 (hp_mem n) (hq_mem n) ha hb hab

private lemma superadditive_titu_ineq {α β A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hABC : A + B ≤ C) :
    (α + β) ^ 2 / C - α ^ 2 / A - β ^ 2 / B ≤ 0 := by
  have h1 : (α + β) ^ 2 / C ≤ (α + β) ^ 2 / (A + B) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (add_pos hA hB) hABC
  have h2 : (α + β) ^ 2 / (A + B) ≤ α ^ 2 / A + β ^ 2 / B := by
    rw [← sub_nonneg]
    have hdiff : α ^ 2 / A + β ^ 2 / B - (α + β) ^ 2 / (A + B) =
        (α * B - β * A) ^ 2 / (A * B * (A + B)) := by
      field_simp [hA.ne', hB.ne', (add_pos hA hB).ne']; ring
    rw [hdiff]; positivity
  linarith

private lemma hasDerivAt_invNonneg_of_hasDerivAt {φ : ℝ → ℝ}
    (hbij : BijOn φ (Ici 0) (Ici 0)) (hmono : StrictMonoOn φ (Ici 0))
    {w φ' : ℝ} (hw : 0 < w) (hderiv : HasDerivAt φ φ' (invNonneg φ w)) (hφ' : φ' ≠ 0) :
    HasDerivAt (invNonneg φ) φ'⁻¹ w := by
  have hcont : ContinuousAt (invNonneg φ) w :=
    (continuousOn_invNonneg_Ici_of_bijOn hbij hmono).continuousAt
      (mem_of_superset (Ioi_mem_nhds hw) Ioi_subset_Ici_self)
  have hfg : ∀ᶠ y in 𝓝 w, φ (invNonneg φ y) = y := by
    filter_upwards [Ioi_mem_nhds hw] with y hy; exact apply_invNonneg hbij hy.le
  exact hderiv.of_local_left_inverse hcont hφ' hfg

private lemma affine_combo_pos_of_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1 - t) * a + t * b := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos ht0 hb)

private lemma hasDerivAt_affine_combo (p q : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) * p + s * q) (q - p) t :=
  (((hasDerivAt_const t p).fun_add ((hasDerivAt_id' t).mul_const (q - p))).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp only; ring)).congr_deriv (by ring)

private lemma invNonneg_affine_pos {φ : ℝ → ℝ}
    (hbij : BijOn φ (Ici 0) (Ici 0)) (hmono : StrictMonoOn φ (Ici 0))
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < invNonneg φ ((1 - t) * a + t * b) :=
  invNonneg_pos_of_pos hbij hmono (affine_combo_pos_of_pos ha hb ht)

private lemma hasDerivAt_invNonneg_affine {φ : ℝ → ℝ}
    (hbij : BijOn φ (Ici 0) (Ici 0)) (hmono : StrictMonoOn φ (Ici 0))
    {a b t φ' : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0 : ℝ) 1)
    (hderiv : HasDerivAt φ φ' (invNonneg φ ((1 - t) * a + t * b))) (hφ' : φ' ≠ 0) :
    HasDerivAt (fun s ↦ invNonneg φ ((1 - s) * a + s * b)) ((b - a) / φ') t := by
  refine ((hasDerivAt_invNonneg_of_hasDerivAt hbij hmono (affine_combo_pos_of_pos ha hb ht)
    hderiv hφ').comp t (hasDerivAt_affine_combo a b t)).congr_deriv ?_
  rw [div_eq_mul_inv, mul_comm]

private lemma hasDerivAt_div_deriv_comp {z φ' φ'' : ℝ → ℝ} {d t : ℝ}
    (hz : HasDerivAt z (d / φ' (z t)) t) (hφ'_deriv : HasDerivAt φ' (φ'' (z t)) (z t))
    (hφ'_ne : φ' (z t) ≠ 0) :
    HasDerivAt (fun s ↦ d / φ' (z s))
      (-(φ'' (z t) / φ' (z t)) * (d / φ' (z t)) ^ 2) t := by
  refine ((hasDerivAt_const t d).fun_div (hφ'_deriv.comp t hz) hφ'_ne).congr_deriv ?_
  have hd : d = (d / φ' (z t)) * φ' (z t) := (div_mul_cancel₀ d hφ'_ne).symm
  conv_lhs => rw [hd]
  dsimp only [Function.comp_apply]
  field_simp [hφ'_ne]
  ring

private lemma deriv_pos_of_strictMonoOn_deriv2_pos {φ : ℝ → ℝ}
    (hmono : StrictMonoOn φ (Ici 0)) (hc2 : ContDiffOn ℝ 2 φ (Ioi 0))
    (hd2 : ∀ x ∈ Ioi (0 : ℝ), 0 < deriv (deriv φ) x) :
    ∀ z ∈ Ioi (0 : ℝ), 0 < deriv φ z := by
  have hc1 : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) := hc2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hd_φ : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt φ (deriv φ z) z := fun z hz ↦
    ((hc2.differentiableOn (by norm_num) z hz).differentiableAt (Ioi_mem_nhds hz)).hasDerivAt
  have hφ'_mono : StrictMonoOn (deriv φ) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hc1.continuousOn fun z hz ↦ by
      rw [interior_Ioi] at hz; exact hd2 z hz
  intro z hz
  have hz2 : z / 2 ∈ Ioi (0 : ℝ) := half_pos hz
  have hnn : 0 ≤ deriv φ (z / 2) := by
    by_contra hlt
    push Not at hlt
    have htend : Tendsto (slope φ (z / 2)) (𝓝[≠] (z / 2)) (𝓝 (deriv φ (z / 2))) :=
      hasDerivAt_iff_tendsto_slope.mp (hd_φ (z / 2) hz2)
    have hlt_ev : ∀ᶠ t in 𝓝[>] (z / 2), slope φ (z / 2) t < 0 :=
      (htend.mono_left (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt ht)).eventually
        (Iio_mem_nhds hlt)
    obtain ⟨t, ht1, ht2⟩ := (hlt_ev.and self_mem_nhdsWithin).exists
    rw [slope_def_field] at ht1
    have hdiff_pos : 0 < φ t - φ (z / 2) :=
      sub_pos.mpr (hmono (mem_Ioi.mp hz2).le ((mem_Ioi.mp hz2).le.trans (mem_Ioi.mp ht2).le) ht2)
    linarith [div_pos hdiff_pos (sub_pos.mpr (mem_Ioi.mp ht2))]
  exact hnn.trans_lt (hφ'_mono hz2 hz (half_lt_self hz))

private lemma concaveOn_Icc_zero_one_eval {h : ℝ → ℝ} {φ : ℝ → ℝ} {p q : ℝ × ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) h)
    (h0 : h 0 = matkowskiConjAdd φ p) (h1 : h 1 = matkowskiConjAdd φ q)
    (hb_eq : h b = matkowskiConjAdd φ (a • p + b • q)) :
    a • matkowskiConjAdd φ p + b • matkowskiConjAdd φ q ≤
      matkowskiConjAdd φ (a • p + b • q) := by
  have hineq := hconc.2 (mem_Icc.mpr ⟨le_rfl, zero_le_one⟩)
    (mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) ha hb hab
  have hab_pt : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
  rwa [h0, h1, hab_pt, hb_eq] at hineq

/-- **Second-order ($C^2$) Matkowski–Minkowski criterion.** Let `φ : ℝ → ℝ` be a strictly
increasing bijection `[0, ∞) → [0, ∞)` that is `C^2` on `(0, ∞)` with `φ'' > 0` and
superadditive `φ' / φ''` on `(0, ∞)`. Then `Real.IsMatkowskiMinkowski φ`. -/
theorem isMatkowskiMinkowski_of_deriv2 {φ : ℝ → ℝ}
    (hbij : BijOn φ (Ici 0) (Ici 0)) (hmono : StrictMonoOn φ (Ici 0))
    (hc2 : ContDiffOn ℝ 2 φ (Ioi 0))
    (hd2 : ∀ x ∈ Ioi (0 : ℝ), 0 < deriv (deriv φ) x)
    (hsuper : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      deriv φ x / deriv (deriv φ) x + deriv φ y / deriv (deriv φ) y ≤
        deriv φ (x + y) / deriv (deriv φ) (x + y)) :
    IsMatkowskiMinkowski φ := by
  -- Step 1: By continuity of `matkowskiConjAdd φ`, reduce to concavity on `(0, ∞)^2`.
  refine ⟨hbij, hmono, concaveOn_Ici_prod_of_concaveOn_Ioi_prod
    (continuousOn_matkowskiConjAdd_of_bijOn hbij hmono) ?_⟩
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), fun p hp q hq a b ha hb hab ↦ ?_⟩
  let du : ℝ := q.1 - p.1; let dv : ℝ := q.2 - p.2
  let u : ℝ → ℝ := fun t ↦ (1 - t) * p.1 + t * q.1
  let v : ℝ → ℝ := fun t ↦ (1 - t) * p.2 + t * q.2
  let x : ℝ → ℝ := fun t ↦ invNonneg φ (u t)
  let y : ℝ → ℝ := fun t ↦ invNonneg φ (v t)
  let h : ℝ → ℝ := fun t ↦ φ (x t + y t)
  let φ' : ℝ → ℝ := deriv φ; let φ'' : ℝ → ℝ := deriv (deriv φ)
  let α : ℝ → ℝ := fun t ↦ du / φ' (x t); let β : ℝ → ℝ := fun t ↦ dv / φ' (y t)
  let h' : ℝ → ℝ := fun t ↦ φ' (x t + y t) * (α t + β t)
  let h'' : ℝ → ℝ := fun t ↦ φ'' (x t + y t) * (α t + β t) ^ 2 +
    φ' (x t + y t) * (-(φ'' (x t) / φ' (x t)) * (α t) ^ 2 - (φ'' (y t) / φ' (y t)) * (β t) ^ 2)
  have hx_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < x t := fun _ ht ↦
    invNonneg_affine_pos hbij hmono hp.1 hq.1 ht
  have hy_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < y t := fun _ ht ↦
    invNonneg_affine_pos hbij hmono hp.2 hq.2 ht
  -- Step 2: Differentiate `x`, `y`, `h`, and `h'` along the segment `[0, 1]`.
  have hc1 : ContDiffOn ℝ 1 φ' (Ioi 0) := hc2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hd_φ : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt φ (φ' z) z := fun z hz ↦
    ((hc2.differentiableOn (by norm_num) z hz).differentiableAt (Ioi_mem_nhds hz)).hasDerivAt
  have hd_φ' : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt φ' (φ'' z) z := fun z hz ↦
    ((hc1.differentiableOn one_ne_zero z hz).differentiableAt (Ioi_mem_nhds hz)).hasDerivAt
  have hd1 : ∀ z ∈ Ioi (0 : ℝ), 0 < deriv φ z :=
    deriv_pos_of_strictMonoOn_deriv2_pos hmono hc2 hd2
  have h_cont : ContinuousOn h (Icc (0 : ℝ) 1) :=
    (continuousOn_matkowskiConjAdd_of_bijOn hbij hmono).comp
      ((continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_affine_combo p.1 q.1 t).continuousAt.prodMk
          (hasDerivAt_affine_combo p.2 q.2 t).continuousAt).continuousOn)
      fun _ ht ↦ ⟨(affine_combo_pos_of_pos hp.1 hq.1 ht).le,
        (affine_combo_pos_of_pos hp.2 hq.2 ht).le⟩
  have hx_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt x (α t) t := fun t ht ↦
    hasDerivAt_invNonneg_affine hbij hmono hp.1 hq.1 (Ioo_subset_Icc_self ht)
      (hd_φ _ (hx_pos t (Ioo_subset_Icc_self ht))) (hd1 _ (hx_pos t (Ioo_subset_Icc_self ht))).ne'
  have hy_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (β t) t := fun t ht ↦
    hasDerivAt_invNonneg_affine hbij hmono hp.2 hq.2 (Ioo_subset_Icc_self ht)
      (hd_φ _ (hy_pos t (Ioo_subset_Icc_self ht))) (hd1 _ (hy_pos t (Ioo_subset_Icc_self ht))).ne'
  have h_deriv1 : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt h (h' t) (interior (Icc 0 1)) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    exact ((hd_φ _ (add_pos (hx_pos t (Ioo_subset_Icc_self ht))
      (hy_pos t (Ioo_subset_Icc_self ht)))).comp t
      ((hx_deriv t ht).fun_add (hy_deriv t ht))).hasDerivWithinAt
  have h_deriv2 : ∀ t ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt h' (h'' t) (interior (Icc 0 1)) t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hxt := hx_pos t (Ioo_subset_Icc_self ht)
    have hyt := hy_pos t (Ioo_subset_Icc_self ht)
    have hd_α := hasDerivAt_div_deriv_comp (hx_deriv t ht) (hd_φ' (x t) hxt) (hd1 _ hxt).ne'
    have hd_β := hasDerivAt_div_deriv_comp (hy_deriv t ht) (hd_φ' (y t) hyt) (hd1 _ hyt).ne'
    refine HasDerivAt.hasDerivWithinAt ?_
    refine (((hd_φ' _ (add_pos hxt hyt)).comp t
      ((hx_deriv t ht).fun_add (hy_deriv t ht))).fun_mul (hd_α.fun_add hd_β)).congr_deriv ?_
    dsimp only [h'', Function.comp_apply]; ring
  -- Step 3: Conclude `h'' ≤ 0` from superadditivity of `φ' / φ''` and Titu's lemma.
  have h_nonpos : ∀ t ∈ interior (Icc (0 : ℝ) 1), h'' t ≤ 0 := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hxt := hx_pos t (Ioo_subset_Icc_self ht); have hyt := hy_pos t (Ioo_subset_Icc_self ht)
    have hineq := superadditive_titu_ineq (α := α t) (β := β t)
      (div_pos (hd1 _ hxt) (hd2 _ hxt)) (div_pos (hd1 _ hyt) (hd2 _ hyt))
      (hsuper (x t) hxt (y t) hyt)
    have heq : h'' t = φ' (x t + y t) *
        ((α t + β t) ^ 2 / (φ' (x t + y t) / φ'' (x t + y t)) -
          (α t) ^ 2 / (φ' (x t) / φ'' (x t)) - (β t) ^ 2 / (φ' (y t) / φ'' (y t))) := by
      dsimp only [h'', φ', φ'']
      field_simp [(hd1 _ hxt).ne', (hd2 _ hxt).ne', (hd1 _ hyt).ne', (hd2 _ hyt).ne',
        (hd1 _ (add_pos hxt hyt)).ne', (hd2 _ (add_pos hxt hyt)).ne']; ring
    rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos (hd1 _ (add_pos hxt hyt)).le hineq
  have ha_eq : a = 1 - b := by linarith
  exact concaveOn_Icc_zero_one_eval ha hb hab
    (concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) h_cont h_deriv1 h_deriv2 h_nonpos)
    (by simp [h, x, y, u, v, matkowskiConjAdd_def])
    (by simp [h, x, y, u, v, matkowskiConjAdd_def])
    (by simp [h, x, y, u, v, ha_eq, matkowskiConjAdd_def])

end SecondOrder

/-! ### 2. Concrete Examples -/

section Examples

private lemma bijOn_of_continuousOn_strictMonoOn {φ : ℝ → ℝ}
    (hnonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ φ x) (h0 : φ 0 = 0)
    (hmono : StrictMonoOn φ (Ici 0)) (hcont : ContinuousOn φ (Ici 0))
    (htop : Tendsto φ atTop atTop) : BijOn φ (Ici 0) (Ici 0) :=
  ⟨hnonneg, hmono.injOn, fun y hy ↦ intermediate_value_Ici hcont htop (by simpa [h0] using hy)⟩

private lemma isMatkowskiMinkowski_congr_Ici {φ ψ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ)
    (heq : EqOn φ ψ (Ici 0)) : IsMatkowskiMinkowski ψ := by
  have hbij : BijOn ψ (Ici 0) (Ici 0) := hφ.bijOn.congr heq
  have hmono : StrictMonoOn ψ (Ici 0) := fun x hx y hy hlt ↦ by
    rw [← heq hx, ← heq hy]; exact hφ.strictMonoOn hx hy hlt
  have hinv : EqOn (invNonneg φ) (invNonneg ψ) (Ici 0) := fun y hy ↦ by
    by_contra hne
    have hψy : ψ (invNonneg ψ y) = y := apply_invNonneg hbij hy
    rw [← heq (invNonneg_nonneg hbij y)] at hψy
    exact hne (hφ.strictMonoOn.injOn (invNonneg_nonneg hφ.bijOn y) (invNonneg_nonneg hbij y)
      ((apply_invNonneg hφ.bijOn hy).trans hψy.symm))
  have hconj : EqOn (matkowskiConjAdd φ) (matkowskiConjAdd ψ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
    intro p hp
    simp only [matkowskiConjAdd_def, ← hinv hp.1, ← hinv hp.2]
    exact heq (add_nonneg (invNonneg_nonneg hφ.bijOn p.1) (invNonneg_nonneg hφ.bijOn p.2))
  exact ⟨hbij, hmono, hφ.concaveOn.congr hconj⟩

/-- The identity `id : ℝ → ℝ` belongs to `Real.IsMatkowskiMinkowski`. -/
theorem isMatkowskiMinkowski_id : IsMatkowskiMinkowski id := by
  have hbij : BijOn (id : ℝ → ℝ) (Ici 0) (Ici 0) := bijOn_id (Ici 0)
  have hmono : StrictMonoOn (id : ℝ → ℝ) (Ici 0) := strictMono_id.strictMonoOn (Ici 0)
  refine ⟨hbij, hmono, (convex_Ici 0).prod (convex_Ici 0), fun p hp q hq a b ha hb _ ↦ ?_⟩
  have hinv_id : ∀ y ∈ Ici (0 : ℝ), invNonneg id y = y := fun y hy ↦ by
    simpa using invNonneg_apply_self hbij hmono hy
  simp only [matkowskiConjAdd_def, id_eq, hinv_id _ hp.1, hinv_id _ hp.2, hinv_id _ hq.1,
    hinv_id _ hq.2, hinv_id _ (add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1)),
    hinv_id _ (add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)), Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  linarith

/-- For every `p ≥ 1`, `fun x ↦ x ^ p` belongs to `Real.IsMatkowskiMinkowski`. -/
theorem isMatkowskiMinkowski_rpow {p : ℝ} (hp : 1 ≤ p) :
    IsMatkowskiMinkowski (fun x : ℝ ↦ x ^ p) := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · exact isMatkowskiMinkowski_congr_Ici isMatkowskiMinkowski_id fun x _ ↦ by simp
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt
  have hmono : StrictMonoOn (fun x : ℝ ↦ x ^ p) (Ici 0) :=
    strictMonoOn_rpow_Ici_of_exponent_pos hp_pos
  have hbij : BijOn (fun x : ℝ ↦ x ^ p) (Ici 0) (Ici 0) :=
    ⟨fun x hx ↦ Real.rpow_nonneg hx p, hmono.injOn, fun y hy ↦
      ⟨y ^ p⁻¹, Real.rpow_nonneg hy p⁻¹, by
        dsimp only; rw [← Real.rpow_mul hy, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]⟩⟩
  have hc2 : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ p) (Ioi 0) := fun x hx ↦
    (Real.contDiffAt_rpow_const_of_ne (p := p) (mem_Ioi.mp hx).ne').contDiffWithinAt
  have hd1_eq : EqOn (deriv fun x : ℝ ↦ x ^ p) (fun x ↦ p * x ^ (p - 1)) (Ioi 0) := fun x hx ↦
    (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')).deriv
  have hd2_eq : EqOn (deriv (deriv fun x : ℝ ↦ x ^ p))
      (fun x ↦ p * (p - 1) * x ^ (p - 2)) (Ioi 0) := fun x hx ↦ by
    rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) hd1_eq).deriv_eq,
      ((Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')).const_mul p).deriv]
    have hexp : p - 1 - 1 = p - 2 := by ring
    rw [hexp]; ring
  refine isMatkowskiMinkowski_of_deriv2 hbij hmono hc2
    (fun x hx ↦ by
      rw [hd2_eq hx]
      exact mul_pos (mul_pos hp_pos (sub_pos.mpr hp_gt)) (Real.rpow_pos_of_pos (mem_Ioi.mp hx) _))
    fun x hx y hy ↦ ?_
  have hratio : ∀ z ∈ Ioi (0 : ℝ),
      deriv (fun x : ℝ ↦ x ^ p) z / deriv (deriv (fun x : ℝ ↦ x ^ p)) z = z / (p - 1) :=
    fun z hz ↦ by
    have hz_pos : 0 < z := mem_Ioi.mp hz
    rw [hd1_eq hz, hd2_eq hz]
    dsimp only
    have hpow : z ^ (p - 1) = z * z ^ (p - 2) := by
      calc z ^ (p - 1) = z ^ (1 + (p - 2)) := by congr 1; ring
        _ = z ^ (1 : ℝ) * z ^ (p - 2) := Real.rpow_add hz_pos 1 (p - 2)
        _ = z * z ^ (p - 2) := by rw [Real.rpow_one]
    rw [hpow]; field_simp [hp_pos.ne', (sub_pos.mpr hp_gt).ne', (Real.rpow_pos_of_pos hz_pos _).ne']
  rw [hratio x hx, hratio y hy, hratio (x + y) (add_pos (mem_Ioi.mp hx) (mem_Ioi.mp hy)), add_div]

/-- Positive scalar multiples preserve `Real.IsMatkowskiMinkowski`. -/
theorem isMatkowskiMinkowski_smul {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ)
    {a : ℝ} (ha : 0 < a) : IsMatkowskiMinkowski (fun x ↦ a * φ x) := by
  let ψ : ℝ → ℝ := fun x ↦ a * φ x
  have hmono : StrictMonoOn ψ (Ici 0) := fun _ hx _ hy hlt ↦
    mul_lt_mul_of_pos_left (hφ.strictMonoOn hx hy hlt) ha
  have hbij : BijOn ψ (Ici 0) (Ici 0) :=
    ⟨fun x hx ↦ mul_nonneg ha.le (hφ.bijOn.mapsTo hx), hmono.injOn, fun y hy ↦
      ⟨invNonneg φ (y / a), invNonneg_nonneg hφ.bijOn _, by
        simp only [ψ, apply_invNonneg hφ.bijOn (div_nonneg hy ha.le)]; field_simp [ha.ne']⟩⟩
  have hinv : ∀ y ∈ Ici (0 : ℝ), invNonneg ψ y = invNonneg φ (y / a) := fun y hy ↦ by
    have h2 : ψ (invNonneg φ (y / a)) = y := by
      simp only [ψ, apply_invNonneg hφ.bijOn (div_nonneg hy ha.le)]; field_simp [ha.ne']
    exact hmono.injOn (invNonneg_nonneg hbij y) (invNonneg_nonneg hφ.bijOn _)
      ((apply_invNonneg hbij hy).trans h2.symm)
  refine ⟨hbij, hmono, (convex_Ici 0).prod (convex_Ici 0), fun p hp q hq c d hc hd hcd ↦ ?_⟩
  have h_lin := hφ.concaveOn.2 (x := (p.1 / a, p.2 / a)) (y := (q.1 / a, q.2 / a))
    ⟨mem_Ici.mpr (div_nonneg hp.1 ha.le), mem_Ici.mpr (div_nonneg hp.2 ha.le)⟩
    ⟨mem_Ici.mpr (div_nonneg hq.1 ha.le), mem_Ici.mpr (div_nonneg hq.2 ha.le)⟩ hc hd hcd
  have hcomb : c • (p.1 / a, p.2 / a) + d • (q.1 / a, q.2 / a) =
      ((c * p.1 + d * q.1) / a, (c * p.2 + d * q.2) / a) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring
  rw [hcomb] at h_lin
  have hp1 : 0 ≤ c * p.1 + d * q.1 := add_nonneg (mul_nonneg hc hp.1) (mul_nonneg hd hq.1)
  have hp2 : 0 ≤ c * p.2 + d * q.2 := add_nonneg (mul_nonneg hc hp.2) (mul_nonneg hd hq.2)
  simpa [ψ, matkowskiConjAdd_def, hinv _ hp.1, hinv _ hp.2, hinv _ hq.1, hinv _ hq.2,
    hinv _ hp1, hinv _ hp2, smul_eq_mul, mul_add, mul_left_comm] using
    mul_le_mul_of_nonneg_left h_lin ha.le

/-- Positive constant left-multiples `fun x ↦ a * φ x` preserve `Real.IsMatkowskiMinkowski`. -/
theorem isMatkowskiMinkowski_const_mul {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ)
    {a : ℝ} (ha : 0 < a) : IsMatkowskiMinkowski (fun x ↦ a * φ x) :=
  isMatkowskiMinkowski_smul hφ ha

/-- The rational function `x ↦ x ^ 2 / (x + 1)` belongs to `Real.IsMatkowskiMinkowski`. -/
theorem isMatkowskiMinkowski_sq_div_add_one :
    IsMatkowskiMinkowski (fun x : ℝ ↦ x ^ 2 / (x + 1)) := by
  let φ : ℝ → ℝ := fun x ↦ x ^ 2 / (x + 1)
  have hmono : StrictMonoOn φ (Ici 0) := fun x hx y hy hlt ↦ by
    have hx1 : 0 < x + 1 := by linarith [mem_Ici.mp hx]
    have hy1 : 0 < y + 1 := by linarith [mem_Ici.mp hy]
    have hdiff : φ y - φ x = (y - x) * (x * y + x + y) / ((x + 1) * (y + 1)) := by
      simp only [φ]; field_simp [hx1.ne', hy1.ne']; ring
    have hpos : 0 < (y - x) * (x * y + x + y) / ((x + 1) * (y + 1)) :=
      div_pos (mul_pos (sub_pos.mpr hlt) (by nlinarith [mem_Ici.mp hx, hlt])) (mul_pos hx1 hy1)
    linarith
  have hcont : ContinuousOn φ (Ici 0) :=
    ((continuousOn_id.pow 2).div (continuousOn_id.add (continuousOn_const (c := (1 : ℝ))))
      fun x hx ↦ by dsimp only [Pi.add_apply, id_eq]; linarith [mem_Ici.mp hx]).congr
      fun _ _ ↦ by simp [φ]
  have htop : Tendsto φ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [id_eq, φ]
    exact (le_div_iff₀ (by linarith : 0 < x + 1)).mpr (by nlinarith)
  have hbij : BijOn φ (Ici 0) (Ici 0) := bijOn_of_continuousOn_strictMonoOn
    (fun x hx ↦ div_nonneg (sq_nonneg x) (by linarith [mem_Ici.mp hx])) (by simp [φ])
    hmono hcont htop
  have hc2 : ContDiffOn ℝ 2 φ (Ioi 0) :=
    ((contDiffOn_id.pow 2).fun_div (contDiffOn_id.add (contDiffOn_const (c := (1 : ℝ))))
      fun x hx ↦ by dsimp only [Pi.add_apply, id_eq]; linarith [mem_Ioi.mp hx]).congr
      fun _ _ ↦ by simp [φ]
  have hd1_eq : EqOn (deriv φ) (fun x ↦ (x ^ 2 + 2 * x) / (x + 1) ^ 2) (Ioi 0) := fun x hx ↦ by
    have hx1 : x + 1 ≠ 0 := by linarith [mem_Ioi.mp hx]
    have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
      ((hasDerivAt_id' x).fun_pow 2).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id' x).add_const 1
    refine (hd_num.fun_div hd_den hx1).deriv.trans ?_
    field_simp [hx1]; ring
  have hd2_eq : EqOn (deriv (deriv φ)) (fun x ↦ 2 / (x + 1) ^ 3) (Ioi 0) := fun x hx ↦ by
    rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) hd1_eq).deriv_eq]
    have hx1 : x + 1 ≠ 0 := by linarith [mem_Ioi.mp hx]
    have hd_num : HasDerivAt (fun t ↦ t ^ 2 + 2 * t) (2 * x + 2) x :=
      (((hasDerivAt_id' x).fun_pow 2).fun_add ((hasDerivAt_id' x).const_mul 2)).congr_deriv
        (by ring)
    have hd_den : HasDerivAt (fun t ↦ (t + 1) ^ 2) (2 * (x + 1)) x :=
      (((hasDerivAt_id' x).add_const 1).fun_pow 2).congr_deriv (by ring)
    rw [(hd_num.fun_div hd_den (pow_ne_zero 2 hx1)).deriv]
    dsimp only; field_simp [hx1]; ring
  refine isMatkowskiMinkowski_of_deriv2 hbij hmono hc2
    (fun x hx ↦ by
      rw [hd2_eq hx]; dsimp only
      exact div_pos zero_lt_two (pow_pos (by linarith [mem_Ioi.mp hx]) 3))
    fun x hx y hy ↦ ?_
  have hratio : ∀ z ∈ Ioi (0 : ℝ),
      deriv φ z / deriv (deriv φ) z = (z ^ 3 + 3 * z ^ 2 + 2 * z) / 2 := fun z hz ↦ by
    rw [hd1_eq hz, hd2_eq hz]; dsimp only
    field_simp [(by linarith [mem_Ioi.mp hz] : z + 1 ≠ 0)]; ring
  rw [hratio x hx, hratio y hy, hratio (x + y) (add_pos (mem_Ioi.mp hx) (mem_Ioi.mp hy))]
  nlinarith [mem_Ioi.mp hx, mem_Ioi.mp hy]

/-- The exponential-reciprocal generator `x ↦ if x ≤ 0 then 0 else x * Real.exp (-1 / x)`
belongs to `Real.IsMatkowskiMinkowski`. -/
theorem isMatkowskiMinkowski_mul_exp_neg_inv :
    IsMatkowskiMinkowski (fun x : ℝ ↦ if x ≤ 0 then 0 else x * Real.exp (-1 / x)) := by
  let φ : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else x * Real.exp (-1 / x)
  have hphi_pos_eq : ∀ {x : ℝ}, 0 < x → φ x = x * Real.exp (-1 / x) := fun hx ↦
    ite_eq_right (not_le.mpr hx)
  have hmono : StrictMonoOn φ (Ici 0) := fun x hx y _ hlt ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · rw [show φ 0 = 0 by simp [φ], hphi_pos_eq hlt]; exact mul_pos hlt (Real.exp_pos _)
    · rw [hphi_pos_eq hx_pos, hphi_pos_eq (hx_pos.trans hlt)]
      have hdiv : (-1 : ℝ) / x < (-1 : ℝ) / y := by
        rw [neg_div, neg_div, one_div, one_div, neg_lt_neg_iff]
        exact inv_strictAnti₀ hx_pos hlt
      exact mul_lt_mul' hlt.le (Real.exp_lt_exp.mpr hdiv) (Real.exp_pos _).le (hx_pos.trans hlt)
  have hcont : ContinuousOn φ (Ici 0) := fun x hx ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ]]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        continuous_id.continuousWithinAt.tendsto ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
        · simp [φ]
        · rw [hphi_pos_eq ht_pos]; positivity
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
        · simp [φ]
        · rw [hphi_pos_eq ht_pos]
          have hle1 : Real.exp (-1 / t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) ht_pos.le)
          simpa using mul_le_of_le_one_right ht_pos.le hle1
    · have hc : ContinuousAt (fun t : ℝ ↦ t * Real.exp (-1 / t)) x :=
        continuousAt_id.mul (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div continuousAt_id hx_pos.ne'))
      exact (hc.congr (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos)
        fun t ht ↦ (hphi_pos_eq ht).symm)).continuousWithinAt
  have htop : Tendsto φ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_mul_const (Real.exp_pos (-1)))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [hphi_pos_eq (zero_lt_one.trans_le hx)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by
        rw [div_eq_mul_inv, ← one_div]; linarith [div_le_self zero_le_one hx]))
      (zero_le_one.trans hx)
  have hbij : BijOn φ (Ici 0) (Ici 0) := bijOn_of_continuousOn_strictMonoOn (fun x hx ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos <;>
      [simp [φ]; (rw [hphi_pos_eq hx_pos]; positivity)]) (by simp [φ]) hmono hcont htop
  have hcongr_pos : EqOn φ (fun t : ℝ ↦ t * Real.exp (-1 / t)) (Ioi 0) := fun _ ht ↦
    hphi_pos_eq ht
  have hc2 : ContDiffOn ℝ 2 φ (Ioi 0) :=
    ((contDiffOn_id.mul (((contDiffOn_const (c := (-1 : ℝ))).div contDiffOn_id fun x hx ↦
      (mem_Ioi.mp hx).ne').exp)).congr fun x hx ↦ by simp [hphi_pos_eq hx])
  have hd_inv_fn : ∀ {x : ℝ}, x ≠ 0 → HasDerivAt (fun t : ℝ ↦ -1 / t) (x ^ 2)⁻¹ x := fun hx0 ↦
    ((hasDerivAt_inv hx0).neg.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp [neg_div, one_div])).congr_deriv (by simp)
  have hd1_eq : EqOn (deriv φ) (fun x ↦ (1 + x⁻¹) * Real.exp (-1 / x)) (Ioi 0) := fun x hx ↦ by
    rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) hcongr_pos).deriv_eq]
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    refine ((hasDerivAt_id' x).fun_mul (hd_inv_fn hx0).exp).deriv.trans ?_
    field_simp [hx0]
  have hd2_eq : EqOn (deriv (deriv φ)) (fun x ↦ x ^ (-3 : ℤ) * Real.exp (-1 / x)) (Ioi 0) :=
    fun x hx ↦ by
    rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) hd1_eq).deriv_eq]
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    have hd_part : HasDerivAt (fun t : ℝ ↦ 1 + t⁻¹) (-(x ^ 2)⁻¹) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_inv hx0)).congr_deriv (by ring)
    rw [(hd_part.fun_mul (hd_inv_fn hx0).exp).deriv]
    dsimp only; rw [show x ^ (-3 : ℤ) = (x ^ 3)⁻¹ by simp [zpow_neg]]
    field_simp [hx0]; ring
  refine isMatkowskiMinkowski_of_deriv2 hbij hmono hc2
    (fun x hx ↦ by
      rw [hd2_eq hx]; dsimp only
      exact mul_pos (zpow_pos (mem_Ioi.mp hx) _) (Real.exp_pos _))
    fun x hx y hy ↦ ?_
  have hratio : ∀ z ∈ Ioi (0 : ℝ), deriv φ z / deriv (deriv φ) z = z ^ 3 + z ^ 2 := fun z hz ↦ by
    rw [hd1_eq hz, hd2_eq hz]; dsimp only
    have hz3 : z ^ (-3 : ℤ) = (z ^ 3)⁻¹ := by simp [zpow_neg]
    rw [hz3]; field_simp [(mem_Ioi.mp hz).ne', (Real.exp_pos _).ne']
  rw [hratio x hx, hratio y hy, hratio (x + y) (add_pos (mem_Ioi.mp hx) (mem_Ioi.mp hy))]
  nlinarith [mem_Ioi.mp hx, mem_Ioi.mp hy]

/-! #### Integral-Exponential Generator Helpers -/

private lemma hasDerivAt_comp_off_countable_of_lipschitz
    {L ψ z z' : ℝ → ℝ} {m' M' K : ℝ} (hψ : Antitone ψ)
    (hLip : ∀ a ∈ Ioo m' M', ∀ b ∈ Ioo m' M', |L a - L b| ≤ K * |a - b|)
    (hL_deriv : ∀ s ∈ Ioo m' M', ContinuousAt ψ s → HasDerivAt L (ψ s) s)
    (hz_mem : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ Ioo m' M')
    (hz_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (z' t) t)
    (hz'_cont : ContinuousOn z' (Icc 0 1)) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo (0 : ℝ) 1 \ E, HasDerivAt (L ∘ z) (ψ (z t) * z' t) t := by
  let D : Set ℝ := {s | ¬ ContinuousAt ψ s}
  have hD : D.Countable := hψ.countable_not_continuousAt
  let S : Set (ℚ × ℚ) := {pq | (pq.1 : ℝ) < pq.2 ∧ InjOn z (Ioo (pq.1 : ℝ) pq.2)}
  let E : Set ℝ := ⋃ pq ∈ S, (Ioo (pq.1 : ℝ) pq.2 ∩ z ⁻¹' D)
  refine ⟨E, (Set.to_countable S).biUnion fun pq hpq ↦ ?_, fun t ht ↦ ?_⟩
  · exact (mapsTo_preimage z D).mono_left inter_subset_right |>.countable_of_injOn
      (hpq.2.mono inter_subset_left) hD
  · have ht_Icc := Ioo_subset_Icc_self ht.1
    by_cases hz'0 : z' t = 0
    · rw [hz'0, mul_zero, hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
      have h_mem_nhds : ∀ᶠ s in 𝓝[≠] t, z s ∈ Ioo m' M' := nhdsWithin_le_nhds
        ((hz_deriv t ht_Icc).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hz_mem t ht_Icc)))
      have h_zero : Tendsto (fun s ↦ K * ‖slope z t s‖) (𝓝[≠] t) (𝓝 0) := by
        have hsl := hasDerivAt_iff_tendsto_slope.mp (hz_deriv t ht_Icc)
        rw [hz'0] at hsl
        simpa using tendsto_const_nhds.mul hsl.norm
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_zero
      filter_upwards [h_mem_nhds, self_mem_nhdsWithin] with s hs_mem (hs_ne : s ≠ t)
      simp only [sub_zero, Real.norm_eq_abs, slope_def_field, Function.comp_apply, abs_div]
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (abs_pos.mpr (sub_ne_zero.mpr hs_ne))]
      exact hLip (z s) hs_mem (z t) (hz_mem t ht_Icc)
    · have hz'_contAt : ContinuousAt z' t := hz'_cont.continuousAt (Icc_mem_nhds ht.1.1 ht.1.2)
      have h_sign : ∀ᶠ s in 𝓝 t,
          s ∈ Ioo (0 : ℝ) 1 ∧ (0 < z' t → 0 < z' s) ∧ (z' t < 0 → z' s < 0) := by
        refine Filter.Eventually.and (isOpen_Ioo.mem_nhds ht.1) ?_
        rcases lt_or_gt_of_ne hz'0 with hneg | hpos
        · filter_upwards [hz'_contAt.eventually_lt continuousAt_const hneg] with s hs
          exact ⟨fun h ↦ absurd hneg (not_lt.mpr h.le), fun _ ↦ hs⟩
        · filter_upwards [continuousAt_const.eventually_lt hz'_contAt hpos] with s hs
          exact ⟨fun _ ↦ hs, fun h ↦ absurd hpos (not_lt.mpr h.le)⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp h_sign
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self t hδ_pos)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ_pos)
      have hpq_sub : Ioo (p : ℝ) q ⊆ Ioo 0 1 := fun s hs ↦
        (hδ (Metric.mem_ball.mpr (abs_lt.mpr ⟨by linarith [hs.1, hp1], by linarith [hs.2, hq2]⟩))).1
      have hpq_inj : InjOn z (Ioo (p : ℝ) q) := by
        rcases lt_or_gt_of_ne hz'0 with hneg | hpos
        · refine (strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo (p : ℝ) q)
            (fun s hs ↦
              (hz_deriv s (Ioo_subset_Icc_self (hpq_sub hs))).continuousAt.continuousWithinAt)
            (by rw [interior_Ioo]; exact fun s hs ↦
              (hz_deriv s (Ioo_subset_Icc_self (hpq_sub hs))).hasDerivWithinAt)
            (by rw [interior_Ioo]; exact fun s hs ↦
              (hδ (Metric.mem_ball.mpr (abs_lt.mpr
                ⟨by linarith [hs.1, hp1], by linarith [hs.2, hq2]⟩))).2.2 hneg)).injOn
        · refine (strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo (p : ℝ) q)
            (fun s hs ↦
              (hz_deriv s (Ioo_subset_Icc_self (hpq_sub hs))).continuousAt.continuousWithinAt)
            (by rw [interior_Ioo]; exact fun s hs ↦
              (hz_deriv s (Ioo_subset_Icc_self (hpq_sub hs))).hasDerivWithinAt)
            (by rw [interior_Ioo]; exact fun s hs ↦
              (hδ (Metric.mem_ball.mpr (abs_lt.mpr
                ⟨by linarith [hs.1, hp1], by linarith [hs.2, hq2]⟩))).2.1 hpos)).injOn
      have hz_cont_psi : ContinuousAt ψ (z t) := not_not.mp fun hmem ↦
        ht.2 (mem_biUnion (⟨hp2.trans hq1, hpq_inj⟩ : (p, q) ∈ S) ⟨⟨hp2, hq1⟩, hmem⟩)
      exact (hL_deriv (z t) (hz_mem t ht_Icc) hz_cont_psi).comp t (hz_deriv t ht_Icc)

private lemma ennreal_inv_superadditive_ineq {α β : ℝ} {a b c : ℝ≥0∞}
    (ha : 0 < a) (hb : 0 < b) (habc : a + b ≤ c) :
    (α + β) ^ 2 * c⁻¹.toReal - α ^ 2 * a⁻¹.toReal - β ^ 2 * b⁻¹.toReal ≤ 0 := by
  by_cases hc : c = ⊤
  · simp only [hc, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, zero_sub]
    linarith [mul_nonneg (sq_nonneg α) (ENNReal.toReal_nonneg (a := a⁻¹)),
      mul_nonneg (sq_nonneg β) (ENNReal.toReal_nonneg (a := b⁻¹))]
  · have hc_lt : a + b < ⊤ := habc.trans_lt (lt_top_iff_ne_top.mpr hc)
    have ha_ne : a ≠ ⊤ := (lt_of_le_of_lt le_self_add hc_lt).ne
    have hb_ne : b ≠ ⊤ := (lt_of_le_of_lt le_add_self hc_lt).ne
    have hABC : a.toReal + b.toReal ≤ c.toReal := by
      rw [← ENNReal.toReal_add ha_ne hb_ne]; exact ENNReal.toReal_mono hc habc
    have hineq := superadditive_titu_ineq (α := α) (β := β)
      (ENNReal.toReal_pos ha.ne' ha_ne) (ENNReal.toReal_pos hb.ne' hb_ne) hABC
    rwa [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv, ← div_eq_mul_inv,
      ← div_eq_mul_inv, ← div_eq_mul_inv]

private lemma exp_integral_antitone {invϕ : ℝ → ℝ} (hinvϕ_anti : AntitoneOn invϕ (Ioi 0))
    {x₀ z₁ z₂ : ℝ} (hx₀ : 0 < x₀) (hz₁ : 0 < z₁) (hzz : z₁ ≤ z₂) :
    Real.exp (∫ s in (0 : ℝ)..x₀, invϕ (z₂ + s)) ≤
      Real.exp (∫ s in (0 : ℝ)..x₀, invϕ (z₁ + s)) := by
  apply Real.exp_le_exp.mpr
  refine intervalIntegral.integral_mono_on hx₀.le ?_ ?_ fun s hs ↦
    hinvϕ_anti (mem_Ioi.mpr (by linarith [hs.1, hz₁]))
      (mem_Ioi.mpr (by linarith [hs.1, hz₁, hzz])) (by linarith)
  · refine AntitoneOn.intervalIntegrable fun s₁ hs₁ s₂ hs₂ hss ↦ ?_
    rw [uIcc_of_le hx₀.le] at hs₁ hs₂
    exact hinvϕ_anti (mem_Ioi.mpr (by linarith [hs₁.1, hz₁, hzz]))
      (mem_Ioi.mpr (by linarith [hs₂.1, hz₁, hzz])) (by linarith)
  · refine AntitoneOn.intervalIntegrable fun s₁ hs₁ s₂ hs₂ hss ↦ ?_
    rw [uIcc_of_le hx₀.le] at hs₁ hs₂
    exact hinvϕ_anti (mem_Ioi.mpr (by linarith [hs₁.1, hz₁]))
      (mem_Ioi.mpr (by linarith [hs₂.1, hz₁])) (by linarith)

private lemma mem_Icc_min_max_affine_combo {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * a + t * b ∈ Icc (min a b) (max a b) := by
  refine ⟨?_, ?_⟩
  · rcases le_total a b with hle | hle
    · simp only [min_eq_left hle]; nlinarith [ht.1, ht.2]
    · simp only [min_eq_right hle]; nlinarith [ht.1, ht.2]
  · rcases le_total a b with hle | hle
    · simp only [max_eq_right hle]; nlinarith [ht.1, ht.2]
    · simp only [max_eq_left hle]; nlinarith [ht.1, ht.2]

private lemma antitoneOn_inv_toReal_of_superadditive {ϕ : ℝ → ℝ≥0∞}
    (hϕ_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < ϕ u)
    (hϕ_super : ∀ u ∈ Ioi (0 : ℝ), ∀ v ∈ Ioi (0 : ℝ), ϕ u + ϕ v ≤ ϕ (u + v)) :
    AntitoneOn (fun u ↦ (ϕ u)⁻¹.toReal) (Ioi 0) := by
  have hϕ_mono : MonotoneOn ϕ (Ioi 0) := fun u hu v _ huv ↦ by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · rfl
    · calc
        ϕ u ≤ ϕ u + ϕ (v - u) := le_self_add
        _ ≤ ϕ (u + (v - u)) := hϕ_super u hu (v - u) (sub_pos.mpr hlt)
        _ = ϕ v := by congr 1; ring
  exact fun u hu v hv huv ↦
    ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (hϕ_pos u hu).ne')
      (ENNReal.inv_le_inv' (hϕ_mono hu hv huv))

private lemma integralExpInv_regularity {t₀ : ℝ} (ht₀ : 0 < t₀)
    {invϕ : ℝ → ℝ} (hinvϕ_nonneg : ∀ u, 0 ≤ invϕ u) (hinvϕ_anti : AntitoneOn invϕ (Ioi 0)) :
    let L : ℝ → ℝ := fun t ↦ ∫ u in t₀..t, invϕ u
    let g : ℝ → ℝ := fun t ↦ Real.exp (L t)
    let φ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
    ContinuousOn g (Ioi 0) ∧ MonotoneOn g (Ioi 0) ∧
      BijOn φ (Ici 0) (Ici 0) ∧ StrictMonoOn φ (Ici 0) ∧
      (∀ z ∈ Ioi (0 : ℝ), HasDerivAt φ (g z) z) := by
  intro L g φ
  have hinvϕ_int : ∀ {a b : ℝ}, 0 < a → 0 < b → IntervalIntegrable invϕ volume a b := fun ha hb ↦
    AntitoneOn.intervalIntegrable
      (hinvϕ_anti.mono fun _ hz ↦ mem_Ioi.mpr (lt_of_lt_of_le (lt_min ha hb) hz.1))
  have hL_cont : ContinuousOn L (Ioi 0) := fun t ht ↦ by
    have ht' : 0 < t := mem_Ioi.mp ht
    let a := min t₀ t / 2; let b := max t₀ t + 1
    have ha : 0 < a := div_pos (lt_min ht₀ ht') zero_lt_two
    have hb : 0 < b := add_pos_of_nonneg_of_pos (le_trans ht₀.le (le_max_left _ _)) zero_lt_one
    have hab : a ≤ b := by dsimp only [a, b]; linarith [min_le_left t₀ t, le_max_left t₀ t]
    have ht₀_mem : t₀ ∈ uIcc a b := by
      rw [uIcc_of_le hab]
      exact ⟨by dsimp only [a]; linarith [min_le_left t₀ t, ha],
        by dsimp only [b]; linarith [le_max_left t₀ t]⟩
    have ht_nhds : uIcc a b ∈ 𝓝 t := by
      rw [uIcc_of_le hab]
      exact Icc_mem_nhds (by dsimp only [a]; linarith [min_le_right t₀ t, ha])
        (by dsimp only [b]; linarith [le_max_right t₀ t])
    exact (((intervalIntegral.continuousOn_primitive_interval' (hinvϕ_int ha hb)
      ht₀_mem) t (mem_of_mem_nhds ht_nhds)).continuousAt ht_nhds).continuousWithinAt
  have hg_cont : ContinuousOn g (Ioi 0) := hL_cont.rexp
  have hg_pos : ∀ t, 0 < g t := fun _ ↦ Real.exp_pos _
  have hg_mono : MonotoneOn g (Ioi 0) := fun a ha b hb hab ↦ Real.exp_le_exp.mpr (by
    have hdiff : L b - L a = ∫ u in a..b, invϕ u :=
      intervalIntegral.integral_interval_sub_left
        (hinvϕ_int ht₀ (mem_Ioi.mp hb)) (hinvϕ_int ht₀ (mem_Ioi.mp ha))
    have hnn : 0 ≤ ∫ u in a..b, invϕ u :=
      intervalIntegral.integral_nonneg hab fun u _ ↦ hinvϕ_nonneg u
    linarith)
  have hg_int : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable g volume 0 x := fun x hx ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    refine (integrableOn_const (C := g (max x t₀)) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hg_cont.aestronglyMeasurable measurableSet_Ioi).mono_measure
        (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (hg_pos t)]
    exact hg_mono (mem_Ioi.mpr ht.1) (mem_Ioi.mpr (lt_of_lt_of_le ht₀ (le_max_right x t₀)))
      (ht.2.trans (le_max_left x t₀))
  have hmono : StrictMonoOn φ (Ici 0) := fun x hx y hy hlt ↦ by
    have hsub : φ y - φ x = ∫ t in x..y, g t :=
      intervalIntegral.integral_interval_sub_left (hg_int y hy) (hg_int x hx)
    let m : ℝ := (x + y) / 2
    have hxm : x ≤ m := by dsimp only [m]; linarith
    have hmy : m ≤ y := by dsimp only [m]; linarith
    have h_int_xy := (hg_int y hy).mono_set
      (uIcc_subset_uIcc (mem_uIcc_of_le (mem_Ici.mp hx) hlt.le) right_mem_uIcc)
    have h_int_xm := h_int_xy.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hxm hmy))
    have h_int_my := h_int_xy.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hxm hmy) right_mem_uIcc)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h_int_xm h_int_my
    have h1 : 0 ≤ ∫ t in x..m, g t := intervalIntegral.integral_nonneg hxm fun t _ ↦ (hg_pos t).le
    have h2 : (y - m) * g m ≤ ∫ t in m..y, g t := by
      rw [← show ∫ _ in m..y, g m = (y - m) * g m by simp [smul_eq_mul]]
      have hm_pos : 0 < m := by dsimp only [m]; linarith [mem_Ici.mp hx, hlt]
      exact intervalIntegral.integral_mono_on hmy intervalIntegrable_const h_int_my fun t ht ↦
        hg_mono (mem_Ioi.mpr hm_pos) (mem_Ioi.mpr (hm_pos.trans_le ht.1)) ht.1
    nlinarith [hg_pos m, show 0 < y - m by dsimp only [m]; linarith]
  have hcont : ContinuousOn φ (Ici 0) := fun x hx ↦ by
    let B : ℝ := x + 1
    have hB : 0 < B := by dsimp only [B]; linarith [mem_Ici.mp hx]
    have hxB : x < B := by dsimp only [B]; linarith
    have hc := intervalIntegral.continuousOn_primitive_interval' (hg_int B hB.le) left_mem_uIcc
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · exact (hc 0 left_mem_uIcc).mono_of_mem_nhdsWithin (by
        rw [uIcc_of_le hB.le]
        exact mem_nhdsWithin.mpr ⟨Iio B, isOpen_Iio, hB, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩)
    · exact (hc x (by rw [uIcc_of_le hB.le]; exact ⟨hx, hxB.le⟩)).mono_of_mem_nhdsWithin (by
        rw [uIcc_of_le hB.le]
        exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hx_pos hxB))
  have htop : Tendsto φ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_add (tendsto_const_nhds (x := -t₀)))
    filter_upwards [eventually_ge_atTop t₀] with x hx
    have hsub : φ x - φ t₀ = ∫ t in t₀..x, g t :=
      intervalIntegral.integral_interval_sub_left (hg_int x (ht₀.le.trans hx)) (hg_int t₀ ht₀.le)
    have hge : x - t₀ ≤ ∫ t in t₀..x, g t := by
      rw [← show (∫ _ in t₀..x, (1 : ℝ)) = x - t₀ by simp]
      refine intervalIntegral.integral_mono_on hx intervalIntegrable_const
        ((hg_int x (ht₀.le.trans hx)).mono_set
          (uIcc_subset_uIcc (mem_uIcc_of_le ht₀.le hx) right_mem_uIcc))
        fun t ht ↦ by
          simpa [g, L] using
            hg_mono (mem_Ioi.mpr ht₀) (mem_Ioi.mpr (lt_of_lt_of_le ht₀ ht.1)) ht.1
    change x + (-t₀) ≤ φ x
    have hφt₀ : 0 ≤ φ t₀ :=
      intervalIntegral.integral_nonneg (μ := volume) ht₀.le fun t _ ↦ (hg_pos t).le
    linarith
  have hbij : BijOn φ (Ici 0) (Ici 0) := bijOn_of_continuousOn_strictMonoOn
    (fun x hx ↦ intervalIntegral.integral_nonneg hx fun t _ ↦ (hg_pos t).le)
    (by simp [φ]) hmono hcont htop
  have hφ_deriv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt φ (g z) z := fun z hz ↦ by
    have hsm : StronglyMeasurableAtFilter g (𝓝 z) volume :=
      ⟨Ioi 0, Ioi_mem_nhds hz, hg_cont.aestronglyMeasurable measurableSet_Ioi⟩
    exact intervalIntegral.integral_hasDerivAt_right (hg_int z (mem_Ioi.mp hz).le) hsm
      (hg_cont.continuousAt (Ioi_mem_nhds hz))
  exact ⟨hg_cont, hg_mono, hbij, hmono, hφ_deriv⟩

private lemma antitoneOn_integralExpInv_deriv_axis {t₀ c : ℝ} (ht₀ : 0 < t₀) (hc : 0 < c)
    {invϕ : ℝ → ℝ} (hinvϕ_anti : AntitoneOn invϕ (Ioi 0))
    {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0)) (hmono : StrictMonoOn φ (Ici 0))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b - a ≠ 0) :
    let g : ℝ → ℝ := fun t ↦ Real.exp (∫ u in t₀..t, invϕ u)
    let z : ℝ → ℝ := fun t ↦ invNonneg φ ((1 - t) * a + t * b)
    AntitoneOn (fun t ↦ g (c + z t) * ((b - a) / g (z t))) (Ioo 0 1) := by
  intro g z
  have hinvϕ_int : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → 0 < r₂ → IntervalIntegrable invϕ volume r₁ r₂ :=
    fun hr₁ hr₂ ↦ AntitoneOn.intervalIntegrable
      (hinvϕ_anti.mono fun _ hw ↦ mem_Ioi.mpr (lt_of_lt_of_le (lt_min hr₁ hr₂) hw.1))
  have hw_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (1 - t) * a + t * b :=
    fun _ ht ↦ affine_combo_pos_of_pos ha hb ht
  have hz_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < z t :=
    fun t ht ↦ invNonneg_pos_of_pos hbij hmono (hw_pos t ht)
  have h_eq : ∀ r ∈ Icc (0 : ℝ) 1,
      g (c + z r) * ((b - a) / g (z r)) = (b - a) * Real.exp (∫ s in (0 : ℝ)..c, invϕ (z r + s)) :=
    fun r hr ↦ by
    have hsub : (∫ u in t₀..(c + z r), invϕ u) - (∫ u in t₀..(z r), invϕ u) =
        ∫ s in (z r)..(c + z r), invϕ s :=
      intervalIntegral.integral_interval_sub_left
        (hinvϕ_int ht₀ (add_pos hc (hz_pos r hr))) (hinvϕ_int ht₀ (hz_pos r hr))
    have hshift : ∫ s in (z r)..(c + z r), invϕ s = ∫ s in (0 : ℝ)..c, invϕ (z r + s) := by
      rw [add_comm c (z r),
        intervalIntegral.integral_comp_add_left invϕ (z r) (a := (0 : ℝ)) (b := c), add_zero]
    rw [mul_div_assoc', mul_comm (g (c + z r)) (b - a), mul_div_assoc, ← Real.exp_sub, hsub, hshift]
  intro s hs t ht hst
  dsimp only
  rw [h_eq s (Ioo_subset_Icc_self hs), h_eq t (Ioo_subset_Icc_self ht)]
  rcases lt_or_gt_of_ne hab with hneg | hpos
  · exact mul_le_mul_of_nonpos_left
      (exp_integral_antitone hinvϕ_anti hc (hz_pos t (Ioo_subset_Icc_self ht))
        ((invNonneg_le_invNonneg_iff hbij hmono (hw_pos t (Ioo_subset_Icc_self ht)).le
          (hw_pos s (Ioo_subset_Icc_self hs)).le).mpr (by nlinarith [hst, hneg]))) hneg.le
  · exact mul_le_mul_of_nonneg_left
      (exp_integral_antitone hinvϕ_anti hc (hz_pos s (Ioo_subset_Icc_self hs))
        ((invNonneg_le_invNonneg_iff hbij hmono (hw_pos s (Ioo_subset_Icc_self hs)).le
          (hw_pos t (Ioo_subset_Icc_self ht)).le).mpr (by nlinarith [hst, hpos]))) hpos.le

private lemma antitoneOn_integralExpInv_deriv_generic {t₀ : ℝ} (ht₀ : 0 < t₀)
    {ϕ : ℝ → ℝ≥0∞} (hϕ_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < ϕ u)
    (hϕ_super : ∀ u ∈ Ioi (0 : ℝ), ∀ v ∈ Ioi (0 : ℝ), ϕ u + ϕ v ≤ ϕ (u + v))
    {p q : ℝ × ℝ} (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))
    (hinvϕ_anti : AntitoneOn (fun u ↦ (ϕ u)⁻¹.toReal) (Ioi 0))
    (hg_cont : ContinuousOn (fun t ↦ Real.exp (∫ u in t₀..t, (ϕ u)⁻¹.toReal)) (Ioi 0))
    (hg_mono : MonotoneOn (fun t ↦ Real.exp (∫ u in t₀..t, (ϕ u)⁻¹.toReal)) (Ioi 0))
    (hbij : BijOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Real.exp (∫ u in t₀..t, (ϕ u)⁻¹.toReal))
      (Ici 0) (Ici 0))
    (hmono : StrictMonoOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Real.exp (∫ u in t₀..t, (ϕ u)⁻¹.toReal))
      (Ici 0))
    (hφ_deriv : ∀ z ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, Real.exp (∫ u in t₀..t, (ϕ u)⁻¹.toReal))
        (Real.exp (∫ u in t₀..z, (ϕ u)⁻¹.toReal)) z) :
    let invϕ : ℝ → ℝ := fun u ↦ (ϕ u)⁻¹.toReal
    let g : ℝ → ℝ := fun t ↦ Real.exp (∫ u in t₀..t, invϕ u)
    let φ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
    let x : ℝ → ℝ := fun t ↦ invNonneg φ ((1 - t) * p.1 + t * q.1)
    let y : ℝ → ℝ := fun t ↦ invNonneg φ ((1 - t) * p.2 + t * q.2)
    AntitoneOn (fun t ↦ g (x t + y t) * ((q.1 - p.1) / g (x t) + (q.2 - p.2) / g (y t)))
      (Ioo 0 1) := by
  intro invϕ g φ x y
  let du : ℝ := q.1 - p.1; let dv : ℝ := q.2 - p.2
  let L : ℝ → ℝ := fun t ↦ ∫ w in t₀..t, invϕ w
  let α : ℝ → ℝ := fun t ↦ du / g (x t)
  let β : ℝ → ℝ := fun t ↦ dv / g (y t)
  let h' : ℝ → ℝ := fun t ↦ g (x t + y t) * (α t + β t)
  have hinvϕ_nonneg : ∀ w, 0 ≤ invϕ w := fun _ ↦ ENNReal.toReal_nonneg
  have hg_pos : ∀ t, 0 < g t := fun _ ↦ Real.exp_pos _
  have hinvϕ_int : ∀ {a b : ℝ}, 0 < a → 0 < b → IntervalIntegrable invϕ volume a b := fun ha hb ↦
    AntitoneOn.intervalIntegrable
      (hinvϕ_anti.mono fun _ hz ↦ mem_Ioi.mpr (lt_of_lt_of_le (lt_min ha hb) hz.1))
  have hx_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < x t := fun _ ht ↦
    invNonneg_affine_pos hbij hmono hp.1 hq.1 ht
  have hy_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < y t := fun _ ht ↦
    invNonneg_affine_pos hbij hmono hp.2 hq.2 ht
  have hx_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (α t) t := fun t ht ↦
    hasDerivAt_invNonneg_affine hbij hmono hp.1 hq.1 ht (hφ_deriv _ (hx_pos t ht)) (hg_pos _).ne'
  have hy_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (β t) t := fun t ht ↦
    hasDerivAt_invNonneg_affine hbij hmono hp.2 hq.2 ht (hφ_deriv _ (hy_pos t ht)) (hg_pos _).ne'
  have hx_cont : ContinuousOn x (Icc 0 1) := fun t ht ↦
    (hx_deriv t ht).continuousAt.continuousWithinAt
  have hy_cont : ContinuousOn y (Icc 0 1) := fun t ht ↦
    (hy_deriv t ht).continuousAt.continuousWithinAt
  have hg_xy_cont : ContinuousOn (fun t ↦ g (x t + y t)) (Icc 0 1) :=
    hg_cont.comp (hx_cont.add hy_cont) fun t ht ↦ add_pos (hx_pos t ht) (hy_pos t ht)
  have hα_cont : ContinuousOn α (Icc 0 1) :=
    continuousOn_const.div (hg_cont.comp hx_cont fun t ht ↦ hx_pos t ht) fun _ _ ↦ (hg_pos _).ne'
  have hβ_cont : ContinuousOn β (Icc 0 1) :=
    continuousOn_const.div (hg_cont.comp hy_cont fun t ht ↦ hy_pos t ht) fun _ _ ↦ (hg_pos _).ne'
  have h'_cont : ContinuousOn h' (Icc (0 : ℝ) 1) := hg_xy_cont.mul (hα_cont.add hβ_cont)
  -- Step 1: Trap `x`, `y`, `x + y` in a compact positive interval `[m, M] ⊂ (m', M')`.
  let m : ℝ := min (invNonneg φ (min p.1 q.1)) (invNonneg φ (min p.2 q.2))
  let M : ℝ := invNonneg φ (max p.1 q.1) + invNonneg φ (max p.2 q.2)
  have hm_pos : 0 < m := lt_min (invNonneg_pos_of_pos hbij hmono (lt_min hp.1 hq.1))
    (invNonneg_pos_of_pos hbij hmono (lt_min hp.2 hq.2))
  have hx_range : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Icc m M := fun _ ht ↦ by
    have hmem := mem_Icc_min_max_affine_combo (a := p.1) (b := q.1) ht
    have hup := affine_combo_pos_of_pos hp.1 hq.1 ht
    exact ⟨(min_le_left _ _).trans ((invNonneg_le_invNonneg_iff hbij hmono
      (lt_min hp.1 hq.1).le hup.le).mpr hmem.1),
      ((invNonneg_le_invNonneg_iff hbij hmono hup.le
        (le_trans hp.1.le (le_max_left _ _))).mpr hmem.2).trans
        (le_add_of_nonneg_right (invNonneg_nonneg hbij _))⟩
  have hy_range : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ Icc m M := fun _ ht ↦ by
    have hmem := mem_Icc_min_max_affine_combo (a := p.2) (b := q.2) ht
    have hvp := affine_combo_pos_of_pos hp.2 hq.2 ht
    exact ⟨(min_le_right _ _).trans ((invNonneg_le_invNonneg_iff hbij hmono
      (lt_min hp.2 hq.2).le hvp.le).mpr hmem.1),
      ((invNonneg_le_invNonneg_iff hbij hmono hvp.le
        (le_trans hp.2.le (le_max_left _ _))).mpr hmem.2).trans
        (le_add_of_nonneg_left (invNonneg_nonneg hbij _))⟩
  have hxy_range : ∀ t ∈ Icc (0 : ℝ) 1, x t + y t ∈ Icc m M := fun t ht ↦ by
    have hmem1 := mem_Icc_min_max_affine_combo (a := p.1) (b := q.1) ht
    have hmem2 := mem_Icc_min_max_affine_combo (a := p.2) (b := q.2) ht
    exact ⟨by linarith [(hx_range t ht).1, (hy_range t ht).1], add_le_add
      ((invNonneg_le_invNonneg_iff hbij hmono (affine_combo_pos_of_pos hp.1 hq.1 ht).le
        (le_trans hp.1.le (le_max_left _ _))).mpr hmem1.2)
      ((invNonneg_le_invNonneg_iff hbij hmono (affine_combo_pos_of_pos hp.2 hq.2 ht).le
        (le_trans hp.2.le (le_max_left _ _))).mpr hmem2.2)⟩
  let m' : ℝ := m / 2; let M' : ℝ := M + 1
  have hm'_pos : 0 < m' := half_pos hm_pos
  have hIcc_Ioo : ∀ z ∈ Icc m M, z ∈ Ioo m' M' := fun z hz ↦
    ⟨by dsimp only [m']; linarith [hz.1, hm_pos], by dsimp only [M']; linarith [hz.2]⟩
  -- Step 2: Since `invϕ` is antitone and locally bounded, its antiderivative `L` is locally
  -- Lipschitz on `(m', M')`; differentiate `L ∘ x`, `L ∘ y`, `L ∘ (x + y)` off a countable set.
  let ψ₀ : ℝ → ℝ := fun s ↦ invϕ (max s m')
  have hψ₀_anti : Antitone ψ₀ := fun _ _ hss ↦ hinvϕ_anti
    (mem_Ioi.mpr (lt_of_lt_of_le hm'_pos (le_max_right _ _)))
    (mem_Ioi.mpr (lt_of_lt_of_le hm'_pos (le_max_right _ _))) (max_le_max hss le_rfl)
  have hψ₀_eq : ∀ {s : ℝ}, m' ≤ s → ψ₀ s = invϕ s := fun hs ↦ by simp only [ψ₀, max_eq_left hs]
  have hLip : ∀ a ∈ Ioo m' M', ∀ b ∈ Ioo m' M', |L a - L b| ≤ invϕ m' * |a - b| :=
    fun a ha b hb ↦ by
    have hdiff : L a - L b = ∫ w in b..a, invϕ w :=
      intervalIntegral.integral_interval_sub_left
        (hinvϕ_int ht₀ (hm'_pos.trans ha.1)) (hinvϕ_int ht₀ (hm'_pos.trans hb.1))
    rw [hdiff, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun w hw ↦ ?_
    have hw_mem : min b a ≤ w := by
      rcases mem_uIcc.mp (uIoc_subset_uIcc hw) with ⟨hbw, _⟩ | ⟨haw, _⟩
      · exact min_le_of_left_le hbw
      · exact min_le_of_right_le haw
    have hm'_le : m' ≤ w := (le_min hb.1.le ha.1.le).trans hw_mem
    rw [Real.norm_eq_abs, abs_of_nonneg (hinvϕ_nonneg w)]
    exact hinvϕ_anti (mem_Ioi.mpr hm'_pos) (mem_Ioi.mpr (hm'_pos.trans_le hm'_le)) hm'_le
  have hL_deriv : ∀ s ∈ Ioo m' M', ContinuousAt ψ₀ s → HasDerivAt L (ψ₀ s) s :=
    fun s hs hcont_s ↦ by
    have hL_ev : L =ᶠ[𝓝 s] fun z ↦ L m' + ∫ w in m'..z, ψ₀ w := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with z hz
      have hsub : L z - L m' = ∫ w in m'..z, invϕ w :=
        intervalIntegral.integral_interval_sub_left
          (hinvϕ_int ht₀ (hm'_pos.trans hz.1)) (hinvϕ_int ht₀ hm'_pos)
      have hint_eq : ∫ w in m'..z, invϕ w = ∫ w in m'..z, ψ₀ w :=
        intervalIntegral.integral_congr fun w hw ↦ by
          rw [uIcc_of_le hz.1.le] at hw; exact (hψ₀_eq hw.1).symm
      linarith [hsub, hint_eq]
    exact ((intervalIntegral.integral_hasDerivAt_right hψ₀_anti.intervalIntegrable
      hψ₀_anti.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hcont_s).const_add
      (L m')).congr_of_eventuallyEq hL_ev
  obtain ⟨Ex, hEx_c, hLx⟩ := hasDerivAt_comp_off_countable_of_lipschitz
    hψ₀_anti hLip hL_deriv (fun t ht ↦ hIcc_Ioo _ (hx_range t ht)) hx_deriv hα_cont
  obtain ⟨Ey, hEy_c, hLy⟩ := hasDerivAt_comp_off_countable_of_lipschitz
    hψ₀_anti hLip hL_deriv (fun t ht ↦ hIcc_Ioo _ (hy_range t ht)) hy_deriv hβ_cont
  obtain ⟨Exy, hExy_c, hLxy⟩ := hasDerivAt_comp_off_countable_of_lipschitz
    hψ₀_anti hLip hL_deriv (fun t ht ↦ hIcc_Ioo _ (hxy_range t ht))
    (fun t ht ↦ (hx_deriv t ht).fun_add (hy_deriv t ht)) (hα_cont.add hβ_cont)
  let E : Set ℝ := Ex ∪ Ey ∪ Exy
  have hE_count : E.Countable := (hEx_c.union hEy_c).union hExy_c
  let h'' : ℝ → ℝ := fun t ↦ g (x t + y t) *
    ((α t + β t) ^ 2 * invϕ (x t + y t) - (α t) ^ 2 * invϕ (x t) - (β t) ^ 2 * invϕ (y t))
  have hh'_deriv : ∀ t ∈ Ioo (0 : ℝ) 1 \ E, HasDerivAt h' (h'' t) t := fun t ht ↦ by
    have ht_Icc := Ioo_subset_Icc_self ht.1
    have hdx := (hLx t ⟨ht.1, fun h ↦ ht.2 (Or.inl (Or.inl h))⟩).exp
    have hdy := (hLy t ⟨ht.1, fun h ↦ ht.2 (Or.inl (Or.inr h))⟩).exp
    have hdxy := (hLxy t ⟨ht.1, fun h ↦ ht.2 (Or.inr h)⟩).exp
    rw [hψ₀_eq (hIcc_Ioo _ (hx_range t ht_Icc)).1.le] at hdx
    rw [hψ₀_eq (hIcc_Ioo _ (hy_range t ht_Icc)).1.le] at hdy
    rw [hψ₀_eq (hIcc_Ioo _ (hxy_range t ht_Icc)).1.le] at hdxy
    have hd_α : HasDerivAt α (-du * (invϕ (x t) * α t) / g (x t)) t :=
      ((hasDerivAt_const t du).fun_div hdx (hg_pos (x t)).ne').congr_deriv (by
        dsimp only [Function.comp_apply, g]; field_simp [(hg_pos (x t)).ne']; ring)
    have hd_β : HasDerivAt β (-dv * (invϕ (y t) * β t) / g (y t)) t :=
      ((hasDerivAt_const t dv).fun_div hdy (hg_pos (y t)).ne').congr_deriv (by
        dsimp only [Function.comp_apply, g]; field_simp [(hg_pos (y t)).ne']; ring)
    refine (hdxy.fun_mul (hd_α.fun_add hd_β)).congr_deriv ?_
    have hdu_eq : du = α t * g (x t) := (div_mul_cancel₀ du (hg_pos (x t)).ne').symm
    have hdv_eq : dv = β t * g (y t) := (div_mul_cancel₀ dv (hg_pos (y t)).ne').symm
    rw [hdu_eq, hdv_eq]
    dsimp only [h'', Function.comp_apply, g]
    field_simp [(hg_pos (x t)).ne', (hg_pos (y t)).ne']; ring
  -- Step 3: Establish `h'' ≤ 0` off `E` and integrability of `h''`, then apply countable FTC.
  have hh''_nonpos : ∀ t ∈ Ioo (0 : ℝ) 1 \ E, h'' t ≤ 0 := fun t ht ↦
    mul_nonpos_of_nonneg_of_nonpos (hg_pos _).le (ennreal_inv_superadditive_ineq
      (hϕ_pos _ (hx_pos t (Ioo_subset_Icc_self ht.1)))
      (hϕ_pos _ (hy_pos t (Ioo_subset_Icc_self ht.1)))
      (hϕ_super _ (hx_pos t (Ioo_subset_Icc_self ht.1)) _
        (hy_pos t (Ioo_subset_Icc_self ht.1))))
  have hh''_int : IntervalIntegrable h'' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h_inv_meas : ∀ {z : ℝ → ℝ}, (∀ t ∈ Icc (0 : ℝ) 1, z t ∈ Icc m M) →
        ContinuousOn z (Icc 0 1) →
        AEStronglyMeasurable (fun t ↦ invϕ (z t)) (volume.restrict (Ioc 0 1)) :=
      fun hz_rng hz_cont ↦
      (hψ₀_anti.measurable.comp (hz_cont.measurable_piecewise
        (continuousOn_const (c := m)) measurableSet_Icc)).aestronglyMeasurable.congr (by
          rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
          exact Eventually.of_forall fun t ht ↦ by
            have ht_c := Ioc_subset_Icc_self ht
            rw [Function.comp_apply, Set.piecewise, ite_eq_left ht_c]
            exact hψ₀_eq (hIcc_Ioo _ (hz_rng t ht_c)).1.le)
    have hae_h'' : AEStronglyMeasurable h'' (volume.restrict (Ioc 0 1)) := by
      have hae_gxy : AEStronglyMeasurable (fun t ↦ g (x t + y t)) (volume.restrict (Ioc 0 1)) :=
        (hg_xy_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hae_α : AEStronglyMeasurable α (volume.restrict (Ioc 0 1)) :=
        (hα_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hae_β : AEStronglyMeasurable β (volume.restrict (Ioc 0 1)) :=
        (hβ_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact hae_gxy.mul (((((hae_α.add hae_β).pow 2).mul
        (h_inv_meas hxy_range (hx_cont.add hy_cont))).sub
        ((hae_α.pow 2).mul (h_inv_meas hx_range hx_cont))).sub
        ((hae_β.pow 2).mul (h_inv_meas hy_range hy_cont)))
    obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ_cont
    let C := g M * ((A + B) ^ 2 * invϕ m' + A ^ 2 * invϕ m' + B ^ 2 * invϕ m')
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' hae_h'' ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht ↦ ?_
    have ht_Icc := Ioc_subset_Icc_self ht
    have hterm_le : ∀ {r K z : ℝ}, |r| ≤ K → z ∈ Icc m M →
        |r ^ 2 * invϕ z| ≤ K ^ 2 * invϕ m' := fun {r K z} hr hz ↦ by
      have hinv_le : invϕ z ≤ invϕ m' :=
        hinvϕ_anti (mem_Ioi.mpr hm'_pos)
          (mem_Ioi.mpr (hm'_pos.trans_le (hIcc_Ioo z hz).1.le)) (hIcc_Ioo z hz).1.le
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_of_nonneg (hinvϕ_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hr 2) hinv_le (hinvϕ_nonneg _)
        (by positivity)
    have hgM : g (x t + y t) ≤ g M :=
      hg_mono (mem_Ioi.mpr (hm_pos.trans_le (hxy_range t ht_Icc).1))
        (mem_Ioi.mpr (hm_pos.trans_le ((hxy_range t ht_Icc).1.trans (hxy_range t ht_Icc).2)))
        (hxy_range t ht_Icc).2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg_pos _)]
    refine mul_le_mul hgM ?_ (abs_nonneg _) (by positivity)
    have hα_abs : |α t| ≤ A := by simpa [Real.norm_eq_abs] using hA t ht_Icc
    have hβ_abs : |β t| ≤ B := by simpa [Real.norm_eq_abs] using hB t ht_Icc
    have h1 := hterm_le ((abs_add_le _ _).trans (add_le_add hα_abs hβ_abs)) (hxy_range t ht_Icc)
    have h2 := hterm_le hα_abs (hx_range t ht_Icc)
    have h3 := hterm_le hβ_abs (hy_range t ht_Icc)
    have habs_tri :
        |(α t + β t) ^ 2 * invϕ (x t + y t) - (α t) ^ 2 * invϕ (x t) -
          (β t) ^ 2 * invϕ (y t)| ≤
        |(α t + β t) ^ 2 * invϕ (x t + y t)| + |(α t) ^ 2 * invϕ (x t)| +
          |(β t) ^ 2 * invϕ (y t)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith
  intro s hs t ht hst
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le h' h'' hst hE_count
    (h'_cont.mono (Icc_subset_Icc hs.1.le ht.2.le))
    (fun r hr ↦ hh'_deriv r ⟨⟨hs.1.trans hr.1.1, hr.1.2.trans ht.2⟩, hr.2⟩)
    (hh''_int.mono_set
      (uIcc_subset_uIcc (mem_uIcc_of_le hs.1.le hs.2.le) (mem_uIcc_of_le ht.1.le ht.2.le)))
  have h_ae : ∀ᵐ r ∂volume.restrict (Ioc s t), h'' r ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hE_count.ae_notMem volume] with r hr_notE hr_Ioc
    exact hh''_nonpos r ⟨⟨hs.1.trans hr_Ioc.1, hr_Ioc.2.trans_lt ht.2⟩, hr_notE⟩
  have h_nonpos : ∫ r in s..t, h'' r ≤ 0 := by
    rw [intervalIntegral.integral_of_le hst]; exact setIntegral_nonpos_of_ae_restrict h_ae
  linarith

/-- Integral-exponential generator from any superadditive function `ϕ : (0, ∞) → (0, ∞]`:
`x ↦ ∫ t in 0..x, exp (∫ u in t₀..t, (ϕ u)⁻¹.toReal)` belongs to `Real.IsMatkowskiMinkowski`. -/
theorem isMatkowskiMinkowski_integral_exp_inv {t₀ : ℝ} (ht₀ : 0 < t₀)
    {ϕ : ℝ → ℝ≥0∞} (hϕ_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < ϕ u)
    (hϕ_super : ∀ u ∈ Ioi (0 : ℝ), ∀ v ∈ Ioi (0 : ℝ), ϕ u + ϕ v ≤ ϕ (u + v)) :
    IsMatkowskiMinkowski (fun x : ℝ ↦
      ∫ t in (0 : ℝ)..x, Real.exp (∫ u in t₀..t, (ϕ u)⁻¹.toReal)) := by
  let invϕ : ℝ → ℝ := fun u ↦ (ϕ u)⁻¹.toReal
  let g : ℝ → ℝ := fun t ↦ Real.exp (∫ u in t₀..t, invϕ u)
  let φ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  -- Step 1: Establish monotonicity, bijectivity, and `φ' = g` on `(0, ∞)`.
  have hinvϕ_anti : AntitoneOn invϕ (Ioi 0) :=
    antitoneOn_inv_toReal_of_superadditive hϕ_pos hϕ_super
  obtain ⟨hg_cont, hg_mono, hbij, hmono, hφ_deriv⟩ :=
    integralExpInv_regularity ht₀ (fun _ ↦ ENNReal.toReal_nonneg) hinvϕ_anti
  -- Step 2: Reduce concavity of `matkowskiConjAdd φ` to segments in `(0, ∞)^2`.
  refine ⟨hbij, hmono, concaveOn_Ici_prod_of_concaveOn_Ioi_prod
    (continuousOn_matkowskiConjAdd_of_bijOn hbij hmono) ?_⟩
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), fun p hp q hq a b ha hb hab ↦ ?_⟩
  let u : ℝ → ℝ := fun t ↦ (1 - t) * p.1 + t * q.1
  let v : ℝ → ℝ := fun t ↦ (1 - t) * p.2 + t * q.2
  let x : ℝ → ℝ := fun t ↦ invNonneg φ (u t)
  let y : ℝ → ℝ := fun t ↦ invNonneg φ (v t)
  let h : ℝ → ℝ := fun t ↦ φ (x t + y t)
  let h' : ℝ → ℝ := fun t ↦ g (x t + y t) * ((q.1 - p.1) / g (x t) + (q.2 - p.2) / g (y t))
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    have hxt := invNonneg_affine_pos hbij hmono hp.1 hq.1 ht
    have hyt := invNonneg_affine_pos hbij hmono hp.2 hq.2 ht
    exact (hφ_deriv (x t + y t) (add_pos hxt hyt)).comp t
      ((hasDerivAt_invNonneg_affine hbij hmono hp.1 hq.1 ht
          (hφ_deriv _ hxt) (Real.exp_pos _).ne').fun_add
        (hasDerivAt_invNonneg_affine hbij hmono hp.2 hq.2 ht
          (hφ_deriv _ hyt) (Real.exp_pos _).ne'))
  -- Step 3: Prove `h'` is antitone on `(0, 1)` by splitting constant, axis-aligned, and generic.
  have h'_anti : AntitoneOn h' (Ioo (0 : ℝ) 1) := by
    by_cases hdu : q.1 - p.1 = 0
    · by_cases hdv : q.2 - p.2 = 0
      · intro _ _ _ _ _; simp [h', hdu, hdv]
      · have hpq1 : q.1 = p.1 := sub_eq_zero.mp hdu
        have hx_const : ∀ t, x t = x 0 := fun t ↦ by
          dsimp only [x, u]; rw [hpq1]; congr 1; ring
        have haxis := antitoneOn_integralExpInv_deriv_axis ht₀
          (invNonneg_affine_pos hbij hmono hp.1 hq.1 ⟨le_rfl, zero_le_one⟩)
          hinvϕ_anti hbij hmono hp.2 hq.2 hdv
        intro s hs t ht hst
        have hs_eq : h' s = g (x 0 + y s) * ((q.2 - p.2) / g (y s)) := by
          simp [h', hdu, hx_const s]
        have ht_eq : h' t = g (x 0 + y t) * ((q.2 - p.2) / g (y t)) := by
          simp [h', hdu, hx_const t]
        rw [hs_eq, ht_eq]
        exact haxis hs ht hst
    · by_cases hdv : q.2 - p.2 = 0
      · have hpq2 : q.2 = p.2 := sub_eq_zero.mp hdv
        have hy_const : ∀ t, y t = y 0 := fun t ↦ by
          dsimp only [y, v]; rw [hpq2]; congr 1; ring
        have haxis := antitoneOn_integralExpInv_deriv_axis ht₀
          (invNonneg_affine_pos hbij hmono hp.2 hq.2 ⟨le_rfl, zero_le_one⟩)
          hinvϕ_anti hbij hmono hp.1 hq.1 hdu
        intro s hs t ht hst
        have hs_eq : h' s = g (y 0 + x s) * ((q.1 - p.1) / g (x s)) := by
          simp [h', hdv, hy_const s, add_comm]
        have ht_eq : h' t = g (y 0 + x t) * ((q.1 - p.1) / g (x t)) := by
          simp [h', hdv, hy_const t, add_comm]
        rw [hs_eq, ht_eq]
        exact haxis hs ht hst
      · exact antitoneOn_integralExpInv_deriv_generic ht₀ hϕ_pos hϕ_super hp hq hinvϕ_anti
          hg_cont hg_mono hbij hmono hφ_deriv
  -- Step 4: Conclude concavity of `h` on `[0, 1]` and evaluate at `b`.
  have h_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) h :=
    AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1)
      (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (by
        rw [interior_Icc]
        intro s hs t ht hst
        rw [(hh_deriv s (Ioo_subset_Icc_self hs)).deriv,
          (hh_deriv t (Ioo_subset_Icc_self ht)).deriv]
        exact h'_anti hs ht hst)
  have ha_eq : a = 1 - b := by linarith
  exact concaveOn_Icc_zero_one_eval ha hb hab h_conc
    (by dsimp only [h, x, y, u, v, φ, g, invϕ, matkowskiConjAdd_def]; simp)
    (by dsimp only [h, x, y, u, v, φ, g, invϕ, matkowskiConjAdd_def]; simp)
    (by dsimp only [h, x, y, u, v, φ, g, invϕ, matkowskiConjAdd_def]; simp [ha_eq])

/-- The piecewise quadratic-linear generator `φ_{2, x₀}` belongs to `Real.IsMatkowskiMinkowski`
for every `x₀ > 0`. -/
theorem isMatkowskiMinkowski_piecewiseQuadLinear {x₀ : ℝ} (hx₀ : 0 < x₀) :
    IsMatkowskiMinkowski (fun x : ℝ ↦ if x < x₀ then x ^ 2 else 2 * x₀ * x - x₀ ^ 2) := by
  -- Step 1: Realize `φ_{2, x₀}` via the truncated identity `ϕ(u) = u` on `(0, x₀)` and `⊤` above.
  let ϕ : ℝ → ℝ≥0∞ := fun u ↦ if u < x₀ then ENNReal.ofReal u else ⊤
  have hϕ_pos : ∀ u ∈ Ioi (0 : ℝ), 0 < ϕ u := fun u hu ↦ by
    dsimp only [ϕ]; split_ifs with h
    · exact ENNReal.ofReal_pos.mpr hu
    · exact WithTop.top_pos
  have hϕ_super : ∀ u ∈ Ioi (0 : ℝ), ∀ v ∈ Ioi (0 : ℝ), ϕ u + ϕ v ≤ ϕ (u + v) := by
    intro u hu v hv; dsimp only [ϕ]
    by_cases huv : u + v < x₀
    · have hu_lt : u < x₀ := by linarith [mem_Ioi.mp hv]
      have hv_lt : v < x₀ := by linarith [mem_Ioi.mp hu]
      rw [ite_eq_left huv, ite_eq_left hu_lt, ite_eq_left hv_lt,
        ENNReal.ofReal_add (mem_Ioi.mp hu).le (mem_Ioi.mp hv).le]
    · rw [ite_eq_right huv]; exact le_top
  refine isMatkowskiMinkowski_congr_Ici (isMatkowskiMinkowski_smul
    (isMatkowskiMinkowski_integral_exp_inv (half_pos hx₀) hϕ_pos hϕ_super) hx₀) fun x hx ↦ ?_
  -- Step 2: Evaluate the inner integral `∫_{x₀/2}^t (ϕ u)⁻¹.toReal` and its exponential.
  have hinv_eq : ∀ {u : ℝ}, 0 < u → (ϕ u)⁻¹.toReal = if u < x₀ then u⁻¹ else 0 := fun hu ↦ by
    dsimp only [ϕ]; split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hu.le]
    · simp
  have hae_ne : ∀ c : ℝ, ∀ᵐ u ∂(volume : Measure ℝ), u ≠ c := fun c ↦ by rw [ae_iff]; simp
  have hL_le : ∀ {t : ℝ}, 0 < t → t ≤ x₀ →
      ∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal = Real.log (2 * t / x₀) := fun {t} ht htx₀ ↦ by
    have h_congr : ∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal = ∫ u in (x₀ / 2)..t, u⁻¹ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_ne x₀] with u hu_ne hu_mem
      have hu_lo : min (x₀ / 2) t < u := (mem_Ioc.mp hu_mem).1
      have hu_hi : u ≤ max (x₀ / 2) t := (mem_Ioc.mp hu_mem).2
      have hu_lt : u < x₀ := lt_of_le_of_ne (hu_hi.trans (max_le (by linarith) htx₀)) hu_ne
      rw [hinv_eq (lt_trans (lt_min (half_pos hx₀) ht) hu_lo), ite_eq_left hu_lt]
    rw [h_congr, integral_inv_of_pos (half_pos hx₀) ht]
    congr 1; field_simp [hx₀.ne']
  have hL_ge : ∀ {t : ℝ}, x₀ ≤ t → ∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal = Real.log 2 :=
    fun {t} hxt ↦ by
    have h_int1 : IntervalIntegrable (fun u ↦ (ϕ u)⁻¹.toReal) volume (x₀ / 2) x₀ := by
      have hcont_inv : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Icc (x₀ / 2) x₀) :=
        continuousOn_inv₀.mono fun u hu ↦ ne_of_gt (lt_of_lt_of_le (half_pos hx₀) hu.1)
      refine (hcont_inv.intervalIntegrable_of_Icc (by linarith)).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae_ne x₀] with u hu_ne hu_mem
      rw [uIoc_of_le (by linarith)] at hu_mem
      have hu_lt : u < x₀ := lt_of_le_of_ne hu_mem.2 hu_ne
      rw [hinv_eq (lt_trans (half_pos hx₀) hu_mem.1), ite_eq_left hu_lt]
    have h_int2 : IntervalIntegrable (fun u ↦ (ϕ u)⁻¹.toReal) volume x₀ t :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr fun u hu ↦ by
        rw [uIoc_of_le hxt] at hu
        rw [hinv_eq (lt_trans hx₀ hu.1), ite_eq_right (not_lt.mpr hu.1.le)]
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2, hL_le hx₀ le_rfl]
    have h0 : ∫ u in x₀..t, (ϕ u)⁻¹.toReal = 0 := by
      rw [intervalIntegral.integral_of_le hxt]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
        rw [hinv_eq (lt_trans hx₀ hu.1), ite_eq_right (not_lt.mpr hu.1.le)]
    rw [h0, add_zero]; congr 1; field_simp [hx₀.ne']
  have hg_le : ∀ {t : ℝ}, 0 < t → t ≤ x₀ →
      Real.exp (∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal) = 2 * t / x₀ := fun ht htx₀ ↦ by
    rw [hL_le ht htx₀, Real.exp_log (div_pos (mul_pos zero_lt_two ht) hx₀)]
  have hg_ge : ∀ {t : ℝ}, x₀ ≤ t →
      Real.exp (∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal) = 2 := fun hxt ↦ by
    rw [hL_ge hxt, Real.exp_log zero_lt_two]
  -- Step 3: Integrate on `[0, x]` on the quadratic (`x < x₀`) and linear (`x₀ ≤ x`) regimes.
  have h_quad : ∀ {y : ℝ}, 0 ≤ y → y ≤ x₀ →
      x₀ * ∫ t in (0 : ℝ)..y, Real.exp (∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal) = y ^ 2 :=
    fun {y} hy hyx₀ ↦ by
    have h_eq : ∫ t in (0 : ℝ)..y, Real.exp (∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal) =
        ∫ t in (0 : ℝ)..y, 2 * t / x₀ := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hy] at ht
      exact hg_le ht.1 (ht.2.trans hyx₀)
    have h_ftc : ∫ t in (0 : ℝ)..y, 2 * t / x₀ = y ^ 2 / x₀ - 0 ^ 2 / x₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ t ^ 2 / x₀) (f' := fun t ↦ 2 * t / x₀)
        (fun t _ ↦ (((hasDerivAt_id' t).fun_pow 2).div_const x₀).congr_deriv (by ring))
        (((continuous_const.mul continuous_id).div_const x₀).intervalIntegrable 0 y)
    rw [h_eq, h_ftc]; field_simp [hx₀.ne']; ring
  by_cases hxx₀ : x < x₀
  · rw [ite_eq_left hxx₀]; exact h_quad hx hxx₀.le
  · have hx₀x : x₀ ≤ x := not_lt.mp hxx₀
    rw [ite_eq_right hxx₀]
    have h_int1 : IntervalIntegrable
        (fun t ↦ Real.exp (∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal)) volume 0 x₀ :=
      (((continuous_const.mul continuous_id).div_const x₀).intervalIntegrable 0 x₀).congr
        fun t ht ↦ by rw [uIoc_of_le hx₀.le] at ht; exact (hg_le ht.1 ht.2).symm
    have h_int2 : IntervalIntegrable
        (fun t ↦ Real.exp (∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal)) volume x₀ x :=
      (intervalIntegrable_const (c := (2 : ℝ))).congr
        fun t ht ↦ by rw [uIoc_of_le hx₀x] at ht; exact (hg_ge ht.1.le).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2, mul_add,
      h_quad hx₀.le le_rfl]
    have h_tail :
        ∫ t in x₀..x, Real.exp (∫ u in (x₀ / 2)..t, (ϕ u)⁻¹.toReal) = 2 * (x - x₀) := by
      rw [intervalIntegral.integral_of_le hx₀x,
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hg_ge ht.1.le,
        setIntegral_const, Real.volume_real_Ioc_of_le hx₀x, smul_eq_mul]
      ring
    rw [h_tail]; ring

end Examples

/-! ### 3. Counterexample and Sharpness Example -/

section Witnesses

/-- `Real.sqrt` is an increasing bijection `[0, ∞) → [0, ∞)` that fails
`Real.IsMatkowskiMinkowski`. -/
theorem not_isMatkowskiMinkowski_sqrt : ¬ IsMatkowskiMinkowski Real.sqrt := by
  intro hsqrt
  have hineq := hsqrt.convexOn_Ici.2 (mem_Ici.mpr (le_refl 0))
    (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 4))
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hs0 : Real.sqrt 0 = 0 := Real.sqrt_zero
  have hs1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h_lhs : Real.sqrt ((3 / 4 : ℝ) • 0 + (1 / 4 : ℝ) • 4) = 1 := by
    rw [show (3 / 4 : ℝ) • (0 : ℝ) + (1 / 4 : ℝ) • 4 = 1 by norm_num, hs1]
  have h_rhs : (3 / 4 : ℝ) • Real.sqrt 0 + (1 / 4 : ℝ) • Real.sqrt 4 = 1 / 2 := by
    rw [hs0, hs4]; norm_num
  rw [h_lhs, h_rhs] at hineq
  norm_num at hineq

/-- **Boundary-weight sharpness witness on `Fin 2`.** With the boundary weight vector
`w = ![1, 0]` (only one strictly positive weight), `Real.sqrt` is a strictly increasing bijection
`[0, ∞) → [0, ∞)` that satisfies the `w`-weighted discrete Minkowski inequality for all
nonnegative `x, y : Fin 2 → ℝ`, yet `¬ Real.IsMatkowskiMinkowski Real.sqrt`. -/
theorem exists_finTwo_isWeightVec_minkowski_of_not_isMatkowskiMinkowski :
    ∃ (w : Fin 2 → ℝ) (φ : ℝ → ℝ),
      IsWeightVec w ∧ BijOn φ (Ici 0) (Ici 0) ∧ StrictMonoOn φ (Ici 0) ∧
        (∀ x y : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
          invNonneg φ (∑ i, w i * φ (x i + y i)) ≤
            invNonneg φ (∑ i, w i * φ (x i)) + invNonneg φ (∑ i, w i * φ (y i))) ∧
        ¬ IsMatkowskiMinkowski φ := by
  let w : Fin 2 → ℝ := ![1, 0]
  have hw : IsWeightVec w :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [w], by simp [w, Fin.sum_univ_two]⟩
  have hmono : StrictMonoOn Real.sqrt (Ici 0) :=
    fun _ hx _ _ hlt ↦ Real.sqrt_lt_sqrt (mem_Ici.mp hx) hlt
  have hbij : BijOn Real.sqrt (Ici 0) (Ici 0) :=
    ⟨fun x _ ↦ Real.sqrt_nonneg x, hmono.injOn,
      fun y hy ↦ ⟨y ^ 2, sq_nonneg y, Real.sqrt_sq hy⟩⟩
  refine ⟨w, Real.sqrt, hw, hbij, hmono, fun x y hx hy ↦ ?_, not_isMatkowskiMinkowski_sqrt⟩
  simp only [w, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
    add_zero]
  rw [invNonneg_apply_self hbij hmono (add_nonneg (hx 0) (hy 0)),
    invNonneg_apply_self hbij hmono (hx 0), invNonneg_apply_self hbij hmono (hy 0)]

end Witnesses

end Real
