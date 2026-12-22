/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.CrandallIshii
public import Mathlib.Topology.Semicontinuity.Basic

import PaperLib.Analysis.Viscosity.GeneralCrandallIshii
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Semicontinuous Crandall–Ishii Lemma for Quadratic Coupling

Attainment of quadratic sup-convolutions and inf-convolutions on compact sets for upper and
lower semicontinuous functions, together with the semicontinuous Crandall–Ishii lemma on sums of
second-order semijets (`crandall_ishii_quadratic_usc_lsc`), its `IsLocalMaxOn`, Loewner-order,
and operator-norm corollaries, and concrete discontinuous non-vacuity and sharpness witnesses on
$\mathbb{R}$.

## Main declarations

* `TauCeti.PDE.exists_mem_eq_supConvOn_of_upperSemicontinuousOn` and
  `TauCeti.PDE.exists_mem_eq_infConvOn_of_lowerSemicontinuousOn`: compact attainment of
  `supConvOn` and `infConvOn` under `UpperSemicontinuousOn` and `LowerSemicontinuousOn`.
* `TauCeti.PDE.crandall_ishii_quadratic_usc_lsc` and
  `TauCeti.PDE.crandall_ishii_quadratic_of_isLocalMaxOn_usc_lsc`: the Crandall–Ishii theorem on
  sums for `UpperSemicontinuousOn u Ω` and `LowerSemicontinuousOn v Ω`.
* `TauCeti.PDE.crandall_ishii_loewner_usc_lsc`,
  `TauCeti.PDE.crandall_ishii_loewner_of_isLocalMaxOn_usc_lsc`, and
  `TauCeti.PDE.crandall_ishii_quadratic_opNorm_usc_lsc`: Loewner-order and operator-norm
  corollaries (`X ≤ Y`, `‖X‖ ≤ 3 / ε`, `‖Y‖ ≤ 3 / ε`).
* `TauCeti.PDE.witness_crandall_ishii_usc_lsc_discontinuous_real`,
  `TauCeti.PDE.not_exists_mem_eq_supConvOn_of_lowerSemicontinuous`,
  `TauCeti.PDE.not_crandall_ishii_semijet_without_closure`, and
  `TauCeti.PDE.not_crandall_ishii_loewner_without_max`: non-vacuity and sharpness witnesses on
  $\mathbb{R}$.

## References

* Isabeau Birindelli, Ariela Briani, Hitoshi Ishii, *Fully nonlinear elliptic PDEs in thin
  domains with oblique-Dirichlet mixed boundary conditions*, arXiv:2604.05578 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped Gradient

namespace TauCeti.PDE

/-! ### Section 1: Compact Attainment for Semicontinuous Convolutions -/

section SemicontinuousAttainment

variable {E : Type*} [NormedAddCommGroup E]

/-- **Attainment of sup-convolution under upper semicontinuity**: if `s` is compact and nonempty
and `u` is upper semicontinuous on `s`, then for every `x : E` and `ε : ℝ` there exists `y ∈ s`
attaining `supConvOn s u ε x = u y - ‖x - y‖ ^ 2 / (2 * ε)`. -/
theorem exists_mem_eq_supConvOn_of_upperSemicontinuousOn {s : Set E} (hs : IsCompact s)
    (hne : s.Nonempty) {u : E → ℝ} (hu : UpperSemicontinuousOn u s) (ε : ℝ) (x : E) :
    ∃ y ∈ s, supConvOn s u ε x = u y - ‖x - y‖ ^ 2 / (2 * ε) := by
  have hpen : ContinuousOn (fun y ↦ -(‖x - y‖ ^ 2 / (2 * ε))) s :=
    ((((continuous_const.sub continuous_id).norm.pow 2).div_const (2 * ε)).neg).continuousOn
  have husc : UpperSemicontinuousOn (fun y ↦ u y - ‖x - y‖ ^ 2 / (2 * ε)) s := by
    simpa only [sub_eq_add_neg] using hu.add hpen.upperSemicontinuousOn
  obtain ⟨y, hy, hmax⟩ := husc.exists_isMaxOn hne hs
  refine ⟨y, hy, ?_⟩; rw [supConvOn_def]
  refine le_antisymm (csSup_le (hne.image _) ?_)
    (le_csSup ⟨u y - ‖x - y‖ ^ 2 / (2 * ε), ?_⟩ ⟨y, hy, rfl⟩)
  · rintro _ ⟨z, hz, rfl⟩; exact hmax hz
  · rintro _ ⟨z, hz, rfl⟩; exact hmax hz

/-- **Attainment of inf-convolution under lower semicontinuity**: if `s` is compact and nonempty
and `v` is lower semicontinuous on `s`, then for every `x : E` and `ε : ℝ` there exists `y ∈ s`
attaining `infConvOn s v ε x = v y + ‖x - y‖ ^ 2 / (2 * ε)`. -/
theorem exists_mem_eq_infConvOn_of_lowerSemicontinuousOn {s : Set E} (hs : IsCompact s)
    (hne : s.Nonempty) {v : E → ℝ} (hv : LowerSemicontinuousOn v s) (ε : ℝ) (x : E) :
    ∃ y ∈ s, infConvOn s v ε x = v y + ‖x - y‖ ^ 2 / (2 * ε) := by
  obtain ⟨y, hy, heq⟩ := exists_mem_eq_supConvOn_of_upperSemicontinuousOn hs hne hv.neg ε x
  exact ⟨y, hy, by rw [infConvOn_def, heq]; simp only [Pi.neg_apply]; ring⟩

end SemicontinuousAttainment

/-! ### Section 2: Coupling Identities and Displacement Estimates -/

section AlgebraHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_of_squares_coupling_identity_sc (a b c : E) :
    3 * ‖a + b + c‖ ^ 2 + 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 - ‖c‖ ^ 2 =
      2 * ‖c + (3 / 2 : ℝ) • (a + b)‖ ^ 2 + (3 / 2 : ℝ) * ‖a - b‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + 2 * ⟪a, c⟫_ℝ + 2 * ⟪b, c⟫_ℝ := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]; ring
  have h2 : ‖c + (3 / 2 : ℝ) • (a + b)‖ ^ 2 = ‖c‖ ^ 2 + 3 * ⟪a, c⟫_ℝ + 3 * ⟪b, c⟫_ℝ +
      (9 / 4 : ℝ) * (‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2) := by
    rw [norm_add_sq_real, real_inner_smul_right, inner_add_right, real_inner_comm c a,
      real_inner_comm c b, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), mul_pow, norm_add_sq_real]; ring
  rw [h1, h2, norm_sub_sq_real a b]; ring

private lemma convexOn_coupling_quadratic_sc {ε : ℝ} (hε : 0 < ε) (x₀ y₀ : E) :
    ConvexOn ℝ univ (fun z : WithLp 2 (E × E) ↦
      (3 / ε) * (‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2) -
        (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2) := by
  set d : E := x₀ - y₀
  have hident : ∀ z : WithLp 2 (E × E),
      (3 / ε) * (‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2) -
          (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2 =
        (3 / (2 * ε)) * ‖(WithLp.ofLp z).1 + (WithLp.ofLp z).2‖ ^ 2 +
          (3 / ε) * ⟪(WithLp.ofLp z).1 - (WithLp.ofLp z).2, d⟫_ℝ - (3 / (2 * ε)) * ‖d‖ ^ 2 :=
    fun z ↦ by
      set x := (WithLp.ofLp z).1; set y := (WithLp.ofLp z).2
      have hpar : 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 - ‖x - y‖ ^ 2 = ‖x + y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real]; ring
      rw [show (x - x₀) - (y - y₀) = (x - y) - d by simp only [d]; abel, norm_sub_sq_real]
      have h1 : (3 / ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) - (3 / (2 * ε)) * ‖x - y‖ ^ 2 =
          (3 / (2 * ε)) * ‖x + y‖ ^ 2 := by rw [← hpar]; field_simp [hε.ne']
      have h2 : (3 / (2 * ε)) * (2 * ⟪x - y, d⟫_ℝ) = (3 / ε) * ⟪x - y, d⟫_ℝ := by
        field_simp [hε.ne']
      linarith
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩; simp only [hident, smul_eq_mul]
  set u₁ := (WithLp.ofLp z₁).1 + (WithLp.ofLp z₁).2
  set u₂ := (WithLp.ofLp z₂).1 + (WithLp.ofLp z₂).2
  have hsum_eq : (WithLp.ofLp (a • z₁ + b • z₂)).1 + (WithLp.ofLp (a • z₁ + b • z₂)).2 =
      a • u₁ + b • u₂ := by
    simp only [u₁, u₂, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_add]; abel
  have hsub_eq : (WithLp.ofLp (a • z₁ + b • z₂)).1 - (WithLp.ofLp (a • z₁ + b • z₂)).2 =
      a • ((WithLp.ofLp z₁).1 - (WithLp.ofLp z₁).2) +
        b • ((WithLp.ofLp z₂).1 - (WithLp.ofLp z₂).2) := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_sub]; abel
  have hnorm_conv : ‖a • u₁ + b • u₂‖ ^ 2 ≤ a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 := by
    have h1 : ‖a • u₁ + b • u₂‖ ≤ a * ‖u₁‖ + b * ‖u₂‖ := (norm_add_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb]
    have hdiff : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 =
        a * b * (‖u₁‖ - ‖u₂‖) ^ 2 := by
      calc a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2
          = a * (1 : ℝ) * ‖u₁‖ ^ 2 + b * (1 : ℝ) * ‖u₂‖ ^ 2 - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 := by ring
        _ = a * (a + b) * ‖u₁‖ ^ 2 + b * (a + b) * ‖u₂‖ ^ 2 - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 := by
            rw [← hab]
        _ = a * b * (‖u₁‖ - ‖u₂‖) ^ 2 := by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (by linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖u₁‖ - ‖u₂‖))])
  rw [hsum_eq, hsub_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hconst : (3 / (2 * ε)) * ‖d‖ ^ 2 =
      a * ((3 / (2 * ε)) * ‖d‖ ^ 2) + b * ((3 / (2 * ε)) * ‖d‖ ^ 2) := by
    rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hnorm_conv (show (0 : ℝ) ≤ 3 / (2 * ε) by positivity)]

private lemma norm_sub_le_four_mul_of_eq_supConvOn_sc {K : Set E} {f : E → ℝ} {ε M : ℝ}
    (hε : 0 < ε) {x₀ x x' : E} (hx₀ : x₀ ∈ K) (hx' : x' ∈ K) (hM : ∀ z ∈ K, f z ≤ M)
    (hf₀ : f x₀ = 0) (hf_le : ∀ z ∈ K, f z ≤ ‖z - x₀‖ ^ 2 / (2 * ε))
    (heq : supConvOn K f (ε / 3) x = f x' - ‖x - x'‖ ^ 2 / (2 * (ε / 3))) :
    ‖x' - x₀‖ ≤ 4 * ‖x - x₀‖ := by
  have hα : 0 < ε / 3 := by positivity
  have h2α : ∀ t : ℝ, t / (2 * (ε / 3)) = (3 / (2 * ε)) * t := fun t ↦ by field_simp [hε.ne']
  have hlow : -(3 / (2 * ε)) * ‖x - x₀‖ ^ 2 ≤ supConvOn K f (ε / 3) x := by
    have h := sub_sq_le_supConvOn hα hM (x := x) hx₀; rw [hf₀, zero_sub, h2α] at h; linarith
  have htri_sq : ‖x' - x₀‖ ^ 2 ≤ 2 * ‖x - x'‖ ^ 2 + 2 * ‖x - x₀‖ ^ 2 := by
    have hpar : ‖(x' - x) + (x - x₀)‖ ^ 2 + ‖(x' - x) - (x - x₀)‖ ^ 2 =
        2 * ‖x' - x‖ ^ 2 + 2 * ‖x - x₀‖ ^ 2 := by
      rw [norm_add_sq_real (x' - x) (x - x₀), norm_sub_sq_real (x' - x) (x - x₀)]; ring
    rw [show x' - x₀ = (x' - x) + (x - x₀) by abel, norm_sub_rev x x']
    linarith [sq_nonneg ‖(x' - x) - (x - x₀)‖]
  have hup : supConvOn K f (ε / 3) x ≤ (2 * ‖x - x₀‖ ^ 2 - ‖x - x'‖ ^ 2) / (2 * ε) := by
    rw [heq, h2α]; have h1 := hf_le x' hx'
    have h2 : ‖x' - x₀‖ ^ 2 / (2 * ε) ≤ (2 * ‖x - x'‖ ^ 2 + 2 * ‖x - x₀‖ ^ 2) / (2 * ε) :=
      div_le_div_of_nonneg_right htri_sq (by positivity)
    linarith [show (2 * ‖x - x'‖ ^ 2 + 2 * ‖x - x₀‖ ^ 2) / (2 * ε) -
        (3 / (2 * ε)) * ‖x - x'‖ ^ 2 = (2 * ‖x - x₀‖ ^ 2 - ‖x - x'‖ ^ 2) / (2 * ε) by ring]
  have hsq : ‖x - x'‖ ^ 2 ≤ 5 * ‖x - x₀‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hlow.trans hup) (show (0 : ℝ) ≤ 2 * ε by positivity)
    have hl : 2 * ε * (-(3 / (2 * ε)) * ‖x - x₀‖ ^ 2) = -3 * ‖x - x₀‖ ^ 2 := by field_simp [hε.ne']
    have hr' : 2 * ε * ((2 * ‖x - x₀‖ ^ 2 - ‖x - x'‖ ^ 2) / (2 * ε)) =
        2 * ‖x - x₀‖ ^ 2 - ‖x - x'‖ ^ 2 := by field_simp [hε.ne']
    linarith
  have hxx' : ‖x - x'‖ ≤ 3 * ‖x - x₀‖ := le_of_sq_le_sq (hsq.trans (by
    linarith [sq_nonneg ‖x - x₀‖, show 9 * ‖x - x₀‖ ^ 2 = (3 * ‖x - x₀‖) ^ 2 by ring]))
    (by positivity)
  have htri : ‖x' - x₀‖ ≤ ‖x - x'‖ + ‖x - x₀‖ := by
    rw [norm_sub_rev x x']; simpa [sub_add_sub_cancel] using norm_add_le (x' - x) (x - x₀)
  linarith

end AlgebraHelpers

/-! ### Section 3: Quartic-Linear Shift on Closed Semijets -/

section QuarticShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma mem_closedUpperSemijet_of_sub_linear_quartic_sc {Ω : Set E} {u : E → ℝ} {x₀ p₀ q : E}
    {X : E →L[ℝ] E}
    (hjet : (q, X) ∈ closedUpperSemijet Ω
      (fun z ↦ u z - u x₀ - ⟪p₀, z - x₀⟫_ℝ - ‖z - x₀‖ ^ 4) x₀) :
    (p₀ + q, X) ∈ closedUpperSemijet Ω u x₀ := by
  set g : E → ℝ := fun z ↦ u x₀ + ⟪p₀, z - x₀⟫_ℝ + ‖z - x₀‖ ^ 4
  have hg : ContDiff ℝ 2 g :=
    (contDiff_const.add ((innerSL ℝ p₀).contDiff.comp (contDiff_id.sub contDiff_const))).add <| by
      rw [show (fun z : E ↦ ‖z - x₀‖ ^ 4) = fun z ↦ (‖z - x₀‖ ^ 2) ^ 2 from funext fun _ ↦ by ring]
      exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).pow 2
  have hgrad : ∀ z : E, ∇ g z = p₀ + (4 * ‖z - x₀‖ ^ 2) • (z - x₀) := fun z ↦ by
    have hlin : HasFDerivAt (fun w : E ↦ u x₀ + ⟪p₀, w - x₀⟫_ℝ) (innerSL ℝ p₀) z := by
      simpa [ContinuousLinearMap.comp_id] using
        ((innerSL ℝ p₀).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)).const_add (u x₀)
    have h4 : HasFDerivAt (fun w : E ↦ ‖w - x₀‖ ^ 4)
        ((4 * ‖z - x₀‖ ^ 2) • innerSL ℝ (z - x₀)) z := by
      have hp := (show HasFDerivAt (fun w : E ↦ ‖w - x₀‖ ^ 2) ((2 : ℕ) • innerSL ℝ (z - x₀)) z by
        simpa [ContinuousLinearMap.comp_id] using ((hasFDerivAt_id z).sub_const x₀).norm_sq).pow 2
      rw [show (fun w : E ↦ (‖w - x₀‖ ^ 2) ^ 2) = fun w ↦ ‖w - x₀‖ ^ 4 from
        funext fun _ ↦ by ring] at hp
      convert hp using 1; ext v; simp [smul_eq_mul]; ring
    have hgf : HasFDerivAt g (innerSL ℝ p₀ + (4 * ‖z - x₀‖ ^ 2) • innerSL ℝ (z - x₀)) z :=
      hlin.add h4
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [toDual_gradient, hgf.fderiv]; ext v; simp [innerSL_apply_apply]
  have hhess : hessianOperator g x₀ = 0 := by
    rw [← TauCeti.fderiv_gradient]
    refine (hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
      ).fderiv
    filter_upwards [Metric.ball_mem_nhds (0 : E)
      (Real.sqrt_pos.mpr (div_pos hε (by norm_num : (0 : ℝ) < 4)))] with h hh
    rw [hgrad (x₀ + h), hgrad x₀]
    simp only [add_sub_cancel_left, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_smul,
      add_zero, zero_apply, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * ‖h‖ ^ 2)]
    have hlt : ‖h‖ < Real.sqrt (ε / 4) := by simpa [mem_ball, dist_zero_right] using hh
    have hsq : 4 * ‖h‖ ^ 2 ≤ ε := by
      have := sq_le_sq' (by linarith [norm_nonneg h, Real.sqrt_nonneg (ε / 4)]) hlt.le
      rw [Real.sq_sqrt (by positivity)] at this; linarith
    exact mul_le_mul_of_nonneg_right hsq (norm_nonneg h)
  obtain ⟨hx₀, hX, xs, ps, Xs, hmem, hxs, hus, hps, hXs⟩ := mem_closedUpperSemijet_iff.mp hjet
  refine mem_closedUpperSemijet_iff.mpr ⟨hx₀, hX, xs, fun k ↦ ps k + ∇ g (xs k),
    fun k ↦ Xs k + hessianOperator g (xs k), fun k ↦ ?_, hxs, ?_, ?_, ?_⟩
  · obtain ⟨hx, hXk, hbu⟩ := mem_upperSemijet_iff.mp (hmem k)
    obtain ⟨-, hHg, hbg⟩ := mem_upperSemijet_iff.mp <| mem_upperSemijet_of_touchesFromAboveOn
      hg.contDiffAt (touchesFromAboveOn_iff.mpr ⟨mem_univ (xs k), rfl, .of_forall fun _ ↦ le_rfl⟩)
    refine mem_upperSemijet_iff.mpr ⟨hx,
      by simpa [ContinuousLinearMap.toLinearMap_add] using hXk.add hHg, fun ε hε ↦ ?_⟩
    have hbg' : ∀ᶠ y in 𝓝[Ω] (xs k), g y ≤ g (xs k) + ⟪∇ g (xs k), y - xs k⟫_ℝ +
        (1 / 2 : ℝ) * ⟪hessianOperator g (xs k) (y - xs k), y - xs k⟫_ℝ +
        (ε / 2) * ‖y - xs k‖ ^ 2 := by
      have h := hbg (ε / 2) (half_pos hε); rw [nhdsWithin_univ] at h
      exact h.filter_mono nhdsWithin_le_nhds
    filter_upwards [hbu (ε / 2) (half_pos hε), hbg'] with y hyu hyg
    simp only [inner_add_left, FunLike.coe_add, Pi.add_apply]; linarith
  · have hadd := hus.add ((hg.continuous.tendsto x₀).comp hxs)
    rwa [show (fun k ↦ (u (xs k) - u x₀ - ⟪p₀, xs k - x₀⟫_ℝ - ‖xs k - x₀‖ ^ 4) + (g ∘ xs) k) =
        fun k ↦ u (xs k) from funext fun k ↦ by dsimp [Function.comp, g]; ring,
      show u x₀ - u x₀ - ⟪p₀, x₀ - x₀⟫_ℝ - ‖x₀ - x₀‖ ^ 4 + g x₀ = u x₀ by simp [g]] at hadd
  · simpa [show ∇ g x₀ = p₀ by simp [hgrad], add_comm q p₀] using
      hps.add ((hg.continuous_gradient (by norm_num)).tendsto x₀ |>.comp hxs)
  · simpa [hhess] using hXs.add
      (((hg.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.tendsto x₀).comp hxs)

private lemma mem_closedLowerSemijet_of_sub_linear_add_quartic_sc {Ω : Set E} {v : E → ℝ}
    {y₀ p₀ q : E} {Y : E →L[ℝ] E}
    (hjet : (q, Y) ∈ closedLowerSemijet Ω
      (fun z ↦ v z - v y₀ - ⟪p₀, z - y₀⟫_ℝ + ‖z - y₀‖ ^ 4) y₀) :
    (p₀ + q, Y) ∈ closedLowerSemijet Ω v y₀ := by
  rw [mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet] at hjet ⊢
  rw [show -(fun z ↦ v z - v y₀ - ⟪p₀, z - y₀⟫_ℝ + ‖z - y₀‖ ^ 4) =
      fun z ↦ (-v) z - (-v) y₀ - ⟪-p₀, z - y₀⟫_ℝ - ‖z - y₀‖ ^ 4 by
    ext z; simp only [Pi.neg_apply, inner_neg_left]; ring] at hjet
  have hres := mem_closedUpperSemijet_of_sub_linear_quartic_sc hjet
  rwa [show -p₀ + -q = -(p₀ + q) by abel] at hres

end QuarticShift

/-! ### Section 4: Alexandrov Expansion and Coupled First- and Second-Order Conditions -/

section AlexandrovCoupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma upperSemijet_of_alexandrov_sc [CompleteSpace E] {f : E → ℝ} {C : ℝ} {U : Set E}
    (hU : IsOpen U) {x : E} (hx : x ∈ U) {A : E →L[ℝ] E} (hApos : A.IsPositive)
    (hlittleO : (fun y ↦ (f y + (C / 2) * ‖y‖ ^ 2) - (f x + (C / 2) * ‖x‖ ^ 2) -
        ⟪∇ (fun z ↦ f z + (C / 2) * ‖z‖ ^ 2) x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2)
      =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2)) :
    let ξ : E := ∇ (fun z ↦ f z + (C / 2) * ‖z‖ ^ 2) x - C • x
    let X : E →L[ℝ] E := A - C • ContinuousLinearMap.id ℝ E
    X.IsSymmetric ∧ (∀ v : E, -C * ‖v‖ ^ 2 ≤ ⟪X v, v⟫_ℝ) ∧
      ((fun y ↦ f y - f x - ⟪ξ, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ)
        =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2)) ∧ (ξ, X) ∈ upperSemijet U f x := by
  set w : E → ℝ := fun z ↦ f z + (C / 2) * ‖z‖ ^ 2
  set ξ : E := ∇ w x - C • x; set X : E →L[ℝ] E := A - C • ContinuousLinearMap.id ℝ E
  have hXsymm : X.IsSymmetric := by
    simpa [X, ContinuousLinearMap.toLinearMap_sub] using
      hApos.isSymmetric.sub (fun v₁ v₂ ↦ by simp [real_inner_smul_left, real_inner_smul_right])
  have hXeval : ∀ v : E, ⟪X v, v⟫_ℝ = ⟪A v, v⟫_ℝ - C * ‖v‖ ^ 2 := fun v ↦ by
    rw [show X v = A v - C • v from rfl, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hf_o : (fun y ↦ f y - f x - ⟪ξ, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ)
      =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) := by
    convert hlittleO using 1; ext y
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      conv_lhs => rw [show y = x + (y - x) by abel]; exact norm_add_sq_real x (y - x)
    rw [hXeval (y - x), show ⟪ξ, y - x⟫_ℝ = ⟪∇ w x, y - x⟫_ℝ - C * ⟪x, y - x⟫_ℝ by
      simp [ξ, inner_sub_left, real_inner_smul_left], hsq]; ring
  refine ⟨hXsymm, fun v ↦ by linarith [hXeval v, hApos.inner_nonneg_left v], hf_o,
    mem_upperSemijet_iff.mpr ⟨hx, hXsymm, fun η hη ↦ ?_⟩⟩
  rw [hU.nhdsWithin_eq hx]; filter_upwards [hf_o.bound hη] with y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - x‖)] at hy
  linarith [(abs_le.mp hy).2]

private lemma tendsto_ray_nhdsGT_sc {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (a v : E') : Tendsto (fun t : ℝ ↦ a + t • v) (𝓝[>] 0) (𝓝 a) := by
  simpa using ((show Continuous (fun t : ℝ ↦ a + t • v) by fun_prop).tendsto 0).mono_left
    nhdsWithin_le_nhds

private lemma first_and_second_order_of_perturbed_max_sc {uα vα : E → ℝ} {ε r₁ : ℝ} (hε : 0 < ε)
    {x₀ y₀ x₁ y₁ p q ξ η : E} {X Y : E →L[ℝ] E}
    (hz₁ : WithLp.toLp 2 (x₁, y₁) ∈ ball (WithLp.toLp 2 (x₀, y₀)) r₁)
    (hmax : ∀ z ∈ closedBall (WithLp.toLp 2 (x₀, y₀)) r₁,
      uα (WithLp.ofLp z).1 - vα (WithLp.ofLp z).2 -
          (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2 +
          ⟪p, (WithLp.ofLp z).1⟫_ℝ + ⟪q, (WithLp.ofLp z).2⟫_ℝ ≤
        uα x₁ - vα y₁ - (3 / (2 * ε)) * ‖(x₁ - x₀) - (y₁ - y₀)‖ ^ 2 +
          ⟪p, x₁⟫_ℝ + ⟪q, y₁⟫_ℝ)
    (hu_o : (fun x ↦ uα x - uα x₁ - ⟪ξ, x - x₁⟫_ℝ - (1 / 2 : ℝ) * ⟪X (x - x₁), x - x₁⟫_ℝ)
      =o[𝓝 x₁] (fun x ↦ ‖x - x₁‖ ^ 2))
    (hv_o : (fun y ↦ -(vα y - vα y₁ - ⟪η, y - y₁⟫_ℝ - (1 / 2 : ℝ) * ⟪Y (y - y₁), y - y₁⟫_ℝ))
      =o[𝓝 y₁] (fun y ↦ ‖y - y₁‖ ^ 2)) :
    ξ = (3 / ε) • ((x₁ - x₀) - (y₁ - y₀)) - p ∧
      η = (3 / ε) • ((x₁ - x₀) - (y₁ - y₀)) + q ∧
      ∀ v w : E, ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2 := by
  set d : E := (x₁ - x₀) - (y₁ - y₀); set z₁ : WithLp 2 (E × E) := WithLp.toLp 2 (x₁, y₁)
  have hray_ineq : ∀ (v w : E) {ρ : ℝ}, 0 < ρ → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t * (⟪ξ - (3 / ε) • d + p, v⟫_ℝ + ⟪-η + (3 / ε) • d + q, w⟫_ℝ) +
        (t ^ 2 / 2) * (⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ - (3 / ε) * ‖v - w‖ ^ 2 -
          2 * ρ * (‖v‖ ^ 2 + ‖w‖ ^ 2)) ≤ 0 := fun v w {ρ} hρ ↦ by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_ray_nhdsGT_sc z₁ (WithLp.toLp 2 (v, w))).eventually (isOpen_ball.mem_nhds hz₁),
      (tendsto_ray_nhdsGT_sc x₁ v).eventually (hu_o.bound hρ),
      (tendsto_ray_nhdsGT_sc y₁ w).eventually (hv_o.bound hρ)] with t ht hzb hxu hyv
    have ht0 : 0 < t := ht
    have hm := hmax (z₁ + t • WithLp.toLp 2 (v, w)) (ball_subset_closedBall hzb)
    change uα (x₁ + t • v) - vα (y₁ + t • w) - (3 / (2 * ε)) *
        ‖(x₁ + t • v - x₀) - (y₁ + t • w - y₀)‖ ^ 2 + ⟪p, x₁ + t • v⟫_ℝ + ⟪q, y₁ + t • w⟫_ℝ ≤
      uα x₁ - vα y₁ - (3 / (2 * ε)) * ‖d‖ ^ 2 + ⟪p, x₁⟫_ℝ + ⟪q, y₁⟫_ℝ at hm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x₁ + t • v - x₁‖)] at hxu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y₁ + t • w - y₁‖)] at hyv
    have hxu_lb := (abs_le.mp hxu).1; have hyv_lb := (abs_le.mp hyv).1
    simp only [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow] at hxu_lb hyv_lb
    have hcouple_sq : ‖d + t • (v - w)‖ ^ 2 - ‖d‖ ^ 2 =
        2 * t * ⟪d, v - w⟫_ℝ + t ^ 2 * ‖v - w‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
        mul_pow]; ring
    have hcouple_term : (3 / (2 * ε)) * (‖d + t • (v - w)‖ ^ 2 - ‖d‖ ^ 2) =
        t * ((3 / ε) * ⟪d, v⟫_ℝ - (3 / ε) * ⟪d, w⟫_ℝ) + (t ^ 2 / 2) * ((3 / ε) * ‖v - w‖ ^ 2) := by
      rw [hcouple_sq, inner_sub_right]; field_simp [hε.ne']
    rw [show (x₁ + t • v - x₀) - (y₁ + t • w - y₀) = d + t • (v - w) by
      simp only [d, smul_sub]; abel] at hm
    have hp_diff : ⟪p, x₁ + t • v⟫_ℝ - ⟪p, x₁⟫_ℝ = t * ⟪p, v⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]; ring
    have hq_diff : ⟪q, y₁ + t • w⟫_ℝ - ⟪q, y₁⟫_ℝ = t * ⟪q, w⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]; ring
    rw [inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_add_left, inner_add_left, inner_neg_left, real_inner_smul_left]; linarith
  have hvec0 : ∀ (a : E), (∀ v : E, ∃ c : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t * ⟪a, v⟫_ℝ + (t ^ 2 / 2) * c ≤ 0) → a = 0 := fun a ha ↦ by
    obtain ⟨c, hev⟩ := ha a
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪a, a⟫_ℝ + (c / 2) * t ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, hev] with t ht hta
      exact nonpos_of_mul_nonpos_right (by linarith : t * (⟪a, a⟫_ℝ + (c / 2) * t) ≤ 0) ht
    have hlim : Tendsto (fun t : ℝ ↦ ⟪a, a⟫_ℝ + (c / 2) * t) (𝓝[>] 0) (𝓝 ⟪a, a⟫_ℝ) := by
      simpa using ((show Continuous (fun t : ℝ ↦ ⟪a, a⟫_ℝ + (c / 2) * t) by fun_prop).tendsto
        0).mono_left nhdsWithin_le_nhds
    have hsq : ‖a‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq]; exact le_of_tendsto hlim hle
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg a])
  have h1 : ξ - (3 / ε) • d + p = 0 := hvec0 _ fun v ↦
    ⟨⟪X v, v⟫_ℝ - (3 / ε) * ‖v‖ ^ 2 - 2 * ‖v‖ ^ 2, by
      filter_upwards [hray_ineq v 0 one_pos] with t ht
      simpa [inner_zero_right, map_zero, norm_zero, zero_pow two_ne_zero] using ht⟩
  have h2 : -η + (3 / ε) • d + q = 0 := hvec0 _ fun w ↦
    ⟨-⟪Y w, w⟫_ℝ - (3 / ε) * ‖w‖ ^ 2 - 2 * ‖w‖ ^ 2, by
      filter_upwards [hray_ineq 0 w one_pos] with t ht
      simpa [inner_zero_right, map_zero, norm_zero, zero_pow two_ne_zero] using ht⟩
  refine ⟨by calc ξ = (ξ - (3 / ε) • d + p) + ((3 / ε) • d - p) := by abel
        _ = (3 / ε) • d - p := by rw [h1, zero_add],
    by calc η = -(-η + (3 / ε) • d + q) + ((3 / ε) • d + q) := by abel
        _ = (3 / ε) • d + q := by rw [h2, neg_zero, zero_add], fun v w ↦ ?_⟩
  by_contra hgt; push Not at hgt
  by_cases hvw : ‖v‖ ^ 2 + ‖w‖ ^ 2 = 0
  · have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v, norm_nonneg w])
    have hw0 : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v, norm_nonneg w])
    simp [hv0, hw0] at hgt
  · have hvw_pos : 0 < ‖v‖ ^ 2 + ‖w‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hvw)
    set gap : ℝ := ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ - (3 / ε) * ‖v - w‖ ^ 2
    set ρ : ℝ := gap / (4 * (‖v‖ ^ 2 + ‖w‖ ^ 2))
    have hρ : 0 < ρ := div_pos (sub_pos.mpr hgt) (by positivity)
    have hex : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧
        t * (⟪ξ - (3 / ε) • d + p, v⟫_ℝ + ⟪-η + (3 / ε) • d + q, w⟫_ℝ) +
          (t ^ 2 / 2) * (gap - 2 * ρ * (‖v‖ ^ 2 + ‖w‖ ^ 2)) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, hray_ineq v w hρ] with t ht htw; exact ⟨ht, htw⟩
    obtain ⟨t, ht0, htw⟩ := hex.exists
    rw [h1, h2, inner_zero_left, inner_zero_left, add_zero, mul_zero, zero_add] at htw
    have hnonpos := nonpos_of_mul_nonpos_right htw (by positivity : 0 < t ^ 2 / 2)
    have hmul : 2 * ρ * (‖v‖ ^ 2 + ‖w‖ ^ 2) = gap / 2 := by
      simp only [ρ]; field_simp [hvw_pos.ne']; ring
    linarith [sub_pos.mpr hgt]

end AlexandrovCoupling

/-! ### Section 5: Semicontinuous Normalized Crandall–Ishii Engine -/

section NormalizedEngine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma volume_compl_prod_withLp_eq_zero_sc [MeasurableSpace E] [BorelSpace E]
    {Su Sv : Set E} (hSu : (volume : Measure E) Suᶜ = 0)
    (hSv : (volume : Measure E) Svᶜ = 0) :
    (volume : Measure (WithLp 2 (E × E)))
      ({z : WithLp 2 (E × E) | (WithLp.ofLp z).1 ∈ Su ∧ (WithLp.ofLp z).2 ∈ Sv})ᶜ = 0 := by
  set T : Set (E × E) := (toMeasurable (volume : Measure E) Suᶜ ×ˢ univ) ∪
    (univ ×ˢ toMeasurable (volume : Measure E) Svᶜ)
  have hTm : MeasurableSet T := ((measurableSet_toMeasurable _ _).prod MeasurableSet.univ).union
    (MeasurableSet.univ.prod (measurableSet_toMeasurable _ _))
  have hT0 : (volume : Measure (E × E)) T = 0 := le_antisymm ((measure_union_le _ _).trans <| by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
      measure_toMeasurable, measure_toMeasurable, hSu, hSv, zero_mul, mul_zero, add_zero]) bot_le
  refine measure_mono_null (fun z hz ↦ ?_) <| by
    rw [(WithLp.volume_preserving_ofLp E E).measure_preimage hTm.nullMeasurableSet, hT0]
  simp only [mem_compl_iff, mem_ofPred_eq, not_and_or] at hz
  exact hz.elim (fun h1 ↦ Or.inl ⟨subset_toMeasurable _ _ h1, mem_univ _⟩)
    (fun h2 ↦ Or.inr ⟨mem_univ _, subset_toMeasurable _ _ h2⟩)

private lemma strict_global_max_coupled_supInfConv_sc {uT vT : E → ℝ} {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) {x₀ y₀ : E} (huT : UpperSemicontinuousOn uT (closedBall x₀ r))
    (hvT : LowerSemicontinuousOn vT (closedBall y₀ r)) (huT₀ : uT x₀ = 0) (hvT₀ : vT y₀ = 0)
    (hM₁ : ∀ x ∈ closedBall x₀ r, uT x ≤ r ^ 2 / (2 * ε))
    (hM₂ : ∀ y ∈ closedBall y₀ r, -(r ^ 2 / (2 * ε)) ≤ vT y)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      uT x - vT y ≤ ‖(x - x₀) - (y - y₀)‖ ^ 2 / (2 * ε) - ‖x - x₀‖ ^ 4 - ‖y - y₀‖ ^ 4) :
    ∀ z : WithLp 2 (E × E), z ≠ WithLp.toLp 2 (x₀, y₀) →
      (supConvOn (closedBall x₀ r) uT (ε / 3) (WithLp.ofLp z).1 -
          infConvOn (closedBall y₀ r) vT (ε / 3) (WithLp.ofLp z).2 -
          (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2) <
        (supConvOn (closedBall x₀ r) uT (ε / 3) x₀ -
          infConvOn (closedBall y₀ r) vT (ε / 3) y₀ -
          (3 / (2 * ε)) * ‖(x₀ - x₀) - (y₀ - y₀)‖ ^ 2) := by
  set α : ℝ := ε / 3; have hα : 0 < α := by positivity
  have h2α : ∀ t : ℝ, t / (2 * α) = (3 / (2 * ε)) * t := fun t ↦ by
    simp only [α]; field_simp [hε.ne']
  set z₀ := WithLp.toLp 2 (x₀, y₀)
  set Φ : WithLp 2 (E × E) → ℝ := fun z ↦
    supConvOn (closedBall x₀ r) uT α (WithLp.ofLp z).1 -
      infConvOn (closedBall y₀ r) vT α (WithLp.ofLp z).2 -
      (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2
  have hle : ∀ z : WithLp 2 (E × E), Φ z ≤ 0 ∧ (Φ z = 0 → z = z₀) := fun z ↦ by
    set x := (WithLp.ofLp z).1; set y := (WithLp.ofLp z).2
    obtain ⟨x', hx', hux'⟩ := exists_mem_eq_supConvOn_of_upperSemicontinuousOn
      (isCompact_closedBall x₀ r) ⟨x₀, mem_closedBall_self hr.le⟩ huT α x
    obtain ⟨y', hy', hvy'⟩ := exists_mem_eq_infConvOn_of_lowerSemicontinuousOn
      (isCompact_closedBall y₀ r) ⟨y₀, mem_closedBall_self hr.le⟩ hvT α y
    set a := x - x'; set b := y' - y; set c := (x' - x₀) - (y' - y₀)
    have hsos := sum_of_squares_coupling_identity_sc a b c
    rw [show a + b + c = (x - x₀) - (y - y₀) by simp only [a, b, c]; abel,
      show ‖b‖ = ‖y - y'‖ from norm_sub_rev y' y] at hsos
    have hΦ_eq : Φ z = uT x' - vT y' - (3 / (2 * ε)) * ‖a‖ ^ 2 - (3 / (2 * ε)) * ‖y - y'‖ ^ 2 -
        (3 / (2 * ε)) * ‖(x - x₀) - (y - y₀)‖ ^ 2 := by
      simp only [Φ, hux', hvy', h2α, x, y, a]; ring
    have hbound_sos : Φ z ≤ -‖x' - x₀‖ ^ 4 - ‖y' - y₀‖ ^ 4 -
        (1 / (2 * ε)) * (2 * ‖c + (3 / 2 : ℝ) • (a + b)‖ ^ 2 + (3 / 2 : ℝ) * ‖a - b‖ ^ 2) := by
      have hm := hmax x' hx' y' hy'
      have hdiv : (1 / (2 * ε)) *
            (3 * ‖(x - x₀) - (y - y₀)‖ ^ 2 + 3 * ‖a‖ ^ 2 + 3 * ‖y - y'‖ ^ 2 - ‖c‖ ^ 2) =
          (3 / (2 * ε)) * ‖(x - x₀) - (y - y₀)‖ ^ 2 + (3 / (2 * ε)) * ‖a‖ ^ 2 +
            (3 / (2 * ε)) * ‖y - y'‖ ^ 2 - ‖c‖ ^ 2 / (2 * ε) := by ring
      rw [← hsos, hdiv]; linarith
    have ht1 : 0 ≤ ‖x' - x₀‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
    have ht2 : 0 ≤ ‖y' - y₀‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
    have ht34 : 0 ≤ (1 / (2 * ε)) *
        (2 * ‖c + (3 / 2 : ℝ) • (a + b)‖ ^ 2 + (3 / 2 : ℝ) * ‖a - b‖ ^ 2) := by positivity
    refine ⟨by linarith, fun heq0 ↦ ?_⟩
    have hx'eq : x' = x₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero (by linarith : ‖x' - x₀‖ ^ 4 = 0)))
    have hy'eq : y' = y₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero (by linarith : ‖y' - y₀‖ ^ 4 = 0)))
    have hsum0 : 2 * ‖c + (3 / 2 : ℝ) • (a + b)‖ ^ 2 + (3 / 2 : ℝ) * ‖a - b‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith : (1 / (2 * ε)) * _ ≤ 0) (by positivity))
        (by positivity)
    have hab_add : a + b = 0 := by
      rw [show c = 0 by simp [c, hx'eq, hy'eq], zero_add] at hsum0
      have hsq : ‖(3 / 2 : ℝ) • (a + b)‖ ^ 2 = 0 := by
        linarith [sq_nonneg ‖(3 / 2 : ℝ) • (a + b)‖, sq_nonneg ‖a - b‖]
      exact (smul_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).resolve_left (by norm_num)
    have hab_sub : a - b = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      linarith [sq_nonneg ‖c + (3 / 2 : ℝ) • (a + b)‖, sq_nonneg ‖a - b‖]
    have ha0 : a = 0 := (smul_eq_zero.mp (by
      rw [two_smul, show a + a = (a + b) + (a - b) by abel, hab_add, hab_sub, add_zero] :
      (2 : ℝ) • a = 0)).resolve_left two_ne_zero
    have hb0 : b = 0 := by rw [show b = (a + b) - a by abel, hab_add, ha0, sub_zero]
    have hxeq : x = x₀ := by rw [← hx'eq]; exact sub_eq_zero.mp ha0
    have hyeq : y = y₀ := by rw [← hy'eq]; exact (sub_eq_zero.mp hb0).symm
    exact WithLp.ofLp_injective 2 (Prod.ext hxeq hyeq)
  have hΦ_z₀ : Φ z₀ = 0 := le_antisymm (hle z₀).1 <| by
    have hu0 : 0 ≤ supConvOn (closedBall x₀ r) uT α x₀ :=
      huT₀ ▸ le_supConvOn hα hM₁ (mem_closedBall_self hr.le)
    have hv0 : infConvOn (closedBall y₀ r) vT α y₀ ≤ 0 :=
      hvT₀ ▸ infConvOn_le hα hM₂ (mem_closedBall_self hr.le)
    simp only [Φ, z₀, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]; linarith
  intro z hne; change Φ z < Φ z₀; rw [hΦ_z₀]
  exact lt_of_le_of_ne (hle z).1 fun h0 ↦ hne ((hle z).2 h0)

private lemma crandall_ishii_normalized_step_sc [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {uT vT : E → ℝ} (huT : UpperSemicontinuousOn uT Ω)
    (hvT : LowerSemicontinuousOn vT Ω) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ y₀ : E}
    (hK₁ : closedBall x₀ r ⊆ Ω) (hK₂ : closedBall y₀ r ⊆ Ω) (huT₀ : uT x₀ = 0) (hvT₀ : vT y₀ = 0)
    (huT_le : ∀ x ∈ closedBall x₀ r, uT x ≤ ‖x - x₀‖ ^ 2 / (2 * ε))
    (hvT_ge : ∀ y ∈ closedBall y₀ r, -(‖y - y₀‖ ^ 2 / (2 * ε)) ≤ vT y)
    (hM₁ : ∀ x ∈ closedBall x₀ r, uT x ≤ r ^ 2 / (2 * ε))
    (hM₂ : ∀ y ∈ closedBall y₀ r, -(r ^ 2 / (2 * ε)) ≤ vT y)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      uT x - vT y ≤ ‖(x - x₀) - (y - y₀)‖ ^ 2 / (2 * ε) - ‖x - x₀‖ ^ 4 - ‖y - y₀‖ ^ 4)
    (k : ℕ) :
    ∃ (x' y' ξ η : E) (X Y : E →L[ℝ] E),
      ‖x' - x₀‖ ≤ 4 / ((k : ℝ) + 1) ∧ ‖y' - y₀‖ ≤ 4 / ((k : ℝ) + 1) ∧
      ‖ξ‖ ≤ (6 / ε + 1) / ((k : ℝ) + 1) ∧ ‖η‖ ≤ (6 / ε + 1) / ((k : ℝ) + 1) ∧
      -(3 / (2 * ε)) * (1 / ((k : ℝ) + 1)) ^ 2 ≤ uT x' ∧
      vT y' ≤ (3 / (2 * ε)) * (1 / ((k : ℝ) + 1)) ^ 2 ∧
      (ξ, X) ∈ upperSemijet Ω uT x' ∧ (η, Y) ∈ lowerSemijet Ω vT y' ∧
      ‖X‖ ≤ 3 / ε ∧ ‖Y‖ ≤ 3 / ε ∧
      ∀ v w : E, -(3 / ε) * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ∧
        ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2 := by
  set α : ℝ := ε / 3; have hα : 0 < α := by positivity
  have h2α : ∀ t : ℝ, t / (2 * α) = (3 / (2 * ε)) * t := fun t ↦ by
    simp only [α]; field_simp [hε.ne']
  set K₁ := closedBall x₀ r; set K₂ := closedBall y₀ r
  set uα := supConvOn K₁ uT α; set vα := infConvOn K₂ vT α; set z₀ := WithLp.toLp 2 (x₀, y₀)
  set Φ : WithLp 2 (E × E) → ℝ := fun z ↦
    uα (WithLp.ofLp z).1 - vα (WithLp.ofLp z).2 -
      (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2
  have hconv_u : ConvexOn ℝ univ (fun x ↦ uα x + ((3 / ε) / 2) * ‖x‖ ^ 2) := by
    convert convexOn_supConvOn_add_sq ⟨x₀, mem_closedBall_self hr.le⟩ hα hM₁ using 1
    ext x; rw [h2α]; ring
  have hconv_v : ConvexOn ℝ univ (fun y ↦ (-vα y) + ((3 / ε) / 2) * ‖y‖ ^ 2) := by
    convert (concaveOn_infConvOn_sub_sq ⟨y₀, mem_closedBall_self hr.le⟩ hα hM₂).neg using 1
    ext y; simp only [Pi.neg_apply]; rw [h2α]; ring
  have hconv_Φ : ConvexOn ℝ univ (fun z : WithLp 2 (E × E) ↦ Φ z + ((9 / ε) / 2) * ‖z‖ ^ 2) := by
    have h1 : ConvexOn ℝ univ (fun z : WithLp 2 (E × E) ↦
        uα (WithLp.ofLp z).1 + ((3 / ε) / 2) * ‖(WithLp.ofLp z).1‖ ^ 2) :=
      ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ hconv_u.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    have h2 : ConvexOn ℝ univ (fun z : WithLp 2 (E × E) ↦
        (-vα (WithLp.ofLp z).2) + ((3 / ε) / 2) * ‖(WithLp.ofLp z).2‖ ^ 2) :=
      ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ hconv_v.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    convert (h1.add h2).add (convexOn_coupling_quadratic_sc hε x₀ y₀) using 1; ext z
    have hzn : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 z
    dsimp only [Pi.add_apply, Φ]; rw [hzn]; ring
  set wu : E → ℝ := fun x ↦ uα x + ((3 / ε) / 2) * ‖x‖ ^ 2
  set wv : E → ℝ := fun y ↦ (-vα y) + ((3 / ε) / 2) * ‖y‖ ^ 2
  set Su : Set E := {x | DifferentiableAt ℝ wu x ∧ ∃! A : E →L[ℝ] E, A.IsPositive ∧
    (fun y ↦ wu y - wu x - ⟪∇ wu x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2)
      =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2)}
  set Sv : Set E := {y | DifferentiableAt ℝ wv y ∧ ∃! B : E →L[ℝ] E, B.IsPositive ∧
    (fun z ↦ wv z - wv y - ⟪∇ wv y, z - y⟫_ℝ - ⟪B (z - y), z - y⟫_ℝ / 2)
      =o[𝓝 y] (fun z ↦ ‖z - y‖ ^ 2)}
  have hS_null := volume_compl_prod_withLp_eq_zero_sc (Su := Su) (Sv := Sv)
    (ae_iff.mp <| by
      filter_upwards [hconv_u.ae_existsUnique_isPositive_isLittleO (μ := volume)] with x hx
      exact hx (mem_univ x))
    (ae_iff.mp <| by
      filter_upwards [hconv_v.ae_existsUnique_isPositive_isLittleO (μ := volume)] with y hy
      exact hy (mem_univ y))
  set rk := min (r / 4) (1 / ((k : ℝ) + 1)); set δk : ℝ := 1 / ((k : ℝ) + 1)
  have hpos := jensen_lemma_inter_measure_pos (μ := volume) (C := 9 / ε) (by positivity)
    hconv_Φ (lt_min (by positivity) (by positivity) : 0 < rk) (by positivity : 0 < δk)
    (fun z _ hne ↦ strict_global_max_coupled_supInfConv_sc hε hr (huT.mono hK₁) (hvT.mono hK₂)
      huT₀ hvT₀ hM₁ hM₂ hmax z hne) hS_null
  obtain ⟨zk, ⟨hzk_pm, hxk_Su, hyk_Sv⟩⟩ := nonempty_of_measure_ne_zero hpos.ne'
  obtain ⟨hzk_ball, wk, hwk_ball, hzk_max⟩ := mem_perturbedMaximizers_iff.mp hzk_pm
  set xk := (WithLp.ofLp zk).1; set yk := (WithLp.ofLp zk).2
  set pk := (WithLp.ofLp wk).1; set qk := (WithLp.ofLp wk).2
  have hcoord : ∀ z : WithLp 2 (E × E), ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ ∧ ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ :=
    fun z ↦ by
      have hsq : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 z
      exact ⟨le_of_sq_le_sq (by linarith [sq_nonneg ‖(WithLp.ofLp z).2‖]) (norm_nonneg _),
        le_of_sq_le_sq (by linarith [sq_nonneg ‖(WithLp.ofLp z).1‖]) (norm_nonneg _)⟩
  have hzk_norm : ‖zk - z₀‖ < rk := by rwa [mem_ball, dist_eq_norm] at hzk_ball
  have hxk_dist : ‖xk - x₀‖ < rk := (hcoord (zk - z₀)).1.trans_lt hzk_norm
  have hyk_dist : ‖yk - y₀‖ < rk := (hcoord (zk - z₀)).2.trans_lt hzk_norm
  have hwk_norm : ‖wk‖ ≤ δk := by simpa [mem_closedBall, dist_zero_right] using hwk_ball
  have hxk_ball : xk ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm]; exact hxk_dist.trans_le ((min_le_left _ _).trans (by linarith))
  have hyk_ball : yk ∈ ball y₀ r := by
    rw [mem_ball, dist_eq_norm]; exact hyk_dist.trans_le ((min_le_left _ _).trans (by linarith))
  obtain ⟨-, A, ⟨hApos, hAo⟩, -⟩ := hxk_Su; obtain ⟨-, B, ⟨hBpos, hBo⟩, -⟩ := hyk_Sv
  obtain ⟨hXsymm, hXlow, hu_o, hjet_uα⟩ :=
    upperSemijet_of_alexandrov_sc (f := uα) (C := 3 / ε) isOpen_ball hxk_ball hApos hAo
  obtain ⟨hYneg_symm, hYneg_low, hvneg_o, hjet_vα_neg⟩ :=
    upperSemijet_of_alexandrov_sc (f := -vα) (C := 3 / ε) isOpen_ball hyk_ball hBpos hBo
  set ξk := ∇ wu xk - (3 / ε) • xk; set Xk := A - (3 / ε) • ContinuousLinearMap.id ℝ E
  set ηk := -(∇ wv yk - (3 / ε) • yk); set Yk := -(B - (3 / ε) • ContinuousLinearMap.id ℝ E)
  have hYsymm : Yk.IsSymmetric := fun v w ↦ by
    have h := hYneg_symm v w
    simp only [Yk, ContinuousLinearMap.coe_coe, _root_.neg_apply, inner_neg_left,
      inner_neg_right] at h ⊢; exact congrArg Neg.neg h
  have hYhigh : ∀ w : E, ⟪Yk w, w⟫_ℝ ≤ (3 / ε) * ‖w‖ ^ 2 := fun w ↦ by
    have h := hYneg_low w; simp only [Yk, _root_.neg_apply, inner_neg_left]; linarith
  have hjet_vα : (ηk, Yk) ∈ lowerSemijet (ball y₀ r) vα yk := by
    rw [mem_lowerSemijet_iff_neg_mem_upperSemijet]; simpa [ηk, Yk] using hjet_vα_neg
  have hv_o : (fun y ↦ -(vα y - vα yk - ⟪ηk, y - yk⟫_ℝ -
      (1 / 2 : ℝ) * ⟪Yk (y - yk), y - yk⟫_ℝ)) =o[𝓝 yk] (fun y ↦ ‖y - yk‖ ^ 2) := by
    convert hvneg_o using 1; ext y
    have hwv_eq : (fun z ↦ (-vα) z + 3 / ε / 2 * ‖z‖ ^ 2) = wv := rfl
    rw [hwv_eq]; simp only [Pi.neg_apply, ηk, Yk, inner_neg_left, _root_.neg_apply]; ring
  have hzk_max' : ∀ z ∈ closedBall z₀ rk,
      uα (WithLp.ofLp z).1 - vα (WithLp.ofLp z).2 -
          (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2 +
          ⟪pk, (WithLp.ofLp z).1⟫_ℝ + ⟪qk, (WithLp.ofLp z).2⟫_ℝ ≤
        uα xk - vα yk - (3 / (2 * ε)) * ‖(xk - x₀) - (yk - y₀)‖ ^ 2 +
          ⟪pk, xk⟫_ℝ + ⟪qk, yk⟫_ℝ := fun z hz ↦ by
    have h := hzk_max z hz; simp only [Φ, WithLp.prod_inner_apply] at h; linarith
  obtain ⟨hξ_eq, hη_eq, hquad_up⟩ :=
    first_and_second_order_of_perturbed_max_sc hε hzk_ball hzk_max' hu_o hv_o
  have hxk_k : ‖xk - x₀‖ ≤ 1 / ((k : ℝ) + 1) := hxk_dist.le.trans (min_le_right _ _)
  have hyk_k : ‖yk - y₀‖ ≤ 1 / ((k : ℝ) + 1) := hyk_dist.le.trans (min_le_right _ _)
  have hd_norm : ‖(xk - x₀) - (yk - y₀)‖ ≤ 2 / ((k : ℝ) + 1) := by
    have h2k : 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) := by ring
    linarith [norm_sub_le (xk - x₀) (yk - y₀)]
  have hsum_k : (3 / ε) * (2 / ((k : ℝ) + 1)) + δk = (6 / ε + 1) / ((k : ℝ) + 1) := by
    simp [δk]; ring
  have hξ_norm : ‖ξk‖ ≤ (6 / ε + 1) / ((k : ℝ) + 1) := by
    rw [hξ_eq]; refine (norm_sub_le _ _).trans <| (add_le_add ?_
      ((hcoord wk).1.trans hwk_norm)).trans hsum_k.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 3 / ε)]
    exact mul_le_mul_of_nonneg_left hd_norm (by positivity)
  have hη_norm : ‖ηk‖ ≤ (6 / ε + 1) / ((k : ℝ) + 1) := by
    rw [hη_eq]; refine (norm_add_le _ _).trans <| (add_le_add ?_
      ((hcoord wk).2.trans hwk_norm)).trans hsum_k.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 3 / ε)]
    exact mul_le_mul_of_nonneg_left hd_norm (by positivity)
  have hX_opNorm : ‖Xk‖ ≤ 3 / ε := opNorm_le_of_isSymmetric_quad hXsymm (by positivity) fun v ↦
    abs_le.mpr ⟨by linarith [hXlow v], by simpa using hquad_up v 0⟩
  have hY_opNorm : ‖Yk‖ ≤ 3 / ε := opNorm_le_of_isSymmetric_quad hYsymm (by positivity) fun w ↦
    abs_le.mpr ⟨by have h := hquad_up 0 w; simp at h; linarith, hYhigh w⟩
  obtain ⟨x'k, hx'k_K₁, hux'k⟩ := exists_mem_eq_supConvOn_of_upperSemicontinuousOn
    (isCompact_closedBall x₀ r) ⟨x₀, mem_closedBall_self hr.le⟩ (huT.mono hK₁) α xk
  obtain ⟨y'k, hy'k_K₂, hvy'k⟩ := exists_mem_eq_infConvOn_of_lowerSemicontinuousOn
    (isCompact_closedBall y₀ r) ⟨y₀, mem_closedBall_self hr.le⟩ (hvT.mono hK₂) α yk
  have hx'k_disp : ‖x'k - x₀‖ ≤ 4 * ‖xk - x₀‖ := norm_sub_le_four_mul_of_eq_supConvOn_sc hε
    (mem_closedBall_self hr.le) hx'k_K₁ hM₁ huT₀ huT_le hux'k
  have hy'k_disp : ‖y'k - y₀‖ ≤ 4 * ‖yk - y₀‖ := by
    refine norm_sub_le_four_mul_of_eq_supConvOn_sc (f := -vT) (M := r ^ 2 / (2 * ε)) hε
      (mem_closedBall_self hr.le) hy'k_K₂
      (fun y hy ↦ by simp only [Pi.neg_apply]; linarith [hM₂ y hy]) (by simp [hvT₀])
      (fun y hy ↦ by simp only [Pi.neg_apply]; linarith [hvT_ge y hy]) ?_
    rw [infConvOn_def] at hvy'k; simp only [Pi.neg_apply]; linarith
  have hx'k_ball : x'k ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm]; linarith [hxk_dist.trans_le (min_le_left _ _)]
  have hy'k_ball : y'k ∈ ball y₀ r := by
    rw [mem_ball, dist_eq_norm]; linarith [hyk_dist.trans_le (min_le_left _ _)]
  have hu_lb : -(3 / (2 * ε)) * (1 / ((k : ℝ) + 1)) ^ 2 ≤ uT x'k := by
    have hsub := sub_sq_le_supConvOn hα hM₁ (x := xk) (mem_closedBall_self hr.le)
    rw [huT₀, zero_sub, hux'k, h2α, h2α] at hsub
    have hq1 : 0 ≤ (3 / (2 * ε)) * ‖xk - x'k‖ ^ 2 := by positivity
    have hq3 : (3 / (2 * ε)) * ‖xk - x₀‖ ^ 2 ≤ (3 / (2 * ε)) * (1 / ((k : ℝ) + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxk_k 2) (by positivity)
    linarith
  have hv_ub : vT y'k ≤ (3 / (2 * ε)) * (1 / ((k : ℝ) + 1)) ^ 2 := by
    have hinf := infConvOn_le_add_sq hα hM₂ (x := yk) (mem_closedBall_self hr.le)
    rw [hvT₀, zero_add, hvy'k, h2α, h2α] at hinf
    have hq1 : 0 ≤ (3 / (2 * ε)) * ‖yk - y'k‖ ^ 2 := by positivity
    have hq3 : (3 / (2 * ε)) * ‖yk - y₀‖ ^ 2 ≤ (3 / (2 * ε)) * (1 / ((k : ℝ) + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyk_k 2) (by positivity)
    linarith
  have hjet_uT_b := (mem_upperSemijet_of_supConvOn isOpen_ball ball_subset_closedBall hα hM₁
    hx'k_ball hux'k hjet_uα).2.1
  have hjet_vT_b := (mem_lowerSemijet_of_infConvOn isOpen_ball ball_subset_closedBall hα hM₂
    hy'k_ball hvy'k hjet_vα).2.1
  have hjet_uT : (ξk, Xk) ∈ upperSemijet Ω uT x'k := by
    rw [mem_upperSemijet_iff] at hjet_uT_b ⊢
    have hx'Ω : x'k ∈ Ω := hK₁ (ball_subset_closedBall hx'k_ball)
    refine ⟨hx'Ω, hjet_uT_b.2.1, fun ρ hρ ↦ ?_⟩
    have h := hjet_uT_b.2.2 ρ hρ
    rwa [isOpen_ball.nhdsWithin_eq hx'k_ball, ← hΩ.nhdsWithin_eq hx'Ω] at h
  have hjet_vT : (ηk, Yk) ∈ lowerSemijet Ω vT y'k := by
    rw [mem_lowerSemijet_iff] at hjet_vT_b ⊢
    have hy'Ω : y'k ∈ Ω := hK₂ (ball_subset_closedBall hy'k_ball)
    refine ⟨hy'Ω, hjet_vT_b.2.1, fun ρ hρ ↦ ?_⟩
    have h := hjet_vT_b.2.2 ρ hρ
    rwa [isOpen_ball.nhdsWithin_eq hy'k_ball, ← hΩ.nhdsWithin_eq hy'Ω] at h
  have h4k : 4 * (1 / ((k : ℝ) + 1)) = 4 / ((k : ℝ) + 1) := by ring
  exact ⟨x'k, y'k, ξk, ηk, Xk, Yk, by linarith, by linarith, hξ_norm, hη_norm,
    hu_lb, hv_ub, hjet_uT, hjet_vT, hX_opNorm, hY_opNorm,
    fun v w ↦ ⟨by linarith [hXlow v, hYhigh w], hquad_up v w⟩⟩

private lemma crandall_ishii_normalized_usc_lsc {Ω : Set E} (hΩ : IsOpen Ω)
    {uT vT : E → ℝ} (huT : UpperSemicontinuousOn uT Ω) (hvT : LowerSemicontinuousOn vT Ω)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ y₀ : E}
    (hK₁ : closedBall x₀ r ⊆ Ω) (hK₂ : closedBall y₀ r ⊆ Ω) (huT₀ : uT x₀ = 0) (hvT₀ : vT y₀ = 0)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      uT x - vT y ≤ ‖(x - x₀) - (y - y₀)‖ ^ 2 / (2 * ε) - ‖x - x₀‖ ^ 4 - ‖y - y₀‖ ^ 4) :
    ∃ X Y : E →L[ℝ] E,
      (0, X) ∈ closedUpperSemijet Ω uT x₀ ∧ (0, Y) ∈ closedLowerSemijet Ω vT y₀ ∧
      ∀ v w : E, -(3 / ε) * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ∧
        ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2 := by
  let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  have hx₀K₁ : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr.le
  have hy₀K₂ : y₀ ∈ closedBall y₀ r := mem_closedBall_self hr.le
  have huT_le : ∀ x ∈ closedBall x₀ r, uT x ≤ ‖x - x₀‖ ^ 2 / (2 * ε) := fun x hx ↦ by
    have h := hmax x hx y₀ hy₀K₂
    simp only [hvT₀, sub_zero, sub_self, norm_zero, zero_pow (by norm_num : 4 ≠ 0)] at h
    linarith [pow_nonneg (norm_nonneg (x - x₀)) 4]
  have hvT_ge : ∀ y ∈ closedBall y₀ r, -(‖y - y₀‖ ^ 2 / (2 * ε)) ≤ vT y := fun y hy ↦ by
    have h := hmax x₀ hx₀K₁ y hy
    simp only [huT₀, zero_sub, sub_self, norm_zero, norm_neg, zero_pow (by norm_num : 4 ≠ 0)] at h
    linarith [pow_nonneg (norm_nonneg (y - y₀)) 4]
  have hM₁ : ∀ x ∈ closedBall x₀ r, uT x ≤ r ^ 2 / (2 * ε) := fun x hx ↦ (huT_le x hx).trans <|
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (by simpa [mem_closedBall, dist_eq_norm] using hx) 2)
      (by positivity)
  have hM₂ : ∀ y ∈ closedBall y₀ r, -(r ^ 2 / (2 * ε)) ≤ vT y := fun y hy ↦ by
    have hdiv : ‖y - y₀‖ ^ 2 / (2 * ε) ≤ r ^ 2 / (2 * ε) := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (by simpa [mem_closedBall, dist_eq_norm] using hy) 2)
      (by positivity)
    linarith [hvT_ge y hy]
  choose xs ys ξs ηs Xs Ys hxs_b hys_b hξs_b hηs_b hu_lb hv_ub hjet_u hjet_v hXs_b hYs_b hquad_s
    using crandall_ishii_normalized_step_sc hΩ huT hvT hε hr hK₁ hK₂ huT₀ hvT₀ huT_le hvT_ge
      hM₁ hM₂ hmax
  obtain ⟨⟨X, Y⟩, -, φ, hφ_mono, hφ_lim⟩ :=
    ((isCompact_closedBall (0 : E →L[ℝ] E) (3 / ε)).prod
      (isCompact_closedBall (0 : E →L[ℝ] E) (3 / ε))).tendsto_subseq
      (x := fun k ↦ (Xs k, Ys k)) fun k ↦
        ⟨by simpa [mem_closedBall, dist_zero_right] using hXs_b k,
          by simpa [mem_closedBall, dist_zero_right] using hYs_b k⟩
  have hX_lim : Tendsto (fun j ↦ Xs (φ j)) atTop (𝓝 X) := (continuous_fst.tendsto _).comp hφ_lim
  have hY_lim : Tendsto (fun j ↦ Ys (φ j)) atTop (𝓝 Y) := (continuous_snd.tendsto _).comp hφ_lim
  have hinv_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hxsφ : Tendsto (fun j ↦ xs (φ j)) atTop (𝓝 x₀) := (tendsto_sub_nhds_zero_iff.mp
    (squeeze_zero_norm hxs_b (by simpa [div_eq_mul_inv] using hinv_lim.const_mul 4))).comp
    hφ_mono.tendsto_atTop
  have hysφ : Tendsto (fun j ↦ ys (φ j)) atTop (𝓝 y₀) := (tendsto_sub_nhds_zero_iff.mp
    (squeeze_zero_norm hys_b (by simpa [div_eq_mul_inv] using hinv_lim.const_mul 4))).comp
    hφ_mono.tendsto_atTop
  have hξsφ : Tendsto (fun j ↦ ξs (φ j)) atTop (𝓝 0) := (squeeze_zero_norm hξs_b
    (by simpa [div_eq_mul_inv] using hinv_lim.const_mul (6 / ε + 1))).comp hφ_mono.tendsto_atTop
  have hηsφ : Tendsto (fun j ↦ ηs (φ j)) atTop (𝓝 0) := (squeeze_zero_norm hηs_b
    (by simpa [div_eq_mul_inv] using hinv_lim.const_mul (6 / ε + 1))).comp hφ_mono.tendsto_atTop
  have hx₀Ω : x₀ ∈ Ω := hK₁ hx₀K₁; have hy₀Ω : y₀ ∈ Ω := hK₂ hy₀K₂
  have hxs_within : Tendsto (fun j ↦ xs (φ j)) atTop (𝓝[Ω] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxsφ
      (.of_forall fun j ↦ (mem_upperSemijet_iff.mp (hjet_u (φ j))).1)
  have hys_within : Tendsto (fun j ↦ ys (φ j)) atTop (𝓝[Ω] y₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hysφ
      (.of_forall fun j ↦ (mem_lowerSemijet_iff.mp (hjet_v (φ j))).1)
  have hinvφ_sq : Tendsto (fun j ↦ (1 / (((φ j : ℝ) + 1))) ^ 2) atTop (𝓝 0) := by
    simpa using (hinv_lim.comp hφ_mono.tendsto_atTop).pow 2
  have huT_lim : Tendsto (fun j ↦ uT (xs (φ j))) atTop (𝓝 (uT x₀)) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ hxs_within.eventually (huT x₀ hx₀Ω b hb)⟩
    have hlow : Tendsto (fun j ↦ -(3 / (2 * ε)) * (1 / (((φ j : ℝ) + 1))) ^ 2) atTop
        (𝓝 (uT x₀)) := by simpa [huT₀] using hinvφ_sq.const_mul (-(3 / (2 * ε)))
    exact (hlow.eventually (Ioi_mem_nhds ha)).mono fun j hj ↦ hj.trans_le (hu_lb (φ j))
  have hvT_lim : Tendsto (fun j ↦ vT (ys (φ j))) atTop (𝓝 (vT y₀)) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ hys_within.eventually (hvT y₀ hy₀Ω a ha), fun b hb ↦ ?_⟩
    have hup : Tendsto (fun j ↦ (3 / (2 * ε)) * (1 / (((φ j : ℝ) + 1))) ^ 2) atTop
        (𝓝 (vT y₀)) := by simpa [hvT₀] using hinvφ_sq.const_mul (3 / (2 * ε))
    exact (hup.eventually (Iio_mem_nhds hb)).mono fun j hj ↦ (hv_ub (φ j)).trans_lt hj
  have hXsymm : X.IsSymmetric :=
    isSymmetric_of_tendsto (fun j ↦ (mem_upperSemijet_iff.mp (hjet_u (φ j))).2.1) hX_lim
  have hYsymm : Y.IsSymmetric :=
    isSymmetric_of_tendsto (fun j ↦ (mem_lowerSemijet_iff.mp (hjet_v (φ j))).2.1) hY_lim
  refine ⟨X, Y, mem_closedUpperSemijet_iff.mpr ⟨hx₀Ω, hXsymm, fun j ↦ xs (φ j),
      fun j ↦ ξs (φ j), fun j ↦ Xs (φ j), fun j ↦ hjet_u (φ j), hxsφ, huT_lim, hξsφ, hX_lim⟩,
    mem_closedLowerSemijet_iff.mpr ⟨hy₀Ω, hYsymm, fun j ↦ ys (φ j),
      fun j ↦ ηs (φ j), fun j ↦ Ys (φ j), fun j ↦ hjet_v (φ j), hysφ, hvT_lim, hηsφ, hY_lim⟩,
    fun v w ↦ ?_⟩
  have hlim_quad : Tendsto (fun j ↦ ⟪Xs (φ j) v, v⟫_ℝ - ⟪Ys (φ j) w, w⟫_ℝ) atTop
      (𝓝 (⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ)) :=
    ((((ContinuousLinearMap.apply ℝ E v).continuous.tendsto X).comp hX_lim).inner
      tendsto_const_nhds).sub
      ((((ContinuousLinearMap.apply ℝ E w).continuous.tendsto Y).comp hY_lim).inner
        tendsto_const_nhds)
  exact ⟨ge_of_tendsto hlim_quad (.of_forall fun j ↦ (hquad_s (φ j) v w).1),
    le_of_tendsto hlim_quad (.of_forall fun j ↦ (hquad_s (φ j) v w).2)⟩

end NormalizedEngine

/-! ### Section 6: Semicontinuous Crandall–Ishii Lemma and Loewner Corollaries -/

section SemicontinuousCrandallIshii

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Semicontinuous Crandall–Ishii Lemma (quadratic coupling)**: let `E` be a
finite-dimensional real inner product space, `Ω ⊆ E` open, `u : E → ℝ` upper semicontinuous on
`Ω`, `v : E → ℝ` lower semicontinuous on `Ω`, `ε > 0`, and `r > 0` with
$\overline{B}(x_0, r) \subseteq \Omega$ and $\overline{B}(y_0, r) \subseteq \Omega$. If $(x_0, y_0)$
maximizes $(x, y) \mapsto u(x) - v(y) - \frac{1}{2\varepsilon}\|x - y\|^2$ on
$\overline{B}(x_0, r) \times \overline{B}(y_0, r)$, then setting $p = \varepsilon^{-1}(x_0 - y_0)$,
there exist symmetric operators $X, Y \in \mathcal{L}(E)$ such that:
1. $(p, X) \in \overline{J}^{2,+}_\Omega u(x_0)$,
2. $(p, Y) \in \overline{J}^{2,-}_\Omega v(y_0)$, and
3. $-\frac{3}{\varepsilon}(\|v\|^2 + \|w\|^2) \le \langle X v, v\rangle - \langle Y w, w\rangle
   \le \frac{3}{\varepsilon}\|v - w\|^2$ for all $v, w \in E$. -/
theorem crandall_ishii_quadratic_usc_lsc {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : UpperSemicontinuousOn u Ω) (hv : LowerSemicontinuousOn v Ω)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ y₀ : E}
    (hK₁ : closedBall x₀ r ⊆ Ω) (hK₂ : closedBall y₀ r ⊆ Ω)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      u x - v y - ‖x - y‖ ^ 2 / (2 * ε) ≤ u x₀ - v y₀ - ‖x₀ - y₀‖ ^ 2 / (2 * ε)) :
    ∃ X Y : E →L[ℝ] E,
      ((1 / ε) • (x₀ - y₀), X) ∈ closedUpperSemijet Ω u x₀ ∧
      ((1 / ε) • (x₀ - y₀), Y) ∈ closedLowerSemijet Ω v y₀ ∧
      ∀ v w : E, -(3 / ε) * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ∧
        ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2 := by
  set p₀ : E := (1 / ε) • (x₀ - y₀)
  set uT : E → ℝ := fun x ↦ u x - u x₀ - ⟪p₀, x - x₀⟫_ℝ - ‖x - x₀‖ ^ 4
  set vT : E → ℝ := fun y ↦ v y - v y₀ - ⟪p₀, y - y₀⟫_ℝ + ‖y - y₀‖ ^ 4
  have huT_usc : UpperSemicontinuousOn uT Ω := by
    have hcont : Continuous (fun x : E ↦ -u x₀ - ⟪p₀, x - x₀⟫_ℝ - ‖x - x₀‖ ^ 4) := by
      have hsub : Continuous (fun x : E ↦ x - x₀) := continuous_id.sub continuous_const
      exact ((continuous_const.sub ((innerSL ℝ p₀).continuous.comp hsub)).sub (hsub.norm.pow 4))
    convert hu.add hcont.continuousOn.upperSemicontinuousOn using 1; ext x; ring
  have hvT_lsc : LowerSemicontinuousOn vT Ω := by
    have hcont : Continuous (fun y : E ↦ -v y₀ - ⟪p₀, y - y₀⟫_ℝ + ‖y - y₀‖ ^ 4) := by
      have hsub : Continuous (fun y : E ↦ y - y₀) := continuous_id.sub continuous_const
      exact ((continuous_const.sub ((innerSL ℝ p₀).continuous.comp hsub)).add (hsub.norm.pow 4))
    convert hv.add hcont.continuousOn.lowerSemicontinuousOn using 1; ext y; ring
  have hmax_norm : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      uT x - vT y ≤ ‖(x - x₀) - (y - y₀)‖ ^ 2 / (2 * ε) - ‖x - x₀‖ ^ 4 - ‖y - y₀‖ ^ 4 := by
    intro x hx y hy; have hm := hmax x hx y hy
    have hid : ‖x - y‖ ^ 2 - ‖x₀ - y₀‖ ^ 2 - 2 * ⟪x₀ - y₀, (x - x₀) - (y - y₀)⟫_ℝ =
        ‖(x - x₀) - (y - y₀)‖ ^ 2 := by
      rw [show x - y = (x₀ - y₀) + ((x - x₀) - (y - y₀)) by abel, norm_add_sq_real]; ring
    have hp : ⟪p₀, x - x₀⟫_ℝ - ⟪p₀, y - y₀⟫_ℝ =
        (2 * ⟪x₀ - y₀, (x - x₀) - (y - y₀)⟫_ℝ) / (2 * ε) := by
      rw [← inner_sub_right, show p₀ = (1 / ε) • (x₀ - y₀) from rfl, real_inner_smul_left]
      field_simp [hε.ne']
    have hdiv : ‖x - y‖ ^ 2 / (2 * ε) - ‖x₀ - y₀‖ ^ 2 / (2 * ε) =
        ⟪p₀, x - x₀⟫_ℝ - ⟪p₀, y - y₀⟫_ℝ + ‖(x - x₀) - (y - y₀)‖ ^ 2 / (2 * ε) := by
      rw [hp, ← sub_div, ← add_div]; congr 1; linarith
    simp only [uT, vT]; linarith
  obtain ⟨X, Y, hX, hY, hquad⟩ :=
    crandall_ishii_normalized_usc_lsc hΩ huT_usc hvT_lsc hε hr hK₁ hK₂ (by simp [uT])
      (by simp [vT]) hmax_norm
  exact ⟨X, Y, by simpa [p₀] using mem_closedUpperSemijet_of_sub_linear_quartic_sc hX,
    by simpa [p₀] using mem_closedLowerSemijet_of_sub_linear_add_quartic_sc hY, hquad⟩

/-- **The Semicontinuous Crandall–Ishii Lemma (`IsLocalMaxOn` formulation)**: equivalent version
of `crandall_ishii_quadratic_usc_lsc` assuming that $(x_0, y_0) \in \Omega \times \Omega$ is a
local maximizer of $(x, y) \mapsto u(x) - v(y) - \frac{1}{2\varepsilon}\|x - y\|^2$ on
$\Omega \times \Omega$. -/
theorem crandall_ishii_quadratic_of_isLocalMaxOn_usc_lsc {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : UpperSemicontinuousOn u Ω) (hv : LowerSemicontinuousOn v Ω)
    {ε : ℝ} (hε : 0 < ε) {x₀ y₀ : E} (hx₀ : x₀ ∈ Ω) (hy₀ : y₀ ∈ Ω)
    (hloc : IsLocalMaxOn (fun z : E × E ↦ u z.1 - v z.2 - ‖z.1 - z.2‖ ^ 2 / (2 * ε))
      (Ω ×ˢ Ω) (x₀, y₀)) :
    ∃ X Y : E →L[ℝ] E,
      ((1 / ε) • (x₀ - y₀), X) ∈ closedUpperSemijet Ω u x₀ ∧
      ((1 / ε) • (x₀ - y₀), Y) ∈ closedLowerSemijet Ω v y₀ ∧
      ∀ v w : E, -(3 / ε) * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ∧
        ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2 := by
  have hmem : (x₀, y₀) ∈ Ω ×ˢ Ω := ⟨hx₀, hy₀⟩
  have hloc_nhds : ∀ᶠ z in 𝓝 (x₀, y₀),
      u z.1 - v z.2 - ‖z.1 - z.2‖ ^ 2 / (2 * ε) ≤
        u x₀ - v y₀ - ‖x₀ - y₀‖ ^ 2 / (2 * ε) := by
    rw [← (hΩ.prod hΩ).nhdsWithin_eq hmem]; exact hloc
  have hopen_nhds : ∀ᶠ z in 𝓝 (x₀, y₀), z ∈ Ω ×ˢ Ω := (hΩ.prod hΩ).mem_nhds hmem
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp (hopen_nhds.and hloc_nhds)
  have hK₁ : closedBall x₀ (R / 2) ⊆ Ω := fun x hx ↦
    (hball (show dist (x, y₀) (x₀, y₀) < R by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact (mem_closedBall.mp hx).trans_lt (half_lt_self hR))).1.1
  have hK₂ : closedBall y₀ (R / 2) ⊆ Ω := fun y hy ↦
    (hball (show dist (x₀, y) (x₀, y₀) < R by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact (mem_closedBall.mp hy).trans_lt (half_lt_self hR))).1.2
  refine crandall_ishii_quadratic_usc_lsc hΩ hu hv hε (half_pos hR) hK₁ hK₂ fun x hx y hy ↦ ?_
  exact (hball (show dist (x, y) (x₀, y₀) < R by
    rw [Prod.dist_eq]; exact max_lt ((mem_closedBall.mp hx).trans_lt (half_lt_self hR))
      ((mem_closedBall.mp hy).trans_lt (half_lt_self hR)))).2

/-- **Loewner-order corollary of the semicontinuous Crandall–Ishii lemma**: under the hypotheses
of `crandall_ishii_quadratic_usc_lsc`, there exist symmetric $X, Y \in \mathcal{L}(E)$ with
$(\varepsilon^{-1}(x_0 - y_0), X) \in \overline{J}^{2,+}_\Omega u(x_0)$,
$(\varepsilon^{-1}(x_0 - y_0), Y) \in \overline{J}^{2,-}_\Omega v(y_0)$, and $X \le Y$ in the
Loewner order ($\langle X v, v\rangle \le \langle Y v, v\rangle$ for all $v \in E$). -/
theorem crandall_ishii_loewner_usc_lsc {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : UpperSemicontinuousOn u Ω) (hv : LowerSemicontinuousOn v Ω)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ y₀ : E}
    (hK₁ : closedBall x₀ r ⊆ Ω) (hK₂ : closedBall y₀ r ⊆ Ω)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      u x - v y - ‖x - y‖ ^ 2 / (2 * ε) ≤ u x₀ - v y₀ - ‖x₀ - y₀‖ ^ 2 / (2 * ε)) :
    ∃ X Y : E →L[ℝ] E,
      ((1 / ε) • (x₀ - y₀), X) ∈ closedUpperSemijet Ω u x₀ ∧
      ((1 / ε) • (x₀ - y₀), Y) ∈ closedLowerSemijet Ω v y₀ ∧
      ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ := by
  obtain ⟨X, Y, hX, hY, hquad⟩ := crandall_ishii_quadratic_usc_lsc hΩ hu hv hε hr hK₁ hK₂ hmax
  exact ⟨X, Y, hX, hY, fun v ↦ by
    have hv0 := (hquad v v).2
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hv0; linarith⟩

/-- **Loewner-order corollary (`IsLocalMaxOn` formulation)**: under the hypotheses of
`crandall_ishii_quadratic_of_isLocalMaxOn_usc_lsc`, there exist symmetric $X, Y \in \mathcal{L}(E)$
with $(\varepsilon^{-1}(x_0 - y_0), X) \in \overline{J}^{2,+}_\Omega u(x_0)$,
$(\varepsilon^{-1}(x_0 - y_0), Y) \in \overline{J}^{2,-}_\Omega v(y_0)$, and $X \le Y$ in the
Loewner order. -/
theorem crandall_ishii_loewner_of_isLocalMaxOn_usc_lsc {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : UpperSemicontinuousOn u Ω) (hv : LowerSemicontinuousOn v Ω)
    {ε : ℝ} (hε : 0 < ε) {x₀ y₀ : E} (hx₀ : x₀ ∈ Ω) (hy₀ : y₀ ∈ Ω)
    (hloc : IsLocalMaxOn (fun z : E × E ↦ u z.1 - v z.2 - ‖z.1 - z.2‖ ^ 2 / (2 * ε))
      (Ω ×ˢ Ω) (x₀, y₀)) :
    ∃ X Y : E →L[ℝ] E,
      ((1 / ε) • (x₀ - y₀), X) ∈ closedUpperSemijet Ω u x₀ ∧
      ((1 / ε) • (x₀ - y₀), Y) ∈ closedLowerSemijet Ω v y₀ ∧
      ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ := by
  obtain ⟨X, Y, hX, hY, hquad⟩ :=
    crandall_ishii_quadratic_of_isLocalMaxOn_usc_lsc hΩ hu hv hε hx₀ hy₀ hloc
  exact ⟨X, Y, hX, hY, fun v ↦ by
    have hv0 := (hquad v v).2
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hv0; linarith⟩

/-- **Operator-norm and Loewner corollary of the semicontinuous Crandall–Ishii lemma**: the
operators $X, Y$ produced by `crandall_ishii_quadratic_usc_lsc` satisfy both $X \le Y$ in Loewner
order and the explicit operator-norm bounds $\|X\| \le 3 / \varepsilon$ and
$\|Y\| \le 3 / \varepsilon$. -/
theorem crandall_ishii_quadratic_opNorm_usc_lsc {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : UpperSemicontinuousOn u Ω) (hv : LowerSemicontinuousOn v Ω)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ y₀ : E}
    (hK₁ : closedBall x₀ r ⊆ Ω) (hK₂ : closedBall y₀ r ⊆ Ω)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      u x - v y - ‖x - y‖ ^ 2 / (2 * ε) ≤ u x₀ - v y₀ - ‖x₀ - y₀‖ ^ 2 / (2 * ε)) :
    ∃ X Y : E →L[ℝ] E,
      ((1 / ε) • (x₀ - y₀), X) ∈ closedUpperSemijet Ω u x₀ ∧
      ((1 / ε) • (x₀ - y₀), Y) ∈ closedLowerSemijet Ω v y₀ ∧
      (∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) ∧ ‖X‖ ≤ 3 / ε ∧ ‖Y‖ ≤ 3 / ε := by
  obtain ⟨X, Y, hX, hY, hquad⟩ := crandall_ishii_quadratic_usc_lsc hΩ hu hv hε hr hK₁ hK₂ hmax
  refine ⟨X, Y, hX, hY, fun v ↦ by
      have hv0 := (hquad v v).2
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hv0; linarith,
    opNorm_le_of_isSymmetric_quad (mem_closedUpperSemijet_iff.mp hX).2.1 (by positivity) fun v ↦ by
      have h := hquad v 0
      simp only [map_zero, inner_zero_left, sub_zero, norm_zero, zero_pow two_ne_zero,
        add_zero] at h
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩,
    opNorm_le_of_isSymmetric_quad (mem_closedLowerSemijet_iff.mp hY).2.1 (by positivity) fun w ↦ by
      have h := hquad 0 w
      simp only [map_zero, inner_zero_left, zero_sub, norm_zero, zero_pow two_ne_zero,
        zero_add, norm_neg] at h
      exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩⟩

end SemicontinuousCrandallIshii

/-! ### Section 7: Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section Witnesses

private lemma two_le_of_upperSemijet_one_sided_sq {u : ℝ → ℝ} {s : ℝ} (hs : s ^ 2 = 1)
    (hu0 : u 0 = 0) (hu_side : ∀ t : ℝ, 0 < t → u (s * t) = t ^ 2) {X : ℝ →L[ℝ] ℝ}
    (hX : ((0 : ℝ), X) ∈ upperSemijet univ u 0) : 2 ≤ X 1 := by
  rw [mem_upperSemijet_iff] at hX
  by_contra hlt; push Not at hlt
  set δ : ℝ := (2 - X 1) / 4; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hev := hX.2.2 δ hδ; rw [nhdsWithin_univ] at hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set t : ℝ := r / 2; have ht : 0 < t := half_pos hr
  have hs_abs : |s| = 1 :=
    (sq_eq_one_iff.mp (by rwa [← sq_abs] at hs)).resolve_right (by linarith [abs_nonneg s])
  have hle := hball (show dist (s * t) 0 < r by
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, hs_abs, one_mul, abs_of_pos ht]
    exact half_lt_self hr)
  have hXt : X (s * t) = (s * t) * X 1 := by simpa [smul_eq_mul] using map_smul X (s * t) (1 : ℝ)
  have hquad : ⟪X (s * t), s * t⟫_ℝ = t ^ 2 * X 1 := by
    rw [hXt, RCLike.inner_apply, conj_trivial]
    calc s * t * (s * t * X 1) = (s ^ 2) * (t ^ 2 * X 1) := by ring
      _ = t ^ 2 * X 1 := by rw [hs, one_mul]
  have hnorm : ‖s * t‖ ^ 2 = t ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul, hs_abs, one_mul, abs_of_pos ht]
  simp only [hu0, hu_side t ht, sub_zero, zero_add, inner_zero_left] at hle
  rw [hquad, hnorm] at hle
  have hdiv : 1 ≤ (1 / 2 : ℝ) * X 1 + δ := le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos ht)
  dsimp [δ] at hdiv; linarith

private lemma two_le_of_upperSemijet_at_sq {x : ℝ} {X : ℝ →L[ℝ] ℝ}
    (hX : ∃ p : ℝ, (p, X) ∈ upperSemijet univ (fun z : ℝ ↦ z ^ 2) x) : 2 ≤ X 1 := by
  rcases hX with ⟨p, hX⟩; rw [mem_upperSemijet_iff] at hX
  by_contra hlt; push Not at hlt
  set δ : ℝ := (2 - X 1) / 4; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hev := hX.2.2 δ hδ; rw [nhdsWithin_univ] at hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set t : ℝ := r / 2; have ht : 0 < t := half_pos hr
  have hp := hball (show dist (x + t) x < r by
    rw [dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos ht]; exact half_lt_self hr)
  have hn := hball (show dist (x - t) x < r by
    rw [dist_eq_norm, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
    exact half_lt_self hr)
  have hXt : X t = t * X 1 := by simpa [smul_eq_mul] using map_smul X t (1 : ℝ)
  have hXnt : X (-t) = -(t * X 1) := by rw [map_neg, hXt]
  simp only [add_sub_cancel_left, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg, abs_of_pos ht,
    RCLike.inner_apply, conj_trivial, hXt, hXnt] at hp hn
  have hcomb : 2 * t ^ 2 ≤ (X 1 + 2 * δ) * t ^ 2 := by
    have hsum : (x + t) ^ 2 + (x - t) ^ 2 = 2 * x ^ 2 + 2 * t ^ 2 := by ring
    have hrhs : p * t + p * (-t) = 0 := by ring
    linarith
  have hdiv : 2 ≤ X 1 + 2 * δ := le_of_mul_le_mul_right hcomb (sq_pos_of_pos ht)
  dsimp [δ] at hdiv; linarith

/-- **Discontinuous non-vacuity witness on `ℝ`**: the jump functions
`u(x) = if x ≤ 0 then 0 else -1` (upper semicontinuous) and `v(y) = if 0 ≤ y then 0 else 1`
(lower semicontinuous) are both discontinuous at `0`, yet satisfy all hypotheses of
`crandall_ishii_quadratic_usc_lsc` at `(x₀, y₀) = (0, 0)` with `ε = 1`. -/
theorem witness_crandall_ishii_usc_lsc_discontinuous_real :
    let u : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else -1
    let v : ℝ → ℝ := fun y ↦ if 0 ≤ y then 0 else 1
    ¬ ContinuousAt u 0 ∧ ¬ ContinuousAt v 0 ∧
      UpperSemicontinuous u ∧ LowerSemicontinuous v ∧
      ∃ X Y : ℝ →L[ℝ] ℝ,
        ((0 : ℝ), X) ∈ closedUpperSemijet (univ : Set ℝ) u 0 ∧
        ((0 : ℝ), Y) ∈ closedLowerSemijet (univ : Set ℝ) v 0 ∧
        ∀ ξ η : ℝ, -3 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
          ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ 3 * ‖ξ - η‖ ^ 2 := by
  intro u v
  have hu_usc : UpperSemicontinuous u := by
    rw [show u = Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (-1 : ℝ)) from
      funext fun x ↦ by by_cases hx : x ≤ 0 <;> simp [u, Set.indicator, hx, not_le.mp]]
    exact isOpen_Ioi.upperSemicontinuous_indicator (by norm_num)
  have hv_lsc : LowerSemicontinuous v := by
    rw [show v = Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (1 : ℝ)) from
      funext fun y ↦ by by_cases hy : 0 ≤ y <;> simp [v, Set.indicator, hy, not_le.mp]]
    exact isOpen_Iio.lowerSemicontinuous_indicator (by norm_num)
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hnot_u : ¬ ContinuousAt u 0 := fun hc ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ u (1 / ((n : ℝ) + 1))) atTop (𝓝 (u 0)) := hc.tendsto.comp hinv
    rw [show (fun n : ℕ ↦ u (1 / ((n : ℝ) + 1))) = fun _ ↦ (-1 : ℝ) from funext fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp only [u]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos)] at hlim
    have h0 : u 0 = -1 := tendsto_nhds_unique hlim tendsto_const_nhds; simp [u] at h0
  have hnot_v : ¬ ContinuousAt v 0 := fun hc ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ v (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 (v 0)) :=
      hc.tendsto.comp (by simpa using hinv.neg)
    rw [show (fun n : ℕ ↦ v (-(1 / ((n : ℝ) + 1)))) = fun _ ↦ (1 : ℝ) from funext fun n ↦ by
      have hneg : ¬ (0 : ℝ) ≤ -(1 / ((n : ℝ) + 1)) := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      dsimp only [v]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hneg] at hlim
    have h0 : v 0 = 1 := tendsto_nhds_unique hlim tendsto_const_nhds; simp [v] at h0
  have hci := crandall_ishii_quadratic_usc_lsc (E := ℝ) isOpen_univ
    (hu_usc.upperSemicontinuousOn univ) (hv_lsc.lowerSemicontinuousOn univ)
    one_pos one_pos (subset_univ _) (subset_univ _) (x₀ := 0) (y₀ := 0)
    fun x _ y _ ↦ by
      have hu_le : u x ≤ 0 := by by_cases hx : x ≤ 0 <;> simp [u, hx]
      have hv_ge : 0 ≤ v y := by by_cases hy : 0 ≤ y <;> simp [v, hy]
      have hq : 0 ≤ ‖x - y‖ ^ 2 / (2 * (1 : ℝ)) := by positivity
      simp only [u, v, le_refl, ↓reduceIte, sub_self, norm_zero, zero_pow two_ne_zero, zero_div]
      linarith
  exact ⟨hnot_u, hnot_v, hu_usc, hv_lsc, by simpa using hci⟩

/-- **Sharpness witness for compact attainment**: `u(x) = if x = 0 then 0 else 1` is lower
semicontinuous on `[-1, 1]` (not upper semicontinuous) and satisfies
`supConvOn [-1, 1] u 1 0 = 1`, yet the supremum is not attained at any `y ∈ [-1, 1]`. -/
theorem not_exists_mem_eq_supConvOn_of_lowerSemicontinuous :
    let u : ℝ → ℝ := fun x ↦ if x = 0 then 0 else 1
    LowerSemicontinuous u ∧ ¬ UpperSemicontinuousOn u (Icc (-1 : ℝ) 1) ∧
      supConvOn (Icc (-1 : ℝ) 1) u 1 0 = 1 ∧
      ¬ ∃ y ∈ Icc (-1 : ℝ) 1, supConvOn (Icc (-1 : ℝ) 1) u 1 0 = u y - ‖0 - y‖ ^ 2 / (2 * 1) := by
  intro u
  have hu_lsc : LowerSemicontinuous u := by
    rw [show u = Set.indicator ({(0 : ℝ)}ᶜ) (fun _ ↦ (1 : ℝ)) from
      funext fun x ↦ by by_cases hx : x = 0 <;> simp [u, Set.indicator, hx]]
    exact isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator zero_le_one
  have hnot_usc : ¬ UpperSemicontinuousOn u (Icc (-1 : ℝ) 1) := fun h ↦ by
    have hev := eventually_nhdsWithin_iff.mp (h 0 (by norm_num) (1 / 2) (by simp [u]))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set t : ℝ := min (r / 2) (1 / 2); have ht_pos : 0 < t := lt_min (half_pos hr) (by norm_num)
    have hbad := hball (show dist t 0 < r by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
      linarith [min_le_left (r / 2) (1 / 2)])
      ⟨by linarith, (min_le_right (r / 2) (1 / 2)).trans (by norm_num)⟩
    simp [u, ht_pos.ne'] at hbad; linarith
  have hM : ∀ y ∈ Icc (-1 : ℝ) 1, u y ≤ 1 := fun y _ ↦ by by_cases hy : y = 0 <;> simp [u, hy]
  have hsup : supConvOn (Icc (-1 : ℝ) 1) u 1 0 = 1 := by
    refine le_antisymm (supConvOn_le_of_bdd ⟨0, by norm_num⟩ one_pos hM 0) ?_
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by dsimp [Function.comp]; congr 1; push_cast; ring
    refine le_of_tendsto (f := fun n : ℕ ↦ 1 - (1 / ((n : ℝ) + 2)) ^ 2 / 2) (x := atTop) ?_
      (.of_forall fun n : ℕ ↦ ?_)
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((h0.pow 2).div_const 2)
    · have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have ht_le : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ n by positivity]
      have hsub := sub_sq_le_supConvOn one_pos hM (x := 0) (y := 1 / ((n : ℝ) + 2))
        ⟨by linarith, ht_le⟩
      have hu_eq : u (1 / ((n : ℝ) + 2)) = 1 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h ht_pos.ne'
      rw [hu_eq, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos ht_pos] at hsub
      linarith
  refine ⟨hu_lsc, hnot_usc, hsup, fun ⟨y, _, heq⟩ ↦ ?_⟩; rw [hsup] at heq
  by_cases hy0 : y = 0
  · simp [u, hy0] at heq
  · have hq : 0 < ‖(0 : ℝ) - y‖ ^ 2 / (2 * (1 : ℝ)) :=
      div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy0)))) (by positivity)
    simp only [u, hy0, ↓reduceIte] at heq; linarith

/-- **Sharpness witness for closed semijets**: the discontinuous upper semicontinuous function
`u(x) = if x < 0 then -1 else x^2` and lower semicontinuous function
`v(y) = if 0 < y then 10 else -(1/2) y^2` attain a maximum of
`u(x) - v(y) - ‖x - y‖² / (2 * (1/4))` on `closedBall 0 1 × closedBall 0 1` at `(0, 0)`, so
`crandall_ishii_quadratic_usc_lsc` yields elements of `closedUpperSemijet` and `closedLowerSemijet`
with `X ≤ Y`, yet no pair `(0, X)` in the unclosed `upperSemijet` and `(0, Y)` in the unclosed
`lowerSemijet` satisfies `X ≤ Y`. -/
theorem not_crandall_ishii_semijet_without_closure :
    let u : ℝ → ℝ := fun x ↦ if x < 0 then -1 else x ^ 2
    let v : ℝ → ℝ := fun y ↦ if 0 < y then 10 else -(1 / 2 : ℝ) * y ^ 2
    UpperSemicontinuous u ∧ LowerSemicontinuous v ∧
      (∀ x ∈ closedBall (0 : ℝ) 1, ∀ y ∈ closedBall (0 : ℝ) 1,
        u x - v y - ‖x - y‖ ^ 2 / (2 * (1 / 4 : ℝ)) ≤
          u 0 - v 0 - ‖(0 : ℝ) - 0‖ ^ 2 / (2 * (1 / 4 : ℝ))) ∧
      ¬ ∃ X Y : ℝ →L[ℝ] ℝ,
        ((0 : ℝ), X) ∈ upperSemijet univ u 0 ∧
        ((0 : ℝ), Y) ∈ lowerSemijet univ v 0 ∧
        ∀ w : ℝ, ⟪X w, w⟫_ℝ ≤ ⟪Y w, w⟫_ℝ := by
  intro u v
  have hu_usc : UpperSemicontinuous u := by
    rw [show u = fun x ↦ Set.indicator (Iio (0 : ℝ)) (fun _ ↦ (-1 : ℝ)) x + (max x 0) ^ 2 from
      funext fun x ↦ by
        by_cases hx : x < 0
        · simp [u, Set.indicator, hx, hx.le]
        · simp [u, Set.indicator, hx, not_lt.mp hx]]
    exact (isOpen_Iio.upperSemicontinuous_indicator (by norm_num)).add
      ((continuous_id.max continuous_const).pow 2).upperSemicontinuous
  have hv_lsc : LowerSemicontinuous v := by
    rw [show v = fun y ↦ Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ (10 : ℝ)) y +
        (-(1 / 2 : ℝ) * (min y 0) ^ 2) from
      funext fun y ↦ by
        by_cases hy : 0 < y
        · simp [v, Set.indicator, hy, hy.le]
        · simp [v, Set.indicator, hy, not_lt.mp hy]]
    exact (isOpen_Ioi.lowerSemicontinuous_indicator (by norm_num)).add
      (continuous_const.mul ((continuous_id.min continuous_const).pow 2)).lowerSemicontinuous
  have hmax : ∀ x ∈ closedBall (0 : ℝ) 1, ∀ y ∈ closedBall (0 : ℝ) 1,
      u x - v y - ‖x - y‖ ^ 2 / (2 * (1 / 4 : ℝ)) ≤
        u 0 - v 0 - ‖(0 : ℝ) - 0‖ ^ 2 / (2 * (1 / 4 : ℝ)) := fun x hx y hy ↦ by
    have hx1 : x ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x)
        (by simpa [mem_closedBall, dist_zero_right] using hx)
    have hy1 : y ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg y)
        (by simpa [mem_closedBall, dist_zero_right] using hy)
    simp only [u, v, lt_self_iff_false, ↓reduceIte, zero_pow two_ne_zero, mul_zero, sub_self,
      norm_zero, zero_div, Real.norm_eq_abs, sq_abs]
    rw [show (x - y) ^ 2 / (2 * (1 / 4 : ℝ)) = 2 * (x - y) ^ 2 by ring]
    split_ifs with hlt hy0 hy0
    · linarith [sq_nonneg (x - y)]
    · linarith [sq_nonneg (x - y)]
    · linarith [sq_nonneg (x - y)]
    · have hxy : x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hlt) (not_lt.mp hy0)
      have hsq : x ^ 2 + (1 / 2 : ℝ) * y ^ 2 - 2 * (x - y) ^ 2 =
          -x ^ 2 + 4 * (x * y) - (3 / 2 : ℝ) * y ^ 2 := by ring
      linarith [sq_nonneg x, sq_nonneg y]
  refine ⟨hu_usc, hv_lsc, hmax, fun ⟨X, Y, hX, hY, hXY⟩ ↦ ?_⟩
  have hXge : 2 ≤ X 1 := two_le_of_upperSemijet_one_sided_sq (s := 1) (one_pow 2) (by simp [u])
    (fun t ht ↦ by simp [u, not_lt.mpr ht.le]) hX
  have hY' : ((0 : ℝ), (2 : ℝ) • (-Y)) ∈ upperSemijet univ (fun z : ℝ ↦ (2 : ℝ) * (-v) z) 0 := by
    simpa using (mem_upperSemijet_smul_iff (by norm_num : (0 : ℝ) < 2)).mpr
      (mem_lowerSemijet_iff_neg_mem_upperSemijet.mp hY)
  have hYge : 2 ≤ ((2 : ℝ) • (-Y)) 1 := two_le_of_upperSemijet_one_sided_sq (s := -1)
    (by norm_num) (by simp [v])
    (fun t ht ↦ by
      have hnt : ¬ (0 : ℝ) < (-1 : ℝ) * t := by linarith
      simp only [v, Pi.neg_apply, hnt, ↓reduceIte]; ring) hY'
  have h1 := hXY 1
  simp only [RCLike.inner_apply, conj_trivial] at h1
  simp only [FunLike.coe_smul, Pi.smul_apply, _root_.neg_apply, smul_eq_mul] at hYge
  linarith

/-- **Negative sharpness witness for maximality**: for $u(x) = x^2$ and $v(y) = -y^2$ (smooth,
hence upper and lower semicontinuous), $(0, 0)$ is not a local maximizer of
$u(x) - v(y) - \frac{1}{2}\|x - y\|^2$, and indeed the Crandall–Ishii Loewner conclusion fails. -/
theorem not_crandall_ishii_loewner_without_max :
    ¬ ∃ X Y : ℝ →L[ℝ] ℝ,
      ((0 : ℝ), X) ∈ closedUpperSemijet (univ : Set ℝ) (fun x : ℝ ↦ x ^ 2) 0 ∧
      ((0 : ℝ), Y) ∈ closedLowerSemijet (univ : Set ℝ) (fun y : ℝ ↦ -y ^ 2) 0 ∧
      ∀ w : ℝ, ⟪X w, w⟫_ℝ ≤ ⟪Y w, w⟫_ℝ := by
  rintro ⟨X, Y, hX, hY, hXY⟩
  have hcl_ge : ∀ {Z : ℝ →L[ℝ] ℝ}, ((0 : ℝ), Z) ∈ closedUpperSemijet univ (fun x : ℝ ↦ x ^ 2) 0 →
      2 ≤ Z 1 := fun {Z} hZ ↦ by
    obtain ⟨_, _, xs, ps, Xs, hmem, _, _, _, hXs⟩ := mem_closedUpperSemijet_iff.mp hZ
    exact ge_of_tendsto (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto Z).comp hXs)
      (.of_forall fun k ↦ two_le_of_upperSemijet_at_sq ⟨ps k, hmem k⟩)
  have hX_ge : 2 ≤ X 1 := hcl_ge hX
  have hY_neg : ((0 : ℝ), -Y) ∈ closedUpperSemijet univ (fun x : ℝ ↦ x ^ 2) 0 := by
    have h := mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mp hY
    simpa [show -(fun y : ℝ ↦ -y ^ 2) = fun x : ℝ ↦ x ^ 2 from funext fun _ ↦ by simp] using h
  have hY_le : Y 1 ≤ -2 := by
    have h := hcl_ge hY_neg; simp only [_root_.neg_apply] at h; linarith
  have h1 := hXY 1
  simp only [RCLike.inner_apply, conj_trivial] at h1
  linarith

end Witnesses

end TauCeti.PDE
