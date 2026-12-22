/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.SymmetricRearrangement
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.NormedSpace.KadecKlee
import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
import PaperLib.MeasureTheory.Function.RieszRearrangement
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.SchwarzRearrangement.Lipschitz
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# The Pólya–Szegő Symmetrization Inequality in `W^{1,p}_0(Ω)`

This module establishes the Pólya–Szegő inequality for symmetric decreasing (Schwarz)
rearrangement on bounded open subsets `Ω` of a finite-dimensional real inner product space `E`,
for every `1 < p < ∞`, under standard Lean axioms via Riesz rearrangement and difference
quotients:

1. **Symmetrized ball, radius, and radial profile**: `symmetrizedBallOpens`, `symmetrizedRadius`,
   and `schwarzRearrangementProfile` (nonnegative, antitone, vanishing for `r ≥ R`, preserving
   Lipschitz constants on `[0, ∞)`).
2. **Lipschitz Pólya–Szegő inequality**: for nonnegative compactly supported `K`-Lipschitz `f`
   and `1 < p`, `TauCeti.edist_rpow_eq_lintegral` and the set Riesz rearrangement inequality
   (`MeasureTheory.lintegral_indicator_riesz_le_symmetrizedBall`) give monotonicity of scale-`ε`
   difference-quotient energies; Rademacher's theorem, DCT, and orthogonal invariance of Lebesgue
   measure yield `∫ ‖∇ f*‖^p ∂μ ≤ ∫ ‖∇ f‖^p ∂μ`.
3. **Full `W^{1,p}_0(Ω)` Schwarz symmetrization**: test-function approximation, `L^p` contraction,
   weak sequential compactness (`W1p0.exists_subseq_tendsto_toWeakSpace`), and weak l.s.c. define
   `W1p0.schwarzSymmetrization` and yield the gradient inequality, equimeasurability, `L^q` and
   Orlicz/Bochner integral preservation, radial decreasing profiles, and a non-vacuity witness.

## Main declarations

* `TauCeti.symmetrizedBallOpens`, `TauCeti.symmetrizedRadius`,
  `TauCeti.schwarzRearrangementProfile`.
* `TauCeti.integral_norm_gradient_toReal_schwarzRearrangement_rpow_le`,
  `TauCeti.setIntegral_norm_gradient_toReal_schwarzRearrangement_rpow_le`.
* `TauCeti.W1p0.schwarzSymmetrization`, `TauCeti.W1p0.eLpNorm_gradient_schwarzSymmetrization_le`,
  `TauCeti.W1p0.integral_norm_gradient_schwarzSymmetrization_rpow_le`,
  `TauCeti.W1p0.eLpNorm_value_schwarzSymmetrization`,
  `TauCeti.W1p0.setLIntegral_comp_enorm_schwarzSymmetrization`,
  `TauCeti.W1p0.setIntegral_comp_abs_schwarzSymmetrization`,
  `TauCeti.W1p0.exists_radial_profile_schwarzSymmetrization`,
  `TauCeti.W1p0.exists_lipschitz_radial_profile_ofTestFunction`,
  `TauCeti.W1p0.exists_nonzero_schwarzSymmetrization_polyaSzego`.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Symmetrized Open Ball, Radius, and Radial Decreasing Profile -/

section SymmetrizedGeometry

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **symmetrized radius** `R ≥ 0` of a set `Ω ⊆ E` with respect to an additive Haar measure
`μ`: in a nontrivial finite-dimensional space, `R = (μ.real Ω / μ.real (ball 0 1)) ^ (1 / d)` so
that `μ (ball 0 R) = μ Ω` whenever `μ Ω ≠ ∞`. In dimension zero it is `0`. -/
def symmetrizedRadius (μ : Measure E) (Ω : Set E) : ℝ :=
  if finrank ℝ E = 0 then 0
  else (μ.real Ω / μ.real (ball (0 : E) 1)) ^ ((finrank ℝ E : ℝ)⁻¹)

/-- Definitional formula for `symmetrizedRadius`. -/
theorem symmetrizedRadius_def (μ : Measure E) (Ω : Set E) :
    symmetrizedRadius μ Ω = if finrank ℝ E = 0 then 0
      else (μ.real Ω / μ.real (ball (0 : E) 1)) ^ ((finrank ℝ E : ℝ)⁻¹) := by rfl

/-- The symmetrized radius is always nonnegative. -/
theorem symmetrizedRadius_nonneg (μ : Measure E) (Ω : Set E) : 0 ≤ symmetrizedRadius μ Ω := by
  rw [symmetrizedRadius_def]; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) _

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- The symmetrized open ball `Ω*` associated to an open set `Ω : Opens E` and an additive Haar
measure `μ`, packaged as an element of `Opens E`. -/
def symmetrizedBallOpens (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) : Opens E :=
  ⟨symmetrizedBall μ (Ω : Set E), isOpen_symmetrizedBall μ (Ω : Set E)⟩

/-- Definitional formula for `symmetrizedBallOpens`. -/
theorem symmetrizedBallOpens_def (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :
    symmetrizedBallOpens μ Ω = ⟨symmetrizedBall μ (Ω : Set E), isOpen_symmetrizedBall μ Ω⟩ := by
  rfl

/-- Underlying set of `symmetrizedBallOpens μ Ω`. -/
@[simp, grind =]
theorem coe_symmetrizedBallOpens (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :
    (symmetrizedBallOpens μ Ω : Set E) = symmetrizedBall μ (Ω : Set E) := by rfl

/-- `symmetrizedBallOpens μ Ω` has the same `μ`-measure as `Ω`. -/
theorem measure_symmetrizedBallOpens (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) :
    μ (symmetrizedBallOpens μ Ω : Set E) = μ (Ω : Set E) := measure_symmetrizedBall μ (Ω : Set E)

/-- In a nontrivial finite-dimensional space, `μ (ball 0 (symmetrizedRadius μ Ω)) = μ Ω`
whenever `μ Ω ≠ ∞`. -/
theorem addHaar_ball_symmetrizedRadius [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : μ Ω ≠ ∞) : μ (ball (0 : E) (symmetrizedRadius μ Ω)) = μ Ω := by
  have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  have h1_pos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  rw [symmetrizedRadius_def, ite_eq_right finrank_pos.ne']
  rcases eq_or_ne (μ Ω) 0 with h0 | hpos
  · rw [show μ.real Ω = 0 by simp [measureReal_def, h0], zero_div,
      Real.zero_rpow (inv_ne_zero hd_pos.ne'), ball_zero, measure_empty, h0]
  · have hreal_pos : 0 < μ.real Ω := ENNReal.toReal_pos hpos hΩ
    have hR_pos : 0 < (μ.real Ω / μ.real (ball (0 : E) 1)) ^ ((finrank ℝ E : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos (div_pos hreal_pos h1_pos) _
    rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← ENNReal.ofReal_toReal hΩ]
    refine congrArg ENNReal.ofReal ?_
    change μ.real (ball (0 : E) _) = μ.real Ω
    rw [μ.addHaar_real_ball_of_pos 0 hR_pos, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg hreal_pos.le h1_pos.le), inv_mul_cancel₀ hd_pos.ne',
      Real.rpow_one, div_mul_cancel₀ _ h1_pos.ne']

/-- In a nontrivial finite-dimensional space, `symmetrizedBall μ Ω = ball 0 (symmetrizedRadius μ Ω)`
whenever `μ Ω ≠ ∞`. -/
theorem symmetrizedBall_eq_ball_symmetrizedRadius [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : μ Ω ≠ ∞) :
    symmetrizedBall μ Ω = ball (0 : E) (symmetrizedRadius μ Ω) :=
  symmetrizedBall_eq_ball_of_measure_ball_eq μ (addHaar_ball_symmetrizedRadius μ hΩ)

omit [BorelSpace E] in
/-- In a nontrivial finite-dimensional space, `symmetrizedRadius μ Ω > 0` whenever `0 < μ Ω < ∞`. -/
theorem symmetrizedRadius_pos [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set E} (hpos : 0 < μ Ω) (hfin : μ Ω ≠ ∞) : 0 < symmetrizedRadius μ Ω := by
  have h1_pos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  rw [symmetrizedRadius_def, ite_eq_right finrank_pos.ne']
  exact Real.rpow_pos_of_pos (div_pos (ENNReal.toReal_pos hpos.ne' hfin) h1_pos) _

/-- The symmetrized ball of any finite-measure set is bounded. -/
theorem isBounded_symmetrizedBall (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : μ Ω ≠ ∞) : IsBounded (symmetrizedBall μ Ω) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact isBounded_iff_forall_norm_le.2 ⟨0, fun x _ ↦ by simp [Subsingleton.elim x 0]⟩
  · rw [symmetrizedBall_eq_ball_symmetrizedRadius μ hΩ]; exact isBounded_ball

/-- The symmetrized open ball of a bounded open set is bounded. -/
theorem isBounded_symmetrizedBallOpens (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Opens E} (hΩ : IsBounded (Ω : Set E)) : IsBounded (symmetrizedBallOpens μ Ω : Set E) :=
  isBounded_symmetrizedBall μ hΩ.measure_lt_top.ne

end SymmetrizedGeometry

/-! ### 2. Radial Decreasing Profile of Schwarz Rearrangement -/

section RadialProfile

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]

/-- The **radial decreasing profile** `r ↦ (⨆ {t | μ (ball 0 r) < μ {f > t}}, t).toReal`
associated to `TauCeti.schwarzRearrangement μ f`. -/
def schwarzRearrangementProfile (μ : Measure E) (f : E → ℝ≥0∞) (r : ℝ) : ℝ :=
  (⨆ (t : ℝ≥0∞) (_ : μ (ball (0 : E) r) < μ {y | t < f y}), t).toReal

/-- Definitional formula for `schwarzRearrangementProfile`. -/
theorem schwarzRearrangementProfile_def (μ : Measure E) (f : E → ℝ≥0∞) (r : ℝ) :
    schwarzRearrangementProfile μ f r =
      (⨆ (t : ℝ≥0∞) (_ : μ (ball (0 : E) r) < μ {y | t < f y}), t).toReal := by rfl

/-- Evaluating `schwarzRearrangementProfile` at `‖x‖` recovers the real-valued Schwarz
rearrangement at `x`. -/
@[simp, grind =]
theorem schwarzRearrangementProfile_norm (μ : Measure E) (f : E → ℝ≥0∞) (x : E) :
    schwarzRearrangementProfile μ f ‖x‖ = (schwarzRearrangement μ f x).toReal := by
  rw [schwarzRearrangementProfile_def, schwarzRearrangement_def]

/-- The radial profile `schwarzRearrangementProfile` is everywhere nonnegative. -/
theorem schwarzRearrangementProfile_nonneg (μ : Measure E) (f : E → ℝ≥0∞) (r : ℝ) :
    0 ≤ schwarzRearrangementProfile μ f r := ENNReal.toReal_nonneg

private theorem iSup_ball_antitone (μ : Measure E) (f : E → ℝ≥0∞) :
    Antitone (fun r : ℝ ↦ ⨆ (t : ℝ≥0∞) (_ : μ (ball (0 : E) r) < μ {y | t < f y}), t) :=
  fun _ _ hrs ↦
    iSup₂_le fun t ht ↦ le_iSup₂_of_le t ((measure_mono (ball_subset_ball hrs)).trans_lt ht) le_rfl

/-- If `f` is essentially bounded (`essSup f μ ≠ ∞`), then `schwarzRearrangementProfile μ f` is
antitone on all of `ℝ`. -/
theorem schwarzRearrangementProfile_antitone (μ : Measure E) {f : E → ℝ≥0∞}
    (hf : essSup f μ ≠ ∞) : Antitone (schwarzRearrangementProfile μ f) := fun r _ hrs ↦ by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top hf ?_) (iSup_ball_antitone μ f hrs)
  have h0 : ⨆ (t : ℝ≥0∞) (_ : μ (ball (0 : E) r) < μ {y | t < f y}), t ≤
      schwarzRearrangement μ f 0 := by
    rw [schwarzRearrangement_def, norm_zero, ball_zero, measure_empty]
    exact iSup₂_le fun t ht ↦ le_iSup₂_of_le t (lt_of_le_of_lt zero_le ht) le_rfl
  rwa [schwarzRearrangement_apply_zero] at h0

/-- On a finite-dimensional real normed space with additive Haar measure `μ`, if `f` has finite
`p`-th moment (`0 < p`), then `schwarzRearrangementProfile μ f` is antitone on `(0, ∞)`. -/
theorem schwarzRearrangementProfile_antitoneOn_Ioi [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p)
    (hfin : ∫⁻ x, f x ^ p ∂μ ≠ ∞) : AntitoneOn (schwarzRearrangementProfile μ f) (Ioi 0) := by
  intro r hr s _ hrs
  refine ENNReal.toReal_mono ?_ (iSup_ball_antitone μ f hrs)
  have hbr : 0 < μ (ball (0 : E) r) := Metric.measure_ball_pos μ 0 hr
  have hdiv_fin : (∫⁻ x, f x ^ p ∂μ) / μ (ball (0 : E) r) ≠ ∞ := ENNReal.div_ne_top hfin hbr.ne'
  set c : ℝ≥0∞ := ((∫⁻ x, f x ^ p ∂μ) / μ (ball (0 : E) r)) ^ p⁻¹ + 1
  have hc_fin : c ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp.le) hdiv_fin,
      ENNReal.one_ne_top⟩
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one le_add_self
  refine ne_top_of_le_ne_top hc_fin (iSup₂_le fun t ht ↦ le_of_not_gt fun hct ↦ ?_)
  have hcheb : μ {y | t < f y} ≤ (∫⁻ x, f x ^ p ∂μ) / c ^ p :=
    (measure_mono fun _ hy ↦ ENNReal.rpow_le_rpow (hct.trans hy).le hp.le).trans
      (meas_ge_le_lintegral_div (hf.pow_const p) (ENNReal.rpow_pos hc_pos hc_fin).ne'
        (ENNReal.rpow_ne_top_of_nonneg hp.le hc_fin))
  have hcp_ge : (∫⁻ x, f x ^ p ∂μ) / μ (ball (0 : E) r) ≤ c ^ p := by
    calc (∫⁻ x, f x ^ p ∂μ) / μ (ball (0 : E) r)
        = (((∫⁻ x, f x ^ p ∂μ) / μ (ball (0 : E) r)) ^ p⁻¹) ^ p := by
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
      _ ≤ c ^ p := ENNReal.rpow_le_rpow le_self_add hp.le
  have hle : (∫⁻ x, f x ^ p ∂μ) / c ^ p ≤ μ (ball (0 : E) r) := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.rpow_pos hc_pos hc_fin).ne')
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hp.le hc_fin)), mul_comm]
    exact (ENNReal.div_le_iff_le_mul (Or.inl hbr.ne') (Or.inl measure_ball_lt_top.ne)).1 hcp_ge
  exact ht.not_ge (hcheb.trans hle)

/-- For a function supported in a finite-measure set `Ω` in a nontrivial finite-dimensional space,
the radial profile vanishes at every radius `r ≥ symmetrizedRadius μ Ω`. -/
theorem schwarzRearrangementProfile_eq_zero_of_symmetrizedRadius_le
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : μ Ω ≠ ∞)
    (f : E → ℝ≥0∞) {r : ℝ} (hr : symmetrizedRadius μ Ω ≤ r) :
    schwarzRearrangementProfile μ (Ω.indicator f) r = 0 := by
  rw [schwarzRearrangementProfile_def]
  have hle : ∀ t : ℝ≥0∞, μ {y | t < Ω.indicator f y} ≤ μ (ball (0 : E) r) := fun t ↦
    (measure_mono fun y hy ↦ by by_contra hyΩ; simp [hyΩ] at hy).trans
      ((addHaar_ball_symmetrizedRadius μ hΩ).symm.trans_le (measure_mono (ball_subset_ball hr)))
  rw [nonpos_iff_eq_zero.1 (iSup₂_le fun t ht ↦ absurd (hle t) ht.not_ge), ENNReal.toReal_zero]

/-- On a nontrivial finite-dimensional real inner product space, the radial profile of a real
`K`-Lipschitz function is `K`-Lipschitz on `[0, ∞)`. -/
theorem lipschitzOnWith_schwarzRearrangementProfile_Ici [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : ℝ≥0} {h : E → ℝ} (hh : LipschitzWith K h) :
    LipschitzOnWith K (schwarzRearrangementProfile μ fun y ↦ ENNReal.ofReal (h y)) (Ici 0) := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  intro r₁ hr₁ r₂ hr₂
  have h1 : ‖r₁ • e‖ = r₁ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₁, he, mul_one]
  have h2 : ‖r₂ • e‖ = r₂ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr₂, he, mul_one]
  calc edist (schwarzRearrangementProfile μ (fun y ↦ ENNReal.ofReal (h y)) r₁)
        (schwarzRearrangementProfile μ (fun y ↦ ENNReal.ofReal (h y)) r₂)
      = edist ((schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (h y)) (r₁ • e)).toReal)
          ((schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (h y)) (r₂ • e)).toReal) := by
        rw [← schwarzRearrangementProfile_norm, ← schwarzRearrangementProfile_norm, h1, h2]
    _ ≤ K * edist (r₁ • e) (r₂ • e) :=
        lipschitzWith_toReal_schwarzRearrangement μ hh (r₁ • e) (r₂ • e)
    _ = K * edist r₁ r₂ := by
        congr 1; rw [edist_dist, edist_dist, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one,
          Real.norm_eq_abs, Real.dist_eq]

end RadialProfile

/-! ### 3. Pólya–Szegő Inequality for Nonnegative Compactly Supported Lipschitz Functions -/

section LipschitzPolyaSzego

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma ofReal_sub_sub_eq_lintegral_indicator {a b r : ℝ} (hb : 0 ≤ b) :
    ENNReal.ofReal (a - b - r) =
      ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | b ≤ s ∧ s + r < a}.indicator (1 : ℝ → ℝ≥0∞) s := by
  have hmeas : MeasurableSet {s : ℝ | b ≤ s ∧ s + r < a} :=
    (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt (measurable_id.add_const r) measurable_const)
  rw [lintegral_indicator_one hmeas, Measure.restrict_apply hmeas]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hset : {s : ℝ | 0 ≤ s ∧ s + r < a} ∩ Ioi 0 = Ioo 0 (a - r) := by
      ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨⟨_, h2⟩, h0⟩ ↦ ⟨h0, lt_sub_iff_add_lt.2 h2⟩,
        fun ⟨h0, h2⟩ ↦ ⟨⟨h0.le, lt_sub_iff_add_lt.1 h2⟩, h0⟩⟩
    rw [hset, Real.volume_Ioo, sub_zero, sub_zero]
  · have hset : {s : ℝ | b ≤ s ∧ s + r < a} ∩ Ioi 0 = Ico b (a - r) := by
      ext s; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ico]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, lt_sub_iff_add_lt.2 h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, lt_sub_iff_add_lt.1 h2⟩, hb_pos.trans_le h1⟩⟩
    rw [hset, Real.volume_Ico, sub_right_comm]

private lemma lintegral_riesz_compl_eq_sub {A B : Set E} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAfin : volume A ≠ ∞) (ε : ℝ) :
    (∫⁻ x : E, ∫⁻ y : E,
      A.indicator (1 : E → ℝ≥0∞) x * (ball (0 : E) ε).indicator 1 (x - y) * Bᶜ.indicator 1 y) =
      volume A * volume (ball (0 : E) ε) - ∫⁻ x : E, ∫⁻ y : E,
        A.indicator (1 : E → ℝ≥0∞) x * (ball (0 : E) ε).indicator 1 (x - y) * B.indicator 1 y := by
  have hmBc : Measurable fun p : E × E ↦
      A.indicator (1 : E → ℝ≥0∞) p.1 * (ball (0 : E) ε).indicator 1 (p.1 - p.2) *
        Bᶜ.indicator 1 p.2 :=
    (((measurable_const.indicator hA).comp measurable_fst).mul
      ((measurable_const.indicator measurableSet_ball).comp
        (measurable_fst.sub measurable_snd))).mul
      ((measurable_const.indicator hB.compl).comp measurable_snd)
  have hsum :
      (∫⁻ x : E, ∫⁻ y : E,
        A.indicator (1 : E → ℝ≥0∞) x * (ball (0 : E) ε).indicator 1 (x - y) * Bᶜ.indicator 1 y) +
      (∫⁻ x : E, ∫⁻ y : E,
        A.indicator (1 : E → ℝ≥0∞) x * (ball (0 : E) ε).indicator 1 (x - y) * B.indicator 1 y) =
      volume A * volume (ball (0 : E) ε) := by
    rw [← lintegral_add_left (Measurable.lintegral_prod_right' hmBc)]
    have hinner : ∀ x : E,
        ((∫⁻ y : E, A.indicator (1 : E → ℝ≥0∞) x * (ball (0 : E) ε).indicator 1 (x - y) *
            Bᶜ.indicator 1 y) +
         ∫⁻ y : E, A.indicator (1 : E → ℝ≥0∞) x * (ball (0 : E) ε).indicator 1 (x - y) *
            B.indicator 1 y) =
        A.indicator (1 : E → ℝ≥0∞) x * volume (ball (0 : E) ε) := fun x ↦ by
      rw [← lintegral_add_left (show Measurable fun y : E ↦
          A.indicator (1 : E → ℝ≥0∞) x * (ball (0 : E) ε).indicator 1 (x - y) * Bᶜ.indicator 1 y
          from hmBc.comp (measurable_const.prodMk measurable_id))]
      have hpt : ∀ y : E,
          A.indicator (1 : E → ℝ≥0∞) x * (ball (0 : E) ε).indicator 1 (x - y) * Bᶜ.indicator 1 y +
          A.indicator 1 x * (ball (0 : E) ε).indicator 1 (x - y) * B.indicator 1 y =
          A.indicator 1 x * (ball (0 : E) ε).indicator 1 (x - y) := fun y ↦ by
        by_cases hy : y ∈ B <;> simp [hy]
      simp_rw [hpt]
      rw [lintegral_const_mul _ (show Measurable fun y : E ↦
            (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) from
            (measurable_const.indicator measurableSet_ball).comp
              (measurable_const.sub measurable_id)),
        lintegral_sub_left_eq_self ((ball (0 : E) ε).indicator (1 : E → ℝ≥0∞)) x,
        lintegral_indicator_one measurableSet_ball]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (show Measurable fun x : E ↦ A.indicator (1 : E → ℝ≥0∞) x from
      measurable_const.indicator hA), lintegral_indicator_one hA]
  exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hAfin measure_ball_lt_top.ne) (hsum ▸ le_add_self)) hsum

private lemma lintegral_ball_hinge_eq {g : E → ℝ} (hg : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (ε r : ℝ) :
    (∫⁻ x : E, ∫⁻ y : E,
      (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * ENNReal.ofReal (g x - g y - r)) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : E, ∫⁻ y : E,
        {z | s + r < g z}.indicator (1 : E → ℝ≥0∞) x *
          (ball (0 : E) ε).indicator 1 (x - y) * {z | s < g z}ᶜ.indicator 1 y := by
  let F : (E × E) × ℝ → ℝ≥0∞ := fun q ↦
    (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (q.1.1 - q.1.2) *
      {s : ℝ | g q.1.2 ≤ s ∧ s + r < g q.1.1}.indicator (1 : ℝ → ℝ≥0∞) q.2
  have hS : MeasurableSet {q : (E × E) × ℝ | g q.1.2 ≤ q.2 ∧ q.2 + r < g q.1.1} :=
    (measurableSet_le (hg.comp (measurable_snd.comp measurable_fst)) measurable_snd).inter
      (measurableSet_lt (measurable_snd.add_const r) (hg.comp (measurable_fst.comp measurable_fst)))
  have hFm : Measurable F := by
    have h2 : (fun q : (E × E) × ℝ ↦
        {s : ℝ | g q.1.2 ≤ s ∧ s + r < g q.1.1}.indicator (1 : ℝ → ℝ≥0∞) q.2) =
        {q : (E × E) × ℝ | g q.1.2 ≤ q.2 ∧ q.2 + r < g q.1.1}.indicator 1 := by
      ext q; simp [Set.indicator]
    exact ((measurable_const.indicator measurableSet_ball).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))).mul
      (h2 ▸ measurable_const.indicator hS)
  have hLHS :
      (∫⁻ x : E, ∫⁻ y : E,
        (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * ENNReal.ofReal (g x - g y - r)) =
      ∫⁻ xy : E × E, (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
          ENNReal.ofReal (g xy.1 - g xy.2 - r) ∂(volume.prod volume) :=
    (lintegral_prod
      (fun xy : E × E ↦ (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
        ENNReal.ofReal (g xy.1 - g xy.2 - r))
      (((measurable_const.indicator measurableSet_ball).comp
        (measurable_fst.sub measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp
          (((hg.comp measurable_fst).sub (hg.comp measurable_snd)).sub_const r))).aemeasurable).symm
  rw [hLHS]
  have hpt : ∀ xy : E × E,
      (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
        ENNReal.ofReal (g xy.1 - g xy.2 - r) = ∫⁻ s in Ioi (0 : ℝ), F (xy, s) := fun xy ↦ by
    rw [ofReal_sub_sub_eq_lintegral_indicator (hg_nn xy.2),
      ← lintegral_const_mul _ (show Measurable fun s : ℝ ↦
        {s : ℝ | g xy.2 ≤ s ∧ s + r < g xy.1}.indicator (1 : ℝ → ℝ≥0∞) s from
        measurable_const.indicator ((measurableSet_le measurable_const measurable_id).inter
          (measurableSet_lt (measurable_id.add_const r) measurable_const)))]
  rw [lintegral_congr hpt, lintegral_lintegral_swap hFm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [lintegral_prod _ (show Measurable fun xy : E × E ↦ F (xy, s) from
    hFm.comp (measurable_id.prodMk measurable_const)).aemeasurable]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  dsimp only [F]
  by_cases h1 : s + r < g x <;> by_cases h2 : s < g y <;> by_cases h3 : x - y ∈ ball (0 : E) ε <;>
    simp [h1, h2, h3, not_lt.1, not_le.2]

/-- Difference-quotient monotonicity under Schwarz rearrangement at every scale `ε > 0`. -/
private lemma lintegral_ball_edist_rpow_schwarzRearrangement_le {p : ℝ} (hp : 1 < p)
    {K : ℝ≥0} {f : E → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_lip : LipschitzWith K f)
    (hf_cpt : HasCompactSupport f) (ε : ℝ) :
    (∫⁻ x : E, ∫⁻ y : E,
      (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) *
        edist ((schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) x).toReal)
          ((schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (f z)) y).toReal) ^ p) ≤
    ∫⁻ x : E, ∫⁻ y : E,
      (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * edist (f x) (f y) ^ p := by
  set fS : E → ℝ := fun x ↦ (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) x).toReal
  have hf_meas : Measurable f := hf_lip.continuous.measurable
  have hfS_meas : Measurable fS :=
    (lipschitzWith_toReal_schwarzRearrangement volume hf_lip).continuous.measurable
  have hfS_nn : ∀ x, 0 ≤ fS x := fun _ ↦ ENNReal.toReal_nonneg
  obtain ⟨M, hM⟩ := hf_lip.continuous.bounded_above_of_compact_support hf_cpt
  have hfS_ne_top : ∀ x, schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) x ≠ ∞ := fun x ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((schwarzRearrangement_le_essSup volume _ x).trans
      (essSup_le_of_ae_le _ (.of_forall fun y ↦ ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM y)))))
  have hsuper : ∀ t : ℝ, 0 < t →
      {x : E | t < fS x} = symmetrizedBall volume {x : E | t < f x} := fun t ht ↦ by
    ext x
    rw [mem_ofPred_eq, mem_symmetrizedBall_iff,
      ← ENNReal.ofReal_lt_iff_lt_toReal ht.le (hfS_ne_top x), lt_schwarzRearrangement_iff]
    refine iff_of_eq (congrArg (fun S ↦ volume (ball (0 : E) ‖x‖) < volume S) ?_)
    ext y; simp only [mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
  have hvol_fin : ∀ t : ℝ, 0 < t → volume {x : E | t < f x} ≠ ∞ := fun t ht ↦
    ne_top_of_le_ne_top hf_cpt.isCompact.measure_lt_top.ne
      (measure_mono fun x hx ↦ subset_tsupport f (ne_of_gt (ht.trans hx)))
  have hdecomp : ∀ {g : E → ℝ}, Measurable g →
      (∫⁻ x : E, ∫⁻ y : E,
        (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * edist (g x) (g y) ^ p) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) *
        ((∫⁻ x : E, ∫⁻ y : E,
            (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * ENNReal.ofReal (g y - g x - r)) +
         (∫⁻ x : E, ∫⁻ y : E,
            (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) *
              ENNReal.ofReal (g x - g y - r))) := by
    intro g hg
    let w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (p * (p - 1) * r ^ (p - 2))
    have hprod_lhs :
        (∫⁻ x : E, ∫⁻ y : E,
          (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * edist (g x) (g y) ^ p) =
        ∫⁻ xy : E × E, (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
            edist (g xy.1) (g xy.2) ^ p ∂(volume.prod volume) :=
      (lintegral_prod
        (fun xy : E × E ↦ (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
          edist (g xy.1) (g xy.2) ^ p)
        (((measurable_const.indicator measurableSet_ball).comp
          (measurable_fst.sub measurable_snd)).mul
          (((hg.comp measurable_fst).edist
            (hg.comp measurable_snd)).pow_const p)).aemeasurable).symm
    rw [hprod_lhs]
    let H : (E × E) × ℝ → ℝ≥0∞ := fun q ↦
      (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (q.1.1 - q.1.2) *
        (w q.2 * (ENNReal.ofReal (g q.1.2 - g q.1.1 - q.2) +
          ENNReal.ofReal (g q.1.1 - g q.1.2 - q.2)))
    have hHm : Measurable H := by
      have hg1 : Measurable fun q : (E × E) × ℝ ↦ g q.1.1 :=
        hg.comp (measurable_fst.comp measurable_fst)
      have hg2 : Measurable fun q : (E × E) × ℝ ↦ g q.1.2 :=
        hg.comp (measurable_snd.comp measurable_fst)
      exact ((measurable_const.indicator measurableSet_ball).comp
        ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))).mul
        (((by fun_prop : Measurable w).comp measurable_snd).mul
          ((ENNReal.measurable_ofReal.comp ((hg2.sub hg1).sub measurable_snd)).add
           (ENNReal.measurable_ofReal.comp ((hg1.sub hg2).sub measurable_snd))))
    have hpt : ∀ xy : E × E,
        (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) * edist (g xy.1) (g xy.2) ^ p =
        ∫⁻ r in Ioi (0 : ℝ), H (xy, r) := fun xy ↦ by
      rw [edist_rpow_eq_lintegral hp (g xy.1) (g xy.2), ← lintegral_const_mul _ (by fun_prop)]
    rw [lintegral_congr hpt, lintegral_lintegral_swap hHm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hfactor : ∀ xy : E × E, H (xy, r) =
        w r * ((ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
            ENNReal.ofReal (g xy.2 - g xy.1 - r) +
          (ball (0 : E) ε).indicator 1 (xy.1 - xy.2) * ENNReal.ofReal (g xy.1 - g xy.2 - r)) :=
      fun xy ↦ by dsimp only [H]; ring
    simp_rw [hfactor]
    have hm1 : Measurable fun xy : E × E ↦
        (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
          ENNReal.ofReal (g xy.2 - g xy.1 - r) :=
      ((measurable_const.indicator measurableSet_ball).comp (measurable_fst.sub measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp
          (((hg.comp measurable_snd).sub (hg.comp measurable_fst)).sub_const r))
    have hm2 : Measurable fun xy : E × E ↦
        (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
          ENNReal.ofReal (g xy.1 - g xy.2 - r) :=
      ((measurable_const.indicator measurableSet_ball).comp (measurable_fst.sub measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp
          (((hg.comp measurable_fst).sub (hg.comp measurable_snd)).sub_const r))
    rw [lintegral_const_mul _ (show Measurable fun xy : E × E ↦
          (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (xy.1 - xy.2) *
            ENNReal.ofReal (g xy.2 - g xy.1 - r) +
          (ball (0 : E) ε).indicator 1 (xy.1 - xy.2) * ENNReal.ofReal (g xy.1 - g xy.2 - r) from
          hm1.add hm2),
      lintegral_add_left hm1, lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
  have hsymm : ∀ {g : E → ℝ}, Measurable g → ∀ r : ℝ,
      (∫⁻ x : E, ∫⁻ y : E,
        (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * ENNReal.ofReal (g y - g x - r)) =
      ∫⁻ x : E, ∫⁻ y : E,
        (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * ENNReal.ofReal (g x - g y - r) := by
    intro g hg r
    rw [lintegral_lintegral_swap
      (((measurable_const.indicator measurableSet_ball).comp
        (measurable_fst.sub measurable_snd)).mul
        (ENNReal.measurable_ofReal.comp
          (((hg.comp measurable_snd).sub (hg.comp measurable_fst)).sub_const r))).aemeasurable]
    refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
    simp only [Set.indicator, mem_ball_zero_iff, norm_sub_rev, Pi.one_apply]
  have hhinge_le : ∀ r : ℝ, 0 < r →
      (∫⁻ x : E, ∫⁻ y : E,
        (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * ENNReal.ofReal (fS x - fS y - r)) ≤
      ∫⁻ x : E, ∫⁻ y : E,
        (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * ENNReal.ofReal (f x - f y - r) := by
    intro r hr
    rw [lintegral_ball_hinge_eq hfS_meas hfS_nn ε r, lintegral_ball_hinge_eq hf_meas hf_nn ε r]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
    have hsr : 0 < s + r := add_pos hs hr
    have hA_m : MeasurableSet {z : E | s + r < f z} := measurableSet_lt measurable_const hf_meas
    have hB_m : MeasurableSet {z : E | s < f z} := measurableSet_lt measurable_const hf_meas
    have hAs_m : MeasurableSet {z : E | s + r < fS z} := measurableSet_lt measurable_const hfS_meas
    have hBs_m : MeasurableSet {z : E | s < fS z} := measurableSet_lt measurable_const hfS_meas
    have hA_eq := hsuper (s + r) hsr
    have hB_eq := hsuper s hs
    have hvol_eq : volume {z : E | s + r < fS z} = volume {z : E | s + r < f z} := by
      rw [hA_eq, measure_symmetrizedBall]
    rw [lintegral_riesz_compl_eq_sub hAs_m hBs_m (hvol_eq ▸ hvol_fin (s + r) hsr) ε,
      lintegral_riesz_compl_eq_sub hA_m hB_m (hvol_fin (s + r) hsr) ε, hvol_eq]
    refine tsub_le_tsub_left ?_ _
    have hriesz := lintegral_indicator_riesz_le_symmetrizedBall (B := ball (0 : E) ε)
      hA_m.nullMeasurableSet measurableSet_ball.nullMeasurableSet hB_m.nullMeasurableSet
    rwa [symmetrizedBall_eq_ball_of_measure_ball_eq volume (R := ε) rfl, ← hA_eq, ← hB_eq] at hriesz
  rw [hdecomp hfS_meas, hdecomp hf_meas]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_
  rw [hsymm hfS_meas r, hsymm hf_meas r]
  exact mul_le_mul_right (add_le_add (hhinge_le r hr) (hhinge_le r hr)) _

private def unitBallCoordMoment (d : ℕ) (hd : 0 < d) (p : ℝ) : ℝ :=
  ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, |z ⟨0, hd⟩| ^ p

private lemma unitBallCoordMoment_pos {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 0 < p) :
    0 < unitBallCoordMoment d hd p := by
  let i₀ : Fin d := ⟨0, hd⟩
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ |z i₀| ^ p
  have hg_cont : Continuous g := by fun_prop
  rw [unitBallCoordMoment, integral_pos_iff_support_of_nonneg_ae
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    ((hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall),
    Measure.restrict_apply' measurableSet_ball]
  let z₀ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • EuclideanSpace.single i₀ 1
  have hz₀_ball : z₀ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_ball_zero_iff, norm_smul, PiLp.norm_single]; norm_num
  have hz₀_pos : 0 < g z₀ := by dsimp only [g]; rw [show z₀ i₀ = 1 / 2 by simp [z₀]]; positivity
  exact ((isOpen_ball.inter (isOpen_lt continuous_const hg_cont)).measure_pos volume
    ⟨z₀, hz₀_ball, hz₀_pos⟩).trans_le (measure_mono fun _ ⟨hb, hpz⟩ ↦ ⟨hpz.ne', hb⟩)

private lemma setIntegral_abs_inner_rpow_ball [Nontrivial E] (p : ℝ) (v : E) :
    (∫ z in ball (0 : E) 1, |⟪v, z⟫_ℝ| ^ p) =
      unitBallCoordMoment (finrank ℝ E) finrank_pos p * ‖v‖ ^ p := by
  let i₀ : Fin (finrank ℝ E) := ⟨0, finrank_pos⟩
  obtain ⟨Φ, hΦ⟩ := exists_linearIsometryEquiv_inner_eq_norm_mul_eval v i₀
  have hpt : ∀ z : E, |⟪v, z⟫_ℝ| ^ p = ‖v‖ ^ p * |Φ z i₀| ^ p := fun z ↦ by
    rw [hΦ z, RCLike.ofReal_real_eq_id, id_eq, abs_mul, abs_of_nonneg (norm_nonneg v),
      Real.mul_rpow (norm_nonneg v) (abs_nonneg _)]
  simp_rw [hpt]
  rw [integral_const_mul, mul_comm, unitBallCoordMoment]
  congr 1
  have hmp : MeasurePreserving Φ.toMeasurableEquiv (volume.restrict (ball (0 : E) 1))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1)) := by
    rw [show ball (0 : E) 1 = Φ.toMeasurableEquiv ⁻¹'
      ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1 by ext z; simp]
    exact Φ.measurePreserving.restrict_preimage measurableSet_ball
  simpa only [Function.comp_def, LinearIsometryEquiv.coe_toMeasurableEquiv] using
    hmp.integral_comp' (g := fun w : EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦ |w i₀| ^ p)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma diffQuot_rpow_le_indicator_cthickening {p : ℝ} (hp : 0 < p)
    {K : ℝ≥0} {g : E → ℝ} (hg_lip : LipschitzWith K g) {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ)
    {x z : E} (hz : z ∈ ball (0 : E) 1) :
    |(g (x + ε • z) - g x) / ε| ^ p ≤
      (cthickening δ (tsupport g)).indicator (fun _ ↦ (K : ℝ) ^ p) x := by
  by_cases hxS : x ∈ cthickening δ (tsupport g)
  · rw [indicator_of_mem hxS]
    have h1 := hg_lip.dist_le_mul (x + ε • z) x
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε] at h1
    have hdiv : |(g (x + ε • z) - g x) / ε| ≤ K := by
      rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le hε.le).trans_eq (mul_one ε))
        K.coe_nonneg)
    exact Real.rpow_le_rpow (abs_nonneg _) hdiv hp.le
  · rw [indicator_of_notMem hxS]
    have hxz_not : x + ε • z ∉ tsupport g := fun hmem ↦ hxS (mem_cthickening_iff.2 <|
      (infEDist_le_edist_of_mem hmem).trans <| by
        rw [edist_dist, dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [mem_ball_zero_iff.1 hz]))
    rw [image_eq_zero_of_notMem_tsupport hxz_not,
      image_eq_zero_of_notMem_tsupport fun hx ↦ hxS (self_subset_cthickening (tsupport g) hx),
      sub_self, zero_div, abs_zero, Real.zero_rpow hp.ne']

private lemma lintegral_ball_edist_rpow_eq_ofReal_integral {p : ℝ} (hp : 0 < p)
    {K : ℝ≥0} {g : E → ℝ} (hg_lip : LipschitzWith K g) (hg_cpt : HasCompactSupport g)
    {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ x : E, ∫⁻ y : E,
      (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * edist (g x) (g y) ^ p) =
      ENNReal.ofReal (ε ^ (finrank ℝ E) * ε ^ p *
        ∫ x : E, ∫ z in ball (0 : E) 1, |(g (x + ε • z) - g x) / ε| ^ p) := by
  have hg_cont : Continuous g := hg_lip.continuous
  let S : Set E := cthickening ε (tsupport g)
  have hS_cpt : IsCompact S := hg_cpt.isCompact.cthickening
  have hprod_int : Integrable (fun q : E × E ↦ |(g (q.1 + ε • q.2) - g q.1) / ε| ^ p)
      (volume.prod (volume.restrict (ball (0 : E) 1))) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : E) 1)) :=
      ⟨by simpa using measure_ball_lt_top⟩
    have hdom_int : Integrable (fun q : E × E ↦ S.indicator (fun _ ↦ (K : ℝ) ^ p) q.1)
        (volume.prod (volume.restrict (ball (0 : E) 1))) := by
      simpa using ((integrable_indicator_iff hS_cpt.isClosed.measurableSet).2
        (integrableOn_const hS_cpt.measure_lt_top.ne)).mul_prod (integrable_const (1 : ℝ))
    refine hdom_int.mono' (by fun_prop : Continuous fun q : E × E ↦
        |(g (q.1 + ε • q.2) - g q.1) / ε| ^ p).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_ball)] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact diffQuot_rpow_le_indicator_cthickening hp hg_lip hε le_rfl hq
  have hinner : ∀ x : E,
      (∫⁻ y : E, (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * edist (g x) (g y) ^ p) =
      ENNReal.ofReal (ε ^ (finrank ℝ E) * ε ^ p) *
        ∫⁻ z in ball (0 : E) 1, ENNReal.ofReal (|(g (x + ε • z) - g x) / ε| ^ p) := fun x ↦ by
    have hshift :
        (∫⁻ y : E, (ball (0 : E) ε).indicator (1 : E → ℝ≥0∞) (x - y) * edist (g x) (g y) ^ p) =
        ∫⁻ v in ball (0 : E) ε, edist (g (x + v)) (g x) ^ p := by
      rw [← lintegral_add_left_eq_self _ x, ← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun v ↦ ?_
      rw [show x - (x + v) = -v by abel]
      by_cases hv : v ∈ ball (0 : E) ε
      · rw [indicator_of_mem (by simpa [mem_ball_zero_iff] using hv), indicator_of_mem hv,
          Pi.one_apply, one_mul, edist_comm]
      · rw [indicator_of_notMem (by simpa [mem_ball_zero_iff] using hv), indicator_of_notMem hv,
          zero_mul]
    rw [hshift]
    have hmap : Measure.map (fun z : E ↦ ε • z) (volume : Measure E) =
        ENNReal.ofReal |(ε ^ finrank ℝ E)⁻¹| • volume := by
      rw [show (fun z : E ↦ ε • z) = AffineMap.homothety (0 : E) ε by
        ext z; simp [AffineMap.homothety_apply]]
      exact Measure.map_addHaar_homothety (volume : Measure E) (0 : E) hε.ne'
    have hpre : (fun z : E ↦ ε • z) ⁻¹' ball (0 : E) ε = ball (0 : E) 1 := by
      ext z; simp only [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hmeas_F : Measurable fun v : E ↦ edist (g (x + v)) (g x) ^ p :=
      (((hg_cont.measurable.comp (measurable_const.add measurable_id)).edist
        measurable_const).pow_const p)
    have hcomp := setLIntegral_map (s := ball (0 : E) ε) measurableSet_ball hmeas_F
      (continuous_const_smul ε).measurable (μ := (volume : Measure E))
    rw [hmap, hpre, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      abs_of_pos (inv_pos.2 (pow_pos hε _))] at hcomp
    have hscale :
        (∫⁻ v in ball (0 : E) ε, edist (g (x + v)) (g x) ^ p) =
        ENNReal.ofReal (ε ^ finrank ℝ E) *
          ∫⁻ z in ball (0 : E) 1, edist (g (x + ε • z)) (g x) ^ p := by
      calc ∫⁻ v in ball (0 : E) ε, edist (g (x + v)) (g x) ^ p
          = ENNReal.ofReal (ε ^ finrank ℝ E) *
              (ENNReal.ofReal (ε ^ finrank ℝ E)⁻¹ *
                ∫⁻ v in ball (0 : E) ε, edist (g (x + v)) (g x) ^ p) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hε.le _),
              mul_inv_cancel₀ (pow_pos hε _).ne', ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal (ε ^ finrank ℝ E) *
              ∫⁻ z in ball (0 : E) 1, edist (g (x + ε • z)) (g x) ^ p := by rw [← hcomp]
    rw [hscale, ENNReal.ofReal_mul (pow_nonneg hε.le _), mul_assoc]
    congr 1
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le p), ← Real.mul_rpow hε.le (abs_nonneg _),
      abs_div, abs_of_pos hε, mul_div_cancel₀ _ hε.ne']
  simp_rw [hinner]
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right'
      (ν := volume.restrict (ball (0 : E) 1))
      (by fun_prop : Measurable fun q : E × E ↦
        ENNReal.ofReal (|(g (q.1 + ε • q.2) - g q.1) / ε| ^ p))),
    ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hε.le _) (Real.rpow_nonneg hε.le p))]
  congr 1
  rw [← integral_prod _ hprod_int,
    ofReal_integral_eq_lintegral_ofReal hprod_int
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    lintegral_prod _ (by fun_prop)]

private lemma tendsto_integral_diffQuot_rpow [Nontrivial E] {p : ℝ} (hp : 0 < p)
    {K : ℝ≥0} {g : E → ℝ} (hg_lip : LipschitzWith K g) (hg_cpt : HasCompactSupport g) :
    Tendsto (fun ε : ℝ ↦ ∫ x : E, ∫ z in ball (0 : E) 1, |(g (x + ε • z) - g x) / ε| ^ p)
      (𝓝[>] 0) (𝓝 (unitBallCoordMoment (finrank ℝ E) finrank_pos p * ∫ x : E, ‖∇ g x‖ ^ p)) := by
  have hg_cont : Continuous g := hg_lip.continuous
  let ν : Measure (E × E) := volume.prod (volume.restrict (ball (0 : E) 1))
  let S : Set E := cthickening 1 (tsupport g)
  have hS_cpt : IsCompact S := hg_cpt.isCompact.cthickening
  let F : ℝ → E × E → ℝ := fun ε q ↦ |(g (q.1 + ε • q.2) - g q.1) / ε| ^ p
  let F₀ : E × E → ℝ := fun q ↦ |⟪∇ g q.1, q.2⟫_ℝ| ^ p
  have hF_cont : ∀ ε : ℝ, Continuous (F ε) := fun ε ↦ by dsimp only [F]; fun_prop
  have : IsFiniteMeasure (volume.restrict (ball (0 : E) 1)) := ⟨by simpa using measure_ball_lt_top⟩
  have hdom_int : Integrable (fun q : E × E ↦ S.indicator (fun _ ↦ (K : ℝ) ^ p) q.1) ν := by
    simpa using ((integrable_indicator_iff hS_cpt.isClosed.measurableSet).2
      (integrableOn_const hS_cpt.measure_lt_top.ne)).mul_prod (integrable_const (1 : ℝ))
  have hF_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ q ∂ν,
      ‖F ε q‖ ≤ S.indicator (fun _ ↦ (K : ℝ) ^ p) q.1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_ball)] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact diffQuot_rpow_le_indicator_cthickening hp hg_lip hε0 hε1.le hq
  have hdiff : ∀ᵐ x ∂volume, DifferentiableAt ℝ g x := by
    filter_upwards [hg_lip.locallyLipschitz.locallyLipschitzOn.ae_differentiableAt_of_mem
        (s := univ) isOpen_univ] with x hx using hx trivial
  have hF_lim : ∀ᵐ q ∂ν, Tendsto (fun ε ↦ F ε q) (𝓝[>] 0) (𝓝 (F₀ q)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hdiff] with q hq
    have hfg : HasFDerivAt g (fderiv ℝ g q.1) (q.1 + (0 : ℝ) • q.2) := by simpa using hq.hasFDerivAt
    have hderiv : HasDerivAt (fun t : ℝ ↦ g (q.1 + t • q.2)) (fderiv ℝ g q.1 q.2) 0 :=
      hfg.comp_hasDerivAt 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q.2).const_add q.1)
    have hslope : Tendsto (fun ε : ℝ ↦ (g (q.1 + ε • q.2) - g q.1) / ε) (𝓝[>] 0)
        (𝓝 (⟪∇ g q.1, q.2⟫_ℝ)) := by
      rw [inner_gradient_left]
      exact ((hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)).congr
        fun ε ↦ by simp [slope_def_field]
    exact ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).tendsto _).comp hslope
  have h_dct := tendsto_integral_filter_of_dominated_convergence
    (fun q : E × E ↦ S.indicator (fun _ ↦ (K : ℝ) ^ p) q.1)
    (Eventually.of_forall fun ε ↦ (hF_cont ε).aestronglyMeasurable) hF_bound hdom_int hF_lim
  have hF0_int : Integrable F₀ ν := by
    refine hdom_int.mono' (aestronglyMeasurable_of_tendsto_ae (𝓝[>] 0)
      (fun ε ↦ (hF_cont ε).aestronglyMeasurable) hF_lim) ?_
    filter_upwards [hF_lim, Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_ball)] with q hlim hq
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact diffQuot_rpow_le_indicator_cthickening hp hg_lip hε0 hε1.le hq
  have hRHS : ∫ q, F₀ q ∂ν =
      unitBallCoordMoment (finrank ℝ E) finrank_pos p * ∫ x : E, ‖∇ g x‖ ^ p := by
    rw [integral_prod F₀ hF0_int]; simp_rw [F₀, setIntegral_abs_inner_rpow_ball p]
    rw [integral_const_mul]
  rw [← hRHS]
  refine h_dct.congr' ?_
  filter_upwards [hF_bound] with ε hbd
  exact integral_prod (F ε) (hdom_int.mono' (hF_cont ε).aestronglyMeasurable hbd)

/-- **Pólya–Szegő inequality for compactly supported nonnegative Lipschitz functions.**
For any finite-dimensional real inner product space `E`, additive Haar measure `μ`, exponent
`1 < p`, and nonnegative `K`-Lipschitz compactly supported `f : E → ℝ`, the Schwarz decreasing
rearrangement `f*(x) = (schwarzRearrangement μ (ofReal ∘ f) x).toReal` satisfies
`∫ ‖∇ f*‖^p ∂μ ≤ ∫ ‖∇ f‖^p ∂μ`. -/
theorem integral_norm_gradient_toReal_schwarzRearrangement_rpow_le
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 < p)
    {K : ℝ≥0} {f : E → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_lip : LipschitzWith K f)
    (hf_cpt : HasCompactSupport f) :
    ∫ x, ‖∇ (fun z ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) z).toReal) x‖ ^ p ∂μ ≤
      ∫ x, ‖∇ f x‖ ^ p ∂μ := by
  rw [Measure.isAddLeftInvariant_eq_smul μ volume, ENNReal.smul_def,
    schwarzRearrangement_smul_measure volume
      (ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne')
      ENNReal.coe_ne_top,
    integral_smul_measure, integral_smul_measure]
  refine smul_le_smul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 : ∀ g : E → ℝ, ∀ x : E, ∇ g x = 0 := fun _ _ ↦ Subsingleton.elim _ 0
    simp_rw [h0]; exact le_rfl
  set fS : E → ℝ := fun z ↦ (schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) z).toReal
  have hfS_lip : LipschitzWith K fS := lipschitzWith_toReal_schwarzRearrangement volume hf_lip
  have hfS_cpt : HasCompactSupport fS := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (symmetrizedRadius volume (tsupport f))) fun x hx ↦ ?_
    by_contra hnot
    have hgt : symmetrizedRadius volume (tsupport f) < ‖x‖ := by
      simpa only [mem_closedBall_zero_iff, not_le] using hnot
    have hsup : schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (f y)) x = 0 := by
      refine nonpos_iff_eq_zero.1 (le_of_not_gt fun hpos ↦ ?_)
      rw [lt_schwarzRearrangement_iff] at hpos
      exact hpos.not_ge
        ((measure_mono fun y hy ↦ subset_tsupport f (ENNReal.ofReal_pos.1 hy).ne').trans
          ((addHaar_ball_symmetrizedRadius volume hf_cpt.isCompact.measure_lt_top.ne).symm.trans_le
            (measure_mono (ball_subset_ball hgt.le))))
    exact hx (by simp [fS, hsup])
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ x : E, ∫ z in ball (0 : E) 1, |(fS (x + ε • z) - fS x) / ε| ^ p) ≤
      ∫ x : E, ∫ z in ball (0 : E) 1, |(f (x + ε • z) - f x) / ε| ^ p := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hJ := lintegral_ball_edist_rpow_schwarzRearrangement_le hp hf_nn hf_lip hf_cpt ε
    rw [lintegral_ball_edist_rpow_eq_ofReal_integral hp0 hfS_lip hfS_cpt hε,
      lintegral_ball_edist_rpow_eq_ofReal_integral hp0 hf_lip hf_cpt hε] at hJ
    have hscale_pos : 0 < ε ^ finrank ℝ E * ε ^ p :=
      mul_pos (pow_pos hε _) (Real.rpow_pos_of_pos hε p)
    exact le_of_mul_le_mul_left ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hscale_pos.le
      (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))).1 hJ)
      hscale_pos
  exact le_of_mul_le_mul_left
    (le_of_tendsto_of_tendsto (tendsto_integral_diffQuot_rpow hp0 hfS_lip hfS_cpt)
      (tendsto_integral_diffQuot_rpow hp0 hf_lip hf_cpt) hle_ev)
    (unitBallCoordMoment_pos finrank_pos hp0)

/-- **Bounded-domain Pólya–Szegő inequality for nonnegative Lipschitz functions with compact
support in `Ω`.** -/
theorem setIntegral_norm_gradient_toReal_schwarzRearrangement_rpow_le
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {p : ℝ} (hp : 1 < p) {K : ℝ≥0} {f : E → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lip : LipschitzWith K f) (hf_supp : tsupport f ⊆ Ω) :
    ∫ x in symmetrizedBall μ (Ω : Set E),
        ‖∇ (fun z ↦ (symmDecreasingRearr μ Ω (fun y ↦ ENNReal.ofReal (f y)) z).toReal) x‖ ^ p ∂μ ≤
      ∫ x in (Ω : Set E), ‖∇ f x‖ ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hf_cpt : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hΩ.isCompact_closure
      ((subset_tsupport f).trans (hf_supp.trans subset_closure))
  have hind : (Ω : Set E).indicator (fun y ↦ ENNReal.ofReal (f y)) =
      fun y ↦ ENNReal.ofReal (f y) := by
    ext y; by_cases hy : y ∈ (Ω : Set E)
    · simp [hy]
    · simp [hy, image_eq_zero_of_notMem_tsupport fun h ↦ hy (hf_supp h)]
  have hrearr_eq : symmDecreasingRearr μ (Ω : Set E) (fun y ↦ ENNReal.ofReal (f y)) =
      schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) := by rw [symmDecreasingRearr_def, hind]
  rw [hrearr_eq]
  set fS : E → ℝ := fun z ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) z).toReal
  have hfS_lip : LipschitzWith K fS := lipschitzWith_toReal_schwarzRearrangement μ hf_lip
  have hΩS_bdd : IsBounded (symmetrizedBall μ (Ω : Set E)) :=
    isBounded_symmetrizedBall μ hΩ.measure_lt_top.ne
  have hfS_grad_aesm : AEStronglyMeasurable (∇ fS) μ :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
      (by simpa only [Opens.coe_top, Measure.restrict_univ] using
        (hfS_lip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
          (μ := μ) (Ω := ⊤)).locallyIntegrableOn_deriv.aestronglyMeasurable)
  have hfS_grad_int : Integrable (fun x ↦ ‖∇ fS x‖ ^ p) μ := by
    have hdom : Integrable
        ((closure (symmetrizedBall μ (Ω : Set E))).indicator (fun _ : E ↦ (K : ℝ) ^ p)) μ :=
      (integrable_indicator_iff isClosed_closure.measurableSet).2
        (integrableOn_const hΩS_bdd.isCompact_closure.measure_lt_top.ne)
    refine hdom.mono'
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
        hfS_grad_aesm.norm)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    by_cases hx : x ∈ closure (symmetrizedBall μ (Ω : Set E))
    · rw [indicator_of_mem hx]
      exact Real.rpow_le_rpow (norm_nonneg _) (by
        rw [gradient, LinearIsometryEquiv.norm_map]; exact norm_fderiv_le_of_lipschitz ℝ hfS_lip)
        hp0.le
    · rw [indicator_of_notMem hx]
      have hzero : fS =ᶠ[𝓝 x] 0 :=
        Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy ↦ by
          have := symmDecreasingRearr_eq_zero_of_notMem μ (Ω := (Ω : Set E))
            (fun z ↦ ENNReal.ofReal (f z)) fun h ↦ hy (subset_closure h)
          rw [hrearr_eq] at this; simp [fS, this]
      simp [gradient, hzero.fderiv_eq.trans (fderiv_const_apply 0), Real.zero_rpow hp0.ne']
  calc ∫ x in symmetrizedBall μ (Ω : Set E), ‖∇ fS x‖ ^ p ∂μ
      ≤ ∫ x, ‖∇ fS x‖ ^ p ∂μ :=
        setIntegral_le_integral hfS_grad_int (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    _ ≤ ∫ x, ‖∇ f x‖ ^ p ∂μ :=
        integral_norm_gradient_toReal_schwarzRearrangement_rpow_le μ hp hf_nn hf_lip hf_cpt
    _ = ∫ x in (Ω : Set E), ‖∇ f x‖ ^ p ∂μ := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        have hzero : f =ᶠ[𝓝 x] 0 := Filter.mem_of_superset
          ((isClosed_tsupport f).isOpen_compl.mem_nhds fun h ↦ hx (hf_supp h))
          fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        simp [gradient, hzero.fderiv_eq.trans (fderiv_const_apply 0), Real.zero_rpow hp0.ne']

end LipschitzPolyaSzego

/-! ### 4. Schwarz Symmetrization and the Pólya–Szegő Inequality in `W^{1,p}_0(Ω)` -/

section W1p0PolyaSzego

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Package a globally Lipschitz function on a bounded open set `Ω` into `W^{1,p}(Ω, μ)` with
value `g` and weak gradient `∇ g`. -/
private def w1pOfLipschitz (hΩ : IsBounded (Ω : Set E)) {K : ℝ≥0} {g : E → ℝ}
    (hg_lip : LipschitzWith K g) : W1p μ Ω p :=
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) := ⟨by simpa using hΩ.measure_lt_top⟩
  have hg_mem : MemLp g p (μ.restrict (Ω : Set E)) := by
    obtain ⟨C, hC⟩ :=
      hΩ.isCompact_closure.exists_bound_of_continuousOn hg_lip.continuous.continuousOn
    exact MemLp.of_bound hg_lip.continuous.aestronglyMeasurable C
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hC x (subset_closure hx))
  have hweak0 := hg_lip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
    (μ := μ) (Ω := Ω)
  have hgrad_aesm : AEStronglyMeasurable (∇ g) (μ.restrict (Ω : Set E)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
      hweak0.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hgrad_mem : MemLp (∇ g) p (μ.restrict (Ω : Set E)) :=
    MemLp.of_bound hgrad_aesm K (.of_forall fun x ↦ by
      rw [gradient, LinearIsometryEquiv.norm_map]; exact norm_fderiv_le_of_lipschitz ℝ hg_lip)
  have hweak :
      HasWeakFDerivOn μ Ω (hg_mem.toLp g) (fun x ↦ innerSL ℝ (hgrad_mem.toLp (∇ g) x)) := by
    refine (hweak0.congr_ae hg_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hgrad_mem.coeFn_toLp] with x hx
    rw [hx]; ext v; simp [innerSL_apply_apply, inner_gradient_left]
  W1p.mk (hg_mem.toLp g) (hgrad_mem.toLp (∇ g)) hweak

private lemma value_w1pOfLipschitz_ae (hΩ : IsBounded (Ω : Set E)) {K : ℝ≥0} {g : E → ℝ}
    (hg_lip : LipschitzWith K g) :
    ⇑(W1p.value (w1pOfLipschitz (μ := μ) (Ω := Ω) (p := p) hΩ hg_lip)) =ᵐ[μ.restrict (Ω : Set E)]
      g := by
  dsimp only [w1pOfLipschitz]; rw [W1p.value_mk]; exact MemLp.coeFn_toLp _

private lemma gradient_w1pOfLipschitz_ae (hΩ : IsBounded (Ω : Set E)) {K : ℝ≥0} {g : E → ℝ}
    (hg_lip : LipschitzWith K g) :
    ⇑(W1p.gradient (w1pOfLipschitz (μ := μ) (Ω := Ω) (p := p) hΩ hg_lip)) =ᵐ[μ.restrict (Ω : Set E)]
      ∇ g := by
  dsimp only [w1pOfLipschitz]; rw [W1p.gradient_mk]; exact MemLp.coeFn_toLp _

/-- Package a globally Lipschitz function vanishing on `frontier Ω` into `W^{1,p}_0(Ω, μ)`. -/
private def w1p0OfLipschitzVanishing (hΩ : IsBounded (Ω : Set E)) (hp_top : p ≠ ∞)
    {K : ℝ≥0} {g : E → ℝ} (hg_lip : LipschitzWith K g)
    (hg0 : ∀ x ∈ frontier (Ω : Set E), g x = 0) : W1p0 μ Ω p :=
  ⟨w1pOfLipschitz hΩ hg_lip,
    W1p.mem_w1p0Submodule_of_continuousOn_closure hp_top hΩ
      hg_lip.continuous.continuousOn hg0 (value_w1pOfLipschitz_ae hΩ hg_lip)⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma lp_norm_rpow_eq_integral {F : Type*} [NormedAddCommGroup F] {ν : Measure E}
    (hp_top : p ≠ ∞) (g : Lp F p ν) :
    ‖g‖ ^ p.toReal = ∫ x, ‖g x‖ ^ p.toReal ∂ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hI : 0 ≤ ∫ x, ‖g x‖ ^ p.toReal ∂ν :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, (Lp.memLp g).eLpNorm_eq_integral_rpow_norm hp0 hp_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), Real.rpow_inv_rpow hI hpr.ne']

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma exists_lipschitzWith_testFunction (φ : 𝓓(Ω, ℝ)) :
    ∃ K : ℝ≥0, LipschitzWith K (φ : E → ℝ) := by
  obtain ⟨C, hC⟩ := (φ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv ℝ)
  refine ⟨⟨max C 0, le_max_right _ _⟩,
    lipschitzWith_of_nnNorm_fderiv_le (φ.contDiff.differentiable (by simp)) fun x ↦ ?_⟩
  exact_mod_cast (hC x).trans (le_max_left C 0)

private lemma aemeasurable_ofReal_abs_value (u : W1p0 μ Ω p) :
    AEMeasurable (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p μ Ω p) y|)
      (μ.restrict (Ω : Set E)) := by
  simpa only [Function.comp_def, Real.norm_eq_abs] using
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable (W1p.value (u : W1p μ Ω p))).norm.aemeasurable

private lemma eLpNorm_symmDecreasingRearr_ofReal_abs (u : W1p0 μ Ω p) (q : ℝ≥0∞) :
    eLpNorm (symmDecreasingRearr μ Ω (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p μ Ω p) y|)) q
        (μ.restrict (symmetrizedBall μ Ω)) =
      eLpNorm (W1p.value (u : W1p μ Ω p)) q (μ.restrict Ω) := by
  rw [eLpNorm_restrict_symmDecreasingRearr μ Ω.isOpen.measurableSet.nullMeasurableSet
    (aemeasurable_ofReal_abs_value u) q]
  exact eLpNorm_congr_eNorm_ae (aemeasurable_ofReal_abs_value u).aestronglyMeasurable
    (Lp.aestronglyMeasurable _)
    (.of_forall fun y ↦ by simp [eNorm_eq_self, Real.eNorm_eq_ofReal_abs])

private lemma symmDecreasingRearr_ofReal_abs_ae_ne_top (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) :
    ∀ᵐ x ∂μ.restrict (symmetrizedBall μ Ω),
      symmDecreasingRearr μ Ω (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p μ Ω p) y|) x ≠ ∞ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  set g_u := symmDecreasingRearr μ Ω (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p μ Ω p) y|)
  have hlt : eLpNorm g_u p (μ.restrict (symmetrizedBall μ Ω)) < ∞ := by
    rw [eLpNorm_symmDecreasingRearr_ofReal_abs u p]; exact (Lp.memLp _).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
    (measurable_symmDecreasingRearr μ Ω _).aestronglyMeasurable] at hlt
  have hint_ne : (∫⁻ x in symmetrizedBall μ Ω, g_u x ^ p.toReal ∂μ) ≠ ∞ := fun htop ↦ by
    have h1 : (∫⁻ x in symmetrizedBall μ Ω, ‖g_u x‖ₑ ^ p.toReal ∂μ) = ∞ := by
      simpa [eNorm_eq_self] using htop
    rw [h1, ENNReal.top_rpow_of_pos (one_div_pos.2 hpr0)] at hlt; exact hlt.ne rfl
  filter_upwards [ae_lt_top'
    ((measurable_symmDecreasingRearr μ Ω _).pow_const p.toReal).aemeasurable hint_ne] with x hx htop
  change g_u x ^ p.toReal < ∞ at hx
  rw [htop, ENNReal.top_rpow_of_pos hpr0] at hx; exact hx.ne rfl

/-- Core existence theorem for the `W^{1,p}_0(Ω)` Schwarz symmetrization and Pólya–Szegő
inequality via test-function approximation, Lipschitz Pólya–Szegő, `L^p` contraction, weak
sequential compactness, and weak lower semicontinuity of the gradient norm. -/
private theorem exists_schwarzSymmetrization_w1p0 (hΩ : IsBounded (Ω : Set E))
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) :
    ∃ w : W1p0 μ (symmetrizedBallOpens μ Ω) p,
      ⇑(W1p.value (w : W1p μ (symmetrizedBallOpens μ Ω) p)) =ᵐ[μ.restrict (symmetrizedBall μ Ω)]
        (fun x ↦ (symmDecreasingRearr μ Ω
          (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p μ Ω p) y|) x).toReal) ∧
      ‖W1p.gradient (w : W1p μ (symmetrizedBallOpens μ Ω) p)‖ ≤
        ‖W1p.gradient (u : W1p μ Ω p)‖ := by
  set ΩS : Opens E := symmetrizedBallOpens μ Ω
  have hΩS_bdd : IsBounded (ΩS : Set E) := isBounded_symmetrizedBallOpens μ hΩ
  have hpr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hp_top hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr1
  -- Step 1: Approximate `u` in `W^{1,p}(Ω)` by test functions `φ n`.
  obtain ⟨v_seq, hv_range, hv_lim⟩ := mem_closure_iff_seq_limit.1
    (show (u : W1p μ Ω p) ∈ closure (range (W1p.ofTestFunctionₗ μ Ω p)) by
      rw [← coe_w1p0Submodule]; exact u.property)
  choose φ hφ using hv_range
  -- Step 2: Construct symmetrized `W^{1,p}_0(Ω*)` functions `w_seq n` for `|φ n|`.
  have hstep : ∀ n : ℕ, ∃ w : W1p0 μ ΩS p,
      ⇑(W1p.value (w : W1p μ ΩS p)) =ᵐ[μ.restrict (ΩS : Set E)]
        (fun x ↦ (symmDecreasingRearr μ Ω (fun y ↦ ENNReal.ofReal |(φ n : E → ℝ) y|) x).toReal) ∧
      ‖W1p.gradient (w : W1p μ ΩS p)‖ ≤ ‖W1p.gradient (v_seq n)‖ := fun n ↦ by
    obtain ⟨K, hK⟩ := exists_lipschitzWith_testFunction (φ n)
    let f : E → ℝ := fun x ↦ |(φ n : E → ℝ) x|
    have hf_lip : LipschitzWith K f := by
      simpa [f, Function.comp_def, Real.norm_eq_abs] using lipschitzWith_one_norm.comp hK
    have hf_supp : tsupport f ⊆ (Ω : Set E) :=
      (closure_mono fun x hx ↦ by simpa [f, Function.mem_support] using hx).trans
        (φ n).tsupport_subset
    have hind : (Ω : Set E).indicator (fun y ↦ ENNReal.ofReal (f y)) =
        fun y ↦ ENNReal.ofReal (f y) := by
      ext y; by_cases hy : y ∈ (Ω : Set E)
      · simp [hy]
      · simp [hy, image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hf_supp h))]
    set fS : E → ℝ := fun x ↦ (symmDecreasingRearr μ Ω (fun y ↦ ENNReal.ofReal (f y)) x).toReal
    have hfS_lip : LipschitzWith K fS := by
      have : fS = fun x ↦ (schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (f y)) x).toReal := by
        ext x; simp [fS, symmDecreasingRearr_def, hind]
      rw [this]; exact lipschitzWith_toReal_schwarzRearrangement μ hf_lip
    have hfS_bdry : ∀ x ∈ frontier (ΩS : Set E), fS x = 0 := fun x hx ↦ by
      have hnot : x ∉ (ΩS : Set E) := by rw [ΩS.isOpen.frontier_eq] at hx; exact hx.2
      simp [fS, symmDecreasingRearr_eq_zero_of_notMem μ (Ω := (Ω : Set E)) _ hnot]
    let w : W1p0 μ ΩS p := w1p0OfLipschitzVanishing hΩS_bdd hp_top hfS_lip hfS_bdry
    refine ⟨w, value_w1pOfLipschitz_ae hΩS_bdd hfS_lip, ?_⟩
    have hf_w1p_eq : w1pOfLipschitz (μ := μ) (Ω := Ω) (p := p) hΩ hf_lip =
        W1p.abs hp_top (v_seq n) := by
      refine W1p.ext_value (Lp.ext ?_)
      filter_upwards [value_w1pOfLipschitz_ae (μ := μ) (Ω := Ω) (p := p) hΩ hf_lip,
        W1p.value_abs_ae hp_top (v_seq n),
        hφ n ▸ W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := Ω) (p := p) (φ n)]
        with x h1 h2 h3
      rw [h1, h2, h3]
    have hgrad_f_eq :
        ∫ x in (Ω : Set E), ‖∇ f x‖ ^ p.toReal ∂μ = ‖W1p.gradient (v_seq n)‖ ^ p.toReal := by
      rw [lp_norm_rpow_eq_integral hp_top]
      refine integral_congr_ae ?_
      filter_upwards [gradient_w1pOfLipschitz_ae (μ := μ) (Ω := Ω) (p := p) hΩ hf_lip,
        Filter.EventuallyEq.of_eq (congrArg (fun g : Lp E p (μ.restrict Ω) ↦ (g : E → E))
          (congrArg W1p.gradient hf_w1p_eq)),
        W1p.norm_gradient_abs_ae hp_top (v_seq n)] with x h1 h2 h3
      rw [← h1, h2, h3]
    have hgrad_w_eq :
        ‖W1p.gradient (w : W1p μ ΩS p)‖ ^ p.toReal =
          ∫ x in (ΩS : Set E), ‖∇ fS x‖ ^ p.toReal ∂μ := by
      rw [lp_norm_rpow_eq_integral hp_top]
      exact integral_congr_ae ((gradient_w1pOfLipschitz_ae hΩS_bdd hfS_lip).mono fun x hx ↦ by
        change ‖W1p.gradient (w1pOfLipschitz hΩS_bdd hfS_lip) x‖ ^ p.toReal = _; rw [hx])
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hpr0).1 (by
      rw [hgrad_w_eq, ← hgrad_f_eq]
      exact setIntegral_norm_gradient_toReal_schwarzRearrangement_rpow_le μ hΩ hpr1
        (fun _ ↦ abs_nonneg _) hf_lip hf_supp)
  choose w_seq hw_val hw_grad using hstep
  -- Step 3: Strong `L^p` convergence of `W1p0.valueL (w_seq n)` to `v_star`.
  let f_u : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |W1p.value (u : W1p μ Ω p) y|
  set g_u : E → ℝ≥0∞ := symmDecreasingRearr μ Ω f_u
  set targetFun : E → ℝ := fun x ↦ (g_u x).toReal
  have hg_u_fin : ∀ᵐ x ∂μ.restrict (ΩS : Set E), g_u x ≠ ∞ :=
    symmDecreasingRearr_ofReal_abs_ae_ne_top hp_top u
  have htarget_mem : MemLp targetFun p (μ.restrict (ΩS : Set E)) := by
    have hcongr : eLpNorm targetFun p (μ.restrict (ΩS : Set E)) =
        eLpNorm g_u p (μ.restrict (ΩS : Set E)) :=
      eLpNorm_congr_eNorm_ae
        (measurable_symmDecreasingRearr μ Ω _).ennreal_toReal.aestronglyMeasurable
        (measurable_symmDecreasingRearr μ Ω _).aestronglyMeasurable
        (hg_u_fin.mono fun x hx ↦ by
          simp [targetFun, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hx, eNorm_eq_self])
    rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp1), hcongr, coe_symmetrizedBallOpens,
      eLpNorm_symmDecreasingRearr_ofReal_abs u p]
    exact (Lp.memLp (W1p.value (u : W1p μ Ω p))).eLpNorm_lt_top
  set v_star : Lp ℝ p (μ.restrict (ΩS : Set E)) := htarget_mem.toLp targetFun
  have hval_tendsto : Tendsto (fun n ↦ W1p0.valueL (w_seq n)) atTop (𝓝 v_star) := by
    have hdist_le : ∀ n : ℕ, ‖W1p0.valueL (w_seq n) - v_star‖ ≤
        ‖W1p.value (v_seq n) - W1p.value (u : W1p μ Ω p)‖ := fun n ↦ by
      rw [Lp.norm_def, Lp.norm_def, W1p0.valueL_apply]
      refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne ?_
      let f_n : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |(φ n : E → ℝ) y|
      set g_n : E → ℝ≥0∞ := symmDecreasingRearr μ Ω f_n
      obtain ⟨M, hM⟩ := (φ n).continuous.bounded_above_of_compact_support (φ n).hasCompactSupport
      have hg_n_fin : ∀ x, g_n x ≠ ∞ := fun x ↦ by
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) ?_
        dsimp only [g_n]; rw [symmDecreasingRearr_def]
        refine (schwarzRearrangement_le_essSup μ _ x).trans
          (essSup_le_of_ae_le _ (.of_forall fun y ↦ ?_))
        by_cases hy : y ∈ (Ω : Set E)
        · rw [Set.indicator_of_mem hy]
          exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hM y)
        · simp [hy]
      have hed_m :
          AEStronglyMeasurable (fun x ↦ edist (g_n x) (g_u x)) (μ.restrict (ΩS : Set E)) := by
        simp_rw [ENNReal.edist_eq_max]
        have hm1 : Measurable g_n := measurable_symmDecreasingRearr μ Ω f_n
        have hm2 : Measurable g_u := measurable_symmDecreasingRearr μ Ω f_u
        exact ((hm1.sub hm2).max (hm2.sub hm1)).aestronglyMeasurable
      have h1 : eLpNorm (⇑(W1p.value (w_seq n : W1p μ ΩS p) - v_star)) p (μ.restrict (ΩS : Set E)) =
          eLpNorm (fun x ↦ edist (g_n x) (g_u x)) p (μ.restrict (ΩS : Set E)) := by
        refine eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable _) hed_m ?_
        filter_upwards [Lp.coeFn_sub (W1p.value (w_seq n : W1p μ ΩS p)) v_star, hw_val n,
          htarget_mem.coeFn_toLp, hg_u_fin] with x hsub hw hv hfin
        rw [hsub, Pi.sub_apply, hw, hv, eNorm_eq_self, ← eDist_eq_eNorm_sub]
        have ha := hg_n_fin x
        change edist (g_n x).toReal (g_u x).toReal = edist (g_n x) (g_u x)
        lift g_n x to ℝ≥0 using ha with a; lift g_u x to ℝ≥0 using hfin with b
        simp [ENNReal.edist_coe, edist_dist, NNReal.dist_eq, Real.dist_eq]
      have hm_n : AEMeasurable ((Ω : Set E).indicator f_n) μ :=
        ((ENNReal.continuous_ofReal.comp (φ n).continuous.abs).measurable.indicator
          Ω.isOpen.measurableSet).aemeasurable
      have hm_u : AEMeasurable ((Ω : Set E).indicator f_u) μ :=
        (aemeasurable_indicator_iff Ω.isOpen.measurableSet).2 (aemeasurable_ofReal_abs_value u)
      have h3 : eLpNorm (fun x ↦ edist (g_n x) (g_u x)) p μ ≤
          eLpNorm (fun x ↦ edist ((Ω : Set E).indicator f_n x) ((Ω : Set E).indicator f_u x))
            p μ := by
        simpa only [g_n, g_u, symmDecreasingRearr_def] using
          eLpNorm_edist_schwarzRearrangement_le μ hm_n hm_u Fact.out
      have h4 : eLpNorm (fun x ↦ edist ((Ω : Set E).indicator f_n x) ((Ω : Set E).indicator f_u x))
            p μ = eLpNorm (fun x ↦ edist (f_n x) (f_u x)) p (μ.restrict (Ω : Set E)) := by
        have hind_ed : (fun x ↦ edist ((Ω : Set E).indicator f_n x) ((Ω : Set E).indicator f_u x)) =
            (Ω : Set E).indicator (fun x ↦ edist (f_n x) (f_u x)) := by
          ext x; by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]
        rw [hind_ed, eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
      have h5 : eLpNorm (fun x ↦ edist (f_n x) (f_u x)) p (μ.restrict (Ω : Set E)) ≤
          eLpNorm (⇑(W1p.value (v_seq n) - W1p.value (u : W1p μ Ω p))) p (μ.restrict Ω) := by
        have hed_m' :
            AEStronglyMeasurable (fun x ↦ edist (f_n x) (f_u x)) (μ.restrict (Ω : Set E)) := by
          simp_rw [ENNReal.edist_eq_max]
          have hm1 : AEMeasurable f_n (μ.restrict (Ω : Set E)) :=
            (ENNReal.continuous_ofReal.comp (φ n).continuous.abs).measurable.aemeasurable
          exact ((hm1.sub (aemeasurable_ofReal_abs_value u)).max
            ((aemeasurable_ofReal_abs_value u).sub hm1)).aestronglyMeasurable
        refine eLpNorm_mono_eNorm_ae hed_m' ?_
        filter_upwards [Lp.coeFn_sub (W1p.value (v_seq n)) (W1p.value (u : W1p μ Ω p)),
          hφ n ▸ W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := Ω) (p := p) (φ n)]
          with x hsub hvn
        rw [hsub, Pi.sub_apply, hvn, eNorm_eq_self, Real.eNorm_eq_ofReal_abs, ENNReal.edist_eq_max]
        refine max_le ?_ ?_
        · rw [← ENNReal.ofReal_sub _ (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _))
        · rw [← ENNReal.ofReal_sub _ (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans (by rw [abs_sub_comm]; exact abs_abs_sub_abs_le_abs_sub _ _))
      exact h1.le.trans ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (h3.trans (h4.le.trans h5)))
    have hval_orig :
        Tendsto (fun n ↦ ‖W1p.value (v_seq n) - W1p.value (u : W1p μ Ω p)‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (by
        simpa only [Function.comp_def] using
          (W1p.value.continuous.tendsto _).comp hv_lim)
    exact tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) hdist_le hval_orig)
  -- Step 4: Boundedness in `W^{1,p}_0(Ω*)` and weak sequential compactness.
  have hw_bdd : IsBounded (range w_seq) := by
    have hgrad_lim : Tendsto (fun n ↦ ‖W1p.gradient (v_seq n)‖) atTop
        (𝓝 ‖W1p.gradient (u : W1p μ Ω p)‖) := by
      simpa only [Function.comp_def] using
        (W1p.gradient.continuous.norm.tendsto _).comp hv_lim
    obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ hval_tendsto)
    obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto _ hgrad_lim)
    refine isBounded_iff_forall_norm_le.2 ⟨C₁ + C₂, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hnorm_le :
        ‖w_seq n‖ ≤ ‖W1p0.valueL (w_seq n)‖ + ‖W1p.gradient (w_seq n : W1p μ ΩS p)‖ := by
      rw [W1p0.valueL_apply]; exact W1p.norm_le_norm_value_add_norm_gradient (w_seq n : W1p μ ΩS p)
    exact hnorm_le.trans (add_le_add (hC₁ _ (mem_range_self n))
      ((hw_grad n).trans (by simpa using hC₂ _ (mem_range_self n))))
  obtain ⟨w, ψ, hψ, hw_weak⟩ := W1p0.exists_subseq_tendsto_toWeakSpace hp1 hp_top hw_bdd
  -- Step 5: Identify `W1p.value w = v_star` and deduce the gradient inequality via weak l.s.c.
  have hw_val_eq : W1p0.valueL w = v_star := by
    apply sub_eq_zero.1; by_contra hne
    obtain ⟨L, _, hL⟩ := exists_dual_vector'' ℝ (W1p0.valueL w - v_star)
    have heq : L (W1p0.valueL w) = L v_star := tendsto_nhds_unique
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw_weak (L.comp W1p0.valueL))
      ((L.continuous.tendsto _).comp (hval_tendsto.comp hψ.tendsto_atTop))
    have h0 : ‖W1p0.valueL w - v_star‖ = 0 := by
      have h := hL.symm; simp only [map_sub, heq, sub_self, RCLike.ofReal_real_eq_id, id_eq] at h
      exact h
    exact hne (norm_eq_zero.1 h0)
  have hw_grad_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E p (μ.restrict (ΩS : Set E)))
      (W1p0.gradientL (w_seq (ψ n)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E p (μ.restrict (ΩS : Set E))) (W1p0.gradientL w))) :=
    tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun L ↦
      tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hw_weak (L.comp W1p0.gradientL)
  have hgrad_lim : Tendsto (fun n ↦ ‖W1p.gradient (v_seq (ψ n))‖) atTop
      (𝓝 ‖W1p.gradient (u : W1p μ Ω p)‖) := by
    simpa only [Function.comp_def] using
      ((W1p.gradient.continuous.norm.tendsto _).comp hv_lim).comp hψ.tendsto_atTop
  refine ⟨w, ?_, ?_⟩
  · rw [← W1p0.valueL_apply, hw_val_eq]; exact htarget_mem.coeFn_toLp
  · calc ‖W1p.gradient (w : W1p μ ΩS p)‖
        = ‖W1p0.gradientL w‖ := by rw [W1p0.gradientL_apply]
      _ ≤ liminf (fun n ↦ ‖W1p0.gradientL (w_seq (ψ n))‖) atTop :=
          NormedSpace.norm_le_liminf_of_tendsto_weak hw_grad_weak
      _ ≤ liminf (fun n ↦ ‖W1p.gradient (v_seq (ψ n))‖) atTop :=
          liminf_le_liminf
            (.of_forall fun n ↦ by simpa only [W1p0.gradientL_apply] using hw_grad (ψ n))
            (Filter.isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩)
            hgrad_lim.isCoboundedUnder_ge
      _ = ‖W1p.gradient (u : W1p μ Ω p)‖ := hgrad_lim.liminf_eq

/-- **Schwarz symmetrization in `W^{1,p}_0(Ω)`**: for a bounded open set `Ω ⊆ E` and `1 < p < ∞`,
maps `u ∈ W^{1,p}_0(Ω)` to the unique element `u* ∈ W^{1,p}_0(Ω*)` representing the symmetric
decreasing rearrangement of `|u|` on `symmetrizedBallOpens μ Ω`. -/
def W1p0.schwarzSymmetrization (hΩ : IsBounded (Ω : Set E)) (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : W1p0 μ Ω p) : W1p0 μ (symmetrizedBallOpens μ Ω) p :=
  Classical.choose (exists_schwarzSymmetrization_w1p0 hΩ hp1 hp_top u)

/-- The value of `W1p0.schwarzSymmetrization u` agrees almost everywhere on `Ω*` with the
symmetric decreasing rearrangement of `|u|`. -/
theorem W1p0.schwarzSymmetrization_value_ae (hΩ : IsBounded (Ω : Set E)) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) :
    ⇑(W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
      W1p μ (symmetrizedBallOpens μ Ω) p)) =ᵐ[μ.restrict (symmetrizedBall μ Ω)]
      fun x ↦ (symmDecreasingRearr μ Ω
        (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p μ Ω p) y|) x).toReal :=
  (Classical.choose_spec (exists_schwarzSymmetrization_w1p0 hΩ hp1 hp_top u)).1

/-- Uniqueness characterization of `W1p0.schwarzSymmetrization`. -/
theorem W1p0.schwarzSymmetrization_eq_of_value_ae (hΩ : IsBounded (Ω : Set E)) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) {w : W1p0 μ (symmetrizedBallOpens μ Ω) p}
    (hw : ⇑(W1p.value (w : W1p μ (symmetrizedBallOpens μ Ω) p)) =ᵐ[μ.restrict (symmetrizedBall μ Ω)]
      fun x ↦ (symmDecreasingRearr μ Ω
        (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p μ Ω p) y|) x).toReal) :
    W1p0.schwarzSymmetrization hΩ hp1 hp_top u = w :=
  Subtype.ext (W1p.ext_value (Lp.ext ((W1p0.schwarzSymmetrization_value_ae hΩ hp1 hp_top u).trans
    hw.symm)))

/-- `W1p0.schwarzSymmetrization u` is nonnegative almost everywhere on `Ω*`. -/
theorem W1p0.schwarzSymmetrization_nonneg_ae (hΩ : IsBounded (Ω : Set E)) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) :
    0 ≤ᵐ[μ.restrict (symmetrizedBall μ Ω)]
      ⇑(W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p μ (symmetrizedBallOpens μ Ω) p)) :=
  (W1p0.schwarzSymmetrization_value_ae hΩ hp1 hp_top u).mono fun _ hx ↦ by
    rw [hx]; exact ENNReal.toReal_nonneg

@[simp]
theorem W1p0.schwarzSymmetrization_zero (hΩ : IsBounded (Ω : Set E)) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) :
    W1p0.schwarzSymmetrization hΩ hp1 hp_top (0 : W1p0 μ Ω p) = 0 := by
  refine W1p0.schwarzSymmetrization_eq_of_value_ae hΩ hp1 hp_top 0 ?_
  have hval0 : ⇑(W1p.value (0 : W1p μ Ω p)) =ᵐ[μ.restrict (Ω : Set E)] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℝ p _
  have h0 : symmDecreasingRearr μ (Ω : Set E)
      (fun y ↦ ENNReal.ofReal |W1p.value (0 : W1p μ Ω p) y|) = 0 := by
    have hcongr := symmDecreasingRearr_congr_ae_restrict μ Ω.isOpen.measurableSet.nullMeasurableSet
      (f := fun y ↦ ENNReal.ofReal |W1p.value (0 : W1p μ Ω p) y|) (g := (0 : E → ℝ≥0∞))
      (hval0.mono fun y hy ↦ by
        dsimp only; rw [hy, Pi.zero_apply, abs_zero, ENNReal.ofReal_zero]; rfl)
    rw [hcongr]; ext x; simp [symmDecreasingRearr_def, schwarzRearrangement_def]
  have hval0S : ⇑(W1p.value (0 : W1p μ (symmetrizedBallOpens μ Ω) p)) =ᵐ[
      μ.restrict (symmetrizedBall μ Ω)] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℝ p _
  filter_upwards [hval0S] with x hx
  change (W1p.value (0 : W1p μ (symmetrizedBallOpens μ Ω) p)) x =
    (symmDecreasingRearr μ (Ω : Set E)
      (fun y ↦ ENNReal.ofReal |W1p.value (0 : W1p μ Ω p) y|) x).toReal
  rw [hx, h0, Pi.zero_apply, Pi.zero_apply, ENNReal.toReal_zero]

@[simp]
theorem W1p0.schwarzSymmetrization_neg (hΩ : IsBounded (Ω : Set E)) (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) :
    W1p0.schwarzSymmetrization hΩ hp1 hp_top (-u) =
      W1p0.schwarzSymmetrization hΩ hp1 hp_top u := by
  refine W1p0.schwarzSymmetrization_eq_of_value_ae hΩ hp1 hp_top (-u) ?_
  have hcongr := symmDecreasingRearr_congr_ae_restrict μ Ω.isOpen.measurableSet.nullMeasurableSet
    (f := fun y ↦ ENNReal.ofReal |W1p.value ((-u : W1p0 μ Ω p) : W1p μ Ω p) y|)
    (g := fun y ↦ ENNReal.ofReal |W1p.value (u : W1p μ Ω p) y|)
    ((W1p.value_neg_ae (u : W1p μ Ω p)).mono fun y hy ↦ by
      dsimp only; rw [Submodule.coe_neg, hy, Pi.neg_apply, abs_neg])
  rw [hcongr]
  exact W1p0.schwarzSymmetrization_value_ae hΩ hp1 hp_top u

/-- **Pólya–Szegő inequality in `W^{1,p}_0(Ω)` (gradient `L^p` norm form).** -/
theorem W1p0.norm_gradient_schwarzSymmetrization_le (hΩ : IsBounded (Ω : Set E))
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) :
    ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
      W1p μ (symmetrizedBallOpens μ Ω) p)‖ ≤ ‖W1p.gradient (u : W1p μ Ω p)‖ :=
  (Classical.choose_spec (exists_schwarzSymmetrization_w1p0 hΩ hp1 hp_top u)).2

/-- **Pólya–Szegő inequality in `W^{1,p}_0(Ω)` (`eLpNorm` form).** -/
theorem W1p0.eLpNorm_gradient_schwarzSymmetrization_le (hΩ : IsBounded (Ω : Set E))
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) :
    eLpNorm (W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p μ (symmetrizedBallOpens μ Ω) p)) p (μ.restrict (symmetrizedBall μ Ω)) ≤
      eLpNorm (W1p.gradient (u : W1p μ Ω p)) p (μ.restrict Ω) := by
  have h := W1p0.norm_gradient_schwarzSymmetrization_le hΩ hp1 hp_top u
  rw [Lp.norm_def, Lp.norm_def] at h
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_lt_top _).ne (Lp.eLpNorm_lt_top _).ne).1 h

/-- **Pólya–Szegő inequality in `W^{1,p}_0(Ω)` (Bochner integral form).** -/
theorem W1p0.integral_norm_gradient_schwarzSymmetrization_rpow_le (hΩ : IsBounded (Ω : Set E))
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) :
    ∫ x in symmetrizedBall μ (Ω : Set E),
        ‖W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p μ (symmetrizedBallOpens μ Ω) p) x‖ ^ p.toReal ∂μ ≤
      ∫ x in (Ω : Set E), ‖W1p.gradient (u : W1p μ Ω p) x‖ ^ p.toReal ∂μ := by
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  rw [← coe_symmetrizedBallOpens μ Ω, ← lp_norm_rpow_eq_integral hp_top,
    ← lp_norm_rpow_eq_integral hp_top]
  exact Real.rpow_le_rpow (norm_nonneg _)
    (W1p0.norm_gradient_schwarzSymmetrization_le hΩ hp1 hp_top u) hpr0.le

private lemma enorm_schwarzSymmetrization_ae (hΩ : IsBounded (Ω : Set E))
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) :
    (fun x ↦ ‖W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p μ (symmetrizedBallOpens μ Ω) p) x‖ₑ) =ᵐ[μ.restrict (symmetrizedBall μ Ω)]
      symmDecreasingRearr μ Ω (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p μ Ω p) y|) := by
  filter_upwards [W1p0.schwarzSymmetrization_value_ae hΩ hp1 hp_top u,
    symmDecreasingRearr_ofReal_abs_ae_ne_top hp_top u] with x hx hfx
  rw [hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfx]

/-- **Equimeasurability of `W1p0.schwarzSymmetrization u`**: `‖u*‖ₑ` on `Ω*` is equimeasurable
with `‖u‖ₑ` on `Ω`. -/
theorem W1p0.equimeasurable_schwarzSymmetrization (hΩ : IsBounded (Ω : Set E))
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) :
    Equimeasurable
      (fun x ↦ ‖W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p μ (symmetrizedBallOpens μ Ω) p) x‖ₑ)
      (μ.restrict (symmetrizedBall μ Ω))
      (fun y ↦ ‖W1p.value (u : W1p μ Ω p) y‖ₑ)
      (μ.restrict Ω) :=
  (Equimeasurable.of_ae_eq (enorm_schwarzSymmetrization_ae hΩ hp1 hp_top u)).trans
    ((equimeasurable_symmDecreasingRearr μ Ω.isOpen.measurableSet.nullMeasurableSet _).trans
      (Equimeasurable.of_ae_eq (.of_forall fun y ↦ by simp [Real.eNorm_eq_ofReal_abs])))

/-- **`L^q` norm preservation for all `q ∈ [0, ∞]`** (including `q = ∞`) under
`W1p0.schwarzSymmetrization`. -/
@[simp]
theorem W1p0.eLpNorm_value_schwarzSymmetrization (hΩ : IsBounded (Ω : Set E))
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) (q : ℝ≥0∞) :
    eLpNorm (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p μ (symmetrizedBallOpens μ Ω) p)) q (μ.restrict (symmetrizedBall μ Ω)) =
      eLpNorm (W1p.value (u : W1p μ Ω p)) q (μ.restrict Ω) := by
  rw [← coe_symmetrizedBallOpens μ Ω]
  exact (eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable _)
    (measurable_symmDecreasingRearr μ Ω _).aestronglyMeasurable
    ((enorm_schwarzSymmetrization_ae hΩ hp1 hp_top u).mono fun x hx ↦ by
      rw [eNorm_eq_self]; exact hx)).trans (eLpNorm_symmDecreasingRearr_ofReal_abs u q)

/-- **Orlicz / Moser–Trudinger extended integral preservation**: for any measurable
`F : ℝ≥0∞ → ℝ≥0∞`, `∫⁻ x in Ω*, F ‖u* x‖ₑ ∂μ = ∫⁻ x in Ω, F ‖u x‖ₑ ∂μ`. -/
theorem W1p0.setLIntegral_comp_enorm_schwarzSymmetrization (hΩ : IsBounded (Ω : Set E))
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) {F : ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in symmetrizedBall μ (Ω : Set E),
        F ‖W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p μ (symmetrizedBallOpens μ Ω) p) x‖ₑ ∂μ =
      ∫⁻ x in (Ω : Set E), F ‖W1p.value (u : W1p μ Ω p) x‖ₑ ∂μ := by
  rw [lintegral_congr_ae ((enorm_schwarzSymmetrization_ae hΩ hp1 hp_top u).mono fun x hx ↦
    congrArg F hx),
    setLIntegral_comp_symmDecreasingRearr_eq μ Ω.isOpen.measurableSet.nullMeasurableSet
      hΩ.measure_lt_top.ne (aemeasurable_ofReal_abs_value u) hF]
  exact lintegral_congr fun y ↦ by simp [Real.eNorm_eq_ofReal_abs]

/-- **Bochner integral preservation**: for any measurable `F : ℝ → ℝ`,
`∫ x in Ω*, F (u* x) ∂μ = ∫ x in Ω, F |u x| ∂μ`. -/
theorem W1p0.setIntegral_comp_abs_schwarzSymmetrization (hΩ : IsBounded (Ω : Set E))
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ x in symmetrizedBall μ (Ω : Set E),
        F (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p μ (symmetrizedBallOpens μ Ω) p) x) ∂μ =
      ∫ x in (Ω : Set E), F |W1p.value (u : W1p μ Ω p) x| ∂μ := by
  have hcongr : ∫ x in symmetrizedBall μ (Ω : Set E),
        F (W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p μ (symmetrizedBallOpens μ Ω) p) x) ∂μ =
      ∫ x in symmetrizedBall μ (Ω : Set E),
        (F ∘ ENNReal.toReal) (symmDecreasingRearr μ Ω
          (fun y ↦ ENNReal.ofReal |W1p.value (u : W1p μ Ω p) y|) x) ∂μ :=
    integral_congr_ae ((W1p0.schwarzSymmetrization_value_ae hΩ hp1 hp_top u).mono fun _ hx ↦ by
      simp [hx])
  rw [hcongr, setIntegral_comp_symmDecreasingRearr_eq μ Ω.isOpen.measurableSet.nullMeasurableSet
    hΩ.measure_lt_top.ne (aemeasurable_ofReal_abs_value u) (hF.comp ENNReal.measurable_toReal)]
  exact integral_congr_ae (.of_forall fun y ↦ by simp [ENNReal.toReal_ofReal (abs_nonneg _)])

/-- **Radial decreasing profile of `W1p0.schwarzSymmetrization u`**: in any nontrivial space,
`u*` agrees almost everywhere on `Ω*` with `x ↦ g ‖x‖`, where `g : ℝ → ℝ` is nonnegative,
antitone on `(0, ∞)`, and vanishes for `r ≥ symmetrizedRadius μ Ω`. -/
theorem W1p0.exists_radial_profile_schwarzSymmetrization [Nontrivial E]
    (hΩ : IsBounded (Ω : Set E)) (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : W1p0 μ Ω p) :
    ∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ AntitoneOn g (Ioi 0) ∧
      (∀ r, symmetrizedRadius μ (Ω : Set E) ≤ r → g r = 0) ∧
      ⇑(W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p μ (symmetrizedBallOpens μ Ω) p)) =ᵐ[μ.restrict (symmetrizedBall μ Ω)]
        fun x ↦ g ‖x‖ := by
  let f : E → ℝ≥0∞ := (Ω : Set E).indicator fun y ↦ ENNReal.ofReal |W1p.value (u : W1p μ Ω p) y|
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine ⟨schwarzRearrangementProfile μ f, schwarzRearrangementProfile_nonneg μ f, ?_,
    fun _ hr ↦ schwarzRearrangementProfile_eq_zero_of_symmetrizedRadius_le μ
      hΩ.measure_lt_top.ne _ hr, ?_⟩
  · refine schwarzRearrangementProfile_antitoneOn_Ioi μ
      ((aemeasurable_indicator_iff Ω.isOpen.measurableSet).2 (aemeasurable_ofReal_abs_value u))
      hpr0 fun htop ↦ ?_
    have hpow : (fun x ↦ f x ^ p.toReal) =
        (Ω : Set E).indicator fun x ↦ ‖W1p.value (u : W1p μ Ω p) x‖ₑ ^ p.toReal := by
      ext x; by_cases hx : x ∈ (Ω : Set E)
      · simp [f, hx, Real.eNorm_eq_ofReal_abs]
      · simp [f, hx, ENNReal.zero_rpow_of_pos hpr0]
    rw [hpow, lintegral_indicator Ω.isOpen.measurableSet] at htop
    have hlt := (Lp.memLp (W1p.value (u : W1p μ Ω p))).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable _),
      htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hpr0)] at hlt
    exact hlt.ne rfl
  · filter_upwards [W1p0.schwarzSymmetrization_value_ae hΩ hp1 hp_top u] with x hx
    rw [hx, symmDecreasingRearr_def, schwarzRearrangementProfile_norm]

/-- **Lipschitz radial decreasing profile for test-function inputs**: for `φ ∈ C_c^∞(Ω)`, the
Schwarz symmetrization of `W1p.ofTestFunctionₗ φ` agrees almost everywhere on `Ω*` with `x ↦ g ‖x‖`
for a nonnegative, globally antitone profile `g : ℝ → ℝ` that is Lipschitz on `[0, ∞)` and vanishes
for `r ≥ symmetrizedRadius μ Ω`. -/
theorem W1p0.exists_lipschitz_radial_profile_ofTestFunction [Nontrivial E]
    (hΩ : IsBounded (Ω : Set E)) (hp1 : 1 < p) (hp_top : p ≠ ∞) (φ : 𝓓(Ω, ℝ)) :
    ∃ (K : ℝ≥0) (g : ℝ → ℝ), (∀ r, 0 ≤ g r) ∧ Antitone g ∧ LipschitzOnWith K g (Ici 0) ∧
      (∀ r, symmetrizedRadius μ (Ω : Set E) ≤ r → g r = 0) ∧
      ⇑(W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top
        ⟨W1p.ofTestFunctionₗ μ Ω p φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
        W1p μ (symmetrizedBallOpens μ Ω) p)) =ᵐ[μ.restrict (symmetrizedBall μ Ω)]
        fun x ↦ g ‖x‖ := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_testFunction φ
  let h : E → ℝ := fun x ↦ |(φ : E → ℝ) x|
  have hh_lip : LipschitzWith K h := by
    simpa [h, Function.comp_def, Real.norm_eq_abs] using lipschitzWith_one_norm.comp hK
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hind : (Ω : Set E).indicator (fun y ↦ ENNReal.ofReal (h y)) =
      fun y ↦ ENNReal.ofReal (h y) := by
    ext y; by_cases hy : y ∈ (Ω : Set E)
    · simp [hy]
    · simp [hy, h, image_eq_zero_of_notMem_tsupport fun hc ↦ hy (φ.tsupport_subset hc)]
  refine ⟨K, schwarzRearrangementProfile μ (fun y ↦ ENNReal.ofReal (h y)),
    schwarzRearrangementProfile_nonneg μ _,
    schwarzRearrangementProfile_antitone μ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (essSup_le_of_ae_le _ (.of_forall fun y ↦
        ENNReal.ofReal_le_ofReal (by simpa [h, Real.norm_eq_abs] using hM y)))),
    lipschitzOnWith_schwarzRearrangementProfile_Ici μ hh_lip,
    fun _ hr ↦ (by
      rw [← hind]
      exact schwarzRearrangementProfile_eq_zero_of_symmetrizedRadius_le μ
        hΩ.measure_lt_top.ne _ hr), ?_⟩
  have hcongr : symmDecreasingRearr μ (Ω : Set E)
      (fun y ↦ ENNReal.ofReal |W1p.value (W1p.ofTestFunctionₗ μ Ω p φ) y|) =
      schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (h y)) := by
    rw [symmDecreasingRearr_congr_ae_restrict μ Ω.isOpen.measurableSet.nullMeasurableSet
      (g := fun y ↦ ENNReal.ofReal (h y))
      ((W1p.value_ofTestFunctionₗ_ae (mu := μ) (Omega := Ω) (p := p) φ).mono fun y hy ↦ by
        dsimp only [h]; rw [hy]),
      symmDecreasingRearr_def, hind]
  filter_upwards [W1p0.schwarzSymmetrization_value_ae hΩ hp1 hp_top
    ⟨W1p.ofTestFunctionₗ μ Ω p φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩] with x hx
  rw [hx, hcongr, schwarzRearrangementProfile_norm]

/-- **Non-vacuity witness**: on the unit ball `Ω = B(0, 1) ⊆ ℝ¹` with `p = 2`, there exists a
nonzero `u ∈ W^{1,2}_0(Ω)` whose Schwarz symmetrization `u* ∈ W^{1,2}_0(Ω*)` is nonzero and
satisfies the Pólya–Szegő gradient inequality. -/
theorem W1p0.exists_nonzero_schwarzSymmetrization_polyaSzego :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := isBounded_ball
    let hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
    let hp_top : (2 : ℝ≥0∞) ≠ ∞ := by decide
    ∃ u : W1p0 volume Ω 2,
      W1p.value (u : W1p volume Ω 2) ≠ 0 ∧
      W1p.value (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
        W1p volume (symmetrizedBallOpens volume Ω) 2) ≠ 0 ∧
      eLpNorm (W1p.gradient (W1p0.schwarzSymmetrization hΩ hp1 hp_top u :
          W1p volume (symmetrizedBallOpens volume Ω) 2)) 2
          (volume.restrict (symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin 1))))) ≤
        eLpNorm (W1p.gradient (u : W1p volume Ω 2)) 2 (volume.restrict Ω) := by
  intro Ω hΩ hp1 hp_top
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨u, hu⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2)
    ⟨0, mem_ball_self zero_lt_one⟩
  refine ⟨u, hu, ?_, W1p0.eLpNorm_gradient_schwarzSymmetrization_le hΩ hp1 hp_top u⟩
  intro hzero
  have heq := W1p0.eLpNorm_value_schwarzSymmetrization hΩ hp1 hp_top u 2
  rw [hzero] at heq
  exact hu (norm_eq_zero.1 (by
    rw [Lp.norm_def, ← heq, ← coe_symmetrizedBallOpens volume Ω, ← Lp.norm_def, norm_zero]))

end W1p0PolyaSzego

end TauCeti

end
