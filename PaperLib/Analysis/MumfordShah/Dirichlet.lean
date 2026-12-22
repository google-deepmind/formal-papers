/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MumfordShah.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.MumfordShah.LocalGeometry
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Sobolev.Local.Locality
import TauCeti.Analysis.Sobolev.Local.W1p
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Circle

/-!
# Dirichlet Mumford–Shah Estimates, Truncation, and Gap-Opening Comparisons

Analytical tools for the planar Dirichlet Mumford–Shah problem on `ℂ`:

1. **Truncation energy inequality**: clamping a real-valued function to `[-M, M]` via
   `MeasureTheory.msTruncate M u` preserves local `W^{1,2}` regularity and does not increase the
   weak Dirichlet energy or the Dirichlet Mumford–Shah energy when `|g| ≤ M` outside the domain.
2. **Disk and circle energy computations**: the `1`-dimensional Hausdorff measure of
   `Metric.sphere c r`, the admissibility and energy of constant functions paired with a boundary
   circle, and the Dirichlet lower bound on a disk for affine boundary data (in particular
   `4 * π` for `z ↦ 2 * z.re` on the unit disk).
3. **Non-minimality of the boundary circle (`[B24, Proposition A.2]`)**: for any `C¹` boundary datum
   `g` and `0 < r`, `(u, Metric.sphere c r)` is never a Dirichlet Mumford–Shah minimizer on
   `Metric.ball c r`.
4. **Local gap-opening comparison (`[DLF, Lemma 4.3.1]`)**: if a closed crack set `K` contains a
   nontrivial connected component `S` through `x ∈ B` and locally bounds an open region `D` where
   `u` is a.e. constant `f x` while `u` agrees a.e. with a `C¹` function `f` outside `D ∪ K`, then
   opening a small gap of radius `δ` in `K` strictly lowers the Dirichlet Mumford–Shah energy.

## Main declarations

- `MeasureTheory.msTruncate`, `MeasureTheory.msTruncate_def`, `MeasureTheory.msTruncate_apply`,
  `MeasureTheory.abs_msTruncate_le`, `MeasureTheory.memWkpLoc_msTruncate`,
  `MeasureTheory.dirichletEnergyOn_msTruncate_le`,
  `MeasureTheory.isMSDirichletAdmissible_msTruncate`,
  `MeasureTheory.msDirichletEnergy_msTruncate_le`,
  `MeasureTheory.IsMSDirichletMinimizer.msTruncate`,
  `MeasureTheory.IsNormalizedMSDirichletMinimizer.msTruncate`: truncation in `W^{1,2}_loc` and
  Dirichlet energy monotonicity.
- `MeasureTheory.hausdorffMeasure_one_sphere`,
  `MeasureTheory.isMSDirichletAdmissible_const_sphere`,
  `MeasureTheory.msDirichletEnergy_const_sphere`,
  `MeasureTheory.msDirichletEnergy_ball_affine_ge`,
  `MeasureTheory.four_pi_le_msDirichletEnergy_unitBall_two_re`: circle Hausdorff measure and disk
  Dirichlet energy bounds.
- `MeasureTheory.not_isMSDirichletMinimizer_sphere`,
  `MeasureTheory.ne_sphere_of_isNormalizedMSDirichletMinimizer`: non-minimality of boundary circles.
- `MeasureTheory.not_isMSDirichletMinimizer_of_gapOpening`: local gap-opening comparison theorem.

## References

* Francesco Deangelis, Camillo De Lellis, Matteo Focardi, *A remark on the global minimality of
  the cracktip*, arXiv:2610.33900 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Pointwise Topology

/-! ### Truncation in `W^{1,2}_loc` and Dirichlet energy monotonicity -/

/-- Clamp a real-valued function `u : ℂ → ℝ` symmetrically to the interval `[-M, M]`. -/
def msTruncate (M : ℝ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  max (-M) (min M (u z))

/-- Definitional unfolding of `MeasureTheory.msTruncate`. -/
theorem msTruncate_def (M : ℝ) (u : ℂ → ℝ) :
    msTruncate M u = fun z ↦ max (-M) (min M (u z)) := by
  rfl

@[simp, grind =]
theorem msTruncate_apply (M : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    msTruncate M u z = max (-M) (min M (u z)) := by
  rfl

/-- For `0 ≤ M`, `MeasureTheory.msTruncate M u` is everywhere bounded in absolute value by `M`. -/
theorem abs_msTruncate_le {M : ℝ} (hM : 0 ≤ M) (u : ℂ → ℝ) (z : ℂ) :
    |msTruncate M u z| ≤ M := by
  rw [msTruncate_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self hM) (min_le_left _ _)⟩

/-- For `0 ≤ M`, `|msTruncate M u z| ≤ |u z|` pointwise. -/
theorem abs_msTruncate_le_abs {M : ℝ} (hM : 0 ≤ M) (u : ℂ → ℝ) (z : ℂ) :
    |msTruncate M u z| ≤ |u z| := by
  rw [msTruncate_apply]
  rcases le_total (u z) (-M) with hlo | hlo
  · rw [min_eq_right (hlo.trans (neg_le_self hM)), max_eq_left hlo, abs_neg,
      abs_of_nonneg hM, abs_of_nonpos (hlo.trans (neg_nonpos.2 hM))]
    linarith
  · rw [max_eq_right (le_min (neg_le_self hM) hlo)]
    rcases le_total (u z) M with hhi | hhi
    · rw [min_eq_right hhi]
    · rw [min_eq_left hhi, abs_of_nonneg hM, abs_of_nonneg (hM.trans hhi)]
      exact hhi

/-- Where `|u z| ≤ M`, `MeasureTheory.msTruncate M u z` agrees with `u z`. -/
theorem msTruncate_eq_self_of_abs_le {M : ℝ} {u : ℂ → ℝ} {z : ℂ} (hz : |u z| ≤ M) :
    msTruncate M u z = u z := by
  obtain ⟨hlo, hhi⟩ := abs_le.1 hz
  rw [msTruncate_apply, min_eq_right hhi, max_eq_right hlo]

private theorem truncate_real_eq_sub_posPartAbove {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    t - max (t - M) 0 + max (-t - M) 0 = max (-M) (min M t) := by
  rcases lt_or_ge M t with htM | htM
  · rw [max_eq_left (sub_nonneg.2 htM.le), max_eq_right (by linarith),
      min_eq_left htM.le, max_eq_right (neg_le_self hM)]; ring
  · rcases lt_or_ge t (-M) with htm | htm
    · rw [max_eq_right (sub_nonpos.2 htM), max_eq_left (by linarith),
        min_eq_right htM, max_eq_left htm.le]; ring
    · rw [max_eq_right (sub_nonpos.2 htM), max_eq_right (by linarith),
        min_eq_right htM, max_eq_right htm]; ring

private noncomputable def w1pTruncate {W : Opens ℂ} {M : ℝ} (hM : 0 ≤ M)
    (v : TauCeti.W1p volume W 2) : TauCeti.W1p volume W 2 :=
  v - TauCeti.W1p.posPartAbove (by norm_num) hM v +
    TauCeti.W1p.posPartAbove (by norm_num) hM (-v)

private theorem w1pTruncate_value_ae {W : Opens ℂ} {M : ℝ} (hM : 0 ≤ M) {u : ℂ → ℝ}
    (v : TauCeti.W1p volume W 2) (hv : TauCeti.W1p.value v =ᵐ[volume.restrict W] u) :
    TauCeti.W1p.value (w1pTruncate hM v) =ᵐ[volume.restrict W] msTruncate M u := by
  have hsub := TauCeti.W1p.value_sub_ae v (TauCeti.W1p.posPartAbove (by norm_num) hM v)
  have hadd := TauCeti.W1p.value_add_ae (v - TauCeti.W1p.posPartAbove (by norm_num) hM v)
    (TauCeti.W1p.posPartAbove (by norm_num) hM (-v))
  filter_upwards [hv, hadd, hsub, TauCeti.W1p.value_posPartAbove_ae (by norm_num) hM v,
    TauCeti.W1p.value_posPartAbove_ae (by norm_num) hM (-v),
    TauCeti.W1p.value_neg_ae v] with z hzv ha hs hp1 hp2 hn
  rw [w1pTruncate, ha, Pi.add_apply, hs, Pi.sub_apply, hp1, hp2, hn, Pi.neg_apply,
    truncate_real_eq_sub_posPartAbove hM, msTruncate_apply, hzv]

private theorem w1pTruncate_norm_gradient_ae_le {W : Opens ℂ} {M : ℝ} (hM : 0 ≤ M)
    (v : TauCeti.W1p volume W 2) :
    ∀ᵐ z ∂volume.restrict W,
      ‖TauCeti.W1p.gradient (w1pTruncate hM v) z‖ ≤ ‖TauCeti.W1p.gradient v z‖ := by
  have hg :
      ⇑(TauCeti.W1p.gradient (w1pTruncate hM v)) =ᵐ[volume.restrict W]
        ⇑(TauCeti.W1p.gradient v) -
          ⇑(TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove (by norm_num) hM v)) +
          ⇑(TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove (by norm_num) hM (-v))) := by
    have hadd := TauCeti.W1p.gradient_add_ae
      (v - TauCeti.W1p.posPartAbove (by norm_num) hM v)
      (TauCeti.W1p.posPartAbove (by norm_num) hM (-v))
    have hsub := TauCeti.W1p.gradient_sub_ae v (TauCeti.W1p.posPartAbove (by norm_num) hM v)
    filter_upwards [hadd, hsub] with z hz1 hz2
    rw [w1pTruncate]
    simp only [Pi.add_apply, Pi.sub_apply] at hz1 hz2 ⊢
    rw [hz1, hz2]
  filter_upwards [hg,
    TauCeti.W1p.gradient_posPartAbove_ae (by norm_num) hM v,
    TauCeti.W1p.gradient_posPartAbove_ae (by norm_num) hM (-v),
    TauCeti.W1p.gradient_neg_ae v,
    TauCeti.W1p.value_neg_ae v] with z hz hg1 hg2 hzn hvn
  rw [hz, Pi.add_apply, Pi.sub_apply, hg1, hg2]
  have hneg_val : TauCeti.W1p.value (-v) z = -TauCeti.W1p.value v z := hvn
  rcases lt_or_ge M (TauCeti.W1p.value v z) with hhi | hhi
  · have h2 : z ∉ {x | M < TauCeti.W1p.value (-v) x} := by
      simp only [Set.mem_ofPred_eq, hneg_val]; linarith
    rw [indicator_of_mem hhi, indicator_of_notMem h2, sub_self, zero_add, norm_zero]
    exact norm_nonneg _
  · rcases lt_or_ge (TauCeti.W1p.value v z) (-M) with hlo | hlo
    · have h2 : z ∈ {x | M < TauCeti.W1p.value (-v) x} := by
        simp only [Set.mem_ofPred_eq, hneg_val]; linarith
      rw [indicator_of_notMem (not_lt.2 hhi), indicator_of_mem h2, sub_zero, hzn,
        Pi.neg_apply, add_neg_cancel, norm_zero]
      exact norm_nonneg _
    · have h2 : z ∉ {x | M < TauCeti.W1p.value (-v) x} := by
        simp only [Set.mem_ofPred_eq, hneg_val]; linarith
      rw [indicator_of_notMem (not_lt.2 hhi), indicator_of_notMem h2, sub_zero, add_zero]

private theorem memWkpLoc_msTruncate_opens {Ω : Opens ℂ} {M : ℝ} (hM : 0 ≤ M) {u : ℂ → ℝ}
    (hu : TauCeti.MemWkpLoc 2 (Ω : Set ℂ) 1 u) :
    TauCeti.MemWkpLoc 2 (Ω : Set ℂ) 1 (msTruncate M u) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine TauCeti.memWkpLoc_one_iff_memW1pLoc.2
    (TauCeti.memW1pLoc_iff_forall_w1p.2 fun W hWc hWΩ ↦ ?_)
  obtain ⟨v, hv⟩ := TauCeti.memW1pLoc_iff_forall_w1p.1
    (TauCeti.memWkpLoc_one_iff_memW1pLoc.1 hu) W hWc hWΩ
  exact ⟨w1pTruncate hM v, w1pTruncate_value_ae hM v hv⟩

private theorem norm_weakFDeriv_msTruncate_ae_le {Ω : Opens ℂ} {M : ℝ} (hM : 0 ≤ M) {u : ℂ → ℝ}
    (hu : TauCeti.MemWkpLoc 2 (Ω : Set ℂ) 1 u) {Du Dw : ℂ → ℂ →L[ℝ] ℝ}
    (hDu : TauCeti.HasWeakFDerivOn volume Ω u Du)
    (hDw : TauCeti.HasWeakFDerivOn volume Ω (msTruncate M u) Dw) :
    ∀ᵐ z ∂volume.restrict Ω, ‖Dw z‖ ≤ ‖Du z‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set N : Set ℂ := {z ∈ (Ω : Set ℂ) | ¬ ‖Dw z‖ ≤ ‖Du z‖}
  have hN : volume N = 0 := by
    refine measure_null_of_locally_null N fun x hx ↦ ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx.1
    set W : Opens ℂ := ⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩
    have hWcl : closure (W : Set ℂ) ⊆ Ω :=
      (closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (half_lt_self hr))).trans
        hball
    have hWc : IsCompact (closure (W : Set ℂ)) :=
      (isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
    obtain ⟨v, hv, hgv⟩ := (TauCeti.memWkpLoc_one_iff_memW1pLoc.1 hu).exists_w1p hDu hWc hWcl
    have hDwW : Dw =ᵐ[volume.restrict W]
        fun z ↦ innerSL ℝ (TauCeti.W1p.gradient (w1pTruncate hM v) z) :=
      (hDw.mono (SetLike.coe_subset_coe.1 (subset_closure.trans hWcl))).ae_eq
        ((TauCeti.W1p.hasWeakFDerivOn (w1pTruncate hM v)).congr_ae (w1pTruncate_value_ae hM v hv))
    have hae : ∀ᵐ z ∂volume.restrict W, ‖Dw z‖ ≤ ‖Du z‖ := by
      filter_upwards [hDwW, hgv, w1pTruncate_norm_gradient_ae_le hM v] with z hzDw hzgv hle
      rw [hzDw, innerSL_apply_norm]
      exact hle.trans (by rw [hzgv, LinearIsometryEquiv.norm_map])
    rw [ae_restrict_iff' W.isOpen.measurableSet, ae_iff] at hae
    refine ⟨N ∩ W, inter_mem_nhdsWithin N (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (half_pos hr))),
      measure_mono_null (fun z hz ↦ ?_) hae⟩
    exact fun h ↦ hz.1.2 (h hz.2)
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with z hz hzΩ
  by_contra hnot; exact hz ⟨hzΩ, hnot⟩

/-- Truncating a function in `W^{1,2}_loc(Ω)` to `[-M, M]` (`0 ≤ M`) preserves `W^{1,2}_loc(Ω)`. -/
theorem memWkpLoc_msTruncate {Ω : Set ℂ} {M : ℝ} (hM : 0 ≤ M) {u : ℂ → ℝ}
    (hu : TauCeti.MemWkpLoc 2 Ω 1 u) : TauCeti.MemWkpLoc 2 Ω 1 (msTruncate M u) := by
  have htr : TauCeti.MemWkpLoc 2 (Opens.interior Ω : Set ℂ) 1 (msTruncate M u) :=
    memWkpLoc_msTruncate_opens hM (hu.mono interior_subset)
  obtain ⟨Dw, hDw, -⟩ := htr.exists_weakFDeriv_of_isOpen
  obtain ⟨Du, hDu, hDuLp⟩ := hu.exists_weakFDeriv
  have hle := norm_weakFDeriv_msTruncate_ae_le hM (hu.mono interior_subset) hDu hDw
  have hmeas_ind : AEStronglyMeasurable ((interior Ω).indicator Dw) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_interior).2
      hDw.locallyIntegrableOn_deriv.aestronglyMeasurable
  refine TauCeti.memWkpLoc_succ_iff.2 ⟨TauCeti.memLpLoc_iff.2 fun K hKΩ hKc ↦ ?_,
    (interior Ω).indicator Dw,
    hDw.congr_ae_deriv (indicator_ae_eq_restrict measurableSet_interior.nullMeasurableSet).symm,
    TauCeti.memWkpLoc_zero_iff.2 (TauCeti.memLpLoc_iff.2 fun K hKΩ hKc ↦ ?_)⟩
  · have hcont : Continuous fun t : ℝ ↦ max (-M) (min M t) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact (TauCeti.memLpLoc_iff.1 hu.memLpLoc K hKΩ hKc).of_le
      (hcont.comp_aestronglyMeasurable
        (TauCeti.memLpLoc_iff.1 hu.memLpLoc K hKΩ hKc).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using abs_msTruncate_le_abs hM u z)
  · refine (TauCeti.memLpLoc_iff.1 (TauCeti.memWkpLoc_zero_iff.1 hDuLp) K hKΩ hKc).of_le
      hmeas_ind.restrict ?_
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_interior).1 hle)] with z hz
    by_cases hzi : z ∈ interior Ω
    · simp only [indicator_of_mem hzi]; exact hz hzi
    · simp only [indicator_of_notMem hzi, norm_zero]; exact norm_nonneg _

/-- Truncating `u ∈ W^{1,2}_loc(Ω)` to `[-M, M]` (`0 ≤ M`) does not increase the weak Dirichlet
energy on any `s ⊆ Ω`. -/
theorem dirichletEnergyOn_msTruncate_le {Ω : Opens ℂ} {M : ℝ} (hM : 0 ≤ M) {u : ℂ → ℝ}
    (hu : TauCeti.MemWkpLoc 2 (Ω : Set ℂ) 1 u) {s : Set ℂ} (hs : s ⊆ Ω) :
    dirichletEnergyOn Ω (msTruncate M u) s ≤ dirichletEnergyOn Ω u s := by
  obtain ⟨Du, hDu, -⟩ := hu.exists_weakFDeriv_of_isOpen
  obtain ⟨Dw, hDw, -⟩ := (memWkpLoc_msTruncate hM hu).exists_weakFDeriv_of_isOpen
  rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDw hs,
    dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDu hs]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl)
    (norm_weakFDeriv_msTruncate_ae_le hM hu hDu hDw)] with z hz
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hz 2)

private theorem piecewise_msTruncate_eq (B : Set ℂ) [DecidablePred (· ∈ B)] {M : ℝ}
    {g u : ℂ → ℝ} (hg : ∀ z ∉ B, |g z| ≤ M) :
    Set.piecewise B (msTruncate M u) g = msTruncate M (Set.piecewise B u g) := by
  ext z; by_cases hz : z ∈ B
  · simp [Set.piecewise_eq_of_mem _ _ _ hz]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hz, msTruncate_apply, Set.piecewise_eq_of_notMem _ _ _ hz]
    exact (msTruncate_eq_self_of_abs_le (hg z hz)).symm

/-- Truncating `u` to `[-M, M]` (`0 ≤ M`) preserves Dirichlet Mumford–Shah admissibility when
`|g| ≤ M` outside `B`. -/
theorem isMSDirichletAdmissible_msTruncate {B : Set ℂ} {g u : ℂ → ℝ} {K : Set ℂ} {M : ℝ}
    (hM : 0 ≤ M) (h : IsMSDirichletAdmissible B g u K) (hg : ∀ z ∉ B, |g z| ≤ M) :
    IsMSDirichletAdmissible B g (msTruncate M u) K := by
  classical
  have heq := piecewise_msTruncate_eq B (u := u) hg
  have hs : B \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := by
    change B \ K ⊆ interior Kᶜ
    rw [h.isClosed.isOpen_compl.interior_eq]; exact sdiff_subset_compl B K
  have hu_open : TauCeti.MemWkpLoc 2 (Opens.interior Kᶜ : Set ℂ) 1 (Set.piecewise B u g) := by
    simpa only [Opens.coe_interior, h.isClosed.isOpen_compl.interior_eq] using h.memWkpLoc
  have hle : dirichletEnergyOn (Opens.interior Kᶜ) (Set.piecewise B (msTruncate M u) g) (B \ K) ≤
      dirichletEnergyOn (Opens.interior Kᶜ) (Set.piecewise B u g) (B \ K) := by
    rw [heq]; exact dirichletEnergyOn_msTruncate_le hM hu_open hs
  refine isMSDirichletAdmissible_iff.2
    ⟨h.isClosed, h.subset_closure, heq ▸ memWkpLoc_msTruncate hM h.memWkpLoc, ?_⟩
  rw [msDirichletEnergy_def]
  exact lt_of_le_of_lt (add_le_add_left hle _)
    (msDirichletEnergy_def B g u K ▸ h.msDirichletEnergy_lt_top)

/-- Truncating `u` to `[-M, M]` (`0 ≤ M`) does not increase the Dirichlet Mumford–Shah energy when
`u` is admissible and `|g| ≤ M` outside `B`. -/
theorem msDirichletEnergy_msTruncate_le {B : Set ℂ} {g u : ℂ → ℝ} {K : Set ℂ} {M : ℝ}
    (hM : 0 ≤ M) (h : IsMSDirichletAdmissible B g u K) (hg : ∀ z ∉ B, |g z| ≤ M) :
    msDirichletEnergy B g (msTruncate M u) K ≤ msDirichletEnergy B g u K := by
  classical
  have hs : B \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := by
    change B \ K ⊆ interior Kᶜ
    rw [h.isClosed.isOpen_compl.interior_eq]; exact sdiff_subset_compl B K
  have hu_open : TauCeti.MemWkpLoc 2 (Opens.interior Kᶜ : Set ℂ) 1 (Set.piecewise B u g) := by
    simpa only [Opens.coe_interior, h.isClosed.isOpen_compl.interior_eq] using h.memWkpLoc
  rw [msDirichletEnergy_def, msDirichletEnergy_def, piecewise_msTruncate_eq B (u := u) hg]
  exact add_le_add_left (dirichletEnergyOn_msTruncate_le hM hu_open hs) _

/-- Truncating a Dirichlet Mumford–Shah minimizer `u` to `[-M, M]` (`0 ≤ M`) preserves
minimality when `|g| ≤ M` outside `B`. -/
theorem IsMSDirichletMinimizer.msTruncate {B : Set ℂ} {g u : ℂ → ℝ} {K : Set ℂ} {M : ℝ}
    (h : IsMSDirichletMinimizer B g u K) (hM : 0 ≤ M) (hg : ∀ z ∉ B, |g z| ≤ M) :
    IsMSDirichletMinimizer B g (msTruncate M u) K :=
  isMSDirichletMinimizer_iff.2
    ⟨isMSDirichletAdmissible_msTruncate hM h.isMSDirichletAdmissible hg, fun _ _ hvJ ↦
      (msDirichletEnergy_msTruncate_le hM h.isMSDirichletAdmissible hg).trans (h.energy_le hvJ)⟩

/-- Truncating a normalized Dirichlet Mumford–Shah minimizer `u` to `[-M, M]` (`0 ≤ M`)
preserves normalized minimality when `|g| ≤ M` outside `B`. -/
theorem IsNormalizedMSDirichletMinimizer.msTruncate {B : Set ℂ} {g u : ℂ → ℝ} {K : Set ℂ} {M : ℝ}
    (h : IsNormalizedMSDirichletMinimizer B g u K) (hM : 0 ≤ M) (hg : ∀ z ∉ B, |g z| ≤ M) :
    IsNormalizedMSDirichletMinimizer B g (msTruncate M u) K :=
  isNormalizedMSDirichletMinimizer_iff.2
    ⟨h.isNormalizedSet, h.isMSDirichletMinimizer.msTruncate hM hg⟩

/-! ### Circle Hausdorff measure and disk Dirichlet energy tools -/

/-- A circle `Metric.sphere c r` in `ℂ` has `1`-dimensional Hausdorff measure `2 * π * r`. -/
theorem hausdorffMeasure_one_sphere (c : ℂ) (r : ℝ) :
    μH[1] (Metric.sphere c r) = ENNReal.ofReal (2 * Real.pi * r) := by
  rw [← Measure.euclideanHausdorffMeasure_one, Complex.euclideanHausdorffMeasure_sphere]

private theorem volume_sphere_eq_zero (c : ℂ) (r : ℝ) : volume (Metric.sphere c r) = 0 :=
  volume_eq_zero_of_hausdorffMeasure_one_ne_top
    (hausdorffMeasure_one_sphere c r ▸ ENNReal.ofReal_ne_top)

private theorem memWkpLoc_piecewise_const_sphere {c : ℂ} {r : ℝ} {g : ℂ → ℝ}
    [DecidablePred (· ∈ Metric.ball c r)]
    (hg : TauCeti.MemWkpLoc 2 (Metric.closedBall c r)ᶜ 1 g) (d : ℝ) :
    TauCeti.MemWkpLoc 2 (Metric.sphere c r)ᶜ 1 (Set.piecewise (Metric.ball c r) (fun _ ↦ d) g) := by
  let O : Bool → Opens ℂ := fun b ↦ if b then ⟨Metric.ball c r, Metric.isOpen_ball⟩
    else ⟨(Metric.closedBall c r)ᶜ, isClosed_closedBall.isOpen_compl⟩
  have hcov : (Metric.sphere c r)ᶜ ⊆ ⋃ b : Bool, (O b : Set ℂ) := fun z hz ↦ by
    rw [mem_compl_iff, Metric.mem_sphere] at hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · exact mem_iUnion.2 ⟨true, hlt⟩
    · exact mem_iUnion.2 ⟨false, by simpa [O, Metric.mem_closedBall] using hgt⟩
  refine (TauCeti.memWkpLoc_iff_forall_inter O hcov).2 fun b ↦ ?_
  cases b
  · have heq : (Set.piecewise (Metric.ball c r) (fun _ ↦ d) g) =ᵐ[
        volume.restrict ((Metric.sphere c r)ᶜ ∩ (O false : Set ℂ))] g :=
      ae_restrict_of_forall_mem (isClosed_sphere.isOpen_compl.inter (O false).isOpen).measurableSet
        fun z hz ↦
          Set.piecewise_eq_of_notMem _ _ _ (fun hb ↦ hz.2 (Metric.ball_subset_closedBall hb))
    exact (hg.mono inter_subset_right).congr_ae heq.symm
  · have heq : (Set.piecewise (Metric.ball c r) (fun _ ↦ d) g) =ᵐ[
        volume.restrict ((Metric.sphere c r)ᶜ ∩ (O true : Set ℂ))] fun _ ↦ d :=
      ae_restrict_of_forall_mem (isClosed_sphere.isOpen_compl.inter (O true).isOpen).measurableSet
        fun z hz ↦ Set.piecewise_eq_of_mem _ _ _ hz.2
    exact (TauCeti.memWkpLoc_const d).congr_ae heq.symm

private theorem dirichletEnergy_piecewise_const_sphere {c : ℂ} {r : ℝ} {g : ℂ → ℝ}
    [DecidablePred (· ∈ Metric.ball c r)]
    (hg : TauCeti.MemWkpLoc 2 (Metric.closedBall c r)ᶜ 1 g) (d : ℝ) :
    dirichletEnergyOn (Opens.interior (Metric.sphere c r)ᶜ)
      (Set.piecewise (Metric.ball c r) (fun _ ↦ d) g)
      (Metric.ball c r \ Metric.sphere c r) = 0 := by
  let Ω₁ : Opens ℂ := ⟨Metric.ball c r, Metric.isOpen_ball⟩
  let Ω₂ : Opens ℂ := Opens.interior (Metric.sphere c r)ᶜ
  have hle : Ω₁ ≤ Ω₂ := fun z hz ↦ by
    change z ∈ interior (Metric.sphere c r)ᶜ
    rw [isClosed_sphere.isOpen_compl.interior_eq, mem_compl_iff, Metric.mem_sphere]
    exact (Metric.mem_ball.1 hz).ne
  have hwkp : TauCeti.MemWkpLoc 2 (Ω₂ : Set ℂ) 1
      (Set.piecewise (Metric.ball c r) (fun _ ↦ d) g) := by
    simpa only [Ω₂, Opens.coe_interior, isClosed_sphere.isOpen_compl.interior_eq] using
      memWkpLoc_piecewise_const_sphere hg d
  obtain ⟨D, hD, -⟩ := hwkp.exists_weakFDeriv_of_isOpen
  rw [← dirichletEnergyOn_eq_of_le_opens hle ⟨D, hD⟩ (s := Metric.ball c r \ Metric.sphere c r)
    sdiff_subset]
  have heq : (Set.piecewise (Metric.ball c r) (fun _ ↦ d) g) =ᵐ[volume.restrict (Ω₁ : Set ℂ)]
      fun _ ↦ d :=
    ae_restrict_of_forall_mem Ω₁.isOpen.measurableSet fun z hz ↦ Set.piecewise_eq_of_mem _ _ _ hz
  exact (dirichletEnergyOn_congr_ae heq sdiff_subset).trans
    (dirichletEnergyOn_const_eq_zero Ω₁ d sdiff_subset)

/-- Any constant `d` paired with `Metric.sphere c r` (`0 < r`) is Dirichlet Mumford–Shah
admissible on `Metric.ball c r` whenever `g` lies in `W^{1,2}_loc` outside `Metric.closedBall c r`.
-/
theorem isMSDirichletAdmissible_const_sphere {c : ℂ} {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ}
    (hg : TauCeti.MemWkpLoc 2 (Metric.closedBall c r)ᶜ 1 g) (d : ℝ) :
    IsMSDirichletAdmissible (Metric.ball c r) g (fun _ ↦ d) (Metric.sphere c r) := by
  classical
  refine isMSDirichletAdmissible_iff.2
    ⟨isClosed_sphere, ?_, memWkpLoc_piecewise_const_sphere hg d, ?_⟩
  · rw [closure_ball c hr.ne']; exact Metric.sphere_subset_closedBall
  · rw [msDirichletEnergy_def, dirichletEnergy_piecewise_const_sphere hg d, zero_add,
      hausdorffMeasure_one_sphere]
    exact ENNReal.ofReal_lt_top

/-- Any constant `d` paired with `Metric.sphere c r` has Dirichlet Mumford–Shah energy
`2 * π * r` on `Metric.ball c r` whenever `g` lies in `W^{1,2}_loc` outside
`Metric.closedBall c r`. -/
theorem msDirichletEnergy_const_sphere {c : ℂ} {r : ℝ} {g : ℂ → ℝ}
    (hg : TauCeti.MemWkpLoc 2 (Metric.closedBall c r)ᶜ 1 g) (d : ℝ) :
    msDirichletEnergy (Metric.ball c r) g (fun _ ↦ d) (Metric.sphere c r) =
      ENNReal.ofReal (2 * Real.pi * r) := by
  classical
  rw [msDirichletEnergy_def, dirichletEnergy_piecewise_const_sphere hg d, zero_add,
    hausdorffMeasure_one_sphere]

/-- **Dirichlet principle lower bound for affine boundary data on a planar disk.** For
`g z = ⟪a, z⟫_ℝ + b` and any `u` admissible on `Metric.ball c r` (`0 < r`) with empty crack set,
the Dirichlet energy of `u` is at least that of the affine harmonic interpolant `g`, namely
`‖a‖ ^ 2 * π * r ^ 2`. -/
theorem msDirichletEnergy_ball_affine_ge {c : ℂ} {r : ℝ} (hr : 0 < r) (a : ℂ) (b : ℝ)
    {u : ℂ → ℝ} (hadm : IsMSDirichletAdmissible (Metric.ball c r)
      (fun z ↦ ⟪a, z⟫_ℝ + b) u ∅) :
    ENNReal.ofReal (‖a‖ ^ 2 * Real.pi * r ^ 2) ≤
      msDirichletEnergy (Metric.ball c r) (fun z ↦ ⟪a, z⟫_ℝ + b) u ∅ := by
  classical
  let g : ℂ → ℝ := fun z ↦ ⟪a, z⟫_ℝ + b
  let v : ℂ → ℝ := Set.piecewise (Metric.ball c r) u g
  let φ : ℂ → ℝ := v - g
  have hv_wkp : TauCeti.MemWkpLoc 2 Set.univ 1 v := by
    simpa only [compl_empty] using hadm.memWkpLoc
  have hg_c1 : ContDiff ℝ 1 g := (innerSL ℝ a).contDiff.add contDiff_const
  have hv_open : TauCeti.MemWkpLoc 2 ((⊤ : Opens ℂ) : Set ℂ) 1 v := by simpa using hv_wkp
  obtain ⟨Dv, hDv, hDvLp⟩ := hv_open.exists_weakFDeriv_of_isOpen
  have hDg_fderiv : fderiv ℝ g = fun _ ↦ innerSL ℝ a := by
    ext z y
    exact congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L y) ((innerSL ℝ a).hasFDerivAt.add_const b).fderiv
  have hDg : TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℂ) g (fun _ ↦ innerSL ℝ a) := by
    rw [← hDg_fderiv]
    exact TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hg_c1.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl).locallyIntegrableOn
        MeasurableSet.univ)
      fun z _ ↦ ((innerSL ℝ a).hasFDerivAt.add_const b).differentiableAt
  let Dφ : ℂ → ℂ →L[ℝ] ℝ := Dv - fun _ ↦ innerSL ℝ a
  have hDφ : TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℂ) φ Dφ := hDv.sub hDg
  have hχ_supp : HasCompactSupport (planarRadialBump c r) := by
    rw [HasCompactSupport, tsupport]
    refine (isCompact_closedBall c (2 * r)).of_isClosed_subset isClosed_closure ?_
    rw [support_planarRadialBump c hr]; exact closure_ball_subset_closedBall
  have hibp := (hDφ.hasWeakLineDerivOn a).integral_lineDeriv_smul_eq_neg_integral_smul
    ⟨planarRadialBump c r, contDiff_planarRadialBump c r, hχ_supp, subset_univ _⟩
  change (∫ z, lineDeriv ℝ (planarRadialBump c r) z a • φ z ∂volume) =
    -∫ z, planarRadialBump c r z • Dφ z a ∂volume at hibp
  have hleft0 : (∫ z, lineDeriv ℝ (planarRadialBump c r) z a • φ z ∂volume) = 0 := by
    have hfun : (fun z ↦ lineDeriv ℝ (planarRadialBump c r) z a • φ z) = 0 := by
      ext z; by_cases hz : z ∈ Metric.ball c r
      · have hconst : planarRadialBump c r =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
          exact planarRadialBump_eq_one_of_mem_ball c hr hw
        have hderiv0 : fderiv ℝ (planarRadialBump c r) z = 0 := by
          rw [hconst.fderiv_eq, fderiv_const_apply (1 : ℝ)]
        have hd : DifferentiableAt ℝ (planarRadialBump c r) z :=
          (contDiff_planarRadialBump c r (n := 1)).differentiable one_ne_zero z
        simp [hd.lineDeriv_eq_fderiv, hderiv0]
      · simp [φ, v, Set.piecewise_eq_of_notMem _ _ _ hz]
    rw [hfun]; simp
  have hright0 : (∫ z, planarRadialBump c r z • Dφ z a ∂volume) = 0 := by linarith [hibp, hleft0]
  have hDφ_out : ∀ᵐ z ∂volume, z ∈ (Metric.closedBall c r)ᶜ → Dφ z a = 0 := by
    have h0 : ∀ᵐ z ∂volume.restrict ((⊤ : Opens ℂ) : Set ℂ),
        z ∈ (Metric.closedBall c r)ᶜ → φ z = 0 := by
      refine ae_restrict_of_forall_mem MeasurableSet.univ fun z _ hz ↦ ?_
      simp [φ, v, Set.piecewise_eq_of_notMem _ _ _ fun hb ↦ hz (Metric.ball_subset_closedBall hb)]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (hDφ.hasWeakLineDerivOn a).ae_eq_zero_of_isOpen isClosed_closedBall.isOpen_compl h0
  have hχ_ind : (fun z ↦ planarRadialBump c r z • Dφ z a) =ᵐ[volume]
      (Metric.ball c r).indicator (fun z ↦ Dφ z a) := by
    filter_upwards [hDφ_out, measure_eq_zero_iff_ae_notMem.1 (volume_sphere_eq_zero c r)]
      with z hzout hzs
    by_cases hzball : z ∈ Metric.ball c r
    · simp only [indicator_of_mem hzball, smul_eq_mul]
      rw [planarRadialBump_eq_one_of_mem_ball c hr hzball, one_mul]
    · simp only [indicator_of_notMem hzball, smul_eq_mul]
      have hzout' : z ∈ (Metric.closedBall c r)ᶜ := by
        rw [mem_compl_iff, Metric.mem_closedBall, not_le]
        exact lt_of_le_of_ne (not_lt.1 hzball) (Ne.symm (mt Metric.mem_sphere.2 hzs))
      rw [hzout hzout', mul_zero]
  have hint_Dφ0 : ∫ z in Metric.ball c r, Dφ z a ∂volume = 0 := by
    rw [← integral_indicator measurableSet_ball, ← integral_congr_ae hχ_ind, hright0]
  have hDv_memLp : MemLp Dv 2 (volume.restrict (Metric.ball c r)) :=
    (TauCeti.memWkpLoc_zero_iff.1 hDvLp).memLp_restrict_of_isCompact_closure
      ((isCompact_closedBall c r).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall)
      (subset_univ _)
  have hint_Dv2 : IntegrableOn (fun z ↦ ‖Dv z‖ ^ 2) (Metric.ball c r) volume :=
    (memLp_two_iff_integrable_sq_norm hDv_memLp.aestronglyMeasurable).1 hDv_memLp
  have hint_Dφ_int : IntegrableOn (fun z ↦ Dφ z a) (Metric.ball c r) volume :=
    (((hDφ.hasWeakLineDerivOn a).locallyIntegrableOn_deriv.mono_set
      (subset_univ _)).integrableOn_isCompact (isCompact_closedBall c r)).mono_set
      Metric.ball_subset_closedBall
  have hpt : ∀ z, ‖a‖ ^ 2 + 2 * Dφ z a ≤ ‖Dv z‖ ^ 2 := fun z ↦ by
    let w : ℂ := (InnerProductSpace.toDual ℝ ℂ).symm (Dφ z)
    have hw : Dφ z = innerSL ℝ w := by
      ext y; simp [w, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
    have hDv_eq : Dv z = innerSL ℝ (a + w) := by
      rw [show Dv z = innerSL ℝ a + Dφ z by simp [Dφ], hw, map_add]
    have hDa : Dφ z a = ⟪a, w⟫_ℝ := by rw [hw, innerSL_apply_apply, real_inner_comm]
    rw [hDv_eq, innerSL_apply_norm, norm_add_sq_real, hDa]
    linarith [sq_nonneg ‖w‖]
  have hint_lhs : IntegrableOn (fun z ↦ ‖a‖ ^ 2 + 2 * Dφ z a) (Metric.ball c r) volume :=
    (integrableOn_const (hs := Complex.volume_ball c r ▸ ENNReal.coe_ne_top)).add
      (hint_Dφ_int.const_mul 2)
  have hmono_int :
      ∫ z in Metric.ball c r, (‖a‖ ^ 2 + 2 * Dφ z a) ∂volume ≤
        ∫ z in Metric.ball c r, ‖Dv z‖ ^ 2 ∂volume :=
    setIntegral_mono_on hint_lhs hint_Dv2 measurableSet_ball fun z _ ↦ hpt z
  have hcalc : ∫ z in Metric.ball c r, (‖a‖ ^ 2 + 2 * Dφ z a) ∂volume =
      ‖a‖ ^ 2 * Real.pi * r ^ 2 := by
    rw [integral_add (integrableOn_const (hs := Complex.volume_ball c r ▸ ENNReal.coe_ne_top))
        (hint_Dφ_int.const_mul 2),
      integral_const_mul, hint_Dφ0, mul_zero, add_zero, setIntegral_const, smul_eq_mul,
      Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    ring
  rw [hcalc] at hmono_int
  have hs : Metric.ball c r \ ∅ ⊆ ((Opens.interior (∅ : Set ℂ)ᶜ) : Set ℂ) := by simp
  have henergy : msDirichletEnergy (Metric.ball c r) g u ∅ =
      ENNReal.ofReal (∫ z in Metric.ball c r, ‖Dv z‖ ^ 2 ∂volume) := by
    rw [msDirichletEnergy_def, measure_empty, add_zero]
    have htop : Opens.interior (∅ : Set ℂ)ᶜ = ⊤ := by ext z; simp
    have hDv' : TauCeti.HasWeakFDerivOn volume (Opens.interior (∅ : Set ℂ)ᶜ) v Dv := by
      rw [htop]; exact hDv
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDv' hs, sdiff_empty]
    exact (ofReal_integral_eq_lintegral_ofReal hint_Dv2
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  rw [henergy]
  exact ENNReal.ofReal_le_ofReal hmono_int

/-- On the unit disk `Metric.ball 0 1` with boundary datum `z ↦ 2 * z.re` and empty crack set,
every admissible competitor has Dirichlet Mumford–Shah energy at least `4 * π`. -/
theorem four_pi_le_msDirichletEnergy_unitBall_two_re {u : ℂ → ℝ}
    (hadm : IsMSDirichletAdmissible (Metric.ball (0 : ℂ) 1) (fun z ↦ 2 * z.re) u ∅) :
    ENNReal.ofReal (4 * Real.pi) ≤
      msDirichletEnergy (Metric.ball (0 : ℂ) 1) (fun z ↦ 2 * z.re) u ∅ := by
  have hg : (fun z : ℂ ↦ ⟪(2 : ℂ), z⟫_ℝ + 0) = fun z : ℂ ↦ 2 * z.re := by
    ext z; simp [Complex.inner, mul_comm]
  have h := msDirichletEnergy_ball_affine_ge zero_lt_one (2 : ℂ) 0 (hg.symm ▸ hadm)
  rw [hg] at h
  norm_num at h
  rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-! ### Shared gap-opening helpers and `[B24, Proposition A.2]` -/

private theorem gapCutoff_delta_props {C b : ℝ} (hC0 : 0 ≤ C) (hb : 0 < b) :
    let δ := min b (1 / (2 * C + 1))
    0 < δ ∧ δ ≤ b ∧ ENNReal.ofReal (C * δ ^ 2) < ENNReal.ofReal δ := by
  intro δ
  have hδ : 0 < δ := lt_min hb (by positivity)
  have hCδ : C * δ < 1 := by
    have h1 : C * δ ≤ C * (1 / (2 * C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC0
    have h2 : C * (1 / (2 * C + 1)) < 1 := by rw [mul_one_div, div_lt_one (by linarith)]; linarith
    exact h1.trans_lt h2
  refine ⟨hδ, min_le_left _ _, (ENNReal.ofReal_lt_ofReal_iff hδ).2 ?_⟩
  rw [show C * δ ^ 2 = (C * δ) * δ by ring]
  exact mul_lt_of_lt_one_left hδ hCδ

private theorem hausdorffMeasure_one_sdiff_ball_add_le {K S : Set ℂ} {x : ℂ} {δ : ℝ}
    (hK : IsClosed K) (hSK : S ⊆ K) (hSc : IsConnected S) (hxS : x ∈ S)
    (hy : ∃ y ∈ S, δ ≤ ‖y - x‖) :
    μH[1] (K \ Metric.ball x δ) + ENNReal.ofReal δ ≤ μH[1] K := by
  have hdisj : Disjoint (K \ Metric.ball x δ) (K ∩ Metric.ball x δ) :=
    disjoint_sdiff_self_left.mono_right inter_subset_right
  have hsplit : μH[1] (K \ Metric.ball x δ) + μH[1] (K ∩ Metric.ball x δ) = μH[1] K := by
    rw [← measure_union hdisj (hK.measurableSet.inter measurableSet_ball), sdiff_union_inter]
  have hlow : ENNReal.ofReal δ ≤ μH[1] (K ∩ Metric.ball x δ) :=
    (hausdorffMeasure_one_inter_ball_ge_of_isConnected hSc hxS hy).trans
      (measure_mono (inter_subset_inter_left (Metric.ball x δ) hSK))
  rw [← hsplit]
  exact add_le_add_right hlow _

private theorem contDiff_of_contDiffOn_ball_eq_const_compl {w : ℂ → ℝ} {x : ℂ} {R δ c : ℝ}
    (hδR : 2 * δ < R) (hw : ContDiffOn ℝ 1 w (Metric.ball x R))
    (hout : EqOn w (fun _ ↦ c) (Metric.ball x (2 * δ))ᶜ) :
    ContDiff ℝ 1 w := by
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hz : z ∈ Metric.ball x R
  · exact hw.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  · have hzc : z ∈ (Metric.closedBall x (2 * δ))ᶜ := fun h ↦
      hz (Metric.closedBall_subset_ball hδR h)
    refine (contDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hzc] with y hy
    exact hout (fun hb ↦ hy (Metric.ball_subset_closedBall hb))

private theorem lintegral_fderiv_cutoff_le {w : ℂ → ℝ} {x : ℂ} {δ c M : ℝ}
    (hout : EqOn w (fun _ ↦ c) (Metric.ball x (2 * δ))ᶜ)
    (hbound : ∫⁻ z in Metric.ball x (2 * δ), ENNReal.ofReal (‖fderiv ℝ w z‖ ^ 2) ∂volume ≤
      ENNReal.ofReal M) (s : Set ℂ) :
    ∫⁻ z in s, ENNReal.ofReal (‖fderiv ℝ w z‖ ^ 2) ∂volume ≤ ENNReal.ofReal M := by
  have hzero : ∀ᵐ z ∂volume, z ∉ Metric.ball x (2 * δ) →
      ENNReal.ofReal (‖fderiv ℝ w z‖ ^ 2) = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_sphere_eq_zero x (2 * δ))]
      with z hzs hnb
    have hzc : z ∈ (Metric.closedBall x (2 * δ))ᶜ := by
      rw [mem_compl_iff, Metric.mem_closedBall, not_le]
      exact lt_of_le_of_ne (not_lt.1 hnb) (Ne.symm (mt Metric.mem_sphere.2 hzs))
    have heq : w =ᶠ[𝓝 z] fun _ ↦ c := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hzc] with y hy
      exact hout (fun hb ↦ hy (Metric.ball_subset_closedBall hb))
    rw [heq.fderiv_eq, fderiv_const_apply c, norm_zero, sq, mul_zero, ENNReal.ofReal_zero]
  rw [← lintegral_indicator measurableSet_ball] at hbound
  refine (lintegral_mono_set (subset_univ s)).trans ?_
  rw [Measure.restrict_univ]
  refine (lintegral_mono_ae ?_).trans hbound
  filter_upwards [hzero] with z hz
  by_cases hzb : z ∈ Metric.ball x (2 * δ)
  · rw [indicator_of_mem hzb]
  · rw [indicator_of_notMem hzb, hz hzb]

/-- **Non-minimality of the boundary circle.** For any `0 < r` and any `C¹` boundary datum
`g : ℂ → ℝ`, no function `u` paired with `K = Metric.sphere c r` is a Dirichlet Mumford–Shah
minimizer on `Metric.ball c r`. -/
theorem not_isMSDirichletMinimizer_sphere {c : ℂ} {r : ℝ} (hr : 0 < r) {g u : ℂ → ℝ}
    (hg : ContDiff ℝ 1 g) :
    ¬ IsMSDirichletMinimizer (Metric.ball c r) g u (Metric.sphere c r) := by
  classical
  intro hmin
  let x₀ : ℂ := c + (r : ℂ)
  have hx₀_mem : x₀ ∈ Metric.sphere c r := by
    rw [Metric.mem_sphere, dist_eq_norm]; simp [x₀, abs_of_pos hr]
  obtain ⟨C, hC0, hC⟩ :=
    exists_contDiffOn_gapCutoff_dirichlet_le hr (hg.contDiffOn (s := Metric.ball x₀ r))
  let δ : ℝ := min (r / 4) (1 / (2 * C + 1))
  obtain ⟨hδ_pos, hδ_le, hCδ2_lt⟩ := gapCutoff_delta_props hC0 (show 0 < r / 4 by linarith)
  have h2δ_lt : 2 * δ < r := by linarith
  obtain ⟨w, hwC1, hwIn, hwOut, hwBound⟩ := hC δ hδ_pos h2δ_lt
  have hw_glob : ContDiff ℝ 1 w := contDiff_of_contDiffOn_ball_eq_const_compl h2δ_lt hwC1 hwOut
  let J : Set ℂ := Metric.sphere c r \ Metric.ball x₀ δ
  have hJ_closed : IsClosed J := isClosed_sphere.sdiff Metric.isOpen_ball
  let O : Fin 3 → Opens ℂ := ![⟨Metric.ball x₀ δ, Metric.isOpen_ball⟩,
    ⟨Metric.ball c r, Metric.isOpen_ball⟩,
    ⟨(Metric.closedBall c r)ᶜ, isClosed_closedBall.isOpen_compl⟩]
  have hcov : Jᶜ ⊆ ⋃ i, (O i : Set ℂ) := fun z hz ↦ by
    by_cases hzb : z ∈ Metric.ball x₀ δ
    · exact mem_iUnion.2 ⟨0, hzb⟩
    · have hns : z ∉ Metric.sphere c r := fun hs ↦ hz ⟨hs, hzb⟩
      rcases lt_or_gt_of_ne (mt Metric.mem_sphere.2 hns) with hlt | hgt
      · exact mem_iUnion.2 ⟨1, hlt⟩
      · exact mem_iUnion.2 ⟨2, by simpa [O, Metric.mem_closedBall] using hgt⟩
  have hwkp : TauCeti.MemWkpLoc 2 Jᶜ 1 (Set.piecewise (Metric.ball c r) w g) := by
    refine (TauCeti.memWkpLoc_iff_forall_inter O hcov).2 fun i ↦ ?_
    fin_cases i
    · have heq : Set.piecewise (Metric.ball c r) w g =ᵐ[volume.restrict (Jᶜ ∩ (O 0 : Set ℂ))]
          g := ae_restrict_of_forall_mem (hJ_closed.isOpen_compl.inter (O 0).isOpen).measurableSet
        fun z hz ↦ by
          by_cases hzb : z ∈ Metric.ball c r
          · rw [Set.piecewise_eq_of_mem _ _ _ hzb]; exact hwIn hz.2
          · rw [Set.piecewise_eq_of_notMem _ _ _ hzb]
      exact ((hg.contDiffOn (s := ((⊤ : Opens ℂ) : Set ℂ))).memWkpLoc (Ω := ⊤)
        (subset_univ _)).congr_ae heq.symm
    · have heq : Set.piecewise (Metric.ball c r) w g =ᵐ[volume.restrict (Jᶜ ∩ (O 1 : Set ℂ))]
          w := ae_restrict_of_forall_mem (hJ_closed.isOpen_compl.inter (O 1).isOpen).measurableSet
        fun z hz ↦ Set.piecewise_eq_of_mem _ _ _ hz.2
      exact ((hw_glob.contDiffOn (s := ((⊤ : Opens ℂ) : Set ℂ))).memWkpLoc (Ω := ⊤)
        (subset_univ _)).congr_ae heq.symm
    · have heq : Set.piecewise (Metric.ball c r) w g =ᵐ[volume.restrict (Jᶜ ∩ (O 2 : Set ℂ))]
          g := ae_restrict_of_forall_mem (hJ_closed.isOpen_compl.inter (O 2).isOpen).measurableSet
        fun z hz ↦ Set.piecewise_eq_of_notMem _ _ _ fun hb ↦ hz.2 (Metric.ball_subset_closedBall hb)
      exact ((hg.contDiffOn (s := ((⊤ : Opens ℂ) : Set ℂ))).memWkpLoc (Ω := ⊤)
        (subset_univ _)).congr_ae heq.symm
  have henergy_dir : dirichletEnergyOn (Opens.interior Jᶜ)
      (Set.piecewise (Metric.ball c r) w g) (Metric.ball c r \ J) ≤
      ENNReal.ofReal (C * δ ^ 2) := by
    let Ω₁ : Opens ℂ := ⟨Metric.ball c r, Metric.isOpen_ball⟩
    have hle : Ω₁ ≤ Opens.interior Jᶜ := fun z hz ↦ by
      change z ∈ interior Jᶜ
      rw [hJ_closed.isOpen_compl.interior_eq]
      exact fun hJ ↦ (Metric.mem_ball.1 hz).ne (Metric.mem_sphere.1 hJ.1)
    have hwkp' : TauCeti.MemWkpLoc 2 (Opens.interior Jᶜ : Set ℂ) 1
        (Set.piecewise (Metric.ball c r) w g) := by
      simpa only [Opens.coe_interior, hJ_closed.isOpen_compl.interior_eq] using hwkp
    obtain ⟨D, hD, -⟩ := hwkp'.exists_weakFDeriv_of_isOpen
    rw [← dirichletEnergyOn_eq_of_le_opens hle ⟨D, hD⟩ (s := Metric.ball c r \ J) sdiff_subset]
    have heq : Set.piecewise (Metric.ball c r) w g =ᵐ[volume.restrict (Ω₁ : Set ℂ)] w :=
      ae_restrict_of_forall_mem Ω₁.isOpen.measurableSet fun z hz ↦ Set.piecewise_eq_of_mem _ _ _ hz
    rw [dirichletEnergyOn_congr_ae heq (s := Metric.ball c r \ J) sdiff_subset,
      dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn (hw_glob.contDiffOn (s := (Ω₁ : Set ℂ)))
        (s := Metric.ball c r \ J) sdiff_subset]
    exact lintegral_fderiv_cutoff_le hwOut hwBound (Metric.ball c r \ J)
  have hH_le : μH[1] J + ENNReal.ofReal δ ≤ ENNReal.ofReal (2 * Real.pi * r) := by
    rw [← hausdorffMeasure_one_sphere c r]
    refine hausdorffMeasure_one_sdiff_ball_add_le isClosed_sphere subset_rfl
      (TauCeti.isJordanCurve_sphere c hr).isConnected hx₀_mem ⟨c - (r : ℂ), ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm]; simp [abs_of_pos hr]
    · have hdist : ‖(c - (r : ℂ)) - x₀‖ = 2 * r := by
        rw [show (c - (r : ℂ)) - x₀ = -((2 * r : ℝ) : ℂ) by simp [x₀]; ring,
          norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
  have hadm_comp : IsMSDirichletAdmissible (Metric.ball c r) g w J := by
    refine isMSDirichletAdmissible_iff.2 ⟨hJ_closed, ?_, hwkp, ?_⟩
    · rw [closure_ball c hr.ne']; exact sdiff_subset.trans Metric.sphere_subset_closedBall
    · rw [msDirichletEnergy_def]
      exact ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt henergy_dir ENNReal.ofReal_lt_top,
        lt_of_le_of_lt (le_self_add.trans hH_le) ENNReal.ofReal_lt_top⟩
  have hcomp_lt : msDirichletEnergy (Metric.ball c r) g w J <
      ENNReal.ofReal (2 * Real.pi * r) := by
    have hJ_fin : μH[1] J ≠ ⊤ := ((le_self_add.trans hH_le).trans_lt ENNReal.ofReal_lt_top).ne
    rw [msDirichletEnergy_def]
    calc dirichletEnergyOn (Opens.interior Jᶜ) (Set.piecewise (Metric.ball c r) w g)
            (Metric.ball c r \ J) + μH[1] J
        ≤ ENNReal.ofReal (C * δ ^ 2) + μH[1] J := add_le_add henergy_dir le_rfl
      _ < ENNReal.ofReal δ + μH[1] J := ENNReal.add_lt_add_right hJ_fin hCδ2_lt
      _ = μH[1] J + ENNReal.ofReal δ := add_comm _ _
      _ ≤ ENNReal.ofReal (2 * Real.pi * r) := hH_le
  have hge_min : ENNReal.ofReal (2 * Real.pi * r) ≤
      msDirichletEnergy (Metric.ball c r) g u (Metric.sphere c r) := by
    rw [msDirichletEnergy_def, ← hausdorffMeasure_one_sphere c r]; exact le_add_self
  exact not_lt_of_ge (hge_min.trans (hmin.energy_le hadm_comp)) hcomp_lt

/-- The crack set of any normalized Dirichlet Mumford–Shah minimizer on `Metric.ball c r`
(`0 < r`) with `C¹` boundary datum `g` cannot equal `Metric.sphere c r`. -/
theorem ne_sphere_of_isNormalizedMSDirichletMinimizer {c : ℂ} {r : ℝ} (hr : 0 < r)
    {g u : ℂ → ℝ} {K : Set ℂ} (hg : ContDiff ℝ 1 g)
    (h : IsNormalizedMSDirichletMinimizer (Metric.ball c r) g u K) :
    K ≠ Metric.sphere c r :=
  fun hK ↦ not_isMSDirichletMinimizer_sphere hr hg (hK ▸ h.isMSDirichletMinimizer)

/-! ### Local gap-opening comparison theorem -/

private theorem memWkpLoc_gapOpening_piecewise
    {B : Set ℂ} {g u w f : ℂ → ℝ} {K D : Set ℂ} {x : ℂ} {R δ : ℝ}
    [DecidablePred (· ∈ B)] [DecidablePred (· ∈ D ∩ Metric.ball x (2 * δ))]
    (hxB : Metric.ball x R ⊆ B) (hDo : IsOpen D) (hK : IsClosed K)
    (hK_vol : volume K = 0) (hfr : frontier D ∩ Metric.ball x R ⊆ K)
    (hδ_pos : 0 < δ) (h2δ_lt : 2 * δ < R)
    (hadm : IsMSDirichletAdmissible B g u K) (hf : ContDiffOn ℝ 1 f (Metric.ball x R))
    (hw_glob : ContDiff ℝ 1 w) (hwIn : EqOn w f (Metric.ball x δ))
    (hwOut : EqOn w (fun _ ↦ f x) (Metric.ball x (2 * δ))ᶜ)
    (hu_ext : u =ᵐ[volume.restrict (Metric.ball x R \ (D ∪ K))] f)
    (hu_int : u =ᵐ[volume.restrict (D ∩ Metric.ball x R)] fun _ ↦ f x) :
    TauCeti.MemWkpLoc 2 (K \ Metric.ball x δ)ᶜ 1
      (Set.piecewise B (fun z ↦ if z ∈ D ∩ Metric.ball x (2 * δ) then w z else u z) g) := by
  let T : Set ℂ := D ∩ Metric.ball x (2 * δ)
  let v : ℂ → ℝ := fun z ↦ if z ∈ T then w z else u z
  let J : Set ℂ := K \ Metric.ball x δ
  let u₀ : ℂ → ℝ := Set.piecewise B u g
  let v₀ : ℂ → ℝ := Set.piecewise B v g
  have hJ_closed : IsClosed J := hK.sdiff Metric.isOpen_ball
  have hv₀_out : ∀ z, z ∉ T → v₀ z = u₀ z := fun z hz ↦ by
    dsimp only [v₀, u₀, v]; by_cases hzB : z ∈ B
    · simp only [Set.piecewise_eq_of_mem _ _ _ hzB, hz, ↓reduceIte]
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hzB]
  let O : Fin 4 → Opens ℂ := ![
    ⟨(Metric.closedBall x (2 * δ))ᶜ, isClosed_closedBall.isOpen_compl⟩,
    ⟨Metric.ball x δ, Metric.isOpen_ball⟩, ⟨D ∩ Metric.ball x R, hDo.inter Metric.isOpen_ball⟩,
    ⟨(closure D)ᶜ ∩ Kᶜ, isClosed_closure.isOpen_compl.inter hK.isOpen_compl⟩]
  have hcov : Jᶜ ⊆ ⋃ i, (O i : Set ℂ) := fun z hz ↦ by
    by_cases hz1 : z ∈ (Metric.closedBall x (2 * δ))ᶜ
    · exact mem_iUnion.2 ⟨0, hz1⟩
    · have hzR : z ∈ Metric.ball x R :=
        Metric.closedBall_subset_ball h2δ_lt (by simpa [O] using hz1)
      by_cases hz2 : z ∈ Metric.ball x δ
      · exact mem_iUnion.2 ⟨1, hz2⟩
      · have hzK : z ∉ K := fun h ↦ hz ⟨h, hz2⟩
        by_cases hzcl : z ∈ closure D
        · refine mem_iUnion.2 ⟨2, ⟨?_, hzR⟩⟩
          by_contra hzD; exact hzK (hfr ⟨⟨hzcl, hDo.interior_eq.symm ▸ hzD⟩, hzR⟩)
        · exact mem_iUnion.2 ⟨3, ⟨hzcl, hzK⟩⟩
  refine (TauCeti.memWkpLoc_iff_forall_inter O hcov).2 fun i ↦ ?_
  fin_cases i
  · have hsub : Jᶜ ∩ (O 0 : Set ℂ) ⊆ Kᶜ := fun z ⟨hzJ, hz0⟩ hzK ↦
      hzJ ⟨hzK, fun hb ↦ hz0 (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hb))⟩
    have heq : v₀ =ᵐ[volume.restrict (Jᶜ ∩ (O 0 : Set ℂ))] u₀ :=
      ae_restrict_of_forall_mem (hJ_closed.isOpen_compl.inter (O 0).isOpen).measurableSet
        fun z hz ↦ hv₀_out z fun hmem ↦ hz.2 (Metric.ball_subset_closedBall hmem.2)
    exact (hadm.memWkpLoc.mono hsub).congr_ae heq.symm
  · have hsub : Jᶜ ∩ (O 1 : Set ℂ) ⊆ Metric.ball x R :=
      inter_subset_right.trans (Metric.ball_subset_ball (by linarith))
    have heq : v₀ =ᵐ[volume.restrict (Jᶜ ∩ (O 1 : Set ℂ))] f := by
      have haeK : ∀ᵐ z ∂volume.restrict (Jᶜ ∩ (O 1 : Set ℂ)), z ∉ K := by
        rw [ae_restrict_iff' (hJ_closed.isOpen_compl.inter (O 1).isOpen).measurableSet]
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hK_vol] with z hz _; exact hz
      have hu_sub : u =ᵐ[volume.restrict ((Jᶜ ∩ (O 1 : Set ℂ)) \ (D ∪ K))] f :=
        ae_mono (Measure.restrict_mono (sdiff_subset_sdiff_left hsub) le_rfl) hu_ext
      have hu_sub' : ∀ᵐ z ∂volume.restrict (Jᶜ ∩ (O 1 : Set ℂ)), z ∉ D ∪ K → u z = f z := by
        change ∀ᵐ z ∂volume.restrict ((Jᶜ ∩ (O 1 : Set ℂ)) \ (D ∪ K)), u z = f z at hu_sub
        rw [ae_restrict_iff' (hJ_closed.isOpen_compl.inter (O 1).isOpen).measurableSet]
        rw [ae_restrict_iff' ((hJ_closed.isOpen_compl.inter (O 1).isOpen).measurableSet.diff
          (hDo.measurableSet.union hK.measurableSet))] at hu_sub
        filter_upwards [hu_sub] with z hz hz1 hz2; exact hz ⟨hz1, hz2⟩
      filter_upwards [ae_restrict_mem (hJ_closed.isOpen_compl.inter (O 1).isOpen).measurableSet,
        haeK, hu_sub'] with z hz hznK hzu
      rw [show v₀ z = v z from Set.piecewise_eq_of_mem _ _ _ (hxB (hsub hz))]
      by_cases hzD : z ∈ D
      · have hzT : z ∈ T := ⟨hzD, Metric.ball_subset_ball (by linarith) hz.2⟩
        dsimp only [v]; simp only [hzT, ↓reduceIte]; exact hwIn hz.2
      · have hzT : z ∉ T := fun h ↦ hzD h.1
        dsimp only [v]; simp only [hzT, ↓reduceIte]; exact hzu (fun h ↦ h.elim hzD hznK)
    exact (hf.memWkpLoc (Ω := ⟨Metric.ball x R, Metric.isOpen_ball⟩) hsub).congr_ae heq.symm
  · have hsub : Jᶜ ∩ (O 2 : Set ℂ) ⊆ D ∩ Metric.ball x R := inter_subset_right
    have heq : v₀ =ᵐ[volume.restrict (Jᶜ ∩ (O 2 : Set ℂ))] w := by
      have hu_sub : u =ᵐ[volume.restrict (Jᶜ ∩ (O 2 : Set ℂ))] fun _ ↦ f x :=
        ae_mono (Measure.restrict_mono hsub le_rfl) hu_int
      filter_upwards [ae_restrict_mem (hJ_closed.isOpen_compl.inter (O 2).isOpen).measurableSet,
        hu_sub] with z hz hzu
      rw [show v₀ z = v z from Set.piecewise_eq_of_mem _ _ _ (hxB hz.2.2)]
      by_cases hz2δ : z ∈ Metric.ball x (2 * δ)
      · dsimp only [v]; simp only [hz.2.1, hz2δ, T, mem_inter_iff, and_self, ↓reduceIte]
      · have hnd : z ∉ T := fun h ↦ hz2δ h.2
        dsimp only [v]; simp only [hnd, ↓reduceIte, hzu, hwOut hz2δ]
    have hw_wkp : TauCeti.MemWkpLoc 2 (Jᶜ ∩ (O 2 : Set ℂ)) 1 w :=
      ((hw_glob.contDiffOn (s := ((⊤ : Opens ℂ) : Set ℂ))).memWkpLoc (Ω := ⊤)
        (subset_univ _)).mono (subset_univ _)
    exact hw_wkp.congr_ae heq.symm
  · have heq : v₀ =ᵐ[volume.restrict (Jᶜ ∩ (O 3 : Set ℂ))] u₀ :=
      ae_restrict_of_forall_mem (hJ_closed.isOpen_compl.inter (O 3).isOpen).measurableSet
        fun z hz ↦ hv₀_out z fun hmem ↦ hz.2.1 (subset_closure hmem.1)
    exact (hadm.memWkpLoc.mono (inter_subset_right.trans inter_subset_right)).congr_ae heq.symm

private theorem dirichletEnergyOn_gapOpening_le
    {B : Set ℂ} {g u w f : ℂ → ℝ} {K D : Set ℂ} {x : ℂ} {R δ C : ℝ}
    [DecidablePred (· ∈ B)] [DecidablePred (· ∈ D ∩ Metric.ball x (2 * δ))]
    (hxB : Metric.ball x R ⊆ B) (hDo : IsOpen D) (hK : IsClosed K)
    (hK_vol : volume K = 0) (hfr : frontier D ∩ Metric.ball x R ⊆ K)
    (h2δ_lt : 2 * δ < R) (hadm : IsMSDirichletAdmissible B g u K)
    (hw_glob : ContDiff ℝ 1 w) (hwOut : EqOn w (fun _ ↦ f x) (Metric.ball x (2 * δ))ᶜ)
    (hwBound : ∫⁻ z in Metric.ball x (2 * δ), ENNReal.ofReal (‖fderiv ℝ w z‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (C * δ ^ 2))
    (hwkp_v₀ : TauCeti.MemWkpLoc 2 (K \ Metric.ball x δ)ᶜ 1
      (Set.piecewise B (fun z ↦ if z ∈ D ∩ Metric.ball x (2 * δ) then w z else u z) g)) :
    dirichletEnergyOn (Opens.interior (K \ Metric.ball x δ)ᶜ)
        (Set.piecewise B (fun z ↦ if z ∈ D ∩ Metric.ball x (2 * δ) then w z else u z) g)
        (B \ (K \ Metric.ball x δ)) ≤
      dirichletEnergyOn (Opens.interior Kᶜ) (Set.piecewise B u g) (B \ K) +
        ENNReal.ofReal (C * δ ^ 2) := by
  let T : Set ℂ := D ∩ Metric.ball x (2 * δ)
  let v : ℂ → ℝ := fun z ↦ if z ∈ T then w z else u z
  let J : Set ℂ := K \ Metric.ball x δ
  let u₀ : ℂ → ℝ := Set.piecewise B u g
  let v₀ : ℂ → ℝ := Set.piecewise B v g
  let Ω₁ : Opens ℂ := Opens.interior Jᶜ
  let Ω₀ : Opens ℂ := Opens.interior Kᶜ
  have hJ_closed : IsClosed J := hK.sdiff Metric.isOpen_ball
  have hT_open : IsOpen T := hDo.inter Metric.isOpen_ball
  have hball_sub_B : Metric.ball x (2 * δ) ⊆ B := (Metric.ball_subset_ball h2δ_lt.le).trans hxB
  have hv₀_out : ∀ z, z ∉ T → v₀ z = u₀ z := fun z hz ↦ by
    dsimp only [v₀, u₀, v]; by_cases hzB : z ∈ B
    · simp only [Set.piecewise_eq_of_mem _ _ _ hzB, hz, ↓reduceIte]
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hzB]
  have hv₀_in : ∀ z ∈ T, v₀ z = w z := fun z hz ↦ by
    dsimp only [v₀, v]; simp only [Set.piecewise_eq_of_mem _ _ _ (hball_sub_B hz.2), hz, ↓reduceIte]
  have hwkp_v₀' : TauCeti.MemWkpLoc 2 (Ω₁ : Set ℂ) 1 v₀ := by
    simpa only [Ω₁, Opens.coe_interior, hJ_closed.isOpen_compl.interior_eq] using hwkp_v₀
  have hwkp_u₀' : TauCeti.MemWkpLoc 2 (Ω₀ : Set ℂ) 1 u₀ := by
    simpa only [Ω₀, Opens.coe_interior, hK.isOpen_compl.interior_eq] using hadm.memWkpLoc
  obtain ⟨Dv₀, hDv₀, -⟩ := hwkp_v₀'.exists_weakFDeriv_of_isOpen
  obtain ⟨Du₀, hDu₀, -⟩ := hwkp_u₀'.exists_weakFDeriv_of_isOpen
  have hsJ : B \ J ⊆ (Ω₁ : Set ℂ) := by
    change B \ J ⊆ interior Jᶜ
    rw [hJ_closed.isOpen_compl.interior_eq]; exact sdiff_subset_compl B J
  have hsK : B \ K ⊆ (Ω₀ : Set ℂ) := by
    change B \ K ⊆ interior Kᶜ; rw [hK.isOpen_compl.interior_eq]; exact sdiff_subset_compl B K
  let E₁ : Set ℂ := (B \ J) ∩ T
  let E₂ : Set ℂ := (B \ J) \ T
  have hE₁_le : dirichletEnergyOn Ω₁ v₀ E₁ ≤ ENNReal.ofReal (C * δ ^ 2) := by
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDv₀ (inter_subset_left.trans hsJ)]
    let U₁ : Opens ℂ := ⟨T ∩ Jᶜ, hT_open.inter hJ_closed.isOpen_compl⟩
    have hU₁_le : U₁ ≤ Ω₁ := fun z hz ↦ by
      change z ∈ interior Jᶜ; rw [hJ_closed.isOpen_compl.interior_eq]; exact hz.2
    have hw_U₁ : TauCeti.HasWeakFDerivOn volume U₁ w (fderiv ℝ w) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        ((hw_glob.contDiffOn.continuousOn_fderiv_of_isOpen U₁.isOpen le_rfl).locallyIntegrableOn
          U₁.isOpen.measurableSet) fun z _ ↦ hw_glob.differentiable one_ne_zero z
    have hE₁_U₁ : E₁ ⊆ (U₁ : Set ℂ) := fun z ⟨hzBJ, hzT⟩ ↦ ⟨hzT, hzBJ.2⟩
    have hD_E₁ : Dv₀ =ᵐ[volume.restrict E₁] fderiv ℝ w :=
      ae_mono (Measure.restrict_mono hE₁_U₁ le_rfl) (((hDv₀.mono hU₁_le).congr_ae
        (ae_restrict_of_forall_mem U₁.isOpen.measurableSet fun z hz ↦ hv₀_in z hz.1)).ae_eq hw_U₁)
    calc ∫⁻ z in E₁, ENNReal.ofReal (‖Dv₀ z‖ ^ 2) ∂volume
        = ∫⁻ z in E₁, ENNReal.ofReal (‖fderiv ℝ w z‖ ^ 2) ∂volume :=
          lintegral_congr_ae (hD_E₁.mono fun z hz ↦ by dsimp only; rw [hz])
      _ ≤ ENNReal.ofReal (C * δ ^ 2) := lintegral_fderiv_cutoff_le hwOut hwBound E₁
  have hE₂_le : dirichletEnergyOn Ω₁ v₀ E₂ ≤ dirichletEnergyOn Ω₀ u₀ (B \ K) := by
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDv₀ (sdiff_subset.trans hsJ),
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDu₀ hsK]
    let U₀ : Opens ℂ := ⟨(Metric.closedBall x (2 * δ))ᶜ ∩ Kᶜ,
      isClosed_closedBall.isOpen_compl.inter hK.isOpen_compl⟩
    let U₃ : Opens ℂ := ⟨(closure D)ᶜ ∩ Kᶜ, isClosed_closure.isOpen_compl.inter hK.isOpen_compl⟩
    have hD_sub : ∀ (U : Opens ℂ), (U : Set ℂ) ⊆ Kᶜ → (∀ z ∈ (U : Set ℂ), z ∉ T) →
        Dv₀ =ᵐ[volume.restrict (U : Set ℂ)] Du₀ := fun U hUK hUT ↦
      ((hDv₀.mono fun z hz ↦ by
        change z ∈ interior Jᶜ
        rw [hJ_closed.isOpen_compl.interior_eq]; exact fun hJ ↦ hUK hz hJ.1).congr_ae
          (ae_restrict_of_forall_mem U.isOpen.measurableSet fun z hz ↦
            hv₀_out z (hUT z hz))).ae_eq
        (hDu₀.mono fun z hz ↦ by
          change z ∈ interior Kᶜ; rw [hK.isOpen_compl.interior_eq]; exact hUK hz)
    have hD_U₀ := hD_sub U₀ inter_subset_right
      fun z hz hm ↦ hz.1 (Metric.ball_subset_closedBall hm.2)
    have hD_U₃ := hD_sub U₃ inter_subset_right fun z hz hm ↦ hz.1 (subset_closure hm.1)
    let K' : Set ℂ := K ∪ Metric.sphere x (2 * δ)
    have hE₂_ae : E₂ =ᵐ[volume] E₂ \ K' :=
      (sdiff_null_ae_eq_self
        (measure_union_null hK_vol (volume_sphere_eq_zero x (2 * δ)))).symm
    have hE₂_sub_U : E₂ \ K' ⊆ (U₀ : Set ℂ) ∪ (U₃ : Set ℂ) := fun z ⟨hzE₂, hznK'⟩ ↦ by
      have hznK : z ∉ K := fun hzK ↦ hznK' (Or.inl hzK)
      by_cases hz0 : z ∈ (Metric.closedBall x (2 * δ))ᶜ
      · exact Or.inl ⟨hz0, hznK⟩
      · right
        rw [mem_compl_iff, not_not] at hz0
        have hz2δ : z ∈ Metric.ball x (2 * δ) :=
          lt_of_le_of_ne (Metric.mem_closedBall.1 hz0)
            (fun hs ↦ hznK' (Or.inr (Metric.mem_sphere.2 hs)))
        have hzncl : z ∉ closure D := fun hzcl ↦ hznK (hfr
          ⟨⟨hzcl, hDo.interior_eq.symm ▸ fun hzD ↦ hzE₂.2 ⟨hzD, hz2δ⟩⟩,
            Metric.ball_subset_ball h2δ_lt.le hz2δ⟩)
        exact ⟨hzncl, hznK⟩
    have hD_U : Dv₀ =ᵐ[volume.restrict ((U₀ : Set ℂ) ∪ (U₃ : Set ℂ))] Du₀ :=
      (ae_restrict_union_iff _ _ _).2 ⟨hD_U₀, hD_U₃⟩
    have hD_E₂ : Dv₀ =ᵐ[volume.restrict (E₂ \ K')] Du₀ :=
      ae_mono (Measure.restrict_mono hE₂_sub_U le_rfl) hD_U
    calc ∫⁻ z in E₂, ENNReal.ofReal (‖Dv₀ z‖ ^ 2) ∂volume
        = ∫⁻ z in E₂ \ K', ENNReal.ofReal (‖Dv₀ z‖ ^ 2) ∂volume := setLIntegral_congr hE₂_ae
      _ = ∫⁻ z in E₂ \ K', ENNReal.ofReal (‖Du₀ z‖ ^ 2) ∂volume :=
          lintegral_congr_ae (hD_E₂.mono fun z hz ↦ by dsimp only; rw [hz])
      _ ≤ ∫⁻ z in B \ K, ENNReal.ofReal (‖Du₀ z‖ ^ 2) ∂volume :=
          lintegral_mono_set fun z ⟨hzE₂, hznK'⟩ ↦ ⟨hzE₂.1.1, fun hzK ↦ hznK' (Or.inl hzK)⟩
  have henergy_split : dirichletEnergyOn Ω₁ v₀ (B \ J) =
      dirichletEnergyOn Ω₁ v₀ E₁ + dirichletEnergyOn Ω₁ v₀ E₂ := by
    rw [dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDv₀ hsJ,
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDv₀ (inter_subset_left.trans hsJ),
      dirichletEnergyOn_eq_lintegral_of_hasWeakFDerivOn hDv₀ (sdiff_subset.trans hsJ)]
    have hsplit := lintegral_add_compl (fun z ↦ ENNReal.ofReal (‖Dv₀ z‖ ^ 2)) hT_open.measurableSet
      (μ := volume.restrict (B \ J))
    rw [Measure.restrict_restrict hT_open.measurableSet,
      Measure.restrict_restrict hT_open.isClosed_compl.measurableSet,
      inter_comm T (B \ J), inter_comm Tᶜ (B \ J)] at hsplit
    exact hsplit.symm
  rw [henergy_split, add_comm]
  exact add_le_add hE₂_le hE₁_le

/-- **Local gap-opening comparison theorem.** Let `(u, K)` be a pair on `B ⊆ ℂ` with boundary
datum `g`, and suppose `x ∈ B` (`Metric.ball x R ⊆ B`, `0 < R`) lies on a nontrivial connected
subset `S ⊆ K`. Suppose `D` is an open set with `frontier D ∩ ball x R ⊆ K`, `f` is `C¹` on
`ball x R`, `u =ᵐ f` on `ball x R \ (D ∪ K)`, and `u =ᵐ f x` on `D ∩ ball x R`. Then `(u, K)` is
not a Dirichlet Mumford–Shah minimizer on `B`. -/
theorem not_isMSDirichletMinimizer_of_gapOpening
    {B : Set ℂ} {g u : ℂ → ℝ} {K D S : Set ℂ} {x : ℂ} {R : ℝ} {f : ℂ → ℝ}
    (hR : 0 < R) (hxB : Metric.ball x R ⊆ B)
    (hDo : IsOpen D) (hfr : frontier D ∩ Metric.ball x R ⊆ K)
    (hSK : S ⊆ K) (hSc : IsConnected S) (hxS : x ∈ S) (hyS : ∃ y ∈ S, y ≠ x)
    (hf : ContDiffOn ℝ 1 f (Metric.ball x R))
    (hu_ext : u =ᵐ[volume.restrict (Metric.ball x R \ (D ∪ K))] f)
    (hu_int : u =ᵐ[volume.restrict (D ∩ Metric.ball x R)] fun _ ↦ f x) :
    ¬ IsMSDirichletMinimizer B g u K := by
  classical
  intro hmin
  have hadm := hmin.isMSDirichletAdmissible
  have hK : IsClosed K := hadm.isClosed
  have hK_vol : volume K = 0 :=
    volume_eq_zero_of_hausdorffMeasure_one_ne_top hadm.hausdorffMeasure_lt_top.ne
  obtain ⟨y, hyS_mem, hyx⟩ := hyS
  obtain ⟨C, hC0, hC⟩ := exists_contDiffOn_gapCutoff_dirichlet_le hR hf
  let b : ℝ := min (R / 4) ‖y - x‖
  have hb : 0 < b := lt_min (by linarith) (norm_pos_iff.2 (sub_ne_zero.2 hyx))
  let δ : ℝ := min b (1 / (2 * C + 1))
  obtain ⟨hδ_pos, hδ_le, hCδ2_lt⟩ := gapCutoff_delta_props hC0 hb
  have h2δ_lt : 2 * δ < R := by have := hδ_le.trans (min_le_left _ _); linarith
  have hδ_le_y : δ ≤ ‖y - x‖ := hδ_le.trans (min_le_right _ _)
  obtain ⟨w, hwC1, hwIn, hwOut, hwBound⟩ := hC δ hδ_pos h2δ_lt
  have hw_glob : ContDiff ℝ 1 w := contDiff_of_contDiffOn_ball_eq_const_compl h2δ_lt hwC1 hwOut
  let T : Set ℂ := D ∩ Metric.ball x (2 * δ)
  let v : ℂ → ℝ := fun z ↦ if z ∈ T then w z else u z
  let J : Set ℂ := K \ Metric.ball x δ
  have hJ_closed : IsClosed J := hK.sdiff Metric.isOpen_ball
  let Ω₁ : Opens ℂ := Opens.interior Jᶜ
  let Ω₀ : Opens ℂ := Opens.interior Kᶜ
  have hwkp_v₀ : TauCeti.MemWkpLoc 2 Jᶜ 1 (Set.piecewise B v g) :=
    memWkpLoc_gapOpening_piecewise hxB hDo hK hK_vol hfr hδ_pos h2δ_lt hadm hf hw_glob hwIn hwOut
      hu_ext hu_int
  have hdir_le : dirichletEnergyOn Ω₁ (Set.piecewise B v g) (B \ J) ≤
      dirichletEnergyOn Ω₀ (Set.piecewise B u g) (B \ K) + ENNReal.ofReal (C * δ ^ 2) :=
    dirichletEnergyOn_gapOpening_le hxB hDo hK hK_vol hfr h2δ_lt hadm hw_glob hwOut hwBound hwkp_v₀
  have hH_le : μH[1] J + ENNReal.ofReal δ ≤ μH[1] K :=
    hausdorffMeasure_one_sdiff_ball_add_le hK hSK hSc hxS ⟨y, hyS_mem, hδ_le_y⟩
  have hlt_dir : dirichletEnergyOn Ω₀ (Set.piecewise B u g) (B \ K) < ⊤ :=
    lt_of_le_of_lt le_self_add
      (by rw [← msDirichletEnergy_def]; exact hadm.msDirichletEnergy_lt_top)
  have hlt_H : μH[1] J < ⊤ :=
    lt_of_le_of_lt le_self_add (hH_le.trans_lt hadm.hausdorffMeasure_lt_top)
  have hadm_comp : IsMSDirichletAdmissible B g v J := by
    refine isMSDirichletAdmissible_iff.2 ⟨hJ_closed, sdiff_subset.trans hadm.subset_closure,
      hwkp_v₀, ?_⟩
    rw [msDirichletEnergy_def]
    exact ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt hdir_le
      (ENNReal.add_lt_top.2 ⟨hlt_dir, ENNReal.ofReal_lt_top⟩), hlt_H⟩
  have hcomp_lt : msDirichletEnergy B g v J < msDirichletEnergy B g u K := by
    rw [msDirichletEnergy_def, msDirichletEnergy_def]
    calc dirichletEnergyOn Ω₁ (Set.piecewise B v g) (B \ J) + μH[1] J
        ≤ (dirichletEnergyOn Ω₀ (Set.piecewise B u g) (B \ K) + ENNReal.ofReal (C * δ ^ 2)) +
            μH[1] J := add_le_add hdir_le le_rfl
      _ = (dirichletEnergyOn Ω₀ (Set.piecewise B u g) (B \ K) + μH[1] J) +
            ENNReal.ofReal (C * δ ^ 2) := by ring
      _ < (dirichletEnergyOn Ω₀ (Set.piecewise B u g) (B \ K) + μH[1] J) + ENNReal.ofReal δ :=
          ENNReal.add_lt_add_left (ENNReal.add_lt_top.2 ⟨hlt_dir, hlt_H⟩).ne hCδ2_lt
      _ = dirichletEnergyOn Ω₀ (Set.piecewise B u g) (B \ K) + (μH[1] J + ENNReal.ofReal δ) := by
          ring
      _ ≤ dirichletEnergyOn Ω₀ (Set.piecewise B u g) (B \ K) + μH[1] K := add_le_add le_rfl hH_le
  exact not_lt_of_ge (hmin.energy_le hadm_comp) hcomp_lt

/-! ### Non-vacuity and negative witnesses -/

/-- Positive witness: truncating `fun _ ↦ 2` at level `1` is admissible on the unit disk with
zero boundary datum and crack `Metric.sphere 0 1`, and does not increase the energy. -/
theorem msDirichletEnergy_msTruncate_unitBall_witness :
    IsMSDirichletAdmissible (Metric.ball (0 : ℂ) 1) (fun _ ↦ 0)
        (msTruncate 1 fun _ ↦ 2) (Metric.sphere (0 : ℂ) 1) ∧
      msDirichletEnergy (Metric.ball (0 : ℂ) 1) (fun _ ↦ 0)
          (msTruncate 1 fun _ ↦ 2) (Metric.sphere (0 : ℂ) 1) ≤
        msDirichletEnergy (Metric.ball (0 : ℂ) 1) (fun _ ↦ 0)
          (fun _ ↦ 2) (Metric.sphere (0 : ℂ) 1) := by
  have hadm := isMSDirichletAdmissible_const_sphere (c := (0 : ℂ)) (r := 1) zero_lt_one
    (g := fun _ ↦ 0) (TauCeti.memWkpLoc_const 0) 2
  exact ⟨isMSDirichletAdmissible_msTruncate zero_le_one hadm (fun _ _ ↦ by simp),
    msDirichletEnergy_msTruncate_le zero_le_one hadm (fun _ _ ↦ by simp)⟩

/-- Active witness for `MeasureTheory.four_pi_le_msDirichletEnergy_unitBall_two_re`: the harmonic
linear datum `z ↦ 2 * z.re` itself is admissible on `Metric.ball 0 1` with empty crack set and
has energy at least `4 * π`. -/
theorem four_pi_le_msDirichletEnergy_unitBall_two_re_witness :
    IsMSDirichletAdmissible (Metric.ball (0 : ℂ) 1) (fun z ↦ 2 * z.re) (fun z ↦ 2 * z.re) ∅ ∧
      ENNReal.ofReal (4 * Real.pi) ≤
        msDirichletEnergy (Metric.ball (0 : ℂ) 1) (fun z ↦ 2 * z.re) (fun z ↦ 2 * z.re) ∅ := by
  classical
  have hg_c1 : ContDiff ℝ 1 (fun z : ℂ ↦ 2 * z.re) := contDiff_const.mul Complex.reCLM.contDiff
  have hpiece : Set.piecewise (Metric.ball (0 : ℂ) 1)
      (fun z ↦ 2 * z.re) (fun z ↦ 2 * z.re) = fun z ↦ 2 * z.re := by
    ext z; by_cases hz : z ∈ Metric.ball (0 : ℂ) 1 <;> simp [hz]
  have hadm : IsMSDirichletAdmissible (Metric.ball (0 : ℂ) 1)
      (fun z ↦ 2 * z.re) (fun z ↦ 2 * z.re) ∅ := by
    refine isMSDirichletAdmissible_iff.2 ⟨isClosed_empty, empty_subset _, ?_, ?_⟩
    · rw [hpiece]
      exact (hg_c1.contDiffOn (s := ((⊤ : Opens ℂ) : Set ℂ))).memWkpLoc (Ω := ⊤) (subset_univ _)
    · rw [msDirichletEnergy_def, hpiece, measure_empty, add_zero]
      have htop : Opens.interior (∅ : Set ℂ)ᶜ = ⊤ := by ext z; simp
      rw [htop, dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn
          (hg_c1.contDiffOn (s := ((⊤ : Opens ℂ) : Set ℂ))) (s := Metric.ball (0 : ℂ) 1 \ ∅)
          (subset_univ _), sdiff_empty]
      have hderiv : ∀ z : ℂ, ‖fderiv ℝ (fun w : ℂ ↦ 2 * w.re) z‖ ^ 2 = 4 := fun z ↦ by
        have hf : HasFDerivAt (fun w : ℂ ↦ 2 * w.re) (innerSL ℝ (2 : ℂ)) z := by
          convert (innerSL ℝ (2 : ℂ)).hasFDerivAt using 1; ext w; simp [Complex.inner, mul_comm]
        rw [hf.fderiv, innerSL_apply_norm]; norm_num
      simp_rw [hderiv]; rw [setLIntegral_const, Complex.volume_ball]
      exact ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top ENNReal.coe_lt_top (by norm_num))
  exact ⟨hadm, four_pi_le_msDirichletEnergy_unitBall_two_re hadm⟩

/-- Positive witness: `fun _ ↦ 1` paired with `Metric.sphere 0 1` is admissible on `Metric.ball 0 1`
with zero boundary datum and has energy `2 * π`. -/
theorem msDirichletEnergy_const_sphere_unitBall_witness :
    IsMSDirichletAdmissible (Metric.ball (0 : ℂ) 1) (fun _ ↦ 0) (fun _ ↦ 1)
        (Metric.sphere (0 : ℂ) 1) ∧
      msDirichletEnergy (Metric.ball (0 : ℂ) 1) (fun _ ↦ 0) (fun _ ↦ 1)
          (Metric.sphere (0 : ℂ) 1) = ENNReal.ofReal (2 * Real.pi) := by
  have hg : TauCeti.MemWkpLoc 2 (Metric.closedBall (0 : ℂ) 1)ᶜ 1 (fun _ ↦ (0 : ℝ)) :=
    TauCeti.memWkpLoc_const 0
  refine ⟨isMSDirichletAdmissible_const_sphere zero_lt_one hg 1, ?_⟩
  simpa using msDirichletEnergy_const_sphere hg 1

/-- Negative witness for non-minimality of the boundary circle: `(fun _ ↦ 0, Metric.sphere 0 1)` is
not a Dirichlet Mumford–Shah minimizer on `Metric.ball 0 1` for `g z = 2 * z.re`. -/
theorem not_isMSDirichletMinimizer_unitSphere_witness :
    ¬ IsMSDirichletMinimizer (Metric.ball (0 : ℂ) 1) (fun z ↦ 2 * z.re)
      (fun _ ↦ 0) (Metric.sphere (0 : ℂ) 1) :=
  not_isMSDirichletMinimizer_sphere zero_lt_one (contDiff_const.mul Complex.reCLM.contDiff)

/-- Active witness for `MeasureTheory.not_isMSDirichletMinimizer_of_gapOpening`: the constant
extension `1` inside `Metric.ball 0 1` glued to `z ↦ z.re` outside is not a Dirichlet minimizer
on `Metric.ball 0 2` with crack `Metric.sphere 0 1`. -/
theorem not_isMSDirichletMinimizer_gapOpening_witness :
    ¬ IsMSDirichletMinimizer (Metric.ball (0 : ℂ) 2) (fun _ ↦ 0)
      (fun z ↦ (Metric.ball (0 : ℂ) 1).indicator (fun _ ↦ 1) z +
        (Metric.ball (0 : ℂ) 1)ᶜ.indicator (fun w ↦ w.re) z)
      (Metric.sphere (0 : ℂ) 1) := by
  refine not_isMSDirichletMinimizer_of_gapOpening
    (x := (1 : ℂ)) (R := 1 / 2) (D := Metric.ball (0 : ℂ) 1) (S := Metric.sphere (0 : ℂ) 1)
    (f := fun z ↦ z.re) (by norm_num) ?_ Metric.isOpen_ball ?_ subset_rfl
    (TauCeti.isJordanCurve_sphere 0 zero_lt_one).isConnected ?_ ⟨-1, ?_, by norm_num⟩
    Complex.reCLM.contDiff.contDiffOn ?_ ?_
  · intro z hz; rw [Metric.mem_ball] at hz ⊢
    calc dist z 0 ≤ dist z 1 + dist (1 : ℂ) 0 := dist_triangle z 1 0
      _ < 1 / 2 + 1 := by simpa using add_lt_add_right hz 1
      _ < 2 := by norm_num
  · intro z ⟨hzfr, _⟩; rwa [frontier_ball (0 : ℂ) one_ne_zero] at hzfr
  · simp
  · simp
  · refine ae_restrict_of_forall_mem (Metric.isOpen_ball.measurableSet.diff
        (Metric.isOpen_ball.measurableSet.union isClosed_sphere.measurableSet))
      fun z ⟨_, hzn⟩ ↦ ?_
    have hnb : z ∉ Metric.ball (0 : ℂ) 1 := fun h ↦ hzn (Or.inl h)
    dsimp only; rw [Set.indicator_of_notMem hnb, Set.indicator_of_mem (mem_compl hnb), zero_add]
  · refine ae_restrict_of_forall_mem
      (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet fun z ⟨hzD, _⟩ ↦ ?_
    dsimp only; rw [Set.indicator_of_mem hzD, Set.indicator_of_notMem (notMem_compl_iff.2 hzD),
      add_zero]; exact Complex.one_re.symm

end MeasureTheory
