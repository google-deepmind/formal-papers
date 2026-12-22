module

public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Event
import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# Continuous-Time Doob's $L^p$ Maximal Inequality for Right-Continuous Processes

This module establishes real-valued (`ciSup` and `sSup`) continuous-time (`ℝ≥0`-indexed) Doob $L^p$
maximal inequalities (`1 < p < ∞`) on raw filtrations for almost surely right-continuous
nonnegative submartingales and Banach-valued martingales, built on top of the extended-real
maximal inequalities in `TauCeti.Probability.Martingale.MaximalInequality.Lp`, **without**
assuming beforehand that the running supremum is bounded or belongs to `L^p(P)`:

1. **Sample-path boundedness, nonnegativity, and `L^p` maximal bounds**: combining
   `MeasureTheory.Submartingale.ae_iSup_ofReal_lt_top` with countable exhaustion
   (`TopologicalSpace.exists_countable_subset_Iic_exists_mem_lt`) gives simultaneous a.s.
   boundedness above and nonnegativity on `[0, T]`
   (`MeasureTheory.Submartingale.ae_bddAbove_Icc_of_rightContinuous`), identifying the real-valued
   running supremum a.e. with `(⨆ t ≤ T, ENNReal.ofReal (X t ω)).toReal`. This yields `L^p`
   integrability (`MeasureTheory.Submartingale.memLp_iSup_Icc`), the moment and `L^p` norm Doob
   inequalities, the `p = 2` bound with constant `4`, and `sSup` image variants.
2. **Banach-valued martingales**: conditional Jensen (`MeasureTheory.Martingale.norm`) and
   norm continuity yield the corresponding `L^p` and `L^2` maximal bounds for Banach-valued
   right-continuous martingales.
3. **Witnesses**: an explicit discontinuous càdlàg martingale on `Bool` witnessing non-vacuity for
   every `p > 1`, and a Lebesgue-null-spike martingale on `ℝ` showing necessity of right-continuity.

## Main declarations

* `MeasureTheory.Submartingale.ae_bddAbove_Icc_of_rightContinuous`,
  `MeasureTheory.Submartingale.memLp_iSup_Icc`,
  `MeasureTheory.Submartingale.integral_rpow_iSup_Icc_le`,
  `MeasureTheory.Submartingale.eLpNorm_iSup_Icc_le`,
  `MeasureTheory.Submartingale.memLp_iSup_Icc_of_ennreal`,
  `MeasureTheory.Submartingale.eLpNorm_iSup_Icc_le_of_ennreal`,
  `MeasureTheory.Submartingale.integral_sq_iSup_Icc_le`,
  `MeasureTheory.Submartingale.memLp_sSup_Icc`,
  `MeasureTheory.Submartingale.integral_rpow_sSup_Icc_le`,
  `MeasureTheory.Submartingale.eLpNorm_sSup_Icc_le`,
  `MeasureTheory.Submartingale.integral_sq_sSup_Icc_le`.
* `MeasureTheory.Martingale.ae_bddAbove_Icc_norm_of_rightContinuous`,
  `MeasureTheory.Martingale.memLp_iSup_Icc_norm`,
  `MeasureTheory.Martingale.integral_rpow_iSup_Icc_norm_le`,
  `MeasureTheory.Martingale.eLpNorm_iSup_Icc_norm_le`,
  `MeasureTheory.Martingale.memLp_iSup_Icc_norm_of_ennreal`,
  `MeasureTheory.Martingale.eLpNorm_iSup_Icc_norm_le_of_ennreal`,
  `MeasureTheory.Martingale.integral_sq_iSup_Icc_norm_le`,
  `MeasureTheory.Martingale.memLp_sSup_Icc_norm`,
  `MeasureTheory.Martingale.integral_rpow_sSup_Icc_norm_le`,
  `MeasureTheory.Martingale.eLpNorm_sSup_Icc_norm_le`,
  `MeasureTheory.Martingale.integral_sq_sSup_Icc_norm_le`.
* `MeasureTheory.exists_nontrivial_cadlag_martingale_continuous_doob`,
  `MeasureTheory.exists_non_rightContinuous_martingale_violating_continuous_doob`.

## References

* Anas Dheyab Khalaf, Xiangjun Wang, *Stochastic Volterra integral equations with jumps and
  non-Lipschitz coefficients*, arXiv:2009.06449 (2020) (source licensed under CC0 1.0).
-/

namespace MeasureTheory

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal Topology

/-! ### Private countable-exhaustion helper -/

section Helpers

private lemma nonneg_Iic_of_countable_subset {T : ℝ≥0} {S : Set ℝ≥0}
    (hS : ∀ ⦃g : ℝ≥0 → ℝ⦄, (∀ t < T, ContinuousWithinAt g (Set.Ioi t) t) →
      ∀ ⦃t⦄, t ≤ T → ∀ ⦃a⦄, a < g t → ∃ s ∈ S, a < g s)
    {g : ℝ≥0 → ℝ} (hg : ∀ t < T, ContinuousWithinAt g (Set.Ioi t) t)
    (hs_nn : ∀ s ∈ S, 0 ≤ g s) : ∀ t ≤ T, 0 ≤ g t := by
  intro t htT
  by_contra! hlt
  obtain ⟨s, hs, has⟩ := hS (fun u hu ↦ (hg u hu).neg) htT (neg_pos.mpr hlt)
  exact absurd (hs_nn s hs) (not_le.mpr (neg_pos.mp has))

end Helpers

/-! ### Continuous-time Doob's $L^p$ maximal inequality for submartingales -/

section SubmartingaleContinuousDoob

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {p : ℝ}

/-- **Almost-sure pathwise boundedness and nonnegativity** on `[0, T]` for an a.s.
right-continuous nonnegative submartingale. -/
theorem Submartingale.ae_bddAbove_Icc_of_rightContinuous
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t) :
    ∀ᵐ ω ∂P, BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ X t ω) ∧ ∀ t ≤ T, 0 ≤ X t ω := by
  obtain ⟨S, hSc, hST, hS⟩ :=
    TopologicalSpace.exists_countable_subset_Iic_exists_mem_lt (α := ℝ) T
  have hS_nn : ∀ᵐ ω ∂P, ∀ s ∈ S, 0 ≤ X s ω :=
    (ae_ball_iff hSc).mpr fun s hs ↦ hX_nn s (hST hs)
  filter_upwards [hX.ae_iSup_ofReal_lt_top hX_rc, hX_rc, hS_nn] with ω hlt hrc hnn
  refine ⟨⟨(⨆ t ≤ T, ENNReal.ofReal (X t ω)).toReal, ?_⟩,
    nonneg_Iic_of_countable_subset hS hrc hnn⟩
  rintro _ ⟨t, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp
    (le_iSup₂_of_le t.val t.property.2 le_rfl)

private lemma ae_iSup_Icc_eq_toReal_iSup_ofReal
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t) :
    (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) =ᵐ[P]
      fun ω ↦ (⨆ t ≤ T, ENNReal.ofReal (X t ω)).toReal := by
  filter_upwards [hX.ae_bddAbove_Icc_of_rightContinuous hX_nn hX_rc,
    hX.ae_iSup_ofReal_lt_top hX_rc] with ω ⟨hbdd, hnn⟩ hlt
  have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
  have hsup_nn : 0 ≤ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω :=
    (hnn 0 bot_le).trans (le_ciSup hbdd ⟨0, le_rfl, bot_le⟩)
  refine le_antisymm
    (ciSup_le fun t ↦ (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp
      (le_iSup₂_of_le t.val t.property.2 le_rfl)) ?_
  rw [← ENNReal.ofReal_le_ofReal_iff hsup_nn, ENNReal.ofReal_toReal hlt.ne]
  exact iSup₂_le fun t ht ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd ⟨t, bot_le, ht⟩)

/-- **Continuous-time Doob's $L^p$ maximal inequality (`ℝ≥0∞` exponent)** for an a.s.
right-continuous nonnegative submartingale on `[0, T]`. -/
theorem Submartingale.memLp_iSup_Icc_of_ennreal
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    {q : ℝ≥0∞} (hq : 1 < q) (hq_top : q ≠ ∞) (hXT : MemLp (X T) q P) :
    MemLp (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) q P :=
  (hX.memLp_toReal_iSup_ofReal hX_rc hq hq_top hXT).ae_eq
    (ae_iSup_Icc_eq_toReal_iSup_ofReal hX hX_nn hX_rc).symm

/-- **A priori `L^p(P)` integrability of the running supremum** (`p > 1`) of an a.s.
right-continuous nonnegative submartingale on `[0, T]` from terminal `X T ∈ L^p(P)` alone. -/
theorem Submartingale.memLp_iSup_Icc
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) (ENNReal.ofReal p) P :=
  hX.memLp_iSup_Icc_of_ennreal hX_nn hX_rc
    (by simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp)
    ENNReal.ofReal_ne_top hXT

/-- **Continuous-time Doob's $L^p$ maximal inequality (moment form)** for an a.s. right-continuous
nonnegative submartingale on `[0, T]`, without any prior `MemLp` hypothesis on the supremum. -/
theorem Submartingale.integral_rpow_iSup_Icc_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, X T ω ^ p ∂P := by
  have hae := ae_iSup_Icc_eq_toReal_iSup_ofReal hX hX_nn hX_rc
  rw [integral_congr_ae (hae.mono fun ω hω ↦ congrArg (· ^ p) hω)]
  exact hX.integral_toReal_iSup_ofReal_rpow_le hX_rc (hX_nn T le_rfl) hp hXT

/-- **Continuous-time Doob's $L^p$ maximal inequality (`ℝ≥0∞` exponent, `eLpNorm` form)**. -/
theorem Submartingale.eLpNorm_iSup_Icc_le_of_ennreal
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    {q : ℝ≥0∞} (hq : 1 < q) (hq_top : q ≠ ∞) :
    eLpNorm (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) q P ≤
      (q / (q - 1)) * eLpNorm (X T) q P := by
  have hae := ae_iSup_Icc_eq_toReal_iSup_ofReal hX hX_nn hX_rc
  have haes : AEStronglyMeasurable (fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (X t ω)) P :=
    (hX.aemeasurable_iSup_ofReal hX_rc).aestronglyMeasurable
  have haes_real : AEStronglyMeasurable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) P :=
    (hX.aemeasurable_iSup_ofReal hX_rc).ennreal_toReal.aestronglyMeasurable.congr hae.symm
  rw [eLpNorm_congr_eNorm_ae haes_real haes ?_]
  · exact hX.eLpNorm_iSup_ofReal_le hX_rc hq hq_top
  · filter_upwards [hae, hX.ae_iSup_ofReal_lt_top hX_rc] with ω hω hlt
    rw [hω, Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
    rfl

/-- **Continuous-time Doob's $L^p$ maximal inequality (`eLpNorm` form)** for an a.s.
right-continuous nonnegative submartingale on `[0, T]`. -/
theorem Submartingale.eLpNorm_iSup_Icc_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (X T) (ENNReal.ofReal p) P := by
  have hq : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  have hconst : ENNReal.ofReal p / (ENNReal.ofReal p - 1) = ENNReal.ofReal (p / (p - 1)) := by
    rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr hp),
      ENNReal.ofReal_sub p zero_le_one, ENNReal.ofReal_one]
  simpa only [hconst] using
    hX.eLpNorm_iSup_Icc_le_of_ennreal hX_nn hX_rc hq ENNReal.ofReal_ne_top

/-- **Continuous-time Doob's $L^2$ maximal inequality** for an a.s. right-continuous nonnegative
submartingale on `[0, T]`, with sharp constant `4`. -/
theorem Submartingale.integral_sq_iSup_Icc_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hXT : MemLp (X T) 2 P) :
    ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) ^ 2 ∂P ≤ 4 * ∫ ω, X T ω ^ 2 ∂P := by
  have h := hX.integral_rpow_iSup_Icc_le hX_nn hX_rc (p := 2) (by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using hXT)
  simpa only [Real.rpow_two, show ((2 : ℝ) / (2 - 1)) ^ (2 : ℕ) = 4 by norm_num] using h

/-- `sSup` image variant of `MeasureTheory.Submartingale.memLp_iSup_Icc`. -/
theorem Submartingale.memLp_sSup_Icc
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ X t ω) '' Set.Icc 0 T)) (ENNReal.ofReal p) P := by
  simp_rw [Set.image_eq_range]
  exact hX.memLp_iSup_Icc hX_nn hX_rc hp hXT

/-- `sSup` image variant of `MeasureTheory.Submartingale.integral_rpow_iSup_Icc_le`. -/
theorem Submartingale.integral_rpow_sSup_Icc_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    ∫ ω, sSup ((fun t ↦ X t ω) '' Set.Icc 0 T) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, X T ω ^ p ∂P := by
  simp_rw [Set.image_eq_range]
  exact hX.integral_rpow_iSup_Icc_le hX_nn hX_rc hp hXT

/-- `sSup` image variant of `MeasureTheory.Submartingale.eLpNorm_iSup_Icc_le`. -/
theorem Submartingale.eLpNorm_sSup_Icc_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) :
    eLpNorm (fun ω ↦ sSup ((fun t ↦ X t ω) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (X T) (ENNReal.ofReal p) P := by
  simp_rw [Set.image_eq_range]
  exact hX.eLpNorm_iSup_Icc_le hX_nn hX_rc hp

/-- `sSup` image variant of `MeasureTheory.Submartingale.integral_sq_iSup_Icc_le`. -/
theorem Submartingale.integral_sq_sSup_Icc_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hXT : MemLp (X T) 2 P) :
    ∫ ω, sSup ((fun t ↦ X t ω) '' Set.Icc 0 T) ^ 2 ∂P ≤ 4 * ∫ ω, X T ω ^ 2 ∂P := by
  simp_rw [Set.image_eq_range]
  exact hX.integral_sq_iSup_Icc_le hX_nn hX_rc hXT

end SubmartingaleContinuousDoob

/-! ### Continuous-time Doob's $L^p$ maximal inequality for Banach-valued martingales -/

section MartingaleContinuousDoob

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E} {T : ℝ≥0} {p : ℝ}

/-- **Almost-sure pathwise norm boundedness** on `[0, T]` for an a.s. right-continuous
Banach-valued martingale. -/
theorem Martingale.ae_bddAbove_Icc_norm_of_rightContinuous
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t) :
    ∀ᵐ ω ∂P, BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ ‖M t ω‖) :=
  (hM.norm.ae_bddAbove_Icc_of_rightContinuous (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm)).mono fun _ h ↦ h.1

/-- **A priori `L^p(P)` integrability of the norm running supremum** (`p > 1`) of an a.s.
right-continuous Banach-valued martingale on `[0, T]` from terminal `M T ∈ L^p(P)` alone. -/
theorem Martingale.memLp_iSup_Icc_norm
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, ‖M t ω‖) (ENNReal.ofReal p) P :=
  hM.norm.memLp_iSup_Icc (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hp hMT.norm

/-- **Continuous-time Doob's $L^p$ maximal inequality (moment form)** for the norm running
supremum of an a.s. right-continuous Banach-valued martingale on `[0, T]`. -/
theorem Martingale.integral_rpow_iSup_Icc_norm_le
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, ‖M t ω‖) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, ‖M T ω‖ ^ p ∂P :=
  hM.norm.integral_rpow_iSup_Icc_le (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hp hMT.norm

/-- **Continuous-time Doob's $L^p$ maximal inequality (`eLpNorm` form)** for the norm running
supremum of an a.s. right-continuous Banach-valued martingale on `[0, T]`. -/
theorem Martingale.eLpNorm_iSup_Icc_norm_le
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) :
    eLpNorm (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, ‖M t ω‖) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (M T) (ENNReal.ofReal p) P := by
  have h := hM.norm.eLpNorm_iSup_Icc_le (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hp
  rwa [eLpNorm_norm (M T) ((hM.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable] at h

/-- **Continuous-time Doob's $L^p$ maximal inequality (`ℝ≥0∞` exponent)** for the norm running
supremum of an a.s. right-continuous Banach-valued martingale on `[0, T]`. -/
theorem Martingale.memLp_iSup_Icc_norm_of_ennreal
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    {q : ℝ≥0∞} (hq : 1 < q) (hq_top : q ≠ ∞) (hMT : MemLp (M T) q P) :
    MemLp (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, ‖M t ω‖) q P :=
  hM.norm.memLp_iSup_Icc_of_ennreal (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hq hq_top hMT.norm

/-- **Continuous-time Doob's $L^p$ maximal inequality (`ℝ≥0∞` exponent, `eLpNorm` form)** for a
Banach-valued martingale on `[0, T]`. -/
theorem Martingale.eLpNorm_iSup_Icc_norm_le_of_ennreal
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    {q : ℝ≥0∞} (hq : 1 < q) (hq_top : q ≠ ∞) :
    eLpNorm (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, ‖M t ω‖) q P ≤
      (q / (q - 1)) * eLpNorm (M T) q P := by
  have h := hM.norm.eLpNorm_iSup_Icc_le_of_ennreal (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hq hq_top
  rwa [eLpNorm_norm (M T) ((hM.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable] at h

/-- **Continuous-time Doob's $L^2$ maximal inequality** for the norm running supremum of an a.s.
right-continuous Banach-valued martingale on `[0, T]`, with sharp constant `4`. -/
theorem Martingale.integral_sq_iSup_Icc_norm_le
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hMT : MemLp (M T) 2 P) :
    ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, ‖M t ω‖) ^ 2 ∂P ≤ 4 * ∫ ω, ‖M T ω‖ ^ 2 ∂P :=
  hM.norm.integral_sq_iSup_Icc_le (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hMT.norm

/-- `sSup` image variant of `MeasureTheory.Martingale.memLp_iSup_Icc_norm`. -/
theorem Martingale.memLp_sSup_Icc_norm
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ ‖M t ω‖) '' Set.Icc 0 T)) (ENNReal.ofReal p) P := by
  simp_rw [Set.image_eq_range]
  exact hM.memLp_iSup_Icc_norm hM_rc hp hMT

/-- `sSup` image variant of `MeasureTheory.Martingale.integral_rpow_iSup_Icc_norm_le`. -/
theorem Martingale.integral_rpow_sSup_Icc_norm_le
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    ∫ ω, sSup ((fun t ↦ ‖M t ω‖) '' Set.Icc 0 T) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, ‖M T ω‖ ^ p ∂P := by
  simp_rw [Set.image_eq_range]
  exact hM.integral_rpow_iSup_Icc_norm_le hM_rc hp hMT

/-- `sSup` image variant of `MeasureTheory.Martingale.eLpNorm_iSup_Icc_norm_le`. -/
theorem Martingale.eLpNorm_sSup_Icc_norm_le
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) :
    eLpNorm (fun ω ↦ sSup ((fun t ↦ ‖M t ω‖) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (M T) (ENNReal.ofReal p) P := by
  simp_rw [Set.image_eq_range]
  exact hM.eLpNorm_iSup_Icc_norm_le hM_rc hp

/-- `sSup` image variant of `MeasureTheory.Martingale.integral_sq_iSup_Icc_norm_le`. -/
theorem Martingale.integral_sq_sSup_Icc_norm_le
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hMT : MemLp (M T) 2 P) :
    ∫ ω, sSup ((fun t ↦ ‖M t ω‖) '' Set.Icc 0 T) ^ 2 ∂P ≤ 4 * ∫ ω, ‖M T ω‖ ^ 2 ∂P := by
  simp_rw [Set.image_eq_range]
  exact hM.integral_sq_iSup_Icc_norm_le hM_rc hMT

end MartingaleContinuousDoob

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive discontinuous càdlàg witness** on `Bool` with fair-coin probability: the piecewise
constant martingale jumping at `t = 1 / 2` from `1` to `2 * 1_{true}` is right-continuous,
discontinuous at `1 / 2`, satisfies `MemLp (X 1) (ENNReal.ofReal p) P`, and realizes Doob's $L^p$
and $L^2$ maximal inequalities non-vacuously (`∫ X_1^2 = 2 < 5/2 = ∫ (sup X)^2 ≤ 8`). -/
theorem exists_nontrivial_cadlag_martingale_continuous_doob {p : ℝ} (hp : 1 < p) :
    ∃ (P : Measure Bool) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool))
      (X : ℝ≥0 → Bool → ℝ),
      IsProbabilityMeasure P ∧
      Martingale X ℱ P ∧
      (∀ t b, 0 ≤ X t b) ∧
      (∀ t b, ContinuousWithinAt (fun u ↦ X u b) (Set.Ici t) t) ∧
      (¬ ContinuousAt (fun t ↦ X t true) (1 / 2)) ∧
      MemLp (X 1) (ENNReal.ofReal p) P ∧
      0 < ∫ b, X 1 b ^ p ∂P ∧
      ∫ b, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t b) ^ p ∂P ≤
        (p / (p - 1)) ^ p * ∫ b, X 1 b ^ p ∂P ∧
      ∫ b, X 1 b ^ 2 ∂P = 2 ∧
      ∫ b, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t b) ^ 2 ∂P = 5 / 2 := by
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
    { seq := fun t ↦ if t < (1 / 2 : ℝ≥0) then ⊥ else inferInstance
      mono' := fun s t hst ↦ by
        dsimp only
        split_ifs with hs ht ht
        · exact le_rfl
        · exact bot_le
        · exact absurd (hst.trans_lt ht) hs
        · exact le_rfl
      le' := fun t ↦ by
        split_ifs
        · exact bot_le
        · exact le_rfl }
  let X : ℝ≥0 → Bool → ℝ := fun t b ↦ if (1 / 2 : ℝ≥0) ≤ t then (if b then 2 else 0) else 1
  have hsm : StronglyAdapted ℱ X := fun t ↦ by
    by_cases ht : t < (1 / 2 : ℝ≥0)
    · have hFt : ℱ t = ⊥ := by dsimp only [ℱ]; split_ifs; rfl
      have hXt : X t = fun _ ↦ (1 : ℝ) := by
        ext b
        exact ite_eq_right (not_le.mpr ht)
      rw [hFt, hXt]
      exact stronglyMeasurable_const
    · have hFt : ℱ t = (inferInstance : MeasurableSpace Bool) := by
        dsimp only [ℱ]; split_ifs; rfl
      rw [hFt]
      exact (measurable_of_finite (X t)).stronglyMeasurable
  have hint (t : ℝ≥0) : Integrable (X t) P := Integrable.of_finite
  have hhalf_int (f : Bool → ℝ) : ∫ b, f b ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp
  have hMg : Martingale X ℱ P := by
    refine (StronglyAdapted.martingale_iff_setIntegral_eq hsm hint).mpr fun s t hst A hA ↦ ?_
    by_cases hs : (1 / 2 : ℝ≥0) ≤ s
    · have ht : (1 / 2 : ℝ≥0) ≤ t := hs.trans hst
      have heq : X s = X t := by
        ext b
        simp only [X, hs, ht, ↓reduceIte]
      rw [heq]
    · have hs_lt : s < (1 / 2 : ℝ≥0) := not_le.mp hs
      have hFs : ℱ s = ⊥ := by dsimp only [ℱ]; split_ifs; rfl
      rw [hFs] at hA
      rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, hhalf_int, X, hs, ↓reduceIte]
        by_cases ht : (1 / 2 : ℝ≥0) ≤ t
        · simp only [ht, ↓reduceIte]; norm_num
        · simp only [ht, ↓reduceIte]
  have hnn : ∀ t b, 0 ≤ X t b := fun t b ↦ by
    dsimp only [X]
    split_ifs <;> norm_num
  have hrc : ∀ t b, ContinuousWithinAt (fun u ↦ X u b) (Set.Ici t) t := fun t b ↦ by
    by_cases ht : t < (1 / 2 : ℝ≥0)
    · have hev : (fun u ↦ X u b) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with u hu
        exact ite_eq_right (not_le.mpr hu)
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have ht_ge : (1 / 2 : ℝ≥0) ≤ t := not_lt.mp ht
      refine continuousWithinAt_const.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun u hu ↦ ?_) rfl
      have hu_ge : (1 / 2 : ℝ≥0) ≤ u := ht_ge.trans (Set.mem_Ici.mp hu)
      simp only [X, ht_ge, hu_ge, ↓reduceIte]
  have hnot_cont : ¬ ContinuousAt (fun t ↦ X t true) (1 / 2) := by
    intro hc
    have hmem : Set.Ioi (3 / 2 : ℝ) ∈ 𝓝 (X (1 / 2) true) := by
      have hx : X (1 / 2) true = 2 := by simp [X]
      rw [hx]
      exact Ioi_mem_nhds (by norm_num)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hc hmem)
    let η : ℝ := min (δ / 2) (1 / 4)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
    have hη_lt : η < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    let t : ℝ≥0 := ⟨(1 / 2 : ℝ) - η, by linarith⟩
    have ht_lt : t < (1 / 2 : ℝ≥0) := by
      rw [← NNReal.coe_lt_coe]
      change (1 / 2 : ℝ) - η < 1 / 2
      linarith
    have ht_dist : dist t (1 / 2 : ℝ≥0) < δ := by
      rw [NNReal.dist_eq]
      change |(1 / 2 : ℝ) - η - (1 / 2 : ℝ)| < δ
      have : |(1 / 2 : ℝ) - η - (1 / 2 : ℝ)| = η := by
        rw [show (1 / 2 : ℝ) - η - 1 / 2 = -η by ring, abs_neg, abs_of_pos hη_pos]
      rw [this]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hval := hball ht_dist
    have hXt : X t true = 1 := ite_eq_right (not_le.mpr ht_lt)
    change (3 / 2 : ℝ) < X t true at hval
    rw [hXt] at hval
    norm_num at hval
  have hmemLp : MemLp (X 1) (ENNReal.ofReal p) P :=
    MemLp.of_bound ((hsm 1).mono (ℱ.le 1)).aestronglyMeasurable 2
      (.of_forall fun b ↦ by cases b <;> norm_num [X])
  have hpos_mom : 0 < ∫ b, X 1 b ^ p ∂P := by
    rw [hhalf_int]
    have h1t : X 1 true = 2 := by norm_num [X]
    have h1f : X 1 false = 0 := by norm_num [X]
    rw [h1t, h1f, Real.zero_rpow (zero_lt_one.trans hp).ne', mul_zero, add_zero]
    positivity
  have hdoob := hMg.submartingale.integral_rpow_iSup_Icc_le
    (fun t _ ↦ .of_forall fun b ↦ hnn t b)
    (.of_forall fun b t _ ↦ (hrc t b).mono Set.Ioi_subset_Ici_self) hp hmemLp
  have hle_true (t : ℝ≥0) : X t true ≤ 2 := by
    by_cases ht : (1 / 2 : ℝ≥0) ≤ t
    · simp only [X, ht, ↓reduceIte]; norm_num
    · simp only [X, ht, ↓reduceIte]; norm_num
  have hle_false (t : ℝ≥0) : X t false ≤ 1 := by
    by_cases ht : (1 / 2 : ℝ≥0) ≤ t
    · simp only [X, ht, ↓reduceIte]; norm_num
    · simp only [X, ht, ↓reduceIte]; norm_num
  have hsup_true : (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t true) = 2 := by
    refine le_antisymm (ciSup_le fun t ↦ hle_true t.val) ?_
    have hhalf : (1 / 2 : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨bot_le, by norm_num⟩
    have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t true) :=
      ⟨2, by rintro _ ⟨t, rfl⟩; exact hle_true t.val⟩
    have hval : X (⟨1 / 2, hhalf⟩ : Set.Icc (0 : ℝ≥0) 1) true = 2 := by norm_num [X]
    simpa only [hval] using le_ciSup hbdd ⟨1 / 2, hhalf⟩
  have hsup_false : (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t false) = 1 := by
    refine le_antisymm (ciSup_le fun t ↦ hle_false t.val) ?_
    have h0 : (0 : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨le_rfl, bot_le⟩
    have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t false) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact hle_false t.val⟩
    have hval : X (⟨0, h0⟩ : Set.Icc (0 : ℝ≥0) 1) false = 1 := by norm_num [X]
    simpa only [hval] using le_ciSup hbdd ⟨0, h0⟩
  have hsq_term : ∫ b, X 1 b ^ 2 ∂P = 2 := by
    rw [hhalf_int]
    have h1t : X 1 true = 2 := by norm_num [X]
    have h1f : X 1 false = 0 := by norm_num [X]
    rw [h1t, h1f]
    norm_num
  have hsq_sup : ∫ b, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t b) ^ 2 ∂P = 5 / 2 := by
    rw [hhalf_int, hsup_true, hsup_false]
    norm_num
  exact ⟨P, ℱ, X, hP, hMg, hnn, hrc, hnot_cont, hmemLp, hpos_mom, hdoob, hsq_term, hsq_sup⟩

/-- **Sharpness counterexample for right-continuity**: on `ℝ` with normalized Lebesgue measure
`volume.restrict (Set.Icc 0 1)` and constant Borel filtration, the spike process
`X t ω = 1_{t = ω}` is a nonnegative martingale with `X t =ᵐ[P] 0` for every `t` (so
`∫ X 1 ^ p = 0`), yet `⨆ t : Set.Icc 0 1, X t ω = 1` on `[0, 1]`, violating Doob's $L^p$ maximal
inequality for every `p > 1`. -/
theorem exists_non_rightContinuous_martingale_violating_continuous_doob {p : ℝ} (hp : 1 < p) :
    ∃ (P : Measure ℝ) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
      (X : ℝ≥0 → ℝ → ℝ),
      IsProbabilityMeasure P ∧
      Martingale X ℱ P ∧
      (∀ t ω, 0 ≤ X t ω) ∧
      (∀ t, MemLp (X t) (ENNReal.ofReal p) P) ∧
      ∫ ω, X 1 ω ^ p ∂P = 0 ∧
      (∀ᵐ ω ∂P, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) = 1) ∧
      (p / (p - 1)) ^ p * ∫ ω, X 1 ω ^ p ∂P <
        ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) ^ p ∂P := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) :=
    Filtration.const ℝ≥0 (inferInstance : MeasurableSpace ℝ) le_rfl
  let X : ℝ≥0 → ℝ → ℝ := fun t ω ↦ ({(t : ℝ)} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) ω
  have hadp : StronglyAdapted ℱ X := fun t ↦ by
    change StronglyMeasurable (X t)
    exact stronglyMeasurable_const.indicator (measurableSet_singleton _)
  have hXae0 (t : ℝ≥0) : (0 : ℝ≥0 → ℝ → ℝ) t =ᵐ[P] X t := by
    rw [EventuallyEq, ae_iff]
    have hsing : P {(t : ℝ)} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_singleton _)) zero_le
    refine measure_mono_null (fun ω hω ↦ ?_) hsing
    by_contra hne
    exact hω (by simp only [X, Pi.zero_apply, Set.indicator_of_notMem hne])
  have hMg : Martingale X ℱ P := (martingale_zero ℝ ℱ P).congr hadp hXae0
  have hnn : ∀ t ω, 0 ≤ X t ω := fun t ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hmemLp (t : ℝ≥0) : MemLp (X t) (ENNReal.ofReal p) P :=
    (MemLp.zero : MemLp (0 : ℝ → ℝ) (ENNReal.ofReal p) P).ae_eq (hXae0 t)
  have hint1 : ∫ ω, X 1 ω ^ p ∂P = 0 := by
    have hpow_ae : (fun ω ↦ X 1 ω ^ p) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      (hXae0 1).symm.mono fun ω hω ↦ by
        dsimp only [Pi.zero_apply] at hω ⊢
        rw [hω, Real.zero_rpow (zero_lt_one.trans hp).ne']
    rw [integral_congr_ae hpow_ae, integral_zero]
  have hsup_eq : (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hω]
      refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
      · exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
      · let t₀ : ℝ≥0 := ⟨ω, hω.1⟩
        have ht₀ : t₀ ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨bot_le, NNReal.coe_le_coe.mp hω.2⟩
        have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t ω) :=
          ⟨1, by
            rintro _ ⟨t, rfl⟩
            exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)⟩
        have hval : X (⟨t₀, ht₀⟩ : Set.Icc (0 : ℝ≥0) 1) ω = 1 :=
          Set.indicator_of_mem (Set.mem_singleton ω) _
        simpa only [hval] using le_ciSup hbdd ⟨t₀, ht₀⟩
    · rw [Set.indicator_of_notMem hω]
      have hzero : ∀ t : Set.Icc (0 : ℝ≥0) 1, X t ω = 0 := fun t ↦ by
        refine Set.indicator_of_notMem ?_ _
        intro hmem
        rw [Set.mem_singleton_iff] at hmem
        exact hω (hmem ▸ ⟨t.val.coe_nonneg, NNReal.coe_le_coe.mp t.property.2⟩)
      simp only [hzero, ciSup_const]
  have hsup_ae : ∀ᵐ ω ∂P, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) = 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
    change (fun x ↦ ⨆ t : Set.Icc (0 : ℝ≥0) 1, X t x) ω = 1
    rw [hsup_eq, Set.indicator_of_mem hω]
  have hint_sup : ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) ^ p ∂P = 1 := by
    have hpow_ae : (fun ω ↦ (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) ^ p) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
      hsup_ae.mono fun ω hω ↦ by dsimp only; rw [hω, Real.one_rpow]
    rw [integral_congr_ae hpow_ae, integral_const, smul_eq_mul, mul_one,
      Measure.real_def, measure_univ, ENNReal.toReal_one]
  refine ⟨P, ℱ, X, hP, hMg, hnn, hmemLp, hint1, hsup_ae, ?_⟩
  rw [hint1, hint_sup, mul_zero]
  exact zero_lt_one

end Witnesses

end

end

end MeasureTheory
