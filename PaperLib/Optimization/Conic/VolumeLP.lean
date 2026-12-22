module

public import PaperLib.Algebra.Order.Positivstellensatz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Infinite-Dimensional Volume Linear Programs and Moment–SOS Hierarchies
Measure-theoretic primal–dual volume linear programs, Lipschitz bump approximation, Gibbs
boundary non-attainment, Stone–Weierstrass polynomial approximation, Riesz moment functionals,
truncated Putinar sum-of-squares certificates, and Moment–SOS hierarchy duality and convergence.

## Main declarations
- Primal & slack volume LPs (`MeasureTheory`): `IsPrimalVolumeFeasible`, `primalVolumeValueSet`,
  `primalVolumeOptValue`, `isGreatest_primalVolumeValueSet`, `primalVolumeOptValue_eq`,
  `eq_restrict_of_isPrimalVolumeFeasible_of_measureReal_eq`,
  `primalVolumeOptValue_with_constraint_eq`, `IsSlackPrimalVolumePair`,
  `slackPrimalVolumeOptValue_eq`,
  `eq_restrict_pair_of_isSlackPrimalVolumePair_of_measureReal_eq`.
- Continuous & polynomial dual volume LPs (`MeasureTheory`): `IsDualVolumeFeasible`,
  `dualVolumeValueSet`, `dualVolumeOptValue`, `lipBumpApprox`, `setIntegral_abs_sub_indicator_eq`,
  `dualVolumeOptValue_eq_measureReal`, `dualVolumeOptValue_eq_primalVolumeOptValue`,
  `measureReal_lt_setIntegral_of_isDualVolumeFeasible`, `polyDualVolumeOptValue`,
  `tendsto_polyDualVolumeOptValue`, `polyDualVolumeInf_eq_measureReal`.
- Riesz functionals, truncated Putinar SOS, and Moment–SOS hierarchy (`MvPolynomial`):
  `rieszFunctional`, `momentSeq`, `setIntegralRieszFunctional`, `IsSumOfSquaresOfDegree`,
  `MemTruncatedQuadraticModule`, `exists_memTruncatedQuadraticModule_of_forall_eval_pos`,
  `IsMomentPSD`, `IsLocalizingPSD`, `nonneg_of_memTruncatedQuadraticModule`,
  `IsDegree2kSOSDualFeasible`, `IsDegree2kMomentPrimalFeasible`, `sosDualVolumeOptValue`,
  `momentPrimalVolumeOptValue`, `momentPrimalVolumeOptValue_le_sosDualVolumeOptValue`,
  `tendsto_sosDualVolumeOptValue`.

## References

* Rui Soares Barbosa, Tom Douce, Pierre-Emmanuel Emeriau, Elham Kashefi, Shane Mansfield,
  *Continuous-variable nonlocality and contextuality*, arXiv:1905.08267 (2019) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### Primal Measure LP and Slack-Measure Formulation -/

section PrimalVolumeLP
variable {X : Type*} [MeasurableSpace X]
/-- Primal feasibility for the volume LP: `μ Kᶜ = 0` and `μ ≤ vol.restrict B`. -/
def IsPrimalVolumeFeasible (vol : Measure X) (K B : Set X) (μ : Measure X) : Prop :=
  μ Kᶜ = 0 ∧ μ ≤ vol.restrict B

theorem isPrimalVolumeFeasible_def (vol : Measure X) (K B : Set X) (μ : Measure X) :
    IsPrimalVolumeFeasible vol K B μ = (μ Kᶜ = 0 ∧ μ ≤ vol.restrict B) := rfl

@[simp, grind =] theorem isPrimalVolumeFeasible_iff {vol : Measure X} {K B : Set X}
    {μ : Measure X} : IsPrimalVolumeFeasible vol K B μ ↔ μ Kᶜ = 0 ∧ μ ≤ vol.restrict B := Iff.rfl

theorem isPrimalVolumeFeasible_zero (vol : Measure X) (K B : Set X) :
    IsPrimalVolumeFeasible vol K B 0 := ⟨by simp, Measure.zero_le _⟩

theorem isPrimalVolumeFeasible_restrict (vol : Measure X) {K B : Set X}
    (hK : MeasurableSet K) (hKB : K ⊆ B) : IsPrimalVolumeFeasible vol K B (vol.restrict K) :=
  ⟨by rw [Measure.restrict_apply hK.compl, compl_inter_self, measure_empty],
    Measure.restrict_mono hKB le_rfl⟩

/-- Objective value set `{μ.real K | IsPrimalVolumeFeasible vol K B μ}`. -/
def primalVolumeValueSet (vol : Measure X) (K B : Set X) : Set ℝ :=
  {r : ℝ | ∃ μ : Measure X, IsPrimalVolumeFeasible vol K B μ ∧ r = μ.real K}

@[simp, grind =] theorem mem_primalVolumeValueSet_iff {vol : Measure X} {K B : Set X} {r : ℝ} :
    r ∈ primalVolumeValueSet vol K B ↔
      ∃ μ : Measure X, IsPrimalVolumeFeasible vol K B μ ∧ r = μ.real K := Iff.rfl

/-- Optimal value `sSup (primalVolumeValueSet vol K B)` of the primal volume LP. -/
noncomputable def primalVolumeOptValue (vol : Measure X) (K B : Set X) : ℝ :=
  sSup (primalVolumeValueSet vol K B)

theorem primalVolumeOptValue_def (vol : Measure X) (K B : Set X) :
    primalVolumeOptValue vol K B = sSup (primalVolumeValueSet vol K B) := rfl

/-- Every primal-feasible `μ` satisfies `μ.real K ≤ vol.real K` when `vol K ≠ ⊤`. -/
theorem measureReal_le_of_isPrimalVolumeFeasible {vol : Measure X} {K B : Set X} {μ : Measure X}
    (hμ : IsPrimalVolumeFeasible vol K B μ) (hK : MeasurableSet K) (hKB : K ⊆ B)
    (hK_fin : vol K ≠ ⊤) : μ.real K ≤ vol.real K :=
  ENNReal.toReal_mono hK_fin ((hμ.2 K).trans <| by rw [Measure.restrict_apply hK,
    inter_eq_left.mpr hKB])

/-- `vol.real K` is the greatest primal volume-LP value, attained at `vol.restrict K`. -/
theorem isGreatest_primalVolumeValueSet {vol : Measure X} {K B : Set X}
    (hK : MeasurableSet K) (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤) :
    IsGreatest (primalVolumeValueSet vol K B) (vol.real K) :=
  ⟨⟨vol.restrict K, isPrimalVolumeFeasible_restrict vol hK hKB,
      by simp [Measure.real, Measure.restrict_apply_self]⟩,
    fun _ ⟨_, hμ, hr⟩ ↦ hr ▸ measureReal_le_of_isPrimalVolumeFeasible hμ hK hKB
      (ne_top_of_le_ne_top hB_fin (measure_mono hKB))⟩

/-- Optimal value of the primal volume LP equals `vol.real K`. -/
theorem primalVolumeOptValue_eq {vol : Measure X} {K B : Set X}
    (hK : MeasurableSet K) (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤) :
    primalVolumeOptValue vol K B = vol.real K :=
  (isGreatest_primalVolumeValueSet hK hKB hB_fin).csSup_eq

/-- Uniqueness of the primal optimizer `vol.restrict K`. -/
theorem eq_restrict_of_isPrimalVolumeFeasible_of_measureReal_eq {vol : Measure X} {K B : Set X}
    {μ : Measure X} (hμ : IsPrimalVolumeFeasible vol K B μ) (hK : MeasurableSet K) (hKB : K ⊆ B)
    (hB_fin : vol B ≠ ⊤) (heq : μ.real K = vol.real K) : μ = vol.restrict K := by
  have hK_fin : vol K ≠ ⊤ := ne_top_of_le_ne_top hB_fin (measure_mono hKB)
  have hμ_inter (s : Set X) (hs : MeasurableSet s) : μ s = μ (s ∩ K) := by
    have hd : Disjoint (s ∩ K) (s \ K) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have h0 : μ (s \ K) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hμ.1
    rw [← inter_union_sdiff s K, measure_union hd (hs.diff hK), h0, add_zero, inter_union_sdiff]
  have hle (s : Set X) (hs : MeasurableSet s) : μ s ≤ (vol.restrict K) s :=
    (hμ_inter s hs).trans_le <| (hμ.2 (s ∩ K)).trans_eq <| by
      rw [Measure.restrict_apply (hs.inter hK), inter_eq_left.mpr (inter_subset_right.trans hKB),
        ← Measure.restrict_apply hs]
  have hμK_eq : μ K = vol K := (ENNReal.toReal_eq_toReal_iff'
    (ne_top_of_le_ne_top hK_fin (by simpa [Measure.restrict_apply_self] using hle K hK))
    hK_fin).mp heq
  ext s hs
  have hdisj : Disjoint (s ∩ K) (K \ s) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
  have hunion : (s ∩ K) ∪ (K \ s) = K := by ext x; by_cases hx : x ∈ s <;> simp [hx]
  have hle1 : μ (s ∩ K) ≤ vol (s ∩ K) := by
    simpa [Measure.restrict_apply (hs.inter hK), inter_assoc] using hle (s ∩ K) (hs.inter hK)
  have hle2 : μ (K \ s) ≤ vol (K \ s) := by
    simpa [Measure.restrict_apply (hK.diff hs), inter_eq_left.mpr sdiff_subset] using
      hle (K \ s) (hK.diff hs)
  rw [hμ_inter s hs, Measure.restrict_apply hs]; by_contra hne
  have hlt := ENNReal.add_lt_add_of_lt_of_le
    (ne_top_of_le_ne_top (ne_top_of_le_ne_top hK_fin (measure_mono sdiff_subset)) hle2)
    (lt_of_le_of_ne hle1 hne) hle2
  rw [← measure_union hdisj (hK.diff hs), ← measure_union hdisj (hK.diff hs), hunion,
    hμK_eq] at hlt; exact lt_irrefl _ hlt

/-- Redundant constraint invariance for the primal volume LP. -/
theorem primalVolumeOptValue_with_constraint_eq {vol : Measure X} {K B : Set X}
    (P : Measure X → Prop) (hK : MeasurableSet K) (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤)
    (hP : P (vol.restrict K)) :
    sSup {r : ℝ | ∃ μ : Measure X, IsPrimalVolumeFeasible vol K B μ ∧ P μ ∧ r = μ.real K} =
      vol.real K ∧
      ∀ μ : Measure X, IsPrimalVolumeFeasible vol K B μ → P μ → μ.real K = vol.real K →
        μ = vol.restrict K :=
  ⟨IsGreatest.csSup_eq ⟨⟨vol.restrict K, isPrimalVolumeFeasible_restrict vol hK hKB, hP,
      by simp [Measure.real, Measure.restrict_apply_self]⟩,
    fun _ ⟨_, hμ, _, hr⟩ ↦ hr ▸ measureReal_le_of_isPrimalVolumeFeasible hμ hK hKB
      (ne_top_of_le_ne_top hB_fin (measure_mono hKB))⟩,
    fun _ hμ _ heq ↦ eq_restrict_of_isPrimalVolumeFeasible_of_measureReal_eq hμ hK hKB hB_fin heq⟩

/-- Slack-measure feasibility: `μ Kᶜ = 0`, `μ_hat Bᶜ = 0`, and `μ + μ_hat = vol.restrict B`. -/
def IsSlackPrimalVolumePair (vol : Measure X) (K B : Set X) (μ μ_hat : Measure X) : Prop :=
  μ Kᶜ = 0 ∧ μ_hat Bᶜ = 0 ∧ μ + μ_hat = vol.restrict B

theorem isSlackPrimalVolumePair_def (vol : Measure X) (K B : Set X) (μ μ_hat : Measure X) :
    IsSlackPrimalVolumePair vol K B μ μ_hat =
      (μ Kᶜ = 0 ∧ μ_hat Bᶜ = 0 ∧ μ + μ_hat = vol.restrict B) := rfl

@[simp, grind =] theorem isSlackPrimalVolumePair_iff {vol : Measure X} {K B : Set X}
    {μ μ_hat : Measure X} : IsSlackPrimalVolumePair vol K B μ μ_hat ↔
      μ Kᶜ = 0 ∧ μ_hat Bᶜ = 0 ∧ μ + μ_hat = vol.restrict B := Iff.rfl

theorem IsSlackPrimalVolumePair.isPrimalVolumeFeasible {vol : Measure X} {K B : Set X}
    {μ μ_hat : Measure X} (h : IsSlackPrimalVolumePair vol K B μ μ_hat) :
    IsPrimalVolumeFeasible vol K B μ := ⟨h.1, h.2.2 ▸ Measure.le_add_right le_rfl⟩

theorem isSlackPrimalVolumePair_restrict (vol : Measure X) {K B : Set X}
    (hK : MeasurableSet K) (hB : MeasurableSet B) (hKB : K ⊆ B) :
    IsSlackPrimalVolumePair vol K B (vol.restrict K) (vol.restrict (B \ K)) :=
  ⟨by rw [Measure.restrict_apply hK.compl, compl_inter_self, measure_empty],
    by rw [Measure.restrict_apply hB.compl, show Bᶜ ∩ (B \ K) = ∅ by ext x; simp; tauto,
      measure_empty],
    by simpa [inter_eq_self_of_subset_right hKB] using
      Measure.restrict_inter_add_sdiff (μ := vol) B hK⟩

/-- Equivalence between existence of a slack measure `μ_hat` and `IsPrimalVolumeFeasible`. -/
theorem exists_isSlackPrimalVolumePair_iff {vol : Measure X} {K B : Set X} {μ : Measure X}
    (hB : MeasurableSet B) (hB_fin : vol B ≠ ⊤) :
    (∃ μ_hat : Measure X, IsSlackPrimalVolumePair vol K B μ μ_hat) ↔
      IsPrimalVolumeFeasible vol K B μ := by
  refine ⟨fun ⟨_, h⟩ ↦ h.isPrimalVolumeFeasible, fun hμ ↦ ?_⟩
  let μ_hat : Measure X := Measure.ofMeasurable (fun s _ ↦ (vol.restrict B) s - μ s) (by simp)
    fun f hf hd ↦ by
      simp_rw [measure_iUnion hd hf]
      exact ENNReal.sub_eq_of_eq_add (by
        rw [← measure_iUnion hd hf]
        exact ne_top_of_le_ne_top hB_fin <|
          (hμ.2 _).trans ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ B)))
        <| by rw [← tsum_add]; congr 1; ext i; exact (tsub_add_cancel_of_le (hμ.2 (f i))).symm
  refine ⟨μ_hat, hμ.1, by
    dsimp [μ_hat]; rw [Measure.ofMeasurable_apply Bᶜ hB.compl, Measure.restrict_apply hB.compl,
      compl_inter_self, measure_empty, zero_tsub], ?_⟩
  ext s hs; rw [FunLike.coe_add, Pi.add_apply, Measure.ofMeasurable_apply s hs, add_comm]
  exact tsub_add_cancel_of_le (hμ.2 s)

/-- Optimal value of the slack-measure primal LP equals `vol.real K`. -/
theorem slackPrimalVolumeOptValue_eq {vol : Measure X} {K B : Set X}
    (hK : MeasurableSet K) (hB : MeasurableSet B) (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤) :
    sSup {r : ℝ | ∃ μ μ_hat : Measure X,
        IsSlackPrimalVolumePair vol K B μ μ_hat ∧ r = μ.real K} = vol.real K := by
  have heq : {r : ℝ | ∃ μ μ_hat : Measure X,
      IsSlackPrimalVolumePair vol K B μ μ_hat ∧ r = μ.real K} = primalVolumeValueSet vol K B := by
    ext r; simp only [Set.mem_ofPred_eq, mem_primalVolumeValueSet_iff]
    exact ⟨fun ⟨μ, _, h, hr⟩ ↦ ⟨μ, h.isPrimalVolumeFeasible, hr⟩,
      fun ⟨μ, hμ, hr⟩ ↦ let ⟨μ_hat, h⟩ := (exists_isSlackPrimalVolumePair_iff hB hB_fin).mpr hμ
        ⟨μ, μ_hat, h, hr⟩⟩
  rw [heq, ← primalVolumeOptValue_def, primalVolumeOptValue_eq hK hKB hB_fin]

/-- Uniqueness of the optimal slack pair `(vol.restrict K, vol.restrict (B \ K))`. -/
theorem eq_restrict_pair_of_isSlackPrimalVolumePair_of_measureReal_eq {vol : Measure X}
    {K B : Set X} {μ μ_hat : Measure X} (h : IsSlackPrimalVolumePair vol K B μ μ_hat)
    (hK : MeasurableSet K) (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤) (heq : μ.real K = vol.real K) :
    (μ, μ_hat) = (vol.restrict K, vol.restrict (B \ K)) := by
  have hμ := eq_restrict_of_isPrimalVolumeFeasible_of_measureReal_eq
    h.isPrimalVolumeFeasible hK hKB hB_fin heq
  refine Prod.ext hμ ?_
  have hsplit := Measure.restrict_inter_add_sdiff (μ := vol) B hK
  rw [inter_eq_self_of_subset_right hKB] at hsplit
  have hadd : vol.restrict K + μ_hat = vol.restrict K + vol.restrict (B \ K) := by
    rw [← hμ, h.2.2, ← hsplit, hμ]
  ext s hs
  exact (ENNReal.add_right_inj (ne_top_of_le_ne_top (ne_top_of_le_ne_top hB_fin (measure_mono hKB))
    ((measure_mono (subset_univ s)).trans_eq (Measure.restrict_apply_univ K)))).mp <| by
    simpa only [FunLike.coe_add, Pi.add_apply] using congrArg (fun ν : Measure X ↦ ν s) hadd

/-- Non-vacuity and non-tautology witnesses for primal and slack volume feasibility. -/
theorem exists_nontrivial_and_not_primal_and_slack_volume_feasible :
    (∃ (_ : Nontrivial ℝ) (μ μ_hat : Measure ℝ), μ ≠ 0 ∧ μ_hat ≠ 0 ∧
      IsSlackPrimalVolumePair volume (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) μ μ_hat) ∧
    (∃ (_ : Nontrivial ℝ) (μ : Measure ℝ),
      ¬ IsPrimalVolumeFeasible volume (∅ : Set ℝ) (Icc (0 : ℝ) 1) μ) := by
  refine ⟨⟨inferInstance, volume.restrict (Icc 0 1), volume.restrict (Icc (-1 : ℝ) 1 \ Icc 0 1),
      fun h0 ↦ by have h1 : (volume.restrict (Icc (0 : ℝ) 1)) (Icc 0 1) = 0 := by simp [h0]
                  rw [Measure.restrict_apply_self, Real.volume_Icc] at h1; norm_num at h1,
      fun h0 ↦ by
        have hsub : Icc (-1 : ℝ) (-1 / 2) ⊆ Icc (-1 : ℝ) 1 \ Icc 0 1 := fun x hx ↦
          ⟨⟨hx.1, by linarith [hx.2]⟩, fun hxK ↦ by linarith [hx.2, hxK.1]⟩
        have h1 : (volume.restrict (Icc (-1 : ℝ) 1 \ Icc 0 1)) (Icc (-1 : ℝ) (-1 / 2)) = 0 := by
          simp [h0]
        rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub,
          Real.volume_Icc] at h1; norm_num at h1,
      isSlackPrimalVolumePair_restrict volume measurableSet_Icc measurableSet_Icc
        (Icc_subset_Icc (by norm_num) le_rfl)⟩,
    ⟨inferInstance, volume, fun h ↦ by have h1 : volume (univ : Set ℝ) = 0 := by simpa using h.1
                                       simp at h1⟩⟩
end PrimalVolumeLP

/-! ### Continuous Dual LP, Lipschitz Bump Approximation, and Gibbs Non-Attainment -/

section DualVolumeLP
private lemma setIntegral_indicator_one_eq_measureReal {X : Type*} [MeasurableSpace X]
    (vol : Measure X) {K B : Set X} (hK : MeasurableSet K) (hKB : K ⊆ B) :
    ∫ x in B, K.indicator (1 : X → ℝ) x ∂vol = vol.real K := by
  rw [setIntegral_indicator hK, inter_eq_self_of_subset_right hKB]; simp

variable {X : Type*} [TopologicalSpace X]
/-- Continuous dual feasibility: `w` is continuous and nonnegative on `B`, and `≥ 1` on `K`. -/
def IsDualVolumeFeasible (K B : Set X) (w : X → ℝ) : Prop :=
  ContinuousOn w B ∧ (∀ x ∈ B, 0 ≤ w x) ∧ (∀ x ∈ K, 1 ≤ w x)

theorem isDualVolumeFeasible_def (K B : Set X) (w : X → ℝ) :
    IsDualVolumeFeasible K B w =
      (ContinuousOn w B ∧ (∀ x ∈ B, 0 ≤ w x) ∧ (∀ x ∈ K, 1 ≤ w x)) := rfl

@[simp, grind =] theorem isDualVolumeFeasible_iff {K B : Set X} {w : X → ℝ} :
    IsDualVolumeFeasible K B w ↔
      ContinuousOn w B ∧ (∀ x ∈ B, 0 ≤ w x) ∧ (∀ x ∈ K, 1 ≤ w x) := Iff.rfl

theorem isDualVolumeFeasible_one (K B : Set X) : IsDualVolumeFeasible K B (fun _ ↦ 1) :=
  ⟨continuousOn_const, fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl⟩

theorem IsDualVolumeFeasible.indicator_le {K B : Set X} {w : X → ℝ}
    (hw : IsDualVolumeFeasible K B w) {x : X} (hx : x ∈ B) : K.indicator (1 : X → ℝ) x ≤ w x := by
  by_cases hxK : x ∈ K
  · simpa [Set.indicator_of_mem hxK] using hw.2.2 x hxK
  · simpa [Set.indicator_of_notMem hxK] using hw.2.1 x hx

/-- Non-vacuity and non-tautology witnesses for `MeasureTheory.IsDualVolumeFeasible`. -/
theorem exists_nontrivial_and_not_isDualVolumeFeasible :
    (∃ (_ : Nontrivial ℝ) (w : ℝ → ℝ), IsDualVolumeFeasible (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) w) ∧
    (∃ (_ : Nontrivial ℝ) (w : ℝ → ℝ),
      ¬ IsDualVolumeFeasible (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) w) :=
  ⟨⟨inferInstance, fun _ ↦ 1, isDualVolumeFeasible_one _ _⟩,
    ⟨inferInstance, fun _ ↦ 0, fun h ↦ by
      have h1 := h.2.2 0 ⟨le_rfl, zero_le_one⟩; norm_num at h1⟩⟩

variable [MeasurableSpace X]
/-- Objective value set of the continuous dual volume LP. -/
def dualVolumeValueSet (vol : Measure X) (K B : Set X) : Set ℝ :=
  {r : ℝ | ∃ w : X → ℝ,
    IsDualVolumeFeasible K B w ∧ IntegrableOn w B vol ∧ r = ∫ x in B, w x ∂vol}

@[simp, grind =] theorem mem_dualVolumeValueSet_iff {vol : Measure X} {K B : Set X} {r : ℝ} :
    r ∈ dualVolumeValueSet vol K B ↔ ∃ w : X → ℝ,
      IsDualVolumeFeasible K B w ∧ IntegrableOn w B vol ∧ r = ∫ x in B, w x ∂vol := Iff.rfl

/-- Optimal value `sInf (dualVolumeValueSet vol K B)` of the continuous dual volume LP. -/
noncomputable def dualVolumeOptValue (vol : Measure X) (K B : Set X) : ℝ :=
  sInf (dualVolumeValueSet vol K B)

theorem dualVolumeOptValue_def (vol : Measure X) (K B : Set X) :
    dualVolumeOptValue vol K B = sInf (dualVolumeValueSet vol K B) := rfl

/-- Weak duality: every integrable dual-feasible `w` satisfies `vol.real K ≤ ∫ x in B, w x ∂vol`. -/
theorem measureReal_le_setIntegral_of_isDualVolumeFeasible {vol : Measure X} {K B : Set X}
    {w : X → ℝ} (hK : MeasurableSet K) (hB : MeasurableSet B) (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤)
    (hw : IsDualVolumeFeasible K B w) (hw_int : IntegrableOn w B vol) :
    vol.real K ≤ ∫ x in B, w x ∂vol := by
  rw [← setIntegral_indicator_one_eq_measureReal vol hK hKB]
  exact setIntegral_mono_on ((integrableOn_const (hs := hB_fin)).indicator hK) hw_int hB
    fun _ hx ↦ hw.indicator_le hx

/-- Exact $L^1$ identity for integrable dual-feasible functions. -/
theorem setIntegral_abs_sub_indicator_eq {vol : Measure X} {K B : Set X} {w : X → ℝ}
    (hK : MeasurableSet K) (hB : MeasurableSet B) (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤)
    (hw : IsDualVolumeFeasible K B w) (hw_int : IntegrableOn w B vol) :
    (∫ x in B, |w x - K.indicator (1 : X → ℝ) x| ∂vol) = (∫ x in B, w x ∂vol) - vol.real K := by
  have hind : IntegrableOn (K.indicator (1 : X → ℝ)) B vol :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hB_fin)).indicator hK
  rw [setIntegral_congr_fun hB (fun _ hx ↦ abs_of_nonneg (sub_nonneg.mpr (hw.indicator_le hx))),
    integral_sub hw_int hind, setIntegral_indicator_one_eq_measureReal vol hK hKB]

/-- Gibbs non-attainment: every integrable dual-feasible `w` strictly overshoots `vol.real K`. -/
theorem measureReal_lt_setIntegral_of_isDualVolumeFeasible [OpensMeasurableSpace X]
    {vol : Measure X} [Measure.IsOpenPosMeasure vol] {K B : Set X} {w : X → ℝ}
    (hK : MeasurableSet K) (hB : MeasurableSet B) (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤)
    (hx₀ : ∃ x₀ ∈ K, x₀ ∈ closure (interior (B \ K)))
    (hw : IsDualVolumeFeasible K B w) (hw_int : IntegrableOn w B vol) :
    vol.real K < ∫ x in B, w x ∂vol := by
  obtain ⟨x₀, hx₀K, hx₀cl⟩ := hx₀
  obtain ⟨U, hU_open, hx₀U, hUB⟩ := mem_nhdsWithin.mp
    ((hw.1 x₀ (hKB hx₀K)) (Ioi_mem_nhds (by linarith [hw.2.2 x₀ hx₀K] : (1 / 2 : ℝ) < w x₀)))
  let V : Set X := U ∩ interior (B \ K)
  have hV_BK : V ⊆ B \ K := inter_subset_right.trans interior_subset
  have hV_B : V ⊆ B := hV_BK.trans sdiff_subset
  have hV_fin : vol V ≠ ⊤ := ne_top_of_le_ne_top hB_fin (measure_mono hV_B)
  have hV_pos : 0 < vol.real V := ENNReal.toReal_pos
    ((hU_open.inter isOpen_interior).measure_pos vol
      (mem_closure_iff.mp hx₀cl U hU_open hx₀U)).ne' hV_fin
  have hind : IntegrableOn (K.indicator (1 : X → ℝ)) B vol :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hB_fin)).indicator hK
  have hhalf : (1 / 2 : ℝ) * vol.real V ≤ ∫ x in V, (w x - K.indicator (1 : X → ℝ) x) ∂vol := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (C := (1 / 2 : ℝ)) (hs := hV_fin))
      ((hw_int.sub hind).mono_set hV_B) (hU_open.inter isOpen_interior).measurableSet fun x hx ↦ by
        rw [Set.indicator_of_notMem (hV_BK hx).2, sub_zero]
        exact (hUB ⟨hx.1, hV_B hx⟩ : (1 / 2 : ℝ) < w x).le
  have hVB : ∫ x in V, (w x - K.indicator (1 : X → ℝ) x) ∂vol ≤
      ∫ x in B, (w x - K.indicator (1 : X → ℝ) x) ∂vol :=
    setIntegral_mono_set (hw_int.sub hind)
      (ae_restrict_of_forall_mem hB fun _ hx ↦ sub_nonneg.mpr (hw.indicator_le hx))
      hV_B.eventuallySubset
  rw [integral_sub hw_int hind, setIntegral_indicator_one_eq_measureReal vol hK hKB] at hVB
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hV_pos]

/-- Under the boundary Gibbs obstruction, the continuous dual infimum is not attained. -/
theorem not_exists_isDualVolumeFeasible_setIntegral_eq [OpensMeasurableSpace X]
    {vol : Measure X} [Measure.IsOpenPosMeasure vol] {K B : Set X}
    (hK : MeasurableSet K) (hB : MeasurableSet B) (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤)
    (hx₀ : ∃ x₀ ∈ K, x₀ ∈ closure (interior (B \ K))) :
    ¬ ∃ w : X → ℝ, IsDualVolumeFeasible K B w ∧ IntegrableOn w B vol ∧
      (∫ x in B, w x ∂vol) = vol.real K := fun ⟨_, hw, hw_int, heq⟩ ↦
  (measureReal_lt_setIntegral_of_isDualVolumeFeasible hK hB hKB hB_fin hx₀ hw hw_int).ne heq.symm
end DualVolumeLP

section ZeroDualityGap
variable {X : Type*} [PseudoMetricSpace X]
/-- The `m`-th Lipschitz bump upper approximation `x ↦ max 0 (1 - (m + 1) * Metric.infDist x K)`. -/
noncomputable def lipBumpApprox (K : Set X) (m : ℕ) (x : X) : ℝ :=
  max 0 (1 - ((m : ℝ) + 1) * Metric.infDist x K)

theorem lipBumpApprox_def (K : Set X) (m : ℕ) :
    lipBumpApprox K m = fun x ↦ max 0 (1 - ((m : ℝ) + 1) * Metric.infDist x K) := rfl

@[simp, grind =] theorem lipBumpApprox_apply (K : Set X) (m : ℕ) (x : X) :
    lipBumpApprox K m x = max 0 (1 - ((m : ℝ) + 1) * Metric.infDist x K) := rfl

theorem continuous_lipBumpApprox (K : Set X) (m : ℕ) : Continuous (lipBumpApprox K m) := by
  rw [lipBumpApprox_def]; fun_prop

theorem lipBumpApprox_nonneg (K : Set X) (m : ℕ) (x : X) : 0 ≤ lipBumpApprox K m x := le_max_left ..

theorem lipBumpApprox_le_one (K : Set X) (m : ℕ) (x : X) : lipBumpApprox K m x ≤ 1 :=
  max_le zero_le_one <| sub_le_self 1 (mul_nonneg (by positivity) Metric.infDist_nonneg)

theorem lipBumpApprox_eq_one_of_mem {K : Set X} (m : ℕ) {x : X} (hx : x ∈ K) :
    lipBumpApprox K m x = 1 := by simp [lipBumpApprox_apply, Metric.infDist_zero_of_mem hx]

theorem isDualVolumeFeasible_lipBumpApprox (K B : Set X) (m : ℕ) :
    IsDualVolumeFeasible K B (lipBumpApprox K m) :=
  ⟨(continuous_lipBumpApprox K m).continuousOn, fun x _ ↦ lipBumpApprox_nonneg K m x,
    fun _ hx ↦ (lipBumpApprox_eq_one_of_mem m hx).ge⟩

/-- Pointwise convergence `lipBumpApprox K m x → K.indicator 1 x` for closed nonempty `K`. -/
theorem tendsto_lipBumpApprox_indicator {K : Set X} (hK : IsClosed K) (hKne : K.Nonempty) (x : X) :
    Tendsto (fun m : ℕ ↦ lipBumpApprox K m x) atTop (nhds (K.indicator (1 : X → ℝ) x)) := by
  by_cases hx : x ∈ K
  · simp only [Set.indicator_of_mem hx, Pi.one_apply]
    exact tendsto_const_nhds.congr fun m ↦ (lipBumpApprox_eq_one_of_mem m hx).symm
  · simp only [Set.indicator_of_notMem hx]
    have hd_pos : 0 < Metric.infDist x K := lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦ hx <|
      hK.closure_eq ▸ (Metric.mem_closure_iff_infDist_zero hKne).mpr h0.symm
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x K)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ max_eq_left ?_
    have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
    linarith [((div_lt_iff₀ hd_pos).mp (by linarith : 1 / Metric.infDist x K < (m : ℝ) + 1)).le]

/-- Dominated convergence: `∫ x in B, lipBumpApprox K m x ∂vol → vol.real K`. -/
theorem tendsto_setIntegral_lipBumpApprox [MeasurableSpace X] [BorelSpace X] {vol : Measure X}
    {K B : Set X} (hK : IsClosed K) (hKne : K.Nonempty) (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤) :
    Tendsto (fun m : ℕ ↦ ∫ x in B, lipBumpApprox K m x ∂vol) atTop (nhds (vol.real K)) := by
  rw [← setIntegral_indicator_one_eq_measureReal vol hK.measurableSet hKB]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun m ↦ (continuous_lipBumpApprox K m).aestronglyMeasurable)
    (integrableOn_const (hs := hB_fin))
    (fun m ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (lipBumpApprox_nonneg K m x)]; exact lipBumpApprox_le_one K m x)
    (ae_of_all _ fun x ↦ tendsto_lipBumpApprox_indicator hK hKne x)

/-- Zero duality gap: `dualVolumeOptValue vol K B = vol.real K` for closed `K ⊆ B`. -/
theorem dualVolumeOptValue_eq_measureReal [MeasurableSpace X] [BorelSpace X] {vol : Measure X}
    {K B : Set X} (hK : IsClosed K) (hB : MeasurableSet B) (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤) :
    dualVolumeOptValue vol K B = vol.real K := by
  have hlow : ∀ r ∈ dualVolumeValueSet vol K B, vol.real K ≤ r := fun _ ⟨_, hw, hw_int, hr⟩ ↦
    hr ▸ measureReal_le_setIntegral_of_isDualVolumeFeasible hK.measurableSet hB hKB hB_fin hw hw_int
  refine le_antisymm ?_ (le_csInf ⟨∫ _ in B, (1 : ℝ) ∂vol, fun _ ↦ 1, isDualVolumeFeasible_one K B,
    integrableOn_const (hs := hB_fin), rfl⟩ hlow)
  rw [dualVolumeOptValue_def]
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simpa using csInf_le ⟨vol.real ∅, hlow⟩
      ⟨fun _ ↦ 0, ⟨continuousOn_const, fun _ _ ↦ le_rfl, by simp⟩, integrableOn_zero, by simp⟩
  · refine ge_of_tendsto (tendsto_setIntegral_lipBumpApprox hK hKne hKB hB_fin)
      (Eventually.of_forall fun m ↦ csInf_le ⟨vol.real K, hlow⟩ ⟨lipBumpApprox K m,
        isDualVolumeFeasible_lipBumpApprox K B m,
        (integrableOn_const (C := (1 : ℝ)) (hs := hB_fin)).mono'
          (continuous_lipBumpApprox K m).aestronglyMeasurable (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (lipBumpApprox_nonneg K m x)]
            exact lipBumpApprox_le_one K m x), rfl⟩)

/-- Strong duality: `dualVolumeOptValue vol K B = primalVolumeOptValue vol K B`. -/
theorem dualVolumeOptValue_eq_primalVolumeOptValue [MeasurableSpace X] [BorelSpace X]
    {vol : Measure X} {K B : Set X} (hK : IsClosed K) (hB : MeasurableSet B) (hKB : K ⊆ B)
    (hB_fin : vol B ≠ ⊤) : dualVolumeOptValue vol K B = primalVolumeOptValue vol K B := by
  rw [dualVolumeOptValue_eq_measureReal hK hB hKB hB_fin,
    primalVolumeOptValue_eq hK.measurableSet hKB hB_fin]
end ZeroDualityGap

/-! ### Polynomial Dual Hierarchy on `EuclideanSpace ℝ (Fin n)` via Stone–Weierstrass -/

section PolynomialDualVolume
variable {n : ℕ}
private lemma exists_strict_poly_dual_approx_pi {vol : Measure (Fin n → ℝ)}
    {K B : Set (Fin n → ℝ)} (hK : IsClosed K) (hB : IsCompact B) (hKB : K ⊆ B)
    (hB_fin : vol B ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : MvPolynomial (Fin n) ℝ,
      (∀ x ∈ B, 0 < MvPolynomial.eval x w) ∧ (∀ x ∈ K, 1 < MvPolynomial.eval x w) ∧
      (∫ x in B, MvPolynomial.eval x w ∂vol) < vol.real K + ε := by
  have hpos1 : (0 : ℝ) < vol.real B + 1 := by linarith [measureReal_nonneg (μ := vol) (s := B)]
  let δ : ℝ := ε / (3 * (vol.real B + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hvol_lt : vol.real B * (3 * δ) < ε := by
    have h2 : vol.real B * (3 * δ) = vol.real B / (vol.real B + 1) * ε := by dsimp [δ]; field_simp
    rw [h2]; nlinarith [(div_lt_one hpos1).mpr (lt_add_one (vol.real B))]
  obtain ⟨f, hf_cont, hf_nonneg, hf_ge1, hf_int_lt⟩ :
      ∃ f : (Fin n → ℝ) → ℝ, Continuous f ∧ (∀ x ∈ B, 0 ≤ f x) ∧ (∀ x ∈ K, 1 ≤ f x) ∧
        (∫ x in B, f x ∂vol) < vol.real K + (ε - vol.real B * (3 * δ)) := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨fun _ ↦ 0, continuous_const, fun _ _ ↦ le_rfl, by simp,
        by simpa using sub_pos.mpr hvol_lt⟩
    · obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp (tendsto_setIntegral_lipBumpApprox hK hKne hKB
        hB_fin)) _ (sub_pos.mpr hvol_lt)
      have hdist := hm m le_rfl; rw [Real.dist_eq] at hdist
      exact ⟨lipBumpApprox K m, continuous_lipBumpApprox K m, fun x _ ↦ lipBumpApprox_nonneg K m x,
        fun _ hx ↦ (lipBumpApprox_eq_one_of_mem m hx).ge, by linarith [(abs_lt.mp hdist).2]⟩
  let φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(Fin n → ℝ, ℝ) :=
    MvPolynomial.aeval fun i : Fin n ↦ ⟨fun x : Fin n → ℝ ↦ x i, continuous_apply i⟩
  have hφ (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) : φ p x = MvPolynomial.eval x p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [φ] | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [φ, map_mul, hp]
  have hsep : φ.range.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    exact ⟨φ (MvPolynomial.X i), ⟨φ (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩,
      by simpa [hφ] using hi⟩
  obtain ⟨_, ⟨q, rfl⟩, hap⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep ⟨f, hf_cont⟩ hB hδ
  have hq (x : Fin n → ℝ) (hx : x ∈ B) : |MvPolynomial.eval x q - f x| < δ := by
    simpa [Real.norm_eq_abs, hφ] using hap x hx
  let w : MvPolynomial (Fin n) ℝ := q + MvPolynomial.C (2 * δ)
  have hBm := hB.isClosed.measurableSet
  have hw_int := (MvPolynomial.continuous_eval w).continuousOn.integrableOn_of_subset_isCompact
    hB hBm Subset.rfl hB_fin
  have hf_int := hf_cont.continuousOn.integrableOn_of_subset_isCompact hB hBm Subset.rfl hB_fin
  refine ⟨w, fun x hx ↦ by simp only [w, map_add, MvPolynomial.eval_C]
                           linarith [(abs_lt.mp (hq x hx)).1, hf_nonneg x hx, hδ],
    fun x hx ↦ by simp only [w, map_add, MvPolynomial.eval_C]
                  linarith [(abs_lt.mp (hq x (hKB hx))).1, hf_ge1 x hx, hδ], ?_⟩
  have hle : (∫ x in B, MvPolynomial.eval x w ∂vol) ≤ ∫ x in B, (f x + 3 * δ) ∂vol :=
    setIntegral_mono_on hw_int (hf_int.add (integrableOn_const (C := 3 * δ) (hs := hB_fin)))
      hBm fun x hx ↦ by
        change MvPolynomial.eval x w ≤ f x + 3 * δ
        simp only [w, map_add, MvPolynomial.eval_C]; linarith [(abs_lt.mp (hq x hx)).2]
  rw [integral_add hf_int (integrableOn_const (hs := hB_fin)),
    setIntegral_const, smul_eq_mul] at hle; linarith

/-- Degree-`k` polynomial feasibility on `EuclideanSpace ℝ (Fin n)`. -/
def IsPolyDualVolumeFeasible (k : ℕ) (K B : Set (EuclideanSpace ℝ (Fin n)))
    (p : MvPolynomial (Fin n) ℝ) : Prop :=
  p.totalDegree ≤ k ∧ (∀ x ∈ B, 0 ≤ MvPolynomial.eval (WithLp.ofLp x) p) ∧
    (∀ x ∈ K, 1 ≤ MvPolynomial.eval (WithLp.ofLp x) p)

@[simp, grind =] theorem isPolyDualVolumeFeasible_iff {k : ℕ}
    {K B : Set (EuclideanSpace ℝ (Fin n))} {p : MvPolynomial (Fin n) ℝ} :
    IsPolyDualVolumeFeasible k K B p ↔ p.totalDegree ≤ k ∧
      (∀ x ∈ B, 0 ≤ MvPolynomial.eval (WithLp.ofLp x) p) ∧
      (∀ x ∈ K, 1 ≤ MvPolynomial.eval (WithLp.ofLp x) p) := Iff.rfl

theorem isPolyDualVolumeFeasible_one (k : ℕ) (K B : Set (EuclideanSpace ℝ (Fin n))) :
    IsPolyDualVolumeFeasible k K B 1 := ⟨by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Non-vacuity and non-tautology witnesses for `MeasureTheory.IsPolyDualVolumeFeasible`. -/
theorem exists_nontrivial_and_not_isPolyDualVolumeFeasible :
    (∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin 1))) (p : MvPolynomial (Fin 1) ℝ),
      IsPolyDualVolumeFeasible 1 univ univ p) ∧
    (∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin 1))) (p : MvPolynomial (Fin 1) ℝ),
      ¬ IsPolyDualVolumeFeasible 1 univ univ p) :=
  ⟨⟨inferInstance, 1, isPolyDualVolumeFeasible_one 1 _ _⟩,
    ⟨inferInstance, 0, fun h ↦ by have h1 := h.2.2 0 trivial; simp at h1; linarith⟩⟩

/-- Degree-`k` polynomial dual value set on `EuclideanSpace ℝ (Fin n)`. -/
def polyDualVolumeValueSet (vol : Measure (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (K B : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {r : ℝ | ∃ p : MvPolynomial (Fin n) ℝ,
    IsPolyDualVolumeFeasible k K B p ∧ r = ∫ x in B, MvPolynomial.eval (WithLp.ofLp x) p ∂vol}

@[simp, grind =] theorem mem_polyDualVolumeValueSet_iff
    {vol : Measure (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {K B : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} :
    r ∈ polyDualVolumeValueSet vol k K B ↔ ∃ p : MvPolynomial (Fin n) ℝ,
      IsPolyDualVolumeFeasible k K B p ∧
      r = ∫ x in B, MvPolynomial.eval (WithLp.ofLp x) p ∂vol := Iff.rfl

/-- Degree-`k` polynomial dual infimum `τ_k` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polyDualVolumeOptValue (vol : Measure (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (K B : Set (EuclideanSpace ℝ (Fin n))) : ℝ := sInf (polyDualVolumeValueSet vol k K B)

theorem polyDualVolumeOptValue_def (vol : Measure (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (K B : Set (EuclideanSpace ℝ (Fin n))) :
    polyDualVolumeOptValue vol k K B = sInf (polyDualVolumeValueSet vol k K B) := rfl

/-- Antitonicity of `polyDualVolumeOptValue vol k K B` in `k`. -/
theorem polyDualVolumeOptValue_anti (vol : Measure (EuclideanSpace ℝ (Fin n)))
    (K : Set (EuclideanSpace ℝ (Fin n))) {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) : Antitone (fun k : ℕ ↦ polyDualVolumeOptValue vol k K B) :=
  fun k₁ k₂ hk ↦ csInf_le_csInf ⟨0, fun _ ⟨_, hp, hr⟩ ↦ hr ▸ setIntegral_nonneg hB hp.2.1⟩
    ⟨∫ _ in B, (1 : ℝ) ∂vol, 1, isPolyDualVolumeFeasible_one k₁ K B, by simp⟩
    fun _ ⟨p, hp, hr⟩ ↦ ⟨p, ⟨hp.1.trans hk, hp.2.1, hp.2.2⟩, hr⟩

private lemma measureReal_le_setIntegral_mvPolynomial {vol : Measure (EuclideanSpace ℝ (Fin n))}
    {K B : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) (hB : IsCompact B)
    (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤) {p : MvPolynomial (Fin n) ℝ}
    (hpB : ∀ x ∈ B, 0 ≤ MvPolynomial.eval (WithLp.ofLp x) p)
    (hpK : ∀ x ∈ K, 1 ≤ MvPolynomial.eval (WithLp.ofLp x) p) :
    vol.real K ≤ ∫ x in B, MvPolynomial.eval (WithLp.ofLp x) p ∂vol :=
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp x) p :=
    (MvPolynomial.continuous_eval p).comp (PiLp.continuous_ofLp 2 _)
  measureReal_le_setIntegral_of_isDualVolumeFeasible hK hB.isClosed.measurableSet hKB hB_fin
    ⟨hc.continuousOn, hpB, hpK⟩
    (hc.continuousOn.integrableOn_of_subset_isCompact hB hB.isClosed.measurableSet
      Subset.rfl hB_fin)

/-- Every degree-`k` polynomial dual optimal value bounds `vol.real K` from above. -/
theorem measureReal_le_polyDualVolumeOptValue {vol : Measure (EuclideanSpace ℝ (Fin n))}
    (k : ℕ) {K B : Set (EuclideanSpace ℝ (Fin n))} (hK : MeasurableSet K) (hB : IsCompact B)
    (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤) : vol.real K ≤ polyDualVolumeOptValue vol k K B :=
  le_csInf ⟨∫ _ in B, (1 : ℝ) ∂vol, 1, isPolyDualVolumeFeasible_one k K B, by simp⟩
    fun _ ⟨_, hp, hr⟩ ↦ hr ▸ measureReal_le_setIntegral_mvPolynomial hK hB hKB hB_fin hp.2.1 hp.2.2

/-- Convergence of the polynomial dual hierarchy on compact `B` with closed `K ⊆ B`. -/
theorem tendsto_polyDualVolumeOptValue {vol : Measure (EuclideanSpace ℝ (Fin n))}
    {K B : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hB : IsCompact B)
    (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ polyDualVolumeOptValue vol k K B) atTop (nhds (vol.real K)) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
  have hpre (S : Set (EuclideanSpace ℝ (Fin n))) : e ⁻¹' (e '' S) = S :=
    preimage_image_eq S e.injective
  have hK' : IsClosed (e '' K) := e.isClosed_image.mpr hK
  have hB' : IsCompact (e '' B) := hB.image e.continuous
  have hB'_fin : (vol.map e) (e '' B) ≠ ⊤ := by
    rw [Measure.map_apply e.continuous.measurable hB'.isClosed.measurableSet, hpre B]; exact hB_fin
  have hvolK' : (vol.map e).real (e '' K) = vol.real K := by
    rw [Measure.real, Measure.real, Measure.map_apply e.continuous.measurable hK'.measurableSet,
      hpre K]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨w, hwB, hwK, hw_int⟩ :=
    exists_strict_poly_dual_approx_pi (vol := vol.map e) hK' hB' (image_mono hKB) hB'_fin hε
  have hint : ∫ x in e '' B, MvPolynomial.eval x w ∂(vol.map e) =
      ∫ x in B, MvPolynomial.eval (WithLp.ofLp x) w ∂vol := by
    rw [setIntegral_map hB'.isClosed.measurableSet
      (MvPolynomial.continuous_eval w).aestronglyMeasurable e.continuous.measurable.aemeasurable,
      hpre B]; rfl
  refine ⟨w.totalDegree, fun k hk ↦ ?_⟩
  have hlow := measureReal_le_polyDualVolumeOptValue k hK.measurableSet hB hKB hB_fin
  have hup : polyDualVolumeOptValue vol k K B ≤
      ∫ x in B, MvPolynomial.eval (WithLp.ofLp x) w ∂vol :=
    csInf_le ⟨0, fun _ ⟨_, hp, hr⟩ ↦ hr ▸ setIntegral_nonneg hB.isClosed.measurableSet hp.2.1⟩
      ⟨w, ⟨hk, fun x hx ↦ (hwB (e x) (mem_image_of_mem e hx)).le,
        fun x hx ↦ (hwK (e x) (mem_image_of_mem e hx)).le⟩, rfl⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

/-- Unrestricted polynomial dual infimum equals `vol.real K` on compact `B` with closed `K ⊆ B`. -/
theorem polyDualVolumeInf_eq_measureReal {vol : Measure (EuclideanSpace ℝ (Fin n))}
    {K B : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K) (hB : IsCompact B)
    (hKB : K ⊆ B) (hB_fin : vol B ≠ ⊤) :
    sInf {r : ℝ | ∃ p : MvPolynomial (Fin n) ℝ,
        (∀ x ∈ B, 0 ≤ MvPolynomial.eval (WithLp.ofLp x) p) ∧
        (∀ x ∈ K, 1 ≤ MvPolynomial.eval (WithLp.ofLp x) p) ∧
        r = ∫ x in B, MvPolynomial.eval (WithLp.ofLp x) p ∂vol} = vol.real K := by
  have hlow : ∀ r ∈ {r : ℝ | ∃ p : MvPolynomial (Fin n) ℝ,
      (∀ x ∈ B, 0 ≤ MvPolynomial.eval (WithLp.ofLp x) p) ∧
      (∀ x ∈ K, 1 ≤ MvPolynomial.eval (WithLp.ofLp x) p) ∧
      r = ∫ x in B, MvPolynomial.eval (WithLp.ofLp x) p ∂vol}, vol.real K ≤ r :=
    fun _ ⟨_, hpB, hpK, hr⟩ ↦ hr ▸ measureReal_le_setIntegral_mvPolynomial hK.measurableSet hB hKB
      hB_fin hpB hpK
  refine le_antisymm (ge_of_tendsto (tendsto_polyDualVolumeOptValue hK hB hKB hB_fin)
    (Eventually.of_forall fun k ↦ csInf_le_csInf ⟨vol.real K, hlow⟩
      ⟨∫ _ in B, (1 : ℝ) ∂vol, 1, isPolyDualVolumeFeasible_one k K B, by simp⟩
      fun _ ⟨p, hp, hr⟩ ↦ ⟨p, hp.2.1, hp.2.2, hr⟩))
    (le_csInf ⟨∫ _ in B, (1 : ℝ) ∂vol, 1, fun _ _ ↦ by simp, fun _ _ ↦ by simp, by simp⟩ hlow)
end PolynomialDualVolume

end MeasureTheory

/-! ### Riesz Moment Functionals, Truncated Putinar Certificates, and Moment–SOS Hierarchy -/

namespace MvPolynomial

section RieszAndMoments
variable {σ : Type*}
/-- The Riesz linear functional `p ↦ ∑ α ∈ p.support, p.coeff α * y α`. -/
noncomputable def rieszFunctional (y : (σ →₀ ℕ) → ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ α ∈ p.support, p.coeff α * y α
  map_add' p q := by
    classical
    have hsub (f : MvPolynomial σ ℝ) (hf : f.support ⊆ p.support ∪ q.support) :
        ∑ α ∈ f.support, f.coeff α * y α = ∑ α ∈ p.support ∪ q.support, f.coeff α * y α :=
      Finset.sum_subset hf fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_mul]
    rw [hsub p Finset.subset_union_left, hsub q Finset.subset_union_right,
      hsub (p + q) support_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [AddMonoidAlgebra.coeff_add]; change (p.coeff α + q.coeff α) * y α = _; ring
  map_smul' c p := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_subset support_smul fun α _ hα ↦ by rw [notMem_support_iff.mp hα, zero_mul]]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_assoc]

@[simp, grind =] theorem rieszFunctional_apply (y : (σ →₀ ℕ) → ℝ) (p : MvPolynomial σ ℝ) :
    rieszFunctional y p = ∑ α ∈ p.support, p.coeff α * y α := rfl

theorem rieszFunctional_def (y : (σ →₀ ℕ) → ℝ) (p : MvPolynomial σ ℝ) :
    rieszFunctional y p = ∑ α ∈ p.support, p.coeff α * y α := rfl

@[grind =] theorem rieszFunctional_monomial (y : (σ →₀ ℕ) → ℝ) (α : σ →₀ ℕ) (c : ℝ) :
    rieszFunctional y (monomial α c) = c * y α := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · rw [rieszFunctional_apply, support_monomial, ite_eq_right_iff.mpr (fun h ↦ (hc h).elim),
      Finset.sum_singleton, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

@[grind =] theorem rieszFunctional_X (y : (σ →₀ ℕ) → ℝ) (i : σ) :
    rieszFunctional y (X i) = y (Finsupp.single i 1) := by rw [X, rieszFunctional_monomial, one_mul]

/-- The moment sequence `α ↦ ∫ x in S, α.prod (fun i k ↦ x i ^ k) ∂μ` of `μ` on `S ⊆ σ → ℝ`. -/
noncomputable def momentSeq [MeasurableSpace (σ → ℝ)] (μ : MeasureTheory.Measure (σ → ℝ))
    (S : Set (σ → ℝ)) (α : σ →₀ ℕ) : ℝ := ∫ x in S, α.prod (fun i k ↦ x i ^ k) ∂μ

@[simp, grind =] theorem momentSeq_apply [MeasurableSpace (σ → ℝ)]
    (μ : MeasureTheory.Measure (σ → ℝ)) (S : Set (σ → ℝ)) (α : σ →₀ ℕ) :
    momentSeq μ S α = ∫ x in S, α.prod (fun i k ↦ x i ^ k) ∂μ := rfl

/-- The Riesz functional `p ↦ ∫ x in S, eval x p ∂μ` on compact `S ⊆ σ → ℝ` with `μ S ≠ ⊤`. -/
noncomputable def setIntegralRieszFunctional [MeasurableSpace (σ → ℝ)] [BorelSpace (σ → ℝ)]
    (μ : MeasureTheory.Measure (σ → ℝ)) {S : Set (σ → ℝ)} (hS : IsCompact S)
    (hS_fin : μ S ≠ ⊤) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x in S, eval x p ∂μ
  map_add' p q := by
    simp_rw [map_add]
    exact MeasureTheory.integral_add
      ((continuous_eval p).continuousOn.integrableOn_of_subset_isCompact hS
        hS.isClosed.measurableSet Subset.rfl hS_fin)
      ((continuous_eval q).continuousOn.integrableOn_of_subset_isCompact hS
        hS.isClosed.measurableSet Subset.rfl hS_fin)
  map_smul' c p := by
    simp_rw [smul_eq_C_mul, map_mul, eval_C, RingHom.id_apply]
    exact MeasureTheory.integral_const_mul c _

@[simp, grind =] theorem setIntegralRieszFunctional_apply [MeasurableSpace (σ → ℝ)]
    [BorelSpace (σ → ℝ)] (μ : MeasureTheory.Measure (σ → ℝ)) {S : Set (σ → ℝ)}
    (hS : IsCompact S) (hS_fin : μ S ≠ ⊤) (p : MvPolynomial σ ℝ) :
    setIntegralRieszFunctional μ hS hS_fin p = ∫ x in S, eval x p ∂μ := rfl

/-- `rieszFunctional (momentSeq μ S) p = ∫ x in S, eval x p ∂μ` on compact `S`. -/
theorem rieszFunctional_momentSeq_eq_setIntegral [MeasurableSpace (σ → ℝ)] [BorelSpace (σ → ℝ)]
    (μ : MeasureTheory.Measure (σ → ℝ)) {S : Set (σ → ℝ)} (hS : IsCompact S) (hS_fin : μ S ≠ ⊤)
    (p : MvPolynomial σ ℝ) : rieszFunctional (momentSeq μ S) p = ∫ x in S, eval x p ∂μ := by
  rw [← setIntegralRieszFunctional_apply μ hS hS_fin p]
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [rieszFunctional_monomial, setIntegralRieszFunctional_apply, momentSeq_apply]
    simp_rw [eval_monomial]; exact (MeasureTheory.integral_const_mul c _).symm
  | add p q hp hq => rw [map_add, map_add, hp, hq]
end RieszAndMoments

/-! ### Degree-Bounded Sums of Squares and Truncated Quadratic Modules -/

section TruncatedQuadraticModule
variable {σ J : Type*}
/-- Sum of squares of degree at most `d`: `p = ∑ i : Fin m, (q i) ^ 2` with `2 * deg(q i) ≤ d`. -/
def IsSumOfSquaresOfDegree (d : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (m : ℕ) (q : Fin m → MvPolynomial σ ℝ), (∀ i, 2 * (q i).totalDegree ≤ d) ∧ p = ∑ i, q i ^ 2

theorem isSumOfSquaresOfDegree_def (d : ℕ) (p : MvPolynomial σ ℝ) :
    IsSumOfSquaresOfDegree d p =
      (∃ (m : ℕ) (q : Fin m → MvPolynomial σ ℝ),
        (∀ i, 2 * (q i).totalDegree ≤ d) ∧ p = ∑ i, q i ^ 2) := rfl

@[simp, grind =] theorem isSumOfSquaresOfDegree_iff {d : ℕ} {p : MvPolynomial σ ℝ} :
    IsSumOfSquaresOfDegree d p ↔ ∃ (m : ℕ) (q : Fin m → MvPolynomial σ ℝ),
      (∀ i, 2 * (q i).totalDegree ≤ d) ∧ p = ∑ i, q i ^ 2 := Iff.rfl

theorem isSumOfSquaresOfDegree_zero (d : ℕ) : IsSumOfSquaresOfDegree d (0 : MvPolynomial σ ℝ) :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

theorem isSumOfSquaresOfDegree_sq {d : ℕ} {q : MvPolynomial σ ℝ} (hq : 2 * q.totalDegree ≤ d) :
    IsSumOfSquaresOfDegree d (q ^ 2) := ⟨1, fun _ ↦ q, fun _ ↦ hq, by simp⟩

theorem IsSumOfSquaresOfDegree.add {d : ℕ} {p₁ p₂ : MvPolynomial σ ℝ}
    (h₁ : IsSumOfSquaresOfDegree d p₁) (h₂ : IsSumOfSquaresOfDegree d p₂) :
    IsSumOfSquaresOfDegree d (p₁ + p₂) := by
  obtain ⟨m₁, q₁, hq₁, rfl⟩ := h₁; obtain ⟨m₂, q₂, hq₂, rfl⟩ := h₂
  refine ⟨m₁ + m₂, Fin.append q₁ q₂, Fin.addCases
    (fun j ↦ by simpa [Fin.append_left] using hq₁ j)
    (fun j ↦ by simpa [Fin.append_right] using hq₂ j), ?_⟩
  rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

theorem IsSumOfSquaresOfDegree.C_mul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ}
    (hp : IsSumOfSquaresOfDegree d p) : IsSumOfSquaresOfDegree d (C c * p) := by
  obtain ⟨m, q, hq, rfl⟩ := hp
  refine ⟨m, fun i ↦ C (Real.sqrt c) * q i, fun i ↦
    (Nat.mul_le_mul_left 2 ((totalDegree_mul _ _).trans (by simp))).trans (hq i), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, ← map_pow, Real.sq_sqrt hc]

theorem IsSumOfSquaresOfDegree.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {p : MvPolynomial σ ℝ}
    (hp : IsSumOfSquaresOfDegree d₁ p) : IsSumOfSquaresOfDegree d₂ p :=
  let ⟨m, q, hq, h⟩ := hp; ⟨m, q, fun i ↦ (hq i).trans hd, h⟩

theorem IsSumOfSquaresOfDegree.totalDegree_le {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsSumOfSquaresOfDegree d p) : p.totalDegree ≤ d :=
  let ⟨_, _, hq, h⟩ := hp
  h ▸ (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ (totalDegree_pow _ 2).trans (hq i))

theorem IsSumOfSquaresOfDegree.mem_sumSq {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsSumOfSquaresOfDegree d p) : p ∈ AddSubmonoid.sumSq (MvPolynomial σ ℝ) :=
  let ⟨_, q, _, h⟩ := hp; h ▸ AddSubmonoid.mem_sumSq.mpr (IsSumSq.sum_sq Finset.univ q)

theorem IsSumOfSquaresOfDegree.eval_nonneg {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsSumOfSquaresOfDegree d p) (x : σ → ℝ) : 0 ≤ eval x p :=
  isSumSq_eval_nonneg (AddSubmonoid.mem_sumSq.mp hp.mem_sumSq) x

/-- Membership in the degree-`d` truncated quadratic module generated by `g`. -/
def MemTruncatedQuadraticModule [Fintype J] (d : ℕ) (g : J → MvPolynomial σ ℝ)
    (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (s₀ : MvPolynomial σ ℝ) (s : J → MvPolynomial σ ℝ), IsSumOfSquaresOfDegree d s₀ ∧
    (∀ j, ∃ (m : ℕ) (q : Fin m → MvPolynomial σ ℝ),
      (∀ i, 2 * (q i).totalDegree + (g j).totalDegree ≤ d) ∧ s j = ∑ i, q i ^ 2) ∧
    p = s₀ + ∑ j, s j * g j

theorem memTruncatedQuadraticModule_def [Fintype J] (d : ℕ) (g : J → MvPolynomial σ ℝ)
    (p : MvPolynomial σ ℝ) : MemTruncatedQuadraticModule d g p =
      (∃ (s₀ : MvPolynomial σ ℝ) (s : J → MvPolynomial σ ℝ), IsSumOfSquaresOfDegree d s₀ ∧
        (∀ j, ∃ (m : ℕ) (q : Fin m → MvPolynomial σ ℝ),
          (∀ i, 2 * (q i).totalDegree + (g j).totalDegree ≤ d) ∧ s j = ∑ i, q i ^ 2) ∧
        p = s₀ + ∑ j, s j * g j) := rfl

@[simp, grind =] theorem memTruncatedQuadraticModule_iff [Fintype J] {d : ℕ}
    {g : J → MvPolynomial σ ℝ} {p : MvPolynomial σ ℝ} :
    MemTruncatedQuadraticModule d g p ↔
      ∃ (s₀ : MvPolynomial σ ℝ) (s : J → MvPolynomial σ ℝ), IsSumOfSquaresOfDegree d s₀ ∧
        (∀ j, ∃ (m : ℕ) (q : Fin m → MvPolynomial σ ℝ),
          (∀ i, 2 * (q i).totalDegree + (g j).totalDegree ≤ d) ∧ s j = ∑ i, q i ^ 2) ∧
        p = s₀ + ∑ j, s j * g j := Iff.rfl

theorem memTruncatedQuadraticModule_zero [Fintype J] (d : ℕ) (g : J → MvPolynomial σ ℝ) :
    MemTruncatedQuadraticModule d g 0 :=
  ⟨0, fun _ ↦ 0, isSumOfSquaresOfDegree_zero d,
    fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp⟩

theorem memTruncatedQuadraticModule_one [Fintype J] (d : ℕ) (g : J → MvPolynomial σ ℝ) :
    MemTruncatedQuadraticModule d g 1 :=
  ⟨1, fun _ ↦ 0, ⟨1, fun _ ↦ 1, fun _ ↦ by simp, by simp⟩,
    fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp⟩

theorem MemTruncatedQuadraticModule.mono [Fintype J] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {g : J → MvPolynomial σ ℝ} {p : MvPolynomial σ ℝ}
    (hp : MemTruncatedQuadraticModule d₁ g p) : MemTruncatedQuadraticModule d₂ g p :=
  let ⟨s₀, s, hs₀, hs, h⟩ := hp
  ⟨s₀, s, hs₀.mono hd, fun j ↦ let ⟨m, q, hq, hsj⟩ := hs j; ⟨m, q, fun i ↦ (hq i).trans hd, hsj⟩,
    h⟩

/-- Every element of `MemTruncatedQuadraticModule d g` lies in `quadraticModuleClosure`. -/
theorem MemTruncatedQuadraticModule.mem_quadraticModuleClosure [Fintype J] {d : ℕ}
    {g : J → MvPolynomial σ ℝ} {p : MvPolynomial σ ℝ}
    (hp : MemTruncatedQuadraticModule d g p) :
    p ∈ AddSubmonoid.quadraticModuleClosure (Set.range g) := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hp
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range g)
  refine AddSubmonoid.add_mem _ (hqm.sumSq_le hs₀.mem_sumSq) (sum_mem fun j _ ↦ ?_)
  obtain ⟨_, q, _, hsj⟩ := hs j; rw [hsj]
  exact hqm.isSumSq_mul_mem (IsSumSq.sum_sq Finset.univ q)
    (AddSubmonoid.subset_quadraticModuleClosure _ ⟨j, rfl⟩)

/-- Every element of `MemTruncatedQuadraticModule d g` is nonnegative on `basicClosedSet`. -/
theorem MemTruncatedQuadraticModule.eval_nonneg_of_mem_basicClosedSet [Fintype J] {d : ℕ}
    {g : J → MvPolynomial σ ℝ} {p : MvPolynomial σ ℝ}
    (hp : MemTruncatedQuadraticModule d g p) {x : σ → ℝ}
    (hx : x ∈ basicClosedSet (Set.range g)) : 0 ≤ eval x p :=
  ((basicClosedSet_quadraticModuleClosure (Set.range g)).symm ▸ hx) p hp.mem_quadraticModuleClosure

/-- Non-vacuity and non-tautology witnesses for SOS and truncated quadratic modules. -/
theorem exists_nontrivial_and_not_sos_and_truncated_qm :
    (∃ (_ : Nontrivial (MvPolynomial (Fin 1) ℝ)) (p : MvPolynomial (Fin 1) ℝ),
      p ≠ 0 ∧ IsSumOfSquaresOfDegree 2 p ∧
      MemTruncatedQuadraticModule 2 (fun _ : Fin 1 ↦ (1 : MvPolynomial (Fin 1) ℝ)) p) ∧
    (∃ (_ : Nontrivial (MvPolynomial (Fin 1) ℝ)) (p : MvPolynomial (Fin 1) ℝ),
      ¬ IsSumOfSquaresOfDegree 2 p ∧
      ¬ MemTruncatedQuadraticModule 2 (fun _ : Fin 1 ↦ (1 : MvPolynomial (Fin 1) ℝ)) p) :=
  ⟨⟨inferInstance, X 0 ^ 2, pow_ne_zero 2 (X_ne_zero 0), isSumOfSquaresOfDegree_sq (by simp),
      ⟨X 0 ^ 2, fun _ ↦ 0, isSumOfSquaresOfDegree_sq (by simp),
        fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp⟩⟩,
    ⟨inferInstance, -1,
      fun h ↦ by have h0 := h.eval_nonneg 0; simp at h0; linarith,
      fun h ↦ by
        have h0 := h.eval_nonneg_of_mem_basicClosedSet (x := 0) (by simp); simp at h0; linarith⟩⟩

/-- Putinar truncation bridge from Archimedean positivity to `MemTruncatedQuadraticModule`. -/
theorem exists_memTruncatedQuadraticModule_of_forall_eval_pos [Finite σ] [Fintype J]
    {g : J → MvPolynomial σ ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule)
    {p : MvPolynomial σ ℝ} (hp : ∀ x ∈ basicClosedSet (Set.range g), 0 < eval x p) :
    ∃ d : ℕ, MemTruncatedQuadraticModule d g p := by
  classical
  have hmem : p ∈ AddSubmonoid.quadraticModuleClosure (Set.range g) :=
    mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch fun x hx ↦
      hp x ((basicClosedSet_quadraticModuleClosure (Set.range g)) ▸ hx)
  rw [AddSubmonoid.quadraticModuleClosure_def] at hmem; clear hp
  induction hmem using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | ⟨a, _, ⟨j₀, rfl⟩, rfl⟩
    · exact ⟨2 * a.totalDegree, a ^ 2, fun _ ↦ 0, isSumOfSquaresOfDegree_sq le_rfl,
        fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp⟩
    · refine ⟨2 * a.totalDegree + (g j₀).totalDegree, 0,
        fun j ↦ if j = j₀ then a ^ 2 else 0, isSumOfSquaresOfDegree_zero _, fun j ↦ ?_, by simp⟩
      by_cases hj : j = j₀
      · subst hj; exact ⟨1, fun _ ↦ a, fun _ ↦ le_rfl, by simp⟩
      · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp [hj]⟩
  | zero => exact ⟨0, memTruncatedQuadraticModule_zero 0 g⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨d₁, s₀₁, s₁, hs₀₁, hs₁, rfl⟩ := ihx; obtain ⟨d₂, s₀₂, s₂, hs₀₂, hs₂, rfl⟩ := ihy
    refine ⟨max d₁ d₂, s₀₁ + s₀₂, fun j ↦ s₁ j + s₂ j,
      (hs₀₁.mono (le_max_left _ _)).add (hs₀₂.mono (le_max_right _ _)), fun j ↦ ?_,
      by simp only [add_mul, Finset.sum_add_distrib]; abel⟩
    obtain ⟨m₁, q₁, hq₁, hs₁j⟩ := hs₁ j; obtain ⟨m₂, q₂, hq₂, hs₂j⟩ := hs₂ j
    refine ⟨m₁ + m₂, Fin.append q₁ q₂, Fin.addCases
      (fun a ↦ by simpa [Fin.append_left] using (hq₁ a).trans (le_max_left d₁ d₂))
      (fun a ↦ by simpa [Fin.append_right] using (hq₂ a).trans (le_max_right d₁ d₂)), ?_⟩
    dsimp only; rw [hs₁j, hs₂j, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
end TruncatedQuadraticModule

/-! ### Moment & Localizing PSD Predicates and Moment–SOS Volume Hierarchy -/

section MomentSOSHierarchy
variable {σ J : Type*}
/-- Degree-`2k` moment PSD condition: `0 ≤ L (q ^ 2)` for all `q` with `q.totalDegree ≤ k`. -/
def IsMomentPSD (k : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ k → 0 ≤ L (q ^ 2)

theorem isMomentPSD_def (k : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    IsMomentPSD k L = (∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ k → 0 ≤ L (q ^ 2)) := rfl

@[simp, grind =] theorem isMomentPSD_iff {k : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    IsMomentPSD k L ↔ ∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ k → 0 ≤ L (q ^ 2) := Iff.rfl

/-- Degree-`2k` localizing PSD condition: `0 ≤ L (q ^ 2 * g)` for `2 * deg q + deg g ≤ 2 * k`. -/
def IsLocalizingPSD (k : ℕ) (g : MvPolynomial σ ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∀ q : MvPolynomial σ ℝ, 2 * q.totalDegree + g.totalDegree ≤ 2 * k → 0 ≤ L (q ^ 2 * g)

theorem isLocalizingPSD_def (k : ℕ) (g : MvPolynomial σ ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    IsLocalizingPSD k g L =
      (∀ q : MvPolynomial σ ℝ, 2 * q.totalDegree + g.totalDegree ≤ 2 * k → 0 ≤ L (q ^ 2 * g)) :=
  rfl

@[simp, grind =] theorem isLocalizingPSD_iff {k : ℕ} {g : MvPolynomial σ ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} : IsLocalizingPSD k g L ↔
      ∀ q : MvPolynomial σ ℝ, 2 * q.totalDegree + g.totalDegree ≤ 2 * k → 0 ≤ L (q ^ 2 * g) :=
  Iff.rfl

/-- Positivity pairing between moment/localizing PSD functionals and truncated quadratic modules. -/
theorem nonneg_of_memTruncatedQuadraticModule [Fintype J] {k : ℕ} {g : J → MvPolynomial σ ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hM : IsMomentPSD k L)
    (hLoc : ∀ j : J, IsLocalizingPSD k (g j) L) {p : MvPolynomial σ ℝ}
    (hp : MemTruncatedQuadraticModule (2 * k) g p) : 0 ≤ L p := by
  obtain ⟨s₀, s, ⟨m₀, q₀, hq₀, rfl⟩, hs, rfl⟩ := hp
  rw [map_add, map_sum, map_sum]
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ hM (q₀ i) (by have := hq₀ i; omega))
    (Finset.sum_nonneg fun j _ ↦ ?_)
  obtain ⟨_, q, hq, hsj⟩ := hs j
  rw [hsj, Finset.sum_mul, map_sum]; exact Finset.sum_nonneg fun i _ ↦ hLoc j (q i) (hq i)

/-- Degree-`2k` Putinar SOS dual feasibility for `w` with respect to generators `g` and `gB`. -/
def IsDegree2kSOSDualFeasible [Fintype J] {I : Type*} [Fintype I] (k : ℕ)
    (g : J → MvPolynomial σ ℝ) (gB : I → MvPolynomial σ ℝ) (w : MvPolynomial σ ℝ) : Prop :=
  w.totalDegree ≤ 2 * k ∧
    MemTruncatedQuadraticModule (2 * k) g (w - 1) ∧ MemTruncatedQuadraticModule (2 * k) gB w

theorem isDegree2kSOSDualFeasible_def [Fintype J] {I : Type*} [Fintype I] (k : ℕ)
    (g : J → MvPolynomial σ ℝ) (gB : I → MvPolynomial σ ℝ) (w : MvPolynomial σ ℝ) :
    IsDegree2kSOSDualFeasible k g gB w = (w.totalDegree ≤ 2 * k ∧
      MemTruncatedQuadraticModule (2 * k) g (w - 1) ∧ MemTruncatedQuadraticModule (2 * k) gB w) :=
  rfl

@[simp, grind =] theorem isDegree2kSOSDualFeasible_iff [Fintype J] {I : Type*} [Fintype I]
    {k : ℕ} {g : J → MvPolynomial σ ℝ} {gB : I → MvPolynomial σ ℝ} {w : MvPolynomial σ ℝ} :
    IsDegree2kSOSDualFeasible k g gB w ↔ w.totalDegree ≤ 2 * k ∧
      MemTruncatedQuadraticModule (2 * k) g (w - 1) ∧ MemTruncatedQuadraticModule (2 * k) gB w :=
  Iff.rfl

theorem isDegree2kSOSDualFeasible_one [Fintype J] {I : Type*} [Fintype I] (k : ℕ)
    (g : J → MvPolynomial σ ℝ) (gB : I → MvPolynomial σ ℝ) :
    IsDegree2kSOSDualFeasible k g gB 1 :=
  ⟨by simp, by simpa using memTruncatedQuadraticModule_zero (2 * k) g,
    memTruncatedQuadraticModule_one (2 * k) gB⟩

theorem IsDegree2kSOSDualFeasible.mono [Fintype J] {I : Type*} [Fintype I] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {g : J → MvPolynomial σ ℝ} {gB : I → MvPolynomial σ ℝ}
    {w : MvPolynomial σ ℝ} (hw : IsDegree2kSOSDualFeasible k₁ g gB w) :
    IsDegree2kSOSDualFeasible k₂ g gB w :=
  ⟨hw.1.trans (by omega), hw.2.1.mono (by omega), hw.2.2.mono (by omega)⟩

/-- Degree-`2k` Moment SDP primal feasibility for `(Lμ, Lμ_hat)` with respect to `LB`. -/
def IsDegree2kMomentPrimalFeasible {I : Type*} (k : ℕ) (g : J → MvPolynomial σ ℝ)
    (gB : I → MvPolynomial σ ℝ) (LB Lμ Lμ_hat : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  IsMomentPSD k Lμ ∧ (∀ j, IsLocalizingPSD k (g j) Lμ) ∧
    IsMomentPSD k Lμ_hat ∧ (∀ i, IsLocalizingPSD k (gB i) Lμ_hat) ∧
    (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * k → Lμ p + Lμ_hat p = LB p)

theorem isDegree2kMomentPrimalFeasible_def {I : Type*} (k : ℕ) (g : J → MvPolynomial σ ℝ)
    (gB : I → MvPolynomial σ ℝ) (LB Lμ Lμ_hat : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    IsDegree2kMomentPrimalFeasible k g gB LB Lμ Lμ_hat =
      (IsMomentPSD k Lμ ∧ (∀ j, IsLocalizingPSD k (g j) Lμ) ∧
        IsMomentPSD k Lμ_hat ∧ (∀ i, IsLocalizingPSD k (gB i) Lμ_hat) ∧
        (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * k → Lμ p + Lμ_hat p = LB p)) := rfl

@[simp, grind =] theorem isDegree2kMomentPrimalFeasible_iff {I : Type*} {k : ℕ}
    {g : J → MvPolynomial σ ℝ} {gB : I → MvPolynomial σ ℝ}
    {LB Lμ Lμ_hat : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    IsDegree2kMomentPrimalFeasible k g gB LB Lμ Lμ_hat ↔
      IsMomentPSD k Lμ ∧ (∀ j, IsLocalizingPSD k (g j) Lμ) ∧
        IsMomentPSD k Lμ_hat ∧ (∀ i, IsLocalizingPSD k (gB i) Lμ_hat) ∧
        (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * k → Lμ p + Lμ_hat p = LB p) := Iff.rfl

/-- Non-vacuity and non-tautology witnesses for Moment–SOS feasibility predicates. -/
theorem exists_nontrivial_and_not_moment_sos_feasible :
    (∃ (_ : Nontrivial (MvPolynomial (Fin 1) ℝ)) (w : MvPolynomial (Fin 1) ℝ),
      IsDegree2kSOSDualFeasible 1 (fun _ : Fin 1 ↦ (1 : MvPolynomial (Fin 1) ℝ))
        (fun _ : Fin 1 ↦ 1) w) ∧
    (∃ (_ : Nontrivial (MvPolynomial (Fin 1) ℝ)) (w : MvPolynomial (Fin 1) ℝ),
      ¬ IsDegree2kSOSDualFeasible 1 (fun _ : Fin 1 ↦ (1 : MvPolynomial (Fin 1) ℝ))
        (fun _ : Fin 1 ↦ 1) w) ∧
    (∃ (_ : Nontrivial (MvPolynomial (Fin 1) ℝ)) (L : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ),
      L ≠ 0 ∧ IsDegree2kMomentPrimalFeasible 1 (fun _ : Fin 1 ↦ (1 : MvPolynomial (Fin 1) ℝ))
        (fun _ : Fin 1 ↦ 1) L L 0) ∧
    (∃ (_ : Nontrivial (MvPolynomial (Fin 1) ℝ)) (L : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ),
      ¬ IsMomentPSD 1 (-L) ∧ ¬ IsLocalizingPSD 1 1 (-L)) := by
  let ev0 : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ := (aeval (0 : Fin 1 → ℝ)).toLinearMap
  refine ⟨⟨inferInstance, 1, isDegree2kSOSDualFeasible_one 1 _ _⟩,
    ⟨inferInstance, 0, fun h ↦ by
      have h0 := h.2.1.eval_nonneg_of_mem_basicClosedSet (x := 0) (by simp); simp at h0; linarith⟩,
    ⟨inferInstance, ev0, fun h0 ↦ by have h1 : ev0 1 = 0 := by simp [h0]
                                     simp [ev0] at h1,
      fun q _ ↦ by simp [ev0, sq_nonneg], fun _ q _ ↦ by simp [ev0, sq_nonneg],
      fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩,
    ⟨inferInstance, ev0, fun h ↦ by have h1 := h 1 (by simp); simp [ev0] at h1; linarith,
      fun h ↦ by have h1 := h 1 (by simp); simp [ev0] at h1; linarith⟩⟩

/-- Weak Moment–SOS inequality for feasible pairs: `Lμ 1 ≤ LB w`. -/
theorem momentPrimal_le_sosDual [Fintype J] {I : Type*} [Fintype I] {k : ℕ}
    {g : J → MvPolynomial σ ℝ} {gB : I → MvPolynomial σ ℝ}
    {LB Lμ Lμ_hat : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {w : MvPolynomial σ ℝ}
    (hMom : IsDegree2kMomentPrimalFeasible k g gB LB Lμ Lμ_hat)
    (hSOS : IsDegree2kSOSDualFeasible k g gB w) : Lμ 1 ≤ LB w := by
  have h1 : 0 ≤ Lμ (w - 1) := nonneg_of_memTruncatedQuadraticModule hMom.1 hMom.2.1 hSOS.2.1
  rw [map_sub] at h1
  have h2 : 0 ≤ Lμ_hat w := nonneg_of_memTruncatedQuadraticModule hMom.2.2.1 hMom.2.2.2.1 hSOS.2.2
  linarith [hMom.2.2.2.2 w hSOS.1]

/-- Optimal value `d_k^\star` of the degree-`2k` Putinar SOS dual relaxation. -/
noncomputable def sosDualVolumeOptValue [Fintype J] {I : Type*} [Fintype I] (k : ℕ)
    (g : J → MvPolynomial σ ℝ) (gB : I → MvPolynomial σ ℝ) (LB : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : ℝ :=
  sInf {r : ℝ | ∃ w : MvPolynomial σ ℝ, IsDegree2kSOSDualFeasible k g gB w ∧ r = LB w}

theorem sosDualVolumeOptValue_def [Fintype J] {I : Type*} [Fintype I] (k : ℕ)
    (g : J → MvPolynomial σ ℝ) (gB : I → MvPolynomial σ ℝ) (LB : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    sosDualVolumeOptValue k g gB LB =
      sInf {r : ℝ | ∃ w : MvPolynomial σ ℝ, IsDegree2kSOSDualFeasible k g gB w ∧ r = LB w} := rfl

/-- Optimal value `p_k^\star` of the degree-`2k` Moment SDP primal relaxation. -/
noncomputable def momentPrimalVolumeOptValue {I : Type*} (k : ℕ) (g : J → MvPolynomial σ ℝ)
    (gB : I → MvPolynomial σ ℝ) (LB : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : ℝ :=
  sSup {r : ℝ | ∃ Lμ Lμ_hat : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
    IsDegree2kMomentPrimalFeasible k g gB LB Lμ Lμ_hat ∧ r = Lμ 1}

theorem momentPrimalVolumeOptValue_def {I : Type*} (k : ℕ) (g : J → MvPolynomial σ ℝ)
    (gB : I → MvPolynomial σ ℝ) (LB : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    momentPrimalVolumeOptValue k g gB LB =
      sSup {r : ℝ | ∃ Lμ Lμ_hat : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
        IsDegree2kMomentPrimalFeasible k g gB LB Lμ Lμ_hat ∧ r = Lμ 1} := rfl

/-- Degree monotonicity of the SOS dual hierarchy: `d_{k₂}^\star ≤ d_{k₁}^\star` for `k₁ ≤ k₂`. -/
theorem sosDualVolumeOptValue_anti [Fintype J] {I : Type*} [Fintype I] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {g : J → MvPolynomial σ ℝ} {gB : I → MvPolynomial σ ℝ} {LB : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hbdd : BddBelow {r : ℝ | ∃ w, IsDegree2kSOSDualFeasible k₂ g gB w ∧ r = LB w}) :
    sosDualVolumeOptValue k₂ g gB LB ≤ sosDualVolumeOptValue k₁ g gB LB :=
  csInf_le_csInf hbdd ⟨LB 1, 1, isDegree2kSOSDualFeasible_one k₁ g gB, rfl⟩
    fun _ ⟨w, hw, hr⟩ ↦ ⟨w, hw.mono hk, hr⟩

/-- Weak Moment–SOS duality: `p_k^\star ≤ d_k^\star` when primal feasible. -/
theorem momentPrimalVolumeOptValue_le_sosDualVolumeOptValue [Fintype J] {I : Type*} [Fintype I]
    {k : ℕ} {g : J → MvPolynomial σ ℝ} {gB : I → MvPolynomial σ ℝ}
    {LB : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hne : ∃ Lμ Lμ_hat, IsDegree2kMomentPrimalFeasible k g gB LB Lμ Lμ_hat) :
    momentPrimalVolumeOptValue k g gB LB ≤ sosDualVolumeOptValue k g gB LB :=
  let ⟨Lμ₀, Lμ_hat₀, h₀⟩ := hne
  csSup_le ⟨Lμ₀ 1, Lμ₀, Lμ_hat₀, h₀, rfl⟩ fun _ ⟨_, _, hMom, hr⟩ ↦
    hr ▸ le_csInf ⟨LB 1, 1, isDegree2kSOSDualFeasible_one k g gB, rfl⟩
      fun _ ⟨_, hSOS, hs⟩ ↦ hs ▸ momentPrimal_le_sosDual hMom hSOS

/-- Convergence of the Putinar SOS dual volume hierarchy under Archimedean quadratic modules. -/
theorem tendsto_sosDualVolumeOptValue [Fintype J] {I : Type*} [Fintype I] {n : ℕ}
    {vol : MeasureTheory.Measure (Fin n → ℝ)} {g : J → MvPolynomial (Fin n) ℝ}
    {gB : I → MvPolynomial (Fin n) ℝ}
    (hArchK : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule)
    (hArchB : (AddSubmonoid.quadraticModuleClosure (Set.range gB)).IsArchimedeanQuadraticModule)
    (hKB : basicClosedSet (Set.range g) ⊆ basicClosedSet (Set.range gB))
    (hB_fin : vol (basicClosedSet (Set.range gB)) ≠ ⊤) :
    let hB_comp : IsCompact (basicClosedSet (Set.range gB)) := by
      rw [← basicClosedSet_quadraticModuleClosure (Set.range gB)]
      exact hArchB.isCompact_basicClosedSet
    Tendsto (fun k : ℕ ↦
      sosDualVolumeOptValue k g gB (setIntegralRieszFunctional vol hB_comp hB_fin))
      atTop (nhds (vol.real (basicClosedSet (Set.range g)))) := by
  intro hB_comp
  let K := basicClosedSet (Set.range g); let B := basicClosedSet (Set.range gB)
  have hK_cl : IsClosed K := isClosed_basicClosedSet (Set.range g)
  have hB_cl : IsClosed B := isClosed_basicClosedSet (Set.range gB)
  let LB := setIntegralRieszFunctional vol hB_comp hB_fin
  have hlow (k : ℕ) : vol.real K ≤ sosDualVolumeOptValue k g gB LB :=
    le_csInf ⟨LB 1, 1, isDegree2kSOSDualFeasible_one k g gB, rfl⟩ fun _ ⟨w, hw, hr⟩ ↦ by
      rw [hr, setIntegralRieszFunctional_apply]
      refine MeasureTheory.measureReal_le_setIntegral_of_isDualVolumeFeasible
        hK_cl.measurableSet hB_cl.measurableSet hKB hB_fin
        ⟨(continuous_eval w).continuousOn, fun _ hx ↦ hw.2.2.eval_nonneg_of_mem_basicClosedSet hx,
          fun _ hx ↦ by
            simpa [map_sub, map_one, sub_nonneg] using hw.2.1.eval_nonneg_of_mem_basicClosedSet hx⟩
        ((continuous_eval w).continuousOn.integrableOn_of_subset_isCompact hB_comp
          hB_cl.measurableSet Subset.rfl hB_fin)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨w, hwB, hwK, hw_int⟩ :=
    MeasureTheory.exists_strict_poly_dual_approx_pi (vol := vol) hK_cl hB_comp hKB hB_fin hε
  obtain ⟨dK, hdK⟩ := exists_memTruncatedQuadraticModule_of_forall_eval_pos (p := w - 1) hArchK
    fun x hx ↦ by simp only [map_sub, map_one, sub_pos]; exact hwK x hx
  obtain ⟨dB, hdB⟩ := exists_memTruncatedQuadraticModule_of_forall_eval_pos hArchB hwB
  let k₀ : ℕ := max w.totalDegree (max dK dB)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hup : sosDualVolumeOptValue k g gB LB ≤ LB w :=
    csInf_le ⟨0, fun _ ⟨_, hu, hr⟩ ↦ by
      rw [hr, setIntegralRieszFunctional_apply]
      exact MeasureTheory.setIntegral_nonneg hB_cl.measurableSet fun _ hx ↦
        hu.2.2.eval_nonneg_of_mem_basicClosedSet hx⟩
      ⟨w, ⟨by have : w.totalDegree ≤ k₀ := le_max_left _ _; omega,
        hdK.mono (by have : dK ≤ k₀ := (le_max_left _ _).trans (le_max_right _ _); omega),
        hdB.mono (by have : dB ≤ k₀ := (le_max_right _ _).trans (le_max_right _ _); omega)⟩, rfl⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hlow k))]
  rw [setIntegralRieszFunctional_apply] at hup; linarith
end MomentSOSHierarchy

end MvPolynomial
