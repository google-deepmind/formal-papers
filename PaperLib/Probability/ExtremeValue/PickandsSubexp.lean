module

public import PaperLib.Probability.ExtremeValue.PickandsConstant
public import PaperLib.Probability.ExtremeValue.PickandsGridWindow
public import PaperLib.Probability.ExtremeValue.StationaryGaussian
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.ExtremeValue.PickandsDoubleSum
import PaperLib.Probability.ExtremeValue.PickandsShortInterval
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sub-Exponential Pickands–Piterbarg Extreme-Value Asymptotics

Establishes the Pickands–Piterbarg extreme-value asymptotic formula, the universal Pickands–
Piterbarg upper bound, and the sub-exponential variable-interval Pickands–Piterbarg asymptotic
theorem (both on the full interval `[0, t]` and on a finite dyadic grid) for centered stationary
Gaussian processes under standard Lean axioms:

* `ProbabilityTheory.pickandsPiterbargRHS`: the Pickands–Piterbarg asymptotic formula
  `(Q ^ (1 / α) * pickandsConst α / √(2π)) * t * (x / v) ^ (2 / α - 1) * exp (-x² / (2 v²))`,
  with positivity (`pickandsPiterbargRHS_pos`), rescaling invariance
  (`pickandsPiterbargRHS_rescale`), and time linearity (`pickandsPiterbargRHS_mul_time`).
* `ProbabilityTheory.pickands_piterbarg_upper_unit`: universal Pickands–Piterbarg upper bound on
  unit-variance processes under local regular variation alone.
* `ProbabilityTheory.pickands_piterbarg_grid_lower_subexp_unit` and
  `ProbabilityTheory.pickands_piterbarg_subexp_unit`: sub-exponential unit-scale Pickands–
  Piterbarg asymptotics (and finite dyadic-grid lower bound) via Bonferroni's inequality,
  short-interval asymptotics, and the Pickands double-sum bounds.
* `ProbabilityTheory.pickands_piterbarg_subexp`: general `(v, Q)` sub-exponential Pickands–
  Piterbarg theorem under `limsup_{t → ∞} ρ(t) < v²`.

## References

* Nikita Karagodin, Mikhail Lifshits, *On the distribution of the last exit time over a slowly
  growing linear boundary for a Gaussian process*, arXiv:2012.03222 (2020) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Real Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Pickands–Piterbarg asymptotic formula -/

section PickandsPiterbargRHS

/-- The Pickands–Piterbarg extreme-value asymptotic function
`(Q ^ (1 / α) * H_α / √(2π)) * t * (x / v) ^ (2 / α - 1) * exp (-x ^ 2 / (2 * v ^ 2))`
for a centered stationary Gaussian process with variance `v ^ 2` and local covariance expansion
`ρ(t) = v ^ 2 * (1 - Q * |t| ^ α + o(|t| ^ α))`. -/
def pickandsPiterbargRHS (v Q α t x : ℝ) : ℝ :=
  (Q ^ (1 / α) * pickandsConst α / Real.sqrt (2 * Real.pi)) *
    t * (x / v) ^ (2 / α - 1) * Real.exp (-(x ^ 2) / (2 * v ^ 2))

/-- Unapplied definitional formula for `ProbabilityTheory.pickandsPiterbargRHS`. -/
theorem pickandsPiterbargRHS_def :
    pickandsPiterbargRHS = fun v Q α t x ↦
      (Q ^ (1 / α) * pickandsConst α / Real.sqrt (2 * Real.pi)) *
        t * (x / v) ^ (2 / α - 1) * Real.exp (-(x ^ 2) / (2 * v ^ 2)) := by rfl

/-- Evaluation formula for `ProbabilityTheory.pickandsPiterbargRHS`. -/
@[simp, grind =]
theorem pickandsPiterbargRHS_apply (v Q α t x : ℝ) :
    pickandsPiterbargRHS v Q α t x =
      (Q ^ (1 / α) * pickandsConst α / Real.sqrt (2 * Real.pi)) *
        t * (x / v) ^ (2 / α - 1) * Real.exp (-(x ^ 2) / (2 * v ^ 2)) := by rfl

/-- Strict positivity of `pickandsPiterbargRHS v Q α t x` for `0 < v`, `0 < Q`, `0 < α ≤ 2`,
`0 < t`, and `0 < x`. -/
theorem pickandsPiterbargRHS_pos {v Q α t x : ℝ} (hv : 0 < v) (hQ : 0 < Q)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ht : 0 < t) (hx : 0 < x) :
    0 < pickandsPiterbargRHS v Q α t x := by
  rw [pickandsPiterbargRHS_apply]
  have hH : 0 < pickandsConst α := zero_lt_pickandsConst hα0 hα2
  have hQpow : 0 < Q ^ (1 / α) := Real.rpow_pos_of_pos hQ _
  have hxv : 0 < (x / v) ^ (2 / α - 1) := Real.rpow_pos_of_pos (div_pos hx hv) _
  positivity

/-- Exact rescaling invariance of `pickandsPiterbargRHS`: reducing variance `v ^ 2` and scale `Q`
to unit parameters `(1, 1)` leaves the asymptotic formula unchanged. -/
theorem pickandsPiterbargRHS_rescale (v Q α t x : ℝ) :
    pickandsPiterbargRHS 1 1 α (Q ^ (1 / α) * t) (x / v) =
      pickandsPiterbargRHS v Q α t x := by
  simp only [pickandsPiterbargRHS_apply, Real.one_rpow, one_mul, div_one, one_pow, mul_one,
    div_pow]
  have hexp : -(x ^ 2 / v ^ 2) / 2 = -(x ^ 2) / (2 * v ^ 2) := by ring
  rw [hexp]; ring

/-- Linearity of `pickandsPiterbargRHS` in the interval length `t`. -/
theorem pickandsPiterbargRHS_mul_time (v Q α c t x : ℝ) :
    pickandsPiterbargRHS v Q α (c * t) x = c * pickandsPiterbargRHS v Q α t x := by
  simp only [pickandsPiterbargRHS_apply]; ring

end PickandsPiterbargRHS

/-! ### Auxiliary analytic, measure-theoretic, and stationarity lemmas -/

section Helpers

private lemma pickandsPiterbargRHS_unit_eq_gaussianPDFReal {α t u : ℝ} (hu : 0 < u) :
    pickandsPiterbargRHS 1 1 α t u =
      pickandsConst α * (t * u ^ (2 / α)) * (gaussianPDFReal 0 1 u / u) := by
  rw [pickandsPiterbargRHS_apply, Real.one_rpow, one_mul, div_one, one_pow, mul_one,
    Real.rpow_sub hu, Real.rpow_one, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  ring

private lemma pickandsPiterbargRHS_unit_eq_gaussianQ_mul {α t u : ℝ} (hu : 0 < u) :
    pickandsConst α * (t * u ^ (2 / α)) * gaussianQ u =
      (u * millsRatio u) * pickandsPiterbargRHS 1 1 α t u := by
  rw [pickandsPiterbargRHS_unit_eq_gaussianPDFReal hu,
    gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  field_simp [hu.ne']

private lemma pickandsConst_mul_gaussianQ_le_rhs {α t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) :
    pickandsConst α * (t * u ^ (2 / α)) * gaussianQ u ≤ pickandsPiterbargRHS 1 1 α t u := by
  rw [pickandsPiterbargRHS_unit_eq_gaussianQ_mul hu]
  have hrhs_nn : 0 ≤ pickandsPiterbargRHS 1 1 α t u := by
    rw [pickandsPiterbargRHS_unit_eq_gaussianPDFReal hu]
    have hH := pickandsConst_nonneg α
    have hpow := Real.rpow_nonneg hu.le (2 / α)
    have hpdf := gaussianPDFReal_nonneg 0 1 u
    positivity
  exact mul_le_of_le_one_left hrhs_nn (mul_millsRatio_lt_one u).le

private lemma measureReal_mono_ae_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) :
    P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

private lemma measureReal_union_add_inter₀_local {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {s t : Set Ω} (ht : NullMeasurableSet t P) :
    P.real (s ∪ t) + P.real (s ∩ t) = P.real s + P.real t := by
  simp only [Measure.real]
  rw [← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
    ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
    measure_union_add_inter₀ s ht]

private lemma bonferroni_range_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : ℕ → Set Ω} (hA : ∀ k, NullMeasurableSet (A k) P) (n : ℕ) :
    (∑ k ∈ Finset.range n, P.real (A k)) -
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico (j + 1) n, P.real (A j ∩ A k) ≤
      P.real (⋃ k ∈ Finset.range n, A k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    set U : Set Ω := ⋃ k ∈ Finset.range m, A k
    have hU_union : (⋃ k ∈ Finset.range (m + 1), A k) = U ∪ A m := by
      ext ω; simp [U, le_iff_eq_or_lt, or_comm]
    have hU_inter : U ∩ A m = ⋃ j ∈ Finset.range m, (A j ∩ A m) := by
      ext ω; simp only [U, mem_inter_iff, mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨⟨i, hi, h1⟩, h2⟩ ↦ ⟨i, hi, h1, h2⟩, fun ⟨i, hi, h1, h2⟩ ↦ ⟨⟨i, hi, h1⟩, h2⟩⟩
    have hadd := measureReal_union_add_inter₀_local (s := U) (hA m)
    have hinter_le : P.real (U ∩ A m) ≤ ∑ j ∈ Finset.range m, P.real (A j ∩ A m) := by
      rw [hU_inter]
      exact measureReal_biUnion_finset_le (Finset.range m) (fun j ↦ A j ∩ A m)
    have hsum2 :
        (∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.Ico (j + 1) (m + 1), P.real (A j ∩ A k)) =
          (∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico (j + 1) m, P.real (A j ∩ A k)) +
            ∑ j ∈ Finset.range m, P.real (A j ∩ A m) := by
      rw [Finset.sum_range_succ, Finset.Ico_self, Finset.sum_empty, add_zero,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj ↦
        Finset.sum_Ico_succ_top (by have := Finset.mem_range.mp hj; omega) _
    rw [Finset.sum_range_succ, hsum2, hU_union]
    linarith

private lemma nullMeasurableSet_le_sSup_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    NullMeasurableSet {ω | u ≤ sSup ((Y · ω) '' Icc a b)} P := by
  let S : Set Ω := ⋂ n : ℕ, ⋃ m : ℕ, ⋃ j : Fin (2 ^ m + 1),
    {ω | u - ((n : ℝ) + 1)⁻¹ < Y (dyadicGridPoint a b m j) ω}
  have hS_meas : NullMeasurableSet S P :=
    NullMeasurableSet.iInter fun n ↦ NullMeasurableSet.iUnion fun m ↦
      NullMeasurableSet.iUnion fun j ↦
        (hY.aemeasurable _).nullMeasurableSet_preimage measurableSet_Ioi
  refine hS_meas.congr (hY.ae_continuous.mono fun ω hω ↦ ?_)
  have hbdd : BddAbove ((Y · ω) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
  have hsup_eq := sSup_image_Icc_eq_iSup_dyadicGridPoint hab hω.continuousOn
  have hbdd_m : BddAbove (range fun m : ℕ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
        Y (dyadicGridPoint a b m j) ω)) := by
    refine ⟨sSup ((Y · ω) '' Icc a b), ?_⟩
    rintro _ ⟨m, rfl⟩
    exact Finset.sup'_le _ _ fun j _ ↦
      le_csSup hbdd ⟨dyadicGridPoint a b m j, dyadicGridPoint_mem_Icc hab m j, rfl⟩
  simp only [S, mem_iInter, mem_iUnion, mem_ofPred_eq]
  constructor
  · intro h
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
    have hinv : ((n : ℝ) + 1)⁻¹ < ε := by
      rw [inv_lt_comm₀ (by positivity) hε]; linarith
    obtain ⟨m, j, hlt⟩ := h n
    have hle : Y (dyadicGridPoint a b m j) ω ≤ sSup ((Y · ω) '' Icc a b) :=
      le_csSup hbdd ⟨dyadicGridPoint a b m j, dyadicGridPoint_mem_Icc hab m j, rfl⟩
    linarith
  · intro hge n
    have hlt : u - ((n : ℝ) + 1)⁻¹ <
        ⨆ m : ℕ, Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
          Y (dyadicGridPoint a b m j) ω) := by
      rw [← hsup_eq]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    obtain ⟨m, hm⟩ := (lt_ciSup_iff hbdd_m).mp hlt
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (2 ^ m + 1) ↦ Y (dyadicGridPoint a b m j) ω)
    exact ⟨m, j, hj ▸ hm⟩

private lemma measureReal_exists_pt_shift_eq {Ω ι : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (h : ℝ) (pt : ι → ℝ) (u : ℝ) :
    P.real {ω | ∃ j : ι, u ≤ Y (pt j + h) ω} = P.real {ω | ∃ j : ι, u ≤ Y (pt j) ω} := by
  have heq := hY.measureReal_exists_sSup_Icc_shift_ge_eq h
    (a := pt) (b := pt) (fun _ ↦ le_rfl) (fun _ ↦ u)
  simpa only [Icc_self, image_singleton, csSup_singleton] using heq

private lemma measureReal_pair_sSup_Icc_shift_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (h : ℝ)
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) (u : ℝ) :
    P.real {ω | u ≤ sSup ((Y · ω) '' Icc (a₁ + h) (b₁ + h)) ∧
                u ≤ sSup ((Y · ω) '' Icc (a₂ + h) (b₂ + h))} =
      P.real {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧ u ≤ sSup ((Y · ω) '' Icc a₂ b₂)} := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let A₁ := {ω | u ≤ sSup ((Y · ω) '' Icc (a₁ + h) (b₁ + h))}
  let A₂ := {ω | u ≤ sSup ((Y · ω) '' Icc (a₂ + h) (b₂ + h))}
  let B₁ := {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁)}
  let B₂ := {ω | u ≤ sSup ((Y · ω) '' Icc a₂ b₂)}
  have h1 : P.real A₁ = P.real B₁ := hY.measureReal_sSup_Icc_shift_eq h hab₁ u
  have h2 : P.real A₂ = P.real B₂ := hY.measureReal_sSup_Icc_shift_eq h hab₂ u
  have hunion : P.real (A₁ ∪ A₂) = P.real (B₁ ∪ B₂) := by
    have he := hY.measureReal_exists_sSup_Icc_shift_ge_eq (ι := Bool) h
      (a := fun b ↦ if b then a₁ else a₂) (b := fun b ↦ if b then b₁ else b₂)
      (fun b ↦ by cases b <;> simpa using ‹_›) (fun _ ↦ u)
    have hA : A₁ ∪ A₂ = {ω | ∃ b : Bool, u ≤ sSup ((Y · ω) ''
        Icc ((if b then a₁ else a₂) + h) ((if b then b₁ else b₂) + h))} := by
      ext ω; simp [A₁, A₂, Bool.exists_bool, or_comm]
    have hB : B₁ ∪ B₂ = {ω | ∃ b : Bool, u ≤ sSup ((Y · ω) ''
        Icc (if b then a₁ else a₂) (if b then b₁ else b₂))} := by
      ext ω; simp [B₁, B₂, Bool.exists_bool, or_comm]
    rw [hA, hB]; exact he
  have haddA := measureReal_union_add_inter₀_local (s := A₁)
    (nullMeasurableSet_le_sSup_Icc hY (by linarith : a₂ + h ≤ b₂ + h) u)
  have haddB := measureReal_union_add_inter₀_local (s := B₁)
    (nullMeasurableSet_le_sSup_Icc hY hab₂ u)
  change P.real (A₁ ∩ A₂) = P.real (B₁ ∩ B₂)
  linarith

private lemma measureReal_adjacent_sSup_Icc_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (u : ℝ) :
    P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ) ∧ u ≤ sSup ((Y · ω) '' Icc Δ (2 * Δ))} =
      2 * P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ)} -
        P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 (2 * Δ))} := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let B₀ := {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ)}
  let B₁ := {ω | u ≤ sSup ((Y · ω) '' Icc Δ (2 * Δ))}
  have hshift : P.real B₁ = P.real B₀ := by
    simpa [B₀, B₁, zero_add, two_mul] using hY.measureReal_sSup_Icc_shift_eq Δ hΔ u
  have hunion : P.real (B₀ ∪ B₁) = P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 (2 * Δ))} := by
    refine measureReal_congr (hY.ae_continuous.mono fun ω hω ↦ ?_)
    have hIcc : Icc 0 (2 * Δ) = Icc 0 Δ ∪ Icc Δ (2 * Δ) :=
      (Icc_union_Icc_eq_Icc hΔ (by linarith)).symm
    have hsup : sSup ((Y · ω) '' Icc 0 (2 * Δ)) =
        sSup ((Y · ω) '' Icc 0 Δ) ⊔ sSup ((Y · ω) '' Icc Δ (2 * Δ)) := by
      rw [hIcc, image_union]
      exact csSup_union
        (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
        ((nonempty_Icc.mpr hΔ).image _)
        (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
        ((nonempty_Icc.mpr (by linarith)).image _)
    simp only [B₀, B₁, mem_union, mem_ofPred_eq, hsup, le_sup_iff]
  have hadd := measureReal_union_add_inter₀_local (s := B₀)
    (nullMeasurableSet_le_sSup_Icc hY (by linarith : Δ ≤ 2 * Δ) u)
  change P.real (B₀ ∩ B₁) = 2 * P.real B₀ - P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 (2 * Δ))}
  linarith

private lemma tendsto_rpow_mul_exp_neg_sq (p : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ u ^ p * Real.exp (-c * u ^ 2)) atTop (𝓝 0) := by
  set k : ℕ := Nat.ceil (max p 0 / 2)
  have hk : p ≤ 2 * (k : ℝ) := by
    have h1 : max p 0 / 2 ≤ (k : ℝ) := Nat.le_ceil _
    linarith [le_max_left p 0]
  have hbase : Tendsto (fun u : ℝ ↦ (c ^ k)⁻¹ * ((c * u ^ 2) ^ k * Real.exp (-(c * u ^ 2))))
      atTop (𝓝 0) := by
    have hcomp : Tendsto (fun u : ℝ ↦ c * u ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop hc
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hcomp).const_mul (c ^ k)⁻¹
  refine squeeze_zero' ?_ ?_ hbase
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact mul_nonneg (Real.rpow_nonneg (by linarith) p) (Real.exp_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hpow : u ^ p ≤ (u ^ 2) ^ k := by
      calc u ^ p ≤ u ^ (2 * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hu hk
        _ = (u ^ 2) ^ k := by
            rw [Real.rpow_mul (by linarith), Real.rpow_two, Real.rpow_natCast]
    have heq : (c ^ k)⁻¹ * ((c * u ^ 2) ^ k * Real.exp (-(c * u ^ 2))) =
        (u ^ 2) ^ k * Real.exp (-c * u ^ 2) := by
      rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hc.ne'), one_mul,
        neg_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)

private lemma continuous_cov_of_local_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} {α : ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1) (hα0 : 0 < α)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) :
    Continuous ρ := by
  refine hY.continuous_cov_of_continuousAt_zero ?_
  have habs : Tendsto (fun t : ℝ ↦ |t| ^ α) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero, Real.zero_rpow hα0.ne'] using
      ((Real.continuous_rpow_const hα0.le).comp continuous_abs).tendsto 0
  have h1 := (hloc.trans_tendsto habs).add ((tendsto_const_nhds (x := (1 : ℝ))).sub habs)
  rw [ContinuousAt, hρ0]; simpa using h1

private lemma exists_mem_Icc_ge_sSup_local {f : ℝ → ℝ} (hf : Continuous f)
    {a b u : ℝ} (hab : a ≤ b) (hu : u ≤ sSup (f '' Icc a b)) :
    ∃ s ∈ Icc a b, u ≤ f s := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.continuousOn
  exact ⟨s, hs, hu.trans (csSup_le ((nonempty_Icc.mpr hab).image f)
    fun _ ⟨x, hx, h⟩ ↦ h ▸ hmax hx)⟩

private lemma gaussianQ_far_exp_le {u r_b : ℝ} (hu1 : 1 ≤ u) (hrb0 : 0 ≤ r_b) (hrb1 : r_b < 1) :
    gaussianQ (u * Real.sqrt (2 / (1 + r_b))) ≤
      2 * Real.exp (-((1 - r_b) / (2 * (1 + r_b))) * u ^ 2) * gaussianQ u := by
  set v : ℝ := u * Real.sqrt (2 / (1 + r_b))
  have huv : u ≤ v := by
    have h1 : (1 : ℝ) ≤ 2 / (1 + r_b) := by rw [le_div_iff₀ (by linarith)]; linarith
    have h2 : 1 ≤ Real.sqrt (2 / (1 + r_b)) := Real.one_le_sqrt.mpr h1
    nlinarith
  have hvsq : -(v ^ 2 - u ^ 2) / 2 = -((1 - r_b) / (2 * (1 + r_b))) * u ^ 2 := by
    dsimp only [v]
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 / (1 + r_b))]
    field_simp [show 1 + r_b ≠ 0 by linarith]; ring
  simpa only [hvsq] using gaussianQ_le_two_mul_exp_mul_gaussianQ hu1 huv

private lemma measureReal_sSup_Icc_rescale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    {v lam t x : ℝ} (hv : 0 < v) (hlam : 0 < lam) (ht : 0 ≤ t) :
    P.real {ω | x ≤ sSup ((Y · ω) '' Icc 0 t)} =
      P.real {ω | x / v ≤ sSup ((fun s ↦ v⁻¹ * Y (lam * s) ω) '' Icc 0 (lam⁻¹ * t))} := by
  refine measureReal_congr (hY.ae_continuous.mono fun ω hω ↦ ?_)
  have himg : (fun s ↦ v⁻¹ * Y (lam * s) ω) '' Icc 0 (lam⁻¹ * t) =
      (v⁻¹ * ·) '' ((Y · ω) '' Icc 0 t) := by
    ext y; constructor
    · rintro ⟨s, ⟨hs0, hst⟩, rfl⟩
      refine ⟨Y (lam * s) ω, ⟨lam * s, ⟨mul_nonneg hlam.le hs0, ?_⟩, rfl⟩, rfl⟩
      calc lam * s ≤ lam * (lam⁻¹ * t) := mul_le_mul_of_nonneg_left hst hlam.le
        _ = t := by field_simp [hlam.ne']
    · rintro ⟨_, ⟨s, ⟨hs0, hst⟩, rfl⟩, rfl⟩
      refine ⟨lam⁻¹ * s, ⟨mul_nonneg (inv_nonneg.mpr hlam.le) hs0,
        mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hlam.le)⟩, ?_⟩
      simp [mul_inv_cancel_left₀ hlam.ne']
  have hne : ((Y · ω) '' Icc 0 t).Nonempty := (nonempty_Icc.mpr ht).image _
  have hbdd : BddAbove ((Y · ω) '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
  have hsup : sSup ((v⁻¹ * ·) '' ((Y · ω) '' Icc 0 t)) = v⁻¹ * sSup ((Y · ω) '' Icc 0 t) := by
    have hbdd' : BddAbove ((v⁻¹ * ·) '' ((Y · ω) '' Icc 0 t)) := by
      obtain ⟨M, hM⟩ := hbdd
      exact ⟨v⁻¹ * M, by
        rintro _ ⟨z, hz, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hz) (by positivity)⟩
    refine le_antisymm (csSup_le (hne.image _) fun _ ⟨z, hz, h⟩ ↦ h ▸
        mul_le_mul_of_nonneg_left (le_csSup hbdd hz) (by positivity)) ?_
    have h1 : sSup ((Y · ω) '' Icc 0 t) ≤ v * sSup ((v⁻¹ * ·) '' ((Y · ω) '' Icc 0 t)) :=
      csSup_le hne fun z hz ↦ by
        have hle := le_csSup hbdd' ⟨z, hz, rfl⟩
        have hmul := mul_le_mul_of_nonneg_left hle hv.le
        rwa [mul_inv_cancel_left₀ hv.ne'] at hmul
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hv.le)
    rwa [inv_mul_cancel_left₀ hv.ne'] at hmul
  simp only [mem_ofPred_eq, himg, hsup, div_eq_inv_mul]
  exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hv.le), fun h ↦ by
    have h' := mul_le_mul_of_nonneg_left h hv.le
    rwa [mul_inv_cancel_left₀ hv.ne', mul_inv_cancel_left₀ hv.ne'] at h'⟩

private lemma isLittleO_local_rescale {ρ : ℝ → ℝ} {v Q α : ℝ}
    (hv : 0 < v) (hQ : 0 < Q) (hα0 : 0 < α)
    (hloc : (fun t : ℝ ↦ ρ t - v ^ 2 * (1 - Q * |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) :
    (fun s : ℝ ↦ (v⁻¹) ^ 2 * ρ (Q ^ (-(1 / α)) * s) - (1 - |s| ^ α)) =o[𝓝 0]
      (fun s : ℝ ↦ |s| ^ α) := by
  set lam : ℝ := Q ^ (-(1 / α))
  have hlam : 0 < lam := Real.rpow_pos_of_pos hQ _
  have hQlam : Q * lam ^ α = 1 := by
    dsimp only [lam]
    rw [← Real.rpow_mul hQ.le, show -(1 / α) * α = -1 by field_simp [hα0.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ hQ.ne']
  have hcomp := hloc.comp_tendsto
    (show Tendsto (fun s : ℝ ↦ lam * s) (𝓝 0) (𝓝 0) by
      simpa using (continuous_const_mul lam).tendsto (0 : ℝ))
  have h1 := hcomp.const_mul_left ((v⁻¹) ^ 2)
  have h2 : ((fun t : ℝ ↦ |t| ^ α) ∘ fun s : ℝ ↦ lam * s) = fun s : ℝ ↦ lam ^ α * |s| ^ α :=
    funext fun s ↦ by
      simp only [Function.comp_apply, abs_mul, abs_of_pos hlam,
        Real.mul_rpow hlam.le (abs_nonneg s)]
  rw [h2] at h1
  have h3 := h1.of_const_mul_right
  refine h3.congr_left fun s ↦ ?_
  have hQabs : Q * |lam * s| ^ α = |s| ^ α := by
    rw [abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg s),
      ← mul_assoc, hQlam, one_mul]
  simp only [Function.comp_apply, hQabs]; field_simp [hv.ne']

end Helpers

/-! ### Universal upper bound and sub-exponential Pickands–Piterbarg asymptotics -/

section SubexpUnit

/-- **Universal unit-scale Pickands–Piterbarg upper bound**: under local regular variation
`ρ(t) = 1 - |t|^α + o(|t|^α)` (`0 < α ≤ 2`) alone (with no long-range decay assumption on `ρ`
and no upper growth bound on `t`), for every `ε > 0` there exist `M > 0` and `u₀ ≥ 1` such that
`P(sup_{s ∈ [0, t]} Y(s) ≥ u) ≤ (1 + ε) * pickandsPiterbargRHS 1 1 α t u` whenever `t > 0`,
`u ≥ u₀`, and `t * u ^ (2 / α) ≥ M`. -/
theorem pickands_piterbarg_upper_unit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) :
    ∀ ε > 0, ∃ M > 0, ∃ u₀ ≥ (1 : ℝ), ∀ (t u : ℝ),
      0 < t → u₀ ≤ u → M ≤ t * u ^ (2 / α) →
      P.real {ω | u ≤ sSup ((Y · ω) '' Set.Icc 0 t)} ≤
        (1 + ε) * pickandsPiterbargRHS 1 1 α t u := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  intro ε hε
  set ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε zero_lt_one
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  set H : ℝ := pickandsConst α
  have hH : 0 < H := zero_lt_pickandsConst hα0 hα2
  obtain ⟨S, hS_ge1, hS_close⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and
      ((tendsto_pickandsConstWindow_div hα0 hα2).eventually
        (gt_mem_nhds (by linarith [mul_pos hε₁_pos hH] : H < H * (1 + ε₁ / 4))))).exists
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  set M : ℝ := max 1 (4 * S / ε₁)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1 : ℝ)).and
      ((pickands_short_interval_asymp hY hρ0 hα0 hα2 hloc hS_pos).eventually
        (gt_mem_nhds (by linarith [mul_pos (mul_pos hε₁_pos hH) hS_pos] :
          pickandsConstWindow α S < pickandsConstWindow α S + (ε₁ / 4) * H * S))))
  refine ⟨M, hM_pos, max u₀ 1, le_max_right _ _, fun t u ht hu hM ↦ ?_⟩
  have hu1 : 1 ≤ u := (le_max_right u₀ 1).trans hu
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hu_spec := hu₀ u ((le_max_left u₀ 1).trans hu)
  set Δ : ℝ := S * u ^ (-(2 / α))
  have hΔ_pos : 0 < Δ := mul_pos hS_pos (Real.rpow_pos_of_pos hu_pos _)
  set K : ℕ := ⌊t / Δ⌋₊
  have hcov : Icc 0 t ⊆ ⋃ k : Fin (K + 1), Icc ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ) := by
    intro s ⟨hs0, hst⟩
    have hlt : s / Δ < (K + 1 : ℕ) := by
      push_cast
      exact (div_le_div_of_nonneg_right hst hΔ_pos.le).trans_lt (Nat.lt_floor_add_one (t / Δ))
    set k : ℕ := ⌊s / Δ⌋₊
    have hk_lt : k < K + 1 := by
      exact_mod_cast (Nat.floor_le (div_nonneg hs0 hΔ_pos.le)).trans_lt hlt
    refine mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · exact (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg hs0 hΔ_pos.le))
    · exact ((div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one (s / Δ))).le
  have hsub : ∀ᵐ ω ∂P, ω ∈ {ω | u ≤ sSup ((Y · ω) '' Icc 0 t)} →
      ω ∈ ⋃ k : Fin (K + 1),
        {ω | u ≤ sSup ((Y · ω) '' Icc ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ))} := by
    filter_upwards [hY.ae_continuous] with ω hω hge
    obtain ⟨s, hs, hYs⟩ := exists_mem_Icc_ge_sSup_local hω ht.le hge
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov hs)
    refine mem_iUnion.mpr ⟨k, hYs.trans (le_csSup
      (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove ⟨s, hk, rfl⟩)⟩
  have hunion : P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 t)} ≤
      ((K : ℝ) + 1) * P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ)} := by
    refine (measureReal_mono_ae_local hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    have hterm (k : Fin (K + 1)) :
        P.real {ω | u ≤ sSup ((Y · ω) '' Icc ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ))} =
          P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ)} := by
      have hsh := hY.measureReal_sSup_Icc_shift_eq ((k : ℝ) * Δ) hΔ_pos.le u
      simpa only [zero_add, show Δ + (k : ℝ) * Δ = ((k : ℝ) + 1) * Δ by ring] using hsh
    simp [hterm]
  have hQ_pos : 0 < gaussianQ u := gaussianQ_pos u
  have hblock : P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ)} ≤
      (1 + ε₁ / 2) * H * S * gaussianQ u := by
    have h1 : P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ)} ≤
        (pickandsConstWindow α S + (ε₁ / 4) * H * S) * gaussianQ u :=
      (div_le_iff₀ hQ_pos).mp hu_spec.2.le
    have h2 : pickandsConstWindow α S ≤ H * (1 + ε₁ / 4) * S :=
      (div_le_iff₀ hS_pos).mp hS_close.le
    nlinarith
  have hK1_le : ((K : ℝ) + 1) * S ≤ (1 + ε₁ / 4) * (t * u ^ (2 / α)) := by
    have hK_le : (K : ℝ) ≤ t / Δ := Nat.floor_le (div_nonneg ht.le hΔ_pos.le)
    have hΔ_inv : t / Δ * S = t * u ^ (2 / α) := by
      dsimp only [Δ]; rw [Real.rpow_neg hu_pos.le]
      field_simp [hS_pos.ne', (Real.rpow_pos_of_pos hu_pos (2 / α)).ne']
    have hSM : S ≤ (ε₁ / 4) * (t * u ^ (2 / α)) := by
      have h1 : 4 * S / ε₁ ≤ t * u ^ (2 / α) := (le_max_right _ _).trans hM
      linarith [(div_le_iff₀ hε₁_pos).mp h1]
    have hKS : (K : ℝ) * S ≤ t * u ^ (2 / α) :=
      (mul_le_mul_of_nonneg_right hK_le hS_pos.le).trans_eq hΔ_inv
    linarith
  have hrhs_pos : 0 < pickandsPiterbargRHS 1 1 α t u :=
    pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 ht hu_pos
  have hprod_le : (1 + ε₁ / 4) * (1 + ε₁ / 2) ≤ 1 + ε := by nlinarith
  calc P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 t)}
      ≤ ((K : ℝ) + 1) * ((1 + ε₁ / 2) * H * S * gaussianQ u) :=
          hunion.trans (mul_le_mul_of_nonneg_left hblock (by positivity))
    _ = (1 + ε₁ / 2) * (((K : ℝ) + 1) * S) * (H * gaussianQ u) := by ring
    _ ≤ (1 + ε₁ / 2) * ((1 + ε₁ / 4) * (t * u ^ (2 / α))) * (H * gaussianQ u) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hK1_le (by positivity)) (by positivity)
    _ = ((1 + ε₁ / 4) * (1 + ε₁ / 2)) * (H * (t * u ^ (2 / α)) * gaussianQ u) := by ring
    _ ≤ ((1 + ε₁ / 4) * (1 + ε₁ / 2)) * pickandsPiterbargRHS 1 1 α t u :=
          mul_le_mul_of_nonneg_left
            (pickandsConst_mul_gaussianQ_le_rhs ht.le hu_pos) (by positivity)
    _ ≤ (1 + ε) * pickandsPiterbargRHS 1 1 α t u :=
          mul_le_mul_of_nonneg_right hprod_le hrhs_pos.le

private lemma pickands_subexp_double_sum_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α S r r₁' δ δ₀ C_near C_far γ ε t u : ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hα0 : 0 < α)
    (hS : 0 < S) (hr : 0 ≤ r) (hr1 : r < 1) (hr₁' : 0 ≤ r₁') (hr₁'1 : r₁' < 1)
    (hδ : 0 < δ) (hC_near : 0 < C_near) (hC_far : 0 < C_far)
    (hρ_mid' : ∀ s ≥ δ₀ / 3, ρ s ≤ r₁') (hρ_far : ∀ s ≥ δ, ρ s ≤ r)
    (ht : 0 < t) (hu1 : 1 ≤ u) (htexp : t ≤ Real.exp (γ * u ^ 2))
    (hB_adj : P.real ({ω | u ≤ sSup ((Y · ω) '' Icc 0 (S * u ^ (-(2 / α))))} ∩
        {ω | u ≤ sSup ((Y · ω) '' Icc (S * u ^ (-(2 / α))) (2 * (S * u ^ (-(2 / α)))))}) ≤
        (3 / 16) * ε * pickandsConst α * S * gaussianQ u)
    (hnear_bd : ∀ k : ℕ, 2 ≤ k → ((k : ℝ) + 1) * S * u ^ (-(2 / α)) ≤ δ₀ →
      P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 (S * u ^ (-(2 / α)))) ∧
                  u ≤ sSup ((Y · ω) '' Icc ((k : ℝ) * S * u ^ (-(2 / α)))
                    (((k : ℝ) + 1) * S * u ^ (-(2 / α))))} ≤
        C_near * (S + 1) ^ 2 * Real.exp (-(1 / 8 : ℝ) * (((k : ℝ) - 1) * S) ^ α) * gaussianQ u)
    (hfar_bd : ∀ (a r_b : ℝ), 0 ≤ r_b → r_b < 1 →
      (∀ s ∈ Icc 0 (S * u ^ (-(2 / α))),
       ∀ s' ∈ Icc a (a + S * u ^ (-(2 / α))), ρ (s' - s) ≤ r_b) →
      P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 (S * u ^ (-(2 / α)))) ∧
                  u ≤ sSup ((Y · ω) '' Icc a (a + S * u ^ (-(2 / α))))} ≤
        C_far * (S + 1) ^ 2 * gaussianQ (u * Real.sqrt (2 / (1 + r_b))))
    (hnear_small : C_near * (((S + 1) ^ 2 / S) *
      ∑' n : ℕ, Real.exp (-(1 / 8 : ℝ) * (((n : ℝ) + 1) * S) ^ α)) < ε * pickandsConst α / 16)
    (hmid_u : ((δ / S) * u ^ (2 / α) + 2) *
      (2 * C_far * (S + 1) ^ 2 * Real.exp (-((1 - r₁') / (2 * (1 + r₁'))) * u ^ 2)) <
      (ε * pickandsConst α / 16) * S)
    (hfar_u : (2 * C_far * (S + 1) ^ 2 / S) *
      (u ^ (2 / α) * Real.exp (-(((1 - r) / (2 * (1 + r))) - γ) * u ^ 2)) <
      (ε * pickandsConst α / 16) * S) :
    let Δ := S * u ^ (-(2 / α))
    let K := ⌊t / Δ⌋₊
    let B : ℕ → Set Ω := fun k ↦ {ω | u ≤ sSup ((Y · ω) '' Icc ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ))}
    ∑ d ∈ Finset.Ico 1 K, P.real (B 0 ∩ B d) ≤
      (3 / 8) * ε * pickandsConst α * S * gaussianQ u := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hQ_pos : 0 < gaussianQ u := gaussianQ_pos u
  set H : ℝ := pickandsConst α
  set Δ : ℝ := S * u ^ (-(2 / α))
  have hΔ_pos : 0 < Δ := mul_pos hS (Real.rpow_pos_of_pos hu_pos _)
  set K : ℕ := ⌊t / Δ⌋₊
  set B : ℕ → Set Ω := fun k ↦ {ω | u ≤ sSup ((Y · ω) '' Icc ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ))}
  set c₁ : ℝ := (1 - r₁') / (2 * (1 + r₁'))
  set c_r : ℝ := (1 - r) / (2 * (1 + r))
  let S_adj : Finset ℕ := (Finset.Ico 1 K).filter (fun d : ℕ ↦ d = 1)
  let S_near : Finset ℕ := (Finset.Ico 1 K).filter (fun d : ℕ ↦ 2 ≤ d ∧ ((d : ℝ) + 1) * Δ ≤ δ₀)
  let S_mid : Finset ℕ := (Finset.Ico 1 K).filter (fun d : ℕ ↦ 2 ≤ d ∧ δ₀ < ((d : ℝ) + 1) * Δ ∧
    ((d : ℝ) - 1) * Δ < δ)
  let S_far : Finset ℕ := (Finset.Ico 1 K).filter (fun d : ℕ ↦ 2 ≤ d ∧ δ₀ < ((d : ℝ) + 1) * Δ ∧
    δ ≤ ((d : ℝ) - 1) * Δ)
  have hB0_eq : B 0 = {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ)} := by simp [B]
  have hB1_eq : B 1 = {ω | u ≤ sSup ((Y · ω) '' Icc Δ (2 * Δ))} := by
    ext ω; simp only [B, Nat.cast_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num]
  have hsplit : ∑ d ∈ Finset.Ico 1 K, P.real (B 0 ∩ B d) ≤
      (∑ d ∈ S_adj, P.real (B 0 ∩ B d)) + (∑ d ∈ S_near, P.real (B 0 ∩ B d)) +
      (∑ d ∈ S_mid, P.real (B 0 ∩ B d)) + (∑ d ∈ S_far, P.real (B 0 ∩ B d)) := by
    have hcov_fin : Finset.Ico 1 K ⊆ S_adj ∪ S_near ∪ S_mid ∪ S_far := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
      by_cases h1 : d = 1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hd, h1⟩)))
      · have hd2 : 2 ≤ d := by omega
        by_cases h2 : ((d : ℝ) + 1) * Δ ≤ δ₀
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hd, hd2, h2⟩)))
        · push Not at h2
          by_cases h3 : ((d : ℝ) - 1) * Δ < δ
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hd, hd2, h2, h3⟩))
          · push Not at h3
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, hd2, h2, h3⟩)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov_fin
      fun _ _ _ ↦ measureReal_nonneg).trans ?_
    have hun (s₁ s₂ : Finset ℕ) :
        ∑ d ∈ s₁ ∪ s₂, P.real (B 0 ∩ B d) ≤
          ∑ d ∈ s₁, P.real (B 0 ∩ B d) + ∑ d ∈ s₂, P.real (B 0 ∩ B d) := by
      have hi := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun d ↦ P.real (B 0 ∩ B d))
      have hnn : 0 ≤ ∑ d ∈ s₁ ∩ s₂, P.real (B 0 ∩ B d) :=
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      linarith
    have h0 := hun (S_adj ∪ S_near ∪ S_mid) S_far
    have h1 := hun (S_adj ∪ S_near) S_mid
    have h2 := hun S_adj S_near
    linarith
  have hsum_adj : ∑ d ∈ S_adj, P.real (B 0 ∩ B d) ≤ (3 / 16) * ε * H * S * gaussianQ u := by
    have hsub : S_adj ⊆ {1} := fun d hd ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp hd).2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ measureReal_nonneg).trans ?_
    rw [Finset.sum_singleton, hB0_eq, hB1_eq]; exact hB_adj
  have hsum_near : ∑ d ∈ S_near, P.real (B 0 ∩ B d) ≤ (ε * H / 16) * S * gaussianQ u := by
    have hterm : ∀ d ∈ S_near, P.real (B 0 ∩ B d) ≤
        C_near * (S + 1) ^ 2 * Real.exp (-(1 / 8 : ℝ) * ((((d - 2 : ℕ) : ℝ) + 1) * S) ^ α) *
          gaussianQ u := by
      intro d hd
      obtain ⟨_, hd2, hdd⟩ := Finset.mem_filter.mp hd
      have hnb := hnear_bd d hd2 (by simpa [Δ, mul_assoc] using hdd)
      have hd_cast : ((d : ℝ) - 1) = (((d - 2 : ℕ) : ℝ) + 1) := by
        rw [Nat.cast_sub hd2]; norm_num; ring
      have heq : B 0 ∩ B d =
          {ω | u ≤ sSup ((Y · ω) '' Icc 0 (S * u ^ (-(2 / α)))) ∧
               u ≤ sSup ((Y · ω) '' Icc ((d : ℝ) * S * u ^ (-(2 / α)))
                 (((d : ℝ) + 1) * S * u ^ (-(2 / α))))} := by
        ext ω; simp [B, Δ, mul_assoc]
      rw [heq]; simpa only [hd_cast] using hnb
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hinj : ∑ d ∈ S_near, Real.exp (-(1 / 8 : ℝ) * ((((d - 2 : ℕ) : ℝ) + 1) * S) ^ α) ≤
        ∑' n : ℕ, Real.exp (-(1 / 8 : ℝ) * (((n : ℝ) + 1) * S) ^ α) := by
      have hmap : ∑ d ∈ S_near, Real.exp (-(1 / 8 : ℝ) * ((((d - 2 : ℕ) : ℝ) + 1) * S) ^ α) =
          ∑ n ∈ S_near.image (fun d : ℕ ↦ d - 2),
            Real.exp (-(1 / 8 : ℝ) * (((n : ℝ) + 1) * S) ^ α) := by
        refine (Finset.sum_image
          (f := fun n : ℕ ↦ Real.exp (-(1 / 8 : ℝ) * (((n : ℝ) + 1) * S) ^ α))
          (g := fun d : ℕ ↦ d - 2) fun a ha b hb hab ↦ ?_).symm
        have ha2 := (Finset.mem_filter.mp ha).2.1
        have hb2 := (Finset.mem_filter.mp hb).2.1
        dsimp only at hab; omega
      rw [hmap]
      exact (summable_exp_near_double_bound hα0 hS).sum_le_tsum _ fun _ _ ↦ Real.exp_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hinj (by positivity : 0 ≤ C_near * (S + 1) ^ 2)
    have hsc : C_near * (S + 1) ^ 2 *
        ∑' n : ℕ, Real.exp (-(1 / 8 : ℝ) * (((n : ℝ) + 1) * S) ^ α) ≤ (ε * H / 16) * S := by
      have h1 := mul_le_mul_of_nonneg_right hnear_small.le hS.le
      have h2 : C_near * (((S + 1) ^ 2 / S) *
          ∑' n : ℕ, Real.exp (-(1 / 8 : ℝ) * (((n : ℝ) + 1) * S) ^ α)) * S =
          C_near * (S + 1) ^ 2 *
            ∑' n : ℕ, Real.exp (-(1 / 8 : ℝ) * (((n : ℝ) + 1) * S) ^ α) := by
        field_simp [hS.ne']
      linarith
    exact mul_le_mul_of_nonneg_right (hmul.trans hsc) hQ_pos.le
  have hsum_mid : ∑ d ∈ S_mid, P.real (B 0 ∩ B d) ≤ (ε * H / 16) * S * gaussianQ u := by
    have hterm : ∀ d ∈ S_mid, P.real (B 0 ∩ B d) ≤
        2 * C_far * (S + 1) ^ 2 * Real.exp (-c₁ * u ^ 2) * gaussianQ u := by
      intro d hd
      obtain ⟨_, hd2, hdd0, _⟩ := Finset.mem_filter.mp hd
      have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hgap : δ₀ / 3 ≤ ((d : ℝ) - 1) * Δ := by nlinarith
      have hfb := hfar_bd ((d : ℝ) * Δ) r₁' hr₁' hr₁'1 fun s hs s' hs' ↦
        hρ_mid' (s' - s) (by linarith [hs.2, hs'.1])
      have heq_B : B 0 ∩ B d =
          {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ) ∧ u ≤ sSup ((Y · ω) '' Icc ((d : ℝ) * Δ)
            ((d : ℝ) * Δ + Δ))} := by
        ext ω; simp [B, add_mul, one_mul]
      rw [heq_B]
      refine hfb.trans ?_
      calc C_far * (S + 1) ^ 2 * gaussianQ (u * Real.sqrt (2 / (1 + r₁')))
          ≤ C_far * (S + 1) ^ 2 * (2 * Real.exp (-c₁ * u ^ 2) * gaussianQ u) :=
            mul_le_mul_of_nonneg_left (gaussianQ_far_exp_le hu1 hr₁' hr₁'1) (by positivity)
        _ = 2 * C_far * (S + 1) ^ 2 * Real.exp (-c₁ * u ^ 2) * gaussianQ u := by ring
    have hcard : (S_mid.card : ℝ) ≤ (δ / S) * u ^ (2 / α) + 2 := by
      have hsub : S_mid ⊆ Finset.range (⌊δ / Δ⌋₊ + 2) := by
        intro d hd
        obtain ⟨_, _, _, hdlt⟩ := Finset.mem_filter.mp hd
        rw [Finset.mem_range]
        have h1 : (d : ℝ) < δ / Δ + 1 := by linarith [(lt_div_iff₀ hΔ_pos).mpr hdlt]
        have h2 : (d : ℝ) < (⌊δ / Δ⌋₊ : ℝ) + 2 := by linarith [Nat.lt_floor_add_one (δ / Δ)]
        exact_mod_cast h2
      have hc : (S_mid.card : ℝ) ≤ (⌊δ / Δ⌋₊ : ℝ) + 2 := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      have hfl : (⌊δ / Δ⌋₊ : ℝ) ≤ (δ / S) * u ^ (2 / α) := by
        refine (Nat.floor_le (div_nonneg hδ.le hΔ_pos.le)).trans_eq ?_
        dsimp only [Δ]; rw [Real.rpow_neg hu_pos.le]
        field_simp [hS.ne', (Real.rpow_pos_of_pos hu_pos (2 / α)).ne']
      linarith
    calc ∑ d ∈ S_mid, P.real (B 0 ∩ B d)
        ≤ ∑ _d ∈ S_mid, 2 * C_far * (S + 1) ^ 2 * Real.exp (-c₁ * u ^ 2) * gaussianQ u :=
            Finset.sum_le_sum hterm
      _ = (S_mid.card : ℝ) *
          (2 * C_far * (S + 1) ^ 2 * Real.exp (-c₁ * u ^ 2)) * gaussianQ u := by
            simp [mul_assoc]
      _ ≤ ((δ / S) * u ^ (2 / α) + 2) *
            (2 * C_far * (S + 1) ^ 2 * Real.exp (-c₁ * u ^ 2)) * gaussianQ u :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard (by positivity)) hQ_pos.le
      _ ≤ (ε * H / 16) * S * gaussianQ u := mul_le_mul_of_nonneg_right hmid_u.le hQ_pos.le
  have hsum_far : ∑ d ∈ S_far, P.real (B 0 ∩ B d) ≤ (ε * H / 16) * S * gaussianQ u := by
    have hterm : ∀ d ∈ S_far, P.real (B 0 ∩ B d) ≤
        2 * C_far * (S + 1) ^ 2 * Real.exp (-c_r * u ^ 2) * gaussianQ u := by
      intro d hd
      obtain ⟨_, _, _, hdge⟩ := Finset.mem_filter.mp hd
      have hfb := hfar_bd ((d : ℝ) * Δ) r hr hr1 fun s hs s' hs' ↦
        hρ_far (s' - s) (by linarith [hs.2, hs'.1])
      have heq_B : B 0 ∩ B d =
          {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ) ∧ u ≤ sSup ((Y · ω) '' Icc ((d : ℝ) * Δ)
            ((d : ℝ) * Δ + Δ))} := by
        ext ω; simp [B, add_mul, one_mul]
      rw [heq_B]
      refine hfb.trans ?_
      calc C_far * (S + 1) ^ 2 * gaussianQ (u * Real.sqrt (2 / (1 + r)))
          ≤ C_far * (S + 1) ^ 2 * (2 * Real.exp (-c_r * u ^ 2) * gaussianQ u) :=
            mul_le_mul_of_nonneg_left (gaussianQ_far_exp_le hu1 hr hr1) (by positivity)
        _ = 2 * C_far * (S + 1) ^ 2 * Real.exp (-c_r * u ^ 2) * gaussianQ u := by ring
    have hcard : (S_far.card : ℝ) ≤ (1 / S) * u ^ (2 / α) * Real.exp (γ * u ^ 2) := by
      have hc : S_far.card ≤ K :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans
          (by rw [Nat.card_Ico]; exact Nat.sub_le K 1)
      have hK_le : (K : ℝ) ≤ t / Δ := Nat.floor_le (div_nonneg ht.le hΔ_pos.le)
      calc (S_far.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hc
        _ ≤ t / Δ := hK_le
        _ ≤ Real.exp (γ * u ^ 2) / Δ := div_le_div_of_nonneg_right htexp hΔ_pos.le
        _ = (1 / S) * u ^ (2 / α) * Real.exp (γ * u ^ 2) := by
              dsimp only [Δ]; rw [Real.rpow_neg hu_pos.le]
              field_simp [hS.ne', (Real.rpow_pos_of_pos hu_pos (2 / α)).ne']
    calc ∑ d ∈ S_far, P.real (B 0 ∩ B d)
        ≤ ∑ _d ∈ S_far, 2 * C_far * (S + 1) ^ 2 * Real.exp (-c_r * u ^ 2) * gaussianQ u :=
            Finset.sum_le_sum hterm
      _ = (S_far.card : ℝ) *
          (2 * C_far * (S + 1) ^ 2 * Real.exp (-c_r * u ^ 2)) * gaussianQ u := by
            simp [mul_assoc]
      _ ≤ ((1 / S) * u ^ (2 / α) * Real.exp (γ * u ^ 2)) *
            (2 * C_far * (S + 1) ^ 2 * Real.exp (-c_r * u ^ 2)) * gaussianQ u :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcard (by positivity)) hQ_pos.le
      _ = (2 * C_far * (S + 1) ^ 2 / S) *
            (u ^ (2 / α) * Real.exp (-(c_r - γ) * u ^ 2)) * gaussianQ u := by
            have hexp : Real.exp (γ * u ^ 2) * Real.exp (-c_r * u ^ 2) =
                Real.exp (-(c_r - γ) * u ^ 2) := by rw [← Real.exp_add]; congr 1; ring
            linear_combination (2 * C_far * (S + 1) ^ 2 / S) * u ^ (2 / α) * gaussianQ u * hexp
      _ ≤ (ε * H / 16) * S * gaussianQ u := mul_le_mul_of_nonneg_right hfar_u.le hQ_pos.le
  change ∑ d ∈ Finset.Ico 1 K, P.real (B 0 ∩ B d) ≤ (3 / 8) * ε * H * S * gaussianQ u
  linarith

/-- **Unit-scale sub-exponential dyadic-grid Pickands–Piterbarg lower bound**: assuming local
regular variation `ρ(t) = 1 - |t|^α + o(|t|^α)` (`0 < α ≤ 2`) and uniform far-lag separation
`ρ(t) ≤ r < 1` for `t ≥ δ > 0`, for any subcritical exponent `γ < (1 - r) / (2 * (1 + r))`
and `ε > 0`, there exist fixed block parameters `S > 0`, dyadic resolution `m : ℕ`, `M > 0`, and
`u₀ ≥ 1` such that the exceedance probability over the finite grid
`Fin ⌊t / Δ⌋₊ × Fin (2 ^ m + 1)` in `[0, t]` is at least
`(1 - ε) * pickandsPiterbargRHS 1 1 α t u`. -/
theorem pickands_piterbarg_grid_lower_subexp_unit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α r δ γ : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α))
    (hr : 0 ≤ r) (hr1 : r < 1) (hδ : 0 < δ) (hρ_far : ∀ t ≥ δ, ρ t ≤ r)
    (hγ_lt : γ < (1 - r) / (2 * (1 + r))) :
    ∀ ε > 0, ∃ S > 0, ∃ m : ℕ, ∃ M > 0, ∃ u₀ ≥ (1 : ℝ), ∀ (t u : ℝ),
      0 < t → u₀ ≤ u → M ≤ t * u ^ (2 / α) → t ≤ Real.exp (γ * u ^ 2) →
      let Δ := S * u ^ (-(2 / α))
      let K := ⌊t / Δ⌋₊
      (1 - ε) * pickandsPiterbargRHS 1 1 α t u ≤
        P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1),
          u ≤ Y ((p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2) ω} := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, zero_lt_one, 0, 1, zero_lt_one, 1, le_rfl, fun t u ht hu _ _ ↦ ?_⟩
    have hrhs_pos := pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 ht
      (lt_of_lt_of_le zero_lt_one hu)
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hrhs_pos.le).trans measureReal_nonneg
  push Not at hε1
  set H : ℝ := pickandsConst α
  have hH : 0 < H := zero_lt_pickandsConst hα0 hα2
  have hρ_cont : Continuous ρ := continuous_cov_of_local_unit hY hρ0 hα0 hloc
  obtain ⟨δ₀, hδ₀_pos, C_near, hC_near_pos, u_near, hu_near, hnear_bd⟩ :=
    pickands_double_sum_near_bound hY hρ0 hα0 hα2 hloc
  obtain ⟨C_far, hC_far_pos, u_far, hu_far, hfar_bd⟩ :=
    pickands_double_sum_far_bound hY hρ0 hα0 hα2 hloc
  have hlimsup : limsup ρ atTop < ρ 0 := by
    rw [hρ0]
    refine lt_of_le_of_lt (limsup_le_of_le ?_ (eventually_atTop.mpr ⟨δ, hρ_far⟩)) hr1
    exact isCoboundedUnder_le_of_le atTop fun t ↦ by
      have h := (abs_le.mp (hY.abs_cov_le_cov_zero t)).1; rw [hρ0] at h; exact h
  obtain ⟨r₁, hr₁_lt, hρ_mid⟩ :=
    hY.exists_cov_le_of_limsup_lt hρ_cont.continuousAt hlimsup (by positivity : 0 < δ₀ / 3)
  rw [hρ0] at hr₁_lt
  set r₁' : ℝ := max 0 r₁
  have hr₁'_nn : 0 ≤ r₁' := le_max_left _ _
  have hr₁'_lt : r₁' < 1 := max_lt zero_lt_one hr₁_lt
  have hρ_mid' : ∀ t ≥ δ₀ / 3, ρ t ≤ r₁' := fun t ht ↦ (hρ_mid t ht).trans (le_max_right _ _)
  have hH_div := tendsto_pickandsConstWindow_div hα0 hα2
  have hH_2div : Tendsto (fun S : ℝ ↦ pickandsConstWindow α (2 * S) / (2 * S)) atTop (𝓝 H) :=
    hH_div.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hnear_lim : Tendsto (fun S : ℝ ↦ C_near * (((S + 1) ^ 2 / S) *
      ∑' n : ℕ, Real.exp (-(1 / 8 : ℝ) * (((n : ℝ) + 1) * S) ^ α))) atTop (𝓝 0) := by
    simpa using (tendsto_sum_near_double_bound hα0).const_mul C_near
  have hS_ev : ∀ᶠ S : ℝ in atTop, 1 ≤ S ∧
      |pickandsConstWindow α S / S - H| < ε * H / 32 ∧
      |pickandsConstWindow α (2 * S) / (2 * S) - H| < ε * H / 32 ∧
      C_near * (((S + 1) ^ 2 / S) *
        ∑' n : ℕ, Real.exp (-(1 / 8 : ℝ) * (((n : ℝ) + 1) * S) ^ α)) < ε * H / 16 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      Metric.tendsto_atTop.mp hH_div (ε * H / 32) (by positivity) |> eventually_atTop.mpr,
      Metric.tendsto_atTop.mp hH_2div (ε * H / 32) (by positivity) |> eventually_atTop.mpr,
      hnear_lim.eventually (gt_mem_nhds (by positivity : 0 < ε * H / 16))] with S hS1 h1 h2 h3
    exact ⟨hS1, by simpa [Real.dist_eq] using h1, by simpa [Real.dist_eq] using h2, h3⟩
  obtain ⟨S, hS1, hHS, hH2S, hnear_small⟩ := hS_ev.exists
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  obtain ⟨m, hm_close⟩ :=
    ((tendsto_pickandsConstWindowGrid hα0 hα2 hS_pos.le).eventually
      (lt_mem_nhds (by linarith [mul_pos (mul_pos hε hH) hS_pos] :
        pickandsConstWindow α S - (ε * H / 32) * S < pickandsConstWindow α S))).exists
  set M : ℝ := max 1 (16 * S / ε)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set c₁ : ℝ := (1 - r₁') / (2 * (1 + r₁'))
  have hc₁_pos : 0 < c₁ := div_pos (sub_pos.mpr hr₁'_lt) (by linarith)
  set c_r : ℝ := (1 - r) / (2 * (1 + r))
  have hcr_sub : 0 < c_r - γ := sub_pos.mpr hγ_lt
  have hmid_lim : Tendsto (fun u : ℝ ↦
      ((δ / S) * u ^ (2 / α) + 2) * (2 * C_far * (S + 1) ^ 2 * Real.exp (-c₁ * u ^ 2)))
      atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_sq (2 / α) hc₁_pos).const_mul
      ((δ / S) * (2 * C_far * (S + 1) ^ 2))
    have h2 := (tendsto_rpow_mul_exp_neg_sq 0 hc₁_pos).const_mul (2 * (2 * C_far * (S + 1) ^ 2))
    have hsum := h1.add h2
    simp only [mul_zero, add_zero] at hsum
    exact hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u _ ↦ by
      simp only [Real.rpow_zero, one_mul]; ring)
  have hfar_lim : Tendsto (fun u : ℝ ↦
      (2 * C_far * (S + 1) ^ 2 / S) * (u ^ (2 / α) * Real.exp (-(c_r - γ) * u ^ 2)))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_sq (2 / α) hcr_sub).const_mul
      (2 * C_far * (S + 1) ^ 2 / S)
  have hεHS : 0 < ε * H * S := mul_pos (mul_pos hε hH) hS_pos
  have hu_ev : ∀ᶠ u : ℝ in atTop,
      max 1 (max u_near u_far) ≤ u ∧
      pickandsConstWindowGrid α S m - (ε * H / 32) * S <
        P.real {ω | u ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
          Y (dyadicGridPoint 0 (S * u ^ (-(2 / α))) m j) ω)} / gaussianQ u ∧
      P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 (S * u ^ (-(2 / α))))} / gaussianQ u <
        pickandsConstWindow α S + (ε * H / 64) * S ∧
      pickandsConstWindow α (2 * S) - (ε * H / 64) * S <
        P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 ((2 * S) * u ^ (-(2 / α))))} / gaussianQ u ∧
      ((δ / S) * u ^ (2 / α) + 2) * (2 * C_far * (S + 1) ^ 2 * Real.exp (-c₁ * u ^ 2)) <
        (ε * H / 16) * S ∧
      (2 * C_far * (S + 1) ^ 2 / S) * (u ^ (2 / α) * Real.exp (-(c_r - γ) * u ^ 2)) <
        (ε * H / 16) * S ∧
      1 - ε / 16 < u * millsRatio u := by
    filter_upwards [eventually_ge_atTop (max 1 (max u_near u_far)),
      (pickands_short_interval_grid_asymp hY hρ0 hα0 hα2 hloc hS_pos m).eventually
        (lt_mem_nhds (by linarith :
          pickandsConstWindowGrid α S m - (ε * H / 32) * S < pickandsConstWindowGrid α S m)),
      (pickands_short_interval_asymp hY hρ0 hα0 hα2 hloc hS_pos).eventually
        (gt_mem_nhds (by linarith :
          pickandsConstWindow α S < pickandsConstWindow α S + (ε * H / 64) * S)),
      (pickands_short_interval_asymp hY hρ0 hα0 hα2 hloc (mul_pos two_pos hS_pos)).eventually
        (lt_mem_nhds (by linarith :
          pickandsConstWindow α (2 * S) - (ε * H / 64) * S < pickandsConstWindow α (2 * S))),
      hmid_lim.eventually (gt_mem_nhds (by positivity : 0 < (ε * H / 16) * S)),
      hfar_lim.eventually (gt_mem_nhds (by positivity : 0 < (ε * H / 16) * S)),
      tendsto_mul_millsRatio_atTop.eventually
        (lt_mem_nhds (by linarith : 1 - ε / 16 < 1))] with u h0 h1 h2 h3 h4 h5 h6
    exact ⟨h0, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp hu_ev
  refine ⟨S, hS_pos, m, M, hM_pos, max u₀ 1, le_max_right _ _, fun t u ht hu hM htexp ↦ ?_⟩
  obtain ⟨hu_ge, hgrid_lb, hblk_ub, h2blk_lb, hmid_u, hfar_u, hmills_u⟩ :=
    hu₀ u ((le_max_left u₀ 1).trans hu)
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu_ge
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hu_near_le : u_near ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu_ge)
  have hu_far_le : u_far ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu_ge)
  have hQ_pos : 0 < gaussianQ u := gaussianQ_pos u
  set Δ : ℝ := S * u ^ (-(2 / α))
  have hΔ_pos : 0 < Δ := mul_pos hS_pos (Real.rpow_pos_of_pos hu_pos _)
  set K : ℕ := ⌊t / Δ⌋₊
  let A : ℕ → Set Ω := fun k ↦
    {ω | ∃ j : Fin (2 ^ m + 1), u ≤ Y ((k : ℝ) * Δ + dyadicGridPoint 0 Δ m j) ω}
  let B : ℕ → Set Ω := fun k ↦
    {ω | u ≤ sSup ((Y · ω) '' Icc ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ))}
  have hA_meas (k : ℕ) : NullMeasurableSet (A k) P := by
    have : A k = ⋃ j : Fin (2 ^ m + 1),
        {ω | u ≤ Y ((k : ℝ) * Δ + dyadicGridPoint 0 Δ m j) ω} := by ext ω; simp [A]
    rw [this]
    exact NullMeasurableSet.iUnion fun j ↦
      (hY.aemeasurable _).nullMeasurableSet_preimage measurableSet_Ici
  have hA_eq_union :
      {ω | ∃ p : Fin K × Fin (2 ^ m + 1),
          u ≤ Y ((p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2) ω} =
        ⋃ k ∈ Finset.range K, A k := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, A, Prod.exists]
    exact ⟨fun ⟨⟨k, hk⟩, j, h⟩ ↦ ⟨k, hk, j, h⟩, fun ⟨k, hk, j, h⟩ ↦ ⟨⟨k, hk⟩, j, h⟩⟩
  have hA_shift (k : ℕ) : P.real (A k) = P.real (A 0) := by
    have h := measureReal_exists_pt_shift_eq hY ((k : ℝ) * Δ) (dyadicGridPoint 0 Δ m) u
    simpa only [A, Nat.cast_zero, zero_mul, zero_add, add_comm] using h
  have hA0_lb : (H - (3 / 32) * ε * H) * S * gaussianQ u ≤ P.real (A 0) := by
    have hA0_eq : A 0 = {ω | u ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
        Y (dyadicGridPoint 0 Δ m j) ω)} := by ext ω; simp [A, Finset.le_sup'_iff]
    rw [hA0_eq]
    have h1 : (pickandsConstWindowGrid α S m - (ε * H / 32) * S) * gaussianQ u ≤
        P.real {ω | u ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
          Y (dyadicGridPoint 0 Δ m j) ω)} := (le_div_iff₀ hQ_pos).mp hgrid_lb.le
    have h2 : (H - ε * H / 32) * S ≤ pickandsConstWindow α S :=
      ((lt_div_iff₀ hS_pos).mp (by linarith [(abs_lt.mp hHS).1])).le
    have h3 : (H - (3 / 32) * ε * H) * S ≤ pickandsConstWindowGrid α S m - (ε * H / 32) * S := by
      linarith
    exact (mul_le_mul_of_nonneg_right h3 hQ_pos.le).trans h1
  have hA_inter_le (j k : ℕ) (hjk : j < k) : P.real (A j ∩ A k) ≤ P.real (B 0 ∩ B (k - j)) := by
    have hsub : ∀ᵐ ω ∂P, ω ∈ A j ∩ A k → ω ∈ B j ∩ B k := by
      filter_upwards [hY.ae_continuous] with ω hω ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
      constructor
      · refine hi₁.trans (le_csSup (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
          ⟨(j : ℝ) * Δ + dyadicGridPoint 0 Δ m i₁, ?_, rfl⟩)
        have hmem := dyadicGridPoint_mem_Icc hΔ_pos.le m i₁
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      · refine hi₂.trans (le_csSup (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
          ⟨(k : ℝ) * Δ + dyadicGridPoint 0 Δ m i₂, ?_, rfl⟩)
        have hmem := dyadicGridPoint_mem_Icc hΔ_pos.le m i₂
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    refine (measureReal_mono_ae_local hsub).trans_eq ?_
    have hsh := measureReal_pair_sSup_Icc_shift_eq hY ((j : ℝ) * Δ) hΔ_pos.le
      (by linarith : ((k - j : ℕ) : ℝ) * Δ ≤ (((k - j : ℕ) : ℝ) + 1) * Δ) u
    have hkj : ((k - j : ℕ) : ℝ) * Δ + (j : ℝ) * Δ = (k : ℝ) * Δ := by
      rw [Nat.cast_sub hjk.le]; ring
    have hkj1 : (((k - j : ℕ) : ℝ) + 1) * Δ + (j : ℝ) * Δ = ((k : ℝ) + 1) * Δ := by
      rw [Nat.cast_sub hjk.le]; ring
    have hL : B j ∩ B k = {ω | u ≤ sSup ((Y · ω) '' Icc (0 + (j : ℝ) * Δ) (Δ + (j : ℝ) * Δ)) ∧
        u ≤ sSup ((Y · ω) '' Icc (((k - j : ℕ) : ℝ) * Δ + (j : ℝ) * Δ)
          ((((k - j : ℕ) : ℝ) + 1) * Δ + (j : ℝ) * Δ))} := by
      ext ω; simp only [B, mem_inter_iff, mem_ofPred_eq, zero_add, hkj, hkj1,
        show Δ + (j : ℝ) * Δ = ((j : ℝ) + 1) * Δ by ring]
    have hR : B 0 ∩ B (k - j) = {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ) ∧
        u ≤ sSup ((Y · ω) '' Icc (((k - j : ℕ) : ℝ) * Δ) ((((k - j : ℕ) : ℝ) + 1) * Δ))} := by
      ext ω
      simp only [B, mem_inter_iff, mem_ofPred_eq, Nat.cast_zero, zero_mul, zero_add, one_mul]
    rw [hL, hR]; exact hsh
  have hB_adj : P.real ({ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ)} ∩
      {ω | u ≤ sSup ((Y · ω) '' Icc Δ (2 * Δ))}) ≤ (3 / 16) * ε * H * S * gaussianQ u := by
    have heq := measureReal_adjacent_sSup_Icc_eq hY hΔ_pos.le u
    have h1 : P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ)} ≤
        (pickandsConstWindow α S + (ε * H / 64) * S) * gaussianQ u :=
      (div_le_iff₀ hQ_pos).mp hblk_ub.le
    have h2 : (pickandsConstWindow α (2 * S) - (ε * H / 64) * S) * gaussianQ u ≤
        P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 (2 * Δ))} := by
      simpa only [Δ, mul_assoc] using (le_div_iff₀ hQ_pos).mp h2blk_lb.le
    have h3 : pickandsConstWindow α S ≤ (H + ε * H / 32) * S :=
      (div_le_iff₀ hS_pos).mp (by linarith [(abs_lt.mp hHS).2])
    have h4 : (H - ε * H / 32) * (2 * S) ≤ pickandsConstWindow α (2 * S) :=
      (le_div_iff₀ (mul_pos two_pos hS_pos)).mp (by linarith [(abs_lt.mp hH2S).1])
    have hcomb : 2 * (pickandsConstWindow α S + (ε * H / 64) * S) -
        (pickandsConstWindow α (2 * S) - (ε * H / 64) * S) ≤ (3 / 16) * ε * H * S := by linarith
    change P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ) ∧ u ≤ sSup ((Y · ω) '' Icc Δ (2 * Δ))} ≤ _
    rw [heq]
    have hlin : 2 * P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 Δ)} -
        P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 (2 * Δ))} ≤
        (2 * (pickandsConstWindow α S + (ε * H / 64) * S) -
          (pickandsConstWindow α (2 * S) - (ε * H / 64) * S)) * gaussianQ u := by linarith
    exact hlin.trans (mul_le_mul_of_nonneg_right hcomb hQ_pos.le)
  have hdouble_per_j : ∑ d ∈ Finset.Ico 1 K, P.real (B 0 ∩ B d) ≤
      (3 / 8) * ε * H * S * gaussianQ u :=
    pickands_subexp_double_sum_bound hY hα0 hS_pos hr hr1 hr₁'_nn hr₁'_lt hδ
      hC_near_pos hC_far_pos
      hρ_mid' hρ_far ht hu1 htexp hB_adj
      (fun k hk hle ↦ hnear_bd S u k hS_pos hu_near_le hk hle)
      (fun a r_b hrb0 hrb1 hρb ↦ hfar_bd S a r_b u hS_pos hrb0 hrb1 hu_far_le hρb)
      hnear_small hmid_u hfar_u
  have hbonf := bonferroni_range_le hA_meas K
  have hsum1 : ∑ k ∈ Finset.range K, P.real (A k) = (K : ℝ) * P.real (A 0) := by simp [hA_shift]
  have hsum2 : ∑ j ∈ Finset.range K, ∑ k ∈ Finset.Ico (j + 1) K, P.real (A j ∩ A k) ≤
      (K : ℝ) * ((3 / 8) * ε * H * S * gaussianQ u) := by
    have hinner (j : ℕ) :
        ∑ k ∈ Finset.Ico (j + 1) K, P.real (A j ∩ A k) ≤ (3 / 8) * ε * H * S * gaussianQ u := by
      refine (Finset.sum_le_sum fun k hk ↦
        hA_inter_le j k (by have := (Finset.mem_Ico.mp hk).1; omega)).trans ?_
      have hreindex : ∑ k ∈ Finset.Ico (j + 1) K, P.real (B 0 ∩ B (k - j)) =
          ∑ d ∈ Finset.Ico 1 (K - j), P.real (B 0 ∩ B d) := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
          show K - (j + 1) = K - j - 1 by omega]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [show j + 1 + n - j = 1 + n by omega]
      rw [hreindex]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right (Nat.sub_le K j)) fun _ _ _ ↦ measureReal_nonneg).trans
        hdouble_per_j
    exact (Finset.sum_le_sum fun j _ ↦ hinner j).trans_eq (by simp)
  have hKS_lb : (1 - ε / 16) * (t * u ^ (2 / α)) ≤ (K : ℝ) * S := by
    have hK_gt : t / Δ - 1 < (K : ℝ) := by linarith [Nat.lt_floor_add_one (t / Δ)]
    have hΔ_inv : t / Δ * S = t * u ^ (2 / α) := by
      dsimp only [Δ]; rw [Real.rpow_neg hu_pos.le]
      field_simp [hS_pos.ne', (Real.rpow_pos_of_pos hu_pos (2 / α)).ne']
    have hSM : S ≤ (ε / 16) * (t * u ^ (2 / α)) := by
      have h1 : 16 * S / ε ≤ t * u ^ (2 / α) := (le_max_right _ _).trans hM
      linarith [(div_le_iff₀ hε).mp h1]
    linarith [mul_le_mul_of_nonneg_right hK_gt.le hS_pos.le]
  have hrhs_pos : 0 < pickandsPiterbargRHS 1 1 α t u :=
    pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 ht hu_pos
  have hfactor : 1 - ε ≤ (1 - (15 / 32) * ε) * (1 - ε / 16) * (1 - ε / 16) := by
    have h1 : 1 - (17 / 32) * ε ≤ (1 - (15 / 32) * ε) * (1 - ε / 16) := by
      nlinarith only [hε, hε1]
    nlinarith only [hε, hε1, h1]
  have hQ_rhs : (1 - ε / 16) * pickandsPiterbargRHS 1 1 α t u ≤
      H * (t * u ^ (2 / α)) * gaussianQ u := by
    rw [pickandsPiterbargRHS_unit_eq_gaussianQ_mul hu_pos]
    exact mul_le_mul_of_nonneg_right hmills_u.le hrhs_pos.le
  dsimp only
  rw [hA_eq_union]
  calc (1 - ε) * pickandsPiterbargRHS 1 1 α t u
      ≤ ((1 - (15 / 32) * ε) * (1 - ε / 16) * (1 - ε / 16)) * pickandsPiterbargRHS 1 1 α t u :=
          mul_le_mul_of_nonneg_right hfactor hrhs_pos.le
    _ = (1 - (15 / 32) * ε) * (1 - ε / 16) * ((1 - ε / 16) * pickandsPiterbargRHS 1 1 α t u) := by
          ring
    _ ≤ (1 - (15 / 32) * ε) * (1 - ε / 16) * (H * (t * u ^ (2 / α)) * gaussianQ u) :=
          mul_le_mul_of_nonneg_left hQ_rhs (mul_nonneg (by linarith) (by linarith))
    _ = (1 - (15 / 32) * ε) * ((1 - ε / 16) * (t * u ^ (2 / α))) * (H * gaussianQ u) := by ring
    _ ≤ (1 - (15 / 32) * ε) * ((K : ℝ) * S) * (H * gaussianQ u) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hKS_lb (by linarith)) (by positivity)
    _ = (K : ℝ) * ((H - (3 / 32) * ε * H) * S * gaussianQ u) -
          (K : ℝ) * ((3 / 8) * ε * H * S * gaussianQ u) := by ring
    _ ≤ (K : ℝ) * P.real (A 0) -
          ∑ j ∈ Finset.range K, ∑ k ∈ Finset.Ico (j + 1) K, P.real (A j ∩ A k) := by
          linarith [mul_le_mul_of_nonneg_left hA0_lb (Nat.cast_nonneg K)]
    _ ≤ P.real (⋃ k ∈ Finset.range K, A k) := by rw [← hsum1]; exact hbonf

/-- **Unit-scale sub-exponential Pickands–Piterbarg theorem**: assuming local regular variation
`ρ(t) = 1 - |t|^α + o(|t|^α)` (`0 < α ≤ 2`) and uniform far-lag separation `ρ(t) ≤ r < 1` for
`t ≥ δ > 0`, the exceedance probability `P(sup_{s ∈ [0, t]} Y(s) ≥ u)` is uniformly asymptotic to
`pickandsPiterbargRHS 1 1 α t u` over all `t > 0`, `u ≥ u₀`, `t * u ^ (2 / α) ≥ M`, and
`t ≤ exp (γ * u ^ 2)` for any `γ < (1 - r) / (2 * (1 + r))`. -/
theorem pickands_piterbarg_subexp_unit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α r δ γ : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α))
    (hr : 0 ≤ r) (hr1 : r < 1) (hδ : 0 < δ) (hρ_far : ∀ t ≥ δ, ρ t ≤ r)
    (hγ_lt : γ < (1 - r) / (2 * (1 + r))) :
    ∀ ε > 0, ∃ M > 0, ∃ u₀ ≥ (1 : ℝ), ∀ (t u : ℝ),
      0 < t → u₀ ≤ u → M ≤ t * u ^ (2 / α) → t ≤ Real.exp (γ * u ^ 2) →
      |P.real {ω | u ≤ sSup ((Y · ω) '' Set.Icc 0 t)} /
          pickandsPiterbargRHS 1 1 α t u - 1| < ε := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  intro ε hε
  obtain ⟨M₁, hM₁, u₁, hu₁, hupp⟩ := pickands_piterbarg_upper_unit hY hρ0 hα0 hα2 hloc (ε / 2)
    (half_pos hε)
  obtain ⟨S, hS, m, M₂, hM₂, u₂, hu₂, hlow⟩ :=
    pickands_piterbarg_grid_lower_subexp_unit hY hρ0 hα0 hα2 hloc hr hr1 hδ hρ_far hγ_lt
      (ε / 2) (half_pos hε)
  refine ⟨max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left _ _), max u₁ u₂,
    hu₁.trans (le_max_left _ _), fun t u ht hu hM htexp ↦ ?_⟩
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (hu₁.trans ((le_max_left _ _).trans hu))
  have hrhs_pos := pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 ht hu_pos
  have hub := hupp t u ht ((le_max_left _ _).trans hu) ((le_max_left _ _).trans hM)
  have hlb_grid := hlow t u ht ((le_max_right _ _).trans hu) ((le_max_right _ _).trans hM) htexp
  set Δ : ℝ := S * u ^ (-(2 / α))
  have hΔ_pos : 0 < Δ := mul_pos hS (Real.rpow_pos_of_pos hu_pos _)
  set K : ℕ := ⌊t / Δ⌋₊
  have hgrid_le : P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1),
      u ≤ Y ((p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2) ω} ≤
      P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 t)} := by
    refine measureReal_mono_ae_local (hY.ae_continuous.mono fun ω hω ⟨⟨k, j⟩, hge⟩ ↦ ?_)
    have hmem := dyadicGridPoint_mem_Icc hΔ_pos.le m j
    have hk_le : ((k : ℝ) + 1) * Δ ≤ t := by
      have h1 : ((k : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      have h2 : (K : ℝ) * Δ ≤ t :=
        (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg ht.le hΔ_pos.le))
      nlinarith
    exact hge.trans (le_csSup (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
      ⟨(k : ℝ) * Δ + dyadicGridPoint 0 Δ m j,
        ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le) hmem.1, by linarith [hmem.2]⟩,
        rfl⟩)
  have hlb : (1 - ε / 2) * pickandsPiterbargRHS 1 1 α t u ≤
      P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 t)} := hlb_grid.trans hgrid_le
  rw [abs_lt]
  constructor
  · linarith [(le_div_iff₀ hrhs_pos).mpr hlb]
  · linarith [(div_le_iff₀ hrhs_pos).mpr hub]

/-- **General `(v, Q)` sub-exponential Pickands–Piterbarg theorem**: for a centered stationary
Gaussian process `Y` with variance `ρ(0) = v ^ 2`, local covariance expansion
`ρ(t) = v ^ 2 * (1 - Q * |t| ^ α + o(|t| ^ α))` (`v > 0`, `Q > 0`, `0 < α ≤ 2`), and
`limsup_{t → ∞} ρ(t) < v ^ 2`, the exceedance probability `P(sup_{s ∈ [0, t]} Y(s) ≥ x)` is
uniformly asymptotic to `pickandsPiterbargRHS v Q α t x` over all `t > 0`, `x ≥ x₀`,
`t * x ^ (2 / α) ≥ M`, and `t ≤ exp (γ * (x / v) ^ 2)` for any subcritical exponent
`γ < (1 - r_∞) / (2 * (1 + r_∞))` where `r_∞ = max (limsup ρ atTop / v ^ 2) 0`. -/
theorem pickands_piterbarg_subexp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {v Q α γ : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hv : 0 < v) (hQ : 0 < Q) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hρ0 : ρ 0 = v ^ 2)
    (hloc : (fun t : ℝ ↦ ρ t - v ^ 2 * (1 - Q * |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α))
    (hlim : limsup ρ atTop < v ^ 2)
    (hγ_lt : γ < (1 - max (limsup ρ atTop / v ^ 2) 0) /
        (2 * (1 + max (limsup ρ atTop / v ^ 2) 0))) :
    ∀ ε > 0, ∃ M > 0, ∃ x₀ > 0, ∀ (t x : ℝ),
      0 < t → x₀ ≤ x → M ≤ t * x ^ (2 / α) → t ≤ Real.exp (γ * (x / v) ^ 2) →
      |P.real {ω | x ≤ sSup ((Y · ω) '' Set.Icc 0 t)} /
          pickandsPiterbargRHS v Q α t x - 1| < ε := by
  set r_inf : ℝ := max (limsup ρ atTop / v ^ 2) 0
  have hr_inf_nn : 0 ≤ r_inf := le_max_right _ _
  have hr_inf_lt : r_inf < 1 := max_lt ((div_lt_one (sq_pos_of_pos hv)).mpr hlim) zero_lt_one
  have hcont_f : ContinuousAt (fun r : ℝ ↦ (1 - r) / (2 * (1 + r))) r_inf :=
    (continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) (by linarith)
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont_f
    ((1 - r_inf) / (2 * (1 + r_inf)) - γ) (sub_pos.mpr hγ_lt)
  set r : ℝ := r_inf + min ((1 - r_inf) / 2) (η / 2)
  have hr_gt : r_inf < r := by
    have : 0 < min ((1 - r_inf) / 2) (η / 2) := lt_min (by linarith) (half_pos hη)
    linarith
  have hr_nn : 0 ≤ r := hr_inf_nn.trans hr_gt.le
  have hr_lt1 : r < 1 := by
    have : min ((1 - r_inf) / 2) (η / 2) ≤ (1 - r_inf) / 2 := min_le_left _ _
    linarith
  have hγ_r : γ < (1 - r) / (2 * (1 + r)) := by
    have hdist : dist r r_inf < η := by
      rw [Real.dist_eq, show r - r_inf = min ((1 - r_inf) / 2) (η / 2) by simp [r],
        abs_of_pos (lt_min (by linarith) (half_pos hη))]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
    have hb := hball hdist
    rw [Real.dist_eq, abs_lt] at hb; linarith
  have hlim_r : limsup ρ atTop < r * v ^ 2 := by
    have : limsup ρ atTop / v ^ 2 < r := (le_max_left _ _).trans_lt hr_gt
    exact (div_lt_iff₀ (sq_pos_of_pos hv)).mp this
  have hbd_ρ : BddBelow {a : ℝ | ∀ᶠ t in atTop, ρ t ≤ a} := ⟨-v ^ 2, fun a ha ↦ by
    obtain ⟨t, ht⟩ := ha.exists
    have h := (abs_le.mp (hY.abs_cov_le_cov_zero t)).1; rw [hρ0] at h; linarith⟩
  have hne_ρ : {a : ℝ | ∀ᶠ t in atTop, ρ t ≤ a}.Nonempty :=
    ⟨v ^ 2, .of_forall fun t ↦ by
      have h := (abs_le.mp (hY.abs_cov_le_cov_zero t)).2; rw [hρ0] at h; exact h⟩
  rw [limsup_eq] at hlim_r
  obtain ⟨a, ha_ev, ha_lt⟩ := (csInf_lt_iff hbd_ρ hne_ρ).mp hlim_r
  obtain ⟨δ₁, hδ₁⟩ := eventually_atTop.mp ha_ev
  set δ : ℝ := max δ₁ 1
  have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hρ_far_raw : ∀ t ≥ δ, ρ t ≤ r * v ^ 2 := fun t ht ↦
    (hδ₁ t ((le_max_left _ _).trans ht)).trans ha_lt.le
  set lam : ℝ := Q ^ (-(1 / α))
  have hlam : 0 < lam := Real.rpow_pos_of_pos hQ _
  have hlam_inv : lam⁻¹ = Q ^ (1 / α) := by
    simp only [lam, Real.rpow_neg hQ.le, inv_inv]
  set Y' : ℝ → Ω → ℝ := fun s ω ↦ v⁻¹ * Y (lam * s) ω
  set ρ' : ℝ → ℝ := fun s ↦ (v⁻¹) ^ 2 * ρ (lam * s)
  have hY' : IsCenteredStationaryGaussianProcess Y' P ρ' := hY.rescale v⁻¹ lam
  have hρ'0 : ρ' 0 = 1 := by simp [ρ', hρ0, hv.ne']
  have hloc' : (fun s : ℝ ↦ ρ' s - (1 - |s| ^ α)) =o[𝓝 0] (fun s : ℝ ↦ |s| ^ α) :=
    isLittleO_local_rescale hv hQ hα0 hloc
  have hρ'_far : ∀ s ≥ lam⁻¹ * δ, ρ' s ≤ r := fun s hs ↦ by
    have hls : δ ≤ lam * s := by
      have h1 := mul_le_mul_of_nonneg_left hs hlam.le
      rwa [mul_inv_cancel_left₀ hlam.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left (hρ_far_raw (lam * s) hls) (sq_nonneg v⁻¹)
    simpa [ρ', inv_pow, mul_comm r (v ^ 2), inv_mul_cancel_left₀ (pow_ne_zero 2 hv.ne')] using h2
  set γ' : ℝ := (γ + (1 - r) / (2 * (1 + r))) / 2
  have hγ'_lt : γ' < (1 - r) / (2 * (1 + r)) := by dsimp only [γ']; linarith
  have hγ_sub : 0 < γ' - γ := by dsimp only [γ']; linarith
  intro ε hε
  obtain ⟨M', hM', u₀', hu₀', hsub⟩ := pickands_piterbarg_subexp_unit hY' hρ'0 hα0 hα2 hloc'
    hr_nn hr_lt1 (mul_pos (inv_pos.mpr hlam) hδ_pos) hρ'_far hγ'_lt ε hε
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_atTop.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hγ_sub)).eventually
        (eventually_ge_atTop (Q ^ (1 / α))))
  set u₀ : ℝ := max u₀' u₁
  set M : ℝ := M' * v ^ (2 / α) / Q ^ (1 / α)
  have hQpow : 0 < Q ^ (1 / α) := Real.rpow_pos_of_pos hQ _
  have hvpow : 0 < v ^ (2 / α) := Real.rpow_pos_of_pos hv _
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨M, by positivity, v * u₀, mul_pos hv hu₀_pos, fun t x ht hx hM htexp ↦ ?_⟩
  set u : ℝ := x / v
  have hu_ge : u₀ ≤ u := (le_div_iff₀ hv).mpr (by linarith)
  have hu_ge' : u₀' ≤ u := (le_max_left _ _).trans hu_ge
  have hu_ge1 : u₁ ≤ u := (le_max_right _ _).trans hu_ge
  have ht' : 0 < Q ^ (1 / α) * t := mul_pos hQpow ht
  have hx_pos : 0 < x := lt_of_lt_of_le (mul_pos hv hu₀_pos) hx
  have hM' : M' ≤ (Q ^ (1 / α) * t) * u ^ (2 / α) := by
    have h1 : M' * v ^ (2 / α) ≤ Q ^ (1 / α) * (t * x ^ (2 / α)) := by
      have := (div_le_iff₀ hQpow).mp hM; linarith
    have hu_pow : u ^ (2 / α) = x ^ (2 / α) / v ^ (2 / α) := Real.div_rpow hx_pos.le hv.le _
    rw [hu_pow, show Q ^ (1 / α) * t * (x ^ (2 / α) / v ^ (2 / α)) =
      (Q ^ (1 / α) * (t * x ^ (2 / α))) / v ^ (2 / α) by ring, le_div_iff₀ hvpow]
    exact h1
  have ht'_exp : Q ^ (1 / α) * t ≤ Real.exp (γ' * u ^ 2) := by
    have hQexp : Q ^ (1 / α) ≤ Real.exp ((γ' - γ) * u ^ 2) := hu₁ u hu_ge1
    calc Q ^ (1 / α) * t ≤ Real.exp ((γ' - γ) * u ^ 2) * Real.exp (γ * u ^ 2) :=
          mul_le_mul hQexp htexp ht.le (Real.exp_nonneg _)
      _ = Real.exp (γ' * u ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hres := hsub (Q ^ (1 / α) * t) u ht' hu_ge' hM' ht'_exp
  rw [pickandsPiterbargRHS_rescale, ← hlam_inv,
    ← measureReal_sSup_Icc_rescale hY hv hlam ht.le] at hres
  exact hres

end SubexpUnit

end ProbabilityTheory

end
