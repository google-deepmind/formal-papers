/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

/-!
# Tight Sequences of Maps and the Fundamental Theorem of Young Measures

This module develops tightness for sequences of measurable maps, the Balder–Prokhorov fundamental
theorem of Young measures via vague compactness and disintegration of graph measures, and limit
properties of generated Young measures:

1. **Tight sequences of maps (`IsTightMapSeq`)**: defines `MeasureTheory.IsTightMapSeq` together
   with `isTightMapSeq_def`, `isTightMapSeq_iff`, stability under subsequences and continuous
   postcomposition, and coercive Markov tightness criteria (`isTightMapSeq_of_coercive_bound`,
   `isTightMapSeq_of_tendsto_cocompact`, `isTightMapSeq_of_norm_rpow_coercive`,
   `isTightMapSeq_of_integral_norm_rpow_le`).
2. **Balder–Prokhorov Fundamental Theorem (`exists_subseq_tight_youngMeasure`)**: every tight
   sequence of measurable maps into a nonempty second-countable locally compact Hausdorff standard
   Borel space over a finite Borel measure space admits a strictly increasing subsequence
   generating a Young measure `ν` against all `C₀(E, ℝ)` test functions and `L¹(μ)` weights.
3. **Closed support, lower semicontinuity, and `L^r` equi-integrable representation**:
   - `youngMeasure_ae_measure_compl_eq_zero_of_closed` and
     `youngMeasure_ae_support_subset_of_closed`: closed support inclusion for generated Young
     measures;
   - `youngMeasure_lintegral_le_liminf_of_continuous_nonneg`,
     `youngMeasure_integral_le_of_le_of_continuous_nonneg`, and
     `youngMeasure_integral_le_of_tendsto_of_continuous_nonneg`: lower semicontinuity for
     nonnegative continuous integrands;
   - `tendsto_integral_youngPairing_of_rpow_bound` and
     `tendsto_integral_youngPairing_euclidean_of_rpow_bound`: scalar and Euclidean `L^r` (`1 < r`)
     weak representation for generated Young measures under tightness.
4. **Non-vacuity and sharpness witnesses**:
   - `isTightMapSeq_rademacherWave_restrict_Icc`: tightness of oscillating Rademacher waves on
     `[0, 1]`;
   - `not_isTightMapSeq_const_nat` and `not_exists_subseq_youngMeasure_const_nat`: escape to
     infinity of `u n x = (n : ℝ)` shows tightness cannot be omitted from the fundamental theorem.

## Main declarations

- `MeasureTheory.IsTightMapSeq`, `MeasureTheory.isTightMapSeq_def`,
  `MeasureTheory.isTightMapSeq_iff`, `MeasureTheory.IsTightMapSeq.subseq`,
  `MeasureTheory.IsTightMapSeq.comp_continuous`, `MeasureTheory.isTightMapSeq_of_ae_mem_isCompact`,
  `MeasureTheory.isTightMapSeq_of_coercive_bound`,
  `MeasureTheory.isTightMapSeq_of_tendsto_cocompact`,
  `MeasureTheory.isTightMapSeq_of_norm_rpow_coercive`,
  `MeasureTheory.isTightMapSeq_of_integral_norm_rpow_le`
- `MeasureTheory.exists_subseq_tight_youngMeasure`
- `MeasureTheory.youngMeasure_ae_measure_compl_eq_zero_of_closed`,
  `MeasureTheory.youngMeasure_ae_support_subset_of_closed`,
  `MeasureTheory.youngMeasure_lintegral_le_liminf_of_continuous_nonneg`,
  `MeasureTheory.youngMeasure_integral_le_of_le_of_continuous_nonneg`,
  `MeasureTheory.youngMeasure_integral_le_of_tendsto_of_continuous_nonneg`,
  `MeasureTheory.tendsto_integral_youngPairing_of_rpow_bound`,
  `MeasureTheory.tendsto_integral_youngPairing_euclidean_of_rpow_bound`
- `MeasureTheory.isTightMapSeq_rademacherWave_restrict_Icc`,
  `MeasureTheory.not_isTightMapSeq_const_nat`,
  `MeasureTheory.not_exists_subseq_youngMeasure_const_nat`

## References

* Abhishek Chaudhary, Ujjwal Koley, Emil Wiedemann, *Dissipative measure-valued solutions and
  weak-strong uniqueness for the Euler alignment system*, arXiv:2412.09590 (2024) (source
  licensed under CC0 1.0).
-/

open Filter Function Set Topology CompactlySupportedContinuousMap ProbabilityTheory
open scoped BoundedContinuousFunction CompactlySupported ENNReal InnerProductSpace NNReal
  Topology ZeroAtInfty

public section

namespace MeasureTheory

/-! ### 1. Tight Sequences of Maps and Coercive Markov Criteria -/

section TightMapSeq

variable {α E : Type*} [MeasurableSpace α] [TopologicalSpace E]

/-- A sequence of maps `u : ℕ → α → E` is **tight** with respect to `μ : Measure α` if for every
`ε > 0` there exists a compact set `K ⊆ E` such that `μ {x | u n x ∉ K} ≤ ENNReal.ofReal ε` for
every `n : ℕ`. -/
@[expose] def IsTightMapSeq (μ : Measure α) (u : ℕ → α → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ n : ℕ, μ {x | u n x ∉ K} ≤ ENNReal.ofReal ε

/-- Definitional unfolding of `IsTightMapSeq`. -/
theorem isTightMapSeq_def (μ : Measure α) (u : ℕ → α → E) :
    IsTightMapSeq μ u =
      (∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
        ∀ n : ℕ, μ {x | u n x ∉ K} ≤ ENNReal.ofReal ε) := rfl

/-- Characterization of `IsTightMapSeq` by uniform compact tail bounds. -/
theorem isTightMapSeq_iff {μ : Measure α} {u : ℕ → α → E} :
    IsTightMapSeq μ u ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
        ∀ n : ℕ, μ {x | u n x ∉ K} ≤ ENNReal.ofReal ε := Iff.rfl

/-- Any subsequence of a tight sequence of maps is tight. -/
theorem IsTightMapSeq.subseq {μ : Measure α} {u : ℕ → α → E} (h : IsTightMapSeq μ u)
    (φ : ℕ → ℕ) : IsTightMapSeq μ (fun k ↦ u (φ k)) := fun ε hε ↦ by
  obtain ⟨K, hK, hbound⟩ := h ε hε
  exact ⟨K, hK, fun k ↦ hbound (φ k)⟩

/-- Postcomposing a tight sequence of maps with a continuous map preserves tightness. -/
theorem IsTightMapSeq.comp_continuous {F : Type*} [TopologicalSpace F] {μ : Measure α}
    {u : ℕ → α → E} (h : IsTightMapSeq μ u) {g : E → F} (hg : Continuous g) :
    IsTightMapSeq μ (fun n x ↦ g (u n x)) := fun ε hε ↦ by
  obtain ⟨K, hK, hbound⟩ := h ε hε
  refine ⟨g '' K, hK.image hg, fun n ↦ ?_⟩
  refine (measure_mono ?_).trans (hbound n)
  intro x hx hxK
  exact hx ⟨u n x, hxK, rfl⟩

/-- A sequence of maps taking values `μ`-almost everywhere in a fixed compact set `K` is tight. -/
theorem isTightMapSeq_of_ae_mem_isCompact {μ : Measure α} {u : ℕ → α → E} {K : Set E}
    (hK : IsCompact K) (hmem : ∀ n, ∀ᵐ x ∂μ, u n x ∈ K) : IsTightMapSeq μ u := fun ε _ ↦
  ⟨K, hK, fun n ↦ by
    have h0 : μ {x | u n x ∉ K} = 0 := by simpa [ae_iff] using hmem n
    simp [h0]⟩

/-- **Markov coercive tightness criterion**: if `Φ : E → ℝ` is nonnegative with compactly bounded
sublevel sets and `∫ x, Φ (u n x) ∂μ ≤ M` uniformly in `n`, then `u` is tight. -/
theorem isTightMapSeq_of_coercive_bound {μ : Measure α} {u : ℕ → α → E} {Φ : E → ℝ}
    (hΦ_nn : ∀ z, 0 ≤ Φ z)
    (hΦ_sublevel : ∀ R : ℝ, ∃ K : Set E, IsCompact K ∧ {z | Φ z ≤ R} ⊆ K)
    (hΦ_int : ∀ n, Integrable (fun x ↦ Φ (u n x)) μ)
    {M : ℝ} (hM : ∀ n, ∫ x, Φ (u n x) ∂μ ≤ M) :
    IsTightMapSeq μ u := by
  intro ε hε
  let R : ℝ := (max M 0 + 1) / ε
  have hR_pos : 0 < R := div_pos (by positivity) hε
  obtain ⟨K, hK, hsub⟩ := hΦ_sublevel R
  refine ⟨K, hK, fun n ↦ ?_⟩
  have hinc : {x | u n x ∉ K} ⊆ {x | ENNReal.ofReal R ≤ ENNReal.ofReal (Φ (u n x))} := fun x hx ↦
    ENNReal.ofReal_le_ofReal (lt_of_not_ge fun hle ↦ hx (hsub hle)).le
  have hmarkov : ENNReal.ofReal R * μ {x | ENNReal.ofReal R ≤ ENNReal.ofReal (Φ (u n x))} ≤
      ∫⁻ x, ENNReal.ofReal (Φ (u n x)) ∂μ :=
    mul_meas_ge_le_lintegral₀ (hΦ_int n).aemeasurable.ennreal_ofReal (ENNReal.ofReal R)
  have hlint : ∫⁻ x, ENNReal.ofReal (Φ (u n x)) ∂μ ≤ ENNReal.ofReal (max M 0 + 1) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hΦ_int n) (.of_forall fun _ ↦ hΦ_nn _)]
    exact ENNReal.ofReal_le_ofReal ((hM n).trans ((le_max_left M 0).trans (by linarith)))
  have hprod : ENNReal.ofReal R * μ {x | u n x ∉ K} ≤ ENNReal.ofReal R * ENNReal.ofReal ε := by
    have hRε : ENNReal.ofReal R * ENNReal.ofReal ε = ENNReal.ofReal (max M 0 + 1) := by
      rw [← ENNReal.ofReal_mul hR_pos.le, div_mul_cancel₀ _ hε.ne']
    exact hRε.symm ▸ (mul_le_mul_right (measure_mono hinc) _).trans (hmarkov.trans hlint)
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hR_pos).ne'
    ENNReal.ofReal_ne_top).mp hprod

/-- Any nonnegative coercive function `Φ : E → ℝ` tending to `+∞` along `cocompact E` with
uniformly bounded integrals `∫ Φ (u n x) ∂μ ≤ M` guarantees tightness of `u`. -/
theorem isTightMapSeq_of_tendsto_cocompact {μ : Measure α} {u : ℕ → α → E}
    {Φ : E → ℝ} (hΦ_nn : ∀ z, 0 ≤ Φ z)
    (hΦ_coerc : Tendsto Φ (cocompact E) atTop)
    (hΦ_int : ∀ n, Integrable (fun x ↦ Φ (u n x)) μ)
    {M : ℝ} (hM : ∀ n, ∫ x, Φ (u n x) ∂μ ≤ M) :
    IsTightMapSeq μ u := by
  refine isTightMapSeq_of_coercive_bound hΦ_nn (fun R ↦ ?_) hΦ_int hM
  obtain ⟨K, hK, hKsub⟩ := mem_cocompact.mp (hΦ_coerc (Ioi_mem_atTop R))
  refine ⟨K, hK, fun z (hz : Φ z ≤ R) ↦ ?_⟩
  by_contra hzK
  have hgt : R < Φ z := hKsub hzK
  linarith

end TightMapSeq

section TightMapSeqNormed

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [ProperSpace E]

/-- On a proper normed space `E`, a nonnegative function `Φ : E → ℝ` satisfying a power coercivity
estimate `‖z‖ ^ p ≤ C * (1 + Φ z)` with `0 < p` and uniformly bounded integrals forces tightness
of `u`. -/
theorem isTightMapSeq_of_norm_rpow_coercive {μ : Measure α} {u : ℕ → α → E} {Φ : E → ℝ} {p C : ℝ}
    (hp : 0 < p) (hΦ_nn : ∀ z, 0 ≤ Φ z) (hcoerc : ∀ z, ‖z‖ ^ p ≤ C * (1 + Φ z))
    (hΦ_int : ∀ n, Integrable (fun x ↦ Φ (u n x)) μ)
    {M : ℝ} (hM : ∀ n, ∫ x, Φ (u n x) ∂μ ≤ M) :
    IsTightMapSeq μ u := by
  refine isTightMapSeq_of_coercive_bound hΦ_nn (fun R ↦ ?_) hΦ_int hM
  let B : ℝ := (max (C * (1 + max R 0)) 0) ^ (1 / p)
  refine ⟨Metric.closedBall (0 : E) B, isCompact_closedBall (0 : E) B, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖z‖ ^ p ≤ max (C * (1 + max R 0)) 0 := by
    have hΦR : Φ z ≤ max R 0 := le_trans hz (le_max_left R 0)
    have hC0 : 0 ≤ C := by
      have h0 := hcoerc 0
      rw [norm_zero, Real.zero_rpow hp.ne'] at h0
      exact nonneg_of_mul_nonneg_left h0 (by linarith [hΦ_nn 0])
    exact (hcoerc z).trans ((mul_le_mul_of_nonneg_left (by linarith) hC0).trans (le_max_left _ _))
  calc ‖z‖ = (‖z‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ B := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg z) p) h1 (by positivity)

/-- Uniform `L^p` moment bounds (`0 < p`) in a proper normed space imply tightness. -/
theorem isTightMapSeq_of_integral_norm_rpow_le {μ : Measure α} {u : ℕ → α → E} {p M : ℝ}
    (hp : 0 < p) (hint : ∀ n, Integrable (fun x ↦ ‖u n x‖ ^ p) μ)
    (hM : ∀ n, ∫ x, ‖u n x‖ ^ p ∂μ ≤ M) :
    IsTightMapSeq μ u :=
  isTightMapSeq_of_norm_rpow_coercive (Φ := fun z : E ↦ ‖z‖ ^ p) (C := 1) hp
    (fun z ↦ Real.rpow_nonneg (norm_nonneg z) p)
    (fun z ↦ by rw [one_mul]; linarith) hint hM

end TightMapSeqNormed

end MeasureTheory

end

/-! ### 2. Internal Compact-Approximation and Cut-Off Helpers -/

namespace MeasureTheory

section Helpers

/-- Compactly supported Urysohn cutoff `χ : C_c(E, ℝ)` with `0 ≤ χ ≤ 1`, `χ = 1` on compact `K`,
and `tsupport χ ⊆ V` for open `V ⊇ K`. -/
private lemma exists_cc_cutoff_of_isCompact_subset_isOpen {E : Type*} [TopologicalSpace E]
    [T2Space E] [LocallyCompactSpace E] {K V : Set E} (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) :
    ∃ χ : C_c(E, ℝ), EqOn χ 1 K ∧ tsupport (χ : E → ℝ) ⊆ V ∧ ∀ z, χ z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  exact ⟨⟨g, hasCompactSupport_def.mpr hg2⟩, hg1, hg3, hg4⟩

/-- Tensor product `(x, z) ↦ g x * f z` of two compactly supported continuous functions as an
element of `C_c(α × E, ℝ)`. -/
private def tensorCC {α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    (g : C_c(α, ℝ)) (f : C_c(E, ℝ)) : C_c(α × E, ℝ) where
  toFun p := g p.1 * f p.2
  continuous_toFun := (g.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)
  hasCompactSupport' := by
    refine IsCompact.of_isClosed_subset
      (g.hasCompactSupport.prod f.hasCompactSupport) (isClosed_tsupport _) ?_
    refine closure_minimal ?_ (isClosed_tsupport _ |>.prod (isClosed_tsupport _))
    rintro ⟨x, z⟩ hxz
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hxz
    exact ⟨subset_tsupport _ hxz.1, subset_tsupport _ hxz.2⟩

/-- Uniform approximation of any `f : C₀(E, ℝ)` by a compactly supported `g : C_c(E, ℝ)`. -/
private lemma exists_cc_uniform_approx_of_zeroAtInfty {E : Type*} [TopologicalSpace E]
    [T2Space E] [LocallyCompactSpace E] (f : C₀(E, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C_c(E, ℝ), ∀ z : E, |f z - g z| ≤ ε := by
  have hmem : f ⁻¹' Metric.ball (0 : ℝ) ε ∈ cocompact E :=
    (zero_at_infty f) (Metric.ball_mem_nhds 0 hε)
  rw [mem_cocompact] at hmem
  obtain ⟨K, hK, hKsub⟩ := hmem
  obtain ⟨χ, hχ1, _, hχ01⟩ :=
    exists_cc_cutoff_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  refine ⟨f.toContinuousMap • χ, fun z ↦ ?_⟩
  change |f z - f z * χ z| ≤ ε
  by_cases hz : z ∈ K
  · rw [hχ1 hz, Pi.one_apply, mul_one, sub_self, abs_zero]
    exact hε.le
  · have hfz : |f z| < ε := by
      simpa [Metric.mem_ball, Real.dist_eq] using hKsub hz
    have h1sub : 0 ≤ 1 - χ z ∧ 1 - χ z ≤ 1 := ⟨by linarith [(hχ01 z).2], by linarith [(hχ01 z).1]⟩
    calc |f z - f z * χ z|
        = |f z| * (1 - χ z) := by
          rw [show f z - f z * χ z = f z * (1 - χ z) by ring, abs_mul, abs_of_nonneg h1sub.1]
      _ ≤ |f z| * 1 := mul_le_mul_of_nonneg_left h1sub.2 (abs_nonneg _)
      _ = |f z| := mul_one _
      _ ≤ ε := hfz.le

/-- Any `f : C_c(E, ℝ)` coerces to `C₀(E, ℝ)`. -/
private def ccToC0 {E : Type*} [TopologicalSpace E] (f : C_c(E, ℝ)) : C₀(E, ℝ) :=
  ⟨f.toContinuousMap, f.hasCompactSupport.is_zero_at_infty⟩

private lemma ccToC0_apply {E : Type*} [TopologicalSpace E] (f : C_c(E, ℝ)) (z : E) :
    ccToC0 f z = f z := rfl

/-- Pushing `μ` forward along the graph map `x ↦ (x, u x)` and integrating `F` recovers
`∫ x, F (x, u x) ∂μ`. -/
private lemma integral_graphMap {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    {μ : Measure α} {u : α → E} (hu : Measurable u) {F : α × E → ℝ} (hF : StronglyMeasurable F) :
    ∫ p, F p ∂(μ.map (fun x ↦ (x, u x))) = ∫ x, F (x, u x) ∂μ :=
  integral_map (measurable_id.prodMk hu).aemeasurable hF.aestronglyMeasurable

/-- Monotone compact exhaustion cutoff sequence `χ : ℕ → C_c(E, ℝ)` with `0 ≤ χ m ≤ 1`,
`χ m = 1` on `K m`, and `∀ z, ∃ m, ∀ k ≥ m, χ k z = 1`. -/
private lemma exists_cc_exhaustion {E : Type*} [TopologicalSpace E] [T2Space E]
    [LocallyCompactSpace E] [SecondCountableTopology E] :
    ∃ χ : ℕ → C_c(E, ℝ),
      (∀ m z, χ m z ∈ Icc (0 : ℝ) 1) ∧
      (∀ m z, χ m z ≤ χ (m + 1) z) ∧
      (∀ z : E, ∃ m : ℕ, ∀ k ≥ m, χ k z = 1) := by
  let K : CompactExhaustion E := CompactExhaustion.choice E
  have hstep : ∀ m : ℕ, ∃ ψ : C_c(E, ℝ),
      EqOn ψ 1 (K m) ∧ tsupport (ψ : E → ℝ) ⊆ interior (K (m + 1)) ∧
        ∀ z, ψ z ∈ Icc (0 : ℝ) 1 := fun m ↦
    exists_cc_cutoff_of_isCompact_subset_isOpen (K.isCompact m) isOpen_interior
      (K.subset_interior_succ m)
  choose ψ hψ1 hψsupp hψ01 using hstep
  refine ⟨ψ, hψ01, fun m z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : z ∈ tsupport (ψ m : E → ℝ)
    · have hzK : z ∈ K (m + 1) := interior_subset (hψsupp m hz)
      rw [hψ1 (m + 1) hzK, Pi.one_apply]
      exact (hψ01 m z).2
    · rw [image_eq_zero_of_notMem_tsupport hz]
      exact (hψ01 (m + 1) z).1
  · obtain ⟨m, hm⟩ := K.exists_mem z
    exact ⟨m, fun k hk ↦ hψ1 k (K.subset hk hm)⟩

/-- Compactly supported continuous cutoffs inside an open set `U` exhausting `U` on a locally
compact, second-countable Hausdorff space. -/
private lemma exists_cc_exhaustion_isOpen {E : Type*} [TopologicalSpace E] [T2Space E]
    [LocallyCompactSpace E] [SecondCountableTopology E] {U : Set E} (hU : IsOpen U) :
    ∃ χ : ℕ → C_c(E, ℝ),
      (∀ m z, χ m z ∈ Icc (0 : ℝ) 1) ∧
      (∀ m, tsupport (χ m : E → ℝ) ⊆ U) ∧
      (∀ z ∈ U, ∃ m : ℕ, χ m z = 1) := by
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let K : CompactExhaustion U := CompactExhaustion.choice U
  have hstep : ∀ m : ℕ, ∃ ψ : C_c(E, ℝ),
      EqOn ψ 1 ((Subtype.val : U → E) '' K m) ∧ tsupport (ψ : E → ℝ) ⊆ U ∧
        ∀ z, ψ z ∈ Icc (0 : ℝ) 1 := by
    intro m
    have hKc : IsCompact ((Subtype.val : U → E) '' K m) :=
      (K.isCompact m).image continuous_subtypeVal
    have hKsub : (Subtype.val : U → E) '' K m ⊆ U := by
      rintro _ ⟨y, _, rfl⟩; exact y.property
    exact exists_cc_cutoff_of_isCompact_subset_isOpen hKc hU hKsub
  choose ψ hψ1 hψsupp hψ01 using hstep
  refine ⟨ψ, hψ01, hψsupp, fun z hz ↦ ?_⟩
  obtain ⟨m, hm⟩ := K.exists_mem ⟨z, hz⟩
  exact ⟨m, hψ1 m ⟨⟨z, hz⟩, hm, rfl⟩⟩

/-- For `g : C_c(α, ℝ)` and a finite Borel measure `Γ₀` on `α × E`, `p ↦ g p.1` is integrable. -/
private lemma integrable_comp_fst_cc {α E : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace E] {Γ₀ : Measure (α × E)} [IsFiniteMeasure Γ₀]
    (g : C_c(α, ℝ)) : Integrable (fun p : α × E ↦ g p.1) Γ₀ :=
  Integrable.of_bound (g.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    ‖g.toBoundedContinuousFunction‖ (.of_forall fun p ↦
      BoundedContinuousFunction.norm_coe_le_norm g.toBoundedContinuousFunction p.1)

/-- The pairing `x ↦ h x * youngPairing (ν x) f` is `μ`-integrable for `f : C₀(E, ℝ)` and
`h ∈ L¹(μ)`. -/
private lemma integrable_mul_youngPairing_c0 {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure α} {ν : α → Measure E} (hν : IsYoungMeasure ν)
    (f : C₀(E, ℝ)) {h : α → ℝ} (hh : Integrable h μ) :
    Integrable (fun x ↦ h x * youngPairing (ν x) f) μ := by
  have hsm : StronglyMeasurable (fun x ↦ youngPairing (ν x) f) :=
    hν.stronglyMeasurable_youngPairing f.continuous.stronglyMeasurable
  refine (hh.norm.const_mul ‖f‖).mono' (hh.aestronglyMeasurable.mul hsm.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  have := hν.isProbabilityMeasure x
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm ‖f‖]
  exact mul_le_mul_of_nonneg_left (abs_youngPairing_zeroAtInfty_le (ν x) f) (abs_nonneg _)

/-- For `h ∈ L¹(μ)` and measurable `u : α → E`, `x ↦ h x * f (u x)` is `μ`-integrable for
`f : C₀(E, ℝ)`. -/
private lemma integrable_mul_comp_c0 {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure α} {u : α → E} (hu : Measurable u)
    (f : C₀(E, ℝ)) {h : α → ℝ} (hh : Integrable h μ) :
    Integrable (fun x ↦ h x * f (u x)) μ := by
  refine (hh.norm.const_mul ‖f‖).mono'
    (hh.aestronglyMeasurable.mul (f.continuous.measurable.comp hu).aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm ‖f‖]
  have hf : |f (u x)| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f.toBCF (u x)
  exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)

/-- Three-term triangle inequality helper for `ε / 3` convergence arguments. -/
private lemma abs_sub_lt_of_three_thirds {a b c d ε : ℝ}
    (h1 : |a - b| ≤ ε / 3) (h2 : |b - c| < ε / 3) (h3 : |c - d| ≤ ε / 3) :
    |a - d| < ε := by
  calc |a - d| = |(a - b) + ((b - c) + (c - d))| := by ring_nf
    _ ≤ |a - b| + (|b - c| + |c - d|) := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- Pointwise dominance bound for the difference of two real Bochner integrals. -/
private lemma abs_integral_sub_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ w : α → ℝ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (hw : Integrable w μ)
    (hpt : ∀ x, |f₁ x - f₂ x| ≤ w x) :
    |(∫ x, f₁ x ∂μ) - (∫ x, f₂ x ∂μ)| ≤ ∫ x, w x ∂μ := by
  rw [← integral_sub hf₁ hf₂]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (integral_mono (hf₁.sub hf₂).norm hw fun x ↦ ?_)
  simpa [Real.norm_eq_abs] using hpt x

/-- Over a finite measure space, `L^r` (`1 ≤ r`) norm integrability implies `L^1` integrability. -/
private lemma integrable_of_integrable_norm_rpow {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} [IsFiniteMeasure μ] {f : α → F}
    (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 1 ≤ r)
    (hrpow : Integrable (fun x ↦ ‖f x‖ ^ r) μ) : Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hrpow).mono' hf (.of_forall fun x ↦ ?_)
  change ‖f x‖ ≤ 1 + ‖f x‖ ^ r
  rcases le_or_gt ‖f x‖ 1 with hle | hgt
  · linarith [Real.rpow_nonneg (norm_nonneg (f x)) r]
  · have h1 : ‖f x‖ ≤ ‖f x‖ ^ r := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hgt.le hr
    linarith

/-- `(r, q)`-Hölder tail bound for `|(∫ f₁ ∂μ) - (∫ f₂ ∂μ)|`. -/
private lemma abs_integral_sub_le_of_enorm_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : α → ℝ} (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ)
    {r q B' K₁ K₂ : ℝ} (hpq : r.HolderConjugate q) (hB' : 0 ≤ B') (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    {A D : α → ℝ≥0∞} (hA : Measurable A) (hD : Measurable D)
    (hpt : ∀ᵐ x ∂μ, ‖f₁ x - f₂ x‖ₑ ≤ ENNReal.ofReal B' * (A x * D x))
    (hAr : (∫⁻ x, A x ^ r ∂μ) ^ (1 / r) ≤ ENNReal.ofReal K₁)
    (hDq : (∫⁻ x, D x ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal K₂) :
    |(∫ x, f₁ x ∂μ) - (∫ x, f₂ x ∂μ)| ≤ B' * (K₁ * K₂) := by
  rw [← integral_sub hf₁ hf₂]
  have henorm : ∫⁻ x, ‖f₁ x - f₂ x‖ₑ ∂μ ≤ ENNReal.ofReal (B' * (K₁ * K₂)) := by
    calc ∫⁻ x, ‖f₁ x - f₂ x‖ₑ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal B' * (A x * D x) ∂μ := lintegral_mono_ae hpt
      _ = ENNReal.ofReal B' * ∫⁻ x, A x * D x ∂μ := lintegral_const_mul _ (hA.mul hD)
      _ ≤ ENNReal.ofReal B' * ((∫⁻ x, A x ^ r ∂μ) ^ (1 / r) * (∫⁻ x, D x ^ q ∂μ) ^ (1 / q)) :=
          mul_le_mul_right (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hA.aemeasurable
            hD.aemeasurable) _
      _ ≤ ENNReal.ofReal B' * (ENNReal.ofReal K₁ * ENNReal.ofReal K₂) :=
          mul_le_mul_right (mul_le_mul' hAr hDq) _
      _ = ENNReal.ofReal (B' * (K₁ * K₂)) := by
          rw [← ENNReal.ofReal_mul hK₁, ← ENNReal.ofReal_mul hB']
  have hsub_norm : Integrable (fun x ↦ ‖f₁ x - f₂ x‖) μ := (hf₁.sub hf₂).norm
  have hnorm_le : ∫ x, ‖f₁ x - f₂ x‖ ∂μ ≤ B' * (K₁ * K₂) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB' (mul_nonneg hK₁ hK₂)),
      ofReal_integral_eq_lintegral_ofReal hsub_norm (.of_forall fun _ ↦ norm_nonneg _)]
    simpa only [ofReal_norm] using henorm
  exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans hnorm_le

end Helpers

end MeasureTheory

public section

namespace MeasureTheory

/-! ### 3. Balder–Prokhorov Fundamental Theorem of Young Measures -/

section FundamentalTheorem

variable {α E : Type*}
  [TopologicalSpace α] [T2Space α] [LocallyCompactSpace α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α]
  [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [Nonempty E]

/-- **Balder–Prokhorov Fundamental Theorem of Young Measures**: every tight sequence of measurable
maps `u : ℕ → α → E` over a finite Borel measure space `(α, μ)` into a nonempty locally compact,
second-countable Hausdorff standard Borel space `E` has a strictly increasing subsequence
`k ↦ u (φ k)` generating a Young measure `ν : α → Measure E`, in the sense that
`∫ x, h x * f (u (φ k) x) ∂μ → ∫ x, h x * youngPairing (ν x) f ∂μ` for every `f : C₀(E, ℝ)` and
every `h ∈ L¹(μ)`. -/
theorem exists_subseq_tight_youngMeasure {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → E} (hu : ∀ n, Measurable (u n)) (htight : IsTightMapSeq μ u) :
    ∃ (φ : ℕ → ℕ) (ν : α → Measure E),
      StrictMono φ ∧ IsYoungMeasure ν ∧
      ∀ (f : C₀(E, ℝ)) (h : α → ℝ), Integrable h μ →
        Tendsto (fun k ↦ ∫ x, h x * f (u (φ k) x) ∂μ)
          atTop (𝓝 (∫ x, h x * youngPairing (ν x) f ∂μ)) := by
  let Γ : ℕ → Measure (α × E) := fun n ↦ μ.map (fun x ↦ (x, u n x))
  have hΓ_mass : ∀ n, Γ n univ ≤ μ univ := fun n ↦ by
    change (μ.map (fun x ↦ (x, u n x))) univ ≤ μ univ
    rw [Measure.map_apply (measurable_id'.prodMk (hu n)) MeasurableSet.univ, Set.preimage_univ]
  obtain ⟨Γ₀, φ, _, hΓ₀_fin, _, hφ_mono, hvague⟩ :=
    exists_subseq_vague_tendsto Γ (measure_ne_top μ univ) hΓ_mass
  have hΓ₀_fst_le : ∀ g : C_c(α, ℝ), (∀ x, 0 ≤ g x) → ∫ x, g x ∂Γ₀.fst ≤ ∫ x, g x ∂μ := by
    intro g hg
    obtain ⟨χ, hχ01, _, hχ_exh⟩ := exists_cc_exhaustion (E := E)
    have hstep : ∀ m : ℕ, ∫ p, g p.1 * χ m p.2 ∂Γ₀ ≤ ∫ x, g x ∂μ := fun m ↦ by
      have hlim := hvague (tensorCC g (χ m))
      have hrewrite : ∀ k, ∫ p, tensorCC g (χ m) p ∂(Γ (φ k)) = ∫ x, g x * χ m (u (φ k) x) ∂μ :=
        fun k ↦ integral_graphMap (hu (φ k)) (tensorCC g (χ m)).continuous.stronglyMeasurable
      simp_rw [hrewrite] at hlim
      refine le_of_tendsto' hlim fun k ↦ integral_mono
        (integrable_mul_comp_c0 (hu (φ k)) (ccToC0 (χ m)) g.integrable) g.integrable fun x ↦ ?_
      exact (mul_le_mul_of_nonneg_left (hχ01 m _).2 (hg x)).trans_eq (mul_one _)
    have hmono_lim : Tendsto (fun m ↦ ∫ p, g p.1 * χ m p.2 ∂Γ₀) atTop (𝓝 (∫ p, g p.1 ∂Γ₀)) := by
      refine tendsto_integral_of_dominated_convergence (fun p ↦ g p.1)
        (fun m ↦ (tensorCC g (χ m)).continuous.aestronglyMeasurable)
        (integrable_comp_fst_cc g) (fun m ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg p.1) (hχ01 m p.2).1)]
        exact (mul_le_mul_of_nonneg_left (hχ01 m p.2).2 (hg p.1)).trans_eq (mul_one _)
      · obtain ⟨N, hN⟩ := hχ_exh p.2
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ by rw [hN m hm, mul_one]
    rw [Measure.fst, integral_map (f := (g : α → ℝ)) measurable_fst.aemeasurable
      g.continuous.aestronglyMeasurable]
    exact le_of_tendsto' hmono_lim hstep
  have hμ_le_fst : ∀ g : C_c(α, ℝ), (∀ x, 0 ≤ g x) → ∫ x, g x ∂μ ≤ ∫ x, g x ∂Γ₀.fst := by
    intro g hg
    let B : ℝ := ‖g.toBoundedContinuousFunction‖ + 1
    have hB_pos : 0 < B := by positivity
    have hg_le_B : ∀ x, g x ≤ B := fun x ↦ by
      have hx : |g x| ≤ ‖g.toBoundedContinuousFunction‖ := by
        simpa [Real.norm_eq_abs] using
          BoundedContinuousFunction.norm_coe_le_norm g.toBoundedContinuousFunction x
      linarith [le_abs_self (g x)]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK, hK_bound⟩ := htight (ε / B) (div_pos hε hB_pos)
    obtain ⟨χ, hχ1, _, hχ01⟩ :=
      exists_cc_cutoff_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
    have hlim := hvague (tensorCC g χ)
    have hrewrite : ∀ k, ∫ p, tensorCC g χ p ∂(Γ (φ k)) = ∫ x, g x * χ (u (φ k) x) ∂μ :=
      fun k ↦ integral_graphMap (hu (φ k)) (tensorCC g χ).continuous.stronglyMeasurable
    simp_rw [hrewrite] at hlim
    have hlow : ∀ k, ∫ x, g x ∂μ - ε ≤ ∫ x, g x * χ (u (φ k) x) ∂μ := fun k ↦ by
      have hgχ_int : Integrable (fun x ↦ g x * χ (u (φ k) x)) μ :=
        integrable_mul_comp_c0 (hu (φ k)) (ccToC0 χ) g.integrable
      let S : Set α := {x | u (φ k) x ∉ K}
      have hS_meas : MeasurableSet S := (hu (φ k)) hK.isClosed.measurableSet.compl
      have hdiff_le : (∫ x, g x ∂μ) - (∫ x, g x * χ (u (φ k) x) ∂μ) ≤ ε := by
        rw [← integral_sub g.integrable hgχ_int]
        calc ∫ x, (g x - g x * χ (u (φ k) x)) ∂μ
            ≤ ∫ x, S.indicator (fun _ ↦ B) x ∂μ := by
              refine integral_mono (g.integrable.sub hgχ_int)
                ((integrable_const B).indicator hS_meas) fun x ↦ ?_
              by_cases hx : u (φ k) x ∈ K
              · rw [Set.indicator_of_notMem (not_not.mpr hx), hχ1 hx, Pi.one_apply, mul_one,
                  sub_self]
              · rw [Set.indicator_of_mem hx,
                  show g x - g x * χ (u (φ k) x) = g x * (1 - χ (u (φ k) x)) by ring]
                exact (mul_le_mul_of_nonneg_left (by linarith [(hχ01 (u (φ k) x)).1])
                  (hg x)).trans ((mul_one _).trans_le (hg_le_B x))
          _ = μ.real S * B := by rw [integral_indicator_const B hS_meas, smul_eq_mul]
          _ ≤ (ε / B) * B := by
              have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_bound (φ k))
              rw [ENNReal.toReal_ofReal (div_pos hε hB_pos).le] at h1
              exact mul_le_mul_of_nonneg_right h1 hB_pos.le
          _ = ε := div_mul_cancel₀ ε hB_pos.ne'
      linarith
    have hΓ_le_fst : ∫ p, tensorCC g χ p ∂Γ₀ ≤ ∫ x, g x ∂Γ₀.fst := by
      rw [Measure.fst, integral_map (f := (g : α → ℝ)) measurable_fst.aemeasurable
        g.continuous.aestronglyMeasurable]
      exact integral_mono (tensorCC g χ).integrable (integrable_comp_fst_cc g) fun p ↦
        (mul_le_mul_of_nonneg_left (hχ01 p.2).2 (hg p.1)).trans_eq (mul_one _)
    linarith [ge_of_tendsto' hlim hlow]
  have hfst_eq : Γ₀.fst = μ := by
    have h1 : μ ≤ Γ₀.fst := by
      simpa using withDensity_le_of_integral_le_compactlySupported (ρ := μ) (ν := Γ₀.fst)
        (g := fun _ ↦ (1 : ℝ)) (.of_forall fun _ ↦ zero_le_one) (integrable_const 1)
        (fun f hf ↦ by simpa using hμ_le_fst f hf)
    have h2 : Γ₀.fst ≤ μ := by
      simpa using withDensity_le_of_integral_le_compactlySupported (ρ := Γ₀.fst) (ν := μ)
        (g := fun _ ↦ (1 : ℝ)) (.of_forall fun _ ↦ zero_le_one) (integrable_const 1)
        (fun f hf ↦ by simpa using hΓ₀_fst_le f hf)
    exact le_antisymm h2 h1
  let ν : α → Measure E := fun x ↦ Γ₀.condKernel x
  have hν : IsYoungMeasure ν := isYoungMeasure_of_isMarkovKernel Γ₀.condKernel
  have hcc_pair : ∀ (f : C_c(E, ℝ)) (g : C_c(α, ℝ)),
      Tendsto (fun k ↦ ∫ x, g x * f (u (φ k) x) ∂μ)
        atTop (𝓝 (∫ x, g x * youngPairing (ν x) f ∂μ)) := by
    intro f g
    have hlim := hvague (tensorCC g f)
    have hrewrite : ∀ k, ∫ p, tensorCC g f p ∂(Γ (φ k)) = ∫ x, g x * f (u (φ k) x) ∂μ :=
      fun k ↦ integral_graphMap (hu (φ k)) (tensorCC g f).continuous.stronglyMeasurable
    have hdis : ∫ p, tensorCC g f p ∂Γ₀ = ∫ x, g x * youngPairing (ν x) f ∂μ := by
      rw [← Γ₀.integral_condKernel (tensorCC g f).integrable, hfst_eq]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change ∫ z, g x * f z ∂(ν x) = g x * youngPairing (ν x) f
      rw [integral_const_mul, youngPairing_apply]
    simpa only [hrewrite, hdis] using hlim
  have hc0_cc : ∀ (f : C₀(E, ℝ)) (g : C_c(α, ℝ)),
      Tendsto (fun k ↦ ∫ x, g x * f (u (φ k) x) ∂μ)
        atTop (𝓝 (∫ x, g x * youngPairing (ν x) f ∂μ)) := by
    intro f g
    rw [Metric.tendsto_atTop]
    intro ε hε
    let L : ℝ := (∫ x, |g x| ∂μ) + 1
    have hL_pos : 0 < L := by
      have h0 : 0 ≤ ∫ x, |g x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
      linarith
    have hint_le_L : ∫ x, |g x| ∂μ ≤ L := by dsimp only [L]; linarith
    obtain ⟨f₀, hf₀⟩ := exists_cc_uniform_approx_of_zeroAtInfty f (ε := ε / (3 * L)) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcc_pair f₀ g) (ε / 3) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |(∫ x, g x * f (u (φ k) x) ∂μ) - (∫ x, g x * f₀ (u (φ k) x) ∂μ)| ≤ ε / 3 := by
      refine (abs_integral_sub_le_of_le (integrable_mul_comp_c0 (hu (φ k)) f g.integrable)
        (integrable_mul_comp_c0 (hu (φ k)) (ccToC0 f₀) g.integrable)
        (g.integrable.abs.mul_const (ε / (3 * L))) fun x ↦ ?_).trans ?_
      · rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hf₀ _) (abs_nonneg _)
      · rw [integral_mul_const]
        exact (mul_le_mul_of_nonneg_right hint_le_L (by positivity)).trans_eq (by field_simp)
    have h2 : |(∫ x, g x * youngPairing (ν x) f₀ ∂μ) - (∫ x, g x * youngPairing (ν x) f ∂μ)| ≤
        ε / 3 := by
      refine (abs_integral_sub_le_of_le (integrable_mul_youngPairing_c0 hν (ccToC0 f₀) g.integrable)
        (integrable_mul_youngPairing_c0 hν f g.integrable)
        (g.integrable.abs.mul_const (ε / (3 * L))) fun x ↦ ?_).trans ?_
      · have := hν.isProbabilityMeasure x
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← youngPairing_sub (φ₁ := (ccToC0 f₀ : E → ℝ)) (φ₂ := (f : E → ℝ))
          ((ccToC0 f₀).toBCF.integrable (ν x)) (f.toBCF.integrable (ν x)), youngPairing_apply]
        have hbnd := norm_integral_le_of_norm_le_const (μ := ν x)
          (C := ε / (3 * L)) (f := fun z ↦ (ccToC0 f₀) z - f z)
          (.of_forall fun z ↦ by rw [Real.norm_eq_abs, ccToC0_apply, abs_sub_comm]; exact hf₀ z)
        rwa [Real.norm_eq_abs, Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at hbnd
      · rw [integral_mul_const]
        exact (mul_le_mul_of_nonneg_right hint_le_L (by positivity)).trans_eq (by field_simp)
    have h3 : |(∫ x, g x * f₀ (u (φ k) x) ∂μ) - (∫ x, g x * youngPairing (ν x) f₀ ∂μ)| <
        ε / 3 := by simpa [Real.dist_eq] using hN k hk
    exact abs_sub_lt_of_three_thirds h1 h3 h2
  refine ⟨φ, ν, hφ_mono, hν, fun f h hh ↦ ?_⟩
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Mf : ℝ := ‖f‖ + 1
  have hMf_pos : 0 < Mf := by positivity
  obtain ⟨gfun, hg_supp, hg_err, hg_cont, _⟩ :=
    hh.exists_hasCompactSupport_integral_sub_le (ε := ε / (3 * Mf)) (by positivity)
  let g : C_c(α, ℝ) := ⟨⟨gfun, hg_cont⟩, hg_supp⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hc0_cc f g) (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |(∫ x, h x * f (u (φ k) x) ∂μ) - (∫ x, g x * f (u (φ k) x) ∂μ)| ≤ ε / 3 := by
    refine (abs_integral_sub_le_of_le (integrable_mul_comp_c0 (hu (φ k)) f hh)
      (integrable_mul_comp_c0 (hu (φ k)) f g.integrable) ((hh.sub g.integrable).norm.mul_const Mf)
      fun x ↦ ?_).trans ?_
    · rw [← sub_mul, abs_mul, Real.norm_eq_abs]
      have hle : |f (u (φ k) x)| ≤ ‖f‖ := by
        simpa [Real.norm_eq_abs] using
          BoundedContinuousFunction.norm_coe_le_norm f.toBCF (u (φ k) x)
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    · rw [integral_mul_const]
      exact (mul_le_mul_of_nonneg_right hg_err hMf_pos.le).trans_eq (by field_simp)
  have h2 : |(∫ x, g x * youngPairing (ν x) f ∂μ) - (∫ x, h x * youngPairing (ν x) f ∂μ)| ≤
      ε / 3 := by
    refine (abs_integral_sub_le_of_le (integrable_mul_youngPairing_c0 hν f g.integrable)
      (integrable_mul_youngPairing_c0 hν f hh) ((hh.sub g.integrable).norm.mul_const Mf)
      fun x ↦ ?_).trans ?_
    · have := hν.isProbabilityMeasure x
      rw [← sub_mul, abs_mul, abs_sub_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((abs_youngPairing_zeroAtInfty_le (ν x) f).trans (by linarith)) (abs_nonneg _)
    · rw [integral_mul_const]
      exact (mul_le_mul_of_nonneg_right hg_err hMf_pos.le).trans_eq (by field_simp)
  have h3 : |(∫ x, g x * f (u (φ k) x) ∂μ) - (∫ x, g x * youngPairing (ν x) f ∂μ)| < ε / 3 := by
    simpa [Real.dist_eq] using hN k hk
  exact abs_sub_lt_of_three_thirds h1 h3 h2

end FundamentalTheorem

/-! ### 4. Support Inclusion, Lower Semicontinuity, and `L^r` Representation -/

section LimitProperties

variable {α E : Type*} [MeasurableSpace α]
  [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Closed support inclusion**: if `u` generates the Young measure `ν` and `u k x ∈ A`
`μ`-almost everywhere for every `k` with `A ⊆ E` closed, then `ν x Aᶜ = 0` for `μ`-almost every
`x`. -/
theorem youngMeasure_ae_measure_compl_eq_zero_of_closed {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → E} {ν : α → Measure E} (hν : IsYoungMeasure ν)
    (hgen : ∀ (f : C₀(E, ℝ)) (h : α → ℝ), Integrable h μ →
      Tendsto (fun k ↦ ∫ x, h x * f (u k x) ∂μ)
        atTop (𝓝 (∫ x, h x * youngPairing (ν x) f ∂μ)))
    {A : Set E} (hA : IsClosed A) (huA : ∀ k, ∀ᵐ x ∂μ, u k x ∈ A) :
    ∀ᵐ x ∂μ, ν x Aᶜ = 0 := by
  obtain ⟨χ, hχ01, hχsupp, hχexh⟩ := exists_cc_exhaustion_isOpen hA.isOpen_compl
  have hzero_m : ∀ m : ℕ, ∀ᵐ x ∂μ, youngPairing (ν x) (χ m) = 0 := by
    intro m
    have hlim := hgen (ccToC0 (χ m)) (fun _ ↦ (1 : ℝ)) (integrable_const 1)
    have h0k : ∀ k, ∫ x, (1 : ℝ) * (ccToC0 (χ m)) (u k x) ∂μ = 0 := fun k ↦ by
      refine integral_eq_zero_of_ae ((huA k).mono fun x hx ↦ ?_)
      have hnot : u k x ∉ tsupport (χ m : E → ℝ) := fun hmem ↦ hχsupp m hmem hx
      simp only [one_mul, ccToC0_apply]
      exact image_eq_zero_of_notMem_tsupport hnot
    simp_rw [h0k, one_mul] at hlim
    have hint_zero : ∫ x, youngPairing (ν x) (ccToC0 (χ m)) ∂μ = 0 :=
      tendsto_nhds_unique hlim tendsto_const_nhds
    have hpair_int : Integrable (fun x ↦ youngPairing (ν x) (ccToC0 (χ m))) μ := by
      simpa only [one_mul] using
        integrable_mul_youngPairing_c0 hν (ccToC0 (χ m)) (integrable_const 1)
    have hnn : ∀ x, 0 ≤ youngPairing (ν x) (ccToC0 (χ m)) := fun x ↦
      integral_nonneg fun z ↦ (hχ01 m z).1
    exact (integral_eq_zero_iff_of_nonneg hnn hpair_int).mp hint_zero
  filter_upwards [ae_all_iff.mpr hzero_m] with x hx
  have hnull_m : ∀ m : ℕ, ν x {z | 0 < χ m z} = 0 := by
    intro m
    have := hν.isProbabilityMeasure x
    have hae : ∀ᵐ z ∂(ν x), χ m z = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z ↦ (hχ01 m z).1)
        ((ccToC0 (χ m)).toBCF.integrable (ν x))).mp (hx m)
    rw [ae_iff] at hae
    exact measure_mono_null (fun z hz ↦ ne_of_gt hz) hae
  have hcov : Aᶜ ⊆ ⋃ m : ℕ, {z | 0 < χ m z} := by
    intro z hz
    obtain ⟨m, hm⟩ := hχexh z hz
    exact mem_iUnion.mpr ⟨m, by change 0 < χ m z; rw [hm]; exact zero_lt_one⟩
  exact measure_mono_null hcov (measure_iUnion_null hnull_m)

/-- Under the hypotheses of `youngMeasure_ae_measure_compl_eq_zero_of_closed`, the topological
support `Measure.support (ν x)` is contained in `A` for `μ`-almost every `x`. -/
theorem youngMeasure_ae_support_subset_of_closed {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → E} {ν : α → Measure E} (hν : IsYoungMeasure ν)
    (hgen : ∀ (f : C₀(E, ℝ)) (h : α → ℝ), Integrable h μ →
      Tendsto (fun k ↦ ∫ x, h x * f (u k x) ∂μ)
        atTop (𝓝 (∫ x, h x * youngPairing (ν x) f ∂μ)))
    {A : Set E} (hA : IsClosed A) (huA : ∀ k, ∀ᵐ x ∂μ, u k x ∈ A) :
    ∀ᵐ x ∂μ, (ν x).support ⊆ A :=
  (youngMeasure_ae_measure_compl_eq_zero_of_closed hν hgen hA huA).mono fun _ hx ↦
    Measure.support_subset_of_isClosed hA (mem_ae_iff.mpr hx)

/-- **Extended-real lower semicontinuity for nonnegative continuous integrands**: for continuous
`Φ : E → ℝ` with `0 ≤ Φ` and measurable `η : α → ℝ` with `0 ≤ η ≤ B`, the iterated Lebesgue
integral `∫⁻ x, ∫⁻ z, ENNReal.ofReal (η x * Φ z) ∂(ν x) ∂μ` is bounded above by
`liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (η x * Φ (u k x)) ∂μ) atTop`. -/
theorem youngMeasure_lintegral_le_liminf_of_continuous_nonneg {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → E} (hu : ∀ k, Measurable (u k)) {ν : α → Measure E} (hν : IsYoungMeasure ν)
    (hgen : ∀ (f : C₀(E, ℝ)) (h : α → ℝ), Integrable h μ →
      Tendsto (fun k ↦ ∫ x, h x * f (u k x) ∂μ)
        atTop (𝓝 (∫ x, h x * youngPairing (ν x) f ∂μ)))
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ z, 0 ≤ Φ z)
    {η : α → ℝ} (hη_meas : Measurable η) (hη_nn : ∀ x, 0 ≤ η x)
    {B : ℝ} (hη_le : ∀ x, η x ≤ B) :
    ∫⁻ x, ∫⁻ z, ENNReal.ofReal (η x * Φ z) ∂(ν x) ∂μ ≤
      liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (η x * Φ (u k x)) ∂μ) atTop := by
  have hη_int : Integrable η μ :=
    Integrable.of_bound hη_meas.aestronglyMeasurable (max B 0)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hη_nn x)]
        exact (hη_le x).trans (le_max_left B 0))
  obtain ⟨χ, hχ01, hχmono, hχexh⟩ := exists_cc_exhaustion (E := E)
  let Φm : ℕ → C_c(E, ℝ) := fun m ↦
    ⟨⟨fun z ↦ χ m z * min (Φ z) (m : ℝ),
      (χ m).continuous.mul (hΦ_cont.min continuous_const)⟩,
      (χ m).hasCompactSupport.mul_right⟩
  have hΦm_nn : ∀ m z, 0 ≤ Φm m z := fun m z ↦
    mul_nonneg (hχ01 m z).1 (le_min (hΦ_nn z) (Nat.cast_nonneg m))
  have hΦm_le : ∀ m z, Φm m z ≤ Φ z := fun m z ↦ by
    calc χ m z * min (Φ z) (m : ℝ)
        ≤ 1 * min (Φ z) (m : ℝ) :=
          mul_le_mul_of_nonneg_right (hχ01 m z).2 (le_min (hΦ_nn z) (Nat.cast_nonneg m))
      _ = min (Φ z) (m : ℝ) := one_mul _
      _ ≤ Φ z := min_le_left _ _
  have hstep : ∀ m : ℕ,
      ∫⁻ x, ∫⁻ z, ENNReal.ofReal (η x * Φm m z) ∂(ν x) ∂μ ≤
        liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (η x * Φ (u k x)) ∂μ) atTop := by
    intro m
    have hlim := hgen (ccToC0 (Φm m)) η hη_int
    have hlim_enn : Tendsto (fun k ↦ ENNReal.ofReal (∫ x, η x * Φm m (u k x) ∂μ))
        atTop (𝓝 (ENNReal.ofReal (∫ x, η x * youngPairing (ν x) (Φm m) ∂μ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hlim
    have hinner_eq : ∀ x,
        ∫⁻ z, ENNReal.ofReal (η x * Φm m z) ∂(ν x) =
          ENNReal.ofReal (η x * youngPairing (ν x) (Φm m)) := fun x ↦ by
      have := hν.isProbabilityMeasure x
      have hint_z : Integrable (fun z ↦ η x * Φm m z) (ν x) :=
        ((ccToC0 (Φm m)).toBCF.integrable (ν x)).const_mul (η x)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z
        (.of_forall fun z ↦ mul_nonneg (hη_nn x) (hΦm_nn m z)),
        integral_const_mul, youngPairing_apply]
    have hlhs_eq : ∫⁻ x, ∫⁻ z, ENNReal.ofReal (η x * Φm m z) ∂(ν x) ∂μ =
        ENNReal.ofReal (∫ x, η x * youngPairing (ν x) (Φm m) ∂μ) := by
      simp_rw [hinner_eq]
      exact (ofReal_integral_eq_lintegral_ofReal
        (integrable_mul_youngPairing_c0 hν (ccToC0 (Φm m)) hη_int)
        (.of_forall fun x ↦ mul_nonneg (hη_nn x)
          (integral_nonneg fun z ↦ hΦm_nn m z))).symm
    rw [hlhs_eq, ← hlim_enn.liminf_eq]
    refine liminf_le_liminf (.of_forall fun k ↦ ?_)
    have hΦm_int_k : Integrable (fun x ↦ η x * Φm m (u k x)) μ :=
      integrable_mul_comp_c0 (hu k) (ccToC0 (Φm m)) hη_int
    rw [ofReal_integral_eq_lintegral_ofReal hΦm_int_k
      (.of_forall fun x ↦ mul_nonneg (hη_nn x) (hΦm_nn m (u k x)))]
    exact lintegral_mono fun x ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hΦm_le m (u k x)) (hη_nn x))
  have hsup_eq : ∀ x z, ⨆ m : ℕ, ENNReal.ofReal (η x * Φm m z) = ENNReal.ofReal (η x * Φ z) :=
    fun x z ↦ by
    refine le_antisymm (iSup_le fun m ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hΦm_le m z) (hη_nn x))) ?_
    obtain ⟨m₀, hm₀⟩ := hχexh z
    obtain ⟨m₁, hm₁⟩ := exists_nat_ge (Φ z)
    let m : ℕ := max m₀ m₁
    have hEq : Φm m z = Φ z := by
      change χ m z * min (Φ z) (m : ℝ) = Φ z
      rw [hm₀ m (le_max_left m₀ m₁), one_mul,
        min_eq_left (hm₁.trans (Nat.cast_le.mpr (le_max_right m₀ m₁)))]
    exact le_iSup_of_le m (by rw [hEq])
  have hmono_x : ∀ x z, Monotone (fun m ↦ ENNReal.ofReal (η x * Φm m z)) := fun x z ↦
    monotone_nat_of_le_succ fun m ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul (hχmono m z) (min_le_min_left (Φ z) (Nat.cast_le.mpr (Nat.le_succ m)))
        (le_min (hΦ_nn z) (Nat.cast_nonneg m)) (hχ01 (m + 1) z).1) (hη_nn x))
  have hlint_sup_inner : ∀ x, ∫⁻ z, ENNReal.ofReal (η x * Φ z) ∂(ν x) =
      ⨆ m : ℕ, ∫⁻ z, ENNReal.ofReal (η x * Φm m z) ∂(ν x) := fun x ↦ by
    simp_rw [← hsup_eq x]
    exact lintegral_iSup (fun m ↦ ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Φm m).continuous.measurable)) (fun m n hmn z ↦ hmono_x x z hmn)
  simp_rw [hlint_sup_inner]
  rw [lintegral_iSup]
  · exact iSup_le hstep
  · intro m
    have hmeas_prod : Measurable (fun p : α × E ↦ ENNReal.ofReal (η p.1 * Φm m p.2)) :=
      ENNReal.measurable_ofReal.comp
        ((hη_meas.comp measurable_fst).mul ((Φm m).continuous.measurable.comp measurable_snd))
    simpa only [IsYoungMeasure.toKernel_apply] using
      hmeas_prod.lintegral_kernel_prod_right' (κ := hν.toKernel)
  · exact fun m n hmn x ↦ lintegral_mono fun z ↦ hmono_x x z hmn

/-- **Real lower semicontinuity under a uniform upper bound**: if `Φ : E → ℝ` is continuous and
nonnegative, `η : α → ℝ` is measurable with `0 ≤ η ≤ B`, and `∫ x, η x * Φ (u k x) ∂μ ≤ M` with
integrability for every `k`, then `η x = 0 ∨ Integrable Φ (ν x)` for `μ`-a.e. `x`,
`x ↦ η x * youngPairing (ν x) Φ` is `μ`-integrable, and
`∫ x, η x * youngPairing (ν x) Φ ∂μ ≤ M`. -/
theorem youngMeasure_integral_le_of_le_of_continuous_nonneg {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → E} (hu : ∀ k, Measurable (u k)) {ν : α → Measure E} (hν : IsYoungMeasure ν)
    (hgen : ∀ (f : C₀(E, ℝ)) (h : α → ℝ), Integrable h μ →
      Tendsto (fun k ↦ ∫ x, h x * f (u k x) ∂μ)
        atTop (𝓝 (∫ x, h x * youngPairing (ν x) f ∂μ)))
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ z, 0 ≤ Φ z)
    {η : α → ℝ} (hη_meas : Measurable η) (hη_nn : ∀ x, 0 ≤ η x)
    {B M : ℝ} (hη_le : ∀ x, η x ≤ B)
    (hint : ∀ k, Integrable (fun x ↦ η x * Φ (u k x)) μ)
    (hM : ∀ k, ∫ x, η x * Φ (u k x) ∂μ ≤ M) :
    (∀ᵐ x ∂μ, η x = 0 ∨ Integrable Φ (ν x)) ∧
      Integrable (fun x ↦ η x * youngPairing (ν x) Φ) μ ∧
      ∫ x, η x * youngPairing (ν x) Φ ∂μ ≤ M := by
  have hM_nn : 0 ≤ M := (integral_nonneg fun x ↦ mul_nonneg (hη_nn x) (hΦ_nn (u 0 x))).trans (hM 0)
  have hlsc := youngMeasure_lintegral_le_liminf_of_continuous_nonneg hu hν hgen hΦ_cont hΦ_nn
    hη_meas hη_nn hη_le
  have hliminf_le : liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (η x * Φ (u k x)) ∂μ) atTop ≤
      ENNReal.ofReal M := by
    refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨k, hk⟩ := hb.exists
    rw [← ofReal_integral_eq_lintegral_ofReal (hint k)
      (.of_forall fun x ↦ mul_nonneg (hη_nn x) (hΦ_nn (u k x)))] at hk
    exact hk.trans (ENNReal.ofReal_le_ofReal (hM k))
  have htot_le : ∫⁻ x, ∫⁻ z, ENNReal.ofReal (η x * Φ z) ∂(ν x) ∂μ ≤ ENNReal.ofReal M :=
    hlsc.trans hliminf_le
  have htot_lt : ∫⁻ x, ∫⁻ z, ENNReal.ofReal (η x * Φ z) ∂(ν x) ∂μ < ∞ :=
    htot_le.trans_lt ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x ∂μ, ∫⁻ z, ENNReal.ofReal (η x * Φ z) ∂(ν x) < ∞ :=
    ae_lt_top' (by
      have hmeas_prod : Measurable (fun p : α × E ↦ ENNReal.ofReal (η p.1 * Φ p.2)) :=
        ENNReal.measurable_ofReal.comp
          ((hη_meas.comp measurable_fst).mul (hΦ_cont.measurable.comp measurable_snd))
      simpa only [IsYoungMeasure.toKernel_apply] using
        (hmeas_prod.lintegral_kernel_prod_right' (κ := hν.toKernel)).aemeasurable) htot_lt.ne
  have hae_int : ∀ᵐ x ∂μ, η x = 0 ∨ Integrable Φ (ν x) := by
    filter_upwards [hae_fin] with x hx
    rcases eq_or_lt_of_le (hη_nn x) with h0 | hpos
    · exact Or.inl h0.symm
    · refine Or.inr ?_
      have hconst : ∫⁻ z, ENNReal.ofReal (η x * Φ z) ∂(ν x) =
          ENNReal.ofReal (η x) * ∫⁻ z, ENNReal.ofReal (Φ z) ∂(ν x) := by
        simp_rw [ENNReal.ofReal_mul (hη_nn x)]
        exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hΦ_cont.measurable)
      rw [hconst, ENNReal.mul_lt_top_iff] at hx
      have hΦ_lt : ∫⁻ z, ENNReal.ofReal (Φ z) ∂(ν x) < ∞ := by
        rcases hx with ⟨_, h2⟩ | h0 | h0
        · exact h2
        · exact absurd h0 (ENNReal.ofReal_pos.mpr hpos).ne'
        · rw [h0]; exact ENNReal.zero_lt_top
      exact ⟨hΦ_cont.aestronglyMeasurable,
        by simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (hΦ_nn _)] using hΦ_lt⟩
  have hsm_pair : StronglyMeasurable (fun x ↦ η x * youngPairing (ν x) Φ) :=
    hη_meas.stronglyMeasurable.mul (hν.stronglyMeasurable_youngPairing hΦ_cont.stronglyMeasurable)
  have hae_eq : ∀ᵐ x ∂μ,
      ENNReal.ofReal (η x * youngPairing (ν x) Φ) = ∫⁻ z, ENNReal.ofReal (η x * Φ z) ∂(ν x) := by
    filter_upwards [hae_int] with x hx
    rcases hx with h0 | hΦx
    · simp [h0]
    · rw [← ofReal_integral_eq_lintegral_ofReal (hΦx.const_mul (η x))
        (.of_forall fun z ↦ mul_nonneg (hη_nn x) (hΦ_nn z)), integral_const_mul, youngPairing_apply]
  have hpair_lint : ∫⁻ x, ENNReal.ofReal (η x * youngPairing (ν x) Φ) ∂μ ≤ ENNReal.ofReal M := by
    rwa [lintegral_congr_ae hae_eq]
  have hpair_nn : ∀ x, 0 ≤ η x * youngPairing (ν x) Φ := fun x ↦
    mul_nonneg (hη_nn x) (integral_nonneg hΦ_nn)
  have hpair_int : Integrable (fun x ↦ η x * youngPairing (ν x) Φ) μ :=
    ⟨hsm_pair.aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (hpair_nn _)] using
        hpair_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have hint_le : ∫ x, η x * youngPairing (ν x) Φ ∂μ ≤ M := by
    rwa [← ENNReal.ofReal_le_ofReal_iff hM_nn,
      ofReal_integral_eq_lintegral_ofReal hpair_int (.of_forall hpair_nn)]
  exact ⟨hae_int, hpair_int, hint_le⟩

/-- **Real lower semicontinuity along a convergent integral sequence**: if
`∫ x, η x * Φ (u k x) ∂μ → L` with `Φ ≥ 0` continuous and `0 ≤ η ≤ B` measurable, then
`∫ x, η x * youngPairing (ν x) Φ ∂μ ≤ L`. -/
theorem youngMeasure_integral_le_of_tendsto_of_continuous_nonneg {μ : Measure α}
    [IsFiniteMeasure μ] {u : ℕ → α → E} (hu : ∀ k, Measurable (u k)) {ν : α → Measure E}
    (hν : IsYoungMeasure ν)
    (hgen : ∀ (f : C₀(E, ℝ)) (h : α → ℝ), Integrable h μ →
      Tendsto (fun k ↦ ∫ x, h x * f (u k x) ∂μ)
        atTop (𝓝 (∫ x, h x * youngPairing (ν x) f ∂μ)))
    {Φ : E → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ z, 0 ≤ Φ z)
    {η : α → ℝ} (hη_meas : Measurable η) (hη_nn : ∀ x, 0 ≤ η x)
    {B L : ℝ} (hη_le : ∀ x, η x ≤ B)
    (hint : ∀ k, Integrable (fun x ↦ η x * Φ (u k x)) μ)
    (htend : Tendsto (fun k ↦ ∫ x, η x * Φ (u k x) ∂μ) atTop (𝓝 L)) :
    (∀ᵐ x ∂μ, η x = 0 ∨ Integrable Φ (ν x)) ∧
      Integrable (fun x ↦ η x * youngPairing (ν x) Φ) μ ∧
      ∫ x, η x * youngPairing (ν x) Φ ∂μ ≤ L := by
  have hL_nn : 0 ≤ L :=
    ge_of_tendsto' htend fun k ↦ integral_nonneg fun x ↦ mul_nonneg (hη_nn x) (hΦ_nn (u k x))
  have hlsc := youngMeasure_lintegral_le_liminf_of_continuous_nonneg hu hν hgen hΦ_cont hΦ_nn
    hη_meas hη_nn hη_le
  have hlim_enn : Tendsto (fun k ↦ ∫⁻ x, ENNReal.ofReal (η x * Φ (u k x)) ∂μ)
      atTop (𝓝 (ENNReal.ofReal L)) := by
    have heq : (fun k ↦ ∫⁻ x, ENNReal.ofReal (η x * Φ (u k x)) ∂μ) =
        fun k ↦ ENNReal.ofReal (∫ x, η x * Φ (u k x) ∂μ) :=
      funext fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hint k)
        (.of_forall fun x ↦ mul_nonneg (hη_nn x) (hΦ_nn (u k x)))).symm
    exact heq ▸ (ENNReal.continuous_ofReal.tendsto L).comp htend
  rw [hlim_enn.liminf_eq] at hlsc
  obtain ⟨M, hM⟩ := htend.isBoundedUnder_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hM
  let M' : ℝ := max M (Finset.sup' (Finset.range (N + 1)) (by simp)
    fun k ↦ ∫ x, η x * Φ (u k x) ∂μ)
  have hM' : ∀ k, ∫ x, η x * Φ (u k x) ∂μ ≤ M' := fun k ↦ by
    by_cases hk : N ≤ k
    · exact (hN k hk).trans (le_max_left _ _)
    · exact (Finset.le_sup' (f := fun j ↦ ∫ x, η x * Φ (u j x) ∂μ)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  obtain ⟨hae_int, hpair_int, _⟩ := youngMeasure_integral_le_of_le_of_continuous_nonneg
    hu hν hgen hΦ_cont hΦ_nn hη_meas hη_nn hη_le hint hM'
  have hpair_nn : ∀ x, 0 ≤ η x * youngPairing (ν x) Φ := fun x ↦
    mul_nonneg (hη_nn x) (integral_nonneg hΦ_nn)
  have hae_eq : ∀ᵐ x ∂μ,
      ENNReal.ofReal (η x * youngPairing (ν x) Φ) = ∫⁻ z, ENNReal.ofReal (η x * Φ z) ∂(ν x) := by
    filter_upwards [hae_int] with x hx
    rcases hx with h0 | hΦx
    · simp [h0]
    · rw [← ofReal_integral_eq_lintegral_ofReal (hΦx.const_mul (η x))
        (.of_forall fun z ↦ mul_nonneg (hη_nn x) (hΦ_nn z)), integral_const_mul, youngPairing_apply]
  have hint_le : ∫ x, η x * youngPairing (ν x) Φ ∂μ ≤ L := by
    rwa [← ENNReal.ofReal_le_ofReal_iff hL_nn,
      ofReal_integral_eq_lintegral_ofReal hpair_int (.of_forall hpair_nn),
      lintegral_congr_ae hae_eq]
  exact ⟨hae_int, hpair_int, hint_le⟩

/-- **Scalar `L^r` (`1 < r`) equi-integrable weak representation**: if `u` is tight, generates the
Young measure `ν`, and `g : E → ℝ` is continuous with uniform `L^r` bound
`∫ x, |g (u k x)| ^ r ∂μ ≤ M`, then:
1. `g` is `ν x`-integrable for `μ`-a.e. `x`,
2. `x ↦ |youngPairing (ν x) g| ^ r` is `μ`-integrable with integral `≤ M`, and
3. for every bounded measurable weight `ψ : α → ℝ`,
   `∫ x, ψ x * g (u k x) ∂μ → ∫ x, ψ x * youngPairing (ν x) g ∂μ`. -/
theorem tendsto_integral_youngPairing_of_rpow_bound {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → E} (hu : ∀ k, Measurable (u k)) (htight : IsTightMapSeq μ u)
    {ν : α → Measure E} (hν : IsYoungMeasure ν)
    (hgen : ∀ (f : C₀(E, ℝ)) (h : α → ℝ), Integrable h μ →
      Tendsto (fun k ↦ ∫ x, h x * f (u k x) ∂μ)
        atTop (𝓝 (∫ x, h x * youngPairing (ν x) f ∂μ)))
    {g : E → ℝ} (hg : Continuous g) {r M : ℝ} (hr : 1 < r)
    (hint : ∀ k, Integrable (fun x ↦ |g (u k x)| ^ r) μ)
    (hM : ∀ k, ∫ x, |g (u k x)| ^ r ∂μ ≤ M) :
    (∀ᵐ x ∂μ, Integrable g (ν x)) ∧
      Integrable (fun x ↦ |youngPairing (ν x) g| ^ r) μ ∧
      ∫ x, |youngPairing (ν x) g| ^ r ∂μ ≤ M ∧
      ∀ (ψ : α → ℝ), AEStronglyMeasurable ψ μ → (∃ B : ℝ, ∀ᵐ x ∂μ, |ψ x| ≤ B) →
        Tendsto (fun k ↦ ∫ x, ψ x * g (u k x) ∂μ)
          atTop (𝓝 (∫ x, ψ x * youngPairing (ν x) g ∂μ)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr_ge : 1 ≤ r := hr.le
  have hM_nn : 0 ≤ M :=
    (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) r).trans (hM 0)
  have hgr_cont : Continuous (fun z : E ↦ |g z| ^ r) := hg.abs.rpow_const fun _ ↦ Or.inr hr_pos.le
  have hgr_nn : ∀ z : E, 0 ≤ |g z| ^ r := fun z ↦ Real.rpow_nonneg (abs_nonneg _) r
  obtain ⟨hae_r, hpair_r_int, hpair_r_le⟩ :=
    youngMeasure_integral_le_of_le_of_continuous_nonneg hu hν hgen hgr_cont hgr_nn
      (η := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one) (B := 1) (fun _ ↦ le_rfl)
      (fun k ↦ by simpa only [one_mul] using hint k)
      (fun k ↦ by simpa only [one_mul] using hM k)
  have hae_r' : ∀ᵐ x ∂μ, Integrable (fun z ↦ |g z| ^ r) (ν x) :=
    hae_r.mono fun _ hx ↦ hx.resolve_left one_ne_zero
  simp only [one_mul] at hpair_r_int hpair_r_le
  have hae_g_int : ∀ᵐ x ∂μ, Integrable g (ν x) := by
    filter_upwards [hae_r'] with x hx
    have := hν.isProbabilityMeasure x
    exact integrable_of_integrable_norm_rpow hg.aestronglyMeasurable hr_ge
      (by simpa only [Real.norm_eq_abs] using hx)
  have hae_jensen :
      ∀ᵐ x ∂μ, |youngPairing (ν x) g| ^ r ≤ youngPairing (ν x) (fun z ↦ |g z| ^ r) := by
    filter_upwards [hae_g_int, hae_r'] with x hgx hgrx
    have := hν.isProbabilityMeasure x
    have h1 : |youngPairing (ν x) g| ≤ youngPairing (ν x) (fun z ↦ |g z|) := by
      simpa only [youngPairing_apply, Real.norm_eq_abs] using norm_integral_le_integral_norm g
    have h2 : (youngPairing (ν x) (fun z ↦ |g z|)) ^ r ≤
        youngPairing (ν x) (fun z ↦ |g z| ^ r) := by
      have hconv := (convexOn_rpow hr_ge).map_integral_le
        (continuous_id.rpow_const fun _ ↦ Or.inr hr_pos.le).continuousOn
        isClosed_Ici (.of_forall fun z ↦ abs_nonneg (g z)) hgx.abs hgrx
      simpa only [youngPairing_apply, Function.comp_def] using hconv
    exact (Real.rpow_le_rpow (abs_nonneg _) h1 hr_pos.le).trans h2
  have hsm_g : StronglyMeasurable (fun x ↦ youngPairing (ν x) g) :=
    hν.stronglyMeasurable_youngPairing hg.stronglyMeasurable
  have habs_r_int : Integrable (fun x ↦ |youngPairing (ν x) g| ^ r) μ := by
    refine hpair_r_int.mono'
      (((continuous_abs.comp_stronglyMeasurable hsm_g).measurable.pow_const
        r).aestronglyMeasurable) ?_
    filter_upwards [hae_jensen] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
    exact hx
  have habs_r_le : ∫ x, |youngPairing (ν x) g| ^ r ∂μ ≤ M :=
    (integral_mono_ae habs_r_int hpair_r_int hae_jensen).trans hpair_r_le
  refine ⟨hae_g_int, habs_r_int, habs_r_le, fun ψ hψ_meas ⟨B, hψ_le⟩ ↦ ?_⟩
  let B' : ℝ := max B 0 + 1
  have hB'_pos : 0 < B' := by positivity
  have hψ_le' : ∀ᵐ x ∂μ, |ψ x| ≤ B' :=
    hψ_le.mono fun x hx ↦ hx.trans ((le_max_left B 0).trans (by linarith))
  have hψ_int : Integrable ψ μ :=
    Integrable.of_bound hψ_meas B' (hψ_le'.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  let q : ℝ := r.conjExponent
  have hpq : r.HolderConjugate q := Real.HolderConjugate.conjExponent hr
  have hq_gt : 1 < q := hpq.symm.lt
  have hq_pos : 0 < q := hpq.symm.pos
  have hinv_q_pos : 0 < 1 / q := div_pos zero_lt_one hq_pos
  have hu_g_int : ∀ k, Integrable (fun x ↦ g (u k x)) μ := fun k ↦
    integrable_of_integrable_norm_rpow (f := fun x ↦ g (u k x))
      (hg.measurable.comp (hu k)).aestronglyMeasurable hr_ge
      (by simpa only [Real.norm_eq_abs] using hint k)
  have hψg_u_int : ∀ k, Integrable (fun x ↦ ψ x * g (u k x)) μ := fun k ↦
    (hu_g_int k).bdd_mul hψ_meas (hψ_le'.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have hpair_g_int : Integrable (fun x ↦ youngPairing (ν x) g) μ :=
    integrable_of_integrable_norm_rpow hsm_g.aestronglyMeasurable hr_ge
      (by simpa only [Real.norm_eq_abs] using habs_r_int)
  have hψg_ν_int : Integrable (fun x ↦ ψ x * youngPairing (ν x) g) μ :=
    hpair_g_int.bdd_mul hψ_meas (hψ_le'.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := B' * (M + 1) ^ (1 / r)
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := (ε / (3 * C)) ^ q
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) q
  have hδ_inv_q : (ENNReal.ofReal δ) ^ (1 / q) = ENNReal.ofReal (ε / (3 * C)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hδ_pos.le hinv_q_pos.le]
    congr 1; dsimp only [δ]
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
  obtain ⟨K, hK, hK_bound⟩ := htight δ hδ_pos
  obtain ⟨χ, hχ1, _, hχ01⟩ :=
    exists_cc_cutoff_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let χ0 : C₀(E, ℝ) := ccToC0 χ
  let gχ_cc : C_c(E, ℝ) :=
    ⟨⟨fun z ↦ χ z * g z, χ.continuous.mul hg⟩, χ.hasCompactSupport.mul_right⟩
  let gχ : C₀(E, ℝ) := ccToC0 gχ_cc
  have hχ_tail : ∫⁻ x, ∫⁻ z, ENNReal.ofReal (1 - χ z) ∂(ν x) ∂μ ≤ ENNReal.ofReal δ := by
    have hlim0 := (hgen χ0 (fun _ ↦ (1 : ℝ)) (integrable_const 1)).const_sub (∫ _, (1 : ℝ) ∂μ)
    have hχ0_ν_int : Integrable (fun x ↦ youngPairing (ν x) χ0) μ := by
      simpa only [one_mul] using integrable_mul_youngPairing_c0 hν χ0 (integrable_const 1)
    have h1sub_ν_int : Integrable (fun x ↦ 1 - youngPairing (ν x) χ0) μ :=
      (integrable_const 1).sub hχ0_ν_int
    have hstep_δ : ∀ k, (∫ _, (1 : ℝ) ∂μ) - ∫ x, (1 : ℝ) * χ0 (u k x) ∂μ ≤ δ := fun k ↦ by
      have hχ_uk : Integrable (fun x ↦ χ (u k x)) μ :=
        (integrable_mul_comp_c0 (hu k) χ0 (integrable_const 1)).congr
          (.of_forall fun x ↦ one_mul _)
      have hS_meas : MeasurableSet {x | u k x ∉ K} := (hu k) hK.isClosed.measurableSet.compl
      simp only [one_mul]
      change (∫ _, (1 : ℝ) ∂μ) - ∫ x, χ (u k x) ∂μ ≤ δ
      rw [← integral_sub (integrable_const 1) hχ_uk]
      calc ∫ x, (1 - χ (u k x)) ∂μ
          ≤ ∫ x, ({x | u k x ∉ K}).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
            refine integral_mono ((integrable_const 1).sub hχ_uk)
              ((integrable_const (1 : ℝ)).indicator hS_meas) fun x ↦ ?_
            by_cases hx : u k x ∈ K
            · simp [hx, hχ1 hx]
            · rw [Set.indicator_of_mem hx]
              linarith [(hχ01 (u k x)).1]
        _ = μ.real {x | u k x ∉ K} := by
            rw [integral_indicator_const (1 : ℝ) hS_meas, smul_eq_mul, mul_one]
        _ ≤ δ := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_bound k)
            rwa [ENNReal.toReal_ofReal hδ_pos.le] at h1
    have hlim_le : ∫ x, (1 - youngPairing (ν x) χ0) ∂μ ≤ δ := by
      have heq : (∫ _, (1 : ℝ) ∂μ) - ∫ x, (1 : ℝ) * youngPairing (ν x) χ0 ∂μ =
          ∫ x, (1 - youngPairing (ν x) χ0) ∂μ := by
        simp only [one_mul]
        exact (integral_sub (integrable_const 1) hχ0_ν_int).symm
      exact heq ▸ le_of_tendsto' hlim0 hstep_δ
    have hpair_1sub : ∀ x, youngPairing (ν x) (fun z ↦ 1 - χ z) = 1 - youngPairing (ν x) χ0 := by
      intro x
      have := hν.isProbabilityMeasure x
      have hχ_z : Integrable (fun z ↦ χ z) (ν x) := χ0.toBCF.integrable (ν x)
      rw [youngPairing_sub (integrable_const 1) hχ_z, youngPairing_const]
      rfl
    have hinner : ∀ x, ∫⁻ z, ENNReal.ofReal (1 - χ z) ∂(ν x) =
        ENNReal.ofReal (1 - youngPairing (ν x) χ0) := fun x ↦ by
      have := hν.isProbabilityMeasure x
      have hz_int : Integrable (fun z ↦ 1 - χ z) (ν x) :=
        (integrable_const 1).sub (χ0.toBCF.integrable (ν x))
      rw [← ofReal_integral_eq_lintegral_ofReal hz_int
        (.of_forall fun z ↦ sub_nonneg.mpr (hχ01 z).2), ← youngPairing_apply, hpair_1sub x]
    have hnn_x : ∀ x, 0 ≤ 1 - youngPairing (ν x) χ0 := fun x ↦
      hpair_1sub x ▸ integral_nonneg fun z ↦ sub_nonneg.mpr (hχ01 z).2
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal h1sub_ν_int (.of_forall hnn_x)]
    exact ENNReal.ofReal_le_ofReal hlim_le
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hgen gχ ψ hψ_int) (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hBC_eq : B' * ((M + 1) ^ (1 / r) * (ε / (3 * C))) = ε / 3 := by dsimp only [C]; field_simp
  have h1 : |(∫ x, ψ x * g (u k x) ∂μ) - (∫ x, ψ x * gχ (u k x) ∂μ)| ≤ ε / 3 := by
    have hS_meas : MeasurableSet {x | u k x ∉ K} := (hu k) hK.isClosed.measurableSet.compl
    have hA_u : Measurable (fun x ↦ ENNReal.ofReal |g (u k x)|) :=
      ENNReal.measurable_ofReal.comp (hg.abs.measurable.comp (hu k))
    have hD_u : Measurable ({x | u k x ∉ K}.indicator (1 : α → ℝ≥0∞)) :=
      (measurable_const : Measurable (1 : α → ℝ≥0∞)).indicator hS_meas
    refine (abs_integral_sub_le_of_enorm_mul_le (hψg_u_int k)
      (integrable_mul_comp_c0 (hu k) gχ hψ_int) hpq hB'_pos.le (by positivity) (by positivity)
      hA_u hD_u ?_ ?_ ?_).trans_eq hBC_eq
    · filter_upwards [hψ_le'] with x hx
      rw [← mul_sub, Real.eNorm_eq_ofReal_abs]
      change ENNReal.ofReal |ψ x * (g (u k x) - χ (u k x) * g (u k x))| ≤ _
      by_cases hmem : u k x ∈ K
      · rw [hχ1 hmem, Pi.one_apply, one_mul, sub_self, mul_zero, abs_zero, ENNReal.ofReal_zero]
        exact zero_le
      · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
          show g (u k x) - χ (u k x) * g (u k x) = (1 - χ (u k x)) * g (u k x) by ring,
          abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ01 _).2),
          ← ENNReal.ofReal_mul hB'_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |ψ x| * ((1 - χ (u k x)) * |g (u k x)|)
            ≤ B' * (1 * |g (u k x)|) :=
              mul_le_mul hx (mul_le_mul_of_nonneg_right (by linarith [(hχ01 (u k x)).1])
                (abs_nonneg _)) (mul_nonneg (sub_nonneg.mpr (hχ01 _).2) (abs_nonneg _)) hB'_pos.le
          _ = B' * |g (u k x)| := by rw [one_mul]
    · have heq : (fun x ↦ ENNReal.ofReal |g (u k x)| ^ r) =
          fun x ↦ ENNReal.ofReal (|g (u k x)| ^ r) :=
        funext fun x ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hint k) (.of_forall fun _ ↦ hgr_nn _),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ hgr_nn _) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ ↦ hgr_nn _)
        ((hM k).trans (by linarith)) (by positivity))
    · have heq : (fun x ↦ ({x | u k x ∉ K}.indicator (1 : α → ℝ≥0∞) x) ^ q) =
          {x | u k x ∉ K}.indicator 1 := by
        ext x; by_cases hx : u k x ∉ K <;> simp [hx, hq_pos]
      rw [heq, lintegral_indicator_one hS_meas]
      exact (ENNReal.rpow_le_rpow (hK_bound k) hinv_q_pos.le).trans_eq hδ_inv_q
  have h2 : |(∫ x, ψ x * youngPairing (ν x) gχ ∂μ) - (∫ x, ψ x * youngPairing (ν x) g ∂μ)| ≤
      ε / 3 := by
    let A : α → ℝ≥0∞ := fun x ↦ (∫⁻ z, ENNReal.ofReal (|g z| ^ r) ∂(ν x)) ^ (1 / r)
    let D : α → ℝ≥0∞ := fun x ↦ (∫⁻ z, ENNReal.ofReal (1 - χ z) ∂(ν x)) ^ (1 / q)
    have hA_meas : Measurable A := by
      have hm : Measurable (fun p : α × E ↦ ENNReal.ofReal (|g p.2| ^ r)) :=
        ENNReal.measurable_ofReal.comp (hgr_cont.measurable.comp measurable_snd)
      have hbase : Measurable (fun x ↦ ∫⁻ z, ENNReal.ofReal (|g z| ^ r) ∂(ν x)) := by
        simpa only [IsYoungMeasure.toKernel_apply] using
          hm.lintegral_kernel_prod_right' (κ := hν.toKernel)
      exact hbase.pow_const (1 / r)
    have hD_meas : Measurable D := by
      have hm : Measurable (fun p : α × E ↦ ENNReal.ofReal (1 - χ p.2)) :=
        ENNReal.measurable_ofReal.comp
          ((continuous_const.sub χ.continuous).measurable.comp measurable_snd)
      have hbase : Measurable (fun x ↦ ∫⁻ z, ENNReal.ofReal (1 - χ z) ∂(ν x)) := by
        simpa only [IsYoungMeasure.toKernel_apply] using
          hm.lintegral_kernel_prod_right' (κ := hν.toKernel)
      exact hbase.pow_const (1 / q)
    refine (abs_integral_sub_le_of_enorm_mul_le (integrable_mul_youngPairing_c0 hν gχ hψ_int)
      hψg_ν_int hpq hB'_pos.le (by positivity) (by positivity) hA_meas hD_meas ?_ ?_ ?_).trans_eq
      hBC_eq
    · filter_upwards [hψ_le', hae_g_int] with x hx hgx
      have := hν.isProbabilityMeasure x
      rw [← mul_sub, Real.eNorm_eq_ofReal_abs, abs_mul]
      have hint_rhs : Integrable (fun z ↦ |g z| * (1 - χ z)) (ν x) := by
        have hm_rhs : Measurable (fun z ↦ |g z| * (1 - χ z)) :=
          hg.abs.measurable.mul (continuous_const.sub χ.continuous).measurable
        refine hgx.abs.mono' hm_rhs.aestronglyMeasurable (.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hχ01 z).2))]
        exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [(hχ01 z).1])
      have hpair_diff : |youngPairing (ν x) gχ - youngPairing (ν x) g| ≤
          ∫ z, |g z| * (1 - χ z) ∂(ν x) := by
        rw [← youngPairing_sub (φ₁ := (gχ : E → ℝ)) (φ₂ := g)
          (gχ.toBCF.integrable (ν x)) hgx, youngPairing_apply]
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (.of_forall fun z ↦ ?_))
        change ‖χ z * g z - g z‖ = |g z| * (1 - χ z)
        rw [Real.norm_eq_abs, show χ z * g z - g z = -(g z * (1 - χ z)) by ring,
          abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ01 z).2)]
      have hinner_holder : ENNReal.ofReal (∫ z, |g z| * (1 - χ z) ∂(ν x)) ≤ A x * D x := by
        have hm1 : Measurable fun z ↦ ENNReal.ofReal |g z| :=
          ENNReal.measurable_ofReal.comp hg.abs.measurable
        have hm2 : Measurable fun z ↦ ENNReal.ofReal (1 - χ z) :=
          ENNReal.measurable_ofReal.comp (continuous_const.sub χ.continuous).measurable
        rw [ofReal_integral_eq_lintegral_ofReal hint_rhs
          (.of_forall fun z ↦ mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hχ01 z).2)),
          show (fun z ↦ ENNReal.ofReal (|g z| * (1 - χ z))) =
            fun z ↦ ENNReal.ofReal |g z| * ENNReal.ofReal (1 - χ z) from
            funext fun z ↦ ENNReal.ofReal_mul (abs_nonneg _)]
        refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (ν x) hpq hm1.aemeasurable
          hm2.aemeasurable).trans (mul_le_mul' ?_ ?_)
        · refine ENNReal.rpow_le_rpow (lintegral_mono fun z ↦ ?_) (by positivity)
          rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
        · refine ENNReal.rpow_le_rpow (lintegral_mono fun z ↦ ?_) hinv_q_pos.le
          have ht0 : 0 ≤ 1 - χ z := sub_nonneg.mpr (hχ01 z).2
          have ht1 : 1 - χ z ≤ 1 := by linarith [(hχ01 z).1]
          rw [ENNReal.ofReal_rpow_of_nonneg ht0 hq_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases eq_or_lt_of_le ht0 with h0 | hpos
          · rw [← h0, Real.zero_rpow hq_pos.ne']
          · calc (1 - χ z) ^ q = (1 - χ z) ^ (1 + (q - 1)) := by ring_nf
              _ = (1 - χ z) ^ (1 : ℝ) * (1 - χ z) ^ (q - 1) := Real.rpow_add hpos _ _
              _ ≤ (1 - χ z) * 1 ^ (q - 1) := by
                  rw [Real.rpow_one]
                  exact mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow hpos.le ht1 (by linarith)) hpos.le
              _ = 1 - χ z := by rw [Real.one_rpow, mul_one]
      calc ENNReal.ofReal (|ψ x| * |youngPairing (ν x) gχ - youngPairing (ν x) g|)
          ≤ ENNReal.ofReal (B' * ∫ z, |g z| * (1 - χ z) ∂(ν x)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul hx hpair_diff (abs_nonneg _) hB'_pos.le)
        _ = ENNReal.ofReal B' * ENNReal.ofReal (∫ z, |g z| * (1 - χ z) ∂(ν x)) :=
            ENNReal.ofReal_mul hB'_pos.le
        _ ≤ ENNReal.ofReal B' * (A x * D x) := mul_le_mul_right hinner_holder _
    · have hAr : ∀ x, A x ^ r = ∫⁻ z, ENNReal.ofReal (|g z| ^ r) ∂(ν x) := fun x ↦ by
        dsimp only [A]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
      simp_rw [hAr]
      have hae_eq_r : ∀ᵐ x ∂μ, ∫⁻ z, ENNReal.ofReal (|g z| ^ r) ∂(ν x) =
          ENNReal.ofReal (youngPairing (ν x) (fun z ↦ |g z| ^ r)) :=
        hae_r'.mono fun x hx ↦ (ofReal_integral_eq_lintegral_ofReal hx (.of_forall hgr_nn)).symm
      have hint_nn : 0 ≤ ∫ x, youngPairing (ν x) (fun z ↦ |g z| ^ r) ∂μ :=
        integral_nonneg fun _ ↦ integral_nonneg hgr_nn
      rw [lintegral_congr_ae hae_eq_r,
        ← ofReal_integral_eq_lintegral_ofReal hpair_r_int
          (.of_forall fun _ ↦ integral_nonneg hgr_nn),
        ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hint_nn
        (hpair_r_le.trans (by linarith)) (by positivity))
    · have hDq : ∀ x, D x ^ q = ∫⁻ z, ENNReal.ofReal (1 - χ z) ∂(ν x) := fun x ↦ by
        dsimp only [D]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      simp_rw [hDq]
      exact (ENNReal.rpow_le_rpow hχ_tail hinv_q_pos.le).trans_eq hδ_inv_q
  have h3 : |(∫ x, ψ x * gχ (u k x) ∂μ) - (∫ x, ψ x * youngPairing (ν x) gχ ∂μ)| < ε / 3 := by
    simpa [Real.dist_eq] using hN k hk
  exact abs_sub_lt_of_three_thirds h1 h3 h2

/-- **Euclidean `L^r` (`1 < r`) equi-integrable weak representation**: if `u` is tight, generates
the Young measure `ν`, and `g : E → EuclideanSpace ℝ (Fin d)` is continuous with uniform `L^r`
bound `∫ x, ‖g (u k x)‖ ^ r ∂μ ≤ M`, then:
1. `g` is `ν x`-integrable for `μ`-a.e. `x`,
2. `x ↦ ‖∫ z, g z ∂(ν x)‖ ^ r` is `μ`-integrable with integral `≤ M`, and
3. for every bounded measurable vector field `ψ : α → EuclideanSpace ℝ (Fin d)`,
   `∫ x, ⟪ψ x, g (u k x)⟫_ℝ ∂μ → ∫ x, ⟪ψ x, ∫ z, g z ∂(ν x)⟫_ℝ ∂μ`. -/
theorem tendsto_integral_youngPairing_euclidean_of_rpow_bound {d : ℕ}
    {μ : Measure α} [IsFiniteMeasure μ]
    {u : ℕ → α → E} (hu : ∀ k, Measurable (u k)) (htight : IsTightMapSeq μ u)
    {ν : α → Measure E} (hν : IsYoungMeasure ν)
    (hgen : ∀ (f : C₀(E, ℝ)) (h : α → ℝ), Integrable h μ →
      Tendsto (fun k ↦ ∫ x, h x * f (u k x) ∂μ)
        atTop (𝓝 (∫ x, h x * youngPairing (ν x) f ∂μ)))
    {g : E → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) {r M : ℝ} (hr : 1 < r)
    (hint : ∀ k, Integrable (fun x ↦ ‖g (u k x)‖ ^ r) μ)
    (hM : ∀ k, ∫ x, ‖g (u k x)‖ ^ r ∂μ ≤ M) :
    (∀ᵐ x ∂μ, Integrable g (ν x)) ∧
      Integrable (fun x ↦ ‖∫ z, g z ∂(ν x)‖ ^ r) μ ∧
      ∫ x, ‖∫ z, g z ∂(ν x)‖ ^ r ∂μ ≤ M ∧
      ∀ (ψ : α → EuclideanSpace ℝ (Fin d)), AEStronglyMeasurable ψ μ →
        (∃ B : ℝ, ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B) →
        Tendsto (fun k ↦ ∫ x, ⟪ψ x, g (u k x)⟫_ℝ ∂μ)
          atTop (𝓝 (∫ x, ⟪ψ x, ∫ z, g z ∂(ν x)⟫_ℝ ∂μ)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr_ge : 1 ≤ r := hr.le
  have hgr_cont : Continuous (fun z : E ↦ ‖g z‖ ^ r) := hg.norm.rpow_const fun _ ↦ Or.inr hr_pos.le
  have hgr_nn : ∀ z : E, 0 ≤ ‖g z‖ ^ r := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r
  obtain ⟨hae_r, hpair_r_int, hpair_r_le⟩ :=
    youngMeasure_integral_le_of_le_of_continuous_nonneg hu hν hgen hgr_cont hgr_nn
      (η := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one) (B := 1) (fun _ ↦ le_rfl)
      (fun k ↦ by simpa only [one_mul] using hint k)
      (fun k ↦ by simpa only [one_mul] using hM k)
  have hae_r' : ∀ᵐ x ∂μ, Integrable (fun z ↦ ‖g z‖ ^ r) (ν x) :=
    hae_r.mono fun _ hx ↦ hx.resolve_left one_ne_zero
  simp only [one_mul] at hpair_r_int hpair_r_le
  have hae_g_int : ∀ᵐ x ∂μ, Integrable g (ν x) := by
    filter_upwards [hae_r'] with x hx
    have := hν.isProbabilityMeasure x
    exact integrable_of_integrable_norm_rpow hg.aestronglyMeasurable hr_ge hx
  have hae_jensen :
      ∀ᵐ x ∂μ, ‖∫ z, g z ∂(ν x)‖ ^ r ≤ youngPairing (ν x) (fun z ↦ ‖g z‖ ^ r) := by
    filter_upwards [hae_g_int, hae_r'] with x hgx hgrx
    have := hν.isProbabilityMeasure x
    have h1 : ‖∫ z, g z ∂(ν x)‖ ≤ ∫ z, ‖g z‖ ∂(ν x) := norm_integral_le_integral_norm g
    have h2 : (∫ z, ‖g z‖ ∂(ν x)) ^ r ≤ youngPairing (ν x) (fun z ↦ ‖g z‖ ^ r) := by
      have hconv := (convexOn_rpow hr_ge).map_integral_le
        (continuous_id.rpow_const fun _ ↦ Or.inr hr_pos.le).continuousOn
        isClosed_Ici (.of_forall fun z ↦ norm_nonneg (g z)) hgx.norm hgrx
      simpa only [youngPairing_apply, Function.comp_def] using hconv
    exact (Real.rpow_le_rpow (norm_nonneg _) h1 hr_pos.le).trans h2
  have hsm_vec : StronglyMeasurable (fun x ↦ ∫ z, g z ∂(ν x)) := by
    have hm : StronglyMeasurable (fun p : α × E ↦ g p.2) :=
      hg.stronglyMeasurable.comp_measurable measurable_snd
    simpa only [IsYoungMeasure.toKernel_apply] using
      hm.integral_kernel_prod_right' (κ := hν.toKernel)
  have hnorm_r_int : Integrable (fun x ↦ ‖∫ z, g z ∂(ν x)‖ ^ r) μ := by
    refine hpair_r_int.mono' (hsm_vec.norm.measurable.pow_const r).aestronglyMeasurable ?_
    filter_upwards [hae_jensen] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
    exact hx
  have hnorm_r_le : ∫ x, ‖∫ z, g z ∂(ν x)‖ ^ r ∂μ ≤ M :=
    (integral_mono_ae hnorm_r_int hpair_r_int hae_jensen).trans hpair_r_le
  refine ⟨hae_g_int, hnorm_r_int, hnorm_r_le, fun ψ hψ_meas ⟨B, hψ_le⟩ ↦ ?_⟩
  let e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  have hcoord : ∀ i : Fin d,
      (∀ k, Integrable (fun x ↦ ⟪ψ x, e i⟫_ℝ * ⟪e i, g (u k x)⟫_ℝ) μ) ∧
      Integrable (fun x ↦ ⟪ψ x, e i⟫_ℝ * youngPairing (ν x) (fun z ↦ ⟪e i, g z⟫_ℝ)) μ ∧
      Tendsto (fun k ↦ ∫ x, ⟪ψ x, e i⟫_ℝ * ⟪e i, g (u k x)⟫_ℝ ∂μ)
        atTop (𝓝 (∫ x, ⟪ψ x, e i⟫_ℝ * youngPairing (ν x) (fun z ↦ ⟪e i, g z⟫_ℝ) ∂μ)) := by
    intro i
    let gi : E → ℝ := fun z ↦ ⟪e i, g z⟫_ℝ
    have hgi_cont : Continuous gi := (innerSL ℝ (e i)).continuous.comp hg
    have hgi_le : ∀ z, |gi z| ≤ ‖g z‖ := fun z ↦ by
      simpa [e.norm_eq_one i] using abs_real_inner_le_norm (e i) (g z)
    have hgi_r_int : ∀ k, Integrable (fun x ↦ |gi (u k x)| ^ r) μ := fun k ↦ by
      refine (hint k).mono'
        ((hgi_cont.abs.rpow_const fun _ ↦ Or.inr hr_pos.le).measurable.comp
          (hu k)).aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hgi_le (u k x)) hr_pos.le
    have hgi_M : ∀ k, ∫ x, |gi (u k x)| ^ r ∂μ ≤ M := fun k ↦
      (integral_mono (hgi_r_int k) (hint k) fun x ↦
        Real.rpow_le_rpow (abs_nonneg _) (hgi_le (u k x)) hr_pos.le).trans (hM k)
    obtain ⟨_, hpair_gi_r_int, _, hgi_tend⟩ :=
      tendsto_integral_youngPairing_of_rpow_bound hu htight hν hgen hgi_cont hr hgi_r_int hgi_M
    let ψi : α → ℝ := fun x ↦ ⟪ψ x, e i⟫_ℝ
    have hψi_meas : AEStronglyMeasurable ψi μ := by
      have heq : ψi = fun x ↦ (innerSL ℝ (e i)) (ψ x) := funext fun x ↦ real_inner_comm (e i) (ψ x)
      exact heq ▸ (innerSL ℝ (e i)).continuous.comp_aestronglyMeasurable hψ_meas
    have hψi_le : ∀ᵐ x ∂μ, |ψi x| ≤ max B 0 + 1 := by
      filter_upwards [hψ_le] with x hx
      have h1 : |⟪ψ x, e i⟫_ℝ| ≤ ‖ψ x‖ := by
        simpa [e.norm_eq_one i] using abs_real_inner_le_norm (ψ x) (e i)
      exact h1.trans (hx.trans ((le_max_left B 0).trans (by linarith)))
    have hu_gi_int : ∀ k, Integrable (fun x ↦ ψi x * gi (u k x)) μ := fun k ↦
      (integrable_of_integrable_norm_rpow (f := fun x ↦ gi (u k x))
        (hgi_cont.measurable.comp (hu k)).aestronglyMeasurable hr_ge
        (by simpa only [Real.norm_eq_abs] using hgi_r_int k)).bdd_mul hψi_meas
        (hψi_le.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
    have hν_gi_int : Integrable (fun x ↦ ψi x * youngPairing (ν x) gi) μ :=
      (integrable_of_integrable_norm_rpow
        (hν.stronglyMeasurable_youngPairing hgi_cont.stronglyMeasurable).aestronglyMeasurable hr_ge
        (by simpa only [Real.norm_eq_abs] using hpair_gi_r_int)).bdd_mul hψi_meas
        (hψi_le.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
    exact ⟨hu_gi_int, hν_gi_int, hgi_tend ψi hψi_meas ⟨max B 0 + 1, hψi_le⟩⟩
  have hsum_s : ∀ s : Finset (Fin d),
      Tendsto (fun k ↦ ∑ i ∈ s, ∫ x, ⟪ψ x, e i⟫_ℝ * ⟪e i, g (u k x)⟫_ℝ ∂μ) atTop
        (𝓝 (∑ i ∈ s, ∫ x, ⟪ψ x, e i⟫_ℝ * youngPairing (ν x) (fun z ↦ ⟪e i, g z⟫_ℝ) ∂μ)) := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih => simpa only [Finset.sum_cons] using ((hcoord i).2.2).add ih
  have hsum_int : ∀ {F : Fin d → α → ℝ}, (∀ i, Integrable (F i) μ) →
      ∀ s : Finset (Fin d), Integrable (fun x ↦ ∑ i ∈ s, F i x) μ ∧
        ∫ x, (∑ i ∈ s, F i x) ∂μ = ∑ i ∈ s, ∫ x, F i x ∂μ := by
    intro F hF s; induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      refine ⟨((hF i).add ih.1).congr (.of_forall fun x ↦ ?_), ?_⟩
      · dsimp; exact (Finset.sum_cons (f := fun j ↦ F j x) hi).symm
      · simp_rw [Finset.sum_cons]; rw [integral_add (hF i) ih.1, ih.2]
  have hlhs : ∀ k, (∑ i : Fin d, ∫ x, ⟪ψ x, e i⟫_ℝ * ⟪e i, g (u k x)⟫_ℝ ∂μ) =
      ∫ x, ⟪ψ x, g (u k x)⟫_ℝ ∂μ := fun k ↦ by
    rw [← (hsum_int (fun i ↦ (hcoord i).1 k) Finset.univ).2]
    exact integral_congr_ae (.of_forall fun x ↦ e.sum_inner_mul_inner (ψ x) (g (u k x)))
  have hrhs : (∑ i : Fin d, ∫ x, ⟪ψ x, e i⟫_ℝ *
      youngPairing (ν x) (fun z ↦ ⟪e i, g z⟫_ℝ) ∂μ) =
      ∫ x, ⟪ψ x, ∫ z, g z ∂(ν x)⟫_ℝ ∂μ := by
    rw [← (hsum_int (fun i ↦ (hcoord i).2.1) Finset.univ).2]
    refine integral_congr_ae (hae_g_int.mono fun x hgx ↦ ?_)
    have hpair_i : ∀ i : Fin d,
        youngPairing (ν x) (fun z ↦ ⟪e i, g z⟫_ℝ) = ⟪e i, ∫ z, g z ∂(ν x)⟫_ℝ := fun i ↦ by
      rw [youngPairing_apply]
      simpa only [innerSL_apply_apply] using (innerSL ℝ (e i)).integral_comp_comm hgx
    simp_rw [hpair_i]
    exact e.sum_inner_mul_inner (ψ x) (∫ z, g z ∂(ν x))
  simpa only [hlhs, hrhs] using hsum_s Finset.univ

end LimitProperties

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Tightness of oscillating Rademacher waves on `[0, 1]`**: the rapidly oscillating sequence
`rademacherWave : ℕ → ℝ → ℝ` takes values in the compact interval `[-1, 1]` everywhere and is
therefore tight with respect to `volume.restrict (Icc 0 1)`. -/
theorem isTightMapSeq_rademacherWave_restrict_Icc :
    IsTightMapSeq (volume.restrict (Icc (0 : ℝ) 1)) rademacherWave :=
  isTightMapSeq_of_ae_mem_isCompact (K := Icc (-1 : ℝ) 1) isCompact_Icc fun n ↦
    .of_forall fun x ↦ abs_le.mp (abs_rademacherWave n x).le

/-- **Sharpness witness (loss of tightness by escape to infinity)**: the constant sequence
`u n x = (n : ℝ)` is not tight with respect to `volume.restrict (Icc 0 1)`. -/
theorem not_isTightMapSeq_const_nat :
    ¬ IsTightMapSeq (volume.restrict (Icc (0 : ℝ) 1)) (fun (n : ℕ) (_ : ℝ) ↦ (n : ℝ)) := by
  intro htight
  obtain ⟨K, hK, hbound⟩ := htight (1 / 2) (by positivity)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hnK : (n : ℝ) ∉ K := fun hmem ↦ by
    have hle : |(n : ℝ)| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hmem
    linarith [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hm := hbound n
  have hset : {x : ℝ | (n : ℝ) ∉ K} = univ := eq_univ_of_forall fun _ ↦ hnK
  rw [hset, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero] at hm
  exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)) hm

/-- **Sharpness of the tightness hypothesis in the Fundamental Theorem of Young Measures**: no
subsequence of `u n x = (n : ℝ)` generates a Young measure on `[0, 1]` against `C₀(ℝ, ℝ)` test
functions, because mass escapes to infinity. -/
theorem not_exists_subseq_youngMeasure_const_nat :
    ¬ ∃ (φ : ℕ → ℕ) (ν : ℝ → Measure ℝ),
      StrictMono φ ∧ IsYoungMeasure ν ∧
      ∀ (f : C₀(ℝ, ℝ)) (h : ℝ → ℝ),
        Integrable h (volume.restrict (Icc (0 : ℝ) 1)) →
        Tendsto (fun k ↦ ∫ x, h x * f (φ k : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)))
          atTop (𝓝 (∫ x, h x * youngPairing (ν x) f ∂(volume.restrict (Icc (0 : ℝ) 1)))) := by
  rintro ⟨φ, ν, hφ, hν, hgen⟩
  let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ₀_univ : μ₀ univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have : IsFiniteMeasure μ₀ := ⟨by rw [hμ₀_univ]; exact ENNReal.one_lt_top⟩
  have hzero_f : ∀ f : C₀(ℝ, ℝ), ∫ x, youngPairing (ν x) f ∂μ₀ = 0 := by
    intro f
    have hcoco : Tendsto (fun k ↦ (φ k : ℝ)) atTop (cocompact ℝ) := by
      have hcast : Tendsto (fun k ↦ (φ k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℝ) (hcast.congr fun k ↦ ?_)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg (φ k))]
    have hf0 : Tendsto (fun k ↦ f (φ k : ℝ)) atTop (𝓝 0) := (zero_at_infty f).comp hcoco
    have hint0 : Tendsto (fun k ↦ ∫ _, f (φ k : ℝ) ∂μ₀) atTop (𝓝 0) := by
      simpa [integral_const, Measure.real, hμ₀_univ] using hf0
    have hlim : Tendsto (fun k ↦ ∫ _, f (φ k : ℝ) ∂μ₀)
        atTop (𝓝 (∫ x, youngPairing (ν x) f ∂μ₀)) := by
      simpa only [one_mul] using hgen f (fun _ ↦ (1 : ℝ)) (integrable_const 1)
    exact tendsto_nhds_unique hlim hint0
  obtain ⟨χ, hχ01, _, hχexh⟩ := exists_cc_exhaustion (E := ℝ)
  have hpair_tend : ∀ x, Tendsto (fun m ↦ youngPairing (ν x) (ccToC0 (χ m))) atTop (𝓝 1) := by
    intro x
    have := hν.isProbabilityMeasure x
    have hdom : Tendsto (fun m ↦ ∫ z, χ m z ∂(ν x)) atTop (𝓝 (∫ _, (1 : ℝ) ∂(ν x))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ (χ m).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun m ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (hχ01 m z).1]; exact (hχ01 m z).2
      · obtain ⟨N, hN⟩ := hχexh z
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ hN m hm
    simpa [youngPairing_apply, ccToC0_apply] using hdom
  have houter_tend : Tendsto (fun m ↦ ∫ x, youngPairing (ν x) (ccToC0 (χ m)) ∂μ₀)
      atTop (𝓝 (∫ _, (1 : ℝ) ∂μ₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (hν.stronglyMeasurable_youngPairing
        (ccToC0 (χ m)).continuous.stronglyMeasurable).aestronglyMeasurable)
      (integrable_const 1) (fun m ↦ .of_forall fun x ↦ ?_) (.of_forall hpair_tend)
    have := hν.isProbabilityMeasure x
    have hnn : 0 ≤ youngPairing (ν x) (ccToC0 (χ m)) := integral_nonneg fun z ↦ (hχ01 m z).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (youngPairing_mono_ae ((ccToC0 (χ m)).toBCF.integrable (ν x)) (integrable_const 1)
      (.of_forall fun z ↦ (hχ01 m z).2)).trans_eq (youngPairing_const (ν x) 1)
  simp_rw [hzero_f] at houter_tend
  have h1_eq_0 : ∫ _, (1 : ℝ) ∂μ₀ = 0 := tendsto_nhds_unique houter_tend tendsto_const_nhds
  have h1_eq_1 : ∫ _, (1 : ℝ) ∂μ₀ = 1 := by simp [integral_const, Measure.real, hμ₀_univ]
  linarith

end Witnesses

end MeasureTheory
