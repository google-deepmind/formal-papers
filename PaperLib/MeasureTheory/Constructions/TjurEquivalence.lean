/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Constructions.TjurDecomposition

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.UrysohnsLemma

/-!
# Bounded-Continuous Extensions, Functorial Pushforward, and Tjur's Equivalence Theorem

This module extends the theory of Tjur conditional probabilities and continuous Tjur measure
decompositions (`PaperLib.MeasureTheory.Constructions.TjurDecomposition`) from compactly
supported test functions `C_c(X, ℝ)` to bounded continuous test functions `X →ᵇ ℝ`, establishes
functorial pushforward along continuous factorizations, and proves Tjur's Equivalence Theorem
relating continuous families of pointwise Tjur conditional probabilities to Tjur measure
decompositions on open subsets of the target support, all under standard Lean axioms.

## Main results

- `MeasureTheory.IsTjurCondProb.exists_isOpen_abs_sub_lt_boundedContinuous`: bounded-continuous
  neighborhood approximation for Tjur conditional probabilities.
- `MeasureTheory.IsTjurDecomposition.continuousOn_integral_boundedContinuous`,
  `MeasureTheory.IsTjurDecomposition.setIntegral_fiber_eq_of_boundedContinuous`,
  `MeasureTheory.IsTjurDecomposition.measure_eq_preimage_of_subset`: bounded-continuous
  continuity, fiberwise disintegration, and Borel base-measure identity.
- `MeasureTheory.IsTjurDecomposition.map_of_continuous`: pushforward of Tjur decompositions along
  continuous maps.
- `MeasureTheory.continuousOn_integral_of_forall_isTjurCondProb`,
  `MeasureTheory.IsTjurDecomposition.isTjurCondProb`,
  `MeasureTheory.isTjurDecomposition_of_forall_isTjurCondProb`,
  `MeasureTheory.isTjurDecomposition_iff_forall_isTjurCondProb`,
  `MeasureTheory.IsTjurDecomposition.eqOn_of_subset_support`: automatic weak-$*$ continuity,
  Tjur's Equivalence Theorem, and uniqueness on open subsets of `(μ.map t).support`.

## References

- Tue Tjur, *On the mathematical foundations of probability*, Lecture Notes No. 1, Institute of
  Mathematical Statistics, University of Copenhagen, 1975, Theorem 7.1.
- Tue Tjur, *Probability based on Radon measures*, John Wiley & Sons, 1980.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* Jason Cantarella, Tetsuo Deguchi, Clayton Shonkwiler, Erica Uehara, *Random graph embeddings
  with general edge potentials*, arXiv:2205.09049 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal CompactlySupported BoundedContinuousFunction Topology

namespace MeasureTheory

/-! ### 1. Cutoff helpers and bounded-continuous conditioning averages -/

section BoundedContinuousCondProb

private def mulBoundedContinuous {X : Type*} [TopologicalSpace X] (χ : C_c(X, ℝ))
    (g : X →ᵇ ℝ) : C_c(X, ℝ) :=
  ⟨⟨fun x ↦ χ x * g x, χ.continuous.mul g.continuous⟩,
    χ.hasCompactSupport.mono fun _ hx ↦ left_ne_zero_of_mul hx⟩

private lemma mulBoundedContinuous_apply {X : Type*} [TopologicalSpace X] (χ : C_c(X, ℝ))
    (g : X →ᵇ ℝ) (x : X) :
    mulBoundedContinuous χ g x = χ x * g x :=
  rfl

private lemma exists_cc_exhaustion_tendsto_one {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] :
    ∃ χ : ℕ → C_c(X, ℝ),
      (∀ n x, 0 ≤ χ n x) ∧ (∀ n x, χ n x ≤ 1) ∧
      ∀ x : X, Tendsto (fun n ↦ χ n x) atTop (𝓝 1) := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have hstep : ∀ n : ℕ, ∃ f : C_c(X, ℝ),
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ (∀ x ∈ K n, f x = 1) := fun n ↦ by
    obtain ⟨g, hg0, hg1, hg_mem⟩ := exists_continuous_zero_one_of_isCompact'
      (K.isCompact n) isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (K.subset_interior_succ n))
    have hsupp : Function.support g ⊆ K (n + 1) := fun x hx ↦ by
      by_contra hxK
      exact hx (hg0 fun hint ↦ hxK (interior_subset hint))
    exact ⟨⟨g, HasCompactSupport.of_support_subset_isCompact (K.isCompact (n + 1)) hsupp⟩,
      fun x ↦ (hg_mem x).1, fun x ↦ (hg_mem x).2, fun x hx ↦ hg1 hx⟩
  choose χ hχ0 hχ1 hχ_one using hstep
  refine ⟨χ, hχ0, hχ1, fun x ↦ ?_⟩
  obtain ⟨N, hxN⟩ := K.exists_mem x
  exact tendsto_atTop_of_eventually_const fun n hn ↦ hχ_one n x (K.subset hn hxN)

private lemma exists_cc_zero_one_one_sub_integral_lt {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μy : Measure X) [IsProbabilityMeasure μy] {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : C_c(X, ℝ), (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ 1 - ∫ x, χ x ∂μy < δ := by
  obtain ⟨χ, hχ0, hχ1, hχ_tendsto⟩ := exists_cc_exhaustion_tendsto_one (X := X)
  have hlim : Tendsto (fun n ↦ ∫ x, χ n x ∂μy) atTop (𝓝 1) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μy) (fun _ : X ↦ (1 : ℝ))
      (fun n ↦ (χ n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
        change ‖χ n x‖ ≤ 1
        rw [Real.norm_of_nonneg (hχ0 n x)]
        exact hχ1 n x)
      (Filter.Eventually.of_forall hχ_tendsto)
    simpa using h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim δ hδ
  refine ⟨χ N, hχ0 N, hχ1 N, ?_⟩
  have hdist := hN N le_rfl
  rw [Real.dist_eq, abs_sub_comm] at hdist
  exact (le_abs_self _).trans_lt hdist

private lemma integrable_cc_of_isFiniteMeasure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]
    (f : C_c(X, ℝ)) :
    Integrable f ρ :=
  f.toBoundedContinuousFunction.integrable ρ

private lemma norm_integral_cc_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ] (f : C_c(X, ℝ)) :
    ‖∫ x, f x ∂ρ‖ ≤ ‖f.toBoundedContinuousFunction‖ :=
  (norm_integral_le_integral_norm _).trans <|
    (integral_mono (integrable_cc_of_isFiniteMeasure ρ f).norm (integrable_const _)
      fun x ↦ f.toBoundedContinuousFunction.norm_coe_le_norm x).trans_eq (by simp)

private lemma abs_integral_sub_mulBoundedContinuous_le {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]
    (χ : C_c(X, ℝ)) (hχ1 : ∀ x, χ x ≤ 1) (g : X →ᵇ ℝ) :
    |∫ x, g x ∂ρ - ∫ x, mulBoundedContinuous χ g x ∂ρ| ≤
      ‖g‖ * (ρ.real univ - ∫ x, χ x ∂ρ) := by
  have hg_int : Integrable g ρ := g.integrable ρ
  have hχg_int : Integrable (mulBoundedContinuous χ g) ρ :=
    integrable_cc_of_isFiniteMeasure ρ (mulBoundedContinuous χ g)
  have hχ_int : Integrable χ ρ := integrable_cc_of_isFiniteMeasure ρ χ
  have h1_int : Integrable (fun _ : X ↦ (1 : ℝ)) ρ := integrable_const 1
  have h_sub_eq : ∫ x, g x ∂ρ - ∫ x, mulBoundedContinuous χ g x ∂ρ =
      ∫ x, (1 - χ x) * g x ∂ρ := by
    rw [← integral_sub hg_int hχg_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [mulBoundedContinuous_apply]
    ring
  rw [h_sub_eq, ← Real.norm_eq_abs]
  calc ‖∫ x, (1 - χ x) * g x ∂ρ‖
    _ ≤ ∫ x, ‖(1 - χ x) * g x‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖g‖ * (1 - χ x) ∂ρ := by
        refine integral_mono ((hg_int.sub hχg_int).congr (Filter.Eventually.of_forall fun x ↦ by
            simp only [Pi.sub_apply, mulBoundedContinuous_apply]; ring)).norm
          ((h1_int.sub hχ_int).const_mul ‖g‖) fun x ↦ ?_
        have h1x : 0 ≤ 1 - χ x := sub_nonneg.mpr (hχ1 x)
        calc ‖(1 - χ x) * g x‖
          _ = (1 - χ x) * ‖g x‖ := by rw [norm_mul, Real.norm_of_nonneg h1x]
          _ ≤ (1 - χ x) * ‖g‖ := mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) h1x
          _ = ‖g‖ * (1 - χ x) := mul_comm _ _
    _ = ‖g‖ * (ρ.real univ - ∫ x, χ x ∂ρ) := by
        rw [integral_const_mul, integral_sub h1_int hχ_int, integral_const, smul_eq_mul, mul_one]

private lemma abs_integral_sub_mulBoundedContinuous_lt_of_isFiniteMeasure {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] (hρ : 0 < ρ.real univ)
    (χ : C_c(X, ℝ)) (hχ1 : ∀ x, χ x ≤ 1) (g : X →ᵇ ℝ) {η : ℝ}
    (hη : 1 - (ρ.real univ)⁻¹ * ∫ x, χ x ∂ρ < η) :
    (ρ.real univ)⁻¹ * |∫ x, g x ∂ρ - ∫ x, mulBoundedContinuous χ g x ∂ρ| <
      max ‖g‖ 1 * η := by
  have hM_pos : 0 < max ‖g‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h_nonneg : 0 ≤ ρ.real univ - ∫ x, χ x ∂ρ := by
    have hle := integral_mono (integrable_cc_of_isFiniteMeasure ρ χ) (integrable_const 1) hχ1
    rw [integral_const, smul_eq_mul, mul_one] at hle
    exact sub_nonneg.mpr hle
  have hle := abs_integral_sub_mulBoundedContinuous_le ρ χ hχ1 g
  calc (ρ.real univ)⁻¹ * |∫ x, g x ∂ρ - ∫ x, mulBoundedContinuous χ g x ∂ρ|
    _ ≤ (ρ.real univ)⁻¹ * (max ‖g‖ 1 * (ρ.real univ - ∫ x, χ x ∂ρ)) :=
        mul_le_mul_of_nonneg_left
          (hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_nonneg))
          (inv_nonneg.mpr hρ.le)
    _ = max ‖g‖ 1 * (1 - (ρ.real univ)⁻¹ * ∫ x, χ x ∂ρ) := by field_simp [hρ.ne']
    _ < max ‖g‖ 1 * η := mul_lt_mul_of_pos_left hη hM_pos

private lemma abs_integral_sub_mulBoundedContinuous_lt {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    (χ : C_c(X, ℝ)) (hχ1 : ∀ x, χ x ≤ 1) (g : X →ᵇ ℝ) {η : ℝ}
    (hη : 1 - ∫ x, χ x ∂ρ < η) :
    |∫ x, g x ∂ρ - ∫ x, mulBoundedContinuous χ g x ∂ρ| < max ‖g‖ 1 * η := by
  simpa using abs_integral_sub_mulBoundedContinuous_lt_of_isFiniteMeasure
    ρ (by simp) χ hχ1 g (by simpa using hη)

/-- **Bounded-continuous conditioning-average approximation**: on a second-countable locally
compact Hausdorff Borel space `X` with finite measure `μ` and measurable map `t : X → Y`, any Tjur
conditional probability `μy` approximates conditioning averages of every bounded continuous
function `g : X →ᵇ ℝ` over measurable subsets of sufficiently small open neighborhoods of `y`. -/
theorem IsTjurCondProb.exists_isOpen_abs_sub_lt_boundedContinuous {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {t : X → Y} (ht : Measurable t)
    {y : Y} {μy : Measure X} (h : IsTjurCondProb μ t y μy) (g : X →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∀ B : Set Y, MeasurableSet B → B ⊆ V → 0 < (μ.map t) B →
        |∫ x, g x ∂μy - ((μ.map t).real B)⁻¹ * ∫ x in t ⁻¹' B, g x ∂μ| < ε := by
  have : IsProbabilityMeasure μy := h.isProbabilityMeasure
  let M : ℝ := max ‖g‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := ε / (4 * M)
  have hδ : 0 < δ := div_pos hε (mul_pos (by positivity) hM_pos)
  obtain ⟨χ, -, hχ1, hχ_int⟩ := exists_cc_zero_one_one_sub_integral_lt μy hδ
  let χg : C_c(X, ℝ) := mulBoundedContinuous χ g
  obtain ⟨V₁, hV₁_open, hy₁, hV₁⟩ := h.exists_isOpen_abs_sub_lt χ hδ
  obtain ⟨V₂, hV₂_open, hy₂, hV₂⟩ := h.exists_isOpen_abs_sub_lt χg (by positivity : 0 < ε / 4)
  refine ⟨V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨hy₁, hy₂⟩, fun B hB hBV hB_pos ↦ ?_⟩
  have hmap_eq : (μ.map t) B = μ (t ⁻¹' B) := Measure.map_apply ht hB
  set c : ℝ := (μ.map t).real B
  have hc_pos : 0 < c := ENNReal.toReal_pos hB_pos.ne' (hmap_eq ▸ measure_ne_top μ _)
  have hc_eq : c = (μ.restrict (t ⁻¹' B)).real univ := by simp [c, Measure.real, hmap_eq]
  have hb_μy : |∫ x, g x ∂μy - ∫ x, χg x ∂μy| < ε / 4 := by
    refine (abs_integral_sub_mulBoundedContinuous_lt μy χ hχ1 g hχ_int).trans_eq ?_
    dsimp [M, δ]
    field_simp [hM_pos.ne']
  have hb_mid : |∫ x, χg x ∂μy - c⁻¹ * ∫ x in t ⁻¹' B, χg x ∂μ| < ε / 4 :=
    hV₂ B hB (hBV.trans inter_subset_right) hB_pos
  have h_one_sub_B : 1 - c⁻¹ * ∫ x in t ⁻¹' B, χ x ∂μ < 2 * δ := by
    have hb_χ := hV₁ B hB (hBV.trans inter_subset_left) hB_pos
    have hdiff : ∫ x, χ x ∂μy - c⁻¹ * ∫ x in t ⁻¹' B, χ x ∂μ < δ :=
      (le_abs_self _).trans_lt hb_χ
    linarith
  have hb_B : |c⁻¹ * ∫ x in t ⁻¹' B, χg x ∂μ - c⁻¹ * ∫ x in t ⁻¹' B, g x ∂μ| < ε / 2 := by
    rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
    have hlt := abs_integral_sub_mulBoundedContinuous_lt_of_isFiniteMeasure
      (μ.restrict (t ⁻¹' B)) (hc_eq ▸ hc_pos) χ hχ1 g (hc_eq ▸ h_one_sub_B)
    rw [← hc_eq] at hlt
    refine hlt.trans_eq ?_
    dsimp [M, δ]
    field_simp [hM_pos.ne']
    ring
  calc |∫ x, g x ∂μy - c⁻¹ * ∫ x in t ⁻¹' B, g x ∂μ|
    _ = |(∫ x, g x ∂μy - ∫ x, χg x ∂μy) +
          (∫ x, χg x ∂μy - c⁻¹ * ∫ x in t ⁻¹' B, χg x ∂μ) +
          (c⁻¹ * ∫ x in t ⁻¹' B, χg x ∂μ - c⁻¹ * ∫ x in t ⁻¹' B, g x ∂μ)| := by ring_nf
    _ ≤ |∫ x, g x ∂μy - ∫ x, χg x ∂μy| +
          |∫ x, χg x ∂μy - c⁻¹ * ∫ x in t ⁻¹' B, χg x ∂μ| +
          |c⁻¹ * ∫ x in t ⁻¹' B, χg x ∂μ - c⁻¹ * ∫ x in t ⁻¹' B, g x ∂μ| := abs_add_three _ _ _
    _ < ε / 4 + ε / 4 + ε / 2 := add_lt_add (add_lt_add hb_μy hb_mid) hb_B
    _ = ε := by ring

end BoundedContinuousCondProb

/-! ### 2. Bounded-continuous upgrade for Tjur decompositions and functorial pushforward -/

section BoundedContinuousDecomposition

/-- **Continuity of bounded-continuous fiber integrals**: for a Tjur decomposition on `U ⊆ Y` over
a second-countable locally compact Hausdorff Borel source space `X`, the fiber integral
`y ↦ ∫ x, g x ∂fam y` is continuous on `U` for every `g : X →ᵇ ℝ`. -/
theorem IsTjurDecomposition.continuousOn_integral_boundedContinuous {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {t : X → Y} {U : Set Y} {fam : Y → Measure X} {ν : Measure Y}
    (h : IsTjurDecomposition μ t U fam ν) (g : X →ᵇ ℝ) :
    ContinuousOn (fun y ↦ ∫ x, g x ∂fam y) U := by
  intro y₀ hy₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have : IsProbabilityMeasure (fam y₀) := h.isProbabilityMeasure hy₀
  let M : ℝ := max ‖g‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := ε / (4 * M)
  have hδ : 0 < δ := div_pos hε (mul_pos (by positivity) hM_pos)
  obtain ⟨χ, -, hχ1, hχ_int₀⟩ := exists_cc_zero_one_one_sub_integral_lt (fam y₀) hδ
  let χg : C_c(X, ℝ) := mulBoundedContinuous χ g
  filter_upwards [self_mem_nhdsWithin,
    Metric.tendsto_nhds.mp (h.continuousOn_integral χ y₀ hy₀) δ hδ,
    Metric.tendsto_nhds.mp (h.continuousOn_integral χg y₀ hy₀) (ε / 4) (by positivity)]
    with y hyU hy_χ hy_χg
  have : IsProbabilityMeasure (fam y) := h.isProbabilityMeasure hyU
  rw [Real.dist_eq] at hy_χ hy_χg ⊢
  have hb₀ : |∫ x, χg x ∂fam y₀ - ∫ x, g x ∂fam y₀| < ε / 4 := by
    rw [abs_sub_comm]
    refine (abs_integral_sub_mulBoundedContinuous_lt (fam y₀) χ hχ1 g hχ_int₀).trans_eq ?_
    dsimp [M, δ]
    field_simp [hM_pos.ne']
  have h_one_sub_y : 1 - ∫ x, χ x ∂fam y < 2 * δ := by
    rw [abs_sub_comm] at hy_χ
    have hdiff : ∫ x, χ x ∂fam y₀ - ∫ x, χ x ∂fam y < δ := (le_abs_self _).trans_lt hy_χ
    linarith
  have hby : |∫ x, g x ∂fam y - ∫ x, χg x ∂fam y| < ε / 2 := by
    refine (abs_integral_sub_mulBoundedContinuous_lt (fam y) χ hχ1 g h_one_sub_y).trans_eq ?_
    dsimp [M, δ]
    field_simp [hM_pos.ne']
    ring
  calc |∫ x, g x ∂fam y - ∫ x, g x ∂fam y₀|
    _ = |(∫ x, g x ∂fam y - ∫ x, χg x ∂fam y) +
          (∫ x, χg x ∂fam y - ∫ x, χg x ∂fam y₀) +
          (∫ x, χg x ∂fam y₀ - ∫ x, g x ∂fam y₀)| := by ring_nf
    _ ≤ |∫ x, g x ∂fam y - ∫ x, χg x ∂fam y| +
          |∫ x, χg x ∂fam y - ∫ x, χg x ∂fam y₀| +
          |∫ x, χg x ∂fam y₀ - ∫ x, g x ∂fam y₀| := abs_add_three _ _ _
    _ < ε / 2 + ε / 4 + ε / 4 := add_lt_add (add_lt_add hby hy_χg) hb₀
    _ = ε := by ring

/-- **Bounded-continuous Borel base-set disintegration**: for a Tjur decomposition on an open set
`U ⊆ Y` (with second-countable locally compact Hausdorff Borel source `X`, second-countable
Hausdorff Borel target `Y`, finite `μ`, and compactly finite `ν`), the fiberwise set-integral
identity holds for every bounded continuous function `g : X →ᵇ ℝ` and every Borel subset
`B ⊆ U`. -/
theorem IsTjurDecomposition.setIntegral_fiber_eq_of_boundedContinuous {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {t : X → Y} {U : Set Y} {fam : Y → Measure X}
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    (h : IsTjurDecomposition μ t U fam ν) (hU : IsOpen U) (ht : Continuous t)
    (g : X →ᵇ ℝ) {B : Set Y} (hB : MeasurableSet B) (hBU : B ⊆ U) :
    ∫ x in t ⁻¹' B, g x ∂μ = ∫ y in B, (∫ x, g x ∂fam y) ∂ν := by
  have : Fact (ν B < ⊤) := ⟨(measure_mono hBU).trans_lt
    ((h.measure_eq_preimage hU ht).trans_lt (measure_lt_top μ _))⟩
  obtain ⟨χ, hχ0, hχ1, hχ_tendsto⟩ := exists_cc_exhaustion_tendsto_one (X := X)
  let f : ℕ → C_c(X, ℝ) := fun m ↦ mulBoundedContinuous (χ m) g
  have hf_bound : ∀ m x, ‖f m x‖ ≤ ‖g‖ := fun m x ↦ by
    change ‖χ m x * g x‖ ≤ ‖g‖
    rw [norm_mul, Real.norm_of_nonneg (hχ0 m x)]
    exact (mul_le_mul (hχ1 m x) (g.norm_coe_le_norm x) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hf_tendsto : ∀ x : X, Tendsto (fun m ↦ f m x) atTop (𝓝 (g x)) := fun x ↦ by
    simpa [f, mulBoundedContinuous_apply] using (hχ_tendsto x).mul_const (g x)
  have h_lhs : Tendsto (fun m ↦ ∫ x in t ⁻¹' B, f m x ∂μ) atTop
      (𝓝 (∫ x in t ⁻¹' B, g x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ : X ↦ ‖g‖)
      (fun m ↦ (f m).continuous.aestronglyMeasurable) (integrable_const ‖g‖)
      (fun m ↦ Filter.Eventually.of_forall (hf_bound m))
      (Filter.Eventually.of_forall hf_tendsto)
  have h_rhs : Tendsto (fun m ↦ ∫ y in B, (∫ x, f m x ∂fam y) ∂ν) atTop
      (𝓝 (∫ y in B, (∫ x, g x ∂fam y) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Y ↦ ‖g‖)
      (fun m ↦ ((h.continuousOn_integral (f m)).mono hBU).aestronglyMeasurable hB)
      (integrable_const ‖g‖) (fun m ↦ (ae_restrict_mem hB).mono fun y hy ↦ ?_)
      ((ae_restrict_mem hB).mono fun y hy ↦ ?_)
    · have : IsProbabilityMeasure (fam y) := h.isProbabilityMeasure (hBU hy)
      exact (norm_integral_le_integral_norm _).trans <|
        (integral_mono (integrable_cc_of_isFiniteMeasure _ (f m)).norm
          (integrable_const ‖g‖) (hf_bound m)).trans_eq (by simp)
    · have : IsProbabilityMeasure (fam y) := h.isProbabilityMeasure (hBU hy)
      exact tendsto_integral_of_dominated_convergence (fun _ : X ↦ ‖g‖)
        (fun m ↦ (f m).continuous.aestronglyMeasurable) (integrable_const ‖g‖)
        (fun m ↦ Filter.Eventually.of_forall (hf_bound m))
        (Filter.Eventually.of_forall hf_tendsto)
  rw [funext fun m ↦ h.setIntegral_fiber_eq hU ht (f m) hB hBU] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

/-- For a Tjur decomposition on an open set `U ⊆ Y`, the base measure agrees with the pushforward
measure `μ (t ⁻¹' B)` on every Borel subset `B ⊆ U`. -/
theorem IsTjurDecomposition.measure_eq_preimage_of_subset {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {t : X → Y} {U : Set Y} {fam : Y → Measure X}
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    (h : IsTjurDecomposition μ t U fam ν) (hU : IsOpen U) (ht : Continuous t)
    {B : Set Y} (hB : MeasurableSet B) (hBU : B ⊆ U) :
    ν B = μ (t ⁻¹' B) := by
  have hνB_ne_top : ν B ≠ ⊤ :=
    ((measure_mono hBU).trans_lt ((h.measure_eq_preimage hU ht).trans_lt (measure_lt_top μ _))).ne
  have h_real := h.setIntegral_fiber_eq_of_boundedContinuous hU ht (1 : X →ᵇ ℝ) hB hBU
  have h_rhs : ∫ y in B, (∫ _, (1 : ℝ) ∂fam y) ∂ν = ν.real B := by
    have h_congr : ∫ y in B, (∫ _, (1 : ℝ) ∂fam y) ∂ν = ∫ _ in B, (1 : ℝ) ∂ν :=
      setIntegral_congr_fun hB fun y hy ↦ by
        have : IsProbabilityMeasure (fam y) := h.isProbabilityMeasure (hBU hy)
        simp
    rw [h_congr, setIntegral_const, smul_eq_mul, mul_one]
  change ∫ _ in t ⁻¹' B, (1 : ℝ) ∂μ = ∫ y in B, (∫ _, (1 : ℝ) ∂fam y) ∂ν at h_real
  rw [setIntegral_const, smul_eq_mul, mul_one, h_rhs, Measure.real, Measure.real] at h_real
  exact (ENNReal.toReal_eq_toReal_iff' hνB_ne_top (measure_ne_top μ _)).mp h_real.symm

/-- **Functorial pushforward of Tjur decompositions**: if `fam` is a Tjur decomposition of a finite
Borel measure `μ` along `r ∘ s` on an open set `U ⊆ Y`, then `y ↦ (fam y).map s` is a Tjur
decomposition of `μ.map s` along `r` on `U` with respect to the same base measure `ν`. -/
theorem IsTjurDecomposition.map_of_continuous {X Z Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    {s : X → Z} (hs : Continuous s) {r : Z → Y} (hr : Continuous r)
    {U : Set Y} (hU : IsOpen U) {fam : Y → Measure X}
    (h : IsTjurDecomposition μ (r ∘ s) U fam ν) :
    IsTjurDecomposition (μ.map s) r U (fun y ↦ (fam y).map s) ν := by
  rw [isTjurDecomposition_iff]
  refine ⟨fun y hy ↦ ?_, fun g ↦ ?_, fun y hy ↦ ?_, fun g ↦ ?_⟩
  · have : IsProbabilityMeasure (fam y) := h.isProbabilityMeasure hy
    exact ⟨by rw [Measure.map_apply hs.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  · let gb : X →ᵇ ℝ := g.toBoundedContinuousFunction.compContinuous ⟨s, hs⟩
    have h_eq : (fun y ↦ ∫ z, g z ∂(fam y).map s) = fun y ↦ ∫ x, gb x ∂fam y :=
      funext fun _ ↦ integral_map hs.aemeasurable (map_continuous g).aestronglyMeasurable
    rw [h_eq]
    exact h.continuousOn_integral_boundedContinuous gb
  · rw [Measure.map_apply hs.measurable (isClosed_singleton.preimage hr).isOpen_compl.measurableSet]
    exact h.measure_compl_fiber_eq_zero hy
  · let gb : X →ᵇ ℝ := g.toBoundedContinuousFunction.compContinuous ⟨s, hs⟩
    have h_lhs : ∫ z in r ⁻¹' U, g z ∂(μ.map s) = ∫ x in (r ∘ s) ⁻¹' U, gb x ∂μ := by
      rw [Measure.restrict_map hs.measurable (hU.preimage hr).measurableSet]
      exact integral_map hs.aemeasurable (map_continuous g).aestronglyMeasurable
    have h_rhs : ∫ y in U, (∫ z, g z ∂(fam y).map s) ∂ν =
        ∫ y in U, (∫ x, gb x ∂fam y) ∂ν :=
      setIntegral_congr_fun hU.measurableSet fun _ _ ↦
        integral_map hs.aemeasurable g.continuous.aestronglyMeasurable
    rw [h_lhs, h_rhs]
    exact h.setIntegral_fiber_eq_of_boundedContinuous hU (hr.comp hs) gb hU.measurableSet Subset.rfl

end BoundedContinuousDecomposition

/-! ### 3. Tjur's Equivalence Theorem -/

section TjurEquivalence

/-- **Forward direction of Tjur's Equivalence Theorem**: if `fam` is a Tjur decomposition of a
finite Borel measure `μ` along a continuous map `t : X → Y` on an open set `U ⊆ Y` with respect to
the pushforward measure `μ.map t`, then `fam y` is a Tjur conditional probability of `μ` given
`t x = y` at every point `y ∈ U`. -/
theorem IsTjurDecomposition.isTjurCondProb {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {t : X → Y} (ht : Continuous t)
    {U : Set Y} (hU : IsOpen U) {fam : Y → Measure X}
    (h : IsTjurDecomposition μ t U fam (μ.map t)) {y : Y} (hy : y ∈ U) :
    IsTjurCondProb μ t y (fam y) := by
  rw [isTjurCondProb_iff]
  refine ⟨h.isProbabilityMeasure hy, fun f ε hε ↦ ?_⟩
  let Φ : Y → ℝ := fun z ↦ ∫ x, f x ∂fam z
  obtain ⟨W, hW_open, hyW, hWU⟩ := continuousOn_iff.mp (h.continuousOn_integral f) y hy
    (Metric.ball (Φ y) (ε / 2)) Metric.isOpen_ball (Metric.mem_ball_self (half_pos hε))
  refine ⟨U ∩ W, hU.inter hW_open, ⟨hy, hyW⟩, fun B hB hBV hB_pos ↦ ?_⟩
  have hBU : B ⊆ U := hBV.trans inter_subset_left
  set c : ℝ := (μ.map t).real B
  have hc_pos : 0 < c := ENNReal.toReal_pos hB_pos.ne' (measure_ne_top _ _)
  have hΦ_int : IntegrableOn Φ B (μ.map t) :=
    ⟨((h.continuousOn_integral f).mono hBU).aestronglyMeasurable hB,
      HasFiniteIntegral.of_bounded ((ae_restrict_mem hB).mono fun z hz ↦ by
        have : IsProbabilityMeasure (fam z) := h.isProbabilityMeasure (hBU hz)
        exact norm_integral_cc_le (fam z) f)⟩
  have h_const_int : IntegrableOn (fun _ : Y ↦ Φ y) B (μ.map t) := integrableOn_const
  have h_const_eq : Φ y = c⁻¹ * ∫ _ in B, Φ y ∂(μ.map t) := by
    rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  rw [h.setIntegral_fiber_eq hU ht f hB hBU]
  calc |Φ y - c⁻¹ * ∫ z in B, Φ z ∂(μ.map t)|
    _ = |c⁻¹ * ∫ _ in B, Φ y ∂(μ.map t) - c⁻¹ * ∫ z in B, Φ z ∂(μ.map t)| := by
        conv_lhs => rw [h_const_eq]
    _ = c⁻¹ * ‖∫ z in B, (Φ y - Φ z) ∂(μ.map t)‖ := by
        rw [← mul_sub, ← integral_sub h_const_int hΦ_int, abs_mul,
          abs_of_pos (inv_pos.mpr hc_pos), Real.norm_eq_abs]
    _ ≤ c⁻¹ * ∫ z in B, ‖Φ y - Φ z‖ ∂(μ.map t) :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hc_pos.le)
    _ ≤ c⁻¹ * ∫ _ in B, (ε / 2) ∂(μ.map t) := by
        refine mul_le_mul_of_nonneg_left
          (setIntegral_mono_on (h_const_int.sub hΦ_int).norm integrableOn_const hB fun z hz ↦ ?_)
          (inv_nonneg.mpr hc_pos.le)
        have hz_ball : Φ z ∈ Metric.ball (Φ y) (ε / 2) := hWU ⟨(hBV hz).2, (hBV hz).1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hz_ball
        exact (Real.norm_eq_abs _).trans_le hz_ball.le
    _ = ε / 2 := by
        rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    _ < ε := half_lt_self hε

private def disjointCoverPieces {Y : Type*} (K : Set Y) {n : ℕ} (W : Fin n → Set Y)
    (k : Fin n) : Set Y :=
  (K ∩ W k) \ ⋃ (j : Fin n) (_ : j < k), W j

private lemma measurableSet_disjointCoverPieces {Y : Type*} [MeasurableSpace Y] {K : Set Y}
    (hK : MeasurableSet K) {n : ℕ} {W : Fin n → Set Y} (hW : ∀ k, MeasurableSet (W k))
    (k : Fin n) :
    MeasurableSet (disjointCoverPieces K W k) :=
  (hK.inter (hW k)).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hW j)

private lemma disjointCoverPieces_subset_right {Y : Type*} (K : Set Y) {n : ℕ}
    (W : Fin n → Set Y) (k : Fin n) :
    disjointCoverPieces K W k ⊆ W k :=
  sdiff_subset.trans inter_subset_right

private lemma pairwise_disjoint_disjointCoverPieces {Y : Type*} (K : Set Y) {n : ℕ}
    (W : Fin n → Set Y) :
    Pairwise (Disjoint on disjointCoverPieces K W) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_left.mpr fun _ hyi hyj ↦ hyj.2 (mem_iUnion₂.mpr ⟨i, hlt, hyi.1.2⟩)
  · exact disjoint_left.mpr fun _ hyi hyj ↦ hyi.2 (mem_iUnion₂.mpr ⟨j, hgt, hyj.1.2⟩)

private lemma iUnion_disjointCoverPieces {Y : Type*} {K : Set Y} {n : ℕ} {W : Fin n → Set Y}
    (hcov : K ⊆ ⋃ k : Fin n, W k) :
    (⋃ k : Fin n, disjointCoverPieces K W k) = K := by
  refine Subset.antisymm (iUnion_subset fun _ ↦ sdiff_subset.trans inter_subset_left) fun y hyK ↦ ?_
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n, y ∈ W ⟨m, hm⟩ := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov hyK)
    exact ⟨k.val, k.isLt, hk⟩
  let m := Nat.find hex
  obtain ⟨hm, hym⟩ := Nat.find_spec hex
  refine mem_iUnion.mpr ⟨⟨m, hm⟩, ⟨hyK, hym⟩, ?_⟩
  rw [mem_iUnion₂]
  rintro ⟨j, hj_lt, hyj⟩
  exact Nat.find_min hex hj_lt ⟨j.isLt, hyj⟩

private lemma setIntegral_isCompact_eq_of_forall_isTjurCondProb {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {t : X → Y} (ht : Continuous t)
    {U : Set Y} {fam : Y → Measure X}
    (hcond : ∀ y ∈ U, IsTjurCondProb μ t y (fam y))
    (hcont : ∀ f : C_c(X, ℝ), ContinuousOn (fun y ↦ ∫ x, f x ∂fam y) U)
    (f : C_c(X, ℝ)) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∫ x in t ⁻¹' K, f x ∂μ = ∫ y in K, (∫ x, f x ∂fam y) ∂(μ.map t) := by
  let Φ : Y → ℝ := fun y ↦ ∫ x, f x ∂fam y
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hΦ_intOn : ∀ {B : Set Y}, MeasurableSet B → B ⊆ U → IntegrableOn Φ B (μ.map t) :=
    fun {B} hB hBU ↦ ⟨((hcont f).mono hBU).aestronglyMeasurable hB,
      HasFiniteIntegral.of_bounded ((ae_restrict_mem hB).mono fun z hz ↦ by
        have : IsProbabilityMeasure (fam z) := (hcond z (hBU hz)).isProbabilityMeasure
        exact norm_integral_cc_le (fam z) f)⟩
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq]
  let C : ℝ := (μ.map t).real K + 1
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hC_pos)
  -- Step 1: obtain local neighborhood discrepancy bounds around each point of `K`
  have hlocal : ∀ p : K, ∃ V : Set Y, IsOpen V ∧ (p : Y) ∈ V ∧
      ∀ B : Set Y, MeasurableSet B → B ⊆ K ∩ V →
        |∫ x in t ⁻¹' B, f x ∂μ - ∫ z in B, Φ z ∂(μ.map t)| ≤
          2 * δ * (μ.map t).real B := fun p ↦ by
    have hpU : (p : Y) ∈ U := hKU p.property
    obtain ⟨W₁, hW₁_open, hpW₁, hW₁U⟩ := continuousOn_iff.mp (hcont f) p hpU
      (Metric.ball (Φ p) δ) Metric.isOpen_ball (Metric.mem_ball_self hδ)
    obtain ⟨W₂, hW₂_open, hpW₂, hW₂_cond⟩ :=
      (hcond p hpU).exists_isOpen_abs_sub_lt f hδ
    refine ⟨W₁ ∩ W₂, hW₁_open.inter hW₂_open, ⟨hpW₁, hpW₂⟩, fun B hB hBKV ↦ ?_⟩
    have hBU : B ⊆ U := (hBKV.trans inter_subset_left).trans hKU
    by_cases hB0 : (μ.map t) B = 0
    · have hpre0 : μ (t ⁻¹' B) = 0 := by rwa [Measure.map_apply ht.measurable hB] at hB0
      simp [Measure.restrict_eq_zero.mpr hB0, Measure.restrict_eq_zero.mpr hpre0,
        Measure.real, hB0]
    · have hB_pos : 0 < (μ.map t) B := pos_iff_ne_zero.mpr hB0
      set c : ℝ := (μ.map t).real B
      have hc_pos : 0 < c := ENNReal.toReal_pos hB0 (measure_ne_top _ _)
      have h1_lt := hW₂_cond B hB ((hBKV.trans inter_subset_right).trans inter_subset_right) hB_pos
      have h1 : |∫ x in t ⁻¹' B, f x ∂μ - c * Φ p| ≤ δ * c := by
        have h_eq : ∫ x in t ⁻¹' B, f x ∂μ - c * Φ p =
            c * (c⁻¹ * ∫ x in t ⁻¹' B, f x ∂μ - Φ p) := by field_simp [hc_pos.ne']
        rw [h_eq, abs_mul, abs_of_pos hc_pos, abs_sub_comm, mul_comm δ c]
        exact mul_le_mul_of_nonneg_left h1_lt.le hc_pos.le
      have h2 : |c * Φ p - ∫ z in B, Φ z ∂(μ.map t)| ≤ δ * c := by
        have h_const_int : IntegrableOn (fun _ : Y ↦ Φ p) B (μ.map t) := integrableOn_const
        have hc_const : c * Φ p = ∫ _ in B, Φ p ∂(μ.map t) := by rw [setIntegral_const, smul_eq_mul]
        rw [hc_const, ← integral_sub h_const_int (hΦ_intOn hB hBU), ← Real.norm_eq_abs]
        calc ‖∫ z in B, (Φ p - Φ z) ∂(μ.map t)‖
          _ ≤ ∫ z in B, ‖Φ p - Φ z‖ ∂(μ.map t) := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in B, δ ∂(μ.map t) := by
              refine setIntegral_mono_on (h_const_int.sub (hΦ_intOn hB hBU)).norm
                integrableOn_const hB fun z hz ↦ ?_
              have hz_ball : Φ z ∈ Metric.ball (Φ p) δ :=
                hW₁U ⟨(hBKV hz).2.1, hBU hz⟩
              rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hz_ball
              exact (Real.norm_eq_abs _).trans_le hz_ball.le
          _ = δ * c := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      calc |∫ x in t ⁻¹' B, f x ∂μ - ∫ z in B, Φ z ∂(μ.map t)|
        _ = |(∫ x in t ⁻¹' B, f x ∂μ - c * Φ p) + (c * Φ p - ∫ z in B, Φ z ∂(μ.map t))| := by
            ring_nf
        _ ≤ |∫ x in t ⁻¹' B, f x ∂μ - c * Φ p| + |c * Φ p - ∫ z in B, Φ z ∂(μ.map t)| :=
            abs_add_le _ _
        _ ≤ δ * c + δ * c := add_le_add h1 h2
        _ = 2 * δ * c := by ring
  -- Step 2: extract a finite subcover and disjointify into Borel pieces `B k`
  choose V hV_open hpV hV_est using hlocal
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover V (fun p ↦ hV_open p) fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, hpV ⟨y, hy⟩⟩
  classical
  let n := s.card
  let e : Fin n ≃ s := s.equivFin.symm
  let W : Fin n → Set Y := fun k ↦ V (e k).val
  have hcov : K ⊆ ⋃ k : Fin n, W k := fun y hy ↦ by
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hs_cov hy)
    obtain ⟨hp_s, hyV⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨e.symm ⟨p, hp_s⟩, by simpa [W] using hyV⟩
  let B : Fin n → Set Y := disjointCoverPieces K W
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    measurableSet_disjointCoverPieces hK_meas (fun j ↦ (hV_open (e j).val).measurableSet) k
  have hB_disj : Pairwise (Disjoint on B) := pairwise_disjoint_disjointCoverPieces K W
  have hB_union : (⋃ k ∈ (Finset.univ : Finset (Fin n)), B k) = K := by
    simpa [B] using iUnion_disjointCoverPieces hcov
  have hpre_union : (⋃ k ∈ (Finset.univ : Finset (Fin n)), t ⁻¹' B k) = t ⁻¹' K := by
    rw [← preimage_iUnion₂, hB_union]
  -- Step 3: sum the local bounds across the disjoint pieces `B k`
  have h_sum_lhs : ∫ x in t ⁻¹' K, f x ∂μ = ∑ k : Fin n, ∫ x in t ⁻¹' B k, f x ∂μ := by
    rw [← hpre_union]
    exact integral_biUnion_finset Finset.univ (fun k _ ↦ (hB_meas k).preimage ht.measurable)
      (fun i _ j _ hij ↦ (hB_disj hij).preimage t)
      (fun _ _ ↦ (integrable_cc_of_isFiniteMeasure μ f).integrableOn)
  have h_sum_rhs : ∫ z in K, Φ z ∂(μ.map t) = ∑ k : Fin n, ∫ z in B k, Φ z ∂(μ.map t) := by
    rw [← hB_union]
    exact integral_biUnion_finset Finset.univ (fun k _ ↦ hB_meas k)
      (fun i _ j _ hij ↦ hB_disj hij)
      (fun k _ ↦ hΦ_intOn (hB_meas k) ((sdiff_subset.trans inter_subset_left).trans hKU))
  have h_sum_meas : ∑ k : Fin n, (μ.map t).real (B k) = (μ.map t).real K := by
    have h1 : ∫ _ in K, (1 : ℝ) ∂(μ.map t) = ∑ k : Fin n, ∫ _ in B k, (1 : ℝ) ∂(μ.map t) := by
      rw [← hB_union]
      exact integral_biUnion_finset Finset.univ (fun k _ ↦ hB_meas k)
        (fun i _ j _ hij ↦ hB_disj hij) (fun _ _ ↦ integrableOn_const)
    simpa using h1.symm
  rw [h_sum_lhs, h_sum_rhs, ← Finset.sum_sub_distrib]
  calc |∑ k : Fin n, (∫ x in t ⁻¹' B k, f x ∂μ - ∫ z in B k, Φ z ∂(μ.map t))|
    _ ≤ ∑ k : Fin n, |∫ x in t ⁻¹' B k, f x ∂μ - ∫ z in B k, Φ z ∂(μ.map t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, 2 * δ * (μ.map t).real (B k) :=
        Finset.sum_le_sum fun k _ ↦ hV_est (e k).val (B k) (hB_meas k) sdiff_subset
    _ = 2 * δ * (μ.map t).real K := by rw [← Finset.mul_sum, h_sum_meas]
    _ ≤ 2 * δ * C := mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (by positivity)
    _ = ε := by dsimp [δ]; field_simp [hC_pos.ne']

/-- **Automatic weak-$*$ continuity of Tjur conditional probabilities on open support subsets**: if
`U ⊆ (μ.map t).support` is open and `fam y` is a Tjur conditional probability at every `y ∈ U`,
then `y ↦ ∫ x, f x ∂fam y` is automatically continuous on `U` for every `f : C_c(X, ℝ)`. -/
lemma continuousOn_integral_of_forall_isTjurCondProb {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {t : X → Y} {U : Set Y} (hU : IsOpen U) (hsupp : U ⊆ (μ.map t).support)
    {fam : Y → Measure X} (hcond : ∀ y ∈ U, IsTjurCondProb μ t y (fam y)) (f : C_c(X, ℝ)) :
    ContinuousOn (fun y ↦ ∫ x, f x ∂fam y) U := by
  intro y₀ hy₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V₀, hV₀_open, hy₀V₀, hV₀⟩ :=
    (hcond y₀ hy₀).exists_isOpen_abs_sub_lt f (half_pos hε)
  filter_upwards [nhdsWithin_le_nhds ((hV₀_open.inter hU).mem_nhds ⟨hy₀V₀, hy₀⟩)]
    with y ⟨hyV₀, hyU⟩
  obtain ⟨Vy, hVy_open, hyVy, hVy⟩ :=
    (hcond y hyU).exists_isOpen_abs_sub_lt f (half_pos hε)
  let B : Set Y := Vy ∩ (V₀ ∩ U)
  have hB_open : IsOpen B := hVy_open.inter (hV₀_open.inter hU)
  have hB_pos : 0 < (μ.map t) B :=
    (Measure.mem_support_iff_forall y).mp (hsupp hyU) B (hB_open.mem_nhds ⟨hyVy, hyV₀, hyU⟩)
  have hb_y := hVy B hB_open.measurableSet inter_subset_left hB_pos
  have hb_0 := hV₀ B hB_open.measurableSet (inter_subset_right.trans inter_subset_left) hB_pos
  set avg : ℝ := ((μ.map t).real B)⁻¹ * ∫ x in t ⁻¹' B, f x ∂μ
  rw [Real.dist_eq]
  calc |∫ x, f x ∂fam y - ∫ x, f x ∂fam y₀|
    _ = |(∫ x, f x ∂fam y - avg) + (avg - ∫ x, f x ∂fam y₀)| := by ring_nf
    _ ≤ |∫ x, f x ∂fam y - avg| + |avg - ∫ x, f x ∂fam y₀| := abs_add_le _ _
    _ = |∫ x, f x ∂fam y - avg| + |∫ x, f x ∂fam y₀ - avg| := by rw [abs_sub_comm avg]
    _ < ε / 2 + ε / 2 := add_lt_add hb_y hb_0
    _ = ε := add_halves ε

/-- **Converse direction of Tjur's Equivalence Theorem**: on an open subset
`U ⊆ (μ.map t).support` of a second-countable locally compact Hausdorff Borel target `Y`, if
`fam y` is a Tjur conditional probability of a finite Borel measure `μ` along a continuous map
`t : X → Y` at every `y ∈ U`, then `fam` is a Tjur decomposition of `μ` with respect to `t` and
`μ.map t` on `U`. -/
theorem isTjurDecomposition_of_forall_isTjurCondProb {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {t : X → Y} (ht : Continuous t)
    {U : Set Y} (hU : IsOpen U) (hsupp : U ⊆ (μ.map t).support) {fam : Y → Measure X}
    (hcond : ∀ y ∈ U, IsTjurCondProb μ t y (fam y)) :
    IsTjurDecomposition μ t U fam (μ.map t) := by
  have hcont : ∀ f : C_c(X, ℝ), ContinuousOn (fun y ↦ ∫ x, f x ∂fam y) U :=
    continuousOn_integral_of_forall_isTjurCondProb hU hsupp hcond
  rw [isTjurDecomposition_iff]
  refine ⟨fun y hy ↦ (hcond y hy).isProbabilityMeasure, hcont,
    fun y hy ↦ (hcond y hy).measure_compl_fiber_eq_zero ht (hsupp hy), fun f ↦ ?_⟩
  -- Step 1: exhaust the open set `U` by compact subsets `K m`
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let E : CompactExhaustion U := CompactExhaustion.choice U
  let K : ℕ → Set Y := fun m ↦ Subtype.val '' E m
  have hK_comp : ∀ m, IsCompact (K m) := fun m ↦ (E.isCompact m).image continuous_subtypeVal
  have hK_meas : ∀ m, MeasurableSet (K m) := fun m ↦ (hK_comp m).isClosed.measurableSet
  have hKU : ∀ m, K m ⊆ U := fun m ↦ Subtype.coe_image_subset U (E m)
  let Φ : Y → ℝ := fun y ↦ ∫ x, f x ∂fam y
  have h_eq_m : ∀ m, ∫ x in t ⁻¹' U, (t ⁻¹' K m).indicator f x ∂μ =
      ∫ y in U, (K m).indicator Φ y ∂(μ.map t) := fun m ↦ by
    rw [setIntegral_indicator ((hK_meas m).preimage ht.measurable),
      inter_eq_self_of_subset_right (preimage_mono (hKU m)),
      setIntegral_indicator (hK_meas m), inter_eq_self_of_subset_right (hKU m)]
    exact setIntegral_isCompact_eq_of_forall_isTjurCondProb ht hcond hcont f (hK_comp m) (hKU m)
  -- Step 2: pass to the limit along `K m ↗ U` via dominated convergence on both sides
  have h_lhs : Tendsto (fun m ↦ ∫ x in t ⁻¹' U, (t ⁻¹' K m).indicator f x ∂μ) atTop
      (𝓝 (∫ x in t ⁻¹' U, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : X ↦ ‖f.toBoundedContinuousFunction‖)
      (fun m ↦ f.continuous.aestronglyMeasurable.indicator ((hK_meas m).preimage ht.measurable))
      (integrable_const _) (fun m ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      ((ae_restrict_mem (hU.measurableSet.preimage ht.measurable)).mono fun x hxU ↦ ?_)
    · by_cases hx : x ∈ t ⁻¹' K m
      · exact (indicator_of_mem hx f ▸ f.toBoundedContinuousFunction.norm_coe_le_norm x)
      · simp [hx]
    · obtain ⟨M, hM⟩ := E.exists_mem ⟨t x, hxU⟩
      exact tendsto_atTop_of_eventually_const fun m hm ↦
        indicator_of_mem (show x ∈ t ⁻¹' K m from ⟨⟨t x, hxU⟩, E.subset hm hM, rfl⟩) f
  have h_rhs : Tendsto (fun m ↦ ∫ y in U, (K m).indicator Φ y ∂(μ.map t)) atTop
      (𝓝 (∫ y in U, Φ y ∂(μ.map t))) := by
    have hΦ_meas : AEStronglyMeasurable Φ ((μ.map t).restrict U) :=
      (hcont f).aestronglyMeasurable hU.measurableSet
    refine tendsto_integral_of_dominated_convergence (fun _ : Y ↦ ‖f.toBoundedContinuousFunction‖)
      (fun m ↦ hΦ_meas.indicator (hK_meas m)) (integrable_const _)
      (fun m ↦ (ae_restrict_mem hU.measurableSet).mono fun y hyU ↦ ?_)
      ((ae_restrict_mem hU.measurableSet).mono fun y hyU ↦ ?_)
    · by_cases hy : y ∈ K m
      · rw [indicator_of_mem hy]
        have : IsProbabilityMeasure (fam y) := (hcond y hyU).isProbabilityMeasure
        exact norm_integral_cc_le (fam y) f
      · simp [hy]
    · obtain ⟨M, hM⟩ := E.exists_mem ⟨y, hyU⟩
      exact tendsto_atTop_of_eventually_const fun m hm ↦
        indicator_of_mem (show y ∈ K m from ⟨⟨y, hyU⟩, E.subset hm hM, rfl⟩) Φ
  rw [funext h_eq_m] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

/-- **Tjur's Equivalence Theorem**: on an open subset `U ⊆ (μ.map t).support` (for second-countable
locally compact Hausdorff Borel spaces `X` and `Y`, finite Borel measure `μ`, and continuous
`t : X → Y`), a family `fam : Y → Measure X` is a Tjur measure decomposition of `μ` with respect to
`t` and `μ.map t` on `U` if and only if `fam y` is a Tjur conditional probability at every
`y ∈ U`. -/
theorem isTjurDecomposition_iff_forall_isTjurCondProb {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {t : X → Y} (ht : Continuous t)
    {U : Set Y} (hU : IsOpen U) (hsupp : U ⊆ (μ.map t).support) {fam : Y → Measure X} :
    IsTjurDecomposition μ t U fam (μ.map t) ↔
      ∀ y ∈ U, IsTjurCondProb μ t y (fam y) :=
  ⟨fun h _ hy ↦ h.isTjurCondProb ht hU hy,
    isTjurDecomposition_of_forall_isTjurCondProb ht hU hsupp⟩

/-- **Pointwise uniqueness of Tjur decompositions on open support subsets**: any two Tjur
decompositions of a finite Borel measure `μ` along a continuous map `t : X → Y` with respect to
`μ.map t` on an open set `U ⊆ (μ.map t).support` agree pointwise at every `y ∈ U`. -/
theorem IsTjurDecomposition.eqOn_of_subset_support {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {t : X → Y} (ht : Continuous t)
    {U : Set Y} (hU : IsOpen U) (hsupp : U ⊆ (μ.map t).support)
    {fam₁ fam₂ : Y → Measure X}
    (h₁ : IsTjurDecomposition μ t U fam₁ (μ.map t))
    (h₂ : IsTjurDecomposition μ t U fam₂ (μ.map t)) :
    EqOn fam₁ fam₂ U :=
  fun _ hy ↦ (h₁.isTjurCondProb ht hU hy).unique (h₂.isTjurCondProb ht hU hy) (hsupp hy)

end TjurEquivalence

end MeasureTheory
