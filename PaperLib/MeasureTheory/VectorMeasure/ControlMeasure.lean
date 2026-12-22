module

public import PaperLib.MeasureTheory.VectorMeasure.Semivariation

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Pettis $\varepsilon$-$\delta$ Continuity and Bartle–Dunford–Schwartz Control Measures

This module develops quantitative $\varepsilon$-$\delta$ continuity and Bartle–Dunford–Schwartz
control measures for countably additive vector measures $\mu: \Sigma \to E$ on an arbitrary
measurable space $(X, \Sigma)$:

1. **Quantitative $\varepsilon$-$\delta$ continuity and Pettis equivalence**:
   `MeasureTheory.VectorMeasure.IsEpsDeltaContinuous` expresses norm $\varepsilon$-$\delta$
   continuity of $\mu$ with respect to any nonnegative measure $\nu$. In normed additive commutative
   groups, $\mu \ll \nu$ is equivalent to $\varepsilon$-$\delta$ continuity
   (`MeasureTheory.VectorMeasure.absolutelyContinuous_iff_isEpsDeltaContinuous`). Over $\mathbb{R}$,
   null-set continuity, semivariation nullity, scalar continuity $\ell \circ \mu \ll \nu$ for all
   $\ell \in E^*$, norm $\varepsilon$-$\delta$ continuity, and semivariation $\varepsilon$-$\delta$
   continuity are equivalent (`MeasureTheory.VectorMeasure.absolutelyContinuous_tfae`).
2. **Control measures**: `MeasureTheory.VectorMeasure.IsControlMeasure` characterizes finite
   measures sharing the exact same $\mu$-null sets as $\mu$, yielding reverse $\varepsilon$-$\delta$
   semivariation control and mutual absolute continuity of control measures.
3. **Bartle–Dunford–Schwartz control measure theorem**: every vector measure into a real normed
   space admits a finite control measure $\nu \le \lVert \mu \rVert_{\mathrm{sv}}$ formed as a
   dyadic convex combination of unit-ball scalar variations
   (`MeasureTheory.VectorMeasure.exists_bartleDunfordSchwartz_controlMeasure`,
   `MeasureTheory.VectorMeasure.controlMeasure`).

## Main declarations

- `MeasureTheory.VectorMeasure.IsEpsDeltaContinuous`
- `MeasureTheory.VectorMeasure.absolutelyContinuous_iff_isEpsDeltaContinuous`
- `MeasureTheory.VectorMeasure.absolutelyContinuous_tfae`
- `MeasureTheory.VectorMeasure.IsControlMeasure`
- `MeasureTheory.VectorMeasure.exists_bartleDunfordSchwartz_controlMeasure`
- `MeasureTheory.VectorMeasure.controlMeasure`

## Source correspondence

- Subsection:
  - Definition:
    `MeasureTheory.VectorMeasure.IsEpsDeltaContinuous`,
    `MeasureTheory.VectorMeasure.isEpsDeltaContinuous_def`,
    `MeasureTheory.VectorMeasure.isEpsDeltaContinuous_iff`,
    `MeasureTheory.VectorMeasure.isEpsDeltaContinuous_iff_ennreal`,
    `MeasureTheory.VectorMeasure.isEpsDeltaContinuous_iff_enorm`,
    `MeasureTheory.VectorMeasure.isEpsDeltaContinuous_zero`,
    `MeasureTheory.VectorMeasure.IsEpsDeltaContinuous.neg`,
    `MeasureTheory.VectorMeasure.isEpsDeltaContinuous_neg_iff`,
    `MeasureTheory.VectorMeasure.IsEpsDeltaContinuous.add`,
    `MeasureTheory.VectorMeasure.IsEpsDeltaContinuous.sub`,
    `MeasureTheory.VectorMeasure.IsEpsDeltaContinuous.smul`,
    `MeasureTheory.VectorMeasure.IsEpsDeltaContinuous.mono_measure`,
    `MeasureTheory.VectorMeasure.IsEpsDeltaContinuous.restrict`,
    `MeasureTheory.VectorMeasure.isEpsDeltaContinuous_dirac`,
    `MeasureTheory.VectorMeasure.exists_isEpsDeltaContinuous_and_ne_zero`,
    `MeasureTheory.VectorMeasure.exists_not_isEpsDeltaContinuous`
  - Proposition:
    `MeasureTheory.VectorMeasure.IsEpsDeltaContinuous.absolutelyContinuous`,
    `MeasureTheory.VectorMeasure.AbsolutelyContinuous.isEpsDeltaContinuous`,
    `MeasureTheory.VectorMeasure.absolutelyContinuous_iff_isEpsDeltaContinuous`,
    `MeasureTheory.VectorMeasure.IsEpsDeltaContinuous.forall_eps_exists_delta_semivariation`,
    `MeasureTheory.VectorMeasure.absolutelyContinuous_tfae`,
    `MeasureTheory.VectorMeasure.absolutelyContinuous_iff_semivariation_eq_zero`,
    `MeasureTheory.VectorMeasure.absolutelyContinuous_iff_forall_strongDual`,
    `MeasureTheory.VectorMeasure.absolutelyContinuous_iff_forall_pos_semivariation_lt`,
    `MeasureTheory.VectorMeasure.isEpsDeltaContinuous_iff_forall_pos_semivariation_lt`,
    `MeasureTheory.VectorMeasure.isEpsDeltaContinuous_iff_forall_eps_semivariation_lt`,
    `MeasureTheory.VectorMeasure.absolutelyContinuous_iff_forall_eps_semivariation_lt`
  - Definition:
    `MeasureTheory.VectorMeasure.IsControlMeasure`,
    `MeasureTheory.VectorMeasure.isControlMeasure_def`,
    `MeasureTheory.VectorMeasure.isControlMeasure_iff`,
    `MeasureTheory.VectorMeasure.IsControlMeasure.isFiniteMeasure`,
    `MeasureTheory.VectorMeasure.IsControlMeasure.measure_eq_zero_iff`,
    `MeasureTheory.VectorMeasure.IsControlMeasure.absolutelyContinuous`,
    `MeasureTheory.VectorMeasure.IsControlMeasure.absolutelyContinuous_measure`,
    `MeasureTheory.VectorMeasure.IsControlMeasure.of_mutuallyAbsolutelyContinuous`,
    `MeasureTheory.VectorMeasure.isControlMeasure_zero_iff`,
    `MeasureTheory.VectorMeasure.isControlMeasure_zero`,
    `MeasureTheory.VectorMeasure.isControlMeasure_dirac`,
    `MeasureTheory.VectorMeasure.exists_isControlMeasure_and_ne_zero`,
    `MeasureTheory.VectorMeasure.exists_not_isControlMeasure`,
    `MeasureTheory.VectorMeasure.IsControlMeasure.neg`,
    `MeasureTheory.VectorMeasure.isControlMeasure_neg_iff`,
    `MeasureTheory.VectorMeasure.IsControlMeasure.isEpsDeltaContinuous`,
    `MeasureTheory.VectorMeasure.isControlMeasure_variation_of_isFiniteMeasure`,
    `MeasureTheory.VectorMeasure.isControlMeasure_iff_semivariation`,
    `MeasureTheory.VectorMeasure.IsControlMeasure.measure_eq_zero_iff_semivariation_eq_zero`,
    `MeasureTheory.VectorMeasure.IsControlMeasure.forall_eps_exists_delta_semivariation`,
    `MeasureTheory.VectorMeasure.IsControlMeasure.forall_pos_exists_semivariation_lt_imp_measure_lt`
  - Theorem:
    `MeasureTheory.VectorMeasure.exists_bartleDunfordSchwartz_controlMeasure`,
    `MeasureTheory.VectorMeasure.controlMeasure`,
    `MeasureTheory.VectorMeasure.controlMeasure_def`,
    `MeasureTheory.VectorMeasure.controlMeasure_le_semivariation`,
    `MeasureTheory.VectorMeasure.isControlMeasure_controlMeasure`,
    `MeasureTheory.VectorMeasure.isFiniteMeasure_controlMeasure`,
    `MeasureTheory.VectorMeasure.controlMeasure_apply_eq_zero_iff`,
    `MeasureTheory.VectorMeasure.controlMeasure_eq_zero_iff`
-/

public section

open Set Filter
open scoped ENNReal NNReal Topology Function

namespace MeasureTheory.VectorMeasure

private lemma two_inv_pow_pos (n : ℕ) : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ n :=
  ENNReal.pow_pos (by norm_num) n

private lemma tsum_two_inv_pow_add_succ (n : ℕ) :
    ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + k + 1) = (2⁻¹ : ℝ≥0∞) ^ n := by
  calc ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + k + 1)
    _ = (2⁻¹ : ℝ≥0∞) ^ n * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      rw [← ENNReal.tsum_mul_left]; congr 1 with k; rw [add_assoc, pow_add]
    _ = (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
        ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

private lemma eq_zero_of_forall_le_two_inv_pow {a : ℝ≥0∞}
    (h : ∀ n : ℕ, a ≤ (2⁻¹ : ℝ≥0∞) ^ n) : a = 0 :=
  le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) h)
    zero_le

private lemma exists_pos_real_ofReal_le {δ₀ : ℝ≥0∞} (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ δ₀ := by
  let m : ℝ≥0∞ := min 1 δ₀
  have hm_top : m ≠ ∞ := ((min_le_left 1 δ₀).trans_lt ENNReal.one_lt_top).ne
  refine ⟨m.toReal, ENNReal.toReal_pos (lt_min zero_lt_one hδ₀).ne' hm_top, ?_⟩
  rw [ENNReal.ofReal_toReal hm_top]
  exact min_le_right 1 δ₀

/-! ### Quantitative $\varepsilon$-$\delta$ Continuity -/

section IsEpsDeltaContinuous

variable {X E : Type*} {mX : MeasurableSpace X} [SeminormedAddCommGroup E]
  {μ μ₁ μ₂ : VectorMeasure X E} {ν ν₁ ν₂ : Measure X}

/-- Quantitative $\varepsilon$-$\delta$ continuity of $\mu : \Sigma \to E$ with respect to a
nonnegative measure $\nu$: for every $\varepsilon > 0$ there exists $\delta > 0$ such that every
measurable set $S$ with $\nu(S) < \delta$ satisfies $\lVert \mu(S) \rVert < \varepsilon$. -/
def IsEpsDeltaContinuous (μ : VectorMeasure X E) (ν : Measure X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ ⦃s : Set X⦄, MeasurableSet s → ν s < ENNReal.ofReal δ → ‖μ s‖ < ε

/-- Definitional unfolding of `IsEpsDeltaContinuous`. -/
lemma isEpsDeltaContinuous_def (μ : VectorMeasure X E) (ν : Measure X) :
    IsEpsDeltaContinuous μ ν = (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃s : Set X⦄, MeasurableSet s → ν s < ENNReal.ofReal δ → ‖μ s‖ < ε) := by rfl

/-- `IsEpsDeltaContinuous μ ν` holds iff for every $\varepsilon > 0$ there exists $\delta > 0$
such that measurable sets with $\nu(s) < \delta$ satisfy $\lVert \mu(s) \rVert < \varepsilon$. -/
@[grind =]
lemma isEpsDeltaContinuous_iff :
    IsEpsDeltaContinuous μ ν ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃s : Set X⦄, MeasurableSet s → ν s < ENNReal.ofReal δ → ‖μ s‖ < ε := by rfl

/-- Characterization of `IsEpsDeltaContinuous` using thresholds $\delta \in (0, \infty]$. -/
lemma isEpsDeltaContinuous_iff_ennreal :
    IsEpsDeltaContinuous μ ν ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ ⦃s : Set X⦄, MeasurableSet s → ν s < δ → ‖μ s‖ < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hμ⟩ := h ε hε
    exact ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, hμ⟩
  · obtain ⟨δ₀, hδ₀, hμ⟩ := h ε hε
    obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_real_ofReal_le hδ₀
    exact ⟨δ, hδ_pos, fun s hs hνs ↦ hμ hs (hνs.trans_le hδ_le)⟩

/-- Characterization of `IsEpsDeltaContinuous` using extended norms $\lVert \mu(S) \rVert_e$. -/
lemma isEpsDeltaContinuous_iff_enorm :
    IsEpsDeltaContinuous μ ν ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ ⦃s : Set X⦄, MeasurableSet s → ν s < δ → ‖μ s‖ₑ < ε := by
  rw [isEpsDeltaContinuous_iff_ennreal]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨ε', hε'_pos, hε'_le⟩ := exists_pos_real_ofReal_le hε
    obtain ⟨δ, hδ_pos, hμ⟩ := h ε' hε'_pos
    exact ⟨δ, hδ_pos, fun s hs hνs ↦ (ofReal_norm (μ s)).symm.trans_lt
      (((ENNReal.ofReal_lt_ofReal_iff hε'_pos).mpr (hμ hs hνs)).trans_le hε'_le)⟩
  · obtain ⟨δ, hδ_pos, hμ⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    exact ⟨δ, hδ_pos, fun s hs hνs ↦
      (ENNReal.ofReal_lt_ofReal_iff hε).mp ((ofReal_norm (μ s)).trans_lt (hμ hs hνs))⟩

/-- The zero vector measure is $\varepsilon$-$\delta$ continuous with respect to any measure. -/
@[simp]
lemma isEpsDeltaContinuous_zero (ν : Measure X) :
    IsEpsDeltaContinuous (0 : VectorMeasure X E) ν :=
  fun _ hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by simpa using hε⟩

/-- Negation preserves $\varepsilon$-$\delta$ continuity. -/
lemma IsEpsDeltaContinuous.neg (h : IsEpsDeltaContinuous μ ν) : IsEpsDeltaContinuous (-μ) ν :=
  fun ε hε ↦ let ⟨δ, hδ, hμ⟩ := h ε hε; ⟨δ, hδ, fun s hs hνs ↦ by simpa using hμ hs hνs⟩

/-- $-\mu$ is $\varepsilon$-$\delta$ continuous with respect to $\nu$ if and only if $\mu$ is. -/
@[simp]
lemma isEpsDeltaContinuous_neg_iff :
    IsEpsDeltaContinuous (-μ) ν ↔ IsEpsDeltaContinuous μ ν :=
  ⟨fun h ↦ neg_neg μ ▸ h.neg, IsEpsDeltaContinuous.neg⟩

/-- Addition of vector measures preserves $\varepsilon$-$\delta$ continuity. -/
lemma IsEpsDeltaContinuous.add (h₁ : IsEpsDeltaContinuous μ₁ ν) (h₂ : IsEpsDeltaContinuous μ₂ ν) :
    IsEpsDeltaContinuous (μ₁ + μ₂) ν := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hμ₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hμ₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hνs ↦ ?_⟩
  have hlt₁ := hνs.trans_le (ENNReal.ofReal_le_ofReal (min_le_left δ₁ δ₂))
  have hlt₂ := hνs.trans_le (ENNReal.ofReal_le_ofReal (min_le_right δ₁ δ₂))
  exact (norm_add_le (μ₁ s) (μ₂ s)).trans_lt ((add_lt_add (hμ₁ hs hlt₁) (hμ₂ hs hlt₂)).trans_eq
    (add_halves ε))

/-- Subtraction of vector measures preserves $\varepsilon$-$\delta$ continuity. -/
lemma IsEpsDeltaContinuous.sub (h₁ : IsEpsDeltaContinuous μ₁ ν) (h₂ : IsEpsDeltaContinuous μ₂ ν) :
    IsEpsDeltaContinuous (μ₁ - μ₂) ν :=
  sub_eq_add_neg μ₁ μ₂ ▸ h₁.add h₂.neg

/-- Scalar multiplication preserves $\varepsilon$-$\delta$ continuity. -/
lemma IsEpsDeltaContinuous.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) (h : IsEpsDeltaContinuous μ ν) : IsEpsDeltaContinuous (c • μ) ν := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]; exact isEpsDeltaContinuous_zero ν
  · intro ε hε
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨δ, hδ, hμ⟩ := h (ε / ‖c‖) (div_pos hε hc_pos)
    refine ⟨δ, hδ, fun s hs hνs ↦ ?_⟩
    rw [smul_apply, norm_smul]
    exact (mul_lt_mul_of_pos_left (hμ hs hνs) hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')

/-- Monotonicity of $\varepsilon$-$\delta$ continuity in the dominating measure. -/
lemma IsEpsDeltaContinuous.mono_measure (h : IsEpsDeltaContinuous μ ν₁) (hν : ν₁ ≤ ν₂) :
    IsEpsDeltaContinuous μ ν₂ :=
  fun ε hε ↦ let ⟨δ, hδ, hμ⟩ := h ε hε; ⟨δ, hδ, fun s hs hνs ↦ hμ hs ((hν s).trans_lt hνs)⟩

/-- Restriction of an $\varepsilon$-$\delta$ continuous vector measure remains
$\varepsilon$-$\delta$ continuous. -/
lemma IsEpsDeltaContinuous.restrict (h : IsEpsDeltaContinuous μ ν) (A : Set X) :
    IsEpsDeltaContinuous (μ.restrict A) ν := by
  by_cases hA : MeasurableSet A
  · intro ε hε
    obtain ⟨δ, hδ, hμ⟩ := h ε hε
    exact ⟨δ, hδ, fun s hs hνs ↦ restrict_apply μ hA hs ▸
      hμ (hs.inter hA) ((measure_mono inter_subset_left).trans_lt hνs)⟩
  · rw [restrict_not_measurable μ hA]; exact isEpsDeltaContinuous_zero ν

/-- Any Dirac vector measure at $x$ is $\varepsilon$-$\delta$ continuous with respect to
$\delta_x$. -/
@[simp]
lemma isEpsDeltaContinuous_dirac (x : X) (v : E) :
    IsEpsDeltaContinuous (VectorMeasure.dirac x v) (Measure.dirac x) := by
  intro ε hε
  refine ⟨1 / 2, by norm_num, fun s hs hνs ↦ ?_⟩
  by_cases hx : x ∈ s
  · rw [Measure.dirac_apply' x hs, indicator_of_mem hx, Pi.one_apply] at hνs
    have hlt : (ENNReal.ofReal (1 / 2) : ℝ≥0∞) < 1 :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact False.elim (lt_irrefl _ (hνs.trans hlt))
  · simpa [hx] using hε

end IsEpsDeltaContinuous

/-! ### Pettis Equivalence of Null-Set and $\varepsilon$-$\delta$ Absolute Continuity -/

section PettisNormedGroup

variable {X E : Type*} {mX : MeasurableSpace X} [NormedAddCommGroup E]
  {μ : VectorMeasure X E} {ν : Measure X}

/-- Quantitative $\varepsilon$-$\delta$ continuity with respect to $\nu$ implies $\mu \ll \nu$. -/
lemma IsEpsDeltaContinuous.absolutelyContinuous (h : IsEpsDeltaContinuous μ ν) :
    μ ≪ᵥ ν.toENNRealVectorMeasure := by
  refine AbsolutelyContinuous.mk fun s hs hνs ↦ norm_eq_zero.mp ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hνs
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  obtain ⟨δ, hδ, hμ⟩ := h ε hε
  simpa using (hμ hs (by simp [hνs, hδ])).le

/-- Pettis's theorem (forward direction): null-set absolute continuity $\mu \ll \nu$ with respect
to any nonnegative measure $\nu$ implies quantitative $\varepsilon$-$\delta$ continuity. -/
theorem AbsolutelyContinuous.isEpsDeltaContinuous (h : μ ≪ᵥ ν.toENNRealVectorMeasure) :
    IsEpsDeltaContinuous μ ν := by
  rw [isEpsDeltaContinuous_iff_ennreal]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hbad⟩
  choose S hS_meas hS_lt hS_norm using
    fun k : ℕ ↦ hbad ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) (two_inv_pow_pos (k + 1))
  let B : ℕ → Set X := fun n ↦ ⋃ k : ℕ, S (n + k)
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ .iUnion fun k ↦ hS_meas (n + k)
  let B_inf : Set X := ⋂ n : ℕ, B n
  have hB_inf_meas : MeasurableSet B_inf := .iInter hB_meas
  have hνB_inf : ν B_inf = 0 := eq_zero_of_forall_le_two_inv_pow fun n ↦
    (measure_mono (iInter_subset B n)).trans <| (measure_iUnion_le _).trans <|
      (tsum_le_tsum fun k ↦ (hS_lt (n + k)).le).trans_eq (tsum_two_inv_pow_add_succ n)
  let T : ℕ → Set X := fun k ↦ S k \ B_inf
  have hT_meas : ∀ k, MeasurableSet (T k) := fun k ↦ (hS_meas k).diff hB_inf_meas
  have hT_norm : ∀ k, ε ≤ ‖μ (T k)‖ := by
    intro k
    have h0 : μ (S k ∩ B_inf) = 0 := h <| by
      rw [Measure.toENNRealVectorMeasure_apply_measurable ((hS_meas k).inter hB_inf_meas)]
      exact measure_mono_null inter_subset_right hνB_inf
    have h_diff : S k \ (S k ∩ B_inf) = T k := by
      ext x; simp only [T, Set.mem_sdiff, mem_inter_iff]; tauto
    have h_eq : μ (T k) = μ (S k) := by
      have h_add := of_add_of_sdiff (v := μ) ((hS_meas k).inter hB_inf_meas) (hS_meas k)
        inter_subset_left
      rwa [h0, zero_add, h_diff] at h_add
    simpa [h_eq] using hS_norm k
  let C : ℕ → Set X := fun n ↦ B n \ B_inf
  have hC_meas : ∀ n, MeasurableSet (C n) := fun n ↦ (hB_meas n).diff hB_inf_meas
  have hB_anti : Antitone B := fun m n hmn _ hx ↦ by
    rcases mem_iUnion.mp hx with ⟨k, hxk⟩
    exact mem_iUnion.mpr ⟨(n - m) + k, by rwa [← add_assoc, Nat.add_sub_of_le hmn]⟩
  have hC_anti : Antitone C := fun _ _ hmn ↦ sdiff_le_sdiff_right (hB_anti hmn)
  have hC_iInter : (⋂ n : ℕ, C n) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
    (mem_iInter.mp hx 0).2 (mem_iInter.mpr fun n ↦ (mem_iInter.mp hx n).1)
  have hT_sub_C : ∀ n, T n ⊆ C n :=
    fun _ _ hx ↦ ⟨mem_iUnion.mpr ⟨0, by simpa using hx.1⟩, hx.2⟩
  have h_step : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ ‖μ (T n ∩ C m)‖ < ε / 2 := by
    intro n
    have h_anti_n : Antitone (fun m : ℕ ↦ T n ∩ C m) :=
      fun _ _ hij ↦ inter_subset_inter_right (T n) (hC_anti hij)
    have h_empty_n : (⋂ m : ℕ, T n ∩ C m) = ∅ := by rw [← inter_iInter, hC_iInter, inter_empty]
    have h_lim : Tendsto (fun m : ℕ ↦ μ (T n ∩ C m)) atTop (𝓝 0) := by
      simpa [h_empty_n] using tendsto_vectorMeasure_iInter_atTop_nat (v := μ) h_anti_n
        (fun m ↦ (hT_meas n).inter (hC_meas m))
    rcases Filter.eventually_atTop.mp
      ((tendsto_order.mp (tendsto_zero_iff_norm_tendsto_zero.mp h_lim)).2 (ε / 2) (half_pos hε))
      with ⟨N, hN⟩
    exact ⟨max N (n + 1), Nat.lt_of_succ_le (le_max_right N (n + 1)),
      hN _ (le_max_left N (n + 1))⟩
  choose nextIdx h_next_lt h_next_norm using h_step
  let idx : ℕ → ℕ := fun j ↦ nextIdx^[j] 0
  have h_idx_succ : ∀ j : ℕ, idx (j + 1) = nextIdx (idx j) :=
    fun j ↦ Function.iterate_succ_apply' nextIdx j 0
  have h_idx_mono : StrictMono idx :=
    strictMono_nat_of_lt_succ fun j ↦ h_idx_succ j ▸ h_next_lt (idx j)
  let U : ℕ → Set X := fun j ↦ T (idx j) \ C (idx (j + 1))
  have hU_meas : ∀ j : ℕ, MeasurableSet (U j) :=
    fun j ↦ (hT_meas (idx j)).diff (hC_meas (idx (j + 1)))
  have hU_disj : Pairwise (Disjoint on U) := (pairwise_disjoint_on U).mpr fun i j hij ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hx₁.2 (hC_anti (h_idx_mono.monotone (Nat.succ_le_of_lt hij)) (hT_sub_C (idx j) hx₂.1))
  have hU_norm : ∀ j : ℕ, ε / 2 < ‖μ (U j)‖ := by
    intro j
    have h_diff : T (idx j) \ (T (idx j) ∩ C (idx (j + 1))) = U j := by
      ext x; simp only [U, Set.mem_sdiff, mem_inter_iff]; tauto
    have h_eq : μ (U j) = μ (T (idx j)) - μ (T (idx j) ∩ C (idx (j + 1))) := by
      have hs := of_sdiff (v := μ) ((hT_meas (idx j)).inter (hC_meas (idx (j + 1))))
        (hT_meas (idx j)) inter_subset_left
      rwa [h_diff] at hs
    have h_tri : ‖μ (T (idx j))‖ - ‖μ (T (idx j) ∩ C (idx (j + 1)))‖ ≤ ‖μ (U j)‖ :=
      h_eq ▸ norm_sub_norm_le _ _
    linarith [hT_norm (idx j), h_idx_succ j ▸ h_next_norm (idx j)]
  have h_zero : Tendsto (fun j : ℕ ↦ ‖μ (U j)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (hasSum_of_disjoint_iUnion hU_meas hU_disj).summable.tendsto_atTop_zero
  rcases ((tendsto_order.mp h_zero).2 (ε / 2) (half_pos hε)).exists with ⟨j, hj⟩
  exact lt_irrefl _ (hj.trans (hU_norm j))

/-- **Pettis equivalence** in normed additive commutative groups: $\mu \ll \nu$ holds if and only
if $\mu$ is quantitatively $\varepsilon$-$\delta$ continuous with respect to $\nu$. -/
theorem absolutelyContinuous_iff_isEpsDeltaContinuous :
    μ ≪ᵥ ν.toENNRealVectorMeasure ↔ IsEpsDeltaContinuous μ ν :=
  ⟨AbsolutelyContinuous.isEpsDeltaContinuous, IsEpsDeltaContinuous.absolutelyContinuous⟩

end PettisNormedGroup

/-- Non-vacuity witness: on any nonempty measurable space and nontrivial target normed group, there
exist non-zero $\mu$ and non-zero finite $\nu$ such that $\mu$ is $\varepsilon$-$\delta$
continuous with respect to $\nu$. -/
theorem exists_isEpsDeltaContinuous_and_ne_zero (X E : Type*) [MeasurableSpace X] [Nonempty X]
    [NormedAddCommGroup E] [Nontrivial E] :
    ∃ (μ : VectorMeasure X E) (ν : Measure X),
      μ ≠ 0 ∧ ν ≠ 0 ∧ IsFiniteMeasure ν ∧ IsEpsDeltaContinuous μ ν := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨VectorMeasure.dirac x v, Measure.dirac x, ?_, ?_, inferInstance,
    isEpsDeltaContinuous_dirac x v⟩
  · exact fun h0 ↦ hv (by simpa using congrArg (fun m : VectorMeasure X E ↦ m univ) h0)
  · intro h0
    have huniv : (Measure.dirac x : Measure X) univ = 0 := by simp [h0]
    simp at huniv

/-- Non-tautology witness for `IsEpsDeltaContinuous` with non-zero measures on nontrivial spaces. -/
theorem exists_not_isEpsDeltaContinuous (X E : Type*) [MeasurableSpace X] [Nontrivial X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] [Nontrivial E] :
    ∃ (μ : VectorMeasure X E) (ν : Measure X),
      μ ≠ 0 ∧ ν ≠ 0 ∧ IsFiniteMeasure ν ∧ ¬ IsEpsDeltaContinuous μ ν := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨VectorMeasure.dirac x v, Measure.dirac y, ?_, ?_, inferInstance, ?_⟩
  · exact fun h0 ↦ hv (by simpa using congrArg (fun m : VectorMeasure X E ↦ m {x}) h0)
  · intro h0
    have hy : (Measure.dirac y : Measure X) {y} = 0 := by simp [h0]
    simp at hy
  · rw [← absolutelyContinuous_iff_isEpsDeltaContinuous]
    intro hac
    have hν0 : (Measure.dirac y).toENNRealVectorMeasure {x} = 0 := by
      rw [Measure.toENNRealVectorMeasure_apply_measurable (measurableSet_singleton x),
        Measure.dirac_apply' y (measurableSet_singleton x)]
      simp [hxy.symm]
    exact hv (by simpa using hac hν0)

section PettisNormedSpace

variable {X E : Type*} {mX : MeasurableSpace X} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : VectorMeasure X E} {ν : Measure X}

/-- Quantitative $\varepsilon$-$\delta$ continuity in norm implies quantitative
$\varepsilon$-$\delta$ continuity in semivariation. -/
lemma IsEpsDeltaContinuous.forall_eps_exists_delta_semivariation
    (h : IsEpsDeltaContinuous μ ν) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ ⦃s : Set X⦄, MeasurableSet s → ν s < δ → μ.semivariation s < ε := by
  have h3_top : (3 : ℝ≥0∞) ≠ ∞ := by simp
  obtain ⟨ε', hε'_pos, hε'_le⟩ := exists_pos_real_ofReal_le (ENNReal.div_pos hε.ne' h3_top)
  obtain ⟨δ, hδ_pos, hμ⟩ := h ε' hε'_pos
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ_pos, fun s hs hνs ↦ ?_⟩
  by_contra hge
  rw [not_lt] at hge
  have hlt_sv : 2 * ENNReal.ofReal ε' < μ.semivariation s := by
    have h23 : 2 * ENNReal.ofReal ε' < 3 * ENNReal.ofReal ε' :=
      (ENNReal.mul_lt_mul_iff_left (ENNReal.ofReal_pos.mpr hε'_pos).ne'
        ENNReal.ofReal_ne_top).mpr (by norm_num)
    have h3ε : 3 * ENNReal.ofReal ε' ≤ ε :=
      (mul_le_mul_right hε'_le 3).trans_eq (ENNReal.mul_div_cancel (by norm_num) h3_top)
    exact (h23.trans_le h3ε).trans_le hge
  obtain ⟨t, hts, ht_meas, ht_gt⟩ := exists_subset_lt_eNorm_apply_of_lt_semivariation hs hlt_sv
  have ht_enorm : ENNReal.ofReal ε' < ENNReal.ofReal ‖μ t‖ :=
    ofReal_norm (μ t) ▸ (ENNReal.mul_lt_mul_iff_right (by norm_num) (by simp)).mp ht_gt
  have ht_norm : ε' < ‖μ t‖ := by
    by_contra! hle; exact not_le_of_gt ht_enorm (ENNReal.ofReal_le_ofReal hle)
  exact lt_irrefl _ (ht_norm.trans (hμ ht_meas ((measure_mono hts).trans_lt hνs)))

/-- **Pettis five-way equivalence** over $\mathbb{R}$: strong null-set absolute continuity,
semivariation nullity, scalar absolute continuity across all $\ell \in E^*$, norm
$\varepsilon$-$\delta$ continuity, and semivariation $\varepsilon$-$\delta$ continuity are all
equivalent for any nonnegative measure $\nu$. -/
theorem absolutelyContinuous_tfae (μ : VectorMeasure X E) (ν : Measure X) :
    List.TFAE [
      μ ≪ᵥ ν.toENNRealVectorMeasure,
      ∀ ⦃s : Set X⦄, MeasurableSet s → ν s = 0 → μ.semivariation s = 0,
      ∀ ℓ : StrongDual ℝ E,
        μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous ≪ᵥ ν.toENNRealVectorMeasure,
      IsEpsDeltaContinuous μ ν,
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ ⦃s : Set X⦄, MeasurableSet s →
          ν s < ENNReal.ofReal δ → μ.semivariation s < ENNReal.ofReal ε] := by
  tfae_have 1 → 2 := fun h s hs hνs ↦ (semivariation_eq_zero_iff hs).mpr fun t hts ht ↦
    h (Measure.toENNRealVectorMeasure_apply_measurable ht ▸ measure_mono_null hts hνs)
  tfae_have 2 → 3 := by
    intro h ℓ
    refine AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hνs
    have hμ0 : μ s = 0 := eNorm_eq_zero.mp <| nonpos_iff_eq_zero.mp <|
      h hs hνs ▸ eNorm_apply_le_semivariation
    simp [hμ0]
  tfae_have 3 → 1 := fun h ↦ AbsolutelyContinuous.mk fun s _ hνs ↦ by
    obtain ⟨ℓ, _, hℓ_eq⟩ := exists_dual_vector'' ℝ (μ s)
    have h0 : ℓ (μ s) = 0 := h ℓ hνs
    simpa [hℓ_eq] using h0
  tfae_have 1 → 4 := fun h ↦ h.isEpsDeltaContinuous
  tfae_have 4 → 5 := fun h ε hε ↦ by
    obtain ⟨δ₀, hδ₀, hsv⟩ := h.forall_eps_exists_delta_semivariation (ENNReal.ofReal_pos.mpr hε)
    obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_real_ofReal_le hδ₀
    exact ⟨δ, hδ_pos, fun s hs hνs ↦ hsv hs (hνs.trans_le hδ_le)⟩
  tfae_have 5 → 4 := fun h ε hε ↦ by
    obtain ⟨δ, hδ_pos, hsv⟩ := h ε hε
    refine ⟨δ, hδ_pos, fun s hs hνs ↦ (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_⟩
    exact (ofReal_norm (μ s)).trans_lt (eNorm_apply_le_semivariation.trans_lt (hsv hs hνs))
  tfae_have 4 → 1 := fun h ↦ h.absolutelyContinuous
  tfae_finish

/-- Null-set absolute continuity $\mu \ll \nu$ is equivalent to semivariation nullity on $\nu$-null
measurable sets. -/
theorem absolutelyContinuous_iff_semivariation_eq_zero :
    μ ≪ᵥ ν.toENNRealVectorMeasure ↔
      ∀ ⦃s : Set X⦄, MeasurableSet s → ν s = 0 → μ.semivariation s = 0 :=
  (absolutelyContinuous_tfae μ ν).out 1 2

/-- Null-set absolute continuity $\mu \ll \nu$ is equivalent to scalar absolute continuity
$\ell \circ \mu \ll \nu$ for all $\ell \in E^*$. -/
theorem absolutelyContinuous_iff_forall_strongDual :
    μ ≪ᵥ ν.toENNRealVectorMeasure ↔ ∀ ℓ : StrongDual ℝ E,
      μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous ≪ᵥ ν.toENNRealVectorMeasure :=
  (absolutelyContinuous_tfae μ ν).out 1 3

/-- Null-set absolute continuity $\mu \ll \nu$ is equivalent to real-threshold semivariation
$\varepsilon$-$\delta$ continuity. -/
theorem absolutelyContinuous_iff_forall_pos_semivariation_lt :
    μ ≪ᵥ ν.toENNRealVectorMeasure ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃s : Set X⦄, MeasurableSet s →
        ν s < ENNReal.ofReal δ → μ.semivariation s < ENNReal.ofReal ε :=
  (absolutelyContinuous_tfae μ ν).out 1 5

/-- Norm $\varepsilon$-$\delta$ continuity is equivalent to real-threshold semivariation
$\varepsilon$-$\delta$ continuity. -/
theorem isEpsDeltaContinuous_iff_forall_pos_semivariation_lt :
    IsEpsDeltaContinuous μ ν ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ ⦃s : Set X⦄, MeasurableSet s →
        ν s < ENNReal.ofReal δ → μ.semivariation s < ENNReal.ofReal ε :=
  (absolutelyContinuous_tfae μ ν).out 4 5

/-- Extended-real threshold formulation of semivariation $\varepsilon$-$\delta$ continuity. -/
theorem isEpsDeltaContinuous_iff_forall_eps_semivariation_lt :
    IsEpsDeltaContinuous μ ν ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ ⦃s : Set X⦄, MeasurableSet s → ν s < δ → μ.semivariation s < ε :=
  ⟨fun h _ hε ↦ h.forall_eps_exists_delta_semivariation hε,
   fun h ↦ isEpsDeltaContinuous_iff_enorm.mpr fun ε hε ↦
     let ⟨δ, hδ, hsv⟩ := h ε hε
     ⟨δ, hδ, fun _ hs hνs ↦ eNorm_apply_le_semivariation.trans_lt (hsv hs hνs)⟩⟩

/-- Null-set absolute continuity $\mu \ll \nu$ is equivalent to extended-real semivariation
$\varepsilon$-$\delta$ continuity. -/
theorem absolutelyContinuous_iff_forall_eps_semivariation_lt :
    μ ≪ᵥ ν.toENNRealVectorMeasure ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ ⦃s : Set X⦄, MeasurableSet s → ν s < δ → μ.semivariation s < ε :=
  absolutelyContinuous_iff_isEpsDeltaContinuous.trans
    isEpsDeltaContinuous_iff_forall_eps_semivariation_lt

end PettisNormedSpace

/-! ### Control Measures and Mutual Continuity -/

section ControlMeasureBasic

variable {X E : Type*} {mX : MeasurableSpace X} [AddCommMonoid E] [TopologicalSpace E]
  {μ : VectorMeasure X E} {ν ν₁ ν₂ : Measure X}

/-- A nonnegative measure $\nu$ on $(X, \Sigma)$ is a *control measure* for a vector measure
$\mu : \Sigma \to E$ if $\nu$ is finite and has the exact same $\mu$-null sets: for every
$S \in \Sigma$, $\nu(S) = 0$ holds iff $\mu(T) = 0$ for all measurable $T \subseteq S$. -/
def IsControlMeasure (μ : VectorMeasure X E) (ν : Measure X) : Prop :=
  IsFiniteMeasure ν ∧ ∀ ⦃s : Set X⦄, MeasurableSet s →
    (ν s = 0 ↔ ∀ ⦃t : Set X⦄, t ⊆ s → MeasurableSet t → μ t = 0)

/-- Definitional unfolding of `IsControlMeasure`. -/
lemma isControlMeasure_def (μ : VectorMeasure X E) (ν : Measure X) :
    IsControlMeasure μ ν = (IsFiniteMeasure ν ∧ ∀ ⦃s : Set X⦄, MeasurableSet s →
      (ν s = 0 ↔ ∀ ⦃t : Set X⦄, t ⊆ s → MeasurableSet t → μ t = 0)) := by rfl

/-- `IsControlMeasure μ ν` holds iff $\nu$ is finite and shares the exact same null sets as
$\mu$ on $\Sigma$. -/
@[grind =]
lemma isControlMeasure_iff :
    IsControlMeasure μ ν ↔ IsFiniteMeasure ν ∧ ∀ ⦃s : Set X⦄, MeasurableSet s →
      (ν s = 0 ↔ ∀ ⦃t : Set X⦄, t ⊆ s → MeasurableSet t → μ t = 0) := by rfl

/-- Every control measure is a finite measure. -/
lemma IsControlMeasure.isFiniteMeasure (h : IsControlMeasure μ ν) : IsFiniteMeasure ν := h.1

/-- A measurable set is $\nu$-null for a control measure $\nu$ iff $\mu$ vanishes on all of its
measurable subsets. -/
lemma IsControlMeasure.measure_eq_zero_iff (h : IsControlMeasure μ ν) {s : Set X}
    (hs : MeasurableSet s) : ν s = 0 ↔ ∀ ⦃t : Set X⦄, t ⊆ s → MeasurableSet t → μ t = 0 := h.2 hs

/-- Every vector measure is absolutely continuous with respect to any of its control measures. -/
lemma IsControlMeasure.absolutelyContinuous (h : IsControlMeasure μ ν) :
    μ ≪ᵥ ν.toENNRealVectorMeasure :=
  AbsolutelyContinuous.mk fun _ hs hνs ↦ (h.measure_eq_zero_iff hs).mp
    (Measure.toENNRealVectorMeasure_apply_measurable hs ▸ hνs) Subset.rfl hs

/-- Any two control measures for the same vector measure are mutually absolutely continuous. -/
theorem IsControlMeasure.absolutelyContinuous_measure
    (h₁ : IsControlMeasure μ ν₁) (h₂ : IsControlMeasure μ ν₂) : ν₁ ≪ ν₂ :=
  Measure.AbsolutelyContinuous.mk fun _ hs hν₂ ↦
    (h₁.measure_eq_zero_iff hs).mpr ((h₂.measure_eq_zero_iff hs).mp hν₂)

/-- A finite measure mutually absolutely continuous with a control measure is a control measure. -/
lemma IsControlMeasure.of_mutuallyAbsolutelyContinuous [IsFiniteMeasure ν₂]
    (h₁ : IsControlMeasure μ ν₁) (h₁₂ : ν₁ ≪ ν₂) (h₂₁ : ν₂ ≪ ν₁) : IsControlMeasure μ ν₂ :=
  ⟨inferInstance, fun _ hs ↦ ⟨fun h0 ↦ (h₁.measure_eq_zero_iff hs).mp (h₁₂ h0),
    fun hsub ↦ h₂₁ ((h₁.measure_eq_zero_iff hs).mpr hsub)⟩⟩

/-- A measure $\nu$ is a control measure for $0$ if and only if $\nu = 0$. -/
@[simp]
lemma isControlMeasure_zero_iff : IsControlMeasure (0 : VectorMeasure X E) ν ↔ ν = 0 := by
  refine ⟨fun h ↦ Measure.measure_univ_eq_zero.mp
    ((h.measure_eq_zero_iff .univ).mpr fun _ _ _ ↦ rfl), ?_⟩
  rintro rfl
  exact ⟨inferInstance, fun _ _ ↦ by simp⟩

/-- The zero measure is a control measure for the zero vector measure. -/
lemma isControlMeasure_zero : IsControlMeasure (0 : VectorMeasure X E) (0 : Measure X) :=
  isControlMeasure_zero_iff.mpr rfl

/-- For any $x \in X$ and $v \ne 0$, $\delta_x$ is a control measure for $\delta_{x, v}$. -/
theorem isControlMeasure_dirac {x : X} {v : E} (hv : v ≠ 0) :
    IsControlMeasure (VectorMeasure.dirac x v) (Measure.dirac x) := by
  refine ⟨inferInstance, fun s hs ↦ ?_⟩
  by_cases hx : x ∈ s
  · rw [Measure.dirac_apply' x hs, indicator_of_mem hx, Pi.one_apply]
    exact ⟨fun h10 ↦ absurd h10 one_ne_zero, fun hsub ↦
      absurd (by simpa [dirac_apply_of_mem hs hx] using hsub Subset.rfl hs) hv⟩
  · rw [Measure.dirac_apply' x hs, indicator_of_notMem hx]
    exact ⟨fun _ _ hts _ ↦ dirac_apply_of_notMem fun hxt ↦ hx (hts hxt), fun _ ↦ rfl⟩

end ControlMeasureBasic

/-- Non-vacuity witness: on any nonempty measurable space and nontrivial additive topological
monoid, there exist non-zero $\mu$ and non-zero $\nu$ such that $\nu$ controls $\mu$. -/
theorem exists_isControlMeasure_and_ne_zero (X E : Type*) [MeasurableSpace X] [Nonempty X]
    [AddCommMonoid E] [TopologicalSpace E] [Nontrivial E] :
    ∃ (μ : VectorMeasure X E) (ν : Measure X), μ ≠ 0 ∧ ν ≠ 0 ∧ IsControlMeasure μ ν := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨VectorMeasure.dirac x v, Measure.dirac x, ?_, ?_, isControlMeasure_dirac hv⟩
  · exact fun h0 ↦ hv (by simpa using congrArg (fun m : VectorMeasure X E ↦ m univ) h0)
  · intro h0; have huniv : (Measure.dirac x : Measure X) univ = 0 := by simp [h0]
    simp at huniv

/-- Non-tautology witness: on any nontrivial measurable space with measurable singletons and
nontrivial target, there exist non-zero $\mu$ and non-zero finite $\nu$ not controlling $\mu$. -/
theorem exists_not_isControlMeasure (X E : Type*) [MeasurableSpace X] [Nontrivial X]
    [MeasurableSingletonClass X] [AddCommMonoid E] [TopologicalSpace E] [Nontrivial E] :
    ∃ (μ : VectorMeasure X E) (ν : Measure X),
      μ ≠ 0 ∧ ν ≠ 0 ∧ IsFiniteMeasure ν ∧ ¬ IsControlMeasure μ ν := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨VectorMeasure.dirac x v, Measure.dirac y, ?_, ?_, inferInstance, ?_⟩
  · exact fun h0 ↦ hv (by simpa using congrArg (fun m : VectorMeasure X E ↦ m {x}) h0)
  · intro h0; have hy : (Measure.dirac y : Measure X) {y} = 0 := by simp [h0]
    simp at hy
  · intro hctrl
    have hν0 : (Measure.dirac y : Measure X) {x} = 0 := by
      rw [Measure.dirac_apply' y (measurableSet_singleton x)]; simp [hxy.symm]
    have hμ0 := (hctrl.measure_eq_zero_iff (measurableSet_singleton x)).mp hν0
      Subset.rfl (measurableSet_singleton x)
    exact hv (by simpa using hμ0)

section ControlMeasureGroup

variable {X E : Type*} {mX : MeasurableSpace X}
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {μ : VectorMeasure X E} {ν : Measure X}

/-- Negating a vector measure preserves its control measures. -/
lemma IsControlMeasure.neg (h : IsControlMeasure μ ν) : IsControlMeasure (-μ) ν :=
  ⟨h.1, fun _ hs ↦ (h.2 hs).trans ⟨fun hsub _ hts ht ↦ by simp [hsub hts ht],
    fun hsub _ hts ht ↦ neg_eq_zero.mp (hsub hts ht)⟩⟩

/-- A measure $\nu$ is a control measure for $-\mu$ if and only if it is a control measure for
$\mu$. -/
@[simp]
lemma isControlMeasure_neg_iff : IsControlMeasure (-μ) ν ↔ IsControlMeasure μ ν :=
  ⟨fun h ↦ neg_neg μ ▸ h.neg, IsControlMeasure.neg⟩

end ControlMeasureGroup

section ControlMeasureNormedGroup

variable {X E : Type*} {mX : MeasurableSpace X} [NormedAddCommGroup E]
  {μ : VectorMeasure X E} {ν : Measure X}

/-- Every vector measure is quantitatively $\varepsilon$-$\delta$ continuous with respect to any of
its control measures. -/
lemma IsControlMeasure.isEpsDeltaContinuous (h : IsControlMeasure μ ν) :
    IsEpsDeltaContinuous μ ν := h.absolutelyContinuous.isEpsDeltaContinuous

/-- When $\mu$ has finite total variation, $|\mu|$ is a control measure for $\mu$. -/
lemma isControlMeasure_variation_of_isFiniteMeasure [IsFiniteMeasure μ.variation] :
    IsControlMeasure μ μ.variation :=
  ⟨inferInstance, fun _ hs ↦ variation_apply_eq_zero hs⟩

end ControlMeasureNormedGroup

section ControlMeasureNormedSpace

variable {X E : Type*} {mX : MeasurableSpace X} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : VectorMeasure X E} {ν : Measure X}

/-- Over $\mathbb{R}$, a finite measure $\nu$ controls $\mu$ iff $\nu$ and
$\lVert \mu \rVert_{\mathrm{sv}}$ share the exact same null measurable sets. -/
theorem isControlMeasure_iff_semivariation :
    IsControlMeasure μ ν ↔
      IsFiniteMeasure ν ∧ ∀ ⦃s : Set X⦄, MeasurableSet s → (ν s = 0 ↔ μ.semivariation s = 0) :=
  ⟨fun h ↦ ⟨h.1, fun _ hs ↦ (h.2 hs).trans (semivariation_eq_zero_iff hs).symm⟩,
    fun h ↦ ⟨h.1, fun _ hs ↦ (h.2 hs).trans (semivariation_eq_zero_iff hs)⟩⟩

/-- Over $\mathbb{R}$, a measurable set is $\nu$-null for a control measure $\nu$ iff its
semivariation vanishes. -/
lemma IsControlMeasure.measure_eq_zero_iff_semivariation_eq_zero
    (h : IsControlMeasure μ ν) {s : Set X} (hs : MeasurableSet s) :
    ν s = 0 ↔ μ.semivariation s = 0 :=
  (isControlMeasure_iff_semivariation.mp h).2 hs

/-- Reverse quantitative $\varepsilon$-$\delta$ control of a control measure $\nu$ by
$\lVert \mu \rVert_{\mathrm{sv}}$. -/
theorem IsControlMeasure.forall_eps_exists_delta_semivariation (h : IsControlMeasure μ ν) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ ⦃s : Set X⦄, MeasurableSet s → μ.semivariation s < δ → ν s < ε := by
  have := h.isFiniteMeasure
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hbad⟩
  choose S hS_meas hS_sv hS_ge using
    fun k : ℕ ↦ hbad ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) (two_inv_pow_pos (k + 1))
  let B : ℕ → Set X := fun n ↦ ⋃ k : ℕ, S (n + k)
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ .iUnion fun k ↦ hS_meas (n + k)
  have hB_anti : Antitone B := fun m n hmn _ hx ↦ by
    rcases mem_iUnion.mp hx with ⟨k, hxk⟩
    exact mem_iUnion.mpr ⟨(n - m) + k, by rwa [← add_assoc, Nat.add_sub_of_le hmn]⟩
  let B_inf : Set X := ⋂ n : ℕ, B n
  have h_sv_zero : μ.semivariation B_inf = 0 := eq_zero_of_forall_le_two_inv_pow fun n ↦
    (semivariation_mono (iInter_subset B n)).trans <| (semivariation_iUnion_le μ _).trans <|
      (tsum_le_tsum fun k ↦ (hS_sv (n + k)).le).trans_eq (tsum_two_inv_pow_add_succ n)
  have hνB_zero : ν B_inf = 0 :=
    (h.measure_eq_zero_iff_semivariation_eq_zero (.iInter hB_meas)).mpr h_sv_zero
  have h_tendsto : Tendsto (fun n : ℕ ↦ ν (B n)) atTop (𝓝 (ν B_inf)) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti
      ⟨0, measure_ne_top ν (B 0)⟩
  have hε_le : ε ≤ ν B_inf := ge_of_tendsto' h_tendsto fun n ↦
    (hS_ge n).trans (measure_mono fun _ hx ↦ mem_iUnion.mpr ⟨0, by simpa using hx⟩)
  exact lt_irrefl _ (hε.trans_le (hε_le.trans_eq hνB_zero))

/-- Real-valued threshold formulation of reverse $\varepsilon$-$\delta$ control by semivariation. -/
lemma IsControlMeasure.forall_pos_exists_semivariation_lt_imp_measure_lt
    (h : IsControlMeasure μ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃s : Set X⦄, MeasurableSet s →
      μ.semivariation s < ENNReal.ofReal δ → ν s < ENNReal.ofReal ε := by
  obtain ⟨δ₀, hδ₀, hμ⟩ := h.forall_eps_exists_delta_semivariation
    (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_real_ofReal_le hδ₀
  exact ⟨δ, hδ_pos, fun s hs hsv ↦ hμ hs (hsv.trans_le hδ_le)⟩

end ControlMeasureNormedSpace

/-! ### Bartle–Dunford–Schwartz Control Measure Theorem -/

section BartleDunfordSchwartz

variable {X E : Type*} {mX : MeasurableSpace X} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_finset_strongDual_semivariation_le (μ : VectorMeasure X E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : Finset (StrongDual ℝ E)) (δ : ℝ≥0∞), (∀ ℓ ∈ L, ‖ℓ‖ ≤ 1) ∧ 0 < δ ∧
      ∀ ⦃s : Set X⦄, MeasurableSet s →
        (∑ ℓ ∈ L, (μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation s) < δ →
        μ.semivariation s ≤ ENNReal.ofReal ε := by
  classical
  by_contra hnot
  let ε₀ : ℝ≥0∞ := ENNReal.ofReal ε
  have hε₀_pos : 0 < ε₀ := ENNReal.ofReal_pos.mpr hε
  have hbad : ∀ (L : Finset (StrongDual ℝ E)) (δ : ℝ≥0∞), (∀ ℓ ∈ L, ‖ℓ‖ ≤ 1) → 0 < δ →
      ∃ s : Set X, MeasurableSet s ∧
        (∑ ℓ ∈ L, (μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation s) < δ ∧
        ε₀ < μ.semivariation s := by
    intro L δ hL hδ
    by_contra! hall
    exact hnot ⟨L, δ, hL, hδ, fun s hs hsum ↦ hall s hs hsum⟩
  have hdual : ∀ s : Set X, ε₀ < μ.semivariation s →
      ∃ ℓ : StrongDual ℝ E, ‖ℓ‖ ≤ 1 ∧
        ε₀ < (μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation s := fun s hsv ↦ by
    obtain ⟨ℓ, hℓ_mem, hℓ_var⟩ := lt_biSup_iff.mp (semivariation_def μ s ▸ hsv)
    exact ⟨ℓ, by simpa [eNorm_eq_nnNorm, ← NNReal.coe_le_one] using hℓ_mem, hℓ_var⟩
  choose! badSet hE_meas hE_sum hE_sv using hbad
  choose! badDual hℓ_norm hℓ_var using hdual
  let L_seq : ℕ → Finset (StrongDual ℝ E) :=
    Nat.rec ∅ fun k Lk ↦ insert (badDual (badSet Lk (ε₀ * (2⁻¹ : ℝ≥0∞) ^ (k + 3)))) Lk
  let E_set : ℕ → Set X := fun n ↦ badSet (L_seq n) (ε₀ * (2⁻¹ : ℝ≥0∞) ^ (n + 3))
  let ℓ_seq : ℕ → StrongDual ℝ E := fun n ↦ badDual (E_set n)
  have hL_succ : ∀ n, L_seq (n + 1) = insert (ℓ_seq n) (L_seq n) := fun _ ↦ rfl
  have hδ_pos : ∀ n, 0 < ε₀ * (2⁻¹ : ℝ≥0∞) ^ (n + 3) :=
    fun n ↦ ENNReal.mul_pos hε₀_pos.ne' (two_inv_pow_pos (n + 3)).ne'
  have hL_norm : ∀ n, ∀ ℓ ∈ L_seq n, ‖ℓ‖ ≤ 1 := by
    intro n; induction n with
    | zero => simp [L_seq]
    | succ n ih =>
      rw [hL_succ]
      simp only [Finset.mem_insert, forall_eq_or_imp]
      exact ⟨hℓ_norm (E_set n) (hE_sv (L_seq n) _ ih (hδ_pos n)), ih⟩
  have hE_meas' : ∀ n, MeasurableSet (E_set n) :=
    fun n ↦ hE_meas (L_seq n) _ (hL_norm n) (hδ_pos n)
  have hE_sum' : ∀ n, (∑ ℓ ∈ L_seq n,
      (μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation (E_set n)) < ε₀ * (2⁻¹ : ℝ≥0∞) ^ (n + 3) :=
    fun n ↦ hE_sum (L_seq n) _ (hL_norm n) (hδ_pos n)
  have hE_sv' : ∀ n, ε₀ < μ.semivariation (E_set n) :=
    fun n ↦ hE_sv (L_seq n) _ (hL_norm n) (hδ_pos n)
  have hL_mono : Monotone L_seq :=
    monotone_nat_of_le_succ fun n ↦ hL_succ n ▸ Finset.subset_insert _ _
  have h_mem_L : ∀ {n m : ℕ}, n < m → ℓ_seq n ∈ L_seq m := fun {n m} hnm ↦
    hL_mono (Nat.succ_le_of_lt hnm) (hL_succ n ▸ Finset.mem_insert_self _ _)
  let C_set : ℕ → Set X := fun n ↦ E_set n \ ⋃ k : ℕ, E_set (n + 1 + k)
  have hC_meas : ∀ n, MeasurableSet (C_set n) :=
    fun n ↦ (hE_meas' n).diff (.iUnion fun k ↦ hE_meas' (n + 1 + k))
  have hC_disj : Pairwise (Disjoint on C_set) := (pairwise_disjoint_on C_set).mpr fun n m hnm ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 <| mem_iUnion.mpr
      ⟨m - (n + 1), by simpa [Nat.add_sub_of_le (Nat.succ_le_of_lt hnm)] using hx₂.1⟩
  have hC_var : ∀ n,
      ε₀ * 2⁻¹ < (μ.mapRange (ℓ_seq n : E →+ ℝ) (ℓ_seq n).continuous).variation (C_set n) := by
    intro n
    let νn := (μ.mapRange (ℓ_seq n : E →+ ℝ) (ℓ_seq n).continuous).variation
    have h_cov : E_set n ⊆ C_set n ∪ ⋃ k : ℕ, E_set (n + 1 + k) := fun x hx ↦
      if hxu : x ∈ ⋃ k : ℕ, E_set (n + 1 + k) then Or.inr hxu else Or.inl ⟨hx, hxu⟩
    have h_tail : ∑' k : ℕ, νn (E_set (n + 1 + k)) ≤ ε₀ * 2⁻¹ := by
      calc ∑' k : ℕ, νn (E_set (n + 1 + k))
        _ ≤ ∑' k : ℕ, ε₀ * (2⁻¹ : ℝ≥0∞) ^ (n + 1 + k + 3) := tsum_le_tsum fun k ↦
          (Finset.single_le_sum (fun _ _ ↦ zero_le)
            (h_mem_L (n := n) (m := n + 1 + k) (by omega))).trans (hE_sum' (n + 1 + k)).le
        _ = ε₀ * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ ((n + 3) + k + 1) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1 with k
          have hk : n + 1 + k + 3 = (n + 3) + k + 1 := by omega
          rw [hk]
        _ = ε₀ * (2⁻¹ : ℝ≥0∞) ^ (n + 3) := by rw [tsum_two_inv_pow_add_succ (n + 3)]
        _ ≤ ε₀ * 2⁻¹ := by
          gcongr
          simpa using pow_le_pow_of_le_one (a := (2⁻¹ : ℝ≥0∞)) zero_le (by norm_num)
            (show 1 ≤ n + 3 by omega)
    have h_sum_lt : ε₀ * 2⁻¹ + ε₀ * 2⁻¹ < νn (C_set n) + ε₀ * 2⁻¹ := by
      calc ε₀ * 2⁻¹ + ε₀ * 2⁻¹
        _ = ε₀ := by rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
        _ < νn (E_set n) := hℓ_var (E_set n) (hE_sv' n)
        _ ≤ νn (C_set n) + ∑' k : ℕ, νn (E_set (n + 1 + k)) :=
          (measure_mono h_cov).trans ((measure_union_le _ _).trans
            (add_le_add_right (measure_iUnion_le _) _))
        _ ≤ νn (C_set n) + ε₀ * 2⁻¹ := add_le_add_right h_tail _
    exact (ENNReal.add_lt_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))).mp h_sum_lt
  have hD_ex : ∀ n, ∃ D ⊆ C_set n, MeasurableSet D ∧ ε₀ * (2⁻¹ ^ 2) < ‖μ D‖ₑ := by
    intro n
    obtain ⟨D, hDC, hD_meas, hD_gt⟩ := SignedMeasure.exists_subset_lt_eNorm_apply_of_lt_variation
      (μ.mapRange (ℓ_seq n : E →+ ℝ) (ℓ_seq n).continuous) (hC_meas n) (hC_var n)
    have hn_le : ‖ℓ_seq n‖ ≤ 1 := hℓ_norm (E_set n) (hE_sv' n)
    have hℓ1 : ‖ℓ_seq n‖ₑ ≤ 1 := by simp [eNorm_eq_nnNorm, ← NNReal.coe_le_one, hn_le]
    have h_op : ‖(μ.mapRange (ℓ_seq n : E →+ ℝ) (ℓ_seq n).continuous) D‖ₑ ≤ ‖μ D‖ₑ :=
      (ContinuousLinearMap.le_opENorm (ℓ_seq n) (μ D)).trans (mul_le_of_le_one_left zero_le hℓ1)
    have h2 : 2 * (ε₀ * (2⁻¹ ^ 2)) < 2 * ‖μ D‖ₑ := by
      calc 2 * (ε₀ * (2⁻¹ ^ 2))
        _ = ε₀ * ((2 * 2⁻¹) * 2⁻¹) := by ring
        _ = ε₀ * 2⁻¹ := by rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
        _ < 2 * ‖μ D‖ₑ := hD_gt.trans_le (mul_le_mul_right h_op 2)
    exact ⟨D, hDC, hD_meas, (ENNReal.mul_lt_mul_iff_right (by norm_num) (by simp)).mp h2⟩
  choose D_set hD_sub hD_meas hD_enorm using hD_ex
  have h_zero : Tendsto (fun n : ℕ ↦ ‖μ (D_set n)‖ₑ) atTop (𝓝 0) :=
    tendsto_zero_iff_eNorm_tendsto_zero.mp
      (hasSum_of_disjoint_iUnion hD_meas fun _ _ hij ↦
        (hC_disj hij).mono (hD_sub _) (hD_sub _)).summable.tendsto_atTop_zero
  rcases ((tendsto_order.mp h_zero).2 _
    (ENNReal.mul_pos hε₀_pos.ne' (two_inv_pow_pos 2).ne')).exists with ⟨n, hn⟩
  exact lt_irrefl _ (hn.trans (hD_enorm n))

/-- **Bartle–Dunford–Schwartz control measure theorem**: every vector measure $\mu : \Sigma \to E$
into a real normed space admits unit-ball functionals $(\psi_m)_{m \in \mathbb{N}}$ in $E^*$ such
that $\nu = \sum_{m=0}^\infty 2^{-(m+1)} \lvert \psi_m \circ \mu \rvert$ satisfies
$\nu(S) \le \lVert \mu \rVert_{\mathrm{sv}}(S)$ for all $S \subseteq X$ and controls $\mu$. -/
theorem exists_bartleDunfordSchwartz_controlMeasure (μ : VectorMeasure X E) :
    ∃ ψ : ℕ → StrongDual ℝ E, (∀ m : ℕ, ‖ψ m‖ ≤ 1) ∧
      (∀ s : Set X, Measure.sum (fun m : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (m + 1)) •
        (μ.mapRange (ψ m : E →+ ℝ) (ψ m).continuous).variation) s ≤ μ.semivariation s) ∧
      IsControlMeasure μ (Measure.sum (fun m : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (m + 1)) •
        (μ.mapRange (ψ m : E →+ ℝ) (ψ m).continuous).variation)) := by
  classical
  choose L_fam δ_fam hL_norm hδ_pos hL_ctrl using
    fun k : ℕ ↦ exists_finset_strongDual_semivariation_le μ (ε := (k + 1 : ℝ)⁻¹) (by positivity)
  let S_all : Set (StrongDual ℝ E) := ⋃ k : ℕ, (L_fam k : Set (StrongDual ℝ E))
  have hS_cnt : S_all.Countable := countable_iUnion fun k ↦ (L_fam k).countable_toSet
  have hψ_ex : ∃ ψ : ℕ → StrongDual ℝ E,
      (∀ m, ‖ψ m‖ ≤ 1) ∧ ∀ k, ∀ ℓ ∈ L_fam k, ∃ m, ψ m = ℓ := by
    rcases S_all.eq_empty_or_nonempty with h_emp | h_ne
    · refine ⟨fun _ ↦ 0, fun _ ↦ by simp, fun k ℓ hℓ ↦ ?_⟩
      have h_in : ℓ ∈ S_all := mem_iUnion.mpr ⟨k, hℓ⟩
      rw [h_emp] at h_in; cases h_in
    · obtain ⟨ψ, hψ_r⟩ := hS_cnt.exists_eq_range h_ne
      refine ⟨ψ, fun m ↦ ?_, fun k ℓ hℓ ↦ mem_range.mp (hψ_r ▸ mem_iUnion.mpr ⟨k, hℓ⟩)⟩
      rcases mem_iUnion.mp (hψ_r ▸ mem_range_self m) with ⟨k, hk⟩
      exact hL_norm k (ψ m) hk
  obtain ⟨ψ, hψ_norm, hψ_cov⟩ := hψ_ex
  let ν : Measure X := Measure.sum (fun m : ℕ ↦
    ((1 / 2 : ℝ≥0∞) ^ (m + 1)) • (μ.mapRange (ψ m : E →+ ℝ) (ψ m).continuous).variation)
  have hν_le : ∀ s : Set X, ν s ≤ μ.semivariation s := by
    intro s
    rw [Measure.sum_apply_of_countable]
    calc ∑' m : ℕ, (((1 / 2 : ℝ≥0∞) ^ (m + 1)) •
          (μ.mapRange (ψ m : E →+ ℝ) (ψ m).continuous).variation) s
      _ = ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (0 + m + 1) *
            (μ.mapRange (ψ m : E →+ ℝ) (ψ m).continuous).variation s := by
        congr 1 with m; simp [one_div]
      _ ≤ ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (0 + m + 1) * μ.semivariation s :=
        tsum_le_tsum fun m ↦ mul_le_mul_right
          (variation_mapRange_le_semivariation_of_norm_le_one μ (hψ_norm m) s) _
      _ = μ.semivariation s := by
        rw [ENNReal.tsum_mul_right, tsum_two_inv_pow_add_succ 0, pow_zero, one_mul]
  have hν_fin : IsFiniteMeasure ν :=
    ⟨(hν_le univ).trans_lt (semivariation_apply_le_bound.trans_lt ENNReal.coe_lt_top)⟩
  refine ⟨ψ, hψ_norm, hν_le, isControlMeasure_iff_semivariation.mpr ⟨hν_fin, fun s hs ↦
    ⟨fun hνs ↦ ?_, fun hsv ↦ le_antisymm ((hν_le s).trans_eq hsv) zero_le⟩⟩⟩
  have h_var0 : ∀ m, (μ.mapRange (ψ m : E →+ ℝ) (ψ m).continuous).variation s = 0 := fun m ↦ by
    have hm0 := (Measure.sum_apply_eq_zero.mp hνs) m
    simp only [smul_apply, smul_eq_mul, one_div, mul_eq_zero] at hm0
    exact hm0.resolve_left (two_inv_pow_pos (m + 1)).ne'
  have hsv_le : ∀ k : ℕ, μ.semivariation s ≤ ENNReal.ofReal ((k + 1 : ℝ)⁻¹) := fun k ↦
    hL_ctrl k hs <| by
      rw [Finset.sum_eq_zero fun ℓ hℓ ↦ let ⟨m, hm⟩ := hψ_cov k ℓ hℓ; hm ▸ h_var0 m]
      exact hδ_pos k
  by_contra hne
  obtain ⟨r, hr_pos, hr_le⟩ := exists_pos_real_ofReal_le (pos_iff_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
  exact lt_irrefl _ ((hr_le.trans (hsv_le k)).trans_lt
    (one_div (k + 1 : ℝ) ▸ (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hk))

/-- A canonical Bartle–Dunford–Schwartz finite control measure associated to $\mu : \Sigma \to E$,
bounded globally by $\lVert \mu \rVert_{\mathrm{sv}}$. -/
noncomputable def controlMeasure (μ : VectorMeasure X E) : Measure X :=
  let ψ := (exists_bartleDunfordSchwartz_controlMeasure μ).choose
  Measure.sum (fun m : ℕ ↦
    ((1 / 2 : ℝ≥0∞) ^ (m + 1)) • (μ.mapRange (ψ m : E →+ ℝ) (ψ m).continuous).variation)

/-- Definitional series formula for `μ.controlMeasure`. -/
lemma controlMeasure_def (μ : VectorMeasure X E) :
    μ.controlMeasure =
      let ψ := (exists_bartleDunfordSchwartz_controlMeasure μ).choose
      Measure.sum (fun m : ℕ ↦
        ((1 / 2 : ℝ≥0∞) ^ (m + 1)) •
          (μ.mapRange (ψ m : E →+ ℝ) (ψ m).continuous).variation) := by rfl

/-- `μ.controlMeasure` is bounded by `μ.semivariation` on every subset $S \subseteq X$. -/
theorem controlMeasure_le_semivariation (μ : VectorMeasure X E) (s : Set X) :
    μ.controlMeasure s ≤ μ.semivariation s :=
  (exists_bartleDunfordSchwartz_controlMeasure μ).choose_spec.2.1 s

/-- `μ.controlMeasure` is a control measure for `μ`. -/
@[simp]
theorem isControlMeasure_controlMeasure (μ : VectorMeasure X E) :
    IsControlMeasure μ μ.controlMeasure :=
  (exists_bartleDunfordSchwartz_controlMeasure μ).choose_spec.2.2

/-- `μ.controlMeasure` is a finite measure on $(X, \Sigma)$. -/
instance isFiniteMeasure_controlMeasure (μ : VectorMeasure X E) :
    IsFiniteMeasure μ.controlMeasure :=
  (isControlMeasure_controlMeasure μ).isFiniteMeasure

/-- On any measurable set $s$, `μ.controlMeasure s = 0` iff `μ.semivariation s = 0`. -/
@[simp, grind =]
lemma controlMeasure_apply_eq_zero_iff (μ : VectorMeasure X E) {s : Set X} (hs : MeasurableSet s) :
    μ.controlMeasure s = 0 ↔ μ.semivariation s = 0 :=
  (isControlMeasure_controlMeasure μ).measure_eq_zero_iff_semivariation_eq_zero hs

/-- `μ.controlMeasure` is the zero measure iff `μ = 0`. -/
@[simp]
lemma controlMeasure_eq_zero_iff (μ : VectorMeasure X E) : μ.controlMeasure = 0 ↔ μ = 0 :=
  ⟨fun h0 ↦ ext fun s hs ↦ ((isControlMeasure_controlMeasure μ).measure_eq_zero_iff hs).mp
    (by simp [h0]) Subset.rfl hs,
    fun h0 ↦ h0 ▸ isControlMeasure_zero_iff.mp (isControlMeasure_controlMeasure 0)⟩

end BartleDunfordSchwartz

end MeasureTheory.VectorMeasure
