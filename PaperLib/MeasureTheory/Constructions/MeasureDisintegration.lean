module

public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import PaperLib.MeasureTheory.Constructions.OpenSection
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.Kernel.Disintegration.SigmaFinite

/-!
# Countable Inductive-Limit Dense Test Sequences and Rohlin–Williams Measure Disintegration

This module develops two foundational pillars of Radon measure theory on second-countable locally
compact Hausdorff spaces: (1) countable inductive-limit dense sequences in $C_c(X, E)$ (and
compact-dominating sequences in $C_c(X, \mathbb{R})$) testing Radon finiteness and Riesz–Markov
uniqueness of Borel measures; and (2) the Rohlin–Williams fiberwise disintegration and
almost-everywhere uniqueness theorem for Borel measures with $\sigma$-finite pushforwards (via
`MeasureTheory.Measure.sigmaFiniteCondKernel` in
`TauCeti.Probability.Kernel.Disintegration.SigmaFinite`).

## Main declarations

- `MeasureTheory.IsInductiveLimitDenseSeq`, `MeasureTheory.IsInductiveLimitDenseDomSeq`,
  `MeasureTheory.inductiveLimitDenseSeq`, `MeasureTheory.inductiveLimitDenseDomSeq`: countable
  inductive-limit dense and compact-dominating sequences in $C_c(X, E)$ and $C_c(X, \mathbb{R})$.
- `MeasureTheory.isFiniteMeasureOnCompacts_of_isInductiveLimitDenseDomSeq_lintegral`,
  `MeasureTheory.isFiniteMeasureOnCompacts_of_isInductiveLimitDenseDomSeq_integrable`,
  `MeasureTheory.ext_of_isInductiveLimitDenseSeq_real`,
  `MeasureTheory.ext_of_isInductiveLimitDenseSeq_complex`,
  `MeasureTheory.ext_of_isInductiveLimitDenseDomSeq_real`,
  `MeasureTheory.ext_of_isInductiveLimitDenseDomSeq_complex`: Radon finiteness on compacts and
  uniqueness of Borel measures tested against countable sequences in $C_c$.
- `MeasureTheory.IsFiberwiseDisintegration`, `MeasureTheory.exists_isFiberwiseDisintegration`,
  `MeasureTheory.IsFiberwiseDisintegration.lintegral_eq`,
  `MeasureTheory.IsFiberwiseDisintegration.integral_eq`,
  `MeasureTheory.IsFiberwiseDisintegration.ae_eq`: Rohlin–Williams fiberwise regular probability
  disintegration, integration formulas, and $(s_* \mu)$-almost-everywhere uniqueness.

## References

* Edward Berman, Jacob Ginesin, Marco Pacini, Robin Walters, *On Uncertainty Calibration for
  Equivariant Functions*, arXiv:2510.21691 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal CompactlySupported BoundedContinuousFunction Topology

namespace MeasureTheory

section Defs

variable {X E : Type*} [TopologicalSpace X] [SeminormedAddCommGroup E]

/-- A sequence $(g_i)_{i \in \mathbb{N}}$ in $C_c(X, E)$ is *inductive-limit dense* if for every
$f \in C_c(X, E)$ there exists a compact set $L \subseteq X$ such that for every $\varepsilon > 0$
there exists $i \in \mathbb{N}$ with $\mathrm{supp}(g_i) \subseteq L$ and
$\|g_i - f\|_\infty < \varepsilon$ (in the supremum norm on bounded continuous functions). -/
def IsInductiveLimitDenseSeq (g : ℕ → C_c(X, E)) : Prop :=
  ∀ f : C_c(X, E), ∃ L : Set X, IsCompact L ∧ ∀ ε : ℝ, 0 < ε → ∃ i : ℕ,
    tsupport (g i) ⊆ L ∧ ‖(g i).toBoundedContinuousFunction - f.toBoundedContinuousFunction‖ < ε

/-- Equivalence characterization of `MeasureTheory.IsInductiveLimitDenseSeq`. -/
@[simp, grind =]
lemma isInductiveLimitDenseSeq_iff {g : ℕ → C_c(X, E)} :
    IsInductiveLimitDenseSeq g ↔ ∀ f : C_c(X, E), ∃ L : Set X, IsCompact L ∧ ∀ ε : ℝ, 0 < ε →
      ∃ i : ℕ, tsupport (g i) ⊆ L ∧
        ‖(g i).toBoundedContinuousFunction - f.toBoundedContinuousFunction‖ < ε := Iff.rfl

/-- Pointwise uniform approximation extracted from `MeasureTheory.IsInductiveLimitDenseSeq`. -/
lemma IsInductiveLimitDenseSeq.exists_tsupport_subset_and_forall_norm_sub_lt
    {g : ℕ → C_c(X, E)} (hg : IsInductiveLimitDenseSeq g) (f : C_c(X, E)) :
    ∃ L : Set X, IsCompact L ∧ ∀ ε : ℝ, 0 < ε → ∃ i : ℕ,
      tsupport (g i) ⊆ L ∧ ∀ x : X, ‖g i x - f x‖ < ε := by
  obtain ⟨L, hL, h_approx⟩ := isInductiveLimitDenseSeq_iff.mp hg f
  refine ⟨L, hL, fun ε hε ↦ ?_⟩
  obtain ⟨i, hi_supp, hi_norm⟩ := h_approx ε hε
  refine ⟨i, hi_supp, fun x ↦ lt_of_le_of_lt
    (BoundedContinuousFunction.norm_coe_le_norm
      ((g i).toBoundedContinuousFunction - f.toBoundedContinuousFunction) x) hi_norm⟩

private lemma isInductiveLimitDenseSeq_of_forall_norm_sub_lt {g : ℕ → C_c(X, E)}
    (h : ∀ f : C_c(X, E), ∃ L : Set X, IsCompact L ∧ ∀ ε : ℝ, 0 < ε → ∃ i : ℕ,
      tsupport (g i) ⊆ L ∧ ∀ x : X, ‖g i x - f x‖ < ε) :
    IsInductiveLimitDenseSeq g := by
  rw [isInductiveLimitDenseSeq_iff]
  intro f
  obtain ⟨L, hL, h_approx⟩ := h f
  refine ⟨L, hL, fun ε hε ↦ ?_⟩
  obtain ⟨i, hi_supp, hi_pt⟩ := h_approx (ε / 2) (half_pos hε)
  exact ⟨i, hi_supp, lt_of_le_of_lt
    ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x ↦ (hi_pt x).le)
    (half_lt_self hε)⟩

/-- A sequence $(\varrho_i)_{i \in \mathbb{N}}$ in $C_c(X, \mathbb{R})$ is *inductive-limit dense
with compact domination* if it is inductive-limit dense and every compact set $K \subseteq X$
admits $i \in \mathbb{N}$ with $\varrho_i \ge 0$ everywhere and $\varrho_i|_K \equiv 1$. -/
def IsInductiveLimitDenseDomSeq (ϱ : ℕ → C_c(X, ℝ)) : Prop :=
  IsInductiveLimitDenseSeq ϱ ∧
    ∀ K : Set X, IsCompact K → ∃ i : ℕ, (∀ x : X, 0 ≤ ϱ i x) ∧ ∀ x ∈ K, ϱ i x = 1

/-- Equivalence characterization of `MeasureTheory.IsInductiveLimitDenseDomSeq`. -/
@[simp, grind =]
lemma isInductiveLimitDenseDomSeq_iff {ϱ : ℕ → C_c(X, ℝ)} :
    IsInductiveLimitDenseDomSeq ϱ ↔ IsInductiveLimitDenseSeq ϱ ∧
      ∀ K : Set X, IsCompact K → ∃ i : ℕ, (∀ x : X, 0 ≤ ϱ i x) ∧ ∀ x ∈ K, ϱ i x = 1 := Iff.rfl

/-- Every inductive-limit dense sequence with compact domination is inductive-limit dense. -/
lemma IsInductiveLimitDenseDomSeq.isInductiveLimitDenseSeq {ϱ : ℕ → C_c(X, ℝ)}
    (hϱ : IsInductiveLimitDenseDomSeq ϱ) : IsInductiveLimitDenseSeq ϱ := hϱ.1

/-- Every compact set $K \subseteq X$ admits a nonnegative $\varrho_i$ equal to $1$ on $K$. -/
lemma IsInductiveLimitDenseDomSeq.exists_nonneg_eq_one_on_isCompact {ϱ : ℕ → C_c(X, ℝ)}
    (hϱ : IsInductiveLimitDenseDomSeq ϱ) {K : Set X} (hK : IsCompact K) :
    ∃ i : ℕ, (∀ x : X, 0 ≤ ϱ i x) ∧ ∀ x ∈ K, ϱ i x = 1 := hϱ.2 K hK

end Defs

section Existence

variable (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X]

/-- Let $X$ be a second-countable locally compact Hausdorff space and let $E$ be a
second-countable real normed vector space. Then $C_c(X, E)$ admits a countable inductive-limit
dense sequence $(g_i)_{i \in \mathbb{N}}$. -/
theorem exists_isInductiveLimitDenseSeq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] :
    ∃ g : ℕ → C_c(X, E), IsInductiveLimitDenseSeq g := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have hχ : ∀ n : ℕ, ∃ χ : C_c(X, ℝ), EqOn χ 1 (K n) ∧ ∀ x : X, χ x ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    obtain ⟨χ, h1, hcomp, -, hrange⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen (K.isCompact n) isOpen_univ
        (subset_univ _)
    exact ⟨⟨χ, hasCompactSupport_def.mpr hcomp⟩, h1, hrange⟩
  choose χ hχ_one hχ_Icc using hχ
  obtain ⟨h, hh_dense⟩ := TopologicalSpace.exists_dense_seq C(X, E)
  let g : ℕ → C_c(X, E) := fun m ↦
    ⟨⟨fun x ↦ χ m.unpair.1 x • h m.unpair.2 x,
      (χ m.unpair.1).continuous.smul (h m.unpair.2).continuous⟩,
      (χ m.unpair.1).hasCompactSupport.smul_right⟩
  refine ⟨g, isInductiveLimitDenseSeq_of_forall_norm_sub_lt fun f ↦ ?_⟩
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
  let L : Set X := tsupport (χ n)
  have hL : IsCompact L := (χ n).hasCompactSupport
  refine ⟨L, hL, fun ε hε ↦ ?_⟩
  have h_comp_nhds : ∀ x ∈ L, ∃ C : Set X, IsCompact C ∧ C ∈ 𝓝 x ∧
      MapsTo f C (Metric.ball (f x) (ε / 2)) := fun x _ ↦ by
    obtain ⟨C, hC_nhds, hC_sub, hC_comp⟩ :=
      local_compact_nhds (f.continuous.continuousAt (Metric.ball_mem_nhds (f x) (half_pos hε)))
    exact ⟨C, hC_comp, hC_nhds, fun y hy ↦ hC_sub hy⟩
  choose! C hC_comp hC_nhds hC_maps using h_comp_nhds
  obtain ⟨F, hFL, hF_cov⟩ := hL.elim_nhds_subcover C hC_nhds
  let U : Set C(X, E) := ⋂ x ∈ F, {φ : C(X, E) | MapsTo φ (C x) (Metric.ball (f x) (ε / 2))}
  have hU_open : IsOpen U := isOpen_biInter_finset fun x hx ↦
    ContinuousMap.isOpen_setOfPred_mapsTo (hC_comp x (hFL x hx)) Metric.isOpen_ball
  have hfU : f.toContinuousMap ∈ U := by
    simp only [U, mem_iInter, mem_ofPred_eq]
    exact fun x hx ↦ hC_maps x (hFL x hx)
  obtain ⟨k, hk⟩ := DenseRange.exists_mem_open hh_dense hU_open ⟨f.toContinuousMap, hfU⟩
  have hk_bound : ∀ x ∈ L, ‖h k x - f x‖ < ε := fun x hxL ↦ by
    obtain ⟨y, hyF, hxCy⟩ := mem_iUnion₂.mp (hF_cov hxL)
    have h_hy : h k x ∈ Metric.ball (f y) (ε / 2) := by
      simp only [U, mem_iInter, mem_ofPred_eq] at hk
      exact hk y hyF hxCy
    have h_fy : f x ∈ Metric.ball (f y) (ε / 2) := hC_maps y (hFL y hyF) hxCy
    rw [Metric.mem_ball, dist_eq_norm] at h_hy h_fy
    calc ‖h k x - f x‖ = ‖(h k x - f y) - (f x - f y)‖ := by abel_nf
      _ ≤ ‖h k x - f y‖ + ‖f x - f y‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h_hy h_fy
      _ = ε := add_halves ε
  refine ⟨Nat.pair n k, ?_, ?_⟩
  · change tsupport (fun x ↦ χ (Nat.pair n k).unpair.1 x • h (Nat.pair n k).unpair.2 x) ⊆ L
    rw [Nat.unpair_pair]
    exact tsupport_smul_subset_left _ _
  · intro x
    change ‖χ (Nat.pair n k).unpair.1 x • h (Nat.pair n k).unpair.2 x - f x‖ < ε
    rw [Nat.unpair_pair]
    by_cases hx_supp : x ∈ tsupport f
    · have hχ1 : χ n x = 1 := hχ_one n (hn hx_supp)
      have hxL : x ∈ L := subset_tsupport _ (by simp [hχ1])
      rw [hχ1, one_smul]
      exact hk_bound x hxL
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx_supp
      rw [hfx, sub_zero]
      by_cases hxL : x ∈ L
      · have h_abs : |χ n x| ≤ 1 := (abs_of_nonneg (hχ_Icc n x).1).trans_le (hχ_Icc n x).2
        have h_hk : ‖h k x‖ < ε := by simpa [hfx] using hk_bound x hxL
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right h_abs (norm_nonneg _)).trans_lt (by simpa using h_hk)
      · simpa [image_eq_zero_of_notMem_tsupport hxL] using hε

/-- Extracted countable inductive-limit dense sequence in $C_c(X, E)$ for a second-countable
locally compact Hausdorff space $X$ and second-countable real normed space $E$. -/
noncomputable def inductiveLimitDenseSeq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] : ℕ → C_c(X, E) :=
  (exists_isInductiveLimitDenseSeq X E).choose

/-- Definitional unfolding of `MeasureTheory.inductiveLimitDenseSeq`. -/
lemma inductiveLimitDenseSeq_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] :
    inductiveLimitDenseSeq X E = (exists_isInductiveLimitDenseSeq X E).choose := rfl

/-- `MeasureTheory.inductiveLimitDenseSeq` is inductive-limit dense in $C_c(X, E)$. -/
lemma isInductiveLimitDenseSeq_inductiveLimitDenseSeq (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] :
    IsInductiveLimitDenseSeq (inductiveLimitDenseSeq X E) :=
  (exists_isInductiveLimitDenseSeq X E).choose_spec

/-- On any second-countable locally compact Hausdorff space $X$, $C_c(X, \mathbb{R})$ admits a
countable inductive-limit dense sequence with compact domination. -/
theorem exists_isInductiveLimitDenseDomSeq :
    ∃ ϱ : ℕ → C_c(X, ℝ), IsInductiveLimitDenseDomSeq ϱ := by
  obtain ⟨g, hg⟩ := exists_isInductiveLimitDenseSeq X ℝ
  let K : CompactExhaustion X := CompactExhaustion.choice X
  have hχ : ∀ n : ℕ, ∃ χ : C_c(X, ℝ), EqOn χ 1 (K n) ∧ ∀ x : X, 0 ≤ χ x := fun n ↦ by
    obtain ⟨χ, h1, hcomp, -, hrange⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen (K.isCompact n) isOpen_univ
        (subset_univ _)
    exact ⟨⟨χ, hasCompactSupport_def.mpr hcomp⟩, h1, fun x ↦ (hrange x).1⟩
  choose χ hχ_one hχ_nonneg using hχ
  let ϱ : ℕ → C_c(X, ℝ) := fun m ↦ if m % 2 = 0 then χ (m / 2) else g (m / 2)
  refine ⟨ϱ, isInductiveLimitDenseDomSeq_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isInductiveLimitDenseSeq_iff] at hg ⊢
    intro f
    obtain ⟨L, hL, h_approx⟩ := hg f
    refine ⟨L, hL, fun ε hε ↦ ?_⟩
    obtain ⟨k, hk_supp, hk_norm⟩ := h_approx ε hε
    have h_odd : ϱ (2 * k + 1) = g k := by simp [ϱ, Nat.mul_add_div]
    exact ⟨2 * k + 1, h_odd ▸ hk_supp, h_odd ▸ hk_norm⟩
  · intro C hC
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hC
    have h_even : ϱ (2 * n) = χ n := by simp [ϱ]
    exact ⟨2 * n, h_even ▸ hχ_nonneg n, fun x hxC ↦ h_even ▸ hχ_one n (hn hxC)⟩

/-- Extracted countable inductive-limit dense sequence with compact domination in
$C_c(X, \mathbb{R})$ on a second-countable locally compact Hausdorff space $X$. -/
noncomputable def inductiveLimitDenseDomSeq : ℕ → C_c(X, ℝ) :=
  (exists_isInductiveLimitDenseDomSeq X).choose

/-- Definitional unfolding of `MeasureTheory.inductiveLimitDenseDomSeq`. -/
lemma inductiveLimitDenseDomSeq_def :
    inductiveLimitDenseDomSeq X = (exists_isInductiveLimitDenseDomSeq X).choose := rfl

/-- `MeasureTheory.inductiveLimitDenseDomSeq` is inductive-limit dense with compact domination. -/
lemma isInductiveLimitDenseDomSeq_inductiveLimitDenseDomSeq :
    IsInductiveLimitDenseDomSeq (inductiveLimitDenseDomSeq X) :=
  (exists_isInductiveLimitDenseDomSeq X).choose_spec

end Existence

section RadonUniqueness

/-- Let $X$ be a Hausdorff topological space whose open sets are measurable, let
$(\varrho_i)_{i \in \mathbb{N}}$ be an inductive-limit dense sequence with compact domination in
$C_c(X, \mathbb{R})$, and let $\mu$ be a measure on $X$. If
$\int^-_X \mathrm{ofReal}(\varrho_i(x)) \, d\mu < \infty$ whenever $\varrho_i \ge 0$, then $\mu$
is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_of_isInductiveLimitDenseDomSeq_lintegral {X : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ϱ : ℕ → C_c(X, ℝ)} (hϱ : IsInductiveLimitDenseDomSeq ϱ) {μ : Measure X}
    (h_fin : ∀ i : ℕ, (∀ x : X, 0 ≤ ϱ i x) → ∫⁻ x, ENNReal.ofReal (ϱ i x) ∂μ < ⊤) :
    IsFiniteMeasureOnCompacts μ where
  lt_top_of_isCompact K hK := by
    obtain ⟨i, hi_nonneg, hi_one⟩ := hϱ.exists_nonneg_eq_one_on_isCompact hK
    have h_ind : K.indicator (1 : X → ℝ≥0∞) ≤ fun x ↦ ENNReal.ofReal (ϱ i x) := fun x ↦ by
      by_cases hxK : x ∈ K <;> simp [hxK, hi_one x]
    calc μ K = ∫⁻ x, K.indicator 1 x ∂μ := (lintegral_indicator_one hK.isClosed.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (ϱ i x) ∂μ := lintegral_mono h_ind
      _ < ⊤ := h_fin i hi_nonneg

/-- Bochner-integrability version of compact finiteness: if $X$ is a Hausdorff space with
measurable open sets, $(\varrho_i)_{i \in \mathbb{N}}$ is inductive-limit dense with compact
domination in $C_c(X, \mathbb{R})$, and every nonnegative $\varrho_i$ is $\mu$-integrable, then
$\mu$ is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_of_isInductiveLimitDenseDomSeq_integrable {X : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ϱ : ℕ → C_c(X, ℝ)} (hϱ : IsInductiveLimitDenseDomSeq ϱ) {μ : Measure X}
    (h_int : ∀ i : ℕ, (∀ x : X, 0 ≤ ϱ i x) → Integrable (ϱ i) μ) :
    IsFiniteMeasureOnCompacts μ :=
  isFiniteMeasureOnCompacts_of_isInductiveLimitDenseDomSeq_lintegral hϱ fun i hi ↦
    (lintegral_ofReal_le_lintegral_eNorm (ϱ i)).trans_lt (h_int i hi).2

/-- Helper bounding the Bochner integral of a difference supported on a compact set $M$ by a
uniform pointwise tolerance $\delta$ on $M$. -/
private lemma norm_integral_sub_le_of_indicator_le {X E : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {u v : C_c(X, E)} {M : Set X}
    (hM : IsCompact M) {δ : ℝ} (h_bound : ∀ x : X, ‖u x - v x‖ ≤ M.indicator (fun _ ↦ δ) x) :
    ‖∫ x, (u x - v x) ∂μ‖ ≤ δ * μ.real M := by
  have hM_meas : MeasurableSet M := hM.isClosed.measurableSet
  have hu_int : Integrable u μ := u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport
  have hv_int : Integrable v μ := v.continuous.integrable_of_hasCompactSupport v.hasCompactSupport
  have h_ind_int : Integrable (M.indicator (fun _ : X ↦ δ)) μ :=
    (integrableOn_const (hs := hM.measure_lt_top.ne)).integrable_indicator hM_meas
  calc ‖∫ x, (u x - v x) ∂μ‖
    _ ≤ ∫ x, ‖u x - v x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M.indicator (fun _ ↦ δ) x ∂μ :=
        integral_mono (hu_int.sub hv_int).norm h_ind_int h_bound
    _ = ∫ x in M, δ ∂μ := integral_indicator hM_meas
    _ = δ * μ.real M := by simp [mul_comm]

/-- If two measures $\mu_1, \mu_2$ on a Hausdorff space $X$ with measurable open sets are finite on
compact sets and assign the same Bochner integral to every member of an inductive-limit dense
sequence $(g_i)_{i \in \mathbb{N}}$ in $C_c(X, E)$ (for a real normed space $E$), then
$\int_X f \, d\mu_1 = \int_X f \, d\mu_2$ for every $f \in C_c(X, E)$. -/
theorem integral_eq_of_isInductiveLimitDenseSeq {X E : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℕ → C_c(X, E)} (hg : IsInductiveLimitDenseSeq g) {μ₁ μ₂ : Measure X}
    [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₂]
    (h_eq : ∀ i : ℕ, ∫ x, g i x ∂μ₁ = ∫ x, g i x ∂μ₂) (f : C_c(X, E)) :
    ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := by
  obtain ⟨L, hL, h_approx⟩ := hg.exists_tsupport_subset_and_forall_norm_sub_lt f
  let M : Set X := L ∪ tsupport f
  have hM_comp : IsCompact M := hL.union f.hasCompactSupport
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add, dist_eq_norm]
  have h_denom_pos : 0 < μ₁.real M + μ₂.real M + 1 := by positivity
  let δ : ℝ := ε / (μ₁.real M + μ₂.real M + 1)
  have hδ_pos : 0 < δ := div_pos hε h_denom_pos
  obtain ⟨i, hi_supp, hi_bound⟩ := h_approx δ hδ_pos
  have h_diff₁ : ∀ x : X, ‖f x - g i x‖ ≤ M.indicator (fun _ ↦ δ) x := fun x ↦ by
    by_cases hxM : x ∈ M
    · rw [indicator_of_mem hxM, norm_sub_rev]
      exact (hi_bound x).le
    · have hxL : x ∉ L := fun hx ↦ hxM (Or.inl hx)
      have hxf : x ∉ tsupport f := fun hx ↦ hxM (Or.inr hx)
      have hxg : x ∉ tsupport (g i) := fun hx ↦ hxL (hi_supp hx)
      simp [hxM, image_eq_zero_of_notMem_tsupport hxf, image_eq_zero_of_notMem_tsupport hxg]
  have h_diff₂ : ∀ x : X, ‖g i x - f x‖ ≤ M.indicator (fun _ ↦ δ) x := fun x ↦ by
    rw [norm_sub_rev]
    exact h_diff₁ x
  have hf_int₁ : Integrable f μ₁ := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hf_int₂ : Integrable f μ₂ := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg_int₁ : Integrable (g i) μ₁ :=
    (g i).continuous.integrable_of_hasCompactSupport (g i).hasCompactSupport
  have hg_int₂ : Integrable (g i) μ₂ :=
    (g i).continuous.integrable_of_hasCompactSupport (g i).hasCompactSupport
  have h_split : ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ =
      ∫ x, (f x - g i x) ∂μ₁ + ∫ x, (g i x - f x) ∂μ₂ := by
    rw [integral_sub hf_int₁ hg_int₁, integral_sub hg_int₂ hf_int₂, h_eq i]
    abel
  rw [h_split]
  calc ‖∫ x, (f x - g i x) ∂μ₁ + ∫ x, (g i x - f x) ∂μ₂‖
    _ ≤ ‖∫ x, (f x - g i x) ∂μ₁‖ + ‖∫ x, (g i x - f x) ∂μ₂‖ := norm_add_le _ _
    _ ≤ δ * μ₁.real M + δ * μ₂.real M := add_le_add
        (norm_integral_sub_le_of_indicator_le μ₁ hM_comp h_diff₁)
        (norm_integral_sub_le_of_indicator_le μ₂ hM_comp h_diff₂)
    _ = δ * (μ₁.real M + μ₂.real M) := (mul_add _ _ _).symm
    _ ≤ δ * (μ₁.real M + μ₂.real M + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
    _ = ε := div_mul_cancel₀ ε h_denom_pos.ne'

section SecondCountableLCH

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **Radon measure uniqueness via real countable inductive-limit dense sequences**: on a
second-countable locally compact Hausdorff Borel space $X$, if two Borel measures $\mu_1, \mu_2$
are finite on compact sets and agree on an inductive-limit dense sequence in $C_c(X, \mathbb{R})$,
then $\mu_1 = \mu_2$. -/
theorem ext_of_isInductiveLimitDenseSeq_real {g : ℕ → C_c(X, ℝ)} (hg : IsInductiveLimitDenseSeq g)
    {μ₁ μ₂ : Measure X} [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₂]
    (h_eq : ∀ i : ℕ, ∫ x, g i x ∂μ₁ = ∫ x, g i x ∂μ₂) :
    μ₁ = μ₂ :=
  Measure.ext_of_integral_eq_on_compactlySupported
    (integral_eq_of_isInductiveLimitDenseSeq hg h_eq)

/-- **Radon measure uniqueness via complex countable inductive-limit dense sequences**: on a
second-countable locally compact Hausdorff Borel space $X$, if two Borel measures $\mu_1, \mu_2$
are finite on compact sets and agree on an inductive-limit dense sequence in $C_c(X, \mathbb{C})$,
then $\mu_1 = \mu_2$. -/
theorem ext_of_isInductiveLimitDenseSeq_complex {g : ℕ → C_c(X, ℂ)}
    (hg : IsInductiveLimitDenseSeq g) {μ₁ μ₂ : Measure X}
    [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μ₂]
    (h_eq : ∀ i : ℕ, ∫ x, g i x ∂μ₁ = ∫ x, g i x ∂μ₂) :
    μ₁ = μ₂ := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let fC : C_c(X, ℂ) :=
    ⟨⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩,
      f.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  have hC := integral_eq_of_isInductiveLimitDenseSeq hg h_eq fC
  change ∫ x, (f x : ℂ) ∂μ₁ = ∫ x, (f x : ℂ) ∂μ₂ at hC
  rw [integral_complex_ofReal, integral_complex_ofReal] at hC
  exact Complex.ofReal_injective hC

/-- **Combined Radon finiteness and uniqueness (real version)**: on a second-countable locally
compact Hausdorff Borel space $X$, if $(\varrho_i)_{i \in \mathbb{N}}$ is inductive-limit dense
with compact domination in $C_c(X, \mathbb{R})$ and two Borel measures $\mu_1, \mu_2$ have finite
nonnegative integrals against every nonnegative $\varrho_i$ and equal real Bochner integrals
against all $\varrho_i$, then $\mu_1 = \mu_2$. -/
theorem ext_of_isInductiveLimitDenseDomSeq_real {ϱ : ℕ → C_c(X, ℝ)}
    (hϱ : IsInductiveLimitDenseDomSeq ϱ) {μ₁ μ₂ : Measure X}
    (h_fin₁ : ∀ i : ℕ, (∀ x : X, 0 ≤ ϱ i x) → ∫⁻ x, ENNReal.ofReal (ϱ i x) ∂μ₁ < ⊤)
    (h_fin₂ : ∀ i : ℕ, (∀ x : X, 0 ≤ ϱ i x) → ∫⁻ x, ENNReal.ofReal (ϱ i x) ∂μ₂ < ⊤)
    (h_eq : ∀ i : ℕ, ∫ x, ϱ i x ∂μ₁ = ∫ x, ϱ i x ∂μ₂) :
    μ₁ = μ₂ := by
  have : IsFiniteMeasureOnCompacts μ₁ :=
    isFiniteMeasureOnCompacts_of_isInductiveLimitDenseDomSeq_lintegral hϱ h_fin₁
  have : IsFiniteMeasureOnCompacts μ₂ :=
    isFiniteMeasureOnCompacts_of_isInductiveLimitDenseDomSeq_lintegral hϱ h_fin₂
  exact ext_of_isInductiveLimitDenseSeq_real hϱ.isInductiveLimitDenseSeq h_eq

/-- **Combined Radon finiteness and uniqueness (complex-embedded version)**: on a second-countable
locally compact Hausdorff Borel space $X$, if $(\varrho_i)_{i \in \mathbb{N}}$ is inductive-limit
dense with compact domination in $C_c(X, \mathbb{R})$ and two Borel measures $\mu_1, \mu_2$ have
finite nonnegative integrals against every nonnegative $\varrho_i$ and equal complex Bochner
integrals $\int_X (\varrho_i(x) : \mathbb{C}) \, d\mu_1 =
\int_X (\varrho_i(x) : \mathbb{C}) \, d\mu_2$ for all $i \in \mathbb{N}$, then $\mu_1 = \mu_2$. -/
theorem ext_of_isInductiveLimitDenseDomSeq_complex {ϱ : ℕ → C_c(X, ℝ)}
    (hϱ : IsInductiveLimitDenseDomSeq ϱ) {μ₁ μ₂ : Measure X}
    (h_fin₁ : ∀ i : ℕ, (∀ x : X, 0 ≤ ϱ i x) → ∫⁻ x, ENNReal.ofReal (ϱ i x) ∂μ₁ < ⊤)
    (h_fin₂ : ∀ i : ℕ, (∀ x : X, 0 ≤ ϱ i x) → ∫⁻ x, ENNReal.ofReal (ϱ i x) ∂μ₂ < ⊤)
    (h_eq : ∀ i : ℕ, ∫ x, (ϱ i x : ℂ) ∂μ₁ = ∫ x, (ϱ i x : ℂ) ∂μ₂) :
    μ₁ = μ₂ := by
  refine ext_of_isInductiveLimitDenseDomSeq_real hϱ h_fin₁ h_fin₂ fun i ↦ ?_
  have hi := h_eq i
  rw [integral_complex_ofReal, integral_complex_ofReal] at hi
  exact Complex.ofReal_injective hi

end SecondCountableLCH

end RadonUniqueness

section Examples

/-- On $\mathbb{R}$, $C_c(\mathbb{R}, \mathbb{R})$ admits an inductive-limit dense sequence. -/
lemma exists_isInductiveLimitDenseSeq_real_on_real :
    ∃ g : ℕ → C_c(ℝ, ℝ), IsInductiveLimitDenseSeq g := exists_isInductiveLimitDenseSeq ℝ ℝ

/-- On $\mathbb{R}$, $C_c(\mathbb{R}, \mathbb{C})$ admits an inductive-limit dense sequence. -/
lemma exists_isInductiveLimitDenseSeq_complex_on_real :
    ∃ g : ℕ → C_c(ℝ, ℂ), IsInductiveLimitDenseSeq g := exists_isInductiveLimitDenseSeq ℝ ℂ

/-- On $\mathbb{R}$, $C_c(\mathbb{R}, \mathbb{R})$ admits a compact-dominating dense sequence. -/
lemma exists_isInductiveLimitDenseDomSeq_on_real :
    ∃ ϱ : ℕ → C_c(ℝ, ℝ), IsInductiveLimitDenseDomSeq ϱ := exists_isInductiveLimitDenseDomSeq ℝ

/-- On any nonempty locally compact Hausdorff space $X$ and nontrivial real normed vector space
$E$, the identically zero sequence $i \mapsto 0$ in $C_c(X, E)$ is not inductive-limit dense. -/
lemma not_isInductiveLimitDenseSeq_zero (X E : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [Nonempty X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ¬ IsInductiveLimitDenseSeq (fun _ : ℕ ↦ (0 : C_c(X, E))) := by
  intro h_zero
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨χ, hχ_one, hχ_comp, -, -⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_singleton (x := x₀))
      isOpen_univ (subset_univ _)
  let χc : C_c(X, ℝ) := ⟨χ, hasCompactSupport_def.mpr hχ_comp⟩
  let f : C_c(X, E) :=
    ⟨⟨fun x ↦ χc x • v, χc.continuous.smul continuous_const⟩, χc.hasCompactSupport.smul_right⟩
  obtain ⟨L, -, h_approx⟩ := h_zero.exists_tsupport_subset_and_forall_norm_sub_lt f
  obtain ⟨i, -, hi_lt⟩ := h_approx ‖v‖ (norm_pos_iff.mpr hv)
  have hfx₀ : f x₀ = v := by
    have h1 : χ x₀ = 1 := hχ_one (mem_singleton x₀)
    change χ x₀ • v = v
    rw [h1, one_smul]
  have h_bad := hi_lt x₀
  simp only [CompactlySupportedContinuousMap.zero_apply, zero_sub, norm_neg, hfx₀,
    lt_self_iff_false] at h_bad

/-- On any nonempty topological space $X$, the identically zero sequence $i \mapsto 0$ in
$C_c(X, \mathbb{R})$ does not satisfy `MeasureTheory.IsInductiveLimitDenseDomSeq`. -/
lemma not_isInductiveLimitDenseDomSeq_zero (X : Type*) [TopologicalSpace X] [Nonempty X] :
    ¬ IsInductiveLimitDenseDomSeq (fun _ : ℕ ↦ (0 : C_c(X, ℝ))) := by
  rw [isInductiveLimitDenseDomSeq_iff]
  rintro ⟨-, h_dom⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨i, -, hi_one⟩ := h_dom {x₀} isCompact_singleton
  exact zero_ne_one (hi_one x₀ (mem_singleton x₀))

end Examples

section Defs

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]

/-- Let $X$ and $Y$ be measurable spaces with $X$ also a topological space, let $s : X \to Y$ be a
map, and let $\mu$ be a measure on $X$ with pushforward $\tau = s_* \mu$. Given $N \subseteq Y$ and
a measurable kernel $\kappa : Y \to \mathcal{M}(X)$, the pair $(N, \kappa)$ is a *fiberwise
disintegration* of $\mu$ along $s$ if $N$ is measurable, $(s_* \mu)(N) = 0$, $\kappa(y) = 0$ on
$N$, for every $y \notin N$ the measure $\kappa(y)$ is a regular probability measure finite on
compact sets with $\kappa(y)(X \setminus s^{-1}(\{y\})) = 0$, and
$\int^-_Y \kappa(y)(B) \, d(s_* \mu)(y) = \mu(B)$ for every measurable set $B \subseteq X$. -/
def IsFiberwiseDisintegration (s : X → Y) (μ : Measure X) (N : Set Y) (κ : Kernel Y X) : Prop :=
  MeasurableSet N ∧ μ.map s N = 0 ∧ (∀ y ∈ N, κ y = 0) ∧
    (∀ y ∉ N, IsProbabilityMeasure (κ y) ∧ IsFiniteMeasureOnCompacts (κ y) ∧
      (κ y).Regular ∧ κ y (s ⁻¹' {y})ᶜ = 0) ∧
    ∀ B : Set X, MeasurableSet B → ∫⁻ y, κ y B ∂(μ.map s) = μ B

/-- Equivalence characterization of `MeasureTheory.IsFiberwiseDisintegration`. -/
@[simp, grind =]
lemma isFiberwiseDisintegration_iff {s : X → Y} {μ : Measure X} {N : Set Y} {κ : Kernel Y X} :
    IsFiberwiseDisintegration s μ N κ ↔ MeasurableSet N ∧ μ.map s N = 0 ∧ (∀ y ∈ N, κ y = 0) ∧
      (∀ y ∉ N, IsProbabilityMeasure (κ y) ∧ IsFiniteMeasureOnCompacts (κ y) ∧
        (κ y).Regular ∧ κ y (s ⁻¹' {y})ᶜ = 0) ∧
      ∀ B : Set X, MeasurableSet B → ∫⁻ y, κ y B ∂(μ.map s) = μ B := Iff.rfl

section Projections

variable {s : X → Y} {μ : Measure X} {N : Set Y} {κ : Kernel Y X}

/-- The exceptional set $N$ of a fiberwise disintegration is measurable. -/
lemma IsFiberwiseDisintegration.measurableSet (h : IsFiberwiseDisintegration s μ N κ) :
    MeasurableSet N := h.1

/-- The exceptional set $N$ of a fiberwise disintegration is $(s_* \mu)$-null. -/
lemma IsFiberwiseDisintegration.map_null (h : IsFiberwiseDisintegration s μ N κ) :
    μ.map s N = 0 := h.2.1

/-- On the exceptional set $N$, the disintegrating kernel vanishes identically. -/
lemma IsFiberwiseDisintegration.apply_eq_zero_of_mem (h : IsFiberwiseDisintegration s μ N κ)
    {y : Y} (hy : y ∈ N) : κ y = 0 := h.2.2.1 y hy

/-- Outside $N$, each slice $\kappa(y)$ of a fiberwise disintegration is a probability measure. -/
lemma IsFiberwiseDisintegration.isProbabilityMeasure_of_notMem
    (h : IsFiberwiseDisintegration s μ N κ) {y : Y} (hy : y ∉ N) :
    IsProbabilityMeasure (κ y) := (h.2.2.2.1 y hy).1

/-- Outside $N$, each slice $\kappa(y)$ of a fiberwise disintegration is finite on compact sets. -/
lemma IsFiberwiseDisintegration.isFiniteMeasureOnCompacts_of_notMem
    (h : IsFiberwiseDisintegration s μ N κ) {y : Y} (hy : y ∉ N) :
    IsFiniteMeasureOnCompacts (κ y) := (h.2.2.2.1 y hy).2.1

/-- Outside $N$, each slice $\kappa(y)$ of a fiberwise disintegration is regular. -/
lemma IsFiberwiseDisintegration.regular_of_notMem
    (h : IsFiberwiseDisintegration s μ N κ) {y : Y} (hy : y ∉ N) :
    (κ y).Regular := (h.2.2.2.1 y hy).2.2.1

/-- Outside $N$, each slice $\kappa(y)$ assigns zero mass to $X \setminus s^{-1}(\{y\})$. -/
lemma IsFiberwiseDisintegration.fiber_compl_null_of_notMem
    (h : IsFiberwiseDisintegration s μ N κ) {y : Y} (hy : y ∉ N) :
    κ y (s ⁻¹' {y})ᶜ = 0 := (h.2.2.2.1 y hy).2.2.2

/-- Every measurable set $B \subseteq X$ is reconstructed by integrating $y \mapsto \kappa(y)(B)$
against $s_* \mu$. -/
lemma IsFiberwiseDisintegration.lintegral_apply_eq
    (h : IsFiberwiseDisintegration s μ N κ) {B : Set X} (hB : MeasurableSet B) :
    ∫⁻ y, κ y B ∂(μ.map s) = μ B := h.2.2.2.2 B hB

end Projections

end Defs

section Properties

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Y]
  {s : X → Y} {μ : Measure X} {N : Set Y} {κ : Kernel Y X}

/-- Every slice $\kappa(y)$ of a fiberwise disintegration has total mass at most $1$. -/
lemma IsFiberwiseDisintegration.measure_univ_le_one (h : IsFiberwiseDisintegration s μ N κ)
    (y : Y) : κ y Set.univ ≤ 1 := by
  by_cases hy : y ∈ N
  · simp [h.apply_eq_zero_of_mem hy]
  · have : IsProbabilityMeasure (κ y) := h.isProbabilityMeasure_of_notMem hy
    simp [measure_univ]

/-- Every slice $\kappa(y)$ of a fiberwise disintegration is a finite measure. -/
lemma IsFiberwiseDisintegration.isFiniteMeasure (h : IsFiberwiseDisintegration s μ N κ) (y : Y) :
    IsFiniteMeasure (κ y) :=
  ⟨lt_of_le_of_lt (h.measure_univ_le_one y) ENNReal.one_lt_top⟩

/-- The kernel $\kappa$ of any fiberwise disintegration is a finite kernel bounded by $1$. -/
theorem IsFiberwiseDisintegration.isFiniteKernel (h : IsFiberwiseDisintegration s μ N κ) :
    IsFiniteKernel κ :=
  ⟨⟨1, ENNReal.one_lt_top, h.measure_univ_le_one⟩⟩

/-- If $Y$ is a $T_1$ topological space and $s : X \to Y$ is continuous, then the topological
support of every slice $\kappa(y)$ of a fiberwise disintegration is contained in the fiber
$s^{-1}(\{y\})$. -/
theorem IsFiberwiseDisintegration.support_subset_fiber [TopologicalSpace Y] [T1Space Y]
    (h : IsFiberwiseDisintegration s μ N κ) (hs_cont : Continuous s) (y : Y) :
    (κ y).support ⊆ s ⁻¹' {y} := by
  have h_closed : IsClosed (s ⁻¹' {y}) := isClosed_singleton.preimage hs_cont
  by_cases hy : y ∈ N
  · rw [h.apply_eq_zero_of_mem hy, Measure.support_zero]
    exact empty_subset _
  · exact Measure.support_subset_of_isClosed h_closed (h.fiber_compl_null_of_notMem hy)

/-- Under a fiberwise disintegration, if $\|g(x)\| \le C$ on $X$ with $C \ge 0$, then
$\bigl\|\int_X g(x) \, d\kappa(y)(x)\bigr\| \le C$ for every $y \in Y$. -/
theorem IsFiberwiseDisintegration.norm_integral_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : IsFiberwiseDisintegration s μ N κ) {g : X → E} {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ x : X, ‖g x‖ ≤ C) (y : Y) :
    ‖∫ x, g x ∂(κ y)‖ ≤ C := by
  by_cases hy : y ∈ N
  · simpa [h.apply_eq_zero_of_mem hy] using hC
  · have : IsProbabilityMeasure (κ y) := h.isProbabilityMeasure_of_notMem hy
    calc ‖∫ x, g x ∂(κ y)‖
      _ ≤ C * (κ y).real Set.univ :=
          norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hg)
      _ = C := by simp [measureReal_def, measure_univ]

/-- Measure-level reconstruction identity: if $(N, \kappa)$ is a fiberwise disintegration of $\mu$
along $s$, then $\kappa \circ_{\mathrm{m}} (s_* \mu) = \mu$. -/
theorem IsFiberwiseDisintegration.bind_eq (h : IsFiberwiseDisintegration s μ N κ) :
    κ ∘ₘ (μ.map s) = μ := by
  ext B hB
  rw [Measure.bind_apply hB κ.aemeasurable]
  exact h.lintegral_apply_eq hB

/-- **Lower Lebesgue disintegration formula**: for every measurable function
$f : X \to [0, \infty]$ and fiberwise disintegration $(N, \kappa)$ of $\mu$ along $s$,
$\int^-_X f(x) \, d\mu(x) = \int^-_Y \bigl(\int^-_X f(x) \, d\kappa(y)(x)\bigr) \, d(s_* \mu)(y)$.
-/
theorem IsFiberwiseDisintegration.lintegral_eq (h : IsFiberwiseDisintegration s μ N κ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ y, ∫⁻ x, f x ∂(κ y) ∂(μ.map s) := by
  conv_lhs => rw [← h.bind_eq]
  exact Measure.lintegral_bind κ.aemeasurable hf.aemeasurable

/-- **Bochner disintegration formula**: for every $\mu$-integrable function $g : X \to E$ into a
real normed vector space $E$ and fiberwise disintegration $(N, \kappa)$ of $\mu$ along $s$,
$\int_X g(x) \, d\mu(x) = \int_Y \bigl(\int_X g(x) \, d\kappa(y)(x)\bigr) \, d(s_* \mu)(y)$. -/
theorem IsFiberwiseDisintegration.integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : IsFiberwiseDisintegration s μ N κ) {g : X → E} (hg : Integrable g μ) :
    ∫ x, g x ∂μ = ∫ y, ∫ x, g x ∂(κ y) ∂(μ.map s) := by
  have hg' : Integrable g ((κ ∘ₖ Kernel.const Unit (μ.map s)) ()) := by
    rwa [Kernel.comp_const, Kernel.const_apply, h.bind_eq]
  simpa only [Kernel.comp_const, Kernel.const_apply, h.bind_eq] using
    ProbabilityTheory.Kernel.integral_comp (a := ()) hg'

/-- Specialization of the Bochner disintegration formula to finite measures $\mu$: every bounded
$\mu$-almost-everywhere strongly measurable function $g : X \to E$ is $\mu$-integrable and satisfies
$\int_X g(x) \, d\mu(x) = \int_Y \bigl(\int_X g(x) \, d\kappa(y)(x)\bigr) \, d(s_* \mu)(y)$. -/
theorem IsFiberwiseDisintegration.integral_eq_of_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [IsFiniteMeasure μ] (h : IsFiberwiseDisintegration s μ N κ) {g : X → E}
    (hg_meas : AEStronglyMeasurable g μ) {C : ℝ} (hg_bound : ∀ x : X, ‖g x‖ ≤ C) :
    ∫ x, g x ∂μ = ∫ y, ∫ x, g x ∂(κ y) ∂(μ.map s) :=
  h.integral_eq (Integrable.of_bound hg_meas C (Filter.Eventually.of_forall hg_bound))

end Properties

section Existence

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Rohlin–Williams fiberwise disintegration (existence)**: let $X$ be a second-countable locally
compact Hausdorff Borel space, let $Y$ be a second-countable Hausdorff Borel space, let
$s : X \to Y$ be Borel measurable, and let $\mu$ be a Borel measure on $X$ whose pushforward
$s_* \mu$ is $\sigma$-finite. Then $\mu$ admits a fiberwise disintegration $(N, \kappa)$ along $s$.
-/
theorem exists_isFiberwiseDisintegration {s : X → Y} (hs : Measurable s) (μ : Measure X)
    [SigmaFinite (μ.map s)] :
    ∃ (N : Set Y) (κ : Kernel Y X), IsFiberwiseDisintegration s μ N κ := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hμ0 : μ = 0 := Subsingleton.elim _ _
    exact ⟨Set.univ, 0, isFiberwiseDisintegration_iff.mpr ⟨MeasurableSet.univ, by simp [hμ0],
      fun _ _ ↦ rfl, fun _ hy ↦ absurd (mem_univ _) hy, fun _ _ ↦ by simp [hμ0]⟩⟩
  · let ρ : Measure (Y × X) := μ.map (fun x ↦ (s x, x))
    have h_pair : Measurable (fun x : X ↦ (s x, x)) := hs.prodMk measurable_id
    have hρ_fst : ρ.fst = μ.map s := Measure.map_map measurable_fst h_pair
    have hρ_snd : ρ.snd = μ := (Measure.map_map measurable_snd h_pair).trans Measure.map_id
    have : SigmaFinite ρ.fst := hρ_fst ▸ inferInstance
    let κ₀ : Kernel Y X := ρ.sigmaFiniteCondKernel
    have h_comp : ρ.fst ⊗ₘ κ₀ = ρ := ρ.compProd_fst_sigmaFiniteCondKernel
    have h_neq_meas : MeasurableSet {p : Y × X | p.1 ≠ s p.2} :=
      (measurableSet_eq_fun measurable_fst (hs.comp measurable_snd)).compl
    have h_pre_eq : ∀ y : Y, Prod.mk y ⁻¹' {p : Y × X | p.1 ≠ s p.2} = (s ⁻¹' {y})ᶜ :=
      fun _ ↦ Set.ext fun _ ↦ by simp [eq_comm]
    have h_kern_meas : Measurable (fun y : Y ↦ κ₀ y (s ⁻¹' {y})ᶜ) := by
      simpa only [h_pre_eq] using Kernel.measurable_kernel_prodMk_left (κ := κ₀) h_neq_meas
    have h_int_neq : ∫⁻ y, κ₀ y (s ⁻¹' {y})ᶜ ∂(μ.map s) = 0 := by
      have hρ_neq : ρ {p : Y × X | p.1 ≠ s p.2} = 0 := by
        rw [Measure.map_apply h_pair h_neq_meas]
        exact (congrArg μ (Set.ext fun _ ↦ by simp)).trans measure_empty
      rw [← h_comp, Measure.compProd_apply h_neq_meas, hρ_fst] at hρ_neq
      simpa only [h_pre_eq] using hρ_neq
    let N : Set Y := {y : Y | κ₀ y (s ⁻¹' {y})ᶜ ≠ 0}
    have hN_meas : MeasurableSet N := h_kern_meas (measurableSet_singleton 0).compl
    have hN_null : μ.map s N = 0 := (lintegral_eq_zero_iff h_kern_meas).mp h_int_neq
    classical
    let κ : Kernel Y X := Kernel.piecewise hN_meas 0 κ₀
    refine ⟨N, κ, isFiberwiseDisintegration_iff.mpr
      ⟨hN_meas, hN_null, fun y hy ↦ by simp [κ, Kernel.piecewise_apply, hy], fun y hy ↦ ?_,
        fun B hB ↦ ?_⟩⟩
    · have hκy : κ y = κ₀ y := by simp [κ, Kernel.piecewise_apply, hy]
      rw [hκy]
      have hprob : IsProbabilityMeasure (κ₀ y) := IsMarkovKernel.isProbabilityMeasure y
      exact ⟨hprob, inferInstance, inferInstance, not_not.mp hy⟩
    · have hae : (fun y ↦ κ y B) =ᵐ[μ.map s] (fun y ↦ κ₀ y B) := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN_null] with y hy
        simp [κ, Kernel.piecewise_apply, hy]
      rw [lintegral_congr_ae hae]
      have h_snd : (ρ.fst ⊗ₘ κ₀).snd B = ρ.snd B := by rw [h_comp]
      rwa [Measure.snd_compProd, hρ_fst, hρ_snd, Measure.bind_apply hB κ₀.aemeasurable] at h_snd

/-- When $Y$ is weakly locally compact and $s_* \mu$ is finite on compact sets, $s_* \mu$ is
automatically $\sigma$-finite and $\mu$ admits a fiberwise disintegration along $s$. -/
theorem exists_isFiberwiseDisintegration_of_isFiniteMeasureOnCompacts [WeaklyLocallyCompactSpace Y]
    {s : X → Y} (hs : Measurable s) (μ : Measure X) [IsFiniteMeasureOnCompacts (μ.map s)] :
    ∃ (N : Set Y) (κ : Kernel Y X), IsFiberwiseDisintegration s μ N κ := by
  choose C hC_comp hC_nhds using fun y : Y ↦ exists_compact_mem_nhds y
  obtain ⟨t, ht_count, ht_cov⟩ := TopologicalSpace.countable_cover_nhds hC_nhds
  have hY_sigma : SigmaCompactSpace Y :=
    SigmaCompactSpace.of_countable (C '' t) (ht_count.image C)
      (forall_mem_image.mpr fun y _ ↦ hC_comp y) (by rwa [sUnion_image])
  have : SigmaFinite (μ.map s) := inferInstance
  exact exists_isFiberwiseDisintegration hs μ

end Existence

section Uniqueness

/-- Any fiberwise disintegration $(N, \kappa)$ of $\mu$ along a measurable map $s : X \to Y$ with
$\sigma$-finite pushforward $s_* \mu$ reconstructs the graph pushforward measure:
$(s_* \mu) \otimes_{\mathrm{m}} \kappa = (s, \mathrm{id}_X)_* \mu$. -/
theorem IsFiberwiseDisintegration.compProd_eq_map {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [MeasurableSpace Y] {s : X → Y} (hs : Measurable s) {μ : Measure X}
    [SigmaFinite (μ.map s)] {N : Set Y} {κ : Kernel Y X}
    (h : IsFiberwiseDisintegration s μ N κ) :
    (μ.map s) ⊗ₘ κ = μ.map (fun x ↦ (s x, x)) := by
  have : IsFiniteKernel κ := h.isFiniteKernel
  let S : (μ.map s).FiniteSpanningSetsIn {A : Set Y | MeasurableSet A} :=
    (μ.map s).toFiniteSpanningSetsIn
  have hpair : Measurable (fun x : X ↦ (s x, x)) := hs.prodMk measurable_id
  refine Measure.ext_of_generateFrom_of_iUnion
    (Set.image2 (· ×ˢ ·) {A : Set Y | MeasurableSet A} {B : Set X | MeasurableSet B})
    (fun n ↦ S.set n ×ˢ Set.univ) generateFrom_prod.symm isPiSystem_prod ?_
    (fun n ↦ ⟨S.set n, S.set_mem n, Set.univ, MeasurableSet.univ, rfl⟩) (fun n ↦ ?_) ?_
  · ext ⟨y, _⟩
    simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
    exact mem_iUnion.mp (S.spanning ▸ mem_univ y)
  · rw [Measure.compProd_apply_prod (S.set_mem n) MeasurableSet.univ]
    refine ne_of_lt ?_
    calc ∫⁻ y in S.set n, κ y Set.univ ∂(μ.map s)
      _ ≤ ∫⁻ _ in S.set n, (1 : ℝ≥0∞) ∂(μ.map s) := lintegral_mono fun y ↦ h.measure_univ_le_one y
      _ = (μ.map s) (S.set n) := by simp
      _ < ⊤ := S.finite n
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    rw [Measure.compProd_apply_prod hA hB, Measure.map_apply hpair (hA.prod hB)]
    have h_pre : (fun x : X ↦ (s x, x)) ⁻¹' (A ×ˢ B) = B ∩ s ⁻¹' A :=
      Set.ext fun _ ↦ by simp [and_comm]
    rw [h_pre, ← h.lintegral_apply_eq (hB.inter (hs hA)), ← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h.map_null] with y hyN
    have h_fib := h.fiber_compl_null_of_notMem hyN
    by_cases hyA : y ∈ A
    · rw [indicator_of_mem hyA]
      have h_sub₁ : (B ∩ s ⁻¹' A) \ B ⊆ (∅ : Set X) := fun _ hx ↦ absurd hx.1.1 hx.2
      have h_sub₂ : B \ (B ∩ s ⁻¹' A) ⊆ (s ⁻¹' {y})ᶜ := by
        intro x hx hsy
        have hsx : s x = y := mem_singleton_iff.mp hsy
        exact hx.2 ⟨hx.1, by simpa only [mem_preimage, hsx] using hyA⟩
      exact (measure_congr (ae_eq_set.mpr ⟨measure_mono_null h_sub₁ (measure_empty (μ := κ y)),
        measure_mono_null h_sub₂ h_fib⟩)).symm
    · rw [indicator_of_notMem hyA]
      symm
      have h_sub : B ∩ s ⁻¹' A ⊆ (s ⁻¹' {y})ᶜ := by
        intro x hx hsy
        have hsx : s x = y := mem_singleton_iff.mp hsy
        exact hyA (by simpa only [mem_preimage, hsx] using hx.2)
      exact measure_mono_null h_sub h_fib

/-- **Rohlin–Williams fiberwise disintegration (almost-everywhere uniqueness on standard Borel
spaces)**: if $(X, \mathscr{B}_X)$ is a standard Borel space, $s : X \to Y$ is measurable,
$\tau = s_* \mu$ is $\sigma$-finite, and $(N_1, \kappa_1)$ and $(N_2, \kappa_2)$ are two fiberwise
disintegrations of $\mu$ along $s$, then $\kappa_1 =^{\mathrm{ae}}_{s_* \mu} \kappa_2$. -/
theorem IsFiberwiseDisintegration.ae_eq {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] {s : X → Y} (hs : Measurable s) {μ : Measure X}
    [SigmaFinite (μ.map s)] {N₁ N₂ : Set Y} {κ₁ κ₂ : Kernel Y X}
    (h₁ : IsFiberwiseDisintegration s μ N₁ κ₁) (h₂ : IsFiberwiseDisintegration s μ N₂ κ₂) :
    κ₁ =ᵐ[μ.map s] κ₂ := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact Filter.Eventually.of_forall fun y ↦ Subsingleton.elim (κ₁ y) (κ₂ y)
  · have : IsFiniteKernel κ₁ := h₁.isFiniteKernel
    have : IsFiniteKernel κ₂ := h₂.isFiniteKernel
    let ρ : Measure (Y × X) := μ.map (fun x ↦ (s x, x))
    have h_pair : Measurable (fun x : X ↦ (s x, x)) := hs.prodMk measurable_id
    have hρ_fst : ρ.fst = μ.map s := Measure.map_map measurable_fst h_pair
    have : SigmaFinite ρ.fst := hρ_fst ▸ inferInstance
    have hae₁ := ρ.eq_sigmaFiniteCondKernel_of_measure_eq_compProd κ₁
      (hρ_fst ▸ h₁.compProd_eq_map hs)
    have hae₂ := ρ.eq_sigmaFiniteCondKernel_of_measure_eq_compProd κ₂
      (hρ_fst ▸ h₂.compProd_eq_map hs)
    rw [hρ_fst] at hae₁ hae₂
    exact hae₁.trans hae₂.symm

end Uniqueness

section Examples

/-- Lebesgue measure restricted to the compact unit interval $[0, 1] \subseteq \mathbb{R}$. -/
noncomputable def unitIntervalLebesgue : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `MeasureTheory.unitIntervalLebesgue`. -/
lemma unitIntervalLebesgue_def : unitIntervalLebesgue = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- `MeasureTheory.unitIntervalLebesgue` is a Borel probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_unitIntervalLebesgue :
    IsProbabilityMeasure unitIntervalLebesgue where
  measure_univ := by
    rw [unitIntervalLebesgue_def, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

/-- Product Lebesgue probability measure $\lambda|_{[0,1]} \otimes \lambda|_{[0,1]}$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def unitSquareLebesgue : Measure (ℝ × ℝ) :=
  unitIntervalLebesgue.prod unitIntervalLebesgue

/-- Definitional unfolding of `MeasureTheory.unitSquareLebesgue`. -/
lemma unitSquareLebesgue_def :
    unitSquareLebesgue = unitIntervalLebesgue.prod unitIntervalLebesgue := rfl

/-- `MeasureTheory.unitSquareLebesgue` is a Borel probability measure on $\mathbb{R}^2$. -/
instance isProbabilityMeasure_unitSquareLebesgue : IsProbabilityMeasure unitSquareLebesgue := by
  rw [unitSquareLebesgue_def]; infer_instance

/-- The unit-square Lebesgue probability measure is nonzero. -/
lemma unitSquareLebesgue_ne_zero : unitSquareLebesgue ≠ 0 :=
  IsProbabilityMeasure.ne_zero _

/-- The Markov kernel $y \mapsto \delta_y \otimes \lambda|_{[0,1]}$ from $\mathbb{R}$ to
$\mathbb{R} \times \mathbb{R}$, realized via `Kernel.id ×ₖ Kernel.const ℝ unitIntervalLebesgue`. -/
noncomputable def unitSquareFstKernel : Kernel ℝ (ℝ × ℝ) :=
  Kernel.id ×ₖ Kernel.const ℝ unitIntervalLebesgue

/-- Definitional unfolding of `MeasureTheory.unitSquareFstKernel`. -/
lemma unitSquareFstKernel_def :
    unitSquareFstKernel = Kernel.id ×ₖ Kernel.const ℝ unitIntervalLebesgue := rfl

/-- Evaluation of `MeasureTheory.unitSquareFstKernel` at $y \in \mathbb{R}$ as
$\delta_y \otimes \lambda|_{[0, 1]}$. -/
@[simp, grind =]
lemma unitSquareFstKernel_apply (y : ℝ) :
    unitSquareFstKernel y = (Measure.dirac y).prod unitIntervalLebesgue := by
  rw [unitSquareFstKernel_def, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]

/-- Positive witness: on $X = \mathbb{R} \times \mathbb{R}$ and $Y = \mathbb{R}$ with
$s = \mathrm{Prod.fst}$ and $\mu = \lambda|_{[0,1]} \otimes \lambda|_{[0,1]}$, the pair
$(\emptyset, (\delta_y \otimes \lambda|_{[0,1]})_{y \in \mathbb{R}})$ is a fiberwise disintegration
of $\mu$ along $\mathrm{Prod.fst}$. -/
lemma isFiberwiseDisintegration_unitSquare_fst :
    IsFiberwiseDisintegration (Prod.fst : ℝ × ℝ → ℝ) unitSquareLebesgue ∅ unitSquareFstKernel := by
  have h_map : unitSquareLebesgue.map Prod.fst = unitIntervalLebesgue := by
    rw [unitSquareLebesgue_def]
    exact Measure.fst_prod
  rw [isFiberwiseDisintegration_iff]
  refine ⟨MeasurableSet.empty, measure_empty, fun _ hy ↦ absurd hy (notMem_empty _),
    fun y _ ↦ ?_, fun B hB ↦ ?_⟩
  · rw [unitSquareFstKernel_apply]
    have hprob : IsProbabilityMeasure ((Measure.dirac y).prod unitIntervalLebesgue) :=
      inferInstance
    refine ⟨hprob, inferInstance, inferInstance, ?_⟩
    have h_compl : ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {y})ᶜ = ({y} : Set ℝ)ᶜ ×ˢ Set.univ :=
      Set.ext fun _ ↦ by simp
    rw [h_compl, Measure.prod_prod, Measure.dirac_apply' y (measurableSet_singleton y).compl]
    simp
  · rw [h_map]
    simp_rw [unitSquareFstKernel_apply]
    rw [unitSquareLebesgue_def, Measure.prod_apply hB]
    refine lintegral_congr fun y ↦ ?_
    rw [Measure.prod_apply hB, lintegral_dirac' _ (measurable_measure_prodMk_left hB)]

/-- Negative witness: for any nonzero measure $\mu$ on $X$ and any map $s : X \to Y$, the zero
kernel $(\emptyset, 0)$ is not a fiberwise disintegration of $\mu$ along $s$. -/
lemma not_isFiberwiseDisintegration_zero {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] (s : X → Y) {μ : Measure X} (hμ : μ ≠ 0) :
    ¬ IsFiberwiseDisintegration s μ ∅ (0 : Kernel Y X) := by
  rw [isFiberwiseDisintegration_iff]
  rintro ⟨-, -, -, -, h_rec⟩
  have h_univ := h_rec Set.univ MeasurableSet.univ
  simp only [zero_apply, lintegral_zero] at h_univ
  exact hμ (Measure.measure_univ_eq_zero.mp h_univ.symm)

/-- Concrete negative witness on $\mathbb{R} \times \mathbb{R}$: the zero kernel $(\emptyset, 0)$
is not a fiberwise disintegration of $\lambda|_{[0,1]} \otimes \lambda|_{[0,1]}$ along
$\mathrm{Prod.fst}$. -/
lemma not_isFiberwiseDisintegration_unitSquare_zero :
    ¬ IsFiberwiseDisintegration (Prod.fst : ℝ × ℝ → ℝ) unitSquareLebesgue ∅
        (0 : Kernel ℝ (ℝ × ℝ)) :=
  not_isFiberwiseDisintegration_zero Prod.fst unitSquareLebesgue_ne_zero

end Examples

end MeasureTheory
