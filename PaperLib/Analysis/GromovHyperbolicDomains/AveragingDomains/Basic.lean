module

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicSpace
public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Measure.Haar.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Weighted $L^s(\mu)$-Averaging Domains: Definition, Monotonicity, and Necessity

This module introduces weighted $L^s(\mu)$-averaging domains in pseudometric and finite-dimensional
real normed spaces, proves domain monotonicity of quasihyperbolic distance, and establishes the
necessity direction of the Staples (1989) / Liu--Ding (1999) / Ding--Nolder (2003) quasihyperbolic
integrability characterization for Muckenhoupt $A_r(\mu)$ weights ($1 < r$).

## Main declarations

- `MeasureTheory.IsLsAveraging`, `MeasureTheory.isLsAveraging_def`,
  `MeasureTheory.isLsAveraging_iff`, `MeasureTheory.IsLsAveraging.one_le`,
  `MeasureTheory.IsLsAveraging.measure_ne_top`, `MeasureTheory.IsLsAveraging.measure_lt_top`,
  `MeasureTheory.isLsAveraging_of_subsingleton`: weighted $L^s(\mu)$-averaging domain predicate
  and basic API.
- `Metric.quasihyperbolicEDist_mono_of_subset`, `Metric.quasihyperbolicDist_mono_of_subset`,
  `Metric.quasihyperbolicDist_mono_of_subset_of_isConnected`,
  `Metric.continuousOn_quasihyperbolicDist_right`: subset monotonicity and continuity of
  quasihyperbolic distance.
- `MeasureTheory.lintegral_quasihyperbolicDist_rpow_le_of_isLsAveraging`,
  `MeasureTheory.lintegral_quasihyperbolicDist_rpow_lt_top_of_isLsAveraging`: quantitative and
  qualitative necessity of $\int_\Omega k_\Omega(z, z_0)^s\,\mathrm{d}\nu(z) < \infty$ for bounded
  connected open proper $L^s(\nu)$-averaging domains with $\nu = w\,\mathrm{d}\mu$ and
  $w \in A_r(\mu)$ ($1 < r$), proved by testing truncations $u_N = \min(k_\Omega(\cdot, z_0), N)$
  with Gehring's reverse Hölder self-improvement and dyadic annuli on the unit ball.

## References

* Shusen Ding, Dylan Helliwell, Gavin Pandya, Arya Yae, *Further Study on Domains and
  Quasihyperbolic Distances*, arXiv:2207.08039 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Weighted $L^s(\mu)$-Averaging Domain Predicate -/

namespace MeasureTheory

section Predicate

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- A finite-measure domain $\Omega \subseteq E$ ($\mu(\Omega) < \infty$) is an
**$L^s(\mu)$-averaging domain** ($1 \le s$) if there exists $C > 0$ such that for every locally
integrable function $u : E \to \mathbb{R}$ on $\Omega$, the global $L^s(\mu)$-oscillation of $u$
about its average on $\Omega$ is bounded by $C$ times the supremum of its $L^s(\mu)$-oscillations
over open balls $B(c, r) \subseteq \Omega$. -/
def IsLsAveraging (μ : Measure E) (Ω : Set E) (s : ℝ) : Prop :=
  1 ≤ s ∧ μ Ω ≠ ∞ ∧ ∃ C : ℝ≥0, 0 < C ∧ ∀ u : E → ℝ, LocallyIntegrableOn u Ω μ →
    (⨍⁻ z in Ω, ‖u z - ⨍ y in Ω, u y ∂μ‖ₑ ^ s ∂μ) ^ (1 / s) ≤
      (C : ℝ≥0∞) * ⨆ (c : E) (r : ℝ) (_ : 0 < r) (_ : ball c r ⊆ Ω),
        (⨍⁻ z in ball c r, ‖u z - ⨍ y in ball c r, u y ∂μ‖ₑ ^ s ∂μ) ^ (1 / s)

/-- Definitional unfolding of `MeasureTheory.IsLsAveraging`. -/
theorem isLsAveraging_def (μ : Measure E) (Ω : Set E) (s : ℝ) :
    IsLsAveraging μ Ω s =
      (1 ≤ s ∧ μ Ω ≠ ∞ ∧ ∃ C : ℝ≥0, 0 < C ∧ ∀ u : E → ℝ, LocallyIntegrableOn u Ω μ →
        (⨍⁻ z in Ω, ‖u z - ⨍ y in Ω, u y ∂μ‖ₑ ^ s ∂μ) ^ (1 / s) ≤
          (C : ℝ≥0∞) * ⨆ (c : E) (r : ℝ) (_ : 0 < r) (_ : ball c r ⊆ Ω),
            (⨍⁻ z in ball c r, ‖u z - ⨍ y in ball c r, u y ∂μ‖ₑ ^ s ∂μ) ^ (1 / s)) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsLsAveraging`. -/
@[simp, grind =]
theorem isLsAveraging_iff {μ : Measure E} {Ω : Set E} {s : ℝ} :
    IsLsAveraging μ Ω s ↔
      1 ≤ s ∧ μ Ω ≠ ∞ ∧ ∃ C : ℝ≥0, 0 < C ∧ ∀ u : E → ℝ, LocallyIntegrableOn u Ω μ →
        (⨍⁻ z in Ω, ‖u z - ⨍ y in Ω, u y ∂μ‖ₑ ^ s ∂μ) ^ (1 / s) ≤
          (C : ℝ≥0∞) * ⨆ (c : E) (r : ℝ) (_ : 0 < r) (_ : ball c r ⊆ Ω),
            (⨍⁻ z in ball c r, ‖u z - ⨍ y in ball c r, u y ∂μ‖ₑ ^ s ∂μ) ^ (1 / s) :=
  Iff.rfl

/-- Any $L^s(\mu)$-averaging domain satisfies $1 \le s$. -/
theorem IsLsAveraging.one_le {μ : Measure E} {Ω : Set E} {s : ℝ} (h : IsLsAveraging μ Ω s) :
    1 ≤ s :=
  h.1

/-- Any $L^s(\mu)$-averaging set has finite measure `μ Ω ≠ ∞`. -/
theorem IsLsAveraging.measure_ne_top {μ : Measure E} {Ω : Set E} {s : ℝ}
    (h : IsLsAveraging μ Ω s) :
    μ Ω ≠ ∞ :=
  h.2.1

/-- Any $L^s(\mu)$-averaging set has finite measure `μ Ω < ∞`. -/
theorem IsLsAveraging.measure_lt_top {μ : Measure E} {Ω : Set E} {s : ℝ}
    (h : IsLsAveraging μ Ω s) :
    μ Ω < ∞ :=
  lt_top_iff_ne_top.mpr h.2.1

/-- On a subsingleton pseudometric space, every subset with finite measure is $L^s(\mu)$-averaging
for every $s \ge 1$. -/
theorem isLsAveraging_of_subsingleton [Subsingleton E] (μ : Measure E) (Ω : Set E) {s : ℝ}
    (hs : 1 ≤ s) (hΩ_top : μ Ω ≠ ∞) : IsLsAveraging μ Ω s := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  refine ⟨hs, hΩ_top, 1, one_pos, fun u _ ↦ ?_⟩
  rcases eq_or_ne (μ Ω) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0, ENNReal.zero_rpow_of_pos (by positivity : 0 < s⁻¹)]
  · have hzero : ∀ z : E, ‖u z - ⨍ y in Ω, u y ∂μ‖ₑ ^ s = 0 := fun z ↦ by
      rw [TauCeti.enorm_sub_setAverage_eq_zero_of_subsingleton z h0 hΩ_top,
        ENNReal.zero_rpow_of_pos hs0]
    simp [hzero, ENNReal.zero_rpow_of_pos (by positivity : 0 < s⁻¹)]

end Predicate

end MeasureTheory

/-! ### 2. Domain Monotonicity and Continuity of `Metric.quasihyperbolicDist` -/

namespace Metric

section Subsets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended quasihyperbolic distance is antitonic with respect to open domain inclusion: if
$D \subseteq G \subsetneq E$ are open subsets with $G^c \neq \emptyset$, then
$k_G^{\infty}(x, y) \le k_D^{\infty}(x, y)$ for all $x, y \in E$. -/
theorem quasihyperbolicEDist_mono_of_subset {D G : Set E} (hD : IsOpen D) (hG : IsOpen G)
    (hGc : Gᶜ.Nonempty) (hDG : D ⊆ G) (x y : E) :
    quasihyperbolicEDist G x y ≤ quasihyperbolicEDist D x y := by
  have hDc : Dᶜ.Nonempty := hGc.mono (compl_subset_compl.mpr hDG)
  rw [quasihyperbolicEDist_def]
  refine le_iInf fun γ ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ le_iInf fun hγ ↦ le_iInf fun hmem ↦ ?_
  have hmemG : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ G := fun t ht ↦ hDG (hmem t ht)
  have hintG := intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hG hGc hγ
    (uIcc_of_le (zero_le_one' ℝ) ▸ hmemG)
  have hintD := intervalIntegrable_quasihyperbolicSpeed_of_isPiecewiseC1On hD hDc hγ
    (uIcc_of_le (zero_le_one' ℝ) ▸ hmem)
  have hlen : quasihyperbolicLength G γ 0 1 ≤ quasihyperbolicLength D γ 0 1 := by
    rw [quasihyperbolicLength_def, quasihyperbolicLength_def]
    refine TauCeti.densityLength_le_densityLength hintG hintD
      (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoo_of_le (zero_le_one' ℝ)] at ht
    have hδD := boundaryDist_pos_of_isOpen hD hDc (hmem t (Ioo_subset_Icc_self ht))
    have hδ_le := Metric.infDist_le_infDist_of_subset (x := γ t) (compl_subset_compl.mpr hDG) hGc
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδD hδ_le) (norm_nonneg _)
  exact (quasihyperbolicEDist_le_quasihyperbolicLength h0 h1 hγ hmemG).trans
    (ENNReal.ofReal_le_ofReal hlen)

/-- Real-valued quasihyperbolic distance is antitonic with respect to open domain inclusion when
the smaller domain has finite extended quasihyperbolic distance between $x$ and $y$. -/
theorem quasihyperbolicDist_mono_of_subset {D G : Set E} (hD : IsOpen D) (hG : IsOpen G)
    (hGc : Gᶜ.Nonempty) (hDG : D ⊆ G) {x y : E} (hfin : quasihyperbolicEDist D x y ≠ ⊤) :
    quasihyperbolicDist G x y ≤ quasihyperbolicDist D x y := by
  rw [quasihyperbolicDist_def, quasihyperbolicDist_def]
  exact ENNReal.toReal_mono hfin (quasihyperbolicEDist_mono_of_subset hD hG hGc hDG x y)

/-- Real-valued quasihyperbolic distance is antitonic with respect to open domain inclusion
whenever the smaller domain $D$ is connected. -/
theorem quasihyperbolicDist_mono_of_subset_of_isConnected {D G : Set E} (hD : IsOpen D)
    (hD_conn : IsConnected D) (hG : IsOpen G) (hGc : Gᶜ.Nonempty) (hDG : D ⊆ G) {x y : E}
    (hx : x ∈ D) (hy : y ∈ D) :
    quasihyperbolicDist G x y ≤ quasihyperbolicDist D x y :=
  quasihyperbolicDist_mono_of_subset hD hG hGc hDG
    (quasihyperbolicEDist_lt_top hD hD_conn (hGc.mono (compl_subset_compl.mpr hDG)) hx hy).ne

/-- Continuity of $z \mapsto k_\Omega(z, z_0)$ on a connected open proper domain $\Omega$ for
fixed $z_0 \in \Omega$. -/
theorem continuousOn_quasihyperbolicDist_right {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_compl : Ωᶜ.Nonempty) {z₀ : E} (hz₀ : z₀ ∈ Ω) :
    ContinuousOn (fun z ↦ quasihyperbolicDist Ω z z₀) Ω := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  have hδ : 0 < boundaryDist Ω z := boundaryDist_pos_of_isOpen hΩ_open hΩ_compl hz
  refine ⟨min (boundaryDist Ω z / 2) (ε * boundaryDist Ω z / 2),
    lt_min (half_pos hδ) (half_pos (mul_pos hε hδ)), fun w hw hwd ↦ ?_⟩
  have hwd_lt : dist z w < boundaryDist Ω z := by
    rw [dist_comm]; exact (hwd.trans_le (min_le_left _ _)).trans (half_lt_self hδ)
  have hden : boundaryDist Ω z / 2 < boundaryDist Ω z - dist z w := by
    rw [dist_comm]; linarith [hwd.trans_le (min_le_left _ _)]
  have hk_lt : quasihyperbolicDist Ω z w < ε := by
    calc quasihyperbolicDist Ω z w
      _ ≤ dist z w / (boundaryDist Ω z - dist z w) :=
          quasihyperbolicDist_le_div_of_dist_lt_boundaryDist hΩ_open hΩ_compl hz hwd_lt
      _ ≤ dist z w / (boundaryDist Ω z / 2) :=
          div_le_div_of_nonneg_left dist_nonneg (half_pos hδ) hden.le
      _ < (ε * boundaryDist Ω z / 2) / (boundaryDist Ω z / 2) := by
          gcongr; rw [dist_comm]; exact hwd.trans_le (min_le_right _ _)
      _ = ε := by field_simp [hδ.ne']
  have htri1 := quasihyperbolicDist_triangle hΩ_open hΩ_conn hΩ_compl hw hz hz₀
  have htri2 := quasihyperbolicDist_triangle hΩ_open hΩ_conn hΩ_compl hz hw hz₀
  rw [quasihyperbolicDist_comm Ω w z] at htri1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Subsets

end Metric

/-! ### 3. Weighted Measure Preliminaries and Ball Logarithm Integrability -/

namespace MeasureTheory

section Helpers

/-- Any type containing a nonempty proper subset is nontrivial. -/
theorem nontrivial_of_nonempty_of_compl_nonempty {E : Type*} {Ω : Set E}
    (hΩ : Ω.Nonempty) (hΩc : Ωᶜ.Nonempty) : Nontrivial E := by
  obtain ⟨x, hx⟩ := hΩ; obtain ⟨y, hy⟩ := hΩc; exact ⟨⟨x, y, fun h ↦ hy (h ▸ hx)⟩⟩

/-- Every weighted measure $\mu.withDensity\,w$ associated with a Muckenhoupt $A_r(\mu)$ weight
($1 < r$) on a finite-dimensional real normed space is locally finite. -/
theorem isLocallyFiniteMeasure_withDensity_of_isMuckenhouptWeight {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℝ} (hr : 1 < r)
    {w : E → ℝ≥0∞} (hw : IsMuckenhouptWeight μ r w) :
    IsLocallyFiniteMeasure (μ.withDensity w) :=
  ⟨fun x ↦ ⟨ball x 1, isOpen_ball.mem_nhds (mem_ball_self zero_lt_one),
    hw.withDensity_ball_lt_top hr zero_lt_one measure_ball_lt_top⟩⟩

/-- Triangle-inequality $L^s$-oscillation bound about the set average of `f` on `S` compared to any
constant `c : ℝ`. -/
theorem rpow_setLAverage_sub_setAverage_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (S : Set E) (hS_top : μ S ≠ ∞) {s : ℝ} (hs : 1 ≤ s) (f : E → ℝ)
    (hf : AEStronglyMeasurable f (μ.restrict S)) (c : ℝ) :
    (⨍⁻ z in S, ‖f z - ⨍ y in S, f y ∂μ‖ₑ ^ s ∂μ) ^ (1 / s) ≤
      2 * (⨍⁻ z in S, ‖f z - c‖ₑ ^ s ∂μ) ^ (1 / s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rcases eq_or_ne (μ S) 0 with hS0 | hS0
  · simp [Measure.restrict_eq_zero.2 hS0, one_div,
      ENNReal.zero_rpow_of_pos (by positivity : 0 < s⁻¹)]
  have hp0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs0).ne'
  have hsub := TauCeti.eLpNorm_sub_setAverage_le (f := f) (μ := μ) (s := S) hS_top
    (ENNReal.one_le_ofReal.mpr hs) c
  have hm1 : AEStronglyMeasurable (fun x ↦ f x - ⨍ y in S, f y ∂μ) (μ.restrict S) :=
    hf.sub aestronglyMeasurable_const
  have hm2 : AEStronglyMeasurable (fun x ↦ f x - c) (μ.restrict S) :=
    hf.sub aestronglyMeasurable_const
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hm1,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hm2,
    ENNReal.toReal_ofReal hs0.le] at hsub
  have hscale : ∀ g : E → ℝ, (⨍⁻ z in S, ‖g z‖ₑ ^ s ∂μ) ^ (1 / s) =
      (μ S) ^ (-(1 / s)) * (∫⁻ z in S, ‖g z‖ₑ ^ s ∂μ) ^ (1 / s) := fun g ↦ by
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.inv_rpow, ← ENNReal.rpow_neg]
  rw [hscale, hscale, mul_left_comm]
  exact mul_le_mul_right hsub _

/-- Summability of `(k + 1) ^ α * q ^ k` for `0 ≤ q < 1` and any real exponent `α`. -/
theorem summable_nat_add_one_rpow_mul_pow {α q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ α) * q ^ k) := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [zero_pow (by simpa using hk : k ≠ 0)]
  let N : ℕ := Nat.ceil (max α 0)
  have hpow := summable_pow_mul_geometric_of_norm_lt_one N (R := ℝ)
    (by rwa [Real.norm_eq_abs, abs_of_pos hq_pos])
  have hN_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ N) * q ^ k) := by
    refine (((summable_nat_add_iff 1).mpr hpow).mul_right q⁻¹).congr fun k ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc, mul_assoc,
      mul_inv_cancel₀ hq_pos.ne', mul_one]
  refine hN_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_pos.le _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hk1 ((le_max_left α 0).trans (Nat.le_ceil _))

/-- Mean-value bound `a ^ d - b ^ d ≤ d * (a - b)` for `0 ≤ b ≤ a ≤ 1`. -/
theorem pow_sub_pow_le_mul_sub_of_le_one {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (d : ℕ) :
    a ^ d - b ^ d ≤ (d : ℝ) * (a - b) := by
  induction d with
  | zero => simp
  | succ d _ =>
    have h1 : a ^ (d + 1) - b ^ (d + 1) = a * (a ^ d - b ^ d) + (a - b) * b ^ d := by ring
    have hnonneg : 0 ≤ a ^ d - b ^ d := sub_nonneg.mpr (pow_le_pow_left₀ hb hba d)
    have ht1 := mul_le_mul_of_nonneg_right ha hnonneg
    have hbd : b ^ d ≤ 1 := pow_le_one₀ hb (hba.trans ha)
    have ht2 := mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr hba)
    rw [h1, Nat.cast_add, Nat.cast_one]; linarith

/-- Every bounded open proper domain $\Omega \subsetneq E$ containing $z_0$ has positive finite
weighted measure $0 < (\mu.withDensity\,w)(\Omega) < \infty$ for $w \in A_r(\mu)$ ($1 < r$). -/
theorem set_ball_subset_of_isOpen_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} {r : ℝ} {w : E → ℝ≥0∞}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_compl : Ωᶜ.Nonempty)
    (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w) {z₀ : E} (hz₀ : z₀ ∈ Ω) :
    0 < (μ.withDensity w) Ω ∧ (μ.withDensity w) Ω < ∞ := by
  have : Nontrivial E := nontrivial_of_nonempty_of_compl_nonempty ⟨z₀, hz₀⟩ hΩ_compl
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀
  obtain ⟨R, hR, hΩ_sub⟩ := hΩ_bdd.subset_ball_lt 0 z₀
  exact ⟨(hw.withDensity_ball_pos (measure_ball_pos μ z₀ hδ)).trans_le (measure_mono hball_sub),
    (measure_mono hΩ_sub).trans_lt (hw.withDensity_ball_lt_top hr hR measure_ball_lt_top)⟩

private lemma lintegral_ball_zero_one_neg_log_rpow_lt_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 ≤ α) :
    ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (-Real.log (1 - ‖x‖)) ^ α ∂μ < ⊤ := by
  let r : ℕ → ℝ := fun k ↦ 1 - (2 : ℝ)⁻¹ ^ k
  have hr_nn : ∀ k : ℕ, 0 ≤ r k := fun k ↦ by
    have hle : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [r]; linarith
  have hr_lt : ∀ k : ℕ, r k < 1 := fun k ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    dsimp [r]; linarith
  have hr_mono : ∀ k : ℕ, r k ≤ r (k + 1) := fun k ↦ by
    have hle : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    dsimp [r]; linarith
  let A : ℕ → Set E := fun k ↦ ball (0 : E) (r (k + 1)) \ ball (0 : E) (r k)
  have hcov : ball (0 : E) 1 ⊆ ⋃ k : ℕ, A k := by
    classical
    intro x hx
    rw [mem_ball_zero_iff] at hx
    have htend : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hex : ∃ k : ℕ, ‖x‖ < r (k + 1) := by
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr hx))).exists
      exact ⟨k, by dsimp [r]; linarith⟩
    refine mem_iUnion.mpr ⟨Nat.find hex, mem_sdiff_of_mem (mem_ball_zero_iff.mpr
      (Nat.find_spec hex)) ?_⟩
    rw [mem_ball_zero_iff, not_lt]
    cases h : Nat.find hex with
    | zero => simp [r]
    | succ m => exact not_lt.mp (Nat.find_min hex (h ▸ Nat.lt_succ_self m))
  have hmeasA : ∀ k : ℕ, μ (A k) ≤
      ENNReal.ofReal ((finrank ℝ E : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)) * μ (ball (0 : E) 1) := fun k ↦ by
    rw [measure_sdiff (ball_subset_ball (hr_mono k)) measurableSet_ball.nullMeasurableSet
      (measure_ball_lt_top (μ := μ)).ne, Measure.addHaar_ball μ 0 (hr_nn (k + 1)),
      Measure.addHaar_ball μ 0 (hr_nn k), ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
      ← ENNReal.ofReal_sub _ (pow_nonneg (hr_nn k) _)]
    have hrd : r (k + 1) - r k = (2 : ℝ)⁻¹ ^ (k + 1) := by dsimp [r]; rw [pow_succ]; ring
    have hpow := (pow_sub_pow_le_mul_sub_of_le_one (hr_nn k) (hr_mono k) (hr_lt (k + 1)).le
      (finrank ℝ E)).trans_eq (by rw [hrd])
    gcongr
  have hterm : ∀ k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (-Real.log (1 - ‖x‖)) ^ α ∂μ ≤
      ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α *
        ((finrank ℝ E : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))) * μ (ball (0 : E) 1) := fun k ↦ by
    have hpt : ∀ x ∈ A k, ENNReal.ofReal (-Real.log (1 - ‖x‖)) ^ α ≤
        ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α) := fun x hx ↦ by
      have h1x : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - ‖x‖ := by
        have hlt := mem_ball_zero_iff.mp hx.1
        dsimp [r] at hlt; linarith
      have hlog : -Real.log (1 - ‖x‖) ≤ (k + 1 : ℝ) * Real.log 2 := by
        have h := Real.log_le_log (by positivity) h1x
        rw [Real.log_pow, Real.log_inv] at h
        push_cast at h; linarith
      rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg one_le_two))
        hα]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hlog) hα
    calc ∫⁻ x in A k, ENNReal.ofReal (-Real.log (1 - ‖x‖)) ^ α ∂μ
      _ ≤ ∫⁻ _ in A k, ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α) ∂μ :=
          setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α) * μ (A k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α) *
            (ENNReal.ofReal ((finrank ℝ E : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)) * μ (ball (0 : E) 1)) :=
          mul_le_mul_right (hmeasA k) _
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg
            (mul_nonneg (by positivity) (Real.log_nonneg one_le_two)) _)]
  have hsum_real : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) * Real.log 2) ^ α *
      ((finrank ℝ E : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))) := by
    have hs := summable_nat_add_one_rpow_mul_pow (α := α) (q := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)
    have heq : (fun k : ℕ ↦ ((k + 1 : ℝ) * Real.log 2) ^ α *
        ((finrank ℝ E : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))) =
        fun k : ℕ ↦ (Real.log 2 ^ α * (finrank ℝ E : ℝ) * (2 : ℝ)⁻¹) *
          ((k + 1 : ℝ) ^ α * (2 : ℝ)⁻¹ ^ k) := by
      ext k; rw [Real.mul_rpow (by positivity) (Real.log_nonneg one_le_two), pow_succ']; ring
    rw [heq]; exact hs.mul_left _
  have hsum_top : (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α *
      ((finrank ℝ E : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_lt_top
  calc ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (-Real.log (1 - ‖x‖)) ^ α ∂μ
    _ ≤ ∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal (-Real.log (1 - ‖x‖)) ^ α ∂μ :=
        lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (-Real.log (1 - ‖x‖)) ^ α ∂μ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α *
          ((finrank ℝ E : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1))) * μ (ball (0 : E) 1) :=
        tsum_le_tsum hterm
    _ = (∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℝ) * Real.log 2) ^ α *
          ((finrank ℝ E : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)))) * μ (ball (0 : E) 1) :=
        ENNReal.tsum_mul_right
    _ < ⊤ := ENNReal.mul_lt_top hsum_top measure_ball_lt_top

private lemma setLAverage_ball_neg_log_rpow_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (c : E) {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ) :
    ⨍⁻ z in ball c ρ, ENNReal.ofReal (-Real.log (1 - dist z c / ρ)) ^ α ∂μ =
      ⨍⁻ x in ball (0 : E) 1, ENNReal.ofReal (-Real.log (1 - ‖x‖)) ^ α ∂μ := by
  let e : E ≃ᵐ E :=
    ((Homeomorph.smul (Units.mk0 ρ hρ.ne')).trans (Homeomorph.addLeft c)).toMeasurableEquiv
  have he_app : ∀ x : E, e x = c + ρ • x := fun _ ↦ rfl
  let a : ℝ≥0∞ := ENNReal.ofReal |(ρ ^ finrank ℝ E)⁻¹|
  have ha0 : a ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hρ.ne')))).ne'
  have hmap : μ.map e = a • μ := by
    have hcomp : ⇑e = (fun y : E ↦ c + y) ∘ (fun x : E ↦ ρ • x) := rfl
    have hadd : Continuous (fun y : E ↦ c + y) := continuous_const.add continuous_id
    rw [hcomp, ← Measure.map_map hadd.measurable (continuous_const_smul ρ).measurable,
      Measure.map_addHaar_smul μ hρ.ne', Measure.map_smul _ hadd.measurable.aemeasurable,
      map_add_left_eq_self μ c]
  have hpre : e ⁻¹' ball c ρ = ball (0 : E) 1 := by
    ext x
    simp only [mem_preimage, mem_ball, he_app, dist_self_add_left, norm_smul,
      Real.norm_of_nonneg hρ.le, dist_zero_right]
    exact mul_lt_iff_lt_one_right hρ
  have hcomp_eq : (fun x : E ↦ ENNReal.ofReal (-Real.log (1 - dist (e x) c / ρ)) ^ α) =
      fun x : E ↦ ENNReal.ofReal (-Real.log (1 - ‖x‖)) ^ α := by
    ext x
    simp only [he_app, dist_self_add_left, norm_smul, Real.norm_of_nonneg hρ.le]
    rw [mul_div_cancel_left₀ _ hρ.ne']
  rw [← hpre, ← hcomp_eq]
  exact (TauCeti.setLAverage_comp_preimage_of_map_eq_smul hmap ha0 ENNReal.ofReal_ne_top
    (fun z ↦ ENNReal.ofReal (-Real.log (1 - dist z c / ρ)) ^ α) (ball c ρ)).symm

private lemma rpow_setLAverage_ball_truncated_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} {s r q : ℝ} {C_RH : ℝ≥0} {w : E → ℝ≥0∞}
    {z₀ : E} (hs : 1 ≤ s) (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_compl : Ωᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w) (hq : 1 < q)
    (hRH : IsReverseHolderWith μ q C_RH w) (hz₀ : z₀ ∈ Ω)
    (hk_cont : ContinuousOn (fun z ↦ quasihyperbolicDist Ω z z₀) Ω) (N : ℕ) (c : E) {ρ : ℝ}
    (hρ : 0 < ρ) (hB_sub : ball c ρ ⊆ Ω) :
    (⨍⁻ z in ball c ρ, ‖min (quasihyperbolicDist Ω z z₀) (N : ℝ) -
        ⨍ y in ball c ρ, min (quasihyperbolicDist Ω y z₀) (N : ℝ) ∂(μ.withDensity w)‖ₑ ^ s
      ∂(μ.withDensity w)) ^ (1 / s) ≤
      2 * ((C_RH : ℝ≥0∞) * (⨍⁻ x in ball (0 : E) 1,
        ENNReal.ofReal (-Real.log (1 - ‖x‖)) ^ (s * (q / (q - 1))) ∂μ) ^
        (1 / (q / (q - 1)))) ^ (1 / s) := by
  let ν := μ.withDensity w
  let q' : ℝ := q / (q - 1)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'_pos : 0 < q' := div_pos hq0 (sub_pos.mpr hq)
  have hconj : q'.HolderConjugate q := ((Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl).symm
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  let M_log : ℝ≥0∞ :=
    (⨍⁻ x in ball (0 : E) 1, ENNReal.ofReal (-Real.log (1 - ‖x‖)) ^ (s * q') ∂μ) ^ (1 / q')
  let u : E → ℝ := fun z ↦ min (quasihyperbolicDist Ω z z₀) (N : ℝ)
  have hu_cont : ContinuousOn u Ω :=
    (continuous_id.min continuous_const).comp_continuousOn hk_cont
  have hc : c ∈ Ω := hB_sub (mem_ball_self hρ)
  have hρ_le : ρ ≤ boundaryDist Ω c := by
    rw [boundaryDist_def, le_infDist hΩ_compl]
    intro y hy; by_contra! hlt; exact hy (hB_sub (mem_ball_comm.mp hlt))
  have hB_top : ν (ball c ρ) ≠ ∞ := (hw.withDensity_ball_lt_top hr hρ measure_ball_lt_top).ne
  have hμB_pos : 0 < μ (ball c ρ) := measure_ball_pos μ c hρ
  have hμB_top : μ (ball c ρ) ≠ ∞ := measure_ball_lt_top.ne
  have hstep1 := rpow_setLAverage_sub_setAverage_le ν (ball c ρ) hB_top hs u
    ((hu_cont.mono hB_sub).aestronglyMeasurable measurableSet_ball) (u c)
  let φ : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (-Real.log (1 - dist z c / ρ))
  have hφ_meas : Measurable φ := by fun_prop
  have hpt : ∀ z ∈ ball c ρ, ‖u z - u c‖ₑ ^ s ≤ φ z ^ s := fun z hz ↦ by
    have hz_mem : z ∈ Ω := hB_sub hz
    have hzc : dist c z < boundaryDist Ω c := by
      rw [dist_comm]; exact (mem_ball.mp hz).trans_le hρ_le
    have hmin_lip : |u z - u c| ≤ |quasihyperbolicDist Ω z z₀ - quasihyperbolicDist Ω c z₀| :=
      (abs_min_sub_min_le_max (quasihyperbolicDist Ω z z₀) (N : ℝ)
        (quasihyperbolicDist Ω c z₀) (N : ℝ)).trans_eq (by simp)
    have htri1 := quasihyperbolicDist_triangle hΩ_open hΩ_conn hΩ_compl hz_mem hc hz₀
    have htri2 := quasihyperbolicDist_triangle hΩ_open hΩ_conn hΩ_compl hc hz_mem hz₀
    rw [quasihyperbolicDist_comm Ω c z] at htri2
    have hk_diff : |quasihyperbolicDist Ω z z₀ - quasihyperbolicDist Ω c z₀| ≤
        quasihyperbolicDist Ω c z := by
      rw [quasihyperbolicDist_comm Ω c z, abs_le]; constructor <;> linarith
    have hk_log : quasihyperbolicDist Ω c z ≤ -Real.log (1 - dist z c / ρ) := by
      have hk_bd := quasihyperbolicDist_le_neg_log_of_dist_lt_boundaryDist hΩ_open hΩ_compl hc hzc
      have hle1 : 1 - dist z c / ρ ≤ 1 - dist c z / boundaryDist Ω c := by
        rw [dist_comm z c]; gcongr
      exact hk_bd.trans (neg_le_neg (Real.log_le_log (sub_pos.mpr ((div_lt_one hρ).mpr
        (mem_ball.mp hz))) hle1))
    refine ENNReal.rpow_le_rpow ?_ hs0.le
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hmin_lip.trans (hk_diff.trans hk_log))
  have hwd : ∫⁻ z in ball c ρ, φ z ^ s ∂ν = ∫⁻ z in ball c ρ, φ z ^ s * w z ∂μ := by
    rw [setLIntegral_withDensity_eq_lintegral_mul₀ hw.1 (hφ_meas.pow_const s).aemeasurable
      measurableSet_ball]
    exact lintegral_congr fun z ↦ mul_comm _ _
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (ball c ρ)) hconj
    (hφ_meas.pow_const s).aemeasurable hw.1.restrict
  have hφ_pow : (∫⁻ z in ball c ρ, (φ z ^ s) ^ q' ∂μ) ^ (1 / q') =
      μ (ball c ρ) ^ (1 / q') * (⨍⁻ z in ball c ρ, φ z ^ (s * q') ∂μ) ^ (1 / q') := by
    rw [show (fun z ↦ (φ z ^ s) ^ q') = fun z ↦ φ z ^ (s * q') by
      ext z; rw [← ENNReal.rpow_mul], ← measure_mul_setLAverage _ hμB_top,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hw_pow : (∫⁻ z in ball c ρ, w z ^ q ∂μ) ^ (1 / q) ≤
      (C_RH : ℝ≥0∞) * μ (ball c ρ) ^ (1 / q - 1) * ν (ball c ρ) := by
    rw [← measure_mul_setLAverage _ hμB_top, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    calc μ (ball c ρ) ^ (1 / q) * (⨍⁻ z in ball c ρ, w z ^ q ∂μ) ^ (1 / q)
      _ ≤ μ (ball c ρ) ^ (1 / q) * ((C_RH : ℝ≥0∞) * ⨍⁻ z in ball c ρ, w z ∂μ) :=
          mul_le_mul_right ((isReverseHolderWith_iff.mp hRH) c hρ) _
      _ = (C_RH : ℝ≥0∞) * (μ (ball c ρ) ^ (1 / q) * (μ (ball c ρ))⁻¹) *
            ∫⁻ z in ball c ρ, w z ∂μ := by rw [setLAverage_eq, ENNReal.div_eq_inv_mul]; ring
      _ = (C_RH : ℝ≥0∞) * μ (ball c ρ) ^ (1 / q - 1) * ν (ball c ρ) := by
          rw [withDensity_apply _ measurableSet_ball, ← ENNReal.rpow_neg_one,
            ← ENNReal.rpow_add _ _ hμB_pos.ne' hμB_top, sub_eq_add_neg]
  have hprod : ∫⁻ z in ball c ρ, ‖u z - u c‖ₑ ^ s ∂ν ≤ (C_RH : ℝ≥0∞) * M_log * ν (ball c ρ) := by
    refine (setLIntegral_mono_ae' measurableSet_ball (.of_forall hpt)).trans (hwd ▸ hhold.trans ?_)
    rw [hφ_pow, setLAverage_ball_neg_log_rpow_eq μ c hρ (s * q')]
    calc (μ (ball c ρ) ^ (1 / q') * M_log) * (∫⁻ z in ball c ρ, w z ^ q ∂μ) ^ (1 / q)
      _ ≤ (μ (ball c ρ) ^ (1 / q') * M_log) *
            ((C_RH : ℝ≥0∞) * μ (ball c ρ) ^ (1 / q - 1) * ν (ball c ρ)) :=
          mul_le_mul_right hw_pow _
      _ = (C_RH : ℝ≥0∞) * M_log * (μ (ball c ρ) ^ (1 / q') * μ (ball c ρ) ^ (1 / q - 1)) *
            ν (ball c ρ) := by ring
      _ = (C_RH : ℝ≥0∞) * M_log * ν (ball c ρ) := by
          rw [← ENNReal.rpow_add _ _ hμB_pos.ne' hμB_top,
            show 1 / q' + (1 / q - 1) = (1 / q' + 1 / q) - 1 by ring]
          simp only [one_div]; rw [hconj.inv_add_inv_eq_one, sub_self, ENNReal.rpow_zero, mul_one]
  exact hstep1.trans (mul_le_mul_right (ENNReal.rpow_le_rpow
    (by rw [setLAverage_eq]; exact ENNReal.div_le_of_le_mul hprod) (by positivity)) 2)

end Helpers

/-! ### 4. Necessity of Quasihyperbolic Integrability -/

section Necessity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma truncated_quasihyperbolic_lintegral_le {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {s r : ℝ} {w : E → ℝ≥0∞} {z₀ : E} (hs : 1 ≤ s) (hΩ_open : IsOpen Ω)
    (hΩ_compl : Ωᶜ.Nonempty) (hr : 1 < r)
    (hw : IsMuckenhouptWeight μ r w) (hz₀ : z₀ ∈ Ω)
    (hνΩ_pos : 0 < (μ.withDensity w) Ω) (hνΩ_top : (μ.withDensity w) Ω < ∞)
    (hk_cont : ContinuousOn (fun z ↦ quasihyperbolicDist Ω z z₀) Ω)
    {C_avg : ℝ≥0} {M_ball : ℝ≥0∞} (hM_ball_top : M_ball < ⊤)
    (hu_osc : ∀ N : ℕ,
      (⨍⁻ z in Ω, ‖min (quasihyperbolicDist Ω z z₀) (N : ℝ) -
          ⨍ y in Ω, min (quasihyperbolicDist Ω y z₀) (N : ℝ) ∂(μ.withDensity w)‖ₑ ^ s
        ∂(μ.withDensity w)) ^ (1 / s) ≤ (C_avg : ℝ≥0∞) * M_ball) :
    ∃ K : ℝ≥0, 0 < K ∧
      ∀ N : ℕ, ∫⁻ z in Ω, ENNReal.ofReal (min (quasihyperbolicDist Ω z z₀) (N : ℝ)) ^ s
        ∂(μ.withDensity w) ≤ K := by
  have : Nontrivial E := nontrivial_of_nonempty_of_compl_nonempty ⟨z₀, hz₀⟩ hΩ_compl
  have : IsLocallyFiniteMeasure (μ.withDensity w) :=
    isLocallyFiniteMeasure_withDensity_of_isMuckenhouptWeight hr hw
  let ν := μ.withDensity w
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  let u : ℕ → E → ℝ := fun N z ↦ min (quasihyperbolicDist Ω z z₀) (N : ℝ)
  have hu_cont : ∀ N : ℕ, ContinuousOn (u N) Ω := fun N ↦
    (continuous_id.min continuous_const).comp_continuousOn hk_cont
  have hδ₀ : 0 < boundaryDist Ω z₀ := boundaryDist_pos_of_isOpen hΩ_open hΩ_compl hz₀
  let B₀ : Set E := ball z₀ (boundaryDist Ω z₀ / 2)
  have hB₀_sub : B₀ ⊆ Ω := fun z hz ↦ by
    rw [mem_ball, dist_comm] at hz
    by_contra hnot
    exact (boundaryDist_le_dist_of_notMem hnot).not_gt (hz.trans (half_lt_self hδ₀))
  have hB₀_pos : ν B₀ ≠ 0 :=
    (hw.withDensity_ball_pos (measure_ball_pos μ z₀ (half_pos hδ₀))).ne'
  have hB₀_avg : ∀ N : ℕ, ‖⨍ y in B₀, u N y ∂ν‖ₑ ≤ 1 := fun N ↦ by
    refine (TauCeti.enorm_setAverage_le_setLAverage ν (u N) B₀).trans ?_
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul <|
      (setLIntegral_mono_ae' measurableSet_ball (.of_forall fun z hz ↦ ?_)).trans_eq
        (by rw [setLIntegral_one, one_mul])
    have hk1 : quasihyperbolicDist Ω z₀ z ≤ 1 := by
      have hz_lt : dist z₀ z < boundaryDist Ω z₀ := by
        rw [mem_ball, dist_comm] at hz; exact hz.trans (half_lt_self hδ₀)
      have hden : boundaryDist Ω z₀ / 2 ≤ boundaryDist Ω z₀ - dist z₀ z := by
        rw [mem_ball, dist_comm] at hz; linarith
      calc quasihyperbolicDist Ω z₀ z
        _ ≤ dist z₀ z / (boundaryDist Ω z₀ - dist z₀ z) :=
            quasihyperbolicDist_le_div_of_dist_lt_boundaryDist hΩ_open hΩ_compl hz₀ hz_lt
        _ ≤ (boundaryDist Ω z₀ / 2) / (boundaryDist Ω z₀ / 2) :=
            div_le_div₀ (half_pos hδ₀).le (by rw [mem_ball, dist_comm] at hz; exact hz.le)
              (half_pos hδ₀) hden
        _ = 1 := div_self (half_pos hδ₀).ne'
    rw [Real.eNorm_eq_ofReal (le_min (quasihyperbolicDist_nonneg _ _ _) (Nat.cast_nonneg N)),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans
      (quasihyperbolicDist_comm Ω z₀ z ▸ hk1))
  let A_0 : ℝ≥0∞ := 1 + (ν Ω / ν B₀) * ((C_avg : ℝ≥0∞) * M_ball)
  have hA_0_top : A_0 < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top
    (ENNReal.div_lt_top hνΩ_top.ne hB₀_pos) (ENNReal.mul_lt_top ENNReal.coe_lt_top hM_ball_top)⟩
  have havg_Ω_le : ∀ N : ℕ, ‖⨍ y in Ω, u N y ∂ν‖ₑ ≤ A_0 := fun N ↦ by
    have hdiff : ‖(⨍ y in B₀, u N y ∂ν) - ⨍ y in Ω, u N y ∂ν‖ₑ ≤
        (ν Ω / ν B₀) * ((C_avg : ℝ≥0∞) * M_ball) := by
      refine (TauCeti.enorm_setAverage_sub_le_of_subset hB₀_sub hB₀_pos hνΩ_top.ne
        (((hu_cont N).mono hB₀_sub).aestronglyMeasurable measurableSet_ball) _).trans
          (mul_le_mul_right ?_ _)
      have hrpow := TauCeti.rpow_laverage_le_laverage_rpow (μ := ν.restrict Ω)
        (u := fun z ↦ ‖u N z - ⨍ y in Ω, u N y ∂ν‖ₑ) hs
      calc ⨍⁻ z in Ω, ‖u N z - ⨍ y in Ω, u N y ∂ν‖ₑ ∂ν
        _ = ((⨍⁻ z in Ω, ‖u N z - ⨍ y in Ω, u N y ∂ν‖ₑ ∂ν) ^ s) ^ (1 / s) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
        _ ≤ (⨍⁻ z in Ω, ‖u N z - ⨍ y in Ω, u N y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s) :=
            ENNReal.rpow_le_rpow hrpow (by positivity)
        _ ≤ (C_avg : ℝ≥0∞) * M_ball := hu_osc N
    calc ‖⨍ y in Ω, u N y ∂ν‖ₑ
      _ = ‖(⨍ y in B₀, u N y ∂ν) - ((⨍ y in B₀, u N y ∂ν) - ⨍ y in Ω, u N y ∂ν)‖ₑ := by
          congr 1; abel
      _ ≤ ‖⨍ y in B₀, u N y ∂ν‖ₑ + ‖(⨍ y in B₀, u N y ∂ν) - ⨍ y in Ω, u N y ∂ν‖ₑ := eNorm_sub_le
      _ ≤ A_0 := add_le_add (hB₀_avg N) hdiff
  let K_enn : ℝ≥0∞ := (2 : ℝ≥0∞) ^ s * ν Ω * (((C_avg : ℝ≥0∞) * M_ball) ^ s + A_0 ^ s) + 1
  have hK_top : K_enn < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs0.le ENNReal.ofNat_ne_top) hνΩ_top)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg hs0.le
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hM_ball_top.ne),
      ENNReal.rpow_lt_top_of_nonneg hs0.le hA_0_top.ne⟩), ENNReal.one_lt_top⟩
  refine ⟨K_enn.toNNReal, ENNReal.toNNReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one le_add_self))
    hK_top.ne, fun N ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK_top.ne]
  have hosc_int : ∫⁻ z in Ω, ‖u N z - ⨍ y in Ω, u N y ∂ν‖ₑ ^ s ∂ν ≤
      ν Ω * ((C_avg : ℝ≥0∞) * M_ball) ^ s := by
    have h1 := ENNReal.rpow_le_rpow (hu_osc N) hs0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one, setLAverage_eq] at h1
    exact (ENNReal.div_le_iff_le_mul (.inl hνΩ_pos.ne') (.inl hνΩ_top.ne)).mp h1 |>.trans_eq
      (mul_comm _ _)
  calc ∫⁻ z in Ω, ENNReal.ofReal (u N z) ^ s ∂ν
    _ ≤ ∫⁻ z in Ω, (2 : ℝ≥0∞) ^ s *
          (‖u N z - ⨍ y in Ω, u N y ∂ν‖ₑ ^ s + ‖⨍ y in Ω, u N y ∂ν‖ₑ ^ s) ∂ν := by
        refine setLIntegral_mono_ae' hΩ_open.measurableSet (.of_forall fun z _ ↦ ?_)
        have htri : ENNReal.ofReal (u N z) ≤
            ‖u N z - ⨍ y in Ω, u N y ∂ν‖ₑ + ‖⨍ y in Ω, u N y ∂ν‖ₑ := by
          rw [← Real.eNorm_eq_ofReal (le_min (quasihyperbolicDist_nonneg _ _ _)
            (Nat.cast_nonneg N))]
          calc ‖u N z‖ₑ
            _ = ‖(u N z - ⨍ y in Ω, u N y ∂ν) + ⨍ y in Ω, u N y ∂ν‖ₑ := by congr 1; ring
            _ ≤ _ := eNorm_add_le _ _
        exact (ENNReal.rpow_le_rpow htri hs0.le).trans
          (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hs0.le)
    _ = (2 : ℝ≥0∞) ^ s * ((∫⁻ z in Ω, ‖u N z - ⨍ y in Ω, u N y ∂ν‖ₑ ^ s ∂ν) +
          ν Ω * ‖⨍ y in Ω, u N y ∂ν‖ₑ ^ s) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top),
          lintegral_add_right _ measurable_const, setLIntegral_const, mul_comm _ (ν Ω)]
    _ ≤ (2 : ℝ≥0∞) ^ s * (ν Ω * ((C_avg : ℝ≥0∞) * M_ball) ^ s + ν Ω * A_0 ^ s) := by
        gcongr; exact havg_Ω_le N
    _ ≤ K_enn := le_add_of_le_of_nonneg (le_of_eq (by ring)) zero_le

/-- **Necessity of quasihyperbolic integrability (quantitative bound)**: if $\Omega \subsetneq E$
is a bounded connected open proper $L^s(\nu)$-averaging domain ($1 \le s$) for
$\nu = w\,\mathrm{d}\mu$ with $w \in A_r(\mu)$ ($1 < r$), then for any $z_0 \in \Omega$,
$\int_\Omega k_\Omega(z, z_0)^s\,\mathrm{d}\nu(z)$ is bounded by a finite positive constant. -/
theorem lintegral_quasihyperbolicDist_rpow_le_of_isLsAveraging {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} {s r : ℝ} {w : E → ℝ≥0∞} {z₀ : E} (hs : 1 ≤ s) (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_compl : Ωᶜ.Nonempty)
    (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w) (hz₀ : z₀ ∈ Ω)
    (havg : IsLsAveraging (μ.withDensity w) Ω s) :
    ∃ K : ℝ≥0, 0 < K ∧
      ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂(μ.withDensity w) ≤ K := by
  have : Nontrivial E := nontrivial_of_nonempty_of_compl_nonempty ⟨z₀, hz₀⟩ hΩ_compl
  have : IsLocallyFiniteMeasure (μ.withDensity w) :=
    isLocallyFiniteMeasure_withDensity_of_isMuckenhouptWeight hr hw
  let ν := μ.withDensity w
  obtain ⟨hνΩ_pos, hνΩ_top⟩ :=
    set_ball_subset_of_isOpen_isBounded hΩ_open hΩ_bdd hΩ_compl hr hw hz₀
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  obtain ⟨_, _, C_avg, _, hC_avg⟩ := isLsAveraging_iff.mp havg
  obtain ⟨q, C_RH, hq, _, hRH⟩ := exists_reverseHolder_of_isMuckenhouptWeight hr hw
  let q' : ℝ := q / (q - 1)
  have hq'_pos : 0 < q' := div_pos (zero_lt_one.trans hq) (sub_pos.mpr hq)
  let M_log : ℝ≥0∞ :=
    (⨍⁻ x in ball (0 : E) 1, ENNReal.ofReal (-Real.log (1 - ‖x‖)) ^ (s * q') ∂μ) ^ (1 / q')
  have hM_log_top : M_log < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) <| by
    rw [setLAverage_eq]
    exact (ENNReal.div_lt_top (lintegral_ball_zero_one_neg_log_rpow_lt_top μ (by positivity)).ne
      (measure_ball_pos μ (0 : E) one_pos).ne').ne
  let M_ball : ℝ≥0∞ := 2 * ((C_RH : ℝ≥0∞) * M_log) ^ (1 / s)
  have hM_ball_top : M_ball < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hM_log_top.ne))
  have hk_cont := continuousOn_quasihyperbolicDist_right hΩ_open hΩ_conn hΩ_compl hz₀
  let u : ℕ → E → ℝ := fun N z ↦ min (quasihyperbolicDist Ω z z₀) (N : ℝ)
  have hu_cont : ∀ N : ℕ, ContinuousOn (u N) Ω := fun N ↦
    (continuous_id.min continuous_const).comp_continuousOn hk_cont
  have hu_osc : ∀ N : ℕ, (⨍⁻ z in Ω, ‖u N z - ⨍ y in Ω, u N y ∂ν‖ₑ ^ s ∂ν) ^ (1 / s) ≤
      (C_avg : ℝ≥0∞) * M_ball := fun N ↦ by
    refine (hC_avg (u N) ((hu_cont N).locallyIntegrableOn hΩ_open.measurableSet)).trans ?_
    refine mul_le_mul_right (iSup₂_le fun c ρ ↦ iSup₂_le fun hρ hB ↦ ?_) _
    exact rpow_setLAverage_ball_truncated_le hs hΩ_open hΩ_conn hΩ_compl hr hw hq hRH hz₀ hk_cont N
      c hρ hB
  obtain ⟨K, hK_pos, hu_int⟩ := truncated_quasihyperbolic_lintegral_le hs hΩ_open hΩ_compl
    hr hw hz₀ hνΩ_pos hνΩ_top hk_cont hM_ball_top hu_osc
  have hsup_eq : ∀ z : E,
      (⨆ N : ℕ, ENNReal.ofReal (u N z) ^ s) = ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s :=
    fun z ↦ le_antisymm (iSup_le fun N ↦ ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hs0.le) <| by
      obtain ⟨N, hN⟩ := exists_nat_ge (quasihyperbolicDist Ω z z₀)
      exact le_iSup_of_le N (le_of_eq (by dsimp [u]; rw [min_eq_left hN]))
  have hae_u : ∀ N : ℕ, AEMeasurable (fun z ↦ ENNReal.ofReal (u N z) ^ s) (ν.restrict Ω) :=
    fun N ↦ by
      have haes : AEStronglyMeasurable (u N) (ν.restrict Ω) :=
        (hu_cont N).aestronglyMeasurable (μ := ν) hΩ_open.measurableSet
      exact haes.aemeasurable.ennreal_ofReal.pow_const s
  refine ⟨K, hK_pos, ?_⟩
  calc ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂ν
    _ = ∫⁻ z in Ω, ⨆ N : ℕ, ENNReal.ofReal (u N z) ^ s ∂ν :=
        lintegral_congr fun z ↦ (hsup_eq z).symm
    _ = ⨆ N : ℕ, ∫⁻ z in Ω, ENNReal.ofReal (u N z) ^ s ∂ν := lintegral_iSup' hae_u
        (.of_forall fun _ m n hmn ↦ ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))) hs0.le)
    _ ≤ K := iSup_le hu_int

/-- **Necessity of quasihyperbolic integrability**: if $\Omega \subsetneq E$ is a bounded
connected open proper $L^s(\nu)$-averaging domain ($1 \le s$) for $\nu = w\,\mathrm{d}\mu$ with
$w \in A_r(\mu)$ ($1 < r$), then $\int_\Omega k_\Omega(z, z_0)^s\,\mathrm{d}\nu(z) < \infty$
for every $z_0 \in \Omega$. -/
theorem lintegral_quasihyperbolicDist_rpow_lt_top_of_isLsAveraging {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Set E} {s r : ℝ} {w : E → ℝ≥0∞} {z₀ : E} (hs : 1 ≤ s)
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_compl : Ωᶜ.Nonempty) (hr : 1 < r) (hw : IsMuckenhouptWeight μ r w) (hz₀ : z₀ ∈ Ω)
    (havg : IsLsAveraging (μ.withDensity w) Ω s) :
    ∫⁻ z in Ω, ENNReal.ofReal (quasihyperbolicDist Ω z z₀) ^ s ∂(μ.withDensity w) < ⊤ := by
  obtain ⟨K, _, hK⟩ := lintegral_quasihyperbolicDist_rpow_le_of_isLsAveraging hs hΩ_open hΩ_conn
    hΩ_bdd hΩ_compl hr hw hz₀ havg
  exact hK.trans_lt ENNReal.coe_lt_top

end Necessity

end MeasureTheory
