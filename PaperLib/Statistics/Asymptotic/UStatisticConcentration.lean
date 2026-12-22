module

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import PaperLib.Statistics.Asymptotic.StochasticOrder
public import PaperLib.Statistics.Resampling.Subsampling
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.McDiarmid.Basic

/-!
# McDiarmid Concentration and Asymptotic Stochastic Boundedness for Ordered $U$-Statistics

This module establishes finite-sample bounded-differences concentration inequalities and
high-probability rate bridges to filter-indexed stochastic boundedness
(`ProbabilityTheory.IsBigOInProbabilityAt`, $O_{\mathbb{P}}$ from
`PaperLib.Statistics.Asymptotic.StochasticOrder`) for Hoeffding's complete ordered
$U$-statistics `ProbabilityTheory.orderedUStatistic` under product probability measures
$\mu^{\otimes \kappa}$.

## Main declarations

- `ProbabilityTheory.card_embedding_mem_range_mul_card`: double-counting incidence identity
  $|\{e : \iota \hookrightarrow \kappa \mid j_0 \in \mathrm{range}(e)\}| \cdot |\kappa| =
  |\iota| \cdot |\iota \hookrightarrow \kappa|$.
- `ProbabilityTheory.abs_orderedUStatistic_sub_le_of_mem_Icc`,
  `ProbabilityTheory.abs_orderedUStatistic_update_sub_le_of_mem_Icc`: single-coordinate oscillation
  bound $|U_\iota(h; x) - U_\iota(h; x')| \le (b - a)|\iota| / |\kappa|$ for $[a, b]$-valued
  kernels.
- `ProbabilityTheory.measurable_orderedUStatistic`: measurability of `orderedUStatistic` for a
  measurable real-valued kernel.
- `ProbabilityTheory.hasSubgaussianMGF_orderedUStatistic_sub_integral_pi`: McDiarmid sub-Gaussian
  moment-generating-function bound for centered complete ordered $U$-statistics under
  $\mu^{\otimes \kappa}$.
- `ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_integral_ge_le`,
  `ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_integral_gt_le`,
  `ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_integral_ge_le_unit`,
  `ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_integral_gt_le_unit`,
  `ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_integral_gt_quantile_le`:
  Hoeffding--Arcones--Giné two-sided exponential tail bounds and high-probability quantile
  inversion on $[a, b]$ and $[0, 1]$.
- `ProbabilityTheory.isBigOInProbabilityAt_top_iff`,
  `ProbabilityTheory.IsBigOInProbability.isBigOInProbabilityAt`,
  `ProbabilityTheory.isBigOInProbabilityAt_of_sqrt_log_tail`,
  `ProbabilityTheory.isBigOInProbabilityAt_sqrt_log_div_of_tail`,
  `ProbabilityTheory.isBigOInProbabilityAt_sqrt_log_mul_div_of_tail`,
  `ProbabilityTheory.isBigOInProbabilityAt_orderedUStatistic_inv_sqrt`,
  `ProbabilityTheory.isBigOInProbabilityAt_orderedUStatistic_sqrt_log_div`:
  top-filter uniform-to-filter bridge and general $\sqrt{\log / b}$ tail-to-rate bridges.
- `ProbabilityTheory.abs_orderedUStatistic_unitProduct_sub_eq`,
  `ProbabilityTheory.abs_orderedUStatistic_unitProduct_sub_eq_fin_two_fin_three`,
  `ProbabilityTheory.unitProductKernel`,
  `ProbabilityTheory.integral_unitProductKernel_volume`,
  `ProbabilityTheory.measureReal_abs_orderedUStatistic_unitProductKernel_ge_le`,
  `ProbabilityTheory.isBigOInProbabilityAt_orderedUStatistic_unitProductKernel`,
  `ProbabilityTheory.not_isBigOInProbabilityAt_uncentered_unitProductKernel`:
  exact oscillation attainment and positive/negative concentration witnesses on
  `unitInterval` with Lebesgue measure.

## References

* Roland Boniface Sogan, Tabea Rebafka, *Beyond Degree: Rooted Motif Signatures for Latent
  Position Identifiability in Graphon Models*, arXiv:2607.01358 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Embedding Incidence Identity and Bounded-Differences Oscillation -/

section EmbeddingIncidenceAndOscillation

/-- Double-counting incidence identity for injective embeddings $\iota \hookrightarrow \kappa$:
for every target index $j_0 \in \kappa$, multiplying the number of embeddings whose range contains
$j_0$ by $|\kappa|$ gives $|\iota| \cdot |\iota \hookrightarrow \kappa|$. -/
theorem card_embedding_mem_range_mul_card {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (j₀ : κ) :
    (Finset.univ.filter (fun e : ι ↪ κ ↦ j₀ ∈ Set.range e)).card * Fintype.card κ =
      Fintype.card ι * Fintype.card (ι ↪ κ) := by
  have hswap : ∀ j : κ,
      (Finset.univ.filter (fun e : ι ↪ κ ↦ j ∈ Set.range e)).card =
        (Finset.univ.filter (fun e : ι ↪ κ ↦ j₀ ∈ Set.range e)).card := fun j ↦ by
    let Φ : (ι ↪ κ) ≃ (ι ↪ κ) := Equiv.embeddingCongr (Equiv.refl ι) (Equiv.swap j j₀)
    refine Finset.card_bij (fun e _ ↦ Φ e) ?_ (fun _ _ _ _ h ↦ Φ.injective h) ?_
    · intro e he
      rw [Finset.mem_filter] at he ⊢
      obtain ⟨i, hi⟩ := he.2
      refine ⟨Finset.mem_univ _, i, ?_⟩
      simp [Φ, hi]
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨i, hi⟩ := he.2
      refine ⟨Φ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_⟩, ?_⟩
      · simp [Φ, hi]
      · ext k; simp [Φ]
  calc (Finset.univ.filter (fun e : ι ↪ κ ↦ j₀ ∈ Set.range e)).card * Fintype.card κ
      = ∑ j : κ, (Finset.univ.filter (fun e : ι ↪ κ ↦ j ∈ Set.range e)).card := by
          simp_rw [hswap, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ = ∑ j : κ, ∑ e : ι ↪ κ, if j ∈ Set.range e then 1 else 0 := by
          simp_rw [Finset.card_filter]
    _ = ∑ e : ι ↪ κ, ∑ j : κ, if j ∈ Set.range e then 1 else 0 := Finset.sum_comm
    _ = ∑ e : ι ↪ κ, (Finset.univ.filter (fun j : κ ↦ j ∈ Set.range e)).card := by
          simp_rw [← Finset.card_filter]
    _ = ∑ _ : ι ↪ κ, Fintype.card ι := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have heq : Finset.univ.filter (fun j : κ ↦ j ∈ Set.range e) = Finset.univ.image e := by
            ext j; simp
          rw [heq, Finset.card_image_of_injective _ e.injective, Finset.card_univ]
    _ = Fintype.card ι * Fintype.card (ι ↪ κ) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Bounded-differences coordinate oscillation of `ProbabilityTheory.orderedUStatistic`: if a real
kernel $h : (\iota \to \alpha) \to \mathbb{R}$ takes values in $[a, b]$ ($a \le b$) and two samples
$x, x' : \kappa \to \alpha$ agree away from $j_0 \in \kappa$, then
$|U_\iota(h; x) - U_\iota(h; x')| \le (b - a)|\iota| / |\kappa|$. -/
theorem abs_orderedUStatistic_sub_le_of_mem_Icc {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {h : (ι → α) → ℝ} {a b : ℝ} (hab : a ≤ b) (hh : ∀ y, h y ∈ Set.Icc a b) (j₀ : κ)
    {x x' : κ → α} (hxx' : ∀ l, l ≠ j₀ → x l = x' l) :
    |orderedUStatistic h x - orderedUStatistic h x'| ≤
      (b - a) * (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) := by
  classical
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  by_cases hne : Nonempty (ι ↪ κ)
  · have hκ_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j₀⟩)
    have hemb_pos : (0 : ℝ) < Fintype.card (ι ↪ κ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
    let S : Finset (ι ↪ κ) := Finset.univ.filter (fun e : ι ↪ κ ↦ j₀ ∈ Set.range e)
    have hzero : ∀ e : ι ↪ κ, e ∉ S → h (x ∘ e) - h (x' ∘ e) = 0 := fun e he ↦ by
      have hnot : j₀ ∉ Set.range e := fun hm ↦ he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      have hcomp : x ∘ e = x' ∘ e := funext fun i ↦
        hxx' (e i) fun hij ↦ hnot ⟨i, hij⟩
      rw [hcomp, sub_self]
    have hsum_eq : ∑ e : ι ↪ κ, (h (x ∘ e) - h (x' ∘ e)) =
        ∑ e ∈ S, (h (x ∘ e) - h (x' ∘ e)) :=
      (Finset.sum_subset (Finset.subset_univ S) fun e _ he ↦ hzero e he).symm
    have hterm_le : ∀ e ∈ S, |h (x ∘ e) - h (x' ∘ e)| ≤ b - a := fun e _ ↦ by
      have hx := hh (x ∘ e)
      have hx' := hh (x' ∘ e)
      exact abs_sub_le_iff.mpr ⟨by linarith [hx.2, hx'.1], by linarith [hx'.2, hx.1]⟩
    have hsum_abs : |∑ e ∈ S, (h (x ∘ e) - h (x' ∘ e))| ≤ (S.card : ℝ) * (b - a) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum hterm_le).trans_eq <| by rw [Finset.sum_const, nsmul_eq_mul]
    have hinc : (S.card : ℝ) * (Fintype.card κ : ℝ) =
        (Fintype.card ι : ℝ) * (Fintype.card (ι ↪ κ) : ℝ) := by
      exact_mod_cast card_embedding_mem_range_mul_card j₀
    rw [orderedUStatistic_def, orderedUStatistic_def, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← Finset.sum_sub_distrib, hsum_eq, abs_mul, abs_inv, abs_of_pos hemb_pos]
    calc ((Fintype.card (ι ↪ κ) : ℝ))⁻¹ * |∑ e ∈ S, (h (x ∘ e) - h (x' ∘ e))|
        ≤ ((Fintype.card (ι ↪ κ) : ℝ))⁻¹ * ((S.card : ℝ) * (b - a)) := by gcongr
      _ = (b - a) * (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) := by
          have hκ_ne := hκ_pos.ne'
          have hemb_ne := hemb_pos.ne'
          field_simp [hκ_ne, hemb_ne]
          nlinarith [hinc]
  · have : IsEmpty (ι ↪ κ) := not_nonempty_iff.mp hne
    rw [orderedUStatistic_of_isEmpty, orderedUStatistic_of_isEmpty, sub_self, abs_zero]
    positivity

/-- Single-coordinate `Function.update` oscillation bound for
`ProbabilityTheory.orderedUStatistic` with a kernel valued in $[a, b]$. -/
theorem abs_orderedUStatistic_update_sub_le_of_mem_Icc {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {h : (ι → α) → ℝ} {a b : ℝ} (hab : a ≤ b) (hh : ∀ y, h y ∈ Set.Icc a b)
    (x : κ → α) (j₀ : κ) (v : α) :
    |orderedUStatistic h (Function.update x j₀ v) - orderedUStatistic h x| ≤
      (b - a) * (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ) :=
  abs_orderedUStatistic_sub_le_of_mem_Icc hab hh j₀ fun _ hl ↦ Function.update_of_ne hl v x

end EmbeddingIncidenceAndOscillation

/-! ### 2. McDiarmid Sub-Gaussian MGF and Hoeffding–Arcones–Giné Tail Bounds -/

section SubgaussianAndTailBounds

/-- For every measurable real-valued kernel $h : (\iota \to \alpha) \to \mathbb{R}$, the complete
ordered $U$-statistic $x \mapsto U_\iota(h; x)$ is measurable on $\kappa \to \alpha$. -/
theorem measurable_orderedUStatistic {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    {h : (ι → α) → ℝ} (hh : Measurable h) :
    Measurable (orderedUStatistic (κ := κ) h) := by
  have heq : orderedUStatistic (κ := κ) h =
      fun x : κ → α ↦ ((Fintype.card (ι ↪ κ) : ℕ) : ℝ)⁻¹ * ∑ e : ι ↪ κ, h (x ∘ e) :=
    funext fun x ↦ by rw [orderedUStatistic_def, smul_eq_mul]
  rw [heq]
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
    hh.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)))

private lemma integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : Measurable f) {a b : ℝ}
    (hmem : ∀ ω, f ω ∈ Set.Icc a b) : Integrable f ν := by
  refine (integrable_const (max |a| |b|)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [(hmem ω).1, neg_abs_le a, le_max_left |a| |b|],
    by linarith [(hmem ω).2, le_abs_self b, le_max_right |a| |b|]⟩

/-- McDiarmid sub-Gaussian moment-generating-function bound for centered complete ordered
$U$-statistics under product probability measures: if $\iota \hookrightarrow \kappa$ is nonempty
and $h : (\iota \to \alpha) \to \mathbb{R}$ is measurable with range in $[a, b]$ ($a \le b$), then
$U_\iota(h; \cdot) - \int h\,\mathrm{d}\mu^{\otimes \iota}$ is sub-Gaussian under
$\mu^{\otimes \kappa}$ with variance proxy
$\sum_{j : \kappa} \bigl((b - a)|\iota| / |\kappa|\bigr)_+^2 / 4$. -/
theorem hasSubgaussianMGF_orderedUStatistic_sub_integral_pi
    {ι κ α : Type*} [Fintype ι] [Fintype κ] [Nonempty (ι ↪ κ)]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (ι → α) → ℝ} (hh_meas : Measurable h) {a b : ℝ} (hab : a ≤ b)
    (hh : ∀ y, h y ∈ Set.Icc a b) :
    HasSubgaussianMGF
      (fun x : κ → α ↦ orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ))
      (∑ _ : κ, ((b - a) * (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)).toNNReal ^ 2 / 4)
      (Measure.pi fun _ : κ ↦ μ) := by
  have hh_int : Integrable h (Measure.pi fun _ : ι ↦ μ) :=
    integrable_of_mem_Icc (Measure.pi fun _ : ι ↦ μ) hh_meas hh
  have hmean : ∫ x, orderedUStatistic h x ∂Measure.pi (fun _ : κ ↦ μ) =
      ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ) :=
    integral_orderedUStatistic_pi ‹Nonempty (ι ↪ κ)› μ hh_int
  rw [← hmean]
  exact TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences (fun _ : κ ↦ μ)
    (orderedUStatistic (κ := κ) h) (measurable_orderedUStatistic hh_meas)
    (fun _ : κ ↦ (b - a) * (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ))
    (fun j₀ _ _ hxx' ↦ abs_orderedUStatistic_sub_le_of_mem_Icc hab hh j₀ hxx')

/-- Two-sided McDiarmid / Hoeffding--Arcones--Giné exponential tail bound for complete ordered
$U$-statistics with kernels valued in $[a, b]$ ($a < b$): for $0 < |\iota| \le |\kappa|$ and
$\eta \ge 0$,
$\mu^{\otimes \kappa}\bigl(|U_\iota(h; x) - \mathbb{E}[h]| \ge \eta\bigr) \le
2 \exp\bigl(-2 |\kappa| \eta^2 / ((b - a)^2 |\iota|^2)\bigr)$. -/
theorem measureReal_abs_orderedUStatistic_sub_integral_ge_le
    {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (ι → α) → ℝ} (hh_meas : Measurable h)
    {a b : ℝ} (hab : a < b) (hh : ∀ y, h y ∈ Set.Icc a b)
    (hι : 0 < Fintype.card ι) (hικ : Fintype.card ι ≤ Fintype.card κ) {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : κ ↦ μ).real
      {x | η ≤ |orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ)|} ≤
      2 * Real.exp
        (-2 * (Fintype.card κ : ℝ) * η ^ 2 / ((b - a) ^ 2 * (Fintype.card ι : ℝ) ^ 2)) := by
  have hne : Nonempty (ι ↪ κ) := Function.Embedding.nonempty_of_card_le hικ
  have hsub := hasSubgaussianMGF_orderedUStatistic_sub_integral_pi (κ := κ) μ hh_meas hab.le hh
  let c : ℝ := (b - a) * (Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)
  let v : ℝ≥0 := ∑ _ : κ, c.toNNReal ^ 2 / 4
  have hba : 0 < b - a := sub_pos.mpr hab
  have hιR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  have hκR : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr (lt_of_lt_of_le hι hικ)
  have hc_pos : 0 < c := by positivity
  have hv_coe : (v : ℝ) = (Fintype.card κ : ℝ) * (c / 2) ^ 2 := by
    rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four (fun _ : κ ↦ hc_pos.le),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hexp : -η ^ 2 / (2 * (v : ℝ)) =
      -2 * (Fintype.card κ : ℝ) * η ^ 2 / ((b - a) ^ 2 * (Fintype.card ι : ℝ) ^ 2) := by
    rw [hv_coe]
    dsimp only [c]
    have hba_ne := hba.ne'
    have hι_ne := hιR.ne'
    have hκ_ne := hκR.ne'
    field_simp [hba_ne, hι_ne, hκ_ne]
  calc (Measure.pi fun _ : κ ↦ μ).real
        {x | η ≤ |orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ)|}
      ≤ (Measure.pi fun _ : κ ↦ μ).real
          {x | η ≤ orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ)} +
        (Measure.pi fun _ : κ ↦ μ).real
          {x | η ≤ -(orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ))} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ Real.exp (-η ^ 2 / (2 * (v : ℝ))) + Real.exp (-η ^ 2 / (2 * (v : ℝ))) :=
        add_le_add (hsub.measure_ge_le hη) (hsub.neg.measure_ge_le hη)
    _ = 2 * Real.exp
          (-2 * (Fintype.card κ : ℝ) * η ^ 2 / ((b - a) ^ 2 * (Fintype.card ι : ℝ) ^ 2)) := by
        rw [hexp]; ring

/-- Strict-inequality two-sided exponential tail bound for complete ordered $U$-statistics with
kernels valued in $[a, b]$ ($a < b$). -/
theorem measureReal_abs_orderedUStatistic_sub_integral_gt_le
    {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (ι → α) → ℝ} (hh_meas : Measurable h)
    {a b : ℝ} (hab : a < b) (hh : ∀ y, h y ∈ Set.Icc a b)
    (hι : 0 < Fintype.card ι) (hικ : Fintype.card ι ≤ Fintype.card κ) {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : κ ↦ μ).real
      {x | η < |orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ)|} ≤
      2 * Real.exp
        (-2 * (Fintype.card κ : ℝ) * η ^ 2 / ((b - a) ^ 2 * (Fintype.card ι : ℝ) ^ 2)) :=
  (measureReal_mono fun _ hx ↦ le_of_lt (show η < _ from hx)).trans
    (measureReal_abs_orderedUStatistic_sub_integral_ge_le μ hh_meas hab hh hι hικ hη)

/-- Specialization of `ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_integral_ge_le` to
$[0, 1]$-valued kernels: for $0 < |\iota| \le |\kappa|$ and $\eta \ge 0$,
$\mu^{\otimes \kappa}\bigl(|U_\iota(h; x) - \mathbb{E}[h]| \ge \eta\bigr) \le
2 \exp\bigl(-2 |\kappa| \eta^2 / |\iota|^2\bigr)$. -/
theorem measureReal_abs_orderedUStatistic_sub_integral_ge_le_unit
    {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (ι → α) → ℝ} (hh_meas : Measurable h)
    (hh : ∀ y, h y ∈ Set.Icc (0 : ℝ) 1)
    (hι : 0 < Fintype.card ι) (hικ : Fintype.card ι ≤ Fintype.card κ) {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : κ ↦ μ).real
      {x | η ≤ |orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ)|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2 / (Fintype.card ι : ℝ) ^ 2) := by
  simpa using measureReal_abs_orderedUStatistic_sub_integral_ge_le μ hh_meas zero_lt_one hh hι hικ
    hη

/-- Strict-inequality specialization of
`ProbabilityTheory.measureReal_abs_orderedUStatistic_sub_integral_ge_le_unit` to $[0, 1]$-valued
kernels. -/
theorem measureReal_abs_orderedUStatistic_sub_integral_gt_le_unit
    {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (ι → α) → ℝ} (hh_meas : Measurable h)
    (hh : ∀ y, h y ∈ Set.Icc (0 : ℝ) 1)
    (hι : 0 < Fintype.card ι) (hικ : Fintype.card ι ≤ Fintype.card κ) {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : κ ↦ μ).real
      {x | η < |orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ)|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2 / (Fintype.card ι : ℝ) ^ 2) :=
  (measureReal_mono fun _ hx ↦ le_of_lt (show η < _ from hx)).trans
    (measureReal_abs_orderedUStatistic_sub_integral_ge_le_unit μ hh_meas hh hι hικ hη)

/-- Quantile-form two-sided high-probability bound for complete ordered $U$-statistics: for
$a < b$, $0 < |\iota| \le |\kappa|$, and $\delta \in (0, 1)$, the deviation exceeds
$\frac{(b - a)|\iota|}{\sqrt{2}} \sqrt{\frac{\log 2 + \log(1 / \delta)}{|\kappa|}}$ with
$\mu^{\otimes \kappa}$-probability at most $\delta$. -/
theorem measureReal_abs_orderedUStatistic_sub_integral_gt_quantile_le
    {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {h : (ι → α) → ℝ} (hh_meas : Measurable h)
    {a b : ℝ} (hab : a < b) (hh : ∀ y, h y ∈ Set.Icc a b)
    (hι : 0 < Fintype.card ι) (hικ : Fintype.card ι ≤ Fintype.card κ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (Measure.pi fun _ : κ ↦ μ).real
      {x | ((b - a) * (Fintype.card ι : ℝ) / Real.sqrt 2) *
          Real.sqrt ((Real.log 2 + Real.log (1 / δ)) / (Fintype.card κ : ℝ)) <
        |orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : ι ↦ μ)|} ≤ δ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hιR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  have hκR : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr (lt_of_lt_of_le hι hικ)
  have hδ0 : 0 < δ := hδ.1
  have hinv_gt : 1 < 1 / δ := one_lt_one_div hδ.1 hδ.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos hinv_gt
  have harg_nonneg : 0 ≤ (Real.log 2 + Real.log (1 / δ)) / (Fintype.card κ : ℝ) := by positivity
  let η : ℝ := ((b - a) * (Fintype.card ι : ℝ) / Real.sqrt 2) *
    Real.sqrt ((Real.log 2 + Real.log (1 / δ)) / (Fintype.card κ : ℝ))
  have hη : 0 ≤ η := by positivity
  refine (measureReal_abs_orderedUStatistic_sub_integral_gt_le μ hh_meas hab hh hι hικ hη).trans_eq
    ?_
  have hexp : -2 * (Fintype.card κ : ℝ) * η ^ 2 / ((b - a) ^ 2 * (Fintype.card ι : ℝ) ^ 2) =
      -Real.log (2 / δ) := by
    dsimp only [η]
    rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt harg_nonneg,
      div_eq_mul_inv (2 : ℝ) δ, Real.log_mul two_ne_zero (inv_ne_zero hδ0.ne'), one_div]
    have hba_ne := hba.ne'
    have hι_ne := hιR.ne'
    have hκ_ne := hκR.ne'
    field_simp [hba_ne, hι_ne, hκ_ne]
  rw [hexp, Real.exp_neg, Real.exp_log (by positivity : 0 < 2 / δ)]
  field_simp [hδ0.ne']

end SubgaussianAndTailBounds

/-! ### 3. Filter-Indexed Stochastic Boundedness (`IsBigOInProbabilityAt`) Bridges -/

section IsBigOInProbabilityAt

/-- Along the top filter $\top$, `ProbabilityTheory.IsBigOInProbabilityAt` coincides with uniform
stochastic boundedness `ProbabilityTheory.IsBigOInProbability`. -/
theorem isBigOInProbabilityAt_top_iff {ι : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} {X : ∀ k, Ω k → ℝ} {r : ι → ℝ} :
    IsBigOInProbabilityAt ⊤ μ X r ↔ IsBigOInProbability μ X r := by
  rfl

/-- Uniform stochastic boundedness `ProbabilityTheory.IsBigOInProbability` implies
`ProbabilityTheory.IsBigOInProbabilityAt` along every filter $l$. -/
theorem IsBigOInProbability.isBigOInProbabilityAt
    {ι : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} {X : ∀ k, Ω k → ℝ} {r : ι → ℝ}
    (h : IsBigOInProbability μ X r) (l : Filter ι) :
    IsBigOInProbabilityAt l μ X r :=
  (isBigOInProbabilityAt_top_iff.mpr h).mono_filter le_top

section SqrtLogBridge

/-- General sub-Gaussian / union-bound quantile-to-$O_{\mathbb{P}}$ bridge: if eventually in $n$,
$(P_n)_{\mathbb{R}}\{C \sqrt{(a_n + \log(1 / \delta)) / b_n} < |X_n|\} \le \delta$ for every
$\delta \in (0, 1)$, where eventually $b_n > 0$, $a_n \le A g_n$, and $B \le g_n$ ($C > 0$,
$A \ge 0$, $B > 0$), then $X_n = O_{\mathbb{P}}\bigl(\sqrt{g_n / b_n}\bigr)$ as $n \to \infty$. -/
theorem isBigOInProbabilityAt_of_sqrt_log_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} {a b g : ℕ → ℝ} {C A B : ℝ}
    (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 < B)
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hag : ∀ᶠ n in atTop, a n ≤ A * g n)
    (hBg : ∀ᶠ n in atTop, B ≤ g n)
    (htail : ∀ᶠ n in atTop, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (P n).real {ω | C * Real.sqrt ((a n + Real.log (1 / δ)) / b n) < |X n ω|} ≤ δ) :
    IsBigOInProbabilityAt atTop P X (fun n ↦ Real.sqrt (g n / b n)) := fun ε hε ↦ by
  let δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_lt : δ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
  have hδ_le : δ ≤ ε := min_le_left ε (1 / 2)
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ_pos hδ_lt)
  let K : ℝ := A + Real.log (1 / δ) / B
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos hA (div_pos hlog_pos hB)
  refine ⟨C * Real.sqrt K, mul_pos hC (Real.sqrt_pos.mpr hK_pos),
    (hb.and (hag.and (hBg.and htail))).mono fun n ⟨hbn, han, hgn, htn⟩ ↦ ?_⟩
  have hgn_pos : 0 < g n := lt_of_lt_of_le hB hgn
  have hlog_le : Real.log (1 / δ) ≤ (Real.log (1 / δ) / B) * g n := by
    calc Real.log (1 / δ) = (Real.log (1 / δ) / B) * B := (div_mul_cancel₀ _ hB.ne').symm
      _ ≤ (Real.log (1 / δ) / B) * g n :=
          mul_le_mul_of_nonneg_left hgn (div_pos hlog_pos hB).le
  have hnum_le : a n + Real.log (1 / δ) ≤ K * g n := by
    dsimp only [K]; linarith
  have hquot_le : (a n + Real.log (1 / δ)) / b n ≤ K * (g n / b n) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum_le hbn.le
  have hsqrt_le : C * Real.sqrt ((a n + Real.log (1 / δ)) / b n) ≤
      C * Real.sqrt K * |Real.sqrt (g n / b n)| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc, ← Real.sqrt_mul hK_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hquot_le) hC.le
  have hsub : {ω | C * Real.sqrt K * |Real.sqrt (g n / b n)| < |X n ω|} ⊆
      {ω | C * Real.sqrt ((a n + Real.log (1 / δ)) / b n) < |X n ω|} := fun ω hω ↦
    lt_of_le_of_lt hsqrt_le hω
  exact (measureReal_mono hsub).trans ((htn δ ⟨hδ_pos, hδ_lt⟩).trans hδ_le)

/-- Direct $\sqrt{(\log n) / n}$-rate specialization of
`ProbabilityTheory.isBigOInProbabilityAt_of_sqrt_log_tail` when $a_n \le A \log n$ eventually. -/
theorem isBigOInProbabilityAt_sqrt_log_div_of_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} {a : ℕ → ℝ} {C A : ℝ}
    (hC : 0 < C) (hA : 0 ≤ A)
    (hag : ∀ᶠ n in atTop, a n ≤ A * Real.log (n : ℝ))
    (htail : ∀ᶠ n in atTop, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (P n).real {ω | C * Real.sqrt ((a n + Real.log (1 / δ)) / (n : ℝ)) < |X n ω|} ≤ δ) :
    IsBigOInProbabilityAt atTop P X (fun n ↦ Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :=
  isBigOInProbabilityAt_of_sqrt_log_tail hC hA (Real.log_pos one_lt_two)
    (eventually_gt_atTop 0 |>.mono fun _ hn ↦ Nat.cast_pos.mpr hn) hag
    (eventually_ge_atTop 2 |>.mono fun _ hn ↦
      Real.log_le_log zero_lt_two (by exact_mod_cast hn)) htail

/-- Direct $\sqrt{\log(n K_n) / n}$-rate specialization of
`ProbabilityTheory.isBigOInProbabilityAt_of_sqrt_log_tail` for union bounds over a family of size
$K_n \ge 1$ when $a_n \le A \log(n K_n)$ eventually. -/
theorem isBigOInProbabilityAt_sqrt_log_mul_div_of_tail {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {X : ∀ n, Ω n → ℝ} {a K : ℕ → ℝ} {C A : ℝ}
    (hC : 0 < C) (hA : 0 ≤ A)
    (hK : ∀ᶠ n in atTop, 1 ≤ K n)
    (hag : ∀ᶠ n in atTop, a n ≤ A * Real.log ((n : ℝ) * K n))
    (htail : ∀ᶠ n in atTop, ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (P n).real {ω | C * Real.sqrt ((a n + Real.log (1 / δ)) / (n : ℝ)) < |X n ω|} ≤ δ) :
    IsBigOInProbabilityAt atTop P X
      (fun n ↦ Real.sqrt (Real.log ((n : ℝ) * K n) / (n : ℝ))) :=
  isBigOInProbabilityAt_of_sqrt_log_tail hC hA (Real.log_pos one_lt_two)
    (eventually_gt_atTop 0 |>.mono fun _ hn ↦ Nat.cast_pos.mpr hn) hag
    ((eventually_ge_atTop 2 |>.and hK).mono fun n ⟨hn, hKn⟩ ↦
      Real.log_le_log zero_lt_two (by
        have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith)) htail

/-- Every bounded measurable ordered $U$-statistic of positive degree $m \ge 1$ concentrates at the
parametric rate $O_{\mathbb{P}}(n^{-1/2})$ around its expectation under $\mu^{\otimes n}$. -/
theorem isBigOInProbabilityAt_orderedUStatistic_inv_sqrt {m : ℕ} (hm : 0 < m)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin m → α) → ℝ} (hh_meas : Measurable h) {a b : ℝ} (hab : a < b)
    (hh : ∀ y, h y ∈ Set.Icc a b) :
    IsBigOInProbabilityAt atTop (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (fun (n : ℕ) (x : Fin n → α) ↦
        orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ))
      (fun n ↦ Real.sqrt (1 / (n : ℝ))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine isBigOInProbabilityAt_of_sqrt_log_tail (a := fun _ ↦ Real.log 2) (b := fun n ↦ (n : ℝ))
    (g := fun _ ↦ (1 : ℝ)) (C := (b - a) * (m : ℝ) / Real.sqrt 2) (A := Real.log 2) (B := 1)
    (by positivity) (Real.log_pos one_lt_two).le zero_lt_one
    (eventually_gt_atTop 0 |>.mono fun _ hn ↦ Nat.cast_pos.mpr hn)
    (Eventually.of_forall fun _ ↦ by ring_nf; rfl)
    (Eventually.of_forall fun _ ↦ le_rfl)
    (eventually_ge_atTop m |>.mono fun n hmn δ hδ ↦ ?_)
  simpa [Fintype.card_fin] using
    measureReal_abs_orderedUStatistic_sub_integral_gt_quantile_le
      (κ := Fin n) μ hh_meas hab hh (by simpa using hm) (by simpa using hmn) hδ

/-- Every bounded measurable ordered $U$-statistic of positive degree $m \ge 1$ satisfies
$U_{\mathrm{Fin}\,m}(h; \cdot) - \mathbb{E}[h] = O_{\mathbb{P}}\bigl(\sqrt{(\log n) / n}\bigr)$
under $\mu^{\otimes n}$. -/
theorem isBigOInProbabilityAt_orderedUStatistic_sqrt_log_div {m : ℕ} (hm : 0 < m)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : (Fin m → α) → ℝ} (hh_meas : Measurable h) {a b : ℝ} (hab : a < b)
    (hh : ∀ y, h y ∈ Set.Icc a b) :
    IsBigOInProbabilityAt atTop (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (fun (n : ℕ) (x : Fin n → α) ↦
        orderedUStatistic h x - ∫ y, h y ∂Measure.pi (fun _ : Fin m ↦ μ))
      (fun n ↦ Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine isBigOInProbabilityAt_sqrt_log_div_of_tail (a := fun _ ↦ Real.log 2)
    (C := (b - a) * (m : ℝ) / Real.sqrt 2) (A := 1) (by positivity) zero_le_one
    (eventually_ge_atTop 2 |>.mono fun n hn ↦ by
      simpa only [one_mul] using Real.log_le_log zero_lt_two (by exact_mod_cast hn))
    (eventually_ge_atTop m |>.mono fun n hmn δ hδ ↦ ?_)
  simpa [Fintype.card_fin] using
    measureReal_abs_orderedUStatistic_sub_integral_gt_quantile_le
      (κ := Fin n) μ hh_meas hab hh (by simpa using hm) (by simpa using hmn) hδ

end SqrtLogBridge

end IsBigOInProbabilityAt

/-! ### 4. Oscillation Sharpness and `unitInterval` Concentration Witnesses -/

section Benchmarks

/-- The multiplicative $[0, 1]$-valued kernel $h(y) = \prod_{i : \mathrm{Fin}\,m} y_i$ on
`unitInterval`. -/
@[expose] def unitProductKernel (m : ℕ) (y : Fin m → I) : ℝ :=
  ∏ i : Fin m, (y i : ℝ)

/-- Defining formula for `ProbabilityTheory.unitProductKernel`. -/
lemma unitProductKernel_def (m : ℕ) (y : Fin m → I) :
    unitProductKernel m y = ∏ i : Fin m, (y i : ℝ) := rfl

private lemma measurable_unitProductKernel (m : ℕ) : Measurable (unitProductKernel m) := by
  rw [funext (unitProductKernel_def m)]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    measurable_subtypeVal.comp (measurable_pi_apply i)

private lemma unitProductKernel_mem_Icc (m : ℕ) (y : Fin m → I) :
    unitProductKernel m y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitProductKernel_def]
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Fin.prod_univ_succ]
      exact unitInterval.mul_mem (y 0).property (ih fun i ↦ y i.succ)

/-- Exact attainment of the McDiarmid bounded-differences oscillation bound
$(1 - 0) \cdot m / n = m / n$ for `ProbabilityTheory.orderedUStatistic` on
`ProbabilityTheory.unitProductKernel` whenever $1 \le m \le n$. -/
theorem abs_orderedUStatistic_unitProduct_sub_eq {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (j₀ : Fin n) :
    |orderedUStatistic (unitProductKernel m) (fun _ : Fin n ↦ (1 : I)) -
      orderedUStatistic (unitProductKernel m)
        (Function.update (fun _ : Fin n ↦ (1 : I)) j₀ 0)| =
      (m : ℝ) / (n : ℝ) := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hm hmn)
  have hemb_pos : (0 : ℝ) < Fintype.card (Fin m ↪ Fin n) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
  let x : Fin n → I := fun _ ↦ 1
  let x' : Fin n → I := Function.update x j₀ 0
  let S : Finset (Fin m ↪ Fin n) := Finset.univ.filter (fun e : Fin m ↪ Fin n ↦ j₀ ∈ Set.range e)
  have hx_one : ∀ e : Fin m ↪ Fin n, unitProductKernel m (x ∘ e) = 1 := fun _ ↦ by
    simp [unitProductKernel_def, x]
  have hx'_eval : ∀ e : Fin m ↪ Fin n,
      unitProductKernel m (x' ∘ e) = if j₀ ∈ Set.range e then 0 else 1 := fun e ↦ by
    by_cases hj : j₀ ∈ Set.range e
    · simp only [hj, ↓reduceIte, unitProductKernel_def]
      obtain ⟨i₀, hi₀⟩ := hj
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [x', ← hi₀]
    · simp only [hj, ↓reduceIte, unitProductKernel_def]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hij : e i ≠ j₀ := fun h ↦ hj ⟨i, h⟩
      simp [x', x, Function.update_of_ne hij]
  have hdiff : ∑ e : Fin m ↪ Fin n,
      (unitProductKernel m (x ∘ e) - unitProductKernel m (x' ∘ e)) = (S.card : ℝ) := by
    calc ∑ e : Fin m ↪ Fin n, (unitProductKernel m (x ∘ e) - unitProductKernel m (x' ∘ e))
        = ∑ e : Fin m ↪ Fin n, (if j₀ ∈ Set.range e then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [hx_one, hx'_eval]; split_ifs <;> ring
      _ = (S.card : ℝ) := by
            dsimp only [S]
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            split_ifs <;> simp
  have hinc : (S.card : ℝ) * (n : ℝ) = (m : ℝ) * (Fintype.card (Fin m ↪ Fin n) : ℝ) := by
    simpa only [Fintype.card_fin] using
      (by exact_mod_cast card_embedding_mem_range_mul_card j₀ :
        (S.card : ℝ) * (Fintype.card (Fin n) : ℝ) =
          (Fintype.card (Fin m) : ℝ) * (Fintype.card (Fin m ↪ Fin n) : ℝ))
  have hval : orderedUStatistic (unitProductKernel m) x -
      orderedUStatistic (unitProductKernel m) x' = (m : ℝ) / (n : ℝ) := by
    rw [orderedUStatistic_def, orderedUStatistic_def, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← Finset.sum_sub_distrib, hdiff]
    have hn_ne := hn_pos.ne'
    have hemb_ne := hemb_pos.ne'
    field_simp [hn_ne, hemb_ne]
    linarith [hinc]
  rw [hval, abs_of_nonneg (by positivity)]

/-- Concrete $\mathrm{Fin}\,2 \hookrightarrow \mathrm{Fin}\,3$ sharpness benchmark: flipping a
single sample coordinate in $[0, 1]$ changes the degree-$2$ `orderedUStatistic` of
`unitProductKernel 2` by exactly $2 / 3 = (1 - 0) \cdot |\mathrm{Fin}\,2| / |\mathrm{Fin}\,3|$. -/
theorem abs_orderedUStatistic_unitProduct_sub_eq_fin_two_fin_three :
    |orderedUStatistic (unitProductKernel 2) ![1, 1, 1] -
      orderedUStatistic (unitProductKernel 2) ![0, 1, 1]| = 2 / 3 := by
  have hx : (![1, 1, 1] : Fin 3 → I) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> rfl
  have hx' : (![0, 1, 1] : Fin 3 → I) = Function.update (fun _ : Fin 3 ↦ (1 : I)) 0 0 := by
    ext i; fin_cases i <;> rfl
  rw [hx, hx']
  simpa using abs_orderedUStatistic_unitProduct_sub_eq (m := 2) (n := 3) (by decide) (by decide) 0

private lemma integral_coe_unitInterval : ∫ u : I, (u : ℝ) ∂volume = 1 / 2 := by
  have hmap : ∫ u : I, (u : ℝ) ∂volume = ∫ x : ℝ, x ∂(volume.map ((↑) : I → ℝ)) :=
    (integral_map measurable_subtypeVal.aemeasurable aestronglyMeasurable_id).symm
  rw [hmap, unitInterval.measurePreserving_subtypeVal.map_eq,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- Under the uniform Lebesgue probability measure on `unitInterval`, the expectation of the
degree-$2$ symmetric kernel `unitProductKernel 2` under $\mathrm{volume}^{\otimes 2}$ is
$1 / 4$. -/
theorem integral_unitProductKernel_volume :
    ∫ y, unitProductKernel 2 y ∂Measure.pi (fun _ : Fin 2 ↦ (volume : Measure I)) = 1 / 4 := by
  have hfun : unitProductKernel 2 =
      fun y : Fin 2 → I ↦
        (fun p : I × I ↦ (p.1 : ℝ) * (p.2 : ℝ)) (MeasurableEquiv.finTwoArrow y) :=
    funext fun y ↦ by simp [unitProductKernel_def, Fin.prod_univ_two]
  rw [hfun, (measurePreserving_finTwoArrow (volume : Measure I)).integral_comp',
    integral_prod_mul (fun u : I ↦ (u : ℝ)) (fun u : I ↦ (u : ℝ)), integral_coe_unitInterval]
  norm_num

/-- Concrete non-vacuous sub-Gaussian concentration inequality on `(unitInterval, volume)` for the
degree-$2$ kernel `unitProductKernel 2`: for every $n \ge 2$ and $\eta \ge 0$,
$\mathrm{volume}^{\otimes n}\bigl(|U_{\mathrm{Fin}\,2}(h; x) - 1 / 4| \ge \eta\bigr) \le
2 \exp(-n \eta^2 / 2)$. -/
theorem measureReal_abs_orderedUStatistic_unitProductKernel_ge_le {n : ℕ} (hn : 2 ≤ n)
    {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : Fin n ↦ (volume : Measure I)).real
      {x | η ≤ |orderedUStatistic (unitProductKernel 2) x - 1 / 4|} ≤
      2 * Real.exp (-(n : ℝ) * η ^ 2 / 2) := by
  rw [← integral_unitProductKernel_volume]
  refine (measureReal_abs_orderedUStatistic_sub_integral_ge_le_unit (κ := Fin n)
    (volume : Measure I) (measurable_unitProductKernel 2) (unitProductKernel_mem_Icc 2)
    (by simp) (by simpa using hn) hη).trans_eq ?_
  simp only [Fintype.card_fin]
  ring_nf

/-- Concrete positive `IsBigOInProbabilityAt` benchmark on `(unitInterval, volume)`: the centered
degree-$2$ $U$-statistic of `unitProductKernel 2` satisfies both $O_{\mathbb{P}}(n^{-1/2})$ and
$O_{\mathbb{P}}\bigl(\sqrt{(\log n) / n}\bigr)$ under $\mathrm{volume}^{\otimes n}$. -/
theorem isBigOInProbabilityAt_orderedUStatistic_unitProductKernel :
    IsBigOInProbabilityAt atTop (fun n ↦ Measure.pi fun _ : Fin n ↦ (volume : Measure I))
      (fun (n : ℕ) (x : Fin n → I) ↦ orderedUStatistic (unitProductKernel 2) x - 1 / 4)
      (fun n ↦ Real.sqrt (1 / (n : ℝ))) ∧
    IsBigOInProbabilityAt atTop (fun n ↦ Measure.pi fun _ : Fin n ↦ (volume : Measure I))
      (fun (n : ℕ) (x : Fin n → I) ↦ orderedUStatistic (unitProductKernel 2) x - 1 / 4)
      (fun n ↦ Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) := by
  rw [← integral_unitProductKernel_volume]
  exact ⟨isBigOInProbabilityAt_orderedUStatistic_inv_sqrt (by decide) (volume : Measure I)
      (measurable_unitProductKernel 2) zero_lt_one (unitProductKernel_mem_Icc 2),
    isBigOInProbabilityAt_orderedUStatistic_sqrt_log_div (by decide) (volume : Measure I)
      (measurable_unitProductKernel 2) zero_lt_one (unitProductKernel_mem_Icc 2)⟩

/-- Negative sharpness witness on `(unitInterval, volume)`: the uncentered degree-$2$
$U$-statistic of `unitProductKernel 2` (which concentrates around $1 / 4 \ne 0$) is **not**
$O_{\mathbb{P}}(n^{-1/2})$. -/
theorem not_isBigOInProbabilityAt_uncentered_unitProductKernel :
    ¬ IsBigOInProbabilityAt atTop (fun n ↦ Measure.pi fun _ : Fin n ↦ (volume : Measure I))
      (fun (n : ℕ) (x : Fin n → I) ↦ orderedUStatistic (unitProductKernel 2) x)
      (fun n ↦ Real.sqrt (1 / (n : ℝ))) := by
  intro hbig
  obtain ⟨M, hM, htail⟩ := hbig (1 / 4) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp htail
  let N₁ : ℕ := max (max N₀ 2) (Nat.ceil (64 * M ^ 2 + 128 * Real.log 4) + 1)
  have hN₁_ge_N₀ : N₀ ≤ N₁ := (le_max_left N₀ 2).trans (le_max_left _ _)
  have hN₁_ge_two : 2 ≤ N₁ := (le_max_right N₀ 2).trans (le_max_left _ _)
  have hN₁_gt : 64 * M ^ 2 + 128 * Real.log 4 < (N₁ : ℝ) := by
    have hceil : 64 * M ^ 2 + 128 * Real.log 4 ≤ (Nat.ceil (64 * M ^ 2 + 128 * Real.log 4) : ℝ) :=
      Nat.le_ceil _
    have hstep : (Nat.ceil (64 * M ^ 2 + 128 * Real.log 4) + 1 : ℕ) ≤ N₁ := le_max_right _ _
    have hstepR : ((Nat.ceil (64 * M ^ 2 + 128 * Real.log 4) : ℝ) + 1) ≤ (N₁ : ℝ) := by
      exact_mod_cast hstep
    linarith
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hN₁_pos : (0 : ℝ) < N₁ := by positivity
  have hM_small : M * |Real.sqrt (1 / (N₁ : ℝ))| < 1 / 8 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hlt_sq : (M * Real.sqrt (1 / (N₁ : ℝ))) ^ 2 < (1 / 8 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : 64 * M ^ 2 < (N₁ : ℝ) := by linarith
      rw [ mul_one_div, div_lt_iff₀ hN₁_pos]
      linarith
    nlinarith [Real.sqrt_nonneg (1 / (N₁ : ℝ))]
  let P₁ : Measure (Fin N₁ → I) := Measure.pi fun _ : Fin N₁ ↦ (volume : Measure I)
  have hconc := measureReal_abs_orderedUStatistic_unitProductKernel_ge_le hN₁_ge_two
    (η := (1 / 8 : ℝ)) (by norm_num)
  have hexp_lt : 2 * Real.exp (-(N₁ : ℝ) * (1 / 8 : ℝ) ^ 2 / 2) < 1 / 2 := by
    have hexp_arg : -(N₁ : ℝ) * (1 / 8 : ℝ) ^ 2 / 2 < -Real.log 4 := by nlinarith
    calc 2 * Real.exp (-(N₁ : ℝ) * (1 / 8 : ℝ) ^ 2 / 2)
        < 2 * Real.exp (-Real.log 4) := by gcongr
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
  have huniv : (1 : ℝ) = P₁.real Set.univ := by simp
  have hcov : (Set.univ : Set (Fin N₁ → I)) ⊆
      {x | M * |Real.sqrt (1 / (N₁ : ℝ))| < |orderedUStatistic (unitProductKernel 2) x|} ∪
        {x | (1 / 8 : ℝ) ≤ |orderedUStatistic (unitProductKernel 2) x - 1 / 4|} := fun x _ ↦ by
    by_cases hc : (1 / 8 : ℝ) ≤ |orderedUStatistic (unitProductKernel 2) x - 1 / 4|
    · exact Or.inr hc
    · push Not at hc
      refine Or.inl (lt_of_lt_of_le hM_small ?_)
      have h1 : (1 / 4 : ℝ) - orderedUStatistic (unitProductKernel 2) x < 1 / 8 :=
        (abs_lt.mp (by rwa [abs_sub_comm] at hc)).2
      have h2 : 1 / 8 < orderedUStatistic (unitProductKernel 2) x := by linarith
      exact h2.le.trans (le_abs_self _)
  have h1_le : (1 : ℝ) ≤
      P₁.real {x | M * |Real.sqrt (1 / (N₁ : ℝ))| < |orderedUStatistic (unitProductKernel 2) x|} +
        P₁.real {x | (1 / 8 : ℝ) ≤ |orderedUStatistic (unitProductKernel 2) x - 1 / 4|} :=
    huniv.trans_le ((measureReal_mono hcov).trans (measureReal_union_le _ _))
  have hbad := hN₀ N₁ hN₁_ge_N₀
  linarith

end Benchmarks

end ProbabilityTheory
