module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# $M_0$-Convergence of Measures on Normed Spaces

This module develops the $M_0$-topology and Portmanteau theory for Borel measures that vanish at
the origin and are finite away from the origin on arbitrary normed (and Banach) spaces:

1. **Measures finite away from zero (`MeasureTheory.IsFiniteAwayFromZero`)**: measures $\mu$ on a
   normed group $E$ satisfying $\mu(\{0\}) = 0$ and $\mu(\{x : r \le \|x\|\}) < \infty$ for all
   $r > 0$, with algebraic closure, finiteness and restricted `IsFiniteMeasure` on sets bounded
   away from $0$, $\sigma$-finiteness, countability of charged origin-centered spheres, and
   punctured marginal pushforwards on products $E_1 \times E_2$.
2. **Test functions vanishing near zero (`MeasureTheory.VanishesNearZero`)**: real-valued
   functions vanishing on an open ball around $0$, closed under linear combinations, products, and
   coordinate projections on $E_1 \times E_2$, and integrable against measures in
   `IsFiniteAwayFromZero` when bounded and continuous.
3. **$M_0$-convergence (`MeasureTheory.TendstoM0`)**: convergence of integrals against bounded
   continuous functions in `VanishesNearZero` along a filter `l`, with filter functoriality,
   constant-family convergence, and convergence for continuous bounded maps vanishing near zero.
4. **Portmanteau equivalence, continuous mapping, and marginals**: equivalence along any countably
   generated filter between `TendstoM0` and convergence on measurable continuity sets bounded away
   from $0$ (`MeasureTheory.tendstoM0_iff_forall_continuitySet`), almost-sure continuous mapping
   (`TendstoM0.tendsto_integral_of_ae_continuousAt_away`), and punctured marginal pushforwards
   (`TendstoM0.fst_marginal`, `TendstoM0.snd_marginal`).
5. **Non-vacuity and sharpness witnesses**: positive and negative witnesses on $\mathbb{R}$
   (including an infinite-mass discrete measure in `IsFiniteAwayFromZero`) and on
   `lp (fun _ : ℕ ↦ ℝ) 2`, showing that orthonormal basis Dirac masses have no $M_0$-limit.

## Main declarations

* `MeasureTheory.IsFiniteAwayFromZero`, `MeasureTheory.isFiniteAwayFromZero_def`,
  `MeasureTheory.isFiniteAwayFromZero_iff`, `MeasureTheory.IsFiniteAwayFromZero.zero`,
  `MeasureTheory.IsFiniteAwayFromZero.of_isFiniteMeasure_of_singleton_zero`,
  `MeasureTheory.IsFiniteAwayFromZero.add`, `MeasureTheory.IsFiniteAwayFromZero.smul`,
  `MeasureTheory.IsFiniteAwayFromZero.restrict`,
  `MeasureTheory.IsFiniteAwayFromZero.measure_lt_top_of_away`,
  `MeasureTheory.IsFiniteAwayFromZero.measure_ne_top_of_away`,
  `MeasureTheory.IsFiniteAwayFromZero.isFiniteMeasure_restrict_away`,
  `MeasureTheory.IsFiniteAwayFromZero.sigmaFinite`,
  `MeasureTheory.IsFiniteAwayFromZero.countable_sphere_measure_ne_zero`,
  `MeasureTheory.IsFiniteAwayFromZero.exists_sphere_measure_eq_zero`,
  `MeasureTheory.IsFiniteAwayFromZero.fst`, `MeasureTheory.IsFiniteAwayFromZero.snd`.
* `MeasureTheory.VanishesNearZero`, `MeasureTheory.vanishesNearZero_def`,
  `MeasureTheory.vanishesNearZero_iff`, `MeasureTheory.VanishesNearZero.apply_zero`,
  `MeasureTheory.VanishesNearZero.zero`, `MeasureTheory.VanishesNearZero.const_mul`,
  `MeasureTheory.VanishesNearZero.neg`, `MeasureTheory.VanishesNearZero.add`,
  `MeasureTheory.VanishesNearZero.sub`, `MeasureTheory.VanishesNearZero.mul_left`,
  `MeasureTheory.VanishesNearZero.mul_right`, `MeasureTheory.VanishesNearZero.comp_fst_of_prod`,
  `MeasureTheory.VanishesNearZero.comp_snd_of_prod`,
  `MeasureTheory.VanishesNearZero.integrable_of_isFiniteAwayFromZero`.
* `MeasureTheory.TendstoM0`, `MeasureTheory.tendstoM0_def`, `MeasureTheory.tendstoM0_iff`,
  `MeasureTheory.TendstoM0.isFiniteAwayFromZero_limit`,
  `MeasureTheory.TendstoM0.eventually_isFiniteAwayFromZero`, `MeasureTheory.TendstoM0.mono_left`,
  `MeasureTheory.TendstoM0.comp_tendsto`, `MeasureTheory.tendstoM0_const`,
  `MeasureTheory.TendstoM0.tendsto_integral_of_vanishesNearZero`,
  `MeasureTheory.TendstoM0.tendsto_measure_of_null_frontier_of_away`,
  `MeasureTheory.TendstoM0.tendsto_measureReal_of_null_frontier_of_away`,
  `MeasureTheory.tendstoM0_of_forall_continuitySet`,
  `MeasureTheory.tendstoM0_iff_forall_continuitySet`,
  `MeasureTheory.TendstoM0.tendsto_integral_of_ae_continuousAt_away`,
  `MeasureTheory.TendstoM0.fst_marginal`, `MeasureTheory.TendstoM0.snd_marginal`.
* `MeasureTheory.isFiniteAwayFromZero_dirac_of_ne_zero`,
  `MeasureTheory.not_isFiniteAwayFromZero_dirac_zero`,
  `MeasureTheory.exists_isFiniteAwayFromZero_infinite_real`,
  `MeasureTheory.tendstoM0_dirac_inv_add_one_real`,
  `MeasureTheory.not_tendstoM0_dirac_two_one_real`, `MeasureTheory.not_tendstoM0_dirac_zero_real`,
  `MeasureTheory.tendstoM0_dirac_of_tendsto`, `MeasureTheory.not_tendstoM0_dirac_of_separated`,
  `MeasureTheory.exists_tendstoM0_lp_two_witness`,
  `MeasureTheory.exists_not_tendstoM0_sphere_lp_two_witness`.

## Source correspondence

Literature basis: Hult and Lindskog (2006), *Regular variation for measures on metric spaces*;
Meinguet and Segers (2010), *Regularly varying time series in Banach spaces*.

## References

* Mihyun Kim, Piotr Kokoszka, *Extremal correlation coefficient for functional data*,
  arXiv:2405.17318 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Measures finite away from zero -/

section IsFiniteAwayFromZero

/-- A measure `μ` on a normed group `E` is *finite away from zero* if `μ {0} = 0` and
`μ {x : E | r ≤ ‖x‖} < ∞` for every `r > 0`. -/
def IsFiniteAwayFromZero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) : Prop :=
  μ {0} = 0 ∧ ∀ r : ℝ, 0 < r → μ {x : E | r ≤ ‖x‖} < ∞

/-- Definitional unfolding of `MeasureTheory.IsFiniteAwayFromZero`. -/
theorem isFiniteAwayFromZero_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) :
    IsFiniteAwayFromZero μ = (μ {0} = 0 ∧ ∀ r : ℝ, 0 < r → μ {x : E | r ≤ ‖x‖} < ∞) := rfl

/-- `simp` / `grind` characterization of `MeasureTheory.IsFiniteAwayFromZero`. -/
@[simp, grind =]
theorem isFiniteAwayFromZero_iff {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} :
    IsFiniteAwayFromZero μ ↔ μ {0} = 0 ∧ ∀ r : ℝ, 0 < r → μ {x : E | r ≤ ‖x‖} < ∞ := Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A measure finite away from zero assigns zero mass to `{0}`. -/
theorem IsFiniteAwayFromZero.measure_singleton_zero {μ : Measure E}
    (hμ : IsFiniteAwayFromZero μ) : μ {0} = 0 := hμ.1

/-- A measure finite away from zero assigns finite mass to `{x : E | r ≤ ‖x‖}` for `r > 0`. -/
theorem IsFiniteAwayFromZero.measure_ge_lt_top {μ : Measure E}
    (hμ : IsFiniteAwayFromZero μ) {r : ℝ} (hr : 0 < r) : μ {x : E | r ≤ ‖x‖} < ∞ := hμ.2 r hr

/-- The zero measure is finite away from zero. -/
theorem IsFiniteAwayFromZero.zero : IsFiniteAwayFromZero (0 : Measure E) :=
  ⟨by simp, fun _ _ ↦ by simp⟩

/-- Every finite measure vanishing on `{0}` is finite away from zero. -/
theorem IsFiniteAwayFromZero.of_isFiniteMeasure_of_singleton_zero {μ : Measure E}
    [IsFiniteMeasure μ] (h0 : μ {0} = 0) : IsFiniteAwayFromZero μ :=
  ⟨h0, fun _ _ ↦ measure_lt_top μ _⟩

/-- The sum of two measures finite away from zero is finite away from zero. -/
theorem IsFiniteAwayFromZero.add {μ ν : Measure E} (hμ : IsFiniteAwayFromZero μ)
    (hν : IsFiniteAwayFromZero ν) : IsFiniteAwayFromZero (μ + ν) :=
  ⟨by simp [hμ.1, hν.1], fun r hr ↦ by simp [ENNReal.add_lt_top, hμ.2 r hr, hν.2 r hr]⟩

/-- Finite scalar multiplication preserves `IsFiniteAwayFromZero`. -/
theorem IsFiniteAwayFromZero.smul {μ : Measure E} (hμ : IsFiniteAwayFromZero μ) {c : ℝ≥0∞}
    (hc : c ≠ ∞) : IsFiniteAwayFromZero (c • μ) :=
  ⟨by simp [hμ.1], fun r hr ↦ by simp [ENNReal.mul_lt_top hc.lt_top (hμ.2 r hr)]⟩

/-- Restriction to any subset preserves `IsFiniteAwayFromZero`. -/
theorem IsFiniteAwayFromZero.restrict {μ : Measure E} (hμ : IsFiniteAwayFromZero μ) (s : Set E) :
    IsFiniteAwayFromZero (μ.restrict s) :=
  ⟨le_antisymm ((Measure.restrict_apply_le s {0}).trans_eq hμ.1) bot_le,
    fun r hr ↦ (Measure.restrict_apply_le s _).trans_lt (hμ.2 r hr)⟩

/-- Any set bounded away from `0` has finite `μ`-measure when `μ` is finite away from zero. -/
theorem IsFiniteAwayFromZero.measure_lt_top_of_away {μ : Measure E}
    (hμ : IsFiniteAwayFromZero μ) {A : Set E} (hA : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, r ≤ ‖x‖) :
    μ A < ∞ :=
  let ⟨r, hr, hsub⟩ := hA; (measure_mono fun x hx ↦ hsub x hx).trans_lt (hμ.2 r hr)

/-- Any set bounded away from `0` has `μ`-measure different from `∞`. -/
theorem IsFiniteAwayFromZero.measure_ne_top_of_away {μ : Measure E}
    (hμ : IsFiniteAwayFromZero μ) {A : Set E} (hA : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, r ≤ ‖x‖) :
    μ A ≠ ∞ := (hμ.measure_lt_top_of_away hA).ne

/-- Restricting a measure finite away from zero to a set bounded away from `0` is finite. -/
theorem IsFiniteAwayFromZero.isFiniteMeasure_restrict_away {μ : Measure E}
    (hμ : IsFiniteAwayFromZero μ) {A : Set E} (hA : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, r ≤ ‖x‖) :
    IsFiniteMeasure (μ.restrict A) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hμ.measure_lt_top_of_away hA⟩

/-- Every measure finite away from zero is $\sigma$-finite. -/
theorem IsFiniteAwayFromZero.sigmaFinite {μ : Measure E} (hμ : IsFiniteAwayFromZero μ) :
    SigmaFinite μ := by
  refine ⟨⟨⟨fun n ↦ Nat.casesOn n {0} fun k ↦ {x : E | 1 / ((k : ℝ) + 1) ≤ ‖x‖},
    fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · cases n with | zero => simp [hμ.1] | succ k => exact hμ.2 _ (by positivity)
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx); exact ⟨k + 1, hk.le⟩

/-- A measure finite away from zero charges at most countably many spheres centered at `0`. -/
theorem IsFiniteAwayFromZero.countable_sphere_measure_ne_zero [OpensMeasurableSpace E]
    {μ : Measure E} (hμ : IsFiniteAwayFromZero μ) :
    {r : ℝ | 0 < r ∧ μ (Metric.sphere (0 : E) r) ≠ 0}.Countable := by
  have : SigmaFinite μ := hμ.sigmaFinite
  have hdisj : Pairwise (Function.onFun Disjoint fun r : ℝ ↦ Metric.sphere (0 : E) r) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne ((mem_sphere_zero_iff_norm.mp hx₁).symm.trans (mem_sphere_zero_iff_norm.mp hx₂))
  exact (Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ isClosed_sphere.measurableSet)
    hdisj).mono fun _ hr ↦ pos_iff_ne_zero.mpr hr.2

/-- In any nonempty open interval `(a, b)` with `0 ≤ a`, some radius `r` has zero sphere mass. -/
theorem IsFiniteAwayFromZero.exists_sphere_measure_eq_zero [OpensMeasurableSpace E]
    {μ : Measure E} (hμ : IsFiniteAwayFromZero μ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, μ (Metric.sphere (0 : E) r) = 0 := by
  by_contra hnot; push Not at hnot
  have hsub : Set.Ioo a b ⊆ {r : ℝ | 0 < r ∧ μ (Metric.sphere (0 : E) r) ≠ 0} :=
    fun r hr ↦ ⟨ha.trans_lt hr.1, hnot r hr⟩
  exact (Cardinal.Real.Ioo_countable_iff.mp (hμ.countable_sphere_measure_ne_zero.mono hsub)).not_gt
    hab

/-- Restricting the first-coordinate pushforward of a measure finite away from zero on `E₁ × E₂`
off `{0}` yields a measure finite away from zero on `E₁`. -/
theorem IsFiniteAwayFromZero.fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [MeasurableSpace E₁] [OpensMeasurableSpace E₁] [MeasurableSpace E₂]
    {μ : Measure (E₁ × E₂)} (hμ : IsFiniteAwayFromZero μ) :
    IsFiniteAwayFromZero ((μ.map Prod.fst).restrict ({0}ᶜ)) := by
  refine ⟨?_, fun r hr ↦ (Measure.restrict_apply_le _ _).trans_lt ?_⟩
  · rw [Measure.restrict_apply isClosed_singleton.measurableSet, inter_compl_self, measure_empty]
  · have hA : MeasurableSet {x : E₁ | r ≤ ‖x‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    rw [Measure.map_apply measurable_fst hA]
    exact (measure_mono fun p hp ↦ le_trans hp (norm_fst_le p)).trans_lt (hμ.2 r hr)

/-- Restricting the second-coordinate pushforward of a measure finite away from zero on `E₁ × E₂`
off `{0}` yields a measure finite away from zero on `E₂`. -/
theorem IsFiniteAwayFromZero.snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] [MeasurableSpace E₁] [MeasurableSpace E₂] [OpensMeasurableSpace E₂]
    {μ : Measure (E₁ × E₂)} (hμ : IsFiniteAwayFromZero μ) :
    IsFiniteAwayFromZero ((μ.map Prod.snd).restrict ({0}ᶜ)) := by
  refine ⟨?_, fun r hr ↦ (Measure.restrict_apply_le _ _).trans_lt ?_⟩
  · rw [Measure.restrict_apply isClosed_singleton.measurableSet, inter_compl_self, measure_empty]
  · have hA : MeasurableSet {x : E₂ | r ≤ ‖x‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    rw [Measure.map_apply measurable_snd hA]
    exact (measure_mono fun p hp ↦ le_trans hp (norm_snd_le p)).trans_lt (hμ.2 r hr)

end IsFiniteAwayFromZero

/-! ### 2. Functions vanishing near zero -/

section VanishesNearZero

/-- A function `f : E → ℝ` *vanishes near zero* if it vanishes on an open ball centered at `0`. -/
def VanishesNearZero {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x : E, ‖x‖ < r → f x = 0

/-- Definitional unfolding of `MeasureTheory.VanishesNearZero`. -/
theorem vanishesNearZero_def {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) :
    VanishesNearZero f = ∃ r : ℝ, 0 < r ∧ ∀ x : E, ‖x‖ < r → f x = 0 := rfl

/-- `simp` / `grind` characterization of `MeasureTheory.VanishesNearZero`. -/
@[simp, grind =]
theorem vanishesNearZero_iff {E : Type*} [NormedAddCommGroup E] {f : E → ℝ} :
    VanishesNearZero f ↔ ∃ r : ℝ, 0 < r ∧ ∀ x : E, ‖x‖ < r → f x = 0 := Iff.rfl

variable {E : Type*} [NormedAddCommGroup E]

/-- Any function vanishing near zero vanishes at `0`. -/
theorem VanishesNearZero.apply_zero {f : E → ℝ} (hf : VanishesNearZero f) : f 0 = 0 :=
  let ⟨r, hr, hz⟩ := hf; hz 0 (by simpa using hr)

/-- The zero function vanishes near zero. -/
theorem VanishesNearZero.zero : VanishesNearZero (0 : E → ℝ) := ⟨1, one_pos, fun _ _ ↦ rfl⟩

/-- Scalar multiplication preserves vanishing near zero. -/
theorem VanishesNearZero.const_mul {f : E → ℝ} (hf : VanishesNearZero f) (c : ℝ) :
    VanishesNearZero (fun x ↦ c * f x) :=
  let ⟨r, hr, hz⟩ := hf; ⟨r, hr, fun x hx ↦ by dsimp only; rw [hz x hx, mul_zero]⟩

/-- Negation preserves vanishing near zero. -/
theorem VanishesNearZero.neg {f : E → ℝ} (hf : VanishesNearZero f) : VanishesNearZero (-f) :=
  let ⟨r, hr, hz⟩ := hf; ⟨r, hr, fun x hx ↦ by simp [hz x hx]⟩

/-- The sum of two functions vanishing near zero vanishes near zero. -/
theorem VanishesNearZero.add {f g : E → ℝ} (hf : VanishesNearZero f) (hg : VanishesNearZero g) :
    VanishesNearZero (f + g) := by
  obtain ⟨r₁, hr₁, h₁⟩ := hf; obtain ⟨r₂, hr₂, h₂⟩ := hg
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x hx ↦ by
    simp [h₁ x (hx.trans_le (min_le_left _ _)), h₂ x (hx.trans_le (min_le_right _ _))]⟩

/-- The difference of two functions vanishing near zero vanishes near zero. -/
theorem VanishesNearZero.sub {f g : E → ℝ} (hf : VanishesNearZero f) (hg : VanishesNearZero g) :
    VanishesNearZero (f - g) := by simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Multiplying on the left by any function preserves vanishing near zero. -/
theorem VanishesNearZero.mul_left {f : E → ℝ} (g : E → ℝ) (hf : VanishesNearZero f) :
    VanishesNearZero (g * f) :=
  let ⟨r, hr, hz⟩ := hf; ⟨r, hr, fun x hx ↦ by simp [hz x hx]⟩

/-- Multiplying on the right by any function preserves vanishing near zero. -/
theorem VanishesNearZero.mul_right {f : E → ℝ} (hf : VanishesNearZero f) (g : E → ℝ) :
    VanishesNearZero (f * g) :=
  let ⟨r, hr, hz⟩ := hf; ⟨r, hr, fun x hx ↦ by simp [hz x hx]⟩

/-- Pulling back a function vanishing near zero along `Prod.fst` vanishes near `(0, 0)`. -/
theorem VanishesNearZero.comp_fst_of_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {f : E₁ → ℝ} (hf : VanishesNearZero f) :
    VanishesNearZero (fun p : E₁ × E₂ ↦ f p.1) :=
  let ⟨r, hr, hzero⟩ := hf; ⟨r, hr, fun p hp ↦ hzero p.1 ((norm_fst_le p).trans_lt hp)⟩

/-- Pulling back a function vanishing near zero along `Prod.snd` vanishes near `(0, 0)`. -/
theorem VanishesNearZero.comp_snd_of_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {f : E₂ → ℝ} (hf : VanishesNearZero f) :
    VanishesNearZero (fun p : E₁ × E₂ ↦ f p.2) :=
  let ⟨r, hr, hzero⟩ := hf; ⟨r, hr, fun p hp ↦ hzero p.2 ((norm_snd_le p).trans_lt hp)⟩

/-- Every bounded continuous function vanishing near zero is integrable against any measure
finite away from zero when open sets are measurable. -/
theorem VanishesNearZero.integrable_of_isFiniteAwayFromZero [MeasurableSpace E]
    [OpensMeasurableSpace E] {f : E →ᵇ ℝ} (hf : VanishesNearZero f) {μ : Measure E}
    (hμ : IsFiniteAwayFromZero μ) : Integrable f μ := by
  obtain ⟨r, hr, hzero⟩ := hf
  have hA : MeasurableSet {x : E | r ≤ ‖x‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  refine ((integrableOn_const (C := ‖f‖) (hs := (hμ.2 r hr).ne)).integrable_indicator hA).mono'
    f.continuous.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  by_cases hx : r ≤ ‖x‖
  · simp only [mem_ofPred_eq, hx, indicator_of_mem, Real.norm_eq_abs]; exact f.norm_coe_le_norm x
  · simp [hx, hzero x (not_le.mp hx)]

end VanishesNearZero

/-! ### 3. $M_0$-convergence of measures -/

section TendstoM0

/-- A family `μs` converges in $M_0$ along `l` to `μ` if `μ` is finite away from zero, `μs i` is
eventually finite away from zero, and integrals converge on bounded continuous maps vanishing near
zero. -/
def TendstoM0 {ι E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μs : ι → Measure E) (l : Filter ι) (μ : Measure E) : Prop :=
  IsFiniteAwayFromZero μ ∧ (∀ᶠ i in l, IsFiniteAwayFromZero (μs i)) ∧
    ∀ f : E →ᵇ ℝ, VanishesNearZero f → Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ))

/-- Definitional unfolding of `MeasureTheory.TendstoM0`. -/
theorem tendstoM0_def {ι E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μs : ι → Measure E) (l : Filter ι) (μ : Measure E) :
    TendstoM0 μs l μ =
      (IsFiniteAwayFromZero μ ∧ (∀ᶠ i in l, IsFiniteAwayFromZero (μs i)) ∧
        ∀ f : E →ᵇ ℝ, VanishesNearZero f →
          Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ))) := rfl

/-- `simp` / `grind` characterization of `MeasureTheory.TendstoM0`. -/
@[simp, grind =]
theorem tendstoM0_iff {ι E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μs : ι → Measure E} {l : Filter ι} {μ : Measure E} :
    TendstoM0 μs l μ ↔
      IsFiniteAwayFromZero μ ∧ (∀ᶠ i in l, IsFiniteAwayFromZero (μs i)) ∧
        ∀ f : E →ᵇ ℝ, VanishesNearZero f →
          Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := Iff.rfl

variable {ι κ E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The limit measure of an $M_0$-convergent family is finite away from zero. -/
theorem TendstoM0.isFiniteAwayFromZero_limit {μs : ι → Measure E} {l : Filter ι}
    {μ : Measure E} (h : TendstoM0 μs l μ) : IsFiniteAwayFromZero μ := h.1

/-- An $M_0$-convergent family is eventually finite away from zero. -/
theorem TendstoM0.eventually_isFiniteAwayFromZero {μs : ι → Measure E} {l : Filter ι}
    {μ : Measure E} (h : TendstoM0 μs l μ) : ∀ᶠ i in l, IsFiniteAwayFromZero (μs i) := h.2.1

/-- $M_0$-convergence is preserved under precomposition with a map tending to the base filter. -/
theorem TendstoM0.comp_tendsto {μs : ι → Measure E} {l : Filter ι} {l' : Filter κ}
    {μ : Measure E} {u : κ → ι} (h : TendstoM0 μs l μ) (hu : Tendsto u l' l) :
    TendstoM0 (fun k ↦ μs (u k)) l' μ :=
  ⟨h.1, hu.eventually h.2.1, fun f hf ↦ (h.2.2 f hf).comp hu⟩

/-- $M_0$-convergence is antitone in the filter argument. -/
theorem TendstoM0.mono_left {μs : ι → Measure E} {l₁ l₂ : Filter ι} {μ : Measure E}
    (h : TendstoM0 μs l₂ μ) (hl : l₁ ≤ l₂) : TendstoM0 μs l₁ μ :=
  h.comp_tendsto (tendsto_id'.2 hl)

/-- Any constant family of a measure finite away from zero converges in $M_0$ to itself. -/
theorem tendstoM0_const {μ : Measure E} (hμ : IsFiniteAwayFromZero μ) (l : Filter ι) :
    TendstoM0 (fun _ ↦ μ) l μ :=
  ⟨hμ, Eventually.of_forall fun _ ↦ hμ, fun _ _ ↦ tendsto_const_nhds⟩

/-- Under $M_0$-convergence, integrals converge for continuous bounded functions vanishing near
zero. -/
theorem TendstoM0.tendsto_integral_of_vanishesNearZero {μs : ι → Measure E} {l : Filter ι}
    {μ : Measure E} (h : TendstoM0 μs l μ) {f : E → ℝ} (hfc : Continuous f)
    (hfb : Bornology.IsBounded (Set.range f)) (hf0 : VanishesNearZero f) :
    Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hfb
  exact h.2.2 (BoundedContinuousFunction.ofNormedAddCommGroup f hfc C
    fun x ↦ hC _ (mem_range_self x)) hf0

end TendstoM0

/-! ### 4. Portmanteau characterization, continuous mapping, and marginals -/

section RadialRamp

variable {E : Type*} [NormedAddCommGroup E]

private noncomputable def radialRamp (s₁ s₂ : ℝ) (x : E) : ℝ :=
  min 1 (max 0 ((‖x‖ - s₁) / (s₂ - s₁)))

private lemma continuous_radialRamp (s₁ s₂ : ℝ) : Continuous (radialRamp (E := E) s₁ s₂) :=
  continuous_const.min <| continuous_const.max <| (continuous_norm.sub continuous_const).div_const _

private lemma radialRamp_nonneg (s₁ s₂ : ℝ) (x : E) : 0 ≤ radialRamp s₁ s₂ x :=
  le_min zero_le_one (le_max_left _ _)

private lemma radialRamp_le_one (s₁ s₂ : ℝ) (x : E) : radialRamp s₁ s₂ x ≤ 1 := min_le_left _ _

private lemma radialRamp_eq_zero_of_le {s₁ s₂ : ℝ} (hs : s₁ < s₂) {x : E} (hx : ‖x‖ ≤ s₁) :
    radialRamp s₁ s₂ x = 0 := by
  have hle : (‖x‖ - s₁) / (s₂ - s₁) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [radialRamp, max_eq_left hle]

private lemma radialRamp_eq_one_of_le {s₁ s₂ : ℝ} (hs : s₁ < s₂) {x : E} (hx : s₂ ≤ ‖x‖) :
    radialRamp s₁ s₂ x = 1 := by
  have hge : 1 ≤ (‖x‖ - s₁) / (s₂ - s₁) := (one_le_div (by linarith)).mpr (by linarith)
  simp [radialRamp, min_eq_left (hge.trans (le_max_right _ _))]

private lemma vanishesNearZero_radialRamp {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    VanishesNearZero (radialRamp (E := E) s₁ s₂) :=
  ⟨s₁, hs₁, fun _ hx ↦ radialRamp_eq_zero_of_le hs hx.le⟩

private noncomputable def radialRampBCF (s₁ s₂ : ℝ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (radialRamp s₁ s₂) (continuous_radialRamp s₁ s₂) 1
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (radialRamp_nonneg s₁ s₂ x)]; exact radialRamp_le_one ..

end RadialRamp

section Portmanteau

variable {ι E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

private lemma isFiniteMeasure_withDensity_radialRamp {ρ : Measure E}
    (hρ : IsFiniteAwayFromZero ρ) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (radialRamp s₁ s₂ x)) := ⟨by
  have hB : MeasurableSet {x : E | s₁ ≤ ‖x‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  calc ∫⁻ x, ENNReal.ofReal (radialRamp s₁ s₂ x) ∂ρ
      ≤ ∫⁻ x, {x : E | s₁ ≤ ‖x‖}.indicator (fun _ ↦ 1) x ∂ρ := lintegral_mono fun x ↦ by
        by_cases hx : s₁ ≤ ‖x‖
        · simp [hx, radialRamp_le_one]
        · simp [hx, radialRamp_eq_zero_of_le hs (not_le.mp hx).le]
    _ = ρ {x : E | s₁ ≤ ‖x‖} := by rw [lintegral_indicator hB, setLIntegral_one]
    _ < ∞ := hρ.2 s₁ hs₁⟩

private noncomputable def radialFiniteMeasure (ρ : Measure E) (s₁ s₂ : ℝ) (hs₁ : 0 < s₁)
    (hs : s₁ < s₂) : FiniteMeasure E := by
  classical
  exact if hρ : IsFiniteAwayFromZero ρ then
    ⟨ρ.withDensity fun x ↦ ENNReal.ofReal (radialRamp s₁ s₂ x),
      isFiniteMeasure_withDensity_radialRamp hρ hs₁ hs⟩ else 0

private lemma radialFiniteMeasure_toMeasure {ρ : Measure E} (hρ : IsFiniteAwayFromZero ρ)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    (radialFiniteMeasure ρ s₁ s₂ hs₁ hs : Measure E) =
      ρ.withDensity fun x ↦ ENNReal.ofReal (radialRamp s₁ s₂ x) :=
  congrArg FiniteMeasure.toMeasure (dite_eq_left hρ)

private lemma withDensity_radialRamp_restrict_eq {ρ : Measure E} {s₁ s₂ r : ℝ} (hs : s₁ < s₂)
    (hr : s₂ ≤ r) :
    (ρ.withDensity fun x ↦ ENNReal.ofReal (radialRamp s₁ s₂ x)).restrict {x : E | r ≤ ‖x‖} =
      ρ.restrict {x : E | r ≤ ‖x‖} := by
  have hB : MeasurableSet {x : E | r ≤ ‖x‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  ext t ht
  rw [Measure.restrict_apply ht, Measure.restrict_apply ht, withDensity_apply _ (ht.inter hB)]
  exact (setLIntegral_congr_fun (ht.inter hB) fun x hx ↦ by
    simp [radialRamp_eq_one_of_le hs (hr.trans hx.2)]).trans (setLIntegral_one _)

omit [OpensMeasurableSpace E] in
private lemma withDensity_radialRamp_le (ρ : Measure E) (s₁ s₂ : ℝ) :
    ρ.withDensity (fun x ↦ ENNReal.ofReal (radialRamp s₁ s₂ x)) ≤ ρ := by
  refine Measure.le_iff.mpr fun t ht ↦ ?_; rw [withDensity_apply _ ht]
  exact (setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun x _ ↦
    ENNReal.ofReal_le_one.mpr (radialRamp_le_one s₁ s₂ x))).trans_eq (setLIntegral_one _)

private lemma tendsto_radialFiniteMeasure {μs : ι → Measure E} {l : Filter ι}
    {μ : Measure E} (h : TendstoM0 μs l μ) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    Tendsto (fun i ↦ radialFiniteMeasure (μs i) s₁ s₂ hs₁ hs) l
      (𝓝 (radialFiniteMeasure μ s₁ s₂ hs₁ hs)) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have hw : Measurable fun x : E ↦ ENNReal.ofReal (radialRamp s₁ s₂ x) :=
    (continuous_radialRamp s₁ s₂).measurable.ennreal_ofReal
  let g : E →ᵇ ℝ := (radialRampBCF s₁ s₂) * f
  have hg_van : VanishesNearZero g := by
    have hcoe : (g : E → ℝ) = (radialRamp s₁ s₂) * (f : E → ℝ) := rfl
    rw [hcoe]; exact (vanishesNearZero_radialRamp hs₁ hs).mul_right f
  have hint (ρ : Measure E) (hρ : IsFiniteAwayFromZero ρ) :
      ∫ x, f x ∂(radialFiniteMeasure ρ s₁ s₂ hs₁ hs : Measure E) = ∫ x, g x ∂ρ := by
    rw [radialFiniteMeasure_toMeasure hρ hs₁ hs,
      integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp [ENNReal.toReal_ofReal (radialRamp_nonneg s₁ s₂ x), g, radialRampBCF])
  rw [hint μ h.1]
  exact (h.2.2 g hg_van).congr' (h.2.1.mono fun i hi ↦ (hint (μs i) hi).symm)

/-- Forward Portmanteau implication for $M_0$-convergence: if `μs` converges in $M_0$ to `μ` along
an arbitrary filter `l`, then `μs i A → μ A` for every set `A` bounded away from `0` whose
frontier has zero `μ`-measure (without requiring `A` measurable or `l` countably generated). -/
theorem TendstoM0.tendsto_measure_of_null_frontier_of_away {μs : ι → Measure E} {l : Filter ι}
    {μ : Measure E} (h : TendstoM0 μs l μ) {A : Set E}
    (hA : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, r ≤ ‖x‖) (hfront : μ (frontier A) = 0) :
    Tendsto (fun i ↦ μs i A) l (𝓝 (μ A)) := by
  obtain ⟨r, hr, hAr⟩ := hA
  let s₁ : ℝ := r / 3; let s₂ : ℝ := 2 * r / 3
  have hs₁ : 0 < s₁ := by positivity
  have hs : s₁ < s₂ := by dsimp only [s₁, s₂]; linarith
  have hs₂r : s₂ ≤ r := by dsimp only [s₂]; linarith
  have hν_front : (radialFiniteMeasure μ s₁ s₂ hs₁ hs : Measure E) (frontier A) = 0 := by
    rw [radialFiniteMeasure_toMeasure h.1 hs₁ hs]
    exact le_antisymm ((withDensity_radialRamp_le μ s₁ s₂ (frontier A)).trans_eq hfront) bot_le
  have hA_tend := FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto
    (tendsto_radialFiniteMeasure h hs₁ hs) hν_front
  have heq (ρ : Measure E) (hρ : IsFiniteAwayFromZero ρ) :
      (radialFiniteMeasure ρ s₁ s₂ hs₁ hs : Measure E) A = ρ A := by
    rw [radialFiniteMeasure_toMeasure hρ hs₁ hs]
    calc (ρ.withDensity fun x ↦ ENNReal.ofReal (radialRamp s₁ s₂ x)) A
        = ((ρ.withDensity fun x ↦ ENNReal.ofReal (radialRamp s₁ s₂ x)).restrict
            {x : E | r ≤ ‖x‖}) A := (Measure.restrict_eq_self _ fun x hx ↦ hAr x hx).symm
      _ = (ρ.restrict {x : E | r ≤ ‖x‖}) A := by rw [withDensity_radialRamp_restrict_eq hs hs₂r]
      _ = ρ A := Measure.restrict_eq_self _ fun x hx ↦ hAr x hx
  rw [heq μ h.1] at hA_tend; exact hA_tend.congr' (h.2.1.mono fun i hi ↦ heq (μs i) hi)

/-- Real-valued forward Portmanteau implication for $M_0$-convergence on sets bounded away from `0`
with `μ`-null frontier. -/
theorem TendstoM0.tendsto_measureReal_of_null_frontier_of_away {μs : ι → Measure E} {l : Filter ι}
    {μ : Measure E} (h : TendstoM0 μs l μ) {A : Set E}
    (hA : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, r ≤ ‖x‖) (hfront : μ (frontier A) = 0) :
    Tendsto (fun i ↦ (μs i).real A) l (𝓝 (μ.real A)) :=
  (ENNReal.tendsto_toReal (h.1.measure_ne_top_of_away hA)).comp
    (h.tendsto_measure_of_null_frontier_of_away hA hfront)

private lemma frontier_inter_open_subset {X : Type*} [TopologicalSpace X] (C B : Set X)
    (hB : IsOpen B) : frontier (C ∩ B) ⊆ (frontier C ∩ B) ∪ frontier B := fun x hx ↦ by
  by_cases hxB : x ∈ B
  · left; refine ⟨⟨closure_mono inter_subset_left hx.1, fun hc ↦ hx.2 ?_⟩, hxB⟩
    rw [interior_inter, hB.interior_eq]; exact ⟨hc, hxB⟩
  · right; exact ⟨closure_mono inter_subset_right hx.1, by rwa [hB.interior_eq]⟩

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private lemma frontier_norm_gt_subset_sphere (s : ℝ) :
    frontier {x : E | s < ‖x‖} ⊆ Metric.sphere (0 : E) s := fun x hx ↦ by
  have hcl : closure {x : E | s < ‖x‖} ⊆ {x : E | s ≤ ‖x‖} :=
    closure_minimal (fun _ (hy : s < ‖_‖) ↦ hy.le) (isClosed_le continuous_const continuous_norm)
  have hint : interior {x : E | s < ‖x‖} = {x : E | s < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).interior_eq
  have hnot : ¬ s < ‖x‖ := by simpa [hint] using hx.2
  rw [mem_sphere_zero_iff_norm]; exact le_antisymm (not_lt.mp hnot) (hcl hx.1)

omit [OpensMeasurableSpace E] in
private noncomputable def restrictAwayFiniteMeasure (ρ : Measure E) (B : Set E)
    (hB : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B, r ≤ ‖x‖) : FiniteMeasure E := by
  classical
  exact if hρ : IsFiniteAwayFromZero ρ then ⟨ρ.restrict B, hρ.isFiniteMeasure_restrict_away hB⟩
  else 0

omit [OpensMeasurableSpace E] in
private lemma restrictAwayFiniteMeasure_toMeasure {ρ : Measure E}
    (hρ : IsFiniteAwayFromZero ρ) {B : Set E} (hB : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ B, r ≤ ‖x‖) :
    (restrictAwayFiniteMeasure ρ B hB : Measure E) = ρ.restrict B :=
  congrArg FiniteMeasure.toMeasure (dite_eq_left hρ)

/-- Converse Portmanteau implication for $M_0$-convergence along a countably generated filter `l`:
convergence on all measurable continuity sets bounded away from `0`, together with finiteness away
from zero of `μ` and eventually of `μs`, implies `TendstoM0 μs l μ`. -/
theorem tendstoM0_of_forall_continuitySet {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → Measure E} {μ : Measure E} (hμ : IsFiniteAwayFromZero μ)
    (hμs : ∀ᶠ i in l, IsFiniteAwayFromZero (μs i))
    (hA : ∀ A : Set E, MeasurableSet A → (∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, r ≤ ‖x‖) →
      μ (frontier A) = 0 → Tendsto (fun i ↦ μs i A) l (𝓝 (μ A))) :
    TendstoM0 μs l μ := by
  refine ⟨hμ, hμs, fun f hf ↦ ?_⟩
  obtain ⟨r, hr, hzero⟩ := hf
  obtain ⟨s, ⟨hs0, hsr⟩, hs_sphere⟩ := hμ.exists_sphere_measure_eq_zero le_rfl hr
  let B : Set E := {x : E | s < ‖x‖}
  have hB_open : IsOpen B := isOpen_lt continuous_const continuous_norm
  have hB_away : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ B, r₀ ≤ ‖x‖ := ⟨s, hs0, fun _ hx ↦ le_of_lt hx⟩
  have hB_front : μ (frontier B) = 0 :=
    le_antisymm ((measure_mono (frontier_norm_gt_subset_sphere s)).trans_eq hs_sphere) bot_le
  let ρ := restrictAwayFiniteMeasure μ B hB_away
  let ρs : ι → FiniteMeasure E := fun i ↦ restrictAwayFiniteMeasure (μs i) B hB_away
  have hρ_eq : (ρ : Measure E) = μ.restrict B := restrictAwayFiniteMeasure_toMeasure hμ hB_away
  have hρs_eq : ∀ᶠ i in l, (ρs i : Measure E) = (μs i).restrict B :=
    hμs.mono fun i hi ↦ restrictAwayFiniteMeasure_toMeasure hi hB_away
  have hint_eq (ν : Measure E) : ∫ x, f x ∂(ν.restrict B) = ∫ x, f x ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hzero x (lt_of_le_of_lt (not_lt.mp hx) hsr)
  have hρ_tend : Tendsto ρs l (𝓝 ρ) := by
    have hmass_enn : Tendsto (fun i ↦ (ρs i : Measure E) univ) l (𝓝 ((ρ : Measure E) univ)) := by
      rw [hρ_eq, Measure.restrict_apply_univ]
      exact (hA B hB_open.measurableSet hB_away hB_front).congr' (hρs_eq.mono fun i hi ↦ by
        dsimp only; rw [hi, Measure.restrict_apply_univ])
    have hmass_nn : Tendsto (fun i ↦ (ρs i).mass) l (𝓝 ρ.mass) :=
      (ENNReal.tendsto_toNNReal (measure_ne_top (ρ : Measure E) univ)).comp hmass_enn
    by_cases hρ0 : ρ = 0
    · rw [hρ0]; rw [hρ0, FiniteMeasure.zero_mass] at hmass_nn
      exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hmass_nn
    · refine (FiniteMeasure.tendsto_normalize_iff_tendsto hρ0).mp ⟨?_, hmass_nn⟩
      refine tendsto_of_forall_isClosed_limsup_le' fun F hF ↦
        limsup_measure_closed_le_of_forall_tendsto_measure ?_ F hF
      intro C hC_meas hC_front
      have hρ_mass_ne : ρ.mass ≠ 0 := (FiniteMeasure.mass_ne_zero_iff ρ).mpr hρ0
      have hρ_norm_eq : (ρ.normalize : Measure E) = ρ.mass⁻¹ • (ρ : Measure E) :=
        FiniteMeasure.toMeasure_normalize_eq_of_ne_zero ρ hρ0
      have hμ_front_CB : μ (frontier C ∩ B) = 0 := by
        rw [hρ_norm_eq, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at hC_front
        simpa [hρ_eq, Measure.restrict_apply isClosed_frontier.measurableSet] using
          hC_front.resolve_left (by simp [hρ_mass_ne])
      have hCB_front : μ (frontier (C ∩ B)) = 0 :=
        le_antisymm ((measure_mono (frontier_inter_open_subset C B hB_open)).trans
          ((measure_union_le _ _).trans_eq (by rw [hμ_front_CB, hB_front, zero_add]))) bot_le
      have hCB_away : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ C ∩ B, r₀ ≤ ‖x‖ :=
        ⟨s, hs0, fun _ hx ↦ le_of_lt hx.2⟩
      have hCB_nn := (ENNReal.tendsto_toNNReal (hμ.measure_ne_top_of_away hCB_away)).comp
        (hA (C ∩ B) (hC_meas.inter hB_open.measurableSet) hCB_away hCB_front)
      have hprod_enn : Tendsto (fun i ↦ (((ρs i).mass⁻¹ * (μs i (C ∩ B)).toNNReal : ℝ≥0) : ℝ≥0∞))
          l (𝓝 ((ρ.normalize : Measure E) C)) := by
        rw [hρ_norm_eq, smul_apply, ENNReal.smul_def, smul_eq_mul, hρ_eq,
          Measure.restrict_apply hC_meas,
          ← ENNReal.coe_toNNReal (hμ.measure_ne_top_of_away hCB_away), ← ENNReal.coe_mul]
        exact ENNReal.tendsto_coe.mpr
          (((continuousAt_inv₀ hρ_mass_ne).tendsto.comp hmass_nn).mul hCB_nn)
      have hev_ne : ∀ᶠ i in l, ρs i ≠ 0 :=
        (hmass_nn.eventually (isOpen_compl_singleton.mem_nhds hρ_mass_ne)).mono fun i hi ↦
          (FiniteMeasure.mass_ne_zero_iff (ρs i)).mp hi
      refine hprod_enn.congr' ?_
      filter_upwards [hμs, hρs_eq, hev_ne] with i hi hρi hne
      rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero (ρs i) hne, smul_apply, ENNReal.smul_def,
        smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_toNNReal (hi.measure_ne_top_of_away hCB_away),
        hρi, Measure.restrict_apply hC_meas]
  have hf_int := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hρ_tend) f
  rw [hρ_eq, hint_eq μ] at hf_int
  exact hf_int.congr' (hρs_eq.mono fun i hρi ↦ by rw [hρi, hint_eq (μs i)])

/-- **Portmanteau characterization of $M_0$-convergence** (Hult–Lindskog / Meinguet–Segers):
along any countably generated filter `l` on a normed space with open sets measurable, `μs` converges
in $M_0$ to `μ` iff `μ` is finite away from zero, `μs i` is eventually finite away from zero, and
`μs i A → μ A` for every measurable set `A` bounded away from `0` with `μ (frontier A) = 0`. -/
theorem tendstoM0_iff_forall_continuitySet {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → Measure E} {μ : Measure E} :
    TendstoM0 μs l μ ↔
      IsFiniteAwayFromZero μ ∧ (∀ᶠ i in l, IsFiniteAwayFromZero (μs i)) ∧
        ∀ A : Set E, MeasurableSet A → (∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, r ≤ ‖x‖) →
          μ (frontier A) = 0 → Tendsto (fun i ↦ μs i A) l (𝓝 (μ A)) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, fun _ _ hA hfront ↦ h.tendsto_measure_of_null_frontier_of_away hA hfront⟩,
    fun ⟨hμ, hμs, hA⟩ ↦ tendstoM0_of_forall_continuitySet hμ hμs hA⟩

private lemma finiteMeasure_tendsto_integral_of_ae_continuousAt {l : Filter ι}
    [l.IsCountablyGenerated] {νs : ι → FiniteMeasure E} {ν : FiniteMeasure E}
    (hν : Tendsto νs l (𝓝 ν)) {f : E → ℝ} (hf_meas : Measurable f) {M : ℝ}
    (hf_le : ∀ x : E, |f x| ≤ M) (hf_cont : ∀ᵐ x ∂(ν : Measure E), ContinuousAt f x) :
    Tendsto (fun i ↦ ∫ x, f x ∂(νs i : Measure E)) l (𝓝 (∫ x, f x ∂(ν : Measure E))) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_le 0)
  by_cases hν0 : ν = 0
  · rw [hν0, FiniteMeasure.toMeasure_zero, integral_zero_measure]
    have hmass : Tendsto (fun i ↦ ((νs i).mass : ℝ)) l (𝓝 (0 : ℝ)) :=
      (NNReal.continuous_coe.tendsto 0).comp (by simpa [hν0] using hν.mass)
    refine squeeze_zero_norm (fun i ↦ ?_) (by simpa using hmass.const_mul M)
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using hf_le x)).trans_eq ?_
    rw [FiniteMeasure.measureReal_eq_coe_coeFn]; rfl
  · have hnorm := FiniteMeasure.tendsto_normalize_of_tendsto hν hν0
    have hmass := (NNReal.continuous_coe.tendsto _).comp hν.mass
    have hcont_norm : ∀ᵐ x ∂(ν.normalize : Measure E), ContinuousAt f x := by
      rw [ae_iff, FiniteMeasure.toMeasure_normalize_eq_of_ne_zero ν hν0, smul_apply,
        ENNReal.smul_def, smul_eq_mul, ae_iff.mp hf_cont, mul_zero]
    let trunc : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y ↦ max (-M) (min M y)) (by fun_prop) M fun y ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hmap_int := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
        hnorm hf_meas hcont_norm)) trunc
    have hP_int (P : ProbabilityMeasure E) :
        ∫ y, trunc y ∂((P.map f : ProbabilityMeasure ℝ) : Measure ℝ) =
          ∫ x, f x ∂(P : Measure E) := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map hf_meas.aemeasurable trunc.continuous.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        obtain ⟨hl, hu⟩ := abs_le.mp (hf_le x); simp [trunc, min_eq_right hu, max_eq_right hl])
    simp_rw [hP_int] at hmap_int
    have hmul_int (ρ : FiniteMeasure E) :
        ∫ x, f x ∂(ρ : Measure E) = (ρ.mass : ℝ) * ∫ x, f x ∂(ρ.normalize : Measure E) := by
      have hself : (ρ : Measure E) = ρ.mass • (ρ.normalize : Measure E) :=
        congrArg FiniteMeasure.toMeasure ρ.self_eq_mass_smul_normalize
      rw [hself, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    simp_rw [hmul_int]; exact hmass.mul hmap_int

/-- **Almost-sure continuous mapping for $M_0$-convergence**: if `μs` converges in $M_0$ to `μ`
along a countably generated filter `l`, and `f : E → ℝ` is bounded, measurable, vanishes on
`‖x‖ < r` for some `r > 0`, and is continuous `μ`-almost everywhere, then `∫ f dμsᵢ → ∫ f dμ`. -/
theorem TendstoM0.tendsto_integral_of_ae_continuousAt_away {l : Filter ι}
    [l.IsCountablyGenerated] {μs : ι → Measure E} {μ : Measure E} (h : TendstoM0 μs l μ)
    {f : E → ℝ} (hf_meas : Measurable f) (hf_bd : Bornology.IsBounded (Set.range f))
    {r : ℝ} (hr : 0 < r) (hf_zero : ∀ x : E, ‖x‖ < r → f x = 0)
    (hf_cont : ∀ᵐ x ∂μ, ContinuousAt f x) :
    Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := by
  let s₁ : ℝ := r / 3; let s₂ : ℝ := 2 * r / 3
  have hs₁ : 0 < s₁ := by positivity
  have hs : s₁ < s₂ := by dsimp only [s₁, s₂]; linarith
  have hs₂r : s₂ < r := by dsimp only [s₂]; linarith
  let w : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (radialRamp s₁ s₂ x)
  have hw : Measurable w := (continuous_radialRamp s₁ s₂).measurable.ennreal_ofReal
  let ν := radialFiniteMeasure μ s₁ s₂ hs₁ hs
  have hν_eq : (ν : Measure E) = μ.withDensity w := radialFiniteMeasure_toMeasure h.1 hs₁ hs
  have hνs_eq : ∀ᶠ i in l, (radialFiniteMeasure (μs i) s₁ s₂ hs₁ hs : Measure E) =
      (μs i).withDensity w := h.2.1.mono fun i hi ↦ radialFiniteMeasure_toMeasure hi hs₁ hs
  have hint_eq (ρ : Measure E) : ∫ x, f x ∂(ρ.withDensity w) = ∫ x, f x ∂ρ := by
    rw [integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [w, ENNReal.toReal_ofReal (radialRamp_nonneg s₁ s₂ x), smul_eq_mul]
    by_cases hx : r ≤ ‖x‖
    · rw [radialRamp_eq_one_of_le hs (hs₂r.le.trans hx), one_mul]
    · rw [hf_zero x (not_le.mp hx), mul_zero]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf_bd
  have hν_int := finiteMeasure_tendsto_integral_of_ae_continuousAt
    (tendsto_radialFiniteMeasure h hs₁ hs) hf_meas (M := max C 0)
    (fun x ↦ (show |f x| ≤ C by simpa [Real.norm_eq_abs] using hC _ (mem_range_self x)).trans
      (le_max_left C 0))
    (by rw [ae_iff, hν_eq]; exact withDensity_absolutelyContinuous μ w (ae_iff.mp hf_cont))
  rw [hν_eq, hint_eq μ] at hν_int
  exact hν_int.congr' (hνs_eq.mono fun i hi ↦ by rw [hi, hint_eq (μs i)])

/-- Punctured first-coordinate marginal pushforward preserves $M_0$-convergence on `E₁ × E₂`. -/
theorem TendstoM0.fst_marginal {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [MeasurableSpace E₁] [OpensMeasurableSpace E₁] [MeasurableSpace E₂]
    {μs : ι → Measure (E₁ × E₂)} {l : Filter ι} {μ : Measure (E₁ × E₂)} (h : TendstoM0 μs l μ) :
    TendstoM0 (fun i ↦ ((μs i).map Prod.fst).restrict ({0}ᶜ)) l
      ((μ.map Prod.fst).restrict ({0}ᶜ)) := by
  refine ⟨h.1.fst, h.2.1.mono fun _ hi ↦ hi.fst, fun f hf ↦ ?_⟩
  let g : E₁ × E₂ →ᵇ ℝ := f.compContinuous ⟨Prod.fst, continuous_fst⟩
  have hint (ρ : Measure (E₁ × E₂)) :
      ∫ x, f x ∂((ρ.map Prod.fst).restrict ({0}ᶜ)) = ∫ p, g p ∂ρ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [mem_compl_iff, mem_singleton_iff, not_not] at hx; rw [hx, hf.apply_zero]]
    exact integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable
  simpa only [hint] using h.2.2 g hf.comp_fst_of_prod

/-- Punctured second-coordinate marginal pushforward preserves $M_0$-convergence on `E₁ × E₂`. -/
theorem TendstoM0.snd_marginal {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [MeasurableSpace E₁] [MeasurableSpace E₂] [OpensMeasurableSpace E₂]
    {μs : ι → Measure (E₁ × E₂)} {l : Filter ι} {μ : Measure (E₁ × E₂)} (h : TendstoM0 μs l μ) :
    TendstoM0 (fun i ↦ ((μs i).map Prod.snd).restrict ({0}ᶜ)) l
      ((μ.map Prod.snd).restrict ({0}ᶜ)) := by
  refine ⟨h.1.snd, h.2.1.mono fun _ hi ↦ hi.snd, fun f hf ↦ ?_⟩
  let g : E₁ × E₂ →ᵇ ℝ := f.compContinuous ⟨Prod.snd, continuous_snd⟩
  have hint (ρ : Measure (E₁ × E₂)) :
      ∫ x, f x ∂((ρ.map Prod.snd).restrict ({0}ᶜ)) = ∫ p, g p ∂ρ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [mem_compl_iff, mem_singleton_iff, not_not] at hx; rw [hx, hf.apply_zero]]
    exact integral_map measurable_snd.aemeasurable f.continuous.measurable.aestronglyMeasurable
  simpa only [hint] using h.2.2 g hf.comp_snd_of_prod

end Portmanteau

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Every Dirac mass at a nonzero point is finite away from zero. -/
theorem isFiniteAwayFromZero_dirac_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {x : E} (hx : x ≠ 0) :
    IsFiniteAwayFromZero (Measure.dirac x) :=
  .of_isFiniteMeasure_of_singleton_zero <| by
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0), indicator_of_notMem]
    exact fun h0 ↦ hx (mem_singleton_iff.mp h0)

/-- The Dirac mass at `0` fails `IsFiniteAwayFromZero`. -/
theorem not_isFiniteAwayFromZero_dirac_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] :
    ¬ IsFiniteAwayFromZero (Measure.dirac (0 : E)) := fun h ↦ by
  have h0 := h.measure_singleton_zero; simp at h0

/-- Infinite-mass sharpness witness on `ℝ`: `∑ₙ δ_{1 / (n + 1)}` is finite away from zero yet has
infinite total mass. -/
theorem exists_isFiniteAwayFromZero_infinite_real :
    ∃ μ : Measure ℝ, IsFiniteAwayFromZero μ ∧ μ univ = ∞ := by
  let μ : Measure ℝ := Measure.sum fun n : ℕ ↦ Measure.dirac (1 / ((n : ℝ) + 1))
  refine ⟨μ, ⟨?_, fun r hr ↦ ?_⟩, ?_⟩
  · rw [Measure.sum_apply _ (measurableSet_singleton 0)]; refine tsum_eq_zero_iff.mpr fun n ↦ ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0), indicator_of_notMem]
    exact fun h0 ↦ absurd (mem_singleton_iff.mp h0) (by positivity)
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    have hA : MeasurableSet {x : ℝ | r ≤ ‖x‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    rw [Measure.sum_apply _ hA, tsum_eq_sum (s := Finset.range N)]
    · exact ENNReal.sum_lt_top.mpr fun _ _ ↦ MeasureTheory.measure_lt_top _ _
    · intro n hn; rw [Measure.dirac_apply' _ hA, indicator_of_notMem]
      have hle : N ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
      have hlt : 1 / ((n : ℝ) + 1) < r :=
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hle)).trans_lt
          hN
      rw [mem_ofPred_eq, not_le, Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hlt
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ _),
      Pi.one_apply]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- Positive witness on `ℝ`: `δ_{1 + 1 / (n + 1)} →_{M₀} δ₁`. -/
theorem tendstoM0_dirac_inv_add_one_real :
    TendstoM0 (fun n : ℕ ↦ Measure.dirac (1 + 1 / ((n : ℝ) + 1))) atTop
      (Measure.dirac (1 : ℝ)) := by
  refine ⟨isFiniteAwayFromZero_dirac_of_ne_zero one_ne_zero,
    Eventually.of_forall fun n ↦ isFiniteAwayFromZero_dirac_of_ne_zero (by positivity),
    fun f _ ↦ ?_⟩
  simp_rw [integral_dirac]
  exact (f.continuous.tendsto 1).comp (by simpa only [add_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)

/-- Negative convergence witness on `ℝ`: `δ₂` does not converge in $M_0$ to `δ₁`. -/
theorem not_tendstoM0_dirac_two_one_real :
    ¬ TendstoM0 (fun _ : ℕ ↦ Measure.dirac (2 : ℝ)) atTop (Measure.dirac (1 : ℝ)) := by
  intro h; let f : ℝ →ᵇ ℝ := radialRampBCF (3 / 2) 2
  have hlim := h.2.2 f (vanishesNearZero_radialRamp (by norm_num) (by norm_num))
  have hf2 : f 2 = 1 := radialRamp_eq_one_of_le (by norm_num) (by norm_num)
  have hf1 : f 1 = 0 := radialRamp_eq_zero_of_le (by norm_num) (by norm_num)
  simp only [integral_dirac, hf2, hf1] at hlim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim)

/-- Negative `IsFiniteAwayFromZero` witness on `ℝ`: `δ₀` does not converge in $M_0$ to `0`. -/
theorem not_tendstoM0_dirac_zero_real :
    ¬ TendstoM0 (fun _ : ℕ ↦ Measure.dirac (0 : ℝ)) atTop (0 : Measure ℝ) :=
  fun h ↦ not_isFiniteAwayFromZero_dirac_zero h.2.1.exists.choose_spec

/-- General Dirac $M_0$-convergence criterion on a normed space. -/
theorem tendstoM0_dirac_of_tendsto {ι E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSingletonClass E] {x : ι → E} {x₀ : E} {l : Filter ι}
    (hx : ∀ᶠ i in l, x i ≠ 0) (hx₀ : x₀ ≠ 0) (hlim : Tendsto x l (𝓝 x₀)) :
    TendstoM0 (fun i ↦ Measure.dirac (x i)) l (Measure.dirac x₀) := by
  refine ⟨isFiniteAwayFromZero_dirac_of_ne_zero hx₀,
    hx.mono fun _ hi ↦ isFiniteAwayFromZero_dirac_of_ne_zero hi, fun f _ ↦ ?_⟩
  simp_rw [integral_dirac]; exact (f.continuous.tendsto x₀).comp hlim

/-- Any separated sequence on the unit sphere produces Dirac masses with no $M_0$-limit. -/
theorem not_tendstoM0_dirac_of_separated {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {e : ℕ → E} (hnorm : ∀ n, ‖e n‖ = 1)
    (hsep : ∀ {m n : ℕ}, m ≠ n → 1 ≤ dist (e m) (e n)) (μ : Measure E) :
    ¬ TendstoM0 (fun n ↦ Measure.dirac (e n)) atTop μ := by
  intro h
  let f : ℕ → E →ᵇ ℝ := fun k ↦ BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ max 0 (1 - 2 * dist x (e k))) (by fun_prop) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [dist_nonneg (x := x) (y := e k)])
  have hf_van (k : ℕ) : VanishesNearZero (f k) := ⟨1 / 2, by norm_num, fun x hx ↦ by
    have htri : ‖e k‖ ≤ ‖x‖ + ‖e k - x‖ := by simpa using norm_add_le x (e k - x)
    rw [hnorm k, ← dist_eq_norm, dist_comm] at htri
    simp [f, max_eq_left (by linarith : 1 - 2 * dist x (e k) ≤ 0)]⟩
  have hball_null (k : ℕ) : μ (Metric.ball (e k) (1 / 2)) = 0 := by
    have hzero_ev : Tendsto (fun n ↦ ∫ x, f k x ∂Measure.dirac (e n)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn ↦ by
        rw [integral_dirac]; have h1 : 1 ≤ dist (e n) (e k) := hsep (by omega)
        simp [f, max_eq_left (by linarith : 1 - 2 * dist (e n) (e k) ≤ 0)]
    have hf_ae0 : (f k : E → ℝ) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ le_max_left _ _)
        ((hf_van k).integrable_of_isFiniteAwayFromZero h.1)).mp
          (tendsto_nhds_unique (h.2.2 (f k) (hf_van k)) hzero_ev)
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hf_ae0)
    rw [mem_ball] at hx
    simp only [mem_ofPred_eq, Pi.zero_apply, f, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    exact ne_of_gt (lt_max_of_lt_right (by linarith))
  let g : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ max 0 (1 - 2 * Metric.infDist x (Set.range e)))
    (continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt _))))
    1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [Metric.infDist_nonneg (x := x) (s := Set.range e)])
  have hg_van : VanishesNearZero g := ⟨1 / 2, by norm_num, fun x hx ↦ by
    have hle : 1 / 2 ≤ Metric.infDist x (Set.range e) :=
      (Metric.le_infDist ⟨e 0, mem_range_self 0⟩).mpr fun y ⟨k, hk⟩ ↦ by
        subst hk; have htri : ‖e k‖ ≤ ‖x‖ + ‖e k - x‖ := by simpa using norm_add_le x (e k - x)
        rw [hnorm k, ← dist_eq_norm, dist_comm] at htri; linarith
    simp [g, max_eq_left (by linarith : 1 - 2 * Metric.infDist x (Set.range e) ≤ 0)]⟩
  have hint_one : ∫ x, g x ∂μ = 1 := tendsto_nhds_unique (h.2.2 g hg_van)
    (tendsto_const_nhds.congr fun n ↦ by
      rw [integral_dirac]; simp [g, Metric.infDist_zero_of_mem (mem_range_self n)])
  have hg_ae0 : (g : E → ℝ) =ᵐ[μ] 0 := by
    change ∀ᵐ x ∂μ, g x = 0; rw [ae_iff]
    refine measure_mono_null (t := ⋃ k : ℕ, Metric.ball (e k) (1 / 2)) (fun x hx ↦ ?_)
      (measure_iUnion_null hball_null)
    have hpos : 0 < 1 - 2 * Metric.infDist x (Set.range e) := by
      by_contra hle; exact hx (by simp [g, max_eq_left (not_lt.mp hle)])
    obtain ⟨_, ⟨k, rfl⟩, hxk⟩ :=
      (Metric.infDist_lt_iff (x := x) (r := 1 / 2) ⟨e 0, mem_range_self 0⟩).mp (by linarith)
    exact mem_iUnion.mpr ⟨k, mem_ball.mpr hxk⟩
  have hint_zero : ∫ x, g x ∂μ = 0 := by simp [integral_congr_ae hg_ae0]
  exact one_ne_zero (hint_one.symm.trans hint_zero)

private noncomputable def lpTwoBasis (k : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 k (1 : ℝ)

private lemma lpTwoBasis_norm (k : ℕ) : ‖lpTwoBasis k‖ = 1 := by
  rw [lpTwoBasis, lp.norm_single (by norm_num), norm_one]

private lemma lpTwoBasis_ne_zero (k : ℕ) : lpTwoBasis k ≠ 0 := fun h0 ↦ by
  have hn := lpTwoBasis_norm k; rw [h0, norm_zero] at hn; exact zero_ne_one hn

private lemma lpTwoBasis_sep {j k : ℕ} (hjk : j ≠ k) :
    1 ≤ dist (lpTwoBasis j) (lpTwoBasis k) := by
  have hj : (lpTwoBasis j - lpTwoBasis k) j = 1 := by
    simp [lpTwoBasis, Pi.single_eq_same, Pi.single_eq_of_ne hjk]
  have hle : ‖(lpTwoBasis j - lpTwoBasis k) j‖ ≤ ‖lpTwoBasis j - lpTwoBasis k‖ :=
    lp.norm_apply_le_norm (by norm_num) (lpTwoBasis j - lpTwoBasis k) j
  simpa [hj, dist_eq_norm] using hle

/-- Positive infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℝ) 2`: Dirac masses at
`e₀ + (1 / (n + 1)) • e_{n + 1}` explore infinitely many orthogonal directions yet converge in
$M_0$ to `δ_{e₀}`. -/
theorem exists_tendstoM0_lp_two_witness :
    ∃ (m : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2))
      (μs : ℕ → Measure (lp (fun _ : ℕ ↦ ℝ) 2)) (μ : Measure (lp (fun _ : ℕ ↦ ℝ) 2)),
      @BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) _ m ∧
      (∀ n, μs n ≠ μ) ∧ @TendstoM0 _ (lp (fun _ : ℕ ↦ ℝ) 2) _ m μs atTop μ := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2; let m : MeasurableSpace H := borel H
  have hb : @BorelSpace H _ m := ⟨rfl⟩
  have hs : @MeasurableSingletonClass H m :=
    @OpensMeasurableSpace.toMeasurableSingletonClass _ _ m (@BorelSpace.opensMeasurable _ _ m hb) _
  let x : ℕ → H := fun n ↦ lpTwoBasis 0 + (1 / ((n : ℝ) + 1)) • lpTwoBasis (n + 1)
  have hx_apply (k j : ℕ) :
      x k j = lpTwoBasis 0 j + (1 / ((k : ℝ) + 1)) * lpTwoBasis (k + 1) j := rfl
  have hx_ne (n : ℕ) : x n ≠ 0 := fun h0 ↦ by
    have hc : x n 0 = 1 := by rw [hx_apply]; simp [lpTwoBasis]
    rw [h0] at hc; simp at hc
  have hx_lim : Tendsto x atTop (𝓝 (lpTwoBasis 0)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hEq (n : ℕ) : ‖x n - lpTwoBasis 0‖ = 1 / ((n : ℝ) + 1) := by
      have hn : ‖(lpTwoBasis (n + 1) : H)‖ = 1 := lpTwoBasis_norm (n + 1)
      simp [x, norm_smul, hn, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    simp_rw [hEq]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨m, _, _, hb, fun n heq ↦ ?_, @tendstoM0_dirac_of_tendsto ℕ H _ m hs x (lpTwoBasis 0)
    atTop (Eventually.of_forall hx_ne) (lpTwoBasis_ne_zero 0) hx_lim⟩
  have h1 := congrArg (fun ν : Measure H ↦ ν {lpTwoBasis 0}) heq
  have hm0 : @MeasurableSet H m {lpTwoBasis 0} :=
    @MeasurableSingletonClass.measurableSet_singleton _ m hs _
  rw [@Measure.dirac_apply' _ m _ _ hm0, @Measure.dirac_apply' _ m _ _ hm0] at h1
  have hxe : x n = lpTwoBasis 0 := by_contra fun hne ↦ by
    rw [indicator_of_mem (mem_singleton _),
      indicator_of_notMem (mem_singleton_iff.not.mpr hne)] at h1; exact one_ne_zero h1.symm
  have hc := congrArg (fun z : H ↦ z (n + 1)) hxe
  rw [hx_apply, show lpTwoBasis 0 (n + 1) = 0 from by simp [lpTwoBasis],
    show lpTwoBasis (n + 1) (n + 1) = 1 from by simp [lpTwoBasis], zero_add, mul_one] at hc
  exact absurd hc (one_div_ne_zero (by positivity))

/-- Negative infinite-dimensional non-compactness witness on `lp (fun _ : ℕ ↦ ℝ) 2`: the Dirac
masses on the orthonormal basis vectors are finite away from zero yet fail to converge in $M_0$ to
any Borel measure. -/
theorem exists_not_tendstoM0_sphere_lp_two_witness :
    ∃ (m : MeasurableSpace (lp (fun _ : ℕ ↦ ℝ) 2))
      (μs : ℕ → Measure (lp (fun _ : ℕ ↦ ℝ) 2)),
      @BorelSpace (lp (fun _ : ℕ ↦ ℝ) 2) _ m ∧
      (∀ n, @IsFiniteAwayFromZero (lp (fun _ : ℕ ↦ ℝ) 2) _ m (μs n)) ∧
      ∀ μ : Measure (lp (fun _ : ℕ ↦ ℝ) 2),
        ¬ @TendstoM0 _ (lp (fun _ : ℕ ↦ ℝ) 2) _ m μs atTop μ := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2; let m : MeasurableSpace H := borel H
  have hb : @BorelSpace H _ m := ⟨rfl⟩
  have hs : @MeasurableSingletonClass H m :=
    @OpensMeasurableSpace.toMeasurableSingletonClass _ _ m (@BorelSpace.opensMeasurable _ _ m hb) _
  refine ⟨m, fun n ↦ @Measure.dirac H m (lpTwoBasis n), hb,
    fun n ↦ @isFiniteAwayFromZero_dirac_of_ne_zero _ _ m hs _ (lpTwoBasis_ne_zero n),
    fun μ ↦ @not_tendstoM0_dirac_of_separated H _ m (@BorelSpace.opensMeasurable _ _ m hb)
      lpTwoBasis lpTwoBasis_norm lpTwoBasis_sep μ⟩
end Witnesses
end MeasureTheory
