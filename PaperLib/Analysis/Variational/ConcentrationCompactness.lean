module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lions's Concentration-Compactness Lemma in `L¹(ℝ^d)`

This module formalizes P.-L. Lions's Concentration-Compactness Lemma I.1
(*Ann. Inst. H. Poincaré Anal. Non Linéaire* **1** (1984), 109–145) for sequences of
almost-everywhere nonnegative integrable functions on `EuclideanSpace ℝ (Fin d)` equipped with
Lebesgue measure `volume`, together with its diagonalized dichotomy extraction, its restriction to
arbitrary measurable subsets `Ω ⊆ ℝ^d` (including constant-mass tightness), pairwise mutual
exclusivity of the three regimes, and concrete witnesses in `L¹(ℝ¹)` realizing each regime.

## Main declarations

* `MeasureTheory.levyConcentration`, `MeasureTheory.levyConcentration_def`,
  `MeasureTheory.levyConcentration_nonneg`, `MeasureTheory.levyConcentration_le_integral`,
  `MeasureTheory.levyConcentration_mono`, `MeasureTheory.tendsto_levyConcentration_atTop`:
  the Lévy concentration function `Q_f(t) = sup_{y ∈ ℝ^d} ∫_{B_t(y)} f` and its monotonicity,
  translation invariance, bounds, and spatial exhaustion limit `Q_f(t) → ∫ f` as `t → ∞`.
* `MeasureTheory.lions_concentration_compactness` and
  `MeasureTheory.lions_concentration_compactness_of_integral_eq`: whole-space Lions
  Concentration-Compactness Lemma I.1 (tightness, vanishing, or dichotomy along a subsequence) and
  its constant-mass specialization.
* `MeasureTheory.sub_le_dist_of_mem_tsupport_indicator_ball`,
  `MeasureTheory.sub_le_dist_of_mem_support_indicator_ball`, and
  `MeasureTheory.exists_dichotomy_subseq_of_dichotomy`: diagonalized dichotomy subsequence with
  diverging support separation `R₂ k - R₁ k → ∞`.
* `MeasureTheory.lions_concentration_compactness_on`,
  `MeasureTheory.lions_concentration_compactness_on_of_integral_eq`,
  `MeasureTheory.exists_dichotomy_subseq_of_dichotomy_on`, and
  `MeasureTheory.tendsto_levyConcentration_indicator_of_vanishing_on`: Lions's
  concentration-compactness trichotomy on any measurable subset `Ω ⊆ ℝ^d` with centers `y k ∈ Ω`.
* `MeasureTheory.not_vanishing_of_tight`, `MeasureTheory.not_dichotomy_of_tight`,
  `MeasureTheory.not_dichotomy_of_vanishing`: pairwise mutual exclusivity of tightness, vanishing,
  and dichotomy.
* `MeasureTheory.lionsTightWitness`, `MeasureTheory.lionsVanishingWitness`, and
  `MeasureTheory.lionsDichotomyWitness`: explicit `L¹(ℝ¹)` sequences realizing tightness,
  vanishing, and dichotomy respectively.

## References

* Shanfa Lai, Guolin Qin, Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the
  Quasi-Geostrophic Shallow-Water Equations*, arXiv:2206.02174 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Lévy Concentration Function on `ℝ^d` -/

section LevyConcentration

/-- The Lévy concentration function of `f : EuclideanSpace ℝ (Fin d) → ℝ` at radius `t : ℝ`,
defined as `sup_{y ∈ ℝ^d} ∫_{B_t(y)} f(x) dx` with respect to Lebesgue measure `volume`. -/
def levyConcentration {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) : ℝ :=
  sSup (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ x in Metric.ball y t, f x)

/-- Definitional unfolding of `MeasureTheory.levyConcentration`. -/
theorem levyConcentration_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) :
    levyConcentration f t =
      sSup (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ x in Metric.ball y t, f x) := by
  rfl

/-- For nonpositive radius `t ≤ 0`, every open ball is empty and `levyConcentration f t = 0`. -/
theorem levyConcentration_of_nonpos {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    levyConcentration f t = 0 := by
  have hball : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ x in Metric.ball y t, f x) = fun _ ↦ 0 := by
    ext y; rw [Metric.ball_eq_empty.mpr ht, setIntegral_empty]
  rw [levyConcentration_def, hball, Set.range_const, csSup_singleton]

@[simp, grind =]
theorem levyConcentration_zero_right {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    levyConcentration f 0 = 0 :=
  levyConcentration_of_nonpos f le_rfl

@[simp, grind =]
theorem levyConcentration_zero {d : ℕ} (t : ℝ) :
    levyConcentration (0 : EuclideanSpace ℝ (Fin d) → ℝ) t = 0 := by
  have hzero : (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∫ x in Metric.ball y t, (0 : EuclideanSpace ℝ (Fin d) → ℝ) x) = fun _ ↦ 0 := by
    ext y; simp
  rw [levyConcentration_def, hzero, Set.range_const, csSup_singleton]

/-- Almost-everywhere equal functions have identical Lévy concentration functions. -/
theorem levyConcentration_congr_ae {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : f =ᵐ[volume] g) (t : ℝ) :
    levyConcentration f t = levyConcentration g t := by
  rw [levyConcentration_def, levyConcentration_def]
  congr 1; ext v; simp only [Set.mem_range]
  exact exists_congr fun y ↦ by
    rw [setIntegral_congr_ae isOpen_ball.measurableSet (hfg.mono fun _ hx _ ↦ hx)]

@[simp]
theorem levyConcentration_translate {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    levyConcentration (fun x ↦ f (x - z)) t = levyConcentration f t := by
  rw [levyConcentration_def, levyConcentration_def]
  congr 1; ext v; simp only [Set.mem_range]
  have hshift : ∀ y : EuclideanSpace ℝ (Fin d),
      (∫ x in Metric.ball y t, f (x - z)) = ∫ x in Metric.ball (y - z) t, f x := fun y ↦ by
    have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ x - z) ⁻¹' Metric.ball (y - z) t =
        Metric.ball y t := by ext x; simp [dist_eq_norm, sub_sub_sub_cancel_right]
    rw [← hpre]
    simpa [sub_eq_add_neg] using
      (MeasureTheory.measurePreserving_add_right volume (-z)).setIntegral_preimage_emb
        (MeasurableEquiv.addRight (-z)).measurableEmbedding f (Metric.ball (y - z) t)
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y - z, (hshift y).symm.trans hy⟩,
    fun ⟨y, hy⟩ ↦ ⟨y + z, (hshift (y + z)).trans (by simpa [add_sub_cancel_right] using hy)⟩⟩

private lemma bddAbove_range_setIntegral_ball {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hf_nn : ∀ᵐ x, 0 ≤ f x) (t : ℝ) :
    BddAbove (Set.range fun y : EuclideanSpace ℝ (Fin d) ↦ ∫ x in Metric.ball y t, f x) :=
  ⟨∫ x, f x, Set.forall_mem_range.mpr fun _ ↦ setIntegral_le_integral hf hf_nn⟩

/-- Every open-ball integral `∫_{B_t(y)} f` of an integrable almost-everywhere nonnegative function
is bounded above by `levyConcentration f t`. -/
theorem setIntegral_ball_le_levyConcentration {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hf_nn : ∀ᵐ x, 0 ≤ f x) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ∫ x in Metric.ball y t, f x ≤ levyConcentration f t :=
  le_csSup (bddAbove_range_setIntegral_ball hf hf_nn t) (Set.mem_range_self y)

/-- For an integrable almost-everywhere nonnegative function on `ℝ^d`, `levyConcentration f t` is
nonnegative at every radius `t`. -/
theorem levyConcentration_nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hf_nn : ∀ᵐ x, 0 ≤ f x) (t : ℝ) :
    0 ≤ levyConcentration f t :=
  (setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hf_nn)).trans
    (setIntegral_ball_le_levyConcentration hf hf_nn 0 t)

/-- For an integrable almost-everywhere nonnegative function on `ℝ^d`, `levyConcentration f t` is
bounded above by the total integral `∫ x, f x`. -/
theorem levyConcentration_le_integral {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hf_nn : ∀ᵐ x, 0 ≤ f x) (t : ℝ) :
    levyConcentration f t ≤ ∫ x, f x :=
  csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun _ ↦ setIntegral_le_integral hf hf_nn)

/-- For an integrable almost-everywhere nonnegative function on `ℝ^d`, `levyConcentration f` is
monotone nondecreasing in the radius. -/
theorem levyConcentration_mono {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hf_nn : ∀ᵐ x, 0 ≤ f x) :
    Monotone (levyConcentration f) := fun _ t₂ ht ↦
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun y ↦
    (setIntegral_mono_set hf.integrableOn (ae_restrict_of_ae hf_nn)
      (Eventually.of_forall (Metric.ball_subset_ball ht))).trans
      (setIntegral_ball_le_levyConcentration hf hf_nn y t₂))

private lemma tendsto_setIntegral_ball_atTop {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ ∫ x in Metric.ball y t, f x) atTop (𝓝 (∫ x, f x)) := by
  have hind : (fun t : ℝ ↦ ∫ x in Metric.ball y t, f x) =
      fun t : ℝ ↦ ∫ x, (Metric.ball y t).indicator f x :=
    funext fun _ ↦ (integral_indicator isOpen_ball.measurableSet).symm
  rw [hind]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖)
    (Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.indicator isOpen_ball.measurableSet)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x)
    hf.norm (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (dist x y)] with t ht
  exact (Set.indicator_of_mem (Metric.mem_ball.mpr ht) f).symm

private lemma tendsto_setIntegral_compl_ball_atTop {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ ∫ x in (Metric.ball y t)ᶜ, f x) atTop (𝓝 0) := by
  have hadd : ∀ t : ℝ, ∫ x in (Metric.ball y t)ᶜ, f x =
      (∫ x, f x) - ∫ x in Metric.ball y t, f x := fun t ↦
    eq_sub_of_add_eq' (integral_add_compl isOpen_ball.measurableSet hf)
  simp_rw [hadd]
  simpa [sub_self] using
    (tendsto_const_nhds (x := ∫ x, f x)).sub (tendsto_setIntegral_ball_atTop hf y)

/-- As `t → ∞`, the Lévy concentration function `levyConcentration f t` of an integrable
almost-everywhere nonnegative function converges to `∫ x, f x`. -/
theorem tendsto_levyConcentration_atTop {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hf_nn : ∀ᵐ x, 0 ≤ f x) :
    Tendsto (levyConcentration f) atTop (𝓝 (∫ x, f x)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_setIntegral_ball_atTop hf 0) tendsto_const_nhds
    (setIntegral_ball_le_levyConcentration hf hf_nn 0)
    (levyConcentration_le_integral hf hf_nn)

end LevyConcentration

/-! ### 2. Whole-Space Lions Concentration-Compactness Lemma -/

section WholeSpace

private lemma indicator_annulus_eq {X : Type*} [PseudoMetricSpace X] (f : X → ℝ)
    (y : X) {R₁ R₂ : ℝ} (hR : R₁ < R₂) (x : X) :
    f x - (Metric.ball y R₁).indicator f x - (Metric.ball y R₂)ᶜ.indicator f x =
      (Metric.ball y R₂ \ Metric.ball y R₁).indicator f x := by
  by_cases hx₁ : x ∈ Metric.ball y R₁
  · have hx₂ : x ∈ Metric.ball y R₂ := Metric.ball_subset_ball hR.le hx₁
    have hxc : x ∉ (Metric.ball y R₂)ᶜ := not_not_intro hx₂
    have hxd : x ∉ Metric.ball y R₂ \ Metric.ball y R₁ := fun h ↦ h.2 hx₁
    rw [Set.indicator_of_mem hx₁, Set.indicator_of_notMem hxc, Set.indicator_of_notMem hxd]
    ring
  · by_cases hx₂ : x ∈ Metric.ball y R₂
    · have hxc : x ∉ (Metric.ball y R₂)ᶜ := not_not_intro hx₂
      have hxd : x ∈ Metric.ball y R₂ \ Metric.ball y R₁ := ⟨hx₂, hx₁⟩
      rw [Set.indicator_of_notMem hx₁, Set.indicator_of_notMem hxc, Set.indicator_of_mem hxd]
      ring
    · have hxc : x ∈ (Metric.ball y R₂)ᶜ := hx₂
      have hxd : x ∉ Metric.ball y R₂ \ Metric.ball y R₁ := fun h ↦ hx₂ h.1
      rw [Set.indicator_of_notMem hx₁, Set.indicator_of_mem hxc, Set.indicator_of_notMem hxd]
      ring

private lemma setIntegral_diff_eq_sub {d : ℕ} {s t : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f t volume) (hst : s ⊆ t) :
    ∫ x in t \ s, f x = (∫ x in t, f x) - ∫ x in s, f x := by
  have hadd := integral_add_compl (μ := volume.restrict t) hs hf
  rw [Measure.restrict_restrict hs, Set.inter_eq_self_of_subset_left hst,
    Measure.restrict_restrict hs.compl, Set.inter_comm, ← Set.sdiff_eq] at hadd
  linarith

private lemma exists_subseq_levyConcentration_tendsto {d : ℕ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hξ_int : ∀ n, Integrable (ξ n)) (hξ_nn : ∀ n, ∀ᵐ x, 0 ≤ ξ n x)
    (hξ_lim : Tendsto (fun n ↦ ∫ x, ξ n x) atTop (𝓝 μ)) :
    ∃ (φ : ℕ → ℕ) (Q : ℝ → ℝ) (α : ℝ),
      StrictMono φ ∧ Monotone Q ∧ 0 ≤ α ∧ α ≤ μ ∧
      (∀ t, 0 ≤ Q t ∧ Q t ≤ α) ∧ Tendsto Q atTop (𝓝 α) ∧
      ∀ t : ℝ, Tendsto (fun k ↦ levyConcentration (ξ (φ k)) t) atTop (𝓝 (Q t)) := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hξ_lim 1 zero_lt_one
  let M : ℝ := |μ| + 1 + ∑ j ∈ Finset.range N₀, ∫ x, ξ j x
  have hint_nn : ∀ n, 0 ≤ ∫ x, ξ n x := fun n ↦ integral_nonneg_of_ae (hξ_nn n)
  have hM_bd : ∀ n, ∫ x, ξ n x ≤ M := fun n ↦ by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N₀, ∫ x, ξ j x :=
      Finset.sum_nonneg fun j _ ↦ hint_nn j
    by_cases hn : N₀ ≤ n
    · have hd : |(∫ x, ξ n x) - μ| < 1 := by simpa [Real.dist_eq] using hN₀ n hn
      linarith [(abs_lt.mp hd).2, le_abs_self μ]
    · have hle := Finset.single_le_sum (fun j _ ↦ hint_nn j) (Finset.mem_range.mpr (not_le.mp hn))
      linarith [abs_nonneg μ]
  obtain ⟨φ, Q, hφ, hQ_mono, hQ_maps, hQ_conv⟩ :=
    Monotone.exists_subseq_tendsto_of_mapsTo (f := fun n ↦ levyConcentration (ξ n))
      (fun n ↦ levyConcentration_mono (hξ_int n) (hξ_nn n))
      (fun n t _ ↦ ⟨levyConcentration_nonneg (hξ_int n) (hξ_nn n) t,
        (levyConcentration_le_integral (hξ_int n) (hξ_nn n) t).trans (hM_bd n)⟩)
  have hQ_nn : ∀ t, 0 ≤ Q t := fun t ↦ (hQ_maps (mem_univ t)).1
  have hQ_le_μ : ∀ t, Q t ≤ μ := fun t ↦
    le_of_tendsto_of_tendsto (hQ_conv t) (hξ_lim.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun k ↦
        levyConcentration_le_integral (hξ_int (φ k)) (hξ_nn (φ k)) t)
  let α : ℝ := sSup (Set.range Q)
  have hQ_le_α : ∀ t, Q t ≤ α := fun t ↦
    le_csSup ⟨μ, Set.forall_mem_range.mpr hQ_le_μ⟩ (Set.mem_range_self t)
  have hQ_top : Tendsto Q atTop (𝓝 α) := tendsto_order.mpr
    ⟨fun b hb ↦ by
      obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := exists_lt_of_lt_csSup (Set.range_nonempty Q) hb
      filter_upwards [eventually_ge_atTop t₀] with t ht using ht₀.trans_le (hQ_mono ht),
     fun b hb ↦ Eventually.of_forall fun t ↦ (hQ_le_α t).trans_lt hb⟩
  exact ⟨φ, Q, α, hφ, hQ_mono, (hQ_nn 0).trans (hQ_le_α 0),
    csSup_le (Set.range_nonempty Q) (Set.forall_mem_range.mpr hQ_le_μ),
    fun t ↦ ⟨hQ_nn t, hQ_le_α t⟩, hQ_top, hQ_conv⟩

private lemma lions_tight_of_sup_eq_mass {d : ℕ}
    {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {Q : ℝ → ℝ} {μ : ℝ}
    (hρ_int : ∀ k, Integrable (ρ k)) (hρ_nn : ∀ k, ∀ᵐ x, 0 ≤ ρ k x)
    (hρ_lim : Tendsto (fun k ↦ ∫ x, ρ k x) atTop (𝓝 μ)) (hμ : 0 < μ)
    (hQ_mono : Monotone Q) (hQ_top : Tendsto Q atTop (𝓝 μ))
    (hQ_conv : ∀ t, Tendsto (fun k ↦ levyConcentration (ρ k) t) atTop (𝓝 (Q t))) :
    ∃ y : ℕ → EuclideanSpace ℝ (Fin d), ∀ ε > 0, ∃ R > 0,
      (∀ k, ∫ x in (Metric.ball (y k) R)ᶜ, ρ k x ≤ ε) ∧
      (∀ᶠ k in atTop, μ - ε ≤ ∫ x in Metric.ball (y k) R, ρ k x) := by
  obtain ⟨r₀, hr₀⟩ :=
    (hQ_top.eventually (eventually_gt_nhds (by linarith : (2 : ℝ) / 3 * μ < μ)))
      |>.exists_forall_of_atTop
  let R₀ : ℝ := max r₀ 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hQR₀ : (2 : ℝ) / 3 * μ < Q R₀ := (hr₀ r₀ le_rfl).trans_le (hQ_mono (le_max_left _ _))
  obtain ⟨K₀, hK₀⟩ :=
    ((hQ_conv R₀).eventually (eventually_gt_nhds hQR₀)).exists_forall_of_atTop
  have hy_ex : ∀ k, ∃ y : EuclideanSpace ℝ (Fin d),
      K₀ ≤ k → (2 : ℝ) / 3 * μ < ∫ x in Metric.ball y R₀, ρ k x := fun k ↦ by
    by_cases hk : K₀ ≤ k
    · obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) (hK₀ k hk)
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose y hy using hy_ex
  refine ⟨y, fun ε hε ↦ ?_⟩
  let δ : ℝ := min (ε / 2) (μ / 6)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
  have hδ_μ : δ ≤ μ / 6 := min_le_right _ _
  obtain ⟨r₁, hr₁⟩ := (hQ_top.eventually (eventually_gt_nhds (by linarith : μ - δ / 2 < μ)))
    |>.exists_forall_of_atTop
  let R₁ : ℝ := max r₁ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hQR₁ : μ - δ / 2 < Q R₁ := (hr₁ r₁ le_rfl).trans_le (hQ_mono (le_max_left _ _))
  obtain ⟨K₁', hK₁'⟩ := (((hQ_conv R₁).eventually (eventually_gt_nhds hQR₁)).and
    (Metric.tendsto_nhds.mp hρ_lim (δ / 2) (half_pos hδ_pos))).exists_forall_of_atTop
  let K₁ : ℕ := max K₀ K₁'
  have htail_ex : ∀ k, ∃ r : ℝ, 0 < r ∧ ∫ x in (Metric.ball (y k) r)ᶜ, ρ k x ≤ ε / 2 := fun k ↦ by
    obtain ⟨r, hr⟩ := ((tendsto_setIntegral_compl_ball_atTop (hρ_int k) (y k)).eventually
      (eventually_lt_nhds (half_pos hε))).exists_forall_of_atTop
    exact ⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      (setIntegral_mono_set (hρ_int k).integrableOn (ae_restrict_of_ae (hρ_nn k))
        (Eventually.of_forall (Set.compl_subset_compl.mpr
          (Metric.ball_subset_ball (le_max_left r 1))))).trans (hr r le_rfl).le⟩
  choose r hr_pos hr_le using htail_ex
  let R : ℝ := 2 * R₁ + R₀ + ∑ j ∈ Finset.range K₁, r j
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K₁, r j := Finset.sum_nonneg fun j _ ↦ (hr_pos j).le
  have hR_pos : 0 < R := by positivity
  have hcompl_half : ∀ k, ∫ x in (Metric.ball (y k) R)ᶜ, ρ k x ≤ ε / 2 := fun k ↦ by
    by_cases hk : K₁ ≤ k
    · have hk₀ : K₀ ≤ k := (le_max_left _ _).trans hk
      have hk₁ : K₁' ≤ k := (le_max_right _ _).trans hk
      obtain ⟨hlev, hmass⟩ := hK₁' k hk₁
      have hmass' : |(∫ x, ρ k x) - μ| < δ / 2 := by simpa [Real.dist_eq] using hmass
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlev
      have hadd_z := integral_add_compl isOpen_ball.measurableSet (hρ_int k)
        (s := Metric.ball z R₁)
      have hinter : (Metric.ball (y k) R₀ ∩ Metric.ball z R₁).Nonempty := by
        by_contra hemp
        have hle_c : ∫ x in Metric.ball (y k) R₀, ρ k x ≤ ∫ x in (Metric.ball z R₁)ᶜ, ρ k x :=
          setIntegral_mono_set (hρ_int k).integrableOn (ae_restrict_of_ae (hρ_nn k))
            (Eventually.of_forall fun x hx hxz ↦ hemp ⟨x, hx, hxz⟩)
        linarith [hy k hk₀, (abs_lt.mp hmass').2]
      obtain ⟨w, hw₀, hw₁⟩ := hinter
      have hsub : Metric.ball z R₁ ⊆ Metric.ball (y k) R := fun x hx ↦ by
        rw [Metric.mem_ball] at hx hw₀ hw₁ ⊢
        have hw₁' : dist z w < R₁ := by rwa [dist_comm]
        linarith [dist_triangle x z (y k), dist_triangle z w (y k)]
      exact (setIntegral_mono_set (hρ_int k).integrableOn (ae_restrict_of_ae (hρ_nn k))
        (Eventually.of_forall (Set.compl_subset_compl.mpr hsub))).trans
        (by linarith [(abs_lt.mp hmass').2])
    · have hrk_le : r k ≤ R := by
        have h1 := Finset.single_le_sum (fun j _ ↦ (hr_pos j).le)
          (Finset.mem_range.mpr (not_le.mp hk))
        linarith
      exact (setIntegral_mono_set (hρ_int k).integrableOn (ae_restrict_of_ae (hρ_nn k))
        (Eventually.of_forall (Set.compl_subset_compl.mpr
          (Metric.ball_subset_ball hrk_le)))).trans (hr_le k)
  refine ⟨R, hR_pos, fun k ↦ (hcompl_half k).trans (by linarith), ?_⟩
  filter_upwards [eventually_ge_atTop K₁] with k hk
  have hmass : |(∫ x, ρ k x) - μ| < δ / 2 := by
    simpa [Real.dist_eq] using (hK₁' k ((le_max_right _ _).trans hk)).2
  have hadd := integral_add_compl isOpen_ball.measurableSet (hρ_int k) (s := Metric.ball (y k) R)
  linarith [(abs_lt.mp hmass).1, hcompl_half k]

private lemma lions_dichotomy_of_sup_mem_Ioo {d : ℕ}
    {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {Q : ℝ → ℝ} {α μ : ℝ}
    (hρ_int : ∀ k, Integrable (ρ k)) (hρ_nn : ∀ k, ∀ᵐ x, 0 ≤ ρ k x)
    (hρ_lim : Tendsto (fun k ↦ ∫ x, ρ k x) atTop (𝓝 μ))
    (hQ_mono : Monotone Q) (hQ_le_α : ∀ t, Q t ≤ α) (hQ_top : Tendsto Q atTop (𝓝 α))
    (hQ_conv : ∀ t, Tendsto (fun k ↦ levyConcentration (ρ k) t) atTop (𝓝 (Q t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ R₁ : ℝ, ∃ R₂ : ℕ → ℝ, ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
      0 < R₁ ∧ Tendsto R₂ atTop atTop ∧ (∀ k ≥ N, R₁ < R₂ k) ∧
      ∀ k ≥ N,
        let ρ₁ := (Metric.ball (y k) R₁).indicator (ρ k)
        let ρ₂ := (Metric.ball (y k) (R₂ k))ᶜ.indicator (ρ k)
        |(∫ x, ρ₁ x) - α| < ε ∧ |(∫ x, ρ₂ x) - (μ - α)| < ε ∧
          ∫ x, |ρ k x - ρ₁ x - ρ₂ x| < ε := by
  let η : ℝ := ε / 4
  have hη_def : η = ε / 4 := rfl
  have hη_pos : 0 < η := by positivity
  obtain ⟨r₁, hr₁⟩ := (hQ_top.eventually (eventually_gt_nhds (by linarith : α - η < α)))
    |>.exists_forall_of_atTop
  let R₁ : ℝ := max r₁ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hQR₁ : α - η < Q R₁ := (hr₁ r₁ le_rfl).trans_le (hQ_mono (le_max_left _ _))
  have hT_ex : ∀ m : ℕ, ∃ T : ℕ, ∀ k ≥ T,
      levyConcentration (ρ k) (R₁ + (m : ℝ) + 1) < α + η := fun m ↦
    ((hQ_conv (R₁ + (m : ℝ) + 1)).eventually
      (eventually_lt_nhds ((hQ_le_α (R₁ + (m : ℝ) + 1)).trans_lt (by linarith))))
      |>.exists_forall_of_atTop
  choose T hT using hT_ex
  obtain ⟨N₀, hN₀⟩ := (((hQ_conv R₁).eventually (eventually_gt_nhds hQR₁)).and
    (Metric.tendsto_nhds.mp hρ_lim η hη_pos)).exists_forall_of_atTop
  let N : ℕ := max N₀ (T 0)
  let K : ℕ → ℕ := Nat.rec N fun m km ↦ max (km + 1) (T (m + 1))
  have hK_zero : K 0 = N := rfl
  have hK_upper : ∀ m k, K m ≤ k → levyConcentration (ρ k) (R₁ + (m : ℝ) + 1) < α + η := by
    intro m; induction m with
    | zero => exact fun k hk ↦ hT 0 k ((le_max_right N₀ (T 0)).trans hk)
    | succ m _ => exact fun k hk ↦ hT (m + 1) k ((le_max_right (K m + 1) (T (m + 1))).trans hk)
  let S : ℕ → Finset ℕ := fun k ↦
    @Finset.filter ℕ (fun m ↦ K m ≤ k) (fun m ↦ Nat.decLe (K m) k) (Finset.range (k + 1))
  let mIdx : ℕ → ℕ := fun k ↦ (S k).sup id
  let R₂ : ℕ → ℝ := fun k ↦ R₁ + (mIdx k : ℝ) + 1
  have hR₁_lt_R₂ : ∀ k, R₁ < R₂ k := fun k ↦ by
    have hm : (0 : ℝ) ≤ mIdx k := Nat.cast_nonneg _; linarith
  have hR₂_top : Tendsto R₂ atTop atTop := tendsto_atTop.mpr fun B ↦ by
    obtain ⟨M, hM⟩ := exists_nat_ge (B - R₁)
    filter_upwards [eventually_ge_atTop (max (K M) M)] with k hk
    have hM_mem : M ∈ S k := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right _ _).trans hk)),
        (le_max_left _ _).trans hk⟩
    have hM_le : (M : ℝ) ≤ mIdx k := Nat.cast_le.mpr (Finset.le_sup (f := id) hM_mem)
    dsimp [R₂]; linarith
  have hmIdx_le : ∀ k ≥ N, levyConcentration (ρ k) (R₂ k) < α + η := fun k hk ↦ by
    have h0_mem : 0 ∈ S k := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), hK_zero.symm ▸ hk⟩
    obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup (S k) ⟨0, h0_mem⟩ id
    have hm_eq' : mIdx k = m := hm_eq
    exact hK_upper (mIdx k) k (hm_eq'.symm ▸ (Finset.mem_filter.mp hm_mem).2)
  have hy_ex : ∀ k, ∃ y : EuclideanSpace ℝ (Fin d),
      N ≤ k → α - η < ∫ x in Metric.ball y R₁, ρ k x := fun k ↦ by
    by_cases hk : N ≤ k
    · obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
        exists_lt_of_lt_csSup (Set.range_nonempty _) (hN₀ k ((le_max_left _ _).trans hk)).1
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose y hy using hy_ex
  refine ⟨N, R₁, R₂, y, hR₁_pos, hR₂_top, fun k _ ↦ hR₁_lt_R₂ k, fun k hk ↦ ?_⟩
  have hmass : |(∫ x, ρ k x) - μ| < η := by
    simpa [Real.dist_eq] using (hN₀ k ((le_max_left _ _).trans hk)).2
  have hB₁_gt : α - η < ∫ x in Metric.ball (y k) R₁, ρ k x := hy k hk
  have hB₁_le_B₂ : ∫ x in Metric.ball (y k) R₁, ρ k x ≤
      ∫ x in Metric.ball (y k) (R₂ k), ρ k x :=
    setIntegral_mono_set (hρ_int k).integrableOn (ae_restrict_of_ae (hρ_nn k))
      (Eventually.of_forall (Metric.ball_subset_ball (hR₁_lt_R₂ k).le))
  have hB₂_lt : ∫ x in Metric.ball (y k) (R₂ k), ρ k x < α + η :=
    (setIntegral_ball_le_levyConcentration (hρ_int k) (hρ_nn k) (y k) (R₂ k)).trans_lt
      (hmIdx_le k hk)
  intro ρ₁ ρ₂
  have hρ₁_int : ∫ x, ρ₁ x = ∫ x in Metric.ball (y k) R₁, ρ k x :=
    integral_indicator isOpen_ball.measurableSet
  have hρ₂_int : ∫ x, ρ₂ x = ∫ x in (Metric.ball (y k) (R₂ k))ᶜ, ρ k x :=
    integral_indicator isOpen_ball.measurableSet.compl
  have hadd_B₂ := integral_add_compl isOpen_ball.measurableSet (hρ_int k)
    (s := Metric.ball (y k) (R₂ k))
  have hann_ae : (fun x ↦ |ρ k x - ρ₁ x - ρ₂ x|) =ᵐ[volume]
      (Metric.ball (y k) (R₂ k) \ Metric.ball (y k) R₁).indicator (ρ k) := by
    filter_upwards [hρ_nn k] with x hx
    rw [indicator_annulus_eq (ρ k) (y k) (hR₁_lt_R₂ k) x]
    exact abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hx) x)
  have hann_int : ∫ x, |ρ k x - ρ₁ x - ρ₂ x| =
      (∫ x in Metric.ball (y k) (R₂ k), ρ k x) - ∫ x in Metric.ball (y k) R₁, ρ k x := by
    rw [integral_congr_ae hann_ae,
      integral_indicator (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet),
      setIntegral_diff_eq_sub isOpen_ball.measurableSet (hρ_int k).integrableOn
        (Metric.ball_subset_ball (hR₁_lt_R₂ k).le)]
  exact ⟨by rw [hρ₁_int, abs_lt]; exact ⟨by linarith, by linarith⟩,
    by rw [hρ₂_int, abs_lt]; exact ⟨by linarith [(abs_lt.mp hmass).1],
      by linarith [(abs_lt.mp hmass).2]⟩,
    by rw [hann_int]; linarith⟩

/-- **Lions's Concentration-Compactness Lemma I.1** (P.-L. Lions, *Ann. Inst. H. Poincaré Anal.
Non Linéaire* **1** (1984), Lemma I.1): let `ξ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ` be a sequence
of integrable almost-everywhere nonnegative functions whose integrals converge to `μ > 0`. Then
there exists a strictly increasing subsequence `φ : ℕ → ℕ` such that `ρ k := ξ (φ k)` satisfies
one of the three concentration-compactness alternatives:
(i) tightness up to translations `y k`,
(ii) vanishing of `levyConcentration (ρ k) R` for every `R > 0`, or
(iii) dichotomy into mass `α ∈ (0, μ)` inside `B_{R₁}(y k)` and mass `μ - α` outside
`B_{R₂ k}(y k)` with `R₂ k → ∞`. -/
theorem lions_concentration_compactness {d : ℕ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hξ_int : ∀ n, Integrable (ξ n))
    (hξ_nn : ∀ n, ∀ᵐ x, 0 ≤ ξ n x)
    (hξ_lim : Tendsto (fun n ↦ ∫ x, ξ n x) atTop (𝓝 μ))
    (hμ : 0 < μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      let ρ := fun k ↦ ξ (φ k)
      (∃ y : ℕ → EuclideanSpace ℝ (Fin d), ∀ ε > 0, ∃ R > 0,
        (∀ k, ∫ x in (Metric.ball (y k) R)ᶜ, ρ k x ≤ ε) ∧
        (∀ᶠ k in atTop, μ - ε ≤ ∫ x in Metric.ball (y k) R, ρ k x)) ∨
      (∀ R > 0, Tendsto (fun k ↦ levyConcentration (ρ k) R) atTop (𝓝 0)) ∨
      (∃ α ∈ Set.Ioo 0 μ, ∀ ε > 0, ∃ N : ℕ, ∃ R₁ : ℝ, ∃ R₂ : ℕ → ℝ,
        ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
          0 < R₁ ∧ Tendsto R₂ atTop atTop ∧ (∀ k ≥ N, R₁ < R₂ k) ∧
          ∀ k ≥ N,
            let ρ₁ := (Metric.ball (y k) R₁).indicator (ρ k)
            let ρ₂ := (Metric.ball (y k) (R₂ k))ᶜ.indicator (ρ k)
            |(∫ x, ρ₁ x) - α| < ε ∧ |(∫ x, ρ₂ x) - (μ - α)| < ε ∧
              ∫ x, |ρ k x - ρ₁ x - ρ₂ x| < ε) := by
  obtain ⟨φ, Q, α, hφ, hQ_mono, hα_nn, hα_le_μ, hQ_bd, hQ_top, hQ_conv⟩ :=
    exists_subseq_levyConcentration_tendsto hξ_int hξ_nn hξ_lim
  refine ⟨φ, hφ, ?_⟩
  rcases eq_or_lt_of_le hα_nn with rfl | hα_pos
  · exact Or.inr (Or.inl fun R _ ↦ by
      simpa [le_antisymm (hQ_bd R).2 (hQ_bd R).1] using hQ_conv R)
  · rcases eq_or_lt_of_le hα_le_μ with rfl | hα_lt_μ
    · exact Or.inl (lions_tight_of_sup_eq_mass (fun k ↦ hξ_int (φ k))
        (fun k ↦ hξ_nn (φ k)) (hξ_lim.comp hφ.tendsto_atTop) hμ hQ_mono hQ_top hQ_conv)
    · exact Or.inr (Or.inr ⟨α, ⟨hα_pos, hα_lt_μ⟩, fun ε hε ↦
        lions_dichotomy_of_sup_mem_Ioo (fun k ↦ hξ_int (φ k)) (fun k ↦ hξ_nn (φ k))
          (hξ_lim.comp hφ.tendsto_atTop) hQ_mono (fun t ↦ (hQ_bd t).2) hQ_top hQ_conv hε⟩)

/-- Constant-mass specialization of `lions_concentration_compactness`: when `∫ x, ξ n x = μ > 0`
for every `n`, the tightness alternative holds uniformly for all `k : ℕ`. -/
theorem lions_concentration_compactness_of_integral_eq {d : ℕ}
    {ξ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hξ_int : ∀ n, Integrable (ξ n))
    (hξ_nn : ∀ n, ∀ᵐ x, 0 ≤ ξ n x)
    (hξ_mass : ∀ n, ∫ x, ξ n x = μ)
    (hμ : 0 < μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      let ρ := fun k ↦ ξ (φ k)
      (∃ y : ℕ → EuclideanSpace ℝ (Fin d), ∀ ε > 0, ∃ R > 0, ∀ k,
        ∫ x in (Metric.ball (y k) R)ᶜ, ρ k x ≤ ε ∧
        μ - ε ≤ ∫ x in Metric.ball (y k) R, ρ k x) ∨
      (∀ R > 0, Tendsto (fun k ↦ levyConcentration (ρ k) R) atTop (𝓝 0)) ∨
      (∃ α ∈ Set.Ioo 0 μ, ∀ ε > 0, ∃ N : ℕ, ∃ R₁ : ℝ, ∃ R₂ : ℕ → ℝ,
        ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
          0 < R₁ ∧ Tendsto R₂ atTop atTop ∧ (∀ k ≥ N, R₁ < R₂ k) ∧
          ∀ k ≥ N,
            let ρ₁ := (Metric.ball (y k) R₁).indicator (ρ k)
            let ρ₂ := (Metric.ball (y k) (R₂ k))ᶜ.indicator (ρ k)
            |(∫ x, ρ₁ x) - α| < ε ∧ |(∫ x, ρ₂ x) - (μ - α)| < ε ∧
              ∫ x, |ρ k x - ρ₁ x - ρ₂ x| < ε) := by
  have hlim : Tendsto (fun n ↦ ∫ x, ξ n x) atTop (𝓝 μ) := by simp [hξ_mass]
  obtain ⟨φ, hφ, ⟨y, hy⟩ | hvan | hdich⟩ :=
    lions_concentration_compactness hξ_int hξ_nn hlim hμ
  · refine ⟨φ, hφ, Or.inl ⟨y, fun ε hε ↦ ?_⟩⟩
    obtain ⟨R, hR_pos, hcompl, _⟩ := hy ε hε
    refine ⟨R, hR_pos, fun k ↦ ⟨hcompl k, ?_⟩⟩
    have hadd := integral_add_compl isOpen_ball.measurableSet (hξ_int (φ k))
      (s := Metric.ball (y k) R)
    linarith [hξ_mass (φ k), hcompl k]
  · exact ⟨φ, hφ, Or.inr (Or.inl hvan)⟩
  · exact ⟨φ, hφ, Or.inr (Or.inr hdich)⟩

end WholeSpace

/-! ### 3. Diagonalized Dichotomy Subsequence and Support Separation -/

section DichotomyDiagonal

private lemma exists_strictMono_ge_pair (N M : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, N k ≤ ψ k ∧ M k ≤ ψ k := by
  let ψ : ℕ → ℕ := Nat.rec (max (N 0) (M 0)) fun k ψk ↦
    max (ψk + 1) (max (N (k + 1)) (M (k + 1)))
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), fun k ↦ ?_⟩
  induction k with
  | zero => exact ⟨le_max_left _ _, le_max_right _ _⟩
  | succ _ _ =>
    exact ⟨(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩

/-- Every point in the topological support of `(Metric.ball y R₁).indicator f` and every point in
the topological support of `(Metric.ball y R₂)ᶜ.indicator g` are separated by distance at least
`R₂ - R₁`. -/
theorem sub_le_dist_of_mem_tsupport_indicator_ball {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} {y : X} {R₁ R₂ : ℝ} {x₁ x₂ : X}
    (hx₁ : x₁ ∈ tsupport ((Metric.ball y R₁).indicator f))
    (hx₂ : x₂ ∈ tsupport ((Metric.ball y R₂)ᶜ.indicator g)) :
    R₂ - R₁ ≤ dist x₁ x₂ := by
  have h₁ : dist x₁ y ≤ R₁ := Metric.mem_closedBall.mp <|
    ((closure_mono Set.support_indicator_subset).trans Metric.closure_ball_subset_closedBall) hx₁
  have h₂ : R₂ ≤ dist x₂ y := not_lt.mp <| Metric.mem_ball.not.mp <|
    ((closure_mono Set.support_indicator_subset).trans isOpen_ball.isClosed_compl.closure_eq.le) hx₂
  have htri : dist x₂ y ≤ dist x₁ x₂ + dist x₁ y := by
    simpa [dist_comm x₂ x₁] using dist_triangle x₂ x₁ y
  linarith

/-- Every point in the support of `(Metric.ball y R₁).indicator f` and every point in the support
of `(Metric.ball y R₂)ᶜ.indicator g` are separated by distance at least `R₂ - R₁`. -/
theorem sub_le_dist_of_mem_support_indicator_ball {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} {y : X} {R₁ R₂ : ℝ} {x₁ x₂ : X}
    (hx₁ : x₁ ∈ Function.support ((Metric.ball y R₁).indicator f))
    (hx₂ : x₂ ∈ Function.support ((Metric.ball y R₂)ᶜ.indicator g)) :
    R₂ - R₁ ≤ dist x₁ x₂ :=
  sub_le_dist_of_mem_tsupport_indicator_ball (subset_tsupport _ hx₁) (subset_tsupport _ hx₂)

/-- **Diagonalized dichotomy subsequence**: from the `ε`-indexed dichotomy alternative of
`lions_concentration_compactness`, extract a further strictly increasing subsequence `ψ : ℕ → ℕ`,
radii `0 < R₁ k < R₂ k` with `R₂ k - R₁ k → ∞`, and centers `y k` such that the inner-ball part
`ρ₁ k`, outer-complement part `ρ₂ k`, and annular remainder `ρ₃ k = ρ (ψ k) - ρ₁ k - ρ₂ k` satisfy
pointwise domination `0 ≤ ρᵢ k x ≤ ρ (ψ k) x` wherever `0 ≤ ρ (ψ k) x` together with
`∫ ρ₁ k → α`, `∫ ρ₂ k → μ - α`, `∫ |ρ₃ k| → 0`, and `∫ ρ₃ k → 0`. -/
theorem exists_dichotomy_subseq_of_dichotomy {d : ℕ}
    {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {α μ : ℝ}
    (hdich : ∀ ε > 0, ∃ N : ℕ, ∃ R₁ : ℝ, ∃ R₂ : ℕ → ℝ,
      ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
        0 < R₁ ∧ Tendsto R₂ atTop atTop ∧ (∀ k ≥ N, R₁ < R₂ k) ∧
        ∀ k ≥ N,
          let ρ₁ := (Metric.ball (y k) R₁).indicator (ρ k)
          let ρ₂ := (Metric.ball (y k) (R₂ k))ᶜ.indicator (ρ k)
          |(∫ x, ρ₁ x) - α| < ε ∧ |(∫ x, ρ₂ x) - (μ - α)| < ε ∧
            ∫ x, |ρ k x - ρ₁ x - ρ₂ x| < ε) :
    ∃ (ψ : ℕ → ℕ) (R₁ R₂ : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin d)),
      StrictMono ψ ∧
      (∀ k, 0 < R₁ k ∧ R₁ k < R₂ k) ∧
      Tendsto (fun k ↦ R₂ k - R₁ k) atTop atTop ∧
      (let ρ₁ := fun k ↦ (Metric.ball (y k) (R₁ k)).indicator (ρ (ψ k))
       let ρ₂ := fun k ↦ (Metric.ball (y k) (R₂ k))ᶜ.indicator (ρ (ψ k))
       let ρ₃ := fun k ↦ ρ (ψ k) - ρ₁ k - ρ₂ k
       (∀ k x, 0 ≤ ρ (ψ k) x →
         0 ≤ ρ₁ k x ∧ 0 ≤ ρ₂ k x ∧ 0 ≤ ρ₃ k x ∧
           ρ₁ k x ≤ ρ (ψ k) x ∧ ρ₂ k x ≤ ρ (ψ k) x ∧ ρ₃ k x ≤ ρ (ψ k) x) ∧
       Tendsto (fun k ↦ ∫ x, ρ₁ k x) atTop (𝓝 α) ∧
       Tendsto (fun k ↦ ∫ x, ρ₂ k x) atTop (𝓝 (μ - α)) ∧
       Tendsto (fun k ↦ ∫ x, |ρ₃ k x|) atTop (𝓝 0) ∧
       Tendsto (fun k ↦ ∫ x, ρ₃ k x) atTop (𝓝 0)) := by
  choose N r₁ r₂ z hr₁_pos hr₂_top hr₁_lt hbd using
    fun k : ℕ ↦ hdich (((k : ℝ) + 1)⁻¹) (by positivity)
  choose M hM using fun k : ℕ ↦
    (tendsto_atTop.mp (hr₂_top k) (r₁ k + (k : ℝ) + 1)).exists_forall_of_atTop
  obtain ⟨ψ, hψ_strict, hψ_ge⟩ := exists_strictMono_ge_pair N M
  let R₁ : ℕ → ℝ := r₁
  let R₂ : ℕ → ℝ := fun k ↦ r₂ k (ψ k)
  let y : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ z k (ψ k)
  have hR_ord : ∀ k, 0 < R₁ k ∧ R₁ k < R₂ k := fun k ↦
    ⟨hr₁_pos k, hr₁_lt k (ψ k) (hψ_ge k).1⟩
  have hdiff_top : Tendsto (fun k ↦ R₂ k - R₁ k) atTop atTop := tendsto_atTop.mpr fun B ↦ by
    obtain ⟨K, hK⟩ := exists_nat_ge B
    filter_upwards [eventually_ge_atTop K] with k hk
    have hgap := hM k (ψ k) (hψ_ge k).2
    have hkK : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
    dsimp [R₁, R₂]; linarith
  have hinv_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine ⟨ψ, R₁, R₂, y, hψ_strict, hR_ord, hdiff_top, ?_⟩
  intro ρ₁ ρ₂ ρ₃
  refine ⟨fun k x hx ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hann := indicator_annulus_eq (ρ (ψ k)) (y k) (hR_ord k).2 x
    refine ⟨Set.indicator_nonneg (fun _ _ ↦ hx) x, Set.indicator_nonneg (fun _ _ ↦ hx) x, ?_,
      Set.indicator_le_self' (fun _ _ ↦ hx) x, Set.indicator_le_self' (fun _ _ ↦ hx) x, ?_⟩
    · change 0 ≤ ρ (ψ k) x - ρ₁ k x - ρ₂ k x
      rw [hann]; exact Set.indicator_nonneg (fun _ _ ↦ hx) x
    · change ρ (ψ k) x - ρ₁ k x - ρ₂ k x ≤ ρ (ψ k) x
      rw [hann]; exact Set.indicator_le_self' (fun _ _ ↦ hx) x
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hinv_zero.eventually (eventually_lt_nhds hε)] with k hk
    rw [Real.dist_eq]; exact (hbd k (ψ k) (hψ_ge k).1).1.trans hk
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hinv_zero.eventually (eventually_lt_nhds hε)] with k hk
    rw [Real.dist_eq]; exact (hbd k (ψ k) (hψ_ge k).1).2.1.trans hk
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_zero
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun k ↦ (hbd k (ψ k) (hψ_ge k).1).2.2.le)
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hinv_zero.eventually (eventually_lt_nhds hε)] with k hk
    rw [Real.dist_eq, sub_zero]
    exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm (ρ₃ k)).trans_lt
      ((hbd k (ψ k) (hψ_ge k).1).2.2.trans hk)

end DichotomyDiagonal

/-! ### 4. Restricted-Domain Lions Concentration-Compactness on Measurable `Ω ⊆ ℝ^d` -/

section RestrictedDomain

private lemma nonempty_of_tendsto_setIntegral_pos {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ξ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hξ_lim : Tendsto (fun n ↦ ∫ x in Ω, ξ n x) atTop (𝓝 μ)) (hμ : 0 < μ) :
    Ω.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
  simp only [setIntegral_empty] at hξ_lim
  linarith [tendsto_nhds_unique hξ_lim tendsto_const_nhds]

private lemma setIntegral_indicator_eq_inter {d : ℕ}
    {Ω s : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hs : MeasurableSet s)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in s, Ω.indicator f x = ∫ x in Ω ∩ s, f x := by
  rw [← integral_indicator hs, ← integral_indicator (hΩ.inter hs)]
  congr 1; ext x
  by_cases hxΩ : x ∈ Ω <;> by_cases hxs : x ∈ s <;> simp [hxΩ, hxs]

private lemma setIntegral_inter_mono {d : ℕ} {Ω s t : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_int : IntegrableOn f Ω volume)
    (hf_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f x) (hst : s ⊆ t) :
    ∫ x in Ω ∩ s, f x ≤ ∫ x in Ω ∩ t, f x :=
  setIntegral_mono_set (hf_int.mono_set Set.inter_subset_left)
    (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hf_nn)
    (Eventually.of_forall (Set.inter_subset_inter_right Ω hst))

private lemma nonempty_of_setIntegral_pos {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : 0 < ∫ x in s, f x) :
    s.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp; simp at hpos

/-- **Lions's Concentration-Compactness Lemma on a measurable domain `Ω ⊆ ℝ^d`**: let `Ω` be a
measurable subset of `EuclideanSpace ℝ (Fin d)` and let `ξ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ`
satisfy `IntegrableOn (ξ n) Ω`, `0 ≤ ξ n` almost everywhere on `Ω`, and `∫ x in Ω, ξ n x → μ > 0`.
Then along a strictly increasing subsequence `ρ k := ξ (φ k)`, one of the three `Ω`-restricted
alternatives holds:
(i) tightness around centers `y k ∈ Ω`,
(ii) vanishing of `sup_{y ∈ Ω} ∫_{Ω ∩ B_R(y)} ρ k` for every `R > 0`, or
(iii) dichotomy around centers `y k ∈ Ω` into functions `ρ₁, ρ₂` supported in `Ω`. -/
theorem lions_concentration_compactness_on {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {ξ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hξ_int : ∀ n, IntegrableOn (ξ n) Ω volume)
    (hξ_nn : ∀ n, ∀ᵐ x ∂volume.restrict Ω, 0 ≤ ξ n x)
    (hξ_lim : Tendsto (fun n ↦ ∫ x in Ω, ξ n x) atTop (𝓝 μ))
    (hμ : 0 < μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      let ρ := fun k ↦ ξ (φ k)
      (∃ y : ℕ → EuclideanSpace ℝ (Fin d), (∀ k, y k ∈ Ω) ∧ ∀ ε > 0, ∃ R > 0,
        (∀ k, ∫ x in Ω ∩ (Metric.ball (y k) R)ᶜ, ρ k x ≤ ε) ∧
        (∀ᶠ k in atTop, μ - ε ≤ ∫ x in Ω ∩ Metric.ball (y k) R, ρ k x)) ∨
      (∀ R > 0,
        Tendsto (fun k ↦ sSup ((fun y ↦ ∫ x in Ω ∩ Metric.ball y R, ρ k x) '' Ω))
          atTop (𝓝 0)) ∨
      (∃ α ∈ Set.Ioo 0 μ, ∀ ε > 0, ∃ N : ℕ, ∃ R₁ : ℝ, ∃ R₂ : ℕ → ℝ,
        ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
          (∀ k, y k ∈ Ω) ∧ 0 < R₁ ∧ Tendsto R₂ atTop atTop ∧ (∀ k ≥ N, R₁ < R₂ k) ∧
          ∀ k ≥ N,
            let ρ₁ := (Ω ∩ Metric.ball (y k) R₁).indicator (ρ k)
            let ρ₂ := (Ω ∩ (Metric.ball (y k) (R₂ k))ᶜ).indicator (ρ k)
            Function.support ρ₁ ⊆ Ω ∧ Function.support ρ₂ ⊆ Ω ∧
              |(∫ x in Ω, ρ₁ x) - α| < ε ∧ |(∫ x in Ω, ρ₂ x) - (μ - α)| < ε ∧
              ∫ x in Ω, |ρ k x - ρ₁ x - ρ₂ x| < ε) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_tendsto_setIntegral_pos hξ_lim hμ
  let ξExt : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ Ω.indicator (ξ n)
  have hExt_int : ∀ n, Integrable (ξExt n) := fun n ↦ (hξ_int n).integrable_indicator hΩ
  have hExt_nn : ∀ n, ∀ᵐ x, 0 ≤ ξExt n x := fun n ↦ by
    filter_upwards [(ae_restrict_iff' hΩ).mp (hξ_nn n)] with x hx
    by_cases hxΩ : x ∈ Ω <;> simp [ξExt, hxΩ, hx]
  have hExt_lim : Tendsto (fun n ↦ ∫ x, ξExt n x) atTop (𝓝 μ) := by
    rwa [show (fun n ↦ ∫ x, ξExt n x) = fun n ↦ ∫ x in Ω, ξ n x from
      funext fun _ ↦ integral_indicator hΩ]
  obtain ⟨φ, hφ, hcases⟩ := lions_concentration_compactness hExt_int hExt_nn hExt_lim hμ
  refine ⟨φ, hφ, ?_⟩
  let ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦ ξ (φ k)
  let ρExt : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k ↦ ξExt (φ k)
  have hρ_int : ∀ k, IntegrableOn (ρ k) Ω volume := fun k ↦ hξ_int (φ k)
  have hρ_nn : ∀ k, ∀ᵐ x ∂volume.restrict Ω, 0 ≤ ρ k x := fun k ↦ hξ_nn (φ k)
  rcases hcases with ⟨yExt, hyExt⟩ | hvan | ⟨α, hα, hdich⟩
  · left
    obtain ⟨R₀, hR₀_pos, _, hK₀_ev⟩ := hyExt (μ / 2) (half_pos hμ)
    obtain ⟨K₀, hK₀⟩ := hK₀_ev.exists_forall_of_atTop
    have hy_ex : ∀ k, ∃ y : EuclideanSpace ℝ (Fin d),
        y ∈ Ω ∧ (K₀ ≤ k → y ∈ Metric.ball (yExt k) R₀) := fun k ↦ by
      by_cases hk : K₀ ≤ k
      · have hge := hK₀ k hk
        rw [setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet] at hge
        obtain ⟨y, hyΩ, hyB⟩ := nonempty_of_setIntegral_pos (by linarith)
        exact ⟨y, hyΩ, fun _ ↦ hyB⟩
      · exact ⟨x₀, hx₀, fun h ↦ absurd h hk⟩
    choose y hyΩ hyB using hy_ex
    refine ⟨y, hyΩ, fun ε hε ↦ ?_⟩
    obtain ⟨rExt, hrExt_pos, hcompl, hball⟩ := hyExt ε hε
    let R : ℝ := rExt + R₀ + 1 + ∑ j ∈ Finset.range K₀, dist (y j) (yExt j)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K₀, dist (y j) (yExt j) :=
      Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    have hR_pos : 0 < R := by positivity
    have hsub_all : ∀ k, Metric.ball (yExt k) rExt ⊆ Metric.ball (y k) R := fun k x hx ↦ by
      rw [Metric.mem_ball] at hx ⊢
      have ht := dist_triangle x (yExt k) (y k)
      by_cases hk : K₀ ≤ k
      · have hd : dist (yExt k) (y k) < R₀ := by
          rw [dist_comm]; exact Metric.mem_ball.mp (hyB k hk)
        linarith
      · have hd : dist (yExt k) (y k) ≤ ∑ j ∈ Finset.range K₀, dist (y j) (yExt j) := by
          rw [dist_comm]
          exact Finset.single_le_sum (fun _ _ ↦ dist_nonneg) (Finset.mem_range.mpr (not_le.mp hk))
        linarith
    refine ⟨R, hR_pos, fun k ↦ ?_, ?_⟩
    · have hc := hcompl k
      rw [setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet.compl] at hc
      exact (setIntegral_inter_mono (hρ_int k) (hρ_nn k)
        (Set.compl_subset_compl.mpr (hsub_all k))).trans hc
    · filter_upwards [hball] with k hk
      rw [setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet] at hk
      exact hk.trans (setIntegral_inter_mono (hρ_int k) (hρ_nn k) (hsub_all k))
  · right; left
    intro R hR
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hvan R hR)
      (fun k ↦ ?_) (fun k ↦ ?_)
    · have hbdd : BddAbove ((fun y ↦ ∫ x in Ω ∩ Metric.ball y R, ρ k x) '' Ω) :=
        ⟨levyConcentration (ρExt k) R, by
          rintro _ ⟨y, -, rfl⟩; dsimp only
          rw [← setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet]
          exact setIntegral_ball_le_levyConcentration (hExt_int (φ k)) (hExt_nn (φ k)) y R⟩
      exact (setIntegral_nonneg_of_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hρ_nn k))).trans
        (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
    · refine csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀⟩) ?_
      rintro _ ⟨y, -, rfl⟩; dsimp only
      rw [← setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet]
      exact setIntegral_ball_le_levyConcentration (hExt_int (φ k)) (hExt_nn (φ k)) y R
  · right; right
    refine ⟨α, hα, fun ε hε ↦ ?_⟩
    let η : ℝ := min (ε / 4) (α / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (half_pos hα.1)
    have hη_ε : η ≤ ε / 4 := min_le_left _ _
    have hη_α : η ≤ α / 2 := min_le_right _ _
    obtain ⟨N₀, r1Ext, r2Ext, yExt, hr1Ext_pos, hr2Ext_top, hrExt_lt, hbd⟩ := hdich η hη_pos
    obtain ⟨N₁, hN₁⟩ := (tendsto_atTop.mp hr2Ext_top (3 * r1Ext + 1)).exists_forall_of_atTop
    let N : ℕ := max N₀ N₁
    have hy_ex : ∀ k, ∃ y : EuclideanSpace ℝ (Fin d),
        y ∈ Ω ∧ (N ≤ k → y ∈ Metric.ball (yExt k) r1Ext) := fun k ↦ by
      by_cases hk : N ≤ k
      · have hb₁ := (hbd k ((le_max_left _ _).trans hk)).1
        rw [integral_indicator isOpen_ball.measurableSet,
          setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet] at hb₁
        obtain ⟨y, hyΩ, hyB⟩ := nonempty_of_setIntegral_pos (by linarith [(abs_lt.mp hb₁).1, hα.1])
        exact ⟨y, hyΩ, fun _ ↦ hyB⟩
      · exact ⟨x₀, hx₀, fun h ↦ absurd h hk⟩
    choose y hyΩ hyB using hy_ex
    let R₁ : ℝ := 2 * r1Ext
    let R₂ : ℕ → ℝ := fun k ↦ r2Ext k - r1Ext
    have hR₁_pos : 0 < R₁ := by positivity
    have hR₂_top : Tendsto R₂ atTop atTop := tendsto_atTop.mpr fun B ↦ by
      filter_upwards [tendsto_atTop.mp hr2Ext_top (B + r1Ext)] with k hk
      dsimp [R₂]; linarith
    have hR_lt : ∀ k ≥ N, R₁ < R₂ k := fun k hk ↦ by
      have hk₁ := hN₁ k ((le_max_right _ _).trans hk); dsimp [R₁, R₂]; linarith
    refine ⟨N, R₁, R₂, y, hyΩ, hR₁_pos, hR₂_top, hR_lt, fun k hk ↦ ?_⟩
    have hk₀ : N₀ ≤ k := (le_max_left _ _).trans hk
    obtain ⟨hb₁, hb₂, hb₃⟩ := hbd k hk₀
    have hdist_y : dist (y k) (yExt k) < r1Ext := Metric.mem_ball.mp (hyB k hk)
    have hsub₁ : Metric.ball (yExt k) r1Ext ⊆ Metric.ball (y k) R₁ := fun x hx ↦ by
      rw [Metric.mem_ball] at hx ⊢
      have hd : dist (yExt k) (y k) < r1Ext := by rwa [dist_comm]
      dsimp [R₁]; linarith [dist_triangle x (yExt k) (y k)]
    have hsub₂ : Metric.ball (y k) (R₂ k) ⊆ Metric.ball (yExt k) (r2Ext k) := fun x hx ↦ by
      rw [Metric.mem_ball] at hx ⊢; dsimp [R₂] at hx; linarith [dist_triangle x (y k) (yExt k)]
    have hsub₁₂ : Metric.ball (y k) R₁ ⊆ Metric.ball (y k) (R₂ k) :=
      Metric.ball_subset_ball (hR_lt k hk).le
    rw [integral_indicator isOpen_ball.measurableSet,
      setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet] at hb₁
    rw [integral_indicator isOpen_ball.measurableSet.compl,
      setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet.compl] at hb₂
    have hann_tilde : ∫ x, |ρExt k x - (Metric.ball (yExt k) r1Ext).indicator (ρExt k) x -
        (Metric.ball (yExt k) (r2Ext k))ᶜ.indicator (ρExt k) x| =
        (∫ x in Ω ∩ Metric.ball (yExt k) (r2Ext k), ρ k x) -
          ∫ x in Ω ∩ Metric.ball (yExt k) r1Ext, ρ k x := by
      have hae : (fun x ↦ |ρExt k x - (Metric.ball (yExt k) r1Ext).indicator (ρExt k) x -
          (Metric.ball (yExt k) (r2Ext k))ᶜ.indicator (ρExt k) x|) =ᵐ[volume]
          (Metric.ball (yExt k) (r2Ext k) \ Metric.ball (yExt k) r1Ext).indicator (ρExt k) := by
        filter_upwards [hExt_nn (φ k)] with x hx
        rw [indicator_annulus_eq (ρExt k) (yExt k) (hrExt_lt k hk₀) x]
        exact abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hx) x)
      rw [integral_congr_ae hae,
        integral_indicator (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet),
        setIntegral_diff_eq_sub isOpen_ball.measurableSet (hExt_int (φ k)).integrableOn
          (Metric.ball_subset_ball (hrExt_lt k hk₀).le),
        setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet,
        setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet]
    rw [hann_tilde] at hb₃
    have hI_le₁ := setIntegral_inter_mono (hρ_int k) (hρ_nn k) hsub₁
    have hI_le₁₂ := setIntegral_inter_mono (hρ_int k) (hρ_nn k) hsub₁₂
    have hI_le₂ := setIntegral_inter_mono (hρ_int k) (hρ_nn k) hsub₂
    have htot_split : ∀ z r, (∫ x in Ω ∩ Metric.ball z r, ρ k x) +
        ∫ x in Ω ∩ (Metric.ball z r)ᶜ, ρ k x = ∫ x in Ω, ρ k x := fun z r ↦ by
      rw [← setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet,
        ← setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet.compl,
        integral_add_compl isOpen_ball.measurableSet (hExt_int (φ k)), integral_indicator hΩ]
    have htot_tilde := htot_split (yExt k) (r2Ext k)
    have htot_y := htot_split (y k) (R₂ k)
    intro ρ₁ ρ₂
    have hsupp₁ : Function.support ρ₁ ⊆ Ω :=
      Set.support_indicator_subset.trans Set.inter_subset_left
    have hsupp₂ : Function.support ρ₂ ⊆ Ω :=
      Set.support_indicator_subset.trans Set.inter_subset_left
    have hint₁ : ∫ x in Ω, ρ₁ x = ∫ x in Ω ∩ Metric.ball (y k) R₁, ρ k x := by
      rw [← integral_indicator hΩ, Set.indicator_eq_self.mpr hsupp₁,
        integral_indicator (hΩ.inter isOpen_ball.measurableSet)]
    have hint₂ : ∫ x in Ω, ρ₂ x = ∫ x in Ω ∩ (Metric.ball (y k) (R₂ k))ᶜ, ρ k x := by
      rw [← integral_indicator hΩ, Set.indicator_eq_self.mpr hsupp₂,
        integral_indicator (hΩ.inter isOpen_ball.measurableSet.compl)]
    have hint₃ : ∫ x in Ω, |ρ k x - ρ₁ x - ρ₂ x| =
        (∫ x in Ω ∩ Metric.ball (y k) (R₂ k), ρ k x) -
          ∫ x in Ω ∩ Metric.ball (y k) R₁, ρ k x := by
      have hae : (fun x ↦ |ρ k x - ρ₁ x - ρ₂ x|) =ᵐ[volume.restrict Ω]
          (Metric.ball (y k) (R₂ k) \ Metric.ball (y k) R₁).indicator (ρ k) := by
        filter_upwards [hρ_nn k, ae_restrict_mem hΩ] with x hx hxΩ
        have hr₁ : ρ₁ x = (Metric.ball (y k) R₁).indicator (ρ k) x := by
          by_cases hB : x ∈ Metric.ball (y k) R₁ <;> simp [ρ₁, ρ, hxΩ, hB]
        have hr₂ : ρ₂ x = (Metric.ball (y k) (R₂ k))ᶜ.indicator (ρ k) x := by
          by_cases hB : x ∈ Metric.ball (y k) (R₂ k) <;> simp [ρ₂, ρ, hxΩ, hB]
        rw [hr₁, hr₂, indicator_annulus_eq (ρ k) (y k) (hR_lt k hk) x]
        exact abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hx) x)
      have hind_inter : Ω.indicator ((Metric.ball (y k) (R₂ k) \ Metric.ball (y k) R₁).indicator
          (ρ k)) = ((Ω ∩ Metric.ball (y k) (R₂ k)) \ (Ω ∩ Metric.ball (y k) R₁)).indicator
          (ρ k) := by
        ext x; by_cases hxΩ : x ∈ Ω <;> by_cases hx₁ : x ∈ Metric.ball (y k) R₁ <;>
          by_cases hx₂ : x ∈ Metric.ball (y k) (R₂ k) <;> simp [hxΩ, hx₁, hx₂]
      rw [integral_congr_ae hae, ← integral_indicator hΩ, hind_inter,
        integral_indicator
          ((hΩ.inter isOpen_ball.measurableSet).diff (hΩ.inter isOpen_ball.measurableSet)),
        setIntegral_diff_eq_sub (hΩ.inter isOpen_ball.measurableSet)
          ((hρ_int k).mono_set Set.inter_subset_left) (Set.inter_subset_inter_right Ω hsub₁₂)]
    exact ⟨hsupp₁, hsupp₂,
      by rw [hint₁, abs_lt]; exact ⟨by linarith [(abs_lt.mp hb₁).1],
        by linarith [(abs_lt.mp hb₁).2]⟩,
      by rw [hint₂, abs_lt]; exact ⟨by linarith [(abs_lt.mp hb₁).1, (abs_lt.mp hb₂).1],
        by linarith [(abs_lt.mp hb₂).2]⟩,
      by rw [hint₃]; linarith⟩

/-- **Constant-mass Lions Concentration-Compactness on `Ω ⊆ ℝ^d`**: when `∫ x in Ω, ξ n x = μ > 0`
for every `n`, the tightness lower bound `μ - ε ≤ ∫ x in Ω ∩ Metric.ball (y k) R, ρ k x` holds
uniformly for all `k : ℕ`. -/
theorem lions_concentration_compactness_on_of_integral_eq {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {ξ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hξ_int : ∀ n, IntegrableOn (ξ n) Ω volume)
    (hξ_nn : ∀ n, ∀ᵐ x ∂volume.restrict Ω, 0 ≤ ξ n x)
    (hξ_mass : ∀ n, ∫ x in Ω, ξ n x = μ)
    (hμ : 0 < μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      let ρ := fun k ↦ ξ (φ k)
      (∃ y : ℕ → EuclideanSpace ℝ (Fin d), (∀ k, y k ∈ Ω) ∧ ∀ ε > 0, ∃ R > 0, ∀ k,
        ∫ x in Ω ∩ (Metric.ball (y k) R)ᶜ, ρ k x ≤ ε ∧
        μ - ε ≤ ∫ x in Ω ∩ Metric.ball (y k) R, ρ k x) ∨
      (∀ R > 0,
        Tendsto (fun k ↦ sSup ((fun y ↦ ∫ x in Ω ∩ Metric.ball y R, ρ k x) '' Ω))
          atTop (𝓝 0)) ∨
      (∃ α ∈ Set.Ioo 0 μ, ∀ ε > 0, ∃ N : ℕ, ∃ R₁ : ℝ, ∃ R₂ : ℕ → ℝ,
        ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
          (∀ k, y k ∈ Ω) ∧ 0 < R₁ ∧ Tendsto R₂ atTop atTop ∧ (∀ k ≥ N, R₁ < R₂ k) ∧
          ∀ k ≥ N,
            let ρ₁ := (Ω ∩ Metric.ball (y k) R₁).indicator (ρ k)
            let ρ₂ := (Ω ∩ (Metric.ball (y k) (R₂ k))ᶜ).indicator (ρ k)
            Function.support ρ₁ ⊆ Ω ∧ Function.support ρ₂ ⊆ Ω ∧
              |(∫ x in Ω, ρ₁ x) - α| < ε ∧ |(∫ x in Ω, ρ₂ x) - (μ - α)| < ε ∧
              ∫ x in Ω, |ρ k x - ρ₁ x - ρ₂ x| < ε) := by
  have hlim : Tendsto (fun n ↦ ∫ x in Ω, ξ n x) atTop (𝓝 μ) := by simp [hξ_mass]
  obtain ⟨φ, hφ, ⟨y, hyΩ, hy⟩ | hvan | hdich⟩ :=
    lions_concentration_compactness_on hΩ hξ_int hξ_nn hlim hμ
  · refine ⟨φ, hφ, Or.inl ⟨y, hyΩ, fun ε hε ↦ ?_⟩⟩
    obtain ⟨R, hR_pos, hcompl, _⟩ := hy ε hε
    refine ⟨R, hR_pos, fun k ↦ ⟨hcompl k, ?_⟩⟩
    have hadd : (∫ x in Ω ∩ Metric.ball (y k) R, ξ (φ k) x) +
        ∫ x in Ω ∩ (Metric.ball (y k) R)ᶜ, ξ (φ k) x = ∫ x in Ω, ξ (φ k) x := by
      rw [← setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet,
        ← setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet.compl,
        integral_add_compl isOpen_ball.measurableSet ((hξ_int (φ k)).integrable_indicator hΩ),
        integral_indicator hΩ]
    linarith [hξ_mass (φ k), hcompl k]
  · exact ⟨φ, hφ, Or.inr (Or.inl hvan)⟩
  · exact ⟨φ, hφ, Or.inr (Or.inr hdich)⟩

/-- Diagonalized dichotomy extraction on a measurable subset `Ω ⊆ ℝ^d`, preserving `y k ∈ Ω` and
support containment inside `Ω`. -/
theorem exists_dichotomy_subseq_of_dichotomy_on {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {α μ : ℝ}
    (hdich : ∀ ε > 0, ∃ N : ℕ, ∃ R₁ : ℝ, ∃ R₂ : ℕ → ℝ,
      ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ k, y k ∈ Ω) ∧ 0 < R₁ ∧ Tendsto R₂ atTop atTop ∧ (∀ k ≥ N, R₁ < R₂ k) ∧
        ∀ k ≥ N,
          let ρ₁ := (Ω ∩ Metric.ball (y k) R₁).indicator (ρ k)
          let ρ₂ := (Ω ∩ (Metric.ball (y k) (R₂ k))ᶜ).indicator (ρ k)
          Function.support ρ₁ ⊆ Ω ∧ Function.support ρ₂ ⊆ Ω ∧
            |(∫ x in Ω, ρ₁ x) - α| < ε ∧ |(∫ x in Ω, ρ₂ x) - (μ - α)| < ε ∧
            ∫ x in Ω, |ρ k x - ρ₁ x - ρ₂ x| < ε) :
    ∃ (ψ : ℕ → ℕ) (R₁ R₂ : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin d)),
      StrictMono ψ ∧ (∀ k, y k ∈ Ω) ∧
      (∀ k, 0 < R₁ k ∧ R₁ k < R₂ k) ∧
      Tendsto (fun k ↦ R₂ k - R₁ k) atTop atTop ∧
      (let ρ₁ := fun k ↦ (Ω ∩ Metric.ball (y k) (R₁ k)).indicator (ρ (ψ k))
       let ρ₂ := fun k ↦ (Ω ∩ (Metric.ball (y k) (R₂ k))ᶜ).indicator (ρ (ψ k))
       let ρ₃ := fun k ↦ Ω.indicator (ρ (ψ k)) - ρ₁ k - ρ₂ k
       (∀ k, Function.support (ρ₁ k) ⊆ Ω ∧ Function.support (ρ₂ k) ⊆ Ω ∧
         Function.support (ρ₃ k) ⊆ Ω) ∧
       (∀ k, ∀ x ∈ Ω, 0 ≤ ρ (ψ k) x →
         0 ≤ ρ₁ k x ∧ 0 ≤ ρ₂ k x ∧ 0 ≤ ρ₃ k x ∧
           ρ₁ k x ≤ ρ (ψ k) x ∧ ρ₂ k x ≤ ρ (ψ k) x ∧ ρ₃ k x ≤ ρ (ψ k) x) ∧
       Tendsto (fun k ↦ ∫ x in Ω, ρ₁ k x) atTop (𝓝 α) ∧
       Tendsto (fun k ↦ ∫ x in Ω, ρ₂ k x) atTop (𝓝 (μ - α)) ∧
       Tendsto (fun k ↦ ∫ x in Ω, |ρ₃ k x|) atTop (𝓝 0) ∧
       Tendsto (fun k ↦ ∫ x in Ω, ρ₃ k x) atTop (𝓝 0)) := by
  choose N r₁ r₂ z hzΩ hr₁_pos hr₂_top hr₁_lt hbd using
    fun k : ℕ ↦ hdich (((k : ℝ) + 1)⁻¹) (by positivity)
  choose M hM using fun k : ℕ ↦
    (tendsto_atTop.mp (hr₂_top k) (r₁ k + (k : ℝ) + 1)).exists_forall_of_atTop
  obtain ⟨ψ, hψ_strict, hψ_ge⟩ := exists_strictMono_ge_pair N M
  let R₁ : ℕ → ℝ := r₁
  let R₂ : ℕ → ℝ := fun k ↦ r₂ k (ψ k)
  let y : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ z k (ψ k)
  have hR_ord : ∀ k, 0 < R₁ k ∧ R₁ k < R₂ k := fun k ↦
    ⟨hr₁_pos k, hr₁_lt k (ψ k) (hψ_ge k).1⟩
  have hdiff_top : Tendsto (fun k ↦ R₂ k - R₁ k) atTop atTop := tendsto_atTop.mpr fun B ↦ by
    obtain ⟨K, hK⟩ := exists_nat_ge B
    filter_upwards [eventually_ge_atTop K] with k hk
    have hgap := hM k (ψ k) (hψ_ge k).2
    have hkK : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
    dsimp [R₁, R₂]; linarith
  have hinv_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine ⟨ψ, R₁, R₂, y, hψ_strict, fun k ↦ hzΩ k (ψ k), hR_ord, hdiff_top, ?_⟩
  intro ρ₁ ρ₂ ρ₃
  have hρ₃_ann : ∀ k x, ρ₃ k x =
      (Ω ∩ (Metric.ball (y k) (R₂ k) \ Metric.ball (y k) (R₁ k))).indicator (ρ (ψ k)) x := by
    intro k x
    by_cases hxΩ : x ∈ Ω
    · have hr₁ : ρ₁ k x = (Metric.ball (y k) (R₁ k)).indicator (ρ (ψ k)) x := by
        by_cases hB : x ∈ Metric.ball (y k) (R₁ k) <;> simp [ρ₁, hxΩ, hB]
      have hr₂ : ρ₂ k x = (Metric.ball (y k) (R₂ k))ᶜ.indicator (ρ (ψ k)) x := by
        by_cases hB : x ∈ Metric.ball (y k) (R₂ k) <;> simp [ρ₂, hxΩ, hB]
      change Ω.indicator (ρ (ψ k)) x - ρ₁ k x - ρ₂ k x = _
      rw [Set.indicator_of_mem hxΩ, hr₁, hr₂,
        indicator_annulus_eq (ρ (ψ k)) (y k) (hR_ord k).2 x]
      by_cases hA : x ∈ Metric.ball (y k) (R₂ k) \ Metric.ball (y k) (R₁ k) <;> simp [hxΩ, hA]
    · simp [ρ₁, ρ₂, ρ₃, hxΩ]
  have hρ₃_int_eq : ∀ k, ∫ x in Ω, |ρ₃ k x| =
      ∫ x in Ω, |ρ (ψ k) x - ρ₁ k x - ρ₂ k x| := fun k ↦
    setIntegral_congr_fun hΩ fun x hxΩ ↦ by
      change |Ω.indicator (ρ (ψ k)) x - ρ₁ k x - ρ₂ k x| = _; rw [Set.indicator_of_mem hxΩ]
  refine ⟨fun k ↦ ⟨Set.support_indicator_subset.trans Set.inter_subset_left,
      Set.support_indicator_subset.trans Set.inter_subset_left, ?_⟩,
    fun k x _ hx ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [funext (hρ₃_ann k)]; exact Set.support_indicator_subset.trans Set.inter_subset_left
  · have hann := hρ₃_ann k x
    exact ⟨Set.indicator_nonneg (fun _ _ ↦ hx) x, Set.indicator_nonneg (fun _ _ ↦ hx) x,
      hann ▸ Set.indicator_nonneg (fun _ _ ↦ hx) x,
      Set.indicator_le_self' (fun _ _ ↦ hx) x, Set.indicator_le_self' (fun _ _ ↦ hx) x,
      hann ▸ Set.indicator_le_self' (fun _ _ ↦ hx) x⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hinv_zero.eventually (eventually_lt_nhds hε)] with k hk
    rw [Real.dist_eq]; exact (hbd k (ψ k) (hψ_ge k).1).2.2.1.trans hk
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hinv_zero.eventually (eventually_lt_nhds hε)] with k hk
    rw [Real.dist_eq]; exact (hbd k (ψ k) (hψ_ge k).1).2.2.2.1.trans hk
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_zero
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun k ↦ (hρ₃_int_eq k).le.trans (hbd k (ψ k) (hψ_ge k).1).2.2.2.2.le)
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hinv_zero.eventually (eventually_lt_nhds hε)] with k hk
    rw [Real.dist_eq, sub_zero]
    exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm (ρ₃ k)).trans_lt
      ((hρ₃_int_eq k).le.trans_lt ((hbd k (ψ k) (hψ_ge k).1).2.2.2.2.trans hk))

/-- Restricted-domain vanishing (`sup_{y ∈ Ω} ∫_{Ω ∩ B_R(y)} ρ k → 0` for all `R > 0`) upgrades
to whole-space vanishing of the zero-extended Lévy concentration function
`levyConcentration (Ω.indicator (ρ k)) R → 0` for every `R > 0`. -/
theorem tendsto_levyConcentration_indicator_of_vanishing_on {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_int : ∀ k, IntegrableOn (ρ k) Ω volume)
    (hρ_nn : ∀ k, ∀ᵐ x ∂volume.restrict Ω, 0 ≤ ρ k x)
    (hvan : ∀ R > 0,
      Tendsto (fun k ↦ sSup ((fun y ↦ ∫ x in Ω ∩ Metric.ball y R, ρ k x) '' Ω))
        atTop (𝓝 0)) :
    ∀ R > 0, Tendsto (fun k ↦ levyConcentration (Ω.indicator (ρ k)) R) atTop (𝓝 0) := by
  by_cases hne : Ω.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    intro R hR
    have h2R : 0 < 2 * R := by positivity
    have hExt_int : ∀ k, Integrable (Ω.indicator (ρ k)) := fun k ↦
      (hρ_int k).integrable_indicator hΩ
    have hExt_nn : ∀ k, ∀ᵐ x, 0 ≤ Ω.indicator (ρ k) x := fun k ↦ by
      filter_upwards [(ae_restrict_iff' hΩ).mp (hρ_nn k)] with x hx
      by_cases hxΩ : x ∈ Ω <;> simp [hxΩ, hx]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hvan (2 * R) h2R)
      (fun k ↦ levyConcentration_nonneg (hExt_int k) (hExt_nn k) R) (fun k ↦ ?_)
    have hbdd : BddAbove ((fun y ↦ ∫ x in Ω ∩ Metric.ball y (2 * R), ρ k x) '' Ω) :=
      ⟨levyConcentration (Ω.indicator (ρ k)) (2 * R), by
        rintro _ ⟨y, -, rfl⟩; dsimp only
        rw [← setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet]
        exact setIntegral_ball_le_levyConcentration (hExt_int k) (hExt_nn k) y (2 * R)⟩
    refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun z ↦ ?_)
    rw [setIntegral_indicator_eq_inter hΩ isOpen_ball.measurableSet]
    by_cases hinter : (Ω ∩ Metric.ball z R).Nonempty
    · obtain ⟨y, hyΩ, hyz⟩ := hinter
      have hsub : Metric.ball z R ⊆ Metric.ball y (2 * R) := fun x hx ↦ by
        rw [Metric.mem_ball] at hx hyz ⊢
        have hd : dist z y < R := by rwa [dist_comm]
        linarith [dist_triangle x z y]
      exact (setIntegral_inter_mono (hρ_int k) (hρ_nn k) hsub).trans (le_csSup hbdd ⟨y, hyΩ, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hinter, setIntegral_empty]
      exact (setIntegral_nonneg_of_ae_restrict
        (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (hρ_nn k))).trans
        (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
    intro R _
    have hzero : (fun k : ℕ ↦ levyConcentration ((∅ : Set (EuclideanSpace ℝ (Fin d))).indicator
        (ρ k)) R) = fun _ ↦ 0 := funext fun k ↦ by
      rw [Set.indicator_empty]; exact levyConcentration_zero R
    rw [hzero]; exact tendsto_const_nhds

end RestrictedDomain

/-! ### 5. Mutual Exclusivity of the Three Regimes and Concrete `L¹(ℝ¹)` Witnesses -/

section ExclusivityAndWitnesses

/-- Tightness and vanishing are mutually exclusive for any sequence `ρ` of integrable
almost-everywhere nonnegative functions with positive target mass `μ > 0`. -/
theorem not_vanishing_of_tight {d : ℕ}
    {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hρ_int : ∀ k, Integrable (ρ k)) (hρ_nn : ∀ k, ∀ᵐ x, 0 ≤ ρ k x) (hμ : 0 < μ)
    (htight : ∃ y : ℕ → EuclideanSpace ℝ (Fin d), ∀ ε > 0, ∃ R > 0,
      (∀ k, ∫ x in (Metric.ball (y k) R)ᶜ, ρ k x ≤ ε) ∧
      (∀ᶠ k in atTop, μ - ε ≤ ∫ x in Metric.ball (y k) R, ρ k x)) :
    ¬ ∀ R > 0, Tendsto (fun k ↦ levyConcentration (ρ k) R) atTop (𝓝 0) := by
  intro hvan
  obtain ⟨y, hy⟩ := htight
  obtain ⟨R, hR_pos, _, hball⟩ := hy (μ / 2) (half_pos hμ)
  obtain ⟨k, hk₁, hk₂⟩ :=
    (hball.and ((hvan R hR_pos).eventually (eventually_lt_nhds (half_pos hμ)))).exists
  linarith [setIntegral_ball_le_levyConcentration (hρ_int k) (hρ_nn k) (y k) R]

/-- Vanishing and dichotomy are mutually exclusive for any sequence `ρ` of integrable
almost-everywhere nonnegative functions. -/
theorem not_dichotomy_of_vanishing {d : ℕ}
    {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hρ_int : ∀ k, Integrable (ρ k)) (hρ_nn : ∀ k, ∀ᵐ x, 0 ≤ ρ k x)
    (hvan : ∀ R > 0, Tendsto (fun k ↦ levyConcentration (ρ k) R) atTop (𝓝 0)) :
    ¬ ∃ α ∈ Set.Ioo 0 μ, ∀ ε > 0, ∃ N : ℕ, ∃ R₁ : ℝ, ∃ R₂ : ℕ → ℝ,
        ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
          0 < R₁ ∧ Tendsto R₂ atTop atTop ∧ (∀ k ≥ N, R₁ < R₂ k) ∧
          ∀ k ≥ N,
            let ρ₁ := (Metric.ball (y k) R₁).indicator (ρ k)
            let ρ₂ := (Metric.ball (y k) (R₂ k))ᶜ.indicator (ρ k)
            |(∫ x, ρ₁ x) - α| < ε ∧ |(∫ x, ρ₂ x) - (μ - α)| < ε ∧
              ∫ x, |ρ k x - ρ₁ x - ρ₂ x| < ε := by
  rintro ⟨α, hα, hdich⟩
  obtain ⟨N, R₁, _, y, hR₁_pos, _, _, hbd⟩ := hdich (α / 2) (half_pos hα.1)
  obtain ⟨k, hkN, hk_lt⟩ := ((eventually_ge_atTop N).and
    ((hvan R₁ hR₁_pos).eventually (eventually_lt_nhds (half_pos hα.1)))).exists
  have hb₁ := (hbd k hkN).1
  rw [integral_indicator isOpen_ball.measurableSet] at hb₁
  linarith [(abs_lt.mp hb₁).1, setIntegral_ball_le_levyConcentration (hρ_int k) (hρ_nn k) (y k) R₁]

/-- Tightness and dichotomy are mutually exclusive for any sequence `ρ` of integrable
almost-everywhere nonnegative functions. -/
theorem not_dichotomy_of_tight {d : ℕ}
    {ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hρ_int : ∀ k, Integrable (ρ k)) (hρ_nn : ∀ k, ∀ᵐ x, 0 ≤ ρ k x)
    (htight : ∃ z : ℕ → EuclideanSpace ℝ (Fin d), ∀ ε > 0, ∃ R > 0,
      (∀ k, ∫ x in (Metric.ball (z k) R)ᶜ, ρ k x ≤ ε) ∧
      (∀ᶠ k in atTop, μ - ε ≤ ∫ x in Metric.ball (z k) R, ρ k x)) :
    ¬ ∃ α ∈ Set.Ioo 0 μ, ∀ ε > 0, ∃ N : ℕ, ∃ R₁ : ℝ, ∃ R₂ : ℕ → ℝ,
        ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
          0 < R₁ ∧ Tendsto R₂ atTop atTop ∧ (∀ k ≥ N, R₁ < R₂ k) ∧
          ∀ k ≥ N,
            let ρ₁ := (Metric.ball (y k) R₁).indicator (ρ k)
            let ρ₂ := (Metric.ball (y k) (R₂ k))ᶜ.indicator (ρ k)
            |(∫ x, ρ₁ x) - α| < ε ∧ |(∫ x, ρ₂ x) - (μ - α)| < ε ∧
              ∫ x, |ρ k x - ρ₁ x - ρ₂ x| < ε := by
  rintro ⟨α, hα, hdich⟩
  obtain ⟨z, hz⟩ := htight
  let ε : ℝ := min α (μ - α) / 4
  have hε_pos : 0 < ε := div_pos (lt_min hα.1 (sub_pos.mpr hα.2)) (by norm_num)
  have hε_α : ε ≤ α / 4 := by dsimp [ε]; linarith [min_le_left α (μ - α)]
  have hε_μα : ε ≤ (μ - α) / 4 := by dsimp [ε]; linarith [min_le_right α (μ - α)]
  obtain ⟨R, _, hcompl, _⟩ := hz ε hε_pos
  obtain ⟨N, R₁, R₂, y, _, hR₂_top, _, hbd⟩ := hdich ε hε_pos
  obtain ⟨k, hkN, hkR⟩ := ((eventually_ge_atTop N).and
    (tendsto_atTop.mp hR₂_top (2 * R + R₁ + 1))).exists
  obtain ⟨hb₁, hb₂, _⟩ := hbd k hkN
  rw [integral_indicator isOpen_ball.measurableSet] at hb₁
  rw [integral_indicator isOpen_ball.measurableSet.compl] at hb₂
  have hinter : (Metric.ball (y k) R₁ ∩ Metric.ball (z k) R).Nonempty := by
    by_contra hemp
    have hle := (setIntegral_mono_set (hρ_int k).integrableOn (ae_restrict_of_ae (hρ_nn k))
      (Eventually.of_forall fun x hx hxz ↦ hemp ⟨x, hx, hxz⟩)).trans (hcompl k)
    linarith [(abs_lt.mp hb₁).1]
  obtain ⟨w, hw₁, hw₂⟩ := hinter
  have hsub : Metric.ball (z k) R ⊆ Metric.ball (y k) (R₂ k) := fun x hx ↦ by
    rw [Metric.mem_ball] at hx hw₁ hw₂ ⊢
    have hw₂' : dist (z k) w < R := by rwa [dist_comm]
    linarith [dist_triangle x (z k) (y k), dist_triangle (z k) w (y k)]
  have hle₂ := (setIntegral_mono_set (hρ_int k).integrableOn (ae_restrict_of_ae (hρ_nn k))
    (Eventually.of_forall (Set.compl_subset_compl.mpr hsub))).trans (hcompl k)
  linarith [(abs_lt.mp hb₂).1]

private lemma volume_ball_fin_one (y : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball y r) = ENNReal.ofReal (2 * r) := by
  have hodd := InnerProductSpace.volume_ball_of_dim_odd
    (E := EuclideanSpace ℝ (Fin 1)) (k := 0) (by simp) y r
  rw [finrank_euclideanSpace_fin] at hodd
  norm_num at hodd
  rw [hodd, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul hr, mul_comm]

private lemma integrable_indicator_ball_one_fin_one (y : EuclideanSpace ℝ (Fin 1))
    {r : ℝ} (hr : 0 ≤ r) :
    Integrable ((Metric.ball y r).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ)) := by
  have hfin : volume (Metric.ball y r) < ⊤ := by
    rw [volume_ball_fin_one y hr]; exact ENNReal.ofReal_lt_top
  exact (integrableOn_const (hs := hfin.ne) (C := (1 : ℝ))).integrable_indicator
    isOpen_ball.measurableSet

private lemma integral_indicator_ball_one_fin_one (y : EuclideanSpace ℝ (Fin 1))
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ x, (Metric.ball y r).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ) x) = 2 * r := by
  change (∫ x, (Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) x) = 2 * r
  rw [integral_indicator isOpen_ball.measurableSet, setIntegral_const, measureReal_def,
    volume_ball_fin_one y hr, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]

/-- Canonical tightness witness on `ℝ¹`: the stationary unit-ball indicator `1_{B_1(0)}`. -/
def lionsTightWitness (_ : ℕ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  (Metric.ball 0 1).indicator 1

/-- Definitional unfolding of `MeasureTheory.lionsTightWitness`. -/
theorem lionsTightWitness_def (n : ℕ) :
    lionsTightWitness n = (Metric.ball 0 1).indicator 1 := by
  rfl

@[simp, grind =]
theorem lionsTightWitness_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    lionsTightWitness n x = (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator 1 x := by
  rfl

/-- Every term of `lionsTightWitness` is integrable, nonnegative, and has integral `2`, and every
subsequence satisfies the tightness alternative while excluding vanishing. -/
theorem lionsTightWitness_tight :
    (∀ n, Integrable (lionsTightWitness n)) ∧
    (∀ n x, 0 ≤ lionsTightWitness n x) ∧
    (∀ n, ∫ x, lionsTightWitness n x = 2) ∧
    (∃ y : ℕ → EuclideanSpace ℝ (Fin 1), ∀ ε > 0, ∃ R > 0, ∀ k,
      ∫ x in (Metric.ball (y k) R)ᶜ, lionsTightWitness k x ≤ ε ∧
      2 - ε ≤ ∫ x in Metric.ball (y k) R, lionsTightWitness k x) ∧
    (∀ φ : ℕ → ℕ, ¬ ∀ R > 0,
      Tendsto (fun k ↦ levyConcentration (lionsTightWitness (φ k)) R) atTop (𝓝 0)) := by
  have hint : ∀ n, Integrable (lionsTightWitness n) := fun _ ↦
    integrable_indicator_ball_one_fin_one 0 zero_le_one
  have hnn : ∀ n x, 0 ≤ lionsTightWitness n x := fun _ x ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hmass : ∀ n, ∫ x, lionsTightWitness n x = 2 := fun n ↦ by
    rw [lionsTightWitness_def, integral_indicator_ball_one_fin_one 0 zero_le_one, mul_one]
  have htight_all : ∃ y : ℕ → EuclideanSpace ℝ (Fin 1), ∀ ε > 0, ∃ R > 0, ∀ k,
      ∫ x in (Metric.ball (y k) R)ᶜ, lionsTightWitness k x ≤ ε ∧
      2 - ε ≤ ∫ x in Metric.ball (y k) R, lionsTightWitness k x := by
    refine ⟨fun _ ↦ 0, fun ε hε ↦ ⟨1, zero_lt_one, fun k ↦ ?_⟩⟩
    have hc : ∫ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ, lionsTightWitness k x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [lionsTightWitness_apply]; exact Set.indicator_of_notMem hx 1
    have hadd := integral_add_compl isOpen_ball.measurableSet (hint k)
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
    exact ⟨hc ▸ hε.le, by linarith [hmass k, hc]⟩
  refine ⟨hint, hnn, hmass, htight_all, fun φ ↦ ?_⟩
  refine not_vanishing_of_tight (μ := 2) (fun k ↦ hint (φ k))
    (fun k ↦ Eventually.of_forall (hnn (φ k))) zero_lt_two ?_
  obtain ⟨y, hy⟩ := htight_all
  refine ⟨fun k ↦ y (φ k), fun ε hε ↦ ?_⟩
  obtain ⟨R, hR, hRk⟩ := hy ε hε
  exact ⟨R, hR, fun k ↦ (hRk (φ k)).1, Eventually.of_forall fun k ↦ (hRk (φ k)).2⟩

/-- Canonical vanishing witness on `ℝ¹`: the spreading constant-mass density
`(n + 1)⁻¹ • 1_{B_{n+1}(0)}`. -/
def lionsVanishingWitness (n : ℕ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  ((n : ℝ) + 1)⁻¹ • (Metric.ball 0 ((n : ℝ) + 1)).indicator 1

/-- Definitional unfolding of `MeasureTheory.lionsVanishingWitness`. -/
theorem lionsVanishingWitness_def (n : ℕ) :
    lionsVanishingWitness n =
      ((n : ℝ) + 1)⁻¹ • (Metric.ball 0 ((n : ℝ) + 1)).indicator 1 := by
  rfl

@[simp, grind =]
theorem lionsVanishingWitness_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    lionsVanishingWitness n x =
      ((n : ℝ) + 1)⁻¹ *
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ((n : ℝ) + 1)).indicator 1 x := by
  rfl

/-- Every term of `lionsVanishingWitness` is integrable, nonnegative, and has integral `2`, and the
sequence (hence every strictly increasing subsequence) satisfies the vanishing alternative while
excluding tightness. -/
theorem lionsVanishingWitness_vanishing :
    (∀ n, Integrable (lionsVanishingWitness n)) ∧
    (∀ n x, 0 ≤ lionsVanishingWitness n x) ∧
    (∀ n, ∫ x, lionsVanishingWitness n x = 2) ∧
    (∀ R > 0, Tendsto (fun n ↦ levyConcentration (lionsVanishingWitness n) R) atTop (𝓝 0)) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ →
      ¬ ∃ y : ℕ → EuclideanSpace ℝ (Fin 1), ∀ ε > 0, ∃ R > 0,
        (∀ k, ∫ x in (Metric.ball (y k) R)ᶜ, lionsVanishingWitness (φ k) x ≤ ε) ∧
        (∀ᶠ k in atTop, 2 - ε ≤ ∫ x in Metric.ball (y k) R, lionsVanishingWitness (φ k) x)) := by
  have hint : ∀ n, Integrable (lionsVanishingWitness n) := fun n ↦ by
    rw [lionsVanishingWitness_def]
    exact (integrable_indicator_ball_one_fin_one 0 (by positivity)).smul (((n : ℝ) + 1)⁻¹)
  have hnn : ∀ n x, 0 ≤ lionsVanishingWitness n x := fun n x ↦ by
    rw [lionsVanishingWitness_apply]
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hmass : ∀ n, ∫ x, lionsVanishingWitness n x = 2 := fun n ↦ by
    rw [lionsVanishingWitness_def]
    simp_rw [Pi.smul_apply]
    rw [integral_smul, integral_indicator_ball_one_fin_one 0 (by positivity), smul_eq_mul]
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
  have hvan : ∀ R > 0,
      Tendsto (fun n ↦ levyConcentration (lionsVanishingWitness n) R) atTop (𝓝 0) := by
    intro R hR
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (2 * R)) atTop (𝓝 0) := by
      simpa [zero_mul] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).mul
          (tendsto_const_nhds (x := 2 * R))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun n ↦ levyConcentration_nonneg (hint n) (Eventually.of_forall (hnn n)) R) (fun n ↦ ?_)
    refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun y ↦ ?_)
    rw [← integral_indicator isOpen_ball.measurableSet]
    have hpt : ∀ x, (Metric.ball y R).indicator (lionsVanishingWitness n) x ≤
        (((n : ℝ) + 1)⁻¹ • (Metric.ball y R).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ)) x := by
      intro x
      by_cases hx : x ∈ Metric.ball y R
      · rw [Set.indicator_of_mem hx, Pi.smul_apply, Set.indicator_of_mem hx, Pi.one_apply,
          smul_eq_mul, mul_one, lionsVanishingWitness_apply]
        exact mul_le_of_le_one_right (by positivity)
          (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)
      · simp [hx]
    have hub : (∫ x, (((n : ℝ) + 1)⁻¹ •
        (Metric.ball y R).indicator (1 : EuclideanSpace ℝ (Fin 1) → ℝ)) x) =
        ((n : ℝ) + 1)⁻¹ * (2 * R) := by
      simp_rw [Pi.smul_apply]
      rw [integral_smul, integral_indicator_ball_one_fin_one y hR.le, smul_eq_mul]
    exact (integral_mono ((hint n).indicator isOpen_ball.measurableSet)
      ((integrable_indicator_ball_one_fin_one y hR.le).smul _) hpt).trans_eq hub
  refine ⟨hint, hnn, hmass, hvan, fun φ hφ htight ↦ ?_⟩
  exact not_vanishing_of_tight (μ := 2) (fun k ↦ hint (φ k))
    (fun k ↦ Eventually.of_forall (hnn (φ k))) zero_lt_two htight
    (fun R hR ↦ (hvan R hR).comp hφ.tendsto_atTop)

/-- Canonical dichotomy witness on `ℝ¹`: two unit-ball bumps `1_{B_1(0)} + 1_{B_1((n + 10) e₀)}`
separating to infinity. -/
def lionsDichotomyWitness (n : ℕ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  (Metric.ball 0 1).indicator 1 +
    (Metric.ball (((n : ℝ) + 10) • EuclideanSpace.single 0 1) 1).indicator 1

/-- Definitional unfolding of `MeasureTheory.lionsDichotomyWitness`. -/
theorem lionsDichotomyWitness_def (n : ℕ) :
    lionsDichotomyWitness n =
      (Metric.ball 0 1).indicator 1 +
        (Metric.ball (((n : ℝ) + 10) • EuclideanSpace.single 0 1) 1).indicator 1 := by
  rfl

theorem lionsDichotomyWitness_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    lionsDichotomyWitness n x =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator 1 x +
        (Metric.ball (((n : ℝ) + 10) • EuclideanSpace.single 0 1) 1).indicator 1 x := by
  rfl

/-- Every term of `lionsDichotomyWitness` is integrable, nonnegative, and has integral `4`, and the
sequence exhibits genuine dichotomy with `μ = 4` and `α = 2 ∈ (0, 4)` while excluding both
tightness and vanishing along every strictly increasing subsequence. -/
theorem lionsDichotomyWitness_dichotomy :
    (∀ n, Integrable (lionsDichotomyWitness n)) ∧
    (∀ n x, 0 ≤ lionsDichotomyWitness n x) ∧
    (∀ n, ∫ x, lionsDichotomyWitness n x = 4) ∧
    (∃ α ∈ Set.Ioo (0 : ℝ) 4, ∀ ε > 0, ∃ N : ℕ, ∃ R₁ : ℝ, ∃ R₂ : ℕ → ℝ,
      ∃ y : ℕ → EuclideanSpace ℝ (Fin 1),
        0 < R₁ ∧ Tendsto R₂ atTop atTop ∧ (∀ k ≥ N, R₁ < R₂ k) ∧
        ∀ k ≥ N,
          let ρ₁ := (Metric.ball (y k) R₁).indicator (lionsDichotomyWitness k)
          let ρ₂ := (Metric.ball (y k) (R₂ k))ᶜ.indicator (lionsDichotomyWitness k)
          |(∫ x, ρ₁ x) - α| < ε ∧ |(∫ x, ρ₂ x) - (4 - α)| < ε ∧
            ∫ x, |lionsDichotomyWitness k x - ρ₁ x - ρ₂ x| < ε) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ →
      (¬ ∃ y : ℕ → EuclideanSpace ℝ (Fin 1), ∀ ε > 0, ∃ R > 0,
        (∀ k, ∫ x in (Metric.ball (y k) R)ᶜ, lionsDichotomyWitness (φ k) x ≤ ε) ∧
        (∀ᶠ k in atTop, 4 - ε ≤ ∫ x in Metric.ball (y k) R, lionsDichotomyWitness (φ k) x)) ∧
      (¬ ∀ R > 0,
        Tendsto (fun k ↦ levyConcentration (lionsDichotomyWitness (φ k)) R) atTop (𝓝 0))) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let c : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ ((n : ℝ) + 10) • e₀
  have hc_dist : ∀ n, dist (c n) 0 = (n : ℝ) + 10 := fun n ↦ by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hint : ∀ n, Integrable (lionsDichotomyWitness n) := fun n ↦ by
    rw [lionsDichotomyWitness_def]
    exact (integrable_indicator_ball_one_fin_one 0 zero_le_one).add
      (integrable_indicator_ball_one_fin_one (c n) zero_le_one)
  have hnn : ∀ n x, 0 ≤ lionsDichotomyWitness n x := fun n x ↦ by
    rw [lionsDichotomyWitness_apply]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hmass : ∀ n, ∫ x, lionsDichotomyWitness n x = 4 := fun n ↦ by
    rw [lionsDichotomyWitness_def]
    simp_rw [Pi.add_apply]
    rw [integral_add (integrable_indicator_ball_one_fin_one 0 zero_le_one)
        (integrable_indicator_ball_one_fin_one (c n) zero_le_one),
      integral_indicator_ball_one_fin_one 0 zero_le_one,
      integral_indicator_ball_one_fin_one (c n) zero_le_one]
    norm_num
  have hdich_sub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ α ∈ Set.Ioo (0 : ℝ) 4, ∀ ε > 0, ∃ N : ℕ, ∃ R₁ : ℝ, ∃ R₂ : ℕ → ℝ,
        ∃ y : ℕ → EuclideanSpace ℝ (Fin 1),
          0 < R₁ ∧ Tendsto R₂ atTop atTop ∧ (∀ k ≥ N, R₁ < R₂ k) ∧
          ∀ k ≥ N,
            let ρ₁ := (Metric.ball (y k) R₁).indicator (lionsDichotomyWitness (φ k))
            let ρ₂ := (Metric.ball (y k) (R₂ k))ᶜ.indicator (lionsDichotomyWitness (φ k))
            |(∫ x, ρ₁ x) - α| < ε ∧ |(∫ x, ρ₂ x) - (4 - α)| < ε ∧
              ∫ x, |lionsDichotomyWitness (φ k) x - ρ₁ x - ρ₂ x| < ε := by
    intro φ hφ
    refine ⟨2, ⟨by norm_num, by norm_num⟩, fun ε hε ↦ ?_⟩
    let R₂ : ℕ → ℝ := fun k ↦ (φ k : ℝ) + 5
    have hR₂_top : Tendsto R₂ atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add
        (tendsto_const_nhds (x := (5 : ℝ)))
    have hR_lt : ∀ k ≥ 0, (1 : ℝ) < R₂ k := fun k _ ↦ by
      have hk : (0 : ℝ) ≤ φ k := Nat.cast_nonneg _; dsimp [R₂]; linarith
    refine ⟨0, 1, R₂, fun _ ↦ 0, zero_lt_one, hR₂_top, hR_lt, fun k _ ↦ ?_⟩
    have hsep : ∀ x ∈ Metric.ball (c (φ k)) 1, R₂ k < dist x 0 := fun x hx ↦ by
      have hxc : dist (c (φ k)) x < 1 := by rw [dist_comm]; exact Metric.mem_ball.mp hx
      have htri := dist_triangle (c (φ k)) x 0
      have hcd := hc_dist (φ k)
      dsimp [R₂]; linarith
    intro ρ₁ ρ₂
    have hdisj : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        x ∉ Metric.ball (c (φ k)) 1 := fun x hx₀ hxc ↦ by
      have hs := hsep x hxc
      have hx₀' := Metric.mem_ball.mp hx₀
      have hk : (0 : ℝ) ≤ φ k := Nat.cast_nonneg _
      dsimp [R₂] at hs; linarith
    have hρ₁_eq : ρ₁ = (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1).indicator 1 := by
      ext x; dsimp only [ρ₁]
      by_cases hx₀ : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1
      · rw [Set.indicator_of_mem hx₀, Set.indicator_of_mem hx₀, lionsDichotomyWitness_apply,
          Set.indicator_of_mem hx₀, Set.indicator_of_notMem (hdisj x hx₀), add_zero]
      · rw [Set.indicator_of_notMem hx₀, Set.indicator_of_notMem hx₀]
    have hρ₂_eq : ρ₂ = (Metric.ball (c (φ k)) 1).indicator 1 := by
      ext x; dsimp only [ρ₂]
      by_cases hxc : x ∈ Metric.ball (c (φ k)) 1
      · have hxR₂ : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (R₂ k))ᶜ :=
          Metric.mem_ball.not.mpr (not_lt.mpr (hsep x hxc).le)
        have hx₀ : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun hx₀ ↦ hdisj x hx₀ hxc
        rw [Set.indicator_of_mem hxR₂, Set.indicator_of_mem hxc, lionsDichotomyWitness_apply,
          Set.indicator_of_notMem hx₀, Set.indicator_of_mem hxc, zero_add]
      · by_cases hxR₂ : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (R₂ k))ᶜ
        · have hx₀ : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun hx₀ ↦ by
            have hx₀' := Metric.mem_ball.mp hx₀
            have hxR₂' : R₂ k ≤ dist x 0 := not_lt.mp (Metric.mem_ball.not.mp hxR₂)
            have hk : (0 : ℝ) ≤ φ k := Nat.cast_nonneg _
            dsimp [R₂] at hxR₂'; linarith
          rw [Set.indicator_of_mem hxR₂, Set.indicator_of_notMem hxc, lionsDichotomyWitness_apply,
            Set.indicator_of_notMem hx₀, Set.indicator_of_notMem hxc, add_zero]
        · rw [Set.indicator_of_notMem hxR₂, Set.indicator_of_notMem hxc]
    have hrem : (fun x ↦ |lionsDichotomyWitness (φ k) x - ρ₁ x - ρ₂ x|) = fun _ ↦ 0 := by
      ext x
      rw [hρ₁_eq, hρ₂_eq, lionsDichotomyWitness_apply]
      change |(Metric.ball 0 1).indicator 1 x + (Metric.ball (c (φ k)) 1).indicator 1 x -
        (Metric.ball 0 1).indicator 1 x - (Metric.ball (c (φ k)) 1).indicator 1 x| = 0
      ring_nf; exact abs_zero
    have hint₁ : ∫ x, ρ₁ x = 2 := by
      rw [hρ₁_eq, integral_indicator_ball_one_fin_one 0 zero_le_one]; ring
    have hint₂ : ∫ x, ρ₂ x = 2 := by
      rw [hρ₂_eq, integral_indicator_ball_one_fin_one (c (φ k)) zero_le_one]; ring
    exact ⟨by rw [hint₁]; simpa using hε, by rw [hint₂]; norm_num; exact hε,
      by rw [hrem, integral_zero]; exact hε⟩
  refine ⟨hint, hnn, hmass, hdich_sub id strictMono_id, fun φ hφ ↦ ⟨?_, ?_⟩⟩
  · exact fun htight ↦ not_dichotomy_of_tight (μ := 4) (fun k ↦ hint (φ k))
      (fun k ↦ Eventually.of_forall (hnn (φ k))) htight (hdich_sub φ hφ)
  · exact fun hvan ↦ not_dichotomy_of_vanishing (μ := 4) (fun k ↦ hint (φ k))
      (fun k ↦ Eventually.of_forall (hnn (φ k))) hvan (hdich_sub φ hφ)

end ExclusivityAndWitnesses

end MeasureTheory
