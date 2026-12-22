/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Topology.EMetricSpace.CurveLength

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.MeasureTheory.Function.AreaFormula.Curve

/-!
# Arc-Length Hausdorff Measure Formula for Lipschitz and $C^1$ Curves

This module bridges the compact-interval Banach indicatrix theorem
(`ContinuousOn.eVariationOn_eq_euclideanHausdorffMeasure_image`) and the one-dimensional Lipschitz
curve area formula (`LipschitzOnWith.lintegral_enorm_deriv_mul_eq_lintegral_tsum`) to exact
one-dimensional Hausdorff measure arc-length identities for injective Lipschitz and $C^1$ curves on
bounded intervals, unbounded intervals, and arbitrary open subsets of $\mathbb{R}$, together with
complex-analytic specializations and concrete curve benchmarks. All results are proved
unconditionally under standard Lean axioms.

## Main results

* `MeasureTheory.lipschitzOnWith_hausdorffMeasure_one_image_Icc`,
  `MeasureTheory.lipschitzOnWith_hausdorffMeasure_one_image_Ioo`,
  `MeasureTheory.lipschitzOnWith_eVariationOn_Icc`: arc-length Hausdorff measure and total
  variation identities for a curve Lipschitz on $[a, b]$ and injective on $(a, b)$.
* `MeasureTheory.hausdorffMeasure_one_image_Ioo`,
  `MeasureTheory.hausdorffMeasure_one_image_Icc_of_differentiableOn_Ioo`,
  `MeasureTheory.eVariationOn_Icc_eq_lintegral_enorm_deriv`: arc-length formula on bounded open
  and closed intervals for $C^1$ curves injective on $(a, b)$.
* `MeasureTheory.hausdorffMeasure_one_image_Ioi`,
  `MeasureTheory.hausdorffMeasure_one_image_Iio`,
  `MeasureTheory.hausdorffMeasure_one_image_univ`,
  `MeasureTheory.hausdorffMeasure_one_range`: arc-length formula on unbounded open intervals and
  all of $\mathbb{R}$.
* `MeasureTheory.isOpen_isConnected_real_eq_interval`,
  `MeasureTheory.hausdorffMeasure_one_image_of_isOpen`,
  `MeasureTheory.euclideanHausdorffMeasure_one_image_of_isOpen`: classification of nonempty open
  connected subsets of $\mathbb{R}$ and the arc-length formula over arbitrary open domains
  $E \subseteq \mathbb{R}$.
* `Complex.hausdorffMeasure_one_image_affine_of_isOpen`,
  `Complex.hausdorffMeasure_one_image_ofReal_of_isOpen`,
  `Complex.hausdorffMeasure_one_image_ofReal_of_differentiableOn`,
  `Complex.hausdorffMeasure_one_image_I_mul_Ioi`: complex-analytic specializations along real
  open subsets, affine lines, and the positive imaginary axis.
* `MeasureTheory.hausdorffMeasure_one_image_circleMap_Ioo`,
  `MeasureTheory.hausdorffMeasure_one_image_circleMap_unit`,
  `MeasureTheory.hausdorffMeasure_one_image_parabola_Ioo`,
  `MeasureTheory.hausdorffMeasure_one_image_ofReal_two_intervals`,
  `MeasureTheory.hausdorffMeasure_one_image_I_mul_Ioi_cayleyInv`: concrete arc-length benchmarks
  on circles, parabolic arcs, disconnected open unions, and the upper half-plane Möbius inversion.

## References

* L. Ambrosio and P. Tilli, *Topics on Analysis in Metric Spaces*, Oxford University Press, 2003,
  `doi:10.1093/oso/9780198529385.001.0001`.
* H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin–Heidelberg, 1996,
  `doi:10.1007/978-3-642-62010-2`.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press,
  Boca Raton, FL, 2025, `doi:10.1201/9781003583004`.
* Paata Ivanisvili, *The Hayman--Wu constant is $π^2$*, arXiv:2608.12844 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Function NNReal Real Topology

namespace MeasureTheory

private lemma hausdorffMeasure_one_image_Ioo_eq_Icc {V : Type*} [EMetricSpace V]
    [MeasurableSpace V] [BorelSpace V] (γ : ℝ → V) (a b : ℝ) :
    μH[1] (γ '' Ioo a b) = μH[1] (γ '' Icc a b) := by
  have := Measure.nullSingletonClass_hausdorff V zero_lt_one
  have hnull : μH[1] ({γ a, γ b} : Set V) = 0 :=
    (toFinite {γ a, γ b}).measure_zero μH[1]
  refine le_antisymm (measure_mono (image_mono Ioo_subset_Icc_self)) ?_
  have hsub : γ '' Icc a b ⊆ γ '' Ioo a b ∪ {γ a, γ b} := by
    rintro y ⟨t, ht, rfl⟩
    rcases lt_or_eq_of_le ht.1 with hat | rfl
    · rcases lt_or_eq_of_le ht.2 with htb | rfl
      · exact Or.inl ⟨t, ⟨hat, htb⟩, rfl⟩
      · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  calc
    μH[1] (γ '' Icc a b) ≤ μH[1] (γ '' Ioo a b ∪ {γ a, γ b}) := measure_mono hsub
    _ ≤ μH[1] (γ '' Ioo a b) + μH[1] ({γ a, γ b} : Set V) := measure_union_le _ _
    _ = μH[1] (γ '' Ioo a b) := by rw [hnull, add_zero]

section CompactInterval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : ℝ≥0} {γ : ℝ → V} {a b : ℝ}

/-- For a curve $\gamma : \mathbb{R} \to V$ into a finite-dimensional real inner product space
that is Lipschitz on $[a, b]$ and injective on $(a, b)$, the one-dimensional Hausdorff measure of
$\gamma([a, b])$ equals $\int_{[a, b]} \|\gamma'(t)\|\,dt$. -/
theorem lipschitzOnWith_hausdorffMeasure_one_image_Icc
    (hγ : LipschitzOnWith K γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) :
    μH[1] (γ '' Icc a b) = ∫⁻ t in Icc a b, ‖deriv γ t‖ₑ := by
  -- Step 1: Apply the weighted Lipschitz curve area formula with constant weight `1`.
  have harea := hγ.lintegral_enorm_deriv_mul_eq_lintegral_tsum
    (g := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp only [mul_one] at harea
  rw [Measure.euclideanHausdorffMeasure_one] at harea
  -- Step 2: Away from the null endpoint set `{γ a, γ b}`, fiber cardinality equals the indicator.
  have := Measure.nullSingletonClass_hausdorff V zero_lt_one
  have hnull : μH[1] ({γ a, γ b} : Set V) = 0 :=
    (toFinite {γ a, γ b}).measure_zero μH[1]
  have hae : (fun y : V ↦ ∑' _ : ↥(Icc a b ∩ γ ⁻¹' {y}), (1 : ℝ≥0∞)) =ᵐ[μH[1]]
      (γ '' Icc a b).indicator 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
    by_cases hyI : y ∈ γ '' Icc a b
    · obtain ⟨t₀, ht₀, hyt₀⟩ := hyI
      have hsub_Ioo : ∀ t ∈ Icc a b ∩ γ ⁻¹' {y}, t ∈ Ioo a b := fun t ht ↦ by
        refine ⟨ht.1.1.lt_of_ne ?_, ht.1.2.lt_of_ne ?_⟩ <;> rintro rfl
        · exact hy (Or.inl ht.2.symm)
        · exact hy (Or.inr ht.2.symm)
      have ht₀_mem : t₀ ∈ Icc a b ∩ γ ⁻¹' {y} := ⟨ht₀, hyt₀⟩
      have huniq : ∀ t ∈ Icc a b ∩ γ ⁻¹' {y}, t = t₀ := fun t ht ↦
        hinj (hsub_Ioo t ht) (hsub_Ioo t₀ ht₀_mem) (ht.2.trans ht₀_mem.2.symm)
      rw [tsum_eq_single (⟨t₀, ht₀_mem⟩ : ↥(Icc a b ∩ γ ⁻¹' {y}))
          (fun t ht ↦ absurd (Subtype.ext (huniq t.val t.property)) ht),
        indicator_of_mem (⟨t₀, ht₀, hyt₀⟩ : y ∈ γ '' Icc a b), Pi.one_apply]
    · have : IsEmpty ↥(Icc a b ∩ γ ⁻¹' {y}) := ⟨fun t ↦ hyI ⟨t.val, t.property.1, t.property.2⟩⟩
      rw [tsum_empty, indicator_of_notMem hyI]
  -- Step 3: Integrate the indicator of the compact (hence measurable) image `γ '' Icc a b`.
  have hmeas : MeasurableSet (γ '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isClosed.measurableSet
  calc
    μH[1] (γ '' Icc a b) = ∫⁻ y, (γ '' Icc a b).indicator 1 y ∂μH[1] :=
      (lintegral_indicator_one hmeas).symm
    _ = ∫⁻ y, ∑' _ : ↥(Icc a b ∩ γ ⁻¹' {y}), (1 : ℝ≥0∞) ∂μH[1] :=
      (lintegral_congr_ae hae).symm
    _ = ∫⁻ t in Icc a b, ‖deriv γ t‖ₑ := harea.symm

/-- For a curve $\gamma : \mathbb{R} \to V$ that is Lipschitz on $[a, b]$ and injective on $(a, b)$,
the one-dimensional Hausdorff measure of $\gamma((a, b))$ equals $\int_{(a, b)} \|\gamma'(t)\|\,dt$.
-/
theorem lipschitzOnWith_hausdorffMeasure_one_image_Ioo
    (hγ : LipschitzOnWith K γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) :
    μH[1] (γ '' Ioo a b) = ∫⁻ t in Ioo a b, ‖deriv γ t‖ₑ := by
  rw [hausdorffMeasure_one_image_Ioo_eq_Icc,
    lipschitzOnWith_hausdorffMeasure_one_image_Icc hγ hinj]
  exact (setLIntegral_congr Ioo_ae_eq_Icc).symm

/-- For a curve $\gamma : \mathbb{R} \to V$ into a finite-dimensional real inner product space
that is Lipschitz on $[a, b]$ and injective on $(a, b)$, its total variation on $[a, b]$ equals
$\int_{[a, b]} \|\gamma'(t)\|\,dt$. -/
theorem lipschitzOnWith_eVariationOn_Icc
    (hγ : LipschitzOnWith K γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) :
    eVariationOn γ (Icc a b) = ∫⁻ t in Icc a b, ‖deriv γ t‖ₑ := by
  rw [hγ.continuousOn.eVariationOn_eq_euclideanHausdorffMeasure_image hinj,
    Measure.euclideanHausdorffMeasure_one]
  exact lipschitzOnWith_hausdorffMeasure_one_image_Icc hγ hinj

end CompactInterval

section OpenIntervals

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {γ : ℝ → V}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma lipschitzOnWith_Icc_of_isOpen {E : Set ℝ} (hE : IsOpen E)
    (hγ : DifferentiableOn ℝ γ E) (hγ' : ContinuousOn (deriv γ) E) {c d : ℝ}
    (hsub : Icc c d ⊆ E) :
    ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc c d) := by
  rcases lt_or_ge d c with hdc | hcd
  · refine ⟨0, ?_⟩
    simp [Icc_eq_empty_of_lt hdc]
  · obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hcd)
      (continuous_nnNorm.comp_continuousOn (hγ'.mono hsub))
    refine ⟨‖deriv γ t₀‖₊, (convex_Icc c d).lipschitzOnWith_of_nnNorm_deriv_le ?_ ?_⟩
    · exact fun t ht ↦ hγ.differentiableAt (hE.mem_nhds (hsub ht))
    · exact fun t ht ↦ hmax ht

private lemma hausdorffMeasure_one_image_iUnion_Icc_of_isOpen {E : Set ℝ} (hE : IsOpen E)
    (hγ : DifferentiableOn ℝ γ E) (hγ' : ContinuousOn (deriv γ) E) (hinj : InjOn γ E)
    {c d : ℕ → ℝ} (hmono : Monotone fun n ↦ Icc (c n) (d n)) (hsub : ∀ n, Icc (c n) (d n) ⊆ E) :
    μH[1] (γ '' ⋃ n, Icc (c n) (d n)) = ∫⁻ t in ⋃ n, Icc (c n) (d n), ‖deriv γ t‖ₑ := by
  have heq_n (n : ℕ) : μH[1] (γ '' Icc (c n) (d n)) = ∫⁻ t in Icc (c n) (d n), ‖deriv γ t‖ₑ := by
    obtain ⟨K, hlip⟩ := lipschitzOnWith_Icc_of_isOpen hE hγ hγ' (hsub n)
    exact lipschitzOnWith_hausdorffMeasure_one_image_Icc hlip
      (hinj.mono (Ioo_subset_Icc_self.trans (hsub n)))
  have himg_mono : Monotone fun n ↦ γ '' Icc (c n) (d n) := fun _ _ h ↦ image_mono (hmono h)
  rw [image_iUnion, himg_mono.measure_iUnion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  simp_rw [heq_n]

/-- For a curve $\gamma : \mathbb{R} \to V$ that is $C^1$ and injective on a bounded open
interval $(a, b)$, the one-dimensional Hausdorff measure of $\gamma((a, b))$ equals
$\int_{(a, b)} \|\gamma'(t)\|\,dt$. -/
theorem hausdorffMeasure_one_image_Ioo {a b : ℝ}
    (hγ : DifferentiableOn ℝ γ (Ioo a b)) (hγ' : ContinuousOn (deriv γ) (Ioo a b))
    (hinj : InjOn γ (Ioo a b)) :
    μH[1] (γ '' Ioo a b) = ∫⁻ t in Ioo a b, ‖deriv γ t‖ₑ := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.mpr hba)]
  let c : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 3)
  let d : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 3)
  have hsub (n : ℕ) : Icc (c n) (d n) ⊆ Ioo a b := by
    intro t ht
    have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hdiv : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (sub_pos.mpr hab) hn
    exact ⟨lt_of_lt_of_le (lt_add_of_pos_right a hdiv) ht.1,
      lt_of_le_of_lt ht.2 (sub_lt_self b hdiv)⟩
  have hmono : Monotone fun n ↦ Icc (c n) (d n) := by
    intro m n hmn
    have hm : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have hle : (m : ℝ) + 3 ≤ (n : ℝ) + 3 := by gcongr
    have hdiv : (b - a) / ((n : ℝ) + 3) ≤ (b - a) / ((m : ℝ) + 3) :=
      div_le_div_of_nonneg_left (sub_pos.mpr hab).le hm hle
    exact Icc_subset_Icc (by dsimp [c]; linarith) (by dsimp [d]; linarith)
  have hunion : ⋃ n, Icc (c n) (d n) = Ioo a b := by
    refine Subset.antisymm (iUnion_subset hsub) fun t ht ↦ ?_
    have hmin : 0 < min (t - a) (b - t) := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / min (t - a) (b - t))
    have hdiv : (b - a) / ((n : ℝ) + 3) < min (t - a) (b - t) := by
      rw [div_lt_comm₀ (by positivity) hmin]
      linarith
    exact mem_iUnion.mpr ⟨n,
      ⟨by dsimp [c]; linarith [hdiv.trans_le (min_le_left _ _)],
       by dsimp [d]; linarith [hdiv.trans_le (min_le_right _ _)]⟩⟩
  simpa only [hunion] using
    hausdorffMeasure_one_image_iUnion_Icc_of_isOpen isOpen_Ioo hγ hγ' hinj hmono hsub

/-- On a compact interval $[a, b]$, any curve $\gamma : \mathbb{R} \to V$ that is $C^1$ and
injective on $(a, b)$ satisfies $\mathcal{H}^1(\gamma([a, b])) = \int_{[a, b]} \|\gamma'(t)\|\,dt$,
even without a Lipschitz assumption up to the endpoints. -/
theorem hausdorffMeasure_one_image_Icc_of_differentiableOn_Ioo {a b : ℝ}
    (hγ : DifferentiableOn ℝ γ (Ioo a b)) (hγ' : ContinuousOn (deriv γ) (Ioo a b))
    (hinj : InjOn γ (Ioo a b)) :
    μH[1] (γ '' Icc a b) = ∫⁻ t in Icc a b, ‖deriv γ t‖ₑ := by
  rw [← hausdorffMeasure_one_image_Ioo_eq_Icc,
    hausdorffMeasure_one_image_Ioo hγ hγ' hinj]
  exact setLIntegral_congr Ioo_ae_eq_Icc

/-- A continuous curve $\gamma : \mathbb{R} \to V$ on $[a, b]$ that is $C^1$ and injective on
$(a, b)$ has total variation $\int_{[a, b]} \|\gamma'(t)\|\,dt$, bridging the Banach indicatrix
formula to the arc-length integral without requiring boundedness of $\gamma'$ at the endpoints. -/
theorem eVariationOn_Icc_eq_lintegral_enorm_deriv {a b : ℝ}
    (hcont : ContinuousOn γ (Icc a b)) (hγ : DifferentiableOn ℝ γ (Ioo a b))
    (hγ' : ContinuousOn (deriv γ) (Ioo a b)) (hinj : InjOn γ (Ioo a b)) :
    eVariationOn γ (Icc a b) = ∫⁻ t in Icc a b, ‖deriv γ t‖ₑ := by
  rw [hcont.eVariationOn_eq_euclideanHausdorffMeasure_image hinj,
    Measure.euclideanHausdorffMeasure_one]
  exact hausdorffMeasure_one_image_Icc_of_differentiableOn_Ioo hγ hγ' hinj

/-- For a curve $\gamma : \mathbb{R} \to V$ that is $C^1$ and injective on $(a, \infty)$, the
one-dimensional Hausdorff measure of $\gamma((a, \infty))$ equals
$\int_{(a, \infty)} \|\gamma'(t)\|\,dt$. -/
theorem hausdorffMeasure_one_image_Ioi {a : ℝ}
    (hγ : DifferentiableOn ℝ γ (Ioi a)) (hγ' : ContinuousOn (deriv γ) (Ioi a))
    (hinj : InjOn γ (Ioi a)) :
    μH[1] (γ '' Ioi a) = ∫⁻ t in Ioi a, ‖deriv γ t‖ₑ := by
  let c : ℕ → ℝ := fun n ↦ a + 1 / ((n : ℝ) + 1)
  let d : ℕ → ℝ := fun n ↦ a + ((n : ℝ) + 1)
  have hsub (n : ℕ) : Icc (c n) (d n) ⊆ Ioi a := fun t ht ↦
    lt_of_lt_of_le (lt_add_of_pos_right a (by positivity)) ht.1
  have hmono : Monotone fun n ↦ Icc (c n) (d n) := by
    intro m n hmn
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle
    exact Icc_subset_Icc (by dsimp [c]; linarith) (by dsimp [d]; linarith)
  have hunion : ⋃ n, Icc (c n) (d n) = Ioi a := by
    refine Subset.antisymm (iUnion_subset hsub) fun t ht ↦ ?_
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (t - a)
    let n : ℕ := max n₁ n₂
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := by
      gcongr
      exact Nat.cast_le.mpr (le_max_left n₁ n₂)
    have h2 : t - a < (n : ℝ) + 1 := by
      have : (n₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right n₁ n₂)
      linarith
    exact mem_iUnion.mpr ⟨n, ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩⟩
  simpa only [hunion] using
    hausdorffMeasure_one_image_iUnion_Icc_of_isOpen isOpen_Ioi hγ hγ' hinj hmono hsub

/-- For a curve $\gamma : \mathbb{R} \to V$ that is $C^1$ and injective on $(-\infty, b)$, the
one-dimensional Hausdorff measure of $\gamma((-\infty, b))$ equals
$\int_{(-\infty, b)} \|\gamma'(t)\|\,dt$. -/
theorem hausdorffMeasure_one_image_Iio {b : ℝ}
    (hγ : DifferentiableOn ℝ γ (Iio b)) (hγ' : ContinuousOn (deriv γ) (Iio b))
    (hinj : InjOn γ (Iio b)) :
    μH[1] (γ '' Iio b) = ∫⁻ t in Iio b, ‖deriv γ t‖ₑ := by
  let c : ℕ → ℝ := fun n ↦ b - ((n : ℝ) + 1)
  let d : ℕ → ℝ := fun n ↦ b - 1 / ((n : ℝ) + 1)
  have hsub (n : ℕ) : Icc (c n) (d n) ⊆ Iio b := fun t ht ↦
    lt_of_le_of_lt ht.2 (sub_lt_self b (by positivity))
  have hmono : Monotone fun n ↦ Icc (c n) (d n) := by
    intro m n hmn
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle
    exact Icc_subset_Icc (by dsimp [c]; linarith) (by dsimp [d]; linarith)
  have hunion : ⋃ n, Icc (c n) (d n) = Iio b := by
    refine Subset.antisymm (iUnion_subset hsub) fun t ht ↦ ?_
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (b - t)
    let n : ℕ := max n₁ n₂
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := by
      gcongr
      exact Nat.cast_le.mpr (le_max_left n₁ n₂)
    have h2 : b - t < (n : ℝ) + 1 := by
      have : (n₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right n₁ n₂)
      linarith
    exact mem_iUnion.mpr ⟨n, ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩⟩
  simpa only [hunion] using
    hausdorffMeasure_one_image_iUnion_Icc_of_isOpen isOpen_Iio hγ hγ' hinj hmono hsub

/-- For a curve $\gamma : \mathbb{R} \to V$ that is $C^1$ and injective on $\mathbb{R}$, the
one-dimensional Hausdorff measure of $\gamma(\mathbb{R})$ equals
$\int_{\mathbb{R}} \|\gamma'(t)\|\,dt$. -/
theorem hausdorffMeasure_one_image_univ
    (hγ : DifferentiableOn ℝ γ univ) (hγ' : ContinuousOn (deriv γ) univ)
    (hinj : InjOn γ univ) :
    μH[1] (γ '' univ) = ∫⁻ t in univ, ‖deriv γ t‖ₑ := by
  let c : ℕ → ℝ := fun n ↦ -(n : ℝ)
  let d : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hsub (n : ℕ) : Icc (c n) (d n) ⊆ univ := subset_univ _
  have hmono : Monotone fun n ↦ Icc (c n) (d n) := by
    intro m n hmn
    have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact Icc_subset_Icc (by dsimp [c]; linarith) (by dsimp [d]; linarith)
  have hunion : ⋃ n, Icc (c n) (d n) = univ := by
    refine eq_univ_iff_forall.mpr fun t ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    have hlt := abs_lt.mp hn
    exact mem_iUnion.mpr ⟨n, ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩⟩
  simpa only [hunion] using
    hausdorffMeasure_one_image_iUnion_Icc_of_isOpen isOpen_univ hγ hγ' hinj hmono hsub

/-- Global version of `hausdorffMeasure_one_image_univ` stated with `Differentiable`,
`Continuous`, `Function.Injective`, and `Set.range`. -/
theorem hausdorffMeasure_one_range
    (hγ : Differentiable ℝ γ) (hγ' : Continuous (deriv γ)) (hinj : Function.Injective γ) :
    μH[1] (range γ) = ∫⁻ t, ‖deriv γ t‖ₑ := by
  simpa [image_univ, Measure.restrict_univ] using
    hausdorffMeasure_one_image_univ hγ.differentiableOn hγ'.continuousOn hinj.injOn

end OpenIntervals

section OpenSet

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {γ : ℝ → V}

private lemma exists_lt_and_gt_mem_of_isOpen {C : Set ℝ} (hCo : IsOpen C) {x : ℝ} (hx : x ∈ C) :
    (∃ y ∈ C, y < x) ∧ (∃ z ∈ C, x < z) := by
  obtain ⟨u, v, huv, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hCo.mem_nhds hx)
  exact ⟨⟨(u + x) / 2, hsub ⟨by linarith [huv.1, huv.2], by linarith [huv.1, huv.2]⟩,
      by linarith [huv.1, huv.2]⟩,
    ⟨(x + v) / 2, hsub ⟨by linarith [huv.1, huv.2], by linarith [huv.1, huv.2]⟩,
      by linarith [huv.1, huv.2]⟩⟩

/-- Every nonempty open connected subset of $\mathbb{R}$ is an open interval of one of the four
standard forms $(a, b)$ with $a < b$, $(a, \infty)$, $(-\infty, b)$, or $\mathbb{R}$. -/
theorem isOpen_isConnected_real_eq_interval {C : Set ℝ} (hCo : IsOpen C) (hCc : IsConnected C) :
    (∃ a b, a < b ∧ C = Ioo a b) ∨ (∃ a, C = Ioi a) ∨ (∃ b, C = Iio b) ∨ C = univ := by
  have hmem : C ∈ { s : Set ℝ | IsPreconnected s } := hCc.isPreconnected
  rw [setOfPred_isPreconnected_eq_of_ordered] at hmem
  simp only [mem_union, mem_range, mem_singleton_iff, mem_insert_iff, Prod.exists,
    Function.uncurry_apply_pair] at hmem
  rcases hmem with (((((⟨a, b, rfl⟩ | ⟨a, b, rfl⟩) | ⟨a, b, rfl⟩) | ⟨a, b, rfl⟩) |
    ((((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨b, rfl⟩) | ⟨b, rfl⟩) | (rfl | rfl))))
  · exfalso
    obtain ⟨x, hx⟩ := hCc.nonempty
    have hab : a ≤ b := hx.1.trans hx.2
    obtain ⟨_, ⟨z, hz, hbz⟩⟩ := exists_lt_and_gt_mem_of_isOpen hCo (right_mem_Icc.mpr hab)
    exact (hbz.trans_le hz.2).false
  · exfalso
    obtain ⟨x, hx⟩ := hCc.nonempty
    have hab : a < b := hx.1.trans_lt hx.2
    obtain ⟨⟨y, hy, hya⟩, _⟩ := exists_lt_and_gt_mem_of_isOpen hCo (left_mem_Ico.mpr hab)
    exact (hya.trans_le hy.1).false
  · exfalso
    obtain ⟨x, hx⟩ := hCc.nonempty
    have hab : a < b := lt_of_lt_of_le hx.1 hx.2
    obtain ⟨_, ⟨z, hz, hbz⟩⟩ := exists_lt_and_gt_mem_of_isOpen hCo (right_mem_Ioc.mpr hab)
    exact (hbz.trans_le hz.2).false
  · obtain ⟨x, hx⟩ := hCc.nonempty
    exact Or.inl ⟨a, b, lt_trans hx.1 hx.2, rfl⟩
  · exfalso
    obtain ⟨⟨y, hy, hya⟩, _⟩ := exists_lt_and_gt_mem_of_isOpen hCo (le_rfl : a ∈ Ici a)
    exact (hya.trans_le hy).false
  · exact Or.inr (Or.inl ⟨a, rfl⟩)
  · exfalso
    obtain ⟨_, ⟨z, hz, hbz⟩⟩ := exists_lt_and_gt_mem_of_isOpen hCo (le_rfl : b ∈ Iic b)
    exact (hbz.trans_le hz).false
  · exact Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exfalso
    exact hCc.nonempty.ne_empty rfl

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private lemma measurableSet_image_of_continuousOn_of_isOpen {f : ℝ → V} {C : Set ℝ}
    (hCo : IsOpen C) (hf : ContinuousOn f C) :
    MeasurableSet (f '' C) := by
  rcases C.eq_empty_or_nonempty with rfl | _
  · simp
  have hK : ∀ t ∈ C, ∃ p q : ℚ, t ∈ Ioo (p : ℝ) q ∧ Icc (p : ℝ) q ⊆ C := fun t ht ↦ by
    obtain ⟨u, v, huv, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hCo.mem_nhds ht)
    obtain ⟨p, hup, hpt⟩ := exists_rat_btwn huv.1
    obtain ⟨q, htq, hqv⟩ := exists_rat_btwn huv.2
    exact ⟨p, q, ⟨hpt, htq⟩, Icc_subset_Ioo hup hqv |>.trans hsub⟩
  let Q := { pq : ℚ × ℚ // Icc (pq.1 : ℝ) pq.2 ⊆ C }
  have hcover : C = ⋃ pq : Q, Icc (pq.val.1 : ℝ) pq.val.2 := by
    refine Subset.antisymm (fun t ht ↦ ?_) (iUnion_subset fun pq ↦ pq.property)
    obtain ⟨p, q, htpq, hsub⟩ := hK t ht
    exact mem_iUnion.mpr ⟨⟨(p, q), hsub⟩, Ioo_subset_Icc_self htpq⟩
  rw [hcover, image_iUnion]
  exact MeasurableSet.iUnion fun pq ↦
    (isCompact_Icc.image_of_continuousOn (hf.mono pq.property)).isClosed.measurableSet

/-- **Arc-length formula on arbitrary open subsets of $\mathbb{R}$.** If $E \subseteq \mathbb{R}$
is open and $\gamma : \mathbb{R} \to V$ is $C^1$ and injective on $E$, then the one-dimensional
Hausdorff measure of $\gamma(E)$ equals $\int_E \|\gamma'(t)\|\,dt$. -/
theorem hausdorffMeasure_one_image_of_isOpen {E : Set ℝ} (hE : IsOpen E)
    (hγ : DifferentiableOn ℝ γ E) (hγ' : ContinuousOn (deriv γ) E) (hinj : InjOn γ E) :
    μH[1] (γ '' E) = ∫⁻ t in E, ‖deriv γ t‖ₑ := by
  -- Step 1: Decompose `E` into its countable family `𝒦` of pairwise disjoint open components.
  let Q := { q : ℚ // (q : ℝ) ∈ E }
  let 𝒦 : Set (Set ℝ) := range fun q : Q ↦ connectedComponentIn E (q : ℝ)
  have h𝒦_countable : Countable 𝒦 := (countable_range _).to_subtype
  have h𝒦_sub (C : 𝒦) : (C : Set ℝ) ⊆ E := by
    obtain ⟨q, hq⟩ := C.property
    simpa only [← hq] using connectedComponentIn_subset E (q : ℝ)
  have h𝒦_open (C : 𝒦) : IsOpen (C : Set ℝ) := by
    obtain ⟨q, hq⟩ := C.property
    rw [← hq]
    exact hE.connectedComponentIn
  have h𝒦_conn (C : 𝒦) : IsConnected (C : Set ℝ) := by
    obtain ⟨q, hq⟩ := C.property
    rw [← hq, isConnected_connectedComponentIn_iff]
    exact q.property
  have hcover : ⋃ C : 𝒦, (C : Set ℝ) = E := by
    refine Subset.antisymm (iUnion_subset h𝒦_sub) fun x hx ↦ ?_
    have hCx_open : IsOpen (connectedComponentIn E x) := hE.connectedComponentIn
    have hCx_ne : (connectedComponentIn E x).Nonempty := ⟨x, mem_connectedComponentIn hx⟩
    obtain ⟨_, hqx, q, rfl⟩ :=
      Rat.denseRange_cast.inter_open_nonempty (connectedComponentIn E x) hCx_open hCx_ne
    have hqE : (q : ℝ) ∈ E := connectedComponentIn_subset E x hqx
    have hCeq : connectedComponentIn E x = connectedComponentIn E (q : ℝ) :=
      connectedComponentIn_eq hqx
    have hmem : x ∈ connectedComponentIn E (q : ℝ) := by
      rw [← hCeq]
      exact mem_connectedComponentIn hx
    exact mem_iUnion.mpr ⟨⟨connectedComponentIn E (q : ℝ), ⟨⟨q, hqE⟩, rfl⟩⟩, hmem⟩
  have hdisj : Pairwise (Disjoint on fun C : 𝒦 ↦ (C : Set ℝ)) := by
    intro C₁ C₂ hne
    refine disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
    dsimp only at ht₁ ht₂
    obtain ⟨q₁, hq₁⟩ := C₁.property
    obtain ⟨q₂, hq₂⟩ := C₂.property
    rw [← hq₁] at ht₁
    rw [← hq₂] at ht₂
    exact hne (Subtype.ext (hq₁.symm.trans ((connectedComponentIn_eq ht₁).trans
      (connectedComponentIn_eq ht₂).symm |>.trans hq₂)))
  -- Step 2: Each component is an open interval, with pairwise disjoint Borel-measurable images.
  have himg_disj : Pairwise (Disjoint on fun C : 𝒦 ↦ γ '' (C : Set ℝ)) := by
    intro C₁ C₂ hne
    refine disjoint_left.mpr fun y ⟨t₁, ht₁, hy₁⟩ ⟨t₂, ht₂, hy₂⟩ ↦ ?_
    have ht_eq : t₁ = t₂ := hinj (h𝒦_sub C₁ ht₁) (h𝒦_sub C₂ ht₂) (hy₁.trans hy₂.symm)
    exact (hdisj hne).le_bot ⟨ht₁, ht_eq ▸ ht₂⟩
  have himg_meas (C : 𝒦) : MeasurableSet (γ '' (C : Set ℝ)) :=
    measurableSet_image_of_continuousOn_of_isOpen (h𝒦_open C)
      (hγ.continuousOn.mono (h𝒦_sub C))
  have hC_eq (C : 𝒦) : μH[1] (γ '' (C : Set ℝ)) = ∫⁻ t in (C : Set ℝ), ‖deriv γ t‖ₑ := by
    have hγC := hγ.mono (h𝒦_sub C)
    have hγ'C := hγ'.mono (h𝒦_sub C)
    have hinjC := hinj.mono (h𝒦_sub C)
    rcases isOpen_isConnected_real_eq_interval (h𝒦_open C) (h𝒦_conn C) with
      ⟨a, b, _, hCeq⟩ | ⟨a, hCeq⟩ | ⟨b, hCeq⟩ | hCeq
    · rw [hCeq] at hγC hγ'C hinjC ⊢
      exact hausdorffMeasure_one_image_Ioo hγC hγ'C hinjC
    · rw [hCeq] at hγC hγ'C hinjC ⊢
      exact hausdorffMeasure_one_image_Ioi hγC hγ'C hinjC
    · rw [hCeq] at hγC hγ'C hinjC ⊢
      exact hausdorffMeasure_one_image_Iio hγC hγ'C hinjC
    · rw [hCeq] at hγC hγ'C hinjC ⊢
      exact hausdorffMeasure_one_image_univ hγC hγ'C hinjC
  -- Step 3: Sum the component identities by countable additivity.
  calc
    μH[1] (γ '' E) = μH[1] (⋃ C : 𝒦, γ '' (C : Set ℝ)) := by rw [← image_iUnion, hcover]
    _ = ∑' C : 𝒦, μH[1] (γ '' (C : Set ℝ)) := measure_iUnion himg_disj himg_meas
    _ = ∑' C : 𝒦, ∫⁻ t in (C : Set ℝ), ‖deriv γ t‖ₑ := tsum_congr hC_eq
    _ = ∫⁻ t in ⋃ C : 𝒦, (C : Set ℝ), ‖deriv γ t‖ₑ :=
      (lintegral_iUnion (fun C ↦ (h𝒦_open C).measurableSet) hdisj _).symm
    _ = ∫⁻ t in E, ‖deriv γ t‖ₑ := by rw [hcover]

/-- Euclidean-normalized version of `MeasureTheory.hausdorffMeasure_one_image_of_isOpen`. -/
theorem euclideanHausdorffMeasure_one_image_of_isOpen {E : Set ℝ} (hE : IsOpen E)
    (hγ : DifferentiableOn ℝ γ E) (hγ' : ContinuousOn (deriv γ) E) (hinj : InjOn γ E) :
    μHE[1] (γ '' E) = ∫⁻ t in E, ‖deriv γ t‖ₑ := by
  rw [Measure.euclideanHausdorffMeasure_one]
  exact hausdorffMeasure_one_image_of_isOpen hE hγ hγ' hinj

end OpenSet

end MeasureTheory

namespace Complex

open MeasureTheory Set

/-- **Arc-length formula along an affine line in $\mathbb{C}$.** If $E \subseteq \mathbb{R}$
is open, $f : \mathbb{C} \to \mathbb{C}$ is complex-differentiable at each point $z_0 + t v$
($t \in E$) with continuous complex derivative along $E$, and $f$ is injective on
$\{z_0 + t v : t \in E\}$, then
$\mathcal{H}^1(f(\{z_0 + t v : t \in E\})) = \int_E \|v\|\,\|f'(z_0 + t v)\|\,dt$. -/
theorem hausdorffMeasure_one_image_affine_of_isOpen {f : ℂ → ℂ} {E : Set ℝ} {z₀ v : ℂ}
    (hE : IsOpen E) (hf : ∀ t ∈ E, HasDerivAt f (deriv f (z₀ + (t : ℂ) * v)) (z₀ + (t : ℂ) * v))
    (hf' : ContinuousOn (fun t : ℝ ↦ deriv f (z₀ + (t : ℂ) * v)) E)
    (hinj : InjOn f ((fun t : ℝ ↦ z₀ + (t : ℂ) * v) '' E)) :
    μH[1] (f '' ((fun t : ℝ ↦ z₀ + (t : ℂ) * v) '' E)) =
      ∫⁻ t in E, ‖v‖ₑ * ‖deriv f (z₀ + (t : ℂ) * v)‖ₑ := by
  by_cases hv : v = 0
  · subst hv
    simp only [mul_zero, add_zero, eNorm_zero, zero_mul, lintegral_const, mul_zero]
    have := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
    rcases E.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · simp
    · have himg : (fun _ : ℝ ↦ z₀) '' E = {z₀} :=
        Subset.antisymm (image_subset_iff.mpr fun _ _ ↦ rfl)
          (singleton_subset_iff.mpr ⟨t₀, ht₀, rfl⟩)
      rw [himg, image_singleton, measure_singleton]
  let γ : ℝ → ℂ := fun t ↦ f (z₀ + (t : ℂ) * v)
  have hline_deriv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ z₀ + (s : ℂ) * v) v t := by
    have hcoe : HasDerivAt ((↑) : ℝ → ℂ) (1 : ℂ) t := ofRealCLM.hasDerivAt
    simpa only [one_mul] using (hcoe.mul_const v).const_add z₀
  have hγ_hasDeriv : ∀ t ∈ E, HasDerivAt γ (v * deriv f (z₀ + (t : ℂ) * v)) t := fun t ht ↦
    ((hf t ht).scomp t (hline_deriv t)).congr_deriv (smul_eq_mul _ _)
  have hγ : DifferentiableOn ℝ γ E := fun t ht ↦
    (hγ_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hderiv_eq : EqOn (deriv γ) (fun t ↦ v * deriv f (z₀ + (t : ℂ) * v)) E := fun t ht ↦
    (hγ_hasDeriv t ht).deriv
  have hγ' : ContinuousOn (deriv γ) E :=
    (continuousOn_const.mul hf').congr hderiv_eq
  have hinj_γ : InjOn γ E := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hpt := hinj ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩ heq
    have hmul : ((t₁ : ℂ) - (t₂ : ℂ)) * v = 0 := by
      have : z₀ + (t₁ : ℂ) * v = z₀ + (t₂ : ℂ) * v := hpt
      linear_combination this
    rcases mul_eq_zero.mp hmul with hsub | h0
    · exact ofReal_inj.mp (sub_eq_zero.mp hsub)
    · exact absurd h0 hv
  have himg_eq : f '' ((fun t : ℝ ↦ z₀ + (t : ℂ) * v) '' E) = γ '' E := by
    rw [image_image]
  rw [himg_eq, hausdorffMeasure_one_image_of_isOpen hE hγ hγ' hinj_γ]
  refine setLIntegral_congr_fun hE.measurableSet fun t ht ↦ ?_
  rw [hderiv_eq ht, eNorm_mul]

/-- **Arc-length formula along an open subset of $\mathbb{R} \subseteq \mathbb{C}$.** -/
theorem hausdorffMeasure_one_image_ofReal_of_isOpen {f : ℂ → ℂ} {E : Set ℝ}
    (hE : IsOpen E) (hf : ∀ x ∈ E, HasDerivAt f (deriv f (x : ℂ)) (x : ℂ))
    (hf' : ContinuousOn (fun x : ℝ ↦ deriv f (x : ℂ)) E)
    (hinj : InjOn f ((↑) '' E)) :
    μH[1] (f '' ((↑) '' E)) = ∫⁻ x in E, ‖deriv f (x : ℂ)‖ₑ := by
  simpa using hausdorffMeasure_one_image_affine_of_isOpen (z₀ := 0) (v := 1) hE
    (by simpa using hf) (by simpa using hf') (by simpa using hinj)

/-- Convenience variant of `Complex.hausdorffMeasure_one_image_ofReal_of_isOpen` assuming
holomorphicity of $f$ on an open neighborhood $U \subseteq \mathbb{C}$ of $E$. -/
theorem hausdorffMeasure_one_image_ofReal_of_differentiableOn {f : ℂ → ℂ} {E : Set ℝ} {U : Set ℂ}
    (hE : IsOpen E) (hU : IsOpen U) (hEU : (↑) '' E ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f ((↑) '' E)) :
    μH[1] (f '' ((↑) '' E)) = ∫⁻ x in E, ‖deriv f (x : ℂ)‖ₑ := by
  refine hausdorffMeasure_one_image_ofReal_of_isOpen hE
    (fun x hx ↦ (hf.differentiableAt (hU.mem_nhds (hEU ⟨x, hx, rfl⟩))).hasDerivAt)
    ((hf.deriv hU).continuousOn.comp continuous_ofReal.continuousOn
      (mapsTo_iff_image_subset.mpr hEU))
    hinj

/-- **Arc-length formula along the positive imaginary axis.** If $f : \mathbb{C} \to \mathbb{C}$ is
holomorphic and injective on the upper half-plane $\{z \in \mathbb{C} : \mathrm{Im}\, z > 0\}$,
then $\mathcal{H}^1(f(i(0, \infty))) = \int_{(0, \infty)} \|f'(i y)\|\,dy$. -/
theorem hausdorffMeasure_one_image_I_mul_Ioi {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) (hinj : InjOn f {z : ℂ | 0 < z.im}) :
    μH[1] (f '' ((fun y : ℝ ↦ (y : ℂ) * I) '' Ioi (0 : ℝ))) =
      ∫⁻ y in Ioi (0 : ℝ), ‖deriv f ((y : ℂ) * I)‖ₑ := by
  have hU : IsOpen {z : ℂ | 0 < z.im} :=
    isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (0 : ℝ)) continuous_im
  have hmaps : MapsTo (fun y : ℝ ↦ (y : ℂ) * I) (Ioi (0 : ℝ)) {z : ℂ | 0 < z.im} := by
    intro y hy
    simpa [mem_Ioi] using hy
  have hcont_line : ContinuousOn (fun y : ℝ ↦ (0 : ℂ) + (y : ℂ) * I) (Ioi (0 : ℝ)) := by
    fun_prop
  have h1 := hausdorffMeasure_one_image_affine_of_isOpen (z₀ := 0) (v := I) isOpen_Ioi
    (fun y hy ↦ by
      simpa only [zero_add] using
        (hf.differentiableAt (hU.mem_nhds (hmaps hy))).hasDerivAt)
    ((hf.deriv hU).continuousOn.comp hcont_line fun y hy ↦ by
      simpa only [zero_add] using hmaps hy)
    (hinj.mono (by simpa only [zero_add, mapsTo_iff_image_subset] using hmaps))
  have hnormI : ‖I‖ₑ = 1 := by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
  simpa only [zero_add, hnormI, one_mul] using h1

end Complex

section NonVacuityWitnesses

open Complex Real

namespace MeasureTheory

/-- Non-vacuity benchmark: the open circle arc $\theta \mapsto c + R e^{i\theta}$ for
$\theta \in (0, 2\pi)$ has one-dimensional Hausdorff measure $2\pi |R|$. -/
theorem hausdorffMeasure_one_image_circleMap_Ioo (c : ℂ) (R : ℝ) :
    μH[1] (circleMap c R '' Ioo 0 (2 * π)) = ENNReal.ofReal (2 * π * |R|) := by
  rcases eq_or_ne R 0 with rfl | hR
  · have := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
    simp only [abs_zero, mul_zero, ENNReal.ofReal_zero]
    exact measure_mono_null (image_subset_iff.mpr fun θ _ ↦ by simp) (measure_singleton c)
  · have hdiff : DifferentiableOn ℝ (circleMap c R) (Ioo 0 (2 * π)) :=
      (differentiable_circleMap c R).differentiableOn
    have hcont : ContinuousOn (deriv (circleMap c R)) (Ioo 0 (2 * π)) :=
      (by fun_prop : Continuous fun θ ↦ circleMap 0 R θ * I).continuousOn.congr
        fun θ _ ↦ deriv_circleMap c R θ
    have hinj : InjOn (circleMap c R) (Ioo 0 (2 * π)) :=
      (injOn_circleMap_of_abs_sub_le' hR (by linarith)).mono Ioo_subset_Ico_self
    rw [hausdorffMeasure_one_image_Ioo hdiff hcont hinj]
    have hnorm (θ : ℝ) : ‖deriv (circleMap c R) θ‖ₑ = ENNReal.ofReal |R| := by
      rw [deriv_circleMap, ← ofReal_norm, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero]
    simp_rw [hnorm, setLIntegral_const, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (abs_nonneg R)]
    ring_nf

/-- Non-vacuity benchmark: the unit circle without one point has length $2\pi$. -/
theorem hausdorffMeasure_one_image_circleMap_unit :
    μH[1] (circleMap (0 : ℂ) 1 '' Ioo 0 (2 * π)) = ENNReal.ofReal (2 * π) := by
  simpa using hausdorffMeasure_one_image_circleMap_Ioo (0 : ℂ) 1

/-- Non-vacuity benchmark: the parabolic arc $\gamma(t) = t + i t^2$ on $(0, 1)$ has
one-dimensional Hausdorff measure $\int_{(0, 1)} \sqrt{1 + 4 t^2}\,dt$. -/
theorem hausdorffMeasure_one_image_parabola_Ioo :
    μH[1] ((fun t : ℝ ↦ (t : ℂ) + Complex.I * (t : ℂ) ^ 2) '' Ioo 0 1) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (1 + 4 * t ^ 2)) := by
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) + Complex.I * (t : ℂ) ^ 2
  have hhasDeriv (t : ℝ) : HasDerivAt γ (1 + Complex.I * (2 * (t : ℂ))) t := by
    have h1 : HasDerivAt ((↑) : ℝ → ℂ) (1 : ℂ) t := ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) ^ 2)
        (Complex.I * (2 * (t : ℂ))) t := by
      simpa using ((h1.pow 2).const_mul Complex.I).congr_deriv (by ring)
    exact h1.add h2
  have hdiff : DifferentiableOn ℝ γ (Ioo 0 1) := fun t _ ↦
    (hhasDeriv t).differentiableAt.differentiableWithinAt
  have hderiv (t : ℝ) : deriv γ t = 1 + Complex.I * (2 * (t : ℂ)) := (hhasDeriv t).deriv
  have hcont : ContinuousOn (deriv γ) (Ioo 0 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 + Complex.I * (2 * (t : ℂ))).continuousOn.congr
      fun t _ ↦ hderiv t
  have hinj : InjOn γ (Ioo 0 1) := fun t₁ _ t₂ _ heq ↦ by
    have hre := congrArg Complex.re heq
    simp only [γ, sq, add_re, ofReal_re, mul_re, I_re, I_im, mul_im, ofReal_im,
      mul_zero, zero_mul, add_zero, sub_zero] at hre
    exact hre
  rw [hausdorffMeasure_one_image_Ioo hdiff hcont hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [hderiv t, ← ofReal_norm, Complex.norm_def, Complex.normSq_apply]
  congr 2
  simp only [add_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero,
    sub_zero, zero_mul, add_zero, add_im, one_im, mul_im, re_ofNat, im_ofNat,
    zero_add]
  ring

/-- Non-vacuity benchmark on a disconnected open domain: the canonical embedding
$\mathbb{R} \hookrightarrow \mathbb{C}$ maps $(0, 1) \cup (2, 4)$ to a set of length $3$. -/
theorem hausdorffMeasure_one_image_ofReal_two_intervals :
    μH[1] (((↑) : ℝ → ℂ) '' (Ioo 0 1 ∪ Ioo 2 4)) = 3 := by
  have hE : IsOpen (Ioo (0 : ℝ) 1 ∪ Ioo 2 4) := isOpen_Ioo.union isOpen_Ioo
  have hdiff : DifferentiableOn ℝ ((↑) : ℝ → ℂ) (Ioo 0 1 ∪ Ioo 2 4) :=
    ofRealCLM.differentiable.differentiableOn
  have hderiv (t : ℝ) : deriv ((↑) : ℝ → ℂ) t = 1 := ofRealCLM.hasDerivAt.deriv
  have hcont : ContinuousOn (deriv ((↑) : ℝ → ℂ)) (Ioo 0 1 ∪ Ioo 2 4) :=
    continuousOn_const.congr fun t _ ↦ hderiv t
  have hinj : InjOn ((↑) : ℝ → ℂ) (Ioo 0 1 ∪ Ioo 2 4) := ofReal_injective.injOn
  rw [hausdorffMeasure_one_image_of_isOpen hE hdiff hcont hinj]
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ioo 2 4) :=
    disjoint_left.mpr fun t ht₁ ht₂ ↦ by linarith [ht₁.2, ht₂.1]
  rw [lintegral_union measurableSet_Ioo hdisj]
  simp only [hderiv, eNorm_one, setLIntegral_const, one_mul, Real.volume_Ioo]
  norm_num

/-- Non-vacuity benchmark for `Complex.hausdorffMeasure_one_image_I_mul_Ioi`: the holomorphic
Möbius inversion $z \mapsto (z + i)^{-1}$ maps the positive imaginary axis to a vertical segment
of length $1$. -/
theorem hausdorffMeasure_one_image_I_mul_Ioi_cayleyInv :
    μH[1] ((fun z : ℂ ↦ (z + Complex.I)⁻¹) ''
      ((fun y : ℝ ↦ (y : ℂ) * Complex.I) '' Ioi 0)) = 1 := by
  -- Step 1: Verify holomorphicity and injectivity on the upper half-plane, then apply the formula.
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have hne (z : ℂ) (hz : z ∈ U) : z + Complex.I ≠ 0 := fun h0 ↦ by
    have hzim : 0 < z.im := hz
    have him := congrArg Complex.im h0
    simp only [add_im, I_im, zero_im] at him
    linarith
  have hf : DifferentiableOn ℂ (fun z : ℂ ↦ (z + Complex.I)⁻¹) U :=
    (differentiable_id.add_const _).differentiableOn.inv hne
  have hinj : InjOn (fun z : ℂ ↦ (z + Complex.I)⁻¹) U := fun z₁ _ z₂ _ h ↦ by
    exact add_right_cancel (inv_injective h)
  rw [Complex.hausdorffMeasure_one_image_I_mul_Ioi hf hinj]
  -- Step 2: Compute the derivative norm `(y + 1)⁻²` along the positive imaginary axis.
  have hderiv (y : ℝ) (hy : y ∈ Ioi 0) :
      ‖deriv (fun z : ℂ ↦ (z + Complex.I)⁻¹) ((y : ℂ) * Complex.I)‖ₑ =
        ENNReal.ofReal (1 / (y + 1) ^ 2) := by
    have hzy : (y : ℂ) * Complex.I + Complex.I ≠ 0 :=
      hne _ (by simpa [U] using hy.out)
    have hd : HasDerivAt (fun z : ℂ ↦ (z + Complex.I)⁻¹)
        (-1 / ((y : ℂ) * Complex.I + Complex.I) ^ 2) ((y : ℂ) * Complex.I) :=
      ((hasDerivAt_id ((y : ℂ) * Complex.I)).add_const Complex.I).inv hzy
    rw [hd.deriv, ← ofReal_norm, norm_div, norm_neg, norm_one, norm_pow]
    have hnorm : ‖(y : ℂ) * Complex.I + Complex.I‖ = y + 1 := by
      have heq : (y : ℂ) * Complex.I + Complex.I = ((y + 1 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hy.out])]
    rw [hnorm]
  have heq_int :
      ∫⁻ y in Ioi (0 : ℝ), ‖deriv (fun z : ℂ ↦ (z + Complex.I)⁻¹) ((y : ℂ) * Complex.I)‖ₑ =
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (1 / (y + 1) ^ 2) :=
    setLIntegral_congr_fun measurableSet_Ioi hderiv
  rw [heq_int]
  -- Step 3: Evaluate the integral via FTC on `(0, n]` and monotone convergence as `n → ∞`.
  have hint_n (n : ℕ) :
      ∫⁻ y in Ioc (0 : ℝ) n, ENNReal.ofReal (1 / (y + 1) ^ 2) =
        ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1)) := by
    have hnonneg : ∀ y ∈ Ioc (0 : ℝ) n, (0 : ℝ) ≤ 1 / (y + 1) ^ 2 := fun _ _ ↦ by positivity
    have hcont : ContinuousOn (fun y : ℝ ↦ (1 : ℝ) / (y + 1) ^ 2) (Icc 0 n) :=
      continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn
        fun y hy ↦ by have : 0 ≤ y := hy.1; positivity
    have hi := intervalIntegral.integral_of_le (f := fun y : ℝ ↦ (1 : ℝ) / (y + 1) ^ 2)
      (μ := volume) (Nat.cast_nonneg n)
    have hint : IntervalIntegrable (fun y : ℝ ↦ (1 : ℝ) / (y + 1) ^ 2) volume 0 n :=
      hcont.intervalIntegrable_of_Icc (Nat.cast_nonneg n)
    have hint_ioc : IntegrableOn (fun y : ℝ ↦ (1 : ℝ) / (y + 1) ^ 2) (Ioc 0 n) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hftc : ∫ y in (0 : ℝ)..n, (1 : ℝ) / (y + 1) ^ 2 = 1 - 1 / ((n : ℝ) + 1) := by
      have hd : ∀ y ∈ uIcc (0 : ℝ) n,
          HasDerivAt (fun x : ℝ ↦ -(x + 1)⁻¹) ((1 : ℝ) / (y + 1) ^ 2) y := fun y hy ↦ by
        rw [uIcc_of_le (Nat.cast_nonneg n)] at hy
        have hy0 : y + 1 ≠ 0 := by linarith [hy.1]
        have hinv := ((hasDerivAt_id y).add_const (1 : ℝ)).inv hy0
        exact hinv.neg.congr_deriv (by simp only [neg_div, neg_neg, id_eq])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      simp only [zero_add, inv_one]
      ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg), ← hi, hftc]
  have hIoi : ⋃ n : ℕ, Ioc (0 : ℝ) n = Ioi 0 := by
    ext y
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨_, hy, _⟩; exact hy
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_ge y
      exact ⟨n, hy, hn⟩
  have hdir : Directed (· ⊆ ·) fun n : ℕ ↦ Ioc (0 : ℝ) n :=
    Monotone.directed_le fun m n hmn ↦ Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn)
  rw [← hIoi, setLIntegral_iUnion_of_directed _ hdir]
  simp_rw [hint_n]
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal (1 - 0))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    simpa only [sub_zero, ENNReal.ofReal_one] using h2
  exact iSup_eq_of_tendsto (fun m n hmn ↦ ENNReal.ofReal_le_ofReal (by gcongr)) htend

end MeasureTheory

end NonVacuityWitnesses
