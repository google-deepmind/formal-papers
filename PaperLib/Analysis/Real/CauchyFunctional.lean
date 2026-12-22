module

public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.Algebra.Order.Ring.Units

import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.MeasureTheory.Function.Sign

/-!
# Steinhaus Sumset Theorem, Cauchy Functional Equations, and Real Unit Power Classes

This module develops the measure-theoretic Steinhaus sumset and difference theorems on `ℝ`,
Darboux's dense-graph dichotomy for additive maps `ℝ →+ ℝ`, the eight-way automatic linearity
equivalence of Darboux, Ostrowski, Fréchet, and Sierpiński, explicit `ℚ`-linear Hamel pathology
witnesses, almost-everywhere measurable classifications of the Jensen midpoint, exponential,
logarithmic, and multiplicative Cauchy functional equations, and the explicit group structure of
the `n`-th power-class quotients `ℝˣ ⧸ (ℝˣ)ⁿ` extending `TauCeti.card_powerClasses_real`.

## Main declarations

* `Real.exists_Ioo_subset_add_of_volume_pos`, `Real.nonempty_interior_add_of_volume_pos`,
  `Real.exists_Ioo_subset_sub_of_volume_pos`, `Real.nonempty_interior_sub_of_volume_pos`:
  Steinhaus's two-set sumset and difference theorems for Lebesgue-measurable sets on `ℝ` via
  Lebesgue density points.
* `Real.addMonoidHom_ratCast_mul`, `Real.eq_mul_one_or_dense_graph`,
  `Real.dense_graph_iff_not_forall_eq_mul_one`: `ℚ`-homogeneity of additive endomorphisms of `ℝ`
  and Darboux's 1875 dichotomy between `ℝ`-linearity and planar graph density.
* `Real.eq_mul_one_of_bddAbove_Ioo`, `Real.eq_mul_one_of_bddBelow_Ioo`,
  `Real.eq_mul_one_of_continuousAt`, `Real.eq_mul_one_of_continuous`,
  `Real.eq_mul_one_of_monotone`, `Real.eq_mul_one_of_antitone`,
  `Real.eq_mul_one_of_bddAbove_nullMeasurableSet_volume_pos`,
  `Real.eq_mul_one_of_bddBelow_nullMeasurableSet_volume_pos`,
  `Real.eq_mul_one_of_aemeasurable`, `Real.eq_mul_one_of_measurable`,
  `Real.addMonoidHom_linear_tfae`: automatic `ℝ`-linearity under Darboux interval bounds,
  pointwise continuity, monotonicity, Ostrowski positive-measure one-sided bounds, Fréchet
  measurability, and Sierpiński almost-everywhere measurability.
* `Real.exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one`,
  `Real.dense_graph_and_not_continuousAt_and_not_aemeasurable_of_one_sqrt_two`,
  `Real.exists_addMonoidHom_dense_graph_and_not_aemeasurable`: Hamel additive pathology on `ℝ`
  separating `ℝ →+ ℝ` from `ℝ →ₗ[ℝ] ℝ`.
* `Real.jensen_midpoint_aemeasurable_iff`, `Real.jensen_midpoint_continuous_iff`,
  `Real.exp_cauchy_aemeasurable_iff`, `Real.exp_cauchy_continuous_iff`,
  `Real.log_cauchy_aemeasurable_iff`, `Real.log_cauchy_continuousOn_iff`,
  `Real.mulHom_real_units_measurable_iff`: complete classifications of regular solutions to the
  Jensen, exponential, logarithmic, and multiplicative Cauchy functional equations.
* `TauCeti.powerSubgroup_real_units_of_odd`, `TauCeti.subsingleton_powerClassQuotient_real_of_odd`,
  `TauCeti.natCard_powerClassQuotient_real_of_odd`, `TauCeti.powerSubgroup_real_units_of_even`,
  `TauCeti.powerClassHom_real_eq_iff_mul_pos`, `TauCeti.powerClassQuotientRealEvenMulEquiv`,
  `TauCeti.natCard_powerClassQuotient_real_of_even`: explicit subgroup and quotient group structure
  of `TauCeti.powerSubgroup ℝˣ n` and `TauCeti.powerClassQuotient ℝˣ n` for odd and nonzero even
  exponents.

## References

* Zoltán Boros, Eszter Gselmann, *Hyers--Ulam stability of derivations and linear functions*,
  arXiv:1307.0638 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Real

/-! ### Steinhaus Two-Set Sumset and Difference Theorems on `ℝ` -/

private lemma exists_density_one_point_of_volume_pos {S : Set ℝ} (hS : MeasurableSet S)
    (hSpos : 0 < volume S) :
    ∃ x₀ ∈ S, Tendsto (fun r ↦ volume (S ∩ closedBall x₀ r) / volume (closedBall x₀ r))
      (𝓝[>] 0) (𝓝 1) := by
  have hae := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hS
  have hne : (S ∩ {x | Tendsto (fun r ↦ volume (S ∩ closedBall x r) / volume (closedBall x r))
      (𝓝[>] 0) (𝓝 (S.indicator 1 x))}).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [measure_inter_conull hae]; exact hSpos.ne'
  obtain ⟨x₀, hx₀S, hx₀⟩ := hne
  exact ⟨x₀, hx₀S, by simpa [hx₀S] using hx₀⟩

private lemma volume_inter_closedBall_gt_three_halves {S : Set ℝ} {c r : ℝ} (hrpos : 0 < r)
    (hc : ENNReal.ofReal (3 / 4) < volume (S ∩ closedBall c r) / volume (closedBall c r)) :
    ENNReal.ofReal (3 * r / 2) < volume (S ∩ closedBall c r) := by
  have hball_ne_zero : volume (closedBall c r) ≠ 0 := by
    rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hball_ne_top : volume (closedBall c r) ≠ ⊤ := by
    rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
  have h1 : ENNReal.ofReal (3 / 4) * volume (closedBall c r) < volume (S ∩ closedBall c r) :=
    (ENNReal.lt_div_iff_mul_lt (.inl hball_ne_zero) (.inl hball_ne_top)).mp hc
  have h2 : ENNReal.ofReal (3 * r / 2) = ENNReal.ofReal (3 / 4) * ENNReal.ofReal (2 * r) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rwa [Real.volume_closedBall c r, ← h2] at h1

private lemma exists_Ioo_subset_add_of_measurableSet_volume_pos {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hApos : 0 < volume A) (hBpos : 0 < volume B) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ A + B := by
  obtain ⟨x₀, -, hx₀⟩ := exists_density_one_point_of_volume_pos hA hApos
  obtain ⟨y₀, -, hy₀⟩ := exists_density_one_point_of_volume_pos hB hBpos
  have hlt : ENNReal.ofReal (3 / 4) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have evA := hx₀.eventually (Ioi_mem_nhds hlt)
  have evB := hy₀.eventually (Ioi_mem_nhds hlt)
  have evpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hrpos, hrA, hrB⟩ := (evpos.and (evA.and evB)).exists
  refine ⟨x₀ + y₀ - r, x₀ + y₀ + r, by linarith, fun t ht ↦ ?_⟩
  let A' : Set ℝ := A ∩ closedBall x₀ r
  let B' : Set ℝ := B ∩ closedBall y₀ r
  have hB'meas : MeasurableSet B' := hB.inter measurableSet_closedBall
  have hA'gt : ENNReal.ofReal (3 * r / 2) < volume A' :=
    volume_inter_closedBall_gt_three_halves hrpos hrA
  have hB'gt : ENNReal.ofReal (3 * r / 2) < volume B' :=
    volume_inter_closedBall_gt_three_halves hrpos hrB
  let φ : ℝ → ℝ := fun b ↦ t - b
  have hφpre : φ '' B' = φ ⁻¹' B' := by
    ext z; simp only [mem_image, mem_preimage, φ]
    exact ⟨fun ⟨b, hb, hbz⟩ ↦ by convert hb using 1; linarith, fun hz ↦ ⟨t - z, hz, by ring⟩⟩
  have hφmeas : MeasurableSet (φ '' B') :=
    hφpre ▸ (measurable_const.sub measurable_id) hB'meas
  have hφvol : volume (φ '' B') = volume B' := by
    have hpre2 : φ ⁻¹' B' = (fun z ↦ (-1 : ℝ) * z) ⁻¹' ((fun z ↦ z + t) ⁻¹' B') := by
      ext z; simp only [mem_preimage, φ]; rw [show t - z = -1 * z + t by ring]
    rw [hφpre, hpre2, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0),
      measure_preimage_add_right]; simp
  have hsub : A' ∪ φ '' B' ⊆ Icc (min (x₀ - r) (t - y₀ - r)) (max (x₀ + r) (t - y₀ + r)) := by
    rintro z (hz | ⟨b, hb, rfl⟩)
    · have hzb : z ∈ Icc (x₀ - r) (x₀ + r) := by
        simpa only [Real.closedBall_eq_Icc] using hz.2
      exact ⟨le_trans (min_le_left _ _) hzb.1, le_trans hzb.2 (le_max_left _ _)⟩
    · have hbb : b ∈ Icc (y₀ - r) (y₀ + r) := by
        simpa only [Real.closedBall_eq_Icc] using hb.2
      exact ⟨le_trans (min_le_right _ _) (by linarith [hbb.2]),
        le_trans (by linarith [hbb.1]) (le_max_right _ _)⟩
  have hlen : max (x₀ + r) (t - y₀ + r) - min (x₀ - r) (t - y₀ - r) < 3 * r := by
    rw [mem_Ioo] at ht
    rcases max_cases (x₀ + r) (t - y₀ + r) with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;>
      rcases min_cases (x₀ - r) (t - y₀ - r) with ⟨hm2, _⟩ | ⟨hm2, _⟩ <;>
      linarith
  have hunion_lt : volume (A' ∪ φ '' B') < ENNReal.ofReal (3 * r) := by
    calc volume (A' ∪ φ '' B')
        ≤ volume (Icc (min (x₀ - r) (t - y₀ - r)) (max (x₀ + r) (t - y₀ + r))) :=
          measure_mono hsub
      _ = ENNReal.ofReal (max (x₀ + r) (t - y₀ + r) - min (x₀ - r) (t - y₀ - r)) :=
          Real.volume_Icc
      _ < ENNReal.ofReal (3 * r) := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlen
  have hnotdisj : ¬ Disjoint A' (φ '' B') := by
    intro hdisj
    have hsum : volume (A' ∪ φ '' B') = volume A' + volume (φ '' B') :=
      measure_union hdisj hφmeas
    have h3 : ENNReal.ofReal (3 * r) < volume A' + volume (φ '' B') := by
      have h3eq : ENNReal.ofReal (3 * r) =
          ENNReal.ofReal (3 * r / 2) + ENNReal.ofReal (3 * r / 2) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      rw [h3eq, hφvol]; exact ENNReal.add_lt_add hA'gt hB'gt
    rw [hsum] at hunion_lt
    exact hunion_lt.not_gt h3
  obtain ⟨a, haA', b, hbB', hφb⟩ := not_disjoint_iff.mp hnotdisj
  exact ⟨a, haA'.1, b, hbB'.1, by dsimp [φ] at hφb; linarith⟩

/-- **Steinhaus Two-Set Interval Sumset Theorem on `ℝ`.** If `A, B ⊆ ℝ` are Lebesgue-measurable sets
of strictly positive Lebesgue measure, then `A + B` contains a non-degenerate open interval
`Set.Ioo a b` (`a < b`). -/
theorem exists_Ioo_subset_add_of_volume_pos {A B : Set ℝ} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) (hApos : 0 < volume A) (hBpos : 0 < volume B) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ A + B := by
  obtain ⟨A₀, hA₀sub, hA₀meas, hA₀ae⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨B₀, hB₀sub, hB₀meas, hB₀ae⟩ := hB.exists_measurable_subset_ae_eq
  have hA₀pos : 0 < volume A₀ := by rwa [measure_congr hA₀ae]
  have hB₀pos : 0 < volume B₀ := by rwa [measure_congr hB₀ae]
  obtain ⟨a, b, hab, hsub⟩ :=
    exists_Ioo_subset_add_of_measurableSet_volume_pos hA₀meas hB₀meas hA₀pos hB₀pos
  exact ⟨a, b, hab, hsub.trans (add_subset_add hA₀sub hB₀sub)⟩

/-- **Steinhaus Two-Set Sumset Theorem on `ℝ`.** If `A, B ⊆ ℝ` are Lebesgue-measurable sets of
strictly positive Lebesgue measure, then the pointwise sumset `A + B` has nonempty interior. -/
theorem nonempty_interior_add_of_volume_pos {A B : Set ℝ} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) (hApos : 0 < volume A) (hBpos : 0 < volume B) :
    (interior (A + B)).Nonempty := by
  obtain ⟨a, b, hab, hsub⟩ := exists_Ioo_subset_add_of_volume_pos hA hB hApos hBpos
  exact ⟨(a + b) / 2, isOpen_Ioo.subset_interior_iff.mpr hsub ⟨by linarith, by linarith⟩⟩

/-- **Steinhaus Two-Set Interval Difference Theorem on `ℝ`.** If `A, B ⊆ ℝ` are Lebesgue-measurable
sets of strictly positive Lebesgue measure, then `A - B` contains a non-degenerate open interval
`Set.Ioo a b` (`a < b`). -/
theorem exists_Ioo_subset_sub_of_volume_pos {A B : Set ℝ} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) (hApos : 0 < volume A) (hBpos : 0 < volume B) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ A - B := by
  obtain ⟨A₀, hA₀sub, hA₀meas, hA₀ae⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨B₀, hB₀sub, hB₀meas, hB₀ae⟩ := hB.exists_measurable_subset_ae_eq
  have hA₀pos : 0 < volume A₀ := by rwa [measure_congr hA₀ae]
  have hB₀pos : 0 < volume B₀ := by rwa [measure_congr hB₀ae]
  have hneg_eq : (-B₀ : Set ℝ) = (fun z : ℝ ↦ (-1 : ℝ) * z) ⁻¹' B₀ := by ext; simp
  have hneg_meas : MeasurableSet (-B₀) := hneg_eq ▸ (measurable_const.mul measurable_id) hB₀meas
  have hneg_pos : 0 < volume (-B₀) := by
    rw [hneg_eq, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]; simpa using hB₀pos
  obtain ⟨a, b, hab, hsub⟩ :=
    exists_Ioo_subset_add_of_measurableSet_volume_pos hA₀meas hneg_meas hA₀pos hneg_pos
  rw [← sub_eq_add_neg] at hsub
  exact ⟨a, b, hab, hsub.trans (sub_subset_sub hA₀sub hB₀sub)⟩

/-- **Steinhaus Two-Set Difference Theorem on `ℝ`.** If `A, B ⊆ ℝ` are Lebesgue-measurable sets of
strictly positive Lebesgue measure, then the pointwise difference set `A - B` has nonempty
interior. -/
theorem nonempty_interior_sub_of_volume_pos {A B : Set ℝ} (hA : NullMeasurableSet A volume)
    (hB : NullMeasurableSet B volume) (hApos : 0 < volume A) (hBpos : 0 < volume B) :
    (interior (A - B)).Nonempty := by
  obtain ⟨a, b, hab, hsub⟩ := exists_Ioo_subset_sub_of_volume_pos hA hB hApos hBpos
  exact ⟨(a + b) / 2, isOpen_Ioo.subset_interior_iff.mpr hsub ⟨by linarith, by linarith⟩⟩

/-! ### Darboux's Dense-Graph Dichotomy (1875) -/

/-- Every additive endomorphism `f : ℝ →+ ℝ` is `ℚ`-homogeneous: `f (q * x) = q * f x` for all
`q : ℚ` and `x : ℝ`. -/
theorem addMonoidHom_ratCast_mul (f : ℝ →+ ℝ) (q : ℚ) (x : ℝ) :
    f (q * x) = q * f x := by
  simpa [Rat.smul_def] using f.toRatLinearMap.map_smul q x

/-- **Darboux's Dense-Graph Dichotomy (1875).** For any additive homomorphism `f : ℝ →+ ℝ`,
either `f x = f 1 * x` for all `x : ℝ`, or the graph `{p : ℝ × ℝ | p.2 = f p.1}` is dense in the
Euclidean plane `ℝ × ℝ`. -/
theorem eq_mul_one_or_dense_graph (f : ℝ →+ ℝ) :
    (∀ x, f x = f 1 * x) ∨ Dense {p : ℝ × ℝ | p.2 = f p.1} := by
  by_cases hlin : ∀ x, f x = f 1 * x
  · exact Or.inl hlin
  · right
    push Not at hlin
    obtain ⟨x₀, hx₀⟩ := hlin
    let g : ℝ →+ ℝ :=
      { toFun := fun x ↦ f x - f 1 * x
        map_zero' := by simp
        map_add' := fun x y ↦ by simp [map_add]; ring }
    have hg1 : g 1 = 0 := by simp [g]
    have hgx₀ : g x₀ ≠ 0 := sub_ne_zero.mpr hx₀
    have hgq : ∀ q : ℚ, g q = 0 := fun q ↦ by
      simpa [hg1] using addMonoidHom_ratCast_mul g q 1
    rw [Metric.dense_iff]
    rintro ⟨u, v⟩ ε hε
    let w : ℝ := v - f 1 * u
    have hgx₀_abs : 0 < |g x₀| := abs_pos.mpr hgx₀
    have hε1 : 0 < ε / |g x₀| := div_pos hε hgx₀_abs
    obtain ⟨q₂, hq₂l, hq₂u⟩ :=
      exists_rat_btwn (lt_trans (sub_lt_self (w / g x₀) hε1) (lt_add_of_pos_right (w / g x₀) hε1))
    have hq₂_abs : |(q₂ : ℝ) * g x₀ - w| < ε := by
      have hsub : |(q₂ : ℝ) - w / g x₀| < ε / |g x₀| :=
        abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      calc |(q₂ : ℝ) * g x₀ - w|
          = |(q₂ : ℝ) - w / g x₀| * |g x₀| := by
            rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hgx₀]
        _ < (ε / |g x₀|) * |g x₀| := mul_lt_mul_of_pos_right hsub hgx₀_abs
        _ = ε := div_mul_cancel₀ _ (ne_of_gt hgx₀_abs)
    let δ : ℝ := min ε (ε - |(q₂ : ℝ) * g x₀ - w|) / (1 + |f 1|)
    have hδ : 0 < δ := by
      refine div_pos (lt_min hε (sub_pos.mpr hq₂_abs)) ?_
      linarith [abs_nonneg (f 1)]
    obtain ⟨q₁, hq₁l, hq₁u⟩ := exists_rat_btwn
      (lt_trans (sub_lt_self (u - q₂ * x₀) hδ) (lt_add_of_pos_right (u - q₂ * x₀) hδ))
    let x : ℝ := q₁ + q₂ * x₀
    have hx_dist : |x - u| < δ := by
      have hxu : x - u = (q₁ : ℝ) - (u - q₂ * x₀) := by dsimp [x]; ring
      rw [hxu]
      exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hx_lt_ε : |x - u| < ε := by
      have h1 : δ ≤ min ε (ε - |(q₂ : ℝ) * g x₀ - w|) :=
        div_le_self (le_of_lt (lt_min hε (sub_pos.mpr hq₂_abs))) (by linarith [abs_nonneg (f 1)])
      exact hx_dist.trans_le (h1.trans (min_le_left _ _))
    have hfx : f x - v = ((q₂ : ℝ) * g x₀ - w) + f 1 * (x - u) := by
      have hgx : g x = q₂ * g x₀ := by
        dsimp [x]; rw [map_add, hgq, zero_add, addMonoidHom_ratCast_mul]
      have hfx_eq : f x = g x + f 1 * x := by simp [g]
      rw [hfx_eq, hgx]; dsimp [w]; ring
    have hfy_lt_ε : |f x - v| < ε := by
      rw [hfx]
      calc |((q₂ : ℝ) * g x₀ - w) + f 1 * (x - u)|
          ≤ |(q₂ : ℝ) * g x₀ - w| + |f 1| * |x - u| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ |(q₂ : ℝ) * g x₀ - w| + (1 + |f 1|) * |x - u| := by
            gcongr; linarith [abs_nonneg (x - u)]
        _ < |(q₂ : ℝ) * g x₀ - w| + (1 + |f 1|) * δ := by gcongr
        _ = |(q₂ : ℝ) * g x₀ - w| + min ε (ε - |(q₂ : ℝ) * g x₀ - w|) := by
            dsimp [δ]; rw [mul_div_cancel₀ _ (by linarith [abs_nonneg (f 1)])]
        _ ≤ |(q₂ : ℝ) * g x₀ - w| + (ε - |(q₂ : ℝ) * g x₀ - w|) := by
            gcongr; exact min_le_right _ _
        _ = ε := add_sub_cancel _ _
    refine ⟨(x, f x), ?_, rfl⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hx_lt_ε) (by simpa [Real.dist_eq] using hfy_lt_ε)

/-- For any additive homomorphism `f : ℝ →+ ℝ`, the graph `{p : ℝ × ℝ | p.2 = f p.1}` is dense in
`ℝ × ℝ` if and only if `f` is not of the form `x ↦ f 1 * x`. -/
theorem dense_graph_iff_not_forall_eq_mul_one (f : ℝ →+ ℝ) :
    Dense {p : ℝ × ℝ | p.2 = f p.1} ↔ ¬ ∀ x, f x = f 1 * x := by
  constructor
  · intro hd hlin
    have hcl : IsClosed {p : ℝ × ℝ | p.2 = f 1 * p.1} :=
      isClosed_eq continuous_snd (continuous_const.mul continuous_fst)
    have hgraph : {p : ℝ × ℝ | p.2 = f p.1} = {p : ℝ × ℝ | p.2 = f 1 * p.1} := by
      ext p; simp [hlin p.1]
    rw [hgraph] at hd
    have hmem : ((0 : ℝ), (1 : ℝ)) ∈ {p : ℝ × ℝ | p.2 = f 1 * p.1} := by
      rw [← hcl.closure_eq]; exact hd (0, 1)
    change (1 : ℝ) = f 1 * 0 at hmem; norm_num at hmem
  · exact (eq_mul_one_or_dense_graph f).resolve_left

/-! ### Darboux–Ostrowski–Fréchet–Sierpiński Automatic Linearity -/

/-- **Darboux's Upper-Bound Theorem.** If an additive homomorphism `f : ℝ →+ ℝ` is bounded above
by `M` on a non-degenerate open interval `Set.Ioo a b` (`a < b`), then `f x = f 1 * x` for all
`x : ℝ`. -/
theorem eq_mul_one_of_bddAbove_Ioo {f : ℝ →+ ℝ} {a b M : ℝ} (hab : a < b)
    (hbdd : ∀ x ∈ Ioo a b, f x ≤ M) (x : ℝ) : f x = f 1 * x := by
  by_contra hx
  have hnot : ¬ ∀ y, f y = f 1 * y := fun hall ↦ hx (hall x)
  have hd : Dense {p : ℝ × ℝ | p.2 = f p.1} :=
    (dense_graph_iff_not_forall_eq_mul_one f).mpr hnot
  rw [Metric.dense_iff] at hd
  let u : ℝ := (a + b) / 2
  let v : ℝ := M + 2
  let r : ℝ := min ((b - a) / 2) 1
  have hr : 0 < r := lt_min (by linarith) zero_lt_one
  obtain ⟨⟨z, y⟩, hball, hy_eq⟩ := hd (u, v) r hr
  dsimp at hy_eq; subst hy_eq
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hball
  have hz_dist : |z - u| < (b - a) / 2 := by
    have h1 : dist z u < r := hball.1; rw [Real.dist_eq] at h1; exact h1.trans_le (min_le_left _ _)
  have hy_dist : |f z - v| < 1 := by
    have h2 : dist (f z) v < r := hball.2; rw [Real.dist_eq] at h2
    exact h2.trans_le (min_le_right _ _)
  have hz_mem : z ∈ Ioo a b := by
    rw [abs_sub_lt_iff] at hz_dist
    exact ⟨by dsimp [u] at hz_dist; linarith, by dsimp [u] at hz_dist; linarith⟩
  have hfz_le : f z ≤ M := hbdd z hz_mem
  rw [abs_sub_lt_iff] at hy_dist; dsimp [v] at hy_dist; linarith

/-- **Darboux's Lower-Bound Theorem.** If an additive homomorphism `f : ℝ →+ ℝ` is bounded below
by `m` on a non-degenerate open interval `Set.Ioo a b` (`a < b`), then `f x = f 1 * x` for all
`x : ℝ`. -/
theorem eq_mul_one_of_bddBelow_Ioo {f : ℝ →+ ℝ} {a b m : ℝ} (hab : a < b)
    (hbdd : ∀ x ∈ Ioo a b, m ≤ f x) (x : ℝ) : f x = f 1 * x := by
  have hneg := eq_mul_one_of_bddAbove_Ioo (f := -f) (M := -m) hab
    (fun y hy ↦ neg_le_neg (hbdd y hy)) x
  simp only [AddMonoidHom.neg_apply, neg_mul] at hneg
  exact neg_injective hneg

private lemma exists_bddAbove_Ioo_of_continuousAt {f : ℝ →+ ℝ} {x₀ : ℝ}
    (hc : ContinuousAt f x₀) :
    ∃ a b M : ℝ, a < b ∧ ∀ x ∈ Ioo a b, f x ≤ M := by
  have hev := hc.eventually (Metric.ball_mem_nhds (f x₀) zero_lt_one)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨x₀ - δ, x₀ + δ, f x₀ + 1, by linarith, fun x hx ↦ ?_⟩
  rw [mem_Ioo] at hx
  have hdist : dist x x₀ < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hfx : dist (f x) (f x₀) < 1 := hball hdist
  rw [Real.dist_eq, abs_sub_lt_iff] at hfx
  linarith

/-- If an additive homomorphism `f : ℝ →+ ℝ` is continuous at a single point `x₀ : ℝ`, then
`f x = f 1 * x` for all `x : ℝ`. -/
theorem eq_mul_one_of_continuousAt {f : ℝ →+ ℝ} {x₀ : ℝ} (hc : ContinuousAt f x₀) (x : ℝ) :
    f x = f 1 * x := by
  obtain ⟨a, b, M, hab, hbdd⟩ := exists_bddAbove_Ioo_of_continuousAt hc
  exact eq_mul_one_of_bddAbove_Ioo hab hbdd x

/-- **Cauchy's Continuous Additive Functional Equation Theorem.** Every continuous additive
homomorphism `f : ℝ →+ ℝ` satisfies `f x = f 1 * x` for all `x : ℝ`. -/
theorem eq_mul_one_of_continuous {f : ℝ →+ ℝ} (hc : Continuous f) (x : ℝ) :
    f x = f 1 * x :=
  eq_mul_one_of_continuousAt (hc.continuousAt (x := 0)) x

/-- Every monotone additive homomorphism `f : ℝ →+ ℝ` satisfies `f x = f 1 * x` for all `x : ℝ`. -/
theorem eq_mul_one_of_monotone {f : ℝ →+ ℝ} (hm : Monotone f) (x : ℝ) :
    f x = f 1 * x :=
  eq_mul_one_of_bddAbove_Ioo zero_lt_one (fun _ hy ↦ hm hy.2.le) x

/-- Every antitone additive homomorphism `f : ℝ →+ ℝ` satisfies `f x = f 1 * x` for all `x : ℝ`. -/
theorem eq_mul_one_of_antitone {f : ℝ →+ ℝ} (ha : Antitone f) (x : ℝ) :
    f x = f 1 * x :=
  eq_mul_one_of_bddAbove_Ioo zero_lt_one (fun _ hy ↦ ha hy.1.le) x

private lemma exists_bddAbove_Ioo_of_bddAbove_nullMeasurableSet_volume_pos {f : ℝ →+ ℝ} {E : Set ℝ}
    {M : ℝ} (hE : NullMeasurableSet E volume) (hpos : 0 < volume E) (hbdd : ∀ x ∈ E, f x ≤ M) :
    ∃ a b M' : ℝ, a < b ∧ ∀ x ∈ Ioo a b, f x ≤ M' := by
  obtain ⟨a, b, hab, hsub⟩ := exists_Ioo_subset_add_of_volume_pos hE hE hpos hpos
  refine ⟨a, b, 2 * M, hab, fun z hz ↦ ?_⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := hsub hz
  rw [map_add]
  linarith [hbdd x hx, hbdd y hy]

/-- **Ostrowski's Theorem (1929).** If an additive homomorphism `f : ℝ →+ ℝ` (not assumed
measurable) is bounded above on a Lebesgue-measurable set `E ⊆ ℝ` of positive Lebesgue measure, then
`f x = f 1 * x` for all `x : ℝ`. -/
theorem eq_mul_one_of_bddAbove_nullMeasurableSet_volume_pos {f : ℝ →+ ℝ} {E : Set ℝ} {M : ℝ}
    (hE : NullMeasurableSet E volume) (hpos : 0 < volume E) (hbdd : ∀ x ∈ E, f x ≤ M) (x : ℝ) :
    f x = f 1 * x := by
  obtain ⟨a, b, M', hab, hbdd'⟩ :=
    exists_bddAbove_Ioo_of_bddAbove_nullMeasurableSet_volume_pos hE hpos hbdd
  exact eq_mul_one_of_bddAbove_Ioo hab hbdd' x

/-- Symmetric form of Ostrowski's theorem: if an additive homomorphism `f : ℝ →+ ℝ` is bounded
below on a Lebesgue-measurable set `E ⊆ ℝ` of positive Lebesgue measure, then `f x = f 1 * x` for
all `x : ℝ`. -/
theorem eq_mul_one_of_bddBelow_nullMeasurableSet_volume_pos {f : ℝ →+ ℝ} {E : Set ℝ} {m : ℝ}
    (hE : NullMeasurableSet E volume) (hpos : 0 < volume E) (hbdd : ∀ x ∈ E, m ≤ f x) (x : ℝ) :
    f x = f 1 * x := by
  have hneg := eq_mul_one_of_bddAbove_nullMeasurableSet_volume_pos (f := -f) (M := -m) hE hpos
    (fun y hy ↦ neg_le_neg (hbdd y hy)) x
  simp only [AddMonoidHom.neg_apply, neg_mul] at hneg
  exact neg_injective hneg

private lemma exists_measurableSet_volume_pos_bddAbove_of_aemeasurable {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) :
    ∃ E : Set ℝ, ∃ M : ℝ, MeasurableSet E ∧ 0 < volume E ∧ ∀ x ∈ E, f x ≤ M := by
  let g := hf.mk f
  have hg_meas : Measurable g := hf.measurable_mk
  have hfg : f =ᵐ[volume] g := hf.ae_eq_mk
  let N : Set ℝ := toMeasurable volume {x : ℝ | f x ≠ g x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume _
  have hN_zero : volume N = 0 := (measure_toMeasurable _).trans hfg
  have hsub_N : {x : ℝ | f x ≠ g x} ⊆ N := subset_toMeasurable volume _
  let S : ℕ → Set ℝ := fun n ↦ {x : ℝ | g x ≤ n} \ N
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    (measurableSet_le hg_meas measurable_const).diff hN_meas
  have hcov : Nᶜ ⊆ ⋃ n : ℕ, S n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge (g x)
    exact mem_iUnion.mpr ⟨n, hn, hx⟩
  have hNc_inf : volume Nᶜ = ⊤ := by
    have huniv : volume (univ : Set ℝ) = ⊤ := Real.volume_univ
    rw [← union_compl_self N, measure_union disjoint_compl_right hN_meas.compl, hN_zero, zero_add]
      at huniv
    exact huniv
  have hnot_all_zero : ¬ ∀ n : ℕ, volume (S n) = 0 := by
    intro hall
    have h0 : volume (⋃ n : ℕ, S n) = 0 := measure_iUnion_null hall
    have hNc0 : volume Nᶜ = 0 := measure_mono_null hcov h0
    rw [hNc_inf] at hNc0
    exact ENNReal.top_ne_zero hNc0
  push Not at hnot_all_zero
  obtain ⟨n, hn⟩ := hnot_all_zero
  refine ⟨S n, n, hS_meas n, pos_iff_ne_zero.mpr hn, fun x hx ↦ ?_⟩
  have hfx_eq : f x = g x := by by_contra hne; exact hx.2 (hsub_N hne)
  exact hfx_eq ▸ hx.1

/-- **Sierpiński's Theorem (1920).** Every Lebesgue almost-everywhere measurable additive
homomorphism `f : ℝ →+ ℝ` satisfies `f x = f 1 * x` for all `x : ℝ`. -/
theorem eq_mul_one_of_aemeasurable {f : ℝ →+ ℝ} (hf : AEMeasurable f volume) (x : ℝ) :
    f x = f 1 * x := by
  obtain ⟨E, M, hE, hpos, hbdd⟩ := exists_measurableSet_volume_pos_bddAbove_of_aemeasurable hf
  exact eq_mul_one_of_bddAbove_nullMeasurableSet_volume_pos hE.nullMeasurableSet hpos hbdd x

/-- **Fréchet's Theorem (1913).** Every Borel-measurable additive homomorphism `f : ℝ →+ ℝ`
satisfies `f x = f 1 * x` for all `x : ℝ`. -/
theorem eq_mul_one_of_measurable {f : ℝ →+ ℝ} (hf : Measurable f) (x : ℝ) :
    f x = f 1 * x :=
  eq_mul_one_of_aemeasurable hf.aemeasurable x

/-- **Darboux–Ostrowski–Fréchet–Sierpiński Automatic Linearity Equivalence.** For any additive
endomorphism `f : ℝ →+ ℝ`, the following eight regularity conditions are equivalent:
1. `∀ x, f x = f 1 * x` (`ℝ`-linearity);
2. `Continuous f`;
3. `∃ x₀ : ℝ, ContinuousAt f x₀`;
4. `Monotone f ∨ Antitone f`;
5. `∃ a b M : ℝ, a < b ∧ ∀ x ∈ Set.Ioo a b, f x ≤ M` (Darboux interval upper bound);
6. `∃ E : Set ℝ, ∃ M : ℝ, NullMeasurableSet E volume ∧ 0 < volume E ∧ ∀ x ∈ E, f x ≤ M`
   (Ostrowski positive-measure Lebesgue-measurable upper bound);
7. `Measurable f` (Fréchet measurability);
8. `AEMeasurable f volume` (Sierpiński almost-everywhere measurability). -/
theorem addMonoidHom_linear_tfae (f : ℝ →+ ℝ) :
    List.TFAE [
      ∀ x, f x = f 1 * x,
      Continuous f,
      ∃ x₀ : ℝ, ContinuousAt f x₀,
      Monotone f ∨ Antitone f,
      ∃ a b M : ℝ, a < b ∧ ∀ x ∈ Ioo a b, f x ≤ M,
      ∃ E : Set ℝ, ∃ M : ℝ, NullMeasurableSet E volume ∧ 0 < volume E ∧ ∀ x ∈ E, f x ≤ M,
      Measurable f,
      AEMeasurable f volume] := by
  tfae_have 1 → 2 := fun hlin ↦ by
    rw [show (f : ℝ → ℝ) = fun x ↦ f 1 * x from funext hlin]
    exact continuous_const.mul continuous_id
  tfae_have 2 → 3 := fun hc ↦ ⟨0, hc.continuousAt⟩
  tfae_have 3 → 5 := fun ⟨_, hc⟩ ↦ exists_bddAbove_Ioo_of_continuousAt hc
  tfae_have 1 → 4 := fun hlin ↦ by
    rcases le_or_gt 0 (f 1) with hf1 | hf1
    · exact Or.inl fun x y hxy ↦ by rw [hlin x, hlin y]; exact mul_le_mul_of_nonneg_left hxy hf1
    · exact Or.inr fun x y hxy ↦ by rw [hlin x, hlin y]; exact mul_le_mul_of_nonpos_left hxy hf1.le
  tfae_have 4 → 5 := by
    rintro (hmono | hanti)
    · exact ⟨0, 1, f 1, zero_lt_one, fun _ hx ↦ hmono hx.2.le⟩
    · exact ⟨0, 1, f 0, zero_lt_one, fun _ hx ↦ hanti hx.1.le⟩
  tfae_have 5 → 1 := fun ⟨_, _, _, hab, hbdd⟩ x ↦ eq_mul_one_of_bddAbove_Ioo hab hbdd x
  tfae_have 2 → 7 := Continuous.measurable
  tfae_have 7 → 8 := Measurable.aemeasurable
  tfae_have 8 → 6 := fun hae ↦
    let ⟨E, M, hE, hpos, hbdd⟩ := exists_measurableSet_volume_pos_bddAbove_of_aemeasurable hae
    ⟨E, M, hE.nullMeasurableSet, hpos, hbdd⟩
  tfae_have 6 → 5 := fun ⟨_, _, hE, hpos, hbdd⟩ ↦
    exists_bddAbove_Ioo_of_bddAbove_nullMeasurableSet_volume_pos hE hpos hbdd
  tfae_finish

/-! ### Hamel Discontinuous and Non-Measurable Additive Witnesses -/

/-- Extending the `ℚ`-linearly independent pair `(1, √2)` via `LinearMap.exists_extend` yields an
additive homomorphism `f : ℝ →+ ℝ` sending `1` to `0` and `√2` to `1`. -/
theorem exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one :
    ∃ f : ℝ →+ ℝ, f 1 = 0 ∧ f (√2) = 1 := by
  let v : Fin 2 → ℝ := ![1, √2]
  have hli : LinearIndependent ℚ v := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hab' : (a : ℝ) + (b : ℝ) * √2 = 0 := by
      simpa [v, Rat.smul_def] using hab
    by_cases hb : b = 0
    · subst hb
      simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at hab'
      exact ⟨hab', rfl⟩
    · exfalso
      have hsqrt : √2 = ((-a / b : ℚ) : ℝ) := by
        have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
        push_cast
        linarith [eq_div_of_mul_eq hbR (show √2 * (b : ℝ) = -(a : ℝ) by linarith)]
      exact irrational_sqrt_two ⟨-a / b, hsqrt.symm⟩
  let b := Module.Basis.span hli
  let f₀ : Submodule.span ℚ (range v) →ₗ[ℚ] ℝ := b.constr ℚ ![0, 1]
  obtain ⟨F, hF⟩ := f₀.exists_extend
  refine ⟨F.toAddMonoidHom, ?_, ?_⟩
  · have h0 : b 0 = ⟨1, Submodule.subset_span ⟨0, rfl⟩⟩ := by ext; simp [b, v]
    have hf0 : f₀ (b 0) = 0 := by simp [f₀]
    rw [h0] at hf0
    simpa using (LinearMap.congr_fun hF ⟨1, Submodule.subset_span ⟨0, rfl⟩⟩).trans hf0
  · have h1 : b 1 = ⟨√2, Submodule.subset_span ⟨1, rfl⟩⟩ := by ext; simp [b, v]
    have hf1 : f₀ (b 1) = 1 := by simp [f₀]
    rw [h1] at hf1
    simpa using (LinearMap.congr_fun hF ⟨√2, Submodule.subset_span ⟨1, rfl⟩⟩).trans hf1

/-- Every additive homomorphism `f : ℝ →+ ℝ` sending `1` to `0` and `√2` to `1` has dense graph in
`ℝ × ℝ`, is discontinuous at every point of `ℝ`, and is not Lebesgue almost-everywhere
measurable. -/
theorem dense_graph_and_not_continuousAt_and_not_aemeasurable_of_one_sqrt_two {f : ℝ →+ ℝ}
    (hf1 : f 1 = 0) (hfsqrt : f (√2) = 1) :
    Dense {p : ℝ × ℝ | p.2 = f p.1} ∧ (∀ x : ℝ, ¬ ContinuousAt f x) ∧ ¬ AEMeasurable f volume := by
  have hnotlin : ¬ ∀ x, f x = f 1 * x := fun hlin ↦ by
    have h := hlin (√2); rw [hfsqrt, hf1, zero_mul] at h; exact one_ne_zero h
  exact ⟨(dense_graph_iff_not_forall_eq_mul_one f).mpr hnotlin,
    fun x hc ↦ hnotlin (eq_mul_one_of_continuousAt hc),
    fun hm ↦ hnotlin (eq_mul_one_of_aemeasurable hm)⟩

/-- **Hamel Pathological Additive Endomorphism Witness.** There exists an additive homomorphism
`f : ℝ →+ ℝ` sending `1` to `0` and `√2` to `1`, whose graph is dense in `ℝ × ℝ`, which is
discontinuous at every point of `ℝ`, and which is not Lebesgue almost-everywhere measurable. -/
theorem exists_addMonoidHom_dense_graph_and_not_aemeasurable :
    ∃ f : ℝ →+ ℝ, f 1 = 0 ∧ f (√2) = 1 ∧ Dense {p : ℝ × ℝ | p.2 = f p.1} ∧
      (∀ x : ℝ, ¬ ContinuousAt f x) ∧ ¬ AEMeasurable f volume := by
  obtain ⟨f, hf1, hfsqrt⟩ := exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one
  exact ⟨f, hf1, hfsqrt,
    dense_graph_and_not_continuousAt_and_not_aemeasurable_of_one_sqrt_two hf1 hfsqrt⟩

/-! ### Jensen, Exponential, Logarithmic, and Multiplicative Cauchy Equations -/

/-- **Jensen's Midpoint Functional Equation (Almost-Everywhere Measurable Classification).** A map
`f : ℝ → ℝ` is Lebesgue almost-everywhere measurable and satisfies
`f ((x + y) / 2) = (f x + f y) / 2` for all `x, y : ℝ` if and only if `f` is affine
(`f x = a * x + b`). -/
theorem jensen_midpoint_aemeasurable_iff {f : ℝ → ℝ} :
    (AEMeasurable f volume ∧ ∀ x y : ℝ, f ((x + y) / 2) = (f x + f y) / 2) ↔
      ∃ a b : ℝ, ∀ x : ℝ, f x = a * x + b := by
  constructor
  · rintro ⟨hf_meas, hmid⟩
    let b : ℝ := f 0
    let φ : ℝ →+ ℝ :=
      { toFun := fun x ↦ f x - b
        map_zero' := sub_self b
        map_add' := fun x y ↦ by
          have h1 := hmid (x + y) 0
          have h2 := hmid x y
          have hxy : (x + y + 0) / 2 = (x + y) / 2 := by ring
          rw [hxy, h2] at h1
          dsimp [b]
          linarith }
    have hφ_meas : AEMeasurable φ volume := hf_meas.sub_const b
    refine ⟨φ 1, b, fun x ↦ ?_⟩
    have hx := eq_mul_one_of_aemeasurable hφ_meas x
    change f x - b = φ 1 * x at hx
    linarith
  · rintro ⟨a, b, hlin⟩
    have hfeq : f = fun x ↦ a * x + b := funext hlin
    rw [hfeq]
    refine ⟨((measurable_const.mul measurable_id).add measurable_const).aemeasurable, fun x y ↦ ?_⟩
    ring

/-- **Jensen's Midpoint Functional Equation (Continuous Classification).** A map `f : ℝ → ℝ` is
continuous and satisfies `f ((x + y) / 2) = (f x + f y) / 2` for all `x, y : ℝ` if and only if
`f` is affine (`f x = a * x + b`). -/
theorem jensen_midpoint_continuous_iff {f : ℝ → ℝ} :
    (Continuous f ∧ ∀ x y : ℝ, f ((x + y) / 2) = (f x + f y) / 2) ↔
      ∃ a b : ℝ, ∀ x : ℝ, f x = a * x + b := by
  constructor
  · rintro ⟨hfc, hmid⟩
    exact jensen_midpoint_aemeasurable_iff.mp ⟨hfc.measurable.aemeasurable, hmid⟩
  · rintro ⟨a, b, hlin⟩
    have hfeq : f = fun x ↦ a * x + b := funext hlin
    rw [hfeq]
    refine ⟨(continuous_const.mul continuous_id).add continuous_const, fun x y ↦ ?_⟩
    ring

/-- **Exponential Cauchy Functional Equation (Almost-Everywhere Measurable Classification).** A map
`f : ℝ → ℝ` is Lebesgue almost-everywhere measurable and satisfies `f (x + y) = f x * f y` for all
`x, y : ℝ` if and only if either `f` is identically `0` or `f x = Real.exp (c * x)` for some
constant `c : ℝ`. -/
theorem exp_cauchy_aemeasurable_iff {f : ℝ → ℝ} :
    (AEMeasurable f volume ∧ ∀ x y : ℝ, f (x + y) = f x * f y) ↔
      (∀ x : ℝ, f x = 0) ∨ ∃ c : ℝ, ∀ x : ℝ, f x = Real.exp (c * x) := by
  constructor
  · rintro ⟨hf_meas, hmul⟩
    by_cases hall0 : ∀ x : ℝ, f x = 0
    · exact Or.inl hall0
    · right
      push Not at hall0
      obtain ⟨x₀, hx₀⟩ := hall0
      have hfpos : ∀ x : ℝ, 0 < f x := fun x ↦ by
        have hsq : f x = f (x / 2) * f (x / 2) := by
          rw [← hmul, add_halves]
        have hnn : 0 ≤ f x := by
          rw [hsq]
          exact mul_self_nonneg _
        refine lt_of_le_of_ne hnn fun h0 ↦ hx₀ ?_
        have hprod := hmul x (x₀ - x)
        rw [add_sub_cancel, ← h0, zero_mul] at hprod
        exact hprod
      let φ : ℝ →+ ℝ :=
        { toFun := fun x ↦ Real.log (f x)
          map_zero' := by
            have h1 : f 0 = 1 := by
              have h00 := hmul 0 0
              rw [add_zero] at h00
              exact mul_right_cancel₀ (hfpos 0).ne' (by linarith)
            rw [h1, Real.log_one]
          map_add' := fun x y ↦ by
            rw [hmul, Real.log_mul (hfpos x).ne' (hfpos y).ne'] }
      have hφ_meas : AEMeasurable φ volume := Real.measurable_log.comp_aemeasurable hf_meas
      refine ⟨φ 1, fun x ↦ ?_⟩
      have hx := eq_mul_one_of_aemeasurable hφ_meas x
      change Real.log (f x) = φ 1 * x at hx
      rw [← hx, Real.exp_log (hfpos x)]
  · rintro (hz | ⟨c, hc⟩)
    · have hfeq : f = fun _ ↦ (0 : ℝ) := funext hz
      rw [hfeq]
      exact ⟨measurable_const.aemeasurable, fun _ _ ↦ by simp⟩
    · refine ⟨?_, fun x y ↦ ?_⟩
      · have hfeq : f = fun x ↦ Real.exp (c * x) := funext hc
        rw [hfeq]
        exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aemeasurable
      · rw [hc (x + y), hc x, hc y, mul_add, Real.exp_add]

/-- **Exponential Cauchy Functional Equation (Continuous Classification).** A map `f : ℝ → ℝ` is
continuous and satisfies `f (x + y) = f x * f y` for all `x, y : ℝ` if and only if either `f` is
identically `0` or `f x = Real.exp (c * x)` for some constant `c : ℝ`. -/
theorem exp_cauchy_continuous_iff {f : ℝ → ℝ} :
    (Continuous f ∧ ∀ x y : ℝ, f (x + y) = f x * f y) ↔
      (∀ x : ℝ, f x = 0) ∨ ∃ c : ℝ, ∀ x : ℝ, f x = Real.exp (c * x) := by
  constructor
  · rintro ⟨hfc, hmul⟩
    exact exp_cauchy_aemeasurable_iff.mp ⟨hfc.measurable.aemeasurable, hmul⟩
  · rintro (hz | ⟨c, hc⟩)
    · have hfeq : f = fun _ ↦ (0 : ℝ) := funext hz
      rw [hfeq]
      exact ⟨continuous_const, fun _ _ ↦ by simp⟩
    · refine ⟨?_, fun x y ↦ ?_⟩
      · have hfeq : f = fun x ↦ Real.exp (c * x) := funext hc
        rw [hfeq]
        exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
      · rw [hc (x + y), hc x, hc y, mul_add, Real.exp_add]

private lemma quasiMeasurePreserving_exp_restrict_Ioi :
    QuasiMeasurePreserving Real.exp volume (volume.restrict (Ioi 0)) := by
  refine ⟨Real.measurable_exp.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  have hpre : Real.exp ⁻¹' s = Real.log '' (s ∩ Ioi 0) := by
    ext t
    simp only [mem_preimage, mem_image, mem_inter_iff, mem_Ioi]
    exact ⟨fun ht ↦ ⟨Real.exp t, ⟨ht, Real.exp_pos t⟩, Real.log_exp t⟩,
      fun ⟨x, ⟨hxs, hxpos⟩, hxt⟩ ↦ by rwa [← hxt, Real.exp_log hxpos]⟩
  rw [Measure.map_apply Real.measurable_exp hs, hpre]
  have hs' : MeasurableSet (s ∩ Ioi 0) := hs.inter measurableSet_Ioi
  have hderiv : ∀ x ∈ s ∩ Ioi 0, HasDerivWithinAt Real.log x⁻¹ (s ∩ Ioi 0) x :=
    fun x hx ↦ (Real.hasDerivAt_log hx.2.ne').hasDerivWithinAt
  have hinj : InjOn Real.log (s ∩ Ioi 0) := Real.log_injOn_pos.mono inter_subset_right
  have hlint := lintegral_image_eq_lintegral_abs_deriv_mul hs' hderiv hinj 1
  simp only [Pi.one_apply, lintegral_one, mul_one, Measure.restrict_apply_univ] at hlint
  rw [hlint]
  have hzero : volume.restrict (s ∩ Ioi 0) = 0 := by
    rw [Measure.restrict_eq_zero]
    rwa [Measure.restrict_apply hs] at hs0
  simp [hzero]

/-- **Logarithmic Cauchy Functional Equation (Almost-Everywhere Measurable Classification).** A map
`f : ℝ → ℝ` is almost-everywhere measurable on `(0, ∞)` and satisfies `f (x * y) = f x + f y` for
all `x > 0` and `y > 0` if and only if there exists `c : ℝ` such that `f x = c * Real.log x` for
all `x > 0`. -/
theorem log_cauchy_aemeasurable_iff {f : ℝ → ℝ} :
    (AEMeasurable f (volume.restrict (Ioi 0)) ∧
        ∀ x y : ℝ, 0 < x → 0 < y → f (x * y) = f x + f y) ↔
      ∃ c : ℝ, ∀ x : ℝ, 0 < x → f x = c * Real.log x := by
  constructor
  · rintro ⟨hfm, hmul⟩
    let φ : ℝ →+ ℝ :=
      { toFun := fun t ↦ f (Real.exp t)
        map_zero' := by
          have h11 := hmul 1 1 zero_lt_one zero_lt_one
          rw [mul_one] at h11
          rw [Real.exp_zero]
          linarith
        map_add' := fun s t ↦ by
          rw [Real.exp_add, hmul (Real.exp s) (Real.exp t) (Real.exp_pos s) (Real.exp_pos t)] }
    have hφ_meas : AEMeasurable φ volume :=
      hfm.comp_quasiMeasurePreserving quasiMeasurePreserving_exp_restrict_Ioi
    refine ⟨φ 1, fun x hx ↦ ?_⟩
    have h := eq_mul_one_of_aemeasurable hφ_meas (Real.log x)
    change f (Real.exp (Real.log x)) = φ 1 * Real.log x at h
    rwa [Real.exp_log hx] at h
  · rintro ⟨c, hc⟩
    refine ⟨?_, fun x y hx hy ↦ ?_⟩
    · have hae : f =ᵐ[volume.restrict (Ioi 0)] fun x ↦ c * Real.log x :=
        (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ hc x hx)
      exact ((measurable_const.mul Real.measurable_log).aemeasurable).congr hae.symm
    · rw [hc (x * y) (mul_pos hx hy), hc x hx, hc y hy, Real.log_mul hx.ne' hy.ne', mul_add]

/-- **Logarithmic Cauchy Functional Equation (Continuous Classification on `(0, ∞)`).** A map
`f : ℝ → ℝ` is continuous on `Set.Ioi 0` and satisfies `f (x * y) = f x + f y` for all `x > 0` and
`y > 0` if and only if there exists `c : ℝ` such that `f x = c * Real.log x` for all `x > 0`. -/
theorem log_cauchy_continuousOn_iff {f : ℝ → ℝ} :
    (ContinuousOn f (Ioi 0) ∧ ∀ x y : ℝ, 0 < x → 0 < y → f (x * y) = f x + f y) ↔
      ∃ c : ℝ, ∀ x : ℝ, 0 < x → f x = c * Real.log x := by
  constructor
  · rintro ⟨hfc, hmul⟩
    exact log_cauchy_aemeasurable_iff.mp ⟨hfc.aemeasurable measurableSet_Ioi, hmul⟩
  · rintro ⟨c, hc⟩
    refine ⟨?_, fun x y hx hy ↦ ?_⟩
    · exact (continuousOn_const.mul (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)).congr
        fun x hx ↦ hc x hx
    · rw [hc (x * y) (mul_pos hx hy), hc x hx, hc y hy, Real.log_mul hx.ne' hy.ne', mul_add]

/-- **Multiplicative Cauchy Functional Equation on `ℝˣ` (Measurable Classification).** A group
endomorphism `g : ℝˣ →* ℝˣ` has Borel-measurable zero-extended profile on `ℝ` if and only if there
exists `c : ℝ` such that either `(g u : ℝ) = |(u : ℝ)| ^ c` for all `u : ℝˣ` (even power
character) or `(g u : ℝ) = Real.sign (u : ℝ) * |(u : ℝ)| ^ c` for all `u : ℝˣ` (signed power
character). -/
theorem mulHom_real_units_measurable_iff {g : ℝˣ →* ℝˣ} :
    Measurable (fun x : ℝ ↦ if hx : x = 0 then (0 : ℝ) else (g (Units.mk0 x hx) : ℝ)) ↔
      ∃ c : ℝ, (∀ u : ℝˣ, (g u : ℝ) = |(u : ℝ)| ^ c) ∨
        (∀ u : ℝˣ, (g u : ℝ) = Real.sign (u : ℝ) * |(u : ℝ)| ^ c) := by
  constructor
  · intro hG
    let φ : ℝ →+ ℝ :=
      { toFun := fun t ↦ Real.log |(g (Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) : ℝ)|
        map_zero' := by
          have hmk1 : Units.mk0 (Real.exp 0) (Real.exp_ne_zero 0) = 1 := by ext; simp
          rw [hmk1, map_one, Units.val_one, abs_one, Real.log_one]
        map_add' := fun s t ↦ by
          have hmk : Units.mk0 (Real.exp (s + t)) (Real.exp_ne_zero (s + t)) =
              Units.mk0 (Real.exp s) (Real.exp_ne_zero s) *
                Units.mk0 (Real.exp t) (Real.exp_ne_zero t) := by ext; simp [Real.exp_add]
          rw [hmk, map_mul, Units.val_mul, abs_mul,
            Real.log_mul (abs_ne_zero.mpr (Units.ne_zero _)) (abs_ne_zero.mpr (Units.ne_zero _))] }
    have hφ_eq : (φ : ℝ → ℝ) = fun t ↦ Real.log |((fun x : ℝ ↦
        if hx : x = 0 then (0 : ℝ) else (g (Units.mk0 x hx) : ℝ)) (Real.exp t))| := by
      ext t; simp [φ, Real.exp_ne_zero t]
    have hφ_meas : Measurable φ := by
      rw [hφ_eq]
      exact Real.measurable_log.comp (continuous_abs.measurable.comp (hG.comp Real.measurable_exp))
    let c : ℝ := φ 1
    have habs_pos : ∀ u : ℝˣ, 0 < (u : ℝ) → (g u : ℝ) = |(u : ℝ)| ^ c := by
      intro u hu
      have hu_eq : u = Units.mk0 (Real.exp (Real.log (u : ℝ) / 2))
          (Real.exp_ne_zero _) * Units.mk0 (Real.exp (Real.log (u : ℝ) / 2))
          (Real.exp_ne_zero _) := by
        ext
        simp only [Units.val_mul, Units.val_mk0, ← Real.exp_add, add_halves, Real.exp_log hu]
      have hg_pos : 0 < (g u : ℝ) := by
        rw [hu_eq, map_mul, Units.val_mul]
        exact mul_self_pos.mpr (Units.ne_zero _)
      have hlog := eq_mul_one_of_measurable hφ_meas (Real.log (u : ℝ))
      have hmk_exp : Units.mk0 (Real.exp (Real.log (u : ℝ))) (Real.exp_ne_zero _) = u := by
        ext; simp [Real.exp_log hu]
      change Real.log |(g (Units.mk0 (Real.exp (Real.log (u : ℝ))) _) : ℝ)| =
        c * Real.log (u : ℝ) at hlog
      rw [hmk_exp, abs_of_pos hg_pos] at hlog
      calc (g u : ℝ)
          = Real.exp (Real.log (g u : ℝ)) := (Real.exp_log hg_pos).symm
        _ = Real.exp (c * Real.log (u : ℝ)) := by rw [hlog]
        _ = (u : ℝ) ^ c := by rw [Real.rpow_def_of_pos hu, mul_comm]
        _ = |(u : ℝ)| ^ c := by rw [abs_of_pos hu]
    have hneg_one_sq : g (-1) * g (-1) = 1 := by
      rw [← map_mul, neg_one_mul, neg_neg, map_one]
    have hneg_one : (g (-1) : ℝ) = 1 ∨ (g (-1) : ℝ) = -1 := by
      have hsq : ((g (-1) : ℝ)) ^ 2 = 1 := by
        simpa [sq] using congrArg (Units.val : ℝˣ → ℝ) hneg_one_sq
      exact sq_eq_one_iff.mp hsq
    refine ⟨c, ?_⟩
    rcases hneg_one with hg1 | hg1
    · left
      intro u
      rcases lt_or_gt_of_ne u.ne_zero with hu | hu
      · have hpos : 0 < ((-u : ℝˣ) : ℝ) := by simp [hu]
        have hu_neg : g u = g (-1) * g (-u) := by rw [← map_mul]; congr 1; ext; simp
        calc (g u : ℝ)
            = (g (-1) : ℝ) * (g (-u) : ℝ) := by rw [hu_neg, Units.val_mul]
          _ = |(u : ℝ)| ^ c := by simp [hg1, habs_pos (-u) hpos]
      · exact habs_pos u hu
    · right
      intro u
      rcases lt_or_gt_of_ne u.ne_zero with hu | hu
      · have hpos : 0 < ((-u : ℝˣ) : ℝ) := by simp [hu]
        have hu_neg : g u = g (-1) * g (-u) := by rw [← map_mul]; congr 1; ext; simp
        calc (g u : ℝ)
            = (g (-1) : ℝ) * (g (-u) : ℝ) := by rw [hu_neg, Units.val_mul]
          _ = -1 * |((-u : ℝˣ) : ℝ)| ^ c := by rw [hg1, habs_pos (-u) hpos]
          _ = Real.sign (u : ℝ) * |(u : ℝ)| ^ c := by rw [Real.sign_of_neg hu]; simp
      · rw [habs_pos u hu, Real.sign_of_pos hu, one_mul]
  · rintro ⟨c, hpos | hsign⟩
    · have hG_eq : (fun x : ℝ ↦ if hx : x = 0 then (0 : ℝ) else (g (Units.mk0 x hx) : ℝ)) =
          fun x : ℝ ↦ if x = 0 then (0 : ℝ) else |x| ^ c := by
        ext x; by_cases hx : x = 0 <;> simp [hx, hpos]
      rw [hG_eq]
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        (continuous_abs.measurable.pow_const c)
    · have hG_eq : (fun x : ℝ ↦ if hx : x = 0 then (0 : ℝ) else (g (Units.mk0 x hx) : ℝ)) =
          fun x : ℝ ↦ if x = 0 then (0 : ℝ) else Real.sign x * |x| ^ c := by
        ext x; by_cases hx : x = 0 <;> simp [hx, hsign]
      rw [hG_eq]
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        (TauCeti.measurable_real_sign.mul (continuous_abs.measurable.pow_const c))

end Real

namespace TauCeti

/-! ### Explicit Structure of Real Unit Power-Class Groups -/

/-- For odd `n`, every nonzero real number is an `n`-th power, so `powerSubgroup ℝˣ n = ⊤`. -/
theorem powerSubgroup_real_units_of_odd {n : ℕ} (ho : Odd n) :
    powerSubgroup ℝˣ n = ⊤ := by
  rw [eq_top_iff]
  intro u _
  rw [mem_powerSubgroup_iff]
  obtain ⟨k, rfl⟩ := ho
  rcases lt_or_gt_of_ne u.ne_zero with hu | hu
  · have hneg : 0 < -(u : ℝ) := neg_pos.mpr hu
    let r : ℝ := -((-(u : ℝ)) ^ ((2 * k + 1 : ℕ)⁻¹ : ℝ))
    have hr0 : r ≠ 0 := neg_ne_zero.mpr (Real.rpow_pos_of_pos hneg _).ne'
    refine ⟨Units.mk0 r hr0, Units.ext ?_⟩
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, r]
    rw [Odd.neg_pow ⟨k, rfl⟩, Real.rpow_inv_natCast_pow hneg.le (by omega), neg_neg]
  · let r : ℝ := (u : ℝ) ^ ((2 * k + 1 : ℕ)⁻¹ : ℝ)
    have hrpos : 0 < r := Real.rpow_pos_of_pos hu _
    refine ⟨Units.mk0 r hrpos.ne', Units.ext ?_⟩
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, r]
    exact Real.rpow_inv_natCast_pow hu.le (by omega)

/-- For odd `n`, the `n`-th power-class quotient `powerClassQuotient ℝˣ n` is a subsingleton. -/
theorem subsingleton_powerClassQuotient_real_of_odd {n : ℕ} (ho : Odd n) :
    Subsingleton (powerClassQuotient ℝˣ n) :=
  Subsingleton.intro fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦
    QuotientGroup.eq.mpr (by rw [powerSubgroup_real_units_of_odd ho]; trivial)

/-- For odd `n`, the `n`-th power-class quotient `powerClassQuotient ℝˣ n` has cardinality `1`. -/
theorem natCard_powerClassQuotient_real_of_odd {n : ℕ} (ho : Odd n) :
    Nat.card (powerClassQuotient ℝˣ n) = 1 := by
  have : Subsingleton (powerClassQuotient ℝˣ n) := subsingleton_powerClassQuotient_real_of_odd ho
  exact Nat.card_unique

/-- For nonzero even `n`, the `n`-th powers of `ℝˣ` are precisely the strictly positive real units
`Units.posSubgroup ℝ`. -/
theorem powerSubgroup_real_units_of_even {n : ℕ} (he : Even n) (hn : n ≠ 0) :
    powerSubgroup ℝˣ n = Units.posSubgroup ℝ := by
  ext u
  rw [mem_powerSubgroup_iff, Units.mem_posSubgroup]
  constructor
  · rintro ⟨v, rfl⟩
    simp only [Units.val_pow_eq_pow_val]
    exact he.pow_pos v.ne_zero
  · intro hu
    let r : ℝ := (u : ℝ) ^ ((n : ℝ)⁻¹)
    have hrpos : 0 < r := Real.rpow_pos_of_pos hu _
    refine ⟨Units.mk0 r hrpos.ne', Units.ext ?_⟩
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, r]
    exact Real.rpow_inv_natCast_pow hu.le hn

/-- For nonzero even `n`, two real units `u, v : ℝˣ` have the same `n`-th power class if and only if
they have the same sign, i.e., `0 < (u : ℝ) * (v : ℝ)`. -/
theorem powerClassHom_real_eq_iff_mul_pos {n : ℕ} (he : Even n) (hn : n ≠ 0) {u v : ℝˣ} :
    powerClassHom ℝˣ n u = powerClassHom ℝˣ n v ↔ 0 < (u : ℝ) * (v : ℝ) := by
  rw [powerClassHom_apply, powerClassHom_apply, QuotientGroup.eq,
    powerSubgroup_real_units_of_even he hn, Units.mem_posSubgroup, Units.val_mul,
    Units.val_inv_eq_inv_val]
  rcases lt_or_gt_of_ne u.ne_zero with hu | hu <;>
    rcases lt_or_gt_of_ne v.ne_zero with hv | hv
  · exact ⟨fun _ ↦ mul_pos_of_neg_of_neg hu hv,
      fun _ ↦ mul_pos_of_neg_of_neg (inv_lt_zero.mpr hu) hv⟩
  · exact ⟨fun h ↦ absurd h
        (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr hu).le hv.le)),
      fun h ↦ absurd h (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hu.le hv.le))⟩
  · exact ⟨fun h ↦ absurd h
        (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hu).le hv.le)),
      fun h ↦ absurd h (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hu.le hv.le))⟩
  · exact ⟨fun _ ↦ mul_pos hu hv, fun _ ↦ mul_pos (inv_pos.mpr hu) hv⟩

/-- **Sign Isomorphism for Even Real Unit Power Classes.** For nonzero even `n`, the `n`-th
power-class group `powerClassQuotient ℝˣ n` is canonically isomorphic to the sign group `ℤˣ`,
sending `QuotientGroup.mk u` to `1` when `0 < (u : ℝ)` and to `-1` when `(u : ℝ) < 0`. -/
noncomputable def powerClassQuotientRealEvenMulEquiv {n : ℕ} (he : Even n) (hn : n ≠ 0) :
    powerClassQuotient ℝˣ n ≃* ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq (powerSubgroup_real_units_of_even he hn)).trans
    (Units.signEquiv ℝ)

/-- Definitional unfolding of `TauCeti.powerClassQuotientRealEvenMulEquiv`. -/
theorem powerClassQuotientRealEvenMulEquiv_def {n : ℕ} (he : Even n) (hn : n ≠ 0) :
    powerClassQuotientRealEvenMulEquiv he hn =
      (QuotientGroup.quotientMulEquivOfEq (powerSubgroup_real_units_of_even he hn)).trans
        (Units.signEquiv ℝ) :=
  rfl

/-- Forward evaluation of `TauCeti.powerClassQuotientRealEvenMulEquiv` on a unit coset: `1` if
`0 < (u : ℝ)` and `-1` otherwise. -/
@[simp, grind =]
theorem powerClassQuotientRealEvenMulEquiv_apply {n : ℕ} (he : Even n) (hn : n ≠ 0) (u : ℝˣ) :
    powerClassQuotientRealEvenMulEquiv he hn (QuotientGroup.mk u) =
      if (0 : ℝ) < u then 1 else -1 := by
  rw [powerClassQuotientRealEvenMulEquiv_def, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  split_ifs with hu
  · exact (Units.signEquiv_mk_eq_one_iff u).mpr hu
  · have huneg : (u : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hu) u.ne_zero
    exact (Units.signEquiv_mk_eq_neg_one_iff u).mpr huneg

/-- Inverse evaluation of `TauCeti.powerClassQuotientRealEvenMulEquiv` sending `s : ℤˣ` to the
power class of `(s : ℝ)`. -/
@[simp, grind =]
theorem powerClassQuotientRealEvenMulEquiv_symm_apply {n : ℕ} (he : Even n) (hn : n ≠ 0)
    (s : ℤˣ) :
    (powerClassQuotientRealEvenMulEquiv he hn).symm s =
      QuotientGroup.mk (Units.map (Int.castRingHom ℝ).toMonoidHom s) := by
  apply (powerClassQuotientRealEvenMulEquiv he hn).injective
  rw [MulEquiv.apply_symm_apply, powerClassQuotientRealEvenMulEquiv_apply]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- For nonzero even `n`, the `n`-th power-class quotient `powerClassQuotient ℝˣ n` has cardinality
`2` (recovering the even branch of `TauCeti.card_powerClasses_real` directly from the explicit sign
isomorphism). -/
theorem natCard_powerClassQuotient_real_of_even {n : ℕ} (he : Even n) (hn : n ≠ 0) :
    Nat.card (powerClassQuotient ℝˣ n) = 2 := by
  rw [Nat.card_congr (powerClassQuotientRealEvenMulEquiv he hn).toEquiv]
  simp

end TauCeti
