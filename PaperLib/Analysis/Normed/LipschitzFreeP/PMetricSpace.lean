module

public import PaperLib.Analysis.NormedSpace.QuasiBanachConvexity
public import PaperLib.Analysis.MetricMeasure.QuasiMetric

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# `p`-Metric Spaces, `p`-Banach Spaces, and Distance-Lipschitz Constants

This module develops the foundational metric and quasi-Banach predicates underlying the
theory of Lipschitz-free `p`-spaces (`0 < p ≤ 1`):
1. **`p`-metric spaces** (`PaperLib.Metric.IsPMetric`): symmetric point-separating nonnegative
   distance functions `d : M → M → ℝ` satisfying the `p`-triangle inequality
   `d x z ^ p ≤ d x y ^ p + d y z ^ p`, their characterization via the `1`-quasi-metric `d ^ p`,
   induced `2 ^ (1 / p - 1)`-quasi-metric structure, exponent monotonicity (`0 < p' ≤ p`),
   embedding of ordinary metric spaces (`IsPMetric.of_metricSpace`), subtype restriction
   (`IsPMetric.restrict`), and the associated snowflaked metric space `IsPMetric.toMetricSpace`
   with distance `d x y ^ p` (defined as an explicit `noncomputable def`, never a global instance).
2. **`p`-Banach spaces over `ℝ`** (`PaperLib.NormedSpace.IsPBanachSpace`): real vector spaces
   equipped with a faithful, `ℝ`-homogeneous, `p`-subadditive norm that are sequentially
   quasi-complete (`IsQuasiComplete`), together with the induced `2 ^ (1 / p - 1)`-quasi-norm,
   exponent monotonicity (`IsPSubadditiveNorm.mono`, `IsPBanachSpace.mono`), embedding of real
   Banach spaces (`IsPBanachSpace.of_normedSpace`), the translation-invariant `p`-metric
   `(x, y) ↦ ‖x - y‖` (`IsPBanachSpace.isPMetric_dist`), and the complete metric space
   `IsPBanachSpace.metricSpaceRpow` with distance `‖x - y‖ ^ p`
   (`IsPBanachSpace.completeSpace_metricSpaceRpow`).
3. **Minimal distance-Lipschitz constants** (`PaperLib.MeasureTheory.QuasiMetric.*`):
   extension calculus for `minDistLipschitzConst` (`PaperLib.Analysis.MetricMeasure.QuasiMetric`)
   including upper bounds without assuming `dX ≥ 0` in `dist_le_minDistLipschitzConst_mul` and
   `isDistLipschitzWith_minDistLipschitzConst_of_exists`, `≤ K` characterization, vanishing on
   non-Lipschitz and constant maps, submultiplicativity under composition, and exact evaluation
   `minDistLipschitzConst dX dX id = 1` on nontrivial point-separating spaces.
4. **Nontrivial positive and negative witnesses**: `(ℝ, dist)` and `(ℝ, |· - ·| ^ (1 / p))` vs
   `(x - y) ^ 2` (`p > 1 / 2` and `p = 1`) and `0` for `IsPMetric`, and `ℝ`, `EllHalfTwo`
   ($\ell^{1/2}_2$ at `p = 1 / 2` vs `p > 1 / 2`), and the incomplete real normed space
   `c00LpTop` ($c_{00}(\mathbb{N}, \mathbb{R}) \subset \ell^\infty(\mathbb{N}, \mathbb{R})$) for
   `IsPBanachSpace`.

## Main definitions

* `PaperLib.Metric.IsPMetric`, `PaperLib.Metric.IsPMetric.toMetricSpace`
* `PaperLib.NormedSpace.IsPBanachSpace`, `PaperLib.NormedSpace.IsPBanachSpace.metricSpaceRpow`,
  `PaperLib.NormedSpace.c00LpTop`

## Main results

* `PaperLib.Metric.isPMetric_iff_isQuasiMetric_rpow`, `PaperLib.Metric.IsPMetric.isQuasiMetric`,
  `PaperLib.Metric.IsPMetric.mono`, `PaperLib.Metric.IsPMetric.of_metricSpace`,
  `PaperLib.Metric.isPMetric_one_iff`, `PaperLib.Metric.IsPMetric.comp_injective`,
  `PaperLib.Metric.IsPMetric.restrict`, `PaperLib.Metric.IsPMetric.toMetricSpace_dist`
* `PaperLib.NormedSpace.IsPSubadditiveNorm.mono`,
  `PaperLib.NormedSpace.IsPBanachSpace.isQuasiNorm`, `PaperLib.NormedSpace.IsPBanachSpace.mono`,
  `PaperLib.NormedSpace.IsPBanachSpace.of_normedSpace`,
  `PaperLib.NormedSpace.IsPBanachSpace.isPMetric_dist`,
  `PaperLib.NormedSpace.IsPBanachSpace.completeSpace_metricSpaceRpow`
* `PaperLib.MeasureTheory.QuasiMetric.dist_le_minDistLipschitzConst_mul`,
  `PaperLib.MeasureTheory.QuasiMetric.isDistLipschitzWith_minDistLipschitzConst_of_exists`,
  `PaperLib.MeasureTheory.QuasiMetric.minDistLipschitzConst_le_iff`,
  `PaperLib.MeasureTheory.QuasiMetric.minDistLipschitzConst_comp_le`,
  `PaperLib.MeasureTheory.QuasiMetric.minDistLipschitzConst_id_eq_one`

## References

* F. Albiac, J. L. Ansorena, M. Cúth, and M. Doucha, *Lipschitz free p-spaces for 0 < p < 1*,
  Israel J. Math. **240** (2020), no. 1, 65–98, DOI `10.1007/s11856-020-2061-5`.
* F. Albiac, J. L. Ansorena, M. Cúth, and M. Doucha, *Embeddability of `ℓ_p` and bases in
  Lipschitz free p-spaces for `0 < p ≤ 1`*, J. Funct. Anal. **278** (2020), no. 4, 108354,
  DOI `10.1016/j.jfa.2019.108354`.
* N. J. Kalton, N. T. Peck, and J. W. Roberts, *An F-space Sampler*, Cambridge Univ. Press, 1984,
  DOI `10.1017/cbo9780511662447`.
* Marek Cúth, Tomáš Raunig, *Canonical embedding of Lipschitz-free $p$-spaces*, arXiv:2311.02920
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Set
open scoped ENNReal NNReal Topology lp

/-! ### 1. `p`-Metric Spaces (`PaperLib.Metric.IsPMetric`) -/

namespace PaperLib.Metric

section PMetricDefs

/-- Predicate asserting that `d : M → M → ℝ` is a *`p`-metric* (`0 < p ≤ 1`) on `M`:
`0 < p ≤ 1`, `d` is nonnegative, separates points (`d x y = 0 ↔ x = y`), is symmetric, and
satisfies the `p`-triangle inequality `d x z ^ p ≤ d x y ^ p + d y z ^ p`. -/
def IsPMetric (p : ℝ) {M : Type*} (d : M → M → ℝ) : Prop :=
  0 < p ∧ p ≤ 1 ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ^ p ≤ d x y ^ p + d y z ^ p

theorem isPMetric_def (p : ℝ) {M : Type*} (d : M → M → ℝ) :
    IsPMetric p d =
      (0 < p ∧ p ≤ 1 ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ^ p ≤ d x y ^ p + d y z ^ p) := by rfl

@[grind =]
theorem isPMetric_iff {p : ℝ} {M : Type*} {d : M → M → ℝ} :
    IsPMetric p d ↔
      0 < p ∧ p ≤ 1 ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ^ p ≤ d x y ^ p + d y z ^ p := by rfl

variable {p : ℝ} {M : Type*} {d : M → M → ℝ}

/-- The exponent `p` of a `p`-metric is strictly positive. -/
theorem IsPMetric.pos (h : IsPMetric p d) : 0 < p := h.1

/-- The exponent `p` of a `p`-metric satisfies `p ≤ 1`. -/
theorem IsPMetric.le_one (h : IsPMetric p d) : p ≤ 1 := h.2.1

/-- Every `p`-metric is nonnegative. -/
theorem IsPMetric.nonneg (h : IsPMetric p d) (x y : M) : 0 ≤ d x y := h.2.2.1 x y

/-- Point-separation of a `p`-metric: `d x y = 0 ↔ x = y`. -/
theorem IsPMetric.eq_zero_iff (h : IsPMetric p d) {x y : M} : d x y = 0 ↔ x = y :=
  h.2.2.2.1 x y

/-- Self-distance vanishes in a `p`-metric: `d x x = 0`. -/
theorem IsPMetric.self (h : IsPMetric p d) (x : M) : d x x = 0 :=
  h.eq_zero_iff.mpr rfl

/-- Symmetry of a `p`-metric: `d x y = d y x`. -/
theorem IsPMetric.symm (h : IsPMetric p d) (x y : M) : d x y = d y x :=
  h.2.2.2.2.1 x y

/-- The `p`-triangle inequality `d x z ^ p ≤ d x y ^ p + d y z ^ p`. -/
theorem IsPMetric.rpow_triangle (h : IsPMetric p d) (x y z : M) :
    d x z ^ p ≤ d x y ^ p + d y z ^ p :=
  h.2.2.2.2.2 x y z

/-- Distinct points in a `p`-metric space lie at strictly positive distance. -/
theorem IsPMetric.pos_of_ne (h : IsPMetric p d) {x y : M} (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (h.nonneg x y) (Ne.symm (mt h.eq_zero_iff.mp hxy))

/-- Positivity characterization for a `p`-metric: `0 < d x y ↔ x ≠ y`. -/
theorem IsPMetric.pos_iff (h : IsPMetric p d) {x y : M} : 0 < d x y ↔ x ≠ y :=
  ⟨by rintro hp rfl; exact hp.ne' (h.self x), h.pos_of_ne⟩

/-- Reverse `p`-triangle inequality: `|d x z ^ p - d y z ^ p| ≤ d x y ^ p`. -/
theorem IsPMetric.abs_rpow_sub_le (h : IsPMetric p d) (x y z : M) :
    |d x z ^ p - d y z ^ p| ≤ d x y ^ p := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [h.rpow_triangle x y z], ?_⟩
  have htri := h.rpow_triangle y x z
  rw [h.symm y x] at htri
  linarith

/-- For any `p`-metric `d`, the snowflaked distance `(x, y) ↦ d x y ^ p` is a `1`-quasi-metric
(i.e. an ordinary metric). -/
theorem IsPMetric.isQuasiMetric_rpow (h : IsPMetric p d) :
    MeasureTheory.QuasiMetric.IsQuasiMetric (fun x y ↦ d x y ^ p) 1 := by
  rw [MeasureTheory.QuasiMetric.isQuasiMetric_iff]
  refine ⟨le_rfl, fun x y ↦ Real.rpow_nonneg (h.nonneg x y) p, fun x y ↦ ?_,
    fun x y ↦ by rw [h.symm x y], fun x y z ↦ by rw [one_mul]; exact h.rpow_triangle x y z⟩
  exact (Real.rpow_eq_zero (h.nonneg x y) h.pos.ne').trans h.eq_zero_iff

/-- Exact equivalence between `IsPMetric p d` and `IsQuasiMetric (fun x y ↦ d x y ^ p) 1` together
with `0 < p ≤ 1` and nonnegativity of `d`. -/
theorem isPMetric_iff_isQuasiMetric_rpow :
    IsPMetric p d ↔
      0 < p ∧ p ≤ 1 ∧ (∀ x y, 0 ≤ d x y) ∧
        MeasureTheory.QuasiMetric.IsQuasiMetric (fun x y ↦ d x y ^ p) 1 := by
  refine ⟨fun h ↦ ⟨h.pos, h.le_one, h.nonneg, h.isQuasiMetric_rpow⟩, ?_⟩
  rintro ⟨hp0, hp1, hd, hq⟩
  refine ⟨hp0, hp1, hd, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · exact (Real.rpow_eq_zero (hd x y) hp0.ne').symm.trans hq.eq_zero_iff
  · have hpow : (d x y ^ p) ^ (1 / p) = (d y x ^ p) ^ (1 / p) := by rw [hq.symm x y]
    rwa [← Real.rpow_mul (hd x y), ← Real.rpow_mul (hd y x),
      mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hpow
  · simpa only [one_mul] using hq.triangle x y z

private lemma rpow_sum_one_div_le_two_rpow_mul_add {q a b : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ q + b ^ q) ^ (1 / q) ≤ (2 : ℝ) ^ (1 / q - 1) * (a + b) := by
  have hconc := (Real.concaveOn_rpow hq0.le hq1).2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconc
  have hsum_le : a ^ q + b ^ q ≤ (2 : ℝ) ^ (1 - q) * (a + b) ^ q := by
    have h2 := mul_le_mul_of_nonneg_left hconc zero_le_two
    rw [show 2 * (1 / 2 * a ^ q + 1 / 2 * b ^ q) = a ^ q + b ^ q by ring,
      show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring,
      Real.div_rpow (add_nonneg ha hb) zero_le_two] at h2
    calc a ^ q + b ^ q ≤ 2 * ((a + b) ^ q / (2 : ℝ) ^ q) := h2
      _ = ((2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ q) * (a + b) ^ q := by rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ (1 - q) * (a + b) ^ q := by rw [← Real.rpow_sub two_pos]
  have hpow := Real.rpow_le_rpow
    (add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q)) hsum_le (one_div_pos.mpr hq0).le
  rwa [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (add_nonneg ha hb) _),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (add_nonneg ha hb),
    mul_one_div_cancel hq0.ne', Real.rpow_one,
    show (1 - q) * (1 / q) = 1 / q - 1 by field_simp [hq0.ne']] at hpow

/-- Every `p`-metric is a `2 ^ (1 / p - 1)`-quasi-metric. -/
theorem IsPMetric.isQuasiMetric (h : IsPMetric p d) :
    MeasureTheory.QuasiMetric.IsQuasiMetric d ((2 : ℝ) ^ (1 / p - 1)) := by
  rw [MeasureTheory.QuasiMetric.isQuasiMetric_iff]
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / p - 1) :=
    Real.one_le_rpow one_le_two (sub_nonneg.mpr ((one_le_div h.pos).mpr h.le_one))
  refine ⟨h1le, h.nonneg, fun _ _ ↦ h.eq_zero_iff, h.symm, fun x y z ↦ ?_⟩
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (h.nonneg x z) p)
    (h.rpow_triangle x y z) (one_div_pos.mpr h.pos).le
  rw [← Real.rpow_mul (h.nonneg x z), mul_one_div_cancel h.pos.ne', Real.rpow_one] at hpow
  exact hpow.trans
    (rpow_sum_one_div_le_two_rpow_mul_add h.pos h.le_one (h.nonneg x y) (h.nonneg y z))

/-- Monotonicity of `IsPMetric` in the exponent (`0 < p' ≤ p`): every `p`-metric is a `p'`-metric.
-/
theorem IsPMetric.mono {p' : ℝ} (hp'0 : 0 < p') (hp'p : p' ≤ p) (h : IsPMetric p d) :
    IsPMetric p' d := by
  refine ⟨hp'0, hp'p.trans h.le_one, h.nonneg, fun _ _ ↦ h.eq_zero_iff, h.symm, fun x y z ↦ ?_⟩
  have hq0 : 0 ≤ p' / p := div_nonneg hp'0.le h.pos.le
  have hq1 : p' / p ≤ 1 := (div_le_one h.pos).mpr hp'p
  calc d x z ^ p'
      = (d x z ^ p) ^ (p' / p) := by
          rw [← Real.rpow_mul (h.nonneg x z), mul_div_cancel₀ _ h.pos.ne']
    _ ≤ (d x y ^ p + d y z ^ p) ^ (p' / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (h.nonneg x z) p) (h.rpow_triangle x y z) hq0
    _ ≤ (d x y ^ p) ^ (p' / p) + (d y z ^ p) ^ (p' / p) :=
          Real.rpow_add_le_add_rpow (Real.rpow_nonneg (h.nonneg x y) p)
            (Real.rpow_nonneg (h.nonneg y z) p) hq0 hq1
    _ = d x y ^ p' + d y z ^ p' := by
          rw [← Real.rpow_mul (h.nonneg x y), ← Real.rpow_mul (h.nonneg y z),
            mul_div_cancel₀ _ h.pos.ne']

/-- Every ordinary metric space `(M, dist)` is a `p`-metric space for every `0 < p ≤ 1`. -/
theorem IsPMetric.of_metricSpace [MetricSpace M] (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsPMetric p (dist : M → M → ℝ) := by
  have h1 : IsPMetric 1 (dist : M → M → ℝ) :=
    ⟨zero_lt_one, le_rfl, fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm,
      fun x y z ↦ by simp only [Real.rpow_one]; exact dist_triangle x y z⟩
  exact h1.mono hp0 hp1

/-- A kernel `d : M → M → ℝ` is a `1`-metric if and only if it is nonnegative, separates points,
is symmetric, and satisfies the ordinary triangle inequality. -/
theorem isPMetric_one_iff {M : Type*} {d : M → M → ℝ} :
    IsPMetric 1 d ↔ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
      (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z := by
  simp only [isPMetric_iff, zero_lt_one, le_refl, Real.rpow_one, true_and]

/-- Pulling back a `p`-metric along an injective map yields a `p`-metric. -/
theorem IsPMetric.comp_injective {N : Type*} (h : IsPMetric p d) {f : N → M}
    (hf : Function.Injective f) :
    IsPMetric p (fun x y ↦ d (f x) (f y)) :=
  ⟨h.pos, h.le_one, fun x y ↦ h.nonneg (f x) (f y),
    fun _ _ ↦ h.eq_zero_iff.trans hf.eq_iff,
    fun x y ↦ h.symm (f x) (f y),
    fun x y z ↦ h.rpow_triangle (f x) (f y) (f z)⟩

/-- Restricting a `p`-metric `d` on `M` to a subset `S : Set M` yields a `p`-metric on the subtype
`{x : M // x ∈ S}`. -/
theorem IsPMetric.restrict (h : IsPMetric p d) (S : Set M) :
    IsPMetric p (fun x y : {x : M // x ∈ S} ↦ d x.val y.val) :=
  h.comp_injective Subtype.val_injective

/-- The snowflaked `MetricSpace M` structure associated to a `p`-metric `d`, with distance
`dist x y = d x y ^ p`. Defined explicitly as a `noncomputable def` (never a global instance) to
avoid typeclass diamonds on spaces carrying an ambient metric. -/
@[expose, instance_reducible]
noncomputable def IsPMetric.toMetricSpace (h : IsPMetric p d) : MetricSpace M where
  dist x y := d x y ^ p
  dist_self x := by rw [h.self x, Real.zero_rpow h.pos.ne']
  dist_comm x y := by rw [h.symm x y]
  dist_triangle x y z := h.rpow_triangle x y z
  edist x y := ENNReal.ofReal (d x y ^ p)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero h0 :=
    h.eq_zero_iff.mp ((Real.rpow_eq_zero (h.nonneg _ _) h.pos.ne').mp h0)

@[simp]
theorem IsPMetric.toMetricSpace_dist (h : IsPMetric p d) (x y : M) :
    @Dist.dist M h.toMetricSpace.toDist x y = d x y ^ p := rfl

end PMetricDefs

end PaperLib.Metric

/-! ### 2. `p`-Banach Spaces over `ℝ` (`PaperLib.NormedSpace.IsPBanachSpace`) -/

namespace PaperLib.NormedSpace

open _root_.NormedSpace

section PSubadditiveMono

/-- Monotonicity of `IsPSubadditiveNorm` in the exponent (`0 < p' ≤ p`). -/
theorem IsPSubadditiveNorm.mono {X : Type*} [AddCommGroup X] [Norm X] {p p' : ℝ}
    (hp'0 : 0 < p') (hp'p : p' ≤ p) (h : IsPSubadditiveNorm X p) :
    IsPSubadditiveNorm X p' := by
  rw [isPSubadditiveNorm_iff]
  have hq0 : 0 ≤ p' / p := div_nonneg hp'0.le h.pos.le
  have hq1 : p' / p ≤ 1 := (div_le_one h.pos).mpr hp'p
  refine ⟨hp'0, hp'p.trans h.le_one, h.norm_nonneg, fun x y ↦ ?_⟩
  calc ‖x + y‖ ^ p'
      = (‖x + y‖ ^ p) ^ (p' / p) := by
          rw [← Real.rpow_mul (h.norm_nonneg _), mul_div_cancel₀ _ h.pos.ne']
    _ ≤ (‖x‖ ^ p + ‖y‖ ^ p) ^ (p' / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (h.norm_nonneg _) p) (h.norm_add_rpow_le x y) hq0
    _ ≤ (‖x‖ ^ p) ^ (p' / p) + (‖y‖ ^ p) ^ (p' / p) :=
          Real.rpow_add_le_add_rpow (Real.rpow_nonneg (h.norm_nonneg x) p)
            (Real.rpow_nonneg (h.norm_nonneg y) p) hq0 hq1
    _ = ‖x‖ ^ p' + ‖y‖ ^ p' := by
          rw [← Real.rpow_mul (h.norm_nonneg x), ← Real.rpow_mul (h.norm_nonneg y),
            mul_div_cancel₀ _ h.pos.ne']

end PSubadditiveMono

section PBanachDefs

/-- Predicate asserting that a real vector space `Y` equipped with `‖·‖` is a *`p`-Banach space*
(`0 < p ≤ 1`): `‖·‖` is `p`-subadditive (`IsPSubadditiveNorm Y p`), separates points
(`‖y‖ = 0 ↔ y = 0`), is `ℝ`-homogeneous (`‖c • y‖ = |c| * ‖y‖`), and `Y` is sequentially
quasi-complete (`IsQuasiComplete Y`). -/
def IsPBanachSpace (Y : Type*) (p : ℝ) [AddCommGroup Y] [Module ℝ Y] [Norm Y] : Prop :=
  IsPSubadditiveNorm Y p ∧ (∀ y : Y, ‖y‖ = 0 ↔ y = 0) ∧
    (∀ (c : ℝ) (y : Y), ‖c • y‖ = |c| * ‖y‖) ∧ IsQuasiComplete Y

theorem isPBanachSpace_def (Y : Type*) (p : ℝ) [AddCommGroup Y] [Module ℝ Y] [Norm Y] :
    IsPBanachSpace Y p =
      (IsPSubadditiveNorm Y p ∧ (∀ y : Y, ‖y‖ = 0 ↔ y = 0) ∧
        (∀ (c : ℝ) (y : Y), ‖c • y‖ = |c| * ‖y‖) ∧ IsQuasiComplete Y) := by rfl

@[grind =]
theorem isPBanachSpace_iff (Y : Type*) (p : ℝ) [AddCommGroup Y] [Module ℝ Y] [Norm Y] :
    IsPBanachSpace Y p ↔
      IsPSubadditiveNorm Y p ∧ (∀ y : Y, ‖y‖ = 0 ↔ y = 0) ∧
        (∀ (c : ℝ) (y : Y), ‖c • y‖ = |c| * ‖y‖) ∧ IsQuasiComplete Y := by rfl

variable {Y : Type*} {p : ℝ} [AddCommGroup Y] [Module ℝ Y] [Norm Y]

/-- Underlying `IsPSubadditiveNorm Y p` structure of a `p`-Banach space. -/
theorem IsPBanachSpace.isPSubadditiveNorm (h : IsPBanachSpace Y p) :
    IsPSubadditiveNorm Y p := h.1

/-- The exponent `p` of a `p`-Banach space is strictly positive. -/
theorem IsPBanachSpace.pos (h : IsPBanachSpace Y p) : 0 < p :=
  h.isPSubadditiveNorm.pos

/-- The exponent `p` of a `p`-Banach space satisfies `p ≤ 1`. -/
theorem IsPBanachSpace.le_one (h : IsPBanachSpace Y p) : p ≤ 1 :=
  h.isPSubadditiveNorm.le_one

/-- Every vector in a `p`-Banach space has nonnegative `p`-norm. -/
theorem IsPBanachSpace.norm_nonneg (h : IsPBanachSpace Y p) (y : Y) : 0 ≤ ‖y‖ :=
  h.isPSubadditiveNorm.norm_nonneg y

/-- Point-separation of the `p`-norm: `‖y‖ = 0 ↔ y = 0`. -/
theorem IsPBanachSpace.norm_eq_zero (h : IsPBanachSpace Y p) (y : Y) : ‖y‖ = 0 ↔ y = 0 :=
  h.2.1 y

/-- The zero vector of a `p`-Banach space has `p`-norm `0`. -/
theorem IsPBanachSpace.norm_zero (h : IsPBanachSpace Y p) : ‖(0 : Y)‖ = 0 :=
  (h.norm_eq_zero 0).mpr rfl

/-- Real scalar homogeneity of the `p`-norm: `‖c • y‖ = |c| * ‖y‖`. -/
theorem IsPBanachSpace.norm_smul (h : IsPBanachSpace Y p) (c : ℝ) (y : Y) :
    ‖c • y‖ = |c| * ‖y‖ :=
  h.2.2.1 c y

/-- Negation invariance of the `p`-norm: `‖-y‖ = ‖y‖`. -/
theorem IsPBanachSpace.norm_neg (h : IsPBanachSpace Y p) (y : Y) : ‖-y‖ = ‖y‖ := by
  rw [← neg_one_smul ℝ y, h.norm_smul, abs_neg, abs_one, one_mul]

/-- Symmetry of `p`-norm differences: `‖x - y‖ = ‖y - x‖`. -/
theorem IsPBanachSpace.norm_sub_rev (h : IsPBanachSpace Y p) (x y : Y) : ‖x - y‖ = ‖y - x‖ := by
  rw [← neg_sub y x, h.norm_neg]

/-- Binary `p`-subadditivity in a `p`-Banach space: `‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p`. -/
theorem IsPBanachSpace.norm_add_rpow_le (h : IsPBanachSpace Y p) (x y : Y) :
    ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p :=
  h.isPSubadditiveNorm.norm_add_rpow_le x y

/-- Finite-sum `p`-subadditivity in a `p`-Banach space:
`‖∑ i ∈ s, f i‖ ^ p ≤ ∑ i ∈ s, ‖f i‖ ^ p`. -/
theorem IsPBanachSpace.norm_sum_rpow_le {ι : Type*} (h : IsPBanachSpace Y p)
    (s : Finset ι) (f : ι → Y) :
    ‖∑ i ∈ s, f i‖ ^ p ≤ ∑ i ∈ s, ‖f i‖ ^ p :=
  h.isPSubadditiveNorm.norm_sum_rpow_le h.norm_zero s f

/-- Sequential quasi-completeness of a `p`-Banach space. -/
theorem IsPBanachSpace.isQuasiComplete (h : IsPBanachSpace Y p) : IsQuasiComplete Y :=
  h.2.2.2

/-- Every `p`-Banach space is a real `2 ^ (1 / p - 1)`-quasi-normed space. -/
theorem IsPBanachSpace.isQuasiNorm (h : IsPBanachSpace Y p) :
    IsQuasiNorm ℝ Y ((2 : ℝ) ^ (1 / p - 1)) := by
  rw [isQuasiNorm_iff]
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / p - 1) :=
    Real.one_le_rpow one_le_two (sub_nonneg.mpr ((one_le_div h.pos).mpr h.le_one))
  refine ⟨h1le, h.norm_nonneg, h.norm_eq_zero,
    fun c y ↦ by rw [Real.norm_eq_abs]; exact h.norm_smul c y,
    h.isPSubadditiveNorm.norm_add_le_two_rpow⟩

/-- Monotonicity of `IsPBanachSpace` in the exponent (`0 < p' ≤ p`): every `p`-Banach space is a
`p'`-Banach space. -/
theorem IsPBanachSpace.mono {p' : ℝ} (hp'0 : 0 < p') (hp'p : p' ≤ p) (h : IsPBanachSpace Y p) :
    IsPBanachSpace Y p' :=
  ⟨IsPSubadditiveNorm.mono hp'0 hp'p h.isPSubadditiveNorm,
    h.norm_eq_zero, h.norm_smul, h.isQuasiComplete⟩

/-- Translation-invariant distance `(x, y) ↦ ‖x - y‖` on a `p`-Banach space is a `p`-metric. -/
theorem IsPBanachSpace.isPMetric_dist (h : IsPBanachSpace Y p) :
    PaperLib.Metric.IsPMetric p (fun x y : Y ↦ ‖x - y‖) := by
  refine ⟨h.pos, h.le_one, fun x y ↦ h.norm_nonneg (x - y),
    fun x y ↦ (h.norm_eq_zero (x - y)).trans sub_eq_zero, h.norm_sub_rev, fun x y z ↦ ?_⟩
  dsimp only
  rw [show x - z = (x - y) + (y - z) by abel]
  exact h.norm_add_rpow_le (x - y) (y - z)

/-- The snowflaked `MetricSpace Y` structure on a `p`-Banach space with distance
`dist x y = ‖x - y‖ ^ p`. -/
@[expose, instance_reducible]
noncomputable def IsPBanachSpace.metricSpaceRpow (h : IsPBanachSpace Y p) : MetricSpace Y :=
  h.isPMetric_dist.toMetricSpace

@[simp]
theorem IsPBanachSpace.metricSpaceRpow_dist (h : IsPBanachSpace Y p) (x y : Y) :
    @Dist.dist Y h.metricSpaceRpow.toDist x y = ‖x - y‖ ^ p := rfl

/-- Completeness of `IsPBanachSpace.metricSpaceRpow`: for any `p`-Banach space `Y`, the metric
space `(Y, ‖x - y‖ ^ p)` is a `CompleteSpace`. -/
theorem IsPBanachSpace.completeSpace_metricSpaceRpow (h : IsPBanachSpace Y p) :
    @CompleteSpace Y h.metricSpaceRpow.toUniformSpace := by
  let _ : MetricSpace Y := h.metricSpaceRpow
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hqc : IsQuasiCauchy u := by
    rw [isQuasiCauchy_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε ^ p) (Real.rpow_pos_of_pos hε p)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt : ‖u m - u n‖ ^ p < ε ^ p := hN m hm n hn
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (h.norm_nonneg _) p) hlt
      (one_div_pos.mpr h.pos)
    rwa [← Real.rpow_mul (h.norm_nonneg _), ← Real.rpow_mul hε.le,
      mul_one_div_cancel h.pos.ne', Real.rpow_one, Real.rpow_one] at hpow
  obtain ⟨l, hl⟩ := (isQuasiComplete_iff Y).mp h.isQuasiComplete u hqc
  refine ⟨l, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := h.isQuasiNorm.quasiTendsto_iff_forall_lt.mp hl
    (ε ^ (1 / p)) (Real.rpow_pos_of_pos hε _)
  refine ⟨N, fun n hn ↦ ?_⟩
  change ‖u n - l‖ ^ p < ε
  calc ‖u n - l‖ ^ p < (ε ^ (1 / p)) ^ p :=
        Real.rpow_lt_rpow (h.norm_nonneg _) (hN n hn) h.pos
    _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel h.pos.ne', Real.rpow_one]

end PBanachDefs

/-- Every real Banach space is a `p`-Banach space for every `0 < p ≤ 1`. -/
theorem IsPBanachSpace.of_normedSpace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsPBanachSpace Y p := by
  have h1 : IsPBanachSpace Y 1 :=
    ⟨isPSubadditiveNorm_one_ofNormedSpace Y, fun _ ↦ _root_.norm_eq_zero,
      fun c y ↦ by rw [_root_.norm_smul, Real.norm_eq_abs],
      (isQuasiComplete_iff_completeSpace Y).mp inferInstance⟩
  exact h1.mono hp0 hp1

end PaperLib.NormedSpace

/-! ### 3. Minimal Distance-Lipschitz Constant (`minDistLipschitzConst`) -/

namespace PaperLib.MeasureTheory.QuasiMetric

open _root_.MeasureTheory.QuasiMetric

section MinDistLipschitzConst

variable {X Y Z : Type*}

/-- Any nonnegative constant `L` satisfying `∀ x y, dY (f x) (f y) ≤ L * dX x y` bounds
`minDistLipschitzConst dX dY f` from above. -/
theorem minDistLipschitzConst_le_of_forall {dX : X → X → ℝ} {dY : Y → Y → ℝ} {f : X → Y} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x y, dY (f x) (f y) ≤ L * dX x y) :
    minDistLipschitzConst dX dY f ≤ L :=
  minDistLipschitzConst_le (isDistLipschitzWith_iff.mpr ⟨hL, hf⟩)

/-- Pointwise optimal Lipschitz bound: whenever `f` is `L`-Lipschitz (`IsDistLipschitzWith`),
`dY (f x) (f y) ≤ minDistLipschitzConst dX dY f * dX x y` for all `x, y : X` (without requiring
nonnegativity of `dX`). -/
theorem dist_le_minDistLipschitzConst_mul {dX : X → X → ℝ} {dY : Y → Y → ℝ} {L : ℝ} {f : X → Y}
    (hf : IsDistLipschitzWith dX dY L f) (x y : X) :
    dY (f x) (f y) ≤ minDistLipschitzConst dX dY f * dX x y := by
  rcases lt_trichotomy (dX x y) 0 with hneg | h0 | hpos
  · exact (hf.dist_le_mul x y).trans
      (mul_le_mul_of_nonpos_right (minDistLipschitzConst_le hf) hneg.le)
  · simpa only [h0, mul_zero] using hf.dist_le_mul x y
  · rw [← div_le_iff₀ hpos, minDistLipschitzConst_def]
    exact le_csInf ⟨L, hf⟩ fun K hK ↦ (div_le_iff₀ hpos).mpr (hK.dist_le_mul x y)

/-- Attainment of the minimal Lipschitz constant without assuming nonnegativity of `dX`: if `f`
admits some distance-Lipschitz constant, then `f` is `minDistLipschitzConst dX dY f`-Lipschitz. -/
theorem isDistLipschitzWith_minDistLipschitzConst_of_exists {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {f : X → Y} (hf : ∃ L, IsDistLipschitzWith dX dY L f) :
    IsDistLipschitzWith dX dY (minDistLipschitzConst dX dY f) f := by
  obtain ⟨L, hL⟩ := hf
  exact isDistLipschitzWith_iff.mpr
    ⟨minDistLipschitzConst_nonneg dX dY f, dist_le_minDistLipschitzConst_mul hL⟩

/-- For a distance-Lipschitz map `f` on a nonnegative distance carrier `dX`,
`minDistLipschitzConst dX dY f ≤ K` holds if and only if `IsDistLipschitzWith dX dY K f`. -/
theorem minDistLipschitzConst_le_iff {dX : X → X → ℝ} {dY : Y → Y → ℝ} {f : X → Y} {K : ℝ}
    (hdX : ∀ x y, 0 ≤ dX x y) (hf : ∃ L, IsDistLipschitzWith dX dY L f) :
    minDistLipschitzConst dX dY f ≤ K ↔ IsDistLipschitzWith dX dY K f :=
  ⟨fun hK ↦ (isDistLipschitzWith_minDistLipschitzConst_of_exists hf).mono hK hdX,
    fun hK ↦ minDistLipschitzConst_le hK⟩

/-- When `f` admits no finite distance-Lipschitz constant, `minDistLipschitzConst dX dY f = 0` by
`sInf ∅ = 0`. -/
theorem minDistLipschitzConst_eq_zero_of_not_isDistLipschitz {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {f : X → Y} (h : ¬ ∃ L, IsDistLipschitzWith dX dY L f) :
    minDistLipschitzConst dX dY f = 0 := by
  rw [minDistLipschitzConst_def]
  have hempty : {L : ℝ | IsDistLipschitzWith dX dY L f} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun L hL ↦ h ⟨L, hL⟩
  rw [hempty, Real.sInf_empty]

/-- Submultiplicativity of `minDistLipschitzConst` under composition of distance-Lipschitz maps:
`minDistLipschitzConst dX dZ (g ∘ f) ≤ minDistLipschitzConst dY dZ g *
minDistLipschitzConst dX dY f`. -/
theorem minDistLipschitzConst_comp_le {dX : X → X → ℝ} {dY : Y → Y → ℝ} {dZ : Z → Z → ℝ}
    {f : X → Y} {g : Y → Z} (hg : ∃ L₂, IsDistLipschitzWith dY dZ L₂ g)
    (hf : ∃ L₁, IsDistLipschitzWith dX dY L₁ f) :
    minDistLipschitzConst dX dZ (g ∘ f) ≤
      minDistLipschitzConst dY dZ g * minDistLipschitzConst dX dY f := by
  have hcomp := (isDistLipschitzWith_minDistLipschitzConst_of_exists hg).comp
    (isDistLipschitzWith_minDistLipschitzConst_of_exists hf)
  exact minDistLipschitzConst_le hcomp

/-- Any constant map `x ↦ c` with `dY c c = 0` has Lipschitz constant `0`. -/
theorem minDistLipschitzConst_const (dX : X → X → ℝ) {dY : Y → Y → ℝ} (c : Y) (hc : dY c c = 0) :
    minDistLipschitzConst dX dY (fun _ ↦ c) = 0 :=
  le_antisymm (minDistLipschitzConst_le_of_forall le_rfl fun _ _ ↦ by simp [hc])
    (minDistLipschitzConst_nonneg _ _ _)

/-- The minimal Lipschitz constant of the identity map never exceeds `1`. -/
theorem minDistLipschitzConst_id_le_one (dX : X → X → ℝ) :
    minDistLipschitzConst dX dX id ≤ 1 :=
  minDistLipschitzConst_le (IsDistLipschitzWith.id dX)

/-- On any nontrivial space `X` where distinct points have strictly positive `dX`-distance,
`minDistLipschitzConst dX dX id = 1`. -/
theorem minDistLipschitzConst_id_eq_one [Nontrivial X] {dX : X → X → ℝ}
    (hdX : ∀ x y, x ≠ y → 0 < dX x y) :
    minDistLipschitzConst dX dX id = 1 := by
  refine le_antisymm (minDistLipschitzConst_id_le_one dX) ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hpos : 0 < dX x y := hdX x y hxy
  rw [minDistLipschitzConst_def]
  refine le_csInf ⟨1, IsDistLipschitzWith.id dX⟩ fun L hL ↦ ?_
  have hle : dX x y ≤ L * dX x y := hL.dist_le_mul x y
  exact (le_mul_iff_one_le_left hpos).mp hle

/-- On any nontrivial metric space `X`, `minDistLipschitzConst dist dist id = 1`. -/
theorem minDistLipschitzConst_dist_id_eq_one (X : Type*) [MetricSpace X] [Nontrivial X] :
    minDistLipschitzConst (dist : X → X → ℝ) (dist : X → X → ℝ) id = 1 :=
  minDistLipschitzConst_id_eq_one fun _ _ hxy ↦ dist_pos.mpr hxy

end MinDistLipschitzConst

end PaperLib.MeasureTheory.QuasiMetric

namespace PaperLib.Metric

/-- On any nontrivial `p`-metric space `(M, d)`, the identity map has Lipschitz constant `1`. -/
theorem IsPMetric.minDistLipschitzConst_id_eq_one {p : ℝ} {M : Type*} [Nontrivial M]
    {d : M → M → ℝ} (h : IsPMetric p d) :
    _root_.MeasureTheory.QuasiMetric.minDistLipschitzConst d d id = 1 :=
  PaperLib.MeasureTheory.QuasiMetric.minDistLipschitzConst_id_eq_one fun _ _ hxy ↦ h.pos_of_ne hxy

end PaperLib.Metric

/-! ### 4. Positive and Negative `[Nontrivial]` Witnesses -/

namespace PaperLib.Metric

/-- Positive witness: the standard Euclidean metric `dist` on `ℝ` is a `p`-metric for every
`0 < p ≤ 1`. -/
theorem isPMetric_dist_real {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsPMetric p (dist : ℝ → ℝ → ℝ) :=
  IsPMetric.of_metricSpace hp0 hp1

/-- Positive non-metric witness: for every `0 < p ≤ 1`, the stretched distance
`(x, y) ↦ |x - y| ^ (1 / p)` on `ℝ` is a `p`-metric whose `p`-th power recovers `|x - y|`. -/
theorem isPMetric_abs_rpow_inv {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsPMetric p (fun x y : ℝ ↦ |x - y| ^ (1 / p)) := by
  refine ⟨hp0, hp1, fun x y ↦ Real.rpow_nonneg (abs_nonneg _) _, fun x y ↦ ?_,
    fun x y ↦ by dsimp only; rw [abs_sub_comm], fun x y z ↦ ?_⟩
  · exact (Real.rpow_eq_zero (abs_nonneg _) (one_div_ne_zero hp0.ne')).trans
      (abs_eq_zero.trans sub_eq_zero)
  · dsimp only
    simp_rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hp0.ne', Real.rpow_one]
    exact abs_sub_le x y z

/-- Negative sharpness witness: `(x, y) ↦ (x - y) ^ 2` on `ℝ` fails `IsPMetric p` for every
`p > 1 / 2` (whereas it satisfies `IsPMetric (1 / 2)` by `isPMetric_abs_rpow_inv`). -/
theorem not_isPMetric_sq_real_of_gt_half {p : ℝ} (hp : 1 / 2 < p) :
    ¬ IsPMetric p (fun x y : ℝ ↦ (x - y) ^ 2) := by
  intro h
  have htri := h.rpow_triangle 0 1 2
  have hsimp : ((0 - 2 : ℝ) ^ 2) ^ p = (4 : ℝ) ^ p ∧
      ((0 - 1 : ℝ) ^ 2) ^ p = 1 ∧ ((1 - 2 : ℝ) ^ 2) ^ p = 1 := by
    refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num
  rw [hsimp.1, hsimp.2.1, hsimp.2.2] at htri
  have h4 : (2 : ℝ) < (4 : ℝ) ^ p := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : (1 : ℝ) < 2 * p)
  linarith

/-- Negative witness: `(x, y) ↦ (x - y) ^ 2` on `ℝ` is not a `1`-metric (`¬ IsPMetric 1`). -/
theorem not_isPMetric_sq_real : ¬ IsPMetric 1 (fun x y : ℝ ↦ (x - y) ^ 2) :=
  not_isPMetric_sq_real_of_gt_half (by norm_num)

/-- Negative witness: on any nontrivial type `M`, the identically zero function is not a `p`-metric
for any `p : ℝ`. -/
theorem not_isPMetric_zero {M : Type*} [Nontrivial M] (p : ℝ) :
    ¬ IsPMetric p (fun _ _ : M ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  exact hxy (h.eq_zero_iff.mp rfl)

/-- Negative witness: the identically zero function on `ℝ` is not a `p`-metric for any `p : ℝ`. -/
theorem not_isPMetric_zero_real (p : ℝ) : ¬ IsPMetric p (fun _ _ : ℝ ↦ (0 : ℝ)) :=
  not_isPMetric_zero p

end PaperLib.Metric

namespace PaperLib.NormedSpace

open _root_.NormedSpace

/-- Positive witness: `ℝ` with its standard norm is a `p`-Banach space for every `0 < p ≤ 1`. -/
theorem isPBanachSpace_real {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsPBanachSpace ℝ p :=
  IsPBanachSpace.of_normedSpace hp0 hp1

/-- Positive non-normable witness: `EllHalfTwo` ($\ell^{1/2}_2$, equipped with
`‖(a, b)‖ = (√|a| + √|b|)²`) is a `(1 / 2)`-Banach space. -/
theorem isPBanachSpace_ellHalfTwo : IsPBanachSpace EllHalfTwo (1 / 2) :=
  ⟨isPSubadditiveNorm_ellHalfTwo, isQuasiNorm_ellHalfTwo.norm_eq_zero,
    fun c y ↦ by simpa only [Real.norm_eq_abs] using isQuasiNorm_ellHalfTwo.norm_smul c y,
    isQuasiComplete_ellHalfTwo⟩

/-- Negative sharpness witness: `EllHalfTwo` ($\ell^{1/2}_2$) fails `IsPBanachSpace EllHalfTwo p`
for every `p > 1 / 2`. -/
theorem not_isPBanachSpace_ellHalfTwo_of_gt_half {p : ℝ} (hp : 1 / 2 < p) :
    ¬ IsPBanachSpace EllHalfTwo p :=
  fun h ↦ not_isPSubadditiveNorm_ellHalfTwo_of_gt_half hp h.isPSubadditiveNorm

/-- Any real vector space failing sequential quasi-completeness fails `IsPBanachSpace` for every
exponent `p : ℝ`. -/
theorem not_isPBanachSpace_of_not_isQuasiComplete {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [Norm Y] (h : ¬ IsQuasiComplete Y) (p : ℝ) :
    ¬ IsPBanachSpace Y p :=
  fun hp ↦ h hp.isQuasiComplete

/-- The subspace $c_{00}(\mathbb{N}, \mathbb{R}) \subset \ell^\infty(\mathbb{N}, \mathbb{R})$ of
finitely supported real sequences inside `lp (fun _ : ℕ ↦ ℝ) ∞`, inheriting its supremum norm. -/
def c00LpTop : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) where
  carrier := {f | Set.Finite {n : ℕ | f n ≠ 0}}
  zero_mem' := by
    have hempty : {n : ℕ | (0 : lp (fun _ : ℕ ↦ ℝ) ∞) n ≠ 0} = ∅ := by ext n; simp
    rw [Set.mem_ofPred_eq, hempty]
    exact Set.finite_empty
  add_mem' {f g} hf hg :=
    (hf.union hg).subset fun n hn ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      exact hn (by simp [hnot.1, hnot.2])
  smul_mem' c {f} hf :=
    hf.subset fun n hn h0 ↦ hn (by simp [h0])

/-- `c00LpTop` is nontrivial (`e₀ ≠ 0`). -/
instance instNontrivialC00LpTop : Nontrivial c00LpTop := by
  refine ⟨⟨⟨lp.single ∞ 0 (1 : ℝ), ?_⟩, 0, ?_⟩⟩
  · refine (Set.finite_singleton 0).subset fun n hn ↦ ?_
    by_contra hne
    exact hn (by simp [lp.single_apply, Pi.single_eq_of_ne hne])
  · intro h
    have hval := congrArg (fun x : c00LpTop ↦ (x : lp (fun _ : ℕ ↦ ℝ) ∞) 0) h
    simp [lp.single_apply] at hval

/-- Negative completeness witness: `c00LpTop` ($c_{00}(\mathbb{N}, \mathbb{R})$ with the
`ℓ^∞`-norm) is not sequentially quasi-complete. -/
theorem not_isQuasiComplete_c00LpTop : ¬ IsQuasiComplete c00LpTop := by
  intro hcomp
  have hg_mem : Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) ∞ :=
    memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) (by norm_num)⟩
  let g : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨fun n ↦ (1 / 2 : ℝ) ^ n, hg_mem⟩
  have hu_lp : ∀ N : ℕ, Memℓp (fun k : ℕ ↦ if k < N then (1 / 2 : ℝ) ^ k else 0) ∞ := fun N ↦
    memℓp_infty ⟨1, by
      rintro _ ⟨k, rfl⟩
      dsimp only
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) (by norm_num)
      · simp⟩
  let u : ℕ → c00LpTop := fun N ↦
    ⟨⟨fun k ↦ if k < N then (1 / 2 : ℝ) ^ k else 0, hu_lp N⟩,
      (Finset.range N).finite_toSet.subset fun k hk ↦ by
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hge
        exact hk (ite_eq_right hge)⟩
  have hbound : ∀ N : ℕ, ‖(u N : lp (fun _ : ℕ ↦ ℝ) ∞) - g‖ ≤ (1 / 2 : ℝ) ^ N := fun N ↦ by
    refine lp.norm_le_of_forall_le (by positivity) fun k ↦ ?_
    change |(if k < N then (1 / 2 : ℝ) ^ k else 0) - (1 / 2 : ℝ) ^ k| ≤ (1 / 2 : ℝ) ^ N
    split_ifs with hk
    · rw [sub_self, abs_zero]
      positivity
    · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (not_lt.mp hk)
  have htend_g : Filter.Tendsto (fun N ↦ (u N : lp (fun _ : ℕ ↦ ℝ) ∞)) Filter.atTop (𝓝 g) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ _root_.norm_nonneg _) hbound
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)))
  have hqc : IsQuasiCauchy u := by
    rw [isQuasiCauchy_iff_cauchySeq_normed, _root_.Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := _root_.Metric.cauchySeq_iff.mp htend_g.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
  obtain ⟨l, hl⟩ := hcomp u hqc
  have htend_l : Filter.Tendsto (fun N ↦ (u N : lp (fun _ : ℕ ↦ ℝ) ∞))
      Filter.atTop (𝓝 (l : lp (fun _ : ℕ ↦ ℝ) ∞)) := by
    have hl' := quasiTendsto_iff_tendsto_normed.mp hl
    exact continuous_subtypeVal.continuousAt.tendsto.comp hl'
  have hlg : (l : lp (fun _ : ℕ ↦ ℝ) ∞) = g := tendsto_nhds_unique htend_l htend_g
  have hsupp_univ : {n : ℕ | (l : lp (fun _ : ℕ ↦ ℝ) ∞) n ≠ 0} = Set.univ := by
    rw [hlg]
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact pow_ne_zero n (by norm_num)
  have hfin : Set.Finite (Set.univ : Set ℕ) := hsupp_univ ▸ l.property
  exact Set.infinite_univ hfin

/-- Negative witness: the nontrivial incomplete real normed space `c00LpTop` is not a `p`-Banach
space for any `p : ℝ`. -/
theorem not_isPBanachSpace_c00LpTop (p : ℝ) : ¬ IsPBanachSpace c00LpTop p :=
  not_isPBanachSpace_of_not_isQuasiComplete not_isQuasiComplete_c00LpTop p

end PaperLib.NormedSpace
