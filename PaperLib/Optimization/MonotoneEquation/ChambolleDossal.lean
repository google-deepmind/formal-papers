module

public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Analysis.FormalizedPaper.FejerMonotone
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Additive Quasi-Fejér Descent, Chambolle–Dossal Vanishing, and Random-Vector Convergence

This module develops four reusable pillars for inertial and stochastic projection algorithms for
monotone equations and convex optimization:

1. **Additive quasi-Fejér descent bounds**: finite-horizon telescoping inequalities over
   `Finset.range` and shifted `Finset.Ico` intervals, together with unshifted and tail-shifted
   quasi-Fejér bounds yielding limit existence for `ξ`, summability and vanishing of `ζ`, and
   explicit series and pointwise upper bounds via `quasi_fejer_additive`.
2. **Chambolle–Dossal summability-limit vanishing**: if `∑ p k * ξ k < ∞` and `q k * ξ k → L` for
   nonnegative `ξ` and asymptotically nonnegative `q` satisfying `q k ≤ c * k * p k` for some
   `c > 0`, then `L = 0`. Specializations cover `k * a k → 0` for summable `a`, real power weights
   `k ^ (s + 1) * ξ k → 0` from `∑ k ^ s * ξ k < ∞`, and shifted quadratic-vs-linear polynomials
   `((k + a) * (k + b)) * ξ k → 0` and `k ^ 2 * ξ k → 0` from `∑ (c * k + d) * ξ k < ∞`.
3. **Proper-space deterministic and random-vector convergence to `zeroSet G`**: deterministic
   convergence to a point of `zeroSet G` in a proper normed group from residual vanishing
   `‖G (x k)‖ → 0` and anchor-distance convergence on a nonempty subset `D` with
   `zeroSet G ⊆ closure D`; and the almost-sure Borel-measurable random-vector lift constructed via
   countable dense subsets of `zeroSet G`, measurable null supersets
   (`exists_measurable_superset_of_null`), and metrizable pointwise limits
   (`measurable_of_tendsto_metrizable`), in both norm and squared-norm forms.
4. **Nontrivial witnesses and sharpness checks**: a non-antitone nonnegative summable sequence
   satisfying `k * a k → 0`, a summable dyadic-spike sequence whose weighted sequence `k * a k`
   fails to converge (showing limit existence cannot be omitted), and a `Bool` probability-space
   random-vector witness in `EuclideanSpace ℝ (Fin 2)` with uncountable zero set yielding a
   non-constant `zeroSet G`-valued limit random variable.

## Main declarations

- Additive quasi-Fejér descent: `MonotoneEquation.sum_Ico_add_le_of_succ_le_sub_add`,
  `MonotoneEquation.sum_range_add_le_of_succ_le_sub_add`,
  `MonotoneEquation.quasi_fejer_additive_bounds`,
  `MonotoneEquation.quasi_fejer_additive_bounds_from`.
- Chambolle–Dossal summability-limit vanishing:
  `MonotoneEquation.tendsto_zero_of_summable_mul_of_tendsto_mul`,
  `MonotoneEquation.tendsto_zero_of_summable_mul_of_exists_tendsto_mul`,
  `MonotoneEquation.tendsto_mul_zero_of_summable_of_tendsto_mul`,
  `MonotoneEquation.tendsto_mul_zero_of_summable_of_exists_tendsto_mul`,
  `MonotoneEquation.eq_zero_of_summable_rpow_of_tendsto_rpow_add_one`,
  `MonotoneEquation.tendsto_rpow_add_one_zero_of_summable_rpow`,
  `MonotoneEquation.tendsto_quadratic_mul_zero_of_summable_linear_mul`.
- Proper-space deterministic and random-vector zero-set convergence:
  `MonotoneEquation.tendsto_zeroSet_of_forall_tendsto_dist`,
  `MonotoneEquation.ae_tendsto_zeroSet_of_ae_tendsto_dist`,
  `MonotoneEquation.ae_tendsto_zeroSet_of_ae_tendsto_dist_sq`.
- Nontrivial witnesses and sharpness checks: `MonotoneEquation.nonAntitoneEvenZero`,
  `MonotoneEquation.nonAntitoneEvenZero_def`, `MonotoneEquation.nonAntitoneEvenZero_apply`,
  `MonotoneEquation.nonAntitoneEvenZero_witness`, `MonotoneEquation.dyadicSpike`,
  `MonotoneEquation.dyadicSpike_def`, `MonotoneEquation.dyadicSpike_pow_two`,
  `MonotoneEquation.dyadicSpike_witness`, `MonotoneEquation.planarProjY`,
  `MonotoneEquation.planarProjY_def`, `MonotoneEquation.planarProjY_apply`,
  `MonotoneEquation.planarHalfCoinMeasure`, `MonotoneEquation.planarHalfCoinMeasure_def`,
  `MonotoneEquation.isProbabilityMeasure_planarHalfCoinMeasure`,
  `MonotoneEquation.zeroSet_planarProjY_eq`, `MonotoneEquation.uncountable_zeroSet_planarProjY`,
  `MonotoneEquation.planarRandomIterate`, `MonotoneEquation.planarRandomIterate_def`,
  `MonotoneEquation.planarRandomIterate_apply`, `MonotoneEquation.planarRandomIterate_witness`.

## References

* Quoc Tran-Dinh, *Variance-Reduced Fast Krasnoselkii-Mann Methods for Finite-Sum Root-Finding
  Problems*, arXiv:2406.02413 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

namespace MonotoneEquation

/-! ### Additive Quasi-Fejér Descent Bounds -/

section AdditiveDescent

/-- Shifted-start telescoping inequality for an additive quasi-Fejér recurrence: if `k₀ ≤ K` and
`ξ (k + 1) ≤ ξ k - ζ k + ε k` for all `k ≥ k₀`, then
`∑ k ∈ Finset.Ico k₀ K, ζ k + ξ K ≤ ξ k₀ + ∑ k ∈ Finset.Ico k₀ K, ε k`. -/
theorem sum_Ico_add_le_of_succ_le_sub_add {ξ ζ ε : ℕ → ℝ} {k₀ K : ℕ}
    (hrec : ∀ k ≥ k₀, ξ (k + 1) ≤ ξ k - ζ k + ε k) (hk₀ : k₀ ≤ K) :
    ∑ k ∈ Finset.Ico k₀ K, ζ k + ξ K ≤ ξ k₀ + ∑ k ∈ Finset.Ico k₀ K, ε k := by
  induction K, hk₀ using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
    linarith [hrec m hm]

/-- Telescoping partial-sum bound for an additive quasi-Fejér recurrence starting at `0`: if
`ξ (k + 1) ≤ ξ k - ζ k + ε k` for all `k : ℕ`, then
`∑ k ∈ Finset.range K, ζ k + ξ K ≤ ξ 0 + ∑ k ∈ Finset.range K, ε k`. -/
theorem sum_range_add_le_of_succ_le_sub_add {ξ ζ ε : ℕ → ℝ}
    (hrec : ∀ k, ξ (k + 1) ≤ ξ k - ζ k + ε k) (K : ℕ) :
    ∑ k ∈ Finset.range K, ζ k + ξ K ≤ ξ 0 + ∑ k ∈ Finset.range K, ε k := by
  simpa only [Nat.Ico_zero_eq_range] using
    sum_Ico_add_le_of_succ_le_sub_add (fun k _ ↦ hrec k) (Nat.zero_le K)

/-- Additive quasi-Fejér descent theorem with quantitative series and uniform pointwise bounds:
given nonnegative sequences `ξ, ζ, ε : ℕ → ℝ` with `Summable ε` and
`ξ (k + 1) ≤ ξ k - ζ k + ε k` for all `k`, `ξ` converges to a nonnegative limit, `ζ` is summable
and vanishes at `atTop`, `∑' k, ζ k ≤ ξ 0 + ∑' k, ε k`, and `ξ k ≤ ξ 0 + ∑' j, ε j` for every
`k`. -/
theorem quasi_fejer_additive_bounds {ξ ζ ε : ℕ → ℝ}
    (hξ : ∀ k, 0 ≤ ξ k) (hζ : ∀ k, 0 ≤ ζ k) (hε : ∀ k, 0 ≤ ε k)
    (hrec : ∀ k, ξ (k + 1) ≤ ξ k - ζ k + ε k) (hε_sum : Summable ε) :
    (∃ l ≥ 0, Tendsto ξ atTop (𝓝 l)) ∧
      Summable ζ ∧
      Tendsto ζ atTop (𝓝 0) ∧
      (∑' k, ζ k ≤ ξ 0 + ∑' k, ε k) ∧
      (∀ k, ξ k ≤ ξ 0 + ∑' j, ε j) := by
  obtain ⟨hζ_sum, hζ_tend, hξ_tend⟩ := quasi_fejer_additive hξ hζ hε hrec hε_sum
  refine ⟨hξ_tend, hζ_sum, hζ_tend, ?_, ?_⟩
  · refine le_of_tendsto' hζ_sum.hasSum.tendsto_sum_nat fun K ↦ ?_
    have hsum_le := sum_range_add_le_of_succ_le_sub_add hrec K
    have hε_le : ∑ k ∈ Finset.range K, ε k ≤ ∑' k, ε k :=
      hε_sum.sum_le_tsum (Finset.range K) fun k _ ↦ hε k
    linarith [hξ K]
  · intro k
    have hsum_le := sum_range_add_le_of_succ_le_sub_add hrec k
    have hζ_nonneg : 0 ≤ ∑ j ∈ Finset.range k, ζ j :=
      Finset.sum_nonneg fun j _ ↦ hζ j
    have hε_le : ∑ j ∈ Finset.range k, ε j ≤ ∑' j, ε j :=
      hε_sum.sum_le_tsum (Finset.range k) fun j _ ↦ hε j
    linarith

/-- Tail-shifted additive quasi-Fejér descent theorem from index `k₀`: if `ξ, ζ, ε` are
nonnegative for `k ≥ k₀`, `Summable ε`, and `ξ (k + 1) ≤ ξ k - ζ k + ε k` for all `k ≥ k₀`, then
`ξ` converges to a nonnegative limit, `ζ` is summable and vanishes at `atTop`,
`∑' j, ζ (j + k₀) ≤ ξ k₀ + ∑' j, ε (j + k₀)`, and `ξ k ≤ ξ k₀ + ∑' j, ε (j + k₀)` for all
`k ≥ k₀`. -/
theorem quasi_fejer_additive_bounds_from {ξ ζ ε : ℕ → ℝ} {k₀ : ℕ}
    (hξ : ∀ k ≥ k₀, 0 ≤ ξ k) (hζ : ∀ k ≥ k₀, 0 ≤ ζ k) (hε : ∀ k ≥ k₀, 0 ≤ ε k)
    (hrec : ∀ k ≥ k₀, ξ (k + 1) ≤ ξ k - ζ k + ε k) (hε_sum : Summable ε) :
    (∃ l ≥ 0, Tendsto ξ atTop (𝓝 l)) ∧
      Summable ζ ∧
      Tendsto ζ atTop (𝓝 0) ∧
      (∑' j, ζ (j + k₀) ≤ ξ k₀ + ∑' j, ε (j + k₀)) ∧
      (∀ k ≥ k₀, ξ k ≤ ξ k₀ + ∑' j, ε (j + k₀)) := by
  have hε_shift : Summable fun j ↦ ε (j + k₀) := (summable_nat_add_iff k₀).mpr hε_sum
  have hrec_shift : ∀ j, ξ (j + 1 + k₀) ≤ ξ (j + k₀) - ζ (j + k₀) + ε (j + k₀) := by
    intro j
    have hk : k₀ ≤ j + k₀ := Nat.le_add_left k₀ j
    simpa only [Nat.add_right_comm j 1 k₀] using hrec (j + k₀) hk
  obtain ⟨⟨l, hl0, hξ_shift⟩, hζ_shift, hζ_tend_shift, htsum_le, hpt_le⟩ :=
    quasi_fejer_additive_bounds
      (fun j ↦ hξ (j + k₀) (Nat.le_add_left k₀ j))
      (fun j ↦ hζ (j + k₀) (Nat.le_add_left k₀ j))
      (fun j ↦ hε (j + k₀) (Nat.le_add_left k₀ j))
      hrec_shift hε_shift
  refine ⟨⟨l, hl0, (tendsto_add_atTop_iff_nat k₀).mp hξ_shift⟩,
    (summable_nat_add_iff k₀).mp hζ_shift,
    (tendsto_add_atTop_iff_nat k₀).mp hζ_tend_shift, ?_, ?_⟩
  · simpa only [zero_add] using htsum_le
  · intro k hk
    have h := hpt_le (k - k₀)
    rwa [Nat.sub_add_cancel hk, zero_add] at h

end AdditiveDescent

/-! ### Chambolle–Dossal Summability-Limit Vanishing -/

section ChambolleDossal

/-- Asymptotic Chambolle–Dossal vanishing principle: if `ξ` is nonnegative, `q` is eventually
nonnegative, `fun k ↦ p k * ξ k` is summable, `fun k ↦ q k * ξ k` converges to `L`, and there
exists `c > 0` such that eventually `q k ≤ c * k * p k`, then `L = 0`. -/
theorem tendsto_zero_of_summable_mul_of_tendsto_mul {ξ p q : ℕ → ℝ} {L : ℝ}
    (hξ : ∀ k, 0 ≤ ξ k) (hq : ∀ᶠ k in atTop, 0 ≤ q k)
    (hsum : Summable fun k ↦ p k * ξ k)
    (htend : Tendsto (fun k ↦ q k * ξ k) atTop (𝓝 L))
    (hbound : ∃ c > 0, ∀ᶠ k in atTop, q k ≤ c * (k : ℝ) * p k) :
    L = 0 := by
  have hL_nonneg : 0 ≤ L := ge_of_tendsto htend (hq.mono fun k hk ↦ mul_nonneg hk (hξ k))
  by_contra hne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
  obtain ⟨c, hc_pos, hqc⟩ := hbound
  have hev_lb : ∀ᶠ k in atTop, L / 2 < q k * ξ k :=
    (tendsto_order.mp htend).1 (L / 2) (by linarith)
  have hev_cmp : ∀ᶠ k : ℕ in atTop, ‖(L / (2 * c)) * (k : ℝ)⁻¹‖ ≤ p k * ξ k := by
    filter_upwards [hev_lb, hqc, eventually_ge_atTop 1] with k hlb hle hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hmul : L / 2 < (c * (k : ℝ)) * (p k * ξ k) := by
      have hq_le : q k * ξ k ≤ c * (k : ℝ) * p k * ξ k :=
        mul_le_mul_of_nonneg_right hle (hξ k)
      linarith
    have hinv_pos : 0 < (c * (k : ℝ))⁻¹ := inv_pos.mpr (mul_pos hc_pos hk_pos)
    have hdiv : (L / 2) * (c * (k : ℝ))⁻¹ < p k * ξ k := by
      calc (L / 2) * (c * (k : ℝ))⁻¹
          < ((c * (k : ℝ)) * (p k * ξ k)) * (c * (k : ℝ))⁻¹ :=
            mul_lt_mul_of_pos_right hmul hinv_pos
        _ = p k * ξ k := by field_simp [hc_pos.ne', hk_pos.ne']
    have heq : (L / (2 * c)) * (k : ℝ)⁻¹ = (L / 2) * (c * (k : ℝ))⁻¹ := by
      field_simp [hc_pos.ne', hk_pos.ne']
    have hnorm : ‖(L / (2 * c)) * (k : ℝ)⁻¹‖ = (L / (2 * c)) * (k : ℝ)⁻¹ :=
      Real.norm_of_nonneg (by positivity)
    linarith
  have hsum_scaled : Summable fun k : ℕ ↦ (L / (2 * c)) * (k : ℝ)⁻¹ :=
    hsum.of_norm_bounded_eventually_nat hev_cmp
  have hconst_ne : L / (2 * c) ≠ 0 := by positivity
  have hharm : Summable fun k : ℕ ↦ (k : ℝ)⁻¹ := by
    simpa only [inv_mul_cancel_left₀ hconst_ne] using hsum_scaled.mul_left (L / (2 * c))⁻¹
  exact Real.not_summable_natCast_inv hharm

/-- Existential variant of `MonotoneEquation.tendsto_zero_of_summable_mul_of_tendsto_mul`: under
the same hypotheses, existence of a limit for `fun k ↦ q k * ξ k` forces convergence to `0`. -/
theorem tendsto_zero_of_summable_mul_of_exists_tendsto_mul {ξ p q : ℕ → ℝ}
    (hξ : ∀ k, 0 ≤ ξ k) (hq : ∀ᶠ k in atTop, 0 ≤ q k)
    (hsum : Summable fun k ↦ p k * ξ k)
    (htend : ∃ L, Tendsto (fun k ↦ q k * ξ k) atTop (𝓝 L))
    (hbound : ∃ c > 0, ∀ᶠ k in atTop, q k ≤ c * (k : ℝ) * p k) :
    Tendsto (fun k ↦ q k * ξ k) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := htend
  rwa [← tendsto_zero_of_summable_mul_of_tendsto_mul hξ hq hsum hL hbound]

/-- Chambolle–Dossal limit-vanishing lemma: if `a : ℕ → ℝ` is nonnegative and summable and
`fun k : ℕ ↦ (k : ℝ) * a k` converges to `L`, then `L = 0`. -/
theorem tendsto_mul_zero_of_summable_of_tendsto_mul {a : ℕ → ℝ} {L : ℝ}
    (ha : ∀ k, 0 ≤ a k) (hsum : Summable a)
    (htend : Tendsto (fun k : ℕ ↦ (k : ℝ) * a k) atTop (𝓝 L)) :
    L = 0 := by
  refine tendsto_zero_of_summable_mul_of_tendsto_mul (p := fun _ ↦ 1) (q := fun k ↦ (k : ℝ))
    ha (Eventually.of_forall fun k ↦ Nat.cast_nonneg k) ?_ htend ⟨1, zero_lt_one, ?_⟩
  · simpa only [one_mul] using hsum
  · exact Eventually.of_forall fun k ↦ by simp only [one_mul, mul_one, le_rfl]

/-- Existential form of `MonotoneEquation.tendsto_mul_zero_of_summable_of_tendsto_mul`: if
`a : ℕ → ℝ` is nonnegative and summable and `fun k : ℕ ↦ (k : ℝ) * a k` converges, then it
converges to `0`. -/
theorem tendsto_mul_zero_of_summable_of_exists_tendsto_mul {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hsum : Summable a)
    (htend : ∃ L, Tendsto (fun k : ℕ ↦ (k : ℝ) * a k) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * a k) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := htend
  rwa [← tendsto_mul_zero_of_summable_of_tendsto_mul ha hsum hL]

/-- Power-weighted Chambolle–Dossal lemma (limit identification): for any `s : ℝ` and nonnegative
`ξ : ℕ → ℝ`, if `fun k : ℕ ↦ (k : ℝ) ^ s * ξ k` is summable and
`fun k : ℕ ↦ (k : ℝ) ^ (s + 1) * ξ k` converges to `L`, then `L = 0`. -/
theorem eq_zero_of_summable_rpow_of_tendsto_rpow_add_one {ξ : ℕ → ℝ} {s L : ℝ}
    (hξ : ∀ k, 0 ≤ ξ k) (hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ s * ξ k)
    (htend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (s + 1) * ξ k) atTop (𝓝 L)) :
    L = 0 := by
  refine tendsto_zero_of_summable_mul_of_tendsto_mul hξ
    (Eventually.of_forall fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) (s + 1))
    hsum htend ⟨1, zero_lt_one, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Real.rpow_add hk_pos s 1, Real.rpow_one]
  linarith [show 1 * (k : ℝ) * (k : ℝ) ^ s = (k : ℝ) ^ s * (k : ℝ) by ring]

/-- Power-weighted Chambolle–Dossal lemma: for any `s : ℝ` and nonnegative `ξ : ℕ → ℝ`, if
`fun k : ℕ ↦ (k : ℝ) ^ s * ξ k` is summable and `fun k : ℕ ↦ (k : ℝ) ^ (s + 1) * ξ k` converges,
then `fun k : ℕ ↦ (k : ℝ) ^ (s + 1) * ξ k` converges to `0`. -/
theorem tendsto_rpow_add_one_zero_of_summable_rpow {ξ : ℕ → ℝ} {s : ℝ}
    (hξ : ∀ k, 0 ≤ ξ k) (hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ s * ξ k)
    (htend : ∃ L, Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (s + 1) * ξ k) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (s + 1) * ξ k) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := htend
  rwa [← eq_zero_of_summable_rpow_of_tendsto_rpow_add_one hξ hsum hL]

/-- Shifted-polynomial Chambolle–Dossal corollary: for `c > 0`, `a b d : ℝ`, and nonnegative
`ξ : ℕ → ℝ`, if `fun k : ℕ ↦ (c * (k : ℝ) + d) * ξ k` is summable and
`fun k : ℕ ↦ ((k : ℝ) + a) * ((k : ℝ) + b) * ξ k` converges, then both
`fun k : ℕ ↦ ((k : ℝ) + a) * ((k : ℝ) + b) * ξ k` and `fun k : ℕ ↦ (k : ℝ) ^ 2 * ξ k` converge to
`0`. -/
theorem tendsto_quadratic_mul_zero_of_summable_linear_mul {ξ : ℕ → ℝ} {c a b d : ℝ}
    (hc : 0 < c) (hξ : ∀ k, 0 ≤ ξ k)
    (hsum : Summable fun k : ℕ ↦ (c * (k : ℝ) + d) * ξ k)
    (htend : ∃ L, Tendsto (fun k : ℕ ↦ ((k : ℝ) + a) * ((k : ℝ) + b) * ξ k) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + a) * ((k : ℝ) + b) * ξ k) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ξ k) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (max (2 * |a|) (2 * |b|)) (max (2 * |d| / c) 1))
  have hK_a : 2 * |a| < K := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK_b : 2 * |b| < K := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK_d : 2 * |d| / c < K := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hlarge : ∀ k : ℕ, K ≤ k → (k : ℝ) / 2 ≤ (k : ℝ) + a ∧ (k : ℝ) + a ≤ 2 * (k : ℝ) ∧
      (k : ℝ) / 2 ≤ (k : ℝ) + b ∧ (k : ℝ) + b ≤ 2 * (k : ℝ) ∧
      c * (k : ℝ) / 2 ≤ c * (k : ℝ) + d ∧ 0 ≤ (k : ℝ) := by
    intro k hk
    have hk_ge : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
    have ha_le : |a| ≤ (k : ℝ) / 2 := by linarith
    have hb_le : |b| ≤ (k : ℝ) / 2 := by linarith
    have hd_le : |d| ≤ c * (k : ℝ) / 2 := by
      have hdiv : 2 * |d| / c ≤ k := hK_d.le.trans hk_ge
      have hmul := mul_le_mul_of_nonneg_left hdiv hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at hmul
      linarith
    have ha_abs := abs_le.mp ha_le
    have hb_abs := abs_le.mp hb_le
    have hd_abs := abs_le.mp hd_le
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, Nat.cast_nonneg k⟩
  have hq_nonneg : ∀ᶠ k : ℕ in atTop, 0 ≤ ((k : ℝ) + a) * ((k : ℝ) + b) := by
    filter_upwards [eventually_ge_atTop K] with k hk
    obtain ⟨ha1, _, hb1, _, _, hk0⟩ := hlarge k hk
    exact mul_nonneg (by linarith) (by linarith)
  have hq_bound : ∃ C > 0, ∀ᶠ k : ℕ in atTop,
      ((k : ℝ) + a) * ((k : ℝ) + b) ≤ C * (k : ℝ) * (c * (k : ℝ) + d) := by
    refine ⟨8 / c, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    obtain ⟨ha1, ha2, hb1, hb2, hd1, hk0⟩ := hlarge k hk
    have hprod_le : ((k : ℝ) + a) * ((k : ℝ) + b) ≤ 4 * (k : ℝ) ^ 2 := by
      have h1 : 0 ≤ (k : ℝ) + a := by linarith
      have h2 : 0 ≤ (k : ℝ) + b := by linarith
      calc ((k : ℝ) + a) * ((k : ℝ) + b)
          ≤ (2 * (k : ℝ)) * (2 * (k : ℝ)) := mul_le_mul ha2 hb2 h2 (by positivity)
        _ = 4 * (k : ℝ) ^ 2 := by ring
    have hlin_ge : 4 * (k : ℝ) ^ 2 ≤ (8 / c) * (k : ℝ) * (c * (k : ℝ) + d) := by
      have h8c : 0 ≤ (8 / c) * (k : ℝ) := by positivity
      have hmul : (8 / c) * (k : ℝ) * (c * (k : ℝ) / 2) ≤ (8 / c) * (k : ℝ) * (c * (k : ℝ) + d) :=
        mul_le_mul_of_nonneg_left hd1 h8c
      have heq : (8 / c) * (k : ℝ) * (c * (k : ℝ) / 2) = 4 * (k : ℝ) ^ 2 := by
        field_simp [hc.ne']
        ring
      linarith
    exact hprod_le.trans hlin_ge
  have hquad : Tendsto (fun k : ℕ ↦ ((k : ℝ) + a) * ((k : ℝ) + b) * ξ k) atTop (𝓝 0) :=
    tendsto_zero_of_summable_mul_of_exists_tendsto_mul hξ hq_nonneg hsum htend hq_bound
  refine ⟨hquad, ?_⟩
  have hsq_le : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) ^ 2 * ξ k ≤ 4 * (((k : ℝ) + a) * ((k : ℝ) + b) * ξ k) := by
    filter_upwards [eventually_ge_atTop K] with k hk
    obtain ⟨ha1, _, hb1, _, _, hk0⟩ := hlarge k hk
    have hk2 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
    have hprod_ge : (k : ℝ) ^ 2 / 4 ≤ ((k : ℝ) + a) * ((k : ℝ) + b) := by
      calc (k : ℝ) ^ 2 / 4 = ((k : ℝ) / 2) * ((k : ℝ) / 2) := by ring
        _ ≤ ((k : ℝ) + a) * ((k : ℝ) + b) := mul_le_mul ha1 hb1 hk2 (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hprod_ge (hξ k)
    linarith
  have h4 : Tendsto (fun k : ℕ ↦ 4 * (((k : ℝ) + a) * ((k : ℝ) + b) * ξ k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hquad.const_mul 4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Eventually.of_forall fun k ↦ mul_nonneg (sq_nonneg _) (hξ k)) hsq_le

end ChambolleDossal

/-! ### Proper-Space Deterministic and Random-Vector Zero-Set Convergence -/

section RandomZeroSetConvergence

/-- Deterministic convergence to `zeroSet G` in a proper normed group: if `G : E → E` is
continuous, `D : Set E` is nonempty with `zeroSet G ⊆ closure D`, the distance `‖x k - d‖`
converges for every anchor `d ∈ D`, and `‖G (x k)‖ → 0`, then `x` converges to some point
`xStar ∈ zeroSet G`. -/
theorem tendsto_zeroSet_of_forall_tendsto_dist {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {G : E → E} (hG : Continuous G) {D : Set E}
    (hD_ne : D.Nonempty) (hD_dense : zeroSet G ⊆ closure D)
    {x : ℕ → E} (hdist : ∀ d ∈ D, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - d‖) atTop (𝓝 l))
    (hGx : Tendsto (fun k ↦ ‖G (x k)‖) atTop (𝓝 0)) :
    ∃ xStar ∈ zeroSet G, Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨d₀, hd₀⟩ := hD_ne
  obtain ⟨l₀, hl₀⟩ := hdist d₀ hd₀
  obtain ⟨M, hM⟩ := hl₀.bddAbove_range
  have hbdd : Bornology.IsBounded (range x) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M + ‖d₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hkd : ‖x k - d₀‖ ≤ M := hM (mem_range_self k)
    calc ‖x k‖ = ‖(x k - d₀) + d₀‖ := by simp
      _ ≤ ‖x k - d₀‖ + ‖d₀‖ := norm_add_le _ _
      _ ≤ M + ‖d₀‖ := by linarith
  have hcomp : IsCompact (closure (range x)) := hbdd.isCompact_closure
  obtain ⟨xStar, -, ψ, hψ, hxψ⟩ :=
    hcomp.tendsto_subseq (x := x) fun k ↦ subset_closure (mem_range_self k)
  have hG_sub : Tendsto (fun m ↦ ‖G (x (ψ m))‖) atTop (𝓝 ‖G xStar‖) :=
    ((hG.norm).tendsto xStar).comp hxψ
  have hG_zero : Tendsto (fun m ↦ ‖G (x (ψ m))‖) atTop (𝓝 0) :=
    hGx.comp hψ.tendsto_atTop
  have hxStar : xStar ∈ zeroSet G :=
    mem_zeroSet_iff.mpr (norm_eq_zero.mp (tendsto_nhds_unique hG_sub hG_zero))
  refine ⟨xStar, hxStar, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨d, hdD, hdx⟩ := Metric.mem_closure_iff.mp (hD_dense hxStar) (ε / 3) (by positivity)
  obtain ⟨l, hl⟩ := hdist d hdD
  have hl_sub : Tendsto (fun m ↦ ‖x (ψ m) - d‖) atTop (𝓝 l) := hl.comp hψ.tendsto_atTop
  have hlim_sub : Tendsto (fun m ↦ ‖x (ψ m) - d‖) atTop (𝓝 ‖xStar - d‖) :=
    ((hxψ.sub tendsto_const_nhds).norm)
  have hl_eq : l = ‖xStar - d‖ := tendsto_nhds_unique hl_sub hlim_sub
  have hl_lt : l < ε / 3 := by
    rw [hl_eq, ← dist_eq_norm]
    exact hdx
  have hev : ∀ᶠ k in atTop, ‖x k - d‖ < 2 * ε / 3 :=
    (tendsto_order.mp hl).2 (2 * ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun k hk ↦ ?_⟩
  calc dist (x k) xStar
      ≤ dist (x k) d + dist d xStar := dist_triangle (x k) d xStar
    _ = ‖x k - d‖ + dist xStar d := by rw [dist_eq_norm, dist_comm d xStar]
    _ < 2 * ε / 3 + ε / 3 := add_lt_add (hN k hk) hdx
    _ = ε := by ring

/-- Almost-sure convergence of measurable iterates to a `zeroSet G`-valued random variable in a
proper Borel normed group: if `G : E → E` is continuous with nonempty `zeroSet G`, every iterate
`x k : Ω → E` is measurable, `∀ᵐ ω ∂μ, ∃ l, ‖x k ω - z‖ → l` holds for every `z ∈ zeroSet G`,
and `∀ᵐ ω ∂μ, ‖G (x k ω)‖ → 0`, then there exists a measurable map `xStar : Ω → E` taking values
in `zeroSet G` such that `x k ω → xStar ω` for `μ`-almost every `ω`. -/
theorem ae_tendsto_zeroSet_of_ae_tendsto_dist {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {G : E → E} (hG : Continuous G) (hne : (zeroSet G).Nonempty)
    {x : ℕ → Ω → E} (hx_meas : ∀ k, Measurable (x k))
    (hdist : ∀ z ∈ zeroSet G, ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k ω - z‖) atTop (𝓝 l))
    (hGx : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖G (x k ω)‖) atTop (𝓝 0)) :
    ∃ xStar : Ω → E, Measurable xStar ∧ (∀ ω, xStar ω ∈ zeroSet G) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω)) := by
  classical
  obtain ⟨D, hD_sub, hD_count, hD_dense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (zeroSet G)).exists_countable_dense_subset
  obtain ⟨z₀, hz₀⟩ := hne
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at hD_dense
    exact Set.notMem_empty z₀ (hD_dense hz₀)
  have hdist_D : ∀ᵐ ω ∂μ, ∀ d ∈ D, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k ω - d‖) atTop (𝓝 l) :=
    (ae_ball_iff hD_count).mpr fun d hd ↦ hdist d (hD_sub hd)
  have hae_good : ∀ᵐ ω ∂μ,
      (∀ d ∈ D, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k ω - d‖) atTop (𝓝 l)) ∧
        Tendsto (fun k ↦ ‖G (x k ω)‖) atTop (𝓝 0) :=
    hdist_D.and hGx
  obtain ⟨N, hN_sub, hN_meas, hμN⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_good)
  let y : ℕ → Ω → E := fun k ω ↦ if ω ∈ N then z₀ else x k ω
  have hy_meas : ∀ k, Measurable (y k) := fun k ↦
    Measurable.ite hN_meas measurable_const (hx_meas k)
  have hy_conv : ∀ ω, ∃ z ∈ zeroSet G, Tendsto (fun k ↦ y k ω) atTop (𝓝 z) := by
    intro ω
    by_cases hω : ω ∈ N
    · refine ⟨z₀, hz₀, tendsto_const_nhds.congr fun k ↦ ?_⟩
      simp only [y, hω, ite_true]
    · have hgood :
          (∀ d ∈ D, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k ω - d‖) atTop (𝓝 l)) ∧
            Tendsto (fun k ↦ ‖G (x k ω)‖) atTop (𝓝 0) := by
        by_contra hbad
        exact hω (hN_sub hbad)
      obtain ⟨z, hz_mem, hz_tend⟩ := tendsto_zeroSet_of_forall_tendsto_dist hG hD_ne
        hD_dense hgood.1 hgood.2
      refine ⟨z, hz_mem, hz_tend.congr fun k ↦ ?_⟩
      simp only [y, hω, ite_false]
  let xStar : Ω → E := fun ω ↦ (hy_conv ω).choose
  have hxStar_mem : ∀ ω, xStar ω ∈ zeroSet G := fun ω ↦ (hy_conv ω).choose_spec.1
  have hxStar_tend : Tendsto y atTop (𝓝 xStar) :=
    tendsto_pi_nhds.mpr fun ω ↦ (hy_conv ω).choose_spec.2
  have hxStar_meas : Measurable xStar := measurable_of_tendsto_metrizable hy_meas hxStar_tend
  have hx_ae : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω)) := by
    have hnotN : ∀ᵐ ω ∂μ, ω ∉ N := compl_mem_ae_iff.mpr hμN
    refine hnotN.mono fun ω hω ↦ ?_
    exact ((hy_conv ω).choose_spec.2).congr fun k ↦ by simp only [y, hω, ite_false]
  exact ⟨xStar, hxStar_meas, hxStar_mem, hx_ae⟩

/-- Squared-norm formulation of `MonotoneEquation.ae_tendsto_zeroSet_of_ae_tendsto_dist`: assuming
`∀ᵐ ω ∂μ, ∃ l, Tendsto (fun k ↦ ‖x k ω - z‖ ^ 2) atTop (𝓝 l)` for every `z ∈ zeroSet G` and
`∀ᵐ ω ∂μ, ‖G (x k ω)‖ → 0`, there exists a measurable `zeroSet G`-valued random variable `xStar`
such that `x k ω → xStar ω` for `μ`-almost every `ω`. -/
theorem ae_tendsto_zeroSet_of_ae_tendsto_dist_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {G : E → E} (hG : Continuous G) (hne : (zeroSet G).Nonempty)
    {x : ℕ → Ω → E} (hx_meas : ∀ k, Measurable (x k))
    (hdist_sq : ∀ z ∈ zeroSet G, ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k ω - z‖ ^ 2) atTop (𝓝 l))
    (hGx : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖G (x k ω)‖) atTop (𝓝 0)) :
    ∃ xStar : Ω → E, Measurable xStar ∧ (∀ ω, xStar ω ∈ zeroSet G) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω)) := by
  have hdist : ∀ z ∈ zeroSet G, ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k ω - z‖) atTop (𝓝 l) := by
    intro z hz
    refine (hdist_sq z hz).mono fun ω ⟨l, hl⟩ ↦ ⟨Real.sqrt l, ?_⟩
    exact ((Real.continuous_sqrt.tendsto l).comp hl).congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ae_tendsto_zeroSet_of_ae_tendsto_dist hG hne hx_meas hdist hGx

end RandomZeroSetConvergence

/-! ### Nontrivial Witnesses and Sharpness Checks -/

section ChambolleDossalWitnesses

/-- A non-antitone nonnegative sequence: `0` at even indices and `(k + 1)⁻¹ ^ 2` at odd indices. -/
noncomputable def nonAntitoneEvenZero (k : ℕ) : ℝ :=
  if Even k then 0 else ((k : ℝ) + 1)⁻¹ ^ 2

/-- Definitional unfolding of `MonotoneEquation.nonAntitoneEvenZero`. -/
theorem nonAntitoneEvenZero_def :
    nonAntitoneEvenZero = fun k : ℕ ↦ if Even k then 0 else ((k : ℝ) + 1)⁻¹ ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `MonotoneEquation.nonAntitoneEvenZero`. -/
@[simp, grind =]
theorem nonAntitoneEvenZero_apply (k : ℕ) :
    nonAntitoneEvenZero k = if Even k then 0 else ((k : ℝ) + 1)⁻¹ ^ 2 :=
  rfl

/-- Positive separation witness for `MonotoneEquation.tendsto_mul_zero_of_summable_of_tendsto_mul`:
`nonAntitoneEvenZero` is nonnegative, fails `Antitone`, is summable, and satisfies
`k * nonAntitoneEvenZero k → 0` (establishing applicability beyond monotone sequences). -/
theorem nonAntitoneEvenZero_witness :
    (∀ k, 0 ≤ nonAntitoneEvenZero k) ∧
      ¬ Antitone nonAntitoneEvenZero ∧
      Summable nonAntitoneEvenZero ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * nonAntitoneEvenZero k) atTop (𝓝 0) := by
  have hnonneg : ∀ k, 0 ≤ nonAntitoneEvenZero k := fun k ↦ by
    simp only [nonAntitoneEvenZero_apply]
    split_ifs <;> positivity
  have hnot_anti : ¬ Antitone nonAntitoneEvenZero := by
    intro hanti
    have h01 := hanti (Nat.zero_le 1)
    have h0 : nonAntitoneEvenZero 0 = 0 := by simp [nonAntitoneEvenZero_apply]
    have h1 : nonAntitoneEvenZero 1 = (1 : ℝ) / 4 := by
      simp only [nonAntitoneEvenZero_apply, Nat.not_even_one, ite_false, Nat.cast_one]
      norm_num
    linarith
  have hmaj_sum : Summable fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2 := by
    have hp : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hp_shift := (summable_nat_add_iff 1).mpr hp
    refine hp_shift.congr fun k ↦ ?_
    simp [Nat.cast_add, Nat.cast_one, one_div, inv_pow]
  have hsum : Summable nonAntitoneEvenZero :=
    Summable.of_nonneg_of_le hnonneg (fun k ↦ by
      simp only [nonAntitoneEvenZero_apply]
      split_ifs
      · positivity
      · exact le_rfl) hmaj_sum
  have hmul_le : ∀ k : ℕ, (k : ℝ) * nonAntitoneEvenZero k ≤ ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc (k : ℝ) * nonAntitoneEvenZero k
        ≤ (k : ℝ) * ((k : ℝ) + 1)⁻¹ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hk0
          simp only [nonAntitoneEvenZero_apply]
          split_ifs
          · positivity
          · exact le_rfl
      _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1)⁻¹ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((k : ℝ) + 1)⁻¹ := by field_simp [hk1.ne']
  have hlim_le : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_eq_one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hconv : Tendsto (fun k : ℕ ↦ (k : ℝ) * nonAntitoneEvenZero k) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hnonneg k)) hmul_le hlim_le
  exact ⟨hnonneg, hnot_anti, hsum, hconv⟩

/-- Dyadic spike sequence taking value `((1 : ℝ) / 2) ^ m` at `k = 2 ^ m` and `0` elsewhere. -/
noncomputable def dyadicSpike (k : ℕ) : ℝ :=
  Function.extend (fun m : ℕ ↦ 2 ^ m) (fun m : ℕ ↦ ((1 : ℝ) / 2) ^ m) 0 k

/-- Definitional unfolding of `MonotoneEquation.dyadicSpike`. -/
theorem dyadicSpike_def :
    dyadicSpike = Function.extend (fun m : ℕ ↦ 2 ^ m) (fun m : ℕ ↦ ((1 : ℝ) / 2) ^ m) 0 :=
  rfl

/-- Evaluation of `MonotoneEquation.dyadicSpike` at powers of two. -/
@[simp, grind =]
theorem dyadicSpike_pow_two (m : ℕ) :
    dyadicSpike (2 ^ m) = ((1 : ℝ) / 2) ^ m :=
  (Nat.pow_right_injective le_rfl).extend_apply _ _ m

/-- Sharpness witness for `MonotoneEquation.tendsto_mul_zero_of_summable_of_exists_tendsto_mul`:
`dyadicSpike` is nonnegative and summable, yet `k * dyadicSpike k` equals `1` along `2 ^ m` and
`0` along `2 ^ (m + 1) + 1`, so `fun k : ℕ ↦ (k : ℝ) * dyadicSpike k` does not converge. -/
theorem dyadicSpike_witness :
    (∀ k, 0 ≤ dyadicSpike k) ∧
      Summable dyadicSpike ∧
      ¬ ∃ L, Tendsto (fun k : ℕ ↦ (k : ℝ) * dyadicSpike k) atTop (𝓝 L) := by
  have hinj : Function.Injective (fun m : ℕ ↦ 2 ^ m) := Nat.pow_right_injective le_rfl
  have hnonneg : ∀ k, 0 ≤ dyadicSpike k := fun k ↦ by
    by_cases hk : ∃ m : ℕ, 2 ^ m = k
    · obtain ⟨m, rfl⟩ := hk
      rw [dyadicSpike_pow_two]
      positivity
    · simp only [dyadicSpike_def, Function.extend_apply' _ _ _ hk, Pi.zero_apply, le_rfl]
  have hsum : Summable dyadicSpike :=
    (summable_extend_zero hinj).mpr summable_geometric_two
  have hno_lim : ¬ ∃ L, Tendsto (fun k : ℕ ↦ (k : ℝ) * dyadicSpike k) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hpow_atTop : Tendsto (fun m : ℕ ↦ 2 ^ m) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ Nat.lt_two_pow_self.le) tendsto_id
    have hodd_atTop : Tendsto (fun m : ℕ ↦ 2 ^ (m + 1) + 1) atTop atTop := by
      refine tendsto_atTop_mono (fun m ↦ Nat.le_add_right _ 1) ?_
      exact hpow_atTop.comp (tendsto_add_atTop_nat 1)
    have hsub1 : Tendsto (fun m : ℕ ↦ ((2 ^ m : ℕ) : ℝ) * dyadicSpike (2 ^ m)) atTop (𝓝 L) :=
      hL.comp hpow_atTop
    have hconst1 : (fun m : ℕ ↦ ((2 ^ m : ℕ) : ℝ) * dyadicSpike (2 ^ m)) = fun _ ↦ 1 := by
      ext m
      rw [dyadicSpike_pow_two, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      norm_num
    have hL1 : L = 1 := tendsto_nhds_unique (hconst1 ▸ hsub1) tendsto_const_nhds
    have hnot_pow : ∀ m : ℕ, ¬ ∃ j : ℕ, 2 ^ j = 2 ^ (m + 1) + 1 := by
      rintro m ⟨j, hj⟩
      cases j with
      | zero =>
        have hlt : 2 ^ 0 < 2 ^ (m + 1) + 1 := by
          have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
          omega
        omega
      | succ j =>
        have heven : 2 ∣ 2 ^ (j + 1) := dvd_pow_self 2 (Nat.succ_ne_zero j)
        have hdvd : 2 ∣ 2 ^ (m + 1) + 1 := hj ▸ heven
        have heven2 : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (Nat.succ_ne_zero m)
        have h1 : 2 ∣ 1 := (Nat.dvd_add_right heven2).mp hdvd
        omega
    have hsub0 : Tendsto (fun m : ℕ ↦ ((2 ^ (m + 1) + 1 : ℕ) : ℝ) *
        dyadicSpike (2 ^ (m + 1) + 1)) atTop (𝓝 L) :=
      hL.comp hodd_atTop
    have hconst0 : (fun m : ℕ ↦ ((2 ^ (m + 1) + 1 : ℕ) : ℝ) *
        dyadicSpike (2 ^ (m + 1) + 1)) = fun _ ↦ 0 := by
      ext m
      have h0 : dyadicSpike (2 ^ (m + 1) + 1) = 0 :=
        Function.extend_apply' _ _ _ (hnot_pow m)
      rw [h0, mul_zero]
    have hL0 : L = 0 := tendsto_nhds_unique (hconst0 ▸ hsub0) tendsto_const_nhds
    linarith
  exact ⟨hnonneg, hsum, hno_lim⟩

/-- Vertical coordinate projection `(x, y) ↦ (0, y)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarProjY (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, p 1]

/-- Definitional unfolding of `MonotoneEquation.planarProjY`. -/
theorem planarProjY_def (p : EuclideanSpace ℝ (Fin 2)) :
    planarProjY p = !₂[0, p 1] :=
  rfl

/-- Pointwise evaluation formula for `MonotoneEquation.planarProjY`. -/
@[simp, grind =]
theorem planarProjY_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planarProjY p = !₂[0, p 1] :=
  rfl

/-- Fair coin probability measure `(1 / 2) δ_{false} + (1 / 2) δ_{true}` on `Bool`. -/
noncomputable def planarHalfCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- Definitional unfolding of `MonotoneEquation.planarHalfCoinMeasure`. -/
theorem planarHalfCoinMeasure_def :
    planarHalfCoinMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true :=
  rfl

/-- `MonotoneEquation.planarHalfCoinMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_planarHalfCoinMeasure :
    IsProbabilityMeasure planarHalfCoinMeasure := by
  refine ⟨?_⟩
  simp [planarHalfCoinMeasure_def, ENNReal.inv_two_add_inv_two]

/-- Exact characterization of `zeroSet MonotoneEquation.planarProjY` as the horizontal axis
`{p : EuclideanSpace ℝ (Fin 2) | p 1 = 0}`. -/
theorem zeroSet_planarProjY_eq :
    zeroSet planarProjY = {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0} := by
  ext p
  rw [mem_zeroSet_iff, Set.mem_ofPred_eq, planarProjY_apply]
  constructor
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simpa using h1
  · intro hp
    ext i
    fin_cases i
    · simp
    · simpa using hp

/-- The zero set `zeroSet MonotoneEquation.planarProjY` is uncountable. -/
theorem uncountable_zeroSet_planarProjY :
    ¬ (zeroSet planarProjY).Countable := by
  rw [zeroSet_planarProjY_eq, Set.countable_coe_iff.symm]
  have hinj : Function.Injective (fun t : ℝ ↦
      (⟨!₂[t, 0], by simp⟩ : {p : EuclideanSpace ℝ (Fin 2) // p 1 = 0})) := by
    intro t₁ t₂ h
    have h0 := congrArg (fun x ↦ x.val 0) h
    simpa using h0
  exact (hinj.uncountable).not_countable

/-- Random iterate sequence `b ↦ !₂[if b then 1 else -1, (1 / 2) ^ k]` on `Bool` valued in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRandomIterate (k : ℕ) (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  !₂[if b then (1 : ℝ) else -1, (1 / 2 : ℝ) ^ k]

/-- Definitional unfolding of `MonotoneEquation.planarRandomIterate`. -/
theorem planarRandomIterate_def (k : ℕ) (b : Bool) :
    planarRandomIterate k b = !₂[if b then (1 : ℝ) else -1, (1 / 2 : ℝ) ^ k] :=
  rfl

/-- Pointwise evaluation formula for `MonotoneEquation.planarRandomIterate`. -/
@[simp, grind =]
theorem planarRandomIterate_apply (k : ℕ) (b : Bool) :
    planarRandomIterate k b = !₂[if b then (1 : ℝ) else -1, (1 / 2 : ℝ) ^ k] :=
  rfl

/-- Random-vector convergence witness on `EuclideanSpace ℝ (Fin 2)` and the `Bool` probability
space `(Bool, planarHalfCoinMeasure)`: `ae_tendsto_zeroSet_of_ae_tendsto_dist_sq` applies to
`planarProjY` and `planarRandomIterate`, producing a measurable `zeroSet planarProjY`-valued random
variable `xStar` with `xStar false ≠ xStar true`. -/
theorem planarRandomIterate_witness :
    ∃ xStar : Bool → EuclideanSpace ℝ (Fin 2),
      Measurable xStar ∧
      (∀ b, xStar b ∈ zeroSet planarProjY) ∧
      xStar false ≠ xStar true ∧
      ∀ᵐ b ∂planarHalfCoinMeasure,
        Tendsto (fun k ↦ planarRandomIterate k b) atTop (𝓝 (xStar b)) := by
  have hG_eq : planarProjY = fun p : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 0 else p 1 := by
    ext p i
    fin_cases i <;> simp [planarProjY_apply]
  have hG_cont : Continuous planarProjY := by
    rw [hG_eq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const
    · exact (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
  have hne : (zeroSet planarProjY).Nonempty := ⟨0, by simp [zeroSet_planarProjY_eq]⟩
  have hx_meas : ∀ k, Measurable (planarRandomIterate k) := fun _ ↦ .of_discrete
  have hpow_zero : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdist_sq : ∀ z ∈ zeroSet planarProjY, ∀ᵐ b ∂planarHalfCoinMeasure,
      ∃ l : ℝ, Tendsto (fun k ↦ ‖planarRandomIterate k b - z‖ ^ 2) atTop (𝓝 l) := by
    intro z hz
    rw [zeroSet_planarProjY_eq, Set.mem_ofPred_eq] at hz
    refine Eventually.of_forall fun b ↦ ?_
    refine ⟨((if b then (1 : ℝ) else -1) - z 0) ^ 2, ?_⟩
    have hform : (fun k : ℕ ↦ ‖planarRandomIterate k b - z‖ ^ 2) =
        fun k : ℕ ↦ ((if b then (1 : ℝ) else -1) - z 0) ^ 2 + ((1 / 2 : ℝ) ^ k) ^ 2 := by
      ext k
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [planarRandomIterate_apply, hz]
    rw [hform]
    simpa only [zero_pow two_ne_zero, add_zero] using
      tendsto_const_nhds.add (hpow_zero.pow 2)
  have hGx : ∀ᵐ b ∂planarHalfCoinMeasure,
      Tendsto (fun k ↦ ‖planarProjY (planarRandomIterate k b)‖) atTop (𝓝 0) := by
    refine Eventually.of_forall fun b ↦ ?_
    have hnorm : (fun k : ℕ ↦ ‖planarProjY (planarRandomIterate k b)‖) =
        fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
      ext k
      have hsq : ‖planarProjY (planarRandomIterate k b)‖ ^ 2 = ((1 / 2 : ℝ) ^ k) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [planarProjY_apply, planarRandomIterate_apply]
      have h1 : ‖planarProjY (planarRandomIterate k b)‖ =
          Real.sqrt (‖planarProjY (planarRandomIterate k b)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      rw [h1, hsq, Real.sqrt_sq (by positivity)]
    rw [hnorm]
    exact hpow_zero
  obtain ⟨xStar, hx_meas, hx_mem, hx_ae⟩ :=
    ae_tendsto_zeroSet_of_ae_tendsto_dist_sq hG_cont hne hx_meas hdist_sq hGx
  have hfalse_ne : planarHalfCoinMeasure {false} ≠ 0 := by
    simp [planarHalfCoinMeasure_def]
  have htrue_ne : planarHalfCoinMeasure {true} ≠ 0 := by
    simp [planarHalfCoinMeasure_def]
  have hlim_false : Tendsto (fun k ↦ planarRandomIterate k false) atTop (𝓝 (xStar false)) := by
    by_contra h
    exact hfalse_ne (measure_mono_null (Set.singleton_subset_iff.mpr h) (ae_iff.mp hx_ae))
  have hlim_true : Tendsto (fun k ↦ planarRandomIterate k true) atTop (𝓝 (xStar true)) := by
    by_contra h
    exact htrue_ne (measure_mono_null (Set.singleton_subset_iff.mpr h) (ae_iff.mp hx_ae))
  have hx_false_0 : Tendsto (fun k ↦ (planarRandomIterate k false) 0) atTop (𝓝 (-1 : ℝ)) := by
    simp [planarRandomIterate_apply]
  have hx_true_0 : Tendsto (fun k ↦ (planarRandomIterate k true) 0) atTop (𝓝 (1 : ℝ)) := by
    simp [planarRandomIterate_apply]
  have hlim_false_0 : Tendsto (fun k ↦ (planarRandomIterate k false) 0) atTop (𝓝 (xStar false 0)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto (xStar false)).comp hlim_false
  have hlim_true_0 : Tendsto (fun k ↦ (planarRandomIterate k true) 0) atTop (𝓝 (xStar true 0)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto (xStar true)).comp hlim_true
  have hval_false : xStar false 0 = -1 := tendsto_nhds_unique hlim_false_0 hx_false_0
  have hval_true : xStar true 0 = 1 := tendsto_nhds_unique hlim_true_0 hx_true_0
  have hne_vals : xStar false ≠ xStar true := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    linarith
  exact ⟨xStar, hx_meas, hx_mem, hne_vals, hx_ae⟩

end ChambolleDossalWitnesses

end MonotoneEquation
