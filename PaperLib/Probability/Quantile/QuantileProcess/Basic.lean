module

public import PaperLib.Statistics.Nonparametric.SequenceOrderStatistic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Bounded Quantile Spaces, Empirical Quantile Steps, and Compact-Interval Densities

This module develops reusable Banach-space, finite-sample, Baire-1, and inverse-CDF regularity
foundations for empirical and population quantile processes on `(0, 1)`:

1. **Banach space $\ell^\infty(0, 1)$ and measurable subspace $\ell_m^\infty(0, 1)$**:
   Borel $\sigma$-algebra instances on `lp E p` (`[Fact (1 ≤ p)]`), norm bounds
   (`abs_apply_le_norm`, `norm_le_of_forall_abs_le`), the closed linear subspace
   `PaperLib.ProbabilityTheory.measurableBoundedIoo01`, the bounded restriction constructor
   `PaperLib.ProbabilityTheory.mkBoundedIoo01`, and the isometric embedding
   `PaperLib.ProbabilityTheory.continuousToBoundedIoo01LI : C(unitInterval, ℝ) →ₗᵢ[ℝ] ℓ^∞(0, 1)`
   together with Polish pushforward tightness.
2. **Finite-sample empirical quantile steps and monotone equivariance**:
   exact step-interval identification of `(TauCeti.Probability.empiricalFiniteMeasure x).quantile`
   with `PaperLib.ProbabilityTheory.sortTuple` (even with ties), continuity-free monotone
   pushforward equivariance, and `1`-Lipschitz continuity and Borel measurability of
   `PaperLib.ProbabilityTheory.empiricalQuantileBounded`.
3. **Endpoint-extended quantiles and Baire-1 continuous approximation**:
   `PaperLib.MeasureTheory.Measure.quantileExt` extending `μ.quantile` to `(-∞, 0]` and `[1, ∞)`
   via the interior infimum and supremum, global bounds, monotonicity, one-sided limits,
   left-continuity on `(0, 1]`, almost-everywhere agreement under atomless CDF transforms, and
   bounded Baire-1 continuous approximation of `μ.quantile` on `ℝ`.
4. **Compact-interval densities bounded away from zero**:
   `PaperLib.ProbabilityTheory.HasBoundedAwayIntervalDensity` on `[a, b]` with continuous density
   bounded below by `c > 0`, yielding strict monotonicity and differentiability of `cdf P`, exact
   two-sided inversion with `quantileExt P`, Lipschitz continuity and differentiability of
   `P.quantile`, a mean-value identity for `quantileExt P`, equivalence between global Lipschitz
   regularity of `quantileExt Q ∘ cdf P` and interior Lipschitz regularity of `Q.quantile ∘ cdf P`,
   and uniform interval non-vacuity witnesses.

## Main declarations

- `PaperLib.ProbabilityTheory.measurableBoundedIoo01`, `PaperLib.ProbabilityTheory.mkBoundedIoo01`,
  `PaperLib.ProbabilityTheory.continuousToBoundedIoo01LI`,
  `PaperLib.ProbabilityTheory.isTightMeasureSet_singleton_map_continuousToBoundedIoo01LI`.
- `PaperLib.ProbabilityTheory.empiricalFiniteMeasure_quantile_eq_sortTuple`,
  `PaperLib.ProbabilityTheory.empiricalFiniteMeasure_comp_quantile_of_monotoneOn`,
  `PaperLib.ProbabilityTheory.empiricalQuantileBounded`,
  `PaperLib.ProbabilityTheory.lipschitzWith_empiricalQuantileBounded`.
- `PaperLib.MeasureTheory.Measure.quantileExt`,
  `PaperLib.MeasureTheory.Measure.monotone_quantileExt`,
  `PaperLib.MeasureTheory.Measure.ae_quantile_cdf_eq_quantileExt_cdf`,
  `PaperLib.MeasureTheory.Measure.exists_continuous_bdd_tendsto_quantile`.
- `PaperLib.ProbabilityTheory.HasBoundedAwayIntervalDensity`,
  `PaperLib.ProbabilityTheory.quantileBounded`,
  `PaperLib.ProbabilityTheory.HasBoundedAwayIntervalDensity.hasDerivAt_quantile`, and the
  `HasBoundedAwayIntervalDensity` theorems `exists_quantileExt_sub_eq_inv_density_mul` and
  `lipschitzWith_quantileExt_comp_cdf_iff`, together with
  `PaperLib.ProbabilityTheory.hasBoundedAwayIntervalDensity_uniform_Icc` and
  `PaperLib.ProbabilityTheory.hasBoundedAwayIntervalDensity_uniform_zero_one`.

## References

* YoonHaeng Hur, Tengyuan Liang, *Detecting Weak Distribution Shifts via Displacement
  Interpolation*, arXiv:2305.15609 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma tendsto_one_div_add_two_atTop_nhds_zero :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun k ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  ring_nf

private lemma convexMid_mem_Ioo {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) (k : ℕ) :
    (1 - 1 / ((k : ℝ) + 2)) * x + (1 / ((k : ℝ) + 2)) * ((a + b) / 2) ∈ Set.Ioo a b := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hδ0 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  have hδ1 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

private lemma tendsto_convexMid {a b x : ℝ} :
    Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * x + (1 / ((k : ℝ) + 2)) * ((a + b) / 2))
      atTop (𝓝 x) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * x +
      (1 / ((k : ℝ) + 2)) * ((a + b) / 2)) atTop (𝓝 ((1 - 0) * x + 0 * ((a + b) / 2))) :=
    ((tendsto_const_nhds.sub tendsto_one_div_add_two_atTop_nhds_zero).mul tendsto_const_nhds).add
      (tendsto_one_div_add_two_atTop_nhds_zero.mul tendsto_const_nhds)
  simpa using h1

namespace PaperLib.ProbabilityTheory

/-! ### 1. Banach space $\ell^\infty(0, 1)$ and measurable subspace $\ell_m^\infty(0, 1)$ -/

section BoundedIoo01

/-- The Borel $\sigma$-algebra on the Banach space `lp E p` (`1 ≤ p`) induced by its norm
topology. -/
noncomputable scoped instance instMeasurableSpaceLp {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)] : MeasurableSpace (lp E p) :=
  borel (lp E p)

/-- Equipped with `PaperLib.ProbabilityTheory.instMeasurableSpaceLp`, `lp E p` (`1 ≤ p`) is a
`BorelSpace`. -/
scoped instance instBorelSpaceLp {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)] : BorelSpace (lp E p) where
  measurable_eq := rfl

private instance instNonemptyIoo01 : Nonempty (Set.Ioo (0 : ℝ) 1) :=
  ⟨⟨1 / 2, by norm_num⟩⟩

/-- Pointwise evaluation bound `|h u| ≤ ‖h‖` in $\ell^\infty(0, 1)$. -/
theorem abs_apply_le_norm (h : lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞) (u : Set.Ioo (0 : ℝ) 1) :
    |h u| ≤ ‖h‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero h u

/-- Supremum-norm upper bound in $\ell^\infty(0, 1)$ from a uniform pointwise bound on `(0, 1)`. -/
theorem norm_le_of_forall_abs_le {h : lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞} {C : ℝ}
    (hCh : ∀ u : Set.Ioo (0 : ℝ) 1, |h u| ≤ C) : ‖h‖ ≤ C :=
  lp.norm_le_of_forall_le' C fun u ↦ by simpa only [Real.norm_eq_abs] using hCh u

/-- The subset $\ell_m^\infty(0, 1)$ of $\ell^\infty(0, 1)$ consisting of bounded functions on
`(0, 1)` that are Borel measurable. -/
def measurableBoundedIoo01 : Set (lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞) :=
  {h | Measurable (fun u : Set.Ioo (0 : ℝ) 1 ↦ h u)}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.measurableBoundedIoo01`. -/
theorem measurableBoundedIoo01_def :
    measurableBoundedIoo01 =
      {h : lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞ |
        Measurable (fun u : Set.Ioo (0 : ℝ) 1 ↦ h u)} :=
  (rfl)

@[simp, grind =]
theorem mem_measurableBoundedIoo01_iff (h : lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞) :
    h ∈ measurableBoundedIoo01 ↔ Measurable (fun u : Set.Ioo (0 : ℝ) 1 ↦ h u) :=
  Iff.rfl

/-- The zero element of $\ell^\infty(0, 1)$ belongs to $\ell_m^\infty(0, 1)$. -/
theorem zero_mem_measurableBoundedIoo01 :
    (0 : lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞) ∈ measurableBoundedIoo01 :=
  measurable_const

/-- Closure of $\ell_m^\infty(0, 1)$ under addition. -/
theorem add_mem_measurableBoundedIoo01 {f g : lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞}
    (hf : f ∈ measurableBoundedIoo01) (hg : g ∈ measurableBoundedIoo01) :
    f + g ∈ measurableBoundedIoo01 :=
  hf.add hg

/-- Closure of $\ell_m^\infty(0, 1)$ under subtraction. -/
theorem sub_mem_measurableBoundedIoo01 {f g : lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞}
    (hf : f ∈ measurableBoundedIoo01) (hg : g ∈ measurableBoundedIoo01) :
    f - g ∈ measurableBoundedIoo01 :=
  hf.sub hg

/-- Closure of $\ell_m^\infty(0, 1)$ under real scalar multiplication. -/
theorem smul_mem_measurableBoundedIoo01 (c : ℝ) {f : lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞}
    (hf : f ∈ measurableBoundedIoo01) :
    c • f ∈ measurableBoundedIoo01 :=
  measurable_const.mul hf

/-- The measurable subspace $\ell_m^\infty(0, 1)$ is topologically closed in $\ell^\infty(0, 1)$. -/
theorem isClosed_measurableBoundedIoo01 : IsClosed measurableBoundedIoo01 := by
  refine IsSeqClosed.isClosed fun seq h hmem htend ↦ ?_
  refine measurable_of_tendsto_metrizable hmem (tendsto_pi_nhds.mpr fun u ↦ ?_)
  exact ((lp.lipschitzWith_one_eval ∞ u).continuous.tendsto h).comp htend

/-- The closed subspace $\ell_m^\infty(0, 1)$ is a Borel measurable set in $\ell^\infty(0, 1)$. -/
theorem measurableSet_measurableBoundedIoo01 : MeasurableSet measurableBoundedIoo01 :=
  isClosed_measurableBoundedIoo01.measurableSet

/-- Packages a real function `f : ℝ → ℝ` whose restriction to `(0, 1)` is bounded in absolute value
into an element of $\ell^\infty(0, 1)$. -/
noncomputable def mkBoundedIoo01 (f : ℝ → ℝ)
    (hf : BddAbove (Set.range fun u : Set.Ioo (0 : ℝ) 1 ↦ |f u.val|)) :
    lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞ :=
  ⟨fun u ↦ f u.val, memℓp_infty (by simpa only [Real.norm_eq_abs] using hf)⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.mkBoundedIoo01`. -/
theorem mkBoundedIoo01_def (f : ℝ → ℝ)
    (hf : BddAbove (Set.range fun u : Set.Ioo (0 : ℝ) 1 ↦ |f u.val|)) :
    mkBoundedIoo01 f hf =
      ⟨fun u ↦ f u.val, memℓp_infty (by simpa only [Real.norm_eq_abs] using hf)⟩ :=
  (rfl)

@[simp, grind =]
theorem mkBoundedIoo01_apply (f : ℝ → ℝ)
    (hf : BddAbove (Set.range fun u : Set.Ioo (0 : ℝ) 1 ↦ |f u.val|))
    (u : Set.Ioo (0 : ℝ) 1) :
    mkBoundedIoo01 f hf u = f u.val :=
  (rfl)

/-- Supremum-norm bound on `mkBoundedIoo01 f hf` from a pointwise bound on `Set.Ioo 0 1`. -/
theorem norm_mkBoundedIoo01_le {f : ℝ → ℝ}
    (hf : BddAbove (Set.range fun u : Set.Ioo (0 : ℝ) 1 ↦ |f u.val|)) {C : ℝ}
    (hC : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |f u| ≤ C) :
    ‖mkBoundedIoo01 f hf‖ ≤ C :=
  norm_le_of_forall_abs_le fun u ↦ hC u.val u.property

/-- If `(Set.Ioo 0 1).domRestrict f` is Borel measurable, then `mkBoundedIoo01 f hf` belongs to
`measurableBoundedIoo01`. -/
theorem mkBoundedIoo01_mem_measurableBoundedIoo01_of_restrict {f : ℝ → ℝ}
    (hf : BddAbove (Set.range fun u : Set.Ioo (0 : ℝ) 1 ↦ |f u.val|))
    (hm : Measurable ((Set.Ioo (0 : ℝ) 1).domRestrict f)) :
    mkBoundedIoo01 f hf ∈ measurableBoundedIoo01 :=
  hm

/-- If `f : ℝ → ℝ` is Borel measurable, then `mkBoundedIoo01 f hf` belongs to
`measurableBoundedIoo01`. -/
theorem mkBoundedIoo01_mem_measurableBoundedIoo01 {f : ℝ → ℝ}
    (hf : BddAbove (Set.range fun u : Set.Ioo (0 : ℝ) 1 ↦ |f u.val|)) (hm : Measurable f) :
    mkBoundedIoo01 f hf ∈ measurableBoundedIoo01 :=
  hm.comp measurable_subtypeVal

/-- Canonical linear isometry restricting continuous functions `γ : C(unitInterval, ℝ)` to
`(0, 1)` inside $\ell^\infty(0, 1)$. -/
noncomputable def continuousToBoundedIoo01LI :
    C(unitInterval, ℝ) →ₗᵢ[ℝ] lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞ where
  toFun γ :=
    ⟨fun u ↦ γ ⟨u.val, u.property.1.le, u.property.2.le⟩,
      memℓp_infty ⟨‖γ‖, by
        rintro _ ⟨u, rfl⟩
        exact ContinuousMap.norm_coe_le_norm γ ⟨u.val, u.property.1.le, u.property.2.le⟩⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' γ := by
    let g : lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞ :=
      ⟨fun u ↦ γ ⟨u.val, u.property.1.le, u.property.2.le⟩,
        memℓp_infty ⟨‖γ‖, by
          rintro _ ⟨u, rfl⟩
          exact ContinuousMap.norm_coe_le_norm γ ⟨u.val, u.property.1.le, u.property.2.le⟩⟩⟩
    have hg (u : Set.Ioo (0 : ℝ) 1) :
        g u = γ ⟨u.val, u.property.1.le, u.property.2.le⟩ := rfl
    change ‖g‖ = ‖γ‖
    refine le_antisymm ?_ ?_
    · exact norm_le_of_forall_abs_le fun u ↦ by
        simpa only [Real.norm_eq_abs, hg] using
          ContinuousMap.norm_coe_le_norm γ ⟨u.val, u.property.1.le, u.property.2.le⟩
    · refine ContinuousMap.norm_le _ (norm_nonneg g) |>.mpr fun x ↦ ?_
      have ht_Ioo (k : ℕ) :
          (1 - 1 / ((k : ℝ) + 2)) * x.val + (1 / ((k : ℝ) + 2)) * ((0 +
            1) / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
        convexMid_mem_Ioo zero_lt_one x.property k
      have hsub : Tendsto (fun k : ℕ ↦
          (⟨(1 - 1 / ((k : ℝ) + 2)) * x.val + (1 / ((k : ℝ) + 2)) * ((0 + 1) / 2),
            (ht_Ioo k).1.le, (ht_Ioo k).2.le⟩ : unitInterval)) atTop (𝓝 x) :=
        tendsto_subtype_rng.mpr (tendsto_convexMid (a := 0) (b := 1) (x := x.val))
      have hnorm : Tendsto (fun k : ℕ ↦
          ‖γ ⟨(1 - 1 / ((k : ℝ) + 2)) * x.val + (1 / ((k : ℝ) + 2)) * ((0 + 1) / 2),
            (ht_Ioo k).1.le, (ht_Ioo k).2.le⟩‖) atTop (𝓝 ‖γ x‖) :=
        ((γ.continuous.tendsto x).comp hsub).norm
      refine le_of_tendsto hnorm (Eventually.of_forall fun k ↦ ?_)
      simpa only [Real.norm_eq_abs, hg] using abs_apply_le_norm g ⟨_, ht_Ioo k⟩

@[simp, grind =]
theorem continuousToBoundedIoo01LI_apply (γ : C(unitInterval, ℝ)) (u : Set.Ioo (0 : ℝ) 1) :
    continuousToBoundedIoo01LI γ u = γ ⟨u.val, u.property.1.le, u.property.2.le⟩ :=
  (rfl)

/-- Every image `continuousToBoundedIoo01LI γ` lies in the measurable subspace
`measurableBoundedIoo01`. -/
theorem continuousToBoundedIoo01LI_mem_measurableBoundedIoo01 (γ : C(unitInterval, ℝ)) :
    continuousToBoundedIoo01LI γ ∈ measurableBoundedIoo01 := by
  have hcont : Continuous (fun u : Set.Ioo (0 : ℝ) 1 ↦
      γ ⟨u.val, u.property.1.le, u.property.2.le⟩) :=
    γ.continuous.comp (Continuous.subtype_mk continuous_subtypeVal fun u ↦ ⟨u.property.1.le,
      u.property.2.le⟩)
  exact hcont.measurable

/-- For any Borel probability measure `μ` on the Polish space `C(unitInterval, ℝ)`, its pushforward
along `continuousToBoundedIoo01LI` forms a tight singleton measure set on $\ell^\infty(0, 1)$. -/
theorem isTightMeasureSet_singleton_map_continuousToBoundedIoo01LI
    (μ : Measure C(unitInterval, ℝ)) [IsProbabilityMeasure μ] :
    IsTightMeasureSet {μ.map continuousToBoundedIoo01LI} := by
  have htight : IsTightMeasureSet ({μ} : Set (Measure C(unitInterval, ℝ))) :=
    isTightMeasureSet_singleton
  simpa only [Set.image_singleton] using htight.map continuousToBoundedIoo01LI.continuous

end BoundedIoo01

/-! ### 2. Empirical quantile step representation, monotone pushforward, and measurability -/

section EmpiricalQuantile

/-- Every interior quantile level `u ∈ (0, 1)` falls into a unique half-open grid interval
`(k / n, (k + 1) / n]` for `k : Fin n` when `n ≠ 0`. -/
theorem exists_fin_mem_step_interval {n : ℕ} [NeZero n] {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ k : Fin n, (k : ℝ) / (n : ℝ) < u ∧ u ≤ ((k : ℕ) + 1 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hceil_pos : 0 < ⌈u * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (mul_pos hu.1 hn_pos)
  have hceil_le : ⌈u * (n : ℝ)⌉₊ ≤ n :=
    Nat.ceil_le.mpr ((mul_lt_mul_of_pos_right hu.2 hn_pos).trans_eq (one_mul _)).le
  let k : Fin n := ⟨⌈u * (n : ℝ)⌉₊ - 1, by omega⟩
  have hk_add : (k : ℕ) + 1 = ⌈u * (n : ℝ)⌉₊ := by dsimp [k]; omega
  refine ⟨k, ?_, ?_⟩
  · rw [div_lt_iff₀ hn_pos]
    exact Nat.lt_ceil.mp (by omega : (k : ℕ) < ⌈u * (n : ℝ)⌉₊)
  · rw [le_div_iff₀ hn_pos]
    have hle : u * (n : ℝ) ≤ (⌈u * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    rwa [← hk_add, Nat.cast_add, Nat.cast_one] at hle

private lemma cdf_empiricalFiniteMeasure_eq_card_div {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    cdf (TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ) t =
      ((Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card : ℝ) / (n : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [cdf_eq_real, Measure.real,
    TauCeti.Probability.empiricalFiniteMeasure_apply measurableSet_Iic,
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_inv_mul]
  congr 1
  have hsum : (∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ≥0∞) (x i)) =
      ((Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card : ℝ≥0∞) := by
    calc (∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ≥0∞) (x i))
        = ∑ i : Fin n, if x i ≤ t then (1 : ℝ≥0∞) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : x i ≤ t <;> simp [hi]
      _ = ((Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card : ℝ≥0∞) := by simp
  rw [hsum, ENNReal.toReal_natCast]

/-- Exact finite-sample quantile step identity: on `((k : ℝ) / n, ((k : ℕ) + 1 : ℝ) / n] ∩ (0, 1)`,
the quantile of `TauCeti.Probability.empiricalFiniteMeasure x` equals `sortTuple n x k`, even in
the presence of arbitrary ties among sample entries. -/
theorem empiricalFiniteMeasure_quantile_eq_sortTuple {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {k : Fin n} {u : ℝ} (hk_lt : (k : ℝ) / (n : ℝ) < u)
    (hu_le : u ≤ ((k : ℕ) + 1 : ℝ) / (n : ℝ)) (hu_lt_one : u < 1) :
    (TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ).quantile u = sortTuple n x k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hu_pos : 0 < u := (div_nonneg (Nat.cast_nonneg _) hn_pos.le).trans_lt hk_lt
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [Measure.quantile_le_iff _ hu_pos hu_lt_one, cdf_empiricalFiniteMeasure_eq_card_div,
    sortTuple_apply, TauCeti.orderStatistic_le_iff]
  constructor
  · intro h
    have hlt_real : ((k : ℕ) : ℝ) < ((Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card : ℝ) :=
      (div_lt_div_iff_of_pos_right hn_pos).mp (hk_lt.trans_le h)
    exact Nat.cast_lt.mp hlt_real
  · intro h
    have hle_real : ((k : ℕ) + 1 : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card : ℝ) :=
      by exact_mod_cast h
    exact hu_le.trans ((div_le_div_iff_of_pos_right hn_pos).mpr hle_real)

/-- Probability-measure form of `empiricalFiniteMeasure_quantile_eq_sortTuple` for
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem empiricalMeasureOfFintype_quantile_eq_sortTuple {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) {k : Fin n} {u : ℝ} (hk_lt : (k : ℝ) / (n : ℝ) < u)
    (hu_le : u ≤ ((k : ℕ) + 1 : ℝ) / (n : ℝ)) (hu_lt_one : u < 1) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).quantile u = sortTuple n x k := by
  have hmeas : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) =
      (TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ) := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
      TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
  rw [hmeas]
  exact empiricalFiniteMeasure_quantile_eq_sortTuple x hk_lt hu_le hu_lt_one

/-- Monotone equivariance of finite empirical quantiles without any continuity hypothesis: if
`φ : ℝ → ℝ` is monotone nondecreasing on a set `s` containing all entries of `x : Fin n → ℝ`, then
for every `u ∈ (0, 1)`, the empirical quantile of `φ ∘ x` at `u` equals `φ` applied to the
empirical quantile of `x` at `u`. -/
theorem empiricalFiniteMeasure_comp_quantile_of_monotoneOn {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {s : Set ℝ} (hx : ∀ i, x i ∈ s) {φ : ℝ → ℝ} (hφ : MonotoneOn φ s) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (TauCeti.Probability.empiricalFiniteMeasure (φ ∘ x) : Measure ℝ).quantile u =
      φ ((TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ).quantile u) := by
  obtain ⟨k, hk_lt, hu_le⟩ := exists_fin_mem_step_interval (n := n) hu
  rw [empiricalFiniteMeasure_quantile_eq_sortTuple (φ ∘ x) hk_lt hu_le hu.2,
    empiricalFiniteMeasure_quantile_eq_sortTuple x hk_lt hu_le hu.2,
    sortTuple_apply, sortTuple_apply, TauCeti.orderStatistic_comp_of_monotoneOn φ hφ hx k]

/-- Pushforward form of `empiricalFiniteMeasure_comp_quantile_of_monotoneOn` for a Borel-measurable
map `φ : ℝ → ℝ` that is monotone on the sample entries, without continuity hypotheses. -/
theorem empiricalFiniteMeasure_map_quantile_of_monotoneOn {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {s : Set ℝ} (hx : ∀ i, x i ∈ s) {φ : ℝ → ℝ} (hφ : MonotoneOn φ s) (hφm : Measurable φ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ((TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ).map φ).quantile u =
      φ ((TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ).quantile u) := by
  have hmap : (TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ).map φ =
      (TauCeti.Probability.empiricalFiniteMeasure (φ ∘ x) : Measure ℝ) := by
    rw [← FiniteMeasure.toMeasure_map, TauCeti.Probability.map_empiricalFiniteMeasure hφm x]
  rw [hmap]
  exact empiricalFiniteMeasure_comp_quantile_of_monotoneOn x hx hφ hu

/-- Uniform boundedness of the empirical quantile function of `x : Fin n → ℝ` on `(0, 1)`. -/
theorem bddAbove_empiricalFiniteMeasure_quantile (n : ℕ) (x : Fin n → ℝ) :
    BddAbove (Set.range fun u : Set.Ioo (0 : ℝ) 1 ↦
      |(TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ).quantile u.val|) := by
  refine ⟨‖x‖, ?_⟩
  rintro _ ⟨u, rfl⟩
  dsimp only
  rcases eq_or_ne n 0 with rfl | hn
  · simp [norm_nonneg]
  · have : NeZero n := ⟨hn⟩
    obtain ⟨k, hk_lt, hu_le⟩ := exists_fin_mem_step_interval (n := n) u.property
    rw [empiricalFiniteMeasure_quantile_eq_sortTuple x hk_lt hu_le u.property.2, sortTuple_apply,
      TauCeti.orderStatistic_def, ← Real.norm_eq_abs]
    exact norm_le_pi_norm x (Tuple.sort x k)

/-- The finite-sample empirical quantile function packaged as an element of $\ell^\infty(0, 1)$,
sending `u ∈ (0, 1)` to `(TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ).quantile u.1`.
-/
noncomputable def empiricalQuantileBounded (n : ℕ) (x : Fin n → ℝ) :
    lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞ :=
  mkBoundedIoo01 (TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ).quantile
    (bddAbove_empiricalFiniteMeasure_quantile n x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.empiricalQuantileBounded`. -/
theorem empiricalQuantileBounded_def (n : ℕ) (x : Fin n → ℝ) :
    empiricalQuantileBounded n x =
      mkBoundedIoo01 (TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ).quantile
        (bddAbove_empiricalFiniteMeasure_quantile n x) :=
  (rfl)

@[simp, grind =]
theorem empiricalQuantileBounded_apply (n : ℕ) (x : Fin n → ℝ) (u : Set.Ioo (0 : ℝ) 1) :
    empiricalQuantileBounded n x u =
      (TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ).quantile u.val :=
  (rfl)

/-- For an empty sample (`n = 0`), `empiricalQuantileBounded 0 x` is the zero element of
$\ell^\infty(0, 1)$. -/
@[simp]
theorem empiricalQuantileBounded_zero (x : Fin 0 → ℝ) :
    empiricalQuantileBounded 0 x = 0 := by
  ext u
  simp

/-- Every empirical quantile function `empiricalQuantileBounded n x` lies in
`measurableBoundedIoo01`. -/
theorem empiricalQuantileBounded_mem_measurableBoundedIoo01 (n : ℕ) (x : Fin n → ℝ) :
    empiricalQuantileBounded n x ∈ measurableBoundedIoo01 :=
  mkBoundedIoo01_mem_measurableBoundedIoo01 _ (Measure.measurable_quantile _)

private lemma sortTuple_sub_le_norm (n : ℕ) (x y : Fin n → ℝ) (k : Fin n) :
    sortTuple n x k - sortTuple n y k ≤ ‖x - y‖ := by
  rw [sub_le_iff_le_add', sortTuple_apply, sortTuple_apply, TauCeti.orderStatistic_le_iff]
  have hyk : (k : ℕ) < (Finset.univ.filter fun i : Fin n ↦ y i ≤ TauCeti.orderStatistic k y).card :=
    (TauCeti.orderStatistic_le_iff k y (TauCeti.orderStatistic k y)).mp le_rfl
  refine hyk.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hpi : |x i - y i| ≤ ‖x - y‖ := by
    have h := norm_le_pi_norm (x - y) i
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using h
  linarith [le_abs_self (x i - y i)]

private lemma abs_sortTuple_sub_le_norm (n : ℕ) (x y : Fin n → ℝ) (k : Fin n) :
    |sortTuple n x k - sortTuple n y k| ≤ ‖x - y‖ := by
  refine abs_sub_le_iff.mpr ⟨sortTuple_sub_le_norm n x y k, ?_⟩
  simpa only [norm_sub_rev] using sortTuple_sub_le_norm n y x k

/-- The empirical quantile map `empiricalQuantileBounded n : (Fin n → ℝ) → ℓ^∞(0, 1)` is
`1`-Lipschitz with respect to the supremum norms on `Fin n → ℝ` and $\ell^\infty(0, 1)$. -/
theorem lipschitzWith_empiricalQuantileBounded (n : ℕ) :
    LipschitzWith 1 (empiricalQuantileBounded n) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine norm_le_of_forall_abs_le fun u ↦ ?_
  change |empiricalQuantileBounded n x u - empiricalQuantileBounded n y u| ≤ ‖x - y‖
  rcases eq_or_ne n 0 with rfl | hn
  · simp [norm_nonneg]
  · have : NeZero n := ⟨hn⟩
    obtain ⟨k, hk_lt, hu_le⟩ := exists_fin_mem_step_interval (n := n) u.property
    rw [empiricalQuantileBounded_apply, empiricalQuantileBounded_apply,
      empiricalFiniteMeasure_quantile_eq_sortTuple x hk_lt hu_le u.property.2,
      empiricalFiniteMeasure_quantile_eq_sortTuple y hk_lt hu_le u.property.2]
    exact abs_sortTuple_sub_le_norm n x y k

/-- Continuity of `empiricalQuantileBounded n` from `Fin n → ℝ` into $\ell^\infty(0, 1)$. -/
@[fun_prop]
theorem continuous_empiricalQuantileBounded (n : ℕ) :
    Continuous (empiricalQuantileBounded n) :=
  (lipschitzWith_empiricalQuantileBounded n).continuous

/-- Borel measurability of `empiricalQuantileBounded n` from `Fin n → ℝ` into $\ell^\infty(0, 1)$.
-/
@[fun_prop]
theorem measurable_empiricalQuantileBounded (n : ℕ) :
    Measurable (empiricalQuantileBounded n) :=
  (continuous_empiricalQuantileBounded n).measurable

end EmpiricalQuantile

end PaperLib.ProbabilityTheory

/-! ### 3. Endpoint-extended quantile `quantileExt` and Baire-1 continuous approximation -/

namespace PaperLib.MeasureTheory.Measure

section QuantileExt

open _root_.MeasureTheory.Measure

/-- Endpoint-extended quantile function of `μ : Measure ℝ`, extending `μ.quantile` on `(0, 1)` to
`(-∞, 0]` by `sInf (μ.quantile '' Set.Ioo 0 1)` and to `[1, ∞)` by
`sSup (μ.quantile '' Set.Ioo 0 1)`. -/
noncomputable def quantileExt (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then sInf (μ.quantile '' Set.Ioo (0 : ℝ) 1)
  else if u < 1 then μ.quantile u
  else sSup (μ.quantile '' Set.Ioo (0 : ℝ) 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.Measure.quantileExt`. -/
theorem quantileExt_def (μ : Measure ℝ) (u : ℝ) :
    quantileExt μ u =
      if u ≤ 0 then sInf (μ.quantile '' Set.Ioo (0 : ℝ) 1)
      else if u < 1 then μ.quantile u
      else sSup (μ.quantile '' Set.Ioo (0 : ℝ) 1) :=
  (rfl)

@[simp, grind =]
theorem quantileExt_of_mem_Ioo (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    quantileExt μ u = μ.quantile u := by
  rw [quantileExt_def, ite_eq_right (not_le.mpr hu.1), ite_eq_left hu.2]

/-- On `(-∞, 0]`, `quantileExt μ` takes the value `sInf (μ.quantile '' Set.Ioo 0 1)`. -/
theorem quantileExt_of_nonpos (μ : Measure ℝ) {u : ℝ} (hu : u ≤ 0) :
    quantileExt μ u = sInf (μ.quantile '' Set.Ioo (0 : ℝ) 1) := by
  rw [quantileExt_def, ite_eq_left hu]

/-- On `[1, ∞)`, `quantileExt μ` takes the value `sSup (μ.quantile '' Set.Ioo 0 1)`. -/
theorem quantileExt_of_one_le (μ : Measure ℝ) {u : ℝ} (hu : 1 ≤ u) :
    quantileExt μ u = sSup (μ.quantile '' Set.Ioo (0 : ℝ) 1) := by
  rw [quantileExt_def, ite_eq_right (by linarith : ¬ u ≤ 0), ite_eq_right (not_lt.mpr hu)]

private lemma half_mem_Ioo01 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num

private lemma bddBelow_image_quantile_Ioo {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) :
    BddBelow (μ.quantile '' Set.Ioo (0 : ℝ) 1) := by
  refine ⟨-M, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (abs_le.mp (hM u hu)).1

private lemma bddAbove_image_quantile_Ioo {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) :
    BddAbove (μ.quantile '' Set.Ioo (0 : ℝ) 1) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (abs_le.mp (hM u hu)).2

private lemma one_le_cdf_of_forall_quantile_le {μ : Measure ℝ} {B : ℝ}
    (hB : ∀ u ∈ Set.Ioo (0 : ℝ) 1, μ.quantile u ≤ B) : 1 ≤ cdf μ B := by
  by_contra! hlt
  have h0 : 0 ≤ cdf μ B := cdf_nonneg μ B
  let u : ℝ := (cdf μ B + 1) / 2
  have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hle : u ≤ cdf μ B := (quantile_le_iff μ hu.1 hu.2).mp (hB u hu)
  dsimp [u] at hle
  linarith

private lemma neg_le_of_one_le_cdf {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) {x : ℝ} (hx : 1 ≤ cdf μ x) : -M ≤ x := by
  by_contra! hlt
  have hhalf : -M ≤ μ.quantile (1 / 2) := (abs_le.mp (hM (1 / 2) half_mem_Ioo01)).1
  have hcdf_lt : cdf μ x < 1 / 2 :=
    (lt_quantile_iff μ (by norm_num) (by norm_num)).mp (hlt.trans_le hhalf)
  linarith

/-- If `|μ.quantile u| ≤ M` for all `u ∈ (0, 1)`, then `|μ.quantile u| ≤ M` holds globally for all
`u : ℝ` (including `u = 1` and the regions `u ≤ 0` and `1 < u`). -/
theorem abs_quantile_le_of_bdd {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) (u : ℝ) :
    |μ.quantile u| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (1 / 2) half_mem_Ioo01)
  rcases le_or_gt u 0 with hu0 | hu0
  · simp [quantile_of_nonpos μ hu0, hM0]
  rcases lt_or_ge u 1 with hu1 | hu1
  · exact hM u ⟨hu0, hu1⟩
  rcases eq_or_lt_of_le hu1 with rfl | hu1'
  · have hM_mem : M ∈ {x : ℝ | 1 ≤ cdf μ x} :=
      one_le_cdf_of_forall_quantile_le fun v hv ↦ (le_abs_self _).trans (hM v hv)
    have hlow : ∀ x ∈ {x : ℝ | 1 ≤ cdf μ x}, -M ≤ x := fun _ hx ↦ neg_le_of_one_le_cdf hM hx
    rw [quantile_def, abs_le]
    exact ⟨le_csInf ⟨M, hM_mem⟩ hlow, csInf_le ⟨-M, hlow⟩ hM_mem⟩
  · simp [quantile_of_one_lt μ hu1', hM0]

/-- If `|μ.quantile u| ≤ M` for all `u ∈ (0, 1)`, then `|quantileExt μ u| ≤ M` holds for all
`u : ℝ`. -/
theorem abs_quantileExt_le_of_bdd {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) (u : ℝ) :
    |quantileExt μ u| ≤ M := by
  have hne : (μ.quantile '' Set.Ioo (0 : ℝ) 1).Nonempty := ⟨_, ⟨1 / 2, half_mem_Ioo01, rfl⟩⟩
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [quantileExt_of_nonpos μ hu0, abs_le]
    refine ⟨le_csInf hne ?_, (csInf_le (bddBelow_image_quantile_Ioo hM)
      ⟨1 / 2, half_mem_Ioo01, rfl⟩).trans (abs_le.mp (hM (1 / 2) half_mem_Ioo01)).2⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (abs_le.mp (hM v hv)).1
  rcases lt_or_ge u 1 with hu1 | hu1
  · rw [quantileExt_of_mem_Ioo μ ⟨hu0, hu1⟩]
    exact hM u ⟨hu0, hu1⟩
  · rw [quantileExt_of_one_le μ hu1, abs_le]
    refine ⟨(abs_le.mp (hM (1 / 2) half_mem_Ioo01)).1.trans
      (le_csSup (bddAbove_image_quantile_Ioo hM) ⟨1 / 2, half_mem_Ioo01, rfl⟩),
      csSup_le hne ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (abs_le.mp (hM v hv)).2

/-- When `μ.quantile` is bounded on `(0, 1)`, `quantileExt μ` is monotone nondecreasing on `ℝ`. -/
theorem monotone_quantileExt {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) :
    Monotone (quantileExt μ) := by
  intro u v huv
  have hbb := bddBelow_image_quantile_Ioo hM
  have hba := bddAbove_image_quantile_Ioo hM
  have hinf_le_sup : sInf (μ.quantile '' Set.Ioo (0 : ℝ) 1) ≤
      sSup (μ.quantile '' Set.Ioo (0 : ℝ) 1) :=
    (csInf_le hbb ⟨1 / 2, half_mem_Ioo01, rfl⟩).trans (le_csSup hba ⟨1 / 2, half_mem_Ioo01, rfl⟩)
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [quantileExt_of_nonpos μ hu0]
    rcases le_or_gt v 0 with hv0 | hv0
    · rw [quantileExt_of_nonpos μ hv0]
    rcases lt_or_ge v 1 with hv1 | hv1
    · rw [quantileExt_of_mem_Ioo μ ⟨hv0, hv1⟩]
      exact csInf_le hbb ⟨v, ⟨hv0, hv1⟩, rfl⟩
    · rw [quantileExt_of_one_le μ hv1]
      exact hinf_le_sup
  rcases lt_or_ge u 1 with hu1 | hu1
  · rw [quantileExt_of_mem_Ioo μ ⟨hu0, hu1⟩]
    rcases lt_or_ge v 1 with hv1 | hv1
    · rw [quantileExt_of_mem_Ioo μ ⟨hu0.trans_le huv, hv1⟩]
      exact monotoneOn_quantile μ ⟨hu0, hu1⟩ ⟨hu0.trans_le huv, hv1⟩ huv
    · rw [quantileExt_of_one_le μ hv1]
      exact le_csSup hba ⟨u, ⟨hu0, hu1⟩, rfl⟩
  · rw [quantileExt_of_one_le μ hu1, quantileExt_of_one_le μ (hu1.trans huv)]

/-- When `μ.quantile` is bounded on `(0, 1)`, `quantileExt μ 1 = μ.quantile 1`. -/
theorem quantileExt_one_eq_quantile_one {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) :
    quantileExt μ 1 = μ.quantile 1 := by
  rw [quantileExt_of_one_le μ le_rfl, quantile_def]
  have hne_q : (μ.quantile '' Set.Ioo (0 : ℝ) 1).Nonempty := ⟨_, ⟨1 / 2, half_mem_Ioo01, rfl⟩⟩
  have hba := bddAbove_image_quantile_Ioo hM
  let S := sSup (μ.quantile '' Set.Ioo (0 : ℝ) 1)
  have hS_mem : S ∈ {x : ℝ | 1 ≤ cdf μ x} :=
    one_le_cdf_of_forall_quantile_le fun u hu ↦ le_csSup hba ⟨u, hu, rfl⟩
  have hlow : ∀ x ∈ {x : ℝ | 1 ≤ cdf μ x}, -M ≤ x := fun _ hx ↦ neg_le_of_one_le_cdf hM hx
  refine le_antisymm ?_ (csInf_le ⟨-M, hlow⟩ hS_mem)
  refine csSup_le hne_q ?_
  rintro _ ⟨u, hu, rfl⟩
  exact le_csInf ⟨S, hS_mem⟩ fun x hx ↦ (quantile_le_iff μ hu.1 hu.2).mpr (hu.2.le.trans hx)

/-- Right-hand endpoint limit at `0`: when bounded on `(0, 1)`, `μ.quantile u → quantileExt μ 0`
as `u → 0⁺`. -/
theorem tendsto_quantile_nhdsGT_zero_quantileExt {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) :
    Tendsto μ.quantile (𝓝[>] 0) (𝓝 (quantileExt μ 0)) := by
  rw [quantileExt_of_nonpos μ le_rfl]
  have hne : (μ.quantile '' Set.Ioo (0 : ℝ) 1).Nonempty := ⟨_, ⟨1 / 2, half_mem_Ioo01, rfl⟩⟩
  have hbb := bddBelow_image_quantile_Ioo hM
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    exact ha.trans_le (csInf_le hbb ⟨u, hu, rfl⟩)
  · obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hu₀_lt⟩ := exists_lt_of_csInf_lt hne hb
    filter_upwards [Ioo_mem_nhdsGT hu₀.1] with u hu
    exact (monotoneOn_quantile μ ⟨hu.1, hu.2.trans hu₀.2⟩ hu₀ hu.2.le).trans_lt hu₀_lt

/-- Left-hand endpoint limit at `1`: when bounded on `(0, 1)`, `μ.quantile u → quantileExt μ 1`
as `u → 1⁻`. -/
theorem tendsto_quantile_nhdsLT_one_quantileExt {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) :
    Tendsto μ.quantile (𝓝[<] 1) (𝓝 (quantileExt μ 1)) := by
  rw [quantileExt_of_one_le μ le_rfl]
  have hne : (μ.quantile '' Set.Ioo (0 : ℝ) 1).Nonempty := ⟨_, ⟨1 / 2, half_mem_Ioo01, rfl⟩⟩
  have hba := bddAbove_image_quantile_Ioo hM
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨u₀, hu₀, rfl⟩, ha_lt⟩ := exists_lt_of_lt_csSup hne ha
    filter_upwards [Ioo_mem_nhdsLT hu₀.2] with u hu
    exact ha_lt.trans_le (monotoneOn_quantile μ hu₀ ⟨hu₀.1.trans hu.1, hu.2⟩ hu.1.le)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
    exact (le_csSup hba ⟨u, hu, rfl⟩).trans_lt hb

/-- When bounded on `(0, 1)`, `quantileExt μ` is left-continuous at every level `u ∈ (0, 1]`. -/
theorem continuousWithinAt_Iio_quantileExt {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    ContinuousWithinAt (quantileExt μ) (Set.Iio u) u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
  · refine (tendsto_quantile_nhdsLT_one_quantileExt hM).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
    exact (quantileExt_of_mem_Ioo μ hv).symm
  · rw [ContinuousWithinAt, quantileExt_of_mem_Ioo μ ⟨hu.1, hu_lt⟩]
    refine (continuousWithinAt_Iio_quantile μ hu_lt).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hu.1] with v hv
    exact (quantileExt_of_mem_Ioo μ ⟨hv.1, hv.2.trans hu_lt⟩).symm

/-- For every Borel measure `μ` on `ℝ`, `quantileExt μ` is Borel measurable. -/
@[fun_prop]
theorem measurable_quantileExt (μ : Measure ℝ) : Measurable (quantileExt μ) := by
  unfold quantileExt
  exact measurable_const.ite measurableSet_Iic
    (μ.measurable_quantile.ite measurableSet_Iio measurable_const)

/-- For any atomless probability measure `P` on `ℝ` and any measure `μ` on `ℝ`, `μ.quantile` and
`quantileExt μ` agree `P`-almost everywhere along `cdf P`. -/
theorem ae_quantile_cdf_eq_quantileExt_cdf (μ P : Measure ℝ) [IsProbabilityMeasure P]
    [NullSingletonClass P] :
    ∀ᵐ x ∂P, μ.quantile (cdf P x) = quantileExt μ (cdf P x) := by
  have hmeas_cdf : Measurable (cdf P) := (cdf P).mono.measurable
  have hnull : P {x : ℝ | cdf P x ∉ Set.Ioo (0 : ℝ) 1} = 0 := by
    have hpre : {x : ℝ | cdf P x ∉ Set.Ioo (0 : ℝ) 1} = cdf P ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply hmeas_cdf measurableSet_Ioo.compl,
      P.cdf_map_eq_volume_restrict, Measure.restrict_apply measurableSet_Ioo.compl]
    have hdiff : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
      rintro u ⟨hnot, hu0, hu1⟩
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt] at hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases eq_or_lt_of_le hu0 with rfl | hu0'
      · exact Or.inl rfl
      · exact Or.inr (le_antisymm hu1 (hnot hu0'))
    exact measure_mono_null hdiff
      (((Set.countable_singleton (1 : ℝ)).insert 0).measure_zero volume)
  filter_upwards [ae_iff.mpr hnull] with x hx
  exact (quantileExt_of_mem_Ioo μ hx).symm

private lemma monotoneOn_quantile_Ioc {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) :
    MonotoneOn μ.quantile (Set.Ioc (0 : ℝ) 1) := by
  intro u hu v hv huv
  have hq : ∀ w ∈ Set.Ioc (0 : ℝ) 1, μ.quantile w = quantileExt μ w := fun w hw ↦ by
    rcases eq_or_lt_of_le hw.2 with rfl | hw_lt
    · exact (quantileExt_one_eq_quantile_one hM).symm
    · exact (quantileExt_of_mem_Ioo μ ⟨hw.1, hw_lt⟩).symm
  rw [hq u hu, hq v hv]
  exact monotone_quantileExt hM huv

private lemma monotone_clampedQuantile {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) (k : ℕ) :
    Monotone (fun t : ℝ ↦ μ.quantile (min 1 (max ((1 / ((k : ℝ) + 2)) ^ 2) t))) := by
  intro s t hst
  have hδ2_pos : (0 : ℝ) < (1 / ((k : ℝ) + 2)) ^ 2 := by positivity
  exact monotoneOn_quantile_Ioc hM
    ⟨lt_min zero_lt_one (hδ2_pos.trans_le (le_max_left _ _)), min_le_left _ _⟩
    ⟨lt_min zero_lt_one (hδ2_pos.trans_le (le_max_left _ _)), min_le_left _ _⟩
    (min_le_min_left 1 (max_le_max_left _ hst))

/-- **Baire-1 continuous approximation of bounded quantile functions**: if `|μ.quantile u| ≤ M` on
`(0, 1)`, there exists a sequence of continuous functions `q_seq : ℕ → ℝ → ℝ` uniformly bounded in
absolute value by `M` converging pointwise everywhere on `ℝ` to `μ.quantile`. -/
theorem exists_continuous_bdd_tendsto_quantile {μ : Measure ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |μ.quantile u| ≤ M) :
    ∃ q_seq : ℕ → ℝ → ℝ,
      (∀ k, Continuous (q_seq k)) ∧
      (∀ k v, |q_seq k v| ≤ M) ∧
      ∀ v : ℝ, Tendsto (fun k ↦ q_seq k v) atTop (𝓝 (μ.quantile v)) := by
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let g : ℕ → ℝ → ℝ := fun k t ↦ μ.quantile (min 1 (max ((δ k) ^ 2) t))
  let A : ℕ → ℝ → ℝ := fun k v ↦ ((k : ℝ) + 2) * ∫ t in (v - δ k)..v, g k t
  let ψ : ℕ → ℝ → ℝ := fun k v ↦
    max 0 (min 1 (min (((k : ℝ) + 2) * v) (((k : ℝ) + 2) * (1 + δ k - v))))
  have hg_mono : ∀ k, Monotone (g k) := fun k ↦ monotone_clampedQuantile hM k
  have hkδ : ∀ k : ℕ, ((k : ℝ) + 2) * δ k = 1 := fun k ↦
    mul_one_div_cancel (by positivity : (0 : ℝ) < (k : ℝ) + 2).ne'
  refine ⟨fun k v ↦ ψ k v * A k v, ?_, ?_, ?_⟩
  · intro k
    have hg_int : ∀ a b : ℝ, IntervalIntegrable (g k) volume a b :=
      fun _ _ ↦ (hg_mono k).intervalIntegrable
    have hprim : Continuous (fun v : ℝ ↦ ∫ t in (0 : ℝ)..v, g k t) :=
      intervalIntegral.continuous_primitive hg_int 0
    have hA_eq : A k = fun v ↦ ((k : ℝ) + 2) *
        ((∫ t in (0 : ℝ)..v, g k t) - ∫ t in (0 : ℝ)..(v - δ k), g k t) := by
      ext v
      dsimp only [A]
      rw [intervalIntegral.integral_interval_sub_left (hg_int 0 v) (hg_int 0 (v - δ k))]
    have hA_cont : Continuous (A k) := by
      rw [hA_eq]
      exact continuous_const.mul (hprim.sub (hprim.comp (continuous_id.sub continuous_const)))
    have hψ_cont : Continuous (ψ k) := by dsimp only [ψ]; fun_prop
    exact hψ_cont.mul hA_cont
  · intro k v
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hδ_pos : 0 < δ k := by dsimp [δ]; positivity
    have hlow : ∫ _ in (v - δ k)..v, (-M : ℝ) ≤ ∫ t in (v - δ k)..v, g k t :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hg_mono k).intervalIntegrable fun t _ ↦ (abs_le.mp (abs_quantile_le_of_bdd hM _)).1
    have hhigh : ∫ t in (v - δ k)..v, g k t ≤ ∫ _ in (v - δ k)..v, (M : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (hg_mono k).intervalIntegrable
        intervalIntegrable_const fun t _ ↦ (abs_le.mp (abs_quantile_le_of_bdd hM _)).2
    simp only [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at hlow hhigh
    have hA_le : |A k v| ≤ M := abs_le.mpr
      ⟨by have := mul_le_mul_of_nonneg_left hlow hk_pos.le; dsimp [A]; nlinarith [hkδ k],
       by have := mul_le_mul_of_nonneg_left hhigh hk_pos.le; dsimp [A]; nlinarith [hkδ k]⟩
    have hψ0 : 0 ≤ ψ k v := le_max_left _ _
    have hψ1 : ψ k v ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [abs_mul, abs_of_nonneg hψ0]
    exact (mul_le_mul hψ1 hA_le (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  · intro v
    have hδ_tend : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_two_atTop_nhds_zero
    rcases le_or_gt v 0 with hv0 | hv0
    · rw [quantile_of_nonpos μ hv0]
      refine tendsto_const_nhds.congr fun k ↦ ?_
      have hkv : ((k : ℝ) + 2) * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hv0
      have hψ_zero : ψ k v = 0 :=
        max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hkv))
      simp [hψ_zero]
    rcases lt_or_ge 1 v with hv1 | hv1
    · rw [quantile_of_one_lt μ hv1]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hδ_tend.eventually (gt_mem_nhds (sub_pos.mpr hv1))] with k hk
      have hneg : ((k : ℝ) + 2) * (1 + δ k - v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hψ_zero : ψ k v = 0 :=
        max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans hneg))
      simp [hψ_zero]
    · have hv_Ioc : v ∈ Set.Ioc (0 : ℝ) 1 := ⟨hv0, hv1⟩
      have hq_eq : μ.quantile v = quantileExt μ v := by
        rcases eq_or_lt_of_le hv1 with rfl | hv_lt
        · exact (quantileExt_one_eq_quantile_one hM).symm
        · exact (quantileExt_of_mem_Ioo μ ⟨hv0, hv_lt⟩).symm
      rw [hq_eq]
      have hδ2_tend : Tendsto (fun k ↦ (δ k) ^ 2) atTop (𝓝 0) := by simpa using hδ_tend.pow 2
      have hleft_tend : Tendsto (fun k ↦ v - δ k) atTop (𝓝[<] v) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using tendsto_const_nhds.sub hδ_tend)
          (Eventually.of_forall fun k ↦ sub_lt_self v (by dsimp [δ]; positivity))
      have hq_left : Tendsto (fun k ↦ quantileExt μ (v - δ k)) atTop (𝓝 (quantileExt μ v)) :=
        (continuousWithinAt_Iio_quantileExt hM hv_Ioc).tendsto.comp hleft_tend
      have hA_tend : Tendsto (fun k ↦ A k v) atTop (𝓝 (quantileExt μ v)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hq_left tendsto_const_nhds ?_ ?_
        · filter_upwards [hδ_tend.eventually (gt_mem_nhds (half_pos hv0)),
            hδ2_tend.eventually (gt_mem_nhds (half_pos hv0))] with k hk1 hk2
          have hδ_pos : 0 < δ k := by dsimp [δ]; positivity
          have hlow : ∫ _ in (v - δ k)..v, g k (v - δ k) ≤ ∫ t in (v - δ k)..v, g k t :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hg_mono k).intervalIntegrable fun t ht ↦ hg_mono k ht.1
          simp only [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at hlow
          have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
          have hg_eval : g k (v - δ k) = quantileExt μ (v - δ k) := by
            dsimp [g]
            rw [max_eq_right (by linarith), min_eq_right (by linarith),
              quantileExt_of_mem_Ioo μ ⟨by linarith, by linarith⟩]
          rw [← mul_assoc, hkδ k, one_mul, hg_eval] at hmul
          exact hmul
        · filter_upwards [hδ2_tend.eventually (gt_mem_nhds hv0)] with k hk2
          have hδ_pos : 0 < δ k := by dsimp [δ]; positivity
          have hhigh : ∫ t in (v - δ k)..v, g k t ≤ ∫ _ in (v - δ k)..v, g k v :=
            intervalIntegral.integral_mono_on (by linarith) (hg_mono k).intervalIntegrable
              intervalIntegrable_const fun t ht ↦ hg_mono k ht.2
          simp only [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at hhigh
          have hmul := mul_le_mul_of_nonneg_left hhigh (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
          have hg_eval : g k v = quantileExt μ v := by
            dsimp [g]
            rw [max_eq_right hk2.le, min_eq_right hv1, hq_eq]
          rw [← mul_assoc, hkδ k, one_mul, hg_eval] at hmul
          exact hmul
      refine hA_tend.congr' ?_
      filter_upwards [hδ_tend.eventually (gt_mem_nhds hv0)] with k hk
      have h1 : 1 ≤ ((k : ℝ) + 2) * v := by nlinarith [hkδ k]
      have h2 : 1 ≤ ((k : ℝ) + 2) * (1 + δ k - v) := by nlinarith [hkδ k]
      have hψ_one : ψ k v = 1 := by
        dsimp [ψ]
        rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
      rw [hψ_one, one_mul]

end QuantileExt

end PaperLib.MeasureTheory.Measure

/-! ### 4. Compact-interval bounded-away density regularity -/

namespace PaperLib.ProbabilityTheory

open PaperLib.MeasureTheory.Measure

/-- Hypothesis bundle stating that a Borel measure `P` on `ℝ` is a probability measure supported on
`[a, b]` with a continuous Radon–Nikodym density `f` that is strictly bounded away from zero on
`[a, b]` and vanishes outside `[a, b]`. -/
structure HasBoundedAwayIntervalDensity (P : Measure ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- `P` is a probability measure on `ℝ`. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The support endpoints satisfy `a ≤ b`. -/
  le_endpoints : a ≤ b
  /-- `P` equals Lebesgue measure weighted by `ENNReal.ofReal ∘ f`. -/
  eq_withDensity : P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  /-- The density `f` is continuous on `[a, b]`. -/
  continuousOn_Icc : ContinuousOn f (Set.Icc a b)
  /-- The density `f` admits a strictly positive uniform lower bound on `[a, b]`. -/
  exists_pos_lower_bound : ∃ c > 0, ∀ x ∈ Set.Icc a b, c ≤ f x
  /-- Outside `[a, b]`, the density `f` vanishes identically. -/
  eq_zero_of_notMem_Icc : ∀ x ∉ Set.Icc a b, f x = 0

/-- Propositional unfolding of `PaperLib.ProbabilityTheory.HasBoundedAwayIntervalDensity`. -/
theorem hasBoundedAwayIntervalDensity_def (P : Measure ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    HasBoundedAwayIntervalDensity P f a b =
      (IsProbabilityMeasure P ∧ a ≤ b ∧ P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
        ContinuousOn f (Set.Icc a b) ∧ (∃ c > 0, ∀ x ∈ Set.Icc a b, c ≤ f x) ∧
        ∀ x ∉ Set.Icc a b, f x = 0) := by
  ext
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Equivalence characterization of `PaperLib.ProbabilityTheory.HasBoundedAwayIntervalDensity`. -/
theorem hasBoundedAwayIntervalDensity_iff {P : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ} :
    HasBoundedAwayIntervalDensity P f a b ↔
      IsProbabilityMeasure P ∧ a ≤ b ∧ P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
        ContinuousOn f (Set.Icc a b) ∧ (∃ c > 0, ∀ x ∈ Set.Icc a b, c ≤ f x) ∧
        ∀ x ∉ Set.Icc a b, f x = 0 := by
  rw [hasBoundedAwayIntervalDensity_def]

namespace HasBoundedAwayIntervalDensity

section Regularity

variable {P : Measure ℝ} {f : ℝ → ℝ} {a b : ℝ} (hP : HasBoundedAwayIntervalDensity P f a b)

include hP

/-- The density `f` is everywhere nonnegative on `ℝ`. -/
theorem nonneg_density (x : ℝ) : 0 ≤ f x := by
  by_cases hx : x ∈ Set.Icc a b
  · obtain ⟨c, hc_pos, hc⟩ := hP.exists_pos_lower_bound
    exact hc_pos.le.trans (hc x hx)
  · rw [hP.eq_zero_of_notMem_Icc x hx]

/-- A probability law with a density supported on `[a, b]` must have `a < b`. -/
theorem lt_endpoints : a < b := by
  refine lt_of_le_of_ne hP.le_endpoints fun hab ↦ ?_
  have := hP.isProbabilityMeasure
  have hae : (fun x : ℝ ↦ ENNReal.ofReal (f x)) =ᵐ[volume] fun _ ↦ 0 := by
    have hnull : (volume : Measure ℝ) {x : ℝ | ¬ x ≠ a} = 0 := by
      simp [measure_singleton a]
    filter_upwards [ae_iff.mpr hnull] with x hx
    have hnot : x ∉ Set.Icc a b := by
      rw [← hab, Set.Icc_self]
      exact hx
    simp [hP.eq_zero_of_notMem_Icc x hnot]
  have huniv : P Set.univ = 0 := by
    rw [hP.eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_congr_ae hae, lintegral_zero]
  exact one_ne_zero (measure_univ.symm.trans huniv)

/-- The continuous compactly supported density `f` admits a positive global upper bound on `ℝ`. -/
theorem exists_upper_bound : ∃ M > 0, ∀ x : ℝ, f x ≤ M := by
  obtain ⟨x₀, hx₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hP.le_endpoints) hP.continuousOn_Icc
  obtain ⟨c, hc_pos, hc⟩ := hP.exists_pos_lower_bound
  refine ⟨f x₀, hc_pos.trans_le (hc x₀ hx₀), fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc a b
  · exact hmax hx
  · rw [hP.eq_zero_of_notMem_Icc x hx]
    exact (hc_pos.trans_le (hc x₀ hx₀)).le

/-- The density `f` is Bochner integrable with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_density : Integrable f volume := by
  have hind : (Set.Icc a b).indicator f = f := by
    ext x
    by_cases hx : x ∈ Set.Icc a b <;> simp [hx, hP.eq_zero_of_notMem_Icc]
  rw [← hind, integrable_indicator_iff measurableSet_Icc]
  exact hP.continuousOn_Icc.integrableOn_Icc

/-- `P` is absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous : P ≪ volume := by
  rw [hP.eq_withDensity]
  exact withDensity_absolutelyContinuous volume _

/-- `P` has no atoms (`NullSingletonClass P`). -/
theorem nullSingletonClass : NullSingletonClass P :=
  ⟨fun x ↦ hP.absolutelyContinuous (measure_singleton x)⟩

/-- `P` concentrates all its mass on the open interval `(a, b)`. -/
theorem ae_mem_Ioo : ∀ᵐ x ∂P, x ∈ Set.Ioo a b := by
  rw [ae_iff]
  have hsub : {x : ℝ | x ∉ Set.Ioo a b} ⊆ (Set.Icc a b)ᶜ ∪ ({a, b} : Set ℝ) := by
    intro x hx
    by_cases hxIcc : x ∈ Set.Icc a b
    · right
      simp only [Set.mem_Ioo, not_and, not_lt] at hx
      rcases eq_or_lt_of_le hxIcc.1 with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr (le_antisymm hxIcc.2 (hx hgt))
    · exact Or.inl hxIcc
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [hP.eq_withDensity, withDensity_apply _ measurableSet_Icc.compl]
    have hzero : ∀ x ∈ (Set.Icc a b)ᶜ, ENNReal.ofReal (f x) = 0 := fun x hx ↦ by
      simp [hP.eq_zero_of_notMem_Icc x hx]
    rw [setLIntegral_congr_fun measurableSet_Icc.compl hzero, lintegral_zero]
  · exact hP.absolutelyContinuous (((Set.countable_singleton b).insert a).measure_zero volume)

/-- Below the left endpoint `a`, `cdf P` vanishes identically. -/
theorem cdf_of_le_left {x : ℝ} (hx : x ≤ a) : cdf P x = 0 := by
  have := hP.isProbabilityMeasure
  exact P.cdf_eq_zero_of_ae_lt (hP.ae_mem_Ioo.mono fun _ hy ↦ hx.trans_lt hy.1)

/-- Above the right endpoint `b`, `cdf P` equals `1` identically. -/
theorem cdf_of_right_le {x : ℝ} (hx : b ≤ x) : cdf P x = 1 := by
  have := hP.isProbabilityMeasure
  exact P.cdf_eq_one_of_ae_le (hP.ae_mem_Ioo.mono fun _ hy ↦ hy.2.le.trans hx)

/-- `cdf P` is continuous everywhere on `ℝ`. -/
theorem continuous_cdf : Continuous (cdf P) := by
  have := hP.isProbabilityMeasure
  have := hP.nullSingletonClass
  exact P.continuous_cdf_of_noAtoms

private lemma cdf_sub_eq_intervalIntegral {x y : ℝ} (hxy : x ≤ y) :
    cdf P y - cdf P x = ∫ t in x..y, f t := by
  have := hP.isProbabilityMeasure
  rw [← P.measureReal_Ioc_eq_cdf_sub hxy, Measure.real, hP.eq_withDensity,
    withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hP.integrable_density.restrict
      (ae_of_all _ hP.nonneg_density),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t _ ↦ hP.nonneg_density t),
    intervalIntegral.integral_of_le hxy]

private lemma mul_sub_le_cdf_sub {c : ℝ} (hc : ∀ t ∈ Set.Icc a b, c ≤ f t) {x y : ℝ}
    (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    c * (y - x) ≤ cdf P y - cdf P x := by
  rw [hP.cdf_sub_eq_intervalIntegral hxy]
  have hint : IntervalIntegrable f volume x y := hP.integrable_density.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hxy intervalIntegrable_const hint fun t ht ↦
    hc t ⟨hx.trans ht.1, ht.2.trans hy⟩
  simpa [mul_comm] using hmono

/-- `cdf P` is strictly increasing on `[a, b]`. -/
theorem strictMonoOn_cdf : StrictMonoOn (cdf P) (Set.Icc a b) := by
  obtain ⟨c, hc_pos, hc⟩ := hP.exists_pos_lower_bound
  intro x hx y hy hxy
  have hsub : 0 < c * (y - x) := mul_pos hc_pos (sub_pos.mpr hxy)
  linarith [hP.mul_sub_le_cdf_sub hc hx.1 hxy.le hy.2]

private lemma cdf_mem_Ioo_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    cdf P x ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← hP.cdf_of_le_left le_rfl]
    exact hP.strictMonoOn_cdf ⟨le_rfl, hP.le_endpoints⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  · rw [← hP.cdf_of_right_le le_rfl]
    exact hP.strictMonoOn_cdf ⟨hx.1.le, hx.2.le⟩ ⟨hP.le_endpoints, le_rfl⟩ hx.2

/-- At every interior point `x ∈ (a, b)`, `cdf P` is differentiable with derivative `f x`. -/
theorem hasDerivAt_cdf {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (cdf P) (f x) x := by
  have hint : IntervalIntegrable f volume a x := hP.integrable_density.intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume :=
    hP.integrable_density.aestronglyMeasurable.stronglyMeasurableAtFilter
  have hcont : ContinuousAt f x := hP.continuousOn_Icc.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hftc : HasDerivAt (fun y ↦ ∫ t in a..y, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  have hsub := hP.cdf_sub_eq_intervalIntegral hy.1.le
  rw [hP.cdf_of_le_left le_rfl, sub_zero] at hsub
  exact hsub

/-- `cdf P` maps `[a, b]` surjectively onto `[0, 1]`. -/
theorem surjOn_cdf_Icc : Set.SurjOn (cdf P) (Set.Icc a b) (Set.Icc 0 1) := by
  have h0 : cdf P a = 0 := hP.cdf_of_le_left le_rfl
  have h1 : cdf P b = 1 := hP.cdf_of_right_le le_rfl
  have hsub := intermediate_value_Icc hP.le_endpoints hP.continuous_cdf.continuousOn
  rwa [h0, h1] at hsub

/-- Every interior quantile `P.quantile u` (`u ∈ (0, 1)`) lies strictly inside `(a, b)`. -/
theorem quantile_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    P.quantile u ∈ Set.Ioo a b := by
  have := hP.isProbabilityMeasure
  exact ordConnected_Ioo.quantile_mem hP.ae_mem_Ioo hu.1 hu.2

/-- Exact right-inversion `cdf P (P.quantile u) = u` on `(0, 1)`. -/
theorem cdf_quantile {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cdf P (P.quantile u) = u :=
  P.cdf_quantile hP.continuous_cdf hu.1 hu.2

/-- Exact left-inversion `P.quantile (cdf P x) = x` on `(a, b)`. -/
theorem quantile_cdf {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    P.quantile (cdf P x) = x := by
  have := hP.isProbabilityMeasure
  exact (P.quantile_eq_iff_of_ae_mem_of_strictMonoOn ordConnected_Ioo hP.ae_mem_Ioo
    hP.continuous_cdf (hP.strictMonoOn_cdf.mono Set.Ioo_subset_Icc_self)
    (hP.cdf_mem_Ioo_of_mem_Ioo hx)).mpr ⟨hx, rfl⟩

/-- At the lower endpoint `0`, `quantileExt P 0 = a`. -/
theorem quantileExt_zero : quantileExt P 0 = a := by
  rw [quantileExt_of_nonpos P le_rfl]
  have hne : (P.quantile '' Set.Ioo (0 : ℝ) 1).Nonempty := ⟨_, ⟨1 / 2, by norm_num, rfl⟩⟩
  have hlow : ∀ y ∈ P.quantile '' Set.Ioo (0 : ℝ) 1, a ≤ y := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hP.quantile_mem_Ioo hu).1.le
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_) (le_csInf hne hlow)
  let z : ℝ := min ((a + y) / 2) ((a + b) / 2)
  have hab : a < b := hP.lt_endpoints
  have hz_Ioo : z ∈ Set.Ioo a b := ⟨by dsimp [z]; exact lt_min (by linarith) (by linarith),
    (min_le_right _ _).trans_lt (by linarith)⟩
  have hz_le : z ≤ y := (min_le_left _ _).trans (by linarith)
  refine (csInf_le ⟨a, hlow⟩ ⟨cdf P z, hP.cdf_mem_Ioo_of_mem_Ioo hz_Ioo, rfl⟩).trans ?_
  rw [hP.quantile_cdf hz_Ioo]
  exact hz_le

/-- At the upper endpoint `1`, `quantileExt P 1 = b`. -/
theorem quantileExt_one : quantileExt P 1 = b := by
  rw [quantileExt_of_one_le P le_rfl]
  have hne : (P.quantile '' Set.Ioo (0 : ℝ) 1).Nonempty := ⟨_, ⟨1 / 2, by norm_num, rfl⟩⟩
  have hhigh : ∀ y ∈ P.quantile '' Set.Ioo (0 : ℝ) 1, y ≤ b := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hP.quantile_mem_Ioo hu).2.le
  refine le_antisymm (csSup_le hne hhigh) (le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_)
  let z : ℝ := max ((y + b) / 2) ((a + b) / 2)
  have hab : a < b := hP.lt_endpoints
  have hz_Ioo : z ∈ Set.Ioo a b := ⟨(by linarith : a < (a + b) / 2).trans_le (le_max_right _ _),
    max_lt (by linarith) (by linarith)⟩
  have hy_le : y ≤ z := (by linarith : y ≤ (y + b) / 2).trans (le_max_left _ _)
  refine hy_le.trans ?_
  rw [← hP.quantile_cdf hz_Ioo]
  exact le_csSup ⟨b, hhigh⟩ ⟨cdf P z, hP.cdf_mem_Ioo_of_mem_Ioo hz_Ioo, rfl⟩

/-- `quantileExt P` maps `[0, 1]` into `[a, b]`. -/
theorem quantileExt_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    quantileExt P u ∈ Set.Icc a b := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [hP.quantileExt_zero]
    exact ⟨le_rfl, hP.le_endpoints⟩
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [hP.quantileExt_one]
    exact ⟨hP.le_endpoints, le_rfl⟩
  · rw [quantileExt_of_mem_Ioo P ⟨hu0, hu1⟩]
    exact Set.Ioo_subset_Icc_self (hP.quantile_mem_Ioo ⟨hu0, hu1⟩)

/-- Exact right-inversion `cdf P (quantileExt P u) = u` on all of `[0, 1]`. -/
theorem cdf_quantileExt {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    cdf P (quantileExt P u) = u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [hP.quantileExt_zero, hP.cdf_of_le_left le_rfl]
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [hP.quantileExt_one, hP.cdf_of_right_le le_rfl]
  · rw [quantileExt_of_mem_Ioo P ⟨hu0, hu1⟩]
    exact hP.cdf_quantile ⟨hu0, hu1⟩

/-- Exact left-inversion `quantileExt P (cdf P x) = x` on all of `[a, b]`. -/
theorem quantileExt_cdf {x : ℝ} (hx : x ∈ Set.Icc a b) :
    quantileExt P (cdf P x) = x := by
  have hcdf_Icc : cdf P x ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg P x, cdf_le_one P x⟩
  exact hP.strictMonoOn_cdf.injOn (hP.quantileExt_mem_Icc hcdf_Icc) hx (hP.cdf_quantileExt hcdf_Icc)

/-- `quantileExt P` is Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_quantileExt :
    ∃ L : ℝ≥0, LipschitzOnWith L (quantileExt P) (Set.Icc 0 1) := by
  obtain ⟨c, hc_pos, hc⟩ := hP.exists_pos_lower_bound
  let L : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc_pos.le⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  have hL_coe : (L : ℝ) = c⁻¹ := rfl
  rw [hL_coe, Real.dist_eq, Real.dist_eq]
  have hx := hP.quantileExt_mem_Icc hu
  have hy := hP.quantileExt_mem_Icc hv
  rcases le_total (quantileExt P u) (quantileExt P v) with hle | hge
  · have hslope := hP.mul_sub_le_cdf_sub hc hx.1 hle hy.2
    rw [hP.cdf_quantileExt hu, hP.cdf_quantileExt hv] at hslope
    have habs : c * |quantileExt P u - quantileExt P v| ≤ |u - v| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      have hvu : v - u ≤ |u - v| := by
        rw [abs_sub_comm]
        exact le_abs_self (v - u)
      exact hslope.trans hvu
    exact (le_inv_mul_iff₀ hc_pos).mpr habs
  · have hslope := hP.mul_sub_le_cdf_sub hc hy.1 hge hx.2
    rw [hP.cdf_quantileExt hu, hP.cdf_quantileExt hv] at hslope
    have habs : c * |quantileExt P u - quantileExt P v| ≤ |u - v| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      exact hslope.trans (le_abs_self _)
    exact (le_inv_mul_iff₀ hc_pos).mpr habs

/-- `quantileExt P` is continuous on `[0, 1]`. -/
theorem continuousOn_quantileExt : ContinuousOn (quantileExt P) (Set.Icc 0 1) := by
  obtain ⟨L, hL⟩ := hP.lipschitzOnWith_quantileExt
  exact hL.continuousOn

/-- The composed quantile-density `u ↦ f (quantileExt P u)` is uniformly bounded below by a
positive constant on `[0, 1]`. -/
theorem pos_lower_bound_density_quantileExt :
    ∃ c > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, c ≤ f (quantileExt P u) := by
  obtain ⟨c, hc_pos, hc⟩ := hP.exists_pos_lower_bound
  exact ⟨c, hc_pos, fun u hu ↦ hc _ (hP.quantileExt_mem_Icc hu)⟩

/-- The reciprocal quantile-density `u ↦ (f (quantileExt P u))⁻¹` is continuous on `[0, 1]`. -/
theorem continuousOn_inv_density_quantileExt :
    ContinuousOn (fun u ↦ (f (quantileExt P u))⁻¹) (Set.Icc 0 1) := by
  obtain ⟨c, hc_pos, hc⟩ := hP.pos_lower_bound_density_quantileExt
  have hcont : ContinuousOn (fun u ↦ f (quantileExt P u)) (Set.Icc 0 1) :=
    hP.continuousOn_Icc.comp hP.continuousOn_quantileExt fun _ hu ↦ hP.quantileExt_mem_Icc hu
  exact hcont.inv₀ fun u hu ↦ (hc_pos.trans_le (hc u hu)).ne'

/-- Inverse-function differentiation of `P.quantile`: for every `u ∈ (0, 1)`, `P.quantile` is
differentiable at `u` with derivative `(f (P.quantile u))⁻¹`. -/
theorem hasDerivAt_quantile {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt P.quantile (f (P.quantile u))⁻¹ u := by
  obtain ⟨c, hc_pos, hc⟩ := hP.exists_pos_lower_bound
  have hq_Ioo : P.quantile u ∈ Set.Ioo a b := hP.quantile_mem_Ioo hu
  have hq_cont : ContinuousAt P.quantile u := by
    refine (hP.continuousOn_quantileExt.continuousAt (Icc_mem_nhds hu.1 hu.2)).congr ?_
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact quantileExt_of_mem_Ioo P hv
  have hf_ne : f (P.quantile u) ≠ 0 :=
    (hc_pos.trans_le (hc _ (Set.Ioo_subset_Icc_self hq_Ioo))).ne'
  have hinv : ∀ᶠ v in 𝓝 u, cdf P (P.quantile v) = v := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact hP.cdf_quantile hv
  exact (hP.hasDerivAt_cdf hq_Ioo).of_local_left_inverse hq_cont hf_ne hinv

/-- Mean-value theorem for `quantileExt P` on `[0, 1]`: for any `u, v ∈ [0, 1]`, there exists
`ξ ∈ uIcc u v` such that `quantileExt P u - quantileExt P v = (f (quantileExt P ξ))⁻¹ * (u - v)`.
-/
theorem exists_quantileExt_sub_eq_inv_density_mul {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ξ ∈ Set.uIcc u v,
      quantileExt P u - quantileExt P v = (f (quantileExt P ξ))⁻¹ * (u - v) := by
  have hderiv_ext : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (quantileExt P) (f (quantileExt P w))⁻¹ w := fun w hw ↦ by
    rw [quantileExt_of_mem_Ioo P hw]
    refine (hP.hasDerivAt_quantile hw).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hw.1 hw.2] with z hz
    exact quantileExt_of_mem_Ioo P hz
  rcases lt_trichotomy u v with huv | rfl | hvu
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (quantileExt P)
      (fun w ↦ (f (quantileExt P w))⁻¹) huv
      (hP.continuousOn_quantileExt.mono (Set.Icc_subset_Icc hu.1 hv.2))
      fun w hw ↦ hderiv_ext w ⟨hu.1.trans_lt hw.1, hw.2.trans_le hv.2⟩
    refine ⟨ξ, ?_, ?_⟩
    · rw [Set.uIcc_of_le huv.le]
      exact Set.Ioo_subset_Icc_self hξ
    · have hmul := (eq_div_iff (sub_ne_zero.mpr huv.ne')).mp hslope
      linarith
  · exact ⟨u, Set.left_mem_uIcc, by ring⟩
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (quantileExt P)
      (fun w ↦ (f (quantileExt P w))⁻¹) hvu
      (hP.continuousOn_quantileExt.mono (Set.Icc_subset_Icc hv.1 hu.2))
      fun w hw ↦ hderiv_ext w ⟨hv.1.trans_lt hw.1, hw.2.trans_le hu.2⟩
    refine ⟨ξ, ?_, ?_⟩
    · rw [Set.uIcc_comm, Set.uIcc_of_le hvu.le]
      exact Set.Ioo_subset_Icc_self hξ
    · have hmul := (eq_div_iff (sub_ne_zero.mpr hvu.ne')).mp hslope
      linarith

/-- Equivalence between global `K`-Lipschitz continuity of `quantileExt Q ∘ cdf P` on `ℝ` and
`K`-Lipschitz continuity of `Q.quantile ∘ cdf P` on `(a, b)`, when `Q.quantile` is bounded on
`(0, 1)`. -/
theorem lipschitzWith_quantileExt_comp_cdf_iff {Q : Measure ℝ}
    (hQ : ∃ M : ℝ, ∀ u ∈ Set.Ioo (0 : ℝ) 1, |Q.quantile u| ≤ M) (K : ℝ≥0) :
    LipschitzWith K (quantileExt Q ∘ cdf P) ↔
      LipschitzOnWith K (Q.quantile ∘ cdf P) (Set.Ioo a b) := by
  have heq_Ioo : ∀ x ∈ Set.Ioo a b, (quantileExt Q ∘ cdf P) x = (Q.quantile ∘ cdf P) x :=
    fun _ hx ↦ quantileExt_of_mem_Ioo Q (hP.cdf_mem_Ioo_of_mem_Ioo hx)
  constructor
  · intro hlip x hx y hy
    rw [← heq_Ioo x hx, ← heq_Ioo y hy]
    exact hlip x y
  · intro hlip
    obtain ⟨M, hM⟩ := hQ
    set G : ℝ → ℝ := quantileExt Q ∘ cdf P
    set g : ℝ → ℝ := Q.quantile ∘ cdf P
    have hab : a < b := hP.lt_endpoints
    let z : ℝ → ℕ → ℝ := fun x k ↦
      (1 - 1 / ((k : ℝ) + 2)) * x + (1 / ((k : ℝ) + 2)) * ((a + b) / 2)
    have hz_Ioo : ∀ {x}, x ∈ Set.Icc a b → ∀ k, z x k ∈ Set.Ioo a b :=
      fun hx k ↦ convexMid_mem_Ioo hab hx k
    have hpt_lim : ∀ x ∈ Set.Icc a b, Tendsto (fun k ↦ g (z x k)) atTop (𝓝 (G x)) := by
      intro x hx
      have hz_tend : Tendsto (z x) atTop (𝓝 x) := tendsto_convexMid
      rcases eq_or_lt_of_le hx.1 with hxa_eq | hxa
      · have hcdf_tend : Tendsto (fun k ↦ cdf P (z x k)) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by
              have hc : Tendsto (fun k ↦ cdf P (z x k)) atTop (𝓝 (cdf P x)) :=
                (hP.continuous_cdf.tendsto x).comp hz_tend
              rwa [hP.cdf_of_le_left hxa_eq.ge] at hc)
            (Eventually.of_forall fun k ↦ (hP.cdf_mem_Ioo_of_mem_Ioo (hz_Ioo hx k)).1)
        have htend :
            Tendsto (fun k ↦ Q.quantile (cdf P (z x k))) atTop (𝓝 (quantileExt Q 0)) :=
          (tendsto_quantile_nhdsGT_zero_quantileExt hM).comp hcdf_tend
        simpa [G, g, hP.cdf_of_le_left hxa_eq.ge] using htend
      rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
      · have hcdf_tend : Tendsto (fun k ↦ cdf P (z x k)) atTop (𝓝[<] 1) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by
              have hc : Tendsto (fun k ↦ cdf P (z x k)) atTop (𝓝 (cdf P x)) :=
                (hP.continuous_cdf.tendsto x).comp hz_tend
              rwa [hP.cdf_of_right_le hxb_eq.ge] at hc)
            (Eventually.of_forall fun k ↦ (hP.cdf_mem_Ioo_of_mem_Ioo (hz_Ioo hx k)).2)
        have htend :
            Tendsto (fun k ↦ Q.quantile (cdf P (z x k))) atTop (𝓝 (quantileExt Q 1)) :=
          (tendsto_quantile_nhdsLT_one_quantileExt hM).comp hcdf_tend
        simpa [G, g, hP.cdf_of_right_le hxb_eq.ge] using htend
      · have hg_cont : ContinuousAt g x :=
          hlip.continuousOn.continuousAt (Ioo_mem_nhds hxa hxb)
        have htend : Tendsto (fun k ↦ g (z x k)) atTop (𝓝 (g x)) := hg_cont.tendsto.comp hz_tend
        rwa [← heq_Ioo x ⟨hxa, hxb⟩] at htend
    have hlip_Icc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        |G x - G y| ≤ (K : ℝ) * |x - y| := by
      intro x hx y hy
      refine le_of_tendsto ((hpt_lim x hx).sub (hpt_lim y hy)).abs (Eventually.of_forall fun k ↦ ?_)
      have hk_step : |g (z x k) - g (z y k)| ≤ (K : ℝ) * |z x k - z y k| := by
        simpa only [Real.dist_eq] using hlip.dist_le_mul (z x k) (hz_Ioo hx k) (z y k) (hz_Ioo hy k)
      have hz_diff : |z x k - z y k| ≤ |x - y| := by
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have h1 : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := by
          have : 1 / ((k : ℝ) + 2) ≤ 1 :=
            (div_le_one hk).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
          linarith
        have h2 : 1 - 1 / ((k : ℝ) + 2) ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
          linarith
        have heq_sub : z x k - z y k = (1 - 1 / ((k : ℝ) + 2)) * (x - y) := by dsimp [z]; ring
        rw [heq_sub, abs_mul, abs_of_nonneg h1]
        exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans_eq (one_mul _)
      exact hk_step.trans (mul_le_mul_of_nonneg_left hz_diff K.val_nonneg)
    let cl : ℝ → ℝ := fun t ↦ min b (max a t)
    have hcl_Icc (t : ℝ) : cl t ∈ Set.Icc a b :=
      ⟨le_min hab.le (le_max_left a t), min_le_left b _⟩
    have hG_cl (t : ℝ) : G t = G (cl t) := by
      rcases le_or_gt t a with hta | hta
      · have hcl_eq : cl t = a := by dsimp [cl]; rw [max_eq_left hta, min_eq_right hab.le]
        simp [G, hcl_eq, hP.cdf_of_le_left hta, hP.cdf_of_le_left le_rfl]
      rcases le_or_gt b t with hbt | htb
      · have hcl_eq : cl t = b := by
          dsimp [cl]
          rw [min_eq_left (hbt.trans (le_max_right a t))]
        simp [G, hcl_eq, hP.cdf_of_right_le hbt, hP.cdf_of_right_le le_rfl]
      · have hcl_eq : cl t = t := by dsimp [cl]; rw [max_eq_right hta.le, min_eq_right htb.le]
        rw [hcl_eq]
    have hcl_lip : LipschitzWith 1 cl := by
      simpa using (LipschitzWith.const b).min ((LipschitzWith.const a).max LipschitzWith.id)
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, hG_cl x, hG_cl y]
    refine (hlip_Icc (cl x) (hcl_Icc x) (cl y) (hcl_Icc y)).trans
      (mul_le_mul_of_nonneg_left ?_ K.val_nonneg)
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hcl_lip.dist_le_mul x y

/-- Existential Lipschitz equivalence for `quantileExt Q ∘ cdf P` on `ℝ` and `Q.quantile ∘ cdf P`
on `(a, b)`. -/
theorem exists_lipschitzWith_quantileExt_comp_cdf_iff {Q : Measure ℝ}
    (hQ : ∃ M : ℝ, ∀ u ∈ Set.Ioo (0 : ℝ) 1, |Q.quantile u| ≤ M) :
    (∃ K : ℝ≥0, LipschitzWith K (quantileExt Q ∘ cdf P)) ↔
      ∃ K : ℝ≥0, LipschitzOnWith K (Q.quantile ∘ cdf P) (Set.Ioo a b) :=
  exists_congr (hP.lipschitzWith_quantileExt_comp_cdf_iff hQ)

end Regularity

end HasBoundedAwayIntervalDensity

section QuantileBoundedAndWitnesses

/-- Uniform boundedness of `P.quantile` on `(0, 1)` under `HasBoundedAwayIntervalDensity`. -/
theorem HasBoundedAwayIntervalDensity.bddAbove_range_abs_quantile {P : Measure ℝ} {f : ℝ → ℝ}
    {a b : ℝ} (hP : HasBoundedAwayIntervalDensity P f a b) :
    BddAbove (Set.range fun u : Set.Ioo (0 : ℝ) 1 ↦ |P.quantile u.val|) := by
  refine ⟨max |a| |b|, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hq := hP.quantile_mem_Ioo u.property
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hq.1],
    hq.2.le.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

/-- Packages `P.quantile` on `(0, 1)` into $\ell^\infty(0, 1)$ when `P` satisfies
`HasBoundedAwayIntervalDensity P f a b`. -/
noncomputable def quantileBounded (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) :
    lp (fun _ : Set.Ioo (0 : ℝ) 1 ↦ ℝ) ∞ :=
  mkBoundedIoo01 P.quantile hP.bddAbove_range_abs_quantile

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.quantileBounded`. -/
theorem quantileBounded_def (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) :
    quantileBounded P hP = mkBoundedIoo01 P.quantile hP.bddAbove_range_abs_quantile :=
  (rfl)

@[simp, grind =]
theorem quantileBounded_apply (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) (u : Set.Ioo (0 : ℝ) 1) :
    quantileBounded P hP u = P.quantile u.val :=
  (rfl)

/-- `quantileBounded P hP` belongs to the Borel-measurable subspace `measurableBoundedIoo01`. -/
theorem quantileBounded_mem_measurableBoundedIoo01 (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) :
    quantileBounded P hP ∈ measurableBoundedIoo01 :=
  mkBoundedIoo01_mem_measurableBoundedIoo01 _ P.measurable_quantile

/-- Supremum-norm bound `‖quantileBounded P hP‖ ≤ max |a| |b|`. -/
theorem norm_quantileBounded_le (P : Measure ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hP : HasBoundedAwayIntervalDensity P f a b) :
    ‖quantileBounded P hP‖ ≤ max |a| |b| := by
  refine norm_mkBoundedIoo01_le _ fun u hu ↦ ?_
  have hq := hP.quantile_mem_Ioo hu
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hq.1],
    hq.2.le.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

/-- Concrete non-vacuity instance: for any non-degenerate compact interval `[a, b]` (`a < b`), the
normalized uniform probability measure `(ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b)`
satisfies `HasBoundedAwayIntervalDensity` with indicator density
`(Set.Icc a b).indicator (fun _ ↦ (b - a)⁻¹)`. -/
theorem hasBoundedAwayIntervalDensity_uniform_Icc {a b : ℝ} (hab : a < b) :
    HasBoundedAwayIntervalDensity
      ((ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Icc a b))
      ((Set.Icc a b).indicator fun _ ↦ (b - a)⁻¹) a b := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hofReal_ne_zero : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.mpr hba_pos).ne'
  have hofReal_ne_top : ENNReal.ofReal (b - a) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine
    { isProbabilityMeasure := ⟨by
        rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
          ENNReal.inv_mul_cancel hofReal_ne_zero hofReal_ne_top]⟩
      le_endpoints := hab.le
      eq_withDensity := by
        have hind : (fun x : ℝ ↦ ENNReal.ofReal ((Set.Icc a b).indicator (fun _ ↦ (b - a)⁻¹) x)) =
            (Set.Icc a b).indicator (fun _ ↦ (ENNReal.ofReal (b - a))⁻¹) := by
          ext x
          by_cases hx : x ∈ Set.Icc a b
          · simp [hx, ENNReal.ofReal_inv_of_pos hba_pos]
          · simp [hx]
        rw [hind, withDensity_indicator measurableSet_Icc, withDensity_const]
      continuousOn_Icc := continuousOn_const.congr fun x hx ↦ Set.indicator_of_mem hx _
      exists_pos_lower_bound :=
        ⟨(b - a)⁻¹, inv_pos.mpr hba_pos, fun x hx ↦ by simp [Set.indicator_of_mem hx]⟩
      eq_zero_of_notMem_Icc := fun x hx ↦ Set.indicator_of_notMem hx _ }

/-- Concrete non-vacuity instance on `[0, 1]`: Lebesgue measure restricted to `[0, 1]` satisfies
`HasBoundedAwayIntervalDensity` with density `(Set.Icc (0 : ℝ) 1).indicator 1`. -/
theorem hasBoundedAwayIntervalDensity_uniform_zero_one :
    HasBoundedAwayIntervalDensity
      (volume.restrict (Set.Icc (0 : ℝ) 1))
      ((Set.Icc (0 : ℝ) 1).indicator 1) 0 1 := by
  have h := hasBoundedAwayIntervalDensity_uniform_Icc zero_lt_one
  have hone : (fun _ : ℝ ↦ ((1 : ℝ) - 0)⁻¹) = (1 : ℝ → ℝ) := by
    ext _
    simp
  rw [hone] at h
  simpa only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul] using h

end QuantileBoundedAndWitnesses

end PaperLib.ProbabilityTheory
