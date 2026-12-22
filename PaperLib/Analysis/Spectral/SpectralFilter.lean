module

public import PaperLib.Analysis.Spectral.HilbertSvd

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Index Functions, Piecewise Continuity, and Spectral Filter Regularization

Develops the analytic filter infrastructure for linear and nonlinear spectral regularization on
real Hilbert spaces:

1. **Index functions (`Real.IsIndexFunction`)**: continuous, strictly increasing maps
   `ψ : ℝ → ℝ` on `[0, ∞)` with `ψ 0 = 0`, closure properties (powers, square roots, scaling,
   sums, composition, pointwise maxima), and an elementary constructive proof
   (`Real.exists_isIndexFunction_dominating_tailSum`) dominating any monotone zero-limit tail sum
   `β ↦ ∑' j, if σ j ^ 2 ≤ β then a j else 0` by `ψ β ^ 2`.
2. **Piecewise continuity on compact intervals (`Real.IsPiecewiseContinuousOn`)**: boundedness
   of `|f|` on `[a, b]` together with continuity outside a finite set, closed under linear
   combinations and half-line indicators.
3. **Cross-space spectral filters (`ContinuousLinearMap.spectralDiagOp`,
   `ContinuousLinearMap.spectralFilterOp`)**: bounded linear operators `Y →L[ℝ] X` along an SVD
   `(u, v, σ)` of `Atilde : X →L[ℝ] Y`, exact bias Pythagorean identity, and filter norm bounds.
4. **Filter-based spectral regularization with bias**: convergence of
   `b_{L(δ)} + spectralFilterOp h (rhat (L δ)) _ (y^δ)` to `x† ∈ (ker Atilde)ᗮ` as `δ → 0⁺`
   under pointwise convergence `rhat_L(σ_j^2) → σ_j⁻²`, uniform filter stability
   `σ_j^2 |rhat_L(σ_j^2)| ≤ C`, vanishing bias `b_{L(δ)} → 0`, and parameter choice
   `δ * √(⨆ i, |rhat_{L(δ)}(σ_i^2)|) → 0`.
5. **Infinite-dimensional `lp 2` witnesses**: Tikhonov spectral filter convergence on
   `ContinuousLinearMap.harmonicSvdOp` and a sharpness counterexample showing failure of
   convergence when the parameter-choice growth condition fails.

## Main declarations

* `Real.IsIndexFunction`, `Real.isIndexFunction_def`, `Real.isIndexFunction_iff`,
  `Real.isIndexFunction_id`, `Real.isIndexFunction_rpow`, `Real.IsIndexFunction.sqrt`,
  `Real.IsIndexFunction.add`, `Real.IsIndexFunction.const_mul`, `Real.IsIndexFunction.comp`,
  `Real.IsIndexFunction.max`.
* `Real.exists_isIndexFunction_dominating_of_bdd`, `Real.exists_isIndexFunction_dominating_Icc`,
  `Real.exists_isIndexFunction_dominating_tailSum`.
* `Real.IsPiecewiseContinuousOn`, `Real.isPiecewiseContinuousOn_def`,
  `Real.isPiecewiseContinuousOn_iff`, `Real.IsPiecewiseContinuousOn.of_continuousOn`,
  `Real.IsPiecewiseContinuousOn.add`, `Real.IsPiecewiseContinuousOn.const_mul`,
  `Real.isPiecewiseContinuousOn_indicator_Iic`.
* `ContinuousLinearMap.spectralDiagOp`, `ContinuousLinearMap.spectralFilterOp`,
  `ContinuousLinearMap.spectralFilterWithBias`.
* `ContinuousLinearMap.IsSVD.norm_spectralFilterOp_apply_le`,
  `ContinuousLinearMap.IsSVD.tendsto_spectralFilterWithBias`,
  `ContinuousLinearMap.IsSVD.tendsto_spectralFilterWithBias_of_piecewiseContinuous`.
* `ContinuousLinearMap.tikhonovFilter`,
  `ContinuousLinearMap.tendsto_tikhonovFilter_harmonicSvdOp`,
  `ContinuousLinearMap.not_tendsto_tikhonovFilter_harmonicSvdOp_of_bad_param`.

## References

* Clemens Arndt, Alexander Denker, Sören Dittmer, Nick Heilenkötter, Meira Iske, et al.,
  *Invertible residual networks in the context of regularization theory for linear inverse
  problems*, arXiv:2306.01335 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace lp

private theorem summable_ite_not_mem {ι : Type*} (F : Finset ι) [DecidablePred (· ∈ F)]
    {a : ι → ℝ} (ha : Summable a) : Summable fun j ↦ if j ∈ F then 0 else a j := by
  have h1 : Summable fun j ↦ if j ∈ F then a j else 0 :=
    summable_of_ne_finset_zero (s := F) fun j hj ↦ by simp [hj]
  refine (ha.sub h1).congr fun j ↦ ?_
  by_cases hj : j ∈ F <;> simp [hj]

private theorem tsum_ite_not_mem_eq {ι : Type*} (F : Finset ι) [DecidablePred (· ∈ F)]
    {a : ι → ℝ} (ha : Summable a) :
    (∑' j, if j ∈ F then 0 else a j) = (∑' j, a j) - ∑ j ∈ F, a j := by
  have h1 : Summable fun j ↦ if j ∈ F then a j else 0 :=
    summable_of_ne_finset_zero (s := F) fun j hj ↦ by simp [hj]
  have hsub : (fun j ↦ if j ∈ F then 0 else a j) = fun j ↦ a j - if j ∈ F then a j else 0 := by
    ext j; by_cases hj : j ∈ F <;> simp [hj]
  have hsum1 : (∑' j, if j ∈ F then a j else 0) = ∑ j ∈ F, a j := by
    rw [tsum_eq_sum (s := F) fun j hj ↦ by simp [hj]]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  rw [hsub, ha.tsum_sub h1, hsum1]

private theorem exists_finset_tsum_sub_sum_lt {ι : Type*} {a : ι → ℝ}
    (ha_nonneg : ∀ j, 0 ≤ a j) (ha_sum : Summable a) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ι, (∑' j, a j) - ∑ j ∈ F, a j < ε := by
  have ht := Metric.tendsto_nhds.mp ha_sum.hasSum ε hε
  rw [SummationFilter.unconditional_filter, eventually_atTop] at ht
  obtain ⟨F, hF⟩ := ht
  refine ⟨F, ?_⟩
  have hd := hF F Finset.Subset.rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg] at hd
  · exact hd
  · rw [sub_nonneg]
    exact ha_sum.sum_le_tsum F fun _ _ ↦ ha_nonneg _

namespace Real

/-! ### 1. Index Functions and Tail-Sum Dominance -/

section IndexFunction

/-- An index function is a mapping `ψ : ℝ → ℝ` that is continuous and strictly increasing on
`[0, ∞)` and satisfies `ψ 0 = 0`. -/
def IsIndexFunction (ψ : ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Set.Ici 0) ∧ StrictMonoOn ψ (Set.Ici 0) ∧ ψ 0 = 0

/-- Definitional equation for `Real.IsIndexFunction`. -/
theorem isIndexFunction_def (ψ : ℝ → ℝ) :
    IsIndexFunction ψ =
      (ContinuousOn ψ (Set.Ici 0) ∧ StrictMonoOn ψ (Set.Ici 0) ∧ ψ 0 = 0) :=
  rfl

/-- Logical characterization of `Real.IsIndexFunction`. -/
theorem isIndexFunction_iff {ψ : ℝ → ℝ} :
    IsIndexFunction ψ ↔
      ContinuousOn ψ (Set.Ici 0) ∧ StrictMonoOn ψ (Set.Ici 0) ∧ ψ 0 = 0 :=
  Iff.rfl

/-- Continuity on `[0, ∞)` of an index function. -/
theorem IsIndexFunction.continuousOn {ψ : ℝ → ℝ} (h : IsIndexFunction ψ) :
    ContinuousOn ψ (Set.Ici 0) :=
  h.1

/-- Strict monotonicity on `[0, ∞)` of an index function. -/
theorem IsIndexFunction.strictMonoOn {ψ : ℝ → ℝ} (h : IsIndexFunction ψ) :
    StrictMonoOn ψ (Set.Ici 0) :=
  h.2.1

/-- An index function vanishes at `0`. -/
theorem IsIndexFunction.map_zero {ψ : ℝ → ℝ} (h : IsIndexFunction ψ) : ψ 0 = 0 :=
  h.2.2

/-- Nonnegativity of an index function on `[0, ∞)`. -/
theorem IsIndexFunction.nonneg {ψ : ℝ → ℝ} (h : IsIndexFunction ψ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ψ t := by
  rw [← h.map_zero]
  exact h.strictMonoOn.monotoneOn (Set.mem_Ici.mpr le_rfl) ht ht

/-- Strict positivity of an index function on `(0, ∞)`. -/
theorem IsIndexFunction.pos {ψ : ℝ → ℝ} (h : IsIndexFunction ψ) {t : ℝ} (ht : 0 < t) :
    0 < ψ t := by
  rw [← h.map_zero]
  exact h.strictMonoOn (Set.mem_Ici.mpr le_rfl) ht.le ht

/-- An index function maps `[0, ∞)` into `[0, ∞)`. -/
theorem IsIndexFunction.mapsTo_Ici {ψ : ℝ → ℝ} (h : IsIndexFunction ψ) :
    Set.MapsTo ψ (Set.Ici 0) (Set.Ici 0) :=
  fun _ ht ↦ h.nonneg ht

/-- Every index function tends to `0` as `t → 0⁺` inside `[0, ∞)`. -/
theorem IsIndexFunction.tendsto_nhds_zero {ψ : ℝ → ℝ} (h : IsIndexFunction ψ) :
    Tendsto ψ (𝓝[≥] 0) (𝓝 0) := by
  have h0 := h.continuousOn 0 (Set.mem_Ici.mpr le_rfl)
  rw [ContinuousWithinAt, h.map_zero] at h0
  exact h0

/-- For any index function `ψ`, `ψ (1 - L) → 0` as `L → 1⁻`. -/
theorem IsIndexFunction.tendsto_sub_one_nhdsLT {ψ : ℝ → ℝ} (h : IsIndexFunction ψ) :
    Tendsto (fun L : ℝ ↦ ψ (1 - L)) (𝓝[<] 1) (𝓝 0) := by
  have hsub : Tendsto (fun L : ℝ ↦ 1 - L) (𝓝[<] 1) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by
        have hc : Continuous fun L : ℝ ↦ 1 - L := continuous_const.sub continuous_id
        have ht : Tendsto (fun L : ℝ ↦ 1 - L) (𝓝 1) (𝓝 (1 - 1)) := hc.tendsto 1
        rw [sub_self] at ht
        exact ht.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hL ↦ sub_nonneg.mpr (le_of_lt hL)⟩
  exact h.tendsto_nhds_zero.comp hsub

/-- The identity map is an index function. -/
theorem isIndexFunction_id : IsIndexFunction id :=
  ⟨continuousOn_id, strictMono_id.strictMonoOn _, rfl⟩

/-- Any positive real power `t ↦ t ^ p` (`0 < p`) is an index function. -/
theorem isIndexFunction_rpow {p : ℝ} (hp : 0 < p) : IsIndexFunction (fun t : ℝ ↦ t ^ p) :=
  ⟨(Real.continuous_rpow_const hp.le).continuousOn,
    Real.strictMonoOn_rpow_Ici_of_exponent_pos hp, Real.zero_rpow hp.ne'⟩

/-- Composing an index function with `Real.sqrt` yields an index function. -/
theorem IsIndexFunction.sqrt {ψ : ℝ → ℝ} (h : IsIndexFunction ψ) :
    IsIndexFunction (fun t ↦ Real.sqrt (ψ t)) :=
  ⟨Real.continuous_sqrt.continuousOn.comp h.continuousOn h.mapsTo_Ici,
    Real.strictMonoOn_sqrt.comp h.strictMonoOn h.mapsTo_Ici,
    by dsimp only; rw [h.map_zero, Real.sqrt_zero]⟩

/-- Index functions are closed under pointwise addition. -/
theorem IsIndexFunction.add {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : IsIndexFunction ψ₁) (h₂ : IsIndexFunction ψ₂) :
    IsIndexFunction (fun t ↦ ψ₁ t + ψ₂ t) :=
  ⟨h₁.continuousOn.add h₂.continuousOn, h₁.strictMonoOn.add h₂.strictMonoOn,
    by dsimp only; rw [h₁.map_zero, h₂.map_zero, add_zero]⟩

/-- Index functions are closed under positive scalar multiplication. -/
theorem IsIndexFunction.const_mul {ψ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h : IsIndexFunction ψ) :
    IsIndexFunction (fun t ↦ c * ψ t) :=
  ⟨continuousOn_const.mul h.continuousOn,
    fun _ hx _ hy hxy ↦ mul_lt_mul_of_pos_left (h.strictMonoOn hx hy hxy) hc,
    by dsimp only; rw [h.map_zero, mul_zero]⟩

/-- Composition of two index functions is an index function. -/
theorem IsIndexFunction.comp {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : IsIndexFunction ψ₁)
    (h₂ : IsIndexFunction ψ₂) : IsIndexFunction (ψ₁ ∘ ψ₂) :=
  ⟨h₁.continuousOn.comp h₂.continuousOn h₂.mapsTo_Ici,
    h₁.strictMonoOn.comp h₂.strictMonoOn h₂.mapsTo_Ici,
    by simp [h₁.map_zero, h₂.map_zero]⟩

/-- Pointwise maximum of two index functions is an index function. -/
theorem IsIndexFunction.max {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : IsIndexFunction ψ₁)
    (h₂ : IsIndexFunction ψ₂) : IsIndexFunction (fun t ↦ max (ψ₁ t) (ψ₂ t)) := by
  refine ⟨fun x hx ↦ (h₁.continuousOn x hx).max (h₂.continuousOn x hx), ?_,
    by simp [h₁.map_zero, h₂.map_zero]⟩
  intro x hx y hy hxy
  exact max_lt_max (h₁.strictMonoOn hx hy hxy) (h₂.strictMonoOn hx hy hxy)

private noncomputable def halvingSeq (T : ℝ → ℝ) (hT_lim : Tendsto T (𝓝[≥] 0) (𝓝 0)) :
    ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let δ : ℝ := Classical.choose <|
      Metric.tendsto_nhdsWithin_nhds.mp hT_lim ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)
    min (halvingSeq T hT_lim k / 2) (δ / 2)

private theorem halvingSeq_pos (T : ℝ → ℝ) (hT_lim : Tendsto T (𝓝[≥] 0) (𝓝 0)) (k : ℕ) :
    0 < halvingSeq T hT_lim k := by
  induction k with
  | zero => exact one_pos
  | succ k ih =>
    dsimp only [halvingSeq]
    have hδ : 0 < (Classical.choose <|
        Metric.tendsto_nhdsWithin_nhds.mp hT_lim ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)) :=
      (Classical.choose_spec <|
        Metric.tendsto_nhdsWithin_nhds.mp hT_lim ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)).1
    exact lt_min (half_pos ih) (half_pos hδ)

private theorem halvingSeq_succ_le_half (T : ℝ → ℝ) (hT_lim : Tendsto T (𝓝[≥] 0) (𝓝 0))
    (k : ℕ) : halvingSeq T hT_lim (k + 1) ≤ halvingSeq T hT_lim k / 2 :=
  min_le_left _ _

private theorem halvingSeq_le_pow (T : ℝ → ℝ) (hT_lim : Tendsto T (𝓝[≥] 0) (𝓝 0)) (k : ℕ) :
    halvingSeq T hT_lim k ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp [halvingSeq]
  | succ k ih =>
    calc
      halvingSeq T hT_lim (k + 1) ≤ halvingSeq T hT_lim k / 2 :=
        halvingSeq_succ_le_half T hT_lim k
      _ ≤ (1 / 2 : ℝ) ^ k / 2 := div_le_div_of_nonneg_right ih zero_le_two
      _ = (1 / 2 : ℝ) ^ (k + 1) := by ring

private theorem halvingSeq_tendsto_zero (T : ℝ → ℝ) (hT_lim : Tendsto T (𝓝[≥] 0) (𝓝 0)) :
    Tendsto (halvingSeq T hT_lim) atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (halvingSeq_pos T hT_lim k).le)
    (halvingSeq_le_pow T hT_lim) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem bound_T_halvingSeq_succ (T : ℝ → ℝ) (hT_nonneg : ∀ t ≥ 0, 0 ≤ T t)
    (hT_lim : Tendsto T (𝓝[≥] 0) (𝓝 0)) (k : ℕ) :
    T (halvingSeq T hT_lim (k + 1)) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
  set spec := Classical.choose_spec <|
    Metric.tendsto_nhdsWithin_nhds.mp hT_lim ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)
  have hδpos : 0 < Classical.choose (Metric.tendsto_nhdsWithin_nhds.mp hT_lim
      ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)) := spec.1
  have hx_mem : halvingSeq T hT_lim (k + 1) ∈ Set.Ici (0 : ℝ) :=
    (halvingSeq_pos T hT_lim (k + 1)).le
  have hx_dist : dist (halvingSeq T hT_lim (k + 1)) 0 <
      Classical.choose (Metric.tendsto_nhdsWithin_nhds.mp hT_lim
        ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (halvingSeq_pos T hT_lim (k + 1))]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδpos)
  have hbound := spec.2 hx_mem hx_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hT_nonneg _ hx_mem)] at hbound
  exact hbound.le

/-- Any bounded, nonnegative, monotone function `T : ℝ → ℝ` on `[0, ∞)` with `T(t) → 0` as
`t → 0⁺` is dominated pointwise on `[0, ∞)` by an index function. -/
theorem exists_isIndexFunction_dominating_of_bdd (T : ℝ → ℝ)
    (hT_mono : MonotoneOn T (Set.Ici 0)) (hT_nonneg : ∀ t ≥ 0, 0 ≤ T t)
    {M : ℝ} (hT_bdd : ∀ t ≥ 0, T t ≤ M) (hT_lim : Tendsto T (𝓝[≥] 0) (𝓝 0)) :
    ∃ ψ : ℝ → ℝ, IsIndexFunction ψ ∧ ∀ t ≥ 0, T t ≤ ψ t := by
  let x := halvingSeq T hT_lim
  let c : ℕ → ℝ := fun k ↦ if k = 0 then 2 * max M 0 + 2 else 2 * (1 / 2 : ℝ) ^ (k + 1)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by
    by_cases hk : k = 0
    · simp only [c, hk, ↓reduceIte]; positivity
    · simp only [c, hk, ↓reduceIte]; positivity
  have hc_sum : Summable c := by
    have hgeom : Summable (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (k + 1)) :=
      ((summable_geometric_two).comp_injective (fun _ _ h ↦ Nat.succ_injective h)).mul_left 2
    rw [← summable_nat_add_iff 1] at hgeom ⊢
    refine hgeom.congr fun k ↦ ?_
    simp [c]
  let term : ℕ → ℝ → ℝ := fun k t ↦ c k * (t / (t + x (k + 1)))
  let ψ : ℝ → ℝ := fun t ↦ ∑' k, term k t
  have hterm_nonneg : ∀ k {t : ℝ}, 0 ≤ t → 0 ≤ term k t := by
    intro k t ht
    have hden : 0 < t + x (k + 1) := add_pos_of_nonneg_of_pos ht (halvingSeq_pos T hT_lim (k + 1))
    exact mul_nonneg (hc_pos k).le (div_nonneg ht hden.le)
  have hterm_le_c : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Ici 0 → ‖term k t‖ ≤ c k := by
    intro k t ht
    have hden : 0 < t + x (k + 1) := add_pos_of_nonneg_of_pos ht (halvingSeq_pos T hT_lim (k + 1))
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nonneg k ht)]
    have hdiv_le : t / (t + x (k + 1)) ≤ 1 :=
      (div_le_one hden).mpr (le_add_of_nonneg_right (halvingSeq_pos T hT_lim (k + 1)).le)
    simpa [term] using mul_le_mul_of_nonneg_left hdiv_le (hc_pos k).le
  have hterm_cont : ∀ k, ContinuousOn (term k) (Set.Ici 0) := fun k ↦ by
    refine continuousOn_const.mul (continuousOn_id.div (continuousOn_id.add continuousOn_const) ?_)
    intro t ht
    exact (add_pos_of_nonneg_of_pos ht (halvingSeq_pos T hT_lim (k + 1))).ne'
  have hterm_summable : ∀ t ∈ Set.Ici (0 : ℝ), Summable (fun k ↦ term k t) := fun t ht ↦
    Summable.of_norm_bounded hc_sum fun k ↦ hterm_le_c k t ht
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) :=
    continuousOn_tsum hterm_cont hc_sum hterm_le_c
  have hψ_zero : ψ 0 = 0 := by
    simp [ψ, term]
  have hψ_strictMono : StrictMonoOn ψ (Set.Ici 0) := by
    intro a ha b hb hab
    have hle : ∀ k, term k a ≤ term k b := fun k ↦ by
      have ha_pos : 0 < a + x (k + 1) :=
        add_pos_of_nonneg_of_pos ha (halvingSeq_pos T hT_lim (k + 1))
      have hb_pos : 0 < b + x (k + 1) :=
        add_pos_of_nonneg_of_pos hb (halvingSeq_pos T hT_lim (k + 1))
      have hfrac : a / (a + x (k + 1)) ≤ b / (b + x (k + 1)) := by
        rw [div_le_div_iff₀ ha_pos hb_pos]
        nlinarith [(halvingSeq_pos T hT_lim (k + 1)).le]
      exact mul_le_mul_of_nonneg_left hfrac (hc_pos k).le
    have hlt0 : term 0 a < term 0 b := by
      have ha_pos : 0 < a + x 1 := add_pos_of_nonneg_of_pos ha (halvingSeq_pos T hT_lim 1)
      have hb_pos : 0 < b + x 1 := add_pos_of_nonneg_of_pos hb (halvingSeq_pos T hT_lim 1)
      have hx1 : 0 < x 1 := halvingSeq_pos T hT_lim 1
      have hfrac : a / (a + x 1) < b / (b + x 1) := by
        rw [div_lt_div_iff₀ ha_pos hb_pos]
        nlinarith
      exact mul_lt_mul_of_pos_left hfrac (hc_pos 0)
    exact (hterm_summable a ha).tsum_lt_tsum hle hlt0 (hterm_summable b hb)
  refine ⟨ψ, ⟨hψ_cont, hψ_strictMono, hψ_zero⟩, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hT0 : T 0 = 0 := by
      refine le_antisymm ?_ (hT_nonneg 0 le_rfl)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      have hle_N : T 0 ≤ T (x (N + 1)) :=
        hT_mono (Set.mem_Ici.mpr le_rfl) (halvingSeq_pos T hT_lim (N + 1)).le
          (halvingSeq_pos T hT_lim (N + 1)).le
      have hN' := bound_T_halvingSeq_succ T hT_nonneg hT_lim N
      have hp : (1 / 2 : ℝ) ^ (N + 2) ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    rw [hT0, hψ_zero]
  · by_cases ht1 : 1 < t
    · have hx1_le_t : x 1 ≤ t := by
        have hx1 : x 1 ≤ 1 / 2 := by simpa using halvingSeq_le_pow T hT_lim 1
        linarith
      have hden0 : 0 < t + x 1 := add_pos ht_pos (halvingSeq_pos T hT_lim 1)
      have hhalf : (1 / 2 : ℝ) ≤ t / (t + x 1) := by
        rw [div_le_div_iff₀ zero_lt_two hden0]
        linarith
      have hc0 : c 0 = 2 * max M 0 + 2 := by simp [c]
      have hterm0 : M ≤ term 0 t := by
        calc
          M ≤ max M 0 + 1 := le_trans (le_max_left M 0) (le_add_of_nonneg_right zero_le_one)
          _ = c 0 * (1 / 2) := by rw [hc0]; ring
          _ ≤ c 0 * (t / (t + x 1)) := mul_le_mul_of_nonneg_left hhalf (hc_pos 0).le
      exact (hT_bdd t ht).trans (hterm0.trans
        ((hterm_summable t ht).le_tsum 0 fun j _ ↦ hterm_nonneg j ht))
    · push Not at ht1
      have hex : ∃ k : ℕ, x (k + 1) < t := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (halvingSeq_tendsto_zero T hT_lim)) t ht_pos
        refine ⟨N, ?_⟩
        have hd := hN (N + 1) (Nat.le_succ N)
        rw [Real.dist_eq, sub_zero, abs_of_pos (halvingSeq_pos T hT_lim (N + 1))] at hd
        exact hd
      classical
      cases hk : Nat.find hex with
      | zero =>
        have hk_gt : x 1 < t := by simpa [hk] using Nat.find_spec hex
        have hden0 : 0 < t + x 1 := add_pos ht_pos (halvingSeq_pos T hT_lim 1)
        have hhalf : (1 / 2 : ℝ) ≤ t / (t + x 1) := by
          rw [div_le_div_iff₀ zero_lt_two hden0]
          linarith
        have hc0 : c 0 = 2 * max M 0 + 2 := by simp [c]
        have hT_le_term : T (x 0) ≤ term 0 t := by
          calc
            T (x 0) ≤ M := hT_bdd 1 zero_le_one
            _ ≤ max M 0 + 1 := le_trans (le_max_left M 0) (le_add_of_nonneg_right zero_le_one)
            _ = c 0 * (1 / 2) := by rw [hc0]; ring
            _ ≤ term 0 t := mul_le_mul_of_nonneg_left hhalf (hc_pos 0).le
        exact (hT_mono ht (halvingSeq_pos T hT_lim 0).le ht1).trans
          (hT_le_term.trans ((hterm_summable t ht).le_tsum 0 fun j _ ↦ hterm_nonneg j ht))
      | succ m =>
        have hk_gt : x (m + 2) < t := by simpa [hk] using Nat.find_spec hex
        have hk_le : t ≤ x (m + 1) := by
          refine not_lt.mp (Nat.find_min hex ?_)
          rw [hk]
          exact Nat.lt_succ_self m
        have hdenm : 0 < t + x (m + 2) := add_pos ht_pos (halvingSeq_pos T hT_lim (m + 2))
        have hhalf : (1 / 2 : ℝ) ≤ t / (t + x (m + 2)) := by
          rw [div_le_div_iff₀ zero_lt_two hdenm]
          linarith
        have hcm : c (m + 1) = 2 * (1 / 2 : ℝ) ^ (m + 2) := by simp [c]
        have hT_le_term : T (x (m + 1)) ≤ term (m + 1) t := by
          calc
            T (x (m + 1)) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
              bound_T_halvingSeq_succ T hT_nonneg hT_lim m
            _ = c (m + 1) * (1 / 2) := by rw [hcm]; ring
            _ ≤ term (m + 1) t := mul_le_mul_of_nonneg_left hhalf (hc_pos (m + 1)).le
        exact (hT_mono ht (halvingSeq_pos T hT_lim (m + 1)).le hk_le).trans
          (hT_le_term.trans ((hterm_summable t ht).le_tsum (m + 1) fun j _ ↦ hterm_nonneg j ht))

/-- Any nonnegative monotone function `T : ℝ → ℝ` on `[0, ∞)` with `T(t) → 0` as `t → 0⁺` is
dominated on `[0, 1]` by an index function. -/
theorem exists_isIndexFunction_dominating_Icc (T : ℝ → ℝ)
    (hT_mono : MonotoneOn T (Set.Ici 0)) (hT_nonneg : ∀ t ≥ 0, 0 ≤ T t)
    (hT_lim : Tendsto T (𝓝[≥] 0) (𝓝 0)) :
    ∃ ψ : ℝ → ℝ, IsIndexFunction ψ ∧ ∀ t ∈ Set.Icc 0 1, T t ≤ ψ t := by
  let T' : ℝ → ℝ := fun t ↦ if t ≤ 1 then T t else T 1
  have hT'_mono : MonotoneOn T' (Set.Ici 0) := by
    intro a ha b hb hab
    by_cases ha1 : a ≤ 1 <;> by_cases hb1 : b ≤ 1
    · simp only [T', ha1, hb1, ↓reduceIte]
      exact hT_mono ha hb hab
    · simp only [T', ha1, hb1, ↓reduceIte]
      exact hT_mono ha zero_le_one ha1
    · exact absurd (hab.trans hb1) ha1
    · simp only [T', ha1, hb1, ↓reduceIte, le_rfl]
  have hT'_nonneg : ∀ t ≥ 0, 0 ≤ T' t := fun t ht ↦ by
    by_cases ht1 : t ≤ 1
    · simp only [T', ht1, ↓reduceIte]; exact hT_nonneg t ht
    · simp only [T', ht1, ↓reduceIte]; exact hT_nonneg 1 zero_le_one
  have hT'_bdd : ∀ t ≥ 0, T' t ≤ T 1 := fun t ht ↦ by
    by_cases ht1 : t ≤ 1
    · simp only [T', ht1, ↓reduceIte]; exact hT_mono ht zero_le_one ht1
    · simp only [T', ht1, ↓reduceIte, le_rfl]
  have hT'_lim : Tendsto T' (𝓝[≥] 0) (𝓝 0) := by
    refine hT_lim.congr' ?_
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [Iio_mem_nhds zero_lt_one] with t ht
    simp [T', ht.le]
  obtain ⟨ψ, hψ, hdom⟩ :=
    exists_isIndexFunction_dominating_of_bdd T' hT'_mono hT'_nonneg hT'_bdd hT'_lim
  refine ⟨ψ, hψ, fun t ht ↦ ?_⟩
  simpa [T', ht.2] using hdom t ht.1

/-- For strictly positive weights `(σ_j)` and nonnegative summable coefficients `(a_j)`, the
spectral tail sum `β ↦ ∑' j, if σ j ^ 2 ≤ β then a j else 0` converges to `0` as `β → 0⁺`
inside `[0, ∞)`. -/
theorem tendsto_tsum_tail_nhdsWithin_zero {ι : Type*} (σ a : ι → ℝ) (hσ : ∀ j, 0 < σ j)
    (ha_nonneg : ∀ j, 0 ≤ a j) (ha_sum : Summable a) :
    Tendsto (fun β : ℝ ↦ ∑' j, if σ j ^ 2 ≤ β then a j else 0) (𝓝[≥] 0) (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨F, hF_sub⟩ := exists_finset_tsum_sub_sum_lt ha_nonneg ha_sum hε
  by_cases hFempty : F = ∅
  · refine ⟨1, one_pos, fun β _ _ ↦ ?_⟩
    have hsum_le : ∑' j, (if σ j ^ 2 ≤ β then a j else 0) ≤ ∑' j, a j := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_) ?_ ha_sum
      · split_ifs <;> simp [ha_nonneg j]
      · refine ha_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> simp [ha_nonneg j]) fun j ↦ ?_
        split_ifs <;> simp [ha_nonneg j]
    have htot_lt : ∑' j, a j < ε := by
      simpa [hFempty] using hF_sub
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun j ↦ by split_ifs <;> simp [ha_nonneg j])]
    exact hsum_le.trans_lt htot_lt
  · have hFne : F.Nonempty := Finset.ne_empty_iff_nonempty.mp hFempty
    let δ : ℝ := F.inf' hFne (fun j ↦ σ j ^ 2)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro j _
      exact sq_pos_of_pos (hσ j)
    refine ⟨δ, hδ_pos, fun β hβ_nonneg hβ_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hβ_nonneg] at hβ_dist
    have hβ_lt : ∀ j ∈ F, β < σ j ^ 2 := fun j hj ↦
      hβ_dist.trans_le (Finset.inf'_le (fun k ↦ σ k ^ 2) hj)
    have hrem_lt : (∑' j : ι, if j ∈ F then 0 else a j) < ε := by
      rwa [tsum_ite_not_mem_eq F ha_sum]
    have hle_tail : ∑' j, (if σ j ^ 2 ≤ β then a j else 0) ≤
        ∑' j : ι, (if j ∈ F then 0 else a j) := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_) ?_ (summable_ite_not_mem F ha_sum)
      · by_cases hjF : j ∈ F
        · simp [hjF, (hβ_lt j hjF).not_ge]
        · simp only [hjF, ↓reduceIte]
          split_ifs <;> simp [ha_nonneg j]
      · refine ha_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> simp [ha_nonneg j])
          fun j ↦ by split_ifs <;> simp [ha_nonneg j]
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun j ↦ by split_ifs <;> simp [ha_nonneg j])]
    exact hle_tail.trans_lt hrem_lt

/-- **Tail-Sum Dominance**: for any strictly positive singular values `(σ_j)` and any
nonnegative summable sequence `(a_j)` (with arbitrary index type `ι`), there exists an index
function `ψ : ℝ → ℝ` such that `∑_{σ_j^2 ≤ β} a_j ≤ ψ(β) ^ 2` for all `β ≥ 0`. -/
theorem exists_isIndexFunction_dominating_tailSum {ι : Type*} (σ a : ι → ℝ)
    (hσ : ∀ j, 0 < σ j) (ha_nonneg : ∀ j, 0 ≤ a j) (ha_sum : Summable a) :
    ∃ ψ : ℝ → ℝ, IsIndexFunction ψ ∧
      ∀ β ≥ 0, (∑' j, if σ j ^ 2 ≤ β then a j else 0) ≤ ψ β ^ 2 := by
  let T : ℝ → ℝ := fun β ↦ ∑' j, if σ j ^ 2 ≤ β then a j else 0
  have hT_mono : MonotoneOn T (Set.Ici 0) := by
    intro β₁ _ β₂ _ hβ
    refine Summable.tsum_le_tsum (fun j ↦ ?_) ?_ ?_
    · by_cases h1 : σ j ^ 2 ≤ β₁
      · simp [h1, h1.trans hβ]
      · simp only [h1, ↓reduceIte]
        split_ifs <;> simp [ha_nonneg j]
    · exact ha_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> simp [ha_nonneg j])
        fun j ↦ by split_ifs <;> simp [ha_nonneg j]
    · exact ha_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> simp [ha_nonneg j])
        fun j ↦ by split_ifs <;> simp [ha_nonneg j]
  have hT_nonneg : ∀ β ≥ 0, 0 ≤ T β := fun β _ ↦
    tsum_nonneg fun j ↦ by split_ifs <;> simp [ha_nonneg j]
  have hT_bdd : ∀ β ≥ 0, T β ≤ ∑' j, a j := fun β _ ↦
    Summable.tsum_le_tsum (fun j ↦ by split_ifs <;> simp [ha_nonneg j])
      (ha_sum.of_nonneg_of_le (fun j ↦ by split_ifs <;> simp [ha_nonneg j])
        fun j ↦ by split_ifs <;> simp [ha_nonneg j])
      ha_sum
  have hT_lim := tendsto_tsum_tail_nhdsWithin_zero σ a hσ ha_nonneg ha_sum
  obtain ⟨ψ₀, hψ₀, hdom⟩ :=
    exists_isIndexFunction_dominating_of_bdd T hT_mono hT_nonneg hT_bdd hT_lim
  refine ⟨fun t ↦ Real.sqrt (ψ₀ t), hψ₀.sqrt, fun β hβ ↦ ?_⟩
  rw [Real.sq_sqrt (hψ₀.nonneg hβ)]
  exact hdom β hβ

end IndexFunction

/-! ### 2. Piecewise Continuity on Compact Intervals -/

section PiecewiseContinuousOn

/-- A real function `f : ℝ → ℝ` is piecewise continuous on `[a, b]` if `|f|` is bounded above on
`[a, b]` and `f` is continuous on `[a, b] \ s` for some finite set `s : Finset ℝ`. -/
def IsPiecewiseContinuousOn (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  BddAbove ((fun x ↦ |f x|) '' Set.Icc a b) ∧ ∃ s : Finset ℝ, ContinuousOn f (Set.Icc a b \ ↑s)

/-- Definitional equation for `Real.IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_def (a b : ℝ) (f : ℝ → ℝ) :
    IsPiecewiseContinuousOn a b f =
      (BddAbove ((fun x ↦ |f x|) '' Set.Icc a b) ∧
        ∃ s : Finset ℝ, ContinuousOn f (Set.Icc a b \ ↑s)) :=
  rfl

/-- Logical characterization of `Real.IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_iff {a b : ℝ} {f : ℝ → ℝ} :
    IsPiecewiseContinuousOn a b f ↔
      BddAbove ((fun x ↦ |f x|) '' Set.Icc a b) ∧
        ∃ s : Finset ℝ, ContinuousOn f (Set.Icc a b \ ↑s) :=
  Iff.rfl

/-- Boundedness of `|f|` on `[a, b]` from piecewise continuity on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.bddAbove_image_abs_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOn a b f) : BddAbove ((fun x ↦ |f x|) '' Set.Icc a b) :=
  hf.1

/-- Piecewise continuity restricts to subintervals `[a', b'] ⊆ [a, b]`. -/
theorem IsPiecewiseContinuousOn.mono_Icc {a b a' b' : ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOn a b f) (ha : a ≤ a') (hb : b' ≤ b) :
    IsPiecewiseContinuousOn a' b' f := by
  obtain ⟨hbdd, s, hs⟩ := hf
  have hsub : Set.Icc a' b' ⊆ Set.Icc a b := Set.Icc_subset_Icc ha hb
  exact ⟨hbdd.mono (Set.image_mono hsub), s, hs.mono (Set.sdiff_subset_sdiff_left hsub)⟩

/-- Every function continuous on `[a, b]` is piecewise continuous on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.of_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : IsPiecewiseContinuousOn a b f :=
  ⟨(isCompact_Icc.image_of_continuousOn hf.abs).bddAbove, ∅, by simpa using hf⟩

/-- Piecewise continuity on `[a, b]` is closed under pointwise addition. -/
theorem IsPiecewiseContinuousOn.add {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOn a b f) (hg : IsPiecewiseContinuousOn a b g) :
    IsPiecewiseContinuousOn a b (fun x ↦ f x + g x) := by
  classical
  obtain ⟨⟨Mf, hMf⟩, sf, hcf⟩ := hf
  obtain ⟨⟨Mg, hMg⟩, sg, hcg⟩ := hg
  refine ⟨⟨Mf + Mg, ?_⟩, sf ∪ sg,
    (hcf.mono (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_left))).add
      (hcg.mono (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right)))⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (abs_add_le (f x) (g x)).trans (add_le_add (hMf ⟨x, hx, rfl⟩) (hMg ⟨x, hx, rfl⟩))

/-- Piecewise continuity on `[a, b]` is closed under scalar multiplication. -/
theorem IsPiecewiseContinuousOn.const_mul {a b : ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOn a b f) : IsPiecewiseContinuousOn a b (fun x ↦ c * f x) := by
  obtain ⟨⟨Mf, hMf⟩, sf, hcf⟩ := hf
  refine ⟨⟨|c| * max 0 Mf, ?_⟩, sf, continuousOn_const.mul hcf⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hMf ⟨x, hx, rfl⟩).trans (le_max_right 0 Mf)) (abs_nonneg c)

/-- Piecewise continuity on `[a, b]` is closed under pointwise negation. -/
theorem IsPiecewiseContinuousOn.neg {a b : ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOn a b f) : IsPiecewiseContinuousOn a b (fun x ↦ -f x) := by
  simpa using hf.const_mul (-1)

/-- Piecewise continuity on `[a, b]` is closed under pointwise subtraction. -/
theorem IsPiecewiseContinuousOn.sub {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOn a b f) (hg : IsPiecewiseContinuousOn a b g) :
    IsPiecewiseContinuousOn a b (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- For every cutoff `x₀ : ℝ`, the indicator `(Set.Iic x₀).indicator 1` is piecewise continuous
on `[a, b]`. -/
theorem isPiecewiseContinuousOn_indicator_Iic (a b x₀ : ℝ) :
    IsPiecewiseContinuousOn a b ((Set.Iic x₀).indicator (1 : ℝ → ℝ)) := by
  refine ⟨⟨1, ?_⟩, {x₀}, fun y hy ↦ ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    by_cases h : y ∈ Set.Iic x₀ <;> simp [h]
  · have hy_ne : y ≠ x₀ := by simpa using hy.2
    rcases lt_or_gt_of_ne hy_ne with hlt | hgt
    · refine (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq ?_ (by simp [hlt.le])
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [Iio_mem_nhds hlt] with z hz
      simp [hz.le]
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
        (by simp [not_le.mpr hgt])
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      simp [not_le.mpr hz]

end PiecewiseContinuousOn

end Real

namespace ContinuousLinearMap

/-! ### 3. Cross-Space Spectral Diagonal and Filter Operators -/

section SpectralDiagOp

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private instance instCompleteClosureSpan (v : ι → X) :
    CompleteSpace (Submodule.span ℝ (Set.range v)).topologicalClosure :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Bounded cross-space diagonal operator `y ↦ ∑' j, (w_j * ⟪y, u_j⟫_ℝ) • v_j` from `Y` to `X`
defined along orthonormal families `u : ι → Y` and `v : ι → X` with bounded weights `w : ι → ℝ`. -/
noncomputable def spectralDiagOp {u : ι → Y} {v : ι → X} (hu : Orthonormal ℝ u)
    (hv : Orthonormal ℝ v) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)) :
    Y →L[ℝ] X :=
  let Ku := (Submodule.span ℝ (Set.range u)).topologicalClosure
  let Kv := (Submodule.span ℝ (Set.range v)).topologicalClosure
  let d : lp (fun _ : ι ↦ ℝ) ∞ :=
    ⟨w, memℓp_infty (let ⟨C, hC⟩ := hw; ⟨C, by rintro _ ⟨j, rfl⟩; exact hC ⟨j, rfl⟩⟩)⟩
  let eu := (InnerProductSpace.orthonormalHilbertBasis hu).repr.toContinuousLinearEquiv
  let ev := (InnerProductSpace.orthonormalHilbertBasis hv).repr.symm.toContinuousLinearEquiv
  Kv.subtypeL ∘L ev.toContinuousLinearMap ∘L (lp.diagonalCLM d) ∘L eu.toContinuousLinearMap ∘L
    Ku.orthogonalProjectionOnto

/-- Definitional formula for `ContinuousLinearMap.spectralDiagOp`. -/
theorem spectralDiagOp_def {u : ι → Y} {v : ι → X} (hu : Orthonormal ℝ u)
    (hv : Orthonormal ℝ v) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)) :
    spectralDiagOp hu hv w hw =
      let Ku := (Submodule.span ℝ (Set.range u)).topologicalClosure
      let Kv := (Submodule.span ℝ (Set.range v)).topologicalClosure
      let d : lp (fun _ : ι ↦ ℝ) ∞ :=
        ⟨w, memℓp_infty (let ⟨C, hC⟩ := hw; ⟨C, by rintro _ ⟨j, rfl⟩; exact hC ⟨j, rfl⟩⟩)⟩
      let eu := (InnerProductSpace.orthonormalHilbertBasis hu).repr.toContinuousLinearEquiv
      let ev := (InnerProductSpace.orthonormalHilbertBasis hv).repr.symm.toContinuousLinearEquiv
      Kv.subtypeL ∘L ev.toContinuousLinearMap ∘L (lp.diagonalCLM d) ∘L eu.toContinuousLinearMap ∘L
        Ku.orthogonalProjectionOnto :=
  rfl

/-- Unconditional series expansion `HasSum (fun j ↦ (w_j * ⟪y, u_j⟫_ℝ) • v_j)
(spectralDiagOp hu hv w hw y)`. -/
theorem hasSum_spectralDiagOp {u : ι → Y} {v : ι → X} (hu : Orthonormal ℝ u)
    (hv : Orthonormal ℝ v) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)) (y : Y) :
    HasSum (fun j ↦ (w j * ⟪y, u j⟫_ℝ) • v j) (spectralDiagOp hu hv w hw y) := by
  let Ku := (Submodule.span ℝ (Set.range u)).topologicalClosure
  let Kv := (Submodule.span ℝ (Set.range v)).topologicalClosure
  let d : lp (fun _ : ι ↦ ℝ) ∞ :=
    ⟨w, memℓp_infty (let ⟨C, hC⟩ := hw; ⟨C, by rintro _ ⟨j, rfl⟩; exact hC ⟨j, rfl⟩⟩)⟩
  have hsum := Kv.subtypeL.hasSum ((InnerProductSpace.orthonormalHilbertBasis hv).hasSum_repr_symm
    (lp.diagonalCLM d ((InnerProductSpace.orthonormalHilbertBasis hu).repr
      (Ku.orthogonalProjectionOnto y))))
  refine hsum.congr_fun fun j ↦ ?_
  rw [map_smul, Submodule.subtypeL_apply, lp.diagonalCLM_apply,
    InnerProductSpace.orthonormalHilbertBasis_repr_orthogonalProjectionOnto,
    InnerProductSpace.coe_orthonormalHilbertBasis]
  rfl

/-- Action of `spectralDiagOp` on a left singular vector:
`spectralDiagOp hu hv w hw (u_j) = w_j • v_j`. -/
theorem spectralDiagOp_apply_orthonormal {u : ι → Y} {v : ι → X} (hu : Orthonormal ℝ u)
    (hv : Orthonormal ℝ v) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)) (j : ι) :
    spectralDiagOp hu hv w hw (u j) = w j • v j := by
  classical
  have hsum :
      HasSum (fun k ↦ if k = j then w j • v j else 0) (spectralDiagOp hu hv w hw (u j)) := by
    refine (hasSum_spectralDiagOp hu hv w hw (u j)).congr_fun fun k ↦ ?_
    rcases eq_or_ne k j with rfl | hkj
    · simp [hu.norm_eq_one k]
    · simp [hkj, hu.inner_eq_zero (Ne.symm hkj)]
  exact hsum.unique (hasSum_ite_eq j (w j • v j))

/-- Inner product extraction `⟪spectralDiagOp hu hv w hw y, v_j⟫_ℝ = w_j * ⟪y, u_j⟫_ℝ`. -/
theorem inner_spectralDiagOp {u : ι → Y} {v : ι → X} (hu : Orthonormal ℝ u)
    (hv : Orthonormal ℝ v) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)) (y : Y)
    (j : ι) :
    ⟪spectralDiagOp hu hv w hw y, v j⟫_ℝ = w j * ⟪y, u j⟫_ℝ := by
  classical
  have hsum : HasSum (fun k ↦ if k = j then w j * ⟪y, u j⟫_ℝ else 0)
      ⟪v j, spectralDiagOp hu hv w hw y⟫_ℝ := by
    refine ((innerSL ℝ (v j)).hasSum (hasSum_spectralDiagOp hu hv w hw y)).congr_fun fun k ↦ ?_
    dsimp only [innerSL_apply_apply]
    rw [real_inner_smul_right]
    rcases eq_or_ne k j with rfl | hkj
    · simp [hv.norm_eq_one k]
    · simp [hkj, hv.inner_eq_zero (Ne.symm hkj)]
  rw [real_inner_comm]
  exact ((hasSum_ite_eq j (w j * ⟪y, u j⟫_ℝ)).unique hsum).symm

/-- Pythagorean squared-norm expansion for `spectralDiagOp`:
`HasSum (fun j ↦ (w_j * ⟪y, u_j⟫_ℝ) ^ 2) (‖spectralDiagOp hu hv w hw y‖ ^ 2)`. -/
theorem hasSum_norm_sq_spectralDiagOp {u : ι → Y} {v : ι → X} (hu : Orthonormal ℝ u)
    (hv : Orthonormal ℝ v) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|)) (y : Y) :
    HasSum (fun j ↦ (w j * ⟪y, u j⟫_ℝ) ^ 2) (‖spectralDiagOp hu hv w hw y‖ ^ 2) := by
  have horth : Pairwise fun i j ↦
      ⟪(w i * ⟪y, u i⟫_ℝ) • v i, (w j * ⟪y, u j⟫_ℝ) • v j⟫_ℝ = 0 := fun i j hij ↦ by
    simp [real_inner_smul_left, real_inner_smul_right, hv.inner_eq_zero hij]
  refine (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth
    (hasSum_spectralDiagOp hu hv w hw y)).congr_fun fun j ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, hv.norm_eq_one j, mul_one, sq_abs]

/-- Operator norm bound for `spectralDiagOp`: if `0 ≤ C` and `∀ j, |w j| ≤ C`, then
`‖spectralDiagOp hu hv w hw‖ ≤ C`. -/
theorem norm_spectralDiagOp_le {u : ι → Y} {v : ι → X} (hu : Orthonormal ℝ u)
    (hv : Orthonormal ℝ v) (w : ι → ℝ) (hw : BddAbove (Set.range fun j ↦ |w j|))
    {C : ℝ} (hC : 0 ≤ C) (hwC : ∀ j, |w j| ≤ C) :
    ‖spectralDiagOp hu hv w hw‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ ?_
  have hsum := hasSum_norm_sq_spectralDiagOp hu hv w hw y
  have hbes : HasSum (fun j ↦ C ^ 2 * ⟪y, u j⟫_ℝ ^ 2) (C ^ 2 * ∑' j, ⟪y, u j⟫_ℝ ^ 2) :=
    ((hu.inner_products_summable y).congr fun j ↦ by
      simp only [Real.norm_eq_abs, sq_abs, real_inner_comm]).hasSum.mul_left _
  have hle_sum : ‖spectralDiagOp hu hv w hw y‖ ^ 2 ≤ C ^ 2 * ‖y‖ ^ 2 := by
    calc
      ‖spectralDiagOp hu hv w hw y‖ ^ 2 ≤ C ^ 2 * ∑' j, ⟪y, u j⟫_ℝ ^ 2 := by
        refine hasSum_le (fun j ↦ ?_) hsum hbes
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w j)) (hwC j) 2)
          (sq_nonneg _)
      _ ≤ C ^ 2 * ‖y‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
        have hbes' := hu.tsum_inner_products_le y
        simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using hbes'
  rw [← mul_pow] at hle_sum
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg hC (norm_nonneg y)) two_ne_zero).mp hle_sum

end SpectralDiagOp

section SpectralFilter

variable {ι X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Linear spectral filter operator `y ↦ ∑' j, (rhat (σ_j^2) * σ_j * ⟪y, u_j⟫_ℝ) • v_j`
associated with an SVD `(u, v, σ)` of `Atilde : X →L[ℝ] Y` and filter function `rhat`. -/
noncomputable def spectralFilterOp {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ)
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|)) : Y →L[ℝ] X :=
  spectralDiagOp h.orthonormal_left h.orthonormal_right (fun j ↦ rhat (σ j ^ 2) * σ j) hr

/-- Definitional formula for `ContinuousLinearMap.spectralFilterOp`. -/
theorem spectralFilterOp_def {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ)
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|)) :
    spectralFilterOp h rhat hr =
      spectralDiagOp h.orthonormal_left h.orthonormal_right (fun j ↦ rhat (σ j ^ 2) * σ j) hr :=
  rfl

/-- Unconditional series expansion of `spectralFilterOp`:
`HasSum (fun j ↦ (rhat (σ_j^2) * σ_j * ⟪y, u_j⟫_ℝ) • v_j) (spectralFilterOp h rhat hr y)`. -/
theorem hasSum_spectralFilterOp {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ)
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|)) (y : Y) :
    HasSum (fun j ↦ (rhat (σ j ^ 2) * σ j * ⟪y, u j⟫_ℝ) • v j)
      (spectralFilterOp h rhat hr y) :=
  hasSum_spectralDiagOp h.orthonormal_left h.orthonormal_right (fun j ↦ rhat (σ j ^ 2) * σ j) hr y

/-- Series evaluation of `spectralFilterOp` in coordinates. -/
theorem spectralFilterOp_apply_eq_tsum {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ)
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|)) (y : Y) :
    spectralFilterOp h rhat hr y = ∑' j, (rhat (σ j ^ 2) * σ j * ⟪y, u j⟫_ℝ) • v j :=
  (hasSum_spectralFilterOp h rhat hr y).tsum_eq.symm

/-- Evaluating `spectralFilterOp` on `Atilde x`:
`HasSum (fun j ↦ (rhat (σ_j^2) * σ_j^2 * ⟪x, v_j⟫_ℝ) • v_j)
  (spectralFilterOp h rhat hr (Atilde x))`. -/
theorem hasSum_spectralFilterOp_apply {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ)
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|)) (x : X) :
    HasSum (fun j ↦ (rhat (σ j ^ 2) * σ j ^ 2 * ⟪x, v j⟫_ℝ) • v j)
      (spectralFilterOp h rhat hr (Atilde x)) := by
  refine (hasSum_spectralFilterOp h rhat hr (Atilde x)).congr_fun fun j ↦ ?_
  rw [h.inner_apply_left x j]
  ring_nf

/-- Bias expansion for `spectralFilterOp` on `(ker Atilde)ᗮ`:
`HasSum (fun j ↦ ((rhat (σ_j^2) * σ_j^2 - 1) * ⟪x, v_j⟫_ℝ) ^ 2)
  (‖spectralFilterOp h rhat hr (Atilde x) - x‖ ^ 2)`. -/
theorem IsSVD.hasSum_norm_sq_spectralFilterOp_sub {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ)
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|))
    {x : X} (hx : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) :
    HasSum (fun j ↦ ((rhat (σ j ^ 2) * σ j ^ 2 - 1) * ⟪x, v j⟫_ℝ) ^ 2)
      (‖spectralFilterOp h rhat hr (Atilde x) - x‖ ^ 2) := by
  have hx_mem : x ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
    h.closure_span_right_eq_orthogonal_ker.symm ▸ hx
  have hx_sum : HasSum (fun j ↦ ⟪x, v j⟫_ℝ • v j) x :=
    InnerProductSpace.hasSum_inner_smul_of_mem_closure_span h.orthonormal_right hx_mem
  have hdiff : HasSum (fun j ↦ ((rhat (σ j ^ 2) * σ j ^ 2 - 1) * ⟪x, v j⟫_ℝ) • v j)
      (spectralFilterOp h rhat hr (Atilde x) - x) := by
    refine ((hasSum_spectralFilterOp_apply h rhat hr x).sub hx_sum).congr_fun fun j ↦ ?_
    rw [sub_mul, one_mul, sub_smul]
  have horth : Pairwise fun i j ↦
      ⟪((rhat (σ i ^ 2) * σ i ^ 2 - 1) * ⟪x, v i⟫_ℝ) • v i,
        ((rhat (σ j ^ 2) * σ j ^ 2 - 1) * ⟪x, v j⟫_ℝ) • v j⟫_ℝ = 0 := fun i j hij ↦ by
    simp [real_inner_smul_left, real_inner_smul_right, h.orthonormal_right.inner_eq_zero hij]
  refine (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth hdiff).congr_fun fun j ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, h.orthonormal_right.norm_eq_one j, mul_one, sq_abs]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Boundedness of `|rhat (σ_j^2)|` implies boundedness of `|rhat (σ_j^2) * σ_j|`. -/
theorem IsSVD.bddAbove_abs_mul_singularValue {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {rhat : ℝ → ℝ}
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2)|)) :
    BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|) := by
  obtain ⟨M, hM⟩ := hr
  refine ⟨max M 0 * ‖Atilde‖, ?_⟩
  rintro _ ⟨j, rfl⟩
  dsimp only
  rw [abs_mul, abs_of_pos (h.singularValue_pos j)]
  exact mul_le_mul ((hM ⟨j, rfl⟩).trans (le_max_left M 0)) (h.singularValue_le_opNorm j)
    (h.singularValue_pos j).le (le_max_right M 0)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Piecewise continuity of `rhat` on `[0, ‖Atilde‖ ^ 2]` ensures boundedness of
`j ↦ |rhat (σ_j ^ 2)|`. -/
theorem IsSVD.isPiecewiseContinuousOn_bddAbove_abs {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {rhat : ℝ → ℝ}
    (hpc : Real.IsPiecewiseContinuousOn 0 (‖Atilde‖ ^ 2) rhat) :
    BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2)|) := by
  obtain ⟨M, hM⟩ := hpc.bddAbove_image_abs_Icc
  refine ⟨M, ?_⟩
  rintro _ ⟨j, rfl⟩
  refine hM ⟨σ j ^ 2, ?_, rfl⟩
  exact ⟨sq_nonneg _, pow_le_pow_left₀ (h.singularValue_nonneg j) (h.singularValue_le_opNorm j) 2⟩

/-- Noise-amplification bound for `spectralFilterOp`: if `0 ≤ C`,
`∀ j, σ j ^ 2 * |rhat (σ j ^ 2)| ≤ C`, and `|rhat (σ j ^ 2)|` is bounded above, then for every
`z : Y`, `‖spectralFilterOp h rhat hr z‖ ≤ √C * √(⨆ i, |rhat (σ i ^ 2)|) * ‖z‖`. -/
theorem IsSVD.norm_spectralFilterOp_apply_le {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) {rhat : ℝ → ℝ}
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|))
    (hbdd : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2)|))
    {C : ℝ} (hC : 0 ≤ C) (hfilt : ∀ j, σ j ^ 2 * |rhat (σ j ^ 2)| ≤ C) (z : Y) :
    ‖spectralFilterOp h rhat hr z‖ ≤
      Real.sqrt C * Real.sqrt (⨆ i, |rhat (σ i ^ 2)|) * ‖z‖ := by
  let M : ℝ := ⨆ i, |rhat (σ i ^ 2)|
  have hM_nonneg : 0 ≤ M := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hsum := hasSum_norm_sq_spectralDiagOp h.orthonormal_left h.orthonormal_right
    (fun j ↦ rhat (σ j ^ 2) * σ j) hr z
  have hbes : HasSum (fun j ↦ (C * M) * ⟪z, u j⟫_ℝ ^ 2) ((C * M) * ∑' j, ⟪z, u j⟫_ℝ ^ 2) :=
    ((h.orthonormal_left.inner_products_summable z).congr fun j ↦ by
      simp only [Real.norm_eq_abs, sq_abs, real_inner_comm]).hasSum.mul_left _
  have hsq_le : ‖spectralFilterOp h rhat hr z‖ ^ 2 ≤
      (Real.sqrt C * Real.sqrt M * ‖z‖) ^ 2 := by
    calc
      ‖spectralFilterOp h rhat hr z‖ ^ 2 ≤ (C * M) * ∑' j, ⟪z, u j⟫_ℝ ^ 2 := by
        refine hasSum_le (fun j ↦ ?_) hsum hbes
        have hwj : (rhat (σ j ^ 2) * σ j) ^ 2 ≤ C * M := by
          have habs_le : |rhat (σ j ^ 2)| ≤ M := le_ciSup hbdd j
          calc
            (rhat (σ j ^ 2) * σ j) ^ 2 = (σ j ^ 2 * |rhat (σ j ^ 2)|) * |rhat (σ j ^ 2)| := by
              rw [mul_pow, ← sq_abs (rhat (σ j ^ 2)), sq]
              ring
            _ ≤ C * M := mul_le_mul (hfilt j) habs_le (abs_nonneg _) hC
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hwj (sq_nonneg _)
      _ ≤ (C * M) * ‖z‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC hM_nonneg)
        have hbes' := h.orthonormal_left.tsum_inner_products_le z
        simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using hbes'
      _ = (Real.sqrt C * Real.sqrt M * ‖z‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hM_nonneg]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg M)) (norm_nonneg z))
    two_ne_zero).mp hsq_le

/-! ### 4. Linear Spectral Filter Regularization with Bias -/

/-- Spectral filter reconstruction with additive bias term:
`y ↦ b + ∑' j, (rhat (σ_j^2) * σ_j * ⟪y, u_j⟫_ℝ) • v_j`. -/
noncomputable def spectralFilterWithBias {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (b : X) (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ)
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|)) (y : Y) : X :=
  b + spectralFilterOp h rhat hr y

/-- Definitional formula for `ContinuousLinearMap.spectralFilterWithBias`. -/
theorem spectralFilterWithBias_def {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (b : X) (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ)
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|)) :
    spectralFilterWithBias b h rhat hr = fun y ↦ b + spectralFilterOp h rhat hr y :=
  rfl

/-- Evaluation formula for `spectralFilterWithBias`. -/
@[simp, grind =]
theorem spectralFilterWithBias_apply {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ}
    (b : X) (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ)
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|)) (y : Y) :
    spectralFilterWithBias b h rhat hr y = b + spectralFilterOp h rhat hr y :=
  rfl

/-- Series evaluation of `spectralFilterWithBias`. -/
theorem spectralFilterWithBias_eq_add_tsum {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (b : X) (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ)
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|)) (y : Y) :
    spectralFilterWithBias b h rhat hr y =
      b + ∑' j, (rhat (σ j ^ 2) * σ j * ⟪y, u j⟫_ℝ) • v j := by
  rw [spectralFilterWithBias_apply, spectralFilterOp_apply_eq_tsum]

/-- Quantitative bias + noise + approximation error bound for `spectralFilterWithBias`. -/
theorem IsSVD.norm_spectralFilterWithBias_sub_le {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (b : X) (rhat : ℝ → ℝ)
    (hr : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2) * σ j|))
    (hbdd : BddAbove (Set.range fun j ↦ |rhat (σ j ^ 2)|))
    {C δ : ℝ} (hC : 0 ≤ C) (hfilt : ∀ j, σ j ^ 2 * |rhat (σ j ^ 2)| ≤ C)
    (x : X) {yδ : Y} (hy : ‖yδ - Atilde x‖ ≤ δ) :
    ‖spectralFilterWithBias b h rhat hr yδ - x‖ ≤
      ‖b‖ + Real.sqrt C * (δ * Real.sqrt (⨆ i, |rhat (σ i ^ 2)|)) +
        ‖spectralFilterOp h rhat hr (Atilde x) - x‖ := by
  have hsplit : spectralFilterWithBias b h rhat hr yδ - x =
      b + spectralFilterOp h rhat hr (yδ - Atilde x) +
        (spectralFilterOp h rhat hr (Atilde x) - x) := by
    rw [spectralFilterWithBias_apply, map_sub]
    abel
  have hnoise := h.norm_spectralFilterOp_apply_le hr hbdd hC hfilt (yδ - Atilde x)
  have hnoise' : ‖spectralFilterOp h rhat hr (yδ - Atilde x)‖ ≤
      Real.sqrt C * (δ * Real.sqrt (⨆ i, |rhat (σ i ^ 2)|)) := by
    calc
      ‖spectralFilterOp h rhat hr (yδ - Atilde x)‖ ≤
          Real.sqrt C * Real.sqrt (⨆ i, |rhat (σ i ^ 2)|) * ‖yδ - Atilde x‖ := hnoise
      _ ≤ Real.sqrt C * Real.sqrt (⨆ i, |rhat (σ i ^ 2)|) * δ := by
        gcongr
      _ = Real.sqrt C * (δ * Real.sqrt (⨆ i, |rhat (σ i ^ 2)|)) := by ring
  calc
    ‖spectralFilterWithBias b h rhat hr yδ - x‖ =
        ‖b + spectralFilterOp h rhat hr (yδ - Atilde x) +
          (spectralFilterOp h rhat hr (Atilde x) - x)‖ := by rw [hsplit]
    _ ≤ ‖b + spectralFilterOp h rhat hr (yδ - Atilde x)‖ +
        ‖spectralFilterOp h rhat hr (Atilde x) - x‖ := norm_add_le _ _
    _ ≤ ‖b‖ + ‖spectralFilterOp h rhat hr (yδ - Atilde x)‖ +
        ‖spectralFilterOp h rhat hr (Atilde x) - x‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖b‖ + Real.sqrt C * (δ * Real.sqrt (⨆ i, |rhat (σ i ^ 2)|)) +
        ‖spectralFilterOp h rhat hr (Atilde x) - x‖ := by gcongr

/-- **Bias-Free Approximation Convergence**: for any `x ∈ (ker Atilde)ᗮ`, if
`rhat_L(σ_j^2) → σ_j⁻²` as `L → 1⁻` and `σ_j^2 * |rhat_L(σ_j^2)| ≤ C` uniformly for `L ∈ [0, 1)`,
then the noise-free spectral filter approximation error `‖spectralFilterOp ... (Atilde x) - x‖`
converges to `0` as `L → 1⁻`. -/
theorem IsSVD.tendsto_norm_spectralFilterOp_apply_sub {Atilde : X →L[ℝ] Y} {u : ι → Y}
    {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ → ℝ)
    (hr : ∀ L ∈ Set.Ico (0 : ℝ) 1, BddAbove (Set.range fun j ↦ |rhat L (σ j ^ 2)|))
    (hpoint : ∀ j, Tendsto (fun L ↦ rhat L (σ j ^ 2)) (𝓝[<] 1) (𝓝 (σ j ^ 2)⁻¹))
    {C : ℝ} (hC : 0 ≤ C) (hfilt : ∀ L ∈ Set.Ico (0 : ℝ) 1, ∀ j, σ j ^ 2 * |rhat L (σ j ^ 2)| ≤ C)
    {x : X} (hx : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ) :
    Tendsto
      (fun L ↦ if hL : L ∈ Set.Ico (0 : ℝ) 1 then
        ‖spectralFilterOp h (rhat L) (h.bddAbove_abs_mul_singularValue (hr L hL)) (Atilde x) - x‖
      else 0)
      (𝓝[<] 1) (𝓝 0) := by
  classical
  have hx_mem : x ∈ (Submodule.span ℝ (Set.range v)).topologicalClosure :=
    h.closure_span_right_eq_orthogonal_ker.symm ▸ hx
  have hx_sum : HasSum (fun j ↦ ⟪x, v j⟫_ℝ ^ 2) (‖x‖ ^ 2) :=
    InnerProductSpace.hasSum_inner_sq_of_mem_closure_span h.orthonormal_right hx_mem
  have hx_summable : Summable (fun j ↦ ⟪x, v j⟫_ℝ ^ 2) := hx_sum.summable
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  have hcoeff : Summable fun j ↦ (C + 1) ^ 2 * ⟪x, v j⟫_ℝ ^ 2 := hx_summable.mul_left _
  obtain ⟨F, hF_sub⟩ := exists_finset_tsum_sub_sum_lt (fun j ↦ by positivity) hcoeff hε2
  have hF_tail' :
      (C + 1) ^ 2 * (∑' j : ι, if j ∈ F then 0 else ⟪x, v j⟫_ℝ ^ 2) < ε ^ 2 / 2 := by
    have hite : (fun j : ι ↦ (C + 1) ^ 2 * (if j ∈ F then 0 else ⟪x, v j⟫_ℝ ^ 2)) =
        fun j : ι ↦ if j ∈ F then 0 else (C + 1) ^ 2 * ⟪x, v j⟫_ℝ ^ 2 := by
      ext j; split_ifs <;> ring
    rw [← tsum_mul_left, hite, tsum_ite_not_mem_eq F hcoeff]
    exact hF_sub
  have hfin_lim : Tendsto
      (fun L : ℝ ↦ ∑ j ∈ F, ((rhat L (σ j ^ 2) * σ j ^ 2 - 1) * ⟪x, v j⟫_ℝ) ^ 2)
      (𝓝[<] 1) (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _j ∈ F, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum F fun j _ ↦ ?_
    have hterm_lim : Tendsto (fun L ↦ rhat L (σ j ^ 2) * σ j ^ 2 - 1) (𝓝[<] 1) (𝓝 0) := by
      have hmul := (hpoint j).mul_const (σ j ^ 2)
      rw [inv_mul_cancel₀ (pow_ne_zero 2 (h.singularValue_pos j).ne')] at hmul
      simpa using hmul.sub_const 1
    simpa using (hterm_lim.mul_const ⟪x, v j⟫_ℝ).pow 2
  have hIco_mem : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ico_mem_nhdsLT zero_lt_one
  have hfin_ev : ∀ᶠ L in 𝓝[<] 1,
      ∑ j ∈ F, ((rhat L (σ j ^ 2) * σ j ^ 2 - 1) * ⟪x, v j⟫_ℝ) ^ 2 < ε ^ 2 / 2 :=
    (Metric.tendsto_nhds.mp hfin_lim (ε ^ 2 / 2) hε2).mono fun L hL ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hL
      exact hL
  filter_upwards [hIco_mem, hfin_ev] with L hL hF_head
  rw [dite_eq_left hL, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hnorm_sum := h.hasSum_norm_sq_spectralFilterOp_sub (rhat L)
    (h.bddAbove_abs_mul_singularValue (hr L hL)) hx
  have hterm_summable : Summable fun j ↦ ((rhat L (σ j ^ 2) * σ j ^ 2 - 1) * ⟪x, v j⟫_ℝ) ^ 2 :=
    hnorm_sum.summable
  have hterm_tail : Summable fun j ↦
      if j ∈ F then 0 else ((rhat L (σ j ^ 2) * σ j ^ 2 - 1) * ⟪x, v j⟫_ℝ) ^ 2 :=
    summable_ite_not_mem F hterm_summable
  have hsplit_sum :
      ‖spectralFilterOp h (rhat L)
          (h.bddAbove_abs_mul_singularValue (hr L hL)) (Atilde x) - x‖ ^ 2 =
        (∑ j ∈ F, ((rhat L (σ j ^ 2) * σ j ^ 2 - 1) * ⟪x, v j⟫_ℝ) ^ 2) +
          ∑' j : ι, if j ∈ F then 0 else ((rhat L (σ j ^ 2) * σ j ^ 2 - 1) * ⟪x, v j⟫_ℝ) ^ 2 := by
    have hrem := tsum_ite_not_mem_eq F hterm_summable
    rw [hnorm_sum.tsum_eq] at hrem
    linarith
  have htail_le :
      (∑' j : ι, if j ∈ F then 0 else ((rhat L (σ j ^ 2) * σ j ^ 2 - 1) * ⟪x, v j⟫_ℝ) ^ 2) ≤
        (C + 1) ^ 2 * (∑' j : ι, if j ∈ F then 0 else ⟪x, v j⟫_ℝ ^ 2) := by
    have hite : (fun j : ι ↦ (C + 1) ^ 2 * (if j ∈ F then 0 else ⟪x, v j⟫_ℝ ^ 2)) =
        fun j : ι ↦ if j ∈ F then 0 else (C + 1) ^ 2 * ⟪x, v j⟫_ℝ ^ 2 := by
      ext j; split_ifs <;> ring
    rw [← tsum_mul_left, hite]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) hterm_tail
      (summable_ite_not_mem F (hx_summable.mul_left _))
    by_cases hj : j ∈ F
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      have hmul_abs : |rhat L (σ j ^ 2) * σ j ^ 2 - 1| ≤ C + 1 := by
        calc
          |rhat L (σ j ^ 2) * σ j ^ 2 - 1| ≤ |rhat L (σ j ^ 2) * σ j ^ 2| + |1| :=
            abs_sub _ _
          _ = σ j ^ 2 * |rhat L (σ j ^ 2)| + 1 := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (σ j)), abs_one, mul_comm]
          _ ≤ C + 1 := add_le_add_left (hfilt L hL j) 1
      have hmul_sq : (rhat L (σ j ^ 2) * σ j ^ 2 - 1) ^ 2 ≤ (C + 1) ^ 2 := by
        rw [← sq_abs (rhat L (σ j ^ 2) * σ j ^ 2 - 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hmul_abs 2
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hmul_sq (sq_nonneg _)
  have hsq_lt :
      ‖spectralFilterOp h (rhat L)
          (h.bddAbove_abs_mul_singularValue (hr L hL)) (Atilde x) - x‖ ^ 2 <
        ε ^ 2 := by
    rw [hsplit_sum]
    linarith
  have habs_lt :
      |‖spectralFilterOp h (rhat L) (h.bddAbove_abs_mul_singularValue (hr L hL)) (Atilde x) - x‖| <
        |ε| :=
    sq_lt_sq.mp hsq_lt
  simpa only [abs_of_nonneg (norm_nonneg _), abs_of_pos hε] using habs_lt

/-- **Spectral Filter Regularization Convergence with Bias**:
if `rhat_L(σ_j^2) → σ_j⁻²` pointwise, `σ_j^2 * |rhat_L(σ_j^2)| ≤ C` uniformly for `L ∈ [0, 1)`,
`‖b L‖ → 0` as `L → 1⁻`, `x ∈ (ker Atilde)ᗮ`, `‖y^δ - Atilde x‖ ≤ δ`, `L(δ) ∈ [0, 1)` with
`L(δ) → 1` and `δ * √(⨆ i, |rhat_{L(δ)}(σ_i^2)|) → 0` as `δ → 0⁺`, then
`b_{L(δ)} + spectralFilterOp ... (y^δ) → x` as `δ → 0⁺`. -/
theorem IsSVD.tendsto_spectralFilterWithBias {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X}
    {σ : ι → ℝ} (h : Atilde.IsSVD u v σ) (rhat : ℝ → ℝ → ℝ) (b : ℝ → X)
    (hr : ∀ L ∈ Set.Ico (0 : ℝ) 1, BddAbove (Set.range fun j ↦ |rhat L (σ j ^ 2)|))
    (hpoint : ∀ j, Tendsto (fun L ↦ rhat L (σ j ^ 2)) (𝓝[<] 1) (𝓝 (σ j ^ 2)⁻¹))
    {C : ℝ} (hC : 0 ≤ C) (hfilt : ∀ L ∈ Set.Ico (0 : ℝ) 1, ∀ j, σ j ^ 2 * |rhat L (σ j ^ 2)| ≤ C)
    (hb : Tendsto (fun L ↦ ‖b L‖) (𝓝[<] 1) (𝓝 0))
    {x : X} (hx : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    {yd : ℝ → Y} (hyd : ∀ δ > 0, ‖yd δ - Atilde x‖ ≤ δ)
    {L : ℝ → ℝ} (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1)
    (hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hL_param : Tendsto (fun δ ↦ δ * Real.sqrt (⨆ i, |rhat (L δ) (σ i ^ 2)|)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun δ ↦ if hδ : 0 < δ then
        spectralFilterWithBias (b (L δ)) h (rhat (L δ))
          (h.bddAbove_abs_mul_singularValue (hr (L δ) (hL_mem δ hδ))) (yd δ)
      else x)
      (𝓝[>] 0) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hL_lt : Tendsto L (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hL_lim, eventually_nhdsWithin_of_forall fun δ hδ ↦ (hL_mem δ hδ).2⟩
  have hbias_lim : Tendsto (fun δ ↦ ‖b (L δ)‖) (𝓝[>] 0) (𝓝 0) := hb.comp hL_lt
  have happrox_lim := (h.tendsto_norm_spectralFilterOp_apply_sub rhat hr hpoint hC hfilt hx).comp
    hL_lt
  have hnoise_lim : Tendsto
      (fun δ ↦ Real.sqrt C * (δ * Real.sqrt (⨆ i, |rhat (L δ) (σ i ^ 2)|))) (𝓝[>] 0) (𝓝 0) := by
    simpa using hL_param.const_mul (Real.sqrt C)
  have hsum_lim : Tendsto
      (fun δ ↦ ‖b (L δ)‖ + Real.sqrt C * (δ * Real.sqrt (⨆ i, |rhat (L δ) (σ i ^ 2)|)) +
        if hL : L δ ∈ Set.Ico (0 : ℝ) 1 then
          ‖spectralFilterOp h (rhat (L δ))
            (h.bddAbove_abs_mul_singularValue (hr (L δ) hL)) (Atilde x) - x‖
        else 0)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hbias_lim.add hnoise_lim).add happrox_lim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_lim
  refine eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_
  have hLδ := hL_mem δ hδ
  rw [dite_eq_left hδ, dite_eq_left hLδ]
  exact h.norm_spectralFilterWithBias_sub_le (b (L δ)) (rhat (L δ))
    (h.bddAbove_abs_mul_singularValue (hr (L δ) hLδ)) (hr (L δ) hLδ) hC (hfilt (L δ) hLδ) x
    (hyd δ hδ)

/-- **Piecewise-Continuous Spectral Filter Regularization with Bias**: specialization of
`IsSVD.tendsto_spectralFilterWithBias` when `rhat L` is piecewise continuous on `[0, ‖Atilde‖ ^ 2]`
for every `L ∈ [0, 1)`. -/
theorem IsSVD.tendsto_spectralFilterWithBias_of_piecewiseContinuous
    {Atilde : X →L[ℝ] Y} {u : ι → Y} {v : ι → X} {σ : ι → ℝ} (h : Atilde.IsSVD u v σ)
    (rhat : ℝ → ℝ → ℝ) (b : ℝ → X)
    (hpc : ∀ L ∈ Set.Ico (0 : ℝ) 1, Real.IsPiecewiseContinuousOn 0 (‖Atilde‖ ^ 2) (rhat L))
    (hpoint : ∀ j, Tendsto (fun L ↦ rhat L (σ j ^ 2)) (𝓝[<] 1) (𝓝 (σ j ^ 2)⁻¹))
    {C : ℝ} (hC : 0 ≤ C) (hfilt : ∀ L ∈ Set.Ico (0 : ℝ) 1, ∀ j, σ j ^ 2 * |rhat L (σ j ^ 2)| ≤ C)
    (hb : Tendsto (fun L ↦ ‖b L‖) (𝓝[<] 1) (𝓝 0))
    {x : X} (hx : x ∈ (LinearMap.ker (Atilde : X →ₗ[ℝ] Y))ᗮ)
    {yd : ℝ → Y} (hyd : ∀ δ > 0, ‖yd δ - Atilde x‖ ≤ δ)
    {L : ℝ → ℝ} (hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1)
    (hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1))
    (hL_param : Tendsto (fun δ ↦ δ * Real.sqrt (⨆ i, |rhat (L δ) (σ i ^ 2)|)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto
      (fun δ ↦ if hδ : 0 < δ then
        spectralFilterWithBias (b (L δ)) h (rhat (L δ))
          (h.bddAbove_abs_mul_singularValue
            (h.isPiecewiseContinuousOn_bddAbove_abs (hpc (L δ) (hL_mem δ hδ)))) (yd δ)
      else x)
      (𝓝[>] 0) (𝓝 x) :=
  h.tendsto_spectralFilterWithBias rhat b
    (fun L hL ↦ h.isPiecewiseContinuousOn_bddAbove_abs (hpc L hL))
    hpoint hC hfilt hb hx hyd hL_mem hL_lim hL_param

end SpectralFilter

/-! ### 5. Nontrivial `lp 2` Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Standard Tikhonov spectral filter `s ↦ (1 - L + s)⁻¹` parametrized by `L ∈ [0, 1)`. -/
noncomputable def tikhonovFilter (L s : ℝ) : ℝ := (1 - L + s)⁻¹

/-- Definitional formula for `ContinuousLinearMap.tikhonovFilter`. -/
theorem tikhonovFilter_def (L s : ℝ) : tikhonovFilter L s = (1 - L + s)⁻¹ := rfl

/-- The Tikhonov filter `tikhonovFilter L` is piecewise continuous on `[0, ‖harmonicSvdOp‖ ^ 2]`
for every `L ∈ [0, 1)`. -/
theorem tikhonovFilter_isPiecewiseContinuousOn (L : ℝ) (hL : L ∈ Set.Ico (0 : ℝ) 1) :
    Real.IsPiecewiseContinuousOn 0 (‖harmonicSvdOp‖ ^ 2) (tikhonovFilter L) := by
  refine Real.IsPiecewiseContinuousOn.of_continuousOn ?_
  refine continuousOn_inv₀.comp (continuousOn_const.add continuousOn_id) fun s hs ↦ ?_
  exact (add_pos_of_pos_of_nonneg (sub_pos.mpr hL.2) hs.1).ne'

/-- For every `L ∈ [0, 1)`, `j ↦ |tikhonovFilter L ((j + 1)⁻¹ ^ 2)|` is bounded above. -/
theorem tikhonovFilter_bddAbove (L : ℝ) (hL : L ∈ Set.Ico (0 : ℝ) 1) :
    BddAbove (Set.range fun j : ℕ ↦ |tikhonovFilter L (((j : ℝ) + 1)⁻¹ ^ 2)|) :=
  isSVD_harmonicSvdOp.isPiecewiseContinuousOn_bddAbove_abs
    (tikhonovFilter_isPiecewiseContinuousOn L hL)

/-- Concrete positive infinite-dimensional witness: Tikhonov spectral filter reconstruction on
`lp (fun _ : ℕ ↦ ℝ) 2` for `harmonicSvdOp` with `L(δ) = max 0 (1 - δ)` converges for every
ground truth `x` and noisy observation `‖y^δ - harmonicSvdOp x‖ ≤ δ`. -/
theorem tendsto_tikhonovFilter_harmonicSvdOp (x : lp (fun _ : ℕ ↦ ℝ) 2)
    (yd : ℝ → lp (fun _ : ℕ ↦ ℝ) 2) (hyd : ∀ δ > 0, ‖yd δ - harmonicSvdOp x‖ ≤ δ) :
    let L : ℝ → ℝ := fun δ ↦ max 0 (1 - δ)
    Tendsto
      (fun δ ↦ if hδ : 0 < δ then
        spectralFilterWithBias 0 isSVD_harmonicSvdOp (tikhonovFilter (L δ))
          (isSVD_harmonicSvdOp.bddAbove_abs_mul_singularValue
            (tikhonovFilter_bddAbove (L δ) ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩))
          (yd δ)
      else x)
      (𝓝[>] 0) (𝓝 x) := by
  intro L
  have hL_mem : ∀ δ > 0, L δ ∈ Set.Ico (0 : ℝ) 1 := fun δ hδ ↦
    ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩
  have hpoint : ∀ j : ℕ,
      Tendsto (fun L ↦ tikhonovFilter L (((j : ℝ) + 1)⁻¹ ^ 2))
        (𝓝[<] 1) (𝓝 ((((j : ℝ) + 1)⁻¹ ^ 2)⁻¹)) := by
    intro j
    have hcont : Continuous fun L : ℝ ↦ 1 - L + ((j : ℝ) + 1)⁻¹ ^ 2 :=
      (continuous_const.sub continuous_id).add continuous_const
    have hne : 1 - (1 : ℝ) + ((j : ℝ) + 1)⁻¹ ^ 2 ≠ 0 := by
      have hj : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ ^ 2 := by positivity
      linarith
    have hlim : Tendsto (fun L : ℝ ↦ (1 - L + ((j : ℝ) + 1)⁻¹ ^ 2)⁻¹)
        (𝓝[<] 1) (𝓝 (1 - 1 + ((j : ℝ) + 1)⁻¹ ^ 2)⁻¹) :=
      ((hcont.tendsto 1).mono_left nhdsWithin_le_nhds).inv₀ hne
    rw [sub_self, zero_add] at hlim
    exact hlim
  have hfilt : ∀ L ∈ Set.Ico (0 : ℝ) 1, ∀ j : ℕ,
      ((j : ℝ) + 1)⁻¹ ^ 2 * |tikhonovFilter L (((j : ℝ) + 1)⁻¹ ^ 2)| ≤ (1 : ℝ) := by
    intro M hM j
    have hσ : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ ^ 2 := by positivity
    have hden : 0 < 1 - M + ((j : ℝ) + 1)⁻¹ ^ 2 := add_pos (sub_pos.mpr hM.2) hσ
    dsimp only [tikhonovFilter]
    rw [abs_of_pos (inv_pos.mpr hden), ← div_eq_mul_inv, div_le_one hden]
    linarith [sub_pos.mpr hM.2]
  have hb : Tendsto (fun _ : ℝ ↦ ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖) (𝓝[<] 1) (𝓝 0) := by
    simp
  have hx : x ∈ (LinearMap.ker (harmonicSvdOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
      lp (fun _ : ℕ ↦ ℝ) 2))ᗮ := by
    have hker : LinearMap.ker (harmonicSvdOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
        lp (fun _ : ℕ ↦ ℝ) 2) = ⊥ := by
      rw [← isSVD_harmonicSvdOp.orthogonal_span_right,
        Submodule.topologicalClosure_eq_top_iff.mp HilbertBasis.stdL2Basis.dense_span]
    rw [hker, Submodule.bot_orthogonal_eq_top]
    trivial
  have hL_lim : Tendsto L (𝓝[>] 0) (𝓝 1) := by
    have hlim : Tendsto (fun δ : ℝ ↦ max 0 (1 - δ)) (𝓝[>] 0) (𝓝 (max 0 (1 - 0))) :=
      (continuous_const.max (continuous_const.sub continuous_id)).continuousWithinAt.tendsto
    simpa using hlim
  have hL_param : Tendsto
      (fun δ ↦ δ * Real.sqrt (⨆ i : ℕ, |tikhonovFilter (L δ) (((i : ℝ) + 1)⁻¹ ^ 2)|))
      (𝓝[>] 0) (𝓝 0) := by
    have hzero : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
    have hsqrt_ev : Tendsto (fun δ : ℝ ↦ Real.sqrt δ) (𝓝[>] 0) (𝓝 0) :=
      hzero.comp (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦
        mul_nonneg hδ.le (Real.sqrt_nonneg _)) ?_ hsqrt_ev
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    have hLδ : L δ = 1 - δ := max_eq_right (by linarith [hδ.2])
    have hsup : (⨆ i : ℕ, |tikhonovFilter (L δ) (((i : ℝ) + 1)⁻¹ ^ 2)|) ≤ δ⁻¹ := by
      refine ciSup_le fun i ↦ ?_
      have hσ : (0 : ℝ) < ((i : ℝ) + 1)⁻¹ ^ 2 := by positivity
      have hden : δ ≤ 1 - L δ + ((i : ℝ) + 1)⁻¹ ^ 2 := by rw [hLδ]; linarith
      dsimp only [tikhonovFilter]
      rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hδ.1 hden))]
      exact inv_anti₀ hδ.1 hden
    calc
      δ * Real.sqrt (⨆ i : ℕ, |tikhonovFilter (L δ) (((i : ℝ) + 1)⁻¹ ^ 2)|) ≤
          δ * Real.sqrt δ⁻¹ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsup) hδ.1.le
      _ = Real.sqrt (δ ^ 2) * Real.sqrt δ⁻¹ := by rw [Real.sqrt_sq hδ.1.le]
      _ = Real.sqrt (δ ^ 2 * δ⁻¹) := (Real.sqrt_mul (sq_nonneg δ) _).symm
      _ = Real.sqrt δ := by rw [sq, mul_assoc, mul_inv_cancel₀ hδ.1.ne', mul_one]
  exact isSVD_harmonicSvdOp.tendsto_spectralFilterWithBias_of_piecewiseContinuous
    tikhonovFilter (fun _ ↦ 0)
    (fun M hM ↦ tikhonovFilter_isPiecewiseContinuousOn M hM) hpoint zero_le_one hfilt hb hx hyd
    hL_mem hL_lim hL_param

/-- **Sharpness Counterexample**: with `L(δ) = max 0 (1 - δ^2)` on `harmonicSvdOp` (violating
`δ * √(⨆ i, |rhat_{L(δ)}(σ_i^2)|) → 0`), there exist noisy observations `y^δ` with `‖y^δ - 0‖ ≤ δ`
at `x† = 0` for which Tikhonov spectral filtering fails to converge to `0` (`‖T_{L(δ)}(y^δ)‖ = 1/2`
along `δ_n = (n + 2)⁻¹`). -/
theorem not_tendsto_tikhonovFilter_harmonicSvdOp_of_bad_param :
    let L : ℝ → ℝ := fun δ ↦ max 0 (1 - δ ^ 2)
    ∃ yd : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
      (∀ δ > 0, ‖yd δ - harmonicSvdOp 0‖ ≤ δ) ∧
      ¬ Tendsto
        (fun δ ↦ if hδ : 0 < δ then
          spectralFilterWithBias 0 isSVD_harmonicSvdOp (tikhonovFilter (L δ))
            (isSVD_harmonicSvdOp.bddAbove_abs_mul_singularValue
              (tikhonovFilter_bddAbove (L δ) ⟨le_max_left _ _,
                max_lt zero_lt_one (sub_lt_self 1 (sq_pos_of_pos hδ))⟩))
            (yd δ)
        else 0)
        (𝓝[>] 0) (𝓝 0) := by
  intro L
  classical
  let idx : ℝ → ℕ := fun δ ↦ Nat.floor (1 / δ) - 1
  let yd : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun δ ↦ δ • HilbertBasis.stdL2Basis (idx δ)
  refine ⟨yd, fun δ hδ ↦ ?_, ?_⟩
  · simp only [yd, map_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hδ,
      HilbertBasis.stdL2Basis.orthonormal.norm_eq_one, mul_one, le_rfl]
  · intro htend
    have hnorm := htend.norm
    rw [norm_zero, Metric.tendsto_nhdsWithin_nhds] at hnorm
    obtain ⟨r, hr_pos, hr⟩ := hnorm (1 / 4 : ℝ) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr_pos
    let k : ℕ := n + 2
    let δ : ℝ := ((k : ℝ) + 1)⁻¹
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hδ_pos : 0 < δ := inv_pos.mpr hk_pos
    have hδ_lt_one : δ < 1 := by
      dsimp only [δ]
      rw [inv_lt_one_iff₀]
      right
      have hk1 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    have hδ_mem : δ ∈ Set.Ioi (0 : ℝ) := hδ_pos
    have hδ_dist : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      have hle : δ ≤ 1 / ((n : ℝ) + 1) := by
        dsimp only [δ, k]
        rw [one_div]
        gcongr
        norm_num
      exact hle.trans_lt hn
    have hlt := hr hδ_mem hδ_dist
    rw [dite_eq_left hδ_pos] at hlt
    have hLδ : L δ = 1 - δ ^ 2 := by
      apply max_eq_right
      have hsq : δ ^ 2 ≤ 1 := by nlinarith
      linarith
    have hidx : idx δ = k := by
      dsimp only [idx, δ]
      rw [one_div, inv_inv]
      have hfl : Nat.floor ((k : ℝ) + 1) = k + 1 := by exact_mod_cast Nat.floor_natCast (k + 1)
      rw [hfl, Nat.add_sub_cancel]
    have hval :
        spectralFilterWithBias 0 isSVD_harmonicSvdOp (tikhonovFilter (L δ))
          (isSVD_harmonicSvdOp.bddAbove_abs_mul_singularValue
            (tikhonovFilter_bddAbove (L δ) ⟨le_max_left _ _,
              max_lt zero_lt_one (sub_lt_self 1 (sq_pos_of_pos hδ_pos))⟩))
          (yd δ) =
        (1 / 2 : ℝ) • HilbertBasis.stdL2Basis k := by
      rw [spectralFilterWithBias_apply, zero_add, spectralFilterOp_def,
        show yd δ = δ • HilbertBasis.stdL2Basis k from by simp [yd, hidx],
        map_smul, spectralDiagOp_apply_orthonormal, smul_smul]
      congr 1
      dsimp only [tikhonovFilter]
      have hσk : ((k : ℝ) + 1)⁻¹ = δ := rfl
      rw [hLδ, hσk]
      have hden_ne : (2 * δ ^ 2 : ℝ) ≠ 0 := by positivity
      calc
        δ * ((1 - (1 - δ ^ 2) + δ ^ 2)⁻¹ * δ) = (2 * δ ^ 2)⁻¹ * δ ^ 2 := by ring
        _ = 1 / 2 := by field_simp [hden_ne]
    rw [hval, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
      Real.norm_eq_abs, HilbertBasis.stdL2Basis.orthonormal.norm_eq_one k, mul_one] at hlt
    norm_num at hlt

end Witnesses

end ContinuousLinearMap
