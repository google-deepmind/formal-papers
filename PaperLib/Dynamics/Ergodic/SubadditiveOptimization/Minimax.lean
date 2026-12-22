module

public import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Minimax Principles and Maximizing Faces for Subadditive Sequences

Builds on `PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic` to establish:

1. **Cesàro Pushforwards & Cao–Feng–Huang Lemma 2.3**: `Dynamics.cesaroPushforward` and
   `Dynamics.mem_invariantProbMeasures_and_limsup_le_subadditiveLimit`.
2. **Restricted Minimax Identity**: `Dynamics.nonempty_uscMaximizingMeasuresOn`,
   `Dynamics.isCompact_uscMaximizingMeasuresOn`, `Dynamics.maxErgodicAvgOn_eq_iInf_sSup`,
   `Dynamics.tendsto_div_sSup_uscIntegral_maxErgodicAvgOn`, and
   `Dynamics.mem_maximizingMeasuresOn_of_mapClusterPt`.
3. **Maximizing Faces and Ergodic Extremes (Morris Proposition A.5)**: compactness,
   nonemptiness, convexity, `Dynamics.extremePoints_maximizingMeasures_eq_inter_ergodic`, and
   `Dynamics.nonempty_ergodicProbMeasures_inter_maximizingMeasures`.

## Main declarations

* `Dynamics.cesaroPushforward`, `Dynamics.cesaroPushforward_of_mem_invariantProbMeasures`,
  `Dynamics.integral_cesaroPushforward`,
  `Dynamics.mem_invariantProbMeasures_and_limsup_le_subadditiveLimit`.
* `Dynamics.nonempty_uscMaximizingMeasuresOn`, `Dynamics.isCompact_uscMaximizingMeasuresOn`,
  `Dynamics.maxErgodicAvgOn_eq_iInf_sSup`, `Dynamics.tendsto_div_sSup_uscIntegral_maxErgodicAvgOn`,
  `Dynamics.mem_maximizingMeasuresOn_of_mapClusterPt`.
* `Dynamics.isCompact_maximizingMeasuresOn`, `Dynamics.nonempty_maximizingMeasuresOn`,
  `Dynamics.isCompact_maximizingMeasures`, `Dynamics.nonempty_maximizingMeasures`,
  `Dynamics.convex_toMeasure_image_maximizingMeasures`,
  `Dynamics.convex_toWeakDualBCF_image_maximizingMeasures`,
  `Dynamics.extremePoints_maximizingMeasures_eq_inter_ergodic`,
  `Dynamics.nonempty_ergodicProbMeasures_inter_maximizingMeasures`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Dynamics

section MinimaxAndFaces

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Finite-horizon Cesàro pushforward `(1 / n) ∑_{i=0}^{n-1} T_*^i ν` as a `ProbabilityMeasure X`
(returning `ν` at `n = 0`). -/
noncomputable def cesaroPushforward (T : X → X) (hT : Measurable T) (ν : ProbabilityMeasure X)
    (n : ℕ) : ProbabilityMeasure X :=
  if hn : n = 0 then ν
  else ⟨(n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, (ν : Measure X).map T^[i], ⟨by
    simp only [FunLike.coe_smul, Pi.smul_apply, sum_apply, smul_eq_mul]
    have hsum : ∑ i ∈ Finset.range n, ((ν : Measure X).map T^[i]) Set.univ = (n : ℝ≥0∞) := by
      have hterm : ∀ i ∈ Finset.range n,
          ((ν : Measure X).map T^[i]) Set.univ = 1 := fun i _ ↦ by
        rw [Measure.map_apply (hT.iterate i) MeasurableSet.univ, Set.preimage_univ, measure_univ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n)]⟩⟩

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
lemma cesaroPushforward_def (T : X → X) (hT : Measurable T) (ν : ProbabilityMeasure X)
    (n : ℕ) :
    cesaroPushforward T hT ν n = if hn : n = 0 then ν
      else ⟨(n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, (ν : Measure X).map T^[i], ⟨by
        simp only [FunLike.coe_smul, Pi.smul_apply, sum_apply, smul_eq_mul]
        have hsum : ∑ i ∈ Finset.range n, ((ν : Measure X).map T^[i]) Set.univ =
            (n : ℝ≥0∞) := by
          have hterm : ∀ i ∈ Finset.range n,
              ((ν : Measure X).map T^[i]) Set.univ = 1 := fun i _ ↦ by
            rw [Measure.map_apply (hT.iterate i) MeasurableSet.univ, Set.preimage_univ,
              measure_univ]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one]
        rw [hsum, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn)
          (ENNReal.natCast_ne_top n)]⟩⟩ :=
  rfl

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
@[simp]
lemma toMeasure_cesaroPushforward {T : X → X} (hT : Measurable T) (ν : ProbabilityMeasure X)
    {n : ℕ} (hn : 1 ≤ n) :
    (cesaroPushforward T hT ν n : Measure X) =
      (n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, (ν : Measure X).map T^[i] := by
  simp [cesaroPushforward_def, Nat.ne_of_gt hn]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- For an invariant probability measure `ν`, `cesaroPushforward` equals `ν` for all `n`. -/
theorem cesaroPushforward_of_mem_invariantProbMeasures {T : X → X} {ν : ProbabilityMeasure X}
    (hν : ν ∈ invariantProbMeasures T) (n : ℕ) :
    cesaroPushforward T hν.measurable ν n = ν := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [cesaroPushforward]
  · apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_cesaroPushforward hν.measurable ν (Nat.pos_of_ne_zero hn0)]
    have hterm : ∀ i ∈ Finset.range n, (ν : Measure X).map T^[i] = (ν : Measure X) :=
      fun i _ ↦ (hν.iterate i).map_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
    ext s _
    rw [smul_apply, smul_apply, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn0) (ENNReal.natCast_ne_top n), one_mul]

/-- Bochner integral against `Dynamics.cesaroPushforward` for `n ≥ 1`. -/
theorem integral_cesaroPushforward {T : X → X} (hT : Measurable T) (ν : ProbabilityMeasure X)
    {n : ℕ} (hn : 1 ≤ n) (g : C(X, ℝ)) :
    ∫ x, g x ∂(cesaroPushforward T hT ν n : Measure X) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ x, g (T^[i] x) ∂(ν : Measure X) := by
  rw [toMeasure_cesaroPushforward hT ν hn, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  have hint : ∀ i ∈ Finset.range n, Integrable g ((ν : Measure X).map T^[i]) := fun i _ ↦ by
    have : IsProbabilityMeasure ((ν : Measure X).map T^[i]) :=
      ⟨by rw [Measure.map_apply (hT.iterate i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    exact MeasureTheory.integrable_continuousMap g
  rw [integral_finsetSum_measure hint]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_map (hT.iterate i).aemeasurable g.continuous.aestronglyMeasurable

private lemma ereal_nsmul_eq_coe_mul {k : ℕ} (hk : 1 ≤ k) (y : EReal) :
    k • y = ((k : ℕ) : EReal) * y := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [succ_nsmul, ih]
    induction y with
    | bot =>
      change ((m : ℝ) : EReal) * ⊥ + ⊥ = (((m + 1 : ℕ) : ℝ) : EReal) * ⊥
      rw [EReal.coe_mul_bot_of_pos (Nat.cast_pos.mpr hm),
        EReal.coe_mul_bot_of_pos (Nat.cast_pos.mpr (by omega)), EReal.bot_add]
    | top =>
      change ((m : ℝ) : EReal) * ⊤ + ⊤ = (((m + 1 : ℕ) : ℝ) : EReal) * ⊤
      rw [EReal.coe_mul_top_of_pos (Nat.cast_pos.mpr hm),
        EReal.coe_mul_top_of_pos (Nat.cast_pos.mpr (by omega)), EReal.top_add_top]
    | coe r =>
      change ((m : ℝ) : EReal) * (r : EReal) + (r : EReal) =
        (((m + 1 : ℕ) : ℝ) : EReal) * (r : EReal)
      rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      push_cast; ring

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma cfh_pointwise_sum_le {T : X → X} {f : ℕ → X → EReal} (hf : IsSubadditiveSeq T f)
    {k : ℕ} (hk : 1 ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j, 1 ≤ j → j ≤ k → ∀ x, f j x ≤ (M : EReal)) :
    ∀ {n : ℕ}, 2 * k ≤ n → ∀ x : X,
      ((k : ℕ) : EReal) * f n x ≤
        (∑ i ∈ Finset.range (n - k + 1), f k (T^[i] x)) + ((2 * (k : ℝ) * M : ℝ) : EReal) := by
  intro n hn x
  have hsingle : ∀ j ∈ Finset.range k,
      f n x ≤ (∑ p ∈ Finset.range ((n - j) / k), f k (T^[j + p * k] x)) +
        ((2 * M : ℝ) : EReal) := by
    intro j hj
    rw [Finset.mem_range] at hj
    set q := (n - j) / k
    set r := (n - j) % k
    have hq : 1 ≤ q := Nat.div_pos (by omega) hk
    have hr : r < k := Nat.mod_lt (n - j) hk
    have hqr : q * k + r = n - j := Nat.div_add_mod' (n - j) k
    have hjqk : ∀ m, 1 ≤ m → ∀ y,
        f (j + m * k) y ≤ (∑ p ∈ Finset.range m, f k (T^[j + p * k] y)) +
          (if j = 0 then 0 else f j y) := by
      intro m hm y
      induction m, hm using Nat.le_induction with
      | base =>
        rw [one_mul, Finset.range_one, Finset.sum_singleton, zero_mul, add_zero]
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceIte]
          rw [add_comm]
          exact hf k j hk (Nat.pos_of_ne_zero hj0) y
      | succ m hm ih =>
        have hm' : 1 ≤ j + m * k := by
          by_cases hj0 : j = 0
          · rw [hj0, zero_add]; exact Nat.mul_pos hm hk
          · exact le_add_right (Nat.pos_of_ne_zero hj0)
        calc f (j + (m + 1) * k) y = f (k + (j + m * k)) y := by congr 1; ring
          _ ≤ f k (T^[j + m * k] y) + f (j + m * k) y := hf k (j + m * k) hk hm' y
          _ ≤ f k (T^[j + m * k] y) +
              ((∑ p ∈ Finset.range m, f k (T^[j + p * k] y)) +
                (if j = 0 then 0 else f j y)) := add_le_add le_rfl ih
          _ = (∑ p ∈ Finset.range (m + 1), f k (T^[j + p * k] y)) +
              (if j = 0 then 0 else f j y) := by
            rw [Finset.sum_range_succ]; ac_rfl
    have hpart1 : f (j + q * k) x ≤ (∑ p ∈ Finset.range q, f k (T^[j + p * k] x)) +
        (M : EReal) := by
      refine (hjqk q hq x).trans (add_le_add le_rfl ?_)
      by_cases hj0 : j = 0
      · simp [hj0, EReal.coe_nonneg.mpr hM]
      · simp only [hj0, ↓reduceIte]; exact hbd j (Nat.pos_of_ne_zero hj0) hj.le x
    by_cases hr0 : r = 0
    · have hn_eq : j + q * k = n := by omega
      rw [← hn_eq]
      calc f (j + q * k) x ≤ (∑ p ∈ Finset.range q, f k (T^[j + p * k] x)) + (M : EReal) := hpart1
        _ ≤ (∑ p ∈ Finset.range q, f k (T^[j + p * k] x)) + ((2 * M : ℝ) : EReal) :=
          add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith))
    · have hn_eq : r + (j + q * k) = n := by omega
      rw [← hn_eq]
      calc f (r + (j + q * k)) x
          ≤ f r (T^[j + q * k] x) + f (j + q * k) x :=
            hf r (j + q * k) (Nat.pos_of_ne_zero hr0) (by omega) x
        _ ≤ (M : EReal) + ((∑ p ∈ Finset.range q, f k (T^[j + p * k] x)) + (M : EReal)) :=
            add_le_add (hbd r (Nat.pos_of_ne_zero hr0) hr.le _) hpart1
        _ = (∑ p ∈ Finset.range q, f k (T^[j + p * k] x)) + ((2 * M : ℝ) : EReal) := by
            rw [show ((2 * M : ℝ) : EReal) = (M : EReal) + (M : EReal) by norm_cast; ring]
            ac_rfl
  have hsum_j := Finset.sum_le_sum hsingle
  rw [Finset.sum_const, Finset.card_range, ereal_nsmul_eq_coe_mul hk, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, ereal_nsmul_eq_coe_mul hk] at hsum_j
  have hconst : ((k : ℕ) : EReal) * ((2 * M : ℝ) : EReal) = ((2 * (k : ℝ) * M : ℝ) : EReal) := by
    change (((k : ℕ) : ℝ) : EReal) * ((2 * M : ℝ) : EReal) = ((2 * (k : ℝ) * M : ℝ) : EReal)
    rw [← EReal.coe_mul]
    congr 1; ring
  have hbij : ∑ j ∈ Finset.range k, ∑ p ∈ Finset.range ((n - j) / k), f k (T^[j + p * k] x) =
      ∑ i ∈ Finset.range (n - k + 1), f k (T^[i] x) := by
    trans (∑ a ∈ (Finset.range k).sigma (fun j ↦ Finset.range ((n - j) / k)),
        f k (T^[a.1 + a.2 * k] x))
    · rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun a _ ↦ a.1 + a.2 * k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ⟨j, p⟩ ha
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at ha
      rw [Finset.mem_range]
      have h1 : (p + 1) * k ≤ n - j := by
        calc (p + 1) * k ≤ ((n - j) / k) * k := Nat.mul_le_mul_right k ha.2
          _ ≤ n - j := Nat.div_mul_le_self (n - j) k
      have h2 : p * k + k ≤ n - j := by linarith [add_mul p 1 k]
      have hjn : j ≤ n := by omega
      have h3 : j + (p * k + k) ≤ n := by linarith [Nat.sub_add_cancel hjn]
      dsimp only
      omega
    · intro ⟨j₁, p₁⟩ ha₁ ⟨j₂, p₂⟩ ha₂ heq
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at ha₁ ha₂
      have hj : j₁ = j₂ := by
        have h1 := congrArg (· % k) heq
        simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha₁.1,
          Nat.mod_eq_of_lt ha₂.1] using h1
      subst hj
      have hpk : p₁ * k = p₂ * k := by dsimp only at heq; omega
      have hp : p₁ = p₂ := Nat.eq_of_mul_eq_mul_right hk hpk
      simp [hp]
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨⟨i % k, i / k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt i hk),
        Finset.mem_range.mpr ?_⟩, ?_⟩
      · rw [Nat.lt_div_iff_mul_lt hk]
        dsimp only
        have hdm := Nat.div_add_mod' i k
        have hlt : i + k ≤ n := by omega
        omega
      · dsimp only
        have hdm := Nat.mod_add_div' i k
        simpa [mul_comm] using hdm
  rw [hbij, hconst] at hsum_j
  exact hsum_j

/-- **Cao–Feng–Huang Lemma 2.3**: if `ν : ℕ → ProbabilityMeasure X` and `f : ℕ → X → EReal` is a
subadditive sequence of upper semicontinuous functions with values in `ℝ ∪ {-∞}`, and a
subsequence of Cesàro pushforwards `cesaroPushforward T hT.measurable (ν (φ i)) (φ i)` converges
weakly to `μ_lim`, then `μ_lim ∈ invariantProbMeasures T` and
`limsup_{i→∞} (φ i)⁻¹ * uscIntegral (ν (φ i)) (f (φ i)) ≤ subadditiveLimit μ_lim f`. -/
theorem mem_invariantProbMeasures_and_limsup_le_subadditiveLimit {T : X → X} (hT : Continuous T)
    (ν : ℕ → ProbabilityMeasure X) {f : ℕ → X → EReal} (hf_sub : IsSubadditiveSeq T f)
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ_lim : ProbabilityMeasure X}
    (hμ_tend : Tendsto (fun i ↦ cesaroPushforward T hT.measurable (ν (φ i)) (φ i))
      atTop (𝓝 μ_lim)) :
    μ_lim ∈ invariantProbMeasures T ∧
      Filter.limsup (fun i ↦ ((φ i : ℝ) : EReal)⁻¹ * uscIntegral (ν (φ i)) (f (φ i))) atTop ≤
        subadditiveLimit μ_lim f := by
  have hinv : μ_lim ∈ invariantProbMeasures T := by
    rw [mem_invariantProbMeasures_iff_forall_integral_eq hT]
    intro g
    have ht1 : Tendsto (fun i ↦ ∫ x, g (T x) ∂(cesaroPushforward T hT.measurable (ν (φ i)) (φ i) :
        Measure X)) atTop (𝓝 (∫ x, g (T x) ∂(μ_lim : Measure X))) := by
      let gT : X →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ g (T x), g.continuous.comp hT⟩
      exact (ProbabilityMeasure.continuous_integral gT).tendsto μ_lim |>.comp hμ_tend
    have ht2 : Tendsto (fun i ↦ ∫ x, g x ∂(cesaroPushforward T hT.measurable (ν (φ i)) (φ i) :
        Measure X)) atTop (𝓝 (∫ x, g x ∂(μ_lim : Measure X))) :=
      (ProbabilityMeasure.continuous_integral g).tendsto μ_lim |>.comp hμ_tend
    have hdiff : Tendsto (fun i ↦
        ∫ x, g (T x) ∂(cesaroPushforward T hT.measurable (ν (φ i)) (φ i) : Measure X) -
        ∫ x, g x ∂(cesaroPushforward T hT.measurable (ν (φ i)) (φ i) : Measure X))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using (tendsto_const_nhds (x := (2 * ‖g‖ : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp hφ))
      refine (hφ.eventually_ge_atTop 1).mono fun i hi ↦ ?_
      rw [Real.norm_eq_abs]
      have h1 := integral_cesaroPushforward hT.measurable (ν (φ i)) hi
        (⟨fun x ↦ g (T x), g.continuous.comp hT⟩ : C(X, ℝ))
      have h2 := integral_cesaroPushforward hT.measurable (ν (φ i)) hi g.toContinuousMap
      dsimp only [ContinuousMap.coe_mk, BoundedContinuousFunction.coe_toContinuousMap] at h1 h2
      rw [h1, h2, ← mul_sub]
      have htel : ∑ j ∈ Finset.range (φ i), ∫ x, g (T (T^[j] x)) ∂(ν (φ i) : Measure X) -
          ∑ j ∈ Finset.range (φ i), ∫ x, g (T^[j] x) ∂(ν (φ i) : Measure X) =
          ∫ x, g (T^[φ i] x) ∂(ν (φ i) : Measure X) - ∫ x, g x ∂(ν (φ i) : Measure X) := by
        simp_rw [← Function.iterate_succ_apply' T, Nat.succ_eq_add_one]
        rw [← Finset.sum_sub_distrib,
          Finset.sum_range_sub (fun j ↦ ∫ x, g (T^[j] x) ∂(ν (φ i) : Measure X))]
        simp
      rw [htel, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hbd1 : |∫ x, g (T^[φ i] x) ∂(ν (φ i) : Measure X)| ≤ ‖g‖ := by
        simpa [Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const
          (ae_of_all (ν (φ i) : Measure X) fun x ↦ g.norm_coe_le_norm (T^[φ i] x))
      have hbd2 : |∫ x, g x ∂(ν (φ i) : Measure X)| ≤ ‖g‖ := by
        simpa [Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const
          (ae_of_all (ν (φ i) : Measure X) fun x ↦ g.norm_coe_le_norm x)
      calc |∫ x, g (T^[φ i] x) ∂(ν (φ i) : Measure X) - ∫ x, g x ∂(ν (φ i) : Measure X)|
          ≤ |∫ x, g (T^[φ i] x) ∂(ν (φ i) : Measure X)| +
              |∫ x, g x ∂(ν (φ i) : Measure X)| := abs_sub _ _
        _ ≤ ‖g‖ + ‖g‖ := add_le_add hbd1 hbd2
        _ = 2 * ‖g‖ := by ring
    exact sub_eq_zero.mp (tendsto_nhds_unique (ht1.sub ht2) hdiff)
  refine ⟨hinv, le_iInf fun k ↦ ?_⟩
  have hk : 1 ≤ (k : ℕ) := k.pos
  have hbounds : ∃ M : ℝ, 0 ≤ M ∧ ∀ j, 1 ≤ j → j ≤ (k : ℕ) → ∀ x, f j x ≤ (M : EReal) := by
    have hM_ex : ∀ j ∈ Finset.Icc 1 (k : ℕ), ∃ M : ℝ, 0 ≤ M ∧ ∀ x, f j x ≤ (M : EReal) :=
      fun j hj ↦ exists_nonneg_bound_of_upperSemicontinuous
        (hf_usc j (Finset.mem_Icc.mp hj).1).1 (hf_usc j (Finset.mem_Icc.mp hj).1).2
    choose Mf hMf0 hMf using hM_ex
    let M : ℝ := (Finset.Icc 1 (k : ℕ)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
      fun j ↦ if hj : j ∈ Finset.Icc 1 (k : ℕ) then Mf j hj else 0
    refine ⟨M, ?_, fun j hj1 hjk x ↦ ?_⟩
    · have hmem : (1 : ℕ) ∈ Finset.Icc 1 (k : ℕ) := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
      have hle := Finset.le_sup' (fun j ↦ if hj : j ∈ Finset.Icc 1 (k : ℕ) then Mf j hj else 0) hmem
      split_ifs at hle
      exact (hMf0 1 hmem).trans hle
    · have hmem : j ∈ Finset.Icc 1 (k : ℕ) := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
      have hle := Finset.le_sup' (fun j ↦ if hj : j ∈ Finset.Icc 1 (k : ℕ) then Mf j hj else 0) hmem
      split_ifs at hle
      exact (hMf j hmem x).trans (EReal.coe_le_coe_iff.mpr hle)
  obtain ⟨M, hM0, hMbd⟩ := hbounds
  have hstep_g : ∀ g : C(X, ℝ), (∀ x, f k x ≤ (g x : EReal)) →
      Filter.limsup (fun i ↦ ((φ i : ℝ) : EReal)⁻¹ * uscIntegral (ν (φ i)) (f (φ i))) atTop ≤
        (((k : ℕ) : ℝ) : EReal)⁻¹ * ((∫ x, g x ∂(μ_lim : Measure X) : ℝ) : EReal) := by
    intro g hg
    obtain ⟨Mg, hMg0, hMg⟩ : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ x : X, |g x| ≤ Mg := by
      rcases isEmpty_or_nonempty X with hEmpty | _
      · exact ⟨0, le_rfl, fun x ↦ hEmpty.elim x⟩
      · obtain ⟨Mg, hMg⟩ := isCompact_univ.bddAbove_image g.continuous.abs.continuousOn
        exact ⟨max Mg 0, le_max_right _ _, fun x ↦
          (hMg ⟨x, Set.mem_univ x, rfl⟩).trans (le_max_left _ _)⟩
    let E : ℝ := ((k - 1 : ℕ) : ℝ) * Mg + 2 * (k : ℝ) * M
    have hE0 : 0 ≤ E := by positivity
    have hpt : ∀ {n : ℕ}, 2 * (k : ℕ) ≤ n → ∀ x : X,
        ((k : ℕ) : EReal) * f n x ≤
          (((∑ i ∈ Finset.range n, g (T^[i] x)) + E : ℝ) : EReal) := by
      intro n hn x
      refine (cfh_pointwise_sum_le hf_sub hk hM0 hMbd hn x).trans ?_
      have hsplit : ∑ i ∈ Finset.range n, g (T^[i] x) =
          (∑ i ∈ Finset.range (n - k + 1), g (T^[i] x)) +
            ∑ i ∈ Finset.Ico (n - k + 1) n, g (T^[i] x) := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : n - k + 1 ≤ n)]
      have hrem : 0 ≤ (∑ i ∈ Finset.Ico (n - k + 1) n, g (T^[i] x)) +
          ((k - 1 : ℕ) : ℝ) * Mg := by
        have h1 : -(((k - 1 : ℕ) : ℝ) * Mg) ≤
            ∑ i ∈ Finset.Ico (n - k + 1) n, g (T^[i] x) := by
          calc -(((k - 1 : ℕ) : ℝ) * Mg)
              = ∑ _i ∈ Finset.Ico (n - k + 1) n, (-Mg) := by
                rw [Finset.sum_const, Nat.card_Ico, show n - (n - k + 1) = k - 1 by omega,
                  nsmul_eq_mul]; ring
            _ ≤ ∑ i ∈ Finset.Ico (n - k + 1) n, g (T^[i] x) :=
                Finset.sum_le_sum fun i _ ↦ by linarith [neg_le_abs (g (T^[i] x)), hMg (T^[i] x)]
        linarith
      have hsum_fg : ∑ i ∈ Finset.range (n - k + 1), f k (T^[i] x) ≤
          ((∑ i ∈ Finset.range (n - k + 1), g (T^[i] x) : ℝ) : EReal) := by
        have hcoe : ((∑ i ∈ Finset.range (n - k + 1), g (T^[i] x) : ℝ) : EReal) =
            ∑ i ∈ Finset.range (n - k + 1), (g (T^[i] x) : EReal) := by
          induction (n - k + 1) with
          | zero => simp
          | succ m ih => simp [Finset.sum_range_succ, ih]
        rw [hcoe]
        exact Finset.sum_le_sum fun i _ ↦ hg (T^[i] x)
      have hconst_le : ((∑ i ∈ Finset.range (n - k + 1), g (T^[i] x) : ℝ) : EReal) +
          ((2 * (k : ℝ) * M : ℝ) : EReal) ≤
          (((∑ i ∈ Finset.range n, g (T^[i] x)) + E : ℝ) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, hsplit]
        dsimp only [E]; linarith
      exact (add_le_add hsum_fg le_rfl).trans hconst_le
    have hsum_cont_all : ∀ m : ℕ, Continuous (fun x ↦ ∑ i ∈ Finset.range m, g (T^[i] x)) := by
      intro m
      induction m with
      | zero => simp [continuous_const]
      | succ p ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (g.continuous.comp (hT.iterate p))
    have hint_le : ∀ {n : ℕ}, 2 * (k : ℕ) ≤ n →
        ((n : ℝ) : EReal)⁻¹ * uscIntegral (ν n) (f n) ≤
          ((((k : ℕ) : ℝ)⁻¹ * ∫ x, g x ∂(cesaroPushforward T hT.measurable (ν n) n : Measure X) +
            E / (((k : ℕ) : ℝ) * (n : ℝ)) : ℝ) : EReal) := by
      intro n hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hk_pos : (0 : ℝ) < ((k : ℕ) : ℝ) := Nat.cast_pos.mpr hk
      let Gn : C(X, ℝ) := ⟨fun x ↦ (∑ i ∈ Finset.range n, g (T^[i] x)) + E,
        (hsum_cont_all n).add continuous_const⟩
      obtain ⟨Mn, _, hMnbd⟩ := exists_nonneg_bound_of_upperSemicontinuous
        (hf_usc n hn1).1 (hf_usc n hn1).2
      have hmono := uscIntegral_mono (ν n)
        (fun x ↦ EReal.coe_le_coe_iff.mpr (by
          have : ∑ i ∈ Finset.range n, g (T^[i] x) + E ≤ (n : ℝ) * Mg + E := by
            have hs : ∑ i ∈ Finset.range n, g (T^[i] x) ≤ (n : ℝ) * Mg := by
              calc ∑ i ∈ Finset.range n, g (T^[i] x)
                  ≤ ∑ _i ∈ Finset.range n, Mg :=
                    Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hMg _)
                _ = (n : ℝ) * Mg := by simp
            linarith
          exact this)) (hpt hn)
      change _ ≤ uscIntegral (ν n) (fun x ↦ (Gn x : EReal)) at hmono
      have hmul : uscIntegral (ν n) (fun x ↦ ((k : ℕ) : EReal) * f n x) =
          (((k : ℕ) : ℝ) : EReal) * uscIntegral (ν n) (f n) :=
        uscIntegral_const_mul (ν n) hk_pos.le hMnbd
      rw [hmul, uscIntegral_coe_continuousMap] at hmono
      have hint_sum : Integrable (fun x ↦ ∑ i ∈ Finset.range n, g (T^[i] x)) (ν n : Measure X) :=
        MeasureTheory.integrable_continuousMap (⟨_, hsum_cont_all n⟩ : C(X, ℝ))
      have hsum_int_all : ∀ (μ : ProbabilityMeasure X) (m : ℕ),
          ∫ x, (∑ i ∈ Finset.range m, g (T^[i] x)) ∂(μ : Measure X) =
            ∑ i ∈ Finset.range m, ∫ x, g (T^[i] x) ∂(μ : Measure X) := fun μ m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          have hm_int : Integrable (fun x ↦ ∑ i ∈ Finset.range m, g (T^[i] x))
              (μ : Measure X) :=
            MeasureTheory.integrable_continuousMap (⟨_, hsum_cont_all m⟩ : C(X, ℝ))
          have h1_int : Integrable (fun x ↦ g (T^[m] x)) (μ : Measure X) :=
            MeasureTheory.integrable_continuousMap
              (⟨_, g.continuous.comp (hT.iterate m)⟩ : C(X, ℝ))
          rw [integral_add hm_int h1_int, ih]
      have hGn_int : ∫ x, Gn x ∂(ν n : Measure X) =
          (∑ i ∈ Finset.range n, ∫ x, g (T^[i] x) ∂(ν n : Measure X)) + E := by
        change ∫ x, ((∑ i ∈ Finset.range n, g (T^[i] x)) + E) ∂(ν n : Measure X) = _
        rw [integral_add hint_sum (integrable_const E), hsum_int_all (ν n) n]
        simp
      rw [hGn_int] at hmono
      have hces := integral_cesaroPushforward hT.measurable (ν n) hn1 g
      have hkn_pos : (0 : ℝ) < ((k : ℕ) : ℝ) * (n : ℝ) := mul_pos hk_pos hn_pos
      have hsc := mul_le_mul_of_nonneg_left hmono
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr hkn_pos.le))
      have hlhs : ((((((k : ℕ) : ℝ) * (n : ℝ))⁻¹ : ℝ) : EReal)) *
            ((((k : ℕ) : ℝ) : EReal) * uscIntegral (ν n) (f n)) =
          ((n : ℝ) : EReal)⁻¹ * uscIntegral (ν n) (f n) := by
        set u := uscIntegral (ν n) (f n)
        have hu_top : u ≠ ⊤ := uscIntegral_ne_top (ν n) hMnbd
        rcases eq_or_ne u ⊥ with hu_bot | hu_bot
        · rw [hu_bot, EReal.coe_mul_bot_of_pos hk_pos,
            EReal.coe_mul_bot_of_pos (inv_pos.mpr hkn_pos), ← EReal.coe_inv,
            EReal.coe_mul_bot_of_pos (inv_pos.mpr hn_pos)]
        · rw [← EReal.coe_toReal hu_top hu_bot, ← EReal.coe_inv, ← EReal.coe_mul,
            ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
          field_simp [hk_pos.ne', hn_pos.ne']
      rw [hlhs, ← EReal.coe_mul] at hsc
      refine hsc.trans_eq ?_
      rw [EReal.coe_eq_coe_iff, hces]
      field_simp [hk_pos.ne', hn_pos.ne']
    have ht_rhs : Tendsto (fun i ↦
        ((((k : ℕ) : ℝ)⁻¹ * ∫ x, g x ∂(cesaroPushforward T hT.measurable (ν (φ i)) (φ i) :
            Measure X) + E / (((k : ℕ) : ℝ) * (φ i : ℝ)) : ℝ) : EReal))
        atTop (𝓝 ((((k : ℕ) : ℝ) : EReal)⁻¹ * ((∫ x, g x ∂(μ_lim : Measure X) : ℝ) : EReal))) := by
      have hg_tend : Tendsto (fun i ↦ ∫ x, g x ∂(cesaroPushforward T hT.measurable (ν (φ i)) (φ i) :
          Measure X)) atTop (𝓝 (∫ x, g x ∂(μ_lim : Measure X))) :=
        (ProbabilityMeasure.continuous_integral
          (BoundedContinuousFunction.mkOfCompact g)).tendsto μ_lim |>.comp hμ_tend
      have herr_tend : Tendsto (fun i ↦ E / (((k : ℕ) : ℝ) * (φ i : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (Nat.cast_pos.mpr hk))
      have hr : Tendsto (fun i ↦
          ((k : ℕ) : ℝ)⁻¹ * ∫ x, g x ∂(cesaroPushforward T hT.measurable (ν (φ i)) (φ i) :
            Measure X) + E / (((k : ℕ) : ℝ) * (φ i : ℝ)))
          atTop (𝓝 (((k : ℕ) : ℝ)⁻¹ * ∫ x, g x ∂(μ_lim : Measure X) + 0)) :=
        (hg_tend.const_mul _).add herr_tend
      rw [add_zero] at hr
      rw [← EReal.coe_inv, ← EReal.coe_mul]
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp hr
    refine (Filter.limsup_le_iff).2 fun b hb ↦ ?_
    have h_ev1 : ∀ᶠ i in atTop, 2 * (k : ℕ) ≤ φ i := hφ.eventually_ge_atTop (2 * (k : ℕ))
    have h_ev2 : ∀ᶠ i in atTop,
        ((((k : ℕ) : ℝ)⁻¹ * ∫ x, g x ∂(cesaroPushforward T hT.measurable (ν (φ i)) (φ i) :
            Measure X) + E / (((k : ℕ) : ℝ) * (φ i : ℝ)) : ℝ) : EReal) < b :=
      ht_rhs.eventually (Iio_mem_nhds hb)
    exact (h_ev1.and h_ev2).mono fun i ⟨hi1, hi2⟩ ↦ (hint_le hi1).trans_lt hi2
  let r : X → ℝ≥0∞ := fun x ↦ ((M : EReal) - f k x).toENNReal
  have hr_lsc : LowerSemicontinuous r := by
    have hneg : LowerSemicontinuous (fun x ↦ -f k x) :=
      continuous_neg.comp_upperSemicontinuous_antitone (hf_usc k hk).1
        fun _ _ h ↦ EReal.neg_le_neg_iff.mpr h
    have hsub : LowerSemicontinuous (fun x ↦ (M : EReal) - f k x) := by
      simpa only [sub_eq_add_neg] using
        lowerSemicontinuous_const.add' hneg fun _ ↦ EReal.continuousAt_add (.inl (by simp))
          (.inl (by simp))
    exact EReal.continuous_toENNReal.comp_lowerSemicontinuous hsub
      fun _ _ h ↦ EReal.toENNReal_le_toENNReal h
  have hr_sup := TauCeti.lintegral_eq_iSup_lintegral_lscApprox hr_lsc (μ_lim : Measure X)
  let gm : ℕ → C(X, ℝ) := fun m ↦
    ⟨fun x ↦ M - (TauCeti.lscApprox r m x : ℝ),
      continuous_const.sub (NNReal.continuous_coe.comp (TauCeti.lscApprox r m).continuous)⟩
  have hgm_ge : ∀ m x, f k x ≤ (gm m x : EReal) := fun m x ↦ by
    have hle : (TauCeti.lscApprox r m x : ℝ≥0∞) ≤ r x := by
      simpa [TauCeti.coe_lscApprox_apply] using TauCeti.ofReal_lscApproxAux_le r m x
    induction hfx : f k x with
    | bot => exact bot_le
    | top => exact absurd hfx ((hf_usc k hk).2 x)
    | coe v =>
      have hvM : v ≤ M := EReal.coe_le_coe_iff.mp (hfx ▸ hMbd k hk le_rfl x)
      have hle' : ((TauCeti.lscApprox r m x : ℝ) : EReal) ≤ ((M - v : ℝ) : EReal) := by
        have h1 : (TauCeti.lscApprox r m x : ℝ≥0∞) ≤ ENNReal.ofReal (M - v) := by
          simpa [r, hfx, ← EReal.coe_sub, EReal.real_coe_toENNReal] using hle
        rw [EReal.coe_le_coe_iff]
        exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hvM)).mp
          (by simpa [ENNReal.ofReal_coe_nnreal] using h1)
      rw [EReal.coe_le_coe_iff] at hle' ⊢
      dsimp only [gm, ContinuousMap.coe_mk]
      linarith
  have hgm_tend : Tendsto (fun m : ℕ ↦ ((∫ x, gm m x ∂(μ_lim : Measure X) : ℝ) : EReal))
      atTop (𝓝 (uscIntegral μ_lim (f k))) := by
    have heq_m : ∀ m : ℕ, ((∫ x, gm m x ∂(μ_lim : Measure X) : ℝ) : EReal) =
        (M : EReal) - ((∫⁻ x, (TauCeti.lscApprox r m x : ℝ≥0∞) ∂(μ_lim : Measure X) : ℝ≥0∞) :
          EReal) := fun m ↦ by
      have hint : Integrable (fun x ↦ (TauCeti.lscApprox r m x : ℝ)) (μ_lim : Measure X) := by
        have hc : Continuous fun x ↦ (TauCeti.lscApprox r m x : ℝ) :=
          NNReal.continuous_coe.comp (TauCeti.lscApprox r m).continuous
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hle_m : ∫⁻ x, (TauCeti.lscApprox r m x : ℝ≥0∞) ∂(μ_lim : Measure X) ≠ ⊤ := by
        have h1 : ∫⁻ x, (TauCeti.lscApprox r m x : ℝ≥0∞) ∂(μ_lim : Measure X) ≤
            ∫⁻ _ : X, (m : ℝ≥0∞) ∂(μ_lim : Measure X) :=
          lintegral_mono fun x ↦ by
            simpa [TauCeti.coe_lscApprox_apply] using
              ENNReal.ofReal_le_ofReal (TauCeti.lscApproxAux_le_natCast r m x)
        exact (h1.trans_lt (by simp)).ne
      have hboe : ∫ x, (TauCeti.lscApprox r m x : ℝ) ∂(μ_lim : Measure X) =
          (∫⁻ x, (TauCeti.lscApprox r m x : ℝ≥0∞) ∂(μ_lim : Measure X)).toReal := by
        have h1 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
        have hneg0 : ∫⁻ x, ENNReal.ofReal (-(TauCeti.lscApprox r m x : ℝ)) ∂(μ_lim : Measure X) =
            0 := by
          simp [ENNReal.ofReal_of_nonpos]
        simp [hneg0] at h1
        simpa [ENNReal.ofReal_coe_nnreal] using h1
      have hsub_int : ∫ x, gm m x ∂(μ_lim : Measure X) =
          M - ∫ x, (TauCeti.lscApprox r m x : ℝ) ∂(μ_lim : Measure X) := by
        rw [show (gm m : X → ℝ) = fun x ↦ M - (TauCeti.lscApprox r m x : ℝ) from rfl,
          integral_sub (integrable_const M) hint]
        simp
      rw [hsub_int, hboe, EReal.coe_sub, EReal.coe_ennreal_toReal hle_m]
    rw [uscIntegral_eq_sub_lintegral (hf_usc k hk).1.measurable hM0 (hMbd k hk le_rfl)]
    simp_rw [heq_m, sub_eq_add_neg]
    have hmono_int : Monotone fun m : ℕ ↦
        ∫⁻ x, (TauCeti.lscApprox r m x : ℝ≥0∞) ∂(μ_lim : Measure X) := fun m n hmn ↦
      lintegral_mono fun x ↦ TauCeti.monotone_coe_lscApprox r hmn x
    have h_enn : Tendsto (fun m : ℕ ↦
        ∫⁻ x, (TauCeti.lscApprox r m x : ℝ≥0∞) ∂(μ_lim : Measure X))
        atTop (𝓝 (∫⁻ x, r x ∂(μ_lim : Measure X))) := by
      rw [hr_sup]; exact tendsto_atTop_iSup hmono_int
    have h_er : Tendsto (fun m : ℕ ↦
        ((∫⁻ x, (TauCeti.lscApprox r m x : ℝ≥0∞) ∂(μ_lim : Measure X) : ℝ≥0∞) : EReal))
        atTop (𝓝 ((∫⁻ x, r x ∂(μ_lim : Measure X) : ℝ≥0∞) : EReal)) :=
      EReal.tendsto_coe_ennreal.mpr h_enn
    have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
        ((M : EReal), -((∫⁻ x, r x ∂(μ_lim : Measure X) : ℝ≥0∞) : EReal)) :=
      EReal.continuousAt_add (.inl (EReal.coe_ne_top M)) (.inl (EReal.coe_ne_bot M))
    exact hadd.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (continuous_neg.continuousAt.tendsto.comp h_er))
  have hle_m : ∀ m : ℕ,
      Filter.limsup (fun i ↦ ((φ i : ℝ) : EReal)⁻¹ * uscIntegral (ν (φ i)) (f (φ i))) atTop ≤
        (((k : ℕ) : ℝ) : EReal)⁻¹ * ((∫ x, gm m x ∂(μ_lim : Measure X) : ℝ) : EReal) :=
    fun m ↦ hstep_g (gm m) (hgm_ge m)
  have hk_inv : 0 ≤ ((k : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h_tend := tendsto_ereal_const_mul (((k : ℕ) : ℝ)⁻¹) hk_inv hgm_tend
  simp_rw [EReal.coe_inv] at h_tend
  exact ge_of_tendsto h_tend (Eventually.of_forall hle_m)

/-- Nonemptiness of the single-function maximizing measure set `Dynamics.uscMaximizingMeasuresOn`
for an upper semicontinuous function `g : X → EReal` with values in `ℝ ∪ {-∞}` on a nonempty
compact set `Λ`. -/
theorem nonempty_uscMaximizingMeasuresOn {Λ : Set (ProbabilityMeasure X)} (hne : Λ.Nonempty)
    (hΛ : IsCompact Λ) {g : X → EReal} (hg : UpperSemicontinuous g) (hntop : ∀ x, g x ≠ ⊤) :
    (uscMaximizingMeasuresOn Λ g).Nonempty := by
  obtain ⟨μ, hμ, hmax⟩ :=
    ((upperSemicontinuous_uscIntegral hg hntop).upperSemicontinuousOn Λ).exists_isMaxOn hne hΛ
  refine ⟨μ, hμ, le_antisymm (le_iSup₂ (f := fun ν _ ↦ uscIntegral ν g) μ hμ) ?_⟩
  exact iSup₂_le fun ν hν ↦ hmax hν

/-- Weak-$*$ compactness of `Dynamics.uscMaximizingMeasuresOn Λ g`. -/
theorem isCompact_uscMaximizingMeasuresOn {Λ : Set (ProbabilityMeasure X)} (hΛ : IsCompact Λ)
    {g : X → EReal} (hg : UpperSemicontinuous g) (hntop : ∀ x, g x ≠ ⊤) :
    IsCompact (uscMaximizingMeasuresOn Λ g) := by
  let c := ⨆ ν ∈ Λ, uscIntegral ν g
  have hclosed : IsClosed {μ : ProbabilityMeasure X | c ≤ uscIntegral μ g} :=
    (upperSemicontinuous_uscIntegral hg hntop).isClosed_preimage c
  have heq : uscMaximizingMeasuresOn Λ g =
      Λ ∩ {μ : ProbabilityMeasure X | c ≤ uscIntegral μ g} := by
    ext μ
    simp only [mem_uscMaximizingMeasuresOn_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_congr_right fun hμ ↦
      ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm (le_iSup₂ (f := fun ν _ ↦ uscIntegral ν g) μ hμ) h⟩
  rw [heq]
  exact hΛ.inter_right hclosed

private lemma sSup_uscIntegral_subadditive {T : X → X}
    {Λ : Set (ProbabilityMeasure X)} (hΛ_inv : Λ ⊆ invariantProbMeasures T)
    {f : ℕ → X → EReal} (hf_sub : IsSubadditiveSeq T f)
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    (∀ m n, 1 ≤ m → 1 ≤ n →
      (⨆ μ ∈ Λ, uscIntegral μ (f (m + n))) ≤
        (⨆ μ ∈ Λ, uscIntegral μ (f m)) + (⨆ μ ∈ Λ, uscIntegral μ (f n))) ∧
      (∀ n, 1 ≤ n → (⨆ μ ∈ Λ, uscIntegral μ (f n)) ≠ ⊤) := by
  refine ⟨fun m n hm hn ↦ iSup₂_le fun μ hμ ↦ ?_, fun n hn ↦ ?_⟩
  · have hμ_inv : μ ∈ invariantProbMeasures T := hΛ_inv hμ
    obtain ⟨M₁, _, hbd₁⟩ := exists_nonneg_bound_of_upperSemicontinuous
      (hf_usc m hm).1 (hf_usc m hm).2
    obtain ⟨M₂, _, hbd₂⟩ := exists_nonneg_bound_of_upperSemicontinuous
      (hf_usc n hn).1 (hf_usc n hn).2
    have hcomp_eq : uscIntegral μ (fun x ↦ f m (T^[n] x)) = uscIntegral μ (f m) := by
      have hmpn := hμ_inv.iterate n
      have h1 : ∫⁻ x, (f m (T^[n] x)).toENNReal ∂(μ : Measure X) =
          ∫⁻ x, (f m x).toENNReal ∂(μ : Measure X) := by
        rw [← lintegral_map (hf_usc m hm).1.measurable.ereal_toENNReal
          (hμ_inv.measurable.iterate n), hmpn.map_eq]
      have h2 : ∫⁻ x, (-f m (T^[n] x)).toENNReal ∂(μ : Measure X) =
          ∫⁻ x, (-f m x).toENNReal ∂(μ : Measure X) := by
        change ∫⁻ x, ((-f m) (T^[n] x)).toENNReal ∂(μ : Measure X) =
          ∫⁻ x, ((-f m) x).toENNReal ∂(μ : Measure X)
        rw [← lintegral_map (hf_usc m hm).1.measurable.neg.ereal_toENNReal
          (hμ_inv.measurable.iterate n), hmpn.map_eq]
      rw [uscIntegral_def, uscIntegral_def, h1, h2]
    calc uscIntegral μ (f (m + n))
        ≤ uscIntegral μ (fun x ↦ f m (T^[n] x) + f n x) :=
          uscIntegral_mono μ (fun x ↦ by
            rw [EReal.coe_add M₁ M₂]
            exact add_le_add (hbd₁ _) (hbd₂ _)) (hf_sub m n hm hn)
      _ = uscIntegral μ (fun x ↦ f m (T^[n] x)) + uscIntegral μ (f n) :=
          uscIntegral_add μ ((hf_usc m hm).1.measurable.comp (hμ_inv.measurable.iterate n))
            (hf_usc n hn).1.measurable (fun x ↦ hbd₁ _) hbd₂
      _ = uscIntegral μ (f m) + uscIntegral μ (f n) := by rw [hcomp_eq]
      _ ≤ (⨆ ν ∈ Λ, uscIntegral ν (f m)) + (⨆ ν ∈ Λ, uscIntegral ν (f n)) :=
          add_le_add (le_iSup₂ (f := fun ν _ ↦ uscIntegral ν (f m)) μ hμ)
            (le_iSup₂ (f := fun ν _ ↦ uscIntegral ν (f n)) μ hμ)
  · obtain ⟨M, _, hbd⟩ := exists_nonneg_bound_of_upperSemicontinuous
      (hf_usc n hn).1 (hf_usc n hn).2
    exact ((iSup₂_le fun μ _ ↦ uscIntegral_le_of_forall_le μ hbd).trans_lt
      (EReal.coe_lt_top M)).ne

/-- **Restricted Minimax Identity**: for any nonempty compact subset `Λ ⊆ invariantProbMeasures T`
and subadditive upper semicontinuous `f : ℕ → X → EReal` with values in `ℝ ∪ {-∞}`,
`maxErgodicAvgOn Λ f = ⨅ n : ℕ+, (n : ℝ)⁻¹ * ⨆ μ ∈ Λ, uscIntegral μ (f n)`. -/
theorem maxErgodicAvgOn_eq_iInf_sSup {T : X → X} (hT : Continuous T)
    {Λ : Set (ProbabilityMeasure X)} (hne : Λ.Nonempty) (hΛ_compact : IsCompact Λ)
    (hΛ_inv : Λ ⊆ invariantProbMeasures T) {f : ℕ → X → EReal}
    (hf_sub : IsSubadditiveSeq T f)
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    maxErgodicAvgOn Λ f =
      ⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ * ⨆ μ ∈ Λ, uscIntegral μ (f n) := by
  refine le_antisymm (iSup₂_le fun μ hμ ↦ le_iInf fun n ↦ ?_) ?_
  · refine (iInf_le (fun p : ℕ+ ↦ (((p : ℕ) : ℝ) : EReal)⁻¹ * uscIntegral μ (f p)) n).trans ?_
    exact mul_le_mul_of_nonneg_left (le_iSup₂ (f := fun ν _ ↦ uscIntegral ν (f n)) μ hμ)
      (EReal.coe_nonneg.mpr (by positivity))
  · obtain ⟨hu_sub, hu_top⟩ := sSup_uscIntegral_subadditive hΛ_inv hf_sub hf_usc
    have ht_u := tendsto_div_posSubadditive_ereal hu_sub hu_top
    have hmax_ex : ∀ n : ℕ, ∃ ν : ProbabilityMeasure X,
        (1 ≤ n → ν ∈ uscMaximizingMeasuresOn Λ (f n)) := fun n ↦ by
      by_cases hn : 1 ≤ n
      · obtain ⟨ν, hν⟩ := nonempty_uscMaximizingMeasuresOn hne hΛ_compact
          (hf_usc n hn).1 (hf_usc n hn).2
        exact ⟨ν, fun _ ↦ hν⟩
      · exact ⟨hne.some, fun h ↦ absurd h hn⟩
    choose ν hν using hmax_ex
    have hν_in : ∀ n ≥ 1, ν n ∈ Λ := fun n hn ↦ (hν n hn).1
    obtain ⟨μ_lim, hμ_lim, φ, hφ_mono, hφ_tend⟩ :=
      (isSeqCompact_of_isCompact_probabilityMeasure hΛ_compact).subseq_of_frequently_in
        (eventually_ge_atTop 1 |>.frequently.mono fun n hn ↦ hν_in n hn)
    have hces_eq : (fun i ↦ cesaroPushforward T hT.measurable (ν (φ i)) (φ i)) =ᶠ[atTop]
        fun i ↦ ν (φ i) :=
      (hφ_mono.tendsto_atTop.eventually_ge_atTop 1).mono fun i hi ↦
        cesaroPushforward_of_mem_invariantProbMeasures (hΛ_inv (hν_in (φ i) hi)) (φ i)
    have hcfh := (mem_invariantProbMeasures_and_limsup_le_subadditiveLimit hT ν hf_sub hf_usc
      hφ_mono.tendsto_atTop (hφ_tend.congr' hces_eq.symm)).2
    have hlim_sub : Tendsto (fun i ↦ ((φ i : ℝ) : EReal)⁻¹ * uscIntegral (ν (φ i)) (f (φ i)))
        atTop (𝓝 (⨅ n : ℕ+, (((n : ℕ) : ℝ) : EReal)⁻¹ *
          ⨆ μ ∈ Λ, uscIntegral μ (f n))) := by
      have hev : (fun i ↦ ((φ i : ℝ) : EReal)⁻¹ * uscIntegral (ν (φ i)) (f (φ i))) =ᶠ[atTop]
          fun i ↦ ((φ i : ℝ) : EReal)⁻¹ * ⨆ μ ∈ Λ, uscIntegral μ (f (φ i)) :=
        (hφ_mono.tendsto_atTop.eventually_ge_atTop 1).mono fun i hi ↦ by
          dsimp only; rw [(hν (φ i) hi).2]
      exact (ht_u.comp hφ_mono.tendsto_atTop).congr' hev.symm
    rw [hlim_sub.limsup_eq] at hcfh
    exact hcfh.trans (le_iSup₂ (f := fun ν _ ↦ subadditiveLimit ν f) μ_lim hμ_lim)

/-- Convergence of the normalized suprema `(n : ℝ)⁻¹ * ⨆ μ ∈ Λ, uscIntegral μ (f n)` to
`maxErgodicAvgOn Λ f`. -/
theorem tendsto_div_sSup_uscIntegral_maxErgodicAvgOn {T : X → X} (hT : Continuous T)
    {Λ : Set (ProbabilityMeasure X)} (hne : Λ.Nonempty) (hΛ_compact : IsCompact Λ)
    (hΛ_inv : Λ ⊆ invariantProbMeasures T) {f : ℕ → X → EReal}
    (hf_sub : IsSubadditiveSeq T f)
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) : EReal)⁻¹ * ⨆ μ ∈ Λ, uscIntegral μ (f n)) atTop
      (𝓝 (maxErgodicAvgOn Λ f)) := by
  obtain ⟨hu_sub, hu_top⟩ := sSup_uscIntegral_subadditive hΛ_inv hf_sub hf_usc
  rw [maxErgodicAvgOn_eq_iInf_sSup hT hne hΛ_compact hΛ_inv hf_sub hf_usc]
  exact tendsto_div_posSubadditive_ereal hu_sub hu_top

/-- **Limit-Point Maximizer Theorem**: any cluster point of single-step maximizing measures
`μ_seq n ∈ uscMaximizingMeasuresOn Λ (f n)` belongs to `maximizingMeasuresOn Λ f`. -/
theorem mem_maximizingMeasuresOn_of_mapClusterPt {T : X → X} (hT : Continuous T)
    {Λ : Set (ProbabilityMeasure X)} (hΛ_compact : IsCompact Λ)
    (hΛ_inv : Λ ⊆ invariantProbMeasures T) {f : ℕ → X → EReal}
    (hf_sub : IsSubadditiveSeq T f)
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤)
    {μ_seq : ℕ → ProbabilityMeasure X}
    (hseq : ∀ n, 1 ≤ n → μ_seq n ∈ uscMaximizingMeasuresOn Λ (f n))
    {μ : ProbabilityMeasure X} (hclust : MapClusterPt μ atTop μ_seq) :
    μ ∈ maximizingMeasuresOn Λ f := by
  let : TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) :=
    LevyProkhorov.probabilityMeasureHomeomorph.isEmbedding.metrizableSpace
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := hclust.tendsto_subseq
  have hμ_mem : μ ∈ Λ := hΛ_compact.isClosed.mem_of_tendsto hφ_tend
    ((hφ_mono.tendsto_atTop.eventually_ge_atTop 1).mono fun i hi ↦ (hseq (φ i) hi).1)
  have hne : Λ.Nonempty := ⟨μ, hμ_mem⟩
  have hces_eq : (fun i ↦ cesaroPushforward T hT.measurable (μ_seq (φ i)) (φ i)) =ᶠ[atTop]
      fun i ↦ μ_seq (φ i) :=
    (hφ_mono.tendsto_atTop.eventually_ge_atTop 1).mono fun i hi ↦
      cesaroPushforward_of_mem_invariantProbMeasures (hΛ_inv (hseq (φ i) hi).1) (φ i)
  have hcfh := (mem_invariantProbMeasures_and_limsup_le_subadditiveLimit hT μ_seq hf_sub hf_usc
    hφ_mono.tendsto_atTop (hφ_tend.congr' hces_eq.symm)).2
  have ht_max := tendsto_div_sSup_uscIntegral_maxErgodicAvgOn hT hne hΛ_compact hΛ_inv
    hf_sub hf_usc
  have hev : (fun i ↦ ((φ i : ℝ) : EReal)⁻¹ * uscIntegral (μ_seq (φ i)) (f (φ i))) =ᶠ[atTop]
      fun i ↦ ((φ i : ℝ) : EReal)⁻¹ * ⨆ ν ∈ Λ, uscIntegral ν (f (φ i)) :=
    (hφ_mono.tendsto_atTop.eventually_ge_atTop 1).mono fun i hi ↦ by
      dsimp only; rw [(hseq (φ i) hi).2]
  have hlim_eq : Tendsto
      (fun i ↦ ((φ i : ℝ) : EReal)⁻¹ * uscIntegral (μ_seq (φ i)) (f (φ i)))
      atTop (𝓝 (maxErgodicAvgOn Λ f)) :=
    (ht_max.comp hφ_mono.tendsto_atTop).congr' hev.symm
  rw [hlim_eq.limsup_eq] at hcfh
  exact ⟨hμ_mem, le_antisymm (le_iSup₂ (f := fun ν _ ↦ subadditiveLimit ν f) μ hμ_mem) hcfh⟩

/-- Weak-$*$ compactness of `Dynamics.maximizingMeasuresOn Λ f` for any compact `Λ`. -/
theorem isCompact_maximizingMeasuresOn {Λ : Set (ProbabilityMeasure X)} (hΛ : IsCompact Λ)
    {f : ℕ → X → EReal} (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    IsCompact (maximizingMeasuresOn Λ f) := by
  let c := maxErgodicAvgOn Λ f
  have hclosed : IsClosed {μ : ProbabilityMeasure X | c ≤ subadditiveLimit μ f} :=
    (upperSemicontinuous_subadditiveLimit hf_usc).isClosed_preimage c
  have heq : maximizingMeasuresOn Λ f =
      Λ ∩ {μ : ProbabilityMeasure X | c ≤ subadditiveLimit μ f} := by
    ext μ
    simp only [mem_maximizingMeasuresOn_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_congr_right fun hμ ↦
      ⟨fun h ↦ h.symm.le,
       fun h ↦ le_antisymm (le_iSup₂ (f := fun ν _ ↦ subadditiveLimit ν f) μ hμ) h⟩
  rw [heq]
  exact hΛ.inter_right hclosed

/-- Nonemptiness of `Dynamics.maximizingMeasuresOn Λ f` for any nonempty compact `Λ`. -/
theorem nonempty_maximizingMeasuresOn {Λ : Set (ProbabilityMeasure X)} (hne : Λ.Nonempty)
    (hΛ : IsCompact Λ) {f : ℕ → X → EReal}
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    (maximizingMeasuresOn Λ f).Nonempty := by
  obtain ⟨μ, hμ, hmax⟩ :=
    ((upperSemicontinuous_subadditiveLimit hf_usc).upperSemicontinuousOn Λ).exists_isMaxOn hne hΛ
  refine ⟨μ, hμ, le_antisymm (le_iSup₂ (f := fun ν _ ↦ subadditiveLimit ν f) μ hμ) ?_⟩
  exact iSup₂_le fun ν hν ↦ hmax hν

/-- Weak-$*$ compactness of `Dynamics.maximizingMeasures T f`. -/
theorem isCompact_maximizingMeasures {T : X → X} (hT : Continuous T) {f : ℕ → X → EReal}
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    IsCompact (maximizingMeasures T f) :=
  isCompact_maximizingMeasuresOn (isCompact_invariantProbMeasures hT) hf_usc

/-- Nonemptiness of `Dynamics.maximizingMeasures T f` when `X` is nonempty. -/
theorem nonempty_maximizingMeasures [Nonempty X] {T : X → X} (hT : Continuous T)
    {f : ℕ → X → EReal} (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    (maximizingMeasures T f).Nonempty :=
  nonempty_maximizingMeasuresOn (nonempty_invariantProbMeasures hT)
    (isCompact_invariantProbMeasures hT) hf_usc

private lemma maximizingMeasures_isExtreme_step {T : X → X} {μ μ₁ μ₂ : ProbabilityMeasure X}
    (hμ₁ : μ₁ ∈ invariantProbMeasures T) (hμ₂ : μ₂ ∈ invariantProbMeasures T)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hcomb : (μ : Measure X) = a • (μ₁ : Measure X) + b • (μ₂ : Measure X))
    {f : ℕ → X → EReal} (hf_sub : IsSubadditiveSeq T f)
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤)
    (hμ_max : μ ∈ maximizingMeasures T f) :
    μ₁ ∈ maximizingMeasures T f ∧ μ₂ ∈ maximizingMeasures T f := by
  have h1_le : subadditiveLimit μ₁ f ≤ maxErgodicAvg T f :=
    le_iSup₂ (f := fun ν _ ↦ subadditiveLimit ν f) μ₁ hμ₁
  have h2_le : subadditiveLimit μ₂ f ≤ maxErgodicAvg T f :=
    le_iSup₂ (f := fun ν _ ↦ subadditiveLimit ν f) μ₂ hμ₂
  have haff := subadditiveLimit_convex_combination hμ₁ hμ₂ hab hcomb hf_sub hf_usc
  rw [hμ_max.2] at haff
  have htop : maxErgodicAvg T f ≠ ⊤ := by
    have hbd : maxErgodicAvg T f ≤ ⨆ ν ∈ invariantProbMeasures T, uscIntegral ν (f 1) :=
      iSup₂_le fun ν hν ↦
        (iInf_le (fun n : ℕ+ ↦ (((n : ℕ) : ℝ) : EReal)⁻¹ * uscIntegral ν (f n)) 1).trans
          (by simpa using le_iSup₂ (f := fun η _ ↦ uscIntegral η (f 1)) ν hν)
    obtain ⟨M, _, hM⟩ := exists_nonneg_bound_of_upperSemicontinuous (hf_usc 1 le_rfl).1
      (hf_usc 1 le_rfl).2
    exact ((hbd.trans (iSup₂_le fun ν _ ↦ uscIntegral_le_of_forall_le ν hM)).trans_lt
      (EReal.coe_lt_top M)).ne
  rw [maxErgodicAvg_def] at h1_le h2_le htop
  rcases eq_or_ne (maxErgodicAvgOn (invariantProbMeasures T) f) ⊥ with hbot | hbot
  · exact ⟨⟨hμ₁, le_antisymm h1_le (hbot ▸ bot_le)⟩, ⟨hμ₂, le_antisymm h2_le (hbot ▸ bot_le)⟩⟩
  · have ha_real : (0 : ℝ) < (a : ℝ) := ha
    have hb_real : (0 : ℝ) < (b : ℝ) := hb
    have h1_bot : subadditiveLimit μ₁ f ≠ ⊥ := fun h ↦ hbot <| by
      rw [haff, h]
      change ((a : ℝ) : EReal) * ⊥ + ((b : ℝ) : EReal) * _ = ⊥
      rw [EReal.coe_mul_bot_of_pos ha_real, EReal.bot_add]
    have h2_bot : subadditiveLimit μ₂ f ≠ ⊥ := fun h ↦ hbot <| by
      rw [haff, h]
      change ((a : ℝ) : EReal) * _ + ((b : ℝ) : EReal) * ⊥ = ⊥
      rw [EReal.coe_mul_bot_of_pos hb_real, EReal.add_bot]
    rw [← EReal.coe_toReal htop hbot] at haff h1_le h2_le
    rw [← EReal.coe_toReal (subadditiveLimit_ne_top μ₁ hf_usc) h1_bot] at haff h1_le
    rw [← EReal.coe_toReal (subadditiveLimit_ne_top μ₂ hf_usc) h2_bot] at haff h2_le
    change _ = ((a : ℝ) : EReal) * _ + ((b : ℝ) : EReal) * _ at haff
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff] at haff
    rw [EReal.coe_le_coe_iff] at h1_le h2_le
    have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    refine ⟨⟨hμ₁, ?_⟩, ⟨hμ₂, ?_⟩⟩
    · rw [← EReal.coe_toReal htop hbot,
        ← EReal.coe_toReal (subadditiveLimit_ne_top μ₁ hf_usc) h1_bot, EReal.coe_eq_coe_iff]
      by_contra hne
      have h1_lt : (subadditiveLimit μ₁ f).toReal <
          (maxErgodicAvgOn (invariantProbMeasures T) f).toReal := lt_of_le_of_ne h1_le hne
      have ha_lt := mul_lt_mul_of_pos_left h1_lt ha_real
      have hb_le := mul_le_mul_of_nonneg_left h2_le hb_real.le
      have hsum_eq : (a : ℝ) * (maxErgodicAvgOn (invariantProbMeasures T) f).toReal +
          (b : ℝ) * (maxErgodicAvgOn (invariantProbMeasures T) f).toReal =
          (maxErgodicAvgOn (invariantProbMeasures T) f).toReal := by
        rw [← add_mul, habR, one_mul]
      linarith
    · rw [← EReal.coe_toReal htop hbot,
        ← EReal.coe_toReal (subadditiveLimit_ne_top μ₂ hf_usc) h2_bot, EReal.coe_eq_coe_iff]
      by_contra hne
      have h2_lt : (subadditiveLimit μ₂ f).toReal <
          (maxErgodicAvgOn (invariantProbMeasures T) f).toReal := lt_of_le_of_ne h2_le hne
      have ha_le := mul_le_mul_of_nonneg_left h1_le ha_real.le
      have hb_lt := mul_lt_mul_of_pos_left h2_lt hb_real
      have hsum_eq : (a : ℝ) * (maxErgodicAvgOn (invariantProbMeasures T) f).toReal +
          (b : ℝ) * (maxErgodicAvgOn (invariantProbMeasures T) f).toReal =
          (maxErgodicAvgOn (invariantProbMeasures T) f).toReal := by
        rw [← add_mul, habR, one_mul]
      linarith

/-- `ℝ≥0`-convexity of the underlying measure image of `Dynamics.maximizingMeasures T f`. -/
theorem convex_toMeasure_image_maximizingMeasures {T : X → X} {f : ℕ → X → EReal}
    (hf_sub : IsSubadditiveSeq T f)
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure X → Measure X) '' maximizingMeasures T f) := by
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b _ _ hab
  obtain ⟨ν, hν_inv, hν_eq⟩ := convex_toMeasure_image_invariantProbMeasures T
    ⟨μ₁, hμ₁.1, rfl⟩ ⟨μ₂, hμ₂.1, rfl⟩ a.coe_nonneg b.coe_nonneg hab
  have haff := subadditiveLimit_convex_combination hμ₁.1 hμ₂.1 hab hν_eq hf_sub hf_usc
  have hab_real : ((a : ℝ) + (b : ℝ) : ℝ) = 1 := by exact_mod_cast hab
  have hν_max : subadditiveLimit ν f = maxErgodicAvg T f := by
    rw [haff, hμ₁.2, hμ₂.2]
    set m := maxErgodicAvgOn (invariantProbMeasures T) f
    rcases eq_or_ne m ⊥ with hm_bot | hm_bot
    · rw [hm_bot]
      rcases eq_or_lt_of_le a.coe_nonneg with ha0 | ha_pos
      · have ha' : a = 0 := NNReal.eq ha0.symm
        have hb' : b = 1 := by simpa [ha'] using hab
        rw [ha', hb', maxErgodicAvg_def]
        simpa using hm_bot.symm
      · change ((a : ℝ) : EReal) * ⊥ + ((b : ℝ) : EReal) * ⊥ = maxErgodicAvg T f
        rw [EReal.coe_mul_bot_of_pos ha_pos, EReal.bot_add, maxErgodicAvg_def]
        exact hm_bot.symm
    · have hm_top : m ≠ ⊤ := by
        have hbd : m ≤ ⨆ ν ∈ invariantProbMeasures T, uscIntegral ν (f 1) :=
          iSup₂_le fun ν hν ↦
            (iInf_le (fun n : ℕ+ ↦ (((n : ℕ) : ℝ) : EReal)⁻¹ * uscIntegral ν (f n)) 1).trans
              (by simpa using le_iSup₂ (f := fun η _ ↦ uscIntegral η (f 1)) ν hν)
        obtain ⟨M, _, hM⟩ := exists_nonneg_bound_of_upperSemicontinuous (hf_usc 1 le_rfl).1
          (hf_usc 1 le_rfl).2
        exact ((hbd.trans (iSup₂_le fun ν _ ↦ uscIntegral_le_of_forall_le ν hM)).trans_lt
          (EReal.coe_lt_top M)).ne
      have hm_eq : m = (m.toReal : EReal) := (EReal.coe_toReal hm_top hm_bot).symm
      rw [maxErgodicAvg_def]
      change ((a : ℝ) : EReal) * m + ((b : ℝ) : EReal) * m = m
      nth_rw 1 2 3 [hm_eq]
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      linear_combination m.toReal * hab_real
  exact ⟨ν, ⟨hν_inv, hν_max⟩, hν_eq⟩

/-- Weak-$*$ `ℝ`-convexity of `Dynamics.maximizingMeasures T f` under `toWeakDualBCF`. -/
theorem convex_toWeakDualBCF_image_maximizingMeasures {T : X → X} {f : ℕ → X → EReal}
    (hf_sub : IsSubadditiveSeq T f)
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' maximizingMeasures T f) :=
  convex_image_toWeakDualBCF_of_convex_toMeasure
    (convex_toMeasure_image_maximizingMeasures hf_sub hf_usc)

/-- **Morris Proposition A.5 (Extreme-Point Identification)**: the extreme points of the weak-$*$
image of `maximizingMeasures T f` are precisely the weak-$*$ images of ergodic maximizing
measures `maximizingMeasures T f ∩ ergodicProbMeasures T`. -/
theorem extremePoints_maximizingMeasures_eq_inter_ergodic {T : X → X} {f : ℕ → X → EReal}
    (hf_sub : IsSubadditiveSeq T f)
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    Set.extremePoints ℝ (ProbabilityMeasure.toWeakDualBCF '' maximizingMeasures T f) =
      ProbabilityMeasure.toWeakDualBCF '' (maximizingMeasures T f ∩ ergodicProbMeasures T) := by
  ext y
  simp only [mem_extremePoints_iff_left, Set.mem_image, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨μ, hμ_max, rfl⟩, hext⟩
    refine ⟨μ, ⟨hμ_max, ?_⟩, rfl⟩
    rw [mem_ergodicProbMeasures_iff_mem_extremePoints, mem_extremePoints_iff_left]
    refine ⟨⟨μ, hμ_max.1, rfl⟩, ?_⟩
    rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    let a' : ℝ≥0 := ⟨a, ha.le⟩
    let b' : ℝ≥0 := ⟨b, hb.le⟩
    have hmeas : a' • (ν₁ : Measure X) + b' • (ν₂ : Measure X) = (μ : Measure X) := by
      have : IsFiniteMeasure (a' • (ν₁ : Measure X) + b' • (ν₂ : Measure X)) := ⟨by simp⟩
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro g
      have h1 : Integrable g (a' • (ν₁ : Measure X)) :=
        (BoundedContinuousFunction.integrable (ν₁ : Measure X) g).smul_measure ENNReal.coe_ne_top
      have h2 : Integrable g (b' • (ν₂ : Measure X)) :=
        (BoundedContinuousFunction.integrable (ν₂ : Measure X) g).smul_measure ENNReal.coe_ne_top
      have hcf := DFunLike.congr_fun hcomb g
      change a * ∫ x, g x ∂(ν₁ : Measure X) + b * ∫ x, g x ∂(ν₂ : Measure X) =
        ∫ x, g x ∂(μ : Measure X) at hcf
      rw [integral_add_measure h1 h2, integral_smul_nnreal_measure,
        integral_smul_nnreal_measure]
      exact hcf
    have ha' : 0 < a' := ha
    have hb' : 0 < b' := hb
    have hab' : a' + b' = 1 := NNReal.eq hab
    have h12 := maximizingMeasures_isExtreme_step hν₁ hν₂ ha' hb' hab'
      hmeas.symm hf_sub hf_usc hμ_max
    exact hext ν₁.toWeakDualBCF ⟨ν₁, h12.1, rfl⟩ ν₂.toWeakDualBCF ⟨ν₂, h12.2, rfl⟩
      ⟨a, b, ha, hb, hab, hcomb⟩
  · rintro ⟨μ, ⟨hμ_max, hμ_erg⟩, rfl⟩
    refine ⟨⟨μ, hμ_max, rfl⟩, ?_⟩
    rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ hseg
    have hμ_ext := (mem_ergodicProbMeasures_iff_mem_extremePoints.mp hμ_erg).2
    exact hμ_ext ⟨ν₁, hν₁.1, rfl⟩ ⟨ν₂, hν₂.1, rfl⟩ hseg

/-- **Morris Proposition A.5 (Existence of Ergodic Maximizers)**: for nonempty compact `X`,
every continuous transformation `T` and subadditive usc sequence `f` admits at least one ergodic
maximizing probability measure. -/
theorem nonempty_ergodicProbMeasures_inter_maximizingMeasures [Nonempty X] {T : X → X}
    (hT : Continuous T) {f : ℕ → X → EReal} (hf_sub : IsSubadditiveSeq T f)
    (hf_usc : ∀ n, 1 ≤ n → UpperSemicontinuous (f n) ∧ ∀ x, f n x ≠ ⊤) :
    (maximizingMeasures T f ∩ ergodicProbMeasures T).Nonempty := by
  let : LocallyConvexSpace ℝ (WeakDual ℝ (X →ᵇ ℝ)) := weakDual_locallyConvexSpace (X →ᵇ ℝ)
  have hcomp : IsCompact (ProbabilityMeasure.toWeakDualBCF '' maximizingMeasures T f) :=
    (isCompact_maximizingMeasures hT hf_usc).image continuous_toWeakDualBCF
  have hne : (ProbabilityMeasure.toWeakDualBCF '' maximizingMeasures T f).Nonempty :=
    (nonempty_maximizingMeasures hT hf_usc).image _
  obtain ⟨y, hy⟩ := hcomp.extremePoints_nonempty hne
  rw [extremePoints_maximizingMeasures_eq_inter_ergodic hf_sub hf_usc] at hy
  obtain ⟨μ, hμ, _⟩ := hy
  exact ⟨μ, hμ⟩

end MinimaxAndFaces

end Dynamics
