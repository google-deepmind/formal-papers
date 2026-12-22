module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap

/-!
# Metric-Entropy Kolmogorov–Chentsov Moment Chaining and Tightness

Quantitative multi-dimensional Kolmogorov–Chentsov $L^p$ Hölder seminorm, $L^p$ supremum,
Bochner-integral, high-probability equicontinuity, and $C(T, F)$-tightness theorems for continuous
stochastic processes indexed by compact subsets `T : Set E` of an arbitrary finite-dimensional real
normed space `E` of dimension `d = Module.finrank ℝ E`.

Under the sharp supercritical moment condition `q > d` (`1 ≤ p`, `0 < γ < (q - d) / p`), dyadic
maximal separated nets of `T` controlled via Haar volume-packing bounds yield explicit,
universe-polymorphic constants `metricKolmogorovHolderConst` and `metricKolmogorovSupConst`
depending only on `T`, `p`, `q`, `γ` (and `E`). Combining the resulting quantitative Hölder moment
bound with `TauCeti.isTightMeasureSet_of_map_eval_of_continuity_modulus` establishes tightness of
families of laws on `C(T, F)` for any finite-dimensional real normed target `F`. A random linear
Gaussian field on the closed unit ball in `ℝ²` witnesses non-vacuity, and a continuous ramp family
on `[0, 1]` establishes sharpness of both the Hölder moment bound and $C(T, F)$-tightness at the
critical exponent `q = d`.

## Main declarations

* `ProbabilityTheory.metricKolmogorovHolderConst`,
  `ProbabilityTheory.metricKolmogorovHolderConst_def`,
  `ProbabilityTheory.metricKolmogorovSupConst`,
  `ProbabilityTheory.metricKolmogorovSupConst_def`.
* `ProbabilityTheory.lintegral_iSup_holder_edist_rpow_le_of_kolmogorov`,
  `ProbabilityTheory.lintegral_iSup_edist_rpow_le_of_kolmogorov`,
  `ProbabilityTheory.integrable_sSup_dist_rpow_of_kolmogorov`,
  `ProbabilityTheory.integral_sSup_dist_rpow_le_of_kolmogorov`,
  `ProbabilityTheory.integral_sSup_dist_pow_le_of_kolmogorov`.
* `ProbabilityTheory.exists_holder_and_norm_bound_prob_ge_of_kolmogorov`,
  `ProbabilityTheory.isTightMeasureSet_continuousMap_of_kolmogorov`.
* `ProbabilityTheory.exists_metricKolmogorovChentsov_witness`,
  `ProbabilityTheory.exists_kolmogorov_critical_holder_gt`,
  `ProbabilityTheory.exists_kolmogorov_critical_not_isTightMeasureSet`.

## References

* Boris Hanin, *Random Neural Networks in the Infinite Width Limit as Gaussian Processes*,
  arXiv:2107.01562 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Explicit Metric-Entropy Chaining Constants -/

section Constants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit metric-entropy chaining constant bounding the `p`-th lower Lebesgue integral of the
`γ`-Hölder seminorm of a continuous process on a compact subset `T` of a finite-dimensional real
normed space `E` under a `(p, q)`-Kolmogorov increment bound. -/
noncomputable def metricKolmogorovHolderConst (T : Set E) (p q γ : ℝ) : ℝ≥0 :=
  Real.toNNReal (((3 * (2 : ℝ) ^ γ) /
    (1 - (2 : ℝ) ^ (-((q - (Module.finrank ℝ E : ℝ)) / p - γ)))) ^ p *
    (2 * (21 : ℝ) ^ Module.finrank ℝ E * (3 : ℝ) ^ q * Metric.diam T ^ (q - γ * p)))

/-- Definitional equation for `metricKolmogorovHolderConst`. -/
lemma metricKolmogorovHolderConst_def (T : Set E) (p q γ : ℝ) :
    metricKolmogorovHolderConst T p q γ =
      Real.toNNReal (((3 * (2 : ℝ) ^ γ) /
        (1 - (2 : ℝ) ^ (-((q - (Module.finrank ℝ E : ℝ)) / p - γ)))) ^ p *
        (2 * (21 : ℝ) ^ Module.finrank ℝ E * (3 : ℝ) ^ q * Metric.diam T ^ (q - γ * p))) := by rfl

/-- Explicit metric-entropy chaining constant bounding the `p`-th moment of the supremum
displacement `⨆ t : T, edist (X ω t) (X ω t₀)` on a compact subset `T` of a finite-dimensional
real normed space `E` under a `(p, q)`-Kolmogorov increment bound. -/
noncomputable def metricKolmogorovSupConst (T : Set E) (p q : ℝ) : ℝ≥0 :=
  Real.toNNReal (Metric.diam T ^ ((q - (Module.finrank ℝ E : ℝ)) / 2)) *
    metricKolmogorovHolderConst T p q ((q - (Module.finrank ℝ E : ℝ)) / (2 * p))

/-- Definitional equation for `metricKolmogorovSupConst`. -/
lemma metricKolmogorovSupConst_def (T : Set E) (p q : ℝ) :
    metricKolmogorovSupConst T p q =
      Real.toNNReal (Metric.diam T ^ ((q - (Module.finrank ℝ E : ℝ)) / 2)) *
        metricKolmogorovHolderConst T p q ((q - (Module.finrank ℝ E : ℝ)) / (2 * p)) := by rfl

end Constants

/-! ### 2. Private Packing, Minkowski, Chaining, and Measurability Helpers -/

section Helpers

private lemma packingNumber_le_of_subset_closedBall_center {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E} {A : Set E} {R : ℝ} (hR : 0 ≤ R) (hA : A ⊆ Metric.closedBall u R)
    {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.packingNumber ε A ≤
      (Nat.floor ((2 * R / (ε : ℝ) + 1) ^ Module.finrank ℝ E) : ℕ∞) := by
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hbound : (Metric.packingNumber ε A : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 * R / (ε : ℝ) + 1) ^ Module.finrank ℝ E) := by
    refine (TauCeti.packingNumber_le_of_subset_closedBall (r := ⟨R, hR⟩) hA).trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_one, add_comm, ENNReal.ofReal_div_of_pos hεR,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_eq_coe_nnreal hR]
    rfl
  cases hp : Metric.packingNumber ε A with
  | top => simp [hp] at hbound
  | coe n =>
    rw [hp, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hbound
    exact Nat.cast_le.mpr (Nat.le_floor hbound)

private lemma lintegral_tsum_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (hp : 1 ≤ p) {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    (∫⁻ ω, (∑' n, f n ω) ^ p ∂P) ^ (1 / p) ≤
      ∑' n, (∫⁻ ω, f n ω ^ p ∂P) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp_pos
  have hfin : ∀ N : ℕ,
      (∫⁻ ω, (∑ n ∈ Finset.range N, f n ω) ^ p ∂P) ^ (1 / p) ≤
        ∑ n ∈ Finset.range N, (∫⁻ ω, f n ω ^ p ∂P) ^ (1 / p) := by
    intro N; induction N with
    | zero => simp [hp_pos]
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      have hmeas_sum : Measurable fun ω ↦ ∑ n ∈ Finset.range N, f n ω :=
        Finset.measurable_sum _ fun n _ ↦ hf n
      exact (ENNReal.lintegral_Lp_add_le hmeas_sum.aemeasurable (hf N).aemeasurable hp).trans
        (add_le_add ih le_rfl)
  have htsum : ∀ ω, (∑' n, f n ω) ^ p = ⨆ N : ℕ, (∑ n ∈ Finset.range N, f n ω) ^ p :=
    fun ω ↦ by rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hp_pos]
  simp_rw [htsum]
  have hmono : Monotone fun N : ℕ ↦ fun ω ↦ (∑ n ∈ Finset.range N, f n ω) ^ p := fun _ _ hmn ω ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hp_pos.le
  rw [lintegral_iSup (fun N ↦ (Finset.measurable_sum _ fun n _ ↦ hf n).pow_const p) hmono,
    ENNReal.iSup_rpow_of_pos hinv_pos, ENNReal.tsum_eq_iSup_nat]
  exact iSup_mono hfin

private lemma exists_nat_two_pow_bracket_diam {D δ : ℝ} (hD : 0 < D) (hδ0 : 0 < δ)
    (hδD : δ ≤ D) :
    ∃ k : ℕ, D / (2 : ℝ) ^ (k + 1) < δ ∧ δ ≤ D / (2 : ℝ) ^ k := by
  let k : ℕ := Nat.log 2 ⌊D / δ⌋₊
  have hfl_ne : ⌊D / δ⌋₊ ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (Nat.floor_pos.mpr ((one_le_div hδ0).mpr hδD))
  refine ⟨k, ?_, ?_⟩
  · have hlt : D / δ < (2 : ℝ) ^ (k + 1) := (Nat.lt_floor_add_one (D / δ)).trans_le
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two ⌊D / δ⌋₊))
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hδ0).mp hlt]
  · have hle : (2 : ℝ) ^ k ≤ D / δ := by
      have h1 : ((2 ^ k : ℕ) : ℝ) ≤ D / δ :=
        (by exact_mod_cast Nat.pow_log_le_self 2 hfl_ne : ((2 ^ k : ℕ) : ℝ) ≤ ⌊D / δ⌋₊).trans
          (Nat.floor_le (div_nonneg hD.le hδ0.le))
      simpa using h1
    rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ hδ0).mp hle]

private lemma edist_le_tsum_of_tendsto_chain {F : Type*} [PseudoMetricSpace F]
    {u : ℕ → F} {x : F} (hlim : Tendsto u atTop (𝓝 x)) (k : ℕ) :
    edist (u k) x ≤ ∑' j : ℕ, edist (u (k + j)) (u (k + j + 1)) := by
  have hstep : ∀ n : ℕ,
      edist (u k) (u (k + n)) ≤ ∑ j ∈ Finset.range n, edist (u (k + j)) (u (k + j + 1)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc edist (u k) (u (k + (n + 1)))
          ≤ edist (u k) (u (k + n)) + edist (u (k + n)) (u (k + n + 1)) := by
            simpa only [Nat.add_assoc] using edist_triangle (u k) (u (k + n)) (u (k + n + 1))
        _ ≤ _ := add_le_add ih le_rfl
  have hshift : Tendsto (fun n ↦ k + n) atTop atTop :=
    (tendsto_add_atTop_nat k).congr fun n ↦ Nat.add_comm n k
  have htend : Tendsto (fun n ↦ edist (u k) (u (k + n))) atTop (𝓝 (edist (u k) x)) :=
    (continuous_const.edist continuous_id).continuousAt.tendsto.comp (hlim.comp hshift)
  exact le_of_tendsto htend (Eventually.of_forall fun n ↦ (hstep n).trans (sum_le_tsum _))

private lemma iSup_edist_eq_countable_dense {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {T : Set E} {Q : Set T} (hQ_dense : Dense Q) (f : C(T, F)) (t₀ : T) :
    (⨆ t : T, edist (f t) (f t₀)) = ⨆ q : Q, edist (f q.val) (f t₀) := by
  refine le_antisymm (iSup_le fun t ↦ ?_)
    (iSup_le fun q ↦ le_iSup (fun t : T ↦ edist (f t) (f t₀)) q.val)
  obtain ⟨u, huQ, hulim⟩ := mem_closure_iff_seq_limit.mp (hQ_dense t)
  exact le_of_tendsto ((f.continuous.edist continuous_const).continuousAt.tendsto.comp hulim)
    (Eventually.of_forall fun n ↦ le_iSup (fun q : Q ↦ edist (f q.val) (f t₀)) ⟨u n, huQ n⟩)

private lemma iSup_holder_edist_eq_countable_dense {E F : Type*}
    [MetricSpace E] [PseudoMetricSpace F]
    {T : Set E} {Q : Set T} (hQ_dense : Dense Q) (f : C(T, F)) {γ : ℝ} (hγ : 0 < γ) :
    (⨆ (s : T) (t : T) (_ : s ≠ t), edist (f s) (f t) / edist s t ^ γ) =
      ⨆ (s : Q) (t : Q) (_ : s ≠ t), edist (f s.val) (f t.val) / edist s.val t.val ^ γ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun hst ↦ ?_
    obtain ⟨u, huQ, hulim⟩ := mem_closure_iff_seq_limit.mp (hQ_dense s)
    obtain ⟨v, hvQ, hvlim⟩ := mem_closure_iff_seq_limit.mp (hQ_dense t)
    have hpair : Tendsto (fun n ↦ (u n, v n)) atTop (𝓝 (s, t)) := hulim.prodMk_nhds hvlim
    have hnum : Tendsto (fun n ↦ edist (f (u n)) (f (v n))) atTop (𝓝 (edist (f s) (f t))) :=
      ((f.continuous.comp continuous_fst).edist
        (f.continuous.comp continuous_snd)).continuousAt.tendsto.comp hpair
    have hden : Tendsto (fun n ↦ edist (u n) (v n) ^ γ) atTop (𝓝 (edist s t ^ γ)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp
        ((continuous_fst.edist continuous_snd).continuousAt.tendsto.comp hpair)
    have hdiv := ENNReal.Tendsto.div hnum
      (Or.inr (ENNReal.rpow_pos (edist_pos.mpr hst) (edist_ne_top s t)).ne')
      hden (Or.inl (ENNReal.rpow_ne_top_of_nonneg hγ.le (edist_ne_top s t)))
    refine le_of_tendsto hdiv ?_
    filter_upwards [hpair.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hst)] with n hne
    have hneQ : (⟨u n, huQ n⟩ : Q) ≠ ⟨v n, hvQ n⟩ := fun h ↦ hne (congrArg Subtype.val h)
    exact le_iSup_of_le ⟨u n, huQ n⟩ (le_iSup_of_le ⟨v n, hvQ n⟩ (le_iSup_of_le hneQ le_rfl))
  · refine iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun hst ↦
      le_iSup_of_le s.val (le_iSup_of_le t.val (le_iSup_of_le (fun h ↦ hst (Subtype.ext h)) le_rfl))

private lemma measurable_iSup_edist_of_continuous {E F Ω : Type*}
    [PseudoMetricSpace E] [SecondCountableTopology E] [PseudoMetricSpace F] [MeasurableSpace Ω]
    {T : Set E} {X : Ω → C(T, F)}
    (hmeas : ∀ s t : T, Measurable fun ω ↦ edist (X ω s) (X ω t)) (t₀ : T) :
    Measurable fun ω ↦ ⨆ t : T, edist (X ω t) (X ω t₀) := by
  obtain ⟨Q, hQ_count, hQ_dense⟩ := TopologicalSpace.exists_countable_dense T
  have _ : Countable Q := hQ_count.to_subtype
  rw [show (fun ω ↦ ⨆ t : T, edist (X ω t) (X ω t₀)) = fun ω ↦ ⨆ q : Q, edist (X ω q.val) (X ω t₀)
    from funext fun ω ↦ iSup_edist_eq_countable_dense hQ_dense (X ω) t₀]
  exact Measurable.iSup fun q ↦ hmeas q.val t₀

private lemma measurable_iSup_holder_edist_of_continuous {E F Ω : Type*}
    [MetricSpace E] [SecondCountableTopology E] [PseudoMetricSpace F] [MeasurableSpace Ω]
    {T : Set E} {X : Ω → C(T, F)}
    (hmeas : ∀ s t : T, Measurable fun ω ↦ edist (X ω s) (X ω t)) {γ : ℝ} (hγ : 0 < γ) :
    Measurable fun ω ↦ ⨆ (s : T) (t : T) (_ : s ≠ t), edist (X ω s) (X ω t) / edist s t ^ γ := by
  obtain ⟨Q, hQ_count, hQ_dense⟩ := TopologicalSpace.exists_countable_dense T
  have _ : Countable Q := hQ_count.to_subtype
  rw [show (fun ω ↦ ⨆ (s : T) (t : T) (_ : s ≠ t), edist (X ω s) (X ω t) / edist s t ^ γ) =
    fun ω ↦ ⨆ (s : Q) (t : Q) (_ : s ≠ t), edist (X ω s.val) (X ω t.val) / edist s.val t.val ^ γ
    from funext fun ω ↦ iSup_holder_edist_eq_countable_dense hQ_dense (X ω) hγ]
  exact Measurable.iSup fun s ↦ Measurable.iSup fun t ↦ Measurable.iSup fun _ ↦
    (hmeas s.val t.val).div_const _

private lemma sSup_range_dist_eq_toReal_and_ofReal {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F] {T : Set E} (hT : IsCompact T)
    (f : C(T, F)) (t₀ : T) :
    sSup (Set.range fun t : T ↦ dist (f t) (f t₀)) = (⨆ t : T, edist (f t) (f t₀)).toReal ∧
      ENNReal.ofReal (sSup (Set.range fun t : T ↦ dist (f t) (f t₀))) =
        ⨆ t : T, edist (f t) (f t₀) := by
  have _ : CompactSpace T := isCompact_iff_compactSpace.mp hT
  have _ : Nonempty T := ⟨t₀⟩
  obtain ⟨t_max, -, ht_max⟩ := isCompact_univ.exists_isMaxOn ⟨t₀, Set.mem_univ t₀⟩
    (f.continuous.dist continuous_const).continuousOn
  have hle : ∀ t : T, dist (f t) (f t₀) ≤ dist (f t_max) (f t₀) := fun t ↦ ht_max (Set.mem_univ t)
  have hsSup : sSup (Set.range fun t : T ↦ dist (f t) (f t₀)) = dist (f t_max) (f t₀) :=
    le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hle t))
      (le_csSup ⟨dist (f t_max) (f t₀), by rintro _ ⟨t, rfl⟩; exact hle t⟩ ⟨t_max, rfl⟩)
  have hiSup : (⨆ t : T, edist (f t) (f t₀)) = edist (f t_max) (f t₀) :=
    le_antisymm (iSup_le fun t ↦ by
      rw [edist_dist, edist_dist]; exact ENNReal.ofReal_le_ofReal (hle t))
      (le_iSup (fun t : T ↦ edist (f t) (f t₀)) t_max)
  exact ⟨by rw [hsSup, hiSup, edist_dist, ENNReal.toReal_ofReal dist_nonneg],
    by rw [hsSup, hiSup, edist_dist]⟩

private lemma card_filter_dist_le_of_isSeparated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U V : Finset E} {ε : ℝ≥0} (hε : 0 < ε)
    (hVsep : Metric.IsSeparated ε (V : Set E)) (c : ℝ) (hc : 0 ≤ c) :
    ((U ×ˢ V).filter fun uv ↦ dist uv.1 uv.2 ≤ c * (ε : ℝ)).card ≤
      U.card * Nat.floor ((2 * c + 1) ^ Module.finrank ℝ E) := by
  classical
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hfiber : ∀ u ∈ U, (V.filter fun v ↦ dist u v ≤ c * (ε : ℝ)).card ≤
      Nat.floor ((2 * c + 1) ^ Module.finrank ℝ E) := fun u _ ↦ by
    set F_u : Finset E := V.filter fun v ↦ dist u v ≤ c * (ε : ℝ)
    have hF_sub : (F_u : Set E) ⊆ Metric.closedBall u (c * (ε : ℝ)) := fun v hv ↦ by
      rw [Metric.mem_closedBall, dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    have hF_sep : Metric.IsSeparated ε (F_u : Set E) :=
      hVsep.mono fun v hv ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    have henc : ((F_u.card : ℕ) : ℕ∞) ≤
        (Nat.floor ((2 * (c * (ε : ℝ)) / (ε : ℝ) + 1) ^ Module.finrank ℝ E) : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (hF_sep.encard_le_packingNumber Set.Subset.rfl).trans
        (packingNumber_le_of_subset_closedBall_center (mul_nonneg hc hεR.le) hF_sub hε)
    rw [show 2 * (c * (ε : ℝ)) / (ε : ℝ) + 1 = 2 * c + 1 by
      rw [← mul_assoc, mul_div_cancel_right₀ _ hεR.ne']] at henc
    exact Nat.cast_le.mp henc
  have hbiUnion : (U ×ˢ V).filter (fun uv ↦ dist uv.1 uv.2 ≤ c * (ε : ℝ)) =
      U.biUnion fun u ↦ (V.filter fun v ↦ dist u v ≤ c * (ε : ℝ)).image (fun v ↦ (u, v)) := by
    ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨⟨hu, hv⟩, hd⟩ ↦ ⟨u, hu, v, ⟨hv, hd⟩, rfl, rfl⟩,
      fun ⟨_, hu, _, ⟨hv, hd⟩, h1, h2⟩ ↦ ⟨⟨h1 ▸ hu, h2 ▸ hv⟩, h1 ▸ h2 ▸ hd⟩⟩
  rw [hbiUnion]
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun u hu ↦
    Finset.card_image_le.trans (hfiber u hu)).trans_eq (by rw [Finset.sum_const, smul_eq_mul]))

private lemma exists_dyadic_net_edges {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} (hT : IsCompact T) (hDpos : 0 < Metric.diam T) :
    ∃ (π : ℕ → T → T) (G : ℕ → Finset (E × E)),
      (∀ t : T, Tendsto (fun m ↦ π m t) atTop (𝓝 t)) ∧
      (∀ m, (G m).card ≤ 2 * 21 ^ Module.finrank ℝ E * 2 ^ (Module.finrank ℝ E * m)) ∧
      (∀ m, ∀ e ∈ G m, e.1 ∈ T ∧ e.2 ∈ T ∧ dist e.1 e.2 ≤ 3 * Metric.diam T / (2 : ℝ) ^ m) ∧
      (∀ m (x : T), ((π m x : E), (π (m + 1) x : E)) ∈ G m) ∧
      (∀ k (s t : T), dist s t ≤ Metric.diam T / (2 : ℝ) ^ k →
        ((π k s : E), (π k t : E)) ∈ G k) := by
  classical
  have hTne : T.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.diam_empty] at hDpos
    exact lt_irrefl 0 hDpos
  set d : ℕ := Module.finrank ℝ E; set D : ℝ := Metric.diam T
  have hDpos' : 0 < D := hDpos
  obtain ⟨t₀, ht₀⟩ := hTne
  have hTsub : T ⊆ Metric.closedBall t₀ D := fun x hx ↦
    Metric.mem_closedBall.mpr (Metric.dist_le_diam_of_mem hT.isBounded hx ht₀)
  let r : ℕ → ℝ≥0 := fun m ↦ ⟨D / (2 : ℝ) ^ m, by positivity⟩
  have hr_pos : ∀ m, 0 < r m := fun m ↦
    NNReal.coe_pos.mp (by positivity : (0 : ℝ) < D / (2 : ℝ) ^ m)
  have hpack_le : ∀ m, Metric.packingNumber (r m) T ≤ ((3 ^ d * 2 ^ (d * m) : ℕ) : ℕ∞) := fun m ↦ by
    refine (packingNumber_le_of_subset_closedBall_center hDpos'.le hTsub (hr_pos m)).trans
      (Nat.cast_le.mpr (Nat.floor_le_of_le ?_))
    have harg : 2 * D / (r m : ℝ) + 1 ≤ 3 * (2 : ℝ) ^ m := by
      have h1 : 2 * D / (D / (2 : ℝ) ^ m) = 2 * (2 : ℝ) ^ m := by field_simp [hDpos'.ne']
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
      change 2 * D / (D / (2 : ℝ) ^ m) + 1 ≤ 3 * (2 : ℝ) ^ m; linarith
    calc (2 * D / (r m : ℝ) + 1) ^ d ≤ (3 * (2 : ℝ) ^ m) ^ d :=
          pow_le_pow_left₀ (by positivity) harg d
      _ = ((3 ^ d * 2 ^ (d * m) : ℕ) : ℝ) := by
          rw [mul_pow, ← pow_mul]; push_cast; rw [mul_comm m d]
  have hpack_ntop : ∀ m, Metric.packingNumber (r m) T ≠ ⊤ := fun m ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hpack_le m)
  let S : ℕ → Set E := fun m ↦ Metric.maximalSeparatedSet (r m) T
  have hS_cov : ∀ m, Metric.IsCover (r m) T (S m) := fun m ↦
    Metric.isCover_maximalSeparatedSet (hpack_ntop m)
  have hS_fin : ∀ m, (S m).Finite := fun m ↦ Set.encard_ne_top_iff.mp
    ((Metric.encard_maximalSeparatedSet (hpack_ntop m)).symm ▸ hpack_ntop m)
  let Sf : ℕ → Finset E := fun m ↦ (hS_fin m).toFinset
  have hSf_coe : ∀ m, (Sf m : Set E) = S m := fun m ↦ (hS_fin m).coe_toFinset
  have hSf_card : ∀ m, (Sf m).card ≤ 3 ^ d * 2 ^ (d * m) := fun m ↦ Nat.cast_le.mp <| by
    rw [← Set.encard_coe_eq_coe_finsetCard, hSf_coe m,
      Metric.encard_maximalSeparatedSet (hpack_ntop m)]
    exact hpack_le m
  let π : ℕ → T → T := fun m t ↦
    ⟨(hS_cov m t.property).choose, Metric.maximalSeparatedSet_subset
        (hS_cov m t.property).choose_spec.1⟩
  have hπ_mem : ∀ m (t : T), (π m t : E) ∈ Sf m := fun m t ↦
    (hS_fin m).mem_toFinset.mpr (hS_cov m t.property).choose_spec.1
  have hπ_dist : ∀ m (t : T), dist t (π m t) ≤ D / (2 : ℝ) ^ m := fun m t ↦ by
    have hed : edist t.val (π m t).val ≤ (r m : ℝ≥0∞) := (hS_cov m t.property).choose_spec.2
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (r m).coe_nonneg).mp hed
  let E_edge : ℕ → Finset (E × E) := fun m ↦
    (Sf m ×ˢ Sf (m + 1)).filter fun uv ↦ dist uv.1 uv.2 ≤ 3 * (r (m + 1) : ℝ)
  let F_edge : ℕ → Finset (E × E) := fun m ↦
    (Sf m ×ˢ Sf m).filter fun uv ↦ dist uv.1 uv.2 ≤ 3 * (r m : ℝ)
  have hfl7 : Nat.floor ((2 * (3 : ℝ) + 1) ^ d) = 7 ^ d := by
    rw [show (2 * (3 : ℝ) + 1) ^ d = ((7 ^ d : ℕ) : ℝ) by norm_num]; exact Nat.floor_natCast _
  have hcard_mul : ∀ m (V : Finset E) (ε : ℝ≥0) (hε : 0 < ε),
      Metric.IsSeparated ε (V : Set E) →
      ((Sf m ×ˢ V).filter fun uv ↦ dist uv.1 uv.2 ≤ 3 * (ε : ℝ)).card ≤ 21 ^ d * 2 ^ (d * m) :=
    fun m V ε hε hV ↦ by
      have h1 := card_filter_dist_le_of_isSeparated (U := Sf m) hε hV 3 (by norm_num)
      rw [hfl7] at h1
      calc _ ≤ (3 ^ d * 2 ^ (d * m)) * 7 ^ d := h1.trans (Nat.mul_le_mul_right _ (hSf_card m))
        _ = 21 ^ d * 2 ^ (d * m) := by
          rw [mul_right_comm, ← mul_pow]; norm_num
  refine ⟨π, fun m ↦ E_edge m ∪ F_edge m, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; rw [Metric.tendsto_atTop]; intro ε hε
    have hpow : Tendsto (fun m : ℕ ↦ D * ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N, fun m hm ↦ ?_⟩
    have h2 := hN m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact (by rw [dist_comm, inv_pow, ← div_eq_mul_inv]; exact hπ_dist m t :
      dist (π m t) t ≤ D * ((2 : ℝ)⁻¹) ^ m).trans_lt h2
  · intro m
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add
      (hcard_mul m _ _ (hr_pos (m + 1)) (hSf_coe (m + 1) ▸ Metric.isSeparated_maximalSeparatedSet))
      (hcard_mul m _ _ (hr_pos m) (hSf_coe m ▸ Metric.isSeparated_maximalSeparatedSet))).trans_eq
      (by ring))
  · intro m e he
    rcases Finset.mem_union.mp he with hE | hF
    · have hp := Finset.mem_product.mp (Finset.mem_filter.mp hE).1
      have hd : dist e.1 e.2 ≤ 3 * (D / (2 : ℝ) ^ (m + 1)) := (Finset.mem_filter.mp hE).2
      refine ⟨Metric.maximalSeparatedSet_subset (hSf_coe m ▸ Finset.mem_coe.mpr hp.1),
        Metric.maximalSeparatedSet_subset (hSf_coe (m + 1) ▸ Finset.mem_coe.mpr hp.2),
        hd.trans ?_⟩
      rw [pow_succ, mul_div_assoc']
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_right (by positivity) one_le_two)
    · have hp := Finset.mem_product.mp (Finset.mem_filter.mp hF).1
      have hd : dist e.1 e.2 ≤ 3 * (D / (2 : ℝ) ^ m) := (Finset.mem_filter.mp hF).2
      exact ⟨Metric.maximalSeparatedSet_subset (hSf_coe m ▸ Finset.mem_coe.mpr hp.1),
        Metric.maximalSeparatedSet_subset (hSf_coe m ▸ Finset.mem_coe.mpr hp.2),
        by linarith [mul_div_assoc' (3 : ℝ) D ((2 : ℝ) ^ m)]⟩
  · intro m x
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hπ_mem m x, hπ_mem (m + 1) x⟩, ?_⟩)
    change dist (π m x) (π (m + 1) x) ≤ 3 * (D / (2 : ℝ) ^ (m + 1))
    have h1 : dist (π m x) x ≤ D / (2 : ℝ) ^ m := by rw [dist_comm]; exact hπ_dist m x
    have h2 : dist x (π (m + 1) x) ≤ D / (2 : ℝ) ^ (m + 1) := hπ_dist (m + 1) x
    have hsum : D / (2 : ℝ) ^ m + D / (2 : ℝ) ^ (m + 1) = 3 * (D / (2 : ℝ) ^ (m + 1)) := by
      rw [pow_succ]; field_simp; ring
    linarith [dist_triangle (π m x) x (π (m + 1) x)]
  · intro k s t hst
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hπ_mem k s, hπ_mem k t⟩, ?_⟩)
    change dist (π k s) (π k t) ≤ 3 * (D / (2 : ℝ) ^ k)
    have h1 : dist (π k s) s ≤ D / (2 : ℝ) ^ k := by rw [dist_comm]; exact hπ_dist k s
    have h2 : dist t (π k t) ≤ D / (2 : ℝ) ^ k := hπ_dist k t
    linarith [dist_triangle (π k s) s (π k t), dist_triangle s t (π k t)]

private lemma ofReal_div_le_ofReal {a b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (h : a ≤ c * b) :
    ENNReal.ofReal a / ENNReal.ofReal b ≤ ENNReal.ofReal c := by
  rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hb).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

private lemma holder_iSup_le_of_dyadic_net {E F : Type*} [MetricSpace E] [PseudoMetricSpace F]
    {T : Set E} (hT : IsCompact T) (hDpos : 0 < Metric.diam T) {γ : ℝ} (hγ0 : 0 < γ)
    {π : ℕ → T → T} {G : ℕ → Finset (E × E)}
    (hπ_lim : ∀ t : T, Tendsto (fun m ↦ π m t) atTop (𝓝 t))
    (hG_T : ∀ m, ∀ e ∈ G m, e.1 ∈ T ∧ e.2 ∈ T)
    (hstep : ∀ m (x : T), ((π m x : E), (π (m + 1) x : E)) ∈ G m)
    (hcross : ∀ k (s t : T), dist s t ≤ Metric.diam T / (2 : ℝ) ^ k →
      ((π k s : E), (π k t : E)) ∈ G k)
    (f : C(T, F)) :
    (⨆ (s : T) (t : T) (_ : s ≠ t), edist (f s) (f t) / edist s t ^ γ) ≤
      ENNReal.ofReal (3 * (2 : ℝ) ^ γ / Metric.diam T ^ γ) *
        ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (γ * (m : ℝ))) *
          ⨆ e : G m, edist (f ⟨e.val.1, (hG_T m e.val e.property).1⟩) (f ⟨e.val.2,
              (hG_T m e.val e.property).2⟩) := by
  set D : ℝ := Metric.diam T
  have hDpos' : 0 < D := hDpos
  let M_s (m : ℕ) : ℝ≥0∞ :=
    ⨆ e : G m, edist (f ⟨e.val.1, (hG_T m e.val e.property).1⟩) (f ⟨e.val.2,
        (hG_T m e.val e.property).2⟩)
  let w (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (γ * (m : ℝ)))
  let S_γ : ℝ≥0∞ := ∑' m : ℕ, w m * M_s m
  have htail : ∀ (k : ℕ) (x : T),
      edist (f (π k x)) (f x) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(γ * (k : ℝ)))) * S_γ := fun k x ↦ by
    refine (edist_le_tsum_of_tendsto_chain
      (f.continuous.continuousAt.tendsto.comp (hπ_lim x)) k).trans ?_
    have hterm : ∀ j : ℕ, edist (f (π (k + j) x)) (f (π (k + j + 1) x)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(γ * (k : ℝ)))) * (w (k + j) * M_s (k + j)) := fun j ↦ by
      have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(γ * (k : ℝ)))) * w (k + j) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
          ← Real.rpow_add zero_lt_two]
        refine ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two ?_)
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      rw [← mul_assoc]
      exact (one_mul _).symm.trans_le (mul_le_mul' h1_le (le_iSup (fun e : G (k + j) ↦
        edist (f ⟨e.val.1, (hG_T (k + j) e.val e.property).1⟩) (f ⟨e.val.2, (hG_T (k +
            j) e.val e.property).2⟩))
        ⟨_, hstep (k + j) x⟩))
    exact ((tsum_le_tsum hterm).trans_eq ENNReal.tsum_mul_left).trans (by
      gcongr; exact tsum_comp_le_tsum_of_injective (add_right_injective k) (fun m ↦ w m * M_s m))
  refine iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun hst ↦ ?_
  have hdist_pos : 0 < dist s t := dist_pos.mpr hst
  obtain ⟨k, hk_lo, hk_hi⟩ := exists_nat_two_pow_bracket_diam hDpos' hdist_pos
    (Metric.dist_le_diam_of_mem hT.isBounded s.property t.property)
  have hmid : edist (f (π k s)) (f (π k t)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(γ * (k : ℝ)))) * S_γ := by
    have hcancel : ENNReal.ofReal ((2 : ℝ) ^ (-(γ * (k : ℝ)))) * w k = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), ← Real.rpow_add zero_lt_two,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    calc edist (f (π k s)) (f (π k t)) ≤ M_s k := le_iSup (fun e : G k ↦
          edist (f ⟨e.val.1, (hG_T k e.val e.property).1⟩) (f ⟨e.val.2,
              (hG_T k e.val e.property).2⟩))
          ⟨_, hcross k s t hk_hi⟩
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(γ * (k : ℝ)))) * (w k * M_s k) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(γ * (k : ℝ)))) * S_γ := by
          gcongr; exact le_tsum (f := fun m ↦ w m * M_s m) k
  have hed_le : edist (f s) (f t) ≤ ENNReal.ofReal (3 * (2 : ℝ) ^ (-(γ * (k : ℝ)))) * S_γ := by
    have htri : edist (f s) (f t) ≤
        edist (f (π k s)) (f s) + edist (f (π k s)) (f (π k t)) + edist (f (π k t)) (f t) := by
      rw [add_assoc, edist_comm (f (π k s)) (f s)]
      exact (edist_triangle _ (f (π k s)) _).trans (add_le_add le_rfl (edist_triangle _ _ _))
    calc edist (f s) (f t) ≤ (3 : ℝ≥0∞) * (ENNReal.ofReal ((2 : ℝ) ^ (-(γ * (k : ℝ)))) * S_γ) :=
          (htri.trans (add_le_add (add_le_add (htail k s) hmid) (htail k t))).trans_eq (by ring)
      _ = ENNReal.ofReal (3 * (2 : ℝ) ^ (-(γ * (k : ℝ)))) * S_γ := by
          rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hscale : 3 * (2 : ℝ) ^ (-(γ * (k : ℝ))) ≤ 3 * (2 : ℝ) ^ γ / D ^ γ * (dist s t) ^ γ := by
    have hr1 : (D / (2 : ℝ) ^ (k + 1)) ^ γ ≤ (dist s t) ^ γ :=
      Real.rpow_le_rpow (by positivity) hk_lo.le hγ0.le
    rw [Real.div_rpow hDpos'.le (by positivity), ← Real.rpow_natCast (2 : ℝ) (k + 1),
      ← Real.rpow_mul zero_le_two] at hr1
    have hstep_eq : (2 : ℝ) ^ (-(γ * (k : ℝ))) =
        (2 : ℝ) ^ γ / D ^ γ * (D ^ γ / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γ)) := by
      have hpow_eq : (2 : ℝ) ^ γ * ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * γ))⁻¹ =
          (2 : ℝ) ^ (-(γ * (k : ℝ))) := by
        rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
      rw [div_mul_div_comm, mul_comm ((2 : ℝ) ^ γ) (D ^ γ),
        mul_div_mul_left _ _ (Real.rpow_pos_of_pos hDpos' γ).ne', div_eq_mul_inv, hpow_eq]
    calc 3 * (2 : ℝ) ^ (-(γ * (k : ℝ)))
        ≤ 3 * ((2 : ℝ) ^ γ / D ^ γ * (dist s t) ^ γ) := by rw [hstep_eq]; gcongr
      _ = 3 * (2 : ℝ) ^ γ / D ^ γ * (dist s t) ^ γ := by ring
  have hdiv_le : ENNReal.ofReal (3 * (2 : ℝ) ^ (-(γ * (k : ℝ)))) / edist s t ^ γ ≤
      ENNReal.ofReal (3 * (2 : ℝ) ^ γ / D ^ γ) := by
    rw [edist_dist, ENNReal.ofReal_rpow_of_pos hdist_pos]
    exact ofReal_div_le_ofReal (Real.rpow_pos_of_pos hdist_pos γ) (by positivity) hscale
  calc edist (f s) (f t) / edist s t ^ γ
      ≤ (ENNReal.ofReal (3 * (2 : ℝ) ^ (-(γ * (k : ℝ)))) / edist s t ^ γ) * S_γ :=
        (ENNReal.div_le_div_right hed_le _).trans_eq ENNReal.mul_div_right_comm
    _ ≤ ENNReal.ofReal (3 * (2 : ℝ) ^ γ / D ^ γ) * S_γ := by gcongr

private lemma measure_gt_le_of_lintegral_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ≥0∞} {p r K : ℝ} (hg : Measurable g) (hp : 0 < p) (hr : 0 < r)
    (hint : ∫⁻ ω, g ω ^ p ∂P ≤ ENNReal.ofReal K) :
    P {ω | ENNReal.ofReal r < g ω} ≤ ENNReal.ofReal K / ENNReal.ofReal (r ^ p) := by
  have hge : {ω | ENNReal.ofReal r < g ω} ⊆ {ω | ENNReal.ofReal (r ^ p) ≤ g ω ^ p} := fun ω hω ↦ by
    rw [← ENNReal.ofReal_rpow_of_pos hr]; exact (ENNReal.rpow_lt_rpow hω hp).le
  exact ((measure_mono hge).trans (meas_ge_le_lintegral_div (hg.pow_const p).aemeasurable
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr p)).ne' ENNReal.ofReal_ne_top)).trans
    (ENNReal.div_le_div_right hint _)

end Helpers

/-! ### 3. Metric-Entropy Kolmogorov–Chentsov Moment Theorems -/

section MomentBounds

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [PseudoMetricSpace F] [MeasurableSpace Ω]

/-- **Metric-Entropy Kolmogorov–Chentsov $L^p$ Hölder Seminorm Bound**: for a compact subset `T`
of a finite-dimensional real normed space `E` of dimension `d = Module.finrank ℝ E`, exponents
`1 ≤ p`, `d < q`, `0 < γ < (q - d) / p`, and any continuous process `X : Ω → C(T, F)` into a
pseudometric space `F` satisfying `∫⁻ ω, edist (X ω s) (X ω t) ^ p ∂P ≤ M * edist s t ^ q`,
the `p`-th lower Lebesgue integral of the `γ`-Hölder seminorm is bounded by
`metricKolmogorovHolderConst T p q γ * M`. -/
theorem lintegral_iSup_holder_edist_rpow_le_of_kolmogorov
    {T : Set E} (hT : IsCompact T) {P : Measure Ω} {p q γ : ℝ}
    (hp : 1 ≤ p) (hq : (Module.finrank ℝ E : ℝ) < q)
    (hγ0 : 0 < γ) (hγ1 : γ < (q - (Module.finrank ℝ E : ℝ)) / p)
    {M : ℝ≥0} {X : Ω → C(T, F)}
    (hmeas : ∀ s t : T, Measurable fun ω ↦ edist (X ω s) (X ω t))
    (hkol : ∀ s t : T, ∫⁻ ω, edist (X ω s) (X ω t) ^ p ∂P ≤ (M : ℝ≥0∞) * edist s t ^ q) :
    ∫⁻ ω, (⨆ (s : T) (t : T) (_ : s ≠ t), edist (X ω s) (X ω t) / edist s t ^ γ) ^ p ∂P ≤
      (metricKolmogorovHolderConst T p q γ : ℝ≥0∞) * (M : ℝ≥0∞) := by
  set d : ℕ := Module.finrank ℝ E
  set D : ℝ := Metric.diam T
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := lt_of_le_of_lt (Nat.cast_nonneg d) hq
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := T)) with hD0 | hDpos
  · have hsub : T.Subsingleton := fun x hx y hy ↦
      dist_le_zero.mp (hD0 ▸ Metric.dist_le_diam_of_mem hT.isBounded hx hy)
    have hzero : ∀ ω, (⨆ (s : T) (t : T) (_ : s ≠ t),
        edist (X ω s) (X ω t) / edist s t ^ γ) ^ p = 0 := fun ω ↦ by
      have hi : (⨆ (s : T) (t : T) (_ : s ≠ t), edist (X ω s) (X ω t) / edist s t ^ γ) = 0 :=
        le_antisymm (iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun hst ↦
          (hst (Subtype.ext (hsub s.property t.property))).elim) bot_le
      rw [hi, ENNReal.zero_rpow_of_pos hp_pos]
    simp_rw [hzero, lintegral_zero]; exact bot_le
  · have hDpos' : 0 < D := hDpos
    obtain ⟨π, G, hπ_lim, hG_card, hG_prop, hstep, hcross⟩ := exists_dyadic_net_edges hT hDpos'
    have hG_T : ∀ m, ∀ e ∈ G m, e.1 ∈ T ∧ e.2 ∈ T := fun m e he ↦
      ⟨(hG_prop m e he).1, (hG_prop m e he).2.1⟩
    let edgeVal (m : ℕ) (e : G m) (ω : Ω) : ℝ≥0∞ :=
      edist (X ω ⟨e.val.1, (hG_T m e.val e.property).1⟩) (X ω ⟨e.val.2,
          (hG_T m e.val e.property).2⟩)
    let M_scale (m : ℕ) (ω : Ω) : ℝ≥0∞ := ⨆ e : G m, edgeVal m e ω
    let w (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (γ * (m : ℝ)))
    let S_γ (ω : Ω) : ℝ≥0∞ := ∑' m : ℕ, w m * M_scale m ω
    let C₀ : ℝ := 2 * (21 : ℝ) ^ d * (3 : ℝ) ^ q * D ^ q
    have hC₀_pos : 0 < C₀ := by positivity
    have hM_meas : ∀ m, Measurable (M_scale m) := fun m ↦
      Measurable.iSup fun e ↦ hmeas ⟨e.val.1, (hG_T m e.val e.property).1⟩ ⟨e.val.2,
          (hG_T m e.val e.property).2⟩
    have hM_lp : ∀ m : ℕ, ∫⁻ ω, M_scale m ω ^ p ∂P ≤
        (M : ℝ≥0∞) * ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-((q - (d : ℝ)) * (m : ℝ)))) := fun m ↦ by
      calc ∫⁻ ω, M_scale m ω ^ p ∂P
          ≤ ∫⁻ ω, ∑ e : G m, edgeVal m e ω ^ p ∂P := lintegral_mono fun ω ↦ by
            dsimp only [M_scale]; rw [ENNReal.iSup_rpow_of_pos hp_pos]
            exact iSup_le fun e ↦ Finset.single_le_sum (f := fun e : G m ↦ edgeVal m e ω ^ p)
              (fun _ _ ↦ bot_le) (Finset.mem_univ e)
        _ = ∑ e : G m, ∫⁻ ω, edgeVal m e ω ^ p ∂P := lintegral_finsetSum Finset.univ fun e _ ↦
            (hmeas ⟨e.val.1, (hG_T m e.val e.property).1⟩ ⟨e.val.2,
                (hG_T m e.val e.property).2⟩).pow_const p
        _ ≤ ∑ _e : G m, (M : ℝ≥0∞) * ENNReal.ofReal (3 * D / (2 : ℝ) ^ m) ^ q :=
            Finset.sum_le_sum fun e _ ↦ (hkol ⟨e.val.1, (hG_T m e.val e.property).1⟩
              ⟨e.val.2, (hG_T m e.val e.property).2⟩).trans (by
                gcongr; rw [edist_dist]; exact ENNReal.ofReal_le_ofReal
                    (hG_prop m e.val e.property).2.2)
        _ = ((G m).card : ℝ≥0∞) * ((M : ℝ≥0∞) * ENNReal.ofReal (3 * D / (2 : ℝ) ^ m) ^ q) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ((2 * 21 ^ d * 2 ^ (d * m) : ℕ) : ℝ≥0∞) *
              ((M : ℝ≥0∞) * ENNReal.ofReal (3 * D / (2 : ℝ) ^ m) ^ q) := by
            gcongr; exact_mod_cast hG_card m
        _ = (M : ℝ≥0∞) * ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-((q - (d : ℝ)) * (m : ℝ)))) := by
            rw [mul_left_comm, ENNReal.ofReal_rpow_of_pos (by positivity),
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 2
            rw [Real.div_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hDpos'.le, ← Real.rpow_natCast (2 : ℝ) m,
              ← Real.rpow_mul zero_le_two]
            push_cast
            rw [← Real.rpow_natCast (2 : ℝ) (d * m), Nat.cast_mul, div_eq_mul_inv,
              ← Real.rpow_neg zero_le_two]
            have h2pow : (2 : ℝ) ^ ((d : ℝ) * (m : ℝ)) * (2 : ℝ) ^ (-((m : ℝ) * q)) =
                (2 : ℝ) ^ (-((q - (d : ℝ)) * (m : ℝ))) := by
              rw [← Real.rpow_add zero_lt_two]; congr 1; ring
            dsimp only [C₀]
            linear_combination 2 * (21 : ℝ) ^ d * (3 : ℝ) ^ q * D ^ q * h2pow
    set α : ℝ := (q - (d : ℝ)) / p - γ
    have hα_pos : 0 < α := sub_pos.mpr hγ1
    have h1sub_pos : 0 < 1 - (2 : ℝ) ^ (-α) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα_pos))
    have hofReal_rpow_ntop : ∀ x : ℝ, ENNReal.ofReal x ^ p ≠ ⊤ := fun _ ↦
      ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
    have hS_lp : (∫⁻ ω, S_γ ω ^ p ∂P) ^ (1 / p) ≤
        (M : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal (C₀ ^ (1 / p) / (1 - (2 : ℝ) ^ (-α))) := by
      have hterm_lp : ∀ m : ℕ, (∫⁻ ω, (w m * M_scale m ω) ^ p ∂P) ^ (1 / p) ≤
          (M : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal (C₀ ^ (1 / p)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ m := fun m ↦ by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
        rw [lintegral_const_mul' _ _ (hofReal_rpow_ntop _),
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        calc w m * (∫⁻ ω, M_scale m ω ^ p ∂P) ^ (1 / p)
            ≤ w m * ((M : ℝ≥0∞) *
                ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-((q - (d : ℝ)) * (m : ℝ))))) ^ (1 / p) := by
              gcongr; exact hM_lp m
          _ = (M : ℝ≥0∞) ^ (1 / p) *
                (w m * ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-((q - (d : ℝ)) * (m : ℝ)))) ^ (1 / p)) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le)]; ring
          _ = (M : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal (C₀ ^ (1 / p)) *
                (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ m := by
              rw [mul_assoc ((M : ℝ≥0∞) ^ (1 / p))]; congr 1
              rw [ENNReal.ofReal_rpow_of_pos (by positivity),
                ← ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_two _),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg hC₀_pos.le _)]
              congr 1
              rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg zero_le_two _),
                ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) m,
                ← Real.rpow_mul zero_le_two, mul_left_comm, ← Real.rpow_add zero_lt_two]
              congr 2; dsimp only [α]; field_simp [hp_pos.ne']; ring
      calc (∫⁻ ω, S_γ ω ^ p ∂P) ^ (1 / p)
          ≤ ∑' m : ℕ, (∫⁻ ω, (w m * M_scale m ω) ^ p ∂P) ^ (1 / p) :=
            lintegral_tsum_rpow_le (P := P) hp (fun m ↦ measurable_const.mul (hM_meas m))
        _ ≤ ∑' m : ℕ, (M : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal (C₀ ^ (1 / p)) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ m := tsum_le_tsum hterm_lp
        _ = (M : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal (C₀ ^ (1 / p)) *
              ∑' m : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ m := ENNReal.tsum_mul_left
        _ = (M : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal (C₀ ^ (1 / p) / (1 - (2 : ℝ) ^ (-α))) := by
            rw [ENNReal.tsum_geometric, mul_assoc]; congr 1
            rw [ENNReal.ofReal_div_of_pos h1sub_pos,
              ENNReal.ofReal_sub 1 (Real.rpow_nonneg zero_le_two _), ENNReal.ofReal_one,
              div_eq_mul_inv]
            rfl
    have hS_pow : ∫⁻ ω, S_γ ω ^ p ∂P ≤
        (M : ℝ≥0∞) * ENNReal.ofReal (C₀ / (1 - (2 : ℝ) ^ (-α)) ^ p) := by
      have h1 := ENNReal.rpow_le_rpow hS_lp hp_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_pos (by positivity),
        Real.div_rpow (Real.rpow_nonneg hC₀_pos.le _) h1sub_pos.le,
        ← Real.rpow_mul hC₀_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
    calc ∫⁻ ω, (⨆ (s : T) (t : T) (_ : s ≠ t), edist (X ω s) (X ω t) / edist s t ^ γ) ^ p ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (3 * (2 : ℝ) ^ γ / D ^ γ) * S_γ ω) ^ p ∂P :=
          lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow
            (holder_iSup_le_of_dyadic_net hT hDpos' hγ0 hπ_lim hG_T hstep hcross (X ω)) hp_pos.le
      _ = ENNReal.ofReal ((3 * (2 : ℝ) ^ γ / D ^ γ) ^ p) * ∫⁻ ω, S_γ ω ^ p ∂P := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
          rw [lintegral_const_mul' _ _ (hofReal_rpow_ntop _),
            ENNReal.ofReal_rpow_of_pos (by positivity)]
      _ ≤ ENNReal.ofReal ((3 * (2 : ℝ) ^ γ / D ^ γ) ^ p) *
            ((M : ℝ≥0∞) * ENNReal.ofReal (C₀ / (1 - (2 : ℝ) ^ (-α)) ^ p)) := by gcongr
      _ = (metricKolmogorovHolderConst T p q γ : ℝ≥0∞) * (M : ℝ≥0∞) := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), metricKolmogorovHolderConst_def,
            mul_comm (M : ℝ≥0∞)]
          change ENNReal.ofReal _ * (M : ℝ≥0∞) = ENNReal.ofReal _ * (M : ℝ≥0∞)
          congr 2
          rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hDpos'.le _),
            ← Real.rpow_mul hDpos'.le, Real.div_rpow (by positivity) h1sub_pos.le]
          have hDq : Metric.diam T ^ (q - γ * p) = Metric.diam T ^ q / Metric.diam T ^ (γ * p) :=
            Real.rpow_sub hDpos' q (γ * p)
          dsimp only [C₀, α, d, D]; rw [hDq]
          field_simp [(Real.rpow_pos_of_pos h1sub_pos p).ne',
            (Real.rpow_pos_of_pos hDpos' (γ * p)).ne']

/-- **Metric-Entropy Kolmogorov–Chentsov $L^p$ Supremum Bound**: for a compact subset `T` of a
finite-dimensional real normed space `E` of dimension `d = Module.finrank ℝ E`, exponents `1 ≤ p`
and `d < q`, basepoint `t₀ : T`, and continuous process `X : Ω → C(T, F)` satisfying
`∫⁻ ω, edist (X ω s) (X ω t) ^ p ∂P ≤ M * edist s t ^ q`, the `p`-th lower Lebesgue integral of
`⨆ t : T, edist (X ω t) (X ω t₀)` is at most `metricKolmogorovSupConst T p q * M`. -/
theorem lintegral_iSup_edist_rpow_le_of_kolmogorov
    {T : Set E} (hT : IsCompact T) {P : Measure Ω} {p q : ℝ}
    (hp : 1 ≤ p) (hq : (Module.finrank ℝ E : ℝ) < q)
    {M : ℝ≥0} {X : Ω → C(T, F)}
    (hmeas : ∀ s t : T, Measurable fun ω ↦ edist (X ω s) (X ω t))
    (hkol : ∀ s t : T, ∫⁻ ω, edist (X ω s) (X ω t) ^ p ∂P ≤ (M : ℝ≥0∞) * edist s t ^ q)
    (t₀ : T) :
    ∫⁻ ω, (⨆ t : T, edist (X ω t) (X ω t₀)) ^ p ∂P ≤
      (metricKolmogorovSupConst T p q : ℝ≥0∞) * (M : ℝ≥0∞) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set d : ℕ := Module.finrank ℝ E; set D : ℝ := Metric.diam T
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := T)) with hD0 | hDpos
  · have hzero : ∀ ω, (⨆ t : T, edist (X ω t) (X ω t₀)) ^ p = 0 := fun ω ↦ by
      have hi : (⨆ t : T, edist (X ω t) (X ω t₀)) = 0 :=
        le_antisymm (iSup_le fun t ↦ by
          have ht : t = t₀ := Subtype.ext (dist_le_zero.mp
            (hD0 ▸ Metric.dist_le_diam_of_mem hT.isBounded t.property t₀.property))
          rw [ht, edist_self]) bot_le
      rw [hi, ENNReal.zero_rpow_of_pos hp_pos]
    simp_rw [hzero, lintegral_zero]; exact bot_le
  · have hDpos' : 0 < D := hDpos
    set γ₀ : ℝ := (q - (d : ℝ)) / (2 * p)
    have hγ₀_pos : 0 < γ₀ := div_pos (sub_pos.mpr hq) (by positivity)
    have hγ₀_lt : γ₀ < (q - (d : ℝ)) / p := by
      dsimp only [γ₀]; rw [div_lt_div_iff₀ (by positivity) hp_pos]; nlinarith [sub_pos.mpr hq]
    have hpoint : ∀ ω, (⨆ t : T, edist (X ω t) (X ω t₀)) ^ p ≤
        ENNReal.ofReal (D ^ ((q - (d : ℝ)) / 2)) *
          (⨆ (s : T) (t : T) (_ : s ≠ t), edist (X ω s) (X ω t) / edist s t ^ γ₀) ^ p := fun ω ↦ by
      have hsup : (⨆ t : T, edist (X ω t) (X ω t₀)) ≤
          ENNReal.ofReal (D ^ γ₀) *
            (⨆ (s : T) (t : T) (_ : s ≠ t), edist (X ω s) (X ω t) / edist s t ^ γ₀) :=
        iSup_le fun t ↦ by
          by_cases ht : t = t₀
          · rw [ht, edist_self]; exact bot_le
          · have hed_le : edist t t₀ ^ γ₀ ≤ ENNReal.ofReal (D ^ γ₀) := by
              rw [edist_dist, ENNReal.ofReal_rpow_of_pos (dist_pos.mpr ht)]
              exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow dist_nonneg
                (Metric.dist_le_diam_of_mem hT.isBounded t.property t₀.property) hγ₀_pos.le)
            rw [show edist (X ω t) (X ω t₀) =
                edist t t₀ ^ γ₀ * (edist (X ω t) (X ω t₀) / edist t t₀ ^ γ₀) by
              rw [mul_comm, ENNReal.div_mul_cancel
                (ENNReal.rpow_pos (edist_pos.mpr ht) (edist_ne_top t t₀)).ne'
                (ENNReal.rpow_ne_top_of_nonneg hγ₀_pos.le (edist_ne_top t t₀))]]
            exact mul_le_mul' hed_le (le_iSup_of_le t (le_iSup_of_le t₀ (le_iSup_of_le ht le_rfl)))
      exact (ENNReal.rpow_le_rpow hsup hp_pos.le).trans_eq (by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hDpos' γ₀), ← Real.rpow_mul hDpos'.le]
        congr 3; dsimp only [γ₀]; field_simp [hp_pos.ne'])
    calc ∫⁻ ω, (⨆ t : T, edist (X ω t) (X ω t₀)) ^ p ∂P
        ≤ ENNReal.ofReal (D ^ ((q - (d : ℝ)) / 2)) *
            ∫⁻ ω, (⨆ (s : T) (t : T) (_ : s ≠ t),
              edist (X ω s) (X ω t) / edist s t ^ γ₀) ^ p ∂P :=
          (lintegral_mono hpoint).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal (D ^ ((q - (d : ℝ)) / 2)) *
            ((metricKolmogorovHolderConst T p q γ₀ : ℝ≥0∞) * (M : ℝ≥0∞)) := by
          gcongr
          exact lintegral_iSup_holder_edist_rpow_le_of_kolmogorov hT hp hq hγ₀_pos hγ₀_lt
            hmeas hkol
      _ = (metricKolmogorovSupConst T p q : ℝ≥0∞) * (M : ℝ≥0∞) := by
          rw [metricKolmogorovSupConst_def, ENNReal.coe_mul, mul_assoc]; rfl

/-- **Integrability of the Supremum Displacement Moment**: under the hypotheses of
`lintegral_iSup_edist_rpow_le_of_kolmogorov`, the `p`-th power of the supremum displacement
`ω ↦ (sSup (Set.range fun t : T ↦ dist (X ω t) (X ω t₀))) ^ p` is Bochner integrable. -/
theorem integrable_sSup_dist_rpow_of_kolmogorov
    {T : Set E} (hT : IsCompact T) {P : Measure Ω} {p q : ℝ}
    (hp : 1 ≤ p) (hq : (Module.finrank ℝ E : ℝ) < q)
    {M : ℝ≥0} {X : Ω → C(T, F)}
    (hmeas : ∀ s t : T, Measurable fun ω ↦ edist (X ω s) (X ω t))
    (hkol : ∀ s t : T, ∫⁻ ω, edist (X ω s) (X ω t) ^ p ∂P ≤ (M : ℝ≥0∞) * edist s t ^ q)
    (t₀ : T) :
    Integrable (fun ω ↦ (sSup (Set.range fun t : T ↦ dist (X ω t) (X ω t₀))) ^ p) P := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hS_meas : Measurable fun ω ↦ sSup (Set.range fun t : T ↦ dist (X ω t) (X ω t₀)) := by
    simp_rw [fun ω ↦ (sSup_range_dist_eq_toReal_and_ofReal hT (X ω) t₀).1]
    exact (measurable_iSup_edist_of_continuous hmeas t₀).ennreal_toReal
  refine ⟨(hS_meas.pow_const p).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hen : ∀ ω, ‖(sSup (Set.range fun t : T ↦ dist (X ω t) (X ω t₀))) ^ p‖ₑ =
      (⨆ t : T, edist (X ω t) (X ω t₀)) ^ p := fun ω ↦ by
    have hnn : 0 ≤ sSup (Set.range fun t : T ↦ dist (X ω t) (X ω t₀)) := by
      rw [(sSup_range_dist_eq_toReal_and_ofReal hT (X ω) t₀).1]; exact ENNReal.toReal_nonneg
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hnn p),
      ← ENNReal.ofReal_rpow_of_nonneg hnn hp_pos.le,
      (sSup_range_dist_eq_toReal_and_ofReal hT (X ω) t₀).2]
  simp_rw [hen]
  exact (lintegral_iSup_edist_rpow_le_of_kolmogorov hT hp hq hmeas hkol t₀).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)

/-- **Metric-Entropy Kolmogorov–Chentsov Bochner-Integral Supremum Bound (Real Exponent)**:
for a compact subset `T` of a finite-dimensional real normed space `E`, `1 ≤ p`,
`Module.finrank ℝ E < q`, basepoint `t₀ : T`, and continuous process `X : Ω → C(T, F)` satisfying
`∫⁻ ω, edist (X ω s) (X ω t) ^ p ∂P ≤ M * edist s t ^ q`,
`∫ ω, (sSup (Set.range fun t : T ↦ dist (X ω t) (X ω t₀))) ^ p ∂P` is bounded by
`metricKolmogorovSupConst T p q * M`. -/
theorem integral_sSup_dist_rpow_le_of_kolmogorov
    {T : Set E} (hT : IsCompact T) {P : Measure Ω} {p q : ℝ}
    (hp : 1 ≤ p) (hq : (Module.finrank ℝ E : ℝ) < q)
    {M : ℝ≥0} {X : Ω → C(T, F)}
    (hmeas : ∀ s t : T, Measurable fun ω ↦ edist (X ω s) (X ω t))
    (hkol : ∀ s t : T, ∫⁻ ω, edist (X ω s) (X ω t) ^ p ∂P ≤ (M : ℝ≥0∞) * edist s t ^ q)
    (t₀ : T) :
    ∫ ω, (sSup (Set.range fun t : T ↦ dist (X ω t) (X ω t₀))) ^ p ∂P ≤
      (metricKolmogorovSupConst T p q : ℝ) * (M : ℝ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hnn : ∀ ω, 0 ≤ sSup (Set.range fun t : T ↦ dist (X ω t) (X ω t₀)) := fun ω ↦ by
    rw [(sSup_range_dist_eq_toReal_and_ofReal hT (X ω) t₀).1]; exact ENNReal.toReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hnn ω) p)
    (integrable_sSup_dist_rpow_of_kolmogorov hT hp hq hmeas hkol t₀).aestronglyMeasurable]
  have hof : ∀ ω, ENNReal.ofReal ((sSup (Set.range fun t : T ↦ dist (X ω t) (X ω t₀))) ^ p) =
      (⨆ t : T, edist (X ω t) (X ω t₀)) ^ p := fun ω ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (hnn ω) hp_pos.le,
      (sSup_range_dist_eq_toReal_and_ofReal hT (X ω) t₀).2]
  simp_rw [hof]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
    (lintegral_iSup_edist_rpow_le_of_kolmogorov hT hp hq hmeas hkol t₀)).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal])

/-- **Metric-Entropy Kolmogorov–Chentsov Bochner-Integral Supremum Bound (Natural Exponent)**:
specialization of `integral_sSup_dist_rpow_le_of_kolmogorov` to natural exponents `k ≥ 1`. -/
theorem integral_sSup_dist_pow_le_of_kolmogorov
    {T : Set E} (hT : IsCompact T) {P : Measure Ω} {k : ℕ} {q : ℝ}
    (hk : 1 ≤ k) (hq : (Module.finrank ℝ E : ℝ) < q)
    {M : ℝ≥0} {X : Ω → C(T, F)}
    (hmeas : ∀ s t : T, Measurable fun ω ↦ edist (X ω s) (X ω t))
    (hkol : ∀ s t : T, ∫⁻ ω, edist (X ω s) (X ω t) ^ (k : ℝ) ∂P ≤ (M : ℝ≥0∞) * edist s t ^ q)
    (t₀ : T) :
    ∫ ω, (sSup (Set.range fun t : T ↦ dist (X ω t) (X ω t₀))) ^ k ∂P ≤
      (metricKolmogorovSupConst T k q : ℝ) * (M : ℝ) := by
  simpa only [Real.rpow_natCast] using
    integral_sSup_dist_rpow_le_of_kolmogorov hT (by exact_mod_cast hk) hq hmeas hkol t₀

end MomentBounds

/-! ### 4. Uniform High-Probability Equicontinuity and $C(T, F)$-Tightness -/

section EquicontinuityAndTightness

universe u v

/-- **Uniform High-Probability Hölder Equicontinuity and Supremum Norm Bound**: for a compact
subset `T` of a finite-dimensional real normed space `E`, `1 ≤ p`, `Module.finrank ℝ E < q`,
`0 < γ < (q - Module.finrank ℝ E) / p`, uniform constants `M, B : ℝ≥0`, and failure tolerance
`ε > 0`, there exists a universal threshold `C > 0` (independent of the probability space `(Ω, P)`,
the normed target `F`, and the process `X : Ω → C(T, F)`) such that simultaneous `γ`-Hölder
regularity and uniform norm bound with constant `C` hold with probability at least
`1 - ENNReal.ofReal ε`. -/
theorem exists_holder_and_norm_bound_prob_ge_of_kolmogorov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} (hT : IsCompact T) {p q γ : ℝ}
    (hp : 1 ≤ p) (hq : (Module.finrank ℝ E : ℝ) < q)
    (hγ0 : 0 < γ) (hγ1 : γ < (q - (Module.finrank ℝ E : ℝ)) / p)
    (M B : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type u} {F : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup F] (X : Ω → C(T, F)),
      (∀ s t : T, Measurable fun ω ↦ edist (X ω s) (X ω t)) →
      (∀ t : T, Measurable fun ω ↦ ‖X ω t‖ₑ) →
      (∀ s t : T, ∫⁻ ω, edist (X ω s) (X ω t) ^ p ∂P ≤ (M : ℝ≥0∞) * edist s t ^ q) →
      (∀ t : T, ∫⁻ ω, ‖X ω t‖ₑ ^ p ∂P ≤ (B : ℝ≥0∞)) →
      1 - ENNReal.ofReal ε ≤
        P {ω | (∀ s t : T, dist (X ω s) (X ω t) ≤ C * dist s t ^ γ) ∧
          (∀ t : T, ‖X ω t‖ ≤ C)} := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases Set.eq_empty_or_nonempty T with rfl | ⟨x₀, hx₀⟩
  · refine ⟨1, zero_lt_one, fun X _ _ _ _ ↦ ?_⟩
    rw [show {ω | (∀ s t : (∅ : Set E), dist (X ω s) (X ω t) ≤ 1 * dist s t ^ γ) ∧
      (∀ t : (∅ : Set E), ‖X ω t‖ ≤ 1)} = Set.univ by ext ω; simp, measure_univ]
    exact tsub_le_self
  · let t₀ : T := ⟨x₀, hx₀⟩
    let KH : ℝ := (metricKolmogorovHolderConst T p q γ : ℝ) * (M : ℝ)
    let KS : ℝ := (metricKolmogorovSupConst T p q : ℝ) * (M : ℝ)
    let KB : ℝ := (B : ℝ)
    have hKH0 : 0 ≤ KH := by positivity
    have hKS0 : 0 ≤ KS := by positivity
    have hKB0 : 0 ≤ KB := by positivity
    let C : ℝ := max 1 (2 * ((3 * (KH + KS + KB)) / ε) ^ (1 / p))
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hC2_pos : 0 < C / 2 := half_pos hC_pos
    have hC2_pow : 3 * (KH + KS + KB) / ε ≤ (C / 2) ^ p := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
        (show ((3 * (KH + KS + KB)) / ε) ^ (1 / p) ≤ C / 2 by
          linarith [le_max_right (1 : ℝ) (2 * ((3 * (KH + KS + KB)) / ε) ^ (1 / p))]) hp_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
    have hC_pow : (C / 2) ^ p ≤ C ^ p :=
      Real.rpow_le_rpow hC2_pos.le (half_le_self hC_pos.le) hp_pos.le
    have hdiv_bd : ∀ K : ℝ, K ≤ KH + KS + KB → ∀ r : ℝ, 0 < r →
        3 * (KH + KS + KB) / ε ≤ r ^ p →
        ENNReal.ofReal K / ENNReal.ofReal (r ^ p) ≤ ENNReal.ofReal (ε / 3) :=
      fun K hKs r hr hrp ↦ ofReal_div_le_ofReal (Real.rpow_pos_of_pos hr p) (by positivity) <| by
        have h1 : 3 * K / ε ≤ r ^ p :=
          (div_le_div_of_nonneg_right (show 3 * K ≤ 3 * (KH + KS + KB) by linarith) hε.le).trans hrp
        linarith [(div_le_iff₀ hε).mp h1]
    refine ⟨C, hC_pos, fun {Ω F} _ P _ _ X hmeas_ed hmeas_en hkol hnorm ↦ ?_⟩
    let H : Ω → ℝ≥0∞ := fun ω ↦
      ⨆ (s : T) (t : T) (_ : s ≠ t), edist (X ω s) (X ω t) / edist s t ^ γ
    let S : Ω → ℝ≥0∞ := fun ω ↦ ⨆ t : T, edist (X ω t) (X ω t₀)
    let Agood : Set Ω :=
      {ω | (∀ s t : T, dist (X ω s) (X ω t) ≤ C * dist s t ^ γ) ∧ (∀ t : T, ‖X ω t‖ ≤ C)}
    let B₁ : Set Ω := {ω | ENNReal.ofReal C < H ω}
    let B₂ : Set Ω := {ω | ENNReal.ofReal (C / 2) < S ω}
    let B₃ : Set Ω := {ω | ENNReal.ofReal (C / 2) < ‖X ω t₀‖ₑ}
    have hsub : Agoodᶜ ⊆ B₁ ∪ B₂ ∪ B₃ := fun ω hω ↦ by
      by_contra hnot
      have h1 : H ω ≤ ENNReal.ofReal C := not_lt.mp fun h ↦ hnot (Or.inl (Or.inl h))
      have h2 : S ω ≤ ENNReal.ofReal (C / 2) := not_lt.mp fun h ↦ hnot (Or.inl (Or.inr h))
      have h3 : ‖X ω t₀‖ₑ ≤ ENNReal.ofReal (C / 2) := not_lt.mp fun h ↦ hnot (Or.inr h)
      refine hω ⟨fun s t ↦ ?_, fun t ↦ ?_⟩
      · by_cases hst : s = t
        · rw [hst, dist_self, dist_self, Real.zero_rpow hγ0.ne', mul_zero]
        · have hquot : edist (X ω s) (X ω t) / edist s t ^ γ ≤ ENNReal.ofReal C :=
            (le_iSup_of_le s (le_iSup_of_le t
              (le_iSup (fun _ : s ≠ t ↦ edist (X ω s) (X ω t) / edist s t ^ γ) hst))).trans h1
          have hdst : 0 < dist s t := dist_pos.mpr hst
          rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_pos hdst, ENNReal.div_le_iff_le_mul
            (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hdst γ)).ne')
            (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hC_pos.le] at hquot
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hquot
      · have hd1 : dist (X ω t) (X ω t₀) ≤ C / 2 := by
          have hed : edist (X ω t) (X ω t₀) ≤ ENNReal.ofReal (C / 2) :=
            (le_iSup (fun u : T ↦ edist (X ω u) (X ω t₀)) t).trans h2
          rw [edist_dist] at hed; exact (ENNReal.ofReal_le_ofReal_iff hC2_pos.le).mp hed
        have hd2 : ‖X ω t₀‖ ≤ C / 2 := by
          rw [← ofReal_norm] at h3; exact (ENNReal.ofReal_le_ofReal_iff hC2_pos.le).mp h3
        linarith [show ‖X ω t‖ ≤ dist (X ω t) (X ω t₀) + ‖X ω t₀‖ by
          simpa [dist_zero_right] using dist_triangle (X ω t) (X ω t₀) 0]
    have hB₁ : P B₁ ≤ ENNReal.ofReal (ε / 3) :=
      (measure_gt_le_of_lintegral_rpow_le (measurable_iSup_holder_edist_of_continuous hmeas_ed hγ0)
        hp_pos hC_pos ((lintegral_iSup_holder_edist_rpow_le_of_kolmogorov hT hp hq hγ0 hγ1
          hmeas_ed hkol).trans_eq (by dsimp only [KH]; rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]))).trans
        (hdiv_bd KH (by linarith) C hC_pos (hC2_pow.trans hC_pow))
    have hB₂ : P B₂ ≤ ENNReal.ofReal (ε / 3) :=
      (measure_gt_le_of_lintegral_rpow_le (measurable_iSup_edist_of_continuous hmeas_ed t₀)
        hp_pos hC2_pos ((lintegral_iSup_edist_rpow_le_of_kolmogorov hT hp hq hmeas_ed hkol
          t₀).trans_eq (by dsimp only [KS]; rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _),
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]))).trans
        (hdiv_bd KS (by linarith) (C / 2) hC2_pos hC2_pow)
    have hB₃ : P B₃ ≤ ENNReal.ofReal (ε / 3) :=
      (measure_gt_le_of_lintegral_rpow_le (hmeas_en t₀) hp_pos hC2_pos
        (by simpa only [KB, ENNReal.ofReal_coe_nnreal] using hnorm t₀)).trans
        (hdiv_bd KB (by linarith) (C / 2) hC2_pos hC2_pow)
    have hcompl : P Agoodᶜ ≤ ENNReal.ofReal ε := by
      calc P Agoodᶜ ≤ P (B₁ ∪ B₂ ∪ B₃) := measure_mono hsub
        _ ≤ P B₁ + P B₂ + P B₃ :=
            (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
        _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
            add_le_add (add_le_add hB₁ hB₂) hB₃
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    refine tsub_le_iff_right.mpr ?_
    calc (1 : ℝ≥0∞) = P (Agood ∪ Agoodᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ P Agood + P Agoodᶜ := measure_union_le _ _
      _ ≤ P Agood + ENNReal.ofReal ε := by gcongr

/-- **Metric-Entropy Kolmogorov–Chentsov Tightness Theorem on `C(T, F)`**: for a compact subset
`T` of a finite-dimensional real normed space `E` and a finite-dimensional real normed target `F`
with its Borel σ-algebra, any family of measurable continuous processes `X i : Ω i → C(T, F)`
satisfying a uniform supercritical Kolmogorov moment bound (`1 ≤ p`, `Module.finrank ℝ E < q`) and
a uniform pointwise `L^p` norm bound has a tight family of pushforward laws on `C(T, F)`. -/
theorem isTightMeasureSet_continuousMap_of_kolmogorov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {T : Set E} (hT : IsCompact T)
    {p q : ℝ} (hp : 1 ≤ p) (hq : (Module.finrank ℝ E : ℝ) < q)
    {M B : ℝ≥0}
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)}
    (X : ∀ i, Ω i → C(T, F))
    (hX_meas : ∀ i, Measurable (X i))
    (hkol : ∀ i, ∀ s t : T,
      ∫⁻ ω, edist (X i ω s) (X i ω t) ^ p ∂(P i) ≤ (M : ℝ≥0∞) * edist s t ^ q)
    (hnorm : ∀ i, ∀ t : T, ∫⁻ ω, ‖X i ω t‖ₑ ^ p ∂(P i) ≤ (B : ℝ≥0∞)) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) := by
  have _ : CompactSpace T := isCompact_iff_compactSpace.mp hT
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hmeas_eval_edist : ∀ s t : T, Measurable fun γ : C(T, F) ↦ edist (γ s) (γ t) :=
    fun s t ↦ ((continuous_eval_const s).edist (continuous_eval_const t)).measurable
  refine TauCeti.isTightMeasureSet_of_map_eval_of_continuity_modulus (D := Set.univ) dense_univ
    ?_ ?_
  · intro t _
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_lt
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    · have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_lt.ne
      let R : ℝ := ((B : ℝ) / ε.toReal) ^ (1 / p) + 1
      have hR_pos : 0 < R := by positivity
      have hRp : (B : ℝ) / ε.toReal ≤ R ^ p := by
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
          (show ((B : ℝ) / ε.toReal) ^ (1 / p) ≤ R by dsimp only [R]; linarith) hp_pos.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h2
      refine ⟨Metric.closedBall (0 : F) R, isCompact_closedBall 0 R, ?_⟩
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      dsimp only
      rw [Measure.map_map (continuous_eval_const t).measurable (hX_meas i),
        Measure.map_apply ((continuous_eval_const t).measurable.comp (hX_meas i))
          isClosed_closedBall.isOpen_compl.measurableSet]
      have hsub : (fun ω ↦ X i ω t) ⁻¹' (Metric.closedBall (0 : F) R)ᶜ ⊆
          {ω | ENNReal.ofReal R < ‖X i ω t‖ₑ} := fun ω hω ↦ by
        simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
          not_le] at hω
        change ENNReal.ofReal R < ‖X i ω t‖ₑ; rw [← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hR_pos hω)).mpr hω
      calc P i ((fun ω ↦ X i ω t) ⁻¹' (Metric.closedBall (0 : F) R)ᶜ)
          ≤ P i {ω | ENNReal.ofReal R < ‖X i ω t‖ₑ} := measure_mono hsub
        _ ≤ ENNReal.ofReal (B : ℝ) / ENNReal.ofReal (R ^ p) :=
            measure_gt_le_of_lintegral_rpow_le
              (continuous_eNorm.measurable.comp ((continuous_eval_const t).measurable.comp
                (hX_meas i))) hp_pos hR_pos
              (by simpa only [ENNReal.ofReal_coe_nnreal] using hnorm i t)
        _ ≤ ε := by
            rw [← ENNReal.ofReal_toReal hε_lt.ne]
            exact ofReal_div_le_ofReal (Real.rpow_pos_of_pos hR_pos p) hεR.le
              (by linarith [(div_le_iff₀ hεR).mp hRp])
  · intro η hη ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_lt
    · exact ⟨1, zero_lt_one, fun _ _ ↦ le_top⟩
    · have hεR : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_lt.ne
      set γ₀ : ℝ := (q - (Module.finrank ℝ E : ℝ)) / (2 * p)
      have hγ₀_pos : 0 < γ₀ := div_pos (sub_pos.mpr hq) (by positivity)
      have hγ₀_lt : γ₀ < (q - (Module.finrank ℝ E : ℝ)) / p := by
        dsimp only [γ₀]; rw [div_lt_div_iff₀ (by positivity) hp_pos]; nlinarith [sub_pos.mpr hq]
      let KH : ℝ := (metricKolmogorovHolderConst T p q γ₀ : ℝ) * (M : ℝ)
      have hKH0 : 0 ≤ KH := by positivity
      let δ : ℝ := (ε.toReal * η ^ p / (KH + 1)) ^ (1 / (γ₀ * p))
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos (by positivity) (by linarith)) _
      refine ⟨δ, hδ_pos, ?_⟩
      rintro _ ⟨i, rfl⟩
      let H : C(T, F) → ℝ≥0∞ := fun γ ↦
        ⨆ (s : T) (t : T) (_ : s ≠ t), edist (γ s) (γ t) / edist s t ^ γ₀
      have hH_meas : Measurable H :=
        measurable_iSup_holder_edist_of_continuous (X := id) hmeas_eval_edist hγ₀_pos
      let S_bad : Set C(T, F) := {γ | ENNReal.ofReal (η / δ ^ γ₀) ≤ H γ}
      have hsub : {γ : C(T, F) | ∃ s t, dist s t < δ ∧ η ≤ dist (γ s) (γ t)} ⊆ S_bad := by
        rintro γ ⟨s, t, hst_lt, hη_le⟩
        have hst : s ≠ t := fun h ↦ by rw [h, dist_self] at hη_le; linarith
        have hdst_pos : 0 < dist s t := dist_pos.mpr hst
        have hquot_le : η / δ ^ γ₀ ≤ dist (γ s) (γ t) / dist s t ^ γ₀ :=
          (div_le_div_of_nonneg_right hη_le (by positivity)).trans
            (div_le_div_of_nonneg_left dist_nonneg (Real.rpow_pos_of_pos hdst_pos γ₀)
              (Real.rpow_le_rpow hdst_pos.le hst_lt.le hγ₀_pos.le))
        have hofReal : ENNReal.ofReal (dist (γ s) (γ t) / dist s t ^ γ₀) =
            edist (γ s) (γ t) / edist s t ^ γ₀ := by
          rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hdst_pos γ₀), edist_dist, edist_dist,
            ENNReal.ofReal_rpow_of_pos hdst_pos]
        exact (ENNReal.ofReal_le_ofReal hquot_le).trans
          (hofReal.trans_le (le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl))))
      have hthresh_pow : (η / δ ^ γ₀) ^ p = (KH + 1) / ε.toReal := by
        rw [Real.div_rpow hη.le (Real.rpow_nonneg hδ_pos.le _), ← Real.rpow_mul hδ_pos.le]
        have hδ_pow : δ ^ (γ₀ * p) = ε.toReal * η ^ p / (KH + 1) := by
          dsimp only [δ]
          rw [← Real.rpow_mul (div_nonneg (by positivity) (by linarith)),
            one_div_mul_cancel (mul_pos hγ₀_pos hp_pos).ne', Real.rpow_one]
        rw [hδ_pow]
        field_simp [(Real.rpow_pos_of_pos hη p).ne', hεR.ne', (show 0 < KH + 1 by linarith).ne']
      calc ((P i).map (X i)) {γ | ∃ s t, dist s t < δ ∧ η ≤ dist (γ s) (γ t)}
          ≤ ((P i).map (X i)) S_bad := measure_mono hsub
        _ = P i (X i ⁻¹' S_bad) :=
            Measure.map_apply (hX_meas i) (measurableSet_le measurable_const hH_meas)
        _ ≤ P i {ω | ENNReal.ofReal ((η / δ ^ γ₀) ^ p) ≤ (H (X i ω)) ^ p} :=
            measure_mono fun ω hω ↦ by
              rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
              exact ENNReal.rpow_le_rpow hω hp_pos.le
        _ ≤ (∫⁻ ω, (H (X i ω)) ^ p ∂(P i)) / ENNReal.ofReal ((η / δ ^ γ₀) ^ p) :=
            meas_ge_le_lintegral_div ((hH_meas.comp (hX_meas i)).pow_const p).aemeasurable
              (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal KH / ENNReal.ofReal ((KH + 1) / ε.toReal) := by
            rw [hthresh_pow]
            refine ENNReal.div_le_div_right ?_ _
            exact (lintegral_iSup_holder_edist_rpow_le_of_kolmogorov hT hp hq hγ₀_pos hγ₀_lt
              (fun s t ↦ (hmeas_eval_edist s t).comp (hX_meas i)) (hkol i)).trans_eq
              (by dsimp only [KH]; rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _),
                ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal])
        _ ≤ ε :=
            (ofReal_div_le_ofReal (div_pos (by linarith) hεR) hεR.le
              (by rw [mul_div_cancel₀ _ hεR.ne']; linarith)).trans_eq
                (ENNReal.ofReal_toReal hε_lt.ne)

end EquicontinuityAndTightness

/-! ### 5. Nontrivial Gaussian Witness and Sharpness at Critical `q = d` -/

section WitnessesAndSharpness

/-- **Non-Vacuity Witness**: the random linear field `X ω t = ⟪ω, t⟫` on the closed unit ball
`Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` under `stdGaussian (EuclideanSpace ℝ (Fin 2))`
is nontrivial (`X ≠ 0`), measurable, satisfies the supercritical Kolmogorov moment bound with
`p = q = 4 > 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))`, obeys the quantitative Hölder
moment bound, and generates an infinite tight family of laws on `C(T, ℝ)`. -/
theorem exists_metricKolmogorovChentsov_witness :
    ∃ (X : EuclideanSpace ℝ (Fin 2) →
        C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)) (M : ℝ≥0),
      (∀ ω t, X ω t = ⟪ω, (t : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ∧
      X ≠ 0 ∧
      Measurable X ∧
      (∀ s t, Measurable fun ω ↦ edist (X ω s) (X ω t)) ∧
      (∀ t, Measurable fun ω ↦ ‖X ω t‖ₑ) ∧
      (∀ s t, ∫⁻ ω, edist (X ω s) (X ω t) ^ (4 : ℝ)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) ≤ (M : ℝ≥0∞) * edist s t ^ (4 : ℝ)) ∧
      (∀ t, ∫⁻ ω, ‖X ω t‖ₑ ^ (4 : ℝ)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) ≤ (M : ℝ≥0∞)) ∧
      (∫⁻ ω, (⨆ (s) (t) (_ : s ≠ t),
          edist (X ω s) (X ω t) / edist s t ^ (1 / 4 : ℝ)) ^ (4 : ℝ)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) ≤
        (metricKolmogorovHolderConst
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 4 4 (1 / 4) : ℝ≥0∞) *
            (M : ℝ≥0∞)) ∧
      IsTightMeasureSet (Set.range fun n : ℕ ↦
        (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
          (fun ω ↦ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) • X ω)) := by
  let E₂ := EuclideanSpace ℝ (Fin 2); let T : Set E₂ := Metric.closedBall (0 : E₂) 1
  let P : Measure E₂ := stdGaussian E₂
  let X : E₂ → C(T, ℝ) := fun ω ↦
    ⟨fun t : T ↦ ⟪ω, t.val⟫_ℝ, continuous_const.inner continuous_subtypeVal⟩
  have hlt_top : ∫⁻ ω, ‖ω‖ₑ ^ (4 : ℝ) ∂P < ⊤ := by
    simpa [ENNReal.toReal_ofNat] using lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num)
      ENNReal.ofNat_ne_top (IsGaussian.memLp_id P 4 ENNReal.ofNat_ne_top).eLpNorm_lt_top
  let M : ℝ≥0 := (∫⁻ ω, ‖ω‖ₑ ^ (4 : ℝ) ∂P).toNNReal
  have hM_eq : (M : ℝ≥0∞) = ∫⁻ ω, ‖ω‖ₑ ^ (4 : ℝ) ∂P := ENNReal.coe_toNNReal hlt_top.ne
  have hX_ne : X ≠ 0 := fun h0 ↦ by
    let e₀ : E₂ := EuclideanSpace.single 0 1
    have hne₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
    have he₀ : e₀ ∈ T := by simp [T, Metric.mem_closedBall, dist_zero_right, hne₀]
    have hval := DFunLike.congr_fun (congrFun h0 e₀) ⟨e₀, he₀⟩
    have h1 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hne₀]; norm_num
    change ⟪e₀, e₀⟫_ℝ = 0 at hval; linarith
  have hX_meas : Measurable X := ContinuousMap.measurable_iff_eval.mpr fun _ ↦
    (continuous_id.inner continuous_const).measurable
  have hmeas_ed : ∀ s t : T, Measurable fun ω ↦ edist (X ω s) (X ω t) := fun s t ↦
    ((continuous_eval_const s).edist (continuous_eval_const t)).measurable.comp hX_meas
  have hmeas_en : ∀ t : T, Measurable fun ω ↦ ‖X ω t‖ₑ := fun t ↦
    continuous_eNorm.measurable.comp ((continuous_eval_const t).measurable.comp hX_meas)
  have hkol : ∀ s t : T,
      ∫⁻ ω, edist (X ω s) (X ω t) ^ (4 : ℝ) ∂P ≤ (M : ℝ≥0∞) * edist s t ^ (4 : ℝ) := fun s t ↦ by
    have hpt : ∀ ω : E₂, edist (X ω s) (X ω t) ^ (4 : ℝ) ≤
        ‖ω‖ₑ ^ (4 : ℝ) * edist s t ^ (4 : ℝ) := fun ω ↦ by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [edist_dist, edist_dist, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      change |⟪ω, s.val⟫_ℝ - ⟪ω, t.val⟫_ℝ| ≤ ‖ω‖ * dist s.val t.val
      rw [← inner_sub_right, dist_eq_norm]; exact abs_real_inner_le_norm ω (s.val - t.val)
    exact (lintegral_mono hpt).trans_eq ((lintegral_mul_const' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (edist_ne_top s t))).trans (by rw [hM_eq]))
  have hnorm : ∀ t : T, ∫⁻ ω, ‖X ω t‖ₑ ^ (4 : ℝ) ∂P ≤ (M : ℝ≥0∞) := fun t ↦ by
    have ht1 : ‖t.val‖ ≤ 1 := by
        simpa only [T, Metric.mem_closedBall, dist_zero_right] using t.property
    refine (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ (by norm_num)).trans_eq hM_eq.symm
    rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    change |⟪ω, t.val⟫_ℝ| ≤ ‖ω‖
    exact (abs_real_inner_le_norm ω t.val).trans (mul_le_of_le_one_right (norm_nonneg _) ht1)
  have hfin : Module.finrank ℝ E₂ = 2 := finrank_euclideanSpace_fin
  have hq : (Module.finrank ℝ E₂ : ℝ) < 4 := by rw [hfin]; norm_num
  have hhold := lintegral_iSup_holder_edist_rpow_le_of_kolmogorov (isCompact_closedBall 0 1)
    (by norm_num : (1 : ℝ) ≤ 4) hq (by norm_num : (0 : ℝ) < 1 / 4)
    (by rw [hfin]; norm_num) hmeas_ed hkol
  have htight : IsTightMeasureSet (Set.range fun n : ℕ ↦
      P.map (fun ω ↦ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) • X ω)) := by
    let c : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)
    have hc_le : ∀ n, |c n| ≤ 1 := fun n ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_succ (n + 1))
    refine isTightMeasureSet_continuousMap_of_kolmogorov (E := E₂) (F := ℝ)
      (isCompact_closedBall 0 1) (by norm_num : (1 : ℝ) ≤ 4) hq (M := M) (B := M)
      (fun n ω ↦ c n • X ω) (fun n ↦ (continuous_const_smul (c n)).measurable.comp hX_meas)
      (fun n s t ↦ (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (by
        rw [edist_dist, edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
        change |c n * X ω s - c n * X ω t| ≤ |X ω s - X ω t|
        rw [← mul_sub, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hc_le n))
        (by norm_num)).trans (hkol s t))
      (fun n t ↦ (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (by
        rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
        change |c n * X ω t| ≤ |X ω t|
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hc_le n))
        (by norm_num)).trans (hnorm t))
  exact ⟨X, M, fun _ _ ↦ rfl, hX_ne, hX_meas, hmeas_ed, hmeas_en, hkol, hnorm, hhold, htight⟩

private noncomputable def rampMap (δ : ℝ) (ω : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ max 0 (min 1 ((t.val - ω) / δ)),
    continuous_const.max (continuous_const.min
      ((continuous_subtypeVal.sub continuous_const).div_const δ))⟩

private lemma measurable_rampMap (δ : ℝ) : Measurable (rampMap δ) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ ↦
    (continuous_const.max (continuous_const.min
      ((continuous_const.sub continuous_id).div_const δ))).measurable

private lemma rampMap_bounds (δ ω : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    0 ≤ rampMap δ ω t ∧ rampMap δ ω t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma rampMap_eq_zero_of_le {δ ω : ℝ} (hδ : 0 < δ) {t : Set.Icc (0 : ℝ) 1}
    (ht : t.val ≤ ω) : rampMap δ ω t = 0 := by
  have h1 : (t.val - ω) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le
  change max 0 (min 1 ((t.val - ω) / δ)) = 0
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

private lemma rampMap_eq_one_of_le {δ ω : ℝ} (hδ : 0 < δ) {t : Set.Icc (0 : ℝ) 1}
    (ht : ω + δ ≤ t.val) : rampMap δ ω t = 1 := by
  have h1 : 1 ≤ (t.val - ω) / δ := (one_le_div hδ).mpr (by linarith)
  change max 0 (min 1 ((t.val - ω) / δ)) = 1
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma abs_rampMap_sub_le {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) (s t : Set.Icc (0 : ℝ) 1) :
    |rampMap δ ω s - rampMap δ ω t| ≤ |s.val - t.val| / δ := by
  have hclip : ∀ a b : ℝ, |max (0 : ℝ) (min 1 a) - max (0 : ℝ) (min 1 b)| ≤ |a - b| := fun a b ↦ by
    have h1 : |min (1 : ℝ) a - min (1 : ℝ) b| ≤ |a - b| := by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
        simp only [min_eq_left, min_eq_right, ha, hb] <;> rw [abs_le] <;>
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have h2 : |max (0 : ℝ) (min 1 a) - max (0 : ℝ) (min 1 b)| ≤ |min 1 a - min 1 b| := by
      rcases le_total 0 (min 1 a) with ha | ha <;> rcases le_total 0 (min 1 b) with hb | hb <;>
        simp only [max_eq_left, max_eq_right, ha, hb] <;> rw [abs_le] <;>
        constructor <;> linarith [le_abs_self (min 1 a - min 1 b), neg_le_abs (min 1 a - min 1 b)]
    exact h2.trans h1
  calc |rampMap δ ω s - rampMap δ ω t| ≤ |(s.val - ω) / δ - (t.val - ω) / δ| := hclip _ _
    _ = |s.val - t.val| / δ := by rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ]

private lemma rampMap_kolmogorov_critical {δ p : ℝ} (hδ : 0 < δ) (hp : 1 ≤ p)
    (s t : Set.Icc (0 : ℝ) 1) :
    ∫⁻ ω, edist (rampMap δ ω s) (rampMap δ ω t) ^ p ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
      (2 : ℝ≥0∞) * edist s t ^ (1 : ℝ) := by
  let P₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hord : ∀ {a b : Set.Icc (0 : ℝ) 1}, a.val ≤ b.val →
      ∫⁻ ω, edist (rampMap δ ω a) (rampMap δ ω b) ^ p ∂P₁ ≤ (2 : ℝ≥0∞) * edist a b ^ (1 : ℝ) :=
    fun {a b} hab ↦ by
      have hsupp : ∀ ω, ω ∉ Set.Ioo (a.val - δ) b.val → rampMap δ ω a = rampMap δ ω b :=
          fun ω hω ↦ by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hω
        rcases hω with hlo | hhi
        · rw [rampMap_eq_one_of_le hδ (by linarith), rampMap_eq_one_of_le hδ (by linarith)]
        · rw [rampMap_eq_zero_of_le hδ (hab.trans hhi), rampMap_eq_zero_of_le hδ hhi]
      have hvol : P₁ (Set.Ioo (a.val - δ) b.val) ≤ ENNReal.ofReal (b.val - a.val + δ) :=
        (Measure.restrict_apply_le _ _).trans_eq (by rw [Real.volume_Ioo]; congr 1; ring)
      have hed_ab : edist a b ^ (1 : ℝ) = ENNReal.ofReal (b.val - a.val) := by
        rw [ENNReal.rpow_one, edist_dist]; congr 1
        change |a.val - b.val| = b.val - a.val; rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      rcases le_or_gt δ (b.val - a.val) with hlarge | hsmall
      · have h2le : P₁ (Set.Ioo (a.val - δ) b.val) ≤ (2 : ℝ≥0∞) * edist a b ^ (1 : ℝ) := by
          calc P₁ (Set.Ioo (a.val - δ) b.val) ≤ ENNReal.ofReal (b.val - a.val + δ) := hvol
            _ ≤ ENNReal.ofReal (2 * (b.val - a.val)) := ENNReal.ofReal_le_ofReal (by linarith)
            _ = (2 : ℝ≥0∞) * edist a b ^ (1 : ℝ) := by
                rw [hed_ab, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        refine (lintegral_mono fun ω ↦ ?_).trans
          ((lintegral_indicator_one measurableSet_Ioo).trans_le h2le)
        by_cases hmem : ω ∈ Set.Ioo (a.val - δ) b.val
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, edist_dist]
          have h1 : dist (rampMap δ ω a) (rampMap δ ω b) ≤ 1 := by
            rw [Real.dist_eq, abs_le]
            exact ⟨by linarith [(rampMap_bounds δ ω a).1, (rampMap_bounds δ ω b).2],
              by linarith [(rampMap_bounds δ ω a).2, (rampMap_bounds δ ω b).1]⟩
          exact (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal h1).trans_eq ENNReal.ofReal_one)
            hp_pos.le).trans_eq (ENNReal.one_rpow p)
        · rw [hsupp ω hmem, edist_self, ENNReal.zero_rpow_of_pos hp_pos]; exact bot_le
      · have hnn : 0 ≤ (b.val - a.val) / δ := div_nonneg (sub_nonneg.mpr hab) hδ.le
        have hpt : ∀ ω, edist (rampMap δ ω a) (rampMap δ ω b) ^ p ≤
            (Set.Ioo (a.val - δ) b.val).indicator (fun _ ↦ ENNReal.ofReal ((b.val -
                a.val) / δ)) ω :=
          fun ω ↦ by
            by_cases hmem : ω ∈ Set.Ioo (a.val - δ) b.val
            · rw [Set.indicator_of_mem hmem, edist_dist]
              have hlip : dist (rampMap δ ω a) (rampMap δ ω b) ≤ (b.val - a.val) / δ :=
                (abs_rampMap_sub_le hδ ω a b).trans_eq
                  (by rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub])
              have hrpow : ((b.val - a.val) / δ) ^ p ≤ (b.val - a.val) / δ := by
                rcases eq_or_lt_of_le hnn with h0 | hpos
                · rw [← h0, Real.zero_rpow hp_pos.ne']
                · exact (Real.rpow_le_rpow_of_exponent_ge hpos ((div_le_one hδ).mpr hsmall.le)
                    hp).trans_eq (Real.rpow_one _)
              exact ((ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hlip) hp_pos.le).trans_eq
                (ENNReal.ofReal_rpow_of_nonneg hnn hp_pos.le)).trans
                  (ENNReal.ofReal_le_ofReal hrpow)
            · rw [hsupp ω hmem, edist_self, ENNReal.zero_rpow_of_pos hp_pos]; exact bot_le
        calc ∫⁻ ω, edist (rampMap δ ω a) (rampMap δ ω b) ^ p ∂P₁
            ≤ ∫⁻ ω, (Set.Ioo (a.val - δ) b.val).indicator
                (fun _ ↦ ENNReal.ofReal ((b.val - a.val) / δ)) ω ∂P₁ := lintegral_mono hpt
          _ = ENNReal.ofReal ((b.val - a.val) / δ) * P₁ (Set.Ioo (a.val - δ) b.val) := by
              rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
          _ ≤ ENNReal.ofReal ((b.val - a.val) / δ) * ENNReal.ofReal (2 * δ) := by
              gcongr; exact hvol.trans (ENNReal.ofReal_le_ofReal (by linarith))
          _ = (2 : ℝ≥0∞) * edist a b ^ (1 : ℝ) := by
              rw [← ENNReal.ofReal_mul hnn, hed_ab, ← ENNReal.ofReal_ofNat 2,
                ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; field_simp [hδ.ne']
  rcases le_total s.val t.val with hst | hts
  · exact hord hst
  · simp_rw [edist_comm (rampMap δ _ s) (rampMap δ _ t), edist_comm s t]; exact hord hts

private lemma rampMap_norm_le_one (δ : ℝ) {p : ℝ} (hp : 1 ≤ p) (t : Set.Icc (0 : ℝ) 1) :
    ∫⁻ ω, ‖rampMap δ ω t‖ₑ ^ p ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpt : ∀ ω, ‖rampMap δ ω t‖ₑ ^ p ≤ 1 := fun ω ↦ by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (rampMap_bounds δ ω t).1]
    exact (ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal (rampMap_bounds δ ω t).2).trans_eq
      ENNReal.ofReal_one) hp_pos.le).trans_eq (ENNReal.one_rpow p)
  exact (lintegral_mono hpt).trans_eq (by
    rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one])

/-- **Sharpness of the Hölder Moment Bound at Critical `q = d`**: at the critical exponent
`q = 1 = Module.finrank ℝ ℝ`, for every `p ≥ 1`, every `γ > 0`, and every bound `K : ℝ≥0`, there
exists a measurable continuous process `X : ℝ → C(Set.Icc (0 : ℝ) 1, ℝ)` on the probability space
`(ℝ, volume.restrict (Set.Icc 0 1))` satisfying the uniform Kolmogorov bound with `q = 1`, `M = 2`,
and `‖X ω t‖ ≤ 1`, whose `p`-th lower Lebesgue integral of the `γ`-Hölder seminorm exceeds `K`. -/
theorem exists_kolmogorov_critical_holder_gt {p γ : ℝ} (hp : 1 ≤ p) (hγ : 0 < γ) (K : ℝ≥0) :
    ∃ X : ℝ → C(Set.Icc (0 : ℝ) 1, ℝ),
      Measurable X ∧
      (∀ s t, ∫⁻ ω, edist (X ω s) (X ω t) ^ p ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
        (2 : ℝ≥0) * edist s t ^ (Module.finrank ℝ ℝ : ℝ)) ∧
      (∀ t, ∫⁻ ω, ‖X ω t‖ₑ ^ p ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ (1 : ℝ≥0)) ∧
      (K : ℝ≥0∞) <
        ∫⁻ ω, (⨆ (s) (t) (_ : s ≠ t), edist (X ω s) (X ω t) / edist s t ^ γ) ^ p
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hγp : 0 < γ * p := mul_pos hγ hp_pos
  let δ : ℝ := min (1 / 2) ((2 * (K : ℝ) + 2) ^ (-(1 / (γ * p))))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  refine ⟨rampMap δ, measurable_rampMap δ,
    fun s t ↦ by simpa [Module.finrank_self] using rampMap_kolmogorov_critical hδ_pos hp s t,
    fun t ↦ by simpa using rampMap_norm_le_one δ hp t, ?_⟩
  let P₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hlow : ∀ ω ∈ Set.Icc (0 : ℝ) (1 / 2), ENNReal.ofReal (δ ^ (-(γ * p))) ≤
      (⨆ (s : Set.Icc (0 : ℝ) 1) (t : Set.Icc (0 : ℝ) 1) (_ : s ≠ t),
        edist (rampMap δ ω s) (rampMap δ ω t) / edist s t ^ γ) ^ p := fun ω hω ↦ by
    let s : Set.Icc (0 : ℝ) 1 := ⟨ω, ⟨hω.1, by linarith [hω.2]⟩⟩
    let t : Set.Icc (0 : ℝ) 1 := ⟨ω + δ, ⟨by linarith [hω.1], by linarith [hω.2]⟩⟩
    have hst : s ≠ t := fun h ↦ by have := congrArg Subtype.val h; dsimp [s, t] at this; linarith
    have hed_st : edist s t = ENNReal.ofReal δ := by
      rw [edist_dist]; congr 1; change |ω - (ω + δ)| = δ
      rw [show ω - (ω + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    have hed_val : edist (rampMap δ ω s) (rampMap δ ω t) = 1 := by
      rw [rampMap_eq_zero_of_le hδ_pos (le_refl ω), rampMap_eq_one_of_le hδ_pos (le_refl (ω + δ)),
        edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_one, ENNReal.ofReal_one]
    have hquot : ENNReal.ofReal (δ ^ (-γ)) ≤
        ⨆ (s : Set.Icc (0 : ℝ) 1) (t : Set.Icc (0 : ℝ) 1) (_ : s ≠ t),
          edist (rampMap δ ω s) (rampMap δ ω t) / edist s t ^ γ :=
      le_trans (by rw [hed_val, hed_st, ENNReal.ofReal_rpow_of_pos hδ_pos, Real.rpow_neg hδ_pos.le,
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hδ_pos γ), one_div])
        (le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl)))
    exact (by rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hδ_pos (-γ)),
      ← Real.rpow_mul hδ_pos.le]; congr 2; ring :
      ENNReal.ofReal (δ ^ (-(γ * p))) = ENNReal.ofReal (δ ^ (-γ)) ^ p).trans_le
      (ENNReal.rpow_le_rpow hquot hp_pos.le)
  have hP_half : P₁ (Set.Icc (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc_right (by norm_num)),
      Real.volume_Icc, sub_zero]
  have hδ_inv : 2 * (K : ℝ) + 2 ≤ δ ^ (-(γ * p)) := by
    have h1 : δ ^ (γ * p) ≤ (2 * (K : ℝ) + 2)⁻¹ := by
      have hpow := Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hγp.le
      rwa [← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel hγp.ne',
        Real.rpow_neg_one] at hpow
    rw [Real.rpow_neg hδ_pos.le]
    exact (le_inv_comm₀ (Real.rpow_pos_of_pos hδ_pos _) (by positivity)).mp h1
  have hlt : (K : ℝ≥0∞) < ENNReal.ofReal (1 / 2) * ENNReal.ofReal (δ ^ (-(γ * p))) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  calc (K : ℝ≥0∞) < ENNReal.ofReal (δ ^ (-(γ * p))) * P₁ (Set.Icc (0 : ℝ) (1 / 2)) := by
        rwa [hP_half, mul_comm]
    _ = ∫⁻ _ω in Set.Icc (0 : ℝ) (1 / 2), ENNReal.ofReal (δ ^ (-(γ * p))) ∂P₁ :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ω, (⨆ (s : Set.Icc (0 : ℝ) 1) (t : Set.Icc (0 : ℝ) 1) (_ : s ≠ t),
          edist (rampMap δ ω s) (rampMap δ ω t) / edist s t ^ γ) ^ p ∂P₁ :=
        (setLIntegral_mono' measurableSet_Icc hlow).trans (setLIntegral_le_lintegral _ _)

/-- **Sharpness of $C(T, F)$-Tightness at Critical `q = d`**: at the critical exponent
`q = 1 = Module.finrank ℝ ℝ`, for every `p ≥ 1`, there exists a sequence of measurable continuous
processes `X : ℕ → ℝ → C(Set.Icc (0 : ℝ) 1, ℝ)` on `(ℝ, volume.restrict (Set.Icc 0 1))`
satisfying a uniform Kolmogorov bound with `q = 1`, `M = 2`, and uniform pointwise bound `B = 1`,
whose sequence of pushforward laws is not tight in `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem exists_kolmogorov_critical_not_isTightMeasureSet {p : ℝ} (hp : 1 ≤ p) :
    ∃ X : ℕ → ℝ → C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ n, Measurable (X n)) ∧
      (∀ n s t, ∫⁻ ω, edist (X n ω s) (X n ω t) ^ p ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤
        (2 : ℝ≥0) * edist s t ^ (Module.finrank ℝ ℝ : ℝ)) ∧
      (∀ n t, ∫⁻ ω, ‖X n ω t‖ₑ ^ p ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ (1 : ℝ≥0)) ∧
      ¬ IsTightMeasureSet (Set.range fun n ↦ (volume.restrict (Set.Icc (0 : ℝ) 1)).map (X n)) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n + 2 : ℕ) : ℝ)
  have hδ_pos : ∀ n, 0 < δ n := fun _ ↦ by dsimp only [δ]; positivity
  have hδ_half : ∀ n, δ n ≤ 1 / 2 := fun n ↦
    div_le_div_of_nonneg_left zero_le_one zero_lt_two (by exact_mod_cast Nat.le_add_left 2 n)
  let X : ℕ → ℝ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun n ↦ rampMap (δ n)
  refine ⟨X, fun n ↦ measurable_rampMap (δ n),
    fun n s t ↦ by simpa [Module.finrank_self] using rampMap_kolmogorov_critical (hδ_pos n) hp s t,
    fun n t ↦ by simpa using rampMap_norm_le_one (δ n) hp t, fun htight ↦ ?_⟩
  have _ : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨δ_mod, hδ_mod_pos, hmod⟩ :=
    htight.exists_measure_continuity_modulus_le (1 / 2) (by norm_num) (1 / 4) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_mod_pos
  have hδn_lt : δ n < δ_mod := lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by exact_mod_cast Nat.succ_le_succ (Nat.le_succ n))) hn
  let P₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let Bmod : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
    {γ | ∃ s t, dist s t < δ_mod ∧ (1 / 2 : ℝ) ≤ dist (γ s) (γ t)}
  have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ (X n) ⁻¹' Bmod := fun ω hω ↦ by
    refine ⟨⟨ω, ⟨hω.1, by linarith [hω.2]⟩⟩,
      ⟨ω + δ n, ⟨by linarith [hω.1, hδ_pos n], by linarith [hω.2, hδ_half n]⟩⟩, ?_, ?_⟩
    · change |ω - (ω + δ n)| < δ_mod
      rw [show ω - (ω + δ n) = -δ n by ring, abs_neg, abs_of_pos (hδ_pos n)]; exact hδn_lt
    · change (1 / 2 : ℝ) ≤ dist (rampMap (δ n) ω _) (rampMap (δ n) ω _)
      rw [rampMap_eq_zero_of_le (hδ_pos n) (le_refl ω),
        rampMap_eq_one_of_le (hδ_pos n) (le_refl (ω + δ n)), Real.dist_eq]; norm_num
  have hle : ENNReal.ofReal (1 / 2) ≤ (1 / 4 : ℝ≥0∞) := by
    calc ENNReal.ofReal (1 / 2) = P₁ (Set.Icc (0 : ℝ) (1 / 2)) := by
          rw [Measure.restrict_apply measurableSet_Icc,
            Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc_right (by norm_num)),
            Real.volume_Icc, sub_zero]
      _ ≤ (P₁.map (X n)) Bmod :=
          (measure_mono hsub).trans (Measure.le_map_apply (measurable_rampMap (δ n)).aemeasurable _)
      _ ≤ 1 / 4 := hmod _ ⟨n, rfl⟩
  rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  norm_num at hle

end WitnessesAndSharpness

end ProbabilityTheory
