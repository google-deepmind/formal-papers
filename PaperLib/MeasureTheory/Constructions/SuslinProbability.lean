module

public import PaperLib.MeasureTheory.Constructions.SuslinSpace
public import Mathlib.MeasureTheory.Measure.DiracProba

import PaperLib.MeasureTheory.Constructions.FilippovSelection
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Polishness, Giry–Borel Coincidence, and Schwartz's Suslin Equivalence on Probability Measures

This module establishes the topological and Borel structure of `MeasureTheory.ProbabilityMeasure X`
equipped with the narrow (weak) topology of convergence against bounded continuous nonnegative
functions and the Giry $\sigma$-field:

1. **Separability, Giry–Borel coincidence, and Polishness**: narrow separability on separable
   pseudometrizable spaces with measurable open sets (without requiring Borel or standard Borel
   assumptions), Giry–Borel coincidence (`BorelSpace (ProbabilityMeasure X)`) and evaluation
   measurability on second-countable pseudometrizable Borel spaces (building on
   `TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace`), and Polishness of `ProbabilityMeasure X`
   when $X$ is a Polish Borel space.
2. **Outer approximation, closed Dirac embedding, and Schwartz's Suslin equivalence**:
   `HasOuterApproxClosed X` and continuous $[0, 1]$-valued outer approximation of closed indicators
   on completely regular hereditarily Lindelöf spaces, narrow Hausdorffness on completely regular
   Suslin Borel spaces, Giry measurability and closed topological embedding of `diracProba`, and
   Schwartz's theorem that `ProbabilityMeasure X` is Suslin if and only if $X$ is Suslin on any
   $T_{3\frac{1}{2}}$ Borel space $X$.

## Main declarations

- `MeasureTheory.ProbabilityMeasure.instSeparableSpaceOfOpensMeasurableSpace`,
  `MeasureTheory.ProbabilityMeasure.instSecondCountableTopologyOfOpensMeasurableSpace`,
  `MeasureTheory.ProbabilityMeasure.measurableSpace_eq_borel`,
  `MeasureTheory.ProbabilityMeasure.measurable_iff_forall_measurableSet_apply`,
  `MeasureTheory.ProbabilityMeasure.instPolishSpace`: separability, second-countability,
  Giry–Borel coincidence, measurable map characterization, and Polishness of
  `ProbabilityMeasure X`.
- `HasOuterApproxClosed.of_completelyRegularSpace_of_hereditarilyLindelofSpace`,
  `MeasureTheory.exists_continuous_Icc_tendsto_indicator_of_isClosed`: continuous $[0, 1]$-valued
  outer approximation of closed sets (implying narrow Hausdorffness of `ProbabilityMeasure X` via
  `MeasureTheory.ProbabilityMeasure.t2Space`).
- `MeasureTheory.measurable_diracProba`, `MeasureTheory.isClosedEmbedding_diracProba`,
  `MeasureTheory.IsSuslinSpace.probabilityMeasure`,
  `MeasureTheory.isSuslinSpace_probabilityMeasure_iff`: Giry measurability and closed embedding of
  the Dirac map, and Schwartz's Suslin equivalence for `ProbabilityMeasure X`.

## References

* Austin Brown, Jeffrey S. Rosenthal, *Upper and lower bounds on the subgeometric convergence of
  adaptive Markov chain Monte Carlo*, arXiv:2411.17084 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Filter Topology TopologicalSpace MeasureTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology BoundedContinuousFunction

section PolishAndBorelProbability
namespace MeasureTheory.ProbabilityMeasure

private noncomputable def rationalSupportMeasure {X : Type*} [MeasurableSpace X] (x : ℕ → X)
    (c : {L : List (ℕ × ℕ) // (L.map Prod.snd).sum ≠ 0}) : ProbabilityMeasure X := by
  let L := c.val
  let M : ℕ := (L.map Prod.snd).sum
  let μ : Measure X :=
    (M : ℝ≥0∞)⁻¹ • (L.map fun kw : ℕ × ℕ ↦ (kw.2 : ℝ≥0∞) • Measure.dirac (x kw.1)).sum
  have hsum_univ :
      (L.map fun kw : ℕ × ℕ ↦ (kw.2 : ℝ≥0∞) • Measure.dirac (x kw.1)).sum Set.univ = M := by
    dsimp only [M]
    induction L with
    | nil => simp
    | cons kw tail ih => simp [ih]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, smul_eq_mul, hsum_univ]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr c.property) (ENNReal.natCast_ne_top M)
  exact ⟨μ, hprob⟩

private lemma rationalSupportMeasure_apply_ge {X : Type*} [MeasurableSpace X] (x : ℕ → X)
    {N wN M : ℕ} (k w : Fin N → ℕ) (hw_tot : (∑ j : Fin N, w j) + wN = M)
    (L : List (ℕ × ℕ)) (hL_def : L = (List.ofFn fun j : Fin N ↦ (k j, w j)) ++ [(0, wN)])
    (hL : (L.map Prod.snd).sum ≠ 0)
    {U : Set X} (hU : MeasurableSet U) (J : Finset (Fin N)) (hJU : ∀ j ∈ J, x (k j) ∈ U) :
    (∑ j ∈ J, (w j : ℝ≥0∞)) * (M : ℝ≥0∞)⁻¹ ≤
      (rationalSupportMeasure x ⟨L, hL⟩ : Measure X) U := by
  have hlist_sum : ∀ {m : ℕ} (f : Fin m → Measure X),
      (List.ofFn f).sum U = ∑ j : Fin m, f j U := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, add_apply, ih]
  have hM_eq : (L.map Prod.snd).sum = M := by
    rw [hL_def, ← hw_tot]
    simp [List.map_ofFn, Function.comp_def, List.sum_ofFn]
  dsimp only [rationalSupportMeasure]
  simp only [ProbabilityMeasure.coe_mk, smul_apply, smul_eq_mul, hM_eq]
  rw [mul_comm]
  refine mul_le_mul_right ?_ _
  have hmap : (L.map fun kw : ℕ × ℕ ↦ (kw.2 : ℝ≥0∞) • Measure.dirac (x kw.1)) =
      (List.ofFn fun j : Fin N ↦ (w j : ℝ≥0∞) • Measure.dirac (x (k j))) ++
        [(wN : ℝ≥0∞) • Measure.dirac (x 0)] := by
    rw [hL_def]; simp [List.map_ofFn, Function.comp_def]
  rw [hmap, List.sum_append, List.sum_singleton, add_apply, hlist_sum]
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ J))
  refine Finset.sum_le_sum fun j hj ↦ ?_
  simp [Measure.dirac_apply' _ hU, Set.indicator_of_mem (hJU j hj)]

private lemma levyProkhorovDist_rationalSupportMeasure_lt {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {x : ℕ → X} (hx : DenseRange x) {r : ℝ}
    {E : ℕ → Set X} (hE_meas : ∀ n, MeasurableSet (E n))
    (hE_bdd : ∀ n, Bornology.IsBounded (E n))
    (hE_diam : ∀ n, Metric.diam (E n) ≤ min r 1 / 4)
    (hE_disj : Pairwise (Disjoint on E))
    (P : ProbabilityMeasure X) (hr : 0 < r) {N : ℕ}
    (hN_tail : (P : Measure X) (⋃ j ∈ Set.Iio N, E j)ᶜ < ENNReal.ofReal (min r 1 / 4)) :
    ∃ c : {L : List (ℕ × ℕ) // (L.map Prod.snd).sum ≠ 0},
      levyProkhorovDist (P : Measure X) (rationalSupportMeasure x c : Measure X) < r := by
  classical
  set ε : ℝ := min r 1
  have hε_pos : 0 < ε := lt_min hr zero_lt_one
  have hε4_pos : 0 < ε / 4 := by positivity
  have hk_ex : ∀ j : Fin N, ∃ m : ℕ, ∀ z ∈ E j, dist z (x m) ≤ ε / 2 := fun j ↦ by
    by_cases hj : (E j).Nonempty
    · obtain ⟨y, hy⟩ := hj
      obtain ⟨m, hm⟩ := hx.exists_dist_lt y hε4_pos
      refine ⟨m, fun z hz ↦ ?_⟩
      have hzy : dist z y ≤ ε / 4 :=
        (Metric.dist_le_diam_of_mem (hE_bdd j) hz hy).trans (hE_diam j)
      linarith [dist_triangle z y (x m)]
    · exact ⟨0, fun z hz ↦ absurd ⟨z, hz⟩ hj⟩
  choose k hk_dist using hk_ex
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((N : ℝ) / (ε / 4))
  let M : ℕ := max M₀ 1
  have hM_pos_nat : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right M₀ 1)
  have hM_ne : M ≠ 0 := hM_pos_nat.ne'
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos_nat
  have hNM_le : (N : ℝ) / M ≤ ε / 4 := by
    have h1 : (N : ℝ) / (ε / 4) < M := hM₀.trans_le (Nat.cast_le.mpr (le_max_left M₀ 1))
    rw [div_le_iff₀ hM_pos]
    linarith [(div_lt_iff₀ hε4_pos).mp h1]
  let w : Fin N → ℕ := fun j ↦ ⌊(M : ℝ) * (P (E j) : ℝ)⌋₊
  have hw_sum_le : ∑ j : Fin N, w j ≤ M := by
    have hreal : (∑ j : Fin N, (w j : ℝ)) ≤ M := by
      calc
        ∑ j : Fin N, (w j : ℝ)
          ≤ ∑ j : Fin N, (M : ℝ) * (P : Measure X).real (E j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]
            exact Nat.floor_le (by positivity)
        _ = (M : ℝ) * ∑ j : Fin N, (P : Measure X).real (E j) := (Finset.mul_sum _ _ _).symm
        _ = (M : ℝ) * (P : Measure X).real (⋃ j : Fin N, E j) := by
            congr 1
            rw [measureReal_iUnion_fintype]
            · exact fun i j hij ↦ hE_disj (Fin.val_ne_of_ne hij)
            · exact fun j ↦ hE_meas j
        _ ≤ (M : ℝ) * 1 := by
            gcongr
            rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]
            exact_mod_cast P.apply_le_one _
        _ = M := mul_one _
    exact_mod_cast hreal
  let wN : ℕ := M - ∑ j : Fin N, w j
  have hw_tot : (∑ j : Fin N, w j) + wN = M := Nat.add_sub_of_le hw_sum_le
  let L : List (ℕ × ℕ) := (List.ofFn fun j : Fin N ↦ (k j, w j)) ++ [(0, wN)]
  have hL : (L.map Prod.snd).sum ≠ 0 := by
    rw [show (L.map Prod.snd).sum = (∑ j : Fin N, w j) + wN by
      simp [L, List.map_ofFn, Function.comp_def, List.sum_ofFn], hw_tot]
    exact hM_ne
  refine ⟨⟨L, hL⟩, lt_of_le_of_lt
    (levyProkhorovDist_le_of_forall_le (P : Measure X)
      (rationalSupportMeasure x ⟨L, hL⟩ : Measure X) (δ := 3 * ε / 4) (by positivity) ?_)
    (by linarith [min_le_left r 1] : 3 * ε / 4 < r)⟩
  intro δ B hδ_gt _
  let J : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ (B ∩ E j).Nonempty
  have hJ_mem : ∀ j ∈ J, x (k j) ∈ Metric.thickening δ B := by
    intro j hj
    obtain ⟨z, hzB, hzE⟩ := (Finset.mem_filter.mp hj).2
    rw [Metric.mem_thickening_iff]
    exact ⟨z, hzB, by rw [dist_comm]; linarith [hk_dist j z hzE]⟩
  have hQ_ge := rationalSupportMeasure_apply_ge x k w hw_tot L rfl hL
    Metric.isOpen_thickening.measurableSet J hJ_mem
  have hPB_cover : B ⊆ (⋃ j ∈ J, E j) ∪ (⋃ j ∈ Set.Iio N, E j)ᶜ := fun z hzB ↦ by
    by_cases hz_in : z ∈ ⋃ j ∈ Set.Iio N, E j
    · rcases mem_iUnion₂.mp hz_in with ⟨j, hjN, hzE⟩
      exact Or.inl (mem_iUnion₂.mpr
        ⟨⟨j, hjN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hzB, hzE⟩⟩, hzE⟩)
    · exact Or.inr hz_in
  have hPJ_le : (P : Measure X) (⋃ j ∈ J, E j) ≤
      (∑ j ∈ J, (w j : ℝ≥0∞)) * (M : ℝ≥0∞)⁻¹ + ENNReal.ofReal (ε / 4) := by
    have hreal : (P : Measure X).real (⋃ j ∈ J, E j) ≤ (∑ j ∈ J, (w j : ℝ)) / M + ε / 4 := by
      calc
        (P : Measure X).real (⋃ j ∈ J, E j)
          ≤ ∑ j ∈ J, (P : Measure X).real (E j) := measureReal_biUnion_finset_le J _
        _ ≤ ∑ j ∈ J, (((w j : ℝ) + 1) / M) := Finset.sum_le_sum fun j _ ↦ by
            rw [le_div_iff₀ hM_pos, mul_comm, ProbabilityMeasure.measureReal_eq_coe_coeFn]
            exact (Nat.lt_floor_add_one _).le
        _ = (∑ j ∈ J, (w j : ℝ)) / M + (J.card : ℝ) / M := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              mul_one, add_div]
        _ ≤ (∑ j ∈ J, (w j : ℝ)) / M + (N : ℝ) / M := by
            gcongr; exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin N)
        _ ≤ (∑ j ∈ J, (w j : ℝ)) / M + ε / 4 := by linarith
    have hofReal := ENNReal.ofReal_le_ofReal hreal
    rw [ofReal_measureReal (measure_ne_top (P : Measure X) _),
      ENNReal.ofReal_add
        (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hM_pos.le) hε4_pos.le,
      ENNReal.ofReal_div_of_pos hM_pos, ← Nat.cast_sum, ENNReal.ofReal_natCast,
      Nat.cast_sum, ENNReal.ofReal_natCast M, div_eq_mul_inv] at hofReal
    exact hofReal
  calc
    (P : Measure X) B
      ≤ (P : Measure X) (⋃ j ∈ J, E j) + (P : Measure X) (⋃ j ∈ Set.Iio N, E j)ᶜ :=
        (measure_mono hPB_cover).trans (measure_union_le _ _)
    _ ≤ ((∑ j ∈ J, (w j : ℝ≥0∞)) * (M : ℝ≥0∞)⁻¹ + ENNReal.ofReal (ε / 4)) +
          ENNReal.ofReal (ε / 4) := add_le_add hPJ_le hN_tail.le
    _ ≤ (rationalSupportMeasure x ⟨L, hL⟩ : Measure X) (Metric.thickening δ B) +
          (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) := by
        rw [add_assoc]; exact add_le_add hQ_ge le_rfl
    _ ≤ (rationalSupportMeasure x ⟨L, hL⟩ : Measure X) (Metric.thickening δ B) +
          ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add hε4_pos.le hε4_pos.le]; gcongr; linarith

/-- If $X$ is a separable pseudometrizable space whose $\sigma$-field contains all open sets, then
`ProbabilityMeasure X` is separable in the narrow topology. -/
instance (priority := 100) instSeparableSpaceOfOpensMeasurableSpace (X : Type*)
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    SeparableSpace (ProbabilityMeasure X) := by
  rcases isEmpty_or_nonempty X with _ | _
  · have : IsEmpty (ProbabilityMeasure X) := ⟨fun P ↦ isEmptyElim P.nonempty.some⟩
    infer_instance
  · let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    let x : ℕ → X := denseSeq X
    let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
    suffices hLP : SeparableSpace (LevyProkhorov (ProbabilityMeasure X)) from
      e.symm.surjective.denseRange.separableSpace e.symm.continuous
    let seq : {L : List (ℕ × ℕ) // (L.map Prod.snd).sum ≠ 0} →
        LevyProkhorov (ProbabilityMeasure X) :=
      fun c ↦ LevyProkhorov.ofMeasure (rationalSupportMeasure x c)
    refine ⟨⟨Set.range seq, countable_range seq, Metric.denseRange_iff.mpr ?_⟩⟩
    intro P_LP r hr
    have hε4_pos : 0 < min r 1 / 4 := by positivity
    obtain ⟨E, hE_meas, hE_bdd, hE_diam, hE_cov, hE_disj⟩ :=
      SeparableSpace.exists_measurable_partition_diam_le X hε4_pos
    have hexhaust := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
      (μ := (P_LP.toMeasure : Measure X)) (fun n ↦ (hE_meas n).nullMeasurableSet) hE_disj
    obtain ⟨N, hN⟩ := (tendsto_atTop_nhds.mp hexhaust)
      (Set.Iio (ENNReal.ofReal (min r 1 / 4))) (ENNReal.ofReal_pos.mpr hε4_pos) isOpen_Iio
    have hrew : (⋃ i, ⋃ (_ : N ≤ i), E i) = (⋃ i, ⋃ (_ : i < N), E i)ᶜ := by
      simpa only [mem_Iio, compl_Iio, mem_Ici] using
        (biUnion_compl_eq_of_pairwise_disjoint_of_iUnion_eq_univ hE_cov hE_disj (Set.Iio N)).symm
    have hN_tail : (P_LP.toMeasure : Measure X) (⋃ j ∈ Set.Iio N, E j)ᶜ <
        ENNReal.ofReal (min r 1 / 4) := by
      simpa only [Function.comp_apply, mem_Iio, ← hrew] using hN N le_rfl
    obtain ⟨c, hc⟩ := levyProkhorovDist_rationalSupportMeasure_lt (denseRange_denseSeq X)
      hE_meas hE_bdd hE_diam hE_disj P_LP.toMeasure hr hN_tail
    refine ⟨c, ?_⟩
    rw [LevyProkhorov.dist_probabilityMeasure_def]
    exact hc

/-- On a second-countable pseudometrizable space with measurable open sets, `ProbabilityMeasure X`
is second-countable in the narrow topology. -/
instance (priority := 100) instSecondCountableTopologyOfOpensMeasurableSpace (X : Type*)
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    SecondCountableTopology (ProbabilityMeasure X) := by
  let _ : PseudoMetricSpace (ProbabilityMeasure X) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure X)
  exact UniformSpace.secondCountable_of_separable (ProbabilityMeasure X)

/-- Explicit equality between the Giry `MeasurableSpace` and `borel (ProbabilityMeasure X)` on a
second-countable pseudometrizable Borel space $X$. -/
theorem measurableSpace_eq_borel (X : Type*) [TopologicalSpace X] [PseudoMetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) = borel (ProbabilityMeasure X) :=
  BorelSpace.measurable_eq

/-- On any measurable spaces $T$ and $X$, a map $\lambda : T \to \mathcal{P}(X)$ is measurable for
the Giry $\sigma$-field if and only if $t \mapsto \lambda_t(C)$ is measurable for every measurable
set $C \subseteq X$. -/
theorem measurable_iff_forall_measurableSet_apply {T X : Type*} [MeasurableSpace T]
    [MeasurableSpace X] {f : T → ProbabilityMeasure X} :
    Measurable f ↔ ∀ C : Set X, MeasurableSet C → Measurable (fun t ↦ (f t : Measure X) C) :=
  ⟨fun hf _ hC ↦ (Measure.measurable_coe hC).comp hf.subtypeVal,
    fun h ↦ (Measure.measurable_of_measurable_coe (fun t ↦ (f t : Measure X)) h).subtype_mk⟩

/-- On a second-countable pseudometrizable Borel space $X$, a map $\lambda : T \to \mathcal{P}(X)$
is $(\Sigma_T, \mathcal{B}(\mathcal{P}(X)))$-measurable if and only if $t \mapsto \lambda_t(C)$ is
$\Sigma_T$-measurable for every $C \in \mathcal{B}(X)$. -/
theorem measurable_borel_iff_forall_measurableSet_apply {T X : Type*} [MeasurableSpace T]
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {f : T → ProbabilityMeasure X} :
    @Measurable T (ProbabilityMeasure X) _ (borel (ProbabilityMeasure X)) f ↔
      ∀ C : Set X, MeasurableSet C → Measurable (fun t ↦ (f t : Measure X) C) := by
  rw [← measurableSpace_eq_borel X]
  exact measurable_iff_forall_measurableSet_apply

private lemma exists_closedBall_compl_le_of_cauchySeq {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {u : ℕ → LevyProkhorov (ProbabilityMeasure X)}
    (hu : CauchySeq u) {x : ℕ → X} (hx : DenseRange x) {εr : ℝ} (hεr_pos : 0 < εr) (m : ℕ) :
    ∃ R : ℕ, ∀ n : ℕ,
      ((u n).toMeasure : Measure X)
        (⋃ k ≤ R, Metric.closedBall (x k) ((1 / 2 : ℝ) ^ (m + 1)))ᶜ ≤
          ENNReal.ofReal (εr * (1 / 2 : ℝ) ^ (m + 1)) := by
  let P : ℕ → ProbabilityMeasure X := fun n ↦ (u n).toMeasure
  let r1 : ℝ := (1 / 2 : ℝ) ^ (m + 1)
  let r2 : ℝ := (1 / 2 : ℝ) ^ (m + 2)
  let η : ℝ := min r2 (εr * r2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨Nm, hNm⟩ := Metric.cauchySeq_iff.mp hu η hη_pos
  have hcov_m : (⋃ k : ℕ, Metric.ball (x k) r2) = Set.univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := hx.exists_dist_lt z (by positivity : 0 < r2)
    exact ⟨k, by simpa [Metric.mem_ball, dist_comm] using hk⟩
  have hR_each : ∀ j : Fin (Nm + 1), ∃ R : ℕ,
      (P j : Measure X) (⋃ k ≤ R, Metric.ball (x k) r2)ᶜ ≤ ENNReal.ofReal η := fun j ↦ by
    have hanti : Antitone (fun R : ℕ ↦ (⋃ k ≤ R, Metric.ball (x k) r2)ᶜ) :=
      fun R₁ R₂ hR ↦ compl_subset_compl.mpr
        (iUnion₂_mono' fun k (hk : k ≤ R₁) ↦ ⟨k, hk.trans hR, Subset.rfl⟩)
    have hiInter : (⋂ R : ℕ, (⋃ k ≤ R, Metric.ball (x k) r2)ᶜ) = ∅ := by
      rw [← compl_iUnion]
      suffices h_eq : (⋃ R : ℕ, ⋃ k ≤ R, Metric.ball (x k) r2) = Set.univ by
        rw [h_eq, compl_univ]
      refine Subset.antisymm (subset_univ _) ?_
      rw [← hcov_m]
      exact iUnion_subset fun k z hzk ↦ mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨k, le_rfl, hzk⟩⟩
    have htend : Tendsto
        (fun R : ℕ ↦ (P j : Measure X) (⋃ k ≤ R, Metric.ball (x k) r2)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop
        (fun R ↦ (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
          Metric.isOpen_ball).measurableSet.compl.nullMeasurableSet)
        hanti ⟨0, measure_ne_top (P j : Measure X) _⟩
      rwa [hiInter, measure_empty] at h
    obtain ⟨R, hR⟩ := (tendsto_atTop_nhds.mp htend)
      (Set.Iio (ENNReal.ofReal η)) (ENNReal.ofReal_pos.mpr hη_pos) isOpen_Iio
    exact ⟨R, (hR R le_rfl).le⟩
  choose R_of hR_of using hR_each
  let Rm : ℕ := Finset.univ.sup R_of
  let Am : Set X := ⋃ k ≤ Rm, Metric.ball (x k) r2
  let Fm : Set X := ⋃ k ≤ Rm, Metric.closedBall (x k) r1
  have hr2_le_r1 : r2 ≤ r1 := by
    change (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ (m + 1)
    rw [pow_succ (1 / 2 : ℝ) (m + 1)]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) by positivity]
  have hsum_r2 : r2 + r2 = r1 := by
    change (1 / 2 : ℝ) ^ (m + 2) + (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ (m + 1)
    rw [pow_succ (1 / 2 : ℝ) (m + 1)]; ring
  have hAF : Am ⊆ Fm :=
    iUnion₂_mono fun k _ ↦
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr2_le_r1)
  have hthick_sub : Metric.thickening η Fmᶜ ⊆ Amᶜ := fun z hz hzA ↦ by
    obtain ⟨y, hyFc, hyz⟩ := Metric.mem_thickening_iff.mp hz
    rcases mem_iUnion₂.mp hzA with ⟨k, hkR, hzk⟩
    apply hyFc
    refine mem_iUnion₂.mpr ⟨k, hkR, Metric.mem_closedBall.mpr ?_⟩
    have hyz' : dist y z < r2 := by rw [dist_comm]; exact hyz.trans_le (min_le_left _ _)
    linarith [dist_triangle y z (x k), Metric.mem_ball.mp hzk]
  have hFm_closed : IsClosed Fm :=
    (Set.finite_le_nat Rm).isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
  have hP_Am : ∀ j ≤ Nm, (P j : Measure X) Amᶜ ≤ ENNReal.ofReal η := fun j hj ↦ by
    let j' : Fin (Nm + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    refine (measure_mono (compl_subset_compl.mpr ?_)).trans (hR_of j')
    exact iUnion₂_mono' fun k (hk : k ≤ R_of j') ↦
      ⟨k, hk.trans (Finset.le_sup (f := R_of) (Finset.mem_univ j')), Subset.rfl⟩
  refine ⟨Rm, fun n ↦ ?_⟩
  by_cases hn : n ≤ Nm
  · calc
      (P n : Measure X) Fmᶜ ≤ (P n : Measure X) Amᶜ := measure_mono (compl_subset_compl.mpr hAF)
      _ ≤ ENNReal.ofReal η := hP_Am n hn
      _ ≤ ENNReal.ofReal (εr * r1) := by
        gcongr
        have : η ≤ εr * r2 := min_le_right _ _
        nlinarith
  · have hdist_lt : dist (u Nm) (u n) < η := hNm Nm le_rfl n (Nat.le_of_not_ge hn)
    have hedist_lt :
        levyProkhorovEDist (P Nm : Measure X) (P n : Measure X) < ENNReal.ofReal η := by
      rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist] at hdist_lt
      exact (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)).mpr hdist_lt
    have hright :=
      right_measure_le_of_levyProkhorovEDist_lt hedist_lt hFm_closed.measurableSet.compl
    rw [ENNReal.toReal_ofReal hη_pos.le] at hright
    calc
      (P n : Measure X) Fmᶜ
        ≤ (P Nm : Measure X) (Metric.thickening η Fmᶜ) + ENNReal.ofReal η := hright
      _ ≤ (P Nm : Measure X) Amᶜ + ENNReal.ofReal η := add_le_add (measure_mono hthick_sub) le_rfl
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add (hP_Am Nm le_rfl) le_rfl
      _ = ENNReal.ofReal (η + η) := (ENNReal.ofReal_add hη_pos.le hη_pos.le).symm
      _ ≤ ENNReal.ofReal (εr * r1) := by
        gcongr
        have hle : η ≤ εr * r2 := min_le_right _ _
        rw [← hsum_r2, mul_add]; linarith

private lemma isTightMeasureSet_range_of_cauchySeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {u : ℕ → LevyProkhorov (ProbabilityMeasure X)} (hu : CauchySeq u) :
    IsTightMeasureSet
      {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ range fun n ↦ (u n).toMeasure} := by
  let P : ℕ → ProbabilityMeasure X := fun n ↦ (u n).toMeasure
  have : Nonempty X := (P 0).nonempty
  let x : ℕ → X := denseSeq X
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε_pos
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    simpa using hε1
  · have hε_ne_top : ε ≠ ⊤ := (hε1.trans_le le_top).ne_top
    let εr : ℝ := ε.toReal
    have hεr_pos : 0 < εr := ENNReal.toReal_pos hε_pos.ne' hε_ne_top
    let r1 : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m + 1)
    choose R hR_bound using
      exists_closedBall_compl_le_of_cauchySeq hu (denseRange_denseSeq X) hεr_pos
    let K : Set X := ⋂ m : ℕ, ⋃ k ≤ R m, Metric.closedBall (x k) (r1 m)
    have hK_closed : IsClosed K :=
      isClosed_iInter fun m ↦
        (Set.finite_le_nat (R m)).isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
    have hK_tb : TotallyBounded K := by
      rw [Metric.totallyBounded_iff]
      intro δ hδ
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
      refine ⟨x '' Set.Iic (R m), (Set.finite_Iic (R m)).image x, fun z hz ↦ ?_⟩
      rcases mem_iUnion₂.mp (mem_iInter.mp hz m) with ⟨k, hkR, hzk⟩
      refine mem_iUnion₂.mpr ⟨x k, ⟨k, hkR, rfl⟩, Metric.mem_ball.mpr ?_⟩
      have hle : r1 m ≤ (1 / 2 : ℝ) ^ m := by
        change (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m
        rw [pow_succ]
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
      exact (Metric.mem_closedBall.mp hzk).trans_lt (hle.trans_lt hm)
    refine ⟨K, hK_tb.isCompact_of_isClosed hK_closed, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [show Kᶜ = ⋃ m : ℕ, (⋃ k ≤ R m, Metric.closedBall (x k) (r1 m))ᶜ from compl_iInter _]
    calc
      (P n : Measure X) (⋃ m : ℕ, (⋃ k ≤ R m, Metric.closedBall (x k) (r1 m))ᶜ)
        ≤ ∑' m : ℕ, (P n : Measure X) (⋃ k ≤ R m, Metric.closedBall (x k) (r1 m))ᶜ :=
          measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (εr * r1 m) := by gcongr with m; exact hR_bound m n
      _ = ENNReal.ofReal εr * ∑' m : ℕ, ((1 / 2 : ℝ≥0∞) ^ (m + 1)) := by
          have hterm : ∀ m : ℕ,
              ENNReal.ofReal (εr * r1 m) =
                ENNReal.ofReal εr * (1 / 2 : ℝ≥0∞) ^ (m + 1) := fun m ↦ by
            rw [ENNReal.ofReal_mul hεr_pos.le, ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
          simp_rw [hterm, ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal εr := by
          rw [ENNReal.tsum_geometric_add_one, one_div, ← ENNReal.inv_two_add_inv_two,
            ENNReal.add_sub_cancel_right (by simp), ENNReal.mul_inv_cancel (by simp) (by simp),
            mul_one]
      _ = ε := ENNReal.ofReal_toReal hε_ne_top

/-- **Polishness of `ProbabilityMeasure X`**: if $X$ is a Polish space equipped with its Borel
$\sigma$-field $\mathcal{B}(X)$, then `ProbabilityMeasure X` is a Polish space in the narrow
topology. -/
instance instPolishSpace (X : Type*) [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    PolishSpace (ProbabilityMeasure X) := by
  let _ : MetricSpace X := TopologicalSpace.completelyMetrizableMetric X
  have : CompleteSpace X := TopologicalSpace.complete_completelyMetrizableMetric X
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  have hsep_LP : SeparableSpace (LevyProkhorov (ProbabilityMeasure X)) :=
    e.surjective.denseRange.separableSpace e.continuous
  have hsc_LP : SecondCountableTopology (LevyProkhorov (ProbabilityMeasure X)) :=
    UniformSpace.secondCountable_of_separable _
  have hcomp_LP : CompleteSpace (LevyProkhorov (ProbabilityMeasure X)) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    let P : ℕ → ProbabilityMeasure X := fun n ↦ (u n).toMeasure
    have hcomp_P : IsCompact (closure (range P)) :=
      isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_range_of_cauchySeq hu)
    have hcomp_img : IsCompact (e '' closure (range P)) := hcomp_P.image e.continuous
    have hsub : closure (range u) ⊆ e '' closure (range P) := by
      refine closure_minimal ?_ hcomp_img.isClosed
      rintro _ ⟨n, rfl⟩
      exact ⟨P n, subset_closure (mem_range_self n), e.apply_symm_apply (u n)⟩
    have hcomp_u : IsCompact (closure (range u)) :=
      hcomp_img.of_isClosed_subset isClosed_closure hsub
    obtain ⟨L, -, φ, hφ_mono, hφ_lim⟩ :=
      hcomp_u.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))
    exact ⟨L, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop hφ_lim⟩
  have hpol_LP : PolishSpace (LevyProkhorov (ProbabilityMeasure X)) := PolishSpace.mk
  exact e.isClosedEmbedding.polishSpace

end MeasureTheory.ProbabilityMeasure
end PolishAndBorelProbability

section SchwartzSuslinEquivalence

namespace HasOuterApproxClosed

/-- Every completely regular hereditarily Lindelöf topological space satisfies
`HasOuterApproxClosed`: indicator functions of closed subsets admit pointwise decreasing outer
approximations by $[0, 1]$-valued bounded continuous functions. -/
instance (priority := 100)
    of_completelyRegularSpace_of_hereditarilyLindelofSpace
    (X : Type*) [TopologicalSpace X] [CompletelyRegularSpace X] [HereditarilyLindelofSpace X] :
    HasOuterApproxClosed X := by
  refine ⟨fun F hF ↦ ?_⟩
  by_cases hF_univ : F = Set.univ
  · refine ⟨fun _ ↦ 1, fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, ?_⟩
    subst hF_univ
    rw [tendsto_pi_nhds]
    intro x
    simp
  · let Fc : Set X := Fᶜ
    have hFc_ne : Fc.Nonempty := nonempty_compl.mpr hF_univ
    have : Nonempty Fc := hFc_ne.to_subtype
    have hg_ex : ∀ y : Fc, ∃ g : X → unitInterval,
        Continuous g ∧ g y.val = 0 ∧ EqOn g 1 F :=
      fun y ↦ CompletelyRegularSpace.completely_regular y.val F hF y.property
    choose g hg_cont hgy0 hgF1 using hg_ex
    have hcov_k : ∀ k : ℕ, ∃ ym : ℕ → Fc,
        Fc ⊆ ⋃ m : ℕ, {z : X | (g (ym m) z : ℝ) < ((k : ℝ) + 1)⁻¹} := fun k ↦ by
      let U : Fc → Set X := fun y ↦ {z : X | (g y z : ℝ) < ((k : ℝ) + 1)⁻¹}
      have hU_open : ∀ y : Fc, IsOpen (U y) :=
        fun y ↦ isOpen_lt (continuous_subtypeVal.comp (hg_cont y)) continuous_const
      have hU_cov : Fc ⊆ ⋃ y : Fc, U y := fun z hz ↦
        mem_iUnion.mpr ⟨⟨z, hz⟩, by
          have h0 : (g ⟨z, hz⟩ z : ℝ) = 0 := congrArg Subtype.val (hgy0 ⟨z, hz⟩)
          simp only [U, mem_ofPred_eq, h0]
          positivity⟩
      exact (HereditarilyLindelofSpace.isLindelof Fc).indexed_countable_subcover U hU_open hU_cov
    choose ym hym using hcov_k
    let h_nn : ℕ → X → ℝ≥0 := fun j z ↦
      ⟨(g (ym (Nat.unpair j).1 (Nat.unpair j).2) z : ℝ),
        (g (ym (Nat.unpair j).1 (Nat.unpair j).2) z).property.1⟩
    have hh_cont : ∀ j, Continuous (h_nn j) := fun j ↦
      (continuous_subtypeVal.comp (hg_cont _)).nonnegMk _
    have hh_le_one : ∀ j z, h_nn j z ≤ 1 := fun j z ↦
      Nonneg.mk_le_mk.mpr (g _ z).property.2
    have hh_eq_one : ∀ j, ∀ z ∈ F, h_nn j z = 1 := fun j z hz ↦ by
      have h1 : (g (ym (Nat.unpair j).1 (Nat.unpair j).2) z : ℝ) = 1 :=
        congrArg Subtype.val (hgF1 _ hz)
      exact Nonneg.ext h1
    let f_raw : ℕ → X → ℝ≥0 :=
      fun n ↦ Nat.rec (h_nn 0) (fun m fm z ↦ min (fm z) (h_nn (m + 1) z)) n
    have hf_cont : ∀ n, Continuous (f_raw n) := fun n ↦ by
      induction n with
      | zero => exact hh_cont 0
      | succ m ih => exact ih.min (hh_cont (m + 1))
    have hf_le_h : ∀ n j, j ≤ n → ∀ z, f_raw n z ≤ h_nn j z := by
      intro n
      induction n with
      | zero =>
        intro j hj z
        obtain rfl : j = 0 := Nat.le_zero.mp hj
        exact le_rfl
      | succ m ih =>
        intro j hj z
        rcases Nat.of_le_succ hj with hjm | rfl
        · exact (min_le_left _ _).trans (ih j hjm z)
        · exact min_le_right _ _
    have hf_le_one : ∀ n z, f_raw n z ≤ 1 := fun n z ↦
      (hf_le_h n 0 (Nat.zero_le n) z).trans (hh_le_one 0 z)
    have hf_ge_one : ∀ n, ∀ z ∈ F, 1 ≤ f_raw n z := by
      intro n
      induction n with
      | zero => exact fun z hz ↦ (hh_eq_one 0 z hz).ge
      | succ m ih => exact fun z hz ↦ le_min (ih z hz) (hh_eq_one (m + 1) z hz).ge
    let fseq : ℕ → (X →ᵇ ℝ≥0) := fun n ↦
      BoundedContinuousFunction.mkOfBound ⟨f_raw n, hf_cont n⟩ 1 fun z₁ z₂ ↦ by
        rw [NNReal.dist_eq]
        dsimp only [ContinuousMap.coe_mk]
        have h1 : (0 : ℝ) ≤ (f_raw n z₁ : ℝ) := (f_raw n z₁).val_nonneg
        have h2 : (0 : ℝ) ≤ (f_raw n z₂ : ℝ) := (f_raw n z₂).val_nonneg
        have h3 : (f_raw n z₁ : ℝ) ≤ 1 := hf_le_one n z₁
        have h4 : (f_raw n z₂ : ℝ) ≤ 1 := hf_le_one n z₂
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    refine ⟨fseq, hf_le_one, hf_ge_one, ?_⟩
    rw [tendsto_pi_nhds]
    intro z
    by_cases hz : z ∈ F
    · have heq : ∀ n, fseq n z = 1 := fun n ↦ le_antisymm (hf_le_one n z) (hf_ge_one n z hz)
      simp [hz, heq]
    · simp only [hz, not_false_eq_true, indicator_of_notMem]
      rw [← NNReal.tendsto_coe, NNReal.coe_zero, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      rcases mem_iUnion.mp (hym k hz) with ⟨m, hm⟩
      let j₀ : ℕ := Nat.pair k m
      refine ⟨j₀, fun n hn ↦ ?_⟩
      have hle_j₀ : (fseq n z : ℝ) ≤ (h_nn j₀ z : ℝ) := hf_le_h n j₀ hn z
      have hlt_k : (h_nn j₀ z : ℝ) < ((k : ℝ) + 1)⁻¹ := by
        change (g (ym (Nat.unpair j₀).1 (Nat.unpair j₀).2) z : ℝ) < ((k : ℝ) + 1)⁻¹
        rwa [Nat.unpair_pair]
      have hk' : ((k : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hk
      rw [Real.dist_0_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      linarith

end HasOuterApproxClosed

namespace MeasureTheory

/-- On a completely regular hereditarily Lindelöf space $X$, for every closed subset $F \subseteq X$
there exists a sequence of $[0, 1]$-valued continuous functions $f_n \in C(X, \mathbb{R})$ with
$f_n \ge \mathbf{1}_F$ converging pointwise to $\mathbf{1}_F$. -/
theorem exists_continuous_Icc_tendsto_indicator_of_isClosed {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] [HereditarilyLindelofSpace X] {F : Set X} (hF : IsClosed F) :
    ∃ f : ℕ → C(X, ℝ), (∀ n x, f n x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n x, (F.indicator (1 : X → ℝ)) x ≤ f n x) ∧
      ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 ((F.indicator (1 : X → ℝ)) x)) := by
  let seq := hF.apprSeq
  refine ⟨fun n ↦ ⟨fun x ↦ (seq n x : ℝ), NNReal.continuous_coe.comp (seq n).continuous⟩,
    fun n x ↦ ⟨(seq n x).val_nonneg, HasOuterApproxClosed.apprSeq_apply_le_one hF n x⟩,
    fun n x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ F
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact_mod_cast (HasOuterApproxClosed.apprSeq_apply_eq_one hF n hx).ge
    · simp [hx]
  · have htend := tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF) x
    have hind : ((F.indicator (fun _ ↦ (1 : ℝ≥0)) x : ℝ≥0) : ℝ) = F.indicator (1 : X → ℝ) x := by
      by_cases hx : x ∈ F <;> simp [hx]
    have hcomp := (NNReal.continuous_coe.tendsto _).comp htend
    rwa [hind] at hcomp

/-- On any measurable space $(X, \Sigma_X)$, the Dirac probability map
`diracProba : X → ProbabilityMeasure X` is $(\Sigma_X, \Sigma_{\mathrm{Giry}})$-measurable. -/
theorem measurable_diracProba {X : Type*} [MeasurableSpace X] :
    Measurable (diracProba : X → ProbabilityMeasure X) :=
  Measure.measurable_dirac.subtype_mk

/-- On a $T_{3\frac{1}{2}}$ Lindelöf Borel space $X$ for which `ProbabilityMeasure X` is narrowly
Hausdorff, the Dirac map `diracProba : X → ProbabilityMeasure X` is a closed topological
embedding. -/
theorem isClosedEmbedding_diracProba {X : Type*} [TopologicalSpace X] [T35Space X]
    [LindelofSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space (ProbabilityMeasure X)] :
    IsClosedEmbedding (diracProba : X → ProbabilityMeasure X) := by
  refine ⟨isEmbedding_diracProba, ?_⟩
  rw [← closure_subset_iff_isClosed]
  intro μ hμ_cl
  by_contra hμ_not
  have : Nonempty X := μ.nonempty
  have hcl : MapClusterPt μ ⊤ (diracProba : X → ProbabilityMeasure X) := by
    rw [MapClusterPt, map_top]
    exact mem_closure_iff_clusterPt.mp hμ_cl
  obtain ⟨ℱ, -, hℱ_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hno_conv : ∀ x : X, ¬ (ℱ : Filter X) ≤ 𝓝 x := by
    intro x hx
    have hdir : Tendsto (diracProba : X → ProbabilityMeasure X) (ℱ : Filter X)
        (𝓝 (diracProba x)) :=
      (continuous_diracProba.tendsto x).comp hx
    exact hμ_not ⟨x, (tendsto_nhds_unique hℱ_lim hdir).symm⟩
  have hopen_ex : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Uᶜ ∈ (ℱ : Filter X) := by
    intro x
    have hnot : ¬ ∀ U : Set X, IsOpen U → x ∈ U → U ∈ (ℱ : Filter X) := by
      intro hall
      exact hno_conv x ((nhds_basis_opens x).ge_iff.mpr fun U ⟨hxU, hUo⟩ ↦ hall U hUo hxU)
    push Not at hnot
    obtain ⟨U, hUo, hxU, hU_not⟩ := hnot
    exact ⟨U, hUo, hxU, ℱ.compl_mem_iff_notMem.mpr hU_not⟩
  choose U hU_open hxU hUc_mem using hopen_ex
  have hh_ex : ∀ x : X, ∃ h : X →ᵇ ℝ≥0, h x = 1 ∧ ∀ z ∈ (U x)ᶜ, h z = 0 :=
    fun x ↦ CompletelyRegularSpace.exists_BCNN (hU_open x).isClosed_compl
      (by simpa using hxU x)
  choose h hh_one hh_zero using hh_ex
  have hlint_zero : ∀ x : X, ∫⁻ z, (h x z : ℝ≥0∞) ∂(μ : Measure X) = 0 := fun x ↦ by
    have htend₁ := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hℱ_lim) (h x)
    have htend₂ : Tendsto
        (fun y : X ↦ ∫⁻ z, (h x z : ℝ≥0∞) ∂(diracProba y : Measure X)) (ℱ : Filter X) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hUc_mem x] with y hy
      have hmble : Measurable (fun z : X ↦ (h x z : ℝ≥0∞)) :=
        ENNReal.continuous_coe.measurable.comp (h x).continuous.measurable
      simp [diracProba, lintegral_dirac' y hmble, hh_zero x y hy]
    exact tendsto_nhds_unique htend₁ htend₂
  let V : X → Set X := fun x ↦ {z : X | (1 / 2 : ℝ≥0) < h x z}
  have hV_open : ∀ x : X, IsOpen (V x) := fun x ↦ isOpen_lt continuous_const (h x).continuous
  have hV_null : ∀ x : X, (μ : Measure X) (V x) = 0 := fun x ↦ by
    have hmble : Measurable (fun z : X ↦ (h x z : ℝ≥0∞)) :=
      ENNReal.continuous_coe.measurable.comp (h x).continuous.measurable
    have hmarkov := mul_meas_ge_le_lintegral₀ hmble.aemeasurable (μ := (μ : Measure X))
      ((1 / 2 : ℝ≥0) : ℝ≥0∞)
    rw [hlint_zero x, nonpos_iff_eq_zero, mul_eq_zero] at hmarkov
    have hne : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
    have hge_null : (μ : Measure X) {z : X | ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ (h x z : ℝ≥0∞)} = 0 :=
      hmarkov.resolve_left hne
    have hV_sub : V x ⊆ {z : X | ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ (h x z : ℝ≥0∞)} :=
      fun z hz ↦ ENNReal.coe_le_coe.mpr (le_of_lt hz)
    exact nonpos_iff_eq_zero.mp ((measure_mono hV_sub).trans_eq hge_null)
  have hV_cov : (Set.univ : Set X) ⊆ ⋃ x : X, V x := fun x _ ↦
    mem_iUnion.mpr ⟨x, by simp [V, hh_one x]; norm_num⟩
  obtain ⟨xs, hxs_cov⟩ := isLindelof_univ.indexed_countable_subcover V hV_open hV_cov
  have huniv_zero : (μ : Measure X) Set.univ = 0 := by
    refine nonpos_iff_eq_zero.mp ((measure_mono hxs_cov).trans ?_)
    refine (measure_iUnion_le _).trans ?_
    simp [hV_null]
  exact one_ne_zero ((measure_univ (μ := (μ : Measure X))).symm.trans huniv_zero)

namespace IsSuslinSpace

/-- Whenever $X$ is a completely regular Suslin Borel space, `ProbabilityMeasure X` is a Suslin
space in the narrow topology. -/
instance probabilityMeasure (X : Type*) [TopologicalSpace X]
    [CompletelyRegularSpace X] [IsSuslinSpace X] [MeasurableSpace X] [BorelSpace X] :
    IsSuslinSpace (ProbabilityMeasure X) := by
  rcases isEmpty_or_nonempty X with _ | _
  · have : IsEmpty (ProbabilityMeasure X) := ⟨fun P ↦ isEmptyElim P.nonempty.some⟩
    infer_instance
  · obtain ⟨π, hπ_cont, hπ_surj⟩ := IsSuslinSpace.exists_nat_nat_continuous_surjective X
    have hmap_cont : Continuous (fun ν : ProbabilityMeasure (ℕ → ℕ) ↦ ν.map π) :=
      ProbabilityMeasure.continuous_map hπ_cont
    have hmap_surj : Surjective (fun ν : ProbabilityMeasure (ℕ → ℕ) ↦ ν.map π) := by
      intro μ
      have hU_meas : MeasurableSet (SetValuedMap.graph (fun _ : X ↦ (Set.univ : Set (ℕ → ℕ)))) := by
        have heq : SetValuedMap.graph (fun _ : X ↦ (Set.univ : Set (ℕ → ℕ))) = Set.univ := by
          ext ⟨x, α⟩; simp
        rw [heq]
        exact MeasurableSet.univ
      have hmem : ∀ᵐ x ∂(μ : Measure X),
          x ∈ (fun α : ℕ → ℕ ↦ π α) '' (Set.univ : Set (ℕ → ℕ)) :=
        Eventually.of_forall fun x ↦
          let ⟨α, hα⟩ := hπ_surj x
          ⟨α, trivial, hα⟩
      obtain ⟨s, hs_meas, hs_ae⟩ := exists_measurable_ae_filippov (μ : Measure X)
        hU_meas (hπ_cont.measurable.comp measurable_snd) measurable_id.aemeasurable hmem
      refine ⟨μ.map s, ProbabilityMeasure.toMeasure_injective ?_⟩
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map hπ_cont.measurable hs_meas]
      have hae_id : (π ∘ s) =ᵐ[(μ : Measure X)] id := by
        filter_upwards [hs_ae] with x hx
        exact hx.2
      exact (Measure.map_congr hae_id).trans Measure.map_id
    exact IsSuslinSpace.of_continuous_surjective hmap_cont hmap_surj

end IsSuslinSpace

/-- **Schwartz's Suslin equivalence for probability measures**: let $X$ be a completely regular
Hausdorff ($T_{3\frac{1}{2}}$) space equipped with its Borel $\sigma$-field $\mathcal{B}(X)$. Then
`ProbabilityMeasure X` is a Suslin space in the narrow topology if and only if $X$ is a Suslin
space. -/
theorem isSuslinSpace_probabilityMeasure_iff {X : Type*} [TopologicalSpace X] [T35Space X]
    [MeasurableSpace X] [BorelSpace X] :
    IsSuslinSpace (ProbabilityMeasure X) ↔ IsSuslinSpace X := by
  refine ⟨fun hP ↦ ?_, fun _ ↦ inferInstance⟩
  have hT2 : T2Space (ProbabilityMeasure X) := inferInstance
  have hHL : HereditarilyLindelofSpace (ProbabilityMeasure X) := inferInstance
  have hlind_range : IsLindelof (range (diracProba : X → ProbabilityMeasure X)) :=
    HereditarilyLindelofSpace.isLindelof _
  have hlind_univ : IsLindelof (Set.univ : Set X) := by
    rw [isEmbedding_diracProba.isLindelof_iff, image_univ]
    exact hlind_range
  have : LindelofSpace X := isLindelof_univ_iff.mp hlind_univ
  exact IsSuslinSpace.of_isClosedEmbedding isClosedEmbedding_diracProba

end MeasureTheory
end SchwartzSuslinEquivalence
