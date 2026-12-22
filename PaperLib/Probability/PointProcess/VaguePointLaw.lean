module

public import PaperLib.Probability.PointProcess.MercerKernel
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import PaperLib.Probability.RandomMatrixUniversality.FredholmDet
public import PaperLib.Probability.RandomMeasure.VagueConvergence

import PaperLib.Probability.PointProcess.ComplexProjectionDPP
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UrysohnsLemma

/-!
# Vague Compactness, Simplicity, and PGF Extension for Point Process Laws

Foundational results for probability laws on `LocallyFiniteMeasure X` over a proper metric Borel
space `X`:

1. Open evaluation sets (`isOpen_setOf_lt_measure_of_isOpen`) and vague closedness of
   integer-valued measures (`isClosed_isIntegerValued_locallyFiniteMeasure`).
2. Vague sequential relative compactness under uniform compact-mass bounds
   (`exists_subseq_tendsto_of_bdd_expected_compact`), preservation of a.s. integer-valuedness
   (`tendsto_integerValued_ae`), and a Portmanteau Fatou bound (`lintegral_exp_integral_le_liminf`).
3. Almost-sure simplicity from a local second-factorial bound vanishing on the diagonal
   (`ae_simple_of_isIntegerValued_of_second_factorial_le`).
4. Extension of the Fredholm determinant identity from the Laplace functional on nonnegative
   `C_c(X, ℝ)` to the full probability generating functional on bounded Borel functions with
   bounded support (`pgf_eq_measureFredholmDetC_of_laplace_compactlySupported`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

universe u

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Open evaluation sets and closedness of integer-valued measures -/

/-- For any open set `U` in a proper metric Borel space `X` and any `c : ℝ≥0∞`, the set
`{η : LocallyFiniteMeasure X | c < η U}` is open in the vague topology. -/
theorem isOpen_setOf_lt_measure_of_isOpen
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} (hU : IsOpen U) (c : ℝ≥0∞) :
    IsOpen {η : LocallyFiniteMeasure X | c < (η : Measure X) U} := by
  rw [isOpen_iff_mem_nhds]; intro η hη
  have hc_top : c ≠ ⊤ := ne_top_of_lt hη
  have hsup : c < ⨆ (K : Set X) (_ : K ⊆ U) (_ : IsCompact K), (η : Measure X) K := by
    rwa [← hU.measure_eq_iSup_isCompact (η : Measure X)]
  simp only [lt_iSup_iff] at hsup; obtain ⟨K, hKU, hK, hcK⟩ := hsup
  obtain ⟨g, hg1, hgcomp, hgsupp, hgIcc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
  let f : C_c(X, ℝ) := ⟨g, hgcomp⟩
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ (hgIcc x).1
  have hc_lt_int : c.toReal < ∫ x, f x ∂(η : Measure X) := by
    have hle : (η : Measure X) K ≤ ENNReal.ofReal (∫ x, f x ∂(η : Measure X)) := by
      rw [ofReal_integral_eq_lintegral_ofReal f.integrable (ae_of_all _ hf0),
        ← setLIntegral_one, ← lintegral_indicator hK.isClosed.measurableSet]
      exact lintegral_mono fun x ↦ by
        by_cases hx : x ∈ K
        · have hfx : f x = 1 := hg1 hx; simp [hx, hfx]
        · simp [hx]
    have hlt := hcK.trans_le hle; rw [← ENNReal.ofReal_toReal hc_top] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp hlt
  refine Filter.mem_of_superset ((isOpen_lt continuous_const
    (LocallyFiniteMeasure.continuous_integral f)).mem_nhds hc_lt_int) fun ν hν ↦ ?_
  have h1 : c < ENNReal.ofReal (∫ x, f x ∂(ν : Measure X)) := by
    rw [← ENNReal.ofReal_toReal hc_top]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hν
  refine h1.trans_le ?_
  rw [ofReal_integral_eq_lintegral_ofReal f.integrable (ae_of_all _ hf0),
    ← setLIntegral_one, ← lintegral_indicator hU.measurableSet]
  exact lintegral_mono fun x ↦ by
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx]; exact ENNReal.ofReal_le_one.mpr (hgIcc x).2
    · simp [hx, show f x = 0 from image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hgsupp hm)]

private lemma exists_natCast_eq_of_tendsto_natCast {a : ℕ → ℕ} {L : ℝ}
    (h : Tendsto (fun n ↦ (a n : ℝ)) atTop (𝓝 L)) : ∃ k : ℕ, L = (k : ℝ) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1 / 2) (by norm_num)
  refine ⟨a N, tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩))⟩
  have h1 := hN n hn; have h2 := hN N le_rfl; rw [Real.dist_eq] at h1 h2
  have hd : |(a n : ℝ) - (a N : ℝ)| < 1 := by
    have := abs_sub_le (a n : ℝ) L (a N : ℝ); rw [abs_sub_comm L (a N : ℝ)] at this; linarith
  have hz : (a n : ℤ) - (a N : ℤ) = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hd)
  dsimp only; rw [show a n = a N by omega]

private lemma exists_radius_sphere_measure_zero
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (η : Measure X) [IsLocallyFiniteMeasure η] (x : X) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, η (Metric.sphere x r) = 0 := by
  by_contra hall; push Not at hall
  have hsub : Set.Ioo a b ⊆
      ⋃ m : ℕ, {r ∈ Set.Ioo a b | ((m : ℝ≥0∞) + 1)⁻¹ ≤ η (Metric.sphere x r)} := fun r hr ↦ by
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (hall r hr)
    exact Set.mem_iUnion.mpr ⟨m, hr,
      (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ m)).trans hm.le⟩
  have hfin (m : ℕ) :
      {r ∈ Set.Ioo a b | ((m : ℝ≥0∞) + 1)⁻¹ ≤ η (Metric.sphere x r)}.Finite := by
    by_contra hinf
    have hBfin : η (Metric.closedBall x b) < ⊤ := (isCompact_closedBall x b).measure_lt_top
    obtain ⟨M, hM⟩ := exists_nat_gt (η.real (Metric.closedBall x b) * (m + 1 : ℝ))
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
    have hdisj : (F : Set ℝ).PairwiseDisjoint (fun r ↦ Metric.sphere x r) := fun r₁ _ r₂ _ hne ↦
      Set.disjoint_left.mpr fun y h₁ h₂ ↦
        hne ((Metric.mem_sphere.mp h₁).symm.trans (Metric.mem_sphere.mp h₂))
    have hle : ((M + 1 : ℕ) : ℝ≥0∞) * ((m : ℝ≥0∞) + 1)⁻¹ ≤ η (Metric.closedBall x b) := calc
      ((M + 1 : ℕ) : ℝ≥0∞) * ((m : ℝ≥0∞) + 1)⁻¹
          = ∑ _r ∈ F, ((m : ℝ≥0∞) + 1)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul, hFcard]
      _ ≤ ∑ r ∈ F, η (Metric.sphere x r) := Finset.sum_le_sum fun r hr ↦ (hFsub hr).2
      _ = η (⋃ r ∈ F, Metric.sphere x r) :=
          (measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isClosed_sphere.measurableSet)).symm
      _ ≤ η (Metric.closedBall x b) := measure_mono fun y hy ↦ by
          obtain ⟨r, hrF, hyr⟩ := Set.mem_iUnion₂.mp hy
          simp only [Metric.mem_closedBall, Metric.mem_sphere] at hyr ⊢; linarith [(hFsub hrF).1.2]
    have hreal : ((M + 1 : ℕ) : ℝ) / (m + 1 : ℝ) ≤ η.real (Metric.closedBall x b) := by
      refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
      rw [ENNReal.ofReal_toReal hBfin.ne]; refine le_trans ?_ hle
      rw [ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv, ENNReal.ofReal_natCast,
        ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)).mp hreal
    push_cast at hmul; linarith
  have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact hpos.ne' (((Set.countable_iUnion fun m ↦ (hfin m).countable).mono hsub).measure_zero volume)

private lemma frontier_finset_biInter_subset {X : Type*} [TopologicalSpace X] {ι : Type*}
    (F : Finset ι) (A : ι → Set X) : frontier (⋂ i ∈ F, A i) ⊆ ⋃ i ∈ F, frontier (A i) := by
  classical
  have hint : interior (⋂ i ∈ F, A i) = ⋂ i ∈ F, interior (A i) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih => simp only [Finset.set_biInter_insert, interior_inter, ih]
  intro x ⟨hx_cl, hx_nint⟩
  rw [hint, Set.mem_iInter₂] at hx_nint; push Not at hx_nint; obtain ⟨i, hiF, hxi⟩ := hx_nint
  exact Set.mem_iUnion₂.mpr ⟨i, hiF, closure_mono (Set.biInter_subset_of_mem hiF) hx_cl, hxi⟩

private lemma frontier_ball_subset_sphere {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    frontier (Metric.ball x r) ⊆ Metric.sphere x r := fun y ⟨h1, h2⟩ ↦ by
  have h1' := closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall h1
  rw [Metric.isOpen_ball.interior_eq] at h2
  exact le_antisymm (Metric.mem_closedBall.mp h1') (not_lt.mp h2)

/-- The subset of integer-valued measures is closed in the vague topology on
`LocallyFiniteMeasure X` for any proper metric Borel space `X`. -/
theorem isClosed_isIntegerValued_locallyFiniteMeasure
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] :
    IsClosed {η : LocallyFiniteMeasure X | (η : Measure X).IsIntegerValued} := by
  classical
  rw [← isSeqClosed_iff_isClosed]; intro ηs η hηs hlim
  change (η : Measure X).IsIntegerValued
  by_cases hne : IsEmpty X
  · rw [Measure.eq_zero_of_isEmpty (η : Measure X)]; exact Measure.isIntegerValued_zero
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hne
  have hcont_int (s : Set X) (hs : MeasurableSet s) (hsc : IsCompact (closure s))
      (hbdry : (η : Measure X) (frontier s) = 0) : ∃ k : ℕ, (η : Measure X) s = k := by
    have hreal_lim := LocallyFiniteMeasure.tendsto_measureReal_of_null_frontier hlim hs hsc hbdry
    have hnat (n : ℕ) : ∃ k : ℕ, (ηs n : Measure X).real s = (k : ℝ) := by
      obtain ⟨k, hk⟩ := (hηs n).exists_eq_natCast hs
        ((measure_mono subset_closure).trans_lt hsc.measure_lt_top)
      exact ⟨k, by simp [Measure.real, hk]⟩
    choose a ha using hnat; simp_rw [ha] at hreal_lim
    obtain ⟨k, hk⟩ := exists_natCast_eq_of_tendsto_natCast hreal_lim
    refine ⟨k, ?_⟩
    rw [← ENNReal.ofReal_toReal ((measure_mono subset_closure).trans_lt hsc.measure_lt_top).ne]
    change ENNReal.ofReal ((η : Measure X).real s) = (k : ℝ≥0∞)
    rw [hk, ENNReal.ofReal_natCast]
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable D := hD_count.to_subtype
  choose r hrIoo hrsph using fun (x : D) (m : ℕ) ↦
    exists_radius_sphere_measure_zero (η : Measure X) x.val
      (one_div_lt_one_div_of_lt (by positivity) (by linarith : (m : ℝ) + 1 < m + 2))
  let B : D × ℕ → Set X := fun p ↦ Metric.ball p.1.val (r p.1 p.2)
  let S : Set (Set X) := {U : Set X | ∃ F : Finset (D × ℕ), U = ⋂ p ∈ F, B p}
  have hpi : IsPiSystem S := fun _ ⟨F₁, h₁⟩ _ ⟨F₂, h₂⟩ _ ↦
    ⟨F₁ ∪ F₂, by subst h₁ h₂; ext x; simp [or_imp, forall_and]⟩
  have hgen : (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom S := by
    rw [BorelSpace.measurable_eq (α := X)]
    refine le_antisymm (MeasurableSpace.generateFrom_le fun V hV ↦ ?_)
      (MeasurableSpace.generateFrom_le fun _ ⟨F, hF⟩ ↦ hF ▸
        MeasurableSpace.measurableSet_generateFrom
          (isOpen_biInter_finset fun _ _ ↦ Metric.isOpen_ball))
    let I : Set (D × ℕ) := {p | B p ⊆ V}
    have hV_eq : V = ⋃ p ∈ I, B p := by
      ext y; refine ⟨fun hyV ↦ ?_, fun hy ↦ let ⟨_, hpI, hyp⟩ := Set.mem_iUnion₂.mp hy; hpI hyp⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV y hyV
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 2 by positivity)
      obtain ⟨x, hxy, hxD⟩ := Metric.dense_iff.mp hD_dense y (1 / (m + 2 : ℝ)) (by positivity)
      rw [Metric.mem_ball] at hxy
      refine Set.mem_iUnion₂.mpr ⟨(⟨x, hxD⟩, m), fun z hz ↦ hball ?_, ?_⟩
      · simp only [Metric.mem_ball, B] at hz ⊢
        have h1 := hz.trans (hrIoo ⟨x, hxD⟩ m).2
        have h2 := hxy.trans (one_div_lt_one_div_of_lt (by positivity)
          (by linarith : (m : ℝ) + 1 < m + 2))
        linarith [dist_triangle z x y]
      · simp only [Metric.mem_ball, B]; rw [dist_comm]; exact hxy.trans (hrIoo ⟨x, hxD⟩ m).1
    rw [hV_eq]; exact MeasurableSet.biUnion (Set.to_countable I) fun p _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨{p}, by simp⟩
  choose ρ hρIoo hρsph using fun R : ℕ ↦
    exists_radius_sphere_measure_zero (η : Measure X) x₀ (by linarith : (R : ℝ) < R + 1)
  refine Measure.isIntegerValued_of_restrict (s := fun R : ℕ ↦ Metric.ball x₀ (ρ R)) ?_ fun R ↦ ?_
  · ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Metric.mem_ball]
    obtain ⟨R, hR⟩ := exists_nat_gt (dist y x₀); exact ⟨R, hR.trans (hρIoo R).1⟩
  · have hcl {t : Set X} (ht : t ⊆ Metric.ball x₀ (ρ R)) : IsCompact (closure t) :=
      (isCompact_closedBall x₀ (ρ R)).of_isClosed_subset isClosed_closure
        (closure_minimal (ht.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
    refine Measure.isIntegerValued_of_isPiSystem hgen hpi ?_ ?_
    · rintro _ ⟨F, rfl⟩
      have hU_open : IsOpen (⋂ p ∈ F, B p) := isOpen_biInter_finset fun _ _ ↦ Metric.isOpen_ball
      rw [Measure.restrict_apply hU_open.measurableSet]
      refine hcont_int _ (hU_open.inter Metric.isOpen_ball).measurableSet
        (hcl Set.inter_subset_right) (measure_mono_null
        ((frontier_inter_subset _ _).trans <| Set.union_subset
          (Set.inter_subset_left.trans <| (frontier_finset_biInter_subset F B).trans <|
            (Set.iUnion₂_mono fun _ _ ↦
              frontier_ball_subset_sphere _ _).trans Set.subset_union_left)
          (Set.inter_subset_right.trans <|
            (frontier_ball_subset_sphere x₀ (ρ R)).trans Set.subset_union_right))
        (measure_union_null_iff.mpr
          ⟨(measure_biUnion_null_iff (Finset.countable_toSet F)).mpr fun p _ ↦ hrsph p.1 p.2,
            hρsph R⟩))
    · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact hcont_int _ Metric.isOpen_ball.measurableSet (hcl Subset.rfl)
        (measure_mono_null (frontier_ball_subset_sphere x₀ (ρ R)) (hρsph R))

/-! ### Part 2: Vague tightness, subsequential convergence, and Portmanteau bounds -/

/-- If a sequence of probability laws on `LocallyFiniteMeasure X` has uniformly bounded expected
mass on every compact set `K ⊆ X`, then it admits a vaguely convergent subsequence. -/
theorem exists_subseq_tendsto_of_bdd_expected_compact
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : ℕ → ProbabilityMeasure (LocallyFiniteMeasure X))
    (hbdd : ∀ K : Set X, IsCompact K →
      ∃ M : ℝ, ∀ n, ∫⁻ η : LocallyFiniteMeasure X, (η : Measure X) K
        ∂(P n : Measure (LocallyFiniteMeasure X)) ≤ ENNReal.ofReal M) :
    ∃ (φ : ℕ → ℕ) (Q : ProbabilityMeasure (LocallyFiniteMeasure X)),
      StrictMono φ ∧ Tendsto (fun k ↦ P (φ k)) atTop (𝓝 Q) := by
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (LocallyFiniteMeasure X)) : Measure (LocallyFiniteMeasure X)) |
        μ ∈ Set.range P} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
    by_cases hε_top : ε = ⊤
    · exact ⟨∅, isCompact_empty, by rintro - ⟨-, -, rfl⟩; simp [hε_top]⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    let K := CompactExhaustion.choice X
    have hcut (m : ℕ) : ∃ χ : C_c(X, ℝ), Set.EqOn χ 1 (K m) ∧
        tsupport χ ⊆ interior (K (m + 1)) ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨g, h1, hc, hs, hI⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
        (K.isCompact m) isOpen_interior (K.subset_interior_succ m)
      exact ⟨⟨g, hc⟩, h1, hs, hI⟩
    choose χ hχ1 hχsupp hχIcc using hcut
    have hM (m : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ n, ∫⁻ η : LocallyFiniteMeasure X,
        (η : Measure X) (K (m + 1)) ∂(P n : Measure _) ≤ ENNReal.ofReal M := by
      obtain ⟨M₀, hM₀⟩ := hbdd (K (m + 1)) (K.isCompact (m + 1))
      exact ⟨max M₀ 0 + 1, by positivity, fun n ↦
        (hM₀ n).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_left M₀ 0]))⟩
    choose M hM_pos hM_le using hM
    let B (m : ℕ) : ℝ := (2 : ℝ) ^ (m + 1) * M m / ε.toReal
    have hB_pos (m : ℕ) : 0 < B m := by dsimp only [B]; have := hM_pos m; positivity
    let S : Set (LocallyFiniteMeasure X) := {η | ∀ m, ∫ x, χ m x ∂(η : Measure X) ≤ B m}
    refine ⟨S, LocallyFiniteMeasure.isCompact_setOf_forall_integral_le K
      (fun m x ↦ (hχIcc m x).1) hχ1 B, ?_⟩
    rintro - ⟨_, ⟨n, rfl⟩, rfl⟩
    let E (m : ℕ) : Set (LocallyFiniteMeasure X) := {η | B m < ∫ x, χ m x ∂(η : Measure X)}
    rw [show Sᶜ = ⋃ m : ℕ, E m by ext η; simp [S, E]]
    calc (P n : Measure _) (⋃ m : ℕ, E m) ≤ ∑' m : ℕ, (P n : Measure _) (E m) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (ε.toReal * (1 / 2 : ℝ) ^ (m + 1)) := tsum_le_tsum fun m ↦ by
          have hsub : E m ⊆ {η : LocallyFiniteMeasure X |
              ENNReal.ofReal (B m) ≤ (η : Measure X) (K (m + 1))} := fun η hη ↦ by
            have hle1 := ENNReal.ofReal_le_ofReal hη.le
            rw [ofReal_integral_eq_lintegral_ofReal (χ m).integrable
              (ae_of_all _ fun x ↦ (hχIcc m x).1)] at hle1
            refine hle1.trans ?_
            rw [← setLIntegral_one,
              ← lintegral_indicator (K.isCompact (m + 1)).isClosed.measurableSet]
            exact lintegral_mono fun x ↦ by
              by_cases hx : x ∈ K (m + 1)
              · simp only [Set.indicator_of_mem hx]; exact ENNReal.ofReal_le_one.mpr (hχIcc m x).2
              · simp [hx, show χ m x = 0 from image_eq_zero_of_notMem_tsupport fun hm ↦
                  hx (interior_subset (hχsupp m hm))]
          calc (P n : Measure _) (E m)
              ≤ (∫⁻ η : LocallyFiniteMeasure X, (η : Measure X) (K (m + 1)) ∂(P n : Measure _)) /
                  ENNReal.ofReal (B m) :=
                (measure_mono hsub).trans (meas_ge_le_lintegral_div
                  ((Measure.measurable_coe (K.isCompact (m + 1)).isClosed.measurableSet).comp
                    LocallyFiniteMeasure.measurable_toMeasure).aemeasurable
                  (ENNReal.ofReal_pos.mpr (hB_pos m)).ne' ENNReal.ofReal_ne_top)
            _ ≤ ENNReal.ofReal (M m) / ENNReal.ofReal (B m) :=
                ENNReal.div_le_div_right (hM_le m n) _
            _ = ENNReal.ofReal (ε.toReal * (1 / 2 : ℝ) ^ (m + 1)) := by
                rw [← ENNReal.ofReal_div_of_pos (hB_pos m)]; congr 1
                dsimp only [B]; have hMne : M m ≠ 0 := (hM_pos m).ne'
                rw [one_div, inv_pow]; field_simp
      _ = ENNReal.ofReal (∑' m : ℕ, ε.toReal * (1 / 2 : ℝ) ^ (m + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg hε_pos.le (pow_nonneg (by norm_num) _))
            (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
              (add_left_injective 1)).mul_left _)).symm
      _ = ε := by
          have hsum : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
            rw [show (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) = fun m ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m
                by funext m; ring,
              tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
          rw [tsum_mul_left, hsum, mul_one, ENNReal.ofReal_toReal hε_top]
  have : PseudoMetrizableSpace (ProbabilityMeasure (LocallyFiniteMeasure X)) := by
    let : MetricSpace (LocallyFiniteMeasure X) :=
      TopologicalSpace.metrizableSpaceMetric (LocallyFiniteMeasure X)
    infer_instance
  obtain ⟨Q, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closure_of_isTightMeasureSet htight).isSeqCompact (fun n ↦ subset_closure ⟨n, rfl⟩)
  exact ⟨φ, Q, hφ_mono, hφ_lim⟩

/-- Almost-sure integer-valuedness is preserved under weak convergence of probability laws on
`LocallyFiniteMeasure X`. -/
theorem tendsto_integerValued_ae
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : ℕ → ProbabilityMeasure (LocallyFiniteMeasure X)}
    {Q : ProbabilityMeasure (LocallyFiniteMeasure X)}
    (hP : Tendsto P atTop (𝓝 Q))
    (hint : ∀ n, (P n : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X | (η : Measure X).IsIntegerValued}ᶜ = 0) :
    (Q : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X | (η : Measure X).IsIntegerValued}ᶜ = 0 := by
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP
    isClosed_isIntegerValued_locallyFiniteMeasure.isOpen_compl
  simp only [hint, liminf_const] at hle; exact le_antisymm hle bot_le

/-- Lower semicontinuity (Portmanteau–Fatou bound) for exponential linear statistics
`η ↦ exp (∫ f dη)` along a weakly convergent sequence of probability laws on
`LocallyFiniteMeasure X`. -/
theorem lintegral_exp_integral_le_liminf
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : ℕ → ProbabilityMeasure (LocallyFiniteMeasure X)}
    {Q : ProbabilityMeasure (LocallyFiniteMeasure X)}
    (hP : Tendsto P atTop (𝓝 Q))
    (f : C_c(X, ℝ)) :
    ∫⁻ η : LocallyFiniteMeasure X,
        ENNReal.ofReal (Real.exp (∫ x, f x ∂(η : Measure X)))
      ∂(Q : Measure (LocallyFiniteMeasure X)) ≤
    liminf (fun n ↦
      ∫⁻ η : LocallyFiniteMeasure X,
          ENNReal.ofReal (Real.exp (∫ x, f x ∂(η : Measure X)))
        ∂(P n : Measure (LocallyFiniteMeasure X))) atTop :=
  MeasureTheory.lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (f := fun η : LocallyFiniteMeasure X ↦ Real.exp (∫ x, f x ∂(η : Measure X)))
    (Real.continuous_exp.comp (LocallyFiniteMeasure.continuous_integral f))
    (fun _ ↦ (Real.exp_pos _).le)
    (fun _ hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP hG)

/-! ### Part 3: Almost-sure simplicity from a local second-factorial bound -/

/-- If a probability law `Q` on `LocallyFiniteMeasure X` satisfies the local second-factorial
bound `Q {η | 1 < η U} ≤ ∫_{U × U} ρ₂ d(μ ⊗ μ)` for bounded open `U`, where `ρ₂` is continuous on
`μ.support × μ.support` and `ρ₂ x x ≤ 0` on the diagonal of `μ.support`, then `Q`-almost every
measure is simple (`∀ x, η {x} ≤ 1`). -/
theorem ae_simple_of_isIntegerValued_of_second_factorial_le
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {Q : ProbabilityMeasure (LocallyFiniteMeasure X)}
    {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {ρ₂ : X → X → ℝ}
    (hρ₂_cont : ContinuousOn (Function.uncurry ρ₂) (μ.support ×ˢ μ.support))
    (hρ₂_diag : ∀ x ∈ μ.support, ρ₂ x x ≤ 0)
    (hbound : ∀ U : Set X, IsOpen U → Bornology.IsBounded U →
      (Q : Measure (LocallyFiniteMeasure X))
        {η : LocallyFiniteMeasure X | 1 < (η : Measure X) U} ≤
        ENNReal.ofReal (∫ p in U ×ˢ U, ρ₂ p.1 p.2 ∂(μ.prod μ))) :
    (Q : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X | ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0 := by
  classical
  by_cases hne : IsEmpty X
  · rw [show {η : LocallyFiniteMeasure X | ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = ∅
      by ext η; simp [IsEmpty.forall_iff], measure_empty]
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hne
  have hcov : {η : LocallyFiniteMeasure X | ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ =
      ⋃ R : ℕ, {η : LocallyFiniteMeasure X |
        ∃ x ∈ Metric.closedBall x₀ (R : ℝ), 1 < (η : Measure X) {x}} := by
    ext η; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion]
    exact ⟨fun ⟨x, hx⟩ ↦ let ⟨R, hR⟩ := exists_nat_ge (dist x x₀); ⟨R, x, hR, hx⟩,
      fun ⟨_, x, _, hx⟩ ↦ ⟨x, hx⟩⟩
  rw [hcov, measure_iUnion_null_iff]; intro R
  let B := Metric.closedBall x₀ (R : ℝ); let B' := Metric.closedBall x₀ ((R : ℝ) + 1)
  have hB_comp : IsCompact B := isCompact_closedBall x₀ (R : ℝ)
  have hB'_comp : IsCompact B' := isCompact_closedBall x₀ ((R : ℝ) + 1)
  let Ksupp : Set X := B' ∩ μ.support
  have hKsupp_comp : IsCompact Ksupp := hB'_comp.inter_right Measure.isClosed_support
  have hprod_supp : ∀ᵐ p ∂(μ.prod μ), p ∈ μ.support ×ˢ μ.support := by
    rw [ae_iff]; have hs0 : μ μ.supportᶜ = 0 := Measure.measure_compl_support
    exact measure_mono_null (t := (μ.supportᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ μ.supportᶜ))
      (fun ⟨_, _⟩ h ↦ (not_and_or.mp h).elim (fun hu ↦ Or.inl ⟨hu, trivial⟩)
        (fun hv ↦ Or.inr ⟨trivial, hv⟩))
      (measure_union_null (by simp [Measure.prod_prod, hs0]) (by simp [Measure.prod_prod, hs0]))
  have hE_le (ε : ℝ) (hε : 0 < ε) :
      (Q : Measure _) {η : LocallyFiniteMeasure X | ∃ x ∈ B, 1 < (η : Measure X) {x}} ≤
      ENNReal.ofReal (ε * (μ.real B + 1) ^ 2) := by
    obtain ⟨δ', hδ'_pos, hδ'⟩ := (Metric.uniformContinuousOn_iff.mp
      ((hKsupp_comp.prod hKsupp_comp).uniformContinuousOn_of_continuous
        (hρ₂_cont.mono (Set.prod_mono Set.inter_subset_right Set.inter_subset_right)))) ε hε
    let δ : ℝ := min δ' 1; have hδ_pos : 0 < δ := lt_min hδ'_pos zero_lt_one
    have hρ₂_small : ∀ u ∈ Ksupp, ∀ v ∈ Ksupp, dist u v < δ → ρ₂ u v ≤ ε := fun u hu v hv huv ↦ by
      have hdist : dist (u, v) (u, u) < δ' := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
        exact huv.trans_le (min_le_left _ _)
      have hval := hδ' (u, v) ⟨hu, hv⟩ (u, u) ⟨hu, hu⟩ hdist
      simp only [Real.dist_eq, Function.uncurry_apply_pair] at hval
      linarith [(abs_lt.mp hval).2, hρ₂_diag u hu.2]
    obtain ⟨t, htB, ht_fin, hB_sub⟩ := hB_comp.elim_finite_subcover_image
      (c := fun c : X ↦ Metric.ball c (δ / 4)) (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self (by positivity)))
    let tf : Finset X := ht_fin.toFinset; let m : ℕ := tf.card
    let e : Fin m ≃ tf := (Fintype.equivFinOfCardEq (Fintype.card_coe tf)).symm
    let c : Fin m → X := fun i ↦ (e i).val
    have hcB (i : Fin m) : c i ∈ B := htB ((ht_fin.mem_toFinset).mp (e i).property)
    have hB_cov : B ⊆ ⋃ i : Fin m, Metric.ball (c i) (δ / 4) := fun x hx ↦ by
      obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.mp (hB_sub hx)
      exact Set.mem_iUnion.mpr ⟨e.symm ⟨y, ht_fin.mem_toFinset.mpr hyt⟩, by simpa [c] using hxy⟩
    let A (i : Fin m) : Set X :=
      (B ∩ Metric.ball (c i) (δ / 4)) \ ⋃ (j : Fin m) (_ : j < i), Metric.ball (c j) (δ / 4)
    have hA_meas (i : Fin m) : MeasurableSet (A i) :=
      (hB_comp.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet).diff
        (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
    have hA_sub_B (i : Fin m) : A i ⊆ B := Set.sdiff_subset.trans Set.inter_subset_left
    have hA_disj : Pairwise (Disjoint on A) := fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦
      (lt_or_gt_of_ne hij).elim (fun hlt ↦ hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1.2⟩))
        (fun hgt ↦ hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1.2⟩))
    have hA_union : ⋃ i : Fin m, A i = B := by
      ext x; refine ⟨fun hx ↦ let ⟨i, hxi⟩ := Set.mem_iUnion.mp hx; hA_sub_B i hxi, fun hxB ↦ ?_⟩
      obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp (hB_cov hxB)
      let Sx : Finset (Fin m) := Finset.univ.filter fun i ↦ x ∈ Metric.ball (c i) (δ / 4)
      have hSx : Sx.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
      refine Set.mem_iUnion.mpr ⟨Sx.min' hSx,
        ⟨hxB, (Finset.mem_filter.mp (Finset.min'_mem Sx hSx)).2⟩, fun hprev ↦ ?_⟩
      obtain ⟨j, hji₀, hxj⟩ := Set.mem_iUnion₂.mp hprev
      exact absurd (Finset.min'_le Sx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩))
        (not_le.mpr hji₀)
    have hU_ex (i : Fin m) : ∃ U : Set X, IsOpen U ∧ A i ⊆ U ∧ U ⊆ Metric.ball (c i) (δ / 4) ∧
        μ U ≤ μ (A i) + ENNReal.ofReal (1 / (m + 1 : ℝ)) := by
      have hfin : μ (A i) < ⊤ := (measure_mono (hA_sub_B i)).trans_lt hB_comp.measure_lt_top
      obtain ⟨V, hAV, hVopen, hVlt⟩ := Set.exists_isOpen_lt_of_lt (A i) _ (ENNReal.lt_add_right
        hfin.ne (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (m + 1))).ne')
      exact ⟨V ∩ Metric.ball (c i) (δ / 4), hVopen.inter Metric.isOpen_ball,
        Set.subset_inter hAV (Set.sdiff_subset.trans Set.inter_subset_right),
        Set.inter_subset_right, (measure_mono Set.inter_subset_left).trans hVlt.le⟩
    choose U hU_open hAU hU_ball hU_meas using hU_ex
    have hU_sub_B' (i : Fin m) : U i ⊆ B' := fun x hx ↦ by
      have h1 : dist x (c i) < δ / 4 := hU_ball i hx
      have h2 : dist (c i) x₀ ≤ (R : ℝ) := hcB i; have h3 : δ ≤ 1 := min_le_right _ _
      simp only [B', Metric.mem_closedBall]; linarith [dist_triangle x (c i) x₀]
    have hU_real_sum : ∑ i : Fin m, μ.real (U i) ≤ μ.real B + 1 := by
      have hA_ne (i : Fin m) : μ (A i) ≠ ⊤ :=
        ((measure_mono (hA_sub_B i)).trans_lt (hB_comp.measure_lt_top (μ := μ))).ne
      have hA_sum : ∑ i : Fin m, μ.real (A i) = μ.real B := by
        rw [Measure.real_def, ← show ∑ i : Fin m, μ (A i) = μ B by
          rw [← hA_union, measure_iUnion hA_disj hA_meas, tsum_fintype]]
        exact (ENNReal.toReal_sum fun i _ ↦ hA_ne i).symm
      calc ∑ i : Fin m, μ.real (U i)
          ≤ ∑ i : Fin m, (μ.real (A i) + 1 / (m + 1 : ℝ)) := Finset.sum_le_sum fun i _ ↦ by
            have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
              ⟨hA_ne i, ENNReal.ofReal_ne_top⟩) (hU_meas i)
            rwa [ENNReal.toReal_add (hA_ne i) ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal (by positivity)] at hto
        _ = (∑ i : Fin m, μ.real (A i)) + (m : ℝ) * (1 / (m + 1 : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ ≤ μ.real B + 1 := by
            rw [hA_sum, mul_one_div]
            have hm : (m : ℝ) / (m + 1 : ℝ) ≤ 1 :=
              (div_le_one (by positivity : (0 : ℝ) < m + 1)).mpr (by linarith)
            linarith
    have hρ₂_int_le (i : Fin m) :
        ∫ p in U i ×ˢ U i, ρ₂ p.1 p.2 ∂(μ.prod μ) ≤ ε * (μ.real (U i)) ^ 2 := by
      have hae_supp : ∀ᵐ p ∂((μ.prod μ).restrict (U i ×ˢ U i)),
          p ∈ (U i ×ˢ U i) ∩ (μ.support ×ˢ μ.support) :=
        (ae_restrict_mem ((hU_open i).prod (hU_open i)).measurableSet).and
          (ae_restrict_of_ae hprod_supp)
      have hfin_prod : (μ.prod μ) (U i ×ˢ U i) < ⊤ := by
        rw [Measure.prod_prod]
        have hUi := (measure_mono (hU_sub_B' i)).trans_lt (hB'_comp.measure_lt_top (μ := μ))
        exact ENNReal.mul_lt_top hUi hUi
      have hint_ρ : IntegrableOn (Function.uncurry ρ₂) (U i ×ˢ U i) (μ.prod μ) := by
        obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p ∈ Ksupp ×ˢ Ksupp, ‖Function.uncurry ρ₂ p‖ ≤ M := by
          by_cases hneK : (Ksupp ×ˢ Ksupp).Nonempty
          · obtain ⟨p₀, _, hp₀⟩ := (hKsupp_comp.prod hKsupp_comp).exists_isMaxOn hneK
              (continuous_norm.comp_continuousOn
                (hρ₂_cont.mono (Set.prod_mono Set.inter_subset_right Set.inter_subset_right)))
            exact ⟨‖Function.uncurry ρ₂ p₀‖, fun p hp ↦ hp₀ hp⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hneK; exact ⟨0, fun p hp ↦ by simp [hneK] at hp⟩
        have hmeas : AEStronglyMeasurable (Function.uncurry ρ₂)
            ((μ.prod μ).restrict (U i ×ˢ U i)) := by
          rw [show (μ.prod μ).restrict (U i ×ˢ U i) =
              ((μ.prod μ).restrict (μ.support ×ˢ μ.support)).restrict (U i ×ˢ U i) by
            rw [Measure.restrict_eq_self_of_ae_mem hprod_supp]]
          exact (hρ₂_cont.aestronglyMeasurable
            (Measure.isClosed_support.prod Measure.isClosed_support).measurableSet).restrict
        have : IsFiniteMeasure ((μ.prod μ).restrict (U i ×ˢ U i)) := ⟨by simpa using hfin_prod⟩
        exact Integrable.of_bound hmeas M (hae_supp.mono fun p ⟨⟨hp1, hp2⟩, ⟨hs1, hs2⟩⟩ ↦
          hM p ⟨⟨hU_sub_B' i hp1, hs1⟩, ⟨hU_sub_B' i hp2, hs2⟩⟩)
      calc ∫ p in U i ×ˢ U i, ρ₂ p.1 p.2 ∂(μ.prod μ)
          ≤ ∫ _ in U i ×ˢ U i, ε ∂(μ.prod μ) :=
            integral_mono_ae hint_ρ (integrableOn_const (hs := hfin_prod.ne)) <|
              hae_supp.mono fun p ⟨⟨hp1, hp2⟩, ⟨hs1, hs2⟩⟩ ↦ by
                have hd1 := Metric.mem_ball.mp (hU_ball i hp1)
                have hd2 := Metric.mem_ball.mp (hU_ball i hp2)
                exact hρ₂_small p.1 ⟨hU_sub_B' i hp1, hs1⟩ p.2 ⟨hU_sub_B' i hp2, hs2⟩
                  (by linarith [dist_triangle_right p.1 p.2 (c i)])
        _ = ε * (μ.real (U i)) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def, Measure.prod_prod,
              ENNReal.toReal_mul, sq, Measure.real_def]
    have hE_sub : {η : LocallyFiniteMeasure X | ∃ x ∈ B, 1 < (η : Measure X) {x}} ⊆
        ⋃ i : Fin m, {η : LocallyFiniteMeasure X | 1 < (η : Measure X) (U i)} :=
      fun η ⟨x, hxB, hx1⟩ ↦ let ⟨i, hxi⟩ := Set.mem_iUnion.mp (hA_union.symm ▸ hxB)
        Set.mem_iUnion.mpr ⟨i, hx1.trans_le (measure_mono (Set.singleton_subset_iff.mpr
          (hAU i hxi)))⟩
    calc (Q : Measure _) {η : LocallyFiniteMeasure X | ∃ x ∈ B, 1 < (η : Measure X) {x}}
        ≤ ∑ i : Fin m, (Q : Measure _) {η : LocallyFiniteMeasure X | 1 < (η : Measure X) (U i)} :=
          (measure_mono hE_sub).trans (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ i : Fin m, ENNReal.ofReal (ε * (μ.real (U i)) ^ 2) := Finset.sum_le_sum fun i _ ↦
          (hbound (U i) (hU_open i) (Metric.isBounded_ball.subset (hU_ball i))).trans
            (ENNReal.ofReal_le_ofReal (hρ₂_int_le i))
      _ = ENNReal.ofReal (ε * ∑ i : Fin m, (μ.real (U i)) ^ 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.mul_sum]
      _ ≤ ENNReal.ofReal (ε * (μ.real B + 1) ^ 2) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            ((Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).trans
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hU_real_sum 2))
            hε.le)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) bot_le
  rw [zero_add]; have hC_pos : 0 < (μ.real B + 1) ^ 2 := by positivity
  exact (hE_le _ (div_pos (NNReal.coe_pos.mpr hδ) hC_pos)).trans_eq
    (by rw [div_mul_cancel₀ _ hC_pos.ne', ENNReal.ofReal_coe_nnreal])

/-! ### Part 4: PGF extension from compactly supported Laplace functionals -/

private lemma complex_ofReal_integral {α : Type*} [MeasurableSpace α] {m : Measure α} (f : α → ℝ) :
    ((∫ x, f x ∂m : ℝ) : ℂ) = ∫ x, (f x : ℂ) ∂m :=
  (integral_ofReal (𝕜 := ℂ) (μ := m) (f := f)).symm

private lemma prod_le_pow_card_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) {C : ℝ}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hC : ∀ x ∈ s, f x ≤ C) : ∏ x ∈ s, f x ≤ C ^ s.card := by
  simpa [Finset.prod_const] using Finset.prod_le_prod₀ h0 hC

private lemma ae_pi_forall {X : Type u} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {k : ℕ} {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x : Fin k → X ∂(Measure.pi fun _ : Fin k ↦ μ), ∀ i : Fin k, P (x i) := by
  obtain ⟨N, hN_sub, _, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  rw [ae_iff]
  refine measure_mono_null
    (t := ⋃ i : Fin k, Set.univ.pi (Function.update (fun _ : Fin k ↦ Set.univ) i N))
    (fun x hx ↦ by
      push Not at hx; obtain ⟨i, hi⟩ := hx
      exact Set.mem_iUnion.mpr ⟨i, fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simp [hN_sub hi]
        · simp [hji]⟩)
    (measure_iUnion_null fun i ↦ by
      rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hN_zero]))

private noncomputable def restrictKernel {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (K : X → X → ℂ) (B : Set X) (u v : X) : ℂ := by
  classical
  exact if u ∈ B ∩ μ.support ∧ v ∈ B ∩ μ.support then K u v else 0

private lemma norm_mul_restrictKernel_le {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {K : X → X → ℂ} {B U : Set X} {φ : X → ℂ} {c M : ℝ}
    (hc : 0 ≤ c) (hM0 : 0 ≤ M)
    (hM : ∀ u ∈ B ∩ μ.support, ∀ v ∈ B ∩ μ.support, ‖K u v‖ ≤ M)
    (hφ : ∀ u ∈ U, ‖φ u‖ ≤ c) (hφ0 : ∀ u, u ∉ U → φ u = 0) (u v : X) :
    ‖φ u * restrictKernel μ K B u v‖ ≤
      U.indicator (fun _ ↦ c * M) u * B.indicator (fun _ ↦ 1) v := by
  have hw_nn : 0 ≤ U.indicator (fun _ ↦ c * M) u * B.indicator (fun _ ↦ (1 : ℝ)) v :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hc hM0) u)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) v)
  by_cases hu : u ∈ U
  · dsimp only [restrictKernel]; split_ifs with huv
    · rw [norm_mul, Set.indicator_of_mem hu, Set.indicator_of_mem huv.2.1, mul_one]
      exact mul_le_mul (hφ u hu) (hM u huv.1 v huv.2) (norm_nonneg _) hc
    · simpa using hw_nn
  · simpa [hφ0 u hu] using hw_nn

private lemma tendsto_measureFredholmDetC_of_dominated_ae
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {K : ℕ → X → X → ℂ} {K₀ : X → X → ℂ} {w₁ w₂ : X → ℝ}
    (hKm : ∀ n, Measurable (Function.uncurry (K n)))
    (hw₁ : ∀ x, 0 ≤ w₁ x) (hw₂ : ∀ x, 0 ≤ w₂ x) (hK : ∀ n x y, ‖K n x y‖ ≤ w₁ x * w₂ y)
    (hint : Integrable (fun x ↦ w₁ x * w₂ x) μ)
    (hlim : ∀ᵐ x ∂μ, ∀ y, Tendsto (fun n ↦ K n x y) atTop (𝓝 (K₀ x y))) :
    Tendsto (fun n ↦ measureFredholmDetC μ (K n)) atTop (𝓝 (measureFredholmDetC μ K₀)) := by
  set I := ∫ x, w₁ x * w₂ x ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun x ↦ mul_nonneg (hw₁ x) (hw₂ x)
  have hterm (k : ℕ) : Tendsto (fun n ↦ measureFredholmTermC μ (K n) k) atTop
      (𝓝 (measureFredholmTermC μ K₀ k)) := by
    rw [measureFredholmTermC_def]; simp_rw [measureFredholmTermC_def]
    have hmeas_det (L : X → X → ℂ) (hLm : Measurable (Function.uncurry L)) :
        Measurable (fun x : Fin k → X ↦ (Matrix.of fun i j : Fin k ↦ L (x i) (x j)).det) := by
      simp_rw [Matrix.det_apply]
      refine Finset.measurable_sum _ fun σ _ ↦ (Finset.measurable_prod _ fun i _ ↦ ?_).const_smul _
      have hp : Measurable (fun x : Fin k → X ↦ (x (σ i), x i)) :=
        (measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i)
      simpa [Function.comp_def, Function.uncurry] using hLm.comp hp
    refine tendsto_integral_of_dominated_convergence
      (fun x : Fin k → X ↦ (k : ℝ) ^ ((k : ℝ) / 2) * ∏ i : Fin k, (w₁ (x i) * w₂ (x i)))
      (fun n ↦ (hmeas_det (K n) (hKm n)).aestronglyMeasurable)
      ((Integrable.fintype_prod (f := fun _ : Fin k ↦ fun y ↦ w₁ y * w₂ y)
        (fun _ ↦ hint)).const_mul _)
      (fun n ↦ ae_of_all _ fun x ↦ by
        have h := norm_det_le_of_le_mul_complex (M := Matrix.of fun i j : Fin k ↦ K n (x i) (x j))
          (a := fun i ↦ w₁ (x i)) (b := fun j ↦ w₂ (x j))
          (fun i ↦ hw₁ (x i)) (fun j ↦ hw₂ (x j)) (fun i j ↦ hK n (x i) (x j))
        rwa [mul_assoc, ← Finset.prod_mul_distrib] at h)
      ((ae_pi_forall (k := k) hlim).mono fun x hx ↦
        ((Continuous.matrix_det continuous_id).tendsto
          (Matrix.of fun i j : Fin k ↦ K₀ (x i) (x j))).comp
          (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hx i (x j)))
  simp_rw [measureFredholmDetC_def]
  refine tendsto_tsum_of_dominated_convergence (summable_pow_mul_rpow_div_factorial I)
    (fun k ↦ (hterm k).const_mul _) (Eventually.of_forall fun n k ↦ ?_)
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
    abs_of_nonneg hI0]
  exact (mul_le_mul_of_nonneg_left (norm_measureFredholmTermC_le (hKm n) hw₁ hw₂ (hK n) hint k)
    (by positivity)).trans_eq (by ring)

section ProperHelpers

variable {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

omit [ProperSpace X] in
private lemma measurable_restrictKernel {μ : Measure X} {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {B : Set X} (hB : IsCompact B) :
    Measurable (Function.uncurry (restrictKernel μ K B)) :=
  (isMercerContractionKernel_iff.mp hK).1.ite
    ((hB.isClosed.measurableSet.inter Measure.isClosed_support.measurableSet).prod
      (hB.isClosed.measurableSet.inter Measure.isClosed_support.measurableSet)) measurable_const

omit [BorelSpace X] in
private lemma measureFredholmDetC_eq_restrictKernel {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : X → X → ℂ} {B : Set X} {φ : X → ℂ} (hφ : Function.support φ ⊆ B) :
    measureFredholmDetC μ (fun u v ↦ φ u * K u v) =
      measureFredholmDetC μ (fun u v ↦ φ u * restrictKernel μ K B u v) := by
  classical
  rw [measureFredholmDetC_def, measureFredholmDetC_def]; congr 1; funext k; congr 1
  rw [measureFredholmTermC_def, measureFredholmTermC_def]
  refine integral_congr_ae <|
    (ae_pi_forall (k := k) (ae_iff.mpr μ.measure_compl_support)).mono fun x hx ↦ ?_
  dsimp only
  by_cases hall : ∀ i : Fin k, x i ∈ B
  · congr 1; ext i j; simp only [Matrix.of_apply, restrictKernel]
    exact congrArg (φ (x i) * ·)
      (ite_eq_left_iff.mpr fun h ↦ absurd ⟨⟨hall i, hx i⟩, ⟨hall j, hx j⟩⟩ h).symm
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    have hφ0 : φ (x i₀) = 0 := by by_contra hne; exact hi₀ (hφ hne)
    rw [Matrix.det_eq_zero_of_row_eq_zero i₀ (fun _ ↦ by simp [hφ0]),
      Matrix.det_eq_zero_of_row_eq_zero i₀ (fun _ ↦ by simp [hφ0])]

omit [ProperSpace X] [BorelSpace X] in
private lemma exists_norm_bound_mercer_on_compact {μ : Measure X} {K : X → X → ℂ}
    (hK : IsMercerContractionKernel μ K) {B : Set X} (hB : IsCompact B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ B ∩ μ.support, ∀ v ∈ B ∩ μ.support, ‖K u v‖ ≤ M := by
  let S : Set X := B ∩ μ.support; have hS : IsCompact S := hB.inter_right Measure.isClosed_support
  by_cases hne : (S ×ˢ S).Nonempty
  · obtain ⟨p₀, _, hp₀⟩ := (hS.prod hS).exists_isMaxOn hne
      (continuous_norm.comp_continuousOn ((isMercerContractionKernel_iff.mp hK).2.1.mono
        (Set.prod_mono Set.inter_subset_right Set.inter_subset_right)))
    exact ⟨‖K p₀.1 p₀.2‖, norm_nonneg _, fun u hu v hv ↦ hp₀ (show (u, v) ∈ S ×ˢ S from ⟨hu, hv⟩)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun u hu v hv ↦ ((hne ▸ ⟨hu, hv⟩ : (u, v) ∈ (∅ : Set (X × X)))).elim⟩

private lemma measurable_pgf_complex_of_real {g : X → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) {B : Set X} (hB_bdd : Bornology.IsBounded B)
    (hB_meas : MeasurableSet B) (s t : ℂ) :
    Measurable (fun η : LocallyFiniteMeasure X ↦
      ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hB_bdd).toFinset,
        (1 - (s * ((max (g x) 0 : ℝ) : ℂ) + t * ((max (-g x) 0 : ℝ) : ℂ)))) := by
  classical
  let φ (r : ℝ) : ℂ := 1 - (s * ((max r 0 : ℝ) : ℂ) + t * ((max (-r) 0 : ℝ) : ℂ))
  obtain ⟨C, hC⟩ := hg_bdd; let M : ℕ := Nat.ceil (max C 0) + 1
  have hM (x : X) : |g x| ≤ (M : ℝ) :=
    ((hC x).trans (le_max_left C 0)).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  let gA (n : ℕ) (x : X) : ℝ := (⌊(2 : ℝ) ^ n * g x⌋ : ℝ) / (2 : ℝ) ^ n
  let F (n : ℕ) (ω : PointConfig X) : ℂ := ∏ x ∈ (ω.finite_inter hB_bdd).toFinset, φ (gA n x)
  have hF_meas (n : ℕ) : Measurable (F n) := by
    let Bd : ℤ := ((M * 2 ^ n : ℕ) : ℤ); let I : Finset ℤ := Finset.Icc (-Bd - 1) Bd
    let E (m : ℤ) : Set X := B ∩ {x : X | ⌊(2 : ℝ) ^ n * g x⌋ = m}
    have hF_eq (ω : PointConfig X) :
        F n ω = ∏ m ∈ I, φ ((m : ℝ) / (2 : ℝ) ^ n) ^ (ω.pts ∩ E m).ncard := by
      let A : Finset X := (ω.finite_inter hB_bdd).toFinset
      have hmaps : ∀ x ∈ A, ⌊(2 : ℝ) ^ n * g x⌋ ∈ I := fun x _ ↦ by
        simp only [I, Finset.mem_Icc]
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        have hgx := abs_le.mp (hM x)
        have hBd : (Bd : ℝ) = (M : ℝ) * (2 : ℝ) ^ n := by push_cast [Bd]; rfl
        exact ⟨Int.le_floor.mpr (by push_cast; nlinarith),
          Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; nlinarith))⟩
      dsimp only [F]; rw [← Finset.prod_fiberwise_of_maps_to hmaps (fun x ↦ φ (gA n x))]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [Finset.prod_congr rfl (g := fun _ ↦ φ ((m : ℝ) / (2 : ℝ) ^ n))
        (fun x hx ↦ by simp [gA, (Finset.mem_filter.mp hx).2]), Finset.prod_const]
      congr 1
      rw [← Set.ncard_coe_finset]; congr 1
      ext x; simp only [Finset.coe_filter, Set.mem_ofPred_eq, A, Set.Finite.mem_toFinset,
        Set.mem_inter_iff, E]; tauto
    rw [show F n = _ from funext hF_eq]
    exact Finset.measurable_prod I fun m _ ↦ (Measurable.of_discrete (f := fun k : ℕ ↦ _ ^ k)).comp
      (measurable_ncard_inter_pointConfig
        (hB_meas.inter (((hg_meas.const_mul ((2 : ℝ) ^ n)).floor) (measurableSet_singleton m))))
  have hpc : Measurable (fun ω : PointConfig X ↦
      ∏ x ∈ (ω.finite_inter hB_bdd).toFinset, φ (g x)) := by
    refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr fun ω ↦
      tendsto_finsetProd _ fun x _ ↦ ?_)
    have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlow : Tendsto (fun n : ℕ ↦ g x - (1 / 2 : ℝ) ^ n) atTop (𝓝 (g x)) := by
      simpa using tendsto_const_nhds.sub hpow0
    have hgx : Tendsto (fun n : ℕ ↦ gA n x) atTop (𝓝 (g x)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n ↦ by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          rw [one_div, inv_pow, ← one_div, le_div_iff₀ hpos, sub_mul, one_div_mul_cancel hpos.ne']
          linarith [Int.sub_one_lt_floor ((2 : ℝ) ^ n * g x)])
        (fun n ↦ (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr
          (by linarith [Int.floor_le ((2 : ℝ) ^ n * g x)]))
    exact tendsto_const_nhds.sub
      ((((Complex.continuous_ofReal.tendsto _).comp (hgx.max tendsto_const_nhds)).const_mul s).add
        (((Complex.continuous_ofReal.tendsto _).comp (hgx.neg.max tendsto_const_nhds)).const_mul t))
  exact hpc.comp (PointConfig.measurable_ofMeasure.comp LocallyFiniteMeasure.measurable_toMeasure)

private lemma intensity_null_of_laplace
    {Q : ProbabilityMeasure (LocallyFiniteMeasure X)}
    {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : X → X → ℂ} (hK : IsMercerContractionKernel μ K)
    (hsimple : (Q : Measure (LocallyFiniteMeasure X))
      {η | (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0)
    (hlap : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
      ((∫ η : LocallyFiniteMeasure X, Real.exp (- ∫ x, f x ∂(η : Measure X))
        ∂(Q : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
        measureFredholmDetC μ (fun u v ↦ ((1 - Real.exp (- f u)) : ℂ) * K u v))
    {N : Set X} (hN : μ N = 0) :
    ∀ᵐ η : LocallyFiniteMeasure X ∂(Q : Measure (LocallyFiniteMeasure X)),
      (η : Measure X) N = 0 := by
  classical
  let μQ : Measure (LocallyFiniteMeasure X) := Q
  by_cases hne : IsEmpty X
  · exact ae_of_all _ fun η ↦ by rw [Measure.eq_zero_of_isEmpty (η : Measure X)]; rfl
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hne
  have hball_null (R : ℕ) :
      μQ {η | 0 < (η : Measure X) (N ∩ Metric.closedBall x₀ (R : ℝ))} = 0 := by
    let B := Metric.closedBall x₀ (R : ℝ); let B' := Metric.closedBall x₀ ((R : ℝ) + 1)
    have hB'_comp : IsCompact B' := isCompact_closedBall x₀ ((R : ℝ) + 1)
    obtain ⟨M, hM0, hM⟩ := exists_norm_bound_mercer_on_compact hK hB'_comp
    let b (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) / ((k + 1).factorial : ℝ)
    have hb_sum : Summable b :=
      ((summable_pow_mul_rpow_div_factorial 1).comp_injective (add_left_injective 1)).congr
        fun _ ↦ by simp [b]
    set S₀ : ℝ := ∑' k, b k; have hS₀ : 0 ≤ S₀ := tsum_nonneg fun _ ↦ by positivity
    set c₁ : ℝ := 1 - Real.exp (-1)
    have hc₁ : 0 < c₁ := by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    have hle_eps (ε : ℝ) (hε : 0 < ε) :
        μQ {η | 0 < (η : Measure X) (N ∩ B)} ≤ ENNReal.ofReal ε := by
      let δ : ℝ := min 1 (ε * c₁ / (2 * (M + 1) * (S₀ + 1)))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
      obtain ⟨V, hNV, hV_open, hV_lt⟩ := Set.exists_isOpen_lt_of_lt (N ∩ B)
        (ENNReal.ofReal (δ / (M + 1))) (by
          rw [measure_mono_null Set.inter_subset_left hN]
          exact ENNReal.ofReal_pos.mpr (by positivity))
      let U : Set X := V ∩ Metric.ball x₀ ((R : ℝ) + 1)
      have hU_open : IsOpen U := hV_open.inter Metric.isOpen_ball
      have hNB_sub_U : N ∩ B ⊆ U := Set.subset_inter hNV (Set.inter_subset_right.trans fun x hx ↦
        Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hx]))
      have hU_sub_B' : U ⊆ B' := Set.inter_subset_right.trans Metric.ball_subset_closedBall
      have hMU_le : M * μ.real U ≤ δ := by
        have hU_le : μ.real U ≤ δ / (M + 1) := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top
            ((measure_mono (Set.inter_subset_left : U ⊆ V)).trans hV_lt.le)
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        exact (mul_le_mul_of_nonneg_left hU_le hM0).trans
          (by rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < M + 1)]; nlinarith)
      have hL_le (L : Set X) (hL_comp : IsCompact L) (hLU : L ⊆ U) :
          μQ {η | 0 < (η : Measure X) L} ≤ ENNReal.ofReal ε := by
        obtain ⟨g, hg1, hgc, hgsupp, hgIcc⟩ :=
          exists_continuousMap_one_of_isCompact_subset_isOpen hL_comp hU_open hLU
        let f : C_c(X, ℝ) := ⟨g, hgc⟩; have hf_nn (x : X) : 0 ≤ f x := (hgIcc x).1
        let E : Set (LocallyFiniteMeasure X) := {η | 0 < (η : Measure X) L}
        have hE_meas : MeasurableSet E :=
          ((Measure.measurable_coe hL_comp.isClosed.measurableSet).comp
            LocallyFiniteMeasure.measurable_toMeasure) measurableSet_Ioi
        have hint_e : Integrable (fun η : LocallyFiniteMeasure X ↦
            Real.exp (- ∫ x, f x ∂(η : Measure X))) μQ :=
          Integrable.of_bound
            (LocallyFiniteMeasure.continuous_exp_neg_integral f).aestronglyMeasurable 1
            (ae_of_all _ fun η ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf_nn)))
        have hQ_le : c₁ * μQ.real E ≤
            1 - ∫ η : LocallyFiniteMeasure X, Real.exp (- ∫ x, f x ∂(η : Measure X)) ∂μQ := by
          have hmono := integral_mono_ae
            ((integrableOn_const (C := c₁) (hs := measure_ne_top _ _)).integrable_indicator hE_meas)
            ((integrable_const 1).sub hint_e) ((ae_iff.mpr hsimple).mono fun η ⟨hint, _⟩ ↦ by
              dsimp only [Pi.sub_apply]; by_cases hηE : η ∈ E
              · rw [Set.indicator_of_mem hηE]
                obtain ⟨k, hk⟩ := hint.exists_eq_natCast hL_comp.isClosed.measurableSet
                  hL_comp.measure_lt_top
                have hk1 : (1 : ℝ) ≤ (η : Measure X).real L := by
                  have hpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
                    have h0 : 0 < (η : Measure X) L := hηE; simp [hk, hk0] at h0
                  rw [Measure.real, hk, ENNReal.toReal_natCast]; exact_mod_cast hpos
                have hf_ge : (η : Measure X).real L ≤ ∫ x, f x ∂(η : Measure X) := by
                  have hL_lt : (η : Measure X) L ≠ ∞ :=
                    (hL_comp.measure_lt_top (μ := (η : Measure X))).ne
                  simpa [integral_indicator hL_comp.isClosed.measurableSet] using
                    integral_mono
                      ((integrableOn_const (C := (1 : ℝ)) (hs := hL_lt)).integrable_indicator
                        hL_comp.isClosed.measurableSet) f.integrable fun x ↦ by
                      by_cases hx : x ∈ L
                      · have h1 : f x = 1 := hg1 hx; simp [hx, h1]
                      · simp [hx, hf_nn x]
                linarith [Real.exp_le_exp.mpr (show - ∫ x, f x ∂(η : Measure X) ≤ -1 by linarith)]
              · rw [Set.indicator_of_notMem hηE]
                linarith [Real.exp_le_one_iff.mpr
                  (neg_nonpos.mpr (integral_nonneg (μ := (η : Measure X)) hf_nn))])
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm] at hmono
          change _ ≤ ∫ η : LocallyFiniteMeasure X, (1 - Real.exp (- ∫ x, f x ∂(η : Measure X)))
            ∂μQ at hmono
          rwa [integral_sub (integrable_const 1) hint_e, integral_const, probReal_univ,
            one_smul] at hmono
        let φ (u : X) : ℂ := ((1 - Real.exp (- f u) : ℝ) : ℂ); let K_B := restrictKernel μ K B'
        have hKm : Measurable (Function.uncurry (fun u v ↦ φ u * K_B u v)) :=
          ((Complex.continuous_ofReal.measurable.comp (measurable_const.sub
            (Real.continuous_exp.measurable.comp f.continuous.measurable.neg))).comp
            measurable_fst).mul (measurable_restrictKernel hK hB'_comp)
        have hw_eq : (fun x ↦ U.indicator (fun _ ↦ 1 * M) x * B'.indicator (fun _ ↦ (1 : ℝ)) x) =
            U.indicator (fun _ ↦ M) := by
          funext x; by_cases hx : x ∈ U
          · simp [hx, hU_sub_B' hx]
          · simp [hx]
        have hint_w : Integrable (fun x ↦
            U.indicator (fun _ ↦ 1 * M) x * B'.indicator (fun _ ↦ (1 : ℝ)) x) μ := by
          rw [hw_eq]; exact (integrableOn_const (hs := ((measure_mono hU_sub_B').trans_lt
            hB'_comp.measure_lt_top).ne)).integrable_indicator hU_open.measurableSet
        have hbound_K := norm_mul_restrictKernel_le zero_le_one hM0 hM (U := U) (φ := φ)
          (fun u _ ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
              (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nn u))])]
            linarith [Real.exp_pos (- f u)])
          (fun u hu ↦ by
            have hf0 : f u = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hu (hgsupp hm)
            simp [φ, hf0])
        have hterm_le (k : ℕ) :
            ‖(-1 : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ) *
              measureFredholmTermC μ (fun u v ↦ φ u * K_B u v) (k + 1)‖ ≤ δ * b k := by
          rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
          have hb := norm_measureFredholmTermC_le hKm
            (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
            (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hbound_K hint_w (k + 1)
          rw [hw_eq, integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul,
            mul_comm (μ.real U) M] at hb
          have hpow : (M * μ.real U) ^ (k + 1) ≤ δ := calc
            (M * μ.real U) ^ (k + 1) ≤ δ ^ (k + 1) :=
              pow_le_pow_left₀ (mul_nonneg hM0 ENNReal.toReal_nonneg) hMU_le _
            _ = δ * δ ^ k := pow_succ' _ _
            _ ≤ δ * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hδ_pos.le (min_le_left _ _)) hδ_pos.le
            _ = δ := mul_one _
          exact (mul_le_mul_of_nonneg_left
            (hb.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
            (by positivity)).trans_eq (by dsimp only [b]; ring)
        have hs1 := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hb_sum.mul_left δ)
        have hfred_le : ‖(1 : ℂ) - measureFredholmDetC μ (fun u v ↦ φ u * K u v)‖ ≤ δ * S₀ := by
          rw [measureFredholmDetC_eq_restrictKernel (B := B') (fun u hu ↦ by
            by_contra hnu; have hf0 : f u = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
              hnu (hU_sub_B' (hgsupp hm))
            simp [φ, hf0] at hu), measureFredholmDetC_def,
            ((summable_nat_add_iff 1).mp hs1.of_norm).tsum_eq_zero_add]
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
            measureFredholmTermC_zero, sub_add_cancel_left, norm_neg]
          exact ((norm_tsum_le_tsum_norm hs1).trans
            (hs1.tsum_le_tsum hterm_le (hb_sum.mul_left δ))).trans_eq tsum_mul_left
        have hreal_le : 1 - ∫ η : LocallyFiniteMeasure X,
            Real.exp (- ∫ x, f x ∂(η : Measure X)) ∂μQ ≤ δ * S₀ := by
          have h1 : ‖((1 - ∫ η : LocallyFiniteMeasure X,
              Real.exp (- ∫ x, f x ∂(η : Measure X)) ∂μQ : ℝ) : ℂ)‖ ≤ δ * S₀ := by
            rw [Complex.ofReal_sub, Complex.ofReal_one, hlap f hf_nn]
            simpa only [φ, Complex.ofReal_sub, Complex.ofReal_one] using hfred_le
          rw [Complex.norm_real, Real.norm_eq_abs] at h1; exact (le_abs_self _).trans h1
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ E)]; refine ENNReal.ofReal_le_ofReal ?_
        have hprod : δ * S₀ ≤ ε * c₁ / 2 :=
          (mul_le_mul (min_le_right _ _) (by nlinarith : S₀ ≤ (M + 1) * (S₀ + 1)) hS₀
            (by positivity)).trans_eq (by field_simp)
        change μQ.real E ≤ ε; nlinarith
      let Km (m : ℕ) : Set X := B' ∩ ⋂ y ∈ Uᶜ, {x | (m + 1 : ℝ)⁻¹ ≤ dist x y}
      have hKm_sub (m : ℕ) : Km m ⊆ U := fun x hx ↦ by
        by_contra hxU
        have hle : (m + 1 : ℝ)⁻¹ ≤ dist x x := Set.mem_iInter₂.mp hx.2 x hxU
        rw [dist_self] at hle; linarith [show (0 : ℝ) < (m + 1 : ℝ)⁻¹ by positivity]
      have hKm_mono : Monotone Km := fun m₁ m₂ hle x hx ↦ ⟨hx.1, Set.mem_iInter₂.mpr fun y hy ↦
        (inv_anti₀ (by positivity : (0 : ℝ) < (m₁ : ℝ) + 1)
          (by exact_mod_cast Nat.add_le_add_right hle 1)).trans (Set.mem_iInter₂.mp hx.2 y hy)⟩
      have hKm_union : ⋃ m : ℕ, Km m = U :=
        Subset.antisymm (Set.iUnion_subset hKm_sub) fun x hx ↦ by
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr; rw [one_div] at hm
          refine Set.mem_iUnion.mpr ⟨m, hU_sub_B' hx, Set.mem_iInter₂.mpr fun y hy ↦
            hm.le.trans (le_of_not_gt fun hlt ↦
              hy (hball (Metric.mem_ball.mpr (by rw [dist_comm]; exact hlt))))⟩
      have hEU : {η : LocallyFiniteMeasure X | 0 < (η : Measure X) U} =
          ⋃ m : ℕ, {η : LocallyFiniteMeasure X | 0 < (η : Measure X) (Km m)} := by
        ext η; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ← hKm_union, hKm_mono.measure_iUnion,
          lt_iSup_iff]
      refine (measure_mono (t := {η : LocallyFiniteMeasure X | 0 < (η : Measure X) U})
        fun η hη ↦ lt_of_lt_of_le hη (measure_mono hNB_sub_U)).trans ?_
      rw [hEU, (show Monotone (fun m ↦ {η : LocallyFiniteMeasure X | 0 < (η : Measure X) (Km m)})
        from fun _ _ hle _ hη ↦ lt_of_lt_of_le hη (measure_mono (hKm_mono hle))).measure_iUnion]
      exact iSup_le fun m ↦ hL_le (Km m) (hB'_comp.inter_right
        (isClosed_biInter fun _ _ ↦
          isClosed_le continuous_const (continuous_id.dist continuous_const)))
        (hKm_sub m)
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) bot_le
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]; exact hle_eps δ (NNReal.coe_pos.mpr hδ)
  have hball_ae (R : ℕ) : ∀ᵐ η : LocallyFiniteMeasure X ∂μQ,
      (η : Measure X) (N ∩ Metric.closedBall x₀ (R : ℝ)) = 0 := by
    rw [ae_iff]; convert hball_null R using 2; ext η; simp [pos_iff_ne_zero]
  filter_upwards [ae_all_iff.mpr hball_ae] with η hη
  rw [show N = ⋃ R : ℕ, N ∩ Metric.closedBall x₀ (R : ℝ) by
    ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall]
    exact ⟨fun hx ↦ let ⟨R, hR⟩ := exists_nat_ge (dist x x₀); ⟨R, hx, hR⟩, fun ⟨_, hx, _⟩ ↦ hx⟩]
  exact measure_iUnion_null hη

private lemma exists_Cc_ae_tendsto_of_bdd_Icc {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {h : X → ℝ} (hh_meas : Measurable h) {C : ℝ} (hC0 : 0 ≤ C)
    (hh_nn : ∀ x, 0 ≤ h x) (hh_le : ∀ x, h x ≤ C) {B : Set X} (hB_comp : IsCompact B)
    (hh_supp : Function.support h ⊆ B) :
    ∃ (Bχ : Set X) (f : ℕ → C_c(X, ℝ)), IsCompact Bχ ∧ B ⊆ Bχ ∧
      (∀ n x, 0 ≤ f n x) ∧ (∀ n, Function.support (f n) ⊆ Bχ) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (h x))) := by
  have hh_int : Integrable h μ :=
    ((integrableOn_const (C := C) (hs := hB_comp.measure_lt_top.ne)).integrable_indicator
      hB_comp.isClosed.measurableSet).mono' hh_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn x)]
        by_cases hx : x ∈ B
        · simp [hx, hh_le x]
        · simp [hx, show h x = 0 by by_contra hne; exact hx (hh_supp hne)])
  obtain ⟨χ0, hχ1, hχcomp, _, hχIcc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hB_comp isOpen_univ (subset_univ _)
  let χ : C_c(X, ℝ) := ⟨χ0, hχcomp⟩; let Bχ : Set X := tsupport χ
  have happrox (n : ℕ) : ∃ u : X → ℝ, Continuous u ∧
      ∫⁻ x, ‖h x - u x‖ₑ ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    obtain ⟨u, _, hlint, hucont, _⟩ := hh_int.exists_hasCompactSupport_lintegral_sub_le
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)).ne'
    exact ⟨u, hucont, hlint⟩
  choose u hu_cont hu_l1 using happrox
  let f (n : ℕ) : C_c(X, ℝ) :=
    ⟨⟨fun x ↦ χ x * min (max (u n x) 0) C,
      χ.continuous.mul (((hu_cont n).max continuous_const).min continuous_const)⟩,
      χ.hasCompactSupport.mul_right⟩
  have hf_nn (n : ℕ) (x : X) : 0 ≤ f n x := mul_nonneg (hχIcc x).1 (le_min (le_max_right _ _) hC0)
  have hf_dist (n : ℕ) (x : X) : |h x - f n x| ≤ |h x - u n x| := by
    by_cases hx : x ∈ B
    · have h1 : χ x = 1 := hχ1 hx; rw [show f n x = min (max (u n x) 0) C by simp [f, h1]]
      have hlo := hh_nn x; have hhi := hh_le x
      rcases le_total (u n x) 0 with h1 | h1
      · rw [max_eq_right h1, min_eq_left hC0, sub_zero, abs_of_nonneg hlo,
          abs_of_nonneg (by linarith)]; linarith
      · rcases le_total (u n x) C with h2 | h2
        · rw [max_eq_left h1, min_eq_left h2]
        · rw [max_eq_left h1, min_eq_right h2, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
    · rw [show h x = 0 by by_contra hne; exact hx (hh_supp hne), zero_sub, zero_sub, abs_neg,
        abs_neg, abs_of_nonneg (hf_nn n x)]
      exact (mul_le_of_le_one_left (le_min (le_max_right _ _) hC0) (hχIcc x).2).trans
        ((min_le_left _ _).trans (max_le (le_abs_self _) (abs_nonneg _)))
  refine ⟨Bχ, f, χ.hasCompactSupport, fun x hx ↦ subset_tsupport _ (by
    have h1 : χ x = 1 := hχ1 hx; simp [h1]), hf_nn, fun n x hx ↦ by
      by_contra hnx; simp [f, image_eq_zero_of_notMem_tsupport hnx] at hx, ?_⟩
  have hmeas_d (n : ℕ) : Measurable (fun x ↦ ‖h x - f n x‖ₑ) :=
    (hh_meas.sub (f n).continuous.measurable).eNorm
  have htsum_lt : ∫⁻ x, ∑' n : ℕ, ‖h x - f n x‖ₑ ∂μ < ⊤ := by
    rw [lintegral_tsum fun n ↦ (hmeas_d n).aemeasurable]
    calc ∑' n : ℕ, ∫⁻ x, ‖h x - f n x‖ₑ ∂μ
        ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := tsum_le_tsum fun n ↦
          (lintegral_mono fun x ↦ by
            simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hf_dist n x)).trans
            (hu_l1 n)
      _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have htsum_meas : Measurable (fun x ↦ ∑' n : ℕ, ‖h x - f n x‖ₑ) := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun n _ ↦ hmeas_d n
  filter_upwards [ae_lt_top' htsum_meas.aemeasurable htsum_lt.ne] with x hx
  have hsum_real : Summable (fun n ↦ |h x - f n x|) :=
    (ENNReal.summable_toReal (by simpa [Real.eNorm_eq_ofReal_abs] using hx.ne)).congr
      fun _ ↦ ENNReal.toReal_ofReal (abs_nonneg _)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_real.tendsto_atTop_zero ε hε
  exact ⟨N, fun n hn ↦ by
    have hNn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_abs] at hNn
    rwa [Real.dist_eq, abs_sub_comm]⟩

private lemma pgf_eq_measureFredholmDetC_of_Icc_half
    {Q : ProbabilityMeasure (LocallyFiniteMeasure X)} {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : X → X → ℂ} (hK : IsMercerContractionKernel μ K)
    (hsimple : (Q : Measure (LocallyFiniteMeasure X))
      {η | (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0)
    (hlap : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
      ((∫ η : LocallyFiniteMeasure X, Real.exp (- ∫ x, f x ∂(η : Measure X))
        ∂(Q : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
        measureFredholmDetC μ (fun u v ↦ ((1 - Real.exp (- f u)) : ℂ) * K u v))
    {g : X → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_le : ∀ x, g x ≤ 1 / 2) (hbdd : Bornology.IsBounded (Function.support g)) :
    ((∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
      ∂(Q : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
      measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v) := by
  classical
  let μQ : Measure (LocallyFiniteMeasure X) := Q
  let h : X → ℝ := fun x ↦ -Real.log (1 - g x)
  obtain ⟨Bχ, f, hBχ_comp, hB_sub_Bχ, hf_nn, hf_supp, hae_conv⟩ :=
    exists_Cc_ae_tendsto_of_bdd_Icc (μ := μ) (h := h) (C := Real.log 2)
      (by dsimp only [h]; fun_prop) (Real.log_nonneg (by norm_num))
      (fun x ↦ by dsimp only [h]; linarith [Real.log_nonpos (show (0 : ℝ) ≤ 1 - g x by
        linarith [hg_le x]) (show 1 - g x ≤ 1 by linarith [hg_nn x])])
      (fun x ↦ by
        dsimp only [h]
        have h2 := Real.log_le_log (by norm_num) (show (1 / 2 : ℝ) ≤ 1 - g x by linarith [hg_le x])
        rw [one_div, Real.log_inv] at h2; linarith)
      hbdd.isCompact_closure (fun x hx ↦ subset_closure fun hg0 ↦ hx (by simp [h, hg0]))
  obtain ⟨N, hN_sub, _, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_conv)
  have hQ_null : ∀ᵐ η : LocallyFiniteMeasure X ∂μQ, (η : Measure X) N = 0 :=
    intensity_null_of_laplace hK hsimple hlap hN_zero
  have hlhs_lim : Tendsto (fun n : ℕ ↦
      ∫ η : LocallyFiniteMeasure X, Real.exp (- ∫ x, f n x ∂(η : Measure X)) ∂μQ)
      atTop (𝓝 (∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset,
          (1 - g x) ∂μQ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (LocallyFiniteMeasure.continuous_exp_neg_integral (f n)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun η ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg (hf_nn n)))) ?_
    filter_upwards [ae_iff.mpr hsimple, hQ_null] with η ⟨hint, hsimp⟩ hηN
    let ω := PointConfig.ofMeasure (η : Measure X)
    have hω_eq : ω.toMeasure = (η : Measure X) := PointConfig.toMeasure_ofMeasure hint hsimp
    let Fχ : Finset X := (ω.finite_inter hBχ_comp.isBounded).toFinset
    have hexp_eq (n : ℕ) :
        Real.exp (- ∫ x, f n x ∂(η : Measure X)) = ∏ x ∈ Fχ, Real.exp (- f n x) := by
      rw [← hω_eq, PointConfig.integral_toMeasure ω
        (show Measurable (fun x ↦ f n x) from (f n).continuous.measurable)
        (hω_eq ▸ (f n).integrable), tsum_eq_sum (s := Fχ.subtype fun x ↦ x ∈ ω.pts),
        Finset.sum_bij (fun x _ ↦ x.val) (fun _ hx ↦ Finset.mem_subtype.mp hx)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun y hy ↦ ⟨⟨y, ((ω.finite_inter hBχ_comp.isBounded).mem_toFinset.mp hy).1⟩,
            Finset.mem_subtype.mpr hy, rfl⟩)
          (fun _ _ ↦ rfl), ← Finset.sum_neg_distrib, Real.exp_sum]
      intro x hx; by_contra hne
      exact hx (Finset.mem_subtype.mpr
        ((ω.finite_inter hBχ_comp.isBounded).mem_toFinset.mpr ⟨x.property, hf_supp n hne⟩))
    have hprod_eq : ∏ x ∈ Fχ, Real.exp (- h x) =
        ∏ x ∈ (ω.finite_inter hbdd).toFinset, (1 - g x) := by
      simp_rw [show ∀ x, Real.exp (- h x) = 1 - g x from fun x ↦ by
        dsimp only [h]; rw [neg_neg, Real.exp_log (by linarith [hg_le x])]]
      refine (Finset.prod_subset (fun x hx ↦ ?_) fun x hx hnx ↦ ?_).symm
      · rw [Set.Finite.mem_toFinset] at hx ⊢; exact ⟨hx.1, hB_sub_Bχ (subset_closure hx.2)⟩
      · rw [Set.Finite.mem_toFinset] at hx hnx
        simp [show g x = 0 by by_contra hne; exact hnx ⟨hx.1, hne⟩]
    simp_rw [hexp_eq, ← hprod_eq]
    refine tendsto_finsetProd Fχ fun x hx ↦ ?_
    have hx_notN : x ∉ N := fun hxN ↦ by
      have h1 : (1 : ℝ≥0∞) = (η : Measure X) {x} := by
        rw [← hω_eq, PointConfig.toMeasure_singleton_apply,
          Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp hx).1, Pi.one_apply]
      have hle := measure_mono (μ := (η : Measure X)) (Set.singleton_subset_iff.mpr hxN)
      rw [← h1, hηN] at hle; exact absurd hle (by simp)
    exact (Real.continuous_exp.tendsto _).comp
      ((by by_contra hnc; exact hx_notN (hN_sub hnc) : Tendsto (fun n ↦ f n x) atTop (𝓝 (h x))).neg)
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_mercer_on_compact hK hBχ_comp
  let K_B := restrictKernel μ K Bχ
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      measureFredholmDetC μ (fun u v ↦ ((1 - Real.exp (- f n u)) : ℂ) * K u v))
      atTop (𝓝 (measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v))) := by
    have h1 (n : ℕ) := measureFredholmDetC_eq_restrictKernel (μ := μ) (K := K) (B := Bχ)
      (φ := fun u ↦ ((1 - Real.exp (- f n u)) : ℂ)) fun u hu ↦ by
        by_contra hnu; simp [show f n u = 0 by by_contra hne; exact hnu (hf_supp n hne)] at hu
    have h2 := measureFredholmDetC_eq_restrictKernel (μ := μ) (K := K) (B := Bχ)
      (φ := fun u ↦ (g u : ℂ)) fun u hu ↦ hB_sub_Bχ (subset_closure (by simpa using hu))
    simp_rw [h1, h2]
    refine tendsto_measureFredholmDetC_of_dominated_ae (w₁ := Bχ.indicator (fun _ ↦ 1 * M))
      (w₂ := Bχ.indicator (fun _ ↦ 1))
      (fun n ↦ ((measurable_const.sub (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (f n).continuous.measurable.neg))).comp
        measurable_fst).mul (measurable_restrictKernel hK hBχ_comp))
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fun n u v ↦ by
        simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
          norm_mul_restrictKernel_le zero_le_one hM0 hM (U := Bχ)
            (φ := fun u ↦ ((1 - Real.exp (- f n u) : ℝ) : ℂ))
            (fun u _ ↦ by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
                (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nn n u))])]
              linarith [Real.exp_pos (- f n u)])
            (fun u hu ↦ by simp [show f n u = 0 by by_contra hne; exact hu (hf_supp n hne)]) u v)
      (by
        rw [show (fun x ↦ Bχ.indicator (fun _ ↦ 1 * M) x * Bχ.indicator (fun _ ↦ (1 : ℝ)) x) =
            Bχ.indicator (fun _ ↦ M) by funext x; by_cases hx : x ∈ Bχ <;> simp [hx]]
        exact (integrableOn_const (hs := hBχ_comp.measure_lt_top.ne)).integrable_indicator
          hBχ_comp.isClosed.measurableSet)
      (hae_conv.mono fun u hu v ↦ by
        have hgh : 1 - Real.exp (- h u) = g u := by
          dsimp only [h]; rw [neg_neg, Real.exp_log (by linarith [hg_le u])]; ring
        have hreal : Tendsto (fun n ↦ 1 - Real.exp (- f n u)) atTop (𝓝 (g u)) := by
          simpa [hgh] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_exp.tendsto _).comp hu.neg)
        simpa using ((Complex.continuous_ofReal.tendsto _).comp hreal).mul_const (K_B u v))
  exact tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp hlhs_lim)
    (hrhs_lim.congr fun n ↦ (hlap (f n) (hf_nn n)).symm)

private lemma differentiable_integral_pgf_left
    {Q : ProbabilityMeasure (LocallyFiniteMeasure X)}
    (hsimple : (Q : Measure (LocallyFiniteMeasure X))
      {η | (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0)
    (hexp : ∀ B : Set X, Bornology.IsBounded B → MeasurableSet B → ∀ R : ℝ, 0 ≤ R →
      Integrable (fun η : LocallyFiniteMeasure X ↦ Real.exp (R * (η : Measure X).real B))
        (Q : Measure (LocallyFiniteMeasure X)))
    {g : X → ℝ} (hg_meas : Measurable g) {C : ℝ} (hC0 : 0 ≤ C) (hg_bdd : ∀ x, |g x| ≤ C)
    {B : Set X} (hB_bdd : Bornology.IsBounded B) (hB_meas : MeasurableSet B) (t : ℂ) :
    Differentiable ℂ (fun s : ℂ ↦
      ∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hB_bdd).toFinset,
          (1 - (s * ((max (g x) 0 : ℝ) : ℂ) + t * ((max (-g x) 0 : ℝ) : ℂ)))
      ∂(Q : Measure (LocallyFiniteMeasure X))) := by
  classical
  intro s₀
  let F (η : LocallyFiniteMeasure X) :=
    ((PointConfig.ofMeasure (η : Measure X)).finite_inter hB_bdd).toFinset
  let a (x : X) : ℂ := ((max (g x) 0 : ℝ) : ℂ); let b (x : X) : ℂ := ((max (-g x) 0 : ℝ) : ℂ)
  let Φ (s : ℂ) (η : LocallyFiniteMeasure X) : ℂ := ∏ x ∈ F η, (1 - (s * a x + t * b x))
  let Φ' (s : ℂ) (η : LocallyFiniteMeasure X) : ℂ :=
    ∑ x ∈ F η, (-a x) * ∏ y ∈ (F η).erase x, (1 - (s * a y + t * b y))
  have hderiv_pt (η : LocallyFiniteMeasure X) (s : ℂ) : HasDerivAt (fun w ↦ Φ w η) (Φ' s η) s :=
    (HasDerivAt.fun_finsetProd fun x _ ↦ by
      have hlin : HasDerivAt (fun w : ℂ ↦ w * a x + t * b x) (a x) s := by
        simpa using ((hasDerivAt_id s).mul_const (a x)).add_const (t * b x)
      simpa using (hasDerivAt_const s (1 : ℂ)).fun_sub hlin).congr_deriv
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  let R₀ : ℝ := (‖s₀‖ + 1 + ‖t‖) * C; have hR₀_nn : 0 ≤ R₀ := by positivity
  have ha_le (x : X) : ‖a x‖ ≤ C := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hg_bdd x)) hC0
  have hb_le (x : X) : ‖b x‖ ≤ C := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (hg_bdd x)) hC0
  have hfac (s : ℂ) (hs : s ∈ Metric.ball s₀ 1) (x : X) : ‖1 - (s * a x + t * b x)‖ ≤ 1 + R₀ := by
    have hs_n : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      linarith [norm_sub_norm_le s s₀]
    calc ‖(1 : ℂ) - (s * a x + t * b x)‖
        ≤ 1 + (‖s‖ * ‖a x‖ + ‖t‖ * ‖b x‖) :=
          (norm_sub_le _ _).trans (by
            rw [norm_one]; linarith [(norm_add_le (s * a x) (t * b x)).trans_eq
              (by rw [norm_mul, norm_mul])])
      _ ≤ 1 + ((‖s₀‖ + 1) * C + ‖t‖ * C) := by gcongr; exacts [ha_le x, hb_le x]
      _ = 1 + R₀ := by dsimp only [R₀]; ring
  have hcard_eq (η : LocallyFiniteMeasure X) (hint : (η : Measure X).IsIntegerValued)
      (hsimp : ∀ x : X, (η : Measure X) {x} ≤ 1) : ((F η).card : ℝ) = (η : Measure X).real B := by
    have hreal := PointConfig.toMeasure_real_apply (PointConfig.ofMeasure (η : Measure X)) hB_meas
    rw [PointConfig.toMeasure_ofMeasure hint hsimp] at hreal
    rw [hreal, Set.ncard_eq_toFinset_card _
      ((PointConfig.ofMeasure (η : Measure X)).finite_inter hB_bdd)]
  have hΦ'_meas : Measurable (Φ' s₀) := by
    refine measurable_of_tendsto_metrizable
      (fun n : ℕ ↦ ((measurable_pgf_complex_of_real hg_meas ⟨C, hg_bdd⟩ hB_bdd hB_meas
        (s₀ + ((n + 1 : ℕ) : ℂ)⁻¹) t).sub
        (measurable_pgf_complex_of_real hg_meas ⟨C, hg_bdd⟩ hB_bdd hB_meas s₀ t)).const_mul
        ((n + 1 : ℕ) : ℂ))
      (tendsto_pi_nhds.mpr fun η ↦ ?_)
    have ht : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).congr fun _ ↦ by simp [one_div])
        (Eventually.of_forall fun n ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    exact (((hderiv_pt η s₀).tendsto_slope_zero).comp ht).congr fun n ↦ by
      simp [smul_eq_mul, Φ, F, a, b]
  have hQ_simple : ∀ᵐ η : LocallyFiniteMeasure X ∂(Q : Measure (LocallyFiniteMeasure X)),
      (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1 := ae_iff.mpr hsimple
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s₀ 1)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s ↦
      (measurable_pgf_complex_of_real hg_meas ⟨C, hg_bdd⟩ hB_bdd hB_meas s t).aestronglyMeasurable)
    ((hexp B hB_bdd hB_meas R₀ hR₀_nn).mono'
      (measurable_pgf_complex_of_real hg_meas ⟨C, hg_bdd⟩ hB_bdd hB_meas s₀ t).aestronglyMeasurable
      (hQ_simple.mono fun η ⟨hint, hsimp⟩ ↦ by
        calc ‖Φ s₀ η‖ = ∏ x ∈ F η, ‖1 - (s₀ * a x + t * b x)‖ := norm_prod _ _
          _ ≤ (1 + R₀) ^ (F η).card := prod_le_pow_card_real (F η) _ (fun _ _ ↦ norm_nonneg _)
              fun x _ ↦ hfac s₀ (Metric.mem_ball_self zero_lt_one) x
          _ ≤ Real.exp (R₀ * (η : Measure X).real B) := by
              rw [← hcard_eq η hint hsimp, mul_comm, Real.exp_natCast_mul]
              exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp R₀]) _))
    hΦ'_meas.aestronglyMeasurable
    (hQ_simple.mono fun η ⟨hint, hsimp⟩ s hs ↦ by
      calc ‖Φ' s η‖
          ≤ ∑ x ∈ F η, ‖(-a x) * ∏ y ∈ (F η).erase x, (1 - (s * a y + t * b y))‖ := norm_sum_le _ _
        _ ≤ ((F η).card : ℝ) * (C * (1 + R₀) ^ (F η).card) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_le_sum fun x _ ↦ by
              rw [norm_mul, norm_neg, norm_prod]
              exact mul_le_mul (ha_le x)
                ((prod_le_pow_card_real ((F η).erase x) _ (fun _ _ ↦ norm_nonneg _)
                  fun y _ ↦ hfac s hs y).trans
                  (pow_le_pow_right₀ (by linarith) Finset.card_erase_le))
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hC0
        _ ≤ Real.exp ((F η).card : ℝ) * (C * (Real.exp R₀) ^ (F η).card) :=
            mul_le_mul (by linarith [Real.add_one_le_exp ((F η).card : ℝ)])
              (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp R₀]) _) hC0)
              (by positivity) (Real.exp_pos _).le
        _ = C * Real.exp ((1 + R₀) * (η : Measure X).real B) := by
            rw [← Real.exp_natCast_mul, hcard_eq η hint hsimp, mul_left_comm, ← Real.exp_add]
            congr 2; ring)
    ((hexp B hB_bdd hB_meas (1 + R₀) (by positivity)).const_mul C)
    (ae_of_all _ fun η s _ ↦ hderiv_pt η s)).2.differentiableAt

private lemma differentiable_fredholm_affine {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : X → X → ℂ} (hK : IsMercerContractionKernel μ K) {B : Set X} (hB_comp : IsCompact B)
    {f₁ f₂ : X → ℝ} (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
    (hf₁s : Function.support f₁ ⊆ B) (hf₂s : Function.support f₂ ⊆ B)
    {C : ℝ} (hC0 : 0 ≤ C) (hf₁0 : ∀ x, 0 ≤ f₁ x) (hf₂0 : ∀ x, 0 ≤ f₂ x)
    (hf₁l : ∀ x, f₁ x ≤ C) (hf₂l : ∀ x, f₂ x ≤ C) (w : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦
      measureFredholmDetC μ (fun u v ↦ (z * (f₁ u : ℂ) + w * (f₂ u : ℂ)) * K u v)) := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_norm_bound_mercer_on_compact hK hB_comp
  let K_B := restrictKernel μ K B
  have hEq (z : ℂ) : measureFredholmDetC μ (fun u v ↦ (z * (f₁ u : ℂ) + w * (f₂ u : ℂ)) * K u v) =
      measureFredholmDetC μ (fun u v ↦ (z * (f₁ u : ℂ) + w * (f₂ u : ℂ)) * K_B u v) :=
    measureFredholmDetC_eq_restrictKernel fun u hu ↦ by
      by_contra hnu
      simp [show f₁ u = 0 by by_contra h; exact hnu (hf₁s h),
        show f₂ u = 0 by by_contra h; exact hnu (hf₂s h)] at hu
  intro z₀
  refine (show DifferentiableOn ℂ _ (Metric.ball z₀ 1) by
    simp_rw [hEq]
    let c₀ : ℝ := (‖z₀‖ + 1 + ‖w‖) * C; have hc₀ : 0 ≤ c₀ := by positivity
    have hnf₁ (u : X) : ‖(f₁ u : ℂ)‖ ≤ C := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf₁0 u)]; exact hf₁l u
    have hnf₂ (u : X) : ‖(f₂ u : ℂ)‖ ≤ C := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf₂0 u)]; exact hf₂l u
    refine differentiableOn_measureFredholmDetC Metric.isOpen_ball
      (K' := fun _ u v ↦ (f₁ u : ℂ) * K_B u v)
      (w₁ := B.indicator (fun _ ↦ c₀ * M)) (w₂ := B.indicator (fun _ ↦ 1))
      (fun z _ ↦ ((((Complex.continuous_ofReal.measurable.comp hf₁m).const_mul z).add
        ((Complex.continuous_ofReal.measurable.comp hf₂m).const_mul w)).comp measurable_fst).mul
        (measurable_restrictKernel hK hB_comp))
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fun z hz u v ↦ norm_mul_restrictKernel_le hc₀ hM0 hM (U := B)
        (φ := fun u ↦ z * (f₁ u : ℂ) + w * (f₂ u : ℂ))
        (fun u _ ↦ by
          have hz_n : ‖z‖ ≤ ‖z₀‖ + 1 := by
            have : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
            linarith [norm_sub_norm_le z z₀]
          calc ‖z * (f₁ u : ℂ) + w * (f₂ u : ℂ)‖ ≤ ‖z‖ * ‖(f₁ u : ℂ)‖ + ‖w‖ * ‖(f₂ u : ℂ)‖ :=
                (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
            _ ≤ (‖z₀‖ + 1) * C + ‖w‖ * C := by gcongr; exacts [hnf₁ u, hnf₂ u]
            _ = c₀ := by dsimp only [c₀]; ring)
        (fun u hu ↦ by
          simp [show f₁ u = 0 by by_contra h; exact hu (hf₁s h),
            show f₂ u = 0 by by_contra h; exact hu (hf₂s h)]) u v)
      (fun _ _ u v ↦ norm_mul_restrictKernel_le hc₀ hM0 hM (U := B) (φ := fun u ↦ (f₁ u : ℂ))
        (fun u _ ↦ (hnf₁ u).trans (by dsimp only [c₀]; nlinarith [norm_nonneg z₀, norm_nonneg w]))
        (fun u hu ↦ by simp [show f₁ u = 0 by by_contra h; exact hu (hf₁s h)]) u v)
      (fun z _ u v ↦ (by
        simpa using ((hasDerivAt_id z).mul_const (f₁ u : ℂ)).add_const (w * (f₂ u : ℂ)) :
          HasDerivAt (fun z' : ℂ ↦ z' * (f₁ u : ℂ) + w * (f₂ u : ℂ)) (f₁ u : ℂ) z).mul_const
        (K_B u v))
      (by
        rw [show (fun x ↦ B.indicator (fun _ ↦ c₀ * M) x * B.indicator (fun _ ↦ (1 : ℝ)) x) =
            B.indicator (fun _ ↦ c₀ * M) by funext x; by_cases hx : x ∈ B <;> simp [hx]]
        exact (integrableOn_const (hs := hB_comp.measure_lt_top.ne)).integrable_indicator
          hB_comp.isClosed.measurableSet)).differentiableAt (Metric.ball_mem_nhds z₀ zero_lt_one)

end ProperHelpers

private lemma eq_of_differentiable_eqOn_Ioo {f₁ f₂ : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf₁ : Differentiable ℂ f₁) (hf₂ : Differentiable ℂ f₂)
    (heq : ∀ r ∈ Set.Ioo (0 : ℝ) δ, f₁ (r : ℂ) = f₂ (r : ℂ)) (z : ℂ) : f₁ z = f₂ z := by
  have hfreq : ∃ᶠ w in 𝓝[≠] ((δ / 2 : ℝ) : ℂ), f₁ w = f₂ w := by
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let s : ℝ := δ / 2 + min (r / 2) (δ / 4)
    have hmin_pos : 0 < min (r / 2) (δ / 4) := lt_min (by positivity) (by positivity)
    have hmin_le : min (r / 2) (δ / 4) ≤ δ / 4 := min_le_right _ _
    refine ⟨(s : ℂ), hr_sub ⟨?_, ?_⟩, heq s ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show s - δ / 2 = min (r / 2) (δ / 4) by dsimp [s]; ring,
        abs_of_pos hmin_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    · intro h; have hR := Complex.ofReal_injective h; dsimp only [s] at hR; linarith
  exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      hf₁).eqOn_of_preconnected_of_frequently_eq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf₂) isPreconnected_univ
    (Set.mem_univ _) hfreq (Set.mem_univ z)

/-- **PGF extension theorem**: if a probability law `Q` on `LocallyFiniteMeasure X` is a.s. simple
and integer-valued, has exponential moments on bounded measurable sets, and its Laplace functional
on nonnegative `C_c(X, ℝ)` matches `measureFredholmDetC μ ((1 - exp (-f)) · K)` for a Mercer
contraction kernel `K`, then for every bounded measurable `g : X → ℝ` with bounded support, the
probability generating functional `η ↦ ∏_{x ∈ η ∩ supp g} (1 - g x)` is `Q`-integrable and its
expectation equals `measureFredholmDetC μ (g · K)`. -/
theorem pgf_eq_measureFredholmDetC_of_laplace_compactlySupported
    {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {Q : ProbabilityMeasure (LocallyFiniteMeasure X)}
    {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : X → X → ℂ} (hK : IsMercerContractionKernel μ K)
    (hsimple : (Q : Measure (LocallyFiniteMeasure X))
      {η : LocallyFiniteMeasure X |
        (η : Measure X).IsIntegerValued ∧ ∀ x : X, (η : Measure X) {x} ≤ 1}ᶜ = 0)
    (hlap : ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
      ((∫ η : LocallyFiniteMeasure X, Real.exp (- ∫ x, f x ∂(η : Measure X))
        ∂(Q : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
        measureFredholmDetC μ (fun u v ↦ ((1 - Real.exp (- f u)) : ℂ) * K u v))
    (hexp : ∀ B : Set X, Bornology.IsBounded B → MeasurableSet B → ∀ R : ℝ, 0 ≤ R →
      Integrable (fun η : LocallyFiniteMeasure X ↦
        Real.exp (R * (η : Measure X).real B)) (Q : Measure (LocallyFiniteMeasure X))) :
    ∀ g : X → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      ∀ hbdd : Bornology.IsBounded (Function.support g),
      Integrable
        (fun η : LocallyFiniteMeasure X ↦
          ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x))
        (Q : Measure (LocallyFiniteMeasure X)) ∧
      ((∫ η : LocallyFiniteMeasure X,
          ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
        ∂(Q : Measure (LocallyFiniteMeasure X)) : ℝ) : ℂ) =
        measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v) := by
  classical
  intro g hg_meas ⟨C₀, hC₀⟩ hbdd
  let μQ : Measure (LocallyFiniteMeasure X) := Q
  let C : ℝ := max C₀ 0; have hC0 : 0 ≤ C := le_max_right _ _
  have hC (x : X) : |g x| ≤ C := (hC₀ x).trans (le_max_left _ _)
  let B : Set X := closure (Function.support g)
  have hB_comp : IsCompact B := hbdd.isCompact_closure
  have hB_bdd : Bornology.IsBounded B := hB_comp.isBounded
  have hB_meas : MeasurableSet B := hB_comp.isClosed.measurableSet
  refine ⟨(hexp B hB_bdd hB_meas C hC0).mono'
    (measurable_pgf_locallyFiniteMeasure hg_meas ⟨C, hC⟩ hbdd).aestronglyMeasurable
    ((ae_iff.mpr hsimple).mono fun η ⟨hint, hsimp⟩ ↦ by
      let ω := PointConfig.ofMeasure (η : Measure X); let F := (ω.finite_inter hbdd).toFinset
      have hF_le : (F.card : ℝ) ≤ (η : Measure X).real B := by
        have hreal := PointConfig.toMeasure_real_apply ω hB_meas
        rw [PointConfig.toMeasure_ofMeasure hint hsimp] at hreal; rw [hreal]
        have hnc := Set.ncard_le_ncard (Set.inter_subset_inter_right ω.pts subset_closure)
          (ω.finite_inter hB_bdd)
        rw [Set.ncard_eq_toFinset_card _ (ω.finite_inter hbdd)] at hnc; exact_mod_cast hnc
      rw [Real.norm_eq_abs, Finset.abs_prod]
      calc ∏ x ∈ F, |1 - g x|
          ≤ (1 + C) ^ F.card := prod_le_pow_card_real F _ (fun _ _ ↦ abs_nonneg _) fun x _ ↦
            (abs_sub _ _).trans (by rw [abs_one]; linarith [hC x])
        _ ≤ (Real.exp C) ^ F.card :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp C]) _
        _ = Real.exp (C * (F.card : ℝ)) := by rw [← Real.exp_natCast_mul, mul_comm]
        _ ≤ Real.exp (C * (η : Measure X).real B) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hF_le hC0)), ?_⟩
  let g₁ (x : X) : ℝ := max (g x) 0; let g₂ (x : X) : ℝ := max (-g x) 0
  have hg₁m : Measurable g₁ := hg_meas.max measurable_const
  have hg₂m : Measurable g₂ := hg_meas.neg.max measurable_const
  have hg₁l (x : X) : g₁ x ≤ C := max_le ((le_abs_self _).trans (hC x)) hC0
  have hg₂l (x : X) : g₂ x ≤ C := max_le ((neg_le_abs _).trans (hC x)) hC0
  have hg₁s : Function.support g₁ ⊆ B := fun u hu ↦ subset_closure fun h0 ↦ hu (by simp [g₁, h0])
  have hg₂s : Function.support g₂ ⊆ B := fun u hu ↦ subset_closure fun h0 ↦ hu (by simp [g₂, h0])
  let L (s t : ℂ) : ℂ := ∫ η : LocallyFiniteMeasure X,
    ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hB_bdd).toFinset,
      (1 - (s * (g₁ x : ℂ) + t * (g₂ x : ℂ))) ∂μQ
  let R (s t : ℂ) : ℂ :=
    measureFredholmDetC μ (fun u v ↦ (s * (g₁ u : ℂ) + t * (g₂ u : ℂ)) * K u v)
  have hL_left (t : ℂ) : Differentiable ℂ (fun s ↦ L s t) :=
    differentiable_integral_pgf_left hsimple hexp hg_meas hC0 hC hB_bdd hB_meas t
  have hL_right (s : ℂ) : Differentiable ℂ (fun t ↦ L s t) := by
    rw [show (fun t ↦ L s t) = fun t ↦ ∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hB_bdd).toFinset,
          (1 - (t * ((max ((-g) x) 0 : ℝ) : ℂ) + s * ((max (-((-g) x)) 0 : ℝ) : ℂ))) ∂μQ by
      funext t; dsimp only [L]; congr 1; funext η
      exact Finset.prod_congr rfl fun _ _ ↦ by simp [g₁, g₂, add_comm]]
    exact differentiable_integral_pgf_left hsimple hexp hg_meas.neg hC0
      (fun x ↦ by simpa using hC x) hB_bdd hB_meas s
  have hR_left (t : ℂ) : Differentiable ℂ (fun s ↦ R s t) :=
    differentiable_fredholm_affine hK hB_comp hg₁m hg₂m hg₁s hg₂s hC0
      (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) hg₁l hg₂l t
  have hR_right (s : ℂ) : Differentiable ℂ (fun t ↦ R s t) := by
    rw [show (fun t ↦ R s t) = fun t ↦
        measureFredholmDetC μ (fun u v ↦ (t * (g₂ u : ℂ) + s * (g₁ u : ℂ)) * K u v)
      by funext t; dsimp only [R]; congr 1; funext u v; ring]
    exact differentiable_fredholm_affine hK hB_comp hg₂m hg₁m hg₂s hg₁s hC0
      (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) hg₂l hg₁l s
  have hL_real (a b : ℝ) {f : X → ℝ} (hf : ∀ x, f x = a * g₁ x + b * g₂ x)
      (hfsupp : Function.support f ⊆ B) (hfbdd : Bornology.IsBounded (Function.support f)) :
      L (a : ℂ) (b : ℂ) = ((∫ η : LocallyFiniteMeasure X,
        ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hfbdd).toFinset, (1 - f x)
        ∂μQ : ℝ) : ℂ) := by
    rw [complex_ofReal_integral]; dsimp only [L]; congr 1; funext η
    have hfC (x : X) : (a : ℂ) * (g₁ x : ℂ) + (b : ℂ) * (g₂ x : ℂ) = (f x : ℂ) := by
      rw [hf x]; push_cast; rfl
    simp_rw [hfC, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_prod]; congr 1
    refine (Finset.prod_subset (fun x hx ↦ ?_) fun x hx hnx ↦ ?_).symm
    · rw [Set.Finite.mem_toFinset] at hx ⊢; exact ⟨hx.1, hfsupp hx.2⟩
    · rw [Set.Finite.mem_toFinset] at hx hnx
      simp [show f x = 0 by by_contra hne; exact hnx ⟨hx.1, hne⟩]
  let δ : ℝ := 1 / (4 * (C + 1)); have hδ_pos : 0 < δ := by positivity
  have hLR_small (a : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) δ) (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) δ) :
      L (a : ℂ) (b : ℂ) = R (a : ℂ) (b : ℂ) := by
    let g_ab (x : X) : ℝ := a * g₁ x + b * g₂ x
    have hgab_supp : Function.support g_ab ⊆ Function.support g := fun x hx hg0 ↦
      hx (by simp [g_ab, g₁, g₂, hg0])
    have hgab_bdd := hbdd.subset hgab_supp
    have hgab_le (x : X) : g_ab x ≤ 1 / 2 := by
      have h1 := mul_le_mul ha.2.le (hg₁l x) (le_max_right _ _) hδ_pos.le
      have h2 := mul_le_mul hb.2.le (hg₂l x) (le_max_right _ _) hδ_pos.le
      have h3 : 2 * (δ * C) ≤ 1 / 2 := by
        dsimp only [δ]; have hpos : (0 : ℝ) < 4 * (C + 1) := by positivity
        rw [show 2 * (1 / (4 * (C + 1)) * C) = (2 * C) / (4 * (C + 1)) by ring,
          div_le_div_iff₀ hpos (by norm_num)]; linarith
      linarith
    rw [hL_real a b (fun _ ↦ rfl) (hgab_supp.trans subset_closure) hgab_bdd,
      pgf_eq_measureFredholmDetC_of_Icc_half hK hsimple hlap (g := g_ab)
        ((hg₁m.const_mul a).add (hg₂m.const_mul b))
        (fun x ↦ add_nonneg (mul_nonneg ha.1.le (le_max_right _ _))
          (mul_nonneg hb.1.le (le_max_right _ _))) hgab_le hgab_bdd]
    dsimp only [R]; congr 1; funext u v; simp [g_ab]
  have hLR_1_neg1 : L 1 (-1) = R 1 (-1) :=
    eq_of_differentiable_eqOn_Ioo hδ_pos (hL_left (-1)) (hR_left (-1))
      (fun a ha ↦ eq_of_differentiable_eqOn_Ioo hδ_pos
        (hL_right (a : ℂ)) (hR_right (a : ℂ)) (hLR_small a ha) (-1)) 1
  have hg_real (x : X) : g x = 1 * g₁ x + (-1) * g₂ x := by
    dsimp only [g₁, g₂]; rcases le_total (g x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hL1 : L 1 (-1) = ((∫ η : LocallyFiniteMeasure X,
      ∏ x ∈ ((PointConfig.ofMeasure (η : Measure X)).finite_inter hbdd).toFinset, (1 - g x)
      ∂μQ : ℝ) : ℂ) := by simpa using hL_real 1 (-1) hg_real subset_closure hbdd
  have hR1 : R 1 (-1) = measureFredholmDetC μ (fun u v ↦ (g u : ℂ) * K u v) := by
    dsimp only [R]; congr 1; funext u v
    rw [show (1 : ℂ) * (g₁ u : ℂ) + (-1 : ℂ) * (g₂ u : ℂ) = (g u : ℂ) by
      rw [hg_real u]; push_cast; rfl]
  rw [← hL1, ← hR1, hLR_1_neg1]

end PaperLib.ProbabilityTheory
