module

public import PaperLib.Dynamics.IteratedFunctionSystem.DimensionBounds.InhomogeneousUpper
public import PaperLib.Dynamics.IteratedFunctionSystem.RandomIteration
public import PaperLib.MeasureTheory.Geometric.MeasureDimension

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Similarity-Dimension Lower Bounds, Exact Coincidence, and Schief's Theorem

This module proves Frostman lower bounds, four-way exact dimension coincidence
$\mathcal{H}^s(K) > 0$ and $\dim_{\mathrm{H}}(K) = \dim_{\mathrm{P}}(K) =
\overline{\dim}_{\mathrm{B}}(K) = s$ at $s = \mathrm{similarityDim}(r)$, and Schief's theorem in
arbitrary finite-dimensional real inner product spaces:
1. **Metric and Doubling Coincidence**:
   - `Dynamics.dimensions_eq_similarityDim_of_satisfiesSSC` under `Dynamics.SatisfiesSSC` in any
     metric space.
   - `Dynamics.dimensions_eq_similarityDim_of_isDoubling_of_satisfiesMetricSOSC` under
     `Metric.IsDoubling` and `Dynamics.SatisfiesMetricSOSC` with surjective contracting
     similarities (and `Dynamics.dimensions_eq_similarityDim_of_isDoubling_of_satisfiesOSC` under
     `Dynamics.SatisfiesOSC`).
2. **Finite-Dimensional Inner Product Spaces and Schief's Theorem**:
   - `Dynamics.IsContractingSimilarity.exists_linearIsometryEquiv`, `.surjective`,
     `.volume_image_inner`, and `.volume_wordMap_image_inner`.
   - `Dynamics.satisfiesMetricSOSC_of_satisfiesOSC_inner`: Schief's theorem showing
     `Dynamics.SatisfiesOSC` implies `Dynamics.SatisfiesMetricSOSC` on every finite-dimensional
     real inner product space.
   - `Dynamics.dimensions_eq_similarityDim_of_satisfiesOSC_inner`: the Hutchinson–Moran dimension
     theorem under `Dynamics.SatisfiesOSC` in finite-dimensional real inner product spaces.

## Main declarations

- `Dynamics.exists_compact_codingMap_of_lipschitz`,
  `Dynamics.measurable_compact_codingMap_of_lipschitz`,
  `Dynamics.bernoulliSymMeasure_eq_sum_map_seqPrepend`,
  `Dynamics.bernoulliSymMeasure_eq_sum_stoppingWords`
- `Dynamics.dimensions_eq_similarityDim_of_satisfiesSSC`
- `Dynamics.dimensions_eq_similarityDim_of_isDoubling_of_satisfiesMetricSOSC`
- `Dynamics.dimensions_eq_similarityDim_of_isDoubling_of_satisfiesOSC`
- `Dynamics.IsContractingSimilarity.exists_linearIsometryEquiv`
- `Dynamics.IsContractingSimilarity.surjective`
- `Dynamics.IsContractingSimilarity.volume_image_inner`
- `Dynamics.IsContractingSimilarity.volume_wordMap_image_inner`
- `Dynamics.satisfiesMetricSOSC_of_satisfiesOSC_inner`
- `Dynamics.dimensions_eq_similarityDim_of_satisfiesOSC_inner`

## References

* Manuj Verma, Amit Priyadarshi, Saurabh Verma, *Vector-valued fractal functions: Fractal
  dimension and Fractional calculus*, arXiv:2205.00892 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Dynamics

section SimilarityLowerBoundsAndCoincidence

variable {ι X : Type*}

lemma exists_compact_codingMap_of_lipschitz [MetricSpace X] [Finite ι] [Nonempty ι]
    {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {w : ι → X → X}
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i))
    {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_eq : (⋃ i : ι, w i '' K) = K) :
    ∃ π : (ℕ → ι) → X, Set.range π = K ∧
      (∀ (i : ι) (ω : ℕ → ι), π (seqPrepend i ω) = w i (π ω)) ∧
      (∀ v : Word ι, ∀ ω : ℕ → ι, π (seqAppendWord v ω) = wordMap w v (π ω)) ∧
      (let _ : TopologicalSpace ι := ⊥; Continuous π) := by
  cases nonempty_fintype ι
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  have hρ0 : 0 ≤ ρ := (hr0 (Classical.arbitrary ι)).trans (Finset.le_sup' r (Finset.mem_univ _))
  have hρ1 : ρ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hr1 i
  have himg : ∀ i : ι, w i '' K ⊆ K := fun i ↦
    (subset_iUnion (fun j ↦ w j '' K) i).trans hK_eq.subset
  have hdiam_cell : ∀ v : Word ι, Metric.diam (wordMap w v '' K) ≤ ρ ^ v.length * Metric.diam K :=
    fun v ↦ (diam_wordMap_image_le hr0 hlip hK_comp.isBounded v).trans
      (mul_le_mul_of_nonneg_right (wordProd_le_pow_sup hr0 v) Metric.diam_nonneg)
  have hex_pt : ∀ ω : ℕ → ι, ∃! y : X, ∀ n : ℕ, y ∈ wordMap w (seqRestrict ω n) '' K := by
    intro ω
    have hcomp_n : ∀ n : ℕ, IsCompact (wordMap w (seqRestrict ω n) '' K) := fun n ↦
      hK_comp.image (continuous_wordMap (fun i ↦ (hlip i).continuous) _)
    have hanti : Antitone (fun n : ℕ ↦ wordMap w (seqRestrict ω n) '' K) := by
      refine antitone_nat_of_succ_le fun n ↦ ?_
      rw [seqRestrict_succ_append, wordMap_append, image_comp]
      exact image_mono (himg (ω n))
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ wordMap w (seqRestrict ω n) '' K) (fun n ↦ hanti (Nat.le_succ n))
      (fun n ↦ hK_ne.image _) (hcomp_n 0) (fun n ↦ (hcomp_n n).isClosed)
    have hy_mem : ∀ n, y ∈ wordMap w (seqRestrict ω n) '' K := mem_iInter.mp hy
    refine ⟨y, hy_mem, fun z hz ↦ dist_le_zero.mp (ge_of_tendsto'
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (Metric.diam K))
      fun n ↦ (Metric.dist_le_diam_of_mem (hcomp_n n).isBounded (hz n) (hy_mem n)).trans
        (by simpa [length_seqRestrict] using hdiam_cell (seqRestrict ω n)))⟩
  let π : (ℕ → ι) → X := fun ω ↦ (hex_pt ω).choose
  have hπ_mem : ∀ ω n, π ω ∈ wordMap w (seqRestrict ω n) '' K := fun ω n ↦
    (hex_pt ω).choose_spec.1 n
  have hπ_eq : ∀ ω y, (∀ n, y ∈ wordMap w (seqRestrict ω n) '' K) → y = π ω := fun ω y hy ↦
    (hex_pt ω).choose_spec.2 y hy
  have hπ_K : ∀ ω, π ω ∈ K := fun ω ↦ by simpa using hπ_mem ω 0
  have hπ_prep : ∀ i ω, π (seqPrepend i ω) = w i (π ω) := fun i ω ↦ by
    symm; refine hπ_eq (seqPrepend i ω) (w i (π ω)) fun n ↦ ?_
    cases n with
    | zero => simpa using himg i (mem_image_of_mem _ (hπ_K ω))
    | succ m =>
      rw [seqRestrict_seqPrepend_succ, wordMap_cons, image_comp]
      exact mem_image_of_mem _ (hπ_mem ω m)
  have hπ_app : ∀ v ω, π (seqAppendWord v ω) = wordMap w v (π ω) := fun v ω ↦ by
    induction v with
    | nil => rfl
    | cons i t ih => rw [seqAppendWord_cons, hπ_prep, ih]; rfl
  have hπ_range : Set.range π = K := by
    apply Subset.antisymm (range_subset_iff.mpr hπ_K)
    intro x hx
    have hstep : ∀ z : {z : X // z ∈ K}, ∃ p : ι × {z : X // z ∈ K}, z.val = w p.1 p.2.val :=
      fun z ↦ by
        have hzK : z.val ∈ ⋃ i : ι, w i '' K := hK_eq.symm ▸ z.property
        obtain ⟨i, y, hyK, hyz⟩ := mem_iUnion.mp hzK
        exact ⟨(i, ⟨y, hyK⟩), hyz.symm⟩
    choose nxt hnxt using hstep
    let z : ℕ → {z : X // z ∈ K} := fun n ↦ (fun q ↦ (nxt q).2)^[n] ⟨x, hx⟩
    let ω : ℕ → ι := fun n ↦ (nxt (z n)).1
    have hz_step : ∀ n : ℕ, (z n).val = w (ω n) (z (n + 1)).val := fun n ↦ by
      simpa [z, ω, Function.iterate_succ_apply'] using hnxt (z n)
    have hrep : ∀ n : ℕ, x = wordMap w (seqRestrict ω n) (z n).val := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton,
          ← hz_step n, ih]
    refine ⟨ω, (hπ_eq ω x fun n ↦ ⟨(z n).val, (z n).property, (hrep n).symm⟩).symm⟩
  have hπ_cont : Continuous π := by
    refine continuous_iff_continuousAt.mpr fun ω ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
    have htend_diam : Tendsto (fun n : ℕ ↦ ρ ^ n * Metric.diam K) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (Metric.diam K)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_diam.eventually (gt_mem_nhds hε))
    have hcyl_open : IsOpen (PiNat.wordCylinder (seqRestrict ω N)) := by
      rw [show PiNat.wordCylinder (seqRestrict ω N) =
          ⋂ k : Fin (seqRestrict ω N).length,
            (fun y : ℕ → ι ↦ y k) ⁻¹' {(seqRestrict ω N)[k]} by
        ext y; simp [PiNat.mem_wordCylinder_iff, Fin.forall_iff]]
      exact isOpen_iInter_of_finite fun k ↦ (isOpen_discrete _).preimage (continuous_apply k.val)
    have hω_mem : ω ∈ PiNat.wordCylinder (seqRestrict ω N) := PiNat.mem_wordCylinder_iff.mpr
      fun k hk ↦ (seqRestrict_getElem (by simpa [length_seqRestrict] using hk)).symm
    refine Filter.mem_of_superset (hcyl_open.mem_nhds hω_mem) fun τ hτ ↦ ?_
    have hτ_eq : seqRestrict τ N = seqRestrict ω N := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      rw [seqRestrict_getElem (by simpa using hk₁), seqRestrict_getElem (by simpa using hk₂)]
      exact (PiNat.mem_wordCylinder_iff.mp hτ k (by simpa [length_seqRestrict] using hk₁)).trans
        (seqRestrict_getElem (by simpa using hk₂))
    have hcomp_N : IsCompact (wordMap w (seqRestrict ω N) '' K) :=
      hK_comp.image (continuous_wordMap (fun i ↦ (hlip i).continuous) _)
    have hdist := Metric.dist_le_diam_of_mem hcomp_N.isBounded
      (hτ_eq ▸ hπ_mem τ N) (hπ_mem ω N)
    have hdiam := hdiam_cell (seqRestrict ω N)
    rw [length_seqRestrict] at hdiam; exact (hdist.trans hdiam).trans_lt (hN N le_rfl)
  exact ⟨π, hπ_range, hπ_prep, hπ_app, hπ_cont⟩

private lemma exists_compact_codingMap [MetricSpace X] [Finite ι] [Nonempty ι]
    {r : ι → ℝ} {w : ι → X → X} (hsim : ∀ i, IsContractingSimilarity (r i) (w i))
    {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_eq : (⋃ i : ι, w i '' K) = K) :
    ∃ π : (ℕ → ι) → X, Set.range π = K ∧
      (∀ (i : ι) (ω : ℕ → ι), π (seqPrepend i ω) = w i (π ω)) ∧
      (∀ v : Word ι, ∀ ω : ℕ → ι, π (seqAppendWord v ω) = wordMap w v (π ω)) ∧
      (let _ : TopologicalSpace ι := ⊥; Continuous π) :=
  exists_compact_codingMap_of_lipschitz (fun i ↦ (hsim i).pos.le) (fun i ↦ (hsim i).lt_one)
    (fun i ↦ (hsim i).lipschitzWith) hK_comp hK_ne hK_eq

lemma measurable_compact_codingMap_of_lipschitz [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Finite ι] [Nonempty ι] {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    {w : ι → X → X} (hlip : ∀ i, LipschitzWith (Real.toNNReal (r i)) (w i))
    {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (π : (ℕ → ι) → X)
    (hπ_app : ∀ v : Word ι, ∀ ω : ℕ → ι, π (seqAppendWord v ω) = wordMap w v (π ω))
    (hπ_K : ∀ ω, π ω ∈ K) :
    let _ : MeasurableSpace ι := ⊤
    Measurable π := by
  classical
  cases nonempty_fintype ι
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  obtain ⟨x₀, hx₀K⟩ := hK_ne
  let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  have hρ0 : 0 ≤ ρ := (hr0 (Classical.arbitrary ι)).trans (Finset.le_sup' r (Finset.mem_univ _))
  have hρ1 : ρ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hr1 i
  have hlim : ∀ ω : ℕ → ι,
      Tendsto (fun n : ℕ ↦ wordMap w (seqRestrict ω n) x₀) atTop (𝓝 (π ω)) := by
    intro ω
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (Metric.diam K))
    have hcon := hπ_app (seqRestrict ω n) (seqShift^[n] ω)
    rw [seqAppendWord_seqRestrict_seqShift] at hcon
    rw [hcon]
    have hdist_wm := (lipschitzWith_wordMap_wordProd hr0 hlip (seqRestrict ω n)).dist_le_mul x₀
      (π (seqShift^[n] ω))
    rw [Real.coe_toNNReal _ (wordProd_nonneg hr0 _)] at hdist_wm
    refine hdist_wm.trans (mul_le_mul ((wordProd_le_pow_sup hr0 _).trans_eq
      (by rw [length_seqRestrict])) ?_ dist_nonneg (pow_nonneg hρ0 n))
    exact Metric.dist_le_diam_of_mem hK_comp.isBounded hx₀K (hπ_K _)
  refine measurable_of_tendsto_metrizable (fun n ↦ ?_) (tendsto_pi_nhds.mpr hlim)
  let π_n : (ℕ → ι) → (Fin n → ι) := fun ω k ↦ ω k
  let g : (Fin n → ι) → X := fun f ↦ wordMap w (List.ofFn f) x₀
  have hcomp : (fun ω : ℕ → ι ↦ wordMap w (seqRestrict ω n) x₀) = g ∘ π_n := by
    ext ω; dsimp [g, π_n]
    congr 1
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    rw [seqRestrict_getElem (by simpa using hk₁), List.getElem_ofFn]
  rw [hcomp]
  have hg : Measurable g := measurable_of_finite g
  have hπn : Measurable π_n := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val
  exact hg.comp hπn

private lemma measurable_compact_codingMap [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Finite ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i)) {K : Set X} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (π : (ℕ → ι) → X)
    (hπ_app : ∀ v : Word ι, ∀ ω : ℕ → ι, π (seqAppendWord v ω) = wordMap w v (π ω))
    (hπ_K : ∀ ω, π ω ∈ K) :
    let _ : MeasurableSpace ι := ⊤
    Measurable π :=
  measurable_compact_codingMap_of_lipschitz (fun i ↦ (hsim i).pos.le) (fun i ↦ (hsim i).lt_one)
    (fun i ↦ (hsim i).lipschitzWith) hK_comp hK_ne π hπ_app hπ_K

lemma bernoulliSymMeasure_eq_sum_map_seqPrepend [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    let _ : MeasurableSpace ι := ⊤
    bernoulliSymMeasure p =
      ∑ i : ι, ENNReal.ofReal (p i) • (bernoulliSymMeasure p).map (seqPrepend i) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let μ₀ : Measure ι := ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  have _ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [finset_sum_measure_apply]; simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]⟩
  let P : Measure (ℕ → ι) := bernoulliSymMeasure p
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (bernoulliSymMeasure p)
    rw [bernoulliSymMeasure_def]; infer_instance
  have hprod : (μ₀.prod P).map (fun q : ι × (ℕ → ι) ↦ seqCons q.1 q.2) = P :=
    infinitePi_const_prod_map_seqCons μ₀
  ext A hA
  rw [show P A = ((μ₀.prod P).map (fun q : ι × (ℕ → ι) ↦ seqCons q.1 q.2)) A from
      congrArg (fun (m : Measure (ℕ → ι)) ↦ m A) hprod.symm,
    Measure.map_apply measurable_seqCons hA,
    Measure.prod_apply (measurable_seqCons hA), finset_sum_measure_apply]
  have hμ₀_sum : μ₀ = Measure.sum (fun i : ι ↦ ENNReal.ofReal (p i) • Measure.dirac i) := by
    rw [Measure.sum_fintype]
  have hlint : ∫⁻ i : ι, P (Prod.mk i ⁻¹' ((fun q : ι × (ℕ → ι) ↦ seqCons q.1 q.2) ⁻¹' A)) ∂μ₀ =
      ∑ i : ι, ENNReal.ofReal (p i) * P (seqPrepend i ⁻¹' A) := by
    rw [hμ₀_sum, lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    congr 2
  rw [hlint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => simp only [seqPrepend_zero]; exact measurable_const
    | succ k => simp only [seqPrepend_succ]; exact measurable_pi_apply k) hA]

lemma bernoulliSymMeasure_eq_sum_stoppingWords [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    let _ : MeasurableSpace ι := ⊤
    bernoulliSymMeasure p =
      ∑ v ∈ stoppingWords r u, ENNReal.ofReal (wordProd p v) •
        (bernoulliSymMeasure p).map (seqAppendWord v) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let P : Measure (ℕ → ι) := bernoulliSymMeasure p
  have h1 := bernoulliSymMeasure_eq_sum_map_seqPrepend hp0 hp1
  let F : Word ι → Measure (ℕ → ι) := fun v ↦
    ENNReal.ofReal (wordProd p v) • P.map (seqAppendWord v)
  have hstep : ∀ v : Word ι, ∑ i : ι, F (v ++ [i]) = F v := fun v ↦ by
    ext A hA
    have hv : Measurable (seqAppendWord v : (ℕ → ι) → ℕ → ι) := measurable_seqAppendWord v
    rw [finset_sum_measure_apply, show F v A =
        ENNReal.ofReal (wordProd p v) *
          (∑ i : ι, ENNReal.ofReal (p i) • P.map (seqPrepend i)) (seqAppendWord v ⁻¹' A) by
        dsimp [F]; rw [smul_apply, smul_eq_mul, Measure.map_apply hv hA, ← h1],
      finset_sum_measure_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) :=
      measurable_pi_iff.mpr fun n ↦ by
        cases n with
        | zero => simp only [seqPrepend_zero]; exact measurable_const
        | succ k => simp only [seqPrepend_succ]; exact measurable_pi_apply k
    have hvi : Measurable (seqAppendWord (v ++ [i]) : (ℕ → ι) → ℕ → ι) := measurable_seqAppendWord _
    dsimp [F]
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply hvi hA,
      Measure.map_apply hi (hv hA), wordProd_append, wordProd_singleton,
      ENNReal.ofReal_mul (wordProd_nonneg hp0 v), mul_assoc,
      show (seqAppendWord (v ++ [i]) ⁻¹' A : Set (ℕ → ι)) =
          seqPrepend i ⁻¹' (seqAppendWord v ⁻¹' A) by
        ext ω; simp [seqAppendWord_append]]
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (bernoulliSymMeasure p)
    rw [bernoulliSymMeasure_def]
    have : IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) := ⟨by
      rw [finset_sum_measure_apply]
      simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]⟩
    infer_instance
  have hF_ne_top : ∀ v (A : Set (ℕ → ι)), F v A ≠ ⊤ := fun v A ↦ by
    dsimp [F]; rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P.map (seqAppendWord v)) A)
  ext A hA
  have htel := sum_stoppingPrefixes_telescoping hr0 hr1 hu fun v ↦ (F v A).toReal
  have hzero : ∀ v : Word ι, ∑ i : ι, (F (v ++ [i]) A).toReal - (F v A).toReal = 0 := fun v ↦ by
    rw [← ENNReal.toReal_sum (fun i _ ↦ hF_ne_top (v ++ [i]) A)]
    have hsum_eq : (∑ i : ι, F (v ++ [i]) A) = F v A := by
      have := congrArg (fun (m : Measure (ℕ → ι)) ↦ m A) (hstep v)
      simpa only [finset_sum_measure_apply] using this
    rw [hsum_eq, sub_self]
  simp_rw [hzero, Finset.sum_const_zero] at htel
  have hto_eq : (∑ w ∈ stoppingWords r u, F w A).toReal = (F [] A).toReal := by
    rw [ENNReal.toReal_sum (fun w _ ↦ hF_ne_top w A)]; linarith
  have hsum_ne_top : ∑ w ∈ stoppingWords r u, F w A ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun w _ ↦ (hF_ne_top w A).lt_top).ne
  have hmeas_eq := (ENNReal.toReal_eq_toReal_iff' hsum_ne_top (hF_ne_top [] A)).mp hto_eq
  have hF_nil : F [] A = P A := by
    have hnil : seqAppendWord ([] : Word ι) = id := funext seqAppendWord_nil
    dsimp [F]; rw [hnil, Measure.map_id]; simp
  rw [← hF_nil, ← hmeas_eq, finset_sum_measure_apply]

private lemma exists_natural_measure_and_cells_of_lipschitz [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] [Nonempty ι] {c C : ι → ℝ} (hc0 : ∀ i, 0 < c i)
    (hcC : ∀ i, c i ≤ C i) (hC1 : ∀ i, C i < 1) {w : ι → X → X}
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (C i)) (w i))
    {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_eq : (⋃ i : ι, w i '' K) = K) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      ∀ {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 →
        μ = ∑ v ∈ stoppingWords c u,
          ENNReal.ofReal ((wordProd c v) ^ (similarityDim c)) • μ.map (wordMap w v) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have hC0 : ∀ i, 0 ≤ C i := fun i ↦ (hc0 i).le.trans (hcC i)
  have hc1 : ∀ i, c i < 1 := fun i ↦ (hcC i).trans_lt (hC1 i)
  obtain ⟨π, hπ_range, _, hπ_app, _⟩ :=
    exists_compact_codingMap_of_lipschitz hC0 hC1 hlip hK_comp hK_ne hK_eq
  have hπ_K : ∀ ω, π ω ∈ K := fun ω ↦ hπ_range ▸ mem_range_self ω
  have hπ_meas : Measurable π :=
    measurable_compact_codingMap_of_lipschitz hC0 hC1 hlip hK_comp hK_ne π hπ_app hπ_K
  let s := similarityDim c
  let p : ι → ℝ := fun i ↦ (c i) ^ s
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ Real.rpow_nonneg (hc0 i).le s
  have hp1 : ∑ i, p i = 1 := sum_rpow_similarityDim_eq_one hc0 hc1
  let P : Measure (ℕ → ι) := bernoulliSymMeasure p
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (bernoulliSymMeasure p)
    rw [bernoulliSymMeasure_def]
    have : IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) := ⟨by
      rw [finset_sum_measure_apply]
      simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]⟩
    infer_instance
  let μ : Measure X := P.map π
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hπ_meas.aemeasurable).mpr inferInstance
  have hμ_compl : μ Kᶜ = 0 := by
    rw [Measure.map_apply hπ_meas hK_comp.isClosed.measurableSet.compl, ← hπ_range,
      show π ⁻¹' (Set.range π)ᶜ = ∅ by ext ω; simp, measure_empty]
  refine ⟨μ, hμ_prob, hμ_compl, fun {u} hu ↦ ?_⟩
  have hP_sw := bernoulliSymMeasure_eq_sum_stoppingWords hc0 hc1 hp0 hp1 hu
  have hp_word : ∀ v : Word ι, wordProd p v = (wordProd c v) ^ s := fun v ↦
    (wordProd_rpow (fun i ↦ (hc0 i).le) s v).symm
  ext A hA
  rw [show μ A = P (π ⁻¹' A) from Measure.map_apply hπ_meas hA,
    show P (π ⁻¹' A) = (∑ v ∈ stoppingWords c u, ENNReal.ofReal (wordProd p v) •
      P.map (seqAppendWord v)) (π ⁻¹' A) from congrArg (fun (m : Measure (ℕ → ι)) ↦ m _) hP_sw,
    finset_sum_measure_apply, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hwv : Measurable (wordMap w v) :=
    (continuous_wordMap (fun i ↦ (hlip i).continuous) v).measurable
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hp_word v,
    Measure.map_apply (measurable_seqAppendWord v) (hπ_meas hA),
    Measure.map_apply hwv hA, show μ (wordMap w v ⁻¹' A) = P (π ⁻¹' (wordMap w v ⁻¹' A)) from
      Measure.map_apply hπ_meas (hwv hA)]
  congr 2; ext ω; simp [hπ_app v ω]

private lemma exists_natural_measure_and_cells [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i))
    {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hK_eq : (⋃ i : ι, w i '' K) = K) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Kᶜ = 0 ∧
      ∀ {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 →
        μ = ∑ v ∈ stoppingWords r u,
          ENNReal.ofReal ((wordProd r v) ^ (similarityDim r)) • μ.map (wordMap w v) :=
  exists_natural_measure_and_cells_of_lipschitz (fun i ↦ (hsim i).pos) (fun _ ↦ le_rfl)
    (fun i ↦ (hsim i).lt_one) (fun i ↦ (hsim i).lipschitzWith) hK_comp hK_ne hK_eq

private lemma isFrostmanMeasure_of_closedBall_bound [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {s : ℝ} (hs0 : 0 ≤ s) {C₀ : ℝ≥0∞}
    (hC₀_top : C₀ ≠ ⊤) (hC₀_ge1 : 1 ≤ C₀) {r₀ : ℝ≥0} (hr₀_pos : 0 < r₀)
    (hball : ∀ (x : X) {t : ℝ}, 0 < t → t ≤ (r₀ : ℝ) →
      μ (Metric.closedBall x t) ≤ C₀ * ENNReal.ofReal (t ^ s)) :
    IsFrostmanMeasure μ s C₀ r₀ := by
  refine isFrostmanMeasure_of_closedBall_le hr₀_pos hC₀_top fun x ρ hρ ↦ ?_
  rcases eq_or_lt_of_le (NNReal.coe_nonneg ρ) with hρ0 | hρ_pos
  · have hρ_zero : ρ = 0 := NNReal.coe_injective hρ0.symm
    subst hρ_zero
    rcases eq_or_lt_of_le hs0 with hs_eq0 | hs_pos
    · rw [← hs_eq0, ENNReal.coe_zero, ENNReal.rpow_zero, mul_one]
      exact (prob_le_one (μ := μ) (s := Metric.closedBall x (0 : ℝ))).trans hC₀_ge1
    · have hle_n : ∀ n : ℕ, μ (Metric.closedBall x (0 : ℝ)) ≤
          C₀ * ENNReal.ofReal (((r₀ : ℝ) / ((n : ℝ) + 1)) ^ s) := fun n ↦
        (measure_mono (Metric.closedBall_subset_closedBall (by positivity))).trans
          (hball x (by positivity) (div_le_self (NNReal.coe_nonneg r₀) (by linarith)))
      have htend : Tendsto (fun n : ℕ ↦ C₀ * ENNReal.ofReal (((r₀ : ℝ) / ((n : ℝ) + 1)) ^ s))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ (r₀ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (r₀ : ℝ))).mul
            tendsto_one_div_add_atTop_nhds_zero_nat
        have hpow : Tendsto (fun n : ℕ ↦ ((r₀ : ℝ) / ((n : ℝ) + 1)) ^ s) atTop (𝓝 0) := by
          simpa [Real.zero_rpow hs_pos.ne'] using h0.rpow tendsto_const_nhds (Or.inr hs_pos)
        simpa using ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto 0 |>.comp hpow)
          (Or.inr hC₀_top)
      have h0 : μ (Metric.closedBall x (0 : ℝ)) = 0 :=
        le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle_n)) zero_le
      rw [NNReal.coe_zero, h0]; exact zero_le
  · rw [← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_pos (NNReal.coe_pos.mpr hρ_pos)]
    exact hball x (NNReal.coe_pos.mpr hρ_pos) hρ

private lemma dimensions_eq_similarityDim_of_ball_bound [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i)) {K : Set X}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_eq : (⋃ i : ι, w i '' K) = K)
    (C₀ : ℝ≥0∞) (hC₀_top : C₀ ≠ ⊤) (hC₀_ge1 : 1 ≤ C₀) {r₀ : ℝ≥0} (hr₀_pos : 0 < r₀)
    (hball : ∀ (μ : Measure X), IsProbabilityMeasure μ → μ Kᶜ = 0 →
      (∀ {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 →
        μ = ∑ v ∈ stoppingWords r u,
          ENNReal.ofReal ((wordProd r v) ^ (similarityDim r)) • μ.map (wordMap w v)) →
      ∀ (x : X) {t : ℝ}, 0 < t → t ≤ (r₀ : ℝ) →
        μ (Metric.closedBall x t) ≤ C₀ * ENNReal.ofReal (t ^ similarityDim r)) :
    μH[similarityDim r] K ≠ 0 ∧
      dimH K = ENNReal.ofReal (similarityDim r) ∧
      Metric.packingDim K = ENNReal.ofReal (similarityDim r) ∧
      Metric.upperBoxDim K = ENNReal.ofReal (similarityDim r) := by
  let s := similarityDim r
  have hs0 : 0 ≤ s := similarityDim_nonneg r
  have hr0 : ∀ i, 0 < r i := fun i ↦ (hsim i).pos
  have hr1 : ∀ i, r i < 1 := fun i ↦ (hsim i).lt_one
  have hup_box : Metric.upperBoxDim K ≤ ENNReal.ofReal s :=
    upperBoxDim_le_similarityDim_of_subset_iUnion_image hr0 hr1 (fun i ↦ (hsim i).lipschitzWith)
      hK_comp.isBounded hK_eq.symm.subset
  have hup_pack : Metric.packingDim K ≤ ENNReal.ofReal s :=
    (Metric.packingDim_le_upperBoxDim K).trans hup_box
  have hup_H : dimH K ≤ ENNReal.ofReal s :=
    (Metric.dimH_le_upperBoxDim K).trans hup_box
  obtain ⟨μ, hμ_prob, hμ_compl, hμ_sw⟩ := exists_natural_measure_and_cells hsim hK_comp hK_ne hK_eq
  have hfrost : IsFrostmanMeasure μ s C₀ r₀ :=
    isFrostmanMeasure_of_closedBall_bound hs0 hC₀_top hC₀_ge1 hr₀_pos
      (hball μ hμ_prob hμ_compl hμ_sw)
  have hμK_ne : μ K ≠ 0 := by
    have hcomp_add := measure_add_measure_compl hK_comp.isClosed.measurableSet (μ := μ)
    rw [hμ_compl, add_zero, measure_univ] at hcomp_add
    rw [hcomp_add]; exact one_ne_zero
  have hH_ne : μH[s] K ≠ 0 := hfrost.hausdorffMeasure_ne_zero hμK_ne
  have hlo_H : ENNReal.ofReal s ≤ dimH K := hfrost.ofReal_le_dimH hμK_ne
  have hlo_pack : ENNReal.ofReal s ≤ Metric.packingDim K :=
    hlo_H.trans (Metric.dimH_le_packingDim K)
  have hlo_box : ENNReal.ofReal s ≤ Metric.upperBoxDim K :=
    hlo_H.trans (Metric.dimH_le_upperBoxDim K)
  exact ⟨hH_ne, le_antisymm hup_H hlo_H, le_antisymm hup_pack hlo_pack,
    le_antisymm hup_box hlo_box⟩

private lemma measure_closedBall_le_sum_filter_stoppingWords_of_lipschitz [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] {c : ι → ℝ} {w : ι → X → X}
    (hcont : ∀ i, Continuous (w i)) {K : Set X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ_compl : μ Kᶜ = 0)
    (hμ_sw : ∀ {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 →
      μ = ∑ v ∈ stoppingWords c u,
        ENNReal.ofReal ((wordProd c v) ^ (similarityDim c)) • μ.map (wordMap w v))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (x : X) (t : ℝ) :
    μ (Metric.closedBall x t) ≤
      let _ := Classical.propDecidable
      ∑ v ∈ (stoppingWords c u).filter
        (fun v ↦ (wordMap w v '' K ∩ Metric.closedBall x t).Nonempty),
        ENNReal.ofReal ((wordProd c v) ^ (similarityDim c)) := by
  classical
  let s := similarityDim c
  let F := (stoppingWords c u).filter
    fun v ↦ (wordMap w v '' K ∩ Metric.closedBall x t).Nonempty
  have hμ_eval : μ (Metric.closedBall x t) =
      ∑ v ∈ stoppingWords c u, ENNReal.ofReal ((wordProd c v) ^ s) *
        μ (wordMap w v ⁻¹' Metric.closedBall x t) := by
    have hcon := congrArg (fun (m : Measure X) ↦ m (Metric.closedBall x t)) (hμ_sw hu)
    rw [finset_sum_measure_apply] at hcon
    refine hcon.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
    have hwv : Measurable (wordMap w v) := (continuous_wordMap hcont v).measurable
    rw [smul_apply, smul_eq_mul, Measure.map_apply hwv measurableSet_closedBall]
  have hzero_out : ∀ v ∈ stoppingWords c u, v ∉ F →
      μ (wordMap w v ⁻¹' Metric.closedBall x t) = 0 := fun v hv hvF ↦
    measure_mono_null (fun y hy ↦ by
      by_contra hyK; exact hvF (Finset.mem_filter.mpr ⟨hv, wordMap w v y,
        mem_image_of_mem _ (notMem_compl_iff.mp hyK), hy⟩)) hμ_compl
  rw [hμ_eval, ← Finset.sum_filter_add_sum_filter_not (stoppingWords c u)
    (fun v ↦ (wordMap w v '' K ∩ Metric.closedBall x t).Nonempty)]
  have hrest : ∑ v ∈ (stoppingWords c u).filter (fun v ↦
      ¬ (wordMap w v '' K ∩ Metric.closedBall x t).Nonempty),
      ENNReal.ofReal ((wordProd c v) ^ s) * μ (wordMap w v ⁻¹' Metric.closedBall x t) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      have hv' := Finset.mem_filter.mp hv
      rw [hzero_out v hv'.1 (fun h ↦ hv'.2 (Finset.mem_filter.mp h).2), mul_zero]
  rw [hrest, add_zero]
  exact Finset.sum_le_sum fun v _ ↦ mul_le_of_le_one_right zero_le prob_le_one

private lemma measure_closedBall_le_sum_filter_stoppingWords [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] {r : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i)) {K : Set X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ_compl : μ Kᶜ = 0)
    (hμ_sw : ∀ {u : ℝ}, u ∈ Ioc (0 : ℝ) 1 →
      μ = ∑ v ∈ stoppingWords r u,
        ENNReal.ofReal ((wordProd r v) ^ (similarityDim r)) • μ.map (wordMap w v))
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (x : X) (t : ℝ) :
    μ (Metric.closedBall x t) ≤
      let _ := Classical.propDecidable
      ∑ v ∈ (stoppingWords r u).filter
        (fun v ↦ (wordMap w v '' K ∩ Metric.closedBall x t).Nonempty),
        ENNReal.ofReal ((wordProd r v) ^ (similarityDim r)) :=
  measure_closedBall_le_sum_filter_stoppingWords_of_lipschitz (fun i ↦ (hsim i).continuous)
    hμ_compl hμ_sw hu x t

/-- **Frostman dimension lower bound under Strong Separation Condition (SSC)** for general
bi-Lipschitz contractions: if each branch $w_i$ satisfies
$c_i\,\mathrm{dist}(x, y) \le \mathrm{dist}(w_i(x), w_i(y)) \le C_i\,\mathrm{dist}(x, y)$ with
$0 < c_i \le C_i < 1$ and `Dynamics.SatisfiesSSC w K`, then $\mathcal{H}^s(K) > 0$ and
$\mathrm{similarityDim}(c) \le \dim_{\mathrm{H}}(K)$ where $s = \mathrm{similarityDim}(c)$. -/
theorem dimH_ge_of_antilipschitz_of_satisfiesSSC [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] [Nonempty ι] {c C : ι → ℝ} (hc0 : ∀ i, 0 < c i)
    (hcC : ∀ i, c i ≤ C i) (hC1 : ∀ i, C i < 1) {w : ι → X → X}
    (hlip : ∀ i, LipschitzWith (Real.toNNReal (C i)) (w i))
    (hanti : ∀ i (x y : X), c i * dist x y ≤ dist (w i x) (w i y))
    {K : Set X} (hssc : SatisfiesSSC w K) :
    μH[similarityDim c] K ≠ 0 ∧ ENNReal.ofReal (similarityDim c) ≤ dimH K := by
  classical
  have hK_comp : IsCompact K := hssc.isCompact
  have hK_ne : K.Nonempty := hssc.nonempty
  have hK_eq : (⋃ i : ι, w i '' K) = K := hssc.iUnion_image_eq
  let s := similarityDim c
  have hs0 : 0 ≤ s := similarityDim_nonneg c
  have hc1 : ∀ i, c i < 1 := fun i ↦ (hcC i).trans_lt (hC1 i)
  have himg_sub : ∀ v : Word ι, wordMap w v '' K ⊆ K := fun v ↦ by
    induction v with
    | nil => simp
    | cons i t ih =>
      rw [wordMap_cons, image_comp]
      exact (image_mono ih).trans ((subset_iUnion (fun j ↦ w j '' K) i).trans hK_eq.subset)
  let S : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  by_cases hS : S.Nonempty
  · have hpair : ∀ p : ι × ι, p.1 ≠ p.2 → ∃ d : ℝ, 0 < d ∧
        ∀ a ∈ w p.1 '' K, ∀ b ∈ w p.2 '' K, d ≤ dist a b := fun p hp ↦ by
      obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ :=
        ((hK_comp.image (hlip p.1).continuous).prod
          (hK_comp.image (hlip p.2).continuous)).exists_isMinOn
          ((hK_ne.image _).prod (hK_ne.image _)) continuous_dist.continuousOn
      exact ⟨dist a₀ b₀, dist_pos.mpr fun h ↦
        Set.disjoint_left.mp (hssc.pairwise_disjoint hp) ha₀ (h ▸ hb₀),
        fun a ha b hb ↦ hmin (show (a, b) ∈ _ from ⟨ha, hb⟩)⟩
    choose d hd_pos hd_le using fun p : {p : ι × ι // p ∈ S} ↦
      hpair p.val (Finset.mem_filter.mp p.property).2
    let c_sep : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) d
    have hc_sep_pos : 0 < c_sep := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hd_pos p
    have hc_sep_le : ∀ {i j : ι}, i ≠ j → ∀ a ∈ w i '' K, ∀ b ∈ w j '' K, c_sep ≤ dist a b :=
      fun {i j} hij a ha b hb ↦ (Finset.inf'_le d (Finset.mem_attach S ⟨(i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)).trans (hd_le _ a ha b hb)
    have hcell_sep : ∀ {v₁ v₂ : Word ι}, ¬ v₁ <+: v₂ → ¬ v₂ <+: v₁ →
        ∀ a ∈ wordMap w v₁ '' K, ∀ b ∈ wordMap w v₂ '' K,
          min (wordProd c v₁.dropLast) (wordProd c v₂.dropLast) * c_sep ≤ dist a b := by
      intro v₁ v₂ hp12 hp21 a ha b hb
      induction v₁ generalizing v₂ a b with
      | nil => exact (hp12 List.nil_prefix).elim
      | cons i₁ t₁ ih =>
        cases v₂ with
        | nil => exact (hp21 List.nil_prefix).elim
        | cons i₂ t₂ =>
          by_cases hi : i₁ = i₂
          · subst hi
            have ht12 : ¬ t₁ <+: t₂ := fun h ↦ hp12 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
            have ht21 : ¬ t₂ <+: t₁ := fun h ↦ hp21 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
            rcases ha with ⟨x₁, hx₁, rfl⟩; rcases hb with ⟨x₂, hx₂, rfl⟩
            rw [wordMap_cons, Function.comp_apply, wordMap_cons, Function.comp_apply]
            have hih := ih ht12 ht21 _ (mem_image_of_mem _ hx₁) _ (mem_image_of_mem _ hx₂)
            have hmin_le : min (wordProd c (i₁ :: t₁).dropLast) (wordProd c (i₁ :: t₂).dropLast) ≤
                c i₁ * min (wordProd c t₁.dropLast) (wordProd c t₂.dropLast) := by
              cases t₁ with
              | nil => exact (ht12 List.nil_prefix).elim
              | cons j₁ s₁ =>
                cases t₂ with
                | nil => exact (ht21 List.nil_prefix).elim
                | cons j₂ s₂ =>
                  simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), wordProd_cons]
                  rw [← mul_min_of_nonneg _ _ (hc0 i₁).le]
            calc min (wordProd c (i₁ :: t₁).dropLast) (wordProd c (i₁ :: t₂).dropLast) * c_sep
                ≤ (c i₁ * min (wordProd c t₁.dropLast) (wordProd c t₂.dropLast)) * c_sep :=
                    mul_le_mul_of_nonneg_right hmin_le hc_sep_pos.le
              _ = c i₁ * (min (wordProd c t₁.dropLast) (wordProd c t₂.dropLast) * c_sep) :=
                    mul_assoc _ _ _
              _ ≤ c i₁ * dist (wordMap w t₁ x₁) (wordMap w t₂ x₂) :=
                    mul_le_mul_of_nonneg_left hih (hc0 i₁).le
              _ ≤ dist (w i₁ (wordMap w t₁ x₁)) (w i₁ (wordMap w t₂ x₂)) :=
                    hanti i₁ _ _
          · rcases ha with ⟨x₁, hx₁, rfl⟩; rcases hb with ⟨x₂, hx₂, rfl⟩
            have ha' := mem_image_of_mem (w i₁) (himg_sub t₁ (mem_image_of_mem _ hx₁))
            have hb' := mem_image_of_mem (w i₂) (himg_sub t₂ (mem_image_of_mem _ hx₂))
            have hmin1 : min (wordProd c (i₁ :: t₁).dropLast)
                (wordProd c (i₂ :: t₂).dropLast) ≤ 1 :=
              (min_le_left _ _).trans (by
                simpa using wordProd_take_le (fun i ↦ (hc0 i).le) (fun i ↦ (hc1 i).le) _ 0)
            calc min (wordProd c (i₁ :: t₁).dropLast) (wordProd c (i₂ :: t₂).dropLast) * c_sep
                ≤ 1 * c_sep := mul_le_mul_of_nonneg_right hmin1 hc_sep_pos.le
              _ = c_sep := one_mul c_sep
              _ ≤ dist (wordMap w (i₁ :: t₁) x₁) (wordMap w (i₂ :: t₂) x₂) := by
                  simpa [wordMap_cons] using hc_sep_le hi _ ha' _ hb'
    obtain ⟨μ, hμ_prob, hμ_compl, hμ_sw⟩ :=
      exists_natural_measure_and_cells_of_lipschitz hc0 hcC hC1 hlip hK_comp hK_ne hK_eq
    let r₀ : ℝ≥0 := Real.toNNReal (min 1 (c_sep / 4))
    have hr₀_coe : (r₀ : ℝ) = min 1 (c_sep / 4) :=
      Real.coe_toNNReal _ (le_min zero_le_one (by positivity))
    have hr₀_pos : 0 < r₀ := Real.toNNReal_pos.mpr (lt_min zero_lt_one (by positivity))
    let C₀ : ℝ≥0∞ := max 1 (ENNReal.ofReal ((c_sep / 2) ^ (-s)))
    have hfrost : IsFrostmanMeasure μ s C₀ r₀ := by
      refine isFrostmanMeasure_of_closedBall_bound hs0
        (max_lt ENNReal.one_lt_top ENNReal.ofReal_lt_top).ne (le_max_left _ _) hr₀_pos
        fun x {t} ht_pos ht_le ↦ ?_
      have ht_c : t ≤ c_sep / 4 := ht_le.trans (hr₀_coe ▸ min_le_right _ _)
      let u : ℝ := 2 * t / c_sep
      have hu_pos : 0 < u := div_pos (mul_pos zero_lt_two ht_pos) hc_sep_pos
      have hu_lt1 : u < 1 := (div_lt_one hc_sep_pos).mpr (by linarith)
      have hu_ioc : u ∈ Ioc (0 : ℝ) 1 := ⟨hu_pos, hu_lt1.le⟩
      let F := (stoppingWords c u).filter
        fun v ↦ (wordMap w v '' K ∩ Metric.closedBall x t).Nonempty
      have hF_sub : F.card ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ by
        by_contra hne
        obtain ⟨hv₁_sw, y₁, hy₁K, hy₁B⟩ := Finset.mem_filter.mp hv₁
        obtain ⟨hv₂_sw, y₂, hy₂K, hy₂B⟩ := Finset.mem_filter.mp hv₂
        have hp12 : ¬ v₁ <+: v₂ := fun h ↦
          hne (stoppingWords_prefixFree hc0 hc1 hu_ioc hv₁_sw hv₂_sw h)
        have hp21 : ¬ v₂ <+: v₁ := fun h ↦
          hne (stoppingWords_prefixFree hc0 hc1 hu_ioc hv₂_sw hv₁_sw h).symm
        have hdrop1 := ((mem_stoppingWords_iff hc0 hc1 ⟨hu_pos, hu_lt1⟩ v₁).mp hv₁_sw).2.2
        have hdrop2 := ((mem_stoppingWords_iff hc0 hc1 ⟨hu_pos, hu_lt1⟩ v₂).mp hv₂_sw).2.2
        have hsep := hcell_sep hp12 hp21 y₁ hy₁K y₂ hy₂K
        have huc : u * c_sep = 2 * t := div_mul_cancel₀ _ hc_sep_pos.ne'
        have hmin_gt : 2 * t < min (wordProd c v₁.dropLast) (wordProd c v₂.dropLast) * c_sep :=
          huc ▸ mul_lt_mul_of_pos_right (lt_min hdrop1 hdrop2) hc_sep_pos
        rw [Metric.mem_closedBall] at hy₁B hy₂B
        have htri : dist y₁ y₂ ≤ dist y₁ x + dist x y₂ := dist_triangle _ _ _
        rw [dist_comm x y₂] at htri; linarith
      have hterm_le : ∀ v ∈ F, ENNReal.ofReal ((wordProd c v) ^ s) ≤ C₀ * ENNReal.ofReal (t ^ s) :=
        fun v hv ↦ by
          have hprod_le :=
            (wordProd_stoppingWords_bounds hc0 hc1 hu_ioc (Finset.mem_filter.mp hv).1).2
          have hu_s : u ^ s = (c_sep / 2) ^ (-s) * t ^ s := by
            have huc : u = (c_sep / 2)⁻¹ * t := by dsimp [u]; field_simp
            rw [huc, Real.mul_rpow (inv_nonneg.mpr (by positivity)) ht_pos.le,
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
          refine le_trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
            (wordProd_nonneg (fun i ↦ (hc0 i).le) v) hprod_le hs0)) ?_
          rw [hu_s, ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
      calc μ (Metric.closedBall x t) ≤ ∑ v ∈ F, ENNReal.ofReal ((wordProd c v) ^ s) := by
            simpa only [F] using
              measure_closedBall_le_sum_filter_stoppingWords_of_lipschitz
                (fun i ↦ (hlip i).continuous) hμ_compl hμ_sw hu_ioc x t
        _ ≤ ∑ _ ∈ F, C₀ * ENNReal.ofReal (t ^ s) := Finset.sum_le_sum hterm_le
        _ = (F.card : ℝ≥0∞) * (C₀ * ENNReal.ofReal (t ^ s)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (C₀ * ENNReal.ofReal (t ^ s)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hF_sub) zero_le
        _ = C₀ * ENNReal.ofReal (t ^ s) := one_mul _
    have hμK_ne : μ K ≠ 0 := by
      have hcomp_add := measure_add_measure_compl hK_comp.isClosed.measurableSet (μ := μ)
      rw [hμ_compl, add_zero, measure_univ] at hcomp_add
      rw [hcomp_add]; exact one_ne_zero
    exact ⟨hfrost.hausdorffMeasure_ne_zero hμK_ne, hfrost.ofReal_le_dimH hμK_ne⟩
  · have hcard1 : Fintype.card ι = 1 := by
      refine le_antisymm ?_ Fintype.card_pos
      by_contra! hgt
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hgt
      exact hS ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard1
    have hs_eq0 : similarityDim c = 0 := by
      refine (eq_similarityDim_of_sum_rpow_eq_one hc0 hc1 le_rfl ?_).symm
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (hi₀ i) hi)
        (fun h ↦ absurd (Finset.mem_univ i₀) h), Real.rpow_zero]
    rw [hs_eq0, ENNReal.ofReal_zero]
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have hH_ne : μH[(0 : ℝ)] K ≠ 0 := by
      have h1 : (1 : ℝ≥0∞) ≤ μH[(0 : ℝ)] K := by
        simpa [Measure.hausdorffMeasure_zero_singleton] using
          measure_mono (μ := μH[(0 : ℝ)]) (singleton_subset_iff.mpr hx₀)
      exact (zero_lt_one.trans_le h1).ne'
    exact ⟨hH_ne, zero_le⟩

/-- **Exact dimension coincidence under Strong Separation Condition (SSC)** on an arbitrary metric
space $X$: if $w$ consists of contracting similarities satisfying `Dynamics.SatisfiesSSC w K`, then
$\mathcal{H}^s(K) > 0$ and $\dim_{\mathrm{H}}(K) = \dim_{\mathrm{P}}(K) =
\overline{\dim}_{\mathrm{B}}(K) = s$ at $s = \mathrm{similarityDim}(r)$. -/
theorem dimensions_eq_similarityDim_of_satisfiesSSC [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i)) {K : Set X} (hssc : SatisfiesSSC w K) :
    μH[similarityDim r] K ≠ 0 ∧
      dimH K = ENNReal.ofReal (similarityDim r) ∧
      Metric.packingDim K = ENNReal.ofReal (similarityDim r) ∧
      Metric.upperBoxDim K = ENNReal.ofReal (similarityDim r) := by
  obtain ⟨hH_ne, hlo_H⟩ := dimH_ge_of_antilipschitz_of_satisfiesSSC (fun i ↦ (hsim i).pos)
    (fun _ ↦ le_rfl) (fun i ↦ (hsim i).lt_one) (fun i ↦ (hsim i).lipschitzWith)
    (fun i x y ↦ ((hsim i).dist_eq x y).ge) hssc
  have hup_box : Metric.upperBoxDim K ≤ ENNReal.ofReal (similarityDim r) :=
    upperBoxDim_le_similarityDim_of_subset_iUnion_image (fun i ↦ (hsim i).pos)
      (fun i ↦ (hsim i).lt_one) (fun i ↦ (hsim i).lipschitzWith)
      hssc.isCompact.isBounded hssc.iUnion_image_eq.symm.subset
  have hup_pack : Metric.packingDim K ≤ ENNReal.ofReal (similarityDim r) :=
    (Metric.packingDim_le_upperBoxDim K).trans hup_box
  have hup_H : dimH K ≤ ENNReal.ofReal (similarityDim r) :=
    (Metric.dimH_le_upperBoxDim K).trans hup_box
  exact ⟨hH_ne, le_antisymm hup_H hlo_H,
    le_antisymm hup_pack (hlo_H.trans (Metric.dimH_le_packingDim K)),
    le_antisymm hup_box (hlo_H.trans (Metric.dimH_le_upperBoxDim K))⟩

private lemma osc_ball_multiplicity_bound [MetricSpace X] [Metric.IsDoubling X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i))
    (hsurj : ∀ i, Function.Surjective (w i))
    {K U : Set X} (hK_bdd : Bornology.IsBounded K) (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hU_ne : U.Nonempty)
    (hU_sub : ∀ i : ι, w i '' U ⊆ U)
    (hU_disj : Pairwise fun i j ↦ Disjoint (w i '' U) (w j '' U))
    (r_ball : ℝ) (hr_ball : 0 < r_ball) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (x : X) {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 →
      let _ := Classical.propDecidable
      ((stoppingWords r t).filter
        fun v ↦ (wordMap w v '' K ∩ Metric.closedBall x (r_ball * t)).Nonempty).card ≤ M := by
  classical
  have hr0 : ∀ i, 0 < r i := fun i ↦ (hsim i).pos
  have hr1 : ∀ i, r i < 1 := fun i ↦ (hsim i).lt_one
  have hinj : ∀ i : ι, Function.Injective (w i) := fun i x y hxy ↦
    dist_eq_zero.mp ((mul_eq_zero.mp (by rw [← (hsim i).dist_eq, hxy, dist_self])).resolve_left
      (hr0 i).ne')
  have hsurj_wm : ∀ v : Word ι, Function.Surjective (wordMap w v) := fun v ↦ by
    induction v with
    | nil => exact Function.surjective_id
    | cons i t ih => rw [wordMap_cons]; exact (hsurj i).comp ih
  have hdist_wm : ∀ v : Word ι, ∀ x y : X,
      dist (wordMap w v x) (wordMap w v y) = wordProd r v * dist x y := fun v x y ↦ by
    induction v with
    | nil => simp
    | cons i t ih =>
      simp only [wordMap_cons, Function.comp_apply, (hsim i).dist_eq, ih, wordProd_cons, mul_assoc]
  obtain ⟨y₀, hy₀U⟩ := hU_ne
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀U
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
  let D : ℝ := Metric.diam (K ∪ U)
  have hKU_bdd : Bornology.IsBounded (K ∪ U) := hK_bdd.union hU_bdd
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  obtain ⟨N, hN⟩ := Metric.isDoubling_iff.mp ‹Metric.IsDoubling X›
  have hN_ge1 : 1 ≤ N := by
    have ⟨s', hs'_card, hs'_cov⟩ := hN y₀ zero_lt_one
    by_contra! hN0
    have hN_zero : N = 0 := by omega
    rw [hN_zero, Nat.le_zero, Finset.card_eq_zero] at hs'_card
    have := hs'_cov (Metric.mem_closedBall_self zero_le_one)
    simp [hs'_card] at this
  have hrad_pos : 0 < rmin * η / 2 := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (div_pos hrad_pos (by linarith : 0 < 2 * (D + r_ball))) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N ^ k, one_le_pow₀ hN_ge1, fun x {t} hu_ioc ↦ ?_⟩
  let F := (stoppingWords r t).filter
    fun v ↦ (wordMap w v '' K ∩ Metric.closedBall x (r_ball * t)).Nonempty
  let center : Word ι → X := fun v ↦ wordMap w v y₀
  have hdisj_balls : ∀ {v₁ v₂ : Word ι}, v₁ ∈ stoppingWords r t → v₂ ∈ stoppingWords r t →
      v₁ ≠ v₂ → Disjoint (Metric.ball (center v₁) (rmin * η * t))
        (Metric.ball (center v₂) (rmin * η * t)) := fun {v₁ v₂} hv₁ hv₂ hne ↦ by
    have hp12 : ¬ v₁ <+: v₂ := fun h ↦ hne (stoppingWords_prefixFree hr0 hr1 hu_ioc hv₁ hv₂ h)
    have hp21 : ¬ v₂ <+: v₁ := fun h ↦ hne (stoppingWords_prefixFree hr0 hr1 hu_ioc hv₂ hv₁ h).symm
    have hdisj_U := disjoint_wordMap_image_of_prefixFree hinj hU_sub hU_disj hp12 hp21
    have hsub_ball : ∀ {v : Word ι}, v ∈ stoppingWords r t →
        Metric.ball (center v) (rmin * η * t) ⊆ wordMap w v '' U := fun {v} hv y hy ↦ by
      obtain ⟨z, rfl⟩ := hsurj_wm v y
      refine ⟨z, hη_ball ?_, rfl⟩
      rw [Metric.mem_ball] at hy ⊢
      rw [show center v = wordMap w v y₀ from rfl, hdist_wm] at hy
      have hlt_prod := (wordProd_stoppingWords_bounds hr0 hr1 hu_ioc hv).1
      have hlt1 : wordProd r v * dist z y₀ < wordProd r v * η := by
        calc wordProd r v * dist z y₀ < rmin * η * t := hy
          _ = (rmin * t) * η := by ring
          _ ≤ wordProd r v * η := mul_le_mul_of_nonneg_right hlt_prod.le hη_pos.le
      exact lt_of_mul_lt_mul_left hlt1 (wordProd_pos hr0 v).le
    exact hdisj_U.mono (hsub_ball hv₁) (hsub_ball hv₂)
  have hinj_c : Set.InjOn center (F : Set (Word ι)) := fun v₁ hv₁ v₂ hv₂ heq ↦ by
    by_contra hne
    have hdis := hdisj_balls (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 hne
    rw [heq] at hdis
    have hrad0 : 0 < rmin * η * t := mul_pos (mul_pos hrmin0 hη_pos) hu_ioc.1
    exact (Set.disjoint_left.mp hdis) (Metric.mem_ball_self hrad0) (Metric.mem_ball_self hrad0)
  let Cset : Set X := center '' (F : Set (Word ι))
  have hC_sub : Cset ⊆ Metric.closedBall x ((D + r_ball) * t) := by
    rintro _ ⟨v, hvF, rfl⟩
    obtain ⟨hv_sw, y, ⟨a, haK, rfl⟩, hyB⟩ := Finset.mem_filter.mp hvF
    have hdiam := diam_wordMap_image_le (fun i ↦ (hr0 i).le)
      (fun i ↦ (hsim i).lipschitzWith) hKU_bdd v
    have hbd_img : Bornology.IsBounded (wordMap w v '' (K ∪ U)) :=
      (lipschitzWith_wordMap_wordProd (fun i ↦ (hr0 i).le)
        (fun i ↦ (hsim i).lipschitzWith) v).isBounded_image hKU_bdd
    have hprod_le : wordProd r v ≤ t := (wordProd_stoppingWords_bounds hr0 hr1 hu_ioc hv_sw).2
    rw [Metric.mem_closedBall] at hyB ⊢
    calc dist (center v) x ≤ dist (center v) (wordMap w v a) + dist (wordMap w v a) x :=
          dist_triangle _ _ _
      _ ≤ Metric.diam (wordMap w v '' (K ∪ U)) + r_ball * t :=
          add_le_add (Metric.dist_le_diam_of_mem hbd_img
            (mem_image_of_mem _ (Or.inr hy₀U)) (mem_image_of_mem _ (Or.inl haK))) hyB
      _ ≤ wordProd r v * D + r_ball * t := add_le_add hdiam le_rfl
      _ ≤ t * D + r_ball * t := add_le_add (mul_le_mul_of_nonneg_right hprod_le hD_nn) le_rfl
      _ = (D + r_ball) * t := by ring
  let δ_nn : ℝ≥0 := Real.toNNReal (rmin * η * t / 2)
  have hδ_coe : (δ_nn : ℝ) = rmin * η * t / 2 :=
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg (mul_nonneg hrmin0.le hη_pos.le) hu_ioc.1.le)
      zero_le_two)
  have hC_sep : Metric.IsSeparated (δ_nn : ℝ≥0∞) Cset := by
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ hne
    have hv_ne : v₁ ≠ v₂ := fun h ↦ hne (congrArg center h)
    have hdis := hdisj_balls (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 hv_ne
    have hrad0 : 0 < rmin * η * t := mul_pos (mul_pos hrmin0 hη_pos) hu_ioc.1
    have hdist_ge : rmin * η * t ≤ dist (center v₁) (center v₂) := by
      by_contra! hlt
      exact (Set.disjoint_left.mp hdis) (Metric.mem_ball_self hrad0)
        (Metric.mem_ball.mpr (by simpa [dist_comm] using hlt))
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, hδ_coe]
    have hprod_eta_pos : 0 < rmin * η * t := mul_pos (mul_pos hrmin0 hη_pos) hu_ioc.1
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le hprod_eta_pos hdist_ge)).mpr
      (by linarith)
  let R_nn : ℝ≥0 := Real.toNNReal ((D + r_ball) * t)
  have hR_coe : (R_nn : ℝ) = (D + r_ball) * t :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) hu_ioc.1.le)
  have hR_pos : 0 < R_nn := Real.toNNReal_pos.mpr (mul_pos (by linarith) hu_ioc.1)
  have h2R_le : 2 * (R_nn / 2 ^ k) ≤ δ_nn := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow,
      NNReal.coe_ofNat, hR_coe, hδ_coe]
    have hk_pow : (1 / 2 : ℝ) ^ k < rmin * η / 2 / (2 * (D + r_ball)) := hk
    have h12 : (1 / 2 : ℝ) ^ k = (2 ^ k : ℝ)⁻¹ := by rw [one_div, inv_pow]
    rw [h12] at hk_pow
    have hmul := (lt_div_iff₀ (by linarith : 0 < 2 * (D + r_ball))).mp hk_pow
    calc 2 * ((D + r_ball) * t / 2 ^ k) = ((2 ^ k : ℝ)⁻¹ * (2 * (D + r_ball))) * t := by ring
      _ ≤ (rmin * η / 2) * t := mul_le_mul_of_nonneg_right hmul.le hu_ioc.1.le
      _ = rmin * η * t / 2 := by ring
  have hC_sep' : Metric.IsSeparated (((2 * (R_nn / 2 ^ k) : ℝ≥0)) : ℝ≥0∞) Cset :=
    fun a ha b hb hne ↦ (ENNReal.coe_le_coe.mpr h2R_le).trans_lt (hC_sep ha hb hne)
  have hpack_le : (F.card : ℕ∞) ≤ N ^ k := by
    have hcard_eq : Cset.encard = (F.card : ℕ∞) := by
      rw [hinj_c.encard_image, Set.encard_coe_eq_coe_finsetCard]
    calc (F.card : ℕ∞) = Cset.encard := hcard_eq.symm
      _ ≤ Metric.packingNumber (2 * (R_nn / 2 ^ k)) (Metric.closedBall x R_nn) :=
          hC_sep'.encard_le_packingNumber (by simpa [hR_coe] using hC_sub)
      _ ≤ Metric.externalCoveringNumber (R_nn / 2 ^ k) (Metric.closedBall x R_nn) :=
          Metric.packingNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ N ^ k := hN.externalCoveringNumber_closedBall_div_two_pow_le k x hR_pos
  exact_mod_cast hpack_le

/-- **Exact dimension coincidence in doubling metric spaces under OSC**: on any doubling metric
space $X$ (`Metric.IsDoubling X`), if $w$ is a finite family of surjective contracting similarities
satisfying `Dynamics.SatisfiesOSC w` on a nonempty compact self-similar set $K = \bigcup_i w_i(K)$,
then $\mathcal{H}^s(K) > 0$ and $\dim_{\mathrm{H}}(K) = \dim_{\mathrm{P}}(K) =
\overline{\dim}_{\mathrm{B}}(K) = s$ at $s = \mathrm{similarityDim}(r)$. -/
theorem dimensions_eq_similarityDim_of_isDoubling_of_satisfiesOSC
    [MetricSpace X] [Metric.IsDoubling X] [MeasurableSpace X] [BorelSpace X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i))
    (hsurj : ∀ i, Function.Surjective (w i))
    {K : Set X} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_eq : (⋃ i : ι, w i '' K) = K)
    (hosc : SatisfiesOSC w) :
    μH[similarityDim r] K ≠ 0 ∧
      dimH K = ENNReal.ofReal (similarityDim r) ∧
      Metric.packingDim K = ENNReal.ofReal (similarityDim r) ∧
      Metric.upperBoxDim K = ENNReal.ofReal (similarityDim r) := by
  classical
  obtain ⟨U, hU_open, hU_bdd, hU_ne, hU_sub, hU_disj⟩ := hosc
  let s := similarityDim r
  have hs0 : 0 ≤ s := similarityDim_nonneg r
  have hr0 : ∀ i, 0 < r i := fun i ↦ (hsim i).pos
  obtain ⟨M, hM_pos, hM⟩ := osc_ball_multiplicity_bound hsim hsurj hK_comp.isBounded
    hU_open hU_bdd hU_ne hU_sub hU_disj 1 zero_lt_one
  refine dimensions_eq_similarityDim_of_ball_bound hsim hK_comp hK_ne hK_eq (M : ℝ≥0∞)
    (ENNReal.natCast_ne_top M) (by exact_mod_cast hM_pos) zero_lt_one
    fun μ _ hμ_compl hμ_sw x {t} ht_pos ht_le1 ↦ ?_
  have hu_ioc : t ∈ Ioc (0 : ℝ) 1 := ⟨ht_pos, ht_le1⟩
  let F := (stoppingWords r t).filter fun v ↦ (wordMap w v '' K ∩ Metric.closedBall x t).Nonempty
  have hF_le : F.card ≤ M := by simpa [F] using hM x hu_ioc
  have hterm_le : ∀ v ∈ F, ENNReal.ofReal ((wordProd r v) ^ s) ≤ ENNReal.ofReal (t ^ s) :=
    fun v hv ↦ ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (wordProd_nonneg (fun i ↦ (hr0 i).le) v)
      (wordProd_stoppingWords_bounds hr0 (fun i ↦ (hsim i).lt_one) hu_ioc
        (Finset.mem_filter.mp hv).1).2 hs0)
  calc μ (Metric.closedBall x t) ≤ ∑ v ∈ F, ENNReal.ofReal ((wordProd r v) ^ s) := by
        simpa only [F] using
          measure_closedBall_le_sum_filter_stoppingWords hsim hμ_compl hμ_sw hu_ioc x t
    _ ≤ ∑ _ ∈ F, ENNReal.ofReal (t ^ s) := Finset.sum_le_sum hterm_le
    _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (t ^ s) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (t ^ s) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hF_le) zero_le

/-- **Exact dimension coincidence in doubling metric spaces under Metric SOSC**: on any doubling
metric space $X$ (`Metric.IsDoubling X`), if $w$ is a finite family of surjective contracting
similarities satisfying `Dynamics.SatisfiesMetricSOSC w K` on a nonempty compact self-similar set
$K = \bigcup_i w_i(K)$, then $\mathcal{H}^s(K) > 0$ and $\dim_{\mathrm{H}}(K) =
\dim_{\mathrm{P}}(K) = \overline{\dim}_{\mathrm{B}}(K) = s$ at $s = \mathrm{similarityDim}(r)$. -/
theorem dimensions_eq_similarityDim_of_isDoubling_of_satisfiesMetricSOSC
    [MetricSpace X] [Metric.IsDoubling X] [MeasurableSpace X] [BorelSpace X]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → X → X}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i))
    (hsurj : ∀ i, Function.Surjective (w i))
    {K : Set X} (hK_comp : IsCompact K) (hK_eq : (⋃ i : ι, w i '' K) = K)
    (hsosc : SatisfiesMetricSOSC w K) :
    μH[similarityDim r] K ≠ 0 ∧
      dimH K = ENNReal.ofReal (similarityDim r) ∧
      Metric.packingDim K = ENNReal.ofReal (similarityDim r) ∧
      Metric.upperBoxDim K = ENNReal.ofReal (similarityDim r) := by
  have hK_ne : K.Nonempty := by
    obtain ⟨_, _, _, ⟨x, _, hx⟩, _, _⟩ := hsosc; exact ⟨x, hx⟩
  exact dimensions_eq_similarityDim_of_isDoubling_of_satisfiesOSC hsim hsurj hK_comp hK_ne hK_eq
    hsosc.satisfiesOSC

section InnerProductSpaceSchiefAndMoran

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every contracting similarity $S : E \to E$ on a finite-dimensional real inner product space $E$
is an affine homothety-isometry $S(x) = S(0) + r\, L(x)$ for a linear isometry equivalence
$L : E \simeq_{\mathrm{li}} E$. -/
private lemma IsContractingSimilarity.exists_linearIsometryEquiv {r : ℝ} {S : E → E}
    (h : IsContractingSimilarity r S) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ x : E, S x = S 0 + r • L x := by
  have hr : 0 < r := h.pos
  let f : E → E := fun x ↦ r⁻¹ • (S x - S 0)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_dist : ∀ x y : E, ‖f x - f y‖ = ‖x - y‖ := fun x y ↦ by
    have hsub : f x - f y = r⁻¹ • (S x - S y) := by
      dsimp [f]; rw [← smul_sub, sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hdeq : ‖S x - S y‖ = r * ‖x - y‖ := by simpa [dist_eq_norm] using h.dist_eq x y
    rw [hdeq, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hf_norm : ∀ x : E, ‖f x‖ = ‖x‖ := fun x ↦ by simpa [hf0] using hf_dist x 0
  have hf_inner : ∀ x y : E, @inner ℝ E _ (f x) (f y) = @inner ℝ E _ x y := fun x y ↦ by
    have h1 := norm_sub_sq_real (f x) (f y)
    have h2 := norm_sub_sq_real x y
    rw [hf_dist x y, hf_norm x, hf_norm y] at h1
    linarith
  have hf_add : ∀ x y : E, f (x + y) = f x + f y := fun x y ↦ by
    have hsq : ‖f (x + y) - (f x + f y)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hf_norm (x + y), norm_add_sq_real, norm_add_sq_real, hf_norm x,
        hf_norm y, inner_add_right, hf_inner (x + y) x, hf_inner (x + y) y, hf_inner x y,
        inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm y x]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hf_smul : ∀ (c : ℝ) (x : E), f (c • x) = c • f x := fun c x ↦ by
    have hsq : ‖f (c • x) - c • f x‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hf_norm (c • x), norm_smul, norm_smul, hf_norm x, inner_smul_right,
        hf_inner (c • x) x, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  let L₀ : E →ₗ[ℝ] E := { toFun := f, map_add' := hf_add, map_smul' := hf_smul }
  have hL₀_inj : Function.Injective L₀ := fun x y hxy ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← hf_dist x y, show f x - f y = L₀ x - L₀ y from rfl, hxy,
      sub_self, norm_zero]
  have hL₀_surj : Function.Surjective L₀ := LinearMap.surjective_of_injective hL₀_inj
  let L_equiv : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective L₀ ⟨hL₀_inj, hL₀_surj⟩
  let L : E ≃ₗᵢ[ℝ] E := { L_equiv with norm_map' := fun x ↦ hf_norm x }
  refine ⟨L, fun x ↦ ?_⟩
  change S x = S 0 + r • f x
  dsimp [f]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel

/-- Every contracting similarity on a finite-dimensional real inner product space is surjective. -/
theorem IsContractingSimilarity.surjective {r : ℝ} {S : E → E}
    (h : IsContractingSimilarity r S) : Function.Surjective S := fun y ↦ by
  obtain ⟨L, hL⟩ := h.exists_linearIsometryEquiv
  exact ⟨L.symm (r⁻¹ • (y - S 0)), by
    rw [hL, L.apply_symm_apply, smul_smul, mul_inv_cancel₀ h.pos.ne', one_smul]; abel⟩

/-- Every contracting similarity on a finite-dimensional real inner product space scales Lebesgue
volume by $r^{\dim E}$. -/
theorem IsContractingSimilarity.volume_image_inner [MeasurableSpace E] [BorelSpace E]
    {r : ℝ} {S : E → E} (h : IsContractingSimilarity r S) (A : Set E) :
    volume (S '' A) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * volume A := by
  obtain ⟨L, hL⟩ := h.exists_linearIsometryEquiv
  have hS_eq : S '' A = (fun z ↦ z + S 0) '' (r • (L '' A)) := by
    ext y; simp only [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨r • L x, ⟨L x, ⟨x, hx, rfl⟩, rfl⟩, by rw [add_comm, ← hL]⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, by rw [add_comm, ← hL]⟩
  rw [hS_eq, image_add_right, measure_preimage_add_right,
    MeasureTheory.Measure.addHaar_smul_of_nonneg volume h.pos.le]
  have hball_eq : (L : E →ₗ[ℝ] E) '' Metric.ball (0 : E) 1 = Metric.ball (0 : E) 1 := by
    ext y; refine ⟨?_, fun hy ↦ ⟨L.symm y, by simpa using hy, by simp⟩⟩
    rintro ⟨x, hx, rfl⟩; simpa using hx
  have hball_meas : volume (Metric.ball (0 : E) 1) =
      ENNReal.ofReal |LinearMap.det (L : E →ₗ[ℝ] E)| * volume (Metric.ball (0 : E) 1) := by
    simpa [hball_eq] using
      MeasureTheory.Measure.addHaar_image_linearMap volume (L : E →ₗ[ℝ] E) (Metric.ball 0 1)
  have hball_pos : (volume (Metric.ball (0 : E) 1)) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  have hball_top : volume (Metric.ball (0 : E) 1) ≠ ⊤ :=
    Metric.isBounded_ball.measure_lt_top.ne
  have hdet_eq : ENNReal.ofReal |LinearMap.det (L : E →ₗ[ℝ] E)| = 1 := by
    have h1 : 1 * volume (Metric.ball (0 : E) 1) =
        ENNReal.ofReal |LinearMap.det (L : E →ₗ[ℝ] E)| * volume (Metric.ball (0 : E) 1) := by
      simpa [one_mul] using hball_meas
    exact ((ENNReal.mul_left_inj hball_pos hball_top).mp h1).symm
  rw [show (L : E → E) = (L : E →ₗ[ℝ] E) from rfl,
    MeasureTheory.Measure.addHaar_image_linearMap volume (L : E →ₗ[ℝ] E) A, hdet_eq, one_mul]

/-- Finite-word compositions of contracting similarities on a finite-dimensional real inner product
space scale Lebesgue volume by $r_v^{\dim E}$. -/
theorem IsContractingSimilarity.volume_wordMap_image_inner [MeasurableSpace E] [BorelSpace E]
    {r : ι → ℝ} {w : ι → E → E} (hsim : ∀ i, IsContractingSimilarity (r i) (w i))
    (v : Word ι) (A : Set E) :
    volume (wordMap w v '' A) =
      ENNReal.ofReal ((wordProd r v) ^ Module.finrank ℝ E) * volume A := by
  induction v generalizing A with
  | nil => simp
  | cons i t ih =>
    rw [wordMap_cons, image_comp, (hsim i).volume_image_inner, ih, ← mul_assoc, wordProd_cons,
      mul_pow, ENNReal.ofReal_mul (pow_nonneg (hsim i).pos.le _)]

private lemma isDoubling_of_innerProductSpace : Metric.IsDoubling E := by
  classical
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨N, hN⟩ := Metric.isDoubling_iff.mp
    (inferInstance : Metric.IsDoubling (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
  refine Metric.isDoubling_iff.mpr ⟨N, fun x {r} hr ↦ ?_⟩
  obtain ⟨s, hs_card, hs_cov⟩ := hN (b.repr x) hr
  refine ⟨s.image b.repr.symm, (Finset.card_image_le).trans hs_card, fun z hz ↦ ?_⟩
  have hzb : b.repr z ∈ Metric.closedBall (b.repr x) r := by
    simpa [Metric.mem_closedBall, b.repr.isometry.dist_eq] using hz
  obtain ⟨y, hy, hyz⟩ := mem_iUnion₂.mp (hs_cov hzb)
  refine mem_iUnion₂.mpr ⟨b.repr.symm y, Finset.mem_image_of_mem _ hy, ?_⟩
  rw [Metric.mem_closedBall] at hyz ⊢
  rwa [← b.repr.isometry.dist_eq, b.repr.apply_symm_apply]

/-- **Schief's Theorem in arbitrary finite-dimensional real inner product spaces**: on any
finite-dimensional real inner product space $E$, every finite contracting-similarity IFS
satisfying `Dynamics.SatisfiesOSC w` on a nonempty compact self-similar set $K = \bigcup_i w_i(K)$
automatically satisfies `Dynamics.SatisfiesMetricSOSC w K`. -/
theorem satisfiesMetricSOSC_of_satisfiesOSC_inner
    [Finite ι] [Nonempty ι] {r : ι → ℝ} {w : ι → E → E}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i))
    {K : Set E} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_eq : (⋃ i : ι, w i '' K) = K)
    (hosc : SatisfiesOSC w) :
    SatisfiesMetricSOSC w K := by
  classical
  cases nonempty_fintype ι
  have _ : Metric.IsDoubling E := isDoubling_of_innerProductSpace
  have hsurj : ∀ i, Function.Surjective (w i) := fun i ↦ (hsim i).surjective
  have hsurj_wm : ∀ v : Word ι, Function.Surjective (wordMap w v) := fun v ↦ by
    induction v with
    | nil => exact Function.surjective_id
    | cons i t ih => rw [wordMap_cons]; exact (hsurj i).comp ih
  have hdist_wm : ∀ v : Word ι, ∀ x y : E,
      dist (wordMap w v x) (wordMap w v y) = wordProd r v * dist x y := fun v x y ↦ by
    induction v with
    | nil => simp
    | cons i t ih =>
      simp only [wordMap_cons, Function.comp_apply, (hsim i).dist_eq, ih, wordProd_cons, mul_assoc]
  have hr0 : ∀ i, 0 < r i := fun i ↦ (hsim i).pos
  have hr1 : ∀ i, r i < 1 := fun i ↦ (hsim i).lt_one
  have himg_K : ∀ v : Word ι, wordMap w v '' K ⊆ K := fun v ↦ by
    induction v with
    | nil => simp
    | cons i t ih =>
      rw [wordMap_cons, image_comp]
      exact (image_mono ih).trans ((subset_iUnion (fun j ↦ w j '' K) i).trans hK_eq.subset)
  obtain ⟨U, hU_open, hU_bdd, hU_ne, hU_sub, hU_disj⟩ := hosc
  obtain ⟨M, _, hM⟩ := osc_ball_multiplicity_bound hsim hsurj hK_comp.isBounded
    hU_open hU_bdd hU_ne hU_sub hU_disj 1 zero_lt_one
  let cnt : E → ℝ → ℕ := fun x t ↦
    ((stoppingWords r t).filter fun v ↦ (wordMap w v '' K ∩ Metric.ball x t).Nonempty).card
  have hcnt_le : ∀ x ∈ K, ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → cnt x t ≤ M := fun x _ {t} ht ↦ by
    have hMx := hM x ht
    simp only [one_mul] at hMx
    refine le_trans (Finset.card_le_card fun v hv ↦ ?_) hMx
    obtain ⟨hv_sw, y, hyK, hyB⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hv_sw, ⟨y, hyK, Metric.ball_subset_closedBall hyB⟩⟩
  let achieved : Finset ℕ := (Finset.range (M + 1)).filter
    fun m ↦ ∃ x ∈ K, ∃ t ∈ Ioc (0 : ℝ) 1, cnt x t = m
  obtain ⟨a₀, ha₀⟩ := hK_ne
  have hach_ne : achieved.Nonempty := by
    refine ⟨cnt a₀ 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, a₀, ha₀, 1,
      ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩
    exact Nat.lt_succ_of_le (hcnt_le a₀ ha₀ ⟨zero_lt_one, le_rfl⟩)
  let m_max := achieved.max' hach_ne
  obtain ⟨x₀, hx₀K, t₀, ht₀_ioc, hm_eq⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ hach_ne)).2
  have hm_max : ∀ x ∈ K, ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → cnt x t ≤ m_max := fun x hx {t} ht ↦
    Finset.le_max' achieved (cnt x t) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcnt_le x hx ht)), x, hx, t, ht, rfl⟩)
  let V : Set E := ⋃ u : Word ι, wordMap w u '' Metric.ball x₀ (t₀ / 2)
  have himg_ball : ∀ (u : Word ι) (ρ : ℝ),
      wordMap w u '' Metric.ball x₀ ρ = Metric.ball (wordMap w u x₀) (wordProd r u * ρ) :=
    fun u ρ ↦ by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        rw [Metric.mem_ball] at hz ⊢
        rw [hdist_wm]
        exact mul_lt_mul_of_pos_left hz (wordProd_pos hr0 u)
      · intro hy
        obtain ⟨z, rfl⟩ := hsurj_wm u y
        refine ⟨z, ?_, rfl⟩
        rw [Metric.mem_ball] at hy ⊢
        rw [hdist_wm] at hy
        exact lt_of_mul_lt_mul_left hy (wordProd_pos hr0 u).le
  have hV_open : IsOpen V := isOpen_iUnion fun u ↦ by
    rw [himg_ball]; exact Metric.isOpen_ball
  have hV_bdd : Bornology.IsBounded V := by
    refine (Metric.isBounded_closedBall (x := x₀) (r := 1 + Metric.diam K)).subset ?_
    rintro y hy
    obtain ⟨u, hyu⟩ := mem_iUnion.mp hy
    rw [himg_ball, Metric.mem_ball] at hyu
    have hu1 : wordProd r u ≤ 1 := by
      simpa using wordProd_take_le (fun i ↦ (hr0 i).le) (fun i ↦ (hr1 i).le) u 0
    have hrad : wordProd r u * (t₀ / 2) < 1 := by
      have : wordProd r u * (t₀ / 2) ≤ 1 * (1 / 2) :=
        mul_le_mul hu1 (by linarith [ht₀_ioc.2]) (by linarith [ht₀_ioc.1]) zero_le_one
      linarith
    have hx_dist : dist (wordMap w u x₀) x₀ ≤ Metric.diam K :=
      Metric.dist_le_diam_of_mem hK_comp.isBounded (himg_K u (mem_image_of_mem _ hx₀K)) hx₀K
    rw [Metric.mem_closedBall]
    linarith [dist_triangle y (wordMap w u x₀) x₀]
  have hV_inter : (V ∩ K).Nonempty := ⟨x₀, mem_iUnion.mpr ⟨[], by
    simpa [Metric.mem_ball] using half_pos ht₀_ioc.1⟩, hx₀K⟩
  have hV_sub : ∀ i : ι, w i '' V ⊆ V := fun i z ⟨y, hy, hzy⟩ ↦ by
    obtain ⟨u, z', hz', rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i :: u, z', hz', by simpa [wordMap_cons] using hzy⟩
  refine ⟨V, hV_open, hV_bdd, hV_inter, hV_sub,
    fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
  obtain ⟨y₁, hy₁V, hy₁z⟩ := hzi
  obtain ⟨y₂, hy₂V, hy₂z⟩ := hzj
  obtain ⟨u₁, hy₁⟩ := mem_iUnion.mp hy₁V
  obtain ⟨u₂, hy₂⟩ := mem_iUnion.mp hy₂V
  have hz₁ : z ∈ Metric.ball (wordMap w (i :: u₁) x₀) (wordProd r (i :: u₁) * (t₀ / 2)) := by
    rw [← himg_ball, wordMap_cons, image_comp]; exact ⟨y₁, hy₁, hy₁z⟩
  have hz₂ : z ∈ Metric.ball (wordMap w (j :: u₂) x₀) (wordProd r (j :: u₂) * (t₀ / 2)) := by
    rw [← himg_ball, wordMap_cons, image_comp]; exact ⟨y₂, hy₂, hy₂z⟩
  have hcontra : ∀ (v₁ v₂ : Word ι), ¬ v₁ <+: v₂ → ¬ v₂ <+: v₁ →
      wordProd r v₂ ≤ wordProd r v₁ →
      z ∈ Metric.ball (wordMap w v₁ x₀) (wordProd r v₁ * (t₀ / 2)) →
      z ∈ Metric.ball (wordMap w v₂ x₀) (wordProd r v₂ * (t₀ / 2)) → False := by
    intro v₁ v₂ hp12 hp21 hprod_le hzv₁ hzv₂
    rw [Metric.mem_ball] at hzv₁ hzv₂
    let t₁ : ℝ := wordProd r v₁ * t₀
    have hwv1_le : wordProd r v₁ ≤ 1 := by
      simpa using wordProd_take_le (fun i ↦ (hr0 i).le) (fun i ↦ (hr1 i).le) v₁ 0
    have ht₁_pos : 0 < t₁ := mul_pos (wordProd_pos hr0 v₁) ht₀_ioc.1
    have ht₁_le1 : t₁ ≤ 1 :=
      (mul_le_mul hwv1_le ht₀_ioc.2 ht₀_ioc.1.le zero_le_one).trans_eq (one_mul 1)
    have ht₁_ioc : t₁ ∈ Ioc (0 : ℝ) 1 := ⟨ht₁_pos, ht₁_le1⟩
    have hv₂_ball : wordMap w v₂ x₀ ∈ Metric.ball (wordMap w v₁ x₀) t₁ := by
      rw [Metric.mem_ball]
      have htri : dist (wordMap w v₂ x₀) (wordMap w v₁ x₀) ≤
          dist (wordMap w v₂ x₀) z + dist z (wordMap w v₁ x₀) := dist_triangle _ _ _
      rw [dist_comm (wordMap w v₂ x₀) z] at htri
      have hsum_lt : wordProd r v₁ * (t₀ / 2) + wordProd r v₂ * (t₀ / 2) ≤ t₁ := by
        dsimp only [t₁]; nlinarith [ht₀_ioc.1]
      linarith
    have hv1_ne : v₁ ≠ [] := by
      intro h; rw [h] at hp12; exact hp12 List.nil_prefix
    have hwv1_lt1 : wordProd r v₁ < 1 := by
      cases v₁ with
      | nil => exact (hv1_ne rfl).elim
      | cons a t =>
        rw [wordProd_cons]
        have ht1 : wordProd r t ≤ 1 := by
          simpa using wordProd_take_le (fun i ↦ (hr0 i).le) (fun i ↦ (hr1 i).le) t 0
        calc r a * wordProd r t ≤ r a * 1 := mul_le_mul_of_nonneg_left ht1 (hr0 a).le
          _ < 1 := by linarith [hr1 a]
    have ht₁_lt1 : t₁ < 1 := by
      calc t₁ = wordProd r v₁ * t₀ := rfl
        _ ≤ wordProd r v₁ * 1 := mul_le_mul_of_nonneg_left ht₀_ioc.2 (wordProd_pos hr0 v₁).le
        _ < 1 := by linarith
    have ht₀_lt1_or : t₀ = 1 ∨ t₀ < 1 := eq_or_lt_of_le ht₀_ioc.2
    let F₀ := (stoppingWords r t₀).filter
      fun v ↦ (wordMap w v '' K ∩ Metric.ball x₀ t₀).Nonempty
    let F₁ := (stoppingWords r t₁).filter
      fun v' ↦ (wordMap w v' '' K ∩ Metric.ball (wordMap w v₁ x₀) t₁).Nonempty
    have hmap_mem : ∀ v ∈ F₀, v₁ ++ v ∈ F₁ := fun v hv ↦ by
      obtain ⟨hv_sw, y, hyK, hyB⟩ := Finset.mem_filter.mp hv
      have hsw_v1v : v₁ ++ v ∈ stoppingWords r t₁ := by
        rcases ht₀_lt1_or with ht₀_1 | ht₀_lt1
        · rw [ht₀_1, stoppingWords_one, Finset.mem_singleton] at hv_sw
          subst hv_sw
          refine (mem_stoppingWords_iff hr0 hr1 ⟨ht₁_pos, ht₁_lt1⟩ _).mpr
            ⟨List.append_ne_nil_of_left_ne_nil hv1_ne [], ?_, ?_⟩
          · rw [List.append_nil]; exact (mul_one _).symm.le.trans (by simp [t₁, ht₀_1])
          · rw [List.append_nil]
            have hdrop : wordProd r v₁ < wordProd r v₁.dropLast := by
              conv_lhs => rw [← List.dropLast_append_getLast hv1_ne, wordProd_append,
                wordProd_singleton]
              exact mul_lt_of_lt_one_right (wordProd_pos hr0 _) (hr1 _)
            simpa [t₁, ht₀_1] using hdrop
        · obtain ⟨hv_ne, hv_le, hv_gt⟩ := (mem_stoppingWords_iff hr0 hr1 ⟨ht₀_ioc.1, ht₀_lt1⟩ v).mp
            hv_sw
          refine (mem_stoppingWords_iff hr0 hr1 ⟨ht₁_pos, ht₁_lt1⟩ (v₁ ++ v)).mpr
            ⟨List.append_ne_nil_of_right_ne_nil _ hv_ne, ?_, ?_⟩
          · rw [wordProd_append]; exact mul_le_mul_of_nonneg_left hv_le (wordProd_pos hr0 v₁).le
          · rw [List.dropLast_append_of_ne_nil hv_ne, wordProd_append]
            exact mul_lt_mul_of_pos_left hv_gt (wordProd_pos hr0 v₁)
      refine Finset.mem_filter.mpr ⟨hsw_v1v, wordMap w v₁ y, ?_, ?_⟩
      · rw [wordMap_append, image_comp]; exact mem_image_of_mem _ hyK
      · rw [Metric.mem_ball] at hyB ⊢
        rw [hdist_wm]; exact mul_lt_mul_of_pos_left hyB (wordProd_pos hr0 v₁)
    have hex_extra : ∃ v' ∈ F₁, ¬ v₁ <+: v' := by
      rcases le_or_gt (wordProd r v₂) t₁ with hv₂_le | hv₂_gt
      · let ω : ℕ → ι := seqAppendWord v₂ (fun _ ↦ Classical.arbitrary ι)
        obtain ⟨v', ⟨hv'_sw, hv'_pre⟩, _⟩ := existsUnique_stoppingWords_prefix hr0 hr1 ht₁_ioc ω
        have hv'_le : v'.length ≤ v₂.length := by
          by_contra! hlt
          have hpre_dl : v₂ <+: v'.dropLast := by
            have h1 : seqRestrict ω v₂.length = v₂ := by simp [ω, seqRestrict_seqAppendWord]
            have h2 : seqRestrict ω (v'.length - 1) = v'.dropLast := by
              have htake := wordTruncate_seqRestrict (ω := ω) (m := v'.length - 1)
                (n := v'.length) (by omega)
              rw [wordTruncate_def, hv'_pre, ← List.dropLast_eq_take] at htake
              exact htake.symm
            rw [← h1, ← h2]
            exact seqRestrict_prefix_of_le ω (by omega)
          have hdrop_le : wordProd r v'.dropLast ≤ wordProd r v₂ := by
            obtain ⟨t, ht⟩ := hpre_dl
            rw [← ht, wordProd_append]
            have ht1 : wordProd r t ≤ 1 := by
              simpa using wordProd_take_le (fun i ↦ (hr0 i).le) (fun i ↦ (hr1 i).le) t 0
            exact mul_le_of_le_one_right (wordProd_pos hr0 v₂).le ht1
          have hv'_gt := ((mem_stoppingWords_iff hr0 hr1 ⟨ht₁_pos, ht₁_lt1⟩ v').mp hv'_sw).2.2
          linarith
        have hv'_pre2 : v' <+: v₂ := by
          have h1 : seqRestrict ω v₂.length = v₂ := by simp [ω, seqRestrict_seqAppendWord]
          rw [← hv'_pre, ← h1]
          exact seqRestrict_prefix_of_le ω hv'_le
        have hnot : ¬ v₁ <+: v' := fun h ↦ hp12 (h.trans hv'_pre2)
        have hx_in : wordMap w v₂ x₀ ∈ wordMap w v' '' K := by
          obtain ⟨t, ht⟩ := hv'_pre2
          rw [← ht, wordMap_append, Function.comp_apply]
          exact mem_image_of_mem _ (himg_K t (mem_image_of_mem _ hx₀K))
        exact ⟨v', Finset.mem_filter.mpr ⟨hv'_sw, wordMap w v₂ x₀, hx_in, hv₂_ball⟩, hnot⟩
      · let t' : ℝ := t₁ / wordProd r v₂
        have ht'_pos : 0 < t' := div_pos ht₁_pos (wordProd_pos hr0 v₂)
        have ht'_lt1 : t' < 1 := (div_lt_one (wordProd_pos hr0 v₂)).mpr hv₂_gt
        have ht'_ioc : t' ∈ Ioc (0 : ℝ) 1 := ⟨ht'_pos, ht'_lt1.le⟩
        have hcov := subset_iUnion_stoppingWords_image hr0 hr1 hK_eq.symm.subset ht'_ioc hx₀K
        obtain ⟨u, hu_sw, hu_mem⟩ := mem_iUnion₂.mp hcov
        have hu_ne : u ≠ [] := ((mem_stoppingWords_iff hr0 hr1 ⟨ht'_pos, ht'_lt1⟩ u).mp hu_sw).1
        have hu_le : wordProd r u ≤ t' :=
          ((mem_stoppingWords_iff hr0 hr1 ⟨ht'_pos, ht'_lt1⟩ u).mp hu_sw).2.1
        have hu_gt : t' < wordProd r u.dropLast :=
          ((mem_stoppingWords_iff hr0 hr1 ⟨ht'_pos, ht'_lt1⟩ u).mp hu_sw).2.2
        let v' := v₂ ++ u
        have hv'_sw : v' ∈ stoppingWords r t₁ :=
          (mem_stoppingWords_iff hr0 hr1 ⟨ht₁_pos, ht₁_lt1⟩ v').mpr
            ⟨List.append_ne_nil_of_right_ne_nil _ hu_ne, by
              rw [wordProd_append]
              exact (mul_le_mul_of_nonneg_left hu_le (wordProd_pos hr0 v₂).le).trans_eq
                (mul_div_cancel₀ _ (wordProd_pos hr0 v₂).ne'), by
              rw [List.dropLast_append_of_ne_nil hu_ne, wordProd_append]
              exact (mul_div_cancel₀ t₁ (wordProd_pos hr0 v₂).ne').symm.trans_lt
                (mul_lt_mul_of_pos_left hu_gt (wordProd_pos hr0 v₂))⟩
        have hnot : ¬ v₁ <+: v' := fun h ↦ by
          rcases List.prefix_or_prefix_of_prefix h (List.prefix_append v₂ u) with h12 | h21
          · exact hp12 h12
          · exact hp21 h21
        have hx_in : wordMap w v₂ x₀ ∈ wordMap w v' '' K := by
          obtain ⟨y, hyK, hy⟩ := hu_mem
          exact ⟨y, hyK, by rw [wordMap_append, Function.comp_apply, hy]⟩
        exact ⟨v', Finset.mem_filter.mpr ⟨hv'_sw, wordMap w v₂ x₀, hx_in, hv₂_ball⟩, hnot⟩
    obtain ⟨v', hv'_mem, hv'_not⟩ := hex_extra
    have hcard_lt : F₀.card < F₁.card := by
      have hinj_app : ∀ a ∈ F₀, ∀ b ∈ F₀, v₁ ++ a = v₁ ++ b → a = b :=
        fun _ _ _ _ h ↦ List.append_cancel_left h
      have hsub_ins : insert v' (F₀.image (v₁ ++ ·)) ⊆ F₁ := by
        intro w' hw'
        rcases Finset.mem_insert.mp hw' with rfl | hw'_img
        · exact hv'_mem
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw'_img
          exact hmap_mem a ha
      have hv'_not_img : v' ∉ F₀.image (v₁ ++ ·) := fun h ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
        exact hv'_not (List.prefix_append v₁ a)
      calc F₀.card = (F₀.image (v₁ ++ ·)).card := (Finset.card_image_of_injOn hinj_app).symm
        _ < (insert v' (F₀.image (v₁ ++ ·))).card := by
            rw [Finset.card_insert_of_notMem hv'_not_img]; exact Nat.lt_succ_self _
        _ ≤ F₁.card := Finset.card_le_card hsub_ins
    have hF1_le : F₁.card ≤ m_max :=
      hm_max (wordMap w v₁ x₀) (himg_K v₁ (mem_image_of_mem _ hx₀K)) ht₁_ioc
    have hF0_eq : F₀.card = m_max := hm_eq
    omega
  have hp12 : ¬ (i :: u₁) <+: (j :: u₂) := fun h ↦ hij (List.cons_prefix_cons.mp h).1
  have hp21 : ¬ (j :: u₂) <+: (i :: u₁) := fun h ↦ hij (List.cons_prefix_cons.mp h).1.symm
  rcases le_total (wordProd r (j :: u₂)) (wordProd r (i :: u₁)) with hle | hge
  · exact hcontra (i :: u₁) (j :: u₂) hp12 hp21 hle hz₁ hz₂
  · exact hcontra (j :: u₂) (i :: u₁) hp21 hp12 hge hz₂ hz₁

/-- **Hutchinson–Moran Exact Dimension Coincidence under OSC in Finite-Dimensional Inner Product
Spaces**: on any finite-dimensional real inner product space $E$, if $w$ consists of contracting
similarities satisfying `Dynamics.SatisfiesOSC w` on a nonempty compact self-similar set
$K = \bigcup_i w_i(K)$, then $\mathcal{H}^s(K) > 0$ and $\dim_{\mathrm{H}}(K) =
\dim_{\mathrm{P}}(K) = \overline{\dim}_{\mathrm{B}}(K) = s$ at $s = \mathrm{similarityDim}(r)$. -/
theorem dimensions_eq_similarityDim_of_satisfiesOSC_inner [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} {w : ι → E → E}
    (hsim : ∀ i, IsContractingSimilarity (r i) (w i))
    {K : Set E} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_eq : (⋃ i : ι, w i '' K) = K)
    (hosc : SatisfiesOSC w) :
    μH[similarityDim r] K ≠ 0 ∧
      dimH K = ENNReal.ofReal (similarityDim r) ∧
      Metric.packingDim K = ENNReal.ofReal (similarityDim r) ∧
      Metric.upperBoxDim K = ENNReal.ofReal (similarityDim r) := by
  have _ : Metric.IsDoubling E := isDoubling_of_innerProductSpace
  exact dimensions_eq_similarityDim_of_isDoubling_of_satisfiesMetricSOSC hsim
    (fun i ↦ (hsim i).surjective) hK_comp hK_eq
    (satisfiesMetricSOSC_of_satisfiesOSC_inner hsim hK_comp hK_ne hK_eq hosc)

end InnerProductSpaceSchiefAndMoran

end SimilarityLowerBoundsAndCoincidence

end Dynamics
