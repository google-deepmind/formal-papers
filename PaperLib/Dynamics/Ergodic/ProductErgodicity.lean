module

public import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing

import PaperLib.Dynamics.Ergodic.MixingCriterion

/-!
# Product Ergodicity Criteria and Finite Cartesian Powers of Mixing Systems

This module extends `PaperLib.Analysis.LectureErgodicTransformations.ProductMixing` with the
product ergodicity characterizations (Furstenberg; Einsiedler–Ward, Ch. 2):

1. **Weak mixing times ergodic equals ergodic**:
   if `T` is weakly mixing on a finite measure space `(X, μ)` and `S` is ergodic on a finite
   measure space `(Y, ν)`, then `Prod.map T S` is ergodic with respect to `μ.prod ν`
   (`MeasureTheory.IsWeaklyMixing.ergodic_prod`). Combined with the diagonal-square theorem
   `MeasurePreserving.isWeaklyMixing_iff_ergodic_prod_self`, ergodicity of `Prod.map T T` implies
   ergodicity of `Prod.map T S` for every ergodic finite-measure system `(Y, ν, S)`.
2. **Finite Cartesian products and powers of mixing and ergodic systems**:
   strong mixing and weak mixing pass to arbitrary heterogeneous finite Cartesian products
   `Measure.pi` (`MeasureTheory.isStronglyMixing_pi`, `MeasureTheory.isWeaklyMixing_pi`,
   `MeasureTheory.ergodic_pi_of_isWeaklyMixing`, with homogeneous dot-notation specializations
   `MeasureTheory.IsStronglyMixing.pi`, `MeasureTheory.IsWeaklyMixing.pi`,
   `MeasureTheory.IsWeaklyMixing.ergodic_pi`), and for a measure-preserving transformation `T` on a
   finite measure space `(X, μ)`, ergodicity of any Cartesian power `T^(k)` (`k ≥ 2`) is equivalent
   to ergodicity of `Prod.map T T`, to ergodicity of all finite Cartesian powers `T^(k)`, and to
   weak mixing of `T` (`MeasureTheory.MeasurePreserving.ergodic_pi_tfae`).
3. **Nontrivial separation witnesses**:
   every one-sided Bernoulli shift over any probability space `(α, μ)` has all finite Cartesian
   powers ergodic (`MeasureTheory.ergodic_pi_shift_infinitePi_const`), whereas `Bool.not` on
   `(Bool, uniformBoolMeasure)` is ergodic while its Cartesian square `Prod.map Bool.not Bool.not`
   and every finite power `k ≥ 2` fail to be ergodic.

## Main declarations

- `MeasureTheory.IsWeaklyMixing.ergodic_prod`,
  `MeasureTheory.Ergodic.ergodic_prod_of_isWeaklyMixing`,
  `MeasureTheory.MeasurePreserving.ergodic_prod_of_ergodic_prod_self`.
- `MeasureTheory.isStronglyMixing_pi`, `MeasureTheory.isWeaklyMixing_pi`,
  `MeasureTheory.ergodic_pi_of_isWeaklyMixing`,
  `MeasureTheory.IsStronglyMixing.pi`, `MeasureTheory.IsWeaklyMixing.pi`,
  `MeasureTheory.IsWeaklyMixing.ergodic_pi`,
  `MeasureTheory.MeasurePreserving.ergodic_pi_of_ergodic_prod_self`,
  `MeasureTheory.MeasurePreserving.ergodic_pi_iff_ergodic_prod_self`,
  `MeasureTheory.MeasurePreserving.ergodic_pi_tfae`.
- `MeasureTheory.ergodic_pi_shift_infinitePi_const`,
  `MeasureTheory.ergodic_pi_shift_infinitePi_uniformBoolMeasure`,
  `MeasureTheory.not_ergodic_prod_self_not_uniformBoolMeasure`,
  `MeasureTheory.not_ergodic_pi_not_uniformBoolMeasure`.

## References

* Valery V. Ryzhikov, *Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero
  integrals*, arXiv:2411.13486 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

open Filter Function Set
open scoped ENNReal InnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Weak mixing times ergodic equals ergodic -/

section WeakMixingProdErgodic

private lemma prodMap_iterate_eq {X Y : Type*} (T : X → X) (S : Y → Y) (n : ℕ) :
    (Prod.map T S)^[n] = Prod.map (T^[n]) (S^[n]) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ', ih, iterate_succ', iterate_succ', Prod.map_comp_map]

private lemma measureReal_prod_preimage_inter {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y} [SigmaFinite ν]
    (A₁ A₂ : Set X) (B₁ B₂ : Set Y) (n : ℕ) :
    (μ.prod ν).real ((Prod.map T S)^[n] ⁻¹' (A₁ ×ˢ B₁) ∩ (A₂ ×ˢ B₂)) *
        (μ.prod ν).real Set.univ =
      (μ.real (T^[n] ⁻¹' A₁ ∩ A₂) * μ.real Set.univ) *
        (ν.real (S^[n] ⁻¹' B₁ ∩ B₂) * ν.real Set.univ) := by
  have hpre : (Prod.map T S)^[n] ⁻¹' (A₁ ×ˢ B₁) ∩ (A₂ ×ˢ B₂) =
      (T^[n] ⁻¹' A₁ ∩ A₂) ×ˢ (S^[n] ⁻¹' B₁ ∩ B₂) := by
    rw [prodMap_iterate_eq]
    ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_preimage, Prod.map_apply, mem_prod]
    tauto
  rw [hpre, (Set.univ_prod_univ : (Set.univ : Set X) ×ˢ (Set.univ : Set Y) = Set.univ).symm,
    measureReal_prod_prod, measureReal_prod_prod]
  ring

private lemma tendsto_cesaro_mul_of_cesaro_abs_sub {a b : ℕ → ℝ} {a₀ b₀ M : ℝ}
    (hb_bd : ∀ k, |b k| ≤ M)
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a k - a₀|) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, b k) atTop (𝓝 b₀)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, a k * b k) atTop (𝓝 (a₀ * b₀)) := by
  have hdiff_zero : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (a k - a₀) * b k) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [mul_zero] using ha.const_mul M)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc
      (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, (a k - a₀) * b k|
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |(a k - a₀) * b k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M * |a k - a₀| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hb_bd k) (abs_nonneg _)
      _ = M * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |a k - a₀|) := by
            rw [← Finset.mul_sum]; ring
  have hsum := hdiff_zero.add (hb.const_mul a₀)
  rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [← mul_assoc, mul_comm a₀ (n : ℝ)⁻¹, mul_assoc, ← mul_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma isClosed_setOf_tendsto_cesaro_real {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℕ → E →+ ℝ) (L : E →+ ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hΦ : ∀ n x, |Φ n x| ≤ K * ‖x‖) (hL : ∀ x, |L x| ≤ K * ‖x‖) :
    IsClosed {x : E | Tendsto (fun n ↦ Φ n x) atTop (𝓝 (L x))} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [Set.mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := 2 * K + 1
  have hM : 0 < M := by positivity
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx ((ε / 2) / M) (by positivity)
  rw [dist_eq_norm] at hy_dist
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_mem (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff_Φ : |Φ n x - Φ n y| ≤ K * ‖x - y‖ := by simpa only [map_sub] using hΦ n (x - y)
  have hdiff_L : |L x - L y| ≤ K * ‖x - y‖ := by simpa only [map_sub] using hL (x - y)
  have herr : |(Φ n x - L x) - (Φ n y - L y)| < ε / 2 := by
    have hsplit : (Φ n x - L x) - (Φ n y - L y) = (Φ n x - Φ n y) - (L x - L y) := by ring
    have htri := abs_sub (Φ n x - Φ n y) (L x - L y)
    have hM_mul : M * ‖x - y‖ < ε / 2 := by
      calc
        M * ‖x - y‖ < M * ((ε / 2) / M) := mul_lt_mul_of_pos_left hy_dist hM
        _ = ε / 2 := mul_div_cancel₀ _ hM.ne'
    have h2K : 2 * K * ‖x - y‖ ≤ M * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
    rw [hsplit]
    linarith
  have hyn : |Φ n y - L y| < ε / 2 := by simpa only [Real.dist_eq] using hN n hn
  rw [Real.dist_eq]
  have htri := abs_add_le ((Φ n x - L x) - (Φ n y - L y)) (Φ n y - L y)
  rw [sub_add_cancel] at htri
  linarith

private lemma abs_integral_Lp_real_le {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    [IsFiniteMeasure ρ] (w : Lp ℝ 2 ρ) :
    |∫ z, w z ∂ρ| ≤
      ‖indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ρ Set.univ) (1 : ℝ)‖ * ‖w‖ := by
  have heq : ∫ z, w z ∂ρ =
      ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ρ Set.univ) (1 : ℝ), w⟫_ℝ := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top ρ Set.univ) w,
      Measure.restrict_univ]
  rw [heq]
  exact abs_real_inner_le_norm _ _

private lemma compMeasurePreserving_indicatorConstLp_real {Z : Type*} [MeasurableSpace Z]
    {R : Z → Z} {ρ : Measure Z} [IsFiniteMeasure ρ] (hR : MeasurePreserving R ρ ρ)
    {A : Set Z} (hA : MeasurableSet A) (hρA : ρ A ≠ ∞) (c : ℝ) :
    Lp.compMeasurePreserving R hR (indicatorConstLp 2 hA hρA c) =
      indicatorConstLp 2 (hR.measurable hA) (measure_ne_top ρ (R ⁻¹' A)) c := by
  have h1 := Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hA hρA c) hR
  have h2 := hR.quasiMeasurePreserving.ae_eq_comp
    (indicatorConstLp_coeFn (p := 2) (μ := ρ) (s := A) (hs := hA) (hμs := hρA) (c := c))
  have h3 := indicatorConstLp_coeFn (p := 2) (μ := ρ) (s := R ⁻¹' A)
    (hs := hR.measurable hA) (hμs := measure_ne_top ρ (R ⁻¹' A)) (c := c)
  exact Lp.ext_iff.mpr (h1.trans (h2.trans h3.symm))

private lemma indicatorConstLp_biUnion_range_eq_sum {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} [IsFiniteMeasure ρ] {f : ℕ → Set Z}
    (hdisj : Pairwise (Disjoint on f)) (hf : ∀ i, MeasurableSet (f i)) (n : ℕ) :
    indicatorConstLp 2 (Finset.measurableSet_biUnion (Finset.range n) fun i _ ↦ hf i)
        (measure_ne_top ρ _) (1 : ℝ) =
      ∑ i ∈ Finset.range n, indicatorConstLp 2 (hf i) (measure_ne_top ρ (f i)) (1 : ℝ) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Finset.notMem_empty,
      Set.iUnion_of_empty, Set.iUnion_empty, indicatorConstLp_empty]
  | succ n ihn =>
    rw [Finset.sum_range_succ, ← ihn]
    let U : ℕ → Set Z := fun m ↦ ⋃ i ∈ Finset.range m, f i
    have hdisj_n : Disjoint (U n) (f n) := by
      rw [Set.disjoint_left]
      intro z hzU hzn
      simp only [U, mem_iUnion, Finset.mem_range] at hzU
      rcases hzU with ⟨i, hi, hzi⟩
      exact Set.disjoint_left.mp (hdisj (Nat.ne_of_lt hi)) hzi hzn
    have hUn1 : U (n + 1) = U n ∪ f n := by
      simp only [U, Finset.range_add_one, Finset.mem_insert, Set.iUnion_iUnion_eq_or_left,
        union_comm]
    let fUn := indicatorConstLp 2 (Finset.measurableSet_biUnion (Finset.range n) fun i _ ↦ hf i)
      (measure_ne_top ρ _) (1 : ℝ)
    let ffn := indicatorConstLp 2 (hf n) (measure_ne_top ρ (f n)) (1 : ℝ)
    refine Lp.ext ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := ρ) (s := U (n + 1)) (c := (1 : ℝ)),
      Lp.coeFn_add fUn ffn,
      indicatorConstLp_coeFn (p := 2) (μ := ρ) (s := U n) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (μ := ρ) (s := f n) (c := (1 : ℝ))]
      with z hz hadd_z hzU hzn
    rw [hz, hadd_z, Pi.add_apply, hzU, hzn, hUn1]
    by_cases h1 : z ∈ U n
    · have h2 : z ∉ f n := Set.disjoint_left.mp hdisj_n h1
      simp [h1, h2]
    · by_cases h2 : z ∈ f n <;> simp [h1, h2]

private lemma tendsto_indicatorConstLp_biUnion_range {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} [IsFiniteMeasure ρ] {f : ℕ → Set Z} (hf : ∀ i, MeasurableSet (f i)) :
    Tendsto
      (fun n : ℕ ↦ indicatorConstLp 2
        (Finset.measurableSet_biUnion (Finset.range n) fun i _ ↦ hf i)
        (measure_ne_top ρ _) (1 : ℝ))
      atTop
      (𝓝 (indicatorConstLp 2 (MeasurableSet.iUnion hf) (measure_ne_top ρ (⋃ i, f i)) (1 : ℝ))) := by
  let U : ℕ → Set Z := fun n ↦ ⋃ i ∈ Finset.range n, f i
  have hU_meas (n : ℕ) : MeasurableSet (U n) :=
    Finset.measurableSet_biUnion (Finset.range n) fun i _ ↦ hf i
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmono : Monotone U := fun m n hmn ↦
    Set.biUnion_subset_biUnion_left (Finset.range_mono hmn)
  have hU_iUnion : (⋃ n, U n) = ⋃ i, f i := by
    ext z
    simp only [U, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hi⟩⟩
  have hmeas_tendsto : Tendsto (fun n ↦ ρ (U n)) atTop (𝓝 (ρ (⋃ i, f i))) := by
    rw [← hU_iUnion]
    exact tendsto_measure_iUnion_atTop hmono
  have hreal_tendsto : Tendsto (fun n ↦ ρ.real (U n)) atTop (𝓝 (ρ.real (⋃ i, f i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp hmeas_tendsto
  have hsub_tendsto : Tendsto (fun n ↦ ρ.real (⋃ i, f i) - ρ.real (U n)) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ρ.real (⋃ i, f i))).sub hreal_tendsto
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsub_tendsto (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hsub_set : U n ⊆ ⋃ i, f i := fun z hz ↦ by
    rw [← hU_iUnion]
    exact Set.mem_iUnion.mpr ⟨n, hz⟩
  let fUn := indicatorConstLp 2 (hU_meas n) (measure_ne_top ρ (U n)) (1 : ℝ)
  let fAll := indicatorConstLp 2 (MeasurableSet.iUnion hf) (measure_ne_top ρ (⋃ i, f i)) (1 : ℝ)
  let fDiff := indicatorConstLp 2 ((MeasurableSet.iUnion hf).diff (hU_meas n))
    (measure_ne_top ρ _) (1 : ℝ)
  have hdiff_eq : fUn - fAll = -fDiff := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub fUn fAll, Lp.coeFn_neg fDiff,
      indicatorConstLp_coeFn (p := 2) (μ := ρ) (s := U n) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (μ := ρ) (s := ⋃ i, f i) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (μ := ρ) (s := (⋃ i, f i) \ U n) (c := (1 : ℝ))]
      with z hsub_z hneg_z h1 h2 h3
    rw [hsub_z, Pi.sub_apply, hneg_z, Pi.neg_apply, h1, h2, h3]
    by_cases hzn : z ∈ U n
    · simp [hzn, hsub_set hzn]
    · by_cases hzu : z ∈ ⋃ i, f i <;> simp [hzn, hzu]
  change ‖fUn - fAll‖ < ε
  rw [hdiff_eq, norm_neg, norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
  simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
  have hlt : ρ.real ((⋃ i, f i) \ U n) < ε ^ 2 := by
    rw [measureReal_sdiff hsub_set (hU_meas n)]
    have hNn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hsub_set))] at hNn
    exact hNn
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_lt' hε).mpr hlt

private lemma indicatorConstLp_mem_closed_submodule_prod {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (W : Submodule ℝ (Lp ℝ 2 (μ.prod ν))) (hW_closed : IsClosed (W : Set (Lp ℝ 2 (μ.prod ν))))
    (hrect : ∀ ⦃A : Set X⦄ ⦃B : Set Y⦄ (hA : MeasurableSet A) (hB : MeasurableSet B),
      indicatorConstLp 2 (hA.prod hB) (measure_ne_top (μ.prod ν) _) (1 : ℝ) ∈ W) :
    W = ⊤ := by
  have hind : ∀ ⦃E : Set (X × Y)⦄ (hE : MeasurableSet E),
      indicatorConstLp 2 hE (measure_ne_top (μ.prod ν) E) (1 : ℝ) ∈ W := by
    intro E hE
    induction E, hE using MeasurableSpace.induction_on_inter
        generateFrom_prod.symm isPiSystem_prod with
    | empty =>
      rw [indicatorConstLp_empty]
      exact W.zero_mem
    | basic s hs =>
      rcases hs with ⟨A, hA, B, hB, rfl⟩
      exact hrect hA hB
    | compl E hE ih =>
      have huniv : indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (μ.prod ν) Set.univ)
          (1 : ℝ) ∈ W := by
        simpa only [Set.univ_prod_univ] using hrect MeasurableSet.univ MeasurableSet.univ
      let fU := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (μ.prod ν) Set.univ) (1 : ℝ)
      let fE := indicatorConstLp 2 hE (measure_ne_top (μ.prod ν) E) (1 : ℝ)
      have hsub : indicatorConstLp 2 hE.compl (measure_ne_top (μ.prod ν) Eᶜ) (1 : ℝ) =
          fU - fE := by
        refine Lp.ext ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ.prod ν) (s := Eᶜ) (c := (1 : ℝ)),
          Lp.coeFn_sub fU fE,
          indicatorConstLp_coeFn (p := 2) (μ := μ.prod ν) (s := Set.univ) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ.prod ν) (s := E) (c := (1 : ℝ))]
          with z hz hsub_z hu hEz
        rw [hz, hsub_z, Pi.sub_apply, hu, hEz, Set.indicator_univ]
        by_cases hzE : z ∈ E <;> simp [hzE]
      rw [hsub]
      exact W.sub_mem huniv ih
    | iUnion f hdisj hf ih =>
      refine hW_closed.mem_of_tendsto (tendsto_indicatorConstLp_biUnion_range hf)
        (Eventually.of_forall fun n ↦ ?_)
      rw [indicatorConstLp_biUnion_range_eq_sum hdisj hf n]
      exact W.sum_mem fun i _ ↦ ih i
  rw [eq_top_iff]
  intro w _
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (motive := fun w : Lp ℝ 2 (μ.prod ν) ↦ w ∈ W)
    (fun c E hE hρE ↦ ?_) (fun _ _ _ _ _ h₁ h₂ ↦ W.add_mem h₁ h₂) hW_closed w
  rw [Lp.simpleFunc.coe_indicatorConst]
  let fE := indicatorConstLp 2 hE (measure_ne_top (μ.prod ν) E) (1 : ℝ)
  have hsmul : indicatorConstLp 2 hE hρE.ne c = c • fE := by
    refine Lp.ext ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ.prod ν) (s := E) (c := c),
      Lp.coeFn_smul c fE,
      indicatorConstLp_coeFn (p := 2) (μ := μ.prod ν) (s := E) (c := (1 : ℝ))]
      with z h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
    by_cases hz : z ∈ E <;> simp [hz]
  rw [hsmul]
  exact W.smul_mem c (hind hE)

private lemma abs_cesaro_inner_le {Z : Type*} [MeasurableSpace Z] {R : Z → Z}
    {ρ : Measure Z} (hR : MeasurePreserving R ρ ρ)
    (u v : Lp ℝ 2 ρ) (n : ℕ) :
    |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        ⟪(Lp.compMeasurePreserving R hR)^[k] u, v⟫_ℝ * ρ.real Set.univ| ≤
      (‖u‖ * ‖v‖) * ρ.real Set.univ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero, inv_zero, Finset.range_zero, Finset.sum_empty, mul_zero, abs_zero]
    positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc
      (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n,
          ⟪(Lp.compMeasurePreserving R hR)^[k] u, v⟫_ℝ * ρ.real Set.univ|
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              |⟪(Lp.compMeasurePreserving R hR)^[k] u, v⟫_ℝ * ρ.real Set.univ| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, (‖u‖ * ‖v‖) * ρ.real Set.univ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
              (inv_nonneg.mpr hn_pos.le)
            rw [abs_mul, abs_of_nonneg measureReal_nonneg]
            have hnorm : ‖(Lp.compMeasurePreserving R hR)^[k] u‖ = ‖u‖ := by
              rw [Lp.compMeasurePreserving_iterate hR k, Lp.norm_compMeasurePreserving]
            rw [← hnorm]
            exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) measureReal_nonneg
      _ = (‖u‖ * ‖v‖) * ρ.real Set.univ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma isClosed_cesaro_inner_right {Z : Type*} [MeasurableSpace Z] {R : Z → Z}
    {ρ : Measure Z} [IsFiniteMeasure ρ] (hR : MeasurePreserving R ρ ρ) (u₀ : Lp ℝ 2 ρ) :
    IsClosed {w : Lp ℝ 2 ρ |
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          ⟪(Lp.compMeasurePreserving R hR)^[k] u₀, w⟫_ℝ * ρ.real Set.univ)
        atTop (𝓝 ((∫ z, u₀ z ∂ρ) * ∫ z, w z ∂ρ))} := by
  let oneUniv : Lp ℝ 2 ρ :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ρ Set.univ) (1 : ℝ)
  let Φ : ℕ → Lp ℝ 2 ρ →+ ℝ := fun n ↦
    { toFun := fun w ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        ⟪(Lp.compMeasurePreserving R hR)^[k] u₀, w⟫_ℝ * ρ.real Set.univ
      map_zero' := by simp
      map_add' := fun w₁ w₂ ↦ by
        simp_rw [inner_add_right, add_mul, Finset.sum_add_distrib, mul_add] }
  let L : Lp ℝ 2 ρ →+ ℝ :=
    { toFun := fun w ↦ (∫ z, u₀ z ∂ρ) * ∫ z, w z ∂ρ
      map_zero' := by
        rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 ρ), Pi.zero_def, integral_zero, mul_zero]
      map_add' := fun w₁ w₂ ↦ by
        rw [integral_congr_ae (Lp.coeFn_add w₁ w₂),
          integral_add' ((Lp.memLp w₁).integrable one_le_two)
            ((Lp.memLp w₂).integrable one_le_two), mul_add] }
  refine isClosed_setOf_tendsto_cesaro_real Φ L
    (K := ‖u₀‖ * ρ.real Set.univ + |∫ z, u₀ z ∂ρ| * ‖oneUniv‖) (by positivity)
    (fun n w ↦ ?_) (fun w ↦ ?_)
  · have h1 : |Φ n w| ≤ (‖u₀‖ * ρ.real Set.univ) * ‖w‖ := by
      have hbd := abs_cesaro_inner_le hR u₀ w n
      have heq : (‖u₀‖ * ρ.real Set.univ) * ‖w‖ = (‖u₀‖ * ‖w‖) * ρ.real Set.univ := by ring
      rwa [heq]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (norm_nonneg _))) (norm_nonneg w))
  · have h1 : |L w| ≤ (|∫ z, u₀ z ∂ρ| * ‖oneUniv‖) * ‖w‖ := by
      dsimp [L]
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_integral_Lp_real_le w) (abs_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) measureReal_nonneg)) (norm_nonneg w))

private lemma isClosed_cesaro_inner_left {Z : Type*} [MeasurableSpace Z] {R : Z → Z}
    {ρ : Measure Z} [IsFiniteMeasure ρ] (hR : MeasurePreserving R ρ ρ) (v₀ : Lp ℝ 2 ρ) :
    IsClosed {w : Lp ℝ 2 ρ |
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          ⟪(Lp.compMeasurePreserving R hR)^[k] w, v₀⟫_ℝ * ρ.real Set.univ)
        atTop (𝓝 ((∫ z, w z ∂ρ) * ∫ z, v₀ z ∂ρ))} := by
  let oneUniv : Lp ℝ 2 ρ :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ρ Set.univ) (1 : ℝ)
  let Ψ : ℕ → Lp ℝ 2 ρ →+ ℝ := fun n ↦
    { toFun := fun w ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        ⟪(Lp.compMeasurePreserving R hR)^[k] w, v₀⟫_ℝ * ρ.real Set.univ
      map_zero' := by
        have h0 (k : ℕ) : (Lp.compMeasurePreserving R hR)^[k] (0 : Lp ℝ 2 ρ) = 0 := by
          rw [Lp.compMeasurePreserving_iterate hR k]; simp
        simp [h0]
      map_add' := fun w₁ w₂ ↦ by
        have hadd (k : ℕ) :
            ⟪(Lp.compMeasurePreserving R hR)^[k] (w₁ + w₂), v₀⟫_ℝ * ρ.real Set.univ =
              ⟪(Lp.compMeasurePreserving R hR)^[k] w₁, v₀⟫_ℝ * ρ.real Set.univ +
                ⟪(Lp.compMeasurePreserving R hR)^[k] w₂, v₀⟫_ℝ * ρ.real Set.univ := by
          rw [Lp.compMeasurePreserving_iterate hR k, map_add, inner_add_left, add_mul]
        simp_rw [hadd, Finset.sum_add_distrib, mul_add] }
  let M_lim : Lp ℝ 2 ρ →+ ℝ :=
    { toFun := fun w ↦ (∫ z, w z ∂ρ) * ∫ z, v₀ z ∂ρ
      map_zero' := by
        rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 ρ), Pi.zero_def, integral_zero, zero_mul]
      map_add' := fun w₁ w₂ ↦ by
        rw [integral_congr_ae (Lp.coeFn_add w₁ w₂),
          integral_add' ((Lp.memLp w₁).integrable one_le_two)
            ((Lp.memLp w₂).integrable one_le_two), add_mul] }
  refine isClosed_setOf_tendsto_cesaro_real Ψ M_lim
    (K := ‖v₀‖ * ρ.real Set.univ + ‖oneUniv‖ * |∫ z, v₀ z ∂ρ|) (by positivity)
    (fun n w ↦ ?_) (fun w ↦ ?_)
  · have h1 : |Ψ n w| ≤ (‖v₀‖ * ρ.real Set.univ) * ‖w‖ := by
      have hbd := abs_cesaro_inner_le hR w v₀ n
      have heq : (‖v₀‖ * ρ.real Set.univ) * ‖w‖ = (‖w‖ * ‖v₀‖) * ρ.real Set.univ := by ring
      rwa [heq]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (abs_nonneg _))) (norm_nonneg w))
  · have h1 : |M_lim w| ≤ (‖oneUniv‖ * |∫ z, v₀ z ∂ρ|) * ‖w‖ := by
      dsimp [M_lim]
      rw [abs_mul,
        show (‖oneUniv‖ * |∫ z, v₀ z ∂ρ|) * ‖w‖ = (‖oneUniv‖ * ‖w‖) * |∫ z, v₀ z ∂ρ| by ring]
      exact mul_le_mul_of_nonneg_right (abs_integral_Lp_real_le w) (abs_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) measureReal_nonneg)) (norm_nonneg w))

private noncomputable def cesaroInnerRightSubmodule {Z : Type*} [MeasurableSpace Z] {R : Z → Z}
    {ρ : Measure Z} [IsFiniteMeasure ρ] (hR : MeasurePreserving R ρ ρ) (u₀ : Lp ℝ 2 ρ) :
    Submodule ℝ (Lp ℝ 2 ρ) where
  carrier := {w : Lp ℝ 2 ρ |
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        ⟪(Lp.compMeasurePreserving R hR)^[k] u₀, w⟫_ℝ * ρ.real Set.univ)
      atTop (𝓝 ((∫ z, u₀ z ∂ρ) * ∫ z, w z ∂ρ))}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, inner_zero_right, zero_mul, Finset.sum_const_zero,
      mul_zero, integral_congr_ae (Lp.coeFn_zero ℝ 2 ρ), Pi.zero_def, integral_zero]
    exact tendsto_const_nhds
  add_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
    simp only [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
    have hadd_sum (n : ℕ) :
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            ⟪(Lp.compMeasurePreserving R hR)^[k] u₀, w₁ + w₂⟫_ℝ * ρ.real Set.univ =
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              ⟪(Lp.compMeasurePreserving R hR)^[k] u₀, w₁⟫_ℝ * ρ.real Set.univ) +
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              ⟪(Lp.compMeasurePreserving R hR)^[k] u₀, w₂⟫_ℝ * ρ.real Set.univ) := by
      simp_rw [inner_add_right, add_mul, Finset.sum_add_distrib, mul_add]
    have hadd_int : (∫ z, u₀ z ∂ρ) * ∫ z, (w₁ + w₂) z ∂ρ =
        (∫ z, u₀ z ∂ρ) * (∫ z, w₁ z ∂ρ) + (∫ z, u₀ z ∂ρ) * ∫ z, w₂ z ∂ρ := by
      rw [integral_congr_ae (Lp.coeFn_add w₁ w₂),
        integral_add' ((Lp.memLp w₁).integrable one_le_two)
          ((Lp.memLp w₂).integrable one_le_two), mul_add]
    simp_rw [hadd_sum, hadd_int]
    exact hw₁.add hw₂
  smul_mem' := fun c {w} hw ↦ by
    simp only [Set.mem_ofPred_eq] at hw ⊢
    have hsmul_sum (n : ℕ) :
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            ⟪(Lp.compMeasurePreserving R hR)^[k] u₀, c • w⟫_ℝ * ρ.real Set.univ =
          c * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              ⟪(Lp.compMeasurePreserving R hR)^[k] u₀, w⟫_ℝ * ρ.real Set.univ) := by
      simp_rw [real_inner_smul_right, mul_assoc, ← Finset.mul_sum]; ring
    have hsmul_int : (∫ z, u₀ z ∂ρ) * ∫ z, (c • w) z ∂ρ =
        c * ((∫ z, u₀ z ∂ρ) * ∫ z, w z ∂ρ) := by
      rw [integral_congr_ae (Lp.coeFn_smul c w)]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
      ring
    simp_rw [hsmul_sum, hsmul_int]
    exact hw.const_mul c

private noncomputable def cesaroInnerLeftSubmodule {Z : Type*} [MeasurableSpace Z] {R : Z → Z}
    {ρ : Measure Z} [IsFiniteMeasure ρ] (hR : MeasurePreserving R ρ ρ) (v₀ : Lp ℝ 2 ρ) :
    Submodule ℝ (Lp ℝ 2 ρ) where
  carrier := {w : Lp ℝ 2 ρ |
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        ⟪(Lp.compMeasurePreserving R hR)^[k] w, v₀⟫_ℝ * ρ.real Set.univ)
      atTop (𝓝 ((∫ z, w z ∂ρ) * ∫ z, v₀ z ∂ρ))}
  zero_mem' := by
    have h0 (k : ℕ) : (Lp.compMeasurePreserving R hR)^[k] (0 : Lp ℝ 2 ρ) = 0 := by
      rw [Lp.compMeasurePreserving_iterate hR k]; simp
    simp only [Set.mem_ofPred_eq, h0, inner_zero_left, zero_mul, Finset.sum_const_zero,
      mul_zero, integral_congr_ae (Lp.coeFn_zero ℝ 2 ρ), Pi.zero_def, integral_zero]
    exact tendsto_const_nhds
  add_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
    simp only [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
    have hadd_sum (n : ℕ) :
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            ⟪(Lp.compMeasurePreserving R hR)^[k] (w₁ + w₂), v₀⟫_ℝ * ρ.real Set.univ =
          ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              ⟪(Lp.compMeasurePreserving R hR)^[k] w₁, v₀⟫_ℝ * ρ.real Set.univ) +
            ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              ⟪(Lp.compMeasurePreserving R hR)^[k] w₂, v₀⟫_ℝ * ρ.real Set.univ) := by
      have hk (k : ℕ) :
          ⟪(Lp.compMeasurePreserving R hR)^[k] (w₁ + w₂), v₀⟫_ℝ * ρ.real Set.univ =
            ⟪(Lp.compMeasurePreserving R hR)^[k] w₁, v₀⟫_ℝ * ρ.real Set.univ +
              ⟪(Lp.compMeasurePreserving R hR)^[k] w₂, v₀⟫_ℝ * ρ.real Set.univ := by
        rw [Lp.compMeasurePreserving_iterate hR k, map_add, inner_add_left, add_mul]
      simp_rw [hk, Finset.sum_add_distrib, mul_add]
    have hadd_int : (∫ z, (w₁ + w₂) z ∂ρ) * ∫ z, v₀ z ∂ρ =
        (∫ z, w₁ z ∂ρ) * (∫ z, v₀ z ∂ρ) + (∫ z, w₂ z ∂ρ) * ∫ z, v₀ z ∂ρ := by
      rw [integral_congr_ae (Lp.coeFn_add w₁ w₂),
        integral_add' ((Lp.memLp w₁).integrable one_le_two)
          ((Lp.memLp w₂).integrable one_le_two), add_mul]
    simp_rw [hadd_sum, hadd_int]
    exact hw₁.add hw₂
  smul_mem' := fun c {w} hw ↦ by
    simp only [Set.mem_ofPred_eq] at hw ⊢
    have hsmul_sum (n : ℕ) :
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            ⟪(Lp.compMeasurePreserving R hR)^[k] (c • w), v₀⟫_ℝ * ρ.real Set.univ =
          c * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
              ⟪(Lp.compMeasurePreserving R hR)^[k] w, v₀⟫_ℝ * ρ.real Set.univ) := by
      have hk (k : ℕ) :
          ⟪(Lp.compMeasurePreserving R hR)^[k] (c • w), v₀⟫_ℝ * ρ.real Set.univ =
            c * (⟪(Lp.compMeasurePreserving R hR)^[k] w, v₀⟫_ℝ * ρ.real Set.univ) := by
        have hlin : (Lp.compMeasurePreserving R hR)^[k] (c • w) =
            c • (Lp.compMeasurePreserving R hR)^[k] w := by
          rw [Lp.compMeasurePreserving_iterate hR k]
          exact (Lp.compMeasurePreservingₗᵢ ℝ (R^[k]) (hR.iterate k)).map_smul c w
        rw [hlin, real_inner_smul_left, mul_assoc]
      simp_rw [hk, ← Finset.mul_sum]; ring
    have hsmul_int : (∫ z, (c • w) z ∂ρ) * ∫ z, v₀ z ∂ρ =
        c * ((∫ z, w z ∂ρ) * ∫ z, v₀ z ∂ρ) := by
      rw [integral_congr_ae (Lp.coeFn_smul c w)]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
      ring
    simp_rw [hsmul_sum, hsmul_int]
    exact hw.const_mul c

private lemma tendsto_cesaro_rect_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hT : IsWeaklyMixing T μ) (hS : Ergodic S ν)
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    let hTS := hT.measurePreserving.prod hS.toMeasurePreserving
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        ⟪(Lp.compMeasurePreserving (Prod.map T S) hTS)^[k]
          (indicatorConstLp 2 (hA₁.prod hB₁) (measure_ne_top (μ.prod ν) _) (1 : ℝ)),
          indicatorConstLp 2 (hA₂.prod hB₂) (measure_ne_top (μ.prod ν) _) (1 : ℝ)⟫_ℝ *
            (μ.prod ν).real Set.univ)
      atTop
      (𝓝 ((∫ z, (indicatorConstLp 2 (hA₁.prod hB₁) (measure_ne_top (μ.prod ν) _) (1 : ℝ)) z
          ∂(μ.prod ν)) *
        ∫ z, (indicatorConstLp 2 (hA₂.prod hB₂) (measure_ne_top (μ.prod ν) _) (1 : ℝ)) z
          ∂(μ.prod ν))) := by
  set hTS := hT.measurePreserving.prod hS.toMeasurePreserving
  have hterm (k : ℕ) :
      ⟪(Lp.compMeasurePreserving (Prod.map T S) hTS)^[k]
        (indicatorConstLp 2 (hA₁.prod hB₁) (measure_ne_top (μ.prod ν) _) (1 : ℝ)),
        indicatorConstLp 2 (hA₂.prod hB₂) (measure_ne_top (μ.prod ν) _) (1 : ℝ)⟫_ℝ *
          (μ.prod ν).real Set.univ =
      (μ.real (T^[k] ⁻¹' A₁ ∩ A₂) * μ.real Set.univ) *
        (ν.real (S^[k] ⁻¹' B₁ ∩ B₂) * ν.real Set.univ) := by
    rw [Lp.compMeasurePreserving_iterate hTS k,
      compMeasurePreserving_indicatorConstLp_real (hTS.iterate k) (hA₁.prod hB₁) _ 1,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
        ((hTS.iterate k).measurable (hA₁.prod hB₁)) (hA₂.prod hB₂)]
    exact measureReal_prod_preimage_inter A₁ A₂ B₁ B₂ k
  have hlim :
      (∫ z, (indicatorConstLp 2 (hA₁.prod hB₁) (measure_ne_top (μ.prod ν) _) (1 : ℝ)) z
          ∂(μ.prod ν)) *
        ∫ z, (indicatorConstLp 2 (hA₂.prod hB₂) (measure_ne_top (μ.prod ν) _) (1 : ℝ)) z
          ∂(μ.prod ν) =
      (μ.real A₁ * μ.real A₂) * (ν.real B₁ * ν.real B₂) := by
    rw [integral_indicatorConstLp (hA₁.prod hB₁) _ (1 : ℝ),
      integral_indicatorConstLp (hA₂.prod hB₂) _ (1 : ℝ)]
    simp only [smul_eq_mul, mul_one, measureReal_prod_prod]
    ring
  simp_rw [hterm, hlim]
  refine tendsto_cesaro_mul_of_cesaro_abs_sub (M := (ν.real Set.univ) ^ 2)
    (fun k ↦ ?_) (hT.tendsto_cesaro_abs_sub hA₁ hA₂)
    ((hS.toMeasurePreserving.ergodic_iff_tendsto_cesaro_measureReal_inter.mp hS)
      B₁ B₂ hB₁ hB₂)
  rw [abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg), sq]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) measureReal_nonneg

/-- **Weak mixing times ergodic equals ergodic.** If `T` is weakly mixing on `(X, μ)` and `S` is
ergodic on a finite measure space `(Y, ν)`, then `Prod.map T S` is ergodic with respect to
`μ.prod ν`. -/
theorem IsWeaklyMixing.ergodic_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure ν]
    (hT : IsWeaklyMixing T μ) (hS : Ergodic S ν) :
    Ergodic (Prod.map T S) (μ.prod ν) := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  have hTS : MeasurePreserving (Prod.map T S) (μ.prod ν) (μ.prod ν) :=
    hT.measurePreserving.prod hS.toMeasurePreserving
  let ρ : Measure (X × Y) := μ.prod ν
  have hrect_any (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B)
      (w : Lp ℝ 2 ρ) :
      w ∈ cesaroInnerRightSubmodule hTS
        (indicatorConstLp 2 (hA.prod hB) (measure_ne_top ρ _) (1 : ℝ)) := by
    have htop := indicatorConstLp_mem_closed_submodule_prod
      (cesaroInnerRightSubmodule hTS
        (indicatorConstLp 2 (hA.prod hB) (measure_ne_top ρ _) (1 : ℝ)))
      (isClosed_cesaro_inner_right hTS _)
      (fun _ _ hA₂ hB₂ ↦ tendsto_cesaro_rect_prod hT hS hA hA₂ hB hB₂)
    exact htop.symm ▸ Submodule.mem_top
  have hces_inner (u v : Lp ℝ 2 ρ) : u ∈ cesaroInnerLeftSubmodule hTS v := by
    have htop := indicatorConstLp_mem_closed_submodule_prod
      (cesaroInnerLeftSubmodule hTS v)
      (isClosed_cesaro_inner_left hTS v)
      (fun A B hA hB ↦ hrect_any A B hA hB v)
    exact htop.symm ▸ Submodule.mem_top
  refine hTS.ergodic_iff_tendsto_cesaro_measureReal_inter.mpr fun E F hE hF ↦ ?_
  let u : Lp ℝ 2 ρ := indicatorConstLp 2 hE (measure_ne_top ρ E) (1 : ℝ)
  let v : Lp ℝ 2 ρ := indicatorConstLp 2 hF (measure_ne_top ρ F) (1 : ℝ)
  have hterm (k : ℕ) :
      ⟪(Lp.compMeasurePreserving (Prod.map T S) hTS)^[k] u, v⟫_ℝ =
        ρ.real ((Prod.map T S)^[k] ⁻¹' E ∩ F) := by
    dsimp [u, v]
    rw [Lp.compMeasurePreserving_iterate hTS k,
      compMeasurePreserving_indicatorConstLp_real (hTS.iterate k) hE (measure_ne_top ρ E) 1,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one ((hTS.iterate k).measurable hE) hF]
  have hu : ∫ z, u z ∂ρ = ρ.real E := by
    simpa only [u, smul_eq_mul, mul_one] using
      integral_indicatorConstLp hE (measure_ne_top ρ E) (1 : ℝ)
  have hv : ∫ z, v z ∂ρ = ρ.real F := by
    simpa only [v, smul_eq_mul, mul_one] using
      integral_indicatorConstLp hF (measure_ne_top ρ F) (1 : ℝ)
  have hces : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        ⟪(Lp.compMeasurePreserving (Prod.map T S) hTS)^[k] u, v⟫_ℝ * ρ.real Set.univ)
      atTop (𝓝 ((∫ z, u z ∂ρ) * ∫ z, v z ∂ρ)) := hces_inner u v
  simpa only [hterm, hu, hv] using hces

/-- Symmetric form of `IsWeaklyMixing.ergodic_prod`: the Cartesian product of an ergodic finite
measure system with a weakly mixing system is ergodic. -/
theorem Ergodic.ergodic_prod_of_isWeaklyMixing {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ]
    (hT : Ergodic T μ) (hS : IsWeaklyMixing S ν) :
    Ergodic (Prod.map T S) (μ.prod ν) := by
  have : IsFiniteMeasure ν := hS.isFiniteMeasure
  have hST : Ergodic (Prod.map S T) (ν.prod μ) := hS.ergodic_prod hT
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : Y × X → X × Y) (ν.prod μ) (μ.prod ν) :=
    Measure.measurePreserving_swap
  exact hswap.ergodic_of_ae_semiconj hST (hT.toMeasurePreserving.prod hS.measurePreserving)
    EventuallyEq.rfl

/-- **Product ergodicity criterion from diagonal-square ergodicity.** If `Prod.map T T` is ergodic
on `(X × X, μ.prod μ)` for a finite measure space `(X, μ)`, then `Prod.map T S` is ergodic on
`(X × Y, μ.prod ν)` for every ergodic transformation `S` of a finite measure space `(Y, ν)`. -/
theorem MeasurePreserving.ergodic_prod_of_ergodic_prod_self {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hT : MeasurePreserving T μ μ) (hTT : Ergodic (Prod.map T T) (μ.prod μ))
    (hS : Ergodic S ν) :
    Ergodic (Prod.map T S) (μ.prod ν) :=
  (hT.isWeaklyMixing_iff_ergodic_prod_self.mpr hTT).ergodic_prod hS

end WeakMixingProdErgodic

/-! ### 2. Finite Cartesian powers of mixing and ergodic systems -/

section FinitePowers

private lemma eq_empty_or_univ_of_subsingleton {α : Type*} [Subsingleton α] (s : Set α) :
    s = ∅ ∨ s = Set.univ := by
  by_cases h : s.Nonempty
  · rcases h with ⟨x, hx⟩
    exact Or.inr (Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)

private lemma isStronglyMixing_pi_fin :
    ∀ (k : ℕ) {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)]
      {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)},
      (∀ i, IsStronglyMixing (T i) (μ i)) →
      IsStronglyMixing (fun (x : ∀ i : Fin k, X i) i ↦ T i (x i)) (Measure.pi μ)
  | 0, X, _, T, μ, _ => by
    have : ∀ i : Fin 0, IsFiniteMeasure (μ i) := fun i ↦ Fin.elim0 i
    have hmp : MeasurePreserving (fun (x : ∀ i : Fin 0, X i) i ↦ T i (x i))
        (Measure.pi μ) (Measure.pi μ) := by
      have heq : (fun (x : ∀ i : Fin 0, X i) i ↦ T i (x i)) = id := by
        ext x i; exact Fin.elim0 i
      rw [heq]
      exact MeasurePreserving.id _
    refine isStronglyMixing_iff.mpr ⟨inferInstance, hmp, fun A B _ _ ↦ ?_⟩
    have hiter (n : ℕ) : (fun (x : ∀ i : Fin 0, X i) i ↦ T i (x i))^[n] = id := by
      have heq : (fun (x : ∀ i : Fin 0, X i) i ↦ T i (x i)) = id := by
        ext x i; exact Fin.elim0 i
      rw [heq, iterate_id]
    simp_rw [hiter, preimage_id]
    rcases eq_empty_or_univ_of_subsingleton A with rfl | rfl
    · simp only [empty_inter, measureReal_empty, zero_mul]
      exact tendsto_const_nhds
    · simp only [univ_inter, mul_comm]
      exact tendsto_const_nhds
  | k + 1, X, _, T, μ, hT => by
    have : ∀ i, IsFiniteMeasure (μ i) := fun i ↦ (hT i).isFiniteMeasure
    have ih := isStronglyMixing_pi_fin k (X := fun j : Fin k ↦ X ((0 : Fin (k + 1)).succAbove j))
      (T := fun j ↦ T ((0 : Fin (k + 1)).succAbove j))
      (μ := fun j ↦ μ ((0 : Fin (k + 1)).succAbove j))
      (fun j ↦ hT ((0 : Fin (k + 1)).succAbove j))
    have hprod := (hT 0).prod ih
    have he := (measurePreserving_piFinSuccAbove μ (0 : Fin (k + 1))).symm
    have hsemi : Function.Semiconj (MeasurableEquiv.piFinSuccAbove X (0 : Fin (k + 1))).symm
        (Prod.map (T 0) (fun (x : ∀ j : Fin k, X ((0 : Fin (k + 1)).succAbove j)) j ↦
          T ((0 : Fin (k + 1)).succAbove j) (x j)))
        (fun (x : ∀ i : Fin (k + 1), X i) i ↦ T i (x i)) := by
      intro ⟨x₀, xs⟩
      ext i
      change (0 : Fin (k + 1)).insertNth (T 0 x₀)
          (fun j ↦ T ((0 : Fin (k + 1)).succAbove j) (xs j)) i =
        T i ((0 : Fin (k + 1)).insertNth x₀ xs i)
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      · have hj : j.succ = (0 : Fin (k + 1)).succAbove j := by simp
        rw [hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    have hmeas : Measurable (fun (x : ∀ i : Fin (k + 1), X i) i ↦ T i (x i)) :=
      Measurable.of_eval fun i ↦ (hT i).measurePreserving.measurable.comp (measurable_pi_apply i)
    exact he.isStronglyMixing_of_semiconj hprod hmeas hsemi

private lemma isWeaklyMixing_pi_fin :
    ∀ (k : ℕ) {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)]
      {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)},
      (∀ i, IsWeaklyMixing (T i) (μ i)) →
      IsWeaklyMixing (fun (x : ∀ i : Fin k, X i) i ↦ T i (x i)) (Measure.pi μ)
  | 0, X, _, T, μ, _ => by
    have : ∀ i : Fin 0, IsFiniteMeasure (μ i) := fun i ↦ Fin.elim0 i
    have hmp : MeasurePreserving (fun (x : ∀ i : Fin 0, X i) i ↦ T i (x i))
        (Measure.pi μ) (Measure.pi μ) := by
      have heq : (fun (x : ∀ i : Fin 0, X i) i ↦ T i (x i)) = id := by
        ext x i; exact Fin.elim0 i
      rw [heq]
      exact MeasurePreserving.id _
    refine isWeaklyMixing_iff.mpr ⟨inferInstance, hmp, fun A B _ _ ↦ ?_⟩
    have hiter (n : ℕ) : (fun (x : ∀ i : Fin 0, X i) i ↦ T i (x i))^[n] = id := by
      have heq : (fun (x : ∀ i : Fin 0, X i) i ↦ T i (x i)) = id := by
        ext x i; exact Fin.elim0 i
      rw [heq, iterate_id]
    simp_rw [hiter, preimage_id]
    rcases eq_empty_or_univ_of_subsingleton A with rfl | rfl
    · simp only [empty_inter, measureReal_empty, zero_mul, sub_self, abs_zero,
        Finset.sum_const_zero, mul_zero]
      exact tendsto_const_nhds
    · simp only [univ_inter, mul_comm, sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
      exact tendsto_const_nhds
  | k + 1, X, _, T, μ, hT => by
    have : ∀ i, IsFiniteMeasure (μ i) := fun i ↦ (hT i).isFiniteMeasure
    have ih := isWeaklyMixing_pi_fin k (X := fun j : Fin k ↦ X ((0 : Fin (k + 1)).succAbove j))
      (T := fun j ↦ T ((0 : Fin (k + 1)).succAbove j))
      (μ := fun j ↦ μ ((0 : Fin (k + 1)).succAbove j))
      (fun j ↦ hT ((0 : Fin (k + 1)).succAbove j))
    have hprod := (hT 0).prod ih
    have he := (measurePreserving_piFinSuccAbove μ (0 : Fin (k + 1))).symm
    have hsemi : Function.Semiconj (MeasurableEquiv.piFinSuccAbove X (0 : Fin (k + 1))).symm
        (Prod.map (T 0) (fun (x : ∀ j : Fin k, X ((0 : Fin (k + 1)).succAbove j)) j ↦
          T ((0 : Fin (k + 1)).succAbove j) (x j)))
        (fun (x : ∀ i : Fin (k + 1), X i) i ↦ T i (x i)) := by
      intro ⟨x₀, xs⟩
      ext i
      change (0 : Fin (k + 1)).insertNth (T 0 x₀)
          (fun j ↦ T ((0 : Fin (k + 1)).succAbove j) (xs j)) i =
        T i ((0 : Fin (k + 1)).insertNth x₀ xs i)
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      · have hj : j.succ = (0 : Fin (k + 1)).succAbove j := by simp
        rw [hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    have hmeas : Measurable (fun (x : ∀ i : Fin (k + 1), X i) i ↦ T i (x i)) :=
      Measurable.of_eval fun i ↦ (hT i).measurePreserving.measurable.comp (measurable_pi_apply i)
    exact he.isWeaklyMixing_of_semiconj hprod hmeas hsemi

/-- Any finite Cartesian product of strongly mixing transformations (over a heterogeneous indexed
family of finite measure spaces) is strongly mixing. -/
theorem isStronglyMixing_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)}
    (hT : ∀ i, IsStronglyMixing (T i) (μ i)) :
    IsStronglyMixing (fun (x : ∀ i, X i) i ↦ T i (x i)) (Measure.pi μ) := by
  have : ∀ i, IsFiniteMeasure (μ i) := fun i ↦ (hT i).isFiniteMeasure
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfin := isStronglyMixing_pi_fin (Fintype.card ι) (X := fun j ↦ X (e j))
    (T := fun j ↦ T (e j)) (μ := fun j ↦ μ (e j)) (fun j ↦ hT (e j))
  have he := measurePreserving_piCongrLeft μ e
  have hsemi : Function.Semiconj (MeasurableEquiv.piCongrLeft X e)
      (fun (x : ∀ j, X (e j)) j ↦ T (e j) (x j))
      (fun (x : ∀ i, X i) i ↦ T i (x i)) := by
    intro x
    ext i
    rw [← e.apply_symm_apply i]
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hmeas : Measurable (fun (x : ∀ i, X i) i ↦ T i (x i)) :=
    Measurable.of_eval fun i ↦ (hT i).measurePreserving.measurable.comp (measurable_pi_apply i)
  exact he.isStronglyMixing_of_semiconj hfin hmeas hsemi

/-- Any finite Cartesian product of weakly mixing transformations (over a heterogeneous indexed
family of finite measure spaces) is weakly mixing. -/
theorem isWeaklyMixing_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)}
    (hT : ∀ i, IsWeaklyMixing (T i) (μ i)) :
    IsWeaklyMixing (fun (x : ∀ i, X i) i ↦ T i (x i)) (Measure.pi μ) := by
  have : ∀ i, IsFiniteMeasure (μ i) := fun i ↦ (hT i).isFiniteMeasure
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfin := isWeaklyMixing_pi_fin (Fintype.card ι) (X := fun j ↦ X (e j))
    (T := fun j ↦ T (e j)) (μ := fun j ↦ μ (e j)) (fun j ↦ hT (e j))
  have he := measurePreserving_piCongrLeft μ e
  have hsemi : Function.Semiconj (MeasurableEquiv.piCongrLeft X e)
      (fun (x : ∀ j, X (e j)) j ↦ T (e j) (x j))
      (fun (x : ∀ i, X i) i ↦ T i (x i)) := by
    intro x
    ext i
    rw [← e.apply_symm_apply i]
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hmeas : Measurable (fun (x : ∀ i, X i) i ↦ T i (x i)) :=
    Measurable.of_eval fun i ↦ (hT i).measurePreserving.measurable.comp (measurable_pi_apply i)
  exact he.isWeaklyMixing_of_semiconj hfin hmeas hsemi

/-- Any finite Cartesian product of weakly mixing transformations (over a heterogeneous indexed
family of finite measure spaces) is ergodic. -/
theorem ergodic_pi_of_isWeaklyMixing {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {T : ∀ i, X i → X i} {μ : ∀ i, Measure (X i)}
    (hT : ∀ i, IsWeaklyMixing (T i) (μ i)) :
    Ergodic (fun (x : ∀ i, X i) i ↦ T i (x i)) (Measure.pi μ) :=
  (isWeaklyMixing_pi hT).ergodic

/-- Any finite Cartesian power of a strongly mixing transformation is strongly mixing. -/
theorem IsStronglyMixing.pi {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (hT : IsStronglyMixing T μ) :
    IsStronglyMixing (fun (x : ι → X) i ↦ T (x i)) (Measure.pi fun _ : ι ↦ μ) :=
  isStronglyMixing_pi fun _ ↦ hT

/-- Any finite Cartesian power of a weakly mixing transformation is weakly mixing. -/
theorem IsWeaklyMixing.pi {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (hT : IsWeaklyMixing T μ) :
    IsWeaklyMixing (fun (x : ι → X) i ↦ T (x i)) (Measure.pi fun _ : ι ↦ μ) :=
  isWeaklyMixing_pi fun _ ↦ hT

/-- Any finite Cartesian power of a weakly mixing transformation is ergodic. -/
theorem IsWeaklyMixing.ergodic_pi {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (hT : IsWeaklyMixing T μ) :
    Ergodic (fun (x : ι → X) i ↦ T (x i)) (Measure.pi fun _ : ι ↦ μ) :=
  ergodic_pi_of_isWeaklyMixing fun _ ↦ hT

/-- If the Cartesian square `Prod.map T T` is ergodic on a finite measure space `(X, μ)`, then
every finite Cartesian power of `T` is ergodic. -/
theorem MeasurePreserving.ergodic_pi_of_ergodic_prod_self {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hTT : Ergodic (Prod.map T T) (μ.prod μ)) :
    Ergodic (fun (x : ι → X) i ↦ T (x i)) (Measure.pi fun _ : ι ↦ μ) :=
  (hT.isWeaklyMixing_iff_ergodic_prod_self.mpr hTT).ergodic_pi

private lemma ergodic_prod_self_of_ergodic_pi_fin {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {k : ℕ} (hk : 2 ≤ k)
    (hk_erg : Ergodic (fun (x : Fin k → X) i ↦ T (x i)) (Measure.pi fun _ : Fin k ↦ μ)) :
    Ergodic (Prod.map T T) (μ.prod μ) := by
  by_cases hμ : μ = 0
  · subst hμ
    refine Ergodic.of_preimage_eq (hT.prod hT) fun E _ _ ↦ ?_
    rw [Measure.prod_zero]
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (by simp))
  have hμ_ne_zero : μ Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hμ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hfin2_mp : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ ↦ X))
      (Measure.pi fun _ : Fin 2 ↦ μ) (μ.prod μ) := by
    have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ μ) 0
    have h2 := (MeasurePreserving.id μ).prod (measurePreserving_piUnique (fun _ : Fin 1 ↦ μ))
    have hcomp := h2.comp h1
    have hfun : (Prod.map id (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ X)) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ X) 0) =
        MeasurableEquiv.piFinTwo (fun _ ↦ X) := by
      ext x <;> rfl
    rwa [hfun] at hcomp
  let eSplit : (Fin (2 + m) → X) ≃ᵐ (X × X) × (Fin m → X) :=
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (2 + m) ↦ X) finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin m ↦ X))).trans
      ((MeasurableEquiv.piFinTwo (fun _ ↦ X)).prodCongr (MeasurableEquiv.refl (Fin m → X)))
  have heSplit : MeasurePreserving eSplit (Measure.pi fun _ : Fin (2 + m) ↦ μ)
      ((μ.prod μ).prod (Measure.pi fun _ : Fin m ↦ μ)) := by
    have h1 := (measurePreserving_piCongrLeft (fun _ : Fin (2 + m) ↦ μ) finSumFinEquiv).symm
    have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin m ↦ μ)
    have h3 := hfin2_mp.prod (MeasurePreserving.id (Measure.pi fun _ : Fin m ↦ μ))
    exact (h3.comp h2).comp h1
  have hsemi : (eSplit : (Fin (2 + m) → X) → (X × X) × (Fin m → X)) ∘
      (fun (x : Fin (2 + m) → X) i ↦ T (x i)) =
      (Prod.map (Prod.map T T) (fun (y : Fin m → X) j ↦ T (y j))) ∘ eSplit := by
    ext x <;> rfl
  have hsplit_mp : MeasurePreserving (Prod.map (Prod.map T T) (fun (y : Fin m → X) j ↦ T (y j)))
      ((μ.prod μ).prod (Measure.pi fun _ : Fin m ↦ μ))
      ((μ.prod μ).prod (Measure.pi fun _ : Fin m ↦ μ)) := by
    have hmeas_m : Measurable (fun (y : Fin m → X) j ↦ T (y j)) :=
      Measurable.of_eval fun j ↦ hT.measurable.comp (measurable_pi_apply j)
    exact heSplit.of_semiconj hk_erg.toMeasurePreserving (fun x ↦ congrFun hsemi x)
      ((hT.measurable.prodMap hT.measurable).prodMap hmeas_m)
  have hsplit_erg : Ergodic (Prod.map (Prod.map T T) (fun (y : Fin m → X) j ↦ T (y j)))
      ((μ.prod μ).prod (Measure.pi fun _ : Fin m ↦ μ)) :=
    heSplit.ergodic_of_ae_semiconj hk_erg hsplit_mp (EventuallyEq.of_eq hsemi)
  refine Ergodic.of_preimage_eq (hT.prod hT) fun E hE hinv ↦ ?_
  have hrect_meas : MeasurableSet (E ×ˢ (Set.univ : Set (Fin m → X))) := hE.prod MeasurableSet.univ
  have hrect_inv : (Prod.map (Prod.map T T) (fun (y : Fin m → X) j ↦ T (y j))) ⁻¹'
      (E ×ˢ (Set.univ : Set (Fin m → X))) = E ×ˢ Set.univ := by
    ext ⟨p, y⟩
    simp only [mem_preimage, Prod.map_apply, mem_prod, mem_univ, and_true]
    exact Eq.to_iff (congrArg (p ∈ ·) hinv)
  have hrect_compl : (E ×ˢ (Set.univ : Set (Fin m → X)))ᶜ = Eᶜ ×ˢ Set.univ := by
    ext ⟨p, y⟩; simp [mem_prod]
  have hm_univ : (Measure.pi fun _ : Fin m ↦ μ) Set.univ ≠ 0 := by
    rw [Measure.pi_univ]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hμ_ne_zero
  rcases hsplit_erg.measure_self_or_compl_eq_zero hrect_meas.nullMeasurableSet
      (by rw [hrect_inv]) with h0 | hc0
  · rw [Measure.prod_prod, mul_eq_zero] at h0
    exact eventuallyEmptyOrUniv_iff.mpr
      (Or.inr (ae_iff.mpr (by simpa using h0.resolve_right hm_univ)))
  · rw [hrect_compl, Measure.prod_prod, mul_eq_zero] at hc0
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr (hc0.resolve_right hm_univ)))

/-- For every `k ≥ 2`, ergodicity of the `k`-fold Cartesian power of `T` is equivalent to
ergodicity of the Cartesian square `Prod.map T T`. -/
theorem MeasurePreserving.ergodic_pi_iff_ergodic_prod_self {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    {k : ℕ} (hk : 2 ≤ k) :
    Ergodic (fun (x : Fin k → X) i ↦ T (x i)) (Measure.pi fun _ : Fin k ↦ μ) ↔
      Ergodic (Prod.map T T) (μ.prod μ) :=
  ⟨ergodic_prod_self_of_ergodic_pi_fin hT hk, hT.ergodic_pi_of_ergodic_prod_self⟩

/-- **Product ergodicity characterization (`List.TFAE` form).** For a measure-preserving
transformation `T` of a finite measure space `(X, μ)`, the following are equivalent:
1. `IsWeaklyMixing T μ`;
2. `Ergodic (Prod.map T T) (μ.prod μ)`;
3. `∀ (Y : Type _) [MeasurableSpace Y] (S : Y → Y) (ν : Measure Y) [IsFiniteMeasure ν],
    Ergodic S ν → Ergodic (Prod.map T S) (μ.prod ν)`;
4. `∀ k : ℕ, Ergodic (fun (x : Fin k → X) i ↦ T (x i)) (Measure.pi fun _ : Fin k ↦ μ)`;
5. `∃ k : ℕ, 2 ≤ k ∧ Ergodic (fun (x : Fin k → X) i ↦ T (x i)) (Measure.pi fun _ : Fin k ↦ μ)`. -/
theorem MeasurePreserving.ergodic_pi_tfae {X : Type u} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) :
    List.TFAE
      [IsWeaklyMixing T μ,
       Ergodic (Prod.map T T) (μ.prod μ),
       ∀ (Y : Type u) [MeasurableSpace Y] (S : Y → Y) (ν : Measure Y) [IsFiniteMeasure ν],
         Ergodic S ν → Ergodic (Prod.map T S) (μ.prod ν),
       ∀ k : ℕ, Ergodic (fun (x : Fin k → X) i ↦ T (x i)) (Measure.pi fun _ : Fin k ↦ μ),
       ∃ k : ℕ, 2 ≤ k ∧
         Ergodic (fun (x : Fin k → X) i ↦ T (x i)) (Measure.pi fun _ : Fin k ↦ μ)] := by
  tfae_have 1 → 2 := fun h ↦ (h.prod h).ergodic
  tfae_have 2 → 3 := fun hTT _ _ _ _ _ hS ↦ hT.ergodic_prod_of_ergodic_prod_self hTT hS
  tfae_have 3 → 4 := by
    intro hall
    have hTT : Ergodic (Prod.map T T) (μ.prod μ) := by
      have h1 : Ergodic (Prod.map T (id : PUnit → PUnit)) (μ.prod (Measure.dirac PUnit.unit)) :=
        hall PUnit id (Measure.dirac PUnit.unit)
          (Ergodic.of_preimage_eq (MeasurePreserving.id _) fun s _ _ ↦ by
            rcases eq_empty_or_univ_of_subsingleton s with rfl | rfl
            · exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (Eventually.of_forall notMem_empty))
            · exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (Eventually.of_forall mem_univ)))
      have hT_erg : Ergodic T μ := by
        have hproj : MeasurePreserving (Prod.fst : X × PUnit → X)
            (μ.prod (Measure.dirac PUnit.unit)) μ := by
          simpa only [Measure.map_fst_prod, measure_univ, one_smul] using
            MeasurePreserving.mk measurable_fst (by simp [Measure.map_fst_prod])
        exact hproj.ergodic_of_ae_semiconj h1 hT EventuallyEq.rfl
      exact hall X T μ hT_erg
    intro k
    exact hT.ergodic_pi_of_ergodic_prod_self hTT
  tfae_have 4 → 5 := fun hall ↦ ⟨2, le_rfl, hall 2⟩
  tfae_have 5 → 1 := by
    rintro ⟨k, hk, hk_erg⟩
    exact hT.isWeaklyMixing_iff_ergodic_prod_self.mpr
      (ergodic_prod_self_of_ergodic_pi_fin hT hk hk_erg)
  tfae_finish

end FinitePowers

/-! ### 3. Nontrivial separation witnesses -/

section Witnesses

/-- Positive witness: every finite Cartesian power of a one-sided Bernoulli shift over any
probability space `(α, μ)` is ergodic. -/
theorem ergodic_pi_shift_infinitePi_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) :
    Ergodic (fun (x : Fin k → ℕ → α) i ↦ (fun n ↦ x i (n + 1)))
      (Measure.pi fun _ : Fin k ↦ Measure.infinitePi fun _ : ℕ ↦ μ) :=
  (Measure.isWeaklyMixing_shift_infinitePi_const μ).ergodic_pi

/-- Concrete positive witness: every finite Cartesian power of the fair binary one-sided
Bernoulli shift on `ℕ → Bool` with `uniformBoolMeasure` is ergodic. -/
theorem ergodic_pi_shift_infinitePi_uniformBoolMeasure (k : ℕ) :
    Ergodic (fun (x : Fin k → ℕ → Bool) i ↦ (fun n ↦ x i (n + 1)))
      (Measure.pi fun _ : Fin k ↦ Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure) :=
  ergodic_pi_shift_infinitePi_const uniformBoolMeasure k

/-- Negative witness: `Bool.not` on `(Bool, uniformBoolMeasure)` is ergodic, yet its Cartesian
square `Prod.map Bool.not Bool.not` fails to be ergodic. -/
theorem not_ergodic_prod_self_not_uniformBoolMeasure :
    ¬ Ergodic (Prod.map Bool.not Bool.not) (uniformBoolMeasure.prod uniformBoolMeasure) :=
  mt measurePreserving_not_uniformBoolMeasure.isWeaklyMixing_iff_ergodic_prod_self.mpr
    not_isWeaklyMixing_not_uniformBoolMeasure

/-- Negative witness for higher Cartesian powers: for every `k ≥ 2`, the `k`-fold Cartesian power
of `Bool.not` on `(Bool, uniformBoolMeasure)` is not ergodic. -/
theorem not_ergodic_pi_not_uniformBoolMeasure {k : ℕ} (hk : 2 ≤ k) :
    ¬ Ergodic (fun (x : Fin k → Bool) i ↦ !(x i))
      (Measure.pi fun _ : Fin k ↦ uniformBoolMeasure) :=
  mt (measurePreserving_not_uniformBoolMeasure.ergodic_pi_iff_ergodic_prod_self hk).mp
    not_ergodic_prod_self_not_uniformBoolMeasure

end Witnesses

end MeasureTheory
