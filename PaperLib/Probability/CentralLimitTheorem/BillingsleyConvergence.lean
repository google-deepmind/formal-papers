module

public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Metrizable.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Independence.InfinitePi

/-!
# Double-Limit Weak Convergence and Hilbert-Gaussian Quadratic Forms

This module develops reusable probability-theoretic limit and Gaussian quadratic-form tools under
standard Lean axioms:

1. **Billingsley's converging-together (double-limit) theorem**:
   weak convergence of `(P i).map (Y i)` and `TendstoInDistribution Y l Z P P'` across varying
   probability spaces `(Ω i, P i)` on any pseudometric space `E` with measurable open sets, from
   approximating families `X m i` whose laws converge along `l` to `μₘ m` while `μₘ m → μ` and
   `X m i` approximates `Y i` uniformly in tail probability (plus the `L²` Markov specialization).
2. **Independent two-sample weak convergence in separable spaces**:
   joint distributional convergence `(X i, Y i) → (G₁, G₂)` under `IndepFun`, deterministic-scalar
   rescaling, and two-sample linear combinations `a i • X i + b i • Y i → α • G₁ + β • G₂` along
   arbitrary filters.
3. **Sign-aligned random eigenvector projection Slutsky theorems**:
   when unit vectors `v j` are estimated by random vectors `v_hat j i` up to random sign alignment
   `Real.sign ⟪v_hat j i ω, v j⟫_ℝ • v_hat j i ω → v j` in `(P i)`-probability, both unweighted and
   inverse-eigenvalue-weighted squared-projection sums of `Z_n i` converge in distribution to those
   of `Z`.
4. **Separable Hilbert-space Cramér–Wold and `L²`-tail tightness convergence**:
   weak convergence `X n →d Z` on a separable complete real Hilbert space `H` from one-dimensional
   inner-product convergence `⟪X n, u⟫_ℝ →d ⟪Z, u⟫_ℝ` for all `u : H` combined with asymptotically
   uniform `L²` Hilbert-basis tail smallness (and its `hilbertGaussian` tail-trace specialization).
5. **Hilbert-Gaussian Karhunen–Loève and chi-squared quadratic forms**:
   for a centered Hilbert-space Gaussian variable `Z` with `centeredCovarianceOperator μ = κ • C`,
   normalized finite eigenmode quadratic forms follow `TauCeti.Probability.chiSquaredMeasure q`,
   unnormalized finite sums match weighted standard-normal sums on `Measure.pi`, and `‖Z‖ ^ 2`
   matches the infinite Karhunen–Loève series `κ * ∑' j, η j * (z j) ^ 2` on `Measure.infinitePi`.
6. **Scale-sharpness and non-vacuity witnesses**:
   nontrivial rescaling `κ ≠ 1` strictly alters `chiSquaredMeasure k` (`k > 0`), instantiated by an
   active witness on `EuclideanSpace ℝ (Fin 2)` at `κ = 2 / 3`.

## Main declarations

* `MeasureTheory.ProbabilityMeasure.tendsto_map_of_double_limit`,
  `MeasureTheory.tendstoInDistribution_of_double_limit_map`,
  `MeasureTheory.tendstoInDistribution_of_double_limit`,
  `MeasureTheory.tendstoInDistribution_of_double_limit_l2`.
* `MeasureTheory.TendstoInDistribution.prodMk_of_indepFun`,
  `MeasureTheory.TendstoInDistribution.smul_of_tendsto`,
  `MeasureTheory.TendstoInDistribution.indep_linear_comb`.
* `MeasureTheory.sq_inner_eq_sq_inner_sign_smul`,
  `MeasureTheory.tendstoInDistribution_sum_sq_inner_of_sign_smul`,
  `MeasureTheory.tendstoInDistribution_sum_inv_mul_sq_inner_of_sign_smul`.
* `ProbabilityTheory.tendstoInDistribution_hilbert_of_inner_and_tail`,
  `ProbabilityTheory.integral_norm_sub_sum_repr_sq_eq_tsum`,
  `ProbabilityTheory.hasLaw_inner_hilbertGaussian_zero`,
  `ProbabilityTheory.tendsto_hilbertGaussian_of_tendsto_inner_and_tail_trace`.
* `ProbabilityTheory.hasLaw_sum_inv_mul_sq_inner_chiSquared_card`,
  `ProbabilityTheory.hasLaw_inv_mul_sum_inv_mul_sq_inner_chiSquared`,
  `ProbabilityTheory.identDistrib_sum_sq_inner_pi_stdGaussian`,
  `ProbabilityTheory.exists_iid_stdGaussian_hasLaw_sum_sq_inner`,
  `ProbabilityTheory.identDistrib_norm_sq_infinitePi_stdGaussian`,
  `ProbabilityTheory.hasLaw_norm_sq_map_infinitePi_stdGaussian`.
* `ProbabilityTheory.map_mul_chiSquaredMeasure_ne`,
  `ProbabilityTheory.exists_hilbertGaussian_chiSquared_euclidean2_witness`.

## References

* Daisuke Kurisu, *On the estimation of locally stationary functional time series*,
  arXiv:2105.11873 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityMeasure RealInnerProductSpace
  Topology

/-! ### 1. Billingsley's Converging-Together (Double-Limit) Theorem -/

namespace MeasureTheory

private lemma abs_integral_map_sub_le_of_lipschitz {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (x₀ : E) {U V : Ω → E} (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) {F : E → ℝ} {M : ℝ} (hF_bdd : ∀ x y, dist (F x) (F y) ≤ M)
    {L : ℝ≥0} (hF_lip : LipschitzWith L F) {ε : ℝ} (hε : 0 ≤ ε) :
    |∫ x, F x ∂(P.map V) - ∫ x, F x ∂(P.map U)| ≤
      (L : ℝ) * ε + M * P.real {ω | ε < dist (U ω) (V ω)} := by
  have hF_cont : Continuous F := hF_lip.continuous
  have h_int {W : Ω → E} (hW : AEMeasurable W P) : Integrable (fun ω ↦ F (W ω)) P :=
    Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hW).aestronglyMeasurable
      (‖F x₀‖ + M) (ae_of_all _ fun ω ↦ by
        simp only [Real.norm_eq_abs]
        linarith [Real.dist_eq (F (W ω)) (F x₀) ▸ hF_bdd (W ω) x₀,
          abs_sub_abs_le_abs_sub (F (W ω)) (F x₀)])
  have h_int_diff : Integrable (fun ω ↦ |F (V ω) - F (U ω)|) P :=
    ((h_int hV).sub (h_int hU)).norm
  let S : Set Ω := {ω | ε < dist (U ω) (V ω)}
  let A : Set Ω := toMeasurable P S
  have hA_meas : MeasurableSet A := measurableSet_toMeasurable P S
  have hSA : S ⊆ A := subset_toMeasurable P S
  have hA_real : P.real A = P.real S := congrArg ENNReal.toReal (measure_toMeasurable S)
  rw [integral_map hV hF_cont.aestronglyMeasurable, integral_map hU hF_cont.aestronglyMeasurable,
    ← integral_sub (h_int hV) (h_int hU), ← Real.norm_eq_abs]
  calc
    ‖∫ ω, F (V ω) - F (U ω) ∂P‖ ≤ ∫ ω, |F (V ω) - F (U ω)| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ F (V ω) - F (U ω))
    _ = (∫ ω in Aᶜ, |F (V ω) - F (U ω)| ∂P) + ∫ ω in A, |F (V ω) - F (U ω)| ∂P := by
      rw [add_comm]; exact (integral_add_compl hA_meas h_int_diff).symm
    _ ≤ (∫ _ in Aᶜ, ((L : ℝ) * ε) ∂P) + ∫ _ in A, M ∂P := by
      refine add_le_add
        (setIntegral_mono_on h_int_diff.integrableOn integrableOn_const hA_meas.compl fun ω hω ↦ ?_)
        (setIntegral_mono h_int_diff.integrableOn integrableOn_const fun ω ↦ by
          simpa only [Real.dist_eq] using hF_bdd (V ω) (U ω))
      have hle : dist (V ω) (U ω) ≤ ε := by
        rw [dist_comm]; exact not_lt.mp fun hlt ↦ hω (hSA hlt)
      exact (Real.dist_eq (F (V ω)) (F (U ω)) ▸ hF_lip.dist_le_mul (V ω) (U ω)).trans
        (mul_le_mul_of_nonneg_left hle L.coe_nonneg)
    _ = ((L : ℝ) * ε) * P.real Aᶜ + M * P.real S := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul, hA_real]
      ring
    _ ≤ (L : ℝ) * ε + M * P.real S := by
      have h1 : ((L : ℝ) * ε) * P.real Aᶜ ≤ (L : ℝ) * ε :=
        mul_le_of_le_one_right (mul_nonneg L.coe_nonneg hε) measureReal_le_one
      linarith

namespace ProbabilityMeasure

/-- **Billingsley's converging-together theorem (`ProbabilityMeasure` form)**:
on a pseudometric space `E` with measurable open sets, let `l : Filter ι` be countably generated and
`lₘ : Filter κ` be nontrivial (`[lₘ.NeBot]`). Suppose `(P i).map (X m i)` converges weakly along `l`
to `μₘ m` for each `m`, `μₘ` converges weakly along `lₘ` to `μ`, and for every `ε > 0` and `δ > 0`,
eventually in `m` along `lₘ` and eventually in `i` along `l`,
`(P i).real {ω | ε < dist (X m i ω) (Y i ω)} ≤ δ`. Then `(P i).map (Y i)` converges weakly along `l`
to `μ`. -/
theorem tendsto_map_of_double_limit {ι κ E : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {lₘ : Filter κ} [lₘ.NeBot] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : κ → ∀ i, Ω i → E} {Y : ∀ i, Ω i → E} {μₘ : κ → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E} (hX : ∀ m i, AEMeasurable (X m i) (P i))
    (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hXμₘ : ∀ m, Tendsto (β := ProbabilityMeasure E)
      (fun i ↦ ⟨(P i).map (X m i), inferInstance⟩) l (𝓝 (μₘ m)))
    (hμₘμ : Tendsto μₘ lₘ (𝓝 μ))
    (hXY : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m in lₘ, ∀ᶠ i in l, (P i).real {ω | ε < dist (X m i ω) (Y i ω)} ≤ δ) :
    Tendsto (β := ProbabilityMeasure E)
      (fun i ↦ ⟨(P i).map (Y i), inferInstance⟩) l (𝓝 μ) := by
  have hne : Nonempty E := by
    by_contra! h
    exact one_ne_zero (by
      rw [← measure_univ (μ := (μ : Measure E)),
        Set.eq_empty_of_forall_notMem (s := Set.univ) (fun x _ ↦ h.false x), measure_empty])
  obtain ⟨x₀⟩ := hne
  have heq : (fun i ↦ (⟨(P i).map (Y i), inferInstance⟩ : ProbabilityMeasure E)) =
      fun i ↦ ((P i).map (Y i)).toProbabilityMeasure := rfl
  rw [heq, tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  have hM_nn : 0 ≤ M := by simpa using hF_bdd x₀ x₀
  let Fb : E →ᵇ ℝ := ⟨⟨F, hF_lip.continuous⟩, M, hF_bdd⟩
  have hμₘ_int : Tendsto (fun m ↦ ∫ x, F x ∂(μₘ m : Measure E)) lₘ
      (𝓝 (∫ x, F x ∂(μ : Measure E))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμₘμ) Fb
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε : ℝ := η / (4 * ((L : ℝ) + 1))
  let δ : ℝ := η / (4 * (M + 1))
  have hε : 0 < ε := by positivity
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hi_tail, hm_int⟩ :=
    ((hXY ε hε δ hδ).and (hμₘ_int.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < η / 4)))
      ).exists
  have hXm_int : Tendsto (fun i ↦ ∫ x, F x ∂((P i).map (X m i))) l
      (𝓝 (∫ x, F x ∂(μₘ m : Measure E))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hXμₘ m)) Fb
  filter_upwards [hi_tail,
    hXm_int.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < η / 4))] with i hi_d hi_int
  simp only [Real.dist_eq] at hm_int hi_int
  have hdiff := abs_integral_map_sub_le_of_lipschitz (P i) x₀ (hX m i) (hY i) hF_bdd hF_lip hε.le
  have hLε : (L : ℝ) * ε < η / 4 := by
    have h1 : ((L : ℝ) + 1) * ε = η / 4 := by dsimp [ε]; field_simp
    linarith
  have hMδ : M * (P i).real {ω | ε < dist (X m i ω) (Y i ω)} < η / 4 := by
    have h1 : (M + 1) * δ = η / 4 := by dsimp [δ]; field_simp
    nlinarith [L.coe_nonneg]
  have htri1 := abs_sub_le (∫ x, F x ∂((P i).map (Y i))) (∫ x, F x ∂((P i).map (X m i)))
    (∫ x, F x ∂(μ : Measure E))
  have htri2 := abs_sub_le (∫ x, F x ∂((P i).map (X m i))) (∫ x, F x ∂(μₘ m : Measure E))
    (∫ x, F x ∂(μ : Measure E))
  rw [Real.dist_eq, MeasureTheory.Measure.coe_toProbabilityMeasure]
  linarith

end ProbabilityMeasure

section BillingsleyDoubleLimit

variable {ι κ E Ω' : Type*} {l : Filter ι} [l.IsCountablyGenerated] {lₘ : Filter κ} [lₘ.NeBot]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Ωₘ : κ → Type*} [∀ m, MeasurableSpace (Ωₘ m)] {Pₘ : ∀ m, Measure (Ωₘ m)}
  [∀ m, IsProbabilityMeasure (Pₘ m)] [PseudoMetricSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- **Billingsley's converging-together theorem (pushforward-law `ProbabilityMeasure` form)**:
if `X m` converges in distribution along `l` to `Zₘ m` for each `m`, the pushforward probability
measures `(Pₘ m).map (Zₘ m)` converge weakly along `lₘ` to `P'.map Z`, and `dist (X m i ω) (Y i ω)`
is asymptotically negligible along `(lₘ, l)`, then `Y` converges in distribution along `l` to `Z`.
-/
theorem tendstoInDistribution_of_double_limit_map {X : κ → ∀ i, Ω i → E} {Y : ∀ i, Ω i → E}
    {Zₘ : ∀ m, Ωₘ m → E} {Z : Ω' → E} (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hZ : AEMeasurable Z P') (hXZₘ : ∀ m, TendstoInDistribution (X m) l (Zₘ m) P (Pₘ m))
    (hZₘZ : Tendsto (β := ProbabilityMeasure E)
      (fun m ↦ ⟨(Pₘ m).map (Zₘ m), inferInstance⟩) lₘ (𝓝 ⟨P'.map Z, inferInstance⟩))
    (hXY : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m in lₘ, ∀ᶠ i in l, (P i).real {ω | ε < dist (X m i ω) (Y i ω)} ≤ δ) :
    TendstoInDistribution Y l Z P P' :=
  ⟨hY, hZ, ProbabilityMeasure.tendsto_map_of_double_limit (fun m ↦ (hXZₘ m).forall_aemeasurable)
    hY (fun m ↦ (hXZₘ m).tendsto) hZₘZ hXY⟩

/-- **Billingsley's converging-together (double-limit) theorem**:
on any pseudometric space `E` with measurable open sets, if each `Y i` is `(P i)`-a.e. measurable,
`X m` converges in distribution along `l` to `Zₘ m` for every `m`, `Zₘ` converges in distribution
along `lₘ` to `Z`, and for every `ε > 0` and `δ > 0`, eventually in `m` along `lₘ` and eventually in
`i` along `l`, `(P i).real {ω | ε < dist (X m i ω) (Y i ω)} ≤ δ`, then `Y` converges in distribution
along `l` to `Z`. -/
theorem tendstoInDistribution_of_double_limit {X : κ → ∀ i, Ω i → E} {Y : ∀ i, Ω i → E}
    {Zₘ : ∀ m, Ωₘ m → E} {Z : Ω' → E} (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hXZₘ : ∀ m, TendstoInDistribution (X m) l (Zₘ m) P (Pₘ m))
    (hZₘZ : TendstoInDistribution Zₘ lₘ Z Pₘ P')
    (hXY : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m in lₘ, ∀ᶠ i in l, (P i).real {ω | ε < dist (X m i ω) (Y i ω)} ≤ δ) :
    TendstoInDistribution Y l Z P P' :=
  tendstoInDistribution_of_double_limit_map hY hZₘZ.aemeasurable_limit hXZₘ hZₘZ.tendsto hXY

/-- **Mean-square (`L²`) Billingsley converging-together theorem**:
if `X m` converges in distribution along `l` to `Zₘ m` for each `m`, `Zₘ` converges in distribution
along `lₘ` to `Z`, `ω ↦ dist (X m i ω) (Y i ω) ^ 2` is eventually `(P i)`-integrable, and for every
`δ > 0`, eventually in `m` along `lₘ` and in `i` along `l`,
`∫ ω, dist (X m i ω) (Y i ω) ^ 2 ∂(P i) ≤ δ`, then `Y` converges in distribution along `l` to `Z`.
-/
theorem tendstoInDistribution_of_double_limit_l2 {X : κ → ∀ i, Ω i → E} {Y : ∀ i, Ω i → E}
    {Zₘ : ∀ m, Ωₘ m → E} {Z : Ω' → E} (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hXZₘ : ∀ m, TendstoInDistribution (X m) l (Zₘ m) P (Pₘ m))
    (hZₘZ : TendstoInDistribution Zₘ lₘ Z Pₘ P')
    (hint : ∀ᶠ m in lₘ, ∀ᶠ i in l, Integrable (fun ω ↦ dist (X m i ω) (Y i ω) ^ 2) (P i))
    (hl2 : ∀ δ : ℝ, 0 < δ →
      ∀ᶠ m in lₘ, ∀ᶠ i in l, ∫ ω, dist (X m i ω) (Y i ω) ^ 2 ∂(P i) ≤ δ) :
    TendstoInDistribution Y l Z P P' := by
  refine tendstoInDistribution_of_double_limit hY hXZₘ hZₘZ fun ε hε δ hδ ↦ ?_
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  filter_upwards [hint, hl2 (ε ^ 2 * δ) (mul_pos hε2 hδ)] with m hm_int hm_le
  filter_upwards [hm_int, hm_le] with i hi_int hi_le
  let g : Ω i → ℝ := fun ω ↦ dist (X m i ω) (Y i ω) ^ 2
  let S : Set (Ω i) := {ω | ε < dist (X m i ω) (Y i ω)}
  have hS_eq : S = {ω | ε ^ 2 < g ω} := by
    ext ω; simp only [S, g, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ sq_lt_sq.mpr (by rwa [abs_of_pos hε, abs_of_nonneg dist_nonneg]),
      fun h ↦ lt_of_pow_lt_pow_left₀ 2 dist_nonneg h⟩
  have hS_meas : NullMeasurableSet S (P i) :=
    hS_eq ▸ nullMeasurableSet_lt aemeasurable_const hi_int.aemeasurable
  have hmarkov : ε ^ 2 * (P i).real S ≤ ∫ ω, g ω ∂(P i) := by
    calc
      ε ^ 2 * (P i).real S = ∫ _ in S, ε ^ 2 ∂(P i) := by
        simp [integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in S, g ω ∂(P i) :=
        setIntegral_mono_on₀ integrableOn_const hi_int.integrableOn hS_meas fun ω hω ↦
          le_of_lt (by simpa only [hS_eq, Set.mem_ofPred_eq] using hω)
      _ ≤ ∫ ω, g ω ∂(P i) := setIntegral_le_integral hi_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  exact le_of_mul_le_mul_left (hmarkov.trans hi_le) hε2

end BillingsleyDoubleLimit

/-! ### 2. Independent Two-Sample Weak Convergence in Separable Spaces -/

section IndepTwoSample

private lemma tendstoInDistribution_const_of_tendsto {ι α Ω' : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {a : ι → α} {α₀ : α} (ha : Tendsto a l (𝓝 α₀)) :
    TendstoInDistribution (fun i (_ : Ω i) ↦ a i) l (fun (_ : Ω') ↦ α₀) P P' :=
  (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun _ ↦ aemeasurable_const)
    aemeasurable_const).mpr fun f ↦ by
    simp only [integral_const, probReal_univ, one_smul]
    exact (f.continuous.tendsto α₀).comp ha

/-- **Joint weak convergence of independent random elements across varying probability spaces**:
on second-countable pseudometrizable spaces `E₁` and `E₂` with measurable open sets, if
`X i ⟂ᵢ[P i] Y i` for all `i`, `G₁ ⟂ᵢ[P'] G₂`, `X → G₁` in distribution along `l`, and `Y → G₂` in
distribution along `l`, then `(X i, Y i) → (G₁, G₂)` in distribution along `l`. -/
private theorem TendstoInDistribution.prodMk_of_indepFun {ι E₁ E₂ Ω' : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [TopologicalSpace E₁] [TopologicalSpace E₂]
    [SecondCountableTopology E₁] [SecondCountableTopology E₂] [PseudoMetrizableSpace E₁]
    [PseudoMetrizableSpace E₂] [MeasurableSpace E₁] [MeasurableSpace E₂] [OpensMeasurableSpace E₁]
    [OpensMeasurableSpace E₂] {X : ∀ i, Ω i → E₁} {Y : ∀ i, Ω i → E₂} {G₁ : Ω' → E₁}
    {G₂ : Ω' → E₂} (hXY : ∀ i, IndepFun (X i) (Y i) (P i))
    (hX : TendstoInDistribution X l G₁ P P') (hY : TendstoInDistribution Y l G₂ P P')
    (hG : IndepFun G₁ G₂ P') :
    TendstoInDistribution (fun i ω ↦ (X i ω, Y i ω)) l (fun ω' ↦ (G₁ ω', G₂ ω')) P P' where
  forall_aemeasurable i := (hX.forall_aemeasurable i).prodMk (hY.forall_aemeasurable i)
  aemeasurable_limit := hX.aemeasurable_limit.prodMk hY.aemeasurable_limit
  tendsto := by
    let μ₁ : ProbabilityMeasure E₁ := (P'.map G₁).toProbabilityMeasure
    let μ₂ : ProbabilityMeasure E₂ := (P'.map G₂).toProbabilityMeasure
    have hprod := (ProbabilityMeasure.continuous_prod.tendsto (μ₁, μ₂)).comp
      (hX.tendsto.prodMk_nhds hY.tendsto)
    have h_lim : μ₁.prod μ₂ = (P'.map (fun ω' ↦ (G₁ ω', G₂ ω'))).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective <|
        ((indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable_limit hY.aemeasurable_limit).mp
          hG).symm
    refine (h_lim ▸ hprod).congr fun i ↦ ProbabilityMeasure.toMeasure_injective ?_
    exact ((indepFun_iff_map_prod_eq_prod_map_map (hX.forall_aemeasurable i)
      (hY.forall_aemeasurable i)).mp (hXY i)).symm

/-- **Deterministic scalar rescaling of distributional convergence**:
in a second-countable real normed Borel space `E`, if `X → Z` in distribution along `l` and
`a : ι → ℝ` converges to `α`, then `a i • X i → α • Z` in distribution along `l`. -/
theorem TendstoInDistribution.smul_of_tendsto {ι E Ω' : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : ∀ i, Ω i → E} {Z : Ω' → E} {a : ι → ℝ} {α : ℝ}
    (hX : TendstoInDistribution X l Z P P') (ha : Tendsto a l (𝓝 α)) :
    TendstoInDistribution (fun i ω ↦ a i • X i ω) l (fun ω' ↦ α • Z ω') P P' :=
  ((tendstoInDistribution_const_of_tendsto ha).prodMk_of_indepFun
    (fun i ↦ indepFun_const_left (a i) (X i)) hX (indepFun_const_left α Z)).continuous_comp
    (g := fun p : ℝ × E ↦ p.1 • p.2) (continuous_fst.smul continuous_snd)

/-- **Independent two-sample linear combination theorem in separable normed spaces**:
in a second-countable real normed Borel space `E`, if `X i ⟂ᵢ[P i] Y i` for all `i`, `X → G₁` and
`Y → G₂` in distribution along `l` with `G₁ ⟂ᵢ[P'] G₂`, and deterministic scalars satisfy
`a → α` and `b → β` along `l`, then `a i • X i + b i • Y i → α • G₁ + β • G₂` in distribution along
`l`. -/
theorem TendstoInDistribution.indep_linear_comb {ι E Ω' : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X Y : ∀ i, Ω i → E} {G₁ G₂ : Ω' → E} {a b : ι → ℝ}
    {α β : ℝ} (hXY : ∀ i, IndepFun (X i) (Y i) (P i)) (hX : TendstoInDistribution X l G₁ P P')
    (hY : TendstoInDistribution Y l G₂ P P') (hG : IndepFun G₁ G₂ P')
    (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β)) :
    TendstoInDistribution (fun i ω ↦ a i • X i ω + b i • Y i ω) l
      (fun ω' ↦ α • G₁ ω' + β • G₂ ω') P P' := by
  have hpair := hX.prodMk_of_indepFun hXY hY hG
  have hcoef : TendstoInDistribution (fun i (_ : Ω i) ↦ (a i, b i)) l
      (fun (_ : Ω') ↦ (α, β)) P P' :=
    tendstoInDistribution_const_of_tendsto (ha.prodMk_nhds hb)
  have hfull := hpair.prodMk_of_indepFun
    (fun i ↦ indepFun_const_right (fun ω ↦ (X i ω, Y i ω)) (a i, b i)) hcoef
    (indepFun_const_right (fun ω' ↦ (G₁ ω', G₂ ω')) (α, β))
  exact hfull.continuous_comp (g := fun p : (E × E) × (ℝ × ℝ) ↦ p.2.1 • p.1.1 + p.2.2 • p.1.2)
    ((continuous_fst.comp continuous_snd).smul (continuous_fst.comp continuous_fst) |>.add
      ((continuous_snd.comp continuous_snd).smul (continuous_snd.comp continuous_fst)))

end IndepTwoSample

/-! ### 3. Sign-Aligned Random Eigenvector Projection Slutsky Theorems -/

section SignAlignedProjections

private lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign =
      (Set.Iio (0 : ℝ)).indicator (fun _ ↦ (-1 : ℝ)) +
        (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp only [Pi.add_apply, Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi]
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · simp [Real.sign_of_neg hneg, hneg, not_lt.mpr hneg.le]
    · simp
    · simp [Real.sign_of_pos hpos, hpos, not_lt.mpr hpos.le]
  rw [heq]
  exact (measurable_const.indicator measurableSet_Iio).add
    (measurable_const.indicator measurableSet_Ioi)

/-- **Sign-invariance of squared inner products under unit-vector alignment**:
if `‖v‖ = 1` and `‖Real.sign ⟪u, v⟫_ℝ • u - v‖ < 1`, then `⟪u, v⟫_ℝ ≠ 0`,
`(Real.sign ⟪u, v⟫_ℝ) ^ 2 = 1`, and `⟪z, u⟫_ℝ ^ 2 = ⟪z, Real.sign ⟪u, v⟫_ℝ • u⟫_ℝ ^ 2` for all
`z : H`. -/
theorem sq_inner_eq_sq_inner_sign_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : H} (hv : ‖v‖ = 1) (huv : ‖Real.sign ⟪u, v⟫_ℝ • u - v‖ < 1) :
    ⟪u, v⟫_ℝ ≠ 0 ∧ (Real.sign ⟪u, v⟫_ℝ) ^ 2 = 1 ∧
      ∀ z : H, ⟪z, u⟫_ℝ ^ 2 = ⟪z, Real.sign ⟪u, v⟫_ℝ • u⟫_ℝ ^ 2 := by
  have hne : ⟪u, v⟫_ℝ ≠ 0 := fun h0 ↦ by
    rw [h0, Real.sign_zero, zero_smul, zero_sub, norm_neg, hv] at huv
    exact lt_irrefl (1 : ℝ) huv
  have hsq : (Real.sign ⟪u, v⟫_ℝ) ^ 2 = 1 := by
    rcases lt_trichotomy ⟪u, v⟫_ℝ 0 with hneg | h0 | hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · exact absurd h0 hne
    · rw [Real.sign_of_pos hpos]; norm_num
  refine ⟨hne, hsq, fun z ↦ ?_⟩
  rw [inner_smul_right, mul_pow, hsq, one_mul]

private lemma tendsto_finset_sum_zero {ι J : Type*} {l : Filter ι} (s : Finset J) {f : J → ι → ℝ}
    (hf : ∀ j ∈ s, Tendsto (f j) l (𝓝 0)) :
    Tendsto (fun i ↦ ∑ j ∈ s, f j i) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_measureReal_dist_pi_of_coord {ι J α : Type*} [Fintype J] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)] [PseudoMetricSpace α] {W : ∀ i, Ω i → J → α} {c : J → α}
    (hcoord : ∀ j : J, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (W i ω j) (c j)}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (W i ω) c}) l (𝓝 0) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsum : Tendsto (fun i ↦ ∑ j ∈ (Finset.univ : Finset J),
      (P i).real {ω | ε / 2 ≤ dist (W i ω j) (c j)}) l (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun j _ ↦ hcoord j (ε / 2) hε2
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) hsum
  have hsub : {ω | ε ≤ dist (W i ω) c} ⊆
      ⋃ j ∈ (Finset.univ : Finset J), {ω | ε / 2 ≤ dist (W i ω j) (c j)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and] at hω ⊢
    by_contra! hall
    have hpi : dist (W i ω) c ≤ ε / 2 :=
      (dist_pi_le_iff hε2.le).mpr fun j ↦ (hall j).le
    linarith
  have hbi : (P i).real (⋃ j ∈ (Finset.univ : Finset J), {ω | ε / 2 ≤ dist (W i ω j) (c j)}) ≤
      ∑ j ∈ (Finset.univ : Finset J), (P i).real {ω | ε / 2 ≤ dist (W i ω j) (c j)} :=
    MeasureTheory.measureReal_biUnion_finset_le Finset.univ _
  exact (measureReal_mono hsub (measure_ne_top (P i) _)).trans hbi

variable {ι J H Ω' : Type*} [Fintype J] {l : Filter ι} [l.IsCountablyGenerated]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- **Sign-aligned random eigenvector projection Slutsky theorem (unweighted sum)**:
on a separable real inner product space `H`, if `Z_n → Z` in distribution along `l`, `v : J → H`
are unit vectors (`‖v j‖ = 1`), and random vectors `v_hat : J → ∀ i, Ω i → H` satisfy
`Real.sign ⟪v_hat j i ω, v j⟫_ℝ • v_hat j i ω → v j` in `(P i)`-probability for every `j`, then
`∑ j, ⟪Z_n i ω, v_hat j i ω⟫_ℝ ^ 2 → ∑ j, ⟪Z ω', v j⟫_ℝ ^ 2` in distribution along `l`. -/
theorem tendstoInDistribution_sum_sq_inner_of_sign_smul
    {Z_n : ∀ i, Ω i → H} {Z : Ω' → H} {v : J → H} {v_hat : J → ∀ i, Ω i → H}
    (hZ : TendstoInDistribution Z_n l Z P P') (hv : ∀ j, ‖v j‖ = 1)
    (hv_hat : ∀ j i, AEMeasurable (v_hat j i) (P i))
    (hsign : ∀ j, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real
        {ω | ε ≤ ‖Real.sign ⟪v_hat j i ω, v j⟫_ℝ • v_hat j i ω - v j‖}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ ∑ j : J, ⟪Z_n i ω, v_hat j i ω⟫_ℝ ^ 2) l
      (fun ω' ↦ ∑ j : J, ⟪Z ω', v j⟫_ℝ ^ 2) P P' := by
  let W : ∀ i, Ω i → J → H := fun i ω j ↦ Real.sign ⟪v_hat j i ω, v j⟫_ℝ • v_hat j i ω
  have hW_aem (i : ι) : AEMeasurable (W i) (P i) :=
    aemeasurable_pi_iff.mpr fun j ↦
      (measurable_real_sign.comp_aemeasurable
        ((continuous_id.inner continuous_const).measurable.comp_aemeasurable
          (hv_hat j i))).smul (hv_hat j i)
  have hW_prob (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (W i ω) v}) l (𝓝 0) :=
    tendsto_measureReal_dist_pi_of_coord
      (fun j r hr ↦ by simpa only [W, dist_eq_norm] using hsign j r hr) hε
  have h_aligned : TendstoInDistribution (fun i ω ↦ ∑ j : J, ⟪Z_n i ω, W i ω j⟫_ℝ ^ 2) l
      (fun ω' ↦ ∑ j : J, ⟪Z ω', v j⟫_ℝ ^ 2) P P' :=
    hZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (g := fun p : H × (J → H) ↦ ∑ j : J, ⟪p.1, p.2 j⟫_ℝ ^ 2) (by fun_prop) hW_aem hW_prob
  have hraw_aem (i : ι) : AEMeasurable (fun ω ↦ ∑ j : J, ⟪Z_n i ω, v_hat j i ω⟫_ℝ ^ 2) (P i) :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      ((continuous_inner.measurable.comp_aemeasurable
        ((hZ.forall_aemeasurable i).prodMk (hv_hat j i))).pow_const 2)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h_aligned hraw_aem fun ε hε ↦
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun ω hω ↦ ?_)
      (hW_prob (1 / 2) (by norm_num))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have heq : (∑ j : J, ⟪Z_n i ω, v_hat j i ω⟫_ℝ ^ 2) = ∑ j : J, ⟪Z_n i ω, W i ω j⟫_ℝ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hj : ‖W i ω j - v j‖ < 1 := by
        rw [← dist_eq_norm]
        exact (dist_le_pi_dist (W i ω) v j).trans_lt (hlt.trans (by norm_num : (1 : ℝ) / 2 < 1))
      exact (sq_inner_eq_sq_inner_sign_smul (hv j) hj).2.2 (Z_n i ω)
  rw [heq, dist_self] at hω
  exact not_le_of_gt hε hω

/-- **Sign-aligned random eigenvector projection Slutsky theorem (inverse-eigenvalue weighted)**:
if in addition to the hypotheses of `MeasureTheory.tendstoInDistribution_sum_sq_inner_of_sign_smul`,
`η : J → ℝ` satisfies `0 < η j` and random scalars `η_hat j i → η j` in `(P i)`-probability for
every `j`, then
`∑ j, (η_hat j i ω)⁻¹ * ⟪Z_n i ω, v_hat j i ω⟫_ℝ ^ 2 → ∑ j, (η j)⁻¹ * ⟪Z ω', v j⟫_ℝ ^ 2` in
distribution along `l`. -/
theorem tendstoInDistribution_sum_inv_mul_sq_inner_of_sign_smul
    {Z_n : ∀ i, Ω i → H} {Z : Ω' → H} {v : J → H} {v_hat : J → ∀ i, Ω i → H}
    {η : J → ℝ} {η_hat : J → ∀ i, Ω i → ℝ}
    (hZ : TendstoInDistribution Z_n l Z P P') (hv : ∀ j, ‖v j‖ = 1)
    (hv_hat : ∀ j i, AEMeasurable (v_hat j i) (P i))
    (hsign : ∀ j, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real
        {ω | ε ≤ ‖Real.sign ⟪v_hat j i ω, v j⟫_ℝ • v_hat j i ω - v j‖}) l (𝓝 0))
    (hη : ∀ j, 0 < η j) (hη_hat : ∀ j i, AEMeasurable (η_hat j i) (P i))
    (hη_prob : ∀ j, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |η_hat j i ω - η j|}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ ∑ j : J, (η_hat j i ω)⁻¹ * ⟪Z_n i ω, v_hat j i ω⟫_ℝ ^ 2) l
      (fun ω' ↦ ∑ j : J, (η j)⁻¹ * ⟪Z ω', v j⟫_ℝ ^ 2) P P' := by
  let W : ∀ i, Ω i → J → H := fun i ω j ↦ Real.sign ⟪v_hat j i ω, v j⟫_ℝ • v_hat j i ω
  let S_η : ∀ i, Ω i → J → ℝ := fun i ω j ↦ η_hat j i ω
  let ψ : J → ℝ → ℝ := fun j y ↦ (max (η j / 2) y)⁻¹
  have hψ_cont (j : J) : Continuous (ψ j) :=
    (continuous_const.max continuous_id).inv₀ fun _ ↦
      (lt_of_lt_of_le (half_pos (hη j)) (le_max_left _ _)).ne'
  have hψ_eq (j : J) {y : ℝ} (hy : |y - η j| < η j / 2) : ψ j y = y⁻¹ := by
    dsimp only [ψ]
    rw [max_eq_right (by linarith [(abs_lt.mp hy).1])]
  have hWS_aem (i : ι) : AEMeasurable (fun ω ↦ (W i ω, S_η i ω)) (P i) :=
    (aemeasurable_pi_iff.mpr fun j ↦
      (measurable_real_sign.comp_aemeasurable
        ((continuous_id.inner continuous_const).measurable.comp_aemeasurable
          (hv_hat j i))).smul (hv_hat j i)).prodMk
      (aemeasurable_pi_iff.mpr fun j ↦ hη_hat j i)
  have hWS_prob (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (W i ω, S_η i ω) (v, η)}) l (𝓝 0) := by
    have hW : Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (W i ω) v}) l (𝓝 0) :=
      tendsto_measureReal_dist_pi_of_coord
        (fun j r hr ↦ by simpa only [W, dist_eq_norm] using hsign j r hr) hε
    have hS : Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (S_η i ω) η}) l (𝓝 0) :=
      tendsto_measureReal_dist_pi_of_coord
        (fun j r hr ↦ by simpa only [S_η, Real.dist_eq] using hη_prob j r hr) hε
    have hWS_sum : Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (W i ω) v} +
        (P i).real {ω | ε ≤ dist (S_η i ω) η}) l (𝓝 0) := by simpa using hW.add hS
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) hWS_sum
    have hsub : {ω | ε ≤ dist (W i ω, S_η i ω) (v, η)} ⊆
        {ω | ε ≤ dist (W i ω) v} ∪ {ω | ε ≤ dist (S_η i ω) η} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Prod.dist_eq] at hω
      by_contra h
      rw [Set.mem_union, not_or] at h
      exact not_lt_of_ge hω (max_lt (lt_of_not_ge h.1) (lt_of_not_ge h.2))
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have h_clamped : TendstoInDistribution
      (fun i ω ↦ ∑ j : J, ψ j (η_hat j i ω) * ⟪Z_n i ω, W i ω j⟫_ℝ ^ 2) l
      (fun ω' ↦ ∑ j : J, (η j)⁻¹ * ⟪Z ω', v j⟫_ℝ ^ 2) P P' := by
    have h1 := hZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := (v, η))
      (g := fun p : H × ((J → H) × (J → ℝ)) ↦ ∑ j : J, ψ j (p.2.2 j) * ⟪p.1, p.2.1 j⟫_ℝ ^ 2)
      (by fun_prop) hWS_aem hWS_prob
    simpa only [fun j ↦ hψ_eq j (by simp [half_pos (hη j)] : |η j - η j| < η j / 2)] using h1
  have hraw_aem (i : ι) :
      AEMeasurable (fun ω ↦ ∑ j : J, (η_hat j i ω)⁻¹ * ⟪Z_n i ω, v_hat j i ω⟫_ℝ ^ 2) (P i) :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      (hη_hat j i).inv.mul ((continuous_inner.measurable.comp_aemeasurable
        ((hZ.forall_aemeasurable i).prodMk (hv_hat j i))).pow_const 2)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h_clamped hraw_aem fun ε hε ↦ ?_
  have hbad_lim : Tendsto (fun i ↦ ∑ j ∈ (Finset.univ : Finset J),
      ((P i).real {ω | (1 : ℝ) ≤ ‖W i ω j - v j‖} +
        (P i).real {ω | η j / 2 ≤ |η_hat j i ω - η j|})) l (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ fun j _ ↦ by
      simpa using (hsign j 1 zero_lt_one).add (hη_prob j (η j / 2) (half_pos (hη j)))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) hbad_lim
  have hsub : {ω | ε ≤ dist (∑ j : J, (η_hat j i ω)⁻¹ * ⟪Z_n i ω, v_hat j i ω⟫_ℝ ^ 2)
      (∑ j : J, ψ j (η_hat j i ω) * ⟪Z_n i ω, W i ω j⟫_ℝ ^ 2)} ⊆
      ⋃ j ∈ (Finset.univ : Finset J),
        ({ω | (1 : ℝ) ≤ ‖W i ω j - v j‖} ∪ {ω | η j / 2 ≤ |η_hat j i ω - η j|}) := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union, Finset.mem_univ, exists_prop,
      true_and] at hω ⊢
    by_contra! hall
    have heq : (∑ j : J, (η_hat j i ω)⁻¹ * ⟪Z_n i ω, v_hat j i ω⟫_ℝ ^ 2) =
        ∑ j : J, ψ j (η_hat j i ω) * ⟪Z_n i ω, W i ω j⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← hψ_eq j (hall j).2, (sq_inner_eq_sq_inner_sign_smul (hv j) (hall j).1).2.2 (Z_n i ω)]
    rw [heq, dist_self] at hω
    exact not_le_of_gt hε hω
  have hbi : (P i).real (⋃ j ∈ (Finset.univ : Finset J),
        ({ω | (1 : ℝ) ≤ ‖W i ω j - v j‖} ∪ {ω | η j / 2 ≤ |η_hat j i ω - η j|})) ≤
      ∑ j ∈ (Finset.univ : Finset J),
        (P i).real ({ω | (1 : ℝ) ≤ ‖W i ω j - v j‖} ∪ {ω | η j / 2 ≤ |η_hat j i ω - η j|}) :=
    MeasureTheory.measureReal_biUnion_finset_le Finset.univ _
  exact (measureReal_mono hsub (measure_ne_top (P i) _)).trans
    (hbi.trans (Finset.sum_le_sum fun j _ ↦ measureReal_union_le _ _))

end SignAlignedProjections

end MeasureTheory

/-! ### 4. Separable Hilbert-Space Cramér–Wold and `L²`-Tail Tightness Convergence -/

namespace ProbabilityTheory

section HilbertCramerWoldTail

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma countable_index_of_hilbertBasis {ι : Type*} [SecondCountableTopology H]
    (b : HilbertBasis ι ℝ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (b i) (2⁻¹ : ℝ)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have hsq : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℝ), b.orthonormal.1 i, b.orthonormal.1 j,
      b.orthonormal.2 hij]
    norm_num
  nlinarith [dist_nonneg (x := b i) (y := b j)]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma memLp_finset_sum_fun {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω₀ → H} (hf : ∀ i ∈ s, MemLp (f i) p P₀) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P₀ := by
  classical
  have hsum (t : Finset ι) (ht : ∀ i ∈ t, MemLp (f i) p P₀) : MemLp (∑ i ∈ t, f i) p P₀ := by
    induction t using Finset.induction_on with
    | empty => simp [MemLp.zero]
    | insert a u ha ih =>
      rw [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a u)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  have heq : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by ext ω; simp [Finset.sum_apply]
  exact heq ▸ hsum s hf

omit [CompleteSpace H] in
private lemma norm_sub_sum_inner_smul_sq {ι : Type*} (b : HilbertBasis ι ℝ H) (F : Finset ι)
    (x : H) :
    ‖x - ∑ i ∈ F, ⟪b i, x⟫_ℝ • b i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ F, ⟪b i, x⟫_ℝ ^ 2 := by
  classical
  let p : H := ∑ i ∈ F, ⟪b i, x⟫_ℝ • b i
  have hxp : ⟪x, p⟫_ℝ = ∑ i ∈ F, ⟪b i, x⟫_ℝ ^ 2 := by
    simp only [p, inner_sum, inner_smul_right, real_inner_comm x (b _), sq]
  have hpp : ‖p‖ ^ 2 = ∑ i ∈ F, ⟪b i, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [p, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero, sq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_ite_eq' F i (fun j ↦ ⟪b j, x⟫_ℝ), ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  calc
    ‖x - p‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, p⟫_ℝ + ‖p‖ ^ 2 := norm_sub_sq (𝕜 := ℝ) x p
    _ = ‖x‖ ^ 2 - ∑ i ∈ F, ⟪b i, x⟫_ℝ ^ 2 := by linarith

omit [CompleteSpace H] in
/-- **Hilbert-basis Parseval identity for `L²` projection residuals**:
on a second-countable complete real Hilbert space `H` with `b : HilbertBasis ι ℝ H`, for any
finite-measure `L²` random element `Y : Ω₀ → H` and any `F : Finset ι`,
`∫ ω, ‖Y ω - ∑ i ∈ F, ⟪b i, Y ω⟫_ℝ • b i‖ ^ 2 ∂P₀ =`
`∑' i : {j : ι // j ∉ F}, ∫ ω, ⟪b i.1, Y ω⟫_ℝ ^ 2 ∂P₀`. -/
theorem integral_norm_sub_sum_repr_sq_eq_tsum {ι Ω₀ : Type*} [SecondCountableTopology H]
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsFiniteMeasure P₀] {Y : Ω₀ → H} (hY : MemLp Y 2 P₀) (b : HilbertBasis ι ℝ H)
    (F : Finset ι) :
    ∫ ω, ‖Y ω - ∑ i ∈ F, ⟪b i, Y ω⟫_ℝ • b i‖ ^ 2 ∂P₀ =
      ∑' i : {j : ι // j ∉ F}, ∫ ω, ⟪b i.val, Y ω⟫_ℝ ^ 2 ∂P₀ := by
  have : Countable ι := countable_index_of_hilbertBasis b
  let R : Ω₀ → H := fun ω ↦ Y ω - ∑ i ∈ F, ⟪b i, Y ω⟫_ℝ • b i
  have hR_lp : MemLp R 2 P₀ :=
    hY.sub (memLp_finset_sum_fun F fun i _ ↦
      (MemLp.const_inner (𝕜 := ℝ) (b i) hY).smul (memLp_const (p := ⊤) (b i)))
  have hR_int : Integrable (fun ω ↦ ‖R ω‖ ^ 2) P₀ := hR_lp.integrable_norm_pow (by norm_num)
  have hpt (ω : Ω₀) :
      ENNReal.ofReal (‖R ω‖ ^ 2) =
        ∑' i : {j : ι // j ∉ F}, ENNReal.ofReal (⟪b i.val, Y ω⟫_ℝ ^ 2) := by
    classical
    have hhas : HasSum (fun i : ι ↦ ⟪b i, Y ω⟫_ℝ ^ 2) (‖Y ω‖ ^ 2) := by
      simpa only [RCLike.conj_to_real, real_inner_comm (Y ω) (b _), ← sq,
        real_inner_self_eq_norm_sq] using b.hasSum_inner_mul_inner (Y ω) (Y ω)
    let f_fin : ι → ℝ := fun i ↦ if i ∈ F then ⟪b i, Y ω⟫_ℝ ^ 2 else 0
    have hfin_eq : ∑ i ∈ F, f_fin i = ∑ i ∈ F, ⟪b i, Y ω⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h
    have hfin : HasSum f_fin (∑ i ∈ F, ⟪b i, Y ω⟫_ℝ ^ 2) :=
      hfin_eq ▸ hasSum_sum_of_ne_finset_zero (f := f_fin) fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hi
    have hdiff : HasSum (fun i : ι ↦ if i ∈ F then 0 else ⟪b i, Y ω⟫_ℝ ^ 2) (‖R ω‖ ^ 2) := by
      have hsub := hhas.sub hfin
      have hrw : ‖Y ω‖ ^ 2 - ∑ i ∈ F, ⟪b i, Y ω⟫_ℝ ^ 2 = ‖R ω‖ ^ 2 := by
        dsimp only [R]; rw [norm_sub_sum_inner_smul_sq]
      rw [hrw] at hsub
      refine hsub.congr_fun fun i ↦ ?_
      dsimp only [f_fin]; split_ifs <;> ring
    have hsub_has : HasSum (fun i : {j : ι // j ∉ F} ↦ ⟪b i.val, Y ω⟫_ℝ ^ 2) (‖R ω‖ ^ 2) := by
      have hinj := (Function.Injective.hasSum_iff (f := fun i : ι ↦ if i ∈ F then 0 else
          ⟪b i, Y ω⟫_ℝ ^ 2) (g := Subtype.val) Subtype.val_injective
        (fun i hi ↦ by
          have hiF : i ∈ F := by by_contra hni; exact hi ⟨⟨i, hni⟩, rfl⟩
          exact ite_eq_left_iff.mpr fun h ↦ absurd hiF h)).mpr hdiff
      exact hinj.congr_fun fun i ↦ by
        change ⟪b i.val, Y ω⟫_ℝ ^ 2 = if i.val ∈ F then 0 else ⟪b i.val, Y ω⟫_ℝ ^ 2
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h i.property).symm
    rw [← hsub_has.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsub_has.summable]
  have hcoord_int (i : {j : ι // j ∉ F}) : Integrable (fun ω ↦ ⟪b i.val, Y ω⟫_ℝ ^ 2) P₀ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (MemLp.const_inner (𝕜 := ℝ) (b i.val) hY).integrable_norm_pow (by norm_num)
  have henn :
      ENNReal.ofReal (∫ ω, ‖R ω‖ ^ 2 ∂P₀) =
        ∑' i : {j : ι // j ∉ F}, ENNReal.ofReal (∫ ω, ⟪b i.val, Y ω⟫_ℝ ^ 2 ∂P₀) := by
    rw [ofReal_integral_eq_lintegral_ofReal hR_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    simp_rw [hpt]
    rw [lintegral_tsum fun i ↦ (hcoord_int i).aemeasurable.ennreal_ofReal]
    refine tsum_congr fun i ↦ ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hcoord_int i)
      (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hlt : (∑' i : {j : ι // j ∉ F}, ENNReal.ofReal (∫ ω, ⟪b i.val, Y ω⟫_ℝ ^ 2 ∂P₀)) < ∞ :=
    henn ▸ ENNReal.ofReal_lt_top
  have hsum_real : Summable (fun i : {j : ι // j ∉ F} ↦ ∫ ω, ⟪b i.val, Y ω⟫_ℝ ^ 2 ∂P₀) :=
    (ENNReal.summable_toReal hlt.ne).congr fun i ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_real]
    at henn
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).mp henn

omit [CompleteSpace H] in
/-- **Separable Hilbert-space Cramér–Wold and `L²`-tail convergence theorem**:
on a second-countable complete real Hilbert space `H` with `b : HilbertBasis ι ℝ H`, suppose
`X : (n : ℕ) → Ω n → H` (`MemLp (X n) 2 (P n)`) and `Z : Ω' → H` (`AEMeasurable Z P'`) satisfy:
1. `⟪X n, u⟫_ℝ →d ⟪Z, u⟫_ℝ` as `n → ∞` for every `u : H`;
2. for every `ε > 0`, there exists `F : Finset ι` such that eventually in `n`,
   `∫ ω, ‖X n ω - ∑ i ∈ F, ⟪b i, X n ω⟫_ℝ • b i‖ ^ 2 ∂(P n) ≤ ε`.

Then `X` converges in distribution to `Z` along `atTop`. -/
theorem tendstoInDistribution_hilbert_of_inner_and_tail {ι Ω' : Type*}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {X : (n : ℕ) → Ω n → H} {Z : Ω' → H} (hX : ∀ n, MemLp (X n) 2 (P n))
    (hZ : AEMeasurable Z P') (b : HilbertBasis ι ℝ H)
    (hinner : ∀ u : H,
      TendstoInDistribution (fun n ω ↦ ⟪X n ω, u⟫_ℝ) atTop (fun ω' ↦ ⟪Z ω', u⟫_ℝ) P P')
    (htail : ∀ ε : ℝ, 0 < ε → ∃ F : Finset ι, ∀ᶠ n in atTop,
      ∫ ω, ‖X n ω - ∑ i ∈ F, ⟪b i, X n ω⟫_ℝ • b i‖ ^ 2 ∂(P n) ≤ ε) :
    TendstoInDistribution X atTop Z P P' := by
  have : Countable ι := countable_index_of_hilbertBasis b
  have : (atTop : Filter (Finset ι)).IsCountablyGenerated := atTop_basis.isCountablyGenerated
  let π : Finset ι → H → H := fun F x ↦ ∑ i ∈ F, ⟪b i, x⟫_ℝ • b i
  have hπ_cont (F : Finset ι) : Continuous (π F) := by
    dsimp only [π]; fun_prop
  have hπ_fdist (F : Finset ι) :
      TendstoInDistribution (fun n ω ↦ π F (X n ω)) atTop (fun ω' ↦ π F (Z ω')) P P' := by
    let E_F := EuclideanSpace ℝ F
    let _ : MeasurableSpace E_F := borel E_F
    have : BorelSpace E_F := ⟨rfl⟩
    let φ : H → E_F := fun x ↦ WithLp.toLp 2 (fun i : F ↦ ⟪b i.val, x⟫_ℝ)
    let ψ : E_F → H := fun y ↦ ∑ i : F, y.ofLp i • b i.val
    have hφ_cont : Continuous φ :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ : F ↦ continuous_const.inner continuous_id)
    have hψ_cont : Continuous ψ := by
      change Continuous (fun y : EuclideanSpace ℝ F ↦ ∑ i : F, y.ofLp i • b i.val)
      fun_prop
    have hφ_lim : TendstoInDistribution (fun n ω ↦ φ (X n ω)) atTop (fun ω' ↦ φ (Z ω')) P P' := by
      refine TendstoInDistribution.of_tendsto_charFun
        (fun n ↦ hφ_cont.measurable.comp_aemeasurable (hX n).aemeasurable)
        (hφ_cont.measurable.comp_aemeasurable hZ) fun t ↦ ?_
      let u : H := ∑ i : F, t.ofLp i • b i.val
      have hinner_φ (x : H) : ⟪φ x, t⟫_ℝ = ⟪x, u⟫_ℝ := by
        rw [PiLp.inner_apply]
        simp only [φ, u, RCLike.inner_apply, RCLike.conj_to_real, inner_sum,
          inner_smul_right, real_inner_comm (b _) x]
      have hcexp_E : Continuous (fun y : E_F ↦ Complex.exp ((⟪y, t⟫_ℝ : ℂ) * Complex.I)) := by
        fun_prop
      have hcexp_R : Continuous (fun r : ℝ ↦ Complex.exp ((1 : ℝ) * (r : ℂ) * Complex.I)) := by
        fun_prop
      have hchar_X (n : ℕ) :
          charFun ((P n).map (fun ω ↦ φ (X n ω))) t =
            charFun ((P n).map (fun ω ↦ ⟪X n ω, u⟫_ℝ)) 1 := by
        have ha1 : AEMeasurable (fun ω ↦ φ (X n ω)) (P n) :=
          hφ_cont.measurable.comp_aemeasurable (hX n).aemeasurable
        have ha2 : AEMeasurable (fun ω ↦ ⟪X n ω, u⟫_ℝ) (P n) :=
          (continuous_id.inner continuous_const).measurable.comp_aemeasurable (hX n).aemeasurable
        rw [charFun_apply, charFun_apply_real,
          integral_map ha1 hcexp_E.aestronglyMeasurable,
          integral_map ha2 hcexp_R.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        simp [hinner_φ (X n ω)]
      have hchar_Z :
          charFun (P'.map (fun ω' ↦ φ (Z ω'))) t =
            charFun (P'.map (fun ω' ↦ ⟪Z ω', u⟫_ℝ)) 1 := by
        have ha1 : AEMeasurable (fun ω' ↦ φ (Z ω')) P' :=
          hφ_cont.measurable.comp_aemeasurable hZ
        have ha2 : AEMeasurable (fun ω' ↦ ⟪Z ω', u⟫_ℝ) P' :=
          (continuous_id.inner continuous_const).measurable.comp_aemeasurable hZ
        rw [charFun_apply, charFun_apply_real,
          integral_map ha1 hcexp_E.aestronglyMeasurable,
          integral_map ha2 hcexp_R.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
        simp [hinner_φ (Z ω')]
      simp_rw [hchar_X, hchar_Z]
      exact (hinner u).tendsto_charFun 1
    have hcomp := hφ_lim.continuous_comp hψ_cont
    have hψφ (x : H) : ψ (φ x) = π F x := by
      dsimp only [ψ, φ, π]
      exact Finset.sum_attach F (fun i ↦ ⟪b i, x⟫_ℝ • b i)
    simpa only [Function.comp_def, hψφ] using hcomp
  have hπ_lp (F : Finset ι) (n : ℕ) : MemLp (fun ω ↦ π F (X n ω)) 2 (P n) :=
    memLp_finset_sum_fun F fun i _ ↦
      (MemLp.const_inner (𝕜 := ℝ) (b i) (hX n)).smul (memLp_const (p := ⊤) (b i))
  have hZ_lim : TendstoInDistribution (fun F ω' ↦ π F (Z ω')) atTop Z (fun _ ↦ P') P' := by
    refine tendstoInDistribution_of_ae_tendsto
      (fun F ↦ (hπ_cont F).measurable.comp_aemeasurable hZ) hZ (ae_of_all _ fun ω' ↦ ?_)
    have hhas : HasSum (fun i : ι ↦ ⟪b i, Z ω'⟫_ℝ • b i) (Z ω') := by
      simpa only [b.repr_apply_apply] using b.hasSum_repr (Z ω')
    simpa only [π, HasSum, SummationFilter.unconditional_filter] using hhas
  refine tendstoInDistribution_of_double_limit_l2 (lₘ := (atTop : Filter (Finset ι)))
    (Pₘ := fun _ ↦ P') (fun n ↦ (hX n).aemeasurable) hπ_fdist hZ_lim ?_ fun δ hδ ↦ ?_
  · refine Filter.Eventually.of_forall fun F ↦ Filter.Eventually.of_forall fun n ↦ ?_
    simpa only [dist_eq_norm, Pi.sub_apply] using
      ((hπ_lp F n).sub (hX n)).integrable_norm_pow (by norm_num)
  · obtain ⟨F₀, hF₀⟩ := htail δ hδ
    filter_upwards [Filter.eventually_ge_atTop F₀] with F hFF₀
    filter_upwards [hF₀] with n hn
    have hmono : ∫ ω, dist (π F (X n ω)) (X n ω) ^ 2 ∂(P n) ≤
        ∫ ω, ‖X n ω - π F₀ (X n ω)‖ ^ 2 ∂(P n) := by
      have hintF : Integrable (fun ω ↦ dist (π F (X n ω)) (X n ω) ^ 2) (P n) := by
        simpa only [dist_eq_norm, Pi.sub_apply] using
          ((hπ_lp F n).sub (hX n)).integrable_norm_pow (by norm_num)
      have hintF₀ : Integrable (fun ω ↦ ‖X n ω - π F₀ (X n ω)‖ ^ 2) (P n) := by
        simpa only [Pi.sub_apply] using
          ((hX n).sub (hπ_lp F₀ n)).integrable_norm_pow (by norm_num)
      refine integral_mono hintF hintF₀ fun ω ↦ ?_
      rw [dist_comm, dist_eq_norm]
      dsimp only [π]
      rw [norm_sub_sum_inner_smul_sq b F, norm_sub_sum_inner_smul_sq b F₀]
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hFF₀ fun i _ _ ↦ sq_nonneg ⟪b i, X n ω⟫_ℝ]
    exact hmono.trans hn

/-- **One-dimensional Gaussian projection law of `hilbertGaussian 0 C`**:
for a positive trace-class operator `C : H →L[ℝ] H` on a second-countable complete real Hilbert
space `H`, if `HasLaw Z (hilbertGaussian 0 C) P'`, then for every `u : H`, `ω' ↦ ⟪Z ω', u⟫_ℝ` has
law `gaussianReal 0 (⟪C u, u⟫_ℝ).toNNReal` under `P'`. -/
theorem hasLaw_inner_hilbertGaussian_zero {Ω' : Type*} [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω'] {P' : Measure Ω'}
    {C : H →L[ℝ] H} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {Z : Ω' → H} (hZ : HasLaw Z (hilbertGaussian 0 C) P') (u : H) :
    HasLaw (fun ω' ↦ ⟪Z ω', u⟫_ℝ) (gaussianReal 0 (⟪C u, u⟫_ℝ).toNNReal) P' := by
  let μ : Measure H := hilbertGaussian 0 C
  let L : H →L[ℝ] ℝ := innerSL ℝ u
  have hL_eq : (fun x : H ↦ ⟪x, u⟫_ℝ) = L := by ext x; simp [L, real_inner_comm]
  have hmL : μ[L] = 0 := by
    rw [L.integral_comp_id_comm (IsGaussian.integrable_id (μ := μ)),
      integral_hilbertGaussian 0 C, map_zero]
  have hvL : Var[L; μ] = ⟪C u, u⟫_ℝ := by
    rw [show (L : H → ℝ) = fun z ↦ ⟪u, z⟫_ℝ from rfl, ← covarianceBilin_self
      (IsGaussian.memLp_two_id (μ := μ)), ← inner_centeredCovarianceOperator,
      centeredCovarianceOperator_hilbertGaussian 0 hpos htc]
  have hmap : μ.map (fun x : H ↦ ⟪x, u⟫_ℝ) = gaussianReal 0 (⟪C u, u⟫_ℝ).toNNReal := by
    rw [hL_eq, IsGaussian.map_eq_gaussianReal L, hmL, hvL]
  have hf_meas : Measurable (fun x : H ↦ ⟪x, u⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  refine ⟨hf_meas.comp_aemeasurable hZ.aemeasurable, ?_⟩
  have hcomp : (fun ω' ↦ ⟪Z ω', u⟫_ℝ) = (fun x : H ↦ ⟪x, u⟫_ℝ) ∘ Z := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (g := fun x : H ↦ ⟪x, u⟫_ℝ)
    hf_meas.aemeasurable hZ.aemeasurable, hZ.map_eq, hmap]

/-- **Hilbert-Gaussian Cramér–Wold and tail-trace convergence theorem**:
for a positive trace-class operator `C : H →L[ℝ] H`, `HasLaw Z (hilbertGaussian 0 C) P'`, and
`b : HilbertBasis ι ℝ H`, if `X : (n : ℕ) → Ω n → H` (`MemLp (X n) 2 (P n)`) satisfies:
1. `⟪X n, u⟫_ℝ →d gaussianReal 0 (⟪C u, u⟫_ℝ).toNNReal` as `n → ∞` for every `u : H`;
2. for every `ε > 0`, there exists `F : Finset ι` such that eventually in `n`,
   `(∑' i : {j : ι // j ∉ F}, ∫ ω, ⟪b i.1, X n ω⟫_ℝ ^ 2 ∂(P n)) ≤ ε`,

then `X` converges in distribution to `Z` along `atTop`. -/
theorem tendsto_hilbertGaussian_of_tendsto_inner_and_tail_trace {ι Ω' : Type*}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {C : H →L[ℝ] H} (hpos : C.IsPositive)
    (htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {X : (n : ℕ) → Ω n → H} {Z : Ω' → H} (hX : ∀ n, MemLp (X n) 2 (P n))
    (hZ : HasLaw Z (hilbertGaussian 0 C) P') (b : HilbertBasis ι ℝ H)
    (hinner : ∀ u : H, TendstoInDistribution (fun n ω ↦ ⟪X n ω, u⟫_ℝ) atTop (id : ℝ → ℝ) P
      (gaussianReal 0 (⟪C u, u⟫_ℝ).toNNReal))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ F : Finset ι, ∀ᶠ n in atTop,
      (∑' i : {j : ι // j ∉ F}, ∫ ω, ⟪b i.val, X n ω⟫_ℝ ^ 2 ∂(P n)) ≤ ε) :
    TendstoInDistribution X atTop Z P P' := by
  refine tendstoInDistribution_hilbert_of_inner_and_tail hX hZ.aemeasurable b (fun u ↦ ?_)
    fun ε hε ↦ ?_
  · have hZu := hasLaw_inner_hilbertGaussian_zero hpos htc hZ u
    refine ⟨(hinner u).forall_aemeasurable, hZu.aemeasurable, ?_⟩
    have hlim : ((gaussianReal 0 (⟪C u, u⟫_ℝ).toNNReal).map id).toProbabilityMeasure =
        (P'.map (fun ω' ↦ ⟪Z ω', u⟫_ℝ)).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective (by simp [hZu.map_eq])
    exact hlim ▸ (hinner u).tendsto
  · obtain ⟨F, hF⟩ := htail ε hε
    refine ⟨F, hF.mono fun n hn ↦ ?_⟩
    rwa [integral_norm_sub_sum_repr_sq_eq_tsum (hX n) b F]

end HilbertCramerWoldTail

/-! ### 5. Hilbert-Gaussian Karhunen–Loève and Chi-Squared Quadratic Forms -/

section HilbertGaussianQuadraticForms

variable {H Ω' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace Ω'] {P' : Measure Ω'}

/-- **Chi-squared law of inverse-eigenvalue-weighted Hilbert-Gaussian projections**:
for a centered Gaussian Borel measure `μ` (`μ[id] = 0`) on a second-countable complete real Hilbert
space `H`, an orthonormal family `v : J → H` (`[Fintype J]`) of eigenvectors
`centeredCovarianceOperator μ (v j) = lam j • v j` with `0 < lam j`, and `HasLaw Z μ P'`, the
quadratic form `ω' ↦ ∑ j, (lam j)⁻¹ * ⟪Z ω', v j⟫_ℝ ^ 2` has law
`TauCeti.Probability.chiSquaredMeasure (Fintype.card J)` under `P'`. -/
theorem hasLaw_sum_inv_mul_sq_inner_chiSquared_card {J : Type*} [Fintype J]
    {Z : Ω' → H} {μ : Measure H} [IsGaussian μ] (hZ : HasLaw Z μ P') (hmean : μ[id] = 0)
    {v : J → H} (hv : Orthonormal ℝ v) {lam : J → ℝ} (hlam : ∀ j, 0 < lam j)
    (heig : ∀ j, centeredCovarianceOperator μ (v j) = lam j • v j) :
    HasLaw (fun ω' ↦ ∑ j : J, (lam j)⁻¹ * ⟪Z ω', v j⟫_ℝ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (Fintype.card J)) P' := by
  have hmean' : ∫ x : H, x ∂μ = 0 := by simpa using hmean
  let N : J → H → ℝ := fun j x ↦ (√(lam j))⁻¹ * ⟪x, v j⟫_ℝ
  have hN_law (j : J) : HasLaw (N j) (gaussianReal 0 1) μ := by
    have h := IsGaussian.hasLaw_inv_sqrt_mul_inner_sub_mean_of_eigenvector
      (hv.1 j) (hlam j) (heig j)
    simpa only [N, hmean, sub_zero] using h
  have hN_indep : iIndepFun N μ := by
    have h := (IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_ortho heig hv.2).comp
      (fun j (u : ℝ) ↦ (√(lam j))⁻¹ * u) (fun _ ↦ by fun_prop)
    refine h.congr fun j ↦ ae_of_all _ fun x ↦ ?_
    simp [N, hmean']
  let Φ : H → ℝ := fun x ↦ ∑ j : J, (lam j)⁻¹ * ⟪x, v j⟫_ℝ ^ 2
  have hΦ_eq : Φ = fun x ↦ ∑ j : J, (N j x) ^ 2 := by
    ext x; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [N, mul_pow, inv_pow, Real.sq_sqrt (hlam j).le]
  have hΦ_cont : Continuous Φ := by dsimp only [Φ]; fun_prop
  have hΦ_law : HasLaw Φ (TauCeti.Probability.chiSquaredMeasure (Fintype.card J)) μ :=
    hΦ_eq ▸ TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hN_indep hN_law
  refine ⟨hΦ_cont.measurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
  have hcomp : (fun ω' ↦ ∑ j : J, (lam j)⁻¹ * ⟪Z ω', v j⟫_ℝ ^ 2) = Φ ∘ Z := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hΦ_cont.measurable.aemeasurable hZ.aemeasurable,
    hZ.map_eq, hΦ_law.map_eq]

/-- **Rescaled chi-squared law of finite Hilbert-Gaussian eigenmode projections**:
if `HasLaw Z μ P'` where `μ` is centered Gaussian with `centeredCovarianceOperator μ = κ • C`
(`0 < κ`), `v : Fin q → H` is `Orthonormal ℝ v`, and `C (v j) = η j • v j` with `0 < η j`, then
`ω' ↦ κ⁻¹ * ∑ j : Fin q, (η j)⁻¹ * ⟪Z ω', v j⟫_ℝ ^ 2` has law
`TauCeti.Probability.chiSquaredMeasure q` under `P'`. -/
theorem hasLaw_inv_mul_sum_inv_mul_sq_inner_chiSquared {q : ℕ}
    {Z : Ω' → H} {μ : Measure H} [IsGaussian μ] (hZ : HasLaw Z μ P') (hmean : μ[id] = 0)
    {κ : ℝ} {C : H →L[ℝ] H} (hcov : centeredCovarianceOperator μ = κ • C) (hκ : 0 < κ)
    {v : Fin q → H} (hv : Orthonormal ℝ v) {η : Fin q → ℝ} (hη : ∀ j, 0 < η j)
    (heig : ∀ j, C (v j) = η j • v j) :
    HasLaw (fun ω' ↦ κ⁻¹ * ∑ j : Fin q, (η j)⁻¹ * ⟪Z ω', v j⟫_ℝ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure q) P' := by
  have heig' (j : Fin q) : centeredCovarianceOperator μ (v j) = (κ * η j) • v j := by
    rw [hcov, smul_apply, heig j, smul_smul]
  have hlaw := hasLaw_sum_inv_mul_sq_inner_chiSquared_card hZ hmean hv
    (fun j ↦ mul_pos hκ (hη j)) heig'
  rw [Fintype.card_fin] at hlaw
  refine hlaw.congr (ae_of_all _ fun ω' ↦ ?_)
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_inv, mul_assoc]

private lemma map_coord_inner_eq_pi_stdGaussian {J : Type*} [Fintype J]
    {μ : Measure H} [IsGaussian μ] (hmean : μ[id] = 0)
    {κ : ℝ} {C : H →L[ℝ] H} (hcov : centeredCovarianceOperator μ = κ • C) (hκ : 0 ≤ κ)
    {v : J → H} (hv : Orthonormal ℝ v) {η : J → ℝ} (hη : ∀ j, 0 ≤ η j)
    (heig : ∀ j, C (v j) = η j • v j) :
    μ.map (fun x : H ↦ fun j : J ↦ ⟪x, v j⟫_ℝ) =
      (Measure.pi fun _ : J ↦ gaussianReal 0 1).map (fun z : J → ℝ ↦ fun j ↦ √(κ * η j) * z j) := by
  have hmean' : ∫ x : H, x ∂μ = 0 := by simpa using hmean
  have heig' (j : J) : centeredCovarianceOperator μ (v j) = (κ * η j) • v j := by
    rw [hcov, smul_apply, heig j, smul_smul]
  have hind : iIndepFun (fun j (x : H) ↦ ⟪x, v j⟫_ℝ) μ := by
    refine (IsGaussian.iIndepFun_inner_sub_mean_of_pairwise_ortho heig' hv.2).congr
      fun j ↦ ae_of_all _ fun x ↦ ?_
    simp [hmean']
  have hcoord_map (j : J) :
      μ.map (fun x : H ↦ ⟪x, v j⟫_ℝ) =
        (gaussianReal 0 1).map (fun u : ℝ ↦ √(κ * η j) * u) := by
    let L : H →L[ℝ] ℝ := innerSL ℝ (v j)
    have hL_eq : (fun x : H ↦ ⟪x, v j⟫_ℝ) = L := by ext x; simp [L, real_inner_comm]
    have h1 : μ.map L = gaussianReal (μ[L]) (Var[L; μ]).toNNReal := IsGaussian.map_eq_gaussianReal L
    have hmL : μ[L] = 0 := by
      rw [L.integral_comp_id_comm (IsGaussian.integrable_id (μ := μ)), hmean', map_zero]
    have hvL : Var[L; μ] = κ * η j := by
      rw [show (L : H → ℝ) = fun z ↦ ⟪v j, z⟫_ℝ from rfl, ← covarianceBilin_self
        (IsGaussian.memLp_two_id (μ := μ)), ← inner_centeredCovarianceOperator, heig' j,
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv.1 j, one_pow, mul_one]
    have h2 : (gaussianReal 0 1).map (fun u : ℝ ↦ √(κ * η j) * u) =
        gaussianReal (√(κ * η j) * 0)
          (NNReal.mk (√(κ * η j) ^ 2) (sq_nonneg _) * 1) := by
      simpa only [id_eq] using
        (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (√(κ * η j))).map_eq
    have hv_eq : NNReal.mk (√(κ * η j) ^ 2) (sq_nonneg _) * 1 = (κ * η j).toNNReal := by
      ext; simp [Real.sq_sqrt (mul_nonneg hκ (hη j)), max_eq_left (mul_nonneg hκ (hη j))]
    rw [mul_zero, hv_eq] at h2
    rw [hL_eq, h1, hmL, hvL, h2.symm]
  have hpi_eq := (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ by fun_prop).mp hind
  have hmap_pi := Measure.pi_map_pi (μ := fun _ : J ↦ gaussianReal 0 1)
    (f := fun j (u : ℝ) ↦ √(κ * η j) * u) (fun _ ↦ by fun_prop)
  rw [hpi_eq, hmap_pi]
  congr 1; funext j; exact hcoord_map j

/-- **Karhunen–Loève finite quadratic-form distribution on standard Gaussian product space**:
if `HasLaw Z μ P'` where `μ` is centered Gaussian with `centeredCovarianceOperator μ = κ • C`
(`0 ≤ κ`), `v : Fin q → H` is `Orthonormal ℝ v`, and `C (v j) = η j • v j` with `0 ≤ η j`, then
`ω' ↦ ∑ j : Fin q, ⟪Z ω', v j⟫_ℝ ^ 2` under `P'` and
`z ↦ κ * ∑ j : Fin q, η j * (z j) ^ 2` under `Measure.pi (fun _ : Fin q ↦ gaussianReal 0 1)` are
identically distributed. -/
theorem identDistrib_sum_sq_inner_pi_stdGaussian {q : ℕ}
    {Z : Ω' → H} {μ : Measure H} [IsGaussian μ] (hZ : HasLaw Z μ P') (hmean : μ[id] = 0)
    {κ : ℝ} {C : H →L[ℝ] H} (hcov : centeredCovarianceOperator μ = κ • C) (hκ : 0 ≤ κ)
    {v : Fin q → H} (hv : Orthonormal ℝ v) {η : Fin q → ℝ} (hη : ∀ j, 0 ≤ η j)
    (heig : ∀ j, C (v j) = η j • v j) :
    IdentDistrib (fun ω' ↦ ∑ j : Fin q, ⟪Z ω', v j⟫_ℝ ^ 2)
      (fun z : Fin q → ℝ ↦ κ * ∑ j : Fin q, η j * (z j) ^ 2) P'
      (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) := by
  let S : (Fin q → ℝ) → ℝ := fun y ↦ ∑ j : Fin q, (y j) ^ 2
  have hS_meas : Measurable S := by dsimp only [S]; fun_prop
  let G : H → Fin q → ℝ := fun x j ↦ ⟪x, v j⟫_ℝ
  have hG_meas : Measurable G := Measurable.of_eval fun j ↦ by
    dsimp only [G]; exact (continuous_id.inner continuous_const).measurable
  let M : (Fin q → ℝ) → Fin q → ℝ := fun z j ↦ √(κ * η j) * z j
  have hM_meas : Measurable M := Measurable.of_eval fun j ↦ by
    dsimp only [M]; exact measurable_const.mul (measurable_pi_apply j)
  have hSM : (fun z : Fin q → ℝ ↦ κ * ∑ j : Fin q, η j * (z j) ^ 2) = S ∘ M := by
    ext z; simp only [Function.comp_apply, S, M, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hκ (hη j)), mul_assoc]
  have hSGZ : (fun ω' ↦ ∑ j : Fin q, ⟪Z ω', v j⟫_ℝ ^ 2) = (S ∘ G) ∘ Z := rfl
  refine ⟨hSGZ ▸ (hS_meas.comp hG_meas).comp_aemeasurable hZ.aemeasurable,
    hSM ▸ (hS_meas.comp hM_meas).aemeasurable, ?_⟩
  rw [hSGZ, ← AEMeasurable.map_map_of_aemeasurable (hS_meas.comp hG_meas).aemeasurable
    hZ.aemeasurable, hZ.map_eq, ← Measure.map_map hS_meas hG_meas,
    map_coord_inner_eq_pi_stdGaussian hmean hcov hκ hv hη heig,
    Measure.map_map hS_meas hM_meas, hSM]

/-- **Canonical i.i.d. standard-normal representation of finite Hilbert-Gaussian quadratic forms**:
under `P₀ = Measure.pi (fun _ : Fin q ↦ gaussianReal 0 1)`, the coordinate projections `z ↦ z j`
are mutually independent standard normal variables and `z ↦ κ * ∑ j : Fin q, η j * (z j) ^ 2` has
the same law as `ω' ↦ ∑ j : Fin q, ⟪Z ω', v j⟫_ℝ ^ 2` under `P'`. -/
theorem exists_iid_stdGaussian_hasLaw_sum_sq_inner {q : ℕ}
    {Z : Ω' → H} {μ : Measure H} [IsGaussian μ] (hZ : HasLaw Z μ P') (hmean : μ[id] = 0)
    {κ : ℝ} {C : H →L[ℝ] H} (hcov : centeredCovarianceOperator μ = κ • C) (hκ : 0 ≤ κ)
    {v : Fin q → H} (hv : Orthonormal ℝ v) {η : Fin q → ℝ} (hη : ∀ j, 0 ≤ η j)
    (heig : ∀ j, C (v j) = η j • v j) :
    let P₀ : Measure (Fin q → ℝ) := Measure.pi fun _ : Fin q ↦ gaussianReal 0 1
    iIndepFun (fun (j : Fin q) (z : Fin q → ℝ) ↦ z j) P₀ ∧
      (∀ j : Fin q, HasLaw (fun z : Fin q → ℝ ↦ z j) (gaussianReal 0 1) P₀) ∧
      HasLaw (fun ω' ↦ ∑ j : Fin q, ⟪Z ω', v j⟫_ℝ ^ 2)
        (P₀.map (fun z : Fin q → ℝ ↦ κ * ∑ j : Fin q, η j * (z j) ^ 2)) P' := by
  intro P₀
  have hid := identDistrib_sum_sq_inner_pi_stdGaussian hZ hmean hcov hκ hv hη heig
  refine ⟨?_, fun j ↦ ⟨measurable_pi_apply j |>.aemeasurable, ?_⟩, hid.aemeasurable_fst, hid.map_eq⟩
  · exact (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (measurable_pi_apply j).aemeasurable).mpr <| by
      simp only [P₀, show (fun ω : Fin q → ℝ ↦ fun i ↦ ω i) = id from rfl, Measure.map_id]
      congr 1; funext j
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin q ↦ gaussianReal 0 1) j).map_eq.symm
  · exact (MeasureTheory.measurePreserving_eval (fun _ : Fin q ↦ gaussianReal 0 1) j).map_eq

private lemma tsum_eq_toReal_tsum_ofReal {α : Type*} {f : ℕ → α → ℝ}
    (hnn : ∀ j z, 0 ≤ f j z) (z : α) :
    (∑' j : ℕ, f j z) = (∑' j : ℕ, ENNReal.ofReal (f j z)).toReal := by
  by_cases hs : Summable fun j ↦ f j z
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hnn j z) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ hnn j z)]
  · rw [tsum_eq_zero_of_not_summable hs]
    have htop : (∑' j : ℕ, ENNReal.ofReal (f j z)) = ∞ := by
      by_contra hne
      have hsum := ENNReal.summable_toReal hne
      exact hs (hsum.congr fun j ↦ ENNReal.toReal_ofReal (hnn j z))
    rw [htop, ENNReal.toReal_top]

variable [IsProbabilityMeasure P']

/-- **Infinite-series Karhunen–Loève norm-squared law on `Measure.infinitePi`**:
if `HasLaw Z μ P'` where `μ` is centered Gaussian with `centeredCovarianceOperator μ = κ • C`
(`0 ≤ κ`), and `b : HilbertBasis ℕ ℝ H` satisfies `C (b j) = η j • b j` with `0 ≤ η j` and
`Summable η`, then under `P_inf = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` the series
`∑' j : ℕ, η j * (z j) ^ 2` is almost surely summable and `z ↦ κ * ∑' j : ℕ, η j * (z j) ^ 2` is
identically distributed with `ω' ↦ ‖Z ω'‖ ^ 2` under `P'`. -/
theorem identDistrib_norm_sq_infinitePi_stdGaussian
    {Z : Ω' → H} {μ : Measure H} [IsGaussian μ] (hZ : HasLaw Z μ P') (hmean : μ[id] = 0)
    {κ : ℝ} {C : H →L[ℝ] H} (hcov : centeredCovarianceOperator μ = κ • C) (hκ : 0 ≤ κ)
    (b : HilbertBasis ℕ ℝ H) {η : ℕ → ℝ} (hη : ∀ j, 0 ≤ η j) (hsum : Summable η)
    (heig : ∀ j, C (b j) = η j • b j) :
    (∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1),
      Summable fun j : ℕ ↦ η j * (z j) ^ 2) ∧
    IdentDistrib (fun ω' ↦ ‖Z ω'‖ ^ 2)
      (fun z : ℕ → ℝ ↦ κ * ∑' j : ℕ, η j * (z j) ^ 2) P'
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by
  let P_inf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let f : ℕ → (ℕ → ℝ) → ℝ := fun j z ↦ η j * (z j) ^ 2
  have hf_nn (j : ℕ) (z : ℕ → ℝ) : 0 ≤ f j z := mul_nonneg (hη j) (sq_nonneg _)
  have hf_meas (j : ℕ) : Measurable (f j) :=
    measurable_const.mul ((measurable_pi_apply j).pow_const 2)
  have htsum_meas : Measurable fun z : ℕ → ℝ ↦ κ * ∑' j : ℕ, f j z := by
    simp_rw [tsum_eq_toReal_tsum_ofReal hf_nn]
    exact measurable_const.mul
      ((Measurable.tsum fun j ↦ (hf_meas j).ennreal_ofReal).ennreal_toReal)
  have hlint_lt_top : (∫⁻ z, (∑' j : ℕ, ENNReal.ofReal (f j z)) ∂P_inf) < ∞ := by
    rw [lintegral_tsum fun j ↦ (hf_meas j).ennreal_ofReal.aemeasurable]
    have hterm (j : ℕ) : (∫⁻ z, ENNReal.ofReal (f j z) ∂P_inf) = ENNReal.ofReal (η j) := by
      have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) j
      have h1 : (∫⁻ z, ENNReal.ofReal (f j z) ∂P_inf) =
          ∫⁻ u : ℝ, ENNReal.ofReal (η j * u ^ 2) ∂(gaussianReal 0 1) := by
        rw [← hmap, lintegral_map (by fun_prop) (measurable_pi_apply j)]
      have hu2_int : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 1) := by
        simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
          (memLp_id_gaussianReal (2 : ℝ≥0) (μ := 0) (v := 1)).integrable_norm_pow (by norm_num)
      have hu2_eq : ∫ u : ℝ, u ^ 2 ∂(gaussianReal 0 1) = 1 := by
        have hv : Var[id; gaussianReal 0 1] = ((1 : ℝ≥0) : ℝ) := variance_id_gaussianReal
        rw [variance_eq_integral measurable_id.aemeasurable] at hv
        simp only [id_eq, integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
        exact hv
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hu2_int.const_mul (η j))
        (ae_of_all _ fun u ↦ mul_nonneg (hη j) (sq_nonneg u)), integral_const_mul, hu2_eq, mul_one]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hη hsum]
    exact ENNReal.ofReal_lt_top
  have hae_sum : ∀ᵐ z ∂P_inf, Summable fun j : ℕ ↦ f j z := by
    filter_upwards [ae_lt_top (Measurable.tsum fun j ↦ (hf_meas j).ennreal_ofReal)
      hlint_lt_top.ne] with z hz
    exact (ENNReal.summable_toReal hz.ne).congr fun j ↦ ENNReal.toReal_ofReal (hf_nn j z)
  refine ⟨hae_sum, (continuous_norm.pow 2).measurable.comp_aemeasurable hZ.aemeasurable,
    htsum_meas.aemeasurable, ?_⟩
  let S_Z : ℕ → Ω' → ℝ := fun N ω' ↦ ∑ j : Fin N, ⟪Z ω', b j⟫_ℝ ^ 2
  let S_W : ℕ → (ℕ → ℝ) → ℝ := fun N z ↦ κ * ∑ j : Fin N, η j * (z j) ^ 2
  have hSZ_lim : TendstoInDistribution S_Z atTop (fun ω' ↦ ‖Z ω'‖ ^ 2) (fun _ ↦ P') P' := by
    refine tendstoInDistribution_of_ae_tendsto
      (fun N ↦ Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        ((continuous_id.inner continuous_const).measurable.comp_aemeasurable hZ.aemeasurable
          ).pow_const 2)
      ((continuous_norm.pow 2).measurable.comp_aemeasurable hZ.aemeasurable)
      (ae_of_all _ fun ω' ↦ ?_)
    have hparseval : HasSum (fun j : ℕ ↦ ⟪Z ω', b j⟫_ℝ ^ 2) (‖Z ω'‖ ^ 2) := by
      simpa only [RCLike.conj_to_real, real_inner_comm (b _) (Z ω'), ← sq,
        real_inner_self_eq_norm_sq] using b.hasSum_inner_mul_inner (Z ω') (Z ω')
    have hsum_eq (N : ℕ) : S_Z N ω' = ∑ j ∈ Finset.range N, ⟪Z ω', b j⟫_ℝ ^ 2 :=
      Fin.sum_univ_eq_sum_range (fun j ↦ ⟪Z ω', b j⟫_ℝ ^ 2) N
    simpa only [hsum_eq] using hparseval.tendsto_sum_nat
  have hSW_meas (N : ℕ) : Measurable (S_W N) := by
    dsimp only [S_W]
    exact measurable_const.mul
      (Finset.measurable_fun_sum Finset.univ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply (a := (j : ℕ))).pow_const 2))
  have hSW_lim : TendstoInDistribution S_W atTop (fun z : ℕ → ℝ ↦ κ * ∑' j : ℕ, f j z)
      (fun _ ↦ P_inf) P_inf := by
    refine tendstoInDistribution_of_ae_tendsto (fun N ↦ (hSW_meas N).aemeasurable)
      htsum_meas.aemeasurable (hae_sum.mono fun z hz ↦ ?_)
    have hsum_eq (N : ℕ) : S_W N z = κ * ∑ j ∈ Finset.range N, f j z := by
      dsimp only [S_W, f]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ η j * (z j) ^ 2) N]
    simpa only [hsum_eq] using (hz.hasSum.tendsto_sum_nat).const_mul κ
  have hmap_N (N : ℕ) : P'.map (S_Z N) = P_inf.map (S_W N) := by
    have hidN := identDistrib_sum_sq_inner_pi_stdGaussian (q := N) hZ hmean hcov hκ
      (b.orthonormal.comp (Fin.val : Fin N → ℕ) Fin.val_injective) (fun j ↦ hη j)
      (fun j ↦ heig j)
    let R : (ℕ → ℝ) → Fin N → ℝ := fun z j ↦ z j
    have hR_meas : Measurable R := Measurable.of_eval fun j ↦ measurable_pi_apply (j : ℕ)
    have hR_map : P_inf.map R = Measure.pi fun _ : Fin N ↦ gaussianReal 0 1 := by
      have hind := (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ gaussianReal 0 1)).precomp (Fin.val_injective (n := N))
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun j ↦
        (measurable_pi_apply (j.val : ℕ)).aemeasurable).mp hind]
      congr 1; funext j; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) (j : ℕ)
    let Q : (Fin N → ℝ) → ℝ := fun z ↦ κ * ∑ j : Fin N, η j * (z j) ^ 2
    have hQ_meas : Measurable Q := by dsimp only [Q]; fun_prop
    have hSZ_eq : S_Z N = fun ω' ↦ ∑ j : Fin N, ⟪Z ω', (b ∘ Fin.val) j⟫_ℝ ^ 2 := rfl
    rw [hSZ_eq, hidN.map_eq, ← hR_map, Measure.map_map hQ_meas hR_meas]
    rfl
  have hSZ_lim2 : TendstoInDistribution S_Z atTop (fun z : ℕ → ℝ ↦ κ * ∑' j : ℕ, f j z)
      (fun _ ↦ P') P_inf :=
    ⟨hSZ_lim.forall_aemeasurable, hSW_lim.aemeasurable_limit,
      hSW_lim.tendsto.congr fun N ↦ ProbabilityMeasure.toMeasure_injective (by simp [hmap_N N])⟩
  exact tendstoInDistribution_unique S_Z hSZ_lim hSZ_lim2

/-- **`HasLaw` pushforward form of the infinite Karhunen–Loève norm-squared series**:
under the hypotheses of `ProbabilityTheory.identDistrib_norm_sq_infinitePi_stdGaussian`,
`ω' ↦ ‖Z ω'‖ ^ 2` has law `(Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1).map
(fun z ↦ κ * ∑' j : ℕ, η j * (z j) ^ 2)` under `P'`. -/
theorem hasLaw_norm_sq_map_infinitePi_stdGaussian
    {Z : Ω' → H} {μ : Measure H} [IsGaussian μ] (hZ : HasLaw Z μ P') (hmean : μ[id] = 0)
    {κ : ℝ} {C : H →L[ℝ] H} (hcov : centeredCovarianceOperator μ = κ • C) (hκ : 0 ≤ κ)
    (b : HilbertBasis ℕ ℝ H) {η : ℕ → ℝ} (hη : ∀ j, 0 ≤ η j) (hsum : Summable η)
    (heig : ∀ j, C (b j) = η j • b j) :
    HasLaw (fun ω' ↦ ‖Z ω'‖ ^ 2)
      ((Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1).map
        (fun z : ℕ → ℝ ↦ κ * ∑' j : ℕ, η j * (z j) ^ 2)) P' := by
  have hid := (identDistrib_norm_sq_infinitePi_stdGaussian hZ hmean hcov hκ b hη hsum heig).2
  exact ⟨hid.aemeasurable_fst, hid.map_eq⟩

end HilbertGaussianQuadraticForms

/-! ### 6. Scale-Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- **Scale sharpness of `chiSquaredMeasure`**: for any positive degrees of freedom `0 < k` and any
scale `κ ≠ 1`, pushing `TauCeti.Probability.chiSquaredMeasure k` forward by `(κ * ·)` yields a
measure strictly distinct from `TauCeti.Probability.chiSquaredMeasure k`. -/
theorem map_mul_chiSquaredMeasure_ne {k κ : ℝ} (hk : 0 < k) (hκ : κ ≠ 1) :
    (TauCeti.Probability.chiSquaredMeasure k).map (κ * ·) ≠
      TauCeti.Probability.chiSquaredMeasure k := fun heq ↦ by
  have h1 : ∫ x : ℝ, x ∂((TauCeti.Probability.chiSquaredMeasure k).map (κ * ·)) = κ * k := by
    rw [integral_map (by fun_prop) (by fun_prop),
      integral_const_mul, TauCeti.Probability.integral_id_chiSquaredMeasure hk.le]
  have h2 : ∫ x : ℝ, x ∂(TauCeti.Probability.chiSquaredMeasure k) = k :=
    TauCeti.Probability.integral_id_chiSquaredMeasure hk.le
  rw [heq, h2] at h1
  exact hκ (mul_right_cancel₀ hk.ne' (h1.symm.trans (one_mul k).symm))

/-- **Active non-vacuity and scale-sharpness witness on `EuclideanSpace ℝ (Fin 2)`**:
for `κ = 2 / 3` and distinct positive eigenvalues `η = ![2, 3]` along the canonical orthonormal
basis `b` of `EuclideanSpace ℝ (Fin 2)`, the centered Gaussian measure
`μ = hilbertGaussian 0 (κ • C)` satisfies:
1. the `κ⁻¹`-normalized quadratic form `z ↦ κ⁻¹ * ∑ j : Fin 2, (η j)⁻¹ * ⟪z, b j⟫_ℝ ^ 2` has law
   `TauCeti.Probability.chiSquaredMeasure 2`;
2. omitting the `κ⁻¹` factor fails (`¬ HasLaw (fun z ↦ ∑ j : Fin 2, (η j)⁻¹ * ⟪z, b j⟫_ℝ ^ 2)
   (TauCeti.Probability.chiSquaredMeasure 2) μ`). -/
theorem exists_hilbertGaussian_chiSquared_euclidean2_witness :
    let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel (EuclideanSpace ℝ (Fin 2))
    have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
    ∃ (C : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (η : Fin 2 → ℝ),
      let κ : ℝ := 2 / 3
      let μ : Measure (EuclideanSpace ℝ (Fin 2)) := hilbertGaussian 0 (κ • C)
      (∀ j, 0 < η j) ∧ η 0 ≠ η 1 ∧ (∀ j, C (b j) = η j • b j) ∧
      HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ κ⁻¹ * ∑ j : Fin 2, (η j)⁻¹ * ⟪z, b j⟫_ℝ ^ 2)
        (TauCeti.Probability.chiSquaredMeasure 2) μ ∧
      ¬ HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ ∑ j : Fin 2, (η j)⁻¹ * ⟪z, b j⟫_ℝ ^ 2)
        (TauCeti.Probability.chiSquaredMeasure 2) μ := by
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel (EuclideanSpace ℝ (Fin 2))
  have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
  let b : HilbertBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis
  let η : Fin 2 → ℝ := ![2, 3]
  have hη_pos (j : Fin 2) : 0 < η j := by fin_cases j <;> norm_num [η]
  have hη_ne : η 0 ≠ η 1 := by norm_num [η]
  have hsum_abs : Summable fun j : Fin 2 ↦ |η j| := Summable.of_finite
  have hbdd : Memℓp η ∞ := memℓp_infty ⟨3, by rintro _ ⟨j, rfl⟩; fin_cases j <;> norm_num [η]⟩
  let C := hilbertBasisDiagCLM b η
  have hC_eig (j : Fin 2) : C (b j) = η j • b j := hilbertBasisDiagCLM_apply_basis b hbdd j
  let κ : ℝ := 2 / 3
  have hκ_pos : 0 < κ := by norm_num [κ]
  have hκC_pos : (κ • C).IsPositive :=
    (isPositive_hilbertBasisDiagCLM b fun j ↦ (hη_pos j).le).smul_of_nonneg hκ_pos.le
  have hκC_tc : κ • C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).finiteSubmodule :=
    Submodule.smul_mem _ κ (hilbertBasisDiagCLM_mem_traceClass b hsum_abs)
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := hilbertGaussian 0 (κ • C)
  have hcov : centeredCovarianceOperator μ = κ • C :=
    centeredCovarianceOperator_hilbertGaussian 0 hκC_pos hκC_tc
  have hmean : μ[id] = 0 := integral_id_hilbertGaussian 0 (κ • C)
  have hpos_law : HasLaw
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ κ⁻¹ * ∑ j : Fin 2, (η j)⁻¹ * ⟪z, b j⟫_ℝ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure 2) μ :=
    hasLaw_inv_mul_sum_inv_mul_sq_inner_chiSquared (HasLaw.id (μ := μ)) hmean hcov hκ_pos
      b.orthonormal hη_pos hC_eig
  refine ⟨C, b, η, hη_pos, hη_ne, hC_eig, hpos_law, fun hbad ↦ ?_⟩
  have hscaled : (TauCeti.Probability.chiSquaredMeasure 2).map (κ * ·) =
      TauCeti.Probability.chiSquaredMeasure 2 := by
    have hm : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
        κ⁻¹ * ∑ j : Fin 2, (η j)⁻¹ * ⟪z, b j⟫_ℝ ^ 2) := by fun_prop
    conv_lhs => rw [← hpos_law.map_eq]
    rw [Measure.map_map (measurable_const_mul κ) hm]
    have hcomp : ((κ * ·) ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦
        κ⁻¹ * ∑ j : Fin 2, (η j)⁻¹ * ⟪z, b j⟫_ℝ ^ 2) =
        fun z : EuclideanSpace ℝ (Fin 2) ↦ ∑ j : Fin 2, (η j)⁻¹ * ⟪z, b j⟫_ℝ ^ 2 := by
      ext z
      simp only [Function.comp_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hκ_pos.ne', one_mul]
    rw [hcomp, hbad.map_eq]
  exact map_mul_chiSquaredMeasure_ne (k := 2) (by norm_num) (by norm_num [κ]) hscaled

end Witnesses

end ProbabilityTheory
