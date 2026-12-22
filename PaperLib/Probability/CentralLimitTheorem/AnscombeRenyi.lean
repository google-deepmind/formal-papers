module

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import TauCeti.Probability.Renewal.StrongLaw

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Independence.InfinitePi

/-!
# Filter-Indexed and Multivariate Anscombe–Rényi Central Limit Theorems

Extends Anscombe's random-index convergence and stopped i.i.d. central limit theorem from `ℕ` to
countably generated filters `l : Filter J` (`t : ℝ`, `t : ℝ≥0`, `n : ℕ` along `atTop`) and to
`EuclideanSpace ℝ ι`, allowing dependent stopping indices `N` and singular covariance matrices `Σ`:

1. **Filter-indexed Anscombe transfer**: a.e.-to-in-measure convergence and metric Anscombe
   random-index `TendstoInMeasure` / `TendstoInDistribution` along countably generated filters.
2. **Filter-indexed univariate & multivariate Anscombe–Rényi CLTs**: via sequential reduction and
   Cramér–Wold projections, stopped i.i.d. `L²` sums with `(N j : ℝ) / a j → θ > 0` in `P`-measure
   converge in distribution under `(√(a j))⁻¹` (`multivariateGaussian 0 (θ • Σ)`, with `μ = 0`,
   `Finset.Icc 1 (N j ω)`, and `ProbabilityMeasure` forms), `(√(θ * a j))⁻¹`, and `(√(N j ω : ℝ))⁻¹`
   (`multivariateGaussian 0 Σ`).
3. **Renewal-stopped CLTs and counterexamples**: `renewalCountNat`-stopped Euclidean CLTs along
   random horizons `U : J → Ω → ℝ≥0`, continuous time `t : ℝ`, and delayed discrete time
   `n - R ω` / `n - r`, plus sharpness counterexamples on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `MeasureTheory.tendstoInMeasure_of_tendsto_ae_filter`,
  `MeasureTheory.tendstoInMeasure_dist_comp_randomIndex_filter`,
  `MeasureTheory.tendstoInDistribution_comp_randomIndex_filter`
* `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_stopped_sum_sub_filter`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_stopped_sum_sub_filter`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_randomIndex_mul_stopped_sum_sub_filter`
* `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_stopped_sum_sub_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_stopped_sum_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_stopped_sum_Icc_multivariateGaussian`,
  `ProbabilityTheory.tendsto_probabilityMeasure_inv_sqrt_smul_stopped_sum_sub_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_smul_stopped_sum_sub_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_randomIndex_smul_stopped_sum_multivariate`
* `ProbabilityTheory.ae_tendsto_renewalCountNat_div_of_integrable`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_renewalCountNat_sum_sub`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_renewalCountNat_sum_real`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_renewalCountNat_sum_nat_random_sub`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_renewalCountNat_sum_nat_sub`
* `ProbabilityTheory.exists_not_tendstoInDistribution_uncentered_stopped_sum`,
  `ProbabilityTheory.exists_not_tendstoInDistribution_stopped_sum_zero_rate`

## References

* Volker Betz, Steffen Polzer, *A functional central limit theorem for Polaron path measures*,
  arXiv:2106.06447 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-- Almost-everywhere convergence on a finite measure space implies convergence in measure along
any countably generated filter `l`. -/
theorem tendstoInMeasure_of_tendsto_ae_filter {J α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [PseudoEMetricSpace E] {l : Filter J}
    [l.IsCountablyGenerated] {f : J → α → E} {g : α → E} (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun j ↦ f j x) l (𝓝 (g x))) : TendstoInMeasure μ f l g := fun ε hε ↦
  tendsto_iff_seq_tendsto.mpr fun s hs ↦
    tendstoInMeasure_of_tendsto_ae (fun n ↦ hf (s n)) (hfg.mono fun _ hx ↦ hx.comp hs) ε hε

/-- **Filter-indexed Anscombe metric perturbation**: if along `l`, for all `ε, η > 0` there is
`δ > 0` with index-tightness and local-oscillation tail probabilities `≤ η` eventually in `l`, then
`dist (Y (τ j ω) ω) (Y (k j) ω) → 0` in `P`-measure. -/
theorem tendstoInMeasure_dist_comp_randomIndex_filter {J Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [PseudoMetricSpace E] {l : Filter J}
    {Y : ℕ → Ω → E} {k : J → ℕ} {τ : J → Ω → ℕ}
    (hanscombe : ∀ ε > 0, ∀ η > 0, ∃ δ > (0 : ℝ), ∀ᶠ j in l,
      P.real {ω | δ * (k j : ℝ) < |(τ j ω : ℝ) - (k j : ℝ)|} ≤ η ∧
        P.real {ω | ∃ m : ℕ, |(m : ℝ) - (k j : ℝ)| ≤ δ * (k j : ℝ) ∧
          ε ≤ dist (Y m ω) (Y (k j) ω)} ≤ η) :
    TendstoInMeasure P (fun j ω ↦ dist (Y (τ j ω) ω) (Y (k j) ω)) l 0 := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  have hreal : Tendsto (fun j ↦ P.real {ω | ε ≤ dist (Y (τ j ω) ω) (Y (k j) ω)}) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨δ, _, hev⟩ := hanscombe ε hε (η / 3) (by positivity)
    filter_upwards [hev] with j ⟨h1, h2⟩
    have hsub : {ω | ε ≤ dist (Y (τ j ω) ω) (Y (k j) ω)} ⊆
        {ω | δ * (k j : ℝ) < |(τ j ω : ℝ) - (k j : ℝ)|} ∪
          {ω | ∃ m : ℕ, |(m : ℝ) - (k j : ℝ)| ≤ δ * (k j : ℝ) ∧
            ε ≤ dist (Y m ω) (Y (k j) ω)} := fun ω hω ↦
      (lt_or_ge (δ * (k j : ℝ)) |(τ j ω : ℝ) - (k j : ℝ)|).imp id fun hle ↦ ⟨τ j ω, hle, hω⟩
    have hle := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add h1 h2))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith
  refine (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal :
      Tendsto (fun j ↦ ENNReal.ofReal (P.real {ω | ε ≤ dist (Y (τ j ω) ω) (Y (k j) ω)}))
        l (𝓝 0)).congr fun j ↦ ?_
  rw [MeasureTheory.ofReal_measureReal]; congr 1; ext ω; simp [abs_of_nonneg dist_nonneg]

/-- **Filter-indexed Anscombe random-index convergence**: along countably generated `l`, if
`Y (k j) → Z` in distribution, `Y m` and `τ j` are `P`-a.e. measurable, and Anscombe tightness and
oscillation hold along `l`, then `ω ↦ Y (τ j ω) ω → Z` in distribution. -/
theorem tendstoInDistribution_comp_randomIndex_filter {J Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter J} [l.IsCountablyGenerated]
    {Y : ℕ → Ω → E} {Z : Ω' → E} {k : J → ℕ} {τ : J → Ω → ℕ}
    (hYZ : TendstoInDistribution (fun j ω ↦ Y (k j) ω) l Z (fun _ ↦ P) P')
    (hY : ∀ m, AEMeasurable (Y m) P) (hτ : ∀ j, AEMeasurable (τ j) P)
    (hanscombe : ∀ ε > 0, ∀ η > 0, ∃ δ > (0 : ℝ), ∀ᶠ j in l,
      P.real {ω | δ * (k j : ℝ) < |(τ j ω : ℝ) - (k j : ℝ)|} ≤ η ∧
        P.real {ω | ∃ m : ℕ, |(m : ℝ) - (k j : ℝ)| ≤ δ * (k j : ℝ) ∧
          ε ≤ dist (Y m ω) (Y (k j) ω)} ≤ η) :
    TendstoInDistribution (fun j ω ↦ Y (τ j ω) ω) l Z (fun _ ↦ P) P' :=
  tendstoInDistribution_of_tendsto_measure_dist_ge' hYZ
    (fun j ↦ aemeasurable_eval_randomIndex hY (hτ j)) fun ε hε ↦
      ((tendstoInMeasure_iff_dist.mp
        (tendstoInMeasure_dist_comp_randomIndex_filter hanscombe)) ε hε).congr
        fun _ ↦ by congr 1; ext ω; simp [abs_of_nonneg dist_nonneg]

end MeasureTheory

namespace ProbabilityTheory

private lemma aemeasurable_stopped_sum_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {N : Ω → ℕ} (hX : ∀ k, AEMeasurable (X k) P) (hN : AEMeasurable N P)
    (μ c : ℝ) : AEMeasurable (fun ω ↦ c * ∑ k ∈ Finset.range (N ω), (X k ω - μ)) P :=
  (aemeasurable_eval_randomIndex (Y := fun m ω ↦ ∑ k ∈ Finset.range m, (X k ω - μ))
    (fun m ↦ Finset.aemeasurable_fun_sum (Finset.range m) fun k _ ↦ (hX k).sub_const μ)
    hN).const_mul c

section UnivariateFilterAnscombe

variable {J Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {l : Filter J} [l.IsCountablyGenerated] {X : ℕ → Ω → ℝ} {a : J → ℝ} {N : J → Ω → ℕ} {θ : ℝ}

/-- **Filter-indexed univariate Anscombe–Rényi CLT (`(√(θ * a j))⁻¹` scale)**: for i.i.d. `L²(P)`
real `X`, `a j → +∞`, `θ > 0`, and `(N j : ℝ) / a j → θ` in `P`-measure along `l`,
`(√(θ * a j))⁻¹ * ∑ k < N j ω, (X k ω - P[X 0])` converges in distribution to `N(0, Var[X 0])`. -/
theorem tendstoInDistribution_inv_sqrt_mul_stopped_sum_sub_filter
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 Var[X 0; P].toNNReal) P') (hX : MemLp (X 0) 2 P)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (ha : Tendsto a l atTop)
    (hθ : 0 < θ) (hN : ∀ j, AEMeasurable (N j) P)
    (hNa : TendstoInMeasure P (fun j ω ↦ (N j ω : ℝ) / a j) l (fun _ ↦ θ)) :
    TendstoInDistribution
      (fun j ω ↦ (√(θ * a j))⁻¹ * ∑ k ∈ Finset.range (N j ω), (X k ω - ∫ ω', X 0 ω' ∂P))
      l Z (fun _ ↦ P) P' := by
  rw [tendstoInDistribution_iff_forall_seq_tendsto
    (fun j ↦ aemeasurable_stopped_sum_real (fun k ↦ (hident k).aemeasurable_fst) (hN j) _ _)
    hZ.aemeasurable]
  exact fun s hs ↦ tendstoInDistribution_inv_sqrt_mul_stopped_sum_sub hZ hX hindep hident
    (ha.comp hs) hθ (fun n ↦ hN (s n)) (hNa.comp hs)

/-- **Filter-indexed univariate Anscombe–Rényi CLT (`(√(a j))⁻¹` scale)**: directly scaled stopped
sums `(√(a j))⁻¹ * ∑ k < N j ω, (X k ω - P[X 0])` converge in distribution along `l` to
`gaussianReal 0 (NNReal.mk θ hθ.le * Var[X 0; P].toNNReal)`. -/
theorem tendstoInDistribution_inv_sqrt_stopped_sum_sub_filter
    {Z : Ω' → ℝ} (hθ : 0 < θ)
    (hZ : HasLaw Z (gaussianReal 0 (NNReal.mk θ hθ.le * Var[X 0; P].toNNReal)) P')
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (ha : Tendsto a l atTop) (hN : ∀ j, AEMeasurable (N j) P)
    (hNa : TendstoInMeasure P (fun j ω ↦ (N j ω : ℝ) / a j) l (fun _ ↦ θ)) :
    TendstoInDistribution
      (fun j ω ↦ (√(a j))⁻¹ * ∑ k ∈ Finset.range (N j ω), (X k ω - ∫ ω', X 0 ω' ∂P))
      l Z (fun _ ↦ P) P' := by
  have hscaled := (tendstoInDistribution_inv_sqrt_mul_stopped_sum_sub_filter
    (HasLaw.id (μ := gaussianReal 0 Var[X 0; P].toNNReal)) hX hindep hident ha hθ hN hNa
    ).continuous_comp (g := fun x : ℝ ↦ √θ * x) (continuous_const.mul continuous_id)
  have hsq : NNReal.mk ((√θ) ^ 2) (sq_nonneg (√θ)) = NNReal.mk θ hθ.le :=
    NNReal.coe_injective (Real.sq_sqrt hθ.le)
  have hlaw : HasLaw (fun x : ℝ ↦ √θ * x)
      (gaussianReal 0 (NNReal.mk θ hθ.le * Var[X 0; P].toNNReal))
      (gaussianReal 0 Var[X 0; P].toNNReal) := by
    simpa only [id_eq, mul_zero, hsq] using
      gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 Var[X 0; P].toNNReal)) (√θ)
  have hlim_eq :
      ((gaussianReal 0 Var[X 0; P].toNNReal).map (fun x : ℝ ↦ √θ * x)).toProbabilityMeasure =
      (P'.map Z).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr (hlaw.map_eq.trans hZ.map_eq.symm)
  refine (⟨hscaled.forall_aemeasurable, hZ.aemeasurable, hlim_eq ▸ hscaled.tendsto⟩ :
      TendstoInDistribution (fun j ω ↦
        √θ * ((√(θ * a j))⁻¹ * ∑ k ∈ Finset.range (N j ω), (X k ω - ∫ ω', X 0 ω' ∂P)))
        l Z (fun _ ↦ P) P').congr'
    (fun j ↦ aemeasurable_stopped_sum_real (fun k ↦ (hident k).aemeasurable_fst) (hN j) _ _)
    ?_ (EventuallyEq.of_eq rfl)
  filter_upwards [ha.eventually (eventually_ge_atTop 0)] with j _
  exact Eventually.of_forall fun _ ↦ by
    dsimp only; rw [← mul_assoc, Real.sqrt_mul hθ.le, mul_inv,
      show √θ * ((√θ)⁻¹ * (√(a j))⁻¹) = (√(a j))⁻¹ by
        rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hθ).ne', one_mul]]

/-- **Filter-indexed univariate Anscombe–Rényi CLT (random `(√(N j ω : ℝ))⁻¹` scale)**: the
self-normalized sum `(√(N j ω : ℝ))⁻¹ * ∑ k < N j ω, (X k ω - P[X 0])` converges in distribution
along `l` to `gaussianReal 0 Var[X 0; P].toNNReal`. -/
theorem tendstoInDistribution_inv_sqrt_randomIndex_mul_stopped_sum_sub_filter
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 Var[X 0; P].toNNReal) P') (hX : MemLp (X 0) 2 P)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (ha : Tendsto a l atTop)
    (hθ : 0 < θ) (hN : ∀ j, AEMeasurable (N j) P)
    (hNa : TendstoInMeasure P (fun j ω ↦ (N j ω : ℝ) / a j) l (fun _ ↦ θ)) :
    TendstoInDistribution
      (fun j ω ↦ (√(N j ω : ℝ))⁻¹ * ∑ k ∈ Finset.range (N j ω), (X k ω - ∫ ω', X 0 ω' ∂P))
      l Z (fun _ ↦ P) P' := by
  have hcast_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hmeas (j : J) : AEMeasurable
      (fun ω ↦ (√(N j ω : ℝ))⁻¹ * ∑ k ∈ Finset.range (N j ω), (X k ω - ∫ ω', X 0 ω' ∂P)) P :=
    ((Real.continuous_sqrt.measurable.comp_aemeasurable
      (hcast_meas.comp_aemeasurable (hN j))).inv).mul <| aemeasurable_eval_randomIndex
        (fun m ↦ Finset.aemeasurable_fun_sum (Finset.range m) fun k _ ↦
          (hident k).aemeasurable_fst.sub_const _) (hN j)
  rw [tendstoInDistribution_iff_forall_seq_tendsto hmeas hZ.aemeasurable]
  exact fun s hs ↦ tendstoInDistribution_inv_sqrt_randomIndex_mul_stopped_sum_sub hZ hX hindep
    hident (ha.comp hs) hθ (fun n ↦ hN (s n)) (hNa.comp hs)

end UnivariateFilterAnscombe

private lemma aemeasurable_stopped_sum_vec {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → EuclideanSpace ℝ ι} {N : Ω → ℕ}
    (hX : ∀ k, AEMeasurable (X k) P) (hN : AEMeasurable N P) (μ : EuclideanSpace ℝ ι) (c : ℝ) :
    AEMeasurable (fun ω ↦ c • ∑ k ∈ Finset.range (N ω), (X k ω - μ)) P := by
  cases nonempty_fintype ι
  exact (measurable_const_smul c).comp_aemeasurable <|
    aemeasurable_eval_randomIndex (Y := fun m ω ↦ ∑ k ∈ Finset.range m, (X k ω - μ))
      (fun m ↦ Finset.aemeasurable_fun_sum (Finset.range m) fun k _ ↦ (hX k).sub_const μ) hN

private lemma variance_inner_right_eq_dotProduct_covMatrix_map_real {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (u : EuclideanSpace ℝ ι) :
    Var[fun ω ↦ ⟪X ω, u⟫; P] = u.ofLp ⬝ᵥ (TauCeti.covMatrix (P.map X)).mulVec u.ofLp := by
  classical
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hmap : MemLp id 2 (P.map X) := (memLp_map_measure_iff aestronglyMeasurable_id hXm).mpr hX
  rw [show (fun ω ↦ ⟪X ω, u⟫) = (fun z : EuclideanSpace ℝ ι ↦ ⟪u, z⟫) ∘ X by
        ext ω; exact real_inner_comm u (X ω),
    ← variance_map (by fun_prop) hXm, ← covariance_self (by fun_prop),
    ← covarianceBilin_apply_eq_cov hmap, TauCeti.covarianceBilin_eq_covMatrix (P.map X) hmap u u]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, mul_comm]

private lemma sum_Icc_one_eq_sum_range_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = Insert.insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, add_comm]

section MultivariateFilterAnscombe

variable {J ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {l : Filter J} [l.IsCountablyGenerated] {X : ℕ → Ω → EuclideanSpace ℝ ι}
  {a : J → ℝ} {N : J → Ω → ℕ} {θ : ℝ}

/-- **Filter-indexed multivariate Anscombe–Rényi CLT (`(√(a j))⁻¹` scale)**: for i.i.d. `L²(P)`
vectors `X : ℕ → Ω → EuclideanSpace ℝ ι` with mean `μ` and covariance `Σ` (possibly singular),
`a j → +∞` along `l`, `θ > 0`, and `(N j : ℝ) / a j → θ` in `P`-measure (requiring no independence
between `N` and `X`), `(√(a j))⁻¹ • ∑ k < N j ω, (X k ω - μ)` converges in distribution along `l`
to `multivariateGaussian 0 (θ • Σ)`. -/
theorem tendstoInDistribution_inv_sqrt_smul_stopped_sum_sub_multivariateGaussian
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (θ • TauCeti.covMatrix (P.map (X 0)))) P')
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (ha : Tendsto a l atTop) (hθ : 0 < θ) (hN : ∀ j, AEMeasurable (N j) P)
    (hNa : TendstoInMeasure P (fun j ω ↦ (N j ω : ℝ) / a j) l (fun _ ↦ θ)) :
    TendstoInDistribution
      (fun j ω ↦ (√(a j))⁻¹ • ∑ k ∈ Finset.range (N j ω), (X k ω - ∫ ω', X 0 ω' ∂P))
      l Z (fun _ ↦ P) P' := by
  have hS := posSemidef_covMatrix_map hX
  have hθS : (θ • TauCeti.covMatrix (P.map (X 0))).PosSemidef := hS.smul hθ.le
  rw [tendstoInDistribution_multivariateGaussian_iff hθS
    (fun j ↦ aemeasurable_stopped_sum_vec (fun k ↦ (hident k).aemeasurable_fst) (hN j) _ _) hZ]
  intro u
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ⟪X k ω, u⟫
  have hproj_meas : Measurable (fun z : EuclideanSpace ℝ ι ↦ ⟪z, u⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hY_Lp : MemLp (Y 0) 2 P :=
    (show Y 0 = ⇑(innerSL ℝ u) ∘ X 0 by ext ω; exact real_inner_comm u (X 0 ω)) ▸
      (innerSL ℝ u).comp_memLp' hX
  have hY_mean : ∫ ω', Y 0 ω' ∂P = ⟪∫ ω', X 0 ω' ∂P, u⟫ := by
    rw [show (fun ω' ↦ Y 0 ω') = fun ω' ↦ innerSL ℝ u (X 0 ω') by
          ext ω'; exact real_inner_comm u (X 0 ω'),
      (innerSL ℝ u).integral_comp_comm (hX.integrable one_le_two), innerSL_apply_apply,
      real_inner_comm]
  let vθu : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ (θ • TauCeti.covMatrix (P.map (X 0))).mulVec u.ofLp)
    (hθS.dotProduct_mulVec_nonneg u.ofLp)
  have hv_eq : NNReal.mk θ hθ.le * Var[Y 0; P].toNNReal = vθu := by
    apply NNReal.coe_injective
    have hnn : 0 ≤ u.ofLp ⬝ᵥ (TauCeti.covMatrix (P.map (X 0))).mulVec u.ofLp :=
      hS.dotProduct_mulVec_nonneg u.ofLp
    rw [NNReal.coe_mul, NNReal.coe_mk, variance_inner_right_eq_dotProduct_covMatrix_map_real hX u,
      Real.coe_toNNReal _ hnn]
    simp [vθu, Matrix.smul_mulVec, dotProduct_smul]
  have hpt (j : J) (ω : Ω) :
      (√(a j))⁻¹ * ∑ k ∈ Finset.range (N j ω), (Y k ω - ∫ ω', Y 0 ω' ∂P) =
        ⟪(√(a j))⁻¹ • ∑ k ∈ Finset.range (N j ω), (X k ω - ∫ ω', X 0 ω' ∂P), u⟫ := by
    rw [real_inner_smul_left, sum_inner]
    exact congrArg ((√(a j))⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [inner_sub_left, hY_mean])
  simpa only [inner_zero_left, hpt] using
    tendstoInDistribution_inv_sqrt_stopped_sum_sub_filter
      (P' := gaussianReal 0 vθu) (Z := id) hθ (hv_eq ▸ HasLaw.id) hY_Lp
      (hindep.comp (fun _ z ↦ ⟪z, u⟫) (fun _ ↦ hproj_meas)) (fun k ↦ (hident k).comp hproj_meas)
      ha hN hNa

/-- **Centered (`μ = 0`) multivariate Anscombe–Rényi CLT (`(√(a j))⁻¹` scale)**. -/
theorem tendstoInDistribution_inv_sqrt_smul_stopped_sum_multivariateGaussian
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (θ • TauCeti.covMatrix (P.map (X 0)))) P')
    (hX : MemLp (X 0) 2 P) (hmean : ∫ ω', X 0 ω' ∂P = 0) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (ha : Tendsto a l atTop) (hθ : 0 < θ)
    (hN : ∀ j, AEMeasurable (N j) P)
    (hNa : TendstoInMeasure P (fun j ω ↦ (N j ω : ℝ) / a j) l (fun _ ↦ θ)) :
    TendstoInDistribution
      (fun j ω ↦ (√(a j))⁻¹ • ∑ k ∈ Finset.range (N j ω), X k ω) l Z (fun _ ↦ P) P' := by
  simpa only [hmean, sub_zero] using
    tendstoInDistribution_inv_sqrt_smul_stopped_sum_sub_multivariateGaussian
      hZ hX hindep hident ha hθ hN hNa

/-- **1-indexed (`Finset.Icc 1 (N j ω)`) centered multivariate Anscombe–Rényi CLT**. -/
theorem tendstoInDistribution_inv_sqrt_smul_stopped_sum_Icc_multivariateGaussian
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (θ • TauCeti.covMatrix (P.map (X 0)))) P')
    (hX : MemLp (X 0) 2 P) (hmean : ∫ ω', X 0 ω' ∂P = 0) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (ha : Tendsto a l atTop) (hθ : 0 < θ)
    (hN : ∀ j, AEMeasurable (N j) P)
    (hNa : TendstoInMeasure P (fun j ω ↦ (N j ω : ℝ) / a j) l (fun _ ↦ θ)) :
    TendstoInDistribution
      (fun j ω ↦ (√(a j))⁻¹ • ∑ k ∈ Finset.Icc 1 (N j ω), X k ω) l Z (fun _ ↦ P) P' := by
  have hclt := tendstoInDistribution_inv_sqrt_smul_stopped_sum_multivariateGaussian
    (X := fun k ω ↦ X (k + 1) ω) ((hident 1).map_eq ▸ hZ) ((hident 1).memLp_iff.mpr hX)
    (((hident 1).integral_eq).trans hmean) (hindep.precomp (add_left_injective 1))
    (fun k ↦ (hident (k + 1)).trans (hident 1).symm) ha hθ hN hNa
  rwa [show (fun j ω ↦ (√(a j))⁻¹ • ∑ k ∈ Finset.range (N j ω), X (k + 1) ω) =
    fun j ω ↦ (√(a j))⁻¹ • ∑ k ∈ Finset.Icc 1 (N j ω), X k ω by
      ext j ω i; rw [← sum_Icc_one_eq_sum_range_succ (fun k ↦ X k ω)]] at hclt

/-- **`ProbabilityMeasure` weak-convergence form of the multivariate Anscombe–Rényi CLT**. -/
theorem tendsto_probabilityMeasure_inv_sqrt_smul_stopped_sum_sub_multivariateGaussian
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (ha : Tendsto a l atTop) (hθ : 0 < θ) (hN : ∀ j, AEMeasurable (N j) P)
    (hNa : TendstoInMeasure P (fun j ω ↦ (N j ω : ℝ) / a j) l (fun _ ↦ θ))
    {μs : J → ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (hμs : ∀ j, (μs j : Measure (EuclideanSpace ℝ ι)) =
      P.map (fun ω ↦ (√(a j))⁻¹ • ∑ k ∈ Finset.range (N j ω), (X k ω - ∫ ω', X 0 ω' ∂P))) :
    Tendsto μs l
      (𝓝 ⟨multivariateGaussian 0 (θ • TauCeti.covMatrix (P.map (X 0))), inferInstance⟩) := by
  let G := multivariateGaussian 0 (θ • TauCeti.covMatrix (P.map (X 0)))
  have ht := (tendstoInDistribution_inv_sqrt_smul_stopped_sum_sub_multivariateGaussian
    (HasLaw.id (μ := G)) hX hindep hident ha hθ hN hNa).tendsto
  have hid : (G.map id).toProbabilityMeasure = G.toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr Measure.map_id
  rw [hid] at ht
  exact ht.congr fun j ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Measure.coe_toProbabilityMeasure]
    exact (hμs j).symm

/-- **Filter-indexed multivariate Anscombe–Rényi CLT (`(√(θ * a j))⁻¹` scale)**: standardized
stopped sums converge in distribution along `l` to `multivariateGaussian 0 Σ`. -/
theorem tendstoInDistribution_inv_sqrt_mul_smul_stopped_sum_sub_multivariateGaussian
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))) P')
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (ha : Tendsto a l atTop) (hθ : 0 < θ) (hN : ∀ j, AEMeasurable (N j) P)
    (hNa : TendstoInMeasure P (fun j ω ↦ (N j ω : ℝ) / a j) l (fun _ ↦ θ)) :
    TendstoInDistribution
      (fun j ω ↦ (√(θ * a j))⁻¹ • ∑ k ∈ Finset.range (N j ω), (X k ω - ∫ ω', X 0 ω' ∂P))
      l Z (fun _ ↦ P) P' := by
  have hθS : (θ • TauCeti.covMatrix (P.map (X 0))).PosSemidef :=
    (posSemidef_covMatrix_map hX).smul hθ.le
  have hscaled := (tendstoInDistribution_inv_sqrt_smul_stopped_sum_sub_multivariateGaussian
    (HasLaw.id (μ := multivariateGaussian 0 (θ • TauCeti.covMatrix (P.map (X 0)))))
    hX hindep hident ha hθ hN hNa).continuous_comp
      (g := fun x : EuclideanSpace ℝ ι ↦ (√θ)⁻¹ • x) (continuous_const_smul (√θ)⁻¹)
  have hinv_sq : ((√θ)⁻¹ ^ 2) * θ = 1 := by
    rw [inv_pow, Real.sq_sqrt hθ.le, inv_mul_cancel₀ hθ.ne']
  have hmap_eq : (multivariateGaussian 0 (θ • TauCeti.covMatrix (P.map (X 0)))).map
      (fun x : EuclideanSpace ℝ ι ↦ (√θ)⁻¹ • x) =
      multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0))) := by
    simpa only [zero_add, smul_zero, add_zero, smul_smul, hinv_sq, one_smul] using
      TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι) hθS 0 (√θ)⁻¹
  have hlim_eq :
      ((multivariateGaussian 0 (θ • TauCeti.covMatrix (P.map (X 0)))).map
        (fun x : EuclideanSpace ℝ ι ↦ (√θ)⁻¹ • x)).toProbabilityMeasure =
      (P'.map Z).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr (hmap_eq.trans hZ.map_eq.symm)
  refine (⟨hscaled.forall_aemeasurable, hZ.aemeasurable, hlim_eq ▸ hscaled.tendsto⟩ :
      TendstoInDistribution (fun j ω ↦
        (√θ)⁻¹ • ((√(a j))⁻¹ • ∑ k ∈ Finset.range (N j ω), (X k ω - ∫ ω', X 0 ω' ∂P)))
        l Z (fun _ ↦ P) P').congr'
    (fun j ↦ aemeasurable_stopped_sum_vec (fun k ↦ (hident k).aemeasurable_fst) (hN j) _ _)
    ?_ (EventuallyEq.of_eq rfl)
  filter_upwards [ha.eventually (eventually_ge_atTop 0)] with j _
  exact Eventually.of_forall fun _ ↦ by dsimp only; rw [smul_smul, Real.sqrt_mul hθ.le, mul_inv]

/-- **Filter-indexed multivariate Anscombe–Rényi CLT (random `(√(N j ω : ℝ))⁻¹` scale)**:
self-normalized stopped sums converge in distribution along `l` to `multivariateGaussian 0 Σ`. -/
theorem tendstoInDistribution_inv_sqrt_randomIndex_smul_stopped_sum_multivariate
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))) P')
    (hX : MemLp (X 0) 2 P) (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (ha : Tendsto a l atTop) (hθ : 0 < θ) (hN : ∀ j, AEMeasurable (N j) P)
    (hNa : TendstoInMeasure P (fun j ω ↦ (N j ω : ℝ) / a j) l (fun _ ↦ θ)) :
    TendstoInDistribution
      (fun j ω ↦ (√(N j ω : ℝ))⁻¹ • ∑ k ∈ Finset.range (N j ω), (X k ω - ∫ ω', X 0 ω' ∂P))
      l Z (fun _ ↦ P) P' := by
  have hdet := tendstoInDistribution_inv_sqrt_mul_smul_stopped_sum_sub_multivariateGaussian
    hZ hX hindep hident ha hθ hN hNa
  let s : J → Ω → ℝ := fun j ω ↦ √((N j ω : ℝ) / (θ * a j))
  have hcast_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hs_aem (j : J) : AEMeasurable (s j) P :=
    Real.continuous_sqrt.measurable.comp_aemeasurable
      ((hcast_meas.comp_aemeasurable (hN j)).div_const (θ * a j))
  have hs_lim (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun j ↦ P.real {ω | ε ≤ |s j ω - 1|}) l (𝓝 0) := by
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (Real.continuous_sqrt.continuousAt (x := 1)) ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun j ↦ measureReal_mono fun ω hω ↦ ?_)
      ((tendstoInMeasure_iff_measureReal_dist.mp hNa) (δ * θ / 2) (by positivity))
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    by_contra! hlt
    have hdiv : |(N j ω : ℝ) / (θ * a j) - 1| < δ := by
      rw [show (N j ω : ℝ) / (θ * a j) - 1 = θ⁻¹ * ((N j ω : ℝ) / a j - θ) by
          rw [div_mul_eq_div_div_swap]; field_simp [hθ.ne'],
        abs_mul, abs_of_pos (inv_pos.mpr hθ)]
      linarith [mul_lt_mul_of_pos_left hlt (inv_pos.mpr hθ),
        show θ⁻¹ * (δ * θ / 2) = δ / 2 by field_simp [hθ.ne']]
    have hsqrt_lt := hδ hdiv; rw [Real.dist_eq, Real.sqrt_one] at hsqrt_lt
    exact not_lt_of_ge hω hsqrt_lt
  have hdiv := hdet.inv_smul_of_tendsto_measure_abs_sub_ge one_ne_zero hs_aem hs_lim
  simp only [inv_one, one_smul] at hdiv
  have hS_aem (j : J) : AEMeasurable
      (fun ω ↦ (√(N j ω : ℝ))⁻¹ • ∑ k ∈ Finset.range (N j ω), (X k ω - ∫ ω', X 0 ω' ∂P)) P :=
    ((Real.continuous_sqrt.measurable.comp_aemeasurable
      (hcast_meas.comp_aemeasurable (hN j))).inv).smul <| aemeasurable_eval_randomIndex
        (fun m ↦ Finset.aemeasurable_fun_sum (Finset.range m) fun k _ ↦
          (hident k).aemeasurable_fst.sub_const _) (hN j)
  refine hdiv.congr' hS_aem ?_ (EventuallyEq.of_eq rfl)
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with j haj
  refine Eventually.of_forall fun ω ↦ ?_
  dsimp only
  rcases eq_or_ne (N j ω) 0 with h0 | hne
  · simp [h0]
  · have hsqrt_θa_ne : √(θ * a j) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hθ haj)).ne'
    rw [smul_smul, show (s j ω)⁻¹ * (√(θ * a j))⁻¹ = (√(N j ω : ℝ))⁻¹ by
      dsimp [s]; rw [Real.sqrt_div (Nat.cast_nonneg _)]; field_simp [hsqrt_θa_ne]]

end MultivariateFilterAnscombe

private lemma aemeasurable_renewalCountNat_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ≥0} {U : Ω → ℝ≥0} (hT : ∀ n, AEMeasurable (T n) P) (hU : AEMeasurable U P) :
    AEMeasurable (fun ω ↦ TauCeti.Probability.renewalCountNat T (U ω) ω) P := by
  classical
  set T' : ℕ → Ω → ℝ≥0 := fun n ↦ (hT n).mk (T n)
  set U' : Ω → ℝ≥0 := hU.mk U
  have hT' (n : ℕ) : Measurable (T' n) := (hT n).measurable_mk
  have hrc_meas : Measurable (fun ω ↦ TauCeti.Probability.renewalCount T' (U' ω) ω) := by
    simp only [funext fun ω ↦ TauCeti.Probability.renewalCount_def T' (U' ω) ω]
    exact Measurable.tsum fun n ↦ Measurable.ite
      (measurableSet_le (TauCeti.Probability.measurable_arrival hT' (n + 1)) hU.measurable_mk)
      measurable_const measurable_const
  have hmeas : Measurable (fun ω ↦ TauCeti.Probability.renewalCountNat T' (U' ω) ω) := by
    simp only [funext fun ω ↦ TauCeti.Probability.renewalCountNat_def T' (U' ω) ω]
    exact Measurable.ite
      (measurableSet_tendsto atTop (TauCeti.Probability.measurable_arrival hT'))
      hrc_meas.ennreal_toReal.nat_floor measurable_const
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [TauCeti.Probability.arrival_congr_ae (fun n ↦ (hT n).ae_eq_mk.symm),
    hU.ae_eq_mk] with ω harr hU_eq
  have hrc : TauCeti.Probability.renewalCount T' (U' ω) ω =
      TauCeti.Probability.renewalCount T (U ω) ω := by
    rw [TauCeti.Probability.renewalCount_def, TauCeti.Probability.renewalCount_def]
    exact tsum_congr fun n ↦ by rw [harr (n + 1), hU_eq]
  rw [TauCeti.Probability.renewalCountNat_def, TauCeti.Probability.renewalCountNat_def,
    funext harr, hrc]

section RenewalAnscombe

variable {J ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Renewal strong law with finite positive mean**: for pairwise independent i.i.d. nonnegative
interarrivals `T` with `Integrable (T 0) P` and `m := ∫ ω, (T 0 ω : ℝ) ∂P > 0`, almost surely
`renewalCountNat T t ω / t → m⁻¹` as `t → ∞`. -/
theorem ae_tendsto_renewalCountNat_div_of_integrable
    {T : ℕ → Ω → ℝ≥0} (hindep_T : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hident_T : ∀ k, IdentDistrib (T k) (T 0) P P) (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hm_pos : 0 < ∫ ω, (T 0 ω : ℝ) ∂P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (TauCeti.Probability.renewalCountNat T t ω : ℝ) / (t : ℝ))
      atTop (𝓝 (∫ ω, (T 0 ω : ℝ) ∂P)⁻¹) := by
  have _ := hm_pos
  have hint_eq : ∫ ω, (T 0 ω : ℝ) ∂P = (∫⁻ ω, (T 0 ω : ℝ≥0∞) ∂P).toReal := by
    simpa only [ENNReal.ofReal_coe_nnreal] using integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (T 0 ω).coe_nonneg) hT_int.aestronglyMeasurable
  simpa only [ENNReal.toReal_inv, hint_eq] using
    TauCeti.Probability.ae_tendsto_renewalCountNat_div hindep_T hident_T

/-- **Renewal-stopped multivariate Anscombe–Rényi CLT (general filter & random time schedule)**:
for pairwise independent i.i.d. interarrivals `T` with mean `m > 0`, i.i.d. `L²(P)` vectors `X`
(without independence between `T` and `X`), `a j → +∞`, and `P`-a.e. measurable `U : J → Ω → ℝ≥0`
with `(U j ω : ℝ) / a j → 1` a.s. along `l`, `(√(a j))⁻¹ • ∑ k < renewalCountNat T (U j ω) ω,
(X k ω - μ)` converges in distribution along `l` to `multivariateGaussian 0 (m⁻¹ • Σ)`. -/
theorem tendstoInDistribution_inv_sqrt_smul_renewalCountNat_sum_sub
    {l : Filter J} [l.IsCountablyGenerated] {T : ℕ → Ω → ℝ≥0}
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {a : J → ℝ} {U : J → Ω → ℝ≥0} {Z : Ω' → EuclideanSpace ℝ ι}
    (hindep_T : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hident_T : ∀ k, IdentDistrib (T k) (T 0) P P) (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hm_pos : 0 < ∫ ω, (T 0 ω : ℝ) ∂P) (hX : MemLp (X 0) 2 P) (hindep_X : iIndepFun X P)
    (hident_X : ∀ k, IdentDistrib (X k) (X 0) P P) (ha : Tendsto a l atTop)
    (hU_meas : ∀ j, AEMeasurable (U j) P)
    (hU : ∀ᵐ ω ∂P, Tendsto (fun j ↦ (U j ω : ℝ) / a j) l (𝓝 1))
    (hZ : HasLaw Z (multivariateGaussian 0
      ((∫ ω, (T 0 ω : ℝ) ∂P)⁻¹ • TauCeti.covMatrix (P.map (X 0)))) P') :
    TendstoInDistribution (fun j ω ↦ (√(a j))⁻¹ •
      ∑ k ∈ Finset.range (TauCeti.Probability.renewalCountNat T (U j ω) ω),
        (X k ω - ∫ ω', X 0 ω' ∂P)) l Z (fun _ ↦ P) P' := by
  have hN_aem (j : J) : AEMeasurable (fun ω ↦ TauCeti.Probability.renewalCountNat T (U j ω) ω) P :=
    aemeasurable_renewalCountNat_eval (fun k ↦ (hident_T k).aemeasurable_fst) (hU_meas j)
  have hae : ∀ᵐ ω ∂P, Tendsto
      (fun j ↦ (TauCeti.Probability.renewalCountNat T (U j ω) ω : ℝ) / a j)
      l (𝓝 (∫ ω, (T 0 ω : ℝ) ∂P)⁻¹) := by
    filter_upwards [ae_tendsto_renewalCountNat_div_of_integrable hindep_T hident_T hT_int hm_pos,
      hU] with ω hω hUω
    have hu_top : Tendsto (fun j ↦ U j ω) l atTop := NNReal.tendsto_coe_atTop.mp <|
      (hUω.pos_mul_atTop zero_lt_one ha).congr' <|
        (ha.eventually (eventually_gt_atTop 0)).mono fun _ hj ↦ div_mul_cancel₀ _ hj.ne'
    have hprod := (hω.comp hu_top).mul hUω; rw [mul_one] at hprod
    exact hprod.congr' <| (hu_top.eventually (eventually_gt_atTop (0 : ℝ≥0))).mono fun _ hj ↦ by
      simp only [Function.comp_apply, div_mul_div_cancel₀ (NNReal.coe_ne_zero.mpr hj.ne')]
  have hcast_meas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hmeas (j : J) :=
    ((hcast_meas.comp_aemeasurable (hN_aem j)).div_const (a j)).aestronglyMeasurable
  exact tendstoInDistribution_inv_sqrt_smul_stopped_sum_sub_multivariateGaussian hZ hX hindep_X
    hident_X ha (inv_pos.mpr hm_pos) hN_aem (tendstoInMeasure_of_tendsto_ae_filter hmeas hae)

/-- **Continuous-time (`t : ℝ` along `atTop`) renewal-stopped multivariate Anscombe–Rényi CLT**. -/
theorem tendstoInDistribution_inv_sqrt_smul_renewalCountNat_sum_real
    {T : ℕ → Ω → ℝ≥0} {X : ℕ → Ω → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    (hindep_T : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hident_T : ∀ k, IdentDistrib (T k) (T 0) P P) (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hm_pos : 0 < ∫ ω, (T 0 ω : ℝ) ∂P) (hX : MemLp (X 0) 2 P) (hmean : ∫ ω', X 0 ω' ∂P = 0)
    (hindep_X : iIndepFun X P) (hident_X : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hZ : HasLaw Z (multivariateGaussian 0
      ((∫ ω, (T 0 ω : ℝ) ∂P)⁻¹ • TauCeti.covMatrix (P.map (X 0)))) P') :
    TendstoInDistribution (fun (t : ℝ) ω ↦ (√t)⁻¹ •
      ∑ k ∈ Finset.range (TauCeti.Probability.renewalCountNat T t.toNNReal ω), X k ω)
      atTop Z (fun _ ↦ P) P' := by
  have hu : Tendsto (fun t : ℝ ↦ (t.toNNReal : ℝ) / t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only; rw [Real.coe_toNNReal t ht.le, div_self ht.ne']
  simpa only [id_eq, hmean, sub_zero] using
    tendstoInDistribution_inv_sqrt_smul_renewalCountNat_sum_sub
      (a := fun t : ℝ ↦ t) (U := fun t _ ↦ t.toNNReal) hindep_T hident_T hT_int hm_pos hX hindep_X
      hident_X tendsto_id (fun _ ↦ aemeasurable_const) (Eventually.of_forall fun _ ↦ hu) hZ

/-- **Randomly delayed discrete-time (`n : ℕ` along `atTop`, delay `R : Ω → ℝ`) 1-indexed
renewal-stopped multivariate Anscombe–Rényi CLT**. -/
theorem tendstoInDistribution_inv_sqrt_smul_renewalCountNat_sum_nat_random_sub
    {T : ℕ → Ω → ℝ≥0} {X : ℕ → Ω → EuclideanSpace ℝ ι} {R : Ω → ℝ} {Z : Ω' → EuclideanSpace ℝ ι}
    (hindep_T : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hident_T : ∀ k, IdentDistrib (T k) (T 0) P P) (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hm_pos : 0 < ∫ ω, (T 0 ω : ℝ) ∂P) (hX : MemLp (X 0) 2 P) (hmean : ∫ ω', X 0 ω' ∂P = 0)
    (hindep_X : iIndepFun X P) (hident_X : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hR : AEMeasurable R P) (hZ : HasLaw Z (multivariateGaussian 0
      ((∫ ω, (T 0 ω : ℝ) ∂P)⁻¹ • TauCeti.covMatrix (P.map (X 0)))) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
      ∑ k ∈ Finset.Icc 1 (TauCeti.Probability.renewalCountNat T ((n : ℝ) - R ω).toNNReal ω), X k ω)
      atTop Z (fun _ ↦ P) P' := by
  have hnat_top : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hU_meas (n : ℕ) : AEMeasurable (fun ω ↦ ((n : ℝ) - R ω).toNNReal) P :=
    measurable_real_toNNReal.comp_aemeasurable (aemeasurable_const.sub hR)
  have hU : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ ((((n : ℝ) - R ω).toNNReal : ℝ)) / (n : ℝ)) atTop (𝓝 1) :=
    Eventually.of_forall fun ω ↦ by
      have hlin : Tendsto (fun n : ℕ ↦ (1 : ℝ) - R ω / (n : ℝ)) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := R ω)).div_atTop hnat_top)
      refine hlin.congr' ?_
      filter_upwards [hnat_top.eventually (eventually_ge_atTop (max 1 (R ω)))] with n hn
      have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (R ω)).trans hn)
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr ((le_max_right 1 (R ω)).trans hn)), sub_div,
        div_self hn_pos.ne']
  have hmean' : ∫ ω', X 1 ω' ∂P = 0 := ((hident_X 1).integral_eq).trans hmean
  have hclt0 : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
        ∑ k ∈ Finset.range (TauCeti.Probability.renewalCountNat T ((n : ℝ) - R ω).toNNReal ω),
          X (k + 1) ω) atTop Z (fun _ ↦ P) P' := by
    simpa only [hmean', sub_zero] using
      tendstoInDistribution_inv_sqrt_smul_renewalCountNat_sum_sub
        (X := fun k ω ↦ X (k + 1) ω) hindep_T hident_T hT_int hm_pos
        ((hident_X 1).memLp_iff.mpr hX) (hindep_X.precomp (add_left_injective 1))
        (fun k ↦ (hident_X (k + 1)).trans (hident_X 1).symm) hnat_top hU_meas hU
        ((hident_X 1).map_eq ▸ hZ)
  rwa [show (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
        ∑ k ∈ Finset.range (TauCeti.Probability.renewalCountNat T ((n : ℝ) - R ω).toNNReal ω),
          X (k + 1) ω) =
      fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
        ∑ k ∈ Finset.Icc 1 (TauCeti.Probability.renewalCountNat T ((n : ℝ) - R ω).toNNReal ω),
          X k ω by ext n ω i; rw [← sum_Icc_one_eq_sum_range_succ (fun k ↦ X k ω)]] at hclt0

/-- **Delayed discrete-time (`n : ℕ` along `atTop`, fixed shift `r : ℝ`) 1-indexed renewal-stopped
multivariate Anscombe–Rényi CLT**. -/
theorem tendstoInDistribution_inv_sqrt_smul_renewalCountNat_sum_nat_sub
    {T : ℕ → Ω → ℝ≥0} {X : ℕ → Ω → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    (hindep_T : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hident_T : ∀ k, IdentDistrib (T k) (T 0) P P) (hT_int : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hm_pos : 0 < ∫ ω, (T 0 ω : ℝ) ∂P) (hX : MemLp (X 0) 2 P) (hmean : ∫ ω', X 0 ω' ∂P = 0)
    (hindep_X : iIndepFun X P) (hident_X : ∀ k, IdentDistrib (X k) (X 0) P P) (r : ℝ)
    (hZ : HasLaw Z (multivariateGaussian 0
      ((∫ ω, (T 0 ω : ℝ) ∂P)⁻¹ • TauCeti.covMatrix (P.map (X 0)))) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ •
      ∑ k ∈ Finset.Icc 1 (TauCeti.Probability.renewalCountNat T ((n : ℝ) - r).toNNReal ω), X k ω)
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_inv_sqrt_smul_renewalCountNat_sum_nat_random_sub
    hindep_T hident_T hT_int hm_pos hX hmean hindep_X hident_X aemeasurable_const hZ

end RenewalAnscombe

section Counterexamples

private noncomputable abbrev stdG2 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma tendsto_natFloor_mul_add_div {c : ℝ} (hc : 0 < c) {b : EuclideanSpace ℝ (Fin 2) → ℕ}
    (hb : ∀ v, b v ≤ 1) (ω : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t : ℝ ↦ ((⌊c * t⌋₊ + b ω : ℕ) : ℝ) / t) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_gt_atTop (max 1 (1 / ε))] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left 1 (1 / ε)).trans_lt ht).le
  have hfl1 : (⌊c * t⌋₊ : ℝ) ≤ c * t := Nat.floor_le (by positivity)
  have hfl2 : c * t - 1 < (⌊c * t⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (c * t)]
  have hb0 : (0 : ℝ) ≤ (b ω : ℝ) := Nat.cast_nonneg _
  have hb1 : (b ω : ℝ) ≤ 1 := by exact_mod_cast hb ω
  have hsub : |((⌊c * t⌋₊ + b ω : ℕ) : ℝ) - c * t| ≤ 1 := by
    rw [Nat.cast_add]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1_lt : 1 < ε * t := by
    linarith [(div_lt_iff₀ hε).mp ((le_max_right 1 (1 / ε)).trans_lt ht)]
  rw [Real.dist_eq, show ((⌊c * t⌋₊ + b ω : ℕ) : ℝ) / t - c =
      (((⌊c * t⌋₊ + b ω : ℕ) : ℝ) - c * t) / t by field_simp [ht_pos.ne'],
    abs_div, abs_of_pos ht_pos]
  exact (div_le_div_of_nonneg_right hsub ht_pos.le).trans_lt ((div_lt_iff₀ ht_pos).mpr h1_lt)

/-- **Counterexample (centering cannot be omitted)**: for `X k ω = toLp 2 ![1, 0]` (`μ ≠ 0`,
`Σ = 0`) and `N t ω = ⌊t⌋₊` (`θ = 1`), the uncentered stopped sum `(√t)⁻¹ • ∑ k < N t ω, X k ω`
fails to converge in distribution to `multivariateGaussian 0 ((1 : ℝ) • 0)`. -/
theorem exists_not_tendstoInDistribution_uncentered_stopped_sum :
    ∃ (X : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (N : ℝ → EuclideanSpace ℝ (Fin 2) → ℕ),
      MemLp (X 0) 2 (Measure.dirac (toLp 2 ![1, 0])) ∧
      iIndepFun X (Measure.dirac (toLp 2 ![1, 0])) ∧
      (∀ k, IdentDistrib (X k) (X 0) (Measure.dirac (toLp 2 ![1, 0]))
        (Measure.dirac (toLp 2 ![1, 0]))) ∧
      (∫ ω, X 0 ω ∂Measure.dirac (toLp 2 ![1, 0]) ≠ 0) ∧
      TendstoInMeasure (Measure.dirac (toLp 2 ![1, 0]))
        (fun t ω ↦ (N t ω : ℝ) / t) atTop (fun _ ↦ (1 : ℝ)) ∧
      ¬ TendstoInDistribution (fun t ω ↦ (√t)⁻¹ • ∑ k ∈ Finset.range (N t ω), X k ω) atTop
        (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ Measure.dirac (toLp 2 ![1, 0]))
        (multivariateGaussian 0 ((1 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  let μ₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac μ₀
  let X : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ μ₀
  let N : ℝ → EuclideanSpace ℝ (Fin 2) → ℕ := fun t _ ↦ ⌊t⌋₊
  have hX_indep : iIndepFun X P := iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets _ ↦ by
    dsimp only [P]
    by_cases hmem : ∀ i ∈ S, μ₀ ∈ sets i
    · have h1 : μ₀ ∈ ⋂ i ∈ S, X i ⁻¹' sets i := Set.mem_biInter fun i hi ↦ hmem i hi
      rw [Measure.dirac_apply_of_mem h1, Finset.prod_eq_one]
      exact fun i hi ↦ Measure.dirac_apply_of_mem (hmem i hi)
    · push Not at hmem; obtain ⟨i₀, hi₀S, hi₀⟩ := hmem
      have hdirac0 (s : Set (EuclideanSpace ℝ (Fin 2))) (hs : μ₀ ∉ s) :
          (Measure.dirac μ₀) s = 0 := by simp [Measure.dirac_apply, Set.indicator_of_notMem hs]
      exact (hdirac0 _ fun h ↦ hi₀ (by simpa [X] using Set.mem_iInter₂.mp h i₀ hi₀S)).trans
        (Finset.prod_eq_zero hi₀S (hdirac0 (X i₀ ⁻¹' sets i₀) hi₀)).symm
  have hmean_ne : ∫ ω, X 0 ω ∂P ≠ 0 := by
    rw [integral_const, probReal_univ, one_smul]
    exact fun h ↦ one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h)
  have hNa : TendstoInMeasure P (fun t ω ↦ (N t ω : ℝ) / t) atTop (fun _ ↦ (1 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae_filter
      (fun t ↦ (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ ↦ (⌊t⌋₊ : ℝ) / t) P))
      (Eventually.of_forall fun ω ↦ by
        simpa [N] using
          tendsto_natFloor_mul_add_div zero_lt_one (b := fun _ ↦ 0) (fun _ ↦ by omega) ω)
  refine ⟨X, N, memLp_const μ₀, hX_indep, fun _ ↦ IdentDistrib.refl aemeasurable_const,
    hmean_ne, hNa, fun hconv ↦ ?_⟩
  let f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 2)) ℝ :=
    ⟨⟨fun x ↦ min 1 ‖x‖, continuous_const.min continuous_norm⟩, 1, fun x y ↦ by
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [le_min zero_le_one (norm_nonneg x), min_le_left 1 ‖y‖],
        by linarith [le_min zero_le_one (norm_nonneg y), min_le_left 1 ‖x‖]⟩⟩
  have hf_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv.tendsto) f
  have hmap_zero : ∫ x, f x ∂((multivariateGaussian 0
      ((1 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℝ))).map id) = 0 := by
    rw [Measure.map_id, one_smul, TauCeti.Probability.multivariateGaussian_zero_right,
      integral_dirac' f 0 f.continuous.stronglyMeasurable]; simp [f]
  have hnorm_μ₀ : ‖μ₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [μ₀, Fin.sum_univ_two]
  have h_one : Tendsto
      (fun t : ℝ ↦ ∫ x, f x ∂(P.map (fun ω ↦ (√t)⁻¹ • ∑ k ∈ Finset.range (N t ω), X k ω)))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with t ht
    have ht_pos : 0 < t := by linarith
    have hfl_ge : 1 ≤ (√t)⁻¹ * (⌊t⌋₊ : ℝ) := by
      have h1 : t / 2 ≤ (⌊t⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one t]
      have h2 : √t ≤ t / 2 :=
        Real.sqrt_sq (by linarith : 0 ≤ t / 2) ▸ Real.sqrt_le_sqrt (by nlinarith)
      exact div_eq_inv_mul (⌊t⌋₊ : ℝ) (√t) ▸
        (le_div_iff₀ (Real.sqrt_pos.mpr ht_pos)).mpr (by linarith)
    rw [show (fun ω : EuclideanSpace ℝ (Fin 2) ↦ (√t)⁻¹ • ∑ k ∈ Finset.range (N t ω), X k ω) =
          fun _ ↦ ((√t)⁻¹ * (⌊t⌋₊ : ℝ)) • μ₀ by
        ext ω i; simp [X, N, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc],
      Measure.map_const, measure_univ, one_smul,
      integral_dirac' f _ f.continuous.stronglyMeasurable]
    simp only [f, BoundedContinuousFunction.coe_mk, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t)) (Nat.cast_nonneg _)),
      hnorm_μ₀, mul_one, min_eq_left hfl_ge]
  exact zero_ne_one <| tendsto_nhds_unique
    (by simpa only [Measure.coe_toProbabilityMeasure, hmap_zero] using hf_lim) h_one

/-- **Counterexample (`θ > 0` cannot be weakened to `θ = 0`)**: with centered unit-covariance
Gaussian increments (`Σ = 1`), `N t ω = 0` satisfies `N t / t → 0`, yet `(√(N t ω : ℝ))⁻¹ •
∑ k < N t ω, X k ω = 0` fails to converge in distribution to `multivariateGaussian 0 1`. -/
theorem exists_not_tendstoInDistribution_stopped_sum_zero_rate :
    ∃ (P : Measure (ℕ → EuclideanSpace ℝ (Fin 2))) (_hP : IsProbabilityMeasure P)
      (X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2))
      (N : ℝ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℕ),
      MemLp (X 0) 2 P ∧ ∫ ω, X 0 ω ∂P = 0 ∧ iIndepFun X P ∧
      (∀ k, IdentDistrib (X k) (X 0) P P) ∧ TauCeti.covMatrix (P.map (X 0)) = 1 ∧
      TendstoInMeasure P (fun t ω ↦ (N t ω : ℝ) / t) atTop (fun _ ↦ (0 : ℝ)) ∧
      ¬ TendstoInDistribution (fun t ω ↦ (√(N t ω : ℝ))⁻¹ • ∑ k ∈ Finset.range (N t ω), X k ω)
        atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (fun _ ↦ P) (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let P : Measure (ℕ → EuclideanSpace ℝ (Fin 2)) := Measure.infinitePi fun _ : ℕ ↦ stdG2
  let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω k
  let N : ℝ → (ℕ → EuclideanSpace ℝ (Fin 2)) → ℕ := fun _ _ ↦ 0
  have hmap0 : P.map (X 0) = stdG2 := Measure.infinitePi_map_eval _ 0
  have hX_Lp : MemLp (X 0) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).mp
      (hmap0 ▸ IsGaussian.memLp_id stdG2 2 ENNReal.ofNat_ne_top)
  have hX_mean : ∫ ω, X 0 ω ∂P = 0 := TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
    ⟨(measurable_pi_apply 0).aemeasurable, hmap0⟩
  have hNa : TendstoInMeasure P (fun t ω ↦ (N t ω : ℝ) / t) atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_dist]; intro ε hε; simp [N, hε.not_ge]
  refine ⟨P, inferInstance, X, N, hX_Lp, hX_mean,
    TauCeti.Probability.iIndepFun_eval_infinitePi _,
    fun k ↦ stdG2.identDistrib_eval_infinitePi k 0,
    hmap0 ▸ TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one,
    hNa, fun hconv ↦ ?_⟩
  have hproj := hconv.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  let μ0 : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  let μG : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hlaw_seq (t : ℝ) : (P.map ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) ∘
      fun ω ↦ (√(N t ω : ℝ))⁻¹ • ∑ k ∈ Finset.range (N t ω), X k ω)).toProbabilityMeasure = μ0 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Measure.coe_toProbabilityMeasure]
    dsimp only [ProbabilityMeasure.coe_mk, μ0]
    rw [show ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) ∘
          fun ω ↦ (√(N t ω : ℝ))⁻¹ • ∑ k ∈ Finset.range (N t ω), X k ω) = fun _ ↦ (0 : ℝ) by
        ext ω; simp [N], Measure.map_const P 0, measure_univ, one_smul]
  have hlaw_gauss : ((multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) ∘ id)).toProbabilityMeasure = μG := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Measure.coe_toProbabilityMeasure]
    dsimp only [ProbabilityMeasure.coe_mk, μG]
    have hmap := map_inner_right_multivariateGaussian (ι := Fin 2)
      0 (toLp 2 ![1, 0]) Matrix.PosSemidef.one
    have hv : NNReal.mk ((toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)).ofLp ⬝ᵥ
        (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (toLp 2 ![1, 0]).ofLp)
        (Matrix.PosSemidef.one.dotProduct_mulVec_nonneg _) = 1 :=
      NNReal.coe_injective (by simp [dotProduct, Fin.sum_univ_two])
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, toLp 2 ![1, 0]⟫) =
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) ∘ id by
        ext z; simp [PiLp.inner_apply, Fin.sum_univ_two], inner_zero_left] at hmap
    exact hmap.trans (congrArg (gaussianReal 0) hv)
  have htend : Tendsto (fun _ : ℝ ↦ μ0) atTop (𝓝 μG) := by
    have ht := hproj.tendsto; rw [hlaw_gauss] at ht; exact ht.congr hlaw_seq
  have hmeas := congrArg (fun (μ : ProbabilityMeasure ℝ) ↦ (μ : Measure ℝ).real {0})
    (tendsto_nhds_unique htend (tendsto_const_nhds (x := μ0))).symm
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  dsimp only [μ0, μG, ProbabilityMeasure.coe_mk] at hmeas
  simp [Measure.real, measure_singleton (0 : ℝ)] at hmeas

end Counterexamples

end ProbabilityTheory

end
