module

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.Resampling.Bootstrap
public import PaperLib.Statistics.Resampling.BootstrapCLTExt
public import Mathlib.Data.Matrix.Block

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Independence.InfinitePi

/-!
# Product Weak Convergence, Moving-Center Delta Method, and Bootstrap Percentile Intervals

This module builds on the bootstrap central limit theorem to establish:

1. **Product and block-diagonal Gaussian weak convergence**: joint convergence in distribution on
   `Measure.prod` and `Measure.pi`, and block-diagonal `ProbabilityTheory.multivariateGaussian`
   limit theorems for independent finite cohorts.
2. **Moving-center stochastic delta method**: normed-space, multivariate Jacobian, and scalar
   gradient moving-center delta methods for sequences centered at consistent estimates `θHat n → θ₀`
   with continuous derivative at `θ₀`, together with the conditional bootstrap delta method.
3. **Bootstrap percentile confidence interval consistency and sharpness witnesses**: automatic
   `AEMeasurable` regularity of bootstrap quantile endpoints, asymmetric and equal-tailed asymptotic
   coverage consistency (`Shao & Tu Theorem 4.1(iii)`) under positive asymptotic variance, the
   zero-variance Dirac sharpness counterexample, and a non-degenerate standard-normal witness.

## Main declarations

- `ProbabilityTheory.tendstoInDistribution_prod`, `ProbabilityTheory.tendstoInDistribution_pi`,
  `ProbabilityTheory.tendstoInDistribution_prod_multivariateGaussian`,
  `ProbabilityTheory.posSemidef_blockDiagonal'`,
  `ProbabilityTheory.tendstoInDistribution_pi_multivariateGaussian`: joint distributional
  convergence of independent sequences and block-diagonal Gaussian product limits.
- `ProbabilityTheory.tendstoInDistribution_smul_sub_moving_center`,
  `ProbabilityTheory.tendstoInDistribution_delta_moving_center`,
  `ProbabilityTheory.tendstoInDistribution_delta_moving_center_real`,
  `ProbabilityTheory.ae_tendstoInDistribution_bootstrap_delta_multivariateGaussian`:
  moving-center Fréchet and Jacobian delta methods and conditional bootstrap delta method.
- `ProbabilityTheory.aemeasurable_genInvCdf_cdf_bootstrapSampleLaw_map`,
  `ProbabilityTheory.tendsto_coverage_bootstrap_percentile_Icc_asymmetric`,
  `ProbabilityTheory.tendsto_coverage_bootstrap_percentile_Icc`,
  `ProbabilityTheory.coverage_bootstrap_percentile_dirac_zero_eq_one`,
  `ProbabilityTheory.not_tendsto_coverage_bootstrap_percentile_dirac_zero`,
  `ProbabilityTheory.exists_bootstrap_clt_delta_and_percentile_witness`: bootstrap quantile
  measurability, percentile confidence interval consistency, zero-variance Dirac counterexample,
  and non-degenerate joint witness.

## References

* Polina Arsenteva, Mohamed Amine Benadjaoud, Hervé Cardot, *Bootstrap inference for linear
  regression between variables that are never jointly observed: application in in vivo
  experiments*, arXiv:2403.00140 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Independent Product Weak Convergence and Moving-Center Delta Method -/

section ProductWeakConvergenceAndMovingDelta

/-- **Joint weak convergence on product probability spaces**: for sequences `X₁` and `X₂` in
finite-dimensional real inner product Borel spaces `E₁` and `E₂` converging in distribution along
`atTop` to `Z₁` and `Z₂`, the product map `(p.1, p.2) ↦ (X₁ n p.1, X₂ n p.2)` under
`(P₁ n).prod (P₂ n)` converges in distribution to `(q.1, q.2) ↦ (Z₁ q.1, Z₂ q.2)` under
`P₁'.prod P₂'`. -/
theorem tendstoInDistribution_prod {E₁ E₂ Ω₁' Ω₂' : Type*} {Ω₁ Ω₂ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)]
    {P₁ : (n : ℕ) → Measure (Ω₁ n)} {P₂ : (n : ℕ) → Measure (Ω₂ n)}
    [∀ n, IsProbabilityMeasure (P₁ n)] [∀ n, IsProbabilityMeasure (P₂ n)]
    [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂'] {P₁' : Measure Ω₁'} {P₂' : Measure Ω₂'}
    [IsProbabilityMeasure P₁'] [IsProbabilityMeasure P₂']
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {X₁ : (n : ℕ) → Ω₁ n → E₁} {X₂ : (n : ℕ) → Ω₂ n → E₂} {Z₁ : Ω₁' → E₁} {Z₂ : Ω₂' → E₂}
    (h₁ : TendstoInDistribution X₁ atTop Z₁ P₁ P₁')
    (h₂ : TendstoInDistribution X₂ atTop Z₂ P₂ P₂') :
    TendstoInDistribution (fun n (p : Ω₁ n × Ω₂ n) ↦ (X₁ n p.1, X₂ n p.2))
      atTop (fun (q : Ω₁' × Ω₂') ↦ (Z₁ q.1, Z₂ q.2))
      (fun n ↦ (P₁ n).prod (P₂ n)) (P₁'.prod P₂') := by
  have hlp : TendstoInDistribution (fun n (p : Ω₁ n × Ω₂ n) ↦ toLp 2 (X₁ n p.1, X₂ n p.2))
      atTop (fun (q : Ω₁' × Ω₂') ↦ toLp 2 (Z₁ q.1, Z₂ q.2))
      (fun n ↦ (P₁ n).prod (P₂ n)) (P₁'.prod P₂') := by
    have hm_n (n : ℕ) : AEMeasurable (fun p : Ω₁ n × Ω₂ n ↦ toLp 2 (X₁ n p.1, X₂ n p.2))
        ((P₁ n).prod (P₂ n)) :=
      (MeasurableEquiv.toLp 2 (E₁ × E₂)).measurable.comp_aemeasurable
        (((h₁.forall_aemeasurable n).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).prodMk
          ((h₂.forall_aemeasurable n).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
    have hm_lim : AEMeasurable (fun q : Ω₁' × Ω₂' ↦ toLp 2 (Z₁ q.1, Z₂ q.2)) (P₁'.prod P₂') :=
      (MeasurableEquiv.toLp 2 (E₁ × E₂)).measurable.comp_aemeasurable
        ((h₁.aemeasurable_limit.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).prodMk
          (h₂.aemeasurable_limit.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
    refine TendstoInDistribution.of_tendsto_charFun hm_n hm_lim fun t ↦ ?_
    have hmap_n (n : ℕ) : ((P₁ n).prod (P₂ n)).map (fun p ↦ toLp 2 (X₁ n p.1, X₂ n p.2)) =
        (((P₁ n).map (X₁ n)).prod ((P₂ n).map (X₂ n))).map (toLp 2) := by
      have hp : AEMeasurable (Prod.map (X₁ n) (X₂ n)) ((P₁ n).prod (P₂ n)) :=
        ((h₁.forall_aemeasurable n).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).prodMk
          ((h₂.forall_aemeasurable n).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      have hcomp : (fun p : Ω₁ n × Ω₂ n ↦ toLp 2 (X₁ n p.1, X₂ n p.2)) =
          (toLp 2) ∘ (Prod.map (X₁ n) (X₂ n)) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
          (WithLp.prod_continuous_toLp (p := 2) (α := E₁) (β := E₂)).measurable.aemeasurable hp,
        Measure.map_prod_map_of_aemeasurable (P₁ n) (P₂ n) (h₁.forall_aemeasurable n)
          (h₂.forall_aemeasurable n)]
    have hmap_lim : (P₁'.prod P₂').map (fun q ↦ toLp 2 (Z₁ q.1, Z₂ q.2)) =
        ((P₁'.map Z₁).prod (P₂'.map Z₂)).map (toLp 2) := by
      have hp : AEMeasurable (Prod.map Z₁ Z₂) (P₁'.prod P₂') :=
        (h₁.aemeasurable_limit.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).prodMk
          (h₂.aemeasurable_limit.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      have hcomp : (fun q : Ω₁' × Ω₂' ↦ toLp 2 (Z₁ q.1, Z₂ q.2)) =
          (toLp 2) ∘ (Prod.map Z₁ Z₂) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
          (WithLp.prod_continuous_toLp (p := 2) (α := E₁) (β := E₂)).measurable.aemeasurable hp,
        Measure.map_prod_map_of_aemeasurable P₁' P₂' h₁.aemeasurable_limit h₂.aemeasurable_limit]
    simp_rw [hmap_n, hmap_lim]
    have (n : ℕ) : IsProbabilityMeasure ((P₁ n).map (X₁ n)) :=
      (Measure.isProbabilityMeasure_map_iff (h₁.forall_aemeasurable n)).mpr inferInstance
    have (n : ℕ) : IsProbabilityMeasure ((P₂ n).map (X₂ n)) :=
      (Measure.isProbabilityMeasure_map_iff (h₂.forall_aemeasurable n)).mpr inferInstance
    have : IsProbabilityMeasure (P₁'.map Z₁) :=
      (Measure.isProbabilityMeasure_map_iff h₁.aemeasurable_limit).mpr inferInstance
    have : IsProbabilityMeasure (P₂'.map Z₂) :=
      (Measure.isProbabilityMeasure_map_iff h₂.aemeasurable_limit).mpr inferInstance
    simp_rw [charFun_prod]
    exact (h₁.tendsto_charFun (ofLp t).1).mul (h₂.tendsto_charFun (ofLp t).2)
  exact hlp.continuous_comp (WithLp.prod_continuous_ofLp (p := 2) (α := E₁) (β := E₂))

/-- **Joint weak convergence on finite indexed product spaces `Measure.pi`**: for a finite family
`k : κ` of sequences `X k` in finite-dimensional real inner product Borel spaces `E k` converging
in distribution to `Z k`, the coordinatewise product map under `Measure.pi (fun k ↦ P k n)`
converges in distribution to `fun ω' k ↦ Z k (ω' k)` under `Measure.pi P'`. -/
theorem tendstoInDistribution_pi {κ : Type*} [Fintype κ] {E Ω' : κ → Type*}
    {Ω : κ → ℕ → Type*} [∀ k n, MeasurableSpace (Ω k n)]
    {P : ∀ k (n : ℕ), Measure (Ω k n)} [∀ k n, IsProbabilityMeasure (P k n)]
    [∀ k, MeasurableSpace (Ω' k)] {P' : ∀ k, Measure (Ω' k)} [∀ k, IsProbabilityMeasure (P' k)]
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    [∀ k, FiniteDimensional ℝ (E k)] [∀ k, MeasurableSpace (E k)] [∀ k, BorelSpace (E k)]
    {X : ∀ k (n : ℕ), Ω k n → E k} {Z : ∀ k, Ω' k → E k}
    (h : ∀ k, TendstoInDistribution (X k) atTop (Z k) (P k) (P' k)) :
    TendstoInDistribution (fun n (ω : ∀ k, Ω k n) (k : κ) ↦ X k n (ω k))
      atTop (fun (ω' : ∀ k, Ω' k) (k : κ) ↦ Z k (ω' k))
      (fun n ↦ Measure.pi fun k ↦ P k n) (Measure.pi P') := by
  have hlp : TendstoInDistribution (fun n (ω : ∀ k, Ω k n) ↦ toLp 2 fun k ↦ X k n (ω k))
      atTop (fun (ω' : ∀ k, Ω' k) ↦ toLp 2 fun k ↦ Z k (ω' k))
      (fun n ↦ Measure.pi fun k ↦ P k n) (Measure.pi P') := by
    have hm_pi_n (n : ℕ) : AEMeasurable (fun (ω : ∀ k, Ω k n) k ↦ X k n (ω k))
        (Measure.pi fun k ↦ P k n) :=
      AEMeasurable.of_eval fun k ↦
        ((h k).forall_aemeasurable n).comp_quasiMeasurePreserving
          (MeasureTheory.measurePreserving_eval _ k).quasiMeasurePreserving
    have hm_pi_lim : AEMeasurable (fun (ω' : ∀ k, Ω' k) k ↦ Z k (ω' k)) (Measure.pi P') :=
      AEMeasurable.of_eval fun k ↦
        (h k).aemeasurable_limit.comp_quasiMeasurePreserving
          (MeasureTheory.measurePreserving_eval _ k).quasiMeasurePreserving
    refine TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ (MeasurableEquiv.toLp 2 (∀ k, E k)).measurable.comp_aemeasurable (hm_pi_n n))
      ((MeasurableEquiv.toLp 2 (∀ k, E k)).measurable.comp_aemeasurable hm_pi_lim) fun t ↦ ?_
    have hmap_n (n : ℕ) : (Measure.pi fun k ↦ P k n).map (fun ω ↦ toLp 2 fun k ↦ X k n (ω k)) =
        (Measure.pi fun k ↦ (P k n).map (X k n)).map (toLp 2) := by
      have hcomp : (fun ω : ∀ k, Ω k n ↦ toLp 2 fun k ↦ X k n (ω k)) =
          (toLp 2) ∘ (fun ω k ↦ X k n (ω k)) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
          (PiLp.continuous_toLp 2 E).measurable.aemeasurable (hm_pi_n n),
        Measure.pi_map_pi fun k ↦ (h k).forall_aemeasurable n]
    have hmap_lim : (Measure.pi P').map (fun ω' ↦ toLp 2 fun k ↦ Z k (ω' k)) =
        (Measure.pi fun k ↦ (P' k).map (Z k)).map (toLp 2) := by
      have hcomp : (fun ω' : ∀ k, Ω' k ↦ toLp 2 fun k ↦ Z k (ω' k)) =
          (toLp 2) ∘ (fun ω' k ↦ Z k (ω' k)) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
          (PiLp.continuous_toLp 2 E).measurable.aemeasurable hm_pi_lim,
        Measure.pi_map_pi fun k ↦ (h k).aemeasurable_limit]
    simp_rw [hmap_n, hmap_lim]
    have (k : κ) (n : ℕ) : IsProbabilityMeasure ((P k n).map (X k n)) :=
      (Measure.isProbabilityMeasure_map_iff ((h k).forall_aemeasurable n)).mpr inferInstance
    have (k : κ) : IsProbabilityMeasure ((P' k).map (Z k)) :=
      (Measure.isProbabilityMeasure_map_iff (h k).aemeasurable_limit).mpr inferInstance
    simp_rw [charFun_pi]
    exact tendsto_finsetProd Finset.univ fun k _ ↦ (h k).tendsto_charFun (t k)
  exact hlp.continuous_comp (PiLp.continuous_ofLp 2 E)

/-- **Two-sample independent Gaussian weak convergence into block-diagonal
`multivariateGaussian`**: if `X₁` and `X₂` converge in distribution to `multivariateGaussian m₁ S₁`
and `multivariateGaussian m₂ S₂` (`S₁.PosSemidef`, `S₂.PosSemidef`), their `Sum.elim`
concatenation under `(P₁ n).prod (P₂ n)` converges in distribution to
`multivariateGaussian (toLp 2 (Sum.elim m₁.ofLp m₂.ofLp)) (Matrix.fromBlocks S₁ 0 0 S₂)`. -/
theorem tendstoInDistribution_prod_multivariateGaussian {ι₁ ι₂ Ω₁' Ω₂' Ω'' : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {Ω₁ Ω₂ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)]
    {P₁ : (n : ℕ) → Measure (Ω₁ n)} {P₂ : (n : ℕ) → Measure (Ω₂ n)}
    [∀ n, IsProbabilityMeasure (P₁ n)] [∀ n, IsProbabilityMeasure (P₂ n)]
    [MeasurableSpace Ω₁'] [MeasurableSpace Ω₂'] [MeasurableSpace Ω'']
    {P₁' : Measure Ω₁'} {P₂' : Measure Ω₂'} {P'' : Measure Ω''}
    [IsProbabilityMeasure P₁'] [IsProbabilityMeasure P₂'] [IsProbabilityMeasure P'']
    {X₁ : (n : ℕ) → Ω₁ n → EuclideanSpace ℝ ι₁} {X₂ : (n : ℕ) → Ω₂ n → EuclideanSpace ℝ ι₂}
    {Z₁ : Ω₁' → EuclideanSpace ℝ ι₁} {Z₂ : Ω₂' → EuclideanSpace ℝ ι₂}
    {W : Ω'' → EuclideanSpace ℝ (ι₁ ⊕ ι₂)}
    {m₁ : EuclideanSpace ℝ ι₁} {m₂ : EuclideanSpace ℝ ι₂}
    {S₁ : Matrix ι₁ ι₁ ℝ} {S₂ : Matrix ι₂ ι₂ ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (h₁ : TendstoInDistribution X₁ atTop Z₁ P₁ P₁')
    (h₂ : TendstoInDistribution X₂ atTop Z₂ P₂ P₂')
    (hZ₁ : HasLaw Z₁ (multivariateGaussian m₁ S₁) P₁')
    (hZ₂ : HasLaw Z₂ (multivariateGaussian m₂ S₂) P₂')
    (hW : HasLaw W (multivariateGaussian (toLp 2 (Sum.elim m₁.ofLp m₂.ofLp))
      (Matrix.fromBlocks S₁ 0 0 S₂)) P'') :
    TendstoInDistribution
      (fun n (p : Ω₁ n × Ω₂ n) ↦ toLp 2 (Sum.elim (X₁ n p.1).ofLp (X₂ n p.2).ofLp))
      atTop W (fun n ↦ (P₁ n).prod (P₂ n)) P'' := by
  let cat : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂ → EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
    fun z ↦ toLp 2 (Sum.elim z.1.ofLp z.2.ofLp)
  have hcat_cont : Continuous cat := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ ?_)
    cases s with
    | inl i => exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
    | inr j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
  have htd := (tendstoInDistribution_prod h₁ h₂).continuous_comp hcat_cont
  have hlaw : (P₁'.prod P₂').map (fun q ↦ cat (Z₁ q.1, Z₂ q.2)) = P''.map W := by
    rw [hW.map_eq]
    have hp : AEMeasurable (Prod.map Z₁ Z₂) (P₁'.prod P₂') :=
      (hZ₁.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        (hZ₂.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hmap1 : (P₁'.prod P₂').map (fun q ↦ cat (Z₁ q.1, Z₂ q.2)) =
        ((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map cat := by
      have hcomp : (fun q : Ω₁' × Ω₂' ↦ cat (Z₁ q.1, Z₂ q.2)) = cat ∘ (Prod.map Z₁ Z₂) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hcat_cont.measurable.aemeasurable hp,
        ← Measure.map_prod_map_of_aemeasurable P₁' P₂' hZ₁.aemeasurable hZ₂.aemeasurable,
        hZ₁.map_eq, hZ₂.map_eq]
    rw [hmap1]
    have : IsProbabilityMeasure
        (((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map cat) :=
      (Measure.isProbabilityMeasure_map_iff hcat_cont.measurable.aemeasurable).mpr inferInstance
    refine Measure.ext_of_charFun <| funext fun t ↦ ?_
    let t₁ : EuclideanSpace ℝ ι₁ := toLp 2 (t.ofLp ∘ Sum.inl)
    let t₂ : EuclideanSpace ℝ ι₂ := toLp 2 (t.ofLp ∘ Sum.inr)
    have hcf1 : charFun (((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map cat)
        t = charFun (multivariateGaussian m₁ S₁) t₁ *
          charFun (multivariateGaussian m₂ S₂) t₂ := by
      have hm_exp : AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦ Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I))
          (((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map cat) :=
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦
          Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I)).aestronglyMeasurable
      rw [charFun_apply, integral_map hcat_cont.measurable.aemeasurable hm_exp]
      have hpt (z : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) :
          Complex.exp ((⟪cat z, t⟫ : ℂ) * Complex.I) =
            Complex.exp ((⟪z.1, t₁⟫ : ℂ) * Complex.I) *
              Complex.exp ((⟪z.2, t₂⟫ : ℂ) * Complex.I) := by
        have hlin : ⟪cat z, t⟫ = ⟪z.1, t₁⟫ + ⟪z.2, t₂⟫ := by
          simp only [cat, t₁, t₂, PiLp.inner_apply, Fintype.sum_sum_type, Sum.elim_inl,
            Sum.elim_inr, Function.comp_apply]
        rw [hlin, Complex.ofReal_add, add_mul, Complex.exp_add]
      simp_rw [hpt]
      rw [integral_prod_mul (fun x ↦ Complex.exp ((⟪x, t₁⟫ : ℂ) * Complex.I))
        (fun y ↦ Complex.exp ((⟪y, t₂⟫ : ℂ) * Complex.I))]
      simp only [charFun_apply]
    rw [hcf1, charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₂,
      charFun_multivariateGaussian (hS₁.fromBlocks_zero_zero hS₂), ← Complex.exp_add]
    congr 1
    have hinner : ⟪t, toLp 2 (Sum.elim m₁.ofLp m₂.ofLp)⟫ = ⟪t₁, m₁⟫ + ⟪t₂, m₂⟫ := by
      simp only [t₁, t₂, PiLp.inner_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply]
    have hquad : t.ofLp ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂) *ᵥ t.ofLp =
        t₁.ofLp ⬝ᵥ S₁ *ᵥ t₁.ofLp + t₂.ofLp ⬝ᵥ S₂ *ᵥ t₂.ofLp := by
      have ht : t.ofLp = Sum.elim t₁.ofLp t₂.ofLp := by ext (i | j) <;> rfl
      have h1 : (t₁.ofLp ⊕ᵥ t₂.ofLp) ∘ Sum.inl = t₁.ofLp := rfl
      have h2 : (t₁.ofLp ⊕ᵥ t₂.ofLp) ∘ Sum.inr = t₂.ofLp := rfl
      rw [ht]
      simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
        dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h1, h2]
    rw [hinner, hquad]
    push_cast
    ring
  refine ⟨htd.forall_aemeasurable, hW.aemeasurable, ?_⟩
  have : IsProbabilityMeasure ((P₁'.prod P₂').map (fun q ↦ cat (Z₁ q.1, Z₂ q.2))) :=
    (Measure.isProbabilityMeasure_map_iff htd.aemeasurable_limit).mpr inferInstance
  have hlim : ((P₁'.prod P₂').map (fun q ↦ cat (Z₁ q.1, Z₂ q.2))).toProbabilityMeasure =
      (P''.map W).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr hlaw
  rw [← hlim]
  exact htd.tendsto

/-- Indexed block-diagonal matrix `Matrix.blockDiagonal' S` of positive semidefinite real matrices
is positive semidefinite. -/
theorem posSemidef_blockDiagonal' {κ : Type*} [Finite κ] [DecidableEq κ] {ι : κ → Type*}
    [∀ k, Finite (ι k)] {S : ∀ k, Matrix (ι k) (ι k) ℝ} (hS : ∀ k, (S k).PosSemidef) :
    (Matrix.blockDiagonal' S).PosSemidef := by
  have := Fintype.ofFinite κ
  have (k : κ) := Fintype.ofFinite (ι k)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [Matrix.conjTranspose_apply, Matrix.blockDiagonal'_apply, ↓reduceDIte, cast_eq]
      exact (hS k₁).isHermitian.apply _ _
    · simp [Matrix.blockDiagonal'_apply, hk, Ne.symm hk]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sigma]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hrow (i : ι k) :
        ∑ k' : κ, ∑ j : ι k', Matrix.blockDiagonal' S ⟨k, i⟩ ⟨k', j⟩ * x ⟨k', j⟩ =
          ∑ j : ι k, S k i j * x ⟨k, j⟩ := by
      rw [Finset.sum_eq_single k]
      · simp [Matrix.blockDiagonal'_apply]
      · intro k' _ hk'; exact Finset.sum_eq_zero fun j _ ↦ by
          simp [Matrix.blockDiagonal'_apply, Ne.symm hk']
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp_rw [hrow]
    exact (hS k).dotProduct_mulVec_nonneg (fun i ↦ x ⟨k, i⟩)

/-- **Finite indexed independent Gaussian weak convergence into `Matrix.blockDiagonal'`**: if a
finite family `k : κ` of sequences `X k` converges in distribution to `multivariateGaussian (m k)
(S k)` (`(S k).PosSemidef`), their sigma-type concatenation under `Measure.pi (fun k ↦ P k n)`
converges in distribution to `multivariateGaussian (toLp 2 fun p ↦ m p.1 p.2)
(Matrix.blockDiagonal' S)`. -/
theorem tendstoInDistribution_pi_multivariateGaussian {κ Ω'' : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {Ω' : κ → Type*} {Ω : κ → ℕ → Type*} [∀ k n, MeasurableSpace (Ω k n)]
    {P : ∀ k (n : ℕ), Measure (Ω k n)} [∀ k n, IsProbabilityMeasure (P k n)]
    [∀ k, MeasurableSpace (Ω' k)] {P' : ∀ k, Measure (Ω' k)} [∀ k, IsProbabilityMeasure (P' k)]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : ∀ k (n : ℕ), Ω k n → EuclideanSpace ℝ (ι k)}
    {Z : ∀ k, Ω' k → EuclideanSpace ℝ (ι k)}
    {W : Ω'' → EuclideanSpace ℝ (Σ k, ι k)}
    {m : ∀ k, EuclideanSpace ℝ (ι k)} {S : ∀ k, Matrix (ι k) (ι k) ℝ}
    (hS : ∀ k, (S k).PosSemidef)
    (h : ∀ k, TendstoInDistribution (X k) atTop (Z k) (P k) (P' k))
    (hZ : ∀ k, HasLaw (Z k) (multivariateGaussian (m k) (S k)) (P' k))
    (hW : HasLaw W (multivariateGaussian (toLp 2 fun p : Σ k, ι k ↦ m p.1 p.2)
      (Matrix.blockDiagonal' S)) P'') :
    TendstoInDistribution
      (fun n (ω : ∀ k, Ω k n) ↦ toLp 2 fun p : Σ k, ι k ↦ X p.1 n (ω p.1) p.2)
      atTop W (fun n ↦ Measure.pi fun k ↦ P k n) P'' := by
  let cat : (∀ k, EuclideanSpace ℝ (ι k)) → EuclideanSpace ℝ (Σ k, ι k) :=
    fun z ↦ toLp 2 fun p : Σ k, ι k ↦ z p.1 p.2
  have hcat_cont : Continuous cat :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun p ↦
        (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.comp (continuous_apply p.1))
  have htd := (tendstoInDistribution_pi h).continuous_comp hcat_cont
  have hlaw : (Measure.pi P').map (fun ω' ↦ cat fun k ↦ Z k (ω' k)) = P''.map W := by
    rw [hW.map_eq]
    have hm_pi : AEMeasurable (fun (ω' : ∀ k, Ω' k) k ↦ Z k (ω' k)) (Measure.pi P') :=
      AEMeasurable.of_eval fun k ↦
        (hZ k).aemeasurable.comp_quasiMeasurePreserving
          (MeasureTheory.measurePreserving_eval _ k).quasiMeasurePreserving
    have hmap1 : (Measure.pi P').map (fun ω' ↦ cat fun k ↦ Z k (ω' k)) =
        (Measure.pi fun k ↦ multivariateGaussian (m k) (S k)).map cat := by
      have hcomp : (fun ω' : ∀ k, Ω' k ↦ cat fun k ↦ Z k (ω' k)) =
          cat ∘ (fun ω' k ↦ Z k (ω' k)) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hcat_cont.measurable.aemeasurable hm_pi,
        Measure.pi_map_pi fun k ↦ (hZ k).aemeasurable]
      have hZmap (k : κ) : (P' k).map (Z k) = multivariateGaussian (m k) (S k) := (hZ k).map_eq
      simp_rw [hZmap]
    rw [hmap1]
    have : IsProbabilityMeasure
        ((Measure.pi fun k ↦ multivariateGaussian (m k) (S k)).map cat) :=
      (Measure.isProbabilityMeasure_map_iff hcat_cont.measurable.aemeasurable).mpr inferInstance
    refine Measure.ext_of_charFun <| funext fun t ↦ ?_
    let tk (k : κ) : EuclideanSpace ℝ (ι k) := toLp 2 fun i ↦ t ⟨k, i⟩
    have hcf1 : charFun ((Measure.pi fun k ↦ multivariateGaussian (m k) (S k)).map cat) t =
        ∏ k : κ, charFun (multivariateGaussian (m k) (S k)) (tk k) := by
      have hm_exp : AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Σ k, ι k) ↦ Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I))
          ((Measure.pi fun k ↦ multivariateGaussian (m k) (S k)).map cat) :=
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Σ k, ι k) ↦
          Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I)).aestronglyMeasurable
      rw [charFun_apply, integral_map hcat_cont.measurable.aemeasurable hm_exp]
      have hpt (z : ∀ k, EuclideanSpace ℝ (ι k)) :
          Complex.exp ((⟪cat z, t⟫ : ℂ) * Complex.I) =
            ∏ k : κ, Complex.exp ((⟪z k, tk k⟫ : ℂ) * Complex.I) := by
        have hlin : ⟪cat z, t⟫ = ∑ k : κ, ⟪z k, tk k⟫ := by
          simp only [cat, tk, PiLp.inner_apply, Fintype.sum_sigma]
        rw [hlin, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      simp_rw [hpt]
      rw [integral_fintype_prod_eq_prod (fun k x ↦ Complex.exp ((⟪x, tk k⟫ : ℂ) * Complex.I))]
      simp only [charFun_apply]
    rw [hcf1, charFun_multivariateGaussian (posSemidef_blockDiagonal' hS)]
    simp_rw [fun k ↦ charFun_multivariateGaussian (hS k) (tk k)]
    rw [← Complex.exp_sum]
    congr 1
    have hinner : ⟪t, toLp 2 fun p : Σ k, ι k ↦ m p.1 p.2⟫ = ∑ k : κ, ⟪tk k, m k⟫ := by
      simp only [tk, PiLp.inner_apply, Fintype.sum_sigma]
    have hquad : t.ofLp ⬝ᵥ (Matrix.blockDiagonal' S) *ᵥ t.ofLp =
        ∑ k : κ, (tk k).ofLp ⬝ᵥ (S k) *ᵥ (tk k).ofLp := by
      simp only [tk, dotProduct, Matrix.mulVec, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single k]
      · simp [Matrix.blockDiagonal'_apply]
      · intro k' _ hk'; exact Finset.sum_eq_zero fun j _ ↦ by
          simp [Matrix.blockDiagonal'_apply, Ne.symm hk']
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hinner, hquad]
    push_cast
    simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
  refine ⟨htd.forall_aemeasurable, hW.aemeasurable, ?_⟩
  have : IsProbabilityMeasure ((Measure.pi P').map (fun ω' ↦ cat fun k ↦ Z k (ω' k))) :=
    (Measure.isProbabilityMeasure_map_iff htd.aemeasurable_limit).mpr inferInstance
  have hlim : ((Measure.pi P').map (fun ω' ↦ cat fun k ↦ Z k (ω' k))).toProbabilityMeasure =
      (P''.map W).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr hlaw
  rw [← hlim]
  exact htd.tendsto

/-- **Normed-space moving-center stochastic delta method**: if `r i → +∞`, `θHat i → θ₀`,
`r i • (TStar i - θHat i) → Z` in distribution, `g : E → F` is differentiable on a neighborhood
`U ∈ 𝓝 θ₀` with `ContinuousAt (fderiv ℝ g) θ₀`, and `g ∘ TStar i` is `(P i)`-a.e. measurable,
then `r i • (g (TStar i) - g (θHat i)) → fderiv ℝ g θ₀ Z` in distribution. -/
theorem tendstoInDistribution_smul_sub_moving_center
    {J E F Ω' : Type*} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {l : Filter J} [l.IsCountablyGenerated] {r : J → ℝ} {θHat : J → E} {θ₀ : E}
    {TStar : (i : J) → Ω i → E} {Z : Ω' → E} {g : E → F}
    (hr : Tendsto r l atTop) (hθ : Tendsto θHat l (𝓝 θ₀))
    (hXZ : TendstoInDistribution (fun i ω ↦ r i • (TStar i ω - θHat i)) l Z P P')
    (hgT : ∀ i, AEMeasurable (fun ω ↦ g (TStar i ω)) (P i))
    (hdiff : ∀ᶠ x in 𝓝 θ₀, DifferentiableAt ℝ g x)
    (hcont : ContinuousAt (fderiv ℝ g) θ₀) :
    TendstoInDistribution (fun i ω ↦ r i • (g (TStar i ω) - g (θHat i))) l
      (fun ω' ↦ fderiv ℝ g θ₀ (Z ω')) P P' :=
  hXZ.smul_sub_of_hasStrictFDerivAt hr hθ hgT
    (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (hdiff.mono fun _ hx ↦ hx.hasFDerivAt) hcont)

/-- **Multivariate Gaussian moving-center delta method**: if `θHat n → θ₀`,
`√(n + 1) • (TStar n - θHat n) → Z` with `HasLaw Z (multivariateGaussian 0 S) P'` (`S.PosSemidef`),
`g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ` is measurable, differentiable on a neighborhood of
`θ₀`, `ContinuousAt (fderiv ℝ g) θ₀`, and `fderiv ℝ g θ₀ = D.toEuclideanLin.toContinuousLinearMap`,
then `√(n + 1) • (g (TStar n) - g (θHat n)) → W` with law `multivariateGaussian 0 (D * S * Dᵀ)`. -/
theorem tendstoInDistribution_delta_moving_center
    {ι κ Ω' Ω'' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {θHat : ℕ → EuclideanSpace ℝ ι} {θ₀ : EuclideanSpace ℝ ι}
    {TStar : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {W : Ω'' → EuclideanSpace ℝ κ}
    {S : Matrix ι ι ℝ} {D : Matrix κ ι ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    (hS : S.PosSemidef) (hθ : Tendsto θHat atTop (𝓝 θ₀))
    (hXZ : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n + 1 : ℝ) • (TStar n ω - θHat n))
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hgT : ∀ n, AEMeasurable (fun ω ↦ g (TStar n ω)) (P n))
    (hdiff : ∀ᶠ x in 𝓝 θ₀, DifferentiableAt ℝ g x)
    (hcont : ContinuousAt (fderiv ℝ g) θ₀)
    (hjac : fderiv ℝ g θ₀ = LinearMap.toContinuousLinearMap D.toEuclideanLin)
    (hW : HasLaw W (multivariateGaussian 0 (D * S * Dᵀ)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n + 1 : ℝ) • (g (TStar n ω) - g (θHat n))) atTop
      W P P'' := by
  have hr : Tendsto (fun n : ℕ ↦ √(n + 1 : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hdelta := tendstoInDistribution_smul_sub_moving_center hr hθ hXZ hgT hdiff hcont
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    LinearMap.toContinuousLinearMap D.toEuclideanLin
  have hLZ_map : P'.map (fun ω' ↦ fderiv ℝ g θ₀ (Z ω')) = P''.map W := by
    rw [hjac, hW.map_eq]
    have hcomp : (fun ω' ↦ L (Z ω')) = (fun x ↦ D.toEuclideanLin x + 0) ∘ Z := by
      ext ω'; simp [L]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (by fun_prop : Measurable (fun x ↦ D.toEuclideanLin x + 0)).aemeasurable hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hS D 0, map_zero, add_zero]
  refine ⟨hdelta.forall_aemeasurable, hW.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (P'.map (fun ω' ↦ fderiv ℝ g θ₀ (Z ω'))) :=
    (Measure.isProbabilityMeasure_map_iff hdelta.aemeasurable_limit).mpr inferInstance
  have hlim : (P'.map (fun ω' ↦ fderiv ℝ g θ₀ (Z ω'))).toProbabilityMeasure =
      (P''.map W).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr hLZ_map
  rw [← hlim]
  exact hdelta.tendsto

/-- **Scalar-codomain moving-center Gaussian delta method**: if `θHat n → θ₀`,
`√(n + 1) • (TStar n - θHat n) → Z` with `HasLaw Z (multivariateGaussian 0 S) P'` (`S.PosSemidef`),
`g : EuclideanSpace ℝ ι → ℝ` is differentiable near `θ₀` with `ContinuousAt (fderiv ℝ g) θ₀` and
gradient `fderiv ℝ g θ₀ = innerSL ℝ grad`, then `√(n + 1) * (g (TStar n) - g (θHat n))` converges
in distribution to `gaussianReal 0 ⟨grad.ofLp ⬝ᵥ S.mulVec grad.ofLp, ...⟩`. -/
theorem tendstoInDistribution_delta_moving_center_real
    {ι Ω' Ω'' : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {θHat : ℕ → EuclideanSpace ℝ ι} {θ₀ grad : EuclideanSpace ℝ ι}
    {TStar : (n : ℕ) → Ω n → EuclideanSpace ℝ ι}
    {Z : Ω' → EuclideanSpace ℝ ι} {W : Ω'' → ℝ}
    {S : Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι → ℝ}
    (hS : S.PosSemidef) (hθ : Tendsto θHat atTop (𝓝 θ₀))
    (hXZ : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n + 1 : ℝ) • (TStar n ω - θHat n))
      atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hgT : ∀ n, AEMeasurable (fun ω ↦ g (TStar n ω)) (P n))
    (hdiff : ∀ᶠ x in 𝓝 θ₀, DifferentiableAt ℝ g x)
    (hcont : ContinuousAt (fderiv ℝ g) θ₀)
    (hgrad : fderiv ℝ g θ₀ = innerSL ℝ grad)
    (hW : HasLaw W
      (gaussianReal 0 ⟨grad.ofLp ⬝ᵥ S.mulVec grad.ofLp, hS.dotProduct_mulVec_nonneg grad.ofLp⟩)
      P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n + 1 : ℝ) * (g (TStar n ω) - g (θHat n)))
      atTop W P P'' := by
  have hr : Tendsto (fun n : ℕ ↦ √(n + 1 : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hdelta := tendstoInDistribution_smul_sub_moving_center hr hθ hXZ hgT hdiff hcont
  have hlim_law : P'.map (fun ω' ↦ fderiv ℝ g θ₀ (Z ω')) = P''.map W := by
    rw [hgrad, hW.map_eq]
    have hproj := hasLaw_inner_right_multivariateGaussian hS hZ grad
    rw [inner_zero_left] at hproj
    have hcomm : (fun ω' ↦ innerSL ℝ grad (Z ω')) = fun ω' ↦ ⟪Z ω', grad⟫ := by
      ext ω'; exact real_inner_comm (Z ω') grad
    rw [hcomm, hproj.map_eq]
  refine ⟨hdelta.forall_aemeasurable, hW.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (P'.map (fun ω' ↦ fderiv ℝ g θ₀ (Z ω'))) :=
    (Measure.isProbabilityMeasure_map_iff hdelta.aemeasurable_limit).mpr inferInstance
  have hlim : (P'.map (fun ω' ↦ fderiv ℝ g θ₀ (Z ω'))).toProbabilityMeasure =
      (P''.map W).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr hlim_law
  rw [← hlim]
  exact hdelta.tendsto

/-- **Conditional bootstrap delta method (van der Vaart Theorem 23.5)**: for i.i.d. `L²` random
vectors `X : ℕ → Ω → EuclideanSpace ℝ ι` with mean `μ₀ := ∫ ω', X 0 ω' ∂P` and covariance
`S := TauCeti.covMatrix (P.map (X 0))`, if `g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ` is
measurable, differentiable near `μ₀` with `ContinuousAt (fderiv ℝ g) μ₀` and Jacobian matrix `D`,
then for `P`-almost every `ω`,
`√(n + 1) • (g (TauCeti.finiteMean ℝ y) - g (TauCeti.finiteMean ℝ x_n))` under
`bootstrapSampleLaw (Fin (n + 1)) x_n` converges in distribution to
`multivariateGaussian 0 (D * S * Dᵀ)`. -/
theorem ae_tendstoInDistribution_bootstrap_delta_multivariateGaussian
    {ι κ Ω Ω'' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {W : Ω'' → EuclideanSpace ℝ κ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {D : Matrix κ ι ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P) (hg_meas : Measurable g)
    (hdiff : ∀ᶠ x in 𝓝 (∫ ω', X 0 ω' ∂P), DifferentiableAt ℝ g x)
    (hcont : ContinuousAt (fderiv ℝ g) (∫ ω', X 0 ω' ∂P))
    (hjac : fderiv ℝ g (∫ ω', X 0 ω' ∂P) = LinearMap.toContinuousLinearMap D.toEuclideanLin)
    (hW : HasLaw W (multivariateGaussian 0
      (D * TauCeti.covMatrix (P.map (X 0)) * Dᵀ)) P'') :
    ∀ᵐ ω ∂P, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (n + 1) → EuclideanSpace ℝ ι) ↦
        √(n + 1 : ℝ) •
          (g (TauCeti.finiteMean ℝ y) -
            g (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω))))
      atTop W
      (fun n ↦ bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)) P'' := by
  let S := TauCeti.covMatrix (P.map (X 0))
  have hpair : Pairwise ((· ⟂ᵢ[P] ·) on X) := fun i j hij ↦ hindep.indepFun hij
  have hclt := ae_tendstoInDistribution_bootstrap_finiteMean_multivariateGaussian
    (P' := multivariateGaussian 0 S) (Z := id) hindep hident hLp
    (HasLaw.id (μ := multivariateGaussian 0 S))
  filter_upwards [ae_tendsto_finiteMean (hLp.integrable one_le_two) hpair hident, hclt] with
    ω hω_mean hω_clt
  refine tendstoInDistribution_delta_moving_center (posSemidef_covMatrix_map hLp) hω_mean hω_clt
    (HasLaw.id (μ := multivariateGaussian 0 S)) (fun n ↦ ?_) hdiff hcont hjac hW
  have hcont_emp : Continuous (TauCeti.finiteMean ℝ : (Fin (n + 1) → EuclideanSpace ℝ ι) → _) := by
    rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → EuclideanSpace ℝ ι) → _) =
        fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (n + 1), z i from
      funext fun z ↦ by rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin]]
    fun_prop
  exact (hg_meas.comp hcont_emp.measurable).aemeasurable

end ProductWeakConvergenceAndMovingDelta

/-! ### 2. Bootstrap Percentile Confidence Interval Consistency and Sharpness Witnesses -/

section BootstrapPercentileCI

/-- Automatic `AEMeasurable` regularity of a nonparametric bootstrap quantile endpoint
`ω ↦ genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun i ↦ X i.1 ω)).map T)) u` at any
interior level `u ∈ (0, 1)` for a measurable real statistic `T : (Fin (n + 1) → α) → ℝ`. -/
theorem aemeasurable_genInvCdf_cdf_bootstrapSampleLaw_map {n : ℕ} {Ω α : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace α]
    {X : ℕ → Ω → α} (hX : ∀ i : Fin (n + 1), AEMeasurable (X i.val) P)
    {T : (Fin (n + 1) → α) → ℝ} (hT : Measurable T) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    AEMeasurable
      (fun ω ↦ genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1))
        (fun i : Fin (n + 1) ↦ X i.val ω)).map T)) u) P := by
  have hmeas_q : Measurable (fun x : Fin (n + 1) → α ↦
      genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) x).map T)) u) := by
    refine measurable_of_Iic fun r ↦ ?_
    have hpre : (fun x : Fin (n + 1) → α ↦
        genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) x).map T)) u) ⁻¹' Set.Iic r =
        {x | u ≤ cdf ((bootstrapSampleLaw (Fin (n + 1)) x).map T) r} := by
      ext x
      exact (isCdf_cdf _).genInvCdf_le_iff hu0 hu1
    rw [hpre]
    have hcdf_eq (x : Fin (n + 1) → α) :
        cdf ((bootstrapSampleLaw (Fin (n + 1)) x).map T) r =
          (((n + 1 : ℕ) : ℝ) ^ (n + 1))⁻¹ *
            ∑ k : Fin (n + 1) → Fin (n + 1),
              Set.indicator (Set.Iic r) (fun _ ↦ (1 : ℝ)) (T (fun i ↦ x (k i))) := by
      have : IsProbabilityMeasure ((bootstrapSampleLaw (Fin (n + 1)) x).map T) :=
        (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
      rw [cdf_eq_real, Measure.real, Measure.map_apply hT measurableSet_Iic, ← Measure.real,
        ← integral_indicator_one (measurableSet_Iic.preimage hT)]
      have hsm : StronglyMeasurable
          (fun y : Fin (n + 1) → α ↦ Set.indicator (T ⁻¹' Set.Iic r) (fun _ ↦ (1 : ℝ)) y) :=
        stronglyMeasurable_const.indicator (measurableSet_Iic.preimage hT)
      have hint := integral_bootstrapSampleLaw hsm x
      change (∫ y, Set.indicator (T ⁻¹' Set.Iic r) (fun _ ↦ (1 : ℝ)) y
        ∂bootstrapSampleLaw (Fin (n + 1)) x) = _
      rw [hint]
      simp only [Fintype.card_fin, smul_eq_mul]
      rfl
    simp_rw [hcdf_eq]
    have hmeas_sum : Measurable (fun x : Fin (n + 1) → α ↦
        (((n + 1 : ℕ) : ℝ) ^ (n + 1))⁻¹ *
          ∑ k : Fin (n + 1) → Fin (n + 1),
            Set.indicator (Set.Iic r) (fun _ ↦ (1 : ℝ)) (T (fun i ↦ x (k i)))) := by
      refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_) _
      have hk : Measurable (fun x : Fin (n + 1) → α ↦ fun i : Fin (n + 1) ↦ x (k i)) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (k i)
      exact (measurable_const.indicator measurableSet_Iic).comp (hT.comp hk)
    exact measurableSet_le measurable_const hmeas_sum
  exact hmeas_q.comp_aemeasurable (AEMeasurable.of_eval hX)

private lemma genInvCdf_cdf_gaussianReal_zero {σSq : ℝ} (hσ : 0 < σSq) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    genInvCdf (cdf (gaussianReal 0 ⟨σSq, hσ.le⟩)) u = √σSq * stdNormalQuantile u := by
  rw [genInvCdf_cdf, TauCeti.Probability.quantile_gaussianReal_eq_add_mul 0 ⟨σSq, hσ.le⟩
    ⟨hu0, hu1⟩, zero_add, stdNormalQuantile_eq_quantile]
  rfl

/-- **Asymmetric bootstrap percentile confidence interval consistency
(Shao & Tu Theorem 4.1(iii))**:
under positive asymptotic variance `0 < σSq`, if `√(n + 1) * (θHat n - θ₀)` converges in
distribution to `gaussianReal 0 ⟨σSq, hσ.le⟩`, and for `P`-almost every `ω`, the conditional
bootstrap distribution of `√(n + 1) * (TStar n - θHat n ω)` under `PStar n ω` converges to the same
Gaussian limit, then for any `0 < u₁ < u₂ < 1`, the coverage probability of the percentile interval
`[genInvCdf (cdf ((PStar n ω).map (TStar n))) u₁, genInvCdf (cdf ((PStar n ω).map (TStar n))) u₂]`
converges to `u₂ - u₁`. -/
theorem tendsto_coverage_bootstrap_percentile_Icc_asymmetric
    {Ω Ω' : Type*} {Ω_b : ℕ → Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [∀ n, MeasurableSpace (Ω_b n)] {PStar : (n : ℕ) → Ω → Measure (Ω_b n)}
    [∀ n ω, IsProbabilityMeasure (PStar n ω)]
    {θHat : ℕ → Ω → ℝ} {θ₀ σSq : ℝ} {TStar : (n : ℕ) → Ω_b n → ℝ} {Z : Ω' → ℝ}
    (hσ : 0 < σSq)
    (hθ_clt : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n + 1 : ℝ) * (θHat n ω - θ₀)) atTop Z
      (fun _ ↦ P) P')
    (hZ : HasLaw Z (gaussianReal 0 ⟨σSq, hσ.le⟩) P')
    (hT_meas : ∀ n ω, AEMeasurable (TStar n) (PStar n ω))
    (hboot : ∀ᵐ ω ∂P, TendstoInDistribution
      (fun (n : ℕ) b ↦ √(n + 1 : ℝ) * (TStar n b - θHat n ω))
      atTop Z (fun n ↦ PStar n ω) P')
    {u₁ u₂ : ℝ} (hu₁0 : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂1 : u₂ < 1)
    (hL_meas : ∀ n, AEMeasurable
      (fun ω ↦ genInvCdf (cdf ((PStar n ω).map (TStar n))) u₁) P)
    (hU_meas : ∀ n, AEMeasurable
      (fun ω ↦ genInvCdf (cdf ((PStar n ω).map (TStar n))) u₂) P) :
    Tendsto (fun n ↦ P.real {ω | θ₀ ∈ Set.Icc
      (genInvCdf (cdf ((PStar n ω).map (TStar n))) u₁)
      (genInvCdf (cdf ((PStar n ω).map (TStar n))) u₂)}) atTop (𝓝 (u₂ - u₁)) := by
  let v : ℝ≥0 := ⟨σSq, hσ.le⟩
  have hv : v ≠ 0 := by intro h; exact hσ.ne' (congrArg NNReal.toReal h)
  have hnull : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hG_cdf : IsCdf (cdf (gaussianReal 0 v)) := isCdf_cdf (gaussianReal 0 v)
  have hG_cont : Continuous (cdf (gaussianReal 0 v)) := Measure.continuous_cdf_of_noAtoms _
  have hG_strict : StrictMono (cdf (gaussianReal 0 v)) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 hv
  let q₁_lim : ℝ := √σSq * stdNormalQuantile u₁
  let q₂_lim : ℝ := √σSq * stdNormalQuantile u₂
  let q₁ (n : ℕ) (ω : Ω) : ℝ :=
    genInvCdf (cdf ((PStar n ω).map fun b ↦ √(n + 1 : ℝ) * (TStar n b - θHat n ω))) u₁
  let q₂ (n : ℕ) (ω : Ω) : ℝ :=
    genInvCdf (cdf ((PStar n ω).map fun b ↦ √(n + 1 : ℝ) * (TStar n b - θHat n ω))) u₂
  have hq₁_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ q₁ n ω) atTop (𝓝 q₁_lim) := by
    filter_upwards [hboot] with ω hω
    have hK : Tendsto (fun n ↦ kolmogorovCdfDist
        (cdf ((PStar n ω).map fun b ↦ √(n + 1 : ℝ) * (TStar n b - θHat n ω)))
        (cdf (gaussianReal 0 v))) atTop (𝓝 0) := by
      have : NullSingletonClass (P'.map Z) := hZ.map_eq.symm ▸ hnull
      have hiff := (tendstoInDistribution_iff_tendsto_kolmogorovCdfDist
        (fun n ↦ ((hT_meas n ω).sub_const (θHat n ω)).const_mul _) hZ.aemeasurable).mp hω
      simpa only [hZ.map_eq] using hiff
    have hq := hG_cdf.tendsto_genInvCdf_of_tendsto_kolmogorovCdfDist hG_cont hG_strict
      (fun n ↦ isCdf_cdf _) hK hu₁0 (hu₁₂.trans hu₂1)
    rwa [genInvCdf_cdf_gaussianReal_zero hσ hu₁0 (hu₁₂.trans hu₂1)] at hq
  have hq₂_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ q₂ n ω) atTop (𝓝 q₂_lim) := by
    filter_upwards [hboot] with ω hω
    have hK : Tendsto (fun n ↦ kolmogorovCdfDist
        (cdf ((PStar n ω).map fun b ↦ √(n + 1 : ℝ) * (TStar n b - θHat n ω)))
        (cdf (gaussianReal 0 v))) atTop (𝓝 0) := by
      have : NullSingletonClass (P'.map Z) := hZ.map_eq.symm ▸ hnull
      have hiff := (tendstoInDistribution_iff_tendsto_kolmogorovCdfDist
        (fun n ↦ ((hT_meas n ω).sub_const (θHat n ω)).const_mul _) hZ.aemeasurable).mp hω
      simpa only [hZ.map_eq] using hiff
    have hq := hG_cdf.tendsto_genInvCdf_of_tendsto_kolmogorovCdfDist hG_cont hG_strict
      (fun n ↦ isCdf_cdf _) hK (hu₁0.trans hu₁₂) hu₂1
    rwa [genInvCdf_cdf_gaussianReal_zero hσ (hu₁0.trans hu₁₂) hu₂1] at hq
  have hscale (n : ℕ) (ω : Ω) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
      genInvCdf (cdf ((PStar n ω).map (TStar n))) u = θHat n ω + (√(n + 1 : ℝ))⁻¹ *
        genInvCdf (cdf ((PStar n ω).map fun b ↦ √(n + 1 : ℝ) * (TStar n b - θHat n ω))) u := by
    have hpos : (0 : ℝ) < √(n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [funext (cdf_map_comp_mul_sub (hT_meas n ω) (θHat n ω) hpos),
      (isCdf_cdf _).genInvCdf_comp_mul_sub (θHat n ω) hpos hu0 hu1]
  have hθ_aem (n : ℕ) : AEMeasurable (θHat n) P := by
    have hsc := hθ_clt.forall_aemeasurable n
    have hpos : (0 : ℝ) < √(n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have heq : θHat n = fun ω ↦ (√(n + 1 : ℝ))⁻¹ * (√(n + 1 : ℝ) * (θHat n ω - θ₀)) + θ₀ := by
      ext ω; field_simp [hpos.ne']; ring
    rw [heq]
    exact (hsc.const_mul _).add_const _
  have hq₁_aem (n : ℕ) : AEMeasurable (q₁ n) P := by
    have hpos : (0 : ℝ) < √(n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have heq : q₁ n = fun ω ↦
        √(n + 1 : ℝ) * (genInvCdf (cdf ((PStar n ω).map (TStar n))) u₁ - θHat n ω) := by
      ext ω
      rw [hscale n ω hu₁0 (hu₁₂.trans hu₂1)]
      field_simp [hpos.ne']; ring
    rw [heq]
    exact ((hL_meas n).sub (hθ_aem n)).const_mul _
  have hq₂_aem (n : ℕ) : AEMeasurable (q₂ n) P := by
    have hpos : (0 : ℝ) < √(n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have heq : q₂ n = fun ω ↦
        √(n + 1 : ℝ) * (genInvCdf (cdf ((PStar n ω).map (TStar n))) u₂ - θHat n ω) := by
      ext ω
      rw [hscale n ω (hu₁0.trans hu₁₂) hu₂1]
      field_simp [hpos.ne']; ring
    rw [heq]
    exact ((hU_meas n).sub (hθ_aem n)).const_mul _
  have hq₁_prob : TendstoInMeasure P q₁ atTop (fun _ ↦ q₁_lim) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hq₁_aem n).aestronglyMeasurable) hq₁_ae
  have hq₂_prob : TendstoInMeasure P q₂ atTop (fun _ ↦ q₂_lim) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hq₂_aem n).aestronglyMeasurable) hq₂_ae
  have hcov_iff (n : ℕ) (ω : Ω) :
      θ₀ ∈ Set.Icc (genInvCdf (cdf ((PStar n ω).map (TStar n))) u₁)
          (genInvCdf (cdf ((PStar n ω).map (TStar n))) u₂) ↔
        -q₂ n ω ≤ √(n + 1 : ℝ) * (θHat n ω - θ₀) ∧
          √(n + 1 : ℝ) * (θHat n ω - θ₀) ≤ -q₁ n ω := by
    have hpos : (0 : ℝ) < √(n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [Set.mem_Icc, hscale n ω hu₁0 (hu₁₂.trans hu₂1), hscale n ω (hu₁0.trans hu₁₂) hu₂1]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · have h2' : (√(n + 1 : ℝ))⁻¹ * (-q₂ n ω) ≤ θHat n ω - θ₀ := by linarith
        have := mul_le_mul_of_nonneg_left h2' hpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
      · have h1' : θHat n ω - θ₀ ≤ (√(n + 1 : ℝ))⁻¹ * (-q₁ n ω) := by linarith
        have := mul_le_mul_of_nonneg_left h1' hpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
    · rintro ⟨h2, h1⟩
      constructor
      · have h1' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h1'
        linarith
      · have h2' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h2'
        linarith
  have hcdf_neg_q₁ : cdf (gaussianReal 0 v) (-q₁_lim) = 1 - u₁ := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv, sub_zero]
    have hdiv : -q₁_lim / √(v : ℝ) = -stdNormalQuantile u₁ := by
      change -(√σSq * stdNormalQuantile u₁) / √σSq = -stdNormalQuantile u₁
      field_simp [(Real.sqrt_pos.mpr hσ).ne']
    rw [hdiv, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      cdf_gaussianReal_stdNormalQuantile hu₁0 (hu₁₂.trans hu₂1)]
  have hcdf_neg_q₂ : cdf (gaussianReal 0 v) (-q₂_lim) = 1 - u₂ := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv, sub_zero]
    have hdiv : -q₂_lim / √(v : ℝ) = -stdNormalQuantile u₂ := by
      change -(√σSq * stdNormalQuantile u₂) / √σSq = -stdNormalQuantile u₂
      field_simp [(Real.sqrt_pos.mpr hσ).ne']
    rw [hdiv, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      cdf_gaussianReal_stdNormalQuantile (hu₁0.trans hu₁₂) hu₂1]
  have hq_lt : -q₂_lim < -q₁_lim := by
    have hst := strictMonoOn_stdNormalQuantile ⟨hu₁0, hu₁₂.trans hu₂1⟩
      ⟨hu₁0.trans hu₁₂, hu₂1⟩ hu₁₂
    have := mul_lt_mul_of_pos_left hst (Real.sqrt_pos.mpr hσ)
    linarith
  have hS_cdf (x : ℝ) :
      Tendsto (fun (n : ℕ) ↦ P.real {ω | √(n + 1 : ℝ) * (θHat n ω - θ₀) ≤ x})
        atTop (𝓝 (cdf (gaussianReal 0 v) x)) := by
    have : NullSingletonClass (P'.map Z) := hZ.map_eq.symm ▸ hnull
    have h1 := (tendstoInDistribution_iff_tendsto_cdf hθ_clt.forall_aemeasurable
      hZ.aemeasurable).mp hθ_clt x
    simp only [Measure.cdf_map P _ (hθ_clt.forall_aemeasurable _), hZ.map_eq] at h1
    exact h1
  have hS_Ioc (a b : ℝ) (hab : a ≤ b) :
      Tendsto (fun (n : ℕ) ↦ P.real {ω | a < √(n + 1 : ℝ) * (θHat n ω - θ₀) ∧
        √(n + 1 : ℝ) * (θHat n ω - θ₀) ≤ b})
        atTop (𝓝 (cdf (gaussianReal 0 v) b - cdf (gaussianReal 0 v) a)) := by
    have heq (n : ℕ) :
        P.real {ω | a < √(n + 1 : ℝ) * (θHat n ω - θ₀) ∧
            √(n + 1 : ℝ) * (θHat n ω - θ₀) ≤ b} =
          P.real {ω | √(n + 1 : ℝ) * (θHat n ω - θ₀) ≤ b} -
            P.real {ω | √(n + 1 : ℝ) * (θHat n ω - θ₀) ≤ a} := by
      have hm := hθ_clt.forall_aemeasurable n
      have h1 : P.real {ω | a < √(n + 1 : ℝ) * (θHat n ω - θ₀) ∧
          √(n + 1 : ℝ) * (θHat n ω - θ₀) ≤ b} =
          (P.map (fun ω ↦ √(n + 1 : ℝ) * (θHat n ω - θ₀))).real (Set.Ioc a b) := by
        rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hm measurableSet_Ioc]
        rfl
      have : IsProbabilityMeasure (P.map (fun ω ↦ √(n + 1 : ℝ) * (θHat n ω - θ₀))) :=
        (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
      rw [h1, Measure.measureReal_Ioc_eq_cdf_sub _ hab, Measure.cdf_map P _ hm b,
        Measure.cdf_map P _ hm a]; rfl
    simp_rw [heq]
    exact (hS_cdf b).sub (hS_cdf a)
  rw [Metric.tendsto_nhds]; intro ε hε
  have hcont_at₁ := hG_cont.continuousAt (x := -q₁_lim)
  have hcont_at₂ := hG_cont.continuousAt (x := -q₂_lim)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_at₁ (ε / 8) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont_at₂ (ε / 8) (by positivity)
  let δ : ℝ := min (min δ₁ δ₂) ((-q₁_lim - -q₂_lim) / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by linarith)
  have hq₁_ev : ∀ᶠ n in atTop, P.real {ω | δ / 2 ≤ |q₁ n ω - q₁_lim|} < ε / 8 := by
    have h1 := (tendstoInMeasure_iff_norm.mp hq₁_prob (δ / 2) (half_pos hδ_pos))
    have h2 : Tendsto (fun n ↦ P.real {ω | δ / 2 ≤ |q₁ n ω - q₁_lim|}) atTop (𝓝 0) := by
      have hto : Tendsto ENNReal.toReal (𝓝 (0 : ℝ≥0∞)) (𝓝 0) :=
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto
      simpa only [Measure.real, Real.norm_eq_abs, ENNReal.toReal_zero, Function.comp_def] using
        hto.comp h1
    exact h2.eventually (gt_mem_nhds (by positivity))
  have hq₂_ev : ∀ᶠ n in atTop, P.real {ω | δ / 2 ≤ |q₂ n ω - q₂_lim|} < ε / 8 := by
    have h1 := (tendstoInMeasure_iff_norm.mp hq₂_prob (δ / 2) (half_pos hδ_pos))
    have h2 : Tendsto (fun n ↦ P.real {ω | δ / 2 ≤ |q₂ n ω - q₂_lim|}) atTop (𝓝 0) := by
      have hto : Tendsto ENNReal.toReal (𝓝 (0 : ℝ≥0∞)) (𝓝 0) :=
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto
      simpa only [Measure.real, Real.norm_eq_abs, ENNReal.toReal_zero, Function.comp_def] using
        hto.comp h1
    exact h2.eventually (gt_mem_nhds (by positivity))
  have hinner_le : -q₂_lim + δ / 2 ≤ -q₁_lim - δ / 2 := by
    have hle : δ ≤ (-q₁_lim - -q₂_lim) / 4 := min_le_right _ _
    linarith
  have houter_le : -q₂_lim - δ / 2 ≤ -q₁_lim + δ / 2 := by linarith
  have hIoc_in_ev := (hS_Ioc (-q₂_lim + δ / 2) (-q₁_lim - δ / 2) hinner_le).eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
  have hIoc_out_ev := (hS_Ioc (-q₂_lim - δ / 2) (-q₁_lim + δ / 2) houter_le).eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
  filter_upwards [hq₁_ev, hq₂_ev, hIoc_in_ev, hIoc_out_ev] with n h1 h2 hin hout
  let E_cov : Set Ω := {ω | θ₀ ∈ Set.Icc
    (genInvCdf (cdf ((PStar n ω).map (TStar n))) u₁)
    (genInvCdf (cdf ((PStar n ω).map (TStar n))) u₂)}
  let B_bad : Set Ω := {ω | δ / 2 ≤ |q₁ n ω - q₁_lim|} ∪ {ω | δ / 2 ≤ |q₂ n ω - q₂_lim|}
  let S_in : Set Ω := {ω | -q₂_lim + δ / 2 < √(n + 1 : ℝ) * (θHat n ω - θ₀) ∧
    √(n + 1 : ℝ) * (θHat n ω - θ₀) ≤ -q₁_lim - δ / 2}
  let S_out : Set Ω := {ω | -q₂_lim - δ / 2 < √(n + 1 : ℝ) * (θHat n ω - θ₀) ∧
    √(n + 1 : ℝ) * (θHat n ω - θ₀) ≤ -q₁_lim + δ / 2}
  have hbad_lt : P.real B_bad < ε / 4 := by
    exact (measureReal_union_le _ _).trans_lt (by linarith)
  have hsub_upper : E_cov ⊆ S_out ∪ B_bad := fun ω hω ↦ by
    by_cases hbad : ω ∈ B_bad
    · exact Or.inr hbad
    · refine Or.inl ?_
      simp only [B_bad, mem_union, mem_ofPred_eq, not_or, not_le] at hbad
      have hiff := (hcov_iff n ω).mp hω
      have hq1_b := abs_lt.mp hbad.1
      have hq2_b := abs_lt.mp hbad.2
      exact ⟨by linarith, by linarith⟩
  have hsub_lower : S_in ⊆ E_cov ∪ B_bad := fun ω hω ↦ by
    by_cases hbad : ω ∈ B_bad
    · exact Or.inr hbad
    · refine Or.inl ?_
      simp only [B_bad, mem_union, mem_ofPred_eq, not_or, not_le] at hbad
      have hq1_b := abs_lt.mp hbad.1
      have hq2_b := abs_lt.mp hbad.2
      exact (hcov_iff n ω).mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hupper : P.real E_cov ≤ P.real S_out + P.real B_bad :=
    (measureReal_mono hsub_upper).trans (measureReal_union_le _ _)
  have hlower : P.real S_in ≤ P.real E_cov + P.real B_bad :=
    (measureReal_mono hsub_lower).trans (measureReal_union_le _ _)
  have hd1_plus : |cdf (gaussianReal 0 v) (-q₁_lim + δ / 2) - (1 - u₁)| < ε / 8 := by
    rw [← hcdf_neg_q₁, ← Real.dist_eq]
    refine hδ₁ ?_
    rw [Real.dist_eq]; simp only [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
    have : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hd1_minus : |cdf (gaussianReal 0 v) (-q₁_lim - δ / 2) - (1 - u₁)| < ε / 8 := by
    rw [← hcdf_neg_q₁, ← Real.dist_eq]
    refine hδ₁ ?_
    rw [Real.dist_eq]; simp only [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
    have : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hd2_plus : |cdf (gaussianReal 0 v) (-q₂_lim + δ / 2) - (1 - u₂)| < ε / 8 := by
    rw [← hcdf_neg_q₂, ← Real.dist_eq]
    refine hδ₂ ?_
    rw [Real.dist_eq]; simp only [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
    have : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hd2_minus : |cdf (gaussianReal 0 v) (-q₂_lim - δ / 2) - (1 - u₂)| < ε / 8 := by
    rw [← hcdf_neg_q₂, ← Real.dist_eq]
    refine hδ₂ ?_
    rw [Real.dist_eq]; simp only [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
    have : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  rw [Real.dist_eq] at hin hout
  rw [Real.dist_eq, abs_lt]
  have h1p := abs_lt.mp hd1_plus
  have h1m := abs_lt.mp hd1_minus
  have h2p := abs_lt.mp hd2_plus
  have h2m := abs_lt.mp hd2_minus
  have hin' := abs_lt.mp hin
  have hout' := abs_lt.mp hout
  exact ⟨by linarith, by linarith⟩

/-- **Equal-tailed bootstrap percentile confidence interval consistency
(Shao & Tu Theorem 4.1(iii))**:
under positive asymptotic variance `0 < σSq`, asymptotic normality of `√(n + 1) * (θHat n - θ₀)`,
and `P`-almost sure conditional bootstrap consistency to `gaussianReal 0 ⟨σSq, hσ.le⟩`, for every
`α ∈ Set.Ioo 0 1`, the coverage probability of `[L_n(α/2), U_n(1 - α/2)]` converges to `1 - α`. -/
theorem tendsto_coverage_bootstrap_percentile_Icc
    {Ω Ω' : Type*} {Ω_b : ℕ → Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [∀ n, MeasurableSpace (Ω_b n)] {PStar : (n : ℕ) → Ω → Measure (Ω_b n)}
    [∀ n ω, IsProbabilityMeasure (PStar n ω)]
    {θHat : ℕ → Ω → ℝ} {θ₀ σSq : ℝ} {TStar : (n : ℕ) → Ω_b n → ℝ} {Z : Ω' → ℝ}
    (hσ : 0 < σSq)
    (hθ_clt : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n + 1 : ℝ) * (θHat n ω - θ₀)) atTop Z
      (fun _ ↦ P) P')
    (hZ : HasLaw Z (gaussianReal 0 ⟨σSq, hσ.le⟩) P')
    (hT_meas : ∀ n ω, AEMeasurable (TStar n) (PStar n ω))
    (hboot : ∀ᵐ ω ∂P, TendstoInDistribution
      (fun (n : ℕ) b ↦ √(n + 1 : ℝ) * (TStar n b - θHat n ω))
      atTop Z (fun n ↦ PStar n ω) P')
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hL_meas : ∀ n, AEMeasurable
      (fun ω ↦ genInvCdf (cdf ((PStar n ω).map (TStar n))) (α / 2)) P)
    (hU_meas : ∀ n, AEMeasurable
      (fun ω ↦ genInvCdf (cdf ((PStar n ω).map (TStar n))) (1 - α / 2)) P) :
    Tendsto (fun n ↦ P.real {ω | θ₀ ∈ Set.Icc
      (genInvCdf (cdf ((PStar n ω).map (TStar n))) (α / 2))
      (genInvCdf (cdf ((PStar n ω).map (TStar n))) (1 - α / 2))}) atTop (𝓝 (1 - α)) := by
  have hu₁0 : 0 < α / 2 := half_pos hα.1
  have hu₁₂ : α / 2 < 1 - α / 2 := by linarith [hα.2]
  have hu₂1 : 1 - α / 2 < 1 := by linarith [hα.1]
  have hres := tendsto_coverage_bootstrap_percentile_Icc_asymmetric hσ hθ_clt hZ hT_meas hboot
    hu₁0 hu₁₂ hu₂1 hL_meas hU_meas
  have heq : (1 - α / 2) - α / 2 = 1 - α := by ring
  rwa [heq] at hres

/-- **Zero-variance Dirac sharpness counterexample**: when `σSq = 0` (`X_i ≡ 0` under `Measure.dirac
0`), both `√(n + 1) * (θHat n - 0)` and the conditional bootstrap distribution converge trivially
to `gaussianReal 0 0 = Measure.dirac 0`, yet for every `α ∈ (0, 1)` and every `n`, the nominal
`1 - α` percentile interval collapses to `[0, 0]` and covers `0` with probability `1`. -/
theorem coverage_bootstrap_percentile_dirac_zero_eq_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) :
    (Measure.dirac (0 : ℝ)).real {ω | (0 : ℝ) ∈ Set.Icc
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun _ : Fin (n + 1) ↦ ω)).map
        (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ))) (α / 2))
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun _ : Fin (n + 1) ↦ ω)).map
        (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ))) (1 - α / 2))} = 1 := by
  have hmap_dirac : (bootstrapSampleLaw (Fin (n + 1)) (fun _ : Fin (n + 1) ↦ (0 : ℝ))).map
      (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) = Measure.dirac 0 := by
    have hboot_dirac :
        bootstrapSampleLaw (Fin (n + 1)) (fun _ : Fin (n + 1) ↦ (0 : ℝ)) =
          Measure.dirac (fun _ : Fin (n + 1) ↦ (0 : ℝ)) := by
      rw [bootstrapSampleLaw_eq_pi]
      have hemp : (TauCeti.Probability.empiricalMeasureOfFintype
          (fun _ : Fin (n + 1) ↦ (0 : ℝ)) : Measure ℝ) = Measure.dirac 0 := by
        rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
            (ENNReal.natCast_ne_top _), one_smul]
      have hpi_dirac : Measure.pi (fun _ : Fin (n + 1) ↦ Measure.dirac (0 : ℝ)) =
          Measure.dirac (fun _ : Fin (n + 1) ↦ (0 : ℝ)) := by
        refine Measure.pi_eq fun s hs ↦ ?_
        rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
        by_cases hmem : (fun _ : Fin (n + 1) ↦ (0 : ℝ)) ∈ Set.univ.pi s
        · have h0 : ∀ i : Fin (n + 1), (0 : ℝ) ∈ s i := fun i ↦ hmem i (Set.mem_univ i)
          simp [Finset.prod_eq_one, h0]
        · have hne : ∃ i : Fin (n + 1), (0 : ℝ) ∉ s i := by simpa [Set.mem_univ_pi] using hmem
          obtain ⟨i, hi⟩ := hne
          rw [Set.indicator_of_notMem hmem, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
      simp_rw [hemp, hpi_dirac]
    have hcont : Continuous (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) := by
      rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) =
          fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), z i from
        funext fun z ↦ by
          rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j)
    have hzero : TauCeti.finiteMean ℝ (fun _ : Fin (n + 1) ↦ (0 : ℝ)) = 0 := by
      rw [TauCeti.finiteMean_eq_inv_smul_sum, Finset.sum_const_zero, smul_zero]
    rw [hboot_dirac, Measure.map_dirac' hcont.measurable, hzero]
  have hq (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
      genInvCdf (cdf (Measure.dirac (0 : ℝ))) u = 0 := by
    refine eq_of_forall_ge_iff fun x ↦ ?_
    rw [(isCdf_cdf _).genInvCdf_le_iff hu0 hu1, ← gaussianReal_zero_var (0 : ℝ),
      TauCeti.Probability.cdf_gaussianReal_zero]
    by_cases hx : 0 ≤ x
    · simp [hx, hu1.le]
    · simp [hx, not_le.mpr hu0]
  have hmem : (0 : ℝ) ∈ {ω | (0 : ℝ) ∈ Set.Icc
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun _ : Fin (n + 1) ↦ ω)).map
        (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ))) (α / 2))
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun _ : Fin (n + 1) ↦ ω)).map
        (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ))) (1 - α / 2))} := by
    simp only [mem_ofPred_eq, hmap_dirac, hq (α / 2) (half_pos hα.1) (by linarith [hα.2]),
      hq (1 - α / 2) (by linarith [hα.2]) (by linarith [hα.1]), Set.mem_Icc, le_rfl, and_self]
  have h_eq : Measure.dirac (0 : ℝ) {ω | (0 : ℝ) ∈ Set.Icc
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun _ : Fin (n + 1) ↦ ω)).map
        (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ))) (α / 2))
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun _ : Fin (n + 1) ↦ ω)).map
        (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ))) (1 - α / 2))} = 1 := by
    refine le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) ?_
    have hdir0 : Measure.dirac (0 : ℝ) {0} = 1 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
      simp
    exact hdir0 ▸ measure_mono (Set.singleton_subset_iff.mpr hmem)
  rw [Measure.real, h_eq, ENNReal.toReal_one]

/-- **Failure of percentile coverage consistency at `σSq = 0`**: for every `α ∈ (0, 1)`, the
constant unit coverage of the degenerate Dirac bootstrap percentile interval does not converge to
`1 - α`. -/
theorem not_tendsto_coverage_bootstrap_percentile_dirac_zero {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ Tendsto (fun n ↦ (Measure.dirac (0 : ℝ)).real {ω | (0 : ℝ) ∈ Set.Icc
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun _ : Fin (n + 1) ↦ ω)).map
        (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ))) (α / 2))
      (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1)) (fun _ : Fin (n + 1) ↦ ω)).map
        (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ))) (1 - α / 2))}) atTop (𝓝 (1 - α)) := by
  simp_rw [coverage_bootstrap_percentile_dirac_zero_eq_one hα]
  intro h
  have h1 : (1 : ℝ) = 1 - α := tendsto_nhds_unique tendsto_const_nhds h
  linarith [hα.1]

/-- **Non-degenerate active witness**: on the i.i.d. standard normal sequence space
`Ω = ℕ → ℝ` with product law `P = Measure.infinitePi (fun _ ↦ gaussianReal 0 1)`, the empirical
sample mean `TauCeti.finiteMean ℝ` simultaneously satisfies the univariate CLT, the `P`-a.s.
bootstrap CLT, and exact asymptotic `1 - α` percentile confidence interval coverage for every
`α ∈ (0, 1)`. -/
theorem exists_bootstrap_clt_delta_and_percentile_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧
      (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      MemLp (X 0) 2 P ∧
      Var[X 0; P] = 1 ∧
      (∀ᵐ ω ∂P, TendstoInDistribution
        (fun (n : ℕ) (y : Fin (n + 1) → ℝ) ↦ √(n + 1 : ℝ) *
          (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω)))
        atTop (id : ℝ → ℝ)
        (fun n ↦ bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω))
        (gaussianReal 0 1)) ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦ P.real {ω | (0 : ℝ) ∈ Set.Icc
          (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1))
            (fun i : Fin (n + 1) ↦ X i.val ω)).map (TauCeti.finiteMean ℝ))) (α / 2))
          (genInvCdf (cdf ((bootstrapSampleLaw (Fin (n + 1))
            (fun i : Fin (n + 1) ↦ X i.val ω)).map (TauCeti.finiteMean ℝ))) (1 - α / 2))})
          atTop (𝓝 (1 - α))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun X P := TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    Measure.identDistrib_eval_infinitePi (gaussianReal 0 1) i 0
  have hmap0 : P.map (X 0) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ gaussianReal 0 1) 0
  have hLp : MemLp (X 0) 2 P :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).comp_measurePreserving
      (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ gaussianReal 0 1) 0)
  have hvar : Var[X 0; P] = 1 := by
    rw [← variance_id_map (measurable_pi_apply 0).aemeasurable, hmap0, variance_id_gaussianReal]
    norm_num
  have hmean0 : ∫ ω, X 0 ω ∂P = 0 := by
    have hmap : ∫ ω, X 0 ω ∂P = ∫ x, id x ∂(P.map (X 0)) :=
      (integral_map (φ := X 0) (f := id) (measurable_pi_apply 0).aemeasurable
        aestronglyMeasurable_id).symm
    rw [hmap, hmap0]
    exact integral_id_gaussianReal
  have hboot : ∀ᵐ ω ∂P, TendstoInDistribution
      (fun (n : ℕ) (y : Fin (n + 1) → ℝ) ↦ √(n + 1 : ℝ) *
        (TauCeti.finiteMean ℝ y - TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω)))
      atTop (id : ℝ → ℝ)
      (fun n ↦ bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω))
      (gaussianReal 0 1) := by
    have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨Var[X 0; P], variance_nonneg _ _⟩)
        (gaussianReal 0 1) := by
      have hv : (⟨Var[X 0; P], variance_nonneg (X 0) P⟩ : ℝ≥0) = 1 := by
        ext; exact hvar
      rw [hv]; exact HasLaw.id
    exact ae_tendstoInDistribution_bootstrap_finiteMean_gaussianReal hindep hident hLp hZ
  have hclt : TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n + 1 : ℝ) * (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω) - 0))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
    have hv : Var[X 0; P].toNNReal = 1 := by rw [hvar]; norm_num
    have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[X 0; P].toNNReal) (gaussianReal 0 1) := by
      rw [hv]; exact HasLaw.id
    have h0 := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
      hY hLp hindep hident
    have h1 : TendstoInDistribution
        (fun (n : ℕ) ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ *
          (∑ k ∈ Finset.range (n + 1), X k ω - ((n + 1 : ℕ) : ℝ) * P[X 0]))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
      ⟨fun n ↦ h0.forall_aemeasurable (n + 1), h0.aemeasurable_limit,
        h0.tendsto.comp (tendsto_add_atTop_nat 1)⟩
    have heq : (fun (n : ℕ) ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ *
          (∑ k ∈ Finset.range (n + 1), X k ω - ((n + 1 : ℕ) : ℝ) * P[X 0])) =
        fun (n : ℕ) ω ↦
          √(n + 1 : ℝ) * (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ X i.val ω) - 0) := by
      ext n ω
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsqrt_ne : √((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [hmean0, mul_zero, sub_zero, sub_zero,
        ← Fin.sum_univ_eq_sum_range, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin,
        smul_eq_mul]
      push_cast
      have hinv : (√((n : ℝ) + 1))⁻¹ = √((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ := by
        field_simp [hsqrt_ne]
        rw [Real.sq_sqrt hpos.le]
      rw [hinv, mul_assoc]
    exact heq ▸ h1
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hindep, hident, hLp, hvar, hboot,
    fun α hα ↦ ?_⟩
  have hT_meas (n : ℕ) (ω : ℕ → ℝ) :
      AEMeasurable (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ)
        (bootstrapSampleLaw (Fin (n + 1)) (fun i : Fin (n + 1) ↦ X i.val ω)) := by
    have hcont : Continuous (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) := by
      rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) =
          fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), z i from
        funext fun z ↦ by
          rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j)
    exact hcont.measurable.aemeasurable
  have hT_m (n : ℕ) : Measurable (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) := by
    have hcont : Continuous (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) := by
      rw [show (TauCeti.finiteMean ℝ : (Fin (n + 1) → ℝ) → ℝ) =
          fun z ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), z i from
        funext fun z ↦ by
          rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j)
    exact hcont.measurable
  exact tendsto_coverage_bootstrap_percentile_Icc (σSq := 1) zero_lt_one hclt HasLaw.id
    hT_meas hboot hα
    (fun n ↦ aemeasurable_genInvCdf_cdf_bootstrapSampleLaw_map
      (fun i ↦ (measurable_pi_apply i.val).aemeasurable) (hT_m n) (half_pos hα.1)
      (by linarith [hα.2]))
    (fun n ↦ aemeasurable_genInvCdf_cdf_bootstrapSampleLaw_map
      (fun i ↦ (measurable_pi_apply i.val).aemeasurable) (hT_m n) (by linarith [hα.2])
      (by linarith [hα.1]))

end BootstrapPercentileCI

end ProbabilityTheory
