module

public import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
public import TauCeti.Probability.Exchangeability.Basic

import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Mixture.Injective
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.Probability.Exchangeability.FiniteDeFinetti
import TauCeti.Probability.Process.PathLaw.FiniteMarginals

/-!
# Symmetric Product Measures, the Hauray–Mischler Isometry, and Metric Compactness Equivalence

This module develops finite-exchangeable symmetric measures on product spaces `Fin N → X`, the
Hauray–Mischler geometric isometry between `MeasureTheory.scaledWassersteinEDist` on symmetric
`N`-particle laws and `TauCeti.wassersteinEDist 2` on their empirical laws in
`TauCeti.WassersteinSpace 2 X`, Diaconis–Freedman cylindrical vs. empirical-product sampling
bounds, and the equivalence between `W₂`-convergence of empirical laws in `P₂(P₂(X))` and weak
convergence of all finite marginals under a uniform `(2 + δ)`-moment bound:

1. **Symmetric measures (`MeasureTheory.IsSymmetricMeasure`)**: permutation invariance on
   `Fin N → X`, closure under scaling, addition, countable sums, Giry binds, coordinatewise
   pushforwards, and independent product measures `Measure.pi`, coordinate and injective-tuple
   marginal equality, and equivalence with `TauCeti.Probability.ExchangeableAt` on prefix laws.
2. **Hauray–Mischler isometry**
   (`MeasureTheory.scaledWassersteinEDist_eq_wassersteinEDist_empiricalLaw`):
   for symmetric probability measures `μ, ν` on `Fin N → X` (`N ≥ 1`) over a separable complete
   metric Borel space `X`, `scaledWassersteinEDist N μ ν` equals the `2`-Wasserstein distance on
   `TauCeti.WassersteinSpace 2 X` between `μ.map (empiricalMeasureToWassersteinSpace 2)` and
   `ν.map (empiricalMeasureToWassersteinSpace 2)`, proved via conditional-kernel disintegration and
   measurable optimal-permutation symmetrization (`MeasureTheory.optimalEmpiricalPerm`).
3. **Empirical moments, Diaconis–Freedman sampling, and metric compactness equivalence**:
   exact second-moment identity and `γ ≥ 2` empirical moment inequality (`lintegral` and real
   `integral` forms), Diaconis–Freedman bounds between `MeasureTheory.prefixMarginal` and
   `MeasureTheory.empiricalMixture` in eventwise, total-variation, and bounded-continuous integral
   forms, and `MeasureTheory.tendsto_empiricalLaw_wassersteinSpace_iff_tendsto_marginal` on proper
   metric spaces under a uniform `γ > 2` moment bound.
4. **Non-vacuity and non-tautology witnesses**: genuinely coupled non-product symmetric vs.
   non-symmetric probability measures on `Fin 2 → ℝ`, plus explicit `N = 2` tensorized and coupled
   Hauray–Mischler evaluations.

## Main declarations

- `MeasureTheory.IsSymmetricMeasure`, `MeasureTheory.isSymmetricMeasure_def`,
  `MeasureTheory.isSymmetricMeasure_iff`, `MeasureTheory.IsSymmetricMeasure.map_perm`,
  `MeasureTheory.isSymmetricMeasure_pi`, `MeasureTheory.IsSymmetricMeasure.bind`,
  `MeasureTheory.IsSymmetricMeasure.map_eval_eq`,
  `MeasureTheory.IsSymmetricMeasure.map_injective_eq`,
  `MeasureTheory.isSymmetricMeasure_prefixLaw_iff_exchangeableAt`,
  `MeasureTheory.IsSymmetricMeasure.exchangeableAt`.
- `MeasureTheory.polishSpace_wassersteinSpace_two`,
  `MeasureTheory.scaledWassersteinEDist_eq_wassersteinEDist_empiricalLaw`.
- `MeasureTheory.diracWassersteinSpace`, `MeasureTheory.diracWassersteinSpace_def`,
  `MeasureTheory.coe_diracWassersteinSpace`,
  `MeasureTheory.lintegral_edist_empiricalMeasureToWassersteinSpace_dirac_sq`,
  `MeasureTheory.lintegral_edist_empiricalMeasureToWassersteinSpace_dirac_rpow_le`,
  `MeasureTheory.integral_wassersteinDist_dirac_empiricalMeasure_sq`,
  `MeasureTheory.integral_wassersteinDist_dirac_empiricalMeasure_rpow_le`,
  `MeasureTheory.prefixMarginal`, `MeasureTheory.empiricalMixture`,
  `MeasureTheory.etvDist_prefixMarginal_empiricalMixture_le`,
  `MeasureTheory.abs_integral_prefixMarginal_sub_empiricalMixture_le_of_nonneg`,
  `MeasureTheory.abs_integral_prefixMarginal_sub_empiricalMixture_le`,
  `MeasureTheory.hasFiniteMoment_two_empiricalLaw_of_lintegral_rpow_le`,
  `MeasureTheory.tendsto_empiricalLaw_wassersteinSpace_iff_tendsto_marginal`.
- `MeasureTheory.exists_isSymmetricMeasure_finTwo`,
  `MeasureTheory.exists_not_isSymmetricMeasure_finTwo`,
  `MeasureTheory.scaledWassersteinEDist_finTwo_tensorized_witness`,
  `MeasureTheory.scaledWassersteinEDist_finTwo_coupled_witness`.

## References

* Ioannis Markou, *Opinion dynamics for an increasing population of agents. A symmetric
  continuous agent model*, arXiv:2505.19791 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology TopologicalSpace BoundedContinuousFunction ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Symmetric Measures on Finite Products -/

section SymmetricMeasure

variable {N : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem measurable_perm (σ : Equiv.Perm (Fin N)) :
    Measurable (fun x : Fin N → X ↦ fun i ↦ x (σ i)) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)

/-- A measure `μ` on `Fin N → X` is **symmetric** (finitely exchangeable) if it is invariant under
coordinate permutation `x ↦ fun i ↦ x (σ i)` for every `σ : Equiv.Perm (Fin N)`. -/
def IsSymmetricMeasure (μ : Measure (Fin N → X)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun x i ↦ x (σ i)) = μ

/-- Definitional equation for `MeasureTheory.IsSymmetricMeasure`. -/
theorem isSymmetricMeasure_def (μ : Measure (Fin N → X)) :
    IsSymmetricMeasure μ = (∀ σ : Equiv.Perm (Fin N), μ.map (fun x i ↦ x (σ i)) = μ) :=
  rfl

/-- Characterization of `MeasureTheory.IsSymmetricMeasure`. -/
@[simp, grind =]
theorem isSymmetricMeasure_iff (μ : Measure (Fin N → X)) :
    IsSymmetricMeasure μ ↔ ∀ σ : Equiv.Perm (Fin N), μ.map (fun x i ↦ x (σ i)) = μ :=
  Iff.rfl

/-- Applying a coordinate permutation preserves a symmetric measure. -/
theorem IsSymmetricMeasure.map_perm {μ : Measure (Fin N → X)} (hμ : IsSymmetricMeasure μ)
    (σ : Equiv.Perm (Fin N)) : μ.map (fun x i ↦ x (σ i)) = μ := hμ σ

/-- The zero measure on `Fin N → X` is symmetric. -/
theorem isSymmetricMeasure_zero : IsSymmetricMeasure (0 : Measure (Fin N → X)) := fun _ ↦ by simp

/-- Scaling preserves symmetry of a measure. -/
theorem IsSymmetricMeasure.smul {μ : Measure (Fin N → X)} (hμ : IsSymmetricMeasure μ) (c : ℝ≥0∞) :
    IsSymmetricMeasure (c • μ) := fun σ ↦ by
  rw [Measure.map_smul c (measurable_perm σ).aemeasurable, hμ σ]

/-- Addition preserves symmetry of measures. -/
theorem IsSymmetricMeasure.add {μ ν : Measure (Fin N → X)} (hμ : IsSymmetricMeasure μ)
    (hν : IsSymmetricMeasure ν) : IsSymmetricMeasure (μ + ν) := fun σ ↦ by
  rw [Measure.map_add _ _ (measurable_perm σ), hμ σ, hν σ]

/-- Arbitrary sums preserve symmetry of measures. -/
theorem IsSymmetricMeasure.sum {ι : Type*} {μ : ι → Measure (Fin N → X)}
    (hμ : ∀ i, IsSymmetricMeasure (μ i)) : IsSymmetricMeasure (Measure.sum μ) := fun σ ↦ by
  rw [Measure.map_sum (measurable_perm σ).aemeasurable]; congr 1; funext i; exact hμ i σ

/-- Mixtures (`Measure.bind`) of symmetric measures are symmetric. -/
theorem IsSymmetricMeasure.bind {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω}
    {κ : Ω → Measure (Fin N → X)} (hη : AEMeasurable κ η)
    (hκ : ∀ ω, IsSymmetricMeasure (κ ω)) : IsSymmetricMeasure (η.bind κ) := fun σ ↦ by
  rw [Measure.map_bind hη (measurable_perm σ).aemeasurable]
  exact Measure.bind_congr_right (.of_forall fun ω ↦ hκ ω σ)

/-- Coordinatewise pushforward of a symmetric measure is symmetric. -/
theorem IsSymmetricMeasure.map_pi {μ : Measure (Fin N → X)} (hμ : IsSymmetricMeasure μ)
    {f : X → Y} (hf : Measurable f) : IsSymmetricMeasure (μ.map fun x i ↦ f (x i)) := fun σ ↦ by
  have hfpi : Measurable (fun x : Fin N → X ↦ fun i ↦ f (x i)) :=
    Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  rw [Measure.map_map (measurable_perm σ) hfpi]
  change μ.map ((fun x : Fin N → X ↦ fun i ↦ f (x i)) ∘ fun x i ↦ x (σ i)) = _
  rw [← Measure.map_map hfpi (measurable_perm σ), hμ σ]

/-- Every independent product measure `Measure.pi fun _ : Fin N ↦ μ` of a `σ`-finite measure
is symmetric. -/
theorem isSymmetricMeasure_pi (μ : Measure X) [SigmaFinite μ] :
    IsSymmetricMeasure (Measure.pi fun _ : Fin N ↦ μ) := fun σ ↦
  (measurePreserving_piCongrLeft (fun _ : Fin N ↦ μ) σ).symm.map_eq

/-- Any two one-dimensional marginals of a symmetric measure coincide. -/
theorem IsSymmetricMeasure.map_eval_eq {μ : Measure (Fin N → X)} (hμ : IsSymmetricMeasure μ)
    (i j : Fin N) : μ.map (fun x ↦ x i) = μ.map (fun x ↦ x j) := by
  conv_lhs => rw [← hμ.map_perm (Equiv.swap i j)]
  rw [Measure.map_map (measurable_pi_apply i) (measurable_perm (Equiv.swap i j))]
  simp [Function.comp_def]

/-- Any two injective `l`-coordinate marginals of a symmetric measure coincide. -/
theorem IsSymmetricMeasure.map_injective_eq {l : ℕ} {μ : Measure (Fin N → X)}
    (hμ : IsSymmetricMeasure μ) {k₁ k₂ : Fin l → Fin N}
    (hk₁ : Function.Injective k₁) (hk₂ : Function.Injective k₂) :
    μ.map (fun x (j : Fin l) ↦ x (k₁ j)) = μ.map (fun x (j : Fin l) ↦ x (k₂ j)) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair k₁ k₂ hk₁ hk₂
  have hm : Measurable (fun x : Fin N → X ↦ fun j : Fin l ↦ x (k₁ j)) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  conv_lhs => rw [← hμ.map_perm σ]
  rw [Measure.map_map hm (measurable_perm σ)]
  congr 1; ext x j; exact (hσ j).symm ▸ rfl

/-- A prefix law `TauCeti.Probability.prefixLaw μ Y N` is a symmetric measure on `Fin N → X` if
and only if `Y` is `N`-exchangeable under `μ` (`TauCeti.Probability.ExchangeableAt μ Y N`). -/
theorem isSymmetricMeasure_prefixLaw_iff_exchangeableAt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ℕ → Ω → X} (hY : ∀ i : Fin N, AEMeasurable (Y i.val) μ) :
    IsSymmetricMeasure (TauCeti.Probability.prefixLaw μ Y N) ↔
      TauCeti.Probability.ExchangeableAt μ Y N := by
  refine forall_congr' fun σ ↦ ?_
  rw [TauCeti.Probability.prefixLaw_def,
    TauCeti.Probability.map_blockLaw_reindex μ (fun i : Fin N ↦ i.val) (fun i ↦ σ i) hY]
  rfl

/-- Viewing a symmetric measure `μ` on `Fin N → X` (for `N ≠ 0`) as a process on `ℕ` yields an
`N`-exchangeable sequence (`TauCeti.Probability.ExchangeableAt`). -/
theorem IsSymmetricMeasure.exchangeableAt {μ : Measure (Fin N → X)} (hμ : IsSymmetricMeasure μ)
    (hN : N ≠ 0) :
    TauCeti.Probability.ExchangeableAt μ
      (fun k (x : Fin N → X) ↦ x ⟨k % N, Nat.mod_lt k (Nat.pos_of_ne_zero hN)⟩) N := by
  let Y : ℕ → (Fin N → X) → X :=
    fun k x ↦ x ⟨k % N, Nat.mod_lt k (Nat.pos_of_ne_zero hN)⟩
  have hY : ∀ i : Fin N, AEMeasurable (Y i.val) μ := fun _ ↦ (measurable_pi_apply _).aemeasurable
  have hpref : TauCeti.Probability.prefixLaw μ Y N = μ := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
    have hid : (fun (x : Fin N → X) (i : Fin N) ↦ Y i.val x) = id := by
      ext x i; simp [Y, Nat.mod_eq_of_lt i.isLt]
    rw [hid, Measure.map_id]
  rwa [← isSymmetricMeasure_prefixLaw_iff_exchangeableAt hY, hpref]

end SymmetricMeasure

/-! ### 2. The Hauray–Mischler Isometry -/

section HaurayMischler

private theorem separableSpace_wassersteinTwo {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] :
    SeparableSpace (TauCeti.WassersteinSpace 2 X) :=
  have : StandardBorelSpace X := standardBorel_of_polish
  TauCeti.WassersteinSpace.separableSpace ENNReal.ofNat_ne_top

private theorem borelSpace_wassersteinTwo {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] :
    BorelSpace (TauCeti.WassersteinSpace 2 X) :=
  have : StandardBorelSpace X := standardBorel_of_polish
  TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top

/-- Over a separable complete metric Borel space `X`, `TauCeti.WassersteinSpace 2 X` is a Polish
topological space. -/
theorem polishSpace_wassersteinSpace_two {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] :
    PolishSpace (TauCeti.WassersteinSpace 2 X) := by
  have : SeparableSpace (TauCeti.WassersteinSpace 2 X) := separableSpace_wassersteinTwo
  have : SecondCountableTopology (TauCeti.WassersteinSpace 2 X) :=
    UniformSpace.secondCountable_of_separable _
  have : IsCompletelyMetrizableSpace (TauCeti.WassersteinSpace 2 X) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  exact ⟨⟩

private theorem exists_coupling_disintegrate_empirical {N : ℕ} [NeZero N]
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    {μ ν : Measure (Fin N → X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (TauCeti.WassersteinSpace 2 X × TauCeti.WassersteinSpace 2 X)}
    (hπ : TauCeti.IsCoupling π (μ.map (empiricalMeasureToWassersteinSpace 2))
      (ν.map (empiricalMeasureToWassersteinSpace 2))) :
    ∃ Q : Measure ((Fin N → X) × (Fin N → X)), TauCeti.IsCoupling Q μ ν ∧
      ∫⁻ z : (Fin N → X) × (Fin N → X), edist (empiricalMeasureToWassersteinSpace 2 z.1)
          (empiricalMeasureToWassersteinSpace 2 z.2) ^ 2 ∂Q =
        ∫⁻ p : TauCeti.WassersteinSpace 2 X × TauCeti.WassersteinSpace 2 X,
          edist p.1 p.2 ^ 2 ∂π := by
  let emp : (Fin N → X) → TauCeti.WassersteinSpace 2 X := empiricalMeasureToWassersteinSpace 2
  have hemp_meas : Measurable emp := measurable_empiricalMeasureToWassersteinSpace 2
  have : StandardBorelSpace X := standardBorel_of_polish
  have : BorelSpace (TauCeti.WassersteinSpace 2 X) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
  have : PolishSpace (TauCeti.WassersteinSpace 2 X) := polishSpace_wassersteinSpace_two
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hm_graph : Measurable fun x : Fin N → X ↦ (emp x, x) := hemp_meas.prodMk measurable_id
  have hγ_coup : ∀ {η : Measure (Fin N → X)},
      TauCeti.IsCoupling (η.map fun x ↦ (emp x, x)) (η.map emp) η := fun {η} ↦
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hm_graph]; rfl,
     by rw [Measure.snd, Measure.map_map measurable_snd hm_graph]; simp [Function.comp_def]⟩
  let γμ : Measure (TauCeti.WassersteinSpace 2 X × (Fin N → X)) := μ.map fun x ↦ (emp x, x)
  let γν : Measure (TauCeti.WassersteinSpace 2 X × (Fin N → X)) := ν.map fun y ↦ (emp y, y)
  have hγμ : TauCeti.IsCoupling γμ (μ.map emp) μ := hγ_coup
  have hγν : TauCeti.IsCoupling γν (ν.map emp) ν := hγ_coup
  have : IsFiniteMeasure γμ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure γν := Measure.isFiniteMeasure_map _ _
  have : Nonempty X := Measure.nonempty_of_neZero (μ.map fun x ↦ x ⟨0, NeZero.pos N⟩)
  have : Nonempty (Fin N → X) := ⟨fun _ ↦ Classical.arbitrary X⟩
  let κμ := γμ.condKernel; let κν := γν.condKernel
  let K : Kernel (TauCeti.WassersteinSpace 2 X × TauCeti.WassersteinSpace 2 X)
      ((Fin N → X) × (Fin N → X)) :=
    (κμ.comap Prod.fst measurable_fst) ×ₖ (κν.comap Prod.snd measurable_snd)
  refine ⟨K ∘ₘ π, ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.fst, Measure.map_bind K.measurable.aemeasurable measurable_fst.aemeasurable,
      Measure.bind_congr_right (.of_forall fun p ↦ by
        change (K.fst) p = κμ p.1; rw [Kernel.fst_prod, Kernel.comap_apply]),
      ← Measure.bind_map measurable_fst.aemeasurable κμ.measurable.aemeasurable,
      ← Measure.fst, hπ.fst_eq]
    exact hγμ.condKernel_comp
  · rw [Measure.snd, Measure.map_bind K.measurable.aemeasurable measurable_snd.aemeasurable,
      Measure.bind_congr_right (.of_forall fun p ↦ by
        change (K.snd) p = κν p.2; rw [Kernel.snd_prod, Kernel.comap_apply]),
      ← Measure.bind_map measurable_snd.aemeasurable κν.measurable.aemeasurable,
      ← Measure.snd, hπ.snd_eq]
    exact hγν.condKernel_comp
  · have hae_fib : ∀ {η : Measure (Fin N → X)} [IsProbabilityMeasure η],
        ∀ᵐ ρ ∂(η.map emp), ∀ᵐ x ∂(η.map fun x ↦ (emp x, x)).condKernel ρ, emp x = ρ :=
        fun {η} _ ↦ by
      let γ : Measure (TauCeti.WassersteinSpace 2 X × (Fin N → X)) := η.map fun x ↦ (emp x, x)
      have : IsFiniteMeasure γ := Measure.isFiniteMeasure_map _ _
      let S : Set (TauCeti.WassersteinSpace 2 X × (Fin N → X)) := {p | emp p.2 ≠ p.1}
      have hS : MeasurableSet S :=
        (measurableSet_eq_fun (hemp_meas.comp measurable_snd) measurable_fst).compl
      have hγS : γ S = 0 := by
        rw [Measure.map_apply hm_graph hS,
          show (fun x ↦ (emp x, x)) ⁻¹' S = ∅ by ext x; simp [S], measure_empty]
      rw [← γ.disintegrate γ.condKernel, (@hγ_coup η).fst_eq, Measure.compProd_apply hS,
        lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)] at hγS
      filter_upwards [hγS] with ρ hρ using ae_iff.2 hρ
    have hae_π := (hπ.measurePreserving_fst.quasiMeasurePreserving.ae hae_fib).and
      (hπ.measurePreserving_snd.quasiMeasurePreserving.ae hae_fib)
    have hf : Measurable fun z : (Fin N → X) × (Fin N → X) ↦ edist (emp z.1) (emp z.2) ^ 2 :=
      (measurable_edist.comp ((hemp_meas.comp measurable_fst).prodMk
        (hemp_meas.comp measurable_snd))).pow_const 2
    rw [Measure.lintegral_bind K.measurable.aemeasurable hf.aemeasurable]
    refine lintegral_congr_ae (hae_π.mono fun p ⟨hp1, hp2⟩ ↦ ?_)
    dsimp only [K]; rw [Kernel.prod_apply _ _ p, Kernel.comap_apply, Kernel.comap_apply]
    have hprod_ae : ∀ᵐ z ∂((κμ p.1).prod (κν p.2)),
        edist (emp z.1) (emp z.2) ^ 2 = edist p.1 p.2 ^ 2 :=
      ((Measure.quasiMeasurePreserving_fst.ae hp1).and
        (Measure.quasiMeasurePreserving_snd.ae hp2)).mono fun z ⟨hz1, hz2⟩ ↦ by rw [hz1, hz2]
    rw [lintegral_congr_ae hprod_ae, lintegral_const, measure_univ, mul_one]

private theorem scaledWassersteinEDist_sq_le_cost_empiricalCoupling {N : ℕ} [NeZero N]
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    {μ ν : Measure (Fin N → X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsSymmetricMeasure μ) (hν : IsSymmetricMeasure ν)
    {π : Measure (TauCeti.WassersteinSpace 2 X × TauCeti.WassersteinSpace 2 X)}
    (hπ : TauCeti.IsCoupling π (μ.map (empiricalMeasureToWassersteinSpace 2))
      (ν.map (empiricalMeasureToWassersteinSpace 2))) :
    scaledWassersteinEDist N μ ν ^ 2 ≤
      ∫⁻ p : TauCeti.WassersteinSpace 2 X × TauCeti.WassersteinSpace 2 X, edist p.1 p.2 ^ 2 ∂π := by
  have : StandardBorelSpace X := standardBorel_of_polish
  have : SeparableSpace (TauCeti.WassersteinSpace 2 X) :=
    TauCeti.WassersteinSpace.separableSpace ENNReal.ofNat_ne_top
  have : SecondCountableTopology (TauCeti.WassersteinSpace 2 X) :=
    UniformSpace.secondCountable_of_separable _
  have : BorelSpace (TauCeti.WassersteinSpace 2 X) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
  obtain ⟨Q, hQ, hQ_cost⟩ := exists_coupling_disintegrate_empirical hπ
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  have _ : DiscreteMeasurableSpace (Equiv.Perm (Fin N)) := ⟨fun _ ↦ trivial⟩
  let U : Measure (Equiv.Perm (Fin N)) := uniformOn Set.univ
  have _ : IsProbabilityMeasure U :=
    isProbabilityMeasure_uniformOn Set.univ.toFinite Set.univ_nonempty
  let T : ((Fin N → X) × (Fin N → X)) × Equiv.Perm (Fin N) → (Fin N → X) × (Fin N → X) :=
    fun w ↦ (fun i ↦ w.1.1 (w.2 i), fun i ↦ w.1.2 (optimalEmpiricalPerm w.1.1 w.1.2 (w.2 i)))
  have hσ_meas : Measurable (fun z : (Fin N → X) × (Fin N → X) ↦ optimalEmpiricalPerm z.1 z.2) :=
    measurable_optimalEmpiricalPerm measurable_edist
  have hact_meas : ∀ i : Fin N,
      Measurable (fun p : (Fin N → X) × Equiv.Perm (Fin N) ↦ p.1 (p.2 i)) := fun i ↦
    measurable_from_prod_countable_left fun τ ↦ measurable_pi_apply (τ i)
  have hT_meas : Measurable T := by
    refine (Measurable.of_eval fun i ↦ ?_).prodMk (Measurable.of_eval fun i ↦ ?_)
    · exact (hact_meas i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · exact (hact_meas i).comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_of_countable
          (fun p : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) ↦ p.1 * p.2)).comp
          ((hσ_meas.comp measurable_fst).prodMk measurable_snd)))
  let Q' : Measure ((Fin N → X) × (Fin N → X)) := (Q.prod U).map T
  have hQ'_fst : Q'.fst = μ := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.map_apply hT_meas (measurable_fst hs),
      Measure.prod_apply_symm (hT_meas (measurable_fst hs))]
    have hslice : ∀ τ : Equiv.Perm (Fin N),
        Q ((fun x ↦ (x, τ)) ⁻¹' (T ⁻¹' (Prod.fst ⁻¹' s))) = μ s := fun τ ↦ by
      change Q (Prod.fst ⁻¹' ((fun x : Fin N → X ↦ fun i ↦ x (τ i)) ⁻¹' s)) = μ s
      rw [← Measure.fst_apply ((measurable_perm τ) hs), hQ.fst_eq,
        ← Measure.map_apply (measurable_perm τ) hs, hμ τ]
    simp [hslice]
  have hQ'_snd : Q'.snd = ν := by
    ext s hs
    rw [Measure.snd_apply hs, Measure.map_apply hT_meas (measurable_snd hs),
      Measure.prod_apply (hT_meas (measurable_snd hs))]
    have hmul : ∀ σ : Equiv.Perm (Fin N), U.map (fun τ : Equiv.Perm (Fin N) ↦ σ * τ) = U := by
      classical
      intro σ; ext A hA; rw [Measure.map_apply (measurable_of_countable _) hA]
      let B : Finset (Equiv.Perm (Fin N)) := (Set.toFinite A).toFinset
      have hB : (B : Set (Equiv.Perm (Fin N))) = A := Set.Finite.coe_toFinset _
      have hpre : (fun τ ↦ σ * τ) ⁻¹' A =
          ((B.map (Equiv.mulLeft σ).symm.toEmbedding : Finset (Equiv.Perm (Fin N))) :
            Set (Equiv.Perm (Fin N))) := by ext τ; simp [← hB, Equiv.mulLeft]
      rw [hpre]; conv_rhs => rw [← hB]
      simp only [U, show (Set.univ : Set (Equiv.Perm (Fin N))) =
        ((Finset.univ : Finset (Equiv.Perm (Fin N))) : Set (Equiv.Perm (Fin N))) by simp,
        uniformOn_apply_finset, Finset.univ_inter, Finset.card_map]
    let S : Set (((Fin N → X) × (Fin N → X)) × Equiv.Perm (Fin N)) :=
      {w | (fun i ↦ w.1.2 (w.2 i)) ∈ s}
    have hslice : ∀ z : (Fin N → X) × (Fin N → X),
        U (Prod.mk z ⁻¹' (T ⁻¹' (Prod.snd ⁻¹' s))) = U (Prod.mk z ⁻¹' S) := fun z ↦ by
      change U ((fun τ : Equiv.Perm (Fin N) ↦ optimalEmpiricalPerm z.1 z.2 * τ) ⁻¹'
        (Prod.mk z ⁻¹' S)) = _
      rw [← Measure.map_apply (measurable_of_countable _) (.of_discrete), hmul]
    simp_rw [hslice]
    have hmeas_set : MeasurableSet S :=
      (Measurable.of_eval fun i ↦
        (hact_meas i).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) hs
    rw [← Measure.prod_apply hmeas_set, Measure.prod_apply_symm hmeas_set]
    have hslice2 : ∀ τ : Equiv.Perm (Fin N), Q ((fun z ↦ (z, τ)) ⁻¹' S) = ν s := fun τ ↦ by
      change Q (Prod.snd ⁻¹' ((fun y : Fin N → X ↦ fun i ↦ y (τ i)) ⁻¹' s)) = ν s
      rw [← Measure.snd_apply ((measurable_perm τ) hs), hQ.snd_eq,
        ← Measure.map_apply (measurable_perm τ) hs, hν τ]
    simp [hslice2]
  refine (scaledWassersteinEDist_sq_le_of_isCoupling (NeZero.ne N) measurable_edist
    ⟨hQ'_fst, hQ'_snd⟩).trans_eq ?_
  have hsum_meas : Measurable fun z : (Fin N → X) × (Fin N → X) ↦
      ∑ i : Fin N, edist (z.1 i) (z.2 i) ^ 2 :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_edist.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))).pow_const 2
  rw [lintegral_map hsum_meas hT_meas]
  let emp : (Fin N → X) → TauCeti.WassersteinSpace 2 X := empiricalMeasureToWassersteinSpace 2
  have hemp_meas : Measurable emp := measurable_empiricalMeasureToWassersteinSpace 2
  have hcost_eq : ∀ w : ((Fin N → X) × (Fin N → X)) × Equiv.Perm (Fin N),
      (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist ((T w).1 i) ((T w).2 i) ^ 2 =
        edist (emp w.1.1) (emp w.1.2) ^ 2 := fun ⟨⟨x, y⟩, τ⟩ ↦ by
    dsimp only [T]
    rw [Equiv.sum_comp τ fun j ↦ edist (x j) (y (optimalEmpiricalPerm x y j)) ^ 2,
      optimalEmpiricalPerm_cost_eq x y, ← wassersteinEDist_two_empiricalMeasureOfFintype_sq x y,
      TauCeti.WassersteinSpace.edist_def, coe_empiricalMeasureToWassersteinSpace,
      coe_empiricalMeasureToWassersteinSpace]
  rw [← lintegral_const_mul _ (f := fun a ↦ ∑ i : Fin N, edist ((T a).1 i) ((T a).2 i) ^ 2)
    (hsum_meas.comp hT_meas), lintegral_congr hcost_eq]
  have hf_emp : Measurable fun z : (Fin N → X) × (Fin N → X) ↦ edist (emp z.1) (emp z.2) ^ 2 :=
    (measurable_edist.comp ((hemp_meas.comp measurable_fst).prodMk
      (hemp_meas.comp measurable_snd))).pow_const 2
  rw [← lintegral_map hf_emp measurable_fst, show (Q.prod U).map Prod.fst = Q by
    rw [← Measure.fst, Measure.fst_prod], hQ_cost]

/-- **Hauray–Mischler Isometry**: for `N ≥ 1`, on a separable complete metric Borel space `X`,
the scaled `2`-Wasserstein distance between two symmetric probability measures `μ` and `ν` on
`Fin N → X` equals the `2`-Wasserstein distance on `TauCeti.WassersteinSpace 2 X` between the laws
of their empirical measures. -/
theorem scaledWassersteinEDist_eq_wassersteinEDist_empiricalLaw {N : ℕ} [NeZero N]
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    {μ ν : Measure (Fin N → X)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsSymmetricMeasure μ) (hν : IsSymmetricMeasure ν) :
    scaledWassersteinEDist N μ ν =
      TauCeti.wassersteinEDist 2
        (μ.map (empiricalMeasureToWassersteinSpace 2))
        (ν.map (empiricalMeasureToWassersteinSpace 2)) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  let emp : (Fin N → X) → TauCeti.WassersteinSpace 2 X := empiricalMeasureToWassersteinSpace 2
  have hemp_meas : Measurable emp := measurable_empiricalMeasureToWassersteinSpace 2
  have : SeparableSpace (TauCeti.WassersteinSpace 2 X) := separableSpace_wassersteinTwo
  have : BorelSpace (TauCeti.WassersteinSpace 2 X) := borelSpace_wassersteinTwo
  refine le_antisymm ?_ ?_
  · have hsq : scaledWassersteinEDist N μ ν ^ 2 ≤
        TauCeti.wassersteinEDist 2 (μ.map emp) (ν.map emp) ^ 2 := by
      have hW_eq := TauCeti.wassersteinEDist_rpow_eq_transportCost
        (X := TauCeti.WassersteinSpace 2 X) measurable_edist two_ne_zero ENNReal.ofNat_ne_top
        (μ.map emp) (ν.map emp)
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hW_eq
      rw [hW_eq, TauCeti.transportCost_def]
      exact le_iInf₂ fun π hπ ↦ scaledWassersteinEDist_sq_le_cost_empiricalCoupling hμ hν hπ
    have hroot := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul] at hroot
    norm_num at hroot; exact hroot
  · have heq_map : ∀ η : Measure (Fin N → X),
        η.map emp = (η.map (WithLp.toLp 2)).map (emp ∘ WithLp.ofLp) := fun η ↦ by
      rw [Measure.map_map (hemp_meas.comp (WithLp.measurable_ofLp 2 _))
        (WithLp.measurable_toLp 2 _)]; rfl
    rw [heq_map μ, heq_map ν, scaledWassersteinEDist_eq_of_ne_zero hN0]
    refine (TauCeti.wassersteinEDist_map_le_mul (p := 2)
      (X := PiLp 2 (fun _ : Fin N ↦ X)) (Y := TauCeti.WassersteinSpace 2 X)
      measurable_edist (hemp_meas.comp (WithLp.measurable_ofLp 2 _))
      lipschitzWith_empiricalMeasureToWassersteinSpace
      (μ.map (WithLp.toLp 2)) (ν.map (WithLp.toLp 2))).trans_eq ?_
    congr 1
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num),
      ENNReal.coe_inv (Nat.cast_ne_zero.2 hN0), ENNReal.coe_natCast]

end HaurayMischler

/-! ### 3. Empirical Moment Bounds, Diaconis–Freedman Sampling, and Compactness Equivalence -/

section MomentsAndDiaconisFreedman

/-- Canonical Dirac point mass `δ_x` in `TauCeti.WassersteinSpace p X`. -/
def diracWassersteinSpace (p : ℝ≥0∞) {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    [OpensMeasurableSpace X] (x : X) : TauCeti.WassersteinSpace p X :=
  TauCeti.WassersteinSpace.mk (diracProba x)
    (by
      rw [show (diracProba x : Measure X) = Measure.dirac x by
        ext s hs; rw [diracProba_toMeasure_apply' x hs, Measure.dirac_apply' x hs]]
      exact TauCeti.hasFiniteMoment_dirac p x)

/-- Definitional equation for `MeasureTheory.diracWassersteinSpace`. -/
theorem diracWassersteinSpace_def (p : ℝ≥0∞) {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] [OpensMeasurableSpace X] (x : X) :
    (diracWassersteinSpace p x : ProbabilityMeasure X) = diracProba x :=
  TauCeti.WassersteinSpace.coe_mk _ _

/-- The underlying measure of `MeasureTheory.diracWassersteinSpace p x` is `Measure.dirac x`. -/
@[simp]
theorem coe_diracWassersteinSpace (p : ℝ≥0∞) {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] [OpensMeasurableSpace X] (x : X) :
    ((diracWassersteinSpace p x : ProbabilityMeasure X) : Measure X) = Measure.dirac x := by
  rw [diracWassersteinSpace_def]
  ext s hs; rw [diracProba_toMeasure_apply' x hs, Measure.dirac_apply' x hs]

private theorem wassersteinEDist_two_dirac_right_sq {X : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) :
    TauCeti.wassersteinEDist 2 μ (Measure.dirac x₀) ^ 2 = ∫⁻ y : X, edist y x₀ ^ 2 ∂μ := by
  rw [TauCeti.wassersteinEDist_dirac_right hd]
  simpa [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
      (continuous_id.edist continuous_const).measurable.aemeasurable

private theorem lintegral_empirical_average_eq_marginal {N : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] {μ : Measure (Fin N → X)} (hμ : IsSymmetricMeasure μ)
    {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : Fin N → X, ((N : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin N, g (z i) ∂μ =
      ∫⁻ x : X, g x ∂(μ.map fun z ↦ z ⟨0, NeZero.pos N⟩) := by
  have hsum : Measurable (fun z : Fin N → X ↦ ∑ i : Fin N, g (z i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hg.comp (measurable_pi_apply i)
  rw [lintegral_const_mul _ hsum,
    lintegral_finsetSum Finset.univ (f := fun i (z : Fin N → X) ↦ g (z i))
      (fun i _ ↦ hg.comp (measurable_pi_apply i))]
  have hmarg : ∀ i : Fin N, (∫⁻ z : Fin N → X, g (z i) ∂μ) =
      ∫⁻ x : X, g x ∂(μ.map fun z ↦ z ⟨0, NeZero.pos N⟩) := fun i ↦ by
    rw [← lintegral_map hg (measurable_pi_apply i), hμ.map_eval_eq i ⟨0, NeZero.pos N⟩]
  simp_rw [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne N)) (ENNReal.natCast_ne_top N), one_mul]

private theorem measurable_wassersteinSpace_toMeasure {p : ℝ≥0∞} {X : Type*}
    [MeasurableSpace X] [PseudoEMetricSpace X] :
    Measurable (fun ρ : TauCeti.WassersteinSpace p X ↦ ((ρ : ProbabilityMeasure X) : Measure X)) :=
  measurable_subtypeVal.comp TauCeti.WassersteinSpace.measurable_toProbabilityMeasure

/-- Exact second-moment identity for empirical laws of a symmetric measure: the `2`-moment of
`μ.map (empiricalMeasureToWassersteinSpace 2)` about `δ_{x₀}` equals the `2`-moment of the
one-particle marginal of `μ` about `x₀`. -/
theorem lintegral_edist_empiricalMeasureToWassersteinSpace_dirac_sq {N : ℕ} [NeZero N]
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure (Fin N → X)} (hμ : IsSymmetricMeasure μ) (x₀ : X) :
    ∫⁻ ρ : TauCeti.WassersteinSpace 2 X,
        TauCeti.wassersteinEDist 2 ((ρ : ProbabilityMeasure X) : Measure X) (Measure.dirac x₀) ^ 2
        ∂(μ.map (empiricalMeasureToWassersteinSpace 2)) =
      ∫⁻ x : X, edist x x₀ ^ 2 ∂(μ.map fun z ↦ z ⟨0, NeZero.pos N⟩) := by
  have hg : Measurable fun y : X ↦ edist y x₀ ^ 2 :=
    (continuous_id.edist continuous_const).measurable.pow_const 2
  have hfn : Measurable fun ρ : TauCeti.WassersteinSpace 2 X ↦
      TauCeti.wassersteinEDist 2 ((ρ : ProbabilityMeasure X) : Measure X)
        (Measure.dirac x₀) ^ 2 := by
    rw [show (fun ρ : TauCeti.WassersteinSpace 2 X ↦
        TauCeti.wassersteinEDist 2 ((ρ : ProbabilityMeasure X) : Measure X)
          (Measure.dirac x₀) ^ 2) =
      fun ρ : TauCeti.WassersteinSpace 2 X ↦
        ∫⁻ y, edist y x₀ ^ 2 ∂((ρ : ProbabilityMeasure X) : Measure X) by
      ext ρ; exact wassersteinEDist_two_dirac_right_sq measurable_edist _ x₀]
    exact (Measure.measurable_lintegral hg).comp measurable_wassersteinSpace_toMeasure
  rw [lintegral_map hfn (measurable_empiricalMeasureToWassersteinSpace 2)]
  simp_rw [coe_empiricalMeasureToWassersteinSpace, wassersteinEDist_two_dirac_right_sq
    measurable_edist, show ∀ z : Fin N → X,
      (∫⁻ y, edist y x₀ ^ 2 ∂(TauCeti.Probability.empiricalMeasureOfFintype z : Measure X)) =
      ((N : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (z i) x₀ ^ 2 from fun z ↦ by
      simpa [Fintype.card_fin] using
        TauCeti.Probability.lintegral_empiricalMeasureOfFintype (x := z) hg]
  exact lintegral_empirical_average_eq_marginal hμ hg

/-- Empirical `γ`-moment inequality for `γ ≥ 2`: the `γ`-th moment of
`μ.map (empiricalMeasureToWassersteinSpace 2)` about `δ_{x₀}` is at most the `γ`-th moment of the
one-particle marginal of `μ` about `x₀`. -/
theorem lintegral_edist_empiricalMeasureToWassersteinSpace_dirac_rpow_le {N : ℕ} [NeZero N]
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure (Fin N → X)} (hμ : IsSymmetricMeasure μ) (x₀ : X) {γ : ℝ} (hγ : 2 ≤ γ) :
    ∫⁻ ρ : TauCeti.WassersteinSpace 2 X,
        TauCeti.wassersteinEDist 2 ((ρ : ProbabilityMeasure X) : Measure X) (Measure.dirac x₀) ^ γ
        ∂(μ.map (empiricalMeasureToWassersteinSpace 2)) ≤
      ∫⁻ x : X, edist x x₀ ^ γ ∂(μ.map fun z ↦ z ⟨0, NeZero.pos N⟩) := by
  have hg2 : Measurable fun y : X ↦ edist y x₀ ^ 2 :=
    (continuous_id.edist continuous_const).measurable.pow_const 2
  have hgγ : Measurable fun y : X ↦ edist y x₀ ^ γ :=
    ENNReal.continuous_rpow_const.measurable.comp (continuous_id.edist continuous_const).measurable
  have hfn : Measurable fun ρ : TauCeti.WassersteinSpace 2 X ↦
      TauCeti.wassersteinEDist 2 ((ρ : ProbabilityMeasure X) : Measure X)
        (Measure.dirac x₀) ^ γ := by
    rw [show (fun ρ : TauCeti.WassersteinSpace 2 X ↦
        TauCeti.wassersteinEDist 2 ((ρ : ProbabilityMeasure X) : Measure X)
          (Measure.dirac x₀) ^ γ) =
      fun ρ : TauCeti.WassersteinSpace 2 X ↦
        (∫⁻ y, edist y x₀ ^ 2 ∂((ρ : ProbabilityMeasure X) : Measure X)) ^ (γ / 2) by
      ext ρ; rw [← wassersteinEDist_two_dirac_right_sq measurable_edist _ x₀,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; norm_num; ring]
    exact ENNReal.continuous_rpow_const.measurable.comp
      ((Measure.measurable_lintegral hg2).comp measurable_wassersteinSpace_toMeasure)
  rw [lintegral_map hfn (measurable_empiricalMeasureToWassersteinSpace 2)]
  refine (lintegral_mono fun z ↦ ?_).trans_eq (lintegral_empirical_average_eq_marginal hμ hgγ)
  have hW2 : TauCeti.wassersteinEDist 2
      ((empiricalMeasureToWassersteinSpace 2 z : ProbabilityMeasure X) : Measure X)
      (Measure.dirac x₀) ^ 2 = ((N : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (z i) x₀ ^ 2 := by
    rw [coe_empiricalMeasureToWassersteinSpace,
      wassersteinEDist_two_dirac_right_sq measurable_edist]
    simpa [Fintype.card_fin] using
      TauCeti.Probability.lintegral_empiricalMeasureOfFintype (x := z) hg2
  rw [show TauCeti.wassersteinEDist 2
      ((empiricalMeasureToWassersteinSpace 2 z : ProbabilityMeasure X) : Measure X)
      (Measure.dirac x₀) ^ γ =
    (((N : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (z i) x₀ ^ 2) ^ (γ / 2) by
    rw [← hW2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; ring]
  have hmean := ENNReal.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin N))
    (fun _ ↦ ((N : ℕ) : ℝ≥0∞)⁻¹) (fun i ↦ edist (z i) x₀ ^ 2) (p := γ / 2)
    (by simp [Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne N)) (ENNReal.natCast_ne_top N)])
    (by linarith)
  simp only [← Finset.mul_sum] at hmean
  refine hmean.trans_eq (congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; ring

/-- Real-integral second-moment identity for empirical laws in `TauCeti.WassersteinSpace 2 X`. -/
theorem integral_wassersteinDist_dirac_empiricalMeasure_sq {N : ℕ} [NeZero N]
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [PolishSpace X]
    {μ : Measure (Fin N → X)} (hμ : IsSymmetricMeasure μ) (x₀ : X) :
    ∫ ρ : TauCeti.WassersteinSpace 2 X, dist ρ (diracWassersteinSpace 2 x₀) ^ 2
        ∂(μ.map (empiricalMeasureToWassersteinSpace 2)) =
      ∫ x : X, dist x x₀ ^ 2 ∂(μ.map fun z ↦ z ⟨0, NeZero.pos N⟩) := by
  have : SeparableSpace (TauCeti.WassersteinSpace 2 X) :=
    TauCeti.WassersteinSpace.separableSpace ENNReal.ofNat_ne_top
  have : BorelSpace (TauCeti.WassersteinSpace 2 X) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((Continuous.dist continuous_id' continuous_const).pow 2).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((Continuous.dist continuous_id' continuous_const).pow 2).aestronglyMeasurable]
  congr 1
  simp_rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist, TauCeti.WassersteinSpace.edist_def,
    coe_diracWassersteinSpace]
  exact lintegral_edist_empiricalMeasureToWassersteinSpace_dirac_sq hμ x₀

/-- Real-integral `γ`-moment inequality (`γ ≥ 2`) for empirical laws in
`TauCeti.WassersteinSpace 2 X`. -/
theorem integral_wassersteinDist_dirac_empiricalMeasure_rpow_le {N : ℕ} [NeZero N]
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [PolishSpace X]
    {μ : Measure (Fin N → X)} (hμ : IsSymmetricMeasure μ) (x₀ : X) {γ : ℝ} (hγ : 2 ≤ γ)
    (hmom : ∫⁻ x : X, edist x x₀ ^ γ ∂(μ.map fun z ↦ z ⟨0, NeZero.pos N⟩) ≠ ∞) :
    ∫ ρ : TauCeti.WassersteinSpace 2 X, dist ρ (diracWassersteinSpace 2 x₀) ^ γ
        ∂(μ.map (empiricalMeasureToWassersteinSpace 2)) ≤
      ∫ x : X, dist x x₀ ^ γ ∂(μ.map fun z ↦ z ⟨0, NeZero.pos N⟩) := by
  have : SeparableSpace (TauCeti.WassersteinSpace 2 X) :=
    TauCeti.WassersteinSpace.separableSpace ENNReal.ofNat_ne_top
  have : BorelSpace (TauCeti.WassersteinSpace 2 X) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
  have hγ0 : 0 ≤ γ := by linarith
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg _)
      ((Continuous.dist continuous_id' continuous_const).rpow_const
        fun _ ↦ Or.inr hγ0).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg _)
      ((Continuous.dist continuous_id' continuous_const).rpow_const
        fun _ ↦ Or.inr hγ0).aestronglyMeasurable]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hγ0, ← edist_dist]
  refine ENNReal.toReal_mono hmom ?_
  simp_rw [TauCeti.WassersteinSpace.edist_def, coe_diracWassersteinSpace]
  exact lintegral_edist_empiricalMeasureToWassersteinSpace_dirac_rpow_le hμ x₀ hγ

/-- The `l`-particle prefix marginal of a measure `μ` on `Fin N → X` (`N ≥ 1`), reducing modulo
`N` when `l > N` and agreeing with `Fin.castLE` whenever `l ≤ N`. -/
def prefixMarginal (N l : ℕ) [NeZero N] {X : Type*} [MeasurableSpace X]
    (μ : Measure (Fin N → X)) : Measure (Fin l → X) :=
  μ.map fun x (j : Fin l) ↦ x ⟨j.val % N, Nat.mod_lt j.val (NeZero.pos N)⟩

/-- Definitional equation for `MeasureTheory.prefixMarginal`. -/
theorem prefixMarginal_def (N l : ℕ) [NeZero N] {X : Type*} [MeasurableSpace X]
    (μ : Measure (Fin N → X)) :
    prefixMarginal N l μ =
      μ.map fun x (j : Fin l) ↦ x ⟨j.val % N, Nat.mod_lt j.val (NeZero.pos N)⟩ :=
  rfl

/-- When `l ≤ N`, `MeasureTheory.prefixMarginal N l μ` is the pushforward along
`Fin.castLE hle`. -/
theorem prefixMarginal_eq_castLE {N l : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]
    (hle : l ≤ N) (μ : Measure (Fin N → X)) :
    prefixMarginal N l μ = μ.map fun x (j : Fin l) ↦ x (Fin.castLE hle j) := by
  rw [prefixMarginal_def]; congr 1; funext x j
  congr 1; ext; exact Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt hle)

/-- `MeasureTheory.prefixMarginal` of a probability measure is a probability measure. -/
instance isProbabilityMeasure_prefixMarginal {N l : ℕ} [NeZero N] {X : Type*} [MeasurableSpace X]
    (μ : Measure (Fin N → X)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (prefixMarginal N l μ) :=
  (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _).aemeasurable).2 inferInstance

/-- The `l`-fold i.i.d. mixture induced by the empirical law of `μ : Measure (Fin N → X)` in
`TauCeti.WassersteinSpace 2 X`. -/
def empiricalMixture (N l : ℕ) [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (μ : Measure (Fin N → X)) : Measure (Fin l → X) :=
  (μ.map (empiricalMeasureToWassersteinSpace 2)).bind
    fun ρ ↦ Measure.pi fun _ : Fin l ↦ ((ρ : ProbabilityMeasure X) : Measure X)

/-- Definitional equation for `MeasureTheory.empiricalMixture`. -/
theorem empiricalMixture_def (N l : ℕ) [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (μ : Measure (Fin N → X)) :
    empiricalMixture N l μ =
      (μ.map (empiricalMeasureToWassersteinSpace 2)).bind
        fun ρ ↦ Measure.pi fun _ : Fin l ↦ ((ρ : ProbabilityMeasure X) : Measure X) :=
  rfl

/-- Measurability of the `l`-fold product measure map on `TauCeti.WassersteinSpace p X`. -/
theorem measurable_pi_toMeasure_wassersteinSpace {p : ℝ≥0∞} {l : ℕ} {X : Type*}
    [MeasurableSpace X] [PseudoEMetricSpace X] :
    Measurable (fun ρ : TauCeti.WassersteinSpace p X ↦
      Measure.pi fun _ : Fin l ↦ ((ρ : ProbabilityMeasure X) : Measure X)) := by
  rw [show (fun ρ : TauCeti.WassersteinSpace p X ↦
      Measure.pi fun _ : Fin l ↦ ((ρ : ProbabilityMeasure X) : Measure X)) =
    fun ρ : TauCeti.WassersteinSpace p X ↦
      (ProbabilityMeasure.pi fun _ : Fin l ↦ (ρ : ProbabilityMeasure X)).toMeasure by
    ext ρ; rw [ProbabilityMeasure.toMeasure_pi]]
  exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure _
    TauCeti.WassersteinSpace.measurable_toProbabilityMeasure

private theorem empiricalMixture_eq_sampleWithReplacement {N l : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (μ : Measure (Fin N → X)) [IsProbabilityMeasure μ] :
    empiricalMixture N l μ = TauCeti.Probability.sampleWithReplacement (ι := Fin l) μ := by
  rw [TauCeti.Probability.sampleWithReplacement_eq_bind_pi_empiricalMeasureOfFintype,
    empiricalMixture_def, Measure.bind_map
    (measurable_empiricalMeasureToWassersteinSpace 2).aemeasurable
    measurable_pi_toMeasure_wassersteinSpace.aemeasurable]
  refine Measure.bind_congr_right (.of_forall fun x ↦ ?_)
  dsimp only; rw [coe_empiricalMeasureToWassersteinSpace, ProbabilityMeasure.toMeasure_pi]

/-- `MeasureTheory.empiricalMixture` of a probability measure is a probability measure. -/
instance isProbabilityMeasure_empiricalMixture {N l : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (μ : Measure (Fin N → X)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (empiricalMixture N l μ) := by
  rw [empiricalMixture_eq_sampleWithReplacement]
  exact TauCeti.Probability.isProbabilityMeasure_sampleWithReplacement μ

/-- Eventwise Diaconis–Freedman bound between the `l`-marginal and the empirical-product
mixture of a symmetric measure `μ` on `Fin N → X` (`l ≤ N`). -/
theorem prefixMarginal_le_empiricalMixture_add {N l : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
    {μ : Measure (Fin N → X)} [IsProbabilityMeasure μ] (hμ : IsSymmetricMeasure μ)
    (hle : l ≤ N) {A : Set (Fin l → X)} (hA : MeasurableSet A) :
    prefixMarginal N l μ A ≤ empiricalMixture N l μ A + (l.choose 2 : ℝ≥0∞) / N ∧
      empiricalMixture N l μ A ≤ prefixMarginal N l μ A + (l.choose 2 : ℝ≥0∞) / N := by
  let _ := hA
  let Y : ℕ → (Fin N → X) → X :=
    fun k x ↦ x ⟨k % N, Nat.mod_lt k (Nat.pos_of_ne_zero (NeZero.ne N))⟩
  have hY : ∀ i : Fin N, AEMeasurable (Y i.val) μ := fun _ ↦ (measurable_pi_apply _).aemeasurable
  have hpref_N : TauCeti.Probability.prefixLaw μ Y N = μ := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      show (fun (x : Fin N → X) (i : Fin N) ↦ Y i.val x) = id by
        ext x i; simp [Y, Nat.mod_eq_of_lt i.isLt], Measure.map_id]
  have hpref_l : TauCeti.Probability.prefixLaw μ Y l = prefixMarginal N l μ := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]; rfl
  have hdf := (hμ.exchangeableAt (NeZero.ne N)).finiteDeFinetti hle hY A
  rwa [hpref_l, hpref_N, ← empiricalMixture_eq_sampleWithReplacement] at hdf

/-- Total-variation Diaconis–Freedman bound between `prefixMarginal N l μ` and
`empiricalMixture N l μ` (`l ≤ N`). -/
theorem etvDist_prefixMarginal_empiricalMixture_le {N l : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [OpensMeasurableSpace X]
    {μ : Measure (Fin N → X)} [IsProbabilityMeasure μ] (hμ : IsSymmetricMeasure μ)
    (hle : l ≤ N) :
    etvDist (prefixMarginal N l μ) (empiricalMixture N l μ) ≤
      2 * ((l.choose 2 : ℝ≥0∞) / N) := by
  rw [two_mul]
  exact etvDist_le_of_forall_le_add
    (fun _ hA ↦ (prefixMarginal_le_empiricalMixture_add hμ hle hA).1)
    (fun _ hA ↦ (prefixMarginal_le_empiricalMixture_add hμ hle hA).2)

private theorem integral_empiricalMixture_eq {N l : ℕ} [NeZero N] {X : Type*}
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure (Fin N → X)} [IsProbabilityMeasure μ] (φ : (Fin l → X) →ᵇ ℝ) :
    ∫ z : Fin l → X, φ z ∂(empiricalMixture N l μ) =
      ∫ ρ : TauCeti.WassersteinSpace 2 X,
        (∫ z : Fin l → X, φ z
          ∂(Measure.pi fun _ : Fin l ↦ ((ρ : ProbabilityMeasure X) : Measure X)))
        ∂(μ.map (empiricalMeasureToWassersteinSpace 2)) := by
  have hint : Integrable φ (empiricalMixture N l μ) := φ.integrable _
  rw [empiricalMixture_def] at hint ⊢
  exact Measure.integral_bind measurable_pi_toMeasure_wassersteinSpace.aemeasurable hint

/-- **Diaconis–Freedman cylindrical vs. empirical-product sampling bound (nonnegative test
functions)**: for a symmetric probability measure `μ` on `Fin N → X`, `l ≤ N`, and any
nonnegative bounded continuous `φ : (Fin l → X) →ᵇ ℝ`, the `l`-marginal integral and the
empirical-product mixture integral differ by at most `(C(l, 2) / N) * ‖φ‖`. -/
theorem abs_integral_prefixMarginal_sub_empiricalMixture_le_of_nonneg {N l : ℕ} [NeZero N]
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure (Fin N → X)} [IsProbabilityMeasure μ] (hμ : IsSymmetricMeasure μ)
    (hle : l ≤ N) (φ : (Fin l → X) →ᵇ ℝ) (hφ : ∀ z, 0 ≤ φ z) :
    |∫ z : Fin l → X, φ z ∂(prefixMarginal N l μ) -
        ∫ ρ : TauCeti.WassersteinSpace 2 X,
          (∫ z : Fin l → X, φ z ∂(Measure.pi fun _ : Fin l ↦
            ((ρ : ProbabilityMeasure X) : Measure X)))
          ∂(μ.map (empiricalMeasureToWassersteinSpace 2))| ≤
      ((l.choose 2 : ℝ) / N) * ‖φ‖ := by
  rw [← integral_empiricalMixture_eq φ]
  set P := prefixMarginal N l μ
  set Q := empiricalMixture N l μ
  rw [(φ.integrable P).integral_eq_integral_Ioc_meas_le (ae_of_all _ hφ)
      (ae_of_all _ fun z ↦ (le_abs_self (φ z)).trans (φ.norm_coe_le_norm z)),
    (φ.integrable Q).integral_eq_integral_Ioc_meas_le (ae_of_all _ hφ)
      (ae_of_all _ fun z ↦ (le_abs_self (φ z)).trans (φ.norm_coe_le_norm z))]
  have hi : ∀ R : Measure (Fin l → X), [IsProbabilityMeasure R] →
      IntegrableOn (fun t : ℝ ↦ R.real {z | t ≤ φ z}) (Set.Ioc 0 ‖φ‖) := fun R _ ↦ by
    have hanti : Antitone (fun t : ℝ ↦ R.real {z | t ≤ φ z}) :=
      fun _ _ hst ↦ measureReal_mono fun _ hz ↦ hst.trans hz
    exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      hanti.measurable.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [← integral_sub (hi P) (hi Q)]
  have hdiv_ne : (l.choose 2 : ℝ≥0∞) / N ≠ ∞ :=
    ENNReal.div_ne_top (by simp) (Nat.cast_ne_zero.2 (NeZero.ne N))
  have hpt : ∀ t : ℝ, |P.real {z | t ≤ φ z} - Q.real {z | t ≤ φ z}| ≤ (l.choose 2 : ℝ) / N := by
    intro t
    have hdf := prefixMarginal_le_empiricalMixture_add hμ hle
      (measurableSet_le measurable_const φ.continuous.measurable) (A := {z | t ≤ φ z})
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hdiv_ne⟩) hdf.1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, hdiv_ne⟩) hdf.2
    rw [ENNReal.toReal_add (measure_ne_top _ _) hdiv_ne,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h1 h2
    simp only [Measure.real] at *; exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  calc
    |∫ t in Set.Ioc 0 ‖φ‖, (P.real {z | t ≤ φ z} - Q.real {z | t ≤ φ z})|
        ≤ ∫ t in Set.Ioc 0 ‖φ‖, |P.real {z | t ≤ φ z} - Q.real {z | t ≤ φ z}| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t ↦ P.real {z | t ≤ φ z} - Q.real {z | t ≤ φ z})
    _ ≤ ∫ _ in Set.Ioc 0 ‖φ‖, ((l.choose 2 : ℝ) / N) :=
          setIntegral_mono_on ((hi P).sub (hi Q)).norm (integrableOn_const (hs := by simp))
            measurableSet_Ioc fun t _ ↦ hpt t
    _ = ((l.choose 2 : ℝ) / N) * ‖φ‖ := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (norm_nonneg φ),
            sub_zero, mul_comm]

/-- **Diaconis–Freedman cylindrical vs. empirical-product sampling bound (general bounded
continuous functions)**: for a symmetric probability measure `μ` on `Fin N → X`, `l ≤ N`, and any
`φ : (Fin l → X) →ᵇ ℝ`,
`|∫ φ dρ^N_l - ∫ (∫ φ dμ^{⊗ l}) d\hat{ρ}^N(μ)| ≤ (2 * C(l, 2) / N) * ‖φ‖ ≤ (l^2 / N) * ‖φ‖`. -/
theorem abs_integral_prefixMarginal_sub_empiricalMixture_le {N l : ℕ} [NeZero N]
    {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [PolishSpace X]
    {μ : Measure (Fin N → X)} [IsProbabilityMeasure μ] (hμ : IsSymmetricMeasure μ)
    (hle : l ≤ N) (φ : (Fin l → X) →ᵇ ℝ) :
    |∫ z : Fin l → X, φ z ∂(prefixMarginal N l μ) -
        ∫ ρ : TauCeti.WassersteinSpace 2 X,
          (∫ z : Fin l → X, φ z ∂(Measure.pi fun _ : Fin l ↦
            ((ρ : ProbabilityMeasure X) : Measure X)))
          ∂(μ.map (empiricalMeasureToWassersteinSpace 2))| ≤
      (2 * (l.choose 2 : ℝ) / N) * ‖φ‖ ∧
      (2 * (l.choose 2 : ℝ) / N) * ‖φ‖ ≤ ((l : ℝ) ^ 2 / N) * ‖φ‖ := by
  have : SeparableSpace (TauCeti.WassersteinSpace 2 X) :=
    TauCeti.WassersteinSpace.separableSpace ENNReal.ofNat_ne_top
  have : BorelSpace (TauCeti.WassersteinSpace 2 X) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
  let ψ : (Fin l → X) →ᵇ ℝ := φ + BoundedContinuousFunction.const (Fin l → X) ‖φ‖
  have hψ_apply : ∀ z, ψ z = φ z + ‖φ‖ := fun _ ↦ rfl
  have hψ_nonneg : ∀ z, 0 ≤ ψ z := fun z ↦ by
    have := neg_le_of_abs_le (φ.norm_coe_le_norm z); rw [hψ_apply]; linarith
  have hψ_norm : ‖ψ‖ ≤ 2 * ‖φ‖ :=
    (norm_add_le _ _).trans ((add_le_add le_rfl
      ((BoundedContinuousFunction.norm_const_le ‖φ‖).trans_eq
        (Real.norm_of_nonneg (norm_nonneg φ)))).trans_eq (by ring))
  have hsub :
      ∫ z : Fin l → X, φ z ∂(prefixMarginal N l μ) -
          ∫ ρ : TauCeti.WassersteinSpace 2 X,
            (∫ z : Fin l → X, φ z ∂(Measure.pi fun _ : Fin l ↦
              ((ρ : ProbabilityMeasure X) : Measure X)))
            ∂(μ.map (empiricalMeasureToWassersteinSpace 2)) =
        ∫ z : Fin l → X, ψ z ∂(prefixMarginal N l μ) -
          ∫ ρ : TauCeti.WassersteinSpace 2 X,
            (∫ z : Fin l → X, ψ z ∂(Measure.pi fun _ : Fin l ↦
              ((ρ : ProbabilityMeasure X) : Measure X)))
            ∂(μ.map (empiricalMeasureToWassersteinSpace 2)) := by
    have : IsProbabilityMeasure (μ.map (empiricalMeasureToWassersteinSpace 2)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_empiricalMeasureToWassersteinSpace 2).aemeasurable).2 inferInstance
    have hP : ∫ z : Fin l → X, ψ z ∂(prefixMarginal N l μ) =
        (∫ z : Fin l → X, φ z ∂(prefixMarginal N l μ)) + ‖φ‖ := by
      simp_rw [hψ_apply]; rw [integral_add (φ.integrable _) (integrable_const _)]
      simp [probReal_univ]
    have hinner : ∀ ρ : TauCeti.WassersteinSpace 2 X,
        (∫ z : Fin l → X, ψ z ∂(Measure.pi fun _ : Fin l ↦
            ((ρ : ProbabilityMeasure X) : Measure X))) =
          (∫ z : Fin l → X, φ z ∂(Measure.pi fun _ : Fin l ↦
            ((ρ : ProbabilityMeasure X) : Measure X))) + ‖φ‖ := fun ρ ↦ by
      simp_rw [hψ_apply]; rw [integral_add (φ.integrable _) (integrable_const _)]
      simp [probReal_univ]
    have hint_in : Integrable (fun ρ : TauCeti.WassersteinSpace 2 X ↦
        ∫ z : Fin l → X, φ z ∂(Measure.pi fun _ : Fin l ↦
          ((ρ : ProbabilityMeasure X) : Measure X)))
        (μ.map (empiricalMeasureToWassersteinSpace 2)) := by
      refine Integrable.of_bound ?_ ‖φ‖ (ae_of_all _ fun ρ ↦ ?_)
      · have hcont : Continuous fun ρ : TauCeti.WassersteinSpace 2 X ↦
            ∫ z : Fin l → X, φ z ∂((ProbabilityMeasure.pi fun _ : Fin l ↦
              (ρ : ProbabilityMeasure X)) : Measure (Fin l → X)) :=
          (ProbabilityMeasure.continuous_integral φ).comp
            (ProbabilityMeasure.continuous_pi.comp
              (continuous_pi fun _ ↦ TauCeti.WassersteinSpace.continuous_toProbabilityMeasure))
        simpa [ProbabilityMeasure.toMeasure_pi] using hcont.aestronglyMeasurable
      · exact φ.norm_integral_le_norm (μ :=
          Measure.pi fun _ : Fin l ↦ ((ρ : ProbabilityMeasure X) : Measure X))
    simp_rw [hinner]; rw [hP, integral_add hint_in (integrable_const _)]; simp [probReal_univ]
  refine ⟨?_, ?_⟩
  · rw [hsub]
    exact (abs_integral_prefixMarginal_sub_empiricalMixture_le_of_nonneg hμ hle ψ
      hψ_nonneg).trans ((mul_le_mul_of_nonneg_left hψ_norm (by positivity)).trans_eq (by ring))
  · have hchoose : 2 * l.choose 2 ≤ l ^ 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_le _ 2).trans (by simpa [sq] using Nat.mul_le_mul_left l (Nat.sub_le l 1))
    have hchooseR : (2 * (l.choose 2 : ℝ)) ≤ (l : ℝ) ^ 2 := by exact_mod_cast hchoose
    gcongr

/-- Uniform `(2 + δ)`-moment implies finite `2`-moment of the empirical law in
`TauCeti.WassersteinSpace 2 (TauCeti.WassersteinSpace 2 X)`. -/
theorem hasFiniteMoment_two_empiricalLaw_of_lintegral_rpow_le {N : ℕ} [NeZero N]
    {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X]
    {μ : Measure (Fin N → X)} [IsProbabilityMeasure μ] (hμ : IsSymmetricMeasure μ)
    {x₀ : X} {γ : ℝ} (hγ : 2 ≤ γ) {C : ℝ≥0}
    (hmom : ∫⁻ x : X, edist x x₀ ^ γ ∂(μ.map fun z ↦ z ⟨0, NeZero.pos N⟩) ≤ C) :
    TauCeti.HasFiniteMoment 2 (μ.map (empiricalMeasureToWassersteinSpace 2)) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  have : SeparableSpace (TauCeti.WassersteinSpace 2 X) := separableSpace_wassersteinTwo
  have : BorelSpace (TauCeti.WassersteinSpace 2 X) := borelSpace_wassersteinTwo
  refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
    (diracWassersteinSpace 2 x₀) _).2 ?_
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have h2_le : ∫⁻ x : X, edist x x₀ ^ 2 ∂(μ.map fun z ↦ z ⟨0, NeZero.pos N⟩) ≤ 1 + C := by
    have hpt : ∀ x : X, edist x x₀ ^ 2 ≤ 1 + edist x x₀ ^ γ := fun x ↦ by
      by_cases hx : edist x x₀ ≤ 1
      · exact (pow_le_one₀ (by positivity) hx).trans (self_le_add_right _ _)
      · exact le_add_self.trans' (ENNReal.rpow_natCast _ 2 ▸
          ENNReal.rpow_le_rpow_of_exponent_le (not_le.1 hx).le hγ)
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact add_le_add le_rfl hmom
  simp_rw [edist_comm (diracWassersteinSpace 2 x₀) _, TauCeti.WassersteinSpace.edist_def,
    coe_diracWassersteinSpace,
    lintegral_edist_empiricalMeasureToWassersteinSpace_dirac_sq hμ x₀]
  exact (h2_le.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.coe_lt_top⟩)).ne

private theorem exists_radius_setLIntegral_sq_le_of_rpow_le {Z : Type*} [MeasurableSpace Z]
    [PseudoMetricSpace Z] [OpensMeasurableSpace Z] (z₀ : Z) {γ : ℝ} (hγ : 2 < γ) {C : ℝ≥0}
    {ι : Type*} {ν : ι → Measure Z}
    (hmom : ∀ i, ∫⁻ z : Z, edist z₀ z ^ γ ∂(ν i) ≤ C) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ≥0, ∀ i, ∫⁻ z in {z | R ≤ nnDist z₀ z}, edist z₀ z ^ 2 ∂(ν i) ≤ ε := by
  by_cases hεtop : ε = ⊤
  · subst hεtop; exact ⟨0, fun _ ↦ le_top⟩
  have hγpos : 0 < γ - 2 := sub_pos.2 hγ
  let δ : ℝ := min ε.toReal 1
  have hδpos : 0 < δ := lt_min (ENNReal.toReal_pos hε.ne' hεtop) one_pos
  let Rreal : ℝ := max 1 (((C : ℝ) / δ) ^ (1 / (γ - 2)))
  have hRpos : 0 < Rreal := lt_of_lt_of_le one_pos (le_max_left _ _)
  let Rnn : ℝ≥0 := Rreal.toNNReal; refine ⟨Rnn, fun i ↦ ?_⟩
  have hR_pow : (C : ℝ) ≤ Rreal ^ (γ - 2) * δ := by
    have hpow := Real.rpow_le_rpow (by positivity)
      (le_max_right 1 (((C : ℝ) / δ) ^ (1 / (γ - 2)))) hγpos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγpos.ne', Real.rpow_one] at hpow
    exact (div_le_iff₀ hδpos).1 hpow
  have hR_enn : (C : ℝ≥0∞) ≤ (Rnn : ℝ≥0∞) ^ (γ - 2) * ε := by
    have hc : (C : ℝ≥0∞) ≤ ENNReal.ofReal (Rreal ^ (γ - 2) * δ) := by
      simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hR_pow
    refine hc.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hRpos.le hγpos.le,
      ← Real.coe_toNNReal _ hRpos.le, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
      ENNReal.ofReal_toReal_le) _
  have hR_nn_pos : (0 : ℝ≥0∞) < (Rnn : ℝ≥0∞) := by exact_mod_cast Real.toNNReal_pos.2 hRpos
  have hRpow_ne0 : (Rnn : ℝ≥0∞) ^ (γ - 2) ≠ 0 :=
    (ENNReal.rpow_pos hR_nn_pos ENNReal.coe_ne_top).ne'
  have hRpow_top : (Rnn : ℝ≥0∞) ^ (γ - 2) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hγpos.le ENNReal.coe_ne_top
  have hm_set : MeasurableSet {z : Z | Rnn ≤ nnDist z₀ z} :=
    measurableSet_le measurable_const (continuous_const.nnDist continuous_id).measurable
  have hmarkov : (Rnn : ℝ≥0∞) ^ (γ - 2) *
      ∫⁻ z in {z | Rnn ≤ nnDist z₀ z}, edist z₀ z ^ 2 ∂(ν i) ≤ ∫⁻ z : Z, edist z₀ z ^ γ ∂(ν i) := by
    rw [← lintegral_const_mul' _ _ hRpow_top]
    refine (setLIntegral_mono_ae' hm_set (ae_of_all _ fun z hz ↦ ?_)).trans
      (setLIntegral_le_lintegral _ _)
    have hRz : (Rnn : ℝ≥0∞) ≤ edist z₀ z := eDist_nnDist z₀ z ▸ ENNReal.coe_le_coe.2 hz
    refine (by gcongr : (Rnn : ℝ≥0∞) ^ (γ - 2) * edist z₀ z ^ 2 ≤
      edist z₀ z ^ (γ - 2) * edist z₀ z ^ 2).trans_eq ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ (hR_nn_pos.trans_le hRz).ne'
      (eDist_nnDist z₀ z ▸ ENNReal.coe_ne_top)]; congr 1; ring
  exact (ENNReal.mul_le_mul_iff_right hRpow_ne0 hRpow_top).1
    (hmarkov.trans ((hmom i).trans hR_enn))

private theorem isTightMeasureSet_empiricalLaw_of_lintegral_rpow_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {M : ℕ → ℕ} [∀ n, NeZero (M n)]
    {ρ : ∀ n : ℕ, Measure (Fin (M n) → X)} [∀ n, IsProbabilityMeasure (ρ n)]
    (hρ : ∀ n, IsSymmetricMeasure (ρ n)) {x₀ : X} {γ : ℝ} (hγ : 2 < γ) {C : ℝ≥0}
    (hmom : ∀ n, ∫⁻ x, edist x x₀ ^ γ ∂((ρ n).map fun z ↦ z ⟨0, NeZero.pos (M n)⟩) ≤ C) :
    IsTightMeasureSet
      {((μ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
          Measure (TauCeti.WassersteinSpace 2 X)) |
        μ ∈ range fun n ↦
          have : IsProbabilityMeasure ((ρ n).map (empiricalMeasureToWassersteinSpace 2)) :=
            (Measure.isProbabilityMeasure_map_iff
              (measurable_empiricalMeasureToWassersteinSpace 2).aemeasurable).2 inferInstance
          ((ρ n).map (empiricalMeasureToWassersteinSpace 2)).toProbabilityMeasure} := by
  have : SeparableSpace (TauCeti.WassersteinSpace 2 X) := separableSpace_wassersteinTwo
  have : BorelSpace (TauCeti.WassersteinSpace 2 X) := borelSpace_wassersteinTwo
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ ?_
  have hmarg : ∀ n, ∫⁻ x : X, edist x₀ x ^ γ ∂((ρ n).map fun z ↦ z ⟨0, NeZero.pos (M n)⟩) ≤ C :=
    fun n ↦ by simpa only [edist_comm x₀] using hmom n
  have h2pos : (0 : ℝ≥0∞) < 2⁻¹ := by norm_num
  let η : ℕ → ℝ≥0∞ := fun k ↦ (2⁻¹ : ℝ≥0∞) ^ k
  have hηpos : ∀ k, 0 < η k := fun k ↦ ENNReal.pow_pos h2pos k
  choose r hr using fun k ↦ exists_radius_setLIntegral_sq_le_of_rpow_le x₀ hγ hmarg <|
    ENNReal.mul_pos (ENNReal.mul_pos hε.ne' (ENNReal.pow_pos h2pos (k + 1)).ne').ne' (hηpos k).ne'
  let S : Set (TauCeti.WassersteinSpace 2 X) := ⋂ k : ℕ,
    {ν | ∫⁻ y in {y | r k < nnDist x₀ y}, edist x₀ y ^ 2 ∂((ν : ProbabilityMeasure X) : Measure X)
      ≤ η k}
  have hS_closed : IsClosed S := isClosed_iInter fun k ↦ by
    refine LowerSemicontinuous.isClosed_preimage ?_ (η k)
    simpa only [Function.comp_def, ENNReal.rpow_two] using
      (TauCeti.lowerSemicontinuous_setLIntegral_edist_rpow (q := 2) x₀ (r k)).comp
        TauCeti.WassersteinSpace.continuous_toProbabilityMeasure
  have hS_compact : IsCompact S := by
    rw [← hS_closed.closure_eq]
    refine (TauCeti.WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le
      (p := 2) ENNReal.ofNat_ne_top x₀).2 fun ε' hε' ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k : ℕ, η k ≤ ε' :=
      ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)).eventually
        (ge_mem_nhds hε')).exists
    refine ⟨r k + 1, fun ν hν ↦ ?_⟩; simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    exact (lintegral_mono_set fun _ hy ↦ lt_of_lt_of_le (lt_add_one (r k)) hy).trans
      ((Set.mem_iInter.1 hν k).trans hk)
  refine ⟨S, hS_compact, ?_⟩
  rintro _ ⟨μ, ⟨n, rfl⟩, rfl⟩; dsimp only [Measure.coe_toProbabilityMeasure]
  rw [show Sᶜ = ⋃ k : ℕ, {ν : TauCeti.WassersteinSpace 2 X |
      η k < ∫⁻ y in {y | r k < nnDist x₀ y}, edist x₀ y ^ 2
        ∂((ν : ProbabilityMeasure X) : Measure X)} by ext ν; simp [S]]
  refine (measure_iUnion_le _).trans ?_
  have hterm : ∀ k : ℕ, ((ρ n).map (empiricalMeasureToWassersteinSpace 2))
      {ν : TauCeti.WassersteinSpace 2 X | η k < ∫⁻ y in {y | r k < nnDist x₀ y}, edist x₀ y ^ 2
        ∂((ν : ProbabilityMeasure X) : Measure X)} ≤ ε * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := fun k ↦ by
    have hU : IsOpen {y : X | r k < nnDist x₀ y} :=
      isOpen_lt continuous_const (continuous_const.nnDist continuous_id)
    let g : X → ℝ≥0∞ := {y | r k < nnDist x₀ y}.indicator (fun y ↦ edist x₀ y ^ 2)
    have hg_meas : Measurable g :=
      ((continuous_const.edist continuous_id).measurable.pow_const 2).indicator hU.measurableSet
    let f : TauCeti.WassersteinSpace 2 X → ℝ≥0∞ :=
      fun ν ↦ ∫⁻ y, g y ∂((ν : ProbabilityMeasure X) : Measure X)
    simp_rw [show ∀ ν : TauCeti.WassersteinSpace 2 X,
      ∫⁻ y in {y | r k < nnDist x₀ y}, edist x₀ y ^ 2 ∂((ν : ProbabilityMeasure X) : Measure X) =
        f ν from fun ν ↦ (lintegral_indicator hU.measurableSet _).symm]
    have hf_meas : Measurable f :=
      (Measure.measurable_lintegral hg_meas).comp measurable_wassersteinSpace_toMeasure
    have hmarkov : η k * ((ρ n).map (empiricalMeasureToWassersteinSpace 2)) {ν | η k < f ν} ≤
        ∫⁻ ν, f ν ∂((ρ n).map (empiricalMeasureToWassersteinSpace 2)) :=
      (mul_le_mul_right (measure_mono fun _ h ↦ le_of_lt (α := ℝ≥0∞) h) _).trans
        (mul_meas_ge_le_lintegral₀ hf_meas.aemeasurable _)
    have hint_eq : ∫⁻ ν, f ν ∂((ρ n).map (empiricalMeasureToWassersteinSpace 2)) =
        ∫⁻ y in {y | r k < nnDist x₀ y}, edist x₀ y ^ 2
          ∂((ρ n).map fun z ↦ z ⟨0, NeZero.pos (M n)⟩) := by
      rw [lintegral_map hf_meas (measurable_empiricalMeasureToWassersteinSpace 2)]
      simp_rw [show ∀ z : Fin (M n) → X, f (empiricalMeasureToWassersteinSpace 2 z) =
          ((M n : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (M n), g (z i) from fun z ↦ by
        dsimp [f]; rw [coe_empiricalMeasureToWassersteinSpace]
        simpa [Fintype.card_fin] using
          TauCeti.Probability.lintegral_empiricalMeasureOfFintype (x := z) hg_meas]
      rw [lintegral_empirical_average_eq_marginal (hρ n) hg_meas,
        lintegral_indicator hU.measurableSet]
    have hbound : η k * ((ρ n).map (empiricalMeasureToWassersteinSpace 2)) {ν | η k < f ν} ≤
        ε * (2⁻¹ : ℝ≥0∞) ^ (k + 1) * η k :=
      hmarkov.trans (hint_eq.symm ▸
        (lintegral_mono_set fun _ hy ↦ le_of_lt (α := ℝ≥0) hy).trans (hr k n))
    rw [mul_comm (ε * (2⁻¹ : ℝ≥0∞) ^ (k + 1)) (η k)] at hbound
    exact (ENNReal.mul_le_mul_iff_right (hηpos k).ne' (ENNReal.pow_ne_top (by simp))).1 hbound
  refine (tsum_le_tsum hterm).trans_eq ?_; simp_rw [pow_succ', ← mul_assoc]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

private theorem eq_of_forall_bind_pi_eq {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (Q₁ Q₂ : TauCeti.WassersteinSpace 2 (TauCeti.WassersteinSpace 2 X))
    (hmix : ∀ l : ℕ,
      (((Q₁ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
          Measure (TauCeti.WassersteinSpace 2 X)).bind
        fun ν ↦ Measure.pi fun _ : Fin l ↦ ((ν : ProbabilityMeasure X) : Measure X)) =
      (((Q₂ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
          Measure (TauCeti.WassersteinSpace 2 X)).bind
        fun ν ↦ Measure.pi fun _ : Fin l ↦ ((ν : ProbabilityMeasure X) : Measure X))) :
    Q₁ = Q₂ := by
  have : StandardBorelSpace X := standardBorel_of_polish
  have : BorelSpace (TauCeti.WassersteinSpace 2 X) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
  have : PolishSpace (TauCeti.WassersteinSpace 2 X) := polishSpace_wassersteinSpace_two
  let P₁ : Measure (ProbabilityMeasure X) :=
    ((Q₁ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
      Measure (TauCeti.WassersteinSpace 2 X)).map TauCeti.WassersteinSpace.toProbabilityMeasure
  let P₂ : Measure (ProbabilityMeasure X) :=
    ((Q₂ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
      Measure (TauCeti.WassersteinSpace 2 X)).map TauCeti.WassersteinSpace.toProbabilityMeasure
  have : IsProbabilityMeasure P₁ := (Measure.isProbabilityMeasure_map_iff
    TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.aemeasurable).2 inferInstance
  have hbind_pi : ∀ l : ℕ, (P₁.bind fun P ↦ Measure.pi fun _ : Fin l ↦ (P : Measure X)) =
      P₂.bind fun P ↦ Measure.pi fun _ : Fin l ↦ (P : Measure X) := fun l ↦ by
    have hmeasP : Measurable (fun P : ProbabilityMeasure X ↦
        Measure.pi fun _ : Fin l ↦ (P : Measure X)) := by
      rw [show (fun P : ProbabilityMeasure X ↦ Measure.pi fun _ : Fin l ↦ (P : Measure X)) =
          fun P ↦ (ProbabilityMeasure.pi fun _ : Fin l ↦ P).toMeasure by
        ext P; rw [ProbabilityMeasure.toMeasure_pi]]
      exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure id measurable_id
    rw [Measure.bind_map TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.aemeasurable
      hmeasP.aemeasurable, Measure.bind_map
      TauCeti.WassersteinSpace.measurable_toProbabilityMeasure.aemeasurable hmeasP.aemeasurable]
    exact hmix l
  have hbind_inf : (P₁.bind fun P ↦ Measure.infinitePi fun _ : ℕ ↦ (P : Measure X)) =
      P₂.bind fun P ↦ Measure.infinitePi fun _ : ℕ ↦ (P : Measure X) := by
    have : IsProbabilityMeasure (P₁.bind fun P ↦ Measure.infinitePi fun _ : ℕ ↦ (P : Measure X)) :=
      isProbabilityMeasure_bind TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable
        (ae_of_all _ fun _ ↦ inferInstance)
    refine TauCeti.Probability.measure_eq_of_prefixProj_map_eq fun l ↦ ?_
    have hproj : Measurable (TauCeti.Probability.prefixProj X l) :=
      TauCeti.Probability.measurable_prefixProj l
    rw [Measure.map_bind TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable
      hproj.aemeasurable, Measure.map_bind
      TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable hproj.aemeasurable]
    simp_rw [show ∀ P : ProbabilityMeasure X, (Measure.infinitePi fun _ : ℕ ↦ (P : Measure X)).map
        (TauCeti.Probability.prefixProj X l) = Measure.pi fun _ : Fin l ↦ (P : Measure X) from
      fun P ↦ (show TauCeti.Probability.prefixProj X l = fun x : ℕ → X ↦ fun i : Fin l ↦ x i by
        ext x i; simp) ▸ TauCeti.MeasureTheory.map_prefixProj_infinitePi_const P l]
    exact hbind_pi l
  exact TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective
    ((TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.measurableEmbedding
      TauCeti.WassersteinSpace.toProbabilityMeasure_injective).map_injective
        (TauCeti.MeasureTheory.Measure.ext_of_bind_infinitePi_eq hbind_inf)))

private theorem isCompact_closure_empiricalLaw_of_lintegral_rpow_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    {M : ℕ → ℕ} [∀ n, NeZero (M n)] {ρ : ∀ n : ℕ, Measure (Fin (M n) → X)}
    [∀ n, IsProbabilityMeasure (ρ n)] (hρ : ∀ n, IsSymmetricMeasure (ρ n))
    {x₀ : X} {γ : ℝ} (hγ : 2 < γ) {C : ℝ≥0}
    (hmom : ∀ n, ∫⁻ x, edist x x₀ ^ γ ∂((ρ n).map fun z ↦ z ⟨0, NeZero.pos (M n)⟩) ≤ C) :
    have : StandardBorelSpace X := standardBorel_of_polish
    have : BorelSpace (TauCeti.WassersteinSpace 2 X) :=
      TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
    have : SeparableSpace (TauCeti.WassersteinSpace 2 X) :=
      TauCeti.WassersteinSpace.separableSpace ENNReal.ofNat_ne_top
    have : SecondCountableTopology (TauCeti.WassersteinSpace 2 X) :=
      UniformSpace.secondCountable_of_separable _
    IsCompact (closure (range fun n ↦
      have : IsProbabilityMeasure ((ρ n).map (empiricalMeasureToWassersteinSpace 2)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_empiricalMeasureToWassersteinSpace 2).aemeasurable).2 inferInstance
      TauCeti.WassersteinSpace.mk
        ((ρ n).map (empiricalMeasureToWassersteinSpace 2)).toProbabilityMeasure
        (hasFiniteMoment_two_empiricalLaw_of_lintegral_rpow_le (hρ n) hγ.le (hmom n)))) := by
  intro hSBX hBorelY hSepY hSCY
  let Q' : ℕ → TauCeti.WassersteinSpace 2 (TauCeti.WassersteinSpace 2 X) := fun n ↦
    have : IsProbabilityMeasure ((ρ n).map (empiricalMeasureToWassersteinSpace 2)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_empiricalMeasureToWassersteinSpace 2).aemeasurable).2 inferInstance
    TauCeti.WassersteinSpace.mk
      ((ρ n).map (empiricalMeasureToWassersteinSpace 2)).toProbabilityMeasure
      (hasFiniteMoment_two_empiricalLaw_of_lintegral_rpow_le (hρ n) hγ.le (hmom n))
  have hmom_Y : ∀ n, ∫⁻ ν, edist (diracWassersteinSpace 2 x₀) ν ^ γ
      ∂(((Q' n : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
        Measure (TauCeti.WassersteinSpace 2 X))) ≤ C := fun n ↦ by
    rw [show ((Q' n : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
        Measure (TauCeti.WassersteinSpace 2 X)) =
      (ρ n).map (empiricalMeasureToWassersteinSpace 2) from
      congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)]
    simp_rw [edist_comm (diracWassersteinSpace 2 x₀) _, TauCeti.WassersteinSpace.edist_def,
      coe_diracWassersteinSpace]
    exact (lintegral_edist_empiricalMeasureToWassersteinSpace_dirac_rpow_le (hρ n) x₀ hγ.le).trans
      (hmom n)
  have hU2 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ μ ∈ range Q',
      ∫⁻ ν in {ν | R ≤ nnDist (diracWassersteinSpace 2 x₀) ν},
        edist (diracWassersteinSpace 2 x₀) ν ^ (2 : ℝ≥0∞).toReal
          ∂((μ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
            Measure (TauCeti.WassersteinSpace 2 X)) ≤ ε := fun ε hε ↦ by
    obtain ⟨R, hR⟩ :=
      exists_radius_setLIntegral_sq_le_of_rpow_le (diracWassersteinSpace 2 x₀) hγ hmom_Y hε
    exact ⟨R, by rintro _ ⟨n, rfl⟩; simpa [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hR n⟩
  have hTight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
          Measure (TauCeti.WassersteinSpace 2 X)) | μ ∈ range Q'} := by
    convert isTightMeasureSet_empiricalLaw_of_lintegral_rpow_le hρ hγ hmom using 1
    ext m; constructor <;> rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    · exact ⟨_, ⟨n, rfl⟩,
        congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _).symm⟩
    · exact ⟨Q' n, ⟨n, rfl⟩,
        congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)⟩
  open TauCeti.WassersteinSpace in
  exact (isCompact_closure_iff_isTightMeasureSet_and_exists_setLIntegral_edist_rpow_le
    (p := 2) ENNReal.ofNat_ne_top (diracWassersteinSpace 2 x₀)).2 ⟨hTight, hU2⟩

/-- **Metric vs. Cylindrical Convergence Equivalence**: for a sequence of symmetric `M(n)`-particle
probability measures `ρ n` (`M(n) → ∞`) on a proper metric Borel space `X` satisfying a uniform
`(2 + δ)`-moment bound (`γ > 2`), convergence of the empirical laws `ρ̂ₙ` to `Q_lim` in the
`2`-Wasserstein space `P₂(P₂(X))` is equivalent to weak convergence of every `l`-particle
marginal to `∫ μ^{⊗ l} dQ_lim(μ)`. -/
theorem tendsto_empiricalLaw_wassersteinSpace_iff_tendsto_marginal
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    {M : ℕ → ℕ} [∀ n, NeZero (M n)] (hM : Tendsto M atTop atTop)
    {ρ : ∀ n : ℕ, Measure (Fin (M n) → X)}
    [∀ n, IsProbabilityMeasure (ρ n)] (hρ : ∀ n, IsSymmetricMeasure (ρ n))
    {x₀ : X} {γ : ℝ} (hγ : 2 < γ) {C : ℝ≥0}
    (hmom : ∀ n, ∫⁻ x, edist x x₀ ^ γ ∂((ρ n).map fun z ↦ z ⟨0, NeZero.pos (M n)⟩) ≤ C)
    (Q_lim : TauCeti.WassersteinSpace 2 (TauCeti.WassersteinSpace 2 X)) :
    have : StandardBorelSpace X := standardBorel_of_polish
    have : BorelSpace (TauCeti.WassersteinSpace 2 X) :=
      TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
    have : SeparableSpace (TauCeti.WassersteinSpace 2 X) :=
      TauCeti.WassersteinSpace.separableSpace ENNReal.ofNat_ne_top
    have : SecondCountableTopology (TauCeti.WassersteinSpace 2 X) :=
      UniformSpace.secondCountable_of_separable _
    Tendsto (fun n ↦
        have : IsProbabilityMeasure ((ρ n).map (empiricalMeasureToWassersteinSpace 2)) :=
          (Measure.isProbabilityMeasure_map_iff
            (measurable_empiricalMeasureToWassersteinSpace 2).aemeasurable).2 inferInstance
        TauCeti.WassersteinSpace.mk
          ((ρ n).map (empiricalMeasureToWassersteinSpace 2)).toProbabilityMeasure
          (hasFiniteMoment_two_empiricalLaw_of_lintegral_rpow_le (hρ n) hγ.le (hmom n)))
      atTop (𝓝 Q_lim) ↔
      ∀ l : ℕ, Tendsto (fun n ↦ (prefixMarginal (M n) l (ρ n)).toProbabilityMeasure)
        atTop (𝓝 (
          have : IsProbabilityMeasure
              (((Q_lim : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
                  Measure (TauCeti.WassersteinSpace 2 X)).bind
                fun ν ↦ Measure.pi fun _ : Fin l ↦ ((ν : ProbabilityMeasure X) : Measure X)) :=
            isProbabilityMeasure_bind measurable_pi_toMeasure_wassersteinSpace.aemeasurable
              (ae_of_all _ fun _ ↦ inferInstance)
          (((Q_lim : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
              Measure (TauCeti.WassersteinSpace 2 X)).bind
            fun ν ↦ Measure.pi fun _ : Fin l ↦
              ((ν : ProbabilityMeasure X) : Measure X)).toProbabilityMeasure)) := by
  intro hSBX hBorelY hSepY hSCY
  set Q' : ℕ → TauCeti.WassersteinSpace 2 (TauCeti.WassersteinSpace 2 X) := fun n ↦
    have : IsProbabilityMeasure ((ρ n).map (empiricalMeasureToWassersteinSpace 2)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_empiricalMeasureToWassersteinSpace 2).aemeasurable).2 inferInstance
    TauCeti.WassersteinSpace.mk
      ((ρ n).map (empiricalMeasureToWassersteinSpace 2)).toProbabilityMeasure
      (hasFiniteMoment_two_empiricalLaw_of_lintegral_rpow_le (hρ n) hγ.le (hmom n))
  let mix : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X) → (l : ℕ) →
      ProbabilityMeasure (Fin l → X) := fun P l ↦
    have : IsProbabilityMeasure ((P : Measure (TauCeti.WassersteinSpace 2 X)).bind
        fun ν ↦ Measure.pi fun _ : Fin l ↦ ((ν : ProbabilityMeasure X) : Measure X)) :=
      isProbabilityMeasure_bind measurable_pi_toMeasure_wassersteinSpace.aemeasurable
        (ae_of_all _ fun _ ↦ inferInstance)
    ((P : Measure (TauCeti.WassersteinSpace 2 X)).bind fun ν ↦ Measure.pi fun _ : Fin l ↦
      ((ν : ProbabilityMeasure X) : Measure X)).toProbabilityMeasure
  let g_cyl : (l : ℕ) → ((Fin l → X) →ᵇ ℝ) → (TauCeti.WassersteinSpace 2 X →ᵇ ℝ) := fun l φ ↦
    ⟨⟨fun ν ↦ ∫ z : Fin l → X, φ z
        ∂(Measure.pi fun _ : Fin l ↦ ((ν : ProbabilityMeasure X) : Measure X)),
      by
        simpa [Function.comp_def, ProbabilityMeasure.toMeasure_pi] using
          (ProbabilityMeasure.continuous_integral φ).comp
            (ProbabilityMeasure.continuous_pi.comp
              (continuous_pi fun _ ↦ TauCeti.WassersteinSpace.continuous_toProbabilityMeasure))⟩,
      2 * ‖φ‖, fun ν₁ ν₂ ↦ by
        have h1 := φ.norm_integral_le_norm (μ :=
          Measure.pi fun _ : Fin l ↦ ((ν₁ : ProbabilityMeasure X) : Measure X))
        have h2 := φ.norm_integral_le_norm (μ :=
          Measure.pi fun _ : Fin l ↦ ((ν₂ : ProbabilityMeasure X) : Measure X))
        rw [Real.norm_eq_abs] at h1 h2; dsimp only; rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by linarith)⟩
  have hmix_int : ∀ (P : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) (l : ℕ)
      (φ : (Fin l → X) →ᵇ ℝ), ∫ z : Fin l → X, φ z ∂(mix P l : Measure (Fin l → X)) =
        ∫ ν, g_cyl l φ ν ∂(P : Measure (TauCeti.WassersteinSpace 2 X)) := fun P l φ ↦ by
    have : IsProbabilityMeasure ((P : Measure (TauCeti.WassersteinSpace 2 X)).bind
        fun ν ↦ Measure.pi fun _ : Fin l ↦ ((ν : ProbabilityMeasure X) : Measure X)) :=
      isProbabilityMeasure_bind measurable_pi_toMeasure_wassersteinSpace.aemeasurable
        (ae_of_all _ fun _ ↦ inferInstance)
    rw [Measure.coe_toProbabilityMeasure]
    exact Measure.integral_bind measurable_pi_toMeasure_wassersteinSpace.aemeasurable
      (φ.integrable _)
  have hQ'coe : ∀ n, ((Q' n : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
      Measure (TauCeti.WassersteinSpace 2 X)) =
        (ρ n).map (empiricalMeasureToWassersteinSpace 2) := fun n ↦
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have hdiff_zero : ∀ (l : ℕ) (φ : (Fin l → X) →ᵇ ℝ), Tendsto (fun n ↦
      (∫ z : Fin l → X, φ z ∂(prefixMarginal (M n) l (ρ n))) -
        ∫ ν, g_cyl l φ ν ∂((Q' n : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) :
          Measure (TauCeti.WassersteinSpace 2 X))) atTop (𝓝 0) := fun l φ ↦ by
    refine tendsto_zero_iff_norm_tendsto_zero.2 <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using ((tendsto_const_nhds (x := (l : ℝ) ^ 2)).div_atTop
          (tendsto_natCast_atTop_atTop.comp hM)).mul_const ‖φ‖)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hM.eventually (eventually_ge_atTop l)] with n hln
    rw [Real.norm_eq_abs, hQ'coe n]
    exact (abs_integral_prefixMarginal_sub_empiricalMixture_le (hρ n) hln φ).1.trans
      (abs_integral_prefixMarginal_sub_empiricalMixture_le (hρ n) hln φ).2
  constructor
  · intro hQ l
    have hQ_weak := (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto Q_lim).comp hQ
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ ↦ ?_
    have hcyl := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ_weak) (g_cyl l φ)
    rw [← hmix_int (Q_lim : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) l φ] at hcyl
    have hsum := hcyl.add (hdiff_zero l φ); rw [add_zero] at hsum
    exact hsum.congr fun n ↦ by
      simp only [Function.comp_apply, Measure.coe_toProbabilityMeasure]; ring
  · intro hmarg
    have hCompact : IsCompact (closure (range Q')) :=
      isCompact_closure_empiricalLaw_of_lintegral_rpow_le hρ hγ hmom
    rw [tendsto_nhds]; intro V hV_open hQ_limV; by_contra hnot
    have hne : NeBot (atTop ⊓ 𝓟 {n | Q' n ∉ V}) := by
      rw [inf_principal_neBot_iff]; intro s hs
      obtain ⟨N₀, hN₀⟩ := Filter.mem_atTop_sets.1 hs; by_contra hdisj
      exact hnot (Filter.mem_atTop_sets.2 ⟨N₀, fun n hn ↦
        by_contra fun hnV ↦ hdisj ⟨n, hN₀ n hn, hnV⟩⟩)
    let U : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {n | Q' n ∉ V})
    have hU_le : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
    have hU_nV : {n | Q' n ∉ V} ∈ U :=
      ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self _)
    obtain ⟨Qlim, -, hQlim⟩ := hCompact.ultrafilter_le_nhds (U.map Q') (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact Filter.univ_mem' fun n ↦ subset_closure (mem_range_self n))
    have hQlim_weak :=
      (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto Qlim).comp hQlim
    have hmix_eq : ∀ l : ℕ,
        ((mix (Qlim : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) l :
            ProbabilityMeasure (Fin l → X)) : Measure (Fin l → X)) =
          ((mix (Q_lim : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) l :
            ProbabilityMeasure (Fin l → X)) : Measure (Fin l → X)) := fun l ↦ by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
      have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQlim_weak) (g_cyl l φ)
      rw [← hmix_int] at h1
      have h2 : Tendsto (fun n ↦ ∫ z, φ z ∂(prefixMarginal (M n) l (ρ n)))
          U (𝓝 (∫ z, φ z ∂(mix (Q_lim : ProbabilityMeasure (TauCeti.WassersteinSpace 2 X)) l :
            Measure (Fin l → X)))) := by
        simpa [mix, Measure.coe_toProbabilityMeasure] using
          ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (hmarg l)) φ).mono_left hU_le
      have hsub := h2.sub ((hdiff_zero l φ).mono_left hU_le); rw [sub_zero] at hsub
      exact tendsto_nhds_unique h1 (hsub.congr fun _ ↦ by simp only [Function.comp_apply]; ring)
    have hUV : {n | Q' n ∈ V} ∈ U :=
      hQlim (hV_open.mem_nhds (eq_of_forall_bind_pi_eq Qlim Q_lim hmix_eq ▸ hQ_limV))
    have hempty : (∅ : Set ℕ) ∈ (U : Filter ℕ) := by
      convert Filter.inter_mem hUV hU_nV; ext n; simp
    exact Filter.empty_notMem (U : Filter ℕ) hempty

end MomentsAndDiaconisFreedman

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private theorem perm_finTwo_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  rcases h01 (σ 0) with h0 | h0 <;> [left; right] <;> ext i <;> fin_cases i
  · simp [h0]
  · exact (h01 (σ 1)).elim (fun h1 ↦ absurd (σ.injective (h1.trans h0.symm)) (by decide))
      fun h1 ↦ by simp [h1]
  · simp [h0]
  · exact (h01 (σ 1)).elim (fun h1 ↦ by simp [h1])
      fun h1 ↦ absurd (σ.injective (h1.trans h0.symm)) (by decide)

private theorem isSymmetricMeasure_finTwo_swap_pair :
    IsSymmetricMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (![0, 1] : Fin 2 → ℝ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (![1, 0] : Fin 2 → ℝ)) := by
  intro σ; have hperm := measurable_perm (N := 2) (X := ℝ) σ
  rw [Measure.map_add _ _ hperm, Measure.map_smul _ hperm.aemeasurable,
    Measure.map_smul _ hperm.aemeasurable, Measure.map_dirac' hperm, Measure.map_dirac' hperm]
  rcases perm_finTwo_eq_one_or_swap σ with rfl | rfl
  · rfl
  · rw [show (fun i : Fin 2 ↦ (![0, 1] : Fin 2 → ℝ) (Equiv.swap 0 1 i)) = ![1, 0] by
        ext i; fin_cases i <;> rfl,
      show (fun i : Fin 2 ↦ (![1, 0] : Fin 2 → ℝ) (Equiv.swap 0 1 i)) = ![0, 1] by
        ext i; fin_cases i <;> rfl, add_comm]

/-- Non-vacuity witness: there exists a genuinely coupled (non-product) symmetric probability
measure on `Fin 2 → ℝ`. -/
theorem exists_isSymmetricMeasure_finTwo :
    ∃ μ : Measure (Fin 2 → ℝ), IsProbabilityMeasure μ ∧ IsSymmetricMeasure μ ∧
      μ ≠ Measure.pi fun i : Fin 2 ↦ μ.map fun x ↦ x i := by
  let x₀ : Fin 2 → ℝ := ![0, 1]; let x₁ : Fin 2 → ℝ := ![1, 0]
  let μ : Measure (Fin 2 → ℝ) := (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  refine ⟨μ, hprob, isSymmetricMeasure_finTwo_swap_pair, fun hpi ↦ ?_⟩
  have _ : ∀ i : Fin 2, IsFiniteMeasure (μ.map fun x ↦ x i) :=
    fun _ ↦ Measure.isFiniteMeasure_map _ _
  let z : Fin 2 → ℝ := ![0, 0]
  have hz0 : z ≠ x₀ := fun h ↦ by have := congrFun h 1; simp [z, x₀] at this
  have hz1 : z ≠ x₁ := fun h ↦ by have := congrFun h 0; simp [z, x₁] at this
  have hmarg : ∀ i : Fin 2, (μ.map fun x ↦ x i) {0} = (2⁻¹ : ℝ≥0∞) := fun i ↦ by
    rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 0)]
    fin_cases i <;> simp [μ, Set.mem_preimage, show x₀ 0 = 0 from rfl, show x₁ 0 = 1 from rfl,
      show x₀ 1 = 1 from rfl, show x₁ 1 = 0 from rfl]
  have hset : ({z} : Set (Fin 2 → ℝ)) = Set.univ.pi fun _ : Fin 2 ↦ {0} := by
    ext y; simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_true_left, funext_iff]
    exact ⟨fun hy i ↦ by fin_cases i <;> simp [hy, z],
      fun hy i ↦ by fin_cases i <;> simp [hy 0, hy 1, z]⟩
  have hval := congrArg (fun m : Measure (Fin 2 → ℝ) ↦ m {z}) hpi
  rw [show μ {z} = 0 by simp [μ, hz0, hz1], hset, Measure.pi_pi] at hval
  simp only [Fin.prod_univ_two, hmarg] at hval
  exact (ENNReal.mul_pos (by norm_num) (by norm_num)).ne' hval.symm

/-- Non-tautology witness: there exists a non-symmetric probability measure on `Fin 2 → ℝ`. -/
theorem exists_not_isSymmetricMeasure_finTwo :
    ∃ μ : Measure (Fin 2 → ℝ), IsProbabilityMeasure μ ∧ ¬ IsSymmetricMeasure μ := by
  let x₀ : Fin 2 → ℝ := ![0, 1]; let μ : Measure (Fin 2 → ℝ) := Measure.dirac x₀
  refine ⟨μ, inferInstance, fun hsym ↦ ?_⟩
  have hperm := hsym (Equiv.swap 0 1)
  rw [Measure.map_dirac' (measurable_perm (Equiv.swap 0 1)),
    show (fun i : Fin 2 ↦ x₀ (Equiv.swap 0 1 i)) = ![1, 0] by ext i; fin_cases i <;> rfl] at hperm
  have hval := congrArg (fun m : Measure (Fin 2 → ℝ) ↦ m {x₀}) hperm
  have hne : (![1, 0] : Fin 2 → ℝ) ≠ x₀ := fun h ↦ by have := congrFun h 0; simp [x₀] at this
  simp [μ, hne] at hval

/-- `N = 2` tensorized Hauray–Mischler evaluation witness on `Fin 2 → ℝ`. -/
theorem scaledWassersteinEDist_finTwo_tensorized_witness :
    let μ := Measure.pi fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)
    let ν := Measure.pi fun _ : Fin 2 ↦ Measure.dirac (3 : ℝ)
    scaledWassersteinEDist 2 μ ν = 3 ∧
      TauCeti.wassersteinEDist 2
        (μ.map (empiricalMeasureToWassersteinSpace 2))
        (ν.map (empiricalMeasureToWassersteinSpace 2)) = 3 := by
  intro μ ν
  have hval : scaledWassersteinEDist 2 μ ν = 3 := by
    rw [scaledWassersteinEDist_pi_eq (by decide) measurable_edist,
      TauCeti.wassersteinEDist_dirac_dirac two_ne_zero]; simp [edist_dist]
  exact ⟨hval, (scaledWassersteinEDist_eq_wassersteinEDist_empiricalLaw
    (isSymmetricMeasure_pi _) (isSymmetricMeasure_pi _)).symm.trans hval⟩

/-- `N = 2` coupled non-product Hauray–Mischler evaluation witness on `Fin 2 → ℝ`. -/
theorem scaledWassersteinEDist_finTwo_coupled_witness :
    let μ : Measure (Fin 2 → ℝ) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac ![0, 1] + (2⁻¹ : ℝ≥0∞) • Measure.dirac ![1, 0]
    let ν : Measure (Fin 2 → ℝ) := Measure.dirac ![0, 0]
    scaledWassersteinEDist 2 μ ν = (2⁻¹ : ℝ≥0∞) ^ (1 / 2 : ℝ) ∧
      TauCeti.wassersteinEDist 2
        (μ.map (empiricalMeasureToWassersteinSpace 2))
        (ν.map (empiricalMeasureToWassersteinSpace 2)) = (2⁻¹ : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
  intro μ ν
  have : SeparableSpace (TauCeti.WassersteinSpace 2 ℝ) :=
    TauCeti.WassersteinSpace.separableSpace ENNReal.ofNat_ne_top
  have : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) :=
    TauCeti.WassersteinSpace.borelSpace ENNReal.ofNat_ne_top
  have : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have h00 : ∀ k : Fin 2, (![0, 0] : Fin 2 → ℝ) k = 0 := fun k ↦ by fin_cases k <;> rfl
  have hsym_ν : IsSymmetricMeasure ν := fun σ ↦ by
    rw [Measure.map_dirac' (measurable_perm σ)]; congr 1; ext i; rw [h00, h00]
  let emp := empiricalMeasureToWassersteinSpace (N := 2) (X := ℝ) 2
  have hemp_meas : Measurable emp := measurable_empiricalMeasureToWassersteinSpace 2
  have hemp_swap : emp ![1, 0] = emp ![0, 1] := by
    apply TauCeti.WassersteinSpace.ext
    rw [coe_empiricalMeasureToWassersteinSpace, coe_empiricalMeasureToWassersteinSpace,
      show (![1, 0] : Fin 2 → ℝ) = (![0, 1] : Fin 2 → ℝ) ∘ Equiv.swap 0 1 by
        ext i; fin_cases i <;> rfl, TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv]
  have hμ_map : μ.map emp = Measure.dirac (emp ![0, 1]) := by
    rw [Measure.map_add _ _ hemp_meas, Measure.map_smul _ hemp_meas.aemeasurable,
      Measure.map_smul _ hemp_meas.aemeasurable, Measure.map_dirac' hemp_meas,
      Measure.map_dirac' hemp_meas, hemp_swap, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  have hW_emp : TauCeti.wassersteinEDist 2 (μ.map emp) (ν.map emp) =
      (2⁻¹ : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    rw [hμ_map, Measure.map_dirac' hemp_meas, TauCeti.wassersteinEDist_dirac_dirac two_ne_zero,
      TauCeti.WassersteinSpace.edist_def, coe_empiricalMeasureToWassersteinSpace,
      coe_empiricalMeasureToWassersteinSpace,
      show (TauCeti.Probability.empiricalMeasureOfFintype (![0, 0] : Fin 2 → ℝ) : Measure ℝ) =
        Measure.dirac 0 by
        rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fin.sum_univ_two]
        simp [← add_smul, ENNReal.inv_two_add_inv_two]]
    have hsq : TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasureOfFintype (![0, 1] : Fin 2 → ℝ) : Measure ℝ)
        (Measure.dirac 0) ^ 2 = 2⁻¹ := by
      rw [wassersteinEDist_two_dirac_right_sq measurable_edist,
        TauCeti.Probability.lintegral_empiricalMeasureOfFintype (f := fun y : ℝ ↦ edist y 0 ^ 2)
          ((continuous_id.edist continuous_const).measurable.pow_const 2), Fin.sum_univ_two]
      simp [edist_dist]
    rw [← hsq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  exact ⟨(scaledWassersteinEDist_eq_wassersteinEDist_empiricalLaw
    isSymmetricMeasure_finTwo_swap_pair hsym_ν).trans hW_emp, hW_emp⟩

end Witnesses

end MeasureTheory
