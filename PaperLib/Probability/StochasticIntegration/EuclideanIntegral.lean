module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticIntegration.PoissonIntegral.Process
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.Martingale.ContinuousLpDoob
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.PoissonIntegral.Measure
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.BrownianMotion.Filtered

/-!
# Coordinatewise Euclidean Brownian and Compensated Poisson Stochastic Integrals

Constructs vector-valued stochastic integrals in `EuclideanSpace ℝ ι` (`[Finite ι]` / `[Fintype ι]`)
driven by a scalar filtered pre-Brownian motion `W` or a filtered Poisson random measure `N` by
integrating coordinatewise in `ℝ`:

1. **Coordinate characterizations on `EuclideanSpace ℝ ι`**:
   `MeasureTheory.stronglyMeasurable_euclideanSpace_iff` and
   `MeasureTheory.memLp_euclideanSpace_iff`.
2. **Euclidean Brownian Itô integral**:
   `ProbabilityTheory.EuclideanBrownianIntegrable` and
   `ProbabilityTheory.euclideanItoIntegral`, together with adaptedness, martingale property,
   predictability, a.s. path continuity, `L²(P)` integrability, zero mean, exact `L²` Itô norm
   isometry (`integral_norm_sq_euclideanItoIntegral`), linearity, congruence, horizon stopping, and
   the continuous-time Doob `L²` maximal inequality.
3. **Euclidean compensated Poisson stochastic integral**:
   `ProbabilityTheory.IsEuclideanCompensatedPoissonIntegrable` and
   `ProbabilityTheory.euclideanCompensatedPoissonIntegral`, together with adaptedness, martingale
   property, a.s. right-continuity, `L²(P)` integrability, zero mean, exact `L²` Itô norm isometry,
   linearity, congruence, horizon stopping, continuous-time Doob `L²` maximal inequality, and
   existence of a strongly predictable version agreeing `P`-a.s. at every deterministic time.
4. **Domain-authentic two-dimensional witnesses**:
   explicit non-scalar (`EuclideanSpace ℝ (Fin 2)`) nontrivial Brownian and compensated Poisson
   integral witnesses and a negative non-integrability witness.

## Main declarations

* `MeasureTheory.stronglyMeasurable_euclideanSpace_iff`,
  `MeasureTheory.memLp_euclideanSpace_iff`.
* `ProbabilityTheory.EuclideanBrownianIntegrable`,
  `ProbabilityTheory.euclideanBrownianIntegrable_iff`,
  `ProbabilityTheory.euclideanBrownianIntegrable_iff_memLp`,
  `ProbabilityTheory.euclideanItoIntegral`,
  `ProbabilityTheory.martingale_euclideanItoIntegral`,
  `ProbabilityTheory.isStronglyPredictable_euclideanItoIntegral`,
  `ProbabilityTheory.ae_continuous_euclideanItoIntegral`,
  `ProbabilityTheory.memLp_euclideanItoIntegral`,
  `ProbabilityTheory.integral_euclideanItoIntegral_eq_zero`,
  `ProbabilityTheory.integral_norm_sq_euclideanItoIntegral`,
  `ProbabilityTheory.euclideanItoIntegral_add_indist`,
  `ProbabilityTheory.euclideanItoIntegral_const_mul_indist`,
  `ProbabilityTheory.euclideanItoIntegral_sub_indist`,
  `ProbabilityTheory.euclideanItoIntegral_congr_indist`,
  `ProbabilityTheory.euclideanItoIntegral_ite_le_indist`,
  `ProbabilityTheory.integral_sq_iSup_Icc_norm_euclideanItoIntegral_le`.
* `ProbabilityTheory.IsEuclideanCompensatedPoissonIntegrable`,
  `ProbabilityTheory.isEuclideanCompensatedPoissonIntegrable_iff`,
  `ProbabilityTheory.isEuclideanCompensatedPoissonIntegrable_iff_memLp`,
  `ProbabilityTheory.euclideanCompensatedPoissonIntegral`,
  `ProbabilityTheory.stronglyAdapted_euclideanCompensatedPoissonIntegral`,
  `ProbabilityTheory.martingale_euclideanCompensatedPoissonIntegral`,
  `ProbabilityTheory.ae_rightContinuous_euclideanCompensatedPoissonIntegral`,
  `ProbabilityTheory.memLp_euclideanCompensatedPoissonIntegral`,
  `ProbabilityTheory.integral_euclideanCompensatedPoissonIntegral_eq_zero`,
  `ProbabilityTheory.integral_norm_sq_euclideanCompensatedPoissonIntegral`,
  `ProbabilityTheory.euclideanCompensatedPoissonIntegral_add_indist`,
  `ProbabilityTheory.euclideanCompensatedPoissonIntegral_const_mul_indist`,
  `ProbabilityTheory.euclideanCompensatedPoissonIntegral_sub_indist`,
  `ProbabilityTheory.euclideanCompensatedPoissonIntegral_congr_indist`,
  `ProbabilityTheory.euclideanCompensatedPoissonIntegral_ite_le_indist`,
  `ProbabilityTheory.integral_sq_iSup_Icc_norm_euclideanCompensatedPoissonIntegral_le`,
  `ProbabilityTheory.exists_isStronglyPredictable_ae_eq_euclideanCompensatedPoissonIntegral`.
* `ProbabilityTheory.exists_nontrivial_euclideanItoIntegral_witness`,
  `ProbabilityTheory.exists_nontrivial_euclideanCompensatedPoissonIntegral_witness`,
  `ProbabilityTheory.exists_euclideanIto_not_integrable`.

## References

* Anas Dheyab Khalaf, Xiangjun Wang, *Stochastic Volterra integral equations with jumps and
  non-Lipschitz coefficients*, arXiv:2009.06449 (2020) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Coordinate characterizations on `EuclideanSpace ℝ ι` -/

namespace MeasureTheory

section EuclideanCoord

variable {α ι : Type*} {m : MeasurableSpace α}

private lemma euclideanSpace_eq_sum_single [Fintype ι] (x : EuclideanSpace ℝ ι) :
    let _ := Classical.propDecidable
    x = ∑ i : ι, x i • EuclideanSpace.single i (1 : ℝ) := by
  classical
  ext j
  simp [Pi.single_apply]

/-- A map into `EuclideanSpace ℝ ι` is strongly measurable if and only if each coordinate
function is strongly measurable. -/
theorem stronglyMeasurable_euclideanSpace_iff [Finite ι] {f : α → EuclideanSpace ℝ ι} :
    StronglyMeasurable[m] f ↔ ∀ i : ι, StronglyMeasurable[m] (fun x ↦ f x i) := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨fun hf i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hf,
    fun hf ↦ ?_⟩
  have heq : f = fun x ↦ ∑ i : ι, f x i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun x ↦ euclideanSpace_eq_sum_single (f x)
  rw [heq]
  refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
  · simpa only [Finset.sum_empty] using
      (stronglyMeasurable_const : StronglyMeasurable[m] fun _ : α ↦ (0 : EuclideanSpace ℝ ι))
  · intro i s his ih
    simp_rw [Finset.sum_insert his]
    exact ((hf i).smul (stronglyMeasurable_const : StronglyMeasurable[m] fun _ : α ↦
      EuclideanSpace.single i (1 : ℝ))).add ih

/-- A map into `EuclideanSpace ℝ ι` belongs to `Lp` (`p` in `[0, ∞]`) if and only if each
coordinate function belongs to `Lp`. -/
theorem memLp_euclideanSpace_iff [Fintype ι] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → EuclideanSpace ℝ ι} :
    MemLp f p μ ↔ ∀ i : ι, MemLp (fun x ↦ f x i) p μ :=
  memLp_piLp_iff

end EuclideanCoord

end MeasureTheory

/-! ### Helper for Banach-valued martingale projection -/

private lemma martingale_euclideanSpace_of_coord {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ ι}
    (hcoord : ∀ i : ι, Martingale (fun t ω ↦ X t ω i) ℱ P) :
    Martingale X ℱ P := by
  have hadap : StronglyAdapted ℱ X := fun t ↦
    stronglyMeasurable_euclideanSpace_iff.mpr fun i ↦ (hcoord i).stronglyAdapted t
  have hint (t : ℝ≥0) : Integrable (X t) P := by
    classical
    have heq : X t = fun ω ↦ ∑ i : ι, X t ω i • EuclideanSpace.single i (1 : ℝ) :=
      funext fun ω ↦ euclideanSpace_eq_sum_single (X t ω)
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      ((hcoord i).integrable t).smul_const (EuclideanSpace.single i (1 : ℝ))
  refine (StronglyAdapted.martingale_iff_setIntegral_eq hadap hint).mpr fun s t hst A hA ↦ ?_
  ext i
  have h1 : (∫ ω in A, X t ω ∂P) i = ∫ ω in A, X t ω i ∂P := by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω in A, X t ω ∂P) = _
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hint t).integrableOn).symm
  have h2 : (∫ ω in A, X s ω ∂P) i = ∫ ω in A, X s ω i ∂P := by
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω in A, X s ω ∂P) = _
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hint s).integrableOn).symm
  rw [h1, h2]
  exact (hcoord i).setIntegral_eq hst hA

namespace ProbabilityTheory

/-! ### Euclidean Brownian Itô integral -/

section EuclideanBrownian

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

/-- Coordinatewise Brownian integrability for `EuclideanSpace ℝ ι`-valued integrands. -/
@[expose] def EuclideanBrownianIntegrable (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (H : ℝ≥0 → Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ i : ι, BrownianIntegrable ℱ P (fun t ω ↦ H t ω i)

/-- Unfolding lemma for `ProbabilityTheory.EuclideanBrownianIntegrable`. -/
lemma euclideanBrownianIntegrable_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (H : ℝ≥0 → Ω → EuclideanSpace ℝ ι) :
    EuclideanBrownianIntegrable ℱ P H =
      (∀ i : ι, BrownianIntegrable ℱ P (fun t ω ↦ H t ω i)) := rfl

/-- Equivalence characterization of `ProbabilityTheory.EuclideanBrownianIntegrable`. -/
@[simp, grind =]
theorem euclideanBrownianIntegrable_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → EuclideanSpace ℝ ι} :
    EuclideanBrownianIntegrable ℱ P H ↔
      ∀ i : ι, BrownianIntegrable ℱ P (fun t ω ↦ H t ω i) := Iff.rfl

/-- Characterization of `ProbabilityTheory.EuclideanBrownianIntegrable` via vector-valued strong
predictability and finite-horizon `L²((timeMeasure T).prod P)` membership. -/
theorem euclideanBrownianIntegrable_iff_memLp [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H : ℝ≥0 → Ω → EuclideanSpace ℝ ι} :
    EuclideanBrownianIntegrable ℱ P H ↔
      IsStronglyPredictable ℱ H ∧
        ∀ T : ℝ≥0, MemLp (Function.uncurry H) 2 ((TauCeti.Probability.timeMeasure T).prod P) := by
  rw [euclideanBrownianIntegrable_iff]
  constructor
  · intro h
    refine ⟨stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable).mpr fun i ↦
      (h i).isStronglyPredictable,
      fun T ↦ memLp_piLp_iff.mpr fun i ↦ (h i).memLp_timeMeasure T⟩
  · rintro ⟨hp, hm⟩ i
    refine ⟨stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable).mp hp i, fun T ↦ ?_⟩
    rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
    exact memLp_piLp_iff.mp (hm T) i

namespace EuclideanBrownianIntegrable

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H K : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

/-- Addition preserves `ProbabilityTheory.EuclideanBrownianIntegrable`. -/
theorem add (hH : EuclideanBrownianIntegrable ℱ P H) (hK : EuclideanBrownianIntegrable ℱ P K) :
    EuclideanBrownianIntegrable ℱ P (H + K) := fun i ↦ (hH i).add (hK i)

/-- Scalar multiplication preserves `ProbabilityTheory.EuclideanBrownianIntegrable`. -/
theorem const_mul (hH : EuclideanBrownianIntegrable ℱ P H) (c : ℝ) :
    EuclideanBrownianIntegrable ℱ P (fun t ω ↦ c • H t ω) := fun i ↦ (hH i).const_mul c

/-- Subtraction preserves `ProbabilityTheory.EuclideanBrownianIntegrable`. -/
theorem sub (hH : EuclideanBrownianIntegrable ℱ P H) (hK : EuclideanBrownianIntegrable ℱ P K) :
    EuclideanBrownianIntegrable ℱ P (H - K) := fun i ↦ (hH i).sub (hK i)

/-- Deterministic time truncation preserves `ProbabilityTheory.EuclideanBrownianIntegrable`. -/
theorem ite_le_const (hH : EuclideanBrownianIntegrable ℱ P H) (S : ℝ≥0) :
    EuclideanBrownianIntegrable ℱ P (fun t ω ↦ if t ≤ S then H t ω else 0) := by
  intro i
  have heq : (fun t ω ↦ (if t ≤ S then H t ω else 0) i) =
      fun t ω ↦ if t ≤ S then H t ω i else 0 := by
    ext t ω; split_ifs <;> simp
  rw [heq]
  exact (hH i).ite_le_const S

/-- Product-almost-everywhere congruence preserves `ProbabilityTheory.EuclideanBrownianIntegrable`
provided the replacement integrand is strongly predictable. -/
theorem congr [Finite ι] (hH : EuclideanBrownianIntegrable ℱ P H) (hK : IsStronglyPredictable ℱ K)
    (heq : ∀ T : ℝ≥0, Function.uncurry H =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
      Function.uncurry K) : EuclideanBrownianIntegrable ℱ P K := by
  intro i
  have hKi : IsStronglyPredictable ℱ (fun t ω ↦ K t ω i) :=
    stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable).mp hK i
  refine (hH i).congr hKi fun T ↦ ?_
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  exact (heq T).mono fun ⟨t, ω⟩ hp ↦ by simp only [Function.uncurry_apply_pair] at hp ⊢; rw [hp]

end EuclideanBrownianIntegrable

/-- The zero integrand is Euclidean Brownian integrable. -/
theorem euclideanBrownianIntegrable_zero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    EuclideanBrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ ι) := fun _ ↦
  ⟨stronglyMeasurable_zero, fun _ ↦ MemLp.zero⟩

/-- **Coordinatewise Euclidean Brownian Itô stochastic integral** in `EuclideanSpace ℝ ι`. -/
@[expose] def euclideanItoIntegral {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ hW.itoIntegral (fun s ω' ↦ H s ω' i) t ω)

/-- Function-level unfolding lemma for `ProbabilityTheory.euclideanItoIntegral`. -/
lemma euclideanItoIntegral_def {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → EuclideanSpace ℝ ι) :
    euclideanItoIntegral hW H =
      fun t ω ↦ WithLp.toLp 2 (fun i ↦ hW.itoIntegral (fun s ω' ↦ H s ω' i) t ω) := rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.euclideanItoIntegral`. -/
@[simp, grind =]
theorem euclideanItoIntegral_apply {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (t : ℝ≥0) (ω : Ω) (i : ι) :
    euclideanItoIntegral hW H t ω i = hW.itoIntegral (fun s ω' ↦ H s ω' i) t ω := rfl

section BrownianFinite

variable [Finite ι] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {H K : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

/-- `euclideanItoIntegral` is strongly `ℱ`-predictable. -/
theorem isStronglyPredictable_euclideanItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : EuclideanBrownianIntegrable ℱ P H) :
    IsStronglyPredictable ℱ (euclideanItoIntegral hW H) :=
  stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable).mpr fun i ↦
    hW.isStronglyPredictable_itoIntegral hc (hH i)

/-- `euclideanItoIntegral` has `P`-almost surely continuous sample paths. -/
theorem ae_continuous_euclideanItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : EuclideanBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ euclideanItoIntegral hW H t ω) := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    hW.ae_continuous_itoIntegral hc (hH i)] with ω hω
  exact (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).comp (continuous_pi fun i ↦ hω i)

/-- At time `0`, `euclideanItoIntegral` vanishes `P`-a.s. -/
theorem euclideanItoIntegral_zero_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : EuclideanBrownianIntegrable ℱ P H) :
    euclideanItoIntegral hW H 0 =ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    hW.itoIntegral_zero_ae_eq hc (hH i)] with ω hω
  ext i; exact hω i

/-- Additivity of `euclideanItoIntegral` up to indistinguishability. -/
theorem euclideanItoIntegral_add_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : EuclideanBrownianIntegrable ℱ P H) (hK : EuclideanBrownianIntegrable ℱ P K) :
    euclideanItoIntegral hW (H + K) ≡ᵐ[P]
      euclideanItoIntegral hW H + euclideanItoIntegral hW K := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    hW.itoIntegral_add_indist hc (hH i) (hK i)] with ω hω t
  ext i; exact hω i t

/-- Scalar homogeneity of `euclideanItoIntegral` up to indistinguishability. -/
theorem euclideanItoIntegral_const_mul_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : EuclideanBrownianIntegrable ℱ P H) (c : ℝ) :
    euclideanItoIntegral hW (fun t ω ↦ c • H t ω) ≡ᵐ[P]
      fun t ω ↦ c • euclideanItoIntegral hW H t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    hW.itoIntegral_const_mul_indist hc (hH i) c] with ω hω t
  ext i
  simpa only [euclideanItoIntegral_apply, PiLp.smul_apply, smul_eq_mul] using hω i t

/-- Subtraction linearity of `euclideanItoIntegral` up to indistinguishability. -/
theorem euclideanItoIntegral_sub_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : EuclideanBrownianIntegrable ℱ P H) (hK : EuclideanBrownianIntegrable ℱ P K) :
    euclideanItoIntegral hW (H - K) ≡ᵐ[P]
      euclideanItoIntegral hW H - euclideanItoIntegral hW K := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    hW.itoIntegral_sub_indist hc (hH i) (hK i)] with ω hω t
  ext i; exact hω i t

/-- Product-almost-everywhere congruence of `euclideanItoIntegral` up to indistinguishability. -/
theorem euclideanItoIntegral_congr_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : EuclideanBrownianIntegrable ℱ P H) (hK_pred : IsStronglyPredictable ℱ K)
    (heq : ∀ T : ℝ≥0, Function.uncurry H =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
      Function.uncurry K) :
    euclideanItoIntegral hW H ≡ᵐ[P] euclideanItoIntegral hW K := by
  have hKi (i : ι) : IsStronglyPredictable ℱ (fun t ω ↦ K t ω i) :=
    stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable).mp hK_pred i
  have heq_i (i : ι) (T : ℝ≥0) : Function.uncurry (fun t ω ↦ H t ω i) =ᵐ[
      (TauCeti.Probability.timeMeasure T).prod P]
      Function.uncurry (fun t ω ↦ K t ω i) :=
    (heq T).mono fun ⟨t, ω⟩ hp ↦ by simp only [Function.uncurry_apply_pair] at hp ⊢; rw [hp]
  filter_upwards [ae_all_iff.mpr fun i ↦
    hW.itoIntegral_congr_indist hc (hH i) (hKi i) (heq_i i)] with ω hω t
  ext i; exact hω i t

/-- Deterministic horizon stopping of `euclideanItoIntegral` at `S : ℝ≥0`. -/
theorem euclideanItoIntegral_ite_le_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : EuclideanBrownianIntegrable ℱ P H) (S : ℝ≥0) :
    euclideanItoIntegral hW (fun t ω ↦ if t ≤ S then H t ω else 0) ≡ᵐ[P]
      fun t ω ↦ euclideanItoIntegral hW H (min t S) ω := by
  have heq (i : ι) :
      (fun t ω ↦ (if t ≤ S then H t ω else 0) i) = fun t ω ↦ if t ≤ S then H t ω i else 0 := by
    ext t ω; split_ifs <;> simp
  filter_upwards [ae_all_iff.mpr fun i ↦
    hW.itoIntegral_indicator_Iic_indist hc (hH i) S] with ω hω t
  ext i
  simpa only [euclideanItoIntegral_apply, heq i] using hω i t

end BrownianFinite

section BrownianFintype

variable [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {H : ℝ≥0 → Ω → EuclideanSpace ℝ ι}

/-- `euclideanItoIntegral` is an `ℱ`-martingale in `EuclideanSpace ℝ ι`. -/
theorem martingale_euclideanItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : EuclideanBrownianIntegrable ℱ P H) :
    Martingale (euclideanItoIntegral hW H) ℱ P :=
  let _ := (hW.hasLaw_eval 0).isProbabilityMeasure
  martingale_euclideanSpace_of_coord fun i ↦ hW.martingale_itoIntegral hc (hH i)

/-- Each time slice of `euclideanItoIntegral` belongs to `L²(P; EuclideanSpace ℝ ι)`. -/
theorem memLp_euclideanItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : EuclideanBrownianIntegrable ℱ P H)
    (t : ℝ≥0) : MemLp (euclideanItoIntegral hW H t) 2 P :=
  memLp_piLp_iff.mpr fun i ↦ hW.memLp_itoIntegral hc (hH i) t

/-- `euclideanItoIntegral` has zero Bochner expectation at every time `t`. -/
theorem integral_euclideanItoIntegral_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : EuclideanBrownianIntegrable ℱ P H)
    (t : ℝ≥0) : ∫ ω, euclideanItoIntegral hW H t ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  ext i
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω, euclideanItoIntegral hW H t ω ∂P) = 0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    ((memLp_euclideanItoIntegral hW hc hH t).integrable one_le_two)]
  exact hW.integral_itoIntegral_eq_zero hc (hH i) t

/-- **Euclidean Brownian Itô second-moment isometry**:
`E ‖euclideanItoIntegral hW H t‖² = ∫_{(0, t] × Ω} ‖H s ω‖² d((timeMeasure t).prod P)`. -/
theorem integral_norm_sq_euclideanItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : EuclideanBrownianIntegrable ℱ P H)
    (t : ℝ≥0) :
    ∫ ω, ‖euclideanItoIntegral hW H t ω‖ ^ 2 ∂P =
      ∫ p, ‖H p.1 p.2‖ ^ 2 ∂((TauCeti.Probability.timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmL (i : ι) : Integrable (fun ω ↦ (euclideanItoIntegral hW H t ω i) ^ 2) P :=
    (hW.memLp_itoIntegral hc (hH i) t).integrable_sq
  have hmR (i : ι) : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2 i) ^ 2)
      ((TauCeti.Probability.timeMeasure t).prod P) :=
    ((hH i).memLp_timeMeasure t).integrable_sq
  have hrewL : (fun ω ↦ ‖euclideanItoIntegral hW H t ω‖ ^ 2) =
      fun ω ↦ ∑ i : ι, (euclideanItoIntegral hW H t ω i) ^ 2 := by
    ext ω; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hrewR : (fun p : ℝ≥0 × Ω ↦ ‖H p.1 p.2‖ ^ 2) =
      fun p ↦ ∑ i : ι, (H p.1 p.2 i) ^ 2 := by
    ext p; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hrewL, hrewR, integral_finsetSum Finset.univ fun i _ ↦ hmL i,
    integral_finsetSum Finset.univ fun i _ ↦ hmR i]
  exact Finset.sum_congr rfl fun i _ ↦ hW.integral_sq_itoIntegral hc (hH i) t

/-- **Continuous-time Doob `L²` maximal inequality** for `euclideanItoIntegral`. -/
theorem integral_sq_iSup_Icc_norm_euclideanItoIntegral_le
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : EuclideanBrownianIntegrable ℱ P H) (T : ℝ≥0) :
    ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, ‖euclideanItoIntegral hW H t ω‖) ^ 2 ∂P ≤
      4 * ∫ p, ‖H p.1 p.2‖ ^ 2 ∂((TauCeti.Probability.timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [← integral_norm_sq_euclideanItoIntegral hW hc hH T]
  exact (martingale_euclideanItoIntegral hW hc hH).integral_sq_iSup_Icc_norm_le
    ((ae_continuous_euclideanItoIntegral hW hc hH).mono fun _ hω t _ ↦ hω.continuousWithinAt)
    (memLp_euclideanItoIntegral hW hc hH T)

end BrownianFintype

end EuclideanBrownian

/-! ### Euclidean compensated Poisson stochastic integral -/

section EuclideanPoisson

variable {Ω Z ι : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Z]

/-- Coordinatewise compensated-Poisson integrability for `EuclideanSpace ℝ ι`-valued
integrands. -/
@[expose] def IsEuclideanCompensatedPoissonIntegrable (ℱ : Filtration ℝ≥0 mΩ) (ν : Measure Z)
    (P : Measure Ω) (H : ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι) : Prop :=
  ∀ i : ι, IsCompensatedPoissonIntegrable ℱ ν P (fun t ω z ↦ H t ω z i)

/-- Unfolding lemma for `ProbabilityTheory.IsEuclideanCompensatedPoissonIntegrable`. -/
lemma isEuclideanCompensatedPoissonIntegrable_def (ℱ : Filtration ℝ≥0 mΩ) (ν : Measure Z)
    (P : Measure Ω) (H : ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι) :
    IsEuclideanCompensatedPoissonIntegrable ℱ ν P H =
      (∀ i : ι, IsCompensatedPoissonIntegrable ℱ ν P (fun t ω z ↦ H t ω z i)) := rfl

/-- Equivalence characterization of `ProbabilityTheory.IsEuclideanCompensatedPoissonIntegrable`. -/
@[simp, grind =]
theorem isEuclideanCompensatedPoissonIntegrable_iff {ℱ : Filtration ℝ≥0 mΩ} {ν : Measure Z}
    {P : Measure Ω} {H : ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι} :
    IsEuclideanCompensatedPoissonIntegrable ℱ ν P H ↔
      ∀ i : ι, IsCompensatedPoissonIntegrable ℱ ν P (fun t ω z ↦ H t ω z i) := Iff.rfl

/-- Characterization of `ProbabilityTheory.IsEuclideanCompensatedPoissonIntegrable` via joint
predictable–spatial strong measurability and `L²` membership on every finite horizon. -/
theorem isEuclideanCompensatedPoissonIntegrable_iff_memLp [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {ν : Measure Z} {P : Measure Ω} {H : ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι} :
    IsEuclideanCompensatedPoissonIntegrable ℱ ν P H ↔
      StronglyMeasurable[ℱ.predictable.prod inferInstance]
          (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) ∧
        ∀ T : ℝ≥0, MemLp (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) 2
          (((TauCeti.Probability.timeMeasure T).prod P).prod ν) := by
  rw [isEuclideanCompensatedPoissonIntegrable_iff]
  constructor
  · intro h
    refine ⟨stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable.prod inferInstance).mpr
      fun i ↦ (h i).stronglyMeasurable,
      fun T ↦ memLp_piLp_iff.mpr fun i ↦ (h i).memLp T⟩
  · rintro ⟨hs, hm⟩ i
    exact ⟨stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable.prod inferInstance).mp hs i,
      fun T ↦ memLp_piLp_iff.mp (hm T) i⟩

namespace IsEuclideanCompensatedPoissonIntegrable

variable {ℱ : Filtration ℝ≥0 mΩ} {ν : Measure Z} {P : Measure Ω}
  {H K : ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι}

/-- Addition preserves `ProbabilityTheory.IsEuclideanCompensatedPoissonIntegrable`. -/
theorem add (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H)
    (hK : IsEuclideanCompensatedPoissonIntegrable ℱ ν P K) :
    IsEuclideanCompensatedPoissonIntegrable ℱ ν P (H + K) := fun i ↦ (hH i).add (hK i)

/-- Scalar multiplication preserves `ProbabilityTheory.IsEuclideanCompensatedPoissonIntegrable`. -/
theorem const_mul (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) (c : ℝ) :
    IsEuclideanCompensatedPoissonIntegrable ℱ ν P (fun t ω z ↦ c • H t ω z) :=
  fun i ↦ (hH i).const_mul c

/-- Subtraction preserves `ProbabilityTheory.IsEuclideanCompensatedPoissonIntegrable`. -/
theorem sub (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H)
    (hK : IsEuclideanCompensatedPoissonIntegrable ℱ ν P K) :
    IsEuclideanCompensatedPoissonIntegrable ℱ ν P (H - K) := fun i ↦ (hH i).sub (hK i)

/-- Deterministic time truncation preserves
`ProbabilityTheory.IsEuclideanCompensatedPoissonIntegrable`. -/
theorem ite_le_const (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) (S : ℝ≥0) :
    IsEuclideanCompensatedPoissonIntegrable ℱ ν P (fun t ω z ↦ if t ≤ S then H t ω z else 0) := by
  intro i
  have heq : (fun t ω z ↦ (if t ≤ S then H t ω z else 0) i) =
      fun t ω z ↦ if t ≤ S then H t ω z i else 0 := by
    ext t ω z; split_ifs <;> simp
  rw [heq]
  exact (hH i).ite_le_const S

/-- Product-almost-everywhere congruence preserves
`ProbabilityTheory.IsEuclideanCompensatedPoissonIntegrable`. -/
theorem congr [Finite ι] (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H)
    (hK : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2))
    (heq : ∀ T : ℝ≥0, (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) =ᵐ[
        ((TauCeti.Probability.timeMeasure T).prod P).prod ν]
        (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2)) :
    IsEuclideanCompensatedPoissonIntegrable ℱ ν P K := by
  intro i
  have hKi : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2 i) :=
    stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable.prod inferInstance).mp hK i
  exact (hH i).congr hKi fun T ↦ (heq T).mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]

end IsEuclideanCompensatedPoissonIntegrable

/-- The zero integrand is Euclidean compensated-Poisson integrable. -/
theorem isEuclideanCompensatedPoissonIntegrable_zero (ℱ : Filtration ℝ≥0 mΩ) (ν : Measure Z)
    (P : Measure Ω) :
    IsEuclideanCompensatedPoissonIntegrable ℱ ν P (0 : ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι) :=
  fun _ ↦ isCompensatedPoissonIntegrable_zero ℱ ν P

/-- **Coordinatewise Euclidean compensated Poisson stochastic integral** in
`EuclideanSpace ℝ ι`. -/
@[expose] def euclideanCompensatedPoissonIntegral (ℱ : Filtration ℝ≥0 mΩ)
    (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z) (P : Measure Ω)
    (H : ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ compensatedPoissonIntegral ℱ N ν P (fun s ω' z ↦ H s ω' z i) t ω)

/-- Function-level unfolding lemma for `ProbabilityTheory.euclideanCompensatedPoissonIntegral`. -/
lemma euclideanCompensatedPoissonIntegral_def (ℱ : Filtration ℝ≥0 mΩ)
    (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z) (P : Measure Ω)
    (H : ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι) :
    euclideanCompensatedPoissonIntegral ℱ N ν P H = fun t ω ↦
      WithLp.toLp 2 (fun i ↦ compensatedPoissonIntegral ℱ N ν P (fun s ω' z ↦ H s ω' z i) t ω) :=
  rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.euclideanCompensatedPoissonIntegral`. -/
@[simp, grind =]
theorem euclideanCompensatedPoissonIntegral_apply (ℱ : Filtration ℝ≥0 mΩ)
    (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z) (P : Measure Ω)
    (H : ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι) (t : ℝ≥0) (ω : Ω) (i : ι) :
    euclideanCompensatedPoissonIntegral ℱ N ν P H t ω i =
      compensatedPoissonIntegral ℱ N ν P (fun s ω' z ↦ H s ω' z i) t ω := rfl

section PoissonFinite

variable [Finite ι] {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z}
  [SigmaFinite ν] {P : Measure Ω} {H K : ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι}

/-- `euclideanCompensatedPoissonIntegral` is strongly `ℱ`-adapted. -/
theorem stronglyAdapted_euclideanCompensatedPoissonIntegral
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) :
    StronglyAdapted ℱ (euclideanCompensatedPoissonIntegral ℱ N ν P H) := fun t ↦
  stronglyMeasurable_euclideanSpace_iff (m := ℱ t).mpr fun i ↦
    stronglyAdapted_compensatedPoissonIntegral hN (hH i) t

/-- `euclideanCompensatedPoissonIntegral` has `P`-almost-surely right-continuous paths on `ℝ≥0`
in `EuclideanSpace ℝ ι`. -/
theorem ae_rightContinuous_euclideanCompensatedPoissonIntegral
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt
      (fun u ↦ euclideanCompensatedPoissonIntegral ℱ N ν P H u ω) (Set.Ioi t) t := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    ae_rightContinuous_compensatedPoissonIntegral hN (hH i)] with ω hω t
  exact (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).continuousAt.comp_continuousWithinAt
    (continuousWithinAt_pi.mpr fun i ↦ hω i t)

/-- At time `0`, `euclideanCompensatedPoissonIntegral` vanishes `P`-a.s. -/
theorem euclideanCompensatedPoissonIntegral_zero_ae_eq
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) :
    euclideanCompensatedPoissonIntegral ℱ N ν P H 0 =ᵐ[P] 0 := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    compensatedPoissonIntegral_zero_ae_eq hN (hH i)] with ω hω
  ext i; exact hω i

/-- Additivity of `euclideanCompensatedPoissonIntegral` up to indistinguishability. -/
theorem euclideanCompensatedPoissonIntegral_add_indist
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H)
    (hK : IsEuclideanCompensatedPoissonIntegrable ℱ ν P K) :
    euclideanCompensatedPoissonIntegral ℱ N ν P (H + K) ≡ᵐ[P]
      euclideanCompensatedPoissonIntegral ℱ N ν P H +
        euclideanCompensatedPoissonIntegral ℱ N ν P K := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    compensatedPoissonIntegral_add_indist hN (hH i) (hK i)] with ω hω t
  ext i; exact hω i t

/-- Scalar homogeneity of `euclideanCompensatedPoissonIntegral` up to indistinguishability. -/
theorem euclideanCompensatedPoissonIntegral_const_mul_indist
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) (c : ℝ) :
    euclideanCompensatedPoissonIntegral ℱ N ν P (fun t ω z ↦ c • H t ω z) ≡ᵐ[P]
      fun t ω ↦ c • euclideanCompensatedPoissonIntegral ℱ N ν P H t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    compensatedPoissonIntegral_const_mul_indist hN (hH i) c] with ω hω t
  ext i
  simpa only [euclideanCompensatedPoissonIntegral_apply, PiLp.smul_apply, smul_eq_mul] using
    hω i t

/-- Subtraction linearity of `euclideanCompensatedPoissonIntegral` up to indistinguishability. -/
theorem euclideanCompensatedPoissonIntegral_sub_indist
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H)
    (hK : IsEuclideanCompensatedPoissonIntegrable ℱ ν P K) :
    euclideanCompensatedPoissonIntegral ℱ N ν P (H - K) ≡ᵐ[P]
      euclideanCompensatedPoissonIntegral ℱ N ν P H -
        euclideanCompensatedPoissonIntegral ℱ N ν P K := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    compensatedPoissonIntegral_sub_indist hN (hH i) (hK i)] with ω hω t
  ext i; exact hω i t

/-- Product-almost-everywhere congruence of `euclideanCompensatedPoissonIntegral` up to
indistinguishability. -/
theorem euclideanCompensatedPoissonIntegral_congr_indist
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H)
    (hK_sm : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2))
    (heq : ∀ T : ℝ≥0, (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2) =ᵐ[
        ((TauCeti.Probability.timeMeasure T).prod P).prod ν]
        (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2)) :
    euclideanCompensatedPoissonIntegral ℱ N ν P H ≡ᵐ[P]
      euclideanCompensatedPoissonIntegral ℱ N ν P K := by
  have hKi (i : ι) : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2 i) :=
    stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable.prod inferInstance).mp hK_sm i
  have heq_i (i : ι) (T : ℝ≥0) : (fun p : (ℝ≥0 × Ω) × Z ↦ H p.1.1 p.1.2 p.2 i) =ᵐ[
      ((TauCeti.Probability.timeMeasure T).prod P).prod ν]
      (fun p : (ℝ≥0 × Ω) × Z ↦ K p.1.1 p.1.2 p.2 i) :=
    (heq T).mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
  filter_upwards [ae_all_iff.mpr fun i ↦
    compensatedPoissonIntegral_congr_indist hN (hH i)
      (K := fun t ω z ↦ K t ω z i) (hKi i) (heq_i i)] with ω hω t
  ext i; exact hω i t

/-- Deterministic horizon stopping of `euclideanCompensatedPoissonIntegral` at `S : ℝ≥0`. -/
theorem euclideanCompensatedPoissonIntegral_ite_le_indist
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) (S : ℝ≥0) :
    euclideanCompensatedPoissonIntegral ℱ N ν P (fun t ω z ↦ if t ≤ S then H t ω z else 0) ≡ᵐ[P]
      fun t ω ↦ euclideanCompensatedPoissonIntegral ℱ N ν P H (min t S) ω := by
  have heq (i : ι) :
      (fun t ω z ↦ (if t ≤ S then H t ω z else 0) i) =
        fun t ω z ↦ if t ≤ S then H t ω z i else 0 := by
    ext t ω z; split_ifs <;> simp
  filter_upwards [ae_all_iff.mpr fun i ↦
    compensatedPoissonIntegral_indicator_Iic_indist hN (hH i) S] with ω hω t
  ext i
  simpa only [euclideanCompensatedPoissonIntegral_apply, heq i] using hω i t

/-- Every `EuclideanSpace ℝ ι`-valued compensated Poisson integral admits a strongly predictable
version agreeing `P`-almost surely at every deterministic time `t : ℝ≥0`. -/
theorem exists_isStronglyPredictable_ae_eq_euclideanCompensatedPoissonIntegral
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ ι, IsStronglyPredictable ℱ Y ∧
      ∀ t : ℝ≥0, Y t =ᵐ[P] euclideanCompensatedPoissonIntegral ℱ N ν P H t := by
  choose Yc hYc_pred hYc_ae using fun i : ι ↦
    exists_isStronglyPredictable_ae_eq_compensatedPoissonIntegral hN (hH i)
  refine ⟨fun t ω ↦ WithLp.toLp 2 (fun i ↦ Yc i t ω),
    stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable).mpr fun i ↦ hYc_pred i,
    fun t ↦ ?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ hYc_ae i t] with ω hω
  ext i; exact hω i

end PoissonFinite

section PoissonFintype

variable [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {N : Ω → Measure (ℝ≥0 × Z)} {ν : Measure Z}
  [SigmaFinite ν] {P : Measure Ω} {H : ℝ≥0 → Ω → Z → EuclideanSpace ℝ ι}

/-- `euclideanCompensatedPoissonIntegral` is an `ℱ`-martingale in `EuclideanSpace ℝ ι`. -/
theorem martingale_euclideanCompensatedPoissonIntegral
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) :
    Martingale (euclideanCompensatedPoissonIntegral ℱ N ν P H) ℱ P :=
  let _ := hN.isProbabilityMeasure
  martingale_euclideanSpace_of_coord fun i ↦ martingale_compensatedPoissonIntegral hN (hH i)

/-- Each time slice of `euclideanCompensatedPoissonIntegral` belongs to
`L²(P; EuclideanSpace ℝ ι)`. -/
theorem memLp_euclideanCompensatedPoissonIntegral
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) (t : ℝ≥0) :
    MemLp (euclideanCompensatedPoissonIntegral ℱ N ν P H t) 2 P :=
  memLp_piLp_iff.mpr fun i ↦ memLp_compensatedPoissonIntegral hN (hH i) t

/-- `euclideanCompensatedPoissonIntegral` has zero Bochner expectation at every time `t`. -/
theorem integral_euclideanCompensatedPoissonIntegral_eq_zero
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) (t : ℝ≥0) :
    ∫ ω, euclideanCompensatedPoissonIntegral ℱ N ν P H t ω ∂P = 0 := by
  have := hN.isProbabilityMeasure
  ext i
  change (EuclideanSpace.proj (𝕜 := ℝ) i)
    (∫ ω, euclideanCompensatedPoissonIntegral ℱ N ν P H t ω ∂P) = 0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    ((memLp_euclideanCompensatedPoissonIntegral hN hH t).integrable one_le_two)]
  exact integral_compensatedPoissonIntegral_eq_zero hN (hH i) t

/-- **Euclidean compensated Poisson Itô second-moment isometry**:
`E ‖euclideanCompensatedPoissonIntegral ℱ N ν P H t‖² =
∫_{((0, t] × Ω) × Z} ‖H s ω z‖² d(((timeMeasure t).prod P).prod ν)`. -/
theorem integral_norm_sq_euclideanCompensatedPoissonIntegral
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) (t : ℝ≥0) :
    ∫ ω, ‖euclideanCompensatedPoissonIntegral ℱ N ν P H t ω‖ ^ 2 ∂P =
      ∫ p : (ℝ≥0 × Ω) × Z, ‖H p.1.1 p.1.2 p.2‖ ^ 2 ∂
        (((TauCeti.Probability.timeMeasure t).prod P).prod ν) := by
  have := hN.isProbabilityMeasure
  have hmL (i : ι) : Integrable
      (fun ω ↦ (euclideanCompensatedPoissonIntegral ℱ N ν P H t ω i) ^ 2) P :=
    (memLp_compensatedPoissonIntegral hN (hH i) t).integrable_sq
  have hmR (i : ι) : Integrable (fun p : (ℝ≥0 × Ω) × Z ↦ (H p.1.1 p.1.2 p.2 i) ^ 2)
      (((TauCeti.Probability.timeMeasure t).prod P).prod ν) :=
    ((hH i).memLp t).integrable_sq
  have hrewL : (fun ω ↦ ‖euclideanCompensatedPoissonIntegral ℱ N ν P H t ω‖ ^ 2) =
      fun ω ↦ ∑ i : ι, (euclideanCompensatedPoissonIntegral ℱ N ν P H t ω i) ^ 2 := by
    ext ω; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hrewR : (fun p : (ℝ≥0 × Ω) × Z ↦ ‖H p.1.1 p.1.2 p.2‖ ^ 2) =
      fun p ↦ ∑ i : ι, (H p.1.1 p.1.2 p.2 i) ^ 2 := by
    ext p; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hrewL, hrewR, integral_finsetSum Finset.univ fun i _ ↦ hmL i,
    integral_finsetSum Finset.univ fun i _ ↦ hmR i]
  exact Finset.sum_congr rfl fun i _ ↦ integral_sq_compensatedPoissonIntegral hN (hH i) t

/-- **Continuous-time Doob `L²` maximal inequality** for
`euclideanCompensatedPoissonIntegral`. -/
theorem integral_sq_iSup_Icc_norm_euclideanCompensatedPoissonIntegral_le
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    (hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H) (T : ℝ≥0) :
    ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T,
        ‖euclideanCompensatedPoissonIntegral ℱ N ν P H t ω‖) ^ 2 ∂P ≤
      4 * ∫ p : (ℝ≥0 × Ω) × Z, ‖H p.1.1 p.1.2 p.2‖ ^ 2 ∂
        (((TauCeti.Probability.timeMeasure T).prod P).prod ν) := by
  have := hN.isProbabilityMeasure
  rw [← integral_norm_sq_euclideanCompensatedPoissonIntegral hN hH T]
  exact (martingale_euclideanCompensatedPoissonIntegral hN hH).integral_sq_iSup_Icc_norm_le
    ((ae_rightContinuous_euclideanCompensatedPoissonIntegral hN hH).mono fun _ hω t _ ↦ hω t)
    (memLp_euclideanCompensatedPoissonIntegral hN hH T)

end PoissonFintype

end EuclideanPoisson

/-! ### Domain-authentic two-dimensional witnesses -/

section Witnesses

/-- Positive two-dimensional witness for `euclideanItoIntegral` on `EuclideanSpace ℝ (Fin 2)`
with integrand `(1, 2)` on `[0, 1]`, yielding mean `0` and second moment `5`. -/
theorem exists_nontrivial_euclideanItoIntegral_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2))
      (hW : IsFilteredPreBrownianReal ℱ W P), (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      EuclideanBrownianIntegrable ℱ P H ∧
      (∫ ω, euclideanItoIntegral hW H 1 ω ∂P = 0) ∧
      (∫ ω, ‖euclideanItoIntegral hW H 1 ω‖ ^ 2 ∂P = 5) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let P := stdWienerInfinitePi
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ if t ≤ 1 then v else 0
  have hH_pred : IsStronglyPredictable ℱ H := by
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry H)
    have hS : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | p.1 ≤ 1} :=
      (measurableSet_Iic (a := (1 : ℝ≥0))).preimage ℱ.measurable_fst_predictable
    rw [show Function.uncurry H = {p : ℝ≥0 × Ω | p.1 ≤ 1}.indicator (fun _ ↦ v) by
      ext ⟨t, ω⟩; by_cases hp : t ≤ 1 <;> simp [H, hp]]
    exact stronglyMeasurable_const.indicator hS
  have hH : EuclideanBrownianIntegrable ℱ P H := by
    refine euclideanBrownianIntegrable_iff_memLp.mpr ⟨hH_pred, fun T ↦ ?_⟩
    exact MemLp.of_bound (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ‖v‖
      (.of_forall fun ⟨t, ω⟩ ↦ by dsimp [H]; split_ifs <;> simp)
  have hnorm : ∫ ω, ‖euclideanItoIntegral hW H 1 ω‖ ^ 2 ∂P = 5 := by
    rw [integral_norm_sq_euclideanItoIntegral hW hc hH 1]
    have hnull : ((TauCeti.Probability.timeMeasure 1).prod P)
        ((Set.Ioc 0 1)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        Set.compl_inter_self, measure_empty, zero_mul]
    have hae : (fun p : ℝ≥0 × Ω ↦ ‖H p.1 p.2‖ ^ 2) =ᵐ[
        (TauCeti.Probability.timeMeasure 1).prod P] fun _ ↦ (5 : ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨t, ω⟩ hp
      have ht1 : t ≤ 1 := by by_contra hgt; exact hp ⟨fun hx ↦ hgt hx.2, trivial⟩
      simp only [H, ht1, ↓reduceIte, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, v]
      norm_num
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def,
      ← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one,
      ENNReal.coe_one, ENNReal.toReal_one, one_mul]
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, gluedWienerProcess, H, hW,
    continuous_gluedWienerProcess, hH, integral_euclideanItoIntegral_eq_zero hW hc hH 1, hnorm⟩

/-- Positive two-dimensional witness for `euclideanCompensatedPoissonIntegral` on
`EuclideanSpace ℝ (Fin 2)` with integrand `(1, 2)` on `[0, 1]` and Dirac spatial intensity,
yielding mean `0` and second moment `5`. -/
theorem exists_nontrivial_euclideanCompensatedPoissonIntegral_witness :
    ∃ (Ω Z : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Z)
      (ℱ : Filtration ℝ≥0 ‹_›) (N : Ω → Measure (ℝ≥0 × Z)) (ν : Measure Z) (P : Measure Ω)
      (H : ℝ≥0 → Ω → Z → EuclideanSpace ℝ (Fin 2)),
      SigmaFinite ν ∧ IsFilteredPoissonRandomMeasure ℱ N ν P ∧
      IsEuclideanCompensatedPoissonIntegrable ℱ ν P H ∧
      (∫ ω, euclideanCompensatedPoissonIntegral ℱ N ν P H 1 ω ∂P = 0) ∧
      (∫ ω, ‖euclideanCompensatedPoissonIntegral ℱ N ν P H 1 ω‖ ^ 2 ∂P = 5) := by
  let ν : Measure ℝ := Measure.dirac (1 : ℝ); let _ := sigmaFinite_nnvolume_prod ν
  let P : Measure (Measure (ℝ≥0 × ℝ)) := (TauCeti.nnvolume.prod ν).poissonLaw
  let ℱ := poissonProductFiltration ℝ
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let H : ℝ≥0 → Measure (ℝ≥0 × ℝ) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t _ _ ↦ if t ≤ 1 then v else 0
  have hN := isFilteredPoissonRandomMeasure_poissonLaw ℝ ν; have := hN.isProbabilityMeasure
  have hsm : StronglyMeasurable[ℱ.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Measure (ℝ≥0 × ℝ)) × ℝ ↦ H p.1.1 p.1.2 p.2) := by
    have hS : MeasurableSet[ℱ.predictable.prod inferInstance]
        {p : (ℝ≥0 × Measure (ℝ≥0 × ℝ)) × ℝ | p.1.1 ≤ 1} :=
      (measurableSet_Iic (a := (1 : ℝ≥0))).preimage (ℱ.measurable_fst_predictable.comp
        (@measurable_fst _ _ ℱ.predictable (inferInstance : MeasurableSpace ℝ)))
    rw [show (fun p : (ℝ≥0 × Measure (ℝ≥0 × ℝ)) × ℝ ↦ H p.1.1 p.1.2 p.2) =
        ({p : (ℝ≥0 × Measure (ℝ≥0 × ℝ)) × ℝ | p.1.1 ≤ 1}).indicator (fun _ ↦ v) by
      ext p; by_cases hp : p.1.1 ≤ 1 <;> simp [H, hp]]
    exact stronglyMeasurable_const.indicator hS
  have hH : IsEuclideanCompensatedPoissonIntegrable ℱ ν P H := by
    refine isEuclideanCompensatedPoissonIntegrable_iff_memLp.mpr ⟨hsm, fun T ↦ ?_⟩
    exact MemLp.of_bound
      (μ := ((TauCeti.Probability.timeMeasure T).prod P).prod ν)
      (hsm.mono (compensatedPoisson_predictable_prod_le ℱ)).aestronglyMeasurable ‖v‖
      (.of_forall fun p ↦ by dsimp [H]; split_ifs <;> simp)
  have hnorm : ∫ ω, ‖euclideanCompensatedPoissonIntegral ℱ id ν P H 1 ω‖ ^ 2 ∂P = 5 := by
    rw [integral_norm_sq_euclideanCompensatedPoissonIntegral hN hH 1]
    have hnull : (((TauCeti.Probability.timeMeasure 1).prod P).prod ν)
        (((Set.Ioc 0 1)ᶜ ×ˢ Set.univ) ×ˢ Set.univ) = 0 := by
      have h1 : TauCeti.Probability.timeMeasure 1 (Set.Ioc 0 1)ᶜ = 0 := by
        rw [timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self,
          measure_empty]
      rw [Measure.prod_prod, Measure.prod_prod, h1, zero_mul, zero_mul]
    have hae : (fun p : (ℝ≥0 × Measure (ℝ≥0 × ℝ)) × ℝ ↦ ‖H p.1.1 p.1.2 p.2‖ ^ 2) =ᵐ[
        ((TauCeti.Probability.timeMeasure 1).prod P).prod ν] fun _ ↦ (5 : ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
      have hp1 : p.1.1 ≤ 1 := by by_contra hgt; exact hp ⟨⟨fun hx ↦ hgt hx.2, trivial⟩, trivial⟩
      simp only [H, hp1, ↓reduceIte, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, v]
      norm_num
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def,
      ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod,
      timeMeasure_univ, measure_univ, ENNReal.coe_one, one_mul, one_mul]
    simp [ν]
  exact ⟨Measure (ℝ≥0 × ℝ), ℝ, inferInstance, inferInstance, ℱ, id, ν, P, H, inferInstance, hN,
    hH, integral_euclideanCompensatedPoissonIntegral_eq_zero hN hH 1, hnorm⟩

/-- Sharpness witness: non-square-integrable coordinate `t ↦ (t : ℝ)⁻¹` on `(0, 1]` violates
`ProbabilityTheory.EuclideanBrownianIntegrable` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_euclideanIto_not_integrable :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      IsStronglyPredictable ℱ H ∧ ¬ EuclideanBrownianIntegrable ℱ P H := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, h, -, hp, hnot⟩ :=
    ProbabilityTheory.exists_isStronglyPredictable_not_brownianIntegrable
  let H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ WithLp.toLp 2 ![h t ω, 0]
  have hp' : StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ h p.1 p.2) := hp
  have hHp : IsStronglyPredictable ℱ H := by
    refine stronglyMeasurable_euclideanSpace_iff (m := ℱ.predictable).mpr fun i ↦ ?_
    fin_cases i
    · dsimp; have heq0 : (fun p : ℝ≥0 × Ω ↦ (Function.uncurry H p) 0) = fun p ↦ h p.1 p.2 := by
        ext ⟨t, ω⟩; simp [H]
      rw [heq0]; exact hp'
    · dsimp; have heq1 : (fun p : ℝ≥0 × Ω ↦ (Function.uncurry H p) 1) = 0 := by
        ext ⟨t, ω⟩; simp [H]
      rw [heq1]; exact stronglyMeasurable_zero
  refine ⟨Ω, mΩ, P, hP, ℱ, H, hHp, fun hE ↦ hnot ?_⟩
  simpa [H] using hE 0

end Witnesses

end ProbabilityTheory
