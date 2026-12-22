/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.NumberOperator
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.PiSystem
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Poisson Chaos: Doléans–Dade Wick Exponentials and Wiener–Itô–Poisson Fock Isometry

Constructs the canonical Poisson random measure pushforward, Doléans–Dade Poisson Wick
exponentials on finite finite-intensity measurable partitions, their reproducing-kernel inner
product and $L^2$-density, and the canonical Wiener–Itô–Poisson symmetric Fock unitary equivalence
$\mathcal{F}_s(L^2(L, \ell; \mathbb{C})) \simeq_{\ell_i} L^2(\ell^*; \mathbb{C})$ together with
its Koopman intertwining for any $\sigma$-finite intensity measure $\ell$ on an arbitrary
measurable space $(L, \mathcal{B})$.

## Main declarations

- `MeasureTheory.measurePreserving_map_poissonLaw`: pushforward along measure-preserving `T`.
- `MeasureTheory.map_comp_map_ae_eq_id`: a.e. inversion for pushed-forward Poisson random measures.
- `MeasureTheory.PoissonPartition`, `MeasureTheory.poissonWickFun`,
  `MeasureTheory.inner_poissonPartition_wick`, `MeasureTheory.dense_span_poissonPartition_wick`:
  finite finite-intensity partitions, Doléans–Dade Wick exponentials, reproducing-kernel inner
  product, and $L^2(\ell^*; \mathbb{C})$ chaos density.
- `MeasureTheory.poissonFockEquiv`, `MeasureTheory.poissonFockEquiv_vacuum`,
  `MeasureTheory.poissonFockEquiv_indicatorConst`, `MeasureTheory.poissonFockEquiv_intertwines`:
  Wiener–Itô–Poisson symmetric Fock unitary equivalence and Koopman intertwining.

## References

* Valery V. Ryzhikov, *Mixing sets for rigid transformations*, arXiv:2104.12705 (2021) (source
  licensed under CC BY 4.0).
-/

noncomputable section

open Complex Filter Function MeasureTheory PaperLib ProbabilityTheory Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace MeasureTheory

private lemma memLp_two_of_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ)
    (hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) : MemLp f 2 μ := by
  rw [← memLp_norm_iff hf]; exact (memLp_two_iff_integrable_sq hf.norm).mpr (by simpa using hsq)

/-! ### 1. Poisson Random Measure Law and Pushforward Measure Preservation -/

section Pushforward

/-- Pushing a Poisson random measure forward along a measure-preserving map `T` preserves
`Measure.poissonLaw`. -/
public theorem measurePreserving_map_poissonLaw {L L' : Type*} [MeasurableSpace L]
    [MeasurableSpace L'] {ℓ : Measure L} {ℓ' : Measure L'} [SigmaFinite ℓ] [SigmaFinite ℓ']
    {T : L → L'} (hT : MeasurePreserving T ℓ ℓ') :
    MeasurePreserving (Measure.map T) ℓ.poissonLaw ℓ'.poissonLaw := by
  refine ⟨Measure.measurable_map T hT.measurable, ?_⟩
  simpa only [Measure.map_id] using Measure.map_eq_of_laplaceFunctional_eq
    (Measure.measurable_map T hT.measurable).aemeasurable measurable_id.aemeasurable fun f hf ↦ by
      rw [Measure.laplaceFunctional_map_measure _ _ hT.measurable hf,
        show (fun θ : Measure L ↦ θ) = id from rfl,
        Measure.laplaceFunctional_poissonLaw ℓ (hf.comp hT.measurable),
        Measure.laplaceFunctional_poissonLaw ℓ' hf]
      congr 2
      exact hT.lintegral_comp (measurable_one.sub (measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp hf)))

/-- Pushing forward random measures along a.e. inverse maps yields a.e. inverse transformations on
`(Measure L, ℓ.poissonLaw)`. -/
public theorem map_comp_map_ae_eq_id {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] {f₁ f₂ : L → L} (hf₁ : MeasurePreserving f₁ ℓ ℓ)
    (hf₂ : MeasurePreserving f₂ ℓ ℓ) (hcomp : f₁ ∘ f₂ =ᵐ[ℓ] id) :
    (Measure.map f₁ ∘ Measure.map f₂) =ᵐ[ℓ.poissonLaw] id := by
  obtain ⟨N, hsub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hcomp)
  have hlint : ∫⁻ θ : Measure L, θ N ∂ℓ.poissonLaw = 0 := by
    rw [← Measure.join_apply hN_meas, Measure.join_poissonLaw, hN_zero]
  filter_upwards [(lintegral_eq_zero_iff' (Measure.measurable_coe hN_meas).aemeasurable).mp hlint]
    with θ hθ
  have hθ_eq : f₁ ∘ f₂ =ᵐ[θ] id :=
      ae_iff.mpr (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hθ.le))
  change (θ.map f₂).map f₁ = θ
  rw [Measure.map_map hf₁.measurable hf₂.measurable, Measure.map_congr hθ_eq, Measure.map_id]

end Pushforward

/-! ### 2. Poisson Wick Exponentials and Reproducing-Kernel Inner Product -/

section WickExponentials

private lemma integrable_pow_poissonMeasure (r : ℝ≥0) (w : ℂ) :
    Integrable (fun n : ℕ ↦ w ^ n) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine ((NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * ‖w‖)).summable.mul_left
    (Real.exp (-r))).congr fun n ↦ by rw [norm_pow, mul_pow]; ring

private lemma integral_pow_poissonMeasure (r : ℝ≥0) (w : ℂ) :
    ∫ n : ℕ, w ^ n ∂poissonMeasure r = Complex.exp ((r : ℂ) * (w - 1)) := by
  rw [integral_poissonMeasure r (fun n : ℕ ↦ w ^ n)]
  have h0 := (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * w)).mul_left (Complex.exp (-r))
  rw [← Complex.exp_eq_exp_ℂ] at h0
  have hterm : (fun n : ℕ ↦ (Real.exp (-r) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) • w ^ n) =
      fun n : ℕ ↦ Complex.exp (-r) * (((r : ℂ) * w) ^ n / (Nat.factorial n : ℂ)) :=
    funext fun n ↦ by
      rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]; ring
  rw [hterm, h0.tsum_eq, ← Complex.exp_add]; congr 1; ring

/-- A finite pairwise-disjoint measurable partition of finite `ℓ`-intensity with complex weights. -/
public structure PoissonPartition (L : Type*) [MeasurableSpace L] (ℓ : Measure L) where
  /-- Number of partition cells. -/
  card : ℕ
  /-- Measurable partition cells. -/
  sets : Fin card → Set L
  /-- Measurability of each cell. -/
  measurable : ∀ i, MeasurableSet (sets i)
  /-- Finite intensity of each cell. -/
  measure_lt_top : ∀ i, ℓ (sets i) < ⊤
  /-- Pairwise disjointness of the cells. -/
  disjoint : Pairwise (Disjoint on sets)
  /-- Complex weight on each cell. -/
  coeff : Fin card → ℂ

/-- Empty finite-intensity partition (zero cells). -/
@[expose] public def PoissonPartition.empty (L : Type*) [MeasurableSpace L] (ℓ : Measure L) :
    PoissonPartition L ℓ :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i, Fin.elim0⟩

/-- Doléans–Dade Poisson Wick exponential evaluated on a finite cell family and weights. -/
public def poissonWickFun {L : Type*} [MeasurableSpace L] (ℓ : Measure L) {m : ℕ}
    (A : Fin m → Set L) (c : Fin m → ℂ) (θ : Measure L) : ℂ :=
  Complex.exp (- ∑ i : Fin m, c i * ((ℓ (A i)).toReal : ℂ)) *
    ∏ i : Fin m, (1 + c i) ^ ⌊(θ (A i)).toNNReal⌋₊

/-- Fourier-phase weight `exp (-I * t i) - 1` yielding oscillatory Wick exponentials. -/
public def poissonFourierCoeff {m : ℕ} (t : Fin m → ℝ) : Fin m → ℂ :=
  fun i ↦ Complex.exp (-Complex.I * (t i : ℂ)) - 1

private def simpleStepLp {L : Type*} [MeasurableSpace L] {ℓ : Measure L} {m : ℕ}
    (A : Fin m → Set L) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, ℓ (A i) < ⊤) (c : Fin m → ℂ) : Lp ℂ 2 ℓ :=
  ∑ i : Fin m, c i • indicatorConstLp 2 (hA i) ((hfin i)).ne (1 : ℂ)

private lemma measurable_natFloor_toNNReal {L : Type*} [MeasurableSpace L] {B : Set L}
    (hB : MeasurableSet B) : Measurable (fun θ : Measure L ↦ ⌊(θ B).toNNReal⌋₊) :=
  Nat.floor_mono.measurable.comp (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe hB))

/-- Measurability of `poissonWickFun` on `Measure L`. -/
public theorem measurable_poissonWickFun {L : Type*} [MeasurableSpace L] (ℓ : Measure L) {m : ℕ}
    {A : Fin m → Set L} (hA : ∀ i, MeasurableSet (A i)) (c : Fin m → ℂ) :
    Measurable (poissonWickFun ℓ A c) :=
  measurable_const.mul <| Finset.measurable_fun_prod Finset.univ fun i _ ↦
    Measurable.of_discrete.comp (measurable_natFloor_toNNReal (hA i))

private lemma integrable_and_integral_prod_pow_poissonLaw {L : Type*} [MeasurableSpace L]
    {ℓ : Measure L} [SigmaFinite ℓ] {m : ℕ} {A : Fin m → Set L} (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, ℓ (A i) < ⊤) (hdisj : Pairwise (Disjoint on A)) (w : Fin m → ℂ) :
    Integrable (fun θ : Measure L ↦ ∏ i : Fin m, (w i) ^ ⌊(θ (A i)).toNNReal⌋₊) ℓ.poissonLaw ∧
      ∫ θ : Measure L, ∏ i : Fin m, (w i) ^ ⌊(θ (A i)).toNNReal⌋₊ ∂ℓ.poissonLaw =
        Complex.exp (∑ i : Fin m, ((ℓ (A i)).toReal : ℂ) * (w i - 1)) := by
  have hprm := Measure.isPoissonRandomMeasure_poissonLaw ℓ
  let N : Fin m → Measure L → ℕ := fun i θ ↦ ⌊(θ (A i)).toNNReal⌋₊
  have hN_meas : ∀ i, Measurable (N i) := fun i ↦ measurable_natFloor_toNNReal (hA i)
  have hN_indep : iIndepFun N ℓ.poissonLaw := (hprm.iIndepFun hA hfin hdisj).comp
    (fun _ x ↦ ⌊x.toNNReal⌋₊) (fun _ ↦ Nat.floor_mono.measurable.comp ENNReal.measurable_toNNReal)
  have hN_law := fun i ↦ hprm.hasLaw_natFloor (hA i) (hfin i)
  refine ⟨⟨(Finset.measurable_fun_prod Finset.univ fun i _ ↦
      Measurable.of_discrete.comp (hN_meas i)).aestronglyMeasurable, ?_⟩, ?_⟩
  · let X : Fin m → Measure L → ℝ≥0∞ := fun i θ ↦ (‖w i‖₊ : ℝ≥0∞) ^ N i θ
    have hlin := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X
      (hN_indep.comp (fun i n ↦ (‖w i‖₊ : ℝ≥0∞) ^ n) (fun _ ↦ Measurable.of_discrete))
      (fun i ↦ Measurable.of_discrete.comp (hN_meas i))
    have hlt : ∀ i ∈ Finset.univ, (∫⁻ θ : Measure L, X i θ ∂ℓ.poissonLaw) < ⊤ := fun i _ ↦ by
      have hint_θ := (hN_law i).integrable_comp
        (integrable_pow_poissonMeasure (ℓ (A i)).toNNReal ((‖w i‖ : ℝ) : ℂ))
      have hx_eq : ∀ θ, X i θ = ‖((‖w i‖ : ℝ) : ℂ) ^ N i θ‖ₑ := fun θ ↦ by
        rw [eNorm_pow, eNorm_eq_nnNorm, Complex.nnNorm_real,
          Real.nnNorm_of_nonneg (norm_nonneg _)]
        rfl
      rw [funext hx_eq]; exact hint_θ.2
    have henorm : (fun θ : Measure L ↦ ‖∏ i : Fin m, (w i) ^ N i θ‖ₑ) =
        fun θ : Measure L ↦ ∏ i : Fin m, X i θ := funext fun θ ↦ by
      simp only [eNorm_eq_nnNorm, nnNorm_prod, nnNorm_pow, X]; push_cast; rfl
    rw [HasFiniteIntegral, henorm, hlin]; exact ENNReal.prod_lt_top hlt
  · have hprod := hN_indep.integral_fun_prod_comp (fun i ↦ (hN_meas i).aemeasurable)
      (fun i ↦ (Measurable.of_discrete (f := fun n : ℕ ↦ (w i) ^ n)).aestronglyMeasurable)
    change (∫ θ : Measure L, ∏ i : Fin m, (w i) ^ N i θ ∂ℓ.poissonLaw) = _
    rw [hprod, Complex.exp_sum]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hint_map : (∫ θ : Measure L, (w i) ^ N i θ ∂ℓ.poissonLaw) =
        ∫ n : ℕ, (w i) ^ n ∂Measure.map (N i) ℓ.poissonLaw :=
      (integral_map (hN_meas i).aemeasurable
        (Measurable.of_discrete (f := fun n : ℕ ↦ (w i) ^ n)).aestronglyMeasurable).symm
    have hmap_eq : Measure.map (N i) ℓ.poissonLaw = poissonMeasure (ℓ (A i)).toNNReal :=
      (hN_law i).map_eq
    have hreal : ((ℓ (A i)).toNNReal : ℝ) = (ℓ (A i)).toReal := rfl
    exact hint_map.trans (by rw [hmap_eq, integral_pow_poissonMeasure, hreal])

/-- Square-integrability of `poissonWickFun` under `ℓ.poissonLaw`. -/
public theorem memLp_poissonWickFun {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] {m : ℕ} {A : Fin m → Set L} (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, ℓ (A i) < ⊤) (hdisj : Pairwise (Disjoint on A)) (c : Fin m → ℂ) :
    MemLp (poissonWickFun ℓ A c) 2 ℓ.poissonLaw := by
  have hmeas : AEStronglyMeasurable (poissonWickFun ℓ A c) ℓ.poissonLaw :=
    (measurable_poissonWickFun ℓ hA c).aestronglyMeasurable
  refine memLp_two_of_sq hmeas ?_
  let C : ℝ := ‖Complex.exp (- ∑ i : Fin m, c i * ((ℓ (A i)).toReal : ℂ))‖ ^ 2
  have hint := (integrable_and_integral_prod_pow_poissonLaw hA hfin hdisj
    (fun i ↦ ((‖1 + c i‖ ^ 2 : ℝ) : ℂ))).1.norm.const_mul C
  refine hint.mono' (hmeas.norm.pow 2) (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), poissonWickFun, norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [norm_prod, norm_prod, ← Finset.prod_pow]; refine (Finset.prod_congr rfl fun i _ ↦ ?_).le
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

private def wickOfPartition {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] {m : ℕ} {A : Fin m → Set L} (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, ℓ (A i) < ⊤) (hdisj : Pairwise (Disjoint on A)) (c : Fin m → ℂ) :
    Lp ℂ 2 ℓ.poissonLaw :=
  (memLp_poissonWickFun hA hfin hdisj c).toLp (poissonWickFun ℓ A c)

/-- Step function in `Lp ℂ 2 ℓ` associated to a `PoissonPartition`. -/
public def PoissonPartition.step {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    (P : PoissonPartition L ℓ) : Lp ℂ 2 ℓ :=
  simpleStepLp P.sets P.measurable P.measure_lt_top P.coeff

/-- Doléans–Dade Wick exponential in `Lp ℂ 2 ℓ.poissonLaw` associated to a `PoissonPartition`. -/
public def PoissonPartition.wick {L : Type*} [MeasurableSpace L] {ℓ : Measure L} [SigmaFinite ℓ]
    (P : PoissonPartition L ℓ) : Lp ℂ 2 ℓ.poissonLaw :=
  wickOfPartition P.measurable P.measure_lt_top P.disjoint P.coeff

/-- Almost-everywhere evaluation of `PoissonPartition.wick`. -/
public theorem PoissonPartition.wick_coeFn_ae {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] (P : PoissonPartition L ℓ) :
    (⇑P.wick : Measure L → ℂ) =ᵐ[ℓ.poissonLaw] poissonWickFun ℓ P.sets P.coeff :=
  (memLp_poissonWickFun P.measurable P.measure_lt_top P.disjoint P.coeff).coeFn_toLp

/-- Pullback of a `PoissonPartition` along a measure-preserving self-map. -/
public def PoissonPartition.preimage {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    {f : L → L} (hf : MeasurePreserving f ℓ ℓ) (P : PoissonPartition L ℓ) :
    PoissonPartition L ℓ :=
  ⟨P.card, fun i ↦ f ⁻¹' P.sets i, fun i ↦ hf.measurable (P.measurable i), fun i ↦ by
    rw [hf.measure_preimage (P.measurable i).nullMeasurableSet]; exact P.measure_lt_top i,
    fun _ _ hij ↦ (P.disjoint hij).preimage f, P.coeff⟩

/-- The step function of the empty partition is `0`. -/
@[simp]
public theorem PoissonPartition.step_empty {L : Type*} [MeasurableSpace L] (ℓ : Measure L) :
    (PoissonPartition.empty L ℓ).step = 0 := by
  dsimp only [PoissonPartition.step, PoissonPartition.empty, simpleStepLp]
  simp

/-- The Wick exponential of the empty partition is identically `1`. -/
@[simp]
public theorem poissonWickFun_empty {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    (θ : Measure L) :
    poissonWickFun ℓ (PoissonPartition.empty L ℓ).sets
      (PoissonPartition.empty L ℓ).coeff θ = 1 := by
  dsimp only [poissonWickFun, PoissonPartition.empty]
  simp

private lemma inner_indicatorConst_one_same {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    {A : Set L} (hA : MeasurableSet A) (hfin : ℓ A < ⊤) :
    ⟪indicatorConstLp 2 hA hfin.ne (1 : ℂ), indicatorConstLp 2 hA hfin.ne (1 : ℂ)⟫_ℂ =
      ((ℓ A).toReal : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪indicatorConstLp 2 hA hfin.ne (1 : ℂ) x,
      indicatorConstLp 2 hA hfin.ne (1 : ℂ) x⟫_ℂ) =ᵐ[ℓ] A.indicator (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hA) (hμs := hfin.ne)
      (c := (1 : ℂ))] with x hx
    rw [hx, RCLike.inner_apply]; by_cases hxA : x ∈ A <;> simp [hxA]
  rw [integral_congr_ae hae, integral_indicator_const (1 : ℂ) hA, Measure.real_def,
    Complex.real_smul, mul_one]

private lemma inner_indicatorConst_one_disjoint {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    {A B : Set L} (hA : MeasurableSet A) (hAfin : ℓ A < ⊤)
    (hB : MeasurableSet B) (hBfin : ℓ B < ⊤) (hAB : Disjoint A B) :
    ⟪indicatorConstLp 2 hA hAfin.ne (1 : ℂ), indicatorConstLp 2 hB hBfin.ne (1 : ℂ)⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪indicatorConstLp 2 hA hAfin.ne (1 : ℂ) x,
      indicatorConstLp 2 hB hBfin.ne (1 : ℂ) x⟫_ℂ) =ᵐ[ℓ] fun _ ↦ (0 : ℂ) := by
    filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hA) (hμs := hAfin.ne)
        (c := (1 : ℂ)),
      indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hB) (hμs := hBfin.ne) (c := (1 : ℂ))]
      with x hxi hxj
    rw [hxi, hxj, RCLike.inner_apply]
    by_cases hxA : x ∈ A <;> simp [hxA, (Set.disjoint_left.mp hAB ·)]
  rw [integral_congr_ae hae, integral_zero]

private lemma inner_simpleStepLp_same {L : Type*} [MeasurableSpace L] {ℓ : Measure L} {m : ℕ}
    (A : Fin m → Set L) (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, ℓ (A i) < ⊤)
    (hdisj : Pairwise (Disjoint on A)) (c₁ c₂ : Fin m → ℂ) :
    ⟪simpleStepLp A hA hfin c₁, simpleStepLp A hA hfin c₂⟫_ℂ =
      ∑ i : Fin m, starRingEnd ℂ (c₁ i) * c₂ i * ((ℓ (A i)).toReal : ℂ) := by
  simp only [simpleStepLp, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
  · rw [inner_indicatorConst_one_same (hA i) (hfin i)]; ring
  · intro j _ hji
    rw [inner_indicatorConst_one_disjoint (hA j) (hfin j) (hA i) (hfin i) (hdisj hji)]; ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma inner_wickOfPartition_same {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] {m : ℕ} {A : Fin m → Set L} (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, ℓ (A i) < ⊤) (hdisj : Pairwise (Disjoint on A)) (c₁ c₂ : Fin m → ℂ) :
    ⟪wickOfPartition hA hfin hdisj c₁, wickOfPartition hA hfin hdisj c₂⟫_ℂ =
      Complex.exp ⟪simpleStepLp A hA hfin c₁, simpleStepLp A hA hfin c₂⟫_ℂ := by
  rw [L2.inner_def, inner_simpleStepLp_same A hA hfin hdisj c₁ c₂]; let pref : ℂ :=
    Complex.exp (- ∑ i : Fin m, (starRingEnd ℂ (c₁ i) + c₂ i) * ((ℓ (A i)).toReal : ℂ))
  have hae : (fun θ : Measure L ↦
      ⟪wickOfPartition hA hfin hdisj c₁ θ, wickOfPartition hA hfin hdisj c₂ θ⟫_ℂ) =ᵐ[ℓ.poissonLaw]
      fun θ : Measure L ↦ pref *
        ∏ i : Fin m, (starRingEnd ℂ (1 + c₁ i) * (1 + c₂ i)) ^ ⌊(θ (A i)).toNNReal⌋₊ := by
    filter_upwards [(memLp_poissonWickFun hA hfin hdisj c₁).coeFn_toLp,
      (memLp_poissonWickFun hA hfin hdisj c₂).coeFn_toLp] with θ h1 h2
    rw [show wickOfPartition hA hfin hdisj c₁ θ = _ from h1,
      show wickOfPartition hA hfin hdisj c₂ θ = _ from h2,
      poissonWickFun, poissonWickFun, RCLike.inner_apply, map_mul, map_prod, ← Complex.exp_conj]
    simp only [map_neg, map_sum, map_mul, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← Finset.prod_mul_distrib]; congr 1
    · congr 1; rw [add_comm, ← neg_add, neg_inj, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_mul _ _ _).symm
    · exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, mul_pow, mul_comm]
  rw [integral_congr_ae hae, integral_const_mul,
    (integrable_and_integral_prod_pow_poissonLaw hA hfin hdisj
      (fun i ↦ starRingEnd ℂ (1 + c₁ i) * (1 + c₂ i))).2, ← Complex.exp_add]
  congr 1; simp_rw [map_add, map_one]; have hterm : ∀ i : Fin m,
      ((ℓ (A i)).toReal : ℂ) * ((1 + starRingEnd ℂ (c₁ i)) * (1 + c₂ i) - 1) =
        (starRingEnd ℂ (c₁ i) + c₂ i) * ((ℓ (A i)).toReal : ℂ) +
          starRingEnd ℂ (c₁ i) * c₂ i * ((ℓ (A i)).toReal : ℂ) := fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib]; ring

private lemma simpleStepLp_coeFn_ae {L : Type*} [MeasurableSpace L] {ℓ : Measure L} {m : ℕ}
    (A : Fin m → Set L) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, ℓ (A i) < ⊤) (c : Fin m → ℂ) :
    (⇑(simpleStepLp A hA hfin c) : L → ℂ) =ᵐ[ℓ]
      fun x ↦ ∑ i : Fin m, (A i).indicator (fun _ ↦ c i) x := by
  have hterm : ∀ i : Fin m,
      (⇑(c i • indicatorConstLp 2 (hA i) (hfin i).ne (1 : ℂ)) : L → ℂ) =ᵐ[ℓ]
        (A i).indicator (fun _ ↦ c i) := fun i ↦ by
    filter_upwards [Lp.coeFn_smul (c i) (indicatorConstLp 2 (hA i) (hfin i).ne (1 : ℂ)),
      indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hA i) (hμs := (hfin i).ne)
        (c := (1 : ℂ))] with x hsmul hind
    rw [hsmul, Pi.smul_apply, hind]; by_cases hx : x ∈ A i <;> simp [hx]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i : Fin m ↦ c i • indicatorConstLp 2 (hA i) (hfin i).ne (1 : ℂ)),
    ae_all_iff.mpr hterm] with x hsum hi
  change (⇑(∑ i : Fin m, c i • indicatorConstLp 2 (hA i) (hfin i).ne (1 : ℂ)) : L → ℂ) x = _
  rw [hsum, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ hi i

private lemma wickOfPartition_refine {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] {m k : ℕ} {A : Fin m → Set L} (hA : ∀ a, MeasurableSet (A a))
    (hfin : ∀ a, ℓ (A a) < ⊤) (hdisj : Pairwise (Disjoint on A))
    {B : Fin (m * k) → Set L} (hB : ∀ p, MeasurableSet (B p)) (hBfin : ∀ p, ℓ (B p) < ⊤)
    (hBdisj : Pairwise (Disjoint on B)) (e : Fin m × Fin k ≃ Fin (m * k))
    (hcov : ∀ a : Fin m, A a = ⋃ b : Fin k, B (e (a, b))) (c : Fin m → ℂ) :
    wickOfPartition hA hfin hdisj c =
        wickOfPartition hB hBfin hBdisj (fun p ↦ c (e.symm p).1) ∧
      simpleStepLp A hA hfin c =
        simpleStepLp B hB hBfin (fun p ↦ c (e.symm p).1) := by
  have hdisj_b : ∀ a : Fin m, Pairwise (Disjoint on fun b : Fin k ↦ B (e (a, b))) :=
    fun a b₁ b₂ hne ↦ hBdisj (e.injective.ne (by simp [hne]))
  have hℓ_sum : ∀ a : Fin m, (ℓ (A a)).toReal = ∑ b : Fin k, (ℓ (B (e (a, b)))).toReal :=
    fun a ↦ by rw [hcov a, measure_iUnion (hdisj_b a) (fun b ↦ hB (e (a, b))), tsum_fintype,
      ENNReal.toReal_sum (fun b _ ↦ (hBfin (e (a, b))).ne)]
  constructor
  · apply Lp.ext
    filter_upwards [(memLp_poissonWickFun hA hfin hdisj c).coeFn_toLp,
      (memLp_poissonWickFun hB hBfin hBdisj (fun p ↦ c (e.symm p).1)).coeFn_toLp,
      ae_all_iff.mpr fun p ↦ (Measure.isPoissonRandomMeasure_poissonLaw ℓ).ae_exists_eq_natCast
        (hB p) (hBfin p)] with θ h1 h2 hnat
    rw [show wickOfPartition hA hfin hdisj c θ = _ from h1,
      show wickOfPartition hB hBfin hBdisj (fun p ↦ c (e.symm p).1) θ = _ from h2,
      poissonWickFun, poissonWickFun]
    choose n hn using hnat; have hn_fl : ∀ p, ⌊(θ (B p)).toNNReal⌋₊ = n p := fun p ↦ by
      have hp : θ (B p) = (n p : ℝ≥0∞) := hn p
      rw [hp, ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have hθ_sum : ∀ a : Fin m, ⌊(θ (A a)).toNNReal⌋₊ = ∑ b : Fin k, n (e (a, b)) := fun a ↦ by
      have hc : (θ (A a)).toNNReal = ((∑ b : Fin k, n (e (a, b)) : ℕ) : ℝ≥0) := by
        rw [hcov a, measure_iUnion (hdisj_b a) (fun b ↦ hB (e (a, b))), tsum_fintype,
          ENNReal.toNNReal_sum (fun b _ ↦ by
            have hp : θ (B (e (a, b))) = (n (e (a, b)) : ℝ≥0∞) := hn (e (a, b))
            rw [hp]; exact ENNReal.natCast_ne_top _), Nat.cast_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hp : θ (B (e (a, b))) = (n (e (a, b)) : ℝ≥0∞) := hn (e (a, b))
        rw [hp, ENNReal.toNNReal_natCast]
      rw [hc, Nat.floor_natCast]
    congr 1
    · congr 1; simp only [hℓ_sum, Complex.ofReal_sum, Finset.mul_sum]
      rw [← (e.sum_comp (fun p ↦ c (e.symm p).1 * ((ℓ (B p)).toReal : ℂ))), Fintype.sum_prod_type]
      simp_rw [Equiv.symm_apply_apply]
    · rw [← e.prod_comp (fun p ↦ (1 + c (e.symm p).1) ^ ⌊(θ (B p)).toNNReal⌋₊),
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun a _ ↦ ?_; rw [hθ_sum a, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun b _ ↦ by rw [hn_fl (e (a, b)), Equiv.symm_apply_apply]
  · apply Lp.ext
    filter_upwards [simpleStepLp_coeFn_ae A hA hfin c,
      simpleStepLp_coeFn_ae B hB hBfin (fun p ↦ c (e.symm p).1)] with x hxA hxB
    rw [hxA, hxB, ← e.sum_comp (fun p ↦ (B p).indicator (fun _ ↦ c (e.symm p).1) x),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hxa : x ∈ A a
    · obtain ⟨b₀, hxb₀⟩ : ∃ b : Fin k, x ∈ B (e (a, b)) := by
        simpa [hcov a, Set.mem_iUnion] using hxa
      rw [Set.indicator_of_mem hxa, Finset.sum_eq_single b₀]
      · simp [Set.indicator_of_mem hxb₀]
      · intro b _ hbb₀
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj_b a hbb₀.symm) hxb₀) _
      · intro hb₀; exact absurd (Finset.mem_univ b₀) hb₀
    · rw [Set.indicator_of_notMem hxa]
      exact (Finset.sum_eq_zero fun b _ ↦
        Set.indicator_of_notMem (fun hxb ↦ hxa (hcov a ▸ Set.mem_iUnion.mpr ⟨b, hxb⟩)) _).symm

private lemma pairwise_disjoint_cons {L : Type*} {m : ℕ} {A : Fin m → Set L}
    (hdisj : Pairwise (Disjoint on A)) {R : Set L} (hR : ∀ i, Disjoint (A i) R) :
    Pairwise (Disjoint on Fin.cons R A) := fun i j hij ↦ by
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact absurd rfl hij
  · exact (hR _).symm
  · exact hR _
  · exact hdisj fun h ↦ hij (congrArg Fin.succ h)

private lemma iUnion_cons_sdiff_iUnion {L : Type*} {m₁ m₂ : ℕ}
    (A₁ : Fin m₁ → Set L) (A₂ : Fin m₂ → Set L) :
    (⋃ x : Fin (m₁ + 1), (Fin.cons ((⋃ j : Fin m₂, A₂ j) \ ⋃ i : Fin m₁, A₁ i) A₁ :
      Fin (m₁ + 1) → Set L) x) = (⋃ i : Fin m₁, A₁ i) ∪ (⋃ j : Fin m₂, A₂ j) := by
  ext x; constructor
  · rintro hx; rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    induction i using Fin.cases with
    | zero => simp only [Fin.cons_zero, Set.mem_sdiff, Set.mem_iUnion] at hi
              exact Set.mem_union_right _ (Set.mem_iUnion.mpr hi.1)
    | succ i => exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, by simpa using hi⟩)
  · rintro (hx₁ | hx₂)
    · rcases Set.mem_iUnion.mp hx₁ with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i.succ, by simpa using hi⟩
    · by_cases h1 : x ∈ ⋃ i : Fin m₁, A₁ i
      · rcases Set.mem_iUnion.mp h1 with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i.succ, by simpa using hi⟩
      · exact Set.mem_iUnion.mpr ⟨0, by simp [hx₂, h1]⟩

private lemma wickOfPartition_cons_zero {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] {m : ℕ} {A : Fin m → Set L} (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, ℓ (A i) < ⊤) (hdisj : Pairwise (Disjoint on A))
    {R : Set L} (hR : MeasurableSet R) (hRfin : ℓ R < ⊤)
    (hRdisj : ∀ i, Disjoint (A i) R) (c : Fin m → ℂ) :
    wickOfPartition (Fin.cases hR hA) (Fin.cases hRfin hfin)
        (pairwise_disjoint_cons hdisj hRdisj) (Fin.cons 0 c) =
        wickOfPartition hA hfin hdisj c ∧
      simpleStepLp (Fin.cons R A) (Fin.cases hR hA) (Fin.cases hRfin hfin) (Fin.cons 0 c) =
        simpleStepLp A hA hfin c := by
  constructor
  · apply Lp.ext
    filter_upwards [(memLp_poissonWickFun (Fin.cases hR hA) (Fin.cases hRfin hfin)
        (pairwise_disjoint_cons hdisj hRdisj) (Fin.cons 0 c)).coeFn_toLp,
      (memLp_poissonWickFun hA hfin hdisj c).coeFn_toLp] with θ h1 h2
    rw [show wickOfPartition _ _ _ (Fin.cons 0 c) θ = _ from h1,
      show wickOfPartition hA hfin hdisj c θ = _ from h2,
      poissonWickFun, poissonWickFun, Fin.sum_univ_succ, Fin.prod_univ_succ]; simp
  · simp [simpleStepLp, Fin.sum_univ_succ]

private lemma inner_wickOfPartition {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] {m₁ m₂ : ℕ} {A₁ : Fin m₁ → Set L} (hA₁ : ∀ i, MeasurableSet (A₁ i))
    (hfin₁ : ∀ i, ℓ (A₁ i) < ⊤) (hdisj₁ : Pairwise (Disjoint on A₁)) (c₁ : Fin m₁ → ℂ)
    {A₂ : Fin m₂ → Set L} (hA₂ : ∀ j, MeasurableSet (A₂ j))
    (hfin₂ : ∀ j, ℓ (A₂ j) < ⊤) (hdisj₂ : Pairwise (Disjoint on A₂)) (c₂ : Fin m₂ → ℂ) :
    ⟪wickOfPartition hA₁ hfin₁ hdisj₁ c₁, wickOfPartition hA₂ hfin₂ hdisj₂ c₂⟫_ℂ =
      Complex.exp ⟪simpleStepLp A₁ hA₁ hfin₁ c₁, simpleStepLp A₂ hA₂ hfin₂ c₂⟫_ℂ := by
  let U₁ : Set L := ⋃ i : Fin m₁, A₁ i; let U₂ : Set L := ⋃ j : Fin m₂, A₂ j
  have hU₁ : MeasurableSet U₁ := MeasurableSet.iUnion hA₁
  have hU₂ : MeasurableSet U₂ := MeasurableSet.iUnion hA₂
  have hU₁fin : ℓ U₁ < ⊤ := (measure_iUnion_le A₁).trans_lt
    (by rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr fun i _ ↦ hfin₁ i)
  have hU₂fin : ℓ U₂ < ⊤ := (measure_iUnion_le A₂).trans_lt
    (by rw [tsum_fintype]; exact ENNReal.sum_lt_top.mpr fun j _ ↦ hfin₂ j)
  let R₁ : Set L := U₂ \ U₁; let R₂ : Set L := U₁ \ U₂
  have hR₁ : MeasurableSet R₁ := hU₂.diff hU₁; have hR₂ : MeasurableSet R₂ := hU₁.diff hU₂
  have hR₁fin : ℓ R₁ < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hU₂fin
  have hR₂fin : ℓ R₂ < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hU₁fin
  have hR₁disj : ∀ i, Disjoint (A₁ i) R₁ :=
    fun i ↦ Set.disjoint_left.mpr fun x hxi hx ↦ hx.2 (Set.mem_iUnion.mpr ⟨i, hxi⟩)
  have hR₂disj : ∀ j, Disjoint (A₂ j) R₂ :=
    fun j ↦ Set.disjoint_left.mpr fun x hxj hx ↦ hx.2 (Set.mem_iUnion.mpr ⟨j, hxj⟩)
  let A₁' : Fin (m₁ + 1) → Set L := Fin.cons R₁ A₁; let c₁' : Fin (m₁ + 1) → ℂ := Fin.cons 0 c₁
  let A₂' : Fin (m₂ + 1) → Set L := Fin.cons R₂ A₂; let c₂' : Fin (m₂ + 1) → ℂ := Fin.cons 0 c₂
  have hA₁' : ∀ x, MeasurableSet (A₁' x) := Fin.cases hR₁ hA₁
  have hfin₁' : ∀ x, ℓ (A₁' x) < ⊤ := Fin.cases hR₁fin hfin₁
  have hdisj₁' : Pairwise (Disjoint on A₁') := pairwise_disjoint_cons hdisj₁ hR₁disj
  have hA₂' : ∀ y, MeasurableSet (A₂' y) := Fin.cases hR₂ hA₂
  have hfin₂' : ∀ y, ℓ (A₂' y) < ⊤ := Fin.cases hR₂fin hfin₂
  have hdisj₂' : Pairwise (Disjoint on A₂') := pairwise_disjoint_cons hdisj₂ hR₂disj
  obtain ⟨hw1, hs1⟩ := wickOfPartition_cons_zero hA₁ hfin₁ hdisj₁ hR₁ hR₁fin hR₁disj c₁
  obtain ⟨hw2, hs2⟩ := wickOfPartition_cons_zero hA₂ hfin₂ hdisj₂ hR₂ hR₂fin hR₂disj c₂
  have hunion₁ := iUnion_cons_sdiff_iUnion A₁ A₂
  have hunion₂ := (iUnion_cons_sdiff_iUnion A₂ A₁).trans (Set.union_comm _ _)
  let e := finProdFinEquiv (m := m₁ + 1) (n := m₂ + 1)
  let B : Fin ((m₁ + 1) * (m₂ + 1)) → Set L := fun t ↦ A₁' (e.symm t).1 ∩ A₂' (e.symm t).2
  have hB : ∀ t, MeasurableSet (B t) := fun t ↦ (hA₁' _).inter (hA₂' _)
  have hBfin : ∀ t, ℓ (B t) < ⊤ :=
    fun t ↦ lt_of_le_of_lt (measure_mono Set.inter_subset_left) (hfin₁' _)
  have hBdisj : Pairwise (Disjoint on B) := fun t₁ t₂ hne ↦ by
    have hp := e.symm.injective.ne hne
    by_cases hx : (e.symm t₁).1 = (e.symm t₂).1
    · exact (hdisj₂' fun hy ↦ hp (Prod.ext hx hy)).mono
        Set.inter_subset_right Set.inter_subset_right
    · exact (hdisj₁' hx).mono Set.inter_subset_left Set.inter_subset_left
  have hcov₁ : ∀ x, A₁' x = ⋃ y, B (e (x, y)) := fun x ↦ by
    have hsub : A₁' x ⊆ ⋃ y, A₂' y := hunion₂ ▸ (Set.subset_iUnion A₁' x).trans hunion₁.subset
    rw [← Set.inter_eq_left.mpr hsub, Set.inter_iUnion]
    exact Set.iUnion_congr fun y ↦ by simp [B]
  obtain ⟨hw1', hs1'⟩ := wickOfPartition_refine hA₁' hfin₁' hdisj₁' hB hBfin hBdisj e hcov₁ c₁'
  let e' := finProdFinEquiv (m := m₂ + 1) (n := m₁ + 1)
  let e_comm : Fin ((m₂ + 1) * (m₁ + 1)) ≃ Fin ((m₁ + 1) * (m₂ + 1)) :=
    e'.symm.trans ((Equiv.prodComm (Fin (m₂ + 1)) (Fin (m₁ + 1))).trans e)
  let B₂ : Fin ((m₂ + 1) * (m₁ + 1)) → Set L := fun s ↦ B (e_comm s)
  have hB₂ := fun s ↦ hB (e_comm s); have hB₂fin := fun s ↦ hBfin (e_comm s)
  have hB₂disj : Pairwise (Disjoint on B₂) := fun _ _ h ↦ hBdisj (e_comm.injective.ne h)
  have hcov₂ : ∀ y, A₂' y = ⋃ x, B₂ (e' (y, x)) := fun y ↦ by
    have hsub : A₂' y ⊆ ⋃ x, A₁' x := hunion₁ ▸ (Set.subset_iUnion A₂' y).trans hunion₂.subset
    rw [← Set.inter_eq_left.mpr hsub, Set.inter_iUnion]
    exact Set.iUnion_congr fun x ↦ by simp [B₂, B, e_comm, Set.inter_comm]
  obtain ⟨hw2', hs2'⟩ :=
    wickOfPartition_refine hA₂' hfin₂' hdisj₂' hB₂ hB₂fin hB₂disj e' hcov₂ c₂'
  have hB_eq_w : wickOfPartition hB₂ hB₂fin hB₂disj (fun s ↦ c₂' (e'.symm s).1) =
      wickOfPartition hB hBfin hBdisj (fun t ↦ c₂' (e.symm t).2) := by
    apply Lp.ext
    filter_upwards [(memLp_poissonWickFun hB₂ hB₂fin hB₂disj _).coeFn_toLp,
      (memLp_poissonWickFun hB hBfin hBdisj _).coeFn_toLp] with θ h1 h2
    rw [show (wickOfPartition hB₂ hB₂fin hB₂disj fun s ↦ c₂' (e'.symm s).1) θ = _ from h1,
      show (wickOfPartition hB hBfin hBdisj fun t ↦ c₂' (e.symm t).2) θ = _ from h2,
      poissonWickFun, poissonWickFun,
      ← e_comm.sum_comp (fun t ↦ c₂' (e.symm t).2 * ((ℓ (B t)).toReal : ℂ)),
      ← e_comm.prod_comp (fun t ↦ (1 + c₂' (e.symm t).2) ^ ⌊(θ (B t)).toNNReal⌋₊)]
    simp [e_comm]
  have hB_eq_s : simpleStepLp B₂ hB₂ hB₂fin (fun s ↦ c₂' (e'.symm s).1) =
      simpleStepLp B hB hBfin (fun t ↦ c₂' (e.symm t).2) := by
    simpa [simpleStepLp, B₂, e_comm] using e_comm.sum_comp
      (fun t ↦ c₂' (e.symm t).2 • indicatorConstLp 2 (hB t) (hBfin t).ne (1 : ℂ))
  rw [← hw1, hw1', ← hw2, hw2', hB_eq_w,
    inner_wickOfPartition_same hB hBfin hBdisj (fun t ↦ c₁' (e.symm t).1)
      (fun t ↦ c₂' (e.symm t).2), ← hs1, hs1', ← hs2, hs2', hB_eq_s]

/-- Reproducing-kernel inner product formula for Doléans–Dade Poisson Wick exponentials. -/
public theorem inner_poissonPartition_wick {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] (P Q : PoissonPartition L ℓ) :
    ⟪P.wick, Q.wick⟫_ℂ = Complex.exp ⟪P.step, Q.step⟫_ℂ :=
  inner_wickOfPartition P.measurable P.measure_lt_top P.disjoint P.coeff
    Q.measurable Q.measure_lt_top Q.disjoint Q.coeff

end WickExponentials

/-! ### 3. Density of Poisson Wick Exponentials in $L^2(\ell^*; \mathbb{C})$ -/

section ChaosDensity

private lemma simpleStepLp_inter {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    (P : PoissonPartition L ℓ) {V : Set L} (hV : MeasurableSet V)
    (hvan : ∀ᵐ x ∂ℓ, x ∉ V → (P.step : L → ℂ) x = 0) :
    simpleStepLp (fun i ↦ P.sets i ∩ V) (fun i ↦ (P.measurable i).inter hV)
      (fun i ↦ lt_of_le_of_lt (measure_mono Set.inter_subset_left) (P.measure_lt_top i))
      P.coeff = P.step := by
  apply Lp.ext
  filter_upwards [simpleStepLp_coeFn_ae (fun i ↦ P.sets i ∩ V)
      (fun i ↦ (P.measurable i).inter hV)
      (fun i ↦ lt_of_le_of_lt (measure_mono Set.inter_subset_left) (P.measure_lt_top i)) P.coeff,
    simpleStepLp_coeFn_ae P.sets P.measurable P.measure_lt_top P.coeff, hvan] with x h1 h2 hxvan
  rw [h1]
  by_cases hxV : x ∈ V
  · change _ = (P.step : L → ℂ) x; rw [show (P.step : L → ℂ) x = _ from h2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hxi : x ∈ P.sets i <;> simp [hxi, hxV]
  · rw [hxvan hxV]
    exact Finset.sum_eq_zero fun i _ ↦
      Set.indicator_of_notMem (fun hx ↦ hxV ((Set.mem_inter_iff x (P.sets i) V).mp hx).2) _

private lemma exists_poissonPartition_eq_simpleFunc {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) (s : Lp.simpleFunc ℂ 2 ℓ) :
    ∃ P : PoissonPartition L ℓ, (s : Lp ℂ 2 ℓ) = P.step := by
  induction s using Lp.simpleFunc.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) with
  | @indicatorConst c s hs hμs =>
      refine ⟨⟨1, fun _ ↦ s, fun _ ↦ hs, fun _ ↦ hμs,
        fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)), fun _ ↦ c⟩, ?_⟩
      change (indicatorConstLp 2 hs hμs.ne c : Lp ℂ 2 ℓ) = _
      simp only [PoissonPartition.step, simpleStepLp, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul c (indicatorConstLp 2 hs hμs.ne (1 : ℂ)),
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hs) (hμs := hμs.ne) (c := c),
        indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ))] with
        x hsmul hc h1
      rw [hc, hsmul, Pi.smul_apply, h1]; by_cases hx : x ∈ s <;> simp [hx]
  | @add f g hf hg hdisj ihf ihg =>
      rcases ihf with ⟨P₁, hP₁⟩; rcases ihg with ⟨P₂, hP₂⟩
      let V : Set L := f ⁻¹' ({0}ᶜ); have hV : MeasurableSet V := f.measurableSet_preimage {0}ᶜ
      have hvan₁ : ∀ᵐ x ∂ℓ, x ∉ V → (P₁.step : L → ℂ) x = 0 := by
        filter_upwards [hP₁ ▸ (Lp.simpleFunc.toSimpleFunc_eq_toFun _).symm.trans
          (Lp.simpleFunc.toSimpleFunc_toLp f hf)] with x hx hxV
        exact hx.trans (by simpa [V] using hxV)
      have hvan₂ : ∀ᵐ x ∂ℓ, x ∉ Vᶜ → (P₂.step : L → ℂ) x = 0 := by
        filter_upwards [hP₂ ▸ (Lp.simpleFunc.toSimpleFunc_eq_toFun _).symm.trans
          (Lp.simpleFunc.toSimpleFunc_toLp g hg)] with x hx hxVc
        exact hx.trans (Function.notMem_support.mp
          (Set.disjoint_left.mp hdisj (by simpa [V] using hxVc)))
      let A₁ := fun i ↦ P₁.sets i ∩ V; let A₂ := fun j ↦ P₂.sets j ∩ Vᶜ
      let A : Fin (P₁.card + P₂.card) → Set L := Fin.addCases A₁ A₂
      have hA : ∀ k, MeasurableSet (A k) := Fin.addCases (motive := fun k ↦ MeasurableSet (A k))
        (fun i ↦ by simp only [A, Fin.addCases_left]; exact (P₁.measurable i).inter hV)
        (fun j ↦ by simp only [A, Fin.addCases_right]; exact (P₂.measurable j).inter hV.compl)
      have hfin : ∀ k, ℓ (A k) < ⊤ := Fin.addCases (motive := fun k ↦ ℓ (A k) < ⊤)
        (fun i ↦ by simp only [A, Fin.addCases_left]
                    exact lt_of_le_of_lt (measure_mono Set.inter_subset_left)
                        (P₁.measure_lt_top i))
        (fun j ↦ by simp only [A, Fin.addCases_right]
                    exact lt_of_le_of_lt (measure_mono Set.inter_subset_left)
                        (P₂.measure_lt_top j))
      have hdisjA : Pairwise (Disjoint on A) := fun k₁ k₂ hne ↦
        Fin.addCases (motive := fun k₁ ↦ ∀ k₂, k₁ ≠ k₂ → Disjoint (A k₁) (A k₂))
          (fun i₁ k₂ hne ↦ Fin.addCases (motive := fun k₂ ↦ Fin.castAdd P₂.card i₁ ≠ k₂ →
              Disjoint (A (Fin.castAdd P₂.card i₁)) (A k₂))
            (fun i₂ h ↦ by simp only [A, Fin.addCases_left]; exact (P₁.disjoint fun hi ↦
              h (congrArg _ hi)).mono Set.inter_subset_left Set.inter_subset_left)
            (fun j _ ↦ by
              simp only [A, Fin.addCases_left, Fin.addCases_right]
              exact disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
            k₂ hne)
          (fun j₁ k₂ hne ↦ Fin.addCases (motive := fun k₂ ↦ Fin.natAdd P₁.card j₁ ≠ k₂ →
              Disjoint (A (Fin.natAdd P₁.card j₁)) (A k₂))
            (fun i _ ↦ by
              simp only [A, Fin.addCases_left, Fin.addCases_right]
              exact disjoint_compl_left.mono Set.inter_subset_right Set.inter_subset_right)
            (fun j₂ h ↦ by simp only [A, Fin.addCases_right]; exact (P₂.disjoint fun hj ↦
              h (congrArg _ hj)).mono Set.inter_subset_left Set.inter_subset_left)
            k₂ hne) k₁ k₂ hne
      refine ⟨⟨P₁.card + P₂.card, A, hA, hfin, hdisjA, Fin.addCases P₁.coeff P₂.coeff⟩, ?_⟩
      change (f.toLp hf : Lp ℂ 2 ℓ) + (g.toLp hg : Lp ℂ 2 ℓ) = _
      rw [hP₁, hP₂, ← simpleStepLp_inter P₁ hV hvan₁, ← simpleStepLp_inter P₂ hV.compl hvan₂]
      simp only [PoissonPartition.step, simpleStepLp, Fin.sum_univ_add]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [A, A₁]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [A, A₂]

/-- Density of finite finite-intensity step functions in `Lp ℂ 2 ℓ`. -/
public theorem dense_span_poissonPartition_step {L : Type*} [MeasurableSpace L] (ℓ : Measure L) :
    Dense (Set.range (fun P : PoissonPartition L ℓ ↦ P.step)) := by
  have hd := (Lp.simpleFunc.denseRange (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (E := ℂ) (μ := ℓ)).closure_range
  have hsub : Set.range ((↑) : Lp.simpleFunc ℂ 2 ℓ → Lp ℂ 2 ℓ) ⊆
      Set.range (fun P : PoissonPartition L ℓ ↦ P.step) := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨P, hP⟩ := exists_poissonPartition_eq_simpleFunc ℓ s
    exact ⟨P, hP.symm⟩
  exact fun x ↦ closure_mono hsub (by rw [hd]; exact Set.mem_univ x)

/-- Density of exponential coherent states `expVec (g i)` whenever `g` has dense range. -/
public theorem dense_span_expVec_of_dense_range {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (g : ι → H) (hdense : Dense (Set.range g)) :
    Dense (Submodule.span ℂ (Set.range (fun i ↦ SymmetricFock.expVec (g i))) :
      Set (SymmetricFock.SymFock H)) := by
  let S : Submodule ℂ (SymmetricFock.SymFock H) :=
    Submodule.span ℂ (Set.range (fun i ↦ SymmetricFock.expVec (g i)))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← top_le_iff,
    ← (Submodule.dense_iff_topologicalClosure_eq_top).mp SymmetricFock.dense_span_range_expVec]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    S.isClosed_topologicalClosure
  rintro _ ⟨h, rfl⟩; have himg : SymmetricFock.expVec '' Set.range g ⊆
      (S.topologicalClosure : Set (SymmetricFock.SymFock H)) := by
    rintro _ ⟨y, ⟨i, rfl⟩, rfl⟩
    exact Submodule.le_topologicalClosure S (Submodule.subset_span ⟨i, rfl⟩)
  exact S.isClosed_topologicalClosure.closure_eq ▸
    closure_mono himg (image_closure_subset_closure_image SymmetricFock.continuous_expVec
      (Set.mem_image_of_mem _ (hdense h)))

private lemma star_poissonWickFun_fourier_ae {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] {m : ℕ} {A : Fin m → Set L} (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, ℓ (A i) < ⊤) (t : Fin m → ℝ) :
    (fun θ : Measure L ↦ starRingEnd ℂ (poissonWickFun ℓ A (poissonFourierCoeff t) θ))
      =ᵐ[ℓ.poissonLaw] fun θ : Measure L ↦
        starRingEnd ℂ
            (Complex.exp (- ∑ i : Fin m, poissonFourierCoeff t i * ((ℓ (A i)).toReal : ℂ))) *
          Complex.exp (Complex.I * ((∑ i : Fin m, t i * (θ (A i)).toReal : ℝ) : ℂ)) := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (Measure.isPoissonRandomMeasure_poissonLaw ℓ).ae_natCast_natFloor_eq (hA i) (hfin i)]
    with θ hnat
  rw [poissonWickFun, map_mul, map_prod]; congr 1
  have hterm : ∀ i : Fin m,
      starRingEnd ℂ ((1 + poissonFourierCoeff t i) ^ ⌊(θ (A i)).toNNReal⌋₊) =
        Complex.exp (Complex.I * ((t i * (θ (A i)).toReal : ℝ) : ℂ)) := fun i ↦ by
    have h1c : starRingEnd ℂ (1 + poissonFourierCoeff t i) = Complex.exp (Complex.I * (t i : ℂ)) :=
      by simp [poissonFourierCoeff, ← Complex.exp_conj]
    have hr : ((⌊(θ (A i)).toNNReal⌋₊ : ℕ) : ℂ) = ((θ (A i)).toReal : ℂ) :=
      congrArg Complex.ofReal (by simpa using congrArg ENNReal.toReal (hnat i))
    rw [map_pow, h1c, ← exp_natCast_mul, hr, Complex.ofReal_mul]; congr 1; ring
  simp_rw [hterm, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]

/-- Uniform bound on the modulus of oscillatory Fourier-phase Poisson Wick exponentials. -/
public theorem exists_bound_norm_star_poissonWickFun_fourier {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) {m : ℕ} (A : Fin m → Set L) (t : Fin m → ℝ) :
    ∃ M : ℝ, ∀ θ : Measure L,
      ‖starRingEnd ℂ (poissonWickFun ℓ A (poissonFourierCoeff t) θ)‖ ≤ M := by
  refine ⟨‖Complex.exp (- ∑ i : Fin m, poissonFourierCoeff t i * ((ℓ (A i)).toReal : ℂ))‖,
    fun θ ↦ le_of_eq ?_⟩
  rw [RCLike.norm_conj, poissonWickFun, norm_mul, norm_prod]
  have hprod1 : (∏ i : Fin m, ‖(1 + poissonFourierCoeff t i) ^ ⌊(θ (A i)).toNNReal⌋₊‖) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      have h1 : 1 + poissonFourierCoeff t i = Complex.exp (Complex.I * ((-t i : ℝ) : ℂ)) := by
        simp only [poissonFourierCoeff, add_sub_cancel, Complex.ofReal_neg]; congr 1; ring
      rw [norm_pow, h1, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [hprod1, mul_one]

private lemma setIntegral_preimage_eq_zero_of_real_fourier {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {π : Ω → (Fin m → ℝ)} (hπ : Measurable π)
    {E : Set (Fin m → ℝ)} (hE : MeasurableSet E) {f : Ω → ℝ} (hf : Integrable f μ)
    (hf_char : ∀ t : Fin m → ℝ,
      ∫ ω, (f ω : ℂ) * Complex.exp (Complex.I * ((∑ i : Fin m, t i * π ω i : ℝ) : ℂ)) ∂μ = 0) :
    ∫ ω in π ⁻¹' E, f ω ∂μ = 0 := by
  let fp : Ω → ℝ := fun ω ↦ max (f ω) 0; let fn : Ω → ℝ := fun ω ↦ max (-f ω) 0
  have hfp_int := hf.pos_part; have hfn_int := hf.neg_part
  let νp := (μ.withDensity (fun ω ↦ ENNReal.ofReal (fp ω))).map π
  let νn := (μ.withDensity (fun ω ↦ ENNReal.ofReal (fn ω))).map π
  have : IsFiniteMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (fp ω))) :=
    isFiniteMeasure_withDensity_ofReal hfp_int.2
  have : IsFiniteMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (fn ω))) :=
    isFiniteMeasure_withDensity_ofReal hfn_int.2
  have : IsFiniteMeasure νp := Measure.isFiniteMeasure_map _ π
  have : IsFiniteMeasure νn := Measure.isFiniteMeasure_map _ π
  have hchar_eq : charFunDual νp = charFunDual νn := by
    ext L; let t : Fin m → ℝ := fun i ↦ L (Pi.single i 1)
    have hL_eval : ∀ q : Fin m → ℝ, L q = ∑ i : Fin m, t i * q i := fun q ↦ by
      have hq : q = ∑ i : Fin m, q i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      nth_rw 1 [hq]; rw [map_sum]; simp only [map_smul, smul_eq_mul, t, mul_comm]
    have hexp_meas : AEStronglyMeasurable
        (fun ω ↦ Complex.exp (Complex.I * ((∑ i : Fin m, t i * π ω i : ℝ) : ℂ))) μ :=
      (Complex.continuous_exp.comp (by fun_prop : Continuous fun x : Fin m → ℝ ↦
        Complex.I * ((∑ i : Fin m, t i * x i : ℝ) : ℂ))).measurable.comp
        hπ |>.aestronglyMeasurable
    have hbdd : ∀ ω, ‖Complex.exp (Complex.I * ((∑ i : Fin m, t i * π ω i : ℝ) : ℂ))‖ ≤ 1 :=
      fun ω ↦ by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have heval : ∀ φ : Ω → ℝ, Integrable φ μ → (∀ ω, 0 ≤ φ ω) →
        charFunDual ((μ.withDensity (fun ω ↦ ENNReal.ofReal (φ ω))).map π) L =
        ∫ ω, (φ ω : ℂ) * Complex.exp (Complex.I * ((∑ i, t i * π ω i : ℝ) : ℂ)) ∂μ :=
      fun φ _ hφ0 ↦ by
        rw [charFunDual_apply, integral_map hπ.aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop)),
          integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
          simp only [ENNReal.toReal_ofReal (hφ0 ω), hL_eval (π ω), Complex.real_smul,
            mul_comm Complex.I])
    rw [heval fp hfp_int (fun _ ↦ le_max_right _ _),
      heval fn hfn_int (fun _ ↦ le_max_right _ _), ← sub_eq_zero]
    have hsub := integral_sub (hfp_int.ofReal.mul_bdd hexp_meas (Eventually.of_forall hbdd))
      (hfn_int.ofReal.mul_bdd hexp_meas (Eventually.of_forall hbdd))
    refine (hsub.symm.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_))).trans
      (hf_char t)
    dsimp only; rw [← sub_mul, ← map_sub, max_zero_sub_max_neg_zero_eq_self]; rfl
  have hset := congrArg (fun ν : Measure (Fin m → ℝ) ↦ (ν E).toReal)
    (Measure.ext_of_charFunDual hchar_eq)
  have hset_int : ∀ φ : Ω → ℝ, Integrable φ μ → (∀ ω, 0 ≤ φ ω) →
      ((μ.withDensity (fun ω ↦ ENNReal.ofReal (φ ω))).map π E).toReal =
      ∫ ω in π ⁻¹' E, φ ω ∂μ := fun φ hφ hφ0 ↦ by
    rw [Measure.map_apply hπ hE, withDensity_apply _ (hπ hE),
      ← integral_toReal hφ.1.aemeasurable.restrict.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact setIntegral_congr_fun (hπ hE) fun ω _ ↦ ENNReal.toReal_ofReal (hφ0 ω)
  rw [hset_int fp hfp_int (fun _ ↦ le_max_right _ _),
    hset_int fn hfn_int (fun _ ↦ le_max_right _ _), ← sub_eq_zero,
    ← integral_sub hfp_int.integrableOn hfn_int.integrableOn] at hset
  exact (setIntegral_congr_fun (hπ hE) fun ω _ ↦
    max_zero_sub_max_neg_zero_eq_self (f ω)).symm.trans hset

private lemma setIntegral_preimage_eq_zero_of_fourier {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {π : Ω → (Fin m → ℝ)} (hπ : Measurable π)
    {F : Ω → ℂ} (hF : Integrable F μ)
    (hfour : ∀ t : Fin m → ℝ,
      ∫ ω, Complex.exp (Complex.I * ((∑ i : Fin m, t i * π ω i : ℝ) : ℂ)) * F ω ∂μ = 0)
    {E : Set (Fin m → ℝ)} (hE : MeasurableSet E) :
    ∫ ω in π ⁻¹' E, F ω ∂μ = 0 := by
  let phase : (Fin m → ℝ) → Ω → ℝ := fun t ω ↦ ∑ i : Fin m, t i * π ω i
  have hexp_meas :
      ∀ t, AEStronglyMeasurable (fun ω ↦ Complex.exp (Complex.I * (phase t ω : ℂ))) μ :=
    fun t ↦ (Complex.continuous_exp.comp (by fun_prop : Continuous fun x : Fin m → ℝ ↦
      Complex.I * ((∑ i : Fin m, t i * x i : ℝ) : ℂ))).measurable.comp hπ |>.aestronglyMeasurable
  have hbdd : ∀ t ω, ‖Complex.exp (Complex.I * (phase t ω : ℂ))‖ ≤ (1 : ℝ) :=
    fun t ω ↦ by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hfour' : ∀ t, ∫ ω, F ω * Complex.exp (Complex.I * (phase t ω : ℂ)) ∂μ = 0 :=
    fun t ↦ by simpa only [mul_comm (F _)] using hfour t
  have hre_im : ∀ t : Fin m → ℝ,
      (∫ ω, ((F ω).re : ℂ) * Complex.exp (Complex.I * (phase t ω : ℂ)) ∂μ = 0) ∧
      (∫ ω, ((F ω).im : ℂ) * Complex.exp (Complex.I * (phase t ω : ℂ)) ∂μ = 0) := fun t ↦ by
    have hneg_conj :
        ∫ ω, starRingEnd ℂ (F ω) * Complex.exp (Complex.I * (phase t ω : ℂ)) ∂μ = 0 := by
      have hc := congrArg (starRingEnd ℂ) (hfour' (-t)); rw [map_zero, ← integral_conj] at hc
      refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans hc
      rw [map_mul, ← Complex.exp_conj]; congr 2
      simp only [phase, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg,
        Complex.ofReal_sum, Complex.ofReal_mul, map_mul, map_neg, map_sum, Complex.conj_I,
        Complex.conj_ofReal]; ring
    have hi1 := hF.mul_bdd (hexp_meas t) (Eventually.of_forall (hbdd t))
    have hF_conj : Integrable (fun ω ↦ starRingEnd ℂ (F ω)) μ :=
      ⟨Complex.continuous_conj.comp_aestronglyMeasurable hF.1,
        by simpa [HasFiniteIntegral] using hF.2⟩
    have hi2 := hF_conj.mul_bdd (hexp_meas t) (Eventually.of_forall (hbdd t))
    have hsum := integral_add hi1 hi2; rw [hfour' t, hneg_conj, add_zero] at hsum
    have hsub := integral_sub hi1 hi2; rw [hfour' t, hneg_conj, sub_zero] at hsub
    refine ⟨?_, ?_⟩
    · have hid : (fun ω ↦ ((F ω).re : ℂ) * Complex.exp (Complex.I * (phase t ω : ℂ))) =
          fun ω ↦ (2 : ℂ)⁻¹ * (F ω * Complex.exp (Complex.I * (phase t ω : ℂ)) +
            starRingEnd ℂ (F ω) * Complex.exp (Complex.I * (phase t ω : ℂ))) := funext fun ω ↦ by
        rw [← add_mul, ← mul_assoc]; congr 1; apply Complex.ext <;> simp; ring
      rw [hid, integral_const_mul, show (∫ ω, F ω * _ + _ ∂μ) = 0 from hsum, mul_zero]
    · have hid : (fun ω ↦ ((F ω).im : ℂ) * Complex.exp (Complex.I * (phase t ω : ℂ))) =
          fun ω ↦ -(Complex.I / 2) * (F ω * Complex.exp (Complex.I * (phase t ω : ℂ)) -
            starRingEnd ℂ (F ω) * Complex.exp (Complex.I * (phase t ω : ℂ))) := funext fun ω ↦ by
        rw [← sub_mul, ← mul_assoc]; congr 1; apply Complex.ext <;> simp; ring
      rw [hid, integral_const_mul, show (∫ ω, F ω * _ - _ ∂μ) = 0 from hsub, mul_zero]
  have hre : Integrable (fun ω ↦ (F ω).re) μ := hF.re
  have him : Integrable (fun ω ↦ (F ω).im) μ := hF.im
  have hre0 := setIntegral_preimage_eq_zero_of_real_fourier hπ hE hre fun t ↦ (hre_im t).1
  have him0 := setIntegral_preimage_eq_zero_of_real_fourier hπ hE him fun t ↦ (hre_im t).2
  have hsum : ∫ ω in π ⁻¹' E, F ω ∂μ = (∫ ω in π ⁻¹' E, ((F ω).re : ℂ) ∂μ) +
      ∫ ω in π ⁻¹' E, Complex.I * ((F ω).im : ℂ) ∂μ := by
    have hre_on : Integrable (fun ω ↦ ((F ω).re : ℂ)) (μ.restrict (π ⁻¹' E)) :=
      (hre.ofReal : Integrable (fun ω ↦ ((F ω).re : ℂ)) μ).integrableOn
    have him_on : Integrable (fun ω ↦ Complex.I * ((F ω).im : ℂ)) (μ.restrict (π ⁻¹' E)) :=
      ((him.ofReal : Integrable (fun ω ↦ ((F ω).im : ℂ)) μ).const_mul Complex.I).integrableOn
    rw [← integral_add hre_on him_on]
    exact setIntegral_congr_fun (hπ hE) fun ω _ ↦ by
      rw [mul_comm Complex.I]; exact (Complex.re_add_im (F ω)).symm
  rw [hsum, integral_complex_ofReal, integral_const_mul, integral_complex_ofReal, hre0, him0]
  simp

/-- Vanishing in `Lp ℂ 2 μ` from vanishing set integrals on a generating `π`-system. -/
public theorem lp_eq_zero_of_piSystem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : Set (Set Ω))
    (hgen : ‹MeasurableSpace Ω› = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C)
    (F : Lp ℂ 2 μ) (hF_int : Integrable (⇑F) μ)
    (hC : ∀ S ∈ C, ∫ ω in S, F ω ∂μ = 0) (huniv : ∫ ω, F ω ∂μ = 0) : F = 0 := by
  have hall := TauCeti.setIntegral_eq_zero_of_isPiSystem le_rfl hgen hpi hF_int huniv hC
  exact Lp.ext ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero F ENNReal.ofNat_ne_top
    (fun _ _ _ ↦ hF_int.integrableOn) (fun s hs _ ↦ hall s hs)).trans
    (Lp.coeFn_zero ℂ 2 μ).symm)

private def finCylinders {L : Type*} [MeasurableSpace L] (ℓ : Measure L) :
    Set (Set (Measure L)) :=
  {S | ∃ (m : ℕ) (A : Fin m → Set L) (_ : ∀ i, MeasurableSet (A i)) (_ : ∀ i, ℓ (A i) < ⊤)
    (E : Set (Fin m → ℝ)), MeasurableSet E ∧
      S = {θ : Measure L | (fun i ↦ (θ (A i)).toReal) ∈ E}}

private lemma setIntegral_finCyl_eq_zero {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] (G : Lp ℂ 2 ℓ.poissonLaw) (hG_int : Integrable (⇑G) ℓ.poissonLaw)
    (hG : ∀ (m : ℕ) (A : Fin m → Set L), (∀ i, MeasurableSet (A i)) →
      (∀ i, ℓ (A i) < ⊤) → Pairwise (Disjoint on A) → ∀ (t : Fin m → ℝ),
      ∫ θ : Measure L,
        Complex.exp (Complex.I * ((∑ i : Fin m, t i * (θ (A i)).toReal : ℝ) : ℂ)) *
          G θ ∂ℓ.poissonLaw = 0)
    (k : ℕ) (C : Fin k → Set L) (hC : ∀ j, MeasurableSet (C j)) (hCfin : ∀ j, ℓ (C j) < ⊤)
    (E : Set (Fin k → ℝ)) (hE : MeasurableSet E) :
    ∫ θ in (fun θ : Measure L ↦ fun j : Fin k ↦ (θ (C j)).toReal) ⁻¹' E,
      G θ ∂ℓ.poissonLaw = 0 := by
  classical
  let ι := {σ : Fin k → Bool // ∃ j : Fin k, σ j = true}
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let A : Fin (Fintype.card ι) → Set L :=
    fun a ↦ ⋂ j : Fin k, if (e.symm a).val j then C j else (C j)ᶜ
  have hA : ∀ a, MeasurableSet (A a) :=
    fun a ↦ MeasurableSet.iInter fun j ↦ by cases (e.symm a).val j <;> simp [hC j]
  have hfin : ∀ a, ℓ (A a) < ⊤ := fun a ↦ by
    obtain ⟨j₀, hj₀⟩ := (e.symm a).property
    exact lt_of_le_of_lt (measure_mono ((Set.iInter_subset _ j₀).trans (by simp [hj₀])))
      (hCfin j₀)
  have hdisj : Pairwise (Disjoint on A) := fun a₁ a₂ ha ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      apply ha (e.symm.injective (Subtype.ext (funext fun j ↦ ?_)))
      have h1 := Set.mem_iInter.mp hx₁ j; have h2 := Set.mem_iInter.mp hx₂ j
      cases hσ1 : (e.symm a₁).val j <;> cases hσ2 : (e.symm a₂).val j <;> simp_all
  let Φ : (Fin (Fintype.card ι) → ℝ) → (Fin k → ℝ) :=
    fun y j ↦ ∑ a : Fin (Fintype.card ι), if (e.symm a).val j then y a else 0
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun j ↦ Finset.measurable_sum Finset.univ
    fun a _ ↦ by cases (e.symm a).val j <;> simp [measurable_pi_apply a]
  let filterJ (j : Fin k) : Finset (Fin (Fintype.card ι)) :=
    Finset.univ.filter fun a ↦ (e.symm a).val j = true
  have hcov : ∀ j : Fin k, C j = ⋃ a ∈ filterJ j, A a := fun j ↦ by
    ext x; simp only [Set.mem_iUnion, filterJ, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop, A]
    refine ⟨fun hx ↦ ?_, fun ⟨a, ha, hxa⟩ ↦ by simpa [ha] using Set.mem_iInter.mp hxa j⟩
    let σ : Fin k → Bool := fun j' ↦ decide (x ∈ C j')
    have hσj : σ j = true := decide_eq_true hx
    exact ⟨e ⟨σ, j, hσj⟩, by simp [hσj], Set.mem_iInter.mpr fun j' ↦ by
      by_cases hj' : x ∈ C j' <;> simp [σ, hj']⟩
  have hae_fin : ∀ᵐ θ ∂ℓ.poissonLaw, ∀ a, θ (A a) < ⊤ :=
    ae_all_iff.mpr fun a ↦ (Measure.isPoissonRandomMeasure_poissonLaw ℓ).ae_lt_top (hA a) (hfin a)
  have hae_set : ((fun θ : Measure L ↦ fun j : Fin k ↦ (θ (C j)).toReal) ⁻¹' E) =ᵐ[ℓ.poissonLaw]
      ((fun θ : Measure L ↦ fun a : Fin (Fintype.card ι) ↦ (θ (A a)).toReal) ⁻¹' (Φ ⁻¹' E)) := by
    filter_upwards [hae_fin] with θ hθ
    suffices (fun j ↦ (θ (C j)).toReal) = Φ (fun a ↦ (θ (A a)).toReal) by
      simp [Set.mem_preimage, this]
    ext j; rw [hcov j, measure_biUnion_finset
      ((hdisj.pairwiseDisjoint _).subset (Finset.filter_subset _ _)) (fun a _ ↦ hA a),
      ENNReal.toReal_sum (fun a _ ↦ (hθ a).ne)]
    simp [Φ, Finset.sum_filter]
  rw [setIntegral_congr_set hae_set]
  exact setIntegral_preimage_eq_zero_of_fourier
    (measurable_pi_iff.mpr fun i ↦ (Measure.measurable_coe (hA i)).ennreal_toReal)
    hG_int (hG (Fintype.card ι) A hA hfin hdisj) (hΦ_meas hE)

private lemma eq_zero_of_integral_exp_eq_zero {L : Type*} [MeasurableSpace L]
    {ℓ : Measure L} [SigmaFinite ℓ] (G : Lp ℂ 2 ℓ.poissonLaw)
    (hG : ∀ (m : ℕ) (A : Fin m → Set L), (∀ i, MeasurableSet (A i)) →
      (∀ i, ℓ (A i) < ⊤) → Pairwise (Disjoint on A) → ∀ (t : Fin m → ℝ),
      ∫ θ : Measure L,
        Complex.exp (Complex.I * ((∑ i : Fin m, t i * (θ (A i)).toReal : ℝ) : ℂ)) *
          G θ ∂ℓ.poissonLaw = 0) :
    G = 0 := by
  have hG_int : Integrable (⇑G) ℓ.poissonLaw := (Lp.memLp G).integrable one_le_two
  let C_full : Set (Set (Measure L)) := {S : Set (Measure L) | MeasurableSet S ∧
      ∃ S₀ ∈ finCylinders ℓ, (S : Set (Measure L)) =ᵐ[ℓ.poissonLaw] S₀}
  have hempty_cyl : (∅ : Set (Measure L)) ∈ finCylinders ℓ :=
    ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ∅, MeasurableSet.empty, by ext; simp⟩
  have huniv_cyl : (Set.univ : Set (Measure L)) ∈ finCylinders ℓ :=
    ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, Set.univ, MeasurableSet.univ,
      by ext; simp⟩
  have huniv_full : (Set.univ : Set (Measure L)) ∈ C_full :=
    ⟨MeasurableSet.univ, Set.univ, huniv_cyl, Filter.EventuallyEqSet.rfl⟩
  have hnull_full : ∀ N : Set (Measure L), MeasurableSet N → ℓ.poissonLaw N = 0 → N ∈ C_full :=
    fun N hN hN0 ↦ ⟨hN, ∅, hempty_cyl, ae_eq_empty.mpr hN0⟩
  have hpi_full : IsPiSystem C_full := by
    rintro S₁ ⟨hS₁, _, ⟨m₁, A₁, hA₁, hfin₁, E₁, hE₁, rfl⟩, hae₁⟩
      S₂ ⟨hS₂, _, ⟨m₂, A₂, hA₂, hfin₂, E₂, hE₂, rfl⟩, hae₂⟩ _
    let A' : Fin (m₁ + m₂) → Set L := Fin.addCases A₁ A₂
    have hA' : ∀ k, MeasurableSet (A' k) := Fin.addCases (motive := fun k ↦ MeasurableSet (A' k))
      (fun i ↦ by simp [A', hA₁ i]) (fun j ↦ by simp [A', hA₂ j])
    have hfin' : ∀ k, ℓ (A' k) < ⊤ := Fin.addCases (motive := fun k ↦ ℓ (A' k) < ⊤)
      (fun i ↦ by simp [A', hfin₁ i]) (fun j ↦ by simp [A', hfin₂ j])
    let p₁ : (Fin (m₁ + m₂) → ℝ) → (Fin m₁ → ℝ) := fun v i ↦ v (Fin.castAdd m₂ i)
    let p₂ : (Fin (m₁ + m₂) → ℝ) → (Fin m₂ → ℝ) := fun v j ↦ v (Fin.natAdd m₁ j)
    refine ⟨hS₁.inter hS₂, _, ⟨m₁ + m₂, A', hA', hfin', p₁ ⁻¹' E₁ ∩ p₂ ⁻¹' E₂,
      ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _) hE₁).inter
        ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _) hE₂), ?_⟩, hae₁.inter hae₂⟩
    ext θ; simp [A', p₁, p₂]
  have hle_gen : MeasurableSpace.generateFrom C_full ≤ Measure.instMeasurableSpace :=
    MeasurableSpace.generateFrom_le fun _ hS ↦ hS.1
  have hgen_full : MeasurableSpace.generateFrom C_full =
      (Measure.instMeasurableSpace : MeasurableSpace (Measure L)) := by
    refine le_antisymm hle_gen <| Measure.measurable_of_measurable_coe (α := L) (β := Measure L)
      (mβ := MeasurableSpace.generateFrom C_full) id fun B hB ↦ ?_
    let D : ℕ → Set L := disjointed (spanningSets ℓ)
    have hD_meas : ∀ k, MeasurableSet (D k) :=
      fun k ↦ MeasurableSet.disjointed (measurableSet_spanningSets ℓ) k
    have hD_fin : ∀ k, ℓ (D k) < ⊤ := fun k ↦
      lt_of_le_of_lt (measure_mono (disjointed_subset _ k)) (measure_spanningSets_lt_top ℓ k)
    let g : ℕ → Measure L → ℝ := fun n θ ↦ ∑ k ∈ Finset.range n, (θ (B ∩ D k)).toReal
    have hg_meas : ∀ n, Measurable[MeasurableSpace.generateFrom C_full] (g n) := fun n ↦
      Finset.measurable_sum (Finset.range n) fun k _ I hI ↦
        MeasurableSpace.measurableSet_generateFrom
          ⟨(Measure.measurable_coe (hB.inter (hD_meas k))).ennreal_toReal hI, _,
            ⟨1, fun _ ↦ B ∩ D k, fun _ ↦ hB.inter (hD_meas k),
              fun _ ↦ lt_of_le_of_lt (measure_mono Set.inter_subset_right) (hD_fin k),
              {v : Fin 1 → ℝ | v 0 ∈ I}, (measurable_pi_apply 0) hI, by ext θ; simp⟩,
            Filter.EventuallyEqSet.rfl⟩
    let h_lim : Measure L → ℝ≥0∞ := fun θ ↦ ⨆ n : ℕ, ENNReal.ofReal (g n θ)
    have hh_meas : Measurable[MeasurableSpace.generateFrom C_full] h_lim :=
      Measurable.iSup (mδ := MeasurableSpace.generateFrom C_full) fun n ↦
        ENNReal.continuous_ofReal.measurable.comp (hg_meas n)
    have hae_finB : ∀ᵐ θ ∂ℓ.poissonLaw, ∀ k : ℕ, θ (B ∩ D k) < ⊤ := ae_all_iff.mpr fun k ↦
      (Measure.isPoissonRandomMeasure_poissonLaw ℓ).ae_lt_top (hB.inter (hD_meas k))
        (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (hD_fin k))
    have hae_lim : h_lim =ᵐ[ℓ.poissonLaw] fun θ : Measure L ↦ θ B := by
      filter_upwards [hae_finB] with θ hθ
      have hgn : ∀ n, ENNReal.ofReal (g n θ) = ∑ k ∈ Finset.range n, θ (B ∩ D k) := fun n ↦ by
        simp only [g, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
        exact Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_toReal (hθ k).ne
      dsimp only [h_lim]; simp_rw [hgn]; rw [← ENNReal.tsum_eq_iSup_nat,
        ← measure_iUnion (fun i j hij ↦ (disjoint_disjointed (spanningSets ℓ) hij).mono
          Set.inter_subset_right Set.inter_subset_right) (fun k ↦ hB.inter (hD_meas k)),
        ← Set.inter_iUnion, iUnion_disjointed, iUnion_spanningSets ℓ, Set.inter_univ]
    intro U hU; let S := (fun θ : Measure L ↦ θ B) ⁻¹' U; let T := h_lim ⁻¹' U
    have hS : MeasurableSet S := (Measure.measurable_coe hB) hU
    have hT_gen : MeasurableSet[MeasurableSpace.generateFrom C_full] T := hh_meas hU
    have hT : MeasurableSet T := hle_gen T hT_gen
    have hST_null : ℓ.poissonLaw (T \ S ∪ S \ T) = 0 := by
      refine measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp hae_lim)
      change ¬ (h_lim θ = θ B); intro h_eq
      have hiff : θ ∈ T ↔ θ ∈ S := by simp only [S, T, Set.mem_preimage, h_eq]
      rcases hθ with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2 (by tauto)
    have hS_eq : S = (T \ (T \ S)) ∪ (S \ T) := by
      ext θ; simp only [Set.mem_union, Set.mem_sdiff]; tauto
    change MeasurableSet[MeasurableSpace.generateFrom C_full] S; rw [hS_eq]
    exact MeasurableSet.union (MeasurableSet.diff hT_gen
      (MeasurableSpace.measurableSet_generateFrom (hnull_full (T \ S) (hT.diff hS)
        (measure_mono_null Set.subset_union_left hST_null))))
      (MeasurableSpace.measurableSet_generateFrom (hnull_full (S \ T) (hS.diff hT)
        (measure_mono_null Set.subset_union_right hST_null)))
  have hC_int : ∀ S ∈ C_full, ∫ θ in S, G θ ∂ℓ.poissonLaw = 0 := by
    rintro S ⟨_, S₀, ⟨m, A, hA, hfin, E, hE, rfl⟩, hSS₀⟩
    exact (setIntegral_congr_set hSS₀).trans
      (setIntegral_finCyl_eq_zero G hG_int hG m A hA hfin E hE)
  exact lp_eq_zero_of_piSystem C_full hgen_full.symm hpi_full G hG_int hC_int
    (by simpa [setIntegral_univ] using hC_int Set.univ huniv_full)

/-- An `Lp ℂ 2 ℓ.poissonLaw` function orthogonal to all oscillatory Poisson Wick exponentials
vanishes identically. -/
public theorem eq_zero_of_integral_star_poissonWickFun_eq_zero {L : Type*} [MeasurableSpace L]
    {ℓ : Measure L} [SigmaFinite ℓ] (G : Lp ℂ 2 ℓ.poissonLaw)
    (hG : ∀ (m : ℕ) (A : Fin m → Set L), (∀ i, MeasurableSet (A i)) →
      (∀ i, ℓ (A i) < ⊤) → Pairwise (Disjoint on A) → ∀ (t : Fin m → ℝ),
      ∫ θ : Measure L,
        starRingEnd ℂ (poissonWickFun ℓ A (poissonFourierCoeff t) θ) * G θ ∂ℓ.poissonLaw = 0) :
    G = 0 := by
  refine eq_zero_of_integral_exp_eq_zero G fun m A hA hfin hdisj t ↦ ?_
  let pref : ℂ :=
    starRingEnd ℂ (Complex.exp (- ∑ i : Fin m, poissonFourierCoeff t i * ((ℓ (A i)).toReal : ℂ)))
  have h0 := hG m A hA hfin hdisj t
  have hae : (fun θ : Measure L ↦
        starRingEnd ℂ (poissonWickFun ℓ A (poissonFourierCoeff t) θ) * G θ)
      =ᵐ[ℓ.poissonLaw] fun θ : Measure L ↦ pref * (Complex.exp
        (Complex.I * ((∑ i : Fin m, t i * (θ (A i)).toReal : ℝ) : ℂ)) * G θ) := by
    filter_upwards [star_poissonWickFun_fourier_ae ℓ hA hfin t] with θ hstar; rw [hstar, mul_assoc]
  rw [integral_congr_ae hae, integral_const_mul, mul_eq_zero] at h0
  exact h0.resolve_left (star_ne_zero.mpr (Complex.exp_ne_zero _))

/-- Density of Doléans–Dade Poisson Wick exponentials in `Lp ℂ 2 ℓ.poissonLaw`. -/
public theorem dense_span_poissonPartition_wick {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] :
    Dense (Submodule.span ℂ
      (Set.range (fun P : PoissonPartition L ℓ ↦ P.wick)) : Set (Lp ℂ 2 ℓ.poissonLaw)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro G hG
  refine eq_zero_of_integral_star_poissonWickFun_eq_zero G fun m A hA hfin hdisj t ↦ ?_
  let P : PoissonPartition L ℓ := ⟨m, A, hA, hfin, hdisj, poissonFourierCoeff t⟩
  have hP0 : ⟪P.wick, G⟫_ℂ = 0 := hG _ (Submodule.subset_span ⟨P, rfl⟩)
  rw [L2.inner_def] at hP0; refine (integral_congr_ae ?_).symm.trans hP0
  filter_upwards [P.wick_coeFn_ae] with θ hPθ; rw [hPθ, RCLike.inner_apply, mul_comm]

end ChaosDensity

/-! ### 4. Wiener–Itô–Poisson Fock Unitary Equivalence -/

section FockUnitaryEquivalence

/-- Canonical unitary equivalence induced by two total families with matching Gram matrices. -/
public def linearIsometryEquivOfDenseFamily {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (f₁ : ι → E₁) (f₂ : ι → E₂) (hinner : ∀ i j, ⟪f₁ i, f₁ j⟫_ℂ = ⟪f₂ i, f₂ j⟫_ℂ)
    (hdense₁ : Dense (Submodule.span ℂ (Set.range f₁) : Set E₁))
    (hdense₂ : Dense (Submodule.span ℂ (Set.range f₂) : Set E₂)) :
    {e : E₁ ≃ₗᵢ[ℂ] E₂ // ∀ i, e (f₁ i) = f₂ i} :=
  let S₁ := Submodule.span ℂ (Set.range f₁)
  let eval₁ := Finsupp.linearCombination ℂ f₁; let eval₂ := Finsupp.linearCombination ℂ f₂
  have hnorm_eval : ∀ α : ι →₀ ℂ, ‖eval₂ α‖ = ‖eval₁ α‖ := fun α ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← RCLike.ofReal_inj (K := ℂ)]
    push_cast; rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K]
    simp only [eval₁, eval₂, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, hinner]
  have hex : ∀ x : S₁, ∃ α : ι →₀ ℂ, eval₁ α = x.val := fun x ↦ by
    change x.val ∈ LinearMap.range (Finsupp.linearCombination ℂ f₁)
    rw [Finsupp.range_linearCombination]; exact x.property
  have huniq : ∀ α β : ι →₀ ℂ, eval₁ α = eval₁ β → eval₂ α = eval₂ β := fun α β h ↦ by
    have h0 := hnorm_eval (α - β)
    rw [map_sub, map_sub, h, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h0; exact h0
  let φ₀ : S₁ →ₗ[ℂ] E₂ :=
    { toFun := fun x ↦ eval₂ (hex x).choose
      map_add' := fun x y ↦ (huniq _ ((hex x).choose + (hex y).choose)
        (by rw [(hex (x + y)).choose_spec, map_add, (hex x).choose_spec,
          (hex y).choose_spec, Submodule.coe_add])).trans (map_add _ _ _)
      map_smul' := fun c x ↦ (huniq _ (c • (hex x).choose)
        (by rw [(hex (c • x)).choose_spec, map_smul, (hex x).choose_spec,
          Submodule.coe_smul])).trans (map_smul _ c _) }
  have hφ₀_norm : ∀ x : S₁, ‖φ₀ x‖ = ‖S₁.subtypeL x‖ := fun x ↦ by
    change ‖eval₂ (hex x).choose‖ = ‖x.val‖; rw [hnorm_eval, (hex x).choose_spec]
  have hdr : DenseRange S₁.subtypeL := by
    rw [denseRange_iff_closure_range]; simpa [S₁] using hdense₁.closure_eq
  let φ : E₁ →ₗᵢ[ℂ] E₂ := φ₀.extendOfIsometry hdr hφ₀_norm
  have hφ_apply : ∀ i : ι, φ (f₁ i) = f₂ i := fun i ↦ by
    let x : S₁ := ⟨f₁ i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hx := LinearMap.extendOfIsometry_eq φ₀ hdr hφ₀_norm x
    change φ (S₁.subtypeL x) = φ₀ x at hx
    rw [show (S₁.subtypeL x : E₁) = f₁ i from rfl] at hx; rw [hx]
    refine (huniq _ (Finsupp.single i 1) ?_).trans (by simp [eval₂])
    rw [(hex x).choose_spec]; simp [eval₁, x]
  have hsurj : Function.Surjective φ := by
    have hsub : (Submodule.span ℂ (Set.range f₂) : Set E₂) ⊆ Set.range φ := fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem _ hmem => rcases hmem with ⟨i, rfl⟩; exact ⟨f₁ i, hφ_apply i⟩
      | zero => exact ⟨0, map_zero φ⟩
      | add _ _ _ _ hx hy =>
          rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩; exact ⟨a + b, map_add φ a b⟩
      | smul c _ _ hx => rcases hx with ⟨a, rfl⟩; exact ⟨c • a, map_smul φ c a⟩
    have hrange_eq : Set.range φ = Set.univ := Set.univ_subset_iff.mp
      ((hdense₂.closure_eq ▸ closure_mono hsub).trans_eq
        φ.isometry.isClosedEmbedding.isClosed_range.closure_eq)
    intro y; rw [← Set.mem_range, hrange_eq]; exact Set.mem_univ y
  ⟨LinearIsometryEquiv.ofSurjective φ hsurj, fun i ↦ by simpa using hφ_apply i⟩

private def poissonFockEquivPair {L : Type*} [MeasurableSpace L] (ℓ : Measure L) [SigmaFinite ℓ] :
    {e : SymmetricFock.SymFock (Lp ℂ 2 ℓ) ≃ₗᵢ[ℂ] Lp ℂ 2 ℓ.poissonLaw //
      ∀ P : PoissonPartition L ℓ, e (SymmetricFock.expVec P.step) = P.wick} :=
  linearIsometryEquivOfDenseFamily
    (fun P : PoissonPartition L ℓ ↦ SymmetricFock.expVec P.step)
    (fun P : PoissonPartition L ℓ ↦ P.wick)
    (fun P Q ↦ (SymmetricFock.inner_expVec P.step Q.step).trans
      (inner_poissonPartition_wick P Q).symm)
    (dense_span_expVec_of_dense_range PoissonPartition.step (dense_span_poissonPartition_step ℓ))
    (dense_span_poissonPartition_wick ℓ)

/-- **Wiener–Itô–Poisson symmetric Fock unitary equivalence**: for any `σ`-finite measure space
`(L, ℓ)`, the symmetric Fock space `SymmetricFock.SymFock (Lp ℂ 2 ℓ)` is canonically unitarily
equivalent to `Lp ℂ 2 ℓ.poissonLaw`. -/
public def poissonFockEquiv {L : Type*} [MeasurableSpace L] (ℓ : Measure L) [SigmaFinite ℓ] :
    SymmetricFock.SymFock (Lp ℂ 2 ℓ) ≃ₗᵢ[ℂ] Lp ℂ 2 ℓ.poissonLaw :=
  (poissonFockEquivPair ℓ).val

private lemma poissonFockEquiv_apply_partition {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] (P : PoissonPartition L ℓ) :
    poissonFockEquiv ℓ (SymmetricFock.expVec P.step) = P.wick :=
  (poissonFockEquivPair ℓ).property P

/-- `poissonFockEquiv` maps the Fock vacuum vector `SymmetricFock.vacuum` to the constant
function `Lp.const 2 ℓ.poissonLaw (1 : ℂ)` in `Lp ℂ 2 ℓ.poissonLaw`. -/
@[simp]
public theorem poissonFockEquiv_vacuum {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] :
    poissonFockEquiv ℓ SymmetricFock.vacuum = Lp.const 2 ℓ.poissonLaw (1 : ℂ) := by
  let P := PoissonPartition.empty L ℓ
  have hwick : P.wick = Lp.const 2 ℓ.poissonLaw (1 : ℂ) := by
    apply Lp.ext
    filter_upwards [P.wick_coeFn_ae, Lp.coeFn_const 2 ℓ.poissonLaw (1 : ℂ)] with θ h1 h2
    rw [h1, h2, poissonWickFun_empty]; rfl
  rw [← SymmetricFock.expVec_zero_vec, ← PoissonPartition.step_empty ℓ,
    poissonFockEquiv_apply_partition ℓ P, hwick]

/-- Evaluation of `poissonFockEquiv` on the exponential vector of an indicator function
`indicatorConstLp 2 hA hfin.ne 1` as the Doléans–Dade Poisson Wick exponential. -/
public theorem poissonFockEquiv_indicatorConst {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] {A : Set L} (hA : MeasurableSet A) (hfin : ℓ A < ⊤) :
    (⇑(poissonFockEquiv ℓ (SymmetricFock.expVec (indicatorConstLp 2 hA hfin.ne (1 : ℂ)))) :
      Measure L → ℂ) =ᵐ[ℓ.poissonLaw]
      fun θ ↦ Complex.exp (- ((ℓ A).toReal : ℂ)) * (2 : ℂ) ^ ⌊(θ A).toNNReal⌋₊ := by
  let P : PoissonPartition L ℓ := ⟨1, fun _ ↦ A, fun _ ↦ hA, fun _ ↦ hfin,
    fun i j hij ↦ False.elim (hij (Subsingleton.elim i j)), fun _ ↦ 1⟩
  have hstep : P.step = indicatorConstLp 2 hA hfin.ne (1 : ℂ) := by
    simp [PoissonPartition.step, simpleStepLp, Finset.univ_unique, Fin.default_eq_zero,
      show P.coeff 0 = (1 : ℂ) from rfl]
  rw [← hstep, poissonFockEquiv_apply_partition ℓ P]; filter_upwards [P.wick_coeFn_ae] with θ hθ
  rw [hθ]; simp [poissonWickFun, P, one_add_one_eq_two]

/-- Pushforward equivariance of `poissonWickFun` under measure-preserving self-maps. -/
public theorem compMeasurePreserving_poissonWickFun {L : Type*} [MeasurableSpace L]
    {ℓ : Measure L} {f : L → L} (hf : MeasurePreserving f ℓ ℓ)
    (P : PoissonPartition L ℓ) (θ : Measure L) :
    poissonWickFun ℓ P.sets P.coeff (θ.map f) =
      poissonWickFun ℓ (P.preimage hf).sets (P.preimage hf).coeff θ := by
  simp only [poissonWickFun, PoissonPartition.preimage]
  have hmeas_eq : ∀ i, ℓ (f ⁻¹' P.sets i) = ℓ (P.sets i) :=
    fun i ↦ hf.measure_preimage (P.measurable i).nullMeasurableSet
  simp_rw [hmeas_eq, Measure.map_apply hf.measurable (P.measurable _)]; rfl

private lemma comp_indicatorConst_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f₁ f₂ : Ω → Ω} (hf₁ : MeasurePreserving f₁ μ μ) (hf₂ : MeasurePreserving f₂ μ μ)
    (hcomp : f₁ ∘ f₂ =ᵐ[μ] id) {A : Set Ω} (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) :
    Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ hf₁ hf₂ hcomp
        (indicatorConstLp 2 hA hfin (1 : ℂ)) =
      indicatorConstLp 2 (hf₁.measurable hA)
        (by rw [hf₁.measure_preimage hA.nullMeasurableSet]; exact hfin) (1 : ℂ) := by
  apply Lp.ext
  have hpre : μ (f₁ ⁻¹' A) ≠ ⊤ := by
    rw [hf₁.measure_preimage hA.nullMeasurableSet]; exact hfin
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ hf₁ hf₂
      hcomp (indicatorConstLp 2 hA hfin (1 : ℂ)),
    hf₁.quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hA) (hμs := hfin) (c := (1 : ℂ))),
    indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hf₁.measurable hA)
      (hμs := hpre) (c := (1 : ℂ))]
    with x hx1 hx2 hx3
  simp only [Function.comp_apply] at hx2
  rw [hx1, Function.comp_apply, hx2, hx3]; by_cases hx : f₁ x ∈ A <;> simp [hx]

/-- Action of the Koopman unitary on `PoissonPartition.step`. -/
public theorem comp_poissonPartition_step {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    {f₁ f₂ : L → L} (hf₁ : MeasurePreserving f₁ ℓ ℓ) (hf₂ : MeasurePreserving f₂ ℓ ℓ)
    (hcomp : f₁ ∘ f₂ =ᵐ[ℓ] id) (P : PoissonPartition L ℓ) :
    Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ hf₁ hf₂ hcomp P.step =
      (P.preimage hf₁).step := by
  simp only [PoissonPartition.step, PoissonPartition.preimage, simpleStepLp, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [comp_indicatorConst_one hf₁ hf₂ hcomp (P.measurable i) (P.measure_lt_top i).ne]

private lemma comp_poissonPartition_wick {L : Type*} [MeasurableSpace L] {ℓ : Measure L}
    [SigmaFinite ℓ] {f₁ f₂ : L → L} (hf₁ : MeasurePreserving f₁ ℓ ℓ)
    (hf₂ : MeasurePreserving f₂ ℓ ℓ) (hcomp : f₁ ∘ f₂ =ᵐ[ℓ] id) (P : PoissonPartition L ℓ) :
    Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ
        (measurePreserving_map_poissonLaw hf₁) (measurePreserving_map_poissonLaw hf₂)
        (map_comp_map_ae_eq_id hf₁ hf₂ hcomp) P.wick = (P.preimage hf₁).wick := by
  apply Lp.ext; have hmp₁ := measurePreserving_map_poissonLaw hf₁
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ hmp₁
      (measurePreserving_map_poissonLaw hf₂) (map_comp_map_ae_eq_id hf₁ hf₂ hcomp) P.wick,
    hmp₁.quasiMeasurePreserving.ae_eq_comp P.wick_coeFn_ae,
    (P.preimage hf₁).wick_coeFn_ae] with θ hx1 hx2 hx3
  simp only [Function.comp_apply] at hx2
  rw [hx1, Function.comp_apply, hx2, hx3]; exact compMeasurePreserving_poissonWickFun hf₁ P θ

/-- **Koopman intertwining of `poissonFockEquiv`**: second quantization of the base Koopman
unitary on `Lp ℂ 2 ℓ` corresponds under `poissonFockEquiv` to the Poisson-suspension Koopman
unitary on `Lp ℂ 2 ℓ.poissonLaw`. -/
public theorem poissonFockEquiv_intertwines {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] {f₁ f₂ : L → L} (hf₁ : MeasurePreserving f₁ ℓ ℓ)
    (hf₂ : MeasurePreserving f₂ ℓ ℓ) (hcomp : f₁ ∘ f₂ =ᵐ[ℓ] id)
    (Ψ : SymmetricFock.SymFock (Lp ℂ 2 ℓ)) :
    poissonFockEquiv ℓ
        (_root_.SymmetricFock.secondQuantUnitary
          (Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ hf₁ hf₂ hcomp) Ψ) =
      Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ
        (measurePreserving_map_poissonLaw hf₁) (measurePreserving_map_poissonLaw hf₂)
        (map_comp_map_ae_eq_id hf₁ hf₂ hcomp) (poissonFockEquiv ℓ Ψ) := by
  let U := Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ hf₁ hf₂ hcomp
  let U_susp := Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ
    (measurePreserving_map_poissonLaw hf₁) (measurePreserving_map_poissonLaw hf₂)
    (map_comp_map_ae_eq_id hf₁ hf₂ hcomp)
  let T₁ := (poissonFockEquiv ℓ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (_root_.SymmetricFock.secondQuantUnitary U).toContinuousLinearEquiv.toContinuousLinearMap
  let T₂ := U_susp.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (poissonFockEquiv ℓ).toContinuousLinearEquiv.toContinuousLinearMap
  refine DFunLike.congr_fun (ContinuousLinearMap.ext_on
    (dense_span_expVec_of_dense_range PoissonPartition.step (dense_span_poissonPartition_step ℓ))
    (f := T₁) (g := T₂) ?_) Ψ
  rintro _ ⟨P, rfl⟩
  change poissonFockEquiv ℓ
      (_root_.SymmetricFock.secondQuantUnitary U (SymmetricFock.expVec P.step)) =
    U_susp (poissonFockEquiv ℓ (SymmetricFock.expVec P.step))
  rw [_root_.SymmetricFock.secondQuantUnitary_expVec, comp_poissonPartition_step hf₁ hf₂ hcomp P,
    poissonFockEquiv_apply_partition ℓ (P.preimage hf₁), poissonFockEquiv_apply_partition ℓ P,
    comp_poissonPartition_wick hf₁ hf₂ hcomp P]

end FockUnitaryEquivalence

end MeasureTheory
