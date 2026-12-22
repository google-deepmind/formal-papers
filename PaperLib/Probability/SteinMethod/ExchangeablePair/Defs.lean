module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.MeasureTheory.Measure.PowerBias
public import TauCeti.Probability.Exchangeability.Family

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Exchangeable Pairs, Linear Stein Pairs, and Size-Bias Couplings

Definitions, canonical bridges, and `[Nontrivial]` positive and negative witnesses for Charles
Stein's exchangeable-pair method and size-bias coupling method.

## Main declarations

* `ProbabilityTheory.IsExchangeablePair`,
  `ProbabilityTheory.IsExchangeablePair.symm`,
  `ProbabilityTheory.IsExchangeablePair.map_eq`,
  `ProbabilityTheory.isExchangeablePair_iff_exchangeableFamily`: two-variable exchangeability and
  equivalence with `TauCeti.Probability.ExchangeableFamily` on `Bool.rec W W'`.
* `ProbabilityTheory.IsLinearSteinPair`,
  `ProbabilityTheory.isLinearSteinPair_gaussianReal_neg`,
  `ProbabilityTheory.not_isLinearSteinPair_gaussianReal_self`,
  `ProbabilityTheory.exists_isLinearSteinPair`,
  `ProbabilityTheory.exists_not_isLinearSteinPair`: Stein linear-regression exchangeable pairs
  `P[W' - W | m] =ᵐ[P] -lam * W` with `[Nontrivial]` positive and negative witnesses.
* `ProbabilityTheory.IsSizeBiasCoupling`,
  `ProbabilityTheory.IsSizeBiasCoupling.map_eq_powerBias_one`,
  `ProbabilityTheory.exists_isSizeBiasCoupling`,
  `ProbabilityTheory.exists_not_isSizeBiasCoupling`: real size-bias couplings and bridge to
  `MeasureTheory.Measure.powerBias 1`.
* `ProbabilityTheory.IsDiscreteSizeBiasCoupling`,
  `ProbabilityTheory.IsDiscreteSizeBiasCoupling.isSizeBiasCoupling_natCast`,
  `ProbabilityTheory.isDiscreteSizeBiasCoupling_poissonMeasure_add_one`,
  `ProbabilityTheory.not_isDiscreteSizeBiasCoupling_poissonMeasure_id`,
  `ProbabilityTheory.exists_isDiscreteSizeBiasCoupling`,
  `ProbabilityTheory.exists_not_isDiscreteSizeBiasCoupling`: discrete size-bias couplings on `ℕ`,
  bridge to real size-bias couplings, and Poisson shift fixed-point witnesses.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Exchangeable Pairs -/

section ExchangeablePairDefs

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Two measurable random variables `W, W' : Ω → α` form an exchangeable pair under `P` if the
joint laws of `(W, W')` and `(W', W)` coincide on `α × α`. -/
def IsExchangeablePair (P : Measure Ω) (W W' : Ω → α) : Prop :=
  Measurable W ∧ Measurable W' ∧ P.map (fun x ↦ (W x, W' x)) = P.map (fun x ↦ (W' x, W x))

/-- Definitional equation for `IsExchangeablePair`. -/
theorem isExchangeablePair_def (P : Measure Ω) (W W' : Ω → α) :
    IsExchangeablePair P W W' =
      (Measurable W ∧ Measurable W' ∧
        P.map (fun x ↦ (W x, W' x)) = P.map (fun x ↦ (W' x, W x))) := by rfl

/-- Unfolding characterization of `IsExchangeablePair P W W'`. -/
@[simp, grind =] theorem isExchangeablePair_iff {P : Measure Ω} {W W' : Ω → α} :
    IsExchangeablePair P W W' ↔
      Measurable W ∧ Measurable W' ∧
        P.map (fun x ↦ (W x, W' x)) = P.map (fun x ↦ (W' x, W x)) := by
  rw [isExchangeablePair_def]

/-- Symmetry of `IsExchangeablePair`. -/
theorem IsExchangeablePair.symm {P : Measure Ω} {W W' : Ω → α}
    (h : IsExchangeablePair P W W') : IsExchangeablePair P W' W :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- An exchangeable pair has identical marginal laws `P.map W = P.map W'`. -/
theorem IsExchangeablePair.map_eq {P : Measure Ω} {W W' : Ω → α}
    (h : IsExchangeablePair P W W') : P.map W = P.map W' := by
  rcases h with ⟨hW, hW', hmap⟩
  have h1 := congrArg (Measure.map Prod.fst) hmap
  rwa [Measure.map_map measurable_fst (hW.prodMk hW'),
    Measure.map_map measurable_fst (hW'.prodMk hW)] at h1

/-- Bridge between `IsExchangeablePair P W W'` and `TauCeti.Probability.ExchangeableFamily` on the
two-element index family `Bool.rec W W'`. -/
theorem isExchangeablePair_iff_exchangeableFamily {P : Measure Ω} {W W' : Ω → α}
    (hW : Measurable W) (hW' : Measurable W') :
    IsExchangeablePair P W W' ↔
      TauCeti.Probability.ExchangeableFamily P (Bool.rec W W') := by
  constructor
  · intro hexch
    have hfst : P.map W = P.map W' := hexch.map_eq
    rcases hexch with ⟨-, -, hmap⟩
    refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
    have hm : m ≤ 2 := by simpa using Fintype.card_le_of_injective k hk
    interval_cases m
    · simp only [TauCeti.Probability.blockLaw_def]
      exact congrArg P.map (funext fun x ↦ funext fun i ↦ Fin.elim0 i)
    · simp only [TauCeti.Probability.blockLaw_def, Fin.fin_one_eq_zero]
      have hsingle (b : Bool) : P.map (fun x (_ : Fin 1) ↦ (b.rec W W' : Ω → α) x) =
          (P.map W).map (fun y (_ : Fin 1) ↦ y) := by
        have hmeas_const : Measurable (fun (y : α) (_ : Fin 1) ↦ y) :=
          Measurable.of_eval fun _ ↦ measurable_id
        cases b
        · exact (Measure.map_map hmeas_const hW).symm
        · rw [hfst]
          exact (Measure.map_map hmeas_const hW').symm
      rw [hsingle (k 0), hsingle (l 0)]
    · simp only [TauCeti.Probability.blockLaw_def]
      let φ : α × α → (Fin 2 → α) := fun p ↦ ![p.1, p.2]
      have hφ : Measurable φ := Measurable.of_eval fun i ↦ by
        fin_cases i
        · exact measurable_fst
        · exact measurable_snd
      have hinj_cases (f : Fin 2 → Bool) (hf : Function.Injective f) :
          (f 0 = false ∧ f 1 = true) ∨ (f 0 = true ∧ f 1 = false) := by
        have hne : f 0 ≠ f 1 := fun h ↦ absurd (hf h) (by decide)
        cases h0 : f 0 <;> cases h1 : f 1 <;> simp_all
      have hpair (f : Fin 2 → Bool) (hf : Function.Injective f) :
          P.map (fun x (i : Fin 2) ↦ (Bool.rec W W' (f i) : Ω → α) x) =
            (P.map (fun x ↦ (W x, W' x))).map φ := by
        rcases hinj_cases f hf with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · rw [Measure.map_map hφ (hW.prodMk hW')]
          refine congrArg P.map (funext fun x ↦ funext fun i ↦ ?_)
          fin_cases i <;> simp [φ, h0, h1]
        · rw [hmap, Measure.map_map hφ (hW'.prodMk hW)]
          refine congrArg P.map (funext fun x ↦ funext fun i ↦ ?_)
          fin_cases i <;> simp [φ, h0, h1]
      rw [hpair k hk, hpair l hl]
  · intro hexch
    refine ⟨hW, hW', ?_⟩
    have hb := hexch.blockLaw_eq ![false, true] ![true, false]
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    simp only [TauCeti.Probability.blockLaw_def] at hb
    let ψ : (Fin 2 → α) → α × α := fun v ↦ (v 0, v 1)
    have hψ : Measurable ψ := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have hm1 : Measurable (fun x (i : Fin 2) ↦ (Bool.rec W W' (![false, true] i) : Ω → α) x) :=
      Measurable.of_eval fun i ↦ by fin_cases i <;> [exact hW; exact hW']
    have hm2 : Measurable (fun x (i : Fin 2) ↦ (Bool.rec W W' (![true, false] i) : Ω → α) x) :=
      Measurable.of_eval fun i ↦ by fin_cases i <;> [exact hW'; exact hW]
    have h1 := congrArg (Measure.map ψ) hb
    rwa [Measure.map_map hψ hm1, Measure.map_map hψ hm2] at h1

/-- Negative `[Nontrivial]` witness for `IsExchangeablePair`: under `gaussianReal 0 1`,
`(id, · + 1)` fails exchangeability because its marginal means differ (`0 ≠ 1`). -/
theorem not_isExchangeablePair_gaussianReal_add_one :
    ¬ IsExchangeablePair (gaussianReal 0 1) (id : ℝ → ℝ) (fun x : ℝ ↦ x + 1) := by
  intro hexch
  have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) hexch.map_eq
  rw [Measure.map_id, integral_map (by fun_prop : Measurable fun x : ℝ ↦ x + 1).aemeasurable
    (by fun_prop)] at hmean
  have hid_int : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  rw [integral_add hid_int (integrable_const 1), integral_const] at hmean
  simp only [integral_id_gaussianReal, probReal_univ, one_smul, zero_add] at hmean
  norm_num at hmean

/-- Existential negative non-tautology witness for `IsExchangeablePair` on a `[Nontrivial]`
probability space. -/
theorem exists_not_isExchangeablePair :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (_ : IsProbabilityMeasure P) (W W' : Ω → ℝ),
      ¬ @IsExchangeablePair Ω ℝ m₀ inferInstance P W W' :=
  ⟨ℝ, inferInstance, inferInstance, gaussianReal 0 1, inferInstance, id, fun x ↦ x + 1,
    not_isExchangeablePair_gaussianReal_add_one⟩

end ExchangeablePairDefs

/-! ### 2. Linear Stein Pairs and Size-Bias Couplings -/

section LinearSteinAndSizeBiasDefs

/-- `(W, W')` is a `lam`-linear Stein exchangeable pair on `(Ω, m₀, P)` with respect to a
sub-σ-algebra `m ≤ m₀` if `0 < lam`, `W` is `m`-measurable, `W` and `W'` are `P`-integrable,
`(W, W')` is exchangeable under `P`, and `P[W' - W | m] =ᵐ[P] -lam * W`. -/
def IsLinearSteinPair {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) (lam : ℝ) (W W' : Ω → ℝ) : Prop :=
  m ≤ m₀ ∧ 0 < lam ∧ Measurable[m] W ∧ Integrable W P ∧ Integrable W' P ∧
    IsExchangeablePair P W W' ∧ P[fun x ↦ W' x - W x | m] =ᵐ[P] fun x ↦ -lam * W x

/-- Definitional equation for `IsLinearSteinPair`. -/
theorem isLinearSteinPair_def {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) (lam : ℝ) (W W' : Ω → ℝ) :
    IsLinearSteinPair m P lam W W' =
      (m ≤ m₀ ∧ 0 < lam ∧ Measurable[m] W ∧ Integrable W P ∧ Integrable W' P ∧
        IsExchangeablePair P W W' ∧
          P[fun x ↦ W' x - W x | m] =ᵐ[P] fun x ↦ -lam * W x) := by rfl

/-- Unfolding characterization of `IsLinearSteinPair m P lam W W'`. -/
@[simp, grind =] theorem isLinearSteinPair_iff {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ} {W W' : Ω → ℝ} :
    IsLinearSteinPair m P lam W W' ↔
      m ≤ m₀ ∧ 0 < lam ∧ Measurable[m] W ∧ Integrable W P ∧ Integrable W' P ∧
        IsExchangeablePair P W W' ∧
          P[fun x ↦ W' x - W x | m] =ᵐ[P] fun x ↦ -lam * W x := by
  rw [isLinearSteinPair_def]

/-- Positive `[Nontrivial]` witness for `IsLinearSteinPair`: the antithetic pair `(id, -id)` under
`gaussianReal 0 1` on `ℝ` is a `2`-linear Stein exchangeable pair. -/
theorem isLinearSteinPair_gaussianReal_neg :
    IsLinearSteinPair (inferInstance : MeasurableSpace ℝ) (gaussianReal 0 1) 2
      (id : ℝ → ℝ) (fun x : ℝ ↦ -x) := by
  have hid_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hneg_map : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1 : ℝ)
    have hfun : (fun x : ℝ ↦ (-1 : ℝ) * x) = fun x : ℝ ↦ -x := funext fun x ↦ neg_one_mul x
    rw [hfun] at h
    refine h.trans ?_
    congr 1
    · ring
    · ext; norm_num
  refine ⟨le_rfl, two_pos, measurable_id, hid_int, hid_int.neg,
    ⟨measurable_id, measurable_neg, ?_⟩, ?_⟩
  · conv_rhs => rw [← hneg_map]
    rw [Measure.map_map (measurable_neg.prodMk measurable_id) measurable_neg]
    exact congrArg (Measure.map · (gaussianReal 0 1)) (funext fun x ↦ by simp)
  · dsimp only [id]
    have hdiff_int : Integrable (fun x : ℝ ↦ -x - x) (gaussianReal 0 1) := hid_int.neg.sub hid_int
    rw [condExp_of_stronglyMeasurable le_rfl (by fun_prop) hdiff_int]
    exact Eventually.of_forall fun x ↦ by ring

/-- Negative `[Nontrivial]` witness for `IsLinearSteinPair`: the diagonal exchangeable pair
`(id, id)` under `gaussianReal 0 1` fails `IsLinearSteinPair` at rate `1`. -/
theorem not_isLinearSteinPair_gaussianReal_self :
    ¬ IsLinearSteinPair (inferInstance : MeasurableSpace ℝ) (gaussianReal 0 1) 1
        (id : ℝ → ℝ) (id : ℝ → ℝ) := by
  rintro ⟨-, -, -, -, -, -, hae⟩
  dsimp only [id] at hae
  have hfn : (fun x : ℝ ↦ x - x) = (0 : ℝ → ℝ) := funext fun x ↦ sub_self x
  rw [hfn, condExp_zero] at hae
  have hae0 : ∀ᵐ x ∂gaussianReal 0 1, x = 0 := hae.mono fun x hx ↦ by
    dsimp only [Pi.zero_apply] at hx; linarith
  have hcompl : gaussianReal 0 1 ({0}ᶜ : Set ℝ) = 0 := by
    rwa [ae_iff] at hae0
  have hsing : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton (0 : ℝ)
  have huniv : gaussianReal 0 1 Set.univ = 0 := by
    rw [← Set.union_compl_self ({0} : Set ℝ)]
    exact measure_union_null hsing hcompl
  exact one_ne_zero (measure_univ (μ := gaussianReal 0 1) ▸ huniv)

/-- Existential positive non-vacuity witness for `IsLinearSteinPair` on a `[Nontrivial]` probability
space. -/
theorem exists_isLinearSteinPair :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (m : MeasurableSpace Ω)
      (P : @Measure Ω m₀) (_ : IsProbabilityMeasure P) (lam : ℝ) (W W' : Ω → ℝ),
      @IsLinearSteinPair Ω m m₀ P lam W W' :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, gaussianReal 0 1, inferInstance, 2, id,
    fun x ↦ -x, isLinearSteinPair_gaussianReal_neg⟩

/-- Existential negative non-tautology witness for `IsLinearSteinPair` on a `[Nontrivial]`
probability space. -/
theorem exists_not_isLinearSteinPair :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (m : MeasurableSpace Ω)
      (P : @Measure Ω m₀) (_ : IsProbabilityMeasure P) (W W' : Ω → ℝ),
      @IsExchangeablePair Ω ℝ m₀ inferInstance P W W' ∧
        ¬ @IsLinearSteinPair Ω m m₀ P 1 W W' :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, gaussianReal 0 1, inferInstance, id, id,
    ⟨measurable_id, measurable_id, rfl⟩, not_isLinearSteinPair_gaussianReal_self⟩

/-- `Ws` is a real size-bias coupling of `W : Ω → ℝ` under `P` if `W` and `Ws` are measurable,
`0 ≤ W` `P`-a.e., `W` is `P`-integrable with `0 < ∫ x, W x ∂P`, and
`∫ x, W x * f (W x) ∂P = (∫ x, W x ∂P) * ∫ x, f (Ws x) ∂P` for every bounded measurable `f`. -/
def IsSizeBiasCoupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W Ws : Ω → ℝ) : Prop :=
  Measurable W ∧ Measurable Ws ∧ (∀ᵐ x ∂P, 0 ≤ W x) ∧ Integrable W P ∧ 0 < ∫ x, W x ∂P ∧
    ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ u, |f u| ≤ B) →
      ∫ x, W x * f (W x) ∂P = (∫ x, W x ∂P) * ∫ x, f (Ws x) ∂P

/-- Definitional equation for `IsSizeBiasCoupling`. -/
theorem isSizeBiasCoupling_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W Ws : Ω → ℝ) :
    IsSizeBiasCoupling P W Ws =
      (Measurable W ∧ Measurable Ws ∧ (∀ᵐ x ∂P, 0 ≤ W x) ∧ Integrable W P ∧ 0 < ∫ x, W x ∂P ∧
        ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ u, |f u| ≤ B) →
          ∫ x, W x * f (W x) ∂P = (∫ x, W x ∂P) * ∫ x, f (Ws x) ∂P) := by rfl

/-- Unfolding characterization of `IsSizeBiasCoupling P W Ws`. -/
@[simp, grind =] theorem isSizeBiasCoupling_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W Ws : Ω → ℝ} :
    IsSizeBiasCoupling P W Ws ↔
      Measurable W ∧ Measurable Ws ∧ (∀ᵐ x ∂P, 0 ≤ W x) ∧ Integrable W P ∧ 0 < ∫ x, W x ∂P ∧
        ∀ f : ℝ → ℝ, Measurable f → (∃ B, ∀ u, |f u| ≤ B) →
          ∫ x, W x * f (W x) ∂P = (∫ x, W x ∂P) * ∫ x, f (Ws x) ∂P := by
  rw [isSizeBiasCoupling_def]

/-- Law bridge to `TauCeti`: under a probability measure `P`, the pushforward law `P.map Ws` of any
size-bias coupling of `W` coincides with the `1`-power-biased law `(P.map W).powerBias 1`. -/
theorem IsSizeBiasCoupling.map_eq_powerBias_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W Ws : Ω → ℝ} (h : IsSizeBiasCoupling P W Ws) [IsProbabilityMeasure P] :
    P.map Ws = (P.map W).powerBias 1 := by
  rcases h with ⟨hW, hWs, hW_nn, hW_int, hW_pos, hid⟩
  have hμ_nn : 0 ≤ᵐ[P.map W] id :=
    (ae_map_iff hW.aemeasurable measurableSet_Ici).mpr hW_nn
  have hμ_int : Integrable (fun u : ℝ ↦ u ^ (1 : ℝ)) (P.map W) := by
    rw [integrable_map_measure (by fun_prop) hW.aemeasurable]
    exact hW_int.congr (hW_nn.mono fun x hx ↦ (Real.rpow_one (W x)).symm)
  have hμ_mean : ∫ u : ℝ, u ^ (1 : ℝ) ∂P.map W = ∫ x, W x ∂P := by
    rw [integral_map hW.aemeasurable (by fun_prop)]
    exact integral_congr_ae (hW_nn.mono fun x hx ↦ Real.rpow_one (W x))
  have hZ : ∫⁻ u, ENNReal.ofReal (u ^ (1 : ℝ)) ∂P.map W = ENNReal.ofReal (∫ x, W x ∂P) := by
    simpa only [ENNReal.ofNNReal_toNNReal, hμ_mean] using
      Measure.lintegral_powerBiasWeight_eq_of_integrable hμ_nn hμ_int
  ext s hs
  rw [Measure.powerBias_apply _ _ hs, hZ, Measure.map_apply hWs hs]
  have hf_meas : Measurable (s.indicator fun _ : ℝ ↦ (1 : ℝ)) := measurable_const.indicator hs
  have hf_bdd : ∃ B, ∀ u, |s.indicator (fun _ : ℝ ↦ (1 : ℝ)) u| ≤ B :=
    ⟨1, fun u ↦ by by_cases hu : u ∈ s <;> simp [hu]⟩
  have heq := hid _ hf_meas hf_bdd
  have hprod_int : Integrable (fun x ↦ W x * s.indicator (fun _ ↦ (1 : ℝ)) (W x)) P :=
    hW_int.norm.mono' (hW.mul (hf_meas.comp hW)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by by_cases hx : W x ∈ s <;> simp [hx])
  have hprod_nn : 0 ≤ᵐ[P] fun x ↦ W x * s.indicator (fun _ ↦ (1 : ℝ)) (W x) :=
    hW_nn.mono fun x hx ↦ by by_cases hmem : W x ∈ s <;> simp [hmem, hx]
  have hw_meas : Measurable (fun u : ℝ ↦ ENNReal.ofReal (u ^ (1 : ℝ))) := by
    simpa only [ENNReal.ofNNReal_toNNReal] using
      (Measure.measurable_powerBiasWeight 1).coe_nnreal_ennreal
  have hlhs : ∫⁻ u in s, ENNReal.ofReal (u ^ (1 : ℝ)) ∂P.map W =
      ENNReal.ofReal (∫ x, W x * s.indicator (fun _ ↦ (1 : ℝ)) (W x) ∂P) := by
    rw [← lintegral_indicator hs, lintegral_map (hw_meas.indicator hs) hW,
      ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn]
    refine lintegral_congr_ae (hW_nn.mono fun x hx ↦ ?_)
    by_cases hmem : W x ∈ s <;> simp [hmem, Real.rpow_one]
  have hrhs_int : ∫ x, s.indicator (fun _ : ℝ ↦ (1 : ℝ)) (Ws x) ∂P = (P (Ws ⁻¹' s)).toReal := by
    have hcomp : (fun x ↦ s.indicator (fun _ : ℝ ↦ (1 : ℝ)) (Ws x)) =
        (Ws ⁻¹' s).indicator fun _ ↦ (1 : ℝ) :=
      funext fun x ↦ by by_cases hx : Ws x ∈ s <;> simp [hx]
    rw [hcomp, integral_indicator_const _ (hWs hs), smul_eq_mul, mul_one, Measure.real_def]
  rw [hlhs, heq, hrhs_int, ENNReal.ofReal_mul hW_pos.le,
    ENNReal.ofReal_toReal (measure_ne_top P _), ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hW_pos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- `Ws` is a discrete size-bias coupling of a count variable `W : Ω → ℕ` under `P` if `W` and
`Ws` are measurable, `(W · : ℝ)` is `P`-integrable with `0 < ∫ x, (W x : ℝ) ∂P`, and
`∫ x, (W x : ℝ) * g (W x) ∂P = (∫ x, (W x : ℝ) ∂P) * ∫ x, g (Ws x) ∂P` for every bounded
`g : ℕ → ℝ`. -/
def IsDiscreteSizeBiasCoupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W Ws : Ω → ℕ) : Prop :=
  Measurable W ∧ Measurable Ws ∧ Integrable (fun x ↦ (W x : ℝ)) P ∧ 0 < ∫ x, (W x : ℝ) ∂P ∧
    ∀ g : ℕ → ℝ, (∃ B, ∀ k, |g k| ≤ B) →
      ∫ x, (W x : ℝ) * g (W x) ∂P = (∫ x, (W x : ℝ) ∂P) * ∫ x, g (Ws x) ∂P

/-- Definitional equation for `IsDiscreteSizeBiasCoupling`. -/
theorem isDiscreteSizeBiasCoupling_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W Ws : Ω → ℕ) :
    IsDiscreteSizeBiasCoupling P W Ws =
      (Measurable W ∧ Measurable Ws ∧ Integrable (fun x ↦ (W x : ℝ)) P ∧
        0 < ∫ x, (W x : ℝ) ∂P ∧
        ∀ g : ℕ → ℝ, (∃ B, ∀ k, |g k| ≤ B) →
          ∫ x, (W x : ℝ) * g (W x) ∂P = (∫ x, (W x : ℝ) ∂P) * ∫ x, g (Ws x) ∂P) := by rfl

/-- Unfolding characterization of `IsDiscreteSizeBiasCoupling P W Ws`. -/
@[simp, grind =] theorem isDiscreteSizeBiasCoupling_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W Ws : Ω → ℕ} :
    IsDiscreteSizeBiasCoupling P W Ws ↔
      Measurable W ∧ Measurable Ws ∧ Integrable (fun x ↦ (W x : ℝ)) P ∧
        0 < ∫ x, (W x : ℝ) ∂P ∧
        ∀ g : ℕ → ℝ, (∃ B, ∀ k, |g k| ≤ B) →
          ∫ x, (W x : ℝ) * g (W x) ∂P = (∫ x, (W x : ℝ) ∂P) * ∫ x, g (Ws x) ∂P := by
  rw [isDiscreteSizeBiasCoupling_def]

/-- Bridge from `IsDiscreteSizeBiasCoupling` to `IsSizeBiasCoupling` via `Nat.cast : ℕ → ℝ`. -/
theorem IsDiscreteSizeBiasCoupling.isSizeBiasCoupling_natCast {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W Ws : Ω → ℕ} (h : IsDiscreteSizeBiasCoupling P W Ws) :
    IsSizeBiasCoupling P (fun x ↦ (W x : ℝ)) (fun x ↦ (Ws x : ℝ)) := by
  rcases h with ⟨hW, hWs, hW_int, hW_pos, hid⟩
  refine ⟨measurable_from_nat.comp hW, measurable_from_nat.comp hWs,
    Eventually.of_forall fun x ↦ Nat.cast_nonneg (W x), hW_int, hW_pos, ?_⟩
  intro f _ ⟨B, hB⟩
  exact hid (fun k ↦ f (k : ℝ)) ⟨B, fun k ↦ hB (k : ℝ)⟩

/-- Positive `[Nontrivial]` witness for `IsDiscreteSizeBiasCoupling`: under `poissonMeasure r`
(`r ≠ 0`), `k ↦ k + 1` is a discrete size-bias coupling of `id : ℕ → ℕ` (the Chen–Stein shift
fixed point). -/
theorem isDiscreteSizeBiasCoupling_poissonMeasure_add_one {r : ℝ≥0} (hr : r ≠ 0) :
    IsDiscreteSizeBiasCoupling (poissonMeasure r) (id : ℕ → ℕ) (fun k : ℕ ↦ k + 1) := by
  have hk_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r 1
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hmean : ∫ k : ℕ, (k : ℝ) ∂poissonMeasure r = (r : ℝ) :=
    TauCeti.Probability.integral_natCast_poissonMeasure r
  refine ⟨measurable_id, measurable_id.add_const 1, hk_int, hmean ▸ hr_pos, fun g ⟨B, hB⟩ ↦ ?_⟩
  have hg1_int : Integrable (fun k : ℕ ↦ g (k + 1)) (poissonMeasure r) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable B
      (Eventually.of_forall fun k ↦ by rw [Real.norm_eq_abs]; exact hB (k + 1))
  have hkg_int : Integrable (fun k : ℕ ↦ (k : ℝ) * g k) (poissonMeasure r) :=
    (hk_int.const_mul (max B 0)).mono' Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hB k).trans (le_max_left B 0)) (Nat.cast_nonneg k))
  have hs1 : HasSum (fun k : ℕ ↦ exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) * g (k + 1))
      (∫ k, g (k + 1) ∂poissonMeasure r) := by
    simpa [smul_eq_mul] using hasSum_integral_poissonMeasure hg1_int
  have hs2 := hasSum_integral_poissonMeasure hkg_int
  rw [← hasSum_nat_add_iff' 1] at hs2
  have hs2' : HasSum
      (fun k : ℕ ↦ (r : ℝ) * (exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) * g (k + 1)))
      (∫ k : ℕ, (k : ℝ) * g k ∂poissonMeasure r) := by
    convert (by simpa [smul_eq_mul] using hs2 : HasSum (fun k : ℕ ↦
      exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
        (((k + 1 : ℕ) : ℝ) * g (k + 1))) _) using 1
    ext k
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  dsimp only [id]
  rw [hmean]
  exact hs2'.unique (hs1.mul_left (r : ℝ))

/-- Negative `[Nontrivial]` witness for `IsDiscreteSizeBiasCoupling`: `id : ℕ → ℕ` is never its own
discrete size-bias coupling under `poissonMeasure r`. -/
theorem not_isDiscreteSizeBiasCoupling_poissonMeasure_id (r : ℝ≥0) :
    ¬ IsDiscreteSizeBiasCoupling (poissonMeasure r) (id : ℕ → ℕ) (id : ℕ → ℕ) := by
  rintro ⟨-, -, -, hmean_pos, hid_self⟩
  let g : ℕ → ℝ := ({0} : Set ℕ).indicator (fun _ ↦ 1)
  have hg_bdd : ∃ B, ∀ k, |g k| ≤ B :=
    ⟨1, fun k ↦ by dsimp only [g]; by_cases hk : k = 0 <;> simp [hk]⟩
  have h1 := hid_self g hg_bdd
  have hlhs : ∫ x : ℕ, (x : ℝ) * g x ∂poissonMeasure r = 0 := by
    have hzero_fn : (fun x : ℕ ↦ (x : ℝ) * g x) = 0 := funext fun k ↦ by
      dsimp only [g]; by_cases hk : k = 0 <;> simp [hk]
    simp [hzero_fn]
  dsimp only [id] at h1 hmean_pos
  rw [hlhs] at h1
  have hg_int : ∫ x : ℕ, g x ∂poissonMeasure r = (poissonMeasure r).real {0} := by
    dsimp only [g]
    rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]
  rw [hg_int, poissonMeasure_real_singleton] at h1
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  nlinarith [exp_pos (-(r : ℝ))]

/-- Existential positive non-vacuity witness for `IsDiscreteSizeBiasCoupling` on a `[Nontrivial]`
probability space. -/
theorem exists_isDiscreteSizeBiasCoupling :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (_ : IsProbabilityMeasure P) (W Ws : Ω → ℕ),
      @IsDiscreteSizeBiasCoupling Ω m₀ P W Ws :=
  ⟨ℕ, inferInstance, inferInstance, poissonMeasure 1, inferInstance, id, fun k ↦ k + 1,
    isDiscreteSizeBiasCoupling_poissonMeasure_add_one one_ne_zero⟩

/-- Existential negative non-tautology witness for `IsDiscreteSizeBiasCoupling` on a `[Nontrivial]`
probability space. -/
theorem exists_not_isDiscreteSizeBiasCoupling :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (_ : IsProbabilityMeasure P) (W Ws : Ω → ℕ),
      0 < (∫ x, (W x : ℝ) ∂P) ∧ ¬ @IsDiscreteSizeBiasCoupling Ω m₀ P W Ws := by
  refine ⟨ℕ, inferInstance, inferInstance, poissonMeasure 1, inferInstance, id, id, ?_,
    not_isDiscreteSizeBiasCoupling_poissonMeasure_id 1⟩
  exact (isDiscreteSizeBiasCoupling_poissonMeasure_add_one (r := 1) one_ne_zero).2.2.2.1

/-- Existential positive non-vacuity witness for `IsSizeBiasCoupling` on a `[Nontrivial]`
probability space. -/
theorem exists_isSizeBiasCoupling :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (_ : IsProbabilityMeasure P) (W Ws : Ω → ℝ),
      @IsSizeBiasCoupling Ω m₀ P W Ws :=
  ⟨ℕ, inferInstance, inferInstance, poissonMeasure 1, inferInstance, fun k ↦ (k : ℝ),
    fun k ↦ ((k + 1 : ℕ) : ℝ),
    (isDiscreteSizeBiasCoupling_poissonMeasure_add_one one_ne_zero).isSizeBiasCoupling_natCast⟩

/-- Existential negative non-tautology witness for `IsSizeBiasCoupling` on a `[Nontrivial]`
probability space. -/
theorem exists_not_isSizeBiasCoupling :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (_ : IsProbabilityMeasure P) (W Ws : Ω → ℝ),
      0 < (∫ x, W x ∂P) ∧ ¬ @IsSizeBiasCoupling Ω m₀ P W Ws := by
  refine ⟨ℕ, inferInstance, inferInstance, poissonMeasure 1, inferInstance,
    fun k : ℕ ↦ (k : ℝ), fun k : ℕ ↦ (k : ℝ),
    (isDiscreteSizeBiasCoupling_poissonMeasure_add_one (r := 1) one_ne_zero).2.2.2.1, ?_⟩
  rintro ⟨-, -, -, -, hW_pos, hid⟩
  let f : ℝ → ℝ := ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator (measurableSet_singleton 0)
  have hf_bdd : ∃ B, ∀ u, |f u| ≤ B :=
    ⟨1, fun u ↦ by dsimp only [f]; by_cases hu : u = 0 <;> simp [hu]⟩
  have h1 := hid f hf_meas hf_bdd
  have hlhs : ∫ k : ℕ, (k : ℝ) * f (k : ℝ) ∂poissonMeasure 1 = 0 := by
    have hzero_fn : (fun k : ℕ ↦ (k : ℝ) * f (k : ℝ)) = 0 := funext fun k ↦ by
      dsimp only [f]; by_cases hk : k = 0 <;> simp [hk]
    simp [hzero_fn]
  have hrhs_ind : (fun k : ℕ ↦ f (k : ℝ)) = ({0} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) :=
    funext fun k ↦ by dsimp only [f]; by_cases hk : k = 0 <;> simp [hk]
  rw [hlhs, hrhs_ind, integral_indicator_const _ MeasurableSet.of_discrete,
    smul_eq_mul, mul_one, poissonMeasure_real_singleton] at h1
  simp only [NNReal.coe_one, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  nlinarith [exp_pos (-1 : ℝ)]

end LinearSteinAndSizeBiasDefs

end ProbabilityTheory
