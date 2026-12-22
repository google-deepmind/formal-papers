module
public import PaperLib.Probability.Moments.EmpiricalSubgaussian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.SinkhornDivergence
import PaperLib.MeasureTheory.OptimalTransport.EntropicPushforward
import PaperLib.MeasureTheory.OptimalTransport.SchroedingerFactorization
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
/-!
# Quadratic Entropic Optimal Transport for Subgaussian Measures
Half-squared Euclidean transport cost `quadraticTransportCost`, everywhere and normalized
Schrödinger potential pairs, temperature scaling, strong duality, `C^∞` existence and everywhere
uniqueness for subgaussian marginals, and compact-support definiteness of Sinkhorn divergence.

## Main declarations
- `quadraticTransportCost`, `IsSchroedingerPotentialPair`, `IsNormalizedSchroedingerPair`.
- `entropicTransportCost_quadratic_ne_top_of_subgaussian`, `entropicTransportCost_quadratic_smul`,
  `exists_isNormalizedSchroedingerPair_subgaussian`, `eq_of_isNormalizedSchroedingerPair`,
  `sinkhornDivergence_quadratic_nonneg_of_compact`,
  `sinkhornDivergence_quadratic_eq_zero_iff_of_compact`.

## References

* Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan Niles-Weed, *An
  improved central limit theorem and fast convergence rates for entropic transportation costs*,
  arXiv:2204.09105 (2023) (source licensed under CC BY 4.0).
-/
@[expose] public section
noncomputable section
namespace MeasureTheory
open Filter InformationTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal RealInnerProductSpace Topology
/-! ### 1. Half-Squared Euclidean Cost and Everywhere Schrödinger Potentials -/
/-- Half-squared Euclidean transport cost `c₂(x, y) = ‖x - y‖² / 2` in `[0, ∞]`. -/
def quadraticTransportCost {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
/-- Definitional formula for `quadraticTransportCost`. -/
theorem quadraticTransportCost_def {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    quadraticTransportCost z = ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := rfl
/-- `quadraticTransportCost` vanishes on the diagonal. -/
@[simp]
theorem quadraticTransportCost_diag {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    quadraticTransportCost (x, x) = 0 := by simp [quadraticTransportCost]
/-- `quadraticTransportCost` is finite everywhere. -/
@[simp]
theorem quadraticTransportCost_ne_top {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    quadraticTransportCost z ≠ ∞ := ENNReal.ofReal_ne_top
private lemma quadraticTransportCost_toReal {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (quadraticTransportCost z).toReal = ‖z.1 - z.2‖ ^ 2 / 2 :=
  ENNReal.toReal_ofReal (by positivity)
private lemma measurable_quadraticTransportCost {d : ℕ} :
    Measurable (quadraticTransportCost (d := d)) := by
  unfold quadraticTransportCost; fun_prop
private lemma quadraticTransportCost_swap {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    quadraticTransportCost z.swap = quadraticTransportCost z := by
  simp [quadraticTransportCost, norm_sub_rev]
/-- An everywhere Schrödinger potential pair `(f, g)` for `(P, Q)` at temperature `ε > 0` for
`quadraticTransportCost`: `f ∈ L¹(P)` and `g ∈ L¹(Q)` are Borel measurable and satisfy both
marginal equations everywhere on `ℝ^d`. -/
def IsSchroedingerPotentialPair {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable f ∧ Measurable g ∧ Integrable f P ∧ Integrable g Q ∧
    (∀ x, Integrable (fun y ↦ Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / ε)) Q ∧
      ∫ y, Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / ε) ∂Q = 1) ∧
    (∀ y, Integrable (fun x ↦ Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / ε)) P ∧
      ∫ x, Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / ε) ∂P = 1)
/-- Definitional expansion of `IsSchroedingerPotentialPair`. -/
theorem IsSchroedingerPotentialPair_def {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSchroedingerPotentialPair ε P Q f g ↔
      Measurable f ∧ Measurable g ∧ Integrable f P ∧ Integrable g Q ∧
        (∀ x, Integrable (fun y ↦ Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / ε)) Q ∧
          ∫ y, Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / ε) ∂Q = 1) ∧
        (∀ y, Integrable (fun x ↦ Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / ε)) P ∧
          ∫ x, Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / ε) ∂P = 1) := Iff.rfl
/-- Normalized everywhere Schrödinger potential pair satisfying
`∫ f dP = ∫ g dQ = (TauCeti.entropicTransportCost quadraticTransportCost ε P Q).toReal / 2`. -/
def IsNormalizedSchroedingerPair {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsSchroedingerPotentialPair ε P Q f g ∧
    ∫ x, f x ∂P = (TauCeti.entropicTransportCost quadraticTransportCost ε P Q).toReal / 2 ∧
    ∫ y, g y ∂Q = (TauCeti.entropicTransportCost quadraticTransportCost ε P Q).toReal / 2
/-- Definitional expansion of `IsNormalizedSchroedingerPair`. -/
theorem IsNormalizedSchroedingerPair_def {d : ℕ} (ε : ℝ≥0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNormalizedSchroedingerPair ε P Q f g ↔
      IsSchroedingerPotentialPair ε P Q f g ∧
        ∫ x, f x ∂P = (TauCeti.entropicTransportCost quadraticTransportCost ε P Q).toReal / 2 ∧
        ∫ y, g y ∂Q = (TauCeti.entropicTransportCost quadraticTransportCost ε P Q).toReal / 2 :=
  Iff.rfl
/-! ### 2. Finiteness, Temperature Scaling, and Strong Duality -/
/-- Finiteness of `entropicTransportCost quadraticTransportCost` under finite second moments. -/
theorem entropicTransportCost_quadratic_ne_top_of_integrable_norm_sq {d : ℕ} (ε : ℝ≥0)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : Integrable (fun x ↦ ‖x‖ ^ 2) P) (hQ : Integrable (fun y ↦ ‖y‖ ^ 2) Q) :
    TauCeti.entropicTransportCost quadraticTransportCost ε P Q ≠ ∞ := by
  refine TauCeti.entropicTransportCost_ne_top_of_lintegral_ne_top ?_ ε
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) (P.prod Q) :=
    (TauCeti.isCoupling_prod P Q).integrable_add_split hP hQ
  have hle : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      quadraticTransportCost z ≤ ENNReal.ofReal (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := fun z ↦ by
    rw [quadraticTransportCost_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri : ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le z.1 z.2
    have hsq : ‖z.1 - z.2‖ ^ 2 ≤ (‖z.1‖ + ‖z.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith [sq_nonneg (‖z.1‖ - ‖z.2‖), add_sq (‖z.1‖) (‖z.2‖), sub_sq (‖z.1‖) (‖z.2‖)]
  exact (((lintegral_mono hle).trans (lintegral_ofReal_le_lintegral_eNorm _)).trans_lt hint.2).ne
/-- Finiteness of `entropicTransportCost quadraticTransportCost` for subgaussian marginals. -/
theorem entropicTransportCost_quadratic_ne_top_of_subgaussian {d : ℕ} [NeZero d] (ε : ℝ≥0)
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q) :
    TauCeti.entropicTransportCost quadraticTransportCost ε P Q ≠ ∞ :=
  entropicTransportCost_quadratic_ne_top_of_integrable_norm_sq ε
    (hP.integrable_norm_pow 2) (hQ.integrable_norm_pow 2)
/-- Temperature-rescaling identity `S_ε(P, Q) = ε * S_1(P^ε, Q^ε)` for `P^ε = (ε^{-1/2} ·)_# P`. -/
theorem entropicTransportCost_quadratic_smul {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    TauCeti.entropicTransportCost quadraticTransportCost ε P Q =
      (ε : ℝ≥0∞) * TauCeti.entropicTransportCost quadraticTransportCost 1
        (P.map (fun x ↦ (Real.sqrt (ε : ℝ))⁻¹ • x))
        (Q.map (fun y ↦ (Real.sqrt (ε : ℝ))⁻¹ • y)) := by
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  have hε_coe_ne : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (Real.sqrt (ε : ℝ))⁻¹ • x
  have hT_meas : Measurable T := (continuous_const_smul _).measurable
  rw [entropicTransportCost_map_eq measurable_quadraticTransportCost one_ne_zero hT_meas hT_meas]
  have hcost_eq : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      quadraticTransportCost (T z.1, T z.2) = (ε : ℝ≥0∞)⁻¹ * quadraticTransportCost z := fun z ↦ by
    dsimp only [T]
    rw [quadraticTransportCost_def, quadraticTransportCost_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt hε_pos.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos hε_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp_rw [hcost_eq]
  rw [TauCeti.entropicTransportCost_def, TauCeti.entropicTransportCost_def,
    ENNReal.mul_iInf_of_ne hε_coe_ne ENNReal.coe_ne_top]
  refine iInf_congr fun π ↦ ?_
  by_cases hπ : TauCeti.IsCoupling π P Q
  · simp only [hπ, iInf_pos, mul_add, ENNReal.coe_one, one_mul]
    rw [lintegral_const_mul _ measurable_quadraticTransportCost, ← mul_assoc,
      ENNReal.mul_inv_cancel hε_coe_ne ENNReal.coe_ne_top, one_mul]
  · simp [hπ, ENNReal.mul_top hε_coe_ne]
/-- Scaling a unit-temperature Schrödinger potential pair `(f₁, g₁)` for `(P^ε, Q^ε)` to
temperature `ε > 0`. -/
theorem IsSchroedingerPotentialPair.of_smul {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} {f₁ g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : IsSchroedingerPotentialPair 1
      (P.map (fun x ↦ (Real.sqrt (ε : ℝ))⁻¹ • x))
      (Q.map (fun y ↦ (Real.sqrt (ε : ℝ))⁻¹ • y)) f₁ g₁) :
    IsSchroedingerPotentialPair ε P Q
      (fun x ↦ (ε : ℝ) * f₁ ((Real.sqrt (ε : ℝ))⁻¹ • x))
      (fun y ↦ (ε : ℝ) * g₁ ((Real.sqrt (ε : ℝ))⁻¹ • y)) := by
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (Real.sqrt (ε : ℝ))⁻¹ • x
  have hT : Measurable T := (continuous_const_smul _).measurable
  rcases h1 with ⟨hf₁_m, hg₁_m, hf₁_i, hg₁_i, hrow₁, hcol₁⟩
  have hexp_eq : ∀ x y : EuclideanSpace ℝ (Fin d),
      (((ε : ℝ) * f₁ (T x) + (ε : ℝ) * g₁ (T y) - ‖x - y‖ ^ 2 / 2) / (ε : ℝ)) =
        (f₁ (T x) + g₁ (T y) - ‖T x - T y‖ ^ 2 / 2) / ((1 : ℝ≥0) : ℝ) := fun x y ↦ by
    dsimp only [T]
    rw [NNReal.coe_one, div_one, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, inv_pow, Real.sq_sqrt hε_pos.le]
    field_simp [hε_pos.ne']
  refine ⟨(hf₁_m.comp hT).const_mul _, (hg₁_m.comp hT).const_mul _,
    ((integrable_map_measure hf₁_m.aestronglyMeasurable hT.aemeasurable).1 hf₁_i).const_mul _,
    ((integrable_map_measure hg₁_m.aestronglyMeasurable hT.aemeasurable).1 hg₁_i).const_mul _,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · have hfn : (fun y ↦ Real.exp (((ε : ℝ) * f₁ (T x) + (ε : ℝ) * g₁ (T y) -
        ‖x - y‖ ^ 2 / 2) / ε)) =
        fun y ↦ Real.exp ((f₁ (T x) + g₁ (T y) - ‖T x - T y‖ ^ 2 / 2) / ((1 : ℝ≥0) : ℝ)) :=
      funext fun y ↦ congr_arg Real.exp (hexp_eq x y)
    rw [hfn]
    obtain ⟨hi, heq⟩ := hrow₁ (T x)
    have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
        Real.exp ((f₁ (T x) + g₁ z - ‖T x - z‖ ^ 2 / 2) / ((1 : ℝ≥0) : ℝ))) :=
      (((measurable_const.add hg₁_m).sub
        ((((measurable_const.sub measurable_id).norm).pow_const 2).div_const 2)).div_const _).exp
    exact ⟨(integrable_map_measure hm.aestronglyMeasurable hT.aemeasurable).1 hi,
      (integral_map hT.aemeasurable hm.aestronglyMeasurable).symm.trans heq⟩
  · have hfn : (fun x ↦ Real.exp (((ε : ℝ) * f₁ (T x) + (ε : ℝ) * g₁ (T y) -
        ‖x - y‖ ^ 2 / 2) / ε)) =
        fun x ↦ Real.exp ((f₁ (T x) + g₁ (T y) - ‖T x - T y‖ ^ 2 / 2) / ((1 : ℝ≥0) : ℝ)) :=
      funext fun x ↦ congr_arg Real.exp (hexp_eq x y)
    rw [hfn]
    obtain ⟨hi, heq⟩ := hcol₁ (T y)
    have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
        Real.exp ((f₁ z + g₁ (T y) - ‖z - T y‖ ^ 2 / 2) / ((1 : ℝ≥0) : ℝ))) :=
      (((hf₁_m.add measurable_const).sub
        ((((measurable_id.sub measurable_const).norm).pow_const 2).div_const 2)).div_const _).exp
    exact ⟨(integrable_map_measure hm.aestronglyMeasurable hT.aemeasurable).1 hi,
      (integral_map hT.aemeasurable hm.aestronglyMeasurable).symm.trans heq⟩
/-- Scaling a normalized unit-temperature Schrödinger potential pair `(f₁, g₁)` for `(P^ε, Q^ε)`
to temperature `ε > 0`. -/
theorem IsNormalizedSchroedingerPair.of_smul {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f₁ g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : IsNormalizedSchroedingerPair 1
      (P.map (fun x ↦ (Real.sqrt (ε : ℝ))⁻¹ • x))
      (Q.map (fun y ↦ (Real.sqrt (ε : ℝ))⁻¹ • y)) f₁ g₁) :
    IsNormalizedSchroedingerPair ε P Q
      (fun x ↦ (ε : ℝ) * f₁ ((Real.sqrt (ε : ℝ))⁻¹ • x))
      (fun y ↦ (ε : ℝ) * g₁ ((Real.sqrt (ε : ℝ))⁻¹ • y)) := by
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (Real.sqrt (ε : ℝ))⁻¹ • x
  have hT : Measurable T := (continuous_const_smul _).measurable
  rcases h1 with ⟨hpair1, hP1, hQ1⟩
  have hsmul_toReal :
      (TauCeti.entropicTransportCost quadraticTransportCost ε P Q).toReal =
        (ε : ℝ) * (TauCeti.entropicTransportCost quadraticTransportCost 1
          (P.map T) (Q.map T)).toReal := by
    rw [entropicTransportCost_quadratic_smul hε P Q, ENNReal.toReal_mul, ENNReal.coe_toReal]
  refine ⟨hpair1.of_smul hε, ?_, ?_⟩
  · rw [integral_const_mul,
      ← integral_map hT.aemeasurable hpair1.1.aestronglyMeasurable, hP1, hsmul_toReal]
    ring
  · rw [integral_const_mul,
      ← integral_map hT.aemeasurable hpair1.2.1.aestronglyMeasurable, hQ1, hsmul_toReal]
    ring
private lemma gibbsFactor_quadratic_eq {d : ℕ} (ε : ℝ≥0)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    TauCeti.entropicGibbsFactor quadraticTransportCost ε f g z =
      Real.exp ((f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) / ε) := by
  rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z),
    quadraticTransportCost_toReal]
private lemma IsSchroedingerPotentialPair.integrable_gibbsFactor {d : ℕ} {ε : ℝ≥0}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsSchroedingerPotentialPair ε P Q f g) :
    Integrable (TauCeti.entropicGibbsFactor quadraticTransportCost ε f g) (P.prod Q) := by
  rcases h with ⟨hf_m, hg_m, -, -, hrow, -⟩
  have hm := TauCeti.measurable_entropicGibbsFactor (ε := ε) measurable_quadraticTransportCost
    hf_m hg_m
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have heq : (∫⁻ z, ‖TauCeti.entropicGibbsFactor quadraticTransportCost ε f g z‖ₑ ∂P.prod Q) =
      ∫⁻ z, ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost ε f g z)
        ∂P.prod Q :=
    lintegral_congr fun z ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (TauCeti.entropicGibbsFactor_nonneg z)]
  rw [hasFiniteIntegral_def, heq, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  have hrow_lint : ∀ x,
      ∫⁻ y, ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost ε f g (x, y)) ∂Q =
        1 := fun x ↦ by
    simp_rw [gibbsFactor_quadratic_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hrow x).1 (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      (hrow x).2, ENNReal.ofReal_one]
  simp_rw [hrow_lint]; simp
/-- The Gibbs measure associated to an everywhere Schrödinger potential pair is a coupling of
`P` and `Q`. -/
theorem IsSchroedingerPotentialPair.isCoupling_withDensity {d : ℕ} {ε : ℝ≥0}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsSchroedingerPotentialPair ε P Q f g) :
    TauCeti.IsCoupling
      ((P.prod Q).withDensity fun z ↦
        ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost ε f g z)) P Q := by
  rcases h with ⟨hf_m, hg_m, -, -, hrow, hcol⟩
  have hm := TauCeti.measurable_entropicGibbsFactor (ε := ε) measurable_quadraticTransportCost
    hf_m hg_m
  have hrow' : ∀ᵐ x ∂P,
      ∫⁻ y, ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost ε f g (x, y)) ∂Q =
        1 := ae_of_all _ fun x ↦ by
    simp_rw [gibbsFactor_quadratic_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hrow x).1 (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      (hrow x).2, ENNReal.ofReal_one]
  have hcol' : ∀ᵐ y ∂Q,
      ∫⁻ x, ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost ε f g (x, y)) ∂P =
        1 := ae_of_all _ fun y ↦ by
    simp_rw [gibbsFactor_quadratic_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hcol y).1 (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      (hcol y).2, ENNReal.ofReal_one]
  exact TauCeti.isCoupling_withDensity_of_lintegral_eq (by simp)
    hm.ennreal_ofReal.aemeasurable hrow' hcol'
/-- Strong entropic duality for an everywhere Schrödinger potential pair:
`S_ε(P, Q) = ∫ f dP + ∫ g dQ` and `S_ε(P, Q) < ∞`. -/
theorem IsSchroedingerPotentialPair.entropicTransportCost_toReal_eq {d : ℕ} {ε : ℝ≥0}
    (hε : ε ≠ 0) {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsSchroedingerPotentialPair ε P Q f g) :
    TauCeti.entropicTransportCost quadraticTransportCost ε P Q ≠ ∞ ∧
      (TauCeti.entropicTransportCost quadraticTransportCost ε P Q).toReal =
        ∫ x, f x ∂P + ∫ y, g y ∂Q := by
  have hπ := h.isCoupling_withDensity
  have hπ_eq : ((P.prod Q).withDensity fun z ↦
      ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost ε f g z)) =
      (P.prod Q).withDensity fun z ↦
        ENNReal.ofReal (Real.exp ((f z.1 + g z.2 - (quadraticTransportCost z).toReal) / ε)) := by
    congr 1; funext z
    rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z)]
  have hval := TauCeti.entropicTransportCost_eq_ofReal_of_eq_withDensity hπ
    measurable_quadraticTransportCost.aemeasurable
    (ae_of_all _ quadraticTransportCost_ne_top) hε hπ_eq h.2.2.1 h.2.2.2.1
  refine ⟨hval ▸ ENNReal.ofReal_ne_top, ?_⟩
  have hnn : 0 ≤ TauCeti.kantorovichDualValue P Q f g := by
    by_contra hneg
    push Not at hneg
    have hcost0 : TauCeti.entropicTransportCost quadraticTransportCost ε P Q = 0 := by
      rw [hval, ENNReal.ofReal_eq_zero]; exact hneg.le
    set π := (P.prod Q).withDensity fun z ↦
      ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost ε f g z)
    have := hπ.isProbabilityMeasure
    have hopt := hπ.lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
      measurable_quadraticTransportCost.aemeasurable
      (ae_of_all _ quadraticTransportCost_ne_top) hε hπ_eq h.2.2.1 h.2.2.2.1
    rw [hcost0] at hopt
    have hkl0 : klDiv π (P.prod Q) = 0 := by
      have hmul0 : (ε : ℝ≥0∞) * klDiv π (P.prod Q) = 0 :=
        nonpos_iff_eq_zero.1 ((le_add_self).trans hopt.le)
      exact (mul_eq_zero.1 hmul0).resolve_left (ENNReal.coe_ne_zero.2 hε)
    have hπ_prod : π = P.prod Q := klDiv_eq_zero_iff.1 hkl0
    have hm := TauCeti.measurable_entropicGibbsFactor (ε := ε) measurable_quadraticTransportCost
      h.1 h.2.1
    have hdens : (fun z ↦
        ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost ε f g z)) =ᵐ[P.prod Q]
        (fun _ ↦ (1 : ℝ≥0∞)) := by
      rw [← withDensity_eq_iff_of_sigmaFinite hm.ennreal_ofReal.aemeasurable
        measurable_const.aemeasurable]
      exact hπ_prod.trans withDensity_one.symm
    have hsum_nn : ∀ᵐ z ∂P.prod Q, 0 ≤ f z.1 + g z.2 := by
      filter_upwards [hdens] with z hz
      rw [gibbsFactor_quadratic_eq, ← ENNReal.ofReal_one] at hz
      have hexp1 := (ENNReal.ofReal_eq_ofReal_iff (Real.exp_nonneg _) zero_le_one).1 hz
      have harg0 : (f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2) / (ε : ℝ) = 0 :=
        Real.exp_injective (hexp1.trans Real.exp_zero.symm)
      have hnum0 : f z.1 + g z.2 - ‖z.1 - z.2‖ ^ 2 / 2 = 0 :=
        (div_eq_zero_iff.1 harg0).resolve_right (NNReal.coe_ne_zero.2 hε)
      linarith [sq_nonneg ‖z.1 - z.2‖]
    have hkd_nn : 0 ≤ TauCeti.kantorovichDualValue P Q f g := by
      rw [TauCeti.kantorovichDualValue_eq_integral (TauCeti.isCoupling_prod P Q)
        h.2.2.1 h.2.2.2.1]
      exact integral_nonneg_of_ae hsum_nn
    linarith
  rw [hval, ENNReal.toReal_ofReal hnn, TauCeti.kantorovichDualValue_def]
/-- Weak entropic duality upper bound against `S_ε(P, Q)` when an everywhere Schrödinger potential
pair exists. -/
theorem IsSchroedingerPotentialPair.entropicDualValue_le {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsSchroedingerPotentialPair ε P Q f g)
    (hφ : Integrable φ P) (hψ : Integrable ψ Q)
    (hexp : Integrable (TauCeti.entropicGibbsFactor quadraticTransportCost ε φ ψ) (P.prod Q)) :
    TauCeti.entropicDualValue quadraticTransportCost ε P Q φ ψ ≤
      (TauCeti.entropicTransportCost quadraticTransportCost ε P Q).toReal :=
  TauCeti.entropicDualValue_le_toReal_entropicTransportCost
    (h.entropicTransportCost_toReal_eq hε).1 measurable_quadraticTransportCost.aemeasurable
    hε hφ hψ hexp
/-! ### 3. Existence, `C^∞` Smoothness, and Everywhere Uniqueness for Subgaussian Marginals -/
private lemma norm_iteratedFDeriv_neg_half_norm_sq_le {d : ℕ} (j : ℕ) (h1 : 1 ≤ j)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ j (fun x : EuclideanSpace ℝ (Fin d) ↦ -‖x‖ ^ 2 / 2) u‖ ≤
      (1 + ‖u‖) ^ j := by
  let E := EuclideanSpace ℝ (Fin d)
  let q : E → ℝ := fun x ↦ -‖x‖ ^ 2 / 2
  have hq_eq : q = fun x : E ↦ (-2⁻¹ : ℝ) * ‖x‖ ^ 2 := by ext x; dsimp only [q]; ring
  have hfderiv_q : fderiv ℝ q = fun x : E ↦ -(innerSL ℝ x) := by
    ext x v
    have hd : HasFDerivAt q ((-2⁻¹ : ℝ) • (2 • innerSL ℝ x)) x := by
      rw [hq_eq]
      exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-2⁻¹ : ℝ)
    rw [hd.fderiv]
    simp
  have hfderiv2_q : fderiv ℝ (fderiv ℝ q) = fun _ : E ↦ -(innerSL ℝ (E := E)) := by
    ext x v w
    rw [hfderiv_q]
    have hd : HasFDerivAt (fun y : E ↦ -(innerSL ℝ y)) (-(innerSL ℝ (E := E))) x :=
      (innerSL ℝ (E := E)).hasFDerivAt.neg
    rw [hd.fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
  match j with
  | 0 => omega
  | 1 =>
    have hstep := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 0) (f := q) (x := u) w
    rw [hstep, iteratedFDeriv_zero_apply, hfderiv_q]
    simp only [Fin.last, neg_apply, innerSL_apply_apply, Real.norm_eq_abs, abs_neg,
      Fin.prod_univ_one, pow_one]
    exact (abs_real_inner_le_norm u (w 0)).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg u]) (norm_nonneg _))
  | 2 =>
    have hstep1 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 1) (f := q) (x := u) w
    have hstep2 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 0) (f := fderiv ℝ q) (x := u)
      (Fin.init w)
    have hval : iteratedFDeriv ℝ 2 q u w = -⟪w 0, w 1⟫ := by
      have h12 : iteratedFDeriv ℝ 2 q u w =
          (iteratedFDeriv ℝ 1 (fderiv ℝ q) u (Fin.init w)) (w (Fin.last 1)) := hstep1
      rw [h12, hstep2, iteratedFDeriv_zero_apply, hfderiv2_q]
      simp only [Fin.init, Fin.last, neg_apply]; rfl
    rw [hval, Real.norm_eq_abs, abs_neg, Fin.prod_univ_two]
    have h1_le : (1 : ℝ) ≤ (1 + ‖u‖) ^ 2 := by nlinarith [norm_nonneg u]
    exact (abs_real_inner_le_norm (w 0) (w 1)).trans
      (le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1_le)
  | m + 3 =>
    have hstep1 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 2) (f := q) (x := u) w
    have hstep2 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 1) (f := fderiv ℝ q)
      (x := u) (Fin.init w)
    have hconst : iteratedFDeriv ℝ (m + 1) (fderiv ℝ (fderiv ℝ q)) u = 0 := by
      rw [hfderiv2_q]
      exact congr_fun
        (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero m) (-(innerSL ℝ (E := E)))) u
    have hval : iteratedFDeriv ℝ (m + 3) q u w = 0 := by
      have h12 : iteratedFDeriv ℝ (m + 3) q u w =
          (iteratedFDeriv ℝ (m + 2) (fderiv ℝ q) u (Fin.init w)) (w (Fin.last (m + 2))) := hstep1
      have h23 : iteratedFDeriv ℝ (m + 2) (fderiv ℝ q) u (Fin.init w) =
          (iteratedFDeriv ℝ (m + 1) (fderiv ℝ (fderiv ℝ q)) u (Fin.init (Fin.init w)))
            ((Fin.init w) (Fin.last (m + 1))) := hstep2
      rw [h12, h23, hconst]; rfl
    rw [hval, norm_zero]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
private lemma norm_iteratedFDeriv_exp_neg_half_norm_sq_le {d : ℕ} (i : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ i (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x‖ ^ 2 / 2)) u‖ ≤
      (i.factorial : ℝ) * Real.exp (-‖u‖ ^ 2 / 2) * (1 + ‖u‖) ^ i := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -‖x‖ ^ 2 / 2
  have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) q := ((contDiff_norm_sq ℝ).neg).div_const 2
  have hexp_deriv : ∀ k : ℕ, ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.exp t‖ ≤ Real.exp t := fun k t ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
    have hit : deriv^[k] Real.exp = Real.exp := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, Real.deriv_exp]
    rw [hit, Real.norm_of_nonneg (Real.exp_nonneg t)]
  exact norm_iteratedFDeriv_comp_le Real.contDiff_exp hq_smooth (by simp) u
    (fun k _ ↦ hexp_deriv k (q u)) (fun j hj1 _ ↦ norm_iteratedFDeriv_neg_half_norm_sq_le j hj1 u)
private lemma norm_iteratedFDeriv_exp_sub_half_norm_sq_le {d : ℕ} (i : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖z - y‖ ^ 2 / 2)) x‖ ≤
      (i.factorial : ℝ) * Real.exp (-‖x - y‖ ^ 2 / 2) * (1 + ‖x - y‖) ^ i := by
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ Real.exp (-‖u‖ ^ 2 / 2)
  rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖z - y‖ ^ 2 / 2)) =
    fun z ↦ h (z - y) from rfl, iteratedFDeriv_comp_sub (f := h) i y x]
  exact norm_iteratedFDeriv_exp_neg_half_norm_sq_le i (x - y)
private lemma sinkhorn_smooth_step {d : ℕ} [NeZero d] {σ : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ : IsEuclideanSubgaussian σ Q) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_m : Measurable g)
    {C_g M_g : ℝ}
    (hg_up : ∀ y, g y ≤ C_g + M_g * ‖y‖ + ‖y‖ ^ 2 / 2)
    {B₀ : Set (EuclideanSpace ℝ (Fin d))} (hB₀_m : MeasurableSet B₀) (hB₀_pos : Q B₀ ≠ 0)
    {K_g : ℝ} (hK_g : 0 ≤ K_g) (hB₀_bd : ∀ y ∈ B₀, ‖y‖ ≤ K_g ∧ -K_g ≤ g y) :
    let Z : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ∫ y, Real.exp (g y - ‖x - y‖ ^ 2 / 2) ∂Q
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -Real.log (Z x)
    (∀ x, Integrable (fun y ↦ Real.exp (g y - ‖x - y‖ ^ 2 / 2)) Q) ∧
      (∀ x, 0 < Z x) ∧
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x, Integrable (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) Q ∧
        ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q = 1) ∧
      (∃ C_f M_f : ℝ, 0 ≤ M_f ∧ ∀ x, f x ≤ C_f + M_f * ‖x‖ + ‖x‖ ^ 2 / 2) ∧
      (∃ A_f B_f : ℝ, 0 ≤ A_f ∧ 0 ≤ B_f ∧ ∀ x, -(A_f + B_f * ‖x‖ ^ 2) ≤ f x) := by
  intro Z f
  let E := EuclideanSpace ℝ (Fin d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hσ_pos := hQ.sigma_pos
  have hexp_cancel : ∀ x y : E,
      g y - ‖x - y‖ ^ 2 / 2 ≤ C_g - ‖x‖ ^ 2 / 2 + (M_g + ‖x‖) * ‖y‖ := fun x y ↦ by
    have hns := norm_sub_sq_real x y
    have hin : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    linarith [hg_up y]
  have hint_Z : ∀ x : E, Integrable (fun y ↦ Real.exp (g y - ‖x - y‖ ^ 2 / 2)) Q := fun x ↦ by
    refine ((hQ.integrable_exp_mul_norm (M_g + ‖x‖)).const_mul
      (Real.exp (C_g - ‖x‖ ^ 2 / 2))).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    exact Real.exp_le_exp.2 (hexp_cancel x y)
  have hQB₀_real : 0 < Q.real B₀ := ENNReal.toReal_pos hB₀_pos (measure_ne_top Q B₀)
  have hZ_lower : ∀ x : E,
      Q.real B₀ * Real.exp (-K_g - K_g ^ 2 / 2 - K_g * ‖x‖ - ‖x‖ ^ 2 / 2) ≤ Z x := fun x ↦ by
    have hlow_B₀ : ∀ y ∈ B₀,
        Real.exp (-K_g - K_g ^ 2 / 2 - K_g * ‖x‖ - ‖x‖ ^ 2 / 2) ≤
          Real.exp (g y - ‖x - y‖ ^ 2 / 2) := fun y hy ↦ by
      rcases hB₀_bd y hy with ⟨hy_n, hy_g⟩
      have hns := norm_sub_sq_real x y
      have hin : -‖x‖ * ‖y‖ ≤ ⟪x, y⟫ := by linarith [abs_le.1 (abs_real_inner_le_norm x y)]
      have hmul : ‖x‖ * ‖y‖ ≤ K_g * ‖x‖ := by
        linarith [mul_le_mul_of_nonneg_left hy_n (norm_nonneg x)]
      have hsq : ‖y‖ ^ 2 ≤ K_g ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy_n 2
      exact Real.exp_le_exp.2 (by linarith)
    calc Q.real B₀ * Real.exp (-K_g - K_g ^ 2 / 2 - K_g * ‖x‖ - ‖x‖ ^ 2 / 2)
      _ = ∫ _ in B₀, Real.exp (-K_g - K_g ^ 2 / 2 - K_g * ‖x‖ - ‖x‖ ^ 2 / 2) ∂Q := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in B₀, Real.exp (g y - ‖x - y‖ ^ 2 / 2) ∂Q :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top Q B₀))
            (hint_Z x).integrableOn hB₀_m hlow_B₀
      _ ≤ Z x := setIntegral_le_integral (hint_Z x) (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  have hZ_pos : ∀ x : E, 0 < Z x := fun x ↦
    (mul_pos hQB₀_real (Real.exp_pos _)).trans_le (hZ_lower x)
  have hf_up : ∃ C_f M_f : ℝ, 0 ≤ M_f ∧ ∀ x : E, f x ≤ C_f + M_f * ‖x‖ + ‖x‖ ^ 2 / 2 := by
    refine ⟨-Real.log (Q.real B₀) + K_g + K_g ^ 2 / 2, K_g, hK_g, fun x ↦ ?_⟩
    have hlog := Real.log_le_log (mul_pos hQB₀_real (Real.exp_pos _)) (hZ_lower x)
    rw [Real.log_mul hQB₀_real.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    dsimp only [f]; linarith
  have hf_low : ∃ A_f B_f : ℝ, 0 ≤ A_f ∧ 0 ≤ B_f ∧ ∀ x : E, -(A_f + B_f * ‖x‖ ^ 2) ≤ f x := by
    let A_f := max 0 (C_g + Real.log 2 + (d : ℝ) * σ ^ 2 * M_g ^ 2)
    let B_f := (d : ℝ) * σ ^ 2
    refine ⟨A_f, B_f, le_max_left _ _, by positivity, fun x ↦ ?_⟩
    have hZ_up : Z x ≤ 2 * Real.exp (C_g + (d : ℝ) * σ ^ 2 * (M_g + ‖x‖) ^ 2 / 2) := by
      calc Z x
        _ ≤ ∫ y, Real.exp (C_g - ‖x‖ ^ 2 / 2) * Real.exp ((M_g + ‖x‖) * ‖y‖) ∂Q :=
            integral_mono (hint_Z x) ((hQ.integrable_exp_mul_norm _).const_mul _) fun y ↦ by
              rw [← Real.exp_add]; exact Real.exp_le_exp.2 (hexp_cancel x y)
        _ = Real.exp (C_g - ‖x‖ ^ 2 / 2) * ∫ y, Real.exp ((M_g + ‖x‖) * ‖y‖) ∂Q :=
            integral_const_mul _ _
        _ ≤ Real.exp (C_g - ‖x‖ ^ 2 / 2) *
              (2 * Real.exp ((d : ℝ) * σ ^ 2 * (M_g + ‖x‖) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (hQ.integral_exp_mul_norm_le (M_g + ‖x‖))
              (Real.exp_nonneg _)
        _ = 2 * (Real.exp (C_g - ‖x‖ ^ 2 / 2) *
              Real.exp ((d : ℝ) * σ ^ 2 * (M_g + ‖x‖) ^ 2 / 2)) := by ring
        _ = 2 * Real.exp (C_g - ‖x‖ ^ 2 / 2 + (d : ℝ) * σ ^ 2 * (M_g + ‖x‖) ^ 2 / 2) := by
            rw [← Real.exp_add]
        _ ≤ 2 * Real.exp (C_g + (d : ℝ) * σ ^ 2 * (M_g + ‖x‖) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [sq_nonneg ‖x‖])) zero_le_two
    have hlog := Real.log_le_log (hZ_pos x) hZ_up
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hsq_le : (M_g + ‖x‖) ^ 2 / 2 ≤ M_g ^ 2 + ‖x‖ ^ 2 := by
      linarith [sq_nonneg (M_g - ‖x‖), add_sq M_g ‖x‖, sub_sq M_g ‖x‖]
    have hmul_sq : (d : ℝ) * σ ^ 2 * ((M_g + ‖x‖) ^ 2 / 2) ≤
        (d : ℝ) * σ ^ 2 * M_g ^ 2 + B_f * ‖x‖ ^ 2 := by
      dsimp only [B_f]
      linarith [mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ (d : ℝ) * σ ^ 2 by positivity)]
    have hA_le : C_g + Real.log 2 + (d : ℝ) * σ ^ 2 * M_g ^ 2 ≤ A_f := le_max_right _ _
    dsimp only [f]; linarith
  have hZ_smooth : ContDiff ℝ (⊤ : ℕ∞) Z := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    let R : ℝ := ‖x₀‖ + 1
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    let s : Set E := Metric.ball 0 R
    have hx₀_s : x₀ ∈ s := by simp only [s, Metric.mem_ball, dist_zero_right, R]; linarith
    let h_gauss : E → ℝ := fun u ↦ Real.exp (-‖u‖ ^ 2 / 2)
    have hh_gauss : ContDiff ℝ (⊤ : ℕ∞) h_gauss :=
      Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).neg).div_const 2)
    let F : E → E → ℝ := fun x y ↦ Real.exp (g y) • h_gauss (x - y)
    have hZ_eq : Z = fun x ↦ ∫ y, F x y ∂Q := by
      ext x; dsimp only [Z, F, h_gauss, smul_eq_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    have hF_smooth : ∀ y : E, ContDiff ℝ (⊤ : ℕ∞) (F · y) := fun y ↦
      (hh_gauss.comp (contDiff_id.sub contDiff_const)).const_smul (Real.exp (g y))
    let bound : ℕ → E → ℝ := fun i y ↦
      (i.factorial : ℝ) ^ 2 * Real.exp (C_g + i * (1 + R)) *
        Real.exp ((M_g + R + i) * ‖y‖)
    have hp_eq : ∀ (x y : E) (i : ℕ),
        iteratedFDeriv ℝ i (F · y) x =
          Real.exp (g y) • iteratedFDeriv ℝ i (fun z ↦ h_gauss (z - y)) x := fun x y i ↦ by
      have hc_at : ContDiffAt ℝ i (fun z : E ↦ h_gauss (z - y)) x :=
        ((hh_gauss.comp (contDiff_id.sub contDiff_const)).contDiffAt).of_le (by simp)
      exact iteratedFDeriv_const_smul_apply (a := Real.exp (g y)) hc_at
    have h_meas : ∀ x ∈ s, ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ (⊤ : ℕ∞) →
        AEStronglyMeasurable (fun y ↦ ftaylorSeries ℝ (F · y) x i) Q := fun x _ i _ ↦ by
      change AEStronglyMeasurable (fun y ↦ iteratedFDeriv ℝ i (F · y) x) Q
      simp_rw [hp_eq x _ i]
      have hcont_y : Continuous (fun y : E ↦ iteratedFDeriv ℝ i (fun z ↦ h_gauss (z - y)) x) := by
        have heq_t : (fun y : E ↦ iteratedFDeriv ℝ i (fun z ↦ h_gauss (z - y)) x) =
            fun y ↦ iteratedFDeriv ℝ i h_gauss (x - y) :=
          funext fun y ↦ iteratedFDeriv_comp_sub (f := h_gauss) i y x
        rw [heq_t]
        exact (hh_gauss.continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.sub continuous_id)
      exact (hg_m.exp.aestronglyMeasurable).smul hcont_y.aestronglyMeasurable
    have h_bound : ∀ᵐ y ∂Q, ∀ x ∈ s, ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ (⊤ : ℕ∞) →
        ‖ftaylorSeries ℝ (F · y) x i‖ ≤ bound i y := ae_of_all _ fun y x hx i _ ↦ by
      have hxR : ‖x‖ < R := by simpa [s, dist_zero_right] using hx
      change ‖iteratedFDeriv ℝ i (F · y) x‖ ≤ bound i y
      rw [hp_eq x y i, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have h1 := mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_exp_sub_half_norm_sq_le i x y)
        (Real.exp_nonneg (g y))
      have hexp_xy : Real.exp (g y) * Real.exp (-‖x - y‖ ^ 2 / 2) ≤
          Real.exp (C_g + (M_g + R) * ‖y‖) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hmulR : (M_g + ‖x‖) * ‖y‖ ≤ (M_g + R) * ‖y‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
        linarith [hexp_cancel x y, sq_nonneg ‖x‖]
      have hpow_xy : (1 + ‖x - y‖) ^ i ≤
          (i.factorial : ℝ) * Real.exp (i * (1 + R) + i * ‖y‖) := by
        have hexp_1 : 1 + ‖x - y‖ ≤ Real.exp (1 + R + ‖y‖) := by
          have hle_norm : ‖x - y‖ ≤ 1 + R + ‖y‖ := by linarith [norm_sub_le x y]
          exact (by linarith [Real.add_one_le_exp ‖x - y‖] : 1 + ‖x - y‖ ≤ Real.exp ‖x - y‖).trans
            (Real.exp_le_exp.2 hle_norm)
        have hpow_e : (1 + ‖x - y‖) ^ i ≤ Real.exp (i * (1 + R) + i * ‖y‖) := by
          calc (1 + ‖x - y‖) ^ i
            _ ≤ (Real.exp (1 + R + ‖y‖)) ^ i := pow_le_pow_left₀ (by positivity) hexp_1 i
            _ = Real.exp (i * (1 + R + ‖y‖)) := (Real.exp_natCast_mul i _).symm
            _ = Real.exp (i * (1 + R) + i * ‖y‖) := by ring_nf
        have hfac1 : (1 : ℝ) ≤ i.factorial := by exact_mod_cast Nat.factorial_pos i
        exact hpow_e.trans (le_mul_of_one_le_left (Real.exp_nonneg _) hfac1)
      calc Real.exp (g y) * ‖iteratedFDeriv ℝ i (fun z ↦ h_gauss (z - y)) x‖
        _ ≤ Real.exp (g y) * ((i.factorial : ℝ) * Real.exp (-‖x - y‖ ^ 2 / 2) *
              (1 + ‖x - y‖) ^ i) := h1
        _ = (i.factorial : ℝ) * (Real.exp (g y) * Real.exp (-‖x - y‖ ^ 2 / 2)) *
              (1 + ‖x - y‖) ^ i := by ring
        _ ≤ (i.factorial : ℝ) * Real.exp (C_g + (M_g + R) * ‖y‖) *
              ((i.factorial : ℝ) * Real.exp (i * (1 + R) + i * ‖y‖)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_xy (by positivity)) hpow_xy
              (by positivity) (by positivity)
        _ = (i.factorial : ℝ) ^ 2 *
              (Real.exp (C_g + (M_g + R) * ‖y‖) * Real.exp (i * (1 + R) + i * ‖y‖)) := by ring
        _ = bound i y := by
            dsimp only [bound]
            rw [← Real.exp_add, mul_assoc, ← Real.exp_add]
            congr 2; ring
    have h_int_bound : ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ (⊤ : ℕ∞) → Integrable (bound i) Q := fun i _ ↦
      (hQ.integrable_exp_mul_norm (M_g + R + i)).const_mul _
    have h_diff : ∀ᵐ y ∂Q,
        HasFTaylorSeriesUpToOn ((⊤ : ℕ∞) : WithTop ℕ∞) (F · y) (ftaylorSeries ℝ (F · y)) s :=
      ae_of_all _ fun y ↦ (hF_smooth y).ftaylorSeries.hasFTaylorSeriesUpToOn s
    have h_ft := hasFTaylorSeriesUpToOn_integral_of_le_bound (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      Metric.isOpen_ball h_meas h_bound h_int_bound h_diff
    rw [hZ_eq]
    have hcd_on : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ ∫ y, F x y ∂Q) s := fun x hx m _ ↦
      ⟨s, (insert_eq_of_mem hx).symm ▸ self_mem_nhdsWithin, _, h_ft.of_le (by simp)⟩
    exact (hcd_on x₀ hx₀_s).contDiffAt (Metric.isOpen_ball.mem_nhds hx₀_s)
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := (hZ_smooth.log fun x ↦ (hZ_pos x).ne').neg
  have hmarg : ∀ x : E, Integrable (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) Q ∧
      ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q = 1 := fun x ↦ by
    have heq_fn : (fun y ↦ Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) =
        fun y ↦ Real.exp (f x) * Real.exp (g y - ‖x - y‖ ^ 2 / 2) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [heq_fn]
    refine ⟨(hint_Z x).const_mul (Real.exp (f x)), ?_⟩
    rw [integral_const_mul]
    change Real.exp (f x) * Z x = 1
    dsimp only [f]
    rw [Real.exp_neg, Real.exp_log (hZ_pos x), inv_mul_cancel₀ (hZ_pos x).ne']
  exact ⟨hint_Z, hZ_pos, hf_smooth, hmarg, hf_up, hf_low⟩
private lemma exists_positive_measure_bounded_level {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) :
    ∃ M : ℕ, μ {x | ‖x‖ ≤ (M : ℝ) ∧ |h x| ≤ (M : ℝ)} ≠ 0 ∧
      MeasurableSet {x | ‖x‖ ≤ (M : ℝ) ∧ |h x| ≤ (M : ℝ)} := by
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun M ↦ {x | ‖x‖ ≤ (M : ℝ) ∧ |h x| ≤ (M : ℝ)}
  have hA_m : ∀ M, MeasurableSet (A M) := fun M ↦
    (measurable_norm measurableSet_Iic).inter (hh.norm measurableSet_Iic)
  have hunion : (⋃ M : ℕ, A M) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true, A]
    obtain ⟨M₁, hM₁⟩ := exists_nat_ge ‖x‖
    obtain ⟨M₂, hM₂⟩ := exists_nat_ge |h x|
    exact ⟨max M₁ M₂, hM₁.trans (by exact_mod_cast le_max_left M₁ M₂),
      hM₂.trans (by exact_mod_cast le_max_right M₁ M₂)⟩
  have hex : ∃ M : ℕ, μ (A M) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have h0 : μ univ = 0 := by rw [← hunion]; exact measure_iUnion_null hall0
    exact IsProbabilityMeasure.ne_zero μ (Measure.measure_univ_eq_zero.1 h0)
  obtain ⟨M, hM⟩ := hex
  exact ⟨M, hM, hA_m M⟩
private lemma integrable_exp_neg_div {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {c : X → ℝ≥0∞} (hc : Measurable c) (ε : ℝ≥0) :
    Integrable (fun z ↦ Real.exp (-((c z).toReal / ε))) μ :=
  (integrable_const (1 : ℝ)).mono' (((hc.ennreal_toReal.div_const _).neg).exp.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg ENNReal.toReal_nonneg ε.coe_nonneg)))
/-- **Existence and `C^∞` smoothness of normalized Schrödinger potentials** for subgaussian
probability measures on `ℝ^d` (`d ≥ 1`, `ε ≠ 0`). -/
theorem exists_isNormalizedSchroedingerPair_subgaussian {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q) :
    ∃ f g : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧ IsNormalizedSchroedingerPair ε P Q f g := by
  suffices h_unit : ∀ {σ' : ℝ} {P' Q' : Measure (EuclideanSpace ℝ (Fin d))}
      [IsProbabilityMeasure P'] [IsProbabilityMeasure Q'],
      IsEuclideanSubgaussian σ' P' → IsEuclideanSubgaussian σ' Q' →
      ∃ f₁ g₁ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) f₁ ∧ ContDiff ℝ (⊤ : ℕ∞) g₁ ∧
          IsNormalizedSchroedingerPair 1 P' Q' f₁ g₁ by
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
    have hs_pos : 0 < (Real.sqrt (ε : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hε_pos)
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (Real.sqrt (ε : ℝ))⁻¹ • x
    have hT_aem : AEMeasurable T P := (continuous_const_smul _).measurable.aemeasurable
    have hT_aemQ : AEMeasurable T Q := (continuous_const_smul _).measurable.aemeasurable
    have : IsProbabilityMeasure (P.map T) :=
      (Measure.isProbabilityMeasure_map_iff hT_aem).2 inferInstance
    have : IsProbabilityMeasure (Q.map T) :=
      (Measure.isProbabilityMeasure_map_iff hT_aemQ).2 inferInstance
    obtain ⟨f₁, g₁, hf₁_s, hg₁_s, hnorm₁⟩ :=
      h_unit (hP.map_smul hs_pos) (hQ.map_smul hs_pos)
    refine ⟨fun x ↦ (ε : ℝ) * f₁ (T x), fun y ↦ (ε : ℝ) * g₁ (T y),
      (hf₁_s.comp (contDiff_id.const_smul _)).const_smul (ε : ℝ),
      (hg₁_s.comp (contDiff_id.const_smul _)).const_smul (ε : ℝ), hnorm₁.of_smul hε⟩
  intro σ' P' Q' _ _ hP' hQ'
  let E := EuclideanSpace ℝ (Fin d)
  let c := quadraticTransportCost (d := d)
  have hc_m : Measurable c := measurable_quadraticTransportCost
  have hexp_c := integrable_exp_neg_div (μ := P'.prod Q') hc_m 1
  let R := (P'.prod Q').tilted fun z : E × E ↦ -((c z).toReal / (1 : ℝ≥0))
  have : IsProbabilityMeasure R := isProbabilityMeasure_tilted hexp_c
  have hR_ac : R ≪ P'.prod Q' := tilted_absolutelyContinuous _ _
  have hPQ_ac : P'.prod Q' ≪ R := absolutelyContinuous_tilted hexp_c
  have hOT_fin := entropicTransportCost_quadratic_ne_top_of_subgaussian 1 hP' hQ'
  have hOT_eq := TauCeti.entropicTransportCost_eq_mul_schroedingerValue_add (μ := P') (ν := Q')
    hc_m.aemeasurable (ae_of_all _ quadraticTransportCost_ne_top) one_ne_zero
  have hS_fin : TauCeti.schroedingerValue R P' Q' ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.coe_one, one_mul, top_add] at hOT_eq; exact hOT_fin hOT_eq
  obtain ⟨π, hπ, hπ_val⟩ := TauCeti.exists_isCoupling_klDiv_eq_schroedingerValue hS_fin
  obtain ⟨φ, ψ, hφ_m, hψ_m, -, hπ_R⟩ :=
    TauCeti.exists_measurable_add_eq_ae_of_klDiv_eq_schroedingerValue hR_ac hPQ_ac hπ hπ_val hS_fin
  let Z₀ : ℝ := ∫ z, Real.exp (-((c z).toReal / (1 : ℝ≥0))) ∂P'.prod Q'
  have hZ₀_pos : 0 < Z₀ := integral_exp_pos hexp_c
  let f₀ : E → ℝ := fun x ↦ φ x - Real.log Z₀
  let g₀ : E → ℝ := ψ
  have hf₀_m : Measurable f₀ := hφ_m.sub_const _
  have hg₀_m : Measurable g₀ := hψ_m
  let ρ₀ : E × E → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (Real.exp (f₀ z.1 + g₀ z.2 - ‖z.1 - z.2‖ ^ 2 / 2))
  have hρ₀_m : Measurable ρ₀ := by unfold ρ₀; fun_prop
  have hπ_prod : π = (P'.prod Q').withDensity ρ₀ := by
    have hh_c : Measurable (fun z : E × E ↦ Real.exp (-((c z).toReal / (1 : ℝ≥0)))) :=
      (((hc_m.ennreal_toReal).div_const _).neg).exp
    have hh_φψ : Measurable (fun z : E × E ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2))) :=
      ((hφ_m.comp measurable_fst).add (hψ_m.comp measurable_snd)).exp.ennreal_ofReal
    rw [hπ_R, show R = (P'.prod Q').tilted _ from rfl, Measure.tilted,
      ← withDensity_mul₀ (hh_c.div_const _).ennreal_ofReal.aemeasurable hh_φψ.aemeasurable]
    congr 1; funext z
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hZ_eq : (∫ x, Real.exp (-((c x).toReal / (1 : ℝ≥0))) ∂P'.prod Q') =
        Real.exp (Real.log Z₀) := (Real.exp_log hZ₀_pos).symm
    rw [hZ_eq, ← Real.exp_sub, ← Real.exp_add]
    dsimp only [f₀, g₀, c]
    rw [quadraticTransportCost_toReal, NNReal.coe_one, div_one]
    congr 1; ring
  have hrow₀ : ∀ᵐ x ∂P', ∫⁻ y, ρ₀ (x, y) ∂Q' = 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hρ₀_m.lintegral_prod_right'
      measurable_const fun s hs _ ↦ ?_
    have hp : ∫⁻ z in s ×ˢ univ, ρ₀ z ∂P'.prod Q' = ∫⁻ x in s, (∫⁻ y, ρ₀ (x, y) ∂Q') ∂P' := by
      rw [setLIntegral_prod _ hρ₀_m.aemeasurable.restrict]; simp_rw [Measure.restrict_univ]; rfl
    rw [← hp, ← withDensity_apply _ (hs.prod MeasurableSet.univ), ← hπ_prod,
      hπ.measure_prod_univ hs, setLIntegral_const, one_mul]
  have hcol₀ : ∀ᵐ y ∂Q', ∫⁻ x, ρ₀ (x, y) ∂P' = 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hρ₀_m.lintegral_prod_left'
      measurable_const fun t ht _ ↦ ?_
    have hp : ∫⁻ z in univ ×ˢ t, ρ₀ z ∂P'.prod Q' = ∫⁻ y in t, (∫⁻ x, ρ₀ (x, y) ∂P') ∂Q' := by
      rw [setLIntegral_prod_symm _ hρ₀_m.aemeasurable.restrict]
      simp_rw [Measure.restrict_univ]; rfl
    rw [← hp, ← withDensity_apply _ (MeasurableSet.univ.prod ht), ← hπ_prod,
      hπ.measure_univ_prod ht, setLIntegral_const, one_mul]
  let S_col : Set E := {y | ∫⁻ x, ρ₀ (x, y) ∂P' = 1}
  have hS_col_m : MeasurableSet S_col := hρ₀_m.lintegral_prod_left' (measurableSet_singleton 1)
  let g₀' : E → ℝ := S_col.indicator g₀
  have hg₀'_m : Measurable g₀' := hg₀_m.indicator hS_col_m
  have hg₀'_ae : g₀' =ᵐ[Q'] g₀ := hcol₀.mono fun y hy ↦ indicator_of_mem hy g₀
  obtain ⟨M₀, hA₀_pos, hA₀_m⟩ := exists_positive_measure_bounded_level P' hf₀_m
  let A₀ : Set E := {x | ‖x‖ ≤ (M₀ : ℝ) ∧ |f₀ x| ≤ (M₀ : ℝ)}
  have hP'_A₀ : 0 < P'.real A₀ := ENNReal.toReal_pos hA₀_pos (measure_ne_top P' A₀)
  let C_g₀ : ℝ := max 0 (-Real.log (P'.real A₀) + (M₀ : ℝ) + (M₀ : ℝ) ^ 2 / 2)
  have hg₀'_up : ∀ y : E, g₀' y ≤ C_g₀ + (M₀ : ℝ) * ‖y‖ + ‖y‖ ^ 2 / 2 := fun y ↦ by
    by_cases hy : y ∈ S_col
    · rw [show g₀' y = g₀ y from indicator_of_mem hy g₀]
      have hy_lint : ∫⁻ x, ρ₀ (x, y) ∂P' = 1 := hy
      have hlow_A₀ : ∀ x ∈ A₀,
          ENNReal.ofReal (Real.exp (-(M₀ : ℝ) - (M₀ : ℝ) ^ 2 / 2 + g₀ y -
            (M₀ : ℝ) * ‖y‖ - ‖y‖ ^ 2 / 2)) ≤ ρ₀ (x, y) := fun x ⟨hx_n, hx_f⟩ ↦ by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hns := norm_sub_sq_real x y
        have hin : -‖x‖ * ‖y‖ ≤ ⟪x, y⟫ := by linarith [abs_le.1 (abs_real_inner_le_norm x y)]
        have hmul : ‖x‖ * ‖y‖ ≤ (M₀ : ℝ) * ‖y‖ :=
          mul_le_mul_of_nonneg_right hx_n (norm_nonneg y)
        have hsq : ‖x‖ ^ 2 ≤ (M₀ : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_n 2
        have hfx : -(M₀ : ℝ) ≤ f₀ x := (abs_le.1 hx_f).1
        linarith
      have hset_le : P' A₀ * ENNReal.ofReal (Real.exp (-(M₀ : ℝ) - (M₀ : ℝ) ^ 2 / 2 + g₀ y -
          (M₀ : ℝ) * ‖y‖ - ‖y‖ ^ 2 / 2)) ≤ 1 := by
        calc P' A₀ * ENNReal.ofReal (Real.exp (-(M₀ : ℝ) - (M₀ : ℝ) ^ 2 / 2 + g₀ y -
            (M₀ : ℝ) * ‖y‖ - ‖y‖ ^ 2 / 2))
          _ = ∫⁻ _ in A₀, ENNReal.ofReal (Real.exp (-(M₀ : ℝ) - (M₀ : ℝ) ^ 2 / 2 + g₀ y -
                (M₀ : ℝ) * ‖y‖ - ‖y‖ ^ 2 / 2)) ∂P' := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ x in A₀, ρ₀ (x, y) ∂P' := setLIntegral_mono' hA₀_m hlow_A₀
          _ ≤ ∫⁻ x, ρ₀ (x, y) ∂P' := lintegral_mono' Measure.restrict_le_self le_rfl
          _ = 1 := hy_lint
      have hreal_le : P'.real A₀ * Real.exp (-(M₀ : ℝ) - (M₀ : ℝ) ^ 2 / 2 + g₀ y -
          (M₀ : ℝ) * ‖y‖ - ‖y‖ ^ 2 / 2) ≤ 1 := by
        have htr := ENNReal.toReal_mono ENNReal.one_ne_top hset_le
        rwa [ENNReal.toReal_one, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.exp_nonneg _)] at htr
      have hlog := Real.log_le_log (mul_pos hP'_A₀ (Real.exp_pos _)) hreal_le
      rw [Real.log_one, Real.log_mul hP'_A₀.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
      have hC_ge : -Real.log (P'.real A₀) + (M₀ : ℝ) + (M₀ : ℝ) ^ 2 / 2 ≤ C_g₀ :=
        le_max_right _ _
      linarith
    · rw [show g₀' y = 0 from indicator_of_notMem hy g₀]
      have hC0 : 0 ≤ C_g₀ := le_max_left _ _
      positivity
  obtain ⟨M₁, hB₀_pos, hB₀_m⟩ := exists_positive_measure_bounded_level Q' hg₀'_m
  obtain ⟨hint_Z₁, _, hf₁_smooth, hmarg_f₁, ⟨C_f₁, M_f₁, _, hf₁_up⟩,
      ⟨A_f₁, B_f₁, _, _, hf₁_low⟩⟩ :=
    sinkhorn_smooth_step hQ' hg₀'_m hg₀'_up hB₀_m hB₀_pos
      (Nat.cast_nonneg M₁) (fun y ⟨hy_n, hy_g⟩ ↦ ⟨hy_n, (abs_le.1 hy_g).1⟩)
  let Z₁ : E → ℝ := fun x ↦ ∫ y, Real.exp (g₀' y - ‖x - y‖ ^ 2 / 2) ∂Q'
  let f₁ : E → ℝ := fun x ↦ -Real.log (Z₁ x)
  have hf₁_ae : f₁ =ᵐ[P'] f₀ := by
    filter_upwards [hrow₀] with x hx
    have hcongr : (fun y ↦ ENNReal.ofReal (Real.exp (f₀ x + g₀ y - ‖x - y‖ ^ 2 / 2))) =ᵐ[Q']
        fun y ↦ ENNReal.ofReal (Real.exp (f₀ x + g₀' y - ‖x - y‖ ^ 2 / 2)) :=
      hg₀'_ae.symm.mono fun y hy ↦ by dsimp only; rw [hy]
    have hlint : ∫⁻ y, ENNReal.ofReal (Real.exp (f₀ x + g₀' y - ‖x - y‖ ^ 2 / 2)) ∂Q' = 1 :=
      (lintegral_congr_ae hcongr).symm.trans hx
    have hint_x : Integrable (fun y ↦ Real.exp (f₀ x + g₀' y - ‖x - y‖ ^ 2 / 2)) Q' := by
      have heq_x : (fun y ↦ Real.exp (f₀ x + g₀' y - ‖x - y‖ ^ 2 / 2)) =
          fun y ↦ Real.exp (f₀ x) * Real.exp (g₀' y - ‖x - y‖ ^ 2 / 2) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      rw [heq_x]; exact (hint_Z₁ x).const_mul _
    have hint_eq1 : ∫ y, Real.exp (f₀ x + g₀' y - ‖x - y‖ ^ 2 / 2) ∂Q' = 1 := by
      have hof := ofReal_integral_eq_lintegral_ofReal hint_x
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      rw [hlint, ← ENNReal.ofReal_one] at hof
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
        zero_le_one).1 hof
    have hfac : Real.exp (f₀ x) * Z₁ x = 1 := by
      have heq_x : (fun y ↦ Real.exp (f₀ x + g₀' y - ‖x - y‖ ^ 2 / 2)) =
          fun y ↦ Real.exp (f₀ x) * Real.exp (g₀' y - ‖x - y‖ ^ 2 / 2) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      rw [heq_x, integral_const_mul] at hint_eq1
      exact hint_eq1
    have hZ₁_eq : Z₁ x = Real.exp (-f₀ x) := by
      rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_right hfac
    dsimp only [f₁]; rw [hZ₁_eq, Real.log_exp, neg_neg]
  obtain ⟨M₂, hC₀_pos, hC₀_m⟩ :=
    exists_positive_measure_bounded_level P' hf₁_smooth.continuous.measurable
  obtain ⟨hint_Z₂, _, hg₁_smooth, hmarg_g₁, ⟨C_g₁, M_g₁, _, hg₁_up⟩,
      ⟨A_g₁, B_g₁, _, _, hg₁_low⟩⟩ :=
    sinkhorn_smooth_step hP' hf₁_smooth.continuous.measurable hf₁_up hC₀_m hC₀_pos
      (Nat.cast_nonneg M₂) (fun x ⟨hx_n, hx_f⟩ ↦ ⟨hx_n, (abs_le.1 hx_f).1⟩)
  let Z₂ : E → ℝ := fun y ↦ ∫ x, Real.exp (f₁ x - ‖y - x‖ ^ 2 / 2) ∂P'
  let g₁ : E → ℝ := fun y ↦ -Real.log (Z₂ y)
  have hg₁_ae : g₁ =ᵐ[Q'] g₀' := by
    filter_upwards [hcol₀] with y hy
    have hy_S : y ∈ S_col := hy
    have hg₀'_y : g₀' y = g₀ y := indicator_of_mem hy_S g₀
    have hcongr : (fun x ↦ ENNReal.ofReal (Real.exp (f₀ x + g₀ y - ‖x - y‖ ^ 2 / 2))) =ᵐ[P']
        fun x ↦ ENNReal.ofReal (Real.exp (f₁ x + g₀' y - ‖y - x‖ ^ 2 / 2)) :=
      hf₁_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx, hg₀'_y, norm_sub_rev]
    have hlint : ∫⁻ x, ENNReal.ofReal (Real.exp (f₁ x + g₀' y - ‖y - x‖ ^ 2 / 2)) ∂P' = 1 :=
      (lintegral_congr_ae hcongr).symm.trans hy
    have hint_y : Integrable (fun x ↦ Real.exp (f₁ x + g₀' y - ‖y - x‖ ^ 2 / 2)) P' := by
      have heq_y : (fun x ↦ Real.exp (f₁ x + g₀' y - ‖y - x‖ ^ 2 / 2)) =
          fun x ↦ Real.exp (g₀' y) * Real.exp (f₁ x - ‖y - x‖ ^ 2 / 2) := by
        ext x; rw [← Real.exp_add]; congr 1; ring
      rw [heq_y]; exact (hint_Z₂ y).const_mul _
    have hint_eq1 : ∫ x, Real.exp (f₁ x + g₀' y - ‖y - x‖ ^ 2 / 2) ∂P' = 1 := by
      have hof := ofReal_integral_eq_lintegral_ofReal hint_y
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      rw [hlint, ← ENNReal.ofReal_one] at hof
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
        zero_le_one).1 hof
    have hfac : Real.exp (g₀' y) * Z₂ y = 1 := by
      have heq_y : (fun x ↦ Real.exp (f₁ x + g₀' y - ‖y - x‖ ^ 2 / 2)) =
          fun x ↦ Real.exp (g₀' y) * Real.exp (f₁ x - ‖y - x‖ ^ 2 / 2) := by
        ext x; rw [← Real.exp_add]; congr 1; ring
      rw [heq_y, integral_const_mul] at hint_eq1
      exact hint_eq1
    have hZ₂_eq : Z₂ y = Real.exp (-g₀' y) := by
      rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_right hfac
    dsimp only [g₁]; rw [hZ₂_eq, Real.log_exp, neg_neg]
  have hf₁_int : Integrable f₁ P' := by
    let K₁ := |C_f₁| + A_f₁ + M_f₁ ^ 2 + 1
    let K₂ := B_f₁ + 1
    refine (((integrable_const K₁).add ((hP'.integrable_norm_pow 2).const_mul K₂))).mono'
      hf₁_smooth.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hf₁_up x; have h2 := hf₁_low x
    have hlin : M_f₁ * ‖x‖ ≤ M_f₁ ^ 2 + ‖x‖ ^ 2 / 2 := by
      nlinarith [sq_nonneg (M_f₁ - ‖x‖ / 2)]
    dsimp only [Pi.add_apply, K₁, K₂]
    exact ⟨by nlinarith [le_abs_self C_f₁, neg_le_abs C_f₁, sq_nonneg ‖x‖],
      by nlinarith [le_abs_self C_f₁, sq_nonneg ‖x‖]⟩
  have hg₁_int : Integrable g₁ Q' := by
    let K₁ := |C_g₁| + A_g₁ + M_g₁ ^ 2 + 1
    let K₂ := B_g₁ + 1
    refine (((integrable_const K₁).add ((hQ'.integrable_norm_pow 2).const_mul K₂))).mono'
      hg₁_smooth.continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hg₁_up y; have h2 := hg₁_low y
    have hlin : M_g₁ * ‖y‖ ≤ M_g₁ ^ 2 + ‖y‖ ^ 2 / 2 := by
      nlinarith [sq_nonneg (M_g₁ - ‖y‖ / 2)]
    dsimp only [Pi.add_apply, K₁, K₂]
    exact ⟨by nlinarith [le_abs_self C_g₁, neg_le_abs C_g₁, sq_nonneg ‖y‖],
      by nlinarith [le_abs_self C_g₁, sq_nonneg ‖y‖]⟩
  have hpair_fg₁ : IsSchroedingerPotentialPair 1 P' Q' f₁ g₁ := by
    refine ⟨hf₁_smooth.continuous.measurable, hg₁_smooth.continuous.measurable, hf₁_int, hg₁_int,
      fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [NNReal.coe_one, div_one]
      have hcongr_x : (fun y ↦ Real.exp (f₁ x + g₁ y - ‖x - y‖ ^ 2 / 2)) =ᵐ[Q']
          fun y ↦ Real.exp (f₁ x + g₀' y - ‖x - y‖ ^ 2 / 2) :=
        hg₁_ae.mono fun y hy ↦ by dsimp only; rw [hy]
      exact ⟨(integrable_congr hcongr_x.symm).1 (hmarg_f₁ x).1,
        (integral_congr_ae hcongr_x).trans (hmarg_f₁ x).2⟩
    · simp only [NNReal.coe_one, div_one]
      have heq_y : (fun x ↦ Real.exp (f₁ x + g₁ y - ‖x - y‖ ^ 2 / 2)) =
          fun x ↦ Real.exp (g₁ y + f₁ x - ‖y - x‖ ^ 2 / 2) := by
        ext x; rw [norm_sub_rev]; congr 1; ring
      rw [heq_y]; exact hmarg_g₁ y
  let a : ℝ := (∫ y, g₁ y ∂Q' - ∫ x, f₁ x ∂P') / 2
  let f : E → ℝ := fun x ↦ f₁ x + a
  let g : E → ℝ := fun y ↦ g₁ y - a
  have hsum_fg₁ := (hpair_fg₁.entropicTransportCost_toReal_eq one_ne_zero).2
  have hpair_fg : IsSchroedingerPotentialPair 1 P' Q' f g := by
    refine ⟨(hf₁_smooth.add contDiff_const).continuous.measurable,
      (hg₁_smooth.sub contDiff_const).continuous.measurable,
      hf₁_int.add (integrable_const a), hg₁_int.sub (integrable_const a),
      fun x ↦ ?_, fun y ↦ ?_⟩
    · have heq : (fun y ↦ Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0))) =
          fun y ↦ Real.exp ((f₁ x + g₁ y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0)) := by
        ext y; dsimp only [f, g]; congr 2; ring
      rw [heq]; exact hpair_fg₁.2.2.2.2.1 x
    · have heq : (fun x ↦ Real.exp ((f x + g y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0))) =
          fun x ↦ Real.exp ((f₁ x + g₁ y - ‖x - y‖ ^ 2 / 2) / (1 : ℝ≥0)) := by
        ext x; dsimp only [f, g]; congr 2; ring
      rw [heq]; exact hpair_fg₁.2.2.2.2.2 y
  refine ⟨f, g, hf₁_smooth.add contDiff_const, hg₁_smooth.sub contDiff_const, hpair_fg, ?_, ?_⟩
  · rw [show (∫ x, f x ∂P') = (∫ x, f₁ x ∂P') + a by
      dsimp only [f]; rw [integral_add hf₁_int (integrable_const a), integral_const]; simp; rfl]
    dsimp only [a]; linarith [hsum_fg₁]
  · rw [show (∫ y, g y ∂Q') = (∫ y, g₁ y ∂Q') - a by
      dsimp only [g]; rw [integral_sub hg₁_int (integrable_const a), integral_const]; simp; rfl]
    dsimp only [a]; linarith [hsum_fg₁]
/-- **Everywhere uniqueness of normalized Schrödinger potential pairs** on `ℝ^d` at positive
temperature `ε ≠ 0`. -/
theorem eq_of_isNormalizedSchroedingerPair {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsNormalizedSchroedingerPair ε P Q f₁ g₁)
    (h₂ : IsNormalizedSchroedingerPair ε P Q f₂ g₂) :
    f₁ = f₂ ∧ g₁ = g₂ := by
  let c := quadraticTransportCost (d := d)
  have hc_m : Measurable c := measurable_quadraticTransportCost
  let π₁ := (P.prod Q).withDensity fun z ↦
    ENNReal.ofReal (TauCeti.entropicGibbsFactor c ε f₁ g₁ z)
  let π₂ := (P.prod Q).withDensity fun z ↦
    ENNReal.ofReal (TauCeti.entropicGibbsFactor c ε f₂ g₂ z)
  have hπ₁ := h₁.1.isCoupling_withDensity
  have hπ₂ := h₂.1.isCoupling_withDensity
  have hexp_c := integrable_exp_neg_div (μ := P.prod Q) hc_m ε
  let R := (P.prod Q).tilted fun z ↦ -((c z).toReal / ε)
  have : IsProbabilityMeasure R := isProbabilityMeasure_tilted hexp_c
  have hOT_fin := (h₁.1.entropicTransportCost_toReal_eq hε).1
  have hπ₁_c : π₁ = (P.prod Q).withDensity fun z ↦
      ENNReal.ofReal (Real.exp ((f₁ z.1 + g₁ z.2 - (c z).toReal) / ε)) := by
    dsimp only [π₁]; congr 1; funext z
    rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z)]
  have hπ₂_c : π₂ = (P.prod Q).withDensity fun z ↦
      ENNReal.ofReal (Real.exp ((f₂ z.1 + g₂ z.2 - (c z).toReal) / ε)) := by
    dsimp only [π₂]; congr 1; funext z
    rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z)]
  have hopt₁ := hπ₁.lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
    hc_m.aemeasurable (ae_of_all _ quadraticTransportCost_ne_top) hε hπ₁_c
    h₁.1.2.2.1 h₁.1.2.2.2.1
  have hopt₂ := hπ₂.lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
    hc_m.aemeasurable (ae_of_all _ quadraticTransportCost_ne_top) hε hπ₂_c
    h₂.1.2.2.1 h₂.1.2.2.2.1
  have hkl₁ := (TauCeti.lintegral_add_mul_klDiv_eq_entropicTransportCost_iff hπ₁
    hc_m.aemeasurable (ae_of_all _ quadraticTransportCost_ne_top) hε).1 hopt₁
  have hkl₂ := (TauCeti.lintegral_add_mul_klDiv_eq_entropicTransportCost_iff hπ₂
    hc_m.aemeasurable (ae_of_all _ quadraticTransportCost_ne_top) hε).1 hopt₂
  have hS_fin : TauCeti.schroedingerValue R P Q ≠ ∞ := by
    have heq := TauCeti.entropicTransportCost_eq_mul_schroedingerValue_add (μ := P) (ν := Q)
      hc_m.aemeasurable (ae_of_all _ quadraticTransportCost_ne_top) hε
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hε), top_add] at heq
    exact hOT_fin heq
  have hπ_eq : π₁ = π₂ := hπ₁.eq_of_klDiv_eq_schroedingerValue hπ₂ hkl₁ hkl₂ hS_fin
  have hfin₁ : ∫⁻ z, c z ∂π₁ + ε * klDiv π₁ (P.prod Q) ≠ ∞ := hopt₁ ▸ hOT_fin
  have hd₁ : TauCeti.entropicDualValue c ε P Q f₁ g₁ =
      (∫⁻ z, c z ∂π₁ + ε * klDiv π₁ (P.prod Q)).toReal :=
    (hπ₁.entropicDualValue_eq_toReal_lintegral_add_mul_klDiv_iff hc_m.aemeasurable hε
      h₁.1.2.2.1 h₁.1.2.2.2.1 h₁.1.integrable_gibbsFactor hfin₁).2 rfl
  have hd₂ : TauCeti.entropicDualValue c ε P Q f₂ g₂ =
      (∫⁻ z, c z ∂π₁ + ε * klDiv π₁ (P.prod Q)).toReal :=
    (hπ₁.entropicDualValue_eq_toReal_lintegral_add_mul_klDiv_iff hc_m.aemeasurable hε
      h₂.1.2.2.1 h₂.1.2.2.2.1 h₂.1.integrable_gibbsFactor hfin₁).2 hπ_eq
  obtain ⟨a, hf_ae, hg_ae⟩ :=
    hπ₁.exists_ae_eq_add_const_of_entropicDualValue_eq (IsProbabilityMeasure.ne_zero P)
      hc_m.aemeasurable (ae_of_all _ quadraticTransportCost_ne_top) hε hfin₁
      h₁.1.2.2.1 h₁.1.2.2.2.1 h₁.1.integrable_gibbsFactor hd₁
      h₂.1.2.2.1 h₂.1.2.2.2.1 h₂.1.integrable_gibbsFactor hd₂
  have ha0 : a = 0 := by
    have hi := integral_congr_ae hf_ae
    rw [integral_add h₂.1.2.2.1 (integrable_const a), integral_const] at hi
    simp only [probReal_univ, one_smul] at hi
    linarith [h₁.2.1, h₂.2.1]
  subst ha0
  have hf_ae0 : f₁ =ᵐ[P] f₂ := hf_ae.mono fun x hx ↦ by simpa using hx
  have hg_ae0 : g₁ =ᵐ[Q] g₂ := hg_ae.mono fun y hy ↦ by simpa using hy
  have hε_ne : (ε : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hε
  refine ⟨funext fun x ↦ ?_, funext fun y ↦ ?_⟩
  · have hcongr : (fun y ↦ Real.exp ((f₁ x + g₁ y - ‖x - y‖ ^ 2 / 2) / ε)) =ᵐ[Q]
        fun y ↦ Real.exp ((f₁ x - f₂ x) / ε) *
          Real.exp ((f₂ x + g₂ y - ‖x - y‖ ^ 2 / 2) / ε) :=
      hg_ae0.mono fun y hy ↦ by dsimp only; rw [hy, ← Real.exp_add]; congr 1; ring
    have hi1 := (h₁.1.2.2.2.2.1 x).2
    rw [integral_congr_ae hcongr, integral_const_mul, (h₂.1.2.2.2.2.1 x).2, mul_one] at hi1
    have harg0 := Real.exp_injective (hi1.trans Real.exp_zero.symm)
    have hnum0 := (div_eq_zero_iff.1 harg0).resolve_right hε_ne
    linarith
  · have hcongr : (fun x ↦ Real.exp ((f₁ x + g₁ y - ‖x - y‖ ^ 2 / 2) / ε)) =ᵐ[P]
        fun x ↦ Real.exp ((g₁ y - g₂ y) / ε) *
          Real.exp ((f₂ x + g₂ y - ‖x - y‖ ^ 2 / 2) / ε) :=
      hf_ae0.mono fun x hx ↦ by dsimp only; rw [hx, ← Real.exp_add]; congr 1; ring
    have hi1 := (h₁.1.2.2.2.2.2 y).2
    rw [integral_congr_ae hcongr, integral_const_mul, (h₂.1.2.2.2.2.2 y).2, mul_one] at hi1
    have harg0 := Real.exp_injective (hi1.trans Real.exp_zero.symm)
    have hnum0 := (div_eq_zero_iff.1 harg0).resolve_right hε_ne
    linarith
/-! ### 4. Compact-Support Nonnegativity and Strict Definiteness of Sinkhorn Divergence -/
private def stdEuclideanGaussian (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (WithLp.toLp 2)
private instance instIsProbabilityMeasureStdEuclideanGaussian (d : ℕ) :
    IsProbabilityMeasure (stdEuclideanGaussian d) :=
  (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable).2 inferInstance
private lemma charFun_stdEuclideanGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    charFun (stdEuclideanGaussian d) u = Complex.exp (-(‖u‖ ^ 2 / 2 : ℝ)) := by
  rw [stdEuclideanGaussian, charFun_pi]
  simp_rw [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    NNReal.coe_one, Complex.ofReal_one, one_mul, ← Complex.exp_sum]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_pow, Finset.sum_div, Complex.ofReal_ofNat]
  rw [← Finset.sum_neg_distrib]
private lemma gaussian_kernel_eq_charFun_integral {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) =
      ∫ t, (Complex.exp (⟪x, (Real.sqrt (ε : ℝ))⁻¹ • t⟫ * Complex.I) *
        conj (Complex.exp (⟪y, (Real.sqrt (ε : ℝ))⁻¹ • t⟫ * Complex.I))).re
          ∂stdEuclideanGaussian d := by
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  let s : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  have hnorm_s : ‖s • (x - y)‖ ^ 2 / 2 = ‖x - y‖ ^ 2 / (2 * (ε : ℝ)) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt hε_pos.le]
    ring
  have hcf := congr_arg Complex.re (charFun_stdEuclideanGaussian (s • (x - y)))
  rw [← Complex.ofReal_neg, Complex.exp_ofReal_re, hnorm_s, ← neg_div] at hcf
  rw [← hcf, charFun_apply]
  have hint_c : Integrable
      (fun t : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (⟪t, s • (x - y)⟫ * Complex.I))
      (stdEuclideanGaussian d) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun t ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  rw [← RCLike.re_eq_complex_re, ← integral_re hint_c]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [RCLike.re_eq_complex_re, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add]
  congr 2
  have hin : ⟪t, s • (x - y)⟫ = ⟪x, s • t⟫ - ⟪y, s • t⟫ := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm t x, real_inner_comm t y]
    ring
  rw [hin]; push_cast; ring
private lemma double_integral_gaussian_kernel_eq_charFun {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (∫ y, ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) ∂μ₁ ∂μ₂) =
      ∫ t, (charFun μ₁ ((Real.sqrt (ε : ℝ))⁻¹ • t) *
        conj (charFun μ₂ ((Real.sqrt (ε : ℝ))⁻¹ • t))).re ∂stdEuclideanGaussian d := by
  let E := EuclideanSpace ℝ (Fin d)
  let s : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  let γ := stdEuclideanGaussian d
  let φ : E → E → ℂ := fun x t ↦ Complex.exp (⟪x, s • t⟫ * Complex.I)
  have hφ_norm : ∀ x t, ‖φ x t‖ ≤ 1 := fun x t ↦ by
    dsimp only [φ]; rw [Complex.norm_exp_ofReal_mul_I]
  simp_rw [gaussian_kernel_eq_charFun_integral hε]
  let G : (E × E) × E → ℝ := fun w ↦ (φ w.1.1 w.2 * conj (φ w.1.2 w.2)).re
  have hG_int : Integrable G ((μ₁.prod μ₂).prod γ) :=
    (integrable_const (1 : ℝ)).mono' (by unfold G φ; fun_prop) (ae_of_all _ fun w ↦ by
      dsimp only [G]
      calc ‖(φ w.1.1 w.2 * conj (φ w.1.2 w.2)).re‖
        _ ≤ ‖φ w.1.1 w.2 * conj (φ w.1.2 w.2)‖ := Complex.abs_re_le_norm _
        _ = ‖φ w.1.1 w.2‖ * ‖φ w.1.2 w.2‖ := by rw [norm_mul, RCLike.norm_conj]
        _ ≤ 1 * 1 := mul_le_mul (hφ_norm _ _) (hφ_norm _ _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1)
  have hlhs : (∫ y, ∫ x, (∫ t, G ((x, y), t) ∂γ) ∂μ₁ ∂μ₂) =
      ∫ z, (∫ t, G (z, t) ∂γ) ∂(μ₁.prod μ₂) := by
    have h_inner_int : Integrable (fun z : E × E ↦ ∫ t, G (z, t) ∂γ) (μ₁.prod μ₂) :=
      hG_int.integral_prod_left
    exact (integral_prod_symm _ h_inner_int).symm
  rw [hlhs, ← integral_prod _ hG_int, integral_prod_symm _ hG_int]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  let H : E × E → ℂ := fun z ↦ φ z.1 t * conj (φ z.2 t)
  have hH_int : Integrable H (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).mono' (by unfold H φ; fun_prop) (ae_of_all _ fun z ↦ by
      dsimp only [H]; rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_mul (hφ_norm _ _) (hφ_norm _ _) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
  have hre : (∫ z, G (z, t) ∂μ₁.prod μ₂) = (∫ z, H z ∂μ₁.prod μ₂).re := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hH_int]; rfl
  rw [hre]
  dsimp only [H]
  rw [integral_prod_mul (f := fun x ↦ φ x t) (g := fun y ↦ conj (φ y t))]
  congr 2
  rw [charFun_apply, ← integral_conj]
private lemma continuous_charFun_euclidean {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    Continuous (charFun μ) := by
  unfold charFun
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun _ ↦ by fun_prop)
    (fun _ ↦ ae_of_all _ fun _ ↦ le_of_eq (Complex.norm_exp_ofReal_mul_I _))
    (integrable_const 1)
    (ae_of_all _ fun _ ↦ by fun_prop)
private lemma isOpenPosMeasure_stdEuclideanGaussian (d : ℕ) :
    (stdEuclideanGaussian d).IsOpenPosMeasure := by
  refine ⟨fun U hU hUne ↦ ?_⟩
  rcases hUne with ⟨t₀, ht₀⟩
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hU t₀ ht₀
  let δ : ℝ := r / ((d : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let box : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Metric.ball (t₀ i) δ
  have hbox_sub : box ⊆ WithLp.toLp 2 ⁻¹' U := fun v hv ↦ by
    refine hball ?_
    rw [Metric.mem_ball, PiLp.dist_eq_of_L2]
    have hsum : ∑ i : Fin d, dist ((WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) i) (t₀ i) ^ 2 ≤
        (d : ℝ) * δ ^ 2 := by
      calc ∑ i : Fin d, dist (v i) (t₀ i) ^ 2
        _ ≤ ∑ _ : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi : dist (v i) (t₀ i) < δ := Metric.mem_ball.1 (hv i (mem_univ i))
            exact pow_le_pow_left₀ dist_nonneg hi.le 2
        _ = (d : ℝ) * δ ^ 2 := by simp
    have hd_lt : (d : ℝ) * δ ^ 2 < r ^ 2 := by
      have h1 : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
      have h2 : δ ^ 2 = r ^ 2 / ((d : ℝ) + 1) ^ 2 := by dsimp only [δ]; rw [div_pow]
      rw [h2, mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith [mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hr_pos)]
    exact (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (hsum.trans_lt hd_lt)).trans_eq (Real.sqrt_sq hr_pos.le)
  have hbox_pos : Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) box ≠ 0 := by
    rw [Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
    intro h0
    have hvol0 : volume (Metric.ball (t₀ i) δ) = 0 :=
      gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    exact (Metric.isOpen_ball.measure_ne_zero volume ⟨t₀ i, Metric.mem_ball_self hδ_pos⟩) hvol0
  intro hU0
  rw [stdEuclideanGaussian, ← MeasurableEquiv.coe_toLp,
    Measure.map_apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable hU.measurableSet] at hU0
  exact hbox_pos (measure_mono_null hbox_sub hU0)
private lemma exists_compact_sinkhorn_fourier_lower_bound {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPK : P Kᶜ = 0) (hQK : Q Kᶜ = 0) :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
      (_ : IsFiniteMeasure μ) (_ : IsFiniteMeasure ν),
      P = μ.withDensity (fun x ↦
        ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * ε))) ∂μ) ∧
      Q = ν.withDensity (fun x ↦
        ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * ε))) ∂ν) ∧
      ((ε : ℝ) / 2) * ∫ t,
          ‖charFun μ ((Real.sqrt (ε : ℝ))⁻¹ • t) -
            charFun ν ((Real.sqrt (ε : ℝ))⁻¹ • t)‖ ^ 2 ∂stdEuclideanGaussian d ≤
        TauCeti.sinkhornDivergence quadraticTransportCost ε P Q := by
  let E := EuclideanSpace ℝ (Fin d)
  have hK_m : MeasurableSet K := hK.isClosed.measurableSet
  let ι : K → E := Subtype.val
  have hι_emb : MeasurableEmbedding ι := MeasurableEmbedding.subtypeVal hK_m
  let P_K : Measure K := P.comap ι
  let Q_K : Measure K := Q.comap ι
  have hP_map : P_K.map ι = P := by
    rw [hι_emb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hPK)
  have hQ_map : Q_K.map ι = Q := by
    rw [hι_emb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hQK)
  have : IsProbabilityMeasure P_K := ⟨by
    have hm := congr_arg (· univ) hP_map
    rwa [Measure.map_apply hι_emb.measurable MeasurableSet.univ, preimage_univ,
      measure_univ (μ := P)] at hm⟩
  have : IsProbabilityMeasure Q_K := ⟨by
    have hm := congr_arg (· univ) hQ_map
    rwa [Measure.map_apply hι_emb.measurable MeasurableSet.univ, preimage_univ,
      measure_univ (μ := Q)] at hm⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let c_K : K × K → ℝ≥0∞ := fun p ↦ quadraticTransportCost (p.1.val, p.2.val)
  have hc_K_m : Measurable c_K :=
    measurable_quadraticTransportCost.comp (hι_emb.measurable.prodMap hι_emb.measurable)
  have hc_K_symm : c_K ∘ Prod.swap = c_K := by
    funext p; exact quadraticTransportCost_swap (p.1.val, p.2.val)
  obtain ⟨M_K, hM_K⟩ := hK.bddAbove_image continuous_norm.continuousOn
  let B : ℝ≥0 := ⟨2 * max 0 M_K ^ 2, by positivity⟩
  have hc_K_B : ∀ p : K × K, c_K p ≤ B := fun p ↦ by
    dsimp only [c_K, quadraticTransportCost]
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖p.1.val‖ ≤ max 0 M_K := (hM_K ⟨p.1.val, p.1.property, rfl⟩).trans (le_max_right _ _)
    have h2 : ‖p.2.val‖ ≤ max 0 M_K := (hM_K ⟨p.2.val, p.2.property, rfl⟩).trans (le_max_right _ _)
    have htri : ‖p.1.val - p.2.val‖ ≤ 2 * max 0 M_K := by linarith [norm_sub_le p.1.val p.2.val]
    have hsq : ‖p.1.val - p.2.val‖ ^ 2 ≤ (2 * max 0 M_K) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hB_eq : (B : ℝ) = (2 * max 0 M_K) ^ 2 / 2 := by change 2 * max 0 M_K ^ 2 = _; ring
    linarith
  have hsd_eq : TauCeti.sinkhornDivergence quadraticTransportCost ε P Q =
      TauCeti.sinkhornDivergence c_K ε P_K Q_K := by
    rw [← hP_map, ← hQ_map]
    exact sinkhornDivergence_map_eq measurable_quadraticTransportCost hε hι_emb.measurable
  obtain ⟨p, Cp, hp_m, hpC, hπ_p, -, hval_p⟩ :=
    TauCeti.exists_isCoupling_entropicGibbsFactor_self (μ := P_K) hc_K_m hc_K_B hc_K_symm hε
  obtain ⟨q, Cq, hq_m, hqC, hπ_q, -, hval_q⟩ :=
    TauCeti.exists_isCoupling_entropicGibbsFactor_self (μ := Q_K) hc_K_m hc_K_B hc_K_symm hε
  let tiltK (M : Measure K) (u : K → ℝ) : Measure K :=
    M.withDensity fun x ↦ ENNReal.ofReal (Real.exp (u x / ε))
  have htilt_fin : ∀ (M : Measure K) [IsProbabilityMeasure M] (u : K → ℝ) (Cu : ℝ),
      Measurable u → (∀ x, |u x| ≤ Cu) → IsFiniteMeasure (tiltK M u) :=
    fun M _ u Cu hu huC ↦ isFiniteMeasure_withDensity_ofReal <|
      Integrable.hasFiniteIntegral <| .of_bound (hu.div_const _).exp.aestronglyMeasurable
        (Real.exp (Cu / ε)) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.2
            (div_le_div_of_nonneg_right (le_of_abs_le (huC x)) ε.coe_nonneg))
  have hfin_tp : IsFiniteMeasure (tiltK P_K p) := htilt_fin P_K p Cp hp_m hpC
  have hfin_tq : IsFiniteMeasure (tiltK Q_K q) := htilt_fin Q_K q Cq hq_m hqC
  let μ : Measure E := (tiltK P_K p).map ι
  let ν : Measure E := (tiltK Q_K q).map ι
  have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hgibbs_integral : ∀ (M₁ M₂ : Measure K) [IsProbabilityMeasure M₁]
      [IsProbabilityMeasure M₂] (u₁ u₂ : K → ℝ) (C₁ C₂ : ℝ)
      (hu₁ : Measurable u₁) (hu₂ : Measurable u₂)
      (hC₁ : ∀ x, |u₁ x| ≤ C₁) (hC₂ : ∀ y, |u₂ y| ≤ C₂),
      ∫ z, TauCeti.entropicGibbsFactor c_K ε u₁ u₂ z ∂M₁.prod M₂ =
        ∫ y, ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) ∂((tiltK M₁ u₁).map ι)
          ∂((tiltK M₂ u₂).map ι) := by
    intro M₁ M₂ _ _ u₁ u₂ C₁ C₂ hu₁ hu₂ hC₁ hC₂
    have := htilt_fin M₁ u₁ C₁ hu₁ hC₁
    have := htilt_fin M₂ u₂ C₂ hu₂ hC₂
    have hexp := TauCeti.integrable_entropicGibbsFactor_of_le (μ := M₁) (ν := M₂) (ε := ε)
      hc_K_m hu₁ hu₂ (fun x ↦ le_of_abs_le (hC₁ x)) (fun y ↦ le_of_abs_le (hC₂ y))
    have hcont_in : Continuous (fun y : E ↦
        ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) ∂(tiltK M₁ u₁).map ι) :=
      continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) (fun _ ↦ by fun_prop)
        (fun _ ↦ ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.2
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))
        (integrable_const 1) (ae_of_all _ fun _ ↦ by fun_prop)
    rw [integral_prod_symm _ hexp,
      integral_map hι_emb.measurable.aemeasurable hcont_in.aestronglyMeasurable]
    dsimp only [tiltK]
    rw [integral_withDensity_eq_integral_toReal_smul
        ((hu₂.div_const _).exp.ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [smul_eq_mul]
    rw [integral_map hι_emb.measurable.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul
        ((hu₁.div_const _).exp.ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [smul_eq_mul]
    have hcf_ne : c_K (x, y) ≠ ∞ := quadraticTransportCost_ne_top (x.val, y.val)
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal (Real.exp_nonneg _),
      TauCeti.entropicGibbsFactor_of_ne_top hcf_ne]
    dsimp only [c_K, ι]
    rw [quadraticTransportCost_toReal, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hexp_pp := TauCeti.integrable_entropicGibbsFactor_of_le (μ := P_K) (ν := P_K) (ε := ε)
    hc_K_m hp_m hp_m (fun x ↦ le_of_abs_le (hpC x)) (fun y ↦ le_of_abs_le (hpC y))
  have hexp_qq := TauCeti.integrable_entropicGibbsFactor_of_le (μ := Q_K) (ν := Q_K) (ε := ε)
    hc_K_m hq_m hq_m (fun x ↦ le_of_abs_le (hqC x)) (fun y ↦ le_of_abs_le (hqC y))
  have hexp_pq := TauCeti.integrable_entropicGibbsFactor_of_le (μ := P_K) (ν := Q_K) (ε := ε)
    hc_K_m hp_m hq_m (fun x ↦ le_of_abs_le (hpC x)) (fun y ↦ le_of_abs_le (hqC y))
  have hE_μ : ∫ y, ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) ∂μ ∂μ = 1 := by
    rw [← hgibbs_integral P_K P_K p p Cp Cp hp_m hp_m hpC hpC]
    exact hπ_p.integral_entropicGibbsFactor_eq_one rfl hexp_pp
  have hE_ν : ∫ y, ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) ∂ν ∂ν = 1 := by
    rw [← hgibbs_integral Q_K Q_K q q Cq Cq hq_m hq_m hqC hqC]
    exact hπ_q.integral_entropicGibbsFactor_eq_one rfl hexp_qq
  have hdual_le : (ε : ℝ) * (1 - ∫ y, ∫ x, Real.exp (-‖x - y‖ ^ 2 / (2 * ε)) ∂μ ∂ν) ≤
      TauCeti.sinkhornDivergence c_K ε P_K Q_K := by
    have hd := TauCeti.entropicDualValue_le_toReal_entropicTransportCost
      (TauCeti.entropicTransportCost_ne_top_of_ae_le (ae_of_all _ hc_K_B) ε) hc_K_m.aemeasurable hε
      (.of_bound hp_m.aestronglyMeasurable Cp (ae_of_all _ hpC))
      (.of_bound hq_m.aestronglyMeasurable Cq (ae_of_all _ hqC)) hexp_pq
    rw [TauCeti.entropicDualValue_def, TauCeti.kantorovichDualValue_def,
      integral_sub hexp_pq (integrable_const _),
      hgibbs_integral P_K Q_K p q Cp Cq hp_m hq_m hpC hqC] at hd
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hd
    rw [TauCeti.sinkhornDivergence_def, hval_p, hval_q]
    linarith
  have hrecover : ∀ (M : Measure K) [IsProbabilityMeasure M] (u : K → ℝ) (Cu : ℝ)
      (hu : Measurable u) (huC : ∀ x, |u x| ≤ Cu)
      (_ : TauCeti.IsCoupling ((M.prod M).withDensity fun z ↦
        ENNReal.ofReal (TauCeti.entropicGibbsFactor c_K ε u u z)) M M),
      let η := (tiltK M u).map ι
      M.map ι = η.withDensity (fun x ↦
        ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * ε))) ∂η) := by
    intro M _ u Cu hu huC hπ_u
    have := htilt_fin M u Cu hu huC
    let η := (tiltK M u).map ι
    have hK_meas : Measurable (fun z : E × E ↦
        ENNReal.ofReal (Real.exp (-‖z.1 - z.2‖ ^ 2 / (2 * ε)))) := by fun_prop
    have hH_meas : Measurable (fun x : E ↦
        ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * ε))) ∂η) :=
      hK_meas.lintegral_prod_right'
    ext s hs
    have hlhs_s : (M.map ι) s = ∫⁻ x in ι ⁻¹' s,
        (∫⁻ y, ENNReal.ofReal (TauCeti.entropicGibbsFactor c_K ε u u (x, y)) ∂M) ∂M := by
      rw [Measure.map_apply hι_emb.measurable hs,
        ← hπ_u.measure_prod_univ (hι_emb.measurable hs),
        withDensity_apply _ ((hι_emb.measurable hs).prod MeasurableSet.univ),
        setLIntegral_prod _ ((TauCeti.measurable_entropicGibbsFactor (ε := ε) hc_K_m hu hu)
          |>.ennreal_ofReal.aemeasurable)]
      simp_rw [Measure.restrict_univ]
    have hrhs_s : (η.withDensity fun x ↦
        ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * ε))) ∂η) s =
        ∫⁻ x in ι ⁻¹' s, ENNReal.ofReal (Real.exp (u x / ε)) *
          (∫⁻ y, ENNReal.ofReal (Real.exp (-‖ι x - y‖ ^ 2 / (2 * ε))) ∂η) ∂M := by
      rw [withDensity_apply _ hs, setLIntegral_map hs hH_meas hι_emb.measurable]
      dsimp only [tiltK]
      rw [restrict_withDensity (hι_emb.measurable hs)]
      exact lintegral_withDensity_eq_lintegral_mul _ ((hu.div_const _).exp.ennreal_ofReal)
        (hH_meas.comp hι_emb.measurable)
    rw [hlhs_s, hrhs_s]
    refine setLIntegral_congr_fun (hι_emb.measurable hs) fun x _ ↦ ?_
    dsimp only [η, tiltK]
    rw [lintegral_map (by fun_prop) hι_emb.measurable,
      lintegral_withDensity_eq_lintegral_mul _ ((hu.div_const _).exp.ennreal_ofReal) (by fun_prop),
      ← lintegral_const_mul _ (((hu.div_const _).exp.ennreal_ofReal).mul (by fun_prop))]
    refine lintegral_congr fun y ↦ ?_
    dsimp only [Pi.mul_apply]
    have hcf_ne : c_K (x, y) ≠ ∞ := quadraticTransportCost_ne_top (x.val, y.val)
    rw [TauCeti.entropicGibbsFactor_of_ne_top hcf_ne]
    dsimp only [c_K, ι]
    rw [quadraticTransportCost_toReal, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hP_rec : P = μ.withDensity (fun x ↦
      ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * ε))) ∂μ) := by
    rw [← hP_map]; exact hrecover P_K p Cp hp_m hpC hπ_p
  have hQ_rec : Q = ν.withDensity (fun x ↦
      ∫⁻ y, ENNReal.ofReal (Real.exp (-‖x - y‖ ^ 2 / (2 * ε))) ∂ν) := by
    rw [← hQ_map]; exact hrecover Q_K q Cq hq_m hqC hπ_q
  refine ⟨μ, ν, hμ_fin, hν_fin, hP_rec, hQ_rec, ?_⟩
  rw [hsd_eq]
  let s : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  let γ := stdEuclideanGaussian d
  have hcf_μ := continuous_charFun_euclidean μ
  have hcf_ν := continuous_charFun_euclidean ν
  have hint_μμ : Integrable (fun t : E ↦
      (charFun μ (s • t) * conj (charFun μ (s • t))).re) γ :=
    (integrable_const (μ.real univ * μ.real univ)).mono' (by fun_prop) (ae_of_all _ fun t ↦ by
      calc ‖(charFun μ (s • t) * conj (charFun μ (s • t))).re‖
        _ ≤ ‖charFun μ (s • t) * conj (charFun μ (s • t))‖ := Complex.abs_re_le_norm _
        _ = ‖charFun μ (s • t)‖ * ‖charFun μ (s • t)‖ := by rw [norm_mul, RCLike.norm_conj]
        _ ≤ μ.real univ * μ.real univ :=
            mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) measureReal_nonneg)
  have hint_νν : Integrable (fun t : E ↦
      (charFun ν (s • t) * conj (charFun ν (s • t))).re) γ :=
    (integrable_const (ν.real univ * ν.real univ)).mono' (by fun_prop) (ae_of_all _ fun t ↦ by
      calc ‖(charFun ν (s • t) * conj (charFun ν (s • t))).re‖
        _ ≤ ‖charFun ν (s • t) * conj (charFun ν (s • t))‖ := Complex.abs_re_le_norm _
        _ = ‖charFun ν (s • t)‖ * ‖charFun ν (s • t)‖ := by rw [norm_mul, RCLike.norm_conj]
        _ ≤ ν.real univ * ν.real univ :=
            mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) measureReal_nonneg)
  have hint_μν : Integrable (fun t : E ↦
      (charFun μ (s • t) * conj (charFun ν (s • t))).re) γ :=
    (integrable_const (μ.real univ * ν.real univ)).mono' (by fun_prop) (ae_of_all _ fun t ↦ by
      calc ‖(charFun μ (s • t) * conj (charFun ν (s • t))).re‖
        _ ≤ ‖charFun μ (s • t) * conj (charFun ν (s • t))‖ := Complex.abs_re_le_norm _
        _ = ‖charFun μ (s • t)‖ * ‖charFun ν (s • t)‖ := by rw [norm_mul, RCLike.norm_conj]
        _ ≤ μ.real univ * ν.real univ :=
            mul_le_mul (norm_charFun_le _) (norm_charFun_le _) (norm_nonneg _) measureReal_nonneg)
  have hnorm_id : ∀ z w : ℂ,
      ‖z - w‖ ^ 2 = (z * conj z).re + (w * conj w).re - 2 * (z * conj w).re := fun z w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.mul_conj, Complex.mul_conj,
      Complex.ofReal_re, Complex.ofReal_re]
  have hint_split : (∫ t : E, ‖charFun μ (s • t) - charFun ν (s • t)‖ ^ 2 ∂γ) =
      (∫ t : E, (charFun μ (s • t) * conj (charFun μ (s • t))).re ∂γ) +
      (∫ t : E, (charFun ν (s • t) * conj (charFun ν (s • t))).re ∂γ) -
      2 * (∫ t : E, (charFun μ (s • t) * conj (charFun ν (s • t))).re ∂γ) := by
    have hint_sum : Integrable (fun t : E ↦
        (charFun μ (s • t) * conj (charFun μ (s • t))).re +
        (charFun ν (s • t) * conj (charFun ν (s • t))).re) γ := hint_μμ.add hint_νν
    have hfn : (fun t : E ↦ ‖charFun μ (s • t) - charFun ν (s • t)‖ ^ 2) =
        fun t : E ↦ ((charFun μ (s • t) * conj (charFun μ (s • t))).re +
          (charFun ν (s • t) * conj (charFun ν (s • t))).re) -
          2 * (charFun μ (s • t) * conj (charFun ν (s • t))).re :=
      funext fun t ↦ hnorm_id _ _
    rw [hfn, integral_sub hint_sum (hint_μν.const_mul 2),
      integral_add hint_μμ hint_νν, integral_const_mul]
  change ((ε : ℝ) / 2) * (∫ t : E, ‖charFun μ (s • t) - charFun ν (s • t)‖ ^ 2 ∂γ) ≤ _
  rw [hint_split,
    ← double_integral_gaussian_kernel_eq_charFun hε μ μ,
    ← double_integral_gaussian_kernel_eq_charFun hε ν ν,
    ← double_integral_gaussian_kernel_eq_charFun hε μ ν,
    hE_μ, hE_ν]
  linarith
/-- **Nonnegativity of the quadratic Sinkhorn divergence** on compactly supported probability
measures (`ε ≠ 0`). -/
theorem sinkhornDivergence_quadratic_nonneg_of_compact {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPK : P Kᶜ = 0) (hQK : Q Kᶜ = 0) :
    0 ≤ TauCeti.sinkhornDivergence quadraticTransportCost ε P Q := by
  obtain ⟨μ, ν, _, _, -, -, hle⟩ :=
    exists_compact_sinkhorn_fourier_lower_bound hε hK hPK hQK
  exact (mul_nonneg (div_nonneg ε.coe_nonneg zero_le_two)
    (integral_nonneg fun _ ↦ sq_nonneg _)).trans hle
/-- **Strict definiteness of the quadratic Sinkhorn divergence** on compactly supported probability
measures (`ε ≠ 0`): `D_ε(P, Q) = 0 ↔ P = Q`. -/
theorem sinkhornDivergence_quadratic_eq_zero_iff_of_compact {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPK : P Kᶜ = 0) (hQK : Q Kᶜ = 0) :
    TauCeti.sinkhornDivergence quadraticTransportCost ε P Q = 0 ↔ P = Q := by
  refine ⟨fun h0 ↦ ?_, fun hPQ ↦ hPQ ▸ TauCeti.sinkhornDivergence_self _ _ _⟩
  obtain ⟨μ, ν, hμ_fin, hν_fin, hP_rec, hQ_rec, hle⟩ :=
    exists_compact_sinkhorn_fourier_lower_bound hε hK hPK hQK
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  have hε2_pos : 0 < (ε : ℝ) / 2 := half_pos hε_pos
  rw [h0] at hle
  let s : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  let γ := stdEuclideanGaussian d
  have : γ.IsOpenPosMeasure := isOpenPosMeasure_stdEuclideanGaussian d
  let g_fn : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t ↦ ‖charFun μ (s • t) - charFun ν (s • t)‖ ^ 2
  have hg_cont : Continuous g_fn := by
    dsimp only [g_fn]
    have hμ_c := continuous_charFun_euclidean μ
    have hν_c := continuous_charFun_euclidean ν
    exact (((hμ_c.comp (continuous_const_smul s)).sub
      (hν_c.comp (continuous_const_smul s))).norm).pow 2
  have hg_int : Integrable g_fn γ :=
    (integrable_const ((μ.real univ + ν.real univ) ^ 2)).mono' hg_cont.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        dsimp only [g_fn]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖charFun μ (s • t) - charFun ν (s • t)‖ ≤ μ.real univ + ν.real univ :=
          (norm_sub_le _ _).trans (add_le_add (norm_charFun_le _) (norm_charFun_le _))
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2)
  have hint_zero : ∫ t, g_fn t ∂γ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hε2_pos) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_zero : g_fn =ᵐ[γ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hg_int).1 hint_zero
  have hfn_zero : ∀ t, g_fn t = 0 := fun t ↦
    congr_fun ((Continuous.ae_eq_iff_eq γ hg_cont continuous_const).1 hae_zero) t
  have hcf_eq : charFun μ = charFun ν := by
    ext u
    have hu := hfn_zero ((Real.sqrt (ε : ℝ)) • u)
    dsimp only [g_fn, s] at hu
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 hε_pos), one_smul] at hu
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hu))
  have hμν_eq : μ = ν := Measure.ext_of_charFun hcf_eq
  rw [hP_rec, hQ_rec, hμν_eq]
/-- Non-vacuity witness on `ℝ¹`: distinct Dirac masses `δ_0` and `δ_{e_0}` are `1`-subgaussian and
satisfy `sinkhornDivergence quadraticTransportCost 1 δ_0 δ_{e_0} = 1 / 2 > 0`. -/
theorem exists_subgaussian_schroedinger_nontrivial_witness :
    ∃ (P Q : Measure (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      IsEuclideanSubgaussian 1 P ∧ IsEuclideanSubgaussian 1 Q ∧ P ≠ Q ∧
      TauCeti.sinkhornDivergence quadraticTransportCost 1 P Q = 1 / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
  let Q : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac e₀
  have hP_sub : IsEuclideanSubgaussian 1 P := isEuclideanSubgaussian_dirac_zero zero_lt_one
  have hQ_sub : IsEuclideanSubgaussian 1 Q := by
    rw [isEuclideanSubgaussian_iff_lintegral]
    refine ⟨zero_lt_one, ?_⟩
    rw [lintegral_dirac' _ (by fun_prop), he₀_norm]
    simp only [one_pow, Nat.cast_one, mul_one]
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hmul := mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_le_two (Real.exp_nonneg (1 / 2)))
      have hprod : Real.exp (-1 / 2 : ℝ) * (2 * Real.exp (1 / 2 : ℝ)) = 2 := by
        rw [← mul_left_comm, ← Real.exp_add]; norm_num
      linarith
    exact (ENNReal.ofReal_le_ofReal hexp_le).trans_eq (by norm_num)
  have hPQ_ne : P ≠ Q := by
    intro heq
    have h0 : P {0} = Q {0} := congr_arg (· {0}) heq
    have he₀_ne : e₀ ≠ 0 := by
      intro h; rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
    simp [P, Q, he₀_ne] at h0
  refine ⟨P, Q, inferInstance, inferInstance, hP_sub, hQ_sub, hPQ_ne, ?_⟩
  rw [sinkhornDivergence_dirac_dirac measurable_quadraticTransportCost,
    quadraticTransportCost_diag, quadraticTransportCost_diag, ENNReal.toReal_zero, zero_div,
    sub_zero, sub_zero, quadraticTransportCost_toReal, zero_sub, norm_neg, he₀_norm, one_pow]
end MeasureTheory
