module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Tilted

import PaperLib.Probability.LargeDeviations.GibbsConditioning
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Left-Inverse KL Invariance and the Gibbs Free-Energy Variational Principle

This module develops two foundational tools for Kullback–Leibler relative entropy:

1. **Invariance under left-invertible measurable maps and deterministic path maps**:
   `klDiv_map_of_leftInverse` upgrades the data-processing inequality `klDiv_map_le` to exact
   invariance `klDiv (μ.map f) (ν.map f) = klDiv μ ν` whenever `f : α → β` admits a measurable
   left inverse `g : β → α`, yielding invariance along graph/path embeddings
   (`klDiv_map_prodMk_id`, `klDiv_map_id_prodMk`) and left-invertible maps on independent product
   laws (`klDiv_prod_map_of_leftInverse`).
2. **Gibbs / Boltzmann free-energy variational principle**: for a reference probability measure `P`
   and a measurable cost `C : α → ℝ` with `x ↦ exp (-C x)` `P`-integrable, the free energy
   `gibbsFreeEnergy P Q C = ∫ x, C x ∂Q + (klDiv Q P).toReal` decomposes via the exponential tilt
   `P.tilted (fun x ↦ -C x)` (`klDiv_eq_klDiv_tilted_neg_add_ereal`,
   `gibbsFreeEnergy_eq_toReal_klDiv_tilted_neg_sub_log`,
   `gibbsFreeEnergy_add_log_integral_exp_neg`), attains its minimum `-log (∫ x, exp (-C x) ∂P)`
   at `P.tilted (fun x ↦ -C x)` (`neg_log_integral_exp_neg_le_gibbsFreeEnergy`,
   `gibbsFreeEnergy_tilted_neg`), and uniquely characterizes `P.tilted (fun x ↦ -C x)`
   (`eq_tilted_neg_of_gibbsFreeEnergy_le`), illustrated on a non-uniform `Bool` prior and
   non-constant cost (`exists_gibbsFreeEnergy_bool_witness`).

## Main declarations

* `InformationTheory.klDiv_map_of_leftInverse`, `InformationTheory.klDiv_map_prodMk_id`,
  `InformationTheory.klDiv_map_id_prodMk`, `InformationTheory.klDiv_prod_map_of_leftInverse`:
  exact invariance of `klDiv` under measurable maps admitting a measurable left inverse, graph
  embeddings, and product pushforwards.
* `InformationTheory.gibbsFreeEnergy`, `InformationTheory.gibbsFreeEnergy_def`,
  `InformationTheory.gibbsFreeEnergy_apply`: Gibbs free-energy functional
  `∫ x, C x ∂Q + (klDiv Q P).toReal`.
* `InformationTheory.klDiv_eq_klDiv_tilted_neg_add_ereal`,
  `InformationTheory.gibbsFreeEnergy_eq_toReal_klDiv_tilted_neg_sub_log`,
  `InformationTheory.gibbsFreeEnergy_add_log_integral_exp_neg`: extended-real and finite-entropy
  variational identities relating `gibbsFreeEnergy P Q C` to `klDiv Q (P.tilted (fun x ↦ -C x))`.
* `InformationTheory.neg_log_integral_exp_neg_le_gibbsFreeEnergy`,
  `InformationTheory.gibbsFreeEnergy_tilted_neg`,
  `InformationTheory.eq_tilted_neg_of_gibbsFreeEnergy_le`: log-partition free-energy lower bound,
  attainment at `P.tilted (fun x ↦ -C x)`, and uniqueness of the Gibbs minimizer.
* `InformationTheory.exists_gibbsFreeEnergy_bool_witness`: non-degenerate witness on `Bool`
  with non-uniform prior and non-constant cost.

## References

* Bo Yuan, Qinsheng Zhang, Yongxin Chen, *An optimal control approach to particle filtering on
  Lie groups*, arXiv:2212.02324 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### 1. Left-invertible measurable maps and deterministic path maps -/

section LeftInverseInvariance

/-- **KL divergence invariance under left-invertible measurable maps**: if `f : α → β` and
`g : β → α` are measurable with `Function.LeftInverse g f`, then
`klDiv (μ.map f) (ν.map f) = klDiv μ ν` for all finite measures `μ` and `ν`. -/
theorem klDiv_map_of_leftInverse {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → β} (hf : Measurable f) {g : β → α} (hg : Measurable g)
    (hinv : Function.LeftInverse g f) :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν hf) ?_
  have hback := klDiv_map_le (μ.map f) (ν.map f) hg
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, hinv.comp_eq_id, Measure.map_id,
    Measure.map_id] at hback

/-- **KL divergence invariance under deterministic left graph maps**: for any measurable
`φ : α → γ`, `klDiv (μ.map (fun x ↦ (φ x, x))) (ν.map (fun x ↦ (φ x, x))) = klDiv μ ν`. -/
theorem klDiv_map_prodMk_id {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {φ : α → γ} (hφ : Measurable φ) :
    klDiv (μ.map (fun x ↦ (φ x, x))) (ν.map (fun x ↦ (φ x, x))) = klDiv μ ν :=
  klDiv_map_of_leftInverse μ ν (hφ.prodMk measurable_id) measurable_snd fun _ ↦ rfl

/-- **KL divergence invariance under deterministic right graph maps**: for any measurable
`φ : α → γ`, `klDiv (μ.map (fun x ↦ (x, φ x))) (ν.map (fun x ↦ (x, φ x))) = klDiv μ ν`. -/
theorem klDiv_map_id_prodMk {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {φ : α → γ} (hφ : Measurable φ) :
    klDiv (μ.map (fun x ↦ (x, φ x))) (ν.map (fun x ↦ (x, φ x))) = klDiv μ ν :=
  klDiv_map_of_leftInverse μ ν (measurable_id.prodMk hφ) measurable_fst fun _ ↦ rfl

/-- **Tensorization of KL divergence under left-invertible product maps**: for probability measures
`π₀, ν₀` on `α₀` and `μ₁, μ₂` on `α₁`, and any measurable `F : α₀ × α₁ → β` admitting a
measurable left inverse `G : β → α₀ × α₁`,
`klDiv ((π₀.prod μ₁).map F) ((ν₀.prod μ₂).map F) = klDiv π₀ ν₀ + klDiv μ₁ μ₂`. -/
theorem klDiv_prod_map_of_leftInverse {α₀ α₁ β : Type*}
    [MeasurableSpace α₀] [MeasurableSpace α₁] [MeasurableSpace β]
    (π₀ ν₀ : Measure α₀) (μ₁ μ₂ : Measure α₁)
    [IsProbabilityMeasure π₀] [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {F : α₀ × α₁ → β} (hF : Measurable F) {G : β → α₀ × α₁} (hG : Measurable G)
    (hinv : Function.LeftInverse G F) :
    klDiv ((π₀.prod μ₁).map F) ((ν₀.prod μ₂).map F) = klDiv π₀ ν₀ + klDiv μ₁ μ₂ := by
  rw [klDiv_map_of_leftInverse (π₀.prod μ₁) (ν₀.prod μ₂) hF hG hinv, TauCeti.klDiv_prod_prod]

end LeftInverseInvariance

/-! ### 2. Gibbs / Boltzmann free-energy variational principle -/

section GibbsVariational

variable {α : Type*} [MeasurableSpace α]

/-- The **Gibbs free energy** (variational Helmholtz free energy) of a candidate measure `Q`
relative to a prior measure `P` and cost potential `C : α → ℝ`, defined as
`∫ x, C x ∂Q + (klDiv Q P).toReal`. -/
noncomputable def gibbsFreeEnergy (P Q : Measure α) (C : α → ℝ) : ℝ :=
  ∫ x, C x ∂Q + (klDiv Q P).toReal

/-- Definitional unfolding of `gibbsFreeEnergy`. -/
theorem gibbsFreeEnergy_def (P Q : Measure α) (C : α → ℝ) :
    gibbsFreeEnergy P Q C = ∫ x, C x ∂Q + (klDiv Q P).toReal := by rfl

/-- Evaluation simp lemma for `gibbsFreeEnergy`. -/
@[simp, grind =]
theorem gibbsFreeEnergy_apply (P Q : Measure α) (C : α → ℝ) :
    gibbsFreeEnergy P Q C = ∫ x, C x ∂Q + (klDiv Q P).toReal := by rfl

/-- **Extended-real Csiszár–Gibbs identity for negative-cost exponential tilts**: for probability
measures `P` and `Q` and a cost `C : α → ℝ` with `x ↦ exp (-C x)` `P`-integrable and `C`
`Q`-integrable,
`(klDiv Q P : EReal) = (klDiv Q (P.tilted (fun x ↦ -C x)) : EReal) +
  (((-∫ x, C x ∂Q - Real.log (∫ x, Real.exp (-C x) ∂P)) : ℝ) : EReal)`. -/
theorem klDiv_eq_klDiv_tilted_neg_add_ereal (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {C : α → ℝ}
    (hC : Integrable (fun x ↦ Real.exp (-C x)) P) (hCQ : Integrable C Q) :
    (klDiv Q P : EReal) = (klDiv Q (P.tilted (fun x ↦ -C x)) : EReal) +
      (((-∫ x, C x ∂Q - Real.log (∫ x, Real.exp (-C x) ∂P)) : ℝ) : EReal) := by
  have h := TauCeti.Probability.klDiv_eq_klDiv_tilted_add_ereal hC hCQ.neg
  rwa [integral_neg] at h

private lemma klDiv_tilted_neg_right_ne_top (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {C : α → ℝ}
    (hkl : klDiv Q P ≠ ⊤) (hC : Integrable (fun x ↦ Real.exp (-C x)) P)
    (hCQ : Integrable C Q) :
    klDiv Q (P.tilted (fun x ↦ -C x)) ≠ ⊤ := by
  have h := klDiv_eq_klDiv_tilted_neg_add_ereal P Q hC hCQ
  intro htop
  rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at h
  exact hkl (EReal.coe_ennreal_eq_top_iff.mp h)

/-- **Exact Gibbs free-energy identity**: when `klDiv Q P ≠ ⊤`, `x ↦ exp (-C x)` is
`P`-integrable, and `C` is `Q`-integrable,
`gibbsFreeEnergy P Q C = (klDiv Q (P.tilted (fun x ↦ -C x))).toReal -
  Real.log (∫ x, Real.exp (-C x) ∂P)`. -/
theorem gibbsFreeEnergy_eq_toReal_klDiv_tilted_neg_sub_log (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {C : α → ℝ}
    (hkl : klDiv Q P ≠ ⊤) (hC : Integrable (fun x ↦ Real.exp (-C x)) P)
    (hCQ : Integrable C Q) :
    gibbsFreeEnergy P Q C =
      (klDiv Q (P.tilted (fun x ↦ -C x))).toReal - Real.log (∫ x, Real.exp (-C x) ∂P) := by
  have hklt : klDiv Q (P.tilted (fun x ↦ -C x)) ≠ ⊤ :=
    klDiv_tilted_neg_right_ne_top P Q hkl hC hCQ
  have h := klDiv_eq_klDiv_tilted_neg_add_ereal P Q hC hCQ
  rw [← EReal.coe_ennreal_toReal hkl, ← EReal.coe_ennreal_toReal hklt, ← EReal.coe_add,
    EReal.coe_eq_coe_iff] at h
  rw [gibbsFreeEnergy_def, h]
  ring

/-- **Shifted nonnegative Gibbs free-energy identity**: when `klDiv Q P ≠ ⊤`, `x ↦ exp (-C x)`
is `P`-integrable, and `C` is `Q`-integrable,
`gibbsFreeEnergy P Q C + Real.log (∫ x, Real.exp (-C x) ∂P) =
  (klDiv Q (P.tilted (fun x ↦ -C x))).toReal`. -/
theorem gibbsFreeEnergy_add_log_integral_exp_neg (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {C : α → ℝ}
    (hkl : klDiv Q P ≠ ⊤) (hC : Integrable (fun x ↦ Real.exp (-C x)) P)
    (hCQ : Integrable C Q) :
    gibbsFreeEnergy P Q C + Real.log (∫ x, Real.exp (-C x) ∂P) =
      (klDiv Q (P.tilted (fun x ↦ -C x))).toReal := by
  rw [gibbsFreeEnergy_eq_toReal_klDiv_tilted_neg_sub_log P Q hkl hC hCQ, sub_add_cancel]

/-- **Gibbs / Donsker–Varadhan free-energy lower bound**: when `klDiv Q P ≠ ⊤`, `x ↦ exp (-C x)`
is `P`-integrable, and `C` is `Q`-integrable,
`-Real.log (∫ x, Real.exp (-C x) ∂P) ≤ gibbsFreeEnergy P Q C`. -/
theorem neg_log_integral_exp_neg_le_gibbsFreeEnergy (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {C : α → ℝ}
    (hkl : klDiv Q P ≠ ⊤) (hC : Integrable (fun x ↦ Real.exp (-C x)) P)
    (hCQ : Integrable C Q) :
    -Real.log (∫ x, Real.exp (-C x) ∂P) ≤ gibbsFreeEnergy P Q C := by
  rw [gibbsFreeEnergy_eq_toReal_klDiv_tilted_neg_sub_log P Q hkl hC hCQ]
  linarith [ENNReal.toReal_nonneg (a := klDiv Q (P.tilted (fun x ↦ -C x)))]

/-- **Attainment of the Gibbs variational minimum**: when `x ↦ exp (-C x)` is `P`-integrable
and `C` is integrable under the Gibbs measure `P.tilted (fun x ↦ -C x)`, the relative entropy
`klDiv (P.tilted (fun x ↦ -C x)) P` is finite and `gibbsFreeEnergy P (P.tilted (fun x ↦ -C x)) C`
equals `-Real.log (∫ x, Real.exp (-C x) ∂P)`. -/
theorem gibbsFreeEnergy_tilted_neg (P : Measure α) [IsProbabilityMeasure P] {C : α → ℝ}
    (hC : Integrable (fun x ↦ Real.exp (-C x)) P)
    (hCT : Integrable C (P.tilted (fun x ↦ -C x))) :
    klDiv (P.tilted (fun x ↦ -C x)) P ≠ ⊤ ∧
      gibbsFreeEnergy P (P.tilted (fun x ↦ -C x)) C =
        -Real.log (∫ x, Real.exp (-C x) ∂P) := by
  have : IsProbabilityMeasure (P.tilted (fun x ↦ -C x)) := isProbabilityMeasure_tilted hC
  have hkl : klDiv (P.tilted (fun x ↦ -C x)) P ≠ ⊤ :=
    TauCeti.Probability.klDiv_tilted_ne_top hC hCT.neg
  refine ⟨hkl, ?_⟩
  rw [gibbsFreeEnergy_eq_toReal_klDiv_tilted_neg_sub_log P (P.tilted (fun x ↦ -C x)) hkl hC hCT,
    klDiv_self, ENNReal.toReal_zero, zero_sub]

/-- **Uniqueness of the Gibbs / Boltzmann minimizer**: if `klDiv Q P ≠ ⊤`, `x ↦ exp (-C x)` is
`P`-integrable, `C` is `Q`-integrable, and
`gibbsFreeEnergy P Q C ≤ -Real.log (∫ x, Real.exp (-C x) ∂P)`, then
`Q = P.tilted (fun x ↦ -C x)`. -/
theorem eq_tilted_neg_of_gibbsFreeEnergy_le (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {C : α → ℝ}
    (hkl : klDiv Q P ≠ ⊤) (hC : Integrable (fun x ↦ Real.exp (-C x)) P)
    (hCQ : Integrable C Q)
    (hle : gibbsFreeEnergy P Q C ≤ -Real.log (∫ x, Real.exp (-C x) ∂P)) :
    Q = P.tilted (fun x ↦ -C x) := by
  have : IsProbabilityMeasure (P.tilted (fun x ↦ -C x)) := isProbabilityMeasure_tilted hC
  have hklt : klDiv Q (P.tilted (fun x ↦ -C x)) ≠ ⊤ :=
    klDiv_tilted_neg_right_ne_top P Q hkl hC hCQ
  have hid := gibbsFreeEnergy_eq_toReal_klDiv_tilted_neg_sub_log P Q hkl hC hCQ
  have htoReal : (klDiv Q (P.tilted (fun x ↦ -C x))).toReal = 0 :=
    le_antisymm (by linarith) ENNReal.toReal_nonneg
  have hzero : klDiv Q (P.tilted (fun x ↦ -C x)) = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right hklt
  exact klDiv_eq_zero_iff.mp hzero

end GibbsVariational

/-! ### 3. Domain-authentic non-vacuity witness on `Bool` -/

section Witness

/-- **Non-degenerate Gibbs variational witness on `Bool`**: taking the non-uniform prior
`P = (1 / 3) • dirac false + (2 / 3) • dirac true` and non-constant cost
`C b = if b then 1 else 0`, the Gibbs measure `P.tilted (fun b ↦ -C b)` differs from `P`,
attains `-Real.log (∫ b, Real.exp (-C b) ∂P)`, and strictly improves upon `P`. -/
theorem exists_gibbsFreeEnergy_bool_witness :
    ∃ (P : Measure Bool) (C : Bool → ℝ),
      IsProbabilityMeasure P ∧
      P.tilted (fun b ↦ -C b) ≠ P ∧
      gibbsFreeEnergy P (P.tilted (fun b ↦ -C b)) C =
        -Real.log (∫ b, Real.exp (-C b) ∂P) ∧
      -Real.log (∫ b, Real.exp (-C b) ∂P) < gibbsFreeEnergy P P C := by
  let P : Measure Bool :=
    (1 / 3 : ℝ≥0) • Measure.dirac false + (2 / 3 : ℝ≥0) • Measure.dirac true
  let C : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hPuniv : P Set.univ = 1 := by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ENNReal.smul_def,
      ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.coe_add]
    norm_num
  have hPprob : IsProbabilityMeasure P := ⟨hPuniv⟩
  have hPfalse : P {false} = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
    simp [P, Measure.dirac_apply' _ (measurableSet_singleton false)]
  have hZ : ∫ b, Real.exp (-C b) ∂P = (1 + 2 * Real.exp (-1)) / 3 := by
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    simp only [C, ↓reduceIte, Bool.false_eq_true, neg_zero, Real.exp_zero, NNReal.smul_def,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    ring
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hZ_pos : 0 < ∫ b, Real.exp (-C b) ∂P := by rw [hZ]; positivity
  have hZ_lt : ∫ b, Real.exp (-C b) ∂P < 1 := by rw [hZ]; linarith
  have hne : P.tilted (fun b ↦ -C b) ≠ P := by
    intro heq
    have hmass := congrArg (fun μ : Measure Bool ↦ μ {false}) heq
    rw [TauCeti.tilted_singleton, hPfalse, hZ] at hmass
    simp only [C, Bool.false_eq_true, ↓reduceIte, neg_zero, Real.exp_zero] at hmass
    have h13_ne0 : ((1 / 3 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
    have h13_netop : ((1 / 3 : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    conv_rhs at hmass => rw [← one_mul ((1 / 3 : ℝ≥0) : ℝ≥0∞)]
    have hofReal : ENNReal.ofReal (1 / ((1 + 2 * Real.exp (-1)) / 3)) = 1 :=
      (ENNReal.mul_left_inj h13_ne0 h13_netop).mp hmass
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one] at hofReal
    have hgt : 1 < 1 / ((1 + 2 * Real.exp (-1)) / 3) :=
      one_lt_one_div (by rw [← hZ]; exact hZ_pos) (by rw [← hZ]; exact hZ_lt)
    linarith
  have hC : Integrable (fun b ↦ Real.exp (-C b)) P := Integrable.of_finite
  have hCT : Integrable C (P.tilted (fun b ↦ -C b)) := Integrable.of_finite
  have hCP : Integrable C P := Integrable.of_finite
  have hklP : klDiv P P ≠ ⊤ := by simp
  refine ⟨P, C, hPprob, hne, (gibbsFreeEnergy_tilted_neg P hC hCT).2, ?_⟩
  refine lt_of_le_of_ne (neg_log_integral_exp_neg_le_gibbsFreeEnergy P P hklP hC hCP) ?_
  intro heq
  exact hne.symm (eq_tilted_neg_of_gibbsFreeEnergy_le P P hklP hC hCP heq.symm.le)

end Witness

end InformationTheory
