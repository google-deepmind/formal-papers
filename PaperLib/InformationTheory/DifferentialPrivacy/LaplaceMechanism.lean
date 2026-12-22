module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Measure-Theoretic Laplace Mechanism and Randomized Composition

This module develops mixture and product composition for measure-theoretic differential privacy,
vector and Euclidean Laplace noise distributions, exact second-moment and expected squared
$\ell_2$-norm formulas, and pure differential privacy guarantees for the scalar and vector Laplace
mechanisms:

1. **Randomized mixture and product composition**: preservation of
   `IsApproxIndistinguishable` and `IsDifferentiallyPrivate` under probability mixtures
   (`Measure.bind`), binary product measures (`Measure.prod`), and finite product measures
   (`Measure.pi`), together with a sharpness counterexample showing that unbounded finite-measure
   mixtures can blow up to infinite total mass.
2. **Vector and Euclidean Laplace noise**: `laplacePiMeasure` on $\iota \to \mathbb{R}$ and
   `laplaceEuclideanMeasure` on `EuclideanSpace ℝ ι`, with probability-measure and
   finite-measure instances, translation equivariance, coordinate marginals, mean $\mu$, and exact
   expected squared $\ell_2$-norm $2 |\iota| b^2$ (as well as scalar second central moment
   $2 b^2$).
3. **Laplace privacy guarantees and sharpness witnesses**: pure $(|\mu_1 - \mu_2| / b, 0)$
   indistinguishability for scalar Laplace laws, $\ell_1$-sensitivity $(\sum_i |\mu_{1,i} -
   \mu_{2,i}| / b, 0)$ indistinguishability for product and Euclidean Laplace laws, pure
   $\varepsilon$-differential privacy for scalar and vector $\ell_1$-sensitivity Laplace mechanisms
   with scale $\Delta / \varepsilon$, and positive/negative witnesses on `Bool`.

## Main declarations

- `InformationTheory.IsApproxIndistinguishable.bind`,
  `InformationTheory.IsApproxIndistinguishable.bind_of_isProbabilityMeasure`,
  `InformationTheory.isDifferentiallyPrivate_bind_const`,
  `InformationTheory.isDifferentiallyPrivate_bind_const_of_isProbabilityMeasure`,
  `InformationTheory.not_isDifferentiallyPrivate_bind_const_unbounded`:
  probability-mixture preservation of indistinguishability and differential privacy with an
  unbounded-mass sharpness witness.
- `InformationTheory.IsApproxIndistinguishable.prod`,
  `InformationTheory.IsDifferentiallyPrivate.prod`,
  `InformationTheory.IsApproxIndistinguishable.pi`:
  pure binary product and finite product composition.
- `InformationTheory.laplacePiMeasure`, `InformationTheory.laplaceEuclideanMeasure`,
  `InformationTheory.isProbabilityMeasure_laplacePiMeasure`,
  `InformationTheory.isProbabilityMeasure_laplaceEuclideanMeasure`,
  `InformationTheory.integral_sq_sub_laplaceMeasure`,
  `InformationTheory.integral_id_laplacePiMeasure`,
  `InformationTheory.integral_id_laplaceEuclideanMeasure`,
  `InformationTheory.integral_norm_sq_sub_laplaceEuclideanMeasure`:
  vector and Euclidean Laplace noise laws, means, and expected squared $\ell_2$-norm.
- `InformationTheory.isApproxIndistinguishable_laplaceMeasure`,
  `InformationTheory.isApproxIndistinguishable_laplacePiMeasure`,
  `InformationTheory.isApproxIndistinguishable_laplaceEuclideanMeasure`,
  `InformationTheory.isDifferentiallyPrivate_laplaceScalar`,
  `InformationTheory.isDifferentiallyPrivate_laplaceMechanism`,
  `InformationTheory.isDifferentiallyPrivate_laplaceEuclideanMechanism`:
  indistinguishability and pure differential privacy of the scalar, product, and Euclidean Laplace
  mechanisms, plus positive/negative sharpness witnesses.

## References

* March Boedihardjo, Thomas Strohmer, Roman Vershynin, *Covariance loss, Szemeredi regularity,
  and differential privacy*, arXiv:2301.02705 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Randomized mixture and product composition for differential privacy -/

section MixtureAndProduct

private lemma bind_le_of_ae_approx {S Θ : Type*} [MeasurableSpace S] [MeasurableSpace Θ]
    {ν : Measure S} [IsProbabilityMeasure ν] {P Q : S → Measure Θ} {α β : ℝ}
    (hPm : AEMeasurable P ν) (hQm : AEMeasurable Q ν)
    (hPQ : ∀ᵐ s ∂ν, IsApproxIndistinguishable α β (P s) (Q s))
    {E : Set Θ} (hE : MeasurableSet E) :
    (ν.bind P) E ≤ ENNReal.ofReal (Real.exp α) * (ν.bind Q) E + ENNReal.ofReal β := by
  have hle_ae :
      ∀ᵐ s ∂ν, P s E ≤ ENNReal.ofReal (Real.exp α) * Q s E + ENNReal.ofReal β := by
    filter_upwards [hPQ] with s hs
    have hfinP : P s E ≠ ⊤ :=
      ne_top_of_le_ne_top hs.measure_univ_ne_top_left (measure_mono (Set.subset_univ E))
    have hfinQ : Q s E ≠ ⊤ :=
      ne_top_of_le_ne_top hs.measure_univ_ne_top_right (measure_mono (Set.subset_univ E))
    have hReal := (hs.approxIndistinguishableReal hE).1
    have hof := ENNReal.ofReal_le_ofReal hReal
    have hβ : 0 ≤ β := by
      have h0 := (hs.approxIndistinguishableReal MeasurableSet.empty).1
      simpa using h0
    rw [ofReal_measureReal,
      ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg α) measureReal_nonneg) hβ,
      ENNReal.ofReal_mul (Real.exp_nonneg α), ofReal_measureReal] at hof
    simpa [hfinP, hfinQ] using hof
  rw [Measure.bind_apply hE hPm, Measure.bind_apply hE hQm]
  calc
    ∫⁻ s, P s E ∂ν ≤ ∫⁻ s, ENNReal.ofReal (Real.exp α) * Q s E + ENNReal.ofReal β ∂ν :=
      lintegral_mono_ae hle_ae
    _ = ∫⁻ s, ENNReal.ofReal (Real.exp α) * Q s E ∂ν + ∫⁻ _, ENNReal.ofReal β ∂ν :=
      lintegral_add_right _ measurable_const
    _ = ENNReal.ofReal (Real.exp α) * (∫⁻ s, Q s E ∂ν) + ENNReal.ofReal β := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]

/-- Probability mixtures preserve $(\alpha, \beta)$-approximate indistinguishability provided the
mixed measures remain finite. -/
theorem IsApproxIndistinguishable.bind {S Θ : Type*} [MeasurableSpace S] [MeasurableSpace Θ]
    {ν : Measure S} [IsProbabilityMeasure ν] {P Q : S → Measure Θ} {α β : ℝ}
    (hPm : AEMeasurable P ν) (hQm : AEMeasurable Q ν)
    (hfinP : IsFiniteMeasure (ν.bind P)) (hfinQ : IsFiniteMeasure (ν.bind Q))
    (hPQ : ∀ᵐ s ∂ν, IsApproxIndistinguishable α β (P s) (Q s)) :
    IsApproxIndistinguishable α β (ν.bind P) (ν.bind Q) := by
  have _ : IsFiniteMeasure (ν.bind P) := hfinP
  have _ : IsFiniteMeasure (ν.bind Q) := hfinQ
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  have h1 := bind_le_of_ae_approx hPm hQm hPQ hE
  have h2 := bind_le_of_ae_approx hQm hPm (hPQ.mono fun _ h ↦ h.symm) hE
  have h1_real := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E),
      ENNReal.ofReal_ne_top⟩) h1
  have h2_real := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E),
      ENNReal.ofReal_ne_top⟩) h2
  obtain ⟨s₀, hs₀⟩ := hPQ.exists
  have hβ : 0 ≤ β := by
    have h0 := (hs₀.approxIndistinguishableReal MeasurableSet.empty).1
    simpa using h0
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E))
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg α), ENNReal.toReal_ofReal hβ]
    at h1_real h2_real
  exact (approxIndistinguishableReal_iff _ _ _ _).mpr ⟨h1_real, h2_real⟩

/-- Probability mixtures of a.e. probability measures preserve $(\alpha, \beta)$-approximate
indistinguishability. -/
theorem IsApproxIndistinguishable.bind_of_isProbabilityMeasure {S Θ : Type*}
    [MeasurableSpace S] [MeasurableSpace Θ] {ν : Measure S} [IsProbabilityMeasure ν]
    {P Q : S → Measure Θ} {α β : ℝ} (hPm : AEMeasurable P ν) (hQm : AEMeasurable Q ν)
    (hP : ∀ᵐ s ∂ν, IsProbabilityMeasure (P s)) (hQ : ∀ᵐ s ∂ν, IsProbabilityMeasure (Q s))
    (hPQ : ∀ᵐ s ∂ν, IsApproxIndistinguishable α β (P s) (Q s)) :
    IsApproxIndistinguishable α β (ν.bind P) (ν.bind Q) :=
  have _ : IsProbabilityMeasure (ν.bind P) := isProbabilityMeasure_bind hPm hP
  have _ : IsProbabilityMeasure (ν.bind Q) := isProbabilityMeasure_bind hQm hQ
  IsApproxIndistinguishable.bind hPm hQm inferInstance inferInstance hPQ

/-- Mixing a family of $(\varepsilon, \delta)$-differentially private rules over a probability
measure $\nu$ yields an $(\varepsilon, \delta)$-differentially private rule, provided each mixed
output measure is finite. -/
theorem isDifferentiallyPrivate_bind_const {S Z Θ : Type*} [MeasurableSpace S]
    [MeasurableSpace Θ] {n : ℕ} {ν : Measure S} [IsProbabilityMeasure ν]
    {A : S → (Fin n → Z) → Measure Θ} {ε δ : ℝ}
    (hAm : ∀ x, AEMeasurable (fun s ↦ A s x) ν)
    (hfin : ∀ x, IsFiniteMeasure (ν.bind fun s ↦ A s x))
    (hDP : ∀ s, IsDifferentiallyPrivate (A s) ε δ) :
    IsDifferentiallyPrivate (fun x ↦ ν.bind fun s ↦ A s x) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  exact IsApproxIndistinguishable.bind (hAm x) (hAm x') (hfin x) (hfin x')
    (ae_of_all ν fun s ↦ (isDifferentiallyPrivate_iff _ _ _).mp (hDP s) x x' hAdj)

/-- Mixing a family of probability-measure-valued $(\varepsilon, \delta)$-differentially private
rules over a probability measure $\nu$ yields an $(\varepsilon, \delta)$-differentially private
rule. -/
theorem isDifferentiallyPrivate_bind_const_of_isProbabilityMeasure {S Z Θ : Type*}
    [MeasurableSpace S] [MeasurableSpace Θ] {n : ℕ} {ν : Measure S} [IsProbabilityMeasure ν]
    {A : S → (Fin n → Z) → Measure Θ} {ε δ : ℝ}
    (hAm : ∀ x, AEMeasurable (fun s ↦ A s x) ν)
    (hProb : ∀ s x, IsProbabilityMeasure (A s x))
    (hDP : ∀ s, IsDifferentiallyPrivate (A s) ε δ) :
    IsDifferentiallyPrivate (fun x ↦ ν.bind fun s ↦ A s x) ε δ := by
  refine isDifferentiallyPrivate_bind_const hAm (fun x ↦ ?_) hDP
  have _ : IsProbabilityMeasure (ν.bind fun s ↦ A s x) :=
    isProbabilityMeasure_bind (hAm x) (ae_of_all ν fun s ↦ hProb s x)
  infer_instance

/-- Sharpness witness: without a finiteness or uniform-mass hypothesis on the mixture, a
probability mixture of $(0, 0)$-differentially private finite-measure rules can assign infinite
total mass and hence fail $(0, 0)$-differential privacy. -/
lemma not_isDifferentiallyPrivate_bind_const_unbounded :
    ∃ (ν : Measure ℕ) (A : ℕ → (Fin 2 → Bool) → Measure Bool),
      IsProbabilityMeasure ν ∧
      (∀ x, Measurable (fun k ↦ A k x)) ∧
      (∀ k, IsDifferentiallyPrivate (A k) 0 0) ∧
      ¬ IsDifferentiallyPrivate (fun x ↦ ν.bind fun k ↦ A k x) 0 0 := by
  let w : ℕ → ℝ≥0∞ := fun k ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1)
  let ν : Measure ℕ := Measure.sum fun k ↦ w k • Measure.dirac k
  let A : ℕ → (Fin 2 → Bool) → Measure Bool := fun k _ ↦ (2 : ℝ≥0∞) ^ k • Measure.dirac true
  have hν_univ : ν Set.univ = 1 := by
    simp only [ν, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one, w]
    have hsub : (1 - (2⁻¹ : ℝ≥0∞)) = 2⁻¹ := by
      rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by simp)]
    simp_rw [pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub,
      ENNReal.mul_inv_cancel (by simp) (by simp)]
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hconst_dp : ∀ k : ℕ, IsDifferentiallyPrivate (A k) 0 0 := fun k ↦ by
    have _ : IsFiniteMeasure ((2 : ℝ≥0∞) ^ k • Measure.dirac true) := ⟨by simp⟩
    exact isDifferentiallyPrivate_const _
  refine ⟨ν, A, hν_prob, fun _ ↦ measurable_from_top, hconst_dp, ?_⟩
  intro hDP
  let x : Fin 2 → Bool := fun _ ↦ true
  have huniv :=
    ((isDifferentiallyPrivate_iff _ _ _).mp hDP x x
      (adjacentDatasets_refl x)).measure_univ_ne_top_left
  have hbind : (ν.bind fun k ↦ A k x) Set.univ = ⊤ := by
    rw [Measure.bind_apply MeasurableSet.univ measurable_from_top.aemeasurable]
    have hsum : (∫⁻ k, A k x Set.univ ∂ν) = ∑' k : ℕ, w k * (2 : ℝ≥0∞) ^ k := by
      simp only [ν, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        A, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
        Set.indicator_of_mem, Pi.one_apply, mul_one]
    have hpow : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * (2 : ℝ≥0∞) ^ k = 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          (2⁻¹ : ℝ≥0∞) ^ (k + 1) * (2 : ℝ≥0∞) ^ (k + 1)
              = ((2⁻¹ : ℝ≥0∞) ^ k * (2 : ℝ≥0∞) ^ k) * ((2⁻¹ : ℝ≥0∞) * 2) := by
            rw [pow_succ, pow_succ]; ring
          _ = 1 := by
            rw [ih, one_mul, ENNReal.inv_mul_cancel (by simp) (by simp)]
    have hconst : ∀ k : ℕ, w k * (2 : ℝ≥0∞) ^ k = 2⁻¹ := fun k ↦ by
      calc
        w k * (2 : ℝ≥0∞) ^ k = 2⁻¹ * ((2⁻¹ : ℝ≥0∞) ^ k * (2 : ℝ≥0∞) ^ k) := by
          simp only [w, pow_succ']; ring
        _ = 2⁻¹ := by rw [hpow k, mul_one]
    simp_rw [hconst] at hsum
    rw [hsum, ENNReal.tsum_const_eq_top_of_ne_zero (by simp)]
  exact huniv hbind

private lemma prod_le_smul_of_isApproxIndistinguishable {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {α₁ α₂ : ℝ}
    {P₁ Q₁ : Measure Θ₁} {P₂ Q₂ : Measure Θ₂}
    (h₁ : IsApproxIndistinguishable α₁ 0 P₁ Q₁)
    (h₂ : IsApproxIndistinguishable α₂ 0 P₂ Q₂) :
    P₁.prod P₂ ≤ ENNReal.ofReal (Real.exp (α₁ + α₂)) • (Q₁.prod Q₂) := by
  have : IsFiniteMeasure P₁ := h₁.isFiniteMeasure_left
  have : IsFiniteMeasure Q₁ := h₁.isFiniteMeasure_right
  have : IsFiniteMeasure P₂ := h₂.isFiniteMeasure_left
  have : IsFiniteMeasure Q₂ := h₂.isFiniteMeasure_right
  rw [Measure.le_iff]
  intro E hE
  have hstep₁ : (P₁.prod P₂) E ≤ ENNReal.ofReal (Real.exp α₂) * (P₁.prod Q₂) E := by
    rw [Measure.prod_apply hE, Measure.prod_apply hE,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
    refine lintegral_mono fun x ↦ ?_
    simpa [smul_apply, smul_eq_mul] using h₂.le_smul (Prod.mk x ⁻¹' E)
  have hstep₂ : (P₁.prod Q₂) E ≤ ENNReal.ofReal (Real.exp α₁) * (Q₁.prod Q₂) E := by
    rw [Measure.prod_apply_symm hE, Measure.prod_apply_symm hE,
      ← lintegral_const_mul _ (measurable_measure_prodMk_right hE)]
    refine lintegral_mono fun y ↦ ?_
    simpa [smul_apply, smul_eq_mul] using h₁.le_smul ((fun x ↦ (x, y)) ⁻¹' E)
  calc
    (P₁.prod P₂) E
        ≤ ENNReal.ofReal (Real.exp α₂) * (ENNReal.ofReal (Real.exp α₁) * (Q₁.prod Q₂) E) :=
      hstep₁.trans (mul_le_mul_of_nonneg_left hstep₂ (by positivity))
    _ = (ENNReal.ofReal (Real.exp α₁) * ENNReal.ofReal (Real.exp α₂)) * (Q₁.prod Q₂) E := by ring
    _ = (ENNReal.ofReal (Real.exp (α₁ + α₂)) • (Q₁.prod Q₂)) E := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg α₁), ← Real.exp_add, smul_apply, smul_eq_mul]

/-- Binary product composition of pure $(\alpha_1, 0)$ and $(\alpha_2, 0)$ measure-theoretic
indistinguishability. -/
theorem IsApproxIndistinguishable.prod {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {α₁ α₂ : ℝ}
    {P₁ Q₁ : Measure Θ₁} {P₂ Q₂ : Measure Θ₂}
    (h₁ : IsApproxIndistinguishable α₁ 0 P₁ Q₁)
    (h₂ : IsApproxIndistinguishable α₂ 0 P₂ Q₂) :
    IsApproxIndistinguishable (α₁ + α₂) 0 (P₁.prod P₂) (Q₁.prod Q₂) := by
  have : IsFiniteMeasure P₁ := h₁.isFiniteMeasure_left
  have : IsFiniteMeasure Q₁ := h₁.isFiniteMeasure_right
  have : IsFiniteMeasure P₂ := h₂.isFiniteMeasure_left
  have : IsFiniteMeasure Q₂ := h₂.isFiniteMeasure_right
  have h12 := prod_le_smul_of_isApproxIndistinguishable h₁ h₂
  have h21 := prod_le_smul_of_isApproxIndistinguishable h₁.symm h₂.symm
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  have hleft := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Q₁.prod Q₂) E)) (h12 E)
  have hright := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P₁.prod P₂) E)) (h21 E)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ← measureReal_def] at hleft hright
  exact (approxIndistinguishableReal_iff _ _ _ _).mpr ⟨by simpa using hleft, by simpa using hright⟩

/-- Independent product composition of pure differentially private mechanisms: if $A$ is
$(\varepsilon_1, 0)$-DP and $B$ is $(\varepsilon_2, 0)$-DP, then $x \mapsto A(x) \otimes B(x)$ is
$(\varepsilon_1 + \varepsilon_2, 0)$-DP. -/
theorem IsDifferentiallyPrivate.prod {Z Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {n : ℕ}
    {A : (Fin n → Z) → Measure Θ₁} {B : (Fin n → Z) → Measure Θ₂} {ε₁ ε₂ : ℝ}
    (hA : IsDifferentiallyPrivate A ε₁ 0) (hB : IsDifferentiallyPrivate B ε₂ 0) :
    IsDifferentiallyPrivate (fun x ↦ (A x).prod (B x)) (ε₁ + ε₂) 0 := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  exact ((isDifferentiallyPrivate_iff _ _ _).mp hA x x' hAdj).prod
    ((isDifferentiallyPrivate_iff _ _ _).mp hB x x' hAdj)

private lemma isApproxIndistinguishable_tprod {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {P Q : ∀ i, Measure (X i)} {α : ι → ℝ}
    (h : ∀ i, IsApproxIndistinguishable (α i) 0 (P i) (Q i)) :
    ∀ l : List ι,
      IsApproxIndistinguishable ((l.map α).sum) 0 (Measure.tprod l P) (Measure.tprod l Q)
  | [] => by
    simp only [List.map_nil, List.sum_nil, Measure.tprod_nil]
    exact isApproxIndistinguishable_zero_zero_refl (Measure.dirac PUnit.unit)
  | i :: l => by
    simp only [List.map_cons, List.sum_cons, Measure.tprod_cons]
    exact (h i).prod (isApproxIndistinguishable_tprod h l)

/-- Finite product composition of pure $(\alpha_i, 0)$-indistinguishable measures:
$\bigotimes_i P_i \approx_{\sum_i \alpha_i, 0} \bigotimes_i Q_i$. -/
theorem IsApproxIndistinguishable.pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {P Q : ∀ i, Measure (X i)} {α : ι → ℝ}
    (h : ∀ i, IsApproxIndistinguishable (α i) 0 (P i) (Q i)) :
    IsApproxIndistinguishable (∑ i, α i) 0 (Measure.pi P) (Measure.pi Q) := by
  classical
  have _ : ∀ i, IsFiniteMeasure (P i) := fun i ↦ (h i).isFiniteMeasure_left
  have _ : ∀ i, IsFiniteMeasure (Q i) := fun i ↦ (h i).isFiniteMeasure_right
  have _ : Encodable ι := Fintype.toEncodable ι
  rw [← Measure.pi'_eq_pi P, ← Measure.pi'_eq_pi Q]
  have hsum : ∑ i, α i = ((Encodable.sortedUniv ι).map α).sum := by
    rw [← List.sum_toFinset α (Encodable.sortedUniv_nodup ι), Encodable.sortedUniv_toFinset]
  rw [hsum, Measure.pi', Measure.pi']
  exact (isApproxIndistinguishable_tprod h (Encodable.sortedUniv ι)).map
    (MeasurableEquiv.piMeasurableEquivTProd (Encodable.sortedUniv_nodup ι)
      Encodable.mem_sortedUniv).symm.measurable

end MixtureAndProduct

/-! ### Vector Laplace noise, Euclidean pushforward, and moments -/

section VectorLaplaceNoise

variable {ι : Type*} [Fintype ι]

/-- Product Laplace distribution on $\iota \to \mathbb{R}$ with location vector $\mu$ and
coordinatewise scale $b$. -/
noncomputable def laplacePiMeasure (μ : ι → ℝ) (b : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i ↦ TauCeti.Probability.laplaceMeasure (μ i) b

/-- Unfolding formula for `InformationTheory.laplacePiMeasure`. -/
lemma laplacePiMeasure_def (μ : ι → ℝ) (b : ℝ) :
    laplacePiMeasure μ b = Measure.pi fun i ↦ TauCeti.Probability.laplaceMeasure (μ i) b := rfl

private lemma isFiniteMeasure_laplaceMeasure (μ b : ℝ) :
    IsFiniteMeasure (TauCeti.Probability.laplaceMeasure μ b) := by
  by_cases hb : 0 < b
  · have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ b) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ
    infer_instance
  · rw [TauCeti.Probability.laplaceMeasure_of_nonpos (not_lt.mp hb)]
    infer_instance

/-- For every location vector $\mu$ and scale $b$, `laplacePiMeasure μ b` is a finite measure. -/
instance isFiniteMeasure_laplacePiMeasure (μ : ι → ℝ) (b : ℝ) :
    IsFiniteMeasure (laplacePiMeasure μ b) := by
  have _ : ∀ i, IsFiniteMeasure (TauCeti.Probability.laplaceMeasure (μ i) b) :=
    fun i ↦ isFiniteMeasure_laplaceMeasure (μ i) b
  rw [laplacePiMeasure_def]
  infer_instance

/-- For positive scale $b > 0$, `laplacePiMeasure μ b` is a probability measure. -/
theorem isProbabilityMeasure_laplacePiMeasure {b : ℝ} (hb : 0 < b) (μ : ι → ℝ) :
    IsProbabilityMeasure (laplacePiMeasure μ b) := by
  have _ : ∀ i, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ i) b) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ i)
  rw [laplacePiMeasure_def]
  infer_instance

/-- When $\iota$ is nonempty and $b \le 0$, `laplacePiMeasure μ b` degenerates to the zero
measure. -/
@[simp]
lemma laplacePiMeasure_of_nonpos [Nonempty ι] {b : ℝ} (hb : b ≤ 0) (μ : ι → ℝ) :
    laplacePiMeasure μ b = 0 := by
  have _ : ∀ i, IsFiniteMeasure (TauCeti.Probability.laplaceMeasure (μ i) b) :=
    fun i ↦ isFiniteMeasure_laplaceMeasure (μ i) b
  rw [← Measure.measure_univ_eq_zero, laplacePiMeasure_def, Measure.pi_univ]
  simp [TauCeti.Probability.laplaceMeasure_of_nonpos hb]

/-- Product-rectangle evaluation of `laplacePiMeasure`. -/
@[simp]
lemma laplacePiMeasure_pi (μ : ι → ℝ) (b : ℝ) (s : ι → Set ℝ) :
    laplacePiMeasure μ b (Set.univ.pi s) =
      ∏ i, TauCeti.Probability.laplaceMeasure (μ i) b (s i) := by
  have _ : ∀ i, IsFiniteMeasure (TauCeti.Probability.laplaceMeasure (μ i) b) :=
    fun i ↦ isFiniteMeasure_laplaceMeasure (μ i) b
  rw [laplacePiMeasure_def, Measure.pi_pi]

/-- For $b > 0$, pushing `laplacePiMeasure μ b` forward to coordinate $i$ recovers the scalar
Laplace distribution at $\mu_i$. -/
@[simp]
lemma laplacePiMeasure_map_eval {b : ℝ} (hb : 0 < b) (μ : ι → ℝ) (i : ι) :
    (laplacePiMeasure μ b).map (Function.eval i) =
      TauCeti.Probability.laplaceMeasure (μ i) b := by
  have _ : ∀ j, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ j) b) :=
    fun j ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ j)
  rw [laplacePiMeasure_def, (measurePreserving_eval _ i).map_eq]

/-- Translating `laplacePiMeasure μ b` by a constant vector $y$ shifts the location to $\mu + y$. -/
@[simp]
lemma laplacePiMeasure_map_add_const (μ y : ι → ℝ) (b : ℝ) :
    (laplacePiMeasure μ b).map (· + y) = laplacePiMeasure (μ + y) b := by
  have _ : ∀ i, IsFiniteMeasure (TauCeti.Probability.laplaceMeasure (μ i) b) :=
    fun i ↦ isFiniteMeasure_laplaceMeasure (μ i) b
  have _ : ∀ i, IsFiniteMeasure ((TauCeti.Probability.laplaceMeasure (μ i) b).map (· + y i)) :=
    fun i ↦ Measure.isFiniteMeasure_map _ _
  rw [laplacePiMeasure_def, laplacePiMeasure_def]
  have hpi := Measure.pi_map_pi
    (μ := fun i ↦ TauCeti.Probability.laplaceMeasure (μ i) b)
    (f := fun i x ↦ x + y i) (fun _ ↦ (measurable_id.add_const _).aemeasurable)
  change (Measure.pi fun i ↦ TauCeti.Probability.laplaceMeasure (μ i) b).map
      (fun x i ↦ x i + y i) =
    Measure.pi fun i ↦ TauCeti.Probability.laplaceMeasure ((μ + y) i) b
  simpa [TauCeti.Probability.laplaceMeasure_map_add_const] using hpi

/-- Euclidean Laplace distribution on `EuclideanSpace ℝ ι` obtained by pushing
`laplacePiMeasure (WithLp.ofLp μ) b` forward along `WithLp.toLp 2`. -/
noncomputable def laplaceEuclideanMeasure (μ : EuclideanSpace ℝ ι) (b : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  (laplacePiMeasure (WithLp.ofLp μ) b).map (WithLp.toLp 2)

/-- Unfolding formula for `InformationTheory.laplaceEuclideanMeasure`. -/
lemma laplaceEuclideanMeasure_def (μ : EuclideanSpace ℝ ι) (b : ℝ) :
    laplaceEuclideanMeasure μ b = (laplacePiMeasure (WithLp.ofLp μ) b).map (WithLp.toLp 2) := rfl

/-- For every location $\mu$ and scale $b$, `laplaceEuclideanMeasure μ b` is a finite measure. -/
instance isFiniteMeasure_laplaceEuclideanMeasure (μ : EuclideanSpace ℝ ι) (b : ℝ) :
    IsFiniteMeasure (laplaceEuclideanMeasure μ b) := by
  rw [laplaceEuclideanMeasure_def]
  infer_instance

/-- For positive scale $b > 0$, `laplaceEuclideanMeasure μ b` is a probability measure. -/
theorem isProbabilityMeasure_laplaceEuclideanMeasure {b : ℝ} (hb : 0 < b)
    (μ : EuclideanSpace ℝ ι) : IsProbabilityMeasure (laplaceEuclideanMeasure μ b) := by
  have _ : IsProbabilityMeasure (laplacePiMeasure (WithLp.ofLp μ) b) :=
    isProbabilityMeasure_laplacePiMeasure hb (WithLp.ofLp μ)
  rw [laplaceEuclideanMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable).mpr inferInstance

/-- Pushing `laplaceEuclideanMeasure μ b` back to $\iota \to \mathbb{R}$ via `WithLp.ofLp` recovers
`laplacePiMeasure (WithLp.ofLp μ) b`. -/
@[simp]
lemma laplaceEuclideanMeasure_map_ofLp (μ : EuclideanSpace ℝ ι) (b : ℝ) :
    (laplaceEuclideanMeasure μ b).map WithLp.ofLp = laplacePiMeasure (WithLp.ofLp μ) b := by
  rw [laplaceEuclideanMeasure_def, Measure.map_map (WithLp.measurable_ofLp 2 (ι → ℝ))
    (WithLp.measurable_toLp 2 (ι → ℝ))]
  have hcomp : (WithLp.ofLp ∘ WithLp.toLp 2 : (ι → ℝ) → (ι → ℝ)) = id := funext fun _ ↦ rfl
  rw [hcomp, Measure.map_id]

/-- The second central moment of the scalar Laplace law with scale $b > 0$ equals $2 b^2$. -/
theorem integral_sq_sub_laplaceMeasure {b : ℝ} (hb : 0 < b) (μ : ℝ) :
    ∫ x, (x - μ) ^ 2 ∂TauCeti.Probability.laplaceMeasure μ b = 2 * b ^ 2 := by
  have h := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb μ 2
  simpa [sq_abs] using h

/-- The identity map on $\iota \to \mathbb{R}$ is integrable under `laplacePiMeasure μ b`. -/
lemma integrable_id_laplacePiMeasure (μ : ι → ℝ) (b : ℝ) :
    Integrable id (laplacePiMeasure μ b) := by
  rw [integrable_pi_iff]
  intro i
  have _ : ∀ j, IsFiniteMeasure (TauCeti.Probability.laplaceMeasure (μ j) b) :=
    fun j ↦ isFiniteMeasure_laplaceMeasure (μ j) b
  rw [laplacePiMeasure_def]
  exact integrable_eval (TauCeti.Probability.integrable_id_laplaceMeasure (b := b) (μ i))

/-- For positive scale $b > 0$, the mean of `laplacePiMeasure μ b` equals $\mu$. -/
theorem integral_id_laplacePiMeasure {b : ℝ} (hb : 0 < b) (μ : ι → ℝ) :
    ∫ x, x ∂laplacePiMeasure μ b = μ := by
  have _ : ∀ i, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ i) b) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ i)
  ext i
  have hcoord : ∀ j, Integrable (fun x : ι → ℝ ↦ x j) (laplacePiMeasure μ b) :=
    integrable_pi_iff.mp (integrable_id_laplacePiMeasure μ b)
  rw [eval_integral hcoord i, laplacePiMeasure_def, integral_eval,
    TauCeti.Probability.integral_id_laplaceMeasure hb (μ i)]

/-- For positive scale $b > 0$, each coordinate variance $\mathbb{E}[(X_i - \mu_i)^2]$ under
`laplacePiMeasure μ b` equals $2 b^2$. -/
theorem integral_sq_sub_laplacePiMeasure {b : ℝ} (hb : 0 < b) (μ : ι → ℝ) (i : ι) :
    ∫ x, (x i - μ i) ^ 2 ∂laplacePiMeasure μ b = 2 * b ^ 2 := by
  have hm : AEStronglyMeasurable (fun y : ℝ ↦ (y - μ i) ^ 2)
      ((laplacePiMeasure μ b).map (Function.eval i)) :=
    ((continuous_id.sub continuous_const).pow 2).measurable.aestronglyMeasurable
  rw [← integral_sq_sub_laplaceMeasure hb (μ i), ← laplacePiMeasure_map_eval hb μ i,
    integral_map (measurable_pi_apply i).aemeasurable hm]

/-- For positive scale $b > 0$, the expected squared $\ell_2$-deviation under
`laplacePiMeasure μ b` equals $2 |\iota| b^2$. -/
theorem integral_sum_sq_sub_laplacePiMeasure {b : ℝ} (hb : 0 < b) (μ : ι → ℝ) :
    ∫ x, ∑ i : ι, (x i - μ i) ^ 2 ∂laplacePiMeasure μ b = 2 * (Fintype.card ι : ℝ) * b ^ 2 := by
  have _ : ∀ j, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ j) b) :=
    fun j ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ j)
  have hint : ∀ i : ι, Integrable (fun x : ι → ℝ ↦ (x i - μ i) ^ 2) (laplacePiMeasure μ b) := by
    intro i
    have h2 := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) (μ i) 2
    have h2' : Integrable (fun y : ℝ ↦ (y - μ i) ^ 2)
        (TauCeti.Probability.laplaceMeasure (μ i) b) := by
      simpa [sq_abs] using h2
    rw [← laplacePiMeasure_map_eval hb μ i] at h2'
    exact (integrable_map_measure h2'.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp h2'
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [integral_sq_sub_laplacePiMeasure hb μ]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The identity map on `EuclideanSpace ℝ ι` is integrable under `laplaceEuclideanMeasure μ b`. -/
lemma integrable_id_laplaceEuclideanMeasure (μ : EuclideanSpace ℝ ι) (b : ℝ) :
    Integrable id (laplaceEuclideanMeasure μ b) := by
  rw [laplaceEuclideanMeasure_def]
  refine (integrable_map_measure aestronglyMeasurable_id
    (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable).mpr ?_
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap.integrable_comp
    (integrable_id_laplacePiMeasure (WithLp.ofLp μ) b)

/-- For positive scale $b > 0$, the mean of `laplaceEuclideanMeasure μ b` equals $\mu$. -/
theorem integral_id_laplaceEuclideanMeasure {b : ℝ} (hb : 0 < b) (μ : EuclideanSpace ℝ ι) :
    ∫ x, x ∂laplaceEuclideanMeasure μ b = μ := by
  have hpi : Integrable id (laplacePiMeasure (WithLp.ofLp μ) b) :=
    integrable_id_laplacePiMeasure (WithLp.ofLp μ) b
  change ∫ x, id x ∂laplaceEuclideanMeasure μ b = μ
  rw [laplaceEuclideanMeasure_def, integral_map (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable
    aestronglyMeasurable_id]
  have hcomm :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap.integral_comp_comm
      hpi
  simpa [PiLp.coe_symm_continuousLinearEquiv, integral_id_laplacePiMeasure hb (WithLp.ofLp μ)]
    using hcomm

/-- For positive scale $b > 0$, the expected squared $\ell_2$-norm of `laplaceEuclideanMeasure μ b`
around $\mu$ equals $2 |\iota| b^2$. -/
theorem integral_norm_sq_sub_laplaceEuclideanMeasure {b : ℝ} (hb : 0 < b)
    (μ : EuclideanSpace ℝ ι) :
    ∫ x, ‖x - μ‖ ^ 2 ∂laplaceEuclideanMeasure μ b = 2 * (Fintype.card ι : ℝ) * b ^ 2 := by
  rw [laplaceEuclideanMeasure_def, integral_map (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable
    (by fun_prop)]
  simp only [EuclideanSpace.real_norm_sq_eq]
  change ∫ y : ι → ℝ, ∑ i : ι, (y i - μ i) ^ 2 ∂laplacePiMeasure (WithLp.ofLp μ) b =
    2 * (Fintype.card ι : ℝ) * b ^ 2
  exact integral_sum_sq_sub_laplacePiMeasure hb (WithLp.ofLp μ)

end VectorLaplaceNoise

/-! ### Indistinguishability and differential privacy of the Laplace mechanism -/

section LaplaceMechanism

/-- Two scalar Laplace distributions with locations $\mu_1, \mu_2 \in \mathbb{R}$ and common scale
$b > 0$ are $(|\mu_1 - \mu_2| / b, 0)$-indistinguishable. -/
theorem isApproxIndistinguishable_laplaceMeasure {b : ℝ} (hb : 0 < b) (μ₁ μ₂ : ℝ) :
    IsApproxIndistinguishable (|μ₁ - μ₂| / b) 0
      (TauCeti.Probability.laplaceMeasure μ₁ b)
      (TauCeti.Probability.laplaceMeasure μ₂ b) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ₁ b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ₁
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ₂ b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ₂
  have hone : ∀ a₁ a₂ : ℝ, ∀ E : Set ℝ, MeasurableSet E →
      (TauCeti.Probability.laplaceMeasure a₁ b).real E ≤
        Real.exp (|a₁ - a₂| / b) * (TauCeti.Probability.laplaceMeasure a₂ b).real E := by
    intro a₁ a₂ E hE
    have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure a₁ b) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb a₁
    have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure a₂ b) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb a₂
    have hpt : ∀ y : ℝ, TauCeti.Probability.laplacePDFReal a₁ b y ≤
        Real.exp (|a₁ - a₂| / b) * TauCeti.Probability.laplacePDFReal a₂ b y := by
      intro y
      rw [TauCeti.Probability.laplacePDFReal_of_pos hb,
        TauCeti.Probability.laplacePDFReal_of_pos hb]
      have hexp : -|y - a₁| / b ≤ |a₁ - a₂| / b + (-|y - a₂| / b) := by
        have htri : |y - a₂| ≤ |y - a₁| + |a₁ - a₂| := abs_sub_le y a₁ a₂
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hb.le
      calc
        (2 * b)⁻¹ * Real.exp (-|y - a₁| / b)
            ≤ (2 * b)⁻¹ * Real.exp (|a₁ - a₂| / b + (-|y - a₂| / b)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
        _ = Real.exp (|a₁ - a₂| / b) * ((2 * b)⁻¹ * Real.exp (-|y - a₂| / b)) := by
          rw [Real.exp_add]; ring
    have hle_meas : TauCeti.Probability.laplaceMeasure a₁ b E ≤
        ENNReal.ofReal (Real.exp (|a₁ - a₂| / b)) * TauCeti.Probability.laplaceMeasure a₂ b E := by
      rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
        TauCeti.Probability.laplaceMeasure_eq_withDensity,
        withDensity_apply _ hE, withDensity_apply _ hE,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y ↦ ?_
      rw [TauCeti.Probability.laplacePDF_eq_ofReal, TauCeti.Probability.laplacePDF_eq_ofReal,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hpt y)
    have hfin : ENNReal.ofReal (Real.exp (|a₁ - a₂| / b)) *
        TauCeti.Probability.laplaceMeasure a₂ b E ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)
    have hreal := ENNReal.toReal_mono hfin hle_meas
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      using hreal
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  rw [approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨hone μ₁ μ₂ E hE, by simpa [abs_sub_comm] using hone μ₂ μ₁ E hE⟩

/-- For finite $\iota$ and positive scale $b > 0$, two product Laplace distributions with
locations $\mu_1, \mu_2 : \iota \to \mathbb{R}$ are
$\bigl(\frac{1}{b} \sum_{i \in \iota} |\mu_{1,i} - \mu_{2,i}|, 0\bigr)$-indistinguishable. -/
theorem isApproxIndistinguishable_laplacePiMeasure {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b)
    (μ₁ μ₂ : ι → ℝ) :
    IsApproxIndistinguishable ((∑ i : ι, |μ₁ i - μ₂ i|) / b) 0
      (laplacePiMeasure μ₁ b) (laplacePiMeasure μ₂ b) := by
  rw [Finset.sum_div, laplacePiMeasure_def, laplacePiMeasure_def]
  exact IsApproxIndistinguishable.pi fun i ↦
    isApproxIndistinguishable_laplaceMeasure hb (μ₁ i) (μ₂ i)

/-- For finite $\iota$ and positive scale $b > 0$, two Euclidean Laplace distributions with
locations $\mu_1, \mu_2 \in \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ are
$\bigl(\frac{1}{b} \sum_{i \in \iota} |\mu_{1,i} - \mu_{2,i}|, 0\bigr)$-indistinguishable. -/
theorem isApproxIndistinguishable_laplaceEuclideanMeasure {ι : Type*} [Fintype ι] {b : ℝ}
    (hb : 0 < b) (μ₁ μ₂ : EuclideanSpace ℝ ι) :
    IsApproxIndistinguishable ((∑ i : ι, |μ₁ i - μ₂ i|) / b) 0
      (laplaceEuclideanMeasure μ₁ b) (laplaceEuclideanMeasure μ₂ b) := by
  rw [laplaceEuclideanMeasure_def, laplaceEuclideanMeasure_def]
  exact (isApproxIndistinguishable_laplacePiMeasure hb (WithLp.ofLp μ₁) (WithLp.ofLp μ₂)).map
    (WithLp.measurable_toLp 2 (ι → ℝ))

/-- Scalar Laplace mechanism: if $q : (\mathrm{Fin}\,n \to Z) \to \mathbb{R}$ has global sensitivity
at most $\Delta > 0$ and $\varepsilon > 0$, then $x \mapsto \mathrm{Laplace}(q(x), \Delta /
\varepsilon)$ is $(\varepsilon, 0)$-differentially private. -/
theorem isDifferentiallyPrivate_laplaceScalar {Z : Type*} {n : ℕ} {q : (Fin n → Z) → ℝ}
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hq : ∀ x x' : Fin n → Z, AdjacentDatasets x x' → |q x - q x'| ≤ Δ) :
    IsDifferentiallyPrivate (fun x ↦ TauCeti.Probability.laplaceMeasure (q x) (Δ / ε)) ε 0 := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hle : |q x - q x'| / (Δ / ε) ≤ ε := by
    rw [div_le_iff₀ hb]
    calc
      |q x - q x'| ≤ Δ := hq x x' hAdj
      _ = ε * (Δ / ε) := by field_simp [hε.ne']
  exact (isApproxIndistinguishable_laplaceMeasure hb (q x) (q x')).mono hle le_rfl

/-- Vector Laplace mechanism on $\iota \to \mathbb{R}$: if $q : (\mathrm{Fin}\,n \to Z) \to (\iota
\to \mathbb{R})$ has $\ell_1$-sensitivity at most $\Delta > 0$ and $\varepsilon > 0$, then
$x \mapsto \mathrm{Laplace}^{\otimes \iota}(q(x), \Delta / \varepsilon)$ is
$(\varepsilon, 0)$-differentially private. -/
theorem isDifferentiallyPrivate_laplaceMechanism {Z ι : Type*} [Fintype ι] {n : ℕ}
    {q : (Fin n → Z) → (ι → ℝ)} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hq : ∀ x x' : Fin n → Z, AdjacentDatasets x x' → ∑ i : ι, |q x i - q x' i| ≤ Δ) :
    IsDifferentiallyPrivate (fun x ↦ laplacePiMeasure (q x) (Δ / ε)) ε 0 := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hle : (∑ i : ι, |q x i - q x' i|) / (Δ / ε) ≤ ε := by
    rw [div_le_iff₀ hb]
    calc
      ∑ i : ι, |q x i - q x' i| ≤ Δ := hq x x' hAdj
      _ = ε * (Δ / ε) := by field_simp [hε.ne']
  exact (isApproxIndistinguishable_laplacePiMeasure hb (q x) (q x')).mono hle le_rfl

/-- Euclidean Laplace mechanism on `EuclideanSpace ℝ ι`: if $q : (\mathrm{Fin}\,n \to Z) \to
\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ has $\ell_1$-sensitivity at most $\Delta > 0$ and
$\varepsilon > 0$, then $x \mapsto \mathrm{laplaceEuclideanMeasure}(q(x), \Delta / \varepsilon)$ is
$(\varepsilon, 0)$-differentially private. -/
theorem isDifferentiallyPrivate_laplaceEuclideanMechanism {Z ι : Type*} [Fintype ι] {n : ℕ}
    {q : (Fin n → Z) → EuclideanSpace ℝ ι} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hq : ∀ x x' : Fin n → Z, AdjacentDatasets x x' → ∑ i : ι, |q x i - q x' i| ≤ Δ) :
    IsDifferentiallyPrivate (fun x ↦ laplaceEuclideanMeasure (q x) (Δ / ε)) ε 0 :=
  (isDifferentiallyPrivate_laplaceMechanism hΔ hε hq).map (WithLp.measurable_toLp 2 (ι → ℝ))

/-! ### Positive and negative Laplace privacy witnesses on `Bool` -/

/-- Positive witness: on `Fin 2 → Bool`, the first-coordinate indicator query $x \mapsto
\mathbf{1}_{x(0)}$ perturbed by Laplace noise of scale $1 / \varepsilon$ ($\varepsilon > 0$) is
$(\varepsilon, 0)$-differentially private. -/
lemma isDifferentiallyPrivate_bool_laplaceScalar {ε : ℝ} (hε : 0 < ε) :
    IsDifferentiallyPrivate
      (fun (x : Fin 2 → Bool) ↦
        TauCeti.Probability.laplaceMeasure (if x 0 then (1 : ℝ) else 0) (1 / ε)) ε 0 := by
  refine isDifferentiallyPrivate_laplaceScalar zero_lt_one hε fun x x' _ ↦ ?_
  cases h0 : x 0 <;> cases h1 : x' 0 <;> norm_num

/-- Negative sharpness witness: on `Fin 2 → Bool`, the $(\varepsilon, 0)$-private scalar Laplace
mechanism of scale $1 / \varepsilon$ ($\varepsilon > 0$) fails $(\varepsilon / 2, 0)$-differential
privacy. -/
lemma not_isDifferentiallyPrivate_bool_laplaceScalar_half {ε : ℝ} (hε : 0 < ε) :
    ¬ IsDifferentiallyPrivate
      (fun (x : Fin 2 → Bool) ↦
        TauCeti.Probability.laplaceMeasure (if x 0 then (1 : ℝ) else 0) (1 / ε)) (ε / 2) 0 := by
  intro hDP
  let x : Fin 2 → Bool := fun _ ↦ true
  let x' : Fin 2 → Bool := Function.update x 0 false
  have hInd := ((isDifferentiallyPrivate_iff _ _ _).mp hDP x x'
    (adjacentDatasets_update x 0 false)).approxIndistinguishableReal
    (measurableSet_Ioi (a := (1 : ℝ)))
  have hb : 0 < 1 / ε := one_div_pos.mpr hε
  have hx : (TauCeti.Probability.laplaceMeasure (1 : ℝ) (1 / ε)).real (Set.Ioi 1) = 1 / 2 := by
    rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb le_rfl]
    simp
  have hx' : (TauCeti.Probability.laplaceMeasure (0 : ℝ) (1 / ε)).real (Set.Ioi 1) =
      Real.exp (-ε) / 2 := by
    rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb zero_le_one]
    simp
  have hle := hInd.1
  simp only [x, x', Function.update_self, ↓reduceIte, Bool.false_eq_true, hx, hx', add_zero] at hle
  have hexp : 1 ≤ Real.exp (-(ε / 2)) := by
    have hmul : Real.exp (ε / 2) * (Real.exp (-ε) / 2) = Real.exp (-(ε / 2)) / 2 := by
      calc
        Real.exp (ε / 2) * (Real.exp (-ε) / 2)
            = (Real.exp (ε / 2) * Real.exp (-ε)) / 2 := by ring
        _ = Real.exp (ε / 2 + -ε) / 2 := by rw [← Real.exp_add]
        _ = Real.exp (-(ε / 2)) / 2 := by ring_nf
    linarith [hle, hmul]
  linarith [Real.log_nonneg hexp, Real.log_exp (-(ε / 2))]

/-- Positive vector witness: on `Fin 2 → Bool`, the coordinatewise indicator embedding into
`Fin 2 → ℝ` has $\ell_1$-sensitivity $1$, so adding vector Laplace noise of scale $1 / \varepsilon$
is $(\varepsilon, 0)$-differentially private. -/
lemma isDifferentiallyPrivate_bool_laplaceMechanism {ε : ℝ} (hε : 0 < ε) :
    IsDifferentiallyPrivate
      (fun (x : Fin 2 → Bool) ↦
        laplacePiMeasure (fun j : Fin 2 ↦ if x j then (1 : ℝ) else 0) (1 / ε))
      ε 0 := by
  refine isDifferentiallyPrivate_laplaceMechanism zero_lt_one hε fun x x' hAdj ↦ ?_
  rw [adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  rw [Finset.sum_eq_single i₀]
  · cases x i₀ <;> cases x' i₀ <;> norm_num
  · intro j _ hj
    rw [hEq j hj, sub_self, abs_zero]
  · simp

/-- Negative vector sharpness witness: on `Fin 2 → Bool`, the $(\varepsilon, 0)$-private vector
Laplace mechanism of scale $1 / \varepsilon$ ($\varepsilon > 0$) fails $(\varepsilon / 2,
0)$-differential privacy. -/
lemma not_isDifferentiallyPrivate_bool_laplaceMechanism_half {ε : ℝ} (hε : 0 < ε) :
    ¬ IsDifferentiallyPrivate
      (fun (x : Fin 2 → Bool) ↦
        laplacePiMeasure (fun j : Fin 2 ↦ if x j then (1 : ℝ) else 0) (1 / ε))
      (ε / 2) 0 := by
  intro hDP
  let x : Fin 2 → Bool := fun _ ↦ true
  let x' : Fin 2 → Bool := Function.update x 0 false
  let E : Set (Fin 2 → ℝ) := Set.univ.pi fun j ↦ if j = 0 then Set.Ioi 1 else Set.univ
  have hEm : MeasurableSet E :=
    MeasurableSet.univ_pi fun j ↦
      by split_ifs <;> [exact measurableSet_Ioi; exact MeasurableSet.univ]
  have hInd := ((isDifferentiallyPrivate_iff _ _ _).mp hDP x x'
    (adjacentDatasets_update x 0 false)).approxIndistinguishableReal hEm
  have hb : 0 < 1 / ε := one_div_pos.mpr hε
  have hpi : ∀ μ : Fin 2 → ℝ,
      (laplacePiMeasure μ (1 / ε)).real E =
        (TauCeti.Probability.laplaceMeasure (μ 0) (1 / ε)).real (Set.Ioi 1) := by
    intro μ
    have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (μ 1) ε⁻¹) := by
      simpa [one_div] using TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb (μ 1)
    rw [measureReal_def, laplacePiMeasure_pi, Fin.prod_univ_two]
    simp [measureReal_def]
  have hx : (laplacePiMeasure (fun j : Fin 2 ↦ if x j then (1 : ℝ) else 0) (1 / ε)).real E =
      1 / 2 := by
    rw [hpi]
    simpa [x] using show (TauCeti.Probability.laplaceMeasure (1 : ℝ) (1 / ε)).real (Set.Ioi 1) =
        1 / 2 by
      rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb le_rfl]; simp
  have hx' : (laplacePiMeasure (fun j : Fin 2 ↦ if x' j then (1 : ℝ) else 0) (1 / ε)).real E =
      Real.exp (-ε) / 2 := by
    rw [hpi]
    simpa [x, x'] using show
        (TauCeti.Probability.laplaceMeasure (0 : ℝ) (1 / ε)).real (Set.Ioi 1) =
          Real.exp (-ε) / 2 by
      rw [TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb zero_le_one]; simp
  have hle := hInd.1
  rw [hx, hx', add_zero] at hle
  have hexp : 1 ≤ Real.exp (-(ε / 2)) := by
    have hmul : Real.exp (ε / 2) * (Real.exp (-ε) / 2) = Real.exp (-(ε / 2)) / 2 := by
      calc
        Real.exp (ε / 2) * (Real.exp (-ε) / 2)
            = (Real.exp (ε / 2) * Real.exp (-ε)) / 2 := by ring
        _ = Real.exp (ε / 2 + -ε) / 2 := by rw [← Real.exp_add]
        _ = Real.exp (-(ε / 2)) / 2 := by ring_nf
    linarith [hle, hmul]
  linarith [Real.log_nonneg hexp, Real.log_exp (-(ε / 2))]

end LaplaceMechanism

end InformationTheory
