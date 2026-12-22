module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import Mathlib.MeasureTheory.Group.Convolution
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Real

/-!
# Independent Sums and Convolutions of Proper Complex Gaussian Laws

This module establishes additive convolution stability for
`TauCeti.Probability.properComplexGaussianMeasure` and lifts it to `ProbabilityTheory.HasLaw`
statements for independent pairs, arbitrary `Finset` sums, and full `[Fintype ι]` families of
mutually independent proper complex Gaussian random vectors over finite complex spaces `κ → ℂ`:

1. **Additive convolution**:
   `ProbabilityTheory.properComplexGaussianMeasure_conv_properComplexGaussianMeasure`, showing
   $\mathcal{CN}(m_1, C_1) \ast \mathcal{CN}(m_2, C_2) = \mathcal{CN}(m_1 + m_2, C_1 + C_2)$
   for positive semidefinite covariance matrices $C_1, C_2 \succeq 0$ via the realification
   isomorphism `complexToRealEuclidean`.
2. **Binary independent sums**: `ProbabilityTheory.IndepFun.hasLaw_add_properComplexGaussianMeasure`
   and its zero-mean specialization
   `ProbabilityTheory.IndepFun.hasLaw_add_properComplexGaussianMeasure_zero`.
3. **Finite-family independent sums**:
   `ProbabilityTheory.iIndepFun.hasLaw_finset_sum_properComplexGaussianMeasure`,
   `ProbabilityTheory.iIndepFun.hasLaw_finset_sum_properComplexGaussianMeasure_zero`,
   `ProbabilityTheory.iIndepFun.hasLaw_sum_properComplexGaussianMeasure`, and
   `ProbabilityTheory.iIndepFun.hasLaw_sum_properComplexGaussianMeasure_zero` (handling empty index
   sets and empty coordinate types without nonemptiness assumptions).
4. **Non-vacuity and sharpness witnesses**: showing that the independent-sum hypotheses are
   satisfiable, that independence cannot be dropped, and that the positive-semidefiniteness
   hypothesis cannot be dropped for the totalized measure `properComplexGaussianMeasure`.

## Main declarations

- `ProbabilityTheory.properComplexGaussianMeasure_conv_properComplexGaussianMeasure`
- `ProbabilityTheory.IndepFun.hasLaw_add_properComplexGaussianMeasure`
- `ProbabilityTheory.IndepFun.hasLaw_add_properComplexGaussianMeasure_zero`
- `ProbabilityTheory.iIndepFun.hasLaw_finset_sum_properComplexGaussianMeasure`
- `ProbabilityTheory.iIndepFun.hasLaw_finset_sum_properComplexGaussianMeasure_zero`
- `ProbabilityTheory.iIndepFun.hasLaw_sum_properComplexGaussianMeasure`
- `ProbabilityTheory.iIndepFun.hasLaw_sum_properComplexGaussianMeasure_zero`
- `ProbabilityTheory.exists_indepFun_hasLaw_add_properComplexGaussianMeasure`
- `ProbabilityTheory.exists_correlated_add_ne_properComplexGaussianMeasure`
- `ProbabilityTheory.exists_not_posSemidef_indepFun_add_ne_properComplexGaussianMeasure`

## References

* Shaohan Wu, *Impedance Variation Detection at MISO Receivers*, arXiv:2211.03677 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix

namespace ProbabilityTheory

section ConvolutionAndBinarySum

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Additive convolution of two proper complex Gaussian measures with Hermitian positive
semidefinite covariances adds their mean vectors and covariance matrices:
$$\mathcal{CN}(m_1, C_1) \ast \mathcal{CN}(m_2, C_2) =
  \mathcal{CN}(m_1 + m_2, C_1 + C_2) .$$ -/
theorem properComplexGaussianMeasure_conv_properComplexGaussianMeasure (m₁ m₂ : κ → ℂ)
    {C₁ C₂ : Matrix κ κ ℂ} (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    (properComplexGaussianMeasure m₁ C₁) ∗ (properComplexGaussianMeasure m₂ C₂) =
      properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂) := by
  let e := (complexToRealEuclidean κ).symm
  have hS₁ : (complexGaussianRealCovariance C₁).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C₁).mpr hC₁
  have hS₂ : (complexGaussianRealCovariance C₂).PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff C₂).mpr hC₂
  have hcov :
      complexGaussianRealCovariance C₁ + complexGaussianRealCovariance C₂ =
        complexGaussianRealCovariance (C₁ + C₂) := by
    simp only [complexGaussianRealCovariance_def, Matrix.realify_add, smul_add]
  have hconv := Measure.map_conv_continuousLinearMap e.toContinuousLinearMap
    (μ := multivariateGaussian (complexToRealEuclidean κ m₁) (complexGaussianRealCovariance C₁))
    (ν := multivariateGaussian (complexToRealEuclidean κ m₂) (complexGaussianRealCovariance C₂))
  simp only [ContinuousLinearEquiv.coe_coe] at hconv
  rw [properComplexGaussianMeasure_def, properComplexGaussianMeasure_def,
    properComplexGaussianMeasure_def, ← hconv,
    multivariateGaussian_conv_multivariateGaussian _ _ hS₁ hS₂,
    map_add, hcov]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X Y : Ω → κ → ℂ} {m₁ m₂ : κ → ℂ} {C₁ C₂ : Matrix κ κ ℂ}

/-- The sum of two independent random vectors with positive-semidefinite proper complex Gaussian
laws `properComplexGaussianMeasure m₁ C₁` and `properComplexGaussianMeasure m₂ C₂` has law
`properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂)`. -/
theorem IndepFun.hasLaw_add_properComplexGaussianMeasure
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (properComplexGaussianMeasure m₁ C₁) P)
    (hY : HasLaw Y (properComplexGaussianMeasure m₂ C₂) P)
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    HasLaw (X + Y) (properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂)) P := by
  rw [← properComplexGaussianMeasure_conv_properComplexGaussianMeasure m₁ m₂ hC₁ hC₂]
  exact hXY.hasLaw_add hX hY

/-- Zero-mean specialization of `IndepFun.hasLaw_add_properComplexGaussianMeasure`: the sum of
two independent centered proper complex Gaussian random vectors has centered proper complex Gaussian
law with covariance matrix `C₁ + C₂`. -/
theorem IndepFun.hasLaw_add_properComplexGaussianMeasure_zero
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (properComplexGaussianMeasure 0 C₁) P)
    (hY : HasLaw Y (properComplexGaussianMeasure 0 C₂) P)
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    HasLaw (X + Y) (properComplexGaussianMeasure 0 (C₁ + C₂)) P := by
  simpa only [zero_add] using hXY.hasLaw_add_properComplexGaussianMeasure hX hY hC₁ hC₂

end ConvolutionAndBinarySum

section FamilySum

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype κ] [DecidableEq κ]
  {X : ι → Ω → κ → ℂ} {m : ι → κ → ℂ} {C : ι → Matrix κ κ ℂ}

/-- A finite `Finset` sum of mutually independent random vectors with positive-semidefinite proper
complex Gaussian laws on `s` has law `properComplexGaussianMeasure (∑ i ∈ s, m i) (∑ i ∈ s, C i)`.
Handles `s = ∅` cleanly without nonemptiness assumptions. -/
theorem iIndepFun.hasLaw_finset_sum_properComplexGaussianMeasure
    (hindep : iIndepFun X P) (s : Finset ι)
    (hX : ∀ i ∈ s, HasLaw (X i) (properComplexGaussianMeasure (m i) (C i)) P)
    (hC : ∀ i ∈ s, (C i).PosSemidef) :
    HasLaw (∑ i ∈ s, X i)
      (properComplexGaussianMeasure (∑ i ∈ s, m i) (∑ i ∈ s, C i)) P := by
  classical
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmem : ∀ i : s, AEMeasurable (X i.val) P := fun i ↦ (hX i.val i.property).aemeasurable
  have hindep_s : iIndepFun (fun i : s ↦ X i.val) P :=
    hindep.precomp Subtype.coe_injective
  have hrec : ∀ t : Finset s,
      HasLaw (∑ i ∈ t, X i.val)
        (properComplexGaussianMeasure (∑ i ∈ t, m i.val) (∑ i ∈ t, C i.val)) P := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, properComplexGaussianMeasure_zero]
      exact hasLaw_dirac_of_ae_eq (ae_of_all P fun _ ↦ rfl)
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_ind : IndepFun (X a.val) (∑ i ∈ t, X i.val) P := by
        have h1 := (PaperLib.ProbabilityTheory.indepFun_finset_sum_of_notMem hindep_s hmem ha).symm
        have hsum_eq : (fun ω ↦ ∑ i ∈ t, X i.val ω) = ∑ i ∈ t, X i.val := by
          ext ω k
          simp [Finset.sum_apply]
        rwa [hsum_eq] at h1
      have hC_sum : (∑ i ∈ t, C i.val).PosSemidef :=
        Matrix.posSemidef_sum t fun i _ ↦ hC i.val i.property
      exact ha_ind.hasLaw_add_properComplexGaussianMeasure (hX a.val a.property) ih
          (hC a.val a.property) hC_sum
  have hsumX : (∑ i ∈ s.attach, X i.val) = ∑ i ∈ s, X i := by
    ext ω k
    simp only [Finset.sum_apply]
    exact Finset.sum_attach s (fun i ↦ X i ω k)
  have hsumm : (∑ i ∈ s.attach, m i.val) = ∑ i ∈ s, m i := by
    ext k
    simp only [Finset.sum_apply]
    exact Finset.sum_attach s (fun i ↦ m i k)
  have hsumC : (∑ i ∈ s.attach, C i.val) = ∑ i ∈ s, C i := by
    ext i j
    simp only [Matrix.sum_apply]
    exact Finset.sum_attach s (fun a ↦ C a i j)
  simpa only [hsumX, hsumm, hsumC] using hrec s.attach

/-- Zero-mean specialization of `iIndepFun.hasLaw_finset_sum_properComplexGaussianMeasure`. -/
theorem iIndepFun.hasLaw_finset_sum_properComplexGaussianMeasure_zero
    (hindep : iIndepFun X P) (s : Finset ι)
    (hX : ∀ i ∈ s, HasLaw (X i) (properComplexGaussianMeasure 0 (C i)) P)
    (hC : ∀ i ∈ s, (C i).PosSemidef) :
    HasLaw (∑ i ∈ s, X i) (properComplexGaussianMeasure 0 (∑ i ∈ s, C i)) P := by
  simpa only [Finset.sum_const_zero] using
    hindep.hasLaw_finset_sum_properComplexGaussianMeasure s hX hC

/-- A full finite `[Fintype ι]` sum of mutually independent random vectors with
positive-semidefinite proper complex Gaussian laws has law
`properComplexGaussianMeasure (∑ i, m i) (∑ i, C i)`.
Handles `[IsEmpty ι]` and `[IsEmpty κ]` cleanly. -/
theorem iIndepFun.hasLaw_sum_properComplexGaussianMeasure [Fintype ι]
    (hindep : iIndepFun X P)
    (hX : ∀ i : ι, HasLaw (X i) (properComplexGaussianMeasure (m i) (C i)) P)
    (hC : ∀ i : ι, (C i).PosSemidef) :
    HasLaw (∑ i : ι, X i)
      (properComplexGaussianMeasure (∑ i : ι, m i) (∑ i : ι, C i)) P :=
  hindep.hasLaw_finset_sum_properComplexGaussianMeasure Finset.univ
    (fun i _ ↦ hX i) (fun i _ ↦ hC i)

/-- Zero-mean specialization of `iIndepFun.hasLaw_sum_properComplexGaussianMeasure`. -/
theorem iIndepFun.hasLaw_sum_properComplexGaussianMeasure_zero [Fintype ι]
    (hindep : iIndepFun X P)
    (hX : ∀ i : ι, HasLaw (X i) (properComplexGaussianMeasure 0 (C i)) P)
    (hC : ∀ i : ι, (C i).PosSemidef) :
    HasLaw (∑ i : ι, X i) (properComplexGaussianMeasure 0 (∑ i : ι, C i)) P := by
  simpa only [Finset.sum_const_zero] using
    hindep.hasLaw_sum_properComplexGaussianMeasure hX hC

end FamilySum

section Witnesses

/-- Non-vacuity witness on `(Fin 1 → ℂ) × (Fin 1 → ℂ)`: independent standard proper complex
Gaussian projections add to a centered proper complex Gaussian with covariance `2 • 1`. -/
theorem exists_indepFun_hasLaw_add_properComplexGaussianMeasure :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → Fin 1 → ℂ),
      IndepFun X Y P ∧
      HasLaw X (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) P ∧
      HasLaw Y (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) P ∧
      HasLaw (X + Y)
        (properComplexGaussianMeasure 0 ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P := by
  let μ : Measure (Fin 1 → ℂ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let P : Measure ((Fin 1 → ℂ) × (Fin 1 → ℂ)) := μ.prod μ
  have hfst : HasLaw Prod.fst μ P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hsnd : HasLaw Prod.snd μ P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hind : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id
  refine ⟨_, inferInstance, P, inferInstance, Prod.fst, Prod.snd, hind, hfst, hsnd, ?_⟩
  have hsum := hind.hasLaw_add_properComplexGaussianMeasure_zero hfst hsnd
    Matrix.PosSemidef.one Matrix.PosSemidef.one
  simpa [two_smul] using hsum

/-- Sharpness witness: dropping independence allows `X + X` (with identical $\mathcal{CN}(0, I_1)$
marginals) to have covariance `4 • 1` instead of `2 • 1`. -/
theorem exists_correlated_add_ne_properComplexGaussianMeasure :
    HasLaw (id : (Fin 1 → ℂ) → Fin 1 → ℂ)
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
      ¬ HasLaw ((id : (Fin 1 → ℂ) → Fin 1 → ℂ) + id)
        (properComplexGaussianMeasure 0 ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
        (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  let P : Measure (Fin 1 → ℂ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let X : (Fin 1 → ℂ) → Fin 1 → ℂ := id
  change HasLaw X (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) P ∧
    ¬ HasLaw (X + X)
      (properComplexGaussianMeasure 0 ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P
  refine ⟨⟨measurable_id.aemeasurable, Measure.map_id⟩, fun hlaw ↦ ?_⟩
  have h2X : X + X = fun z ↦ ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ z + 0 := by
    ext z i
    simp [X, two_smul, Matrix.add_mulVec]
  have htrue :
      HasLaw (X + X)
        (properComplexGaussianMeasure 0 ((4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P := by
    rw [h2X]
    have hmap := TauCeti.Probability.map_affine_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) Matrix.PosSemidef.one ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0
    have hcov : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        (1 : Matrix (Fin 1) (Fin 1) ℂ) *
        ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ =
          (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp [Matrix.conjTranspose_smul, smul_smul]
      norm_num
    rw [Matrix.mulVec_zero, add_zero, hcov] at hmap
    exact ⟨by fun_prop, by simpa [P] using hmap⟩
  have hmeas_eq := htrue.map_eq.symm.trans hlaw.map_eq
  have h4 := congrArg (fun ν : Measure (Fin 1 → ℂ) ↦ (∫ z, ‖z 0‖ ^ 2 ∂ν)) hmeas_eq
  have hi4 :
      ∫ z, ‖z 0‖ ^ 2 ∂properComplexGaussianMeasure 0
          ((4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 4 := by
    have hpsd : ((4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
      have heq : (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
          (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; simp
      rw [heq]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    simpa using
      TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hpsd 0
  have hi2 :
      ∫ z, ‖z 0‖ ^ 2 ∂properComplexGaussianMeasure 0
          ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 2 := by
    have hpsd : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
      have heq : (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
          (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        ext i j; simp
      rw [heq]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    simpa using
      TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hpsd 0
  rw [hi4, hi2] at h4
  norm_num at h4

/-- Sharpness witness: dropping Hermitian positive semidefiniteness allows `C₁ = -1` (whose
totalized measure collapses to `dirac 0`) and `C₂ = 1` to sum to `CN(0, 1)` rather than
`dirac 0 = CN(0, (-1) + 1)`. -/
theorem exists_not_posSemidef_indepFun_add_ne_properComplexGaussianMeasure :
    IndepFun Prod.fst Prod.snd
      ((properComplexGaussianMeasure 0 (-1 : Matrix (Fin 1) (Fin 1) ℂ)).prod
        (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))) ∧
      HasLaw Prod.fst (properComplexGaussianMeasure 0 (-1 : Matrix (Fin 1) (Fin 1) ℂ))
        ((properComplexGaussianMeasure 0 (-1 : Matrix (Fin 1) (Fin 1) ℂ)).prod
          (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))) ∧
      HasLaw Prod.snd (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))
        ((properComplexGaussianMeasure 0 (-1 : Matrix (Fin 1) (Fin 1) ℂ)).prod
          (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))) ∧
      ¬ HasLaw (Prod.fst + Prod.snd)
        (properComplexGaussianMeasure 0 ((-1 : Matrix (Fin 1) (Fin 1) ℂ) + 1))
        ((properComplexGaussianMeasure 0 (-1 : Matrix (Fin 1) (Fin 1) ℂ)).prod
          (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))) := by
  let μ₁ : Measure (Fin 1 → ℂ) := properComplexGaussianMeasure 0 (-1 : Matrix (Fin 1) (Fin 1) ℂ)
  let μ₂ : Measure (Fin 1 → ℂ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
  let P := μ₁.prod μ₂
  change IndepFun Prod.fst Prod.snd P ∧
    HasLaw Prod.fst μ₁ P ∧
    HasLaw Prod.snd μ₂ P ∧
    ¬ HasLaw (Prod.fst + Prod.snd) (properComplexGaussianMeasure 0 ((-1) + 1)) P
  have hfst : HasLaw Prod.fst μ₁ P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hsnd : HasLaw Prod.snd μ₂ P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hind : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id
  refine ⟨hind, hfst, hsnd, fun hlaw ↦ ?_⟩
  have hnot : ¬ (-1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef := fun h ↦ by
    have h0 := h.diag_nonneg (i := 0)
    simp only [Matrix.neg_apply, Matrix.one_apply_eq, Complex.nonneg_iff, Complex.neg_re,
      Complex.one_re] at h0
    linarith
  have hμ₁ : μ₁ = Measure.dirac 0 := properComplexGaussianMeasure_of_not_posSemidef 0 hnot
  have hadd : (μ₁ ∗ μ₂) = μ₂ := by
    simp [hμ₁, Measure.dirac_conv]
  have hlaw_conv : HasLaw (Prod.fst + Prod.snd) (μ₁ ∗ μ₂) P :=
    hind.hasLaw_add hfst hsnd
  have hmeas_eq : μ₂ = properComplexGaussianMeasure 0 ((-1) + 1) := by
    rw [← hadd, ← hlaw_conv.map_eq, hlaw.map_eq]
  rw [neg_add_cancel, properComplexGaussianMeasure_zero] at hmeas_eq
  have hmom := congrArg (fun ν : Measure (Fin 1 → ℂ) ↦ ∫ z, ‖z 0‖ ^ 2 ∂ν) hmeas_eq
  have hi2 : ∫ z, ‖z 0‖ ^ 2 ∂μ₂ = 1 := by
    simpa using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin 1 → ℂ) Matrix.PosSemidef.one 0
  have hi0 : ∫ z, ‖z 0‖ ^ 2 ∂(Measure.dirac (0 : Fin 1 → ℂ)) = 0 := by
    simp
  rw [hi2, hi0] at hmom
  norm_num at hmom

end Witnesses

end ProbabilityTheory
