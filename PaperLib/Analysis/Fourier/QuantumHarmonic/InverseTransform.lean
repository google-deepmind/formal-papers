module

public import PaperLib.Analysis.Fourier.QuantumHarmonic.Plancherel
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SigmaCompact
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext
import TauCeti.MeasureTheory.Measure.Regular

/-!
# $L^1$ Inverse Quantum Fourier Transform: Compactness and Injectivity

Operator-valued inverse quantum Fourier transform
$\mathcal{F}_U^{-1} : L^1(\widehat{G}, \nu_U) \to \mathcal{B}(H)$ for a strongly continuous,
topologically irreducible, square-integrable unitary projective representation $U$ of a locally
compact Hausdorff abelian group $G$ with regular Haar measure $\mu$ on an arbitrary complex Hilbert
space $H$ and Heisenberg multiplier $m$, where $\nu_U = (\Phi_\sigma)_*(d_U\mu)$ is the canonical
Plancherel--Weyl dual Haar measure on $\widehat{G}$.

## Main declarations

* `QuantumHarmonic.invQuantumFourier_congr_ae`, `QuantumHarmonic.invQuantumFourier_zero`,
  `QuantumHarmonic.invQuantumFourier_add`, `QuantumHarmonic.invQuantumFourier_neg`,
  `QuantumHarmonic.invQuantumFourier_sub`, `QuantumHarmonic.invQuantumFourier_smul`,
  `QuantumHarmonic.inner_invQuantumFourier_left`, `QuantumHarmonic.inner_invQuantumFourier_right`:
  linearity, almost-everywhere congruence, and weak matrix-coefficient pairings for
  `invQuantumFourier`.
* `QuantumHarmonic.invQuantumFourierL1`, `QuantumHarmonic.invQuantumFourierL1_toLp`,
  `QuantumHarmonic.norm_invQuantumFourierL1_le`,
  `QuantumHarmonic.norm_invQuantumFourierL1_apply_le`: the continuous linear contraction
  $\mathcal{F}_U^{-1} : L^1(\widehat{G}, \nu_U) \toL[\mathbb{C}] (H \toL[\mathbb{C}] H)$.
* `QuantumHarmonic.isCompactOperator_invQuantumFourier`,
  `QuantumHarmonic.isCompactOperator_invQuantumFourierL1`: **Compactness of the $L^1$ Inverse
  Quantum Fourier Transform**: $\mathcal{F}_U^{-1}(f) \in \mathcal{K}(H)$ for every
  $f \in L^1(\widehat{G}, \nu_U)$.
* `QuantumHarmonic.invQuantumFourierL1_injective`, `QuantumHarmonic.invQuantumFourierL1_eq_iff`,
  `QuantumHarmonic.ae_eq_of_invQuantumFourier_eq`: **Injectivity of the $L^1$ Inverse Quantum
  Fourier Transform**: $\mathcal{F}_U^{-1}$ is injective on $L^1(\widehat{G}, \nu_U)$.

## References

* Yaogan Mensah, *Spectral Barron spaces arising from quantum harmonic analysis*,
  arXiv:2509.14676 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open TauCeti (IsSchatten SchattenEnd SchattenSpace)
open scoped BigOperators BoundedContinuousFunction ENNReal InnerProductSpace NNReal Pointwise
  QuantumHarmonic

namespace QuantumHarmonic

/-! ### Linearity, Pairings, and Continuous $L^1$ Inverse Transform -/

section InverseBochnerAPI

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Almost-everywhere congruence of `invQuantumFourier`. -/
theorem invQuantumFourier_congr_ae {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f g : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq))
    (hg : Integrable g (hm.plancherelMeasure hirr hsq))
    (hfg : f =ᵐ[hm.plancherelMeasure hirr hsq] g) :
    invQuantumFourier hm hirr hsq f hf = invQuantumFourier hm hirr hsq g hg := by
  ext η
  simp only [invQuantumFourier_apply]
  refine integral_congr_ae (hfg.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ]

/-- Zero evaluation of `invQuantumFourier`. -/
@[simp]
theorem invQuantumFourier_zero {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) :
    invQuantumFourier hm hirr hsq 0 (integrable_zero _ _ _) = 0 := by
  ext η
  simp [invQuantumFourier_apply]

/-- Additivity of `invQuantumFourier` in the integrable symbol `f`. -/
theorem invQuantumFourier_add {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f g : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq))
    (hg : Integrable g (hm.plancherelMeasure hirr hsq)) :
    invQuantumFourier hm hirr hsq (f + g) (hf.add hg) =
      invQuantumFourier hm hirr hsq f hf + invQuantumFourier hm hirr hsq g hg := by
  ext η
  simp only [invQuantumFourier_apply, Pi.add_apply, add_smul, add_apply]
  exact integral_add (integrable_smul_dualOp_apply hm hirr hsq hf η)
    (integrable_smul_dualOp_apply hm hirr hsq hg η)

/-- Negation of `invQuantumFourier` in the integrable symbol `f`. -/
theorem invQuantumFourier_neg {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq)) :
    invQuantumFourier hm hirr hsq (-f) hf.neg = -invQuantumFourier hm hirr hsq f hf := by
  ext η
  simp only [invQuantumFourier_apply, Pi.neg_apply, neg_smul, neg_apply]
  exact integral_neg _

/-- Subtraction of `invQuantumFourier` in the integrable symbol `f`. -/
theorem invQuantumFourier_sub {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f g : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq))
    (hg : Integrable g (hm.plancherelMeasure hirr hsq)) :
    invQuantumFourier hm hirr hsq (f - g) (hf.sub hg) =
      invQuantumFourier hm hirr hsq f hf - invQuantumFourier hm hirr hsq g hg := by
  ext η
  simp only [invQuantumFourier_apply, Pi.sub_apply, sub_smul, sub_apply]
  exact integral_sub (integrable_smul_dualOp_apply hm hirr hsq hf η)
    (integrable_smul_dualOp_apply hm hirr hsq hg η)

/-- Scalar homogeneity of `invQuantumFourier` in the integrable symbol `f`. -/
theorem invQuantumFourier_smul {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (c : ℂ) {f : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq)) :
    invQuantumFourier hm hirr hsq (c • f) (hf.smul c) =
      c • invQuantumFourier hm hirr hsq f hf := by
  ext η
  simp only [invQuantumFourier_apply, Pi.smul_apply, smul_eq_mul, mul_smul, smul_apply]
  exact integral_smul c (fun ξ ↦ f ξ • hm.dualOp ξ η)

/-- Right inner-product pairing of `invQuantumFourier`:
$\langle y, \mathcal{F}_U^{-1}(f) x \rangle = \int_{\widehat{G}} f(\xi) \langle y, U_\xi x
\rangle\,d\nu_U(\xi)$. -/
theorem inner_invQuantumFourier_right {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq)) (y x : H) :
    ⟪y, invQuantumFourier hm hirr hsq f hf x⟫_ℂ =
      ∫ ξ, f ξ * ⟪y, hm.dualOp ξ x⟫_ℂ ∂(hm.plancherelMeasure hirr hsq) := by
  rw [invQuantumFourier_apply]
  have hcomm :=
    (innerSL ℂ y).integral_comp_comm (integrable_smul_dualOp_apply hm hirr hsq hf x)
  change ∫ ξ, ⟪y, f ξ • hm.dualOp ξ x⟫_ℂ ∂(hm.plancherelMeasure hirr hsq) =
    ⟪y, ∫ ξ, f ξ • hm.dualOp ξ x ∂(hm.plancherelMeasure hirr hsq)⟫_ℂ at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  exact inner_smul_right y (hm.dualOp ξ x) (f ξ)

/-- Left inner-product pairing of `invQuantumFourier`:
$\langle \mathcal{F}_U^{-1}(f) x, y \rangle = \int_{\widehat{G}} \overline{f(\xi)}
\langle U_\xi x, y \rangle\,d\nu_U(\xi)$. -/
theorem inner_invQuantumFourier_left {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq)) (x y : H) :
    ⟪invQuantumFourier hm hirr hsq f hf x, y⟫_ℂ =
      ∫ ξ, star (f ξ) * ⟪hm.dualOp ξ x, y⟫_ℂ ∂(hm.plancherelMeasure hirr hsq) := by
  rw [← inner_conj_symm (invQuantumFourier hm hirr hsq f hf x) y,
    inner_invQuantumFourier_right hm hirr hsq hf y x, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [map_mul, RCLike.star_def, inner_conj_symm]

/-- The **inverse quantum Fourier transform** lifted as a bounded linear contraction
$\mathcal{F}_U^{-1} : L^1(\widehat{G}, \nu_U) \toL[\mathbb{C}] (H \toL[\mathbb{C}] H)$. -/
def invQuantumFourierL1 {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) :
    Lp ℂ 1 (hm.plancherelMeasure hirr hsq) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ invQuantumFourier hm hirr hsq (f : PontryaginDual G → ℂ)
        (L1.integrable_coeFn f)
      map_add' := fun f₁ f₂ ↦ by
        rw [← invQuantumFourier_add hm hirr hsq (L1.integrable_coeFn f₁) (L1.integrable_coeFn f₂)]
        exact invQuantumFourier_congr_ae hm hirr hsq _ _ (Lp.coeFn_add f₁ f₂)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← invQuantumFourier_smul hm hirr hsq c (L1.integrable_coeFn f)]
        exact invQuantumFourier_congr_ae hm hirr hsq _ _ (Lp.coeFn_smul c f) }
    1
    fun f ↦ by
      rw [one_mul]
      calc ‖invQuantumFourier hm hirr hsq (f : PontryaginDual G → ℂ) (L1.integrable_coeFn f)‖
          ≤ ∫ ξ, ‖(f : PontryaginDual G → ℂ) ξ‖ ∂(hm.plancherelMeasure hirr hsq) :=
            norm_invQuantumFourier_le hm hirr hsq _ _
        _ = ‖f‖ := (L1.norm_eq_integral_norm f).symm

/-- Definitional unfolding of `invQuantumFourierL1`. -/
theorem invQuantumFourierL1_def {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) :
    (invQuantumFourierL1 hm hirr hsq : Lp ℂ 1 (hm.plancherelMeasure hirr hsq) → (H →L[ℂ] H)) =
      fun (f : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)) ↦
        invQuantumFourier hm hirr hsq (f : PontryaginDual G → ℂ) (L1.integrable_coeFn f) := by rfl

/-- Pointwise evaluation of `invQuantumFourierL1`. -/
@[simp, grind =]
theorem invQuantumFourierL1_apply {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (f : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)) :
    invQuantumFourierL1 hm hirr hsq f =
      invQuantumFourier hm hirr hsq (f : PontryaginDual G → ℂ) (L1.integrable_coeFn f) := by rfl

/-- Evaluation of `invQuantumFourierL1` on `MemLp.toLp f`. -/
theorem invQuantumFourierL1_toLp {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq)) :
    invQuantumFourierL1 hm hirr hsq ((memLp_one_iff_integrable.mpr hf).toLp f) =
      invQuantumFourier hm hirr hsq f hf :=
  invQuantumFourier_congr_ae hm hirr hsq _ _ (memLp_one_iff_integrable.mpr hf).coeFn_toLp

/-- Operator-norm bound `‖invQuantumFourierL1 hm hirr hsq‖ ≤ 1`. -/
theorem norm_invQuantumFourierL1_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) :
    ‖invQuantumFourierL1 hm hirr hsq‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Norm bound `‖invQuantumFourierL1 hm hirr hsq f‖ ≤ ‖f‖` for every `f : Lp ℂ 1 ν_U`. -/
theorem norm_invQuantumFourierL1_apply_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (f : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)) :
    ‖invQuantumFourierL1 hm hirr hsq f‖ ≤ ‖f‖ := by
  rw [invQuantumFourierL1_apply]
  calc ‖invQuantumFourier hm hirr hsq (f : PontryaginDual G → ℂ) (L1.integrable_coeFn f)‖
      ≤ ∫ ξ, ‖(f : PontryaginDual G → ℂ) ξ‖ ∂(hm.plancherelMeasure hirr hsq) :=
        norm_invQuantumFourier_le hm hirr hsq _ _
    _ = ‖f‖ := (L1.norm_eq_integral_norm f).symm

end InverseBochnerAPI

/-! ### Compactness of the $L^1$ Inverse Quantum Fourier Transform -/

section Compactness

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

private lemma isCompactOperator_invQuantumFourier_of_memLp_two
    {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ)
    {f : PontryaginDual G → ℂ} (hf : Integrable f (hm.plancherelMeasure hirr hsq))
    (hf2 : MemLp f 2 (hm.plancherelMeasure hirr hsq)) :
    IsCompactOperator (invQuantumFourier hm hirr hsq f hf) := by
  let T : SchattenEnd ℂ H 2 one_le_two := (quantumFourierPlancherel hm hirr hsq).symm (hf2.toLp f)
  have hTf : (quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ) =ᵐ[
      hm.plancherelMeasure hirr hsq] f := by
    have hT_eq : quantumFourierPlancherel hm hirr hsq T = hf2.toLp f :=
      (quantumFourierPlancherel hm hirr hsq).apply_symm_apply (hf2.toLp f)
    rw [hT_eq]
    exact hf2.coeFn_toLp
  rw [← eq_invQuantumFourier_of_ae_eq hm hirr hsq T hf hTf]
  exact TauCeti.isCompactOperator_of_gauge_schatten_lt_top one_le_two <| by
    simpa [TauCeti.OperatorIdealFamily.operatorGauge_apply] using
      TauCeti.OperatorGauge.mem_finiteSubmodule.mp T.mem_finiteSubmodule

/-- **Compactness of the $L^1$ Inverse Quantum Fourier Transform** (Fulsche and Galke,
*J. Fourier Anal. Appl.* **31** (2025), paper 13, Prop. 6.26): for every
$f \in L^1(\widehat{G}, \nu_U)$, $\mathcal{F}_U^{-1}(f)$ is a compact operator on `H`. -/
theorem isCompactOperator_invQuantumFourier {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq)) :
    IsCompactOperator (invQuantumFourier hm hirr hsq f hf) := by
  let ν := hm.plancherelMeasure hirr hsq
  let f₀ : PontryaginDual G → ℂ := hf.aestronglyMeasurable.mk f
  have hf₀_ae : f =ᵐ[ν] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀ : Integrable f₀ ν := hf.congr hf₀_ae
  rw [invQuantumFourier_congr_ae hm hirr hsq hf hf₀ hf₀_ae]
  let g : ℕ → PontryaginDual G → ℂ := fun n ξ ↦ if ‖f₀ ξ‖ ≤ (n : ℝ) then f₀ ξ else 0
  have hg_meas : ∀ n : ℕ, StronglyMeasurable (g n) := fun n ↦
    hf₀_meas.piecewise (hf₀_meas.norm.measurable measurableSet_Iic) stronglyMeasurable_zero
  have hg_int : ∀ n : ℕ, Integrable (g n) ν := fun n ↦
    hf₀.norm.mono' (hg_meas n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        dsimp only [g]
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _)
  have hg_l2 : ∀ n : ℕ, MemLp (g n) 2 ν := fun n ↦ by
    refine (memLp_two_iff_integrable_sq_norm (hg_meas n).aestronglyMeasurable).mpr ?_
    refine (hf₀.norm.const_mul (n : ℝ)).mono' ((hg_meas n).aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    dsimp only [g]
    split_ifs with hξ
    · exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
    · simp only [norm_zero, mul_zero]; positivity
  have htend_l1 : Tendsto (fun n : ℕ ↦ ∫ ξ, ‖f₀ ξ - g n ξ‖ ∂ν) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖f₀ ξ‖)
      (fun n ↦ (hf₀_meas.sub (hg_meas n)).aestronglyMeasurable.norm) hf₀.norm
      (fun n ↦ Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), Pi.sub_apply]
        dsimp only [g]; split_ifs <;> simp)
      (Filter.Eventually.of_forall fun ξ ↦ tendsto_const_nhds.congr' <|
        (eventually_ge_atTop ⌈‖f₀ ξ‖⌉₊).mono fun n hn ↦ by
          dsimp only [g, Pi.sub_apply]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) h,
            sub_self, norm_zero])
    rwa [integral_zero] at ht
  have htend_op : Tendsto (fun n : ℕ ↦ invQuantumFourier hm hirr hsq (g n) (hg_int n)) atTop
      (𝓝 (invQuantumFourier hm hirr hsq f₀ hf₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine (htend_l1.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_
    rw [dist_eq_norm, show invQuantumFourier hm hirr hsq (g n) (hg_int n) -
        invQuantumFourier hm hirr hsq f₀ hf₀ =
        -(invQuantumFourier hm hirr hsq (f₀ - g n) (hf₀.sub (hg_int n))) by
          rw [invQuantumFourier_sub hm hirr hsq hf₀ (hg_int n), neg_sub],
      norm_neg]
    exact (norm_invQuantumFourier_le hm hirr hsq _ _).trans_lt hn
  exact isCompactOperator_of_tendsto htend_op (Filter.Eventually.of_forall fun n ↦
    isCompactOperator_invQuantumFourier_of_memLp_two hm hirr hsq (hg_int n) (hg_l2 n))

/-- Compactness of `invQuantumFourierL1 hm hirr hsq f` for every
`f : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)`. -/
theorem isCompactOperator_invQuantumFourierL1 {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (f : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)) :
    IsCompactOperator (invQuantumFourierL1 hm hirr hsq f) := by
  rw [invQuantumFourierL1_apply]
  exact isCompactOperator_invQuantumFourier hm hirr hsq (L1.integrable_coeFn f)

end Compactness

/-! ### Point-Separating Evaluation Characters and Radon Uniqueness on $\widehat{G}$ -/

section EvalChar

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private def evalBcf (y : G) : PontryaginDual G →ᵇ ℂ where
  toFun ξ := (ContinuousMonoidHom.toContinuousMap ξ y : ℂ)
  continuous_toFun :=
    continuous_subtypeVal.comp ((continuous_eval_const y).comp continuous_induced_dom)
  map_bounded' := ⟨2, fun ξ₁ ξ₂ ↦ by
    calc dist (ξ₁ y : ℂ) (ξ₂ y : ℂ) ≤ ‖(ξ₁ y : ℂ)‖ + ‖(ξ₂ y : ℂ)‖ := dist_le_norm_add_norm _ _
      _ = 1 + 1 := by simp
      _ = 2 := by norm_num⟩

omit [IsTopologicalGroup G] in
@[simp]
private lemma evalBcf_apply (y : G) (ξ : PontryaginDual G) : evalBcf y ξ = (ξ y : ℂ) := by
  unfold evalBcf
  rfl

omit [IsTopologicalGroup G] in
private lemma evalBcf_one : evalBcf (1 : G) = 1 := by
  ext ξ
  simp [evalBcf_apply]

omit [IsTopologicalGroup G] in
private lemma evalBcf_mul (y₁ y₂ : G) : evalBcf (y₁ * y₂) = evalBcf y₁ * evalBcf y₂ := by
  ext ξ
  simp [evalBcf_apply, map_mul]

omit [IsTopologicalGroup G] in
private lemma evalBcf_inv (y : G) : evalBcf y⁻¹ = star (evalBcf y) := by
  ext ξ
  simp only [evalBcf_apply, map_inv, BoundedContinuousFunction.star_apply, RCLike.star_def]
  exact Circle.coe_inv_eq_conj _

omit [IsTopologicalGroup G] in
private lemma submonoid_closure_range_evalBcf :
    (Submonoid.closure (Set.range (evalBcf (G := G))) : Set (PontryaginDual G →ᵇ ℂ)) =
      Set.range (evalBcf (G := G)) := by
  refine Subset.antisymm (fun x hx ↦ ?_) Submonoid.subset_closure
  induction hx using Submonoid.closure_induction with
  | mem y hy => exact hy
  | one => exact ⟨1, evalBcf_one⟩
  | mul a b _ _ ha hb =>
    obtain ⟨y₁, rfl⟩ := ha; obtain ⟨y₂, rfl⟩ := hb
    exact ⟨y₁ * y₂, evalBcf_mul y₁ y₂⟩

omit [IsTopologicalGroup G] in
private def evalCharStarSubalgebra :
    StarSubalgebra ℂ (PontryaginDual G →ᵇ ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (evalBcf (G := G)))
  star_mem' {a} ha := by
    have hspan := Algebra.adjoin_eq_span (R := ℂ) (s := Set.range (evalBcf (G := G)))
    rw [submonoid_closure_range_evalBcf] at hspan
    have hmem : a ∈ Submodule.span ℂ (Set.range (evalBcf (G := G))) := hspan ▸ ha
    clear ha
    change star a ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range (evalBcf (G := G))))
    rw [hspan]
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      rw [← evalBcf_inv]; exact Submodule.subset_span ⟨y⁻¹, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ (star c) hx

omit [IsTopologicalGroup G] in
private lemma separatesPoints_evalCharStarSubalgebra :
    ((evalCharStarSubalgebra (G := G)).map
      (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  intro ξ₁ ξ₂ hne
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hne
  refine ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℂ (evalBcf y), ?_, ?_⟩
  · exact ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℂ (evalBcf y),
      ⟨evalBcf y, Algebra.subset_adjoin ⟨y, rfl⟩, rfl⟩, rfl⟩
  · change evalBcf y ξ₁ ≠ evalBcf y ξ₂
    rw [evalBcf_apply, evalBcf_apply]
    exact Subtype.coe_ne_coe.mpr hy

private lemma innerRegular_withDensity_of_isFiniteMeasure {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α] {ν : Measure α} [ν.Regular]
    {w : α → ℝ≥0∞} (hw : AEMeasurable w ν) (hfin : ∫⁻ ξ, w ξ ∂ν < ∞) :
    (ν.withDensity w).InnerRegular := by
  let w₀ : α → ℝ≥0∞ := hw.mk w
  have hw₀_meas : Measurable w₀ := hw.measurable_mk
  have hw_ae : w =ᵐ[ν] w₀ := hw.ae_eq_mk
  have hP_eq : ν.withDensity w = ν.withDensity w₀ := withDensity_congr_ae hw_ae
  let P₀ : Measure α := ν.withDensity w₀
  have hfin₀ : ∫⁻ ξ, w₀ ξ ∂ν < ∞ := by rwa [← lintegral_congr_ae hw_ae]
  have hIR_ν := Measure.InnerRegularCompactLTTop.innerRegular (μ := ν)
  rw [hP_eq]
  refine ⟨fun U hU r hr ↦ ?_⟩
  let E : ℕ → Set α := fun n ↦ {ξ | ((n + 1 : ℝ≥0∞))⁻¹ ≤ w₀ ξ}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun _ ↦ measurableSet_le measurable_const hw₀_meas
  have hE_mono : Monotone fun n ↦ U ∩ E n := fun _ _ hmn ↦
    Set.inter_subset_inter_right _ fun ξ (hξ : _ ≤ w₀ ξ) ↦
      (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans hξ
  have hP₀_union : P₀ (⋃ n : ℕ, U ∩ E n) = P₀ U := by
    have hunion : (⋃ n : ℕ, U ∩ E n) = U ∩ {ξ | 0 < w₀ ξ} := by
      rw [← Set.inter_iUnion]
      congr 1
      ext ξ
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
      constructor
      · rintro ⟨n, hn⟩
        exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (by simp)) hn
      · intro hpos
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
        exact ⟨n, (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le⟩
    rw [hunion]
    have hpos_meas : MeasurableSet {ξ | (0 : ℝ≥0∞) < w₀ ξ} :=
      measurableSet_lt measurable_const hw₀_meas
    have hsplit := measure_inter_add_sdiff U hpos_meas (μ := P₀)
    have hdiff_zero : P₀ (U \ {ξ | (0 : ℝ≥0∞) < w₀ ξ}) = 0 := by
      rw [withDensity_apply _ (hU.diff hpos_meas),
        setLIntegral_eq_zero_iff (hU.diff hpos_meas) hw₀_meas]
      exact Filter.Eventually.of_forall fun ξ hξ ↦ nonpos_iff_eq_zero.mp (not_lt.mp hξ.2)
    rw [← hsplit, hdiff_zero, add_zero]
  have htend := tendsto_measure_iUnion_atTop (μ := P₀) (s := fun n : ℕ ↦ U ∩ E n) hE_mono
  rw [hP₀_union] at htend
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).1 r hr).exists
  let V : Set α := U ∩ E n
  have hV_meas : MeasurableSet V := hU.inter (hE_meas n)
  have hV_fin : ν V ≠ ∞ := by
    have hle : ((n + 1 : ℝ≥0∞))⁻¹ * ν V ≤ ∫⁻ ξ, w₀ ξ ∂ν := by
      calc ((n + 1 : ℝ≥0∞))⁻¹ * ν V
          = ∫⁻ _ in V, ((n + 1 : ℝ≥0∞))⁻¹ ∂ν := by rw [setLIntegral_const]
        _ ≤ ∫⁻ ξ in V, w₀ ξ ∂ν := setLIntegral_mono' hV_meas fun _ hξ ↦ hξ.2
        _ ≤ ∫⁻ ξ, w₀ ξ ∂ν := setLIntegral_le_lintegral _ _
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (by simp))] at hle
    exact not_lt_of_ge hle hfin₀
  let νV : Measure α := ν.restrict V
  let PV : Measure α := P₀.restrict V
  have : IsFiniteMeasure νV := ⟨by rw [Measure.restrict_apply_univ]; exact hV_fin.lt_top⟩
  have : IsFiniteMeasure PV :=
    ⟨by
      rw [Measure.restrict_apply_univ, withDensity_apply _ hV_meas]
      exact (setLIntegral_le_lintegral _ _).trans_lt hfin₀⟩
  have hIR_νV : νV.InnerRegular := by
    refine ⟨fun A hA r' hr' ↦ ?_⟩
    rw [Measure.restrict_apply hA] at hr'
    have hAV_fin : ν (A ∩ V) ≠ ∞ :=
      ((measure_mono Set.inter_subset_right).trans_lt hV_fin.lt_top).ne
    obtain ⟨K, hKAV, hK, hrK⟩ := hIR_ν ⟨hA.inter hV_meas, hAV_fin⟩ r' hr'
    refine ⟨K, hKAV.trans Set.inter_subset_left, hK, ?_⟩
    rw [Measure.restrict_apply hK.measurableSet,
      Set.inter_eq_left.mpr (hKAV.trans Set.inter_subset_right)]
    exact hrK
  have hac : PV ≪ νV := (withDensity_absolutelyContinuous ν w₀).restrict V
  have hIR_PV := hac.innerRegularWRT hIR_νV.innerRegular
    (fun _ hK ↦ hK.measurableSet.nullMeasurableSet) (fun _ _ ↦ measure_ne_top νV _)
  have hr_PV : r < PV V := by
    dsimp only [PV]
    rw [Measure.restrict_apply_self]
    exact hn
  obtain ⟨K, hKV, hK, hrK⟩ := hIR_PV hV_meas r hr_PV
  rw [Measure.restrict_apply hK.measurableSet, Set.inter_eq_left.mpr hKV] at hrK
  exact ⟨K, hKV.trans Set.inter_subset_left, hK, hrK⟩

private lemma ae_eq_zero_of_forall_integral_eval_mul_eq_zero
    [LocallyCompactSpace G]
    {ν : Measure (PontryaginDual G)} [ν.Regular] {h : PontryaginDual G → ℂ}
    (hh : Integrable h ν) (horth : ∀ y : G, ∫ ξ, (ξ y : ℂ) * h ξ ∂ν = 0) :
    h =ᵐ[ν] 0 := by
  have hall_alg : ∀ f ∈ (evalCharStarSubalgebra (G := G)),
      ∫ ξ, (f : PontryaginDual G → ℂ) ξ * h ξ ∂ν = 0 := by
    intro f hf
    have hspan := Algebra.adjoin_eq_span (R := ℂ) (s := Set.range (evalBcf (G := G)))
    rw [submonoid_closure_range_evalBcf] at hspan
    have hmem : f ∈ Submodule.span ℂ (Set.range (evalBcf (G := G))) := hspan ▸ hf
    clear hf
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      simp only [evalBcf_apply]
      exact horth y
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      simp only [FunLike.coe_add, Pi.add_apply, add_mul]
      rw [integral_add
        (hh.bdd_mul x₁.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ x₁.norm_coe_le_norm ξ))
        (hh.bdd_mul x₂.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ x₂.norm_coe_le_norm ξ)),
        hx₁, hx₂, add_zero]
    | smul c x _ hx =>
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hx, mul_zero]
  have hall_conj : ∀ f ∈ (evalCharStarSubalgebra (G := G)),
      ∫ ξ, (f : PontryaginDual G → ℂ) ξ * star (h ξ) ∂ν = 0 := by
    intro f hf
    have h1 := hall_alg (star f) (star_mem hf)
    have h2 : ∫ ξ, starRingEnd ℂ ((f : PontryaginDual G → ℂ) ξ * starRingEnd ℂ (h ξ)) ∂ν = 0 := by
      simpa [mul_comm, RCLike.star_def] using h1
    rw [integral_conj] at h2
    exact (map_eq_zero (starRingEnd ℂ)).mp h2
  have hh_star : Integrable (fun ξ ↦ star (h ξ)) ν :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hh
  have hcomp_zero (u : PontryaginDual G → ℝ) (hu : Integrable u ν)
      (hu_orth : ∀ f ∈ (evalCharStarSubalgebra (G := G)),
        ∫ ξ, (f : PontryaginDual G → ℂ) ξ * (u ξ : ℂ) ∂ν = 0) :
      u =ᵐ[ν] 0 := by
    let up : PontryaginDual G → ℝ≥0 := fun ξ ↦ Real.toNNReal (max (u ξ) 0)
    let um : PontryaginDual G → ℝ≥0 := fun ξ ↦ Real.toNNReal (max (-u ξ) 0)
    have hup_meas : AEMeasurable up ν :=
      (hu.aemeasurable.sup aemeasurable_const).real_toNNReal
    have hum_meas : AEMeasurable um ν :=
      (hu.aemeasurable.neg.sup aemeasurable_const).real_toNNReal
    have hup_int : Integrable (fun ξ ↦ max (u ξ) 0) ν := hu.sup (integrable_zero _ _ ν)
    have hum_int : Integrable (fun ξ ↦ max (-u ξ) 0) ν := hu.neg.sup (integrable_zero _ _ ν)
    have hup_lt : ∫⁻ ξ, (up ξ : ℝ≥0∞) ∂ν < ∞ := by
      have hup_eq : (fun ξ ↦ (up ξ : ℝ≥0∞)) = fun ξ ↦ ENNReal.ofReal (max (u ξ) 0) :=
        funext fun ξ ↦ by
          dsimp only [up]
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (le_max_right _ _)]
      rw [hup_eq]
      exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)).mp
        hup_int.2
    have hum_lt : ∫⁻ ξ, (um ξ : ℝ≥0∞) ∂ν < ∞ := by
      have hum_eq : (fun ξ ↦ (um ξ : ℝ≥0∞)) = fun ξ ↦ ENNReal.ofReal (max (-u ξ) 0) :=
        funext fun ξ ↦ by
          dsimp only [um]
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (le_max_right _ _)]
      rw [hum_eq]
      exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)).mp
        hum_int.2
    let P : Measure (PontryaginDual G) := ν.withDensity fun ξ ↦ (up ξ : ℝ≥0∞)
    let P' : Measure (PontryaginDual G) := ν.withDensity fun ξ ↦ (um ξ : ℝ≥0∞)
    have hP_fin : IsFiniteMeasure P :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hup_lt⟩
    have hP'_fin : IsFiniteMeasure P' :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hum_lt⟩
    have hP_ir : P.InnerRegular :=
      innerRegular_withDensity_of_isFiniteMeasure hup_meas.coe_nnreal_ennreal hup_lt
    have hP'_ir : P'.InnerRegular :=
      innerRegular_withDensity_of_isFiniteMeasure hum_meas.coe_nnreal_ennreal hum_lt
    have hPP' : P = P' := by
      refine TauCeti.MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_innerRegular
        (separatesPoints_evalCharStarSubalgebra (G := G)) fun f hf ↦ ?_
      dsimp only [P, P']
      rw [integral_withDensity_eq_integral_smul₀ hup_meas,
        integral_withDensity_eq_integral_smul₀ hum_meas]
      have hsmul1 : ∀ ξ, up ξ • (f : PontryaginDual G → ℂ) ξ =
          (f : PontryaginDual G → ℂ) ξ * ((max (u ξ) 0 : ℝ) : ℂ) := fun ξ ↦ by
        rw [NNReal.smul_def, Real.coe_toNNReal _ (le_max_right _ _), Complex.real_smul, mul_comm]
      have hsmul2 : ∀ ξ, um ξ • (f : PontryaginDual G → ℂ) ξ =
          (f : PontryaginDual G → ℂ) ξ * ((max (-u ξ) 0 : ℝ) : ℂ) := fun ξ ↦ by
        rw [NNReal.smul_def, Real.coe_toNNReal _ (le_max_right _ _), Complex.real_smul, mul_comm]
      simp_rw [hsmul1, hsmul2]
      have hsub := hu_orth f hf
      have hdecomp : ∀ ξ, (f : PontryaginDual G → ℂ) ξ * (u ξ : ℂ) =
          (f : PontryaginDual G → ℂ) ξ * ((max (u ξ) 0 : ℝ) : ℂ) -
            (f : PontryaginDual G → ℂ) ξ * ((max (-u ξ) 0 : ℝ) : ℂ) := by
        intro ξ
        have hu_split : u ξ = max (u ξ) 0 - max (-u ξ) 0 := by
          rcases le_total 0 (u ξ) with h0 | h0
          · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
          · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
        conv_lhs => rw [hu_split]
        rw [Complex.ofReal_sub, mul_sub]
      rw [integral_congr_ae (Filter.Eventually.of_forall hdecomp)] at hsub
      have hi1 : Integrable (fun ξ ↦ (f : PontryaginDual G → ℂ) ξ * ((max (u ξ) 0 : ℝ) : ℂ)) ν :=
        (hup_int.ofReal).bdd_mul f.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ f.norm_coe_le_norm ξ)
      have hi2 : Integrable (fun ξ ↦ (f : PontryaginDual G → ℂ) ξ * ((max (-u ξ) 0 : ℝ) : ℂ)) ν :=
        (hum_int.ofReal).bdd_mul f.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ f.norm_coe_le_norm ξ)
      rw [integral_sub hi1 hi2] at hsub
      exact sub_eq_zero.mp hsub
    have hae_dens : (fun ξ ↦ (up ξ : ℝ≥0∞)) =ᵐ[ν] fun ξ ↦ (um ξ : ℝ≥0∞) :=
      (withDensity_eq_iff hup_meas.coe_nnreal_ennreal hum_meas.coe_nnreal_ennreal hup_lt.ne).mp hPP'
    filter_upwards [hae_dens] with ξ hξ
    have hreal : max (u ξ) 0 = max (-u ξ) 0 := by
      have := congrArg (fun x : ℝ≥0∞ ↦ (ENNReal.toNNReal x : ℝ)) hξ
      simpa [up, um, Real.coe_toNNReal _ (le_max_right _ _)] using this
    rcases le_total 0 (u ξ) with h0 | h0
    · simp only [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)] at hreal; exact hreal
    · simp only [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)] at hreal
      exact neg_eq_zero.mp hreal.symm
  have hre : (fun ξ ↦ (h ξ).re) =ᵐ[ν] 0 := by
    refine hcomp_zero (fun ξ ↦ (h ξ).re) hh.re fun f hf ↦ ?_
    have hsum : ∫ ξ, ((f : PontryaginDual G → ℂ) ξ * h ξ +
        (f : PontryaginDual G → ℂ) ξ * star (h ξ)) ∂ν = 0 := by
      rw [integral_add
        (hh.bdd_mul f.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ f.norm_coe_le_norm ξ))
        (hh_star.bdd_mul f.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ f.norm_coe_le_norm ξ)),
        hall_alg f hf, hall_conj f hf, add_zero]
    have hpt : ∀ ξ, (f : PontryaginDual G → ℂ) ξ * h ξ +
        (f : PontryaginDual G → ℂ) ξ * star (h ξ) =
        (2 : ℂ) * ((f : PontryaginDual G → ℂ) ξ * ((h ξ).re : ℂ)) := by
      intro ξ; rw [← mul_add, RCLike.star_def, Complex.add_conj]; push_cast; ring
    simp_rw [hpt, integral_const_mul] at hsum
    exact mul_eq_zero.mp hsum |>.resolve_left (by norm_num)
  have him : (fun ξ ↦ (h ξ).im) =ᵐ[ν] 0 := by
    refine hcomp_zero (fun ξ ↦ (h ξ).im) hh.im fun f hf ↦ ?_
    have hsub : ∫ ξ, ((f : PontryaginDual G → ℂ) ξ * h ξ -
        (f : PontryaginDual G → ℂ) ξ * star (h ξ)) ∂ν = 0 := by
      rw [integral_sub
        (hh.bdd_mul f.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ f.norm_coe_le_norm ξ))
        (hh_star.bdd_mul f.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ f.norm_coe_le_norm ξ)),
        hall_alg f hf, hall_conj f hf, sub_zero]
    have hpt : ∀ ξ, (f : PontryaginDual G → ℂ) ξ * h ξ -
        (f : PontryaginDual G → ℂ) ξ * star (h ξ) =
        (2 * Complex.I) * ((f : PontryaginDual G → ℂ) ξ * ((h ξ).im : ℂ)) := by
      intro ξ; rw [← mul_sub, RCLike.star_def, Complex.sub_conj]; push_cast; ring
    simp_rw [hpt, integral_const_mul] at hsub
    exact mul_eq_zero.mp hsub |>.resolve_left (by simp)
  filter_upwards [hre, him] with ξ hξ_re hξ_im
  exact Complex.ext hξ_re hξ_im

end EvalChar

/-! ### Injectivity of the $L^1$ Inverse Quantum Fourier Transform -/

section Injectivity

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- **Injectivity of the $L^1$ Inverse Quantum Fourier Transform** (Fulsche and Galke,
*J. Fourier Anal. Appl.* **31** (2025), paper 13, Prop. 3.14 and Cor. 6.25): the bounded linear
operator `invQuantumFourierL1 hm hirr hsq : Lp ℂ 1 ν_U →L[ℂ] (H →L[ℂ] H)` is injective. -/
theorem invQuantumFourierL1_injective {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) :
    Function.Injective (invQuantumFourierL1 hm hirr hsq) := by
  rw [injective_iff_map_eq_zero]
  intro f hf0
  let ν := hm.plancherelMeasure hirr hsq
  have hf_int : Integrable (f : PontryaginDual G → ℂ) ν := L1.integrable_coeFn f
  have hinner_zero : ∀ α β : H,
      ∫ ξ, star ⟪hm.dualOp ξ α, β⟫_ℂ * (f : PontryaginDual G → ℂ) ξ ∂ν = 0 := by
    intro α β
    have h0 : ⟪β, invQuantumFourier hm hirr hsq (f : PontryaginDual G → ℂ) hf_int α⟫_ℂ = 0 := by
      rw [← invQuantumFourierL1_apply, hf0, zero_apply, inner_zero_right]
    rw [inner_invQuantumFourier_right hm hirr hsq hf_int β α] at h0
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)) h0
    dsimp only
    rw [mul_comm, RCLike.star_def, inner_conj_symm]
  have hae_zero : ∀ α β : H,
      (fun ξ ↦ star ⟪hm.dualOp ξ α, β⟫_ℂ * (f : PontryaginDual G → ℂ) ξ) =ᵐ[ν] 0 := by
    intro α β
    have hcont : Continuous fun ξ : PontryaginDual G ↦ star ⟪hm.dualOp ξ α, β⟫_ℂ :=
      continuous_star.comp ((hm.continuous_dualOp_apply α).inner continuous_const)
    have hint_prod :
        Integrable (fun ξ ↦ star ⟪hm.dualOp ξ α, β⟫_ℂ * (f : PontryaginDual G → ℂ) ξ) ν := by
      refine (hf_int.norm.const_mul (‖α‖ * ‖β‖)).mono'
        (hcont.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right
        ((norm_inner_le_norm _ _).trans_eq (by rw [hm.norm_dualOp_apply])) (norm_nonneg _)
    refine @ae_eq_zero_of_forall_integral_eval_mul_eq_zero G _ _ _ _
      ν (hm.regular_plancherelMeasure hirr hsq) _ hint_prod fun y ↦ ?_
    have hshift := hinner_zero (U y α) (U y β)
    have hpt : ∀ ξ : PontryaginDual G,
        star ⟪hm.dualOp ξ (U y α), U y β⟫_ℂ = (ξ y : ℂ) * star ⟪hm.dualOp ξ α, β⟫_ℂ := by
      intro ξ
      set x : G := hm.symplecticEquiv.symm ξ
      have hξx : hm.symplecticEquiv x = ξ := hm.symplecticEquiv.apply_symm_apply ξ
      have hcomm : ⟪U x (U y α), U y β⟫_ℂ =
          star (symplecticBicharacter m x y : ℂ) * ⟪U x α, β⟫_ℂ := by
        rw [hU.comm_eq_symplecticBicharacter_apply x y α, inner_smul_left,
          hU.inner_map_map y, RCLike.star_def]
      have hxi_eval : (symplecticBicharacter m x y : ℂ) = (ξ y : ℂ) := by
        rw [← hξx, hm.symplecticEquiv_apply_apply]
      rw [hm.dualOp_def ξ, hcomm, star_mul', star_star, hxi_eval]
    simp_rw [hpt, mul_assoc] at hshift
    exact hshift
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have : ν.Regular := hm.regular_plancherelMeasure hirr hsq
  obtain ⟨t, ⟨Kc, hKc, rfl⟩, ht_ae⟩ :=
    (Integrable.aefinStronglyMeasurable hf_int).exists_isSigmaCompact
  have hK_sep : ∀ n : ℕ, ∃ C : Set H, C.Countable ∧
      (fun ξ : PontryaginDual G ↦ hm.dualOp ξ u) '' Kc n ⊆ closure C :=
    fun n ↦ ((hKc n).image (hm.continuous_dualOp_apply u)).isSeparable
  choose C hCc hCsub using hK_sep
  have hae_C : ∀ n : ℕ, ∀ᵐ ξ ∂ν,
      ∀ b ∈ C n, star ⟪hm.dualOp ξ u, b⟫_ℂ * (f : PontryaginDual G → ℂ) ξ = 0 := by
    intro n
    have : Countable (C n) := (hCc n).to_subtype
    exact (ae_all_iff.mpr fun b : C n ↦ hae_zero u b.val).mono fun ξ hξ b hb ↦ hξ ⟨b, hb⟩
  have hae_all : ∀ᵐ ξ ∂ν, ∀ n : ℕ,
      ∀ b ∈ C n, star ⟪hm.dualOp ξ u, b⟫_ℂ * (f : PontryaginDual G → ℂ) ξ = 0 :=
    ae_all_iff.mpr hae_C
  have hS_meas : MeasurableSet (⋃ n, Kc n) :=
    MeasurableSet.iUnion fun n ↦ (hKc n).isClosed.measurableSet
  have h_out : ∀ᵐ ξ ∂ν, ξ ∉ ⋃ n, Kc n → (f : PontryaginDual G → ℂ) ξ = 0 :=
    (ae_restrict_iff' hS_meas.compl).mp ht_ae
  apply Lp.ext
  filter_upwards [hae_all, h_out, Lp.coeFn_zero ℂ 1 ν] with ξ hξ hξ_out h0
  rw [h0, Pi.zero_apply]
  by_contra hf_ne
  have hξ_mem : ξ ∈ ⋃ n, Kc n := by
    by_contra hnot
    exact hf_ne (hξ_out hnot)
  obtain ⟨n, hξn⟩ := Set.mem_iUnion.mp hξ_mem
  have hinner_C : ∀ b ∈ C n, ⟪hm.dualOp ξ u, b⟫_ℂ = 0 := fun b hb ↦
    star_eq_zero.mp ((mul_eq_zero.mp (hξ n b hb)).resolve_right hf_ne)
  have hinner_cl : ∀ y ∈ closure (C n), ⟪hm.dualOp ξ u, y⟫_ℂ = 0 :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).closure_subset_iff.mpr
      hinner_C
  have hu0 : ⟪hm.dualOp ξ u, hm.dualOp ξ u⟫_ℂ = 0 :=
    hinner_cl _ (hCsub n ⟨ξ, hξn, rfl⟩)
  rw [inner_self_eq_zero] at hu0
  have hnorm := hm.norm_dualOp_apply ξ u
  rw [hu0, norm_zero] at hnorm
  exact hu (norm_eq_zero.mp hnorm.symm)

/-- Equality of `invQuantumFourierL1` images is equivalent to equality in `Lp ℂ 1 ν_U`. -/
theorem invQuantumFourierL1_eq_iff {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (f g : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)) :
    invQuantumFourierL1 hm hirr hsq f = invQuantumFourierL1 hm hirr hsq g ↔ f = g :=
  (invQuantumFourierL1_injective hm hirr hsq).eq_iff

/-- Two integrable dual functions have equal inverse quantum Fourier transforms in `H →L[ℂ] H` if
and only if they agree `ν_U`-almost everywhere. -/
theorem ae_eq_of_invQuantumFourier_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f g : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq))
    (hg : Integrable g (hm.plancherelMeasure hirr hsq)) :
    invQuantumFourier hm hirr hsq f hf = invQuantumFourier hm hirr hsq g hg ↔
      f =ᵐ[hm.plancherelMeasure hirr hsq] g := by
  rw [← invQuantumFourierL1_toLp hm hirr hsq hf, ← invQuantumFourierL1_toLp hm hirr hsq hg,
    invQuantumFourierL1_eq_iff hm hirr hsq, MemLp.toLp_eq_toLp_iff]

end Injectivity

end QuantumHarmonic
