module

public import PaperLib.Analysis.Fourier.QuantumHarmonic.InverseTransform

import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SigmaCompact
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.SigmaCompact

/-!
# Twisted Convolution, Quantum Fourier Product Formula, and Plancherel Compatibility

Twisted convolution on the Pontryagin dual $\widehat{G}$ with respect to the dualized Heisenberg
$2$-cocycle $\widetilde{m}(\xi, \eta) = m(\Phi_\sigma^{-1}(\xi), \Phi_\sigma^{-1}(\eta))$ for a
strongly continuous, topologically irreducible, square-integrable unitary projective
representation $U : G \to \mathcal{U}(H)$ of an arbitrary locally compact Hausdorff abelian group
$G$ with regular Haar measure $\mu$ on an arbitrary complex Hilbert space $H$ and Heisenberg
multiplier $m$.

## Main declarations

* `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.dualCocycle`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.`
  `continuous_uncurry_dualCocycle`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.dualOp_mul_eq`,
  `QuantumHarmonic.IsContUnitaryProjectiveRep.IsHeisenbergMultiplier.star_dualOp_eq_inv`:
  the transferred circle-valued cocycle on $\widehat{G}$ and projective multiplication and adjoint
  laws for `hm.dualOp`.
* `QuantumHarmonic.twistedConvolution`, `QuantumHarmonic.norm_twistedConvolution_le`,
  `QuantumHarmonic.integrable_twistedConvolution`,
  `QuantumHarmonic.integral_norm_twistedConvolution_le`,
  `QuantumHarmonic.twistedConvolution_congr_ae`:
  twisted convolution $f *_{\widetilde{m}} g$ on $\widehat{G}$, Young's $L^1$ bound, and
  almost-everywhere congruence.
* `QuantumHarmonic.integrable_twistedConvolution_dual`,
  `QuantumHarmonic.invQuantumFourier_twistedConvolution`:
  intertwining $\mathcal{F}_U^{-1}(f *_{\widetilde{m}} g) = \mathcal{F}_U^{-1}(f) \circ
  \mathcal{F}_U^{-1}(g)$ for $f, g \in L^1(\widehat{G}, \nu_U)$.
* `QuantumHarmonic.quantumFourierOfCLM_comp_of_mem_traceClass`,
  `QuantumHarmonic.quantumFourierOfTraceClass_comp`:
  **Quantum Fourier Product Formula** (Fulsche and Galke, Cor. 6.24):
  $\mathcal{F}_U(S T) = \mathcal{F}_U(S) *_{\widetilde{m}} \mathcal{F}_U(T)$ for
  $S, T \in S_1(H)$.
* `QuantumHarmonic.inner_quantumFourierPlancherel_eq_operatorTrace`,
  `QuantumHarmonic.integrable_adjoint_symbol`, `QuantumHarmonic.adjoint_invQuantumFourier`,
  `QuantumHarmonic.ae_eq_quantumFourierPlancherel_of_invQuantumFourierL1_eq`:
  inversion invariance of regular abelian Haar measures, trace-inner-product identity, adjoint
  symbol formula, and compatibility between $L^1$ inverse Fourier symbols and Plancherel
  $L^2$-symbols on Hilbert--Schmidt operators.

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

/-! ### Dual Heisenberg Cocycle and Projective Identities on $\widehat{G}$ -/

section DualCocycle

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

namespace IsContUnitaryProjectiveRep.IsHeisenbergMultiplier

/-- The circle-valued $2$-cocycle on $\widehat{G}$ obtained by transferring the Heisenberg
multiplier `m` along the inverse symplectic isomorphism `hm.symplecticEquiv.symm`. -/
def dualCocycle {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ η : PontryaginDual G) : Circle :=
  m (hm.symplecticEquiv.symm ξ) (hm.symplecticEquiv.symm η)

/-- Definitional unfolding of `dualCocycle`. -/
theorem dualCocycle_def {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier) :
    hm.dualCocycle = fun ξ η ↦ m (hm.symplecticEquiv.symm ξ) (hm.symplecticEquiv.symm η) := by rfl

/-- Pointwise evaluation of `dualCocycle`. -/
@[simp, grind =]
theorem dualCocycle_apply {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ η : PontryaginDual G) :
    hm.dualCocycle ξ η = m (hm.symplecticEquiv.symm ξ) (hm.symplecticEquiv.symm η) := by rfl

/-- Joint continuity of `(ξ, η) ↦ hm.dualCocycle ξ η` on `PontryaginDual G × PontryaginDual G`. -/
theorem continuous_uncurry_dualCocycle {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) : Continuous (Function.uncurry hm.dualCocycle) :=
  hU.continuous_uncurry_multiplier.comp
    (hm.symplecticEquiv.symm.continuous.prodMap hm.symplecticEquiv.symm.continuous)

/-- Left identity normalization of `dualCocycle`: `hm.dualCocycle 1 ξ = 1`. -/
theorem dualCocycle_one_left {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (ξ : PontryaginDual G) : hm.dualCocycle 1 ξ = 1 := by
  rw [hm.dualCocycle_apply, map_one]; exact hU.m_one_left _

/-- Right identity normalization of `dualCocycle`: `hm.dualCocycle ξ 1 = 1`. -/
theorem dualCocycle_one_right {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (ξ : PontryaginDual G) : hm.dualCocycle ξ 1 = 1 := by
  rw [hm.dualCocycle_apply, map_one]; exact hU.m_one_right _

/-- Inverse-pair symmetry of `dualCocycle`: `hm.dualCocycle ξ ξ⁻¹ = hm.dualCocycle ξ⁻¹ ξ`. -/
theorem dualCocycle_inv_symm {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (ξ : PontryaginDual G) :
    hm.dualCocycle ξ ξ⁻¹ = hm.dualCocycle ξ⁻¹ ξ := by
  simp only [dualCocycle_apply, map_inv]; exact hU.m_inv_symm _

/-- Multiplicative $2$-cocycle identity for `dualCocycle` on `PontryaginDual G`. -/
theorem dualCocycle_cocycle {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (ξ η ζ : PontryaginDual G) :
    hm.dualCocycle ξ η * hm.dualCocycle (ξ * η) ζ =
      hm.dualCocycle ξ (η * ζ) * hm.dualCocycle η ζ := by
  simp only [dualCocycle_apply, map_mul]; exact hU.cocycle _ _ _

/-- Projective multiplication identity on `PontryaginDual G`:
`hm.dualOp ξ * hm.dualOp η = (hm.dualCocycle ξ η : ℂ) • hm.dualOp (ξ * η)`. -/
theorem dualOp_mul_eq {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ η : PontryaginDual G) :
    hm.dualOp ξ * hm.dualOp η = (hm.dualCocycle ξ η : ℂ) • hm.dualOp (ξ * η) := by
  rw [hm.dualOp_def, hm.dualOp_def, hm.dualOp_def, map_mul, hm.dualCocycle_apply, hU.map_mul_eq]

/-- Pointwise projective multiplication identity on `PontryaginDual G`. -/
theorem dualOp_mul_apply {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ η : PontryaginDual G) (v : H) :
    hm.dualOp ξ (hm.dualOp η v) = (hm.dualCocycle ξ η : ℂ) • hm.dualOp (ξ * η) v := by
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun (hm.dualOp_mul_eq ξ η) v

/-- Adjoint-inverse identity for `hm.dualOp`:
`star (hm.dualOp ξ) = star (hm.dualCocycle ξ ξ⁻¹ : ℂ) • hm.dualOp ξ⁻¹`. -/
theorem star_dualOp_eq_inv {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (ξ : PontryaginDual G) :
    star (hm.dualOp ξ) = star (hm.dualCocycle ξ ξ⁻¹ : ℂ) • hm.dualOp ξ⁻¹ := by
  rw [hm.dualOp_def, hm.dualOp_def, map_inv, hm.dualCocycle_apply, map_inv, hU.star_eq_inv]

end IsContUnitaryProjectiveRep.IsHeisenbergMultiplier

end DualCocycle

/-! ### Twisted Convolution on Topological Abelian Groups -/

section TwistedConvolutionDef

/-- The **twisted convolution** of `f g : K → ℂ` with respect to a circle-valued $2$-cocycle
`cocycle : K → K → Circle` and measure `ν`:
`(f *_{cocycle} g)(ξ) = ∫ η, f (ξ * η⁻¹) * g η * (cocycle (ξ * η⁻¹) η : ℂ) ∂ν`. -/
def twistedConvolution {K : Type*} [Mul K] [Inv K] [MeasurableSpace K]
    (ν : Measure K) (cocycle : K → K → Circle) (f g : K → ℂ) (ξ : K) : ℂ :=
  ∫ η, f (ξ * η⁻¹) * g η * (cocycle (ξ * η⁻¹) η : ℂ) ∂ν

/-- Definitional unfolding of `twistedConvolution`. -/
theorem twistedConvolution_def {K : Type*} [Mul K] [Inv K] [MeasurableSpace K]
    (ν : Measure K) (cocycle : K → K → Circle) (f g : K → ℂ) :
    twistedConvolution ν cocycle f g =
      fun ξ ↦ ∫ η, f (ξ * η⁻¹) * g η * (cocycle (ξ * η⁻¹) η : ℂ) ∂ν := by rfl

/-- Pointwise evaluation of `twistedConvolution`. -/
@[grind =]
theorem twistedConvolution_apply {K : Type*} [Mul K] [Inv K] [MeasurableSpace K]
    (ν : Measure K) (cocycle : K → K → Circle) (f g : K → ℂ) (ξ : K) :
    twistedConvolution ν cocycle f g ξ =
      ∫ η, f (ξ * η⁻¹) * g η * (cocycle (ξ * η⁻¹) η : ℂ) ∂ν := by rfl

/-- Pointwise norm bound on twisted convolution:
`‖twistedConvolution ν cocycle f g ξ‖ ≤ ∫ η, ‖f (ξ * η⁻¹)‖ * ‖g η‖ ∂ν`. -/
theorem norm_twistedConvolution_le {K : Type*} [Mul K] [Inv K] [MeasurableSpace K]
    (ν : Measure K) (cocycle : K → K → Circle) (f g : K → ℂ) (ξ : K) :
    ‖twistedConvolution ν cocycle f g ξ‖ ≤ ∫ η, ‖f (ξ * η⁻¹)‖ * ‖g η‖ ∂ν := by
  rw [twistedConvolution_apply]; refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae <| Filter.Eventually.of_forall fun _ ↦ by
      simp only [norm_mul, Circle.norm_coe, mul_one])

/-- Almost-everywhere congruence of `twistedConvolution` under left-invariant measures on
s-finite measurable groups: if `f₁ =ᵐ[ν] f₂` and `g₁ =ᵐ[ν] g₂`, then
`twistedConvolution ν cocycle f₁ g₁ ξ = twistedConvolution ν cocycle f₂ g₂ ξ` for every `ξ`. -/
theorem twistedConvolution_congr_ae {K : Type*} [Group K] [MeasurableSpace K]
    [MeasurableMul₂ K] [MeasurableInv K] {ν : Measure K} [SFinite ν] [ν.IsMulLeftInvariant]
    (cocycle : K → K → Circle) {f₁ f₂ g₁ g₂ : K → ℂ}
    (hf : f₁ =ᵐ[ν] f₂) (hg : g₁ =ᵐ[ν] g₂) (ξ : K) :
    twistedConvolution ν cocycle f₁ g₁ ξ = twistedConvolution ν cocycle f₂ g₂ ξ := by
  rw [twistedConvolution_apply, twistedConvolution_apply]; refine integral_congr_ae ?_
  have hf_shift : (fun η : K ↦ f₁ (ξ * η⁻¹)) =ᵐ[ν] fun η : K ↦ f₂ (ξ * η⁻¹) :=
    ((quasiMeasurePreserving_div_left ν ξ).ae hf).mono fun η hη ↦ by
      simpa only [div_eq_mul_inv] using hη
  filter_upwards [hf_shift, hg] with η hηf hηg; rw [hηf, hηg]

/-- Almost-everywhere congruence of `twistedConvolution` for regular Haar measures on locally
compact abelian topological groups (without requiring second countability or `SFinite`). -/
theorem twistedConvolution_congr_ae_of_regular {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {ν : Measure K} [ν.IsHaarMeasure] [ν.Regular] (cocycle : K → K → Circle)
    {f₁ f₂ g₁ g₂ : K → ℂ} (hf : f₁ =ᵐ[ν] f₂) (hg : g₁ =ᵐ[ν] g₂) (ξ : K) :
    twistedConvolution ν cocycle f₁ g₁ ξ = twistedConvolution ν cocycle f₂ g₂ ξ := by
  have : MeasurableMul K := ⟨fun _ ↦ (continuous_const.mul continuous_id).measurable,
    fun _ ↦ (continuous_id.mul continuous_const).measurable⟩
  have : MeasurableInv K := ⟨continuous_inv.measurable⟩
  have : ν.IsInvInvariant := Measure.IsHaarMeasure.isInvInvariant_of_regular ν
  rw [twistedConvolution_apply, twistedConvolution_apply]; refine integral_congr_ae ?_
  have hf_shift : (fun η : K ↦ f₁ (ξ * η⁻¹)) =ᵐ[ν] fun η : K ↦ f₂ (ξ * η⁻¹) :=
    ((Measure.measurePreserving_div_left ν ξ).quasiMeasurePreserving.ae hf).mono fun η hη ↦ by
      simpa only [div_eq_mul_inv] using hη
  filter_upwards [hf_shift, hg] with η hηf hηg; rw [hηf, hηg]

end TwistedConvolutionDef

section TwistedConvolutionL1

private lemma stronglyMeasurable_of_continuous_prod_of_sigmaCompact
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
    [SigmaCompactSpace X] [SigmaCompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    {Φ : X × Y → ℂ} (hΦ : Continuous Φ) :
    StronglyMeasurable Φ := by
  have hcut : ∀ n : ℕ, ∃ χ : C(X × Y, ℝ),
      Set.EqOn χ 1 (compactCovering (X × Y) n) ∧ HasCompactSupport χ := fun n ↦ by
    obtain ⟨χ, h1, _, hs, -⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_compactCovering (X × Y) n) isClosed_empty (Set.disjoint_empty _)
    exact ⟨χ, h1, hs⟩
  choose χ hχ1 hχs using hcut
  let Φn : ℕ → X × Y → ℂ := fun n p ↦ ((χ n p : ℝ) : ℂ) * Φ p
  have hΦn_sm : ∀ n : ℕ, StronglyMeasurable (Φn n) := fun n ↦
    ((hχs n).comp_left Complex.ofReal_zero).mul_right.stronglyMeasurable_of_prod
      ((Complex.continuous_ofReal.comp (χ n).continuous).mul hΦ)
  refine stronglyMeasurable_of_tendsto atTop hΦn_sm ?_
  rw [tendsto_pi_nhds]
  intro p
  obtain ⟨N, hN⟩ := exists_mem_compactCovering p
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hp : p ∈ compactCovering (X × Y) n := compactCovering_subset (X × Y) hn hN
  dsimp only [Φn]; rw [hχ1 n hp, Pi.one_apply, Complex.ofReal_one, one_mul]

private lemma stronglyMeasurable_limUnder_of_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (g : ℕ → Ω → ℂ) (hg : ∀ n, StronglyMeasurable (g n))
    [∀ ω, Decidable (CauchySeq (fun n ↦ g n ω))] :
    StronglyMeasurable (fun ω ↦
      if CauchySeq (fun n ↦ g n ω) then limUnder atTop (fun n ↦ g n ω) else 0) := by
  let E : Set Ω := {ω | CauchySeq (fun n ↦ g n ω)}
  have hE_eq : E = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N,
      {ω | ‖g m ω - g n ω‖ < ((k + 1 : ℝ))⁻¹} := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.cauchySeq_iff,
      dist_eq_norm]
    refine ⟨fun hc k ↦ hc _ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun m hm n hn ↦ lt_trans (hN m hm n hn) (by simpa only [one_div] using hk)⟩
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt ((hg m).sub (hg n)).norm.measurable measurable_const
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ (hg n).indicator hE_meas) ?_
  rw [tendsto_pi_nhds]; intro ω
  by_cases hω : CauchySeq (fun n ↦ g n ω)
  · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hω
    have hωE : ω ∈ E := hω
    simpa only [Set.indicator_of_mem hωE, hω, ↓reduceIte, hL.limUnder_eq] using hL
  · have hωE : ω ∉ E := hω
    simpa only [Set.indicator_of_notMem hωE, hω, ↓reduceIte] using
      (tendsto_const_nhds (x := (0 : ℂ)))

private lemma exists_seq_continuous_tendsto_ae_subgroup {K : Type*} [CommGroup K]
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [ν.Regular]
    (K₀ : OpenSubgroup K) (hK₀_sig : IsSigmaCompact (K₀ : Set K))
    {f : K → ℂ} (hf : Integrable f ν) :
    ∃ f₀ : K₀ → ℂ, StronglyMeasurable f₀ ∧
      StronglyMeasurable (fun p : K₀ × K₀ ↦ f₀ (p.1 * p.2⁻¹)) ∧
      f₀ =ᵐ[ν.comap (Subtype.val : K₀ → K)] (fun x ↦ f x.val) := by
  classical
  let ν₀ : Measure K₀ := ν.comap (Subtype.val : K₀ → K)
  have : SigmaCompactSpace K₀ := isSigmaCompact_iff_sigmaCompactSpace.mp hK₀_sig
  have : ν₀.Regular := Measure.Regular.comap' ν K₀.isOpen.isOpenEmbedding_subtypeVal
  have hme : MeasurableEmbedding (Subtype.val : K₀ → K) :=
    MeasurableEmbedding.subtypeVal K₀.isOpen.measurableSet
  have hrange : Set.range (Subtype.val : K₀ → K) = (K₀ : Set K) := Subtype.range_coe
  have hf_sub : Integrable (fun x : K₀ ↦ f x.val) ν₀ := by
    change Integrable (f ∘ (Subtype.val : K₀ → K)) ν₀
    rw [← hme.integrable_map_iff, hme.map_comap, hrange]; exact hf.restrict
  choose w hws hw_int hwc hw_int' using fun n : ℕ ↦
    hf_sub.exists_hasCompactSupport_lintegral_sub_le (ε := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have h_aesm : ∀ n, AEStronglyMeasurable (w n - fun x : K₀ ↦ f x.val) ν₀ := fun n ↦
    ((hw_int' n).sub hf_sub).aestronglyMeasurable
  have htend : Tendsto (fun n ↦ eLpNorm (w n - fun x : K₀ ↦ f x.val) 1 ν₀) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      (fun _ ↦ bot_le) fun n ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (h_aesm n)]
    have heq : (∫⁻ x : K₀, ‖(w n - fun x : K₀ ↦ f x.val) x‖ₑ ∂ν₀) =
        ∫⁻ x : K₀, ‖f x.val - w n x‖ₑ ∂ν₀ :=
      lintegral_congr fun x ↦ by rw [Pi.sub_apply, ← ofReal_norm, norm_sub_rev, ofReal_norm]
    rw [heq]; exact hw_int n
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero htend).exists_seq_tendsto_ae
  let u : ℕ → K₀ → ℂ := fun i ↦ w (ns i)
  let f₀ : K₀ → ℂ := fun x ↦
    if CauchySeq (fun i ↦ u i x) then limUnder atTop (fun i ↦ u i x) else 0
  refine ⟨f₀,
    stronglyMeasurable_limUnder_of_stronglyMeasurable u fun i ↦
      (hwc (ns i)).stronglyMeasurable_of_hasCompactSupport (hws (ns i)),
    stronglyMeasurable_limUnder_of_stronglyMeasurable (fun i (p : K₀ × K₀) ↦ u i (p.1 * p.2⁻¹))
      fun i ↦ stronglyMeasurable_of_continuous_prod_of_sigmaCompact
        ((hwc (ns i)).comp (continuous_fst.mul continuous_snd.inv)), ?_⟩
  filter_upwards [hns_ae] with x hx
  change (if CauchySeq (fun i ↦ u i x) then limUnder atTop (fun i ↦ u i x) else 0) = f x.val
  split_ifs with h
  · exact hx.limUnder_eq
  · exact False.elim (h hx.cauchySeq)

private lemma comap_subgroup_isMulLeftInvariant {K : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
    {ν : Measure K} [ν.IsMulLeftInvariant] (K₀ : OpenSubgroup K) :
    (ν.comap (Subtype.val : K₀ → K)).IsMulLeftInvariant := by
  refine ⟨fun x₀ ↦ Measure.ext fun s hs ↦ ?_⟩
  have : MeasurableMul K₀ := ⟨fun _ ↦ (continuous_const.mul continuous_id).measurable,
    fun _ ↦ (continuous_id.mul continuous_const).measurable⟩
  have hme : MeasurableEmbedding (Subtype.val : K₀ → K) :=
    MeasurableEmbedding.subtypeVal K₀.isOpen.measurableSet
  have himg : (Subtype.val : K₀ → K) '' ((x₀ * ·) ⁻¹' s) =
      (x₀.val * ·) ⁻¹' ((Subtype.val : K₀ → K) '' s) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    refine ⟨by rintro ⟨a, ha, has, rfl⟩; exact ⟨x₀.val * a, mul_mem x₀.property ha, has, rfl⟩,
      by rintro ⟨a, ha, has, haeq⟩
         have hy : y ∈ K₀ := by
           rw [← inv_mul_cancel_left x₀.val y, ← haeq]
           exact mul_mem (inv_mem x₀.property) ha
         exact ⟨y, hy, by rwa [show (x₀ * ⟨y, hy⟩ : K₀) = ⟨a, ha⟩ from Subtype.ext haeq.symm], rfl⟩⟩
  rw [Measure.map_apply (measurable_const_mul x₀) hs, hme.comap_apply, hme.comap_apply, himg,
    ← Measure.map_apply (continuous_const_mul x₀.val).measurable (hme.measurableSet_image.mpr hs),
    map_mul_left_eq_self ν x₀.val]

private lemma comap_subgroup_isInvInvariant {K : Type*} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
    {ν : Measure K} [ν.IsInvInvariant] (K₀ : OpenSubgroup K) :
    (ν.comap (Subtype.val : K₀ → K)).IsInvInvariant := by
  refine ⟨Measure.ext fun s hs ↦ ?_⟩
  have : MeasurableInv K₀ := ⟨continuous_inv.measurable⟩
  have hme : MeasurableEmbedding (Subtype.val : K₀ → K) :=
    MeasurableEmbedding.subtypeVal K₀.isOpen.measurableSet
  have himg : (Subtype.val : K₀ → K) '' (Inv.inv ⁻¹' s) =
      Inv.inv ⁻¹' ((Subtype.val : K₀ → K) '' s) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    refine ⟨by rintro ⟨a, ha, has, rfl⟩; exact ⟨a⁻¹, inv_mem ha, has, rfl⟩,
      by rintro ⟨a, ha, has, haeq⟩
         have hy : y ∈ K₀ := by rw [← inv_inv y, ← haeq]; exact inv_mem ha
         exact ⟨y, hy, by rwa [show (⟨y, hy⟩ : K₀)⁻¹ = ⟨a, ha⟩ from Subtype.ext haeq.symm], rfl⟩⟩
  rw [Measure.inv_def, Measure.map_apply measurable_inv hs, hme.comap_apply, hme.comap_apply, himg,
    ← Measure.map_apply continuous_inv.measurable (hme.measurableSet_image.mpr hs),
    Measure.map_inv_eq_self ν]

private lemma integral_eq_comap_subgroup_of_ae_out {K E : Type*} [CommGroup K]
    [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
    {ν : Measure K} (K₀ : OpenSubgroup K) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : K → E} (hF_out : F =ᵐ[ν.restrict (K₀ : Set K)ᶜ] 0) :
    ∫ ξ, F ξ ∂ν = ∫ x : K₀, F x.val ∂(ν.comap (Subtype.val : K₀ → K)) := by
  have h_out' := (ae_restrict_iff' K₀.isClosed.measurableSet.compl).mp hF_out
  have hind : ∫ ξ, F ξ ∂ν = ∫ ξ, (K₀ : Set K).indicator F ξ ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [h_out'] with ξ hξ; by_cases hξK : ξ ∈ (K₀ : Set K) <;> simp [hξK, hξ]
  have hme : MeasurableEmbedding (Subtype.val : K₀ → K) :=
    MeasurableEmbedding.subtypeVal K₀.isOpen.measurableSet
  have hrange : Set.range (Subtype.val : K₀ → K) = (K₀ : Set K) := Subtype.range_coe
  rw [hind, integral_indicator K₀.isOpen.measurableSet, ← hrange, ← hme.map_comap,
    hme.integral_map]

private structure SubgroupConvSetup {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) (cocycle : K → K → Circle) (f g : K → ℂ) where
  K₀ : OpenSubgroup K
  hK₀_sig : IsSigmaCompact (K₀ : Set K)
  hf_out : f =ᵐ[ν.restrict (K₀ : Set K)ᶜ] 0
  hg_out : g =ᵐ[ν.restrict (K₀ : Set K)ᶜ] 0
  f₀ : K₀ → ℂ
  g₀ : K₀ → ℂ
  hf₀_sm : StronglyMeasurable f₀
  hf₀_prod_sm : StronglyMeasurable (fun p : K₀ × K₀ ↦ f₀ (p.1 * p.2⁻¹))
  hf₀_ae : f₀ =ᵐ[ν.comap (Subtype.val : K₀ → K)] (fun x ↦ f x.val)
  hg₀_sm : StronglyMeasurable g₀
  hg₀_ae : g₀ =ᵐ[ν.comap (Subtype.val : K₀ → K)] (fun x ↦ g x.val)
  hf₀_int : Integrable f₀ (ν.comap (Subtype.val : K₀ → K))
  hg₀_int : Integrable g₀ (ν.comap (Subtype.val : K₀ → K))
  htc_out : ∀ ξ ∉ K₀, twistedConvolution ν cocycle f g ξ = 0
  htc_in : ∀ x : K₀, twistedConvolution ν cocycle f g x.val = ∫ y : K₀,
    f₀ (x * y⁻¹) * g₀ y * (cocycle (x.val * y.val⁻¹) y.val : ℂ) ∂(ν.comap (Subtype.val : K₀ → K))
  hnorm_fin : ∫⁻ p : K₀ × K₀, ‖f₀ (p.1 * p.2⁻¹)‖ₑ * ‖g₀ p.2‖ₑ
      ∂((ν.comap (Subtype.val : K₀ → K)).prod (ν.comap (Subtype.val : K₀ → K))) =
    (∫⁻ x : K₀, ‖f₀ x‖ₑ ∂(ν.comap (Subtype.val : K₀ → K))) *
      ∫⁻ y : K₀, ‖g₀ y‖ₑ ∂(ν.comap (Subtype.val : K₀ → K))
  htc_int : Integrable (twistedConvolution ν cocycle f g) ν
  htc_norm : ∫ ξ, ‖twistedConvolution ν cocycle f g ξ‖ ∂ν ≤ (∫ ξ, ‖f ξ‖ ∂ν) * (∫ η, ‖g η‖ ∂ν)

private lemma subgroupConvSetup_nonempty {K : Type*} [CommGroup K]
    [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [ν.IsHaarMeasure] [ν.Regular]
    {cocycle : K → K → Circle} (hc : Continuous (Function.uncurry cocycle))
    {f g : K → ℂ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Nonempty (SubgroupConvSetup ν cocycle f g) := by
  have : MeasurableMul K := ⟨fun _ ↦ (continuous_const.mul continuous_id).measurable,
    fun _ ↦ (continuous_id.mul continuous_const).measurable⟩
  have : MeasurableInv K := ⟨continuous_inv.measurable⟩
  have : ν.IsInvInvariant := Measure.IsHaarMeasure.isInvInvariant_of_regular ν
  obtain ⟨t, ht_sig, ht_out⟩ := exists_isSigmaCompact_forall_ae_eq_zero (μ := ν)
    (f := fun b : Bool ↦ if b then f else g)
    (fun | false => hg.aefinStronglyMeasurable | true => hf.aefinStronglyMeasurable)
  obtain ⟨K₀, htK₀, hK₀_sig⟩ := ht_sig.exists_openSubgroup
  have hf_out : f =ᵐ[ν.restrict (K₀ : Set K)ᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.compl_subset_compl.mpr htK₀)
      (show f =ᵐ[ν.restrict tᶜ] 0 from by simpa using ht_out true)
  have hg_out : g =ᵐ[ν.restrict (K₀ : Set K)ᶜ] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.compl_subset_compl.mpr htK₀)
      (show g =ᵐ[ν.restrict tᶜ] 0 from by simpa using ht_out false)
  let ν₀ : Measure K₀ := ν.comap (Subtype.val : K₀ → K)
  have : SigmaCompactSpace K₀ := isSigmaCompact_iff_sigmaCompactSpace.mp hK₀_sig
  have : SigmaFinite ν₀ := hK₀_sig.sigmaFinite_comap
  have : ν₀.IsMulLeftInvariant := comap_subgroup_isMulLeftInvariant K₀
  have : ν₀.IsMulRightInvariant := IsMulLeftInvariant.isMulRightInvariant
  have : ν₀.IsInvInvariant := comap_subgroup_isInvInvariant K₀
  have : MeasurableMul K₀ := ⟨fun _ ↦ (continuous_const.mul continuous_id).measurable,
    fun _ ↦ (continuous_id.mul continuous_const).measurable⟩
  have : MeasurableInv K₀ := ⟨continuous_inv.measurable⟩
  have hme : MeasurableEmbedding (Subtype.val : K₀ → K) :=
    MeasurableEmbedding.subtypeVal K₀.isOpen.measurableSet
  have hrange : Set.range (Subtype.val : K₀ → K) = (K₀ : Set K) := Subtype.range_coe
  obtain ⟨f₀, hf₀_sm, hf₀_prod_sm, hf₀_ae⟩ :=
    exists_seq_continuous_tendsto_ae_subgroup K₀ hK₀_sig hf
  obtain ⟨g₀, hg₀_sm, _, hg₀_ae⟩ :=
    exists_seq_continuous_tendsto_ae_subgroup K₀ hK₀_sig hg
  have h_sub_int : ∀ {h : K → ℂ} {h₀ : K₀ → ℂ}, Integrable h ν →
      h₀ =ᵐ[ν₀] (fun x ↦ h x.val) → Integrable h₀ ν₀ := fun {h h₀} hh hh₀ ↦ by
    have hsub : Integrable (fun x : K₀ ↦ h x.val) ν₀ := by
      change Integrable (h ∘ (Subtype.val : K₀ → K)) ν₀
      rw [← hme.integrable_map_iff, hme.map_comap, hrange]; exact hh.restrict
    exact hsub.congr hh₀.symm
  have hf₀_int : Integrable f₀ ν₀ := h_sub_int hf hf₀_ae
  have hg₀_int : Integrable g₀ ν₀ := h_sub_int hg hg₀_ae
  have hcoc_sm : StronglyMeasurable
      (fun p : K₀ × K₀ ↦ (cocycle (p.1.val * p.2.val⁻¹) p.2.val : ℂ)) :=
    stronglyMeasurable_of_continuous_prod_of_sigmaCompact <| continuous_subtypeVal.comp <|
      hc.comp <| ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd).inv).prodMk
        (continuous_subtypeVal.comp continuous_snd)
  have hprod_sm := (hf₀_prod_sm.mul (hg₀_sm.comp_measurable measurable_snd)).mul hcoc_sm
  have hnorm_fin : ∫⁻ p : K₀ × K₀, ‖f₀ (p.1 * p.2⁻¹)‖ₑ * ‖g₀ p.2‖ₑ ∂(ν₀.prod ν₀) =
      (∫⁻ x : K₀, ‖f₀ x‖ₑ ∂ν₀) * ∫⁻ y : K₀, ‖g₀ y‖ₑ ∂ν₀ := by
    have hm1 : AEMeasurable (fun p : K₀ × K₀ ↦ ‖f₀ (p.1 * p.2⁻¹)‖ₑ * ‖g₀ p.2‖ₑ) (ν₀.prod ν₀) :=
      (hf₀_prod_sm.eNorm.mul (hg₀_sm.eNorm.comp measurable_snd)).aemeasurable
    rw [lintegral_prod_symm _ hm1]
    have hinner : ∀ y : K₀,
        (∫⁻ x : K₀, ‖f₀ (x * y⁻¹)‖ₑ * ‖g₀ y‖ₑ ∂ν₀) = (∫⁻ z : K₀, ‖f₀ z‖ₑ ∂ν₀) * ‖g₀ y‖ₑ := by
      intro y
      have hm : Measurable (fun x : K₀ ↦ ‖f₀ (x * y⁻¹)‖ₑ) :=
        (hf₀_sm.comp_measurable (measurable_mul_const y⁻¹)).eNorm
      rw [lintegral_mul_const _ hm]
      congr 1; exact (measurePreserving_mul_right ν₀ y⁻¹).lintegral_comp hf₀_sm.eNorm
    simp_rw [hinner, lintegral_const_mul _ hg₀_sm.eNorm]
  have hprod_norm_int : Integrable (fun p : K₀ × K₀ ↦ ‖f₀ (p.1 * p.2⁻¹)‖ * ‖g₀ p.2‖)
      (ν₀.prod ν₀) := by
    refine ⟨(hf₀_prod_sm.norm.mul
      (hg₀_sm.comp_measurable measurable_snd).norm).aestronglyMeasurable, ?_⟩
    have heq : (fun p : K₀ × K₀ ↦ ‖‖f₀ (p.1 * p.2⁻¹)‖ * ‖g₀ p.2‖‖ₑ) =
        fun p : K₀ × K₀ ↦ ‖f₀ (p.1 * p.2⁻¹)‖ₑ * ‖g₀ p.2‖ₑ := by ext p; simp [eNorm_mul]
    rw [HasFiniteIntegral, heq, hnorm_fin]; exact ENNReal.mul_lt_top hf₀_int.2 hg₀_int.2
  have hprod_int : Integrable (fun p : K₀ × K₀ ↦
      f₀ (p.1 * p.2⁻¹) * g₀ p.2 * (cocycle (p.1.val * p.2.val⁻¹) p.2.val : ℂ)) (ν₀.prod ν₀) :=
    hprod_norm_int.mono' hprod_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun _ ↦ by
      simp only [norm_mul, Circle.norm_coe, mul_one, le_rfl])
  let tc₀ : K₀ → ℂ := fun x ↦
    ∫ y : K₀, f₀ (x * y⁻¹) * g₀ y * (cocycle (x.val * y.val⁻¹) y.val : ℂ) ∂ν₀
  have htc₀_int : Integrable tc₀ ν₀ := hprod_int.integral_prod_left
  have htc_out : ∀ ξ ∉ K₀, twistedConvolution ν cocycle f g ξ = 0 := fun ξ hξ ↦ by
    rw [twistedConvolution_apply]; refine integral_eq_zero_of_ae ?_
    have hf_shift : ∀ᵐ η ∂ν, ξ * η⁻¹ ∉ K₀ → f (ξ * η⁻¹) = 0 :=
      ((Measure.measurePreserving_div_left ν ξ).quasiMeasurePreserving.ae
        ((ae_restrict_iff' K₀.isClosed.measurableSet.compl).mp hf_out)).mono fun η hη ↦ by
          simpa only [div_eq_mul_inv, Set.mem_compl_iff, SetLike.mem_coe, Pi.zero_apply] using hη
    filter_upwards [hf_shift, (ae_restrict_iff' K₀.isClosed.measurableSet.compl).mp hg_out]
      with η hηf hηg
    by_cases hηK : η ∈ K₀
    · simp [hηf fun hmem ↦ hξ (by simpa only [inv_mul_cancel_right] using mul_mem hmem hηK)]
    · simp [hηg hηK]
  have htc_in : ∀ x : K₀, twistedConvolution ν cocycle f g x.val = tc₀ x := fun x ↦ by
    rw [twistedConvolution_apply,
      integral_eq_comap_subgroup_of_ae_out K₀ (hg_out.mono fun η hη ↦ by simp [hη])]
    have hf_shift : (fun y : K₀ ↦ f (x.val * y.val⁻¹)) =ᵐ[ν₀] fun y : K₀ ↦ f₀ (x * y⁻¹) :=
      ((Measure.measurePreserving_div_left ν₀ x).quasiMeasurePreserving.ae hf₀_ae).mono
        fun y (hy : f₀ (x / y) = f (x / y : K₀).val) ↦ by
          rw [div_eq_mul_inv, Subgroup.coe_mul, Subgroup.coe_inv] at hy; exact hy.symm
    refine integral_congr_ae (hf_shift.mp (hg₀_ae.mono fun y hyg hyf ↦ ?_))
    dsimp only at hyg hyf ⊢; rw [hyf, hyg]
  have htc_ind : twistedConvolution ν cocycle f g =
      (K₀ : Set K).indicator (twistedConvolution ν cocycle f g) := by
    ext ξ; by_cases hξ : ξ ∈ (K₀ : Set K)
    · simp [Set.indicator_of_mem hξ]
    · simp [Set.indicator_of_notMem hξ, htc_out ξ hξ]
  have htc_int : Integrable (twistedConvolution ν cocycle f g) ν := by
    rw [htc_ind, integrable_indicator_iff K₀.isOpen.measurableSet, IntegrableOn,
      ← hrange, ← hme.map_comap, hme.integrable_map_iff]
    exact htc₀_int.congr (Filter.Eventually.of_forall fun x ↦ (htc_in x).symm)
  have htc_norm : ∫ ξ, ‖twistedConvolution ν cocycle f g ξ‖ ∂ν ≤
      (∫ ξ, ‖f ξ‖ ∂ν) * (∫ η, ‖g η‖ ∂ν) := by
    have htc_out' : (fun ξ ↦ ‖twistedConvolution ν cocycle f g ξ‖)
        =ᵐ[ν.restrict (K₀ : Set K)ᶜ] 0 :=
      (ae_restrict_iff' K₀.isClosed.measurableSet.compl).mpr <|
        Filter.Eventually.of_forall fun ξ hξ ↦ by
          simp only [Set.mem_compl_iff, SetLike.mem_coe, Pi.zero_apply] at hξ ⊢
          simp [htc_out ξ hξ]
    have hL : ∫ ξ, ‖twistedConvolution ν cocycle f g ξ‖ ∂ν = ∫ x : K₀, ‖tc₀ x‖ ∂ν₀ :=
      (integral_eq_comap_subgroup_of_ae_out K₀ htc_out').trans
        (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [htc_in x]))
    have hf_eq : ∫ ξ, ‖f ξ‖ ∂ν = ∫ x : K₀, ‖f₀ x‖ ∂ν₀ :=
      (integral_eq_comap_subgroup_of_ae_out K₀ (hf_out.mono fun ξ hξ ↦ by
        simp only [Pi.zero_apply] at hξ ⊢; rw [hξ, norm_zero])).trans
        (integral_congr_ae (hf₀_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])).symm
    have hg_eq : ∫ η, ‖g η‖ ∂ν = ∫ y : K₀, ‖g₀ y‖ ∂ν₀ :=
      (integral_eq_comap_subgroup_of_ae_out K₀ (hg_out.mono fun η hη ↦ by
        simp only [Pi.zero_apply] at hη ⊢; rw [hη, norm_zero])).trans
        (integral_congr_ae (hg₀_ae.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])).symm
    rw [hL, hf_eq, hg_eq]
    calc ∫ x : K₀, ‖tc₀ x‖ ∂ν₀
        ≤ ∫ x : K₀, ∫ y : K₀, ‖f₀ (x * y⁻¹)‖ * ‖g₀ y‖ ∂ν₀ ∂ν₀ :=
          integral_mono htc₀_int.norm hprod_norm_int.integral_prod_left fun x ↦
            (norm_integral_le_integral_norm _).trans_eq <|
              integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [Circle.norm_coe])
      _ = ∫ y : K₀, ∫ x : K₀, ‖f₀ (x * y⁻¹)‖ * ‖g₀ y‖ ∂ν₀ ∂ν₀ :=
          integral_integral_swap hprod_norm_int
      _ = ∫ y : K₀, (∫ x : K₀, ‖f₀ x‖ ∂ν₀) * ‖g₀ y‖ ∂ν₀ :=
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
            dsimp only; rw [integral_mul_const, integral_mul_right_eq_self (fun x ↦ ‖f₀ x‖) y⁻¹])
      _ = (∫ x : K₀, ‖f₀ x‖ ∂ν₀) * (∫ y : K₀, ‖g₀ y‖ ∂ν₀) := integral_const_mul _ _
  exact ⟨⟨K₀, hK₀_sig, hf_out, hg_out, f₀, g₀, hf₀_sm, hf₀_prod_sm, hf₀_ae, hg₀_sm, hg₀_ae,
    hf₀_int, hg₀_int, htc_out, htc_in, hnorm_fin, htc_int, htc_norm⟩⟩

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {ν : Measure K} [ν.IsHaarMeasure] [ν.Regular]

/-- Integrability of `twistedConvolution ν cocycle f g` on an arbitrary locally compact Hausdorff
abelian topological group with regular Haar measure `ν`, whenever `f, g ∈ L¹(ν)` and `cocycle` is
jointly continuous. -/
theorem integrable_twistedConvolution {cocycle : K → K → Circle}
    (hc : Continuous (Function.uncurry cocycle)) {f g : K → ℂ}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (twistedConvolution ν cocycle f g) ν :=
  let ⟨d⟩ := subgroupConvSetup_nonempty hc hf hg; d.htc_int

/-- Young's $L^1$ norm inequality for `twistedConvolution`:
`∫ ξ, ‖twistedConvolution ν cocycle f g ξ‖ ∂ν ≤ (∫ ξ, ‖f ξ‖ ∂ν) * (∫ η, ‖g η‖ ∂ν)`. -/
theorem integral_norm_twistedConvolution_le {cocycle : K → K → Circle}
    (hc : Continuous (Function.uncurry cocycle)) {f g : K → ℂ}
    (hf : Integrable f ν) (hg : Integrable g ν) :
    ∫ ξ, ‖twistedConvolution ν cocycle f g ξ‖ ∂ν ≤
      (∫ ξ, ‖f ξ‖ ∂ν) * (∫ η, ‖g η‖ ∂ν) :=
  let ⟨d⟩ := subgroupConvSetup_nonempty hc hf hg; d.htc_norm

end TwistedConvolutionL1

section InvQuantumFourierTwistedConvolution

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Integrability of `twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle f g`
whenever `f, g` are integrable with respect to `hm.plancherelMeasure hirr hsq`. -/
theorem integrable_twistedConvolution_dual {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f g : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq))
    (hg : Integrable g (hm.plancherelMeasure hirr hsq)) :
    Integrable (twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle f g)
      (hm.plancherelMeasure hirr hsq) := by
  have : (hm.plancherelMeasure hirr hsq).Regular := hm.regular_plancherelMeasure hirr hsq
  exact integrable_twistedConvolution hm.continuous_uncurry_dualCocycle hf hg

omit [MeasurableSpace G] [BorelSpace G] in
private lemma integrable_weight_subgroup_prod {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) {K₀ : OpenSubgroup (PontryaginDual G)}
    [SigmaCompactSpace K₀] {ν₀ : Measure K₀} (v w : H)
    {A B : K₀ × K₀ → ℂ} {X : K₀ × K₀ → PontryaginDual G}
    {Y : K₀ × K₀ → PontryaginDual G × PontryaginDual G}
    (hA : StronglyMeasurable A) (hX : Continuous X) (hY : Continuous Y)
    (hle : ∀ p, ‖A p‖ₑ ≤ ‖B p‖ₑ) (hB : Integrable (fun p ↦ ‖B p‖) (ν₀.prod ν₀)) :
    Integrable (fun p : K₀ × K₀ ↦
      (A p * (hm.dualCocycle (Y p).1 (Y p).2 : ℂ)) * ⟪w, hm.dualOp (X p) v⟫_ℂ)
      (ν₀.prod ν₀) := by
  have hcoc_sm : StronglyMeasurable fun p : K₀ × K₀ ↦ (hm.dualCocycle (Y p).1 (Y p).2 : ℂ) :=
    stronglyMeasurable_of_continuous_prod_of_sigmaCompact
      (continuous_subtypeVal.comp (hm.continuous_uncurry_dualCocycle.comp hY))
  have hinn_sm : StronglyMeasurable fun p : K₀ × K₀ ↦ ⟪w, hm.dualOp (X p) v⟫_ℂ :=
    stronglyMeasurable_of_continuous_prod_of_sigmaCompact
      (continuous_const.inner ((hm.continuous_dualOp_apply v).comp hX))
  refine (hB.const_mul (‖w‖ * ‖v‖)).mono' ((hA.mul hcoc_sm).mul hinn_sm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hle' : ‖A p‖ ≤ ‖B p‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm, ofReal_norm]; exact hle p
  rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, mul_comm (‖w‖ * ‖v‖)]
  exact mul_le_mul hle' ((norm_inner_le_norm _ _).trans_eq (by rw [hm.norm_dualOp_apply]))
    (norm_nonneg _) (norm_nonneg _)

/-- **Inverse Quantum Fourier Intertwining**: for $f, g \in L^1(\widehat{G}, \nu_U)$,
$\mathcal{F}_U^{-1}(f *_{\widetilde{m}} g) = \mathcal{F}_U^{-1}(f) \circ \mathcal{F}_U^{-1}(g)$
in `H →L[ℂ] H`. -/
theorem invQuantumFourier_twistedConvolution {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {f g : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq))
    (hg : Integrable g (hm.plancherelMeasure hirr hsq))
    (hconv : Integrable (twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle f g)
      (hm.plancherelMeasure hirr hsq) :=
      integrable_twistedConvolution_dual hm hirr hsq hf hg) :
    invQuantumFourier hm hirr hsq
        (twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle f g) hconv =
      (invQuantumFourier hm hirr hsq f hf).comp (invQuantumFourier hm hirr hsq g hg) := by
  let ν := hm.plancherelMeasure hirr hsq
  have : ν.Regular := hm.regular_plancherelMeasure hirr hsq
  have : ν.IsInvInvariant := Measure.IsHaarMeasure.isInvInvariant_of_regular ν
  obtain ⟨d⟩ := subgroupConvSetup_nonempty hm.continuous_uncurry_dualCocycle hf hg
  let K₀ := d.K₀
  let ν₀ : Measure K₀ := ν.comap (Subtype.val : K₀ → PontryaginDual G)
  have : SigmaCompactSpace K₀ := isSigmaCompact_iff_sigmaCompactSpace.mp d.hK₀_sig
  have : SigmaFinite ν₀ := d.hK₀_sig.sigmaFinite_comap
  have : ν₀.IsMulLeftInvariant := comap_subgroup_isMulLeftInvariant K₀
  have : ν₀.IsMulRightInvariant := IsMulLeftInvariant.isMulRightInvariant
  have : ν₀.IsInvInvariant := comap_subgroup_isInvInvariant K₀
  ext v; refine ext_inner_left ℂ fun w ↦ ?_
  have hB1 : Integrable (fun p : K₀ × K₀ ↦ ‖d.f₀ (p.1 * p.2⁻¹) * d.g₀ p.2‖) (ν₀.prod ν₀) := by
    refine ⟨(d.hf₀_prod_sm.mul (d.hg₀_sm.comp_measurable measurable_snd)).norm.aestronglyMeasurable,
      ?_⟩
    have heq : (fun p : K₀ × K₀ ↦ ‖‖d.f₀ (p.1 * p.2⁻¹) * d.g₀ p.2‖‖ₑ) =
        fun p : K₀ × K₀ ↦ ‖d.f₀ (p.1 * p.2⁻¹)‖ₑ * ‖d.g₀ p.2‖ₑ := by ext p; simp [eNorm_mul]
    rw [HasFiniteIntegral, heq, d.hnorm_fin]; exact ENNReal.mul_lt_top d.hf₀_int.2 d.hg₀_int.2
  have hprod_big := integrable_weight_subgroup_prod hm v w
    (d.hf₀_prod_sm.mul (d.hg₀_sm.comp_measurable measurable_snd))
    (continuous_subtypeVal.comp continuous_fst)
    (((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd).inv).prodMk
      (continuous_subtypeVal.comp continuous_snd)) (fun _ ↦ le_rfl) hB1
  have hB2 : Integrable (fun p : K₀ × K₀ ↦ ‖d.f₀ p.2 * d.g₀ p.1‖) (ν₀.prod ν₀) := by
    refine ⟨((d.hf₀_sm.comp_measurable measurable_snd).mul
      (d.hg₀_sm.comp_measurable measurable_fst)).norm.aestronglyMeasurable, ?_⟩
    have heq : (fun p : K₀ × K₀ ↦ ‖‖d.f₀ p.2 * d.g₀ p.1‖‖ₑ) =
        fun p : K₀ × K₀ ↦ ‖d.f₀ p.2‖ₑ * ‖d.g₀ p.1‖ₑ := by ext p; simp [eNorm_mul]
    have hm2 : AEMeasurable (fun p : K₀ × K₀ ↦ ‖d.f₀ p.2‖ₑ * ‖d.g₀ p.1‖ₑ) (ν₀.prod ν₀) :=
      ((d.hf₀_sm.eNorm.comp measurable_snd).mul
        (d.hg₀_sm.eNorm.comp measurable_fst)).aemeasurable
    rw [HasFiniteIntegral, heq, lintegral_prod _ hm2,
      lintegral_congr fun x ↦ lintegral_mul_const (‖d.g₀ x‖ₑ) d.hf₀_sm.eNorm,
      lintegral_const_mul _ d.hg₀_sm.eNorm]
    exact ENNReal.mul_lt_top d.hf₀_int.2 d.hg₀_int.2
  have hprod_pull_swap := integrable_weight_subgroup_prod hm v w
    ((d.hf₀_sm.comp_measurable measurable_snd).mul (d.hg₀_sm.comp_measurable measurable_fst))
    ((continuous_subtypeVal.comp continuous_snd).mul (continuous_subtypeVal.comp continuous_fst))
    ((continuous_subtypeVal.comp continuous_snd).prodMk
      (continuous_subtypeVal.comp continuous_fst))
    (fun _ ↦ le_rfl) hB2
  rw [inner_invQuantumFourier_right hm hirr hsq hconv w v]
  have h1 : ∫ ξ, twistedConvolution ν hm.dualCocycle f g ξ * ⟪w, hm.dualOp ξ v⟫_ℂ ∂ν =
      ∫ x : K₀, ∫ y : K₀, (d.f₀ (x * y⁻¹) * d.g₀ y * (hm.dualCocycle (x.val * y.val⁻¹) y.val : ℂ)) *
        ⟪w, hm.dualOp x.val v⟫_ℂ ∂ν₀ ∂ν₀ := by
    rw [integral_eq_comap_subgroup_of_ae_out K₀ ((ae_restrict_iff'
      K₀.isClosed.measurableSet.compl).mpr <| Filter.Eventually.of_forall fun ξ hξ ↦ by
        rw [d.htc_out ξ hξ, zero_mul, Pi.zero_apply])]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [ν, K₀]; rw [d.htc_in x, ← integral_mul_const])
  rw [h1, integral_integral_swap hprod_big]
  have h2 : ∫ y : K₀, ∫ x : K₀, (d.f₀ (x * y⁻¹) * d.g₀ y *
        (hm.dualCocycle (x.val * y.val⁻¹) y.val : ℂ)) * ⟪w, hm.dualOp x.val v⟫_ℂ ∂ν₀ ∂ν₀ =
      ∫ y : K₀, ∫ z : K₀, (d.f₀ z * d.g₀ y * (hm.dualCocycle z.val y.val : ℂ)) *
        ⟪w, hm.dualOp (z.val * y.val) v⟫_ℂ ∂ν₀ ∂ν₀ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    refine (integral_mul_right_eq_self (μ := ν₀) (fun x : K₀ ↦
      (d.f₀ (x * y⁻¹) * d.g₀ y * (hm.dualCocycle (x.val * y.val⁻¹) y.val : ℂ)) *
        ⟪w, hm.dualOp x.val v⟫_ℂ) y).symm.trans (integral_congr_ae (Filter.Eventually.of_forall
          fun z ↦ ?_))
    dsimp only; rw [Subgroup.coe_mul, mul_inv_cancel_right, mul_inv_cancel_right]
  rw [h2, integral_integral_swap hprod_pull_swap]
  have hpt : (fun z : K₀ ↦ ∫ y : K₀, (d.f₀ z * d.g₀ y * (hm.dualCocycle z.val y.val : ℂ)) *
        ⟪w, hm.dualOp (z.val * y.val) v⟫_ℂ ∂ν₀) =
      fun z ↦ ∫ y : K₀, d.f₀ z * (d.g₀ y * ⟪w, hm.dualOp z.val (hm.dualOp y.val v)⟫_ℂ) ∂ν₀ := by
    ext z; refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hmul : hm.dualOp z.val (hm.dualOp y.val v) =
        (hm.dualCocycle z.val y.val : ℂ) • hm.dualOp (z.val * y.val) v :=
      hm.dualOp_mul_apply z.val y.val v
    rw [hmul, inner_smul_right]; ring
  have h3 : ∫ z : K₀, ∫ y : K₀,
        d.f₀ z * (d.g₀ y * ⟪w, hm.dualOp z.val (hm.dualOp y.val v)⟫_ℂ) ∂ν₀ ∂ν₀ =
      ∫ z : K₀, f z.val * ⟪w, hm.dualOp z.val (invQuantumFourier hm hirr hsq g hg v)⟫_ℂ ∂ν₀ := by
    refine integral_congr_ae (d.hf₀_ae.mono fun z hz ↦ ?_)
    dsimp only at hz ⊢
    rw [integral_const_mul, hz, ← ContinuousLinearMap.adjoint_inner_left (hm.dualOp z.val),
      inner_invQuantumFourier_right hm hirr hsq hg _ v,
      integral_eq_comap_subgroup_of_ae_out K₀ (d.hg_out.mono fun η hη ↦ by simp [hη])]
    exact congr_arg (f z.val * ·) (integral_congr_ae (d.hg₀_ae.mono fun y hy ↦ by
      dsimp only at hy ⊢; rw [hy, ContinuousLinearMap.adjoint_inner_left]))
  rw [hpt, h3, ContinuousLinearMap.comp_apply,
    inner_invQuantumFourier_right hm hirr hsq hf w (invQuantumFourier hm hirr hsq g hg v),
    integral_eq_comap_subgroup_of_ae_out K₀ (d.hf_out.mono fun ζ hζ ↦ by simp [hζ])]

end InvQuantumFourierTwistedConvolution

/-! ### Quantum Fourier Product Formula on Trace-Class Operators -/

section TwistedConvolutionTraceClass

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

private lemma memLp_two_quantumFourierOfTraceClass {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (S : SchattenEnd ℂ H 1 le_rfl) :
    MemLp (quantumFourierOfTraceClass hm S) 2 (hm.plancherelMeasure hirr hsq) :=
  (Lp.memLp (quantumFourierPlancherel hm hirr hsq (S.ofLe one_le_two one_le_two))).ae_eq
    (quantumFourierPlancherel_ofLe_ae_eq hm hirr hsq S)

private lemma memLp_two_shift_inv_quantumFourierOfTraceClass
    {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ)
    (S : SchattenEnd ℂ H 1 le_rfl) (ξ : PontryaginDual G) :
    MemLp (fun η ↦ quantumFourierOfTraceClass hm S (ξ * η⁻¹)) 2
      (hm.plancherelMeasure hirr hsq) := by
  let ν := hm.plancherelMeasure hirr hsq
  let f := quantumFourierOfTraceClass hm S
  have hf_cont : Continuous f := continuous_quantumFourierOfTraceClass hm S
  have hsq_int : Integrable (fun ζ ↦ ‖f ζ‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mp
      (memLp_two_quantumFourierOfTraceClass hm hirr hsq S)
  have hfinv_cont : Continuous fun η : PontryaginDual G ↦ f (ξ * η⁻¹) :=
    hf_cont.comp (continuous_const.mul continuous_inv)
  have hlint : (∫⁻ η, ‖‖f (ξ * η⁻¹)‖ ^ 2‖ₑ ∂ν) = ∫⁻ η, ‖‖f (ξ * η)‖ ^ 2‖ₑ ∂ν := by
    simp_rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact lintegral_ofReal_inv_eq_of_continuous ν
      ((hf_cont.comp (continuous_const.mul continuous_id)).norm.pow 2) fun _ ↦ sq_nonneg _
  rw [memLp_two_iff_integrable_sq_norm hfinv_cont.aestronglyMeasurable]
  exact ⟨(hfinv_cont.norm.pow 2).aestronglyMeasurable,
    by rw [HasFiniteIntegral, hlint]; exact (hsq_int.comp_mul_left ξ).2⟩

private lemma eLpNorm_two_quantumFourierOfTraceClass_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (S : SchattenEnd ℂ H 1 le_rfl) :
    (∫ ζ, ‖quantumFourierOfTraceClass hm S ζ‖ ^ 2 ∂(hm.plancherelMeasure hirr hsq)) ^
        (1 / 2 : ℝ) ≤ ‖S‖ := by
  let ν := hm.plancherelMeasure hirr hsq
  let S₂ := S.ofLe one_le_two one_le_two
  let P := quantumFourierPlancherel hm hirr hsq S₂
  have hsq_P : ‖P‖ ^ 2 = ∫ ζ, ‖(P : PontryaginDual G → ℂ) ζ‖ ^ 2 ∂ν := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) P, MeasureTheory.L2.inner_def]
    change (RCLike.reCLM (K := ℂ))
      (∫ ζ, ⟪(P : PontryaginDual G → ℂ) ζ, (P : PontryaginDual G → ℂ) ζ⟫_ℂ ∂ν) = _
    rw [← (RCLike.reCLM (K := ℂ)).integral_comp_comm (MeasureTheory.L2.integrable_inner P P)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    change Complex.re ⟪(P : PontryaginDual G → ℂ) ζ, (P : PontryaginDual G → ℂ) ζ⟫_ℂ =
      ‖(P : PontryaginDual G → ℂ) ζ‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hae : (fun ζ ↦ ‖quantumFourierOfTraceClass hm S ζ‖ ^ 2) =ᵐ[ν]
      fun ζ ↦ ‖(P : PontryaginDual G → ℂ) ζ‖ ^ 2 :=
    (quantumFourierPlancherel_ofLe_ae_eq hm hirr hsq S).mono fun ζ hζ ↦ by dsimp only; rw [← hζ]
  rw [integral_congr_ae hae, ← hsq_P, ← Real.rpow_natCast ‖P‖ 2,
    ← Real.rpow_mul (norm_nonneg P), show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
    Real.rpow_one, (quantumFourierPlancherel hm hirr hsq).norm_map S₂]
  exact SchattenSpace.norm_le_of_le one_le_two one_le_two S

private lemma integrable_twistedConvolution_traceClass {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (S T : SchattenEnd ℂ H 1 le_rfl)
    (ξ : PontryaginDual G) :
    Integrable (fun η ↦ quantumFourierOfTraceClass hm S (ξ * η⁻¹) *
        quantumFourierOfTraceClass hm T η * (hm.dualCocycle (ξ * η⁻¹) η : ℂ))
      (hm.plancherelMeasure hirr hsq) := by
  have h12 := (memLp_two_shift_inv_quantumFourierOfTraceClass hm hirr hsq S ξ).integrable_mul
    (memLp_two_quantumFourierOfTraceClass hm hirr hsq T)
  have hcoc : Continuous (fun η : PontryaginDual G ↦ (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) :=
    continuous_subtypeVal.comp (hm.continuous_uncurry_dualCocycle.comp
      ((continuous_const.mul continuous_inv).prodMk continuous_id))
  exact h12.norm.mono' (h12.aestronglyMeasurable.mul hcoc.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.mul_apply, norm_mul, Circle.norm_coe, mul_one, le_rfl])

private lemma norm_twistedConvolution_traceClass_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (S T : SchattenEnd ℂ H 1 le_rfl)
    (ξ : PontryaginDual G) :
    ‖twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm S) (quantumFourierOfTraceClass hm T) ξ‖ ≤
      ‖S‖ * ‖T‖ := by
  let ν := hm.plancherelMeasure hirr hsq
  have h_hold := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using
      (memLp_two_shift_inv_quantumFourierOfTraceClass hm hirr hsq S ξ).norm)
    (by simpa only [ENNReal.ofReal_ofNat] using
      (memLp_two_quantumFourierOfTraceClass hm hirr hsq T).norm)
  have h_shift_eq : ∫ η, ‖quantumFourierOfTraceClass hm S (ξ * η⁻¹)‖ ^ (2 : ℝ) ∂ν =
      ∫ ζ, ‖quantumFourierOfTraceClass hm S ζ‖ ^ 2 ∂ν := by
    simp_rw [Real.rpow_two]
    have hinv : (∫ η, ‖quantumFourierOfTraceClass hm S (ξ * η⁻¹)‖ ^ 2 ∂ν) =
        ∫ η, ‖quantumFourierOfTraceClass hm S (ξ * η)‖ ^ 2 ∂ν :=
      integral_inv_eq_of_continuous_nonneg ν
        (f := fun η ↦ ‖quantumFourierOfTraceClass hm S (ξ * η)‖ ^ 2)
        (((continuous_quantumFourierOfTraceClass hm S).comp
          (continuous_const.mul continuous_id)).norm.pow 2) (fun _ ↦ sq_nonneg _)
    rw [hinv]; exact integral_mul_left_eq_self (fun ζ ↦ ‖quantumFourierOfTraceClass hm S ζ‖ ^ 2) ξ
  refine (norm_twistedConvolution_le ν hm.dualCocycle _ _ ξ).trans (h_hold.trans ?_)
  rw [h_shift_eq, show ∫ η, ‖quantumFourierOfTraceClass hm T η‖ ^ (2 : ℝ) ∂ν =
      ∫ η, ‖quantumFourierOfTraceClass hm T η‖ ^ 2 ∂ν from by simp_rw [Real.rpow_two]]
  exact mul_le_mul (eLpNorm_two_quantumFourierOfTraceClass_le hm hirr hsq S)
    (eLpNorm_two_quantumFourierOfTraceClass_le hm hirr hsq T)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _) (norm_nonneg S)

omit [Nontrivial H] in
private lemma comp_schatten_one {S T : SchattenEnd ℂ H 1 le_rfl} :
    S.toContinuousLinearMap.comp T.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).operatorGauge H H).finiteSubmodule :=
  TauCeti.OperatorIdealFamily.comp_mem_finiteSubmodule_schatten one_le_two one_le_two le_rfl
    (by norm_num)
    (SchattenSpace.toContinuousLinearMap_ofLe one_le_two one_le_two S ▸
      (S.ofLe one_le_two one_le_two).mem_finiteSubmodule)
    (SchattenSpace.toContinuousLinearMap_ofLe one_le_two one_le_two T ▸
      (T.ofLe one_le_two one_le_two).mem_finiteSubmodule)

omit [Nontrivial H] in
private lemma norm_comp_schatten_one_le (S T : SchattenEnd ℂ H 1 le_rfl) :
    ‖(⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap,
        comp_schatten_one (S := S) (T := T)⟩ : SchattenEnd ℂ H 1 le_rfl)‖ ≤ ‖S‖ * ‖T‖ := by
  have h1 := TauCeti.OperatorIdealFamily.norm_schatten_carrier_comp_le one_le_two one_le_two le_rfl
    (by norm_num) (S.ofLe one_le_two one_le_two) (T.ofLe one_le_two one_le_two)
  rw [show (⟨(S.ofLe one_le_two one_le_two).toContinuousLinearMap ∘SL
      (T.ofLe one_le_two one_le_two).toContinuousLinearMap,
        TauCeti.OperatorIdealFamily.comp_mem_finiteSubmodule_schatten one_le_two one_le_two le_rfl
          (by norm_num) (S.ofLe one_le_two one_le_two).mem_finiteSubmodule
          (T.ofLe one_le_two one_le_two).mem_finiteSubmodule⟩ : SchattenEnd ℂ H 1 le_rfl) =
      ⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap, comp_schatten_one⟩ from
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
      (by simp only [SchattenSpace.toContinuousLinearMap_ofLe])] at h1
  exact h1.trans (mul_le_mul (SchattenSpace.norm_le_of_le one_le_two one_le_two S)
    (SchattenSpace.norm_le_of_le one_le_two one_le_two T) (norm_nonneg _) (norm_nonneg S))

omit [μ.Regular] in
private lemma quantumFourierOfCLM_rankOne_comp_rankOne {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (α₁ β₁ α₂ β₂ : H) (ξ : PontryaginDual G) :
    quantumFourierOfCLM hm
        ((SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₁ β₁).toContinuousLinearMap.comp
          (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₂ β₂).toContinuousLinearMap) ξ =
      twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₁ β₁))
        (quantumFourierOfTraceClass hm (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₂ β₂)) ξ := by
  have hcomp_eq :
      (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₁ β₁).toContinuousLinearMap.comp
          (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₂ β₂).toContinuousLinearMap =
        ⟪α₁, β₂⟫_ℂ • (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₂ β₁).toContinuousLinearMap := by
    ext v; simp only [ContinuousLinearMap.comp_apply, SchattenSpace.toContinuousLinearMap_rankOne,
      ContinuousLinearMap.smulRight_apply, smul_apply]
    change ⟪α₁, ⟪α₂, v⟫_ℂ • β₂⟫_ℂ • β₁ = ⟪α₁, β₂⟫_ℂ • (⟪α₂, v⟫_ℂ • β₁)
    rw [inner_smul_right, smul_smul, mul_comm]
  have hlhs : quantumFourierOfCLM hm ((SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₁ β₁
          ).toContinuousLinearMap.comp (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl α₂ β₂
          ).toContinuousLinearMap) ξ = ⟪α₁, β₂⟫_ℂ * ⟪hm.dualOp ξ α₂, β₁⟫_ℂ := by
    rw [hcomp_eq, quantumFourierOfCLM_def, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.operatorTrace_smul, ← quantumFourierOfTraceClass_def,
      quantumFourierOfTraceClass_rankOne]
  rw [hlhs, twistedConvolution_apply]
  have hpt : (fun η : PontryaginDual G ↦
        quantumFourierOfTraceClass hm (SchattenSpace.rankOne 1 le_rfl α₁ β₁) (ξ * η⁻¹) *
          quantumFourierOfTraceClass hm (SchattenSpace.rankOne 1 le_rfl α₂ β₂) η *
          (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) =
      fun η ↦ star ⟪hm.dualOp η (star (hm.dualOp ξ) β₁), α₁⟫_ℂ * ⟪hm.dualOp η α₂, β₂⟫_ℂ := by
    ext η; rw [quantumFourierOfTraceClass_rankOne, quantumFourierOfTraceClass_rankOne]
    have hmul : hm.dualOp (ξ * η⁻¹) * hm.dualOp η =
        (hm.dualCocycle (ξ * η⁻¹) η : ℂ) • hm.dualOp ξ := by
      simpa only [inv_mul_cancel_right] using hm.dualOp_mul_eq (ξ * η⁻¹) η
    have hop : hm.dualOp (ξ * η⁻¹) =
        (hm.dualCocycle (ξ * η⁻¹) η : ℂ) • (hm.dualOp ξ * star (hm.dualOp η)) := by
      calc hm.dualOp (ξ * η⁻¹)
          = hm.dualOp (ξ * η⁻¹) * (hm.dualOp η * star (hm.dualOp η)) := by
            rw [Unitary.mul_star_self_of_mem (hm.dualOp_mem_unitary η), mul_one]
        _ = ((hm.dualCocycle (ξ * η⁻¹) η : ℂ) • hm.dualOp ξ) * star (hm.dualOp η) := by
            rw [← mul_assoc, hmul]
        _ = _ := smul_mul_assoc _ _ _
    have h1 : ⟪hm.dualOp (ξ * η⁻¹) α₁, β₁⟫_ℂ = star (hm.dualCocycle (ξ * η⁻¹) η : ℂ) *
        star ⟪hm.dualOp η (star (hm.dualOp ξ) β₁), α₁⟫_ℂ := by
      rw [hop, smul_apply, inner_smul_left, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_right (hm.dualOp ξ),
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        ← inner_conj_symm]; rfl
    have hc : star (hm.dualCocycle (ξ * η⁻¹) η : ℂ) * (hm.dualCocycle (ξ * η⁻¹) η : ℂ) = 1 := by
      rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
        Circle.coe_one]
    rw [h1]; linear_combination
      (star ⟪hm.dualOp η (star (hm.dualOp ξ) β₁), α₁⟫_ℂ * ⟪hm.dualOp η α₂, β₂⟫_ℂ) * hc
  rw [hpt, hm.integral_conj_inner_dualOp_mul hirr hsq (star (hm.dualOp ξ) β₁) α₁ α₂ β₂,
    ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right (hm.dualOp ξ) α₂ β₁, mul_comm]

private lemma quantumFourierOfCLM_comp_finset_sum_rankOne {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (n₁ n₂ : ℕ) (α₁ β₁ : Fin n₁ → H)
    (α₂ β₂ : Fin n₂ → H) (ξ : PontryaginDual G) :
    quantumFourierOfCLM hm
        ((∑ i : Fin n₁,
            SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)).toContinuousLinearMap.comp
          (∑ j : Fin n₂,
            SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)).toContinuousLinearMap) ξ =
      twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm
          (∑ i : Fin n₁, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)))
        (quantumFourierOfTraceClass hm
          (∑ j : Fin n₂, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j))) ξ := by
  let S := ∑ i : Fin n₁, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)
  let T := ∑ j : Fin n₂, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)
  let ST : SchattenEnd ℂ H 1 le_rfl := ∑ i : Fin n₁, ∑ j : Fin n₂,
    ⟨(SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)).toContinuousLinearMap.comp
      (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)).toContinuousLinearMap,
      comp_schatten_one⟩
  have hsum_clm : ∀ {n : ℕ} (s : Finset (Fin n)) (f : Fin n → SchattenEnd ℂ H 1 le_rfl),
      (∑ i ∈ s, f i).toContinuousLinearMap = ∑ i ∈ s, (f i).toContinuousLinearMap := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, ih,
        Finset.sum_insert ha]
  have hST_clm :
      ST.toContinuousLinearMap = S.toContinuousLinearMap.comp T.toContinuousLinearMap := by
    have h1 : ST.toContinuousLinearMap = ∑ i : Fin n₁, ∑ j : Fin n₂,
        (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)).toContinuousLinearMap.comp
          (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)).toContinuousLinearMap := by
      dsimp only [ST]; rw [hsum_clm Finset.univ (fun i : Fin n₁ ↦ ∑ j : Fin n₂, _)]
      exact Finset.sum_congr rfl fun _ _ ↦ hsum_clm Finset.univ _
    ext v; rw [h1, hsum_clm Finset.univ, hsum_clm Finset.univ]
    simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]; exact Finset.sum_comm
  have hlhs : quantumFourierOfCLM hm (S.toContinuousLinearMap.comp T.toContinuousLinearMap) ξ =
      ∑ i : Fin n₁, ∑ j : Fin n₂, quantumFourierOfCLM hm
        ((SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)).toContinuousLinearMap.comp
          (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)).toContinuousLinearMap) ξ := by
    rw [← hST_clm, quantumFourierOfCLM_def, ← quantumFourierOfTraceClass_def]
    dsimp only [ST]; simp_rw [quantumFourierOfTraceClass_sum]
    simp only [quantumFourierOfTraceClass_def, ← quantumFourierOfCLM_def]
  have hrhs : twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm S) (quantumFourierOfTraceClass hm T) ξ =
      ∑ i : Fin n₁, ∑ j : Fin n₂, twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)))
        (quantumFourierOfTraceClass hm (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)))
        ξ := by
    let term : Fin n₁ → Fin n₂ → PontryaginDual G → ℂ := fun i j η ↦
      quantumFourierOfTraceClass hm
          (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)) (ξ * η⁻¹) *
        quantumFourierOfTraceClass hm
          (SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)) η *
        (hm.dualCocycle (ξ * η⁻¹) η : ℂ)
    have hsum_pt : (fun η ↦ quantumFourierOfTraceClass hm S (ξ * η⁻¹) *
          quantumFourierOfTraceClass hm T η * (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) =
        fun η ↦ ∑ i : Fin n₁, ∑ j : Fin n₂, term i j η := by
      ext η; dsimp only [S, T, term]
      rw [quantumFourierOfTraceClass_sum, quantumFourierOfTraceClass_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
    have h_int : ∀ i j, Integrable (term i j) (hm.plancherelMeasure hirr hsq) := fun i j ↦
      integrable_twistedConvolution_traceClass hm hirr hsq _ _ ξ
    rw [twistedConvolution_apply, hsum_pt,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h_int i j]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa only [twistedConvolution_apply, term] using integral_finsetSum _ fun j _ ↦ h_int i j
  rw [hlhs, hrhs]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    quantumFourierOfCLM_rankOne_comp_rankOne hm hirr hsq (α₁ i) (β₁ i) (α₂ j) (β₂ j) ξ

/-- **Quantum Fourier Product Formula** (Fulsche and Galke, *J. Fourier Anal. Appl.* **31** (2025),
paper 13, Cor. 6.24): for every pair of trace-class operators `S T : SchattenEnd ℂ H 1 le_rfl` and
every `ξ : PontryaginDual G`,
`quantumFourierOfCLM hm (S.toContinuousLinearMap.comp T.toContinuousLinearMap) ξ =
  twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
    (quantumFourierOfTraceClass hm S) (quantumFourierOfTraceClass hm T) ξ`. -/
theorem quantumFourierOfCLM_comp_of_mem_traceClass {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (S T : SchattenEnd ℂ H 1 le_rfl)
    (ξ : PontryaginDual G) :
    quantumFourierOfCLM hm (S.toContinuousLinearMap.comp T.toContinuousLinearMap) ξ =
      twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm S) (quantumFourierOfTraceClass hm T) ξ := by
  let diff (A B : SchattenEnd ℂ H 1 le_rfl) : ℂ :=
    quantumFourierOfCLM hm (A.toContinuousLinearMap.comp B.toContinuousLinearMap) ξ -
      twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm A) (quantumFourierOfTraceClass hm B) ξ
  have hdiff_bound : ∀ A B : SchattenEnd ℂ H 1 le_rfl, ‖diff A B‖ ≤ 2 * (‖A‖ * ‖B‖) := fun A B ↦ by
    let AB : SchattenEnd ℂ H 1 le_rfl :=
      ⟨A.toContinuousLinearMap.comp B.toContinuousLinearMap, comp_schatten_one⟩
    have hlhs : ‖quantumFourierOfCLM hm AB.toContinuousLinearMap ξ‖ ≤ ‖A‖ * ‖B‖ := by
      rw [quantumFourierOfCLM_def, ← quantumFourierOfTraceClass_def hm AB ξ]
      exact (norm_quantumFourierOfTraceClass_le hm AB ξ).trans (norm_comp_schatten_one_le A B)
    linarith [norm_sub_le (quantumFourierOfCLM hm AB.toContinuousLinearMap ξ)
      (twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm A) (quantumFourierOfTraceClass hm B) ξ),
      norm_twistedConvolution_traceClass_le hm hirr hsq A B ξ]
  have hdiff_split : ∀ (S₁ S₂ T₁ T₂ : SchattenEnd ℂ H 1 le_rfl),
      diff S₁ T₁ - diff S₂ T₂ = diff (S₁ - S₂) T₁ + diff S₂ (T₁ - T₂) := fun S₁ S₂ T₁ T₂ ↦ by
    let mkC (A B : SchattenEnd ℂ H 1 le_rfl) : SchattenEnd ℂ H 1 le_rfl :=
      ⟨A.toContinuousLinearMap.comp B.toContinuousLinearMap, comp_schatten_one⟩
    have hP_eq : mkC S₁ T₁ - mkC S₂ T₂ = mkC (S₁ - S₂) T₁ + mkC S₂ (T₁ - T₂) :=
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective <| by
        simp [mkC, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
    have hqf : quantumFourierOfCLM hm (mkC S₁ T₁).toContinuousLinearMap ξ -
          quantumFourierOfCLM hm (mkC S₂ T₂).toContinuousLinearMap ξ =
        quantumFourierOfCLM hm (mkC (S₁ - S₂) T₁).toContinuousLinearMap ξ +
          quantumFourierOfCLM hm (mkC S₂ (T₁ - T₂)).toContinuousLinearMap ξ := by
      simp only [quantumFourierOfCLM_def, ← quantumFourierOfTraceClass_def,
        ← quantumFourierOfTraceClass_sub, hP_eq, quantumFourierOfTraceClass_add]
    have htc : twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
            (quantumFourierOfTraceClass hm S₁) (quantumFourierOfTraceClass hm T₁) ξ -
          twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
            (quantumFourierOfTraceClass hm S₂) (quantumFourierOfTraceClass hm T₂) ξ =
          twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
              (quantumFourierOfTraceClass hm (S₁ - S₂)) (quantumFourierOfTraceClass hm T₁) ξ +
            twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
              (quantumFourierOfTraceClass hm S₂) (quantumFourierOfTraceClass hm (T₁ - T₂)) ξ := by
      simp only [twistedConvolution_apply]
      rw [← integral_sub (integrable_twistedConvolution_traceClass hm hirr hsq S₁ T₁ ξ)
          (integrable_twistedConvolution_traceClass hm hirr hsq S₂ T₂ ξ),
        ← integral_add (integrable_twistedConvolution_traceClass hm hirr hsq (S₁ - S₂) T₁ ξ)
          (integrable_twistedConvolution_traceClass hm hirr hsq S₂ (T₁ - T₂) ξ)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by
        dsimp only; simp only [quantumFourierOfTraceClass_sub]; ring)
    dsimp only [diff]; linear_combination hqf - htc
  have hnorm_zero : ‖diff S T‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    let M₁ : ℝ := 2 * (‖T‖ + 1)
    obtain ⟨n₁, α₁, β₁, hS_lt⟩ := exists_finset_sum_rankOne_norm_sub_lt S
      (ε := (ε / 2) / M₁) (div_pos (half_pos hε) (by positivity))
    let S' := ∑ i : Fin n₁, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₁ i) (β₁ i)
    let M₂ : ℝ := 2 * (‖S'‖ + 1)
    obtain ⟨n₂, α₂, β₂, hT_lt⟩ := exists_finset_sum_rankOne_norm_sub_lt T
      (ε := (ε / 2) / M₂) (div_pos (half_pos hε) (by positivity))
    let T' := ∑ j : Fin n₂, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α₂ j) (β₂ j)
    have h0 : diff S' T' = 0 := sub_eq_zero.mpr
      (quantumFourierOfCLM_comp_finset_sum_rankOne hm hirr hsq n₁ n₂ α₁ β₁ α₂ β₂ ξ)
    have h_eq : diff S T = diff (S - S') T + diff S' (T - T') := by
      simpa [h0] using hdiff_split S S' T T'
    have h1 : ‖diff (S - S') T‖ ≤ ε / 2 := (hdiff_bound (S - S') T).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul hS_lt.le (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _) (by positivity)) two_pos.le).trans_eq (by dsimp [M₁]; field_simp)
    have h2 : ‖diff S' (T - T')‖ ≤ ε / 2 := (hdiff_bound S' (T - T')).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right zero_le_one) hT_lt.le
        (norm_nonneg _) (by positivity)) two_pos.le).trans_eq (by dsimp [M₂]; field_simp)
    rw [h_eq]; exact (norm_add_le _ _).trans (by linarith)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm_zero (norm_nonneg _)))

/-- **Quantum Fourier Product Formula** for trace-class operators bundled in `SchattenEnd`: if
`ST.toContinuousLinearMap = S.toContinuousLinearMap.comp T.toContinuousLinearMap`, then
`quantumFourierOfTraceClass hm ST ξ = twistedConvolution (hm.plancherelMeasure hirr hsq)
hm.dualCocycle (quantumFourierOfTraceClass hm S) (quantumFourierOfTraceClass hm T) ξ`. -/
theorem quantumFourierOfTraceClass_comp {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {S T ST : SchattenEnd ℂ H 1 le_rfl}
    (hST : ST.toContinuousLinearMap = S.toContinuousLinearMap.comp T.toContinuousLinearMap)
    (ξ : PontryaginDual G) :
    quantumFourierOfTraceClass hm ST ξ =
      twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (quantumFourierOfTraceClass hm S) (quantumFourierOfTraceClass hm T) ξ := by
  rw [quantumFourierOfTraceClass_def, hST, ← quantumFourierOfCLM_def]
  exact quantumFourierOfCLM_comp_of_mem_traceClass hm hirr hsq S T ξ

end TwistedConvolutionTraceClass

/-! ### Haar Inversion Invariance and $L^1$–Plancherel Compatibility -/

section Compatibility

section PlancherelCompat

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- Trace-inner-product identity for `quantumFourierPlancherel` on `S_2(H)`:
`⟪quantumFourierPlancherel hm hirr hsq A, quantumFourierPlancherel hm hirr hsq B⟫_ℂ =
  ((ContinuousLinearMap.adjoint A.toContinuousLinearMap).comp
    B.toContinuousLinearMap).operatorTrace`. -/
theorem inner_quantumFourierPlancherel_eq_operatorTrace {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (A B : SchattenEnd ℂ H 2 one_le_two) :
    ⟪quantumFourierPlancherel hm hirr hsq A, quantumFourierPlancherel hm hirr hsq B⟫_ℂ =
      ((ContinuousLinearMap.adjoint A.toContinuousLinearMap).comp
        B.toContinuousLinearMap).operatorTrace := by
  let Q := quantumFourierPlancherel hm hirr hsq
  have hn : ∀ z : Lp ℂ 2 (hm.plancherelMeasure hirr hsq), ((‖z‖ : ℂ) ^ 2) = ⟪z, z⟫_ℂ :=
    fun z ↦ by rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  have hpolQ : 4 * ⟪Q A, Q B⟫_ℂ = ((‖Q B + Q A‖ : ℂ) ^ 2 - (‖Q B - Q A‖ : ℂ) ^ 2 -
      Complex.I * (‖Q B - Complex.I • Q A‖ : ℂ) ^ 2 +
      Complex.I * (‖Q B + Complex.I • Q A‖ : ℂ) ^ 2) := by
    rw [hn, hn, hn, hn]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    linear_combination 2 * (⟪Q A, Q B⟫_ℂ - ⟪Q B, Q A⟫_ℂ) * Complex.I_sq
  have hnorm_hs : ∀ X : SchattenEnd ℂ H 2 one_le_two,
      ‖Q X‖ = X.toContinuousLinearMap.hilbertSchmidtNorm := fun X ↦
    (Q.norm_map X).trans (SchattenSpace.norm_two_eq_hilbertSchmidtNorm X)
  simp only [← map_add, ← map_sub, ← map_smul, hnorm_hs,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul] at hpolQ
  rw [ContinuousLinearMap.operatorTrace_adjoint_comp]
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
    (hpolQ.trans (ContinuousLinearMap.four_mul_hilbertSchmidtInner
      ((TauCeti.mem_schatten_two_iff_isHilbertSchmidt A.toContinuousLinearMap).mp
        A.mem_finiteSubmodule)
      ((TauCeti.mem_schatten_two_iff_isHilbertSchmidt B.toContinuousLinearMap).mp
        B.mem_finiteSubmodule)).symm)

/-- Integrability of the adjoint dual symbol
`ξ ↦ star (φ ξ⁻¹) * star (hm.dualCocycle ξ⁻¹ ξ : ℂ)`. -/
theorem integrable_adjoint_symbol {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {φ : PontryaginDual G → ℂ}
    (hφ : Integrable φ (hm.plancherelMeasure hirr hsq)) :
    Integrable (fun ξ : PontryaginDual G ↦
        star (φ ξ⁻¹) * star (hm.dualCocycle ξ⁻¹ ξ : ℂ))
      (hm.plancherelMeasure hirr hsq) := by
  let ν := hm.plancherelMeasure hirr hsq
  have : ν.Regular := hm.regular_plancherelMeasure hirr hsq
  have : ν.IsInvInvariant := Measure.IsHaarMeasure.isInvInvariant_of_regular ν
  have hinv_star : Integrable (fun ξ : PontryaginDual G ↦ star (φ ξ⁻¹)) ν :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hφ.comp_inv
  have hcoc_cont : Continuous fun ξ : PontryaginDual G ↦ star (hm.dualCocycle ξ⁻¹ ξ : ℂ) :=
    continuous_star.comp (continuous_subtypeVal.comp
      (hm.continuous_uncurry_dualCocycle.comp (continuous_inv.prodMk continuous_id)))
  exact hinv_star.norm.mono' (hinv_star.aestronglyMeasurable.mul hcoc_cont.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- Adjoint of `invQuantumFourier` under regular Haar measure:
`(invQuantumFourier hm hirr hsq φ hφ).adjoint = invQuantumFourier hm hirr hsq φ_adj hφ_adj`
where `φ_adj ξ = star (φ ξ⁻¹) * star (hm.dualCocycle ξ⁻¹ ξ : ℂ)`. -/
theorem adjoint_invQuantumFourier {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {φ : PontryaginDual G → ℂ}
    (hφ : Integrable φ (hm.plancherelMeasure hirr hsq))
    (hφ_adj : Integrable (fun ξ : PontryaginDual G ↦
        star (φ ξ⁻¹) * star (hm.dualCocycle ξ⁻¹ ξ : ℂ)) (hm.plancherelMeasure hirr hsq) :=
      integrable_adjoint_symbol hm hirr hsq hφ) :
    ContinuousLinearMap.adjoint (invQuantumFourier hm hirr hsq φ hφ) =
      invQuantumFourier hm hirr hsq
        (fun ξ : PontryaginDual G ↦ star (φ ξ⁻¹) * star (hm.dualCocycle ξ⁻¹ ξ : ℂ)) hφ_adj := by
  let ν := hm.plancherelMeasure hirr hsq
  have : ν.Regular := hm.regular_plancherelMeasure hirr hsq
  have : ν.IsInvInvariant := Measure.IsHaarMeasure.isInvInvariant_of_regular ν
  ext v; refine ext_inner_left ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right,
    inner_invQuantumFourier_left hm hirr hsq hφ w v,
    inner_invQuantumFourier_right hm hirr hsq hφ_adj w v]
  have hpt : (fun ξ : PontryaginDual G ↦ star (φ ξ) * ⟪hm.dualOp ξ w, v⟫_ℂ) =
      fun ξ ↦ star (φ ξ) * star (hm.dualCocycle ξ ξ⁻¹ : ℂ) * ⟪w, hm.dualOp ξ⁻¹ v⟫_ℂ := by
    ext ξ; rw [← ContinuousLinearMap.adjoint_inner_right (hm.dualOp ξ) w v]
    change star (φ ξ) * ⟪w, (star (hm.dualOp ξ)) v⟫_ℂ = _
    rw [hm.star_dualOp_eq_inv ξ, smul_apply, inner_smul_right, mul_assoc]
  rw [hpt, ← integral_inv_eq_self (μ := ν)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp only [inv_inv])

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma memLp_two_of_bdd {ν : Measure (PontryaginDual G)} {φ : PontryaginDual G → ℂ}
    (hφ_int : Integrable φ ν) {C : ℝ} (hφ_bd : ∀ ξ, ‖φ ξ‖ ≤ C) : MemLp φ 2 ν :=
  (memLp_two_iff_integrable_sq_norm hφ_int.aestronglyMeasurable).mpr <|
    (hφ_int.norm.const_mul C).mono' (hφ_int.aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right (hφ_bd ξ) (norm_nonneg _))

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma integrable_compact_mul_dualCocycle {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) {ν : Measure (PontryaginDual G)}
    [IsFiniteMeasureOnCompacts ν] {φ g : PontryaginDual G → ℂ}
    (hφc : Continuous φ) (hφs : HasCompactSupport φ) (hg : Integrable g ν ∨ MemLp g 2 ν) :
    Integrable (fun η : PontryaginDual G ↦ φ η⁻¹ * g η * (hm.dualCocycle η⁻¹ η : ℂ)) ν := by
  have hφinv_c : Continuous fun η : PontryaginDual G ↦ φ η⁻¹ := hφc.comp continuous_inv
  have hφinv_s : HasCompactSupport fun η : PontryaginDual G ↦ φ η⁻¹ :=
    hφs.comp_homeomorph (Homeomorph.inv (PontryaginDual G))
  obtain ⟨M, hM⟩ := hφinv_c.bounded_above_of_compact_support hφinv_s
  have hcoc_c : Continuous fun η : PontryaginDual G ↦ (hm.dualCocycle η⁻¹ η : ℂ) :=
    continuous_subtypeVal.comp
      (hm.continuous_uncurry_dualCocycle.comp (continuous_inv.prodMk continuous_id))
  rcases hg with hg1 | hg2
  · refine (hg1.norm.const_mul (max M 0)).mono'
      ((hφinv_c.aestronglyMeasurable.mul hg1.aestronglyMeasurable).mul
        hcoc_c.aestronglyMeasurable) (Filter.Eventually.of_forall fun η ↦ by
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
      exact mul_le_mul_of_nonneg_right ((hM η).trans (le_max_left _ _)) (norm_nonneg _))
  · have hφm_2 : MemLp (fun η : PontryaginDual G ↦ φ η⁻¹ * (hm.dualCocycle η⁻¹ η : ℂ)) 2 ν :=
      memLp_two_of_bdd ((hφinv_c.integrable_of_hasCompactSupport hφinv_s).norm.mono'
        (hφinv_c.aestronglyMeasurable.mul hcoc_c.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ ↦ by simp)) fun η ↦ by
        rw [norm_mul, Circle.norm_coe, mul_one]; exact (hM η).trans (le_max_left M 0)
    exact (hφm_2.integrable_mul hg2).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)

/-- **Uniqueness of Fourier symbols across $L^1(\nu_U)$ and $S_2(H)$**: if
`T : SchattenEnd ℂ H 2 one_le_two` and `ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)` satisfy
`invQuantumFourierL1 hm hirr hsq ψ = T.toContinuousLinearMap`, then `(ψ : PontryaginDual G → ℂ)`
agrees `ν_U`-almost everywhere with
`(quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ)`. -/
theorem ae_eq_quantumFourierPlancherel_of_invQuantumFourierL1_eq
    {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ)
    (T : SchattenEnd ℂ H 2 one_le_two) {ψ : Lp ℂ 1 (hm.plancherelMeasure hirr hsq)}
    (hEq : invQuantumFourierL1 hm hirr hsq ψ = T.toContinuousLinearMap) :
    (ψ : PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      (quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ) := by
  let ν := hm.plancherelMeasure hirr hsq
  have : ν.Regular := hm.regular_plancherelMeasure hirr hsq
  have : ν.IsMulRightInvariant := IsMulLeftInvariant.isMulRightInvariant
  let fLp : Lp ℂ 2 ν := quantumFourierPlancherel hm hirr hsq T
  have h_test : ∀ (φ : PontryaginDual G → ℂ), Continuous φ → HasCompactSupport φ →
      ∫ η : PontryaginDual G, φ η⁻¹ * (ψ : PontryaginDual G → ℂ) η *
          (hm.dualCocycle η⁻¹ η : ℂ) ∂ν =
        ∫ η : PontryaginDual G, φ η⁻¹ * (fLp : PontryaginDual G → ℂ) η *
          (hm.dualCocycle η⁻¹ η : ℂ) ∂ν := fun φ hφc hφs ↦ by
    obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hφs
    have hφ_bd : ∀ ξ, ‖φ ξ‖ ≤ max C 0 := fun ξ ↦ (hC ξ).trans (le_max_left _ _)
    have hφ_int : Integrable φ ν := hφc.integrable_of_hasCompactSupport hφs
    have hφ2 : MemLp φ 2 ν := memLp_two_of_bdd hφ_int hφ_bd
    let S := (quantumFourierPlancherel hm hirr hsq).symm (hφ2.toLp φ)
    have hS_clm : S.toContinuousLinearMap = invQuantumFourier hm hirr hsq φ hφ_int :=
      eq_invQuantumFourier_of_ae_eq hm hirr hsq S hφ_int
        (((quantumFourierPlancherel hm hirr hsq).apply_symm_apply (hφ2.toLp φ)).symm ▸
          hφ2.coeFn_toLp)
    let convψ := twistedConvolution ν hm.dualCocycle φ (ψ : PontryaginDual G → ℂ)
    have hconvψ_int : Integrable convψ ν := integrable_twistedConvolution
      hm.continuous_uncurry_dualCocycle hφ_int (L1.integrable_coeFn ψ)
    have hconvψ_2 : MemLp convψ 2 ν := memLp_two_of_bdd hconvψ_int (C := max C 0 * ‖ψ‖) fun ξ ↦ by
      refine (norm_twistedConvolution_le ν hm.dualCocycle φ _ ξ).trans ?_
      rw [L1.norm_eq_integral_norm, ← integral_const_mul]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (norm_nonneg _) (norm_nonneg _))
        ((L1.integrable_coeFn ψ).norm.const_mul (max C 0)) (Filter.Eventually.of_forall fun η ↦
          mul_le_mul_of_nonneg_right (hφ_bd (ξ * η⁻¹)) (norm_nonneg _))
    let ST₁ : SchattenEnd ℂ H 1 le_rfl := ⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap,
      TauCeti.OperatorIdealFamily.comp_mem_finiteSubmodule_schatten
        one_le_two one_le_two le_rfl (by norm_num) S.mem_finiteSubmodule T.mem_finiteSubmodule⟩
    have hST₂_eq : ST₁.ofLe one_le_two one_le_two =
        (quantumFourierPlancherel hm hirr hsq).symm (hconvψ_2.toLp convψ) := by
      apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
      have hR : ((quantumFourierPlancherel hm hirr hsq).symm
          (hconvψ_2.toLp convψ)).toContinuousLinearMap =
          invQuantumFourier hm hirr hsq convψ hconvψ_int :=
        eq_invQuantumFourier_of_ae_eq hm hirr hsq _ hconvψ_int
          (((quantumFourierPlancherel hm hirr hsq).apply_symm_apply (hconvψ_2.toLp convψ)).symm ▸
            hconvψ_2.coeFn_toLp)
      rw [hR, TauCeti.SchattenSpace.toContinuousLinearMap_ofLe]
      change S.toContinuousLinearMap.comp T.toContinuousLinearMap = _
      rw [hS_clm, ← hEq, invQuantumFourierL1_apply,
        ← invQuantumFourier_twistedConvolution hm hirr hsq hφ_int (L1.integrable_coeFn ψ)
          hconvψ_int]
    have hae1 : (quantumFourierPlancherel hm hirr hsq
        (ST₁.ofLe one_le_two one_le_two) : PontryaginDual G → ℂ) =ᵐ[ν] convψ := by
      rw [hST₂_eq, (quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
      exact hconvψ_2.coeFn_toLp
    have hconvψ_cont1 : ContinuousAt convψ 1 := by
      rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
      let Gf : PontryaginDual G → PontryaginDual G → ℂ :=
        fun ξ η ↦ φ (ξ * η⁻¹) * (hm.dualCocycle (ξ * η⁻¹) η : ℂ)
      have hG_cont : Continuous (Function.uncurry Gf) :=
        (hφc.comp (continuous_fst.mul continuous_snd.inv)).mul
          (continuous_subtypeVal.comp (hm.continuous_uncurry_dualCocycle.comp
            ((continuous_fst.mul continuous_snd.inv).prodMk continuous_snd)))
      obtain ⟨t_sig, ht_sig, hψ_t⟩ :=
        (L1.integrable_coeFn ψ).aefinStronglyMeasurable.exists_isSigmaCompact
      obtain ⟨K₀, htK₀, hK₀_sig⟩ := ht_sig.exists_openSubgroup
      have hψ_out := ae_restrict_of_ae_restrict_of_subset (Set.compl_subset_compl.mpr htK₀) hψ_t
      let ν₀ : Measure K₀ := ν.comap (Subtype.val : K₀ → PontryaginDual G)
      have : SigmaCompactSpace K₀ := isSigmaCompact_iff_sigmaCompactSpace.mp hK₀_sig
      have : ν₀.Regular := Measure.Regular.comap' ν K₀.isOpen.isOpenEmbedding_subtypeVal
      have hme : MeasurableEmbedding (Subtype.val : K₀ → PontryaginDual G) :=
        MeasurableEmbedding.subtypeVal K₀.isOpen.measurableSet
      have hrange : Set.range (Subtype.val : K₀ → PontryaginDual G) = (K₀ : Set _) :=
        Subtype.range_coe
      have hψ₀_int : Integrable (fun y : K₀ ↦ (ψ : PontryaginDual G → ℂ) y.val) ν₀ := by
        change Integrable ((ψ : PontryaginDual G → ℂ) ∘ (Subtype.val : K₀ → PontryaginDual G)) ν₀
        rw [← hme.integrable_map_iff, hme.map_comap, hrange]; exact (L1.integrable_coeFn ψ).restrict
      let M : ℝ := max C 0 + 1
      let I : ℝ := ∫ y : K₀, ‖(ψ : PontryaginDual G → ℂ) y.val‖ ∂ν₀ + 1
      have hM : 0 < M := by positivity
      have hI : 0 < I := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
      have hG_bd : ∀ ξ η, ‖Gf ξ η‖ ≤ M := fun ξ η ↦ by
        dsimp only [Gf]; rw [norm_mul, Circle.norm_coe, mul_one]
        exact (hφ_bd (ξ * η⁻¹)).trans (le_add_of_nonneg_right zero_le_one)
      have hint_G : ∀ ξ₀, Integrable (fun y : K₀ ↦ Gf ξ₀ y.val * (ψ : PontryaginDual G → ℂ) y.val)
          ν₀ := fun ξ₀ ↦ (hψ₀_int.norm.const_mul M).mono'
        ((hG_cont.comp (continuous_const.prodMk continuous_subtypeVal)).aestronglyMeasurable.mul
          hψ₀_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hG_bd ξ₀ y.val) (norm_nonneg _))
      let δ₁ : ℝ := ε / (4 * M); let δ₂ : ℝ := ε / (2 * I)
      have hδ₁ : 0 < δ₁ := by positivity
      have hδ₂ : 0 < δ₂ := by positivity
      obtain ⟨u, hus, hu_lint, _, hu_int⟩ := hψ₀_int.exists_hasCompactSupport_lintegral_sub_le
        (ε := ENNReal.ofReal δ₁) (ENNReal.ofReal_pos.mpr hδ₁).ne'
      have hψ_u : Integrable (fun y : K₀ ↦ (ψ : PontryaginDual G → ℂ) y.val - u y) ν₀ :=
        hψ₀_int.sub hu_int
      have h_sub_le : ∫ y : K₀, ‖(ψ : PontryaginDual G → ℂ) y.val - u y‖ ∂ν₀ ≤ δ₁ := by
        rw [← ENNReal.ofReal_le_ofReal_iff hδ₁.le, ofReal_integral_norm_eq_lintegral_eNorm hψ_u]
        exact hu_lint
      have hnhds : ∀ y : K₀, ∃ U ∈ 𝓝 (1 : PontryaginDual G), ∃ V ∈ 𝓝 y,
          ∀ ξ ∈ U, ∀ y' ∈ V, ‖Gf ξ y'.val - Gf 1 y.val‖ < δ₂ / 2 := fun y ↦ by
        obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp
          ((hG_cont.continuousAt (x := (1, y.val))).preimage_mem_nhds
            (Metric.ball_mem_nhds (Gf 1 y.val) (half_pos hδ₂)))
        exact ⟨U, hU, Subtype.val ⁻¹' W, continuous_subtypeVal.continuousAt.preimage_mem_nhds hW,
          fun ξ hξ y' hy' ↦ by
            simpa only [Set.mem_preimage, Function.uncurry_apply_pair, Metric.mem_ball,
              dist_eq_norm] using hUW (Set.mk_mem_prod hξ hy')⟩
      choose U hU V hV hUV using hnhds
      obtain ⟨t, ht⟩ := hus.elim_nhds_subcover' (fun y (_ : y ∈ tsupport u) ↦ V y) fun y _ ↦ hV y
      have hU_mem : (⋂ y ∈ t, U y.val) ∈ 𝓝 (1 : PontryaginDual G) := by
        simpa using (Filter.biInter_mem t.finite_toSet).mpr fun y _ ↦ hU y.val
      filter_upwards [hU_mem] with ξ hξ
      have hG_diff_K : ∀ y' ∈ tsupport u, ‖Gf ξ y'.val - Gf 1 y'.val‖ < δ₂ := fun y' hy' ↦ by
        obtain ⟨y, hyt, hy'V⟩ := Set.mem_iUnion₂.mp (ht hy')
        have h1 := hUV y.val ξ ((Set.mem_iInter₂.mp hξ) y hyt) y' hy'V
        have h2 := hUV y.val 1 (mem_of_mem_nhds (hU y.val)) y' hy'V
        simpa only [sub_sub_sub_cancel_right, add_halves] using
          (norm_sub_le (Gf ξ y'.val - Gf 1 y.val) (Gf 1 y'.val - Gf 1 y.val)).trans_lt
            (add_lt_add h1 h2)
      have hconv_eq : convψ ξ - convψ 1 =
          ∫ y : K₀, (Gf ξ y.val - Gf 1 y.val) * (ψ : PontryaginDual G → ℂ) y.val ∂ν₀ := by
        have h_out : ∀ ξ₀, ∫ η, Gf ξ₀ η * (ψ : PontryaginDual G → ℂ) η ∂ν =
            ∫ y : K₀, Gf ξ₀ y.val * (ψ : PontryaginDual G → ℂ) y.val ∂ν₀ := fun ξ₀ ↦
          integral_eq_comap_subgroup_of_ae_out K₀ (hψ_out.mono fun η hη ↦ by simp [hη])
        simp only [convψ, twistedConvolution_apply]
        rw [show (fun η ↦ φ (ξ * η⁻¹) * (ψ : PontryaginDual G → ℂ) η *
              (hm.dualCocycle (ξ * η⁻¹) η : ℂ)) = fun η ↦ Gf ξ η * (ψ : PontryaginDual G → ℂ) η
            from funext fun η ↦ by dsimp [Gf]; ring,
          show (fun η ↦ φ (1 * η⁻¹) * (ψ : PontryaginDual G → ℂ) η *
              (hm.dualCocycle (1 * η⁻¹) η : ℂ)) = fun η ↦ Gf 1 η * (ψ : PontryaginDual G → ℂ) η
            from funext fun η ↦ by dsimp [Gf]; ring,
          h_out ξ, h_out 1, ← integral_sub (hint_G ξ) (hint_G 1)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
      have hle_pt : ∀ y : K₀, ‖(Gf ξ y.val - Gf 1 y.val) * (ψ : PontryaginDual G → ℂ) y.val‖ ≤
          δ₂ * ‖(ψ : PontryaginDual G → ℂ) y.val‖ +
            2 * M * ‖(ψ : PontryaginDual G → ℂ) y.val - u y‖ := fun y ↦ by
        rw [norm_mul]
        by_cases hy : y ∈ tsupport u
        · have h1 := mul_le_mul_of_nonneg_right (hG_diff_K y hy).le
            (norm_nonneg ((ψ : PontryaginDual G → ℂ) y.val))
          linarith [mul_nonneg (by positivity : 0 ≤ 2 * M)
            (norm_nonneg ((ψ : PontryaginDual G → ℂ) y.val - u y))]
        · have hbd : ‖Gf ξ y.val - Gf 1 y.val‖ ≤ 2 * M :=
            (norm_sub_le _ _).trans (by linarith [hG_bd ξ y.val, hG_bd 1 y.val])
          rw [image_eq_zero_of_notMem_tsupport hy, sub_zero]
          have h1 := mul_le_mul_of_nonneg_right hbd (norm_nonneg ((ψ : PontryaginDual G → ℂ) y.val))
          linarith [mul_nonneg hδ₂.le (norm_nonneg ((ψ : PontryaginDual G → ℂ) y.val))]
      rw [dist_eq_norm, hconv_eq]
      have hint_diff : Integrable
          (fun y : K₀ ↦ (Gf ξ y.val - Gf 1 y.val) * (ψ : PontryaginDual G → ℂ) y.val) ν₀ :=
        ((hint_G ξ).sub (hint_G 1)).congr (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [Pi.sub_apply]; ring)
      have h_int_add : ∫ y : K₀, (δ₂ * ‖(ψ : PontryaginDual G → ℂ) y.val‖ +
            2 * M * ‖(ψ : PontryaginDual G → ℂ) y.val - u y‖) ∂ν₀ =
          δ₂ * ∫ y : K₀, ‖(ψ : PontryaginDual G → ℂ) y.val‖ ∂ν₀ +
            2 * M * ∫ y : K₀, ‖(ψ : PontryaginDual G → ℂ) y.val - u y‖ ∂ν₀ := by
        rw [integral_add (hψ₀_int.norm.const_mul δ₂) (hψ_u.norm.const_mul (2 * M)),
          integral_const_mul, integral_const_mul]
      have h_bound : δ₂ * ∫ y : K₀, ‖(ψ : PontryaginDual G → ℂ) y.val‖ ∂ν₀ +
          2 * M * ∫ y : K₀, ‖(ψ : PontryaginDual G → ℂ) y.val - u y‖ ∂ν₀ < ε :=
        (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_add_one _) hδ₂)
          (mul_le_mul_of_nonneg_left h_sub_le (by positivity))).trans_eq
          (by dsimp only [δ₁, δ₂]; field_simp; ring)
      exact (norm_integral_le_integral_norm _).trans_lt
        ((integral_mono hint_diff.norm ((hψ₀_int.norm.const_mul δ₂).add
          (hψ_u.norm.const_mul (2 * M))) hle_pt).trans_lt (h_int_add.symm ▸ h_bound))
    have h0 : convψ 1 = quantumFourierOfTraceClass hm ST₁ 1 := by
      by_contra hne
      obtain ⟨U, V, hUo, hVo, h1U, h2V, hUV⟩ := t2_separation hne
      obtain ⟨W, hW_sub, hW_open, h1W⟩ := mem_nhds_iff.mp <|
        Filter.inter_mem (hconvψ_cont1.preimage_mem_nhds (hUo.mem_nhds h1U))
          ((continuous_quantumFourierOfTraceClass hm ST₁).continuousAt.preimage_mem_nhds
            (hVo.mem_nhds h2V))
      have h_ae : ∀ᵐ ξ ∂ν, ξ ∉ W := (hae1.symm.trans
        (quantumFourierPlancherel_ofLe_ae_eq hm hirr hsq ST₁)).mono fun ξ hξ hξW ↦
          hUV.ne_of_mem (hW_sub hξW).1 (hW_sub hξW).2 hξ
      exact absurd (measure_mono_null (fun _ hξ ↦ by simpa using hξ) (ae_iff.mp h_ae))
        (hW_open.measure_pos ν ⟨1, h1W⟩).ne'
    let φ_adj : PontryaginDual G → ℂ := fun ζ ↦ star (φ ζ⁻¹) * star (hm.dualCocycle ζ⁻¹ ζ : ℂ)
    have hφ_adj_int : Integrable φ_adj ν := integrable_adjoint_symbol hm hirr hsq hφ_int
    have hφ_adj_2 : MemLp φ_adj 2 ν := memLp_two_of_bdd hφ_adj_int (C := max C 0) fun ζ ↦ by
      dsimp only [φ_adj]; rw [norm_mul, norm_star, norm_star, Circle.norm_coe, mul_one]
      exact hφ_bd ζ⁻¹
    let S_adj := (quantumFourierPlancherel hm hirr hsq).symm (hφ_adj_2.toLp φ_adj)
    have hS_adj_clm :
        S_adj.toContinuousLinearMap = ContinuousLinearMap.adjoint S.toContinuousLinearMap := by
      rw [eq_invQuantumFourier_of_ae_eq hm hirr hsq S_adj hφ_adj_int
        (((quantumFourierPlancherel hm hirr hsq).apply_symm_apply (hφ_adj_2.toLp φ_adj)).symm ▸
          hφ_adj_2.coeFn_toLp), hS_clm, adjoint_invQuantumFourier hm hirr hsq hφ_int hφ_adj_int]
    have hQ_adj : (quantumFourierPlancherel hm hirr hsq S_adj : PontryaginDual G → ℂ) =ᵐ[ν]
        φ_adj := by
      rw [show quantumFourierPlancherel hm hirr hsq S_adj = hφ_adj_2.toLp φ_adj from
        (quantumFourierPlancherel hm hirr hsq).apply_symm_apply _]; exact hφ_adj_2.coeFn_toLp
    have htr_rhs : quantumFourierOfTraceClass hm ST₁ 1 =
        ∫ η : PontryaginDual G, φ η⁻¹ * (fLp : PontryaginDual G → ℂ) η *
          (hm.dualCocycle η⁻¹ η : ℂ) ∂ν := by
      rw [quantumFourierOfTraceClass_def, hm.dualOp_one, star_one,
        show ST₁.toContinuousLinearMap.comp (1 : H →L[ℂ] H) = ST₁.toContinuousLinearMap from
          ContinuousLinearMap.ext fun _ ↦ rfl]
      change (S.toContinuousLinearMap.comp T.toContinuousLinearMap).operatorTrace = _
      rw [← ContinuousLinearMap.adjoint_adjoint S.toContinuousLinearMap, ← hS_adj_clm,
        ← inner_quantumFourierPlancherel_eq_operatorTrace hm hirr hsq S_adj T,
        MeasureTheory.L2.inner_def]
      refine integral_congr_ae (hQ_adj.mono fun η hη ↦ ?_)
      dsimp only [fLp]; rw [RCLike.inner_apply, hη, ← RCLike.star_def]
      have hstar : star (φ_adj η) = φ η⁻¹ * (hm.dualCocycle η⁻¹ η : ℂ) := by
        dsimp only [φ_adj]; rw [star_mul', star_star, star_star, mul_comm]
      rw [hstar]; ring
    rw [htr_rhs] at h0; simpa only [convψ, twistedConvolution_apply, one_mul] using h0
  obtain ⟨t, ⟨K, hKc, rfl⟩, ht_out⟩ := exists_isSigmaCompact_forall_ae_eq_zero (μ := ν)
    (f := fun b : Bool ↦ if b then (ψ : PontryaginDual G → ℂ) else (fLp : PontryaginDual G → ℂ))
    (fun b ↦ match b with
      | false => (Lp.memLp fLp).aefinStronglyMeasurable (by simp)
      | true => (L1.integrable_coeFn ψ).aefinStronglyMeasurable)
  have hS_meas : MeasurableSet (⋃ n, K n) :=
    MeasurableSet.iUnion fun n ↦ (hKc n).isClosed.measurableSet
  have hK_ae : ∀ n : ℕ, ∀ᵐ η ∂ν, η ∈ K n →
      (ψ : PontryaginDual G → ℂ) η = (fLp : PontryaginDual G → ℂ) η := fun n ↦ by
    obtain ⟨χ, hχ1, _, hχs, -⟩ := exists_continuous_one_zero_of_isCompact (hKc n)
      isClosed_empty (Set.disjoint_empty _)
    have hχCc : Continuous fun η : PontryaginDual G ↦ (χ η⁻¹ : ℂ) :=
      Complex.continuous_ofReal.comp (χ.continuous.comp continuous_inv)
    have hχCs : HasCompactSupport fun η : PontryaginDual G ↦ (χ η⁻¹ : ℂ) :=
      (hχs.comp_homeomorph (Homeomorph.inv (PontryaginDual G))).comp_left Complex.ofReal_zero
    let h_χ : PontryaginDual G → ℂ := fun η ↦ (χ η : ℂ) * (hm.dualCocycle η⁻¹ η : ℂ) *
      ((ψ : PontryaginDual G → ℂ) η - (fLp : PontryaginDual G → ℂ) η)
    have hh_int : Integrable h_χ ν :=
      ((integrable_compact_mul_dualCocycle hm hχCc hχCs (Or.inl (L1.integrable_coeFn ψ))).sub
        (integrable_compact_mul_dualCocycle hm hχCc hχCs (Or.inr (Lp.memLp fLp)))).congr
        (Filter.Eventually.of_forall fun η ↦ by dsimp only [h_χ, Pi.sub_apply]; rw [inv_inv]; ring)
    have hh_zero : h_χ =ᵐ[ν] 0 :=
      hh_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero fun u huc hus ↦ by
        let φ : PontryaginDual G → ℂ := fun ζ ↦ ((u ζ⁻¹ * χ ζ⁻¹ : ℝ) : ℂ)
        have hφc : Continuous φ := Complex.continuous_ofReal.comp
          ((huc.comp continuous_inv).mul (χ.continuous.comp continuous_inv))
        have hφs : HasCompactSupport φ := (hus.mul_right.comp_homeomorph
          (Homeomorph.inv (PontryaginDual G))).comp_left Complex.ofReal_zero
        rw [show (fun η : PontryaginDual G ↦ u η • h_χ η) = fun η : PontryaginDual G ↦
            (φ η⁻¹ * (ψ : PontryaginDual G → ℂ) η * (hm.dualCocycle η⁻¹ η : ℂ)) -
              (φ η⁻¹ * (fLp : PontryaginDual G → ℂ) η * (hm.dualCocycle η⁻¹ η : ℂ)) by
          ext η; dsimp only [φ, h_χ]; rw [inv_inv, Complex.real_smul, Complex.ofReal_mul]; ring,
          integral_sub
            (integrable_compact_mul_dualCocycle hm hφc hφs (Or.inl (L1.integrable_coeFn ψ)))
            (integrable_compact_mul_dualCocycle hm hφc hφs (Or.inr (Lp.memLp fLp))),
          h_test φ hφc hφs, sub_self]
    filter_upwards [hh_zero] with η hη hηK
    dsimp only [h_χ, Pi.zero_apply] at hη
    rw [show χ η = 1 from hχ1 hηK, Complex.ofReal_one, one_mul] at hη
    exact sub_eq_zero.mp ((mul_eq_zero.mp hη).resolve_left (Circle.coe_ne_zero _))
  filter_upwards [ae_all_iff.mpr hK_ae,
    (ae_restrict_iff' hS_meas.compl).mp (show (ψ : PontryaginDual G → ℂ) =ᵐ[ν.restrict _] 0
      from by simpa using ht_out true),
    (ae_restrict_iff' hS_meas.compl).mp (show (fLp : PontryaginDual G → ℂ) =ᵐ[ν.restrict _] 0
      from by simpa using ht_out false)] with η hη hηψ hηf
  by_cases hmem : η ∈ ⋃ n, K n
  · obtain ⟨n, hηn⟩ := Set.mem_iUnion.mp hmem; exact hη n hηn
  · rw [hηψ hmem, hηf hmem]
end PlancherelCompat
end Compatibility
end QuantumHarmonic
