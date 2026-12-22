module

public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency.Laplacian
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication

/-!
# Sobolev Extensions of Pseudodifferential Operators, Bessel Shifts, and Embeddings

This module develops shared (under standard Lean axioms) operator infrastructure on Mathlib's
Bessel-potential spaces
`H^s(E, F)` and TauCeti's Kohn–Nirenberg quantization `Op(a)` of symbols
`a ∈ S^m_{1,0}(ℝⁿ; 𝓛(V, W))`.

In Section 1 (`namespace TauCeti`), we formalize Sobolev extensions `IsSobolevExtension s r a L`
characterizing continuous linear operators `L : H^s(ℝⁿ, V) →L[ℂ] H^r(ℝⁿ, W)` that agree with
`Op(a)` on Schwartz functions in the sense of tempered distributions, establish their uniqueness,
linearity, compatibility with Sobolev inclusions and symbol-order inclusions, dense-subspace
extension from Schwartz bounds, the isometric Bessel shift operators `besselShiftCLM s m`, and
the unique `H^0 → H^0` Sobolev extension of uniform spatial multipliers `Symbol.ofSpatial f hf`.

In Section 2 (`namespace BesselPotentialSpace`), we construct the continuous directional
differentiation operators `besselLineDerivCLM s v : H^s(E, F) →L[ℂ] H^{s - 1}(E, F)` and
`besselLineDerivToL2CLM s v : H^{s + 1}(E, F) →L[ℂ] L²(E, F)` with sharp operator-norm bound
`2π ‖v‖`, prove uniqueness from a.e. `L²` representatives, bundle the Sobolev embedding
`toZeroAtInftyCLM : H^s(E, F) →L[ℂ] C₀(E, F)` for `dim E < 2 s`, and prove uniform `L^∞`
boundedness of `C¹` functions with uniformly bounded Fréchet derivative agreeing a.e. with an
`L²` function.

## Main declarations

* `TauCeti.IsSobolevExtension`, `TauCeti.isSobolevExtension_def`, `TauCeti.isSobolevExtension_iff`,
  `TauCeti.isSobolevExtension_iff_quantizeUniformCLM`, `TauCeti.isSobolevExtension_zero`,
  `TauCeti.not_isSobolevExtension_id_of_zero`, `TauCeti.eq_of_isSobolevExtension`,
  `TauCeti.isSobolevExtension_comp_inclusion`, `TauCeti.isSobolevExtension_inclusion_comp`,
  `TauCeti.isSobolevExtension_add`, `TauCeti.isSobolevExtension_smul`,
  `TauCeti.isSobolevExtension_sub`, `TauCeti.isSobolevExtension_inclusion_symbol`
* `TauCeti.exists_sobolevExtension_norm_le_of_schwartz_bound`,
  `TauCeti.existsUnique_sobolevExtension_of_schwartz_bound`
* `TauCeti.besselShiftCLM`, `TauCeti.besselShiftCLM_def`, `TauCeti.toLp_besselShiftCLM`,
  `TauCeti.toDistr_besselShiftCLM`, `TauCeti.norm_besselShiftCLM_apply`,
  `TauCeti.besselShiftCLM_toBesselPotentialSpaceCLM`, `TauCeti.isSobolevExtension_besselShiftCLM`,
  `TauCeti.besselShiftCLM_comp_besselShiftCLM`, `TauCeti.besselShiftCLM_neg_cancel`
* `TauCeti.existsUnique_isSobolevExtension_spatialMul`
* `BesselPotentialSpace.besselLineDerivCLM`, `BesselPotentialSpace.toDistr_besselLineDerivCLM`,
  `BesselPotentialSpace.besselLineDerivCLM_toBesselPotentialSpaceCLM`,
  `BesselPotentialSpace.norm_besselLineDerivCLM_le`,
  `BesselPotentialSpace.isSobolevExtension_besselLineDerivCLM`
* `BesselPotentialSpace.besselLineDerivToL2CLM`, `BesselPotentialSpace.besselLineDerivToL2CLM_def`,
  `BesselPotentialSpace.besselLineDerivToL2CLM_apply`,
  `BesselPotentialSpace.besselLineDerivToL2CLM_toBesselPotentialSpaceCLM`,
  `BesselPotentialSpace.norm_besselLineDerivToL2CLM_le`,
  `BesselPotentialSpace.fourier_inclusion_besselLineDerivCLM_ae_eq`
* `BesselPotentialSpace.eq_of_inclusion_toLp_ae_eq`, `BesselPotentialSpace.toZeroAtInftyCLM`,
  `BesselPotentialSpace.ae_eq_toZeroAtInftyCLM`, `BesselPotentialSpace.toZeroAtInftyCLM_eq_iff`,
  `BesselPotentialSpace.toZeroAtInftyCLM_toBesselPotentialSpaceCLM`,
  `BesselPotentialSpace.toZeroAtInftyCLM_injective`
* `BesselPotentialSpace.exists_norm_le_of_fderiv_le_of_ae_eq_lp`,
  `BesselPotentialSpace.memLp_top_of_fderiv_le_of_ae_eq_lp`
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace LineDeriv ContDiff
  ZeroAtInfty Topology BoundedContinuousFunction

namespace TauCeti

/-! ### Sobolev extensions of Kohn–Nirenberg quantizations -/

section SobolevExtension

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {m : ℝ}

/-- A continuous linear operator `L : H^s(ℝⁿ, V) →L[ℂ] H^r(ℝⁿ, W)` is a Sobolev extension of the
Kohn–Nirenberg quantization `Op(a)` if on every Schwartz input `u ∈ 𝓢(ℝⁿ, V)`, the tempered
distribution `(L (ι_s u)).toDistr` pairs with every scalar Schwartz test function `φ` as
`∫ x, φ x • Op(a) u x`. -/
def IsSobolevExtension (s r : ℝ) (a : Symbol n V W m)
    (L : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{r}(CoordinateSpace n, W)) : Prop :=
  ∀ u : 𝓢(CoordinateSpace n, V), ∀ φ : 𝓢(CoordinateSpace n, ℂ),
    (L (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr φ =
      ∫ x, φ x • quantizeSchwartzValue a.coefficient u x

variable {s r : ℝ} {a : Symbol n V W m}
  {L : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{r}(CoordinateSpace n, W)}

/-- Definitional unfolding of `TauCeti.IsSobolevExtension`. -/
theorem isSobolevExtension_def :
    IsSobolevExtension s r a L ↔
      ∀ u : 𝓢(CoordinateSpace n, V), ∀ φ : 𝓢(CoordinateSpace n, ℂ),
        (L (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr φ =
          ∫ x, φ x • quantizeSchwartzValue a.coefficient u x :=
  Iff.rfl

/-- Pairing characterization of `TauCeti.IsSobolevExtension`. -/
@[simp, grind =]
theorem isSobolevExtension_iff :
    IsSobolevExtension s r a L ↔
      ∀ u : 𝓢(CoordinateSpace n, V), ∀ φ : 𝓢(CoordinateSpace n, ℂ),
        (L (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr φ =
          ∫ x, φ x • quantizeSchwartzValue a.coefficient u x :=
  Iff.rfl

/-- For a uniform symbol `a`, `L` is a Sobolev extension of `Op(a)` if and only if its action on
each Schwartz function `u` represents the Schwartz function `a.quantizeUniformCLM ha u` as a
tempered distribution. -/
theorem isSobolevExtension_iff_quantizeUniformCLM {ha : a.IsUniform} :
    IsSobolevExtension s r a L ↔
      ∀ u : 𝓢(CoordinateSpace n, V),
        (L (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr =
          (a.quantizeUniformCLM ha u : 𝓢'(CoordinateSpace n, W)) := by
  constructor
  · intro h u
    ext φ
    rw [h u φ, SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    simp [a.quantizeUniformCLM_apply]
  · intro h u φ
    rw [h u, SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
    simp [a.quantizeUniformCLM_apply]

/-- Non-vacuity witness: the zero operator `0 : H^s(ℝⁿ, V) →L[ℂ] H^r(ℝⁿ, W)` is a Sobolev
extension of the zero symbol of any order `m`. -/
theorem isSobolevExtension_zero (s r : ℝ) :
    IsSobolevExtension s r (0 : Symbol n V W m)
      (0 : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{r}(CoordinateSpace n, W)) := by
  intro u φ
  simp [Symbol.coefficient_zero]

/-- Non-tautology witness: on any nontrivial complex Banach space `V`, the identity operator on
`H^s(ℝⁿ, V)` is not a Sobolev extension of the zero symbol. -/
theorem not_isSobolevExtension_id_of_zero [Nontrivial V] (s : ℝ) :
    ¬ IsSobolevExtension s s (0 : Symbol n V V m)
        (ContinuousLinearMap.id ℂ H^{s}(CoordinateSpace n, V)) := by
  intro h
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let b : ContDiffBump (0 : CoordinateSpace n) := ⟨1, 2, one_pos, one_lt_two⟩
  let u : 𝓢(CoordinateSpace n, V) :=
    (b.hasCompactSupport.smul_right : HasCompactSupport fun x ↦ b x • v₀).toSchwartzMap
      (b.contDiff.smul contDiff_const)
  let φ : 𝓢(CoordinateSpace n, ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have h0 := h u φ
  simp only [ContinuousLinearMap.id_apply, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume, Symbol.coefficient_zero,
    quantizeSchwartzValue_zero_left, smul_zero, integral_zero] at h0
  have hint_eq : (∫ x : CoordinateSpace n, φ x • u x) =
      (∫ x : CoordinateSpace n, b x ^ 2) • v₀ := by
    rw [← integral_smul_const]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (b x : ℂ) • (b x • v₀) = b x ^ 2 • v₀
    rw [Complex.coe_smul, smul_smul, sq]
  rw [hint_eq, smul_eq_zero] at h0
  have hpos : 0 < ∫ x : CoordinateSpace n, b x ^ 2 := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) (b.continuous.pow 2)
      ((b.continuous.pow 2).integrable_of_hasCompactSupport
        (by simpa only [sq] using b.hasCompactSupport.mul_right (f := fun x ↦ b x)))
      (fun x ↦ sq_nonneg (b x)) ?_
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
    norm_num
  exact hv₀ (h0.resolve_left hpos.ne')

/-- Uniqueness of Sobolev extensions: any two continuous linear Sobolev extensions of the same
symbol coincide on all of `H^s(ℝⁿ, V)` by density of Schwartz functions. -/
theorem eq_of_isSobolevExtension
    {L₁ L₂ : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{r}(CoordinateSpace n, W)}
    (h₁ : IsSobolevExtension s r a L₁) (h₂ : IsSobolevExtension s r a L₂) :
    L₁ = L₂ :=
  BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext (ContinuousLinearMap.ext fun φ ↦ (h₁ u φ).trans (h₂ u φ).symm)

/-- Any continuous function `g : E → W` whose pointwise pairing `∫ x, φ x • g x` agrees with an
additive functional `T : 𝓢'(E, W)` on all Schwartz functions `φ` is integrable against every
Schwartz function `φ`. -/
private lemma integrable_smul_of_forall_eq_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {g : E → W} (hg : Continuous g) {T : 𝓢'(E, W)}
    (hT : ∀ φ : 𝓢(E, ℂ), T φ = ∫ x, φ x • g x) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x ↦ φ x • g x) := by
  by_contra hni
  have hzero : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, ψ x • g x = 0 := by
    intro ψ hψ hsupp
    let ψc : 𝓢(E, ℂ) :=
      (hsupp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ)
    have hψc_int : Integrable (fun x ↦ ψc x • g x) :=
      (ψc.continuous.smul hg).integrable_of_hasCompactSupport
        ((hsupp.comp_left Complex.ofReal_zero).smul_right)
    have hadd_ni : ¬ Integrable (fun x ↦ (φ + ψc) x • g x) := by
      intro hadd
      apply hni
      have heq : (fun x ↦ φ x • g x) =
          (fun x ↦ (φ + ψc) x • g x) - (fun x ↦ ψc x • g x) := by
        ext x
        simp [add_smul]
      rw [heq]
      exact hadd.sub hψc_int
    have h1 : T φ = 0 := by rw [hT φ, integral_undef hni]
    have h2 : T (φ + ψc) = 0 := by rw [hT (φ + ψc), integral_undef hadd_ni]
    have h3 : T ψc = 0 := by
      have hmap := map_add T φ ψc
      rw [h1, h2, zero_add] at hmap
      exact hmap.symm
    rw [hT ψc] at h3
    convert h3 using 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change ψ x • g x = (ψ x : ℂ) • g x
    rw [Complex.coe_smul]
  have hae : ∀ᵐ x ∂(volume : Measure E), g x = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable hzero
  have hge0 : g = fun _ ↦ 0 := (hg.ae_eq_iff_eq volume continuous_const).mp hae
  apply hni
  have hfun : (fun x ↦ φ x • g x) = 0 := by
    ext x
    rw [congrFun hge0 x, smul_zero, Pi.zero_apply]
  rw [hfun]
  exact integrable_zero _ _ _

/-- Additivity of Sobolev extensions in the symbol and operator. -/
theorem isSobolevExtension_add {b : Symbol n V W m}
    {L₁ L₂ : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{r}(CoordinateSpace n, W)}
    (h₁ : IsSobolevExtension s r a L₁) (h₂ : IsSobolevExtension s r b L₂) :
    IsSobolevExtension s r (a + b) (L₁ + L₂) := by
  intro u φ
  have hia : Integrable (fun x ↦ φ x • quantizeSchwartzValue a.coefficient u x) :=
    integrable_smul_of_forall_eq_integral (a.continuous_quantizeSchwartzValue_coefficient u)
      (h₁ u) φ
  have hib : Integrable (fun x ↦ φ x • quantizeSchwartzValue b.coefficient u x) :=
    integrable_smul_of_forall_eq_integral (b.continuous_quantizeSchwartzValue_coefficient u)
      (h₂ u) φ
  rw [add_apply, BesselPotentialSpace.toDistr_add, add_apply, h₁ u φ, h₂ u φ,
    ← integral_add hia hib]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  obtain ⟨Ca, -, hCa⟩ := a.exists_bound_coefficient_slice x
  obtain ⟨Cb, -, hCb⟩ := b.exists_bound_coefficient_slice x
  rw [Symbol.coefficient_add,
    quantizeSchwartzValue_add_left (a.continuous_coefficient_slice x).aestronglyMeasurable hCa
      (b.continuous_coefficient_slice x).aestronglyMeasurable hCb u, smul_add]

/-- Complex scalar homogeneity of Sobolev extensions in the symbol and operator. -/
theorem isSobolevExtension_smul (c : ℂ) (hL : IsSobolevExtension s r a L) :
    IsSobolevExtension s r (c • a) (c • L) := by
  intro u φ
  rw [smul_apply, BesselPotentialSpace.toDistr_smul, smul_apply, hL u φ, ← integral_smul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Symbol.coefficient_smul, quantizeSchwartzValue_smul_left, smul_comm]

/-- Subtractivity of Sobolev extensions in the symbol and operator. -/
theorem isSobolevExtension_sub {b : Symbol n V W m}
    {L₁ L₂ : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{r}(CoordinateSpace n, W)}
    (h₁ : IsSobolevExtension s r a L₁) (h₂ : IsSobolevExtension s r b L₂) :
    IsSobolevExtension s r (a - b) (L₁ - L₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ b, ← neg_one_smul ℂ L₂]
  exact isSobolevExtension_add h₁ (isSobolevExtension_smul (-1) h₂)

/-- Inclusion of a symbol into a higher order class preserves Sobolev extensions. -/
theorem isSobolevExtension_inclusion_symbol {m' : ℝ} (hm : m ≤ m') :
    IsSobolevExtension s r (Symbol.inclusion hm a) L ↔ IsSobolevExtension s r a L := by
  simp [IsSobolevExtension, Symbol.coefficient_inclusion]

end SobolevExtension

section SobolevExtensionInclusion

variable {n : ℕ} {m : ℝ}

/-- Precomposing a Sobolev extension `H^s → H^r` with the Sobolev inclusion `H^{s'} ↪ H^s`
(`s ≤ s'`) yields a Sobolev extension `H^{s'} → H^r` of the same symbol. -/
theorem isSobolevExtension_comp_inclusion {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] {s s' r : ℝ} (hs : s ≤ s') {a : Symbol n V W m}
    {L : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{r}(CoordinateSpace n, W)}
    (hL : IsSobolevExtension s r a L) :
    IsSobolevExtension s' r a (L ∘L BesselPotentialSpace.inclusion hs) := by
  intro u φ
  rw [ContinuousLinearMap.comp_apply, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    hL u φ]

/-- Postcomposing a Sobolev extension `H^s → H^r` with the Sobolev inclusion `H^r ↪ H^{r'}`
(`r' ≤ r`) yields a Sobolev extension `H^s → H^{r'}` of the same symbol. -/
theorem isSobolevExtension_inclusion_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {s r r' : ℝ} (hr : r' ≤ r) {a : Symbol n V W m}
    {L : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{r}(CoordinateSpace n, W)}
    (hL : IsSobolevExtension s r a L) :
    IsSobolevExtension s r' a (BesselPotentialSpace.inclusion hr ∘L L) := by
  intro u φ
  rw [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion, hL u φ]

end SobolevExtensionInclusion

/-! ### Dense-subspace extension from Schwartz bounds -/

section DenseExtension

variable {E V G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- Existence of a bounded extension `L : H^s(E, V) →L[ℂ] G` with `‖L‖ ≤ C` for any linear map
`T₀ : 𝓢(E, V) →ₗ[ℂ] G` satisfying `‖T₀ u‖ ≤ C * ‖ι_s u‖` on Schwartz functions. -/
theorem exists_sobolevExtension_norm_le_of_schwartz_bound {s C : ℝ} (hC : 0 ≤ C)
    (T₀ : 𝓢(E, V) →ₗ[ℂ] G)
    (hbound : ∀ u : 𝓢(E, V), ‖T₀ u‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) :
    ∃ L : H^{s}(E, V) →L[ℂ] G,
      (∀ u : 𝓢(E, V), L (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) = T₀ u) ∧ ‖L‖ ≤ C := by
  let ι := (SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := V) s 2).toLinearMap
  have hd : DenseRange ι := SchwartzMap.denseRange_toBesselPotentialSpaceCLM s ENNReal.ofNat_ne_top
  exact ⟨T₀.extendOfNorm ι, fun u ↦ LinearMap.extendOfNorm_eq hd ⟨C, hbound⟩ u,
    LinearMap.opNorm_extendOfNorm_le hd hC hbound⟩

/-- Existence and uniqueness of a bounded extension `L : H^s(E, V) →L[ℂ] G` with `‖L‖ ≤ C` for
any linear map `T₀ : 𝓢(E, V) →ₗ[ℂ] G` satisfying `‖T₀ u‖ ≤ C * ‖ι_s u‖` on Schwartz functions. -/
theorem existsUnique_sobolevExtension_of_schwartz_bound {s C : ℝ} (hC : 0 ≤ C)
    (T₀ : 𝓢(E, V) →ₗ[ℂ] G)
    (hbound : ∀ u : 𝓢(E, V), ‖T₀ u‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) :
    ∃! L : H^{s}(E, V) →L[ℂ] G,
      (∀ u : 𝓢(E, V), L (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) = T₀ u) ∧ ‖L‖ ≤ C := by
  obtain ⟨L, hL_eq, hL_norm⟩ := exists_sobolevExtension_norm_le_of_schwartz_bound hC T₀ hbound
  refine ⟨L, ⟨hL_eq, hL_norm⟩, fun L' ⟨hL'_eq, _⟩ ↦
    BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦
      (hL'_eq u).trans (hL_eq u).symm⟩

end DenseExtension

/-! ### Isometric Bessel shift operators -/

section BesselShift

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The isometric Bessel shift operator `J^m : H^s(ℝⁿ, V) →L[ℂ] H^{s - m}(ℝⁿ, V)` acting on
tempered distributions by `TemperedDistribution.besselPotential (CoordinateSpace n) V m` and
preserving the underlying `L²` Bessel representative. -/
def besselShiftCLM (s m : ℝ) :
    H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V) :=
  ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V s 2).trans
    (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V (s - m) 2).symm
    |>.toLinearIsometry.toContinuousLinearMap)

/-- Definitional unfolding of `TauCeti.besselShiftCLM`. -/
theorem besselShiftCLM_def (s m : ℝ) :
    (besselShiftCLM (n := n) (V := V) s m :
        H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)) =
      ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V s 2).trans
        (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V (s - m) 2).symm
        |>.toLinearIsometry.toContinuousLinearMap) := by
  rfl

/-- `besselShiftCLM s m` preserves the underlying Bessel-weighted `L²` representative. -/
@[simp, grind =]
theorem toLp_besselShiftCLM (s m : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    (besselShiftCLM s m u).toLp = u.toLp := by
  rw [← BesselPotentialSpace.toLpₗᵢ_apply]
  simp [besselShiftCLM]

/-- On tempered distributions, `besselShiftCLM s m` acts as the Bessel potential `Λ^m`. -/
@[simp, grind =]
theorem toDistr_besselShiftCLM (s m : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    (besselShiftCLM s m u).toDistr =
      TemperedDistribution.besselPotential (CoordinateSpace n) V m u.toDistr := by
  simp only [besselShiftCLM, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply,
    BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_symm_apply,
    ← u.bessel_toDistr_eq_toLp, TemperedDistribution.besselPotential_besselPotential_apply]
  congr 2
  ring

/-- `besselShiftCLM s m` is an isometry `H^s → H^{s - m}`. -/
@[simp, grind =]
theorem norm_besselShiftCLM_apply (s m : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    ‖besselShiftCLM s m u‖ = ‖u‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, toLp_besselShiftCLM,
    BesselPotentialSpace.norm_toLp_eq]

/-- Action of `besselShiftCLM s m` on Schwartz functions as the Fourier multiplier `⟨ξ⟩^m`. -/
@[simp]
theorem besselShiftCLM_toBesselPotentialSpaceCLM (s m : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    besselShiftCLM s m (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2
        (SchwartzMap.fourierMultiplierCLM V
          (fun ξ : CoordinateSpace n ↦ (((1 + ‖ξ‖ ^ 2) ^ (m / 2) : ℝ) : ℂ)) u) := by
  apply BesselPotentialSpace.ext
  rw [toDistr_besselShiftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.besselPotential_toTemperedDistributionCLM_eq]

/-- The Bessel shift `besselShiftCLM s m` is a Sobolev extension of the Bessel-potential symbol
`Symbol.besselPotential m`. -/
theorem isSobolevExtension_besselShiftCLM (s m : ℝ) :
    IsSobolevExtension s (s - m) (Symbol.besselPotential m : Symbol n V V m)
      (besselShiftCLM s m) := by
  intro u φ
  rw [besselShiftCLM_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Symbol.quantizeSchwartzValue_besselPotential]

/-- Composition of Bessel shifts adds their orders, up to the canonical order-copy map. -/
theorem besselShiftCLM_comp_besselShiftCLM (s m₁ m₂ : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    (besselShiftCLM (s - m₁) m₂ (besselShiftCLM s m₁ u)).copy (s - (m₁ + m₂)) (by ring) =
      besselShiftCLM s (m₁ + m₂) u := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_besselShiftCLM,
    toDistr_besselShiftCLM, toDistr_besselShiftCLM,
    TemperedDistribution.besselPotential_besselPotential_apply]

/-- Applying `besselShiftCLM (s - m) (-m)` after `besselShiftCLM s m` recovers the original
element of `H^s(ℝⁿ, V)`, up to the canonical order-copy map. -/
theorem besselShiftCLM_neg_cancel (s m : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    (besselShiftCLM (s - m) (-m) (besselShiftCLM s m u)).copy s (by ring) = u := by
  apply BesselPotentialSpace.ext
  rw [BesselPotentialSpace.toDistr_copy _ (by ring), toDistr_besselShiftCLM,
    toDistr_besselShiftCLM, TemperedDistribution.besselPotential_besselPotential_apply,
    add_neg_cancel, TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]

end BesselShift

/-! ### Uniform spatial multipliers on `H^0` -/

section SpatialMul

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- Every uniform smooth operator-valued spatial multiplier `f : ℝⁿ → (V →L[ℂ] W)` admits a unique
Sobolev extension `L : H^0(ℝⁿ, V) →L[ℂ] H^0(ℝⁿ, W)` of `Symbol.ofSpatial f hf`. -/
theorem existsUnique_isSobolevExtension_spatialMul (f : CoordinateSpace n → V →L[ℂ] W)
    (hf : ContDiff ℝ ∞ f) (ha : (Symbol.ofSpatial f hf).IsUniform) :
    ∃! L : H^{0}(CoordinateSpace n, V) →L[ℂ] H^{0}(CoordinateSpace n, W),
      IsSobolevExtension 0 0 (Symbol.ofSpatial f hf) L := by
  obtain ⟨C, hC⟩ := (Symbol.isUniform_ofSpatial_iff hf).1 ha []
  have hCf : ∀ x : CoordinateSpace n, ‖f x‖ ≤ C := fun x ↦ by simpa [coordinateDeriv_nil] using hC x
  let F : CoordinateSpace n →ᵇ (V →L[ℂ] W) :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous C hCf
  let L : H^{0}(CoordinateSpace n, V) →L[ℂ] H^{0}(CoordinateSpace n, W) :=
    ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) W 0 2).symm.toContinuousLinearEquiv :
        Lp W 2 (volume : Measure (CoordinateSpace n)) →L[ℂ] H^{0}(CoordinateSpace n, W)) ∘L
      F.mulLp (volume : Measure (CoordinateSpace n)) 2 ENNReal.ofNat_ne_top ∘L
      ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V 0 2).toContinuousLinearEquiv :
        H^{0}(CoordinateSpace n, V) →L[ℂ] Lp V 2 (volume : Measure (CoordinateSpace n)))
  have hL : IsSobolevExtension 0 0 (Symbol.ofSpatial f hf) L := by
    intro u φ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero,
      BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [F.coeFn_mulLp ENNReal.ofNat_ne_top (u.toLp 2),
      u.coeFn_toLp (p := 2) (by norm_num) volume] with
      x hxF hxu
    rw [hxF, hxu, show (Symbol.ofSpatial f hf).coefficient = fun p ↦ f p.1 from
      funext (Symbol.coefficient_ofSpatial f hf), quantizeSchwartzValue_comp_fst]
    rfl
  exact ⟨L, hL, fun L' hL' ↦ eq_of_isSobolevExtension hL' hL⟩

end SpatialMul

end TauCeti

namespace BesselPotentialSpace

/-! ### Directional derivatives on Bessel-potential spaces -/

/-- Pointwise bound on the normalized directional-derivative Fourier multiplier
`ξ ↦ 2πi ⟪ξ, v⟫ ⟨ξ⟩⁻¹`. -/
private lemma norm_lineDerivMultiplier_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v ξ : E) :
    ‖(2 * π * Complex.I) * ((((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * ⟪ξ, v⟫ : ℝ) : ℂ))‖ ≤
      2 * π * ‖v‖ := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  have hcs : |⟪ξ, v⟫| ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖v‖ := by
    refine (abs_real_inner_le_norm ξ v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hinv : (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hpos]
    norm_num
  calc 2 * π * ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * |⟪ξ, v⟫|)
      ≤ 2 * π * ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖v‖)) := by
        gcongr
    _ = 2 * π * (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) * ‖v‖) := by ring
    _ = 2 * π * ‖v‖ := by rw [hinv, one_mul]

section LineDeriv

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The weighted Fourier transform of `∂_v u` at order `s - 1` is represented by an `L²` function
of norm at most `2π ‖v‖ ‖u‖_{H^s}`. -/
private lemma exists_smulLeftCLM_fourier_lineDerivOp_eq_and_norm_le (s : ℝ) (v : E)
    (u : H^{s}(E, F)) :
    ∃ G : Lp F 2 (volume : Measure E),
      TemperedDistribution.smulLeftCLM F (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) : ℝ) : ℂ))
          (𝓕 (∂_{v} u.toDistr)) = G ∧
        ‖G‖ ≤ 2 * π * ‖v‖ * ‖u‖ := by
  set w : E → ℂ := fun ξ ↦ (2 * π * Complex.I) *
    ((((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * ⟪ξ, v⟫ : ℝ) : ℂ))
  have hw : w.HasTemperateGrowth := by fun_prop
  set G₀ : Lp F 2 (volume : Measure E) := 𝓕 u.toLp
  have hG₀ : TemperedDistribution.smulLeftCLM F
      (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u.toDistr) = G₀ := by
    rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply, u.bessel_toDistr_eq_toLp,
      Lp.fourier_toTemperedDistribution_eq]
  have hmem : MemLp (fun ξ ↦ w ξ • G₀ ξ) 2 (volume : Measure E) :=
    (Lp.memLp G₀).of_le_mul (c := 2 * π * ‖v‖)
      (hw.1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable G₀))
      (.of_forall fun ξ ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_lineDerivMultiplier_le v ξ) (norm_nonneg _))
  refine ⟨hmem.toLp, ?_, ?_⟩
  · have hinner : (fun ξ : E ↦ (⟪ξ, v⟫ : ℂ)).HasTemperateGrowth := by fun_prop
    have hweight :
        (2 * π * Complex.I) •
          ((fun ξ : E ↦ (⟪ξ, v⟫ : ℂ)) *
            fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) : ℝ) : ℂ)) =
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) * w := by
      ext ξ
      simp only [w, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      have hrpow : (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) =
          (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
        congr 1
        ring
      rw [hrpow, Complex.ofReal_mul]
      ring
    rw [TemperedDistribution.fourier_lineDerivOp_eq, map_smul,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (g₁ := fun ξ : E ↦ (⟪ξ, v⟫ : ℂ))
        hinner (by fun_prop),
      ← smul_apply, ← TemperedDistribution.smulLeftCLM_smul (by fun_prop), hweight,
      ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
        (g₁ := fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (by fun_prop) hw, hG₀]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ by simp only [hξ])
  · rw [← norm_toLp_eq, ← Lp.norm_fourier_eq u.toLp]
    refine Lp.norm_le_mul_norm_of_ae_le_mul (hmem.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    rw [hξ, norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_lineDerivMultiplier_le v ξ) (norm_nonneg _)

/-- Distributional directional differentiation `∂_v : H^s(E, F) →L[ℂ] H^{s - 1}(E, F)` along
`v ∈ E` as a bounded linear operator of norm at most `2π ‖v‖`. -/
def besselLineDerivCLM (s : ℝ) (v : E) : H^{s}(E, F) →L[ℂ] H^{s - 1}(E, F) :=
  LinearMap.mkContinuous
    { toFun u := (u.memSobolev_toDistr.lineDerivOp (m := v)).toBesselPotentialSpace
      map_add' u₁ u₂ := ext (by simp [LineDeriv.lineDerivOp_add])
      map_smul' c u := ext (by simp [LineDeriv.lineDerivOp_smul]) }
    (2 * π * ‖v‖) fun u ↦ by
      obtain ⟨G, hG, hle⟩ := exists_smulLeftCLM_fourier_lineDerivOp_eq_and_norm_le s v u
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (norm_eq_of_smulLeftCLM_fourier_eq ?_).trans_le hle
      rwa [MemSobolev.toBesselPotentialSpace_toDistr]

/-- On tempered distributions, `besselLineDerivCLM s v` acts as the directional derivative `∂_v`. -/
@[simp, grind =]
theorem toDistr_besselLineDerivCLM (s : ℝ) (v : E) (u : H^{s}(E, F)) :
    (besselLineDerivCLM s v u).toDistr = ∂_{v} u.toDistr :=
  MemSobolev.toBesselPotentialSpace_toDistr _

/-- Action of `besselLineDerivCLM s v` on Schwartz functions. -/
@[simp]
theorem besselLineDerivCLM_toBesselPotentialSpaceCLM (s : ℝ) (v : E) (u : 𝓢(E, F)) :
    besselLineDerivCLM s v (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - 1) 2 (∂_{v} u) := by
  apply ext
  rw [toDistr_besselLineDerivCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq]

/-- The operator norm of `besselLineDerivCLM s v : H^s(E, F) →L[ℂ] H^{s - 1}(E, F)` is at most
`2π ‖v‖`. -/
theorem norm_besselLineDerivCLM_le (s : ℝ) (v : E) :
    ‖besselLineDerivCLM (E := E) (F := F) s v‖ ≤ 2 * π * ‖v‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The directional derivative operator `besselLineDerivCLM s v` is a Sobolev extension of the
order-1 symbol `i ⟪ξ, v⟫ = (Complex.I : ℂ) • Symbol.ofInner v`. -/
theorem isSobolevExtension_besselLineDerivCLM {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (s : ℝ) (v : TauCeti.CoordinateSpace n) :
    TauCeti.IsSobolevExtension s (s - 1) ((Complex.I : ℂ) • TauCeti.Symbol.ofInner (V := V) v)
      (besselLineDerivCLM (F := V) s v) := by
  intro u φ
  rw [besselLineDerivCLM_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Symbol.coefficient_smul,
    TauCeti.quantizeSchwartzValue_smul_left (Complex.I : ℂ)
      (TauCeti.Symbol.ofInner (V := V) v).coefficient u x,
    TauCeti.Symbol.quantizeSchwartzValue_ofInner (V := V) v u x]
  congr 1
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- The Bessel-weighted directional derivative `J^s ∂_v : H^{s + 1}(E, F) →L[ℂ] L²(E, F)`,
realized as the `L²` Bessel representative of `besselLineDerivCLM (s + 1) v`. -/
def besselLineDerivToL2CLM (s : ℝ) (v : E) :
    H^{s + 1}(E, F) →L[ℂ] Lp F 2 (volume : Measure E) :=
  (toLpₗᵢ E F (s + 1 - 1) 2).toLinearIsometry.toContinuousLinearMap ∘L
    besselLineDerivCLM (s + 1) v

/-- Definitional unfolding of `BesselPotentialSpace.besselLineDerivToL2CLM`. -/
theorem besselLineDerivToL2CLM_def (s : ℝ) (v : E) :
    besselLineDerivToL2CLM (E := E) (F := F) s v =
      (toLpₗᵢ E F (s + 1 - 1) 2).toLinearIsometry.toContinuousLinearMap ∘L
        besselLineDerivCLM (s + 1) v := by
  rfl

/-- Evaluation formula for `besselLineDerivToL2CLM s v u`. -/
@[simp, grind =]
theorem besselLineDerivToL2CLM_apply (s : ℝ) (v : E) (u : H^{s + 1}(E, F)) :
    besselLineDerivToL2CLM s v u = (besselLineDerivCLM (s + 1) v u).toLp := by
  simp [besselLineDerivToL2CLM]

/-- Action of `besselLineDerivToL2CLM s v` on Schwartz functions. -/
theorem besselLineDerivToL2CLM_toBesselPotentialSpaceCLM (s : ℝ) (v : E) (u : 𝓢(E, F)) :
    besselLineDerivToL2CLM s v (SchwartzMap.toBesselPotentialSpaceCLM (s + 1) 2 u) =
      (SchwartzMap.fourierMultiplierCLM F
        (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (∂_{v} u)).toLp 2 := by
  simp

/-- The operator norm of `besselLineDerivToL2CLM s v : H^{s + 1}(E, F) →L[ℂ] L²(E, F)` is at most
`2π ‖v‖`. -/
theorem norm_besselLineDerivToL2CLM_le (s : ℝ) (v : E) :
    ‖besselLineDerivToL2CLM (E := E) (F := F) s v‖ ≤ 2 * π * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [besselLineDerivToL2CLM_apply, norm_toLp_eq]
  exact (besselLineDerivCLM (s + 1) v).le_of_opNorm_le (norm_besselLineDerivCLM_le (s + 1) v) u

/-- Fourier transform of the `L²` representative of `besselLineDerivCLM s v u` for `s ≥ 1`:
`𝓕(∂_v u)(ξ) = 2πi ⟪ξ, v⟫ • 𝓕(u)(ξ)` almost everywhere in `L²(E, F)`. -/
theorem fourier_inclusion_besselLineDerivCLM_ae_eq {s : ℝ} (hs : 1 ≤ s) (v : E)
    (u : H^{s}(E, F)) :
    ((𝓕 (inclusion (sub_nonneg.mpr hs) (besselLineDerivCLM s v u)).toLp :
        Lp F 2 (volume : Measure E)) : E → F) =ᵐ[volume]
      fun ξ ↦ (2 * π * Complex.I * (inner ℝ ξ v : ℂ)) •
        ((𝓕 (inclusion (zero_le_one.trans hs) u).toLp :
          Lp F 2 (volume : Measure E)) : E → F) ξ := by
  let f₀ : Lp F 2 (volume : Measure E) := (inclusion (zero_le_one.trans hs) u).toLp
  let df₀ : Lp F 2 (volume : Measure E) := (inclusion (sub_nonneg.mpr hs)
    (besselLineDerivCLM s v u)).toLp
  let w₁ : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
  let w₂ : E → ℂ := fun ξ ↦
    (2 * π * Complex.I) * ((((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * inner ℝ ξ v : ℝ) : ℂ))
  have hw₁ : w₁.HasTemperateGrowth := by fun_prop
  have hw₂ : w₂.HasTemperateGrowth := by fun_prop
  let Fdf₀ : Lp F 2 (volume : Measure E) := 𝓕 df₀
  let Ff₀ : Lp F 2 (volume : Measure E) := 𝓕 f₀
  have hm₁ : MemLp (fun ξ ↦ w₁ ξ • (Fdf₀ : E → F) ξ) 2 volume :=
    (Lp.memLp Fdf₀).of_le_mul (c := 1)
      (hw₁.1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable Fdf₀))
      (.of_forall fun ξ ↦ by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [norm_nonneg ξ]) (by norm_num))
          (norm_nonneg _))
  have hm₂ : MemLp (fun ξ ↦ w₂ ξ • (Ff₀ : E → F) ξ) 2 volume :=
    (Lp.memLp Ff₀).of_le_mul (c := 2 * π * ‖v‖)
      (hw₂.1.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable Ff₀))
      (.of_forall fun ξ ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (norm_lineDerivMultiplier_le v ξ) (norm_nonneg _))
  have hsm : ∀ {w : E → ℂ} (hw : w.HasTemperateGrowth)
      {g : Lp F 2 (volume : Measure E)} (hm : MemLp (fun ξ ↦ w ξ • (g : E → F) ξ) 2 volume),
      (hm.toLp : 𝓢'(E, F)) = TemperedDistribution.smulLeftCLM F w (g : 𝓢'(E, F)) := fun hw _ hm ↦ by
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.smulLeftCLM_toTemperedDistribution_apply hw]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun ξ hξ ↦ by simp only [hξ])
  have htoD_inj : ∀ {g₁ g₂ : Lp F 2 (volume : Measure E)},
      (g₁ : 𝓢'(E, F)) = (g₂ : 𝓢'(E, F)) → g₁ = g₂ := fun {g₁ g₂} h ↦ by
    have htoD : ∀ z : Lp F 2 (volume : Measure E),
        ((toLpₗᵢ E F 0 2).symm z).toDistr = (z : 𝓢'(E, F)) := fun z ↦ by
      have hb := ((toLpₗᵢ E F 0 2).symm z).bessel_toDistr_eq_toLp
      rwa [besselPotential_zero, ContinuousLinearMap.id_apply, ← toLpₗᵢ_apply,
        LinearIsometryEquiv.apply_symm_apply] at hb
    exact (toLpₗᵢ E F 0 2).symm.injective (ext (by rw [htoD, htoD, h]))
  have htoD_inc : ∀ {r : ℝ} (hr : 0 ≤ r) (x : H^{r}(E, F)),
      ((inclusion hr x).toLp : 𝓢'(E, F)) = x.toDistr := fun hr x ↦ by
    rw [← (inclusion hr x).bessel_toDistr_eq_toLp, besselPotential_zero,
      ContinuousLinearMap.id_apply, toDistr_inclusion]
  have hLp : hm₁.toLp = hm₂.toLp := htoD_inj (by
    have hdf : (df₀ : 𝓢'(E, F)) = ∂_{v} u.toDistr := by
      rw [htoD_inc, toDistr_besselLineDerivCLM]
    rw [hsm hw₁ hm₁, hsm hw₂ hm₂, ← Lp.fourier_toTemperedDistribution_eq df₀,
      ← Lp.fourier_toTemperedDistribution_eq f₀, hdf, htoD_inc,
      TemperedDistribution.fourier_lineDerivOp_eq, map_smul,
      TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (by fun_prop) hw₁, ← smul_apply,
      ← TemperedDistribution.smulLeftCLM_smul (by fun_prop)]
    congr 2
    ext ξ
    simp only [w₁, w₂, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring)
  filter_upwards [hm₁.coeFn_toLp, hm₂.coeFn_toLp] with ξ hξ₁ hξ₂
  have hpt : w₁ ξ • (Fdf₀ : E → F) ξ = w₂ ξ • (Ff₀ : E → F) ξ := by rw [← hξ₁, ← hξ₂, hLp]
  have hw₁_ne : w₁ ξ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hfac : w₂ ξ = w₁ ξ * (2 * π * Complex.I * (inner ℝ ξ v : ℂ)) := by
    simp only [w₁, w₂, Complex.ofReal_mul]
    ring
  rw [hfac, mul_smul] at hpt
  exact smul_right_injective F hw₁_ne hpt

end LineDeriv

/-! ### Uniqueness from `L²` representatives and Sobolev embedding into `C₀` -/

section Embedding

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Two elements of `H^s(E, F)` (`0 ≤ s`) whose `L²` inclusions agree almost everywhere are
equal. -/
theorem eq_of_inclusion_toLp_ae_eq {s : ℝ} (h0 : 0 ≤ s) {u v : H^{s}(E, F)}
    (hae : ((inclusion h0 u).toLp : E → F) =ᵐ[volume] ((inclusion h0 v).toLp : E → F)) :
    u = v := by
  have hinc : inclusion h0 u = inclusion h0 v := injective_toLp E F 0 2 (Lp.ext hae)
  exact ext (by rw [← toDistr_inclusion h0 u, ← toDistr_inclusion h0 v, hinc])

/-- Every `u ∈ H^s(E, F)` with `dim E < 2 s` has a continuous representative vanishing at infinity
agreeing a.e. with its `L²` inclusion. -/
private lemma exists_zeroAtInfty_ae_eq {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (u : H^{s}(E, F)) :
    ∃ g : C₀(E, F),
      ((inclusion (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : (0 : ℝ) ≤ s)
        u).toLp : E → F) =ᵐ[volume] g := by
  have h0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hmem : MemSobolev s 2
      (((inclusion h0 u).toLp : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
    have hd : (((inclusion h0 u).toLp : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) = u.toDistr := by
      rw [← (inclusion h0 u).bessel_toDistr_eq_toLp, besselPotential_zero,
        ContinuousLinearMap.id_apply, toDistr_inclusion]
    rw [hd]
    exact u.memSobolev_toDistr
  exact hmem.exists_zeroAtInftyContinuousMap_ae_eq hs

/-- Two `C₀(E, F)` functions agreeing a.e. with the same `H^s` element coincide. -/
private lemma eq_of_inclusion_ae_eq_zeroAtInfty {s : ℝ} (h0 : 0 ≤ s) {u : H^{s}(E, F)}
    {g₁ g₂ : C₀(E, F)}
    (h₁ : ((inclusion h0 u).toLp : E → F) =ᵐ[volume] g₁)
    (h₂ : ((inclusion h0 u).toLp : E → F) =ᵐ[volume] g₂) :
    g₁ = g₂ :=
  ZeroAtInftyContinuousMap.ext <| congrFun <|
    (Continuous.ae_eq_iff_eq (volume : Measure E) g₁.continuous g₂.continuous).mp
      (h₁.symm.trans h₂)

/-- The continuous representative of an `H^s(E, F)` function (`dim E < 2 s`) as a linear map. -/
private def toZeroAtInftyₗ {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    H^{s}(E, F) →ₗ[ℂ] C₀(E, F) where
  toFun u := (exists_zeroAtInfty_ae_eq hs u).choose
  map_add' u v := by
    have h0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
    refine eq_of_inclusion_ae_eq_zeroAtInfty h0 (exists_zeroAtInfty_ae_eq hs (u + v)).choose_spec ?_
    filter_upwards [Lp.coeFn_add (inclusion h0 u).toLp (inclusion h0 v).toLp,
      (exists_zeroAtInfty_ae_eq hs u).choose_spec,
      (exists_zeroAtInfty_ae_eq hs v).choose_spec] with x hadd hu hv
    rw [map_add, toLp_add, hadd, Pi.add_apply, hu, hv, FunLike.coe_add, Pi.add_apply]
  map_smul' c u := by
    have h0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
    refine eq_of_inclusion_ae_eq_zeroAtInfty h0 (exists_zeroAtInfty_ae_eq hs (c • u)).choose_spec ?_
    filter_upwards [Lp.coeFn_smul c (inclusion h0 u).toLp,
      (exists_zeroAtInfty_ae_eq hs u).choose_spec] with x hsmul hu
    rw [map_smul, toLp_smul, hsmul, Pi.smul_apply, hu, RingHom.id_apply, FunLike.coe_smul,
      Pi.smul_apply]

/-- **The Sobolev embedding `H^s(E, F) →L[ℂ] C₀(E, F)`** for `dim E < 2 s`: the bounded linear map
sending an element of `H^s(E, F)` to its unique continuous representative vanishing at infinity. -/
def toZeroAtInftyCLM {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) : H^{s}(E, F) →L[ℂ] C₀(E, F) :=
  LinearMap.mkContinuous (toZeroAtInftyₗ hs)
    (exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace (E := E) (F := F) hs).choose
    fun u ↦ by
      set C :=
        (exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace (E := E) (F := F) hs).choose
      have hC0 : 0 ≤ C :=
        (exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
          (E := E) (F := F) hs).choose_spec.1
      have hC := fun {w : Lp F 2 (volume : Measure E)} (hw : MemSobolev s 2 (w : 𝓢'(E, F))) ↦
        (exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace (E := E) (F := F)
          hs).choose_spec.2 hw
      have h0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
      have hd :
          (((inclusion h0 u).toLp : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) = u.toDistr := by
        rw [← (inclusion h0 u).bessel_toDistr_eq_toLp, besselPotential_zero,
          ContinuousLinearMap.id_apply, toDistr_inclusion]
      have hmem : MemSobolev s 2
          (((inclusion h0 u).toLp : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) :=
        hd ▸ u.memSobolev_toDistr
      have hnorm_eq : ‖hmem.toBesselPotentialSpace‖ = ‖u‖ := by
        congr 1
        exact ext (by rw [MemSobolev.toBesselPotentialSpace_toDistr, hd])
      have hae_le : ∀ᵐ x ∂(volume : Measure E), ‖toZeroAtInftyₗ hs u x‖ ≤ C * ‖u‖ := by
        filter_upwards [(exists_zeroAtInfty_ae_eq hs u).choose_spec, hC hmem] with x hx hle
        change ‖(exists_zeroAtInfty_ae_eq hs u).choose x‖ ≤ C * ‖u‖
        rw [← hx, ← hnorm_eq]
        exact hle
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (mul_nonneg hC0 (norm_nonneg u))]
      intro x
      change ‖toZeroAtInftyₗ hs u x‖ ≤ C * ‖u‖
      by_contra hlt
      push Not at hlt
      have hopen : IsOpen {y : E | C * ‖u‖ < ‖toZeroAtInftyₗ hs u y‖} :=
        isOpen_lt continuous_const (toZeroAtInftyₗ hs u).continuous.norm
      have hpos : 0 < volume {y : E | C * ‖u‖ < ‖toZeroAtInftyₗ hs u y‖} :=
        hopen.measure_pos volume ⟨x, hlt⟩
      have hzero : volume {y : E | C * ‖u‖ < ‖toZeroAtInftyₗ hs u y‖} = 0 := by
        rw [ae_iff] at hae_le
        simpa [not_le] using hae_le
      exact hpos.ne' hzero

/-- The Sobolev embedding `toZeroAtInftyCLM` represents the `L²` inclusion of `u` almost
everywhere. -/
theorem ae_eq_toZeroAtInftyCLM {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u : H^{s}(E, F)) :
    ((inclusion (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : (0 : ℝ) ≤ s)
      u).toLp : E → F) =ᵐ[volume] toZeroAtInftyCLM hs u :=
  (exists_zeroAtInfty_ae_eq hs u).choose_spec

/-- `toZeroAtInftyCLM hs u` is the unique function in `C₀(E, F)` agreeing almost everywhere with
the `L²` inclusion of `u`. -/
theorem toZeroAtInftyCLM_eq_iff {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u : H^{s}(E, F))
    (g : C₀(E, F)) :
    toZeroAtInftyCLM hs u = g ↔
      ((inclusion (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : (0 : ℝ) ≤ s)
        u).toLp : E → F) =ᵐ[volume] g :=
  ⟨fun h ↦ h ▸ ae_eq_toZeroAtInftyCLM hs u,
    fun h ↦ eq_of_inclusion_ae_eq_zeroAtInfty
      (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)])
      (ae_eq_toZeroAtInftyCLM hs u) h⟩

/-- On Schwartz functions, `toZeroAtInftyCLM hs` recovers `u.toZeroAtInfty`. -/
@[simp]
theorem toZeroAtInftyCLM_toBesselPotentialSpaceCLM {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (u : 𝓢(E, F)) :
    toZeroAtInftyCLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) = u.toZeroAtInfty := by
  rw [toZeroAtInftyCLM_eq_iff, inclusion_toBesselPotentialSpaceCLM,
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
  filter_upwards [u.coeFn_toLp (p := 2) (by norm_num) volume] with x hx
  exact hx

/-- The Sobolev embedding `toZeroAtInftyCLM : H^s(E, F) →L[ℂ] C₀(E, F)` is injective. -/
theorem toZeroAtInftyCLM_injective {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    Function.Injective (toZeroAtInftyCLM (E := E) (F := F) hs) := by
  intro u v huv
  have h0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  refine eq_of_inclusion_toLp_ae_eq h0 ?_
  filter_upwards [ae_eq_toZeroAtInftyCLM hs u, ae_eq_toZeroAtInftyCLM hs v] with x hu hv
  rw [hu, hv, huv]

end Embedding

/-! ### Uniform `L^∞` bounds for `C¹` functions agreeing a.e. with an `L²` function -/

section UniformBound

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every `C¹` function `f : E → F` with uniformly bounded Fréchet derivative that agrees almost
everywhere with an `L²(E, F)` function `g` is uniformly bounded on `E`. -/
theorem exists_norm_le_of_fderiv_le_of_ae_eq_lp {f : E → F} {M : ℝ}
    {g : Lp F 2 (volume : Measure E)} (hf : ContDiff ℝ 1 f)
    (hgrad : ∀ x : E, ‖fderiv ℝ f x‖ ≤ M) (hae : f =ᵐ[volume] (g : E → F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖f x‖ ≤ C := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hgrad 0)
  let B0 : Set E := Metric.closedBall (0 : E) 1
  have hB0_pos : 0 < (volume B0).toReal :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E) one_pos)
        (measure_mono Metric.ball_subset_closedBall)).ne'
      (ProperSpace.isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have hint_g : Integrable (fun y : E ↦ ‖(g : E → F) y‖ ^ 2) volume :=
    (Lp.memLp g).norm.integrable_sq
  let I_g : ℝ := ∫ y : E, ‖(g : E → F) y‖ ^ 2
  refine ⟨M + Real.sqrt (I_g / (volume B0).toReal), add_nonneg hM (Real.sqrt_nonneg _), fun x ↦ ?_⟩
  have hvol_eq : volume (Metric.closedBall x 1) = volume B0 := by
    have hpre : (fun y : E ↦ x + y) ⁻¹' Metric.closedBall x 1 = B0 := by
      ext y
      simp [B0, dist_eq_norm]
    rw [← hpre, measure_preimage_add]
  let R : ℝ := max (‖f x‖ - M) 0
  have hR_sq : R ^ 2 ≤ I_g / (volume B0).toReal := by
    rw [le_div_iff₀' hB0_pos]
    have hc_int : ∫ _ in Metric.closedBall x 1, R ^ 2 = (volume B0).toReal * R ^ 2 := by
      rw [setIntegral_const, Measure.real, hvol_eq, smul_eq_mul]
    rw [← hc_int]
    refine (setIntegral_mono_ae_restrict
      (integrableOn_const (ProperSpace.isCompact_closedBall x 1).measure_lt_top.ne)
      hint_g.integrableOn ?_).trans
      (setIntegral_le_integral hint_g (Eventually.of_forall fun _ ↦ sq_nonneg _))
    refine (ae_restrict_iff' measurableSet_closedBall).mpr ?_
    filter_upwards [hae] with y hy hyB
    rw [← hy]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hf.differentiable one_ne_zero z) (fun z _ ↦ hgrad z) convex_univ trivial trivial
      (x := y) (y := x)
    have hdist : ‖x - y‖ ≤ 1 := by
      simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_closedBall.mp hyB
    have hle : R ≤ ‖f y‖ := max_le
      (by linarith [norm_sub_norm_le (f x) (f y), mul_le_of_le_one_right hM hdist])
      (norm_nonneg _)
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (norm_nonneg _)])
  linarith [Real.le_sqrt_of_sq_le hR_sq, le_max_left (‖f x‖ - M) 0]

/-- Every `C¹` function `f : E → F` with uniformly bounded Fréchet derivative that agrees almost
everywhere with an `L²(E, F)` function `g` lies in `L^∞(E, F)`. -/
theorem memLp_top_of_fderiv_le_of_ae_eq_lp {f : E → F} {M : ℝ}
    {g : Lp F 2 (volume : Measure E)} (hf : ContDiff ℝ 1 f)
    (hgrad : ∀ x : E, ‖fderiv ℝ f x‖ ≤ M) (hae : f =ᵐ[volume] (g : E → F)) :
    MemLp f ∞ (volume : Measure E) := by
  obtain ⟨C, _, hf_le⟩ := exists_norm_le_of_fderiv_le_of_ae_eq_lp hf hgrad hae
  exact memLp_top_of_bound hf.continuous.aestronglyMeasurable C (Eventually.of_forall hf_le)

end UniformBound

end BesselPotentialSpace
