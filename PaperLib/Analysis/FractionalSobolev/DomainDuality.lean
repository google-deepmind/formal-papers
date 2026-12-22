module

public import PaperLib.Analysis.FractionalSobolev.BesselUcp
public import PaperLib.Analysis.FractionalSobolev.SchrodingerRunge
public import PaperLib.Probability.ParabolicSPDE.RealBessel
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TestFunction.Schwartz

/-!
# Real Bessel Potential Bridge, Domain Fractional Sobolev Spaces, and Negative-Order Duality

For a finite-dimensional real inner product space `E`, this module builds inside
`namespace FractionalSobolev`:
1. **Unique continuation and `RealFracSobolev` bridge for the canonical real Bessel potential
   Hilbert space `ProbabilityTheory.RealBesselSpace E r` (`r : ℝ`)**:
   unique continuation `realBesselSpace_eq_zero_of_ucp`, continuous real-linear embedding
   `toRealBesselCLM`, and topological real-linear isomorphism `toRealBesselCLE` (`0 ≤ s`) between
   `PaperLib.RealFracSobolev E s` and `ProbabilityTheory.RealBesselSpace E s`.
2. **Closed-support and open-domain fractional Sobolev spaces (`H^s_F(E)`, `H^s(Ω)`, `H_0^s(Ω)`)**:
   test-function characterization of `zeroOutsideSubmodule E s F` for closed `F`, quotient space
   `DomainFracSobolev E s Ω`, restriction `domainRestrictCLM E s Ω`, `zeroDomainSubmodule E s Ω`,
   `tildeSubmodule E s Ω ≤ zeroOutsideSubmodule E s (closure Ω)`, and `tildeToZeroDomainCLM E s Ω`.
3. **Negative-order dual spaces, distributional support, and operator spaces**:
   `NegFracSobolev E s`, `DomainNegFracSobolev E s U`, `restrictNegCLM E s U`, Hahn--Banach
   surjectivity and isometric quotient-dual equivalence `quotKerRestrictNegEquiv`,
   `testToTildeCLM`, `domainNegToDistrCLM`, `negSupport` (`0 ≤ s`), and contractive embeddings
   `lpToNegCLM`, `domainLpToNegCLM`, `l2OpToHsNegCLM`, `hsNegOpToDomainCLM`, and `opAdjoint`.

## Main declarations

* `FractionalSobolev.realBesselSpace_eq_zero_of_ucp`,
  `FractionalSobolev.isRealBesselPotential_toBessel`,
  `FractionalSobolev.toRealBessel`, `FractionalSobolev.toRealBesselCLM`,
  `FractionalSobolev.toRealBesselCLE`.
* `FractionalSobolev.mem_zeroOutsideSubmodule_iff_forall_integral_eq_zero`,
  `FractionalSobolev.DomainFracSobolev`, `FractionalSobolev.domainRestrictCLM`,
  `FractionalSobolev.zeroDomainSubmodule`, `FractionalSobolev.tildeToZeroDomainCLM`,
  `FractionalSobolev.tildeSubmodule_le_zeroOutsideSubmodule_closure`.
* `FractionalSobolev.NegFracSobolev`, `FractionalSobolev.DomainNegFracSobolev`,
  `FractionalSobolev.restrictNegCLM`, `FractionalSobolev.quotKerRestrictNegEquiv`,
  `FractionalSobolev.testToTildeCLM`, `FractionalSobolev.domainNegToDistrCLM`,
  `FractionalSobolev.negSupport`, `FractionalSobolev.lpToNegCLM`,
  `FractionalSobolev.domainLpToNegCLM`, `FractionalSobolev.l2OpToHsNegCLM`,
  `FractionalSobolev.hsNegOpToDomainCLM`, `FractionalSobolev.opAdjoint`.

## References

* Giovanni Covi, *Uniqueness for the fractional Calderón problem with quasilocal perturbations*,
  arXiv:2110.11063 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric ProbabilityTheory Set TauCeti
  TauCeti.RealFracSobolev TemperedDistribution TopologicalSpace
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open PaperLib.FractionalSobolev
open scoped BesselPotentialSpace CompactConvergenceCLM ContDiff Distributions ENNReal
  FourierTransform InnerProductSpace NNReal Real SchwartzMap Topology

namespace FractionalSobolev

section NormThreeWitnessHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_norm_three [Nontrivial E] : ∃ c : E, ‖c‖ = 3 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  refine ⟨(3 : ℝ) • (‖v₀‖⁻¹ • v₀), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), norm_smul, Real.norm_eq_abs,
    abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀), mul_one]

end NormThreeWitnessHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Part 1: Unique Continuation and `RealFracSobolev` Bridge for `RealBesselSpace E r` -/

section RealBesselBridge

private theorem real_smul_bessel_eq {r : ℝ} (c : ℝ) (w : H^{r}(E)) : c • w = (c : ℂ) • w :=
  BesselPotentialSpace.ext <| by
    rw [BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smul, Complex.coe_smul]

/-- **Unique Continuation Principle across `ProbabilityTheory.RealBesselSpace E r` (`r : ℝ`)**:
on `[Nontrivial E]`, for `0 < s < 1`, `r : ℝ`, `u : RealBesselSpace E r`, and nonempty open
`V ⊆ E`, if `u.val` and `(-Δ)^s u.val` vanish distributionally on `V`, then `u = 0`. -/
theorem realBesselSpace_eq_zero_of_ucp [Nontrivial E] {s r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {V : Set E} (hV_open : IsOpen V) (hV_ne : V.Nonempty) {u : RealBesselSpace E r}
    (hu_V : Distribution.IsVanishingOn u.val.toDistr V)
    (hΔu_V : IsBesselFracLaplacianZeroOn s u.val V) : u = 0 :=
  Subtype.ext (eq_zero_of_bessel_ucp hs₀ hs₁ hV_open hV_ne hu_V hΔu_V)

/-- Every element `u : RealFracSobolev E s` defines a real Bessel potential element in
`H^{s}(E, ℂ)`. -/
theorem isRealBesselPotential_toBessel {s : ℝ} (u : RealFracSobolev E s) :
    IsRealBesselPotential u.toBessel := by
  rw [isRealBesselPotential_iff_toDistr_im_eq_zero]
  intro φ hφ
  rw [toDistr_toBessel, Lp.toTemperedDistribution_apply]
  have hcongr : (∫ x : E, φ x • (Complex.ofRealCLM.compLp u.toLp) x) =
      ((∫ x : E, (φ x).re * u.toLp x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp u.toLp] with x hx
    rw [hx, Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
    congr 1
    exact Complex.ext rfl (by simp [hφ x])
  rw [hcongr, Complex.ofReal_im]

/-- Canonical map sending `u : RealFracSobolev E s` to `ProbabilityTheory.RealBesselSpace E s`. -/
def toRealBessel {s : ℝ} (u : RealFracSobolev E s) : RealBesselSpace E s :=
  ⟨u.toBessel, mem_realBesselSubmodule_iff.mpr (isRealBesselPotential_toBessel u)⟩

/-- Definitional formula for `FractionalSobolev.toRealBessel`. -/
theorem toRealBessel_def {s : ℝ} (u : RealFracSobolev E s) :
    toRealBessel u =
      ⟨u.toBessel, mem_realBesselSubmodule_iff.mpr (isRealBesselPotential_toBessel u)⟩ := by rfl

@[simp, grind =] theorem val_toRealBessel {s : ℝ} (u : RealFracSobolev E s) :
    (toRealBessel u).val = u.toBessel := by rfl

/-- Injectivity of `FractionalSobolev.toRealBessel` for every `s : ℝ`. -/
theorem toRealBessel_injective {s : ℝ} :
    Function.Injective (toRealBessel (E := E) (s := s)) := fun u v huv ↦ by
  have hd : Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u.toLp) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v.toLp) := by
    simpa only [val_toRealBessel, toDistr_toBessel] using
      congrArg (fun w : RealBesselSpace E s ↦ w.val.toDistr) huv
  have hlpC : Complex.ofRealCLM.compLp u.toLp = Complex.ofRealCLM.compLp v.toLp :=
    LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot
      (by simpa [sub_eq_zero] using hd)
  refine toLp_injective (Lp.ext ?_)
  filter_upwards [Complex.ofRealCLM.coeFn_compLp u.toLp,
    Complex.ofRealCLM.coeFn_compLp v.toLp] with x hxu hxv
  rw [hlpC] at hxu; exact Complex.ofReal_injective (hxu.symm.trans hxv)

/-- Continuous real-linear embedding `RealFracSobolev E s →L[ℝ] RealBesselSpace E s`. -/
def toRealBesselCLM {s : ℝ} : RealFracSobolev E s →L[ℝ] RealBesselSpace E s :=
  LinearMap.mkContinuous
    { toFun := toRealBessel (E := E) (s := s)
      map_add' := fun u v ↦ Subtype.ext (toBessel_add u v)
      map_smul' := fun c u ↦ Subtype.ext <| by
        change (c • u).toBessel = c • u.toBessel; rw [toBessel_smul, real_smul_bessel_eq] }
    ‖(PaperLib.RealFracSobolev.toBesselCLM (E := E) (s := s))‖ (fun u ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, realBesselSpace_norm_eq, val_toRealBessel,
        ← PaperLib.RealFracSobolev.toBesselCLM_apply] using
          PaperLib.RealFracSobolev.toBesselCLM.le_opNorm u)

@[simp, grind =] theorem toRealBesselCLM_apply {s : ℝ} (u : RealFracSobolev E s) :
    toRealBesselCLM u = toRealBessel u := by rfl

/-- Injectivity of `toRealBesselCLM`. -/
theorem toRealBesselCLM_injective {s : ℝ} :
    Function.Injective (toRealBesselCLM (E := E) (s := s)) := fun _ _ h ↦ toRealBessel_injective h

/-- Lower Bessel norm bound for `0 ≤ s`: `2 ^ (-s / 2) * ‖toRealBesselCLM u‖ ≤ ‖u‖`. -/
theorem norm_toRealBesselCLM_le {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    2 ^ (-s / 2) * ‖toRealBesselCLM u‖ ≤ ‖u‖ := by
  rw [toRealBesselCLM_apply, realBesselSpace_norm_eq, val_toRealBessel]
  exact norm_toBessel_le hs u

/-- Upper Bessel norm bound for `0 ≤ s`: `‖u‖ ≤ √(1 + (2π)^{2s}) * ‖toRealBesselCLM u‖`. -/
theorem norm_le_norm_toRealBesselCLM {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    ‖u‖ ≤ Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖toRealBesselCLM u‖ := by
  rw [toRealBesselCLM_apply, realBesselSpace_norm_eq, val_toRealBessel]
  exact norm_le_norm_toBessel hs u

/-- For `0 ≤ s`, every element of `ProbabilityTheory.RealBesselSpace E s` arises from
`RealFracSobolev E s`. -/
theorem toRealBesselCLM_surjective {s : ℝ} (hs : 0 ≤ s) :
    Function.Surjective (toRealBesselCLM (E := E) (s := s)) := fun w ↦ by
  let f : Lp ℝ 2 (volume : Measure E) := realBesselToL2CLM hs w
  have hf_dist : Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f) = w.val.toDistr :=
    toDistr_ofReal_realBesselToL2CLM hs w
  have hmem : TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f)) := by
    rw [hf_dist]; exact w.val.memSobolev_toDistr
  refine ⟨⟨f, hmem⟩, Subtype.ext (BesselPotentialSpace.ext ?_)⟩
  rw [toRealBesselCLM_apply, val_toRealBessel, toDistr_toBessel, hf_dist]

/-- Continuous real-linear equivalence `RealFracSobolev E s ≃L[ℝ] RealBesselSpace E s` (`0 ≤ s`). -/
def toRealBesselCLE {s : ℝ} (hs : 0 ≤ s) : RealFracSobolev E s ≃L[ℝ] RealBesselSpace E s :=
  let e := LinearEquiv.ofBijective toRealBesselCLM.toLinearMap
    ⟨toRealBesselCLM_injective, toRealBesselCLM_surjective hs⟩
  let invCLM : RealBesselSpace E s →L[ℝ] RealFracSobolev E s :=
    LinearMap.mkContinuous e.symm.toLinearMap (Real.sqrt (1 + (2 * π) ^ (2 * s))) fun w ↦ by
      simpa only [LinearEquiv.coe_toLinearMap, show toRealBesselCLM (e.symm w) = w from
        e.apply_symm_apply w] using norm_le_norm_toRealBesselCLM hs (e.symm w)
  ContinuousLinearEquiv.ofContinuousLinearMap toRealBesselCLM invCLM
    (ContinuousLinearMap.ext fun w ↦ e.apply_symm_apply w)
    (ContinuousLinearMap.ext fun u ↦ e.symm_apply_apply u)

@[simp, grind =] theorem toRealBesselCLE_apply {s : ℝ} (hs : 0 ≤ s) (u : RealFracSobolev E s) :
    toRealBesselCLE hs u = toRealBessel u := by rfl

@[simp] theorem val_toRealBesselCLE_symm {s : ℝ} (hs : 0 ≤ s) (w : RealBesselSpace E s) :
    ((toRealBesselCLE hs).symm w).toBessel = w.val := by
  simpa only [toRealBesselCLE_apply, val_toRealBessel] using
    congrArg Subtype.val ((toRealBesselCLE hs).apply_symm_apply w)

/-- Explicit upper norm bound on `(toRealBesselCLE hs).symm`. -/
theorem norm_toRealBesselCLE_symm_apply_le {s : ℝ} (hs : 0 ≤ s) (w : RealBesselSpace E s) :
    ‖(toRealBesselCLE hs).symm w‖ ≤ Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖w‖ := by
  simpa only [val_toRealBesselCLE_symm, realBesselSpace_norm_eq] using
    norm_le_norm_toBessel hs ((toRealBesselCLE hs).symm w)

end RealBesselBridge

/-! ### Part 2: Closed-Support & Open-Domain Fractional Sobolev Spaces -/

section DomainSpaces

/-- Typeclass instance witnessing closedness of `zeroOutsideSubmodule E s Ω`. -/
instance instIsClosed_zeroOutsideSubmodule (s : ℝ) (Ω : Set E) :
    IsClosed (zeroOutsideSubmodule E s Ω : Set (RealFracSobolev E s)) :=
  isClosed_zeroOutsideSubmodule s Ω

/-- Monotonicity of `zeroOutsideSubmodule` with respect to set inclusion. -/
theorem zeroOutsideSubmodule_mono {s : ℝ} {Ω₁ Ω₂ : Set E} (h : Ω₁ ⊆ Ω₂) :
    zeroOutsideSubmodule E s Ω₁ ≤ zeroOutsideSubmodule E s Ω₂ := fun _ hu ↦ by
  rw [mem_zeroOutsideSubmodule_iff] at hu ⊢
  exact hu.mono fun _ hx hx₂ ↦ hx fun hx₁ ↦ hx₂ (h hx₁)

/-- **Distributional support characterization of `zeroOutsideSubmodule E s F` (`H^s_F(E)`)**:
for closed `F : Set E` and `u : RealFracSobolev E s`, `u ∈ zeroOutsideSubmodule E s F` iff
`∫ x, u.toLp x * φ x = 0` for all smooth compactly supported `φ : E → ℝ` with `tsupport φ ⊆ Fᶜ`. -/
theorem mem_zeroOutsideSubmodule_iff_forall_integral_eq_zero {s : ℝ} {F : Set E}
    (hF : IsClosed F) (u : RealFracSobolev E s) :
    u ∈ zeroOutsideSubmodule E s F ↔
      ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Fᶜ → ∫ x : E, u.toLp x * φ x = 0 := by
  rw [mem_zeroOutsideSubmodule_iff]
  refine ⟨fun hu φ _ _ hsupp ↦ integral_eq_zero_of_ae (hu.mono fun x hx ↦ ?_), fun htest ↦
    hF.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp u.toLp).locallyIntegrable one_le_two).locallyIntegrableOn Fᶜ)
      fun φ hφ hc hsupp ↦ by simpa only [smul_eq_mul, mul_comm] using htest φ hφ hc hsupp⟩
  by_cases hxF : x ∈ F
  · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hsupp hm hxF]
  · simp [hx hxF]

/-- Every element of `tildeSubmodule E s Ω` belongs to `zeroOutsideSubmodule E s (closure Ω)`. -/
theorem tildeSubmodule_le_zeroOutsideSubmodule_closure (s : ℝ) (Ω : Set E) :
    tildeSubmodule E s Ω ≤ zeroOutsideSubmodule E s (closure Ω) :=
  (tildeSubmodule_le_zeroOutsideSubmodule s Ω).trans (zeroOutsideSubmodule_mono subset_closure)

variable (E) in
/-- The open-domain fractional Sobolev Banach quotient space
`H^s(Ω) = RealFracSobolev E s ⧸ zeroOutsideSubmodule E s Ωᶜ`. -/
abbrev DomainFracSobolev (s : ℝ) (Ω : Set E) : Type _ :=
  RealFracSobolev E s ⧸ zeroOutsideSubmodule E s Ωᶜ

variable (E) in
/-- Canonical contractive quotient restriction `H^s(E) →L[ℝ] H^s(Ω)`. -/
def domainRestrictCLM (s : ℝ) (Ω : Set E) : RealFracSobolev E s →L[ℝ] DomainFracSobolev E s Ω :=
  (zeroOutsideSubmodule E s Ωᶜ).mkQL

/-- Definitional formula for `domainRestrictCLM`. -/
theorem domainRestrictCLM_def (s : ℝ) (Ω : Set E) :
    domainRestrictCLM E s Ω = (zeroOutsideSubmodule E s Ωᶜ).mkQL := by rfl

@[simp, grind =] theorem domainRestrictCLM_apply {s : ℝ} {Ω : Set E} (u : RealFracSobolev E s) :
    domainRestrictCLM E s Ω u = Submodule.Quotient.mk u := by rfl

/-- `domainRestrictCLM E s Ω` is surjective. -/
theorem domainRestrictCLM_surjective (s : ℝ) (Ω : Set E) :
    Function.Surjective (domainRestrictCLM E s Ω) := Submodule.Quotient.mk_surjective _

@[simp] theorem ker_domainRestrictCLM (s : ℝ) (Ω : Set E) :
    (domainRestrictCLM E s Ω).ker = zeroOutsideSubmodule E s Ωᶜ := Submodule.ker_mkQ _

/-- Equality in `DomainFracSobolev E s Ω` holds iff the representatives agree a.e. on `Ω`. -/
theorem domainRestrictCLM_eq_iff {s : ℝ} {Ω : Set E} {u v : RealFracSobolev E s} :
    domainRestrictCLM E s Ω u = domainRestrictCLM E s Ω v ↔
      ∀ᵐ x ∂volume, x ∈ Ω → u.toLp x = v.toLp x := by
  rw [← sub_eq_zero, ← map_sub, domainRestrictCLM_apply, Submodule.Quotient.mk_eq_zero,
    mem_zeroOutsideSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, Lp.coeFn_sub u.toLp v.toLp] with x hx hsub hxΩ
    have h0 := hx (not_not.mpr hxΩ); rwa [toLp_sub, hsub, Pi.sub_apply, sub_eq_zero] at h0
  · filter_upwards [h, Lp.coeFn_sub u.toLp v.toLp] with x hx hsub hxΩc
    rw [toLp_sub, hsub, Pi.sub_apply, sub_eq_zero]; exact hx (not_not.mp hxΩc)

/-- Operator-norm bound `‖domainRestrictCLM E s Ω‖ ≤ 1`. -/
theorem norm_domainRestrictCLM_le (s : ℝ) (Ω : Set E) : ‖domainRestrictCLM E s Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul, domainRestrictCLM_apply] using
      Submodule.Quotient.norm_mk_le (zeroOutsideSubmodule E s Ωᶜ) u

variable (E) in
/-- The closed subspace `H_0^s(Ω)` of `DomainFracSobolev E s Ω`, defined as the closure in
`H^s(Ω)` of the image of `smoothCompactSubmodule E s Ω`. -/
def zeroDomainSubmodule (s : ℝ) (Ω : Set E) : Submodule ℝ (DomainFracSobolev E s Ω) :=
  ((smoothCompactSubmodule E s Ω).map (domainRestrictCLM E s Ω).toLinearMap).topologicalClosure

/-- Definitional formula for `zeroDomainSubmodule`. -/
theorem zeroDomainSubmodule_def (s : ℝ) (Ω : Set E) :
    zeroDomainSubmodule E s Ω = ((smoothCompactSubmodule E s Ω).map
      (domainRestrictCLM E s Ω).toLinearMap).topologicalClosure := by rfl

/-- `zeroDomainSubmodule E s Ω` is closed in `DomainFracSobolev E s Ω`. -/
theorem isClosed_zeroDomainSubmodule (s : ℝ) (Ω : Set E) :
    IsClosed (zeroDomainSubmodule E s Ω : Set (DomainFracSobolev E s Ω)) :=
  Submodule.isClosed_topologicalClosure _

/-- Typeclass instance witnessing closedness of `zeroDomainSubmodule E s Ω`. -/
instance instIsClosed_zeroDomainSubmodule (s : ℝ) (Ω : Set E) :
    IsClosed (zeroDomainSubmodule E s Ω : Set (DomainFracSobolev E s Ω)) :=
  isClosed_zeroDomainSubmodule s Ω

/-- `zeroDomainSubmodule E s Ω` is a complete Banach space. -/
instance instCompleteSpace_zeroDomainSubmodule (s : ℝ) (Ω : Set E) :
    CompleteSpace (zeroDomainSubmodule E s Ω) :=
  (isClosed_zeroDomainSubmodule s Ω).completeSpace_coe

/-- Restricting any element of `tildeSubmodule E s Ω` to `Ω` lands in
`zeroDomainSubmodule E s Ω`. -/
theorem domainRestrictCLM_mem_zeroDomainSubmodule_of_mem_tildeSubmodule {s : ℝ} {Ω : Set E}
    {u : RealFracSobolev E s} (hu : u ∈ tildeSubmodule E s Ω) :
    domainRestrictCLM E s Ω u ∈ zeroDomainSubmodule E s Ω := by
  have hle : tildeSubmodule E s Ω ≤
      (zeroDomainSubmodule E s Ω).comap (domainRestrictCLM E s Ω).toLinearMap := by
    rw [tildeSubmodule_def]
    exact Submodule.topologicalClosure_minimal _
      (fun _ hw ↦ Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hw))
      ((isClosed_zeroDomainSubmodule s Ω).preimage (domainRestrictCLM E s Ω).continuous)
  exact hle hu

variable (E) in
/-- Canonical contractive continuous linear map `tildeSubmodule E s Ω →L[ℝ]
zeroDomainSubmodule E s Ω`. -/
def tildeToZeroDomainCLM (s : ℝ) (Ω : Set E) :
    tildeSubmodule E s Ω →L[ℝ] zeroDomainSubmodule E s Ω :=
  ((domainRestrictCLM E s Ω).comp (tildeSubmodule E s Ω).subtypeL).codRestrict
    (zeroDomainSubmodule E s Ω)
    (fun u ↦ domainRestrictCLM_mem_zeroDomainSubmodule_of_mem_tildeSubmodule u.property)

@[simp, grind =] theorem coe_tildeToZeroDomainCLM {s : ℝ} {Ω : Set E} (u : tildeSubmodule E s Ω) :
    (tildeToZeroDomainCLM E s Ω u : DomainFracSobolev E s Ω) =
      domainRestrictCLM E s Ω u.val := by
  rfl

/-- Operator-norm bound `‖tildeToZeroDomainCLM E s Ω‖ ≤ 1`. -/
theorem norm_tildeToZeroDomainCLM_le (s : ℝ) (Ω : Set E) : ‖tildeToZeroDomainCLM E s Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, ← Submodule.norm_coe, coe_tildeToZeroDomainCLM, domainRestrictCLM_apply]
    exact Submodule.Quotient.norm_mk_le _ u.val

/-- `tildeToZeroDomainCLM E s Ω` is injective on every `Ω : Set E`. -/
theorem tildeToZeroDomainCLM_injective (s : ℝ) (Ω : Set E) :
    Function.Injective (tildeToZeroDomainCLM E s Ω) := fun u v huv ↦ by
  apply Subtype.ext
  have hin := (domainRestrictCLM_eq_iff (Ω := Ω)).mp (congrArg Subtype.val huv)
  have hout_u := mem_zeroOutsideSubmodule_iff.mp
    (tildeSubmodule_le_zeroOutsideSubmodule s Ω u.property)
  have hout_v := mem_zeroOutsideSubmodule_iff.mp
    (tildeSubmodule_le_zeroOutsideSubmodule s Ω v.property)
  refine toLp_injective (Lp.ext ?_)
  filter_upwards [hin, hout_u, hout_v] with x h1 h2 h3
  by_cases hx : x ∈ Ω
  · exact h1 hx
  · rw [h2 hx, h3 hx]

/-- `tildeToZeroDomainCLM E s Ω` has dense range in `zeroDomainSubmodule E s Ω`. -/
theorem denseRange_tildeToZeroDomainCLM (s : ℝ) (Ω : Set E) :
    DenseRange (tildeToZeroDomainCLM E s Ω) := fun y ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
  let y₀ : DomainFracSobolev E s Ω := y.val
  have hy : y₀ ∈ zeroDomainSubmodule E s Ω := y.property; rw [zeroDomainSubmodule_def] at hy
  obtain ⟨_, hz_mem, hdist⟩ := Metric.mem_closure_iff.mp hy ε hε
  obtain ⟨w, hw_mem, rfl⟩ := Submodule.mem_map.mp hz_mem
  exact ⟨tildeToZeroDomainCLM E s Ω ⟨w, smoothCompactSubmodule_le_tildeSubmodule s Ω hw_mem⟩,
    mem_range_self _, hdist⟩

end DomainSpaces

/-! ### Part 3: Negative-Order Dual Spaces, Distributional Support, & Operator Spaces -/

section NegativeOrderDuality

variable (E) in
/-- The global negative-order fractional Sobolev dual space `H^{-s}(E)`. -/
abbrev NegFracSobolev (s : ℝ) : Type _ := StrongDual ℝ (RealFracSobolev E s)

variable (E) in
/-- The domain negative-order fractional Sobolev dual space `H^{-s}(U) = (H̃^s(U))^*`. -/
abbrev DomainNegFracSobolev (s : ℝ) (U : Set E) : Type _ := StrongDual ℝ (tildeSubmodule E s U)

variable (E) in
/-- Canonical contractive restriction `H^{-s}(E) →L[ℝ] H^{-s}(U)`. -/
def restrictNegCLM (s : ℝ) (U : Set E) : NegFracSobolev E s →L[ℝ] DomainNegFracSobolev E s U :=
  ContinuousLinearMap.precomp ℝ (tildeSubmodule E s U).subtypeL

/-- Definitional formula for `restrictNegCLM`. -/
theorem restrictNegCLM_def (s : ℝ) (U : Set E) :
    restrictNegCLM E s U = ContinuousLinearMap.precomp ℝ (tildeSubmodule E s U).subtypeL := by rfl

@[simp] theorem restrictNegCLM_apply {s : ℝ} {U : Set E} (T : NegFracSobolev E s) :
    restrictNegCLM E s U T = T.comp (tildeSubmodule E s U).subtypeL := by rfl

/-- Evaluation of `restrictNegCLM E s U T` on `v : tildeSubmodule E s U`. -/
theorem restrictNegCLM_apply_coe {s : ℝ} {U : Set E} (T : NegFracSobolev E s)
    (v : tildeSubmodule E s U) : restrictNegCLM E s U T v = T v.val := by rfl

/-- Pointwise norm non-expansiveness `‖restrictNegCLM E s U T‖ ≤ ‖T‖`. -/
theorem norm_restrictNegCLM_apply_le {s : ℝ} {U : Set E} (T : NegFracSobolev E s) :
    ‖restrictNegCLM E s U T‖ ≤ ‖T‖ := by
  rw [restrictNegCLM_apply]
  exact (T.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg T) (tildeSubmodule E s U).norm_subtypeL_le)

/-- Operator-norm bound `‖restrictNegCLM E s U‖ ≤ 1`. -/
theorem norm_restrictNegCLM_le (s : ℝ) (U : Set E) : ‖restrictNegCLM E s U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
    simpa only [one_mul] using norm_restrictNegCLM_apply_le T

/-- Monotonicity of the domain negative-order norm under domain inclusion `U₁ ⊆ U₂`. -/
theorem norm_restrictNegCLM_mono {s : ℝ} {U₁ U₂ : Set E} (h : U₁ ⊆ U₂) (T : NegFracSobolev E s) :
    ‖restrictNegCLM E s U₁ T‖ ≤ ‖restrictNegCLM E s U₂ T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    let v₂ : tildeSubmodule E s U₂ := ⟨v.val, tildeSubmodule_mono h v.property⟩
    have hb := (restrictNegCLM E s U₂ T).le_opNorm v₂
    rwa [restrictNegCLM_apply_coe, show ‖v₂‖ = ‖v‖ from rfl, ← restrictNegCLM_apply_coe] at hb

/-- Norm-preserving Hahn--Banach extension from `DomainNegFracSobolev E s U` to
`NegFracSobolev E s`. -/
theorem exists_restrictNegCLM_eq_and_norm_eq {s : ℝ} {U : Set E}
    (F : DomainNegFracSobolev E s U) :
    ∃ T : NegFracSobolev E s, restrictNegCLM E s U T = F ∧ ‖T‖ = ‖F‖ :=
  let ⟨T, hT, hnorm⟩ := exists_extension_norm_eq (tildeSubmodule E s U) F
  ⟨T, ContinuousLinearMap.ext hT, hnorm⟩

/-- `restrictNegCLM E s U` is surjective for every `s : ℝ` and `U : Set E`. -/
theorem restrictNegCLM_surjective (s : ℝ) (U : Set E) :
    Function.Surjective (restrictNegCLM E s U) :=
  fun F ↦ (exists_restrictNegCLM_eq_and_norm_eq F).imp fun _ h ↦ h.1

/-- Closedness instance on `LinearMap.ker (restrictNegCLM E s U).toLinearMap`. -/
instance instIsClosed_ker_restrictNegCLM (s : ℝ) (U : Set E) :
    IsClosed (LinearMap.ker (restrictNegCLM E s U).toLinearMap : Set (NegFracSobolev E s)) :=
  (restrictNegCLM E s U).isClosed_ker

variable (E) in
/-- **Isometric quotient-dual identification**:
`(NegFracSobolev E s ⧸ LinearMap.ker (restrictNegCLM E s U).toLinearMap) ≃ₗᵢ[ℝ]
DomainNegFracSobolev E s U`. -/
def quotKerRestrictNegEquiv (s : ℝ) (U : Set E) :
    (NegFracSobolev E s ⧸ LinearMap.ker (restrictNegCLM E s U).toLinearMap) ≃ₗᵢ[ℝ]
      DomainNegFracSobolev E s U where
  toLinearEquiv := LinearMap.quotKerEquivOfSurjective (restrictNegCLM E s U).toLinearMap
    (restrictNegCLM_surjective s U)
  norm_map' q := by
    obtain ⟨T, rfl⟩ := Submodule.mkQ_surjective _ q
    simp only [Submodule.mkQ_apply, LinearMap.quotKerEquivOfSurjective_apply_mk,
      ContinuousLinearMap.coe_coe]
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) ?_
    · obtain ⟨G, hG, hlt⟩ := Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk T :
        NegFracSobolev E s ⧸ LinearMap.ker (restrictNegCLM E s U).toLinearMap) hε
      have hdiff : G - T ∈ LinearMap.ker (restrictNegCLM E s U).toLinearMap :=
        (Submodule.Quotient.eq _).mp hG
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at hdiff
      exact (hdiff ▸ norm_restrictNegCLM_apply_le G).trans_lt hlt
    · obtain ⟨G, hG, hnorm⟩ := exists_restrictNegCLM_eq_and_norm_eq (restrictNegCLM E s U T)
      have hclass : (Submodule.Quotient.mk T :
          NegFracSobolev E s ⧸ LinearMap.ker (restrictNegCLM E s U).toLinearMap) =
          Submodule.Quotient.mk G := (Submodule.Quotient.eq _).mpr <| by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hG, sub_self]
      rw [hclass, ← hnorm]; exact Submodule.Quotient.norm_mk_le _ G

@[simp, grind =] theorem quotKerRestrictNegEquiv_mk {s : ℝ} {U : Set E} (T : NegFracSobolev E s) :
    quotKerRestrictNegEquiv E s U (Submodule.Quotient.mk T) = restrictNegCLM E s U T := by rfl

/-- Applying the inverse quotient-dual isometry to a restriction recovers the coset. -/
@[grind =] theorem quotKerRestrictNegEquiv_symm_restrictNegCLM {s : ℝ} {U : Set E}
    (T : NegFracSobolev E s) :
    (quotKerRestrictNegEquiv E s U).symm (restrictNegCLM E s U T) = Submodule.Quotient.mk T := by
  rw [LinearIsometryEquiv.symm_apply_eq, quotKerRestrictNegEquiv_mk]

end NegativeOrderDuality

/-! ### Test-Function Embedding, Distributional Realization, and `negSupport` -/

section DistributionalSupport

private theorem ofCompactSupport_add_local {s : ℝ} {f g : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hcg : HasCompactSupport g) :
    ofCompactSupport (s := s) (hf.add hg) (hcf.add hcg) =
      ofCompactSupport hf hcf + ofCompactSupport hg hcg := by
  refine RealFracSobolev.ext (Lp.ext ?_)
  filter_upwards [ofCompactSupport_toLp_ae (s := s) (hf.add hg) (hcf.add hcg),
    ofCompactSupport_toLp_ae (s := s) hf hcf, ofCompactSupport_toLp_ae (s := s) hg hcg,
    Lp.coeFn_add (ofCompactSupport (s := s) hf hcf).toLp
      (ofCompactSupport (s := s) hg hcg).toLp] with x h1 h2 h3 h4
  rw [toLp_add, h1, h4, Pi.add_apply, h2, h3]

private theorem ofCompactSupport_smul_local {s : ℝ} (c : ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcf : HasCompactSupport f) :
    ofCompactSupport (s := s) (f := c • f) (hf.const_smul c)
        (HasCompactSupport.smul_left hcf) = c • ofCompactSupport hf hcf := by
  refine RealFracSobolev.ext (Lp.ext ?_)
  filter_upwards [ofCompactSupport_toLp_ae (s := s) (f := c • f) (hf.const_smul c)
      (HasCompactSupport.smul_left hcf), ofCompactSupport_toLp_ae (s := s) hf hcf,
    Lp.coeFn_smul c (ofCompactSupport (s := s) hf hcf).toLp] with x h1 h2 h3
  rw [toLp_smul, h1, h3, Pi.smul_apply, Pi.smul_apply, h2]

private theorem toBessel_ofCompactSupport_eq_schwartz {s : ℝ} {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    (ofCompactSupport (s := s) φ.contDiff φ.hasCompactSupport).toBessel =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
          (TestFunction.toSchwartzMapCLM ℝ φ)) := by
  refine BesselPotentialSpace.ext ?_
  rw [toDistr_toBessel, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]; ext θ
  rw [Lp.toTemperedDistribution_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := (volume : Measure E))]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp
    (ofCompactSupport (s := s) φ.contDiff φ.hasCompactSupport).toLp,
    ofCompactSupport_toLp_ae (s := s) φ.contDiff φ.hasCompactSupport] with x hx1 hx2
  rw [hx1, hx2, Complex.ofRealCLM_apply, SchwartzMap.postcompCLM_apply,
    TestFunction.toSchwartzMapCLM_apply]
  rfl

variable (E) in
/-- Continuous `ℝ`-linear embedding `𝓓(Ω, ℝ) →L[ℝ] tildeSubmodule E s Ω` (`0 ≤ s`, `Ω : Opens E`),
sending `φ` to `ofCompactSupport φ.contDiff φ.hasCompactSupport`. -/
def testToTildeCLM (s : ℝ) (hs : 0 ≤ s) (Ω : Opens E) : 𝓓(Ω, ℝ) →L[ℝ] tildeSubmodule E s Ω :=
  let P : 𝓓(Ω, ℝ) →ₗ[ℝ] RealFracSobolev E s :=
    { toFun := fun φ ↦ ofCompactSupport φ.contDiff φ.hasCompactSupport
      map_add' := fun φ ψ ↦ ofCompactSupport_add_local φ.contDiff φ.hasCompactSupport
        ψ.contDiff ψ.hasCompactSupport
      map_smul' := fun c φ ↦ ofCompactSupport_smul_local c φ.contDiff φ.hasCompactSupport }
  let M : 𝓓(Ω, ℝ) →L[ℝ] H^{s}(E) :=
    ((SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) s 2).restrictScalars ℝ).comp
      ((SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).comp
        (TestFunction.toSchwartzMapCLM ℝ))
  let PCLM : 𝓓(Ω, ℝ) →L[ℝ] RealFracSobolev E s :=
    { toLinearMap := P
      cont := by
        refine continuous_of_continuousAt_zero P ?_
        rw [ContinuousAt, map_zero, tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
        have hbd : ∀ φ : 𝓓(Ω, ℝ), ‖P φ‖ ≤ Real.sqrt (1 + (2 * π) ^ (2 * s)) * ‖M φ‖ := fun φ ↦ by
          have hb := norm_le_norm_toBessel hs (ofCompactSupport φ.contDiff φ.hasCompactSupport)
          rwa [toBessel_ofCompactSupport_eq_schwartz φ] at hb
        have hM0 : Tendsto (fun φ : 𝓓(Ω, ℝ) ↦ ‖M φ‖) (𝓝 0) (𝓝 0) := by
          simpa only [Function.comp_def, map_zero, norm_zero] using
            (continuous_norm.comp M.continuous).tendsto (0 : 𝓓(Ω, ℝ))
        exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd
          (by simpa only [mul_zero] using hM0.const_mul (Real.sqrt (1 + (2 * π) ^ (2 * s)))) }
  PCLM.codRestrict (tildeSubmodule E s Ω)
    (fun φ ↦ ofCompactSupport_mem_tildeSubmodule φ.contDiff φ.hasCompactSupport φ.tsupport_subset)

@[simp, grind =] theorem coe_testToTildeCLM {s : ℝ} (hs : 0 ≤ s) (Ω : Opens E) (φ : 𝓓(Ω, ℝ)) :
    (testToTildeCLM E s hs Ω φ : RealFracSobolev E s) =
      ofCompactSupport φ.contDiff φ.hasCompactSupport := by rfl

/-- `testToTildeCLM E s hs Ω` has dense range in `tildeSubmodule E s Ω`. -/
theorem denseRange_testToTildeCLM (s : ℝ) (hs : 0 ≤ s) (Ω : Opens E) :
    DenseRange (testToTildeCLM E s hs Ω) := fun w ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
  let w₀ : RealFracSobolev E s := w.val
  have hw : w₀ ∈ tildeSubmodule E s Ω := w.property; rw [tildeSubmodule_def] at hw
  obtain ⟨_, hv_mem, hdist⟩ := Metric.mem_closure_iff.mp hw ε hε
  obtain ⟨f, hf, hc, hsupp, rfl⟩ := mem_smoothCompactSubmodule_iff.mp hv_mem
  exact ⟨testToTildeCLM E s hs Ω ⟨f, hf, hc, hsupp⟩, mem_range_self _, hdist⟩

/-- Continuous `ℝ`-linear embedding `DomainNegFracSobolev E s Ω →L[ℝ] 𝓓'(Ω, ℝ)` (`0 ≤ s`,
`Ω : Opens E`), dualizing `testToTildeCLM E s hs Ω`. -/
def domainNegToDistrCLM {s : ℝ} (hs : 0 ≤ s) (Ω : Opens E) :
    DomainNegFracSobolev E s Ω →L[ℝ] 𝓓'(Ω, ℝ) :=
  ((testToTildeCLM E s hs Ω).precompCompactConvergenceCLM ℝ).comp
    { toLinearMap := (ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
        {S : Set (tildeSubmodule E s Ω) | IsCompact S}).toLinearMap
      cont := ContinuousLinearMap.toUniformConvergenceCLM_continuous (RingHom.id ℝ) ℝ
        {S : Set (tildeSubmodule E s Ω) | IsCompact S} (fun _ hS ↦ hS.isVonNBounded ℝ) }

@[simp, grind =] theorem domainNegToDistrCLM_apply {s : ℝ} (hs : 0 ≤ s) (Ω : Opens E)
    (F : DomainNegFracSobolev E s Ω) (φ : 𝓓(Ω, ℝ)) :
    domainNegToDistrCLM hs Ω F φ = F (testToTildeCLM E s hs Ω φ) := by rfl

/-- `domainNegToDistrCLM hs Ω` is injective by density of `testToTildeCLM`. -/
theorem domainNegToDistrCLM_injective {s : ℝ} (hs : 0 ≤ s) (Ω : Opens E) :
    Function.Injective (domainNegToDistrCLM (E := E) hs Ω) := fun F G hFG ↦
  ContinuousLinearMap.ext fun w ↦
    congrFun ((denseRange_testToTildeCLM s hs Ω).equalizer F.continuous G.continuous
      (funext fun φ ↦ congrArg (fun D : 𝓓'(Ω, ℝ) ↦ D φ) hFG)) w

/-- Distributional support of `T : NegFracSobolev E s` (`0 ≤ s`). -/
def negSupport {s : ℝ} (hs : 0 ≤ s) (T : NegFracSobolev E s) : Set E :=
  Distribution.dsupport
    (T.comp ((tildeSubmodule E s Set.univ).subtypeL.comp (testToTildeCLM E s hs ⊤)))

/-- Definitional formula for `negSupport`. -/
theorem negSupport_def {s : ℝ} (hs : 0 ≤ s) (T : NegFracSobolev E s) :
    negSupport hs T = Distribution.dsupport
      (T.comp ((tildeSubmodule E s Set.univ).subtypeL.comp (testToTildeCLM E s hs ⊤))) := by rfl

/-- `negSupport hs T` is closed. -/
theorem isClosed_negSupport {s : ℝ} (hs : 0 ≤ s) (T : NegFracSobolev E s) :
    IsClosed (negSupport hs T) := Distribution.isClosed_dsupport

/-- **Open-set vanishing characterization of `negSupport`**: for `0 ≤ s`, `T : NegFracSobolev E s`,
and open `U : Set E`, `restrictNegCLM E s U T = 0 ↔ Disjoint (negSupport hs T) U`. -/
theorem restrictNegCLM_eq_zero_iff_disjoint_negSupport {s : ℝ} (hs : 0 ≤ s) {U : Set E}
    (hU : IsOpen U) (T : NegFracSobolev E s) :
    restrictNegCLM E s U T = 0 ↔ Disjoint (negSupport hs T) U := by
  let L : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] RealFracSobolev E s :=
    (tildeSubmodule E s Set.univ).subtypeL.comp (testToTildeCLM E s hs ⊤)
  rw [negSupport_def, disjoint_comm,
    ← Distribution.isVanishingOn_iff_disjoint_dsupport (T.comp L) hU]
  refine ⟨fun h0 φ hφ_supp ↦ ?_, fun hvan ↦ ?_⟩
  · let w : tildeSubmodule E s U := ⟨ofCompactSupport φ.contDiff φ.hasCompactSupport,
      ofCompactSupport_mem_tildeSubmodule φ.contDiff φ.hasCompactSupport hφ_supp⟩
    have hw0 : restrictNegCLM E s U T w = 0 := by rw [h0]; rfl
    exact hw0
  · apply domainNegToDistrCLM_injective hs ⟨U, hU⟩; ext ψ
    rw [domainNegToDistrCLM_apply, map_zero, zero_apply]
    exact hvan ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩ ψ.tsupport_subset

/-- **Closed-set containment characterization of `negSupport`**: for `0 ≤ s`,
`T : NegFracSobolev E s`, and closed `F : Set E`,
`negSupport hs T ⊆ F ↔ restrictNegCLM E s Fᶜ T = 0`. -/
theorem negSupport_subset_iff_restrictNegCLM_compl_eq_zero {s : ℝ} (hs : 0 ≤ s) {F : Set E}
    (hF : IsClosed F) (T : NegFracSobolev E s) :
    negSupport hs T ⊆ F ↔ restrictNegCLM E s Fᶜ T = 0 := by
  rw [restrictNegCLM_eq_zero_iff_disjoint_negSupport hs hF.isOpen_compl T,
    disjoint_compl_right_iff_subset]

@[simp] theorem negSupport_zero {s : ℝ} (hs : 0 ≤ s) :
    negSupport hs (0 : NegFracSobolev E s) = ∅ := by
  rw [negSupport_def]
  exact (Distribution.dsupport_eq_empty_iff ((0 : NegFracSobolev E s).comp
    ((tildeSubmodule E s Set.univ).subtypeL.comp (testToTildeCLM E s hs ⊤)))).mpr rfl

/-- Subadditivity of `negSupport` under addition. -/
theorem negSupport_add_subset {s : ℝ} (hs : 0 ≤ s) (T₁ T₂ : NegFracSobolev E s) :
    negSupport hs (T₁ + T₂) ⊆ negSupport hs T₁ ∪ negSupport hs T₂ := by
  let L := (tildeSubmodule E s Set.univ).subtypeL.comp (testToTildeCLM E s hs ⊤)
  have hfn : ⇑((T₁ + T₂).comp L) = ⇑(T₁.comp L) + ⇑(T₂.comp L) := rfl
  rw [negSupport_def, negSupport_def, negSupport_def]
  exact fun _ hx ↦ Distribution.dsupport_add_subset (T₁.comp L) (T₂.comp L) (hfn ▸ hx)

/-- Scalar multiplication shrinks `negSupport`. -/
theorem negSupport_smul_subset {s : ℝ} (hs : 0 ≤ s) (c : ℝ) (T : NegFracSobolev E s) :
    negSupport hs (c • T) ⊆ negSupport hs T := by
  rw [negSupport_def, negSupport_def]
  refine Distribution.dsupport_subset_dsupport fun _ _ hvan φ hφ ↦ ?_
  change c • (T.comp _ φ) = 0; rw [hvan φ hφ, smul_zero]

@[simp] theorem negSupport_neg {s : ℝ} (hs : 0 ≤ s) (T : NegFracSobolev E s) :
    negSupport hs (-T) = negSupport hs T := by
  have h1 := negSupport_smul_subset hs (-1 : ℝ) T
  have h2 := negSupport_smul_subset hs (-1 : ℝ) (-T)
  rw [neg_one_smul] at h1; rw [neg_one_smul, neg_neg] at h2; exact Subset.antisymm h1 h2

end DistributionalSupport

/-! ### Contractive `L²` Embeddings, Operator Embeddings, and `opAdjoint` -/

section EmbeddingsAndOperators

private theorem inner_restrictToDomainLp_eq_setIntegral {Ω : Set E}
    (F : Lp ℝ 2 (volume.restrict Ω)) (f : Lp ℝ 2 (volume : Measure E)) :
    ⟪F, restrictToDomainLp Ω f⟫_ℝ = ∫ x in Ω, F x * f x := by
  rw [L2.inner_def]
  refine integral_congr_ae ((coeFn_restrictToDomainLp Ω f).mono fun x hx ↦ ?_)
  change inner ℝ (F x) (restrictToDomainLp Ω f x) = F x * f x
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private theorem locallyIntegrableOn_lp_restrict {Ω : Set E} (hΩ : IsOpen Ω)
    (F : Lp ℝ 2 (volume.restrict Ω)) : LocallyIntegrableOn F Ω volume := by
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]; intro K hKΩ hK
  have hK_lt : (volume.restrict Ω) K < ⊤ := by
    rw [Measure.restrict_apply hK.isClosed.measurableSet]
    exact lt_of_le_of_lt (measure_mono inter_subset_left) hK.measure_lt_top
  have hint_sub : Integrable F ((volume.restrict Ω).restrict K) :=
    integrableOn_Lp_of_measure_ne_top F one_le_two hK_lt.ne
  rwa [Measure.restrict_restrict_of_subset hKΩ] at hint_sub

variable (E) in
/-- Contractive `L²(Ω)` embedding `Lp ℝ 2 (volume.restrict Ω) →L[ℝ] DomainNegFracSobolev E s Ω`. -/
def domainLpToNegCLM (s : ℝ) (Ω : Set E) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] DomainNegFracSobolev E s Ω :=
  (ContinuousLinearMap.precomp ℝ ((restrictToDomainLp Ω).comp
    ((toLpCLM (E := E) (s := s)).comp (tildeSubmodule E s Ω).subtypeL))).comp (innerSL ℝ)

/-- Definitional formula for `domainLpToNegCLM` on `f`. -/
theorem domainLpToNegCLM_apply {s : ℝ} {Ω : Set E} (f : Lp ℝ 2 (volume.restrict Ω)) :
    domainLpToNegCLM E s Ω f = (innerSL ℝ f).comp ((restrictToDomainLp Ω).comp
      ((toLpCLM (E := E) (s := s)).comp (tildeSubmodule E s Ω).subtypeL)) := by rfl

@[simp, grind =] theorem domainLpToNegCLM_apply_apply {s : ℝ} {Ω : Set E}
    (f : Lp ℝ 2 (volume.restrict Ω)) (w : tildeSubmodule E s Ω) :
    domainLpToNegCLM E s Ω f w = ⟪f, restrictToDomainLp Ω w.val.toLp⟫_ℝ := by
  simp [domainLpToNegCLM_apply, innerSL_apply_apply]

/-- Exact constant-`1` norm bound `‖domainLpToNegCLM E s Ω f‖ ≤ ‖f‖`. -/
theorem norm_domainLpToNegCLM_apply_le {s : ℝ} {Ω : Set E} (f : Lp ℝ 2 (volume.restrict Ω)) :
    ‖domainLpToNegCLM E s Ω f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun w ↦ by
    rw [domainLpToNegCLM_apply_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (norm_restrictToDomainLp_le Ω w.val.toLp) (norm_nonneg f)).trans
        (mul_le_mul_of_nonneg_left (norm_toLp_le w.val) (norm_nonneg f))

/-- Operator-norm bound `‖domainLpToNegCLM E s Ω‖ ≤ 1`. -/
theorem norm_domainLpToNegCLM_le (s : ℝ) (Ω : Set E) : ‖domainLpToNegCLM E s Ω‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_domainLpToNegCLM_apply_le f

/-- When `Ω` is open, `domainLpToNegCLM E s Ω` is injective for every `s : ℝ`. -/
theorem domainLpToNegCLM_injective {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) :
    Function.Injective (domainLpToNegCLM E s Ω) := by
  rw [injective_iff_map_eq_zero]; intro F hF_zero
  have hae := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (locallyIntegrableOn_lp_restrict hΩ F) fun χ hχ hχc hsupp ↦ by
      let w : tildeSubmodule E s Ω :=
        ⟨ofCompactSupport hχ hχc, ofCompactSupport_mem_tildeSubmodule hχ hχc hsupp⟩
      have h0 : domainLpToNegCLM E s Ω F w = 0 := by rw [hF_zero]; rfl
      rw [domainLpToNegCLM_apply_apply, inner_restrictToDomainLp_eq_setIntegral] at h0
      have h1 : (∫ x in Ω, F x * w.val.toLp x) = ∫ x in Ω, χ x * F x := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (ofCompactSupport_toLp_ae (s := s) hχ hχc)] with x hx
        rw [hx, mul_comm]
      have h2 : (∫ x : E, χ x • F x) = ∫ x in Ω, χ x * F x := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (hsupp hm)]]; rfl
      linarith
  refine Lp.ext ?_
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mpr hae,
    Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx1 hx2
  rw [hx1, hx2, Pi.zero_apply]

variable (E) in
/-- Contractive global `L²(E)` embedding `Lp ℝ 2 volume →L[ℝ] NegFracSobolev E s`. -/
def lpToNegCLM (s : ℝ) : Lp ℝ 2 (volume : Measure E) →L[ℝ] NegFracSobolev E s :=
  (ContinuousLinearMap.precomp ℝ (toLpCLM (E := E) (s := s))).comp (innerSL ℝ)

/-- Definitional formula for `lpToNegCLM` on `f`. -/
theorem lpToNegCLM_apply {s : ℝ} (f : Lp ℝ 2 (volume : Measure E)) :
    lpToNegCLM E s f = (innerSL ℝ f).comp (toLpCLM (E := E) (s := s)) := by rfl

@[simp, grind =] theorem lpToNegCLM_apply_apply {s : ℝ} (f : Lp ℝ 2 (volume : Measure E))
    (v : RealFracSobolev E s) : lpToNegCLM E s f v = ⟪f, v.toLp⟫_ℝ := by
  simp [lpToNegCLM_apply, innerSL_apply_apply]

/-- Exact constant-`1` norm bound `‖lpToNegCLM E s f‖ ≤ ‖f‖`. -/
theorem norm_lpToNegCLM_apply_le {s : ℝ} (f : Lp ℝ 2 (volume : Measure E)) :
    ‖lpToNegCLM E s f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦ by
    rw [lpToNegCLM_apply_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm f v.toLp).trans
      (mul_le_mul_of_nonneg_left (norm_toLp_le v) (norm_nonneg f))

/-- Operator-norm bound `‖lpToNegCLM E s‖ ≤ 1`. -/
theorem norm_lpToNegCLM_le (s : ℝ) : ‖lpToNegCLM E s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_lpToNegCLM_apply_le f

/-- Compatibility of `lpToNegCLM` with domain restriction on measurable sets:
`restrictNegCLM E s U (lpToNegCLM E s f) = domainLpToNegCLM E s U (restrictToDomainLp U f)`. -/
theorem restrictNegCLM_lpToNegCLM_eq {s : ℝ} {U : Set E} (hU : MeasurableSet U)
    (f : Lp ℝ 2 (volume : Measure E)) :
    restrictNegCLM E s U (lpToNegCLM E s f) = domainLpToNegCLM E s U (restrictToDomainLp U f) := by
  ext w
  rw [restrictNegCLM_apply_coe, lpToNegCLM_apply_apply, domainLpToNegCLM_apply_apply,
    inner_restrictToDomainLp_eq_setIntegral, L2.inner_def]
  have hcompl : ∫ x in Uᶜ, inner ℝ (f x) (w.val.toLp x) = 0 :=
    setIntegral_eq_zero_of_ae_eq_zero <| (mem_zeroOutsideSubmodule_iff.mp
      (tildeSubmodule_le_zeroOutsideSubmodule s U w.property)).mono fun x hx hxUc ↦ by
      simp [hx hxUc]
  rw [← integral_add_compl hU (L2.integrable_inner (𝕜 := ℝ) f w.val.toLp), hcompl, add_zero]
  refine integral_congr_ae ((coeFn_restrictToDomainLp U f).mono fun x hx ↦ ?_)
  change inner ℝ (f x) (w.val.toLp x) = (restrictToDomainLp U f) x * w.val.toLp x
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

/-- **Exact constant-`1` domain-restricted `L²` bound**: for open `U : Set E` and
`f : Lp ℝ 2 volume`, `‖restrictNegCLM E s U (lpToNegCLM E s f)‖ ≤ ‖restrictToDomainLp U f‖`. -/
theorem norm_restrictNegCLM_lpToNegCLM_le {s : ℝ} {U : Set E} (hU : IsOpen U)
    (f : Lp ℝ 2 (volume : Measure E)) :
    ‖restrictNegCLM E s U (lpToNegCLM E s f)‖ ≤ ‖restrictToDomainLp U f‖ := by
  rw [restrictNegCLM_lpToNegCLM_eq hU.measurableSet f]
  exact norm_domainLpToNegCLM_apply_le (restrictToDomainLp U f)

/-- **Domain vanishing characterization on `L²`**: for open `U : Set E` and `f : Lp ℝ 2 volume`,
`restrictNegCLM E s U (lpToNegCLM E s f) = 0 ↔ restrictToDomainLp U f = 0`. -/
theorem restrictNegCLM_lpToNegCLM_eq_zero_iff {s : ℝ} {U : Set E} (hU : IsOpen U)
    (f : Lp ℝ 2 (volume : Measure E)) :
    restrictNegCLM E s U (lpToNegCLM E s f) = 0 ↔ restrictToDomainLp U f = 0 := by
  rw [restrictNegCLM_lpToNegCLM_eq hU.measurableSet f]
  exact ⟨fun h ↦ domainLpToNegCLM_injective hU (h.trans (map_zero _).symm), fun h ↦ by simp [h]⟩

/-- `lpToNegCLM E s` is injective for every `s : ℝ`. -/
theorem lpToNegCLM_injective (s : ℝ) : Function.Injective (lpToNegCLM E s) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  have hae := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp f).locallyIntegrable one_le_two).locallyIntegrableOn univ) fun χ hχ hχc _ ↦ by
      have h0 : lpToNegCLM E s f (ofCompactSupport hχ hχc) = 0 := by rw [hf]; rfl
      rw [lpToNegCLM_apply_apply, L2.inner_def] at h0
      refine (integral_congr_ae ?_).trans h0
      filter_upwards [ofCompactSupport_toLp_ae (s := s) hχ hχc] with x hx
      simp [RCLike.inner_apply, hx, smul_eq_mul]
  refine Lp.ext ?_
  filter_upwards [hae, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx1 hx2
  rw [hx1 trivial, hx2, Pi.zero_apply]

variable (E) in
/-- Canonical contractive operator embedding `B(L²(E), L²(E)) →L[ℝ] B(H^s(E), H^{-s}(E))`. -/
def l2OpToHsNegCLM (s : ℝ) :
    (Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) →L[ℝ]
      (RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ (lpToNegCLM E s).comp (A.comp (toLpCLM (E := E) (s := s)))
      map_add' := fun _ _ ↦ by ext u v; simp
      map_smul' := fun _ _ ↦ by ext u v; simp }
    1 (fun A ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply, toLpCLM_apply]
      exact (norm_lpToNegCLM_apply_le (A u.toLp)).trans
        ((A.le_opNorm u.toLp).trans (mul_le_mul_of_nonneg_left (norm_toLp_le u) (norm_nonneg A))))

/-- Formula for `l2OpToHsNegCLM E s A u`. -/
theorem l2OpToHsNegCLM_apply {s : ℝ}
    (A : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (u : RealFracSobolev E s) : l2OpToHsNegCLM E s A u = lpToNegCLM E s (A u.toLp) := by
  ext v; simp [l2OpToHsNegCLM]

@[simp, grind =] theorem l2OpToHsNegCLM_apply_apply {s : ℝ}
    (A : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E))
    (u v : RealFracSobolev E s) : l2OpToHsNegCLM E s A u v = ⟪A u.toLp, v.toLp⟫_ℝ := by
  rw [l2OpToHsNegCLM_apply, lpToNegCLM_apply_apply]

/-- Operator-norm bound `‖l2OpToHsNegCLM E s‖ ≤ 1`. -/
theorem norm_l2OpToHsNegCLM_le (s : ℝ) : ‖l2OpToHsNegCLM E s‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise operator-norm bound `‖l2OpToHsNegCLM E s A‖ ≤ ‖A‖`. -/
theorem norm_l2OpToHsNegCLM_apply_le {s : ℝ}
    (A : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) :
    ‖l2OpToHsNegCLM E s A‖ ≤ ‖A‖ := by
  simpa only [one_mul] using (l2OpToHsNegCLM E s).le_of_opNorm_le (norm_l2OpToHsNegCLM_le s) A

variable (E) in
/-- Canonical contractive operator restriction
`B(H^s(E), H^{-s}(E)) →L[ℝ] B(H̃^s(Ω), H^{-s}(Ω))`. -/
def hsNegOpToDomainCLM (s : ℝ) (Ω : Set E) :
    (RealFracSobolev E s →L[ℝ] NegFracSobolev E s) →L[ℝ]
      (tildeSubmodule E s Ω →L[ℝ] DomainNegFracSobolev E s Ω) :=
  LinearMap.mkContinuous
    { toFun := fun Ψ ↦ (restrictNegCLM E s Ω).comp (Ψ.comp (tildeSubmodule E s Ω).subtypeL)
      map_add' := fun _ _ ↦ by ext u v; rfl
      map_smul' := fun _ _ ↦ by ext u v; rfl }
    1 (fun Ψ ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Ψ) fun u ↦
        (norm_restrictNegCLM_apply_le (Ψ u.val)).trans (Ψ.le_opNorm u.val))

/-- Formula for `hsNegOpToDomainCLM E s Ω Ψ u`. -/
theorem hsNegOpToDomainCLM_apply {s : ℝ} {Ω : Set E}
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) (u : tildeSubmodule E s Ω) :
    hsNegOpToDomainCLM E s Ω Ψ u = restrictNegCLM E s Ω (Ψ u.val) := by rfl

@[simp, grind =] theorem hsNegOpToDomainCLM_apply_apply {s : ℝ} {Ω : Set E}
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s)
    (u v : tildeSubmodule E s Ω) : hsNegOpToDomainCLM E s Ω Ψ u v = Ψ u.val v.val := by rfl

/-- Operator-norm bound `‖hsNegOpToDomainCLM E s Ω‖ ≤ 1`. -/
theorem norm_hsNegOpToDomainCLM_le (s : ℝ) (Ω : Set E) : ‖hsNegOpToDomainCLM E s Ω‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise operator-norm bound `‖hsNegOpToDomainCLM E s Ω Ψ‖ ≤ ‖Ψ‖`. -/
theorem norm_hsNegOpToDomainCLM_apply_le {s : ℝ} {Ω : Set E}
    (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    ‖hsNegOpToDomainCLM E s Ω Ψ‖ ≤ ‖Ψ‖ := by
  simpa only [one_mul] using
    (hsNegOpToDomainCLM E s Ω).le_of_opNorm_le (norm_hsNegOpToDomainCLM_le s Ω) Ψ

/-- Isometric Banach transposition `Ψ ↦ Ψ^*` on `B(H^s(E), H^{-s}(E))`, defined via
`ContinuousLinearMap.flipₗᵢ` so `(opAdjoint Ψ u) v = Ψ v u`. -/
def opAdjoint {s : ℝ} :
    (RealFracSobolev E s →L[ℝ] NegFracSobolev E s) ≃ₗᵢ[ℝ]
      (RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :=
  ContinuousLinearMap.flipₗᵢ ℝ (RealFracSobolev E s) (RealFracSobolev E s) ℝ

/-- Definitional formula for `opAdjoint`. -/
theorem opAdjoint_def {s : ℝ} : opAdjoint (E := E) (s := s) =
    ContinuousLinearMap.flipₗᵢ ℝ (RealFracSobolev E s) (RealFracSobolev E s) ℝ := by rfl

@[simp, grind =] theorem opAdjoint_apply {s : ℝ} (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s)
    (u v : RealFracSobolev E s) : opAdjoint Ψ u v = Ψ v u := by rfl

@[simp] theorem opAdjoint_opAdjoint {s : ℝ} (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    opAdjoint (opAdjoint Ψ) = Ψ := by rfl

@[simp] theorem opAdjoint_symm {s : ℝ} : (opAdjoint (E := E) (s := s)).symm = opAdjoint := by rfl

@[simp] theorem norm_opAdjoint {s : ℝ} (Ψ : RealFracSobolev E s →L[ℝ] NegFracSobolev E s) :
    ‖opAdjoint Ψ‖ = ‖Ψ‖ := opAdjoint.norm_map Ψ

/-- `opAdjoint` intertwines `l2OpToHsNegCLM` with `ContinuousLinearMap.adjoint` on `L²(E)`. -/
@[simp] theorem opAdjoint_l2OpToHsNegCLM {s : ℝ}
    (A : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E)) :
    opAdjoint (l2OpToHsNegCLM E s A) = l2OpToHsNegCLM E s (ContinuousLinearMap.adjoint A) := by
  ext u v
  rw [opAdjoint_apply, l2OpToHsNegCLM_apply_apply, l2OpToHsNegCLM_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- Symmetry of `fracDirichletFormCLM E s` under `opAdjoint`. -/
@[simp] theorem opAdjoint_fracDirichletFormCLM (s : ℝ) :
    opAdjoint (fracDirichletFormCLM E s) = fracDirichletFormCLM E s := by
  ext u v; exact fracDirichletFormCLM_symm v u

end EmbeddingsAndOperators

/-! ### Part 4: Concrete `[Nontrivial E]` Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial E]` witness for `ProbabilityTheory.RealBesselSpace`: for every regularity
`r : ℝ`, there exists a nonzero element `u : RealBesselSpace E r` vanishing distributionally on
`ball 0 1`. -/
theorem exists_nonzero_realBesselSpace_isVanishingOn_toDistr_ball [Nontrivial E] (r : ℝ) :
    ∃ u : RealBesselSpace E r,
      u ≠ 0 ∧ Distribution.IsVanishingOn u.val.toDistr (ball (0 : E) 1) := by
  obtain ⟨c, hc_norm⟩ := exists_norm_three (E := E)
  let b : ContDiffBump c :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  set ψ₀ : 𝓢(E, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  set ψ : 𝓢(E, ℂ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ₀
  let u : RealBesselSpace E r := realSchwartzToRealBesselCLM r ψ₀
  refine ⟨u, fun h0 ↦ ?_, fun φ hsupp ↦ ?_⟩
  · have hev : ∫ x : E, ψ x • ψ x = 0 := by
      have h := congrArg (fun T : 𝓢'(E, ℂ) ↦ T ψ)
        (congrArg (fun w : RealBesselSpace E r ↦ w.val.toDistr) h0)
      simpa [u, ψ, toDistr_val_realSchwartzToRealBesselCLM,
        SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := (volume : Measure E))] using h
    have hre : (∫ x : E, ψ x • ψ x).re = 0 := by simpa using congrArg Complex.re hev
    have hre_eq : (∫ x : E, ψ x • ψ x).re = ∫ x : E, (b x) ^ 2 := by
      rw [show (fun x : E ↦ ψ x • ψ x) = fun x : E ↦ (((b x) ^ 2 : ℝ) : ℂ) by
        ext x; simp [ψ, ψ₀, Complex.ofRealCLM_apply, sq], integral_complex_ofReal,
        Complex.ofReal_re]
    have hcs_sq := b.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
    have hpos : 0 < ∫ x : E, (b x) ^ 2 :=
      (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
        ((b.continuous.pow 2).integrable_of_hasCompactSupport hcs_sq)).mpr <|
        lt_of_lt_of_le (measure_ball_pos volume c b.rIn_pos)
          (measure_mono fun x hx ↦ by simp [b.one_of_mem_closedBall (ball_subset_closedBall hx)])
    linarith
  · rw [show u.val.toDistr = (ψ : 𝓢'(E, ℂ)) from toDistr_val_realSchwartzToRealBesselCLM r ψ₀,
      SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := (volume : Measure E))]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ball (0 : E) 1
    · have hdist : 1 ≤ dist x c := by
        rw [dist_eq_norm]
        linarith [mem_ball_zero_iff.mp hx, norm_sub_rev c x ▸ norm_sub_norm_le c x]
      simp [ψ, ψ₀, Complex.ofRealCLM_apply, b.zero_of_le_dist hdist]
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)]

/-- Concrete `[Nontrivial E]` witness for `lpToNegCLM`, `restrictNegCLM`, and `negSupport`:
for `0 ≤ s`, there exist disjoint nonempty open balls `U₁, U₂ ⊆ E` and `f : Lp ℝ 2 volume` such
that `T = lpToNegCLM E s f` satisfies `T ≠ 0`, `restrictNegCLM E s U₁ T ≠ 0`,
`restrictNegCLM E s U₂ T = 0`, `(negSupport hs T).Nonempty`, and
`negSupport hs T ⊆ closedBall 0 1`. -/
theorem exists_separated_balls_negSupport_witness [Nontrivial E] {s : ℝ} (hs : 0 ≤ s) :
    ∃ (U₁ U₂ : Set E) (f : Lp ℝ 2 (volume : Measure E)),
      IsOpen U₁ ∧ U₁.Nonempty ∧ IsOpen U₂ ∧ U₂.Nonempty ∧ Disjoint U₁ U₂ ∧
      lpToNegCLM E s f ≠ 0 ∧ restrictNegCLM E s U₁ (lpToNegCLM E s f) ≠ 0 ∧
      restrictNegCLM E s U₂ (lpToNegCLM E s f) = 0 ∧
      (negSupport hs (lpToNegCLM E s f)).Nonempty ∧
      negSupport hs (lpToNegCLM E s f) ⊆ closedBall (0 : E) 1 := by
  obtain ⟨c, hc_norm⟩ := exists_norm_three (E := E)
  set U₁ : Set E := ball (0 : E) 1; set U₂ : Set E := ball c 1
  have hdisj_cb : Disjoint (closedBall (0 : E) 1) U₂ := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have h1 : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx1
    have h2 : ‖x - c‖ < 1 := by simpa [U₂, mem_ball, dist_eq_norm] using hx2
    linarith [norm_sub_rev c x ▸ norm_sub_norm_le c x]
  let b : ContDiffBump (0 : E) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have hb_U₁ : tsupport (b : E → ℝ) ⊆ U₁ :=
    b.tsupport_eq.trans_subset (closedBall_subset_ball (by dsimp [b]; norm_num))
  let u : RealFracSobolev E s := ofCompactSupport b.contDiff b.hasCompactSupport
  have hu_U₁ : u ∈ tildeSubmodule E s U₁ :=
    ofCompactSupport_mem_tildeSubmodule b.contDiff b.hasCompactSupport hb_U₁
  set f : Lp ℝ 2 (volume : Measure E) := u.toLp
  have hf_ae : (f : E → ℝ) =ᵐ[volume] b := ofCompactSupport_toLp_ae b.contDiff b.hasCompactSupport
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hnull : ∀ᵐ x ∂volume, x ∉ ball (0 : E) (1 / 4) := by
      filter_upwards [hf_ae, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hbx hz hx_in
      have hb1 := b.one_of_mem_closedBall (ball_subset_closedBall hx_in)
      have hf0 : f x = 0 := by rw [h0, hz, Pi.zero_apply]
      linarith
    exact (measure_ball_pos volume (0 : E) (by norm_num : (0 : ℝ) < 1 / 4)).ne'
      (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull)
  set T : NegFracSobolev E s := lpToNegCLM E s f
  have hres_U₁ : restrictNegCLM E s U₁ T ≠ 0 := fun h0 ↦ by
    have hev : restrictNegCLM E s U₁ T ⟨u, hu_U₁⟩ = 0 := by rw [h0]; rfl
    rw [restrictNegCLM_apply_coe, lpToNegCLM_apply_apply, real_inner_self_eq_norm_sq] at hev
    exact hf_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hev))
  have hsupp_ne : (negSupport hs T).Nonempty := ne_empty_iff_nonempty.mp fun hemp ↦
    hres_U₁ <| (restrictNegCLM_eq_zero_iff_disjoint_negSupport hs isOpen_ball T).mpr
      (hemp ▸ empty_disjoint U₁)
  have hsupp_cb : negSupport hs T ⊆ closedBall (0 : E) 1 := by
    rw [negSupport_subset_iff_restrictNegCLM_compl_eq_zero hs isClosed_closedBall T,
      restrictNegCLM_lpToNegCLM_eq_zero_iff isClosed_closedBall.isOpen_compl f]
    refine Lp.ext ?_
    filter_upwards [coeFn_restrictToDomainLp (closedBall (0 : E) 1)ᶜ f, ae_restrict_of_ae hf_ae,
      ae_restrict_mem isClosed_closedBall.isOpen_compl.measurableSet,
      Lp.coeFn_zero ℝ 2 (volume.restrict (closedBall (0 : E) 1)ᶜ)] with x hx1 hx2 hxc hx0
    rw [hx1, hx2, hx0, Pi.zero_apply]
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hxc (ball_subset_closedBall (hb_U₁ hm))
  exact ⟨U₁, U₂, f, isOpen_ball, ⟨0, mem_ball_self zero_lt_one⟩, isOpen_ball,
    ⟨c, mem_ball_self zero_lt_one⟩, hdisj_cb.mono_left ball_subset_closedBall,
    fun h0 ↦ hres_U₁ (by dsimp only [T]; rw [h0, map_zero]), hres_U₁,
    (restrictNegCLM_eq_zero_iff_disjoint_negSupport hs isOpen_ball T).mpr
      (hdisj_cb.mono_left hsupp_cb), hsupp_ne, hsupp_cb⟩

end Witnesses

end FractionalSobolev
