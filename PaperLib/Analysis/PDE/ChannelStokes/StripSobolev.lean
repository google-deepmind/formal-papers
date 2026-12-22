module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.PDE.ChannelStokes.FourierMode
public import PaperLib.Analysis.PDE.ChannelStokes.StripSpaces
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.IntervalIndicator
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Invariant
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.RadonNikodym
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Channel Strip Weak Derivatives, Cross-Sectional Flux, and Solenoidal Velocity Spaces

Reusable two-dimensional channel-strip Sobolev infrastructure on
`S = ℝ × (-1, 1) ⊆ EuclideanSpace ℝ (Fin 2)` built on `StripSpaces`: planar coordinates, continuous
directional and coordinate weak derivatives, weak divergence, zero wall trace on finite slices,
continuous vertical cross-section flux functionals with the flux–divergence identity, and global
and uniformly local solenoidal zero-wall velocity Banach spaces.

## Main declarations

* `pt2D`, `eX`, `eY`, `partXL`, `partYL`, `weakDivL`: planar channel coordinates, continuous
  coordinate weak derivatives on `W^{k,2}(Ω)` (built on `Wkp.lineDerivL`), and weak divergence.
* `horizCutoffSliceL`, `HasZeroWallTraceSlice`, `crossSectionFluxSliceL`,
  `crossSectionFluxSliceL_sub`, `crossSectionFluxStripL`, `crossSectionFluxULL`: horizontal smooth
  cutoffs, zero wall trace along `y = ±1`, vertical cross-section flux functionals, and the
  flux–divergence identity on channel slices.
* `stripH1SolenoidalSubmodule`, `StripH1Solenoidal`, `stripH2SolenoidalSubmodule`,
  `StripH2Solenoidal`, `uniformLocalH2SolenoidalSubmodule`, `UniformLocalH2Solenoidal`: closed
  global `H₀¹`/`H² ∩ H₀¹` and uniformly local `𝕏²` solenoidal zero-wall velocity spaces.
* `crossSectionFluxStripL_eq_zero_of_solenoidal`, `crossSectionFluxULL_eq_zero`,
  `stripH2SolenoidalToUL`: automatic vanishing of cross-sectional flux in `H₀¹(S)`, invariance of
  zero flux in `𝕏²(S)`, and the continuous embedding
  `StripH2Solenoidal →L[ℝ] UniformLocalH2Solenoidal`.

## References

* Giovanni P. Galdi, Filippo Gazzola, Mikhail V. Korobkov, Xiao Ren, Gianmarco Sperone, *On the
  uniqueness and structural stability of Couette-Poiseuille flow in a channel for arbitrary
  values of the flux*, arXiv:2602.16460 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv NNReal Topology

namespace TauCeti.PDE.ChannelStokes

/-! ### Section 1a: Coordinates, Partial Derivatives, Cross-Sectional Flux, and Velocity Spaces -/

section CoordinatesAndDerivatives

/-- Point `(x, y) ∈ EuclideanSpace ℝ (Fin 2)` in planar channel coordinates. -/
def pt2D (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

theorem pt2D_def (x y : ℝ) : pt2D x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] := by rfl

@[simp] theorem pt2D_zero (x y : ℝ) : pt2D x y 0 = x := by rfl

@[simp] theorem pt2D_one (x y : ℝ) : pt2D x y 1 = y := by rfl

@[simp] theorem pt2D_coords (p : EuclideanSpace ℝ (Fin 2)) : pt2D (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

@[simp] theorem pt2D_add_horizShift (x y s : ℝ) :
    pt2D x y + horizShift s = pt2D (x + s) y := by
  ext i; fin_cases i <;> simp

/-- Horizontal unit basis vector `(1, 0) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def eX : EuclideanSpace ℝ (Fin 2) := pt2D 1 0

/-- Vertical unit basis vector `(0, 1) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def eY : EuclideanSpace ℝ (Fin 2) := pt2D 0 1

theorem eX_def : eX = pt2D 1 0 := by rfl

theorem eY_def : eY = pt2D 0 1 := by rfl

@[simp] theorem eX_zero : eX 0 = 1 := by rfl

@[simp] theorem eX_one : eX 1 = 0 := by rfl

@[simp] theorem eY_zero : eY 0 = 0 := by rfl

@[simp] theorem eY_one : eY 1 = 1 := by rfl

private theorem contDiff_coord0 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := by
  simpa using (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private theorem contDiff_pt2D_fst (y : ℝ) : ContDiff ℝ ∞ (fun x : ℝ ↦ pt2D x y) := by
  have heq : (fun x : ℝ ↦ pt2D x y) = fun x ↦ pt2D 0 y + x • eX := by
    ext x i; fin_cases i <;> simp
  rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem contDiff_pt2D_snd (x : ℝ) : ContDiff ℝ ∞ (fun y : ℝ ↦ pt2D x y) := by
  have heq : (fun y : ℝ ↦ pt2D x y) = fun y ↦ pt2D x 0 + y • eY := by
    ext y i; fin_cases i <;> simp
  rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem hasDerivAt_pt2D_fst {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (pt2D x y)) :
    HasDerivAt (fun t ↦ f (pt2D t y)) (fderiv ℝ f (pt2D x y) eX) x := by
  have hpt : HasDerivAt (fun t : ℝ ↦ pt2D t y) eX x := by
    have heq : (fun t : ℝ ↦ pt2D t y) = fun t ↦ pt2D 0 y + t • eX := by
      ext t i; fin_cases i <;> simp
    rw [heq]; simpa using ((hasDerivAt_id x).smul_const eX).const_add (pt2D 0 y)
  exact hf.hasFDerivAt.comp_hasDerivAt x hpt

private theorem hasDerivAt_pt2D_snd {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (pt2D x y)) :
    HasDerivAt (fun t ↦ f (pt2D x t)) (fderiv ℝ f (pt2D x y) eY) y := by
  have hpt : HasDerivAt (fun t : ℝ ↦ pt2D x t) eY y := by
    have heq : (fun t : ℝ ↦ pt2D x t) = fun t ↦ pt2D x 0 + t • eY := by
      ext t i; fin_cases i <;> simp
    rw [heq]; simpa using ((hasDerivAt_id y).smul_const eY).const_add (pt2D x 0)
  exact hf.hasFDerivAt.comp_hasDerivAt y hpt

private theorem integral_fderiv_eX_pt2D {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiffOn ℝ ∞ f U) {a b y : ℝ} (hab : a ≤ b)
    (hmem : ∀ x ∈ Icc a b, pt2D x y ∈ U) :
    ∫ x in a..b, fderiv ℝ f (pt2D x y) eX = f (pt2D b y) - f (pt2D a y) := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t ↦ f (pt2D t y)) (fderiv ℝ f (pt2D x y) eX) x := by
    intro x hx; rw [uIcc_of_le hab] at hx
    exact hasDerivAt_pt2D_fst ((hf.contDiffAt (hU.mem_nhds (hmem x hx))).differentiableAt (by simp))
  have hi : IntervalIntegrable (fun x ↦ fderiv ℝ f (pt2D x y) eX) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hab]
    exact (((hf.of_le (by simp)).continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (contDiff_pt2D_fst y).continuous.continuousOn hmem).clm_apply continuousOn_const
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

private theorem integrableOn_slice_of_lp {a b : ℝ}
    (g : Lp ℝ 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))))) :
    IntegrableOn g (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  have hlt : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (channelSlice a b : Set _) < ⊤ :=
    (isBounded_channelSlice a b).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 hlt.ne
  exact (Lp.memLp g).integrable one_le_two

private theorem clm_eq_of_contDiffOn {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (Φ₁ Φ₂ : Wkp volume Omega 2 k →L[ℝ] F) (u : Wkp volume Omega 2 k)
    (h : ∀ (w : Wkp volume Omega 2 k) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      ContDiffOn ℝ ∞ f Omega →
      (Wkp.value k w : _ → ℝ) =ᵐ[volume.restrict (Omega : Set _)] f → Φ₁ w = Φ₂ w) :
    Φ₁ u = Φ₂ u :=
  closure_minimal
    (s := {w : Wkp volume Omega 2 k | ∃ f : _ → ℝ, ContDiffOn ℝ ∞ f Omega ∧
      (Wkp.value k w : _ → ℝ) =ᵐ[volume.restrict (Omega : Set _)] f})
    (fun w hw ↦ let ⟨f, hf, hwf⟩ := hw; h w f hf hwf)
    (isClosed_eq Φ₁.continuous Φ₂.continuous)
    (Wkp.dense_contDiffOn_representatives (by norm_num) k u)

private def prodToE2 : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem prodToE2_apply (q : ℝ × ℝ) : prodToE2 q = pt2D q.1 q.2 := by
  ext i; fin_cases i <;> simp [prodToE2, pt2D]

private theorem measurePreserving_prodToE2 :
    MeasurePreserving prodToE2 (volume.prod volume) volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (volume_preserving_finTwoArrow ℝ).symm

private theorem measurePreserving_prodToE2_slice (c d : ℝ) :
    MeasurePreserving prodToE2
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (-1 : ℝ) 1)))
      (volume.restrict (channelSlice c d : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hpre : prodToE2 ⁻¹' (channelSlice c d : Set (EuclideanSpace ℝ (Fin 2))) =
      Ioo c d ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; simp [prodToE2_apply, mem_channelSlice_iff, mem_prod, and_assoc]
  rw [Measure.prod_restrict]
  simpa only [hpre] using
    measurePreserving_prodToE2.restrict_preimage (measurableSet_channelSlice c d)

private theorem setIntegral_channelSlice_eq_iterated {c d : ℝ} (hcd : c ≤ d)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : IntegrableOn g (channelSlice c d : Set (EuclideanSpace ℝ (Fin 2))) volume) :
    IntegrableOn (fun y ↦ ∫ x in c..d, g (pt2D x y)) (Ioo (-1 : ℝ) 1) volume ∧
      (∫ p in (channelSlice c d : Set _), g p =
        ∫ y in (-1 : ℝ)..1, ∫ x in c..d, g (pt2D x y)) ∧
      (∫ p in (channelSlice c d : Set _), g p =
        ∫ x in c..d, ∫ y in (-1 : ℝ)..1, g (pt2D x y)) := by
  have hmp := measurePreserving_prodToE2_slice c d
  have hprod : Integrable (fun q : ℝ × ℝ ↦ g (pt2D q.1 q.2))
      ((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    simpa only [Function.comp_def, prodToE2_apply] using hmp.integrable_comp_of_integrable hg
  have hx (y : ℝ) : ∫ x in c..d, g (pt2D x y) = ∫ x in Ioo c d, g (pt2D x y) := by
    rw [intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo]
  have hy (x : ℝ) : ∫ y in (-1 : ℝ)..1, g (pt2D x y) = ∫ y in Ioo (-1 : ℝ) 1, g (pt2D x y) := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  have hint : IntegrableOn (fun y ↦ ∫ x in c..d, g (pt2D x y)) (Ioo (-1 : ℝ) 1) volume := by
    simpa only [IntegrableOn, hx] using hprod.integral_prod_right
  have hbase : ∫ p in (channelSlice c d : Set _), g p =
      ∫ q : ℝ × ℝ, g (pt2D q.1 q.2)
        ∂((volume.restrict (Ioo c d)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    rw [← hmp.integral_comp']; simp_rw [prodToE2_apply]
  refine ⟨hint, ?_, ?_⟩
  · rw [hbase, integral_prod_symm _ hprod, intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo]; simp_rw [hx]
  · rw [hbase, integral_prod _ hprod, intervalIntegral.integral_of_le hcd,
      integral_Ioc_eq_integral_Ioo]; simp_rw [hy]

theorem restrictL_lineDerivL {U Omega : Opens (EuclideanSpace ℝ (Fin 2))} (hU : U ≤ Omega)
    (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (u : Wkp volume Omega 2 (k + 1)) :
    Wkp.restrictL hU k (Wkp.lineDerivL v k u) =
      Wkp.lineDerivL v k (Wkp.restrictL hU (k + 1) u) :=
  (Wkp.lineDerivL_eq_of_hasWeakLineDerivOn <|
    (((Wkp.hasWeakLineDerivOn_lineDerivL v k u).mono hU).congr_ae
      (Wkp.value_restrictL_ae hU (k + 1) u).symm).congr_ae_deriv
      (Wkp.value_restrictL_ae hU k _).symm).symm

theorem wkpTranslateLIE_lineDerivL {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2)} (hUV : (U : Set _) = (· + h) ⁻¹' (V : Set _))
    (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (u : Wkp volume V 2 (k + 1)) :
    wkpTranslateLIE hUV k (Wkp.lineDerivL v k u) =
      Wkp.lineDerivL v k (wkpTranslateLIE hUV (k + 1) u) :=
  (Wkp.lineDerivL_eq_of_hasWeakLineDerivOn <|
    (((Wkp.hasWeakLineDerivOn_lineDerivL v k u).comp_add_right
      fun x hx ↦ by rwa [hUV] at hx).congr_ae (value_wkpTranslateLIE_ae hUV (k + 1) u).symm
        |>.congr_ae_deriv (value_wkpTranslateLIE_ae hUV k _).symm)).symm

theorem lineDerivL_ofTestFunctionₗ {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (φ : 𝓓(Omega, ℝ)) :
    Wkp.lineDerivL v k (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) φ) =
      Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k (TestFunction.lineDerivCLM ℝ v φ) := by
  refine Wkp.lineDerivL_eq_of_hasWeakLineDerivOn ?_
  rw [Wkp.value_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]
  have hdiff : HasWeakLineDerivOn volume Omega (φ : _ → ℝ)
      (fun p ↦ lineDeriv ℝ (φ : _ → ℝ) p v) v :=
    ((hasWeakFDerivOn_of_differentiableOn
      ((φ.contDiff.continuous_fderiv (by simp)).locallyIntegrable.locallyIntegrableOn _)
      (fun p _ ↦ φ.contDiff.differentiable (by simp) p)).hasWeakLineDerivOn v).congr_ae_deriv
      (Eventually.of_forall fun p ↦
        (φ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv.symm)
  exact (hdiff.congr_ae
    (EventuallyEq.symm (testFunctionLp_apply_ae (mu := volume) 2 φ))).congr_ae_deriv
    (by
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2
        (TestFunction.lineDerivCLM ℝ v φ)] with p hp
      simpa only [TestFunction.coe_lineDerivCLM φ (by simp) v] using hp.symm)

theorem lineDerivL_mem_wkp0Submodule {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (v : EuclideanSpace ℝ (Fin 2)) (k : ℕ) {u : Wkp volume Omega 2 (k + 1)}
    (hu : u ∈ wkp0Submodule volume Omega 2 (k + 1)) :
    Wkp.lineDerivL v k u ∈ wkp0Submodule volume Omega 2 k := by
  refine wkp0Submodule_subset_of_isClosed (k + 1)
    ((wkp0Submodule volume Omega 2 k).isClosed.preimage (Wkp.lineDerivL v k).continuous)
    (fun φ ↦ ?_) hu
  rw [mem_preimage, lineDerivL_ofTestFunctionₗ]
  exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule k _

/-- Continuous horizontal weak derivative `∂_x : W^{k+1,2}(Ω) →L[ℝ] W^{k,2}(Ω)`. -/
def partXL {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (k : ℕ) :
    Wkp volume Omega 2 (k + 1) →L[ℝ] Wkp volume Omega 2 k :=
  Wkp.lineDerivL eX k

/-- Continuous vertical weak derivative `∂_y : W^{k+1,2}(Ω) →L[ℝ] W^{k,2}(Ω)`. -/
def partYL {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (k : ℕ) :
    Wkp volume Omega 2 (k + 1) →L[ℝ] Wkp volume Omega 2 k :=
  Wkp.lineDerivL eY k

theorem partXL_def {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (k : ℕ) :
    partXL (Omega := Omega) k = Wkp.lineDerivL eX k := by rfl

theorem partYL_def {Omega : Opens (EuclideanSpace ℝ (Fin 2))} (k : ℕ) :
    partYL (Omega := Omega) k = Wkp.lineDerivL eY k := by rfl

/-- Continuous weak divergence `div v = ∂_x v₀ + ∂_y v₁` from `H¹(Ω; ℝ²)` to `L²(Ω)`. -/
def weakDivL {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    (Fin 2 → Wkp volume Omega 2 1) →L[ℝ] Wkp volume Omega 2 0 :=
  (partXL 0).comp (ContinuousLinearMap.proj (0 : Fin 2)) +
    (partYL 0).comp (ContinuousLinearMap.proj (1 : Fin 2))

theorem weakDivL_def {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (v : Fin 2 → Wkp volume Omega 2 1) :
    weakDivL v = partXL 0 (v 0) + partYL 0 (v 1) := by rfl

theorem restrictL_weakDivL {U Omega : Opens (EuclideanSpace ℝ (Fin 2))} (hU : U ≤ Omega)
    (v : Fin 2 → Wkp volume Omega 2 1) :
    Wkp.restrictL hU 0 (weakDivL v) = weakDivL (fun i ↦ Wkp.restrictL hU 1 (v i)) := by
  rw [weakDivL_def, weakDivL_def, map_add, partXL_def, partYL_def,
    restrictL_lineDerivL, restrictL_lineDerivL]; rfl

end CoordinatesAndDerivatives

section ZeroWallAndFlux

/-- Smooth multiplication on `W^{k,2}(S_{a,b})` by a smooth horizontal profile `ζ(p 0)`. -/
def horizCutoffSliceL {a b : ℝ} (k : ℕ) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ) :
    Wkp volume (channelSlice a b) 2 k →L[ℝ] Wkp volume (channelSlice a b) 2 k :=
  Wkp.contDiffOnSMulL uniqueDiffOn_univ (isBounded_channelSlice a b).isCompact_closure
    (subset_univ _) k (hζ.comp contDiff_coord0).contDiffOn

theorem value_horizCutoffSliceL_ae {a b : ℝ} (k : ℕ) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (u : Wkp volume (channelSlice a b) 2 k) :
    (Wkp.value k (horizCutoffSliceL k ζ hζ u) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b : Set _)] fun p ↦ ζ (p 0) * Wkp.value k u p :=
  Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ (isBounded_channelSlice a b).isCompact_closure
    (subset_univ _) k (hζ.comp contDiff_coord0).contDiffOn u

/-- Zero-trace predicate on the horizontal walls `y = ±1` on a finite slice `S_{a,b}`, expressed
via vanishing of `ζ(x) u(x, y)` in `W₀^{1,2}(S_{a,b})` for every compactly supported horizontal
cutoff `ζ ∈ C_c^∞(a, b)`. -/
def HasZeroWallTraceSlice (a b : ℝ) (u : Wkp volume (channelSlice a b) 2 1) : Prop :=
  ∀ (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ), HasCompactSupport ζ → tsupport ζ ⊆ Ioo a b →
    horizCutoffSliceL 1 ζ hζ u ∈ wkp0Submodule volume (channelSlice a b) 2 1

theorem hasZeroWallTraceSlice_def (a b : ℝ) (u : Wkp volume (channelSlice a b) 2 1) :
    HasZeroWallTraceSlice a b u ↔
      ∀ (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ), HasCompactSupport ζ → tsupport ζ ⊆ Ioo a b →
        horizCutoffSliceL 1 ζ hζ u ∈ wkp0Submodule volume (channelSlice a b) 2 1 := Iff.rfl

theorem isClosed_hasZeroWallTraceSlice (a b : ℝ) :
    IsClosed {u : Wkp volume (channelSlice a b) 2 1 | HasZeroWallTraceSlice a b u} := by
  have heq : {u : Wkp volume (channelSlice a b) 2 1 | HasZeroWallTraceSlice a b u} =
      ⋂ (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ) (_ : HasCompactSupport ζ) (_ : tsupport ζ ⊆ Ioo a b),
        (horizCutoffSliceL 1 ζ hζ) ⁻¹'
          (wkp0Submodule volume (channelSlice a b) 2 1 : Set _) := by
    ext u; simp only [mem_ofPred_eq, mem_iInter, mem_preimage, SetLike.mem_coe,
      HasZeroWallTraceSlice]
  rw [heq]
  exact isClosed_iInter fun ζ ↦ isClosed_iInter fun hζ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦
      (wkp0Submodule volume (channelSlice a b) 2 1).isClosed.preimage
        (horizCutoffSliceL 1 ζ hζ).continuous

theorem hasZeroWallTraceSlice_of_mem_wkp0Strip {u : Wkp volume channelStrip 2 1}
    (hu : u ∈ wkp0Submodule volume channelStrip 2 1) (a b : ℝ) :
    HasZeroWallTraceSlice a b (Wkp.restrictL (channelSlice_le_channelStrip a b) 1 u) := by
  refine wkp0Submodule_subset_of_isClosed 1
    ((isClosed_hasZeroWallTraceSlice a b).preimage
      (Wkp.restrictL (channelSlice_le_channelStrip a b) 1).continuous)
    (fun φ ζ hζ _ hsupp ↦ ?_) hu
  let ψ : 𝓓(channelSlice a b, ℝ) :=
    { toFun := fun p ↦ ζ (p 0) * (φ : _ → ℝ) p
      contDiff' := (hζ.comp contDiff_coord0).mul φ.contDiff
      hasCompactSupport' := φ.hasCompactSupport.mul_left
      tsupport_subset' := fun p hp ↦ by
        have hpζ := hsupp ((tsupport_comp_subset_preimage ζ contDiff_coord0.continuous)
          (tsupport_mul_subset_left hp))
        have hpφ := φ.tsupport_subset (tsupport_mul_subset_right hp)
        rw [SetLike.mem_coe, mem_channelStrip_iff] at hpφ
        rw [SetLike.mem_coe, mem_channelSlice_iff]
        exact ⟨hpζ.1, hpζ.2, hpφ.1, hpφ.2⟩ }
  let φ₁ : Wkp volume channelStrip 2 1 := Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ
  let ψ₁ : Wkp volume (channelSlice a b) 2 1 := Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ
  have heq : horizCutoffSliceL 1 ζ hζ
      (Wkp.restrictL (channelSlice_le_channelStrip a b) 1 φ₁) = ψ₁ := by
    apply Wkp.ext 1; apply Lp.ext
    filter_upwards [value_horizCutoffSliceL_ae 1 ζ hζ _,
      Wkp.value_restrictL_ae (channelSlice_le_channelStrip a b) 1 φ₁,
      ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a b)
        (Wkp.value_ofTestFunctionₗ (mu := volume) (p := 2) 1 φ ▸
          testFunctionLp_apply_ae (mu := volume) 2 φ),
      Wkp.value_ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ ▸
        testFunctionLp_apply_ae (mu := volume) 2 ψ] with p h1 h2 h3 h4
    exact h1.trans (by rw [h2, h3]; exact h4.symm)
  change horizCutoffSliceL 1 ζ hζ (Wkp.restrictL (channelSlice_le_channelStrip a b) 1 φ₁) ∈ _
  rw [heq]; exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule 1 ψ

private def sliceSetIntegralL (a b : ℝ) :
    Lp ℝ 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ] ℝ :=
  Set.setIntegralLp (𝕜 := ℝ) (p := 2) univ <| by
    rw [Measure.restrict_apply_univ]
    exact (isBounded_channelSlice a b).measure_lt_top (μ := (volume : Measure _))

private theorem sliceSetIntegralL_apply (a b : ℝ)
    (g : Lp ℝ 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))))) :
    sliceSetIntegralL a b g = ∫ p in (channelSlice a b : Set _), g p := by
  simp [sliceSetIntegralL, Set.setIntegralLp_apply]

private def fluxRamp (a x : ℝ) : ℝ := Real.smoothTransition (4 * (x - a + 1 / 4))

private theorem contDiff_fluxRamp (a : ℝ) : ContDiff ℝ ∞ (fluxRamp a) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).add contDiff_const))

private theorem fluxRamp_eq_zero {a x : ℝ} (hx : x ≤ a - 1 / 4) : fluxRamp a x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem fluxRamp_eq_one {a x : ℝ} (hx : a ≤ x) : fluxRamp a x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Continuous vertical cross-section flux functional `u ↦ ∫_{-1}^1 u(a, y) dy` on
`H¹(S_{a - 1/2, a + 1/2})`, realized via the horizontal smooth ramp on `S_{a - 1/2, a}`. -/
def crossSectionFluxSliceL (a : ℝ) :
    Wkp volume (channelSlice (a - 1 / 2) (a + 1 / 2)) 2 1 →L[ℝ] ℝ :=
  (sliceSetIntegralL (a - 1 / 2) a).comp <|
    (partXL 0).comp <|
      (Wkp.restrictL (channelSlice_mono (a₂ := a - 1 / 2) (b₂ := a + 1 / 2) le_rfl
        (by linarith : a ≤ a + 1 / 2)) 1).comp <|
        horizCutoffSliceL 1 (fluxRamp a) (contDiff_fluxRamp a)

/-- On any `C^∞` representative `f` of `u ∈ H¹(S_{a - 1/2, a + 1/2})`, the vertical cross-section
`y ↦ f(a, y)` is integrable on `(-1, 1)` and `crossSectionFluxSliceL a u` equals
`∫_{-1}^1 f(a, y) dy`. -/
theorem crossSectionFluxSliceL_eq_intervalIntegral (a : ℝ)
    (u : Wkp volume (channelSlice (a - 1 / 2) (a + 1 / 2)) 2 1)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (channelSlice (a - 1 / 2) (a + 1 / 2)))
    (hu : (Wkp.value 1 u : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice (a - 1 / 2) (a + 1 / 2) : Set _)] f) :
    IntegrableOn (fun y ↦ f (pt2D a y)) (Ioo (-1 : ℝ) 1) volume ∧
      crossSectionFluxSliceL a u = ∫ y in (-1 : ℝ)..1, f (pt2D a y) := by
  have hsub : channelSlice (a - 1 / 2) a ≤ channelSlice (a - 1 / 2) (a + 1 / 2) :=
    channelSlice_mono le_rfl (by linarith)
  set w := Wkp.restrictL hsub 1 (horizCutoffSliceL 1 (fluxRamp a) (contDiff_fluxRamp a) u)
  let Udom : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 < a + 1 / 2 ∧ -1 < p 1 ∧ p 1 < 1}
  have hUdom_eq : Udom = {p | p 0 < a + 1 / 2} ∩ (channelStrip : Set _) := by
    ext p; simp only [Udom, mem_inter_iff, mem_ofPred_eq, SetLike.mem_coe, mem_channelStrip_iff]
  have hg_open : IsOpen Udom :=
    hUdom_eq ▸ (isOpen_lt contDiff_coord0.continuous continuous_const).inter channelStrip.isOpen
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ if p 0 ≤ a - 3 / 8 then 0 else fluxRamp a (p 0) * f p
  have hg_eq : EqOn g (fun p ↦ fluxRamp a (p 0) * f p) Udom := fun p _ ↦ by
    dsimp only [g]; split_ifs with hle
    · exact (mul_eq_zero_of_left (fluxRamp_eq_zero (by linarith)) _).symm
    · rfl
  have hg_smooth : ContDiffOn ℝ ∞ g Udom := fun p hp ↦ by
    by_cases hlt : p 0 < a - 1 / 4
    · have hzero : g =ᶠ[𝓝 p] 0 := by
        filter_upwards [(isOpen_lt contDiff_coord0.continuous continuous_const).mem_nhds hlt]
          with q hq
        dsimp only [g]; split_ifs
        · rfl
        · exact mul_eq_zero_of_left (fluxRamp_eq_zero (le_of_lt hq)) _
      exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero).contDiffWithinAt
    · have hmem : p ∈ channelSlice (a - 1 / 2) (a + 1 / 2) := by
        rw [mem_channelSlice_iff]; exact ⟨by linarith, hp.1, hp.2.1, hp.2.2⟩
      have heq_nhds : g =ᶠ[𝓝 p] fun q ↦ fluxRamp a (q 0) * f q := by
        filter_upwards [hg_open.mem_nhds hp] with q hq using hg_eq hq
      exact ((((contDiff_fluxRamp a).comp contDiff_coord0).contDiffAt.mul
        (hf.contDiffAt ((channelSlice _ _).isOpen.mem_nhds hmem))).congr_of_eventuallyEq
        heq_nhds).contDiffWithinAt
  have hsub_dom : (channelSlice (a - 1 / 2) a : Set _) ⊆ Udom := fun p hp ↦ by
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
    exact ⟨by linarith [hp.2.1], hp.2.2.1, hp.2.2.2⟩
  have hw_ae : (Wkp.value 1 w : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice (a - 1 / 2) a : Set _)] g := by
    filter_upwards [Wkp.value_restrictL_ae hsub 1
        (horizCutoffSliceL 1 (fluxRamp a) (contDiff_fluxRamp a) u),
      ae_restrict_of_ae_restrict_of_subset hsub
        (value_horizCutoffSliceL_ae 1 (fluxRamp a) (contDiff_fluxRamp a) u),
      ae_restrict_of_ae_restrict_of_subset hsub hu,
      ae_restrict_mem (measurableSet_channelSlice (a - 1 / 2) a)] with p h1 h2 h3 hp
    rw [h1, h2, h3, hg_eq (hsub_dom hp)]
  have hdx_ae := Wkp.value_lineDerivL_ae_eq_of_contDiffOn 0 w eX
    ((hg_smooth.mono hsub_dom).of_le (by simp)) hw_ae
  rw [Wkp.value_zero, ← partXL_def] at hdx_ae
  obtain ⟨hint_iter, hiter_eq, -⟩ := setIntegral_channelSlice_eq_iterated (by linarith)
    ((integrableOn_slice_of_lp (partXL 0 w)).congr hdx_ae)
  have hftc (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
      ∫ x in (a - 1 / 2)..a, fderiv ℝ g (pt2D x y) eX = f (pt2D a y) := by
    have hpt_mem {x : ℝ} (hx : x ∈ Icc (a - 1 / 2) a) : pt2D x y ∈ Udom :=
      ⟨by simp; linarith [hx.2], by simp [hy.1], by simp [hy.2]⟩
    rw [integral_fderiv_eX_pt2D hg_open hg_smooth (by linarith) fun x hx ↦ hpt_mem hx]
    have ha_eq : g (pt2D a y) = f (pt2D a y) := by
      rw [hg_eq (hpt_mem ⟨by linarith, le_rfl⟩)]; dsimp only
      rw [pt2D_zero, fluxRamp_eq_one le_rfl, one_mul]
    have hb_eq : g (pt2D (a - 1 / 2) y) = 0 := by
      dsimp only [g]; split_ifs with hle
      · rfl
      · exfalso; simp at hle; linarith
    rw [ha_eq, hb_eq, sub_zero]
  refine ⟨hint_iter.congr_fun hftc measurableSet_Ioo, ?_⟩
  have hval : crossSectionFluxSliceL a u =
      ∫ p in (channelSlice (a - 1 / 2) a : Set _), fderiv ℝ g p eX := by
    simp only [crossSectionFluxSliceL, ContinuousLinearMap.comp_apply]
    rw [sliceSetIntegralL_apply]
    exact integral_congr_ae hdx_ae
  rw [hval, hiter_eq, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo hftc

theorem crossSectionFluxSliceL_translate_zero {s : ℝ}
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hUV : (channelSlice ((0 : ℝ) - 1 / 2) ((0 : ℝ) + 1 / 2) : Set _) =
      (· + horizShift s) ⁻¹' (U : Set _))
    (hsub : channelSlice (s - 1 / 2) (s + 1 / 2) ≤ U)
    (u : Wkp volume U 2 1) :
    crossSectionFluxSliceL 0 (wkpTranslateLIE hUV 1 u) =
      crossSectionFluxSliceL s (Wkp.restrictL hsub 1 u) := by
  refine clm_eq_of_contDiffOn
    ((crossSectionFluxSliceL 0).comp (wkpTranslateLIE hUV 1).toLinearIsometry.toContinuousLinearMap)
    ((crossSectionFluxSliceL s).comp (Wkp.restrictL hsub 1)) u fun w f hf hwf ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  have hf₁ : ContDiffOn ℝ ∞ (fun p ↦ f (p + horizShift s))
      (channelSlice ((0 : ℝ) - 1 / 2) ((0 : ℝ) + 1 / 2)) :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn
      fun p hp ↦ by rwa [hUV] at hp
  have hmp : MeasurePreserving (· + horizShift s)
      (volume.restrict (channelSlice ((0 : ℝ) - 1 / 2) ((0 : ℝ) + 1 / 2) : Set _))
      (volume.restrict (U : Set _)) :=
    hUV ▸ (measurePreserving_add_right volume (horizShift s)).restrict_preimage
      U.isOpen.measurableSet
  have hw₁ := (value_wkpTranslateLIE_ae hUV 1 w).trans (hmp.quasiMeasurePreserving.ae hwf)
  have hw₂ := (Wkp.value_restrictL_ae hsub 1 w).trans
    (ae_restrict_of_ae_restrict_of_subset hsub hwf)
  rw [(crossSectionFluxSliceL_eq_intervalIntegral 0 _ hf₁ hw₁).2,
    (crossSectionFluxSliceL_eq_intervalIntegral s _ (hf.mono hsub) hw₂).2]
  simp [pt2D_add_horizShift]

/-- Fundamental flux-divergence identity on slices: for `v ∈ H¹(S_{c,d}; ℝ²)` with `v₁` having
zero trace on `y = ±1` and `c + 1/2 ≤ a ≤ b` with `b + 1/2 ≤ d`, the horizontal flux increment
equals the integral of `div v` over `S_{a,b}`. -/
theorem crossSectionFluxSliceL_sub {c d a b : ℝ}
    (hca : c + 1 / 2 ≤ a) (hab : a ≤ b) (hbd : b + 1 / 2 ≤ d)
    (v : Fin 2 → Wkp volume (channelSlice c d) 2 1)
    (hv₁ : HasZeroWallTraceSlice c d (v 1)) :
    crossSectionFluxSliceL b (Wkp.restrictL (channelSlice_mono (by linarith) hbd) 1 (v 0)) -
      crossSectionFluxSliceL a
        (Wkp.restrictL (channelSlice_mono (by linarith) (by linarith)) 1 (v 0)) =
      ∫ p in (channelSlice a b : Set _), weakDivL v p := by
  have hsub_ab : channelSlice a b ≤ channelSlice c d :=
    channelSlice_mono (by linarith) (by linarith)
  have hint_y : ∫ p in (channelSlice a b : Set _), (partYL 0 (v 1)) p = 0 := by
    let ζ : ℝ → ℝ := fun x ↦
      Real.smoothTransition (4 * (x - (a - 1 / 4))) *
        Real.smoothTransition (4 * ((b + 1 / 4) - x))
    have hζ : ContDiff ℝ ∞ ζ := by unfold ζ; fun_prop
    have hζ_supp : Function.support ζ ⊆ Icc (a - 1 / 4) (b + 1 / 4) := fun x hx ↦
      ⟨by by_contra h
          exact hx (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by linarith)) _),
       by by_contra h
          exact hx (mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by linarith)))⟩
    have hw_mem := hv₁ ζ hζ
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hζ_supp)
      ((closure_minimal hζ_supp isClosed_Icc).trans fun x hx ↦
        ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hw_res : Wkp.restrictL hsub_ab 1 (horizCutoffSliceL 1 ζ hζ (v 1)) =
        Wkp.restrictL hsub_ab 1 (v 1) := by
      apply Wkp.ext 1; apply Lp.ext
      filter_upwards [Wkp.value_restrictL_ae hsub_ab 1 (horizCutoffSliceL 1 ζ hζ (v 1)),
        ae_restrict_of_ae_restrict_of_subset hsub_ab (value_horizCutoffSliceL_ae 1 ζ hζ (v 1)),
        Wkp.value_restrictL_ae hsub_ab 1 (v 1),
        ae_restrict_mem (measurableSet_channelSlice a b)] with p h1 h2 h3 hp
      rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
      have h1_ζ : ζ (p 0) = 1 := by
        dsimp only [ζ]
        rw [Real.smoothTransition.one_of_one_le (by linarith [hp.1]),
          Real.smoothTransition.one_of_one_le (by linarith [hp.2.1]), one_mul]
      rw [h1, h2, h1_ζ, one_mul, h3]
    let Ψ : Wkp volume (channelSlice c d) 2 1 →L[ℝ] ℝ :=
      (sliceSetIntegralL a b).comp ((partYL 0).comp (Wkp.restrictL hsub_ab 1))
    have hΨ_eq : ∫ p in (channelSlice a b : Set _), (partYL 0 (v 1)) p =
        Ψ (horizCutoffSliceL 1 ζ hζ (v 1)) := by
      dsimp only [Ψ, ContinuousLinearMap.comp_apply]
      rw [hw_res]
      simp_rw [partYL_def]
      rw [← restrictL_lineDerivL, sliceSetIntegralL_apply]
      have hae := Wkp.value_restrictL_ae hsub_ab 0 (Wkp.lineDerivL eY 0 (v 1))
      rw [Wkp.value_zero, Wkp.value_zero] at hae
      exact (integral_congr_ae hae).symm
    rw [hΨ_eq]
    refine wkp0Submodule_subset_of_isClosed 1
      (isClosed_eq Ψ.continuous continuous_const) (fun φ ↦ ?_) hw_mem
    rw [mem_ofPred_eq]
    dsimp only [Ψ, ContinuousLinearMap.comp_apply]
    rw [partYL_def, ← restrictL_lineDerivL, lineDerivL_ofTestFunctionₗ,
      sliceSetIntegralL_apply]
    let dφ : 𝓓(channelSlice c d, ℝ) := TestFunction.lineDerivCLM ℝ eY φ
    have hae0 := Wkp.value_restrictL_ae hsub_ab 0
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0 dφ)
    rw [Wkp.value_zero, Wkp.value_ofTestFunctionₗ] at hae0
    rw [integral_congr_ae (hae0.trans (ae_restrict_of_ae_restrict_of_subset hsub_ab
      (testFunctionLp_apply_ae (mu := volume) 2 dφ)))]
    have hint_φ : IntegrableOn (dφ : _ → ℝ) (channelSlice a b : Set _) volume :=
      (dφ.contDiff.continuous.integrable_of_hasCompactSupport dφ.hasCompactSupport).integrableOn
    rw [(setIntegral_channelSlice_eq_iterated hab hint_φ).2.2]
    have hzero_x (x : ℝ) : ∫ y in (-1 : ℝ)..1, (dφ : _ → ℝ) (pt2D x y) = 0 := by
      have hd : ∀ y ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt (fun t ↦ (φ : _ → ℝ) (pt2D x t)) ((dφ : _ → ℝ) (pt2D x y)) y := fun y _ ↦ by
        rw [show (dφ : _ → ℝ) (pt2D x y) = lineDeriv ℝ (φ : _ → ℝ) (pt2D x y) eY from
            congrFun (TestFunction.coe_lineDerivCLM φ (by simp) eY) (pt2D x y),
          (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
        exact hasDerivAt_pt2D_snd (φ.contDiff.differentiable (by simp) _)
      have hi : IntervalIntegrable (fun y ↦ (dφ : _ → ℝ) (pt2D x y)) volume (-1) 1 :=
        (dφ.contDiff.continuous.comp (contDiff_pt2D_snd x).continuous).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      have hbdry (y : ℝ) (hy : |y| = 1) : (φ : _ → ℝ) (pt2D x y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have h := φ.tsupport_subset hm; rw [SetLike.mem_coe, mem_channelSlice_iff] at h
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hy with rfl | rfl <;> simp at h
      rw [hbdry 1 (by norm_num), hbdry (-1) (by norm_num), sub_self]
    simp [hzero_x]
  have hdiv_eq : ∫ p in (channelSlice a b : Set _), weakDivL v p =
      ∫ p in (channelSlice a b : Set _), (partXL 0 (v 0)) p := by
    rw [weakDivL_def]
    have h1 := (integrableOn_slice_of_lp (partXL 0 (v 0))).mono_set hsub_ab
    have h2 := (integrableOn_slice_of_lp (partYL 0 (v 1))).mono_set hsub_ab
    have hae_add : ((partXL 0 (v 0) + partYL 0 (v 1) : Wkp volume (channelSlice c d) 2 0) : _ → ℝ)
        =ᵐ[volume.restrict (channelSlice a b : Set _)]
        fun p ↦ (partXL 0 (v 0)) p + (partYL 0 (v 1)) p := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ab
        (Lp.coeFn_add (partXL 0 (v 0)) (partYL 0 (v 1)))] with p hp using hp
    rw [integral_congr_ae hae_add, integral_add h1 h2, hint_y, add_zero]
  rw [hdiv_eq]
  have hsub_b : channelSlice (b - 1 / 2) (b + 1 / 2) ≤ channelSlice c d :=
    channelSlice_mono (by linarith) hbd
  have hsub_a : channelSlice (a - 1 / 2) (a + 1 / 2) ≤ channelSlice c d :=
    channelSlice_mono (by linarith) (by linarith)
  let L₁ : Wkp volume (channelSlice c d) 2 1 →L[ℝ] ℝ :=
    (crossSectionFluxSliceL b).comp (Wkp.restrictL hsub_b 1) -
      (crossSectionFluxSliceL a).comp (Wkp.restrictL hsub_a 1)
  let L₂ : Wkp volume (channelSlice c d) 2 1 →L[ℝ] ℝ :=
    (sliceSetIntegralL a b).comp ((Wkp.restrictL hsub_ab 0).comp (partXL 0))
  have hL₂ (u : Wkp volume (channelSlice c d) 2 1) :
      L₂ u = ∫ p in (channelSlice a b : Set _), (partXL 0 u) p := by
    dsimp only [L₂, ContinuousLinearMap.comp_apply]
    rw [sliceSetIntegralL_apply]
    have hae := Wkp.value_restrictL_ae hsub_ab 0 (partXL 0 u)
    rw [Wkp.value_zero, Wkp.value_zero] at hae
    exact integral_congr_ae hae
  rw [← hL₂ (v 0)]
  refine clm_eq_of_contDiffOn L₁ L₂ (v 0) fun u f hf huf ↦ ?_
  have hfb := crossSectionFluxSliceL_eq_intervalIntegral b
    (Wkp.restrictL hsub_b 1 u) (hf.mono hsub_b)
    ((Wkp.value_restrictL_ae hsub_b 1 u).trans (ae_restrict_of_ae_restrict_of_subset hsub_b huf))
  have hfa := crossSectionFluxSliceL_eq_intervalIntegral a
    (Wkp.restrictL hsub_a 1 u) (hf.mono hsub_a)
    ((Wkp.value_restrictL_ae hsub_a 1 u).trans (ae_restrict_of_ae_restrict_of_subset hsub_a huf))
  have hdx_ae0 := Wkp.value_lineDerivL_ae_eq_of_contDiffOn 0 u eX (hf.of_le (by simp)) huf
  rw [Wkp.value_zero, ← partXL_def] at hdx_ae0
  have hdx_ae := ae_restrict_of_ae_restrict_of_subset hsub_ab hdx_ae0
  obtain ⟨_, hiter, -⟩ := setIntegral_channelSlice_eq_iterated hab
    (((integrableOn_slice_of_lp (partXL 0 u)).mono_set hsub_ab).congr hdx_ae)
  dsimp only [L₁]
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply]
  rw [hL₂ u, hfb.2, hfa.2, integral_congr_ae hdx_ae, hiter, ← intervalIntegral.integral_sub
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hfb.1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hfa.1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ (Eq.symm ?_)
  exact integral_fderiv_eX_pt2D (channelSlice c d).isOpen hf hab fun x hx ↦ by
    rw [SetLike.mem_coe, mem_channelSlice_iff]
    exact ⟨by simp; linarith [hx.1], by simp; linarith [hx.2], hy.1, hy.2⟩

/-- Continuous vertical cross-section flux functional `u ↦ ∫_{-1}^1 u(a, y) dy` on `H¹(S)`. -/
def crossSectionFluxStripL (a : ℝ) : Wkp volume channelStrip 2 1 →L[ℝ] ℝ :=
  (crossSectionFluxSliceL a).comp
    (Wkp.restrictL (channelSlice_le_channelStrip (a - 1 / 2) (a + 1 / 2)) 1)

theorem crossSectionFluxStripL_def (a : ℝ) :
    crossSectionFluxStripL a = (crossSectionFluxSliceL a).comp
      (Wkp.restrictL (channelSlice_le_channelStrip (a - 1 / 2) (a + 1 / 2)) 1) := by rfl

/-- Continuous vertical cross-section flux functional `u ↦ ∫_{-1}^1 u(a, y) dy` on `𝕏¹(S)`. -/
def crossSectionFluxULL (a : ℝ) : UniformLocalSobolev 1 →L[ℝ] ℝ :=
  (crossSectionFluxSliceL a).comp (UniformLocalSobolev.sliceL 1 (a - 1 / 2) (a + 1 / 2))

theorem crossSectionFluxULL_def (a : ℝ) :
    crossSectionFluxULL a = (crossSectionFluxSliceL a).comp
      (UniformLocalSobolev.sliceL 1 (a - 1 / 2) (a + 1 / 2)) := by rfl

end ZeroWallAndFlux

section VelocitySpaces

private def closedComap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (M : ClosedSubmodule ℝ F) :
    ClosedSubmodule ℝ E :=
  ⟨M.toSubmodule.comap L.toLinearMap, M.isClosed.preimage L.continuous⟩

private def closedKer {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) : ClosedSubmodule ℝ E :=
  ⟨LinearMap.ker L.toLinearMap, isClosed_singleton.preimage L.continuous⟩

private theorem mem_closedComap_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} {M : ClosedSubmodule ℝ F} {x : E} :
    x ∈ closedComap L M ↔ L x ∈ M := Iff.rfl

private theorem mem_closedKer_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} {x : E} :
    x ∈ closedKer L ↔ L x = 0 := Iff.rfl

private def zeroWallTraceSubmodule (a b : ℝ) :
    ClosedSubmodule ℝ (Wkp volume (channelSlice a b) 2 1) :=
  ⨅ (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ) (_ : HasCompactSupport ζ) (_ : tsupport ζ ⊆ Ioo a b),
    closedComap (horizCutoffSliceL 1 ζ hζ) (wkp0Submodule volume (channelSlice a b) 2 1)

private theorem mem_zeroWallTraceSubmodule_iff {a b : ℝ}
    {u : Wkp volume (channelSlice a b) 2 1} :
    u ∈ zeroWallTraceSubmodule a b ↔ HasZeroWallTraceSlice a b u := by
  simp only [zeroWallTraceSubmodule, ClosedSubmodule.mem_iInf, mem_closedComap_iff,
    HasZeroWallTraceSlice]

/-- Closed subspace of global `H₀¹(S; ℝ²)` solenoidal velocity fields (`div v = 0` on `S`). -/
def stripH1SolenoidalSubmodule : ClosedSubmodule ℝ (Fin 2 → Wkp volume channelStrip 2 1) :=
  (⨅ i : Fin 2,
    closedComap (ContinuousLinearMap.proj i) (wkp0Submodule volume channelStrip 2 1)) ⊓
  closedKer weakDivL

/-- Global `H₀¹(S; ℝ²)` solenoidal velocity space on `S = ℝ × (-1, 1)`. -/
abbrev StripH1Solenoidal : Type := stripH1SolenoidalSubmodule.toSubmodule

theorem mem_stripH1Solenoidal_iff {v : Fin 2 → Wkp volume channelStrip 2 1} :
    v ∈ stripH1SolenoidalSubmodule ↔
      (∀ i : Fin 2, v i ∈ wkp0Submodule volume channelStrip 2 1) ∧ weakDivL v = 0 := by
  simp only [stripH1SolenoidalSubmodule, ClosedSubmodule.mem_inf, ClosedSubmodule.mem_iInf,
    mem_closedComap_iff, mem_closedKer_iff, ContinuousLinearMap.proj_apply]

/-- Closed subspace of global `H²(S; ℝ²) ∩ H₀¹(S; ℝ²)` solenoidal velocity fields. -/
def stripH2SolenoidalSubmodule : ClosedSubmodule ℝ (Fin 2 → Wkp volume channelStrip 2 2) where
  carrier := {v | (∀ i : Fin 2, Wkp.lowerOrder 1 (v i) ∈ wkp0Submodule volume channelStrip 2 1) ∧
    weakDivL (fun i ↦ Wkp.lowerOrder 1 (v i)) = 0}
  zero_mem' := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [Pi.zero_apply, ← Wkp.lowerOrderL_apply 1, map_zero, zero_mem]
    · simp only [Pi.zero_apply, ← Wkp.lowerOrderL_apply 1, map_zero]
      exact map_zero weakDivL
  add_mem' {u v} hu hv := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · have ha := add_mem (hu.1 i) (hv.1 i)
      simp only [← Wkp.lowerOrderL_apply 1] at ha ⊢
      simpa only [Pi.add_apply, map_add] using ha
    · have hfn : (fun i : Fin 2 ↦ Wkp.lowerOrder 1 ((u + v) i)) =
          (fun i ↦ Wkp.lowerOrder 1 (u i)) + (fun i ↦ Wkp.lowerOrder 1 (v i)) := by
        ext i; simp only [Pi.add_apply, ← Wkp.lowerOrderL_apply 1, map_add]
      rw [hfn, map_add, hu.2, hv.2, add_zero]
  smul_mem' c {v} hv := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hs : c • Wkp.lowerOrder 1 (v i) ∈ wkp0Submodule volume channelStrip 2 1 :=
        Submodule.smul_mem _ c (hv.1 i)
      simp only [← Wkp.lowerOrderL_apply 1] at hs ⊢
      simpa only [Pi.smul_apply, map_smul] using hs
    · have hfn : (fun i : Fin 2 ↦ Wkp.lowerOrder 1 ((c • v) i)) =
          c • (fun i ↦ Wkp.lowerOrder 1 (v i)) := by
        ext i; simp only [Pi.smul_apply, ← Wkp.lowerOrderL_apply 1, map_smul]
      rw [hfn, map_smul, hv.2, smul_zero]
  isClosed' := by
    have h1 : IsClosed {v : Fin 2 → Wkp volume channelStrip 2 2 |
        ∀ i : Fin 2, Wkp.lowerOrder 1 (v i) ∈ wkp0Submodule volume channelStrip 2 1} := by
      have hset : {v : Fin 2 → Wkp volume channelStrip 2 2 |
          ∀ i : Fin 2, Wkp.lowerOrder 1 (v i) ∈ wkp0Submodule volume channelStrip 2 1} =
          ⋂ i : Fin 2, (fun v : Fin 2 → Wkp volume channelStrip 2 2 ↦
            (Wkp.lowerOrderL 1) (v i)) ⁻¹' (wkp0Submodule volume channelStrip 2 1 : Set _) := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
        exact forall_congr' fun i ↦ by rw [Wkp.lowerOrderL_apply]
      rw [hset]
      exact isClosed_iInter fun i ↦ (wkp0Submodule volume channelStrip 2 1).isClosed.preimage
        ((Wkp.lowerOrderL 1).continuous.comp (continuous_apply i))
    have hpi : Continuous (fun v : Fin 2 → Wkp volume channelStrip 2 2 ↦
        fun i ↦ Wkp.lowerOrder 1 (v i)) := by
      have hfn : (fun v : Fin 2 → Wkp volume channelStrip 2 2 ↦ fun i ↦ Wkp.lowerOrder 1 (v i)) =
          fun v i ↦ (Wkp.lowerOrderL 1) (v i) := by
        ext v i; exact (Wkp.lowerOrderL_apply 1 (v i)).symm
      rw [hfn]
      exact continuous_pi fun i ↦ (Wkp.lowerOrderL 1).continuous.comp (continuous_apply i)
    have h2 : IsClosed {v : Fin 2 → Wkp volume channelStrip 2 2 |
        weakDivL (fun i ↦ Wkp.lowerOrder 1 (v i)) = 0} :=
      isClosed_singleton.preimage (weakDivL.continuous.comp hpi)
    exact h1.inter h2

/-- Global `H²(S; ℝ²) ∩ H₀¹(S; ℝ²)` solenoidal velocity space on `S = ℝ × (-1, 1)`. -/
abbrev StripH2Solenoidal : Type := stripH2SolenoidalSubmodule.toSubmodule

theorem mem_stripH2Solenoidal_iff {v : Fin 2 → Wkp volume channelStrip 2 2} :
    v ∈ stripH2SolenoidalSubmodule ↔
      (∀ i : Fin 2, Wkp.lowerOrder 1 (v i) ∈ wkp0Submodule volume channelStrip 2 1) ∧
        weakDivL (fun i ↦ Wkp.lowerOrder 1 (v i)) = 0 := Iff.rfl

/-- Automatic zero cross-sectional flux in `H₀¹(S)`: any `v ∈ H₀¹(S; ℝ²)` with `div v = 0` has
constant cross-sectional flux `c` across `a ∈ ℝ`, and square-integrability across integer slices
forces `c = 0`. -/
theorem crossSectionFluxStripL_eq_zero_of_solenoidal (v : StripH1Solenoidal) (a : ℝ) :
    crossSectionFluxStripL a (v.val 0) = 0 := by
  obtain ⟨hv₀, hdiv⟩ := mem_stripH1Solenoidal_iff.1 v.property
  have hconst (x y : ℝ) :
      crossSectionFluxStripL x (v.val 0) = crossSectionFluxStripL y (v.val 0) := by
    wlog hxy : x ≤ y generalizing x y
    · exact (this y x (le_of_not_ge hxy)).symm
    set c := x - 1; set d := y + 1
    let vSlice : Fin 2 → Wkp volume (channelSlice c d) 2 1 :=
      fun i ↦ Wkp.restrictL (channelSlice_le_channelStrip c d) 1 (v.val i)
    have hsub_eq := crossSectionFluxSliceL_sub (c := c) (d := d) (a := x) (b := y)
      (by linarith) hxy (by linarith) vSlice (hasZeroWallTraceSlice_of_mem_wkp0Strip (hv₀ 1) c d)
    have hdiv0 : weakDivL vSlice = 0 := by rw [← restrictL_weakDivL, hdiv, map_zero]
    rw [Wkp.restrictL_restrictL, Wkp.restrictL_restrictL, hdiv0] at hsub_eq
    have hz : ∫ p in (channelSlice x y : Set _),
        (0 : Wkp volume (channelSlice c d) 2 0) p = 0 := by
      rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (channelSlice_mono (a₂ := c) (b₂ := d) (by linarith) (by linarith))
        (Lp.coeFn_zero ℝ 2 _))]; simp
    rw [hz] at hsub_eq
    exact (sub_eq_zero.1 hsub_eq).symm
  have hle_slice (n : ℤ) :
      (crossSectionFluxStripL a (v.val 0)) ^ 2 ≤ ‖crossSectionFluxSliceL 0‖ ^ 2 *
        ‖Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 1 (v.val 0)‖ ^ 2 := by
    set s : ℝ := (n : ℝ) + 1 / 2
    have hpre : (channelSlice ((0 : ℝ) - 1 / 2) ((0 : ℝ) + 1 / 2) : Set _) =
        (· + horizShift s) ⁻¹' (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set _) := by
      dsimp only [s]
      convert preimage_add_horizShift_channelSlice ((n : ℝ) + 1 / 2) (-(1 / 2)) (1 / 2) using 2 <;>
        ring_nf
    have hsub_eq : channelSlice (s - 1 / 2) (s + 1 / 2) ≤ channelSlice (n : ℝ) ((n : ℝ) + 1) :=
      channelSlice_mono (by dsimp [s]; linarith) (by dsimp [s]; linarith)
    have htr := crossSectionFluxSliceL_translate_zero hpre hsub_eq
      (Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 1 (v.val 0))
    rw [Wkp.restrictL_restrictL] at htr
    have hval : crossSectionFluxStripL a (v.val 0) = crossSectionFluxSliceL 0
        (wkpTranslateLIE hpre 1
          (Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 1 (v.val 0))) := by
      rw [hconst a s, crossSectionFluxStripL_def, ContinuousLinearMap.comp_apply, htr]
    have habs : |crossSectionFluxStripL a (v.val 0)| ≤ ‖crossSectionFluxSliceL 0‖ *
        ‖Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 1 (v.val 0)‖ := by
      rw [hval, ← Real.norm_eq_abs]
      exact ((crossSectionFluxSliceL 0).le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    rw [← sq_abs (crossSectionFluxStripL a (v.val 0)), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  set c := crossSectionFluxStripL a (v.val 0)
  have hsum_const : Summable (fun _ : ℤ ↦ c ^ 2) :=
    ((tsum_norm_sq_intSlice 1 (v.val 0)).1.mul_left _).of_nonneg_of_le
      (fun _ ↦ sq_nonneg c) hle_slice
  exact sq_eq_zero_iff.1
    (tendsto_nhds_unique (tendsto_const_nhds (x := c ^ 2)) hsum_const.tendsto_cofinite_zero)

private def ulSliceLowerOrderCoord (a b : ℝ) (i : Fin 2) :
    UniformLocalSobolevVec 2 →L[ℝ] Wkp volume (channelSlice a b) 2 1 :=
  (Wkp.lowerOrderL 1).comp ((UniformLocalSobolev.sliceL 2 a b).comp (ContinuousLinearMap.proj i))

private def ulSliceLowerOrderPi (a b : ℝ) :
    UniformLocalSobolevVec 2 →L[ℝ] (Fin 2 → Wkp volume (channelSlice a b) 2 1) :=
  ContinuousLinearMap.pi (ulSliceLowerOrderCoord a b)

private def ulFluxZeroMap : UniformLocalSobolevVec 2 →L[ℝ] ℝ :=
  (crossSectionFluxULL 0).comp
    ((UniformLocalSobolev.lowerOrderL 1).comp (ContinuousLinearMap.proj (0 : Fin 2)))

/-- Closed subspace of uniformly local `𝕏²(S; ℝ²)` solenoidal zero-wall zero-flux velocity
fields. -/
def uniformLocalH2SolenoidalSubmodule : ClosedSubmodule ℝ (UniformLocalSobolevVec 2) :=
  (⨅ (a : ℝ) (b : ℝ) (i : Fin 2),
    closedComap (ulSliceLowerOrderCoord a b i) (zeroWallTraceSubmodule a b)) ⊓
  ((⨅ (a : ℝ) (b : ℝ), closedKer (weakDivL.comp (ulSliceLowerOrderPi a b))) ⊓
   closedKer ulFluxZeroMap)

/-- Uniformly local `𝕏²(S; ℝ²)` solenoidal zero-wall zero-flux velocity space on `S`. -/
abbrev UniformLocalH2Solenoidal : Type := uniformLocalH2SolenoidalSubmodule.toSubmodule

theorem mem_uniformLocalH2Solenoidal_iff {v : UniformLocalSobolevVec 2} :
    v ∈ uniformLocalH2SolenoidalSubmodule ↔
      (∀ (a b : ℝ) (i : Fin 2),
        HasZeroWallTraceSlice a b (Wkp.lowerOrder 1 ((v i).slice a b))) ∧
      (∀ a b : ℝ, weakDivL (fun i ↦ Wkp.lowerOrder 1 ((v i).slice a b)) = 0) ∧
      crossSectionFluxULL 0 (UniformLocalSobolev.lowerOrderL 1 (v 0)) = 0 := by
  simp only [uniformLocalH2SolenoidalSubmodule, ClosedSubmodule.mem_inf, ClosedSubmodule.mem_iInf,
    mem_closedComap_iff, mem_closedKer_iff]
  have h1 (a b : ℝ) (i : Fin 2) :
      ulSliceLowerOrderCoord a b i v = Wkp.lowerOrder 1 ((v i).slice a b) := by
    simp only [ulSliceLowerOrderCoord, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    rw [UniformLocalSobolev.sliceL_apply, Wkp.lowerOrderL_apply]
  have h2 (a b : ℝ) :
      ulSliceLowerOrderPi a b v = fun i ↦ Wkp.lowerOrder 1 ((v i).slice a b) := by
    ext i
    exact h1 a b i
  have h3 : ulFluxZeroMap v = crossSectionFluxULL 0 (UniformLocalSobolev.lowerOrderL 1 (v 0)) := rfl
  simp only [h1, ContinuousLinearMap.comp_apply, h2, h3]
  exact and_congr (forall₃_congr fun a b i ↦ mem_zeroWallTraceSubmodule_iff) Iff.rfl

/-- Invariant zero cross-sectional flux for `v ∈ UniformLocalH2Solenoidal`: vanishing flux at
`x = 0` combined with zero wall trace and `div v = 0` implies vanishing flux at every `a ∈ ℝ`. -/
theorem crossSectionFluxULL_eq_zero (v : UniformLocalH2Solenoidal) (a : ℝ) :
    crossSectionFluxULL a (UniformLocalSobolev.lowerOrderL 1 (v.val 0)) = 0 := by
  obtain ⟨hwall, hdiv, hflux0⟩ := mem_uniformLocalH2Solenoidal_iff.1 v.property
  have hdiff (x y : ℝ) (hxy : x ≤ y) :
      crossSectionFluxULL y (UniformLocalSobolev.lowerOrderL 1 (v.val 0)) -
        crossSectionFluxULL x (UniformLocalSobolev.lowerOrderL 1 (v.val 0)) = 0 := by
    set c := x - 1; set d := y + 1
    let vSlice : Fin 2 → Wkp volume (channelSlice c d) 2 1 :=
      fun i ↦ Wkp.lowerOrder 1 ((v.val i).slice c d)
    have hsub_eq := crossSectionFluxSliceL_sub (c := c) (d := d) (a := x) (b := y)
      (by linarith) hxy (by linarith) vSlice (hwall c d 1)
    have hrestr (r : ℝ) (hcr : c ≤ r - 1 / 2) (hrd : r + 1 / 2 ≤ d) :
        Wkp.restrictL (channelSlice_mono hcr hrd) 1 (vSlice 0) =
          (UniformLocalSobolev.lowerOrderL 1 (v.val 0)).slice (r - 1 / 2) (r + 1 / 2) := by
      rw [UniformLocalSobolev.slice_lowerOrderL]
      change Wkp.restrictL (channelSlice_mono hcr hrd) 1
        (Wkp.lowerOrder 1 ((v.val 0).slice c d)) = _
      rw [← Wkp.lowerOrder_restrictL, UniformLocalSobolev.restrictL_slice _ hcr hrd]
    rw [hrestr y (by linarith) (by linarith), hrestr x (by linarith) (by linarith),
      hdiv c d] at hsub_eq
    have hz : ∫ p in (channelSlice x y : Set _),
        (0 : Wkp volume (channelSlice c d) 2 0) p = 0 := by
      rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (channelSlice_mono (a₂ := c) (b₂ := d) (by linarith) (by linarith))
        (Lp.coeFn_zero ℝ 2 _))]; simp
    rw [hz] at hsub_eq
    rw [crossSectionFluxULL_def, crossSectionFluxULL_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, UniformLocalSobolev.sliceL_apply,
      UniformLocalSobolev.sliceL_apply]
    exact hsub_eq
  rcases le_total 0 a with h0a | ha0
  · have h := hdiff 0 a h0a; rwa [hflux0, sub_zero] at h
  · have h := hdiff a 0 ha0; rwa [hflux0, zero_sub, neg_eq_zero] at h

/-- Continuous contractive embedding `StripH2Solenoidal →L[ℝ] UniformLocalH2Solenoidal`. -/
def stripH2SolenoidalToUL : StripH2Solenoidal →L[ℝ] UniformLocalH2Solenoidal :=
  ((ContinuousLinearMap.pi fun i : Fin 2 ↦
      (UniformLocalSobolev.ofWkpL 2).comp (ContinuousLinearMap.proj i)).comp
    stripH2SolenoidalSubmodule.toSubmodule.subtypeL).codRestrict
    uniformLocalH2SolenoidalSubmodule.toSubmodule fun v ↦ by
      obtain ⟨hv₀, hdiv⟩ := mem_stripH2Solenoidal_iff.1 v.property
      refine mem_uniformLocalH2Solenoidal_iff.2 ⟨fun a b i ↦ ?_, fun a b ↦ ?_, ?_⟩
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply]
        rw [UniformLocalSobolev.slice_ofWkpL, Wkp.lowerOrder_restrictL]
        exact hasZeroWallTraceSlice_of_mem_wkp0Strip (hv₀ i) a b
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply]
        have hfn : (fun i : Fin 2 ↦ Wkp.lowerOrder 1
            ((UniformLocalSobolev.ofWkpL 2 (v.val i)).slice a b)) =
            fun i ↦ Wkp.restrictL (channelSlice_le_channelStrip a b) 1
              (Wkp.lowerOrder 1 (v.val i)) := by
          ext i; rw [UniformLocalSobolev.slice_ofWkpL, Wkp.lowerOrder_restrictL]
        rw [hfn, ← restrictL_weakDivL, hdiv, map_zero]
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply]
        have heq : UniformLocalSobolev.lowerOrderL 1 (UniformLocalSobolev.ofWkpL 2 (v.val 0)) =
            UniformLocalSobolev.ofWkpL 1 (Wkp.lowerOrder 1 (v.val 0)) := by
          refine sub_eq_zero.1 (norm_le_zero_iff.1
            (UniformLocalSobolev.norm_le_of_forall_unitSlice fun a ↦ ?_))
          rw [UniformLocalSobolev.slice_sub, UniformLocalSobolev.slice_lowerOrderL,
            UniformLocalSobolev.slice_ofWkpL, UniformLocalSobolev.slice_ofWkpL,
            Wkp.lowerOrder_restrictL, sub_self, norm_zero]
        rw [heq, crossSectionFluxULL_def, ContinuousLinearMap.comp_apply,
          UniformLocalSobolev.sliceL_apply, UniformLocalSobolev.slice_ofWkpL]
        exact crossSectionFluxStripL_eq_zero_of_solenoidal
          ⟨fun i ↦ Wkp.lowerOrder 1 (v.val i), mem_stripH1Solenoidal_iff.2 ⟨hv₀, hdiv⟩⟩ 0

@[simp] theorem coe_stripH2SolenoidalToUL (v : StripH2Solenoidal) (i : Fin 2) :
    (stripH2SolenoidalToUL v).val i = UniformLocalSobolev.ofWkpL 2 (v.val i) := by rfl

end VelocitySpaces

end TauCeti.PDE.ChannelStokes
