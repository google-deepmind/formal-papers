module

public import PaperLib.Analysis.MagneticSchrodinger.ComplexSobolev
public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Quasi-Periodic Grating Cell Sobolev Spaces, Poincaré Inequality, and Compact Embedding

Function-space foundations for two-dimensional quasi-periodic Helmholtz boundary value problems
on a truncated periodic grating cell `Ω_h = {(x, y) ∈ ℝ² : 0 < x < Λ, f(x) < y < h}`:

1. **Truncated grating cell and quasi-periodic Sobolev space** (`PeriodicGrating.gratingCell`,
   `PeriodicGrating.QuasiPeriodicGratingH1`, `PeriodicGrating.ofContDiffQuasiPeriodicCell`,
   `PeriodicGrating.ofContDiffGratingCell`): bounded open cell `Ω_h`, smooth `α`-quasi-periodic
   core functions vanishing near `{y ≤ f(x)}`, closed Hilbert Sobolev space
   `QuasiPeriodicGratingH1` with core density induction and bounded-operator extension APIs, and
   `C¹` restrictions on `{y ≤ h} ⊆ U`.
2. **Strip Poincaré inequality and compact `L²` inclusion**
   (`PeriodicGrating.exists_quasiPeriodicGratingH1_poincare`,
   `PeriodicGrating.isCompactOperator_gratingValL`): norm control by the weak gradient and
   compactness of `gratingValL` via boundary-flattening diffeomorphisms onto `(0, Λ) × (0, 1)`.

Foundational results proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `PeriodicGrating.gratingCell`, `PeriodicGrating.gratingCellOpens`,
  `PeriodicGrating.IsGratingSmoothCore`, `PeriodicGrating.weakPlanarGrad`: truncated grating
  cell domain, quasi-periodic smooth core predicate, and pointwise complex weak gradient.
- `PeriodicGrating.ofContDiffQuasiPeriodicCell`, `PeriodicGrating.ofContDiffGratingCell`,
  `PeriodicGrating.gratingSmoothSubmodule`, `PeriodicGrating.quasiPeriodicGratingH1Submodule`,
  `PeriodicGrating.QuasiPeriodicGratingH1`, `PeriodicGrating.gratingValL`,
  `PeriodicGrating.ofSmoothCoreGrating`: `C¹` Sobolev restriction maps, closed quasi-periodic
  Sobolev space `H^1_{qp}(Ω_h)`, `L²` inclusion, core induction, and linear extension API.
- `PeriodicGrating.setIntegral_gratingCell_eq_iterated`,
  `PeriodicGrating.integrableOn_iterated_gratingCell`: iterated Fubini decomposition on
  `gratingCell`.
- `PeriodicGrating.exists_quasiPeriodicGratingH1_poincare`,
  `PeriodicGrating.isCompactOperator_gratingValL`: strip Poincaré inequality and
  Rellich--Kondrachov compactness of `gratingValL`.

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open Bornology Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Truncated Grating Cell and Quasi-Periodic Sobolev Space -/

/-- Truncated periodic grating cell `Ω_h = {(x, y) ∈ ℝ² : 0 < x < Λ, f(x) < y < h}`. -/
def gratingCell (f : ℝ → ℝ) (Λ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1 ∧ p 1 < h}

/-- Unapplied definitional equality for `gratingCell`. -/
theorem gratingCell_def (f : ℝ → ℝ) (Λ h : ℝ) :
    gratingCell f Λ h = {p | 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1 ∧ p 1 < h} := by rfl

@[simp, grind =]
theorem mem_gratingCell_iff {f : ℝ → ℝ} {Λ h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gratingCell f Λ h ↔ 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1 ∧ p 1 < h := by rfl

private lemma continuous_coord (j : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p j) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j

/-- The truncated grating cell `gratingCell f Λ h` is open whenever `f` is continuous. -/
theorem isOpen_gratingCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    IsOpen (gratingCell f Λ h) := by
  have h0 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < Λ} :=
    (isOpen_lt continuous_const (continuous_coord 0)).inter
      (isOpen_lt (continuous_coord 0) continuous_const)
  have h1 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | f (p 0) < p 1 ∧ p 1 < h} :=
    (isOpen_lt (hf.comp (continuous_coord 0)) (continuous_coord 1)).inter
      (isOpen_lt (continuous_coord 1) continuous_const)
  convert h0.inter h1 using 1
  ext p; simp [gratingCell, and_assoc]

/-- Bundled `Opens` carrier for the truncated grating cell `gratingCell f Λ h`. -/
def gratingCellOpens {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨gratingCell f Λ h, isOpen_gratingCell hf Λ h⟩

/-- Unapplied definitional equality for `gratingCellOpens`. -/
theorem gratingCellOpens_def {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    gratingCellOpens hf Λ h = ⟨gratingCell f Λ h, isOpen_gratingCell hf Λ h⟩ := by rfl

@[simp, grind =]
theorem coe_gratingCellOpens {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    (gratingCellOpens hf Λ h : Set (EuclideanSpace ℝ (Fin 2))) = gratingCell f Λ h := by rfl

@[simp, grind =]
theorem mem_gratingCellOpens_iff {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gratingCellOpens hf Λ h ↔ p ∈ gratingCell f Λ h := by rfl

/-- The truncated grating cell `gratingCell f Λ h` is bounded whenever `f` is continuous. -/
theorem isBounded_gratingCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    IsBounded (gratingCell f Λ h) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Λ) hf.continuousOn
  set B : ℝ := |Λ| + |h| + max M 0 + 1
  have hB : 0 ≤ B := by positivity
  refine isBounded_iff_forall_norm_le.mpr ⟨B, fun p hp ↦ ?_⟩
  have hfp : |f (p 0)| ≤ M := by
    simpa [Real.norm_eq_abs] using hM (p 0) ⟨hp.1.le, hp.2.1.le⟩
  have hp0_abs : |p 0| ≤ |Λ| :=
    abs_le.mpr ⟨by linarith [hp.1, abs_nonneg Λ], hp.2.1.le.trans (le_abs_self Λ)⟩
  have hp1_abs : |p 1| ≤ max M 0 + |h| := abs_le.mpr
    ⟨by linarith [neg_le_of_abs_le hfp, hp.2.2.1, le_max_left M 0, abs_nonneg h],
      by linarith [hp.2.2.2, le_abs_self h, le_max_right M 0]⟩
  rw [← Elasticity.planarRealVecMk_eta p]
  refine (sq_le_sq₀ (norm_nonneg _) hB).mp ?_
  rw [Elasticity.norm_sq_planarRealVecMk, ← sq_abs (p 0), ← sq_abs (p 1)]
  nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg Λ, abs_nonneg h,
    le_max_right M 0]

/-- Smooth `α`-quasi-periodic core functions on `ℝ²` vanishing in a uniform collar of the bottom
grating boundary `{y ≤ f(x)}` and unrestricted at `y = h`. -/
def IsGratingSmoothCore (f : ℝ → ℝ) (Λ α : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧
    (∀ p : EuclideanSpace ℝ (Fin 2),
      φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p) ∧
    (∃ δ > 0, ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ f (p 0) + δ → φ p = 0)

@[simp, grind =]
theorem isGratingSmoothCore_iff {f : ℝ → ℝ} {Λ α : ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℂ} :
    IsGratingSmoothCore f Λ α φ ↔
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
        (∀ p : EuclideanSpace ℝ (Fin 2),
          φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
            Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p) ∧
        (∃ δ > 0, ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ f (p 0) + δ → φ p = 0) := by rfl

/-- The closure of `gratingCell f Λ h` lies in any set containing `{p | p 1 ≤ h}`. -/
theorem closure_gratingCell_subset {f : ℝ → ℝ} (Λ h : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hhU : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h → p ∈ U) :
    closure (gratingCell f Λ h) ⊆ U :=
  (closure_minimal (fun _ (hp : _ ∈ gratingCell f Λ h) ↦ hp.2.2.2.le)
    (isClosed_le (continuous_coord 1) (continuous_const (y := h)))).trans hhU

private lemma exists_w1p_of_contDiffOn_gratingCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hhU : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h → p ∈ U)
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : ContDiffOn ℝ 1 w U) :
    ∃ W : TauCeti.W1p volume (gratingCellOpens hf Λ h) 2,
      TauCeti.W1p.value W =ᵐ[volume.restrict (gratingCellOpens hf Λ h)] w ∧
      TauCeti.W1p.gradient W =ᵐ[volume.restrict (gratingCellOpens hf Λ h)] ∇ w :=
  TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := gratingCellOpens hf Λ h) (p := 2)
    hU hw (isBounded_gratingCell hf Λ h).isCompact_closure subset_closure
    (closure_gratingCell_subset Λ h hhU)

/-- Pointwise complex weak gradient `∇u(p) ∈ ℂ²` of `u : ComplexW12 volume Ω`. -/
def weakPlanarGrad {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : MagneticSchrodinger.ComplexW12 volume Ω) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  Elasticity.planarVecMk
    ((MagneticSchrodinger.ComplexW12.reGrad u p 0 : ℂ) +
      Complex.I * (MagneticSchrodinger.ComplexW12.imGrad u p 0 : ℂ))
    ((MagneticSchrodinger.ComplexW12.reGrad u p 1 : ℂ) +
      Complex.I * (MagneticSchrodinger.ComplexW12.imGrad u p 1 : ℂ))

/-- Unapplied definitional equality for `weakPlanarGrad`. -/
theorem weakPlanarGrad_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : MagneticSchrodinger.ComplexW12 volume Ω) (p : EuclideanSpace ℝ (Fin 2)) :
    weakPlanarGrad u p =
      Elasticity.planarVecMk
        ((MagneticSchrodinger.ComplexW12.reGrad u p 0 : ℂ) +
          Complex.I * (MagneticSchrodinger.ComplexW12.imGrad u p 0 : ℂ))
        ((MagneticSchrodinger.ComplexW12.reGrad u p 1 : ℂ) +
          Complex.I * (MagneticSchrodinger.ComplexW12.imGrad u p 1 : ℂ)) := by rfl

private lemma grad_re_im_eq_planarPartial {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p : EuclideanSpace ℝ (Fin 2)} (hd : DifferentiableAt ℝ φ p) (j : Fin 2) :
    ((∇ (fun q ↦ (φ q).re) p j : ℂ) + Complex.I * (∇ (fun q ↦ (φ q).im) p j : ℂ)) =
      Elasticity.planarPartial j φ p := by
  have hre_fd : fderiv ℝ (fun q ↦ (φ q).re) p = Complex.reCLM.comp (fderiv ℝ φ p) :=
    (Complex.reCLM.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  have him_fd : fderiv ℝ (fun q ↦ (φ q).im) p = Complex.imCLM.comp (fderiv ℝ φ p) :=
    (Complex.imCLM.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  have hcoord : ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ∇ ψ p j = fderiv ℝ ψ p (Elasticity.planarBasis j) := fun ψ ↦ by
    rw [← inner_gradient_left, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [Elasticity.planarBasis_apply]
  rw [hcoord (fun q ↦ (φ q).re), hcoord (fun q ↦ (φ q).im), hre_fd, him_fd]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ← Elasticity.planarPartial_def]
  rw [mul_comm Complex.I]; exact Complex.re_add_im _

/-- Canonical Sobolev restriction to `ComplexW12 volume (gratingCellOpens hf Λ h)` of a `C¹`
field `φ` defined on an open neighborhood `U` of `{p ∈ ℝ² | p 1 ≤ h}` (not required to vanish on
`{y = f(x)}`, covering both `U = Set.univ` and half-spaces `{p | p 1 < H}` for `h < H`). -/
def ofContDiffQuasiPeriodicCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h _α : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hhU : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h → p ∈ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ 1 φ U) :
    MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h) :=
  MagneticSchrodinger.ComplexW12.ofPair
    (exists_w1p_of_contDiffOn_gratingCell hf Λ h hU hhU
      (Complex.reCLM.contDiff.comp_contDiffOn hφ)).choose
    (exists_w1p_of_contDiffOn_gratingCell hf Λ h hU hhU
      (Complex.imCLM.contDiff.comp_contDiffOn hφ)).choose

/-- Pointwise a.e. `L²` value of `ofContDiffQuasiPeriodicCell`. -/
theorem toLp_ofContDiffQuasiPeriodicCell_ae {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hhU : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h → p ∈ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ 1 φ U) :
    (MagneticSchrodinger.ComplexW12.toLp
      (ofContDiffQuasiPeriodicCell hf Λ h α hU hhU hφ) :
      EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume.restrict (gratingCellOpens hf Λ h)] φ := by
  have hre := (exists_w1p_of_contDiffOn_gratingCell hf Λ h hU hhU
    (Complex.reCLM.contDiff.comp_contDiffOn hφ)).choose_spec.1
  have him := (exists_w1p_of_contDiffOn_gratingCell hf Λ h hU hhU
    (Complex.imCLM.contDiff.comp_contDiffOn hφ)).choose_spec.1
  filter_upwards [MagneticSchrodinger.ComplexW12.toLp_apply_ae
    (ofContDiffQuasiPeriodicCell hf Λ h α hU hhU hφ), hre, him] with p hp hr hi
  rw [hp, MagneticSchrodinger.ComplexW12.rePart_apply,
    MagneticSchrodinger.ComplexW12.imPart_apply, ofContDiffQuasiPeriodicCell,
    MagneticSchrodinger.ComplexW12.re_ofPair, MagneticSchrodinger.ComplexW12.im_ofPair, hr, hi]
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [mul_comm Complex.I]; exact Complex.re_add_im (φ p)

/-- Pointwise a.e. real-part weak gradient of `ofContDiffQuasiPeriodicCell`. -/
theorem reGrad_ofContDiffQuasiPeriodicCell_ae {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hhU : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h → p ∈ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ 1 φ U) :
    (MagneticSchrodinger.ComplexW12.reGrad (ofContDiffQuasiPeriodicCell hf Λ h α hU hhU hφ) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (gratingCellOpens hf Λ h)] ∇ (fun p ↦ (φ p).re) := by
  rw [MagneticSchrodinger.ComplexW12.reGrad_apply, ofContDiffQuasiPeriodicCell,
    MagneticSchrodinger.ComplexW12.re_ofPair]
  exact (exists_w1p_of_contDiffOn_gratingCell hf Λ h hU hhU
    (Complex.reCLM.contDiff.comp_contDiffOn hφ)).choose_spec.2

/-- Pointwise a.e. imaginary-part weak gradient of `ofContDiffQuasiPeriodicCell`. -/
theorem imGrad_ofContDiffQuasiPeriodicCell_ae {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hhU : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h → p ∈ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ 1 φ U) :
    (MagneticSchrodinger.ComplexW12.imGrad (ofContDiffQuasiPeriodicCell hf Λ h α hU hhU hφ) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (gratingCellOpens hf Λ h)] ∇ (fun p ↦ (φ p).im) := by
  rw [MagneticSchrodinger.ComplexW12.imGrad_apply, ofContDiffQuasiPeriodicCell,
    MagneticSchrodinger.ComplexW12.im_ofPair]
  exact (exists_w1p_of_contDiffOn_gratingCell hf Λ h hU hhU
    (Complex.imCLM.contDiff.comp_contDiffOn hφ)).choose_spec.2

/-- Pointwise a.e. complex weak gradient of `ofContDiffQuasiPeriodicCell` agrees with
`Elasticity.planarGrad φ`. -/
theorem weakPlanarGrad_ofContDiffQuasiPeriodicCell_ae {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hhU : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h → p ∈ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ 1 φ U) :
    weakPlanarGrad (ofContDiffQuasiPeriodicCell hf Λ h α hU hhU hφ)
      =ᵐ[volume.restrict (gratingCellOpens hf Λ h)] Elasticity.planarGrad φ := by
  filter_upwards [reGrad_ofContDiffQuasiPeriodicCell_ae hf Λ h α hU hhU hφ,
    imGrad_ofContDiffQuasiPeriodicCell_ae hf Λ h α hU hhU hφ,
    ae_restrict_mem (gratingCellOpens hf Λ h).isOpen.measurableSet] with p hre him hmem
  have hd : DifferentiableAt ℝ φ p :=
    (hφ.contDiffAt (hU.mem_nhds (hhU p hmem.2.2.2.le))).differentiableAt one_ne_zero
  rw [weakPlanarGrad_def, hre, him, grad_re_im_eq_planarPartial hd 0,
    grad_re_im_eq_planarPartial hd 1, ← Elasticity.planarGrad_def]

/-- Canonical Sobolev restriction to `gratingCellOpens hf Λ h` of a globally `C¹` complex-valued
function `φ : ℝ² → ℂ`. -/
def ofContDiffGratingCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ) :
    MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h) :=
  ofContDiffQuasiPeriodicCell hf Λ h 0 isOpen_univ (fun _ _ ↦ mem_univ _) hφ.contDiffOn

/-- Pointwise a.e. `L²` value of `ofContDiffGratingCell`. -/
theorem toLp_ofContDiffGratingCell_ae {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ) :
    (MagneticSchrodinger.ComplexW12.toLp (ofContDiffGratingCell hf Λ h hφ) :
      EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume.restrict (gratingCellOpens hf Λ h)] φ :=
  toLp_ofContDiffQuasiPeriodicCell_ae hf Λ h 0 isOpen_univ (fun _ _ ↦ mem_univ _) hφ.contDiffOn

private lemma reGrad_ofContDiffGratingCell_ae {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ) :
    (MagneticSchrodinger.ComplexW12.reGrad (ofContDiffGratingCell hf Λ h hφ) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (gratingCellOpens hf Λ h)] ∇ (fun p ↦ (φ p).re) :=
  reGrad_ofContDiffQuasiPeriodicCell_ae hf Λ h 0 isOpen_univ (fun _ _ ↦ mem_univ _) hφ.contDiffOn

private lemma imGrad_ofContDiffGratingCell_ae {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ) :
    (MagneticSchrodinger.ComplexW12.imGrad (ofContDiffGratingCell hf Λ h hφ) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (gratingCellOpens hf Λ h)] ∇ (fun p ↦ (φ p).im) :=
  imGrad_ofContDiffQuasiPeriodicCell_ae hf Λ h 0 isOpen_univ (fun _ _ ↦ mem_univ _) hφ.contDiffOn

/-- Pointwise a.e. complex weak gradient of `ofContDiffGratingCell` agrees with
`Elasticity.planarGrad φ`. -/
theorem weakPlanarGrad_ofContDiffGratingCell_ae {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ) :
    weakPlanarGrad (ofContDiffGratingCell hf Λ h hφ)
      =ᵐ[volume.restrict (gratingCellOpens hf Λ h)] Elasticity.planarGrad φ :=
  weakPlanarGrad_ofContDiffQuasiPeriodicCell_ae hf Λ h 0 isOpen_univ
    (fun _ _ ↦ mem_univ _) hφ.contDiffOn

/-- Additivity of the canonical `C¹` restriction `ofContDiffGratingCell`. -/
theorem ofContDiffGratingCell_add {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℂ} (h₁ : ContDiff ℝ 1 φ₁) (h₂ : ContDiff ℝ 1 φ₂) :
    ofContDiffGratingCell hf Λ h (h₁.add h₂) =
      ofContDiffGratingCell hf Λ h h₁ + ofContDiffGratingCell hf Λ h h₂ := by
  apply MagneticSchrodinger.ComplexW12.toLp_injective; rw [map_add]; apply Lp.ext
  filter_upwards [toLp_ofContDiffGratingCell_ae hf Λ h (h₁.add h₂),
    toLp_ofContDiffGratingCell_ae hf Λ h h₁, toLp_ofContDiffGratingCell_ae hf Λ h h₂,
    Lp.coeFn_add (MagneticSchrodinger.ComplexW12.toLp (ofContDiffGratingCell hf Λ h h₁))
      (MagneticSchrodinger.ComplexW12.toLp (ofContDiffGratingCell hf Λ h h₂))]
    with p h12 ha hb hadd
  rw [h12, hadd, Pi.add_apply, ha, hb]

/-- Scalar multiplication equivariance of `ofContDiffGratingCell`. -/
theorem ofContDiffGratingCell_smul {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) (c : ℂ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ 1 φ) :
    ofContDiffGratingCell hf Λ h ((contDiff_const (c := c)).mul hφ) =
      c • ofContDiffGratingCell hf Λ h hφ := by
  apply MagneticSchrodinger.ComplexW12.toLp_injective; rw [map_smul]; apply Lp.ext
  filter_upwards [toLp_ofContDiffGratingCell_ae hf Λ h ((contDiff_const (c := c)).mul hφ),
    toLp_ofContDiffGratingCell_ae hf Λ h hφ,
    Lp.coeFn_smul c (MagneticSchrodinger.ComplexW12.toLp (ofContDiffGratingCell hf Λ h hφ))]
    with p hc hp hsm
  rw [hc, hsm, Pi.smul_apply, smul_eq_mul, hp]

/-- The restriction `ofContDiffGratingCell` sends the zero function to `0`. -/
theorem ofContDiffGratingCell_zero {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    ofContDiffGratingCell hf Λ h (contDiff_const (c := (0 : ℂ))) = 0 := by
  apply MagneticSchrodinger.ComplexW12.toLp_injective; rw [map_zero]; apply Lp.ext
  filter_upwards [toLp_ofContDiffGratingCell_ae hf Λ h (contDiff_const (c := (0 : ℂ))),
    Lp.coeFn_zero ℂ 2
      (volume.restrict (gratingCellOpens hf Λ h : Set (EuclideanSpace ℝ (Fin 2))))]
    with p hp hz
  rw [hp, hz]; rfl

/-- Dense core `ℂ`-submodule of restrictions to `gratingCellOpens hf Λ h` of smooth
`α`-quasi-periodic functions vanishing in a collar of `{y ≤ f(x)}`. -/
def gratingSmoothSubmodule {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ) :
    Submodule ℂ (MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h)) :=
  Submodule.span ℂ
    {u | ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsGratingSmoothCore f Λ α φ),
      u = ofContDiffGratingCell hf Λ h ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp))}

/-- Unapplied definitional equality for `gratingSmoothSubmodule`. -/
theorem gratingSmoothSubmodule_def {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ) :
    gratingSmoothSubmodule hf Λ h α =
      Submodule.span ℂ
        {u | ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsGratingSmoothCore f Λ α φ),
          u = ofContDiffGratingCell hf Λ h
            ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp))} := by rfl

/-- Closed `ℂ`-submodule of `ComplexW12 volume (gratingCellOpens hf Λ h)` obtained as the
topological closure of `gratingSmoothSubmodule hf Λ h α`. -/
def quasiPeriodicGratingH1Submodule {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ) :
    Submodule ℂ (MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h)) :=
  (gratingSmoothSubmodule hf Λ h α).topologicalClosure

/-- Unapplied definitional equality for `quasiPeriodicGratingH1Submodule`. -/
theorem quasiPeriodicGratingH1Submodule_def {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ) :
    quasiPeriodicGratingH1Submodule hf Λ h α =
      (gratingSmoothSubmodule hf Λ h α).topologicalClosure := by rfl

/-- The submodule `quasiPeriodicGratingH1Submodule hf Λ h α` is closed in `ComplexW12`. -/
instance isClosed_quasiPeriodicGratingH1Submodule {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ) :
    IsClosed (quasiPeriodicGratingH1Submodule hf Λ h α :
      Set (MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h))) :=
  Submodule.isClosed_topologicalClosure _

/-- Quasi-periodic Sobolev space `H^1_{qp}(Ω_h)` on the truncated grating cell `Ω_h`, with
homogeneous Dirichlet boundary condition on `y = f(x)` and unrestricted trace at `y = h`. -/
abbrev QuasiPeriodicGratingH1 {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ) : Type :=
  quasiPeriodicGratingH1Submodule hf Λ h α

/-- Continuous `ℂ`-linear `L²` value inclusion
`QuasiPeriodicGratingH1 hf Λ h α →L[ℂ] L²(Ω_h; ℂ)`. -/
def gratingValL {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ) :
    QuasiPeriodicGratingH1 hf Λ h α →L[ℂ]
      Lp ℂ 2 (volume.restrict (gratingCellOpens hf Λ h : Set (EuclideanSpace ℝ (Fin 2)))) :=
  MagneticSchrodinger.ComplexW12.toLp.comp (quasiPeriodicGratingH1Submodule hf Λ h α).subtypeL

/-- Unapplied definitional equality for `gratingValL`. -/
theorem gratingValL_def {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ) :
    gratingValL hf Λ h α =
      MagneticSchrodinger.ComplexW12.toLp.comp
        (quasiPeriodicGratingH1Submodule hf Λ h α).subtypeL := by rfl

@[simp, grind =]
theorem gratingValL_apply {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ)
    (u : QuasiPeriodicGratingH1 hf Λ h α) :
    gratingValL hf Λ h α u = MagneticSchrodinger.ComplexW12.toLp u.val := by rfl

/-- Canonical embedding of a smooth core test function `φ` (`IsGratingSmoothCore f Λ α φ`) into
`QuasiPeriodicGratingH1 hf Λ h α`. -/
def ofSmoothCoreGrating {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsGratingSmoothCore f Λ α φ) :
    QuasiPeriodicGratingH1 hf Λ h α :=
  ⟨ofContDiffGratingCell hf Λ h ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp)),
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, rfl⟩)⟩

@[simp, grind =]
theorem coe_ofSmoothCoreGrating {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsGratingSmoothCore f Λ α φ) :
    ((ofSmoothCoreGrating hf Λ h α hφ : QuasiPeriodicGratingH1 hf Λ h α) :
      MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h)) =
      ofContDiffGratingCell hf Λ h ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp)) := by rfl

/-- Pointwise a.e. `L²` value of an embedded smooth core function `ofSmoothCoreGrating`. -/
theorem toLp_ofSmoothCoreGrating_ae {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsGratingSmoothCore f Λ α φ) :
    (gratingValL hf Λ h α (ofSmoothCoreGrating hf Λ h α hφ) :
      EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume.restrict (gratingCellOpens hf Λ h)] φ :=
  toLp_ofContDiffGratingCell_ae hf Λ h ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp))

/-- Pointwise a.e. complex weak gradient of an embedded smooth core function
`ofSmoothCoreGrating`. -/
theorem weakPlanarGrad_ofSmoothCoreGrating_ae {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsGratingSmoothCore f Λ α φ) :
    weakPlanarGrad (ofSmoothCoreGrating hf Λ h α hφ).val
      =ᵐ[volume.restrict (gratingCellOpens hf Λ h)] Elasticity.planarGrad φ :=
  weakPlanarGrad_ofContDiffGratingCell_ae hf Λ h
    ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp))

private def coreFunSubmodule (f : ℝ → ℝ) (Λ α : ℝ) :
    Submodule ℂ (EuclideanSpace ℝ (Fin 2) → ℂ) where
  carrier := {φ | IsGratingSmoothCore f Λ α φ}
  zero_mem' := ⟨contDiff_const, fun _ ↦ by simp, 1, zero_lt_one, fun _ _ ↦ rfl⟩
  add_mem' {φ₁ φ₂} h₁ h₂ := by
    obtain ⟨hsm₁, hqp₁, δ₁, hδ₁, hz₁⟩ := isGratingSmoothCore_iff.mp h₁
    obtain ⟨hsm₂, hqp₂, δ₂, hδ₂, hz₂⟩ := isGratingSmoothCore_iff.mp h₂
    refine ⟨hsm₁.add hsm₂, fun p ↦ by simp only [Pi.add_apply, hqp₁ p, hqp₂ p, mul_add],
      min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp ↦ ?_⟩
    simp [hz₁ p (by linarith [min_le_left δ₁ δ₂]), hz₂ p (by linarith [min_le_right δ₁ δ₂])]
  smul_mem' c {φ} hφ := by
    obtain ⟨hsm, hqp, δ, hδ, hz⟩ := isGratingSmoothCore_iff.mp hφ
    exact ⟨(contDiff_const (c := c)).mul hsm,
      fun p ↦ by simp only [Pi.smul_apply, smul_eq_mul, hqp p]; ring,
      δ, hδ, fun p hp ↦ by simp [hz p hp]⟩

private def embedCoreₗ {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ) :
    coreFunSubmodule f Λ α →ₗ[ℂ] QuasiPeriodicGratingH1 hf Λ h α where
  toFun φ := ofSmoothCoreGrating hf Λ h α φ.property
  map_add' φ₁ φ₂ := Subtype.ext <|
    ofContDiffGratingCell_add hf Λ h (φ₁.property.1.of_le (by simp)) (φ₂.property.1.of_le (by simp))
  map_smul' c φ := Subtype.ext <|
    ofContDiffGratingCell_smul hf Λ h c (φ.property.1.of_le (by simp))

private lemma range_coe_embedCore {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ) :
    Subtype.val '' Set.range (embedCoreₗ hf Λ h α) =
      (gratingSmoothSubmodule hf Λ h α :
        Set (MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h))) := by
  ext u; constructor
  · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨φ.val, φ.property, rfl⟩
  · intro hu; rw [SetLike.mem_coe, gratingSmoothSubmodule_def] at hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨φ, hφ, rfl⟩
      exact ⟨embedCoreₗ hf Λ h α ⟨φ, hφ⟩, ⟨⟨φ, hφ⟩, rfl⟩,
        coe_ofSmoothCoreGrating hf Λ h α hφ⟩
    · exact ⟨0, ⟨0, map_zero _⟩, rfl⟩
    · rintro u₁ u₂ _ _ ⟨w₁, ⟨φ₁, rfl⟩, rfl⟩ ⟨w₂, ⟨φ₂, rfl⟩, rfl⟩
      exact ⟨embedCoreₗ hf Λ h α (φ₁ + φ₂), ⟨φ₁ + φ₂, rfl⟩, by rw [map_add]; rfl⟩
    · rintro c u₁ _ ⟨w₁, ⟨φ₁, rfl⟩, rfl⟩
      exact ⟨embedCoreₗ hf Λ h α (c • φ₁), ⟨c • φ₁, rfl⟩, by rw [map_smul]; rfl⟩

private lemma denseRange_embedCoreₗ {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ) :
    DenseRange (embedCoreₗ hf Λ h α) := fun u ↦ by
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage,
    range_coe_embedCore]; exact u.property

/-- Closed-predicate induction on `QuasiPeriodicGratingH1`: a closed property holding on all
embedded smooth quasi-periodic core functions `ofSmoothCoreGrating` holds on all of
`QuasiPeriodicGratingH1 hf Λ h α`. -/
theorem QuasiPeriodicGratingH1.forall_of_smoothCore {f : ℝ → ℝ} (hf : Continuous f)
    (Λ h α : ℝ) {P : QuasiPeriodicGratingH1 hf Λ h α → Prop}
    (hP_closed : IsClosed {u | P u})
    (hP_core : ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsGratingSmoothCore f Λ α φ),
      P (ofSmoothCoreGrating hf Λ h α hφ))
    (u : QuasiPeriodicGratingH1 hf Λ h α) : P u :=
  (denseRange_embedCoreₗ hf Λ h α).induction
    (fun _ ⟨ψ, hψ⟩ ↦ hψ ▸ (hP_core ψ.val ψ.property : P (embedCoreₗ hf Λ h α ψ))) hP_closed u

/-- Extend a `ℂ`-linear map on smooth quasi-periodic core functions `IsGratingSmoothCore f Λ α`
to a continuous `ℂ`-linear map out of `QuasiPeriodicGratingH1 hf Λ h α`. -/
def QuasiPeriodicGratingH1.extendOfSmoothCore {f : ℝ → ℝ} (hf : Continuous f) (Λ h α : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℂ, IsGratingSmoothCore f Λ α φ → F)
    (hadd : ∀ {φ₁ φ₂} (h₁ : IsGratingSmoothCore f Λ α φ₁) (h₂ : IsGratingSmoothCore f Λ α φ₂)
      (h₁₂ : IsGratingSmoothCore f Λ α (φ₁ + φ₂)), T (φ₁ + φ₂) h₁₂ = T φ₁ h₁ + T φ₂ h₂)
    (hsmul : ∀ (c : ℂ) {φ} (hφ : IsGratingSmoothCore f Λ α φ)
      (hcφ : IsGratingSmoothCore f Λ α (c • φ)), T (c • φ) hcφ = c • T φ hφ) :
    QuasiPeriodicGratingH1 hf Λ h α →L[ℂ] F :=
  LinearMap.extendOfNorm
    ({ toFun := fun ψ ↦ T ψ.val ψ.property
       map_add' := fun ψ₁ ψ₂ ↦ hadd ψ₁.property ψ₂.property (ψ₁ + ψ₂).property
       map_smul' := fun c ψ ↦ hsmul c ψ.property (c • ψ).property } :
      coreFunSubmodule f Λ α →ₗ[ℂ] F)
    (embedCoreₗ hf Λ h α)

/-- Evaluation of `QuasiPeriodicGratingH1.extendOfSmoothCore` on `ofSmoothCoreGrating` given a
uniform `QuasiPeriodicGratingH1`-norm bound on smooth core functions. -/
theorem QuasiPeriodicGratingH1.extendOfSmoothCore_ofSmoothCoreGrating {f : ℝ → ℝ}
    (hf : Continuous f) (Λ h α : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℂ, IsGratingSmoothCore f Λ α φ → F)
    (hadd : ∀ {φ₁ φ₂} (h₁ : IsGratingSmoothCore f Λ α φ₁) (h₂ : IsGratingSmoothCore f Λ α φ₂)
      (h₁₂ : IsGratingSmoothCore f Λ α (φ₁ + φ₂)), T (φ₁ + φ₂) h₁₂ = T φ₁ h₁ + T φ₂ h₂)
    (hsmul : ∀ (c : ℂ) {φ} (hφ : IsGratingSmoothCore f Λ α φ)
      (hcφ : IsGratingSmoothCore f Λ α (c • φ)), T (c • φ) hcφ = c • T φ hφ)
    (hbound : ∃ C : ℝ, ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsGratingSmoothCore f Λ α φ),
      ‖T φ hφ‖ ≤ C * ‖ofSmoothCoreGrating hf Λ h α hφ‖)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsGratingSmoothCore f Λ α φ) :
    QuasiPeriodicGratingH1.extendOfSmoothCore hf Λ h α T hadd hsmul
      (ofSmoothCoreGrating hf Λ h α hφ) = T φ hφ := by
  obtain ⟨C, hC⟩ := hbound
  exact LinearMap.extendOfNorm_eq (denseRange_embedCoreₗ hf Λ h α)
    ⟨C, fun ψ ↦ hC ψ.val ψ.property⟩ ⟨φ, hφ⟩

/-! ### 2. Strip Poincaré Inequality and Compact `L²` Inclusion -/

private def planarToProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma planarToProdEquiv_symm_apply (q : ℝ × ℝ) :
    planarToProdEquiv.symm q = Elasticity.planarRealVecMk q.1 q.2 := by
  apply Elasticity.euclideanRealFinTwo_ext <;> rfl

private lemma measurePreserving_planarToProdEquiv_symm :
    MeasurePreserving planarToProdEquiv.symm (volume.prod volume) volume := by
  have h1 : MeasurePreserving planarToProdEquiv volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  exact h1.symm planarToProdEquiv

private lemma gratingCell_slice_integral_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ) (Λ h : ℝ) (F : EuclideanSpace ℝ (Fin 2) → E) (x : ℝ) :
    (∫ y : ℝ, (gratingCell f Λ h).indicator F (planarToProdEquiv.symm (x, y))) =
      (Ioo 0 Λ).indicator
        (fun x ↦ ∫ y in Ioo (f x) h, F (Elasticity.planarRealVecMk x y)) x := by
  by_cases hx : x ∈ Ioo 0 Λ
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Ioo]
    congr 1; ext y; rw [planarToProdEquiv_symm_apply]
    by_cases hy : y ∈ Ioo (f x) h
    · have hm : Elasticity.planarRealVecMk x y ∈ gratingCell f Λ h := ⟨hx.1, hx.2, hy.1, hy.2⟩
      rw [indicator_of_mem hm, indicator_of_mem hy]
    · have hnm : Elasticity.planarRealVecMk x y ∉ gratingCell f Λ h :=
        fun hm ↦ hy ⟨hm.2.2.1, hm.2.2.2⟩
      rw [indicator_of_notMem hnm, indicator_of_notMem hy]
  · rw [indicator_of_notMem hx]
    simp [planarToProdEquiv_symm_apply, fun y ↦ indicator_of_notMem
      (fun hm : Elasticity.planarRealVecMk x y ∈ gratingCell f Λ h ↦ hx ⟨hm.1, hm.2.1⟩) F]

/-- Iterated Fubini decomposition of a Lebesgue integral over `gratingCell f Λ h`. -/
theorem setIntegral_gratingCell_eq_iterated {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : EuclideanSpace ℝ (Fin 2) → E} (hInt : IntegrableOn F (gratingCell f Λ h) volume) :
    ∫ p in gratingCell f Λ h, F p =
      ∫ x in Ioo 0 Λ, ∫ y in Ioo (f x) h, F (Elasticity.planarRealVecMk x y) := by
  have hmCell : MeasurableSet (gratingCell f Λ h) := (isOpen_gratingCell hf Λ h).measurableSet
  have hcomp : Integrable (fun z : ℝ × ℝ ↦ (gratingCell f Λ h).indicator F
      (planarToProdEquiv.symm z)) (volume.prod volume) :=
    (measurePreserving_planarToProdEquiv_symm.integrable_comp_emb
      planarToProdEquiv.symm.measurableEmbedding).mpr ((integrable_indicator_iff hmCell).mpr hInt)
  rw [← integral_indicator hmCell, ← measurePreserving_planarToProdEquiv_symm.integral_comp
      planarToProdEquiv.symm.measurableEmbedding, integral_prod _ hcomp]
  simp_rw [gratingCell_slice_integral_eq]; exact integral_indicator measurableSet_Ioo

/-- Iterated vertical-fiber integrability over `(0, Λ)` of an integrable function on
`gratingCell f Λ h`. -/
theorem integrableOn_iterated_gratingCell {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : EuclideanSpace ℝ (Fin 2) → E} (hInt : IntegrableOn F (gratingCell f Λ h) volume) :
    IntegrableOn (fun x ↦ ∫ y in Ioo (f x) h, F (Elasticity.planarRealVecMk x y))
      (Ioo 0 Λ) volume := by
  have hmCell : MeasurableSet (gratingCell f Λ h) := (isOpen_gratingCell hf Λ h).measurableSet
  have hcomp : Integrable (fun z : ℝ × ℝ ↦ (gratingCell f Λ h).indicator F
      (planarToProdEquiv.symm z)) (volume.prod volume) :=
    (measurePreserving_planarToProdEquiv_symm.integrable_comp_emb
      planarToProdEquiv.symm.measurableEmbedding).mpr ((integrable_indicator_iff hmCell).mpr hInt)
  rw [← integrable_indicator_iff measurableSet_Ioo]
  exact hcomp.integral_prod_left.congr
    (Eventually.of_forall (gratingCell_slice_integral_eq f Λ h F))

private lemma planarRealVecMk_eq_linComb (x y : ℝ) :
    Elasticity.planarRealVecMk x y =
      x • Elasticity.planarBasis 0 + y • Elasticity.planarBasis 1 := by
  ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]

private lemma hasDerivAt_vertical_slice_real {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (x y : ℝ) :
    HasDerivAt (fun s ↦ ψ (Elasticity.planarRealVecMk x s))
      (∇ ψ (Elasticity.planarRealVecMk x y) 1) y := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ Elasticity.planarRealVecMk x s)
      (Elasticity.planarBasis 1) y := by
    simp_rw [planarRealVecMk_eq_linComb]
    simpa using ((hasDerivAt_id y).smul_const (Elasticity.planarBasis 1)).const_add
      (x • Elasticity.planarBasis 0)
  have hval : fderiv ℝ ψ (Elasticity.planarRealVecMk x y) (Elasticity.planarBasis 1) =
      ∇ ψ (Elasticity.planarRealVecMk x y) 1 := by
    rw [← inner_gradient_left, PiLp.inner_apply, Fin.sum_univ_two]
    simp [Elasticity.planarBasis_apply]
  exact hval ▸ (hψ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y hcurve

private lemma one_dim_poincare_slice {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : ContDiff ℝ 1 g) (hga : g a = 0) :
    ∫ y in Ioo a b, (g y) ^ 2 ≤ (b - a) ^ 2 * ∫ t in Ioo a b, (deriv g t) ^ 2 := by
  have hcd : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hint_ab : IntegrableOn (fun t ↦ (deriv g t) ^ 2) (Ioo a b) volume :=
    (hcd.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpt : ∀ y ∈ Ioo a b, (g y) ^ 2 ≤ (b - a) * ∫ t in Ioo a b, (deriv g t) ^ 2 := fun y hy ↦ by
    have hay : a < y := hy.1
    have hftc : ∫ t in a..y, deriv g t = g y := by
      simpa [hga] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hg.differentiable one_ne_zero t).hasDerivAt) (hcd.intervalIntegrable a y)
    have hnn : 0 ≤ ∫ t in a..y, ((y - a) * deriv g t - g y) ^ 2 :=
      intervalIntegral.integral_nonneg hay.le fun _ _ ↦ sq_nonneg _
    have hexp : (fun t ↦ ((y - a) * deriv g t - g y) ^ 2) = fun t ↦
        (y - a) ^ 2 * (deriv g t) ^ 2 + (-(2 * (y - a) * g y) * deriv g t + (g y) ^ 2) := by
      ext t; ring
    have hi1 : IntervalIntegrable (fun t ↦ (y - a) ^ 2 * (deriv g t) ^ 2) volume a y :=
      ((hcd.pow 2).intervalIntegrable a y).const_mul ((y - a) ^ 2)
    have hi2 : IntervalIntegrable (fun t ↦ -(2 * (y - a) * g y) * deriv g t) volume a y :=
      (hcd.intervalIntegrable a y).const_mul (-(2 * (y - a) * g y))
    rw [hexp, intervalIntegral.integral_add hi1
        (hi2.add (intervalIntegrable_const (μ := volume))),
      intervalIntegral.integral_add hi2 (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, hftc] at hnn
    have hpos : 0 < y - a := sub_pos.mpr hay
    have hle1 : (g y) ^ 2 ≤ (y - a) * ∫ t in a..y, (deriv g t) ^ 2 := by nlinarith
    have hmono : ∫ t in a..y, (deriv g t) ^ 2 ≤ ∫ t in Ioo a b, (deriv g t) ^ 2 := by
      rw [intervalIntegral.integral_of_le hay.le]
      exact integral_mono_measure
        (Measure.restrict_mono (Ioc_subset_Ioo_right hy.2) le_rfl)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_ab
    have hnn_int : 0 ≤ ∫ t in Ioo a b, (deriv g t) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    exact hle1.trans ((mul_le_mul_of_nonneg_left hmono hpos.le).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hy.2.le a) hnn_int))
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hint_le := setIntegral_mono_on
    ((hg.continuous.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (integrable_const (μ := volume.restrict (Ioo a b)) _) measurableSet_Ioo hpt
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab] at hint_le
  exact hint_le.trans_eq (by ring)

private lemma real_smooth_gratingCell_poincare {f : ℝ → ℝ} (hf : Continuous f) {Λ h H : ℝ}
    (_hH : 0 ≤ H) (hfh_H : ∀ x ∈ Ioo 0 Λ, f x ≤ h ∧ h - f x ≤ H)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_bot : ∀ x ∈ Ioo 0 Λ, ψ (Elasticity.planarRealVecMk x (f x)) = 0) :
    ∫ p in gratingCell f Λ h, (ψ p) ^ 2 ≤
      H ^ 2 * ∫ p in gratingCell f Λ h, ‖∇ ψ p‖ ^ 2 := by
  have hb := (isBounded_gratingCell hf Λ h).isCompact_closure
  have hint_val : IntegrableOn (fun p ↦ (ψ p) ^ 2) (gratingCell f Λ h) volume :=
    ((hψ.continuous.pow 2).continuousOn.integrableOn_compact hb).mono_set subset_closure
  have hint_grad : IntegrableOn (fun p ↦ ‖∇ ψ p‖ ^ 2) (gratingCell f Λ h) volume :=
    (((hψ.continuous_gradient one_ne_zero).norm.pow
      2).continuousOn.integrableOn_compact hb).mono_set subset_closure
  rw [setIntegral_gratingCell_eq_iterated hf Λ h hint_val,
    setIntegral_gratingCell_eq_iterated hf Λ h hint_grad, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_iterated_gratingCell hf Λ h hint_val)
    ((integrableOn_iterated_gratingCell hf Λ h hint_grad).const_mul (H ^ 2))
    measurableSet_Ioo fun x hx ↦ ?_
  have haff : ContDiff ℝ 1 (fun y : ℝ ↦ Elasticity.planarRealVecMk x y) := by
    simp_rw [planarRealVecMk_eq_linComb]; fun_prop
  have hslice_sm : ContDiff ℝ 1 (fun y ↦ ψ (Elasticity.planarRealVecMk x y)) := hψ.comp haff
  have hpoinc := one_dim_poincare_slice (hfh_H x hx).1 hslice_sm (hψ_bot x hx)
  have hHsq := pow_le_pow_left₀ (sub_nonneg.mpr (hfh_H x hx).1) (hfh_H x hx).2 2
  have hd_le : ∫ y in Ioo (f x) h, (deriv (fun s ↦ ψ (Elasticity.planarRealVecMk x s)) y) ^ 2 ≤
      ∫ y in Ioo (f x) h, ‖∇ ψ (Elasticity.planarRealVecMk x y)‖ ^ 2 := by
    refine setIntegral_mono_on
      (((hslice_sm.continuous_deriv le_rfl).pow 2).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
      ((((hψ.continuous_gradient one_ne_zero).comp haff.continuous).norm.pow 2
        ).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun y _ ↦ ?_
    rw [(hasDerivAt_vertical_slice_real hψ x y).deriv]
    set v := ∇ ψ (Elasticity.planarRealVecMk x y)
    rw [← Elasticity.planarRealVecMk_eta v, Elasticity.norm_sq_planarRealVecMk]
    simp only [Elasticity.planarRealVecMk_one_apply]; linarith [sq_nonneg (v 0)]
  exact hpoinc.trans
    ((mul_le_mul_of_nonneg_right hHsq (integral_nonneg fun _ ↦ sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hd_le (sq_nonneg H)))

/-- **Strip Poincaré inequality on `QuasiPeriodicGratingH1`**: for `Λ > 0` and a `C²` profile
`f < h`, the full `ComplexW12` norm on `QuasiPeriodicGratingH1 hf.continuous Λ h α` is controlled
by the `L²` norm of the weak gradient. -/
theorem exists_quasiPeriodicGratingH1_poincare {f : ℝ → ℝ} {Λ h : ℝ} (_hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hfh : ∀ x, f x < h) (α : ℝ) :
    ∃ c_P > 0, ∀ u : QuasiPeriodicGratingH1 hf.continuous Λ h α,
      c_P * ‖(u : MagneticSchrodinger.ComplexW12 volume
        (gratingCellOpens hf.continuous Λ h))‖ ^ 2 ≤
        ‖MagneticSchrodinger.ComplexW12.reGrad
          (u : MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf.continuous Λ h))‖ ^ 2 +
          ‖MagneticSchrodinger.ComplexW12.imGrad
            (u : MagneticSchrodinger.ComplexW12 volume
              (gratingCellOpens hf.continuous Λ h))‖ ^ 2 := by
  obtain ⟨H₀, hH₀⟩ := (isCompact_Icc (a := 0) (b := Λ)).exists_bound_of_continuousOn
    ((continuous_const (y := h)).sub hf.continuous).continuousOn
  set H : ℝ := max H₀ 1
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_right H₀ 1)
  have hfh_H : ∀ x ∈ Ioo 0 Λ, f x ≤ h ∧ h - f x ≤ H := fun x hx ↦ by
    have hbx : |h - f x| ≤ H₀ := by
      simpa [Real.norm_eq_abs] using hH₀ x ⟨hx.1.le, hx.2.le⟩
    exact ⟨(hfh x).le, (le_abs_self _).trans (hbx.trans (le_max_left H₀ 1))⟩
  set c_P : ℝ := (1 + H ^ 2)⁻¹
  have hc_P : 0 < c_P := inv_pos.mpr (by positivity)
  refine ⟨c_P, hc_P, QuasiPeriodicGratingH1.forall_of_smoothCore hf.continuous Λ h α
    (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (((MagneticSchrodinger.ComplexW12.reGrad.continuous.comp
        continuous_subtypeVal).norm.pow 2).add
      ((MagneticSchrodinger.ComplexW12.imGrad.continuous.comp
        continuous_subtypeVal).norm.pow 2))) fun φ hφ_core ↦ ?_⟩
  obtain ⟨hφ_sm, -, δ, hδ_pos, hz⟩ := isGratingSmoothCore_iff.mp hφ_core
  have hφ1 : ContDiff ℝ 1 φ := hφ_sm.of_le (by simp)
  set w := ofContDiffGratingCell hf.continuous Λ h hφ1
  have hφ_bot : ∀ x : ℝ, φ (Elasticity.planarRealVecMk x (f x)) = 0 :=
    fun x ↦ hz _ (by simp [hδ_pos.le])
  have hre_sm : ContDiff ℝ 1 (fun p ↦ (φ p).re) := Complex.reCLM.contDiff.comp hφ1
  have him_sm : ContDiff ℝ 1 (fun p ↦ (φ p).im) := Complex.imCLM.contDiff.comp hφ1
  have hre_p := real_smooth_gratingCell_poincare hf.continuous hH_pos.le hfh_H
    hre_sm (fun x _ ↦ by simp [hφ_bot x])
  have him_p := real_smooth_gratingCell_poincare hf.continuous hH_pos.le hfh_H
    him_sm (fun x _ ↦ by simp [hφ_bot x])
  have hval_sq : ‖TauCeti.W1p.value w.re‖ ^ 2 + ‖TauCeti.W1p.value w.im‖ ^ 2 =
      (∫ p in gratingCell f Λ h, ((φ p).re) ^ 2) +
        ∫ p in gratingCell f Λ h, ((φ p).im) ^ 2 := by
    have hint_re : IntegrableOn (fun p ↦ ((φ p).re) ^ 2) (gratingCell f Λ h) volume :=
      ((hre_sm.continuous.pow 2).continuousOn.integrableOn_compact
        (isBounded_gratingCell hf.continuous Λ h).isCompact_closure).mono_set subset_closure
    have hint_im : IntegrableOn (fun p ↦ ((φ p).im) ^ 2) (gratingCell f Λ h) volume :=
      ((him_sm.continuous.pow 2).continuousOn.integrableOn_compact
        (isBounded_gratingCell hf.continuous Λ h).isCompact_closure).mono_set subset_closure
    rw [← MagneticSchrodinger.ComplexW12.norm_toLp_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      ← integral_add hint_re hint_im]
    exact integral_congr_ae ((toLp_ofContDiffGratingCell_ae hf.continuous Λ h hφ1).mono
      fun p hp ↦ by dsimp only [w]; rw [hp, Complex.sq_norm, Complex.normSq_apply]; ring)
  have hre_g : ‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 =
      ∫ p in gratingCell f Λ h, ‖∇ (fun q ↦ (φ q).re) p‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae ((reGrad_ofContDiffGratingCell_ae hf.continuous Λ h hφ1).mono
      fun p hp ↦ by dsimp only [w]; rw [hp])
  have him_g : ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2 =
      ∫ p in gratingCell f Λ h, ‖∇ (fun q ↦ (φ q).im) p‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae ((imGrad_ofContDiffGratingCell_ae hf.continuous Λ h hφ1).mono
      fun p hp ↦ by dsimp only [w]; rw [hp])
  have hnw : ‖w‖ ^ 2 = (‖TauCeti.W1p.value w.re‖ ^ 2 + ‖TauCeti.W1p.value w.im‖ ^ 2) +
      (‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 +
        ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2) := by
    rw [MagneticSchrodinger.ComplexW12.norm_sq_eq,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w.re,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w.im,
      MagneticSchrodinger.ComplexW12.reGrad_apply, MagneticSchrodinger.ComplexW12.imGrad_apply]
    ring
  have hw_le : ‖w‖ ^ 2 ≤ (1 + H ^ 2) *
      (‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 +
        ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2) := by
    rw [hval_sq] at hnw; rw [← hre_g] at hre_p; rw [← him_g] at him_p; linarith
  have h1H : 0 < 1 + H ^ 2 := by positivity
  change c_P * ‖w‖ ^ 2 ≤
    ‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 +
      ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2
  calc c_P * ‖w‖ ^ 2
      ≤ c_P * ((1 + H ^ 2) * (‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 +
          ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hw_le hc_P.le
    _ = ‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 +
          ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2 := by
        simp only [c_P]; field_simp [h1H.ne']

private def planarCoordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private def gratingUnitRect (Λ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (planarCoordCLM 0).prod (planarCoordCLM 1) ⁻¹' (Ioo 0 Λ ×ˢ Ioo 0 1)

private def gratingUnitRectOpens (Λ : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨gratingUnitRect Λ,
    (isOpen_Ioo.prod isOpen_Ioo).preimage ((planarCoordCLM 0).prod (planarCoordCLM 1)).continuous⟩

private lemma convex_gratingUnitRect (Λ : ℝ) : Convex ℝ (gratingUnitRect Λ) :=
  ((convex_Ioo 0 Λ).prod (convex_Ioo 0 1)).linear_preimage
    ((planarCoordCLM 0).prod (planarCoordCLM 1)).toLinearMap

private lemma isBounded_gratingUnitRect {Λ : ℝ} (hΛ : 0 < Λ) :
    IsBounded (gratingUnitRect Λ) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨Λ + 1, fun q ⟨⟨hq0a, hq0b⟩, ⟨hq1a, hq1b⟩⟩ ↦ ?_⟩
  change 0 < q 0 at hq0a; change q 0 < Λ at hq0b; change 0 < q 1 at hq1a; change q 1 < 1 at hq1b
  rw [← Elasticity.planarRealVecMk_eta q]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [Elasticity.norm_sq_planarRealVecMk]; nlinarith

private lemma isCompactOperator_value_gratingUnitRect {Λ : ℝ} (hΛ : 0 < Λ) :
    IsCompactOperator
      (TauCeti.W1p.value (mu := volume) (Omega := gratingUnitRectOpens Λ) (p := 2)) := by
  let ν : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hν : ‖ν‖ = 1 := by simp [ν]
  let E := (ℝ ∙ ν)ᗮ
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E) :=
    (ℝ ∙ ν).orthogonalDecomposition.trans (LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.toSpanUnitSingleton ν hν).symm (LinearIsometryEquiv.refl ℝ E))
  let g_iso := e.toAffineIsometryEquiv
  let R := gratingUnitRectOpens Λ
  let Ω' : Opens (WithLp 2 (ℝ × E)) :=
    ⟨g_iso '' (R : Set (EuclideanSpace ℝ (Fin 2))), g_iso.toHomeomorph.isOpenMap _ R.isOpen⟩
  obtain ⟨L, hLD⟩ := Convex.exists_isLipschitzDomainWith_image_of_isBounded
    (convex_gratingUnitRect Λ) R.isOpen (isBounded_gratingUnitRect hΛ) g_iso
  exact TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomainWith_of_affineIsometryEquiv
    (Ω := Ω') hLD (g_iso.lipschitzWith.isBounded_image (isBounded_gratingUnitRect hΛ))
    g_iso (g_iso.toEquiv.image_eq_preimage_symm (R : Set (EuclideanSpace ℝ (Fin 2))))

private def gratingUnflatten (f : ℝ → ℝ) (h : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Elasticity.planarRealVecMk (q 0) (f (q 0) + q 1 * (h - f (q 0)))

private def gratingFlatten (f : ℝ → ℝ) (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Elasticity.planarRealVecMk (p 0) ((p 1 - f (p 0)) / (h - f (p 0)))

private lemma gratingUnflatten_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h : ℝ) :
    ContDiff ℝ 2 (gratingUnflatten f h) := by
  have heq : gratingUnflatten f h = fun q ↦ (planarCoordCLM 0 q) • Elasticity.planarBasis 0 +
      (f (planarCoordCLM 0 q) + planarCoordCLM 1 q * (h - f (planarCoordCLM 0 q))) •
        Elasticity.planarBasis 1 := by
    ext q i; fin_cases i <;> simp [gratingUnflatten, planarCoordCLM, Elasticity.planarBasis_apply]
  rw [heq]; exact ((planarCoordCLM 0).contDiff.smul contDiff_const).add
    (((hf.comp (planarCoordCLM 0).contDiff).add ((planarCoordCLM 1).contDiff.mul
      (contDiff_const.sub (hf.comp (planarCoordCLM 0).contDiff)))).smul contDiff_const)

private lemma gratingFlatten_contDiff {f : ℝ → ℝ} {h : ℝ} (hf : ContDiff ℝ 2 f)
    (hfh : ∀ x, f x < h) : ContDiff ℝ 2 (gratingFlatten f h) := by
  have heq : gratingFlatten f h = fun p ↦ (planarCoordCLM 0 p) • Elasticity.planarBasis 0 +
      ((planarCoordCLM 1 p - f (planarCoordCLM 0 p)) / (h - f (planarCoordCLM 0 p))) •
        Elasticity.planarBasis 1 := by
    ext p i; fin_cases i <;> simp [gratingFlatten, planarCoordCLM, Elasticity.planarBasis_apply]
  rw [heq]; exact ((planarCoordCLM 0).contDiff.smul contDiff_const).add
    ((((planarCoordCLM 1).contDiff.sub (hf.comp (planarCoordCLM 0).contDiff)).div
      (contDiff_const.sub (hf.comp (planarCoordCLM 0).contDiff))
      fun p ↦ sub_ne_zero.mpr (hfh (p 0)).ne').smul contDiff_const)

private lemma gratingFlatten_gratingUnflatten {f : ℝ → ℝ} {h : ℝ} (hfh : ∀ x, f x < h)
    (q : EuclideanSpace ℝ (Fin 2)) : gratingFlatten f h (gratingUnflatten f h q) = q := by
  apply Elasticity.euclideanRealFinTwo_ext (by simp [gratingFlatten, gratingUnflatten])
  simp only [gratingFlatten, gratingUnflatten, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply]
  field_simp [sub_ne_zero.mpr (hfh (q 0)).ne']; ring

private lemma gratingUnflatten_gratingFlatten {f : ℝ → ℝ} {h : ℝ} (hfh : ∀ x, f x < h)
    (p : EuclideanSpace ℝ (Fin 2)) : gratingUnflatten f h (gratingFlatten f h p) = p := by
  apply Elasticity.euclideanRealFinTwo_ext (by simp [gratingFlatten, gratingUnflatten])
  simp only [gratingFlatten, gratingUnflatten, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply]
  field_simp [sub_ne_zero.mpr (hfh (p 0)).ne']; ring

private lemma mapsTo_gratingUnflatten {f : ℝ → ℝ} {h : ℝ} (hfh : ∀ x, f x < h) (Λ : ℝ) :
    MapsTo (gratingUnflatten f h) (gratingUnitRect Λ) (gratingCell f Λ h) := by
  rintro q ⟨⟨hq0a, hq0b⟩, ⟨hq1a, hq1b⟩⟩
  change 0 < q 0 at hq0a; change q 0 < Λ at hq0b; change 0 < q 1 at hq1a; change q 1 < 1 at hq1b
  have hd : 0 < h - f (q 0) := sub_pos.mpr (hfh (q 0))
  refine ⟨hq0a, hq0b, ?_, ?_⟩ <;> simp only [gratingUnflatten,
    Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
  · linarith [mul_pos hq1a hd]
  · nlinarith

private lemma mapsTo_gratingFlatten {f : ℝ → ℝ} {h : ℝ} (hfh : ∀ x, f x < h) (Λ : ℝ) :
    MapsTo (gratingFlatten f h) (gratingCell f Λ h) (gratingUnitRect Λ) := fun p hp ↦ by
  have hd : 0 < h - f (p 0) := sub_pos.mpr (hfh (p 0))
  refine ⟨⟨hp.1, hp.2.1⟩, div_pos (sub_pos.mpr hp.2.2.1) hd, ?_⟩
  change (p 1 - f (p 0)) / (h - f (p 0)) < 1; rw [div_lt_one hd]; linarith [hp.2.2.2]

private lemma fderiv_gratingUnflatten_det {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (gratingUnflatten f h) q).det = h - f (q 0) := by
  let c0 := planarCoordCLM 0; let c1 := planarCoordCLM 1
  have hc0 : ∀ p, c0 p = p 0 := fun _ ↦ rfl; have hc1 : ∀ p, c1 p = p 1 := fun _ ↦ rfl
  have hf0 : HasFDerivAt (fun p ↦ f (p 0)) ((deriv f (q 0)) • c0) q :=
    (((hf.differentiable (by decide) (q 0)).hasDerivAt.hasFDerivAt).comp q
      c0.hasFDerivAt).congr_fderiv (by ext v; simp [mul_comm])
  let dy : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (deriv f (q 0)) • c0 +
    (c1 q • ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) - (deriv f (q 0)) • c0) + (h - f (q 0)) • c1)
  have hsum : HasFDerivAt (fun p ↦ f (p 0) + p 1 * (h - f (p 0))) dy q :=
    hf0.add (c1.hasFDerivAt.mul ((hasFDerivAt_const (𝕜 := ℝ) h q).sub hf0))
  have heq : gratingUnflatten f h = fun p ↦ c0 p • Elasticity.planarBasis 0 +
      (f (p 0) + p 1 * (h - f (p 0))) • Elasticity.planarBasis 1 := by
    ext p i; fin_cases i <;> simp [gratingUnflatten, Elasticity.planarBasis_apply, hc0]
  have hF : HasFDerivAt (gratingUnflatten f h)
      (c0.smulRight (Elasticity.planarBasis 0) + dy.smulRight (Elasticity.planarBasis 1)) q := by
    rw [heq]; exact (c0.hasFDerivAt.smul_const _).add (hsum.smul_const _)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
  have hb0 : b.toBasis 0 = Elasticity.planarBasis 0 := by
    ext i; fin_cases i <;> simp [b, Elasticity.planarBasis_apply]
  have hb1 : b.toBasis 1 = Elasticity.planarBasis 1 := by
    ext i; fin_cases i <;> simp [b, Elasticity.planarBasis_apply]
  have hrepr : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), b.toBasis.repr v i = v i :=
    fun v i ↦ by rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have hM00 : LinearMap.toMatrix b.toBasis b.toBasis
      (fderiv ℝ (gratingUnflatten f h) q).toLinearMap 0 0 = 1 := by
    rw [LinearMap.toMatrix_apply, hrepr, ContinuousLinearMap.coe_coe, hF.fderiv, hb0]
    simp [dy, hc0, hc1, Elasticity.planarBasis_apply]
  have hM01 : LinearMap.toMatrix b.toBasis b.toBasis
      (fderiv ℝ (gratingUnflatten f h) q).toLinearMap 0 1 = 0 := by
    rw [LinearMap.toMatrix_apply, hrepr, ContinuousLinearMap.coe_coe, hF.fderiv, hb1]
    simp [dy, hc0, hc1, Elasticity.planarBasis_apply]
  have hM11 : LinearMap.toMatrix b.toBasis b.toBasis
      (fderiv ℝ (gratingUnflatten f h) q).toLinearMap 1 1 = h - f (q 0) := by
    rw [LinearMap.toMatrix_apply, hrepr, ContinuousLinearMap.coe_coe, hF.fderiv, hb1]
    simp [dy, hc0, hc1, Elasticity.planarBasis_apply]
  rw [Matrix.det_fin_two, hM00, hM01, hM11]; ring

private lemma isCompactOperator_value_gratingCell {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hfh : ∀ x, f x < h) :
    IsCompactOperator (TauCeti.W1p.value (mu := volume)
      (Omega := gratingCellOpens hf.continuous Λ h) (p := 2)) := by
  let Ω := gratingCellOpens hf.continuous Λ h; let R := gratingUnitRectOpens Λ
  let Φ := gratingUnflatten f h; let Ψ := gratingFlatten f h
  have hΦ_sm : ContDiff ℝ 1 Φ := (gratingUnflatten_contDiff hf h).of_le one_le_two
  have hΨ_sm : ContDiff ℝ 1 Ψ := (gratingFlatten_contDiff hf hfh).of_le one_le_two
  have hinj_Φ : InjOn Φ R := fun _ _ _ _ hq ↦ by
    simpa only [Φ, Ψ, gratingFlatten_gratingUnflatten hfh] using congrArg Ψ hq
  have hinj_Ψ : InjOn Ψ Ω := fun _ _ _ _ hp ↦ by
    simpa only [Φ, Ψ, gratingUnflatten_gratingFlatten hfh] using congrArg Φ hp
  have hmaps_Φ : MapsTo Φ R Ω := mapsTo_gratingUnflatten hfh Λ
  have hmaps_Ψ : MapsTo Ψ Ω R := mapsTo_gratingFlatten hfh Λ
  obtain ⟨cΦ, LΦ, hcΦ, hdet_Φ_cl, hnorm_Φ_cl⟩ :=
    exists_det_bounds_of_isCompact isOpen_univ hΦ_sm.contDiffOn
      (isBounded_gratingUnitRect hΛ).isCompact_closure (subset_univ _) fun q _ ↦ by
        dsimp only [Φ]; rw [fderiv_gratingUnflatten_det hf h q]
        exact sub_ne_zero.mpr (hfh (q 0)).ne'
  have hdet_Ψ_ne : ∀ p ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      (fderiv ℝ Ψ p).det ≠ 0 := fun p _ h0 ↦ by
    have hfcomp := fderiv_comp p (hΦ_sm.differentiable one_ne_zero (Ψ p))
      (hΨ_sm.differentiable one_ne_zero p)
    rw [show Φ ∘ Ψ = id from funext (gratingUnflatten_gratingFlatten hfh), fderiv_id] at hfcomp
    have hmul : ((fderiv ℝ Φ (Ψ p)).toLinearMap.comp (fderiv ℝ Ψ p).toLinearMap).det =
        (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).det :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        L.toLinearMap.det) hfcomp.symm
    rw [LinearMap.det_comp, LinearMap.det_id] at hmul
    change (fderiv ℝ Φ (Ψ p)).det * (fderiv ℝ Ψ p).det = 1 at hmul
    rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  obtain ⟨cΨ, _, hcΨ, hdet_Ψ_cl, _⟩ :=
    exists_det_bounds_of_isCompact isOpen_univ hΨ_sm.contDiffOn
      (isBounded_gratingCell hf.continuous Λ h).isCompact_closure (subset_univ _) hdet_Ψ_ne
  let pullW : TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume R 2 :=
    TauCeti.W1p.compL Φ ENNReal.ofNat_ne_top (hΦ_sm.differentiable one_ne_zero).differentiableOn
      hinj_Φ hmaps_Φ (fun q hq ↦ hnorm_Φ_cl q (subset_closure hq)) hcΦ
      (fun q hq ↦ hdet_Φ_cl q (subset_closure hq))
  have hmap_Ψ := map_restrict_le_smul_restrict_of_differentiableOn volume Ω.isOpen
    (hΨ_sm.differentiable one_ne_zero).differentiableOn hinj_Ψ hmaps_Ψ hcΨ
    (fun p hp ↦ hdet_Ψ_cl p (subset_closure hp))
  have hmΨ : AEMeasurable Ψ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hΨ_sm.continuous.aemeasurable
  have hacΨ := Measure.absolutelyContinuous_of_le_smul hmap_Ψ
  have hmem_push : ∀ v : Lp ℝ 2 (volume.restrict (R : Set (EuclideanSpace ℝ (Fin 2)))),
      MemLp (fun p ↦ v (Ψ p)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun v ↦ (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr <|
      (eLpNorm_comp_le_of_map_le_smul hmΨ hmap_Ψ 2).trans_lt <|
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcΨ).ne')) (Lp.eLpNorm_lt_top v)
  let pushLp : Lp ℝ 2 (volume.restrict (R : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    LinearMap.mkContinuous
      { toFun v := (hmem_push v).toLp _
        map_add' v₁ v₂ := by
          rw [← MemLp.toLp_add]
          exact MemLp.toLp_congr _ _ (ae_comp_of_map_absolutelyContinuous hmΨ hacΨ
            (Lp.coeFn_add v₁ v₂))
        map_smul' a v := by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          exact MemLp.toLp_congr _ _ (ae_comp_of_map_absolutelyContinuous hmΨ hacΨ
            (Lp.coeFn_smul a v)) }
      ((((ENNReal.ofReal cΨ)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal)
      (fun v ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
            (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcΨ).ne')) (Lp.eLpNorm_ne_top v))
          (eLpNorm_comp_le_of_map_le_smul hmΨ hmap_Ψ 2))
  have hfac : TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2) =
      pushLp.comp ((TauCeti.W1p.value (mu := volume) (Omega := R) (p := 2)).comp pullW) := by
    ext1 u; refine Lp.ext ?_
    simp only [ContinuousLinearMap.comp_apply]
    filter_upwards [(hmem_push (TauCeti.W1p.value (pullW u))).coeFn_toLp,
      ae_comp_of_map_absolutelyContinuous hmΨ hacΨ (TauCeti.W1p.value_compL_ae Φ
        ENNReal.ofNat_ne_top (hΦ_sm.differentiable one_ne_zero).differentiableOn
        hinj_Φ hmaps_Φ (fun q hq ↦ hnorm_Φ_cl q (subset_closure hq)) hcΦ
        (fun q hq ↦ hdet_Φ_cl q (subset_closure hq)) u)] with p h1 h2
    change TauCeti.W1p.value u p =
      ((hmem_push (TauCeti.W1p.value (pullW u))).toLp _ : _ → ℝ) p
    rw [h1, h2]; dsimp only [Φ, Ψ]; rw [gratingUnflatten_gratingFlatten hfh]
  rw [hfac]
  exact ((isCompactOperator_value_gratingUnitRect hΛ).comp_clm pullW).clm_comp pushLp

private lemma isCompactOperator_toLp_gratingCell {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hfh : ∀ x, f x < h) :
    IsCompactOperator (MagneticSchrodinger.ComplexW12.toLp (μ := volume)
      (Ω := gratingCellOpens hf.continuous Λ h)) := by
  let Ω := gratingCellOpens hf.continuous Λ h
  have hK_real := isCompactOperator_value_gratingCell hΛ hf hfh
  let mulI : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).toLinearMap.mkContinuous ‖Complex.I‖ (by simp)
  let iRe := Complex.ofRealCLM.compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
  let iIm := (mulI.compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).comp iRe
  let toLpR := (iRe.comp ((TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2)).comp
      MagneticSchrodinger.ComplexW12.rePart)) +
    (iIm.comp ((TauCeti.W1p.value (mu := volume) (Omega := Ω) (p := 2)).comp
      MagneticSchrodinger.ComplexW12.imPart))
  have h_eq : (MagneticSchrodinger.ComplexW12.toLp (μ := volume) (Ω := Ω) :
      MagneticSchrodinger.ComplexW12 volume Ω → _) = toLpR := by
    ext1 u; apply Lp.ext
    filter_upwards [MagneticSchrodinger.ComplexW12.toLp_apply_ae u,
      Lp.coeFn_add (iRe (TauCeti.W1p.value (MagneticSchrodinger.ComplexW12.rePart u)))
        (iIm (TauCeti.W1p.value (MagneticSchrodinger.ComplexW12.imPart u))),
      Complex.ofRealCLM.coeFn_compLpL
        (TauCeti.W1p.value (MagneticSchrodinger.ComplexW12.rePart u)),
      mulI.coeFn_compLpL (iRe (TauCeti.W1p.value (MagneticSchrodinger.ComplexW12.imPart u))),
      Complex.ofRealCLM.coeFn_compLpL
        (TauCeti.W1p.value (MagneticSchrodinger.ComplexW12.imPart u))]
      with p h1 hadd hre him1 him2
    change (MagneticSchrodinger.ComplexW12.toLp u : _ → ℂ) p = (toLpR u : _ → ℂ) p
    simp only [toLpR, add_apply, ContinuousLinearMap.comp_apply]
    rw [h1, hadd, Pi.add_apply]
    dsimp only [iRe, iIm, ContinuousLinearMap.comp_apply] at hre him1 him2 ⊢
    rw [hre, him1, him2]; rfl
  change IsCompactOperator (MagneticSchrodinger.ComplexW12.toLp (μ := volume) (Ω := Ω) :
    MagneticSchrodinger.ComplexW12 volume Ω → _)
  rw [h_eq]
  exact ((hK_real.comp_clm MagneticSchrodinger.ComplexW12.rePart).clm_comp iRe).add
    ((hK_real.comp_clm MagneticSchrodinger.ComplexW12.imPart).clm_comp iIm)

/-- **Compactness of the `L²` value inclusion `gratingValL`**: for `Λ > 0` and a `C²` profile
`f < h`, the Sobolev value inclusion `QuasiPeriodicGratingH1 →L[ℂ] L²(Ω_h; ℂ)` is compact. -/
theorem isCompactOperator_gratingValL {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hfh : ∀ x, f x < h) (α : ℝ) :
    IsCompactOperator (gratingValL hf.continuous Λ h α) := by
  rw [gratingValL_def]
  exact (isCompactOperator_toLp_gratingCell hΛ hf hfh).comp_clm
    (quasiPeriodicGratingH1Submodule hf.continuous Λ h α).subtypeL

end PeriodicGrating

end
