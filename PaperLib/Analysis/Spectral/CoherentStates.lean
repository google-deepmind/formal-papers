/-
Copyright (c) 2026 Formal Papers Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Project
-/
module

public import PaperLib.Analysis.LiebThirring.SpinDensityMatrix
public import PaperLib.Analysis.PotentialTheory.NewtonShell
public import PaperLib.Analysis.Fourier.BochnerPlancherel

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.Fourier.TranslationInvariant
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

/-!
# Coherent States, Husimi Symbols, and Berezin–Lieb Non-Idempotency Bounds

This module develops Weyl–Heisenberg coherent states on an arbitrary finite-dimensional real inner
product space $E$ of dimension $d = \dim_{\mathbb{R}} E$ constructed from a general real window
function $g \in L^2(E; \mathbb{R})$ (and $g \in W^{1,2}(E; \mathbb{R})$ for kinetic localization),
together with the explicit three-dimensional $C_c^1$ radial-window specialization
`PaperLib.PotentialTheory.scaledRadialWindow ℓ`:

1. **Coherent-state phase-space identities**: joint $L^2$-continuity of $(x, p) \mapsto
   \phi_{g, x, p}$, the Bochner–Plancherel formula, resolution of the identity
   $(2\pi)^{-d} \iint |\langle \phi_{g, x, p}, \psi\rangle|^2\,dx\,dp = \|g\|_2^2 \|\psi\|_2^2$,
   and the kinetic energy localization identity for $g \in W^{1,2}(E; \mathbb{R})$:
   $$(2\pi)^{-d} \iint \|p\|^2 |\langle \phi_{g, x, p}, \psi\rangle|^2\,dx\,dp
     = \|g\|_2^2 \int \|\xi\|^2 |\hat{\psi}(\xi)|^2\,d\xi
       + \Bigl(\int_E \|\nabla g(x)\|^2\,dx\Bigr) \|\psi\|_2^2.$$
2. **Husimi symbols and Berezin–Lieb non-idempotency bounds**: for any single-spin density matrix
   $0 \le \gamma \le 1$ with finite trace and normalized window $\|g\|_2 = 1$, the Husimi symbol
   $m_{g, \gamma}(x, p) = \mathrm{Re}\langle \phi_{g, x, p}, \gamma \phi_{g, x, p}\rangle$
   satisfies $m_{g, \gamma} \in [0, 1]$, $(2\pi)^{-d} \int_p m_{g, \gamma} =
   \rho_\gamma * g(-\cdot)^2$ a.e., exact kinetic energy localization with constant
   $\frac{1}{2} \int_E \|\nabla g\|^2$, and the Berezin–Lieb non-idempotency bound
   $\mathrm{Tr}(\gamma(1-\gamma)) \le (2\pi)^{-d} \iint m_{g, \gamma}(1 - m_{g, \gamma})$.

All results are proved under standard Lean axioms.

## References

* F. A. Berezin, *Covariant and contravariant symbols of operators*, Math. USSR Izv. 6 (1972),
  1117–1151, DOI: `10.1070/IM1972v006n05ABEH001913`.
* E. H. Lieb, *Thomas–Fermi and related theories of atoms and molecules*, Rev. Mod. Phys. 53
  (1981), 603–641, Section V, DOI: `10.1103/RevModPhys.53.603`.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, AMS, 2001,
  Chapter 12, ISBN `978-0-8218-2783-3`.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace Real ComplexConjugate SchwartzMap
open MeasureTheory Metric Set Filter Topology TopologicalSpace
open LiebThirring

namespace PaperLib.Spectral

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ### Private Helpers -/

private lemma re_inner_self_eq_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma enorm_inner_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x y : H) : ‖⟪x, y⟫_ℂ‖ₑ = ‖⟪y, x⟫_ℂ‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]

private lemma enorm_sq_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E] (x : E) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma integral_norm_sq_eq_norm_sq_lp {𝕜 : Type*} [RCLike 𝕜] {α : Type*}
    [MeasurableSpace α] {μ : Measure α} (f : Lp 𝕜 2 μ) : ∫ x : α, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) f, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (inner_self_eq_norm_sq (𝕜 := 𝕜) (f x)).symm)

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq {𝕜 : Type*} [RCLike 𝕜] {α : Type*}
    [MeasurableSpace α] {μ : Measure α} (f : Lp 𝕜 2 μ) :
    ∫⁻ x : α, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← integral_norm_sq_eq_norm_sq_lp f, ofReal_integral_eq_lintegral_ofReal
    (Lp.memLp f).norm.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun x ↦ enorm_sq_eq_ofReal_norm_sq (f x)

private lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t

private lemma norm_exp_neg_I_mul_real (t : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
  rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-t)

private lemma star_exp_I_mul_real (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-Complex.I * (t : ℂ)) := by
  rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma memLp_two_of_lintegral_enorm_sq_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : AEStronglyMeasurable f μ)
    (hfin : (∫⁻ y : α, ‖f y‖ₑ ^ 2 ∂μ) < ∞) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hf).mpr ⟨hf.norm.pow 2, by
    simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
      ← enorm_sq_eq_ofReal_norm_sq] using hfin⟩

section WindowSpaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_sub_left_eq_self' (f : E → ℝ≥0∞) (a : E) :
    ∫⁻ x : E, f (a - x) = ∫⁻ u : E, f u :=
  calc ∫⁻ x : E, f (a - x)
      = ∫⁻ x : E, f (-x - (-a)) := lintegral_congr fun x ↦ by simp [sub_eq_add_neg, add_comm]
    _ = ∫⁻ u : E, f (u - (-a)) :=
        MeasureTheory.lintegral_neg_eq_self (μ := volume) (fun u : E ↦ f (u - (-a)))
    _ = ∫⁻ u : E, f u := MeasureTheory.lintegral_sub_right_eq_self f (-a)

private lemma volume_restrict_top :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma memLp_of_restrict_top {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : MemLp f 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) :
    MemLp f 2 (volume : Measure E) := by rwa [volume_restrict_top] at hf

private lemma ae_of_restrict_top {P : E → Prop}
    (h : ∀ᵐ x ∂(volume : Measure E).restrict ((⊤ : Opens E) : Set E), P x) :
    ∀ᵐ x ∂(volume : Measure E), P x := by rwa [volume_restrict_top] at h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma c2pi_dim_mul_inv :
    (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
      ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ 2 = 1 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
  norm_num

/-- The Bochner–Plancherel Fourier transform of an integrable function on `E` is continuous. -/
theorem continuous_bochnerFourier {f : E → ℂ}
    (hf : Integrable f volume) : Continuous (bochnerFourier f) := by
  have heq : bochnerFourier f = fun ξ ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E) f
          ((2 * Real.pi)⁻¹ • ξ) := by
    ext ξ; exact bochnerFourier_eq_smul_fourier f ξ
  rw [heq]
  have hinner : Continuous fun p : E × E ↦ (innerₗ E p.1) p.2 := continuous_inner
  have hfc : Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E) f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hinner hf
  exact (hfc.comp (continuous_id.const_smul ((2 * Real.pi)⁻¹ : ℝ))).const_smul
    (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ))

/-- Canonical `ℝ`-linear isometric embedding of `L²(E; ℝ)` into `L²(E; ℂ)`. -/
def ofRealLp :
    Lp ℝ 2 (volume : Measure E) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure E) where
  toLinearMap := (Complex.ofRealCLM.compLpL 2 (volume : Measure E)).toLinearMap
  norm_map' g := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖Complex.ofRealCLM.compLpL 2 (volume : Measure E) g‖ ^ 2 = ‖g‖ ^ 2
    rw [← integral_norm_sq_eq_norm_sq_lp, ← integral_norm_sq_eq_norm_sq_lp]
    refine integral_congr_ae ((Complex.ofRealCLM.coeFn_compLpL g).mono fun x hx ↦ ?_)
    dsimp only; rw [hx]; simp [Complex.norm_real]

/-- Almost-everywhere evaluation of `ofRealLp g`. -/
theorem coeFn_ofRealLp (g : Lp ℝ 2 (volume : Measure E)) :
    (ofRealLp g : E → ℂ) =ᵐ[volume] fun x ↦ (g x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL g

/-- `ofRealLp` preserves the `L²` norm. -/
theorem norm_ofRealLp (g : Lp ℝ 2 (volume : Measure E)) : ‖ofRealLp g‖ = ‖g‖ :=
  ofRealLp.norm_map g

private def lpRealRestrictTop :
    Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure E) where
  toFun f := (memLp_of_restrict_top (Lp.memLp f)).toLp f
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [(memLp_of_restrict_top (Lp.memLp (f₁ + f₂))).coeFn_toLp,
      (memLp_of_restrict_top (Lp.memLp f₁)).coeFn_toLp,
      (memLp_of_restrict_top (Lp.memLp f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_of_restrict_top (Lp.memLp f₁)).toLp f₁)
        ((memLp_of_restrict_top (Lp.memLp f₂)).toLp f₂),
      ae_of_restrict_top (Lp.coeFn_add f₁ f₂)] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(memLp_of_restrict_top (Lp.memLp (c • f))).coeFn_toLp,
      (memLp_of_restrict_top (Lp.memLp f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_of_restrict_top (Lp.memLp f)).toLp f),
      ae_of_restrict_top (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply]
  norm_map' f := by
    change ‖(memLp_of_restrict_top (Lp.memLp f)).toLp f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_of_restrict_top (Lp.memLp f)).coeFn_toLp]
    exact congrArg (fun μ ↦ (eLpNorm (f : E → ℝ) 2 μ).toReal) volume_restrict_top.symm

/-- Canonical `ℝ`-linear embedding of `W^{1,2}(E; ℝ)` into `L²(E; ℝ)`. -/
def w12RealToL2 :
    TauCeti.W1p (volume : Measure E) ⊤ 2 →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  lpRealRestrictTop.toContinuousLinearMap.comp TauCeti.W1p.value

/-- Almost-everywhere agreement of `w12RealToL2 u` with `TauCeti.W1p.value u`. -/
theorem w12RealToL2_apply_ae (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    (w12RealToL2 u : E → ℝ) =ᵐ[volume] TauCeti.W1p.value u :=
  (memLp_of_restrict_top (Lp.memLp (TauCeti.W1p.value u))).coeFn_toLp

/-- Embedding `w12RealToL2 u` into `L²(E; ℂ)` agrees with `LiebThirring.w12ToL2 (mk u 0)`. -/
theorem ofRealLp_w12RealToL2 (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    ofRealLp (w12RealToL2 u) = LiebThirring.w12ToL2 (TauCeti.W12Complex.mk u 0) := by
  let uc := TauCeti.W12Complex.mk u 0
  have hz_ae : (TauCeti.W1p.value (0 : TauCeti.W1p (volume : Measure E) ⊤ 2) : E → ℝ) =ᵐ[volume]
      0 := ae_of_restrict_top TauCeti.W1p.value_zero_ae
  apply Lp.ext
  filter_upwards [coeFn_ofRealLp (w12RealToL2 u), w12RealToL2_apply_ae u,
    LiebThirring.w12ToL2_apply_ae uc, ae_of_restrict_top (TauCeti.W12Complex.value_apply_ae uc),
    hz_ae] with y h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk, h5, Pi.zero_apply]
  simp

/-- The Dirichlet energy of `TauCeti.W12Complex.mk u 0` equals `∫ x, ‖∇ u x‖²`. -/
theorem dirichletEnergy_mk_zero (u : TauCeti.W1p (volume : Measure E) ⊤ 2) :
    LiebThirring.dirichletEnergy (TauCeti.W12Complex.mk u 0) =
      ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  have hg := TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
  nth_rw 1 [Opens.coe_top, setIntegral_univ] at hg
  rw [LiebThirring.dirichletEnergy_def, TauCeti.W12Complex.gradRe_def,
    TauCeti.W12Complex.gradIm_def, TauCeti.W12Complex.re_mk, TauCeti.W12Complex.im_mk,
    map_zero, norm_zero, zero_pow (by decide), add_zero, hg]

/-- Conjugate symmetry of the Bochner–Plancherel transform of a real `L²` function:
`‖(𝓕_B g) (-q)‖ = ‖(𝓕_B g) q‖` almost everywhere. -/
theorem norm_bochnerPlancherel_ofRealLp_neg_ae (g : Lp ℝ 2 (volume : Measure E)) :
    (fun q : E ↦ ‖(Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g) : E → ℂ) (-q)‖) =ᵐ[volume]
      fun q : E ↦ ‖(Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g) : E → ℂ) q‖ := by
  let R := Lp.dilateLinearIsometryEquiv E ℂ (-1 : ℝ) (by norm_num)
  let S : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) := fun f ↦ star f
  have hS_cont : Continuous S := Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun h hh ↦ by
    rw [dist_eq_norm] at hh ⊢; change ‖star h - star f‖ < ε; rw [← star_sub, norm_star]; exact hh⟩
  have heq : R (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g)) =
      S (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g)) := by
    refine DenseRange.induction_on (p := fun w ↦
        R (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp w)) =
          S (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp w)))
      (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top) g
      (isClosed_eq
        (R.continuous.comp ((Lp.bochnerPlancherelEquiv E ℂ).continuous.comp ofRealLp.continuous))
        (hS_cont.comp ((Lp.bochnerPlancherelEquiv E ℂ).continuous.comp ofRealLp.continuous)))
      fun φ ↦ ?_
    rw [SchwartzMap.toLpCLM_apply]
    let φc : E → ℂ := fun x ↦ (φ x : ℂ)
    have hφ_int : Integrable φc volume := φ.integrable.ofReal
    have hφ_mem : MemLp φc 2 volume :=
      (φ.memLp 2 (by simp) volume).mono
        (Complex.continuous_ofReal.comp φ.continuous).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by dsimp only [φc]; rw [Complex.norm_real])
    rw [show ofRealLp (φ.toLp 2 volume) = hφ_mem.toLp φc from Lp.ext <| by
      filter_upwards [coeFn_ofRealLp (φ.toLp 2 volume), φ.coeFn_toLp (p := 2) (by simp) volume,
        hφ_mem.coeFn_toLp] with x h1 h2 h3; rw [h1, h2, h3]]
    have hbf_neg (q : E) : bochnerFourier φc (-q) = star (bochnerFourier φc q) := by
      rw [bochnerFourier_apply, bochnerFourier_apply, star_smul, star_trivial,
        Complex.star_def, ← integral_conj]
      refine congrArg _ (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
      dsimp only [φc]
      simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
        Complex.conj_I, inner_neg_right]
      congr 2; push_cast; ring
    apply Lp.ext
    have hF_ae := hφ_int.coeFn_bochnerPlancherelEquiv_toLp hφ_mem
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (E := E) (H := ℂ) (-1 : ℝ) (by norm_num)
        (Lp.bochnerPlancherelEquiv E ℂ (hφ_mem.toLp φc)),
      Lp.coeFn_star (Lp.bochnerPlancherelEquiv E ℂ (hφ_mem.toLp φc)), hF_ae,
      (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp hF_ae]
      with q hR hS hF hFn
    simp only [Function.comp_apply, Pi.star_apply, abs_neg, abs_one, Real.one_rpow, one_smul,
      neg_smul] at hR hS hF hFn ⊢
    rw [hR, hS, hFn, hF, hbf_neg q]
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (E := E) (H := ℂ) (-1 : ℝ) (by norm_num)
      (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g)),
    Lp.coeFn_star (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g)),
    show (R (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g)) : E → ℂ) =ᵐ[volume]
      (S (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g)) : E → ℂ) by rw [heq]] with q hR hS hE
  simp only [abs_neg, abs_one, Real.one_rpow, one_smul, neg_smul, Pi.star_apply] at hR hS
  rw [show (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g) : E → ℂ) (-q) =
    star ((Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g) : E → ℂ) q) by rw [← hR, hE, hS], norm_star]

/-- Shifted momentum-weighted Fourier energy of a real `W^{1,2}` window `u`:
`∫⁻ p, ‖p‖² |û(ξ - p)|² = ‖ξ‖² ‖u‖₂² + ∫ x, ‖∇ u x‖²`. -/
theorem lintegral_norm_sq_mul_bochnerPlancherel_shift
    (u : TauCeti.W1p (volume : Measure E) ⊤ 2) (ξ : E) :
    ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) *
        ‖(Lp.bochnerPlancherelEquiv E ℂ (ofRealLp (w12RealToL2 u)) : E → ℂ) (ξ - p)‖ₑ ^ 2 =
      ENNReal.ofReal (‖ξ‖ ^ 2 * ‖w12RealToL2 u‖ ^ 2 +
        ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) := by
  let gHatLp := Lp.bochnerPlancherelEquiv E ℂ (ofRealLp (w12RealToL2 u))
  let gHat : E → ℂ := gHatLp
  have hgHat_neg : (fun q : E ↦ ‖gHat (-q)‖ ^ 2) =ᵐ[volume] fun q : E ↦ ‖gHat q‖ ^ 2 :=
    (norm_bochnerPlancherel_ofRealLp_neg_ae (w12RealToL2 u)).mono fun q hq ↦ by
      dsimp only [gHat, gHatLp] at hq ⊢; rw [hq]
  have hg0_int : Integrable (fun q : E ↦ ‖gHat q‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable gHatLp)).mp (Lp.memLp gHatLp)
  have hg0_val : ∫ q : E, ‖gHat q‖ ^ 2 = ‖w12RealToL2 u‖ ^ 2 := by
    rw [integral_norm_sq_eq_norm_sq_lp gHatLp, (Lp.bochnerPlancherelEquiv E ℂ).norm_map,
      norm_ofRealLp]
  have hg2_int : Integrable (fun q : E ↦ ‖q‖ ^ 2 * ‖gHat q‖ ^ 2) volume := by
    simpa only [gHat, gHatLp, ofRealLp_w12RealToL2] using
      LiebThirring.integrable_norm_sq_mul_bochnerPlancherel (TauCeti.W12Complex.mk u 0)
  have hg2_val : ∫ q : E, ‖q‖ ^ 2 * ‖gHat q‖ ^ 2 = ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
    have h1 := LiebThirring.integral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy
      (TauCeti.W12Complex.mk u 0)
    rwa [dirichletEnergy_mk_zero, ← ofRealLp_w12RealToL2] at h1
  have hsub : ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) * ‖gHat (ξ - p)‖ₑ ^ 2 =
      ∫⁻ q : E, ENNReal.ofReal (‖ξ + q‖ ^ 2) * ‖gHat q‖ₑ ^ 2 := by
    rw [← MeasureTheory.lintegral_add_left_eq_self (μ := (volume : Measure E))
      (fun q : E ↦ ENNReal.ofReal (‖q‖ ^ 2) * ‖gHat (ξ - q)‖ₑ ^ 2) ξ]
    refine lintegral_congr_ae (hgHat_neg.mono fun q hq ↦ ?_)
    dsimp only at hq ⊢
    rw [show ξ - (ξ + q) = -q by abel, enorm_sq_eq_ofReal_norm_sq (gHat (-q)), hq,
      ← enorm_sq_eq_ofReal_norm_sq (gHat q)]
  rw [hsub]
  have hcross_int : Integrable (fun q : E ↦ (2 * ⟪ξ, q⟫_ℝ) * ‖gHat q‖ ^ 2) volume := by
    refine ((hg0_int.add hg2_int).const_mul (2 * ‖ξ‖)).mono'
      (((continuous_const.mul (continuous_const.inner continuous_id)).aestronglyMeasurable).mul
        hg0_int.aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg ‖gHat q‖)]
    dsimp only [Pi.add_apply]
    have hq_le : ‖q‖ ≤ 1 + ‖q‖ ^ 2 := by nlinarith [norm_nonneg q, sq_nonneg (‖q‖ - 1)]
    have hbd : |⟪ξ, q⟫_ℝ| ≤ ‖ξ‖ * (1 + ‖q‖ ^ 2) :=
      (abs_real_inner_le_norm ξ q).trans (mul_le_mul_of_nonneg_left hq_le (norm_nonneg ξ))
    calc 2 * |⟪ξ, q⟫_ℝ| * ‖gHat q‖ ^ 2
        ≤ 2 * (‖ξ‖ * (1 + ‖q‖ ^ 2)) * ‖gHat q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (by norm_num)) (sq_nonneg _)
      _ = 2 * ‖ξ‖ * (‖gHat q‖ ^ 2 + ‖q‖ ^ 2 * ‖gHat q‖ ^ 2) := by ring
  have hcross_zero : ∫ q : E, (2 * ⟪ξ, q⟫_ℝ) * ‖gHat q‖ ^ 2 = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self (μ := (volume : Measure E))
      (fun q : E ↦ (2 * ⟪ξ, q⟫_ℝ) * ‖gHat q‖ ^ 2)
    have hodd : (fun q : E ↦ (2 * ⟪ξ, -q⟫_ℝ) * ‖gHat (-q)‖ ^ 2) =ᵐ[volume]
        fun q ↦ -((2 * ⟪ξ, q⟫_ℝ) * ‖gHat q‖ ^ 2) :=
      hgHat_neg.mono fun q hq ↦ by dsimp only at hq ⊢; rw [inner_neg_right, hq]; ring
    rw [integral_congr_ae hodd, integral_neg] at hneg; linarith
  have hexp : (fun q : E ↦ ‖ξ + q‖ ^ 2 * ‖gHat q‖ ^ 2) =
      fun q ↦ (‖ξ‖ ^ 2 * ‖gHat q‖ ^ 2 + (2 * ⟪ξ, q⟫_ℝ) * ‖gHat q‖ ^ 2) +
        ‖q‖ ^ 2 * ‖gHat q‖ ^ 2 := funext fun q ↦ by rw [norm_add_sq_real]; ring
  have hadd1 := integral_add (hg0_int.const_mul (‖ξ‖ ^ 2)) hcross_int
  have hadd2 := integral_add ((hg0_int.const_mul (‖ξ‖ ^ 2)).add hcross_int) hg2_int
  dsimp only [Pi.add_apply] at hadd1 hadd2
  have htot_eq : ∫ q : E, ‖ξ + q‖ ^ 2 * ‖gHat q‖ ^ 2 =
      ‖ξ‖ ^ 2 * ‖w12RealToL2 u‖ ^ 2 + ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
    rw [hexp, hadd2, hadd1, integral_const_mul, hg0_val, hcross_zero, hg2_val]; ring
  rw [← htot_eq, ofReal_integral_eq_lintegral_ofReal
    (hexp ▸ ((hg0_int.const_mul _).add hcross_int).add hg2_int)
    (ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact lintegral_congr fun q ↦ by
    rw [ENNReal.ofReal_mul (sq_nonneg _), enorm_sq_eq_ofReal_norm_sq (gHat q)]

end WindowSpaces

/-! ### Coherent States -/

section CoherentState

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise coherent state $\phi_{g, x, p}(y) = e^{i\langle y, p\rangle} g(y - x)$. -/
def coherentStateFun (g : E → ℝ) (x p y : E) : ℂ :=
  Complex.exp (Complex.I * (⟪y, p⟫_ℝ : ℂ)) * (g (y - x) : ℂ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `coherentStateFun`. -/
theorem coherentStateFun_def (g : E → ℝ) (x p y : E) :
    coherentStateFun g x p y =
      Complex.exp (Complex.I * (⟪y, p⟫_ℝ : ℂ)) * (g (y - x) : ℂ) := by
  unfold coherentStateFun; rfl

private lemma memLp_coherentStateFun (g : Lp ℝ 2 (volume : Measure E)) (x p : E) :
    MemLp (coherentStateFun g x p) 2 volume := by
  have hc : MemLp (fun y : E ↦ (g (y - x) : ℂ)) 2 volume :=
    (Complex.ofRealCLM.comp_memLp g).comp_measurePreserving (measurePreserving_sub_right volume x)
  have hexp : Continuous fun y : E ↦ Complex.exp (Complex.I * (⟪y, p⟫_ℝ : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hcas : AEStronglyMeasurable (fun y : E ↦ (g (y - x) : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume x).quasiMeasurePreserving)
  exact hc.mono (hexp.aestronglyMeasurable.mul hcas) (ae_of_all _ fun y ↦ by
    simp only [coherentStateFun, norm_mul, norm_exp_I_mul_real, one_mul, le_refl])

/-- The $L^2$ coherent state $\phi_{g, x, p} \in L^2(E; \mathbb{C})$ generated by a real window
$g \in L^2(E; \mathbb{R})$. -/
def coherentState (g : Lp ℝ 2 (volume : Measure E)) (x p : E) :
    Lp ℂ 2 (volume : Measure E) :=
  (memLp_coherentStateFun g x p).toLp (coherentStateFun g x p)

/-- Almost-everywhere representative of `coherentState g x p`. -/
theorem coherentState_ae (g : Lp ℝ 2 (volume : Measure E)) (x p : E) :
    (coherentState g x p : E → ℂ) =ᵐ[volume] coherentStateFun g x p :=
  (memLp_coherentStateFun g x p).coeFn_toLp

private lemma coherentState_eq_modulate_translate
    (g : Lp ℝ 2 (volume : Measure E)) (x p : E) :
    coherentState g x p =
      Lp.multiplicationOperator (PaperLib.MeasureTheory.Lp.fourierModSymbol E p)
        (PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (-x) (ofRealLp g)) := by
  apply Lp.ext
  have hqmp := (measurePreserving_add_right (volume : Measure E) (-x)).quasiMeasurePreserving
  filter_upwards [coherentState_ae g x p,
    Lp.multiplicationOperator_ae (PaperLib.MeasureTheory.Lp.fourierModSymbol E p)
      (PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (-x) (ofRealLp g)),
    PaperLib.MeasureTheory.Lp.coeFn_fourierModSymbol p,
    PaperLib.MeasureTheory.Lp.coeFn_translateEquiv (-x) (ofRealLp g),
    hqmp.ae_eq_comp (coeFn_ofRealLp g)] with y h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h4 h5
  rw [h1, h2, h3, h4, h5]
  simp only [coherentStateFun_def, sub_eq_add_neg, real_inner_comm p y]; ring_nf

private lemma coherentState_sub (g₁ g₂ : Lp ℝ 2 (volume : Measure E)) (x p : E) :
    coherentState (g₁ - g₂) x p = coherentState g₁ x p - coherentState g₂ x p := by
  rw [coherentState_eq_modulate_translate, coherentState_eq_modulate_translate,
    coherentState_eq_modulate_translate, map_sub, map_sub, map_sub]

/-- Norm identity `‖coherentState g x p‖ = ‖g‖`. -/
theorem norm_coherentState (g : Lp ℝ 2 (volume : Measure E)) (x p : E) :
    ‖coherentState g x p‖ = ‖g‖ := by
  have hsq : ‖coherentState g x p‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [← integral_norm_sq_eq_norm_sq_lp, ← integral_norm_sq_eq_norm_sq_lp (𝕜 := ℝ),
      integral_congr_ae (show (fun y : E ↦ ‖(coherentState g x p : E → ℂ) y‖ ^ 2) =ᵐ[volume]
          fun y ↦ ‖(g : E → ℝ) (y - x)‖ ^ 2 from (coherentState_ae g x p).mono fun y hy ↦ by
        dsimp only; rw [hy, coherentStateFun_def, norm_mul, norm_exp_I_mul_real, one_mul,
          Complex.norm_real]),
      MeasureTheory.integral_sub_right_eq_self (fun y : E ↦ ‖g y‖ ^ 2) x]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For a normalized window `‖g‖ = 1`, every coherent state has unit $L^2$ norm. -/
theorem norm_coherentState_eq_one {g : Lp ℝ 2 (volume : Measure E)} (hg : ‖g‖ = 1) (x p : E) :
    ‖coherentState g x p‖ = 1 := by
  rw [norm_coherentState, hg]

private lemma bochnerPlancherelEquiv_mul_fourierModSymbol
    (p : E) (f : Lp ℂ 2 (volume : Measure E)) :
    Lp.bochnerPlancherelEquiv E ℂ
        (Lp.multiplicationOperator (PaperLib.MeasureTheory.Lp.fourierModSymbol E p) f) =
      PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (-p) (Lp.bochnerPlancherelEquiv E ℂ f) := by
  refine DenseRange.induction_on (p := fun u ↦
      Lp.bochnerPlancherelEquiv E ℂ
          (Lp.multiplicationOperator (PaperLib.MeasureTheory.Lp.fourierModSymbol E p) u) =
        PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (-p) (Lp.bochnerPlancherelEquiv E ℂ u))
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq
      ((Lp.bochnerPlancherelEquiv E ℂ).continuous.comp
        (Lp.multiplicationOperator (PaperLib.MeasureTheory.Lp.fourierModSymbol E p)).continuous)
      ((PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (-p)).continuous.comp
        (Lp.bochnerPlancherelEquiv E ℂ).continuous))
    fun φ ↦ ?_
  rw [SchwartzMap.toLpCLM_apply]
  let φp : E → ℂ := fun y ↦ Complex.exp ((⟪p, y⟫_ℝ : ℂ) * Complex.I) * φ y
  have hφ_int : Integrable (φ : E → ℂ) volume := φ.integrable
  have hφ_mem : MemLp (φ : E → ℂ) 2 volume := φ.memLp 2 (by simp) volume
  have hexp : Continuous fun y : E ↦ Complex.exp ((⟪p, y⟫_ℝ : ℂ) * Complex.I) := by fun_prop
  have hφp_int : Integrable φp volume := hφ_int.mono
    (hexp.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by dsimp only [φp]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hφp_mem : MemLp φp 2 volume := hφ_mem.mono
    (hexp.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by dsimp only [φp]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hto : φ.toLp 2 = hφ_mem.toLp (φ : E → ℂ) :=
    Lp.ext ((φ.coeFn_toLp (p := 2) (by simp) volume).trans hφ_mem.coeFn_toLp.symm)
  have hmul_eq : Lp.multiplicationOperator (PaperLib.MeasureTheory.Lp.fourierModSymbol E p)
      (φ.toLp 2) = hφp_mem.toLp φp := Lp.ext <| by
    filter_upwards [Lp.multiplicationOperator_ae (PaperLib.MeasureTheory.Lp.fourierModSymbol E p)
        (φ.toLp 2), PaperLib.MeasureTheory.Lp.coeFn_fourierModSymbol p,
      φ.coeFn_toLp (p := 2) (by simp) volume, hφp_mem.coeFn_toLp] with y h1 h2 h3 h4
    rw [h1, h2, h3, h4]; dsimp only [φp]; rw [smul_eq_mul]
  rw [hmul_eq, hto]
  apply Lp.ext
  have hqmp := (measurePreserving_add_right (volume : Measure E) (-p)).quasiMeasurePreserving
  filter_upwards [hφp_int.coeFn_bochnerPlancherelEquiv_toLp hφp_mem,
    PaperLib.MeasureTheory.Lp.coeFn_translateEquiv (-p)
      (Lp.bochnerPlancherelEquiv E ℂ (hφ_mem.toLp (φ : E → ℂ))),
    hqmp.ae_eq_comp (hφ_int.coeFn_bochnerPlancherelEquiv_toLp hφ_mem)] with ξ h1 h2 h3
  simp only [Function.comp_apply] at h2 h3
  rw [h1, h2, h3, bochnerFourier_apply, bochnerFourier_apply]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  dsimp only [φp]; rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 1; rw [show Complex.exp (-↑⟪y, ξ⟫_ℝ * Complex.I + ↑⟪p, y⟫_ℝ * Complex.I) =
    Complex.exp (-↑⟪y, ξ + -p⟫_ℝ * Complex.I) by
      congr 1; have hpy : ⟪p, y⟫_ℝ = ⟪y, p⟫_ℝ := real_inner_comm _ _
      rw [hpy, inner_add_right, inner_neg_right]; push_cast; ring]

/-- Fourier transform of a coherent state:
$\widehat{\phi_{g, x, p}}(\xi) = e^{-i\langle x, \xi - p\rangle} \hat{g}(\xi - p)$. -/
theorem bochnerPlancherel_coherentState_ae (g : Lp ℝ 2 (volume : Measure E)) (x p : E) :
    (Lp.bochnerPlancherelEquiv E ℂ (coherentState g x p) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (-Complex.I * (⟪x, ξ - p⟫_ℝ : ℂ)) *
        (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g) : E → ℂ) (ξ - p) := by
  have hF : Lp.bochnerPlancherelEquiv E ℂ (coherentState g x p) =
      PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (-p)
        (Lp.multiplicationOperator (PaperLib.MeasureTheory.Lp.fourierModSymbol E (-x))
          (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g))) := by
    rw [coherentState_eq_modulate_translate, bochnerPlancherelEquiv_mul_fourierModSymbol,
      PaperLib.MeasureTheory.Lp.bochnerPlancherelEquiv_translateEquiv]
  rw [hF]
  have hqmp := (measurePreserving_add_right (volume : Measure E) (-p)).quasiMeasurePreserving
  filter_upwards [PaperLib.MeasureTheory.Lp.coeFn_translateEquiv (-p)
      (Lp.multiplicationOperator (PaperLib.MeasureTheory.Lp.fourierModSymbol E (-x))
        (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g))),
    hqmp.ae_eq_comp (Lp.multiplicationOperator_ae
      (PaperLib.MeasureTheory.Lp.fourierModSymbol E (-x))
      (Lp.bochnerPlancherelEquiv E ℂ (ofRealLp g))),
    hqmp.ae_eq_comp (PaperLib.MeasureTheory.Lp.coeFn_fourierModSymbol (-x))] with ξ h1 h2 h3
  simp only [Function.comp_apply] at h1 h2 h3
  rw [h1, h2, h3]; simp only [sub_eq_add_neg, inner_neg_left]; congr 2; push_cast; ring

private lemma continuous_translateEquiv_comp {X : Type*} [TopologicalSpace X]
    {h : X → E} (hh : Continuous h) {f : X → Lp ℂ 2 (volume : Measure E)} (hf : Continuous f) :
    Continuous (fun a ↦ PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (h a) (f a)) := by
  refine continuous_iff_continuousAt.mpr fun a₀ ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  filter_upwards [(Metric.continuousAt_iff'.mp hf.continuousAt) (ε / 2) (half_pos hε),
    (Metric.continuousAt_iff'.mp
      ((PaperLib.MeasureTheory.Lp.continuous_translateEquiv (f a₀)).comp hh).continuousAt)
      (ε / 2) (half_pos hε)] with a ha1 ha2
  dsimp only [Function.comp_apply] at ha2; rw [dist_eq_norm] at ha1 ha2 ⊢
  calc ‖PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (h a) (f a) -
          PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (h a₀) (f a₀)‖
      = ‖PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (h a) (f a - f a₀) +
          (PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (h a) (f a₀) -
            PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (h a₀) (f a₀))‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (h a) (f a - f a₀)‖ +
          ‖PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (h a) (f a₀) -
            PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (h a₀) (f a₀)‖ := norm_add_le _ _
    _ = ‖f a - f a₀‖ + ‖PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (h a) (f a₀) -
            PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (h a₀) (f a₀)‖ := by
        rw [(PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (h a)).norm_map]
    _ < ε := by linarith

/-- The map $(x, p) \mapsto \phi_{g, x, p}$ is continuous from $E \times E$ into
$L^2(E; \mathbb{C})$. -/
@[fun_prop]
theorem continuous_coherentState (g : Lp ℝ 2 (volume : Measure E)) :
    Continuous (fun z : E × E ↦ coherentState g z.1 z.2) := by
  have heq : (fun z : E × E ↦ coherentState g z.1 z.2) =
      fun z ↦ (Lp.bochnerPlancherelEquiv E ℂ).symm
        (PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (-z.2)
          (Lp.bochnerPlancherelEquiv E ℂ
            (PaperLib.MeasureTheory.Lp.translateEquiv E ℂ (-z.1) (ofRealLp g)))) := by
    funext z; apply (Lp.bochnerPlancherelEquiv E ℂ).injective
    rw [LinearIsometryEquiv.apply_symm_apply, coherentState_eq_modulate_translate,
      bochnerPlancherelEquiv_mul_fourierModSymbol]
  rw [heq]
  exact (Lp.bochnerPlancherelEquiv E ℂ).symm.continuous.comp
    (continuous_translateEquiv_comp continuous_snd.neg
      ((Lp.bochnerPlancherelEquiv E ℂ).continuous.comp
        ((PaperLib.MeasureTheory.Lp.continuous_translateEquiv (ofRealLp g)).comp
          continuous_fst.neg)))

private lemma lintegral_norm_sq_coherentState_inner_momentum_of_memLp
    (g : Lp ℝ 2 (volume : Measure E)) (ψ : Lp ℂ 2 (volume : Measure E)) (x : E)
    (hh_memLp : MemLp (fun y : E ↦ (g (y - x) : ℂ) * ψ y) 2 volume) :
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ p : E, ‖⟪coherentState g x p, ψ⟫_ℂ‖ₑ ^ 2 =
      ∫⁻ y : E, ENNReal.ofReal (g (y - x) ^ 2) * ‖ψ y‖ₑ ^ 2 := by
  let h : E → ℂ := fun y ↦ (g (y - x) : ℂ) * ψ y
  have hh_aesm : AEStronglyMeasurable h volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume x).quasiMeasurePreserving)).mul
      (Lp.aestronglyMeasurable ψ)
  have hh_int : Integrable h volume :=
    ((Complex.ofRealCLM.comp_memLp g).comp_measurePreserving
      (measurePreserving_sub_right volume x)).integrable_mul (Lp.memLp ψ)
  have hinner_eq (p : E) : ⟪coherentState g x p, ψ⟫_ℂ =
      ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) • bochnerFourier h p := by
    rw [L2.inner_def, bochnerFourier_apply, smul_smul, ← Real.rpow_add (by positivity),
      show (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_smul]
    refine integral_congr_ae ?_
    filter_upwards [coherentState_ae g x p] with y hy
    rw [hy, coherentStateFun_def, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
      ← RCLike.star_def, star_exp_I_mul_real]
    dsimp [h]
    rw [show -Complex.I * (⟪y, p⟫_ℝ : ℂ) = -((⟪y, p⟫_ℝ : ℂ) * Complex.I) by ring]; ring_nf
  have hsq_ae : (fun p : E ↦
      ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ 2 *
        ‖(Lp.bochnerPlancherelEquiv E ℂ (hh_memLp.toLp h)) p‖ ^ 2) =ᵐ[volume]
      fun p ↦ ‖⟪coherentState g x p, ψ⟫_ℂ‖ ^ 2 :=
    (hh_int.coeFn_bochnerPlancherelEquiv_toLp hh_memLp).mono fun p hp ↦ by
      dsimp only; rw [hinner_eq p, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hp]
  have hint_p : Integrable (fun p : E ↦ ‖⟪coherentState g x p, ψ⟫_ℂ‖ ^ 2) volume :=
    ((Lp.memLp _).norm.integrable_sq.const_mul _).congr hsq_ae
  have heq_real : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
      ∫ p : E, ‖⟪coherentState g x p, ψ⟫_ℂ‖ ^ 2 = ∫ y : E, g (y - x) ^ 2 * ‖ψ y‖ ^ 2 := by
    rw [← integral_congr_ae hsq_ae, integral_const_mul, ← mul_assoc, c2pi_dim_mul_inv, one_mul,
      integral_norm_sq_eq_norm_sq_lp, (Lp.bochnerPlancherelEquiv E ℂ).norm_map,
      ← integral_norm_sq_eq_norm_sq_lp]
    refine integral_congr_ae (hh_memLp.coeFn_toLp.mono fun y hy ↦ ?_)
    dsimp only [h] at hy ⊢; rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hh_sq_int : Integrable (fun y : E ↦ g (y - x) ^ 2 * ‖ψ y‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm hh_aesm).mp hh_memLp).congr
      (ae_of_all _ fun y ↦ by
        dsimp only [h]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs])
  simp_rw [enorm_sq_eq_ofReal_norm_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_p (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), heq_real, ofReal_integral_eq_lintegral_ofReal hh_sq_int
      (ae_of_all _ fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact lintegral_congr fun y ↦ by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ← enorm_sq_eq_ofReal_norm_sq]

private lemma lintegral_norm_sq_coherentState_inner_schwartz
    (φ : SchwartzMap E ℝ) (ψ : Lp ℂ 2 (volume : Measure E)) :
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ x : E, ∫⁻ p : E, ‖⟪coherentState (φ.toLp 2 volume) x p, ψ⟫_ℂ‖ₑ ^ 2 =
      ENNReal.ofReal (‖φ.toLp 2 volume‖ ^ 2 * ‖ψ‖ ^ 2) := by
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
  have hinner (x : E) : ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
      ∫⁻ p : E, ‖⟪coherentState (φ.toLp 2 volume) x p, ψ⟫_ℂ‖ₑ ^ 2 =
      ∫⁻ y : E, ENNReal.ofReal (φ (y - x) ^ 2) * ‖ψ y‖ₑ ^ 2 := by
    have hqmp := (measurePreserving_sub_right (volume : Measure E) x).quasiMeasurePreserving
    have hh_memLp : MemLp (fun y : E ↦ ((φ.toLp 2 volume) (y - x) : ℂ) * ψ y) 2 volume := by
      refine ((Lp.memLp ψ).norm.const_mul M).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable (φ.toLp 2 volume)).comp_quasiMeasurePreserving hqmp)).mul
          (Lp.aestronglyMeasurable ψ)) ?_
      filter_upwards [hqmp.ae_eq_comp (φ.coeFn_toLp (p := 2) (by simp) volume)] with y hy
      simp only [Function.comp_apply] at hy
      rw [norm_mul, Complex.norm_real, hy]
      exact mul_le_mul_of_nonneg_right
        (by simpa [M, pow_zero, one_mul] using SchwartzMap.norm_le_seminorm ℝ φ (y - x))
        (norm_nonneg _)
    rw [lintegral_norm_sq_coherentState_inner_momentum_of_memLp (φ.toLp 2 volume) ψ x hh_memLp]
    refine lintegral_congr_ae
      ((hqmp.ae_eq_comp (φ.coeFn_toLp (p := 2) (by simp) volume)).mono fun y hy ↦ ?_)
    simp only [Function.comp_apply] at hy; dsimp only; rw [hy]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hinner]
  have hmeas : AEMeasurable (fun z : E × E ↦
      ENNReal.ofReal (φ (z.2 - z.1) ^ 2) * ‖ψ z.2‖ₑ ^ 2) (volume.prod volume) :=
    (ENNReal.continuous_ofReal.measurable.comp
      ((φ.continuous.comp (continuous_snd.sub continuous_fst)).pow 2).measurable).aemeasurable.mul
      (((Lp.aestronglyMeasurable ψ).eNorm.pow_const 2).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  rw [lintegral_lintegral_swap hmeas]
  have hinner_y (y : E) :
      ∫⁻ x : E, ENNReal.ofReal (φ (y - x) ^ 2) * ‖ψ y‖ₑ ^ 2 =
        ENNReal.ofReal (‖φ.toLp 2 volume‖ ^ 2) * ‖ψ y‖ₑ ^ 2 := by
    rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
      lintegral_sub_left_eq_self' (fun u : E ↦ ENNReal.ofReal (φ u ^ 2)) y]
    have hmem2 := φ.memLp 2 (by simp) (volume : Measure E)
    have hint2 : Integrable (fun u : E ↦ φ u ^ 2) volume :=
      ((memLp_two_iff_integrable_sq_norm φ.continuous.aestronglyMeasurable).mp hmem2).congr
        (ae_of_all _ fun u ↦ by simp)
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ ↦ sq_nonneg _),
      ← integral_norm_sq_eq_norm_sq_lp (𝕜 := ℝ) (φ.toLp 2 volume)]
    exact congrArg (· * ‖ψ y‖ₑ ^ 2) (congrArg ENNReal.ofReal
      (integral_congr_ae ((φ.coeFn_toLp (p := 2) (by simp) volume).mono fun u hu ↦ by
        dsimp only; rw [hu, Real.norm_eq_abs, sq_abs])))
  simp_rw [hinner_y]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_enorm_sq_eq_ofReal_norm_sq ψ,
    ← ENNReal.ofReal_mul (sq_nonneg _)]

/-- **Coherent-state resolution of the identity**:
$(2\pi)^{-d}\iint_{E \times E} |\langle \phi_{g, x, p}, \psi\rangle|^2\,dx\,dp
= \|g\|_2^2 \|\psi\|_2^2$. -/
theorem lintegral_norm_sq_coherentState_inner_eq (g : Lp ℝ 2 (volume : Measure E))
    (ψ : Lp ℂ 2 (volume : Measure E)) :
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ x : E, ∫⁻ p : E, ‖⟪coherentState g x p, ψ⟫_ℂ‖ₑ ^ 2 =
      ENNReal.ofReal (‖g‖ ^ 2 * ‖ψ‖ ^ 2) := by
  let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))
  have hc_pos : 0 < c := by positivity
  let T : Lp ℝ 2 (volume : Measure E) → E × E → ℂ := fun w z ↦ ⟪coherentState w z.1 z.2, ψ⟫_ℂ
  have hsub (w₁ w₂ : Lp ℝ 2 (volume : Measure E)) (z : E × E) :
      T (w₁ - w₂) z = T w₁ z - T w₂ z := by dsimp only [T]; rw [coherentState_sub, inner_sub_left]
  have hsch (φ : SchwartzMap E ℝ) :
      MemLp (T (φ.toLp 2 volume)) 2 (volume : Measure (E × E)) ∧
      ∫ z : E × E, ‖T (φ.toLp 2 volume) z‖ ^ 2 ∂(volume : Measure (E × E)) =
        c⁻¹ * ‖φ.toLp 2 volume‖ ^ 2 * ‖ψ‖ ^ 2 := by
    have hcont : Continuous (T (φ.toLp 2 volume)) :=
      (continuous_coherentState (φ.toLp 2 volume)).inner continuous_const
    have hl' : ∫⁻ z : E × E, ‖T (φ.toLp 2 volume) z‖ₑ ^ 2 ∂(volume : Measure (E × E)) =
        ENNReal.ofReal (c⁻¹ * ‖φ.toLp 2 volume‖ ^ 2 * ‖ψ‖ ^ 2) := by
      rw [Measure.volume_eq_prod,
        lintegral_prod _ (hcont.eNorm.measurable.pow_const 2).aemeasurable]
      have hmul := congrArg (ENNReal.ofReal c⁻¹ * ·)
        (lintegral_norm_sq_coherentState_inner_schwartz φ ψ)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
        inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)] at hmul
      simpa only [c, T, mul_assoc] using hmul
    have hmem : MemLp (T (φ.toLp 2 volume)) 2 (volume : Measure (E × E)) :=
      memLp_two_of_lintegral_enorm_sq_lt_top hcont.aestronglyMeasurable
        (by rw [hl']; exact ENNReal.ofReal_lt_top)
    refine ⟨hmem, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
      (by positivity)).mp ?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mp hmem)
      (ae_of_all _ fun _ ↦ sq_nonneg _), ← hl']
    exact lintegral_congr fun z ↦ (enorm_sq_eq_ofReal_norm_sq _).symm
  have hdense := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (p := 2)
    (μ := (volume : Measure E)) ENNReal.ofNat_ne_top g
  have hex : ∀ n : ℕ, ∃ φ : SchwartzMap E ℝ,
      dist (φ.toLp 2 (volume : Measure E)) g < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨φ, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hdense (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, by rwa [dist_comm]⟩
  choose φ hφ_dist using hex
  have hφ_lim : Tendsto (fun n ↦ (φ n).toLp 2 (volume : Measure E)) atTop (𝓝 g) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (hφ_dist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let C0 : ℝ := Real.sqrt c⁻¹ * ‖ψ‖
  let u : ℕ → Lp ℂ 2 (volume : Measure (E × E)) :=
    fun n ↦ (hsch (φ n)).1.toLp (T ((φ n).toLp 2 volume))
  have hcauchy : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq (ε / (C0 + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub_lp : (φ m - φ n).toLp 2 (volume : Measure E) =
        (φ m).toLp 2 volume - (φ n).toLp 2 volume := by
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_sub]; rfl
    have hm_lp : MemLp (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) 2 volume := by
      simpa only [hsub_lp] using (hsch (φ m - φ n)).1
    have hsub_u : u m - u n = hm_lp.toLp (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) :=
      Lp.ext <| by
        filter_upwards [Lp.coeFn_sub (u m) (u n), (hsch (φ m)).1.coeFn_toLp,
          (hsch (φ n)).1.coeFn_toLp, hm_lp.coeFn_toLp] with z h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4, hsub]
    have hsq_eq : (eLpNorm (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) 2 volume).toReal ^ 2 =
        C0 ^ 2 * ‖(φ m).toLp 2 volume - (φ n).toLp 2 volume‖ ^ 2 := by
      rw [← Lp.norm_toLp _ hm_lp, ← integral_norm_sq_eq_norm_sq_lp,
        integral_congr_ae (hm_lp.coeFn_toLp.mono fun z hz ↦ congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) hz)]
      have h2 := (hsch (φ m - φ n)).2; rw [hsub_lp] at h2
      rw [h2]; dsimp only [C0]; rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc_pos.le)]; ring
    have hnorm_eq : (eLpNorm (T ((φ m).toLp 2 volume - (φ n).toLp 2 volume)) 2 volume).toReal =
        C0 * ‖(φ m).toLp 2 volume - (φ n).toLp 2 volume‖ :=
      (sq_eq_sq₀ ENNReal.toReal_nonneg (by positivity)).mp (by rw [hsq_eq, mul_pow C0])
    rw [dist_eq_norm, hsub_u, Lp.norm_toLp, hnorm_eq]
    have hle : C0 * ‖(φ m).toLp 2 volume - (φ n).toLp 2 volume‖ ≤
        (C0 + 1) * dist ((φ m).toLp 2 volume) ((φ n).toLp 2 volume) := by
      rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    exact hle.trans_lt (by
      simpa only [mul_div_cancel₀ ε (by positivity : C0 + 1 ≠ 0)] using
        mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity : (0 : ℝ) < C0 + 1))
  obtain ⟨U, hU_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hU_lim).exists_seq_tendsto_ae
  have hpt (z : E × E) : Tendsto (fun n ↦ T ((φ n).toLp 2 volume) z) atTop (𝓝 (T g z)) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / (‖ψ‖ + 1)) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, ← hsub]
      have h1 : ‖T ((φ n).toLp 2 volume - g) z‖ ≤ dist ((φ n).toLp 2 volume) g * (‖ψ‖ + 1) := by
        rw [dist_eq_norm]; refine (norm_inner_le_norm _ _).trans ?_
        rw [norm_coherentState]; exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      exact h1.trans_lt (by
        simpa only [div_mul_cancel₀ ε (by positivity : ‖ψ‖ + 1 ≠ 0)] using
          mul_lt_mul_of_pos_right (hN n hn) (by positivity : (0 : ℝ) < ‖ψ‖ + 1))
  have hU_ae : (⇑U : E × E → ℂ) =ᵐ[volume] T g := by
    filter_upwards [hns_ae, ae_all_iff.mpr fun k ↦ (hsch (φ (ns k))).1.coeFn_toLp] with z hz hzk
    exact tendsto_nhds_unique hz (((hpt z).comp hns_mono.tendsto_atTop).congr fun k ↦ (hzk k).symm)
  have hnorm_U : ‖U‖ ^ 2 = C0 ^ 2 * ‖g‖ ^ 2 :=
    tendsto_nhds_unique (((hU_lim.norm).pow 2).congr fun n ↦ by
      rw [← integral_norm_sq_eq_norm_sq_lp,
        integral_congr_ae ((hsch (φ n)).1.coeFn_toLp.mono fun z hz ↦
          congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) hz), (hsch (φ n)).2]
      dsimp only [C0]; rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc_pos.le)]; ring)
      (tendsto_const_nhds.mul ((hφ_lim.norm).pow 2))
  have hU_eq : (∫⁻ z : E × E, ‖T g z‖ₑ ^ 2 ∂(volume : Measure (E × E))) =
      ∫⁻ z : E × E, ‖(U : E × E → ℂ) z‖ₑ ^ 2 ∂(volume : Measure (E × E)) :=
    lintegral_congr_ae (hU_ae.symm.mono fun z hz ↦ congrArg (fun w : ℂ ↦ ‖w‖ₑ ^ 2) hz)
  rw [← lintegral_prod _ ((((continuous_coherentState g).inner
      continuous_const).measurable.eNorm).pow_const 2).aemeasurable, ← Measure.volume_eq_prod,
    hU_eq, lintegral_enorm_sq_eq_ofReal_norm_sq U, hnorm_U, ← ENNReal.ofReal_mul (by positivity)]
  simp only [C0, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc_pos.le)]
  congr 1; dsimp only [c]; field_simp [hc_pos.ne']

/-- **Coherent-state resolution of the identity** for a normalized window `‖g‖ = 1`:
$(2\pi)^{-d}\iint_{E \times E}
|\langle \phi_{g, x, p}, \psi\rangle|^2\,dx\,dp
= \|\psi\|_2^2$. -/
theorem lintegral_norm_sq_coherentState_inner_one {g : Lp ℝ 2 (volume : Measure E)}
    (hg : ‖g‖ = 1) (ψ : Lp ℂ 2 (volume : Measure E)) :
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ x : E, ∫⁻ p : E, ‖⟪coherentState g x p, ψ⟫_ℂ‖ₑ ^ 2 =
      ENNReal.ofReal (‖ψ‖ ^ 2) := by
  rw [lintegral_norm_sq_coherentState_inner_eq g ψ, hg, one_pow, one_mul]

private lemma quasiMeasurePreserving_snd_sub_fst :
    QuasiMeasurePreserving (fun z : E × E ↦ z.2 - z.1)
      ((volume : Measure E).prod (volume : Measure E)) (volume : Measure E) := by
  have hm : Measurable (fun z : E × E ↦ z.2 - z.1) :=
    continuous_snd.measurable.sub continuous_fst.measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  have hzero (x : E) : volume (Prod.mk x ⁻¹' ((fun z : E × E ↦ z.2 - z.1) ⁻¹' s)) = 0 := by
    change volume ((fun y : E ↦ y - x) ⁻¹' s) = 0
    rwa [(measurePreserving_sub_right (volume : Measure E) x).measure_preimage hs.nullMeasurableSet]
  simp [hzero]

/-- **Coherent-state phase-space kinetic energy identity**: for a real $W^{1,2}(E; \mathbb{R})$
window $u$ with `w12RealToL2 u = g` and any $\psi \in L^2(E; \mathbb{C})$,
$$(2\pi)^{-d}\iint_{E \times E}
    \|p\|^2 |\langle \phi_{g, x, p}, \psi\rangle|^2\,dx\,dp
  = \|g\|_2^2 \int_E \|\xi\|^2 |\hat{\psi}(\xi)|^2\,d\xi
    + \Bigl(\int_E \|\nabla u(x)\|^2\,dx\Bigr) \|\psi\|_2^2$$
in $[0, \infty]$. -/
theorem lintegral_norm_sq_coherentState_inner {g : Lp ℝ 2 (volume : Measure E)}
    (u : TauCeti.W1p (volume : Measure E) ⊤ 2) (hu : w12RealToL2 u = g)
    (ψ : Lp ℂ 2 (volume : Measure E)) :
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ x : E, ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) * ‖⟪coherentState g x p, ψ⟫_ℂ‖ₑ ^ 2 =
      ENNReal.ofReal (‖g‖ ^ 2) *
          (∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ 2) *
            ‖(Lp.bochnerPlancherelEquiv E ℂ ψ : E → ℂ) ξ‖ₑ ^ 2) +
        ENNReal.ofReal ((∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) * ‖ψ‖ ^ 2) := by
  let F := Lp.bochnerPlancherelEquiv E ℂ
  let gHat : Lp ℂ 2 (volume : Measure E) := F (ofRealLp g)
  let ψHat : Lp ℂ 2 (volume : Measure E) := F ψ
  let H : E → E → ℝ≥0∞ := fun p ξ ↦ ‖(gHat : E → ℂ) (ξ - p)‖ₑ ^ 2 * ‖(ψHat : E → ℂ) ξ‖ₑ ^ 2
  have hmeas_xp : AEMeasurable (fun z : E × E ↦
      ENNReal.ofReal (‖z.2‖ ^ 2) * ‖⟪coherentState g z.1 z.2, ψ⟫_ℂ‖ₑ ^ 2)
      (volume.prod volume) :=
    ((ENNReal.continuous_ofReal.comp ((continuous_snd.norm).pow 2)).measurable.mul
      ((((continuous_coherentState g).inner continuous_const).eNorm).measurable.pow_const
        2)).aemeasurable
  rw [lintegral_lintegral_swap hmeas_xp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeas_H : AEMeasurable (fun z : E × E ↦ H z.1 z.2) (volume.prod volume) :=
    (((Lp.aestronglyMeasurable gHat).eNorm.pow_const 2).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_snd_sub_fst (E := E))).mul
      (((Lp.aestronglyMeasurable ψHat).eNorm.pow_const 2).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have hH_tot : ∫⁻ p : E, ∫⁻ ξ : E, H p ξ = ENNReal.ofReal (‖g‖ ^ 2 * ‖ψ‖ ^ 2) := by
    rw [lintegral_lintegral_swap hmeas_H]
    have hξ (ξ : E) : (∫⁻ p : E, H p ξ) = ENNReal.ofReal (‖g‖ ^ 2) * ‖(ψHat : E → ℂ) ξ‖ₑ ^ 2 := by
      rw [show (fun p : E ↦ H p ξ) = fun p ↦ ‖(ψHat : E → ℂ) ξ‖ₑ ^ 2 * ‖(gHat : E → ℂ) (ξ - p)‖ₑ ^ 2
          from funext fun _ ↦ mul_comm _ _,
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
        lintegral_sub_left_eq_self' (fun q : E ↦ ‖(gHat : E → ℂ) q‖ₑ ^ 2) ξ,
        lintegral_enorm_sq_eq_ofReal_norm_sq, F.norm_map, norm_ofRealLp, mul_comm]
    simp_rw [hξ]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_enorm_sq_eq_ofReal_norm_sq,
      F.norm_map, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hp_lt_top : ∀ᵐ p : E ∂volume, (∫⁻ ξ : E, H p ξ) < ∞ :=
    ae_lt_top' (AEMeasurable.lintegral_prod_right' hmeas_H)
      (by rw [hH_tot]; exact ENNReal.ofReal_ne_top)
  have hslice_ae : (fun p : E ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ x : E, ENNReal.ofReal (‖p‖ ^ 2) * ‖⟪coherentState g x p, ψ⟫_ℂ‖ₑ ^ 2) =ᵐ[volume]
      fun p : E ↦ ∫⁻ ξ : E, ENNReal.ofReal (‖p‖ ^ 2) * H p ξ := by
    filter_upwards [hp_lt_top] with p hp
    let kp : E → ℂ := fun ξ ↦ star ((gHat : E → ℂ) (ξ - p)) * (ψHat : E → ℂ) ξ
    have hk_memLp : MemLp kp 2 volume := memLp_two_of_lintegral_enorm_sq_lt_top
      ((Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable gHat).comp_quasiMeasurePreserving
          (measurePreserving_sub_right (volume : Measure E) p).quasiMeasurePreserving)).mul
        (Lp.aestronglyMeasurable ψHat))
      (by simpa only [show (fun ξ : E ↦ ‖kp ξ‖ₑ ^ 2) = fun ξ ↦ H p ξ from
            funext fun ξ ↦ by dsimp only [kp, H]; simp [eNorm_mul, mul_pow]] using hp)
    have hk_int : Integrable kp volume :=
      ((Complex.conjCLE.toContinuousLinearMap.comp_memLp gHat).comp_measurePreserving
        (measurePreserving_sub_right volume p)).integrable_mul (Lp.memLp ψHat)
    have hinner (x : E) : ⟪coherentState g x p, ψ⟫_ℂ =
        ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) •
          (Complex.exp (-Complex.I * (⟪x, p⟫_ℝ : ℂ)) * bochnerFourierInv kp x) := by
      rw [← F.inner_map_map (coherentState g x p) ψ, L2.inner_def, bochnerFourierInv_apply,
        mul_smul_comm, smul_smul, ← Real.rpow_add (by positivity), neg_div, add_neg_cancel,
        Real.rpow_zero, one_smul, ← integral_const_mul]
      refine integral_congr_ae ((bochnerPlancherel_coherentState_ae g x p).mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, mul_comm, hξ, map_mul, ← Complex.exp_conj, map_mul, map_neg,
        Complex.conj_I, neg_neg, Complex.conj_ofReal,
        show Complex.exp (Complex.I * (⟪x, ξ - p⟫_ℝ : ℂ)) =
          Complex.exp (-Complex.I * (⟪x, p⟫_ℝ : ℂ)) *
            Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) by
          rw [← Complex.exp_add, inner_sub_right]; congr 1; push_cast; ring,
        ← Complex.star_def]
      dsimp only [kp, gHat, ψHat]; rw [real_inner_comm x ξ]; ring
    have hl_base : ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ x : E, ‖⟪coherentState g x p, ψ⟫_ℂ‖ₑ ^ 2 = ∫⁻ ξ : E, H p ξ := by
      have hcongr_x : (fun x : E ↦ ‖⟪coherentState g x p, ψ⟫_ℂ‖ₑ ^ 2) =ᵐ[volume]
          fun x ↦ ENNReal.ofReal (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ 2) *
            ‖(F.symm (hk_memLp.toLp kp) : E → ℂ) x‖ₑ ^ 2 := by
        filter_upwards [hk_int.coeFn_bochnerPlancherelEquiv_symm_toLp hk_memLp] with x hx
        simp_rw [enorm_sq_eq_ofReal_norm_sq]
        rw [hinner x, norm_smul, Real.norm_of_nonneg (by positivity), norm_mul,
          norm_exp_neg_I_mul_real, one_mul, ← hx, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [lintegral_congr_ae hcongr_x, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), c2pi_dim_mul_inv (E := E),
        ENNReal.ofReal_one, one_mul, lintegral_enorm_sq_eq_ofReal_norm_sq, F.symm.norm_map,
        ← lintegral_enorm_sq_eq_ofReal_norm_sq (hk_memLp.toLp kp)]
      refine lintegral_congr_ae (hk_memLp.coeFn_toLp.mono fun ξ hξ ↦ ?_)
      dsimp only; rw [hξ]; dsimp only [kp, H]; simp [eNorm_mul, mul_pow]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, mul_comm (ENNReal.ofReal _),
      mul_assoc, hl_base, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_congr_ae hslice_ae, lintegral_lintegral_swap
    (((ENNReal.continuous_ofReal.comp ((continuous_fst.norm).pow 2)).measurable.aemeasurable).mul
      hmeas_H)]
  have hinner_ξ (ξ : E) :
      ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) * H p ξ =
        ENNReal.ofReal (‖g‖ ^ 2) * (ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(ψHat : E → ℂ) ξ‖ₑ ^ 2) +
          ENNReal.ofReal (∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) *
            ‖(ψHat : E → ℂ) ξ‖ₑ ^ 2 := by
    rw [show (fun p : E ↦ ENNReal.ofReal (‖p‖ ^ 2) * H p ξ) = fun p ↦
        ‖(ψHat : E → ℂ) ξ‖ₑ ^ 2 * (ENNReal.ofReal (‖p‖ ^ 2) * ‖(gHat : E → ℂ) (ξ - p)‖ₑ ^ 2)
        from funext fun _ ↦ by dsimp only [H]; ring,
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
      show ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) * ‖(gHat : E → ℂ) (ξ - p)‖ₑ ^ 2 =
        ENNReal.ofReal (‖ξ‖ ^ 2 * ‖g‖ ^ 2 + ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) by
        simpa only [gHat, F, hu] using lintegral_norm_sq_mul_bochnerPlancherel_shift u ξ,
      ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (integral_nonneg fun _ ↦ sq_nonneg _), mul_add, ENNReal.ofReal_mul (sq_nonneg _)]
    ring
  simp_rw [hinner_ξ]
  have hm1 : AEMeasurable (fun ξ : E ↦
      ENNReal.ofReal (‖g‖ ^ 2) * (ENNReal.ofReal (‖ξ‖ ^ 2) * ‖(ψHat : E → ℂ) ξ‖ₑ ^ 2))
      volume :=
    aemeasurable_const.mul ((ENNReal.continuous_ofReal.comp
      ((continuous_norm).pow 2)).measurable.aemeasurable.mul
      ((Lp.aestronglyMeasurable ψHat).eNorm.pow_const 2))
  rw [lintegral_add_left' hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_enorm_sq_eq_ofReal_norm_sq,
    F.norm_map, ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ sq_nonneg _)]

end CoherentState

/-! ### Husimi Symbol and Berezin–Lieb Non-Idempotency Bounds -/

section HusimiSymbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Husimi symbol (lower / covariant symbol) of a bounded linear operator `γ` on
$L^2(E; \mathbb{C})$ with window `g`:
$m_{g, \gamma}(x, p) = \mathrm{Re}\langle \phi_{g, x, p}, \gamma \phi_{g, x, p}\rangle$. -/
def husimiSymbol (g : Lp ℝ 2 (volume : Measure E))
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) (x p : E) : ℝ :=
  (⟪coherentState g x p, γ (coherentState g x p)⟫_ℂ).re

/-- Definitional unfolding of `husimiSymbol`. -/
theorem husimiSymbol_def (g : Lp ℝ 2 (volume : Measure E))
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) (x p : E) :
    husimiSymbol g γ x p = (⟪coherentState g x p, γ (coherentState g x p)⟫_ℂ).re := by
  unfold husimiSymbol; rfl

/-- The Husimi symbol is jointly continuous on $E \times E$. -/
@[fun_prop]
theorem continuous_husimiSymbol (g : Lp ℝ 2 (volume : Measure E))
    (γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) :
    Continuous (fun z : E × E ↦ husimiSymbol g γ z.1 z.2) :=
  Complex.continuous_re.comp
    ((continuous_coherentState g).inner (γ.continuous.comp (continuous_coherentState g)))

private lemma husimiSymbol_nonneg (g : Lp ℝ 2 (volume : Measure E))
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (x p : E) : 0 ≤ husimiSymbol g γ x p := by
  rw [husimiSymbol_def, ← inner_conj_symm, Complex.conj_re]
  exact ((ContinuousLinearMap.isPositive_iff_complex γ).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hγ_pos) (coherentState g x p)).2

/-- If `‖g‖ = 1` and $0 \le \gamma \le 1$, then $0 \le m_{g, \gamma}(x, p) \le 1$ everywhere. -/
theorem husimiSymbol_mem_Icc {g : Lp ℝ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1) (x p : E) :
    0 ≤ husimiSymbol g γ x p ∧ husimiSymbol g γ x p ≤ 1 := by
  refine ⟨husimiSymbol_nonneg g hγ_pos x p, ?_⟩
  let φ := coherentState g x p
  have h2 : 0 ≤ (⟪(1 - γ) φ, φ⟫_ℂ).re := ((ContinuousLinearMap.isPositive_iff_complex (1 - γ)).mp
    (ContinuousLinearMap.le_def.mp hγ_le) φ).2
  have hsub : (⟪(1 - γ) φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 - (⟪φ, γ φ⟫_ℂ).re := by
    rw [sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re, re_inner_self_eq_norm_sq,
      ← inner_conj_symm, Complex.conj_re]
  rw [norm_coherentState_eq_one hg x p] at hsub; rw [husimiSymbol_def]; linarith

private lemma ofReal_husimiSymbol_eq_tsum (g : Lp ℝ 2 (volume : Measure E))
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    {φ : ℕ → Lp ℂ 2 (volume : Measure E)} {lam : ℕ → ℝ} (hlam_nn : ∀ n, 0 ≤ lam n)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re) (x p : E) :
    ENNReal.ofReal (husimiSymbol g γ x p) =
      ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2 := by
  have hq := hquad (coherentState g x p)
  have hfn : (fun n : ℕ ↦ ENNReal.ofReal (lam n) * ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2) =
      fun n ↦ ENNReal.ofReal (lam n * ‖⟪φ n, coherentState g x p⟫_ℂ‖ ^ 2) := by
    ext n
    rw [ENNReal.ofReal_mul (hlam_nn n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      enorm_inner_symm]
  rw [hfn, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (hlam_nn n) (sq_nonneg _)) hq.summable, hq.tsum_eq, husimiSymbol_def]

/-- **Husimi symbol momentum-slice identity**: for almost every $x \in E$,
$(2\pi)^{-d}\int_E m_{g, \gamma}(x, p)\,dp
  = \int_E g(y - x)^2 \rho_\gamma(y)\,dy$. -/
theorem husimiSymbol_momentum_integral_ae {g : Lp ℝ 2 (volume : Measure E)}
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) :
    ∀ᵐ x : E ∂volume,
      Integrable (fun p : E ↦ husimiSymbol g γ x p) volume ∧
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * ∫ p : E, husimiSymbol g γ x p =
        ∫ y : E, g (y - x) ^ 2 * LiebThirring.oneBodyDensity γ y := by
  obtain ⟨φ, lam, hlam_nn, hφ_norm, -, hφ_orth, -, -, -, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  have hm_nonneg := husimiSymbol_nonneg g hγ_pos
  have hm_ofReal := ofReal_husimiSymbol_eq_tsum g hlam_nn hquad
  have hρ_int := LiebThirring.integrable_oneBodyDensity hγ_pos hγ_tr
  have hmeas_g2 : AEMeasurable (fun z : E × E ↦ ENNReal.ofReal (g (z.2 - z.1) ^ 2))
      (volume.prod volume) :=
    (((Lp.aestronglyMeasurable g).eNorm.pow_const 2).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_snd_sub_fst (E := E))).congr
      (ae_of_all _ fun z ↦ by
        dsimp only [Function.comp_apply]
        rw [enorm_sq_eq_ofReal_norm_sq, Real.norm_eq_abs, sq_abs])
  have hmeas_conv : AEMeasurable (fun z : E × E ↦
      ENNReal.ofReal (g (z.2 - z.1) ^ 2) * ENNReal.ofReal (LiebThirring.oneBodyDensity γ z.2))
      (volume.prod volume) :=
    hmeas_g2.mul ((ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      hρ_int.aestronglyMeasurable.aemeasurable).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)
  have htot_conv : ∫⁻ x : E, ∫⁻ y : E,
      ENNReal.ofReal (g (y - x) ^ 2) * ENNReal.ofReal (LiebThirring.oneBodyDensity γ y) =
      ENNReal.ofReal (‖g‖ ^ 2 * γ.nuclearENorm.toReal) := by
    rw [lintegral_lintegral_swap hmeas_conv]
    have hinner_y (y : E) :
        ∫⁻ x : E, ENNReal.ofReal (g (y - x) ^ 2) *
          ENNReal.ofReal (LiebThirring.oneBodyDensity γ y) =
          ENNReal.ofReal (‖g‖ ^ 2) * ENNReal.ofReal (LiebThirring.oneBodyDensity γ y) := by
      rw [show (fun x : E ↦ ENNReal.ofReal (g (y - x) ^ 2) *
          ENNReal.ofReal (LiebThirring.oneBodyDensity γ y)) = fun x ↦
          ENNReal.ofReal (LiebThirring.oneBodyDensity γ y) * ENNReal.ofReal (g (y - x) ^ 2)
          from funext fun _ ↦ mul_comm _ _,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        show (fun x : E ↦ ENNReal.ofReal (g (y - x) ^ 2)) = fun x ↦ ‖g (y - x)‖ₑ ^ 2
          from funext fun x ↦ by rw [enorm_sq_eq_ofReal_norm_sq, Real.norm_eq_abs, sq_abs],
        lintegral_sub_left_eq_self' (fun u : E ↦ ‖g u‖ₑ ^ 2) y,
        lintegral_enorm_sq_eq_ofReal_norm_sq g, mul_comm]
    simp_rw [hinner_y]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
      hρ_int (ae_of_all _ fun y ↦ LiebThirring.oneBodyDensity_nonneg γ y),
      LiebThirring.integral_oneBodyDensity_eq_nuclearENorm hγ_pos hγ_tr,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hx_lt_top : ∀ᵐ x : E ∂volume, (∫⁻ y : E,
      ENNReal.ofReal (g (y - x) ^ 2) * ENNReal.ofReal (LiebThirring.oneBodyDensity γ y)) < ∞ :=
    ae_lt_top' (AEMeasurable.lintegral_prod_right' hmeas_conv)
      (by rw [htot_conv]; exact ENNReal.ofReal_ne_top)
  filter_upwards [hx_lt_top] with x hx_lt
  have hshift_g_aesm : AEStronglyMeasurable (fun y : E ↦ (g : E → ℝ) (y - x)) volume :=
    (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
      (measurePreserving_sub_right (volume : Measure E) x).quasiMeasurePreserving
  have hconv_int : Integrable (fun y : E ↦ g (y - x) ^ 2 * LiebThirring.oneBodyDensity γ y)
      volume := by
    refine ⟨(hshift_g_aesm.pow 2).mul hρ_int.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    rwa [show (fun y : E ↦ ‖g (y - x) ^ 2 * LiebThirring.oneBodyDensity γ y‖ₑ) = fun y ↦
        ENNReal.ofReal (g (y - x) ^ 2) * ENNReal.ofReal (LiebThirring.oneBodyDensity γ y)
      from funext fun y ↦ by rw [← ofReal_norm, Real.norm_of_nonneg
        (mul_nonneg (sq_nonneg _) (LiebThirring.oneBodyDensity_nonneg γ y)),
        ENNReal.ofReal_mul (sq_nonneg _)]]
  have hrhs_tsum : (∑' n : ℕ, ENNReal.ofReal (lam n) *
        ∫⁻ y : E, ENNReal.ofReal (g (y - x) ^ 2) * ‖φ n y‖ₑ ^ 2) =
      ENNReal.ofReal (∫ y : E, g (y - x) ^ 2 * LiebThirring.oneBodyDensity γ y) := by
    have hW := LiebThirring.lintegral_mul_oneBodyDensity_eq_tsum hγ_pos hγ_tr hlam_nn hφ_norm
      hφ_orth hquad (W := fun y ↦ ENNReal.ofReal (g (y - x) ^ 2))
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hshift_g_aesm.aemeasurable.pow_const 2))
    rw [← hW, ofReal_integral_eq_lintegral_ofReal hconv_int
      (ae_of_all _ fun y ↦ mul_nonneg (sq_nonneg _) (LiebThirring.oneBodyDensity_nonneg γ y))]
    exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (sq_nonneg _)).symm
  have hlint : ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
      ∫⁻ p : E, ENNReal.ofReal (husimiSymbol g γ x p) =
      ENNReal.ofReal (∫ y : E, g (y - x) ^ 2 * LiebThirring.oneBodyDensity γ y) := by
    simp_rw [hm_ofReal]
    have hm_n (n : ℕ) : AEMeasurable (fun p : E ↦
        ENNReal.ofReal (lam n) * ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2) volume :=
      ((((((continuous_coherentState g).comp (continuous_const.prodMk continuous_id)).inner
        continuous_const).eNorm).measurable.pow_const 2).const_mul _).aemeasurable
    rw [lintegral_tsum hm_n, ← ENNReal.tsum_mul_left, ← hrhs_tsum]
    refine tsum_congr fun n ↦ ?_
    by_cases h0 : lam n = 0
    · simp [h0]
    · have hlam_pos : ENNReal.ofReal (lam n) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (hlam_nn n) (Ne.symm h0))).ne'
      have hterm_lt : (∫⁻ y : E, ENNReal.ofReal (g (y - x) ^ 2) * ‖φ n y‖ₑ ^ 2) < ∞ := by
        by_contra hnot
        have hle := le_tsum (fun k ↦ ENNReal.ofReal (lam k) *
          ∫⁻ y : E, ENNReal.ofReal (g (y - x) ^ 2) * ‖φ k y‖ₑ ^ 2) n
        rw [top_le_iff.mp (not_lt.mp hnot), ENNReal.mul_top hlam_pos, hrhs_tsum] at hle
        exact ENNReal.top_ne_ofReal (top_le_iff.mp hle).symm
      have hh_memLp : MemLp (fun y : E ↦ (g (y - x) : ℂ) * φ n y) 2 volume := by
        refine memLp_two_of_lintegral_enorm_sq_lt_top
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hshift_g_aesm).mul
            (Lp.aestronglyMeasurable (φ n))) ?_
        rwa [show (fun y : E ↦ ‖(g (y - x) : ℂ) * φ n y‖ₑ ^ 2) = fun y ↦
            ENNReal.ofReal (g (y - x) ^ 2) * ‖φ n y‖ₑ ^ 2 from funext fun y ↦ by
          rw [eNorm_mul, mul_pow, enorm_sq_eq_ofReal_norm_sq ((g (y - x) : ℂ)),
            Complex.norm_real, Real.norm_eq_abs, sq_abs]]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        mul_comm (ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)))), mul_assoc,
        lintegral_norm_sq_coherentState_inner_momentum_of_memLp g (φ n) x hh_memLp]
  have hm_int : Integrable (fun p : E ↦ husimiSymbol g γ x p) volume := by
    refine ⟨((continuous_husimiSymbol g γ).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]; simp_rw [← ofReal_norm, Real.norm_of_nonneg (hm_nonneg x _)]
    exact lt_top_iff_ne_top.mpr fun htop ↦ by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlint
      exact ENNReal.top_ne_ofReal hlint
  refine ⟨hm_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hm_int (ae_of_all _ fun p ↦ hm_nonneg x p),
    ← ENNReal.ofReal_mul (by positivity)] at hlint
  exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun p ↦
    hm_nonneg x p)) (integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _)
    (LiebThirring.oneBodyDensity_nonneg γ y))).mp hlint

private lemma husimiSymbol_kinetic_lintegral {g : Lp ℝ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    (u : TauCeti.W1p (volume : Measure E) ⊤ 2) (hu : w12RealToL2 u = g)
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) :
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ z : E × E, ENNReal.ofReal (‖z.2‖ ^ 2 * husimiSymbol g γ z.1 z.2)
          ∂(volume.prod volume) =
      LiebThirring.kineticEnergyENorm γ +
        ENNReal.ofReal ((∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) * γ.nuclearENorm.toReal) := by
  obtain ⟨φ, lam, hlam_nn, hφ_norm, -, hφ_orth, hlam_sum, htsum_tr, -, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  have hm_ofReal := ofReal_husimiSymbol_eq_tsum g hlam_nn hquad
  have hm_integrand : Measurable (fun z : E × E ↦
      ENNReal.ofReal (‖z.2‖ ^ 2 * husimiSymbol g γ z.1 z.2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_snd.norm.pow 2).mul (continuous_husimiSymbol g γ)).measurable
  rw [lintegral_prod _ hm_integrand.aemeasurable]
  have hcs_m (n : ℕ) : Measurable fun z : E × E ↦ ‖⟪coherentState g z.1 z.2, φ n⟫_ℂ‖ₑ ^ 2 :=
    (((continuous_coherentState g).inner continuous_const).eNorm).measurable.pow_const 2
  have hrew (x : E) : (∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2 * husimiSymbol g γ x p)) =
      ∑' n : ℕ, ENNReal.ofReal (lam n) *
        ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) * ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2 := by
    have hm_p (n : ℕ) : AEMeasurable (fun p : E ↦ ENNReal.ofReal (lam n) *
        (ENNReal.ofReal (‖p‖ ^ 2) * ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2)) volume :=
      (((ENNReal.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const 2)).mul
          ((hcs_m n).comp (measurable_const.prodMk measurable_id))).const_mul _).aemeasurable
    have hpoint (p : E) : ENNReal.ofReal (‖p‖ ^ 2 * husimiSymbol g γ x p) = ∑' n : ℕ,
        ENNReal.ofReal (lam n) *
          (ENNReal.ofReal (‖p‖ ^ 2) * ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), hm_ofReal x p, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun n ↦ by ring
    rw [lintegral_congr hpoint, lintegral_tsum hm_p]
    exact tsum_congr fun n ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hm_x (n : ℕ) : AEMeasurable (fun x : E ↦ ENNReal.ofReal (lam n) *
      ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) * ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2) volume :=
    ((((ENNReal.continuous_ofReal.measurable.comp (continuous_snd.norm.measurable.pow_const 2)).mul
        (hcs_m n)).lintegral_prod_right').const_mul _).aemeasurable
  rw [lintegral_congr hrew, lintegral_tsum hm_x, ← ENNReal.tsum_mul_left]
  have hterm (n : ℕ) :
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
        (∫⁻ x : E, ENNReal.ofReal (lam n) *
          ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) * ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2) =
      ENNReal.ofReal (lam n) * (∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ 2) *
          ‖(Lp.bochnerPlancherelEquiv E ℂ (φ n) : E → ℂ) ξ‖ₑ ^ 2) +
        ENNReal.ofReal ((∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) * lam n) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      mul_comm (ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)))), mul_assoc,
      lintegral_norm_sq_coherentState_inner u hu (φ n), hg, one_pow, ENNReal.ofReal_one, one_mul,
      mul_add]
    congr 1
    by_cases h0 : lam n = 0
    · simp [h0]
    · rw [hφ_norm n h0, one_pow, mul_one, ← ENNReal.ofReal_mul (hlam_nn n), mul_comm (lam n)]
  have hkin := LiebThirring.kineticEnergyENorm_eq_tsum_fourier hγ_pos hγ_tr hlam_nn hφ_norm
    hφ_orth hquad
  let D : ℝ := ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2
  have htr_term : (∑' n : ℕ, ENNReal.ofReal (D * lam n)) =
      ENNReal.ofReal (D * γ.nuclearENorm.toReal) := by
    have hD : 0 ≤ D := integral_nonneg fun _ ↦ sq_nonneg _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hD (hlam_nn n))
      (hlam_sum.mul_left D), tsum_mul_left, htsum_tr]
  exact (tsum_congr hterm).trans ((Summable.tsum_add CompleteLattice.summable
    CompleteLattice.summable).trans (congrArg₂ (· + ·) hkin.symm htr_term))

/-- **Husimi symbol phase-space kinetic energy identity**: for a normalized $W^{1,2}(E; \mathbb{R})$
window `u` with `w12RealToL2 u = g` and `‖g‖ = 1`, and any positive trace-class operator $\gamma$
with finite kinetic energy,
$$(2\pi)^{-d}\int_E\int_E \frac{1}{2}\|p\|^2 m_{g, \gamma}(x, p)\,dp\,dx
  = \frac{1}{2}\mathrm{Tr}(-\Delta\gamma)
    + \Bigl(\frac{1}{2}\int_E \|\nabla u(x)\|^2\,dx\Bigr)\mathrm{Tr}(\gamma).$$ -/
theorem husimiSymbol_kinetic {g : Lp ℝ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    (u : TauCeti.W1p (volume : Measure E) ⊤ 2) (hu : w12RealToL2 u = g)
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞)
    (hγ_kin : LiebThirring.kineticEnergyENorm γ ≠ ∞) :
    Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2 * husimiSymbol g γ z.1 z.2) (volume.prod volume) ∧
    (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
      ∫ x : E, ∫ p : E, (1 / 2 : ℝ) * ‖p‖ ^ 2 * husimiSymbol g γ x p =
      (1 / 2 : ℝ) * LiebThirring.kineticEnergy γ +
        ((1 / 2 : ℝ) * ∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) * γ.nuclearENorm.toReal := by
  have hm_nonneg := husimiSymbol_nonneg g hγ_pos
  have hlint_eq := husimiSymbol_kinetic_lintegral hg u hu hγ_pos hγ_tr
  have hint_z : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2 * husimiSymbol g γ z.1 z.2)
      (volume.prod volume) :=
    ⟨(((continuous_snd.norm).pow 2).mul (continuous_husimiSymbol g γ)).aestronglyMeasurable, by
      simp_rw [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg
        (mul_nonneg (sq_nonneg _) (hm_nonneg _ _))]
      exact lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlint_eq
        exact ENNReal.add_ne_top.mpr ⟨hγ_kin, ENNReal.ofReal_ne_top⟩ hlint_eq.symm⟩
  refine ⟨hint_z, ?_⟩
  have htr_nn : 0 ≤ (∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) * γ.nuclearENorm.toReal :=
    mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) ENNReal.toReal_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hint_z (ae_of_all _ fun z ↦ mul_nonneg (sq_nonneg _)
      (hm_nonneg z.1 z.2)), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hγ_kin,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg htr_nn] at hlint_eq
  have hL_nn : 0 ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * ∫ z : E × E,
      ‖z.2‖ ^ 2 * husimiSymbol g γ z.1 z.2 ∂(volume.prod volume) := mul_nonneg (by positivity)
    (integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hm_nonneg z.1 z.2))
  have hreal : (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * ∫ z : E × E,
      ‖z.2‖ ^ 2 * husimiSymbol g γ z.1 z.2 ∂(volume.prod volume) =
      (LiebThirring.kineticEnergyENorm γ).toReal +
        (∫ x : E, ‖TauCeti.W1p.gradient u x‖ ^ 2) * γ.nuclearENorm.toReal :=
    (ENNReal.ofReal_eq_ofReal_iff hL_nn (add_nonneg ENNReal.toReal_nonneg htr_nn)).mp hlint_eq
  have hprod : ∫ x : E, ∫ p : E, (1 / 2 : ℝ) * ‖p‖ ^ 2 * husimiSymbol g γ x p =
      (1 / 2 : ℝ) * ∫ z : E × E, ‖z.2‖ ^ 2 * husimiSymbol g γ z.1 z.2 ∂(volume.prod volume) := by
    rw [integral_prod _ hint_z, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by ring))
  rw [hprod, LiebThirring.kineticEnergy_def, mul_left_comm _ (1 / 2 : ℝ), hreal]; ring

private lemma lintegral_tsum_coherentState_inner {g : Lp ℝ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    {φ : ℕ → Lp ℂ 2 (volume : Measure E)} {c : ℕ → ℝ} (hφ : ∀ n, c n ≠ 0 → ‖φ n‖ = 1) :
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ z : E × E, ∑' n : ℕ, ENNReal.ofReal (c n) * ‖⟪coherentState g z.1 z.2, φ n⟫_ℂ‖ₑ ^ 2
          ∂(volume.prod volume) =
      ∑' n : ℕ, ENNReal.ofReal (c n) := by
  have hce : Measurable fun z : E × E ↦ fun n : ℕ ↦ ‖⟪coherentState g z.1 z.2, φ n⟫_ℂ‖ₑ ^ 2 :=
    Measurable.of_eval fun n ↦
      (((continuous_coherentState g).inner continuous_const).eNorm).measurable.pow_const 2
  have hm_z : AEMeasurable (fun z : E × E ↦
      ∑' n : ℕ, ENNReal.ofReal (c n) * ‖⟪coherentState g z.1 z.2, φ n⟫_ℂ‖ₑ ^ 2)
      (volume.prod volume) :=
    (Measurable.tsum fun n ↦ measurable_const.mul ((measurable_pi_apply n).comp hce)).aemeasurable
  have hm_p (x : E) (n : ℕ) : AEMeasurable (fun p : E ↦
      ENNReal.ofReal (c n) * ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2) volume :=
    (measurable_const.mul ((measurable_pi_apply n).comp
      (hce.comp (measurable_const.prodMk measurable_id)))).aemeasurable
  have hm_x (n : ℕ) : AEMeasurable (fun x : E ↦
      ENNReal.ofReal (c n) * ∫⁻ p : E, ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2) volume :=
    (measurable_const.mul ((measurable_pi_apply n).comp hce).lintegral_prod_right').aemeasurable
  rw [lintegral_prod _ hm_z]
  simp_rw [fun x : E ↦ show (∫⁻ p : E, ∑' n : ℕ, ENNReal.ofReal (c n) *
      ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2) =
      ∑' n : ℕ, ENNReal.ofReal (c n) * ∫⁻ p : E, ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2 from by
    rw [lintegral_tsum (hm_p x)]
    exact tsum_congr fun n ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_tsum hm_x, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    mul_comm (ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)))), mul_assoc,
    lintegral_norm_sq_coherentState_inner_one hg (φ n)]
  by_cases h0 : c n = 0 <;> simp [h0, hφ]

/-- **Berezin–Lieb non-idempotency bound for single-spin density matrices**:
for normalized window `‖g‖ = 1` and trace-class $0 \le \gamma \le 1$,
$$\mathrm{Tr}(\gamma(1 - \gamma))
  \le (2\pi)^{-d}\int_E\int_E m_{g, \gamma}(x, p)(1 - m_{g, \gamma}(x, p))\,dp\,dx.$$ -/
theorem husimiSymbol_nonIdempotency_le {g : Lp ℝ 2 (volume : Measure E)} (hg : ‖g‖ = 1)
    {γ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1) (hγ_tr : γ.nuclearENorm ≠ ∞) :
    Integrable (fun z : E × E ↦ husimiSymbol g γ z.1 z.2 * (1 - husimiSymbol g γ z.1 z.2))
      (volume.prod volume) ∧
    (γ ∘L (1 - γ)).nuclearENorm.toReal ≤
      (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) *
        ∫ x : E, ∫ p : E, husimiSymbol g γ x p * (1 - husimiSymbol g γ x p) := by
  obtain ⟨φ, lam, hlam_nn, hφ_norm, -, hφ_orth, hlam_sum, htsum_tr, -, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  have hlam_le_one (n : ℕ) : lam n ≤ 1 := by
    by_cases h0 : lam n = 0
    · linarith
    · have h1 : 0 ≤ (⟪(1 - γ) (φ n), φ n⟫_ℂ).re := ((ContinuousLinearMap.isPositive_iff_complex
        (1 - γ)).mp (ContinuousLinearMap.le_def.mp hγ_le) (φ n)).2
      have h2 : (⟪(1 - γ) (φ n), φ n⟫_ℂ).re = ‖φ n‖ ^ 2 - (⟪φ n, γ (φ n)⟫_ℂ).re := by
        rw [sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re, re_inner_self_eq_norm_sq,
          ← inner_conj_symm, Complex.conj_re]
      have h3 : (⟪φ n, γ (φ n)⟫_ℂ).re = lam n := by
        rw [← (hquad (φ n)).tsum_eq, tsum_eq_single n]
        · rw [inner_self_eq_norm_sq_to_K, hφ_norm n h0]; simp
        · intro m hm; rw [hφ_orth m n hm]; simp
      rw [hφ_norm n h0] at h2; linarith
  have hm_bd (z : E × E) := husimiSymbol_mem_Icc hg hγ_pos hγ_le z.1 z.2
  have hm_int_z : Integrable (fun z : E × E ↦ husimiSymbol g γ z.1 z.2) (volume.prod volume) := by
    have hlint : ENNReal.ofReal ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ))) *
        ∫⁻ z : E × E, ENNReal.ofReal (husimiSymbol g γ z.1 z.2) ∂(volume.prod volume) =
        ENNReal.ofReal γ.nuclearENorm.toReal := by
      rw [show (fun z : E × E ↦ ENNReal.ofReal (husimiSymbol g γ z.1 z.2)) = fun z ↦
          ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖⟪coherentState g z.1 z.2, φ n⟫_ℂ‖ₑ ^ 2 from
          funext fun z ↦ ofReal_husimiSymbol_eq_tsum g hlam_nn hquad z.1 z.2,
        lintegral_tsum_coherentState_inner hg hφ_norm,
        ← ENNReal.ofReal_tsum_of_nonneg hlam_nn hlam_sum, htsum_tr]
    refine ⟨(continuous_husimiSymbol g γ).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]; simp_rw [← ofReal_norm, Real.norm_of_nonneg (hm_bd _).1]
    exact lt_top_iff_ne_top.mpr fun htop ↦ by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlint
      exact ENNReal.top_ne_ofReal hlint
  have hm1m_int : Integrable (fun z : E × E ↦
      husimiSymbol g γ z.1 z.2 * (1 - husimiSymbol g γ z.1 z.2)) (volume.prod volume) :=
    hm_int_z.mono' ((continuous_husimiSymbol g γ).mul
      (continuous_const.sub (continuous_husimiSymbol g γ))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hm_bd z).1 (sub_nonneg.mpr (hm_bd z).2))]
        nlinarith [hm_bd z])
  have hnorm_γ_sq (ψ : Lp ℂ 2 (volume : Measure E)) :
      HasSum (fun n : ℕ ↦ lam n ^ 2 * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) (‖γ ψ‖ ^ 2) := by
    have hsum_v := LiebThirring.hasSum_spectral_apply hγ_pos hlam_nn hφ_norm hφ_orth hquad ψ
    have hinner_n (n : ℕ) : ⟪φ n, γ ψ⟫_ℂ = (lam n : ℂ) * ⟪φ n, ψ⟫_ℂ := by
      have hlim : Tendsto (fun s : Finset ℕ ↦
          ∑ m ∈ s, (lam m : ℂ) * (⟪φ m, ψ⟫_ℂ * ⟪φ n, φ m⟫_ℂ)) atTop (𝓝 ⟪φ n, γ ψ⟫_ℂ) :=
        (((innerSL ℂ (φ n)).continuous.tendsto (γ ψ)).comp hsum_v).congr fun s ↦ by
          simp only [Function.comp_apply, map_sum, innerSL_apply_apply, inner_smul_right, mul_assoc]
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' <| by
        filter_upwards [Filter.eventually_ge_atTop {n}] with s hs
        symm; rw [Finset.sum_eq_single n]
        · by_cases h0 : lam n = 0 <;> simp [h0, inner_self_eq_norm_sq_to_K, hφ_norm]
        · intro m _ hmn; rw [hφ_orth n m (Ne.symm hmn)]; simp
        · intro hn; exact absurd (hs (Finset.mem_singleton_self n)) hn)
    rw [← re_inner_self_eq_norm_sq (γ ψ)]
    refine ((Complex.continuous_re.tendsto _).comp
      (((innerSL ℂ (γ ψ)).continuous.tendsto (γ ψ)).comp hsum_v)).congr fun s ↦ ?_
    simp only [Function.comp_apply, innerSL_apply_apply, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm (γ ψ) (φ n), hinner_n n, map_mul, Complex.conj_ofReal]
    have hcc : ⟪φ n, ψ⟫_ℂ * starRingEnd ℂ ⟪φ n, ψ⟫_ℂ = ((‖⟪φ n, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.conj_mul']; push_cast; rfl
    rw [show ((lam n : ℂ) * ⟪φ n, ψ⟫_ℂ) * ((lam n : ℂ) * starRingEnd ℂ ⟪φ n, ψ⟫_ℂ) =
        (lam n : ℂ) ^ 2 * (⟪φ n, ψ⟫_ℂ * starRingEnd ℂ ⟪φ n, ψ⟫_ℂ) by ring, hcc]
    norm_cast
  have hc_nn (n : ℕ) : 0 ≤ lam n * (1 - lam n) :=
    mul_nonneg (hlam_nn n) (sub_nonneg.mpr (hlam_le_one n))
  have hsum_lam1 : Summable (fun n ↦ lam n * (1 - lam n)) :=
    Summable.of_nonneg_of_le hc_nn (fun n ↦ by nlinarith [hlam_nn n, hlam_le_one n]) hlam_sum
  have htr_sub : (γ ∘L (1 - γ)).nuclearENorm.toReal = ∑' n : ℕ, lam n * (1 - lam n) := by
    have hpos_sub := LiebThirring.comp_one_sub_nonneg hγ_pos hγ_le
    have htr_sub_fin : (γ ∘L (1 - γ)).nuclearENorm ≠ ∞ :=
      ((LiebThirring.nuclearENorm_comp_one_sub_le hγ_pos hγ_le).trans_lt hγ_tr.lt_top).ne
    have hquad_sub (ψ : Lp ℂ 2 (volume : Measure E)) :
        HasSum (fun n ↦ lam n * (1 - lam n) * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2)
          (⟪ψ, (γ ∘L (1 - γ)) ψ⟫_ℂ).re := by
      have hsym : ⟪ψ, γ (γ ψ)⟫_ℂ = ⟪γ ψ, γ ψ⟫_ℂ :=
        ((ContinuousLinearMap.nonneg_iff_isPositive.mp hγ_pos).isSymmetric ψ (γ ψ)).symm
      rw [show (⟪ψ, (γ ∘L (1 - γ)) ψ⟫_ℂ).re = (⟪ψ, γ ψ⟫_ℂ).re - ‖γ ψ‖ ^ 2 by
        rw [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub,
          inner_sub_right, Complex.sub_re, hsym, re_inner_self_eq_norm_sq]]
      exact ((hquad ψ).sub (hnorm_γ_sq ψ)).congr_fun fun n ↦ by ring
    have hlint := LiebThirring.lintegral_mul_oneBodyDensity_eq_tsum hpos_sub htr_sub_fin hc_nn
      (fun n hn ↦ hφ_norm n (fun h0 ↦ hn (by simp [h0]))) hφ_orth hquad_sub
      (W := fun _ ↦ 1) aemeasurable_const
    simp only [one_mul] at hlint
    rw [← ofReal_integral_eq_lintegral_ofReal
      (LiebThirring.integrable_oneBodyDensity hpos_sub htr_sub_fin)
      (ae_of_all _ fun x ↦ LiebThirring.oneBodyDensity_nonneg _ x),
      LiebThirring.integral_oneBodyDensity_eq_nuclearENorm hpos_sub htr_sub_fin] at hlint
    rw [show (∑' n : ℕ, ENNReal.ofReal (lam n * (1 - lam n)) * ∫⁻ x : E, ‖φ n x‖ₑ ^ 2) =
        ENNReal.ofReal (∑' n : ℕ, lam n * (1 - lam n)) by
      rw [ENNReal.ofReal_tsum_of_nonneg hc_nn hsum_lam1]
      refine tsum_congr fun n ↦ ?_
      rw [lintegral_enorm_sq_eq_ofReal_norm_sq]; by_cases h0 : lam n = 0 <;> simp [h0, hφ_norm]]
      at hlint
    exact (ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg (tsum_nonneg hc_nn)).mp hlint
  have hpoint (x p : E) :
      (∑' n : ℕ, ENNReal.ofReal (lam n * (1 - lam n)) * ‖⟪coherentState g x p, φ n⟫_ℂ‖ₑ ^ 2) ≤
      ENNReal.ofReal (husimiSymbol g γ x p * (1 - husimiSymbol g γ x p)) := by
    let ψ := coherentState g x p
    have hm_sq_le : husimiSymbol g γ x p ^ 2 ≤ ‖γ ψ‖ ^ 2 := by
      have h2 := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ψ (γ ψ))
      rw [norm_coherentState_eq_one hg x p, one_mul, ← husimiSymbol_def g γ x p] at h2
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hdiff_sum : HasSum (fun n ↦ lam n * (1 - lam n) * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2)
        (husimiSymbol g γ x p - ‖γ ψ‖ ^ 2) :=
      ((hquad ψ).sub (hnorm_γ_sq ψ)).congr_fun fun n ↦ by ring
    rw [show (fun n : ℕ ↦ ENNReal.ofReal (lam n * (1 - lam n)) * ‖⟪ψ, φ n⟫_ℂ‖ₑ ^ 2) = fun n ↦
          ENNReal.ofReal (lam n * (1 - lam n) * ‖⟪φ n, ψ⟫_ℂ‖ ^ 2) from funext fun n ↦ by
        rw [ENNReal.ofReal_mul (hc_nn n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          enorm_inner_symm],
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hc_nn n) (sq_nonneg _))
        hdiff_sum.summable, hdiff_sum.tsum_eq]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hm_sq_le])
  refine ⟨hm1m_int, ?_⟩
  rw [htr_sub]
  have hle_enn : ENNReal.ofReal (∑' n : ℕ, lam n * (1 - lam n)) ≤ ENNReal.ofReal
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * ∫ z : E × E,
        husimiSymbol g γ z.1 z.2 * (1 - husimiSymbol g γ z.1 z.2) ∂(volume.prod volume)) := by
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hm1m_int
        (ae_of_all _ fun z ↦ mul_nonneg (hm_bd z).1 (sub_nonneg.mpr (hm_bd z).2)),
      ENNReal.ofReal_tsum_of_nonneg hc_nn hsum_lam1,
      ← lintegral_tsum_coherentState_inner hg (fun n hn ↦ hφ_norm n (fun h0 ↦ hn (by simp [h0])))]
    exact mul_le_mul_of_nonneg_left (lintegral_mono fun z ↦ hpoint z.1 z.2) zero_le
  rw [integral_prod _ hm1m_int] at hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun x ↦
    integral_nonneg fun p ↦ mul_nonneg (hm_bd (x, p)).1 (sub_nonneg.mpr (hm_bd (x, p)).2)))).mp
    hle_enn

end HusimiSymbol

/-! ### Three-Dimensional Radial-Window Specialization -/

section RadialWindow

private lemma memLp_scaledRadialWindow {ℓ : ℝ} (hℓ : 0 < ℓ) :
    MemLp (PotentialTheory.scaledRadialWindow ℓ) 2 (volume : Measure R3) :=
  (memLp_two_iff_integrable_sq_norm
    (PotentialTheory.continuous_scaledRadialWindow ℓ).aestronglyMeasurable).mpr
    (((PotentialTheory.continuous_scaledRadialWindow ℓ).norm.pow 2).integrable_of_hasCompactSupport
      ((PotentialTheory.hasCompactSupport_scaledRadialWindow hℓ).norm.comp_left
        (zero_pow (by decide))))

/-- The three-dimensional radial window `PotentialTheory.scaledRadialWindow ℓ` as an element
of `Lp ℝ 2 volume` for `ℓ > 0`. -/
def scaledRadialWindowLp (ℓ : ℝ) (hℓ : 0 < ℓ) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  (memLp_scaledRadialWindow hℓ).toLp (PotentialTheory.scaledRadialWindow ℓ)

/-- Almost-everywhere evaluation of `scaledRadialWindowLp`. -/
theorem scaledRadialWindowLp_ae (ℓ : ℝ) (hℓ : 0 < ℓ) :
    (scaledRadialWindowLp ℓ hℓ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume]
      PotentialTheory.scaledRadialWindow ℓ :=
  (memLp_scaledRadialWindow hℓ).coeFn_toLp

/-- Normalization `‖scaledRadialWindowLp ℓ hℓ‖ = 1` for `ℓ > 0`. -/
@[simp]
theorem norm_scaledRadialWindowLp (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ‖scaledRadialWindowLp ℓ hℓ‖ = 1 :=
  (sq_eq_one_iff.mp <| by
    rw [← integral_norm_sq_eq_norm_sq_lp,
      integral_congr_ae (show (fun x : R3 ↦ ‖(scaledRadialWindowLp ℓ hℓ : R3 → ℝ) x‖ ^ 2)
        =ᵐ[volume] fun x ↦ PotentialTheory.scaledRadialWindow ℓ x ^ 2 from
        (scaledRadialWindowLp_ae ℓ hℓ).mono fun x hx ↦ by
          dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]),
      PotentialTheory.integral_scaledRadialWindow_sq hℓ]).resolve_right
    (by linarith [norm_nonneg (scaledRadialWindowLp ℓ hℓ)])

/-- Existence of a `W^{1,2}(ℝ³; ℝ)` representative of `scaledRadialWindowLp ℓ hℓ` with exact
Dirichlet energy `11 / ℓ^2`. -/
theorem exists_w1p_scaledRadialWindow {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2,
      w12RealToL2 u = scaledRadialWindowLp ℓ hℓ ∧
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖TauCeti.W1p.gradient u x‖ ^ 2 = 11 / ℓ ^ 2 := by
  obtain ⟨u, huv, hug⟩ := PotentialTheory.scaledRadialWindow_mem_w12 hℓ
  refine ⟨u, Lp.ext ?_, ?_⟩
  · filter_upwards [w12RealToL2_apply_ae u, huv, scaledRadialWindowLp_ae ℓ hℓ] with x h1 h2 h3
    rw [h1, h2, h3]
  · rw [← dirichletEnergy_mk_zero u, PotentialTheory.dirichletEnergy_scaledRadialWindow hℓ hug]

/-- Momentum-slice identity specialized to `scaledRadialWindow ℓ`. -/
theorem husimiSymbol_scaledRadialWindow_momentum_integral_ae {ℓ : ℝ} (hℓ : 0 < ℓ)
    {γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume,
      Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        husimiSymbol (scaledRadialWindowLp ℓ hℓ) γ x p) volume ∧
      (2 * Real.pi) ^ (-3 : ℝ) *
          ∫ p : EuclideanSpace ℝ (Fin 3), husimiSymbol (scaledRadialWindowLp ℓ hℓ) γ x p =
        ∫ y : EuclideanSpace ℝ (Fin 3), PotentialTheory.scaledRadialWindow ℓ (y - x) ^ 2 *
          LiebThirring.oneBodyDensity γ y := by
  filter_upwards [husimiSymbol_momentum_integral_ae (g := scaledRadialWindowLp ℓ hℓ)
    hγ_pos hγ_tr] with x ⟨hint, heq⟩
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rw [hfinrank] at heq; norm_num at heq ⊢
  refine ⟨hint, heq.trans (integral_congr_ae (((measurePreserving_sub_right
    (volume : Measure R3) x).quasiMeasurePreserving.ae_eq_comp
    (scaledRadialWindowLp_ae ℓ hℓ)).mono fun y hy ↦ by
      dsimp only [Function.comp_apply] at hy ⊢; rw [hy]))⟩

/-- Phase-space kinetic energy identity specialized to `scaledRadialWindow ℓ`:
$(2\pi)^{-3}\iint \frac{1}{2}\|p\|^2 m_{g_\ell, \gamma}(x, p)\,dp\,dx
  = \frac{1}{2}\mathrm{Tr}(-\Delta\gamma) + \frac{11}{2\ell^2}\mathrm{Tr}(\gamma)$. -/
theorem husimiSymbol_scaledRadialWindow_kinetic {ℓ : ℝ} (hℓ : 0 < ℓ)
    {γ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞)
    (hγ_kin : LiebThirring.kineticEnergyENorm γ ≠ ∞) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.2‖ ^ 2 * husimiSymbol (scaledRadialWindowLp ℓ hℓ) γ z.1 z.2) (volume.prod volume) ∧
    (2 * Real.pi) ^ (-3 : ℝ) *
      ∫ x : EuclideanSpace ℝ (Fin 3), ∫ p : EuclideanSpace ℝ (Fin 3),
        (1 / 2 : ℝ) * ‖p‖ ^ 2 * husimiSymbol (scaledRadialWindowLp ℓ hℓ) γ x p =
      (1 / 2 : ℝ) * LiebThirring.kineticEnergy γ +
        (11 / (2 * ℓ ^ 2)) * γ.nuclearENorm.toReal := by
  obtain ⟨u, hu, hgrad⟩ := exists_w1p_scaledRadialWindow hℓ
  obtain ⟨hint, heq⟩ := husimiSymbol_kinetic (norm_scaledRadialWindowLp ℓ hℓ) u hu
    hγ_pos hγ_tr hγ_kin
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rw [hfinrank, hgrad] at heq; norm_num at heq ⊢
  exact ⟨hint, by linear_combination heq⟩

end RadialWindow

end PaperLib.Spectral

end
