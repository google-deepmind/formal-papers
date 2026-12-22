/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Sobolev.FourierPlancherel

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Whole-Space Bessel-Potential Sobolev Spaces $H^s(E)$ and Fourier Multipliers

On a finite-dimensional real inner product space $E$ equipped with Lebesgue measure (`volume`),
this module constructs the full real-order whole-space Bessel-potential Sobolev Hilbert spaces
`Optimization.RealAngularSobolev E s` ($H^s(E)$ for arbitrary `s : ℝ`) in the angular-frequency
Bochner–Plancherel representation `Lp.bochnerPlancherelEquiv E ℂ`.

## Main declarations

- `Optimization.one_add_norm_sq_rpow_pos`: strict positivity `(1 + ‖ξ‖²) ^ s > 0`.
- `Optimization.RealAngularSobolev`, `Optimization.RealAngularSobolev.halfFourier_def`: real-order
  Sobolev Hilbert space $H^s(E)$ for `s : ℝ`, with angular-frequency Fourier representation
  `Optimization.RealAngularSobolev.fourier` satisfying
  `∫ ξ, (1 + ‖ξ‖²) ^ s * ‖u.fourier ξ‖² = ‖u‖²` and `u.fourier (-ξ) = star (u.fourier ξ)` a.e.
- `Optimization.RealAngularSobolev.toLower`, `Optimization.RealAngularSobolev.copyCLE`,
  `Optimization.RealAngularSobolev.toL2CLE`: continuous embeddings `H^{s₂}(E) →L[ℝ] H^{s₁}(E)`
  (`s₁ ≤ s₂`), order-equality transports, and isometric equivalence
  `Optimization.RealAngularSobolev E 0 ≃ₗᵢ[ℝ] Lp ℝ 2 volume`.
- `Optimization.RealAngularSobolev.mkAngularMultiplierCLM`,
  `Optimization.RealAngularSobolev.angularBesselEquiv`,
  `Optimization.RealAngularSobolev.angularLaplacianCLM`,
  `Optimization.RealAngularSobolev.angularBesselEquiv_one_eq_sub_laplacian`: general measurable
  even Fourier multipliers, spectral Bessel potentials `(I - Δ)^r : H^s(E) ≃ₗᵢ[ℝ] H^{s - 2r}(E)`,
  whole-space Laplacian `Δ : H^{s+2}(E) →L[ℝ] H^s(E)` with `F_B[Δu](ξ) = -‖ξ‖² F_B[u](ξ)` a.e.,
  and `(I - Δ)^1 u = u - Δ u`.
- `Optimization.RealAngularSobolev.angularMultiplierCLE`,
  `Optimization.RealAngularSobolev.angularPreconditioned_norm_le`: general positive even Fourier
  multiplier isomorphisms with modewise inversion `d̂(ξ) = ĝ(ξ) / σ(ξ)` and spectral
  condition-number bound.

## References

* Jeongbin Jo, *Fourier-Diagonalized Natural Gradients and Sobolev Mirror Descent*,
  arXiv:2607.01634 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Real Set TopologicalSpace
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal FourierTransform InnerProductSpace
  LineDeriv Real SchwartzMap Topology

namespace Optimization

section RealFourierSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Strict positivity `(1 + ‖ξ‖²) ^ s > 0` for every frequency vector `ξ : E` and `s : ℝ`. -/
theorem one_add_norm_sq_rpow_pos (ξ : E) (s : ℝ) : 0 < (1 + ‖ξ‖ ^ 2) ^ s :=
  Real.rpow_pos_of_pos (by positivity) s

/-- Real-scalar multiplication by an a.e. bounded measurable real function preserves `MemLp 2`. -/
theorem memLp_smul_real (m : E → ℝ) (hm : AEStronglyMeasurable m volume) (B : ℝ) (hB0 : 0 ≤ B)
    (hBound : ∀ᵐ ξ ∂volume, |m ξ| ≤ B) (g : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun ξ : E ↦ (m ξ : ℝ) • g ξ) 2 volume := by
  let Bg : Lp ℂ 2 (volume : Measure E) := B • g
  refine MemLp.mono (Lp.memLp Bg) (hm.smul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [hBound, Lp.coeFn_smul B g] with ξ hmξ hBξ
  rw [hBξ, Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg hB0, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hmξ (norm_nonneg _)

/-- Bounded pointwise real-scalar multiplication on `Lp ℂ 2 (volume : Measure E)`. -/
def mulLpReal (m : E → ℝ) (hm : AEStronglyMeasurable m volume) (B : ℝ) (hB0 : 0 ≤ B)
    (hBound : ∀ᵐ ξ ∂volume, |m ξ| ≤ B) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  let toLin : Lp ℂ 2 (volume : Measure E) →ₗ[ℂ] Lp ℂ 2 (volume : Measure E) :=
    { toFun := fun g ↦ (memLp_smul_real m hm B hB0 hBound g).toLp (fun ξ : E ↦ (m ξ : ℝ) • g ξ)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_smul_real m hm B hB0 hBound (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_smul_real m hm B hB0 hBound g₁).toLp _)
            ((memLp_smul_real m hm B hB0 hBound g₂).toLp _),
          (memLp_smul_real m hm B hB0 hBound g₁).coeFn_toLp,
          (memLp_smul_real m hm B hB0 hBound g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂] with
          ξ h12 hadd h1 h2 hg
        rw [h12, hadd, Pi.add_apply, h1, h2, hg, Pi.add_apply, smul_add]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [(memLp_smul_real m hm B hB0 hBound (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_smul_real m hm B hB0 hBound g).toLp _),
          (memLp_smul_real m hm B hB0 hBound g).coeFn_toLp, Lp.coeFn_smul c g] with
          ξ hcg hsm h1 hg
        rw [hcg, hsm, Pi.smul_apply, h1, hg, Pi.smul_apply, smul_comm] }
  LinearMap.mkContinuous toLin B fun g ↦ by
    have hmem := memLp_smul_real m hm B hB0 hBound g
    let Bg : Lp ℂ 2 (volume : Measure E) := B • g
    have hle : ∀ᵐ ξ ∂volume, ‖(hmem.toLp (fun ξ : E ↦ (m ξ : ℝ) • g ξ)) ξ‖ ≤ ‖Bg ξ‖ := by
      filter_upwards [hmem.coeFn_toLp, hBound, Lp.coeFn_smul B g] with ξ h1 hmξ hBξ
      rw [h1, hBξ, Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg hB0, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hmξ (norm_nonneg _)
    have hnorm_le : ‖hmem.toLp (fun ξ : E ↦ (m ξ : ℝ) • g ξ)‖ ≤ ‖Bg‖ := by
      rw [Lp.norm_def, Lp.norm_def,
        ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hle
    exact hnorm_le.trans_eq (by rw [norm_smul, Real.norm_of_nonneg hB0])

/-- Almost-everywhere pointwise action of `mulLpReal`. -/
theorem coeFn_mulLpReal_ae (m : E → ℝ) (hm : AEStronglyMeasurable m volume) (B : ℝ) (hB0 : 0 ≤ B)
    (hBound : ∀ᵐ ξ ∂volume, |m ξ| ≤ B) (g : Lp ℂ 2 (volume : Measure E)) :
    (⇑(mulLpReal m hm B hB0 hBound g) : E → ℂ) =ᵐ[volume] fun ξ : E ↦ (m ξ : ℝ) • g ξ :=
  (memLp_smul_real m hm B hB0 hBound g).coeFn_toLp

/-- Complex conjugation commutes with `bochnerPlancherelEquiv` up to frequency reflection `D_{-1}`:
`F_B(conj f) = D_{-1}(conj (F_B f))`. -/
theorem bochnerPlancherelEquiv_conjLp (f : Lp ℂ 2 (volume : Measure E)) :
    Lp.bochnerPlancherelEquiv E ℂ
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) f) =
      Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E)
          (Lp.bochnerPlancherelEquiv E ℂ f)) := by
  let conjLp : Lp ℂ 2 (volume : Measure E) →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E)
  have hLcont : Continuous fun g : Lp ℂ 2 (volume : Measure E) ↦
      Lp.bochnerPlancherelEquiv E ℂ (conjLp g) :=
    (Lp.bochnerPlancherelEquiv E ℂ).continuous.comp conjLp.continuous
  have hRcont : Continuous fun g : Lp ℂ 2 (volume : Measure E) ↦
      Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
        (conjLp (Lp.bochnerPlancherelEquiv E ℂ g)) :=
    (Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)).continuous.comp
      (conjLp.continuous.comp (Lp.bochnerPlancherelEquiv E ℂ).continuous)
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    f (isClosed_eq hLcont hRcont) fun φ ↦ ?_
  let φc : 𝓢(E, ℂ) := φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hconj_toLp : conjLp (φ.toLp 2 volume) = φc.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [(Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL (φ.toLp 2 volume),
      φ.coeFn_toLp (p := 2) (by norm_num) volume,
      φc.coeFn_toLp (p := 2) (by norm_num) volume] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  have hφc_toLp : φc.toLp 2 volume = (φc.memLp 2 (by norm_num) volume).toLp φc :=
    φc.toLp_of_ne_zero (by norm_num)
  have hφ_toLp : φ.toLp 2 volume = (φ.memLp 2 (by norm_num) volume).toLp φ :=
    φ.toLp_of_ne_zero (by norm_num)
  have hL_ae : (⇑(Lp.bochnerPlancherelEquiv E ℂ (φc.toLp 2 volume)) : E → ℂ) =ᵐ[volume]
      bochnerFourier (φc : E → ℂ) := by
    rw [hφc_toLp]
    exact φc.integrable.coeFn_bochnerPlancherelEquiv_toLp (φc.memLp 2 (by norm_num) volume)
  have hFφ_ae : (⇑(Lp.bochnerPlancherelEquiv E ℂ (φ.toLp 2 volume)) : E → ℂ) =ᵐ[volume]
      bochnerFourier (φ : E → ℂ) := by
    rw [hφ_toLp]
    exact φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 (by norm_num) volume)
  have hqmp : QuasiMeasurePreserving (fun x : E ↦ (-1 : ℝ) • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  have hR1 := Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
    (conjLp (Lp.bochnerPlancherelEquiv E ℂ (φ.toLp 2 volume)))
  have hR2 := hqmp.ae_eq_comp
    (((Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL
        (Lp.bochnerPlancherelEquiv E ℂ (φ.toLp 2 volume))).trans
      (by filter_upwards [hFφ_ae] with ξ hξ; rw [hξ]))
  change Lp.bochnerPlancherelEquiv E ℂ (conjLp (φ.toLp 2 volume)) =
    Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
      (conjLp (Lp.bochnerPlancherelEquiv E ℂ (φ.toLp 2 volume)))
  rw [hconj_toLp]
  apply Lp.ext
  filter_upwards [hL_ae, hR1, hR2] with ξ hLξ hR1ξ hR2ξ
  dsimp only [Function.comp_apply] at hR2ξ
  rw [hLξ, hR1ξ, hR2ξ]
  have hscale : |(-1 : ℝ)| ^ ((Module.finrank ℝ E : ℝ) / 2) = 1 := by
    rw [abs_neg, abs_one, Real.one_rpow]
  rw [hscale, one_smul, neg_one_smul, bochnerFourier_def, bochnerFourier_def]
  have hconj_int : Complex.conjCLE
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E, Complex.exp (-(⟪x, -ξ⟫_ℝ : ℂ) * Complex.I) • (φ x : ℂ)) =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) : ℝ) •
        ∫ x : E, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • (φc x : ℂ) := by
    rw [map_smul, Complex.conjCLE_apply, ← integral_conj]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [φc, SchwartzMap.postcompCLM_apply]
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, map_mul,
      ← Complex.exp_conj]
    congr 1
    simp only [map_neg, Complex.conj_ofReal, Complex.conj_I, inner_neg_right, Complex.ofReal_neg]
    ring
  exact hconj_int.symm

/-- Real-valued `L²` functions satisfy Hermitian reflection symmetry under
`bochnerPlancherelEquiv`. -/
theorem conj_reflection_ofRealLp (u₀ : Lp ℝ 2 (volume : Measure E)) :
    let f : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLpL 2 (volume : Measure E) u₀
    let F := Lp.bochnerPlancherelEquiv E ℂ f
    Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) F) = F := by
  intro f F
  have hconj : (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) f = f := by
    apply Lp.ext
    filter_upwards [(Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL f,
      Complex.ofRealCLM.coeFn_compLpL u₀] with x h1 h2
    rw [h1, h2]
    simp
  rw [← bochnerPlancherelEquiv_conjLp f, hconj]

/-- Every Hermitian-symmetric `L²(E; ℂ)` spectrum is the Bochner–Plancherel transform of a unique
real-valued `L²(E; ℝ)` function. -/
theorem exists_ofRealLp_of_conj_reflection {g : Lp ℂ 2 (volume : Measure E)}
    (hg : Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) g) = g) :
    ∃ u₀ : Lp ℝ 2 (volume : Measure E),
      Complex.ofRealCLM.compLpL 2 (volume : Measure E) u₀ =
        (Lp.bochnerPlancherelEquiv E ℂ).symm g := by
  let h : Lp ℂ 2 (volume : Measure E) := (Lp.bochnerPlancherelEquiv E ℂ).symm g
  have hconj : (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) h = h := by
    apply (Lp.bochnerPlancherelEquiv E ℂ).injective
    rw [bochnerPlancherelEquiv_conjLp h, (Lp.bochnerPlancherelEquiv E ℂ).apply_symm_apply, hg]
  refine ⟨Complex.reCLM.compLpL 2 (volume : Measure E) h, ?_⟩
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (Complex.reCLM.compLpL 2 (volume : Measure E) h),
    Complex.reCLM.coeFn_compLpL h, (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL h,
    Lp.ext_iff.mp hconj] with x h1 h2 h3 h4
  rw [h1, Complex.ofRealCLM_apply, h2, Complex.reCLM_apply]
  have hstar : star (h x) = h x := h3.symm.trans h4
  have him : (h x).im = 0 := by
    have h1' := congrArg Complex.im hstar
    rw [← starRingEnd_apply] at h1'
    change -(h x).im = (h x).im at h1'
    linarith
  exact Complex.ext rfl him.symm

end RealFourierSymmetry

section RealAngularSobolevSpace

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Whole-space real-order Bessel-potential Sobolev Hilbert space $H^s(E)$ (`s : ℝ`), realized via
its unitary $L^2(E; \mathbb{R})$ Bessel representative `besselHalf = (I - Δ)^{s/2} u`. -/
@[ext]
structure RealAngularSobolev (s : ℝ) where
  /-- Unitary `L²(E; ℝ)` Bessel-potential representative `(I - Δ)^{s/2} u`. -/
  besselHalf : Lp ℝ 2 (volume : Measure E)

namespace RealAngularSobolev

variable {E}

section HilbertInstances

variable {s : ℝ}

/-- Zero element of `RealAngularSobolev E s`. -/
instance instZero : Zero (RealAngularSobolev E s) := ⟨⟨0⟩⟩

/-- Addition on `RealAngularSobolev E s`. -/
instance instAdd : Add (RealAngularSobolev E s) := ⟨fun u v ↦ ⟨u.besselHalf + v.besselHalf⟩⟩

/-- Negation on `RealAngularSobolev E s`. -/
instance instNeg : Neg (RealAngularSobolev E s) := ⟨fun u ↦ ⟨-u.besselHalf⟩⟩

/-- Subtraction on `RealAngularSobolev E s`. -/
instance instSub : Sub (RealAngularSobolev E s) := ⟨fun u v ↦ ⟨u.besselHalf - v.besselHalf⟩⟩

/-- Real scalar multiplication on `RealAngularSobolev E s`. -/
instance instSMulReal : SMul ℝ (RealAngularSobolev E s) := ⟨fun c u ↦ ⟨c • u.besselHalf⟩⟩

/-- Natural-number scalar multiplication on `RealAngularSobolev E s`. -/
instance instSMulNat : SMul ℕ (RealAngularSobolev E s) := ⟨fun n u ↦ ⟨n • u.besselHalf⟩⟩

/-- Integer scalar multiplication on `RealAngularSobolev E s`. -/
instance instSMulInt : SMul ℤ (RealAngularSobolev E s) := ⟨fun n u ↦ ⟨n • u.besselHalf⟩⟩

@[simp] theorem zero_besselHalf : (0 : RealAngularSobolev E s).besselHalf = 0 := rfl

@[simp] theorem add_besselHalf (u v : RealAngularSobolev E s) :
    (u + v).besselHalf = u.besselHalf + v.besselHalf := rfl

@[simp] theorem neg_besselHalf (u : RealAngularSobolev E s) : (-u).besselHalf = -u.besselHalf := rfl

@[simp] theorem sub_besselHalf (u v : RealAngularSobolev E s) :
    (u - v).besselHalf = u.besselHalf - v.besselHalf := rfl

@[simp] theorem smul_besselHalf (c : ℝ) (u : RealAngularSobolev E s) :
    (c • u).besselHalf = c • u.besselHalf := rfl

/-- Additive commutative group structure on `RealAngularSobolev E s`. -/
instance instAddCommGroup : AddCommGroup (RealAngularSobolev E s) :=
  Function.Injective.addCommGroup besselHalf (fun _ _ h ↦ RealAngularSobolev.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `RealAngularSobolev E s`. -/
instance instModuleReal : Module ℝ (RealAngularSobolev E s) :=
  Function.Injective.module ℝ ⟨⟨besselHalf, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ RealAngularSobolev.ext h) fun _ _ ↦ rfl

/-- Norm on `RealAngularSobolev E s`. -/
instance instNorm : Norm (RealAngularSobolev E s) := ⟨fun u ↦ ‖u.besselHalf‖⟩

/-- Distance on `RealAngularSobolev E s`. -/
instance instDist : Dist (RealAngularSobolev E s) := ⟨fun u v ↦ dist u.besselHalf v.besselHalf⟩

/-- Extended distance on `RealAngularSobolev E s`. -/
instance instEDist : EDist (RealAngularSobolev E s) := ⟨fun u v ↦ edist u.besselHalf v.besselHalf⟩

/-- Definitional unfolding of the norm on `RealAngularSobolev E s`. -/
theorem norm_def (u : RealAngularSobolev E s) : ‖u‖ = ‖u.besselHalf‖ := rfl

/-- Normed additive commutative group structure on `RealAngularSobolev E s`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (RealAngularSobolev E s) where
  dist_self u := dist_self u.besselHalf
  dist_comm u v := dist_comm u.besselHalf v.besselHalf
  dist_triangle u v w := dist_triangle u.besselHalf v.besselHalf w.besselHalf
  edist_dist u v := edist_dist u.besselHalf v.besselHalf
  eq_of_dist_eq_zero h := RealAngularSobolev.ext (eq_of_dist_eq_zero h)

/-- Real inner product on `RealAngularSobolev E s`. -/
instance instInnerReal : Inner ℝ (RealAngularSobolev E s) :=
  ⟨fun u v ↦ ⟪u.besselHalf, v.besselHalf⟫_ℝ⟩

/-- Definitional unfolding of the real inner product on `RealAngularSobolev E s`. -/
theorem inner_def (u v : RealAngularSobolev E s) : ⟪u, v⟫_ℝ = ⟪u.besselHalf, v.besselHalf⟫_ℝ :=
  rfl

/-- Real inner product space structure on `RealAngularSobolev E s`. -/
instance instInnerProductSpaceReal : InnerProductSpace ℝ (RealAngularSobolev E s) where
  norm_smul_le c u := norm_smul_le c u.besselHalf
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.besselHalf
  conj_inner_symm u v := inner_conj_symm u.besselHalf v.besselHalf
  add_left u v w := inner_add_left u.besselHalf v.besselHalf w.besselHalf
  smul_left u v c := inner_smul_left u.besselHalf v.besselHalf c

/-- Unitary `L²(E; ℝ)` equivalence `RealAngularSobolev E s ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure E)`. -/
def besselHalfCLE (s : ℝ) : RealAngularSobolev E s ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure E) where
  toFun := besselHalf
  invFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- Hilbert space completeness of `RealAngularSobolev E s`. -/
instance instCompleteSpace : CompleteSpace (RealAngularSobolev E s) :=
  (completeSpace_iff_isComplete_range
    (besselHalfCLE (E := E) s).isometry.isUniformInducing).2
    (by
      have hr : Set.range (besselHalfCLE (E := E) s) = Set.univ :=
        (besselHalfCLE (E := E) s).surjective.range_eq
      rw [hr]; exact isComplete_univ)

end HilbertInstances

section FourierRepresentation

variable {s : ℝ}

/-- Unitary `L²(E; ℂ)` Bochner–Fourier transform of `(I - Δ)^{s/2} u` for
`u : RealAngularSobolev E s`. -/
def halfFourier (u : RealAngularSobolev E s) : Lp ℂ 2 (volume : Measure E) :=
  Lp.bochnerPlancherelEquiv E ℂ (Complex.ofRealCLM.compLpL 2 (volume : Measure E) u.besselHalf)

/-- Definitional unfolding of `RealAngularSobolev.halfFourier`. -/
theorem halfFourier_def (u : RealAngularSobolev E s) :
    u.halfFourier =
      Lp.bochnerPlancherelEquiv E ℂ
        (Complex.ofRealCLM.compLpL 2 (volume : Measure E) u.besselHalf) :=
  rfl

@[simp] theorem halfFourier_zero : (0 : RealAngularSobolev E s).halfFourier = 0 := by
  rw [halfFourier, zero_besselHalf, map_zero, map_zero]

@[simp] theorem halfFourier_add (u v : RealAngularSobolev E s) :
    (u + v).halfFourier = u.halfFourier + v.halfFourier := by
  rw [halfFourier, halfFourier, halfFourier, add_besselHalf, map_add, map_add]

@[simp] theorem halfFourier_neg (u : RealAngularSobolev E s) :
    (-u).halfFourier = -u.halfFourier := by
  rw [halfFourier, halfFourier, neg_besselHalf, map_neg, map_neg]

@[simp] theorem halfFourier_sub (u v : RealAngularSobolev E s) :
    (u - v).halfFourier = u.halfFourier - v.halfFourier := by
  rw [halfFourier, halfFourier, halfFourier, sub_besselHalf, map_sub, map_sub]

@[simp] theorem halfFourier_smul (c : ℝ) (u : RealAngularSobolev E s) :
    (c • u).halfFourier = c • u.halfFourier := by
  rw [halfFourier, smul_besselHalf, map_smul]
  change Lp.bochnerPlancherelEquiv E ℂ
      ((c : ℂ) • Complex.ofRealCLM.compLpL 2 (volume : Measure E) u.besselHalf) =
    (c : ℂ) • Lp.bochnerPlancherelEquiv E ℂ
      (Complex.ofRealCLM.compLpL 2 (volume : Measure E) u.besselHalf)
  exact map_smul (Lp.bochnerPlancherelEquiv E ℂ) (c : ℂ) _

/-- Injectivity of `RealAngularSobolev.halfFourier`. -/
theorem halfFourier_injective : Function.Injective (halfFourier (E := E) (s := s)) := by
  intro u v huv
  have h1 := (Lp.bochnerPlancherelEquiv E ℂ).injective huv
  ext1
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL u.besselHalf,
    Complex.ofRealCLM.coeFn_compLpL v.besselHalf, Lp.ext_iff.mp h1] with x hu hv heq
  exact Complex.ofReal_injective (hu.symm.trans (heq.trans hv))

/-- Unitary norm preservation `‖u.halfFourier‖ = ‖u‖`. -/
theorem norm_halfFourier (u : RealAngularSobolev E s) : ‖u.halfFourier‖ = ‖u‖ := by
  rw [halfFourier, Lp.norm_bochnerPlancherelEquiv, norm_def]
  have hsq : ‖Complex.ofRealCLM.compLpL 2 (volume : Measure E) u.besselHalf‖ ^ 2 =
      ‖u.besselHalf‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL u.besselHalf] with x hx
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]
  nlinarith [norm_nonneg (Complex.ofRealCLM.compLpL 2 (volume : Measure E) u.besselHalf),
    norm_nonneg u.besselHalf]

/-- Complex Plancherel inner-product identity
`⟪u.halfFourier, v.halfFourier⟫_ℂ = (⟪u, v⟫_ℝ : ℂ)`. -/
theorem inner_halfFourier (u v : RealAngularSobolev E s) :
    ⟪u.halfFourier, v.halfFourier⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [halfFourier, halfFourier, Lp.inner_bochnerPlancherelEquiv, inner_def, L2.inner_def,
    L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL u.besselHalf,
    Complex.ofRealCLM.coeFn_compLpL v.besselHalf] with x hu hv
  rw [hu, hv, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, RCLike.inner_apply,
    RCLike.inner_apply, Complex.conj_ofReal]
  simp [mul_comm]

/-- Hermitian conjugation-reflection invariance of `u.halfFourier`. -/
theorem conj_reflection_halfFourier (u : RealAngularSobolev E s) :
    Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) u.halfFourier) =
      u.halfFourier :=
  conj_reflection_ofRealLp u.besselHalf

/-- Angular-frequency Fourier transform `û : E →ₘ[volume] ℂ` of `u : RealAngularSobolev E s`,
defined by `û(ξ) = (1 + ‖ξ‖²)^(-s/2) • (halfFourier u) ξ`. -/
def fourier (u : RealAngularSobolev E s) : E →ₘ[volume] ℂ :=
  AEEqFun.mk
    (fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) • (u.halfFourier : E → ℂ) ξ)
    (((by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun ξ ↦
      Or.inl (by positivity)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u.halfFourier))

/-- Almost-everywhere formula for `u.fourier` in terms of `u.halfFourier`. -/
theorem fourier_ae_eq (u : RealAngularSobolev E s) :
    (u.fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) • (u.halfFourier : E → ℂ) ξ :=
  AEEqFun.coeFn_mk _ _

/-- Almost-everywhere recovery of `u.halfFourier` from `u.fourier`. -/
theorem halfFourier_ae_eq_smul_fourier (u : RealAngularSobolev E s) :
    (u.halfFourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) • u.fourier ξ := by
  filter_upwards [u.fourier_ae_eq] with ξ hξ
  rw [hξ, smul_smul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2),
    show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero, one_smul]

/-- Uniqueness of `RealAngularSobolev E s` elements from a.e. equality of `fourier`. -/
theorem eq_of_fourier_ae_eq {u v : RealAngularSobolev E s}
    (h : (u.fourier : E → ℂ) =ᵐ[volume] v.fourier) : u = v := by
  refine halfFourier_injective (Lp.ext ?_)
  filter_upwards [u.halfFourier_ae_eq_smul_fourier, v.halfFourier_ae_eq_smul_fourier, h]
    with ξ hu hv huv
  rw [hu, hv, huv]

@[simp] theorem fourier_zero : (0 : RealAngularSobolev E s).fourier = 0 := by
  apply AEEqFun.ext
  filter_upwards [(0 : RealAngularSobolev E s).fourier_ae_eq, Lp.coeFn_zero ℂ 2 volume]
    with ξ h1 h2
  rw [h1, halfFourier_zero, h2]
  simp

@[simp] theorem fourier_add (u v : RealAngularSobolev E s) :
    (u + v).fourier = u.fourier + v.fourier := by
  apply AEEqFun.ext
  filter_upwards [(u + v).fourier_ae_eq, u.fourier_ae_eq, v.fourier_ae_eq,
    Lp.coeFn_add u.halfFourier v.halfFourier,
    AEEqFun.coeFn_add u.fourier v.fourier] with ξ huv hu hv hhf hadd
  rw [huv, halfFourier_add, hhf, Pi.add_apply, smul_add, hadd, Pi.add_apply, hu, hv]

@[simp] theorem fourier_neg (u : RealAngularSobolev E s) : (-u).fourier = -u.fourier := by
  apply AEEqFun.ext
  filter_upwards [(-u).fourier_ae_eq, u.fourier_ae_eq, Lp.coeFn_neg u.halfFourier,
    AEEqFun.coeFn_neg u.fourier] with ξ hnu hu hhf hneg
  rw [hnu, halfFourier_neg, hhf, Pi.neg_apply, smul_neg, hneg, Pi.neg_apply, hu]

@[simp] theorem fourier_sub (u v : RealAngularSobolev E s) :
    (u - v).fourier = u.fourier - v.fourier := by
  rw [sub_eq_add_neg, fourier_add, fourier_neg, ← sub_eq_add_neg]

@[simp] theorem fourier_smul (c : ℝ) (u : RealAngularSobolev E s) :
    (c • u).fourier = c • u.fourier := by
  apply AEEqFun.ext
  filter_upwards [(c • u).fourier_ae_eq, u.fourier_ae_eq, Lp.coeFn_smul c u.halfFourier,
    AEEqFun.coeFn_smul c u.fourier] with ξ hcu hu hhf hsmul
  rw [hcu, halfFourier_smul, hhf, Pi.smul_apply, smul_comm, hsmul, Pi.smul_apply, hu]

/-- Integrability of the Sobolev-weighted squared norm `(1 + ‖ξ‖²)^s * ‖û(ξ)‖²`. -/
theorem integrable_weighted_norm_sq_fourier (u : RealAngularSobolev E s) :
    Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourier ξ‖ ^ 2) := by
  have h_eq : (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourier ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : E ↦ ‖(u.halfFourier : E → ℂ) ξ‖ ^ 2 := by
    filter_upwards [u.fourier_ae_eq] with ξ hξ
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [hξ, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow, ← mul_assoc,
      ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) 2, ← Real.rpow_mul hpos.le,
      ← Real.rpow_add hpos, show s + (-s / 2) * (2 : ℕ) = 0 by ring, Real.rpow_zero, one_mul]
  exact (Lp.memLp u.halfFourier).norm.integrable_sq.congr h_eq.symm

/-- **Whole-space $H^s(E)$ Fourier norm integral identity**:
`∫ ξ, (1 + ‖ξ‖²) ^ s * ‖û(ξ)‖² = ‖u‖²` for every `s : ℝ` and `u : RealAngularSobolev E s`. -/
theorem integral_weighted_norm_sq_fourier (u : RealAngularSobolev E s) :
    ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * ‖u.fourier ξ‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← norm_halfFourier u, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq u.halfFourier]
  refine integral_congr_ae ?_
  filter_upwards [u.fourier_ae_eq] with ξ hξ
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [hξ, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow, ← mul_assoc,
    ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-s / 2)) 2, ← Real.rpow_mul hpos.le,
    ← Real.rpow_add hpos, show s + (-s / 2) * (2 : ℕ) = 0 by ring, Real.rpow_zero, one_mul]

/-- **Whole-space $H^s(E)$ Fourier inner-product integral identity**:
`∫ ξ, (((1 + ‖ξ‖²)^s : ℝ) : ℂ) * ⟪û(ξ), ŵ(ξ)⟫_ℂ = (⟪u, w⟫_ℝ : ℂ)`. -/
theorem integral_weighted_inner_fourier (u w : RealAngularSobolev E s) :
    ∫ ξ : E, (((1 + ‖ξ‖ ^ 2) ^ s : ℝ) : ℂ) * ⟪u.fourier ξ, w.fourier ξ⟫_ℂ = (⟪u, w⟫_ℝ : ℂ) := by
  rw [← inner_halfFourier u w, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [u.fourier_ae_eq, w.fourier_ae_eq] with ξ hu hw
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hsmul : ∀ (r : ℝ) (z : ℂ), (r : ℝ) • z = (r : ℂ) • z := fun _ _ ↦ rfl
  rw [hu, hw, hsmul, hsmul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hpow : (1 + ‖ξ‖ ^ 2) ^ s * ((1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) = 1 := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, show s + (-s / 2 + -s / 2) = 0 by ring,
      Real.rpow_zero]
  calc
    (((1 + ‖ξ‖ ^ 2) ^ s : ℝ) : ℂ) *
        ((((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) * ((((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
          ⟪(u.halfFourier : E → ℂ) ξ, (w.halfFourier : E → ℂ) ξ⟫_ℂ))
        = (((1 + ‖ξ‖ ^ 2) ^ s * ((1 + ‖ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ‖ ^ 2) ^ (-s / 2)) : ℝ) : ℂ) *
            ⟪(u.halfFourier : E → ℂ) ξ, (w.halfFourier : E → ℂ) ξ⟫_ℂ := by
          push_cast; ring
    _ = ⟪(u.halfFourier : E → ℂ) ξ, (w.halfFourier : E → ℂ) ξ⟫_ℂ := by
          rw [hpow, Complex.ofReal_one, one_mul]

/-- Hermitian conjugate symmetry `û(-ξ) = star (û(ξ))` a.e. for real fields in $H^s(E)$. -/
theorem fourier_neg_ae (u : RealAngularSobolev E s) :
    (fun ξ : E ↦ u.fourier (-ξ)) =ᵐ[volume] fun ξ : E ↦ star (u.fourier ξ) := by
  have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (-1 : ℝ) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  have h1 := Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) u.halfFourier)
  have h2 := hqmp.ae_eq_comp
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL u.halfFourier)
  have h3 := hqmp.ae_eq_comp u.fourier_ae_eq
  filter_upwards [u.fourier_ae_eq, h3, h1, h2,
    Lp.ext_iff.mp u.conj_reflection_halfFourier] with ξ hξ hneg hdil hcomp heq
  dsimp only [Function.comp_apply] at hneg hcomp
  rw [← neg_one_smul ℝ ξ, hneg, hξ, norm_smul, norm_neg, norm_one, one_mul, neg_one_smul]
  have hscale : |(-1 : ℝ)| ^ ((Module.finrank ℝ E : ℝ) / 2) = 1 := by
    rw [abs_neg, abs_one, Real.one_rpow]
  have hhf : (u.halfFourier : E → ℂ) (-ξ) = star ((u.halfFourier : E → ℂ) ξ) := by
    have hdil' := hdil.symm.trans heq
    rw [hscale, one_smul, neg_one_smul] at hdil'
    rw [neg_one_smul] at hcomp
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomp
    simpa using congrArg star (hcomp.symm.trans hdil')
  simp [hhf, Complex.real_smul]

end FourierRepresentation

section MultipliersAndEquivalences

variable (E)

/-- Pointwise Sobolev symbol bound implies `|(1 + ‖ξ‖²)^((s₂ - s₁)/2) * σ(ξ)| ≤ B` a.e. -/
theorem mulLp_bound_of_sobolev {s₁ s₂ : ℝ} {σ : E → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hBound : ∀ᵐ ξ ∂volume, (1 + ‖ξ‖ ^ 2) ^ s₂ * σ ξ ^ 2 ≤ B ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s₁) :
    ∀ᵐ ξ ∂volume, |(1 + ‖ξ‖ ^ 2) ^ ((s₂ - s₁) / 2) * σ ξ| ≤ B := by
  filter_upwards [hBound] with ξ hξ
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hsq : |(1 + ‖ξ‖ ^ 2) ^ ((s₂ - s₁) / 2) * σ ξ| ^ 2 ≤ B ^ 2 := by
    rw [sq_abs, mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]
    have hexp : (s₂ - s₁) / 2 * (2 : ℕ) = s₂ - s₁ := by ring
    have hsplit : (1 + ‖ξ‖ ^ 2) ^ (s₂ - s₁) =
        (1 + ‖ξ‖ ^ 2) ^ (-s₁) * (1 + ‖ξ‖ ^ 2) ^ s₂ := by
      rw [← Real.rpow_add hpos]; congr 1; ring
    rw [hexp, hsplit, mul_assoc]
    calc
      (1 + ‖ξ‖ ^ 2) ^ (-s₁) * ((1 + ‖ξ‖ ^ 2) ^ s₂ * σ ξ ^ 2)
          ≤ (1 + ‖ξ‖ ^ 2) ^ (-s₁) * (B ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s₁) :=
            mul_le_mul_of_nonneg_left hξ (Real.rpow_nonneg hpos.le _)
      _ = B ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (-s₁) * (1 + ‖ξ‖ ^ 2) ^ s₁) := by ring
      _ = B ^ 2 := by rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, mul_one]
  nlinarith [abs_nonneg ((1 + ‖ξ‖ ^ 2) ^ ((s₂ - s₁) / 2) * σ ξ), hB0]

/-- General measurable even Fourier multiplier `mkAngularMultiplierCLM : H^{s₁}(E) →L[ℝ] H^{s₂}(E)`
for a measurable symbol `σ : E → ℝ` satisfying `σ(-ξ) = σ(ξ)` a.e. and
`(1 + ‖ξ‖²)^{s₂} σ(ξ)² ≤ B² (1 + ‖ξ‖²)^{s₁}` a.e. (`0 ≤ B`). -/
def mkAngularMultiplierCLM (s₁ s₂ : ℝ) (σ : E → ℝ) (hMeas : AEStronglyMeasurable σ volume)
    (_hEven : ∀ᵐ ξ ∂volume, σ (-ξ) = σ ξ) (B : ℝ) (hB0 : 0 ≤ B)
    (hBound : ∀ᵐ ξ ∂volume, (1 + ‖ξ‖ ^ 2) ^ s₂ * σ ξ ^ 2 ≤ B ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s₁) :
    RealAngularSobolev E s₁ →L[ℝ] RealAngularSobolev E s₂ :=
  let m : E → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((s₂ - s₁) / 2) * σ ξ
  have hm_meas : AEStronglyMeasurable m volume :=
    (((by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun ξ ↦
      Or.inl (by positivity)).aestronglyMeasurable).mul hMeas
  let M : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    mulLpReal m hm_meas B hB0 (mulLp_bound_of_sobolev E hB0 hBound)
  let toComplex : RealAngularSobolev E s₁ →L[ℝ] Lp ℂ 2 (volume : Measure E) :=
    ((Lp.bochnerPlancherelEquiv E ℂ).toLinearIsometry.toContinuousLinearMap.restrictScalars
      ℝ).comp
      ((Complex.ofRealCLM.compLpL 2 (volume : Measure E)).comp
        (RealAngularSobolev.besselHalfCLE (E := E) s₁).toLinearIsometry.toContinuousLinearMap)
  let fromComplex : Lp ℂ 2 (volume : Measure E) →L[ℝ] RealAngularSobolev E s₂ :=
    (RealAngularSobolev.besselHalfCLE (E := E) s₂).symm.toLinearIsometry.toContinuousLinearMap.comp
      ((Complex.reCLM.compLpL 2 (volume : Measure E)).comp
        ((Lp.bochnerPlancherelEquiv E ℂ).symm.toLinearIsometry.toContinuousLinearMap.restrictScalars
          ℝ))
  fromComplex.comp ((M.restrictScalars ℝ).comp toComplex)

variable {E} in
/-- Real-scalar multiplication by an even real multiplier preserves Hermitian reflection
symmetry on `Lp ℂ 2 volume`. -/
theorem conj_reflection_realSmul_ae
    (m : E → ℝ) (hm : ∀ᵐ ξ ∂volume, m (-ξ) = m ξ)
    (f g : Lp ℂ 2 (volume : Measure E))
    (hf : Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) f) = f)
    (hg : (g : E → ℂ) =ᵐ[volume] fun ξ : E ↦ (m ξ : ℝ) • (f : E → ℂ) ξ) :
    Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) g) = g := by
  have hqmp : QuasiMeasurePreserving (fun ξ : E ↦ (-1 : ℝ) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  have h1 := Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) g)
  have h2 := hqmp.ae_eq_comp
    (((Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL g).trans
      (by filter_upwards [hg] with ξ hξ; rw [hξ]))
  have h4 := Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E) f)
  have h5 := hqmp.ae_eq_comp ((Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL f)
  apply Lp.ext
  filter_upwards [h1, h2, hg, hm, h4, h5, Lp.ext_iff.mp hf] with ξ hdil hcomp hgξ hmξ h4ξ h5ξ heq
  dsimp only [Function.comp_apply] at hcomp h5ξ
  rw [neg_one_smul] at hcomp h5ξ hdil h4ξ
  have hscale : |(-1 : ℝ)| ^ ((Module.finrank ℝ E : ℝ) / 2) = 1 := by
    rw [abs_neg, abs_one, Real.one_rpow]
  have hhf : star ((f : E → ℂ) (-ξ)) = (f : E → ℂ) ξ := by
    have hh := h4ξ.symm.trans heq
    rw [hscale, one_smul] at hh
    exact h5ξ.symm.trans hh
  have hmξ' : m (-ξ) = m ξ := hmξ
  rw [hdil, hscale, one_smul, hcomp, hgξ, hmξ']
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.real_smul, map_mul,
    starRingEnd_apply]
  rw [hhf, ← starRingEnd_apply, Complex.conj_ofReal]

private lemma mkAngularMultiplierCLM_halfFourier_ae
    (s₁ s₂ : ℝ) (σ : E → ℝ) (hMeas : AEStronglyMeasurable σ volume)
    (hEven : ∀ᵐ ξ ∂volume, σ (-ξ) = σ ξ) (B : ℝ) (hB0 : 0 ≤ B)
    (hBound : ∀ᵐ ξ ∂volume, (1 + ‖ξ‖ ^ 2) ^ s₂ * σ ξ ^ 2 ≤ B ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s₁)
    (u : RealAngularSobolev E s₁) :
    ((mkAngularMultiplierCLM E s₁ s₂ σ hMeas hEven B hB0 hBound u).halfFourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ ((s₂ - s₁) / 2) * σ ξ : ℝ) • (u.halfFourier : E → ℂ) ξ := by
  let m : E → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((s₂ - s₁) / 2) * σ ξ
  have hm_meas : AEStronglyMeasurable m volume :=
    (((by fun_prop : Continuous fun ξ : E ↦ 1 + ‖ξ‖ ^ 2).rpow_const fun ξ ↦
      Or.inl (by positivity)).aestronglyMeasurable).mul hMeas
  let hm_bound := mulLp_bound_of_sobolev E hB0 hBound
  let g : Lp ℂ 2 (volume : Measure E) := mulLpReal m hm_meas B hB0 hm_bound u.halfFourier
  have hg_symm := conj_reflection_realSmul_ae m
    (by filter_upwards [hEven] with ξ hξ; dsimp only [m]; rw [norm_neg, hξ])
    u.halfFourier g u.conj_reflection_halfFourier
    (coeFn_mulLpReal_ae m hm_meas B hB0 hm_bound u.halfFourier)
  obtain ⟨v₀, hv₀⟩ := exists_ofRealLp_of_conj_reflection hg_symm
  have hre : Complex.reCLM.compLpL 2 (volume : Measure E)
      ((Lp.bochnerPlancherelEquiv E ℂ).symm g) = v₀ := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL ((Lp.bochnerPlancherelEquiv E ℂ).symm g),
      Complex.ofRealCLM.coeFn_compLpL v₀, Lp.ext_iff.mp hv₀] with x hx1 hx2 hx3
    rw [hx1, Complex.reCLM_apply, ← hx3, hx2, Complex.ofRealCLM_apply, Complex.ofReal_re]
  have hbh : (mkAngularMultiplierCLM E s₁ s₂ σ hMeas hEven B hB0 hBound u).besselHalf = v₀ := by
    dsimp [mkAngularMultiplierCLM, RealAngularSobolev.besselHalfCLE]
    exact hre
  have hhf_eq : (mkAngularMultiplierCLM E s₁ s₂ σ hMeas hEven B hB0 hBound u).halfFourier = g := by
    rw [RealAngularSobolev.halfFourier, hbh, hv₀, (Lp.bochnerPlancherelEquiv E ℂ).apply_symm_apply]
  rw [hhf_eq]
  exact coeFn_mulLpReal_ae m hm_meas B hB0 hm_bound u.halfFourier

variable {E} in
/-- Action of `mkAngularMultiplierCLM` on the angular-frequency Fourier transform:
`((mkAngularMultiplierCLM ... u).fourier : E → ℂ) =ᵐ[volume] fun ξ ↦ σ ξ • u.fourier ξ`. -/
theorem mkAngularMultiplierCLM_fourier_ae
    (s₁ s₂ : ℝ) (σ : E → ℝ) (hMeas : AEStronglyMeasurable σ volume)
    (hEven : ∀ᵐ ξ ∂volume, σ (-ξ) = σ ξ) (B : ℝ) (hB0 : 0 ≤ B)
    (hBound : ∀ᵐ ξ ∂volume, (1 + ‖ξ‖ ^ 2) ^ s₂ * σ ξ ^ 2 ≤ B ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s₁)
    (u : RealAngularSobolev E s₁) :
    ((mkAngularMultiplierCLM E s₁ s₂ σ hMeas hEven B hB0 hBound u).fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ σ ξ • u.fourier ξ := by
  filter_upwards [(mkAngularMultiplierCLM E s₁ s₂ σ hMeas hEven B hB0 hBound u).fourier_ae_eq,
    mkAngularMultiplierCLM_halfFourier_ae E s₁ s₂ σ hMeas hEven B hB0 hBound u,
    u.fourier_ae_eq] with ξ h1 h2 h3
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [h1, h2, h3, smul_smul, smul_smul]
  congr 1
  have hexp : (1 + ‖ξ‖ ^ 2) ^ (-s₂ / 2) * ((1 + ‖ξ‖ ^ 2) ^ ((s₂ - s₁) / 2) * σ ξ) =
      σ ξ * (1 + ‖ξ‖ ^ 2) ^ (-s₁ / 2) := by
    rw [mul_comm ((1 + ‖ξ‖ ^ 2) ^ ((s₂ - s₁) / 2)) (σ ξ), ← mul_assoc, mul_comm _ (σ ξ),
      mul_assoc, ← Real.rpow_add hpos]
    congr 2
    ring
  rw [hexp]

variable {E} in
/-- Operator norm bound `‖mkAngularMultiplierCLM ... u‖ ≤ B * ‖u‖`. -/
theorem norm_mkAngularMultiplierCLM_le
    (s₁ s₂ : ℝ) (σ : E → ℝ) (hMeas : AEStronglyMeasurable σ volume)
    (hEven : ∀ᵐ ξ ∂volume, σ (-ξ) = σ ξ) (B : ℝ) (hB0 : 0 ≤ B)
    (hBound : ∀ᵐ ξ ∂volume, (1 + ‖ξ‖ ^ 2) ^ s₂ * σ ξ ^ 2 ≤ B ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s₁)
    (u : RealAngularSobolev E s₁) :
    ‖mkAngularMultiplierCLM E s₁ s₂ σ hMeas hEven B hB0 hBound u‖ ≤ B * ‖u‖ := by
  have hsq : ‖mkAngularMultiplierCLM E s₁ s₂ σ hMeas hEven B hB0 hBound u‖ ^ 2 ≤ (B * ‖u‖) ^ 2 := by
    let v := mkAngularMultiplierCLM E s₁ s₂ σ hMeas hEven B hB0 hBound u
    change ‖v‖ ^ 2 ≤ (B * ‖u‖) ^ 2
    rw [← RealAngularSobolev.integral_weighted_norm_sq_fourier v,
      mul_pow, ← RealAngularSobolev.integral_weighted_norm_sq_fourier u, ← integral_const_mul]
    refine integral_mono_ae (RealAngularSobolev.integrable_weighted_norm_sq_fourier v)
      ((RealAngularSobolev.integrable_weighted_norm_sq_fourier u).const_mul (B ^ 2)) ?_
    filter_upwards [mkAngularMultiplierCLM_fourier_ae s₁ s₂ σ hMeas hEven B hB0 hBound u, hBound]
      with ξ hvξ hBξ
    rw [hvξ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    calc
      (1 + ‖ξ‖ ^ 2) ^ s₂ * (σ ξ ^ 2 * ‖u.fourier ξ‖ ^ 2)
          = ((1 + ‖ξ‖ ^ 2) ^ s₂ * σ ξ ^ 2) * ‖u.fourier ξ‖ ^ 2 := by ring
      _ ≤ (B ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s₁) * ‖u.fourier ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hBξ (sq_nonneg _)
      _ = B ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ s₁ * ‖u.fourier ξ‖ ^ 2) := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg u))).mp hsq

variable {E}

/-- Transport `RealAngularSobolev E s₁` along an equality of Sobolev orders `s₁ = s₂`. -/
def copy {s₁ s₂ : ℝ} (u : RealAngularSobolev E s₁) (_h : s₁ = s₂) :
    RealAngularSobolev E s₂ :=
  ⟨u.besselHalf⟩

@[simp] theorem copy_besselHalf {s₁ s₂ : ℝ} (u : RealAngularSobolev E s₁) (h : s₁ = s₂) :
    (u.copy h).besselHalf = u.besselHalf := rfl

@[simp] theorem norm_copy {s₁ s₂ : ℝ} (u : RealAngularSobolev E s₁) (h : s₁ = s₂) :
    ‖u.copy h‖ = ‖u‖ := rfl

/-- Transport invariance of `RealAngularSobolev.fourier`. -/
theorem copy_fourier {s₁ s₂ : ℝ} (u : RealAngularSobolev E s₁) (h : s₁ = s₂) :
    (u.copy h).fourier = u.fourier := by subst h; rfl

variable (E) in
/-- Isometric equivalence transporting `RealAngularSobolev E s₁` along `s₁ = s₂`. -/
def copyCLE {s₁ s₂ : ℝ} (h : s₁ = s₂) :
    RealAngularSobolev E s₁ ≃ₗᵢ[ℝ] RealAngularSobolev E s₂ where
  toFun u := u.copy h; invFun v := v.copy h.symm
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
  norm_map' _ := rfl

variable (E) in
/-- Isometric equivalence `RealAngularSobolev E 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure E)`. -/
def toL2CLE : RealAngularSobolev E 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure E) :=
  besselHalfCLE (E := E) 0

variable (E) in
/-- Continuous inclusion `RealAngularSobolev E s₂ →L[ℝ] RealAngularSobolev E s₁` for `s₁ ≤ s₂`. -/
def toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    RealAngularSobolev E s₂ →L[ℝ] RealAngularSobolev E s₁ :=
  mkAngularMultiplierCLM E s₂ s₁ (fun _ ↦ 1) aestronglyMeasurable_const (.of_forall fun _ ↦ rfl)
    1 zero_le_one (.of_forall fun ξ ↦ by
      rw [one_pow, one_mul, mul_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) h)

/-- Almost-everywhere Fourier invariance under `RealAngularSobolev.toLower`. -/
theorem toLower_fourier_ae {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : RealAngularSobolev E s₂) :
    ((toLower E h u).fourier : E → ℂ) =ᵐ[volume] u.fourier := by
  filter_upwards [mkAngularMultiplierCLM_fourier_ae s₂ s₁ (fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const (.of_forall fun _ ↦ rfl) 1 zero_le_one _ u] with ξ hξ
  simpa [toLower] using hξ

variable (E) in
/-- **Whole-space spectral Bessel potential isomorphism**
`(I - Δ)^r : RealAngularSobolev E s ≃ₗᵢ[ℝ] RealAngularSobolev E (s - 2 * r)`. -/
def angularBesselEquiv (s r : ℝ) :
    RealAngularSobolev E s ≃ₗᵢ[ℝ] RealAngularSobolev E (s - 2 * r) where
  toFun u := ⟨u.besselHalf⟩; invFun v := ⟨v.besselHalf⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
  norm_map' _ := rfl

@[simp] theorem angularBesselEquiv_besselHalf (s r : ℝ) (u : RealAngularSobolev E s) :
    (angularBesselEquiv E s r u).besselHalf = u.besselHalf := rfl

@[simp] theorem angularBesselEquiv_symm_besselHalf (s r : ℝ)
    (v : RealAngularSobolev E (s - 2 * r)) :
    ((angularBesselEquiv E s r).symm v).besselHalf = v.besselHalf := rfl

/-- On the angular-frequency Fourier side, `(I - Δ)^r` multiplies `û(ξ)` by `(1 + ‖ξ‖²)^r` a.e. -/
theorem angularBesselEquiv_fourier_ae (s r : ℝ) (u : RealAngularSobolev E s) :
    ((angularBesselEquiv E s r u).fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ r : ℝ) • u.fourier ξ := by
  have hhalf : (angularBesselEquiv E s r u).halfFourier = u.halfFourier := rfl
  filter_upwards [(angularBesselEquiv E s r u).fourier_ae_eq, u.fourier_ae_eq] with ξ h1 h2
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [h1, hhalf, h2, smul_smul, ← Real.rpow_add hpos]
  congr 1; congr 1; ring

/-- Inverse Bessel potential `(I - Δ)^{-r}` multiplies `v̂(ξ)` by `(1 + ‖ξ‖²)^{-r}` a.e. -/
theorem angularBesselEquiv_symm_fourier_ae (s r : ℝ) (v : RealAngularSobolev E (s - 2 * r)) :
    (((angularBesselEquiv E s r).symm v).fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ ((1 + ‖ξ‖ ^ 2) ^ (-r) : ℝ) • v.fourier ξ := by
  have hhalf : ((angularBesselEquiv E s r).symm v).halfFourier = v.halfFourier := rfl
  filter_upwards [((angularBesselEquiv E s r).symm v).fourier_ae_eq, v.fourier_ae_eq] with ξ h1 h2
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [h1, hhalf, h2, smul_smul, ← Real.rpow_add hpos]
  congr 1; congr 1; ring

variable (E) in
/-- Whole-space spectral Laplacian
`Δ : RealAngularSobolev E (s + 2) →L[ℝ] RealAngularSobolev E s`,
acting on angular-frequency Fourier transforms by `-‖ξ‖²`. -/
def angularLaplacianCLM (s : ℝ) :
    RealAngularSobolev E (s + 2) →L[ℝ] RealAngularSobolev E s :=
  mkAngularMultiplierCLM E (s + 2) s (fun ξ : E ↦ -‖ξ‖ ^ 2)
    (by fun_prop : Continuous fun ξ : E ↦ -‖ξ‖ ^ 2).aestronglyMeasurable
    (.of_forall fun ξ ↦ by simp) 1 zero_le_one
    (.of_forall fun ξ ↦ by
      have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
      have hpow : (1 + ‖ξ‖ ^ 2) ^ (s + 2) = (1 + ‖ξ‖ ^ 2) ^ s * (1 + ‖ξ‖ ^ 2) ^ 2 := by
        rw [← Real.rpow_natCast (1 + ‖ξ‖ ^ 2) 2, ← Real.rpow_add hpos]
        norm_num
      have hsq : (-‖ξ‖ ^ 2) ^ 2 ≤ (1 + ‖ξ‖ ^ 2) ^ 2 := by
        rw [neg_sq]
        exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) 2
      rw [one_pow, one_mul, hpow]
      exact mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hpos.le _))

/-- Fourier multiplier identity for the whole-space Laplacian:
`F_B[Δu](ξ) = -‖ξ‖² F_B[u](ξ)` almost everywhere on `E`. -/
theorem angularLaplacianCLM_fourier_ae (s : ℝ) (u : RealAngularSobolev E (s + 2)) :
    ((angularLaplacianCLM E s u).fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (-‖ξ‖ ^ 2 : ℝ) • u.fourier ξ :=
  mkAngularMultiplierCLM_fourier_ae (s + 2) s (fun ξ : E ↦ -‖ξ‖ ^ 2) _ _ 1 zero_le_one _ u

/-- Operator identity `(I - Δ)^1 u = u - Δ u` on `RealAngularSobolev E (s + 2)`. -/
theorem angularBesselEquiv_one_eq_sub_laplacian (s : ℝ) (u : RealAngularSobolev E (s + 2)) :
    (angularBesselEquiv E (s + 2) 1 u).copy (by ring) =
      toLower E (by linarith : s ≤ s + 2) u - angularLaplacianCLM E s u := by
  apply eq_of_fourier_ae_eq
  have hcopy : ((angularBesselEquiv E (s + 2) 1 u).copy (by ring : s + 2 - 2 * 1 = s)).fourier =
      (angularBesselEquiv E (s + 2) 1 u).fourier := copy_fourier _ _
  have hsub : ((toLower E (by linarith : s ≤ s + 2) u - angularLaplacianCLM E s u).fourier :
      E → ℂ) =ᵐ[volume]
      fun ξ ↦ ((toLower E (by linarith : s ≤ s + 2) u).fourier : E → ℂ) ξ -
        ((angularLaplacianCLM E s u).fourier : E → ℂ) ξ := by
    rw [fourier_sub]; exact AEEqFun.coeFn_sub _ _
  filter_upwards [angularBesselEquiv_fourier_ae (s + 2) 1 u, hsub,
    toLower_fourier_ae (by linarith : s ≤ s + 2) u,
    angularLaplacianCLM_fourier_ae s u] with ξ hB hs hlow hlap
  rw [hcopy, hB, hs, hlow, hlap, Real.rpow_one, add_smul, one_smul, neg_smul, sub_neg_eq_add]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma rpow_order_mul_sq_euc {s₁ s₂ : ℝ} (ξ : E) :
    (1 + ‖ξ‖ ^ 2) ^ s₂ * ((1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2)) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ s₁ := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2)) 2,
    ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
  congr 1; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma rpow_inv_order_mul_sq_euc {s₁ s₂ : ℝ} (ξ : E) :
    (1 + ‖ξ‖ ^ 2) ^ s₁ * (((1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2))⁻¹) ^ 2 = (1 + ‖ξ‖ ^ 2) ^ s₂ := by
  have hpos := one_add_norm_sq_rpow_pos ξ ((s₁ - s₂) / 2)
  rw [← rpow_order_mul_sq_euc (E := E) (s₁ := s₁) (s₂ := s₂) ξ]
  field_simp [hpos.ne']

/-- Nonnegativity of upper symbol constant `C` from a.e. two-sided Bessel symbol bounds. -/
theorem nonneg_upper_of_symbol_bounds_ae {s₁ s₂ : ℝ} (σ : E → ℝ) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ σ ξ)
    (hUpper : ∀ᵐ ξ ∂volume, σ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2)) :
    0 ≤ C := by
  obtain ⟨ξ, hξL, hξU⟩ := (hLower.and hUpper).exists
  have h0 := hξL.trans hξU
  have hp := one_add_norm_sq_rpow_pos ξ ((s₁ - s₂) / 2)
  nlinarith [hc, h0, hp]

/-- Forward Sobolev symbol bound `(1 + ‖ξ‖²)^s₂ * σ(ξ)² ≤ C² * (1 + ‖ξ‖²)^s₁` a.e. -/
theorem fwd_bound_of_symbol_bounds_ae {s₁ s₂ : ℝ} (σ : E → ℝ) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ σ ξ)
    (hUpper : ∀ᵐ ξ ∂volume, σ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2)) :
    ∀ᵐ ξ ∂volume, (1 + ‖ξ‖ ^ 2) ^ s₂ * σ ξ ^ 2 ≤ C ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s₁ := by
  filter_upwards [hLower, hUpper] with ξ hξL hξU
  have hσ_pos : 0 < σ ξ := lt_of_lt_of_le (mul_pos hc (one_add_norm_sq_rpow_pos ξ _)) hξL
  have hσ2 : σ ξ ^ 2 ≤ C ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2)) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hσ_pos.le hξU 2
  have h1 := mul_le_mul_of_nonneg_left hσ2 (one_add_norm_sq_rpow_pos ξ s₂).le
  rw [← mul_assoc, mul_comm ((1 + ‖ξ‖ ^ 2) ^ s₂) (C ^ 2), mul_assoc,
    rpow_order_mul_sq_euc (E := E) (s₁ := s₁) (s₂ := s₂) ξ] at h1
  exact h1

/-- Inverse Sobolev symbol bound `(1 + ‖ξ‖²)^s₁ * σ(ξ)⁻² ≤ c⁻² * (1 + ‖ξ‖²)^s₂` a.e. -/
theorem inv_bound_of_symbol_bounds_ae {s₁ s₂ : ℝ} (σ : E → ℝ) {c : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ σ ξ) :
    ∀ᵐ ξ ∂volume, (1 + ‖ξ‖ ^ 2) ^ s₁ * ((σ ξ)⁻¹) ^ 2 ≤ (c⁻¹) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ s₂ := by
  filter_upwards [hLower] with ξ hξL
  have hσ_pos : 0 < σ ξ := lt_of_lt_of_le (mul_pos hc (one_add_norm_sq_rpow_pos ξ _)) hξL
  have hinv_le : (σ ξ)⁻¹ ≤ c⁻¹ * ((1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2))⁻¹ := by
    rw [← mul_inv]; exact inv_anti₀ (mul_pos hc (one_add_norm_sq_rpow_pos ξ _)) hξL
  have hσ2 : ((σ ξ)⁻¹) ^ 2 ≤ (c⁻¹) ^ 2 * (((1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2))⁻¹) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hσ_pos.le) hinv_le 2
  have h1 := mul_le_mul_of_nonneg_left hσ2 (one_add_norm_sq_rpow_pos ξ s₁).le
  rw [← mul_assoc, mul_comm ((1 + ‖ξ‖ ^ 2) ^ s₁) ((c⁻¹) ^ 2), mul_assoc,
    rpow_inv_order_mul_sq_euc (E := E) (s₁ := s₁) (s₂ := s₂) ξ] at h1
  exact h1

variable (E) in
/-- General positive even Fourier multiplier isomorphism
`RealAngularSobolev E s₁ ≃L[ℝ] RealAngularSobolev E s₂` for arbitrary real orders `s₁ s₂ : ℝ`
and measurable symbol `σ : E → ℝ` bounded a.e. between `c (1 + ‖ξ‖²)^((s₁ - s₂)/2)` and
`C (1 + ‖ξ‖²)^((s₁ - s₂)/2)` (`0 < c`). -/
def angularMultiplierCLE (s₁ s₂ : ℝ) (σ : E → ℝ) (hMeas : AEStronglyMeasurable σ volume)
    (hEven : ∀ᵐ ξ ∂volume, σ (-ξ) = σ ξ) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ σ ξ)
    (hUpper : ∀ᵐ ξ ∂volume, σ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2)) :
    RealAngularSobolev E s₁ ≃L[ℝ] RealAngularSobolev E s₂ :=
  let fwdCLM : RealAngularSobolev E s₁ →L[ℝ] RealAngularSobolev E s₂ :=
    mkAngularMultiplierCLM E s₁ s₂ σ hMeas hEven C
      (nonneg_upper_of_symbol_bounds_ae σ hc hLower hUpper)
      (fwd_bound_of_symbol_bounds_ae σ hc hLower hUpper)
  let invCLM : RealAngularSobolev E s₂ →L[ℝ] RealAngularSobolev E s₁ :=
    mkAngularMultiplierCLM E s₂ s₁ (fun ξ ↦ (σ ξ)⁻¹) hMeas.aemeasurable.inv.aestronglyMeasurable
      (by filter_upwards [hEven] with ξ hξ; rw [hξ])
      c⁻¹ (inv_nonneg.mpr hc.le) (inv_bound_of_symbol_bounds_ae σ hc hLower)
  { __ := fwdCLM
    invFun := invCLM
    left_inv := fun u ↦ by
      apply eq_of_fourier_ae_eq
      have h1 := mkAngularMultiplierCLM_fourier_ae s₂ s₁ (fun ξ ↦ (σ ξ)⁻¹)
        hMeas.aemeasurable.inv.aestronglyMeasurable
        (by filter_upwards [hEven] with ξ hξ; rw [hξ]) c⁻¹ (inv_nonneg.mpr hc.le)
        (inv_bound_of_symbol_bounds_ae σ hc hLower) (fwdCLM u)
      have h2 := mkAngularMultiplierCLM_fourier_ae s₁ s₂ σ hMeas hEven C
        (nonneg_upper_of_symbol_bounds_ae σ hc hLower hUpper)
        (fwd_bound_of_symbol_bounds_ae σ hc hLower hUpper) u
      filter_upwards [h1, h2, hLower] with ξ h1ξ h2ξ hξL
      have hσ_pos : 0 < σ ξ := lt_of_lt_of_le (mul_pos hc (one_add_norm_sq_rpow_pos ξ _)) hξL
      change ((invCLM (fwdCLM u)).fourier : E → ℂ) ξ = _
      dsimp only [invCLM, fwdCLM] at h1ξ h2ξ ⊢
      rw [h1ξ, h2ξ, smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul]
    right_inv := fun v ↦ by
      apply eq_of_fourier_ae_eq
      have h1 := mkAngularMultiplierCLM_fourier_ae s₁ s₂ σ hMeas hEven C
        (nonneg_upper_of_symbol_bounds_ae σ hc hLower hUpper)
        (fwd_bound_of_symbol_bounds_ae σ hc hLower hUpper) (invCLM v)
      have h2 := mkAngularMultiplierCLM_fourier_ae s₂ s₁ (fun ξ ↦ (σ ξ)⁻¹)
        hMeas.aemeasurable.inv.aestronglyMeasurable
        (by filter_upwards [hEven] with ξ hξ; rw [hξ]) c⁻¹ (inv_nonneg.mpr hc.le)
        (inv_bound_of_symbol_bounds_ae σ hc hLower) v
      filter_upwards [h1, h2, hLower] with ξ h1ξ h2ξ hξL
      have hσ_pos : 0 < σ ξ := lt_of_lt_of_le (mul_pos hc (one_add_norm_sq_rpow_pos ξ _)) hξL
      change ((fwdCLM (invCLM v)).fourier : E → ℂ) ξ = _
      dsimp only [fwdCLM, invCLM] at h1ξ h2ξ ⊢
      rw [h1ξ, h2ξ, smul_smul, mul_inv_cancel₀ hσ_pos.ne', one_smul]
    continuous_toFun := fwdCLM.continuous
    continuous_invFun := invCLM.continuous }

/-- Forward Fourier action of `angularMultiplierCLE`: `(F u)̂(ξ) = σ(ξ) û(ξ)` a.e. -/
theorem angularMultiplierCLE_fourier_ae {s₁ s₂ : ℝ} (σ : E → ℝ)
    (hMeas : AEStronglyMeasurable σ volume) (hEven : ∀ᵐ ξ ∂volume, σ (-ξ) = σ ξ) {c C : ℝ}
    (hc : 0 < c) (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ σ ξ)
    (hUpper : ∀ᵐ ξ ∂volume, σ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2))
    (u : RealAngularSobolev E s₁) :
    ((angularMultiplierCLE E s₁ s₂ σ hMeas hEven hc hLower hUpper u).fourier : E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ σ ξ • u.fourier ξ :=
  mkAngularMultiplierCLM_fourier_ae s₁ s₂ σ hMeas hEven C
    (nonneg_upper_of_symbol_bounds_ae σ hc hLower hUpper)
    (fwd_bound_of_symbol_bounds_ae σ hc hLower hUpper) u

/-- Inverse Fourier division law of `angularMultiplierCLE`:
`(F⁻¹ g)̂(ξ) = σ(ξ)⁻¹ ĝ(ξ)` a.e. -/
theorem angularMultiplierCLE_symm_fourier_ae {s₁ s₂ : ℝ} (σ : E → ℝ)
    (hMeas : AEStronglyMeasurable σ volume) (hEven : ∀ᵐ ξ ∂volume, σ (-ξ) = σ ξ) {c C : ℝ}
    (hc : 0 < c) (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ σ ξ)
    (hUpper : ∀ᵐ ξ ∂volume, σ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2))
    (v : RealAngularSobolev E s₂) :
    (((angularMultiplierCLE E s₁ s₂ σ hMeas hEven hc hLower hUpper).symm v).fourier :
        E → ℂ) =ᵐ[volume]
      fun ξ : E ↦ (σ ξ)⁻¹ • v.fourier ξ :=
  mkAngularMultiplierCLM_fourier_ae s₂ s₁ (fun ξ ↦ (σ ξ)⁻¹)
    hMeas.aemeasurable.inv.aestronglyMeasurable
    (by filter_upwards [hEven] with ξ hξ; rw [hξ]) c⁻¹ (inv_nonneg.mpr hc.le)
    (inv_bound_of_symbol_bounds_ae σ hc hLower) v

/-- Operator norm bound `‖F u‖ ≤ C * ‖u‖` for `angularMultiplierCLE`. -/
theorem norm_angularMultiplierCLE_le {s₁ s₂ : ℝ} (σ : E → ℝ) (hMeas : AEStronglyMeasurable σ volume)
    (hEven : ∀ᵐ ξ ∂volume, σ (-ξ) = σ ξ) {c C : ℝ} (hc : 0 < c)
    (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ σ ξ)
    (hUpper : ∀ᵐ ξ ∂volume, σ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2))
    (u : RealAngularSobolev E s₁) :
    ‖angularMultiplierCLE E s₁ s₂ σ hMeas hEven hc hLower hUpper u‖ ≤ C * ‖u‖ :=
  norm_mkAngularMultiplierCLM_le s₁ s₂ σ hMeas hEven C
    (nonneg_upper_of_symbol_bounds_ae σ hc hLower hUpper)
    (fwd_bound_of_symbol_bounds_ae σ hc hLower hUpper) u

/-- Inverse operator norm bound `‖F⁻¹ v‖ ≤ c⁻¹ * ‖v‖` for `angularMultiplierCLE`. -/
theorem norm_angularMultiplierCLE_symm_le {s₁ s₂ : ℝ} (σ : E → ℝ)
    (hMeas : AEStronglyMeasurable σ volume) (hEven : ∀ᵐ ξ ∂volume, σ (-ξ) = σ ξ) {c C : ℝ}
    (hc : 0 < c) (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ σ ξ)
    (hUpper : ∀ᵐ ξ ∂volume, σ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2))
    (v : RealAngularSobolev E s₂) :
    ‖(angularMultiplierCLE E s₁ s₂ σ hMeas hEven hc hLower hUpper).symm v‖ ≤ c⁻¹ * ‖v‖ :=
  norm_mkAngularMultiplierCLM_le s₂ s₁ (fun ξ ↦ (σ ξ)⁻¹)
    hMeas.aemeasurable.inv.aestronglyMeasurable
    (by filter_upwards [hEven] with ξ hξ; rw [hξ]) c⁻¹ (inv_nonneg.mpr hc.le)
    (inv_bound_of_symbol_bounds_ae σ hc hLower) v

/-- Whole-space spectral preconditioning bound: preconditioning `F : H^{s₁}(E) ≃L[ℝ] H^{s₂}(E)` by
`(I - Δ)^{(-(s₁ - s₂)/2)}` yields `‖P u‖ ≤ C * ‖u‖` and `‖P.symm u‖ ≤ c⁻¹ * ‖u‖`. -/
theorem angularPreconditioned_norm_le {s₁ s₂ : ℝ} (σ : E → ℝ)
    (hMeas : AEStronglyMeasurable σ volume) (hEven : ∀ᵐ ξ ∂volume, σ (-ξ) = σ ξ) {c C : ℝ}
    (hc : 0 < c) (hLower : ∀ᵐ ξ ∂volume, c * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2) ≤ σ ξ)
    (hUpper : ∀ᵐ ξ ∂volume, σ ξ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₂) / 2))
    (u : RealAngularSobolev E s₁) :
    let F := angularMultiplierCLE E s₁ s₂ σ hMeas hEven hc hLower hUpper
    let Binv := angularBesselEquiv E s₂ (-(s₁ - s₂) / 2)
    ‖(Binv (F u)).copy (by ring : s₂ - 2 * (-(s₁ - s₂) / 2) = s₁)‖ ≤ C * ‖u‖ ∧
      ‖F.symm (Binv.symm (u.copy (by ring : s₁ = s₂ - 2 * (-(s₁ - s₂) / 2))))‖ ≤ c⁻¹ * ‖u‖ := by
  intro F Binv
  have hCopy : s₁ = s₂ - 2 * (-(s₁ - s₂) / 2) := by ring
  refine ⟨?_, ?_⟩
  · rw [norm_copy, Binv.norm_map]
    exact norm_angularMultiplierCLE_le σ hMeas hEven hc hLower hUpper u
  · have h1 := norm_angularMultiplierCLE_symm_le σ hMeas hEven hc hLower hUpper
      (Binv.symm (u.copy hCopy))
    rwa [Binv.symm.norm_map, norm_copy] at h1

end MultipliersAndEquivalences

end RealAngularSobolev

end RealAngularSobolevSpace

end Optimization
