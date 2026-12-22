module

public import PaperLib.Analysis.PDE.PeriodicStokes
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Bases
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Order.Northcott.Enumeration

/-!
# Periodic Stokes Eigenbasis and Galerkin Projections

This module constructs the frequency-ordered orthonormal Stokes eigenbasis on the scaled
$d$-dimensional periodic box $[0, L]^d$ (`2 ≤ d`, `0 < L`), its $H^1$ lift and normalized $H^1$
eigenbasis, separability of `PeriodicSolenoidalL2 d L` and `PeriodicSolenoidalH1 d L`, the
explicit count of unit-frequency modes in $d = 3$, and finite-dimensional Galerkin projections
onto the first $m$ Stokes modes in $H$ and $V$.

## Main declarations

* `UnitAddTorus.IsPosWavevec`: canonical half-space of nonzero integer wavevectors with positive
  first nonzero coordinate.
* `UnitAddTorus.stokesEigenbasis`, `UnitAddTorus.stokesEigenFreq`,
  `UnitAddTorus.stokesEigenvalue`, `UnitAddTorus.monotone_stokesEigenvalue`,
  `UnitAddTorus.tendsto_stokesEigenvalue_atTop`: ordered orthonormal Stokes eigenbasis of
  `PeriodicSolenoidalL2 d L`.
* `UnitAddTorus.stokesEigenbasisSmoothRep`,
  `UnitAddTorus.stokesEigenbasisSmoothRep_self_convection_eq_zero`: $C^\infty$ representatives
  of Stokes modes with pointwise divergence-free and shear self-convection cancellation.
* `UnitAddTorus.stokesEigenbasisH1`, `UnitAddTorus.stokesEigenbasisH1Normalized`,
  `UnitAddTorus.instSeparableSpacePeriodicSolenoidalL2`,
  `UnitAddTorus.instSeparableSpacePeriodicSolenoidalH1`: Stokes eigenbasis in
  `PeriodicSolenoidalH1 d L` and separability of $H$ and $V$.
* `UnitAddTorus.stokesEigenvalue_two_pi_three_eq_one_iff`,
  `UnitAddTorus.mem_span_first_twelve_of_freq_eq_one`: unit-frequency modes in $d = 3$,
  $L = 2\pi$ lie in the span of the first $12$ basis modes.
* `UnitAddTorus.galerkinProj`, `UnitAddTorus.galerkinProjH1`,
  `UnitAddTorus.norm_sq_galerkinProjH1_le`, `UnitAddTorus.tendsto_galerkinProjH1`: orthogonal
  Galerkin projections in $H$ and $V$, compatibility, inverse Poincaré bound, and strong
  convergence as $m \to \infty$.

## References

* Dixi Wang, Cheng Yu, *Learning operators for identifying weak solutions to the Navier-Stokes
  equations*, arXiv:2306.10685 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

namespace UnitAddTorus

/-! ### 1. Positive Half-Space, Polarization Frames, and Fourier Mode Helpers -/

section EigenbasisHelpers

/-- Positive half-space $K_+ \subset \mathbb{Z}^d \setminus \{0\}$ of wavevectors whose first
nonzero coordinate is positive. -/
def IsPosWavevec {d : ℕ} (k : Fin d → ℤ) : Prop :=
  ∃ i : Fin d, 0 < k i ∧ ∀ j : Fin d, j < i → k j = 0

/-- Definitional unfolding of `IsPosWavevec`. -/
theorem isPosWavevec_def {d : ℕ} (k : Fin d → ℤ) :
    IsPosWavevec k ↔ ∃ i : Fin d, 0 < k i ∧ ∀ j : Fin d, j < i → k j = 0 := by rfl

/-- Characterization of `IsPosWavevec`. -/
@[simp, grind =]
theorem isPosWavevec_iff {d : ℕ} (k : Fin d → ℤ) :
    IsPosWavevec k ↔ ∃ i : Fin d, 0 < k i ∧ ∀ j : Fin d, j < i → k j = 0 := by rfl

/-- Any wavevector in `IsPosWavevec` is nonzero. -/
theorem IsPosWavevec.ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : IsPosWavevec k) : k ≠ 0 :=
  let ⟨i, hi, _⟩ := hk
  fun h0 ↦ absurd (congrFun h0 i) (by simp only [Pi.zero_apply]; omega)

/-- If `k` lies in `IsPosWavevec`, then `-k` does not. -/
theorem IsPosWavevec.not_neg {d : ℕ} {k : Fin d → ℤ} (hk : IsPosWavevec k) :
    ¬ IsPosWavevec (-k) := by
  rintro ⟨i₂, hi₂, hmin₂⟩; obtain ⟨i₁, hi₁, hmin₁⟩ := hk
  rcases lt_trichotomy i₁ i₂ with h | rfl | h
  · have := hmin₂ i₁ h; simp only [Pi.neg_apply, neg_eq_zero] at this; omega
  · simp only [Pi.neg_apply] at hi₂; omega
  · have := hmin₁ i₂ h; simp only [Pi.neg_apply] at hi₂; omega

/-- Every nonzero wavevector `k : Fin d → ℤ` satisfies `IsPosWavevec k ∨ IsPosWavevec (-k)`. -/
theorem isPosWavevec_or_neg {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    IsPosWavevec k ∨ IsPosWavevec (-k) := by
  classical
  let s : Finset (Fin d) := Finset.univ.filter fun j ↦ k j ≠ 0
  have hs : s.Nonempty := Finset.ne_empty_iff_nonempty.1 fun hne ↦
    hk (funext fun j ↦ by simpa [s] using Finset.eq_empty_iff_forall_notMem.1 hne j)
  let i := s.min' hs
  have hki : k i ≠ 0 := (Finset.mem_filter.1 (Finset.min'_mem s hs)).2
  have hmin : ∀ j < i, k j = 0 := fun j hj ↦ by
    by_contra hkj
    exact (Finset.min'_le s j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hkj⟩)).not_gt hj
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · exact Or.inr ⟨i, by simp [hlt], fun j hj ↦ by simp [hmin j hj]⟩
  · exact Or.inl ⟨i, hgt, hmin⟩

private theorem ne_neg_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : k ≠ -k := fun h ↦
  hk (funext fun i ↦ eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))

private def kVec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (k i : ℝ)

private def kPerp {d : ℕ} (k : Fin d → ℤ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Submodule.span ℝ {kVec k})ᗮ

private theorem mem_kPerp_iff {d : ℕ} (k : Fin d → ℤ) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ kPerp k ↔ ∑ i : Fin d, (k i : ℝ) * v.ofLp i = 0 := by
  rw [kPerp, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, kVec]

private theorem finrank_kPerp {d : ℕ} (hd : 1 ≤ d) {k : Fin d → ℤ} (hk : k ≠ 0) :
    Module.finrank ℝ (kPerp k) = d - 1 := by
  refine Submodule.finrank_add_finrank_orthogonal' ?_
  have hne : kVec k ≠ 0 := fun h ↦ hk (funext fun i ↦ by
    simpa [kVec] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) h)
  rw [finrank_span_singleton hne, finrank_euclideanSpace_fin]; omega

private def kPerpBasis {d : ℕ} (hd : 1 ≤ d) {k : Fin d → ℤ} (hk : k ≠ 0) :
    OrthonormalBasis (Fin (d - 1)) ℝ (kPerp k) :=
  (stdOrthonormalBasis ℝ (kPerp k)).reindex (finCongr (finrank_kPerp hd hk))

private theorem eq_zero_of_mem_kPerp_of_sum_eq_zero {d : ℕ} (hd : 1 ≤ d) {k : Fin d → ℤ}
    (hk : k ≠ 0) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ kPerp k)
    (hperp : ∀ j : Fin (d - 1),
      ∑ i : Fin d, (kPerpBasis hd hk j : EuclideanSpace ℝ (Fin d)).ofLp i * v.ofLp i = 0) :
    v = 0 := by
  have hv0 : (⟨v, hv⟩ : kPerp k) = 0 := (kPerpBasis hd hk).repr.injective <| by
    ext j
    rw [(kPerpBasis hd hk).repr_apply_apply, map_zero, PiLp.zero_apply, Submodule.coe_inner,
      PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← hperp j]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  exact congrArg Subtype.val hv0

private abbrev StokesWaveIndex (d : ℕ) : Type :=
  {k : Fin d → ℤ // IsPosWavevec k} × Bool × Fin (d - 1)

private def pol (d : ℕ) (hd : 2 ≤ d) (α : StokesWaveIndex d) (i : Fin d) : ℝ :=
  (kPerpBasis (by omega) α.1.property.ne_zero α.2.2 : EuclideanSpace ℝ (Fin d)).ofLp i

private theorem sum_k_mul_pol (d : ℕ) (hd : 2 ≤ d) (α : StokesWaveIndex d) :
    ∑ i : Fin d, (α.1.val i : ℝ) * pol d hd α i = 0 :=
  (mem_kPerp_iff α.1.val _).1 (kPerpBasis (by omega) α.1.property.ne_zero α.2.2).property

private theorem infinite_stokesWaveIndex {d : ℕ} (hd : 2 ≤ d) : Infinite (StokesWaveIndex d) :=
  have h1 : 0 < d := by omega
  Infinite.of_injective (fun n : ℕ ↦
      (⟨fun i ↦ if i = ⟨0, h1⟩ then (n : ℤ) + 1 else 0,
        ⟨⟨0, h1⟩, by simp, fun j hj ↦ by simp [Fin.ne_of_lt hj]⟩⟩, false, ⟨0, by omega⟩))
    fun a b hab ↦ by
      have h0 := congrArg (fun α : StokesWaveIndex d ↦ α.1.val ⟨0, h1⟩) hab
      simp only [↓reduceIte] at h0; omega

private theorem torusCoeff_realMode_ne_zero {d : ℕ} (c s : ℝ) {k : Fin d → ℤ} (hk : k ≠ 0)
    (n : Fin d → ℤ) :
    let f : UnitAddTorus (Fin d) → ℝ := fun x ↦ c * (mFourier k x).re - s * (mFourier k x).im
    torusCosCoeff f n = (if n = k ∨ n = -k then c / 2 else 0) ∧
    torusSinCoeff f n = (if n = k then s / 2 else if n = -k then -s / 2 else 0) := by
  intro f
  have hsplit (x : UnitAddTorus (Fin d)) : ((f x : ℝ) : ℂ) =
      (((c : ℂ) + s * I) * mFourier k x + ((c : ℂ) - s * I) * mFourier (-k) x) / 2 := by
    have hre : (mFourier (-k) x).re = (mFourier k x).re := by rw [mFourier_neg]; simp
    have him : (mFourier (-k) x).im = -(mFourier k x).im := by rw [mFourier_neg]; simp
    refine Complex.ext ?_ (by simp [Complex.mul_im, Complex.add_im, Complex.sub_im, hre, him]; ring)
    change c * (mFourier k x).re - s * (mFourier k x).im = _
    simp [Complex.mul_re, Complex.add_re, Complex.sub_re, hre, him]
  have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) :=
    ((mFourier (-n)).continuous.mul (Complex.continuous_ofReal.comp
      (by dsimp [f]; fun_prop))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have mkI (a : ℂ) (m : Fin d → ℤ) :
      Integrable (fun x : UnitAddTorus (Fin d) ↦ a * mFourier m x) :=
    (continuous_const.mul (mFourier m).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hpair : ∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ) =
      (((c : ℂ) + s * I) * (if n = k then 1 else 0) +
        ((c : ℂ) - s * I) * (if n = -k then 1 else 0)) / 2 := by
    rw [show (fun x : UnitAddTorus (Fin d) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) = fun x ↦
        (((c : ℂ) + s * I) * mFourier (-n + k) x +
          ((c : ℂ) - s * I) * mFourier (-n + -k) x) / 2 from funext fun x ↦ by
        rw [hsplit x, mFourier_add, mFourier_add]; ring,
      integral_div, integral_add (mkI _ _) (mkI _ _), integral_const_mul, integral_const_mul,
      TauCeti.UnitAddTorus.integral_mFourier, TauCeti.UnitAddTorus.integral_mFourier,
      if_congr ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩ rfl rfl,
      if_congr ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩ rfl rfl]
  have hre : torusCosCoeff f n =
      (∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ)).re := by
    rw [torusCosCoeff_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_re])
  have him : torusSinCoeff f n =
      (∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ)).im := by
    rw [torusSinCoeff_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_im])
  rw [hre, him, hpair]
  have hkne := ne_neg_of_ne_zero hk
  by_cases h1 : n = k <;> by_cases h2 : n = -k <;> simp_all

private def mFourierTrig {d : ℕ} (b : Bool) (k : Fin d → ℤ) (z : UnitAddTorus (Fin d)) : ℝ :=
  if b then (mFourier k z).im else (mFourier k z).re

private theorem contDiff_torusLift_mFourierTrig {d : ℕ} (b : Bool) (k : Fin d → ℤ) :
    ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift (mFourierTrig b k)) := by
  have hm := TauCeti.UnitAddTorus.contDiff_mFourier_coe k
  cases b
  · exact (show TauCeti.UnitAddTorus.torusLift (mFourierTrig false k) = fun y ↦
        (mFourier k (fun i ↦ (y i : UnitAddCircle))).re from funext fun y ↦ by
      simp [TauCeti.UnitAddTorus.torusLift_apply, mFourierTrig]) ▸ Complex.reCLM.contDiff.comp hm
  · exact (show TauCeti.UnitAddTorus.torusLift (mFourierTrig true k) = fun y ↦
        (mFourier k (fun i ↦ (y i : UnitAddCircle))).im from funext fun y ↦ by
      simp [TauCeti.UnitAddTorus.torusLift_apply, mFourierTrig]) ▸ Complex.imCLM.contDiff.comp hm

private theorem torusPartDeriv_mFourier_re_im {d : ℕ} (k : Fin d → ℤ) (i : Fin d)
    (z : UnitAddTorus (Fin d)) :
    TauCeti.UnitAddTorus.torusPartDeriv (fun w ↦ (mFourier k w).re) i z =
      -(2 * Real.pi * (k i : ℝ)) * (mFourier k z).im ∧
    TauCeti.UnitAddTorus.torusPartDeriv (fun w ↦ (mFourier k w).im) i z =
      (2 * Real.pi * (k i : ℝ)) * (mFourier k z).re := by
  let α : ℂ := ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * I
  have hfun : (fun s : ℝ ↦ mFourier k (z + Pi.single i (s : UnitAddCircle))) =
      fun s : ℝ ↦ mFourier k z * cexp (α * (s : ℂ)) := funext fun s ↦ by
    rw [UnitAddTorus.mFourier_apply_add, show (Pi.single i (s : UnitAddCircle) :
        UnitAddTorus (Fin d)) = fun j ↦ (((Pi.single i s : Fin d → ℝ) j : ℝ) : UnitAddCircle) from
      funext fun j ↦ by by_cases hj : j = i <;> simp [hj],
      TauCeti.UnitAddTorus.mFourier_coe_apply]
    congr 2; rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp only [Pi.single_eq_same, α]; push_cast; ring
  have hexp : HasDerivAt (fun s : ℝ ↦ mFourier k (z + Pi.single i (s : UnitAddCircle)))
      (mFourier k z * α) 0 := hfun ▸ by
    simpa using ((HasDerivAt.cexp (by simpa using
      Complex.ofRealCLM.hasDerivAt.const_mul α)).congr_deriv (by simp)).const_mul (mFourier k z)
  rw [TauCeti.UnitAddTorus.torusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]
  change deriv (Complex.reCLM ∘ _) 0 = _ ∧ deriv (Complex.imCLM ∘ _) 0 = _
  rw [(Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hexp).deriv,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hexp).deriv]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, α]
  exact ⟨by ring, by ring⟩

private theorem torusPartDeriv_mFourierTrig {d : ℕ} (b : Bool) (k : Fin d → ℤ) (i : Fin d)
    (z : UnitAddTorus (Fin d)) :
    TauCeti.UnitAddTorus.torusPartDeriv (mFourierTrig b k) i z =
      2 * Real.pi * (k i : ℝ) * if b then (mFourier k z).re else -(mFourier k z).im := by
  cases b
  · rw [show mFourierTrig false k = fun w ↦ (mFourier k w).re from funext fun _ ↦ rfl,
      (torusPartDeriv_mFourier_re_im k i z).1]; simp
  · rw [show mFourierTrig true k = fun w ↦ (mFourier k w).im from funext fun _ ↦ rfl,
      (torusPartDeriv_mFourier_re_im k i z).2]; simp

private theorem scaledTorusPartDeriv_const_mul {d : ℕ} (L c : ℝ) {g : UnitAddTorus (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) (r : Fin d)
    (z : UnitAddTorus (Fin d)) :
    scaledTorusPartDeriv d L (fun w ↦ c * g w) r z = c * scaledTorusPartDeriv d L g r z := by
  have hd := ((TauCeti.UnitAddTorus.hasDerivAt_torus_single hg r z 0).const_mul c).deriv
  simp only [QuotientAddGroup.mk_zero, Pi.single_zero, add_zero] at hd
  rw [scaledTorusPartDeriv_apply, scaledTorusPartDeriv_apply,
    TauCeti.UnitAddTorus.torusPartDeriv_apply, hd]; ring

private def rawStokesModeSmooth (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (α : StokesWaveIndex d)
    (z : UnitAddTorus (Fin d)) (i : Fin d) : ℝ :=
  (pol d hd α i * Real.sqrt (2 / L ^ d)) * mFourierTrig α.2.1 α.1.val z

private theorem isSmoothPeriodicTorus_rawStokesModeSmooth (d : ℕ) (hd : 2 ≤ d) {L : ℝ}
    (hL : L ≠ 0) (α : StokesWaveIndex d) (i : Fin d) :
    IsSmoothPeriodicTorus d L (fun z ↦ rawStokesModeSmooth d hd L α z i) := by
  rw [isSmoothPeriodicTorus_iff_contDiff_torusLift hL]
  exact (show TauCeti.UnitAddTorus.torusLift (fun z ↦ rawStokesModeSmooth d hd L α z i) =
      fun y ↦ (pol d hd α i * Real.sqrt (2 / L ^ d)) *
        TauCeti.UnitAddTorus.torusLift (mFourierTrig α.2.1 α.1.val) y from funext fun y ↦ by
      simp [TauCeti.UnitAddTorus.torusLift_apply, rawStokesModeSmooth]) ▸
    contDiff_const.mul (contDiff_torusLift_mFourierTrig α.2.1 α.1.val)

private theorem integral_rawStokesModeSmooth_eq_zero (d : ℕ) (hd : 2 ≤ d) {L : ℝ} (hL : 0 ≤ L)
    (α : StokesWaveIndex d) (i : Fin d) :
    ∫ z, rawStokesModeSmooth d hd L α z i ∂(periodicBoxMeasure d L) = 0 := by
  rw [integral_periodicBoxMeasure_real hL]
  have hint : Integrable (mFourier α.1.val) (volume : Measure (UnitAddTorus (Fin d))) :=
    (mFourier α.1.val).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [rawStokesModeSmooth, integral_const_mul, mFourierTrig]
  cases α.2.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (fun x ↦ (mFourier α.1.val x).re) =
          fun x ↦ Complex.reCLM (mFourier α.1.val x) from rfl,
      Complex.reCLM.integral_comp_comm hint, TauCeti.UnitAddTorus.integral_mFourier,
      ite_eq_right_iff.mpr (fun h ↦ absurd h α.1.property.ne_zero), map_zero, mul_zero, mul_zero]
  · simp only [↓reduceIte]
    rw [show (fun x ↦ (mFourier α.1.val x).im) =
          fun x ↦ Complex.imCLM (mFourier α.1.val x) from rfl,
      Complex.imCLM.integral_comp_comm hint, TauCeti.UnitAddTorus.integral_mFourier,
      ite_eq_right_iff.mpr (fun h ↦ absurd h α.1.property.ne_zero), map_zero, mul_zero, mul_zero]

private theorem scaledTorusPartDeriv_rawStokesModeSmooth (d : ℕ) (hd : 2 ≤ d) (L : ℝ)
    (α : StokesWaveIndex d) (i r : Fin d) (z : UnitAddTorus (Fin d)) :
    scaledTorusPartDeriv d L (fun w ↦ rawStokesModeSmooth d hd L α w i) r z =
      pol d hd α i * Real.sqrt (2 / L ^ d) * (2 * Real.pi * (α.1.val r : ℝ) / L) *
        if α.2.1 then (mFourier α.1.val z).re else -(mFourier α.1.val z).im := by
  have hc : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift (mFourierTrig α.2.1 α.1.val)) :=
    (contDiff_torusLift_mFourierTrig α.2.1 α.1.val).of_le (by simp)
  change scaledTorusPartDeriv d L
      (fun w ↦ (pol d hd α i * Real.sqrt (2 / L ^ d)) * mFourierTrig α.2.1 α.1.val w) r z = _
  rw [scaledTorusPartDeriv_const_mul L _ hc r z, scaledTorusPartDeriv_apply,
    torusPartDeriv_mFourierTrig]; ring

private theorem smoothPeriodicDiv_rawStokesModeSmooth (d : ℕ) (hd : 2 ≤ d) (L : ℝ)
    (α : StokesWaveIndex d) (z : UnitAddTorus (Fin d)) :
    smoothPeriodicDiv d L (rawStokesModeSmooth d hd L α) z = 0 := by
  rw [smoothPeriodicDiv_apply]; simp_rw [scaledTorusPartDeriv_rawStokesModeSmooth d hd L α _ _ z]
  trans (Real.sqrt (2 / L ^ d) * (2 * Real.pi / L) *
      if α.2.1 then (mFourier α.1.val z).re else -(mFourier α.1.val z).im) *
      ∑ i : Fin d, (α.1.val i : ℝ) * pol d hd α i
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [sum_k_mul_pol, mul_zero]

private theorem self_convection_rawStokesModeSmooth (d : ℕ) (hd : 2 ≤ d) (L : ℝ)
    (α : StokesWaveIndex d) (z : UnitAddTorus (Fin d)) (i : Fin d) :
    ∑ r : Fin d, rawStokesModeSmooth d hd L α z r *
      scaledTorusPartDeriv d L (fun w ↦ rawStokesModeSmooth d hd L α w i) r z = 0 := by
  simp_rw [scaledTorusPartDeriv_rawStokesModeSmooth d hd L α i _ z, rawStokesModeSmooth,
    mFourierTrig]
  trans (pol d hd α i * (Real.sqrt (2 / L ^ d) * Real.sqrt (2 / L ^ d)) * (2 * Real.pi / L) *
      (if α.2.1 then (mFourier α.1.val z).im else (mFourier α.1.val z).re) *
      (if α.2.1 then (mFourier α.1.val z).re else -(mFourier α.1.val z).im)) *
      ∑ r : Fin d, (α.1.val r : ℝ) * pol d hd α r
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  · rw [sum_k_mul_pol, mul_zero]

private def rawStokesMode (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [hL : Fact (0 < L)]
    (α : StokesWaveIndex d) : PeriodicSolenoidalL2 d L :=
  let hcont (i : Fin d) :=
    (isSmoothPeriodicTorus_rawStokesModeSmooth d hd hL.out.ne' α i).continuous hL.out.ne'
  ⟨WithLp.toLp 2 fun i ↦ ((hcont i).memLp_of_hasCompactSupport (.of_compactSpace _)).toLp
      (fun z ↦ rawStokesModeSmooth d hd L α z i),
    (mem_periodicSolenoidalL2Submodule_iff _).2 <|
      (isPeriodicDivFree_iff_smoothPeriodicDiv_eq_zero hL.out (rawStokesModeSmooth d hd L α)
        (fun i ↦ (isSmoothPeriodicTorus_rawStokesModeSmooth d hd hL.out.ne' α i
          ).contDiff_one_torusLift hL.out.ne')
        (fun i ↦ ((hcont i).memLp_of_hasCompactSupport (.of_compactSpace _)).coeFn_toLp)).2
        ⟨integral_rawStokesModeSmooth_eq_zero d hd hL.out.le α,
         smoothPeriodicDiv_rawStokesModeSmooth d hd L α⟩⟩

private theorem rawStokesMode_comp_ae_eq (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [hL : Fact (0 < L)]
    (α : StokesWaveIndex d) (i : Fin d) :
    ((rawStokesMode d hd L α).comp i : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      fun z ↦ rawStokesModeSmooth d hd L α z i := by
  rw [PeriodicSolenoidalL2.comp_def]
  exact ((isSmoothPeriodicTorus_rawStokesModeSmooth d hd hL.out.ne' α i).continuous
    hL.out.ne').memLp_of_hasCompactSupport (.of_compactSpace _) |>.coeFn_toLp

private theorem torusCoeff_rawStokesMode (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [hL : Fact (0 < L)]
    (α : StokesWaveIndex d) (i : Fin d) (m : Fin d → ℤ) :
    (α.2.1 = false →
      torusCosCoeff ((rawStokesMode d hd L α).comp i) m =
        (if m = α.1.val ∨ m = -α.1.val then pol d hd α i * Real.sqrt (2 / L ^ d) / 2 else 0) ∧
      torusSinCoeff ((rawStokesMode d hd L α).comp i) m = 0) ∧
    (α.2.1 = true →
      torusCosCoeff ((rawStokesMode d hd L α).comp i) m = 0 ∧
      torusSinCoeff ((rawStokesMode d hd L α).comp i) m =
        if m = α.1.val then -(pol d hd α i * Real.sqrt (2 / L ^ d) / 2)
        else if m = -α.1.val then pol d hd α i * Real.sqrt (2 / L ^ d) / 2 else 0) := by
  have hae := (ae_periodicBoxMeasure_iff hL.out).1 (rawStokesMode_comp_ae_eq d hd L α i)
  let c := pol d hd α i * Real.sqrt (2 / L ^ d)
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩ <;>
    rw [torusCosCoeff_congr_ae hae, torusSinCoeff_congr_ae hae]
  · rw [show (fun z ↦ rawStokesModeSmooth d hd L α z i) =
        fun z ↦ c * (mFourier α.1.val z).re - (0 : ℝ) * (mFourier α.1.val z).im from
        funext fun z ↦ by
      simp only [rawStokesModeSmooth, mFourierTrig, hp, Bool.false_eq_true, ↓reduceIte, c, pol]
      ring]
    simpa [c, pol] using torusCoeff_realMode_ne_zero c 0 α.1.property.ne_zero m
  · rw [show (fun z ↦ rawStokesModeSmooth d hd L α z i) = fun z ↦
        (0 : ℝ) * (mFourier α.1.val z).re - (-c) * (mFourier α.1.val z).im from funext fun z ↦ by
      simp only [rawStokesModeSmooth, mFourierTrig, hp, ↓reduceIte, c, pol]; ring]
    simpa [c, pol, neg_div] using torusCoeff_realMode_ne_zero 0 (-c) α.1.property.ne_zero m

private theorem inner_rawStokesMode_left (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [hL : Fact (0 < L)]
    (α : StokesWaveIndex d) (u : PeriodicSolenoidalL2 d L) :
    ⟪rawStokesMode d hd L α, u⟫_ℝ =
      if α.2.1 then -Real.sqrt (2 * L ^ d) * ∑ i : Fin d, pol d hd α i *
          torusSinCoeff (u.comp i) α.1.val
      else Real.sqrt (2 * L ^ d) * ∑ i : Fin d, pol d hd α i *
          torusCosCoeff (u.comp i) α.1.val := by
  rw [PeriodicSolenoidalL2.inner_eq]
  have hne : α.1.val ≠ -α.1.val := ne_neg_of_ne_zero α.1.property.ne_zero
  have hLd_pos : 0 < L ^ d := pow_pos hL.out d
  have hscale : L ^ d * Real.sqrt (2 / L ^ d) = Real.sqrt (2 * L ^ d) := by
    rw [← Real.sqrt_sq (mul_nonneg hLd_pos.le (Real.sqrt_nonneg _)), mul_pow,
      Real.sq_sqrt (by positivity)]; field_simp [hLd_pos.ne']
  have hcomp (i : Fin d) : ⟪(rawStokesMode d hd L α).comp i, u.comp i⟫_ℝ =
      (if α.2.1 then -(Real.sqrt (2 * L ^ d) * torusSinCoeff (u.comp i) α.1.val)
        else Real.sqrt (2 * L ^ d) * torusCosCoeff (u.comp i) α.1.val) * pol d hd α i := by
    have hts :=
      hasSum_inner_periodicBoxMeasure hL.out ((rawStokesMode d hd L α).comp i) (u.comp i)
    let T : Finset (Fin d → ℤ) := {α.1.val, -α.1.val}
    have hsum_eq (h0 : ∀ m ∉ T, torusCosCoeff ((rawStokesMode d hd L α).comp i) m = 0 ∧
        torusSinCoeff ((rawStokesMode d hd L α).comp i) m = 0) :
        ⟪(rawStokesMode d hd L α).comp i, u.comp i⟫_ℝ = ∑ m ∈ T, L ^ d *
          (torusCosCoeff ((rawStokesMode d hd L α).comp i) m * torusCosCoeff (u.comp i) m +
            torusSinCoeff ((rawStokesMode d hd L α).comp i) m * torusSinCoeff (u.comp i) m) :=
      hts.unique (hasSum_sum_of_ne_finset_zero (s := T) fun m hm ↦ by
        simp [(h0 m hm).1, (h0 m hm).2])
    cases hp : α.2.1
    · have hc (m) := (torusCoeff_rawStokesMode d hd L α i m).1 hp
      rw [hsum_eq fun m hm ↦ ⟨by simp [T] at hm; simp [(hc m).1, hm.1, hm.2], (hc m).2⟩,
        Finset.sum_pair hne, (hc α.1.val).1, (hc α.1.val).2, (hc (-α.1.val)).1, (hc (-α.1.val)).2,
        torusCosCoeff_neg]
      simp only [Bool.false_eq_true, ↓reduceIte, or_true, true_or, zero_mul, add_zero]
      rw [← hscale]; ring
    · have hs (m) := (torusCoeff_rawStokesMode d hd L α i m).2 hp
      rw [hsum_eq fun m hm ↦ ⟨(hs m).1, by simp [T] at hm; simp [(hs m).2, hm.1, hm.2]⟩,
        Finset.sum_pair hne, (hs α.1.val).1, (hs α.1.val).2, (hs (-α.1.val)).1, (hs (-α.1.val)).2,
        torusSinCoeff_neg]
      simp only [↓reduceIte, hne.symm, zero_mul, zero_add]; rw [← hscale]; ring
  simp_rw [hcomp]
  cases α.2.1 <;> simp [Finset.mul_sum, Finset.sum_neg_distrib, mul_comm, mul_left_comm]

private theorem orthonormal_rawStokesMode (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [hL : Fact (0 < L)] :
    Orthonormal ℝ (rawStokesMode d hd L) := by
  have hLd_pos : 0 < L ^ d := pow_pos hL.out d
  have hprod_sqrt : Real.sqrt (2 * L ^ d) * (Real.sqrt (2 / L ^ d) / 2) = 1 := by
    have hsq : (Real.sqrt (2 * L ^ d) * Real.sqrt (2 / L ^ d)) ^ 2 = 2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hLd_pos.ne']
    nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * L ^ d)) (Real.sqrt_nonneg (2 / L ^ d))]
  have hkPerp_prod (α₁ α₂ : StokesWaveIndex d) (hk : α₁.1 = α₂.1) :
      Real.sqrt (2 * L ^ d) * ∑ i : Fin d, pol d hd α₁ i * (pol d hd α₂ i *
          Real.sqrt (2 / L ^ d) / 2) = if α₁.2.2 = α₂.2.2 then 1 else 0 := by
    have hsub : ∀ i, pol d hd α₁ i = pol d hd (α₂.1, α₂.2.1, α₁.2.2) i := fun i ↦
      congrArg (fun k : {k : Fin d → ℤ // IsPosWavevec k} ↦
        (kPerpBasis (by omega) k.property.ne_zero α₁.2.2 : EuclideanSpace ℝ (Fin d)).ofLp i) hk
    rw [show Real.sqrt (2 * L ^ d) * ∑ i : Fin d, pol d hd α₁ i *
          (pol d hd α₂ i * Real.sqrt (2 / L ^ d) / 2) =
        (Real.sqrt (2 * L ^ d) * (Real.sqrt (2 / L ^ d) / 2)) *
        ∑ i : Fin d, pol d hd (α₂.1, α₂.2.1, α₁.2.2) i * pol d hd α₂ i by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hsub i]; ring, hprod_sqrt, one_mul]
    have hsum : (∑ i : Fin d, pol d hd (α₂.1, α₂.2.1, α₁.2.2) i * pol d hd α₂ i) =
        ⟪kPerpBasis (by omega : 1 ≤ d) α₂.1.property.ne_zero α₁.2.2,
          kPerpBasis (by omega : 1 ≤ d) α₂.1.property.ne_zero α₂.2.2⟫_ℝ := by
      rw [Submodule.coe_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [pol]; rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hsum,
      orthonormal_iff_ite.1 (kPerpBasis (by omega : 1 ≤ d) α₂.1.property.ne_zero).orthonormal]
  rw [orthonormal_iff_ite]; intro α₁ α₂; rw [inner_rawStokesMode_left]
  by_cases hk : α₁.1 = α₂.1
  · have hkeq : α₁.1.val = α₂.1.val := congrArg Subtype.val hk
    have hne_b : ∀ {b1 b2 : Bool}, α₁.2.1 = b1 → α₂.2.1 = b2 → b1 ≠ b2 → α₁ ≠ α₂ :=
      fun h1 h2 hne heq ↦ hne (h1.symm.trans ((congrArg (fun x ↦ x.2.1) heq).trans h2))
    cases hp1 : α₁.2.1 <;> cases hp2 : α₂.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte, hkeq]
      have h0 : ∀ i, torusCosCoeff ((rawStokesMode d hd L α₂).comp i) α₂.1.val =
          pol d hd α₂ i * Real.sqrt (2 / L ^ d) / 2 := fun i ↦ by
        rw [((torusCoeff_rawStokesMode d hd L α₂ i α₂.1.val).1 hp2).1]
        simp only [true_or, ↓reduceIte]
      simp_rw [h0]; rw [hkPerp_prod α₁ α₂ hk]
      by_cases hj : α₁.2.2 = α₂.2.2
      · simp only [Prod.ext hk (Prod.ext (hp1.trans hp2.symm) hj), ↓reduceIte]
      · simp only [hj, ↓reduceIte]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj (congrArg (fun x ↦ x.2.2) h)))]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_b hp1 hp2 Bool.false_ne_true h))]
      simp_rw [fun i ↦ ((torusCoeff_rawStokesMode d hd L α₂ i α₁.1.val).2 hp2).1,
        mul_zero, Finset.sum_const_zero, mul_zero]
    · simp only [↓reduceIte]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne_b hp1 hp2 Bool.false_ne_true.symm h))]
      simp_rw [fun i ↦ ((torusCoeff_rawStokesMode d hd L α₂ i α₁.1.val).1 hp2).2,
        mul_zero, Finset.sum_const_zero, mul_zero]
    · simp only [↓reduceIte, hkeq]
      have h0 : ∀ i, torusSinCoeff ((rawStokesMode d hd L α₂).comp i) α₂.1.val =
          -(pol d hd α₂ i * Real.sqrt (2 / L ^ d) / 2) := fun i ↦ by
        rw [((torusCoeff_rawStokesMode d hd L α₂ i α₂.1.val).2 hp2).2]
        simp only [↓reduceIte]
      simp_rw [h0, mul_neg, Finset.sum_neg_distrib]
      rw [neg_mul_neg, hkPerp_prod α₁ α₂ hk]
      by_cases hj : α₁.2.2 = α₂.2.2
      · simp only [Prod.ext hk (Prod.ext (hp1.trans hp2.symm) hj), ↓reduceIte]
      · simp only [hj, ↓reduceIte]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hj (congrArg (fun x ↦ x.2.2) h)))]
  · have hkne : α₁.1.val ≠ α₂.1.val := fun h ↦ hk (Subtype.ext h)
    have hkne_neg : α₁.1.val ≠ -α₂.1.val := fun h ↦
      α₁.1.property.not_neg (by rw [h, neg_neg]; exact α₂.1.property)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk (congrArg Prod.fst h)))]
    cases hp1 : α₁.2.1 <;> cases hp2 : α₂.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp_rw [fun i ↦ ((torusCoeff_rawStokesMode d hd L α₂ i α₁.1.val).1 hp2).1,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (not_or.2 ⟨hkne, hkne_neg⟩ h)),
        mul_zero, Finset.sum_const_zero, mul_zero]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp_rw [fun i ↦ ((torusCoeff_rawStokesMode d hd L α₂ i α₁.1.val).2 hp2).1,
        mul_zero, Finset.sum_const_zero, mul_zero]
    · simp only [↓reduceIte]
      simp_rw [fun i ↦ ((torusCoeff_rawStokesMode d hd L α₂ i α₁.1.val).1 hp2).2,
        mul_zero, Finset.sum_const_zero, mul_zero]
    · simp only [↓reduceIte]
      simp_rw [fun i ↦ ((torusCoeff_rawStokesMode d hd L α₂ i α₁.1.val).2 hp2).2,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hkne h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hkne_neg h)),
        mul_zero, Finset.sum_const_zero, mul_zero]

private theorem orthogonal_span_rawStokesMode_eq_bot (d : ℕ) (hd : 2 ≤ d) (L : ℝ)
    [hL : Fact (0 < L)] : (Submodule.span ℝ (Set.range (rawStokesMode d hd L)))ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_orthogonal] at hu
  have hu_df := (isPeriodicDivFree_iff d u.val).1
    ((mem_periodicSolenoidalL2Submodule_iff _).1 u.property)
  have hpos_zero (k : Fin d → ℤ) (hk : IsPosWavevec k) (i : Fin d) :
      torusCosCoeff (u.comp i) k = 0 ∧ torusSinCoeff (u.comp i) k = 0 := by
    have hsqrt : Real.sqrt (2 * L ^ d) ≠ 0 :=
      (Real.sqrt_pos.2 (mul_pos two_pos (pow_pos hL.out d))).ne'
    have hc0 := eq_zero_of_mem_kPerp_of_sum_eq_zero (by omega) hk.ne_zero
      (v := WithLp.toLp 2 fun j ↦ torusCosCoeff (u.comp j) k)
      (by rw [mem_kPerp_iff]; simpa [PeriodicSolenoidalL2.comp_def] using (hu_df.2 k).1) fun j ↦ by
        have h0 := hu _ (Submodule.subset_span ⟨(⟨k, hk⟩, false, j), rfl⟩)
        rw [inner_rawStokesMode_left] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
        exact (mul_eq_zero.1 h0).resolve_left hsqrt
    have hs0 := eq_zero_of_mem_kPerp_of_sum_eq_zero (by omega) hk.ne_zero
      (v := WithLp.toLp 2 fun j ↦ torusSinCoeff (u.comp j) k)
      (by rw [mem_kPerp_iff]; simpa [PeriodicSolenoidalL2.comp_def] using (hu_df.2 k).2) fun j ↦ by
        have h0 := hu _ (Submodule.subset_span ⟨(⟨k, hk⟩, true, j), rfl⟩)
        rw [inner_rawStokesMode_left] at h0; simp only [↓reduceIte, neg_mul] at h0
        exact (mul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_left hsqrt
    exact ⟨by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hc0,
      by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) hs0⟩
  refine PeriodicSolenoidalL2.ext_comp fun i ↦
    eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSolenoidalL2.comp_zero, torusCosCoeff_zero_periodic hL.out]
    by_cases hk0 : k = 0
    · subst hk0; exact (isPeriodicZeroMean_iff _).1
        (by have h0 := hu_df.1 i; rwa [← PeriodicSolenoidalL2.comp_def] at h0)
    · rcases isPosWavevec_or_neg hk0 with h | h
      · exact (hpos_zero k h i).1
      · rw [← torusCosCoeff_neg]; exact (hpos_zero (-k) h i).1
  · rw [PeriodicSolenoidalL2.comp_zero, torusSinCoeff_zero_periodic hL.out]
    by_cases hk0 : k = 0
    · subst hk0; exact torusSinCoeff_zero _
    · rcases isPosWavevec_or_neg hk0 with h | h
      · exact (hpos_zero k h i).2
      · rw [← neg_neg (torusSinCoeff (u.comp i) k), ← torusSinCoeff_neg,
          (hpos_zero (-k) h i).2, neg_zero]

private theorem finite_setOf_periodicFreqSq_le (d : ℕ) {L : ℝ} (hL : 0 < L) (a : ℝ) :
    {k : Fin d → ℤ | periodicFreqSq L k ≤ a}.Finite := by
  let B := Real.sqrt (max a 0) / (2 * Real.pi / L); let M : ℤ := Nat.ceil B
  refine (Fintype.piFinset fun _ ↦ Finset.Icc (-M) M).finite_toSet.subset fun k hk ↦
    Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i ↦ ?_)
  have hfreq := (two_pi_div_sq_mul_norm_sq_le_periodicFreqSq L k).trans hk
  have h2piL : 0 < 2 * Real.pi / L := div_pos (by positivity) hL
  have hnorm : ‖k‖ ≤ B := (le_div_iff₀ h2piL).2 (by
    rw [mul_comm]; nlinarith [mul_nonneg h2piL.le (norm_nonneg k), Real.sqrt_nonneg (max a 0),
      (by rw [mul_pow, Real.sq_sqrt (le_max_right a 0)]; exact hfreq.trans (le_max_left a 0) :
        ((2 * Real.pi / L) * ‖k‖) ^ 2 ≤ (Real.sqrt (max a 0)) ^ 2)])
  have hki : |(k i : ℝ)| ≤ (M : ℝ) := by
    simpa [Real.norm_eq_abs, Int.norm_eq_abs] using
      (norm_le_pi_norm k i).trans (hnorm.trans (by simpa [M] using Nat.le_ceil B))
  exact Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast hki))

private theorem finite_setOf_rawStokesFreq_le (d : ℕ) {L : ℝ} (hL : 0 < L) (a : ℝ) :
    {α : StokesWaveIndex d | periodicFreqSq L α.1.val ≤ a}.Finite := by
  refine ((finite_setOf_periodicFreqSq_le d hL a).preimage' fun k _ ↦ ?_).subset fun α h ↦ h
  by_cases hk : IsPosWavevec k
  · exact (Set.finite_range fun p : Bool × Fin (d - 1) ↦ (⟨k, hk⟩, p)).subset fun
      ⟨⟨k', hk'⟩, p⟩ hp ↦ by have : k' = k := hp; subst this; exact ⟨p, rfl⟩
  · exact Set.finite_empty.subset fun α (hα : α.1.val = k) ↦ absurd (hα ▸ α.1.property) hk

end EigenbasisHelpers

/-! ### 2. Ordered Orthonormal Stokes Eigenbasis and $H^1$ Spectral Scale -/

section StokesEigenbasis

private def stokesIndexEquiv (d : ℕ) (hd : 2 ≤ d) : ℕ ≃ StokesWaveIndex d :=
  let _ : Infinite (StokesWaveIndex d) := infinite_stokesWaveIndex hd
  Classical.choose <|
    TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
      (fun α : StokesWaveIndex d ↦ periodicFreqSq (2 * Real.pi) α.1.val)
      (finite_setOf_rawStokesFreq_le d Real.two_pi_pos)

private theorem monotone_stokesIndexEquiv (d : ℕ) (hd : 2 ≤ d) :
    Monotone (fun n ↦ periodicFreqSq (2 * Real.pi) (stokesIndexEquiv d hd n).1.val) := by
  let _ : Infinite (StokesWaveIndex d) := infinite_stokesWaveIndex hd
  exact Classical.choose_spec <|
    TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
      (fun α : StokesWaveIndex d ↦ periodicFreqSq (2 * Real.pi) α.1.val)
      (finite_setOf_rawStokesFreq_le d Real.two_pi_pos)

/-- Wavevector $k_n \in K_+ \subset \mathbb{Z}^d \setminus \{0\}$ of the $n$-th Stokes
eigenmode. -/
def stokesEigenFreq (d : ℕ) (hd : 2 ≤ d) (n : ℕ) : Fin d → ℤ :=
  (stokesIndexEquiv d hd n).1.val

/-- Every `stokesEigenFreq d hd n` lies in the positive half-space `IsPosWavevec`. -/
theorem isPosWavevec_stokesEigenFreq (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    IsPosWavevec (stokesEigenFreq d hd n) := (stokesIndexEquiv d hd n).1.property

/-- Every `stokesEigenFreq d hd n` is nonzero. -/
theorem stokesEigenFreq_ne_zero (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    stokesEigenFreq d hd n ≠ 0 := (isPosWavevec_stokesEigenFreq d hd n).ne_zero

/-- The $n$-th Stokes eigenvalue $\lambda_n = |2\pi k_n / L|^2$ on $[0, L]^d$ (`2 ≤ d`). -/
def stokesEigenvalue (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (n : ℕ) : ℝ :=
  periodicFreqSq L (stokesEigenFreq d hd n)

/-- Definitional unfolding of `stokesEigenvalue`. -/
theorem stokesEigenvalue_def (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (n : ℕ) :
    stokesEigenvalue d hd L n = periodicFreqSq L (stokesEigenFreq d hd n) := by rfl

private theorem periodicFreqSq_eq_scale_two_pi {d : ℕ} (L : ℝ) (k : Fin d → ℤ) :
    periodicFreqSq L k = (2 * Real.pi / L) ^ 2 * periodicFreqSq (2 * Real.pi) k := by
  rw [periodicFreqSq_def, periodicFreqSq_twoPi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The Stokes eigenvalues `stokesEigenvalue d hd L` are nondecreasing in `n : ℕ`. -/
theorem monotone_stokesEigenvalue (d : ℕ) (hd : 2 ≤ d) (L : ℝ) :
    Monotone (stokesEigenvalue d hd L) := fun m n hmn ↦ by
  rw [stokesEigenvalue_def, stokesEigenvalue_def, periodicFreqSq_eq_scale_two_pi L,
    periodicFreqSq_eq_scale_two_pi L]
  exact mul_le_mul_of_nonneg_left (monotone_stokesIndexEquiv d hd hmn) (sq_nonneg _)

/-- Every Stokes eigenvalue `stokesEigenvalue d hd L n` is strictly positive for `L ≠ 0`. -/
theorem stokesEigenvalue_pos (d : ℕ) (hd : 2 ≤ d) {L : ℝ} (hL : L ≠ 0) (n : ℕ) :
    0 < stokesEigenvalue d hd L n :=
  periodicFreqSq_pos_of_ne_zero hL (stokesEigenFreq_ne_zero d hd n)

/-- On $[0, 2\pi]^d$, every Stokes eigenvalue is at least $1$. -/
theorem one_le_stokesEigenvalue_two_pi (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    1 ≤ stokesEigenvalue d hd (2 * Real.pi) n := by
  rw [stokesEigenvalue_def, periodicFreqSq_twoPi]
  have hex : ∃ i : Fin d, stokesEigenFreq d hd n i ≠ 0 := by
    by_contra h; push Not at h; exact stokesEigenFreq_ne_zero d hd n (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have h1r : (1 : ℝ) ≤ |(stokesEigenFreq d hd n i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
  have hi1 : (1 : ℝ) ≤ (stokesEigenFreq d hd n i₀ : ℝ) ^ 2 := by
    nlinarith [sq_abs (stokesEigenFreq d hd n i₀ : ℝ)]
  exact hi1.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (stokesEigenFreq d hd n i : ℝ))
    (Finset.mem_univ i₀))

/-- The Stokes eigenvalues tend to `∞` as `n → ∞` for `0 < L`. -/
theorem tendsto_stokesEigenvalue_atTop (d : ℕ) (hd : 2 ≤ d) {L : ℝ} (hL : 0 < L) :
    Tendsto (stokesEigenvalue d hd L) atTop atTop :=
  TauCeti.tendsto_comp_atTop_of_finite_setOf_le (finite_setOf_rawStokesFreq_le d hL)
    (stokesIndexEquiv d hd).injective

/-- Frequency-ordered orthonormal Stokes eigenbasis of `PeriodicSolenoidalL2 d L`
for `2 ≤ d` and `0 < L`. -/
def stokesEigenbasis (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] :
    HilbertBasis ℕ ℝ (PeriodicSolenoidalL2 d L) :=
  let v : ℕ → PeriodicSolenoidalL2 d L := fun n ↦ rawStokesMode d hd L (stokesIndexEquiv d hd n)
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro m n
    rw [(orthonormal_iff_ite.1 (orthonormal_rawStokesMode d hd L)) _ _]
    simp [(stokesIndexEquiv d hd).injective.eq_iff]
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    dsimp only [v]
    rw [show (fun n ↦ rawStokesMode d hd L (stokesIndexEquiv d hd n)) =
        rawStokesMode d hd L ∘ stokesIndexEquiv d hd from rfl,
      (stokesIndexEquiv d hd).surjective.range_comp]
    exact orthogonal_span_rawStokesMode_eq_bot d hd L
  HilbertBasis.mkOfOrthogonalEqBot horth hbot

private theorem stokesEigenbasis_eq_raw (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    stokesEigenbasis d hd L n = rawStokesMode d hd L (stokesIndexEquiv d hd n) := by
  unfold stokesEigenbasis; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Smooth $C^\infty$ representative $w_n \colon \mathbb{T}^d \to \mathbb{R}^d$ of the $n$-th
Stokes eigenbasis vector `stokesEigenbasis d hd L n`. -/
def stokesEigenbasisSmoothRep (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (n : ℕ) :
    UnitAddTorus (Fin d) → Fin d → ℝ :=
  rawStokesModeSmooth d hd L (stokesIndexEquiv d hd n)

/-- Every component of `stokesEigenbasisSmoothRep d hd L n` is $L$-periodic $C^\infty$. -/
theorem isSmoothPeriodicTorus_stokesEigenbasisSmoothRep (d : ℕ) (hd : 2 ≤ d) {L : ℝ}
    (hL : L ≠ 0) (n : ℕ) (i : Fin d) :
    IsSmoothPeriodicTorus d L (fun z ↦ stokesEigenbasisSmoothRep d hd L n z i) :=
  isSmoothPeriodicTorus_rawStokesModeSmooth d hd hL (stokesIndexEquiv d hd n) i

/-- Every component of `stokesEigenbasisSmoothRep d hd L n` has zero spatial integral. -/
theorem integral_stokesEigenbasisSmoothRep_eq_zero (d : ℕ) (hd : 2 ≤ d) {L : ℝ}
    (hL : 0 ≤ L) (n : ℕ) (i : Fin d) :
    ∫ z, stokesEigenbasisSmoothRep d hd L n z i ∂(periodicBoxMeasure d L) = 0 :=
  integral_rawStokesModeSmooth_eq_zero d hd hL (stokesIndexEquiv d hd n) i

/-- `stokesEigenbasisSmoothRep d hd L n` is everywhere divergence-free. -/
theorem smoothPeriodicDiv_stokesEigenbasisSmoothRep (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (n : ℕ)
    (z : UnitAddTorus (Fin d)) :
    smoothPeriodicDiv d L (stokesEigenbasisSmoothRep d hd L n) z = 0 :=
  smoothPeriodicDiv_rawStokesModeSmooth d hd L (stokesIndexEquiv d hd n) z

/-- Componentwise a.e. identification between `stokesEigenbasis d hd L n` and its smooth
representative `stokesEigenbasisSmoothRep d hd L n`. -/
theorem stokesEigenbasis_comp_ae_eq_smoothRep (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)]
    (n : ℕ) (i : Fin d) :
    ((stokesEigenbasis d hd L n).comp i : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      fun z ↦ stokesEigenbasisSmoothRep d hd L n z i := by
  rw [stokesEigenbasis_eq_raw]; exact rawStokesMode_comp_ae_eq d hd L (stokesIndexEquiv d hd n) i

/-- Exact pointwise shear self-convection cancellation for `stokesEigenbasisSmoothRep d hd L n`:
$\sum_r (w_n)_r \partial_{x_r} (w_n)_i = 0$ everywhere on $\mathbb{T}^d$. -/
theorem stokesEigenbasisSmoothRep_self_convection_eq_zero (d : ℕ) (hd : 2 ≤ d) (L : ℝ)
    (n : ℕ) (z : UnitAddTorus (Fin d)) (i : Fin d) :
    ∑ r : Fin d, stokesEigenbasisSmoothRep d hd L n z r *
      scaledTorusPartDeriv d L (fun w ↦ stokesEigenbasisSmoothRep d hd L n w i) r z = 0 :=
  self_convection_rawStokesModeSmooth d hd L (stokesIndexEquiv d hd n) z i

private theorem torusCoeff_stokesEigenbasis_eq_zero_of_ne (d : ℕ) (hd : 2 ≤ d) (L : ℝ)
    [Fact (0 < L)] (n : ℕ) {k : Fin d → ℤ} (hk1 : k ≠ stokesEigenFreq d hd n)
    (hk2 : k ≠ -stokesEigenFreq d hd n) (i : Fin d) :
    torusCosCoeff ((stokesEigenbasis d hd L n).comp i) k = 0 ∧
    torusSinCoeff ((stokesEigenbasis d hd L n).comp i) k = 0 := by
  rw [stokesEigenbasis_eq_raw]; dsimp only [stokesEigenFreq] at hk1 hk2
  cases hp : (stokesIndexEquiv d hd n).2.1
  · have h := (torusCoeff_rawStokesMode d hd L (stokesIndexEquiv d hd n) i k).1 hp
    exact ⟨h.1.trans (ite_eq_right_iff.mpr fun hm ↦ absurd hm (not_or.2 ⟨hk1, hk2⟩)), h.2⟩
  · have h := (torusCoeff_rawStokesMode d hd L (stokesIndexEquiv d hd n) i k).2 hp
    exact ⟨h.1, h.2.trans (by
      rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hk1),
        ite_eq_right_iff.mpr (fun h2 ↦ absurd h2 hk2)])⟩

/-- The $n$-th Stokes eigenbasis mode lifted into `PeriodicSolenoidalH1 d L`. -/
def stokesEigenbasisH1 (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    PeriodicSolenoidalH1 d L :=
  let compH1 (i : Fin d) : PeriodicSobolev d L 1 :=
    ⟨(stokesEigenbasis d hd L n).comp i,
      (memPeriodicSobolev_iff L 1 ((stokesEigenbasis d hd L n).comp i)).2 <|
        summable_of_ne_finset_zero (s := {stokesEigenFreq d hd n, -stokesEigenFreq d hd n})
          fun k hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            have hz := torusCoeff_stokesEigenbasis_eq_zero_of_ne d hd L n hk.1 hk.2 i
            simp [hz.1, hz.2]⟩
  have hmem : IsPeriodicDivFree d (periodicVecSobolevToL2 (WithLp.toLp 2 compH1)) := by
    have hEq : periodicVecSobolevToL2 (WithLp.toLp 2 compH1) = (stokesEigenbasis d hd L n).val :=
      WithLp.ofLp_injective 2 (funext fun i ↦ by
        rw [periodicVecSobolevToL2_apply, WithLp.ofLp_toLp, PeriodicSobolev.toL2_apply]
        exact PeriodicSolenoidalL2.comp_def (stokesEigenbasis d hd L n) i)
    exact hEq ▸ (mem_periodicSolenoidalL2Submodule_iff _).1 (stokesEigenbasis d hd L n).property
  ⟨WithLp.toLp 2 compH1, hmem⟩

/-- Canonical `toL2` image of `stokesEigenbasisH1 d hd L n` is `stokesEigenbasis d hd L n`. -/
@[simp, grind =]
theorem stokesEigenbasisH1_toL2 (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    (stokesEigenbasisH1 d hd L n).toL2 = stokesEigenbasis d hd L n := by
  refine PeriodicSolenoidalL2.ext_comp fun i ↦ ?_
  rw [PeriodicSolenoidalH1.toL2_comp, PeriodicSobolev.toL2_apply, PeriodicSolenoidalH1.comp_def]
  unfold stokesEigenbasisH1; rfl

/-- `V`-inner product against `stokesEigenbasisH1 d hd L n`:
$\langle u, w_n \rangle_V = \lambda_n \langle u, w_n \rangle_H$. -/
theorem inner_stokesEigenbasisH1_right (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [hL : Fact (0 < L)]
    (u : PeriodicSolenoidalH1 d L) (n : ℕ) :
    ⟪u, stokesEigenbasisH1 d hd L n⟫_ℝ =
      stokesEigenvalue d hd L n * ⟪u.toL2, stokesEigenbasis d hd L n⟫_ℝ := by
  rw [PeriodicSolenoidalH1.inner_eq_periodicVecGradInner, periodicVecGradInner_def,
    PeriodicSolenoidalL2.inner_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← PeriodicSolenoidalH1.comp_def, ← PeriodicSolenoidalH1.comp_def]
  have h1 := hasSum_periodicGradInner (u.comp i) ((stokesEigenbasisH1 d hd L n).comp i)
  have h2 := (hasSum_inner_periodicBoxMeasure hL.out (u.toL2.comp i)
    ((stokesEigenbasis d hd L n).comp i)).mul_left (stokesEigenvalue d hd L n)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  have hval :
      ((stokesEigenbasisH1 d hd L n).comp i).val = (stokesEigenbasis d hd L n).comp i := by
    rw [← PeriodicSobolev.toL2_apply, ← PeriodicSolenoidalH1.toL2_comp, stokesEigenbasisH1_toL2]
  have huval : (u.comp i).val = u.toL2.comp i := by
    rw [← PeriodicSobolev.toL2_apply, ← PeriodicSolenoidalH1.toL2_comp]
  rw [hval, huval]
  by_cases hk1 : k = stokesEigenFreq d hd n
  · subst hk1; rw [← stokesEigenvalue_def]; ring
  · by_cases hk2 : k = -stokesEigenFreq d hd n
    · subst hk2; rw [periodicFreqSq_neg, ← stokesEigenvalue_def]; ring
    · have hz := torusCoeff_stokesEigenbasis_eq_zero_of_ne d hd L n hk1 hk2 i
      rw [hz.1, hz.2]; ring

/-- `V`-inner product with `stokesEigenbasisH1 d hd L n` on the left:
$\langle w_n, u \rangle_V = \lambda_n \langle w_n, u \rangle_H$. -/
theorem inner_stokesEigenbasisH1_left (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)]
    (n : ℕ) (u : PeriodicSolenoidalH1 d L) :
    ⟪stokesEigenbasisH1 d hd L n, u⟫_ℝ =
      stokesEigenvalue d hd L n * ⟪stokesEigenbasis d hd L n, u.toL2⟫_ℝ := by
  rw [real_inner_comm, inner_stokesEigenbasisH1_right,
    real_inner_comm (stokesEigenbasis d hd L n)]

/-- `V`-orthogonality and squared norm of `stokesEigenbasisH1`. -/
theorem inner_stokesEigenbasisH1_eq (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m n : ℕ) :
    ⟪stokesEigenbasisH1 d hd L m, stokesEigenbasisH1 d hd L n⟫_ℝ =
      if m = n then stokesEigenvalue d hd L n else 0 := by
  rw [inner_stokesEigenbasisH1_right, stokesEigenbasisH1_toL2,
    (orthonormal_iff_ite.1 (stokesEigenbasis d hd L).orthonormal) m n]
  split_ifs <;> ring

/-- Squared $V$-norm of `stokesEigenbasisH1 d hd L n`: `‖w_n‖_V² = λ_n`. -/
theorem norm_sq_stokesEigenbasisH1 (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    ‖stokesEigenbasisH1 d hd L n‖ ^ 2 = stokesEigenvalue d hd L n := by
  rw [← real_inner_self_eq_norm_sq, inner_stokesEigenbasisH1_eq,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Normalized orthonormal Stokes eigenbasis of `PeriodicSolenoidalH1 d L`, given by
$\lambda_n^{-1/2} w_n$. -/
def stokesEigenbasisH1Normalized (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [hL : Fact (0 < L)] :
    HilbertBasis ℕ ℝ (PeriodicSolenoidalH1 d L) :=
  let v : ℕ → PeriodicSolenoidalH1 d L :=
    fun n ↦ (Real.sqrt (stokesEigenvalue d hd L n))⁻¹ • stokesEigenbasisH1 d hd L n
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro m n; dsimp only [v]
    rw [inner_smul_left, inner_smul_right, inner_stokesEigenbasisH1_eq]
    by_cases hmn : m = n
    · subst hmn; have hpos := stokesEigenvalue_pos d hd hL.out.ne' m
      simp only [↓reduceIte, conj_trivial]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    · simp [hmn]
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_orthogonal] at hu
    have huL2 : u.toL2 = 0 := by
      have hrepr : (stokesEigenbasis d hd L).repr u.toL2 = 0 := by
        ext n; simp only [FunLike.coe_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
        have h0 := hu (v n) (Submodule.subset_span ⟨n, rfl⟩); dsimp only [v] at h0
        rw [inner_smul_left, conj_trivial, inner_stokesEigenbasisH1_left] at h0
        have hp1 : (Real.sqrt (stokesEigenvalue d hd L n))⁻¹ ≠ 0 :=
          inv_ne_zero (Real.sqrt_pos.2 (stokesEigenvalue_pos d hd hL.out.ne' n)).ne'
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hp1)).resolve_left
          (stokesEigenvalue_pos d hd hL.out.ne' n).ne'
      have hhas := (stokesEigenbasis d hd L).hasSum_repr u.toL2
      rw [hrepr] at hhas; simp only [FunLike.coe_zero, Pi.zero_apply, zero_smul] at hhas
      exact hhas.unique hasSum_zero
    exact PeriodicSolenoidalH1.toL2_injective (by simpa using huL2)
  HilbertBasis.mkOfOrthogonalEqBot horth hbot

/-- Formula for the normalized $H^1$ Stokes eigenbasis vectors. -/
@[simp]
theorem stokesEigenbasisH1Normalized_apply (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (n : ℕ) :
    stokesEigenbasisH1Normalized d hd L n =
      (Real.sqrt (stokesEigenvalue d hd L n))⁻¹ • stokesEigenbasisH1 d hd L n := by
  unfold stokesEigenbasisH1Normalized; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

private theorem subsingleton_periodicSolenoidalL2_of_lt_two {d : ℕ} (hd : d < 2) (L : ℝ)
    [hL : Fact (0 < L)] : Subsingleton (PeriodicSolenoidalL2 d L) := by
  refine ⟨fun u v ↦ PeriodicSolenoidalL2.ext_comp fun i ↦ ?_⟩
  match d with
  | 0 => exact i.elim0
  | 1 =>
    have hu := (isPeriodicDivFree_iff 1 u.val).1
      ((mem_periodicSolenoidalL2Submodule_iff _).1 u.property)
    have hv := (isPeriodicDivFree_iff 1 v.val).1
      ((mem_periodicSolenoidalL2Submodule_iff _).1 v.property)
    have hk0 : ∀ {k : Fin 1 → ℤ}, k ≠ 0 → (k 0 : ℝ) ≠ 0 := fun hne h0 ↦
      hne (funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; exact_mod_cast h0)
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · by_cases hk : k = 0
      · subst hk; have h0u := (isPeriodicZeroMean_iff _).1 (hu.1 i)
        have h0v := (isPeriodicZeroMean_iff _).1 (hv.1 i)
        rw [← PeriodicSolenoidalL2.comp_def] at h0u h0v; exact h0u.trans h0v.symm
      · have hu0 := (hu.2 k).1; have hv0 := (hv.2 k).1; rw [Fin.sum_univ_one] at hu0 hv0
        simp_rw [Fin.fin_one_eq_zero i, PeriodicSolenoidalL2.comp_def]
        exact ((mul_eq_zero.1 hu0).resolve_left (hk0 hk)).trans
          ((mul_eq_zero.1 hv0).resolve_left (hk0 hk)).symm
    · by_cases hk : k = 0
      · subst hk; simp [torusSinCoeff_zero]
      · have hu0 := (hu.2 k).2; have hv0 := (hv.2 k).2; rw [Fin.sum_univ_one] at hu0 hv0
        simp_rw [Fin.fin_one_eq_zero i, PeriodicSolenoidalL2.comp_def]
        exact ((mul_eq_zero.1 hu0).resolve_left (hk0 hk)).trans
          ((mul_eq_zero.1 hv0).resolve_left (hk0 hk)).symm
  | n + 2 => omega

/-- `PeriodicSolenoidalL2 d L` is separable for every dimension `d` and `0 < L`. -/
instance instSeparableSpacePeriodicSolenoidalL2 (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    TopologicalSpace.SeparableSpace (PeriodicSolenoidalL2 d L) := by
  by_cases hd : 2 ≤ d
  · have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
      lp.separableSpace ENNReal.ofNat_ne_top
    exact (stokesEigenbasis d hd L).repr.symm.surjective.denseRange.separableSpace
      (stokesEigenbasis d hd L).repr.symm.continuous
  · have _ := subsingleton_periodicSolenoidalL2_of_lt_two (not_le.1 hd) L
    exact ⟨⟨{0}, Set.countable_singleton 0, fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩⟩

/-- `PeriodicSolenoidalH1 d L` is separable for every dimension `d` and `0 < L`. -/
instance instSeparableSpacePeriodicSolenoidalH1 (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    TopologicalSpace.SeparableSpace (PeriodicSolenoidalH1 d L) := by
  by_cases hd : 2 ≤ d
  · have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
      lp.separableSpace ENNReal.ofNat_ne_top
    exact (stokesEigenbasisH1Normalized d hd L).repr.symm.surjective.denseRange.separableSpace
      (stokesEigenbasisH1Normalized d hd L).repr.symm.continuous
  · have _ := subsingleton_periodicSolenoidalL2_of_lt_two (not_le.1 hd) L
    have _ := (PeriodicSolenoidalH1.toL2_injective (d := d) (L := L)).subsingleton
    exact ⟨⟨{0}, Set.countable_singleton 0, fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩⟩

/-- In dimension $d = 3$ and box length $L = 2\pi$, a Stokes eigenvalue equals $1$ if and only
if its index satisfies $n < 12$. -/
theorem stokesEigenvalue_two_pi_three_eq_one_iff (hd : 2 ≤ 3) (n : ℕ) :
    stokesEigenvalue 3 hd (2 * Real.pi) n = 1 ↔ n < 12 := by
  let A : Set (StokesWaveIndex 3) := {α | periodicFreqSq (2 * Real.pi) α.1.val ≤ 1}
  let g : Fin 3 × Bool × Fin 2 → StokesWaveIndex 3 := fun ⟨r, b, j⟩ ↦
    (⟨Pi.single r 1, ⟨r, by simp, fun i hi ↦ by simp [Fin.ne_of_lt hi]⟩⟩, b, j)
  have hg_inj : Function.Injective g := by
    rintro ⟨r₁, b₁, j₁⟩ ⟨r₂, b₂, j₂⟩ h
    have hr : r₁ = r₂ := by
      by_contra hne
      have h1 := congrFun (congrArg (fun α : StokesWaveIndex 3 ↦ α.1.val) h) r₁
      dsimp only [g] at h1; rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1; omega
    subst hr; exact Prod.ext rfl (Prod.ext (congrArg (fun α : StokesWaveIndex 3 ↦ α.2.1) h)
      (congrArg (fun α : StokesWaveIndex 3 ↦ α.2.2) h))
  have hrange : Set.range g = A := by
    ext α; simp only [Set.mem_range, A, Set.mem_ofPred_eq, periodicFreqSq_twoPi]; constructor
    · rintro ⟨⟨r, b, j⟩, rfl⟩
      rw [Finset.sum_eq_single r (fun i _ hi ↦ by simp [g, Pi.single_eq_of_ne hi]) (by simp)]
      simp [g]
    · intro hle; obtain ⟨r, hr_pos, _⟩ := α.1.property
      have h1r : (1 : ℝ) ≤ (α.1.val r : ℝ) := by exact_mod_cast hr_pos
      have hi0 : ∀ i : Fin 3, i ≠ r → α.1.val i = 0 := fun i hi ↦ by
        have h2 := Finset.add_le_sum (f := fun t : Fin 3 ↦ (α.1.val t : ℝ) ^ 2)
          (fun t _ ↦ sq_nonneg _) (Finset.mem_univ r) (Finset.mem_univ i) hi.symm
        exact_mod_cast sq_eq_zero_iff.1 (by nlinarith : (α.1.val i : ℝ) ^ 2 = 0)
      have hkr_eq : α.1.val r = 1 := by
        have hr_le : (α.1.val r : ℝ) ^ 2 ≤ 1 :=
          (Finset.single_le_sum (fun t _ ↦ sq_nonneg (α.1.val t : ℝ)) (Finset.mem_univ r)).trans hle
        exact_mod_cast (by nlinarith : (α.1.val r : ℝ) = 1)
      refine ⟨(r, α.2.1, α.2.2), Prod.ext (Subtype.ext (funext fun i ↦ ?_)) rfl⟩
      by_cases hi : i = r <;> simp [g, hi, hkr_eq, hi0, Pi.single_eq_of_ne]
  let S : Set ℕ := {m : ℕ | stokesEigenvalue 3 hd (2 * Real.pi) m ≤ 1}
  have hS_img : S = (stokesIndexEquiv 3 hd).symm '' A := by
    ext m
    simp only [S, A, Set.mem_ofPred_eq, Set.mem_image, stokesEigenvalue_def, stokesEigenFreq]
    exact ⟨fun hm ↦ ⟨stokesIndexEquiv 3 hd m, hm, (stokesIndexEquiv 3 hd).symm_apply_apply m⟩,
      fun ⟨α, hα, h⟩ ↦ h ▸ by simpa only [Equiv.apply_symm_apply] using hα⟩
  have hS_fin : S.Finite := hS_img ▸ (finite_setOf_rawStokesFreq_le 3 Real.two_pi_pos 1).image _
  have hS_card : S.ncard = 12 := by
    rw [hS_img, Set.ncard_image_of_injective _ (stokesIndexEquiv 3 hd).symm.injective, ← hrange,
      ← Set.image_univ, Set.ncard_image_of_injective _ hg_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod]; simp
  have hS_down : ∀ a b : ℕ, b ∈ S → a ≤ b → a ∈ S := fun a b hb hab ↦
    (monotone_stokesEigenvalue 3 hd (2 * Real.pi) hab).trans hb
  have h12_not : 12 ∉ S := fun h12 ↦ by
    have hle := Set.ncard_le_ncard (s := (Finset.range 13 : Set ℕ))
      (fun a ha ↦ hS_down a 12 h12 (by rw [Finset.mem_coe, Finset.mem_range] at ha; omega)) hS_fin
    rw [Set.ncard_coe_finset, Finset.card_range, hS_card] at hle; omega
  have hS_eq : S = Set.Iio 12 := Set.eq_of_subset_of_ncard_le (fun m hm ↦ by
    by_contra hm_ge; rw [Set.mem_Iio, not_lt] at hm_ge; exact h12_not (hS_down 12 m hm hm_ge))
    (by rw [hS_card, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]) (Set.finite_Iio 12)
  rw [show (stokesEigenvalue 3 hd (2 * Real.pi) n = 1 ↔ n ∈ S) from
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (one_le_stokesEigenvalue_two_pi 3 hd n)⟩, hS_eq,
    Set.mem_Iio]

/-- Every `d = 3, L = 2π` Stokes eigenbasis vector with frequency squared $1$ belongs to the
span of the first $12$ basis modes. -/
theorem stokesEigenbasis_mem_first_twelve_of_freq_eq_one (hd : 2 ≤ 3) {L : ℝ} [Fact (0 < L)]
    (hL : L = 2 * Real.pi) {n : ℕ} (hn : stokesEigenvalue 3 hd L n = 1) :
    stokesEigenbasis 3 hd L n ∈
      Submodule.span ℝ (stokesEigenbasis 3 hd L '' (Finset.range 12 : Set ℕ)) := by
  subst hL; exact Submodule.subset_span ⟨n, Finset.mem_coe.2
    (Finset.mem_range.2 ((stokesEigenvalue_two_pi_three_eq_one_iff hd n).1 hn)), rfl⟩

/-- Every $L^2$-solenoidal field on $[0, 2\pi]^3$ supported on unit-frequency wavevectors
$|k|^2 = 1$ lies in the span of the first $12$ Stokes eigenbasis vectors. -/
theorem mem_span_first_twelve_of_freq_eq_one (hd : 2 ≤ 3) {L : ℝ} [Fact (0 < L)]
    (hL : L = 2 * Real.pi) {u : PeriodicSolenoidalL2 3 L}
    (hu : ∀ i : Fin 3, ∀ k : Fin 3 → ℤ, periodicFreqSq L k ≠ 1 →
      torusCosCoeff (u.comp i) k = 0 ∧ torusSinCoeff (u.comp i) k = 0) :
    u ∈ Submodule.span ℝ (stokesEigenbasis 3 hd L '' (Finset.range 12 : Set ℕ)) := by
  subst hL; let b := stokesEigenbasis 3 hd (2 * Real.pi)
  have hzero : ∀ n ∉ Finset.range 12, (b.repr u) n • b n = 0 := fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    have hne : periodicFreqSq (2 * Real.pi) (stokesEigenFreq 3 hd n) ≠ 1 := by
      rw [← stokesEigenvalue_def]
      exact mt (stokesEigenvalue_two_pi_three_eq_one_iff hd n).1 (by omega)
    have hin : ⟪b n, u⟫_ℝ = 0 := by
      dsimp only [b]; rw [stokesEigenbasis_eq_raw, inner_rawStokesMode_left]
      dsimp only [stokesEigenFreq] at hne
      cases (stokesIndexEquiv 3 hd n).2.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_zero fun i _ ↦ by rw [(hu i _ hne).1, mul_zero], mul_zero]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_zero fun i _ ↦ by rw [(hu i _ hne).2, mul_zero], mul_zero]
    rw [b.repr_apply_apply, hin, zero_smul]
  rw [((hasSum_sum_of_ne_finset_zero hzero).unique (b.hasSum_repr u)).symm]
  exact Submodule.sum_mem _ fun n hn ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, Finset.mem_coe.2 hn, rfl⟩)

end StokesEigenbasis

/-! ### 3. Galerkin Projections in $H$ and $V$ -/

section GalerkinProjections

private theorem projSum_inner_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℕ → E) (m : ℕ) (u v : E) :
    ⟪∑ n ∈ Finset.range m, ⟪b n, u⟫_ℝ • b n, v⟫_ℝ =
      ∑ n ∈ Finset.range m, ⟪b n, u⟫_ℝ * ⟪b n, v⟫_ℝ := by
  simp only [sum_inner, inner_smul_left, conj_trivial]

private theorem projSum_inner_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : ℕ → E} (hb : Orthonormal ℝ b) (m : ℕ) (u : E) {k : ℕ} (hk : k ∈ Finset.range m) :
    ⟪b k, ∑ n ∈ Finset.range m, ⟪b n, u⟫_ℝ • b n⟫_ℝ = ⟪b k, u⟫_ℝ := by
  rw [inner_sum]; simp_rw [inner_smul_right, orthonormal_iff_ite.1 hb]; simp [hk]

private theorem projSum_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : ℕ → E} (hb : Orthonormal ℝ b) (m : ℕ) (u : E) :
    ‖∑ n ∈ Finset.range m, ⟪b n, u⟫_ℝ • b n‖ ^ 2 = ∑ n ∈ Finset.range m, ⟪b n, u⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, projSum_inner_left]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [projSum_inner_basis hb m u hn, sq]

private theorem projSum_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : ℕ → E} (hb : Orthonormal ℝ b) (m : ℕ) (u : E) :
    ‖∑ n ∈ Finset.range m, ⟪b n, u⟫_ℝ • b n‖ ≤ ‖u‖ := by
  let p := ∑ n ∈ Finset.range m, ⟪b n, u⟫_ℝ • b n
  have hperp : ⟪u - p, p⟫_ℝ = 0 := by
    rw [real_inner_comm p (u - p), inner_sub_right, projSum_inner_left, projSum_inner_left,
      show (∑ n ∈ Finset.range m, ⟪b n, u⟫_ℝ * ⟪b n, p⟫_ℝ) =
        ∑ n ∈ Finset.range m, ⟪b n, u⟫_ℝ * ⟪b n, u⟫_ℝ from Finset.sum_congr rfl fun n hn ↦ by
        dsimp only [p]; rw [projSum_inner_basis hb m u hn], sub_self]
  have hsq : ‖p‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hadd : ‖u‖ ^ 2 = ‖u - p‖ ^ 2 + ‖p‖ ^ 2 := by
      conv_lhs => rw [(sub_add_cancel u p).symm]
      rw [norm_add_sq_real, hperp, mul_zero, add_zero]
    linarith [sq_nonneg ‖u - p‖]
  nlinarith [norm_nonneg p, norm_nonneg u]

private theorem projSum_eq_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : ℕ → E} (hb : Orthonormal ℝ b) (m : ℕ)
    (W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (hW : W = Submodule.span ℝ (b '' (Finset.range m : Set ℕ))) (u : E) :
    (∑ n ∈ Finset.range m, ⟪b n, u⟫_ℝ • b n) = W.starProjection u := by
  subst hW; let p := ∑ n ∈ Finset.range m, ⟪b n, u⟫_ℝ • b n
  have hp_mem : p ∈ Submodule.span ℝ (b '' (Finset.range m : Set ℕ)) := Submodule.sum_mem _
    fun n hn ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, Finset.mem_coe.2 hn, rfl⟩)
  have hperp : ∀ w ∈ Submodule.span ℝ (b '' (Finset.range m : Set ℕ)), ⟪u - p, w⟫_ℝ = 0 := by
    intro w hw; refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
    rcases hy with ⟨k, hk, rfl⟩
    rw [inner_sub_left, real_inner_comm (b k) u, real_inner_comm (b k) p,
      projSum_inner_basis hb m u (Finset.mem_coe.1 hk), sub_self]
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem hperp).symm

private def projSumCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : ℕ → E} (hb : Orthonormal ℝ b) (m : ℕ) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∑ n ∈ Finset.range m, ⟪b n, u⟫_ℝ • b n
      map_add' := fun _ _ ↦ by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, inner_smul_right, smul_smul, Finset.smul_sum] }
    1 fun u ↦ by rw [one_mul]; exact projSum_norm_le hb m u

/-- Finite-dimensional Galerkin subspace $\mathrm{span}\{w_0, \dots, w_{m-1}\}$ in $H$. -/
def galerkinSubspace (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    Submodule ℝ (PeriodicSolenoidalL2 d L) :=
  Submodule.span ℝ (stokesEigenbasis d hd L '' (Finset.range m : Set ℕ))

/-- Definitional unfolding of `galerkinSubspace`. -/
theorem galerkinSubspace_def (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    galerkinSubspace d hd L m =
      Submodule.span ℝ (stokesEigenbasis d hd L '' (Finset.range m : Set ℕ)) := by rfl

instance instFiniteDimensionalGalerkinSubspace (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)]
    (m : ℕ) : FiniteDimensional ℝ (galerkinSubspace d hd L m) := by
  rw [galerkinSubspace_def]
  exact FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image _)

/-- Finite-dimensional Galerkin subspace $\mathrm{span}\{w_0, \dots, w_{m-1}\}$ in $V$. -/
def galerkinSubspaceH1 (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    Submodule ℝ (PeriodicSolenoidalH1 d L) :=
  Submodule.span ℝ (stokesEigenbasisH1Normalized d hd L '' (Finset.range m : Set ℕ))

/-- Definitional unfolding of `galerkinSubspaceH1`. -/
theorem galerkinSubspaceH1_def (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    galerkinSubspaceH1 d hd L m =
      Submodule.span ℝ (stokesEigenbasisH1Normalized d hd L '' (Finset.range m : Set ℕ)) := by
  rfl

instance instFiniteDimensionalGalerkinSubspaceH1 (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)]
    (m : ℕ) : FiniteDimensional ℝ (galerkinSubspaceH1 d hd L m) := by
  rw [galerkinSubspaceH1_def]
  exact FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image _)

/-- Finite-dimensional Galerkin projection $P_m \colon H \to H$. -/
def galerkinProj (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    PeriodicSolenoidalL2 d L →L[ℝ] PeriodicSolenoidalL2 d L :=
  projSumCLM (stokesEigenbasis d hd L).orthonormal m

/-- Expansion of `galerkinProj d hd L m u` in the Stokes eigenbasis. -/
theorem galerkinProj_apply (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : PeriodicSolenoidalL2 d L) :
    galerkinProj d hd L m u = ∑ n ∈ Finset.range m,
      ⟪stokesEigenbasis d hd L n, u⟫_ℝ • stokesEigenbasis d hd L n := by
  unfold galerkinProj projSumCLM; rfl

/-- Finite-dimensional Galerkin projection $P_m^V \colon V \to V$. -/
def galerkinProjH1 (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    PeriodicSolenoidalH1 d L →L[ℝ] PeriodicSolenoidalH1 d L :=
  projSumCLM (stokesEigenbasisH1Normalized d hd L).orthonormal m

/-- Expansion of `galerkinProjH1 d hd L m u` in the normalized $H^1$ eigenbasis. -/
theorem galerkinProjH1_apply (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : PeriodicSolenoidalH1 d L) :
    galerkinProjH1 d hd L m u = ∑ n ∈ Finset.range m,
      ⟪stokesEigenbasisH1Normalized d hd L n, u⟫_ℝ • stokesEigenbasisH1Normalized d hd L n := by
  unfold galerkinProjH1 projSumCLM; rfl

/-- Expansion of `galerkinProjH1 d hd L m u` using $H$-inner products. -/
theorem galerkinProjH1_apply_eq (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ)
    (u : PeriodicSolenoidalH1 d L) :
    galerkinProjH1 d hd L m u = ∑ n ∈ Finset.range m,
      ⟪stokesEigenbasis d hd L n, u.toL2⟫_ℝ • stokesEigenbasisH1 d hd L n := by
  rw [galerkinProjH1_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpos := stokesEigenvalue_pos d hd hL.out.ne' n
  rw [stokesEigenbasisH1Normalized_apply, inner_smul_left, conj_trivial,
    inner_stokesEigenbasisH1_left, smul_smul]
  rw [show (Real.sqrt (stokesEigenvalue d hd L n))⁻¹ *
      (stokesEigenvalue d hd L n * ⟪stokesEigenbasis d hd L n, u.toL2⟫_ℝ) *
      (Real.sqrt (stokesEigenvalue d hd L n))⁻¹ =
      ⟪stokesEigenbasis d hd L n, u.toL2⟫_ℝ by
    field_simp [hpos.ne']; rw [Real.sq_sqrt hpos.le]]

/-- Compatibility of Galerkin projections in $H$ and $V$. -/
@[simp, grind =]
theorem galerkinProj_toL2 (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : PeriodicSolenoidalH1 d L) :
    (galerkinProjH1 d hd L m u).toL2 = galerkinProj d hd L m u.toL2 := by
  rw [galerkinProjH1_apply_eq, galerkinProj_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, stokesEigenbasisH1_toL2]

/-- `galerkinProj d hd L m` is the orthogonal projection onto `galerkinSubspace d hd L m`. -/
theorem galerkinProj_eq_starProjection (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : PeriodicSolenoidalL2 d L) :
    galerkinProj d hd L m u = (galerkinSubspace d hd L m).starProjection u :=
  projSum_eq_starProjection (stokesEigenbasis d hd L).orthonormal m
    (galerkinSubspace d hd L m) (galerkinSubspace_def d hd L m) u

/-- `galerkinProjH1 d hd L m` is the orthogonal projection onto `galerkinSubspaceH1 d hd L m`. -/
theorem galerkinProjH1_eq_starProjection (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : PeriodicSolenoidalH1 d L) :
    galerkinProjH1 d hd L m u = (galerkinSubspaceH1 d hd L m).starProjection u :=
  projSum_eq_starProjection (stokesEigenbasisH1Normalized d hd L).orthonormal m
    (galerkinSubspaceH1 d hd L m) (galerkinSubspaceH1_def d hd L m) u

/-- Idempotence of `galerkinProj`. -/
theorem galerkinProj_idem (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : PeriodicSolenoidalL2 d L) :
    galerkinProj d hd L m (galerkinProj d hd L m u) = galerkinProj d hd L m u := by
  rw [galerkinProj_apply, galerkinProj_apply]; exact Finset.sum_congr rfl fun n hn ↦ by
    rw [projSum_inner_basis (stokesEigenbasis d hd L).orthonormal m u hn]

/-- Idempotence of `galerkinProjH1`. -/
theorem galerkinProjH1_idem (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : PeriodicSolenoidalH1 d L) :
    galerkinProjH1 d hd L m (galerkinProjH1 d hd L m u) = galerkinProjH1 d hd L m u := by
  rw [galerkinProjH1_apply, galerkinProjH1_apply]; exact Finset.sum_congr rfl fun n hn ↦ by
    rw [projSum_inner_basis (stokesEigenbasisH1Normalized d hd L).orthonormal m u hn]

/-- Self-adjointness of `galerkinProj` in $H$. -/
theorem inner_galerkinProj_left (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u v : PeriodicSolenoidalL2 d L) :
    ⟪galerkinProj d hd L m u, v⟫_ℝ = ⟪u, galerkinProj d hd L m v⟫_ℝ := by
  rw [galerkinProj_apply, galerkinProj_apply, projSum_inner_left]
  conv_rhs => rw [real_inner_comm, projSum_inner_left]
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

/-- Self-adjointness of `galerkinProjH1` in $V$. -/
theorem inner_galerkinProjH1_left (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u v : PeriodicSolenoidalH1 d L) :
    ⟪galerkinProjH1 d hd L m u, v⟫_ℝ = ⟪u, galerkinProjH1 d hd L m v⟫_ℝ := by
  rw [galerkinProjH1_apply, galerkinProjH1_apply, projSum_inner_left]
  conv_rhs => rw [real_inner_comm, projSum_inner_left]
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

/-- Contraction bound `‖galerkinProj d hd L m u‖ ≤ ‖u‖`. -/
theorem norm_galerkinProj_le (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : PeriodicSolenoidalL2 d L) : ‖galerkinProj d hd L m u‖ ≤ ‖u‖ :=
  projSum_norm_le (stokesEigenbasis d hd L).orthonormal m u

/-- Contraction bound `‖galerkinProjH1 d hd L m u‖ ≤ ‖u‖`. -/
theorem norm_galerkinProjH1_le (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : PeriodicSolenoidalH1 d L) : ‖galerkinProjH1 d hd L m u‖ ≤ ‖u‖ :=
  projSum_norm_le (stokesEigenbasisH1Normalized d hd L).orthonormal m u

/-- Inverse Poincaré inequality on Galerkin modes: for $m \ge 1$,
`‖P_m^V u‖_V² ≤ λ_{m-1} ‖P_m u‖_H²`. -/
theorem norm_sq_galerkinProjH1_le (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [hL : Fact (0 < L)] {m : ℕ}
    (hm : 1 ≤ m) (u : PeriodicSolenoidalH1 d L) :
    ‖galerkinProjH1 d hd L m u‖ ^ 2 ≤
      stokesEigenvalue d hd L (m - 1) * ‖galerkinProj d hd L m u.toL2‖ ^ 2 := by
  rw [galerkinProjH1_apply, projSum_norm_sq (stokesEigenbasisH1Normalized d hd L).orthonormal,
    galerkinProj_apply, projSum_norm_sq (stokesEigenbasis d hd L).orthonormal, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn_lt : n < m := Finset.mem_range.1 hn
  have hpos := stokesEigenvalue_pos d hd hL.out.ne' n
  rw [stokesEigenbasisH1Normalized_apply, inner_smul_left, conj_trivial,
    inner_stokesEigenbasisH1_left, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpos.le,
    show (stokesEigenvalue d hd L n)⁻¹ * (stokesEigenvalue d hd L n ^ 2 *
        ⟪stokesEigenbasis d hd L n, u.toL2⟫_ℝ ^ 2) =
      stokesEigenvalue d hd L n * ⟪stokesEigenbasis d hd L n, u.toL2⟫_ℝ ^ 2 by
        field_simp [hpos.ne']]
  exact mul_le_mul_of_nonneg_right (monotone_stokesEigenvalue d hd L (by omega)) (sq_nonneg _)

/-- Strong $H$-convergence of Galerkin projections: `galerkinProj d hd L m u → u` as `m → ∞`. -/
theorem tendsto_galerkinProj (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)]
    (u : PeriodicSolenoidalL2 d L) : Tendsto (fun m ↦ galerkinProj d hd L m u) atTop (𝓝 u) := by
  simp_rw [galerkinProj_apply]; simpa only [HilbertBasis.repr_apply_apply] using
    ((stokesEigenbasis d hd L).hasSum_repr u).tendsto_sum_nat

/-- Strong $V$-convergence of Galerkin projections: `galerkinProjH1 d hd L m u → u` as `m → ∞`. -/
theorem tendsto_galerkinProjH1 (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)]
    (u : PeriodicSolenoidalH1 d L) : Tendsto (fun m ↦ galerkinProjH1 d hd L m u) atTop (𝓝 u) := by
  simp_rw [galerkinProjH1_apply]; simpa only [HilbertBasis.repr_apply_apply] using
    ((stokesEigenbasisH1Normalized d hd L).hasSum_repr u).tendsto_sum_nat

end GalerkinProjections

end UnitAddTorus
