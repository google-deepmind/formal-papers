/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# One-Dimensional Quantum Harmonic Oscillator, Reflection Identity, and Quasimode Equipartition

Self-adjoint realization of the one-dimensional quantum harmonic oscillator
$H = -\frac{d^2}{dx^2} + x^2$ on $L^2(\mathbb{R}; \mathbb{C})$ diagonalized in the Hermite
Hilbert basis `TauCeti.hermiteHilbertBasis ℂ` with eigenvalues $2j + 1$, together with the unitary
spatial reflection operator $R f(x) = f(-x)$, the Schrödinger unitary group $e^{-i\tau H}$,
differential-operator identification on compactly supported $H^2(\mathbb{R})$ functions, the
quarter-period reflection identity $e^{-i (\pi / 2) H} = e^{-i \pi / 2} R$, quasimode propagation
estimates, and half-line $L^2$-energy equipartition for harmonic oscillator quasimodes.

## Main declarations

- `TauCeti.l2Reflect`: unitary spatial reflection `f ↦ (x ↦ f (-x))` on `Lp ℂ 2 volume`, with
  `l2Reflect_def`, `coeFn_l2Reflect_ae`, `l2Reflect_symm`, `l2Reflect_involutive`,
  `l2Reflect_hermiteFunctionLp`, `setIntegral_Ioi_norm_sq_l2Reflect`, and
  `setIntegral_Iio_norm_sq_l2Reflect`.
- `TauCeti.harmonicOscillator1D`: the self-adjoint 1D quantum harmonic oscillator
  `H = -d²/dx² + x²` on `Lp ℂ 2 volume`, with `harmonicOscillator1D_def`,
  `isSelfAdjoint_harmonicOscillator1D`, `harmonicOscillator1D_isClosed`,
  `harmonicOscillator1D_denseDomain`, `hermiteFunctionLp_mem_harmonicOscillator1D_domain`,
  `harmonicOscillator1D_hermiteFunctionLp`, `inner_hermiteFunctionLp_harmonicOscillator1D`,
  `mem_harmonicOscillator1D_domain_iff_summable`, `norm_sq_harmonicOscillator1D_apply_eq_tsum`,
  `realSpectralPVM_harmonicOscillator1D`, `mem_harmonicOscillator1D_domain_of_compact_h2`, and
  `harmonicOscillator1D_apply_of_compact_h2`.
- `TauCeti.harmonicOscillatorGroup`: the Schrödinger unitary group `τ ↦ exp(-i τ H)` on
  `Lp ℂ 2 volume`, with `harmonicOscillatorGroup_def`, `harmonicOscillatorGroup_apply`,
  `isUnitary_harmonicOscillatorGroup`, `harmonicOscillatorGroup_apply_hermiteFunctionLp`,
  `inner_hermiteFunctionLp_harmonicOscillatorGroup`, `harmonicOscillatorGroup_pi_div_two`,
  `norm_harmonicOscillatorGroup_sub_exp_smul_le`, `norm_l2Reflect_sub_phase_smul_le`, and
  `abs_setIntegral_Ioi_sub_Iio_norm_sq_le`.
- `TauCeti.exists_even_eigenfunction_harmonicOscillator1D` and
  `TauCeti.exists_odd_eigenfunction_harmonicOscillator1D`: positive and negative `[Nontrivial]`
  eigenfunction and parity witnesses (`ψ₀` with eigenvalue `1` and `ψ₁` with eigenvalue `3`).

## References

* Won Sang Chung, Georg Junker, Luis M. Nieto, Hassan Hassanabadi, *A new time-dependent quantum
  theory based on Tsallis' distribution*, arXiv:2505.05419 (2025) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Interval Topology

namespace TauCeti

/-! ### 1. Unitary Spatial Reflection on $L^2(\mathbb{R}; \mathbb{C})$ -/

section Reflection

/-- Unitary spatial reflection `f ↦ (x ↦ f (-x))` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
def l2Reflect : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Eventually.of_forall neg_neg)

theorem l2Reflect_def :
    l2Reflect =
      Lp.compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg (volume : Measure ℝ))
        (Measure.measurePreserving_neg (volume : Measure ℝ))
        (Eventually.of_forall neg_neg) := by
  rfl

/-- Pointwise almost-everywhere action of `l2Reflect`: `(l2Reflect f) x = f (-x)` for a.e. `x`. -/
theorem coeFn_l2Reflect_ae (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (l2Reflect f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f (-x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Measure.measurePreserving_neg (volume : Measure ℝ)) (Eventually.of_forall neg_neg) f

@[simp, grind =]
theorem l2Reflect_symm : l2Reflect.symm = l2Reflect := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  have h1 := Lp.compMeasurePreservingₗᵢEquiv_symm_apply ℂ
    (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Eventually.of_forall neg_neg) f
  have h2 := Lp.compMeasurePreservingₗᵢEquiv_apply ℂ
    (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Eventually.of_forall neg_neg) f
  exact h1.trans h2.symm

@[simp, grind =]
theorem l2Reflect_involutive (f : Lp ℂ 2 (volume : Measure ℝ)) :
    l2Reflect (l2Reflect f) = f := by
  simpa only [l2Reflect_symm] using l2Reflect.symm_apply_apply f

/-- Spatial reflection acts on the `n`-th Hermite function by its parity `(-1) ^ n`. -/
@[simp, grind =]
theorem l2Reflect_hermiteFunctionLp (n : ℕ) :
    l2Reflect (hermiteFunctionLp ℂ n) = (-1 : ℂ) ^ n • hermiteFunctionLp ℂ n := by
  apply Lp.ext
  have hneg :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_hermiteFunctionLp (𝕜 := ℂ) n)
  filter_upwards [coeFn_l2Reflect_ae (hermiteFunctionLp ℂ n), hneg,
    Lp.coeFn_smul ((-1 : ℂ) ^ n) (hermiteFunctionLp ℂ n),
    coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x h1 h2 h3 h4
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul]
  change ((hermiteFunction n (-x) : ℝ) : ℂ) = (-1 : ℂ) ^ n * (hermiteFunction n x : ℂ)
  rw [hermiteFunction_neg]
  push_cast
  rfl

/-- Spatial reflection swaps the positive and negative half-line `L²` energies (`Ioi 0` to
`Iio 0`). -/
theorem setIntegral_Ioi_norm_sq_l2Reflect (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x in Set.Ioi (0 : ℝ), ‖(l2Reflect f : ℝ → ℂ) x‖ ^ 2 =
      ∫ x in Set.Iio (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2 := by
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ), ‖(l2Reflect f : ℝ → ℂ) x‖ ^ 2 =
        ∫ x in Set.Ioi (0 : ℝ), ‖(f : ℝ → ℂ) (-x)‖ ^ 2 := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [coeFn_l2Reflect_ae f] with x hx _
    rw [hx]
  rw [hcongr]
  have hpre : Set.Ioi (0 : ℝ) = (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) := by
    ext x
    simp
  rw [hpre]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ ‖(f : ℝ → ℂ) x‖ ^ 2) (Set.Iio (0 : ℝ))

/-- Spatial reflection swaps the negative and positive half-line `L²` energies (`Iio 0` to
`Ioi 0`). -/
theorem setIntegral_Iio_norm_sq_l2Reflect (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x in Set.Iio (0 : ℝ), ‖(l2Reflect f : ℝ → ℂ) x‖ ^ 2 =
      ∫ x in Set.Ioi (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2 := by
  simpa only [l2Reflect_involutive] using (setIntegral_Ioi_norm_sq_l2Reflect (l2Reflect f)).symm

end Reflection

/-! ### 2. The Self-Adjoint 1D Quantum Harmonic Oscillator Operator -/

section HarmonicOscillator1D

/-- The self-adjoint one-dimensional quantum harmonic oscillator `H = -d²/dx² + x²` on
`Lp ℂ 2 (volume : Measure ℝ)`, defined as the unitary conjugate of the discrete diagonal operator
`j ↦ 2 * j + 1` via the Hermite Hilbert basis `hermiteHilbertBasis ℂ`. -/
def harmonicOscillator1D :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (MeasureTheory.lpDiagonalOp fun j : ℕ ↦ ((2 * j + 1 : ℝ) : ℂ)).conj
    (hermiteHilbertBasis ℂ).repr.symm.toContinuousLinearEquiv.toLinearEquiv

theorem harmonicOscillator1D_def :
    harmonicOscillator1D =
      (MeasureTheory.lpDiagonalOp fun j : ℕ ↦ ((2 * j + 1 : ℝ) : ℂ)).conj
        (hermiteHilbertBasis ℂ).repr.symm.toContinuousLinearEquiv.toLinearEquiv := by
  rfl

/-- The 1D quantum harmonic oscillator `harmonicOscillator1D` is self-adjoint on `L²(ℝ; ℂ)`. -/
theorem isSelfAdjoint_harmonicOscillator1D : IsSelfAdjoint harmonicOscillator1D :=
  (MeasureTheory.isSelfAdjoint_hilbertBasis_diagonalOp_iff (hermiteHilbertBasis ℂ) _).mpr
    fun _ ↦ Complex.ofReal_im _

/-- The 1D quantum harmonic oscillator `harmonicOscillator1D` is a closed operator. -/
theorem harmonicOscillator1D_isClosed : harmonicOscillator1D.IsClosed :=
  isSelfAdjoint_harmonicOscillator1D.isClosed

/-- The domain of `harmonicOscillator1D` is dense in `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem harmonicOscillator1D_denseDomain :
    Dense (harmonicOscillator1D.domain : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  isSelfAdjoint_harmonicOscillator1D.dense_domain

/-- Every Hermite function `hermiteFunctionLp ℂ j` lies in the domain of `harmonicOscillator1D`. -/
theorem hermiteFunctionLp_mem_harmonicOscillator1D_domain (j : ℕ) :
    hermiteFunctionLp ℂ j ∈ harmonicOscillator1D.domain := by
  rw [harmonicOscillator1D_def, LinearPMap.mem_conj_domain_iff]
  change (hermiteHilbertBasis ℂ).repr (hermiteFunctionLp ℂ j) ∈ _
  rw [hermiteHilbertBasis_repr_self]
  exact MeasureTheory.lpDiagonalOp_single_mem _ j 1

/-- Every Hermite function `hermiteFunctionLp ℂ j` is an eigenfunction of `harmonicOscillator1D`
with eigenvalue `2 * j + 1`. -/
@[simp, grind =]
theorem harmonicOscillator1D_hermiteFunctionLp (j : ℕ) :
    harmonicOscillator1D ⟨hermiteFunctionLp ℂ j,
        hermiteFunctionLp_mem_harmonicOscillator1D_domain j⟩ =
      ((2 * j + 1 : ℝ) : ℂ) • hermiteFunctionLp ℂ j := by
  change (MeasureTheory.lpDiagonalOp fun k : ℕ ↦ ((2 * k + 1 : ℝ) : ℂ)).conj
      (hermiteHilbertBasis ℂ).repr.symm.toContinuousLinearEquiv.toLinearEquiv
      ⟨hermiteFunctionLp ℂ j, hermiteFunctionLp_mem_harmonicOscillator1D_domain j⟩ = _
  rw [LinearPMap.conj_apply]
  have harg :
      (⟨(hermiteHilbertBasis ℂ).repr.symm.toContinuousLinearEquiv.toLinearEquiv.symm
            (hermiteFunctionLp ℂ j),
          (LinearPMap.mem_conj_domain_iff.mp
            (hermiteFunctionLp_mem_harmonicOscillator1D_domain j))⟩ :
        (MeasureTheory.lpDiagonalOp fun k : ℕ ↦ ((2 * k + 1 : ℝ) : ℂ)).domain) =
      ⟨lp.single 2 j (1 : ℂ), MeasureTheory.lpDiagonalOp_single_mem _ j 1⟩ := by
    apply Subtype.ext
    exact hermiteHilbertBasis_repr_self (𝕜 := ℂ) j
  rw [harg, MeasureTheory.lpDiagonalOp_single]
  change (hermiteHilbertBasis ℂ).repr.symm
      (((2 * j + 1 : ℝ) : ℂ) • lp.single 2 j (1 : ℂ)) = _
  rw [map_smul, ← hermiteHilbertBasis_repr_self (𝕜 := ℂ) j,
    LinearIsometryEquiv.symm_apply_apply]

/-- Hermite coordinate formula for `harmonicOscillator1D`:
`⟪ψ_j, H f⟫ = (2 * j + 1) * ⟪ψ_j, f⟫`. -/
theorem inner_hermiteFunctionLp_harmonicOscillator1D (f : harmonicOscillator1D.domain) (j : ℕ) :
    ⟪hermiteFunctionLp ℂ j, harmonicOscillator1D f⟫_ℂ =
      ((2 * j + 1 : ℝ) : ℂ) * ⟪hermiteFunctionLp ℂ j, (f : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ := by
  have hsym := isSelfAdjoint_harmonicOscillator1D.isFormalAdjoint
    ⟨hermiteFunctionLp ℂ j, hermiteFunctionLp_mem_harmonicOscillator1D_domain j⟩ f
  rw [← hsym, harmonicOscillator1D_hermiteFunctionLp, inner_smul_left, Complex.conj_ofReal]

/-- Summability characterization of the maximal domain of `harmonicOscillator1D`:
`f ∈ D(H)` iff `∑_j (2j + 1)² |⟪ψ_j, f⟫|² < ∞`. -/
theorem mem_harmonicOscillator1D_domain_iff_summable (f : Lp ℂ 2 (volume : Measure ℝ)) :
    f ∈ harmonicOscillator1D.domain ↔
      Summable fun j : ℕ ↦ (2 * j + 1 : ℝ) ^ 2 * ‖⟪hermiteFunctionLp ℂ j, f⟫_ℂ‖ ^ 2 := by
  rw [harmonicOscillator1D_def, LinearPMap.mem_conj_domain_iff,
    MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  refine summable_congr fun j ↦ ?_
  change ‖((2 * j + 1 : ℝ) : ℂ)‖ ^ 2 * ‖(hermiteHilbertBasis ℂ).repr f j‖ ^ 2 = _
  rw [hermiteHilbertBasis_repr_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Parseval norm-square formula for `harmonicOscillator1D`:
`‖H f‖² = ∑_j (2j + 1)² |⟪ψ_j, f⟫|²`. -/
theorem norm_sq_harmonicOscillator1D_apply_eq_tsum (f : harmonicOscillator1D.domain) :
    ‖harmonicOscillator1D f‖ ^ 2 =
      ∑' j : ℕ, (2 * j + 1 : ℝ) ^ 2 *
        ‖⟪hermiteFunctionLp ℂ j, (f : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ‖ ^ 2 := by
  rw [← tsum_norm_sq_inner_hermiteFunctionLp (harmonicOscillator1D f)]
  refine tsum_congr fun j ↦ ?_
  rw [inner_hermiteFunctionLp_harmonicOscillator1D, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- The real spectral PVM of `harmonicOscillator1D` is the atomic eigenbasis PVM of
`hermiteHilbertBasis ℂ` with eigenvalues `j ↦ 2 * j + 1`. -/
theorem realSpectralPVM_harmonicOscillator1D :
    harmonicOscillator1D.realSpectralPVM isSelfAdjoint_harmonicOscillator1D =
      ProjValMeasure.eigenbasisPVM (hermiteHilbertBasis ℂ) (fun j : ℕ ↦ (2 * j + 1 : ℝ)) := by
  refine LinearPMap.realSpectralPVM_eq_eigenbasisPVM isSelfAdjoint_harmonicOscillator1D
    (hermiteHilbertBasis ℂ) fun j ↦ ?_
  rw [coe_hermiteHilbertBasis]
  exact ⟨hermiteFunctionLp_mem_harmonicOscillator1D_domain j,
    harmonicOscillator1D_hermiteFunctionLp j⟩

/-! #### Differential-operator identification on compactly supported $H^2(\mathbb{R})$ functions -/

private lemma memLp_two_of_continuous_zero_outside_Icc {a b : ℝ} {u : ℝ → ℂ}
    (hcont : Continuous u) (hsupp : ∀ x, x ∉ Set.Icc a b → u x = 0) :
    MemLp u 2 (volume : Measure ℝ) :=
  hcont.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
      by_contra fun hnot ↦ hx (hsupp x hnot))

private lemma boundary_eq_zero_of_continuous_zero_outside_Icc {a b : ℝ}
    {f : ℝ → ℂ} (hcont : Continuous f) (hsupp : ∀ x, x ∉ Set.Icc a b → f x = 0) :
    f a = 0 ∧ f b = 0 := by
  constructor
  · have ha : a ∈ closure (Set.Iio a) := by
      rw [closure_Iio]
      exact le_rfl
    have hsub : Set.Iio a ⊆ f ⁻¹' {0} := fun x hx ↦
      Set.mem_singleton_iff.mpr (hsupp x fun hmem ↦ not_lt_of_ge hmem.1 hx)
    exact Set.mem_singleton_iff.mp
      (closure_minimal hsub (isClosed_singleton.preimage hcont) ha)
  · have hb : b ∈ closure (Set.Ioi b) := by
      rw [closure_Ioi]
      exact le_rfl
    have hsub : Set.Ioi b ⊆ f ⁻¹' {0} := fun x hx ↦
      Set.mem_singleton_iff.mpr (hsupp x fun hmem ↦ not_lt_of_ge hmem.2 hx)
    exact Set.mem_singleton_iff.mp
      (closure_minimal hsub (isClosed_singleton.preimage hcont) hb)

private lemma ae_zero_outside_Icc_of_ftc {a b : ℝ} {u' u'' : ℝ → ℂ}
    (hu'_supp : ∀ x, x ∉ Set.Icc a b → u' x = 0)
    (hu''_mem : MemLp u'' 2 (volume : Measure ℝ))
    (hftc : ∀ x y, u' y - u' x = ∫ t in x..y, u'' t) :
    (∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt u' (u'' x) x) ∧
      (∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.Icc a b → u'' x = 0) := by
  have hloc : LocallyIntegrable u'' volume := hu''_mem.locallyIntegrable one_le_two
  have hderiv : ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt u' (u'' x) x := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with x hx
    have h1 := (hx 0).const_add (u' 0)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    have hy := hftc 0 y
    linear_combination hy
  refine ⟨hderiv, ?_⟩
  filter_upwards [hderiv] with x hx hnot
  have hev : u' =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with y hy
    exact hu'_supp y hy
  exact hx.unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev)

private lemma inner_hermiteFunctionLp_eq_harmonic_diff_of_compact_h2 {a b : ℝ}
    {u u' u'' : ℝ → ℂ} {uLp : Lp ℂ 2 (volume : Measure ℝ)}
    (hu_ae : (uLp : ℝ → ℂ) =ᵐ[volume] u)
    (hu_supp : ∀ x, x ∉ Set.Icc a b → u x = 0)
    (hu'_supp : ∀ x, x ∉ Set.Icc a b → u' x = 0)
    (hdu : ∀ x, HasDerivAt u (u' x) x)
    (hu'_cont : Continuous u')
    (hu''_mem : MemLp u'' 2 (volume : Measure ℝ))
    (hftc : ∀ x y, u' y - u' x = ∫ t in x..y, u'' t) :
    let g : ℝ → ℂ := fun x ↦ -u'' x + ((x ^ 2 : ℝ) : ℂ) * u x
    ∃ hg_mem : MemLp g 2 (volume : Measure ℝ),
      ∀ j : ℕ, ⟪hermiteFunctionLp ℂ j, hg_mem.toLp g⟫_ℂ =
        ((2 * j + 1 : ℝ) : ℂ) * ⟪hermiteFunctionLp ℂ j, uLp⟫_ℂ := by
  intro g
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hdu x).continuousAt
  have hx2u_mem : MemLp (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ) * u x) 2 (volume : Measure ℝ) :=
    memLp_two_of_continuous_zero_outside_Icc
      ((Complex.continuous_ofReal.comp (continuous_id.pow 2)).mul hu_cont)
      fun x hx ↦ by rw [hu_supp x hx, mul_zero]
  have hg_mem : MemLp g 2 (volume : Measure ℝ) := hu''_mem.neg.add hx2u_mem
  refine ⟨hg_mem, fun j ↦ ?_⟩
  obtain ⟨hu'_deriv, hu''_supp⟩ := ae_zero_outside_Icc_of_ftc hu'_supp hu''_mem hftc
  set ψ : ℝ → ℂ := fun x ↦ (hermiteFunction j x : ℂ)
  set ψ' : ℝ → ℂ := fun x ↦ ((deriv (hermiteFunction j) x : ℝ) : ℂ)
  set ψ'' : ℝ → ℂ := fun x ↦ ((deriv (deriv (hermiteFunction j)) x : ℝ) : ℂ)
  have hinner_g :
      ⟪hermiteFunctionLp ℂ j, hg_mem.toLp g⟫_ℂ = ∫ x : ℝ, ψ x * g x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hermiteFunctionLp (𝕜 := ℂ) j, hg_mem.coeFn_toLp] with x hψx hgx
    rw [hψx, hgx]
    simp [ψ, RCLike.inner_apply, mul_comm]
  have hinner_u :
      ⟪hermiteFunctionLp ℂ j, uLp⟫_ℂ = ∫ x : ℝ, ψ x * u x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hermiteFunctionLp (𝕜 := ℂ) j, hu_ae] with x hψx hux
    rw [hψx, hux]
    simp [ψ, RCLike.inner_apply, mul_comm]
  rw [hinner_g, hinner_u]
  rcases le_or_gt a b with hab | hba
  · have ⟨hua, hub⟩ := boundary_eq_zero_of_continuous_zero_outside_Icc hu_cont hu_supp
    have ⟨hu'a, hu'b⟩ := boundary_eq_zero_of_continuous_zero_outside_Icc hu'_cont hu'_supp
    have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦ by
      have hd : HasDerivAt (hermiteFunction j) (deriv (hermiteFunction j) x) x :=
        (hasDerivAt_hermiteFunction j x).differentiableAt.hasDerivAt
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
    have hψ'_deriv : ∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x := fun x ↦ by
      have hd : HasDerivAt (deriv (hermiteFunction j)) (deriv (deriv (hermiteFunction j)) x) x :=
        (hasDerivAt_deriv_hermiteFunction j x).differentiableAt.hasDerivAt
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
    have hψ'_cont : Continuous ψ' :=
      continuous_iff_continuousAt.mpr fun x ↦ (hψ'_deriv x).continuousAt
    have hψ''_cont : Continuous ψ'' := by
      have heq : ψ'' = fun x : ℝ ↦ (((x ^ 2 - (2 * j + 1)) * hermiteFunction j x : ℝ) : ℂ) := by
        ext x
        simp [ψ'', deriv_deriv_hermiteFunction]
      rw [heq]
      exact Complex.continuous_ofReal.comp
        (((continuous_id.pow 2).sub continuous_const).mul (continuous_hermiteFunction j))
    have hu''_loc : LocallyIntegrable u'' volume := hu''_mem.locallyIntegrable one_le_two
    have hu''_int : IntervalIntegrable u'' volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hu''_loc.integrableOn_isCompact isCompact_Icc)
    have hψ_ac : AbsolutelyContinuousOnInterval ψ a b := by
      have hI := (hψ'_cont.intervalIntegrable a b).absolutelyContinuousOnInterval_intervalIntegral'
        (left_mem_uIcc (a := a) (b := b))
      have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ ψ a) a b :=
        (LipschitzWith.const (ψ a)).lipschitzOnWith.absolutelyContinuousOnInterval
      refine (hc.add hI).congr fun t _ ↦ ?_
      simp only [Pi.add_apply]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hψ_deriv x)
        (hψ'_cont.intervalIntegrable a t)]
      abel
    have hu'_ac : AbsolutelyContinuousOnInterval u' a b := by
      have hI := hu''_int.absolutelyContinuousOnInterval_intervalIntegral'
        (left_mem_uIcc (a := a) (b := b))
      refine hI.congr fun t _ ↦ ?_
      dsimp only
      rw [← hftc a t, hu'a, sub_zero]
    have hibp1 :
        ∫ t in a..b, ψ t * u'' t = -(∫ t in a..b, ψ' t * u' t) := by
      have h := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
        hψ_ac hu'_ac (Eventually.of_forall fun t _ ↦ hψ_deriv t)
        (hu'_deriv.mono fun t ht _ ↦ ht)
      rw [hu'b, hu'a, mul_zero, mul_zero, sub_zero, zero_sub] at h
      exact h
    have hibp2 :
        ∫ t in a..b, ψ' t * u' t = -(∫ t in a..b, ψ'' t * u t) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun t _ ↦ hψ'_deriv t) (fun t _ ↦ hdu t)
        (hψ''_cont.intervalIntegrable a b) (hu'_cont.intervalIntegrable a b)
      rw [hub, hua, mul_zero, mul_zero, sub_zero, zero_sub] at h
      exact h
    have hg_eq : ∫ x : ℝ, ψ x * g x = ∫ x in a..b, ψ x * g x := by
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
      filter_upwards [hu''_supp] with x hx hnot
      simp [g, hx hnot, hu_supp x hnot]
    have hu_eq : ∫ x : ℝ, ψ x * u x = ∫ x in a..b, ψ x * u x := by
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hnot ↦ by simp [hu_supp x hnot]).symm
    have hpsi_cont : Continuous ψ :=
      Complex.continuous_ofReal.comp (continuous_hermiteFunction j)
    have hint1 : IntervalIntegrable (fun t ↦ -(ψ t * u'' t)) volume a b :=
      (hu''_int.continuousOn_mul hpsi_cont.continuousOn).neg
    have hint2 : IntervalIntegrable (fun t ↦ ψ t * (((t ^ 2 : ℝ) : ℂ) * u t)) volume a b :=
      (hpsi_cont.mul ((Complex.continuous_ofReal.comp (continuous_id.pow 2)).mul
        hu_cont)).intervalIntegrable a b
    have hint3 : IntervalIntegrable (fun t ↦ -(ψ'' t * u t)) volume a b :=
      (hψ''_cont.mul hu_cont).neg.intervalIntegrable a b
    rw [hg_eq, hu_eq]
    calc
      ∫ t in a..b, ψ t * g t
          = ∫ t in a..b, (-(ψ t * u'' t) + ψ t * (((t ^ 2 : ℝ) : ℂ) * u t)) :=
            intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g]; ring
      _ = (∫ t in a..b, -(ψ t * u'' t)) +
            ∫ t in a..b, ψ t * (((t ^ 2 : ℝ) : ℂ) * u t) :=
            intervalIntegral.integral_add hint1 hint2
      _ = (∫ t in a..b, -(ψ'' t * u t)) +
            ∫ t in a..b, ψ t * (((t ^ 2 : ℝ) : ℂ) * u t) := by
            rw [intervalIntegral.integral_neg, hibp1, hibp2, neg_neg,
              ← intervalIntegral.integral_neg]
      _ = ∫ t in a..b, (-(ψ'' t * u t) + ψ t * (((t ^ 2 : ℝ) : ℂ) * u t)) :=
            (intervalIntegral.integral_add hint3 hint2).symm
      _ = ∫ t in a..b, ((2 * j + 1 : ℝ) : ℂ) * (ψ t * u t) := by
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            have hosc :
                -ψ'' t + ((t ^ 2 : ℝ) : ℂ) * ψ t = ((2 * j + 1 : ℝ) : ℂ) * ψ t := by
              have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (hermiteFunction_oscillator j t)
              simpa [ψ, ψ''] using h
            linear_combination u t * hosc
      _ = ((2 * j + 1 : ℝ) : ℂ) * ∫ t in a..b, ψ t * u t :=
            intervalIntegral.integral_const_mul _ _
  · have hnot : ∀ x : ℝ, x ∉ Set.Icc a b := fun x hx ↦ not_lt_of_ge (hx.1.trans hx.2) hba
    have hg0 : (fun x : ℝ ↦ ψ x * g x) =ᵐ[volume] fun _ ↦ 0 := by
      filter_upwards [hu''_supp] with x hx
      simp [g, hx (hnot x), hu_supp x (hnot x)]
    have hu0 : (fun x : ℝ ↦ ψ x * u x) = fun _ ↦ 0 := by
      ext x
      simp [hu_supp x (hnot x)]
    rw [integral_congr_ae hg0, hu0, integral_zero, mul_zero]

/-- **Domain membership for compactly supported $H^2(\mathbb{R})$ functions.** If `u` and `u'`
vanish outside `[a, b]`, `u' = du/dx` everywhere, `u'` is continuous, `u'' ∈ L²(ℝ)`, and `u'` is
the indefinite integral of `u''`, then the `L²` class `uLp` of `u` belongs to
`harmonicOscillator1D.domain`. -/
theorem mem_harmonicOscillator1D_domain_of_compact_h2 {a b : ℝ} {u u' u'' : ℝ → ℂ}
    {uLp : Lp ℂ 2 (volume : Measure ℝ)}
    (hu_ae : (uLp : ℝ → ℂ) =ᵐ[volume] u)
    (hu_supp : ∀ x, x ∉ Set.Icc a b → u x = 0)
    (hu'_supp : ∀ x, x ∉ Set.Icc a b → u' x = 0)
    (hdu : ∀ x, HasDerivAt u (u' x) x)
    (hu'_cont : Continuous u')
    (hu''_mem : MemLp u'' 2 (volume : Measure ℝ))
    (hftc : ∀ x y, u' y - u' x = ∫ t in x..y, u'' t) :
    uLp ∈ harmonicOscillator1D.domain := by
  obtain ⟨hg_mem, hinner⟩ := inner_hermiteFunctionLp_eq_harmonic_diff_of_compact_h2
    hu_ae hu_supp hu'_supp hdu hu'_cont hu''_mem hftc
  rw [mem_harmonicOscillator1D_domain_iff_summable]
  refine (summable_norm_sq_inner_hermiteFunctionLp (hg_mem.toLp _)).congr fun j ↦ ?_
  rw [hinner j, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Differential-operator identification on compactly supported $H^2(\mathbb{R})$ functions.**
Under the hypotheses of `mem_harmonicOscillator1D_domain_of_compact_h2`, the self-adjoint operator
`harmonicOscillator1D` acts on `uLp` almost everywhere as `-u''(x) + x² u(x)`. -/
theorem harmonicOscillator1D_apply_of_compact_h2 {a b : ℝ} {u u' u'' : ℝ → ℂ}
    {uLp : Lp ℂ 2 (volume : Measure ℝ)}
    (hu_ae : (uLp : ℝ → ℂ) =ᵐ[volume] u)
    (hu_supp : ∀ x, x ∉ Set.Icc a b → u x = 0)
    (hu'_supp : ∀ x, x ∉ Set.Icc a b → u' x = 0)
    (hdu : ∀ x, HasDerivAt u (u' x) x)
    (hu'_cont : Continuous u')
    (hu''_mem : MemLp u'' 2 (volume : Measure ℝ))
    (hftc : ∀ x y, u' y - u' x = ∫ t in x..y, u'' t)
    (hu : uLp ∈ harmonicOscillator1D.domain) :
    (harmonicOscillator1D ⟨uLp, hu⟩ : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ -u'' x + ((x ^ 2 : ℝ) : ℂ) * u x := by
  obtain ⟨hg_mem, hinner⟩ := inner_hermiteFunctionLp_eq_harmonic_diff_of_compact_h2
    hu_ae hu_supp hu'_supp hdu hu'_cont hu''_mem hftc
  have heq : harmonicOscillator1D ⟨uLp, hu⟩ =
      hg_mem.toLp (fun x ↦ -u'' x + ((x ^ 2 : ℝ) : ℂ) * u x) := by
    apply (hermiteHilbertBasis ℂ).repr.injective
    ext j
    rw [hermiteHilbertBasis_repr_apply, hermiteHilbertBasis_repr_apply,
      inner_hermiteFunctionLp_harmonicOscillator1D, hinner j]
  rw [heq]
  exact hg_mem.coeFn_toLp

end HarmonicOscillator1D

/-! ### 3. Schrödinger Unitary Group, Reflection Identity, and Quasimode Equipartition -/

section UnitaryGroupAndEquipartition

/-- The Schrödinger unitary group `τ ↦ exp(-i τ H)` of the 1D quantum harmonic oscillator on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
def harmonicOscillatorGroup :
    TauCeti.Semigroups.StronglyContinuousGroup (Lp ℂ 2 (volume : Measure ℝ)) :=
  ProjValMeasure.pvmUnitaryGroup
    (ProjValMeasure.eigenbasisPVM (hermiteHilbertBasis ℂ) fun j : ℕ ↦ -(2 * j + 1 : ℝ))

theorem harmonicOscillatorGroup_def :
    harmonicOscillatorGroup =
      ProjValMeasure.pvmUnitaryGroup
        (ProjValMeasure.eigenbasisPVM (hermiteHilbertBasis ℂ) fun j : ℕ ↦ -(2 * j + 1 : ℝ)) := by
  rfl

/-- Pointwise evaluation of `harmonicOscillatorGroup τ` as a spectral integral. -/
theorem harmonicOscillatorGroup_apply (τ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    harmonicOscillatorGroup τ f =
      (ProjValMeasure.eigenbasisPVM (hermiteHilbertBasis ℂ) fun j : ℕ ↦ -(2 * j + 1 : ℝ)).integral
        (ProjValMeasure.expISymbol τ) f :=
  ProjValMeasure.pvmUnitaryGroup_apply _ τ f

/-- The Schrödinger group `harmonicOscillatorGroup` is unitary. -/
theorem isUnitary_harmonicOscillatorGroup : harmonicOscillatorGroup.IsUnitary :=
  ProjValMeasure.isUnitary_pvmUnitaryGroup _

/-- Action of the Schrödinger unitary group on the `j`-th Hermite function:
`exp(-i τ H) ψ_j = exp(-i τ (2j + 1)) ψ_j`. -/
@[simp, grind =]
theorem harmonicOscillatorGroup_apply_hermiteFunctionLp (τ : ℝ) (j : ℕ) :
    harmonicOscillatorGroup τ (hermiteFunctionLp ℂ j) =
      Complex.exp (-(Complex.I * (τ : ℂ) * ((2 * j + 1 : ℝ) : ℂ))) •
        hermiteFunctionLp ℂ j := by
  rw [harmonicOscillatorGroup_apply]
  have h := ProjValMeasure.integral_eigenbasisPVM_basis (hermiteHilbertBasis ℂ)
    (fun k : ℕ ↦ -(2 * k + 1 : ℝ)) (ProjValMeasure.expISymbol τ) j
  rw [coe_hermiteHilbertBasis, ProjValMeasure.expISymbol_apply] at h
  rw [h]
  congr 2
  push_cast
  ring

/-- Hermite coordinate formula for the Schrödinger unitary group:
`⟪ψ_j, exp(-i τ H) f⟫ = exp(-i τ (2j + 1)) ⟪ψ_j, f⟫`. -/
theorem inner_hermiteFunctionLp_harmonicOscillatorGroup (τ : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (j : ℕ) :
    ⟪hermiteFunctionLp ℂ j, harmonicOscillatorGroup τ f⟫_ℂ =
      Complex.exp (-(Complex.I * (τ : ℂ) * ((2 * j + 1 : ℝ) : ℂ))) *
        ⟪hermiteFunctionLp ℂ j, f⟫_ℂ := by
  rw [harmonicOscillatorGroup_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ProjValMeasure.star_expISymbol]
  have h := ProjValMeasure.integral_eigenbasisPVM_basis (hermiteHilbertBasis ℂ)
    (fun k : ℕ ↦ -(2 * k + 1 : ℝ)) (ProjValMeasure.expISymbol (-τ)) j
  rw [coe_hermiteHilbertBasis, ProjValMeasure.expISymbol_apply] at h
  rw [h, inner_smul_left, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- **Quarter-period reflection identity.** At time `τ = π / 2`, the harmonic oscillator
Schrödinger evolution acts as spatial reflection up to the global phase `exp(-i π / 2)`:
`exp(-i (π / 2) H) f = exp(-i π / 2) • l2Reflect f`. -/
theorem harmonicOscillatorGroup_pi_div_two (f : Lp ℂ 2 (volume : Measure ℝ)) :
    harmonicOscillatorGroup (Real.pi / 2) f =
      Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) • l2Reflect f := by
  apply (hermiteHilbertBasis ℂ).repr.injective
  ext j
  rw [hermiteHilbertBasis_repr_apply, hermiteHilbertBasis_repr_apply,
    inner_hermiteFunctionLp_harmonicOscillatorGroup, inner_smul_right]
  have hrefl :
      ⟪hermiteFunctionLp ℂ j, l2Reflect f⟫_ℂ =
        (-1 : ℂ) ^ j * ⟪hermiteFunctionLp ℂ j, f⟫_ℂ := by
    calc
      ⟪hermiteFunctionLp ℂ j, l2Reflect f⟫_ℂ
          = ⟪l2Reflect (hermiteFunctionLp ℂ j), l2Reflect (l2Reflect f)⟫_ℂ :=
            (l2Reflect.inner_map_map _ _).symm
      _ = ⟪(-1 : ℂ) ^ j • hermiteFunctionLp ℂ j, f⟫_ℂ := by
            rw [l2Reflect_hermiteFunctionLp, l2Reflect_involutive]
      _ = (-1 : ℂ) ^ j * ⟪hermiteFunctionLp ℂ j, f⟫_ℂ := by
            rw [inner_smul_left]
            simp
  rw [hrefl, ← mul_assoc]
  congr 1
  have hexp :
      Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * ((2 * j + 1 : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) *
          Complex.exp (-(Complex.I * (Real.pi : ℂ))) ^ j := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  congr 1
  have hneg1 : Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hneg1]

private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    set w : ℂ := Complex.I * ((θ / 2 : ℝ) : ℂ)
    have he1 : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp w * Complex.exp w := by
      rw [← Complex.exp_add]
      congr 1
      simp only [w]
      push_cast
      ring
    have he2 : Complex.exp w * Complex.exp (-w) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [Complex.ofReal_sin, Complex.sin, he1]
    field_simp [show (2 : ℂ) * Complex.I ≠ 0 by simp]
    change Complex.exp w ^ 2 - 1 =
      Complex.exp w * Complex.I ^ 2 * (Complex.exp (-w) - Complex.exp w)
    linear_combination
      (Complex.exp w ^ 2 - Complex.exp w * Complex.exp (-w)) * Complex.I_sq + he2
  rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_exp,
    show (Complex.I * ((θ / 2 : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc
    2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |θ| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring

private lemma norm_exp_neg_I_mul_sub_exp_neg_I_mul_le (τ a b : ℝ) :
    ‖Complex.exp (-(Complex.I * (τ : ℂ) * (a : ℂ))) -
        Complex.exp (-(Complex.I * (τ : ℂ) * (b : ℂ)))‖ ≤
      |τ| * |a - b| := by
  have hfac :
      Complex.exp (-(Complex.I * (τ : ℂ) * (a : ℂ))) -
          Complex.exp (-(Complex.I * (τ : ℂ) * (b : ℂ))) =
        Complex.exp (-(Complex.I * (τ : ℂ) * (b : ℂ))) *
          (Complex.exp (Complex.I * ((-τ * (a - b) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp,
    show (-(Complex.I * (τ : ℂ) * (b : ℂ))).re = 0 by simp, Real.exp_zero, one_mul]
  calc
    ‖Complex.exp (Complex.I * ((-τ * (a - b) : ℝ) : ℂ)) - 1‖
        ≤ |-τ * (a - b)| := norm_exp_I_mul_sub_one_le _
    _ = |τ| * |a - b| := by rw [abs_mul, abs_neg]

/-- **Quasimode propagation bound for the 1D quantum harmonic oscillator.** For any
`y ∈ harmonicOscillator1D.domain` and `Λ, τ : ℝ`,
`‖exp(-i τ H) y - exp(-i τ Λ) y‖ ≤ |τ| * ‖H y - Λ y‖`. -/
theorem norm_harmonicOscillatorGroup_sub_exp_smul_le
    (y : harmonicOscillator1D.domain) (Λ τ : ℝ) :
    ‖harmonicOscillatorGroup τ (y : Lp ℂ 2 (volume : Measure ℝ)) -
        Complex.exp (-(Complex.I * (τ : ℂ) * (Λ : ℂ))) •
          (y : Lp ℂ 2 (volume : Measure ℝ))‖ ≤
      |τ| * ‖harmonicOscillator1D y - (Λ : ℂ) • (y : Lp ℂ 2 (volume : Measure ℝ))‖ := by
  set y₀ : Lp ℂ 2 (volume : Measure ℝ) := (y : Lp ℂ 2 (volume : Measure ℝ))
  set lhsVec : Lp ℂ 2 (volume : Measure ℝ) :=
    harmonicOscillatorGroup τ y₀ - Complex.exp (-(Complex.I * (τ : ℂ) * (Λ : ℂ))) • y₀
  set rhsVec : Lp ℂ 2 (volume : Measure ℝ) := harmonicOscillator1D y - (Λ : ℂ) • y₀
  rw [← sq_le_sq₀ (norm_nonneg lhsVec) (mul_nonneg (abs_nonneg τ) (norm_nonneg rhsVec)),
    mul_pow, ← tsum_norm_sq_inner_hermiteFunctionLp lhsVec,
    ← tsum_norm_sq_inner_hermiteFunctionLp rhsVec, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j ↦ ?_)
    (summable_norm_sq_inner_hermiteFunctionLp lhsVec)
    ((summable_norm_sq_inner_hermiteFunctionLp rhsVec).mul_left (|τ| ^ 2))
  have hlhs :
      ⟪hermiteFunctionLp ℂ j, lhsVec⟫_ℂ =
        (Complex.exp (-(Complex.I * (τ : ℂ) * ((2 * j + 1 : ℝ) : ℂ))) -
          Complex.exp (-(Complex.I * (τ : ℂ) * (Λ : ℂ)))) *
            ⟪hermiteFunctionLp ℂ j, y₀⟫_ℂ := by
    simp only [lhsVec, inner_sub_right, inner_smul_right,
      inner_hermiteFunctionLp_harmonicOscillatorGroup, sub_mul]
  have hrhs :
      ⟪hermiteFunctionLp ℂ j, rhsVec⟫_ℂ =
        (((2 * j + 1 : ℝ) - Λ : ℝ) : ℂ) * ⟪hermiteFunctionLp ℂ j, y₀⟫_ℂ := by
    simp only [rhsVec, inner_sub_right, inner_smul_right,
      inner_hermiteFunctionLp_harmonicOscillator1D]
    push_cast
    ring
  rw [hlhs, hrhs, norm_mul, mul_pow, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_exp_neg_I_mul_sub_exp_neg_I_mul_le τ (2 * j + 1 : ℝ) Λ) 2

/-- **Quarter-period reflection quasimode bound.** For any `y ∈ harmonicOscillator1D.domain` and
`Λ : ℝ`, spatial reflection acts on `y` as multiplication by `exp(i (π / 2) (1 - Λ))` up to an
error of `(π / 2) * ‖H y - Λ y‖`. -/
theorem norm_l2Reflect_sub_phase_smul_le (y : harmonicOscillator1D.domain) (Λ : ℝ) :
    ‖l2Reflect (y : Lp ℂ 2 (volume : Measure ℝ)) -
        Complex.exp (Complex.I * ((((Real.pi / 2 : ℝ) * (1 - Λ)) : ℝ) : ℂ)) •
          (y : Lp ℂ 2 (volume : Measure ℝ))‖ ≤
      (Real.pi / 2) *
        ‖harmonicOscillator1D y - (Λ : ℂ) • (y : Lp ℂ 2 (volume : Measure ℝ))‖ := by
  have hprop := norm_harmonicOscillatorGroup_sub_exp_smul_le y Λ (Real.pi / 2)
  rw [abs_of_pos (half_pos Real.pi_pos), harmonicOscillatorGroup_pi_div_two] at hprop
  set y₀ : Lp ℂ 2 (volume : Measure ℝ) := (y : Lp ℂ 2 (volume : Measure ℝ))
  set α : ℂ := Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)))
  have hα_norm : ‖α‖ = 1 := by
    rw [Complex.norm_exp, show (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).re = 0 by simp,
      Real.exp_zero]
  have hfactor :
      α • l2Reflect y₀ - Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (Λ : ℂ))) • y₀ =
        α • (l2Reflect y₀ -
          Complex.exp (Complex.I * ((((Real.pi / 2 : ℝ) * (1 - Λ)) : ℝ) : ℂ)) • y₀) := by
    rw [smul_sub, smul_smul]
    congr 2
    dsimp only [α]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfactor, norm_smul, hα_norm, one_mul] at hprop
  exact hprop

private lemma integral_norm_mul_norm_le_mul_norm (p q : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, ‖(p : ℝ → ℂ) x‖ * ‖(q : ℝ → ℂ) x‖ ≤ ‖p‖ * ‖q‖ := by
  let pR : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp p).norm.toLp fun x ↦ ‖(p : ℝ → ℂ) x‖
  let qR : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp q).norm.toLp fun x ↦ ‖(q : ℝ → ℂ) x‖
  have hinner : ∫ x : ℝ, ‖(p : ℝ → ℂ) x‖ * ‖(q : ℝ → ℂ) x‖ = ⟪pR, qR⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp p).norm.coeFn_toLp, (Lp.memLp q).norm.coeFn_toLp] with x hp hq
    rw [hp, hq, RCLike.inner_apply, mul_comm]
    simp
  have hp_norm : ‖pR‖ = ‖p‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    exact (eLpNorm_congr_ae (Lp.memLp p).norm.coeFn_toLp).trans
      (eLpNorm_norm _ (Lp.aestronglyMeasurable p))
  have hq_norm : ‖qR‖ = ‖q‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    exact (eLpNorm_congr_ae (Lp.memLp q).norm.coeFn_toLp).trans
      (eLpNorm_norm _ (Lp.aestronglyMeasurable q))
  rw [hinner, ← hp_norm, ← hq_norm]
  exact real_inner_le_norm pR qR

/-- **Half-line $L^2$-energy equipartition for harmonic oscillator quasimodes.** For any
`y ∈ harmonicOscillator1D.domain` and `Λ : ℝ`, the imbalance between the positive and negative
half-line `L²` energies of `y` satisfies
`|∫_{x > 0} |y(x)|² - ∫_{x < 0} |y(x)|²| ≤ π * ‖y‖ * ‖H y - Λ y‖`. -/
theorem abs_setIntegral_Ioi_sub_Iio_norm_sq_le (y : harmonicOscillator1D.domain) (Λ : ℝ) :
    |(∫ x in Set.Ioi (0 : ℝ), ‖((y : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x‖ ^ 2) -
        (∫ x in Set.Iio (0 : ℝ), ‖((y : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x‖ ^ 2)| ≤
      Real.pi * ‖(y : Lp ℂ 2 (volume : Measure ℝ))‖ *
        ‖harmonicOscillator1D y - (Λ : ℂ) • (y : Lp ℂ 2 (volume : Measure ℝ))‖ := by
  set f : Lp ℂ 2 (volume : Measure ℝ) := (y : Lp ℂ 2 (volume : Measure ℝ))
  set ω : ℂ := Complex.exp (Complex.I * ((((Real.pi / 2 : ℝ) * (1 - Λ)) : ℝ) : ℂ))
  have hω : ‖ω‖ = 1 := by
    rw [Complex.norm_exp,
      show (Complex.I * ((((Real.pi / 2 : ℝ) * (1 - Λ)) : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero]
  set h : Lp ℂ 2 (volume : Measure ℝ) := ω • f
  set g : Lp ℂ 2 (volume : Measure ℝ) := l2Reflect f
  set u : Lp ℂ 2 (volume : Measure ℝ) := g - h
  have hIoi_eq :
      ∫ x in Set.Ioi (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2 =
        ∫ x in Set.Ioi (0 : ℝ), ‖(h : ℝ → ℂ) x‖ ^ 2 := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [Lp.coeFn_smul ω f] with x hx _
    rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul, hω, one_mul]
  have hIio_eq :
      ∫ x in Set.Iio (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2 =
        ∫ x in Set.Ioi (0 : ℝ), ‖(g : ℝ → ℂ) x‖ ^ 2 :=
    (setIntegral_Ioi_norm_sq_l2Reflect f).symm
  have hh_int : Integrable (fun x : ℝ ↦ ‖(h : ℝ → ℂ) x‖ ^ 2) volume :=
    (Lp.memLp h).norm.integrable_sq
  have hg_int : Integrable (fun x : ℝ ↦ ‖(g : ℝ → ℂ) x‖ ^ 2) volume :=
    (Lp.memLp g).norm.integrable_sq
  have huh_int : Integrable (fun x : ℝ ↦ ‖(u : ℝ → ℂ) x‖ * ‖(h : ℝ → ℂ) x‖) volume :=
    (Lp.memLp u).norm.integrable_mul (Lp.memLp h).norm
  have hug_int : Integrable (fun x : ℝ ↦ ‖(u : ℝ → ℂ) x‖ * ‖(g : ℝ → ℂ) x‖) volume :=
    (Lp.memLp u).norm.integrable_mul (Lp.memLp g).norm
  have hpoint :
      ∀ᵐ x ∂(volume : Measure ℝ),
        |‖(h : ℝ → ℂ) x‖ ^ 2 - ‖(g : ℝ → ℂ) x‖ ^ 2| ≤
          ‖(u : ℝ → ℂ) x‖ * ‖(h : ℝ → ℂ) x‖ + ‖(u : ℝ → ℂ) x‖ * ‖(g : ℝ → ℂ) x‖ := by
    filter_upwards [Lp.coeFn_sub g h] with x hux
    have hsq : ‖(h : ℝ → ℂ) x‖ ^ 2 - ‖(g : ℝ → ℂ) x‖ ^ 2 =
        (‖(h : ℝ → ℂ) x‖ - ‖(g : ℝ → ℂ) x‖) * (‖(h : ℝ → ℂ) x‖ + ‖(g : ℝ → ℂ) x‖) := by
      ring
    rw [hsq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), ← mul_add]
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hux, Pi.sub_apply, abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  calc
    |(∫ x in Set.Ioi (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2) -
        (∫ x in Set.Iio (0 : ℝ), ‖(f : ℝ → ℂ) x‖ ^ 2)|
        = |∫ x in Set.Ioi (0 : ℝ), (‖(h : ℝ → ℂ) x‖ ^ 2 - ‖(g : ℝ → ℂ) x‖ ^ 2)| := by
          rw [hIoi_eq, hIio_eq, ← integral_sub hh_int.integrableOn hg_int.integrableOn]
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), |‖(h : ℝ → ℂ) x‖ ^ 2 - ‖(g : ℝ → ℂ) x‖ ^ 2| :=
          abs_integral_le_integral_abs
    _ ≤ ∫ x in Set.Ioi (0 : ℝ),
          (‖(u : ℝ → ℂ) x‖ * ‖(h : ℝ → ℂ) x‖ + ‖(u : ℝ → ℂ) x‖ * ‖(g : ℝ → ℂ) x‖) := by
          refine integral_mono_ae (hh_int.sub hg_int).abs.integrableOn
            (huh_int.add hug_int).integrableOn ?_
          exact ae_restrict_of_ae hpoint
    _ ≤ ∫ x : ℝ, (‖(u : ℝ → ℂ) x‖ * ‖(h : ℝ → ℂ) x‖ + ‖(u : ℝ → ℂ) x‖ * ‖(g : ℝ → ℂ) x‖) :=
          setIntegral_le_integral (huh_int.add hug_int)
            (Eventually.of_forall fun _ ↦ by positivity)
    _ = (∫ x : ℝ, ‖(u : ℝ → ℂ) x‖ * ‖(h : ℝ → ℂ) x‖) +
          (∫ x : ℝ, ‖(u : ℝ → ℂ) x‖ * ‖(g : ℝ → ℂ) x‖) :=
          integral_add huh_int hug_int
    _ ≤ ‖u‖ * ‖h‖ + ‖u‖ * ‖g‖ :=
          add_le_add (integral_norm_mul_norm_le_mul_norm u h)
            (integral_norm_mul_norm_le_mul_norm u g)
    _ = 2 * ‖f‖ * ‖u‖ := by
          have hh_norm : ‖h‖ = ‖f‖ := by simp [h, norm_smul, hω]
          have hg_norm : ‖g‖ = ‖f‖ := l2Reflect.norm_map f
          rw [hh_norm, hg_norm]
          ring
    _ ≤ 2 * ‖f‖ *
          ((Real.pi / 2) *
            ‖harmonicOscillator1D y - (Λ : ℂ) • (y : Lp ℂ 2 (volume : Measure ℝ))‖) :=
          mul_le_mul_of_nonneg_left (norm_l2Reflect_sub_phase_smul_le y Λ)
            (by positivity)
    _ = Real.pi * ‖f‖ *
          ‖harmonicOscillator1D y - (Λ : ℂ) • (y : Lp ℂ 2 (volume : Measure ℝ))‖ := by
          ring

end UnitaryGroupAndEquipartition

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

private lemma hermiteFunctionLp_ne_zero (n : ℕ) : hermiteFunctionLp ℂ n ≠ 0 := by
  intro h
  have h1 := congrArg norm h
  rw [norm_hermiteFunctionLp, norm_zero] at h1
  norm_num at h1

/-- Positive `[Nontrivial]` witness: the ground-state Hermite function `ψ₀` is a nonzero even
eigenfunction of `harmonicOscillator1D` with eigenvalue `1` (`l2Reflect ψ₀ = ψ₀`). -/
theorem exists_even_eigenfunction_harmonicOscillator1D :
    Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) ∧
      ∃ ψ : harmonicOscillator1D.domain,
        (ψ : Lp ℂ 2 (volume : Measure ℝ)) ≠ 0 ∧
        harmonicOscillator1D ψ = (1 : ℂ) • (ψ : Lp ℂ 2 (volume : Measure ℝ)) ∧
        l2Reflect (ψ : Lp ℂ 2 (volume : Measure ℝ)) = (ψ : Lp ℂ 2 (volume : Measure ℝ)) := by
  refine ⟨⟨hermiteFunctionLp ℂ 0, 0, hermiteFunctionLp_ne_zero 0⟩,
    ⟨hermiteFunctionLp ℂ 0, hermiteFunctionLp_mem_harmonicOscillator1D_domain 0⟩,
    hermiteFunctionLp_ne_zero 0, ?_, ?_⟩
  · simp
  · simp

/-- Negative `[Nontrivial]` witness: the first excited Hermite function `ψ₁` is a nonzero odd
eigenfunction of `harmonicOscillator1D` with eigenvalue `3` (`l2Reflect ψ₁ = -ψ₁ ≠ ψ₁`). -/
theorem exists_odd_eigenfunction_harmonicOscillator1D :
    Nontrivial (Lp ℂ 2 (volume : Measure ℝ)) ∧
      ∃ ψ : harmonicOscillator1D.domain,
        (ψ : Lp ℂ 2 (volume : Measure ℝ)) ≠ 0 ∧
        harmonicOscillator1D ψ = (3 : ℂ) • (ψ : Lp ℂ 2 (volume : Measure ℝ)) ∧
        l2Reflect (ψ : Lp ℂ 2 (volume : Measure ℝ)) = -(ψ : Lp ℂ 2 (volume : Measure ℝ)) ∧
        l2Reflect (ψ : Lp ℂ 2 (volume : Measure ℝ)) ≠ (ψ : Lp ℂ 2 (volume : Measure ℝ)) := by
  have hodd : l2Reflect (hermiteFunctionLp ℂ 1) = -(hermiteFunctionLp ℂ 1) := by
    simp
  have hne : l2Reflect (hermiteFunctionLp ℂ 1) ≠ hermiteFunctionLp ℂ 1 := by
    rw [hodd]
    intro heq
    have h2 : (2 : ℂ) • hermiteFunctionLp ℂ 1 = 0 := by
      have hadd : hermiteFunctionLp ℂ 1 + hermiteFunctionLp ℂ 1 = 0 := by
        calc
          hermiteFunctionLp ℂ 1 + hermiteFunctionLp ℂ 1
              = -(hermiteFunctionLp ℂ 1) + hermiteFunctionLp ℂ 1 := by rw [heq]
          _ = 0 := neg_add_cancel _
      simpa [two_smul] using hadd
    exact hermiteFunctionLp_ne_zero 1 ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  refine ⟨⟨hermiteFunctionLp ℂ 1, 0, hermiteFunctionLp_ne_zero 1⟩,
    ⟨hermiteFunctionLp ℂ 1, hermiteFunctionLp_mem_harmonicOscillator1D_domain 1⟩,
    hermiteFunctionLp_ne_zero 1, ?_, hodd, hne⟩
  rw [harmonicOscillator1D_hermiteFunctionLp]
  norm_num

end Witnesses

end TauCeti

end
