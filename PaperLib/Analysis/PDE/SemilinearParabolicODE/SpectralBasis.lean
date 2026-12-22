module

public import PaperLib.Analysis.PDE.SemilinearParabolicODE.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.PorousMedium.SineBasis1D
import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Dirichlet Sine Hilbert Basis and 1D Elliptic Regularity on `H₀¹(0, l)`

Dirichlet sine orthonormal Hilbert basis of `SemilinearParabolicODE.DirichletH10Space l` ($l > 0$),
modal integration-by-parts identities, and one-dimensional elliptic $H^2$-regularity from modal
Laplacian relations. All declarations in this file are proved under standard Lean axioms.

## Main declarations

* `PaperLib.SemilinearParabolicODE.dirichletFreq`,
  `PaperLib.SemilinearParabolicODE.dirichletEigVal`:
  Dirichlet frequencies $\omega_k = (k + 1)\pi / l$ and eigenvalues $\lambda_k = \omega_k^2$.
* `PaperLib.SemilinearParabolicODE.dirichletSinMode`,
  `PaperLib.SemilinearParabolicODE.exists_wkp_dirichletSinMode`:
  $H_0^1(0, l)$-unit Dirichlet sine modes
  $e_k(z) = (\sqrt{2 / l} / \omega_k) \sin(\omega_k z) \in H^2(0, l) \cap H_0^1(0, l)$
  satisfying $e_k'' = -\lambda_k e_k$.
* `PaperLib.SemilinearParabolicODE.orthonormal_dirichletSinMode`,
  `PaperLib.SemilinearParabolicODE.dirichletH10Basis`,
  `PaperLib.SemilinearParabolicODE.eq_of_inner_dirichletSinMode_eq`:
  orthonormality and Hilbert-basis completeness of $\{e_k\}_{k \in \mathbb{N}}$ in
  `DirichletH10Space l`.
* `PaperLib.SemilinearParabolicODE.inner_dirichletSinMode_eq_eigVal_mul_integral`,
  `PaperLib.SemilinearParabolicODE.integral_iteratedGradient_mul_dirichletSinMode_eq`:
  modal integration-by-parts identities in $H_0^1(0, l)$ and $H^2(0, l) \cap H_0^1(0, l)$.
* `PaperLib.SemilinearParabolicODE.exists_wkp_of_modal_laplacian`:
  one-dimensional elliptic regularity upgrading modal relations
  $\langle v, e_k \rangle = -a^2 \lambda_k \langle x, e_k \rangle$ to
  $x \in H^2(0, l) \cap H_0^1(0, l)$ with $a^2 x'' = v$ in $L^2(0, l)$.

## References

* Sergey Dashkovskiy, Vitalii Slynko, *Dwell-time stability conditions for infinite dimensional
  impulsive systems*, arXiv:2106.11224 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open SemilinearParabolicODE

namespace PaperLib.SemilinearParabolicODE

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Real Topology

local instance instIsFiniteMeasureIooSpectralBasis (l : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo 0 l, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-! ### 1. Dirichlet Frequencies and Eigenvalues -/

/-- The `k`-th Dirichlet frequency `((k : ℝ) + 1) * π / l` on `(0, l)`. -/
def dirichletFreq (l : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * Real.pi / l

/-- Definitional unfolding of `dirichletFreq`. -/
theorem dirichletFreq_def (l : ℝ) (k : ℕ) :
    dirichletFreq l k = ((k : ℝ) + 1) * Real.pi / l := by
  rfl

/-- Positivity of `dirichletFreq l k` for `0 < l`. -/
theorem dirichletFreq_pos {l : ℝ} (hl : 0 < l) (k : ℕ) : 0 < dirichletFreq l k := by
  rw [dirichletFreq_def]
  positivity

/-- The `k`-th Dirichlet Laplacian eigenvalue `(dirichletFreq l k) ^ 2` on `(0, l)`. -/
def dirichletEigVal (l : ℝ) (k : ℕ) : ℝ :=
  dirichletFreq l k ^ 2

/-- Definitional unfolding of `dirichletEigVal`. -/
theorem dirichletEigVal_def (l : ℝ) (k : ℕ) :
    dirichletEigVal l k = dirichletFreq l k ^ 2 := by
  rfl

/-- Positivity of `dirichletEigVal l k` for `0 < l`. -/
theorem dirichletEigVal_pos {l : ℝ} (hl : 0 < l) (k : ℕ) : 0 < dirichletEigVal l k := by
  rw [dirichletEigVal_def]
  exact sq_pos_of_pos (dirichletFreq_pos hl k)

/-- Monotonicity of Dirichlet Laplacian eigenvalues `k ↦ dirichletEigVal l k` for `0 < l`. -/
theorem dirichletEigVal_mono {l : ℝ} (hl : 0 < l) : Monotone (dirichletEigVal l) := by
  intro j k hjk
  rw [dirichletEigVal_def, dirichletEigVal_def]
  refine pow_le_pow_left₀ (dirichletFreq_pos hl j).le ?_ 2
  rw [dirichletFreq_def, dirichletFreq_def]
  gcongr

/-! ### 2. `H₀¹(0, l)`-Normalized Dirichlet Sine Modes -/

private def dirichletSinFun (l : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  (Real.sqrt (2 / l) / dirichletFreq l k) * Real.sin (dirichletFreq l k * z)

private lemma sineFreq_half_eq_dirichletFreq (l : ℝ) (k : ℕ) :
    PorousMedium.sineFreq (l / 2) k = dirichletFreq l k := by
  rw [PorousMedium.sineFreq_def, dirichletFreq_def]
  ring_nf

private lemma sqrt_two_div_eq_inv_sqrt_half (l : ℝ) :
    Real.sqrt (2 / l) = 1 / Real.sqrt (l / 2) := by
  rw [one_div, ← Real.sqrt_inv, inv_div]

private lemma dirichletSinFun_eq_sineBasis (l : ℝ) (k : ℕ) (z : ℝ) :
    dirichletSinFun l k z =
      (dirichletFreq l k)⁻¹ * PorousMedium.sineBasis (l / 2) k (z - l / 2) := by
  rw [dirichletSinFun, PorousMedium.sineBasis_def, sineFreq_half_eq_dirichletFreq,
    ← sqrt_two_div_eq_inv_sqrt_half l, sub_add_cancel]
  ring

private lemma contDiff_dirichletSinFun (l : ℝ) (k : ℕ) :
    ContDiff ℝ 2 (dirichletSinFun l k) :=
  contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_dirichletSinFun {l : ℝ} (hl : 0 < l) (k : ℕ) (z : ℝ) :
    HasDerivAt (dirichletSinFun l k)
      (Real.sqrt (2 / l) * Real.cos (dirichletFreq l k * z)) z := by
  have harg : HasDerivAt (fun r : ℝ ↦ dirichletFreq l k * r) (dirichletFreq l k) z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id' z).const_mul (dirichletFreq l k)
  have hsin := ((Real.hasDerivAt_sin (dirichletFreq l k * z)).comp z harg).const_mul
    (Real.sqrt (2 / l) / dirichletFreq l k)
  have hfun : (fun r ↦ (Real.sqrt (2 / l) / dirichletFreq l k) *
      (Real.sin ∘ fun s ↦ dirichletFreq l k * s) r) = dirichletSinFun l k := rfl
  rw [hfun] at hsin
  refine hsin.congr_deriv ?_
  have hω : dirichletFreq l k ≠ 0 := (dirichletFreq_pos hl k).ne'
  field_simp [hω]

private lemma deriv_dirichletSinFun {l : ℝ} (hl : 0 < l) (k : ℕ) :
    deriv (dirichletSinFun l k) =
      fun z ↦ Real.sqrt (2 / l) * Real.cos (dirichletFreq l k * z) :=
  funext fun z ↦ (hasDerivAt_dirichletSinFun hl k z).deriv

private lemma iteratedDeriv_two_dirichletSinFun {l : ℝ} (hl : 0 < l) (k : ℕ) :
    iteratedDeriv 2 (dirichletSinFun l k) =
      fun z ↦ (-dirichletEigVal l k) * dirichletSinFun l k z := by
  ext z
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_dirichletSinFun hl k]
  have harg : HasDerivAt (fun r : ℝ ↦ dirichletFreq l k * r) (dirichletFreq l k) z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id' z).const_mul (dirichletFreq l k)
  have hcos := ((Real.hasDerivAt_cos (dirichletFreq l k * z)).comp z harg).const_mul
    (Real.sqrt (2 / l))
  have hfun : (fun r ↦ Real.sqrt (2 / l) *
      (Real.cos ∘ fun s ↦ dirichletFreq l k * s) r) =
      fun r ↦ Real.sqrt (2 / l) * Real.cos (dirichletFreq l k * r) := rfl
  rw [hfun] at hcos
  rw [hcos.deriv]
  simp only [dirichletSinFun, dirichletEigVal_def]
  have hω : dirichletFreq l k ≠ 0 := (dirichletFreq_pos hl k).ne'
  field_simp [hω]

private lemma exists_dirichletSinMode {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ∃ x : DirichletH10Space l,
      (W1p.value (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 l)] dirichletSinFun l k ∧
      (W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 l)] deriv (dirichletSinFun l k) ∧
      ∀ z : Icc 0 l, dirichletH10RepL hl x z = dirichletSinFun l k z.val := by
  refine ofContDiffOnDirichletH10 hl
    ((contDiff_dirichletSinFun l k).of_le one_le_two).contDiffOn ?_ ?_
  · simp [dirichletSinFun]
  · simp only [dirichletSinFun, dirichletFreq_def]
    have harg : ((k : ℝ) + 1) * Real.pi / l * l = ((k + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast
      field_simp [hl.ne']
    rw [harg, Real.sin_nat_mul_pi, mul_zero]

/-- The `k`-th `H₀¹(0, l)`-unit Dirichlet sine mode
`e_k(z) = (√(2 / l) / ω_k) * sin (ω_k z)` in `DirichletH10Space l` (`0 < l`). -/
def dirichletSinMode {l : ℝ} (hl : 0 < l) (k : ℕ) : DirichletH10Space l :=
  (exists_dirichletSinMode hl k).choose

/-- Continuous representative of `dirichletSinMode hl k` on `[0, l]`. -/
theorem dirichletH10RepL_dirichletSinMode {l : ℝ} (hl : 0 < l) (k : ℕ) (z : Icc 0 l) :
    dirichletH10RepL hl (dirichletSinMode hl k) z =
      (Real.sqrt (2 / l) / dirichletFreq l k) * Real.sin (dirichletFreq l k * z.val) := by
  exact (exists_dirichletSinMode hl k).choose_spec.2.2 z

/-- Almost-everywhere `L²(0, l)` formula for `dirichletSinMode hl k`. -/
theorem dirichletH10ToL2L_dirichletSinMode_ae {l : ℝ} (hl : 0 < l) (k : ℕ) :
    (dirichletH10ToL2L l (dirichletSinMode hl k) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
      fun z ↦ (Real.sqrt (2 / l) / dirichletFreq l k) * Real.sin (dirichletFreq l k * z) := by
  rw [dirichletH10ToL2L_apply, dirichletSinMode]
  exact (exists_dirichletSinMode hl k).choose_spec.1

/-- Almost-everywhere weak-gradient formula for `dirichletSinMode hl k`. -/
theorem gradient_dirichletSinMode_ae {l : ℝ} (hl : 0 < l) (k : ℕ) :
    (W1p.gradient ((dirichletSinMode hl k).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 l)]
        fun z ↦ Real.sqrt (2 / l) * Real.cos (dirichletFreq l k * z) := by
  rw [dirichletSinMode]
  simpa only [deriv_dirichletSinFun hl k] using (exists_dirichletSinMode hl k).choose_spec.2.1

/-- Each Dirichlet sine mode lies in `W^{2,2}(0, l) ∩ H₀¹(0, l)` and satisfies the eigenvalue
equation `e_k'' = -dirichletEigVal l k • e_k` in `L²(0, l)`. -/
theorem exists_wkp_dirichletSinMode {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ∃ w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2,
      ((dirichletSinMode hl k).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) =
        Wkp.lowerOrder 1 w ∧
      W1p.gradient (Wkp.derivW1pL 0 l 2 w) =
        (-dirichletEigVal l k) • dirichletH10ToL2L l (dirichletSinMode hl k) := by
  have hcd := contDiff_dirichletSinFun l k
  have h0_lp : MemLp (dirichletSinFun l k) 2 (volume.restrict (Ioo 0 l)) :=
    hcd.continuous.continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have h1_lp : MemLp (deriv (dirichletSinFun l k)) 2 (volume.restrict (Ioo 0 l)) := by
    rw [deriv_dirichletSinFun hl k]
    exact (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
      |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have h2_lp : MemLp (iteratedDeriv 2 (dirichletSinFun l k)) 2 (volume.restrict (Ioo 0 l)) := by
    rw [iteratedDeriv_two_dirichletSinFun hl k]
    exact (continuous_const.mul hcd.continuous).continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  obtain ⟨w, hw_val, hw_grad, hw_dgrad⟩ :=
    Wkp.exists_two_of_contDiffOn (a := 0) (b := l) (p := 2) hcd.contDiffOn h0_lp h1_lp h2_lp
  refine ⟨w, ?_, ?_⟩
  · apply W1p.ext
    · apply Lp.ext
      have h1 : (W1p.value ((dirichletSinMode hl k).toW1p0 :
          W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
          dirichletSinFun l k :=
        (exists_dirichletSinMode hl k).choose_spec.1
      have h2 : (W1p.value (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
          dirichletSinFun l k := by
        simpa only [Wkp.value_lowerOrder_one w] using hw_val
      exact h1.trans h2.symm
    · apply Lp.ext
      exact (exists_dirichletSinMode hl k).choose_spec.2.1.trans hw_grad.symm
  · apply Lp.ext
    have h1 : (W1p.gradient (Wkp.derivW1pL 0 l 2 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
        fun z ↦ (-dirichletEigVal l k) * dirichletSinFun l k z := by
      refine (Wkp.gradient_derivW1pL_ae w).trans ?_
      filter_upwards [hw_dgrad] with z hz
      rw [hz, iteratedDeriv_two_dirichletSinFun hl k]
    have h2 : (((-dirichletEigVal l k) • dirichletH10ToL2L l (dirichletSinMode hl k) :
        Lp ℝ 2 (volume.restrict (Ioo 0 l))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
        fun z ↦ (-dirichletEigVal l k) * dirichletSinFun l k z := by
      filter_upwards [Lp.coeFn_smul (-dirichletEigVal l k)
          (dirichletH10ToL2L l (dirichletSinMode hl k)),
        dirichletH10ToL2L_dirichletSinMode_ae hl k] with z hsm hval
      rw [hsm, Pi.smul_apply, smul_eq_mul, hval]
      rfl
    exact h1.trans h2.symm

/-! ### 3. Modal Integration-by-Parts Identities -/

/-- Modal integration-by-parts identity in `H₀¹(0, l)`:
`⟪u, e_k⟫_ℝ = dirichletEigVal l k * ∫ z in 0..l, e_k(z) * u(z)`. -/
theorem inner_dirichletSinMode_eq_eigVal_mul_integral {l : ℝ} (hl : 0 < l)
    (u : DirichletH10Space l) (k : ℕ) :
    ⟪u, dirichletSinMode hl k⟫_ℝ =
      dirichletEigVal l k *
        ∫ z in (0 : ℝ)..l,
          dirichletH10ToL2L l (dirichletSinMode hl k) z * dirichletH10ToL2L l u z := by
  obtain ⟨w, hlo, hdgrad⟩ := exists_wkp_dirichletSinMode hl k
  rw [real_inner_comm, wkp_dirichlet_ibp_dirichletH10Space hl hlo u]
  have hint : ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l u z =
      (-dirichletEigVal l k) *
        ∫ z in (0 : ℝ)..l,
          dirichletH10ToL2L l (dirichletSinMode hl k) z * dirichletH10ToL2L l u z := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hl.le,
      intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [(Wkp.gradient_derivW1pL_ae w).symm,
      Lp.coeFn_smul (-dirichletEigVal l k) (dirichletH10ToL2L l (dirichletSinMode hl k))]
      with z hzg hsm
    rw [hzg, hdgrad, hsm, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hint, neg_mul, neg_neg]

/-- Modal integration-by-parts identity for `H²(0, l) ∩ H₀¹(0, l)`:
`∫ z in 0..l, w''(z) * e_k(z) = -⟪u, e_k⟫_ℝ`. -/
theorem integral_iteratedGradient_mul_dirichletSinMode_eq {l : ℝ} (hl : 0 < l)
    {u : DirichletH10Space l} {w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2}
    (huw : (u.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w) (k : ℕ) :
    ∫ z in (0 : ℝ)..l,
        (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l (dirichletSinMode hl k) z =
      -⟪u, dirichletSinMode hl k⟫_ℝ := by
  have hibp := wkp_dirichlet_ibp_dirichletH10Space hl huw (dirichletSinMode hl k)
  linarith

/-! ### 4. Orthonormality and Hilbert Basis of `DirichletH10Space l` -/

/-- Orthonormality of the Dirichlet sine modes `{dirichletSinMode hl k}` in
`DirichletH10Space l` (`0 < l`). -/
theorem orthonormal_dirichletSinMode {l : ℝ} (hl : 0 < l) :
    Orthonormal ℝ (dirichletSinMode hl) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [inner_dirichletH10Space_eq, L2.inner_def]
  have hint : ∫ z in Ioo 0 l,
        ⟪W1p.gradient ((dirichletSinMode hl j).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z,
          W1p.gradient ((dirichletSinMode hl k).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z⟫_ℝ =
      ∫ z in (0 : ℝ)..l,
        (Real.sqrt (2 / l) * Real.cos (dirichletFreq l j * z)) *
          (Real.sqrt (2 / l) * Real.cos (dirichletFreq l k * z)) := by
    rw [intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [gradient_dirichletSinMode_ae hl j, gradient_dirichletSinMode_ae hl k]
      with z hgj hgk
    rw [hgj, hgk, RCLike.inner_apply, conj_trivial, mul_comm]
  simp only [Opens.coe_mk]
  rw [hint]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun z ↦ (Real.sqrt (2 / l) * Real.cos (dirichletFreq l j * z)) *
      (Real.sqrt (2 / l) * Real.cos (dirichletFreq l k * z)))
    (a := -(l / 2)) (b := l / 2) (l / 2)
  rw [neg_add_cancel, add_halves] at hshift
  rw [← hshift]
  have hpt : ∀ x : ℝ,
      (Real.sqrt (2 / l) * Real.cos (dirichletFreq l j * (x + l / 2))) *
        (Real.sqrt (2 / l) * Real.cos (dirichletFreq l k * (x + l / 2))) =
      ((dirichletFreq l j)⁻¹ * (dirichletFreq l k)⁻¹) *
        (deriv (PorousMedium.sineBasis (l / 2) j) x *
          deriv (PorousMedium.sineBasis (l / 2) k) x) := fun x ↦ by
    rw [PorousMedium.deriv_sineBasis, PorousMedium.deriv_sineBasis,
      sineFreq_half_eq_dirichletFreq, sineFreq_half_eq_dirichletFreq,
      sqrt_two_div_eq_inv_sqrt_half l]
    have hωj : dirichletFreq l j ≠ 0 := (dirichletFreq_pos hl j).ne'
    have hωk : dirichletFreq l k ≠ 0 := (dirichletFreq_pos hl k).ne'
    field_simp [hωj, hωk]
  simp_rw [hpt, intervalIntegral.integral_const_mul,
    PorousMedium.integral_deriv_sineBasis_mul_deriv_sineBasis (half_pos hl) j k,
    sineFreq_half_eq_dirichletFreq]
  split_ifs with hjk
  · subst hjk
    have hω : dirichletFreq l j ≠ 0 := (dirichletFreq_pos hl j).ne'
    field_simp [hω]
  · simp

private lemma orthogonal_span_dirichletSinMode_eq_bot {l : ℝ} (hl : 0 < l) :
    (Submodule.span ℝ (Set.range (dirichletSinMode hl)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hinner0 : ∀ k : ℕ, ⟪u, dirichletSinMode hl k⟫_ℝ = 0 := fun k ↦ by
    rw [real_inner_comm]
    exact hu _ (Submodule.subset_span (Set.mem_range_self k))
  let g : ℝ → ℝ := fun x ↦ dirichletH10ToL2L l u (x + l / 2)
  have hg_zero : ∀ k : ℕ,
      ∫ x in (-(l / 2))..(l / 2), g x * PorousMedium.sineBasis (l / 2) k x = 0 :=
    fun k ↦ by
      have h0 := hinner0 k
      rw [inner_dirichletSinMode_eq_eigVal_mul_integral hl u k] at h0
      have hint0 : ∫ z in (0 : ℝ)..l,
          dirichletH10ToL2L l (dirichletSinMode hl k) z * dirichletH10ToL2L l u z = 0 :=
        (mul_eq_zero.mp h0).resolve_left (dirichletEigVal_pos hl k).ne'
      have hae : ∫ z in (0 : ℝ)..l,
            dirichletH10ToL2L l (dirichletSinMode hl k) z * dirichletH10ToL2L l u z =
          (dirichletFreq l k)⁻¹ *
            ∫ z in (0 : ℝ)..l,
              dirichletH10ToL2L l u z * PorousMedium.sineBasis (l / 2) k (z - l / 2) := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hl.le,
          intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [dirichletH10ToL2L_dirichletSinMode_ae hl k] with z hz
        rw [hz]
        have hsb := dirichletSinFun_eq_sineBasis l k z
        dsimp only [dirichletSinFun] at hsb
        rw [hsb]
        ring
      rw [hae] at hint0
      have hint1 : ∫ z in (0 : ℝ)..l,
          dirichletH10ToL2L l u z * PorousMedium.sineBasis (l / 2) k (z - l / 2) = 0 :=
        (mul_eq_zero.mp hint0).resolve_left (inv_ne_zero (dirichletFreq_pos hl k).ne')
      have hshift := intervalIntegral.integral_comp_add_right
        (fun z ↦ dirichletH10ToL2L l u z * PorousMedium.sineBasis (l / 2) k (z - l / 2))
        (a := -(l / 2)) (b := l / 2) (l / 2)
      simp only [neg_add_cancel, add_halves, add_sub_cancel_right] at hshift
      exact hshift.trans hint1
  have hg_memLp : MemLp g 2 (volume.restrict (Ioc (-(l / 2)) (l / 2))) := by
    have hpre : (fun x : ℝ ↦ x + l / 2) ⁻¹' Ioc (0 : ℝ) l = Ioc (-(l / 2)) (l / 2) := by
      ext x
      simp only [mem_preimage, mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp : MeasurePreserving (fun x : ℝ ↦ x + l / 2)
        (volume.restrict (Ioc (-(l / 2)) (l / 2))) (volume.restrict (Ioc 0 l)) := by
      have h := (measurePreserving_add_right (volume : Measure ℝ) (l / 2)).restrict_preimage
        (measurableSet_Ioc (a := (0 : ℝ)) (b := l))
      rwa [hpre] at h
    have hu_ioc : MemLp (dirichletH10ToL2L l u : ℝ → ℝ) 2 (volume.restrict (Ioc 0 l)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact Lp.memLp (dirichletH10ToL2L l u)
    exact hu_ioc.comp_measurePreserving hmp
  have hparseval := PorousMedium.hasSum_sq_integral_mul_sineBasis (half_pos hl) hg_memLp
  have hsum0 : HasSum (fun k : ℕ ↦ (∫ x in (-(l / 2))..(l / 2),
      g x * PorousMedium.sineBasis (l / 2) k x) ^ 2) 0 := by
    simpa only [hg_zero, zero_pow two_ne_zero] using hasSum_zero (α := ℝ) (β := ℕ)
  have hg_sq0 : ∫ x in (-(l / 2))..(l / 2), g x ^ 2 = 0 := hparseval.unique hsum0
  have hu_sq0 : ∫ z in (0 : ℝ)..l, dirichletH10ToL2L l u z ^ 2 = 0 := by
    have hshift := intervalIntegral.integral_comp_add_right
      (fun z ↦ dirichletH10ToL2L l u z ^ 2) (a := -(l / 2)) (b := l / 2) (l / 2)
    rw [neg_add_cancel, add_halves] at hshift
    exact hshift.symm.trans hg_sq0
  have hnorm_val0 : ‖W1p.value (u.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2)‖ ^ 2 = 0 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    change ∫ z in Ioo 0 l, W1p.value (u.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z ^ 2 = 0
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl.le]
    simpa only [dirichletH10ToL2L_apply] using hu_sq0
  have hval0 : W1p.value (u.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_val0)
  ext1
  apply Subtype.ext
  change (u.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = 0
  exact W1p.ext_value (hval0.trans (map_zero _).symm)

/-- The Dirichlet sine orthonormal Hilbert basis of `DirichletH10Space l` (`0 < l`). -/
def dirichletH10Basis {l : ℝ} (hl : 0 < l) : HilbertBasis ℕ ℝ (DirichletH10Space l) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_dirichletSinMode hl)
    (orthogonal_span_dirichletSinMode_eq_bot hl)

@[simp]
theorem dirichletH10Basis_apply {l : ℝ} (hl : 0 < l) (k : ℕ) :
    dirichletH10Basis hl k = dirichletSinMode hl k := by
  rw [dirichletH10Basis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Uniqueness from Dirichlet sine inner products in `DirichletH10Space l`. -/
theorem eq_of_inner_dirichletSinMode_eq {l : ℝ} (hl : 0 < l) {u v : DirichletH10Space l}
    (h : ∀ k : ℕ, ⟪u, dirichletSinMode hl k⟫_ℝ = ⟪v, dirichletSinMode hl k⟫_ℝ) : u = v := by
  have hmem : u - v ∈ (Submodule.span ℝ (Set.range (dirichletSinMode hl)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx,
      hy, add_zero]) (fun r x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
    rintro _ ⟨k, rfl⟩
    rw [real_inner_comm, inner_sub_left, h k, sub_self]
  rw [orthogonal_span_dirichletSinMode_eq_bot hl, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-! ### 5. One-Dimensional Elliptic `H²`-Regularity from Modal Laplacian Relations -/

/-- **One-dimensional elliptic `H²`-regularity from modal Laplacian relations**.
If `l > 0`, `a ≠ 0`, and `x, v ∈ DirichletH10Space l` satisfy
`⟪v, e_k⟫_ℝ = -(a² λ_k) * ⟪x, e_k⟫_ℝ` for all `k : ℕ`, then `x` lies in `W^{2,2}(0, l) ∩ H₀¹(0, l)`
and satisfies `a² • x'' = v` in `L²(0, l)`. -/
theorem exists_wkp_of_modal_laplacian {l a : ℝ} (hl : 0 < l) (ha : a ≠ 0)
    (x v : DirichletH10Space l)
    (hmodal : ∀ k : ℕ, ⟪v, dirichletSinMode hl k⟫_ℝ =
      -(a ^ 2 * dirichletEigVal l k) * ⟪x, dirichletSinMode hl k⟫_ℝ) :
    ∃ w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2,
      ((x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w) ∧
      a ^ 2 • W1p.gradient (Wkp.derivW1pL 0 l 2 w) = dirichletH10ToL2L l v := by
  let fLp : Lp ℝ 2 (volume.restrict (Ioo 0 l)) := (a ^ 2)⁻¹ • dirichletH10ToL2L l v
  let f : ℝ → ℝ := fLp
  have hf_memLp : MemLp f 2 (volume.restrict (Ioo 0 l)) := Lp.memLp fLp
  have hf_intOn : IntegrableOn f (Ioo 0 l) volume := hf_memLp.integrable one_le_two
  have hf_ii : IntervalIntegrable f volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).mpr hf_intOn
  let F : ℝ → ℝ := fun z ↦ ∫ r in (0 : ℝ)..z, f r
  let c₀ : ℝ := -(1 / l) * ∫ z in (0 : ℝ)..l, F z
  let G : ℝ → ℝ := fun z ↦ F z + c₀
  let H : ℝ → ℝ := fun z ↦ ∫ r in (0 : ℝ)..z, G r
  have hF_cont : ContinuousOn F (Icc 0 l) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hf_ii
      (uIcc_of_le hl.le ▸ left_mem_Icc.mpr hl.le)
    rwa [uIcc_of_le hl.le] at h
  have hG_cont : ContinuousOn G (Icc 0 l) := hF_cont.add continuousOn_const
  have hG_intOn : IntegrableOn G (Ioo 0 l) volume :=
    hG_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hG_ii : IntervalIntegrable G volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).mpr hG_intOn
  have hH_cont : ContinuousOn H (Icc 0 l) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hG_ii
      (uIcc_of_le hl.le ▸ left_mem_Icc.mpr hl.le)
    rwa [uIcc_of_le hl.le] at h
  have hG_memLp : MemLp G 2 (volume.restrict (Ioo 0 l)) :=
    hG_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hH_memLp : MemLp H 2 (volume.restrict (Ioo 0 l)) :=
    hH_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hH0 : H 0 = 0 := intervalIntegral.integral_same
  have hHl : H l = 0 := by
    have hF_ii : IntervalIntegrable F volume 0 l :=
      hF_cont.intervalIntegrable_of_Icc hl.le
    dsimp only [H, G]
    rw [intervalIntegral.integral_add hF_ii intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [c₀]
    field_simp [hl.ne']
    ring
  have hd₁ : HasWeakLineDerivOn volume ⟨Ioo 0 l, isOpen_Ioo⟩ H G 1 :=
    hasWeakLineDerivOn_intervalIntegral_left hG_intOn
  have hd₂ : HasWeakLineDerivOn volume ⟨Ioo 0 l, isOpen_Ioo⟩ G f 1 := by
    have hsum := (hasWeakLineDerivOn_intervalIntegral_left hf_intOn).add
      (hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo 0 l, isOpen_Ioo⟩) (v := (1 : ℝ)) c₀)
    have hfn1 : (fun z ↦ ∫ r in (0 : ℝ)..z, f r) + (fun _ ↦ c₀) = G := rfl
    have hfn2 : f + (fun _ ↦ (0 : ℝ)) = f := by ext z; simp
    rwa [hfn1, hfn2] at hsum
  obtain ⟨w, hw_val, _, hw_dgrad⟩ :=
    Wkp.exists_two_of_hasWeakLineDerivOn hH_memLp hG_memLp hf_memLp hd₁ hd₂
  let u₁ : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 := Wkp.lowerOrder 1 w
  have hw_val_lo : (W1p.value u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] H := by
    simpa only [u₁, Wkp.value_lowerOrder_one w] using hw_val
  have htr : W1p.intervalTraceL hl u₁ = 0 := by
    rw [W1p.intervalTraceL_apply]
    ext
    · rw [W1p.intervalRepresentativeL_apply_eq_of_continuousOn hl u₁ hH_cont
        hw_val_lo (left_mem_Icc.mpr hl.le), hH0]
      rfl
    · rw [W1p.intervalRepresentativeL_apply_eq_of_continuousOn hl u₁ hH_cont
        hw_val_lo (right_mem_Icc.mpr hl.le), hHl]
      rfl
  have hw_mem : u₁ ∈ w1p0Submodule volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 :=
    (W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero ENNReal.ofNat_ne_top hl u₁).mpr htr
  let xH : DirichletH10Space l := ⟨⟨u₁, hw_mem⟩⟩
  have hxH_eq : xH = x := by
    refine eq_of_inner_dirichletSinMode_eq hl fun k ↦ ?_
    have hibp := wkp_dirichlet_ibp_dirichletH10Space hl
      (rfl : (xH.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w)
      (dirichletSinMode hl k)
    have hint : ∫ z in (0 : ℝ)..l,
          (Wkp.iteratedGradient 1 w z 1) * dirichletH10ToL2L l (dirichletSinMode hl k) z =
        (a ^ 2)⁻¹ *
          ∫ z in (0 : ℝ)..l,
            dirichletH10ToL2L l (dirichletSinMode hl k) z * dirichletH10ToL2L l v z := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hl.le,
        intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hw_dgrad, Lp.coeFn_smul (a ^ 2)⁻¹ (dirichletH10ToL2L l v)] with z hzd hsm
      rw [hzd]
      change fLp z * dirichletH10ToL2L l (dirichletSinMode hl k) z = _
      rw [hsm, Pi.smul_apply, smul_eq_mul]
      ring
    have hv_mod := inner_dirichletSinMode_eq_eigVal_mul_integral hl v k
    rw [hmodal k] at hv_mod
    have hlam : dirichletEigVal l k ≠ 0 := (dirichletEigVal_pos hl k).ne'
    have hint_v : ∫ z in (0 : ℝ)..l,
          dirichletH10ToL2L l (dirichletSinMode hl k) z * dirichletH10ToL2L l v z =
        -a ^ 2 * ⟪x, dirichletSinMode hl k⟫_ℝ := by
      have hmul : dirichletEigVal l k *
            ∫ z in (0 : ℝ)..l,
              dirichletH10ToL2L l (dirichletSinMode hl k) z * dirichletH10ToL2L l v z =
          dirichletEigVal l k * (-a ^ 2 * ⟪x, dirichletSinMode hl k⟫_ℝ) := by
        linarith
      exact mul_left_cancel₀ hlam hmul
    rw [hibp, hint, hint_v]
    have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    field_simp [ha2]
  refine ⟨w, ?_, ?_⟩
  · rw [← hxH_eq]
  · apply Lp.ext
    filter_upwards [Lp.coeFn_smul (a ^ 2) (W1p.gradient (Wkp.derivW1pL 0 l 2 w)),
      Wkp.gradient_derivW1pL_ae w, hw_dgrad,
      Lp.coeFn_smul (a ^ 2)⁻¹ (dirichletH10ToL2L l v)] with z hsm1 hgd hzd hsm2
    rw [hsm1, Pi.smul_apply, smul_eq_mul, hgd, hzd]
    change a ^ 2 * fLp z = dirichletH10ToL2L l v z
    rw [hsm2, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 ha), one_mul]

end PaperLib.SemilinearParabolicODE

end
