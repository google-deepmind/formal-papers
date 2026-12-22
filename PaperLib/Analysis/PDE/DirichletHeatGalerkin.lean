module

public import PaperLib.Analysis.PDE.DirichletInhomogeneousHeat
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Spectral Galerkin Existence and Smoothing for Inhomogeneous Dirichlet Heat Evolutions

Spectral eigenbasis Galerkin construction on bounded open domains $\Omega \subseteq E$ under
standard Lean axioms, establishing global existence of weak Dirichlet heat evolutions
`MeasureTheory.IsWeakDirichletHeatEvolution` for $u_0 \in L^2(\Omega)$ and
$f \in L^2((0, T); L^2(\Omega))$, instantaneous $C((0, T]; W_0^{1,2}(\Omega))$ regularization
of the canonical lift `MeasureTheory.dirichletHeatLift`, and smooth finite-mode Galerkin
approximation.

## Main declarations

* `MeasureTheory.exists_isWeakDirichletHeatEvolution`: global existence of a weak Dirichlet heat
  evolution on any bounded open set $\Omega$ from $u_0 \in L^2(\Omega)$ and
  $f \in L^2((0, T); L^2(\Omega))$.
* `MeasureTheory.valueL_dirichletHeatLift_eq_on_Ioc`: everywhere identification
  `valueL (dirichletHeatLift Ω u t) = u t` on `(0, T]`.
* `MeasureTheory.continuousOn_dirichletHeatLift_Ioc`: continuity of `dirichletHeatLift Ω u` on
  `(0, T]` in `W^{1,2}_0(Ω)`.
* `MeasureTheory.exists_smoothMode_approx_of_isWeakDirichletHeatEvolution`: smooth-in-time
  finite-eigenmode Galerkin approximation converging to `f` in `L²((0, T); L²(Ω))`, to `u`
  uniformly on `[0, T]` in `L²(Ω)`, and to `dirichletHeatLift Ω u` uniformly on `[t₀, T]` for
  every `t₀ ∈ (0, T]` as well as in `L²((0, T); W^{1,2}_0(Ω))`.

## References

* Can Zhang, *Quantitative unique continuation for the heat equation with Coulomb potentials*,
  arXiv:1707.07744 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Local helper lemmas and scalar modal Duhamel ODE -/

section ScalarModalDuhamel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isFiniteMeasure_restrict_Ioo_local (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegral_eq_Ioo {a b : ℝ} (hab : a ≤ b) (φ : ℝ → ℝ) :
    ∫ τ in a..b, φ τ = ∫ τ in Ioo a b, φ τ := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma continuousOn_Icc_memLp_Ioo {F : Type*} [NormedAddCommGroup F] (a b : ℝ)
    {g : ℝ → F} (hg : ContinuousOn g (Icc a b)) : MemLp g 2 (volume.restrict (Ioo a b)) :=
  hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma continuous_memLp_Ioo {F : Type*} [NormedAddCommGroup F] (a b : ℝ) {g : ℝ → F}
    (hg : Continuous g) : MemLp g 2 (volume.restrict (Ioo a b)) :=
  continuousOn_Icc_memLp_Ioo a b hg.continuousOn

private def w1p0GradientL (Ω : Opens E) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp E 2 (volume.restrict (Ω : Set E)) :=
  (TauCeti.W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).comp
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL

private lemma w1p0GradientL_apply (Ω : Opens E) (w : TauCeti.W1p0 volume Ω 2) :
    w1p0GradientL Ω w = TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) := by
  simp [w1p0GradientL]

private lemma sq_le_two_sum_sq {a b c : ℝ} (ha : 0 ≤ a) (hle : a ≤ b + c) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 :=
  (sq_le_sq' (by linarith) hle).trans (by nlinarith [sq_nonneg (b - c)])

private lemma sq_intervalIntegral_mul_le {a b : ℝ} (hab : a ≤ b) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    (∫ τ in a..b, φ τ * ψ τ) ^ 2 ≤ (∫ τ in a..b, φ τ ^ 2) * ∫ τ in a..b, ψ τ ^ 2 := by
  simp_rw [intervalIntegral_eq_Ioo hab]
  exact TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (continuousOn_Icc_memLp_Ioo a b hφ.continuousOn)
    (continuousOn_Icc_memLp_Ioo a b hψ.continuousOn)

private def modalDuhamel (κ y₀ : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-κ * t) * (y₀ + ∫ τ in (0 : ℝ)..t, Real.exp (κ * τ) * ψ τ)

@[simp]
private lemma modalDuhamel_zero_time (κ y₀ : ℝ) (ψ : ℝ → ℝ) : modalDuhamel κ y₀ ψ 0 = y₀ := by
  simp [modalDuhamel]

@[simp]
private lemma modalDuhamel_zero_data (κ t : ℝ) : modalDuhamel κ 0 0 t = 0 := by
  simp [modalDuhamel]

private lemma modalDuhamel_eq_add_exp_sub (κ y₀ : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    modalDuhamel κ y₀ ψ t =
      Real.exp (-κ * t) * y₀ + ∫ τ in (0 : ℝ)..t, Real.exp (-κ * (t - τ)) * ψ τ := by
  rw [modalDuhamel, mul_add, ← intervalIntegral.integral_const_mul]
  exact congrArg _ (intervalIntegral.integral_congr fun τ _ ↦ by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf)

private lemma modalDuhamel_sub (κ y₁ y₂ : ℝ) {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂) (t : ℝ) :
    modalDuhamel κ (y₁ - y₂) (ψ₁ - ψ₂) t = modalDuhamel κ y₁ ψ₁ t - modalDuhamel κ y₂ ψ₂ t := by
  have hexp : Continuous fun τ : ℝ ↦ Real.exp (κ * τ) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hfn : (fun τ ↦ Real.exp (κ * τ) * (ψ₁ - ψ₂) τ) =
      fun τ ↦ Real.exp (κ * τ) * ψ₁ τ - Real.exp (κ * τ) * ψ₂ τ := by
    ext τ; simp only [Pi.sub_apply, mul_sub]
  have hint₁ : IntervalIntegrable (fun τ ↦ Real.exp (κ * τ) * ψ₁ τ) volume 0 t :=
    (hexp.mul hψ₁).intervalIntegrable 0 t
  have hint₂ : IntervalIntegrable (fun τ ↦ Real.exp (κ * τ) * ψ₂ τ) volume 0 t :=
    (hexp.mul hψ₂).intervalIntegrable 0 t
  simp only [modalDuhamel, hfn]
  rw [intervalIntegral.integral_sub hint₁ hint₂]
  ring

private lemma hasDerivAt_modalDuhamel (κ y₀ : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (t : ℝ) :
    HasDerivAt (modalDuhamel κ y₀ ψ) (-κ * modalDuhamel κ y₀ ψ t + ψ t) t := by
  let g : ℝ → ℝ := fun τ ↦ Real.exp (κ * τ) * ψ τ
  have hg : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hψ
  have hexp := (((hasDerivAt_id t).const_mul (-κ)).congr_deriv (mul_one _)).exp.congr_deriv
    (mul_comm _ _)
  have hint := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add y₀
  refine (hexp.mul hint).congr_deriv ?_
  have hcancel : Real.exp (-κ * t) * g t = ψ t := by
    simp [g, ← mul_assoc, ← Real.exp_add]
  change (-κ * Real.exp (-κ * t)) * (y₀ + ∫ τ in (0 : ℝ)..t, g τ) + Real.exp (-κ * t) * g t = _
  rw [hcancel]; dsimp only [modalDuhamel, g]; ring

private lemma setIntegral_sq_mono_Ioo {a b T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {φ : ℝ → ℝ} (hφ : Continuous φ) : ∫ τ in a..b, φ τ ^ 2 ≤ ∫ τ in Ioo 0 T, φ τ ^ 2 := by
  rw [intervalIntegral_eq_Ioo hab]
  exact setIntegral_mono_set
    (((hφ.pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    (.of_forall fun _ ↦ sq_nonneg _) (EventuallySubset.of_subset (Ioo_subset_Ioo ha hbT))

private lemma modalDuhamel_sq_le {κ y₀ T : ℝ} (hκ : 0 ≤ κ) (hT : 0 < T) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    modalDuhamel κ y₀ ψ t ^ 2 ≤ 2 * y₀ ^ 2 + 2 * T * ∫ τ in Ioo 0 T, ψ τ ^ 2 := by
  rw [modalDuhamel_eq_add_exp_sub κ y₀ ψ t]
  set A := Real.exp (-κ * t) * y₀
  set B := ∫ τ in (0 : ℝ)..t, Real.exp (-κ * (t - τ)) * ψ τ
  have hA : A ^ 2 ≤ y₀ ^ 2 := by
    simpa only [A, mul_pow] using mul_le_of_le_one_left (sq_nonneg y₀)
      (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])))
  have hexp_c : Continuous fun τ ↦ Real.exp (-κ * (t - τ)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hm := intervalIntegral.integral_mono_on (μ := volume) ht.1
    ((hexp_c.pow 2).intervalIntegrable 0 t)
    ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).intervalIntegrable 0 t) fun τ hτ ↦
      pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [hτ.2]))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hm
  have hB : B ^ 2 ≤ T * ∫ τ in Ioo 0 T, ψ τ ^ 2 :=
    (sq_intervalIntegral_mul_le ht.1 hexp_c hψ).trans (mul_le_mul (hm.trans ht.2)
      (setIntegral_sq_mono_Ioo le_rfl ht.1 ht.2 hψ)
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _) hT.le)
  nlinarith [sq_nonneg (A - B)]

private lemma mul_integral_sq_modalDuhamel_le {κ y₀ T : ℝ} (hκ : 0 ≤ κ) (hT : 0 < T)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    κ * ∫ τ in Ioo 0 T, modalDuhamel κ y₀ ψ τ ^ 2 ≤
      (1 / 2 + T) * y₀ ^ 2 + (1 / 2 + T ^ 2) * ∫ τ in Ioo 0 T, ψ τ ^ 2 := by
  let y := modalDuhamel κ y₀ ψ
  have hy_deriv := hasDerivAt_modalDuhamel κ y₀ hψ
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun τ ↦ (hy_deriv τ).continuousAt
  have h1 : IntervalIntegrable (fun τ ↦ -κ * y τ ^ 2) volume 0 T :=
    (continuous_const.mul (hy_cont.pow 2)).intervalIntegrable 0 T
  have h2 : IntervalIntegrable (fun τ ↦ ψ τ * y τ) volume 0 T :=
    (hψ.mul hy_cont).intervalIntegrable 0 T
  have hderiv : ∀ τ ∈ uIcc 0 T,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (y s * y s)) (-κ * y τ ^ 2 + ψ τ * y τ) τ := fun τ _ ↦
    (((hy_deriv τ).fun_mul (hy_deriv τ)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral_eq_Ioo hT.le, neg_mul] at hftc
  change -(κ * ∫ τ in Ioo 0 T, modalDuhamel κ y₀ ψ τ ^ 2) + ∫ x in (0 : ℝ)..T, ψ x * y x =
    1 / 2 * (y T * y T) - 1 / 2 * (y 0 * y 0) at hftc
  have hy0 : y 0 = y₀ := modalDuhamel_zero_time κ y₀ ψ
  rw [hy0] at hftc
  let M : ℝ := y₀ ^ 2 + T * ∫ s in Ioo 0 T, ψ s ^ 2
  have h3 : IntervalIntegrable (fun τ ↦ (1 / 2 : ℝ) * ψ τ ^ 2) volume 0 T :=
    (continuous_const.mul (hψ.pow 2)).intervalIntegrable 0 T
  have hr := intervalIntegral.integral_mono_on hT.le h2
    (h3.add ((continuous_const : Continuous fun _ : ℝ ↦ M).intervalIntegrable 0 T))
    fun τ hτ ↦ by
      have hbd : y τ ^ 2 ≤ 2 * M := by
        change modalDuhamel κ y₀ ψ τ ^ 2 ≤ 2 * (y₀ ^ 2 + T * ∫ s in Ioo 0 T, ψ s ^ 2)
        linarith [modalDuhamel_sq_le hκ hT hψ (y₀ := y₀) hτ]
      change ψ τ * y τ ≤ (1 / 2 : ℝ) * ψ τ ^ 2 + M
      linarith [sq_nonneg (ψ τ - y τ), hbd]
  rw [intervalIntegral.integral_add h3
      ((continuous_const : Continuous fun _ : ℝ ↦ M).intervalIntegrable 0 T),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral_eq_Ioo hT.le (fun τ ↦ ψ τ ^ 2)] at hr
  have hyT : 0 ≤ (1 / 2 : ℝ) * (y T * y T) := mul_nonneg (by norm_num) (mul_self_nonneg _)
  have hTM : T * M = T * y₀ ^ 2 + T ^ 2 * ∫ s in Ioo 0 T, ψ s ^ 2 := by
    dsimp only [M]; ring
  linarith

private lemma mul_modalDuhamel_sq_le {κ y₀ t₀ T : ℝ} (hκ : 0 ≤ κ) (ht₀ : 0 < t₀)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {t : ℝ} (ht₀t : t₀ ≤ t) (htT : t ≤ T) :
    κ * modalDuhamel κ y₀ ψ t ^ 2 ≤ t₀⁻¹ * y₀ ^ 2 + ∫ τ in Ioo 0 T, ψ τ ^ 2 := by
  have ht0 : 0 ≤ t := ht₀.le.trans ht₀t
  rw [modalDuhamel_eq_add_exp_sub κ y₀ ψ t]
  set A := Real.exp (-κ * t) * y₀
  set B := ∫ τ in (0 : ℝ)..t, Real.exp (-κ * (t - τ)) * ψ τ
  have hA : κ * A ^ 2 ≤ 1 / (2 * t₀) * y₀ ^ 2 := by
    have hexp : 2 * κ * t * Real.exp (-2 * κ * t) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 * κ * t)] : 2 * κ * t ≤ Real.exp (2 * κ * t))
        (Real.exp_pos (-2 * κ * t)).le
      rwa [← Real.exp_add, show 2 * κ * t + -2 * κ * t = 0 by ring, Real.exp_zero] at hm
    have hle : κ * Real.exp (-2 * κ * t) ≤ 1 / (2 * t₀) := by
      rw [le_div_iff₀ (by positivity)]
      calc κ * Real.exp (-2 * κ * t) * (2 * t₀)
          = (2 * κ * t₀) * Real.exp (-2 * κ * t) := by ring
        _ ≤ (2 * κ * t) * Real.exp (-2 * κ * t) :=
          mul_le_mul_of_nonneg_right (by nlinarith [ht₀t, hκ]) (Real.exp_pos _).le
        _ ≤ 1 := hexp
    rw [show κ * A ^ 2 = (κ * Real.exp (-2 * κ * t)) * y₀ ^ 2 by
      simp only [A, mul_pow, ← Real.exp_natCast_mul]; ring_nf]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hB : κ * B ^ 2 ≤ (1 / 2 : ℝ) * ∫ τ in Ioo 0 T, ψ τ ^ 2 := by
    have hexp_c : Continuous fun τ ↦ Real.exp (-κ * (t - τ)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hcs := sq_intervalIntegral_mul_le ht0 hexp_c hψ
    simp_rw [show ∀ τ, Real.exp (-κ * (t - τ)) ^ 2 = Real.exp (-2 * κ * (t - τ))
      from fun τ ↦ by rw [← Real.exp_natCast_mul]; ring_nf] at hcs
    have hk_int : κ * ∫ τ in (0 : ℝ)..t, Real.exp (-2 * κ * (t - τ)) ≤ 1 / 2 := by
      rcases hκ.eq_or_lt with rfl | hκpos
      · simp
      · have hderiv : ∀ τ ∈ uIcc 0 t,
            HasDerivAt (fun s ↦ (2 * κ)⁻¹ * Real.exp (-2 * κ * (t - s)))
              (Real.exp (-2 * κ * (t - τ))) τ := fun τ _ ↦
          (((hasDerivAt_id τ).const_sub t).const_mul (-2 * κ)).exp.const_mul (2 * κ)⁻¹
            |>.congr_deriv (by have hne := hκpos.ne'; simp only [id_eq]; field_simp)
        have hi : IntervalIntegrable (fun τ ↦ Real.exp (-2 * κ * (t - τ))) volume 0 t :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi,
          sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
        exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hκpos.le).trans_eq
          (by have hne := hκpos.ne'; field_simp)
    have hmul : κ * B ^ 2 ≤
        (κ * ∫ τ in (0 : ℝ)..t, Real.exp (-2 * κ * (t - τ))) * ∫ τ in Ioo 0 T, ψ τ ^ 2 :=
      ((mul_le_mul_of_nonneg_left hcs hκ).trans_eq (mul_assoc _ _ _).symm).trans
        (mul_le_mul_of_nonneg_left (setIntegral_sq_mono_Ioo le_rfl ht0 htT hψ)
          (mul_nonneg hκ (intervalIntegral.integral_nonneg ht0 fun _ _ ↦ (Real.exp_pos _).le)))
    exact hmul.trans (mul_le_mul_of_nonneg_right hk_int
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
  have hinv : 2 * (1 / (2 * t₀) * y₀ ^ 2) = t₀⁻¹ * y₀ ^ 2 := by field_simp
  have hsum := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A - B)] :
    (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2) hκ
  linarith

end ScalarModalDuhamel

/-! ### Spectral eigenbasis and finite-mode Galerkin approximation -/

section SpectralGalerkin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_dirichlet_spectral_eigenbasis (Ω : Opens E)
    (hΩ : IsBounded (Ω : Set E)) :
    ∃ (s : Set (Lp ℝ 2 (volume.restrict (Ω : Set E))))
      (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
      (κ : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2),
      (∀ g, 0 ≤ κ g) ∧ (∀ g, TauCeti.W1p0.valueL (w g) = b g) ∧
      (∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
        ⟪TauCeti.W1p.gradient (w g : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
          κ g * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ) := by
  let ι := TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  obtain ⟨s, b, μ, w, hb, _, _, hval, heig, _⟩ :=
    (TauCeti.PDE.isCoercive_dirichletForm Ω one_pos).exists_hilbertBasis_forall_apply_eq_smul_inner
      (TauCeti.W1p0.isCompactOperator_valueL ENNReal.ofNat_ne_top hΩ)
      TauCeti.W1p0.denseRange_valueL_two (TauCeti.PDE.dirichletForm_symm Ω 1)
  have hval_b : ∀ g : s, ι (w g) = b g := fun g ↦ by rw [hb]; exact hval g
  have heig' : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (w g : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ = (μ g - 1) * ⟪b g, ι v⟫_ℝ := by
    intro g v; have h := heig g v
    rw [TauCeti.PDE.dirichletForm_apply, ← TauCeti.W1p0.valueL_apply,
      ← TauCeti.W1p0.valueL_apply, hval_b g, one_mul] at h; linarith
  refine ⟨s, b, fun g ↦ μ g - 1, w, fun g ↦ ?_, hval_b, heig'⟩
  have h := heig' g (w g)
  rw [hval_b g, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    b.orthonormal.norm_eq_one g, one_pow, mul_one] at h
  dsimp only; rw [← h]; exact sq_nonneg _

private lemma orthonormal_finset_sum_norm_sq {s H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis s ℝ H) (F : Finset s) (c : s → ℝ) :
    ‖∑ g ∈ F, c g • b g‖ ^ 2 = ∑ g ∈ F, c g ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [RCLike.conj_to_real, sq]

private lemma orthonormal_finset_proj_norm_le_of_subset {s H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis s ℝ H) {F₁ F₂ : Finset s} (hF : F₁ ⊆ F₂) (x : H) :
    ‖x - ∑ g ∈ F₂, ⟪b g, x⟫_ℝ • b g‖ ≤ ‖x - ∑ g ∈ F₁, ⟪b g, x⟫_ℝ • b g‖ := by
  have hsub : ∀ F : Finset s,
      ‖x - ∑ g ∈ F, ⟪b g, x⟫_ℝ • b g‖ ^ 2 = ‖x‖ ^ 2 - ∑ g ∈ F, ⟪b g, x⟫_ℝ ^ 2 := fun F ↦ by
    rw [norm_sub_sq_real, orthonormal_finset_sum_norm_sq b F, inner_sum]
    have h2 : ∑ g ∈ F, ⟪x, ⟪b g, x⟫_ℝ • b g⟫_ℝ = ∑ g ∈ F, ⟪b g, x⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl fun g _ ↦ by rw [real_inner_smul_right, real_inner_comm x (b g), sq]
    rw [h2]; ring
  have hsq : ‖x - ∑ g ∈ F₂, ⟪b g, x⟫_ℝ • b g‖ ^ 2 ≤ ‖x - ∑ g ∈ F₁, ⟪b g, x⟫_ℝ • b g‖ ^ 2 := by
    rw [hsub F₂, hsub F₁]
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hF (fun _ _ _ ↦ sq_nonneg _ :
      ∀ i ∈ F₂, i ∉ F₁ → 0 ≤ ⟪b i, x⟫_ℝ ^ 2)]
  simpa only [sq_abs, abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq

private lemma w1p0_finset_mode_norm_sq {Ω : Opens E} {s : Type*}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (κ : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2)
    (hval : ∀ g, TauCeti.W1p0.valueL (w g) = b g)
    (heig : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (w g : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        κ g * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ)
    (F : Finset s) (c : s → ℝ) :
    ‖∑ g ∈ F, c g • w g‖ ^ 2 = ∑ g ∈ F, (1 + κ g) * c g ^ 2 := by
  let uV : TauCeti.W1p0 volume Ω 2 := ∑ g ∈ F, c g • w g
  have hnorm : ‖uV‖ ^ 2 = ‖TauCeti.W1p0.valueL uV‖ ^ 2 +
      ‖TauCeti.W1p.gradient (uV : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    rw [show ‖uV‖ = ‖(uV : TauCeti.W1p volume Ω 2)‖ from rfl,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← TauCeti.W1p0.valueL_apply]
  have hval_sum : TauCeti.W1p0.valueL uV = ∑ g ∈ F, c g • b g := by
    simp [uV, map_sum, map_smul, hval]
  have hgrad_sum : w1p0GradientL Ω uV = ∑ g ∈ F, c g • w1p0GradientL Ω (w g) := by
    simp [uV, map_sum, map_smul]
  have hgrad_sq : ‖TauCeti.W1p.gradient (uV : TauCeti.W1p volume Ω 2)‖ ^ 2 =
      ∑ g ∈ F, κ g * c g ^ 2 := by
    rw [← w1p0GradientL_apply, ← real_inner_self_eq_norm_sq, hgrad_sum, sum_inner]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [real_inner_smul_left, ← hgrad_sum, w1p0GradientL_apply, w1p0GradientL_apply, heig g uV,
      hval_sum, inner_sum, Finset.sum_eq_single g
        (fun g' _ hne ↦ by rw [real_inner_smul_right, b.orthonormal.2 hne.symm, mul_zero])
        (fun hnot ↦ absurd hg hnot),
      real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one g,
      one_pow, mul_one]; ring
  rw [hnorm, hval_sum, orthonormal_finset_sum_norm_sq b F c, hgrad_sq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ by ring

private def galerkinU {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : Type*}
    (b : HilbertBasis s ℝ H) (κ : s → ℝ) (F : Finset s) (a : s → ℝ) (ϕ : s → ℝ → ℝ)
    (t : ℝ) : H :=
  ∑ g ∈ F, modalDuhamel (κ g) (a g) (ϕ g) t • b g

private def galerkinUV {Ω : Opens E} {s : Type*} (κ : s → ℝ)
    (w : s → TauCeti.W1p0 volume Ω 2) (F : Finset s) (a : s → ℝ) (ϕ : s → ℝ → ℝ)
    (t : ℝ) : TauCeti.W1p0 volume Ω 2 :=
  ∑ g ∈ F, modalDuhamel (κ g) (a g) (ϕ g) t • w g

private def galerkinUV' {Ω : Opens E} {s : Type*} (κ : s → ℝ)
    (w : s → TauCeti.W1p0 volume Ω 2) (F : Finset s) (a : s → ℝ) (ϕ : s → ℝ → ℝ)
    (t : ℝ) : TauCeti.W1p0 volume Ω 2 :=
  ∑ g ∈ F, (-κ g * modalDuhamel (κ g) (a g) (ϕ g) t + ϕ g t) • w g

private def galerkinF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : Type*}
    (b : HilbertBasis s ℝ H) (F : Finset s) (ϕ : s → ℝ → ℝ) (t : ℝ) : H :=
  ∑ g ∈ F, ϕ g t • b g

private lemma galerkinU_eq_valueL {Ω : Opens E} {s : Type*}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (κ : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2)
    (hval : ∀ g, TauCeti.W1p0.valueL (w g) = b g)
    (F : Finset s) (a : s → ℝ) (ϕ : s → ℝ → ℝ) (t : ℝ) :
    TauCeti.W1p0.valueL (galerkinUV κ w F a ϕ t) = galerkinU b κ F a ϕ t := by
  simp [galerkinUV, galerkinU, map_sum, map_smul, hval]

private lemma hasDerivAt_galerkinUV {Ω : Opens E} {s : Type*} (κ : s → ℝ)
    (w : s → TauCeti.W1p0 volume Ω 2) (F : Finset s) (a : s → ℝ) {ϕ : s → ℝ → ℝ}
    (hϕ : ∀ g, Continuous (ϕ g)) (t : ℝ) :
    HasDerivAt (galerkinUV κ w F a ϕ) (galerkinUV' κ w F a ϕ t) t :=
  HasDerivAt.fun_sum fun g _ ↦ (hasDerivAt_modalDuhamel (κ g) (a g) (hϕ g) t).smul_const (w g)

private lemma continuous_galerkinF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s : Type*} (b : HilbertBasis s ℝ H) (F : Finset s) {ϕ : s → ℝ → ℝ}
    (hϕ : ∀ g, Continuous (ϕ g)) : Continuous (galerkinF b F ϕ) :=
  continuous_finsetSum _ fun g _ ↦ (hϕ g).smul continuous_const

private lemma continuous_galerkinUV' {Ω : Opens E} {s : Type*} (κ : s → ℝ)
    (w : s → TauCeti.W1p0 volume Ω 2) (F : Finset s) (a : s → ℝ) {ϕ : s → ℝ → ℝ}
    (hϕ : ∀ g, Continuous (ϕ g)) : Continuous (galerkinUV' κ w F a ϕ) :=
  continuous_finsetSum F fun g _ ↦ ((continuous_const.mul (continuous_iff_continuousAt.mpr
    fun t ↦ (hasDerivAt_modalDuhamel (κ g) (a g) (hϕ g) t).continuousAt)).add (hϕ g)).smul
    continuous_const

private lemma galerkin_weak_pde {Ω : Opens E} {s : Type*}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (κ : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2)
    (hval : ∀ g, TauCeti.W1p0.valueL (w g) = b g)
    (heig : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (w g : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        κ g * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ)
    (F : Finset s) (a : s → ℝ) (ϕ : s → ℝ → ℝ) (t : ℝ) (v : TauCeti.W1p0 volume Ω 2) :
    ⟪TauCeti.W1p0.valueL (galerkinUV' κ w F a ϕ t), TauCeti.W1p0.valueL v⟫_ℝ +
      ⟪TauCeti.W1p.gradient (galerkinUV κ w F a ϕ t : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
      ⟪galerkinF b F ϕ t, TauCeti.W1p0.valueL v⟫_ℝ := by
  have h1 : TauCeti.W1p0.valueL (galerkinUV' κ w F a ϕ t) =
      ∑ g ∈ F, (-κ g * modalDuhamel (κ g) (a g) (ϕ g) t + ϕ g t) • b g := by
    simp [galerkinUV', map_sum, map_smul, hval]
  have h2 : w1p0GradientL Ω (galerkinUV κ w F a ϕ t) =
      ∑ g ∈ F, modalDuhamel (κ g) (a g) (ϕ g) t • w1p0GradientL Ω (w g) := by
    simp [galerkinUV, map_sum, map_smul]
  rw [h1, ← w1p0GradientL_apply, h2, sum_inner, sum_inner, galerkinF, sum_inner,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, w1p0GradientL_apply,
    heig g v]; ring

private lemma integral_galerkinF_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {s : Type*} (b : HilbertBasis s ℝ H) (F : Finset s)
    {ϕ : s → ℝ → ℝ} (hϕ : ∀ g, Continuous (ϕ g)) (T : ℝ) :
    ∫ τ in Ioo 0 T, ‖galerkinF b F ϕ τ‖ ^ 2 = ∑ g ∈ F, ∫ τ in Ioo 0 T, ϕ g τ ^ 2 := by
  simp_rw [galerkinF, orthonormal_finset_sum_norm_sq b F]
  exact integral_finsetSum F fun g _ ↦
    ((hϕ g).pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma galerkin_norm_sq_bounds {Ω : Opens E} {s : Type*}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    {κ : s → ℝ} (hκ : ∀ g, 0 ≤ κ g) (w : s → TauCeti.W1p0 volume Ω 2)
    (hval : ∀ g, TauCeti.W1p0.valueL (w g) = b g)
    (heig : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (w g : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        κ g * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ)
    (F : Finset s) (a : s → ℝ) {ϕ : s → ℝ → ℝ} (hϕ : ∀ g, Continuous (ϕ g))
    {T : ℝ} (hT : 0 < T) :
    (∀ t ∈ Icc 0 T, ‖galerkinU b κ F a ϕ t‖ ^ 2 ≤
      2 * ‖∑ g ∈ F, a g • b g‖ ^ 2 + 2 * T * ∫ τ in Ioo 0 T, ‖galerkinF b F ϕ τ‖ ^ 2) ∧
    (∀ t₀ ∈ Ioc 0 T, ∀ t ∈ Icc t₀ T, ‖galerkinUV κ w F a ϕ t‖ ^ 2 ≤
      (2 + t₀⁻¹) * ‖∑ g ∈ F, a g • b g‖ ^ 2 +
        (2 * T + 1) * ∫ τ in Ioo 0 T, ‖galerkinF b F ϕ τ‖ ^ 2) ∧
    (∫ τ in Ioo 0 T, ‖galerkinUV κ w F a ϕ τ‖ ^ 2 ≤
      (1 / 2 + 3 * T) * ‖∑ g ∈ F, a g • b g‖ ^ 2 +
        (1 / 2 + 3 * T ^ 2) * ∫ τ in Ioo 0 T, ‖galerkinF b F ϕ τ‖ ^ 2) := by
  refine ⟨fun t ht ↦ ?_, fun t₀ ht₀ t ht ↦ ?_, ?_⟩
  · rw [galerkinU, orthonormal_finset_sum_norm_sq b F, orthonormal_finset_sum_norm_sq b F,
      integral_galerkinF_norm_sq b F hϕ T, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun g _ ↦ by
      simpa only [mul_assoc] using modalDuhamel_sq_le (hκ g) hT (hϕ g) ht
  · rw [galerkinUV, w1p0_finset_mode_norm_sq b κ w hval heig, orthonormal_finset_sum_norm_sq b F,
      integral_galerkinF_norm_sq b F hϕ T, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun g _ ↦ by
      linarith [modalDuhamel_sq_le (hκ g) hT (hϕ g) (y₀ := a g) ⟨ht₀.1.le.trans ht.1, ht.2⟩,
        mul_modalDuhamel_sq_le (hκ g) ht₀.1 (hϕ g) (y₀ := a g) ht.1 ht.2]
  · have hy_cont : ∀ g, Continuous (modalDuhamel (κ g) (a g) (ϕ g)) := fun g ↦
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_modalDuhamel (κ g) (a g) (hϕ g) t).continuousAt
    simp_rw [show ∀ τ, ‖galerkinUV κ w F a ϕ τ‖ ^ 2 =
        ∑ g ∈ F, (1 + κ g) * modalDuhamel (κ g) (a g) (ϕ g) τ ^ 2
      from fun τ ↦ w1p0_finset_mode_norm_sq b κ w hval heig F _]
    have hsum_int :
        ∫ τ in Ioo 0 T, ∑ g ∈ F, (1 + κ g) * modalDuhamel (κ g) (a g) (ϕ g) τ ^ 2 =
          ∑ g ∈ F, ∫ τ in Ioo 0 T, (1 + κ g) * modalDuhamel (κ g) (a g) (ϕ g) τ ^ 2 :=
      integral_finsetSum F (f := fun g τ ↦ (1 + κ g) * modalDuhamel (κ g) (a g) (ϕ g) τ ^ 2)
        fun g _ ↦ (continuous_const.mul
          ((hy_cont g).pow 2)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hsum_int, orthonormal_finset_sum_norm_sq b F, integral_galerkinF_norm_sq b F hϕ T,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    have hint_y : IntegrableOn (fun τ ↦ modalDuhamel (κ g) (a g) (ϕ g) τ ^ 2) (Ioo 0 T) volume :=
      ((hy_cont g).pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h1 := setIntegral_mono_on hint_y
      (integrableOn_const (C := 2 * a g ^ 2 + 2 * T * ∫ s in Ioo 0 T, ϕ g s ^ 2)
        measure_Ioo_lt_top.ne) measurableSet_Ioo
      fun τ hτ ↦ modalDuhamel_sq_le (hκ g) hT (hϕ g) (y₀ := a g) (Ioo_subset_Icc_self hτ)
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul] at h1
    rw [integral_const_mul]
    have h2 := mul_integral_sq_modalDuhamel_le (hκ g) hT (hϕ g) (y₀ := a g)
    linarith

private lemma finset_sum_sub_finset_sum {s G : Type*} [DecidableEq s]
    [AddCommGroup G] [Module ℝ G] (F₁ F₂ : Finset s) (c₁ c₂ : s → ℝ) (e : s → G) :
    (∑ g ∈ F₁, c₁ g • e g) - (∑ g ∈ F₂, c₂ g • e g) =
      ∑ g ∈ F₁ ∪ F₂, ((if g ∈ F₁ then c₁ g else 0) - (if g ∈ F₂ then c₂ g else 0)) • e g := by
  have sub_sum : ∀ F U : Finset s, F ⊆ U → ∀ c : s → ℝ,
      ∑ g ∈ F, c g • e g = ∑ g ∈ U, (if g ∈ F then c g else 0) • e g := fun F U hFU c ↦
    (Finset.sum_congr rfl fun g hg ↦ by simp [hg]).trans
      (Finset.sum_subset hFU fun g _ hg ↦ by simp [hg])
  rw [sub_sum F₁ (F₁ ∪ F₂) Finset.subset_union_left c₁,
    sub_sum F₂ (F₁ ∪ F₂) Finset.subset_union_right c₂, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [sub_smul]

private lemma galerkin_diff_bounds {Ω : Opens E} {s : Type*}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    {κ : s → ℝ} (hκ : ∀ g, 0 ≤ κ g) (w : s → TauCeti.W1p0 volume Ω 2)
    (hval : ∀ g, TauCeti.W1p0.valueL (w g) = b g)
    (heig : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (w g : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        κ g * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ)
    (F₁ F₂ : Finset s) (a₁ a₂ : s → ℝ) {ϕ₁ ϕ₂ : s → ℝ → ℝ}
    (hϕ₁ : ∀ g, Continuous (ϕ₁ g)) (hϕ₂ : ∀ g, Continuous (ϕ₂ g))
    {T : ℝ} (hT : 0 < T) :
    let u₀Diff := (∑ g ∈ F₁, a₁ g • b g) - ∑ g ∈ F₂, a₂ g • b g
    let fDiff := fun τ ↦ galerkinF b F₁ ϕ₁ τ - galerkinF b F₂ ϕ₂ τ
    (∀ t ∈ Icc 0 T, ‖galerkinU b κ F₁ a₁ ϕ₁ t - galerkinU b κ F₂ a₂ ϕ₂ t‖ ^ 2 ≤
      2 * ‖u₀Diff‖ ^ 2 + 2 * T * ∫ τ in Ioo 0 T, ‖fDiff τ‖ ^ 2) ∧
    (∀ t₀ ∈ Ioc 0 T, ∀ t ∈ Icc t₀ T,
      ‖galerkinUV κ w F₁ a₁ ϕ₁ t - galerkinUV κ w F₂ a₂ ϕ₂ t‖ ^ 2 ≤
        (2 + t₀⁻¹) * ‖u₀Diff‖ ^ 2 + (2 * T + 1) * ∫ τ in Ioo 0 T, ‖fDiff τ‖ ^ 2) ∧
    (∫ τ in Ioo 0 T, ‖galerkinUV κ w F₁ a₁ ϕ₁ τ - galerkinUV κ w F₂ a₂ ϕ₂ τ‖ ^ 2 ≤
      (1 / 2 + 3 * T) * ‖u₀Diff‖ ^ 2 +
        (1 / 2 + 3 * T ^ 2) * ∫ τ in Ioo 0 T, ‖fDiff τ‖ ^ 2) := by
  classical
  let F := F₁ ∪ F₂
  let Δa : s → ℝ := fun g ↦ (if g ∈ F₁ then a₁ g else 0) - (if g ∈ F₂ then a₂ g else 0)
  let Δϕ : s → ℝ → ℝ := fun g τ ↦
    (if g ∈ F₁ then ϕ₁ g τ else 0) - (if g ∈ F₂ then ϕ₂ g τ else 0)
  have hΔϕ : ∀ g, Continuous (Δϕ g) := fun g ↦
    (by by_cases hg : g ∈ F₁ <;> simp [hg, hϕ₁ g, continuous_const] :
      Continuous fun τ ↦ if g ∈ F₁ then ϕ₁ g τ else 0).sub
    (by by_cases hg : g ∈ F₂ <;> simp [hg, hϕ₂ g, continuous_const] :
      Continuous fun τ ↦ if g ∈ F₂ then ϕ₂ g τ else 0)
  have hmod : ∀ g t,
      (if g ∈ F₁ then modalDuhamel (κ g) (a₁ g) (ϕ₁ g) t else 0) -
        (if g ∈ F₂ then modalDuhamel (κ g) (a₂ g) (ϕ₂ g) t else 0) =
      modalDuhamel (κ g) (Δa g) (Δϕ g) t := fun g t ↦ by
    by_cases hg1 : g ∈ F₁ <;> by_cases hg2 : g ∈ F₂
    · simp only [Δa, Δϕ, hg1, hg2, ↓reduceIte]
      exact (modalDuhamel_sub (κ g) (a₁ g) (a₂ g) (hϕ₁ g) (hϕ₂ g) t).symm
    · simp only [Δa, Δϕ, hg1, hg2, ↓reduceIte, sub_zero]
    · simp only [Δa, Δϕ, hg1, hg2, ↓reduceIte, zero_sub]
      have h0 := (modalDuhamel_sub (κ g) 0 (a₂ g) (continuous_zero : Continuous (0 : ℝ → ℝ))
        (hϕ₂ g) t).symm
      rw [modalDuhamel_zero_data, zero_sub, zero_sub (a₂ g),
        show (0 - ϕ₂ g : ℝ → ℝ) = fun τ ↦ -ϕ₂ g τ from funext fun _ ↦ zero_sub _] at h0
      exact h0
    · simp only [Δa, Δϕ, hg1, hg2, ↓reduceIte, sub_self]
      exact (modalDuhamel_zero_data (κ g) t).symm
  have hu₀ : (∑ g ∈ F₁, a₁ g • b g) - (∑ g ∈ F₂, a₂ g • b g) = ∑ g ∈ F, Δa g • b g :=
    finset_sum_sub_finset_sum F₁ F₂ a₁ a₂ (fun g ↦ b g)
  have hf : ∀ τ, galerkinF b F₁ ϕ₁ τ - galerkinF b F₂ ϕ₂ τ = galerkinF b F Δϕ τ := fun τ ↦
    finset_sum_sub_finset_sum F₁ F₂ (fun g ↦ ϕ₁ g τ) (fun g ↦ ϕ₂ g τ) (fun g ↦ b g)
  have hu : ∀ t, galerkinU b κ F₁ a₁ ϕ₁ t - galerkinU b κ F₂ a₂ ϕ₂ t =
      galerkinU b κ F Δa Δϕ t := fun t ↦
    (finset_sum_sub_finset_sum F₁ F₂ _ _ (fun g ↦ b g)).trans
      (Finset.sum_congr rfl fun g _ ↦ by rw [hmod g t])
  have huV : ∀ t, galerkinUV κ w F₁ a₁ ϕ₁ t - galerkinUV κ w F₂ a₂ ϕ₂ t =
      galerkinUV κ w F Δa Δϕ t := fun t ↦
    (finset_sum_sub_finset_sum F₁ F₂ _ _ w).trans (Finset.sum_congr rfl fun g _ ↦ by rw [hmod g t])
  simp_rw [hu, huV, hu₀, hf]
  exact galerkin_norm_sq_bounds b hκ w hval heig F Δa hΔϕ hT

private lemma integral_norm_sq_le_two_sum {D A B : Type*} [NormedAddCommGroup D]
    [NormedAddCommGroup A] [NormedAddCommGroup B] {T : ℝ} {d : ℝ → D} {a : ℝ → A} {b : ℝ → B}
    (hd : MemLp d 2 (volume.restrict (Ioo 0 T))) (ha : MemLp a 2 (volume.restrict (Ioo 0 T)))
    (hb : MemLp b 2 (volume.restrict (Ioo 0 T))) (hpt : ∀ τ, ‖d τ‖ ≤ ‖a τ‖ + ‖b τ‖) :
    ∫ τ in Ioo 0 T, ‖d τ‖ ^ 2 ≤
      (2 * ∫ τ in Ioo 0 T, ‖a τ‖ ^ 2) + 2 * ∫ τ in Ioo 0 T, ‖b τ‖ ^ 2 := by
  have h1 := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have h2 := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  have hsum := setIntegral_mono
    ((memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd)
    ((h1.const_mul 2).add (h2.const_mul 2)) fun τ ↦ sq_le_two_sum_sq (norm_nonneg _) (hpt τ)
  simp only [Pi.add_apply] at hsum
  rwa [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul,
    integral_const_mul] at hsum

private lemma continuous_sub_proj {s H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis s ℝ H) {g : ℝ → H} (hg : Continuous g) (F : Finset s) :
    Continuous fun τ ↦ ‖g τ - ∑ i ∈ F, ⟪b i, g τ⟫_ℝ • b i‖ :=
  (hg.sub (continuous_finsetSum F fun _ _ ↦
    (continuous_const.inner hg).smul continuous_const)).norm

private lemma exists_finite_modal_approx {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {s : Type*} (b : HilbertBasis s ℝ H) (u₀ : H)
    {T : ℝ} (hT : 0 < T) {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset s) (ϕ : s → ℝ → ℝ),
      (∀ g, Continuous (ϕ g)) ∧ ‖u₀ - ∑ g ∈ F, ⟪b g, u₀⟫_ℝ • b g‖ ^ 2 ≤ ε ^ 2 ∧
      ∫ τ in Ioo 0 T, ‖f τ - galerkinF b F ϕ τ‖ ^ 2 ≤ ε ^ 2 := by
  classical
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  have hf_real : MemLp f (ENNReal.ofReal 2) (volume.restrict (Ioo 0 T)) := by
    simpa only [ENNReal.ofReal_ofNat] using hf
  obtain ⟨G, hG_int, hG_mem⟩ := hf_real.exists_boundedContinuous_integral_rpow_sub_le
    zero_lt_two (by positivity : 0 < ε ^ 2 / 4)
  have hG_mem2 : MemLp (G : ℝ → H) 2 (volume.restrict (Ioo 0 T)) := by
    simpa only [ENNReal.ofReal_ofNat] using hG_mem
  have hG_int2 : ∫ τ in Ioo 0 T, ‖f τ - G τ‖ ^ 2 ≤ ε ^ 2 / 4 := by
    simpa only [Real.rpow_two] using hG_int
  have hrepr : ∀ x : H, ∀ r > 0, ∃ F₀ : Finset s, ‖x - ∑ g ∈ F₀, ⟪b g, x⟫_ℝ • b g‖ < r := by
    intro x r hr
    obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 (b.hasSum_repr x) r hr)
    exact ⟨F₀, by simpa only [dist_comm, dist_eq_norm, b.repr_apply_apply] using hF₀ F₀ le_rfl⟩
  obtain ⟨F₀, hu₀_bd⟩ := hrepr u₀ ε hε
  let δ : ℝ := ε / (2 * Real.sqrt (T + 1))
  have hδ : 0 < δ := by positivity
  choose Ft hFt_spec using fun t : ℝ ↦ hrepr (G t) δ hδ
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := 0) (b := T)).elim_finite_subcover
    (fun t ↦ {τ : ℝ | ‖G τ - ∑ g ∈ Ft t, ⟪b g, G τ⟫_ℝ • b g‖ < δ})
    (fun t ↦ isOpen_lt (continuous_sub_proj b G.continuous (Ft t)) continuous_const)
    fun t _ ↦ Set.mem_iUnion.2 ⟨t, hFt_spec t⟩
  let F : Finset s := F₀ ∪ K.biUnion Ft
  let ϕ : s → ℝ → ℝ := fun g τ ↦ ⟪b g, G τ⟫_ℝ
  have hϕ : ∀ g, Continuous (ϕ g) := fun g ↦ continuous_const.inner G.continuous
  refine ⟨F, ϕ, hϕ, sq_le_sq' (by linarith [norm_nonneg (u₀ - ∑ g ∈ F, ⟪b g, u₀⟫_ℝ • b g)])
    ((orthonormal_finset_proj_norm_le_of_subset b Finset.subset_union_left u₀).trans hu₀_bd.le), ?_⟩
  have hgal_mem := continuous_memLp_Ioo 0 T (continuous_galerkinF b F hϕ)
  have hG_gal_bd : ∫ τ in Ioo 0 T, ‖G τ - galerkinF b F ϕ τ‖ ^ 2 ≤ ε ^ 2 / 4 := by
    have h2_int := (memLp_two_iff_integrable_sq_norm (hG_mem2.sub hgal_mem).aestronglyMeasurable).mp
      (hG_mem2.sub hgal_mem)
    have hmono := setIntegral_mono_on h2_int
      (integrableOn_const (C := δ ^ 2) measure_Ioo_lt_top.ne) measurableSet_Ioo fun τ hτ ↦ by
        obtain ⟨t, htK, hτU⟩ := Set.mem_iUnion₂.1 (hK (Ioo_subset_Icc_self hτ))
        exact pow_le_pow_left₀ (norm_nonneg _) ((orthonormal_finset_proj_norm_le_of_subset b
          ((Finset.subset_biUnion_of_mem Ft htK).trans Finset.subset_union_right)
          (G τ)).trans_lt hτU).le 2
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul] at hmono
    have hden : (2 * Real.sqrt (T + 1)) ^ 2 = 4 * (T + 1) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have heq : T * δ ^ 2 = (T / (T + 1)) * (ε ^ 2 / 4) := by
      simp only [δ, div_pow, hden]; field_simp
    have hrat : T / (T + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact hmono.trans (by rw [heq]; nlinarith [sq_nonneg ε])
  have hsum := integral_norm_sq_le_two_sum (d := fun τ ↦ f τ - galerkinF b F ϕ τ)
    (a := fun τ ↦ f τ - G τ) (b := fun τ ↦ G τ - galerkinF b F ϕ τ)
    (hf.sub hgal_mem) (hf.sub hG_mem2) (hG_mem2.sub hgal_mem) fun τ ↦ by
      simpa only [sub_add_sub_cancel] using norm_add_le (f τ - G τ) (G τ - galerkinF b F ϕ τ)
  linarith

private lemma exists_pow_half_sq_mul_lt (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, C * ((1 / 2 : ℝ) ^ N) ^ 2 < ε ^ 2 := by
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / Real.sqrt M)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hsqrt : (1 / 2 : ℝ) ^ N * Real.sqrt M < ε := (lt_div_iff₀ (Real.sqrt_pos.mpr hM)).mp hN
  refine ⟨N, (mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg _)).trans_lt ?_⟩
  rw [show M * ((1 / 2 : ℝ) ^ N) ^ 2 = ((1 / 2 : ℝ) ^ N * Real.sqrt M) ^ 2 by
    rw [mul_pow, Real.sq_sqrt hM.le]; ring]
  exact sq_lt_sq' (by linarith [show 0 ≤ (1 / 2 : ℝ) ^ N * Real.sqrt M by positivity]) hsqrt

private lemma uniformCauchySeqOn_of_sq_le {α G : Type*} [NormedAddCommGroup G]
    (seq : ℕ → α → G) (s : Set α) (C : ℝ)
    (hbd : ∀ N m n, N ≤ m → N ≤ n → ∀ x ∈ s,
      ‖seq m x - seq n x‖ ^ 2 ≤ C * ((1 / 2 : ℝ) ^ N) ^ 2) :
    UniformCauchySeqOn seq atTop s := by
  rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_half_sq_mul_lt C hε
  refine ⟨N, fun m hm n hn x hx ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [dist_eq_norm]; exact (hbd N m n hm hn x hx).trans_lt hN

private lemma exists_memLp_limit_of_integral_sq_cauchy {F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] {T : ℝ} {g : ℕ → ℝ → F}
    (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Ioo 0 T))) (C : ℝ)
    (hbd : ∀ N m n, N ≤ m → N ≤ n →
      ∫ t in Ioo 0 T, ‖g m t - g n t‖ ^ 2 ≤ C * ((1 / 2 : ℝ) ^ N) ^ 2) :
    ∃ L : Lp F 2 (volume.restrict (Ioo 0 T)),
      Tendsto (fun k ↦ (hg k).toLp (g k)) atTop (𝓝 L) ∧
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖g k t - L t‖ ^ 2) atTop (𝓝 0) := by
  have h_cauchy : CauchySeq fun k ↦ (hg k).toLp (g k) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_half_sq_mul_lt C hε
    refine ⟨N, fun m hm n hn ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    rw [dist_eq_norm, ← MemLp.toLp_sub, MemLp.norm_toLp_sq]
    exact (hbd N m n hm hn).trans_lt hN
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hnorm0 : Tendsto (fun k ↦ ‖(hg k).toLp (g k) - L‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using (hL.sub_const L).norm.pow 2
  refine ⟨L, hL, hnorm0.congr fun k ↦ ?_⟩
  have hsub := ((hg k).sub (Lp.memLp L)).norm_toLp_sq
  rwa [MemLp.toLp_sub (hg k) (Lp.memLp L), Lp.toLp_coeFn] at hsub

private lemma tendsto_lintegral_enorm_sub_of_tendsto_sq {F : Type*} [NormedAddCommGroup F]
    {T : ℝ} {g : ℕ → ℝ → F} {g₀ : ℝ → F}
    (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Ioo 0 T)))
    (hg₀ : MemLp g₀ 2 (volume.restrict (Ioo 0 T)))
    (hL2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖g k t - g₀ t‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ t in Ioo 0 T, ‖g k t - g₀ t‖ₑ) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  have hle : ∀ k, ∫⁻ t in Ioo 0 T, ‖g k t - g₀ t‖ₑ ≤
      ENNReal.ofReal (Real.sqrt (∫ t in Ioo 0 T, ‖g k t - g₀ t‖ ^ 2)) *
        μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) := fun k ↦ by
    let d := (hg k).sub hg₀
    have heq : ENNReal.ofReal (Real.sqrt (∫ t in Ioo 0 T, ‖g k t - g₀ t‖ ^ 2)) =
        eLpNorm (g k - g₀) 2 μ := by
      have hsq : ‖d.toLp (g k - g₀)‖ = Real.sqrt (∫ t in Ioo 0 T, ‖g k t - g₀ t‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), d.norm_toLp_sq]; rfl
      rw [← hsq, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp d),
        ENNReal.ofReal_toReal d.eLpNorm_lt_top.ne]
    change ∫⁻ t in Ioo 0 T, ‖(g k - g₀) t‖ₑ ≤ _
    rw [heq, ← eLpNorm_one_eq_lintegral_eNorm d.aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two d.aestronglyMeasurable
  have hof : Tendsto (fun k ↦ ENNReal.ofReal (Real.sqrt (∫ t in Ioo 0 T, ‖g k t - g₀ t‖ ^ 2)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa only [Real.sqrt_zero] using hL2.sqrt)
  have hne : μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using ENNReal.Tendsto.mul_const hof (Or.inr hne))
    (fun _ ↦ zero_le) hle

private lemma norm_valueL_and_grad_le (Ω : Opens E) (z : TauCeti.W1p0 volume Ω 2) :
    ‖TauCeti.W1p0.valueL z‖ ≤ ‖z‖ ∧ ‖w1p0GradientL Ω z‖ ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = ‖TauCeti.W1p0.valueL z‖ ^ 2 + ‖w1p0GradientL Ω z‖ ^ 2 := by
    rw [show ‖z‖ = ‖(z : TauCeti.W1p volume Ω 2)‖ from rfl,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← TauCeti.W1p0.valueL_apply, ← w1p0GradientL_apply]
  exact ⟨by simpa only [sq_abs, abs_of_nonneg (norm_nonneg _)] using
      sq_le_sq.mp (by linarith [sq_nonneg ‖w1p0GradientL Ω z‖] :
        ‖TauCeti.W1p0.valueL z‖ ^ 2 ≤ ‖z‖ ^ 2),
    by simpa only [sq_abs, abs_of_nonneg (norm_nonneg _)] using
      sq_le_sq.mp (by linarith [sq_nonneg ‖TauCeti.W1p0.valueL z‖] :
        ‖w1p0GradientL Ω z‖ ^ 2 ≤ ‖z‖ ^ 2)⟩

private lemma galerkin_u'_opNorm_sub_le {Ω : Opens E} {s : Type*}
    (b : HilbertBasis s ℝ (Lp ℝ 2 (volume.restrict (Ω : Set E))))
    (κ : s → ℝ) (w : s → TauCeti.W1p0 volume Ω 2)
    (hval : ∀ g, TauCeti.W1p0.valueL (w g) = b g)
    (heig : ∀ (g : s) (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p.gradient (w g : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        κ g * ⟪b g, TauCeti.W1p0.valueL v⟫_ℝ)
    (F₁ F₂ : Finset s) (a₁ a₂ : s → ℝ) (ϕ₁ ϕ₂ : s → ℝ → ℝ) (τ : ℝ) :
    ‖((TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual.comp
        TauCeti.W1p0.valueL) (galerkinUV' κ w F₁ a₁ ϕ₁ τ) -
      ((TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual.comp
        TauCeti.W1p0.valueL) (galerkinUV' κ w F₂ a₂ ϕ₂ τ)‖ ≤
      ‖galerkinF b F₁ ϕ₁ τ - galerkinF b F₂ ϕ₂ τ‖ +
        ‖galerkinUV κ w F₁ a₁ ϕ₁ τ - galerkinUV κ w F₂ a₂ ϕ₂ τ‖ := by
  let ι := TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 := galerkin_weak_pde b κ w hval heig F₁ a₁ ϕ₁ τ v
  have h2 := galerkin_weak_pde b κ w hval heig F₂ a₂ ϕ₂ τ v
  simp only [← w1p0GradientL_apply] at h1 h2
  have hv_eq : ((ι.gelfandDual.comp ι) (galerkinUV' κ w F₁ a₁ ϕ₁ τ) -
      (ι.gelfandDual.comp ι) (galerkinUV' κ w F₂ a₂ ϕ₂ τ)) v =
      ⟪galerkinF b F₁ ϕ₁ τ - galerkinF b F₂ ϕ₂ τ, ι v⟫_ℝ -
        ⟪w1p0GradientL Ω (galerkinUV κ w F₁ a₁ ϕ₁ τ - galerkinUV κ w F₂ a₂ ϕ₂ τ),
          w1p0GradientL Ω v⟫_ℝ := by
    rw [sub_apply]; simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.gelfandDual_apply, map_sub, inner_sub_left]; linarith
  have hv_bd := norm_valueL_and_grad_le Ω v
  have huV_bd := (norm_valueL_and_grad_le Ω
    (galerkinUV κ w F₁ a₁ ϕ₁ τ - galerkinUV κ w F₂ a₂ ϕ₂ τ)).2
  rw [Real.norm_eq_abs, hv_eq]
  have hcs1 := (abs_real_inner_le_norm (galerkinF b F₁ ϕ₁ τ - galerkinF b F₂ ϕ₂ τ)
    (ι v)).trans (mul_le_mul_of_nonneg_left hv_bd.1 (norm_nonneg _))
  have hcs2 := (abs_real_inner_le_norm
    (w1p0GradientL Ω (galerkinUV κ w F₁ a₁ ϕ₁ τ - galerkinUV κ w F₂ a₂ ϕ₂ τ))
    (w1p0GradientL Ω v)).trans (mul_le_mul huV_bd hv_bd.2 (norm_nonneg _) (norm_nonneg _))
  linarith [abs_sub ⟪galerkinF b F₁ ϕ₁ τ - galerkinF b F₂ ϕ₂ τ, ι v⟫_ℝ
    ⟪w1p0GradientL Ω (galerkinUV κ w F₁ a₁ ϕ₁ τ - galerkinUV κ w F₂ a₂ ϕ₂ τ),
      w1p0GradientL Ω v⟫_ℝ]

private lemma clm_L2_tendsto_zero {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} (hT : 0 < T) (G : H →L[ℝ] F)
    {uSeq : ℕ → ℝ → H} {u : ℝ → H} (hu_cont_k : ∀ k, Continuous (uSeq k))
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu_unif : TendstoUniformlyOn uSeq u atTop (Icc 0 T)) :
    Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖G (uSeq k t) - G (u t)‖ ^ 2) atTop (𝓝 0) := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  rw [Metric.tendsto_nhds]; intro ε hε
  let C : ℝ := ‖G‖ + 1
  let δ : ℝ := Real.sqrt (ε / (2 * T)) / C
  have hδ : 0 < δ := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu_unif δ hδ] with k hk
  have hint : IntegrableOn (fun t ↦ ‖G (uSeq k t) - G (u t)‖ ^ 2) (Ioo 0 T) volume :=
    ((G.continuous.comp (hu_cont_k k)).continuousOn.sub
      (G.continuous.comp_continuousOn hu_cont)).norm.pow 2 |>.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hmono := setIntegral_mono_on hint
    (integrableOn_const (C := ε / (2 * T)) measure_Ioo_lt_top.ne) measurableSet_Ioo
    fun t ht ↦ by
      have hlt : ‖uSeq k t - u t‖ ≤ δ := by
        simpa only [dist_comm, dist_eq_norm] using (hk t (Ioo_subset_Icc_self ht)).le
      have hbd : ‖G (uSeq k t) - G (u t)‖ ≤ C * δ := by
        rw [← map_sub]
        exact (G.le_opNorm _).trans
          (mul_le_mul (by linarith [norm_nonneg G]) hlt (norm_nonneg _) (by positivity))
      have hCδ : C * δ = Real.sqrt (ε / (2 * T)) := by
        dsimp only [δ]; field_simp [show C ≠ 0 by positivity]
      calc ‖G (uSeq k t) - G (u t)‖ ^ 2
          ≤ (C * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
        _ = ε / (2 * T) := by rw [hCδ, Real.sq_sqrt (by positivity)]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul,
    show T * (ε / (2 * T)) = ε / 2 by field_simp] at hmono
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)]
  linarith

private lemma ae_tendsto_pointwise_of_Lp_L2 {H D : Type*} [NormedAddCommGroup H]
    [NormedAddCommGroup D] {T : ℝ}
    {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {fSeq : ℕ → ℝ → H} (hf_mem : ∀ k, MemLp (fSeq k) 2 (volume.restrict (Ioo 0 T)))
    (hf_L2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0))
    {u'Seq : ℕ → ℝ → D} (hu'_mem : ∀ k, MemLp (u'Seq k) 2 (volume.restrict (Ioo 0 T)))
    (U'Lim : Lp D 2 (volume.restrict (Ioo 0 T)))
    (hU'_lp : Tendsto (fun k ↦ (hu'_mem k).toLp (u'Seq k)) atTop (𝓝 U'Lim)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun i ↦ fSeq (ns i) t) atTop (𝓝 (f t)) ∧
      Tendsto (fun i ↦ u'Seq (ns i) t) atTop (𝓝 (U'Lim t)) := by
  have hnorm0 : Tendsto (fun k ↦ ‖(hf_mem k).toLp (fSeq k) - hf.toLp f‖ ^ 2) atTop (𝓝 0) :=
    hf_L2.congr fun k ↦ by
      have hsub := ((hf_mem k).sub hf).norm_toLp_sq
      rw [MemLp.toLp_sub (hf_mem k) hf] at hsub; exact hsub.symm
  have hF_lp : Tendsto (fun k ↦ (hf_mem k).toLp (fSeq k)) atTop (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_zero] using hnorm0.sqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hF_lp).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hU'_lp.comp hns₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hae_f := ae_all_iff.2 fun k ↦ MemLp.coeFn_toLp (hf_mem k)
  have hae_u' := ae_all_iff.2 fun k ↦ MemLp.coeFn_toLp (hu'_mem k)
  filter_upwards [hns₁_ae, hns₂_ae, hae_f, hae_u', MemLp.coeFn_toLp hf]
    with t ht_f ht_u' hcf hcu' hcf0
  refine ⟨ns₁ ∘ ns₂, hns₁_mono.comp hns₂_mono, ?_, ht_u'.congr fun i ↦ hcu' (ns₁ (ns₂ i))⟩
  have ht1 : Tendsto (fun i ↦ ((hf_mem (ns₁ (ns₂ i))).toLp (fSeq (ns₁ (ns₂ i)))) t) atTop
      (𝓝 (f t)) := by
    rw [← hcf0]; exact ht_f.comp hns₂_mono.tendsto_atTop
  exact ht1.congr fun i ↦ hcf (ns₁ (ns₂ i))

private lemma ae_weak_pde_of_galerkin_limit_generic {H V G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (valL : V →L[ℝ] H) (gradL : V →L[ℝ] G) {T : ℝ}
    {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {fSeq : ℕ → ℝ → H} (hf_mem : ∀ k, MemLp (fSeq k) 2 (volume.restrict (Ioo 0 T)))
    (hf_L2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0))
    {uVSeq : ℕ → ℝ → V} {u'Seq : ℕ → ℝ → StrongDual ℝ V}
    (hu'_mem : ∀ k, MemLp (u'Seq k) 2 (volume.restrict (Ioo 0 T)))
    {w : ℝ → V} (hw_pt : ∀ t ∈ Ioc 0 T, Tendsto (fun k ↦ uVSeq k t) atTop (𝓝 (w t)))
    (U'Lim : Lp (StrongDual ℝ V) 2 (volume.restrict (Ioo 0 T)))
    (hU'_lp : Tendsto (fun k ↦ (hu'_mem k).toLp (u'Seq k)) atTop (𝓝 U'Lim))
    (hpde_k : ∀ k t (v : V), u'Seq k t v + ⟪gradL (uVSeq k t), gradL v⟫_ℝ = ⟪fSeq k t, valL v⟫_ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V,
      U'Lim t v + ⟪gradL (w t), gradL v⟫_ℝ = ⟪f t, valL v⟫_ℝ := by
  have hae := ae_tendsto_pointwise_of_Lp_L2 hf hf_mem hf_L2 hu'_mem U'Lim hU'_lp
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ⟨ns, hns_mono, ht_f, ht_u'⟩ ht_oo v
  have h1 : Tendsto (fun i ↦ u'Seq (ns i) t v) atTop (𝓝 (U'Lim t v)) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto (U'Lim t)).comp ht_u'
  have h2 : Tendsto (fun i ↦ ⟪gradL (uVSeq (ns i) t), gradL v⟫_ℝ) atTop
      (𝓝 ⟪gradL (w t), gradL v⟫_ℝ) :=
    ((gradL.continuous.tendsto (w t)).comp
      ((hw_pt t (Ioo_subset_Ioc_self ht_oo)).comp hns_mono.tendsto_atTop)).inner
      tendsto_const_nhds
  exact tendsto_nhds_unique (h1.add h2)
    ((ht_f.inner tendsto_const_nhds).congr fun i ↦ (hpde_k (ns i) t v).symm)

private lemma galerkin_cauchy_data {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s : Type*} (b : HilbertBasis s ℝ H) {T : ℝ} (hT : 0 < T) (u₀ : H)
    {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∃ (FSeq : ℕ → Finset s) (ϕSeq : ℕ → s → ℝ → ℝ),
      (∀ k g, Continuous (ϕSeq k g)) ∧
      (∀ N m n, N ≤ m → N ≤ n →
        ‖(∑ g ∈ FSeq m, ⟪b g, u₀⟫_ℝ • b g) - ∑ g ∈ FSeq n, ⟪b g, u₀⟫_ℝ • b g‖ ^ 2 ≤
          4 * ((1 / 2 : ℝ) ^ N) ^ 2) ∧
      (∀ N m n, N ≤ m → N ≤ n →
        ∫ τ in Ioo 0 T, ‖galerkinF b (FSeq m) (ϕSeq m) τ - galerkinF b (FSeq n) (ϕSeq n) τ‖ ^ 2 ≤
          4 * ((1 / 2 : ℝ) ^ N) ^ 2) ∧
      (∀ k, ‖u₀ - ∑ g ∈ FSeq k, ⟪b g, u₀⟫_ℝ • b g‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2) ∧
      (∀ k, ∫ τ in Ioo 0 T, ‖f τ - galerkinF b (FSeq k) (ϕSeq k) τ‖ ^ 2 ≤
        ((1 / 2 : ℝ) ^ k) ^ 2) := by
  classical
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  choose FSeq ϕSeq hϕ hu₀_approx hf_approx using fun k : ℕ ↦
    exists_finite_modal_approx b u₀ hT hf (by positivity : 0 < (1 / 2 : ℝ) ^ k)
  have hpow : ∀ {N m : ℕ}, N ≤ m → ((1 / 2 : ℝ) ^ m) ^ 2 ≤ ((1 / 2 : ℝ) ^ N) ^ 2 := fun hNm ↦
    pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by positivity) (by norm_num) hNm) 2
  refine ⟨FSeq, ϕSeq, hϕ, fun N m n hm hn ↦ ?_, fun N m n hm hn ↦ ?_, hu₀_approx, hf_approx⟩
  · have h1 : ‖(∑ g ∈ FSeq m, ⟪b g, u₀⟫_ℝ • b g) - ∑ g ∈ FSeq n, ⟪b g, u₀⟫_ℝ • b g‖ ≤
        ‖u₀ - ∑ g ∈ FSeq m, ⟪b g, u₀⟫_ℝ • b g‖ + ‖u₀ - ∑ g ∈ FSeq n, ⟪b g, u₀⟫_ℝ • b g‖ := by
      rw [show (∑ g ∈ FSeq m, ⟪b g, u₀⟫_ℝ • b g) - ∑ g ∈ FSeq n, ⟪b g, u₀⟫_ℝ • b g =
        (u₀ - ∑ g ∈ FSeq n, ⟪b g, u₀⟫_ℝ • b g) - (u₀ - ∑ g ∈ FSeq m, ⟪b g, u₀⟫_ℝ • b g) by abel]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    linarith [sq_le_two_sum_sq (norm_nonneg _) h1,
      (hu₀_approx m).trans (hpow hm), (hu₀_approx n).trans (hpow hn)]
  · have hm_mem : ∀ k, MemLp (galerkinF b (FSeq k) (ϕSeq k)) 2 (volume.restrict (Ioo 0 T)) :=
      fun k ↦ continuous_memLp_Ioo 0 T (continuous_galerkinF b (FSeq k) (hϕ k))
    have hsum := integral_norm_sq_le_two_sum
      (d := fun τ ↦ galerkinF b (FSeq m) (ϕSeq m) τ - galerkinF b (FSeq n) (ϕSeq n) τ)
      (a := fun τ ↦ f τ - galerkinF b (FSeq m) (ϕSeq m) τ)
      (b := fun τ ↦ f τ - galerkinF b (FSeq n) (ϕSeq n) τ)
      ((hm_mem m).sub (hm_mem n)) (hf.sub (hm_mem m)) (hf.sub (hm_mem n)) fun τ ↦ by
        rw [show galerkinF b (FSeq m) (ϕSeq m) τ - galerkinF b (FSeq n) (ϕSeq n) τ =
          (f τ - galerkinF b (FSeq n) (ϕSeq n) τ) - (f τ - galerkinF b (FSeq m) (ϕSeq m) τ)
          by abel]
        exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    linarith [(hf_approx m).trans (hpow hm), (hf_approx n).trans (hpow hn)]

private lemma galerkin_limits_of_cauchy_data {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (valL : V →L[ℝ] H) {T : ℝ} (hT : 0 < T) (u₀ : H)
    {uSeq : ℕ → ℝ → H} {uVSeq : ℕ → ℝ → V}
    (hu_cont : ∀ k, Continuous (uSeq k)) (huV_cont : ∀ k, Continuous (uVSeq k))
    (hu_eq_val : ∀ k t, valL (uVSeq k t) = uSeq k t)
    (hu_ucauchy : UniformCauchySeqOn uSeq atTop (Icc 0 T))
    (hu0_approx : ∀ k, ‖u₀ - uSeq k 0‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2)
    (huV_ucauchy : ∀ t₀ ∈ Ioc 0 T, UniformCauchySeqOn uVSeq atTop (Icc t₀ T))
    (huV_L2_cauchy : ∃ C : ℝ, ∀ N m n, N ≤ m → N ≤ n →
      ∫ τ in Ioo 0 T, ‖uVSeq m τ - uVSeq n τ‖ ^ 2 ≤ C * ((1 / 2 : ℝ) ^ N) ^ 2) :
    ∃ (u : ℝ → H) (w : ℝ → V),
      u 0 = u₀ ∧ ContinuousOn u (Icc 0 T) ∧ TendstoUniformlyOn uSeq u atTop (Icc 0 T) ∧
      (∀ t ∈ Ioc 0 T, valL (w t) = u t) ∧ ContinuousOn w (Ioc 0 T) ∧
      (∀ t ∈ Ioc 0 T, Tendsto (fun k ↦ uVSeq k t) atTop (𝓝 (w t))) ∧
      (∀ t₀ ∈ Ioc 0 T, TendstoUniformlyOn uVSeq w atTop (Icc t₀ T)) ∧
      MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖uVSeq k t - w t‖ ^ 2) atTop (𝓝 0) := by
  let u : ℝ → H := fun t ↦ limUnder atTop (fun k ↦ uSeq k t)
  have hu_pt : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ uSeq k t) atTop (𝓝 (u t)) := fun t ht ↦
    (hu_ucauchy.cauchySeq ht).tendsto_limUnder
  have hu_unif : TendstoUniformlyOn uSeq u atTop (Icc 0 T) :=
    hu_ucauchy.tendstoUniformlyOn_of_tendsto hu_pt
  have hu0 : u 0 = u₀ := by
    refine tendsto_nhds_unique (hu_pt 0 ⟨le_rfl, hT.le⟩) (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_pow_half_sq_mul_lt 1 hε; rw [one_mul] at hN
    refine Filter.eventually_atTop.2 ⟨N, fun k hk ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have hpow : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ ((1 / 2 : ℝ) ^ N) ^ 2 := pow_le_pow_left₀ (by positivity)
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hk) 2
    rw [dist_comm, dist_eq_norm]
    exact (hu0_approx k).trans_lt (hpow.trans_lt hN)
  let w : ℝ → V := fun t ↦ limUnder atTop (fun k ↦ uVSeq k t)
  have hw_pt : ∀ t ∈ Ioc 0 T, Tendsto (fun k ↦ uVSeq k t) atTop (𝓝 (w t)) := fun t ht ↦
    ((huV_ucauchy t ht).cauchySeq ⟨le_rfl, ht.2⟩).tendsto_limUnder
  have hw_unif : ∀ t₀ ∈ Ioc 0 T, TendstoUniformlyOn uVSeq w atTop (Icc t₀ T) := fun t₀ ht₀ ↦
    (huV_ucauchy t₀ ht₀).tendstoUniformlyOn_of_tendsto fun t ht ↦
      hw_pt t ⟨ht₀.1.trans_le ht.1, ht.2⟩
  have hw_cont : ContinuousOn w (Ioc 0 T) := fun t ht ↦ by
    have ht₀ : t / 2 ∈ Ioc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc := (hw_unif (t / 2) ht₀).continuousOn (.of_forall fun k ↦ (huV_cont k).continuousOn)
    exact (hc t ⟨by linarith [ht.1], ht.2⟩).mono_of_mem_nhdsWithin (mem_of_superset
      (inter_mem_nhdsWithin (Ioc 0 T) (isOpen_Ioi.mem_nhds (show t / 2 < t by linarith [ht.1])))
      fun x hx ↦ ⟨hx.2.le, hx.1.2⟩)
  have hw_val : ∀ t ∈ Ioc 0 T, valL (w t) = u t := fun t ht ↦ tendsto_nhds_unique
    (((valL.continuous.tendsto (w t)).comp (hw_pt t ht)).congr fun k ↦ hu_eq_val k t)
    (hu_pt t (Ioc_subset_Icc_self ht))
  obtain ⟨C, hC⟩ := huV_L2_cauchy
  have huV_mem : ∀ k, MemLp (uVSeq k) 2 (volume.restrict (Ioo 0 T)) := fun k ↦
    continuous_memLp_Ioo 0 T (huV_cont k)
  obtain ⟨W, hW_lp, hW_L2⟩ := exists_memLp_limit_of_integral_sq_cauchy huV_mem C hC
  have hw_ae_W : w =ᵐ[volume.restrict (Ioo 0 T)] W := by
    obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hW_lp).exists_seq_tendsto_ae
    filter_upwards [hns_ae, ae_all_iff.2 fun k ↦ MemLp.coeFn_toLp (huV_mem k),
      ae_restrict_mem measurableSet_Ioo] with t ht_lim ht_coe ht_oo
    exact tendsto_nhds_unique (((hw_pt t (Ioo_subset_Ioc_self ht_oo)).comp
      hns_mono.tendsto_atTop).congr fun i ↦ (ht_coe (ns i)).symm) ht_lim
  exact ⟨u, w, hu0, hu_unif.continuousOn (.of_forall fun k ↦ (hu_cont k).continuousOn), hu_unif,
    hw_val, hw_cont, hw_pt, hw_unif, (Lp.memLp W).ae_eq hw_ae_W.symm,
    hW_L2.congr fun k ↦ integral_congr_ae (hw_ae_W.mono fun t ht ↦
      congrArg (fun z : V ↦ ‖uVSeq k t - z‖ ^ 2) ht.symm)⟩

private lemma tendsto_integral_sq_of_le_pow_half {H : Type*} [NormedAddCommGroup H] {T : ℝ}
    {f : ℝ → H} {fSeq : ℕ → ℝ → H}
    (hf_approx : ∀ k, ∫ t in Ioo 0 T, ‖f t - fSeq k t‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2) :
    Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_pow two_ne_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).pow 2)
    (fun k ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
    fun k ↦ by simpa only [norm_sub_rev] using hf_approx k

private lemma assemble_weak_pde_and_deriv {H V G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (valL : V →L[ℝ] H) (gradL : V →L[ℝ] G) {T : ℝ} (hT : 0 < T)
    {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {uSeq fSeq : ℕ → ℝ → H} {uVSeq uVDerivSeq : ℕ → ℝ → V} {u : ℝ → H} {w : ℝ → V}
    (hf_cont : ∀ k, Continuous (fSeq k)) (huV'_cont : ∀ k, Continuous (uVDerivSeq k))
    (huV_deriv : ∀ k t, HasDerivAt (uVSeq k) (uVDerivSeq k t) t)
    (huV_cont : ∀ k, Continuous (uVSeq k))
    (hu_eq_val : ∀ k t, valL (uVSeq k t) = uSeq k t)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu_unif : TendstoUniformlyOn uSeq u atTop (Icc 0 T))
    (hw_pt : ∀ t ∈ Ioc 0 T, Tendsto (fun k ↦ uVSeq k t) atTop (𝓝 (w t)))
    (hf_L2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0))
    (hu'_diff_bd : ∀ N m n, N ≤ m → N ≤ n → ∀ τ,
      ‖(valL.gelfandDual.comp valL) (uVDerivSeq m τ) -
        (valL.gelfandDual.comp valL) (uVDerivSeq n τ)‖ ≤
        ‖fSeq m τ - fSeq n τ‖ + ‖uVSeq m τ - uVSeq n τ‖)
    (hf_diff : ∀ N m n, N ≤ m → N ≤ n →
      ∫ τ in Ioo 0 T, ‖fSeq m τ - fSeq n τ‖ ^ 2 ≤ 4 * ((1 / 2 : ℝ) ^ N) ^ 2)
    (C_uV : ℝ)
    (huV_int_diff : ∀ N m n, N ≤ m → N ≤ n →
      ∫ τ in Ioo 0 T, ‖uVSeq m τ - uVSeq n τ‖ ^ 2 ≤ C_uV * ((1 / 2 : ℝ) ^ N) ^ 2)
    (hpde_k : ∀ k t (v : V),
      (valL.gelfandDual.comp valL) (uVDerivSeq k t) v + ⟪gradL (uVSeq k t), gradL v⟫_ℝ =
        ⟪fSeq k t, valL v⟫_ℝ) :
    ∃ U'Lim : Lp (StrongDual ℝ V) 2 (volume.restrict (Ioo 0 T)),
      MemLp U'Lim 2 (volume.restrict (Ioo 0 T)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ valL.gelfandDual (u t)) U'Lim 1 ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : V,
        U'Lim t v + ⟪gradL (w t), gradL v⟫_ℝ = ⟪f t, valL v⟫_ℝ := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  let L := valL.gelfandDual.comp valL
  let u'Seq : ℕ → ℝ → StrongDual ℝ V := fun k t ↦ L (uVDerivSeq k t)
  have hf_mem : ∀ k, MemLp (fSeq k) 2 (volume.restrict (Ioo 0 T)) := fun k ↦
    continuous_memLp_Ioo 0 T (hf_cont k)
  have huV_mem : ∀ k, MemLp (uVSeq k) 2 (volume.restrict (Ioo 0 T)) := fun k ↦
    continuous_memLp_Ioo 0 T (huV_cont k)
  have hu'_mem : ∀ k, MemLp (u'Seq k) 2 (volume.restrict (Ioo 0 T)) := fun k ↦
    L.comp_memLp' (continuous_memLp_Ioo 0 T (huV'_cont k))
  obtain ⟨U'Lim, hU'_lp, hU'_L2⟩ := exists_memLp_limit_of_integral_sq_cauchy hu'_mem
    (8 + 2 * C_uV) fun N m n hm hn ↦ by
      have hsum := integral_norm_sq_le_two_sum (d := fun τ ↦ u'Seq m τ - u'Seq n τ)
        (a := fun τ ↦ fSeq m τ - fSeq n τ) (b := fun τ ↦ uVSeq m τ - uVSeq n τ)
        ((hu'_mem m).sub (hu'_mem n)) ((hf_mem m).sub (hf_mem n)) ((huV_mem m).sub (huV_mem n))
        (hu'_diff_bd N m n hm hn)
      linarith [mul_le_mul_of_nonneg_left (hf_diff N m n hm hn) zero_le_two,
        mul_le_mul_of_nonneg_left (huV_int_diff N m n hm hn) zero_le_two]
  have hu_cont_k : ∀ k, Continuous (uSeq k) := fun k ↦
    (valL.continuous.comp (huV_cont k)).congr fun t ↦ hu_eq_val k t
  have hug_mem : ∀ k, MemLp (fun t ↦ valL.gelfandDual (uSeq k t)) 2
      (volume.restrict (Ioo 0 T)) := fun k ↦
    valL.gelfandDual.comp_memLp' (continuous_memLp_Ioo 0 T (hu_cont_k k))
  have hug_lim_mem : MemLp (fun t ↦ valL.gelfandDual (u t)) 2 (volume.restrict (Ioo 0 T)) :=
    valL.gelfandDual.comp_memLp' (continuousOn_Icc_memLp_Ioo 0 T hu_cont)
  have hug_lim_int : IntegrableOn (fun t ↦ valL.gelfandDual (u t)) (Ioo 0 T) volume :=
    hug_lim_mem.integrable one_le_two
  have hU'_int : IntegrableOn (⇑U'Lim) (Ioo 0 T) volume :=
    (Lp.memLp U'Lim).integrable one_le_two
  have hweak_u : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ valL.gelfandDual (u t)) U'Lim 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
      hug_lim_int.locallyIntegrableOn hU'_int.locallyIntegrableOn (fun k ↦ ?_)
      (tendsto_lintegral_enorm_sub_of_tendsto_sq hug_mem hug_lim_mem
        (clm_L2_tendsto_zero hT valL.gelfandDual hu_cont_k hu_cont hu_unif))
      (tendsto_lintegral_enorm_sub_of_tendsto_sq hu'_mem (Lp.memLp U'Lim) hU'_L2)
    have hline : ∀ t ∈ Ioo 0 T, HasDerivAt (fun τ ↦ L (uVSeq k τ)) (u'Seq k t) t := fun t _ ↦
      L.hasFDerivAt.comp_hasDerivAt t (huV_deriv k t)
    have hk_int1 : IntegrableOn (fun τ ↦ L (uVSeq k τ)) (Ioo 0 T) volume :=
      (L.comp_memLp' (continuous_memLp_Ioo 0 T (huV_cont k))).integrable one_le_two
    have hk_int2 : IntegrableOn (u'Seq k) (Ioo 0 T) volume := (hu'_mem k).integrable one_le_two
    have hk : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun τ ↦ L (uVSeq k τ)) (u'Seq k) 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hk_int1.locallyIntegrableOn
        hk_int2.locallyIntegrableOn fun t ht ↦ by
          simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
            (hline t ht).hasFDerivAt.hasLineDerivAt 1
    exact hk.congr_ae (.of_forall fun t ↦ by simp [L, hu_eq_val k])
  exact ⟨U'Lim, Lp.memLp U'Lim, hweak_u,
    ae_weak_pde_of_galerkin_limit_generic valL gradL hf hf_mem hf_L2 hu'_mem hw_pt U'Lim hU'_lp
      hpde_k⟩

private lemma exists_spectralGalerkin_solution {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {T : ℝ} (hT : 0 < T) (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∃ (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) (w : ℝ → TauCeti.W1p0 volume Ω 2)
      (uVSeq uVDerivSeq : ℕ → ℝ → TauCeti.W1p0 volume Ω 2)
      (fSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))),
      IsWeakDirichletHeatEvolution Ω T f u ∧ u 0 = u₀ ∧
      (∀ t ∈ Ioc 0 T, TauCeti.W1p0.valueL (w t) = u t) ∧ ContinuousOn w (Ioc 0 T) ∧
      (∀ k, Continuous (fSeq k)) ∧ (∀ k, Continuous (uVDerivSeq k)) ∧
      (∀ k t, HasDerivAt (uVSeq k) (uVDerivSeq k t) t) ∧
      (∀ k t (v : TauCeti.W1p0 volume Ω 2),
        ⟪TauCeti.W1p0.valueL (uVDerivSeq k t), TauCeti.W1p0.valueL v⟫_ℝ +
          ⟪TauCeti.W1p.gradient (uVSeq k t : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
          ⟪fSeq k t, TauCeti.W1p0.valueL v⟫_ℝ) ∧
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun k t ↦ TauCeti.W1p0.valueL (uVSeq k t)) u atTop (Icc 0 T) ∧
      (∀ t₀ ∈ Ioc 0 T, TendstoUniformlyOn uVSeq w atTop (Icc t₀ T)) ∧
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖uVSeq k t - w t‖ ^ 2) atTop (𝓝 0) := by
  classical
  obtain ⟨s, b, κ, wEig, hκ, hval, heig⟩ := exists_dirichlet_spectral_eigenbasis Ω hΩ
  let a : s → ℝ := fun g ↦ ⟪b g, u₀⟫_ℝ
  obtain ⟨FSeq, ϕSeq, hϕ, hu₀_diff, hf_diff, hu₀_approx, hf_approx⟩ :=
    galerkin_cauchy_data b hT u₀ hf
  let ι := TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
  let uSeq := fun k t ↦ galerkinU b κ (FSeq k) a (ϕSeq k) t
  let uVSeq := fun k t ↦ galerkinUV κ wEig (FSeq k) a (ϕSeq k) t
  let uVDerivSeq := fun k t ↦ galerkinUV' κ wEig (FSeq k) a (ϕSeq k) t
  let fSeq := fun k t ↦ galerkinF b (FSeq k) (ϕSeq k) t
  have hf_cont : ∀ k, Continuous (fSeq k) := fun k ↦ continuous_galerkinF b (FSeq k) (hϕ k)
  have huV'_cont : ∀ k, Continuous (uVDerivSeq k) := fun k ↦
    continuous_galerkinUV' κ wEig (FSeq k) a (hϕ k)
  have huV_deriv : ∀ k t, HasDerivAt (uVSeq k) (uVDerivSeq k t) t := fun k t ↦
    hasDerivAt_galerkinUV κ wEig (FSeq k) a (hϕ k) t
  have huV_cont : ∀ k, Continuous (uVSeq k) := fun k ↦
    continuous_iff_continuousAt.mpr fun t ↦ (huV_deriv k t).continuousAt
  have hu_eq_val : ∀ k t, ι (uVSeq k t) = uSeq k t := fun k t ↦
    galerkinU_eq_valueL b κ wEig hval (FSeq k) a (ϕSeq k) t
  have hu_cont : ∀ k, Continuous (uSeq k) := fun k ↦
    (ι.continuous.comp (huV_cont k)).congr fun t ↦ hu_eq_val k t
  have hdiff_all := fun m n ↦
    galerkin_diff_bounds b hκ wEig hval heig (FSeq m) (FSeq n) a a (hϕ m) (hϕ n) hT
  let C_uV : ℝ := 4 * (1 / 2 + 3 * T) + 4 * (1 / 2 + 3 * T ^ 2)
  have hcomb : ∀ {c₁ c₂ A B r : ℝ}, 0 ≤ c₁ → 0 ≤ c₂ → A ≤ 4 * r → B ≤ 4 * r →
      c₁ * A + c₂ * B ≤ (4 * c₁ + 4 * c₂) * r := fun hc₁ hc₂ hA hB ↦ by
    nlinarith [mul_le_mul_of_nonneg_left hA hc₁, mul_le_mul_of_nonneg_left hB hc₂]
  have huV_int_diff : ∀ N m n, N ≤ m → N ≤ n →
      ∫ τ in Ioo 0 T, ‖uVSeq m τ - uVSeq n τ‖ ^ 2 ≤ C_uV * ((1 / 2 : ℝ) ^ N) ^ 2 :=
    fun N m n hm hn ↦ ((hdiff_all m n).2.2).trans (hcomb (by positivity) (by positivity)
      (hu₀_diff N m n hm hn) (hf_diff N m n hm hn))
  obtain ⟨u, w, hu0, hu_cont, hu_unif, hw_val, hw_cont, hw_pt, hw_unif, hw_mem, hw_L2⟩ :=
    galerkin_limits_of_cauchy_data ι hT u₀ hu_cont huV_cont hu_eq_val
      (uniformCauchySeqOn_of_sq_le uSeq (Icc 0 T) (8 + 8 * T) fun N m n hm hn t ht ↦
        ((hdiff_all m n).1 t ht).trans (by
          simpa only [show 4 * (2 : ℝ) + 4 * (2 * T) = 8 + 8 * T by ring] using
            hcomb zero_le_two (by positivity : 0 ≤ 2 * T) (hu₀_diff N m n hm hn)
              (hf_diff N m n hm hn)))
      (fun k ↦ by simpa only [uSeq, galerkinU, modalDuhamel_zero_time] using hu₀_approx k)
      (fun t₀ ht₀ ↦ uniformCauchySeqOn_of_sq_le uVSeq (Icc t₀ T)
        (4 * (2 + t₀⁻¹) + 4 * (2 * T + 1)) fun N m n hm hn t ht ↦
          ((hdiff_all m n).2.1 t₀ ht₀ t ht).trans (hcomb (by have := ht₀.1; positivity)
            (by positivity) (hu₀_diff N m n hm hn) (hf_diff N m n hm hn)))
      ⟨C_uV, huV_int_diff⟩
  have hf_L2 := tendsto_integral_sq_of_le_pow_half hf_approx
  have hpde_k0 : ∀ k t (v : TauCeti.W1p0 volume Ω 2),
      ⟪ι (uVDerivSeq k t), ι v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uVSeq k t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ = ⟪fSeq k t, ι v⟫_ℝ :=
    fun k t v ↦ galerkin_weak_pde b κ wEig hval heig (FSeq k) a (ϕSeq k) t v
  have hpde_k : ∀ k t (v : TauCeti.W1p0 volume Ω 2),
      (ι.gelfandDual.comp ι) (uVDerivSeq k t) v +
        ⟪w1p0GradientL Ω (uVSeq k t), w1p0GradientL Ω v⟫_ℝ = ⟪fSeq k t, ι v⟫_ℝ := fun k t v ↦ by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
      w1p0GradientL_apply] using hpde_k0 k t v
  obtain ⟨U'Lim, hU'_mem, hweak_u, hpde_lim⟩ := assemble_weak_pde_and_deriv ι (w1p0GradientL Ω)
    hT hf hf_cont huV'_cont huV_deriv huV_cont hu_eq_val hu_cont hu_unif hw_pt hf_L2
    (fun _ m n _ _ τ ↦
      galerkin_u'_opNorm_sub_le b κ wEig hval heig (FSeq m) (FSeq n) a a (ϕSeq m) (ϕSeq n) τ)
    hf_diff C_uV huV_int_diff hpde_k
  have hpde_lim' : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : TauCeti.W1p0 volume Ω 2,
      U'Lim t v + ⟪TauCeti.W1p.gradient (w t : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ = ⟪f t, ι v⟫_ℝ := by
    simpa only [w1p0GradientL_apply] using hpde_lim
  have hev : IsWeakDirichletHeatEvolution Ω T f u :=
    (isWeakDirichletHeatEvolution_iff Ω T f u).2
      ⟨hT, hu_cont, hf, w, U'Lim, hw_mem,
        (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hw_val t (Ioo_subset_Ioc_self ht),
        hU'_mem, hweak_u, hpde_lim'⟩
  exact ⟨u, w, uVSeq, uVDerivSeq, fSeq, hev, hu0, hw_val, hw_cont, hf_cont, huV'_cont,
    huV_deriv, hpde_k0, hf_L2,
    hu_unif.congr (.of_forall fun k t _ ↦ (hu_eq_val k t).symm), hw_unif, hw_L2⟩

end SpectralGalerkin

/-! ### Existence, `(0, T]` smoothing, and smooth finite-mode approximation -/

section ExistenceSmoothingAndApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Existence of weak Dirichlet heat evolutions** on any bounded open set `Ω` for
`u₀ ∈ L²(Ω)` and `f ∈ L²((0, T); L²(Ω))`. -/
theorem exists_isWeakDirichletHeatEvolution {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {T : ℝ} (hT : 0 < T) (u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∃ u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)),
      IsWeakDirichletHeatEvolution Ω T f u ∧ u 0 = u₀ := by
  obtain ⟨u, _, _, _, _, hu, hu0, _⟩ := exists_spectralGalerkin_solution hΩ hT u₀ hf
  exact ⟨u, hu, hu0⟩

/-- **Instantaneous `W^{1,2}_0(\Omega)` lift:** on a bounded open set `Ω`, any weak Dirichlet
heat evolution takes values in the range of `TauCeti.W1p0.valueL` everywhere on `(0, T]`. -/
theorem valueL_dirichletHeatLift_eq_on_Ioc {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {T : ℝ} {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu : IsWeakDirichletHeatEvolution Ω T f u) :
    ∀ t ∈ Ioc 0 T, TauCeti.W1p0.valueL (dirichletHeatLift Ω u t) = u t := by
  rcases (isWeakDirichletHeatEvolution_iff Ω T f u).1 hu with ⟨hT, _, hf, _⟩
  obtain ⟨u₁, w, _, _, _, hu₁, hu₁0, hw_val, _⟩ := exists_spectralGalerkin_solution hΩ hT (u 0) hf
  exact fun t ht ↦ valueL_dirichletHeatLift_of_mem_range Ω ⟨w t, (hw_val t ht).trans
    (eqOn_of_isWeakDirichletHeatEvolution hu₁ hu hu₁0 (Ioc_subset_Icc_self ht))⟩

/-- **Instantaneous `(0, T]` continuity in `W^{1,2}_0(\Omega)`** for the canonical lift of
any weak Dirichlet heat evolution on a bounded open set `Ω`. -/
theorem continuousOn_dirichletHeatLift_Ioc {Ω : Opens E} (hΩ : IsBounded (Ω : Set E))
    {T : ℝ} {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu : IsWeakDirichletHeatEvolution Ω T f u) :
    ContinuousOn (dirichletHeatLift Ω u) (Ioc 0 T) := by
  rcases (isWeakDirichletHeatEvolution_iff Ω T f u).1 hu with ⟨hT, _, hf, _⟩
  obtain ⟨u₁, w, _, _, _, hu₁, hu₁0, hw_val, hw_cont, _⟩ :=
    exists_spectralGalerkin_solution hΩ hT (u 0) hf
  exact hw_cont.congr fun t ht ↦ dirichletHeatLift_eq_of_valueL_eq Ω ((hw_val t ht).trans
    (eqOn_of_isWeakDirichletHeatEvolution hu₁ hu hu₁0 (Ioc_subset_Icc_self ht)))

/-- **Smooth finite-mode Galerkin approximation** of any weak Dirichlet heat evolution on a
bounded open set `Ω`: smooth-in-time finite eigenmode trajectories approximate `f` in
`L²((0, T); L²(Ω))`, `u` uniformly on `[0, T]` in `L²(Ω)`, and `dirichletHeatLift Ω u` both
uniformly on `[t₀, T]` for every `t₀ ∈ (0, T]` and in `L²((0, T); W^{1,2}_0(Ω))`. -/
theorem exists_smoothMode_approx_of_isWeakDirichletHeatEvolution {Ω : Opens E}
    (hΩ : IsBounded (Ω : Set E)) {T : ℝ} {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu : IsWeakDirichletHeatEvolution Ω T f u) :
    ∃ (uVSeq uVDerivSeq : ℕ → ℝ → TauCeti.W1p0 volume Ω 2)
      (fSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))),
      (∀ k, Continuous (fSeq k)) ∧ (∀ k, Continuous (uVDerivSeq k)) ∧
      (∀ k t, HasDerivAt (uVSeq k) (uVDerivSeq k t) t) ∧
      (∀ k t (v : TauCeti.W1p0 volume Ω 2),
        ⟪TauCeti.W1p0.valueL (uVDerivSeq k t), TauCeti.W1p0.valueL v⟫_ℝ +
          ⟪TauCeti.W1p.gradient (uVSeq k t : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
          ⟪fSeq k t, TauCeti.W1p0.valueL v⟫_ℝ) ∧
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun k t ↦ TauCeti.W1p0.valueL (uVSeq k t)) u atTop (Icc 0 T) ∧
      (∀ t₀ ∈ Ioc 0 T, TendstoUniformlyOn uVSeq (dirichletHeatLift Ω u) atTop (Icc t₀ T)) ∧
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ‖uVSeq k t - dirichletHeatLift Ω u t‖ ^ 2)
        atTop (𝓝 0) := by
  rcases (isWeakDirichletHeatEvolution_iff Ω T f u).1 hu with ⟨hT, _, hf, _⟩
  obtain ⟨u₁, w, uVSeq, uVDerivSeq, fSeq, hu₁, hu₁0, hw_val, _, hf_cont, huV'_cont, huV_deriv,
      hpde_k, hf_L2, hu_unif, hw_unif, hw_L2⟩ := exists_spectralGalerkin_solution hΩ hT (u 0) hf
  have heq : EqOn u₁ u (Icc 0 T) := eqOn_of_isWeakDirichletHeatEvolution hu₁ hu hu₁0
  have hw_eq : EqOn w (dirichletHeatLift Ω u) (Ioc 0 T) := fun t ht ↦
    (dirichletHeatLift_eq_of_valueL_eq Ω ((hw_val t ht).trans (heq (Ioc_subset_Icc_self ht)))).symm
  refine ⟨uVSeq, uVDerivSeq, fSeq, hf_cont, huV'_cont, huV_deriv, hpde_k, hf_L2,
    hu_unif.congr_right heq, fun t₀ ht₀ ↦
      (hw_unif t₀ ht₀).congr_right (hw_eq.mono
        (show Icc t₀ T ⊆ Ioc 0 T from fun t ht ↦ ⟨ht₀.1.trans_le ht.1, ht.2⟩)),
    hw_L2.congr fun k ↦ integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
      fun t ht ↦ by rw [hw_eq (Ioo_subset_Ioc_self ht)])⟩

end ExistenceSmoothingAndApproximation

end MeasureTheory

end
