module

public import PaperLib.Analysis.Complex.HyperbolicDomain.Density
public import PaperLib.Analysis.HarmonicMapping.Lewy
public import PaperLib.Analysis.HarmonicMapping.Quasiconformal
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import PaperLib.Analysis.Complex.SchwarzianZero
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.PreSchwarzian

/-!
# Pre-Schwarzian and Schwarzian Derivatives of Planar Harmonic Mappings

This module develops the harmonic pre-Schwarzian `Complex.harmonicPreSchwarzian`
($P_f = \partial_z J_f / J_f$) and harmonic Schwarzian `Complex.harmonicSchwarzian`
($S_f = \partial_z P_f - P_f^2 / 2$) of locally univalent planar harmonic mappings `f : ℂ → ℂ`,
including germ invariance, conjugation invariance, decomposed formulas in terms of $h$ and
$\omega$, holomorphic reduction, nondegenerate real-linear postcomposition invariance, the
holomorphic precomposition chain rules, the harmonic Schwarzian norm
`Complex.harmonicSchwarzianNorm`, the harmonic inner radius `Complex.harmonicInnerRadius`, and
the two canonical open conjectures.

## Main declarations

* `Complex.harmonicPreSchwarzian`, `Complex.harmonicSchwarzian`: harmonic pre-Schwarzian and
  Schwarzian derivatives, with `_def`, `_apply`, germ invariance, and conjugation invariance.
* `Complex.harmonicPreSchwarzian_add_conj_eq`, `Complex.harmonicSchwarzian_add_conj_eq`,
  `Complex.harmonicPreSchwarzian_eq_of_eqOn_add_conj`,
  `Complex.harmonicSchwarzian_eq_of_eqOn_add_conj`: decomposed formulas via $h$ and $\omega$.
* `Complex.harmonicPreSchwarzian_of_analyticAt`, `Complex.harmonicSchwarzian_of_analyticAt`:
  holomorphic reduction to `logDeriv (deriv f)` and `TauCeti.schwarzian f`.
* `Complex.harmonicPreSchwarzian_planarRealLinear_comp`,
  `Complex.harmonicSchwarzian_planarRealLinear_comp`,
  `Complex.harmonicPreSchwarzian_add_const_mul_conj`,
  `Complex.harmonicSchwarzian_add_const_mul_conj`,
  `Complex.harmonicPreSchwarzian_comp_analyticAt`, `Complex.harmonicSchwarzian_comp_analyticAt`:
  real-linear postcomposition invariance and holomorphic precomposition chain rules.
* `Complex.harmonicSchwarzianNorm`, `Complex.harmonicInnerRadius`,
  `Complex.harmonicInnerRadius_congr_moebius`, `Complex.harmonicInnerRadius_le_innerRadius`,
  `Complex.harmonicInnerRadius_ball_zero_one_le_two`: harmonic Schwarzian norm and inner radius.
* `Complex.HarmonicInnerRadiusBallEqThreeHalvesConjecture`,
  `Complex.HarmonicSchwarzianHomeomorphExtensionConjecture`,
  `Complex.injOn_of_harmonicSchwarzianHomeomorphExtensionConjecture`: open conjectures and
  non-vacuity witnesses.

## References

* Iason Efraimidis, Rodrigo Hernández, *Harmonic mappings, univalence criteria and a theorem of
  Lehtinen*, arXiv:2604.00269 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Section 1: Private Wirtinger Calculus and Regularity Helpers -/

private lemma planarWirtingerDeriv_sub' {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDeriv (fun w ↦ f₁ w - f₂ w) z =
      planarWirtingerDeriv f₁ z - planarWirtingerDeriv f₂ z := by
  change TauCeti.wirtingerDeriv (f₁ - f₂) z 1 = _
  rw [TauCeti.wirtingerDeriv_sub h₁ h₂, sub_apply]
  rfl

private lemma planarWirtingerDeriv_const_mul' (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ c * f w) z = c * planarWirtingerDeriv f z := by
  by_cases hc : c = 0
  · subst hc
    simp
  · let e : ℂ ≃L[ℝ] ℂ :=
      { toFun := fun w ↦ c * w
        map_add' := fun _ _ ↦ mul_add c _ _
        map_smul' := fun r w ↦ by simp only [Complex.real_smul, RingHom.id_apply]; ring
        invFun := fun w ↦ c⁻¹ * w
        left_inv := fun w ↦ inv_mul_cancel_left₀ hc w
        right_inv := fun w ↦ mul_inv_cancel_left₀ hc w
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hf_iff : DifferentiableAt ℝ (fun w ↦ c * f w) z ↔ DifferentiableAt ℝ f z := by
      refine ⟨fun h ↦ ?_, fun h ↦ e.differentiableAt.comp z h⟩
      have hcomp : f = e.symm ∘ (fun w ↦ c * f w) := by
        ext w; exact (e.symm_apply_apply (f w)).symm
      rw [hcomp]
      exact e.symm.differentiableAt.comp z h
    by_cases hf : DifferentiableAt ℝ f z
    · have hfd : fderiv ℝ (fun w ↦ c * f w) z = c • fderiv ℝ f z := by
        have hcomp : (fun w ↦ c * f w) = e.toContinuousLinearMap ∘ f := rfl
        rw [hcomp, fderiv_comp z e.toContinuousLinearMap.differentiableAt hf,
          e.toContinuousLinearMap.fderiv]
        ext v
        simp [e]
      rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hfd]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · have hnf : ¬ DifferentiableAt ℝ (fun w ↦ c * f w) z := fun h ↦ hf (hf_iff.mp h)
      rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
        fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnf]
      simp

private lemma planarWirtingerDeriv_mul' {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    planarWirtingerDeriv (fun w ↦ f₁ w * f₂ w) z =
      planarWirtingerDeriv f₁ z * f₂ z + f₁ z * planarWirtingerDeriv f₂ z := by
  have h := TauCeti.wirtingerDeriv_smul_apply h₁ h₂ (1 : ℂ)
  simp only [smul_eq_mul] at h
  rw [planarWirtingerDeriv_apply, h, ← planarWirtingerDeriv_apply, ← planarWirtingerDeriv_apply]
  ring

private lemma planarWirtingerDeriv_div' {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) (hf₂ : f₂ z ≠ 0) :
    planarWirtingerDeriv (fun w ↦ f₁ w / f₂ w) z =
      (planarWirtingerDeriv f₁ z * f₂ z - f₁ z * planarWirtingerDeriv f₂ z) / f₂ z ^ 2 := by
  have hinv_diff : DifferentiableAt ℝ (fun w ↦ (f₂ w)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) hf₂).restrictScalars ℝ).comp z h₂
  have hinv_w : planarWirtingerDeriv (fun w ↦ (f₂ w)⁻¹) z =
      -(f₂ z ^ 2)⁻¹ * planarWirtingerDeriv f₂ z := by
    have hcomp : (fun w ↦ (f₂ w)⁻¹) = (Inv.inv : ℂ → ℂ) ∘ f₂ := rfl
    rw [hcomp,
      planarWirtingerDeriv_comp_of_differentiableAt_left (differentiableAt_inv (𝕜 := ℂ) hf₂) h₂,
      (hasDerivAt_inv hf₂).deriv]
  have hdiv_eq : (fun w ↦ f₁ w / f₂ w) = fun w ↦ f₁ w * (f₂ w)⁻¹ := by
    ext w; exact div_eq_mul_inv _ _
  rw [hdiv_eq, planarWirtingerDeriv_mul' h₁ hinv_diff, hinv_w]
  field_simp [hf₂]
  ring

private lemma planarWirtingerDeriv_conj_comp' (g : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDeriv (fun w ↦ conj (g w)) z = conj (planarWirtingerDerivBar g z) := by
  have hconj_diff : DifferentiableAt ℝ (conj : ℂ → ℂ) (g z) := conjCLE.differentiableAt
  have hdiff_iff : DifferentiableAt ℝ (fun w ↦ conj (g w)) z ↔ DifferentiableAt ℝ g z := by
    refine ⟨fun h ↦ ?_, fun h ↦ hconj_diff.comp z h⟩
    have heq : g = fun w ↦ conj (conj (g w)) := by ext w; simp
    rw [heq]
    exact (conjCLE.differentiableAt : DifferentiableAt ℝ (conj : ℂ → ℂ) _).comp z h
  by_cases hg : DifferentiableAt ℝ g z
  · have hcomp : (fun w ↦ conj (g w)) = (conj : ℂ → ℂ) ∘ g := rfl
    rw [hcomp, planarWirtingerDeriv_comp hconj_diff hg,
      planarWirtingerDeriv_conj, planarWirtingerDerivBar_conj, zero_mul, one_mul, zero_add]
  · have hng : ¬ DifferentiableAt ℝ (fun w ↦ conj (g w)) z := fun h ↦ hg (hdiff_iff.mp h)
    rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
      fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hng]
    simp

private lemma planarWirtingerDerivBar_conj_comp' (g : ℂ → ℂ) (z : ℂ) :
    planarWirtingerDerivBar (fun w ↦ conj (g w)) z = conj (planarWirtingerDeriv g z) := by
  have h := congrArg conj (planarWirtingerDeriv_conj_comp' (fun w ↦ conj (g w)) z)
  simp only [conj_conj] at h
  exact h.symm

private lemma planarWirtingerDeriv_conj_of_differentiableAt {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) :
    planarWirtingerDeriv (fun w ↦ conj (g w)) z = 0 := by
  rw [planarWirtingerDeriv_conj_comp', planarWirtingerDerivBar_of_differentiableAt hg, map_zero]

private lemma contDiffAt_planarWirtingerDeriv {f : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (planarWirtingerDeriv f) z := by
  have h (v : ℂ) : ContDiffAt ℝ m (fun w ↦ fderiv ℝ f w v) z :=
    (hf.fderiv_right hmn).clm_apply contDiffAt_const
  have heq : planarWirtingerDeriv f =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 - I * fderiv ℝ f w I) :=
    funext (planarWirtingerDeriv_eq_fderiv f)
  rw [heq]
  exact contDiffAt_const.mul ((h 1).sub (contDiffAt_const.mul (h I)))

private lemma contDiffAt_planarWirtingerDerivBar {f : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (planarWirtingerDerivBar f) z := by
  have h (v : ℂ) : ContDiffAt ℝ m (fun w ↦ fderiv ℝ f w v) z :=
    (hf.fderiv_right hmn).clm_apply contDiffAt_const
  have heq : planarWirtingerDerivBar f =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + I * fderiv ℝ f w I) :=
    funext (planarWirtingerDerivBar_eq_fderiv f)
  rw [heq]
  exact contDiffAt_const.mul ((h 1).add (contDiffAt_const.mul (h I)))

private lemma contDiffAt_ofReal_complexJacobian {f : ℂ → ℂ} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun w ↦ (complexJacobian f w : ℂ)) z := by
  have h1 := contDiffAt_planarWirtingerDeriv hf hmn
  have h2 := contDiffAt_planarWirtingerDerivBar hf hmn
  have hc1 := conjCLE.contDiff.contDiffAt.comp z h1
  have hc2 := conjCLE.contDiff.contDiffAt.comp z h2
  have heq : (fun w ↦ (complexJacobian f w : ℂ)) =
      fun w ↦ planarWirtingerDeriv f w * conj (planarWirtingerDeriv f w) -
        planarWirtingerDerivBar f w * conj (planarWirtingerDerivBar f w) := by
    ext w
    rw [complexJacobian_apply, Complex.ofReal_sub, Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rw [heq]
  exact (h1.mul hc1).sub (h2.mul hc2)

private lemma differentiableAt_ofReal_complexJacobian_of_harmonicAt {f : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f z) :
    DifferentiableAt ℝ (fun w ↦ (complexJacobian f w : ℂ)) z :=
  (contDiffAt_ofReal_complexJacobian hf.1 (by norm_num)).differentiableAt one_ne_zero

private lemma contDiffAt_three_of_harmonicAt {f : ℂ → ℂ} {z : ℂ} (hf : HarmonicAt f z) :
    ContDiffAt ℝ 3 f z := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt f) z hf
  obtain ⟨h, g, hh, hg, _, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hball
  have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds z hR) hfg
  have h1 : ContDiffAt ℝ 3 h z :=
    ((hh z (mem_ball_self hR)).contDiffAt.restrict_scalars ℝ).of_le le_top
  have h2 : ContDiffAt ℝ 3 (fun w ↦ conj (g w)) z :=
    conjCLE.contDiff.contDiffAt.comp z
      (((hg z (mem_ball_self hR)).contDiffAt.restrict_scalars ℝ).of_le le_top)
  exact (h1.add h2).congr_of_eventuallyEq hev

/-! ### Section 2: Harmonic Pre-Schwarzian, Harmonic Schwarzian, and Germ Invariance -/

section Definitions

/-- The **harmonic pre-Schwarzian derivative** $P_f(z) = \partial_z J_f(z) / J_f(z)$ of a planar
mapping `f : ℂ → ℂ` at `z ∈ ℂ`, totalized to `0` when `complexJacobian f z = 0`. -/
noncomputable def harmonicPreSchwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  planarWirtingerDeriv (fun w ↦ (complexJacobian f w : ℂ)) z / (complexJacobian f z : ℂ)

/-- Function-level unfolding of `Complex.harmonicPreSchwarzian`. -/
lemma harmonicPreSchwarzian_def (f : ℂ → ℂ) :
    harmonicPreSchwarzian f =
      fun z ↦ planarWirtingerDeriv (fun w ↦ (complexJacobian f w : ℂ)) z /
        (complexJacobian f z : ℂ) := by rfl

/-- Pointwise evaluation of `Complex.harmonicPreSchwarzian`. -/
@[grind =]
lemma harmonicPreSchwarzian_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicPreSchwarzian f z =
      planarWirtingerDeriv (fun w ↦ (complexJacobian f w : ℂ)) z /
        (complexJacobian f z : ℂ) := by rfl

/-- By totalization, `harmonicPreSchwarzian f z = 0` whenever `complexJacobian f z = 0`. -/
theorem harmonicPreSchwarzian_of_complexJacobian_eq_zero {f : ℂ → ℂ} {z : ℂ}
    (hJ : complexJacobian f z = 0) :
    harmonicPreSchwarzian f z = 0 := by
  simp [harmonicPreSchwarzian_apply, hJ]

/-- The **harmonic Schwarzian derivative** $S_f(z) = \partial_z P_f(z) - P_f(z)^2 / 2$ of a planar
mapping `f : ℂ → ℂ` at `z ∈ ℂ`. -/
noncomputable def harmonicSchwarzian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  planarWirtingerDeriv (harmonicPreSchwarzian f) z - harmonicPreSchwarzian f z ^ 2 / 2

/-- Function-level unfolding of `Complex.harmonicSchwarzian`. -/
lemma harmonicSchwarzian_def (f : ℂ → ℂ) :
    harmonicSchwarzian f =
      fun z ↦ planarWirtingerDeriv (harmonicPreSchwarzian f) z -
        harmonicPreSchwarzian f z ^ 2 / 2 := by rfl

/-- Pointwise evaluation of `Complex.harmonicSchwarzian`. -/
@[grind =]
lemma harmonicSchwarzian_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicSchwarzian f z =
      planarWirtingerDeriv (harmonicPreSchwarzian f) z - harmonicPreSchwarzian f z ^ 2 / 2 := by
  rfl

/-- Congruence of `Complex.harmonicPreSchwarzian` under germ equality. -/
theorem harmonicPreSchwarzian_congr {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    harmonicPreSchwarzian f₁ z = harmonicPreSchwarzian f₂ z := by
  have hJ_ev : (fun w ↦ (complexJacobian f₁ w : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (complexJacobian f₂ w : ℂ) := by
    filter_upwards [h.eventually_nhds] with w hw
    have hw' : f₁ =ᶠ[𝓝 w] f₂ := hw
    rw [complexJacobian_apply, complexJacobian_apply, hw'.planarWirtingerDeriv,
      hw'.planarWirtingerDerivBar]
  rw [harmonicPreSchwarzian_apply, harmonicPreSchwarzian_apply, hJ_ev.planarWirtingerDeriv,
    hJ_ev.eq_of_nhds]

/-- Congruence of `Complex.harmonicSchwarzian` under germ equality. -/
theorem harmonicSchwarzian_congr {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    harmonicSchwarzian f₁ z = harmonicSchwarzian f₂ z := by
  have hP_ev : harmonicPreSchwarzian f₁ =ᶠ[𝓝 z] harmonicPreSchwarzian f₂ := by
    filter_upwards [h.eventually_nhds] with w hw
    exact harmonicPreSchwarzian_congr hw
  rw [harmonicSchwarzian_apply, harmonicSchwarzian_apply, hP_ev.planarWirtingerDeriv,
    harmonicPreSchwarzian_congr h]

/-- The harmonic pre-Schwarzian of a constant function vanishes everywhere. -/
@[simp]
theorem harmonicPreSchwarzian_const (c z : ℂ) :
    harmonicPreSchwarzian (fun _ : ℂ ↦ c) z = 0 := by
  have hJ : (fun w : ℂ ↦ (complexJacobian (fun _ : ℂ ↦ c) w : ℂ)) = 0 := by
    ext w; simp [complexJacobian_apply]
  simp [harmonicPreSchwarzian_apply, hJ]

/-- The harmonic Schwarzian of a constant function vanishes everywhere. -/
@[simp]
theorem harmonicSchwarzian_const (c z : ℂ) :
    harmonicSchwarzian (fun _ : ℂ ↦ c) z = 0 := by
  have hP : harmonicPreSchwarzian (fun _ : ℂ ↦ c) = 0 := by
    ext w; exact harmonicPreSchwarzian_const c w
  simp [harmonicSchwarzian_apply, hP]

/-- The harmonic pre-Schwarzian of the identity map vanishes everywhere. -/
@[simp]
theorem harmonicPreSchwarzian_id (z : ℂ) : harmonicPreSchwarzian id z = 0 := by
  have hJ : (fun w : ℂ ↦ (complexJacobian id w : ℂ)) = fun _ ↦ (1 : ℂ) := by
    ext w; simp [complexJacobian_apply]
  rw [harmonicPreSchwarzian_apply, hJ, planarWirtingerDeriv_const, zero_div]

/-- The harmonic Schwarzian of the identity map vanishes everywhere. -/
@[simp]
theorem harmonicSchwarzian_id (z : ℂ) : harmonicSchwarzian id z = 0 := by
  have hP : harmonicPreSchwarzian id = 0 := funext harmonicPreSchwarzian_id
  simp [harmonicSchwarzian_apply, hP]

/-- Complex conjugation reverses the sign of `complexJacobian` everywhere. -/
theorem complexJacobian_conj_comp (f : ℂ → ℂ) (z : ℂ) :
    complexJacobian (fun w ↦ conj (f w)) z = -complexJacobian f z := by
  rw [complexJacobian_apply, complexJacobian_apply, planarWirtingerDeriv_conj_comp',
    planarWirtingerDerivBar_conj_comp', norm_conj, norm_conj]
  ring

/-- Postcomposing with complex conjugation leaves `harmonicPreSchwarzian` invariant everywhere. -/
theorem harmonicPreSchwarzian_conj_comp (f : ℂ → ℂ) (z : ℂ) :
    harmonicPreSchwarzian (fun w ↦ conj (f w)) z = harmonicPreSchwarzian f z := by
  have hJ : (fun w ↦ (complexJacobian (fun u ↦ conj (f u)) w : ℂ)) =
      fun w ↦ (-1 : ℂ) * (complexJacobian f w : ℂ) := by
    ext w
    rw [complexJacobian_conj_comp]
    push_cast
    ring
  rw [harmonicPreSchwarzian_apply, harmonicPreSchwarzian_apply, hJ,
    planarWirtingerDeriv_const_mul', complexJacobian_conj_comp, Complex.ofReal_neg,
    neg_one_mul, div_neg, neg_div, neg_neg]

/-- Postcomposing with complex conjugation leaves `harmonicSchwarzian` invariant everywhere. -/
theorem harmonicSchwarzian_conj_comp (f : ℂ → ℂ) (z : ℂ) :
    harmonicSchwarzian (fun w ↦ conj (f w)) z = harmonicSchwarzian f z := by
  have hP : harmonicPreSchwarzian (fun w ↦ conj (f w)) = harmonicPreSchwarzian f :=
    funext (harmonicPreSchwarzian_conj_comp f)
  rw [harmonicSchwarzian_apply, harmonicSchwarzian_apply, hP]

/-- The harmonic pre-Schwarzian of `conj` vanishes everywhere. -/
@[simp]
theorem harmonicPreSchwarzian_conj (z : ℂ) : harmonicPreSchwarzian conj z = 0 := by
  simpa using (harmonicPreSchwarzian_conj_comp id z).trans (harmonicPreSchwarzian_id z)

/-- The harmonic Schwarzian of `conj` vanishes everywhere. -/
@[simp]
theorem harmonicSchwarzian_conj (z : ℂ) : harmonicSchwarzian conj z = 0 := by
  simpa using (harmonicSchwarzian_conj_comp id z).trans (harmonicSchwarzian_id z)

/-- Subtracting a constant leaves `harmonicPreSchwarzian` unchanged everywhere. -/
theorem harmonicPreSchwarzian_sub_const (f : ℂ → ℂ) (c z : ℂ) :
    harmonicPreSchwarzian (fun w ↦ f w - c) z = harmonicPreSchwarzian f z := by
  have hJ : (fun w ↦ (complexJacobian (fun u ↦ f u - c) w : ℂ)) =
      fun w ↦ (complexJacobian f w : ℂ) := by
    ext w; rw [complexJacobian_sub_const]
  rw [harmonicPreSchwarzian_apply, harmonicPreSchwarzian_apply, hJ, complexJacobian_sub_const]

/-- Subtracting a constant leaves `harmonicSchwarzian` unchanged everywhere. -/
theorem harmonicSchwarzian_sub_const (f : ℂ → ℂ) (c z : ℂ) :
    harmonicSchwarzian (fun w ↦ f w - c) z = harmonicSchwarzian f z := by
  have hP : harmonicPreSchwarzian (fun w ↦ f w - c) = harmonicPreSchwarzian f :=
    funext (harmonicPreSchwarzian_sub_const f c)
  rw [harmonicSchwarzian_apply, harmonicSchwarzian_apply, hP]

/-- Adding a constant leaves `harmonicPreSchwarzian` unchanged everywhere. -/
theorem harmonicPreSchwarzian_add_const (f : ℂ → ℂ) (c z : ℂ) :
    harmonicPreSchwarzian (fun w ↦ f w + c) z = harmonicPreSchwarzian f z := by
  simpa [sub_neg_eq_add] using harmonicPreSchwarzian_sub_const f (-c) z

/-- Adding a constant leaves `harmonicSchwarzian` unchanged everywhere. -/
theorem harmonicSchwarzian_add_const (f : ℂ → ℂ) (c z : ℂ) :
    harmonicSchwarzian (fun w ↦ f w + c) z = harmonicSchwarzian f z := by
  simpa [sub_neg_eq_add] using harmonicSchwarzian_sub_const f (-c) z

/-- Postcomposition with complex conjugation preserves `HarmonicAt`. -/
theorem harmonicAt_conj_comp_iff {f : ℂ → ℂ} {z : ℂ} :
    HarmonicAt (fun w ↦ conj (f w)) z ↔ HarmonicAt f z :=
  harmonicAt_comp_CLE_iff conjCLE

/-- Precomposing a harmonic mapping with a complex-analytic map preserves `HarmonicAt`. -/
theorem harmonicAt_complex_comp_analyticAt {f φ : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f (φ z)) (hφ : AnalyticAt ℂ φ z) :
    HarmonicAt (f ∘ φ) z := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt f) (φ z) hf
  obtain ⟨h, g, hh, hg, _, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hball
  have hev : f ∘ φ =ᶠ[𝓝 z] fun w ↦ (h ∘ φ) w + conj ((g ∘ φ) w) := by
    filter_upwards [hφ.continuousAt.preimage_mem_nhds (ball_mem_nhds (φ z) hR)] with w hw
    exact hfg (φ w) hw
  have hharm : HarmonicAt (fun w ↦ (h ∘ φ) w + conj ((g ∘ φ) w)) z :=
    ((hh (φ z) (mem_ball_self hR)).comp hφ).harmonicAt.add
      ((hg (φ z) (mem_ball_self hR)).comp hφ).harmonicAt_conj
  exact (harmonicAt_congr_nhds hev).mpr hharm

/-- Precomposing a harmonic mapping on `Ω₂` with a holomorphic map `φ : Ω₁ → Ω₂` preserves
`HarmonicOnNhd`. -/
theorem harmonicOnNhd_complex_comp_differentiableOn {f φ : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsOpen Ω₁) (hf : HarmonicOnNhd f Ω₂) (hφ : DifferentiableOn ℂ φ Ω₁)
    (hmaps : MapsTo φ Ω₁ Ω₂) :
    HarmonicOnNhd (f ∘ φ) Ω₁ := fun z hz ↦
  harmonicAt_complex_comp_analyticAt (hf (φ z) (hmaps hz)) (hφ.analyticAt (hΩ₁.mem_nhds hz))

/-- Under holomorphic precomposition, the complex Jacobian multiplies by `‖deriv φ z‖ ^ 2`. -/
theorem complexJacobian_comp_differentiableAt {f φ : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (φ z)) (hφ : DifferentiableAt ℂ φ z) :
    complexJacobian (f ∘ φ) z = ‖deriv φ z‖ ^ 2 * complexJacobian f (φ z) := by
  have h1 : planarWirtingerDeriv (f ∘ φ) z = planarWirtingerDeriv f (φ z) * deriv φ z := by
    rw [planarWirtingerDeriv_comp hf (hφ.restrictScalars ℝ),
      planarWirtingerDeriv_of_differentiableAt hφ,
      planarWirtingerDerivBar_of_differentiableAt hφ, map_zero, mul_zero, add_zero]
  have h2 : planarWirtingerDerivBar (f ∘ φ) z =
      planarWirtingerDerivBar f (φ z) * conj (deriv φ z) := by
    rw [planarWirtingerDerivBar_comp hf (hφ.restrictScalars ℝ),
      planarWirtingerDeriv_of_differentiableAt hφ,
      planarWirtingerDerivBar_of_differentiableAt hφ, mul_zero, zero_add]
  rw [complexJacobian_apply, h1, h2, norm_mul, norm_mul, norm_conj, complexJacobian_apply]
  ring

/-- Precomposing a locally univalent harmonic mapping with a locally conformal holomorphic map
preserves `IsLocallyUnivalentAt`. -/
theorem isLocallyUnivalentAt_comp_analyticAt {f φ : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f (φ z)) (hloc : IsLocallyUnivalentAt f (φ z))
    (hφ : AnalyticAt ℂ φ z) (hdφ : deriv φ z ≠ 0) :
    IsLocallyUnivalentAt (f ∘ φ) z := by
  have hcomp_harm : HarmonicAt (f ∘ φ) z := harmonicAt_complex_comp_analyticAt hf hφ
  rw [isLocallyUnivalentAt_iff_complexJacobian_ne_zero hcomp_harm,
    complexJacobian_comp_differentiableAt (hf.1.differentiableAt two_ne_zero) hφ.differentiableAt]
  have hJ : complexJacobian f (φ z) ≠ 0 :=
    (isLocallyUnivalentAt_iff_complexJacobian_ne_zero hf).mp hloc
  exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hdφ)) hJ

/-- Precomposing a locally univalent harmonic mapping on `Ω₂` with a locally conformal holomorphic
map `φ : Ω₁ → Ω₂` preserves `IsLocallyUnivalentOn`. -/
theorem isLocallyUnivalentOn_comp_differentiableOn {f φ : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsOpen Ω₁) (hf : HarmonicOnNhd f Ω₂) (hloc : IsLocallyUnivalentOn f Ω₂)
    (hφ : DifferentiableOn ℂ φ Ω₁) (hmaps : MapsTo φ Ω₁ Ω₂)
    (hdφ : ∀ z ∈ Ω₁, deriv φ z ≠ 0) :
    IsLocallyUnivalentOn (f ∘ φ) Ω₁ := fun z hz ↦
  isLocallyUnivalentAt_comp_analyticAt (hf (φ z) (hmaps hz)) (hloc (φ z) (hmaps hz))
    (hφ.analyticAt (hΩ₁.mem_nhds hz)) (hdφ z hz)

end Definitions

/-! ### Section 3: Decomposed Formulas and Holomorphic Reduction -/

section DecomposedFormulas

private lemma ofReal_one_sub_norm_sq_eq (w : ℂ) :
    ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) = 1 - w * conj w := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma one_sub_norm_sq_cast_ne_zero {w : ℂ} (hw : ‖w‖ ≠ 1) :
    (1 - (‖w‖ : ℂ) ^ 2) ≠ 0 := by
  have hreal : (1 : ℝ) - ‖w‖ ^ 2 ≠ 0 := fun h ↦ by
    have hsq : ‖w‖ ^ 2 = 1 ^ 2 := by linarith
    exact hw ((sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp hsq)
  have hcast : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hreal
  simpa using hcast

private lemma analyticAt_deriv_div_deriv {h g : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z) (hdh : deriv h z ≠ 0) :
    AnalyticAt ℂ (fun w ↦ deriv g w / deriv h w) z :=
  hg.deriv.div hh.deriv hdh

private lemma harmonicPreSchwarzian_add_conj_aux {h g : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (hdh : deriv h z ≠ 0) (hω : ‖deriv g z / deriv h z‖ ≠ 1) :
    let ω : ℂ → ℂ := fun w ↦ deriv g w / deriv h w
    harmonicPreSchwarzian (fun w ↦ h w + conj (g w)) z =
      logDeriv (deriv h) z - conj (ω z) * deriv ω z / (1 - (‖ω z‖ : ℂ) ^ 2) := by
  intro ω
  have hω_an : AnalyticAt ℂ ω z := analyticAt_deriv_div_deriv hh hg hdh
  have hev_dg : deriv g =ᶠ[𝓝 z] fun w ↦ ω w * deriv h w := by
    filter_upwards [hh.deriv.continuousAt.eventually_ne hdh] with w hw
    simp [ω, div_mul_cancel₀ _ hw]
  have hd2g : deriv (deriv g) z = deriv ω z * deriv h z + ω z * deriv (deriv h) z := by
    rw [hev_dg.deriv_eq]
    exact (hω_an.differentiableAt.hasDerivAt.mul hh.deriv.differentiableAt.hasDerivAt).deriv
  have hJ_ev : (fun w ↦ (complexJacobian (fun u ↦ h u + conj (g u)) w : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ deriv h w * conj (deriv h w) - deriv g w * conj (deriv g w) := by
    filter_upwards [hh.eventually_analyticAt, hg.eventually_analyticAt] with w hhw hgw
    rw [complexJacobian_add_conj hhw.differentiableAt hgw.differentiableAt, Complex.ofReal_sub,
      Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hdh_diff : DifferentiableAt ℝ (deriv h) z := hh.deriv.differentiableAt.restrictScalars ℝ
  have hdg_diff : DifferentiableAt ℝ (deriv g) z := hg.deriv.differentiableAt.restrictScalars ℝ
  have hcdh_diff : DifferentiableAt ℝ (fun w ↦ conj (deriv h w)) z :=
    conjCLE.differentiableAt.comp z hdh_diff
  have hcdg_diff : DifferentiableAt ℝ (fun w ↦ conj (deriv g w)) z :=
    conjCLE.differentiableAt.comp z hdg_diff
  have hnum : planarWirtingerDeriv
      (fun w ↦ (complexJacobian (fun u ↦ h u + conj (g u)) w : ℂ)) z =
      deriv (deriv h) z * conj (deriv h z) - deriv (deriv g) z * conj (deriv g z) := by
    rw [hJ_ev.planarWirtingerDeriv,
      planarWirtingerDeriv_sub' (hdh_diff.fun_mul hcdh_diff) (hdg_diff.fun_mul hcdg_diff),
      planarWirtingerDeriv_mul' hdh_diff hcdh_diff,
      planarWirtingerDeriv_mul' hdg_diff hcdg_diff,
      planarWirtingerDeriv_of_differentiableAt hh.deriv.differentiableAt,
      planarWirtingerDeriv_of_differentiableAt hg.deriv.differentiableAt,
      planarWirtingerDeriv_conj_of_differentiableAt hh.deriv.differentiableAt,
      planarWirtingerDeriv_conj_of_differentiableAt hg.deriv.differentiableAt]
    ring
  have hden_eq : (complexJacobian (fun u ↦ h u + conj (g u)) z : ℂ) =
      deriv h z * conj (deriv h z) - deriv g z * conj (deriv g z) := hJ_ev.eq_of_nhds
  have hdg_eq : deriv g z = ω z * deriv h z := by simp [ω, div_mul_cancel₀ _ hdh]
  have hcdh_ne : conj (deriv h z) ≠ 0 := star_ne_zero.mpr hdh
  have h1ω_ne : (1 - (‖ω z‖ : ℂ) ^ 2) ≠ 0 := one_sub_norm_sq_cast_ne_zero hω
  have h1ω_conj : (1 - (‖ω z‖ : ℂ) ^ 2) = 1 - ω z * conj (ω z) := by
    rw [← ofReal_one_sub_norm_sq_eq (ω z)]
    push_cast
    rfl
  rw [harmonicPreSchwarzian_apply, hnum, hden_eq, hd2g, hdg_eq, logDeriv_apply, h1ω_conj]
  have hden_prod : deriv h z * conj (deriv h z) -
      ω z * deriv h z * conj (ω z * deriv h z) =
      deriv h z * conj (deriv h z) * (1 - ω z * conj (ω z)) := by
    simp only [map_mul]; ring
  rw [hden_prod]
  have h1ω_ne' : 1 - ω z * conj (ω z) ≠ 0 := h1ω_conj ▸ h1ω_ne
  simp only [map_mul]
  field_simp [hdh, hcdh_ne, h1ω_ne']
  ring

/-- **Decomposed harmonic pre-Schwarzian formula** (general locally univalent case): if `f` agrees
near `z` with `h + conj ∘ g` for complex-analytic `h, g` at `z` with `deriv h z ≠ 0` and
`‖deriv g z / deriv h z‖ ≠ 1`, then
`harmonicPreSchwarzian f z = logDeriv (deriv h) z - conj (ω z) * deriv ω z / (1 - ‖ω z‖ ^ 2)`
where `ω w = deriv g w / deriv h w`. -/
theorem harmonicPreSchwarzian_add_conj_eq_of_norm_ne_one {f h g : ℂ → ℂ} {z : ℂ}
    (hf : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w))
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (hdh : deriv h z ≠ 0) (hω : ‖deriv g z / deriv h z‖ ≠ 1) :
    let ω : ℂ → ℂ := fun w ↦ deriv g w / deriv h w
    harmonicPreSchwarzian f z =
      logDeriv (deriv h) z - conj (ω z) * deriv ω z / (1 - (‖ω z‖ : ℂ) ^ 2) := by
  rw [harmonicPreSchwarzian_congr hf]
  exact harmonicPreSchwarzian_add_conj_aux hh hg hdh hω

/-- **Decomposed harmonic pre-Schwarzian formula** (sense-preserving case): if `f` agrees near
`z` with `h + conj ∘ g` for complex-analytic `h, g` at `z` with `deriv h z ≠ 0` and
`‖deriv g z / deriv h z‖ < 1`, then
`harmonicPreSchwarzian f z = logDeriv (deriv h) z - conj (ω z) * deriv ω z / (1 - ‖ω z‖ ^ 2)`
where `ω w = deriv g w / deriv h w`. -/
theorem harmonicPreSchwarzian_add_conj_eq {f h g : ℂ → ℂ} {z : ℂ}
    (hf : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w))
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (hdh : deriv h z ≠ 0) (hω : ‖deriv g z / deriv h z‖ < 1) :
    let ω : ℂ → ℂ := fun w ↦ deriv g w / deriv h w
    harmonicPreSchwarzian f z =
      logDeriv (deriv h) z - conj (ω z) * deriv ω z / (1 - (‖ω z‖ : ℂ) ^ 2) :=
  harmonicPreSchwarzian_add_conj_eq_of_norm_ne_one hf hh hg hdh hω.ne

private lemma eqOn_add_conj_dilatation_data {f h g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hsp : IsSensePreservingOn f U)
    (hh : AnalyticOnNhd ℂ h U) (hg : AnalyticOnNhd ℂ g U)
    (hfg : EqOn f (fun w ↦ h w + conj (g w)) U) {z : ℂ} (hz : z ∈ U) :
    (harmonicDilatation f =ᶠ[𝓝 z] fun w ↦ deriv g w / deriv h w) ∧
      deriv h z ≠ 0 ∧ ‖deriv g z / deriv h z‖ < 1 := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) := hfg.eventuallyEq_of_mem (hU.mem_nhds hz)
  have hω_ev : harmonicDilatation f =ᶠ[𝓝 z] fun w ↦ deriv g w / deriv h w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact harmonicDilatation_eq_div_of_eqOn_add_conj hU hh hg hfg hw
  have hdh : deriv h z ≠ 0 := by
    rw [← planarWirtingerDeriv_add_conj (hh z hz).differentiableAt (hg z hz).differentiableAt,
      ← hev.planarWirtingerDeriv]
    exact hsp.planarWirtingerDeriv_ne_zero hz
  have hω_lt : ‖deriv g z / deriv h z‖ < 1 := by
    rw [← hω_ev.eq_of_nhds]
    exact hsp.norm_harmonicDilatation_lt_one hz
  exact ⟨hω_ev, hdh, hω_lt⟩

/-- **Decomposed harmonic pre-Schwarzian formula in terms of `harmonicDilatation`**: on an open
set `U` where `f` is sense-preserving and agrees with `h + conj ∘ g` for complex-analytic `h, g`,
`harmonicPreSchwarzian f z` equals
`logDeriv (deriv h) z - conj (ω z) * deriv ω z / (1 - ‖ω z‖ ^ 2)` for
`ω = harmonicDilatation f`. -/
theorem harmonicPreSchwarzian_eq_of_eqOn_add_conj {f h g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hsp : IsSensePreservingOn f U)
    (hh : AnalyticOnNhd ℂ h U) (hg : AnalyticOnNhd ℂ g U)
    (hfg : EqOn f (fun w ↦ h w + conj (g w)) U) {z : ℂ} (hz : z ∈ U) :
    harmonicPreSchwarzian f z =
      logDeriv (deriv h) z -
        conj (harmonicDilatation f z) * deriv (harmonicDilatation f) z /
          (1 - (‖harmonicDilatation f z‖ : ℂ) ^ 2) := by
  obtain ⟨hω_ev, hdh, hω_lt⟩ := eqOn_add_conj_dilatation_data hU hsp hh hg hfg hz
  have hform := harmonicPreSchwarzian_add_conj_eq
    (hfg.eventuallyEq_of_mem (hU.mem_nhds hz)) (hh z hz) (hg z hz) hdh hω_lt
  dsimp only at hform
  rwa [hω_ev.eq_of_nhds, hω_ev.deriv_eq]

/-- **Decomposed harmonic Schwarzian formula** (general locally univalent case): if `f` agrees
near `z` with `h + conj ∘ g` for complex-analytic `h, g` at `z` with `deriv h z ≠ 0` and
`‖deriv g z / deriv h z‖ ≠ 1`, then for `ω w = deriv g w / deriv h w`,
`harmonicSchwarzian f z = TauCeti.schwarzian h z + conj (ω z) / (1 - ‖ω z‖ ^ 2) *`
`(logDeriv (deriv h) z * deriv ω z - iteratedDeriv 2 ω z) -`
`(3 / 2 : ℂ) * (deriv ω z * conj (ω z) / (1 - ‖ω z‖ ^ 2)) ^ 2`. -/
theorem harmonicSchwarzian_add_conj_eq_of_norm_ne_one {f h g : ℂ → ℂ} {z : ℂ}
    (hf : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w))
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (hdh : deriv h z ≠ 0) (hω : ‖deriv g z / deriv h z‖ ≠ 1) :
    let ω : ℂ → ℂ := fun w ↦ deriv g w / deriv h w
    harmonicSchwarzian f z =
      TauCeti.schwarzian h z +
        conj (ω z) / (1 - (‖ω z‖ : ℂ) ^ 2) *
          (logDeriv (deriv h) z * deriv ω z - iteratedDeriv 2 ω z) -
        (3 / 2 : ℂ) * (deriv ω z * conj (ω z) / (1 - (‖ω z‖ : ℂ) ^ 2)) ^ 2 := by
  intro ω
  have hω_an : AnalyticAt ℂ ω z := analyticAt_deriv_div_deriv hh hg hdh
  have hev_P : harmonicPreSchwarzian f =ᶠ[𝓝 z]
      fun w ↦ logDeriv (deriv h) w - conj (ω w) * deriv ω w / (1 - ω w * conj (ω w)) := by
    filter_upwards [hf.eventually_nhds, hh.eventually_analyticAt, hg.eventually_analyticAt,
      hh.deriv.continuousAt.eventually_ne hdh,
      hω_an.continuousAt.norm.eventually_ne hω] with w hfw hhw hgw hdw hw1
    have hfw' := harmonicPreSchwarzian_add_conj_eq_of_norm_ne_one hfw hhw hgw hdw hw1
    dsimp only [ω] at hfw' ⊢
    rw [hfw', ← ofReal_one_sub_norm_sq_eq (ω w)]
    push_cast
    rfl
  have hlog_an : AnalyticAt ℂ (logDeriv (deriv h)) z := by
    have hev : logDeriv (deriv h) =ᶠ[𝓝 z] fun w ↦ deriv (deriv h) w / deriv h w :=
      Filter.Eventually.of_forall fun w ↦ logDeriv_apply (deriv h) w
    exact (analyticAt_congr hev).mpr (hh.deriv.deriv.div hh.deriv hdh)
  have hd_ω_an : AnalyticAt ℂ (deriv ω) z := hω_an.deriv
  have hcω_diff : DifferentiableAt ℝ (fun w ↦ conj (ω w)) z :=
    conjCLE.differentiableAt.comp z (hω_an.differentiableAt.restrictScalars ℝ)
  have hdω_diff : DifferentiableAt ℝ (deriv ω) z := hd_ω_an.differentiableAt.restrictScalars ℝ
  have hω_diff : DifferentiableAt ℝ ω z := hω_an.differentiableAt.restrictScalars ℝ
  have hden_diff : DifferentiableAt ℝ (fun w ↦ 1 - ω w * conj (ω w)) z :=
    (differentiableAt_const _).fun_sub (hω_diff.fun_mul hcω_diff)
  have h1ω_ne : (1 - (‖ω z‖ : ℂ) ^ 2) ≠ 0 := one_sub_norm_sq_cast_ne_zero hω
  have hden_eq : 1 - ω z * conj (ω z) = (1 - (‖ω z‖ : ℂ) ^ 2) := by
    have h := ofReal_one_sub_norm_sq_eq (ω z)
    push_cast at h
    exact h.symm
  have hden_ne : 1 - ω z * conj (ω z) ≠ 0 := hden_eq ▸ h1ω_ne
  have hnum_diff : DifferentiableAt ℝ (fun w ↦ conj (ω w) * deriv ω w) z :=
    hcω_diff.fun_mul hdω_diff
  have hinv_diff : DifferentiableAt ℝ (fun w ↦ (1 - ω w * conj (ω w))⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) hden_ne).restrictScalars ℝ).comp z hden_diff
  have hquot_diff : DifferentiableAt ℝ
      (fun w ↦ conj (ω w) * deriv ω w / (1 - ω w * conj (ω w))) z := by
    simpa only [div_eq_mul_inv] using hnum_diff.fun_mul hinv_diff
  have hnum_w : planarWirtingerDeriv (fun w ↦ conj (ω w) * deriv ω w) z =
      conj (ω z) * iteratedDeriv 2 ω z := by
    rw [planarWirtingerDeriv_mul' hcω_diff hdω_diff,
      planarWirtingerDeriv_conj_of_differentiableAt hω_an.differentiableAt,
      planarWirtingerDeriv_of_differentiableAt hd_ω_an.differentiableAt,
      iteratedDeriv_succ, iteratedDeriv_one]
    ring
  have hden_w : planarWirtingerDeriv (fun w ↦ 1 - ω w * conj (ω w)) z =
      -(deriv ω z * conj (ω z)) := by
    rw [planarWirtingerDeriv_sub' (differentiableAt_const _) (hω_diff.fun_mul hcω_diff),
      planarWirtingerDeriv_const, zero_sub,
      planarWirtingerDeriv_mul' hω_diff hcω_diff,
      planarWirtingerDeriv_of_differentiableAt hω_an.differentiableAt,
      planarWirtingerDeriv_conj_of_differentiableAt hω_an.differentiableAt]
    ring
  have hquot_w : planarWirtingerDeriv
      (fun w ↦ conj (ω w) * deriv ω w / (1 - ω w * conj (ω w))) z =
      (conj (ω z) * iteratedDeriv 2 ω z * (1 - ω z * conj (ω z)) +
        conj (ω z) * deriv ω z * (deriv ω z * conj (ω z))) /
        (1 - ω z * conj (ω z)) ^ 2 := by
    rw [planarWirtingerDeriv_div' hnum_diff hden_diff hden_ne, hnum_w, hden_w]
    ring
  have hP_w : planarWirtingerDeriv (harmonicPreSchwarzian f) z =
      deriv (logDeriv (deriv h)) z -
        (conj (ω z) * iteratedDeriv 2 ω z * (1 - ω z * conj (ω z)) +
          conj (ω z) * deriv ω z * (deriv ω z * conj (ω z))) /
          (1 - ω z * conj (ω z)) ^ 2 := by
    rw [hev_P.planarWirtingerDeriv,
      planarWirtingerDeriv_sub' (hlog_an.differentiableAt.restrictScalars ℝ) hquot_diff,
      planarWirtingerDeriv_of_differentiableAt hlog_an.differentiableAt, hquot_w]
  have hPz : harmonicPreSchwarzian f z =
      logDeriv (deriv h) z - conj (ω z) * deriv ω z / (1 - ω z * conj (ω z)) := by
    have h := harmonicPreSchwarzian_add_conj_eq_of_norm_ne_one hf hh hg hdh hω
    dsimp only [ω] at h ⊢
    rwa [hden_eq]
  rw [harmonicSchwarzian_apply, hP_w, hPz,
    TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hh hdh, hden_eq]
  field_simp [h1ω_ne]
  ring

/-- **Decomposed harmonic Schwarzian formula** (sense-preserving case): if `f` agrees near `z`
with `h + conj ∘ g` for complex-analytic `h, g` at `z` with `deriv h z ≠ 0` and
`‖deriv g z / deriv h z‖ < 1`, then for `ω w = deriv g w / deriv h w`,
`harmonicSchwarzian f z = TauCeti.schwarzian h z + conj (ω z) / (1 - ‖ω z‖ ^ 2) *`
`(logDeriv (deriv h) z * deriv ω z - iteratedDeriv 2 ω z) -`
`(3 / 2 : ℂ) * (deriv ω z * conj (ω z) / (1 - ‖ω z‖ ^ 2)) ^ 2`. -/
theorem harmonicSchwarzian_add_conj_eq {f h g : ℂ → ℂ} {z : ℂ}
    (hf : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w))
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (hdh : deriv h z ≠ 0) (hω : ‖deriv g z / deriv h z‖ < 1) :
    let ω : ℂ → ℂ := fun w ↦ deriv g w / deriv h w
    harmonicSchwarzian f z =
      TauCeti.schwarzian h z +
        conj (ω z) / (1 - (‖ω z‖ : ℂ) ^ 2) *
          (logDeriv (deriv h) z * deriv ω z - iteratedDeriv 2 ω z) -
        (3 / 2 : ℂ) * (deriv ω z * conj (ω z) / (1 - (‖ω z‖ : ℂ) ^ 2)) ^ 2 :=
  harmonicSchwarzian_add_conj_eq_of_norm_ne_one hf hh hg hdh hω.ne

/-- **Decomposed harmonic Schwarzian formula in terms of `harmonicDilatation`**: on an open
set `U` where `f` is sense-preserving and agrees with `h + conj ∘ g` for complex-analytic `h, g`,
`harmonicSchwarzian f z` satisfies the Hernández–Martín identity with
`ω = harmonicDilatation f`. -/
theorem harmonicSchwarzian_eq_of_eqOn_add_conj {f h g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hsp : IsSensePreservingOn f U)
    (hh : AnalyticOnNhd ℂ h U) (hg : AnalyticOnNhd ℂ g U)
    (hfg : EqOn f (fun w ↦ h w + conj (g w)) U) {z : ℂ} (hz : z ∈ U) :
    harmonicSchwarzian f z =
      TauCeti.schwarzian h z +
        conj (harmonicDilatation f z) / (1 - (‖harmonicDilatation f z‖ : ℂ) ^ 2) *
          (logDeriv (deriv h) z * deriv (harmonicDilatation f) z -
            iteratedDeriv 2 (harmonicDilatation f) z) -
        (3 / 2 : ℂ) *
          (deriv (harmonicDilatation f) z * conj (harmonicDilatation f z) /
            (1 - (‖harmonicDilatation f z‖ : ℂ) ^ 2)) ^ 2 := by
  obtain ⟨hω_ev, hdh, hω_lt⟩ := eqOn_add_conj_dilatation_data hU hsp hh hg hfg hz
  have hform := harmonicSchwarzian_add_conj_eq
    (hfg.eventuallyEq_of_mem (hU.mem_nhds hz)) (hh z hz) (hg z hz) hdh hω_lt
  dsimp only at hform
  rwa [hω_ev.eq_of_nhds, hω_ev.deriv_eq, hω_ev.iteratedDeriv_eq]

/-- For a complex-analytic map `f` at `z` with `deriv f z ≠ 0`, `harmonicPreSchwarzian f z`
reduces to the holomorphic pre-Schwarzian `logDeriv (deriv f) z`. -/
theorem harmonicPreSchwarzian_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hdf : deriv f z ≠ 0) :
    harmonicPreSchwarzian f z = logDeriv (deriv f) z := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ f w + conj ((fun _ : ℂ ↦ (0 : ℂ)) w) :=
    Filter.Eventually.of_forall fun w ↦ by simp
  simpa using harmonicPreSchwarzian_add_conj_eq hev hf analyticAt_const hdf (by simp)

/-- For a complex-analytic map `f` at `z` with `deriv f z ≠ 0`, `harmonicSchwarzian f z` reduces
to the classical holomorphic Schwarzian `TauCeti.schwarzian f z`. -/
theorem harmonicSchwarzian_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hdf : deriv f z ≠ 0) :
    harmonicSchwarzian f z = TauCeti.schwarzian f z := by
  have hev : f =ᶠ[𝓝 z] fun w ↦ f w + conj ((fun _ : ℂ ↦ (0 : ℂ)) w) :=
    Filter.Eventually.of_forall fun w ↦ by simp
  simpa using harmonicSchwarzian_add_conj_eq hev hf analyticAt_const hdf (by simp)

/-- On an open set `U` where `f` is complex-differentiable with `deriv f z ≠ 0`,
`harmonicPreSchwarzian f z = logDeriv (deriv f) z`. -/
theorem harmonicPreSchwarzian_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) (hdf : deriv f z ≠ 0) :
    harmonicPreSchwarzian f z = logDeriv (deriv f) z :=
  harmonicPreSchwarzian_of_analyticAt (hf.analyticAt (hU.mem_nhds hz)) hdf

/-- On an open set `U` where `f` is complex-differentiable with `deriv f z ≠ 0`,
`harmonicSchwarzian f z = TauCeti.schwarzian f z`. -/
theorem harmonicSchwarzian_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) (hdf : deriv f z ≠ 0) :
    harmonicSchwarzian f z = TauCeti.schwarzian f z :=
  harmonicSchwarzian_of_analyticAt (hf.analyticAt (hU.mem_nhds hz)) hdf

end DecomposedFormulas

/-! ### Section 4: Affine Invariance and Holomorphic Precomposition Chain Rule -/

section InvarianceAndChainRule

/-- **Affine invariance of the harmonic pre-Schwarzian**: postcomposing any planar mapping `f`
with a nondegenerate planar `ℝ`-linear map `planarRealLinear α β` (`‖α‖^2 - ‖β‖^2 ≠ 0`) leaves
`harmonicPreSchwarzian` unchanged everywhere. -/
theorem harmonicPreSchwarzian_planarRealLinear_comp {α β : ℂ}
    (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 ≠ 0) (f : ℂ → ℂ) (z : ℂ) :
    harmonicPreSchwarzian (fun w ↦ planarRealLinear α β (f w)) z = harmonicPreSchwarzian f z := by
  let c : ℂ := ((‖α‖ ^ 2 - ‖β‖ ^ 2 : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr h
  have hJ : (fun w ↦ (complexJacobian (fun u ↦ planarRealLinear α β (f u)) w : ℂ)) =
      fun w ↦ c * (complexJacobian f w : ℂ) := by
    ext w
    rw [complexJacobian_planarRealLinear_comp, Complex.ofReal_mul]
  rw [harmonicPreSchwarzian_apply, harmonicPreSchwarzian_apply, hJ,
    planarWirtingerDeriv_const_mul', complexJacobian_planarRealLinear_comp, Complex.ofReal_mul]
  exact mul_div_mul_left _ _ hc

/-- **Affine invariance of the harmonic Schwarzian**: postcomposing any planar mapping `f` with
a nondegenerate planar `ℝ`-linear map `planarRealLinear α β` (`‖α‖^2 - ‖β‖^2 ≠ 0`) leaves
`harmonicSchwarzian` unchanged everywhere. -/
theorem harmonicSchwarzian_planarRealLinear_comp {α β : ℂ}
    (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 ≠ 0) (f : ℂ → ℂ) (z : ℂ) :
    harmonicSchwarzian (fun w ↦ planarRealLinear α β (f w)) z = harmonicSchwarzian f z := by
  have hP : harmonicPreSchwarzian (fun w ↦ planarRealLinear α β (f w)) =
      harmonicPreSchwarzian f :=
    funext (harmonicPreSchwarzian_planarRealLinear_comp h f)
  rw [harmonicSchwarzian_apply, harmonicSchwarzian_apply, hP]

/-- **Affine invariance under `f + a * conj f`**: for `‖a‖ ≠ 1` (in particular `‖a‖ < 1`),
`harmonicPreSchwarzian (fun w ↦ f w + a * conj (f w)) z = harmonicPreSchwarzian f z`. -/
theorem harmonicPreSchwarzian_add_const_mul_conj {a : ℂ} (ha : ‖a‖ ≠ 1) (f : ℂ → ℂ) (z : ℂ) :
    harmonicPreSchwarzian (fun w ↦ f w + a * conj (f w)) z = harmonicPreSchwarzian f z := by
  have hdet : ‖(1 : ℂ)‖ ^ 2 - ‖a‖ ^ 2 ≠ 0 := by
    rw [norm_one, one_pow]
    intro h
    have hsq : ‖a‖ ^ 2 = 1 ^ 2 := by linarith
    exact ha ((sq_eq_sq₀ (norm_nonneg a) zero_le_one).mp hsq)
  have heq : (fun w ↦ f w + a * conj (f w)) = fun w ↦ planarRealLinear 1 a (f w) := by
    ext w; simp [planarRealLinear_apply]
  rw [heq]
  exact harmonicPreSchwarzian_planarRealLinear_comp hdet f z

/-- **Affine invariance under `f + a * conj f`**: for `‖a‖ ≠ 1` (in particular `‖a‖ < 1`),
`harmonicSchwarzian (fun w ↦ f w + a * conj (f w)) z = harmonicSchwarzian f z`. -/
theorem harmonicSchwarzian_add_const_mul_conj {a : ℂ} (ha : ‖a‖ ≠ 1) (f : ℂ → ℂ) (z : ℂ) :
    harmonicSchwarzian (fun w ↦ f w + a * conj (f w)) z = harmonicSchwarzian f z := by
  have hP : harmonicPreSchwarzian (fun w ↦ f w + a * conj (f w)) = harmonicPreSchwarzian f :=
    funext (harmonicPreSchwarzian_add_const_mul_conj ha f)
  rw [harmonicSchwarzian_apply, harmonicSchwarzian_apply, hP]

/-- **Holomorphic precomposition chain rule for `harmonicPreSchwarzian`**: if `f` is harmonic at
`φ z` with `complexJacobian f (φ z) ≠ 0` and `φ` is complex-analytic at `z` with `deriv φ z ≠ 0`,
then
`harmonicPreSchwarzian (f ∘ φ) z =`
`harmonicPreSchwarzian f (φ z) * deriv φ z + logDeriv (deriv φ) z`. -/
theorem harmonicPreSchwarzian_comp_analyticAt {f φ : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f (φ z)) (hJ : complexJacobian f (φ z) ≠ 0)
    (hφ : AnalyticAt ℂ φ z) (hdφ : deriv φ z ≠ 0) :
    harmonicPreSchwarzian (f ∘ φ) z =
      harmonicPreSchwarzian f (φ z) * deriv φ z + logDeriv (deriv φ) z := by
  have hJ_ev : (fun w ↦ (complexJacobian (f ∘ φ) w : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (deriv φ w * conj (deriv φ w)) * (complexJacobian f (φ w) : ℂ) := by
    have hmem := (isOpen_setOfPred_harmonicAt f).mem_nhds hf
    filter_upwards [hφ.continuousAt.preimage_mem_nhds hmem,
      hφ.eventually_analyticAt] with w hfw hφw
    rw [complexJacobian_comp_differentiableAt (hfw.1.differentiableAt two_ne_zero)
      hφw.differentiableAt, Complex.ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hdφ_an : AnalyticAt ℂ (deriv φ) z := hφ.deriv
  have hdφ_diff : DifferentiableAt ℝ (deriv φ) z := hdφ_an.differentiableAt.restrictScalars ℝ
  have hcdφ_diff : DifferentiableAt ℝ (fun w ↦ conj (deriv φ w)) z :=
    conjCLE.differentiableAt.comp z hdφ_diff
  have hmul_diff : DifferentiableAt ℝ (fun w ↦ deriv φ w * conj (deriv φ w)) z :=
    hdφ_diff.fun_mul hcdφ_diff
  have hJf_diff : DifferentiableAt ℝ (fun w ↦ (complexJacobian f w : ℂ)) (φ z) :=
    differentiableAt_ofReal_complexJacobian_of_harmonicAt hf
  have hJfφ_diff : DifferentiableAt ℝ (fun w ↦ (complexJacobian f (φ w) : ℂ)) z :=
    hJf_diff.comp z (hφ.differentiableAt.restrictScalars ℝ)
  have hmul_w : planarWirtingerDeriv (fun w ↦ deriv φ w * conj (deriv φ w)) z =
      deriv (deriv φ) z * conj (deriv φ z) := by
    rw [planarWirtingerDeriv_mul' hdφ_diff hcdφ_diff,
      planarWirtingerDeriv_of_differentiableAt hdφ_an.differentiableAt,
      planarWirtingerDeriv_conj_of_differentiableAt hdφ_an.differentiableAt, mul_zero, add_zero]
  have hJfφ_w : planarWirtingerDeriv (fun w ↦ (complexJacobian f (φ w) : ℂ)) z =
      planarWirtingerDeriv (fun w ↦ (complexJacobian f w : ℂ)) (φ z) * deriv φ z := by
    change planarWirtingerDeriv ((fun w ↦ (complexJacobian f w : ℂ)) ∘ φ) z = _
    rw [planarWirtingerDeriv_comp hJf_diff (hφ.differentiableAt.restrictScalars ℝ),
      planarWirtingerDeriv_of_differentiableAt hφ.differentiableAt,
      planarWirtingerDerivBar_of_differentiableAt hφ.differentiableAt, map_zero, mul_zero,
      add_zero]
  have hnum : planarWirtingerDeriv (fun w ↦ (complexJacobian (f ∘ φ) w : ℂ)) z =
      deriv (deriv φ) z * conj (deriv φ z) * (complexJacobian f (φ z) : ℂ) +
        (deriv φ z * conj (deriv φ z)) *
          (planarWirtingerDeriv (fun w ↦ (complexJacobian f w : ℂ)) (φ z) * deriv φ z) := by
    rw [hJ_ev.planarWirtingerDeriv, planarWirtingerDeriv_mul' hmul_diff hJfφ_diff, hmul_w, hJfφ_w]
  have hden : (complexJacobian (f ∘ φ) z : ℂ) =
      deriv φ z * conj (deriv φ z) * (complexJacobian f (φ z) : ℂ) := hJ_ev.eq_of_nhds
  have hJ_c : (complexJacobian f (φ z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ
  have hcdφ : conj (deriv φ z) ≠ 0 := star_ne_zero.mpr hdφ
  rw [harmonicPreSchwarzian_apply, harmonicPreSchwarzian_apply, hnum, hden, logDeriv_apply]
  field_simp [hdφ, hcdφ, hJ_c]
  ring

/-- **Holomorphic precomposition chain rule for `harmonicSchwarzian`**: if `f` is harmonic at
`φ z` with `complexJacobian f (φ z) ≠ 0` and `φ` is complex-analytic at `z` with `deriv φ z ≠ 0`,
then
`harmonicSchwarzian (f ∘ φ) z =`
`harmonicSchwarzian f (φ z) * deriv φ z ^ 2 + TauCeti.schwarzian φ z`. -/
theorem harmonicSchwarzian_comp_analyticAt {f φ : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f (φ z)) (hJ : complexJacobian f (φ z) ≠ 0)
    (hφ : AnalyticAt ℂ φ z) (hdφ : deriv φ z ≠ 0) :
    harmonicSchwarzian (f ∘ φ) z =
      harmonicSchwarzian f (φ z) * deriv φ z ^ 2 + TauCeti.schwarzian φ z := by
  have hf3 : ContDiffAt ℝ 3 f (φ z) := contDiffAt_three_of_harmonicAt hf
  have hJ_cd : ContDiffAt ℝ 2 (fun w ↦ (complexJacobian f w : ℂ)) (φ z) :=
    contDiffAt_ofReal_complexJacobian hf3 (by norm_num)
  have hJ_cont : ContinuousAt (fun w ↦ complexJacobian f w) (φ z) :=
    Complex.continuous_re.continuousAt.comp hJ_cd.continuousAt
  have hev_P : harmonicPreSchwarzian (f ∘ φ) =ᶠ[𝓝 z]
      fun w ↦ harmonicPreSchwarzian f (φ w) * deriv φ w + logDeriv (deriv φ) w := by
    have hmem := (isOpen_setOfPred_harmonicAt f).mem_nhds hf
    filter_upwards [hφ.continuousAt.preimage_mem_nhds hmem,
      hφ.continuousAt.preimage_mem_nhds (hJ_cont.eventually_ne hJ),
      hφ.eventually_analyticAt, hφ.deriv.continuousAt.eventually_ne hdφ]
      with w hfw hJw hφw hdφw
    exact harmonicPreSchwarzian_comp_analyticAt hfw hJw hφw hdφw
  have hP_cd : ContDiffAt ℝ 1 (harmonicPreSchwarzian f) (φ z) := by
    have hnum_cd : ContDiffAt ℝ 1
        (planarWirtingerDeriv (fun w ↦ (complexJacobian f w : ℂ))) (φ z) :=
      contDiffAt_planarWirtingerDeriv hJ_cd (by norm_num)
    have hJ_c : (complexJacobian f (φ z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ
    have hinv_cd : ContDiffAt ℝ 1 (fun w ↦ (complexJacobian f w : ℂ)⁻¹) (φ z) :=
      (contDiffAt_inv ℝ hJ_c).comp (φ z) (hJ_cd.of_le one_le_two)
    have hev_Pf : harmonicPreSchwarzian f =
        fun w ↦ planarWirtingerDeriv (fun u ↦ (complexJacobian f u : ℂ)) w *
          (complexJacobian f w : ℂ)⁻¹ := by
      ext w; rw [harmonicPreSchwarzian_apply, div_eq_mul_inv]
    rw [hev_Pf]
    exact hnum_cd.mul hinv_cd
  have hP_diff : DifferentiableAt ℝ (harmonicPreSchwarzian f) (φ z) :=
    hP_cd.differentiableAt one_ne_zero
  have hPφ_diff : DifferentiableAt ℝ (fun w ↦ harmonicPreSchwarzian f (φ w)) z :=
    hP_diff.comp z (hφ.differentiableAt.restrictScalars ℝ)
  have hdφ_an : AnalyticAt ℂ (deriv φ) z := hφ.deriv
  have hdφ_diff : DifferentiableAt ℝ (deriv φ) z := hdφ_an.differentiableAt.restrictScalars ℝ
  have hlogφ_an : AnalyticAt ℂ (logDeriv (deriv φ)) z := by
    have hev : logDeriv (deriv φ) =ᶠ[𝓝 z] fun w ↦ deriv (deriv φ) w / deriv φ w :=
      Filter.Eventually.of_forall fun w ↦ logDeriv_apply (deriv φ) w
    exact (analyticAt_congr hev).mpr (hdφ_an.deriv.div hdφ_an hdφ)
  have hlogφ_diff : DifferentiableAt ℝ (logDeriv (deriv φ)) z :=
    hlogφ_an.differentiableAt.restrictScalars ℝ
  have hPφ_w : planarWirtingerDeriv (fun w ↦ harmonicPreSchwarzian f (φ w)) z =
      planarWirtingerDeriv (harmonicPreSchwarzian f) (φ z) * deriv φ z := by
    change planarWirtingerDeriv (harmonicPreSchwarzian f ∘ φ) z = _
    rw [planarWirtingerDeriv_comp hP_diff (hφ.differentiableAt.restrictScalars ℝ),
      planarWirtingerDeriv_of_differentiableAt hφ.differentiableAt,
      planarWirtingerDerivBar_of_differentiableAt hφ.differentiableAt, map_zero, mul_zero,
      add_zero]
  have h_deriv_comp : planarWirtingerDeriv (harmonicPreSchwarzian (f ∘ φ)) z =
      planarWirtingerDeriv (harmonicPreSchwarzian f) (φ z) * deriv φ z * deriv φ z +
        harmonicPreSchwarzian f (φ z) * deriv (deriv φ) z +
        deriv (logDeriv (deriv φ)) z := by
    rw [hev_P.planarWirtingerDeriv,
      planarWirtingerDeriv_add (hPφ_diff.fun_mul hdφ_diff) hlogφ_diff,
      planarWirtingerDeriv_mul' hPφ_diff hdφ_diff,
      planarWirtingerDeriv_of_differentiableAt hdφ_an.differentiableAt,
      planarWirtingerDeriv_of_differentiableAt hlogφ_an.differentiableAt, hPφ_w]
  have hd2φ : deriv (deriv φ) z = logDeriv (deriv φ) z * deriv φ z := by
    rw [logDeriv_apply]; field_simp [hdφ]
  rw [harmonicSchwarzian_apply, h_deriv_comp, hev_P.eq_of_nhds,
    harmonicSchwarzian_apply, TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hφ hdφ, hd2φ]
  ring

end InvarianceAndChainRule

/-! ### Section 5: Harmonic Schwarzian Norm and Harmonic Inner Radius -/

section NormAndInnerRadius

/-- The **harmonic Schwarzian norm** of `f : ℂ → ℂ` on `Ω ⊆ ℂ` in `ℝ≥0∞`, defined as
`⨆ z ∈ Ω, ENNReal.ofReal (‖harmonicSchwarzian f z‖ / hyperbolicDensity Ω z ^ 2)`. -/
noncomputable def harmonicSchwarzianNorm (f : ℂ → ℂ) (Ω : Set ℂ) : ℝ≥0∞ :=
  ⨆ z ∈ Ω, ENNReal.ofReal (‖harmonicSchwarzian f z‖ / hyperbolicDensity Ω z ^ 2)

/-- Definitional formula for `Complex.harmonicSchwarzianNorm`. -/
lemma harmonicSchwarzianNorm_def (f : ℂ → ℂ) (Ω : Set ℂ) :
    harmonicSchwarzianNorm f Ω =
      ⨆ z ∈ Ω, ENNReal.ofReal (‖harmonicSchwarzian f z‖ / hyperbolicDensity Ω z ^ 2) := by rfl

/-- Characterization of `harmonicSchwarzianNorm f Ω ≤ (c : ℝ≥0∞)` for `c : ℝ≥0`. -/
@[simp, grind =]
theorem harmonicSchwarzianNorm_le_iff {f : ℂ → ℂ} {Ω : Set ℂ} {c : ℝ≥0} :
    harmonicSchwarzianNorm f Ω ≤ (c : ℝ≥0∞) ↔
      ∀ z ∈ Ω, ‖harmonicSchwarzian f z‖ / hyperbolicDensity Ω z ^ 2 ≤ (c : ℝ) := by
  rw [harmonicSchwarzianNorm_def, iSup₂_le_iff]
  exact forall₂_congr fun z _ ↦ ENNReal.ofReal_le_coe

/-- Characterization of `harmonicSchwarzianNorm f (Metric.ball 0 1) ≤ ENNReal.ofReal c` for
`0 ≤ c` in terms of `(1 - ‖z‖ ^ 2) ^ 2 * ‖harmonicSchwarzian f z‖ ≤ c`. -/
theorem harmonicSchwarzianNorm_ball_le_iff {f : ℂ → ℂ} {c : ℝ} (hc : 0 ≤ c) :
    harmonicSchwarzianNorm f (ball (0 : ℂ) 1) ≤ ENNReal.ofReal c ↔
      ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ 2 * ‖harmonicSchwarzian f z‖ ≤ c := by
  rw [ENNReal.ofReal_eq_coe_nnreal hc, harmonicSchwarzianNorm_le_iff]
  refine forall₂_congr fun z hz ↦ ?_
  rw [hyperbolicDensity_ball_zero_one hz, NNReal.coe_mk, inv_pow, div_inv_eq_mul, mul_comm]

/-- Domain monotonicity of `Complex.harmonicSchwarzianNorm` on hyperbolic domains. -/
theorem harmonicSchwarzianNorm_mono {f : ℂ → ℂ} {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsHyperbolicDomain Ω₁) (hΩ₂ : IsHyperbolicDomain Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    harmonicSchwarzianNorm f Ω₁ ≤ harmonicSchwarzianNorm f Ω₂ := by
  rw [harmonicSchwarzianNorm_def, harmonicSchwarzianNorm_def]
  refine iSup₂_le fun z hz ↦ le_iSup₂_of_le z (hsub hz) ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hpos₂ : 0 < hyperbolicDensity Ω₂ z := hyperbolicDensity_pos hΩ₂ (hsub hz)
  have hle : hyperbolicDensity Ω₂ z ≤ hyperbolicDensity Ω₁ z :=
    hyperbolicDensity_le_of_subset hΩ₁ hΩ₂ hsub hz
  have hsq : hyperbolicDensity Ω₂ z ^ 2 ≤ hyperbolicDensity Ω₁ z ^ 2 := by nlinarith [hpos₂.le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hpos₂ 2) hsq

/-- Invariance of `harmonicSchwarzianNorm` under nondegenerate planar `ℝ`-linear
postcompositions `planarRealLinear α β`. -/
theorem harmonicSchwarzianNorm_planarRealLinear_comp {α β : ℂ}
    (h : ‖α‖ ^ 2 - ‖β‖ ^ 2 ≠ 0) (f : ℂ → ℂ) (Ω : Set ℂ) :
    harmonicSchwarzianNorm (fun w ↦ planarRealLinear α β (f w)) Ω =
      harmonicSchwarzianNorm f Ω := by
  simp only [harmonicSchwarzianNorm_def, harmonicSchwarzian_planarRealLinear_comp h]

/-- Invariance of `harmonicSchwarzianNorm` under `f + a * conj f` with `‖a‖ ≠ 1`. -/
theorem harmonicSchwarzianNorm_add_const_mul_conj {a : ℂ} (ha : ‖a‖ ≠ 1) (f : ℂ → ℂ)
    (Ω : Set ℂ) :
    harmonicSchwarzianNorm (fun w ↦ f w + a * conj (f w)) Ω = harmonicSchwarzianNorm f Ω := by
  simp only [harmonicSchwarzianNorm_def, harmonicSchwarzian_add_const_mul_conj ha]

/-- Invariance of `harmonicSchwarzianNorm` under complex conjugation. -/
theorem harmonicSchwarzianNorm_conj_comp (f : ℂ → ℂ) (Ω : Set ℂ) :
    harmonicSchwarzianNorm (fun w ↦ conj (f w)) Ω = harmonicSchwarzianNorm f Ω := by
  simp only [harmonicSchwarzianNorm_def, harmonicSchwarzian_conj_comp]

/-- On an open set `Ω` where `f` is complex-differentiable with `deriv f ≠ 0`,
`harmonicSchwarzianNorm f Ω = schwarzianNorm f Ω`. -/
theorem harmonicSchwarzianNorm_of_differentiableOn {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hdf : ∀ z ∈ Ω, deriv f z ≠ 0) :
    harmonicSchwarzianNorm f Ω = schwarzianNorm f Ω := by
  rw [harmonicSchwarzianNorm_def, schwarzianNorm_def]
  refine iSup_congr fun z ↦ iSup_congr fun hz ↦ ?_
  rw [harmonicSchwarzian_of_differentiableOn hΩ hf hz (hdf z hz)]

private lemma harmonicSchwarzian_comp_ratio_eq {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsHyperbolicDomain Ω₁) (hΩ₂ : IsHyperbolicDomain Ω₂) {φ f : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ Ω₁) (hbij : BijOn φ Ω₁ Ω₂)
    (hSφ : ∀ z ∈ Ω₁, TauCeti.schwarzian φ z = 0)
    (hf : HarmonicOnNhd f Ω₂) (hloc : IsLocallyUnivalentOn f Ω₂) {z : ℂ} (hz : z ∈ Ω₁) :
    ‖harmonicSchwarzian (f ∘ φ) z‖ / hyperbolicDensity Ω₁ z ^ 2 =
      ‖harmonicSchwarzian f (φ z)‖ / hyperbolicDensity Ω₂ (φ z) ^ 2 := by
  have hd_inv : hyperbolicDensity Ω₂ (φ z) * ‖deriv φ z‖ = hyperbolicDensity Ω₁ z :=
    hyperbolicDensity_comp_bijOn hΩ₁ hΩ₂ hφ_diff hbij hz
  have hdφ_ne : deriv φ z ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hφ_diff hΩ₁.isOpen hbij.injOn hz
  have hf_harm : HarmonicAt f (φ z) := hf (φ z) (hbij.mapsTo hz)
  have hJ : complexJacobian f (φ z) ≠ 0 :=
    (isLocallyUnivalentAt_iff_complexJacobian_ne_zero hf_harm).mp (hloc (φ z) (hbij.mapsTo hz))
  have hS_comp : harmonicSchwarzian (f ∘ φ) z = harmonicSchwarzian f (φ z) * deriv φ z ^ 2 := by
    rw [harmonicSchwarzian_comp_analyticAt hf_harm hJ
      (hφ_diff.analyticAt (hΩ₁.isOpen.mem_nhds hz)) hdφ_ne, hSφ z hz, add_zero]
  rw [hS_comp, norm_mul, norm_pow, ← hd_inv, mul_pow]
  have hne : ‖deriv φ z‖ ≠ 0 := norm_ne_zero_iff.mpr hdφ_ne
  field_simp [hne]

/-- **Conformal invariance of `harmonicSchwarzianNorm` under Schwarzian-zero biholomorphisms**
between hyperbolic domains. -/
theorem harmonicSchwarzianNorm_comp_bijOn {Ω₁ Ω₂ : Set ℂ}
    (hΩ₁ : IsHyperbolicDomain Ω₁) (hΩ₂ : IsHyperbolicDomain Ω₂) {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ Ω₁) (hbij : BijOn φ Ω₁ Ω₂)
    (hSφ : ∀ z ∈ Ω₁, TauCeti.schwarzian φ z = 0)
    {f : ℂ → ℂ} (hf : HarmonicOnNhd f Ω₂) (hloc : IsLocallyUnivalentOn f Ω₂) :
    harmonicSchwarzianNorm (f ∘ φ) Ω₁ = harmonicSchwarzianNorm f Ω₂ := by
  rw [harmonicSchwarzianNorm_def, harmonicSchwarzianNorm_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z hz ↦ le_iSup₂_of_le (φ z) (hbij.mapsTo hz) ?_
    rw [harmonicSchwarzian_comp_ratio_eq hΩ₁ hΩ₂ hφ_diff hbij hSφ hf hloc hz]
  · refine iSup₂_le fun w hw ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
    refine le_iSup₂_of_le z hz ?_
    rw [harmonicSchwarzian_comp_ratio_eq hΩ₁ hΩ₂ hφ_diff hbij hSφ hf hloc hz]

private noncomputable def moebiusFn (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

private lemma moebius_inv_den_ne_zero {a b c d : ℂ} (hD : a * d - b * c ≠ 0)
    {z : ℂ} (hz : c * z + d ≠ 0) :
    (-c) * ((a * z + b) / (c * z + d)) + a ≠ 0 := by
  intro h
  have h1 : (-c) * (a * z + b) + a * (c * z + d) = 0 := by
    calc (-c) * (a * z + b) + a * (c * z + d)
        = ((-c) * ((a * z + b) / (c * z + d)) + a) * (c * z + d) := by field_simp [hz]
      _ = 0 := by rw [h, zero_mul]
  exact hD (by linear_combination h1)

private lemma moebiusFn_comp_inv {a b c d z : ℂ}
    (hz : c * z + d ≠ 0) (hz2 : (-c) * ((a * z + b) / (c * z + d)) + a ≠ 0) :
    moebiusFn d (-b) (-c) a (moebiusFn a b c d z) = z := by
  simp only [moebiusFn]
  rw [div_eq_iff hz2]
  apply mul_right_cancel₀ hz
  have hw : (a * z + b) / (c * z + d) * (c * z + d) = a * z + b := div_mul_cancel₀ _ hz
  calc (d * ((a * z + b) / (c * z + d)) + -b) * (c * z + d)
      = d * ((a * z + b) / (c * z + d) * (c * z + d)) - b * (c * z + d) := by ring
    _ = d * (a * z + b) - b * (c * z + d) := by rw [hw]
    _ = z * ((-c) * (a * z + b) + a * (c * z + d)) := by ring
    _ = z * ((-c) * ((a * z + b) / (c * z + d) * (c * z + d)) + a * (c * z + d)) := by rw [hw]
    _ = z * ((-c) * ((a * z + b) / (c * z + d)) + a) * (c * z + d) := by ring

private lemma moebius_bijOn_image {Ω : Set ℂ} {a b c d : ℂ}
    (hD : a * d - b * c ≠ 0) (hden : ∀ z ∈ Ω, c * z + d ≠ 0) :
    BijOn (fun z ↦ (a * z + b) / (c * z + d)) Ω
      ((fun z ↦ (a * z + b) / (c * z + d)) '' Ω) := by
  refine ⟨mapsTo_image _ Ω, ?_, surjOn_image _ Ω⟩
  intro x hx y hy hxy
  have hix := moebius_inv_den_ne_zero hD (hden x hx)
  have hiy := moebius_inv_den_ne_zero hD (hden y hy)
  have hxy' : moebiusFn a b c d x = moebiusFn a b c d y := hxy
  calc x = moebiusFn d (-b) (-c) a (moebiusFn a b c d x) :=
        (moebiusFn_comp_inv (hden x hx) hix).symm
    _ = moebiusFn d (-b) (-c) a (moebiusFn a b c d y) := by rw [hxy']
    _ = y := moebiusFn_comp_inv (hden y hy) hiy

private lemma moebius_differentiableOn {Ω : Set ℂ} {a b c d : ℂ}
    (hden : ∀ z ∈ Ω, c * z + d ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ (a * z + b) / (c * z + d)) Ω := fun z hz ↦
  ((((differentiableAt_const a).mul differentiableAt_id).add (differentiableAt_const b)).div
    (((differentiableAt_const c).mul differentiableAt_id).add (differentiableAt_const d))
    (hden z hz)).differentiableWithinAt

/-- **Möbius invariance of `harmonicSchwarzianNorm`**: for a hyperbolic domain `Ω` and a
pole-free Möbius transformation `T z = (a * z + b) / (c * z + d)`,
`harmonicSchwarzianNorm (f ∘ T) Ω = harmonicSchwarzianNorm f (T '' Ω)`. -/
theorem harmonicSchwarzianNorm_comp_moebius {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω)
    {a b c d : ℂ} (hD : a * d - b * c ≠ 0) (hden : ∀ z ∈ Ω, c * z + d ≠ 0)
    {f : ℂ → ℂ} (hf : HarmonicOnNhd f ((fun z ↦ (a * z + b) / (c * z + d)) '' Ω))
    (hloc : IsLocallyUnivalentOn f ((fun z ↦ (a * z + b) / (c * z + d)) '' Ω)) :
    harmonicSchwarzianNorm (fun z ↦ f ((a * z + b) / (c * z + d))) Ω =
      harmonicSchwarzianNorm f ((fun z ↦ (a * z + b) / (c * z + d)) '' Ω) := by
  have hΩ' : IsHyperbolicDomain ((fun z ↦ (a * z + b) / (c * z + d)) '' Ω) :=
    isHyperbolicDomain_image_moebius hΩ hD hden
  exact harmonicSchwarzianNorm_comp_bijOn hΩ hΩ' (moebius_differentiableOn hden)
    (moebius_bijOn_image hD hden) (fun z hz ↦ schwarzian_moebius_eq_zero hD (hden z hz)) hf hloc

/-- The **harmonic inner radius of univalence** `Complex.harmonicInnerRadius Ω : ℝ≥0∞` of a
domain `Ω ⊆ ℂ`: the supremum of all `c : ℝ≥0` such that every locally univalent harmonic mapping
`f` on `Ω` with `harmonicSchwarzianNorm f Ω ≤ c` is globally injective on `Ω`. -/
noncomputable def harmonicInnerRadius (Ω : Set ℂ) : ℝ≥0∞ :=
  ⨆ (c : ℝ≥0) (_ : ∀ f : ℂ → ℂ, HarmonicOnNhd f Ω → IsLocallyUnivalentOn f Ω →
    harmonicSchwarzianNorm f Ω ≤ (c : ℝ≥0∞) → InjOn f Ω), (c : ℝ≥0∞)

/-- Definitional formula for `Complex.harmonicInnerRadius`. -/
lemma harmonicInnerRadius_def (Ω : Set ℂ) :
    harmonicInnerRadius Ω =
      ⨆ (c : ℝ≥0) (_ : ∀ f : ℂ → ℂ, HarmonicOnNhd f Ω → IsLocallyUnivalentOn f Ω →
        harmonicSchwarzianNorm f Ω ≤ (c : ℝ≥0∞) → InjOn f Ω), (c : ℝ≥0∞) := by rfl

/-- Any locally univalent harmonic mapping `f` on `Ω` whose harmonic Schwarzian norm is strictly
less than `Complex.harmonicInnerRadius Ω` is globally injective on `Ω`. -/
theorem injOn_of_harmonicSchwarzianNorm_lt {Ω : Set ℂ} {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f Ω) (hloc : IsLocallyUnivalentOn f Ω)
    (hS : harmonicSchwarzianNorm f Ω < harmonicInnerRadius Ω) : InjOn f Ω := by
  rw [harmonicInnerRadius_def] at hS
  obtain ⟨c, hc⟩ := lt_iSup_iff.mp hS
  obtain ⟨hUnic, hc_gt⟩ := lt_iSup_iff.mp hc
  exact hUnic f hf hloc hc_gt.le

/-- **Möbius invariance of the harmonic inner radius**: for any hyperbolic domain `Ω` and any
pole-free Möbius transformation `T z = (a * z + b) / (c * z + d)`,
`harmonicInnerRadius (T '' Ω) = harmonicInnerRadius Ω`. -/
theorem harmonicInnerRadius_congr_moebius {Ω : Set ℂ} (hΩ : IsHyperbolicDomain Ω)
    {a b c d : ℂ} (hD : a * d - b * c ≠ 0) (hden : ∀ z ∈ Ω, c * z + d ≠ 0) :
    harmonicInnerRadius ((fun z ↦ (a * z + b) / (c * z + d)) '' Ω) =
      harmonicInnerRadius Ω := by
  let T : ℂ → ℂ := fun z ↦ (a * z + b) / (c * z + d)
  let S : ℂ → ℂ := fun w ↦ (d * w + (-b)) / ((-c) * w + a)
  let Ω' : Set ℂ := T '' Ω
  have hΩ' : IsHyperbolicDomain Ω' := isHyperbolicDomain_image_moebius hΩ hD hden
  have hD' : d * a - (-b) * (-c) ≠ 0 := by convert hD using 1; ring
  have hden' : ∀ w ∈ Ω', (-c) * w + a ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact moebius_inv_den_ne_zero hD (hden z hz)
  have hT_diff : DifferentiableOn ℂ T Ω := moebius_differentiableOn hden
  have hT_bij : BijOn T Ω Ω' := moebius_bijOn_image hD hden
  have hST_eq : ∀ z ∈ Ω, S (T z) = z := fun z hz ↦
    @moebiusFn_comp_inv a b c d z (hden z hz) (hden' (T z) ⟨z, hz, rfl⟩)
  have hTS_eq : ∀ w ∈ Ω', T (S w) = w := by rintro w ⟨z, hz, rfl⟩; rw [hST_eq z hz]
  have hS_diff : DifferentiableOn ℂ S Ω' := moebius_differentiableOn hden'
  have hS_bij : BijOn S Ω' Ω := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; rwa [hST_eq z hz]
    · intro w₁ hw₁ w₂ hw₂ hw; rw [← hTS_eq w₁ hw₁, ← hTS_eq w₂ hw₂, hw]
    · intro z hz; exact ⟨T z, ⟨z, hz, rfl⟩, hST_eq z hz⟩
  have hST_schwarz : ∀ z ∈ Ω, TauCeti.schwarzian T z = 0 := fun z hz ↦
    schwarzian_moebius_eq_zero hD (hden z hz)
  have hSS_schwarz : ∀ w ∈ Ω', TauCeti.schwarzian S w = 0 := fun w hw ↦
    schwarzian_moebius_eq_zero hD' (hden' w hw)
  have hdT_ne : ∀ z ∈ Ω, deriv T z ≠ 0 := fun z hz ↦
    TauCeti.deriv_ne_zero_of_injOn hT_diff hΩ.isOpen hT_bij.injOn hz
  have hdS_ne : ∀ w ∈ Ω', deriv S w ≠ 0 := fun w hw ↦
    TauCeti.deriv_ne_zero_of_injOn hS_diff hΩ'.isOpen hS_bij.injOn hw
  refine le_antisymm ?_ ?_
  · rw [harmonicInnerRadius_def, harmonicInnerRadius_def]
    refine iSup₂_le fun r hr ↦ le_iSup₂_of_le r ?_ le_rfl
    intro f hf hloc hfS
    have hcomp_norm : harmonicSchwarzianNorm (f ∘ S) Ω' ≤ (r : ℝ≥0∞) := by
      rwa [harmonicSchwarzianNorm_comp_bijOn hΩ' hΩ hS_diff hS_bij hSS_schwarz hf hloc]
    have hinj := hr (f ∘ S)
      (harmonicOnNhd_complex_comp_differentiableOn hΩ'.isOpen hf hS_diff hS_bij.mapsTo)
      (isLocallyUnivalentOn_comp_differentiableOn hΩ'.isOpen hf hloc hS_diff hS_bij.mapsTo hdS_ne)
      hcomp_norm
    intro z₁ hz₁ z₂ hz₂ hz_eq
    have heq : (f ∘ S) (T z₁) = (f ∘ S) (T z₂) := by
      simp only [Function.comp_apply, hST_eq z₁ hz₁, hST_eq z₂ hz₂, hz_eq]
    exact hT_bij.injOn hz₁ hz₂ (hinj ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ heq)
  · rw [harmonicInnerRadius_def, harmonicInnerRadius_def]
    refine iSup₂_le fun r hr ↦ le_iSup₂_of_le r ?_ le_rfl
    intro g hg hloc hgS
    have hcomp_norm : harmonicSchwarzianNorm (g ∘ T) Ω ≤ (r : ℝ≥0∞) := by
      rwa [harmonicSchwarzianNorm_comp_bijOn hΩ hΩ' hT_diff hT_bij hST_schwarz hg hloc]
    have hinj := hr (g ∘ T)
      (harmonicOnNhd_complex_comp_differentiableOn hΩ.isOpen hg hT_diff hT_bij.mapsTo)
      (isLocallyUnivalentOn_comp_differentiableOn hΩ.isOpen hg hloc hT_diff hT_bij.mapsTo hdT_ne)
      hcomp_norm
    rintro w₁ ⟨z₁, hz₁, rfl⟩ w₂ ⟨z₂, hz₂, rfl⟩ hw_eq
    exact congrArg T (hinj hz₁ hz₂ hw_eq)

/-- On any open domain `Ω ⊆ ℂ`, the harmonic inner radius is bounded above by the holomorphic
inner radius (`harmonicInnerRadius Ω ≤ innerRadius Ω`). -/
theorem harmonicInnerRadius_le_innerRadius {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    harmonicInnerRadius Ω ≤ innerRadius Ω := by
  rw [harmonicInnerRadius_def, innerRadius_def]
  refine iSup₂_le fun r hr ↦ le_iSup₂_of_le r ?_ le_rfl
  intro f hf hf_deriv hfS
  have hf_harm : HarmonicOnNhd f Ω := fun z hz ↦ (hf.analyticAt (hΩ.mem_nhds hz)).harmonicAt
  have hf_loc : IsLocallyUnivalentOn f Ω := by
    rw [isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero hf_harm]
    intro z hz
    rw [complexJacobian_of_differentiableAt (hf.differentiableAt (hΩ.mem_nhds hz))]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hf_deriv z hz))
  rw [← harmonicSchwarzianNorm_of_differentiableOn hΩ hf hf_deriv] at hfS
  exact hr f hf_harm hf_loc hfS

/-- **Unit-disc upper bound**: `harmonicInnerRadius (ball (0 : ℂ) 1) ≤ 2`. -/
theorem harmonicInnerRadius_ball_zero_one_le_two :
    harmonicInnerRadius (ball (0 : ℂ) 1) ≤ 2 :=
  (harmonicInnerRadius_le_innerRadius isOpen_ball).trans innerRadius_ball_zero_one_le_two

end NormAndInnerRadius

/-! ### Section 6: Open Conjectures and Non-Vacuity Witnesses -/

section ConjecturesAndWitnesses

/-- **Harmonic Inner Radius Three-Halves Conjecture** (Hernández–Martín 2015, open problem):
the harmonic inner radius of the open unit disc `Metric.ball (0 : ℂ) 1` equals `3 / 2`. -/
def HarmonicInnerRadiusBallEqThreeHalvesConjecture : Prop :=
  harmonicInnerRadius (ball (0 : ℂ) 1) = ENNReal.ofReal (3 / 2)

/-- Definitional unfolding of `Complex.HarmonicInnerRadiusBallEqThreeHalvesConjecture`. -/
lemma harmonicInnerRadiusBallEqThreeHalvesConjecture_def :
    HarmonicInnerRadiusBallEqThreeHalvesConjecture =
      (harmonicInnerRadius (ball (0 : ℂ) 1) = ENNReal.ofReal (3 / 2)) := by rfl

/-- Characterization of `Complex.HarmonicInnerRadiusBallEqThreeHalvesConjecture`. -/
@[simp, grind =]
lemma harmonicInnerRadiusBallEqThreeHalvesConjecture_iff :
    HarmonicInnerRadiusBallEqThreeHalvesConjecture ↔
      harmonicInnerRadius (ball (0 : ℂ) 1) = ENNReal.ofReal (3 / 2) := by rfl

/-- **Harmonic Schwarzian Homeomorphic Extension Conjecture** (open problem):
every locally univalent harmonic mapping `f` on `Metric.ball (0 : ℂ) 1` with
`harmonicSchwarzianNorm f (ball 0 1) ≤ ENNReal.ofReal (3 / 2)` extends to a self-homeomorphism of
the Riemann sphere `OnePoint ℂ`. -/
def HarmonicSchwarzianHomeomorphExtensionConjecture : Prop :=
  ∀ f : ℂ → ℂ,
    HarmonicOnNhd f (ball (0 : ℂ) 1) →
    IsLocallyUnivalentOn f (ball (0 : ℂ) 1) →
    harmonicSchwarzianNorm f (ball (0 : ℂ) 1) ≤ ENNReal.ofReal (3 / 2) →
    ∃ F : OnePoint ℂ ≃ₜ OnePoint ℂ,
      ∀ z ∈ ball (0 : ℂ) 1, F (z : OnePoint ℂ) = (f z : OnePoint ℂ)

/-- Definitional unfolding of `Complex.HarmonicSchwarzianHomeomorphExtensionConjecture`. -/
lemma harmonicSchwarzianHomeomorphExtensionConjecture_def :
    HarmonicSchwarzianHomeomorphExtensionConjecture =
      (∀ f : ℂ → ℂ,
        HarmonicOnNhd f (ball (0 : ℂ) 1) →
        IsLocallyUnivalentOn f (ball (0 : ℂ) 1) →
        harmonicSchwarzianNorm f (ball (0 : ℂ) 1) ≤ ENNReal.ofReal (3 / 2) →
        ∃ F : OnePoint ℂ ≃ₜ OnePoint ℂ,
          ∀ z ∈ ball (0 : ℂ) 1, F (z : OnePoint ℂ) = (f z : OnePoint ℂ)) := by rfl

/-- Characterization of `Complex.HarmonicSchwarzianHomeomorphExtensionConjecture`. -/
@[simp, grind =]
lemma harmonicSchwarzianHomeomorphExtensionConjecture_iff :
    HarmonicSchwarzianHomeomorphExtensionConjecture ↔
      ∀ f : ℂ → ℂ,
        HarmonicOnNhd f (ball (0 : ℂ) 1) →
        IsLocallyUnivalentOn f (ball (0 : ℂ) 1) →
        harmonicSchwarzianNorm f (ball (0 : ℂ) 1) ≤ ENNReal.ofReal (3 / 2) →
        ∃ F : OnePoint ℂ ≃ₜ OnePoint ℂ,
          ∀ z ∈ ball (0 : ℂ) 1, F (z : OnePoint ℂ) = (f z : OnePoint ℂ) := by rfl

/-- Conditional univalence consequence: `HarmonicSchwarzianHomeomorphExtensionConjecture`
implies global injectivity on `Metric.ball (0 : ℂ) 1` for every locally univalent harmonic mapping
`f` with `harmonicSchwarzianNorm f (ball 0 1) ≤ ENNReal.ofReal (3 / 2)`. -/
theorem injOn_of_harmonicSchwarzianHomeomorphExtensionConjecture
    (hconj : HarmonicSchwarzianHomeomorphExtensionConjecture)
    {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hloc : IsLocallyUnivalentOn f (ball (0 : ℂ) 1))
    (hS : harmonicSchwarzianNorm f (ball (0 : ℂ) 1) ≤ ENNReal.ofReal (3 / 2)) :
    InjOn f (ball (0 : ℂ) 1) := by
  obtain ⟨F, hF⟩ := hconj f hf hloc hS
  intro z₁ hz₁ z₂ hz₂ heq
  have hFeq : F (z₁ : OnePoint ℂ) = F (z₂ : OnePoint ℂ) := by
    rw [hF z₁ hz₁, hF z₂ hz₂, heq]
  exact OnePoint.coe_injective (F.injective hFeq)

/-- Conditional lower bound: `HarmonicSchwarzianHomeomorphExtensionConjecture` implies
`ENNReal.ofReal (3 / 2) ≤ harmonicInnerRadius (ball (0 : ℂ) 1)`. -/
theorem le_harmonicInnerRadius_of_homeomorphExtension
    (hconj : HarmonicSchwarzianHomeomorphExtensionConjecture) :
    ENNReal.ofReal (3 / 2) ≤ harmonicInnerRadius (ball (0 : ℂ) 1) := by
  let c : ℝ≥0 := ⟨3 / 2, by norm_num⟩
  have hc_eq : (c : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := (ENNReal.ofReal_coe_nnreal).symm
  rw [← hc_eq, harmonicInnerRadius_def]
  refine le_iSup₂_of_le c ?_ le_rfl
  intro f hf hloc hS
  rw [hc_eq] at hS
  exact injOn_of_harmonicSchwarzianHomeomorphExtensionConjecture hconj hf hloc hS

/-- Positive conformal witness: the identity map has zero harmonic Schwarzian norm on every
set. -/
theorem harmonicSchwarzianNorm_id (Ω : Set ℂ) : harmonicSchwarzianNorm id Ω = 0 := by
  simp [harmonicSchwarzianNorm_def]

/-- Non-conformal affine Beltrami witness: `affineBeltramiMap c` has identically zero harmonic
Schwarzian everywhere on `ℂ`. -/
theorem harmonicSchwarzian_affineBeltramiMap (c z : ℂ) :
    harmonicSchwarzian (affineBeltramiMap c) z = 0 := by
  have hP : harmonicPreSchwarzian (affineBeltramiMap c) = 0 := by
    ext w
    have hJ : (fun u ↦ (complexJacobian (affineBeltramiMap c) u : ℂ)) =
        fun _ ↦ (((1 - ‖c‖ ^ 2) / ‖1 + c‖ ^ 2 : ℝ) : ℂ) := by
      ext u; rw [complexJacobian_affineBeltramiMap]
    rw [harmonicPreSchwarzian_apply, hJ, planarWirtingerDeriv_const, zero_div]
    rfl
  simp [harmonicSchwarzian_apply, hP]

/-- Non-conformal affine Beltrami witness: `affineBeltramiMap c` has zero harmonic Schwarzian norm
on every set `Ω`. -/
theorem harmonicSchwarzianNorm_affineBeltramiMap (c : ℂ) (Ω : Set ℂ) :
    harmonicSchwarzianNorm (affineBeltramiMap c) Ω = 0 := by
  simp [harmonicSchwarzianNorm_def, harmonicSchwarzian_affineBeltramiMap]

private lemma hasDerivAt_quarter_sq (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (4 : ℂ)⁻¹ * w ^ 2) ((2 : ℂ)⁻¹ * z) z := by
  convert (hasDerivAt_pow 2 z).const_mul (4 : ℂ)⁻¹ using 1
  norm_num
  ring

private lemma quarter_conj_sq_data {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    let h : ℂ → ℂ := fun w ↦ w
    let g : ℂ → ℂ := fun w ↦ (4 : ℂ)⁻¹ * w ^ 2
    ((fun w : ℂ ↦ w + (4 : ℂ)⁻¹ * conj (w ^ 2)) =ᶠ[𝓝 z] fun w ↦ h w + conj (g w)) ∧
      AnalyticAt ℂ h z ∧ AnalyticAt ℂ g z ∧ deriv h z ≠ 0 ∧
      ‖deriv g z / deriv h z‖ < 1 ∧ deriv g z / deriv h z = (2 : ℂ)⁻¹ * z := by
  intro h g
  have hdg : deriv g = fun w ↦ (2 : ℂ)⁻¹ * w := funext fun w ↦ (hasDerivAt_quarter_sq w).deriv
  have hdh_fun : deriv h = fun _ ↦ (1 : ℂ) := funext fun w ↦ (hasDerivAt_id w).deriv
  refine ⟨Filter.Eventually.of_forall fun w ↦ by
      simp [h, g, map_mul, map_inv₀, map_ofNat, map_pow],
    analyticAt_id, analyticAt_const.mul (analyticAt_id.pow 2), by simp [hdh_fun], ?_, ?_⟩
  · rw [hdg, hdh_fun, div_one, norm_mul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [mem_ball_zero_iff.mp hz]
  · simp [hdg, hdh_fun]

/-- Exact harmonic pre-Schwarzian of the nonlinear harmonic mapping `z ↦ z + 4⁻¹ * conj (z ^ 2)`
on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicPreSchwarzian_add_quarter_conj_sq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicPreSchwarzian (fun w : ℂ ↦ w + (4 : ℂ)⁻¹ * conj (w ^ 2)) z =
      -(2 : ℂ)⁻¹ * conj ((2 : ℂ)⁻¹ * z) / (1 - (‖(2 : ℂ)⁻¹ * z‖ : ℂ) ^ 2) := by
  obtain ⟨hev, hh, hg, hdh, hω_lt, hωz⟩ := quarter_conj_sq_data hz
  have hform := harmonicPreSchwarzian_add_conj_eq hev hh hg hdh hω_lt
  dsimp only at hform
  have hω_eq : (fun w ↦ deriv (fun u : ℂ ↦ (4 : ℂ)⁻¹ * u ^ 2) w / deriv (fun u : ℂ ↦ u) w) =
      fun w ↦ (2 : ℂ)⁻¹ * w := by
    ext w
    rw [(hasDerivAt_quarter_sq w).deriv, (hasDerivAt_id' w).deriv, div_one]
  have hd_h : logDeriv (deriv (fun u : ℂ ↦ u)) z = 0 := by
    simp [logDeriv_apply, show deriv (fun u : ℂ ↦ u) = fun _ ↦ (1 : ℂ) by
      ext w; exact (hasDerivAt_id' w).deriv]
  have hd_ω : deriv (fun w : ℂ ↦ (2 : ℂ)⁻¹ * w) z = (2 : ℂ)⁻¹ := by simp
  rw [hform, hω_eq, hωz, hd_h, hd_ω, zero_sub]
  ring

/-- Exact harmonic Schwarzian of the nonlinear harmonic mapping `z ↦ z + 4⁻¹ * conj (z ^ 2)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem harmonicSchwarzian_add_quarter_conj_sq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicSchwarzian (fun w : ℂ ↦ w + (4 : ℂ)⁻¹ * conj (w ^ 2)) z =
      -(3 / 2 : ℂ) *
        ((2 : ℂ)⁻¹ * conj ((2 : ℂ)⁻¹ * z) / (1 - (‖(2 : ℂ)⁻¹ * z‖ : ℂ) ^ 2)) ^ 2 := by
  obtain ⟨hev, hh, hg, hdh, hω_lt, hωz⟩ := quarter_conj_sq_data hz
  have hform := harmonicSchwarzian_add_conj_eq hev hh hg hdh hω_lt
  dsimp only at hform
  have hω_eq : (fun w ↦ deriv (fun u : ℂ ↦ (4 : ℂ)⁻¹ * u ^ 2) w / deriv (fun u : ℂ ↦ u) w) =
      fun w ↦ (2 : ℂ)⁻¹ * w := by
    ext w
    rw [(hasDerivAt_quarter_sq w).deriv, (hasDerivAt_id' w).deriv, div_one]
  have hSh : TauCeti.schwarzian (fun u : ℂ ↦ u) z = 0 := by
    simpa using TauCeti.schwarzian_affine 1 0 z
  have hd_h : logDeriv (deriv (fun u : ℂ ↦ u)) z = 0 := by
    simp [logDeriv_apply, show deriv (fun u : ℂ ↦ u) = fun _ ↦ (1 : ℂ) by
      ext w; exact (hasDerivAt_id' w).deriv]
  have hd_ω : deriv (fun w : ℂ ↦ (2 : ℂ)⁻¹ * w) z = (2 : ℂ)⁻¹ := by simp
  have hd2_ω : iteratedDeriv 2 (fun w : ℂ ↦ (2 : ℂ)⁻¹ * w) z = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun w : ℂ ↦ (2 : ℂ)⁻¹ * w) = fun _ ↦ (2 : ℂ)⁻¹ := by
      ext w; simp
    rw [hd1, deriv_const]
  rw [hform, hω_eq, hωz, hSh, hd_h, hd_ω, hd2_ω]
  ring

/-- Non-vanishing witness: `z ↦ z + 4⁻¹ * conj (z ^ 2)` has nonzero harmonic Schwarzian at
`1 / 2 ∈ Metric.ball (0 : ℂ) 1`. -/
theorem harmonicSchwarzian_add_quarter_conj_sq_ne_zero :
    harmonicSchwarzian (fun w : ℂ ↦ w + (4 : ℂ)⁻¹ * conj (w ^ 2)) (1 / 2 : ℂ) ≠ 0 := by
  have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  rw [harmonicSchwarzian_add_quarter_conj_sq hz]
  norm_num

/-- Negative boundary witness: a constant map has zero totalized harmonic Schwarzian norm on the
unit disc yet fails `IsLocallyUnivalentOn`, showing why `IsLocallyUnivalentOn` is essential in
`HarmonicSchwarzianHomeomorphExtensionConjecture`. -/
theorem not_isLocallyUnivalentOn_const_ball (c : ℂ) :
    ¬ IsLocallyUnivalentOn (fun _ : ℂ ↦ c) (ball (0 : ℂ) 1) := by
  intro hloc
  have hharm : HarmonicOnNhd (fun _ : ℂ ↦ c) (ball (0 : ℂ) 1) := harmonicOnNhd_const c
  have hJ := (isLocallyUnivalentOn_iff_forall_complexJacobian_ne_zero hharm).mp hloc 0
    (mem_ball_self one_pos)
  simp [complexJacobian_apply] at hJ

end ConjecturesAndWitnesses

end Complex
