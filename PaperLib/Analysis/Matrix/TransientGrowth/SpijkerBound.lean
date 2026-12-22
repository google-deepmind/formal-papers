/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum

import PaperLib.Analysis.Matrix.HenriciPerturbation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Normal Pseudospectra, Numerical-Range Resolvent Bounds, and Spijker's Inequality

For finite-dimensional square complex matrices `A : Matrix ι ι ℂ`, this module develops the
resolvent, pseudospectral, and rational integral estimates needed for the general $N \times N$
continuous-time Kreiss matrix theorem:

- **Normal pseudospectrum & Kreiss constant**:
  `Matrix.mem_pseudospectrum_iff_exists_norm_sub_lt_of_isStarNormal` identifies the open
  $\varepsilon$-pseudospectrum of a normal matrix with the $\varepsilon$-neighborhood of its
  spectrum, and `Matrix.kreissConst_eq_one_of_isStarNormal_of_spectralAbscissa_nonpos` proves
  $\mathcal{K}(A) = 1$ for every normal matrix with $\alpha(A) \le 0$.
- **Numerical-range resolvent estimate**:
  `Matrix.l2_opNorm_inv_sub_le_inv_re_sub_reactivity` proves
  $\|(z I - A)^{-1}\|_{2 \to 2} \le (\Re z - r(A))^{-1}$ whenever $\Re z > r(A)$,
  yielding $\alpha_\varepsilon(A) \le r(A) + \varepsilon$
  (`Matrix.pseudospectralAbscissa_le_reactivity_add`), together with the Hurwitz shift monotonicity
  `Matrix.kreissConst_sub_ofReal_smul_one_le`.
- **Spijker's resolvent integral inequality**:
  `Matrix.spijker_resolvent_integral_le` combines Cramer's adjugate representation of
  $\langle u, (z I - A)^{-1} v \rangle$, Crofton circular averaging, and finite-interval
  total-variation root counting to prove
  $$\int_{-R}^{R} |\langle u, ((\sigma + i y) I - A)^{-2} v \rangle| \, dy \le
    2 \pi |\iota| \frac{\mathcal{K}(A)}{\sigma}$$
  for every Hurwitz-stable matrix `A`, unit vectors `u, v`, `σ > 0`, and `R ≥ 0`.

## Main declarations

- `Matrix.mem_pseudospectrum_iff_exists_norm_sub_lt_of_isStarNormal`,
  `Matrix.l2_opNorm_inv_sub_le_inv_re_sub_reactivity`,
  `Matrix.pseudospectralAbscissa_le_reactivity_add`,
  `Matrix.kreissConst_eq_one_of_isStarNormal_of_spectralAbscissa_nonpos`,
  `Matrix.kreissConst_sub_ofReal_smul_one_le`.
- `Matrix.spijker_resolvent_integral_le`.

## References

* Bikashkali Midya, *Topological directed amplification*, arXiv:2206.11879 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Polynomial Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Normal Pseudospectra, Numerical-Range Resolvent Bounds, and Kreiss Shifts -/

section NormalAndNumerical

/-- For a normal complex matrix `A`, `z ∈ A.pseudospectrum ε` if and only if `0 < ε` and `z` lies
strictly within distance `ε` of `spectrum ℂ A`. -/
theorem mem_pseudospectrum_iff_exists_norm_sub_lt_of_isStarNormal (A : Matrix ι ι ℂ)
    [IsStarNormal A] {ε : ℝ} {z : ℂ} :
    z ∈ A.pseudospectrum ε ↔ 0 < ε ∧ ∃ lam ∈ spectrum ℂ A, ‖z - lam‖ < ε := by
  constructor
  · intro hz
    have hε : 0 < ε := by
      rw [mem_pseudospectrum_iff] at hz
      exact hz.1
    obtain ⟨E, hElt, hspec⟩ := (mem_pseudospectrum_iff_exists_add_spectrum).mp hz
    obtain ⟨lam, hlam, hdist⟩ := exists_mem_spectrum_norm_sub_le_of_isStarNormal hspec
    refine ⟨hε, lam, hlam, ?_⟩
    rw [norm_sub_rev]
    exact hdist.trans_lt hElt
  · rintro ⟨hε, lam, hlam, hlt⟩
    have hne_idx : Nonempty ι := by
      by_contra! hempty
      have : IsEmpty ι := hempty
      simp [spectrum.of_subsingleton] at hlam
    refine (mem_pseudospectrum_iff_exists_add_spectrum).mpr ?_
    refine ⟨(z - lam) • (1 : Matrix ι ι ℂ), ?_, ?_⟩
    · rw [← l2_opNorm_toEuclideanCLM, map_smul, map_one, norm_smul]
      change ‖z - lam‖ * ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)‖ < ε
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans_lt hlt
    · have hmat : z • (1 : Matrix ι ι ℂ) - (A + (z - lam) • (1 : Matrix ι ι ℂ)) =
          lam • (1 : Matrix ι ι ℂ) - A := by
        rw [sub_smul]
        abel
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, hmat,
        ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff]
      exact hlam

/-- **Numerical-range resolvent estimate**: if `A.reactivity < z.re`,
then `z • 1 - A` is invertible and `‖(z • 1 - A)⁻¹‖ ≤ (z.re - A.reactivity)⁻¹`. -/
theorem l2_opNorm_inv_sub_le_inv_re_sub_reactivity (A : Matrix ι ι ℂ) {z : ℂ}
    (hz : A.reactivity < z.re) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - A) ∧
      ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ (z.re - A.reactivity)⁻¹ := by
  have hgap : 0 < z.re - A.reactivity := sub_pos.mpr hz
  have hlow : ∀ x : EuclideanSpace ℂ ι,
      (z.re - A.reactivity) * ‖x‖ ^ 2 ≤
        RCLike.re ⟪x, (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x⟫_ℂ := by
    intro x
    have hone : (1 : Matrix ι ι ℂ).toEuclideanLin x = x := by
      rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply]
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hone, inner_sub_right,
      inner_smul_right, inner_self_eq_norm_sq_to_K, map_sub]
    have hre1 : (z * ((‖x‖ : ℂ) ^ 2)).re = z.re * ‖x‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    have hre2 : RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ ≤ A.reactivity * ‖x‖ ^ 2 :=
      re_inner_le_reactivity A x
    change (z.re - A.reactivity) * ‖x‖ ^ 2 ≤
      (z * ((‖x‖ : ℂ) ^ 2)).re - RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ
    rw [hre1]
    nlinarith
  have hinj : Function.Injective (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 := hlow x
    rw [hx, inner_zero_right, map_zero] at h1
    have hsq : ‖x‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm0 : ‖x‖ = 0 := by nlinarith [norm_nonneg x, sq_nonneg ‖x‖]
    exact norm_eq_zero.mp hnorm0
  have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hlin : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin (WithLp.toLp 2 v) = 0 := by
      apply WithLp.ofLp_injective 2
      rw [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp]
      exact hv
    exact hv0 (congrArg WithLp.ofLp (hinj (hlin.trans (map_zero _).symm)))
  refine ⟨hunit, ?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hgap.le) fun y ↦ ?_
  let R := (z • (1 : Matrix ι ι ℂ) - A)⁻¹
  let x := R.toEuclideanLin y
  have hmul : (z • (1 : Matrix ι ι ℂ) - A) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hy : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin x = y := by
    change (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin (R.toEuclideanLin y) = y
    have hm := congrArg (fun M : Matrix ι ι ℂ ↦ M.toEuclideanLin y) hmul
    simpa [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, toLpLin_one] using hm
  have h1 := hlow x
  rw [hy] at h1
  have h2 : RCLike.re ⟪x, y⟫_ℂ ≤ ‖x‖ * ‖y‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm x y)
  have h3 : (z.re - A.reactivity) * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := h1.trans h2
  rcases eq_or_ne x 0 with hx0 | hxne
  · simp only [toEuclideanCLM_apply]
    change ‖x‖ ≤ (z.re - A.reactivity)⁻¹ * ‖y‖
    rw [hx0, norm_zero]
    positivity
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have h4 : (z.re - A.reactivity) * ‖x‖ ≤ ‖y‖ := by
      have hmul' := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hxpos.le)
      have hl : (z.re - A.reactivity) * ‖x‖ ^ 2 * ‖x‖⁻¹ = (z.re - A.reactivity) * ‖x‖ := by
        field_simp [hxpos.ne']
      have hr : ‖x‖ * ‖y‖ * ‖x‖⁻¹ = ‖y‖ := by
        field_simp [hxpos.ne']
      linarith [hl, hr]
    change ‖x‖ ≤ (z.re - A.reactivity)⁻¹ * ‖y‖
    exact (le_inv_mul_iff₀ hgap).mpr h4

/-- For `0 < ε` and `[Nonempty ι]`, `A.pseudospectralAbscissa ε ≤ A.reactivity + ε`. -/
theorem pseudospectralAbscissa_le_reactivity_add [Nonempty ι] (A : Matrix ι ι ℂ) {ε : ℝ}
    (hε : 0 < ε) : A.pseudospectralAbscissa ε ≤ A.reactivity + ε := by
  have hne : (A.pseudospectrum ε).Nonempty := by
    obtain ⟨μ, hμ, _⟩ := exists_mem_spectrum_re_eq_spectralAbscissa A
    rw [toComplex_complex] at hμ
    exact ⟨μ, spectrum_subset_pseudospectrum A hε hμ⟩
  rw [pseudospectralAbscissa_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  by_contra! hgt
  have hzre : A.reactivity < z.re := by linarith
  obtain ⟨_, hres⟩ := l2_opNorm_inv_sub_le_inv_re_sub_reactivity A hzre
  have hz_notin : z ∉ spectrum ℂ A := by
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not]
  have hlt : (z.re - A.reactivity)⁻¹ < ε⁻¹ := inv_strictAnti₀ hε (by linarith)
  rw [mem_pseudospectrum_iff] at hz
  rcases hz with ⟨_, hspec | hnorm⟩
  · exact hz_notin hspec
  · linarith [hnorm, hres, hlt]

/-- For every normal complex matrix `A` on a nonempty finite index type with
`A.spectralAbscissa ≤ 0`, the Kreiss constant equals `1`. -/
theorem kreissConst_eq_one_of_isStarNormal_of_spectralAbscissa_nonpos [Nonempty ι]
    (A : Matrix ι ι ℂ) [IsStarNormal A] (hsa : A.spectralAbscissa ≤ 0) :
    A.kreissConst = 1 := by
  have hle : ∀ ε : ℝ, 0 < ε → A.pseudospectralAbscissa ε / ε ≤ 1 := fun ε hε ↦ by
    refine (div_le_one hε).mpr ?_
    have hne : (A.pseudospectrum ε).Nonempty := by
      obtain ⟨μ, hμ, _⟩ := exists_mem_spectrum_re_eq_spectralAbscissa A
      rw [toComplex_complex] at hμ
      exact ⟨μ, spectrum_subset_pseudospectrum A hε hμ⟩
    rw [pseudospectralAbscissa_def]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, lam, hlam, hlt⟩ :=
      (mem_pseudospectrum_iff_exists_norm_sub_lt_of_isStarNormal A).mp hz
    have hre1 : (z - lam).re ≤ ‖z - lam‖ := RCLike.re_le_norm (z - lam)
    have hre2 : lam.re ≤ A.spectralAbscissa := by
      simpa [spectralAbscissa_complex_eq] using
        re_le_spectralAbscissa (A := A) (by simpa [toComplex_complex] using hlam)
    simp only [Complex.sub_re] at hre1
    linarith
  have hbdd : BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0) :=
    ⟨1, by rintro _ ⟨ε, hε, rfl⟩; exact hle ε hε⟩
  refine le_antisymm ?_ (one_le_kreissConst_of_bddAbove A hbdd)
  rw [kreissConst_def]
  refine csSup_le ⟨A.pseudospectralAbscissa 1 / 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨ε, hε, rfl⟩
  exact hle ε hε

/-- Shifting a Kreiss-bounded matrix into the left half-plane by `-δ • 1` (`0 < δ`) does not
increase its Kreiss constant, and makes it Hurwitz stable. -/
theorem kreissConst_sub_ofReal_smul_one_le (A : Matrix ι ι ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0))
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ μ ∈ spectrum ℂ (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)), μ.re < 0) ∧
      (A - (δ : ℂ) • (1 : Matrix ι ι ℂ)).kreissConst ≤ A.kreissConst := by
  have hspec_res := (forall_pseudospectralAbscissa_div_le_iff A A.kreissConst_nonneg).mp
    fun ε hε ↦ by rw [kreissConst_def]; exact le_csSup hbdd ⟨ε, hε, rfl⟩
  let Aδ : Matrix ι ι ℂ := A - (δ : ℂ) • (1 : Matrix ι ι ℂ)
  have hspec_δ : ∀ μ ∈ spectrum ℂ Aδ, μ.re < 0 := fun μ hμ ↦ by
    have hmem : μ + (δ : ℂ) ∈ spectrum ℂ A := by
      have heq : (μ + (δ : ℂ)) • (1 : Matrix ι ι ℂ) - A = μ • 1 - Aδ := by
        simp only [Aδ]; rw [add_smul]; abel
      rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, heq,
        ← Algebra.algebraMap_eq_smul_one, ← spectrum.mem_iff]
    have hre := hspec_res.1 (μ + (δ : ℂ)) hmem
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    linarith
  refine ⟨hspec_δ, ?_⟩
  rw [kreissConst_def]
  refine csSup_le ⟨Aδ.pseudospectralAbscissa 1 / 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨ε, hε, rfl⟩
  refine (forall_pseudospectralAbscissa_div_le_iff Aδ A.kreissConst_nonneg).mpr
    ⟨fun μ hμ ↦ (hspec_δ μ hμ).le, fun z hzre ↦ ?_⟩ ε hε
  have hzeq : z • (1 : Matrix ι ι ℂ) - Aδ = (z + (δ : ℂ)) • (1 : Matrix ι ι ℂ) - A := by
    simp only [Aδ]; rw [add_smul]; abel
  have hzδ_re : 0 < (z + (δ : ℂ)).re := by simp; linarith
  have hres := hspec_res.2 (z + (δ : ℂ)) hzδ_re
  rw [hzeq]
  calc z.re * ‖((z + (δ : ℂ)) • 1 - A)⁻¹‖
    _ ≤ (z + (δ : ℂ)).re * ‖((z + (δ : ℂ)) • 1 - A)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (by simp; linarith) (norm_nonneg _)
    _ ≤ A.kreissConst := hres

end NormalAndNumerical

/-! ### Spijker Rational Integral Inequality and Crofton Averaging -/

section SpijkerIntegral

private lemma integral_zero_two_pi_abs_cos_sub (α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (α - θ)| = 4 := by
  have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (α - θ)| =
      ∫ u in (α - 2 * Real.pi)..α, |Real.cos u| := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ |Real.cos u|) α
      (a := 0) (b := 2 * Real.pi)
    simpa only [sub_zero] using h1
  have hper : Function.Periodic (fun u : ℝ ↦ |Real.cos u|) (2 * Real.pi) := fun u ↦ by
    simp only [Real.cos_add_two_pi]
  have hint_per : ∫ u in (α - 2 * Real.pi)..α, |Real.cos u| =
      ∫ u in (0 : ℝ)..(2 * Real.pi), |Real.cos u| := by
    have h2 := hper.intervalIntegral_add_eq (α - 2 * Real.pi) 0
    simp only [sub_add_cancel, zero_add] at h2
    exact h2
  rw [hsub, hint_per]
  have h01 : ∫ u in (0 : ℝ)..(Real.pi / 2), |Real.cos u| = 1 := by
    have heq : Set.EqOn (fun u : ℝ ↦ |Real.cos u|) Real.cos
        (Set.uIcc 0 (Real.pi / 2)) := fun u hu ↦ by
      rw [Set.uIcc_of_le (by positivity)] at hu
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩)
    rw [intervalIntegral.integral_congr heq, integral_cos, Real.sin_pi_div_two, Real.sin_zero,
      sub_zero]
  have h12 : ∫ u in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos u| = 2 := by
    have heq : Set.EqOn (fun u : ℝ ↦ |Real.cos u|) (fun u : ℝ ↦ -Real.cos u)
        (Set.uIcc (Real.pi / 2) (3 * Real.pi / 2)) := fun u hu ↦ by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
      have hneg : Real.cos u ≤ 0 := by
        have hs : Real.cos u = -Real.cos (u - Real.pi) := by
          rw [Real.cos_sub_pi, neg_neg]
        rw [hs, neg_nonpos]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact abs_of_nonpos hneg
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_neg, integral_cos,
      show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
    ring
  have h23 : ∫ u in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos u| = 1 := by
    have heq : Set.EqOn (fun u : ℝ ↦ |Real.cos u|) Real.cos
        (Set.uIcc (3 * Real.pi / 2) (2 * Real.pi)) := fun u hu ↦ by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
      have hnonneg : 0 ≤ Real.cos u := by
        rw [← Real.cos_two_pi_sub]
        exact Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [hu.2, Real.pi_pos], by linarith [hu.1, Real.pi_pos]⟩
      exact abs_of_nonneg hnonneg
    rw [intervalIntegral.integral_congr heq, integral_cos, Real.sin_two_pi,
      show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
    ring
  have hint_c : Continuous (fun u : ℝ ↦ |Real.cos u|) := Real.continuous_cos.abs
  have ha1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_c.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hint_c.intervalIntegrable (μ := volume) (Real.pi / 2) (3 * Real.pi / 2))
  have ha2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_c.intervalIntegrable (μ := volume) 0 (3 * Real.pi / 2))
    (hint_c.intervalIntegrable (μ := volume) (3 * Real.pi / 2) (2 * Real.pi))
  rw [← ha2, ← ha1, h01, h12, h23]
  norm_num

private lemma crofton_complex_norm (w : ℂ) :
    4 * ‖w‖ = ∫ θ in (0 : ℝ)..(2 * Real.pi), |(Complex.exp (-Complex.I * θ) * w).re| := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let α : ℝ := Complex.arg w
    have hw_eq : w = (‖w‖ : ℂ) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I) := by
      have hnorm := Complex.norm_mul_exp_arg_mul_I w
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hnorm
      exact hnorm.symm
    have hre : ∀ θ : ℝ, (Complex.exp (-Complex.I * θ) * w).re = ‖w‖ * Real.cos (α - θ) := by
      intro θ
      have hexp : Complex.exp (-Complex.I * θ) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast
        ring
      conv_lhs => rw [hw_eq, hexp]
      simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one, zero_add]
      have h1 := Real.cos_sub α θ
      nlinarith
    simp_rw [hre, abs_mul, abs_of_nonneg hwpos.le, intervalIntegral.integral_const_mul,
      integral_zero_two_pi_abs_cos_sub α, mul_comm ‖w‖ 4]

private lemma adjugate_poly_natDegree_lt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hk : 0 < Fintype.card κ) (A : Matrix κ κ ℂ) (i j : κ) :
    ((Matrix.scalar κ Polynomial.X - A.map Polynomial.C).adjugate i j).natDegree <
      Fintype.card κ := by
  let B : Matrix κ κ ℂ[X] := Matrix.scalar κ Polynomial.X - A.map Polynomial.C
  change (B.adjugate i j).natDegree < Fintype.card κ
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := Fintype.card κ - 1)
    fun σ _ ↦ ?_).trans_lt (by omega)
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  have hsplit : (∏ k : κ, (B.updateRow j (Pi.single i (1 : ℂ[X]))) (σ k) k) =
      ((Pi.single i (1 : ℂ[X]) : κ → ℂ[X]) (σ.symm j)) *
        ∏ k ∈ Finset.univ.erase (σ.symm j),
          (B.updateRow j (Pi.single i (1 : ℂ[X]))) (σ k) k := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm j)),
      σ.apply_symm_apply, Matrix.updateRow_self]
  rw [hsplit]
  have hsingle : ((Pi.single i (1 : ℂ[X]) : κ → ℂ[X]) (σ.symm j)).natDegree = 0 := by
    by_cases h : i = σ.symm j <;> simp [h]
  have hprod_le : (∏ k ∈ Finset.univ.erase (σ.symm j),
      (B.updateRow j (Pi.single i (1 : ℂ[X]))) (σ k) k).natDegree ≤ Fintype.card κ - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ k ∈ Finset.univ.erase (σ.symm j),
          ((B.updateRow j (Pi.single i (1 : ℂ[X]))) (σ k) k).natDegree
      _ ≤ ∑ _k ∈ Finset.univ.erase (σ.symm j), (1 : ℕ) := by
          refine Finset.sum_le_sum fun k hk' ↦ ?_
          have hkj : k ≠ σ.symm j := (Finset.mem_erase.mp hk').1
          have hsk : σ k ≠ j := fun h ↦ hkj (by rw [← h, σ.symm_apply_apply])
          rw [Matrix.updateRow_ne hsk]
          simp only [B, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
            Matrix.map_apply]
          exact (Polynomial.natDegree_sub_le _ _).trans (by split_ifs <;> simp)
      _ = (Finset.univ.erase (σ.symm j)).card := by simp
      _ = Fintype.card κ - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hm := (Polynomial.natDegree_mul_le).trans (add_le_add hsingle.le hprod_le)
  omega

private lemma exists_poly_rat_of_resolvent (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    ∃ P : ℂ[X], (Fintype.card ι = 0 → P = 0) ∧
      (0 < Fintype.card ι → P.natDegree < Fintype.card ι) ∧
      ∀ z : ℂ, A.charpoly.eval z ≠ 0 →
        ⟪u, ((z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin v⟫_ℂ =
          P.eval z / A.charpoly.eval z := by
  let B : Matrix ι ι ℂ[X] := Matrix.scalar ι Polynomial.X - A.map Polynomial.C
  let P : ℂ[X] := ∑ i : ι, ∑ j : ι,
    Polynomial.C (starRingEnd ℂ (u.ofLp i) * v.ofLp j) * B.adjugate i j
  refine ⟨P, ?_, ?_, ?_⟩
  · intro h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp [P]
  · intro hpos
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := Fintype.card ι - 1)
      fun i _ ↦ ?_).trans_lt (by omega)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact Nat.le_pred_of_lt
      ((Polynomial.natDegree_C_mul_le _ _).trans_lt (adjugate_poly_natDegree_lt hpos A i j))
  · intro z hz
    have hdet : (z • (1 : Matrix ι ι ℂ) - A).det = A.charpoly.eval z := by
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    have hB_map : B.map (Polynomial.evalRingHom z) = z • (1 : Matrix ι ι ℂ) - A := by
      ext i j
      by_cases hij : i = j <;> simp [B, hij]
    have hadj_map : (B.adjugate).map (Polynomial.evalRingHom z) =
        (z • (1 : Matrix ι ι ℂ) - A).adjugate := by
      rw [← hB_map]
      exact RingHom.map_adjugate (Polynomial.evalRingHom z) B
    have hinv_entry : ∀ i j : ι,
        ((z • (1 : Matrix ι ι ℂ) - A)⁻¹) i j =
          (B.adjugate i j).eval z / A.charpoly.eval z := fun i j ↦ by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
        hdet, div_eq_inv_mul, ← hadj_map]
      rfl
    have hinner : ⟪u, ((z • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin v⟫_ℂ =
        ∑ i : ι, ∑ j : ι, (starRingEnd ℂ (u.ofLp i) * v.ofLp j) *
          ((z • (1 : Matrix ι ι ℂ) - A)⁻¹ i j) := by
      simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
        RCLike.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hP_eval : P.eval z =
        ∑ i : ι, ∑ j : ι,
          (starRingEnd ℂ (u.ofLp i) * v.ofLp j) * (B.adjugate i j).eval z := by
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom z, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RingHom.map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [hinner, hP_eval, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hinv_entry, mul_div_assoc']

private noncomputable def realPartPoly (f : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (f.natDegree + 1), Polynomial.C ((f.coeff k).re) * Polynomial.X ^ k

private lemma realPartPoly_eval (f : ℂ[X]) (y : ℝ) :
    (realPartPoly f).eval y = (f.eval (y : ℂ)).re := by
  rw [realPartPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [f.eval_eq_sum_range]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : ((y : ℂ) ^ k).re = y ^ k := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hi : ((y : ℂ) ^ k).im = 0 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  rw [Complex.mul_re, hc, hi, mul_zero, sub_zero]

private lemma realPartPoly_natDegree_le (f : ℂ[X]) :
    (realPartPoly f).natDegree ≤ f.natDegree := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hk

private lemma realPartPoly_coeff (f : ℂ[X]) (k : ℕ) :
    (realPartPoly f).coeff k = (f.coeff k).re := by
  rw [realPartPoly, ← Polynomial.lcoeff_apply k, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < f.natDegree + 1
  · rw [Finset.sum_eq_single k
      (fun b _ hbk ↦ by split_ifs with h <;> [exact absurd h.symm hbk; rfl])
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · rw [Finset.sum_eq_zero]
    · have hkgt : f.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkgt, Complex.zero_re]
    · intro b hb
      have hbk : b ≠ k := by
        rw [Finset.mem_range] at hb
        omega
      split_ifs with h
      · exact absurd h.symm hbk
      · rfl

private lemma eval_map_conj_real (q : ℂ[X]) (y : ℝ) :
    (q.map (starRingEnd ℂ)).eval (y : ℂ) = starRingEnd ℂ (q.eval (y : ℂ)) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [map_mul, map_pow, Complex.conj_ofReal]

private lemma intervalIntegral_abs_deriv_rat_le_of_fin_roots {n : ℕ} (hn : 0 < n)
    (N D : ℝ[X]) (hN_deg : N.natDegree < 2 * n) (hD_deg : D.natDegree = 2 * n)
    (hD_pos : ∀ y : ℝ, 0 < D.eval y) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ y : ℝ, |N.eval y / D.eval y| ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in (-R)..R, |deriv (fun t : ℝ ↦ N.eval t / D.eval t) y| ≤ 4 * (n : ℝ) * M := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp only [neg_zero, intervalIntegral.integral_same]
    positivity
  let φ : ℝ → ℝ := fun y ↦ N.eval y / D.eval y
  have hφ_deriv : ∀ y : ℝ, HasDerivAt φ
      ((N.derivative.eval y * D.eval y - N.eval y * D.derivative.eval y) / D.eval y ^ 2) y :=
    fun y ↦ (N.hasDerivAt y).div (D.hasDerivAt y) (hD_pos y).ne'
  have hφ_cont : Continuous φ :=
    N.continuous.div D.continuous fun y ↦ (hD_pos y).ne'
  let W : ℝ[X] := N.derivative * D - N * D.derivative
  have hderiv_eq : ∀ y : ℝ, deriv φ y = W.eval y / D.eval y ^ 2 := fun y ↦ by
    rw [(hφ_deriv y).deriv]
    simp [W]
  have hderiv_cont : Continuous (fun y : ℝ ↦ |deriv φ y|) := by
    have hcont : Continuous (fun y : ℝ ↦ W.eval y / D.eval y ^ 2) :=
      W.continuous.div (D.continuous.pow 2) fun y ↦ pow_ne_zero 2 (hD_pos y).ne'
    simpa only [hderiv_eq] using hcont.abs
  by_cases hW0 : W = 0
  · have hzero : ∫ y in (-R)..R, |deriv φ y| = 0 := by
      refine intervalIntegral.integral_zero_ae (.of_forall fun y _ ↦ ?_)
      simp [hderiv_eq, hW0]
    rw [hzero]
    positivity
  let S : Finset ℝ := (W.roots.toFinset.filter (fun y ↦ y ∈ Set.Ioo (-R) R)) ∪ {-R, R}
  let t : List ℝ := S.sort (· ≤ ·)
  have ht_mem : ∀ x, x ∈ t ↔ x ∈ S := fun x ↦ Finset.mem_sort _
  have ht_le : t.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have ht_nodup : t.Nodup := S.sort_nodup (· ≤ ·)
  have ht_sorted : t.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp ht_le i j hi hj hij)
        (fun h ↦ absurd (ht_nodup.getElem_inj_iff.mp h) hij.ne)
  have ht_nonempty : t ≠ [] := by
    intro hemp
    have : R ∈ t := (ht_mem R).mpr (Finset.mem_union_right _ (by simp))
    rw [hemp] at this
    simp at this
  have ht_len : 2 ≤ t.length := by
    have h1 : -R ∈ t := (ht_mem (-R)).mpr (Finset.mem_union_right _ (by simp))
    have h2 : R ∈ t := (ht_mem R).mpr (Finset.mem_union_right _ (by simp))
    have hne : -R ≠ R := by linarith
    by_contra! hlt
    have hlen1 : t.length = 1 := by
      have := List.length_pos_of_ne_nil ht_nonempty
      omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
    rw [hx, List.mem_singleton] at h1 h2
    exact hne (h1.trans h2.symm)
  let k : ℕ := t.length - 1
  have hk_pos : 0 < k := by omega
  have ht_head : t[0]'(by omega) = -R := by
    have hle : ∀ x ∈ S, -R ≤ x := by
      intro x hx
      simp only [S, Finset.mem_union, Finset.mem_filter, Multiset.mem_toFinset,
        Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨_, hxI⟩ | rfl | rfl
      · exact hxI.1.le
      · exact le_rfl
      · linarith
    have h0_mem : t[0]'(by omega) ∈ S := (ht_mem _).mp (List.getElem_mem _)
    have hm_mem : -R ∈ t := (ht_mem _).mpr (Finset.mem_union_right _ (by simp))
    obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp hm_mem
    have hle1 : -R ≤ t[0]'(by omega) := hle _ h0_mem
    have hle2 : t[0]'(by omega) ≤ t[j]'hj := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp ht_sorted 0 j (by omega) hj hjpos).le
    linarith
  have ht_last : t[k]'(by omega) = R := by
    have hle : ∀ x ∈ S, x ≤ R := by
      intro x hx
      simp only [S, Finset.mem_union, Finset.mem_filter, Multiset.mem_toFinset,
        Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨_, hxI⟩ | rfl | rfl
      · exact hxI.2.le
      · linarith
      · exact le_rfl
    have hk_mem : t[k]'(by omega) ∈ S := (ht_mem _).mp (List.getElem_mem _)
    have hR_mem : R ∈ t := (ht_mem _).mpr (Finset.mem_union_right _ (by simp))
    obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp hR_mem
    have hle1 : t[k]'(by omega) ≤ R := hle _ hk_mem
    have hle2 : t[j]'hj ≤ t[k]'(by omega) := by
      rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | hjk
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp ht_sorted j k hj (by omega) hjk).le
    linarith
  let pts : Fin (k + 1) → ℝ := fun j ↦ t[j.val]'(by omega)
  have hpts0 : pts 0 = -R := ht_head
  have hptsk : pts ⟨k, Nat.lt_succ_self k⟩ = R := ht_last
  have hpts_lt : ∀ j : Fin k, pts j.castSucc < pts j.succ := fun j ↦
    List.pairwise_iff_getElem.mp ht_sorted j.val (j.val +
        1) (by omega) (by omega) (Nat.lt_succ_self _)
  have hW_nz : ∀ j : Fin k, ∀ y ∈ Set.Ioo (pts j.castSucc) (pts j.succ), W.eval y ≠ 0 := by
    intro j y hy hWy
    have hyR : y ∈ Set.Ioo (-R) R := by
      have h0le : -R ≤ pts j.castSucc := by
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · rw [← hpts0]; simp [pts, hj0]
        · rw [← hpts0]
          exact (List.pairwise_iff_getElem.mp ht_sorted 0 j.val (by omega) (by omega) hjpos).le
      have hleR : pts j.succ ≤ R := by
        rcases eq_or_lt_of_le (show j.val + 1 ≤ k by omega) with hjk | hjk
        · rw [← hptsk]; simp [pts, hjk]
        · rw [← hptsk]
          exact (List.pairwise_iff_getElem.mp ht_sorted (j.val + 1) k (by omega) (by omega) hjk).le
      exact ⟨h0le.trans_lt hy.1, hy.2.trans_le hleR⟩
    have hy_in_S : y ∈ S := by
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, hyR⟩)
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW0).mpr hWy)
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ((ht_mem y).mpr hy_in_S)
    have hm1 : j.val < m := by
      by_contra! hmle
      rcases eq_or_lt_of_le hmle with rfl | hlt
      · exact hy.1.ne' rfl
      · exact (hy.1.trans (List.pairwise_iff_getElem.mp ht_sorted m j.val hm (by omega) hlt)).false
    have hm2 : m < j.val + 1 := by
      by_contra! hmge
      rcases eq_or_lt_of_le hmge with rfl | hlt
      · exact hy.2.ne rfl
      · exact (hy.2.trans
          (List.pairwise_iff_getElem.mp ht_sorted (j.val + 1) m (by omega) hm hlt)).false
    omega
  have hpiece : ∀ j : Fin k, ∫ y in (pts j.castSucc)..(pts j.succ), |deriv φ y| =
      |φ (pts j.succ) - φ (pts j.castSucc)| := fun j ↦ by
    let a := pts j.castSucc
    let b := pts j.succ
    have hab : a < b := hpts_lt j
    let mid : ℝ := (a + b) / 2
    have hmid : mid ∈ Set.Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hW_mid : W.eval mid ≠ 0 := hW_nz j mid hmid
    have hsign_const : (∀ y ∈ Set.Ioo a b, 0 < deriv φ y) ∨
        (∀ y ∈ Set.Ioo a b, deriv φ y < 0) := by
      rcases lt_or_gt_of_ne hW_mid with hW_neg | hW_pos
      · right
        intro y hy
        rw [hderiv_eq]
        refine div_neg_of_neg_of_pos ?_ (pow_pos (hD_pos y) 2)
        by_contra! hWy_nonneg
        rcases eq_or_lt_of_le hWy_nonneg with h0 | hpos
        · exact hW_nz j y hy h0.symm
        · rcases le_total mid y with hmy | hym
          · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Ioo hmy W.continuous.continuousOn
              ⟨hW_neg, hpos⟩
            exact hW_nz j c ⟨hmid.1.trans_le hcI.1.le, hcI.2.le.trans_lt hy.2⟩ hc0
          · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Ioo' hym W.continuous.continuousOn
              ⟨hW_neg, hpos⟩
            exact hW_nz j c ⟨hy.1.trans_le hcI.1.le, hcI.2.le.trans_lt hmid.2⟩ hc0
      · left
        intro y hy
        rw [hderiv_eq]
        refine div_pos ?_ (pow_pos (hD_pos y) 2)
        by_contra! hWy_nonpos
        rcases eq_or_lt_of_le hWy_nonpos with h0 | hneg
        · exact hW_nz j y hy h0
        · rcases le_total mid y with hmy | hym
          · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Ioo' hmy W.continuous.continuousOn
              ⟨hneg, hW_pos⟩
            exact hW_nz j c ⟨hmid.1.trans_le hcI.1.le, hcI.2.le.trans_lt hy.2⟩ hc0
          · obtain ⟨c, hcI, hc0⟩ := intermediate_value_Ioo hym W.continuous.continuousOn
              ⟨hneg, hW_pos⟩
            exact hW_nz j c ⟨hy.1.trans_le hcI.1.le, hcI.2.le.trans_lt hmid.2⟩ hc0
    have hderiv_fun : deriv φ = fun y : ℝ ↦ W.eval y / D.eval y ^ 2 := funext hderiv_eq
    have hcont_d : Continuous (deriv φ) := by
      rw [hderiv_fun]
      exact W.continuous.div (D.continuous.pow 2) fun y ↦ pow_ne_zero 2 (hD_pos y).ne'
    have hne_b : ∀ᵐ y : ℝ ∂volume, y ≠ b :=
      ae_iff.mpr (by simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton])
    rcases hsign_const with hpos | hneg
    · have hae : ∀ᵐ y ∂volume, y ∈ Set.uIoc a b → |deriv φ y| = deriv φ y := by
        filter_upwards [hne_b] with y hyb hy
        rw [Set.uIoc_of_le hab.le] at hy
        exact abs_of_pos (hpos y ⟨hy.1, lt_of_le_of_ne hy.2 hyb⟩)
      have hint_eq := intervalIntegral.integral_congr_ae hae
      have hftc : ∫ y in a..b, deriv φ y = φ b - φ a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ (hφ_deriv y).congr_deriv (hφ_deriv y).deriv.symm)
          (hcont_d.intervalIntegrable a b)
      have hmono : φ a ≤ φ b := by
        have hint_nn : 0 ≤ ∫ y in a..b, |deriv φ y| :=
          intervalIntegral.integral_nonneg hab.le fun y _ ↦ abs_nonneg _
        linarith [hint_eq, hftc, hint_nn]
      rw [hint_eq, hftc, abs_of_nonneg (sub_nonneg.mpr hmono)]
    · have hae : ∀ᵐ y ∂volume, y ∈ Set.uIoc a b → |deriv φ y| = -deriv φ y := by
        filter_upwards [hne_b] with y hyb hy
        rw [Set.uIoc_of_le hab.le] at hy
        exact abs_of_neg (hneg y ⟨hy.1, lt_of_le_of_ne hy.2 hyb⟩)
      have hint_eq := intervalIntegral.integral_congr_ae hae
      have hftc : ∫ y in a..b, -deriv φ y = -(φ b - φ a) := by
        rw [intervalIntegral.integral_neg]
        congr 1
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ (hφ_deriv y).congr_deriv (hφ_deriv y).deriv.symm)
          (hcont_d.intervalIntegrable a b)
      have hanti : φ b ≤ φ a := by
        have hint_nn : 0 ≤ ∫ y in a..b, |deriv φ y| :=
          intervalIntegral.integral_nonneg hab.le fun y _ ↦ abs_nonneg _
        linarith [hint_eq, hftc, hint_nn]
      rw [hint_eq, hftc, abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub]
  let pts' : ℕ → ℝ := fun j ↦ if hj : j < t.length then t[j] else R
  have hpts'0 : pts' 0 = -R := by
    have h0 : 0 < t.length := by omega
    simp [pts', h0, ht_head]
  have hpts'k : pts' k = R := by
    have hk' : k < t.length := by omega
    simp [pts', hk', ht_last]
  have hpts'_eq : ∀ j : Fin k, pts' j.val = pts j.castSucc ∧ pts' (j.val + 1) = pts j.succ :=
    fun j ↦ ⟨dite_eq_left (by omega), dite_eq_left (by omega)⟩
  have hsum_int : ∫ y in (-R)..R, |deriv φ y| =
      ∑ j ∈ Finset.range k, ∫ y in pts' j..pts' (j + 1), |deriv φ y| := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals
      (a := pts') (n := k) (f := fun y ↦ |deriv φ y|)
      (fun j _ ↦ hderiv_cont.intervalIntegrable (μ := volume) _ _)
    simpa only [hpts'0, hpts'k] using hsplit.symm
  have hsum_val : ∫ y in (-R)..R, |deriv φ y| =
      ∑ j : Fin k, |φ (pts j.succ) - φ (pts j.castSucc)| := by
    rw [hsum_int, ← Fin.sum_univ_eq_sum_range
      (fun j ↦ ∫ y in pts' j..pts' (j + 1), |deriv φ y|)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hpts'_eq j).1, (hpts'_eq j).2]
    exact hpiece j
  rw [hsum_val]
  let lo : Fin k → ℝ := fun j ↦ min (φ (pts j.castSucc)) (φ (pts j.succ))
  let hi : Fin k → ℝ := fun j ↦ max (φ (pts j.castSucc)) (φ (pts j.succ))
  have hlo_ge : ∀ j : Fin k, -M ≤ lo j := fun j ↦
    le_min (abs_le.mp (hbound (pts j.castSucc))).1 (abs_le.mp (hbound (pts j.succ))).1
  have hhi_le : ∀ j : Fin k, hi j ≤ M := fun j ↦
    max_le (abs_le.mp (hbound (pts j.castSucc))).2 (abs_le.mp (hbound (pts j.succ))).2
  have hind_eq : ∀ j : Fin k, |φ (pts j.succ) - φ (pts j.castSucc)| =
      ∫ c in (-M)..M, Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)) c := by
    intro j
    have hlh : lo j ≤ hi j := min_le_max
    have habs : |φ (pts j.succ) - φ (pts j.castSucc)| = hi j - lo j := by
      rcases le_total (φ (pts j.castSucc)) (φ (pts j.succ)) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        simp [hi, lo, hle]
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        simp [hi, lo, hle]
    rw [habs]
    have hsupp : Set.Ioo (lo j) (hi j) ⊆ Set.Ioc (-M) M := fun c hc ↦
      ⟨(hlo_ge j).trans_lt hc.1, hc.2.le.trans (hhi_le j)⟩
    have hnegM : -M ≤ M := by linarith
    rw [intervalIntegral.integral_of_le hnegM,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      MeasureTheory.Measure.real_def,
      Set.inter_eq_right.mpr hsupp, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hlh)]
  simp_rw [hind_eq]
  have hint_ind : ∀ j : Fin k,
      IntervalIntegrable (Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)))
        volume (-M) M := fun j ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioo
  rw [← intervalIntegral.integral_finsetSum fun j _ ↦ hint_ind j]
  have hae_count :
      (fun c : ℝ ↦ ∑ j : Fin k, Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)) c) ≤ᵐ[
        volume.restrict (Set.Icc (-M) M)] fun _ ↦ 2 * (n : ℝ) := by
    refine ae_restrict_of_ae ?_
    have h0_ae : ∀ᵐ c : ℝ ∂volume, c ≠ 0 :=
      ae_iff.mpr (by simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton])
    filter_upwards [h0_ae] with c hc0
    have hsubset : ∀ j : Fin k, c ∈ Set.Ioo (lo j) (hi j) →
        ∃ y ∈ Set.Ioo (pts j.castSucc) (pts j.succ), (N - Polynomial.C c * D).eval y = 0 := by
      intro j hc
      rcases le_total (φ (pts j.castSucc)) (φ (pts j.succ)) with hle | hle
      · rw [show lo j = φ (pts j.castSucc) from min_eq_left hle,
          show hi j = φ (pts j.succ) from max_eq_right hle] at hc
        obtain ⟨y, hyI, hyc⟩ := intermediate_value_Ioo (hpts_lt j).le hφ_cont.continuousOn hc
        refine ⟨y, hyI, ?_⟩
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        have hdiv : N.eval y / D.eval y = c := hyc
        have hdy : D.eval y ≠ 0 := (hD_pos y).ne'
        exact sub_eq_zero.mpr ((div_eq_iff hdy).mp hdiv)
      · rw [show lo j = φ (pts j.succ) from min_eq_right hle,
          show hi j = φ (pts j.castSucc) from max_eq_left hle] at hc
        obtain ⟨y, hyI, hyc⟩ := intermediate_value_Ioo' (hpts_lt j).le hφ_cont.continuousOn hc
        refine ⟨y, hyI, ?_⟩
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        have hdiv : N.eval y / D.eval y = c := hyc
        have hdy : D.eval y ≠ 0 := (hD_pos y).ne'
        exact sub_eq_zero.mpr ((div_eq_iff hdy).mp hdiv)
    let Jc : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ c ∈ Set.Ioo (lo j) (hi j))
    have hsum_Jc : (∑ j : Fin k, Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)) c) =
        (Jc.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : c ∈ Set.Ioo (lo j) (hi j) <;> simp [hj]
    rw [hsum_Jc]
    have hpoly_ne : N - Polynomial.C c * D ≠ 0 := by
      intro h0
      have heval := congrArg (fun p : ℝ[X] ↦ p.coeff (2 * n)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt hN_deg, zero_sub, neg_eq_zero,
        mul_eq_zero] at heval
      rcases heval with rfl | hDc
      · exact hc0 rfl
      · have hD_ne : D ≠ 0 := fun h ↦ by simp [h] at hD_deg; omega
        have hlead := Polynomial.leadingCoeff_ne_zero.mpr hD_ne
        rw [Polynomial.leadingCoeff, hD_deg] at hlead
        exact hlead hDc
    have hpoly_deg : (N - Polynomial.C c * D).natDegree ≤ 2 * n := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le hN_deg.le ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans hD_deg.le
    choose witness hwitness using fun j (hj : j ∈ Jc) ↦
      hsubset j (Finset.mem_filter.mp hj).2
    have hcard_le : Jc.card ≤ (N - Polynomial.C c * D).roots.toFinset.card := by
      refine Finset.card_le_card_of_injOn
        (fun j ↦ if hj : j ∈ Jc then witness j hj else 0) ?_ ?_
      · intro j hj
        have hj' : j ∈ Jc := hj
        simp only [hj', ↓reduceDIte, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots hpoly_ne]
        exact (hwitness j hj').2
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_coe] at hj₁ hj₂
        simp only [hj₁, hj₂, ↓reduceDIte] at heq
        have h1 := (hwitness j₁ hj₁).1
        have h2 := (hwitness j₂ hj₂).1
        rcases lt_trichotomy j₁.val j₂.val with hlt | heqj | hgt
        · have hle : pts j₁.succ ≤ pts j₂.castSucc := by
            rcases eq_or_lt_of_le (show j₁.val + 1 ≤ j₂.val by omega) with he | hlt'
            · exact le_of_eq (by simp [pts, he])
            · exact (List.pairwise_iff_getElem.mp ht_sorted (j₁.val + 1) j₂.val
                (by omega) (by omega) hlt').le
          exact False.elim (((h1.2.trans_le hle).trans h2.1).ne heq)
        · exact Fin.ext heqj
        · have hle : pts j₂.succ ≤ pts j₁.castSucc := by
            rcases eq_or_lt_of_le (show j₂.val + 1 ≤ j₁.val by omega) with he | hlt'
            · exact le_of_eq (by simp [pts, he])
            · exact (List.pairwise_iff_getElem.mp ht_sorted (j₂.val + 1) j₁.val
                (by omega) (by omega) hlt').le
          exact False.elim (((h2.2.trans_le hle).trans h1.1).ne heq.symm)
    have hroots_le : (N - Polynomial.C c * D).roots.toFinset.card ≤ 2 * n :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hpoly_deg)
    exact_mod_cast (hcard_le.trans hroots_le)
  have hint_sum : IntervalIntegrable
      (fun c : ℝ ↦ ∑ j : Fin k, Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)) c)
      volume (-M) M := by
    rw [show (fun c : ℝ ↦ ∑ j : Fin k, Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)) c) =
        ∑ j : Fin k, Set.indicator (Set.Ioo (lo j) (hi j)) (fun _ ↦ (1 : ℝ)) from
      funext fun c ↦ (Finset.sum_apply c Finset.univ _).symm]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_ind j
  have hint_mono := intervalIntegral.integral_mono_ae_restrict (by linarith)
    hint_sum intervalIntegrable_const hae_count
  have hconst_int : ∫ _c in (-M)..M, (2 * (n : ℝ)) = 4 * (n : ℝ) * M := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  exact hint_mono.trans_eq hconst_int

private lemma spijker_rational_integral_le {n : ℕ} (hn : 0 < n) (p q : ℂ[X])
    (hp : p.natDegree < n) (hq : q.natDegree = n) (hq_nz : ∀ y : ℝ, q.eval (y : ℂ) ≠ 0)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ y : ℝ, ‖p.eval (y : ℂ) / q.eval (y : ℂ)‖ ≤ M)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in (-R)..R,
        ‖(p.derivative.eval (y : ℂ) * q.eval (y : ℂ) -
            p.eval (y : ℂ) * q.derivative.eval (y : ℂ)) / (q.eval (y : ℂ)) ^ 2‖ ≤
      2 * Real.pi * (n : ℝ) * M := by
  let D_C : ℂ[X] := q * q.map (starRingEnd ℂ)
  let D : ℝ[X] := realPartPoly D_C
  have hq_ne : q ≠ 0 := by intro h0; simp [h0] at hq; omega
  have hqc_ne : q.map (starRingEnd ℂ) ≠ 0 := Polynomial.map_ne_zero hq_ne
  have hqc_deg : (q.map (starRingEnd ℂ)).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective, hq]
  have hD_C_deg : D_C.natDegree = 2 * n := by
    rw [Polynomial.natDegree_mul hq_ne hqc_ne, hq, hqc_deg, two_mul]
  have hD_C_lead : D_C.leadingCoeff = ((‖q.leadingCoeff‖ ^ 2 : ℝ) : ℂ) := by
    have hqc_lead : (q.map (starRingEnd ℂ)).leadingCoeff = starRingEnd ℂ q.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective (starRingEnd ℂ).injective q
    have hprod_nz : q.leadingCoeff * (q.map (starRingEnd ℂ)).leadingCoeff ≠ 0 := by
      rw [hqc_lead, Complex.mul_conj', ← Complex.ofReal_pow]
      have hq_lead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hq_lead)
    rw [Polynomial.leadingCoeff_mul' hprod_nz, hqc_lead, Complex.mul_conj', ← Complex.ofReal_pow]
  have hD_deg : D.natDegree = 2 * n := by
    refine le_antisymm ((realPartPoly_natDegree_le D_C).trans hD_C_deg.le) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [realPartPoly_coeff, ← hD_C_deg, ← Polynomial.leadingCoeff, hD_C_lead, Complex.ofReal_re]
    have hq_lead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    positivity
  have hD_eval : ∀ y : ℝ, D.eval y = ‖q.eval (y : ℂ)‖ ^ 2 := fun y ↦ by
    rw [realPartPoly_eval]
    have hev : D_C.eval (y : ℂ) = ((‖q.eval (y : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [D_C, Polynomial.eval_mul, eval_map_conj_real]
      rw [Complex.mul_conj', ← Complex.ofReal_pow]
    rw [hev, Complex.ofReal_re]
  have hD_pos : ∀ y : ℝ, 0 < D.eval y := fun y ↦ by
    rw [hD_eval]; have hnz := hq_nz y; positivity
  let g' : ℝ → ℂ := fun y ↦
    (p.derivative.eval (y : ℂ) * q.eval (y : ℂ) -
      p.eval (y : ℂ) * q.derivative.eval (y : ℂ)) / (q.eval (y : ℂ)) ^ 2
  have hg'_cont : Continuous g' := by
    refine Continuous.div ?_ ((q.continuous.comp Complex.continuous_ofReal).pow 2) ?_
    · exact ((p.derivative.continuous.comp Complex.continuous_ofReal).mul
        (q.continuous.comp Complex.continuous_ofReal)).sub
        ((p.continuous.comp Complex.continuous_ofReal).mul
          (q.derivative.continuous.comp Complex.continuous_ofReal))
    · intro y; exact pow_ne_zero 2 (hq_nz y)
  have hcrofton : ∫ y in (-R)..R, ‖g' y‖ =
      4⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ y in (-R)..R, |(Complex.exp (-Complex.I * θ) * g' y).re| := by
    have h4 : 4 * ∫ y in (-R)..R, ‖g' y‖ =
        ∫ y in (-R)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          |(Complex.exp (-Complex.I * θ) * g' y).re| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ crofton_complex_norm (g' y)
    have hswap : ∫ y in (-R)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          |(Complex.exp (-Complex.I * θ) * g' y).re| =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ y in (-R)..R,
          |(Complex.exp (-Complex.I * θ) * g' y).re| := by
      have hcont_uncurry : Continuous fun p : ℝ × ℝ ↦
          |(Complex.exp (-Complex.I * p.1) * g' p.2).re| := by
        have hc1 : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (p.1 : ℂ)) :=
          Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_fst))
        exact (Complex.continuous_re.comp (hc1.mul (hg'_cont.comp continuous_snd))).abs
      have hint_on : IntegrableOn (fun p : ℝ × ℝ ↦
          |(Complex.exp (-Complex.I * p.2) * g' p.1).re|)
          (Set.uIcc (-R) R ×ˢ Set.uIcc 0 (2 * Real.pi)) volume :=
        (hcont_uncurry.comp continuous_swap).continuousOn.integrableOn_compact
          (μ := volume) (isCompact_uIcc.prod isCompact_uIcc)
      exact MeasureTheory.intervalIntegral_intervalIntegral_swap
        (hint_on.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
    linarith [h4, hswap]
  have hθ_bound : ∀ θ : ℝ,
      ∫ y in (-R)..R, |(Complex.exp (-Complex.I * θ) * g' y).re| ≤ 4 * (n : ℝ) * M := by
    intro θ
    let pθ : ℂ[X] := Polynomial.C (Complex.exp (-Complex.I * θ)) * p
    let N_C : ℂ[X] := pθ * q.map (starRingEnd ℂ)
    let Nθ : ℝ[X] := realPartPoly N_C
    have hN_deg : Nθ.natDegree < 2 * n := by
      refine (realPartPoly_natDegree_le N_C).trans_lt ?_
      by_cases hp0 : pθ = 0
      · simp [N_C, hp0]; omega
      · have hpθ_deg : pθ.natDegree < n := (Polynomial.natDegree_C_mul_le _ _).trans_lt hp
        rw [Polynomial.natDegree_mul hp0 hqc_ne, hqc_deg]
        omega
    have hN_eq : ∀ y : ℝ, Nθ.eval y / D.eval y =
        (Complex.exp (-Complex.I * θ) * (p.eval (y : ℂ) / q.eval (y : ℂ))).re := fun y ↦ by
      rw [realPartPoly_eval, hD_eval, show N_C.eval (y : ℂ) =
        Complex.exp (-Complex.I * θ) * p.eval (y : ℂ) * starRingEnd ℂ (q.eval (y : ℂ)) by
          simp [N_C, pθ, eval_map_conj_real], ← Complex.div_ofReal_re]
      congr 1
      have hqnorm : ((‖q.eval (y : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          q.eval (y : ℂ) * starRingEnd ℂ (q.eval (y : ℂ)) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [hqnorm]
      have hnz := hq_nz y
      have hcnz : starRingEnd ℂ (q.eval (y : ℂ)) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hnz
      field_simp [hnz, hcnz]
    have hN_bound : ∀ y : ℝ, |Nθ.eval y / D.eval y| ≤ M := fun y ↦ by
      rw [hN_eq]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, show (-Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hbound y
    have hderiv_match : ∀ y : ℝ,
        deriv (fun t : ℝ ↦ Nθ.eval t / D.eval t) y =
          (Complex.exp (-Complex.I * θ) * g' y).re := fun y ↦ by
      rw [show (fun t : ℝ ↦ Nθ.eval t / D.eval t) =
        fun t : ℝ ↦ (Complex.exp (-Complex.I * θ) * (p.eval (t : ℂ) / q.eval (t : ℂ))).re from
          funext hN_eq]
      have hd_p : HasDerivAt (fun t : ℝ ↦ p.eval (t : ℂ)) (p.derivative.eval (y : ℂ)) y := by
        simpa using (p.hasDerivAt (y : ℂ)).comp_ofReal
      have hd_q : HasDerivAt (fun t : ℝ ↦ q.eval (t : ℂ)) (q.derivative.eval (y : ℂ)) y := by
        simpa using (q.hasDerivAt (y : ℂ)).comp_ofReal
      have hd_g : HasDerivAt (fun t : ℝ ↦ p.eval (t : ℂ) / q.eval (t : ℂ)) (g' y) y :=
        hd_p.div hd_q (hq_nz y)
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hd_g.const_mul _)).deriv
    have hsp := intervalIntegral_abs_deriv_rat_le_of_fin_roots hn Nθ D hN_deg hD_deg hD_pos M hM
      hN_bound hR
    simpa only [hderiv_match] using hsp
  rw [hcrofton]
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (-R)..R, |(Complex.exp (-Complex.I * θ) * g' y).re| ≤
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), (4 * (n : ℝ) * M) := by
    have hc : Continuous fun θ : ℝ ↦
        ∫ y in (-R)..R, |(Complex.exp (-Complex.I * θ) * g' y).re| := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
      have hc1 : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (p.1 : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_fst))
      exact (Complex.continuous_re.comp (hc1.mul (hg'_cont.comp continuous_snd))).abs
    exact intervalIntegral.integral_mono (by linarith [Real.pi_pos])
      (hc.intervalIntegrable _ _) intervalIntegrable_const hθ_bound
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
  calc 4⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ y in (-R)..R, |(Complex.exp (-Complex.I * θ) * g' y).re|
    _ ≤ 4⁻¹ * (2 * Real.pi * (4 * (n : ℝ) * M)) := by gcongr
    _ = 2 * Real.pi * (n : ℝ) * M := by ring

private lemma continuous_resolvent_rightHalf (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) :
    ContinuousOn (fun z : ℂ ↦ (z • (1 : Matrix ι ι ℂ) - A)⁻¹) {z : ℂ | 0 < z.re} := by
  intro z hz
  have hdet_ne : (z • (1 : Matrix ι ι ℂ) - A).det ≠ 0 := by
    intro h0
    have hmem : z ∈ spectrum ℂ A := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not]
      exact h0
    have hlt := hspec z hmem
    change 0 < z.re at hz
    linarith
  have heq : (fun w : ℂ ↦ (w • (1 : Matrix ι ι ℂ) - A)⁻¹) =
      fun w : ℂ ↦ ((w • (1 : Matrix ι ι ℂ) - A).det)⁻¹ •
        (w • (1 : Matrix ι ι ℂ) - A).adjugate := by
    ext w i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  have hpoly : Continuous fun w : ℂ ↦ w • (1 : Matrix ι ι ℂ) - A :=
    (continuous_id.smul continuous_const).sub continuous_const
  have hdet_cont : Continuous fun w : ℂ ↦ (w • (1 : Matrix ι ι ℂ) - A).det :=
    hpoly.matrix_det
  have hadj_cont : Continuous fun w : ℂ ↦ (w • (1 : Matrix ι ι ℂ) - A).adjugate :=
    hpoly.matrix_adjugate
  exact ((hdet_cont.continuousAt.inv₀ hdet_ne).smul hadj_cont.continuousAt).continuousWithinAt

private lemma neg_inv_sub_smul_eq (A : Matrix ι ι ℂ) {w : ℂ}
    (hw : IsUnit (A - w • (1 : Matrix ι ι ℂ))) :
    (w • (1 : Matrix ι ι ℂ) - A)⁻¹ = -(A - w • (1 : Matrix ι ι ℂ))⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hmul : (w • (1 : Matrix ι ι ℂ) - A) * (A - w • (1 : Matrix ι ι ℂ))⁻¹ = -1 := by
    rw [show w • (1 : Matrix ι ι ℂ) - A = -(A - w • (1 : Matrix ι ι ℂ)) by abel,
      neg_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hw)]
  rw [mul_neg, hmul, neg_neg]

private lemma hasDerivAt_resolvent_inner (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (u v : EuclideanSpace ℂ ι)
    {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ ↦ ⟪u, ((w • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin v⟫_ℂ)
      (-⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ) z := by
  let R : ℂ → Matrix ι ι ℂ := fun w ↦ (w • (1 : Matrix ι ι ℂ) - A)⁻¹
  let f : ℂ → ℂ := fun w ↦ ⟪u, (R w).toEuclideanLin v⟫_ℂ
  rw [hasDerivAt_iff_tendsto_slope]
  have hz_open : {w : ℂ | 0 < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz
  have hR_cont : ContinuousAt R z :=
    (continuous_resolvent_rightHalf A hspec z hz).continuousAt hz_open
  have hev : ∀ᶠ w in 𝓝[≠] z,
      slope f z w = -⟪u, ((R w * R z).toEuclideanLin v)⟫_ℂ := by
    filter_upwards [nhdsWithin_le_nhds hz_open, self_mem_nhdsWithin] with w hw hne
    have hunit_w : IsUnit (A - w • (1 : Matrix ι ι ℂ)) := by
      have hn : w ∉ spectrum ℂ A := fun hm ↦ by linarith [hspec w hm, hw]
      have hm1 : IsUnit (w • (1 : Matrix ι ι ℂ) - A) := by
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hn
      simpa [neg_sub] using hm1.neg
    have hunit_z : IsUnit (A - z • (1 : Matrix ι ι ℂ)) := by
      have hn : z ∉ spectrum ℂ A := fun hm ↦ by linarith [hspec z hm, hz]
      have hm1 : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
        simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hn
      simpa [neg_sub] using hm1.neg
    have hdiff : R w - R z = (z - w) • (R w * R z) := by
      have hrw : R w = -(A - w • (1 : Matrix ι ι ℂ))⁻¹ := neg_inv_sub_smul_eq A hunit_w
      have hrz : R z = -(A - z • (1 : Matrix ι ι ℂ))⁻¹ := neg_inv_sub_smul_eq A hunit_z
      have hres := Matrix.inv_sub_smul_one_sub_inv_sub_smul_one_eq (A := A) (z := w) (w := z)
        (iff_of_true hunit_w hunit_z)
      rw [hrw, hrz, neg_sub_neg, neg_mul_neg,
        show (A - z • (1 : Matrix ι ι ℂ))⁻¹ - (A - w • (1 : Matrix ι ι ℂ))⁻¹ =
          -((A - w • (1 : Matrix ι ι ℂ))⁻¹ - (A - z • (1 : Matrix ι ι ℂ))⁻¹) by abel,
        hres, ← neg_smul, show -(w - z) = z - w by ring]
    have hf_sub : f w - f z = (z - w) * ⟪u, ((R w * R z).toEuclideanLin v)⟫_ℂ := by
      dsimp only [f]
      rw [← inner_sub_right, ← LinearMap.sub_apply, ← map_sub, hdiff, map_smul,
        LinearMap.smul_apply, inner_smul_right]
    rw [slope_def_field, hf_sub, show (z - w) = -(w - z) by ring, neg_mul, neg_div,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
  have hlim : Tendsto (fun w : ℂ ↦ -⟪u, ((R w * R z).toEuclideanLin v)⟫_ℂ)
      (𝓝[≠] z) (𝓝 (-⟪u, (((R z ^ 2).toEuclideanLin v))⟫_ℂ)) := by
    have hcont : ContinuousAt (fun w : ℂ ↦ -⟪u, ((R w * R z).toEuclideanLin v)⟫_ℂ) z := by
      have hm : ContinuousAt (fun w : ℂ ↦ R w * R z) z := hR_cont.mul continuousAt_const
      have hclm' : ContinuousAt
          (fun w : ℂ ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ) (R w * R z)) v) z :=
        ((Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℂ)).continuousAt.comp
          hm).clm_apply continuousAt_const
      exact (continuousAt_const.inner hclm').neg
    simpa only [pow_two] using (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Spijker resolvent integral inequality**: for a Hurwitz-stable matrix `A : Matrix ι ι ℂ`,
unit vectors `u, v`, `σ > 0`, and `R ≥ 0`, the resolvent squared inner-product integral satisfies
`∫ y in (-R)..R, ‖⟪u, (((σ + I * y) • 1 - A)⁻¹ ^ 2).toEuclideanLin v⟫_ℂ‖ ≤`
`2 * π * |ι| * (K(A) / σ)`. -/
theorem spijker_resolvent_integral_le [Nonempty ι] (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (u v : EuclideanSpace ℂ ι)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R) :
    ∫ y in (-R)..R,
        ‖⟪u, ((((σ + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ‖ ≤
      2 * Real.pi * (Fintype.card ι : ℝ) * (A.kreissConst / σ) := by
  obtain ⟨P, _, hPdeg, hPrat⟩ := exists_poly_rat_of_resolvent A u v
  let shift : ℂ[X] := Polynomial.C (σ : ℂ) + Polynomial.C Complex.I * Polynomial.X
  let p : ℂ[X] := P.comp shift
  let q : ℂ[X] := A.charpoly.comp shift
  have hshift_deg : shift.natDegree = 1 := by
    have hI : (Polynomial.C Complex.I * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X Complex.I Complex.I_ne_zero
    have hlt : (Polynomial.C (σ : ℂ)).natDegree <
        (Polynomial.C Complex.I * Polynomial.X).natDegree := by
      rw [hI, Polynomial.natDegree_C]
      exact zero_lt_one
    dsimp only [shift]
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hI]
  have hp_deg : p.natDegree < Fintype.card ι := by
    by_cases hP0 : P = 0
    · simp [p, hP0, Fintype.card_pos]
    · rw [Polynomial.natDegree_comp, hshift_deg, mul_one]
      exact hPdeg Fintype.card_pos
  have hq_deg : q.natDegree = Fintype.card ι := by
    rw [Polynomial.natDegree_comp, hshift_deg, mul_one, Matrix.charpoly_natDegree_eq_dim]
  have hq_nz : ∀ y : ℝ, q.eval (y : ℂ) ≠ 0 := fun y ↦ by
    rw [Polynomial.eval_comp]
    have hzeq : shift.eval (y : ℂ) = (σ : ℂ) + Complex.I * (y : ℂ) := by simp [shift]
    rw [hzeq]
    intro h0
    have hmem : (σ : ℂ) + Complex.I * (y : ℂ) ∈ spectrum ℂ A :=
      (Matrix.mem_spectrum_iff_charpoly_eval_eq_zero A _).mpr h0
    have hlt := hspec _ hmem
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, one_mul, sub_zero, add_zero] at hlt
    linarith
  let M : ℝ := A.kreissConst / σ
  have hM : 0 ≤ M := div_nonneg A.kreissConst_nonneg hσ.le
  have hbound : ∀ y : ℝ, ‖p.eval (y : ℂ) / q.eval (y : ℂ)‖ ≤ M := fun y ↦ by
    have hz_eval : shift.eval (y : ℂ) = (σ : ℂ) + Complex.I * (y : ℂ) := by simp [shift]
    have hchar_nz : A.charpoly.eval ((σ : ℂ) + Complex.I * (y : ℂ)) ≠ 0 := by
      simpa [q, Polynomial.eval_comp, hz_eval] using hq_nz y
    have heq : p.eval (y : ℂ) / q.eval (y : ℂ) =
        ⟪u, (((((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin
          v)⟫_ℂ := by
      simp only [p, q, Polynomial.eval_comp, hz_eval]
      exact (hPrat _ hchar_nz).symm
    rw [heq]
    have hzre : 0 < ((σ : ℂ) + Complex.I * (y : ℂ)).re := by simp [hσ]
    have hk := re_mul_l2_opNorm_inv_le_kreissConst_of_hurwitz A hspec hzre
    have hre_eq : ((σ : ℂ) + Complex.I * (y : ℂ)).re = σ := by simp
    rw [hre_eq] at hk
    have hinner :
        ‖⟪u, (((((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin
          v)⟫_ℂ‖ ≤ ‖(((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
      calc ‖⟪u, _⟫_ℂ‖
        _ ≤ ‖u‖ * ‖((((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) -
            A)⁻¹).toEuclideanLin v‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖(((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ * ‖v‖) := by
            gcongr
            simpa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
              (toEuclideanCLM (𝕜 := ℂ) _).le_opNorm v
        _ = ‖(((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
            rw [hu, hv, one_mul, mul_one]
    exact hinner.trans ((le_div_iff₀ hσ).mpr (by linarith))
  have hsp := spijker_rational_integral_le Fintype.card_pos p q hp_deg hq_deg hq_nz M hM hbound hR
  refine (le_of_eq ?_).trans hsp
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  let z : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
  have hzre : 0 < z.re := by simp [z, hσ]
  let g : ℂ → ℂ := fun w ↦ ⟪u, ((w • (1 : Matrix ι ι ℂ) - A)⁻¹).toEuclideanLin v⟫_ℂ
  have hd_res : HasDerivAt g
      (-⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ) z :=
    hasDerivAt_resolvent_inner A hspec u v hzre
  let path : ℝ → ℂ := fun t ↦ (σ : ℂ) + Complex.I * (t : ℂ)
  have hd_path : HasDerivAt path Complex.I y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    simpa [path] using (h1.const_mul Complex.I).const_add (σ : ℂ)
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ g (path t))
      ((-⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ) * Complex.I) y := by
    change HasDerivAt (g ∘ path) _ y
    exact hd_res.comp y hd_path
  have hd_p : HasDerivAt (fun t : ℝ ↦ p.eval (t : ℂ)) (p.derivative.eval (y : ℂ)) y := by
    simpa using (p.hasDerivAt (y : ℂ)).comp_ofReal
  have hd_q : HasDerivAt (fun t : ℝ ↦ q.eval (t : ℂ)) (q.derivative.eval (y : ℂ)) y := by
    simpa using (q.hasDerivAt (y : ℂ)).comp_ofReal
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ p.eval (t : ℂ) / q.eval (t : ℂ))
      ((p.derivative.eval (y : ℂ) * q.eval (y : ℂ) -
        p.eval (y : ℂ) * q.derivative.eval (y : ℂ)) / (q.eval (y : ℂ)) ^ 2) y :=
    hd_p.div hd_q (hq_nz y)
  have hfun_eq : (fun t : ℝ ↦ g (path t)) = fun t : ℝ ↦ p.eval (t : ℂ) / q.eval (t : ℂ) := by
    ext t
    have hz_eval : shift.eval (t : ℂ) = (σ : ℂ) + Complex.I * (t : ℂ) := by simp [shift]
    have hchar_nz : A.charpoly.eval ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 0 := by
      simpa [q, Polynomial.eval_comp, hz_eval] using hq_nz t
    simp only [p, q, Polynomial.eval_comp, hz_eval, g, path]
    exact hPrat _ hchar_nz
  rw [hfun_eq] at hd_lhs
  have heq_deriv := hd_lhs.unique hd_rhs
  have hnorm_eq : ‖(-⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ) * Complex.I‖ =
      ‖⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ‖ := by
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
  rw [← hnorm_eq, heq_deriv]

end SpijkerIntegral

end Matrix
