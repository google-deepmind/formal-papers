module

public import PaperLib.Analysis.FractionalSobolev.HarmonicVariationalIFT

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian
import PaperLib.Analysis.FractionalSobolev.MixedOperator
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Strong Maximum Principle for Harmonic-Potential Fractional Schrödinger Equations

This module proves the strong maximum principle for nonnegative subcritical weak solutions of
`(-Δ)^s u + ‖x‖² u - λ u = |u|^{q-2} u` in `HarmonicFracSobolev E hs` (`0 < s ≤ 1`) directly
from the existence of a continuous representative, using purely variational comparison and smooth
compactly supported barriers under standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Main results

* `PaperLib.RealFracSobolev.ae_le_of_harmonicWeakSolution_and_barrier`:
  variational comparison principle on any bounded set `U ⊂ E` for all `0 < s ≤ 1`.
* `PaperLib.RealFracSobolev.exists_pos_continuous_rep_of_continuous_rep`:
  strong maximum principle for nonzero a.e.-nonnegative weak solutions admitting a continuous
  representative, covering both the nonlocal range `0 < s < 1` (exterior kernel bump barrier) and
  the local endpoint `s = 1` (Hopf exponential annulus barrier).

## References

* L. Silvestre, *Regularity of the obstacle problem for a fractional power of the Laplace
  operator*, Comm. Pure Appl. Math. **60** (2007), no. 1, 67–112, Proposition 2.17.
* X. Cabré and Y. Sire, *Nonlinear equations for fractional Laplacians, I: Regularity, maximum
  principles, and Hamiltonian estimates*, Ann. Inst. H. Poincaré Anal. Non Linéaire **31** (2014),
  no. 1, 23–53, Proposition 4.11.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer (2001), Ch. 8.

*:
  * `ae_le_of_harmonicWeakSolution_and_barrier`.
  * `exists_pos_continuous_rep_of_continuous_rep`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Real Topology
open TauCeti TauCeti.RealFracSobolev

namespace PaperLib.RealFracSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Smooth Compactly Supported Elements and Variational Comparison -/

section Comparison

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma harmonicPot_bddAbove_ball (R : ℝ) :
    BddAbove (harmonicPot E '' ball (0 : E) R) := by
  refine ⟨(max R 0) ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [harmonicPot_apply]
  have hx' : ‖x‖ ≤ max R 0 := (le_of_lt (by simpa [mem_ball, dist_eq_norm] using hx)).trans
    (le_max_left R 0)
  exact pow_le_pow_left₀ (norm_nonneg x) hx' 2

private def harmonicOfCompactSupport {s : ℝ} (hs : 0 < s) {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) : HarmonicFracSobolev E hs where
  toFracSobolev := RealFracSobolev.ofCompactSupport hφ hc
  integrable_potential_sq := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : E)
    obtain ⟨M, hM⟩ := harmonicPot_bddAbove_ball (E := E) R
    have hf2 : Integrable (fun x : E ↦ max M 0 * (φ x) ^ 2) volume :=
      ((hφ.continuous.pow 2).integrable_of_hasCompactSupport
        (hc.comp_left (zero_pow two_ne_zero))).const_mul (max M 0)
    refine hf2.mono' (aestronglyMeasurable_harmonicPot.mul ((Lp.aestronglyMeasurable _).pow 2)) ?_
    filter_upwards [RealFracSobolev.ofCompactSupport_toLp_ae (s := s) hφ hc] with x hx
    rw [hx, Real.norm_of_nonneg (mul_nonneg (harmonicPot_nonneg x) (sq_nonneg _))]
    by_cases hfx : φ x = 0
    · simp [hfx]
    · exact mul_le_mul_of_nonneg_right
        ((hM ⟨x, hR (subset_tsupport φ hfx), rfl⟩).trans (le_max_left M 0)) (sq_nonneg _)

private lemma harmonicOfCompactSupport_toFracSobolev {s : ℝ} (hs : 0 < s) {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (harmonicOfCompactSupport hs hφ hc).toFracSobolev =
      RealFracSobolev.ofCompactSupport hφ hc := rfl

private lemma harmonicOfCompactSupport_toLp_ae {s : ℝ} (hs : 0 < s) {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ((harmonicOfCompactSupport hs hφ hc).toFracSobolev.toLp : E → ℝ) =ᵐ[volume] φ :=
  RealFracSobolev.ofCompactSupport_toLp_ae hφ hc

private lemma continuous_le_of_ae_le {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ᵐ x : E ∂volume, f x ≤ g x) (x : E) : f x ≤ g x := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {y : E | g y < f y} := isOpen_lt hg hf
  have hmem : x ∈ {y : E | g y < f y} := hlt
  have hpos : 0 < volume {y : E | g y < f y} := hopen.measure_pos volume ⟨x, hmem⟩
  have hsub : {y : E | g y < f y} ⊆ {y : E | ¬ f y ≤ g y} := fun y hy ↦ not_le.mpr hy
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hle))

private lemma harmonic_integrable_mul {s : ℝ} {hs : 0 < s}
    (u v : HarmonicFracSobolev E hs) :
    Integrable (fun x : E ↦ u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) volume :=
  (Lp.memLp u.toFracSobolev.toLp).integrable_mul (Lp.memLp v.toFracSobolev.toLp)

private lemma harmonic_integrable_pot_mul {s : ℝ} {hs : 0 < s}
    (u v : HarmonicFracSobolev E hs) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2 * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) volume := by
  have hu : Integrable (fun x : E ↦ ‖x‖ ^ 2 * (u.toFracSobolev.toLp x) ^ 2) volume :=
    u.integrable_potential_sq
  have hv : Integrable (fun x : E ↦ ‖x‖ ^ 2 * (v.toFracSobolev.toLp x) ^ 2) volume :=
    v.integrable_potential_sq
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ ‖x‖ ^ 2 * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) volume :=
    ((continuous_norm.pow 2).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u.toFracSobolev.toLp)).mul
      (Lp.aestronglyMeasurable v.toFracSobolev.toLp)
  refine (hu.add hv).mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
  have h2ab : 2 * (|u.toFracSobolev.toLp x| * |v.toFracSobolev.toLp x|) ≤
      (u.toFracSobolev.toLp x) ^ 2 + (v.toFracSobolev.toLp x) ^ 2 := by
    nlinarith [sq_nonneg (|u.toFracSobolev.toLp x| - |v.toFracSobolev.toLp x|),
      sq_abs (u.toFracSobolev.toLp x), sq_abs (v.toFracSobolev.toLp x)]
  have h1 : |u.toFracSobolev.toLp x| * |v.toFracSobolev.toLp x| ≤
      (u.toFracSobolev.toLp x) ^ 2 + (v.toFracSobolev.toLp x) ^ 2 := by
    nlinarith [sq_nonneg (u.toFracSobolev.toLp x), sq_nonneg (v.toFracSobolev.toLp x)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)]

private lemma harmonicSchrodingerForm_eq {s : ℝ} {hs : 0 < s}
    (u v : HarmonicFracSobolev E hs) :
    harmonicSchrodingerForm u v =
      u.toFracSobolev.fracDirichletForm v.toFracSobolev +
        ∫ x : E, ‖x‖ ^ 2 * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x := rfl

private lemma harmonic_dirichlet_posPart_negPart_nonpos {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1)
    (z : HarmonicFracSobolev E hs) :
    (harmonicPosPart hs₁ z).toFracSobolev.fracDirichletForm
      (harmonicNegPart hs₁ z).toFracSobolev ≤ 0 := by
  set zp := harmonicPosPart hs₁ z
  set zm := harmonicNegPart hs₁ z
  have h0 := harmonicShiftedFormCLM_posPart_negPart_nonpos hs₁ 0 z
  rw [harmonicShiftedFormCLM_apply, zero_mul, sub_zero, harmonicSchrodingerForm_eq] at h0
  have hmul0 : ∀ᵐ x : E ∂volume, zp.toFracSobolev.toLp x * zm.toFracSobolev.toLp x = 0 := by
    filter_upwards [harmonicPosPart_toLp_ae hs₁ z, harmonicNegPart_toLp_ae hs₁ z] with x hp hm
    rw [hp, hm]
    rcases le_total 0 (z.toFracSobolev.toLp x) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
    · rw [max_eq_right h, zero_mul]
  have hpot0 : (∫ x : E, ‖x‖ ^ 2 * zp.toFracSobolev.toLp x * zm.toFracSobolev.toLp x) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero E ℝ)
    filter_upwards [hmul0] with x hx
    rw [mul_assoc, hx, mul_zero]
  linarith

/-- **Variational comparison principle on bounded sets** (`0 < s ≤ 1`): if `u ≥ 0` a.e. is a
weak solution of `(-Δ)^s u + ‖x‖² u - λ u = |u|^{q-2} u`, `‖x‖² - λ ≤ M` on `U` with `M > 0`,
and `w ∈ HarmonicFracSobolev E hs` satisfies `w ≤ u` a.e. outside `U` together with
`⟨(-Δ)^s w, v⟩ + M ⟪w, v⟫ ≤ 0` for all `v ≥ 0` a.e. supported in `U`, then `w ≤ u` a.e. on `E`. -/
theorem ae_le_of_harmonicWeakSolution_and_barrier {s q lam M : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1)
    {U : Set E} (hM : 0 < M) (hMU : ∀ x ∈ U, ‖x‖ ^ 2 - lam ≤ M)
    {u w : HarmonicFracSobolev E hs}
    (hnn : ∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x)
    (hu : IsHarmonicWeakSolution q lam u)
    (hout : ∀ᵐ x : E ∂volume, x ∉ U → w.toFracSobolev.toLp x ≤ u.toFracSobolev.toLp x)
    (hbar : ∀ v : HarmonicFracSobolev E hs,
      (∀ᵐ x : E ∂volume, 0 ≤ v.toFracSobolev.toLp x) →
      (∀ᵐ x : E ∂volume, x ∉ U → v.toFracSobolev.toLp x = 0) →
      w.toFracSobolev.fracDirichletForm v.toFracSobolev +
        M * ⟪w.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ ≤ 0) :
    ∀ᵐ x : E ∂volume, w.toFracSobolev.toLp x ≤ u.toFracSobolev.toLp x := by
  set z : HarmonicFracSobolev E hs := w - u
  set zp : HarmonicFracSobolev E hs := harmonicPosPart hs₁ z
  set zm : HarmonicFracSobolev E hs := harmonicNegPart hs₁ z
  have hzp_nn : ∀ᵐ x : E ∂volume, 0 ≤ zp.toFracSobolev.toLp x := by
    filter_upwards [harmonicPosPart_toLp_ae hs₁ z] with x hx
    rw [hx]; exact le_max_right _ _
  have hzp_out : ∀ᵐ x : E ∂volume, x ∉ U → zp.toFracSobolev.toLp x = 0 := by
    filter_upwards [harmonicPosPart_toLp_ae hs₁ z,
      Lp.coeFn_sub w.toFracSobolev.toLp u.toFracSobolev.toLp, hout] with x hxp hsub hle hxU
    rw [hxp]
    have hz_eq : z.toFracSobolev.toLp x = w.toFracSobolev.toLp x - u.toFracSobolev.toLp x := by
      simpa [z, InhomogFracSobolev.toFracSobolev_sub, RealFracSobolev.toLp_sub] using hsub
    rw [hz_eq]
    exact max_eq_right (sub_nonpos.mpr (hle hxU))
  -- Lower bound on `u`: `0 ≤ ⟨(-Δ)^s u, zp⟩ + M ⟪u, zp⟫`.
  have hu_ge : 0 ≤ u.toFracSobolev.fracDirichletForm zp.toFracSobolev +
      M * ⟪u.toFracSobolev.toLp, zp.toFracSobolev.toLp⟫_ℝ := by
    have hweak := hu zp
    have hrhs_nn : 0 ≤ ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        u.toFracSobolev.toLp x * zp.toFracSobolev.toLp x := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hnn, hzp_nn] with x hux hzx
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hux) hzx
    have hpot_le : (∫ x : E, ‖x‖ ^ 2 * u.toFracSobolev.toLp x * zp.toFracSobolev.toLp x) -
        lam * ⟪u.toFracSobolev.toLp, zp.toFracSobolev.toLp⟫_ℝ ≤
        M * ⟪u.toFracSobolev.toLp, zp.toFracSobolev.toLp⟫_ℝ := by
      rw [inner_toLp_eq_integral, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub (harmonic_integrable_pot_mul u zp)
          ((harmonic_integrable_mul u zp).const_mul lam)]
      refine integral_mono_ae
        ((harmonic_integrable_pot_mul u zp).sub ((harmonic_integrable_mul u zp).const_mul lam))
        ((harmonic_integrable_mul u zp).const_mul M) ?_
      filter_upwards [hnn, hzp_nn, hzp_out] with x hux hzx hzo
      by_cases hxU : x ∈ U
      · have h1 : (‖x‖ ^ 2 - lam) * (u.toFracSobolev.toLp x * zp.toFracSobolev.toLp x) ≤
            M * (u.toFracSobolev.toLp x * zp.toFracSobolev.toLp x) :=
          mul_le_mul_of_nonneg_right (hMU x hxU) (mul_nonneg hux hzx)
        linarith
      · simp [hzo hxU]
    rw [harmonicSchrodingerForm_eq] at hweak
    linarith
  -- Upper bound on `w`: `⟨(-Δ)^s w, zp⟩ + M ⟪w, zp⟫ ≤ 0`.
  have hw_le := hbar zp hzp_nn hzp_out
  -- Combine via `z = zp - zm`, `⟨(-Δ)^s zp, zm⟩ ≤ 0`, and `⟪zm, zp⟫ = 0`.
  have hzm_zp_inner : ⟪zm.toFracSobolev.toLp, zp.toFracSobolev.toLp⟫_ℝ = 0 := by
    rw [inner_toLp_eq_integral]
    refine (integral_congr_ae ?_).trans (integral_zero E ℝ)
    filter_upwards [harmonicNegPart_toLp_ae hs₁ z, harmonicPosPart_toLp_ae hs₁ z] with x hm hp
    rw [hm, hp]
    rcases le_total 0 (z.toFracSobolev.toLp x) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), zero_mul]
    · rw [max_eq_right h, mul_zero]
  have hdir_z : z.toFracSobolev.fracDirichletForm zp.toFracSobolev =
      zp.toFracSobolev.fracSeminormSq -
        zp.toFracSobolev.fracDirichletForm zm.toFracSobolev := by
    have hsub_eq : z = zp - zm := (harmonicPosPart_sub_negPart hs₁ z).symm
    rw [hsub_eq, InhomogFracSobolev.toFracSobolev_sub,
      RealFracSobolev.fracDirichletForm_sub_left, RealFracSobolev.fracSeminormSq_def,
      RealFracSobolev.fracDirichletForm_symm zm.toFracSobolev zp.toFracSobolev]
  have hinner_z : ⟪z.toFracSobolev.toLp, zp.toFracSobolev.toLp⟫_ℝ = harmonicMass zp := by
    have hsub_eq : z = zp - zm := (harmonicPosPart_sub_negPart hs₁ z).symm
    rw [hsub_eq, InhomogFracSobolev.toFracSobolev_sub, RealFracSobolev.toLp_sub,
      inner_sub_left, hzm_zp_inner, sub_zero, harmonicMass_eq_inner_self]
  have hdir_wu : z.toFracSobolev.fracDirichletForm zp.toFracSobolev =
      w.toFracSobolev.fracDirichletForm zp.toFracSobolev -
        u.toFracSobolev.fracDirichletForm zp.toFracSobolev := by
    simp only [z, InhomogFracSobolev.toFracSobolev_sub, RealFracSobolev.fracDirichletForm_sub_left]
  have hinner_wu : ⟪z.toFracSobolev.toLp, zp.toFracSobolev.toLp⟫_ℝ =
      ⟪w.toFracSobolev.toLp, zp.toFracSobolev.toLp⟫_ℝ -
        ⟪u.toFracSobolev.toLp, zp.toFracSobolev.toLp⟫_ℝ := by
    simp only [z, InhomogFracSobolev.toFracSobolev_sub, RealFracSobolev.toLp_sub, inner_sub_left]
  have hcross : zp.toFracSobolev.fracDirichletForm zm.toFracSobolev ≤ 0 :=
    harmonic_dirichlet_posPart_negPart_nonpos hs₁ z
  have hmass_nonpos : M * harmonicMass zp ≤ 0 := by
    have hkin_nn : 0 ≤ zp.toFracSobolev.fracSeminormSq := zp.toFracSobolev.fracSeminormSq_nonneg
    have hM_eq : M * harmonicMass zp =
        M * ⟪w.toFracSobolev.toLp, zp.toFracSobolev.toLp⟫_ℝ -
          M * ⟪u.toFracSobolev.toLp, zp.toFracSobolev.toLp⟫_ℝ := by
      rw [← hinner_z, hinner_wu, mul_sub]
    linarith
  have hmass_zero : harmonicMass zp = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hmass_nonpos hM) (harmonicMass_nonneg zp)
  have hzp_zero : zp.toFracSobolev.toLp = 0 := by
    rw [harmonicMass_eq_norm_toLp_sq] at hmass_zero
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hmass_zero)
  have hzp_ae0 : ∀ᵐ x : E ∂volume, zp.toFracSobolev.toLp x = 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx
    rw [hzp_zero]; exact hx
  filter_upwards [hzp_ae0, harmonicPosPart_toLp_ae hs₁ z,
    Lp.coeFn_sub w.toFracSobolev.toLp u.toFracSobolev.toLp] with x hx0 hxp hsub
  rw [hxp] at hx0
  have hz_eq : z.toFracSobolev.toLp x = w.toFracSobolev.toLp x - u.toFracSobolev.toLp x := by
    simpa [z, InhomogFracSobolev.toFracSobolev_sub, RealFracSobolev.toLp_sub] using hsub
  rw [hz_eq] at hx0
  have hmax : w.toFracSobolev.toLp x - u.toFracSobolev.toLp x ≤ 0 := by
    linarith [le_max_left (w.toFracSobolev.toLp x - u.toFracSobolev.toLp x) 0]
  linarith

end Comparison

/-! ### 2. Nonlocal Strong Maximum Principle (`0 < s < 1`) -/

section NonlocalCase

private lemma fracLaplacianPointwise_add [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {φ₁ φ₂ : E → ℝ} (hφ₁ : ContDiff ℝ (⊤ : ℕ∞) φ₁) (hc₁ : HasCompactSupport φ₁)
    (hφ₂ : ContDiff ℝ (⊤ : ℕ∞) φ₂) (hc₂ : HasCompactSupport φ₂) (x : E) :
    fracLaplacianPointwise s (fun y ↦ φ₁ y + φ₂ y) x =
      fracLaplacianPointwise s φ₁ x + fracLaplacianPointwise s φ₂ x := by
  rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def, fracLaplacianPointwise_def,
    ← mul_add, ← integral_add (integrable_second_diff_div_rpow hs₀ hs₁ hφ₁ hc₁ x)
      (integrable_second_diff_div_rpow hs₀ hs₁ hφ₂ hc₂ x)]
  congr 1; refine integral_congr_ae (.of_forall fun h ↦ ?_); ring

private lemma fracLaplacianPointwise_const_mul {s : ℝ} (c : ℝ) (φ : E → ℝ) (x : E) :
    fracLaplacianPointwise s (fun y ↦ c * φ y) x = c * fracLaplacianPointwise s φ x := by
  rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def]
  have hring : (fun h : E ↦
      (c * φ (x + h) + c * φ (x - h) - 2 * (c * φ x)) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) =
      fun h : E ↦ c * ((φ (x + h) + φ (x - h) - 2 * φ x) /
        ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
    ext h; ring
  rw [hring, integral_const_mul]; ring

private lemma strong_max_principle_lt_one [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s < 1) {u : HarmonicFracSobolev E hs}
    (hu : IsHarmonicWeakSolution q lam u)
    {f : E → ℝ} (hf : Continuous f) (hfae : (u.toFracSobolev.toLp : E → ℝ) =ᵐ[volume] f)
    (hf_nn : ∀ x : E, 0 ≤ f x) {x₁ : E} (hx₁ : 0 < f x₁) (x₀ : E) :
    0 < f x₀ := by
  by_contra hle0
  have hx₀ : f x₀ = 0 := le_antisymm (not_lt.mp hle0) (hf_nn x₀)
  have hne : x₁ ≠ x₀ := fun h ↦ by rw [h, hx₀] at hx₁; exact lt_irrefl 0 hx₁
  set r : ℝ := dist x₁ x₀ / 3
  have hr_pos : 0 < r := div_pos (dist_pos.mpr hne) (by norm_num)
  -- Pick `0 < δ < r` such that `f y ≥ f x₁ / 2` on `closedBall x₁ δ`.
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hf.continuousAt (f x₁ / 2) (by linarith)
  set δ : ℝ := min (r / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hf_on_ball : ∀ y ∈ closedBall x₁ δ, f x₁ / 2 ≤ f y := fun y hy ↦ by
    have hdist : dist y x₁ < δ₀ := lt_of_le_of_lt (mem_closedBall.mp hy) hδ_lt_δ₀
    have hval := hδ₀ hdist
    rw [Real.dist_eq] at hval
    linarith [(abs_lt.mp hval).1]
  -- Exterior bump `η = (f x₁ / 2) * b₁` supported in `closedBall x₁ δ`, with `0 ≤ η ≤ f`.
  let b₁ : ContDiffBump x₁ := ⟨δ / 2, δ, by linarith, by linarith⟩
  let η : E → ℝ := fun y ↦ (f x₁ / 2) * b₁ y
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_const.mul b₁.contDiff
  have hη_cs : HasCompactSupport η := b₁.hasCompactSupport.mul_left
  have hη_le_f : ∀ y : E, η y ≤ f y := fun y ↦ by
    by_cases hy : y ∈ closedBall x₁ δ
    · calc η y = (f x₁ / 2) * b₁ y := rfl
        _ ≤ (f x₁ / 2) * 1 := mul_le_mul_of_nonneg_left b₁.le_one (by linarith)
        _ = f x₁ / 2 := mul_one _
        _ ≤ f y := hf_on_ball y hy
    · have h0 : b₁ y = 0 := b₁.zero_of_le_dist (not_le.mp (by simpa [mem_closedBall] using hy)).le
      simp only [η, h0, mul_zero]; exact hf_nn y
  have htsupp_η : tsupport η ⊆ closedBall x₁ δ :=
    (tsupport_mul_subset_right (f := fun _ ↦ f x₁ / 2) (g := b₁)).trans b₁.tsupport_eq.subset
  -- Uniform negative bound on `(-Δ)^s η` inside `U := ball x₀ r`.
  set U : Set E := ball x₀ r
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα_pos : 0 < α := by positivity
  set cK : ℝ := MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s)
  have hcK_pos : 0 < cK :=
    MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E) (by linarith) (by linarith)
  have hvol_pos : 0 < (volume (ball x₁ (δ / 2))).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x₁ (by linarith)).ne'
      measure_ball_lt_top.ne
  set c₂ : ℝ := cK * ((f x₁ / 2) / (5 * r) ^ α * (volume (ball x₁ (δ / 2))).toReal)
  have hc₂_pos : 0 < c₂ := by positivity
  have hη_lap_le : ∀ x ∈ U, fracLaplacianPointwise s η x ≤ -c₂ := fun x hx ↦ by
    have hx_not_cl : x ∉ closedBall x₁ δ := by
      intro hmem
      have h1 : dist x x₁ ≤ δ := mem_closedBall.mp hmem
      have h2 : dist x x₀ < r := mem_ball.mp hx
      have h3 : dist x₁ x₀ ≤ dist x₁ x + dist x x₀ := dist_triangle x₁ x x₀
      rw [dist_comm x₁ x] at h3
      have hr3 : 3 * r = dist x₁ x₀ := by dsimp only [r]; ring
      linarith
    have hx_not_tsupp : x ∉ tsupport η := fun h ↦ hx_not_cl (htsupp_η h)
    rw [fracLaplacianPointwise_eq_of_notMem_tsupport hs hη_cd hη_cs hx_not_tsupp]
    -- Show `∫ y, η y / ‖x - y‖^α ≥ (f x₁ / 2) / (5r)^α * volume(ball x₁ (δ/2)).toReal`.
    have hη_nn : ∀ y : E, 0 ≤ η y := fun y ↦ mul_nonneg (by linarith) b₁.nonneg
    have hdist_low : ∀ y ∈ closedBall x₁ δ, r ≤ ‖x - y‖ := fun y hy ↦ by
      have h1 : dist y x₁ ≤ δ := mem_closedBall.mp hy
      have h2 : dist x x₀ < r := mem_ball.mp hx
      have h3 : dist x₁ x₀ ≤ dist x₁ y + (dist y x + dist x x₀) :=
        (dist_triangle x₁ y x₀).trans (add_le_add_right (dist_triangle y x x₀) _)
      rw [dist_comm x₁ y, dist_comm y x, dist_eq_norm x y] at h3
      have hr3 : 3 * r = dist x₁ x₀ := by dsimp only [r]; ring
      linarith
    have hint_all : Integrable (fun y : E ↦ η y / ‖x - y‖ ^ α) volume := by
      have hm2 : Measurable (fun y : E ↦ (‖x - y‖ ^ α)⁻¹) :=
        ((continuous_const.sub continuous_id).measurable.norm.pow_const α).inv
      have hm : AEStronglyMeasurable (fun y : E ↦ η y / ‖x - y‖ ^ α) volume :=
        (hη_cd.continuous.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
          (.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)
      refine ((hη_cd.continuous.integrable_of_hasCompactSupport hη_cs).norm.const_mul
        (r ^ (-α))).mono' hm (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ closedBall x₁ δ
      · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [← Real.rpow_neg (norm_nonneg _)]
        exact Real.rpow_le_rpow_of_nonpos hr_pos (hdist_low y hy) (neg_nonpos.mpr hα_pos.le)
      · have h0 : η y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (htsupp_η h))
        simp only [h0, zero_div, norm_zero]; positivity
    have hset_le : ∫ y in ball x₁ (δ / 2), η y / ‖x - y‖ ^ α ≤
        ∫ y : E, η y / ‖x - y‖ ^ α :=
      setIntegral_le_integral hint_all (.of_forall fun y ↦ div_nonneg (hη_nn y) (by positivity))
    have hconst_le : (f x₁ / 2) / (5 * r) ^ α * (volume (ball x₁ (δ / 2))).toReal ≤
        ∫ y in ball x₁ (δ / 2), η y / ‖x - y‖ ^ α := by
      have hconst_int : IntegrableOn (fun _ : E ↦ (f x₁ / 2) / (5 * r) ^ α)
          (ball x₁ (δ / 2)) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hconst_eq : ∫ _ in ball x₁ (δ / 2), ((f x₁ / 2) / (5 * r) ^ α) =
          (f x₁ / 2) / (5 * r) ^ α * (volume (ball x₁ (δ / 2))).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      rw [← hconst_eq]
      refine setIntegral_mono_on hconst_int hint_all.integrableOn measurableSet_ball fun y hy ↦ ?_
      have hb1 : b₁ y = 1 := b₁.one_of_mem_closedBall (ball_subset_closedBall hy)
      have hηy : η y = f x₁ / 2 := by simp [η, hb1]
      rw [hηy]
      have hnorm_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hr_pos
        (hdist_low y (ball_subset_closedBall (ball_subset_ball (by linarith) hy)))
      have hnorm_le : ‖x - y‖ ≤ 5 * r := by
        rw [← dist_eq_norm]
        have h1 : dist x x₀ < r := mem_ball.mp hx
        have h2 : dist y x₁ < δ / 2 := mem_ball.mp hy
        have htri : dist x y ≤ dist x x₀ + (dist x₀ x₁ + dist x₁ y) :=
          (dist_triangle x x₀ y).trans (add_le_add_right (dist_triangle x₀ x₁ y) _)
        rw [dist_comm x₀ x₁, dist_comm x₁ y] at htri
        have hr3 : 3 * r = dist x₁ x₀ := by dsimp only [r]; ring
        linarith
      exact div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hnorm_pos α)
        (Real.rpow_le_rpow hnorm_pos.le hnorm_le hα_pos.le)
    have hmul := mul_le_mul_of_nonneg_left (hconst_le.trans hset_le) hcK_pos.le
    change -cK * ∫ y : E, η y / ‖x - y‖ ^ α ≤ -c₂
    change cK * ((f x₁ / 2) / (5 * r) ^ α * (volume (ball x₁ (δ / 2))).toReal) ≤ _ at hmul
    linarith
  -- Interior bump `b₀` supported in `closedBall x₀ r` with `b₀ x₀ = 1`.
  let b₀ : ContDiffBump x₀ := ⟨r / 2, r, by linarith, by linarith⟩
  obtain ⟨C₀, hC₀_nn, hC₀_bd⟩ := exists_bound_fracLaplacianPointwise hs hs₁
    b₀.contDiff b₀.hasCompactSupport
  have hC₀ : ∀ x : E, fracLaplacianPointwise s b₀ x ≤ C₀ := fun x ↦ by
    have h1 : |fracLaplacianPointwise s b₀ x| ≤ C₀ / (1 + ‖x‖ ^ α) := hC₀_bd x
    have hden : 1 ≤ 1 + ‖x‖ ^ α := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) α)
    exact (le_abs_self _).trans (h1.trans (div_le_self hC₀_nn hden))
  -- Choose `M > 0` bounding `‖x‖² - λ` on `U = ball x₀ r`, and `ε > 0` small.
  set M : ℝ := max 1 ((‖x₀‖ + r) ^ 2 - lam)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMU : ∀ x ∈ U, ‖x‖ ^ 2 - lam ≤ M := fun x hx ↦ by
    have hnx : ‖x‖ ≤ ‖x₀‖ + r := by
      have h1 : ‖x - x₀‖ < r := by simpa [U, mem_ball, dist_eq_norm] using hx
      have h2 := norm_sub_norm_le x x₀
      linarith
    have hsq : ‖x‖ ^ 2 ≤ (‖x₀‖ + r) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hnx 2
    exact (sub_le_sub_right hsq lam).trans (le_max_right _ _)
  set ε : ℝ := c₂ / (C₀ + M + 1)
  have hε_pos : 0 < ε := by positivity
  let wfn : E → ℝ := fun y ↦ ε * b₀ y + η y
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) wfn := (contDiff_const.mul b₀.contDiff).add hη_cd
  have hw_cs : HasCompactSupport wfn := b₀.hasCompactSupport.mul_left.add hη_cs
  set w : HarmonicFracSobolev E hs := harmonicOfCompactSupport hs hw_cd hw_cs
  have hle_ae : ∀ᵐ x : E ∂volume, w.toFracSobolev.toLp x ≤ u.toFracSobolev.toLp x := by
    refine ae_le_of_harmonicWeakSolution_and_barrier hs₁.le hM_pos hMU
      (hfae.mono fun x hx ↦ hx.symm ▸ hf_nn x) hu ?_ ?_
    · filter_upwards [harmonicOfCompactSupport_toLp_ae hs hw_cd hw_cs, hfae] with x hwx hux hxU
      rw [hwx, hux]
      have hb0 : b₀ x = 0 := b₀.zero_of_le_dist (not_lt.mp (by simpa [U, mem_ball] using hxU))
      simpa [wfn, hb0] using hη_le_f x
    · intro v hv_nn hv_out
      rw [inner_toLp_eq_integral, ← integral_const_mul,
        harmonicOfCompactSupport_toFracSobolev, RealFracSobolev.fracDirichletForm_symm,
        ← fracLaplacianPairing_eq_fracDirichletForm hs hs₁ v.toFracSobolev hw_cd hw_cs,
        fracLaplacianPairing_def]
      have hint₁ : Integrable (fun x : E ↦ v.toFracSobolev.toLp x *
          fracLaplacianPointwise s wfn x) volume :=
        integrable_mul_fracLaplacianPointwise hs hs₁
          (memWeightedLs_of_memLp hs one_le_two (Lp.memLp v.toFracSobolev.toLp)) hw_cd hw_cs
      have hint₂ : Integrable (fun x : E ↦ M *
          ((RealFracSobolev.ofCompactSupport (s := s) hw_cd hw_cs).toLp x *
            v.toFracSobolev.toLp x)) volume :=
        (harmonic_integrable_mul w v).const_mul M
      rw [← integral_add hint₁ hint₂]
      refine integral_nonpos_of_ae ?_
      filter_upwards [hv_nn, hv_out, RealFracSobolev.ofCompactSupport_toLp_ae (s := s) hw_cd hw_cs]
        with x hvx hvo hwx
      by_cases hxU : x ∈ U
      · rw [hwx]
        have hηx : η x = 0 := by
          have hx_not_cl : x ∉ closedBall x₁ δ := by
            intro hmem
            have h1 : dist x x₁ ≤ δ := mem_closedBall.mp hmem
            have h2 : dist x x₀ < r := mem_ball.mp hxU
            have h3 : dist x₁ x₀ ≤ dist x₁ x + dist x x₀ := dist_triangle x₁ x x₀
            rw [dist_comm x₁ x] at h3
            have hr3 : 3 * r = dist x₁ x₀ := by dsimp only [r]; ring
            linarith
          exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx_not_cl (htsupp_η h))
        have hlap : fracLaplacianPointwise s wfn x =
            ε * fracLaplacianPointwise s b₀ x + fracLaplacianPointwise s η x := by
          rw [fracLaplacianPointwise_add hs hs₁ (contDiff_const.mul b₀.contDiff)
            b₀.hasCompactSupport.mul_left hη_cd hη_cs, fracLaplacianPointwise_const_mul]
        have hsum_le : fracLaplacianPointwise s wfn x + M * wfn x ≤ 0 := by
          rw [hlap]
          have h1 : ε * fracLaplacianPointwise s b₀ x ≤ ε * C₀ :=
            mul_le_mul_of_nonneg_left (hC₀ x) hε_pos.le
          have h2 : fracLaplacianPointwise s η x ≤ -c₂ := hη_lap_le x hxU
          have h3 : M * wfn x ≤ M * ε := by
            have hwfn_le : wfn x ≤ ε := by
              simp only [wfn, hηx, add_zero]
              simpa using mul_le_mul_of_nonneg_left b₀.le_one hε_pos.le
            exact mul_le_mul_of_nonneg_left hwfn_le hM_pos.le
          have hε_eq : ε * (C₀ + M + 1) = c₂ := div_mul_cancel₀ c₂ (by positivity)
          nlinarith
        have hfac : v.toFracSobolev.toLp x * fracLaplacianPointwise s wfn x +
            M * (wfn x * v.toFracSobolev.toLp x) =
            v.toFracSobolev.toLp x * (fracLaplacianPointwise s wfn x + M * wfn x) := by ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos hvx hsum_le
      · simp [hvo hxU]
  have hwf_ae : ∀ᵐ x : E ∂volume, wfn x ≤ f x := by
    filter_upwards [hle_ae, harmonicOfCompactSupport_toLp_ae hs hw_cd hw_cs, hfae] with x h1 h2 h3
    rwa [h2, h3] at h1
  have hx₀_le : wfn x₀ ≤ f x₀ := continuous_le_of_ae_le hw_cd.continuous hf hwf_ae x₀
  have hw₀ : wfn x₀ ≥ ε := by
    have hb0 : b₀ x₀ = 1 := b₀.one_of_mem_closedBall (mem_closedBall_self b₀.rIn_pos.le)
    have hη_nn : 0 ≤ η x₀ := mul_nonneg (by linarith) b₁.nonneg
    simp only [wfn, hb0, mul_one]; linarith
  linarith

end NonlocalCase

/-! ### 3. Local Strong Maximum Principle (`s = 1`, Hopf Annulus Barrier) -/

section LocalCase

private lemma dirichletForm_one_ofCompactSupport {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (v : RealFracSobolev E 1) :
    (RealFracSobolev.ofCompactSupport (s := 1) hφ hc).fracDirichletForm v =
      ∫ x : E, (-Δ φ x) * v.toLp x := by
  let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ, hc, subset_univ _⟩
  have hφ_eq : RealFracSobolev.ofCompactSupport (s := 1) hφ hc =
      W1p.toRealFracSobolevOne (W1p.ofTestFunctionₗ volume ⊤ 2 ψ) := by
    apply RealFracSobolev.ext
    apply Lp.ext
    filter_upwards [RealFracSobolev.ofCompactSupport_toLp_ae (s := 1) hφ hc,
      W1p.toLp_toRealFracSobolevOne_ae (W1p.ofTestFunctionₗ volume ⊤ 2 ψ),
      W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  set w := W1p.toRealFracSobolevOne.symm v
  have hv_eq : v = W1p.toRealFracSobolevOne w := (W1p.toRealFracSobolevOne.apply_symm_apply v).symm
  rw [hφ_eq, hv_eq, W1p.fracDirichletForm_toRealFracSobolevOne, L2.inner_def]
  conv_lhs => arg 1; rw [W1p.volume_restrict_top]
  have hgrad_inner : ∫ x : E, ⟪W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ 2 ψ) x,
      W1p.gradient w x⟫_ℝ = ∫ x : E, ⟪∇ φ x, W1p.gradient w x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ] with x hx
    rw [hx]; rfl
  rw [hgrad_inner]
  have hweak : HasWeakFDerivOn volume (⊤ : Opens E) (W1p.value w)
      (fun x ↦ innerSL ℝ (W1p.gradient w x)) := W1p.hasWeakFDerivOn w
  have hibp := hweak.integral_laplacian_smul_eq_neg_integral_inner ψ
  have hval_ae : (W1p.value w : E → ℝ) =ᵐ[volume] v.toLp := by
    have h := W1p.toLp_toRealFracSobolevOne_ae w
    rw [← hv_eq] at h
    exact h.symm
  have h1 : ∫ x : E, Δ φ x * v.toLp x = -∫ x : E, ⟪∇ φ x, W1p.gradient w x⟫_ℝ := by
    have hcongr : ∫ x : E, Δ φ x * v.toLp x = ∫ x : E, Δ (ψ : E → ℝ) x • W1p.value w x := by
      refine integral_congr_ae ?_
      filter_upwards [hval_ae] with x hx
      simp [ψ, hx, smul_eq_mul]
    rw [hcongr, hibp]; rfl
  have h2 : ∫ x : E, (-Δ φ x) * v.toLp x = -(∫ x : E, Δ φ x * v.toLp x) := by
    simp_rw [neg_mul]; exact integral_neg _
  rw [← hv_eq]
  linarith

private lemma laplacian_hopf_barrier (α R x : ℝ) :
    let ρ : ℝ → ℝ := fun t ↦ Real.exp (-α * t) - Real.exp (-α * R ^ 2)
    ContDiff ℝ 2 ρ ∧
    deriv ρ x = -α * Real.exp (-α * x) ∧
    deriv (deriv ρ) x = α ^ 2 * Real.exp (-α * x) := by
  intro ρ
  have hcd : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  have hd1 : ∀ t : ℝ, HasDerivAt ρ (-α * Real.exp (-α * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    have hexp := (Real.hasDerivAt_exp (-α * t)).comp t hlin
    simpa [ρ, mul_comm] using hexp.sub_const (Real.exp (-α * R ^ 2))
  have hd1_eq : deriv ρ = fun t ↦ -α * Real.exp (-α * t) := funext fun t ↦ (hd1 t).deriv
  have hd2 : HasDerivAt (deriv ρ) (α ^ 2 * Real.exp (-α * x)) x := by
    rw [hd1_eq]
    have hlin : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) x := by
      simpa using (hasDerivAt_id x).const_mul (-α)
    have hexp := ((Real.hasDerivAt_exp (-α * x)).comp x hlin).const_mul (-α)
    have hEq : (fun y : ℝ ↦ -α * (Real.exp ∘ fun s : ℝ ↦ -α * s) y) =
        fun t : ℝ ↦ -α * Real.exp (-α * t) := rfl
    rw [hEq] at hexp
    convert hexp using 1; ring
  exact ⟨hcd.of_le (by simp), (hd1 x).deriv, hd2.deriv⟩

private lemma strong_max_principle_one {q lam : ℝ}
    {u : HarmonicFracSobolev E zero_lt_one}
    (hu : IsHarmonicWeakSolution q lam u)
    {f : E → ℝ} (hf : Continuous f) (hfae : (u.toFracSobolev.toLp : E → ℝ) =ᵐ[volume] f)
    (hf_nn : ∀ x : E, 0 ≤ f x) {x₁' : E} (hx₁' : 0 < f x₁') (z₀ : E) :
    0 < f z₀ := by
  by_contra hle0
  have hz₀ : f z₀ = 0 := le_antisymm (not_lt.mp hle0) (hf_nn z₀)
  -- Pick `x₀ ∈ {f = 0}` minimizing `dist x₁' x`.
  let K : Set E := {x : E | f x = 0} ∩ closedBall x₁' (dist x₁' z₀)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall x₁' (dist x₁' z₀)).inter_left (isClosed_eq hf continuous_const)
  have hK_ne : K.Nonempty := ⟨z₀, hz₀, by rw [mem_closedBall, dist_comm]⟩
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK_compact.exists_isMinOn hK_ne
    (continuous_const.dist continuous_id).continuousOn
  have hx₀_zero : f x₀ = 0 := hx₀K.1
  have hne : x₁' ≠ x₀ := fun h ↦ by rw [h, hx₀_zero] at hx₁'; exact lt_irrefl 0 hx₁'
  have hball_pos : ∀ y ∈ ball x₁' (dist x₁' x₀), 0 < f y := fun y hy ↦ by
    have hlt : dist x₁' y < dist x₁' x₀ := by rwa [mem_ball, dist_comm] at hy
    have hy_cl : y ∈ closedBall x₁' (dist x₁' z₀) := by
      have hle_z : dist x₁' x₀ ≤ dist x₁' z₀ := by
        simpa [mem_closedBall, dist_comm] using hx₀K.2
      rw [mem_closedBall, dist_comm]
      exact hlt.le.trans hle_z
    by_contra hy_le
    have hy0 : f y = 0 := le_antisymm (not_lt.mp hy_le) (hf_nn y)
    have hge : dist x₁' x₀ ≤ dist x₁' y := hx₀_min ⟨hy0, hy_cl⟩
    linarith
  -- Construct interior ball `ball c r ⊂ {f > 0}` touching `x₀` at `‖x₀ - c‖ = r`.
  set c : E := (1 / 2 : ℝ) • (x₁' + x₀)
  set r : ℝ := dist x₁' x₀ / 2
  have hr_pos : 0 < r := div_pos (dist_pos.mpr hne) two_pos
  have hr2_eq : 2 * r = dist x₁' x₀ := by dsimp only [r]; ring
  have hx₀_sub_c : ‖x₀ - c‖ = r := by
    have heq : x₀ - c = (1 / 2 : ℝ) • (x₀ - x₁') := by
      simp only [c]; module
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm]
    dsimp only [r]; ring
  have hc_dist_x₁' : dist x₁' c = r := by
    rw [dist_eq_norm]
    have heq : x₁' - c = (1 / 2 : ℝ) • (x₁' - x₀) := by
      simp only [c]; module
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
    dsimp only [r]; ring
  have hcl_sub : closedBall c (r / 2) ⊆ ball x₁' (dist x₁' x₀) := fun y hy ↦ by
    rw [mem_ball, dist_comm]
    have h1 : dist c y ≤ r / 2 := by rw [dist_comm]; exact mem_closedBall.mp hy
    have h2 : dist x₁' y ≤ dist x₁' c + dist c y := dist_triangle x₁' c y
    linarith
  obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
    (isCompact_closedBall c (r / 2)).exists_isMinOn
      ⟨c, mem_closedBall_self (by linarith)⟩ hf.continuousOn
  set m : ℝ := f y_min
  have hm_pos : 0 < m := hball_pos y_min (hcl_sub hy_min_mem)
  have hf_on_inner : ∀ y ∈ closedBall c (r / 2), m ≤ f y := fun y hy ↦ hy_min hy
  -- Open annulus `U = {x | r / 2 < ‖x - c‖ < R}` with `R = 5 * r / 4`, containing `x₀`.
  set R : ℝ := 5 * r / 4
  have hR_def : R = 5 * r / 4 := rfl
  have hR_gt : r < R := by linarith
  set U : Set E := {x : E | r / 2 < ‖x - c‖ ∧ ‖x - c‖ < R}
  set M : ℝ := max 1 ((‖c‖ + R) ^ 2 - lam)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMU : ∀ x ∈ U, ‖x‖ ^ 2 - lam ≤ M := fun x hx ↦ by
    have hnx : ‖x‖ ≤ ‖c‖ + R := by
      have h1 := norm_sub_norm_le x c
      linarith [hx.2]
    exact (sub_le_sub_right (pow_le_pow_left₀ (norm_nonneg x) hnx 2) lam).trans (le_max_right _ _)
  -- Exponential Hopf barrier `g(x) = exp (-α ‖x - c‖²) - exp (-α R²)`, cutoff by `χ`.
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := (2 * N + M + 1) / r ^ 2 + 1
  have hα_gt_one : 1 < α := by
    have : 0 < (2 * N + M + 1) / r ^ 2 := by positivity
    linarith
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt_one
  let ρ : ℝ → ℝ := fun t ↦ Real.exp (-α * t) - Real.exp (-α * R ^ 2)
  let g : E → ℝ := fun x ↦ ρ (‖x - c‖ ^ 2)
  let χ : ContDiffBump c := ⟨R, 3 * r / 2, by linarith, by linarith⟩
  let wfn : E → ℝ := fun x ↦ m * (χ x * g x)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
    exact hρ_cd.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) wfn := contDiff_const.mul (χ.contDiff.mul hg_cd)
  have hw_cs : HasCompactSupport wfn := (χ.hasCompactSupport.mul_right).mul_left
  set w : HarmonicFracSobolev E zero_lt_one := harmonicOfCompactSupport zero_lt_one hw_cd hw_cs
  -- On `U`, `wfn =ᶠ[𝓝 x] fun y ↦ m * g y`, so `-Δ wfn x + M * wfn x ≤ 0`.
  have hbar_pt : ∀ x ∈ U, -Δ wfn x + M * wfn x ≤ 0 := fun x hx ↦ by
    have hx_ball : x ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hx.2
    have hev : wfn =ᶠ[𝓝 x] fun y : E ↦ m * g y := by
      filter_upwards [isOpen_ball.mem_nhds hx_ball] with y hy
      have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hy)
      simp [wfn, hχ1]
    have hΔ_eq : Δ wfn x = m * Δ g x := by
      rw [(laplacian_congr_nhds hev).eq_of_nhds]
      exact laplacian_smul m (hg_cd.of_le (by simp)).contDiffAt
    have hΔg : Δ g x = (4 * α ^ 2 * ‖x - c‖ ^ 2 - 2 * N * α) * Real.exp (-α * ‖x - c‖ ^ 2) := by
      have hsub : g = fun y : E ↦ (fun z : E ↦ ρ (‖z‖ ^ 2)) (y + (-c)) := by
        ext y; simp [g, sub_eq_add_neg]
      rw [hsub]
      have htrans := congrFun (laplacian_comp_add_right (fun z : E ↦ ρ (‖z‖ ^ 2)) (-c)) x
      rw [htrans, ← sub_eq_add_neg]
      obtain ⟨hρ2, hd1, hd2⟩ := laplacian_hopf_barrier α R (‖x - c‖ ^ 2)
      rw [hρ2.contDiffAt.laplacian_comp_norm_sq, hd1, hd2]
      simp only [N]; ring
    have hwfn_x : wfn x = m * g x := by
      have hχ1 : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx_ball)
      simp [wfn, hχ1]
    have hexp_pos : 0 < Real.exp (-α * ‖x - c‖ ^ 2) := Real.exp_pos _
    have hg_le : g x ≤ Real.exp (-α * ‖x - c‖ ^ 2) := by
      simp only [g, ρ]; linarith [Real.exp_pos (-α * R ^ 2)]
    have hnorm_sq_gt : r ^ 2 / 4 < ‖x - c‖ ^ 2 := by
      have h1 : (r / 2) ^ 2 < ‖x - c‖ ^ 2 :=
        pow_lt_pow_left₀ hx.1 (by linarith) two_ne_zero
      linarith
    have hcoeff_neg : -4 * α ^ 2 * ‖x - c‖ ^ 2 + 2 * N * α + M ≤ 0 := by
      have h1 : α * r ^ 2 > 2 * N + M + 1 := by
        have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
        have : α * r ^ 2 = (2 * N + M + 1) + r ^ 2 := by
          simp only [α]; field_simp
        linarith
      have h2 : α ^ 2 * r ^ 2 > 2 * N * α + M := by
        nlinarith [show 0 ≤ N from Nat.cast_nonneg _]
      nlinarith [sq_pos_of_pos hα_pos]
    rw [hΔ_eq, hΔg, hwfn_x]
    have hmain : (-4 * α ^ 2 * ‖x - c‖ ^ 2 + 2 * N * α) * Real.exp (-α * ‖x - c‖ ^ 2) +
        M * g x ≤ 0 := by
      have hMg : M * g x ≤ M * Real.exp (-α * ‖x - c‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hg_le hM_pos.le
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hcoeff_neg hexp_pos.le]
    nlinarith
  -- Apply variational comparison lemma.
  have hle_ae : ∀ᵐ x : E ∂volume, w.toFracSobolev.toLp x ≤ u.toFracSobolev.toLp x := by
    refine ae_le_of_harmonicWeakSolution_and_barrier le_rfl hM_pos hMU
      (hfae.mono fun x hx ↦ hx.symm ▸ hf_nn x) hu ?_ ?_
    · filter_upwards [harmonicOfCompactSupport_toLp_ae zero_lt_one hw_cd hw_cs, hfae]
        with x hwx hux hxU
      rw [hwx, hux]
      by_cases h1 : ‖x - c‖ ≤ r / 2
      · have hx_cl : x ∈ closedBall c (r / 2) := by simpa [mem_closedBall, dist_eq_norm] using h1
        have hg_le1 : g x ≤ 1 := by
          have hexp_le : Real.exp (-α * ‖x - c‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - c‖])
          simp only [g, ρ]; linarith [Real.exp_pos (-α * R ^ 2)]
        have hχg : χ x * g x ≤ 1 := by
          rcases le_total 0 (g x) with hgn | hgp
          · calc χ x * g x ≤ 1 * g x := mul_le_mul_of_nonneg_right χ.le_one hgn
              _ = g x := one_mul _
              _ ≤ 1 := hg_le1
          · exact (mul_nonpos_of_nonneg_of_nonpos χ.nonneg hgp).trans zero_le_one
        calc wfn x = m * (χ x * g x) := rfl
          _ ≤ m * 1 := mul_le_mul_of_nonneg_left hχg hm_pos.le
          _ = m := mul_one m
          _ ≤ f x := hf_on_inner x hx_cl
      · have hR_le : R ≤ ‖x - c‖ := by
          by_contra hlt
          exact hxU ⟨not_le.mp h1, not_le.mp hlt⟩
        have hg_nonpos : g x ≤ 0 := by
          simp only [g, ρ, sub_nonpos]
          refine Real.exp_le_exp.mpr ?_
          have hsq : R ^ 2 ≤ ‖x - c‖ ^ 2 := pow_le_pow_left₀ (by linarith) hR_le 2
          nlinarith
        exact (mul_nonpos_of_nonneg_of_nonpos hm_pos.le
          (mul_nonpos_of_nonneg_of_nonpos χ.nonneg hg_nonpos)).trans (hf_nn x)
    · intro v hv_nn hv_out
      rw [inner_toLp_eq_integral, ← integral_const_mul,
        harmonicOfCompactSupport_toFracSobolev,
        dirichletForm_one_ofCompactSupport hw_cd hw_cs v.toFracSobolev]
      have hint₁ : Integrable (fun x : E ↦ (-Δ wfn x) * v.toFracSobolev.toLp x) volume := by
        have hΔ_cd : ContDiff ℝ (⊤ : ℕ∞) (Δ wfn) := hw_cd.laplacian (by simp)
        have hΔ_cs : HasCompactSupport (Δ wfn) := hw_cs.laplacian
        have hmem : MemLp (-Δ wfn) 2 (volume : Measure E) :=
          hΔ_cd.continuous.neg.memLp_of_hasCompactSupport hΔ_cs.neg
        exact hmem.integrable_mul (Lp.memLp v.toFracSobolev.toLp)
      have hint₂ : Integrable (fun x : E ↦ M *
          ((RealFracSobolev.ofCompactSupport (s := 1) hw_cd hw_cs).toLp x *
            v.toFracSobolev.toLp x)) volume :=
        (harmonic_integrable_mul w v).const_mul M
      rw [← integral_add hint₁ hint₂]
      refine integral_nonpos_of_ae ?_
      filter_upwards [hv_nn, hv_out,
        RealFracSobolev.ofCompactSupport_toLp_ae (s := 1) hw_cd hw_cs] with x hvx hvo hwx
      by_cases hxU : x ∈ U
      · rw [hwx]
        have hfac : (-Δ wfn x) * v.toFracSobolev.toLp x + M * (wfn x * v.toFracSobolev.toLp x) =
            (-Δ wfn x + M * wfn x) * v.toFracSobolev.toLp x := by ring
        rw [hfac]
        exact mul_nonpos_of_nonpos_of_nonneg (hbar_pt x hxU) hvx
      · simp [hvo hxU]
  have hwf_ae : ∀ᵐ x : E ∂volume, wfn x ≤ f x := by
    filter_upwards [hle_ae, harmonicOfCompactSupport_toLp_ae zero_lt_one hw_cd hw_cs, hfae]
      with x h1 h2 h3
    rwa [h2, h3] at h1
  have hx₀_le : wfn x₀ ≤ f x₀ := continuous_le_of_ae_le hw_cd.continuous hf hwf_ae x₀
  have hw₀_pos : 0 < wfn x₀ := by
    have hχ1 : χ x₀ = 1 := χ.one_of_mem_closedBall
      (by rw [mem_closedBall, dist_eq_norm, hx₀_sub_c]; exact hR_gt.le)
    have hg_pos : 0 < g x₀ := by
      simp only [g, ρ, hx₀_sub_c, sub_pos]
      refine Real.exp_lt_exp.mpr ?_
      have hsq : r ^ 2 < R ^ 2 := pow_lt_pow_left₀ hR_gt hr_pos.le two_ne_zero
      nlinarith
    simp only [wfn, hχ1, one_mul]
    exact mul_pos hm_pos hg_pos
  linarith

end LocalCase

/-! ### 4. Unified Strong Maximum Principle (`0 < s ≤ 1`) -/

section MainTheorem

/-- **Strong maximum principle for harmonic-potential fractional Schrödinger equations**
(`0 < s ≤ 1`): every nonzero a.e.-nonnegative weak solution of
`(-Δ)^s u + ‖x‖² u - λ u = |u|^{q-2} u` in `HarmonicFracSobolev E hs` that admits a continuous
representative `f : E → ℝ` satisfies `0 < f x` for all `x : E`. -/
theorem exists_pos_continuous_rep_of_continuous_rep [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) {u : HarmonicFracSobolev E hs}
    (hu_ne : u ≠ 0) (hnn : ∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x)
    (hu : IsHarmonicWeakSolution q lam u)
    {f : E → ℝ} (hf : Continuous f) (hfae : (u.toFracSobolev.toLp : E → ℝ) =ᵐ[volume] f) :
    ∃ g : E → ℝ, Continuous g ∧ (∀ x : E, 0 < g x) ∧
      (u.toFracSobolev.toLp : E → ℝ) =ᵐ[volume] g := by
  have hf_nn : ∀ x : E, 0 ≤ f x := fun x ↦
    continuous_le_of_ae_le continuous_const hf
      (by filter_upwards [hnn, hfae] with y h1 h2; rwa [h2] at h1) x
  have hex_pos : ∃ x₁ : E, 0 < f x₁ := by
    by_contra hno
    push Not at hno
    have hf0 : ∀ x : E, f x = 0 := fun x ↦ le_antisymm (hno x) (hf_nn x)
    have hlp0 : u.toFracSobolev.toLp = 0 := by
      apply Lp.ext
      filter_upwards [hfae, Lp.coeFn_zero ℝ 2 volume] with x h1 h2
      rw [h1, hf0 x]; exact h2.symm
    exact hu_ne (InhomogFracSobolev.ext (RealFracSobolev.ext hlp0))
  obtain ⟨x₁, hx₁⟩ := hex_pos
  refine ⟨f, hf, ?_, hfae⟩
  rcases lt_or_eq_of_le hs₁ with hlt | rfl
  · exact fun x₀ ↦ strong_max_principle_lt_one hlt hu hf hfae hf_nn hx₁ x₀
  · exact fun x₀ ↦ strong_max_principle_one hu hf hfae hf_nn hx₁ x₀

end MainTheorem

end PaperLib.RealFracSobolev
