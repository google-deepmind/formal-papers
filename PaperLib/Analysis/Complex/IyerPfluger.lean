module

public import PaperLib.Analysis.Complex.HadamardFactorization.Factorization
public import PaperLib.Analysis.SeipSamplingInterpolation.SquareLatticeSigma

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Iyer--Pfluger Uniqueness Theorem on the Gaussian Integer Lattice

This module proves the classical Iyer--Pfluger uniqueness theorem for entire functions bounded on
the Gaussian integer lattice `ℤ + i ℤ` (V. G. Iyer, *J. London Math. Soc.* s1-11, 1936;
A. Pfluger, *Proc. London Math. Soc.* s2-42, 1937): any entire function `h : ℂ → ℂ` of quadratic
exponential growth strictly below `π / 2` (`limsup_{r → ∞} log M_h(r) / r^2 < π / 2`, or
`‖h z‖ ≤ C * exp(σ * ‖z‖^2)` with `σ < π / 2`) that is bounded on `ℤ + i ℤ` must be constant.

## Main declarations

* `Complex.eq_squareLatticeSigma_mul_tsum_of_lt_pi_div_two`: Lagrange--Iyer--Pfluger cardinal
  interpolation series representing any entire function `g` with `‖g z‖ ≤ C * exp(σ * ‖z‖^2)`
  (`σ < π / 2`) and `sup_{p ∈ ℤ × ℤ} ‖g(p₁ + i p₂)‖ < ∞` off `ℤ + i ℤ`.
* `Complex.isConst_of_norm_le_mul_exp_sq_of_bounded_gaussianInt`: exponential-bound version of
  the Iyer--Pfluger uniqueness theorem.
* `Complex.isConst_of_limsup_log_maxModulus_div_sq_lt_pi_div_two`: maximum-modulus `limsup`
  version of the Iyer--Pfluger uniqueness theorem.
* `Complex.isConst_of_norm_le_mul_exp_sq_witness`: non-vacuity witness on constant functions.
* `Complex.exists_not_isConst_bounded_gaussianInt_limsup_eq_pi_div_two`,
  `Complex.exists_not_isConst_norm_le_mul_exp_sq_pi_div_two_ne_zero`: sharpness witnesses at the
  critical quadratic exponential growth rate `π / 2`.

## References

* Rima Alaifari, Francesca Bartolucci, Matthias Wellershoff, *Uncovering the limits of
  uniqueness in sampled Gabor phase retrieval: A dense set of counterexamples in
  $L^2(\mathbb{R})$*, arXiv:2307.03940 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology Asymptotics
open scoped Real BigOperators

namespace Complex

/-! ### 1. Gaussian Lattice Summability and Square-Lattice Sigma Estimates -/

private lemma summable_exp_neg_mul_sq_int {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ ↦ Real.exp (-c * (m : ℝ) ^ 2)) := by
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ (k / 2)) := by
    have hbase : Summable (fun m : ℕ ↦ (Real.exp (-c)) ^ m) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    have heven : Summable (fun m : ℕ ↦ (Real.exp (-c)) ^ (2 * m / 2)) :=
      hbase.congr fun m ↦ by congr 1; omega
    have hodd : Summable (fun m : ℕ ↦ (Real.exp (-c)) ^ ((2 * m + 1) / 2)) :=
      hbase.congr fun m ↦ by congr 1; omega
    exact heven.even_add_odd hodd
  refine (Equiv.intEquivNat.symm.summable_iff).mp (hgeom.of_nonneg_of_le
    (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_)
  rw [← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ?_
  have hsq : ((k / 2 : ℕ) : ℝ) ≤ ((Equiv.intEquivNat.symm k : ℤ) : ℝ) ^ 2 := by
    have hk : Equiv.intEquivNat (Equiv.intEquivNat.symm k) = k :=
      Equiv.apply_symm_apply _ k
    cases hz : Equiv.intEquivNat.symm k with
    | ofNat m =>
      rw [hz] at hk
      have hkm : k = 2 * m := hk.symm
      rw [hkm, show 2 * m / 2 = m by omega, Int.ofNat_eq_natCast, Int.cast_natCast]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
        nlinarith
    | negSucc m =>
      rw [hz] at hk
      have hkm : k = 2 * m + 1 := hk.symm
      rw [hkm, show (2 * m + 1) / 2 = m by omega]
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
  nlinarith

private lemma summable_exp_neg_mul_sq_lattice {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℤ × ℤ ↦ Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
  have hmul := (summable_exp_neg_mul_sq_int hc).mul_of_nonneg (summable_exp_neg_mul_sq_int hc)
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  refine hmul.congr fun p ↦ ?_
  rw [← Real.exp_add]; congr 1; ring

private lemma squareLatticePoint_one_eq (p : ℤ × ℤ) :
    squareLatticePoint 1 p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  simp [squareLatticePoint_apply]

private lemma norm_sq_squareLatticePoint_one (p : ℤ × ℤ) :
    ‖squareLatticePoint 1 p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, squareLatticePoint_one_eq, Complex.normSq_apply]
  simp [pow_two]

private lemma deriv_squareLatticeSigma_one_ne_zero (p : ℤ × ℤ) :
    deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) ≠ 0 := by
  set z₀ : ℂ := squareLatticePoint 1 p
  have han : AnalyticAt ℂ (squareLatticeSigma 1) z₀ :=
    (differentiable_squareLatticeSigma 1).analyticAt z₀
  have hord : analyticOrderAt (squareLatticeSigma 1) z₀ = (1 : ℕ) := by
    simpa [z₀] using analyticOrderAt_squareLatticeSigma_lattice zero_lt_one p
  obtain ⟨g, hgan, hg0, hfg⟩ := han.analyticOrderAt_eq_natCast.mp hord
  have hd : HasDerivAt (fun z : ℂ ↦ (z - z₀) ^ 1 • g z) (g z₀) z₀ := by
    simpa using ((hasDerivAt_id z₀).sub_const z₀).fun_mul hgan.differentiableAt.hasDerivAt
  rwa [(hd.congr_of_eventuallyEq hfg).deriv]

private lemma norm_deriv_squareLatticeSigma_one_lattice (p : ℤ × ℤ) :
    ‖deriv (squareLatticeSigma 1) (squareLatticePoint 1 p)‖ =
      ‖deriv (squareLatticeSigma 1) 0‖ *
        Real.exp ((Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
  set σ₁ : ℂ → ℂ := squareLatticeSigma 1
  set z₀ : ℂ := squareLatticePoint 1 p
  have hlim : ∀ w : ℂ, Tendsto (fun t : ℂ ↦
      ‖(σ₁ (w + t) - σ₁ w) / t‖ * Real.exp (-(Real.pi / 2) * ‖w + t‖ ^ 2)) (𝓝[≠] 0)
      (𝓝 (‖deriv σ₁ w‖ * Real.exp (-(Real.pi / 2) * ‖w‖ ^ 2))) := fun w ↦ by
    have hd : HasDerivAt (fun t : ℂ ↦ σ₁ (w + t)) (deriv σ₁ w) 0 := by
      simpa [Function.comp_def, add_zero] using
        ((differentiable_squareLatticeSigma 1 (w + 0)).hasDerivAt.comp 0
          ((hasDerivAt_id (0 : ℂ)).const_add w))
    have hc : ContinuousAt (fun t : ℂ ↦ Real.exp (-(Real.pi / 2) * ‖w + t‖ ^ 2)) 0 := by
      fun_prop
    exact ((hasDerivAt_iff_tendsto_slope.mp hd).congr fun t ↦ by simp [slope_def_field]).norm.mul
      (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
  have h0z : σ₁ 0 = 0 := (squareLatticeSigma_eq_zero_iff zero_lt_one 0).mpr ⟨(0, 0), by simp⟩
  have hpz : σ₁ z₀ = 0 := (squareLatticeSigma_eq_zero_iff zero_lt_one z₀).mpr ⟨p, rfl⟩
  have hnorm : ‖deriv σ₁ z₀‖ * Real.exp (-(Real.pi / 2) * ‖z₀‖ ^ 2) = ‖deriv σ₁ 0‖ := by
    refine tendsto_nhds_unique ((hlim z₀).congr fun t ↦ ?_) (by simpa using hlim 0)
    have hper := norm_squareLatticeSigma_mul_exp_add_lattice zero_lt_one t p
    simp only [one_pow, mul_one] at hper
    rw [hpz, h0z, sub_zero, sub_zero, norm_div, div_mul_eq_mul_div,
      div_mul_eq_mul_div, add_comm z₀ t]
    simpa [z₀, squareLatticePoint_one_eq, neg_mul] using congrArg (· / ‖t‖) hper
  have hexp_mul : Real.exp (-(Real.pi / 2) * ‖z₀‖ ^ 2) *
      Real.exp ((Real.pi / 2) * ‖z₀‖ ^ 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc ‖deriv σ₁ z₀‖
      = (‖deriv σ₁ z₀‖ * Real.exp (-(Real.pi / 2) * ‖z₀‖ ^ 2)) *
          Real.exp ((Real.pi / 2) * ‖z₀‖ ^ 2) := by
        rw [mul_assoc, hexp_mul, mul_one]
    _ = ‖deriv σ₁ 0‖ * Real.exp ((Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
        rw [hnorm, norm_sq_squareLatticePoint_one]

private lemma exists_squareLatticeSigma_one_bounds :
    ∃ c₀ M₀ : ℝ, 0 < c₀ ∧ 0 < M₀ ∧
      (∀ z : ℂ, ‖squareLatticeSigma 1 z‖ ≤ M₀ * Real.exp ((Real.pi / 2) * ‖z‖ ^ 2)) ∧
      (∀ z : ℂ, (∀ p : ℤ × ℤ, (1 / 4 : ℝ) ≤ ‖z - squareLatticePoint 1 p‖) →
        c₀ * Real.exp ((Real.pi / 2) * ‖z‖ ^ 2) ≤ ‖squareLatticeSigma 1 z‖) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hbounds⟩ := exists_two_sided_bounds_squareLatticeSigma zero_lt_one
  refine ⟨c₁ / 4, c₂, by positivity, hc₂, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · have h := (hbounds z).2
    simp only [one_pow, mul_one] at h
    set p := nearestSquareLattice 1 z
    have hre_im := norm_sub_nearestSquareLattice_re_im zero_lt_one z
    have hdist : ‖z - squareLatticePoint 1 p‖ ≤ 1 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hre_im.1, hre_im.2])
    exact h.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hdist hc₂.le).trans_eq (mul_one c₂)) (Real.exp_pos _).le)
  · have h := (hbounds z).1
    simp only [one_pow, mul_one] at h
    have hdist : (1 / 4 : ℝ) ≤ ‖z - squareLatticePoint 1 (nearestSquareLattice 1 z)‖ :=
      hz (nearestSquareLattice 1 z)
    refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans h
    linarith [mul_le_mul_of_nonneg_left hdist hc₁.le]

private lemma nearestSquareLattice_one_lattice (p : ℤ × ℤ) :
    nearestSquareLattice 1 (squareLatticePoint 1 p) = p := by
  have hfl : ∀ k : ℤ, ⌊(k : ℝ) + 1 / 2⌋ = k := fun k ↦
    Int.floor_eq_iff.mpr ⟨by linarith, by norm_num⟩
  simp only [nearestSquareLattice_def, squareLatticePoint_re, squareLatticePoint_im, one_mul,
    div_one]
  exact Prod.ext (hfl p.1) (hfl p.2)

/-! ### 2. Lagrange--Iyer--Pfluger Interpolation Identity off `ℤ + i ℤ` -/

private noncomputable def lagrangeInterpSeries (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, g (squareLatticePoint 1 p) /
    (deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) * (z - squareLatticePoint 1 p))

private lemma norm_lagrangeInterpTerm_le {g : ℂ → ℂ} {κ : ℝ} (hκ : 0 < κ)
    (hbdd : ∀ p : ℤ × ℤ, ‖g (squareLatticePoint 1 p)‖ ≤ κ)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) {p : ℤ × ℤ}
    (hz : δ ≤ ‖z - squareLatticePoint 1 p‖) :
    ‖g (squareLatticePoint 1 p) /
      (deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) * (z - squareLatticePoint 1 p))‖ ≤
      (κ / (‖deriv (squareLatticeSigma 1) 0‖ * δ)) *
        Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
  have hd0 : 0 < ‖deriv (squareLatticeSigma 1) 0‖ :=
    norm_pos_iff.mpr (by simpa using deriv_squareLatticeSigma_one_ne_zero (0, 0))
  rw [norm_div, norm_mul, norm_deriv_squareLatticeSigma_one_lattice]
  have hden_pos : 0 < ‖deriv (squareLatticeSigma 1) 0‖ *
      Real.exp ((Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) *
      ‖z - squareLatticePoint 1 p‖ := by
    have : 0 < ‖z - squareLatticePoint 1 p‖ := hδ.trans_le hz
    positivity
  have hden_ge : ‖deriv (squareLatticeSigma 1) 0‖ *
      Real.exp ((Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) * δ ≤
      ‖deriv (squareLatticeSigma 1) 0‖ *
      Real.exp ((Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) *
      ‖z - squareLatticePoint 1 p‖ :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  calc ‖g (squareLatticePoint 1 p)‖ /
        (‖deriv (squareLatticeSigma 1) 0‖ *
          Real.exp ((Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) *
          ‖z - squareLatticePoint 1 p‖)
      ≤ κ / (‖deriv (squareLatticeSigma 1) 0‖ *
          Real.exp ((Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) * δ) :=
        div_le_div₀ hκ.le (hbdd p) (by positivity) hden_ge
    _ = (κ / (‖deriv (squareLatticeSigma 1) 0‖ * δ)) *
          Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
        rw [neg_mul, Real.exp_neg]; field_simp [hd0.ne', hδ.ne']

private lemma summable_lagrangeInterpSeries {g : ℂ → ℂ} {κ : ℝ} (hκ : 0 < κ)
    (hbdd : ∀ p : ℤ × ℤ, ‖g (squareLatticePoint 1 p)‖ ≤ κ)
    {z : ℂ} (hz : ∀ p : ℤ × ℤ, z ≠ squareLatticePoint 1 p) :
    Summable (fun p : ℤ × ℤ ↦ g (squareLatticePoint 1 p) /
      (deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) * (z - squareLatticePoint 1 p))) := by
  set q := nearestSquareLattice 1 z
  have hq_pos : 0 < ‖z - squareLatticePoint 1 q‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hz q))
  set δ : ℝ := min (1 / 2) ‖z - squareLatticePoint 1 q‖
  have hδ : 0 < δ := lt_min (by norm_num) hq_pos
  have hzδ : ∀ p : ℤ × ℤ, δ ≤ ‖z - squareLatticePoint 1 p‖ := fun p ↦ by
    by_cases hp : p = q
    · subst hp; exact min_le_right _ _
    · exact (min_le_left _ _).trans (by
        simpa using le_norm_sub_of_ne_nearestSquareLattice zero_lt_one z hp)
  have hmaj : Summable (fun p : ℤ × ℤ ↦
      (κ / (‖deriv (squareLatticeSigma 1) 0‖ * δ)) *
        Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) :=
    (summable_exp_neg_mul_sq_lattice (by positivity)).mul_left _
  exact hmaj.of_norm_bounded fun p ↦ norm_lagrangeInterpTerm_le hκ hbdd hδ (hzδ p)

private lemma differentiableOn_lagrangeInterpSeries_compl {g : ℂ → ℂ} {κ : ℝ} (hκ : 0 < κ)
    (hbdd : ∀ p : ℤ × ℤ, ‖g (squareLatticePoint 1 p)‖ ≤ κ)
    {U : Set ℂ} (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ)
    (hUδ : ∀ p : ℤ × ℤ, ∀ z ∈ U, δ ≤ ‖z - squareLatticePoint 1 p‖) :
    DifferentiableOn ℂ (lagrangeInterpSeries g) U := by
  have hmaj : Summable (fun p : ℤ × ℤ ↦
      (κ / (‖deriv (squareLatticeSigma 1) 0‖ * δ)) *
        Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) :=
    (summable_exp_neg_mul_sq_lattice (by positivity)).mul_left _
  refine differentiableOn_tsum_of_summable_norm hmaj (fun p z hz ↦ ?_) hU
    (fun p z hz ↦ norm_lagrangeInterpTerm_le hκ hbdd hδ (hUδ p z hz))
  have hne : z - squareLatticePoint 1 p ≠ 0 := by
    intro h0
    have hle := hUδ p z hz
    rw [h0, norm_zero] at hle
    linarith
  have hnum : DifferentiableAt ℂ (fun _ : ℂ ↦ g (squareLatticePoint 1 p)) z :=
    differentiableAt_const _
  have hden : DifferentiableAt ℂ
      (fun w : ℂ ↦ deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) *
        (w - squareLatticePoint 1 p)) z :=
    (differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _))
  exact hnum.differentiableWithinAt.div hden.differentiableWithinAt
    (mul_ne_zero (deriv_squareLatticeSigma_one_ne_zero p) hne)

private lemma differentiable_lagrangeRemainder {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {κ : ℝ} (hκ : 0 < κ) (hbdd : ∀ p : ℤ × ℤ, ‖g (squareLatticePoint 1 p)‖ ≤ κ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ z : ℂ, (∀ p : ℤ × ℤ, z ≠ squareLatticePoint 1 p) →
        F z = g z / squareLatticeSigma 1 z - lagrangeInterpSeries g z := by
  classical
  set σ₁ : ℂ → ℂ := squareLatticeSigma 1
  have hσ₁ : Differentiable ℂ σ₁ := differentiable_squareLatticeSigma 1
  let localExt : ℤ × ℤ → ℂ → ℂ := fun p₀ z ↦
    (dslope g (squareLatticePoint 1 p₀) z * deriv σ₁ (squareLatticePoint 1 p₀) -
      g (squareLatticePoint 1 p₀) *
        dslope (dslope σ₁ (squareLatticePoint 1 p₀)) (squareLatticePoint 1 p₀) z) /
      (dslope σ₁ (squareLatticePoint 1 p₀) z * deriv σ₁ (squareLatticePoint 1 p₀)) -
      ∑' p : ℤ × ℤ, ite (p = p₀) 0 (g (squareLatticePoint 1 p) /
        (deriv σ₁ (squareLatticePoint 1 p) * (z - squareLatticePoint 1 p)))
  let F : ℂ → ℂ := fun z ↦
    if h : ∃ p₀ : ℤ × ℤ, z = squareLatticePoint 1 p₀ then
      localExt h.choose z
    else
      g z / σ₁ z - lagrangeInterpSeries g z
  refine ⟨F, fun z₀ ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hlat : ∃ p₀ : ℤ × ℤ, z₀ = squareLatticePoint 1 p₀
    · obtain ⟨p₀, rfl⟩ := hlat
      set w₀ : ℂ := squareLatticePoint 1 p₀
      have hds_g_diff : Differentiable ℂ (dslope g w₀) :=
        differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr hg.differentiableOn)
      have hds_diff : Differentiable ℂ (dslope σ₁ w₀) :=
        differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr hσ₁.differentiableOn)
      have hdds_diff : Differentiable ℂ (dslope (dslope σ₁ w₀) w₀) :=
        differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr hds_diff.differentiableOn)
      have hds_w₀ : dslope σ₁ w₀ w₀ ≠ 0 := by
        rw [dslope_same]
        exact deriv_squareLatticeSigma_one_ne_zero p₀
      have hev_ne : ∀ᶠ z in 𝓝 w₀, dslope σ₁ w₀ z ≠ 0 :=
        hds_diff.continuous.continuousAt.eventually_ne hds_w₀
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp hev_ne
      set r : ℝ := min r₁ (1 / 2)
      have hr_pos : 0 < r := lt_min hr₁_pos (by norm_num)
      have hdist_ne : ∀ {p : ℤ × ℤ} {z : ℂ}, p ≠ p₀ → z ∈ Metric.ball w₀ r →
          (1 / 2 : ℝ) ≤ ‖z - squareLatticePoint 1 p‖ := fun {p z} hp hz ↦ by
        have h1 : (1 : ℝ) ≤ ‖w₀ - squareLatticePoint 1 p‖ := by
          have hne_coord : p₀.1 ≠ p.1 ∨ p₀.2 ≠ p.2 := by
            by_contra! h
            exact hp (Prod.ext h.1.symm h.2.symm)
          rcases hne_coord with h1 | h2
          · have hre : (w₀ - squareLatticePoint 1 p).re = (p₀.1 : ℝ) - (p.1 : ℝ) := by
              simp [w₀]
            have habs : (1 : ℝ) ≤ |(p₀.1 : ℝ) - (p.1 : ℝ)| := by
              have : (1 : ℤ) ≤ |p₀.1 - p.1| := Int.one_le_abs (sub_ne_zero.mpr h1)
              exact_mod_cast this
            exact habs.trans (hre ▸ Complex.abs_re_le_norm _)
          · have him : (w₀ - squareLatticePoint 1 p).im = (p₀.2 : ℝ) - (p.2 : ℝ) := by
              simp [w₀]
            have habs : (1 : ℝ) ≤ |(p₀.2 : ℝ) - (p.2 : ℝ)| := by
              have : (1 : ℤ) ≤ |p₀.2 - p.2| := Int.one_le_abs (sub_ne_zero.mpr h2)
              exact_mod_cast this
            exact habs.trans (him ▸ Complex.abs_im_le_norm _)
        have hzw : ‖w₀ - z‖ < 1 / 2 := by
          rw [norm_sub_rev, ← dist_eq_norm]
          exact (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
        calc (1 / 2 : ℝ) ≤ ‖w₀ - squareLatticePoint 1 p‖ - ‖w₀ - z‖ := by linarith
          _ ≤ ‖(w₀ - squareLatticePoint 1 p) - (w₀ - z)‖ := norm_sub_norm_le _ _
          _ = ‖z - squareLatticePoint 1 p‖ := by congr 1; ring
      have htail_diff : DifferentiableOn ℂ
          (fun z : ℂ ↦ ∑' p : ℤ × ℤ, ite (p = p₀) 0 (g (squareLatticePoint 1 p) /
            (deriv σ₁ (squareLatticePoint 1 p) * (z - squareLatticePoint 1 p))))
          (Metric.ball w₀ r) := by
        have hmaj : Summable (fun p : ℤ × ℤ ↦
            (κ / (‖deriv σ₁ 0‖ * (1 / 2))) *
              Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) :=
          (summable_exp_neg_mul_sq_lattice (by positivity)).mul_left _
        refine differentiableOn_tsum_of_summable_norm hmaj (fun p z hz ↦ ?_) Metric.isOpen_ball
          (fun p z hz ↦ ?_)
        · by_cases hp : p = p₀
          · simp only [hp, ↓reduceIte]
            exact differentiableWithinAt_const _
          · simp only [hp, ↓reduceIte]
            have hne : z - squareLatticePoint 1 p ≠ 0 := by
              intro h0
              have hle := hdist_ne hp hz
              rw [h0, norm_zero] at hle
              linarith
            have hnum : DifferentiableAt ℂ (fun _ : ℂ ↦ g (squareLatticePoint 1 p)) z :=
              differentiableAt_const _
            have hden : DifferentiableAt ℂ
                (fun w : ℂ ↦ deriv σ₁ (squareLatticePoint 1 p) *
                  (w - squareLatticePoint 1 p)) z :=
              (differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _))
            exact hnum.differentiableWithinAt.div hden.differentiableWithinAt
              (mul_ne_zero (deriv_squareLatticeSigma_one_ne_zero p) hne)
        · by_cases hp : p = p₀
          · simp only [hp, ↓reduceIte, norm_zero]
            exact mul_nonneg (div_nonneg hκ.le (by positivity)) (Real.exp_pos _).le
          · simp only [hp, ↓reduceIte]
            exact norm_lagrangeInterpTerm_le hκ hbdd (by norm_num) (hdist_ne hp hz)
      have hquot_diff : DifferentiableOn ℂ
          (fun z : ℂ ↦ (dslope g w₀ z * deriv σ₁ w₀ -
            g w₀ * dslope (dslope σ₁ w₀) w₀ z) /
            (dslope σ₁ w₀ z * deriv σ₁ w₀))
          (Metric.ball w₀ r) := fun z hz ↦ by
        have hds_ne : dslope σ₁ w₀ z ≠ 0 :=
          hr₁ ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
        have hnum : DifferentiableAt ℂ
            (fun u : ℂ ↦ dslope g w₀ u * deriv σ₁ w₀ -
              g w₀ * dslope (dslope σ₁ w₀) w₀ u) z :=
          ((hds_g_diff z).mul (differentiableAt_const _)).sub
            ((differentiableAt_const _).mul (hdds_diff z))
        have hden : DifferentiableAt ℂ
            (fun u : ℂ ↦ dslope σ₁ w₀ u * deriv σ₁ w₀) z :=
          (hds_diff z).mul (differentiableAt_const _)
        exact hnum.differentiableWithinAt.div hden.differentiableWithinAt
          (mul_ne_zero hds_ne (deriv_squareLatticeSigma_one_ne_zero p₀))
      have hloc_diff : DifferentiableAt ℂ (localExt p₀) w₀ :=
        (hquot_diff.sub htail_diff).differentiableAt (Metric.ball_mem_nhds w₀ hr_pos)
      have hev_eq : F =ᶠ[𝓝 w₀] localExt p₀ := by
        filter_upwards [Metric.ball_mem_nhds w₀ hr_pos] with z hz
        by_cases hzw₀ : z = w₀
        · subst hzw₀
          have hex : ∃ p : ℤ × ℤ, w₀ = squareLatticePoint 1 p := ⟨p₀, rfl⟩
          have hch : hex.choose = p₀ :=
            squareLatticePoint_injective zero_lt_one hex.choose_spec.symm
          simp only [F, hex, ↓reduceDIte, hch]
        · have hnot : ¬ ∃ p : ℤ × ℤ, z = squareLatticePoint 1 p := by
            rintro ⟨p, rfl⟩
            by_cases hp : p = p₀
            · exact hzw₀ (by simp [w₀, hp])
            · have hle := hdist_ne hp hz
              simp at hle
              linarith
          simp only [F, hnot, ↓reduceDIte, localExt]
          have hσw₀ : σ₁ w₀ = 0 :=
            (squareLatticeSigma_eq_zero_iff zero_lt_one w₀).mpr ⟨p₀, rfl⟩
          have hds_g_eq : dslope g w₀ z = (g z - g w₀) / (z - w₀) := by
            rw [dslope_of_ne _ hzw₀, slope_def_field]
          have hds_eq : dslope σ₁ w₀ z = σ₁ z / (z - w₀) := by
            rw [dslope_of_ne _ hzw₀, slope_def_field, hσw₀, sub_zero]
          have hdds_eq : dslope (dslope σ₁ w₀) w₀ z =
              (σ₁ z / (z - w₀) - deriv σ₁ w₀) / (z - w₀) := by
            rw [dslope_of_ne _ hzw₀, slope_def_field, hds_eq, dslope_same]
          have hsplit : lagrangeInterpSeries g z =
              g w₀ / (deriv σ₁ w₀ * (z - w₀)) +
              ∑' p : ℤ × ℤ, ite (p = p₀) 0 (g (squareLatticePoint 1 p) /
                (deriv σ₁ (squareLatticePoint 1 p) * (z - squareLatticePoint 1 p))) := by
            simpa [lagrangeInterpSeries, σ₁, w₀] using
              (summable_lagrangeInterpSeries hκ hbdd
                (fun p h ↦ hnot ⟨p, h⟩)).tsum_eq_add_tsum_ite p₀
          have hσz : σ₁ z ≠ 0 := fun h0 ↦
            hnot ((squareLatticeSigma_eq_zero_iff zero_lt_one z).mp h0)
          have hsub_ne : z - w₀ ≠ 0 := sub_ne_zero.mpr hzw₀
          have hd_ne : deriv σ₁ w₀ ≠ 0 := by
            simpa [w₀] using deriv_squareLatticeSigma_one_ne_zero p₀
          rw [hds_g_eq, hdds_eq, hds_eq, hsplit]
          dsimp only [w₀] at hsub_ne hd_ne ⊢
          field_simp [hσz, hsub_ne, hd_ne]
          ring
      exact hloc_diff.congr_of_eventuallyEq hev_eq
    · set q := nearestSquareLattice 1 z₀
      have hq_ne : z₀ ≠ squareLatticePoint 1 q := fun h ↦ hlat ⟨q, h⟩
      set δ₀ : ℝ := ‖z₀ - squareLatticePoint 1 q‖
      have hδ₀ : 0 < δ₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hq_ne)
      set r : ℝ := min (1 / 4) (δ₀ / 2)
      have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ₀)
      have hdist_ball : ∀ p : ℤ × ℤ, ∀ z ∈ Metric.ball z₀ r,
          r ≤ ‖z - squareLatticePoint 1 p‖ := fun p z hz ↦ by
        have hzz₀ : ‖z₀ - z‖ < r := by
          rw [norm_sub_rev, ← dist_eq_norm]
          exact Metric.mem_ball.mp hz
        by_cases hp : p = q
        · subst hp
          have hr1 : r ≤ δ₀ / 2 := min_le_right _ _
          calc r ≤ δ₀ - r := by linarith
            _ ≤ ‖z₀ - squareLatticePoint 1 q‖ - ‖z₀ - z‖ := by linarith
            _ ≤ ‖(z₀ - squareLatticePoint 1 q) - (z₀ - z)‖ := norm_sub_norm_le _ _
            _ = ‖z - squareLatticePoint 1 q‖ := by congr 1; ring
        · have h1 : (1 / 2 : ℝ) ≤ ‖z₀ - squareLatticePoint 1 p‖ := by
            simpa using le_norm_sub_of_ne_nearestSquareLattice zero_lt_one z₀ hp
          have hr2 : r ≤ 1 / 4 := min_le_left _ _
          calc r ≤ 1 / 2 - r := by linarith
            _ ≤ ‖z₀ - squareLatticePoint 1 p‖ - ‖z₀ - z‖ := by linarith
            _ ≤ ‖(z₀ - squareLatticePoint 1 p) - (z₀ - z)‖ := norm_sub_norm_le _ _
            _ = ‖z - squareLatticePoint 1 p‖ := by congr 1; ring
      have hser_diff : DifferentiableOn ℂ (lagrangeInterpSeries g) (Metric.ball z₀ r) :=
        differentiableOn_lagrangeInterpSeries_compl hκ hbdd Metric.isOpen_ball hr_pos hdist_ball
      have hdiv_diff : DifferentiableOn ℂ (fun z : ℂ ↦ g z / σ₁ z) (Metric.ball z₀ r) :=
        fun z hz ↦ (hg z).differentiableWithinAt.div (hσ₁ z).differentiableWithinAt fun h0 ↦ by
          obtain ⟨p, hp⟩ := (squareLatticeSigma_eq_zero_iff zero_lt_one z).mp h0
          have hle := hdist_ball p z hz
          rw [hp, sub_self, norm_zero] at hle
          linarith
      have hev_eq : F =ᶠ[𝓝 z₀] fun z : ℂ ↦ g z / σ₁ z - lagrangeInterpSeries g z := by
        filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz
        have hnot : ¬ ∃ p : ℤ × ℤ, z = squareLatticePoint 1 p := by
          rintro ⟨p, hp⟩
          have hle := hdist_ball p z hz
          rw [hp, sub_self, norm_zero] at hle
          linarith
        simp only [F, hnot, ↓reduceDIte]
      have hsub_at : DifferentiableAt ℂ (fun z : ℂ ↦ g z / σ₁ z - lagrangeInterpSeries g z) z₀ :=
        (hdiv_diff.sub hser_diff).differentiableAt (Metric.ball_mem_nhds z₀ hr_pos)
      exact hsub_at.congr_of_eventuallyEq hev_eq
  · have hnot : ¬ ∃ p₀ : ℤ × ℤ, z = squareLatticePoint 1 p₀ := not_exists.mpr hz
    simp only [F, hnot, ↓reduceDIte]

private lemma half_le_norm_sub_lattice_of_boundary {N : ℕ} {z : ℂ}
    (hb : |z.re| = (N : ℝ) + 1 / 2 ∨ |z.im| = (N : ℝ) + 1 / 2) (p : ℤ × ℤ) :
    (1 / 2 : ℝ) ≤ ‖z - squareLatticePoint 1 p‖ := by
  have hhalf : ∀ k : ℤ, (1 / 2 : ℝ) ≤ |((N : ℝ) + 1 / 2) - (k : ℝ)| := fun k ↦ by
    have hdiff : ((N : ℝ) + 1 / 2) - (k : ℝ) = (((N : ℤ) - k : ℤ) : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [hdiff]
    rcases le_or_gt (0 : ℤ) ((N : ℤ) - k) with hge | hlt
    · have hk : (0 : ℝ) ≤ (((N : ℤ) - k : ℤ) : ℝ) := by exact_mod_cast hge
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hk : (((N : ℤ) - k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      rw [abs_of_neg (by linarith)]
      linarith
  rcases hb with hre | him
  · have hcase : z.re = (N : ℝ) + 1 / 2 ∨ z.re = -((N : ℝ) + 1 / 2) :=
      abs_eq (by positivity) |>.mp hre
    have h1 : (1 / 2 : ℝ) ≤ |z.re - (p.1 : ℝ)| := by
      rcases hcase with h1 | h2
      · rw [h1]; exact hhalf p.1
      · rw [h2, show -((N : ℝ) + 1 / 2) - (p.1 : ℝ) = -(((N : ℝ) + 1 / 2) - (-p.1 : ℤ)) by
          push_cast; ring, abs_neg]
        exact hhalf (-p.1)
    exact h1.trans (by
      simpa [squareLatticePoint_one_eq, sub_re] using
        Complex.abs_re_le_norm (z - squareLatticePoint 1 p))
  · have hcase : z.im = (N : ℝ) + 1 / 2 ∨ z.im = -((N : ℝ) + 1 / 2) :=
      abs_eq (by positivity) |>.mp him
    have h1 : (1 / 2 : ℝ) ≤ |z.im - (p.2 : ℝ)| := by
      rcases hcase with h1 | h2
      · rw [h1]; exact hhalf p.2
      · rw [h2, show -((N : ℝ) + 1 / 2) - (p.2 : ℝ) = -(((N : ℝ) + 1 / 2) - (-p.2 : ℤ)) by
          push_cast; ring, abs_neg]
        exact hhalf (-p.2)
    exact h1.trans (by
      simpa [squareLatticePoint_one_eq, sub_im] using
        Complex.abs_im_le_norm (z - squareLatticePoint 1 p))

/-- **Square-lattice Lagrange--Iyer--Pfluger cardinal interpolation identity.**
If `g : ℂ → ℂ` is entire, satisfies `‖g z‖ ≤ C * Real.exp (σ * ‖z‖ ^ 2)` for some
`σ < Real.pi / 2`, and is bounded by `κ > 0` on the Gaussian integers `ℤ + i ℤ`, then at every
`z ∉ ℤ + i ℤ`, `g z` equals `squareLatticeSigma 1 z` times its Lagrange interpolation series over
`ℤ × ℤ`. -/
theorem eq_squareLatticeSigma_mul_tsum_of_lt_pi_div_two
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {C σ : ℝ} (hσ : σ < Real.pi / 2)
    (hexp : ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (σ * ‖z‖ ^ 2))
    {κ : ℝ} (hκ : 0 < κ)
    (hbdd : ∀ m n : ℤ, ‖g ((m : ℂ) + (n : ℂ) * Complex.I)‖ ≤ κ)
    {z : ℂ} (hz : ∀ m n : ℤ, z ≠ (m : ℂ) + (n : ℂ) * Complex.I) :
    g z = squareLatticeSigma 1 z *
      ∑' p : ℤ × ℤ, g (squareLatticePoint 1 p) /
        (deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) *
          (z - squareLatticePoint 1 p)) := by
  have hbdd_p : ∀ p : ℤ × ℤ, ‖g (squareLatticePoint 1 p)‖ ≤ κ := fun p ↦ by
    simpa [squareLatticePoint_one_eq] using hbdd p.1 p.2
  obtain ⟨F, hF_diff, hF_eq⟩ := differentiable_lagrangeRemainder hg hκ hbdd_p
  obtain ⟨c₀, M₀, hc₀, _, _, hσ₁_low⟩ := exists_squareLatticeSigma_one_bounds
  set C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hd0 : 0 < ‖deriv (squareLatticeSigma 1) 0‖ :=
    norm_pos_iff.mpr (by simpa using deriv_squareLatticeSigma_one_ne_zero (0, 0))
  have hgauss_sum : Summable (fun p : ℤ × ℤ ↦
      Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) :=
    summable_exp_neg_mul_sq_lattice (by positivity)
  set S_gauss : ℝ := ∑' p : ℤ × ℤ,
    Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))
  have hS_gauss_nn : 0 ≤ S_gauss := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  set K_ser : ℝ := (κ / (‖deriv (squareLatticeSigma 1) 0‖ * (1 / 2))) * S_gauss
  have hK_ser_nn : 0 ≤ K_ser := mul_nonneg (div_nonneg hκ.le (by positivity)) hS_gauss_nn
  set B_F : ℝ := C' / c₀ + K_ser
  have hquot_bd : ∀ {N : ℕ} {w : ℂ},
      (|w.re| = (N : ℝ) + 1 / 2 ∨ |w.im| = (N : ℝ) + 1 / 2) →
      ‖g w / squareLatticeSigma 1 w‖ ≤
        (C' / c₀) * Real.exp (-((Real.pi / 2 - σ) * ((N : ℝ) + 1 / 2) ^ 2)) := fun {N w} hb ↦ by
    have hw_lat : ∀ p : ℤ × ℤ, (1 / 4 : ℝ) ≤ ‖w - squareLatticePoint 1 p‖ := fun p ↦
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (half_le_norm_sub_lattice_of_boundary hb p)
    have hlow := hσ₁_low w hw_lat
    have hlow_pos : 0 < c₀ * Real.exp ((Real.pi / 2) * ‖w‖ ^ 2) := by positivity
    have hgw : ‖g w‖ ≤ C' * Real.exp (σ * ‖w‖ ^ 2) :=
      (hexp w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hw_sq : ((N : ℝ) + 1 / 2) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rcases hb with hre | him
      · have h1 : ((N : ℝ) + 1 / 2) ^ 2 = w.re ^ 2 := by
          rw [← hre, sq_abs]
        nlinarith [sq_nonneg w.im]
      · have h1 : ((N : ℝ) + 1 / 2) ^ 2 = w.im ^ 2 := by
          rw [← him, sq_abs]
        nlinarith [sq_nonneg w.re]
    rw [norm_div]
    calc ‖g w‖ / ‖squareLatticeSigma 1 w‖
        ≤ (C' * Real.exp (σ * ‖w‖ ^ 2)) / (c₀ * Real.exp ((Real.pi / 2) * ‖w‖ ^ 2)) :=
          div_le_div₀ (by positivity) hgw hlow_pos hlow
      _ = (C' / c₀) * Real.exp (-((Real.pi / 2 - σ) * ‖w‖ ^ 2)) := by
          rw [← div_mul_div_comm, ← Real.exp_sub]
          congr 2; ring
      _ ≤ (C' / c₀) * Real.exp (-((Real.pi / 2 - σ) * ((N : ℝ) + 1 / 2) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg hC' hc₀.le)
          nlinarith [sub_pos.mpr hσ]
  have hser_bd : ∀ {N : ℕ} {w : ℂ},
      (|w.re| = (N : ℝ) + 1 / 2 ∨ |w.im| = (N : ℝ) + 1 / 2) →
      ‖lagrangeInterpSeries g w‖ ≤ K_ser := fun {N w} hb ↦ by
    have hmaj : Summable (fun p : ℤ × ℤ ↦
        (κ / (‖deriv (squareLatticeSigma 1) 0‖ * (1 / 2))) *
          Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) :=
      hgauss_sum.mul_left _
    have hterm_sum : Summable (fun p : ℤ × ℤ ↦
        ‖g (squareLatticePoint 1 p) /
          (deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) *
            (w - squareLatticePoint 1 p))‖) :=
      hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun p ↦ norm_lagrangeInterpTerm_le hκ hbdd_p (by norm_num)
          (half_le_norm_sub_lattice_of_boundary hb p))
    calc ‖lagrangeInterpSeries g w‖
        ≤ ∑' p : ℤ × ℤ, ‖g (squareLatticePoint 1 p) /
            (deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) *
              (w - squareLatticePoint 1 p))‖ :=
          norm_tsum_le_tsum_norm hterm_sum
      _ ≤ ∑' p : ℤ × ℤ, (κ / (‖deriv (squareLatticeSigma 1) 0‖ * (1 / 2))) *
            Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) :=
          hterm_sum.tsum_le_tsum
            (fun p ↦ norm_lagrangeInterpTerm_le hκ hbdd_p (by norm_num)
              (half_le_norm_sub_lattice_of_boundary hb p)) hmaj
      _ = K_ser := tsum_mul_left
  have hF_bounded : Bornology.IsBounded (Set.range F) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨B_F, ?_⟩
    rintro _ ⟨w, rfl⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max |w.re| |w.im|)
    set R : ℝ := (N : ℝ) + 1 / 2
    have hR_pos : 0 < R := by positivity
    let U : Set ℂ := {u : ℂ | |u.re| < R ∧ |u.im| < R}
    have hU_eq : U =
        Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Set.Ioo (-R) R ×ˢ Set.Ioo (-R) R) := by
      ext u; simp [U, R, abs_lt]
    have hU_open : IsOpen U :=
      hU_eq ▸ Complex.equivRealProdCLM.toHomeomorph.isOpen_preimage.mpr
        (isOpen_Ioo.prod isOpen_Ioo)
    have hU_bdd : Bornology.IsBounded U := by
      refine isBounded_iff_forall_norm_le.mpr ⟨2 * R, fun u hu ↦ ?_⟩
      exact (Complex.norm_le_abs_re_add_abs_im u).trans (by linarith [hu.1, hu.2])
    have hw_U : w ∈ U := ⟨(le_max_left _ _).trans_lt (hN.trans (by dsimp [R]; linarith)),
      (le_max_right _ _).trans_lt (hN.trans (by dsimp [R]; linarith))⟩
    have hfr_sub : frontier U ⊆ {u : ℂ | |u.re| = R ∨ |u.im| = R} := by
      rw [hU_open.frontier_eq]
      rintro u ⟨hu_cl, hu_not⟩
      have hcl_closed : IsClosed {u : ℂ | |u.re| ≤ R ∧ |u.im| ≤ R} :=
        (isClosed_le Complex.continuous_re.abs continuous_const).inter
          (isClosed_le Complex.continuous_im.abs continuous_const)
      have hcl_sub : closure U ⊆ {u : ℂ | |u.re| ≤ R ∧ |u.im| ≤ R} :=
        hcl_closed.closure_subset_iff.mpr fun v hv ↦ ⟨hv.1.le, hv.2.le⟩
      have hle := hcl_sub hu_cl
      simp only [U, Set.mem_ofPred_eq, not_and_or, not_lt] at hu_not
      rcases hu_not with h1 | h2
      · exact Or.inl (le_antisymm hle.1 h1)
      · exact Or.inr (le_antisymm hle.2 h2)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd
      ⟨hF_diff.differentiableOn, hF_diff.continuous.continuousOn⟩ (fun u hu ↦ ?_)
      (subset_closure hw_U)
    have hb := hfr_sub hu
    have hu_lat : ∀ p : ℤ × ℤ, u ≠ squareLatticePoint 1 p := fun p h0 ↦ by
      have hle := half_le_norm_sub_lattice_of_boundary hb p
      rw [h0, sub_self, norm_zero] at hle
      linarith
    rw [hF_eq u hu_lat]
    have hexp_le1 : Real.exp (-((Real.pi / 2 - σ) * ((N : ℝ) + 1 / 2) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := sub_pos.mpr hσ; nlinarith [sq_nonneg ((N : ℝ) + 1 / 2)])
    have h0 := norm_sub_le (g u / squareLatticeSigma 1 u) (lagrangeInterpSeries g u)
    have h1 := mul_le_mul_of_nonneg_left hexp_le1 (div_nonneg hC' hc₀.le)
    have h2 := add_le_add (hquot_bd hb) (hser_bd hb)
    dsimp [B_F]
    linarith
  have hF_const : Function.IsConst F := fun u v ↦ hF_diff.apply_eq_apply_of_bounded hF_bounded u v
  let xSeq : ℕ → ℂ := fun N ↦ (((N : ℝ) + 1 / 2 : ℝ) : ℂ)
  have hx_bd : ∀ N : ℕ, |(xSeq N).re| = (N : ℝ) + 1 / 2 ∨ |(xSeq N).im| = (N : ℝ) + 1 / 2 :=
    fun N ↦ Or.inl (by dsimp only [xSeq]; rw [Complex.ofReal_re, abs_of_pos (by positivity)])
  have hx_lat : ∀ (N : ℕ) (p : ℤ × ℤ), xSeq N ≠ squareLatticePoint 1 p := fun N p h0 ↦ by
    have hle := half_le_norm_sub_lattice_of_boundary (hx_bd N) p
    rw [h0, sub_self, norm_zero] at hle
    linarith
  have ht_quot : Tendsto (fun N : ℕ ↦ g (xSeq N) / squareLatticeSigma 1 (xSeq N)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ hquot_bd (hx_bd N)) ?_)
    have h1 : Tendsto (fun N : ℕ ↦ -((Real.pi / 2 - σ) * ((N : ℝ) + 1 / 2) ^ 2))
        atTop atBot := by
      have hpos : 0 < Real.pi / 2 - σ := sub_pos.mpr hσ
      have hsq : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1 / 2) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop hpos)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (C' / c₀)
  have ht_ser : Tendsto (fun N : ℕ ↦ lagrangeInterpSeries g (xSeq N)) atTop (𝓝 0) := by
    have hmaj : Summable (fun p : ℤ × ℤ ↦
        (κ / (‖deriv (squareLatticeSigma 1) 0‖ * (1 / 2))) *
          Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) :=
      hgauss_sum.mul_left _
    have hlim0 : Tendsto
        (fun N : ℕ ↦ ∑' p : ℤ × ℤ, g (squareLatticePoint 1 p) /
          (deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) *
            (xSeq N - squareLatticePoint 1 p)))
        atTop (𝓝 (∑' _ : ℤ × ℤ, (0 : ℂ))) :=
      tendsto_tsum_of_dominated_convergence (g := fun _ : ℤ × ℤ ↦ (0 : ℂ)) hmaj
        (fun p ↦ by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hlin : Tendsto (fun N : ℕ ↦ ‖xSeq N - squareLatticePoint 1 p‖) atTop atTop := by
            refine tendsto_atTop_mono (fun N ↦ ?_)
              (tendsto_natCast_atTop_atTop.atTop_add
                (tendsto_const_nhds (x := (1 / 2 : ℝ) - |(p.1 : ℝ)|)))
            have hre :
                |(xSeq N - squareLatticePoint 1 p).re| ≤ ‖xSeq N - squareLatticePoint 1 p‖ :=
              Complex.abs_re_le_norm _
            have hre_eq : (xSeq N - squareLatticePoint 1 p).re = (N : ℝ) + 1 / 2 - (p.1 : ℝ) := by
              simp [xSeq]
            rw [hre_eq] at hre
            have habs : (N : ℝ) + 1 / 2 - |(p.1 : ℝ)| ≤ |(N : ℝ) + 1 / 2 - (p.1 : ℝ)| := by
              have h1 : |(N : ℝ) + 1 / 2| - |(p.1 : ℝ)| ≤ |(N : ℝ) + 1 / 2 - (p.1 : ℝ)| :=
                abs_sub_abs_le_abs_sub ((N : ℝ) + 1 / 2) (p.1 : ℝ)
              have h2 : (N : ℝ) + 1 / 2 ≤ |(N : ℝ) + 1 / 2| := le_abs_self _
              linarith
            linarith
          have hden : Tendsto (fun N : ℕ ↦
              ‖deriv (squareLatticeSigma 1) (squareLatticePoint 1 p)‖ *
                ‖xSeq N - squareLatticePoint 1 p‖) atTop atTop :=
            hlin.const_mul_atTop (norm_pos_iff.mpr (deriv_squareLatticeSigma_one_ne_zero p))
          have hnorm_eq : (fun N : ℕ ↦ ‖g (squareLatticePoint 1 p) /
              (deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) *
                (xSeq N - squareLatticePoint 1 p))‖) =
              fun N : ℕ ↦ ‖g (squareLatticePoint 1 p)‖ /
                (‖deriv (squareLatticeSigma 1) (squareLatticePoint 1 p)‖ *
                  ‖xSeq N - squareLatticePoint 1 p‖) := by
            ext N; rw [norm_div, norm_mul]
          rw [hnorm_eq]
          exact tendsto_const_nhds.div_atTop hden)
        (Eventually.of_forall fun N p ↦ norm_lagrangeInterpTerm_le hκ hbdd_p (by norm_num)
          (half_le_norm_sub_lattice_of_boundary (hx_bd N) p))
    simpa [lagrangeInterpSeries] using hlim0
  have ht_F : Tendsto (fun N : ℕ ↦ F (xSeq N)) atTop (𝓝 0) := by
    have hcongr : (fun N : ℕ ↦ F (xSeq N)) =
        fun N : ℕ ↦ g (xSeq N) / squareLatticeSigma 1 (xSeq N) - lagrangeInterpSeries g (xSeq N) :=
      funext fun N ↦ hF_eq (xSeq N) (hx_lat N)
    rw [hcongr]
    simpa using ht_quot.sub ht_ser
  have hF_zero : F z = 0 := by
    have hconst_seq : (fun N : ℕ ↦ F (xSeq N)) = fun _ : ℕ ↦ F z :=
      funext fun N ↦ hF_const (xSeq N) z
    rw [hconst_seq] at ht_F
    exact tendsto_nhds_unique tendsto_const_nhds ht_F
  have hz_p : ∀ p : ℤ × ℤ, z ≠ squareLatticePoint 1 p := fun p h0 ↦
    hz p.1 p.2 (by simpa [squareLatticePoint_one_eq] using h0)
  have hσ₁_z : squareLatticeSigma 1 z ≠ 0 := fun h0 ↦ by
    obtain ⟨p, hp⟩ := (squareLatticeSigma_eq_zero_iff zero_lt_one z).mp h0
    exact hz_p p hp
  have hsub0 := hF_eq z hz_p
  rw [hF_zero] at hsub0
  have heq_div : g z / squareLatticeSigma 1 z = lagrangeInterpSeries g z :=
    sub_eq_zero.mp hsub0.symm
  exact ((div_eq_iff hσ₁_z).mp heq_div).trans (mul_comm _ _)

/-! ### 3. Iyer--Pfluger Uniqueness Theorems -/

/-- **Iyer--Pfluger uniqueness theorem (quadratic exponential bound form).**
Any entire function `h : ℂ → ℂ` satisfying `‖h z‖ ≤ C * Real.exp (σ * ‖z‖ ^ 2)` for some
`σ < Real.pi / 2` that is bounded on the Gaussian integer lattice `ℤ + i ℤ` is constant. -/
theorem isConst_of_norm_le_mul_exp_sq_of_bounded_gaussianInt
    {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {C σ : ℝ} (hσ : σ < Real.pi / 2)
    (hexp : ∀ z : ℂ, ‖h z‖ ≤ C * Real.exp (σ * ‖z‖ ^ 2))
    {κ : ℝ} (hκ : 0 < κ)
    (hbdd : ∀ m n : ℤ, ‖h ((m : ℂ) + (n : ℂ) * Complex.I)‖ ≤ κ) :
    Function.IsConst h := by
  obtain ⟨_, M₀, _, hM₀, hσ₁_up, _⟩ := exists_squareLatticeSigma_one_bounds
  have hd0 : 0 < ‖deriv (squareLatticeSigma 1) 0‖ :=
    norm_pos_iff.mpr (by simpa using deriv_squareLatticeSigma_one_ne_zero (0, 0))
  have hgauss_sum : Summable (fun p : ℤ × ℤ ↦
      Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) :=
    summable_exp_neg_mul_sq_lattice (by positivity)
  set S_gauss : ℝ := ∑' p : ℤ × ℤ,
    Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))
  have hS_gauss_nn : 0 ≤ S_gauss := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  set K_quarter : ℝ := (κ / (‖deriv (squareLatticeSigma 1) 0‖ * (1 / 4))) * S_gauss
  have hK_quarter_nn : 0 ≤ K_quarter :=
    mul_nonneg (div_nonneg hκ.le (by positivity)) hS_gauss_nn
  set B : ℝ := M₀ * Real.exp ((Real.pi / 2) * 9) * K_quarter
  have hB_nn : 0 ≤ B := by positivity
  set σ' : ℝ := (max 0 σ + Real.pi / 2) / 2
  have hσ'_pos : 0 < σ' := by
    have : 0 < (max 0 σ + Real.pi / 2) / 2 := by linarith [le_max_left (0 : ℝ) σ, Real.pi_pos]
    exact this
  have hσσ' : σ < σ' := by
    have : σ ≤ max 0 σ := le_max_right 0 σ
    have : max 0 σ < Real.pi / 2 := max_lt (by positivity) hσ
    dsimp [σ']; linarith
  have hσ'_lt : σ' < Real.pi / 2 := by
    have : max 0 σ < Real.pi / 2 := max_lt (by positivity) hσ
    dsimp [σ']; linarith
  set C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hshift_bound : ∀ (m₀ n₀ : ℤ) {u : ℂ},
      0 ≤ u.re → u.re ≤ 1 → 0 ≤ u.im → u.im ≤ 1 →
      ‖h (u + ((m₀ : ℂ) + (n₀ : ℂ) * Complex.I))‖ ≤ B := by
    intro m₀ n₀ u hre0 hre1 him0 him1
    let shift : ℂ := (m₀ : ℂ) + (n₀ : ℂ) * Complex.I
    let g : ℂ → ℂ := fun w ↦ h (w + shift)
    have hg_diff : Differentiable ℂ g := fun w ↦
      (hh (w + shift)).comp w (differentiableAt_id.add (differentiableAt_const shift))
    have hg_bdd : ∀ m n : ℤ, ‖g ((m : ℂ) + (n : ℂ) * Complex.I)‖ ≤ κ := fun m n ↦ by
      dsimp only [g, shift]
      have heq : ((m : ℂ) + (n : ℂ) * Complex.I) + ((m₀ : ℂ) + (n₀ : ℂ) * Complex.I) =
          (((m + m₀ : ℤ) : ℂ) + ((n + n₀ : ℤ) : ℂ) * Complex.I) := by push_cast; ring
      rw [heq]
      exact hbdd (m + m₀) (n + n₀)
    have hg_bdd_p : ∀ p : ℤ × ℤ, ‖g (squareLatticePoint 1 p)‖ ≤ κ := fun p ↦ by
      simpa [squareLatticePoint_one_eq] using hg_bdd p.1 p.2
    have hg_exp : ∃ Cg : ℝ, ∀ w : ℂ, ‖g w‖ ≤ Cg * Real.exp (σ' * ‖w‖ ^ 2) := by
      rcases le_or_gt σ 0 with hσ_le | hσ_pos
      · refine ⟨C₀, fun w ↦ ?_⟩
        have h1 : σ * ‖w + shift‖ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hσ_le (sq_nonneg _)
        have h2 : 0 ≤ σ' * ‖w‖ ^ 2 := mul_nonneg hσ'_pos.le (sq_nonneg _)
        calc ‖g w‖ ≤ C₀ * Real.exp (σ * ‖w + shift‖ ^ 2) :=
              (hexp (w + shift)).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
          _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr h1) hC₀
          _ ≤ C₀ * Real.exp (σ' * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.one_le_exp h2) hC₀
      · set ε : ℝ := (σ' - σ) / σ
        have hε : 0 < ε := div_pos (sub_pos.mpr hσσ') hσ_pos
        have h1ε : σ * (1 + ε) = σ' := by
          dsimp [ε]; field_simp [hσ_pos.ne']; ring
        refine ⟨C₀ * Real.exp (σ * (1 + ε⁻¹) * ‖shift‖ ^ 2), fun w ↦ ?_⟩
        have hyoung : (‖w‖ + ‖shift‖) ^ 2 ≤
            (1 + ε) * ‖w‖ ^ 2 + (1 + ε⁻¹) * ‖shift‖ ^ 2 := by
          have hsq : 0 ≤ (ε * ‖w‖ - ‖shift‖) ^ 2 := sq_nonneg _
          have hcross : 2 * (‖w‖ * ‖shift‖) ≤ ε * ‖w‖ ^ 2 + ε⁻¹ * ‖shift‖ ^ 2 := by
            rw [← sub_nonneg]
            have hmul : ε * (ε * ‖w‖ ^ 2 + ε⁻¹ * ‖shift‖ ^ 2 - 2 * (‖w‖ * ‖shift‖)) =
                (ε * ‖w‖ - ‖shift‖) ^ 2 := by
              field_simp [hε.ne']; ring
            exact nonneg_of_mul_nonneg_right (hmul ▸ hsq) hε
          nlinarith
        have htri : ‖w + shift‖ ^ 2 ≤ (1 + ε) * ‖w‖ ^ 2 + (1 + ε⁻¹) * ‖shift‖ ^ 2 :=
          (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (by positivity)]; exact norm_add_le w shift)).trans hyoung
        have hmul_exp : σ * ‖w + shift‖ ^ 2 ≤
            σ * (1 + ε⁻¹) * ‖shift‖ ^ 2 + σ' * ‖w‖ ^ 2 := by
          calc σ * ‖w + shift‖ ^ 2
              ≤ σ * ((1 + ε) * ‖w‖ ^ 2 + (1 + ε⁻¹) * ‖shift‖ ^ 2) :=
                mul_le_mul_of_nonneg_left htri hσ_pos.le
            _ = σ * (1 + ε⁻¹) * ‖shift‖ ^ 2 + (σ * (1 + ε)) * ‖w‖ ^ 2 := by ring
            _ = σ * (1 + ε⁻¹) * ‖shift‖ ^ 2 + σ' * ‖w‖ ^ 2 := by rw [h1ε]
        calc ‖g w‖ ≤ C₀ * Real.exp (σ * ‖w + shift‖ ^ 2) :=
              (hexp (w + shift)).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
          _ ≤ C₀ * Real.exp (σ * (1 + ε⁻¹) * ‖shift‖ ^ 2 + σ' * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_exp) hC₀
          _ = (C₀ * Real.exp (σ * (1 + ε⁻¹) * ‖shift‖ ^ 2)) * Real.exp (σ' * ‖w‖ ^ 2) := by
              rw [Real.exp_add]; ring
    obtain ⟨Cg, hCg⟩ := hg_exp
    have h_off_quarter : ∀ w : ℂ, ‖w‖ ≤ 3 →
        (∀ p : ℤ × ℤ, (1 / 4 : ℝ) ≤ ‖w - squareLatticePoint 1 p‖) →
        ‖g w‖ ≤ B := fun w hw3 hw_lat ↦ by
      have hw_ne : ∀ m n : ℤ, w ≠ (m : ℂ) + (n : ℂ) * Complex.I := fun m n h0 ↦ by
        have hle := hw_lat (m, n)
        rw [squareLatticePoint_one_eq, h0, sub_self, norm_zero] at hle
        linarith
      rw [eq_squareLatticeSigma_mul_tsum_of_lt_pi_div_two hg_diff hσ'_lt hCg hκ hg_bdd hw_ne]
      have hw_sq : ‖w‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg w]
      have hσ_bd : ‖squareLatticeSigma 1 w‖ ≤ M₀ * Real.exp ((Real.pi / 2) * 9) := by
        calc ‖squareLatticeSigma 1 w‖ ≤ M₀ * Real.exp ((Real.pi / 2) * ‖w‖ ^ 2) := hσ₁_up w
          _ ≤ M₀ * Real.exp ((Real.pi / 2) * 9) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) hM₀.le
      have hmaj : Summable (fun p : ℤ × ℤ ↦
          (κ / (‖deriv (squareLatticeSigma 1) 0‖ * (1 / 4))) *
            Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) :=
        hgauss_sum.mul_left _
      have hterm_sum : Summable (fun p : ℤ × ℤ ↦
          ‖g (squareLatticePoint 1 p) /
            (deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) *
              (w - squareLatticePoint 1 p))‖) :=
        hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun p ↦ norm_lagrangeInterpTerm_le hκ hg_bdd_p (by norm_num) (hw_lat p))
      have hser_bd : ‖∑' p : ℤ × ℤ, g (squareLatticePoint 1 p) /
          (deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) *
            (w - squareLatticePoint 1 p))‖ ≤ K_quarter := by
        calc ‖∑' p : ℤ × ℤ, g (squareLatticePoint 1 p) /
              (deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) *
                (w - squareLatticePoint 1 p))‖
            ≤ ∑' p : ℤ × ℤ, ‖g (squareLatticePoint 1 p) /
                (deriv (squareLatticeSigma 1) (squareLatticePoint 1 p) *
                  (w - squareLatticePoint 1 p))‖ :=
              norm_tsum_le_tsum_norm hterm_sum
          _ ≤ ∑' p : ℤ × ℤ, (κ / (‖deriv (squareLatticeSigma 1) 0‖ * (1 / 4))) *
                Real.exp (-(Real.pi / 2) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) :=
              hterm_sum.tsum_le_tsum
                (fun p ↦ norm_lagrangeInterpTerm_le hκ hg_bdd_p (by norm_num) (hw_lat p)) hmaj
          _ = K_quarter := tsum_mul_left
      rw [norm_mul]
      exact mul_le_mul hσ_bd hser_bd (norm_nonneg _) (by positivity)
    by_cases hmid : ∀ p : ℤ × ℤ, (1 / 4 : ℝ) ≤ ‖u - squareLatticePoint 1 p‖
    · have hu3 : ‖u‖ ≤ 3 :=
        (Complex.norm_le_abs_re_add_abs_im u).trans
          (by rw [abs_of_nonneg hre0, abs_of_nonneg him0]; linarith)
      exact h_off_quarter u hu3 hmid
    · push Not at hmid
      obtain ⟨q, hq_lt⟩ := hmid
      set c : ℂ := squareLatticePoint 1 q
      have hq_box : q.1 ∈ ({0, 1} : Set ℤ) ∧ q.2 ∈ ({0, 1} : Set ℤ) := by
        have hre_q : |(u - c).re| < 1 / 4 :=
          (Complex.abs_re_le_norm (u - c)).trans_lt hq_lt
        have him_q : |(u - c).im| < 1 / 4 :=
          (Complex.abs_im_le_norm (u - c)).trans_lt hq_lt
        simp only [c, squareLatticePoint_one_eq, sub_re, add_re, intCast_re, mul_re, I_re,
          mul_zero, intCast_im, I_im, mul_one, add_zero, sub_im, add_im, mul_im,
          abs_lt] at hre_q him_q
        have hq1_lo : 0 ≤ q.1 := by
          have : (-1 : ℝ) < (q.1 : ℝ) := by linarith
          have : (-1 : ℤ) < q.1 := by exact_mod_cast this
          omega
        have hq1_hi : q.1 ≤ 1 := by
          have : (q.1 : ℝ) < 2 := by linarith
          have : q.1 < 2 := by exact_mod_cast this
          omega
        have hq2_lo : 0 ≤ q.2 := by
          have : (-1 : ℝ) < (q.2 : ℝ) := by linarith
          have : (-1 : ℤ) < q.2 := by exact_mod_cast this
          omega
        have hq2_hi : q.2 ≤ 1 := by
          have : (q.2 : ℝ) < 2 := by linarith
          have : q.2 < 2 := by exact_mod_cast this
          omega
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨by omega, by omega⟩
      have hc_norm : ‖c‖ ≤ 2 := by
        have hre_c : |c.re| ≤ 1 := by
          simp only [c, squareLatticePoint_one_eq, add_re, intCast_re, mul_re, I_re, mul_zero,
            intCast_im, I_im, mul_one]
          rcases hq_box.1 with h0 | h1
          · rw [h0]; simp
          · rw [Set.mem_singleton_iff] at h1; rw [h1]; simp
        have him_c : |c.im| ≤ 1 := by
          simp only [c, squareLatticePoint_one_eq, add_im, intCast_im, mul_im, intCast_re, I_im,
            mul_one, I_re, mul_zero, add_zero]
          rcases hq_box.2 with h0 | h1
          · rw [h0]; simp
          · rw [Set.mem_singleton_iff] at h1; rw [h1]; simp
        exact (Complex.norm_le_abs_re_add_abs_im c).trans (by linarith)
      have hfr : ∀ ζ ∈ frontier (Metric.ball c (1 / 4)), ‖g ζ‖ ≤ B := fun ζ hζ ↦ by
        rw [frontier_ball c (by norm_num : (1 / 4 : ℝ) ≠ 0), Metric.mem_sphere, dist_eq_norm] at hζ
        have hζ3 : ‖ζ‖ ≤ 3 := by
          calc ‖ζ‖ = ‖(ζ - c) + c‖ := by congr 1; ring
            _ ≤ ‖ζ - c‖ + ‖c‖ := norm_add_le _ _
            _ ≤ 1 / 4 + 2 := by linarith
            _ ≤ 3 := by norm_num
        refine h_off_quarter ζ hζ3 fun p ↦ ?_
        by_cases hp : p = q
        · subst hp; linarith
        · have hp_ne : p ≠ nearestSquareLattice 1 c := by
            rwa [nearestSquareLattice_one_lattice q]
          have h1 : (1 / 2 : ℝ) ≤ ‖c - squareLatticePoint 1 p‖ := by
            simpa using le_norm_sub_of_ne_nearestSquareLattice zero_lt_one c hp_ne
          calc (1 / 4 : ℝ) ≤ 1 / 2 - 1 / 4 := by norm_num
            _ ≤ ‖c - squareLatticePoint 1 p‖ - ‖c - ζ‖ := by
                rw [norm_sub_rev c ζ]; linarith
            _ ≤ ‖(c - squareLatticePoint 1 p) - (c - ζ)‖ := norm_sub_norm_le _ _
            _ = ‖ζ - squareLatticePoint 1 p‖ := by congr 1; ring
      exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        ⟨hg_diff.differentiableOn, hg_diff.continuous.continuousOn⟩ hfr
        (subset_closure (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hq_lt)))
  have hh_bounded : Bornology.IsBounded (Set.range h) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    set m₀ : ℤ := ⌊z.re⌋
    set n₀ : ℤ := ⌊z.im⌋
    set u : ℂ := z - ((m₀ : ℂ) + (n₀ : ℂ) * Complex.I)
    have hzu : z = u + ((m₀ : ℂ) + (n₀ : ℂ) * Complex.I) := by simp [u]
    rw [hzu]
    refine hshift_bound m₀ n₀ ?_ ?_ ?_ ?_
    · simp only [u, m₀, n₀, sub_re, add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im,
        mul_one]
      linarith [Int.floor_le z.re]
    · simp only [u, m₀, n₀, sub_re, add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im,
        mul_one]
      linarith [Int.lt_floor_add_one z.re]
    · simp only [u, m₀, n₀, sub_im, add_im, intCast_im, mul_im, intCast_re, I_im, mul_one, I_re,
        mul_zero, add_zero]
      linarith [Int.floor_le z.im]
    · simp only [u, m₀, n₀, sub_im, add_im, intCast_im, mul_im, intCast_re, I_im, mul_one, I_re,
        mul_zero, add_zero]
      linarith [Int.lt_floor_add_one z.im]
  exact fun z w ↦ hh.apply_eq_apply_of_bounded hh_bounded z w

/-- **Iyer--Pfluger uniqueness theorem (maximum-modulus `limsup` form).**
Any entire function `h : ℂ → ℂ` with upper-bounded quadratic log-maximum-modulus ratio satisfying
`Filter.limsup (fun r : ℝ ↦ Real.log (Complex.maxModulus h r) / r ^ 2) Filter.atTop < Real.pi / 2`
that is bounded on the Gaussian integer lattice `ℤ + i ℤ` is constant. -/
theorem isConst_of_limsup_log_maxModulus_div_sq_lt_pi_div_two
    {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hbdd_limsup : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun r : ℝ ↦ Real.log (Complex.maxModulus h r) / r ^ 2))
    (hgrowth : Filter.limsup (fun r : ℝ ↦ Real.log (Complex.maxModulus h r) / r ^ 2)
      Filter.atTop < Real.pi / 2)
    {κ : ℝ} (hκ : 0 < κ)
    (hbdd : ∀ m n : ℤ, ‖h ((m : ℂ) + (n : ℂ) * Complex.I)‖ ≤ κ) :
    Function.IsConst h := by
  set q : ℝ → ℝ := fun r ↦ Real.log (Complex.maxModulus h r) / r ^ 2
  set L : ℝ := Filter.limsup q Filter.atTop
  set σ : ℝ := max 0 ((L + Real.pi / 2) / 2)
  have hσ_nn : 0 ≤ σ := le_max_left _ _
  have hL_lt_σ : L < σ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hσ_lt : σ < Real.pi / 2 := max_lt (by positivity) (by linarith)
  have hev_lt : ∀ᶠ r : ℝ in Filter.atTop, q r < σ :=
    Filter.eventually_lt_of_limsup_lt hL_lt_σ hbdd_limsup
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev_lt
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hh.continuous.continuousOn.norm
  set C : ℝ := max M 1
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine isConst_of_norm_le_mul_exp_sq_of_bounded_gaussianInt hh (C := C) hσ_lt
    (fun z ↦ ?_) hκ hbdd
  by_cases hz : ‖z‖ ≤ R
  · have hhz_M : ‖h z‖ ≤ M := hM ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩
    calc ‖h z‖ ≤ C := hhz_M.trans (le_max_left _ _)
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * Real.exp (σ * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hσ_nn (sq_nonneg _))) hC_pos.le
  · push Not at hz
    have hzr₀ : R₀ ≤ ‖z‖ := (le_max_left R₀ 1).trans hz.le
    have hz1 : 1 < ‖z‖ := (le_max_right R₀ 1).trans_lt hz
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
    have hq_lt : Real.log (Complex.maxModulus h ‖z‖) / ‖z‖ ^ 2 < σ := hR₀ ‖z‖ hzr₀
    have hM_nn : 0 ≤ Complex.maxModulus h ‖z‖ :=
      Complex.maxModulus_nonneg hh.continuous hz_pos.le
    have hM_exp : Complex.maxModulus h ‖z‖ ≤ Real.exp (σ * ‖z‖ ^ 2) := by
      rcases hM_nn.eq_or_lt with h0 | hpos
      · rw [← h0]; exact (Real.exp_pos _).le
      · have hlog : Real.log (Complex.maxModulus h ‖z‖) ≤ σ * ‖z‖ ^ 2 :=
          ((div_lt_iff₀ (sq_pos_of_pos hz_pos)).mp hq_lt).le
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr hlog
    calc ‖h z‖ ≤ Complex.maxModulus h ‖z‖ := Complex.norm_le_maxModulus_self hh.continuous z
      _ ≤ 1 * Real.exp (σ * ‖z‖ ^ 2) := by rwa [one_mul]
      _ ≤ C * Real.exp (σ * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right M 1) (Real.exp_pos _).le

/-! ### 4. Non-Vacuity Witness and Sharpness at Critical Growth `π / 2` -/

/-- **Non-vacuity witness for the Iyer--Pfluger uniqueness theorem.**
Every constant function `fun _ : ℂ ↦ c` satisfies all hypotheses of
`Complex.isConst_of_norm_le_mul_exp_sq_of_bounded_gaussianInt` with `σ = 0 < Real.pi / 2` and
`κ = ‖c‖ + 1 > 0`. -/
theorem isConst_of_norm_le_mul_exp_sq_witness (c : ℂ) :
    Differentiable ℂ (fun _ : ℂ ↦ c) ∧
      (∀ z : ℂ, ‖(fun _ : ℂ ↦ c) z‖ ≤ (‖c‖ + 1) * Real.exp (0 * ‖z‖ ^ 2)) ∧
      (∀ m n : ℤ, ‖(fun _ : ℂ ↦ c) ((m : ℂ) + (n : ℂ) * Complex.I)‖ ≤ ‖c‖ + 1) ∧
      Function.IsConst (fun _ : ℂ ↦ c) :=
  ⟨differentiable_const c, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ rfl⟩

/-- **Sharpness at critical quadratic growth `π / 2` on `ℤ + i ℤ`.**
The square-lattice Weierstrass sigma function `Complex.squareLatticeSigma 1` is a nonconstant
entire function vanishing on `ℤ + i ℤ` (hence bounded by `1` there) with global quadratic
exponential bound `‖f z‖ ≤ C * Real.exp ((Real.pi / 2) * ‖z‖ ^ 2)` and exact maximum-modulus
growth exponent
`Filter.limsup (fun r : ℝ ↦ Real.log (Complex.maxModulus f r) / r ^ 2) Filter.atTop =`
`Real.pi / 2`. -/
theorem exists_not_isConst_bounded_gaussianInt_limsup_eq_pi_div_two :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ¬ Function.IsConst f ∧
      (∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp ((Real.pi / 2) * ‖z‖ ^ 2)) ∧
      (∀ m n : ℤ, ‖f ((m : ℂ) + (n : ℂ) * Complex.I)‖ ≤ 1) ∧
      Filter.limsup (fun r : ℝ ↦ Real.log (Complex.maxModulus f r) / r ^ 2) Filter.atTop =
        Real.pi / 2 := by
  set f : ℂ → ℂ := squareLatticeSigma 1
  have hf_diff : Differentiable ℂ f := differentiable_squareLatticeSigma 1
  obtain ⟨c₀, M₀, hc₀, hM₀, hf_up, hf_low⟩ := exists_squareLatticeSigma_one_bounds
  have hf_zero : f 0 = 0 := (squareLatticeSigma_eq_zero_iff zero_lt_one 0).mpr ⟨(0, 0), by simp⟩
  have hf_half : f (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
    obtain ⟨p, hp⟩ := (squareLatticeSigma_eq_zero_iff zero_lt_one (1 / 2 : ℂ)).mp h0
    have him := congrArg Complex.im hp
    simp only [one_div, inv_im, im_ofNat, neg_zero, zero_div, squareLatticePoint_one_eq,
      add_im, intCast_im, mul_im, intCast_re, I_im, mul_one, I_re, mul_zero, add_zero] at him
    have hp2 : p.2 = 0 := by
      have h0r : (p.2 : ℝ) = 0 := by linarith
      exact_mod_cast h0r
    have hre := congrArg Complex.re hp
    simp only [one_div, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self',
      squareLatticePoint_one_eq, hp2, Int.cast_zero, zero_mul, add_zero, intCast_re] at hre
    have h2 : (1 : ℝ) = 2 * (p.1 : ℝ) := by linarith
    have h2z : (1 : ℤ) = 2 * p.1 := by exact_mod_cast h2
    omega
  have hf_nc : ¬ Function.IsConst f := fun hc ↦ hf_half ((hc (1 / 2) 0).trans hf_zero)
  have hf_lat : ∀ m n : ℤ, ‖f ((m : ℂ) + (n : ℂ) * Complex.I)‖ ≤ 1 := fun m n ↦ by
    have h0 : f ((m : ℂ) + (n : ℂ) * Complex.I) = 0 :=
      (squareLatticeSigma_eq_zero_iff zero_lt_one _).mpr ⟨(m, n), by simp⟩
    rw [h0, norm_zero]
    exact zero_le_one
  set q : ℝ → ℝ := fun r ↦ Real.log (Complex.maxModulus f r) / r ^ 2
  have hM1_pos : 0 < Complex.maxModulus f 1 := by
    have hmem : (1 / 2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      norm_num
    exact (norm_pos_iff.mpr hf_half).trans_le
      (Complex.norm_le_maxModulus_of_mem_closedBall hf_diff hmem)
  have hq_up : ∀ᶠ r : ℝ in Filter.atTop, q r ≤ Real.log M₀ / r ^ 2 + Real.pi / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hMr_pos : 0 < Complex.maxModulus f r :=
      hM1_pos.trans_le (Complex.maxModulus_mono hf_diff zero_le_one hr)
    have hM_le : Complex.maxModulus f r ≤ M₀ * Real.exp ((Real.pi / 2) * r ^ 2) := by
      refine (Complex.maxModulus_le_iff hf_diff.continuous hr_pos.le).mpr fun z hz ↦ ?_
      have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      simpa [hzr] using hf_up z
    have hlog : Real.log (Complex.maxModulus f r) ≤ Real.log M₀ + (Real.pi / 2) * r ^ 2 := by
      calc Real.log (Complex.maxModulus f r)
          ≤ Real.log (M₀ * Real.exp ((Real.pi / 2) * r ^ 2)) := Real.log_le_log hMr_pos hM_le
        _ = Real.log M₀ + (Real.pi / 2) * r ^ 2 := by
            rw [Real.log_mul hM₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp only [q]
    rw [div_le_iff₀ (sq_pos_of_pos hr_pos), add_mul, div_mul_cancel₀ _ (sq_pos_of_pos hr_pos).ne']
    exact hlog
  have hbdd_up : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop q := by
    refine ⟨|Real.log M₀| + Real.pi / 2, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hq_up, Filter.eventually_ge_atTop (1 : ℝ)] with r hr_up hr1
    have hr2 : (1 : ℝ) ≤ r ^ 2 := by nlinarith
    have hdiv : Real.log M₀ / r ^ 2 ≤ |Real.log M₀| := by
      rw [div_le_iff₀ (by positivity)]
      calc Real.log M₀ ≤ |Real.log M₀| := le_abs_self _
        _ = |Real.log M₀| * 1 := (mul_one _).symm
        _ ≤ |Real.log M₀| * r ^ 2 := mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)
    linarith
  let rSeq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1 / 2
  have hrSeq_top : Tendsto rSeq Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hq_low : ∀ k : ℕ, Real.log c₀ / (rSeq k) ^ 2 + Real.pi / 2 ≤ q (rSeq k) := fun k ↦ by
    let zk : ℂ := (rSeq k : ℂ)
    have hzk_norm : ‖zk‖ = rSeq k := by
      dsimp [zk, rSeq]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hzk_bd : |zk.re| = (k : ℝ) + 1 / 2 ∨ |zk.im| = (k : ℝ) + 1 / 2 :=
      Or.inl (by dsimp only [zk, rSeq]; rw [Complex.ofReal_re, abs_of_pos (by positivity)])
    have hzk_lat : ∀ p : ℤ × ℤ, (1 / 4 : ℝ) ≤ ‖zk - squareLatticePoint 1 p‖ := fun p ↦
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (half_le_norm_sub_lattice_of_boundary hzk_bd p)
    have hlow := hf_low zk hzk_lat
    rw [hzk_norm] at hlow
    have hM_ge : c₀ * Real.exp ((Real.pi / 2) * (rSeq k) ^ 2) ≤ Complex.maxModulus f (rSeq k) :=
      hlow.trans (by simpa [hzk_norm] using Complex.norm_le_maxModulus_self hf_diff.continuous zk)
    have hrk_pos : 0 < rSeq k := by dsimp [rSeq]; positivity
    have hlog : Real.log c₀ + (Real.pi / 2) * (rSeq k) ^ 2 ≤
        Real.log (Complex.maxModulus f (rSeq k)) := by
      calc Real.log c₀ + (Real.pi / 2) * (rSeq k) ^ 2
          = Real.log (c₀ * Real.exp ((Real.pi / 2) * (rSeq k) ^ 2)) := by
            rw [Real.log_mul hc₀.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ Real.log (Complex.maxModulus f (rSeq k)) := Real.log_le_log (by positivity) hM_ge
    dsimp only [q]
    rw [le_div_iff₀ (sq_pos_of_pos hrk_pos), add_mul,
      div_mul_cancel₀ _ (sq_pos_of_pos hrk_pos).ne']
    exact hlog
  have hfreq_low : ∀ ε > 0, ∃ᶠ r : ℝ in Filter.atTop, Real.pi / 2 - ε ≤ q r := fun ε hε ↦ by
    have hlim_c : Tendsto (fun k : ℕ ↦ Real.log c₀ / (rSeq k) ^ 2 + Real.pi / 2)
        Filter.atTop (𝓝 (Real.pi / 2)) := by
      simpa using (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp hrSeq_top)).add
        (tendsto_const_nhds (x := Real.pi / 2))
    have hev_k : ∀ᶠ k : ℕ in Filter.atTop, Real.pi / 2 - ε ≤ q (rSeq k) := by
      filter_upwards
        [hlim_c.eventually (Ici_mem_nhds (by linarith : Real.pi / 2 - ε < Real.pi / 2))]
        with k hk
      exact hk.trans (hq_low k)
    rw [Filter.frequently_atTop]
    intro R
    obtain ⟨k, hkR, hkε⟩ := ((hrSeq_top.eventually_ge_atTop R).and hev_k).exists
    exact ⟨rSeq k, hkR, hkε⟩
  have hcobdd_up : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop q := by
    refine ⟨Real.pi / 2 - 1, fun a ha ↦ ?_⟩
    obtain ⟨r, hr1, hr2⟩ := ((hfreq_low 1 zero_lt_one).and_eventually ha).exists
    exact hr1.trans hr2
  have hlim_up : Tendsto (fun r : ℝ ↦ Real.log M₀ / r ^ 2 + Real.pi / 2)
      Filter.atTop (𝓝 (Real.pi / 2)) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).add
      (tendsto_const_nhds (x := Real.pi / 2))
  have hlimsup_le : Filter.limsup q Filter.atTop ≤ Real.pi / 2 :=
    (Filter.limsup_le_limsup hq_up hcobdd_up hlim_up.isBoundedUnder_le).trans_eq hlim_up.limsup_eq
  have hlimsup_ge : Real.pi / 2 ≤ Filter.limsup q Filter.atTop := by
    by_contra! hlt
    set ε : ℝ := (Real.pi / 2 - Filter.limsup q Filter.atTop) / 2
    have hle := Filter.le_limsup_of_frequently_le (hfreq_low ε (by dsimp [ε]; linarith)) hbdd_up
    dsimp [ε] at hle
    linarith
  exact ⟨f, hf_diff, hf_nc, ⟨M₀, hM₀, hf_up⟩, hf_lat, le_antisymm hlimsup_le hlimsup_ge⟩

/-- **Nowhere-vanishing sharpness witness at quadratic exponential growth `π / 2`.**
The entire function `f(z) = Complex.exp (Complex.I * (Real.pi / 2) * z ^ 2)` is nonconstant,
nowhere vanishing, and satisfies `‖f z‖ ≤ 1 * Real.exp ((Real.pi / 2) * ‖z‖ ^ 2)` for all
`z : ℂ`. -/
theorem exists_not_isConst_norm_le_mul_exp_sq_pi_div_two_ne_zero :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ¬ Function.IsConst f ∧
      (∀ z : ℂ, f z ≠ 0) ∧
      (∀ z : ℂ, ‖f z‖ ≤ 1 * Real.exp ((Real.pi / 2) * ‖z‖ ^ 2)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (Real.pi / 2 : ℂ) * z ^ 2)
  refine ⟨f, by dsimp only [f]; fun_prop, fun hc ↦ ?_, fun _ ↦ Complex.exp_ne_zero _, fun z ↦ ?_⟩
  · have h1 : f 1 = f 0 := hc 1 0
    simp only [f, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Complex.exp_zero] at h1
    have hre := congrArg Complex.re h1
    rw [Complex.exp_re] at hre
    have hmul : (Complex.I * (Real.pi / 2 : ℂ)).re = 0 := by simp
    have him : (Complex.I * (Real.pi / 2 : ℂ)).im = Real.pi / 2 := by simp
    rw [hmul, him, Real.exp_zero, one_mul, Real.cos_pi_div_two] at hre
    norm_num at hre
  · rw [one_mul, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (Complex.I * (Real.pi / 2 : ℂ) * z ^ 2).re = -Real.pi * (z.re * z.im) := by
      simp only [pow_two, mul_re, I_re, zero_mul, div_ofNat_re, ofReal_re, ofReal_im, zero_div,
        I_im, one_mul, sub_self, div_ofNat_im, mul_im, zero_add]
      ring
    rw [hre]
    nlinarith [Real.pi_pos, sq_nonneg (z.re + z.im)]

end Complex
