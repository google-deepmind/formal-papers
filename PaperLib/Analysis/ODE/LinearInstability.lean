/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz

import TauCeti.Analysis.ODE.Gronwall

/-!
# Cubic Anti-Hurwitz Criteria, Shifted Chetaev Forms, and Poincaré–Lyapunov Instability

This module develops cubic anti-Hurwitz root criteria, Chetaev's shifted Lyapunov quadratic
functional on hyperbolic product splittings, and the finite-dimensional Poincaré–Lyapunov nonlinear
equilibrium instability theorem under standard Lean axioms:

1. **Cubic anti-Hurwitz root factorization and `3 × 3` eigenvalue instability** (`Polynomial`,
   `Matrix`): when `0 < a₀` and `a₂ * a₁ < a₀` (with no sign restriction on `a₂` or `a₁`), the
   monic real cubic `X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀` factors over `ℂ` into one negative
   real root `r < 0` and two open right half-plane roots `z₁, z₂` (`0 < z₁.re`, `0 < z₂.re`); when
   `a₀ < 0`, it admits a positive real root `0 < r`. Specializing to `Matrix (Fin 3) (Fin 3) ℝ`
   yields positive-real-part eigenvalue existence whenever either `M.det < 0` and
   `-M.trace * M.principalMinorSum 2 < -M.det` or `0 < M.det`.
2. **Spectral gap shifting and Chetaev quadratic forms** (`Polynomial`, `Matrix`,
   `ContinuousLinearMap`): pigeonhole selection of a non-resonant shift `μ ∈ (0, z.re)` making
   `M - μ • 1` spectrally hyperbolic while keeping `z - μ` in the open right half-plane, together
   with Chetaev's quadratic functional
   `chetaevQuadratic L₁ L₂ (u₁, u₂) = L₂.lyapunovQuadratic u₂ - L₁.lyapunovQuadratic u₁`, its
   boundedness, unstable-cone positivity, Fréchet derivative, and exact shifted linear growth
   identity `2 * μ * chetaevQuadratic L₁ L₂ u + ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2`.
3. **Poincaré–Lyapunov nonlinear equilibrium instability** (`ODE`): on any finite-dimensional real
   normed space `E`, if `f x₀ = 0`, `HasFDerivAt f A x₀`, `f` is locally Lipschitz or `C¹` near
   `x₀`, and `A`'s characteristic polynomial has a complex root with `0 < z.re`, then
   `¬ ODE.IsLyapunovStable f x₀`, with coordinate-space (`ι → ℝ`) and `3 × 3` Routh–Hurwitz
   specializations.
4. **Nontrivial `3 × 3` spiral-saddle and Hopf-boundary sharpness witnesses** (`ODE`): a concrete
   nonlinear `3 × 3` cubic-damped spiral-saddle with `a₂ = 1 > 0`, `a₁ = 1 > 0`, `a₀ = 3 > 0`, and
   `a₂ * a₁ < a₀` proved Lyapunov unstable, paired with the Hopf-boundary system
   `x' = -y - x(x² + y²)`, `y' = x - y(x² + y²)`, `z' = -z` (`a₂ = a₁ = a₀ = 1`, `a₂ * a₁ = a₀`)
   proved Lyapunov stable despite failing `a₂ * a₁ > a₀`.

## Main declarations

* `Polynomial.exists_neg_real_and_two_pos_re_roots_of_cubic`,
  `Polynomial.exists_pos_re_root_of_cubic`, `Polynomial.exists_pos_real_root_of_cubic_neg_const`,
  `Polynomial.exists_mem_Ioo_forall_re_ne_of_ne_zero`.
* `Matrix.exists_neg_real_and_two_pos_re_roots_charpoly_fin_three`,
  `Matrix.exists_pos_re_eigenvalue_fin_three_of_routhHurwitz_lt`,
  `Matrix.exists_pos_real_eigenvalue_fin_three_of_det_pos`,
  `Matrix.exists_mem_Ioo_isSpectrallyHyperbolic_sub_smul_one`.
* `ContinuousLinearMap.chetaevQuadratic`,
  `ContinuousLinearMap.IsHurwitzStable.exists_abs_chetaevQuadratic_le`,
  `ContinuousLinearMap.IsHurwitzStable.le_chetaevQuadratic_inr`,
  `ContinuousLinearMap.IsHurwitzStable.chetaevQuadratic_inr_pos`,
  `ContinuousLinearMap.IsHurwitzStable.exists_hasFDerivAt_chetaevQuadratic`,
  `ContinuousLinearMap.IsHurwitzStable.hasDerivWithinAt_chetaevQuadratic_comp`,
  `ContinuousLinearMap.IsHurwitzStable.chetaev_linear_deriv_eq`.
* `ODE.not_isLyapunovStable_of_locallyLipschitz_exists_pos_re`,
  `ODE.not_isLyapunovStable_of_contDiffAt_exists_pos_re`,
  `ODE.not_isLyapunovStable_of_contDiffOn_exists_pos_re`,
  `ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_re`,
  `ODE.not_isLyapunovStable_fin_three_of_routhHurwitz_lt`,
  `ODE.not_isLyapunovStable_fin_three_of_det_pos`.
* `ODE.spiralSaddleJacobian`, `ODE.spiralSaddleSystem`, `ODE.hopfBoundaryJacobian`,
  `ODE.hopfBoundarySystem`, `ODE.not_isLyapunovStable_spiralSaddleSystem_witness`,
  `ODE.isLyapunovStable_hopfBoundarySystem_sharpness_witness`.

## References

* Murad Banaji, Balázs Boros, Josef Hofbauer, *The smallest bimolecular mass-action system with
  a vertical Andronov-Hopf bifurcation*, arXiv:2210.06119 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter Matrix Metric Polynomial Set Topology
open scoped NNReal

/-! ### 1. Cubic Anti-Hurwitz Root Criteria and `3 × 3` Eigenvalue Instability -/

namespace Polynomial

section CubicAntiHurwitz

private lemma exists_neg_real_root_of_cubic_pos_const (a₂ a₁ : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ r : ℝ, r < 0 ∧ r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀
  let R : ℝ := 1 + |a₂| + |a₁| + a₀
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg a₂, abs_nonneg a₁]
  have hfR : f (-R) < 0 := by
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have h1 : a₂ * R ^ 2 ≤ |a₂| * R ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self a₂) (sq_nonneg R)
    have h2 : -a₁ * R ≤ |a₁| * R ^ 2 :=
      (mul_le_mul_of_nonneg_right (neg_le_abs a₁) (by linarith)).trans
        (mul_le_mul_of_nonneg_left hR2 (abs_nonneg a₁))
    have hsum : f (-R) ≤ -R ^ 2 := by
      dsimp [f]
      have : -R ^ 3 + (|a₂| + |a₁| + a₀) * R ^ 2 = -R ^ 2 := by dsimp [R]; ring
      nlinarith
    nlinarith
  have hf_cont : ContinuousOn f (Icc (-R) 0) := by dsimp [f]; fun_prop
  obtain ⟨r, ⟨_, hr0⟩, hfr⟩ :=
    intermediate_value_Icc (by linarith : -R ≤ 0) hf_cont ⟨hfR.le, by dsimp [f]; linarith⟩
  refine ⟨r, lt_of_le_of_ne hr0 fun h0 ↦ ?_, hfr⟩
  subst h0; dsimp [f] at hfr; linarith

private lemma exists_pos_re_roots_of_quadratic {u v : ℝ} (hu : u < 0) (hv : 0 < v) :
    ∃ z₁ z₂ : ℂ, 0 < z₁.re ∧ 0 < z₂.re ∧
      (X ^ 2 + C (u : ℂ) * X + C (v : ℂ) : ℂ[X]) = (X - C z₁) * (X - C z₂) := by
  have hquad_id : ∀ z₁ z₂ : ℂ, z₁ + z₂ = -(u : ℂ) → z₁ * z₂ = (v : ℂ) →
      (X ^ 2 + C (u : ℂ) * X + C (v : ℂ) : ℂ[X]) = (X - C z₁) * (X - C z₂) := by
    intro z₁ z₂ hsum hprod
    have hu' : C (u : ℂ) = -(C z₁ + C z₂) := by
      rw [show (u : ℂ) = -(z₁ + z₂) by linear_combination hsum, map_neg, map_add]
    have hv' : C (v : ℂ) = C z₁ * C z₂ := by rw [← map_mul, hprod]
    rw [hu', hv']; ring
  by_cases hdisc : 0 ≤ u ^ 2 - 4 * v
  · let s : ℝ := Real.sqrt (u ^ 2 - 4 * v)
    have hs_sq : s ^ 2 = u ^ 2 - 4 * v := Real.sq_sqrt hdisc
    have hs_lt : s < -u := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ -u)]
      exact Real.sqrt_lt_sqrt hdisc (by linarith)
    let r₁ : ℝ := (-u + s) / 2; let r₂ : ℝ := (-u - s) / 2
    refine ⟨(r₁ : ℂ), (r₂ : ℂ),
      by simp only [Complex.ofReal_re]; dsimp [r₁]; linarith [Real.sqrt_nonneg (u ^ 2 - 4 * v)],
      by simp only [Complex.ofReal_re]; dsimp [r₂]; linarith,
      hquad_id _ _ (by exact_mod_cast (show r₁ + r₂ = -u by dsimp [r₁, r₂]; ring))
        (by exact_mod_cast (show r₁ * r₂ = v by
          dsimp [r₁, r₂]; linear_combination -(1 / 4 : ℝ) * hs_sq))⟩
  · push Not at hdisc
    let ω : ℝ := Real.sqrt (4 * v - u ^ 2) / 2
    have hω_sq : ω ^ 2 = v - u ^ 2 / 4 := by
      dsimp [ω]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
    let z₁ : ℂ := ⟨-u / 2, ω⟩; let z₂ : ℂ := ⟨-u / 2, -ω⟩
    refine ⟨z₁, z₂, by dsimp [z₁]; linarith, by dsimp [z₂]; linarith,
      hquad_id z₁ z₂ (by apply Complex.ext <;> simp [z₁, z₂]) ?_⟩
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, z₁, z₂]; linarith [hω_sq]
    · simp only [Complex.mul_im, Complex.ofReal_im, z₁, z₂]; ring

/-- **Cubic anti-Hurwitz three-root factorization**: if `0 < a₀` and `a₂ * a₁ < a₀` (with no sign
hypothesis on `a₂` or `a₁`), then the monic real cubic `X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀`
factors over `ℂ` into one strictly negative real root `r < 0` and two roots `z₁, z₂ : ℂ` with
strictly positive real parts `0 < z₁.re` and `0 < z₂.re`. -/
theorem exists_neg_real_and_two_pos_re_roots_of_cubic {a₂ a₁ a₀ : ℝ}
    (ha₀ : 0 < a₀) (h : a₂ * a₁ < a₀) :
    ∃ r : ℝ, ∃ z₁ z₂ : ℂ, r < 0 ∧ 0 < z₁.re ∧ 0 < z₂.re ∧
      (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).map (algebraMap ℝ ℂ) =
        (X - C (r : ℂ)) * (X - C z₁) * (X - C z₂) := by
  obtain ⟨r, hr_neg, hr_eq⟩ := exists_neg_real_root_of_cubic_pos_const a₂ a₁ ha₀
  set s : ℝ := -r
  have hs_pos : 0 < s := neg_pos.mpr hr_neg
  set u : ℝ := a₂ + r; set v : ℝ := a₁ + r * (a₂ + r)
  have ha₀_eq : a₀ = s * v := by dsimp [s, v]; linear_combination hr_eq
  have hv_pos : 0 < v := pos_of_mul_pos_right (ha₀_eq ▸ ha₀) hs_pos.le
  have hrouth_eq : a₂ * a₁ - a₀ = u * (s ^ 2 + s * u + v) := by
    rw [ha₀_eq]; dsimp [s, u, v]; ring
  have hu_neg : u < 0 := by
    by_contra hge; push Not at hge
    have hpos : 0 < s ^ 2 + s * u + v := by nlinarith [sq_pos_of_pos hs_pos]
    nlinarith [mul_nonneg hge hpos.le, hrouth_eq]
  obtain ⟨z₁, z₂, hz₁, hz₂, hqfac⟩ := exists_pos_re_roots_of_quadratic hu_neg hv_pos
  refine ⟨r, z₁, z₂, hr_neg, hz₁, hz₂, ?_⟩
  have hmap : (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).map (algebraMap ℝ ℂ) =
      X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₁ : ℂ) * X + C (a₀ : ℂ) := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  have hcfac : (X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₁ : ℂ) * X + C (a₀ : ℂ) : ℂ[X]) =
      (X - C (r : ℂ)) * (X ^ 2 + C (u : ℂ) * X + C (v : ℂ)) := by
    have ha₂C : C (a₂ : ℂ) = C (u : ℂ) - C (r : ℂ) := by
      rw [← map_sub]; congr 1; exact_mod_cast (show a₂ = u - r by dsimp [u]; ring)
    have ha₁C : C (a₁ : ℂ) = C (v : ℂ) - C (r : ℂ) * C (u : ℂ) := by
      rw [← map_mul, ← map_sub]; congr 1
      exact_mod_cast (show a₁ = v - r * u by dsimp [u, v]; ring)
    have ha₀C : C (a₀ : ℂ) = -(C (r : ℂ) * C (v : ℂ)) := by
      rw [← map_mul, ← map_neg]; congr 1
      exact_mod_cast (show a₀ = -(r * v) by rw [ha₀_eq]; dsimp [s]; ring)
    rw [ha₂C, ha₁C, ha₀C]; ring
  rw [hmap, hcfac, hqfac, mul_assoc]

/-- **Cubic anti-Hurwitz positive-real-part root criterion**: if `0 < a₀` and `a₂ * a₁ < a₀`, then
`X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀` admits a complex root `z` with `0 < z.re`. -/
theorem exists_pos_re_root_of_cubic {a₂ a₁ a₀ : ℝ} (ha₀ : 0 < a₀) (h : a₂ * a₁ < a₀) :
    ∃ z : ℂ, aeval z (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) = 0 ∧ 0 < z.re := by
  obtain ⟨_, z₁, _, _, hz₁, _, hfac⟩ := exists_neg_real_and_two_pos_re_roots_of_cubic ha₀ h
  exact ⟨z₁, by rw [← Polynomial.eval_map_algebraMap, hfac]; simp, hz₁⟩

/-- When `a₀ < 0`, the real monic cubic `X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀` has a strictly
positive real root `0 < r`. -/
theorem exists_pos_real_root_of_cubic_neg_const {a₂ a₁ a₀ : ℝ} (ha₀ : a₀ < 0) :
    ∃ r : ℝ, 0 < r ∧ (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).eval r = 0 := by
  obtain ⟨s, hs_neg, hs_eq⟩ := exists_neg_real_root_of_cubic_pos_const (-a₂) a₁ (neg_pos.mpr ha₀)
  refine ⟨-s, neg_pos.mpr hs_neg, ?_⟩
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination -hs_eq

end CubicAntiHurwitz

section SpectralGapShift

/-- **Pigeonhole non-resonant real-part shift**: for any nonzero real polynomial `p : ℝ[X]` and any
open interval `(a, b)` with `a < b`, there exists `μ ∈ Set.Ioo a b` such that no complex root `w`
of `p` has `w.re = μ`. -/
theorem exists_mem_Ioo_forall_re_ne_of_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ μ ∈ Ioo a b, ∀ w : ℂ, aeval w p = 0 → w.re ≠ μ := by
  classical
  let q : ℂ[X] := p.map (algebraMap ℝ ℂ); have hq : q ≠ 0 := Polynomial.map_ne_zero hp
  let S : Finset ℝ := (q.roots.map Complex.re).toFinset
  let N : ℕ := S.card + 1; have hN1 : 0 < (N : ℝ) + 1 := by positivity
  let g : Fin N → ℝ := fun j ↦ a + (((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) * (b - a)
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    have hdiv := mul_right_cancel₀ (sub_ne_zero.mpr hab.ne') (add_left_cancel hij)
    exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel ((div_left_inj₀ hN1.ne').mp hdiv)))
  have hcard : S.card < (Finset.univ.image g).card := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_self S.card
  obtain ⟨μ, hμ_img, hμ_not⟩ :=
    Finset.not_subset.mp (fun hsub ↦ (Finset.card_le_card hsub).not_gt hcard)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hμ_img
  have hj_lt : ((j : ℕ) : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right j.isLt 1
  have hfrac_pos : 0 < (((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) := div_pos (by positivity) hN1
  have hfrac_lt : (((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) < 1 := (div_lt_one hN1).mpr hj_lt
  refine ⟨g j, ⟨by dsimp [g]; nlinarith, by dsimp [g]; nlinarith⟩, fun w hw hre ↦ hμ_not ?_⟩
  have hw_mem : w ∈ q.roots := (Polynomial.mem_roots hq).mpr
    (by dsimp only [q]; rwa [IsRoot.def, Polynomial.eval_map_algebraMap])
  exact Multiset.mem_toFinset.mpr (hre ▸ Multiset.mem_map_of_mem Complex.re hw_mem)
end SpectralGapShift
end Polynomial

namespace Matrix
section FinThreeAntiHurwitz

private lemma charpoly_fin_three_add_form (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly = X ^ 3 + C (-M.trace) * X ^ 2 + C (M.principalMinorSum 2) * X + C (-M.det) := by
  rw [charpoly_fin_three, map_neg, map_neg]; ring

/-- **Three-root anti-Hurwitz factorization of a `3 × 3` characteristic polynomial**: if
`M : Matrix (Fin 3) (Fin 3) ℝ` satisfies `M.det < 0` and
`-M.trace * M.principalMinorSum 2 < -M.det`, then `M.charpoly` factors over `ℂ` into one negative
real root `r < 0` and two roots `z₁, z₂ : ℂ` with `0 < z₁.re` and `0 < z₂.re`. -/
theorem exists_neg_real_and_two_pos_re_roots_charpoly_fin_three {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : M.det < 0) (hrouth : -M.trace * M.principalMinorSum 2 < -M.det) :
    ∃ r : ℝ, ∃ z₁ z₂ : ℂ, r < 0 ∧ 0 < z₁.re ∧ 0 < z₂.re ∧
      M.charpoly.map (algebraMap ℝ ℂ) = (X - C (r : ℂ)) * (X - C z₁) * (X - C z₂) :=
  charpoly_fin_three_add_form M ▸
    Polynomial.exists_neg_real_and_two_pos_re_roots_of_cubic (neg_pos.mpr hdet) hrouth

/-- **`3 × 3` Routh–Hurwitz anti-stability eigenvalue criterion**: if `M : Matrix (Fin 3) (Fin 3) ℝ`
satisfies `M.det < 0` and `-M.trace * M.principalMinorSum 2 < -M.det`, then `M.charpoly` has a
complex root `z` with `0 < z.re`. -/
theorem exists_pos_re_eigenvalue_fin_three_of_routhHurwitz_lt {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : M.det < 0) (hrouth : -M.trace * M.principalMinorSum 2 < -M.det) :
    ∃ z : ℂ, aeval z M.charpoly = 0 ∧ 0 < z.re :=
  charpoly_fin_three_add_form M ▸ Polynomial.exists_pos_re_root_of_cubic (neg_pos.mpr hdet) hrouth

/-- When a `3 × 3` real matrix `M` has strictly positive determinant `0 < M.det`, its
characteristic polynomial has a strictly positive real root `0 < r`. -/
theorem exists_pos_real_eigenvalue_fin_three_of_det_pos {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : 0 < M.det) : ∃ r : ℝ, 0 < r ∧ M.charpoly.eval r = 0 :=
  charpoly_fin_three_add_form M ▸
    Polynomial.exists_pos_real_root_of_cubic_neg_const (neg_lt_zero.mpr hdet)

end FinThreeAntiHurwitz
section SpectralGapShiftMatrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma charpoly_sub_smul_one (M : Matrix ι ι ℝ) (μ : ℝ) :
    (M - μ • (1 : Matrix ι ι ℝ)).charpoly = M.charpoly.comp (X + C μ) := by
  let b := Pi.basisFun ℝ ι
  have hmat : LinearMap.toMatrix b b (M.mulVecLin - μ • (1 : Module.End ℝ (ι → ℝ))) =
      M - μ • (1 : Matrix ι ι ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [b, hij, Matrix.mulVec_single]
  rw [← hmat, LinearMap.charpoly_toMatrix, LinearMap.charpoly_sub_smul,
    ← LinearMap.charpoly_toMatrix M.mulVecLin b,
    show LinearMap.toMatrix b b M.mulVecLin = M by ext i j; simp [b, Matrix.mulVec_single]]

/-- **Spectral gap shift into hyperbolicity**: if `M : Matrix ι ι ℝ` has a complex characteristic
root `z` with `0 < z.re`, then there exists `μ ∈ Set.Ioo 0 z.re` such that `M - μ • 1` is
spectrally hyperbolic and `z - μ` is a complex root of `(M - μ • 1).charpoly` with
`0 < (z - μ).re`. -/
theorem exists_mem_Ioo_isSpectrallyHyperbolic_sub_smul_one {M : Matrix ι ι ℝ} {z : ℂ}
    (hz : aeval z M.charpoly = 0) (hz_re : 0 < z.re) :
    ∃ μ ∈ Ioo (0 : ℝ) z.re,
      (M - μ • (1 : Matrix ι ι ℝ)).IsSpectrallyHyperbolic ∧
      aeval (z - (μ : ℂ)) (M - μ • (1 : Matrix ι ι ℝ)).charpoly = 0 ∧
      0 < (z - (μ : ℂ)).re := by
  obtain ⟨μ, hμ, havoid⟩ :=
    Polynomial.exists_mem_Ioo_forall_re_ne_of_ne_zero M.charpoly_monic.ne_zero hz_re
  refine ⟨μ, hμ, ?_, ?_, by simp only [Complex.sub_re, Complex.ofReal_re]; linarith [hμ.2]⟩
  · rw [isSpectrallyHyperbolic_iff]; intro w hw hre0
    rw [charpoly_sub_smul_one, aeval_comp, map_add, aeval_X, aeval_C,
      Complex.coe_algebraMap] at hw
    exact havoid (w + (μ : ℂ)) hw (by simp [hre0])
  · rwa [charpoly_sub_smul_one, aeval_comp, map_add, aeval_X, aeval_C,
      Complex.coe_algebraMap, sub_add_cancel]
end SpectralGapShiftMatrix
end Matrix

/-! ### 2. Chetaev Shifted Lyapunov Quadratic Functional -/

namespace ContinuousLinearMap

section ChetaevDefs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Chetaev's quadratic functional** `L₂.lyapunovQuadratic u.2 - L₁.lyapunovQuadratic u.1` on the
product of two real inner product spaces `H₁ × H₂`. -/
@[expose] noncomputable def chetaevQuadratic (L₁ : H₁ →L[ℝ] H₁) (L₂ : H₂ →L[ℝ] H₂)
    (u : H₁ × H₂) : ℝ :=
  L₂.lyapunovQuadratic u.2 - L₁.lyapunovQuadratic u.1

/-- Definitional expansion of `ContinuousLinearMap.chetaevQuadratic`. -/
theorem chetaevQuadratic_def (L₁ : H₁ →L[ℝ] H₁) (L₂ : H₂ →L[ℝ] H₂) (u : H₁ × H₂) :
    chetaevQuadratic L₁ L₂ u = L₂.lyapunovQuadratic u.2 - L₁.lyapunovQuadratic u.1 := rfl

@[simp, grind =] theorem chetaevQuadratic_zero (L₁ : H₁ →L[ℝ] H₁) (L₂ : H₂ →L[ℝ] H₂) :
    chetaevQuadratic L₁ L₂ 0 = 0 := by simp [chetaevQuadratic_def]

@[simp, grind =] theorem chetaevQuadratic_smul (L₁ : H₁ →L[ℝ] H₁) (L₂ : H₂ →L[ℝ] H₂)
    (a : ℝ) (u : H₁ × H₂) :
    chetaevQuadratic L₁ L₂ (a • u) = a ^ 2 * chetaevQuadratic L₁ L₂ u := by
  simp only [chetaevQuadratic_def, lyapunovQuadratic_def, Prod.smul_fst, Prod.smul_snd,
    lyapunovBilinForm_smul_left, lyapunovBilinForm_smul_right]; ring

@[simp, grind =] theorem chetaevQuadratic_inl (L₁ : H₁ →L[ℝ] H₁) (L₂ : H₂ →L[ℝ] H₂) (u₁ : H₁) :
    chetaevQuadratic L₁ L₂ (u₁, 0) = -L₁.lyapunovQuadratic u₁ := by simp [chetaevQuadratic_def]

@[simp, grind =] theorem chetaevQuadratic_inr (L₁ : H₁ →L[ℝ] H₁) (L₂ : H₂ →L[ℝ] H₂) (u₂ : H₂) :
    chetaevQuadratic L₁ L₂ (0, u₂) = L₂.lyapunovQuadratic u₂ := by simp [chetaevQuadratic_def]

end ChetaevDefs

section ChetaevHurwitz

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

/-- **Quadratic and bilinear upper bounds for `chetaevQuadratic`**: when `L₁` and `L₂` are Hurwitz
stable, there exists `C > 0` bounding both `|chetaevQuadratic L₁ L₂ u| ≤ C * ‖u‖ ^ 2` and the
derivative bilinear pairing `|2 * Q_{L₂}(u₂, h₂) - 2 * Q_{L₁}(u₁, h₁)| ≤ 2 * C * ‖u‖ * ‖h‖`. -/
theorem IsHurwitzStable.exists_abs_chetaevQuadratic_le {L₁ : H₁ →L[ℝ] H₁} {L₂ : H₂ →L[ℝ] H₂}
    (hL₁ : L₁.IsHurwitzStable) (hL₂ : L₂.IsHurwitzStable) :
    ∃ C > (0 : ℝ),
      (∀ u : H₁ × H₂, |chetaevQuadratic L₁ L₂ u| ≤ C * ‖u‖ ^ 2) ∧
      (∀ u h : H₁ × H₂,
        |2 * L₂.lyapunovBilinForm u.2 h.2 - 2 * L₁.lyapunovBilinForm u.1 h.1| ≤
          2 * C * ‖u‖ * ‖h‖) := by
  obtain ⟨c₁, hc₁, hb₁⟩ := hL₁.exists_abs_lyapunovBilinForm_le
  obtain ⟨c₂, hc₂, hb₂⟩ := hL₂.exists_abs_lyapunovBilinForm_le
  have hfst (u h : H₁ × H₂) : |L₁.lyapunovBilinForm u.1 h.1| ≤ c₁ * ‖u‖ * ‖h‖ :=
    (hb₁ u.1 h.1).trans (by gcongr; exacts [norm_fst_le u, norm_fst_le h])
  have hsnd (u h : H₁ × H₂) : |L₂.lyapunovBilinForm u.2 h.2| ≤ c₂ * ‖u‖ * ‖h‖ :=
    (hb₂ u.2 h.2).trans (by gcongr; exacts [norm_snd_le u, norm_snd_le h])
  refine ⟨c₁ + c₂, add_pos hc₁ hc₂, fun u ↦ ?_, fun u h ↦ ?_⟩
  · calc |chetaevQuadratic L₁ L₂ u|
        ≤ |L₂.lyapunovQuadratic u.2| + |L₁.lyapunovQuadratic u.1| := abs_sub _ _
      _ ≤ c₂ * ‖u‖ * ‖u‖ + c₁ * ‖u‖ * ‖u‖ := add_le_add (hsnd u u) (hfst u u)
      _ = (c₁ + c₂) * ‖u‖ ^ 2 := by ring
  · calc |2 * L₂.lyapunovBilinForm u.2 h.2 - 2 * L₁.lyapunovBilinForm u.1 h.1|
        ≤ |2 * L₂.lyapunovBilinForm u.2 h.2| + |2 * L₁.lyapunovBilinForm u.1 h.1| := abs_sub _ _
      _ = 2 * |L₂.lyapunovBilinForm u.2 h.2| + 2 * |L₁.lyapunovBilinForm u.1 h.1| := by
          simp [abs_mul]
      _ ≤ 2 * (c₂ * ‖u‖ * ‖h‖) + 2 * (c₁ * ‖u‖ * ‖h‖) := by linarith [hsnd u h, hfst u h]
      _ = 2 * (c₁ + c₂) * ‖u‖ * ‖h‖ := by ring

omit [FiniteDimensional ℝ H₁] in
/-- Quantitative lower bound for `chetaevQuadratic L₁ L₂` on the unstable factor `0 × H₂`. -/
theorem IsHurwitzStable.le_chetaevQuadratic_inr {L₂ : H₂ →L[ℝ] H₂}
    (hL₂ : L₂.IsHurwitzStable) (L₁ : H₁ →L[ℝ] H₁) (u₂ : H₂) :
    (2 * (‖L₂‖ + 1))⁻¹ * ‖u₂‖ ^ 2 ≤ chetaevQuadratic L₁ L₂ (0, u₂) := by
  rw [chetaevQuadratic_inr]
  exact le_trans (le_of_eq (by ring)) (hL₂.le_lyapunovQuadratic u₂)

omit [FiniteDimensional ℝ H₁] in
/-- Strict positivity of `chetaevQuadratic L₁ L₂` on the unstable factor `0 × (H₂ \ {0})`. -/
theorem IsHurwitzStable.chetaevQuadratic_inr_pos {L₂ : H₂ →L[ℝ] H₂}
    (hL₂ : L₂.IsHurwitzStable) (L₁ : H₁ →L[ℝ] H₁) {u₂ : H₂} (hu₂ : u₂ ≠ 0) :
    0 < chetaevQuadratic L₁ L₂ (0, u₂) :=
  (mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hu₂))).trans_le
    (hL₂.le_chetaevQuadratic_inr L₁ u₂)

/-- **Fréchet differentiability of `chetaevQuadratic`** for Hurwitz-stable `L₁` and `L₂`. -/
theorem IsHurwitzStable.exists_hasFDerivAt_chetaevQuadratic {L₁ : H₁ →L[ℝ] H₁} {L₂ : H₂ →L[ℝ] H₂}
    (hL₁ : L₁.IsHurwitzStable) (hL₂ : L₂.IsHurwitzStable) (u : H₁ × H₂) :
    ∃ D : (H₁ × H₂) →L[ℝ] ℝ,
      HasFDerivAt (chetaevQuadratic L₁ L₂) D u ∧
      ∀ h : H₁ × H₂, D h = 2 * L₂.lyapunovBilinForm u.2 h.2 - 2 * L₁.lyapunovBilinForm u.1 h.1 := by
  obtain ⟨D₁, hD₁, hD₁_eq⟩ := hL₁.exists_hasFDerivAt_lyapunovQuadratic u.1
  obtain ⟨D₂, hD₂, hD₂_eq⟩ := hL₂.exists_hasFDerivAt_lyapunovQuadratic u.2
  refine ⟨D₂.comp (ContinuousLinearMap.snd ℝ H₁ H₂) - D₁.comp (ContinuousLinearMap.fst ℝ H₁ H₂),
    (hD₂.comp u (ContinuousLinearMap.snd ℝ H₁ H₂).hasFDerivAt).sub
      (hD₁.comp u (ContinuousLinearMap.fst ℝ H₁ H₂).hasFDerivAt), fun h ↦ by simp [hD₁_eq, hD₂_eq]⟩

/-- Chain rule for `chetaevQuadratic` along a curve `y : ℝ → H₁ × H₂` with derivative `y'` within
`s` at `t`. -/
theorem IsHurwitzStable.hasDerivWithinAt_chetaevQuadratic_comp {L₁ : H₁ →L[ℝ] H₁}
    {L₂ : H₂ →L[ℝ] H₂} (hL₁ : L₁.IsHurwitzStable) (hL₂ : L₂.IsHurwitzStable)
    {y : ℝ → H₁ × H₂} {y' : H₁ × H₂} {s : Set ℝ} {t : ℝ} (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun τ ↦ chetaevQuadratic L₁ L₂ (y τ))
      (2 * L₂.lyapunovBilinForm (y t).2 y'.2 - 2 * L₁.lyapunovBilinForm (y t).1 y'.1) s t := by
  obtain ⟨D, hD, hD_eq⟩ := hL₁.exists_hasFDerivAt_chetaevQuadratic hL₂ (y t)
  simpa only [Function.comp_def, hD_eq] using hD.comp_hasDerivWithinAt t hy

/-- **Shifted linear growth identity for `chetaevQuadratic`**: along the shifted block operator
`(L₁ + μ • id).prodMap (-L₂ + μ • id)`, the directional derivative of `chetaevQuadratic L₁ L₂`
equals `2 * μ * chetaevQuadratic L₁ L₂ u + ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2`. -/
theorem IsHurwitzStable.chetaev_linear_deriv_eq {L₁ : H₁ →L[ℝ] H₁} {L₂ : H₂ →L[ℝ] H₂}
    (hL₁ : L₁.IsHurwitzStable) (hL₂ : L₂.IsHurwitzStable) (μ : ℝ) (u : H₁ × H₂) :
    2 * L₂.lyapunovBilinForm u.2 ((-L₂ + μ • ContinuousLinearMap.id ℝ H₂) u.2) -
      2 * L₁.lyapunovBilinForm u.1 ((L₁ + μ • ContinuousLinearMap.id ℝ H₁) u.1) =
    2 * μ * chetaevQuadratic L₁ L₂ u + ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := by
  have h1 : ((L₁ + μ • ContinuousLinearMap.id ℝ H₁) u.1) = L₁ u.1 + μ • u.1 := rfl
  have h2 : ((-L₂ + μ • ContinuousLinearMap.id ℝ H₂) u.2) = (-1 : ℝ) • L₂ u.2 + μ • u.2 := by simp
  rw [h1, h2, hL₁.lyapunovBilinForm_add_right, hL₂.lyapunovBilinForm_add_right,
    lyapunovBilinForm_smul_right, lyapunovBilinForm_smul_right, lyapunovBilinForm_smul_right,
    mul_add, mul_add]
  simp only [chetaevQuadratic_def, lyapunovQuadratic_def]
  linarith [hL₁.two_mul_lyapunovBilinForm_apply u.1, hL₂.two_mul_lyapunovBilinForm_apply u.2]

end ChetaevHurwitz

end ContinuousLinearMap

/-! ### 3. Poincaré–Lyapunov Nonlinear Equilibrium Instability -/

namespace ODE

section BlockChetaevInstability

private lemma not_isLyapunovStable_chetaev_block
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂] [Nontrivial H₂]
    {L₁ : H₁ →L[ℝ] H₁} {L₂ : H₂ →L[ℝ] H₂} {μ : ℝ} {g : H₁ × H₂ → H₁ × H₂}
    (hL₁ : L₁.IsHurwitzStable) (hL₂ : L₂.IsHurwitzStable) (hμ : 0 < μ)
    (hlip : ∃ U ∈ 𝓝 (0 : H₁ × H₂), ∃ K : ℝ≥0, LipschitzOnWith K g U)
    (hg0 : g 0 = 0)
    (hg' : HasFDerivAt g
      ((L₁ + μ • ContinuousLinearMap.id ℝ H₁).prodMap
        (-L₂ + μ • ContinuousLinearMap.id ℝ H₂)) 0) :
    ¬ IsLyapunovStable g 0 := by
  intro hstab
  let Aμ : (H₁ × H₂) →L[ℝ] (H₁ × H₂) :=
    (L₁ + μ • ContinuousLinearMap.id ℝ H₁).prodMap (-L₂ + μ • ContinuousLinearMap.id ℝ H₂)
  obtain ⟨C, hC, hW_up, hD_up⟩ := hL₁.exists_abs_chetaevQuadratic_le hL₂
  have hW_cont : Continuous (L₁.chetaevQuadratic L₂) :=
    (hL₂.continuous_lyapunovQuadratic.comp continuous_snd).sub
      (hL₁.continuous_lyapunovQuadratic.comp continuous_fst)
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hg'.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * C)))
  obtain ⟨U, hU, K, hK⟩ := hlip; obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (ρ / 2) (R / 2); have hε : 0 < ε := lt_min (half_pos hρ) (half_pos hR)
  have hε_ρ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hε_R : ε < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  obtain ⟨δ, hδ, hδ_stab⟩ := (isLyapunovStable_iff.mp hstab).2 ε hε
  obtain ⟨v₂, hv₂⟩ := exists_ne (0 : H₂)
  let e₂ : H₂ := ‖v₂‖⁻¹ • v₂
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂, norm_smul, (norm_pos_iff.mpr hv₂).ne']
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by simp [h0] at he₂_norm
  let s : ℝ := min (δ / 2) (ε / 2); have hs : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  let y₀ : H₁ × H₂ := (0, s • e₂)
  have hy₀_norm : ‖y₀‖ = s := by simp [y₀, Prod.norm_mk, norm_smul, he₂_norm, abs_of_pos hs, hs.le]
  obtain ⟨y, hy_sol, hy_ball⟩ := exists_globalForwardODESol_of_compact_trap isOpen_ball
    (fun z hz ↦ ⟨K, ball 0 R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz), hK.mono hR_sub⟩)
    (isCompact_closedBall 0 ε) (closedBall_subset_ball hε_R)
    (by rw [mem_closedBall_zero_iff, hy₀_norm]; exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT y hy t ht ↦ by
      have hlt := hδ_stab T hT y (by rw [hy.apply_zero]; exact hy.mono_domain (subset_univ _))
        (by rw [hy.apply_zero, sub_zero, hy₀_norm]
            exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      rw [mem_closedBall_zero_iff]; rw [sub_zero] at hlt; exact hlt.le)
  let W : ℝ → ℝ := fun t ↦ L₁.chetaevQuadratic L₂ (y t)
  let W' : ℝ → ℝ := fun t ↦
    2 * L₂.lyapunovBilinForm (y t).2 (g (y t)).2 - 2 * L₁.lyapunovBilinForm (y t).1 (g (y t)).1
  have hnegW_cont : ContinuousOn (fun t ↦ -W t) (Ici 0) :=
    (hW_cont.comp_continuousOn hy_sol.continuousOn).neg
  have hnegW_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ -W τ) (-W' t) (Ici t) t :=
    fun t ht ↦ (hL₁.hasDerivWithinAt_chetaevQuadratic_comp hL₂ (hy_sol.hasDerivWithinAt_Ici ht)).neg
  have hnegW_ineq : ∀ t ∈ Ici (0 : ℝ), -W' t ≤ -(-(2 * μ)) * (-W t) := fun t ht ↦ by
    set u : H₁ × H₂ := y t
    set rem : H₁ × H₂ := g u - Aμ u
    have hu_lt : dist u 0 < ρ := by
      rw [dist_zero_right]
      exact (mem_closedBall_zero_iff.mp (hy_ball t ht)).trans_lt hε_ρ
    have hrem_le : ‖rem‖ ≤ (1 / (4 * C)) * ‖u‖ := by
      simpa only [hg0, sub_zero, Aμ, rem] using hρ_ball hu_lt
    have hsplit : W' t =
        (2 * L₂.lyapunovBilinForm u.2 ((-L₂ + μ • ContinuousLinearMap.id ℝ H₂) u.2) -
          2 * L₁.lyapunovBilinForm u.1 ((L₁ + μ • ContinuousLinearMap.id ℝ H₁) u.1)) +
        (2 * L₂.lyapunovBilinForm u.2 rem.2 - 2 * L₁.lyapunovBilinForm u.1 rem.1) := by
      have hg_eq : g u = Aμ u + rem := by simp [rem]
      dsimp only [W', u]
      rw [hg_eq, Prod.snd_add, Prod.fst_add, hL₂.lyapunovBilinForm_add_right,
        hL₁.lyapunovBilinForm_add_right]
      change 2 * (L₂.lyapunovBilinForm u.2 ((-L₂ + μ • ContinuousLinearMap.id ℝ H₂) u.2) +
          L₂.lyapunovBilinForm u.2 rem.2) -
        2 * (L₁.lyapunovBilinForm u.1 ((L₁ + μ • ContinuousLinearMap.id ℝ H₁) u.1) +
          L₁.lyapunovBilinForm u.1 rem.1) = _
      ring
    rw [hL₁.chetaev_linear_deriv_eq hL₂ μ u] at hsplit
    have hpert : |2 * L₂.lyapunovBilinForm u.2 rem.2 - 2 * L₁.lyapunovBilinForm u.1 rem.1| ≤
        (1 / 2 : ℝ) * ‖u‖ ^ 2 := calc
      |2 * L₂.lyapunovBilinForm u.2 rem.2 - 2 * L₁.lyapunovBilinForm u.1 rem.1|
          ≤ 2 * C * ‖u‖ * ‖rem‖ := hD_up u rem
      _ ≤ 2 * C * ‖u‖ * ((1 / (4 * C)) * ‖u‖) :=
          mul_le_mul_of_nonneg_left hrem_le (by positivity)
      _ = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by field_simp [hC.ne']; ring
    have hnorm_sq : ‖u‖ ^ 2 ≤ ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := by
      change (max ‖u.1‖ ‖u.2‖) ^ 2 ≤ ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2
      rcases max_cases ‖u.1‖ ‖u.2‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;>
        nlinarith [sq_nonneg ‖u.1‖, sq_nonneg ‖u.2‖]
    have hpert_lo := (abs_le.mp hpert).1
    have hWu : W t = L₁.chetaevQuadratic L₂ u := rfl
    rw [hWu, show -(-(2 * μ)) * -L₁.chetaevQuadratic L₂ u = -(2 * μ * L₁.chetaevQuadratic L₂ u) by
      ring]
    linarith [sq_nonneg ‖u‖]
  have hW0_pos : 0 < W 0 := by
    dsimp only [W]
    rw [hy_sol.apply_zero, show y₀ = s • ((0, e₂) : H₁ × H₂) by simp [y₀],
      ContinuousLinearMap.chetaevQuadratic_smul]
    exact mul_pos (sq_pos_of_pos hs) (hL₂.chetaevQuadratic_inr_pos L₁ he₂_ne)
  let T : ℝ := (C * ε ^ 2 / W 0) / (2 * μ)
  have hT : 0 ≤ T := by positivity
  have hgron := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hnegW_cont hnegW_deriv
    hnegW_ineq hT
  rw [sub_zero, neg_mul (2 * μ), neg_neg] at hgron
  have hWT_up : W T ≤ C * ε ^ 2 :=
    ((le_abs_self (W T)).trans (hW_up (y T))).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp (hy_ball T hT)) 2) hC.le)
  have hlow : W 0 + C * ε ^ 2 ≤ W 0 * Real.exp (2 * μ * T) := by
    have hlin_eq : W 0 + C * ε ^ 2 = W 0 * (2 * μ * T + 1) := by
      dsimp [T]; field_simp [hW0_pos.ne', hμ.ne']; ring
    rw [hlin_eq]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * μ * T)) hW0_pos.le
  linarith

end BlockChetaevInstability

section PoincareLyapunovInstability

private lemma isLyapunovStable_translate_zero_of {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {x₀ : E} (hf : IsLyapunovStable f x₀) :
    IsLyapunovStable (fun u ↦ f (u + x₀)) 0 := by
  refine isLyapunovStable_iff.mpr ⟨by simpa using hf.apply_eq_zero, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδs⟩ := (isLyapunovStable_iff.mp hf).2 ε hε
  refine ⟨δ, hδ, fun T hT y hy hinit t ht ↦ ?_⟩
  have hx : IsLocalForwardODESol f univ (y 0 + x₀) T (fun s ↦ y s + x₀) :=
    isLocalForwardODESol_iff.mpr
      ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hy.hasDerivWithinAt hs).add_const x₀⟩
  simpa only [add_sub_cancel_right, sub_zero] using
    hδs T hT (fun s ↦ y s + x₀) hx (by simpa using hinit) t ht

private lemma exists_shifted_hurwitz_block_conj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (heig : ∃ z : ℂ, aeval z (LinearMap.charpoly A.toLinearMap) = 0 ∧ 0 < z.re) :
    ∃ (k m : ℕ) (μ : ℝ)
      (L₁ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
      (L₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
      (Φ : E ≃L[ℝ] (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))),
      0 < m ∧ 0 < μ ∧ L₁.IsHurwitzStable ∧ L₂.IsHurwitzStable ∧
      (Φ : E →L[ℝ] _).comp (A.comp (Φ.symm : _ →L[ℝ] E)) =
        (L₁ + μ • ContinuousLinearMap.id ℝ _).prodMap (-L₂ + μ • ContinuousLinearMap.id ℝ _) := by
  obtain ⟨z, hz_char, hz_re⟩ := heig
  let d : ℕ := Module.finrank ℝ E; let b := Module.finBasis ℝ E
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b b A.toLinearMap
  rw [← LinearMap.charpoly_toMatrix A.toLinearMap b] at hz_char
  obtain ⟨μ, hμ, hM'_hyp, hz₀_root, hz₀_re⟩ :=
    Matrix.exists_mem_Ioo_isSpectrallyHyperbolic_sub_smul_one hz_char hz_re
  obtain ⟨k, e, P, B₁, B₂, _, hP_det, hblock, hB₁, hB₂⟩ :=
    hM'_hyp.exists_blockDiagonal_similarity
  have hk_lt : 0 < d - k := by
    have hchar_eq : (M - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).charpoly =
        B₁.charpoly * B₂.charpoly := by
      have hsim : (P⁻¹ * (M - μ • (1 : Matrix (Fin d) (Fin d) ℝ)) * P).charpoly =
          (M - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).charpoly := by
        rw [Matrix.charpoly_mul_comm (P⁻¹ * _) P, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det), Matrix.one_mul]
      rw [← hsim, hblock, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
    rw [hchar_eq, map_mul, mul_eq_zero] at hz₀_root
    rcases hz₀_root with h1 | h2
    · exact False.elim ((Matrix.isHurwitzStable_iff.mp hB₁ _ h1).not_gt hz₀_re)
    · by_contra h0
      have hdeg : B₂.charpoly.natDegree = 0 := (Matrix.charpoly_natDegree_eq_dim B₂).trans
        (by rw [Fintype.card_fin, Nat.eq_zero_of_not_pos h0])
      rw [Polynomial.eq_one_of_monic_natDegree_zero B₂.charpoly_monic hdeg, map_one] at h2
      exact one_ne_zero h2
  let H₁ := EuclideanSpace ℝ (Fin k); let H₂ := EuclideanSpace ℝ (Fin (d - k))
  let L₁ : H₁ →L[ℝ] H₁ := Matrix.toEuclideanCLM (𝕜 := ℝ) B₁
  let L₂ : H₂ →L[ℝ] H₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) (-B₂)
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
  let φ₂ : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := P⁻¹.mulVecLin, invFun := P.mulVecLin
      map_add' := map_add P⁻¹.mulVecLin, map_smul' := map_smul P⁻¹.mulVecLin
      left_inv := fun v ↦ by
        change P *ᵥ (P⁻¹ *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change P⁻¹ *ᵥ (P *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mulVec] }
  let φ₃ : (Fin d → ℝ) ≃ₗ[ℝ] ((Fin k → ℝ) × (Fin (d - k) → ℝ)) :=
    { toFun := fun v ↦ (fun i ↦ v (e.symm (Sum.inl i)), fun j ↦ v (e.symm (Sum.inr j)))
      invFun := fun p idx ↦ Sum.elim p.1 p.2 (e idx)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun idx ↦ by
        dsimp only
        rcases h : e idx with i | j <;>
          simp only [Sum.elim_inl, Sum.elim_inr] <;> rw [← h, e.symm_apply_apply]
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) }
  let φ₄ : ((Fin k → ℝ) × (Fin (d - k) → ℝ)) ≃ₗ[ℝ] (H₁ × H₂) :=
    (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.prodCongr
      (WithLp.linearEquiv 2 ℝ (Fin (d - k) → ℝ)).symm
  let Φ : E ≃L[ℝ] (H₁ × H₂) := (((b.equivFun.trans φ₂).trans φ₃).trans φ₄).toContinuousLinearEquiv
  refine ⟨k, d - k, μ, L₁, L₂, Φ, hk_lt, hμ.1,
    (Matrix.isHurwitzStable_toEuclideanCLM_iff B₁).mpr hB₁,
    (Matrix.isHurwitzStable_toEuclideanCLM_iff (-B₂)).mpr hB₂,
    ContinuousLinearMap.ext fun ⟨u₁, u₂⟩ ↦ ?_⟩
  let w : Fin d → ℝ := fun idx ↦ Sum.elim u₁.ofLp u₂.ofLp (e idx)
  have hA_repr : b.equivFun (A (Φ.symm (u₁, u₂))) = M *ᵥ (P *ᵥ w) := by
    have hrepr := LinearMap.toMatrix_mulVec_repr b b A.toLinearMap (b.equivFun.symm (P *ᵥ w))
    change M *ᵥ b.equivFun (b.equivFun.symm (P *ᵥ w)) =
      b.equivFun (A (b.equivFun.symm (P *ᵥ w))) at hrepr
    rwa [b.equivFun.apply_symm_apply, eq_comm] at hrepr
  have hPMP : P⁻¹ * M * P =
      (Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm +
        μ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.nonsing_inv_mul P hP_unit] at hblock
    exact eq_add_of_sub_eq hblock
  have hφ₂_eq : P⁻¹ *ᵥ (M *ᵥ (P *ᵥ w)) =
      ((Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm) *ᵥ w + μ • w := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPMP, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hblock_apply (s : Fin k ⊕ Fin (d - k)) :
      (((Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm) *ᵥ w) (e.symm s) =
        ∑ t : Fin k ⊕ Fin (d - k),
          (Matrix.fromBlocks B₁ 0 0 B₂) s t * Sum.elim u₁.ofLp u₂.ofLp t := by
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, e.apply_symm_apply, w]
    exact e.sum_comp fun t ↦ (Matrix.fromBlocks B₁ 0 0 B₂) s t * Sum.elim u₁.ofLp u₂.ofLp t
  have hval : Φ (A (Φ.symm (u₁, u₂))) = φ₄ (φ₃ (P⁻¹ *ᵥ (M *ᵥ (P *ᵥ w)))) := by
    change φ₄ (φ₃ (P⁻¹ *ᵥ b.equivFun (A (Φ.symm (u₁, u₂))))) = _; rw [hA_repr]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hval, hφ₂_eq]
  apply Prod.ext <;> apply WithLp.ofLp_injective 2
  · ext i; change (((Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm) *ᵥ w + μ • w)
      (e.symm (Sum.inl i)) = L₁ u₁ i + μ * u₁ i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hblock_apply (Sum.inl i), Fintype.sum_sum_type,
      show L₁ u₁ i = ∑ i', B₁ i i' * u₁ i' from Matrix.toEuclideanCLM_apply_apply B₁ u₁ i]
    simp [w]
  · ext j; change (((Matrix.fromBlocks B₁ 0 0 B₂).reindex e.symm e.symm) *ᵥ w + μ • w)
      (e.symm (Sum.inr j)) = -(L₂ u₂ j) + μ * u₂ j
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hblock_apply (Sum.inr j), Fintype.sum_sum_type,
      show L₂ u₂ j = ∑ j', (-B₂) j j' * u₂ j' from Matrix.toEuclideanCLM_apply_apply (-B₂) u₂ j]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
      neg_neg, w, e.apply_symm_apply, Sum.elim_inr]; rfl

/-- **Poincaré–Lyapunov nonlinear equilibrium instability theorem (locally Lipschitz form)**:
on any finite-dimensional real normed space `E`, if `f x₀ = 0`, `f` is Lipschitz on a neighborhood
of `x₀`, `HasFDerivAt f A x₀`, and the characteristic polynomial of `A` has a complex root `z` with
`0 < z.re`, then `x₀` is not Lyapunov stable for `f`. -/
theorem not_isLyapunovStable_of_locallyLipschitz_exists_pos_re
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀)
    (heig : ∃ z : ℂ, aeval z (LinearMap.charpoly A.toLinearMap) = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ := by
  intro hstab
  obtain ⟨k, m, μ, L₁, L₂, Φ, hm_pos, hμ_pos, hL₁, hL₂, hΦ_conj⟩ :=
    exists_shifted_hurwitz_block_conj A heig
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩; infer_instance
  let H₁ := EuclideanSpace ℝ (Fin k); let H₂ := EuclideanSpace ℝ (Fin m)
  let f₀ : E → E := fun y ↦ f (y + x₀)
  let g : H₁ × H₂ → H₁ × H₂ := fun u ↦ Φ (f₀ (Φ.symm u))
  have hg0 : g 0 = 0 := by simp [g, f₀, hf0]
  have hg' : HasFDerivAt g
      ((L₁ + μ • ContinuousLinearMap.id ℝ H₁).prodMap
        (-L₂ + μ • ContinuousLinearMap.id ℝ H₂)) 0 := by
    rw [← hΦ_conj]
    have hf_at : HasFDerivAt f A ((0 : E) + x₀) := by simpa using hfderiv
    have hf₀' : HasFDerivAt f₀ A (Φ.symm 0) := by
      rw [map_zero, show A = A.comp (ContinuousLinearMap.id ℝ E) by simp]
      exact hf_at.comp (0 : E) ((hasFDerivAt_id (0 : E)).add_const x₀)
    exact (Φ : E →L[ℝ] (H₁ × H₂)).hasFDerivAt.comp (0 : H₁ × H₂)
      (hf₀'.comp (0 : H₁ × H₂) (Φ.symm : (H₁ × H₂) →L[ℝ] E).hasFDerivAt)
  have hglip : ∃ V ∈ 𝓝 (0 : H₁ × H₂), ∃ K : ℝ≥0, LipschitzOnWith K g V := by
    obtain ⟨U, hU, K, hK⟩ := hlip
    refine ⟨(fun u : H₁ × H₂ ↦ Φ.symm u + x₀) ⁻¹' U,
      (Φ.symm.continuous.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU),
      ‖(Φ : E →L[ℝ] (H₁ × H₂))‖₊ * (K * ‖(Φ.symm : (H₁ × H₂) →L[ℝ] E)‖₊),
      Φ.lipschitzWith.comp_lipschitzOnWith (hK.comp
        (((isometry_add_right x₀).lipschitzWith.comp Φ.symm.lipschitzWith).weaken
          (by simp)).lipschitzOnWith (Set.mapsTo_preimage _ _))⟩
  exact not_isLyapunovStable_chetaev_block hL₁ hL₂ hμ_pos hglip hg0 hg' <| by
    simpa only [g, map_zero] using
      (isLyapunovStable_conj_iff Φ f₀ 0).mpr (isLyapunovStable_translate_zero_of hstab)

/-- **Poincaré–Lyapunov nonlinear equilibrium instability theorem (`ContDiffAt` form)**:
on any finite-dimensional real normed space `E`, if `ContDiffAt ℝ 1 f x₀`, `f x₀ = 0`,
`HasFDerivAt f A x₀`, and the characteristic polynomial of `A` has a complex root `z` with
`0 < z.re`, then `¬ ODE.IsLyapunovStable f x₀`. -/
theorem not_isLyapunovStable_of_contDiffAt_exists_pos_re
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf_c1 : ContDiffAt ℝ 1 f x₀) (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀)
    (heig : ∃ z : ℂ, aeval z (LinearMap.charpoly A.toLinearMap) = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ :=
  let ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  not_isLyapunovStable_of_locallyLipschitz_exists_pos_re ⟨U, hU, K, hK⟩ hf0 hfderiv heig

/-- **Poincaré–Lyapunov nonlinear equilibrium instability theorem (`ContDiffOn` form)**:
on any finite-dimensional real normed space `E`, if `U ∈ 𝓝 x₀`, `ContDiffOn ℝ 1 f U`, `f x₀ = 0`,
`HasFDerivAt f A x₀`, and `∃ z : ℂ, aeval z (LinearMap.charpoly A.toLinearMap) = 0 ∧ 0 < z.re`,
then `¬ ODE.IsLyapunovStable f x₀`. -/
theorem not_isLyapunovStable_of_contDiffOn_exists_pos_re
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {U : Set E} {A : E →L[ℝ] E}
    (hU : U ∈ 𝓝 x₀) (hf_c1 : ContDiffOn ℝ 1 f U)
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀)
    (heig : ∃ z : ℂ, aeval z (LinearMap.charpoly A.toLinearMap) = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ :=
  not_isLyapunovStable_of_contDiffAt_exists_pos_re (hf_c1.contDiffAt hU) hf0 hfderiv heig

/-- **Matrix-Jacobian Poincaré–Lyapunov nonlinear instability theorem on `ι → ℝ`**:
if `ContDiffAt ℝ 1 f x₀`, `f x₀ = 0`, `HasFDerivAt f (Matrix.toLin' J).toContinuousLinearMap x₀`,
and `J.charpoly` has a complex root `z` with `0 < z.re`, then `¬ ODE.IsLyapunovStable f x₀`. -/
theorem not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_re
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf_c1 : ContDiffAt ℝ 1 f x₀) (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (Matrix.toLin' J).toContinuousLinearMap x₀)
    (heig : ∃ z : ℂ, aeval z J.charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ := by
  refine not_isLyapunovStable_of_contDiffAt_exists_pos_re hf_c1 hf0 hfderiv ?_
  rwa [show LinearMap.charpoly ((Matrix.toLin' J).toContinuousLinearMap).toLinearMap = J.charpoly
    from Matrix.charpoly_toContinuousLinearMap_mulVecLin J]

/-- **`3 × 3` Routh–Hurwitz nonlinear equilibrium instability theorem**:
for `f : (Fin 3 → ℝ) → (Fin 3 → ℝ)` with `ContDiffAt ℝ 1 f x₀`, `f x₀ = 0`, and Jacobian matrix
`J : Matrix (Fin 3) (Fin 3) ℝ` at `x₀`, if `J.det < 0` and
`-J.trace * J.principalMinorSum 2 < -J.det`, then `¬ ODE.IsLyapunovStable f x₀`. -/
theorem not_isLyapunovStable_fin_three_of_routhHurwitz_lt
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hf_c1 : ContDiffAt ℝ 1 f x₀) (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (Matrix.toLin' J).toContinuousLinearMap x₀)
    (hdet : J.det < 0) (hrouth : -J.trace * J.principalMinorSum 2 < -J.det) :
    ¬ IsLyapunovStable f x₀ :=
  not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_re hf_c1 hf0 hfderiv
    (Matrix.exists_pos_re_eigenvalue_fin_three_of_routhHurwitz_lt hdet hrouth)

/-- **`3 × 3` positive-determinant nonlinear equilibrium instability theorem**:
for `f : (Fin 3 → ℝ) → (Fin 3 → ℝ)` with `ContDiffAt ℝ 1 f x₀`, `f x₀ = 0`, and Jacobian matrix
`J : Matrix (Fin 3) (Fin 3) ℝ` at `x₀`, if `0 < J.det`, then `¬ ODE.IsLyapunovStable f x₀`. -/
theorem not_isLyapunovStable_fin_three_of_det_pos
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hf_c1 : ContDiffAt ℝ 1 f x₀) (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (Matrix.toLin' J).toContinuousLinearMap x₀)
    (hdet : 0 < J.det) :
    ¬ IsLyapunovStable f x₀ := by
  obtain ⟨r, hr_pos, hr_eval⟩ := Matrix.exists_pos_real_eigenvalue_fin_three_of_det_pos hdet
  refine not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_re hf_c1 hf0 hfderiv
    ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
  have hcast : aeval (algebraMap ℝ ℂ r) J.charpoly = algebraMap ℝ ℂ (J.charpoly.eval r) := by
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id]
  change aeval (algebraMap ℝ ℂ r) J.charpoly = 0
  rw [hcast, hr_eval, map_zero]

end PoincareLyapunovInstability

/-! ### 4. Nontrivial `3 × 3` Spiral-Saddle and Hopf-Boundary Sharpness Witnesses -/

section Witnesses

/-- Concrete `3 × 3` real spiral-saddle Jacobian matrix `[[0, -1, 1], [1, 0, 0], [0, -2, -1]]`
with `-trace = 1 > 0`, `principalMinorSum 2 = 1 > 0`, `-det = 3 > 0`, and `1 * 1 < 3`. -/
@[expose] def spiralSaddleJacobian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => -1 | 0, 2 => 1 | 1, 0 => 1 | 2, 1 => -2 | 2, 2 => -1 | _, _ => 0

theorem spiralSaddleJacobian_def :
    spiralSaddleJacobian = Matrix.of fun i j ↦ match i, j with
      | 0, 1 => -1 | 0, 2 => 1 | 1, 0 => 1 | 2, 1 => -2 | 2, 2 => -1 | _, _ => 0 := rfl

@[simp, grind =] theorem spiralSaddleJacobian_trace : spiralSaddleJacobian.trace = -1 := by
  rw [Matrix.trace_fin_three]; norm_num [spiralSaddleJacobian]

@[simp, grind =] theorem spiralSaddleJacobian_principalMinorSum_two :
    spiralSaddleJacobian.principalMinorSum 2 = 1 := by
  rw [Matrix.principalMinorSum_two_fin_three]; norm_num [spiralSaddleJacobian]

@[simp, grind =] theorem spiralSaddleJacobian_det : spiralSaddleJacobian.det = -3 := by
  rw [Matrix.det_fin_three]; norm_num [spiralSaddleJacobian]

/-- Concrete nonlinear `3 × 3` cubic-damped spiral-saddle vector field on `Fin 3 → ℝ`:
`(x₀, x₁, x₂) ↦ (-x₁ + x₂ - x₀ ^ 3, x₀ - x₁ ^ 3, -2 * x₁ - x₂ - x₂ ^ 3)`. -/
@[expose] def spiralSaddleSystem (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with
    | 0 => -x 1 + x 2 - x 0 ^ 3 | 1 => x 0 - x 1 ^ 3 | 2 => -2 * x 1 - x 2 - x 2 ^ 3

theorem spiralSaddleSystem_def (x : Fin 3 → ℝ) :
    spiralSaddleSystem x = fun i ↦ match i with
      | 0 => -x 1 + x 2 - x 0 ^ 3 | 1 => x 0 - x 1 ^ 3 | 2 => -2 * x 1 - x 2 - x 2 ^ 3 := rfl

@[simp, grind =] theorem spiralSaddleSystem_zero : spiralSaddleSystem 0 = 0 := by
  ext i; fin_cases i <;> simp [spiralSaddleSystem]

private lemma hasFDerivAt_proj_zero (k : Fin 3) :
    HasFDerivAt (fun x : Fin 3 → ℝ ↦ x k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) 0 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt (x := 0)

/-- **Active `3 × 3` nonlinear spiral-saddle instability witness**: `ODE.spiralSaddleSystem` is
smooth, vanishes at `0`, and has Jacobian `ODE.spiralSaddleJacobian` at `0` with all three cubic
Routh–Hurwitz sign invariants strictly positive (`-trace = 1 > 0`, `principalMinorSum 2 = 1 > 0`,
`-det = 3 > 0`) and strict anti-Hurwitz inequality `(-trace) * principalMinorSum 2 < -det`, so `0`
is not Lyapunov stable despite the cubic damping in all three coordinates. -/
theorem not_isLyapunovStable_spiralSaddleSystem_witness :
    0 < -spiralSaddleJacobian.trace ∧ 0 < spiralSaddleJacobian.principalMinorSum 2 ∧
    0 < -spiralSaddleJacobian.det ∧
    -spiralSaddleJacobian.trace * spiralSaddleJacobian.principalMinorSum 2 <
      -spiralSaddleJacobian.det ∧
    ContDiff ℝ ⊤ spiralSaddleSystem ∧
    HasFDerivAt spiralSaddleSystem (Matrix.toLin' spiralSaddleJacobian).toContinuousLinearMap 0 ∧
    ¬ IsLyapunovStable spiralSaddleSystem 0 := by
  have hsmooth : ContDiff ℝ ⊤ spiralSaddleSystem := by
    rw [contDiff_pi]; intro i; fin_cases i <;> simp only [spiralSaddleSystem, Fin.isValue] <;>
      fun_prop
  have hfderiv : HasFDerivAt spiralSaddleSystem
      (Matrix.toLin' spiralSaddleJacobian).toContinuousLinearMap 0 := by
    rw [hasFDerivAt_pi']; intro i
    have hc3 (k : Fin 3) :
        HasFDerivAt (fun x : Fin 3 → ℝ ↦ x k ^ 3) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
      convert ((hasFDerivAt_proj_zero k).fun_mul (hasFDerivAt_proj_zero k)).fun_mul
        (hasFDerivAt_proj_zero k) using 1
      · ext x; ring
      · ext v; simp
    fin_cases i
    · refine (((hasFDerivAt_proj_zero 1).fun_neg.fun_add (hasFDerivAt_proj_zero 2)).fun_sub
        (hc3 0)).congr_fderiv (by
          ext v; simp [spiralSaddleJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    · refine ((hasFDerivAt_proj_zero 0).fun_sub (hc3 1)).congr_fderiv (by
        ext v; simp [spiralSaddleJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    · refine ((((hasFDerivAt_proj_zero 1).const_mul (-2 : ℝ)).fun_sub
        (hasFDerivAt_proj_zero 2)).fun_sub (hc3 2)).congr_fderiv (by
          ext v; simp [spiralSaddleJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)
  refine ⟨by simp, by simp, by simp, by simp, hsmooth, hfderiv,
    not_isLyapunovStable_fin_three_of_routhHurwitz_lt
      (hsmooth.of_le le_top).contDiffAt spiralSaddleSystem_zero hfderiv (by simp) (by simp)⟩

/-- Concrete `3 × 3` Hopf-boundary Jacobian matrix `[[0, -1, 0], [1, 0, 0], [0, 0, -1]]` with
eigenvalues `±i, -1` and Routh–Hurwitz invariants `a₂ = 1`, `a₁ = 1`, `a₀ = 1` (`a₂ * a₁ = a₀`). -/
@[expose] def hopfBoundaryJacobian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => 1 | 2, 2 => -1 | _, _ => 0

theorem hopfBoundaryJacobian_def :
    hopfBoundaryJacobian =
      Matrix.of fun i j ↦ match i, j with | 0, 1 => -1 | 1, 0 => 1 | 2, 2 => -1 | _, _ => 0 := rfl

@[simp, grind =] theorem hopfBoundaryJacobian_trace : hopfBoundaryJacobian.trace = -1 := by
  rw [Matrix.trace_fin_three]; norm_num [hopfBoundaryJacobian]

@[simp, grind =] theorem hopfBoundaryJacobian_principalMinorSum_two :
    hopfBoundaryJacobian.principalMinorSum 2 = 1 := by
  rw [Matrix.principalMinorSum_two_fin_three]; norm_num [hopfBoundaryJacobian]

@[simp, grind =] theorem hopfBoundaryJacobian_det : hopfBoundaryJacobian.det = -1 := by
  rw [Matrix.det_fin_three]; norm_num [hopfBoundaryJacobian]

/-- Concrete nonlinear `3 × 3` Hopf-boundary vector field on `Fin 3 → ℝ`:
`x' = -y - x * (x ^ 2 + y ^ 2)`, `y' = x - y * (x ^ 2 + y ^ 2)`, `z' = -z`. -/
@[expose] def hopfBoundarySystem (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with
    | 0 => -u 1 - u 0 * (u 0 ^ 2 + u 1 ^ 2) | 1 => u 0 - u 1 * (u 0 ^ 2 + u 1 ^ 2) | 2 => -u 2

theorem hopfBoundarySystem_def (u : Fin 3 → ℝ) :
    hopfBoundarySystem u = fun i ↦ match i with
      | 0 => -u 1 - u 0 * (u 0 ^ 2 + u 1 ^ 2)
      | 1 => u 0 - u 1 * (u 0 ^ 2 + u 1 ^ 2) | 2 => -u 2 := rfl

@[simp, grind =] theorem hopfBoundarySystem_zero : hopfBoundarySystem 0 = 0 := by
  ext i; fin_cases i <;> simp [hopfBoundarySystem]

private lemma hasDerivWithinAt_coord_sq {u : ℝ → Fin 3 → ℝ} {d : Fin 3 → ℝ} {s : ℝ}
    (hd : HasDerivWithinAt u d (Ici s) s) (i : Fin 3) :
    HasDerivWithinAt (fun τ ↦ u τ i ^ 2) (2 * u s i * d i) (Ici s) s := by
  have hi : HasDerivWithinAt (fun τ ↦ u τ i) (d i) (Ici s) s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
      s hd
  simpa only [sq] using (hi.fun_mul hi).congr_deriv (by ring)

/-- **Hopf-boundary sharpness witness**: for `ODE.hopfBoundarySystem`
(`x' = -y - x(x² + y²)`, `y' = x - y(x² + y²)`, `z' = -z`), the Jacobian `ODE.hopfBoundaryJacobian`
at `0` sits on the exact Routh–Hurwitz boundary
`(-trace) * principalMinorSum 2 = 1 = -det` (so the strict Hurwitz inequality `a₂ * a₁ > a₀` fails
and `¬ hopfBoundaryJacobian.IsHurwitzStable`), yet `0` is Lyapunov stable. -/
theorem isLyapunovStable_hopfBoundarySystem_sharpness_witness :
    -hopfBoundaryJacobian.trace = 1 ∧ hopfBoundaryJacobian.principalMinorSum 2 = 1 ∧
    -hopfBoundaryJacobian.det = 1 ∧
    -hopfBoundaryJacobian.trace * hopfBoundaryJacobian.principalMinorSum 2 =
      -hopfBoundaryJacobian.det ∧
    ¬ (-hopfBoundaryJacobian.det <
        -hopfBoundaryJacobian.trace * hopfBoundaryJacobian.principalMinorSum 2) ∧
    ¬ hopfBoundaryJacobian.IsHurwitzStable ∧ ContDiff ℝ ⊤ hopfBoundarySystem ∧
    HasFDerivAt hopfBoundarySystem (Matrix.toLin' hopfBoundaryJacobian).toContinuousLinearMap 0 ∧
    IsLyapunovStable hopfBoundarySystem 0 := by
  have hsmooth : ContDiff ℝ ⊤ hopfBoundarySystem := by
    rw [contDiff_pi]; intro i; fin_cases i <;> simp only [hopfBoundarySystem, Fin.isValue] <;>
      fun_prop
  have hfderiv : HasFDerivAt hopfBoundarySystem
      (Matrix.toLin' hopfBoundaryJacobian).toContinuousLinearMap 0 := by
    rw [hasFDerivAt_pi']; intro i
    have hrad : HasFDerivAt (fun u : Fin 3 → ℝ ↦ u 0 ^ 2 + u 1 ^ 2)
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
      convert ((hasFDerivAt_proj_zero 0).fun_mul (hasFDerivAt_proj_zero 0)).fun_add
        ((hasFDerivAt_proj_zero 1).fun_mul (hasFDerivAt_proj_zero 1)) using 1
      · ext u; simp [sq]
      · ext v; simp
    have hcub (k : Fin 3) :
        HasFDerivAt (fun u : Fin 3 → ℝ ↦ u k * (u 0 ^ 2 + u 1 ^ 2)) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 :=
      ((hasFDerivAt_proj_zero k).fun_mul hrad).congr_fderiv (by ext v; simp)
    fin_cases i
    · refine ((hasFDerivAt_proj_zero 1).fun_neg.fun_sub (hcub 0)).congr_fderiv ?_
      ext v; simp [hopfBoundaryJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · refine ((hasFDerivAt_proj_zero 0).fun_sub (hcub 1)).congr_fderiv ?_
      ext v; simp [hopfBoundaryJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · refine (hasFDerivAt_proj_zero 2).fun_neg.congr_fderiv ?_
      ext v; simp [hopfBoundaryJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hnot_hurwitz : ¬ hopfBoundaryJacobian.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_three_iff_charpoly]; simp
  refine ⟨by simp, by simp, by simp, by simp, by simp, hnot_hurwitz, hsmooth, hfderiv,
    isLyapunovStable_iff.mpr
      ⟨hopfBoundarySystem_zero, fun ε hε ↦ ⟨ε / 2, half_pos hε, fun T _ u hu h0 t ht ↦ ?_⟩⟩⟩
  let V : (Fin 3 → ℝ) → ℝ := fun v ↦ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  have hV_low : ∀ v : Fin 3 → ℝ, ‖v‖ ^ 2 ≤ V v := fun v ↦ by
    have hnorm : ‖v‖ ≤ Real.sqrt (V v) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      fun i ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt
        fin_cases i <;> dsimp [V] <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    exact (pow_le_pow_left₀ (norm_nonneg v) hnorm 2).trans_eq
      (Real.sq_sqrt (by dsimp [V]; positivity))
  have hV_up : ∀ v : Fin 3 → ℝ, V v ≤ 3 * ‖v‖ ^ 2 := fun v ↦ by
    have hb (i : Fin 3) : v i ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
    dsimp [V]; linarith [hb 0, hb 1, hb 2]
  have hVu_cont : ContinuousOn (fun s ↦ V (u s)) (Icc 0 T) :=
    (show Continuous V by dsimp [V]; fun_prop).comp_continuousOn hu.continuousOn
  have hVu_le : V (u t) ≤ V (u 0) := by
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hVu_cont
      (V' := fun s ↦ -2 * (u s 0 ^ 2 + u s 1 ^ 2) ^ 2 - 2 * u s 2 ^ 2)
      (fun s hs ↦ by
        have hd := hu.hasDerivWithinAt_Ici hs
        refine (((hasDerivWithinAt_coord_sq hd 0).fun_add
          (hasDerivWithinAt_coord_sq hd 1)).fun_add
          (hasDerivWithinAt_coord_sq hd 2)).congr_deriv ?_
        simp only [hopfBoundarySystem]; ring)
      (fun s _ ↦ by simp; nlinarith [sq_nonneg (u s 0 ^ 2 + u s 1 ^ 2), sq_nonneg (u s 2)]) ht
    simpa using hle
  rw [sub_zero] at h0 ⊢
  have hsq_lt : ‖u t‖ ^ 2 < ε ^ 2 := by
    have h0_sq : ‖u 0‖ ^ 2 < (ε / 2) ^ 2 := pow_lt_pow_left₀ h0 (norm_nonneg _) two_ne_zero
    calc ‖u t‖ ^ 2 ≤ V (u t) := hV_low (u t)
      _ ≤ V (u 0) := hVu_le
      _ ≤ 3 * ‖u 0‖ ^ 2 := hV_up (u 0)
      _ < 3 * (ε / 2) ^ 2 := mul_lt_mul_of_pos_left h0_sq (by norm_num)
      _ < ε ^ 2 := by nlinarith [sq_pos_of_pos hε]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

end Witnesses

end ODE

end
