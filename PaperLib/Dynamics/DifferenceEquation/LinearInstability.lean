module

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.DiscreteStability.Basic

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.Complex.Polynomial.ImaginaryAxis

/-!
# Nonlinear Discrete-Time Lyapunov First Instability

This module proves the general finite-dimensional **Discrete-Time Lyapunov First Instability
Theorem** under standard Lean axioms, without requiring spectral hyperbolicity (allowing neutral
eigenvalues on the unit circle `‖z‖ = 1` alongside unstable eigenvalues `1 < ‖z₀‖`):

1. **Modulus-circle coprime polynomial factorization**:
   - `Irreducible.norm_eq_of_aeval_eq_zero`: all complex roots of an irreducible real polynomial
     have equal modulus.
   - `Polynomial.exists_coprime_mul_eq_of_norm_ne`: any real polynomial `p : ℝ[X]` without complex
     roots of modulus `ρ` splits into coprime factors `p = p₁ * p₂` whose complex roots satisfy
     `‖z‖ < ρ` and `ρ < ‖z‖`, respectively.
2. **Planar `2 × 2` Jury violation root criterion**:
   - `Matrix.exists_norm_gt_one_fin_two_iff` and
     `Matrix.exists_norm_gt_one_of_fin_two_of_violation`:
     characterizing the existence of a complex characteristic root `z` with `1 < ‖z‖` for
     `M : Matrix (Fin 2) (Fin 2) ℝ` by
     `1 - M.trace + M.det < 0 ∨ 1 + M.trace + M.det < 0 ∨ 1 < |M.det|`.
3. **Discrete-Time Lyapunov First Instability (`Dynamics`)**:
   - Choosing an unpopulated modulus circle `ρ ∈ (1, ‖z₀‖)` for `L.toLinearMap.charpoly`, Bézout +
     Cayley–Hamilton primary decomposition splits `E = E₁ ⊕ E₂` into complementary `L`-invariant
     subspaces on which `ρ⁻¹ • L` acts by a Schur-stable block `N₁` and an invertible block `N₂`
     with `(N₂⁻¹).IsSchurStable` and `0 < dim E₂`.
   - Using Stein series `P₁ = steinSeries N₁ 1` and `P₂ = steinSeries (N₂⁻¹) 1`, the Chetaev
     quadratic cone functional `W(u, w) = w ⬝ᵥ P₂ *ᵥ w - u ⬝ᵥ P₁ *ᵥ u` satisfies
     `((1 + ρ ^ 2) / 2) * W y ≤ W (g y)` whenever `0 ≤ W y` in a small ball around `0`, refuting
     `Dynamics.IsDiscreteLyapunovStable` and `Dynamics.IsDiscreteLocallyAsymptoticallyStable` on
     arbitrary `[FiniteDimensional ℝ E]` spaces, on `ι → ℝ` with Jacobian matrices, and under planar
     Jury–Schur–Cohn trace-determinant violations.
4. **Non-hyperbolic nonlinear instability and unit-circle sharpness witnesses (`Fin 2 → ℝ`)**:
   - `fun x : Fin 2 → ℝ ↦ ![2 * x 0 + x 1 ^ 2, x 1]` at `0` has eigenvalues `2` and `1` (hence is
     discrete-time nonhyperbolic on the unit circle), yet is Lyapunov unstable.
   - `fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]` at `0` has eigenvalues `±i` on the unit circle, is
     discrete-time Lyapunov stable, and is not locally asymptotically stable.

## Main declarations

- `Irreducible.norm_eq_of_aeval_eq_zero`, `Polynomial.exists_coprime_mul_eq_of_norm_ne`.
- `Matrix.exists_norm_gt_one_fin_two_iff`, `Matrix.exists_norm_gt_one_of_fin_two_of_violation`.
- `Dynamics.not_isDiscreteLyapunovStable_of_hasFDerivAt_exists_norm_gt_one`,
  `Dynamics.not_isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_exists_norm_gt_one`,
  `Dynamics.not_isDiscreteLyapunovStable_of_hasFDerivAt_of_exists_norm_gt_one`,
  `Dynamics.not_isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_exists_norm_gt_one`,
  `Dynamics.not_isDiscreteLyapunovStable_of_hasFDerivAt_matrix_exists_norm_gt_one`,
  `Dynamics.not_isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_exists_norm_gt_one`,
  `Dynamics.not_isDiscreteLyapunovStable_fin_two_of_hasFDerivAt_of_violation`,
  `Dynamics.not_isDiscreteLyapunovStable_fin_two_of_hasFDerivAt_violation`,
  `Dynamics.not_isDiscreteLocallyAsymptoticallyStable_fin_two_of_hasFDerivAt_violation`.
- `Dynamics.isDiscreteNonhyperbolicPt_nonhyperbolicQuadratic_finTwo`,
  `Dynamics.not_isDiscreteLyapunovStable_nonhyperbolicQuadratic_finTwo`,
  `Dynamics.isDiscreteNonhyperbolicPt_quarterTurn_finTwo`,
  `Dynamics.isDiscreteLyapunovStable_quarterTurn_finTwo`,
  `Dynamics.not_isDiscreteLocallyAsymptoticallyStable_quarterTurn_finTwo`.

## References

* Manh Tuan Hoang, *A simple second-order nonstandard numerical method for a general class of
  dynamical systems and its applications*, arXiv:2608.09141 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Polynomial
open scoped Topology Matrix

/-! ### 1. Coprime factorization of real polynomials across a modulus circle -/

/-- Any two complex roots of an irreducible real polynomial have equal modulus. -/
theorem Irreducible.norm_eq_of_aeval_eq_zero {p : ℝ[X]} (hp : Irreducible p) {z w : ℂ}
    (hz : aeval z p = 0) (hw : aeval w p = 0) : ‖z‖ = ‖w‖ := by
  have hdvd {q : ℝ[X]} (hq : ¬IsUnit q) (hqp : q ∣ p) : aeval w q = 0 := by
    obtain ⟨r, rfl⟩ := hqp
    have hr : IsUnit r := (hp.isUnit_or_isUnit rfl).resolve_left hq
    rw [map_mul] at hw
    exact (mul_eq_zero.mp hw).resolve_right (hr.map (aeval w)).ne_zero
  by_cases him : z.im = 0
  · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have hXdvd : X - C z.re ∣ p := by
      rw [dvd_iff_isRoot, IsRoot, ← Complex.ofReal_eq_zero, ← Complex.coe_algebraMap,
        ← aeval_algebraMap_apply_eq_algebraMap_eval, Complex.coe_algebraMap, ← hzr, hz]
    have h0 := hdvd (not_isUnit_X_sub_C _) hXdvd
    rw [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, sub_eq_zero] at h0
    rw [hzr, h0]
  · have hQ (u : ℂ) : aeval u (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]) =
        (u - z) * (u - (starRingEnd ℂ) z) := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap,
        Complex.ofReal_ofNat]
      have h2 : ((2 * z.re : ℝ) : ℂ) = 2 * z.re := by push_cast; rfl
      linear_combination u * Complex.add_conj z - Complex.mul_conj' z + u * h2
    have hunit : ¬IsUnit (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]) := fun hu ↦
      (hu.map (aeval z)).ne_zero (by rw [hQ, sub_self, zero_mul])
    have h0 := hdvd hunit (quadratic_dvd_of_aeval_eq_zero_im_ne_zero p hz him)
    rcases mul_eq_zero.mp ((hQ w).symm.trans h0) with h | h
    · rw [sub_eq_zero.mp h]
    · rw [sub_eq_zero.mp h, Complex.norm_conj]

namespace Polynomial

/-- **Modulus-circle coprime factorization of real polynomials**: if `p : ℝ[X]` has no complex root
of modulus `ρ` (`∀ z : ℂ, aeval z p = 0 → ‖z‖ ≠ ρ`), then `p` factors as `p = p₁ * p₂` for coprime
real polynomials `p₁, p₂ : ℝ[X]` whose complex roots satisfy `‖z‖ < ρ` and `ρ < ‖z‖`,
respectively. -/
theorem exists_coprime_mul_eq_of_norm_ne {p : ℝ[X]} {ρ : ℝ}
    (hp : ∀ z : ℂ, aeval z p = 0 → ‖z‖ ≠ ρ) :
    ∃ p₁ p₂ : ℝ[X], IsCoprime p₁ p₂ ∧ p₁ * p₂ = p ∧
      (∀ z : ℂ, aeval z p₁ = 0 → ‖z‖ < ρ) ∧
      (∀ z : ℂ, aeval z p₂ = 0 → ρ < ‖z‖) := by
  classical
  by_cases hp0 : p = 0
  · subst hp0
    by_cases hρ : 0 ≤ ρ
    · refine False.elim (hp (ρ : ℂ) (map_zero _) ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]
    · push Not at hρ
      exact ⟨1, 0, isCoprime_one_left, one_mul 0,
        fun z hz ↦ by simp at hz,
        fun z _ ↦ hρ.trans_le (norm_nonneg z)⟩
  · let S : ℝ[X] → Prop := fun q ↦ ∀ z : ℂ, aeval z q = 0 → ‖z‖ < ρ
    let F := UniqueFactorizationMonoid.normalizedFactors p
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp0
    have hroot (s : Multiset ℝ[X]) (z : ℂ) (h : aeval z s.prod = 0) :
        ∃ q ∈ s, aeval z q = 0 := by
      rwa [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
    have hs (z : ℂ) (h : aeval z ((F.filter S).prod * (u : ℝ[X])) = 0) : ‖z‖ < ρ := by
      rw [map_mul] at h
      obtain ⟨q, hq, hqz⟩ :=
        hroot _ z ((mul_eq_zero.mp h).resolve_right (u.isUnit.map (aeval z)).ne_zero)
      exact (Multiset.mem_filter.mp hq).2 z hqz
    have hu' (z : ℂ) (h : aeval z (F.filter (¬S ·)).prod = 0) : ρ < ‖z‖ := by
      obtain ⟨q, hq, hqz⟩ := hroot _ z h
      obtain ⟨hqF, hqS⟩ := Multiset.mem_filter.mp hq
      obtain ⟨w, hw, hwnorm⟩ : ∃ w : ℂ, aeval w q = 0 ∧ ρ ≤ ‖w‖ := by simpa [S] using hqS
      have hzw :=
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqF).norm_eq_of_aeval_eq_zero
          hqz hw
      have hz0 := hp z (aeval_eq_zero_of_dvd_aeval_eq_zero
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hqF) hqz)
      exact lt_of_le_of_ne (hzw ▸ hwnorm) (Ne.symm hz0)
    refine ⟨(F.filter S).prod * (u : ℝ[X]), (F.filter (¬S ·)).prod, ?_, ?_, hs, hu'⟩
    · refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).2 fun z ↦ ?_
      by_cases hz : aeval z ((F.filter S).prod * (u : ℝ[X])) = 0
      · exact .inr fun hz' ↦ (hs z hz).not_gt (hu' z hz')
      · exact .inl hz
    · rw [mul_right_comm, Multiset.prod_filter_mul_prod_filter_not, hu]

end Polynomial

/-! ### 2. Planar `2 × 2` Jury violation criterion for exterior eigenvalues -/

namespace Matrix

/-- **Bidirectional `2 × 2` exterior-eigenvalue Jury criterion**: the characteristic polynomial of
`M : Matrix (Fin 2) (Fin 2) ℝ` admits a complex root `z` with `1 < ‖z‖` if and only if
`1 - M.trace + M.det < 0 ∨ 1 + M.trace + M.det < 0 ∨ 1 < |M.det|`. -/
theorem exists_norm_gt_one_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ 1 < ‖z‖) ↔
      1 - M.trace + M.det < 0 ∨ 1 + M.trace + M.det < 0 ∨ 1 < |M.det| := by
  have hchar : M.charpoly = X ^ 2 + C (-M.trace) * X + C M.det := by
    rw [Matrix.charpoly_fin_two, map_neg]; ring
  have hclosed :
      (∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → ‖z‖ ≤ 1) ↔
        0 ≤ 1 - M.trace + M.det ∧ 0 ≤ 1 + M.trace + M.det ∧ |M.det| ≤ 1 := by
    simpa only [← hchar, Polynomial.hasRootsInClosedUnitDisk_iff,
      show (1 : ℝ) + -M.trace + M.det = 1 - M.trace + M.det by ring,
      show (1 : ℝ) - -M.trace + M.det = 1 + M.trace + M.det by ring] using
      Polynomial.hasRootsInClosedUnitDisk_quadratic_iff (-M.trace) M.det
  constructor
  · rintro ⟨z, hz, hgt⟩
    by_contra hnot
    push Not at hnot
    exact hgt.not_ge (hclosed.mpr hnot z hz)
  · intro h
    by_contra hall
    push Not at hall
    obtain ⟨h1, h2, h3⟩ := hclosed.mp hall
    rcases h with hlt | hlt | hlt <;> linarith

/-- **`2 × 2` Jury violation exterior-eigenvalue criterion**: if `M : Matrix (Fin 2) (Fin 2) ℝ`
satisfies `1 - M.trace + M.det < 0 ∨ 1 + M.trace + M.det < 0 ∨ 1 < |M.det|`, then `M.charpoly` has
at least one complex root `z` with `1 < ‖z‖`. -/
theorem exists_norm_gt_one_of_fin_two_of_violation (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : 1 - M.trace + M.det < 0 ∨ 1 + M.trace + M.det < 0 ∨ 1 < |M.det|) :
    ∃ z : ℂ, Polynomial.aeval z M.charpoly = 0 ∧ 1 < ‖z‖ :=
  (exists_norm_gt_one_fin_two_iff M).mpr h

end Matrix

/-! ### 3. Discrete-Time Lyapunov First Instability Theorem -/

namespace Dynamics

section LinearInstabilityHelpers

private lemma exists_radius_Ioo_forall_norm_ne {p : ℝ[X]} (hp0 : p ≠ 0) {z₀ : ℂ}
    (hz₀_gt : 1 < ‖z₀‖) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ < ‖z₀‖ ∧ ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ ≠ ρ := by
  classical
  let pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpC_ne : pC ≠ 0 := Polynomial.map_ne_zero hp0
  let S : Finset ℝ := pC.roots.toFinset.image (‖·‖)
  let T : Finset ℝ := S.filter fun r ↦ 1 < r ∧ r < ‖z₀‖
  have hnotMem_ok : ∀ ρ : ℝ, ρ ∉ S → ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ ≠ ρ := by
    intro ρ hρS z hz hnorm
    have hmem : z ∈ pC.roots := by
      rw [Polynomial.mem_roots hpC_ne, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact hz
    exact hρS (Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr hmem, hnorm⟩)
  by_cases hT : T.Nonempty
  · let m : ℝ := T.min' hT
    have hm_mem : m ∈ T := Finset.min'_mem T hT
    have hm_gt : 1 < m := (Finset.mem_filter.mp hm_mem).2.1
    have hm_lt : m < ‖z₀‖ := (Finset.mem_filter.mp hm_mem).2.2
    let ρ : ℝ := (1 + m) / 2
    have hρ_gt : 1 < ρ := by dsimp [ρ]; linarith
    have hρ_lt_m : ρ < m := by dsimp [ρ]; linarith
    have hρ_notMem : ρ ∉ S := fun hS ↦ by
      have hle : m ≤ ρ :=
        Finset.min'_le T ρ (Finset.mem_filter.mpr ⟨hS, hρ_gt, hρ_lt_m.trans hm_lt⟩)
      linarith
    exact ⟨ρ, hρ_gt, hρ_lt_m.trans hm_lt, hnotMem_ok ρ hρ_notMem⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    let ρ : ℝ := (1 + ‖z₀‖) / 2
    have hρ_gt : 1 < ρ := by dsimp [ρ]; linarith
    have hρ_lt : ρ < ‖z₀‖ := by dsimp [ρ]; linarith
    have hρ_notMem : ρ ∉ S := fun hS ↦ by
      have hmemT : ρ ∈ T := Finset.mem_filter.mpr ⟨hS, hρ_gt, hρ_lt⟩
      rw [hT] at hmemT
      exact Finset.notMem_empty _ hmemT
    exact ⟨ρ, hρ_gt, hρ_lt, hnotMem_ok ρ hρ_notMem⟩

private lemma coe_aeval_restrict {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) {W : Submodule ℝ E} (hW : ∀ x ∈ W, T x ∈ W) (q : ℝ[X]) (x : W) :
    ((Polynomial.aeval (T.restrict hW) q) x : E) = (Polynomial.aeval T q) (x : E) := by
  have hpow : ∀ (d : ℕ) (y : W), (((T.restrict hW) ^ d) y : E) = (T ^ d) (y : E) := by
    intro d
    induction d with
    | zero => intro y; rfl
    | succ d ih =>
      intro y
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact congrArg T (ih y)
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ hq₁ hq₂ =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hq₁, hq₂]
  | monomial d c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Submodule.coe_smul_of_tower, hpow d x]

private lemma aeval_eq_zero_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p : ℝ[X]} (hp : Polynomial.aeval A p = 0) {μ : ℂ} {v : n → ℂ}
    (hv : v ≠ 0) (hmv : A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) :
    Polynomial.aeval μ p = 0 := by
  have hpow : ∀ d : ℕ, ((A ^ d).map (algebraMap ℝ ℂ)) *ᵥ v = (μ ^ d) • v := by
    intro d
    induction d with
    | zero =>
      have hone : ((A ^ 0).map (algebraMap ℝ ℂ)) = (1 : Matrix n n ℂ) := by
        ext i j
        by_cases h : i = j <;> simp [Matrix.one_apply, h]
      rw [hone, Matrix.one_mulVec, pow_zero, one_smul]
    | succ d ih =>
      have hmap : (A ^ (d + 1)).map (algebraMap ℝ ℂ) =
          A.map (algebraMap ℝ ℂ) * (A ^ d).map (algebraMap ℝ ℂ) := by
        ext i j
        simp [pow_succ', Matrix.mul_apply]
      rw [hmap, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hmv, smul_smul, pow_succ', mul_comm]
  have hpoly : ∀ q : ℝ[X],
      ((Polynomial.aeval A q).map (algebraMap ℝ ℂ)) *ᵥ v = (Polynomial.aeval μ q) • v := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      have hmap : (Polynomial.aeval A (q₁ + q₂)).map (algebraMap ℝ ℂ) =
          (Polynomial.aeval A q₁).map (algebraMap ℝ ℂ) +
            (Polynomial.aeval A q₂).map (algebraMap ℝ ℂ) := by
        ext i j
        simp
      rw [hmap, Matrix.add_mulVec, hq₁, hq₂, map_add, add_smul]
    | monomial d c =>
      have hmonA : Polynomial.aeval A (Polynomial.monomial d c) = c • A ^ d := by
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      have hmap : (c • A ^ d).map (algebraMap ℝ ℂ) =
          (algebraMap ℝ ℂ c) • (A ^ d).map (algebraMap ℝ ℂ) := by
        ext i j
        simp [smul_eq_mul]
      rw [hmonA, hmap, Matrix.smul_mulVec, hpow d, smul_smul, Polynomial.aeval_monomial]
  have hzero := hpoly p
  rw [hp] at hzero
  have h0 : (0 : n → ℂ) = (Polynomial.aeval μ p) • v := by
    simpa [Matrix.mulVec, dotProduct] using hzero
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi0 := congr_fun h0.symm i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi0
  exact (mul_eq_zero.mp hi0).resolve_right hi

private lemma exists_rescaled_schur_splitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →L[ℝ] E) {z₀ : ℂ} (hz₀ : z₀ ∈ complexifiedSpectrum L.toLinearMap) (hz₀_gt : 1 < ‖z₀‖) :
    ∃ (k₁ k₂ : ℕ) (ρ : ℝ) (N₁ : Matrix (Fin k₁) (Fin k₁) ℝ) (N₂ : Matrix (Fin k₂) (Fin k₂) ℝ)
      (phi : ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) ≃L[ℝ] E),
      0 < k₂ ∧ 1 < ρ ∧ N₁.IsSchurStable ∧ IsUnit N₂.det ∧ (N₂⁻¹).IsSchurStable ∧
      ∀ p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ),
        phi.symm (L (phi p)) = (ρ • (N₁ *ᵥ p.1), ρ • (N₂ *ᵥ p.2)) := by
  let T : E →ₗ[ℝ] E := L.toLinearMap
  let p : ℝ[X] := T.charpoly
  have hp0 : p ≠ 0 := T.charpoly_monic.ne_zero
  obtain ⟨ρ, hρ_gt, hρ_lt, hρ_ne⟩ := exists_radius_Ioo_forall_norm_ne hp0 hz₀_gt
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt
  obtain ⟨p₁, p₂, hcop, hmul, hp₁_roots, hp₂_roots⟩ :=
    Polynomial.exists_coprime_mul_eq_of_norm_ne hρ_ne
  obtain ⟨a, b, hab⟩ := hcop
  have hCH : Polynomial.aeval T p = 0 := LinearMap.aeval_self_charpoly T
  let π : E →ₗ[ℝ] E := Polynomial.aeval T (b * p₂)
  let π' : E →ₗ[ℝ] E := Polynomial.aeval T (a * p₁)
  have hsum_id : π' + π = 1 := by
    change Polynomial.aeval T (a * p₁) + Polynomial.aeval T (b * p₂) = 1
    rw [← map_add, hab, map_one]
  have hmul_zero : π * π' = 0 := by
    change Polynomial.aeval T (b * p₂) * Polynomial.aeval T (a * p₁) = 0
    rw [← map_mul, show (b * p₂) * (a * p₁) = (a * b) * (p₁ * p₂) by ring, hmul, map_mul, hCH,
      mul_zero]
  have hπ_idem : ∀ x : E, π (π x) = π x := fun x ↦ by
    have hx : π' x + π x = x := by
      simpa only [LinearMap.add_apply, one_apply_eq_self] using
        LinearMap.congr_fun hsum_id x
    have h0 : π (π' x) = 0 := by
      simpa only [mul_apply_eq_comp, Function.comp_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun hmul_zero x
    have happ := congrArg π hx
    rw [map_add, h0, zero_add] at happ
    exact happ
  have hTπ : ∀ x : E, T (π x) = π (T x) := fun x ↦ by
    have hcomm : Polynomial.aeval T (X : ℝ[X]) * Polynomial.aeval T (b * p₂) =
        Polynomial.aeval T (b * p₂) * Polynomial.aeval T (X : ℝ[X]) := by
      rw [← map_mul, ← map_mul, mul_comm]
    have hfun := LinearMap.congr_fun hcomm x
    rw [Polynomial.aeval_X] at hfun
    simpa only [π, mul_apply_eq_comp, Function.comp_apply] using hfun
  let E₁ : Submodule ℝ E := LinearMap.range π
  let E₂ : Submodule ℝ E := LinearMap.ker π
  have hcompl : IsCompl E₁ E₂ := by
    refine isCompl_iff.2 ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
    · rintro _ ⟨y, rfl⟩ hx₂
      change π (π y) = 0 at hx₂
      rwa [hπ_idem y] at hx₂
    · rw [← add_sub_cancel (π x) x]
      have hx_ker : x - π x ∈ E₂ := by
        change π (x - π x) = 0
        rw [map_sub, hπ_idem x, sub_self]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ hx_ker
  have hE₁ : ∀ x ∈ E₁, T x ∈ E₁ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨T y, (hTπ y).symm⟩
  have hE₂ : ∀ x ∈ E₂, T x ∈ E₂ := fun x hx ↦ by
    change π (T x) = 0
    rw [← hTπ x, show π x = 0 from hx, map_zero]
  let T₁ : E₁ →ₗ[ℝ] E₁ := T.restrict hE₁
  let T₂ : E₂ →ₗ[ℝ] E₂ := T.restrict hE₂
  have hT₁_ann : Polynomial.aeval T₁ p₁ = 0 := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    rw [LinearMap.zero_apply, Submodule.coe_zero, coe_aeval_restrict T hE₁ p₁ x]
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    have hprod : Polynomial.aeval T p₁ * Polynomial.aeval T (b * p₂) = 0 := by
      rw [← map_mul, show p₁ * (b * p₂) = b * (p₁ * p₂) by ring, hmul, map_mul, hCH, mul_zero]
    simpa only [π, mul_apply_eq_comp, Function.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hprod y
  have hT₂_ann : Polynomial.aeval T₂ p₂ = 0 := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    rw [LinearMap.zero_apply, Submodule.coe_zero, coe_aeval_restrict T hE₂ p₂ x]
    have hx_eq : (x : E) = π' (x : E) := by
      have hx_sum : π' (x : E) + π (x : E) = (x : E) := by
        simpa only [LinearMap.add_apply, one_apply_eq_self] using
          LinearMap.congr_fun hsum_id (x : E)
      have hx_ker : π (x : E) = 0 := x.property
      rw [hx_ker, add_zero] at hx_sum
      exact hx_sum.symm
    rw [hx_eq]
    have hprod : Polynomial.aeval T p₂ * Polynomial.aeval T (a * p₁) = 0 := by
      rw [← map_mul, show p₂ * (a * p₁) = a * (p₁ * p₂) by ring, hmul, map_mul, hCH, mul_zero]
    simpa only [π', mul_apply_eq_comp, Function.comp_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hprod (x : E)
  let k₁ : ℕ := Module.finrank ℝ E₁
  let k₂ : ℕ := Module.finrank ℝ E₂
  let b₁ := Module.finBasis ℝ E₁
  let b₂ := Module.finBasis ℝ E₂
  let M₁ : Matrix (Fin k₁) (Fin k₁) ℝ := LinearMap.toMatrixAlgEquiv b₁ T₁
  let M₂ : Matrix (Fin k₂) (Fin k₂) ℝ := LinearMap.toMatrixAlgEquiv b₂ T₂
  have hM₁_ann : Polynomial.aeval M₁ p₁ = 0 := by
    change Polynomial.aeval ((LinearMap.toMatrixAlgEquiv b₁).toAlgHom T₁) p₁ = 0
    rw [Polynomial.aeval_algHom_apply, hT₁_ann, map_zero]
  have hM₂_ann : Polynomial.aeval M₂ p₂ = 0 := by
    change Polynomial.aeval ((LinearMap.toMatrixAlgEquiv b₂).toAlgHom T₂) p₂ = 0
    rw [Polynomial.aeval_algHom_apply, hT₂_ann, map_zero]
  have hk₂_pos : 0 < k₂ := by
    by_contra hk₂_not
    have hk₂_zero : k₂ = 0 := Nat.eq_zero_of_not_pos hk₂_not
    have hsub₂ : Subsingleton E₂ := Module.finrank_zero_iff.mp hk₂_zero
    have hemp₂ : complexifiedSpectrum T₂ = ∅ :=
      (complexifiedSpectrum_eq_empty_iff T₂).mpr hsub₂
    have hunion := complexifiedSpectrum_eq_union_of_isCompl T hcompl hE₁ hE₂
    rw [hemp₂, Set.union_empty] at hunion
    have hz₀₁ : z₀ ∈ complexifiedSpectrum T₁ := hunion ▸ hz₀
    rw [mem_complexifiedSpectrum_iff_aeval_charpoly, ← LinearMap.charpoly_toMatrix T₁ b₁] at hz₀₁
    have hM₁_eq : LinearMap.toMatrix b₁ b₁ T₁ = M₁ := rfl
    rw [hM₁_eq] at hz₀₁
    have hdet_z₀ : (Matrix.scalar (Fin k₁) z₀ - M₁.map (algebraMap ℝ ℂ)).det = 0 := by
      rw [← Matrix.eval_charpoly (M₁.map (algebraMap ℝ ℂ)) z₀, Matrix.charpoly_map]
      change (M₁.charpoly.map (algebraMap ℝ ℂ)).eval z₀ = 0
      rwa [Polynomial.eval_map_algebraMap]
    obtain ⟨v, hv_ne, hmv_sub⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_z₀
    have hmv : M₁.map (algebraMap ℝ ℂ) *ᵥ v = z₀ • v := by
      have hsc : Matrix.scalar (Fin k₁) z₀ *ᵥ v = z₀ • v := by
        rw [Matrix.scalar_apply]; ext i; rw [Matrix.mulVec_diagonal]; rfl
      rw [Matrix.sub_mulVec, hsc, sub_eq_zero] at hmv_sub
      exact hmv_sub.symm
    have hp₁_z₀ : Polynomial.aeval z₀ p₁ = 0 := aeval_eq_zero_of_mulVec_eq_smul hM₁_ann hv_ne hmv
    exact (hp₁_roots z₀ hp₁_z₀).not_gt hρ_lt
  let N₁ : Matrix (Fin k₁) (Fin k₁) ℝ := ρ⁻¹ • M₁
  let N₂ : Matrix (Fin k₂) (Fin k₂) ℝ := ρ⁻¹ • M₂
  have hM₁_N₁ : M₁ = ρ • N₁ := by dsimp [N₁]; rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
  have hM₂_N₂ : M₂ = ρ • N₂ := by dsimp [N₂]; rw [smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
  have hN₁_schur : N₁.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one]
    intro μ v hv hmv
    have hM₁_mv : M₁.map (algebraMap ℝ ℂ) *ᵥ v = ((ρ : ℂ) * μ) • v := by
      have hmap : M₁.map (algebraMap ℝ ℂ) = (ρ : ℂ) • N₁.map (algebraMap ℝ ℂ) := by
        rw [hM₁_N₁]; ext i j; simp [smul_eq_mul]
      rw [hmap, Matrix.smul_mulVec, hmv, smul_smul]
    have hroot := aeval_eq_zero_of_mulVec_eq_smul hM₁_ann hv hM₁_mv
    have hlt := hp₁_roots ((ρ : ℂ) * μ) hroot
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos] at hlt
    exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using hlt : ρ * ‖μ‖ < ρ * 1) hρ_pos.le
  have hN₂_det : IsUnit N₂.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv_ne, hmv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let vC : Fin k₂ → ℂ := fun i ↦ (v i : ℂ)
    have hvC_ne : vC ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
      exact Function.ne_iff.mpr ⟨i, Complex.ofReal_ne_zero.mpr hi⟩
    have hM₂_v : M₂ *ᵥ v = 0 := by rw [hM₂_N₂, Matrix.smul_mulVec, hmv0, smul_zero]
    have hM₂C_v : M₂.map (algebraMap ℝ ℂ) *ᵥ vC = (0 : ℂ) • vC := by
      ext i
      have hi := congr_fun hM₂_v i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      simpa only [vC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
         zero_smul, Pi.zero_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.ofReal_eq_zero] using hi
    have hroot0 := aeval_eq_zero_of_mulVec_eq_smul hM₂_ann hvC_ne hM₂C_v
    have hgt0 := hp₂_roots 0 hroot0
    rw [norm_zero] at hgt0
    linarith
  have hN₂_inv_schur : (N₂⁻¹).IsSchurStable := by
    rw [Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one]
    intro μ v hv hmv
    have hmul_one : N₂ * N₂⁻¹ = 1 := Matrix.mul_nonsing_inv N₂ hN₂_det
    have hmap_one : N₂.map (algebraMap ℝ ℂ) * (N₂⁻¹).map (algebraMap ℝ ℂ) = 1 := by
      ext i j
      have hij := congr_fun (congr_fun hmul_one i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (algebraMap ℝ ℂ) hij
    have hv_eq : v = μ • (N₂.map (algebraMap ℝ ℂ) *ᵥ v) := by
      calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (N₂.map (algebraMap ℝ ℂ) * (N₂⁻¹).map (algebraMap ℝ ℂ)) *ᵥ v := by rw [hmap_one]
        _ = N₂.map (algebraMap ℝ ℂ) *ᵥ ((N₂⁻¹).map (algebraMap ℝ ℂ) *ᵥ v) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = N₂.map (algebraMap ℝ ℂ) *ᵥ (μ • v) := by rw [hmv]
        _ = μ • (N₂.map (algebraMap ℝ ℂ) *ᵥ v) := Matrix.mulVec_smul _ _ _
    have hμ_ne : μ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hv_eq
      exact hv hv_eq
    have hN₂_mv : N₂.map (algebraMap ℝ ℂ) *ᵥ v = μ⁻¹ • v := by
      calc N₂.map (algebraMap ℝ ℂ) *ᵥ v
          = (μ⁻¹ * μ) • (N₂.map (algebraMap ℝ ℂ) *ᵥ v) := by rw [inv_mul_cancel₀ hμ_ne, one_smul]
        _ = μ⁻¹ • (μ • (N₂.map (algebraMap ℝ ℂ) *ᵥ v)) := (smul_smul _ _ _).symm
        _ = μ⁻¹ • v := by rw [← hv_eq]
    have hM₂_mv : M₂.map (algebraMap ℝ ℂ) *ᵥ v = ((ρ : ℂ) * μ⁻¹) • v := by
      have hmap : M₂.map (algebraMap ℝ ℂ) = (ρ : ℂ) • N₂.map (algebraMap ℝ ℂ) := by
        rw [hM₂_N₂]; ext i j; simp [smul_eq_mul]
      rw [hmap, Matrix.smul_mulVec, hN₂_mv, smul_smul]
    have hroot := aeval_eq_zero_of_mulVec_eq_smul hM₂_ann hv hM₂_mv
    have hgt := hp₂_roots ((ρ : ℂ) * μ⁻¹) hroot
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos] at hgt
    have hinv_gt : 1 < ‖μ‖⁻¹ := by
      have h1 := lt_of_mul_lt_mul_left (by simpa using hgt : ρ * 1 < ρ * ‖μ‖⁻¹) hρ_pos.le
      exact h1
    have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne
    have hmul_lt := mul_lt_mul_of_pos_right hinv_gt hμ_pos
    rwa [one_mul, inv_mul_cancel₀ hμ_pos.ne'] at hmul_lt
  let e₁ : (Fin k₁ → ℝ) ≃ₗ[ℝ] E₁ := b₁.equivFun.symm
  let e₂ : (Fin k₂ → ℝ) ≃ₗ[ℝ] E₂ := b₂.equivFun.symm
  let eProd : ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) ≃ₗ[ℝ] E :=
    (e₁.prodCongr e₂).trans (Submodule.prodEquivOfIsCompl E₁ E₂ hcompl)
  let phi : ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) ≃L[ℝ] E := eProd.toContinuousLinearEquiv
  refine ⟨k₁, k₂, ρ, N₁, N₂, phi, hk₂_pos, hρ_gt, hN₁_schur, hN₂_det, hN₂_inv_schur, fun y ↦ ?_⟩
  have he₁_act : T₁ (e₁ y.1) = e₁ (M₁ *ᵥ y.1) := by
    apply b₁.equivFun.injective
    have hrepr := LinearMap.toMatrix_mulVec_repr b₁ b₁ T₁ (e₁ y.1)
    change M₁ *ᵥ b₁.equivFun (e₁ y.1) = b₁.equivFun (T₁ (e₁ y.1)) at hrepr
    rw [b₁.equivFun.apply_symm_apply y.1] at hrepr
    rw [← hrepr, b₁.equivFun.apply_symm_apply]
  have he₂_act : T₂ (e₂ y.2) = e₂ (M₂ *ᵥ y.2) := by
    apply b₂.equivFun.injective
    have hrepr := LinearMap.toMatrix_mulVec_repr b₂ b₂ T₂ (e₂ y.2)
    change M₂ *ᵥ b₂.equivFun (e₂ y.2) = b₂.equivFun (T₂ (e₂ y.2)) at hrepr
    rw [b₂.equivFun.apply_symm_apply y.2] at hrepr
    rw [← hrepr, b₂.equivFun.apply_symm_apply]
  have h1_act : (T (e₁ y.1 : E) : E) = (e₁ (ρ • (N₁ *ᵥ y.1)) : E) := by
    change (T₁ (e₁ y.1) : E) = (e₁ (ρ • (N₁ *ᵥ y.1)) : E)
    rw [he₁_act, ← Matrix.smul_mulVec, ← hM₁_N₁]
  have h2_act : (T (e₂ y.2 : E) : E) = (e₂ (ρ • (N₂ *ᵥ y.2)) : E) := by
    change (T₂ (e₂ y.2) : E) = (e₂ (ρ • (N₂ *ᵥ y.2)) : E)
    rw [he₂_act, ← Matrix.smul_mulVec, ← hM₂_N₂]
  have hL_phi : L (phi y) = phi (ρ • (N₁ *ᵥ y.1), ρ • (N₂ *ᵥ y.2)) := by
    change T ((e₁ y.1 : E) + (e₂ y.2 : E)) =
      (e₁ (ρ • (N₁ *ᵥ y.1)) : E) + (e₂ (ρ • (N₂ *ᵥ y.2)) : E)
    rw [map_add, h1_act, h2_act]
  rw [hL_phi, phi.symm_apply_apply]

private lemma pi_norm_sq_le_dotProduct {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    ‖z‖ ^ 2 ≤ z ⬝ᵥ z := by
  have hz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (z j)
  have hle_sqrt : ‖z‖ ≤ √(z ⬝ᵥ z) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simp only [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (z j)) (Finset.mem_univ i)
  calc ‖z‖ ^ 2 ≤ (√(z ⬝ᵥ z)) ^ 2 := sq_le_sq' (by linarith [norm_nonneg z]) hle_sqrt
    _ = z ⬝ᵥ z := Real.sq_sqrt hz_nn

private lemma norm_mulVec_le_one_add_sum_abs {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (z : ι → ℝ) :
    ‖A *ᵥ z‖ ≤ (1 + ∑ i : ι, ∑ j : ι, |A i j|) * ‖z‖ := by
  have hsum_nn : 0 ≤ (1 + ∑ i : ι, ∑ j : ι, |A i j|) * ‖z‖ :=
    mul_nonneg (add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (norm_nonneg z)
  refine (pi_norm_le_iff_of_nonneg hsum_nn).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have hrow : |(A *ᵥ z) i| ≤ (∑ j : ι, |A i j|) * ‖z‖ := by
    calc |(A *ᵥ z) i|
        = |∑ j : ι, A i j * z j| := rfl
      _ ≤ ∑ j : ι, |A i j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : ι, |A i j| * ‖z‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j) (abs_nonneg _)
      _ = (∑ j : ι, |A i j|) * ‖z‖ := (Finset.sum_mul _ _ _).symm
  have hrow_le : ∑ j : ι, |A i j| ≤ 1 + ∑ a : ι, ∑ j : ι, |A a j| := by
    have hsingle : ∑ j : ι, |A i j| ≤ ∑ a : ι, ∑ j : ι, |A a j| :=
      Finset.single_le_sum (f := fun a : ι ↦ ∑ j : ι, |A a j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  exact hrow.trans (mul_le_mul_of_nonneg_right hrow_le (norm_nonneg z))

private lemma dotProduct_mulVec_le_one_add_sum_abs {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ)
    (z : ι → ℝ) :
    z ⬝ᵥ (P *ᵥ z) ≤ (1 + ∑ i : ι, ∑ j : ι, |P i j|) * ‖z‖ ^ 2 := by
  have hsum : z ⬝ᵥ (P *ᵥ z) ≤ ∑ i : ι, ∑ j : ι, |P i j| * ‖z‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hzi : |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
    have hzj : |z j| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
    calc z i * (P i j * z j)
        ≤ |z i * (P i j * z j)| := le_abs_self _
      _ = |P i j| * (|z i| * |z j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |P i j| * (‖z‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hzi hzj (abs_nonneg _) (norm_nonneg z)) (abs_nonneg _)
      _ = |P i j| * ‖z‖ ^ 2 := by ring
  calc z ⬝ᵥ (P *ᵥ z)
      ≤ ∑ i : ι, ∑ j : ι, |P i j| * ‖z‖ ^ 2 := hsum
    _ = (∑ i : ι, ∑ j : ι, |P i j|) * ‖z‖ ^ 2 := by simp_rw [← Finset.sum_mul]
    _ ≤ (1 + ∑ i : ι, ∑ j : ι, |P i j|) * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]

private lemma quad_add_le_of_posSemidef {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hPs : P.IsSymm) (hP : P.PosSemidef) {η : ℝ} (hη : 0 < η) (a r : ι → ℝ) :
    (a + r) ⬝ᵥ (P *ᵥ (a + r)) ≤
      (1 + η) * (a ⬝ᵥ (P *ᵥ a)) + (1 + η⁻¹) * (r ⬝ᵥ (P *ᵥ r)) := by
  have hsymm : r ⬝ᵥ (P *ᵥ a) = a ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPs.eq, dotProduct_comm]
  have hexp : (a + r) ⬝ᵥ (P *ᵥ (a + r)) =
      a ⬝ᵥ (P *ᵥ a) + 2 * (a ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]
    ring
  have hdiff_nn : 0 ≤ (η • a - r) ⬝ᵥ (P *ᵥ (η • a - r)) := by
    simpa using hP.dotProduct_mulVec_nonneg (η • a - r)
  have hdiff_exp : (η • a - r) ⬝ᵥ (P *ᵥ (η • a - r)) =
      η ^ 2 * (a ⬝ᵥ (P *ᵥ a)) - 2 * η * (a ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, hsymm]
    ring
  rw [hdiff_exp] at hdiff_nn
  have hmul : 0 ≤ η⁻¹ * (η ^ 2 * (a ⬝ᵥ (P *ᵥ a)) - 2 * η * (a ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r)) :=
    mul_nonneg (inv_nonneg.mpr hη.le) hdiff_nn
  have hsimp : η⁻¹ * (η ^ 2 * (a ⬝ᵥ (P *ᵥ a)) - 2 * η * (a ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r)) =
      η * (a ⬝ᵥ (P *ᵥ a)) - 2 * (a ⬝ᵥ (P *ᵥ r)) + η⁻¹ * (r ⬝ᵥ (P *ᵥ r)) := by
    field_simp [hη.ne']
  rw [hsimp] at hmul
  linarith

private lemma quad_add_ge_of_posSemidef {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hPs : P.IsSymm) (hP : P.PosSemidef) {η : ℝ} (hη : 0 < η) (a r : ι → ℝ) :
    (1 - η) * (a ⬝ᵥ (P *ᵥ a)) - (1 + η⁻¹) * (r ⬝ᵥ (P *ᵥ r)) ≤
      (a + r) ⬝ᵥ (P *ᵥ (a + r)) := by
  have hsymm : r ⬝ᵥ (P *ᵥ a) = a ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPs.eq, dotProduct_comm]
  have hexp : (a + r) ⬝ᵥ (P *ᵥ (a + r)) =
      a ⬝ᵥ (P *ᵥ a) + 2 * (a ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]
    ring
  have hsum_nn : 0 ≤ (η • a + r) ⬝ᵥ (P *ᵥ (η • a + r)) := by
    simpa using hP.dotProduct_mulVec_nonneg (η • a + r)
  have hsum_exp : (η • a + r) ⬝ᵥ (P *ᵥ (η • a + r)) =
      η ^ 2 * (a ⬝ᵥ (P *ᵥ a)) + 2 * η * (a ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, hsymm]
    ring
  rw [hsum_exp] at hsum_nn
  have hmul : 0 ≤ η⁻¹ * (η ^ 2 * (a ⬝ᵥ (P *ᵥ a)) + 2 * η * (a ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r)) :=
    mul_nonneg (inv_nonneg.mpr hη.le) hsum_nn
  have hsimp : η⁻¹ * (η ^ 2 * (a ⬝ᵥ (P *ᵥ a)) + 2 * η * (a ⬝ᵥ (P *ᵥ r)) + r ⬝ᵥ (P *ᵥ r)) =
      η * (a ⬝ᵥ (P *ᵥ a)) + 2 * (a ⬝ᵥ (P *ᵥ r)) + η⁻¹ * (r ⬝ᵥ (P *ᵥ r)) := by
    field_simp [hη.ne']
  rw [hsimp] at hmul
  have hr_nn : 0 ≤ r ⬝ᵥ (P *ᵥ r) := by simpa using hP.dotProduct_mulVec_nonneg r
  linarith

private lemma not_isDiscreteLyapunovStable_product_rescaled
    {k₁ k₂ : ℕ} {ρ : ℝ} {N₁ : Matrix (Fin k₁) (Fin k₁) ℝ} {N₂ : Matrix (Fin k₂) (Fin k₂) ℝ}
    {g : ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) → ((Fin k₁ → ℝ) × (Fin k₂ → ℝ))}
    {Glin : ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) →L[ℝ] ((Fin k₁ → ℝ) × (Fin k₂ → ℝ))}
    (hk₂ : 0 < k₂) (hρ : 1 < ρ) (hN₁ : N₁.IsSchurStable) (hdet₂ : IsUnit N₂.det)
    (hN₂_inv : (N₂⁻¹).IsSchurStable) (hg0 : g 0 = 0) (hg_deriv : HasFDerivAt g Glin 0)
    (hGlin : ∀ y : (Fin k₁ → ℝ) × (Fin k₂ → ℝ), Glin y = (ρ • (N₁ *ᵥ y.1), ρ • (N₂ *ᵥ y.2))) :
    ¬ IsDiscreteLyapunovStable g 0 := by
  let Y := (Fin k₁ → ℝ) × (Fin k₂ → ℝ)
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hρ2_gt : 1 < ρ ^ 2 := by nlinarith
  let P₁ : Matrix (Fin k₁) (Fin k₁) ℝ := Matrix.steinSeries N₁ 1
  have hP₁_posDef : P₁.PosDef := hN₁.posDef_steinSeries Matrix.PosDef.one
  have hP₁_symm : P₁.IsSymm := hN₁.isSymm_steinSeries Matrix.isSymm_one
  have hP₁_stein : Matrix.steinLinearMap N₁ P₁ = 1 := hN₁.steinLinearMap_steinSeries 1
  let P₂ : Matrix (Fin k₂) (Fin k₂) ℝ := Matrix.steinSeries (N₂⁻¹) 1
  have hP₂_posDef : P₂.PosDef := hN₂_inv.posDef_steinSeries Matrix.PosDef.one
  have hP₂_symm : P₂.IsSymm := hN₂_inv.isSymm_steinSeries Matrix.isSymm_one
  have hP₂_stein : Matrix.steinLinearMap (N₂⁻¹) P₂ = 1 := hN₂_inv.steinLinearMap_steinSeries 1
  have hP₂_sub : (P₂ - 1).PosSemidef :=
    hN₂_inv.posSemidef_steinSeries_sub_self Matrix.PosDef.one.posSemidef
  let V₁ : (Fin k₁ → ℝ) → ℝ := fun u ↦ u ⬝ᵥ (P₁ *ᵥ u)
  let V₂ : (Fin k₂ → ℝ) → ℝ := fun w ↦ w ⬝ᵥ (P₂ *ᵥ w)
  let W : Y → ℝ := fun y ↦ V₂ y.2 - V₁ y.1
  have hV₁_nn : ∀ u : Fin k₁ → ℝ, 0 ≤ V₁ u := fun u ↦ by
    simpa using hP₁_posDef.posSemidef.dotProduct_mulVec_nonneg u
  have hV₂_lo : ∀ w : Fin k₂ → ℝ, ‖w‖ ^ 2 ≤ V₂ w := fun w ↦ by
    have hsub_nn : 0 ≤ w ⬝ᵥ ((P₂ - 1) *ᵥ w) := by simpa using hP₂_sub.dotProduct_mulVec_nonneg w
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hsub_nn
    exact (pi_norm_sq_le_dotProduct w).trans (sub_nonneg.mp hsub_nn)
  let C₁ : ℝ := 1 + ∑ i : Fin k₁, ∑ j : Fin k₁, |P₁ i j|
  let C₂ : ℝ := 1 + ∑ i : Fin k₂, ∑ j : Fin k₂, |P₂ i j|
  let C_max : ℝ := max C₁ C₂
  have hC₁_ge : 1 ≤ C₁ := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hC_max_pos : 0 < C_max := zero_lt_one.trans_le (hC₁_ge.trans (le_max_left C₁ C₂))
  have hV₁_hi : ∀ u : Fin k₁ → ℝ, V₁ u ≤ C_max * ‖u‖ ^ 2 := fun u ↦
    (dotProduct_mulVec_le_one_add_sum_abs P₁ u).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (sq_nonneg ‖u‖))
  have hV₂_hi : ∀ w : Fin k₂ → ℝ, V₂ w ≤ C_max * ‖w‖ ^ 2 := fun w ↦
    (dotProduct_mulVec_le_one_add_sum_abs P₂ w).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (sq_nonneg ‖w‖))
  have hV₁_lin : ∀ u : Fin k₁ → ℝ, V₁ (ρ • (N₁ *ᵥ u)) = ρ ^ 2 * (V₁ u - u ⬝ᵥ u) := fun u ↦ by
    have hst := Matrix.dotProduct_steinLinearMap_mulVec N₁ P₁ u
    rw [hP₁_stein, Matrix.one_mulVec] at hst
    have h1 : (N₁ *ᵥ u) ⬝ᵥ (P₁ *ᵥ (N₁ *ᵥ u)) = u ⬝ᵥ (P₁ *ᵥ u) - u ⬝ᵥ u := by linarith
    dsimp only [V₁]
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, h1]
    ring
  have hV₂_lin : ∀ w : Fin k₂ → ℝ,
      V₂ (ρ • (N₂ *ᵥ w)) = ρ ^ 2 * (V₂ w + (N₂ *ᵥ w) ⬝ᵥ (N₂ *ᵥ w)) := fun w ↦ by
    have hst := Matrix.dotProduct_steinLinearMap_mulVec (N₂⁻¹) P₂ (N₂ *ᵥ w)
    have hinv_w : N₂⁻¹ *ᵥ (N₂ *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N₂ hdet₂, Matrix.one_mulVec]
    rw [hP₂_stein, Matrix.one_mulVec, hinv_w] at hst
    have h2 : (N₂ *ᵥ w) ⬝ᵥ (P₂ *ᵥ (N₂ *ᵥ w)) = w ⬝ᵥ (P₂ *ᵥ w) + (N₂ *ᵥ w) ⬝ᵥ (N₂ *ᵥ w) := by
      linarith
    dsimp only [V₂]
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, h2]
    ring
  let B_inv : ℝ := 1 + ∑ i : Fin k₂, ∑ j : Fin k₂, |(N₂⁻¹) i j|
  have hB_inv_ge : 1 ≤ B_inv := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hB_inv_pos : 0 < B_inv := zero_lt_one.trans_le hB_inv_ge
  let c₀ : ℝ := 1 / B_inv ^ 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₀_le_one : c₀ ≤ 1 := by
    dsimp [c₀]
    rw [div_le_one (by positivity)]
    nlinarith
  have hcoercive : ∀ y : Y, c₀ * ‖y‖ ^ 2 ≤ (N₂ *ᵥ y.2) ⬝ᵥ (N₂ *ᵥ y.2) + y.1 ⬝ᵥ y.1 := fun y ↦ by
    have hw_eq : y.2 = N₂⁻¹ *ᵥ (N₂ *ᵥ y.2) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N₂ hdet₂, Matrix.one_mulVec]
    have hw_le : ‖y.2‖ ≤ B_inv * ‖N₂ *ᵥ y.2‖ := by
      calc ‖y.2‖ = ‖N₂⁻¹ *ᵥ (N₂ *ᵥ y.2)‖ := congrArg (‖·‖) hw_eq
        _ ≤ B_inv * ‖N₂ *ᵥ y.2‖ := norm_mulVec_le_one_add_sum_abs (N₂⁻¹) (N₂ *ᵥ y.2)
    have hw_sq : ‖y.2‖ ^ 2 ≤ B_inv ^ 2 * ((N₂ *ᵥ y.2) ⬝ᵥ (N₂ *ᵥ y.2)) := by
      calc ‖y.2‖ ^ 2
          ≤ (B_inv * ‖N₂ *ᵥ y.2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg y.2) hw_le 2
        _ = B_inv ^ 2 * ‖N₂ *ᵥ y.2‖ ^ 2 := by ring
        _ ≤ B_inv ^ 2 * ((N₂ *ᵥ y.2) ⬝ᵥ (N₂ *ᵥ y.2)) :=
            mul_le_mul_of_nonneg_left (pi_norm_sq_le_dotProduct (N₂ *ᵥ y.2)) (sq_nonneg B_inv)
    have hw_c₀ : c₀ * ‖y.2‖ ^ 2 ≤ (N₂ *ᵥ y.2) ⬝ᵥ (N₂ *ᵥ y.2) := by
      have hmul := mul_le_mul_of_nonneg_left hw_sq hc₀_pos.le
      have hcancel : c₀ * (B_inv ^ 2 * ((N₂ *ᵥ y.2) ⬝ᵥ (N₂ *ᵥ y.2))) =
          (N₂ *ᵥ y.2) ⬝ᵥ (N₂ *ᵥ y.2) := by
        dsimp [c₀]; field_simp [hB_inv_pos.ne']
      rwa [hcancel] at hmul
    have hu_c₀ : c₀ * ‖y.1‖ ^ 2 ≤ y.1 ⬝ᵥ y.1 := by
      calc c₀ * ‖y.1‖ ^ 2 ≤ 1 * ‖y.1‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hc₀_le_one (sq_nonneg ‖y.1‖)
        _ = ‖y.1‖ ^ 2 := one_mul _
        _ ≤ y.1 ⬝ᵥ y.1 := pi_norm_sq_le_dotProduct y.1
    have hy_sq : ‖y‖ ^ 2 ≤ ‖y.2‖ ^ 2 + ‖y.1‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases max_choice ‖y.1‖ ‖y.2‖ with hmax | hmax
      · rw [hmax]; linarith [sq_nonneg ‖y.2‖]
      · rw [hmax]; linarith [sq_nonneg ‖y.1‖]
    calc c₀ * ‖y‖ ^ 2
        ≤ c₀ * (‖y.2‖ ^ 2 + ‖y.1‖ ^ 2) := mul_le_mul_of_nonneg_left hy_sq hc₀_pos.le
      _ = c₀ * ‖y.2‖ ^ 2 + c₀ * ‖y.1‖ ^ 2 := mul_add _ _ _
      _ ≤ (N₂ *ᵥ y.2) ⬝ᵥ (N₂ *ᵥ y.2) + y.1 ⬝ᵥ y.1 := add_le_add hw_c₀ hu_c₀
  let B₂ : ℝ := 1 + ∑ i : Fin k₂, ∑ j : Fin k₂, |N₂ i j|
  have hB₂_pos : 0 < B₂ := zero_lt_one.trans_le (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  let M_lin : ℝ := C_max * ρ ^ 2 * (1 + B₂ ^ 2)
  have hM_lin_pos : 0 < M_lin := by dsimp [M_lin]; positivity
  have hlin_sum_hi : ∀ y : Y,
      V₂ (ρ • (N₂ *ᵥ y.2)) + V₁ (ρ • (N₁ *ᵥ y.1)) ≤ M_lin * ‖y‖ ^ 2 := fun y ↦ by
    have ha₂_norm : ‖ρ • (N₂ *ᵥ y.2)‖ ≤ ρ * B₂ * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
      have h1 := norm_mulVec_le_one_add_sum_abs N₂ y.2
      have h2 : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
      calc ρ * ‖N₂ *ᵥ y.2‖
          ≤ ρ * (B₂ * ‖y.2‖) := mul_le_mul_of_nonneg_left h1 hρ_pos.le
        _ ≤ ρ * (B₂ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hB₂_pos.le) hρ_pos.le
        _ = ρ * B₂ * ‖y‖ := by ring
    have ha₂_V : V₂ (ρ • (N₂ *ᵥ y.2)) ≤ C_max * ρ ^ 2 * B₂ ^ 2 * ‖y‖ ^ 2 := by
      calc V₂ (ρ • (N₂ *ᵥ y.2))
          ≤ C_max * ‖ρ • (N₂ *ᵥ y.2)‖ ^ 2 := hV₂_hi _
        _ ≤ C_max * (ρ * B₂ * ‖y‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg (ρ • (N₂ *ᵥ y.2))) ha₂_norm 2) hC_max_pos.le
        _ = C_max * ρ ^ 2 * B₂ ^ 2 * ‖y‖ ^ 2 := by ring
    have ha₁_V : V₁ (ρ • (N₁ *ᵥ y.1)) ≤ C_max * ρ ^ 2 * ‖y‖ ^ 2 := by
      have hu_nn : 0 ≤ y.1 ⬝ᵥ y.1 := (sq_nonneg _).trans (pi_norm_sq_le_dotProduct y.1)
      have hu_le : ‖y.1‖ ^ 2 ≤ ‖y‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg y.1) (norm_fst_le y) 2
      calc V₁ (ρ • (N₁ *ᵥ y.1))
          = ρ ^ 2 * (V₁ y.1 - y.1 ⬝ᵥ y.1) := hV₁_lin y.1
        _ ≤ ρ ^ 2 * V₁ y.1 := by nlinarith
        _ ≤ ρ ^ 2 * (C_max * ‖y.1‖ ^ 2) := mul_le_mul_of_nonneg_left (hV₁_hi y.1) (by positivity)
        _ ≤ ρ ^ 2 * (C_max * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hu_le hC_max_pos.le) (by positivity)
        _ = C_max * ρ ^ 2 * ‖y‖ ^ 2 := by ring
    calc V₂ (ρ • (N₂ *ᵥ y.2)) + V₁ (ρ • (N₁ *ᵥ y.1))
        ≤ C_max * ρ ^ 2 * B₂ ^ 2 * ‖y‖ ^ 2 + C_max * ρ ^ 2 * ‖y‖ ^ 2 := add_le_add ha₂_V ha₁_V
      _ = M_lin * ‖y‖ ^ 2 := by dsimp [M_lin]; ring
  let q : ℝ := (1 + ρ ^ 2) / 2
  have hq_gt_one : 1 < q := by dsimp [q]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt_one
  have hq_lt_ρ2 : q < ρ ^ 2 := by dsimp [q]; linarith
  let η : ℝ := c₀ / (4 * M_lin)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let K_rem : ℝ := (1 + η⁻¹) * (2 * C_max)
  have hK_rem_pos : 0 < K_rem := by dsimp [K_rem]; positivity
  let ε_r : ℝ := min 1 (c₀ / (4 * K_rem))
  have hε_r_pos : 0 < ε_r := lt_min zero_lt_one (by positivity)
  have hε_r_le_one : ε_r ≤ 1 := min_le_left _ _
  have hε_r_le_K : ε_r ≤ c₀ / (4 * K_rem) := min_le_right _ _
  have hK_ε_sq : K_rem * ε_r ^ 2 ≤ c₀ / 4 := by
    have hsq_le : ε_r ^ 2 ≤ ε_r := by nlinarith
    have hmul1 : K_rem * ε_r ^ 2 ≤ K_rem * (c₀ / (4 * K_rem)) :=
      mul_le_mul_of_nonneg_left (hsq_le.trans hε_r_le_K) hK_rem_pos.le
    have hcancel : K_rem * (c₀ / (4 * K_rem)) = c₀ / 4 := by field_simp [hK_rem_pos.ne']
    rwa [hcancel] at hmul1
  obtain ⟨δ₀, hδ₀_pos, hrem⟩ := Metric.eventually_nhds_iff.mp (hg_deriv.isLittleO.bound hε_r_pos)
  have hstep : ∀ y : Y, ‖y‖ < δ₀ → 0 ≤ W y → q * W y ≤ W (g y) := by
    intro y hy hWy
    let a₁ : Fin k₁ → ℝ := ρ • (N₁ *ᵥ y.1)
    let a₂ : Fin k₂ → ℝ := ρ • (N₂ *ᵥ y.2)
    let r : Y := g y - Glin y
    have hgy : g y = (a₁ + r.1, a₂ + r.2) := by
      have hsum : Glin y + r = g y := add_sub_cancel (Glin y) (g y)
      rw [hGlin y] at hsum
      exact hsum.symm
    have hr_norm : ‖r‖ ≤ ε_r * ‖y‖ := by
      have hdist : dist y 0 < δ₀ := by simpa [dist_zero_right] using hy
      have hb := hrem hdist
      simpa only [hg0, sub_zero] using hb
    have hlo₂ := quad_add_ge_of_posSemidef hP₂_symm hP₂_posDef.posSemidef hη_pos a₂ r.2
    have hhi₁ := quad_add_le_of_posSemidef hP₁_symm hP₁_posDef.posSemidef hη_pos a₁ r.1
    have hW_gy :
        (V₂ a₂ - V₁ a₁) - η * (V₂ a₂ + V₁ a₁) - (1 + η⁻¹) * (V₂ r.2 + V₁ r.1) ≤ W (g y) := by
      dsimp only [W]
      rw [hgy]
      dsimp only [V₁, V₂] at hlo₂ hhi₁ ⊢
      linarith
    have htermA : q * W y + c₀ * ‖y‖ ^ 2 ≤ V₂ a₂ - V₁ a₁ := by
      have hid : V₂ a₂ - V₁ a₁ =
          q * W y + (ρ ^ 2 - q) * W y + ρ ^ 2 * ((N₂ *ᵥ y.2) ⬝ᵥ (N₂ *ᵥ y.2) + y.1 ⬝ᵥ y.1) := by
        dsimp only [a₁, a₂, W]
        rw [hV₂_lin y.2, hV₁_lin y.1]
        ring
      have hnnW : 0 ≤ (ρ ^ 2 - q) * W y := mul_nonneg (by linarith) hWy
      have hcoer := hcoercive y
      have hnn_dot : 0 ≤ (N₂ *ᵥ y.2) ⬝ᵥ (N₂ *ᵥ y.2) + y.1 ⬝ᵥ y.1 :=
        (mul_nonneg hc₀_pos.le (sq_nonneg ‖y‖)).trans hcoer
      have hρ_coer : c₀ * ‖y‖ ^ 2 ≤ ρ ^ 2 * ((N₂ *ᵥ y.2) ⬝ᵥ (N₂ *ᵥ y.2) + y.1 ⬝ᵥ y.1) := by
        calc c₀ * ‖y‖ ^ 2
            ≤ 1 * ((N₂ *ᵥ y.2) ⬝ᵥ (N₂ *ᵥ y.2) + y.1 ⬝ᵥ y.1) := by rwa [one_mul]
          _ ≤ ρ ^ 2 * ((N₂ *ᵥ y.2) ⬝ᵥ (N₂ *ᵥ y.2) + y.1 ⬝ᵥ y.1) :=
              mul_le_mul_of_nonneg_right hρ2_gt.le hnn_dot
      linarith
    have htermB : η * (V₂ a₂ + V₁ a₁) ≤ (c₀ / 4) * ‖y‖ ^ 2 := by
      calc η * (V₂ a₂ + V₁ a₁)
          ≤ (c₀ / (4 * M_lin)) * (M_lin * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hlin_sum_hi y) hη_pos.le
        _ = (c₀ / 4) * ‖y‖ ^ 2 := by field_simp [hM_lin_pos.ne']
    have htermC : (1 + η⁻¹) * (V₂ r.2 + V₁ r.1) ≤ (c₀ / 4) * ‖y‖ ^ 2 := by
      have hr1_sq : ‖r.1‖ ^ 2 ≤ ‖r‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg r.1) (norm_fst_le r) 2
      have hr2_sq : ‖r.2‖ ^ 2 ≤ ‖r‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg r.2) (norm_snd_le r) 2
      have hVr_sum : V₂ r.2 + V₁ r.1 ≤ 2 * C_max * ‖r‖ ^ 2 := by
        have h1 := (hV₁_hi r.1).trans (mul_le_mul_of_nonneg_left hr1_sq hC_max_pos.le)
        have h2 := (hV₂_hi r.2).trans (mul_le_mul_of_nonneg_left hr2_sq hC_max_pos.le)
        linarith
      have hr_sq : ‖r‖ ^ 2 ≤ ε_r ^ 2 * ‖y‖ ^ 2 := by
        have hmul_le := mul_le_mul hr_norm hr_norm (norm_nonneg r) (by positivity)
        simpa [sq, mul_mul_mul_comm] using hmul_le
      calc (1 + η⁻¹) * (V₂ r.2 + V₁ r.1)
          ≤ (1 + η⁻¹) * (2 * C_max * ‖r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hVr_sum (by positivity)
        _ = K_rem * ‖r‖ ^ 2 := by dsimp [K_rem]; ring
        _ ≤ K_rem * (ε_r ^ 2 * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hr_sq hK_rem_pos.le
        _ = (K_rem * ε_r ^ 2) * ‖y‖ ^ 2 := by ring
        _ ≤ (c₀ / 4) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hK_ε_sq (sq_nonneg ‖y‖)
    have hhalf_nn : 0 ≤ (c₀ / 2) * ‖y‖ ^ 2 := by positivity
    linarith
  intro hstab
  rw [isDiscreteLyapunovStable_iff_norm] at hstab
  let ε : ℝ := δ₀ / 2
  have hε_pos : 0 < ε := half_pos hδ₀_pos
  have hε_lt : ε < δ₀ := half_lt_self hδ₀_pos
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hstab ε hε_pos
  let i₀ : Fin k₂ := ⟨0, hk₂⟩
  let s : ℝ := min δ ε / 2
  have hs_pos : 0 < s := half_pos (lt_min hδ_pos hε_pos)
  have hs_lt_δ : s < δ := (half_lt_self (lt_min hδ_pos hε_pos)).trans_le (min_le_left δ ε)
  let y₀ : Y := (0, Pi.single i₀ s)
  have hy₀_norm_le : ‖y₀‖ ≤ s := by
    dsimp only [y₀]
    rw [Prod.norm_def]
    refine max_le (by rw [norm_zero]; exact hs_pos.le) ?_
    change ‖(Pi.single i₀ s : Fin k₂ → ℝ)‖ ≤ s
    refine (pi_norm_le_iff_of_nonneg hs_pos.le).mpr fun j ↦ ?_
    by_cases hj : j = i₀
    · rw [hj, Pi.single_eq_same, Real.norm_eq_abs, abs_of_pos hs_pos]
    · rw [Pi.single_eq_of_ne hj, norm_zero]
      exact hs_pos.le
  have hy₀_lt_δ : ‖y₀ - 0‖ < δ := by
    rw [sub_zero]
    exact hy₀_norm_le.trans_lt hs_lt_δ
  have horbit_ball : ∀ n : ℕ, ‖g^[n] y₀‖ < ε := fun n ↦ by
    simpa only [sub_zero] using hδ_ball y₀ hy₀_lt_δ n
  have hWy₀_pos : 0 < W y₀ := by
    have hs_le_w : s ≤ ‖(Pi.single i₀ s : Fin k₂ → ℝ)‖ := by
      have hi₀ := norm_le_pi_norm (Pi.single i₀ s : Fin k₂ → ℝ) i₀
      simpa only [Pi.single_eq_same, Real.norm_eq_abs, abs_of_pos hs_pos] using hi₀
    have hsq_pos : 0 < ‖(Pi.single i₀ s : Fin k₂ → ℝ)‖ ^ 2 :=
      sq_pos_of_pos (hs_pos.trans_le hs_le_w)
    have hV₁_0 : V₁ 0 = 0 := by simp [V₁]
    dsimp only [W, y₀]
    rw [hV₁_0, sub_zero]
    exact hsq_pos.trans_le (hV₂_lo (Pi.single i₀ s))
  have horbit_W : ∀ n : ℕ, q ^ n * W y₀ ≤ W (g^[n] y₀) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hWn_nn : 0 ≤ W (g^[n] y₀) :=
        (mul_nonneg (pow_nonneg hq_pos.le n) hWy₀_pos.le).trans ih
      have hnorm_δ₀ : ‖g^[n] y₀‖ < δ₀ := (horbit_ball n).trans hε_lt
      rw [Function.iterate_succ_apply', pow_succ']
      calc (q * q ^ n) * W y₀
          = q * (q ^ n * W y₀) := mul_assoc _ _ _
        _ ≤ q * W (g^[n] y₀) := mul_le_mul_of_nonneg_left ih hq_pos.le
        _ ≤ W (g (g^[n] y₀)) := hstep (g^[n] y₀) hnorm_δ₀ hWn_nn
  have horbit_hi : ∀ n : ℕ, W (g^[n] y₀) ≤ C_max * ε ^ 2 := fun n ↦ by
    have h1 : 0 ≤ V₁ (g^[n] y₀).1 := hV₁_nn _
    have h2 : ‖(g^[n] y₀).2‖ ≤ ε := (norm_snd_le _).trans (horbit_ball n).le
    have h2_sq : ‖(g^[n] y₀).2‖ ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (g^[n] y₀).2) h2 2
    have hV₂_n : V₂ (g^[n] y₀).2 ≤ C_max * ε ^ 2 :=
      (hV₂_hi _).trans (mul_le_mul_of_nonneg_left h2_sq hC_max_pos.le)
    dsimp only [W]
    linarith
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually_gt_atTop
      ((C_max * ε ^ 2) / W y₀)).exists
  have hgt : C_max * ε ^ 2 < q ^ N * W y₀ := (div_lt_iff₀ hWy₀_pos).mp hN
  linarith [horbit_W N, horbit_hi N]

end LinearInstabilityHelpers

section MainTheorems

/-- **Discrete-Time Lyapunov First Instability Theorem**: let `E` be a finite-dimensional real
normed space, let `xstar : E` be a fixed point of `f : E → E` with Fréchet derivative
`L : E →L[ℝ] E`, and suppose `L.toLinearMap` admits a complexified spectral value `z` with
`1 < ‖z‖` (without requiring hyperbolicity on the unit circle `‖w‖ = 1`). Then `xstar` is not
discrete-time Lyapunov stable under `f`. -/
theorem not_isDiscreteLyapunovStable_of_hasFDerivAt_exists_norm_gt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {xstar : E} {L : E →L[ℝ] E}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar)
    (hun : ∃ z ∈ complexifiedSpectrum L.toLinearMap, 1 < ‖z‖) :
    ¬ IsDiscreteLyapunovStable f xstar := by
  obtain ⟨z₀, hz₀, hz₀_gt⟩ := hun
  obtain ⟨k₁, k₂, ρ, N₁, N₂, phi, hk₂, hρ, hN₁, hdet₂, hN₂_inv, hconj_L⟩ :=
    exists_rescaled_schur_splitting L hz₀ hz₀_gt
  let Y := (Fin k₁ → ℝ) × (Fin k₂ → ℝ)
  let g : Y → Y := fun y ↦ phi.symm (f (phi y + xstar) - xstar)
  let Glin : Y →L[ℝ] Y := (phi.symm : E →L[ℝ] Y).comp (L.comp (phi : Y →L[ℝ] E))
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [map_zero, zero_add, hfix, sub_self, map_zero]
  have hg_deriv : HasFDerivAt g Glin 0 := by
    let h_in : Y → E := fun y ↦ phi y + xstar
    let h_mid : E → E := fun x ↦ f x - xstar
    have hin : HasFDerivAt h_in (phi : Y →L[ℝ] E) 0 :=
      (phi : Y →L[ℝ] E).hasFDerivAt.add_const xstar
    have hmid : HasFDerivAt h_mid L (h_in 0) := by
      simpa only [h_in, h_mid, map_zero, zero_add] using hf.sub_const xstar
    have hmid_in : HasFDerivAt (h_mid ∘ h_in) (L.comp (phi : Y →L[ℝ] E)) 0 :=
      hmid.comp (0 : Y) hin
    have hout : HasFDerivAt (phi.symm : E →L[ℝ] Y) (phi.symm : E →L[ℝ] Y) ((h_mid ∘ h_in) 0) :=
      (phi.symm : E →L[ℝ] Y).hasFDerivAt
    exact hout.comp (0 : Y) hmid_in
  let τ : Y ≃ₜ E := phi.toHomeomorph.trans (Homeomorph.addRight xstar)
  have hsemiconj : Function.Semiconj τ g f := fun y ↦ by
    change phi (phi.symm (f (phi y + xstar) - xstar)) + xstar = f (phi y + xstar)
    rw [phi.apply_symm_apply, sub_add_cancel]
  have hτ0 : τ 0 = xstar := by
    change phi 0 + xstar = xstar
    rw [map_zero, zero_add]
  intro hstab
  have hstab_g : IsDiscreteLyapunovStable g 0 :=
    (isDiscreteLyapunovStable_homeomorph_iff τ hsemiconj).mp (hτ0.symm ▸ hstab)
  exact not_isDiscreteLyapunovStable_product_rescaled hk₂ hρ hN₁ hdet₂ hN₂_inv hg0 hg_deriv
    (fun y ↦ hconj_L y) hstab_g

/-- **Discrete-Time Lyapunov First Instability Theorem (local asymptotic stability)**: under the
hypotheses of `Dynamics.not_isDiscreteLyapunovStable_of_hasFDerivAt_exists_norm_gt_one`, `xstar` is
not discrete-time locally asymptotically stable under `f`. -/
theorem not_isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_exists_norm_gt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {xstar : E} {L : E →L[ℝ] E}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar)
    (hun : ∃ z ∈ complexifiedSpectrum L.toLinearMap, 1 < ‖z‖) :
    ¬ IsDiscreteLocallyAsymptoticallyStable f xstar :=
  fun h ↦ not_isDiscreteLyapunovStable_of_hasFDerivAt_exists_norm_gt_one hfix hf hun
    h.isDiscreteLyapunovStable

/-- **Matrix-representation Discrete-Time Lyapunov First Instability Theorem** (general
`ContinuousLinearMap` form with `∀ v, L v = J *ᵥ v`, matching `Stability.lean`): if
`f xstar = xstar`, `HasFDerivAt f L xstar` with `L v = J *ᵥ v`, and `J.charpoly` has a complex root
`z` with `1 < ‖z‖`, then `xstar` is not discrete-time Lyapunov stable under `f`. -/
theorem not_isDiscreteLyapunovStable_of_hasFDerivAt_of_exists_norm_gt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ v, L v = J *ᵥ v)
    (hun : ∃ z : ℂ, Polynomial.aeval z J.charpoly = 0 ∧ 1 < ‖z‖) :
    ¬ IsDiscreteLyapunovStable f xstar := by
  have hlin : L.toLinearMap = Matrix.toLin' J := LinearMap.ext hLJ
  obtain ⟨z, hz, hgt⟩ := hun
  refine not_isDiscreteLyapunovStable_of_hasFDerivAt_exists_norm_gt_one hfix hf ⟨z, ?_, hgt⟩
  rw [hlin, mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly]
  exact hz

/-- **Matrix-representation Discrete-Time Lyapunov First Instability Theorem** (local asymptotic
stability, `∀ v, L v = J *ᵥ v` form). -/
theorem not_isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_of_exists_norm_gt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ v, L v = J *ᵥ v)
    (hun : ∃ z : ℂ, Polynomial.aeval z J.charpoly = 0 ∧ 1 < ‖z‖) :
    ¬ IsDiscreteLocallyAsymptoticallyStable f xstar :=
  fun h ↦ not_isDiscreteLyapunovStable_of_hasFDerivAt_of_exists_norm_gt_one hfix hf hLJ hun
    h.isDiscreteLyapunovStable

/-- **Matrix-Jacobian Discrete-Time Lyapunov First Instability Theorem on `ι → ℝ`**: if
`f xstar = xstar`, `HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar`, and
`J.charpoly` admits a complex root `z` with `1 < ‖z‖`, then `xstar` is not discrete-time Lyapunov
stable under `f`. -/
theorem not_isDiscreteLyapunovStable_of_hasFDerivAt_matrix_exists_norm_gt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar)
    (hf : HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar)
    (hun : ∃ z : ℂ, Polynomial.aeval z J.charpoly = 0 ∧ 1 < ‖z‖) :
    ¬ IsDiscreteLyapunovStable f xstar :=
  not_isDiscreteLyapunovStable_of_hasFDerivAt_of_exists_norm_gt_one hfix hf (fun _ ↦ rfl) hun

/-- **Matrix-Jacobian Discrete-Time Lyapunov First Instability Theorem on `ι → ℝ`** (local
asymptotic stability). -/
theorem not_isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_exists_norm_gt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar)
    (hf : HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar)
    (hun : ∃ z : ℂ, Polynomial.aeval z J.charpoly = 0 ∧ 1 < ‖z‖) :
    ¬ IsDiscreteLocallyAsymptoticallyStable f xstar :=
  fun h ↦ not_isDiscreteLyapunovStable_of_hasFDerivAt_matrix_exists_norm_gt_one hfix hf hun
    h.isDiscreteLyapunovStable

/-- **Planar `Fin 2 → ℝ` Jury-violation instability theorem** (`∀ v, L v = J *ᵥ v` form): if
`f : (Fin 2 → ℝ) → (Fin 2 → ℝ)` fixes `xstar`, has Fréchet derivative `L` represented by `J` at
`xstar`, and `1 - J.trace + J.det < 0 ∨ 1 + J.trace + J.det < 0 ∨ 1 < |J.det|`, then `xstar` is not
discrete-time Lyapunov stable under `f`. -/
theorem not_isDiscreteLyapunovStable_fin_two_of_hasFDerivAt_of_violation
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {xstar : Fin 2 → ℝ}
    {L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ v, L v = J *ᵥ v)
    (hviol : 1 - J.trace + J.det < 0 ∨ 1 + J.trace + J.det < 0 ∨ 1 < |J.det|) :
    ¬ IsDiscreteLyapunovStable f xstar :=
  not_isDiscreteLyapunovStable_of_hasFDerivAt_of_exists_norm_gt_one hfix hf hLJ
    (Matrix.exists_norm_gt_one_of_fin_two_of_violation J hviol)

/-- **Planar `Fin 2 → ℝ` Jury-violation instability theorem**: if `f : (Fin 2 → ℝ) → (Fin 2 → ℝ)`
fixes `xstar`, has Jacobian matrix `J` at `xstar`, and satisfies
`1 - J.trace + J.det < 0 ∨ 1 + J.trace + J.det < 0 ∨ 1 < |J.det|`, then `xstar` is not
discrete-time Lyapunov stable under `f`. -/
theorem not_isDiscreteLyapunovStable_fin_two_of_hasFDerivAt_violation
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {xstar : Fin 2 → ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : f xstar = xstar)
    (hf : HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar)
    (hviol : 1 - J.trace + J.det < 0 ∨ 1 + J.trace + J.det < 0 ∨ 1 < |J.det|) :
    ¬ IsDiscreteLyapunovStable f xstar :=
  not_isDiscreteLyapunovStable_fin_two_of_hasFDerivAt_of_violation hfix hf (fun _ ↦ rfl) hviol

/-- **Planar `Fin 2 → ℝ` Jury-violation local asymptotic instability theorem**. -/
theorem not_isDiscreteLocallyAsymptoticallyStable_fin_two_of_hasFDerivAt_violation
    {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {xstar : Fin 2 → ℝ} {J : Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : f xstar = xstar)
    (hf : HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar)
    (hviol : 1 - J.trace + J.det < 0 ∨ 1 + J.trace + J.det < 0 ∨ 1 < |J.det|) :
    ¬ IsDiscreteLocallyAsymptoticallyStable f xstar :=
  fun h ↦ not_isDiscreteLyapunovStable_fin_two_of_hasFDerivAt_violation hfix hf hviol
    h.isDiscreteLyapunovStable

end MainTheorems

/-! ### 4. Non-hyperbolic nonlinear instability and unit-circle sharpness witnesses -/

section Witnesses

private def nonhyperbolicJac : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1

private lemma hasFDerivAt_nonhyperbolicQuadratic_zero :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ ![2 * x 0 + x 1 ^ 2, x 1])
      (Matrix.mulVecLin nonhyperbolicJac).toContinuousLinearMap 0 := by
  let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 1 ^ 2, 0]
  have hQ : HasFDerivAt Q (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) 0 := by
    have hp₁ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2)).hasFDerivAt
      (x := (0 : Fin 2 → ℝ))
    have hsq : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1 ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
      simpa [pow_two] using hp₁.fun_mul hp₁
    refine hasFDerivAt_pi'.mpr fun i ↦ ?_
    fin_cases i
    · simpa [Q] using hsq
    · simpa [Q] using hasFDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ)
  have heq : (fun x : Fin 2 → ℝ ↦ ![2 * x 0 + x 1 ^ 2, x 1]) =
      fun x ↦ (Matrix.mulVecLin nonhyperbolicJac).toContinuousLinearMap x + Q x := by
    ext x i
    fin_cases i <;> simp [Q, nonhyperbolicJac, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  simpa using ((Matrix.mulVecLin nonhyperbolicJac).toContinuousLinearMap).hasFDerivAt.add hQ

/-- **Non-hyperbolic fixed-point witness on `Fin 2 → ℝ`**: the nonlinear map
`fun x : Fin 2 → ℝ ↦ ![2 * x 0 + x 1 ^ 2, x 1]` fixes `0` and has eigenvalue `1` on the unit circle
(`‖(1 : ℂ)‖ = 1`), so `0` is a discrete-time nonhyperbolic fixed point. -/
theorem isDiscreteNonhyperbolicPt_nonhyperbolicQuadratic_finTwo :
    IsDiscreteNonhyperbolicPt (fun x : Fin 2 → ℝ ↦ ![2 * x 0 + x 1 ^ 2, x 1]) 0 := by
  have hf := hasFDerivAt_nonhyperbolicQuadratic_zero
  refine ⟨by ext i; fin_cases i <;> simp, hf.differentiableAt, ?_⟩
  rw [hf.fderiv, isDiscreteNonhyperbolic_iff]
  refine ⟨((1 : ℝ) : ℂ), ?_, by simp⟩
  have hlin : ((Matrix.mulVecLin nonhyperbolicJac).toContinuousLinearMap).toLinearMap =
      Matrix.toLin' nonhyperbolicJac := rfl
  rw [hlin, real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec]
  refine ⟨![0, 1], fun h0 ↦ ?_, ?_⟩
  · have h1 : (![(0 : ℝ), 1] : Fin 2 → ℝ) 1 = 0 := congr_fun h0 1
    norm_num at h1
  · ext i
    fin_cases i <;> simp [nonhyperbolicJac, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Non-hyperbolic nonlinear instability witness on `Fin 2 → ℝ`**: despite having neutral
eigenvalue `1` on the unit circle, `fun x : Fin 2 → ℝ ↦ ![2 * x 0 + x 1 ^ 2, x 1]` is not
discrete-time Lyapunov stable at `0` because its second eigenvalue is `2 > 1`. -/
theorem not_isDiscreteLyapunovStable_nonhyperbolicQuadratic_finTwo :
    ¬ IsDiscreteLyapunovStable (fun x : Fin 2 → ℝ ↦ ![2 * x 0 + x 1 ^ 2, x 1]) 0 := by
  have hfix : (fun x : Fin 2 → ℝ ↦ ![2 * x 0 + x 1 ^ 2, x 1]) 0 = 0 := by
    ext i; fin_cases i <;> simp
  have hdet : nonhyperbolicJac.det = 2 := by
    rw [Matrix.det_fin_two]; norm_num [nonhyperbolicJac]
  exact not_isDiscreteLyapunovStable_fin_two_of_hasFDerivAt_violation hfix
    hasFDerivAt_nonhyperbolicQuadratic_zero (Or.inr (Or.inr (by rw [hdet]; norm_num)))

private def quarterTurnMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0

private lemma hasFDerivAt_quarterTurn_zero :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0])
      (Matrix.mulVecLin quarterTurnMat).toContinuousLinearMap 0 := by
  have heq : (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) =
      (Matrix.mulVecLin quarterTurnMat).toContinuousLinearMap := by
    ext x i
    fin_cases i <;> simp [quarterTurnMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]
  exact ((Matrix.mulVecLin quarterTurnMat).toContinuousLinearMap).hasFDerivAt

private lemma norm_quarterTurn_eq (x : Fin 2 → ℝ) :
    ‖(![-x 1, x 0] : Fin 2 → ℝ)‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_
    fin_cases i
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (![-x 1, x 0] : Fin 2 → ℝ))).mpr fun i ↦ ?_
    fin_cases i
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![-x 1, x 0] : Fin 2 → ℝ) 1
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm (![-x 1, x 0] : Fin 2 → ℝ) 0

/-- **Unit-circle pure-rotation spectral witness on `Fin 2 → ℝ`**: the quarter-turn rotation
`fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]` has eigenvalues `±i` on the unit circle (`‖Complex.I‖ = 1`), so
`0` is discrete-time nonhyperbolic and has no eigenvalue outside the closed unit disk. -/
theorem isDiscreteNonhyperbolicPt_quarterTurn_finTwo :
    IsDiscreteNonhyperbolicPt (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) 0 ∧
      ∀ z ∈ complexifiedSpectrum
        (fderiv ℝ (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) 0).toLinearMap, ‖z‖ ≤ 1 := by
  have hf := hasFDerivAt_quarterTurn_zero
  have hlin : ((Matrix.mulVecLin quarterTurnMat).toContinuousLinearMap).toLinearMap =
      Matrix.toLin' quarterTurnMat := rfl
  have hchar : quarterTurnMat.charpoly = X ^ 2 + 1 := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num [quarterTurnMat]
  refine ⟨⟨by ext i; fin_cases i <;> simp, hf.differentiableAt, ?_⟩, ?_⟩
  · rw [hf.fderiv, hlin, isDiscreteNonhyperbolic_iff]
    refine ⟨Complex.I, ?_, Complex.norm_I⟩
    rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar]
    simp [Complex.I_sq]
  · intro z hz
    rw [hf.fderiv, hlin, mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hchar] at hz
    have hclosed : (X ^ 2 + C (0 : ℝ) * X + C (1 : ℝ)).HasRootsInClosedUnitDisk := by
      rw [Polynomial.hasRootsInClosedUnitDisk_quadratic_iff]; norm_num
    rw [C_0, zero_mul, add_zero, C_1, Polynomial.hasRootsInClosedUnitDisk_iff] at hclosed
    exact hclosed z hz

/-- **Unit-circle pure-rotation stability sharpness witness on `Fin 2 → ℝ`**: the quarter-turn
rotation `fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]` is discrete-time Lyapunov stable at `0`, demonstrating
that eigenvalues on the unit circle `‖z‖ = 1` without `1 < ‖z₀‖` do not force instability. -/
theorem isDiscreteLyapunovStable_quarterTurn_finTwo :
    IsDiscreteLyapunovStable (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) 0 := by
  have hiter : ∀ (n : ℕ) (x : Fin 2 → ℝ),
      ‖(fun y : Fin 2 → ℝ ↦ ![-y 1, y 0])^[n] x‖ = ‖x‖ := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', norm_quarterTurn_eq, ih x]
  rw [isDiscreteLyapunovStable_iff_norm]
  intro ε hε
  refine ⟨ε, hε, fun x hx n ↦ ?_⟩
  simpa only [sub_zero, hiter n x] using hx

/-- **Unit-circle pure-rotation non-asymptotic sharpness witness on `Fin 2 → ℝ`**: although
Lyapunov stable at `0`, the quarter-turn rotation `fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]` is not
discrete-time locally asymptotically stable at `0`. -/
theorem not_isDiscreteLocallyAsymptoticallyStable_quarterTurn_finTwo :
    ¬ IsDiscreteLocallyAsymptoticallyStable (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) 0 := by
  have hiter : ∀ (n : ℕ) (x : Fin 2 → ℝ),
      ‖(fun y : Fin 2 → ℝ ↦ ![-y 1, y 0])^[n] x‖ = ‖x‖ := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', norm_quarterTurn_eq, ih x]
  rw [isDiscreteLocallyAsymptoticallyStable_iff_norm]
  rintro ⟨_, r, hr_pos, hattr⟩
  let x₀ : Fin 2 → ℝ := ![r / 2, 0]
  have hx₀_norm : ‖x₀‖ = r / 2 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      fin_cases i
      · change ‖r / 2‖ ≤ r / 2
        rw [Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
      · change ‖(0 : ℝ)‖ ≤ r / 2
        rw [norm_zero]; exact (half_pos hr_pos).le
    · have h0 := norm_le_pi_norm x₀ 0
      change ‖r / 2‖ ≤ ‖x₀‖ at h0
      rwa [Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)] at h0
  have hx₀_lt : ‖x₀ - 0‖ < r := by rw [sub_zero, hx₀_norm]; exact half_lt_self hr_pos
  have hlim := hattr x₀ hx₀_lt
  have hconst : (fun n : ℕ ↦ ‖(fun y : Fin 2 → ℝ ↦ ![-y 1, y 0])^[n] x₀ - 0‖) =
      fun _ : ℕ ↦ r / 2 := by
    ext n
    rw [sub_zero, hiter n x₀, hx₀_norm]
  rw [hconst] at hlim
  have heq : r / 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith [half_pos hr_pos]

end Witnesses

end Dynamics
