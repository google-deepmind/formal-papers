/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Abscissa, Perron–Frobenius Shift, Exponential Growth, and Comparison for Metzler Matrices

This module develops the Perron–Frobenius shift, exponential growth, and continuous-time
differential comparison theory for real Metzler (essentially nonnegative) matrices on finite index
types inside `namespace PaperLib.Matrix`, building on `Matrix.spectralAbscissa` from
`PaperLib.Analysis.Matrix.TransientGrowth.Basic`. All results are proved unconditionally under
standard Lean axioms:

1. **Real-matrix spectral abscissa bounds**: $L^\infty$ operator-norm bound on complex eigenvalues
   (`PaperLib.Matrix.norm_le_opNorm_of_mem_spectrum`) and `IsGreatest` characterization of
   `Matrix.spectralAbscissa` on `spectrum ℂ (A.map Complex.ofReal)`
   (`PaperLib.Matrix.isGreatest_spectralAbscissa`).
2. **Perron–Frobenius shift theorem for Metzler matrices**: identification of the spectral abscissa
   of any entrywise nonnegative matrix with its real Perron root
   (`PaperLib.Matrix.IsEntrywiseNonneg.spectralAbscissa_eq_perronRoot`), the shift identity
   `A.spectralAbscissa = Matrix.perronRoot (A + α • 1) - α` whenever
   `(A + α • 1).IsEntrywiseNonneg`
   (`PaperLib.Matrix.spectralAbscissa_eq_perronRoot_add_smul_one_sub`), existence of a dominant real
   eigenvalue `Complex.ofReal A.spectralAbscissa ∈ spectrum ℂ (A.map Complex.ofReal)`
   (`PaperLib.Matrix.IsMetzler.ofReal_spectralAbscissa_mem_spectrum`), and existence of a nonzero
   nonnegative eigenvector for `A.spectralAbscissa`
   (`PaperLib.Matrix.IsMetzler.exists_nonneg_mulVec_eq_spectralAbscissa`).
3. **Entrywise exponential growth bound**: for any Metzler matrix `A` on a nonempty finite index
   type and every `ε > 0`, existence of `C > 0` such that
   `0 ≤ NormedSpace.exp (t • A) i j ≤ C * Real.exp ((A.spectralAbscissa + ε) * t)` for all
   `t ≥ 0` and all `i j : n` (`PaperLib.Matrix.IsMetzler.exists_exp_apply_le`).
4. **Metzler differential inequality comparison**: if `A.IsMetzler`, `0 ≤ T`, `z` is differentiable
   on `[0, T]` with derivative `z'`, and `z' t i ≤ (A *ᵥ z t) i` for all `t ∈ [0, T]` and `i`, then
   `z T i ≤ (NormedSpace.exp (T • A) *ᵥ z 0) i` for all `i`
   (`PaperLib.Matrix.IsMetzler.mulVec_le_exp_mulVec_of_deriv_le`), together with the reverse lower
   comparison and linear ODE solution identity.
5. **Concrete `Fin 2` non-vacuity and sharpness witnesses**: a Hurwitz-stable symmetric Metzler
   matrix with `spectralAbscissa = -1 < 0 < perronRoot`, a nilpotent Metzler matrix showing that the
   `+ ε` margin in the exponential growth bound cannot be dropped, and a non-Metzler `2 × 2` matrix
   violating differential inequality comparison.

## Main results

* `PaperLib.Matrix.norm_le_opNorm_of_mem_spectrum`,
  `PaperLib.Matrix.isGreatest_spectralAbscissa`.
* `PaperLib.Matrix.IsEntrywiseNonneg.spectralAbscissa_eq_perronRoot`,
  `PaperLib.Matrix.spectralAbscissa_eq_perronRoot_add_smul_one_sub`,
  `PaperLib.Matrix.IsMetzler.ofReal_spectralAbscissa_mem_spectrum`,
  `PaperLib.Matrix.IsMetzler.exists_nonneg_mulVec_eq_spectralAbscissa`.
* `PaperLib.Matrix.IsMetzler.exp_nonneg`, `PaperLib.Matrix.IsMetzler.exists_exp_apply_le`.
* `PaperLib.Matrix.IsMetzler.mulVec_le_exp_mulVec_of_deriv_le`,
  `PaperLib.Matrix.IsMetzler.exp_mulVec_le_of_le_deriv`,
  `PaperLib.Matrix.eq_exp_mulVec_of_hasDerivAt`.
* `PaperLib.Matrix.exists_isMetzler_spectralAbscissa_neg_fin_two`,
  `PaperLib.Matrix.exists_isMetzler_exp_growth_sharp_fin_two`,
  `PaperLib.Matrix.exists_not_isMetzler_deriv_comparison_fails_fin_two`.

## References

* L. Farina and S. Rinaldi, *Positive Linear Systems: Theory and Applications*, Wiley, 2000,
  doi:10.1002/9781118033029, ISBN 978-0-471-38456-4.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  doi:10.1137/1.9781611971262, ISBN 978-0-89871-321-3.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  doi:10.1017/cbo9780511840371, ISBN 978-0-521-30587-7.
* C. Briat, *Sign properties of Metzler matrices with applications*, Linear Algebra Appl. (2016),
  doi:10.1016/j.laa.2016.11.011.
* Yusuke Ide, Takashi Komatsu, Norio Konno, Iwao Sato, *Metzler/Zeta Correspondence*,
  arXiv:2205.00457 (2022) (source licensed under CC0 1.0).

## Tags

Metzler matrix, spectral abscissa, Perron root, matrix exponential, differential inequality,
comparison principle
-/

public section

open Filter
open scoped Matrix NNReal ENNReal Topology

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Spectral abscissa real-matrix bridge -/

section SpectralAbscissa

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every complex eigenvalue `μ` of a real matrix `A` has modulus bounded by the `L^∞` operator
norm of `A`. -/
theorem norm_le_opNorm_of_mem_spectrum {A : Matrix n n ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ (open scoped Matrix.Norms.Operator in ‖A‖) := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨z, hz, hAz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
  have hne_univ : (Finset.univ : Finset n).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun k : n ↦ ‖z k‖) hne_univ
  have hzi_pos : 0 < ‖z i‖ :=
    (norm_pos_iff.mpr hi₀).trans_le (hi_max i₀ (Finset.mem_univ i₀))
  have hmul : ‖μ‖ * ‖z i‖ ≤ ‖A‖ * ‖z i‖ := by
    calc ‖μ‖ * ‖z i‖ = ‖(μ • z) i‖ := by rw [Pi.smul_apply, norm_smul]
      _ = ‖((A.map Complex.ofReal) *ᵥ z) i‖ := by rw [hAz]
      _ = ‖∑ j : n, (A i j : ℂ) * z j‖ := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : n, ‖(A i j : ℂ) * z j‖ := norm_sum_le _ _
      _ ≤ ∑ j : n, ‖(A i j : ℂ)‖ * ‖z i‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j : n, ‖A i j‖) * ‖z i‖ := by
          rw [← Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.norm_real]
      _ ≤ ‖A‖ * ‖z i‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hzi_pos.le
          rw [Matrix.linfty_opNorm_def]
          have hrow : ∑ j : n, ‖A i j‖ = ((∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ) := by
            rw [NNReal.coe_sum]
            rfl
          rw [hrow]
          exact NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun k : n ↦ ∑ j : n, ‖A k j‖₊) (Finset.mem_univ i))
  exact le_of_mul_le_mul_right hmul hzi_pos

/-- On a nonempty finite index type, `A.spectralAbscissa` is the greatest real part among all
complex eigenvalues in `spectrum ℂ (A.map Complex.ofReal)`. -/
theorem isGreatest_spectralAbscissa [Nonempty n] (A : Matrix n n ℝ) :
    IsGreatest {x : ℝ | ∃ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ.re = x}
      A.spectralAbscissa := by
  obtain ⟨μ₀, hμ₀, hre₀⟩ := exists_mem_spectrum_re_eq_spectralAbscissa A
  refine ⟨⟨μ₀, (Matrix.toComplex_real A).symm ▸ hμ₀, hre₀⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact re_le_spectralAbscissa ((Matrix.toComplex_real A).symm ▸ hμ)

private theorem mem_spectrum_add_smul_one_iff (A : Matrix n n ℝ) (α : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((A + α • (1 : Matrix n n ℝ)).map Complex.ofReal) ↔
      μ - (α : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  simp only [mem_spectrum_iff_exists_mulVec_eq_smul]
  have hmap : (A + α • (1 : Matrix n n ℝ)).map Complex.ofReal =
      A.map Complex.ofReal + (α : ℂ) • (1 : Matrix n n ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hmap]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
  constructor
  · intro h
    exact eq_sub_of_add_eq h
  · intro h
    rw [h, sub_add_cancel]

end SpectralAbscissa

/-! ### 2. Perron–Frobenius shift theorem for Metzler matrices -/

section PerronShift

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For an entrywise nonnegative real matrix `B` on a nonempty finite index type, the spectral
abscissa equals the real Perron root `perronRoot B`, and `Complex.ofReal (perronRoot B)` belongs to
`spectrum ℂ (B.map Complex.ofReal)`. -/
theorem IsEntrywiseNonneg.spectralAbscissa_eq_perronRoot [Nonempty n] {B : Matrix n n ℝ}
    (hB : B.IsEntrywiseNonneg) :
    B.spectralAbscissa = perronRoot B ∧
      Complex.ofReal (perronRoot B) ∈ spectrum ℂ (B.map Complex.ofReal) := by
  obtain ⟨r, hr, hsrad, v, _, hv0, hBv⟩ := exists_mulVec_eq_smul_of_nonneg hB
  have hperron : perronRoot B = r := by
    rw [perronRoot_def, hsrad, ENNReal.toReal_ofReal hr]
  have hspec_r : Complex.ofReal r ∈ spectrum ℂ (B.map Complex.ofReal) := by
    rw [mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨fun i ↦ (v i : ℂ), ?_, ?_⟩
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
      exact fun h ↦ hi₀ (Complex.ofReal_injective (congrFun h i₀))
    · ext i
      simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hBv i)
  have hge : r ≤ B.spectralAbscissa := by
    have h := re_le_spectralAbscissa ((Matrix.toComplex_real B).symm ▸ hspec_r)
    simpa using h
  have hle : B.spectralAbscissa ≤ r := by
    obtain ⟨μ, hμ, hre⟩ := exists_mem_spectrum_re_eq_spectralAbscissa B
    rw [Matrix.toComplex_real] at hμ
    have hmod_le : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (B.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le μ hμ le_rfl
    rw [hsrad, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      ENNReal.ofReal_le_ofReal_iff hr] at hmod_le
    have hre_le : μ.re ≤ ‖μ‖ := (Complex.abs_re_le_norm μ).trans' (le_abs_self μ.re)
    linarith
  rw [hperron]
  exact ⟨le_antisymm hle hge, hspec_r⟩

/-- **Perron–Frobenius shift theorem for Metzler matrices**: whenever `A + α • 1` is entrywise
nonnegative, `A.spectralAbscissa = perronRoot (A + α • 1) - α` and
`Complex.ofReal A.spectralAbscissa ∈ spectrum ℂ (A.map Complex.ofReal)`. -/
theorem spectralAbscissa_eq_perronRoot_add_smul_one_sub [Nonempty n] {A : Matrix n n ℝ} {α : ℝ}
    (hB : (A + α • (1 : Matrix n n ℝ)).IsEntrywiseNonneg) :
    A.spectralAbscissa = perronRoot (A + α • (1 : Matrix n n ℝ)) - α ∧
      Complex.ofReal A.spectralAbscissa ∈ spectrum ℂ (A.map Complex.ofReal) := by
  obtain ⟨habs, _⟩ := IsEntrywiseNonneg.spectralAbscissa_eq_perronRoot hB
  have hshift : (A + α • (1 : Matrix n n ℝ)).spectralAbscissa = A.spectralAbscissa + α := by
    simpa using Matrix.spectralAbscissa_add_ofReal_smul_one A α
  have heq : A.spectralAbscissa = perronRoot (A + α • (1 : Matrix n n ℝ)) - α := by linarith
  refine ⟨heq, ?_⟩
  have hspec' : Complex.ofReal (A.spectralAbscissa + α) ∈
      spectrum ℂ ((A + α • (1 : Matrix n n ℝ)).map Complex.ofReal) := by
    rwa [← hshift, habs]
  rw [mem_spectrum_add_smul_one_iff] at hspec'
  simpa using hspec'

/-- Every real Metzler matrix on a nonempty finite index type admits its spectral abscissa as a
real eigenvalue in `spectrum ℂ (A.map Complex.ofReal)`. -/
theorem IsMetzler.ofReal_spectralAbscissa_mem_spectrum [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsMetzler) :
    Complex.ofReal A.spectralAbscissa ∈ spectrum ℂ (A.map Complex.ofReal) := by
  obtain ⟨α, _, hB⟩ := (isMetzler_iff_exists_add_smul_one_nonneg A).mp hA
  exact (spectralAbscissa_eq_perronRoot_add_smul_one_sub hB).2

/-- Every real Metzler matrix on a nonempty finite index type admits a nonzero entrywise
nonnegative real eigenvector for the eigenvalue `A.spectralAbscissa`. -/
theorem IsMetzler.exists_nonneg_mulVec_eq_spectralAbscissa [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsMetzler) :
    ∃ v : n → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧ A *ᵥ v = A.spectralAbscissa • v := by
  obtain ⟨α, _, hB⟩ := (isMetzler_iff_exists_add_smul_one_nonneg A).mp hA
  obtain ⟨r, hr, hsrad, v, hv, hv0, hBv⟩ := exists_mulVec_eq_smul_of_nonneg hB
  have hperron : perronRoot (A + α • (1 : Matrix n n ℝ)) = r := by
    rw [perronRoot_def, hsrad, ENNReal.toReal_ofReal hr]
  have habs : A.spectralAbscissa = r - α := by
    rw [(spectralAbscissa_eq_perronRoot_add_smul_one_sub hB).1, hperron]
  refine ⟨v, hv, hv0, ?_⟩
  have h1 : A *ᵥ v + α • v = r • v := by
    simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hBv
  rw [habs, sub_smul]
  exact eq_sub_of_add_eq h1

end PerronShift

/-! ### 3. Entrywise exponential growth bound for Metzler matrices -/

section ExponentialGrowth

private theorem perronRoot_smul_of_nonneg {n : Type*} [Fintype n] {B : Matrix n n ℝ} {c : ℝ}
    (hc : 0 ≤ c) : perronRoot (c • B) = c * perronRoot B := by
  classical
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedSpace ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedSpace
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  have hmap : (c • B).map Complex.ofReal = (c : ℂ) • B.map Complex.ofReal := by
    ext i j; simp
  rw [hmap]
  have hlim1 : Tendsto (fun k : ℕ ↦ ‖((c : ℂ) • B.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹)
      atTop (𝓝 (gelfandRadius ((c : ℂ) • B.map Complex.ofReal))) :=
    tendsto_gelfandRadius _
  have hlim2 : Tendsto (fun k : ℕ ↦ c * ‖(B.map Complex.ofReal) ^ k‖ ^ (k : ℝ)⁻¹)
      atTop (𝓝 (c * gelfandRadius (B.map Complex.ofReal))) :=
    (tendsto_gelfandRadius (B.map Complex.ofReal)).const_mul c
  refine tendsto_nhds_unique_of_eventuallyEq hlim1 hlim2 ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc,
    Real.mul_rpow (pow_nonneg hc k) (norm_nonneg _), Real.pow_rpow_inv_natCast hc hk]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise nonnegativity of `NormedSpace.exp (t • A)` for `t ≥ 0` when `A` is Metzler. -/
theorem IsMetzler.exp_nonneg {A : Matrix n n ℝ} (hA : A.IsMetzler) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • A)).IsEntrywiseNonneg :=
  (isMetzler_iff_forall_exp_nonneg A).mp hA t ht

/-- **Entrywise exponential growth bound for Metzler matrices**: for any Metzler matrix `A` on a
nonempty finite index type and any `ε > 0`, there exists `C > 0` such that for all `t ≥ 0` and all
`i, j : n`,
`0 ≤ NormedSpace.exp (t • A) i j ≤ C * Real.exp ((A.spectralAbscissa + ε) * t)`. -/
theorem IsMetzler.exists_exp_apply_le [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsMetzler)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ i j : n,
      0 ≤ NormedSpace.exp (t • A) i j ∧
        NormedSpace.exp (t • A) i j ≤ C * Real.exp ((A.spectralAbscissa + ε) * t) := by
  -- Step 1: Shift `A` to a nonnegative matrix `B = A + α • 1` and apply Gelfand decay to `θ⁻¹ • B`.
  obtain ⟨α, _, hB⟩ := (isMetzler_iff_exists_add_smul_one_nonneg A).mp hA
  set B : Matrix n n ℝ := A + α • (1 : Matrix n n ℝ)
  have habs : A.spectralAbscissa = perronRoot B - α :=
    (spectralAbscissa_eq_perronRoot_add_smul_one_sub hB).1
  have hr_nn : 0 ≤ perronRoot B := perronRoot_nonneg B
  set θ : ℝ := perronRoot B + ε
  have hθ_pos : 0 < θ := by linarith
  have hlt1 : perronRoot (θ⁻¹ • B) < 1 := by
    rw [perronRoot_smul_of_nonneg (inv_nonneg.mpr hθ_pos.le), inv_mul_lt_one₀ hθ_pos]
    linarith
  obtain ⟨C, hC, ρ, ⟨hρ_pos, hρ_lt⟩, hpow⟩ := exists_norm_pow_le_of_perronRoot_lt hlt1
  refine ⟨C, hC, fun t ht i j ↦ ⟨IsMetzler.exp_nonneg hA ht i j, ?_⟩⟩
  -- Step 2: Bound `NormedSpace.exp (t • B) i j ≤ C * Real.exp (θ * t)` termwise via power series.
  have hpowB (k : ℕ) : (B ^ k) i j ≤ C * θ ^ k := by
    have hnn_k : 0 ≤ (B ^ k) i j := pow_apply_nonneg hB k i j
    have hscaled : ((θ⁻¹ • B) ^ k) i j = (θ⁻¹) ^ k * (B ^ k) i j := by
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    have h1 := hpow k i j
    rw [hscaled, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hθ_pos.le) k),
      abs_of_nonneg hnn_k] at h1
    have h2 : (θ⁻¹) ^ k * (B ^ k) i j ≤ C * 1 :=
      h1.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ hρ_pos.le hρ_lt.le) hC.le)
    rw [mul_one, inv_pow] at h2
    calc (B ^ k) i j = θ ^ k * ((θ ^ k)⁻¹ * (B ^ k) i j) := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hθ_pos.ne'), one_mul]
      _ ≤ θ ^ k * C := mul_le_mul_of_nonneg_left h2 (pow_nonneg hθ_pos.le k)
      _ = C * θ ^ k := mul_comm _ _
  have hexpB : NormedSpace.exp (t • B) i j ≤ C * Real.exp (θ * t) := by
    have hterm (k : ℕ) :
        ((k.factorial : ℝ)⁻¹) * ((t • B) ^ k) i j ≤
          C * (((k.factorial : ℝ)⁻¹) * (θ * t) ^ k) := by
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul, mul_pow θ t k]
      calc ((k.factorial : ℝ)⁻¹) * (t ^ k * (B ^ k) i j)
          ≤ ((k.factorial : ℝ)⁻¹) * (t ^ k * (C * θ ^ k)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hpowB k) (pow_nonneg ht k))
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = C * (((k.factorial : ℝ)⁻¹) * (θ ^ k * t ^ k)) := by ring
    have hhas1 : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * ((t • B) ^ k) i j)
        (NormedSpace.exp (t • B) i j) := by
      simpa [Rat.smul_def] using Matrix.exp_series_hasSum_exp_apply (t • B) i j
    have hsum2 : Summable (fun k : ℕ ↦ C * (((k.factorial : ℝ)⁻¹) * (θ * t) ^ k)) := by
      refine Summable.mul_left C ?_
      simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial (θ * t)
    rw [← hhas1.tsum_eq, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    calc ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * ((t • B) ^ k) i j
        ≤ ∑' k : ℕ, C * (((k.factorial : ℝ)⁻¹) * (θ * t) ^ k) :=
          hhas1.summable.tsum_le_tsum hterm hsum2
      _ = C * ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) * (θ * t) ^ k := tsum_mul_left
      _ = C * ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (θ * t) ^ k := by simp [smul_eq_mul]
  -- Step 3: Undo the scalar shift via `exp (t • A) = exp (-(t * α)) • exp (t • B)`.
  have hsplit : t • A = (-(t * α)) • (1 : Matrix n n ℝ) + t • B := by
    simp [B, smul_add, smul_smul, add_comm]
  have hcomm : Commute ((-(t * α)) • (1 : Matrix n n ℝ)) (t • B) :=
    (Commute.one_left (t • B)).smul_left (-(t * α))
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_apply, smul_eq_mul]
  calc Real.exp (-(t * α)) * NormedSpace.exp (t • B) i j
      ≤ Real.exp (-(t * α)) * (C * Real.exp (θ * t)) :=
        mul_le_mul_of_nonneg_left hexpB (Real.exp_pos _).le
    _ = C * (Real.exp (-(t * α)) * Real.exp (θ * t)) := by ring
    _ = C * Real.exp (-(t * α) + θ * t) := by rw [← Real.exp_add]
    _ = C * Real.exp ((A.spectralAbscissa + ε) * t) := by
        congr 2
        simp only [θ, habs]
        ring

end ExponentialGrowth

/-! ### 4. Metzler differential inequality comparison -/

section DifferentialComparison

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem hasDerivAt_exp_sub_mulVec_apply (A : Matrix n n ℝ) {z z' : ℝ → n → ℝ} {T s : ℝ}
    (hz : HasDerivAt z (z' s) s) (i : n) :
    HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp ((T - u) • A) *ᵥ z u) i)
      ((NormedSpace.exp ((T - s) • A) *ᵥ (z' s - A *ᵥ z s)) i) s := by
  have hterm (j : n) :
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((T - u) • A) i j * z u j)
        (((NormedSpace.exp ((T - s) • A) * A) i j * (-1)) * z s j +
          NormedSpace.exp ((T - s) • A) i j * z' s j) s := by
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((T - u) • A) i j)
        ((NormedSpace.exp ((T - s) • A) * A) i j * (-1)) s := by
      have h1 := Matrix.hasDerivAt_exp_smul_apply A i j (T - s)
      have h2 : HasDerivAt (fun u : ℝ ↦ T - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub T
      simpa [Function.comp_def] using h1.comp s h2
    have hzj : HasDerivAt (fun u : ℝ ↦ z u j) (z' s j) s := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp_hasDerivAt s hz
    exact hexp.mul hzj
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ j : n, NormedSpace.exp ((T - u) • A) i j * z u j)
      (∑ j : n, (((NormedSpace.exp ((T - s) • A) * A) i j * (-1)) * z s j +
        NormedSpace.exp ((T - s) • A) i j * z' s j)) s :=
    HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hval :
      (∑ j : n, (((NormedSpace.exp ((T - s) • A) * A) i j * (-1)) * z s j +
        NormedSpace.exp ((T - s) • A) i j * z' s j)) =
      (NormedSpace.exp ((T - s) • A) *ᵥ (z' s - A *ᵥ z s)) i := by
    have hmul : ((NormedSpace.exp ((T - s) • A) * A) *ᵥ z s) i =
        (NormedSpace.exp ((T - s) • A) *ᵥ (A *ᵥ z s)) i := by
      rw [Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at hmul ⊢
    rw [← hmul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [← hval]
  exact hsum

/-- **Metzler differential inequality comparison**: if `A` is Metzler, `0 ≤ T`, `z` has
derivative `z'` on `[0, T]`, and `z' t i ≤ (A *ᵥ z t) i` for all `t ∈ [0, T]` and `i`, then
`z T i ≤ (NormedSpace.exp (T • A) *ᵥ z 0) i` for all `i`. -/
theorem IsMetzler.mulVec_le_exp_mulVec_of_deriv_le {A : Matrix n n ℝ} (hA : A.IsMetzler)
    {T : ℝ} (hT : 0 ≤ T) {z z' : ℝ → n → ℝ}
    (hz : ∀ t ∈ Set.Icc 0 T, HasDerivAt z (z' t) t)
    (hineq : ∀ t ∈ Set.Icc 0 T, ∀ i, z' t i ≤ (A *ᵥ z t) i) (i : n) :
    z T i ≤ (NormedSpace.exp (T • A) *ᵥ z 0) i := by
  let φ : ℝ → ℝ := fun s ↦ (NormedSpace.exp ((T - s) • A) *ᵥ z s) i
  have hφ_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt φ ((NormedSpace.exp ((T - s) • A) *ᵥ (z' s - A *ᵥ z s)) i) s :=
    fun s hs ↦ hasDerivAt_exp_sub_mulVec_apply A (hz s hs) i
  have hcont : ContinuousOn φ (Set.Icc 0 T) := fun s hs ↦
    (hφ_deriv s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc 0 T)) := fun s hs ↦
    (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ s ∈ interior (Set.Icc 0 T), deriv φ s ≤ 0 := by
    intro s hs
    have hsIcc : s ∈ Set.Icc 0 T := interior_subset hs
    rw [(hφ_deriv s hsIcc).deriv]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    have hexp_nn : 0 ≤ NormedSpace.exp ((T - s) • A) i j :=
      IsMetzler.exp_nonneg hA (sub_nonneg.mpr hsIcc.2) i j
    have hdiff_le : (z' s - A *ᵥ z s) j ≤ 0 := sub_nonpos.mpr (hineq s hsIcc j)
    exact mul_nonpos_of_nonneg_of_nonpos hexp_nn hdiff_le
  have hanti : AntitoneOn φ (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff hnonpos
  have hle : φ T ≤ φ 0 := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simpa [φ, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, sub_zero] using hle

/-- **Lower Metzler differential inequality comparison**: if `A` is Metzler, `0 ≤ T`, `z` has
derivative `z'` on `[0, T]`, and `(A *ᵥ z t) i ≤ z' t i` for all `t ∈ [0, T]` and `i`, then
`(NormedSpace.exp (T • A) *ᵥ z 0) i ≤ z T i` for all `i`. -/
theorem IsMetzler.exp_mulVec_le_of_le_deriv {A : Matrix n n ℝ} (hA : A.IsMetzler)
    {T : ℝ} (hT : 0 ≤ T) {z z' : ℝ → n → ℝ}
    (hz : ∀ t ∈ Set.Icc 0 T, HasDerivAt z (z' t) t)
    (hineq : ∀ t ∈ Set.Icc 0 T, ∀ i, (A *ᵥ z t) i ≤ z' t i) (i : n) :
    (NormedSpace.exp (T • A) *ᵥ z 0) i ≤ z T i := by
  have hneg_z : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun s ↦ -z s) (-z' t) t :=
    fun t ht ↦ (hz t ht).neg
  have hneg_ineq : ∀ t ∈ Set.Icc 0 T, ∀ j, (-z' t) j ≤ (A *ᵥ (-z t)) j := by
    intro t ht j
    rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff]
    exact hineq t ht j
  have h := IsMetzler.mulVec_le_exp_mulVec_of_deriv_le hA hT hneg_z hneg_ineq i
  rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff] at h
  exact h

/-- **Linear ODE solution formula**: for any real square matrix `A` and `0 ≤ T`, if `z` satisfies
`HasDerivAt z (A *ᵥ z t) t` on `[0, T]`, then `z T = NormedSpace.exp (T • A) *ᵥ z 0`. -/
theorem eq_exp_mulVec_of_hasDerivAt {A : Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T) {z : ℝ → n → ℝ}
    (hz : ∀ t ∈ Set.Icc 0 T, HasDerivAt z (A *ᵥ z t) t) :
    z T = NormedSpace.exp (T • A) *ᵥ z 0 := by
  ext i
  let φ : ℝ → ℝ := fun s ↦ (NormedSpace.exp ((T - s) • A) *ᵥ z s) i
  have hφ_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivAt φ 0 s := by
    intro s hs
    have h := hasDerivAt_exp_sub_mulVec_apply A (z' := fun t ↦ A *ᵥ z t) (T := T) (hz s hs) i
    simpa [sub_self, Matrix.mulVec_zero] using h
  have hcont : ContinuousOn φ (Set.Icc 0 T) := fun s hs ↦
    (hφ_deriv s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc 0 T)) := fun s hs ↦
    (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hanti1 : AntitoneOn φ (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff fun s hs ↦
      le_of_eq (hφ_deriv s (interior_subset hs)).deriv
  have hanti2 : AntitoneOn (-φ) (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont.neg hdiff.neg fun s hs ↦ by
      rw [(hφ_deriv s (interior_subset hs)).neg.deriv, neg_zero]
  have hle1 : φ T ≤ φ 0 := hanti1 ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hle2 : (-φ) T ≤ (-φ) 0 := hanti2 ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have heq : φ T = φ 0 := le_antisymm hle1 (neg_le_neg_iff.mp hle2)
  simpa [φ, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, sub_zero] using heq

end DifferentialComparison

/-! ### 5. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

private theorem nilpotent_exp_smul_fin_two (c : ℝ) (t : ℝ) :
    NormedSpace.exp (t • Matrix.of ![![(0 : ℝ), c], ![0, 0]]) =
      1 + t • Matrix.of ![![(0 : ℝ), c], ![0, 0]] := by
  set N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), c], ![0, 0]]
  have hN2 : N ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have htNpow : ∀ k : ℕ, 2 ≤ k → (t • N) ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [smul_pow, pow_add N 2 m, hN2, Matrix.zero_mul, smul_zero]
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := {0, 1})]
  · simp
  · intro k hk
    have hk2 : 2 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      omega
    rw [htNpow k hk2, smul_zero]

/-- Concrete `2 × 2` Hurwitz-stable symmetric Metzler matrix `![![-2, 1], ![1, -2]]`: it has
spectral abscissa `-1 < 0`, dominant real eigenvalue `(-1 : ℂ)` in its complex spectrum, and
strictly positive Perron root `3 > 0`. -/
theorem exists_isMetzler_spectralAbscissa_neg_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsMetzler ∧ A.spectralAbscissa = -1 ∧
        Complex.ofReal A.spectralAbscissa ∈ spectrum ℂ (A.map Complex.ofReal) ∧
        0 < perronRoot A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 1], ![1, -2]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  have hA_metz : A.IsMetzler := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hB_eq : A + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B]
  have hB_nn : B.IsEntrywiseNonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have hB_irr : B.IsIrreducible := by
    rw [isIrreducible_iff_forall_hasAccess hB_nn]
    intro i j
    fin_cases i <;> fin_cases j
    · refine ⟨2, by omega, ?_⟩
      simp [B, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hasAccess_of_pos (by simp [B])
    · exact hasAccess_of_pos (by simp [B])
    · refine ⟨2, by omega, ?_⟩
      simp [B, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hB_vec : B *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i
    fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hB_perron : perronRoot B = 1 :=
    perronRoot_eq_of_isIrreducible_mulVec hB_irr zero_le_one (fun _ ↦ zero_lt_one) hB_vec
  have hshift := spectralAbscissa_eq_perronRoot_add_smul_one_sub (hB_eq ▸ hB_nn)
  rw [hB_eq, hB_perron] at hshift
  have habs : A.spectralAbscissa = -1 := by linarith [hshift.1]
  have hspec_neg3 : (-3 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![(1 : ℂ), -1], ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp at h0
    · ext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hperron_pos : 0 < perronRoot A := by
    have hmod : (‖(-3 : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂_of_le (-3 : ℂ) hspec_neg3 le_rfl
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ← ENNReal.ofReal_coe_nnreal,
      coe_nnNorm, ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)] at hmod
    have hnorm3 : (3 : ℝ) ≤ ‖(-3 : ℂ)‖ := by
      have h : (-3 : ℂ) = ((-3 : ℝ) : ℂ) := by norm_num
      rw [h, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    linarith
  exact ⟨A, hA_metz, habs, hshift.2, hperron_pos⟩

/-- Sharpness witness for the exponential growth bound: the nilpotent Metzler matrix
`![![0, 1], ![0, 0]]` has `spectralAbscissa = 0`, yet `NormedSpace.exp (t • A) 0 1 = t` grows
unboundedly, so no constant `C` bounds `NormedSpace.exp (t • A) 0 1 ≤ C * Real.exp (0 * t)` for all
`t ≥ 0` (the `+ ε` margin is essential). -/
theorem exists_isMetzler_exp_growth_sharp_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsMetzler ∧ A.spectralAbscissa = 0 ∧
        ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          NormedSpace.exp (t • A) 0 1 ≤ C * Real.exp (A.spectralAbscissa * t) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![0, 0]]
  have hA_metz : A.IsMetzler := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hA_nn : A.IsEntrywiseNonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have habs : A.spectralAbscissa = 0 := by
    rw [(IsEntrywiseNonneg.spectralAbscissa_eq_perronRoot hA_nn).1]
    exact perronRoot_fin_two_nilpotent
  refine ⟨A, hA_metz, habs, ?_⟩
  rintro ⟨C, hC⟩
  have hb := hC (max C 0 + 1) (by linarith [le_max_right C 0])
  rw [habs, zero_mul, Real.exp_zero, mul_one, nilpotent_exp_smul_fin_two] at hb
  simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_add,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, mul_one] at hb
  linarith [le_max_left C 0]

/-- Sharpness witness for Metzler differential inequality comparison: for the non-Metzler matrix
`A = ![![0, -1], ![0, 0]]` and `z t = ![t ^ 2 / 2 - t, 1 - t]`, the differential inequality
`z' t i ≤ (A *ᵥ z t) i` holds everywhere on `[0, 1]`, yet `z 1 0 = -1 / 2 > -1 =
(NormedSpace.exp ((1 : ℝ) • A) *ᵥ z 0) 0`. -/
theorem exists_not_isMetzler_deriv_comparison_fails_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (z z' : ℝ → Fin 2 → ℝ),
      ¬ A.IsMetzler ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt z (z' t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 2, z' t i ≤ (A *ᵥ z t) i) ∧
      ¬ (∀ i : Fin 2, z 1 i ≤ (NormedSpace.exp ((1 : ℝ) • A) *ᵥ z 0) i) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![0, 0]]
  let z : ℝ → Fin 2 → ℝ := fun t ↦ ![t ^ 2 / 2 - t, 1 - t]
  let z' : ℝ → Fin 2 → ℝ := fun t ↦ ![t - 1, -1]
  have hnotM : ¬ A.IsMetzler := by
    intro h
    have h01 : (0 : ℝ) ≤ -1 := by simpa [A] using h 0 1 (by decide)
    linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt z (z' t) t := by
    intro t _
    have hd0 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - u) (t - 1) t := by
      have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 * t ^ (2 - 1)) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have hsub := hd1.sub (hasDerivAt_id t)
      have heq_f : (fun u : ℝ ↦ u ^ 2 / 2) - id = fun u : ℝ ↦ u ^ 2 / 2 - u := rfl
      have heq_d : (2 * t ^ (2 - 1)) / 2 - 1 = t - 1 := by ring
      rwa [heq_f, heq_d] at hsub
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hcomb : HasDerivAt
        (fun u : ℝ ↦ (u ^ 2 / 2 - u) • Pi.single (0 : Fin 2) (1 : ℝ) +
          (1 - u) • Pi.single (1 : Fin 2) (1 : ℝ))
        ((t - 1) • Pi.single (0 : Fin 2) (1 : ℝ) + (-1 : ℝ) • Pi.single (1 : Fin 2) (1 : ℝ)) t :=
      (hd0.smul_const _).add (hd1.smul_const _)
    have hfun : (fun u : ℝ ↦ (u ^ 2 / 2 - u) • Pi.single (0 : Fin 2) (1 : ℝ) +
        (1 - u) • Pi.single (1 : Fin 2) (1 : ℝ)) = z := by
      funext u; ext i; fin_cases i <;> simp [z]
    have hval : (t - 1) • Pi.single (0 : Fin 2) (1 : ℝ) +
        (-1 : ℝ) • Pi.single (1 : Fin 2) (1 : ℝ) = z' t := by
      ext i; fin_cases i <;> simp [z']
    rwa [hfun, hval] at hcomb
  have hineq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 2, z' t i ≤ (A *ᵥ z t) i := by
    intro t _ i
    fin_cases i
    · simp [A, z, z', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [A, z, z', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfail : ¬ (∀ i : Fin 2, z 1 i ≤ (NormedSpace.exp ((1 : ℝ) • A) *ᵥ z 0) i) := by
    intro h
    have h0 := h 0
    rw [nilpotent_exp_smul_fin_two (-1) 1] at h0
    simp only [z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, Fin.isValue] at h0
    norm_num at h0
  exact ⟨A, z, z', hnotM, hderiv, hineq, hfail⟩

end Witnesses

end PaperLib.Matrix
