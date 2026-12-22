module

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.DifferenceEquation.SteinInnerNorm
public import PaperLib.Dynamics.DiscreteStability.Basic
public import PaperLib.Dynamics.DiscreteStability.Jury

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Chain
import TauCeti.LinearAlgebra.Matrix.MulVec.EigenvectorRowNorm
import TauCeti.LinearAlgebra.Matrix.MulVec.IntegralRecovery
import TauCeti.LinearAlgebra.Matrix.MulVec.LinearCombination
import TauCeti.LinearAlgebra.Matrix.MulVec.Solution

/-!
# Sylvester Spectral Invariance, Lyapunov First-Method Instability, and Hyperbolic Dichotomy

This module develops spectral invariance for composed linear maps, real operator-norm expansion,
Lyapunov's first method for discrete-time instability, and the complete hyperbolic stability and
instability dichotomy for autonomous difference equations $x_{n+1} = f(x_n)$ on finite-dimensional
real normed spaces:

1. **Sylvester nonzero-spectrum identity and spectral bridge**
   (`Dynamics.mem_complexifiedSpectrum_comp_iff_of_ne_zero`,
   `Dynamics.isDiscreteHyperbolic_comp_iff`, `Dynamics.isDiscreteAttracting_comp_iff`,
   `Dynamics.exists_one_lt_norm_complexifiedSpectrum_comp_iff`,
   `Dynamics.mem_complexifiedSpectrum_toLin'_iff_mem_spectrum_map`): nonzero complexified spectra
   of $U \circ T$ and $T \circ U$ coincide on arbitrary real modules, preserving discrete
   hyperbolicity, attraction, and spectral escape; for finite real matrices, the complexified
   spectrum of `Matrix.toLin' A` agrees with `spectrum ℂ (A.map Complex.ofRealHom)` (bridging to
   `Dynamics.isDiscreteAttracting_toLin'_iff_isSchurStable` from
   `PaperLib.Dynamics.DiscreteStability.Jury`).
2. **Real operator-norm expansion, Lyapunov first-method instability, and hyperbolic dichotomy**
   (`Dynamics.exists_unit_norm_gt_one_of_exists_one_lt_norm`,
   `Dynamics.not_isDiscreteLyapunovStable_of_exists_one_lt_norm`,
   `Dynamics.not_isDiscreteLocallyAsymptoticallyStable_of_exists_one_lt_norm`,
   `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isDiscreteAttracting`,
   `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isDiscreteAttractingPt`,
   `Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_isDiscreteAttracting_of_hyperbolic`,
   `Dynamics.not_isDiscreteLyapunovStable_iff_exists_one_lt_norm_of_hyperbolic`): any real linear
   endomorphism on a finite-dimensional normed space with an eigenvalue of modulus $> 1$ expands a
   unit vector strictly above $1$, and any fixed point whose Fréchet derivative admits such an
   eigenvalue is not discrete-time Lyapunov stable (proved via real polynomial spectral splitting,
   adapted Stein norms from `PaperLib.Dynamics.DifferenceEquation.SteinInnerNorm` on the
   contracting and expanding factors, and invariant expanding cones), yielding the complete
   hyperbolic stability/instability dichotomy.
3. **Hyperbolic saddle example**: `Dynamics.not_isDiscreteLyapunovStable_saddleDiag_finTwo`
   certifying Lyapunov instability of the hyperbolic saddle $\mathrm{diag}(2, \tfrac{1}{2})$ on
   $\mathbb{R}^2$.

## Main declarations

- `Dynamics.mem_complexifiedSpectrum_comp_iff_of_ne_zero`,
  `Dynamics.isDiscreteHyperbolic_comp_iff`, `Dynamics.isDiscreteAttracting_comp_iff`,
  `Dynamics.exists_one_lt_norm_complexifiedSpectrum_comp_iff`,
  `Dynamics.mem_complexifiedSpectrum_toLin'_iff_mem_spectrum_map`.
- `Dynamics.exists_unit_norm_gt_one_of_exists_one_lt_norm`,
  `Dynamics.not_isDiscreteLyapunovStable_of_exists_one_lt_norm`,
  `Dynamics.not_isDiscreteLocallyAsymptoticallyStable_of_exists_one_lt_norm`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isDiscreteAttracting`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isDiscreteAttractingPt`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_isDiscreteAttracting_of_hyperbolic`,
  `Dynamics.not_isDiscreteLyapunovStable_iff_exists_one_lt_norm_of_hyperbolic`.
- `Dynamics.not_isDiscreteLyapunovStable_saddleDiag_finTwo`.

## References

* Luis Sanz, Rafael Bravo de la Parra, Marcos Marvá, Eva Sánchez, *Non-linear population
  discrete models with two time scales: re-scaling of part of the slow process*,
  arXiv:2402.04803 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology Matrix Polynomial

namespace Dynamics

section SylvesterSpectrum

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

private lemma isUnit_sub_comp_of_isUnit_sub_comp {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
    (A : E₂ →ₗ[ℂ] E₁) (B : E₁ →ₗ[ℂ] E₂) {z : ℂ} (hz : z ≠ 0)
    (hu : IsUnit (algebraMap ℂ (Module.End ℂ E₁) z - A.comp B)) :
    IsUnit (algebraMap ℂ (Module.End ℂ E₂) z - B.comp A) := by
  obtain ⟨u, hu_eq⟩ := hu
  let R : Module.End ℂ E₁ := ↑u⁻¹
  have hLR : (algebraMap ℂ (Module.End ℂ E₁) z - A.comp B) * R = 1 := by
    rw [← hu_eq]; exact u.mul_inv
  have hRL : R * (algebraMap ℂ (Module.End ℂ E₁) z - A.comp B) = 1 := by
    rw [← hu_eq]; exact u.inv_mul
  let S : Module.End ℂ E₂ := z⁻¹ • (1 + B.comp (R.comp A))
  refine isUnit_iff_exists.mpr ⟨S, ?_, ?_⟩
  · ext w
    have hLR_apply : z • R (A w) - A (B (R (A w))) = A w := by
      simpa [mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, one_apply_eq_self] using
        DFunLike.congr_fun hLR (A w)
    change (algebraMap ℂ (Module.End ℂ E₂) z - B.comp A) (S w) = w
    simp only [S, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.comp_apply, LinearMap.add_apply, map_smul, map_add]
    have h1 : z • B (R (A w)) - B (A (B (R (A w)))) = B (A w) := by
      rw [← map_smul, ← map_sub, hLR_apply]
    rw [h1, sub_add_cancel, smul_smul, inv_mul_cancel₀ hz, one_smul]
  · ext w
    have hRL_apply : R (z • A w - A (B (A w))) = A w := by
      simpa [mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, one_apply_eq_self] using
        DFunLike.congr_fun hRL (A w)
    change S ((algebraMap ℂ (Module.End ℂ E₂) z - B.comp A) w) = w
    simp only [S, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.comp_apply, LinearMap.add_apply, map_sub, map_smul]
    have h1 : z • z⁻¹ • (w + B (R (A w))) = w + B (R (A w)) := by
      rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
    have hRA : z • R (A w) - R (A (B (A w))) = A w := by
      simpa [map_sub, map_smul] using hRL_apply
    have hBA : z • B (R (A w)) - B (R (A (B (A w)))) = B (A w) := by
      rw [← map_smul, ← map_sub, hRA]
    have hBA' : z • B (R (A w)) = B (A w) + B (R (A (B (A w)))) := eq_add_of_sub_eq hBA
    have h2 : B (R (A w)) - z⁻¹ • (B (A w) + B (R (A (B (A w))))) = 0 := by
      rw [← hBA', smul_smul, inv_mul_cancel₀ hz, one_smul, sub_self]
    rw [h1, add_sub_assoc, h2, add_zero]

/-- **Sylvester / Jacobson nonzero-spectrum identity**: for arbitrary real linear maps
`U : W →ₗ[ℝ] V` and `T : V →ₗ[ℝ] W`, every nonzero `z : ℂ` lies in
`complexifiedSpectrum (U.comp T)` if and only if it lies in `complexifiedSpectrum (T.comp U)`. -/
theorem mem_complexifiedSpectrum_comp_iff_of_ne_zero (U : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W)
    {z : ℂ} (hz : z ≠ 0) :
    z ∈ complexifiedSpectrum (U.comp T) ↔ z ∈ complexifiedSpectrum (T.comp U) := by
  simp only [mem_complexifiedSpectrum_iff, spectrum.mem_iff, LinearMap.baseChange_comp,
    not_iff_not]
  exact ⟨isUnit_sub_comp_of_isUnit_sub_comp (U.baseChange ℂ) (T.baseChange ℂ) hz,
    isUnit_sub_comp_of_isUnit_sub_comp (T.baseChange ℂ) (U.baseChange ℂ) hz⟩

/-- Discrete hyperbolicity is invariant under swapping factors in a composition `U.comp T`. -/
theorem isDiscreteHyperbolic_comp_iff (U : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) :
    IsDiscreteHyperbolic (U.comp T) ↔ IsDiscreteHyperbolic (T.comp U) := by
  simp only [isDiscreteHyperbolic_iff]
  refine ⟨fun h z hz h1 ↦ ?_, fun h z hz h1 ↦ ?_⟩
  · have hzne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; norm_num at h1
    exact h z ((mem_complexifiedSpectrum_comp_iff_of_ne_zero U T hzne).mpr hz) h1
  · have hzne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; norm_num at h1
    exact h z ((mem_complexifiedSpectrum_comp_iff_of_ne_zero U T hzne).mp hz) h1

/-- Discrete attraction is invariant under swapping factors in a composition `U.comp T`. -/
theorem isDiscreteAttracting_comp_iff (U : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) :
    IsDiscreteAttracting (U.comp T) ↔ IsDiscreteAttracting (T.comp U) := by
  simp only [isDiscreteAttracting_iff]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · by_cases hzne : z = 0
    · simp [hzne]
    · exact h z ((mem_complexifiedSpectrum_comp_iff_of_ne_zero U T hzne).mpr hz)
  · by_cases hzne : z = 0
    · simp [hzne]
    · exact h z ((mem_complexifiedSpectrum_comp_iff_of_ne_zero U T hzne).mp hz)

/-- Existence of a complexified spectral value of modulus `> 1` is invariant under swapping factors
in `U.comp T`. -/
theorem exists_one_lt_norm_complexifiedSpectrum_comp_iff (U : W →ₗ[ℝ] V) (T : V →ₗ[ℝ] W) :
    (∃ z ∈ complexifiedSpectrum (U.comp T), 1 < ‖z‖) ↔
      (∃ z ∈ complexifiedSpectrum (T.comp U), 1 < ‖z‖) := by
  constructor <;> rintro ⟨z, hz, hgt⟩
  · have hzne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    exact ⟨z, (mem_complexifiedSpectrum_comp_iff_of_ne_zero U T hzne).mp hz, hgt⟩
  · have hzne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
    exact ⟨z, (mem_complexifiedSpectrum_comp_iff_of_ne_zero U T hzne).mpr hz, hgt⟩

end SylvesterSpectrum

section MatrixSchurBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Identification of `complexifiedSpectrum (Matrix.toLin' A)` with
`spectrum ℂ (A.map Complex.ofRealHom)`. -/
theorem mem_complexifiedSpectrum_toLin'_iff_mem_spectrum_map (A : Matrix ι ι ℝ) (z : ℂ) :
    z ∈ complexifiedSpectrum (Matrix.toLin' A) ↔ z ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
  rw [complexifiedSpectrum_toLin'_eq_spectrum_map]

end MatrixSchurBridge

/-! ### Real operator-norm expansion, Lyapunov first-method instability, and hyperbolic dichotomy -/

section RealExpansionAndInstability

private lemma pow_mulVec_eq_pow_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {v : ι → ℂ} {μ : ℂ} (h : M *ᵥ v = μ • v) (n : ℕ) :
    (M ^ n) *ᵥ v = (μ ^ n) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ',
      mul_comm]

private lemma map_ofReal_pow_mulVec_re_im {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℂ) (i : Fin d) :
    ((M.map Complex.ofRealHom *ᵥ v) i).re = (M *ᵥ (fun j ↦ (v j).re)) i ∧
      ((M.map Complex.ofRealHom *ᵥ v) i).im = (M *ᵥ (fun j ↦ (v j).im)) i := by
  simp [Matrix.mulVec, dotProduct]

private lemma complexifiedSpectrum_conj_eq {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃ₗ[ℝ] W) (L : V →ₗ[ℝ] V) :
    complexifiedSpectrum (e.conj L) = complexifiedSpectrum L := by
  ext z
  simp only [mem_complexifiedSpectrum_iff_aeval_charpoly, LinearEquiv.charpoly_conj]

/-- **Real operator-norm expansion lemma**: if a continuous linear endomorphism `L` on a
finite-dimensional real normed space `E` has a complexified spectral value `μ` with `1 < ‖μ‖`, then
there exists a unit vector `u : E` (`‖u‖ = 1`) with `1 < ‖L u‖`. -/
theorem exists_unit_norm_gt_one_of_exists_one_lt_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : E →L[ℝ] E} (hμ : ∃ μ ∈ complexifiedSpectrum L.toLinearMap, 1 < ‖μ‖) :
    ∃ u : E, ‖u‖ = 1 ∧ 1 < ‖L u‖ := by
  by_contra hno
  push Not at hno
  have hL_le : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : E := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
      have hmul := mul_le_mul_of_nonneg_right (hno u hu) hnx.le
      have hlhs : ‖L u‖ * ‖x‖ = ‖L x‖ := by
        dsimp only [u]
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), mul_right_comm,
          inv_mul_cancel₀ hnx.ne', one_mul]
      simpa [hlhs] using hmul
  have hpow_le : ∀ n : ℕ, ‖L ^ n‖ ≤ 1 := by
    intro n
    induction n with
    | zero => exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      rw [pow_succ']
      exact (L.opNorm_comp_le (L ^ n)).trans
        (by simpa using mul_le_mul hL_le ih (norm_nonneg _) zero_le_one)
  let d : ℕ := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let A : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix' (e.toLinearEquiv.conj L.toLinearMap)
  have hspec_eq : complexifiedSpectrum (Matrix.toLin' A) = complexifiedSpectrum L.toLinearMap := by
    rw [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']
    exact complexifiedSpectrum_conj_eq e.toLinearEquiv L.toLinearMap
  obtain ⟨μ, hμ_mem, hμ_gt⟩ := hμ
  rw [← hspec_eq, mem_complexifiedSpectrum_toLin'_iff_mem_spectrum_map] at hμ_mem
  obtain ⟨v, hv_ne, hAv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_mem
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, v i₀ ≠ 0 := Function.ne_iff.mp hv_ne
  let a : Fin d → ℝ := fun j ↦ (v j).re
  let b : Fin d → ℝ := fun j ↦ (v j).im
  have hconj_pow : ∀ (n : ℕ) (x : Fin d → ℝ), (A ^ n) *ᵥ x = e ((L ^ n) (e.symm x)) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, pow_succ', mul_apply_eq_comp]
      have hA_apply : ∀ y : Fin d → ℝ, A *ᵥ y = e (L (e.symm y)) := fun y ↦ by
        change Matrix.toLin' A y = e (L (e.symm y)); simp [A]
      rw [hA_apply, e.symm_apply_apply]
  let M : ℝ := ‖(e : E →L[ℝ] (Fin d → ℝ))‖ * (‖e.symm a‖ + ‖e.symm b‖)
  have hbound : ∀ n : ℕ, ‖μ‖ ^ n * ‖v i₀‖ ≤ M := fun n ↦ by
    have hpow_v : ((A ^ n).map Complex.ofRealHom) *ᵥ v = (μ ^ n) • v := by
      have h1 := pow_mulVec_eq_pow_smul hAv n
      have hmp : ∀ m : ℕ, (A ^ m).map Complex.ofRealHom = (A.map Complex.ofRealHom) ^ m := by
        intro m
        induction m with
        | zero => ext i j; simp [Matrix.one_apply]
        | succ k ih => rw [pow_succ, pow_succ, Matrix.map_mul, ih]
      rwa [hmp n]
    have hre_im := map_ofReal_pow_mulVec_re_im (A ^ n) v i₀
    have hre : ((A ^ n) *ᵥ a) i₀ = (μ ^ n * v i₀).re := by
      rw [← hre_im.1, congr_fun hpow_v i₀]; simp
    have him : ((A ^ n) *ᵥ b) i₀ = (μ ^ n * v i₀).im := by
      rw [← hre_im.2, congr_fun hpow_v i₀]; simp
    have hcoord_le : ∀ (c : Fin d → ℝ),
        |((A ^ n) *ᵥ c) i₀| ≤ ‖(e : E →L[ℝ] (Fin d → ℝ))‖ * ‖e.symm c‖ := fun c ↦ by
      calc |((A ^ n) *ᵥ c) i₀|
          ≤ ‖(A ^ n) *ᵥ c‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ i₀
        _ = ‖e ((L ^ n) (e.symm c))‖ := by rw [hconj_pow n c]
        _ ≤ ‖(e : E →L[ℝ] (Fin d → ℝ))‖ * ‖(L ^ n) (e.symm c)‖ :=
            (e : E →L[ℝ] (Fin d → ℝ)).le_opNorm _
        _ ≤ ‖(e : E →L[ℝ] (Fin d → ℝ))‖ * (‖L ^ n‖ * ‖e.symm c‖) :=
            mul_le_mul_of_nonneg_left ((L ^ n).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖(e : E →L[ℝ] (Fin d → ℝ))‖ * (1 * ‖e.symm c‖) := by gcongr; exact hpow_le n
        _ = ‖(e : E →L[ℝ] (Fin d → ℝ))‖ * ‖e.symm c‖ := by ring
    calc ‖μ‖ ^ n * ‖v i₀‖ = ‖μ ^ n * v i₀‖ := by rw [norm_mul, norm_pow]
      _ ≤ |(μ ^ n * v i₀).re| + |(μ ^ n * v i₀).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |((A ^ n) *ᵥ a) i₀| + |((A ^ n) *ᵥ b) i₀| := by rw [hre, him]
      _ ≤ ‖(e : E →L[ℝ] (Fin d → ℝ))‖ * ‖e.symm a‖ +
            ‖(e : E →L[ℝ] (Fin d → ℝ))‖ * ‖e.symm b‖ := add_le_add (hcoord_le a) (hcoord_le b)
      _ = M := by dsimp only [M]; ring
  have hv0_pos : 0 < ‖v i₀‖ := norm_pos_iff.mpr hi₀
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hμ_gt).eventually_gt_atTop (M / ‖v i₀‖)).exists
  have hgt : M < ‖μ‖ ^ N * ‖v i₀‖ := (div_lt_iff₀ hv0_pos).mp hN
  linarith [hbound N]

/-! #### Spectral splitting helpers for Lyapunov first-method instability -/

private lemma aeval_eq_zero_of_irreducible_real_norm_eq {q : ℝ[X]} (hq : Irreducible q)
    {z₁ z₂ : ℂ} (hz₁ : Polynomial.aeval z₁ q = 0) (hz₂ : Polynomial.aeval z₂ q = 0) :
    ‖z₁‖ = ‖z₂‖ := by
  have hcase : ∀ z : ℂ, Polynomial.aeval z q = 0 → z = z₁ ∨ z = star z₁ := by
    intro z hz
    by_cases him : z₁.im = 0
    · have hz1_real : z₁ = (z₁.re : ℂ) := Complex.ext rfl (by simp [him])
      have hroot : q.IsRoot z₁.re := by
        rw [Polynomial.IsRoot.def]
        have h1 : Polynomial.aeval ((z₁.re : ℝ) : ℂ) q = 0 := hz1_real ▸ hz₁
        have hev : ((q.eval z₁.re : ℝ) : ℂ) = Polynomial.aeval ((z₁.re : ℝ) : ℂ) q := by
          rw [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
          simp
        rw [← hev, Complex.ofReal_eq_zero] at h1
        exact h1
      have hdvd : Polynomial.X - Polynomial.C z₁.re ∣ q := Polynomial.dvd_iff_isRoot.mpr hroot
      have hnot_unit : ¬ IsUnit (Polynomial.X - Polynomial.C z₁.re) := by
        intro hu; have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu; simp at hdeg
      obtain ⟨u, hq_eq⟩ := (hq.dvd_iff.mp hdvd).resolve_left hnot_unit
      have hlin : Polynomial.aeval z (Polynomial.X - Polynomial.C z₁.re) = 0 := by
        rw [← hq_eq, map_mul, hz, zero_mul]
      left
      have hsub : z - (z₁.re : ℂ) = 0 := by simpa using hlin
      exact (sub_eq_zero.mp hsub).trans hz1_real.symm
    · let Q : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C (2 * z₁.re) * Polynomial.X +
        Polynomial.C (z₁.re ^ 2 + z₁.im ^ 2)
      have hdeg_lin :
          (Polynomial.C (2 * z₁.re) * Polynomial.X).degree < (Polynomial.X ^ 2 : ℝ[X]).degree := by
        calc (Polynomial.C (2 * z₁.re) * Polynomial.X).degree
            ≤ (Polynomial.C (2 * z₁.re)).degree + (Polynomial.X : ℝ[X]).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < 2 := by norm_num
          _ = (Polynomial.X ^ 2 : ℝ[X]).degree := by simp
      have hdeg_c : (Polynomial.C (z₁.re ^ 2 + z₁.im ^ 2)).degree <
          (Polynomial.X ^ 2 - Polynomial.C (2 * z₁.re) * Polynomial.X).degree := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lin]
        exact Polynomial.degree_C_le.trans_lt (by simp)
      have hQ_monic : Q.Monic :=
        ((Polynomial.monic_X_pow 2).sub_of_left hdeg_lin).add_of_left hdeg_c
      have hQ_natDeg : Q.natDegree = 2 := by
        have hdegQ : Q.degree = (2 : ℕ) := by
          dsimp only [Q]
          rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg_c,
            Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lin]
          simp
        exact Polynomial.natDegree_eq_of_degree_eq_some hdegQ
      have hQ_eval : ∀ w : ℂ, Polynomial.aeval w Q = (w - z₁) * (w - star z₁) := fun w ↦ by
        have hsum : z₁ + star z₁ = ((2 * z₁.re : ℝ) : ℂ) := by
          refine Complex.ext (by simp; ring) (by simp)
        have hmul : z₁ * star z₁ = ((z₁.re ^ 2 + z₁.im ^ 2 : ℝ) : ℂ) := by
          refine Complex.ext (by simp [sq]) ?_
          simp only [Complex.mul_im, Complex.star_def, Complex.conj_im, Complex.conj_re,
            Complex.ofReal_im]
          ring
        have : Polynomial.aeval w Q =
            w ^ 2 - ((2 * z₁.re : ℝ) : ℂ) * w + ((z₁.re ^ 2 + z₁.im ^ 2 : ℝ) : ℂ) := by
          simp [Q]
        rw [this, ← hsum, ← hmul]
        ring
      have hQ_dvd : Q ∣ q := by
        let rem : ℝ[X] := q %ₘ Q
        have hrem_deg : rem.degree < Q.degree := Polynomial.degree_modByMonic_lt q hQ_monic
        have hQ_deg : Q.degree = (2 : ℕ) := by
          rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_natDeg]
        have hrem_eq :
            rem = Polynomial.C (rem.coeff 1) * Polynomial.X + Polynomial.C (rem.coeff 0) := by
          ext n
          match n with
          | 0 => simp
          | 1 => simp
          | n + 2 =>
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            have hlt : rem.degree < ((n + 2 : ℕ) : WithBot ℕ) :=
              hrem_deg.trans_le (by rw [hQ_deg]; exact_mod_cast Nat.le_add_left 2 n)
            rw [Polynomial.coeff_eq_zero_of_degree_lt hlt]
            simp
        have hdiv_eq : rem + Q * (q /ₘ Q) = q := Polynomial.modByMonic_add_div q Q
        have hrem_z1 : Polynomial.aeval z₁ rem = 0 := by
          have h1 := congr_arg (Polynomial.aeval z₁) hdiv_eq
          rw [map_add, map_mul, hQ_eval z₁, sub_self, zero_mul, zero_mul, add_zero, hz₁] at h1
          exact h1
        rw [hrem_eq] at hrem_z1
        have hlin : (rem.coeff 1 : ℂ) * z₁ + (rem.coeff 0 : ℂ) = 0 := by
          simpa using hrem_z1
        have him_eq : rem.coeff 1 * z₁.im = 0 := by
          simpa using congr_arg Complex.im hlin
        have hc1 : rem.coeff 1 = 0 := (mul_eq_zero.mp him_eq).resolve_right him
        have hc0 : rem.coeff 0 = 0 := by
          rw [hc1] at hlin
          exact Complex.ofReal_eq_zero.mp (by simpa using hlin)
        have hrem0 : rem = 0 := by rw [hrem_eq, hc1, hc0]; simp
        exact ⟨q /ₘ Q, by have h := hdiv_eq; rw [hrem0, zero_add] at h; exact h.symm⟩
      have hQ_not_unit : ¬ IsUnit Q := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      obtain ⟨u, hq_eq⟩ := (hq.dvd_iff.mp hQ_dvd).resolve_left hQ_not_unit
      have hQ0 : Polynomial.aeval z Q = 0 := by
        rw [← hq_eq, map_mul, hz, zero_mul]
      rw [hQ_eval z, mul_eq_zero] at hQ0
      exact hQ0.imp sub_eq_zero.mp sub_eq_zero.mp
  rcases hcase z₂ hz₂ with rfl | rfl
  · rfl
  · simp

private lemma exists_spectral_splitting_of_exists_one_lt_norm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (hμ : ∃ μ ∈ complexifiedSpectrum (Matrix.toLin' A), 1 < ‖μ‖) :
    ∃ r : ℝ, 1 < r ∧ ∃ P_s P_u A_s B_u : Matrix (Fin d) (Fin d) ℝ,
      P_s + P_u = 1 ∧ P_s * P_s = P_s ∧ P_u * P_u = P_u ∧
      P_s * P_u = 0 ∧ P_u * P_s = 0 ∧
      A * P_s = P_s * A ∧ A * P_u = P_u * A ∧
      A_s = r⁻¹ • (A * P_s) ∧ A_s.IsSchurStable ∧
      B_u * (A * P_u) = r • P_u ∧ P_u * B_u = B_u ∧ B_u.IsSchurStable ∧
      ∃ u₀ : Fin d → ℝ, u₀ ≠ 0 ∧ P_u *ᵥ u₀ = u₀ := by
  classical
  let p : ℝ[X] := A.charpoly
  have hp_monic : p.Monic := A.charpoly_monic
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  let pℂ : ℂ[X] := p.map Complex.ofRealHom
  have hpℂ_ne : pℂ ≠ 0 := (hp_monic.map Complex.ofRealHom).ne_zero
  obtain ⟨μ₀, hμ₀_mem, hμ₀_gt⟩ := hμ
  have haeval_iff : ∀ z : ℂ, Polynomial.aeval z p = 0 ↔ z ∈ pℂ.roots := fun z ↦ by
    rw [Polynomial.mem_roots hpℂ_ne, Polynomial.IsRoot.def, Polynomial.eval_map,
      Polynomial.aeval_def]
    rfl
  have hμ₀_root : μ₀ ∈ pℂ.roots :=
    (haeval_iff μ₀).mp ((mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly A μ₀).mp hμ₀_mem)
  let S : Finset ℝ := pℂ.roots.toFinset.image (fun z : ℂ ↦ ‖z‖)
  have hS_ne : S.Nonempty :=
    ⟨‖μ₀‖, Finset.mem_image.mpr ⟨μ₀, Multiset.mem_toFinset.mpr hμ₀_root, rfl⟩⟩
  let ρ : ℝ := S.max' hS_ne
  have hρ_gt_one : 1 < ρ :=
    hμ₀_gt.trans_le (Finset.le_max' S ‖μ₀‖
      (Finset.mem_image.mpr ⟨μ₀, Multiset.mem_toFinset.mpr hμ₀_root, rfl⟩))
  obtain ⟨z_max, hz_max_mem, hz_max_norm⟩ := Finset.mem_image.mp (Finset.max'_mem S hS_ne)
  have hz_max_root : Polynomial.aeval z_max p = 0 :=
    (haeval_iff z_max).mpr (Multiset.mem_toFinset.mp hz_max_mem)
  let S_lt : Finset ℝ := S.filter (· < ρ) ∪ {1}
  have hS_lt_ne : S_lt.Nonempty :=
    ⟨1, Finset.mem_union_right _ (Finset.mem_singleton_self 1)⟩
  let m : ℝ := S_lt.max' hS_lt_ne
  have hm_ge_one : 1 ≤ m :=
    Finset.le_max' S_lt 1 (Finset.mem_union_right _ (Finset.mem_singleton_self 1))
  have hm_lt_ρ : m < ρ := by
    have hm_mem := Finset.max'_mem S_lt hS_lt_ne
    rcases Finset.mem_union.mp hm_mem with h1 | h2
    · exact (Finset.mem_filter.mp h1).2
    · have hm1 : m = 1 := Finset.mem_singleton.mp h2
      rw [hm1]; exact hρ_gt_one
  let r : ℝ := (m + ρ) / 2
  have hr_gt_one : 1 < r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  have hr_lt_ρ : r < ρ := by dsimp only [r]; linarith
  have hm_lt_r : m < r := by dsimp only [r]; linarith
  have hroot_ne_r : ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ ≠ r := by
    intro z hz
    have hmemS : ‖z‖ ∈ S :=
      Finset.mem_image.mpr ⟨z, Multiset.mem_toFinset.mpr ((haeval_iff z).mp hz), rfl⟩
    have hle : ‖z‖ ≤ ρ := Finset.le_max' S ‖z‖ hmemS
    rcases eq_or_lt_of_le hle with heq | hlt
    · linarith
    · have hmem_lt : ‖z‖ ∈ S_lt :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmemS, hlt⟩)
      have hlem : ‖z‖ ≤ m := Finset.le_max' S_lt ‖z‖ hmem_lt
      linarith
  let F : Multiset ℝ[X] := UniqueFactorizationMonoid.normalizedFactors p
  have hF_assoc : Associated F.prod p :=
    UniqueFactorizationMonoid.prod_normalizedFactors hp_ne
  have hF_irr : ∀ q ∈ F, Irreducible q := fun q hq ↦
    UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
  let F_s : Multiset ℝ[X] := F.filter (fun q ↦ ∃ z : ℂ, Polynomial.aeval z q = 0 ∧ ‖z‖ < r)
  let F_u : Multiset ℝ[X] := F.filter (fun q ↦ ¬ ∃ z : ℂ, Polynomial.aeval z q = 0 ∧ ‖z‖ < r)
  obtain ⟨unit_c, hunit_eq⟩ := hF_assoc
  let p_s : ℝ[X] := F_s.prod
  let p_u : ℝ[X] := (unit_c : ℝ[X]) * F_u.prod
  have hp_eq : p = p_s * p_u := by
    have hadd : F_s + F_u = F := Multiset.filter_add_not _ F
    have hprod : F_s.prod * F_u.prod = F.prod := by rw [← Multiset.prod_add, hadd]
    calc p = F.prod * (unit_c : ℝ[X]) := hunit_eq.symm
      _ = (F_s.prod * F_u.prod) * (unit_c : ℝ[X]) := by rw [hprod]
      _ = p_s * p_u := by dsimp only [p_s, p_u]; ring
  have hps_roots : ∀ z : ℂ, Polynomial.aeval z p_s = 0 → ‖z‖ < r := by
    intro z hz
    have hprod0 : (F_s.map (Polynomial.aeval z)).prod = 0 := by
      simpa [p_s, map_multiset_prod] using hz
    obtain ⟨q, hq_mem, hqz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
    have hqF : q ∈ F := (Multiset.mem_filter.mp hq_mem).1
    obtain ⟨z', hz', hlt⟩ := (Multiset.mem_filter.mp hq_mem).2
    rw [aeval_eq_zero_of_irreducible_real_norm_eq (hF_irr q hqF) hqz hz']
    exact hlt
  have hpu_roots : ∀ z : ℂ, Polynomial.aeval z p_u = 0 → r < ‖z‖ := by
    intro z hz
    have hpz : Polynomial.aeval z p = 0 := by rw [hp_eq, map_mul, hz, mul_zero]
    rw [map_mul, mul_eq_zero] at hz
    have hFu0 : Polynomial.aeval z F_u.prod = 0 :=
      hz.resolve_left (unit_c.isUnit.map (Polynomial.aeval z)).ne_zero
    have hprod0 : (F_u.map (Polynomial.aeval z)).prod = 0 := by
      simpa [map_multiset_prod] using hFu0
    obtain ⟨q, hq_mem, hqz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
    have hnot : ¬ ∃ z' : ℂ, Polynomial.aeval z' q = 0 ∧ ‖z'‖ < r :=
      (Multiset.mem_filter.mp hq_mem).2
    have hge : r ≤ ‖z‖ := not_lt.mp fun hlt ↦ hnot ⟨z, hqz, hlt⟩
    exact lt_of_le_of_ne hge (hroot_ne_r z hpz).symm
  have hcop : IsCoprime p_s p_u := by
    have hgcd_unit : IsUnit (EuclideanDomain.gcd p_s p_u) := by
      by_contra hnu
      have hdeg : (EuclideanDomain.gcd p_s p_u).degree ≠ 0 := by
        intro h0
        have hnat : (EuclideanDomain.gcd p_s p_u).natDegree = 0 :=
          Polynomial.natDegree_eq_of_degree_eq_some h0
        have hne0 : EuclideanDomain.gcd p_s p_u ≠ 0 := by
          intro hg0; rw [hg0] at h0; simp at h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hnat] at hnu hne0
        have hc0 : (EuclideanDomain.gcd p_s p_u).coeff 0 ≠ 0 := fun h ↦ by
          apply hne0; simp [h]
        exact hnu (Polynomial.isUnit_C.mpr (Ne.isUnit hc0))
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (EuclideanDomain.gcd p_s p_u) hdeg
      obtain ⟨k₁, hk₁⟩ := EuclideanDomain.gcd_dvd_left p_s p_u
      obtain ⟨k₂, hk₂⟩ := EuclideanDomain.gcd_dvd_right p_s p_u
      have h1 : Polynomial.aeval z p_s = 0 := by rw [hk₁, map_mul, hz, zero_mul]
      have h2 : Polynomial.aeval z p_u = 0 := by rw [hk₂, map_mul, hz, zero_mul]
      linarith [hps_roots z h1, hpu_roots z h2]
    obtain ⟨g_u, hg_eq⟩ := hgcd_unit
    have hbez := EuclideanDomain.gcd_eq_gcd_ab p_s p_u
    refine ⟨(↑g_u⁻¹ : ℝ[X]) * EuclideanDomain.gcdA p_s p_u,
      (↑g_u⁻¹ : ℝ[X]) * EuclideanDomain.gcdB p_s p_u, ?_⟩
    have hmul := congr_arg ((↑g_u⁻¹ : ℝ[X]) * ·) hbez.symm
    rw [← hg_eq, Units.inv_mul] at hmul
    linear_combination hmul
  obtain ⟨u_pol, v_pol, huv⟩ := hcop
  let P_s : Matrix (Fin d) (Fin d) ℝ := Polynomial.aeval A (v_pol * p_u)
  let P_u : Matrix (Fin d) (Fin d) ℝ := Polynomial.aeval A (u_pol * p_s)
  have hCH : Polynomial.aeval A (p_s * p_u) = 0 := by
    rw [← hp_eq]; exact Matrix.aeval_self_charpoly A
  have hsum : P_s + P_u = 1 := by dsimp only [P_s, P_u]; rw [← map_add, add_comm, huv, map_one]
  have hPsPu : P_s * P_u = 0 := by
    dsimp only [P_s, P_u]
    rw [← map_mul, show v_pol * p_u * (u_pol * p_s) = (v_pol * u_pol) * (p_s * p_u) by ring,
      map_mul, hCH, mul_zero]
  have hPuPs : P_u * P_s = 0 := by
    dsimp only [P_s, P_u]
    rw [← map_mul, show u_pol * p_s * (v_pol * p_u) = (u_pol * v_pol) * (p_s * p_u) by ring,
      map_mul, hCH, mul_zero]
  have hPs_idem : P_s * P_s = P_s := by
    calc P_s * P_s = P_s * (1 - P_u) := by rw [← hsum]; simp
      _ = P_s := by rw [Matrix.mul_sub, Matrix.mul_one, hPsPu, sub_zero]
  have hPu_idem : P_u * P_u = P_u := by
    calc P_u * P_u = P_u * (1 - P_s) := by rw [← hsum]; simp
      _ = P_u := by rw [Matrix.mul_sub, Matrix.mul_one, hPuPs, sub_zero]
  have hcomm_s : A * P_s = P_s * A := by
    calc A * P_s = Polynomial.aeval A (Polynomial.X * (v_pol * p_u)) := by
          rw [map_mul, Polynomial.aeval_X]
      _ = Polynomial.aeval A ((v_pol * p_u) * Polynomial.X) := by rw [mul_comm]
      _ = P_s * A := by rw [map_mul, Polynomial.aeval_X]
  have hcomm_u : A * P_u = P_u * A := by
    calc A * P_u = Polynomial.aeval A (Polynomial.X * (u_pol * p_s)) := by
          rw [map_mul, Polynomial.aeval_X]
      _ = Polynomial.aeval A ((u_pol * p_s) * Polynomial.X) := by rw [mul_comm]
      _ = P_u * A := by rw [map_mul, Polynomial.aeval_X]
  have hps_kill : Polynomial.aeval A p_s * P_s = 0 := by
    dsimp only [P_s]
    rw [← map_mul, show p_s * (v_pol * p_u) = v_pol * (p_s * p_u) by ring, map_mul, hCH, mul_zero]
  have hpu_kill : Polynomial.aeval A p_u * P_u = 0 := by
    dsimp only [P_u]
    rw [← map_mul, show p_u * (u_pol * p_s) = u_pol * (p_s * p_u) by ring, map_mul, hCH, mul_zero]
  have hmap_zero : (0 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofRealHom = 0 := by ext i j; simp
  have hmap_add : ∀ X Y : Matrix (Fin d) (Fin d) ℝ,
      (X + Y).map Complex.ofRealHom = X.map Complex.ofRealHom + Y.map Complex.ofRealHom :=
    fun X Y ↦ by ext i j; simp
  have hmap_smul : ∀ (c : ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
      (c • B).map Complex.ofRealHom = (c : ℂ) • B.map Complex.ofRealHom :=
    fun c B ↦ by ext i j; simp [Complex.ofReal_mul]
  have haeval_eig : ∀ (q : ℝ[X]) (μ : ℂ) (w : Fin d → ℂ),
      A.map Complex.ofRealHom *ᵥ w = μ • w →
      (Polynomial.aeval A q).map Complex.ofRealHom *ᵥ w = Polynomial.aeval μ q • w := by
    intro q μ w hw
    have hmap_sum : ∀ (s : Finset ℕ) (g : ℕ → Matrix (Fin d) (Fin d) ℝ),
        (∑ k ∈ s, g k).map Complex.ofRealHom = ∑ k ∈ s, (g k).map Complex.ofRealHom := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => exact hmap_zero
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hmap_add, ih]
    rw [Polynomial.as_sum_support q, map_sum, hmap_sum, Matrix.sum_mulVec, map_sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmap :
        (Polynomial.aeval A (Polynomial.monomial k (q.coeff k))).map Complex.ofRealHom =
          (q.coeff k : ℂ) • (A.map Complex.ofRealHom) ^ k := by
      have hmp : ∀ r : ℕ, (A ^ r).map Complex.ofRealHom = (A.map Complex.ofRealHom) ^ r := by
        intro r
        induction r with
        | zero => ext i j; simp [Matrix.one_apply]
        | succ m ih => rw [pow_succ, pow_succ, Matrix.map_mul, ih]
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, hmap_smul, hmp k]
    rw [hmap, Matrix.smul_mulVec, pow_mulVec_eq_pow_smul hw k, smul_smul,
      Polynomial.aeval_monomial]; rfl
  let A_s : Matrix (Fin d) (Fin d) ℝ := r⁻¹ • (A * P_s)
  have hAs_schur : A_s.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
    intro μ hμ_sp
    obtain ⟨w, hw_ne, hAs_w⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_sp
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · have hPs_As : P_s * A_s = A_s := by
        dsimp only [A_s]
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← hcomm_s, Matrix.mul_assoc, hPs_idem]
      have hPs_w : P_s.map Complex.ofRealHom *ᵥ w = w := by
        have h1 : P_s.map Complex.ofRealHom *ᵥ (μ • w) = μ • w := by
          rw [← hAs_w, Matrix.mulVec_mulVec, ← Matrix.map_mul, hPs_As, hAs_w]
        rw [Matrix.mulVec_smul] at h1
        exact smul_right_injective (Fin d → ℂ) hμ0 h1
      have hA_w : A.map Complex.ofRealHom *ᵥ w = ((r : ℂ) * μ) • w := by
        have h1 : (r • A_s).map Complex.ofRealHom *ᵥ w = ((r : ℂ) * μ) • w := by
          rw [hmap_smul, Matrix.smul_mulVec, hAs_w, smul_smul]
        have hrAs : r • A_s = A * P_s := by
          dsimp only [A_s]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        rwa [hrAs, Matrix.map_mul, ← Matrix.mulVec_mulVec, hPs_w] at h1
      have hkill_w : Polynomial.aeval ((r : ℂ) * μ) p_s • w = 0 := by
        calc Polynomial.aeval ((r : ℂ) * μ) p_s • w
            = (Polynomial.aeval A p_s).map Complex.ofRealHom *ᵥ w :=
              (haeval_eig p_s ((r : ℂ) * μ) w hA_w).symm
          _ = (Polynomial.aeval A p_s * P_s).map Complex.ofRealHom *ᵥ w := by
              rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hPs_w]
          _ = 0 := by rw [hps_kill, hmap_zero, Matrix.zero_mulVec]
      have hroot_s : Polynomial.aeval ((r : ℂ) * μ) p_s = 0 :=
        (smul_eq_zero.mp hkill_w).resolve_right hw_ne
      have hlt : ‖(r : ℂ) * μ‖ < r := hps_roots _ hroot_s
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hlt
      exact (lt_div_iff₀' hr_pos).mpr hlt |>.trans_eq (div_self hr_pos.ne')
  let M : Matrix (Fin d) (Fin d) ℝ := A * P_u + P_s
  have hM_unit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    have h0_sp : (0 : ℂ) ∈ spectrum ℂ (M.map Complex.ofRealHom) := by
      rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff, Matrix.isUnit_iff_isUnit_det]
      have hdetC : (M.map Complex.ofRealHom).det = 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet0, map_zero]
      rw [hdetC]
      exact not_isUnit_zero
    obtain ⟨w, hw_ne, hMw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp h0_sp
    rw [zero_smul] at hMw
    have hPs_M : P_s * M = P_s := by
      dsimp only [M]
      rw [Matrix.mul_add, ← Matrix.mul_assoc, ← hcomm_s, Matrix.mul_assoc, hPsPu, mul_zero,
        zero_add, hPs_idem]
    have hPs_w : P_s.map Complex.ofRealHom *ᵥ w = 0 := by
      calc P_s.map Complex.ofRealHom *ᵥ w
          = (P_s * M).map Complex.ofRealHom *ᵥ w := by rw [hPs_M]
        _ = P_s.map Complex.ofRealHom *ᵥ (M.map Complex.ofRealHom *ᵥ w) := by
            rw [Matrix.map_mul, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hMw, Matrix.mulVec_zero]
    have hmap_one : (1 : Matrix (Fin d) (Fin d) ℝ).map Complex.ofRealHom = 1 := by
      ext i j; simp [Matrix.one_apply]
    have hPu_w : P_u.map Complex.ofRealHom *ᵥ w = w := by
      have h1 : (P_s + P_u).map Complex.ofRealHom *ᵥ w = w := by
        rw [hsum, hmap_one, Matrix.one_mulVec]
      rwa [hmap_add, Matrix.add_mulVec, hPs_w, zero_add] at h1
    have hA_w : A.map Complex.ofRealHom *ᵥ w = (0 : ℂ) • w := by
      rw [zero_smul]
      have h1 : (A * P_u + P_s).map Complex.ofRealHom *ᵥ w = 0 := hMw
      rwa [hmap_add, Matrix.add_mulVec, hPs_w, add_zero, Matrix.map_mul,
        ← Matrix.mulVec_mulVec, hPu_w] at h1
    have hkill_w : Polynomial.aeval (0 : ℂ) p_u • w = 0 := by
      calc Polynomial.aeval (0 : ℂ) p_u • w
          = (Polynomial.aeval A p_u).map Complex.ofRealHom *ᵥ w :=
            (haeval_eig p_u 0 w hA_w).symm
        _ = (Polynomial.aeval A p_u * P_u).map Complex.ofRealHom *ᵥ w := by
            rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hPu_w]
        _ = 0 := by rw [hpu_kill, hmap_zero, Matrix.zero_mulVec]
    have hroot_u : Polynomial.aeval (0 : ℂ) p_u = 0 :=
      (smul_eq_zero.mp hkill_w).resolve_right hw_ne
    have hlt := hpu_roots 0 hroot_u
    rw [norm_zero] at hlt
    linarith
  have hM_inv_mul : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
  have hM_mul_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
  have hcomm_M_Pu : M * P_u = P_u * M := by
    dsimp only [M]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hPu_idem, hPsPu, add_zero,
      ← Matrix.mul_assoc P_u A P_u, ← hcomm_u, Matrix.mul_assoc A P_u P_u, hPu_idem, hPuPs,
      add_zero]
  have hcomm_Minv_Pu : M⁻¹ * P_u = P_u * M⁻¹ := by
    calc M⁻¹ * P_u = M⁻¹ * (P_u * (M * M⁻¹)) := by rw [hM_mul_inv, Matrix.mul_one]
      _ = M⁻¹ * ((M * P_u) * M⁻¹) := by rw [← Matrix.mul_assoc P_u M M⁻¹, ← hcomm_M_Pu]
      _ = P_u * M⁻¹ := by simp only [← Matrix.mul_assoc, hM_inv_mul, Matrix.one_mul]
  have hcomm_M_A : A * M = M * A := by
    dsimp only [M]
    rw [Matrix.mul_add, Matrix.add_mul, hcomm_u, ← Matrix.mul_assoc A P_u A, ← hcomm_u, hcomm_s]
  have hcomm_Minv_A : A * M⁻¹ = M⁻¹ * A := by
    calc A * M⁻¹ = (M⁻¹ * M) * (A * M⁻¹) := by rw [hM_inv_mul, Matrix.one_mul]
      _ = M⁻¹ * ((A * M) * M⁻¹) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc M A, ← hcomm_M_A]
      _ = M⁻¹ * A := by simp only [Matrix.mul_assoc, hM_mul_inv, Matrix.mul_one]
  let B_u : Matrix (Fin d) (Fin d) ℝ := r • (M⁻¹ * P_u)
  have hPu_Bu : P_u * B_u = B_u := by
    dsimp only [B_u]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← hcomm_Minv_Pu, Matrix.mul_assoc, hPu_idem]
  have hM_Pu : M * P_u = A * P_u := by
    dsimp only [M]; rw [Matrix.add_mul, Matrix.mul_assoc, hPu_idem, hPsPu, add_zero]
  have hBu_APu : B_u * (A * P_u) = r • P_u := by
    dsimp only [B_u]
    rw [Matrix.smul_mul, Matrix.mul_assoc, hcomm_u, ← Matrix.mul_assoc P_u P_u A, hPu_idem,
      ← hcomm_u, ← hM_Pu, ← Matrix.mul_assoc, hM_inv_mul, Matrix.one_mul]
  have hA_Bu : A * B_u = r • P_u := by
    calc A * B_u = r • (M⁻¹ * (A * P_u)) := by
          dsimp only [B_u]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, hcomm_Minv_A, Matrix.mul_assoc]
      _ = r • P_u := by rw [← hM_Pu, ← Matrix.mul_assoc, hM_inv_mul, Matrix.one_mul]
  have hBu_schur : B_u.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
    intro μ hμ_sp
    obtain ⟨w, hw_ne, hBu_w⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_sp
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · have hPu_w : P_u.map Complex.ofRealHom *ᵥ w = w := by
        have h1 : P_u.map Complex.ofRealHom *ᵥ (μ • w) = μ • w := by
          rw [← hBu_w, Matrix.mulVec_mulVec, ← Matrix.map_mul, hPu_Bu, hBu_w]
        rw [Matrix.mulVec_smul] at h1
        exact smul_right_injective (Fin d → ℂ) hμ0 h1
      have hA_w : A.map Complex.ofRealHom *ᵥ w = ((r : ℂ) * μ⁻¹) • w := by
        have h1 : (A * B_u).map Complex.ofRealHom *ᵥ w = (r : ℂ) • w := by
          rw [hA_Bu, hmap_smul, Matrix.smul_mulVec, hPu_w]
        rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hBu_w, Matrix.mulVec_smul] at h1
        have h2 := congr_arg (μ⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul, smul_smul, mul_comm] at h2
        exact h2
      have hkill_w : Polynomial.aeval ((r : ℂ) * μ⁻¹) p_u • w = 0 := by
        calc Polynomial.aeval ((r : ℂ) * μ⁻¹) p_u • w
            = (Polynomial.aeval A p_u).map Complex.ofRealHom *ᵥ w :=
              (haeval_eig p_u ((r : ℂ) * μ⁻¹) w hA_w).symm
          _ = (Polynomial.aeval A p_u * P_u).map Complex.ofRealHom *ᵥ w := by
              rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hPu_w]
          _ = 0 := by rw [hpu_kill, hmap_zero, Matrix.zero_mulVec]
      have hroot_u : Polynomial.aeval ((r : ℂ) * μ⁻¹) p_u = 0 :=
        (smul_eq_zero.mp hkill_w).resolve_right hw_ne
      have hgt : r < ‖(r : ℂ) * μ⁻¹‖ := hpu_roots _ hroot_u
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_inv] at hgt
      have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
      have hmul := mul_lt_mul_of_pos_right hgt hμ_pos
      rw [mul_assoc, inv_mul_cancel₀ hμ_pos.ne', mul_one] at hmul
      exact (mul_lt_iff_lt_one_right hr_pos).mp hmul
  have hPu_ne : P_u ≠ 0 := by
    intro hPu0
    have hz_sp : z_max ∈ spectrum ℂ (A.map Complex.ofRealHom) :=
      (mem_complexifiedSpectrum_toLin'_iff_mem_spectrum_map A z_max).mp
        ((mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly A z_max).mpr hz_max_root)
    obtain ⟨w, hw_ne, hAw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hz_sp
    have hps_ne : Polynomial.aeval z_max p_s ≠ 0 := fun h0 ↦
      (hps_roots z_max h0).not_ge (hz_max_norm ▸ hr_lt_ρ.le)
    have hpu_0 : Polynomial.aeval z_max p_u = 0 := by
      have := hz_max_root; rw [hp_eq, map_mul, mul_eq_zero] at this
      exact this.resolve_left hps_ne
    have hval1 : Polynomial.aeval z_max (u_pol * p_s) = 1 := by
      have h1 := congr_arg (Polynomial.aeval z_max) huv
      rwa [map_add, map_mul (Polynomial.aeval z_max) v_pol p_u, hpu_0, mul_zero, add_zero,
        map_one] at h1
    have hPuw : P_u.map Complex.ofRealHom *ᵥ w = w := by
      simpa [P_u, hval1] using haeval_eig (u_pol * p_s) z_max w hAw
    rw [hPu0, hmap_zero, Matrix.zero_mulVec] at hPuw
    exact hw_ne hPuw.symm
  have hex_u0 : ∃ u₀ : Fin d → ℝ, u₀ ≠ 0 ∧ P_u *ᵥ u₀ = u₀ := by
    have hex_ij : ∃ i j : Fin d, P_u i j ≠ 0 := by
      by_contra hall; push Not at hall; exact hPu_ne (Matrix.ext hall)
    obtain ⟨i, j, hij⟩ := hex_ij
    refine ⟨P_u *ᵥ Pi.single j 1, fun h0 ↦ hij (by simpa using congr_fun h0 i), ?_⟩
    rw [Matrix.mulVec_mulVec, hPu_idem]
  exact ⟨r, hr_gt_one, P_s, P_u, A_s, B_u, hsum, hPs_idem, hPu_idem, hPsPu, hPuPs,
    hcomm_s, hcomm_u, rfl, hAs_schur, hBu_APu, hPu_Bu, hBu_schur, hex_u0⟩

private lemma not_isDiscreteLyapunovStable_fin_of_exists_one_lt_norm {d : ℕ}
    {g : (Fin d → ℝ) → (Fin d → ℝ)} {A : Matrix (Fin d) (Fin d) ℝ}
    (hg0 : g 0 = 0) (hg : HasFDerivAt g (Matrix.mulVecLin A).toContinuousLinearMap 0)
    (hμ : ∃ μ ∈ complexifiedSpectrum (Matrix.toLin' A), 1 < ‖μ‖) :
    ¬ IsDiscreteLyapunovStable g 0 := by
  obtain ⟨r, hr_gt_one, P_s, P_u, A_s, B_u, hsum, hPs_idem, hPu_idem, hPsPu, hPuPs,
    hcomm_s, hcomm_u, hAs_def, hAs_schur, hBu_APu, hPu_Bu, hBu_schur, u₀, hu₀_ne, hPu_u₀⟩ :=
    exists_spectral_splitting_of_exists_one_lt_norm A hμ
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  let W_s : Matrix (Fin d) (Fin d) ℝ := Matrix.steinSeries A_s 1
  let W_u : Matrix (Fin d) (Fin d) ℝ := Matrix.steinSeries B_u 1
  have hWs_posDef : W_s.PosDef := hAs_schur.posDef_steinSeries Matrix.PosDef.one
  have hWu_posDef : W_u.PosDef := hBu_schur.posDef_steinSeries Matrix.PosDef.one
  obtain ⟨θ_s, hθs, hAs_contr⟩ := hAs_schur.exists_steinInnerNorm_contraction
  obtain ⟨θ_u, hθu, hBu_contr⟩ := hBu_schur.exists_steinInnerNorm_contraction
  let s : (Fin d → ℝ) → ℝ := fun z ↦ Matrix.steinInnerNorm W_s (P_s *ᵥ z)
  let u : (Fin d → ℝ) → ℝ := fun z ↦ Matrix.steinInnerNorm W_u (P_u *ᵥ z)
  have hs_lin : ∀ z : Fin d → ℝ, s (A *ᵥ z) ≤ θ_s * r * s z := fun z ↦ by
    have h1 : P_s *ᵥ (A *ᵥ z) = r • (A_s *ᵥ (P_s *ᵥ z)) := by
      rw [hAs_def, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hPs_idem, hcomm_s]
    dsimp only [s]
    rw [h1, Matrix.steinInnerNorm_smul, abs_of_pos hr_pos]
    have := mul_le_mul_of_nonneg_left (hAs_contr (P_s *ᵥ z)) hr_pos.le
    linarith
  have hu_lin : ∀ z : Fin d → ℝ, θ_u⁻¹ * r * u z ≤ u (A *ᵥ z) := fun z ↦ by
    have h1 : r • (P_u *ᵥ z) = B_u *ᵥ (P_u *ᵥ (A *ᵥ z)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc B_u P_u A,
        ← hcomm_u, hBu_APu, Matrix.smul_mulVec]
    have h2 : r * u z ≤ θ_u * u (A *ᵥ z) := by
      have hlhs : r * u z = Matrix.steinInnerNorm W_u (r • (P_u *ᵥ z)) := by
        dsimp only [u]; rw [Matrix.steinInnerNorm_smul, abs_of_pos hr_pos]
      rw [hlhs, h1]
      exact hBu_contr (P_u *ᵥ (A *ᵥ z))
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hθu.1.le)
    rw [← mul_assoc θ_u⁻¹ θ_u, inv_mul_cancel₀ hθu.1.ne', one_mul] at h3
    simpa [mul_assoc] using h3
  obtain ⟨cs₁, hcs₁, cs₂, hcs₂, hWs_eq⟩ := Matrix.exists_steinInnerNorm_equiv_norm hWs_posDef
  obtain ⟨cu₁, hcu₁, cu₂, hcu₂, hWu_eq⟩ := Matrix.exists_steinInnerNorm_equiv_norm hWu_posDef
  let C_hi : ℝ := max (cs₂ * ‖(Matrix.mulVecLin P_s).toContinuousLinearMap‖)
    (cu₂ * ‖(Matrix.mulVecLin P_u).toContinuousLinearMap‖) + 1
  have hC_hi_pos : 0 < C_hi := by
    have : 0 ≤ max (cs₂ * ‖(Matrix.mulVecLin P_s).toContinuousLinearMap‖)
      (cu₂ * ‖(Matrix.mulVecLin P_u).toContinuousLinearMap‖) :=
      le_max_of_le_left (mul_nonneg hcs₂.le (norm_nonneg _))
    dsimp only [C_hi]; linarith
  have hs_hi : ∀ z : Fin d → ℝ, s z ≤ C_hi * ‖z‖ := fun z ↦ by
    have h1 : s z ≤ cs₂ * ‖(Matrix.mulVecLin P_s).toContinuousLinearMap‖ * ‖z‖ := by
      dsimp only [s]
      exact (hWs_eq (P_s *ᵥ z)).2.trans
        ((mul_le_mul_of_nonneg_left ((Matrix.mulVecLin P_s).toContinuousLinearMap.le_opNorm z)
          hcs₂.le).trans_eq (mul_assoc _ _ _).symm)
    have h2 : cs₂ * ‖(Matrix.mulVecLin P_s).toContinuousLinearMap‖ ≤ C_hi :=
      (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))
  have hu_hi : ∀ z : Fin d → ℝ, u z ≤ C_hi * ‖z‖ := fun z ↦ by
    have h1 : u z ≤ cu₂ * ‖(Matrix.mulVecLin P_u).toContinuousLinearMap‖ * ‖z‖ := by
      dsimp only [u]
      exact (hWu_eq (P_u *ᵥ z)).2.trans
        ((mul_le_mul_of_nonneg_left ((Matrix.mulVecLin P_u).toContinuousLinearMap.le_opNorm z)
          hcu₂.le).trans_eq (mul_assoc _ _ _).symm)
    have h2 : cu₂ * ‖(Matrix.mulVecLin P_u).toContinuousLinearMap‖ ≤ C_hi :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))
  let C_lo : ℝ := max cs₁⁻¹ cu₁⁻¹
  have hC_lo_pos : 0 < C_lo := lt_max_of_lt_left (inv_pos.mpr hcs₁)
  have hnorm_le_su : ∀ z : Fin d → ℝ, ‖z‖ ≤ C_lo * (s z + u z) := fun z ↦ by
    have hz_eq : z = P_s *ᵥ z + P_u *ᵥ z := by
      rw [← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
    have h1 : ‖P_s *ᵥ z‖ ≤ cs₁⁻¹ * s z := by
      have := mul_le_mul_of_nonneg_left (hWs_eq (P_s *ᵥ z)).1 (inv_nonneg.mpr hcs₁.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hcs₁.ne', one_mul] at this
    have h2 : ‖P_u *ᵥ z‖ ≤ cu₁⁻¹ * u z := by
      have := mul_le_mul_of_nonneg_left (hWu_eq (P_u *ᵥ z)).1 (inv_nonneg.mpr hcu₁.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hcu₁.ne', one_mul] at this
    calc ‖z‖ = ‖P_s *ᵥ z + P_u *ᵥ z‖ := by rw [← hz_eq]
      _ ≤ ‖P_s *ᵥ z‖ + ‖P_u *ᵥ z‖ := norm_add_le _ _
      _ ≤ cs₁⁻¹ * s z + cu₁⁻¹ * u z := add_le_add h1 h2
      _ ≤ C_lo * s z + C_lo * u z := add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Matrix.steinInnerNorm_nonneg _ _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Matrix.steinInnerNorm_nonneg _ _))
      _ = C_lo * (s z + u z) := (mul_add _ _ _).symm
  have hθu_inv_gt : 1 < θ_u⁻¹ := one_lt_inv_iff₀.mpr ⟨hθu.1, hθu.2⟩
  let γ : ℝ := min ((θ_u⁻¹ - 1) * r) ((1 - θ_s) * r)
  have hγ_pos : 0 < γ :=
    lt_min (mul_pos (by linarith) hr_pos) (mul_pos (by linarith [hθs.2]) hr_pos)
  let η : ℝ := γ / (2 * C_hi * C_lo)
  have hη_pos : 0 < η := div_pos hγ_pos (by positivity)
  obtain ⟨ε₀, hε₀_pos, hrem⟩ := Metric.eventually_nhds_iff.mp (hg.isLittleO.bound hη_pos)
  have hcone_step : ∀ z : Fin d → ℝ, ‖z‖ < ε₀ → s z ≤ u z →
      r * u z ≤ u (g z) ∧ s (g z) ≤ u (g z) := by
    intro z hz_lt hcone
    let rem : Fin d → ℝ := g z - A *ᵥ z
    have hg_eq : g z = A *ᵥ z + rem := by simp [rem]
    have hrem_norm : ‖rem‖ ≤ η * ‖z‖ := by
      have hdist : dist z 0 < ε₀ := by rwa [dist_zero_right]
      simpa [rem, hg0] using hrem hdist
    have hz_le_u : ‖z‖ ≤ 2 * C_lo * u z := by
      have := hnorm_le_su z
      nlinarith
    have hrem_su : C_hi * ‖rem‖ ≤ γ * u z := by
      calc C_hi * ‖rem‖
          ≤ C_hi * (η * ‖z‖) := mul_le_mul_of_nonneg_left hrem_norm hC_hi_pos.le
        _ ≤ C_hi * (η * (2 * C_lo * u z)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_le_u hη_pos.le) hC_hi_pos.le
        _ = (2 * C_hi * C_lo * η) * u z := by ring
        _ = γ * u z := by
            dsimp only [η]
            have hden : (2 * C_hi * C_lo) ≠ 0 := by positivity
            rw [mul_div_cancel₀ _ hden]
    have hs_rem : s rem ≤ (1 - θ_s) * r * u z :=
      (hs_hi rem).trans (hrem_su.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Matrix.steinInnerNorm_nonneg _ _)))
    have hu_rem : u rem ≤ (θ_u⁻¹ - 1) * r * u z :=
      (hu_hi rem).trans (hrem_su.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Matrix.steinInnerNorm_nonneg _ _)))
    have hu_gz : r * u z ≤ u (g z) := by
      have htri : u (A *ᵥ z) ≤ u (g z) + u rem := by
        have hsub : P_u *ᵥ (A *ᵥ z) = P_u *ᵥ (g z) - P_u *ᵥ rem := by
          rw [hg_eq, Matrix.mulVec_add]; abel
        dsimp only [u]
        rw [hsub]
        exact Matrix.steinInnerNorm_sub_le hWu_posDef.posSemidef _ _
      have hlin := hu_lin z
      linarith
    have hs_gz : s (g z) ≤ r * u z := by
      have htri : s (g z) ≤ s (A *ᵥ z) + s rem := by
        dsimp only [s]
        rw [hg_eq, Matrix.mulVec_add]
        exact Matrix.steinInnerNorm_add_le hWs_posDef.posSemidef _ _
      have h1 : θ_s * r * s z ≤ θ_s * r * u z :=
        mul_le_mul_of_nonneg_left hcone (mul_nonneg hθs.1.le hr_pos.le)
      linarith [hs_lin z]
    exact ⟨hu_gz, hs_gz.trans hu_gz⟩
  intro hstab
  obtain ⟨δ, hδ_pos, hδ⟩ := (isDiscreteLyapunovStable_iff_norm.mp hstab) ε₀ hε₀_pos
  have hu₀_norm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let z₀ : Fin d → ℝ := (δ / (2 * ‖u₀‖)) • u₀
  have hc_pos : 0 < δ / (2 * ‖u₀‖) := div_pos hδ_pos (by positivity)
  have hz₀_norm : ‖z₀‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hcalc : δ / (2 * ‖u₀‖) * ‖u₀‖ = δ / 2 := by field_simp [hu₀_norm_pos.ne']
    linarith
  have horbit_lt : ∀ n : ℕ, ‖g^[n] z₀‖ < ε₀ := fun n ↦ by
    simpa using hδ z₀ (by simpa using hz₀_norm) n
  have hPs_u₀ : P_s *ᵥ u₀ = 0 := by
    rw [← hPu_u₀, Matrix.mulVec_mulVec, hPsPu, Matrix.zero_mulVec]
  have hs_z₀ : s z₀ = 0 := by
    dsimp only [s, z₀]
    rw [Matrix.mulVec_smul, hPs_u₀, smul_zero, Matrix.steinInnerNorm_zero]
  have hu_z₀_pos : 0 < u z₀ := by
    dsimp only [u, z₀]
    rw [Matrix.mulVec_smul, hPu_u₀, Matrix.steinInnerNorm_smul, abs_of_pos hc_pos]
    exact mul_pos hc_pos (Matrix.steinInnerNorm_pos_of_ne_zero hWu_posDef hu₀_ne)
  have horbit_grow :
      ∀ n : ℕ, s (g^[n] z₀) ≤ u (g^[n] z₀) ∧ r ^ n * u z₀ ≤ u (g^[n] z₀) := by
    intro n
    induction n with
    | zero => simp [hs_z₀, hu_z₀_pos.le]
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      obtain ⟨hstep_u, hstep_cone⟩ := hcone_step (g^[n] z₀) (horbit_lt n) ih.1
      refine ⟨hstep_cone, ?_⟩
      calc r * r ^ n * u z₀
          = r * (r ^ n * u z₀) := by ring
        _ ≤ r * u (g^[n] z₀) := mul_le_mul_of_nonneg_left ih.2 hr_pos.le
        _ ≤ u (g (g^[n] z₀)) := hstep_u
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hr_gt_one).eventually_gt_atTop
      (C_hi * ε₀ / u z₀)).exists
  have hgt : C_hi * ε₀ < r ^ N * u z₀ := (div_lt_iff₀ hu_z₀_pos).mp hN
  have hlt_N : u (g^[N] z₀) < C_hi * ε₀ :=
    (hu_hi (g^[N] z₀)).trans_lt (mul_lt_mul_of_pos_left (horbit_lt N) hC_hi_pos)
  linarith [(horbit_grow N).2]

private lemma exists_affine_conjugacy_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {xstar : E} {L : E →L[ℝ] E}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) :
    ∃ (φ : E ≃ₜ (Fin (Module.finrank ℝ E) → ℝ)) (g : (Fin (Module.finrank ℝ E) → ℝ) →
        (Fin (Module.finrank ℝ E) → ℝ)) (A : Matrix (Fin (Module.finrank ℝ E))
        (Fin (Module.finrank ℝ E)) ℝ),
      Function.Semiconj φ f g ∧ φ xstar = 0 ∧ g 0 = 0 ∧
      HasFDerivAt g (Matrix.mulVecLin A).toContinuousLinearMap 0 ∧
      complexifiedSpectrum (Matrix.toLin' A) = complexifiedSpectrum L.toLinearMap := by
  let d : ℕ := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let φ : E ≃ₜ (Fin d → ℝ) := (Homeomorph.subRight xstar).trans e.toHomeomorph
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun y ↦ φ (f (φ.symm y))
  let A : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix' (e.toLinearEquiv.conj L.toLinearMap)
  have hφ_apply : ∀ x : E, φ x = e (x - xstar) := fun _ ↦ rfl
  have hφ_symm : ∀ y : Fin d → ℝ, φ.symm y = e.symm y + xstar := fun _ ↦ rfl
  have hsemiconj : Function.Semiconj φ f g := fun x ↦ by
    dsimp only [g]; rw [φ.symm_apply_apply]
  have hφ_xstar : φ xstar = 0 := by rw [hφ_apply, sub_self, map_zero]
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [hφ_symm, map_zero, zero_add, hfix, hφ_xstar]
  have hspec : complexifiedSpectrum (Matrix.toLin' A) = complexifiedSpectrum L.toLinearMap := by
    rw [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']
    exact complexifiedSpectrum_conj_eq e.toLinearEquiv L.toLinearMap
  have hA_clm : (Matrix.mulVecLin A).toContinuousLinearMap =
      e.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap) := by
    ext y i
    change (Matrix.toLin' A y) i = e (L (e.symm y)) i
    simp [A]
  have hg_fderiv : HasFDerivAt g (Matrix.mulVecLin A).toContinuousLinearMap 0 := by
    rw [hA_clm]
    have h1 :
        HasFDerivAt (fun y : Fin d → ℝ ↦ e.symm y + xstar) e.symm.toContinuousLinearMap 0 :=
      e.symm.toContinuousLinearMap.hasFDerivAt.add_const xstar
    have hf' : HasFDerivAt f L (e.symm 0 + xstar) := by simpa using hf
    have h2 : HasFDerivAt (fun y : Fin d → ℝ ↦ f (e.symm y + xstar) - xstar)
        (L.comp e.symm.toContinuousLinearMap) 0 :=
      (hf'.comp 0 h1).sub_const xstar
    have h3 : HasFDerivAt (fun y : Fin d → ℝ ↦ e (f (e.symm y + xstar) - xstar))
        (e.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap)) 0 :=
      e.toContinuousLinearMap.hasFDerivAt.comp 0 h2
    exact h3
  exact ⟨φ, g, A, hsemiconj, hφ_xstar, hg0, hg_fderiv, hspec⟩

/-- **Lyapunov first-method instability theorem**: if `xstar` is a fixed point of `f : E → E` on a
finite-dimensional real normed space with Fréchet derivative `L` admitting an eigenvalue `μ` with
`1 < ‖μ‖`, then `xstar` is not discrete-time Lyapunov stable. -/
theorem not_isDiscreteLyapunovStable_of_exists_one_lt_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {xstar : E} {L : E →L[ℝ] E}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar)
    (hμ : ∃ μ ∈ complexifiedSpectrum L.toLinearMap, 1 < ‖μ‖) :
    ¬ IsDiscreteLyapunovStable f xstar := by
  obtain ⟨φ, g, A, hsemiconj, hφ0, hg0, hg, hspec⟩ := exists_affine_conjugacy_fin hfix hf
  rw [← isDiscreteLyapunovStable_homeomorph_iff φ hsemiconj, hφ0]
  rw [← hspec] at hμ
  exact not_isDiscreteLyapunovStable_fin_of_exists_one_lt_norm hg0 hg hμ

/-- Corollary of Lyapunov first-method instability: an eigenvalue of modulus `> 1` precludes
discrete-time local asymptotic stability. -/
theorem not_isDiscreteLocallyAsymptoticallyStable_of_exists_one_lt_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {xstar : E} {L : E →L[ℝ] E}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar)
    (hμ : ∃ μ ∈ complexifiedSpectrum L.toLinearMap, 1 < ‖μ‖) :
    ¬ IsDiscreteLocallyAsymptoticallyStable f xstar :=
  fun h ↦ not_isDiscreteLyapunovStable_of_exists_one_lt_norm hfix hf hμ h.isDiscreteLyapunovStable

/-- Coordinate-free nonlinear Schur linearization on any finite-dimensional real normed space `E`:
if `f xstar = xstar`, `HasFDerivAt f L xstar`, and `IsDiscreteAttracting L.toLinearMap`, then
`xstar` is discrete-time locally asymptotically stable. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_isDiscreteAttracting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {xstar : E} {L : E →L[ℝ] E}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar)
    (hattr : IsDiscreteAttracting L.toLinearMap) :
    IsDiscreteLocallyAsymptoticallyStable f xstar := by
  obtain ⟨φ, g, A, hsemiconj, hφ0, hg0, hg, hspec⟩ := exists_affine_conjugacy_fin hfix hf
  rw [← isDiscreteLocallyAsymptoticallyStable_homeomorph_iff φ hsemiconj, hφ0]
  have hA_attr : IsDiscreteAttracting (Matrix.toLin' A) := by
    rw [isDiscreteAttracting_iff, hspec]
    exact hattr
  exact isDiscreteLocallyAsymptoticallyStable_of_isSchurStable hg0 hg
    ((isDiscreteAttracting_toLin'_iff_isSchurStable A).mp hA_attr)

/-- Every discrete-time attracting fixed point on a finite-dimensional real normed space is locally
asymptotically stable. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_isDiscreteAttractingPt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {xstar : E} (h : IsDiscreteAttractingPt f xstar) :
    IsDiscreteLocallyAsymptoticallyStable f xstar :=
  isDiscreteLocallyAsymptoticallyStable_of_isDiscreteAttracting
    h.isFixedPt h.differentiableAt.hasFDerivAt h.isDiscreteAttracting

/-- **Hyperbolic local asymptotic stability dichotomy**: at a discrete-time hyperbolic fixed point
`xstar` on a finite-dimensional real normed space, local asymptotic stability holds if and only if
the linearization is discrete-time attracting. -/
theorem isDiscreteLocallyAsymptoticallyStable_iff_isDiscreteAttracting_of_hyperbolic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {xstar : E} (h : IsDiscreteHyperbolicPt f xstar) :
    IsDiscreteLocallyAsymptoticallyStable f xstar ↔
      IsDiscreteAttracting (fderiv ℝ f xstar).toLinearMap := by
  refine ⟨fun hstab ↦ ?_,
    isDiscreteLocallyAsymptoticallyStable_of_isDiscreteAttracting h.isFixedPt
      h.differentiableAt.hasFDerivAt⟩
  intro z hz
  have hne1 : ‖z‖ ≠ 1 := h.isDiscreteHyperbolic z hz
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · exact hlt
  · exact False.elim (not_isDiscreteLocallyAsymptoticallyStable_of_exists_one_lt_norm
      h.isFixedPt h.differentiableAt.hasFDerivAt ⟨z, hz, hgt⟩ hstab)

/-- **Hyperbolic Lyapunov instability dichotomy**: at a discrete-time hyperbolic fixed point `xstar`
on a finite-dimensional real normed space, `xstar` fails to be Lyapunov stable if and only if the
linearization has a complexified eigenvalue of modulus strictly greater than `1`. -/
theorem not_isDiscreteLyapunovStable_iff_exists_one_lt_norm_of_hyperbolic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {xstar : E} (h : IsDiscreteHyperbolicPt f xstar) :
    ¬ IsDiscreteLyapunovStable f xstar ↔
      ∃ μ ∈ complexifiedSpectrum (fderiv ℝ f xstar).toLinearMap, 1 < ‖μ‖ := by
  refine ⟨fun hnot ↦ ?_,
    not_isDiscreteLyapunovStable_of_exists_one_lt_norm h.isFixedPt h.differentiableAt.hasFDerivAt⟩
  by_contra hno
  push Not at hno
  have hattr : IsDiscreteAttracting (fderiv ℝ f xstar).toLinearMap := fun z hz ↦
    lt_of_le_of_ne (hno z hz) (h.isDiscreteHyperbolic z hz)
  exact hnot (isDiscreteLocallyAsymptoticallyStable_of_isDiscreteAttracting h.isFixedPt
    h.differentiableAt.hasFDerivAt hattr).isDiscreteLyapunovStable

end RealExpansionAndInstability

/-! ### Domain-authentic witness -/

section Witnesses

/-- Hyperbolic saddle instability witness on `Fin 2 → ℝ`: the diagonal saddle matrix
`diag(2, 1/2)` has eigenvalue `2` of modulus `> 1`, so `0` is not discrete-time Lyapunov stable. -/
theorem not_isDiscreteLyapunovStable_saddleDiag_finTwo :
    ¬ IsDiscreteLyapunovStable
      (fun x : Fin 2 → ℝ ↦ Matrix.of ![![(2 : ℝ), 0], ![0, (1 / 2 : ℝ)]] *ᵥ x) 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, (1 / 2 : ℝ)]]
  have hf : HasFDerivAt (fun x : Fin 2 → ℝ ↦ A *ᵥ x)
      (Matrix.mulVecLin A).toContinuousLinearMap 0 :=
    (Matrix.mulVecLin A).toContinuousLinearMap.hasFDerivAt
  have h2_mem :
      (2 : ℂ) ∈ complexifiedSpectrum (Matrix.mulVecLin A).toContinuousLinearMap.toLinearMap := by
    have heig : A *ᵥ (Pi.single 0 (1 : ℝ)) = (2 : ℝ) • (Pi.single 0 (1 : ℝ)) := by
      ext i
      fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (real_mem_complexifiedSpectrum_toLin'_iff_exists_mulVec A 2).mpr
      ⟨Pi.single 0 (1 : ℝ),
        fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congr_fun h0 0), heig⟩
  exact not_isDiscreteLyapunovStable_of_exists_one_lt_norm (by simp) hf
    ⟨2, h2_mem, by norm_num⟩

end Witnesses

end Dynamics
