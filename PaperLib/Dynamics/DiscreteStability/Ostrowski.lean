module

public import PaperLib.Dynamics.DiscreteStability.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Ostrowski Local Linear Convergence and Hurwitz-to-Schur Step-Size Criteria

This module extends `PaperLib.Dynamics.DiscreteStability` with local asymptotic convergence
theory for discrete-time dynamical systems $p_{k+1} = F(p_k)$ near attracting fixed points and
explicit Euler step-size criteria for continuous-time linearizations:

1. **Hurwitz-to-Schur step-size bounds (`Dynamics.norm_one_add_mul_lt_one_iff`,
   `Dynamics.mem_complexifiedSpectrum_id_add_smul_iff`,
   `Dynamics.isDiscreteAttracting_id_add_smul_iff`,
   `Dynamics.isDiscreteAttracting_toLin'_one_add_smul_iff`)**: for $\mu \in \mathbb{C}$ with
   $\mathrm{Re}(\mu) < 0$ and $h > 0$, $\|1 + h\mu\| < 1$ if and only if
   $h < |\mathrm{Re}(\mu)|^{-1} \cdot 2 / (1 + (\mathrm{Im}(\mu)/\mathrm{Re}(\mu))^2)$, lifting
   to the complexified spectrum of $I + h L$ and $I + h A$.
2. **Ostrowski's local linear convergence theorem
   (`Dynamics.exists_isOpen_isBigO_iterate_of_hasFDerivAt`,
   `Dynamics.exists_isOpen_isBigO_iterate_of_isDiscreteAttractingPt`,
   `Dynamics.exists_isOpen_tendsto_iterate_of_isDiscreteAttractingPt`,
   `Dynamics.exists_isOpen_isBigO_iterate_add_smul_of_hasFDerivAt`,
   `Dynamics.exists_isOpen_isBigO_iterate_of_contDiffAt_diagonalizable`)**: if $F : E \to E$ on a
   finite-dimensional real normed space fixes $\bar{p} \in \Omega$ ($\Omega$ open) and has
   Fréchet derivative $L$ at $\bar{p}$ whose complexified eigenvalues satisfy $\|\mu\| < r < 1$,
   then there is an open neighborhood $U \subseteq \Omega$ of $\bar{p}$ mapped into itself by $F$
   on which all iterates $F^{[k]}(x_0)$ remain in $U$, converge to $\bar{p}$, and obey the uniform
   R-linear estimate $\|F^{[k]}(x_0) - \bar{p}\| \le C \|x_0 - \bar{p}\| r^k$ (hence
   $\|F^{[k]}(x_0) - \bar{p}\| = \mathcal{O}(r^k)$); furthermore, when $F$ is $C^2$ at $\bar{p}$
   and the coordinate Jacobian at $\bar{p}$ is diagonalizable over $\mathbb{C}$ with nonzero
   spectral radius $\rho < 1$, the exact rate $\mathcal{O}(\rho^k)$ holds.
3. **Planar defective-Jordan and quadratic sharpness witnesses
   (`Dynamics.jordanHalfMat`, `Dynamics.jordanHalfMap`,
   `Dynamics.isDiscreteAttractingPt_jordanHalfMap`,
   `Dynamics.exists_isOpen_isBigO_iterate_jordanHalfMap`,
   `Dynamics.not_isBigO_half_pow_jordanHalfMap`,
   `Dynamics.quadSqMap`, `Dynamics.isDiscreteAttractingPt_quadSqMap`,
   `Dynamics.not_isBigO_zero_pow_quadSqMap`)**: concrete witnesses showing local R-linear
   convergence for every $r \in (1/2, 1)$ together with failure of the exact spectral-radius rate
   $\mathcal{O}(|\lambda_{\max}|^k)$ both when the Jacobian has a non-diagonalizable Jordan block
   and when $\lambda_{\max} = 0$.

## Main declarations

* `Dynamics.norm_one_add_mul_lt_one_iff`,
  `Dynamics.mem_complexifiedSpectrum_id_add_smul_iff`,
  `Dynamics.isDiscreteAttracting_id_add_smul_iff`,
  `Dynamics.isDiscreteAttracting_toLin'_one_add_smul_iff`.
* `Dynamics.exists_isOpen_isBigO_iterate_of_hasFDerivAt`,
  `Dynamics.exists_isOpen_isBigO_iterate_of_isDiscreteAttractingPt`,
  `Dynamics.exists_isOpen_tendsto_iterate_of_isDiscreteAttractingPt`,
  `Dynamics.exists_isOpen_isBigO_iterate_add_smul_of_hasFDerivAt`,
  `Dynamics.exists_isOpen_isBigO_iterate_of_contDiffAt_diagonalizable`.
* `Dynamics.jordanHalfMat`, `Dynamics.jordanHalfMap`,
  `Dynamics.isDiscreteAttractingPt_jordanHalfMap`,
  `Dynamics.exists_isOpen_isBigO_iterate_jordanHalfMap`,
  `Dynamics.not_isBigO_half_pow_jordanHalfMap`,
  `Dynamics.quadSqMap`, `Dynamics.isDiscreteAttractingPt_quadSqMap`,
  `Dynamics.not_isBigO_zero_pow_quadSqMap`.

## References

* Sachin Kumar Danisetty, Santhosh Reddy Mylaram, Pawan Kumar, *Adaptive Consensus Optimization
  Method for GANs*, arXiv:2304.10317 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Asymptotics
open scoped Topology Matrix

/-! ### Section 1: Hurwitz-to-Schur step-size criteria -/

section HurwitzToSchur

/-- For a complex number `μ` with strictly negative real part `μ.re < 0` and a positive real
step size `h > 0`, `‖1 + (h : ℂ) * μ‖ < 1` if and only if
`h < |μ.re|⁻¹ * (2 / (1 + (μ.im / μ.re) ^ 2))`. -/
theorem norm_one_add_mul_lt_one_iff {μ : ℂ} (hre : μ.re < 0) {h : ℝ} (hh : 0 < h) :
    ‖1 + (h : ℂ) * μ‖ < 1 ↔ h < (|μ.re|)⁻¹ * (2 / (1 + (μ.im / μ.re) ^ 2)) := by
  have hnorm_sq : ‖1 + (h : ℂ) * μ‖ < 1 ↔ Complex.normSq (1 + (h : ℂ) * μ) < 1 := by
    rw [Complex.norm_def, Real.sqrt_lt' zero_lt_one, one_pow]
  have heval : Complex.normSq (1 + (h : ℂ) * μ) =
      1 + h * (2 * μ.re + h * (μ.re ^ 2 + μ.im ^ 2)) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im,
      Complex.mul_im, zero_add]
    ring
  have hne : μ.re ≠ 0 := hre.ne
  have habs : |μ.re| = -μ.re := abs_of_neg hre
  have hden : 0 < μ.re ^ 2 + μ.im ^ 2 := by nlinarith [sq_nonneg μ.im]
  have hrhs : (|μ.re|)⁻¹ * (2 / (1 + (μ.im / μ.re) ^ 2)) =
      (-2 * μ.re) / (μ.re ^ 2 + μ.im ^ 2) := by
    rw [habs]
    field_simp
  rw [hnorm_sq, heval, hrhs, lt_div_iff₀ hden]
  constructor
  · intro hlt
    have hprod : h * (2 * μ.re + h * (μ.re ^ 2 + μ.im ^ 2)) < 0 := by linarith
    have hlin : 2 * μ.re + h * (μ.re ^ 2 + μ.im ^ 2) < 0 :=
      ((mul_neg_iff.mp hprod).resolve_right (fun hc ↦ hh.not_gt hc.1)).2
    linarith
  · intro hlt
    have hlin : 2 * μ.re + h * (μ.re ^ 2 + μ.im ^ 2) < 0 := by linarith
    have hprod : h * (2 * μ.re + h * (μ.re ^ 2 + μ.im ^ 2)) < 0 :=
      mul_neg_of_pos_of_neg hh hlin
    linarith

private lemma isUnit_smul_iff {M : Type*} [Ring M] [Algebra ℂ M] {c : ℂ} (hc : c ≠ 0)
    (x : M) : IsUnit (c • x) ↔ IsUnit x := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨c⁻¹ • (u : M), c • ((u⁻¹ : Mˣ) : M), ?_, ?_⟩, ?_⟩
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, u.mul_inv]
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, u.inv_mul]
    · change c⁻¹ • (u : M) = x
      rw [hu, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨u, hu⟩
    refine ⟨⟨c • (u : M), c⁻¹ • ((u⁻¹ : Mˣ) : M), ?_, ?_⟩, ?_⟩
    · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, u.mul_inv]
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, u.inv_mul]
    · simp [← hu]

/-- For any `h ≠ 0`, the complexified spectrum of `LinearMap.id + h • L` is the image of
`complexifiedSpectrum L` under `μ ↦ 1 + (h : ℂ) * μ`. -/
theorem mem_complexifiedSpectrum_id_add_smul_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] V) {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    z ∈ complexifiedSpectrum (LinearMap.id + h • L) ↔
      ∃ μ ∈ complexifiedSpectrum L, z = 1 + (h : ℂ) * μ := by
  have hbase : LinearMap.baseChange ℂ (LinearMap.id + h • L) =
      LinearMap.id + (h : ℂ) • LinearMap.baseChange ℂ L := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.baseChange_add, LinearMap.baseChange_smul, LinearMap.baseChange_id,
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    rfl
  have hcne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hunit : IsUnit (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) z -
      LinearMap.baseChange ℂ (LinearMap.id + h • L)) ↔
      IsUnit (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) ((z - 1) / (h : ℂ)) -
        LinearMap.baseChange ℂ L) := by
    have hfac : algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) z -
        LinearMap.baseChange ℂ (LinearMap.id + h • L) =
        (h : ℂ) • (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) ((z - 1) / (h : ℂ)) -
          LinearMap.baseChange ℂ L) := by
      apply LinearMap.ext
      intro x
      simp only [hbase, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smul_apply, Module.algebraMap_end_apply]
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ hcne, sub_smul, one_smul]
      abel
    rw [hfac, isUnit_smul_iff hcne]
  simp only [mem_complexifiedSpectrum_iff, spectrum.mem_iff]
  rw [hunit]
  constructor
  · intro hmem
    exact ⟨(z - 1) / (h : ℂ), hmem, by rw [mul_div_cancel₀ _ hcne, add_sub_cancel]⟩
  · rintro ⟨μ, hμ, rfl⟩
    have hdiv : (1 + (h : ℂ) * μ - 1) / (h : ℂ) = μ := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hcne]
    rwa [hdiv]

/-- **Hurwitz-to-Schur step-size characterization (endomorphism form)**: if every complexified
eigenvalue `μ` of `L` has strictly negative real part and `h > 0`, then `LinearMap.id + h • L` is
discrete-time attracting if and only if `h < |μ.re|⁻¹ * (2 / (1 + (μ.im / μ.re) ^ 2))` for
every `μ ∈ complexifiedSpectrum L`. -/
theorem isDiscreteAttracting_id_add_smul_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] V) (hneg : ∀ μ ∈ complexifiedSpectrum L, μ.re < 0) {h : ℝ} (hh : 0 < h) :
    IsDiscreteAttracting (LinearMap.id + h • L) ↔
      ∀ μ ∈ complexifiedSpectrum L, h < (|μ.re|)⁻¹ * (2 / (1 + (μ.im / μ.re) ^ 2)) := by
  rw [isDiscreteAttracting_iff]
  constructor
  · intro hattr μ hμ
    have hz := hattr (1 + (h : ℂ) * μ)
      ((mem_complexifiedSpectrum_id_add_smul_iff L hh.ne' _).mpr ⟨μ, hμ, rfl⟩)
    exact (norm_one_add_mul_lt_one_iff (hneg μ hμ) hh).mp hz
  · intro hbound z hz
    obtain ⟨μ, hμ, rfl⟩ := (mem_complexifiedSpectrum_id_add_smul_iff L hh.ne' z).mp hz
    exact (norm_one_add_mul_lt_one_iff (hneg μ hμ) hh).mpr (hbound μ hμ)

/-- **Hurwitz-to-Schur step-size characterization (matrix form)**: if every complexified
eigenvalue `μ` of a real square matrix `A` has strictly negative real part and `h > 0`, then
`1 + h • A` is discrete-time attracting if and only if
`h < |μ.re|⁻¹ * (2 / (1 + (μ.im / μ.re) ^ 2))` for every `μ ∈ complexifiedSpectrum (toLin' A)`. -/
theorem isDiscreteAttracting_toLin'_one_add_smul_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hneg : ∀ μ ∈ complexifiedSpectrum (Matrix.toLin' A), μ.re < 0) {h : ℝ} (hh : 0 < h) :
    IsDiscreteAttracting (Matrix.toLin' (1 + h • A)) ↔
      ∀ μ ∈ complexifiedSpectrum (Matrix.toLin' A),
        h < (|μ.re|)⁻¹ * (2 / (1 + (μ.im / μ.re) ^ 2)) := by
  have hlin : Matrix.toLin' (1 + h • A) = LinearMap.id + h • Matrix.toLin' A := by
    ext v i
    simp
  rw [hlin]
  exact isDiscreteAttracting_id_add_smul_iff (Matrix.toLin' A) hneg hh

end HurwitzToSchur

/-! ### Section 2: Ostrowski's local linear convergence theorem -/

section OstrowskiTheorem

open scoped Matrix.Norms.L2Operator

private lemma mem_spectrum_map_ofReal_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (M.map Complex.ofReal) ↔ μ ∈ complexifiedSpectrum (Matrix.toLin' M) := by
  rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.IsRoot.def]
  have hmap : M.map Complex.ofReal = M.map Complex.ofRealHom := rfl
  have hchar : (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom := by
    rw [hmap, ← Matrix.charpoly_map]
  rw [hchar, Polynomial.eval_map]
  rfl

private lemma l2_opNorm_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (A *ᵥ x)‖ ≤
      ‖A‖ * ‖(EuclideanSpace.equiv (Fin n) ℂ).symm x‖ := by
  rw [Matrix.l2_opNorm_def]
  simpa using (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm
    ((EuclideanSpace.equiv (Fin n) ℂ).symm x)

private lemma equivFun_apply_of_basis {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ E) (L : E →ₗ[ℝ] E) (x : E) :
    b.equivFun (L x) = LinearMap.toMatrix b b L *ᵥ b.equivFun x := by
  ext i
  exact (congrArg (fun f : Fin m → ℝ ↦ f i) (LinearMap.toMatrix_mulVec_repr b b L x)).symm

private lemma complexifiedSpectrum_toLin_toMatrix {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] E) :
    complexifiedSpectrum (Matrix.toLin' (LinearMap.toMatrix
      (Module.finBasis ℝ E) (Module.finBasis ℝ E) L)) = complexifiedSpectrum L := by
  let b := Module.finBasis ℝ E
  let M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b b L
  have hconj : b.equivFun.conj L = M.mulVecLin := by
    apply LinearMap.ext
    intro v
    ext i
    change b.equivFun (L (b.equivFun.symm v)) i = (M.mulVecLin v) i
    rw [equivFun_apply_of_basis b L (b.equivFun.symm v), b.equivFun.apply_symm_apply,
      Matrix.mulVecLin_apply]
  ext z
  rw [mem_complexifiedSpectrum_iff_aeval_charpoly, mem_complexifiedSpectrum_iff_aeval_charpoly]
  change Polynomial.aeval z M.mulVecLin.charpoly = 0 ↔ Polynomial.aeval z L.charpoly = 0
  rw [← hconj, LinearEquiv.charpoly_conj]

private lemma map_ofReal_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (fun i ↦ ((A *ᵥ x) i : ℂ)) = (A.map Complex.ofReal) *ᵥ (fun i ↦ (x i : ℂ)) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma exists_adapted_norm_from_matrix {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : E →L[ℝ] E) {m : ℕ}
    (b : Module.Basis (Fin m) ℝ E) (S : Matrix (Fin m) (Fin m) ℂ) (hS : IsUnit S) {q : ℝ}
    (hq_bound : ‖S * (LinearMap.toMatrix b b L.toLinearMap).map Complex.ofReal * S⁻¹‖ ≤ q) :
    ∃ (Ψ : E →L[ℝ] EuclideanSpace ℂ (Fin m)) (K : ℝ),
      0 < K ∧ (∀ v : E, ‖v‖ ≤ K * ‖Ψ v‖) ∧ (∀ v : E, ‖Ψ (L v)‖ ≤ q * ‖Ψ v‖) := by
  let A : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix b b L.toLinearMap
  let Ψlin : E →ₗ[ℝ] EuclideanSpace ℂ (Fin m) :=
    { toFun := fun v ↦ (EuclideanSpace.equiv (Fin m) ℂ).symm (S *ᵥ (fun i ↦ (b.equivFun v i : ℂ)))
      map_add' := fun u v ↦ by
        ext i
        have hadd : (fun i ↦ (b.equivFun (u + v) i : ℂ)) =
            (fun i ↦ (b.equivFun u i : ℂ)) + (fun i ↦ (b.equivFun v i : ℂ)) := by
          ext j
          simp
        change (S *ᵥ (fun i ↦ (b.equivFun (u + v) i : ℂ))) i =
          (S *ᵥ (fun i ↦ (b.equivFun u i : ℂ))) i + (S *ᵥ (fun i ↦ (b.equivFun v i : ℂ))) i
        rw [hadd, Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c v ↦ by
        ext i
        have hsmul : (fun i ↦ (b.equivFun (c • v) i : ℂ)) =
            (c : ℂ) • (fun i ↦ (b.equivFun v i : ℂ)) := by
          ext j
          simp
        change (S *ᵥ (fun i ↦ (b.equivFun (c • v) i : ℂ))) i =
          c • (S *ᵥ (fun i ↦ (b.equivFun v i : ℂ))) i
        rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, Complex.coe_smul] }
  let Ψ : E →L[ℝ] EuclideanSpace ℂ (Fin m) := Ψlin.toContinuousLinearMap
  have hΨ_inj : Function.Injective Ψlin := by
    intro u v huv
    have h1 : S *ᵥ (fun i ↦ (b.equivFun u i : ℂ)) =
        S *ᵥ (fun i ↦ (b.equivFun v i : ℂ)) := by
      simpa [Ψlin] using congrArg (fun z ↦ (EuclideanSpace.equiv (Fin m) ℂ) z) huv
    have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
    have h2 : (fun i ↦ (b.equivFun u i : ℂ)) = (fun i ↦ (b.equivFun v i : ℂ)) := by
      have hmul := congrArg (S⁻¹ *ᵥ ·) h1
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hdet] using hmul
    apply b.equivFun.injective
    ext i
    exact Complex.ofReal_injective (congrFun h2 i)
  obtain ⟨K, hKpos, hK⟩ := LinearMap.exists_antilipschitzWith Ψlin (LinearMap.ker_eq_bot.2 hΨ_inj)
  have hKR : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.2 hKpos
  refine ⟨Ψ, (K : ℝ), hKR, fun v ↦ ?_, fun v ↦ ?_⟩
  · have hd := hK.le_mul_dist v 0
    simpa [Ψ, dist_zero_right] using hd
  · let x : Fin m → ℂ := fun i ↦ (b.equivFun v i : ℂ)
    have hLx : (fun i ↦ (b.equivFun (L v) i : ℂ)) = (A.map Complex.ofReal) *ᵥ x := by
      have hbv : b.equivFun (L v) = A *ᵥ (b.equivFun v) :=
        equivFun_apply_of_basis b L.toLinearMap v
      rw [hbv, map_ofReal_mulVec]
    have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
    have hconj_vec : S *ᵥ ((A.map Complex.ofReal) *ᵥ x) =
        (S * A.map Complex.ofReal * S⁻¹) *ᵥ (S *ᵥ x) := by
      calc S *ᵥ ((A.map Complex.ofReal) *ᵥ x)
          = (S * A.map Complex.ofReal) *ᵥ x := by rw [Matrix.mulVec_mulVec]
        _ = (S * A.map Complex.ofReal) *ᵥ ((S⁻¹ * S) *ᵥ x) := by
            rw [Matrix.nonsing_inv_mul S hdet, Matrix.one_mulVec]
        _ = (S * A.map Complex.ofReal * S⁻¹) *ᵥ (S *ᵥ x) := by
            rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hΨLv : Ψ (L v) = (EuclideanSpace.equiv (Fin m) ℂ).symm
        ((S * A.map Complex.ofReal * S⁻¹) *ᵥ (S *ᵥ x)) := by
      change (EuclideanSpace.equiv (Fin m) ℂ).symm
        (S *ᵥ (fun i ↦ (b.equivFun (L v) i : ℂ))) = _
      rw [hLx, hconj_vec]
    have hΨv : Ψ v = (EuclideanSpace.equiv (Fin m) ℂ).symm (S *ᵥ x) := rfl
    rw [hΨLv, hΨv]
    exact (l2_opNorm_mulVec_le (S * A.map Complex.ofReal * S⁻¹) (S *ᵥ x)).trans
      (mul_le_mul_of_nonneg_right hq_bound (norm_nonneg _))

private lemma exists_adapted_norm_contraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (L : E →L[ℝ] E) {r : ℝ}
    (hspec : ∀ μ ∈ complexifiedSpectrum L.toLinearMap, ‖μ‖ < r) :
    ∃ (m : ℕ) (Ψ : E →L[ℝ] EuclideanSpace ℂ (Fin m)) (K q : ℝ),
      0 < K ∧ 0 < q ∧ q < r ∧
      (∀ v : E, ‖v‖ ≤ K * ‖Ψ v‖) ∧ (∀ v : E, ‖Ψ (L v)‖ ≤ q * ‖Ψ v‖) := by
  let m := Module.finrank ℝ E
  have hm : 0 < m := Module.finrank_pos
  let b := Module.finBasis ℝ E
  let A : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix b b L.toLinearMap
  let AC : Matrix (Fin m) (Fin m) ℂ := A.map Complex.ofReal
  have hroots_card : AC.charpoly.roots.card = m := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits AC.charpoly),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hroots_ne : AC.charpoly.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hroots_card]
    exact hm
  let ρ : ℝ := AC.charpoly.roots.toFinset.sup' hroots_ne norm
  obtain ⟨μ₀, hμ₀_mem, hρ_eq⟩ := Finset.exists_mem_eq_sup' hroots_ne norm
  have hμ₀_root : Polynomial.IsRoot AC.charpoly μ₀ :=
    (Polynomial.mem_roots (Matrix.charpoly_monic AC).ne_zero).mp
      (Multiset.mem_toFinset.mp hμ₀_mem)
  have hμ₀_spec : μ₀ ∈ complexifiedSpectrum L.toLinearMap := by
    rw [← complexifiedSpectrum_toLin_toMatrix L.toLinearMap, ← mem_spectrum_map_ofReal_iff,
      Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact hμ₀_root
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; rw [hρ_eq]; exact norm_nonneg μ₀
  have hρ_lt : ρ < r := by dsimp only [ρ]; rw [hρ_eq]; exact hspec μ₀ hμ₀_spec
  have hspec_le : ∀ μ ∈ spectrum ℂ AC, ‖μ‖ ≤ ρ := by
    intro μ hμ
    have hroot : μ ∈ AC.charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic AC).ne_zero).mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ)
    exact Finset.le_sup' norm (Multiset.mem_toFinset.mpr hroot)
  have hε : 0 < (r - ρ) / 2 := div_pos (sub_pos.mpr hρ_lt) zero_lt_two
  obtain ⟨S, hS_unit, hS_norm⟩ :=
    Matrix.exists_isUnit_l2_opNorm_conj_le_of_forall_mem_spectrum AC hρ_nn hspec_le hε
  let q : ℝ := ρ + (r - ρ) / 2
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hq_lt : q < r := by dsimp only [q]; linarith
  obtain ⟨Ψ, K, hK, hΨ_low, hΨ_contr⟩ := exists_adapted_norm_from_matrix L b S hS_unit hS_norm
  exact ⟨m, Ψ, K, q, hK, hq_pos, hq_lt, hΨ_low, hΨ_contr⟩

private lemma norm_sub_hasFDerivAt_le_sq_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E}
    (hf : ContDiffAt ℝ 2 f p) :
    ∃ C ≥ 0, ∀ᶠ y in 𝓝 p, ‖f y - f p - fderiv ℝ f p (y - p)‖ ≤ C * ‖y - p‖ ^ 2 := by
  have hf_cd : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ 2 f z := hf.eventually (by simp)
  have hf_diff : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ f z :=
    hf_cd.mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hf_diff
  obtain ⟨C, hC_nn, hb₂⟩ := hf'_diff.isBigO_sub.exists_nonneg
  obtain ⟨r₂, hr₂, hb₂'⟩ := Metric.eventually_nhds_iff.1 hb₂.bound
  refine ⟨C, hC_nn, Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩⟩
  rw [dist_eq_norm] at hy
  let s := Metric.closedBall p ‖y - p‖
  have hs_sub₁ : ∀ z ∈ s, z ∈ Metric.ball p r₁ := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    exact hz.trans_lt (hy.trans_le (min_le_left _ _))
  have hs_sub₂ : ∀ z ∈ s, z ∈ Metric.ball p r₂ := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    exact hz.trans_lt (hy.trans_le (min_le_right _ _))
  let L := fderiv ℝ f p
  have hg_deriv : ∀ z ∈ s, HasFDerivWithinAt (fun w ↦ f w - L w) (fderiv ℝ f z - L) s z :=
    fun z hz ↦ ((hb₁ (hs_sub₁ z hz)).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
  have hg_bound : ∀ z ∈ s, ‖fderiv ℝ f z - L‖ ≤ C * ‖y - p‖ := fun z hz ↦ by
    have h1 : ‖fderiv ℝ f z - L‖ ≤ C * ‖z - p‖ := hb₂' (hs_sub₂ z hz)
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact h1.trans (mul_le_mul_of_nonneg_left hz hC_nn)
  have hmvt := (convex_closedBall p ‖y - p‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg_deriv hg_bound (Metric.mem_closedBall_self (norm_nonneg (y - p)))
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
  have heq : (f y - L y) - (f p - L p) = f y - f p - L (y - p) := by
    rw [map_sub]
    abel
  rw [heq] at hmvt
  exact hmvt.trans_eq (by ring)

/-- **Ostrowski's Local R-Linear Convergence Theorem (`HasFDerivAt` form)**:
Let `F : E → E` on a finite-dimensional real normed space `E` fix `p ∈ Ω` with `Ω` open, and
suppose `F` has Fréchet derivative `L` at `p` whose complexified eigenvalues all have modulus
strictly less than `r < 1`. Then there exists an `F`-invariant open neighborhood `U ⊆ Ω` of `p`
on which all iterates `F^[k] x₀` converge to `p` with uniform R-linear bound
`‖F^[k] x₀ - p‖ ≤ C * ‖x₀ - p‖ * r ^ k` (in particular, `‖F^[k] x₀ - p‖ = O(r ^ k)`). -/
theorem exists_isOpen_isBigO_iterate_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → E} {Ω : Set E} (hΩ : IsOpen Ω)
    {p : E} (hp : p ∈ Ω) (hfix : Function.IsFixedPt F p) {L : E →L[ℝ] E}
    (hF : HasFDerivAt F L p) {r : ℝ}
    (hspec : ∀ μ ∈ complexifiedSpectrum L.toLinearMap, ‖μ‖ < r) (hr : r < 1) :
    ∃ U ⊆ Ω, IsOpen U ∧ p ∈ U ∧ Set.MapsTo F U U ∧
      (∃ C ≥ 0, ∀ x₀ ∈ U, ∀ k : ℕ, ‖F^[k] x₀ - p‖ ≤ C * ‖x₀ - p‖ * r ^ k) ∧
      (∀ x₀ ∈ U, (fun k : ℕ ↦ F^[k] x₀ - p) =O[atTop] fun k : ℕ ↦ r ^ k) ∧
      (∀ x₀ ∈ U, Tendsto (fun k : ℕ ↦ F^[k] x₀) atTop (𝓝 p)) := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · refine ⟨Ω, Set.Subset.rfl, hΩ, hp, fun x hx ↦ by rwa [Subsingleton.elim x p, hfix],
      ⟨0, le_rfl, fun x₀ _ k ↦ ?_⟩, fun x₀ hx₀ ↦ ?_, fun x₀ _ ↦ ?_⟩
    · rw [Subsingleton.elim x₀ p, hfix.iterate k, sub_self, norm_zero, zero_mul, zero_mul]
    · rw [isBigO_iff]
      exact ⟨0, Eventually.of_forall fun k ↦ by
        rw [Subsingleton.elim x₀ p, hfix.iterate k, sub_self, norm_zero, zero_mul]⟩
    · have hconst : (fun k : ℕ ↦ F^[k] x₀) = fun _ ↦ p := funext fun k ↦ by
        rw [Subsingleton.elim x₀ p, hfix.iterate k]
      rw [hconst]
      exact tendsto_const_nhds
  · obtain ⟨m, Ψ, K, q, hK, hq_pos, hq_lt, hΨ_low, hΨ_contr⟩ :=
      exists_adapted_norm_contraction L hspec
    let C₂ : ℝ := max ‖Ψ‖ 1
    have hC₂ : 0 < C₂ := zero_lt_one.trans_le (le_max_right _ _)
    have hΨ_up : ∀ v : E, ‖Ψ v‖ ≤ C₂ * ‖v‖ := fun v ↦
      (Ψ.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
    let θ : ℝ := (q + r) / 2
    have hqθ : q < θ := by dsimp only [θ]; linarith
    have hθr : θ < r := by dsimp only [θ]; linarith
    have hθ_pos : 0 < θ := hq_pos.trans hqθ
    have hθ_lt_one : θ < 1 := hθr.trans hr
    let δ : ℝ := (θ - q) / (C₂ * K)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hqθ) (mul_pos hC₂ hK)
    obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.eventually_nhds_iff.1
      (Asymptotics.isLittleO_iff.1 hF.isLittleO hδ)
    obtain ⟨ρ₂, hρ₂, hb₂⟩ := Metric.isOpen_iff.1 hΩ p hp
    let ρ : ℝ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    let U : Set E := {y : E | ‖Ψ (y - p)‖ < ρ / K}
    have hU_open : IsOpen U :=
      isOpen_lt (Ψ.continuous.comp (continuous_sub_right p)).norm continuous_const
    have hpU : p ∈ U := by
      simp only [U, Set.mem_ofPred_eq, sub_self, map_zero, norm_zero]
      exact div_pos hρ hK
    have hU_ball : ∀ y ∈ U, ‖y - p‖ < ρ := fun y hy ↦
      (hΨ_low (y - p)).trans_lt ((mul_lt_mul_iff_of_pos_left hK).mpr hy |>.trans_eq
        (mul_div_cancel₀ ρ hK.ne'))
    have hU_sub : U ⊆ Ω := fun y hy ↦ hb₂ (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (hU_ball y hy).trans_le (min_le_right _ _))
    have hstep : ∀ y ∈ U, ‖Ψ (F y - p)‖ ≤ θ * ‖Ψ (y - p)‖ := fun y hy ↦ by
      have hy_ρ₁ : dist y p < ρ₁ := by
        rw [dist_eq_norm]
        exact (hU_ball y hy).trans_le (min_le_left _ _)
      have hrem : ‖F y - p - L (y - p)‖ ≤ δ * ‖y - p‖ := by
        simpa [hfix.eq] using hb₁ hy_ρ₁
      have hsplit : Ψ (F y - p) = Ψ (L (y - p)) + Ψ (F y - p - L (y - p)) := by
        rw [← map_add, add_sub_cancel]
      have hterm2 : ‖Ψ (F y - p - L (y - p))‖ ≤ C₂ * δ * K * ‖Ψ (y - p)‖ := by
        calc ‖Ψ (F y - p - L (y - p))‖
            ≤ C₂ * (δ * ‖y - p‖) :=
              (hΨ_up _).trans (mul_le_mul_of_nonneg_left hrem hC₂.le)
          _ ≤ C₂ * (δ * (K * ‖Ψ (y - p)‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hΨ_low (y - p)) hδ.le) hC₂.le
          _ = C₂ * δ * K * ‖Ψ (y - p)‖ := by ring
      calc ‖Ψ (F y - p)‖
          ≤ ‖Ψ (L (y - p))‖ + ‖Ψ (F y - p - L (y - p))‖ := hsplit ▸ norm_add_le _ _
        _ ≤ q * ‖Ψ (y - p)‖ + C₂ * δ * K * ‖Ψ (y - p)‖ :=
            add_le_add (hΨ_contr (y - p)) hterm2
        _ = θ * ‖Ψ (y - p)‖ := by
            have hCK : C₂ * K ≠ 0 := mul_ne_zero hC₂.ne' hK.ne'
            dsimp only [δ]
            field_simp [hCK]
            ring
    have hmaps : Set.MapsTo F U U := fun y hy ↦ by
      change ‖Ψ (F y - p)‖ < ρ / K
      exact (hstep y hy).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hθ_lt_one.le).trans_lt hy)
    have hiter_Ψ : ∀ x₀ ∈ U, ∀ k : ℕ, ‖Ψ (F^[k] x₀ - p)‖ ≤ θ ^ k * ‖Ψ (x₀ - p)‖ := by
      intro x₀ hx₀ k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        have hfk : F^[k] x₀ ∈ U := hmaps.iterate k hx₀
        exact (hstep (F^[k] x₀) hfk).trans
          ((mul_le_mul_of_nonneg_left ih hθ_pos.le).trans_eq (mul_assoc _ _ _).symm)
    have hbound : ∀ x₀ ∈ U, ∀ k : ℕ, ‖F^[k] x₀ - p‖ ≤ (K * C₂) * ‖x₀ - p‖ * r ^ k := by
      intro x₀ hx₀ k
      calc ‖F^[k] x₀ - p‖
          ≤ K * ‖Ψ (F^[k] x₀ - p)‖ := hΨ_low _
        _ ≤ K * (θ ^ k * ‖Ψ (x₀ - p)‖) := mul_le_mul_of_nonneg_left (hiter_Ψ x₀ hx₀ k) hK.le
        _ ≤ K * (r ^ k * (C₂ * ‖x₀ - p‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ hθ_pos.le hθr.le k) (hΨ_up (x₀ - p))
                (norm_nonneg _) (pow_nonneg (hθ_pos.trans hθr).le k)) hK.le
        _ = (K * C₂) * ‖x₀ - p‖ * r ^ k := by ring
    refine ⟨U, hU_sub, hU_open, hpU, hmaps, ⟨K * C₂, mul_nonneg hK.le hC₂.le, hbound⟩,
      fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
    · rw [isBigO_iff]
      refine ⟨(K * C₂) * ‖x₀ - p‖, Eventually.of_forall fun k ↦ ?_⟩
      rw [Real.norm_of_nonneg (pow_nonneg (hθ_pos.trans hθr).le k)]
      exact hbound x₀ hx₀ k
    · have hnorm_tend : Tendsto (fun k : ℕ ↦ ‖F^[k] x₀ - p‖) atTop (𝓝 0) := by
        have hlim : Tendsto (fun k : ℕ ↦ K * ‖Ψ (x₀ - p)‖ * θ ^ k) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt_one).const_mul
              (K * ‖Ψ (x₀ - p)‖)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
        calc ‖F^[k] x₀ - p‖
            ≤ K * ‖Ψ (F^[k] x₀ - p)‖ := hΨ_low _
          _ ≤ K * (θ ^ k * ‖Ψ (x₀ - p)‖) := mul_le_mul_of_nonneg_left (hiter_Ψ x₀ hx₀ k) hK.le
          _ = K * ‖Ψ (x₀ - p)‖ * θ ^ k := by ring
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend

/-- **Ostrowski's Local R-Linear Convergence Theorem (`IsDiscreteAttractingPt` R-linear rate)**:
If `p ∈ Ω` (`Ω` open) is a discrete-time attracting fixed point of `F : E → E` on a
finite-dimensional real normed space `E` and `r ∈ (0, 1)` strictly exceeds the modulus of every
complexified eigenvalue of `fderiv ℝ F p`, then there is an `F`-invariant open neighborhood
`U ⊆ Ω` of `p` on which `‖F^[k] x₀ - p‖ = O(r ^ k)` and `F^[k] x₀ → p`. -/
theorem exists_isOpen_isBigO_iterate_of_isDiscreteAttractingPt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → E} {Ω : Set E} (hΩ : IsOpen Ω)
    {p : E} (hp : p ∈ Ω) (hattr : IsDiscreteAttractingPt F p) {r : ℝ}
    (hspec : ∀ μ ∈ complexifiedSpectrum (fderiv ℝ F p).toLinearMap, ‖μ‖ < r) (hr : r < 1) :
    ∃ U ⊆ Ω, IsOpen U ∧ p ∈ U ∧ Set.MapsTo F U U ∧
      (∃ C ≥ 0, ∀ x₀ ∈ U, ∀ k : ℕ, ‖F^[k] x₀ - p‖ ≤ C * ‖x₀ - p‖ * r ^ k) ∧
      (∀ x₀ ∈ U, (fun k : ℕ ↦ F^[k] x₀ - p) =O[atTop] fun k : ℕ ↦ r ^ k) ∧
      (∀ x₀ ∈ U, Tendsto (fun k : ℕ ↦ F^[k] x₀) atTop (𝓝 p)) :=
  exists_isOpen_isBigO_iterate_of_hasFDerivAt hΩ hp hattr.isFixedPt
    hattr.differentiableAt.hasFDerivAt hspec hr

/-- **Ostrowski's Local Asymptotic Convergence Theorem (`IsDiscreteAttractingPt` form)**:
If `p ∈ Ω` (`Ω` open) is a discrete-time attracting fixed point of `F : E → E` on a
finite-dimensional real normed space `E`, then there exists an `F`-invariant open neighborhood
`U ⊆ Ω` of `p` together with `r ∈ (0, 1)` such that for every `x₀ ∈ U`, `F^[k] x₀ → p` and
`‖F^[k] x₀ - p‖ = O(r ^ k)` as `k → ∞`. -/
theorem exists_isOpen_tendsto_iterate_of_isDiscreteAttractingPt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → E} {Ω : Set E} (hΩ : IsOpen Ω)
    {p : E} (hp : p ∈ Ω) (hattr : IsDiscreteAttractingPt F p) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ U ⊆ Ω, IsOpen U ∧ p ∈ U ∧ Set.MapsTo F U U ∧
      (∃ C ≥ 0, ∀ x₀ ∈ U, ∀ k : ℕ, ‖F^[k] x₀ - p‖ ≤ C * ‖x₀ - p‖ * r ^ k) ∧
      (∀ x₀ ∈ U, (fun k : ℕ ↦ F^[k] x₀ - p) =O[atTop] fun k : ℕ ↦ r ^ k) ∧
      (∀ x₀ ∈ U, Tendsto (fun k : ℕ ↦ F^[k] x₀) atTop (𝓝 p)) := by
  let m := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let A : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix b b (fderiv ℝ F p).toLinearMap
  let AC : Matrix (Fin m) (Fin m) ℂ := A.map Complex.ofReal
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hSub : Subsingleton E := Module.finrank_zero_iff.mp hm0
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      exists_isOpen_isBigO_iterate_of_hasFDerivAt hΩ hp hattr.isFixedPt
        hattr.differentiableAt.hasFDerivAt (fun μ hμ ↦ ?_) (by norm_num)⟩
    rw [(complexifiedSpectrum_eq_empty_iff (fderiv ℝ F p).toLinearMap).mpr hSub] at hμ
    exact False.elim hμ
  · have hroots_card : AC.charpoly.roots.card = m := by
      rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits AC.charpoly),
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hroots_ne : AC.charpoly.roots.toFinset.Nonempty := by
      rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hroots_card]
      exact hm_pos
    let ρ : ℝ := AC.charpoly.roots.toFinset.sup' hroots_ne norm
    obtain ⟨μ₀, hμ₀_mem, hρ_eq⟩ := Finset.exists_mem_eq_sup' hroots_ne norm
    have hμ₀_root : Polynomial.IsRoot AC.charpoly μ₀ :=
      (Polynomial.mem_roots (Matrix.charpoly_monic AC).ne_zero).mp
        (Multiset.mem_toFinset.mp hμ₀_mem)
    have hμ₀_spec : μ₀ ∈ complexifiedSpectrum (fderiv ℝ F p).toLinearMap := by
      rw [← complexifiedSpectrum_toLin_toMatrix, ← mem_spectrum_map_ofReal_iff,
        Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact hμ₀_root
    have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; rw [hρ_eq]; exact norm_nonneg μ₀
    have hρ_lt : ρ < 1 := by
      dsimp only [ρ]
      rw [hρ_eq]
      exact hattr.isDiscreteAttracting μ₀ hμ₀_spec
    let r : ℝ := (ρ + 1) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hr_lt : r < 1 := by dsimp only [r]; linarith
    refine ⟨r, ⟨hr_pos, hr_lt⟩,
      exists_isOpen_isBigO_iterate_of_hasFDerivAt hΩ hp hattr.isFixedPt
        hattr.differentiableAt.hasFDerivAt (fun μ hμ ↦ ?_) hr_lt⟩
    have hμ' : μ ∈ spectrum ℂ AC :=
      (mem_spectrum_map_ofReal_iff A μ).mpr
        ((complexifiedSpectrum_toLin_toMatrix (fderiv ℝ F p).toLinearMap).symm ▸ hμ)
    have hroot : μ ∈ AC.charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic AC).ne_zero).mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ')
    have hle : ‖μ‖ ≤ ρ := Finset.le_sup' norm (Multiset.mem_toFinset.mpr hroot)
    dsimp only [r]
    linarith

/-- **Explicit Euler Fixed-Point Convergence Theorem**:
Let `G : E → E` on a finite-dimensional real normed space `E` vanish at `p ∈ Ω` (`Ω` open) and
have Fréchet derivative `DG` at `p` whose complexified spectrum lies in the open left half-plane
`{μ : ℂ | μ.re < 0}`. For any step size `h > 0` satisfying the Hurwitz-to-Schur bound
`h < |μ.re|⁻¹ * (2 / (1 + (μ.im / μ.re) ^ 2))` for all `μ ∈ complexifiedSpectrum DG.toLinearMap`,
`p` is a discrete-time attracting fixed point of `F(x) := x + h • G(x)`, and there exist
`r ∈ (0, 1)` and an `F`-invariant open neighborhood `U ⊆ Ω` of `p` on which `F^[k] x₀ → p` with
`‖F^[k] x₀ - p‖ = O(r ^ k)`. -/
theorem exists_isOpen_isBigO_iterate_add_smul_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : E → E} {Ω : Set E} (hΩ : IsOpen Ω)
    {p : E} (hp : p ∈ Ω) (hG0 : G p = 0) {DG : E →L[ℝ] E} (hG : HasFDerivAt G DG p)
    (hneg : ∀ μ ∈ complexifiedSpectrum DG.toLinearMap, μ.re < 0) {h : ℝ} (hh : 0 < h)
    (hh_bound : ∀ μ ∈ complexifiedSpectrum DG.toLinearMap,
      h < (|μ.re|)⁻¹ * (2 / (1 + (μ.im / μ.re) ^ 2))) :
    IsDiscreteAttractingPt (fun x : E ↦ x + h • G x) p ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ U ⊆ Ω, IsOpen U ∧ p ∈ U ∧
        Set.MapsTo (fun x : E ↦ x + h • G x) U U ∧
        (∃ C ≥ 0, ∀ x₀ ∈ U, ∀ k : ℕ, ‖(fun x : E ↦ x + h • G x)^[k] x₀ - p‖ ≤
          C * ‖x₀ - p‖ * r ^ k) ∧
        (∀ x₀ ∈ U, (fun k : ℕ ↦ (fun x : E ↦ x + h • G x)^[k] x₀ - p) =O[atTop]
          fun k : ℕ ↦ r ^ k) ∧
        (∀ x₀ ∈ U, Tendsto (fun k : ℕ ↦ (fun x : E ↦ x + h • G x)^[k] x₀) atTop (𝓝 p)) := by
  let F : E → E := fun x ↦ x + h • G x
  have hfix : Function.IsFixedPt F p := by
    change p + h • G p = p
    rw [hG0, smul_zero, add_zero]
  have hF : HasFDerivAt F (ContinuousLinearMap.id ℝ E + h • DG) p :=
    (hasFDerivAt_id p).add (hG.const_smul h)
  have hattr_lin : IsDiscreteAttracting (ContinuousLinearMap.id ℝ E + h • DG).toLinearMap :=
    (isDiscreteAttracting_id_add_smul_iff DG.toLinearMap hneg hh).mpr hh_bound
  have hattr_pt : IsDiscreteAttractingPt F p :=
    ⟨hfix, hF.differentiableAt, by rwa [hF.fderiv]⟩
  exact ⟨hattr_pt, exists_isOpen_tendsto_iterate_of_isDiscreteAttractingPt hΩ hp hattr_pt⟩

/-- **Exact Spectral-Radius Rate for $C^2$ Maps with Diagonalizable Jacobian**:
If `F : (Fin n → ℝ) → (Fin n → ℝ)` is $C^2$ at a fixed point `p ∈ Ω` (`Ω` open) and its coordinate
Jacobian `J := jacobianMatrix F p` is diagonalizable over `ℂ` with eigenvalues `d : Fin n → ℂ`
satisfying `0 < ρ` and `‖d i‖ ≤ ρ < 1` for all `i`, then there exists an `F`-invariant open
neighborhood `U ⊆ Ω` of `p` on which `‖F^[k] x₀ - p‖ = O(ρ ^ k)`. -/
theorem exists_isOpen_isBigO_iterate_of_contDiffAt_diagonalizable {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    {p : Fin n → ℝ} (hp : p ∈ Ω) (hfix : Function.IsFixedPt F p) (hC2 : ContDiffAt ℝ 2 F p)
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S) (d : Fin n → ℂ)
    (hdiag : S * (jacobianMatrix F p).map Complex.ofReal * S⁻¹ = Matrix.diagonal d)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (hd_bound : ∀ i : Fin n, ‖d i‖ ≤ ρ) :
    ∃ U ⊆ Ω, IsOpen U ∧ p ∈ U ∧ Set.MapsTo F U U ∧
      (∃ C ≥ 0, ∀ x₀ ∈ U, ∀ k : ℕ, ‖F^[k] x₀ - p‖ ≤ C * ρ ^ k) ∧
      (∀ x₀ ∈ U, (fun k : ℕ ↦ F^[k] x₀ - p) =O[atTop] fun k : ℕ ↦ ρ ^ k) := by
  let L := fderiv ℝ F p
  let b := Pi.basisFun ℝ (Fin n)
  have hL_mat : LinearMap.toMatrix b b L.toLinearMap = jacobianMatrix F p := by
    rw [jacobianMatrix_def]
  have hconj_norm :
      ‖S * (LinearMap.toMatrix b b L.toLinearMap).map Complex.ofReal * S⁻¹‖ ≤ ρ := by
    rw [hL_mat, hdiag, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hρ_pos.le).mpr hd_bound
  obtain ⟨Ψ, K, hK, hΨ_low, hΨ_contr⟩ :=
    exists_adapted_norm_from_matrix L b S hS hconj_norm
  let C₂ : ℝ := max ‖Ψ‖ 1
  have hC₂ : 0 < C₂ := zero_lt_one.trans_le (le_max_right _ _)
  have hΨ_up : ∀ v : Fin n → ℝ, ‖Ψ v‖ ≤ C₂ * ‖v‖ := fun v ↦
    (Ψ.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  obtain ⟨M, hM, hquad_ev⟩ := norm_sub_hasFDerivAt_le_sq_of_contDiffAt hC2
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hquad_ev
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.1 hΩ p hp
  let CQ : ℝ := max (C₂ * M * K ^ 2) 1
  have hCQ : 0 < CQ := zero_lt_one.trans_le (le_max_right _ _)
  let θ : ℝ := (ρ + 1) / 2
  have hρθ : ρ < θ := by dsimp only [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp only [θ]; linarith
  let rad : ℝ := min r₁ r₂
  have hrad : 0 < rad := lt_min hr₁ hr₂
  let δ_u : ℝ := min (rad / K) (min ((θ - ρ) / CQ) 1)
  have hδ_u : 0 < δ_u := lt_min (div_pos hrad hK) (lt_min (div_pos (sub_pos.mpr hρθ) hCQ) one_pos)
  let U : Set (Fin n → ℝ) := {y | ‖Ψ (y - p)‖ < δ_u}
  have hU_open : IsOpen U :=
    isOpen_lt (Ψ.continuous.comp (continuous_sub_right p)).norm continuous_const
  have hpU : p ∈ U := by
    simp only [U, Set.mem_ofPred_eq, sub_self, map_zero, norm_zero]
    exact hδ_u
  have hU_ball : ∀ y ∈ U, ‖y - p‖ < rad := fun y hy ↦
    (hΨ_low (y - p)).trans_lt ((mul_lt_mul_iff_of_pos_left hK).mpr
      (hy.trans_le (min_le_left _ _)) |>.trans_eq (mul_div_cancel₀ rad hK.ne'))
  have hU_sub : U ⊆ Ω := fun y hy ↦ hb₂ (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hU_ball y hy).trans_le (min_le_right _ _))
  have hquad_Ψ : ∀ y ∈ U, ‖Ψ (F y - p)‖ ≤ ρ * ‖Ψ (y - p)‖ + CQ * ‖Ψ (y - p)‖ ^ 2 := by
    intro y hy
    have hy_r₁ : dist y p < r₁ := by
      rw [dist_eq_norm]
      exact (hU_ball y hy).trans_le (min_le_left _ _)
    have hrem : ‖F y - p - L (y - p)‖ ≤ M * ‖y - p‖ ^ 2 := by
      simpa [L, hfix.eq] using hb₁ hy_r₁
    have hsplit : Ψ (F y - p) = Ψ (L (y - p)) + Ψ (F y - p - L (y - p)) := by
      rw [← map_add, add_sub_cancel]
    have hrem_Ψ : ‖Ψ (F y - p - L (y - p))‖ ≤ CQ * ‖Ψ (y - p)‖ ^ 2 := by
      calc ‖Ψ (F y - p - L (y - p))‖
          ≤ C₂ * (M * ‖y - p‖ ^ 2) :=
            (hΨ_up _).trans (mul_le_mul_of_nonneg_left hrem hC₂.le)
        _ ≤ C₂ * (M * (K * ‖Ψ (y - p)‖) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (hΨ_low (y - p)) 2) hM) hC₂.le
        _ = (C₂ * M * K ^ 2) * ‖Ψ (y - p)‖ ^ 2 := by ring
        _ ≤ CQ * ‖Ψ (y - p)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    exact (hsplit ▸ norm_add_le _ _).trans (add_le_add (hΨ_contr (y - p)) hrem_Ψ)
  have hstep_θ : ∀ y ∈ U, ‖Ψ (F y - p)‖ ≤ θ * ‖Ψ (y - p)‖ := fun y hy ↦ by
    have hu_le : CQ * ‖Ψ (y - p)‖ ≤ θ - ρ := by
      have hy_ub : ‖Ψ (y - p)‖ ≤ (θ - ρ) / CQ :=
        hy.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (mul_le_mul_of_nonneg_left hy_ub hCQ.le).trans_eq (mul_div_cancel₀ _ hCQ.ne')
    calc ‖Ψ (F y - p)‖
        ≤ ρ * ‖Ψ (y - p)‖ + CQ * ‖Ψ (y - p)‖ ^ 2 := hquad_Ψ y hy
      _ = (ρ + CQ * ‖Ψ (y - p)‖) * ‖Ψ (y - p)‖ := by ring
      _ ≤ θ * ‖Ψ (y - p)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hmaps : Set.MapsTo F U U := fun y hy ↦ by
    change ‖Ψ (F y - p)‖ < δ_u
    exact (hstep_θ y hy).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hθ_lt.le).trans_lt hy)
  let c : ℝ := CQ / ρ
  have hc_pos : 0 < c := div_pos hCQ hρ_pos
  have hiter_exp : ∀ x₀ ∈ U, ∀ k : ℕ,
      ‖Ψ (F^[k] x₀ - p)‖ ≤
        ρ ^ k * ‖Ψ (x₀ - p)‖ * Real.exp (c * ∑ j ∈ Finset.range k, ‖Ψ (F^[j] x₀ - p)‖) := by
    intro x₀ hx₀ k
    induction k with
    | zero => simp
    | succ k ih =>
      set u : ℕ → ℝ := fun j ↦ ‖Ψ (F^[j] x₀ - p)‖
      have hfk : F^[k] x₀ ∈ U := hmaps.iterate k hx₀
      have hquad_k : u (k + 1) ≤ ρ * u k * (1 + c * u k) := by
        have h1 : u (k + 1) ≤ ρ * u k + CQ * u k ^ 2 := by
          dsimp only [u]
          rw [Function.iterate_succ_apply']
          exact hquad_Ψ (F^[k] x₀) hfk
        have h2 : ρ * u k + CQ * u k ^ 2 = ρ * u k * (1 + c * u k) := by
          dsimp only [c]
          field_simp [hρ_pos.ne']
        linarith
      have hexp_k : 1 + c * u k ≤ Real.exp (c * u k) := by linarith [Real.add_one_le_exp (c * u k)]
      have hmul_pos : 0 ≤ ρ * u k := mul_nonneg hρ_pos.le (norm_nonneg _)
      calc u (k + 1)
          ≤ ρ * u k * (1 + c * u k) := hquad_k
        _ ≤ ρ * u k * Real.exp (c * u k) := mul_le_mul_of_nonneg_left hexp_k hmul_pos
        _ ≤ ρ * (ρ ^ k * u 0 * Real.exp (c * ∑ j ∈ Finset.range k, u j)) * Real.exp (c * u k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih hρ_pos.le)
              (Real.exp_pos _).le
        _ = (ρ ^ (k + 1) * u 0) *
            (Real.exp (c * ∑ j ∈ Finset.range k, u j) * Real.exp (c * u k)) := by
            rw [pow_succ']
            ring
        _ = ρ ^ (k + 1) * u 0 * Real.exp (c * ∑ j ∈ Finset.range (k + 1), u j) := by
            rw [← Real.exp_add, Finset.sum_range_succ, mul_add]
  have hiter_θ : ∀ x₀ ∈ U, ∀ k : ℕ, ‖Ψ (F^[k] x₀ - p)‖ ≤ θ ^ k * ‖Ψ (x₀ - p)‖ := by
    intro x₀ hx₀ k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (hstep_θ (F^[k] x₀) (hmaps.iterate k hx₀)).trans
        ((mul_le_mul_of_nonneg_left ih (hρ_pos.trans hρθ).le).trans_eq (mul_assoc _ _ _).symm)
  let C : ℝ := K * Real.exp (c / (1 - θ))
  have hC : 0 ≤ C := mul_nonneg hK.le (Real.exp_pos _).le
  have hbound : ∀ x₀ ∈ U, ∀ k : ℕ, ‖F^[k] x₀ - p‖ ≤ C * ρ ^ k := by
    intro x₀ hx₀ k
    have hsum_le : ∑ j ∈ Finset.range k, ‖Ψ (F^[j] x₀ - p)‖ ≤ 1 / (1 - θ) := by
      have hgeom : (∑ j ∈ Finset.range k, θ ^ j) * (1 - θ) = 1 - θ ^ k := by
        linarith [geom_sum_mul θ k]
      have hgeom_le : ∑ j ∈ Finset.range k, θ ^ j ≤ 1 / (1 - θ) := by
        rw [le_div_iff₀ (sub_pos.mpr hθ_lt), hgeom]
        linarith [pow_nonneg (hρ_pos.trans hρθ).le k]
      have hu0_le : ‖Ψ (x₀ - p)‖ ≤ 1 := hx₀.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc ∑ j ∈ Finset.range k, ‖Ψ (F^[j] x₀ - p)‖
          ≤ ∑ j ∈ Finset.range k, θ ^ j * ‖Ψ (x₀ - p)‖ :=
            Finset.sum_le_sum fun j _ ↦ hiter_θ x₀ hx₀ j
        _ = (∑ j ∈ Finset.range k, θ ^ j) * ‖Ψ (x₀ - p)‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ j ∈ Finset.range k, θ ^ j) * 1 :=
            mul_le_mul_of_nonneg_left hu0_le
              (Finset.sum_nonneg fun j _ ↦ pow_nonneg (hρ_pos.trans hρθ).le j)
        _ ≤ 1 / (1 - θ) := by simpa using hgeom_le
    have hexp_le : Real.exp (c * ∑ j ∈ Finset.range k, ‖Ψ (F^[j] x₀ - p)‖) ≤
        Real.exp (c / (1 - θ)) := by
      rw [Real.exp_le_exp]
      exact (mul_le_mul_of_nonneg_left hsum_le hc_pos.le).trans_eq (mul_one_div c (1 - θ))
    have hu0_le : ‖Ψ (x₀ - p)‖ ≤ 1 := hx₀.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc ‖F^[k] x₀ - p‖
        ≤ K * ‖Ψ (F^[k] x₀ - p)‖ := hΨ_low _
      _ ≤ K * (ρ ^ k * ‖Ψ (x₀ - p)‖ *
          Real.exp (c * ∑ j ∈ Finset.range k, ‖Ψ (F^[j] x₀ - p)‖)) :=
          mul_le_mul_of_nonneg_left (hiter_exp x₀ hx₀ k) hK.le
      _ ≤ K * (ρ ^ k * 1 * Real.exp (c / (1 - θ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left hu0_le (pow_nonneg hρ_pos.le k)) hexp_le
            (Real.exp_pos _).le (mul_nonneg (pow_nonneg hρ_pos.le k) zero_le_one)) hK.le
      _ = C * ρ ^ k := by dsimp only [C]; ring
  refine ⟨U, hU_sub, hU_open, hpU, hmaps, ⟨C, hC, hbound⟩, fun x₀ hx₀ ↦ ?_⟩
  rw [isBigO_iff]
  refine ⟨C, Eventually.of_forall fun k ↦ ?_⟩
  rw [Real.norm_of_nonneg (pow_nonneg hρ_pos.le k)]
  exact hbound x₀ hx₀ k

end OstrowskiTheorem

/-! ### Section 3: Planar defective-Jordan and quadratic sharpness witnesses -/

section OstrowskiWitnesses

/-- Upper-triangular planar Jordan block `[[1/2, 1], [0, 1/2]]` with repeated eigenvalue `1/2`. -/
noncomputable def jordanHalfMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else if i = 0 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `jordanHalfMat`. -/
theorem jordanHalfMat_def :
    jordanHalfMat =
      Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else if i = 0 ∧ j = 1 then 1 else 0 :=
  rfl

/-- Linear discrete-time system `x ↦ jordanHalfMat *ᵥ x` on `Fin 2 → ℝ`. -/
noncomputable def jordanHalfMap (x : Fin 2 → ℝ) : Fin 2 → ℝ := jordanHalfMat *ᵥ x

/-- Definitional unfolding of `jordanHalfMap`. -/
theorem jordanHalfMap_def (x : Fin 2 → ℝ) : jordanHalfMap x = jordanHalfMat *ᵥ x := rfl

@[simp, grind =] theorem jordanHalfMap_apply_zero (x : Fin 2 → ℝ) :
    jordanHalfMap x 0 = (1 / 2 : ℝ) * x 0 + x 1 := by
  simp [jordanHalfMap_def, jordanHalfMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem jordanHalfMap_apply_one (x : Fin 2 → ℝ) :
    jordanHalfMap x 1 = (1 / 2 : ℝ) * x 1 := by
  simp [jordanHalfMap_def, jordanHalfMat_def, Matrix.mulVec, dotProduct]

private lemma jordanHalfMap_iterate_apply_one (x : Fin 2 → ℝ) (k : ℕ) :
    (jordanHalfMap^[k] x) 1 = (1 / 2 : ℝ) ^ k * x 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', jordanHalfMap_apply_one, ih, pow_succ']
    ring

private lemma jordanHalfMap_iterate_succ_apply_zero (x : Fin 2 → ℝ) (k : ℕ) :
    (jordanHalfMap^[k + 1] x) 0 =
      (1 / 2 : ℝ) ^ (k + 1) * x 0 + (k + 1 : ℝ) * (1 / 2 : ℝ) ^ k * x 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', jordanHalfMap_apply_zero, ih,
      jordanHalfMap_iterate_apply_one, pow_succ' (1 / 2 : ℝ) (k + 1)]
    push_cast
    ring

/-- The complexified spectrum of `jordanHalfMat` is the singleton `{(1 / 2 : ℂ)}`. -/
theorem complexifiedSpectrum_jordanHalfMat :
    complexifiedSpectrum (Matrix.toLin' jordanHalfMat) = {(1 / 2 : ℂ)} := by
  ext z
  rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, Matrix.charpoly_fin_two,
    Set.mem_singleton_iff]
  have htr : jordanHalfMat.trace = 1 := by
    simp only [jordanHalfMat_def, Matrix.trace_fin_two, Matrix.of_apply]
    norm_num
  have hdet : jordanHalfMat.det = (1 / 4 : ℝ) := by
    simp only [jordanHalfMat_def, Matrix.det_fin_two, Matrix.of_apply]
    norm_num
  rw [htr, hdet]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, Complex.coe_algebraMap]
  have hfac : z ^ 2 - ((1 : ℝ) : ℂ) * z + ((1 / 4 : ℝ) : ℂ) = (z - (1 / 2 : ℂ)) ^ 2 := by
    push_cast
    ring
  rw [hfac, sq_eq_zero_iff, sub_eq_zero]

/-- The origin `0 : Fin 2 → ℝ` is a discrete-time attracting fixed point of `jordanHalfMap`. -/
theorem isDiscreteAttractingPt_jordanHalfMap : IsDiscreteAttractingPt jordanHalfMap 0 := by
  have hfix : Function.IsFixedPt jordanHalfMap 0 := by
    ext i
    fin_cases i <;> simp
  have hlin : jordanHalfMap = (Matrix.toLin' jordanHalfMat).toContinuousLinearMap := by
    ext x i
    simp [jordanHalfMap_def]
  have hF : HasFDerivAt jordanHalfMap (Matrix.toLin' jordanHalfMat).toContinuousLinearMap 0 := by
    rw [hlin]
    exact (Matrix.toLin' jordanHalfMat).toContinuousLinearMap.hasFDerivAt
  refine ⟨hfix, hF.differentiableAt, fun z hz ↦ ?_⟩
  rw [hF.fderiv] at hz
  change z ∈ complexifiedSpectrum (Matrix.toLin' jordanHalfMat) at hz
  rw [complexifiedSpectrum_jordanHalfMat, Set.mem_singleton_iff] at hz
  rw [hz]
  norm_num

/-- For every `r ∈ (1 / 2, 1)`, iterates of `jordanHalfMap` converge to `0` at rate `O(r ^ k)`. -/
theorem exists_isOpen_isBigO_iterate_jordanHalfMap {r : ℝ} (hr₀ : 1 / 2 < r) (hr₁ : r < 1) :
    ∃ U : Set (Fin 2 → ℝ), IsOpen U ∧ (0 : Fin 2 → ℝ) ∈ U ∧ Set.MapsTo jordanHalfMap U U ∧
      (∀ x₀ ∈ U, (fun k : ℕ ↦ jordanHalfMap^[k] x₀ - 0) =O[atTop] fun k : ℕ ↦ r ^ k) ∧
      (∀ x₀ ∈ U, Tendsto (fun k : ℕ ↦ jordanHalfMap^[k] x₀) atTop (𝓝 0)) := by
  have hF : HasFDerivAt jordanHalfMap (Matrix.toLin' jordanHalfMat).toContinuousLinearMap 0 := by
    have hlin : jordanHalfMap = (Matrix.toLin' jordanHalfMat).toContinuousLinearMap := by
      ext x i
      simp [jordanHalfMap_def]
    rw [hlin]
    exact (Matrix.toLin' jordanHalfMat).toContinuousLinearMap.hasFDerivAt
  obtain ⟨U, _, hU_open, h0U, hmaps, _, hO, htend⟩ :=
    exists_isOpen_isBigO_iterate_of_hasFDerivAt isOpen_univ (Set.mem_univ (0 : Fin 2 → ℝ))
      isDiscreteAttractingPt_jordanHalfMap.isFixedPt hF (fun μ hμ ↦ by
        change μ ∈ complexifiedSpectrum (Matrix.toLin' jordanHalfMat) at hμ
        rw [complexifiedSpectrum_jordanHalfMat, Set.mem_singleton_iff] at hμ
        rw [hμ]
        norm_num
        exact hr₀) hr₁
  exact ⟨U, hU_open, h0U, hmaps, hO, htend⟩

/-- **Non-diagonalizable Jordan obstruction to `O(|λ_max| ^ k)`**:
For every neighborhood `U` of `0` in `Fin 2 → ℝ`, there exists `x₀ ∈ U` whose `jordanHalfMap`
iterates are NOT `O((1 / 2) ^ k)` as `k → ∞`. -/
theorem not_isBigO_half_pow_jordanHalfMap {U : Set (Fin 2 → ℝ)} (hU : U ∈ 𝓝 (0 : Fin 2 → ℝ)) :
    ∃ x₀ ∈ U, ¬ ((fun k : ℕ ↦ jordanHalfMap^[k] x₀ - 0) =O[atTop]
      fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  let x₀ : Fin 2 → ℝ := ![0, ε / 2]
  have hx₀U : x₀ ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖x₀‖ ≤ ε / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      fin_cases i
      · simp [x₀]; linarith
      · simp [x₀, abs_of_pos hε]
    linarith)
  refine ⟨x₀, hx₀U, fun hO ↦ ?_⟩
  obtain ⟨C, hC_ev⟩ := isBigO_iff.1 hO
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC_ev
  obtain ⟨k, hk⟩ := exists_nat_gt (C / ε)
  let m : ℕ := max k N
  have hmN : N ≤ m := le_max_right k N
  have hmk : k ≤ m := le_max_left k N
  have hcoord : (m + 1 : ℝ) * ε * (1 / 2 : ℝ) ^ (m + 1) ≤ ‖jordanHalfMap^[m + 1] x₀‖ := by
    have hval : (jordanHalfMap^[m + 1] x₀) 0 = (m + 1 : ℝ) * ε * (1 / 2 : ℝ) ^ (m + 1) := by
      rw [jordanHalfMap_iterate_succ_apply_zero]
      simp [x₀, pow_succ']
      ring
    have habs : |(jordanHalfMap^[m + 1] x₀) 0| ≤ ‖jordanHalfMap^[m + 1] x₀‖ :=
      norm_le_pi_norm (jordanHalfMap^[m + 1] x₀) 0
    rw [hval, abs_of_pos (by positivity)] at habs
    exact habs
  have hhm := hN (m + 1) (by omega)
  rw [sub_zero, Real.norm_of_nonneg (by positivity)] at hhm
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  have hlin : (m + 1 : ℝ) * ε ≤ C := by
    have hmul := hcoord.trans hhm
    exact (mul_le_mul_iff_of_pos_right hpow_pos).mp hmul
  have hk_lt : C / ε < (m + 1 : ℝ) := by
    have hk' : C / ε < (k : ℝ) := hk
    have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmk
    linarith
  have hlt_C : C < (m + 1 : ℝ) * ε := (div_lt_iff₀ hε).mp hk_lt
  exact hlt_C.not_ge hlin

/-- One-dimensional superlinear map `x ↦ x ^ 2` with zero Jacobian at `0`. -/
def quadSqMap (x : ℝ) : ℝ := x ^ 2

/-- Definitional unfolding of `quadSqMap`. -/
theorem quadSqMap_def (x : ℝ) : quadSqMap x = x ^ 2 := rfl

private lemma quadSqMap_iterate (x : ℝ) (k : ℕ) : quadSqMap^[k] x = x ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, quadSqMap_def, ← pow_mul, pow_succ]

/-- The origin `0 : ℝ` is a discrete-time attracting fixed point of `quadSqMap` with `λ_max = 0`. -/
theorem isDiscreteAttractingPt_quadSqMap : IsDiscreteAttractingPt quadSqMap 0 := by
  have hfix : Function.IsFixedPt quadSqMap 0 := by simp [Function.IsFixedPt, quadSqMap_def]
  have hderiv : HasDerivAt quadSqMap 0 0 := by
    change HasDerivAt (fun x : ℝ ↦ x ^ 2) 0 0
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hF : HasFDerivAt quadSqMap (0 : ℝ →L[ℝ] ℝ) 0 := by
    convert hderiv.hasFDerivAt using 1
    ext
    simp
  refine ⟨hfix, hF.differentiableAt, fun z hz ↦ ?_⟩
  rw [hF.fderiv] at hz
  change z ∈ complexifiedSpectrum (0 : ℝ →ₗ[ℝ] ℝ) at hz
  rw [mem_complexifiedSpectrum_iff] at hz
  have hz0 : z = 0 := by
    by_contra hzne
    have hu : IsUnit (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ ℝ)) z -
        LinearMap.baseChange ℂ (0 : ℝ →ₗ[ℝ] ℝ)) := by
      rw [LinearMap.baseChange_zero, sub_zero]
      exact ⟨⟨algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ ℝ)) z,
        algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ ℝ)) z⁻¹,
        by rw [← map_mul, mul_inv_cancel₀ hzne, map_one],
        by rw [← map_mul, inv_mul_cancel₀ hzne, map_one]⟩, rfl⟩
    exact hz hu
  rw [hz0, norm_zero]
  exact zero_lt_one

/-- **Vanishing-eigenvalue obstruction to `O(|λ_max| ^ k)`**:
For `quadSqMap x = x ^ 2` at `0` (where `λ_max = 0`), every neighborhood `U` of `0` contains
points `x₀` whose iterates are strictly positive and hence NOT `O((0 : ℝ) ^ k)`. -/
theorem not_isBigO_zero_pow_quadSqMap {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ)) :
    ∃ x₀ ∈ U, ¬ ((fun k : ℕ ↦ quadSqMap^[k] x₀ - 0) =O[atTop]
      fun k : ℕ ↦ (0 : ℝ) ^ k) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  let x₀ : ℝ := min (ε / 2) (1 / 2)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hε) one_half_pos
  have hx₀U : x₀ ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hx₀_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε))
  refine ⟨x₀, hx₀U, fun hO ↦ ?_⟩
  obtain ⟨C, hC_ev⟩ := isBigO_iff.1 hO
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC_ev
  have h1 := hN (N + 1) (Nat.le_succ N)
  rw [quadSqMap_iterate, sub_zero, zero_pow (Nat.succ_ne_zero N), norm_zero, mul_zero,
    Real.norm_of_nonneg (pow_nonneg hx₀_pos.le _)] at h1
  exact (pow_pos hx₀_pos (2 ^ (N + 1))).not_ge h1

end OstrowskiWitnesses

end Dynamics
