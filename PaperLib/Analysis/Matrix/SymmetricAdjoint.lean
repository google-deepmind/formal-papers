module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.ContinuumStrain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Polar
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Symmetric Adjoint Functional Calculus, Lax Isospectrality, and Gram Logarithmic Spectra

Analytic and spectral theory of the adjoint commutator `ad_L(X) = L X - X L` on real matrices:
Frobenius self-adjointness, Lax-equation conservation and isospectrality, unbundled
basis-independent spectral functional calculus `f(ad_L)`, exponential conjugation and Duhamel
bridge to `TauCeti.expFDeriv`, rank-one eigenprojectors and commutant kernel dimensions,
polar-similarity invariance of logarithmic Gram spectra, and row-major matrix vectorization.

## Main declarations

- `Matrix.adCommutator`, `Matrix.trace_adCommutator`,
  `Matrix.isSymm_adCommutator_of_isSymm_of_skew`,
  `Matrix.frobenius_inner_adCommutator_left_of_isSymm`,
  `Matrix.frobenius_inner_adCommutator_self_eq_zero_of_skew`
- `Matrix.hasDerivAt_frobenius_norm_sq_of_lax`, `Matrix.frobenius_norm_eq_of_lax`,
  `Matrix.exists_mem_unitaryGroup_eq_conj_of_lax`, `Matrix.isSymm_of_lax`,
  `Matrix.eigenvalues₀_eq_of_lax`
- `Matrix.adSpectralMap`, `Matrix.adSpectralLinearMap`, `Matrix.adSpectralMap_eq_orthogonal_conj`,
  `Matrix.adSpectralMap_diagonal`, `Matrix.adSpectralMap_one`, `Matrix.adSpectralMap_id`,
  `Matrix.adSpectralMap_comp`, `Matrix.adSpectralMap_add`, `Matrix.adSpectralMap_smul`,
  `Matrix.adSpectralMap_zero_right`, `Matrix.trace_adSpectralMap`,
  `Matrix.isSymm_adSpectralMap_of_even`, `Matrix.isSymm_adSpectralMap_of_odd_skew`,
  `Matrix.adSpectralMap_conj_orthogonal`
- `Matrix.exp_neg_smul_mul_mul_exp_smul_eq_adSpectralMap`,
  `Matrix.exp_neg_mul_expFDeriv_eq_adSpectralMap`
- `Matrix.eigenProjector`, `Matrix.isSymm_eigenProjector`,
  `Matrix.eigenProjector_mem_ker_adCommutator`, `Matrix.linearIndependent_eigenProjector`,
  `Matrix.card_le_finrank_ker_adCommutator`, `Matrix.finrank_ker_adCommutator_eq_card_of_injective`
- `Matrix.posDef_mul_transpose_of_isUnit_det`, `Matrix.posDef_transpose_mul_of_isUnit_det`,
  `Matrix.mul_transpose_eq_conj_transpose_mul`,
  `Matrix.eigenvalues₀_cfc_log_mul_transpose_eq`, `Matrix.eigenvalues₀_smul_of_nonneg`,
  `Matrix.sum_eigenvalues₀_eq_trace`
- `Matrix.rowVecEquiv`, `Matrix.rowVecFinTwoEquiv`,
  `Matrix.rowVecFinTwoEquiv_conj_adCommutator_diagonal`,
  `Matrix.rowVecFinTwoEquiv_conj_adSpectralLinearMap_diagonal`,
  `Matrix.exists_adCommutator_ne_zero_fin_two`, `Matrix.adSpectralMap_diagonal_fin_two`
-/

public section

namespace Matrix

open scoped Matrix

/-! ### Adjoint Commutator and Frobenius Inner-Product Identities -/

section AdCommutator

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The adjoint commutator linear endomorphism `X ↦ L * X - X * L` on square matrices. -/
def adCommutator (L : Matrix ι ι R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun X := L * X - X * L
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

theorem adCommutator_def (L : Matrix ι ι R) :
    (adCommutator L : Matrix ι ι R → Matrix ι ι R) = fun X ↦ L * X - X * L := by rfl

@[simp, grind =]
theorem adCommutator_apply (L X : Matrix ι ι R) : adCommutator L X = L * X - X * L := by rfl

@[grind =]
theorem adCommutator_zero_left (X : Matrix ι ι R) : adCommutator (0 : Matrix ι ι R) X = 0 := by
  simp [adCommutator_apply]

@[grind =]
theorem adCommutator_self (L : Matrix ι ι R) : adCommutator L L = 0 := by simp [adCommutator_apply]

@[grind =]
theorem adCommutator_one_left [DecidableEq ι] (X : Matrix ι ι R) :
    adCommutator (1 : Matrix ι ι R) X = 0 := by simp [adCommutator_apply]

theorem adCommutator_transpose (L X : Matrix ι ι R) :
    (adCommutator L X)ᵀ = -adCommutator Lᵀ Xᵀ := by simp [adCommutator_apply, transpose_mul]

/-- Every adjoint commutator `[L, X] = L * X - X * L` has zero trace. -/
@[grind =]
theorem trace_adCommutator (L X : Matrix ι ι R) : (adCommutator L X).trace = 0 := by
  rw [adCommutator_apply, trace_sub, trace_mul_comm, sub_self]

/-- The commutator of a symmetric matrix `L` and a skew-symmetric matrix `ω` is symmetric. -/
theorem isSymm_adCommutator_of_isSymm_of_skew {L ω : Matrix ι ι R}
    (hL : L.IsSymm) (hω : ωᵀ = -ω) : (adCommutator L ω).IsSymm := by
  rw [IsSymm, adCommutator_transpose, hL.eq, hω, map_neg, neg_neg]

end AdCommutator

section AdCommutatorFrobenius

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- In the real Frobenius inner product, `adCommutator L` is self-adjoint whenever `L` is
symmetric: `⟪adCommutator L X, Y⟫_ℝ = ⟪X, adCommutator L Y⟫_ℝ`. -/
theorem frobenius_inner_adCommutator_left_of_isSymm {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (X Y : Matrix ι ι ℝ) : ⟪adCommutator L X, Y⟫_ℝ = ⟪X, adCommutator L Y⟫_ℝ := by
  simp only [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    adCommutator_apply, transpose_sub, transpose_mul, hL.eq, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, Matrix.mul_assoc]
  congr 1; rw [trace_mul_comm L, Matrix.mul_assoc]

/-- For skew-symmetric `ω` (`ωᵀ = -ω`) and any square real `L`, `⟪adCommutator ω L, L⟫_ℝ = 0`. -/
theorem frobenius_inner_adCommutator_self_eq_zero_of_skew {ω : Matrix ι ι ℝ}
    (hω : ωᵀ = -ω) (L : Matrix ι ι ℝ) : ⟪adCommutator ω L, L⟫_ℝ = 0 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    adCommutator_apply, transpose_sub, transpose_mul, transpose_mul, hω, Matrix.mul_neg,
    Matrix.neg_mul, sub_neg_eq_add, Matrix.add_mul, Matrix.neg_mul, trace_add, trace_neg]
  have h1 : (Lᵀ * ω * L).trace = -(Lᵀ * ω * L).trace := by
    calc (Lᵀ * ω * L).trace = (Lᵀ * ω * L)ᵀ.trace := (trace_transpose _).symm
      _ = (Lᵀ * (-ω) * L).trace := by
          simp only [transpose_mul, transpose_transpose, hω, Matrix.mul_assoc]
      _ = -(Lᵀ * ω * L).trace := by rw [Matrix.mul_neg, Matrix.neg_mul, trace_neg]
  have h2 : (ω * Lᵀ * L).trace = -(ω * Lᵀ * L).trace := by
    calc (ω * Lᵀ * L).trace = (ω * Lᵀ * L)ᵀ.trace := (trace_transpose _).symm
      _ = (Lᵀ * L * (-ω)).trace := by
          simp only [transpose_mul, transpose_transpose, hω, Matrix.mul_assoc]
      _ = -((Lᵀ * L) * ω).trace := by rw [Matrix.mul_neg, trace_neg]
      _ = -(ω * Lᵀ * L).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
  linarith

end AdCommutatorFrobenius

/-! ### Orthogonal Conjugation Helpers and Lax-Equation Conservation -/

section LaxConservation

private lemma unitary_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hQ

private lemma unitary_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) : Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff'.mp hQ

private lemma conj_transpose_mul_self_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    Qᵀ * (Q * M * Qᵀ) * Q = M := by
  calc Qᵀ * (Q * M * Qᵀ) * Q = (Qᵀ * Q) * M * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [unitary_transpose_mul_self hQ, Matrix.one_mul, Matrix.mul_one]

private lemma conj_self_mul_transpose_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    Q * (Qᵀ * M * Q) * Qᵀ = M := by
  calc Q * (Qᵀ * M * Q) * Qᵀ = (Q * Qᵀ) * M * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [unitary_mul_transpose_self hQ, Matrix.one_mul, Matrix.mul_one]

private lemma spectral_eq_orthogonal_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    L = ((isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (isHermitian_iff_isSymm.mpr hL).eigenvalues *
      ((isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
    (isHermitian_iff_isSymm.mpr hL).spectral_theorem

section LaxFrobenius

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- Along `L' t = ω t * L t - L t * ω t` with skew-symmetric `ω t`, `s ↦ ‖L s‖ ^ 2` has
derivative `0` at `t`. -/
theorem hasDerivAt_frobenius_norm_sq_of_lax {L ω : ℝ → Matrix ι ι ℝ} {t : ℝ}
    (hL : HasDerivAt L (ω t * L t - L t * ω t) t) (hω : (ω t)ᵀ = -(ω t)) :
    HasDerivAt (fun s ↦ ‖L s‖ ^ 2) 0 t := by
  have h0 : ⟪ω t * L t - L t * ω t, L t⟫_ℝ = 0 :=
    frobenius_inner_adCommutator_self_eq_zero_of_skew hω (L t)
  have hd : HasDerivAt (fun s ↦ ⟪L s, L s⟫_ℝ) 0 t :=
    (hL.inner ℝ hL).congr_deriv (by rw [h0, real_inner_comm, h0, add_zero])
  simpa only [real_inner_self_eq_norm_sq] using hd

/-- Along a Lax flow `L' = [ω, L]` with skew-symmetric `ω`, `‖L t‖ = ‖L 0‖` in Frobenius norm. -/
theorem frobenius_norm_eq_of_lax {L ω : ℝ → Matrix ι ι ℝ}
    (hL : ∀ t, HasDerivAt L (ω t * L t - L t * ω t) t) (hω : ∀ t, (ω t)ᵀ = -(ω t)) (t : ℝ) :
    ‖L t‖ = ‖L 0‖ := by
  have hd := fun s ↦ hasDerivAt_frobenius_norm_sq_of_lax (hL s) (hω s)
  have hsq : ‖L t‖ ^ 2 = ‖L 0‖ ^ 2 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  nlinarith [norm_nonneg (L t), norm_nonneg (L 0)]

end LaxFrobenius

section LaxPropagator

/-- Orthogonal conjugation along a Lax flow: for continuous skew-symmetric `ω` and
`L' = ω * L - L * ω`, `L t = Q * L 0 * Qᵀ` for an orthogonal `Q ∈ unitaryGroup ι ℝ` built from
`TauCeti.dysonSeries (-ω)`. -/
theorem exists_mem_unitaryGroup_eq_conj_of_lax {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L ω : ℝ → Matrix ι ι ℝ}
    (hL : ∀ t, HasDerivAt L (ω t * L t - L t * ω t) t)
    (hω : ∀ t, (ω t)ᵀ = -(ω t)) (hω_cont : Continuous ω) (t : ℝ) :
    ∃ Q ∈ unitaryGroup ι ℝ, L t = Q * L 0 * Qᵀ := by
  open scoped Matrix.Norms.L2Operator in
  let V : ℝ → Matrix ι ι ℝ := TauCeti.dysonSeries (-ω)
  have hskew : ∀ s, star ((-ω) s) = -((-ω) s) := fun s ↦ by
    simp only [Pi.neg_apply, star_neg, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      hω s]
  have hV_unit : ∀ s, V s ∈ unitaryGroup ι ℝ := fun s ↦
    TauCeti.dysonSeries_mem_unitary hω_cont.neg hskew s
  have hV_deriv : ∀ s, HasDerivAt V (-(V s * ω s)) s := fun s ↦ by
    simpa only [Pi.neg_apply, Matrix.mul_neg] using TauCeti.hasDerivAt_dysonSeries hω_cont.neg s
  have hVT_deriv : ∀ s, HasDerivAt (fun r ↦ (V r)ᵀ) (ω s * (V s)ᵀ) s := fun s ↦
    (hV_deriv s).star.congr_deriv (by
      simp only [star_neg, star_mul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        hω s, Matrix.neg_mul, neg_neg])
  have hconj_deriv : ∀ s, HasDerivAt (fun r ↦ V r * L r * (V r)ᵀ) 0 s := fun s ↦
    (((hV_deriv s).mul (hL s)).mul (hVT_deriv s)).congr_deriv (by
      simp only [Pi.mul_apply, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul,
        Matrix.mul_assoc]; abel)
  have hconst : V t * L t * (V t)ᵀ = V 0 * L 0 * (V 0)ᵀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hconj_deriv s).differentiableAt)
      (fun s ↦ (hconj_deriv s).deriv) t 0
  have hV0 : V 0 = 1 := TauCeti.dysonSeries_zero (-ω)
  rw [hV0, transpose_one, Matrix.one_mul, Matrix.mul_one] at hconst
  have hVt_star : (V t)ᵀ ∈ unitaryGroup ι ℝ := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mem (hV_unit t)
  refine ⟨(V t)ᵀ, hVt_star, ?_⟩
  rw [← hconst, transpose_transpose, conj_transpose_mul_self_cancel (hV_unit t)]

/-- Symmetry preservation along a Lax flow `L' = [ω, L]` with continuous skew-symmetric `ω`. -/
theorem isSymm_of_lax {ι : Type*} [Fintype ι] {L ω : ℝ → Matrix ι ι ℝ}
    (hL : ∀ t, HasDerivAt L (ω t * L t - L t * ω t) t)
    (hω : ∀ t, (ω t)ᵀ = -(ω t)) (hω_cont : Continuous ω)
    (hL0 : (L 0).IsSymm) (t : ℝ) : (L t).IsSymm := by
  classical
  obtain ⟨Q, _, hconj⟩ := exists_mem_unitaryGroup_eq_conj_of_lax hL hω hω_cont t
  rw [IsSymm, hconj, transpose_mul, transpose_mul, transpose_transpose, hL0.eq, Matrix.mul_assoc]

/-- Isospectrality along a Lax flow: `L t` and `L 0` have identical `eigenvalues₀`. -/
theorem eigenvalues₀_eq_of_lax {ι : Type*} [Fintype ι] [DecidableEq ι] {L ω : ℝ → Matrix ι ι ℝ}
    (hL : ∀ t, HasDerivAt L (ω t * L t - L t * ω t) t)
    (hω : ∀ t, (ω t)ᵀ = -(ω t)) (hω_cont : Continuous ω)
    (hL0 : (L 0).IsSymm) (t : ℝ) :
    (isHermitian_iff_isSymm.mpr (isSymm_of_lax hL hω hω_cont hL0 t)).eigenvalues₀ =
      (isHermitian_iff_isSymm.mpr hL0).eigenvalues₀ := by
  obtain ⟨Q, hQ, hconj⟩ := exists_mem_unitaryGroup_eq_conj_of_lax hL hω hω_cont t
  have hstar : L t = Q * L 0 * star Q := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hconj
  have hLt := isHermitian_iff_isSymm.mpr (isSymm_of_lax hL hω hω_cont hL0 t)
  have hQ0 : (Q * L 0 * star Q).IsHermitian := hstar ▸ hLt
  exact (hLt.eigenvalues₀_congr hstar hQ0).trans
    ((isHermitian_iff_isSymm.mpr hL0).eigenvalues₀_mul_mul_star hQ hQ0)

end LaxPropagator

end LaxConservation

/-! ### Basis-Independent Adjoint Spectral Functional Calculus -/

section AdSpectralMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma adCommutator_pow_eq_orthogonal_conj {L Q : Matrix ι ι ℝ} {d : ι → ℝ}
    (hQ : Q ∈ unitaryGroup ι ℝ) (hL : L = Q * diagonal d * Qᵀ) (n : ℕ) (X : Matrix ι ι ℝ) :
    ((adCommutator L) ^ n) X =
      Q * Matrix.of (fun i j ↦ (d i - d j) ^ n * (Qᵀ * X * Q) i j) * Qᵀ := by
  have hQTQ : Qᵀ * Q = 1 := unitary_transpose_mul_self hQ
  induction n with
  | zero =>
    have hof : Matrix.of (fun i j ↦ (d i - d j) ^ 0 * (Qᵀ * X * Q) i j) = Qᵀ * X * Q := by
      ext i j; simp
    rw [pow_zero, one_apply_eq_self, hof, conj_self_mul_transpose_cancel hQ]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, adCommutator_apply]
    set Y : Matrix ι ι ℝ := Matrix.of (fun i j ↦ (d i - d j) ^ n * (Qᵀ * X * Q) i j)
    have hcomm : L * (Q * Y * Qᵀ) - (Q * Y * Qᵀ) * L =
        Q * (diagonal d * Y - Y * diagonal d) * Qᵀ := by
      rw [hL, Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · calc Q * diagonal d * Qᵀ * (Q * Y * Qᵀ)
            = Q * diagonal d * (Qᵀ * Q) * Y * Qᵀ := by simp only [Matrix.mul_assoc]
          _ = Q * (diagonal d * Y) * Qᵀ := by
              rw [hQTQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      · calc Q * Y * Qᵀ * (Q * diagonal d * Qᵀ)
            = Q * Y * (Qᵀ * Q) * diagonal d * Qᵀ := by simp only [Matrix.mul_assoc]
          _ = Q * (Y * diagonal d) * Qᵀ := by
              rw [hQTQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hcomm]; congr 2; ext i j
    simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.of_apply, Y, pow_succ']; ring

private lemma aeval_adCommutator_eq_orthogonal_conj {L Q : Matrix ι ι ℝ} {d : ι → ℝ}
    (hQ : Q ∈ unitaryGroup ι ℝ) (hL : L = Q * diagonal d * Qᵀ)
    (p : Polynomial ℝ) (X : Matrix ι ι ℝ) :
    Polynomial.aeval (adCommutator L) p X =
      Q * Matrix.of (fun i j ↦ p.eval (d i - d j) * (Qᵀ * X * Q) i j) * Qᵀ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; simp only [Matrix.add_apply, Matrix.of_apply, Polynomial.eval_add, add_mul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, adCommutator_pow_eq_orthogonal_conj hQ hL n X,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Polynomial.eval_monomial, mul_assoc]

/-- The unbundled spectral functional calculus `f(ad_L)(X)` on real symmetric matrices `L`
(defaulting to `0` if `¬ L.IsSymm`). Independent of eigenbasis choice even with repeated
eigenvalues (`Matrix.adSpectralMap_eq_orthogonal_conj`). -/
noncomputable def adSpectralMap (f : ℝ → ℝ) (L X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  if hL : L.IsSymm then
    let hH := isHermitian_iff_isSymm.mpr hL
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    let d : ι → ℝ := hH.eigenvalues
    U * Matrix.of (fun i j ↦ f (d i - d j) * (Uᵀ * X * U) i j) * Uᵀ
  else 0

theorem adSpectralMap_def (f : ℝ → ℝ) (L X : Matrix ι ι ℝ) :
    adSpectralMap f L X =
      if hL : L.IsSymm then
        let hH := isHermitian_iff_isSymm.mpr hL
        let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
        let d : ι → ℝ := hH.eigenvalues
        U * Matrix.of (fun i j ↦ f (d i - d j) * (Uᵀ * X * U) i j) * Uᵀ
      else 0 := by rfl

theorem adSpectralMap_of_not_isSymm (f : ℝ → ℝ) {L : Matrix ι ι ℝ} (hL : ¬ L.IsSymm)
    (X : Matrix ι ι ℝ) : adSpectralMap f L X = 0 := by
  simp only [adSpectralMap_def, hL, ↓reduceDIte]

private lemma adSpectralMap_eq_of_isSymm (f : ℝ → ℝ) {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (X : Matrix ι ι ℝ) :
    adSpectralMap f L X =
      ((isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.of (fun i j ↦ f ((isHermitian_iff_isSymm.mpr hL).eigenvalues i -
            (isHermitian_iff_isSymm.mpr hL).eigenvalues j) *
          (((isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * X *
            ((isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary : Matrix ι ι ℝ)) i j) *
        ((isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simp only [adSpectralMap_def, hL, ↓reduceDIte]

/-- **Basis-independence of `adSpectralMap`.** For any orthogonal `Q ∈ unitaryGroup ι ℝ` and
`d : ι → ℝ` with `L = Q * diagonal d * Qᵀ`, `adSpectralMap f L X` equals
`Q * Matrix.of (fun i j ↦ f (d i - d j) * (Qᵀ * X * Q) i j) * Qᵀ`. -/
theorem adSpectralMap_eq_orthogonal_conj (f : ℝ → ℝ) {L Q : Matrix ι ι ℝ} {d : ι → ℝ}
    (hQ : Q ∈ unitaryGroup ι ℝ) (hL : L = Q * diagonal d * Qᵀ) (X : Matrix ι ι ℝ) :
    adSpectralMap f L X = Q * Matrix.of (fun i j ↦ f (d i - d j) * (Qᵀ * X * Q) i j) * Qᵀ := by
  have hSymm : L.IsSymm := by
    rw [IsSymm, hL, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
  rw [adSpectralMap_eq_of_isSymm f hSymm]
  set hH := isHermitian_iff_isSymm.mpr hSymm
  let s : Finset ℝ :=
    (Finset.univ.image fun p : ι × ι ↦ d p.1 - d p.2) ∪
    (Finset.univ.image fun p : ι × ι ↦ hH.eigenvalues p.1 - hH.eigenvalues p.2)
  let p : Polynomial ℝ := Lagrange.interpolate s id f
  have hp : ∀ t ∈ s, p.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have h1 : Polynomial.aeval (adCommutator L) p X =
      (hH.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.of (fun i j ↦
        f (hH.eigenvalues i - hH.eigenvalues j) *
          ((hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * X *
            (hH.eigenvectorUnitary : Matrix ι ι ℝ)) i j) *
        (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
    rw [aeval_adCommutator_eq_orthogonal_conj hH.eigenvectorUnitary.property
      (spectral_eq_orthogonal_conj hSymm) p X]
    congr 2; ext i j
    simp only [Matrix.of_apply, hp _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))]
  have h2 : Polynomial.aeval (adCommutator L) p X =
      Q * Matrix.of (fun i j ↦ f (d i - d j) * (Qᵀ * X * Q) i j) * Qᵀ := by
    rw [aeval_adCommutator_eq_orthogonal_conj hQ hL p X]
    congr 2; ext i j
    simp only [Matrix.of_apply, hp _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))]
  exact h1.symm.trans h2

/-- At `diagonal d`, `adSpectralMap f (diagonal d) X` scales entry `(i, j)` by `f (d i - d j)`. -/
theorem adSpectralMap_diagonal (f : ℝ → ℝ) (d : ι → ℝ) (X : Matrix ι ι ℝ) :
    adSpectralMap f (diagonal d) X = Matrix.of (fun i j ↦ f (d i - d j) * X i j) := by
  have h1 : (1 : Matrix ι ι ℝ) ∈ unitaryGroup ι ℝ := OneMemClass.one_mem _
  have hdiag : diagonal d = 1 * diagonal d * (1 : Matrix ι ι ℝ)ᵀ := by simp
  simpa only [transpose_one, Matrix.one_mul, Matrix.mul_one] using
    adSpectralMap_eq_orthogonal_conj f h1 hdiag X

@[simp, grind =]
theorem adSpectralMap_diagonal_apply (f : ℝ → ℝ) (d : ι → ℝ) (X : Matrix ι ι ℝ) (i j : ι) :
    adSpectralMap f (diagonal d) X i j = f (d i - d j) * X i j := by
  rw [adSpectralMap_diagonal, Matrix.of_apply]

theorem adSpectralMap_add (f : ℝ → ℝ) (L X Y : Matrix ι ι ℝ) :
    adSpectralMap f L (X + Y) = adSpectralMap f L X + adSpectralMap f L Y := by
  by_cases hL : L.IsSymm
  · simp only [adSpectralMap_eq_of_isSymm f hL, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; simp only [Matrix.add_mul, Matrix.add_apply, Matrix.of_apply, mul_add]
  · simp [adSpectralMap_of_not_isSymm f hL]

theorem adSpectralMap_smul (f : ℝ → ℝ) (L : Matrix ι ι ℝ) (c : ℝ) (X : Matrix ι ι ℝ) :
    adSpectralMap f L (c • X) = c • adSpectralMap f L X := by
  by_cases hL : L.IsSymm
  · rw [adSpectralMap_eq_of_isSymm f hL, adSpectralMap_eq_of_isSymm f hL,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  · simp [adSpectralMap_of_not_isSymm f hL]

@[simp, grind =]
theorem adSpectralMap_zero_right (f : ℝ → ℝ) (L : Matrix ι ι ℝ) : adSpectralMap f L 0 = 0 := by
  simpa only [zero_smul] using adSpectralMap_smul f L 0 0

/-- Bundled `ℝ`-linear map `X ↦ adSpectralMap f L X`. -/
noncomputable def adSpectralLinearMap (f : ℝ → ℝ) (L : Matrix ι ι ℝ) :
    Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun := adSpectralMap f L
  map_add' := adSpectralMap_add f L
  map_smul' c X := by simpa only [RingHom.id_apply] using adSpectralMap_smul f L c X

theorem adSpectralLinearMap_def (f : ℝ → ℝ) (L : Matrix ι ι ℝ) :
    (adSpectralLinearMap f L : Matrix ι ι ℝ → Matrix ι ι ℝ) = adSpectralMap f L := by rfl

@[simp, grind =]
theorem adSpectralLinearMap_apply (f : ℝ → ℝ) (L X : Matrix ι ι ℝ) :
    adSpectralLinearMap f L X = adSpectralMap f L X := by rfl

/-- Constant symbol `1` gives the identity operator on real symmetric `L`. -/
theorem adSpectralMap_one {L : Matrix ι ι ℝ} (hL : L.IsSymm) (X : Matrix ι ι ℝ) :
    adSpectralMap (fun _ ↦ 1) L X = X := by
  rw [adSpectralMap_eq_of_isSymm _ hL]
  set hH := isHermitian_iff_isSymm.mpr hL
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  have hof : Matrix.of (fun i j ↦ (1 : ℝ) * (Uᵀ * X * U) i j) = Uᵀ * X * U := by ext i j; simp
  rw [hof, conj_self_mul_transpose_cancel hH.eigenvectorUnitary.property]

/-- The identity symbol recovers `adCommutator`: `adSpectralMap id L X = adCommutator L X`. -/
theorem adSpectralMap_id {L : Matrix ι ι ℝ} (hL : L.IsSymm) (X : Matrix ι ι ℝ) :
    adSpectralMap id L X = adCommutator L X := by
  set hH := isHermitian_iff_isSymm.mpr hL
  have hLU := spectral_eq_orthogonal_conj hL
  have h1 := adCommutator_pow_eq_orthogonal_conj hH.eigenvectorUnitary.property hLU 1 X
  simp only [pow_one] at h1
  rw [adSpectralMap_eq_orthogonal_conj id hH.eigenvectorUnitary.property hLU X, h1]; rfl

/-- Composition of adjoint spectral operators corresponds to pointwise multiplication of symbols. -/
theorem adSpectralMap_comp (f g : ℝ → ℝ) (L X : Matrix ι ι ℝ) :
    adSpectralMap f L (adSpectralMap g L X) = adSpectralMap (fun u ↦ f u * g u) L X := by
  by_cases hL : L.IsSymm
  · simp only [adSpectralMap_eq_of_isSymm _ hL]
    congr 2; ext i j
    rw [conj_transpose_mul_self_cancel (isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary.property]
    simp only [Matrix.of_apply, mul_assoc]
  · simp [adSpectralMap_of_not_isSymm _ hL]

/-- Trace law: `(adSpectralMap f L X).trace = f 0 * X.trace` for real symmetric `L`. -/
theorem trace_adSpectralMap (f : ℝ → ℝ) {L : Matrix ι ι ℝ} (hL : L.IsSymm) (X : Matrix ι ι ℝ) :
    (adSpectralMap f L X).trace = f 0 * X.trace := by
  rw [adSpectralMap_eq_of_isSymm f hL]
  set hH := isHermitian_iff_isSymm.mpr hL
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  rw [trace_mul_cycle, unitary_transpose_mul_self hH.eigenvectorUnitary.property, Matrix.one_mul]
  have htrX : (Uᵀ * X * U).trace = X.trace := by
    rw [trace_mul_cycle, unitary_mul_transpose_self hH.eigenvectorUnitary.property, Matrix.one_mul]
  rw [← htrX, trace, trace, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [diag_apply, Matrix.of_apply, sub_self]

/-- An even symbol preserves symmetry on real symmetric matrices. -/
theorem isSymm_adSpectralMap_of_even {f : ℝ → ℝ} (hf : ∀ u, f (-u) = f u)
    {L X : Matrix ι ι ℝ} (hL : L.IsSymm) (hX : X.IsSymm) : (adSpectralMap f L X).IsSymm := by
  rw [adSpectralMap_eq_of_isSymm f hL]
  set hH := isHermitian_iff_isSymm.mpr hL
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  have hUXU : (Uᵀ * X * U).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hX.eq, Matrix.mul_assoc]
  have hmid : (Matrix.of (fun i j ↦
      f (hH.eigenvalues i - hH.eigenvalues j) * (Uᵀ * X * U) i j)).IsSymm := by
    ext i j; simp only [transpose_apply, Matrix.of_apply, hUXU.apply i j]
    rw [← neg_sub (hH.eigenvalues i) (hH.eigenvalues j), hf]
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hmid.eq, ← Matrix.mul_assoc]

/-- An odd symbol maps skew-symmetric matrices to symmetric matrices. -/
theorem isSymm_adSpectralMap_of_odd_skew {f : ℝ → ℝ} (hf : ∀ u, f (-u) = -f u)
    {L X : Matrix ι ι ℝ} (hL : L.IsSymm) (hX : Xᵀ = -X) : (adSpectralMap f L X).IsSymm := by
  rw [adSpectralMap_eq_of_isSymm f hL]
  set hH := isHermitian_iff_isSymm.mpr hL
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  have hUXU : (Uᵀ * X * U)ᵀ = -(Uᵀ * X * U) := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hX, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  have hmid : (Matrix.of (fun i j ↦
      f (hH.eigenvalues i - hH.eigenvalues j) * (Uᵀ * X * U) i j)).IsSymm := by
    ext i j
    have hji : (Uᵀ * X * U) j i = -(Uᵀ * X * U) i j := by
      simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hUXU i) j
    simp only [transpose_apply, Matrix.of_apply, hji]
    rw [← neg_sub (hH.eigenvalues i) (hH.eigenvalues j), hf, neg_mul_neg]
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hmid.eq, ← Matrix.mul_assoc]

/-- Orthogonal covariance of `adSpectralMap` under conjugation by `Q ∈ unitaryGroup ι ℝ`. -/
theorem adSpectralMap_conj_orthogonal (f : ℝ → ℝ) {L Q : Matrix ι ι ℝ}
    (hL : L.IsSymm) (hQ : Q ∈ unitaryGroup ι ℝ) (X : Matrix ι ι ℝ) :
    adSpectralMap f (Q * L * Qᵀ) (Q * X * Qᵀ) = Q * adSpectralMap f L X * Qᵀ := by
  set hH := isHermitian_iff_isSymm.mpr hL
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  have hLU : L = U * diagonal hH.eigenvalues * Uᵀ := spectral_eq_orthogonal_conj hL
  have hQU : Q * U ∈ unitaryGroup ι ℝ := Submonoid.mul_mem _ hQ hH.eigenvectorUnitary.property
  have hQLQT : Q * L * Qᵀ = (Q * U) * diagonal hH.eigenvalues * (Q * U)ᵀ := by
    conv_lhs => rw [hLU]
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  have hconjX : (Q * U)ᵀ * (Q * X * Qᵀ) * (Q * U) = Uᵀ * X * U := by
    rw [transpose_mul]
    calc Uᵀ * Qᵀ * (Q * X * Qᵀ) * (Q * U)
        = Uᵀ * (Qᵀ * Q) * X * (Qᵀ * Q) * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * X * U := by
          rw [unitary_transpose_mul_self hQ, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
  rw [adSpectralMap_eq_orthogonal_conj f hQU hQLQT (Q * X * Qᵀ), hconjX,
    adSpectralMap_eq_orthogonal_conj f hH.eigenvectorUnitary.property hLU X, transpose_mul]
  simp only [Matrix.mul_assoc, U]

end AdSpectralMap

/-! ### Exponential Conjugation and Duhamel Bridge to `TauCeti.expFDeriv` -/

section ExponentialDuhamel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exp_smul_eq_orthogonal_conj {L : Matrix ι ι ℝ} (hL : L.IsSymm) (c : ℝ) :
    NormedSpace.exp (c • L) =
      ((isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal (fun i ↦ Real.exp (c * (isHermitian_iff_isSymm.mpr hL).eigenvalues i)) *
        ((isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  set hH := isHermitian_iff_isSymm.mpr hL
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  have hU := hH.eigenvectorUnitary.property
  have hU_unit : IsUnit U :=
    ⟨⟨U, Uᵀ, unitary_mul_transpose_self hU, unitary_transpose_mul_self hU⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᵀ := inv_eq_right_inv (unitary_mul_transpose_self hU)
  have hcL : c • L = U * diagonal (fun i ↦ c * hH.eigenvalues i) * U⁻¹ := by
    conv_lhs => rw [spectral_eq_orthogonal_conj hL]
    rw [hU_inv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; rfl
  rw [hcL, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
  congr 3; ext i; simp only [Pi.coe_exp, Real.exp_eq_exp_ℝ]

/-- Exponential conjugation:
`exp (-(c • L)) * X * exp (c • L) = adSpectralMap (fun u ↦ Real.exp (-c * u)) L X`. -/
theorem exp_neg_smul_mul_mul_exp_smul_eq_adSpectralMap {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (c : ℝ) (X : Matrix ι ι ℝ) :
    NormedSpace.exp (-(c • L)) * X * NormedSpace.exp (c • L) =
      adSpectralMap (fun u ↦ Real.exp (-c * u)) L X := by
  set hH := isHermitian_iff_isSymm.mpr hL
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  have hexp_neg : NormedSpace.exp (-(c • L)) =
      U * diagonal (fun i ↦ Real.exp (-c * hH.eigenvalues i)) * Uᵀ := by
    rw [← neg_smul]; exact exp_smul_eq_orthogonal_conj hL (-c)
  rw [hexp_neg, exp_smul_eq_orthogonal_conj hL c,
    adSpectralMap_eq_of_isSymm (fun u ↦ Real.exp (-c * u)) hL X]
  have hfactor :
      (U * diagonal (fun i ↦ Real.exp (-c * hH.eigenvalues i)) * Uᵀ) * X *
          (U * diagonal (fun i ↦ Real.exp (c * hH.eigenvalues i)) * Uᵀ) =
        U * (diagonal (fun i ↦ Real.exp (-c * hH.eigenvalues i)) * (Uᵀ * X * U) *
          diagonal (fun i ↦ Real.exp (c * hH.eigenvalues i))) * Uᵀ := by
    simp only [Matrix.mul_assoc]
  rw [hfactor]; congr 2; ext i j
  simp only [diagonal_mul, mul_diagonal, Matrix.of_apply, U]
  rw [mul_assoc, mul_comm _ (Real.exp (c * hH.eigenvalues j)), ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- **Duhamel bridge to `TauCeti.expFDeriv`.** Left-multiplying `expFDeriv ℝ (c • L) (c • Y)` by
`exp (-(c • L))` yields `adSpectralMap (fun u ↦ c * dslope Real.exp 0 (-c * u)) L Y`. -/
theorem exp_neg_mul_expFDeriv_eq_adSpectralMap {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (c : ℝ) (Y : Matrix ι ι ℝ) :
    open scoped Matrix.Norms.L2Operator in
    NormedSpace.exp (-(c • L)) * TauCeti.expFDeriv ℝ (c • L) (c • Y) =
      adSpectralMap (fun u ↦ c * dslope Real.exp 0 (-c * u)) L Y := by
  open scoped Matrix.Norms.L2Operator in
  set hH := isHermitian_iff_isSymm.mpr hL
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  set d : ι → ℝ := hH.eigenvalues
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star hH.eigenvectorUnitary)
  let f : Matrix ι ι ℝ →A[ℝ] Matrix ι ι ℝ :=
    { e.toAlgEquiv.toAlgHom with
      cont := e.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv.continuous }
  have he_apply : ∀ M : Matrix ι ι ℝ, e M = Uᵀ * M * U := fun M ↦ by
    simp only [e, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose, U]
  have he_cL : e (c • L) = diagonal (fun k ↦ c * d k) := by
    rw [map_smul, hH.conjStarAlgAut_star_eigenvectorUnitary, ← diagonal_smul]; rfl
  have hf_expFDeriv : e (TauCeti.expFDeriv ℝ (c • L) (c • Y)) =
      Matrix.of (fun i j ↦ dslope Real.exp (c * d i) (c * d j) * (c * (Uᵀ * Y * U) i j)) := by
    have h1 : e (TauCeti.expFDeriv ℝ (c • L) (c • Y)) =
        TauCeti.expFDeriv ℝ (e (c • L)) (e (c • Y)) := f.map_expFDeriv (c • L) (c • Y)
    have hdiag := Matrix.expFDeriv_diagonal (𝕜 := ℝ) (fun k ↦ c * d k) (e (c • Y))
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdiag
    rw [h1, he_cL, hdiag, map_smul, he_apply]
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have he_exp : e (NormedSpace.exp (-(c • L))) = diagonal (fun i ↦ Real.exp (-c * d i)) := by
    rw [he_apply, ← neg_smul, exp_smul_eq_orthogonal_conj hL (-c),
      conj_transpose_mul_self_cancel hH.eigenvectorUnitary.property]
  have hconj : e (NormedSpace.exp (-(c • L)) * TauCeti.expFDeriv ℝ (c • L) (c • Y)) =
      e (adSpectralMap (fun u ↦ c * dslope Real.exp 0 (-c * u)) L Y) := by
    rw [map_mul, he_exp, hf_expFDeriv,
      adSpectralMap_eq_of_isSymm (fun u ↦ c * dslope Real.exp 0 (-c * u)) hL Y,
      he_apply, conj_transpose_mul_self_cancel hH.eigenvectorUnitary.property]
    ext i j; simp only [diagonal_mul, Matrix.of_apply, U, d]
    set a := c * hH.eigenvalues i; set b := c * hH.eigenvalues j
    have hneg : -c * hH.eigenvalues i = -a := by simp [a]
    have harg : b - a = -c * (hH.eigenvalues i - hH.eigenvalues j) := by simp [a, b]; ring
    rw [Real.dslope_exp_eq_exp_mul_dslope_zero a b, hneg, harg]
    have hcancel : Real.exp (-a) * Real.exp a = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    set w := ((hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * Y *
      (hH.eigenvectorUnitary : Matrix ι ι ℝ)) i j
    set s := dslope Real.exp 0 (-c * (hH.eigenvalues i - hH.eigenvalues j))
    calc Real.exp (-a) * (Real.exp a * s * (c * w))
        = (Real.exp (-a) * Real.exp a) * (c * s * w) := by ring
      _ = c * s * w := by rw [hcancel, one_mul]
  exact e.injective hconj

end ExponentialDuhamel

/-! ### Rank-One Eigenprojectors and Commutant Kernel Dimension -/

section CommutantKernel

section EigenProjectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `k`-th rank-one orthogonal spectral eigenprojector `U * single k k 1 * Uᵀ` of a real
symmetric matrix `L`. -/
noncomputable def eigenProjector {L : Matrix ι ι ℝ} (hL : L.IsSymm) (k : ι) : Matrix ι ι ℝ :=
  let U : Matrix ι ι ℝ := (isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary
  U * Matrix.single k k 1 * Uᵀ

theorem eigenProjector_def {L : Matrix ι ι ℝ} (hL : L.IsSymm) (k : ι) :
    eigenProjector hL k =
      ((isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.single k k 1 *
        ((isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by rfl

@[simp, grind =]
theorem eigenProjector_apply {L : Matrix ι ι ℝ} (hL : L.IsSymm) (k r s : ι) :
    eigenProjector hL k r s =
      (((isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.single k k (1 : ℝ) *
        ((isHermitian_iff_isSymm.mpr hL).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ) r s := by rfl

/-- Every rank-one spectral eigenprojector of a real symmetric matrix is symmetric. -/
theorem isSymm_eigenProjector {L : Matrix ι ι ℝ} (hL : L.IsSymm) (k : ι) :
    (eigenProjector hL k).IsSymm := by
  rw [IsSymm, eigenProjector_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_single, Matrix.mul_assoc]

/-- Eigenmatrix equation: `U * single i j 1 * Uᵀ` is an eigenmatrix of `adCommutator L` with
eigenvalue `d i - d j`. -/
theorem adCommutator_eigenvector_single {L : Matrix ι ι ℝ} (hL : L.IsSymm) (i j : ι) :
    let hH := isHermitian_iff_isSymm.mpr hL
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    adCommutator L (U * Matrix.single i j 1 * Uᵀ) =
      (hH.eigenvalues i - hH.eigenvalues j) • (U * Matrix.single i j 1 * Uᵀ) := by
  intro hH U
  rw [← adSpectralMap_id hL, adSpectralMap_eq_of_isSymm id hL,
    conj_transpose_mul_self_cancel hH.eigenvectorUnitary.property]
  have hsingle : Matrix.of (fun r s ↦
      id (hH.eigenvalues r - hH.eigenvalues s) * (Matrix.single i j (1 : ℝ)) r s) =
      (hH.eigenvalues i - hH.eigenvalues j) • Matrix.single i j 1 := by
    ext r s; by_cases hri : i = r <;> by_cases hsj : j = s <;> simp [hri, hsj, Matrix.single_apply]
  rw [hsingle, Matrix.mul_smul, Matrix.smul_mul]

/-- Every rank-one spectral eigenprojector lies in `LinearMap.ker (adCommutator L)`. -/
theorem eigenProjector_mem_ker_adCommutator {L : Matrix ι ι ℝ} (hL : L.IsSymm) (k : ι) :
    eigenProjector hL k ∈ LinearMap.ker (adCommutator L) := by
  rw [LinearMap.mem_ker, eigenProjector_def]
  simpa only [sub_self, zero_smul] using adCommutator_eigenvector_single hL k k

/-- The rank-one spectral eigenprojectors `{eigenProjector hL k}` are linearly independent. -/
theorem linearIndependent_eigenProjector {L : Matrix ι ι ℝ} (hL : L.IsSymm) :
    LinearIndependent ℝ (eigenProjector hL) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  set hH := isHermitian_iff_isSymm.mpr hL
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  have hconj := congrArg (fun M ↦ Uᵀ * M * U) hc
  rw [Matrix.mul_zero, Matrix.zero_mul, Finset.mul_sum, Finset.sum_mul] at hconj
  have hentry := congrFun (congrFun hconj i) i
  simp only [Matrix.zero_apply, Matrix.sum_apply] at hentry
  have hterm : ∀ j : ι, (Uᵀ * (c j • eigenProjector hL j) * U) i i = if j = i then c i else 0 := by
    intro j
    rw [Matrix.mul_smul, Matrix.smul_mul, eigenProjector_def,
      conj_transpose_mul_self_cancel hH.eigenvectorUnitary.property, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    by_cases hji : j = i <;> simp [hji]
  simp_rw [hterm] at hentry
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hentry

end EigenProjectors

/-- For every real symmetric `L`, `Fintype.card ι ≤ finrank ℝ (ker (adCommutator L))`. -/
theorem card_le_finrank_ker_adCommutator {ι : Type*} [Fintype ι] {L : Matrix ι ι ℝ}
    (hL : L.IsSymm) : Fintype.card ι ≤ Module.finrank ℝ (LinearMap.ker (adCommutator L)) := by
  classical
  let v : ι → LinearMap.ker (adCommutator L) :=
    fun k ↦ ⟨eigenProjector hL k, eigenProjector_mem_ker_adCommutator hL k⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (LinearMap.ker (adCommutator L)).subtype
      (linearIndependent_eigenProjector hL)
  exact hv.fintype_card_le_finrank

/-- When the eigenvalues of real symmetric `L` are pairwise distinct, `ker (adCommutator L)` has
dimension `Fintype.card ι`. -/
theorem finrank_ker_adCommutator_eq_card_of_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (hL : L.IsSymm)
    (hinj : Function.Injective (isHermitian_iff_isSymm.mpr hL).eigenvalues) :
    Module.finrank ℝ (LinearMap.ker (adCommutator L)) = Fintype.card ι := by
  apply le_antisymm _ (card_le_finrank_ker_adCommutator hL)
  set hH := isHermitian_iff_isSymm.mpr hL
  set U : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  let diagProj : LinearMap.ker (adCommutator L) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun X i ↦ (Uᵀ * X.val * U) i i
      map_add' := fun X Y ↦ by ext i; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by
        ext i; rw [SetLike.val_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have hproj_inj : Function.Injective diagProj := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro X hX
    have hkerX : adSpectralMap id L X.val = 0 := by rw [adSpectralMap_id hL]; exact X.property
    rw [adSpectralMap_eq_of_isSymm id hL] at hkerX
    set M : Matrix ι ι ℝ := Matrix.of fun i j ↦
      id (hH.eigenvalues i - hH.eigenvalues j) * (Uᵀ * X.val * U) i j
    have hmid : M = 0 := by
      rw [← conj_transpose_mul_self_cancel hH.eigenvectorUnitary.property M, hkerX, Matrix.mul_zero,
        Matrix.zero_mul]
    have hUXU : Uᵀ * X.val * U = 0 := by
      ext i j; by_cases hij : i = j
      · subst hij; exact congrFun hX i
      · have hij' := congrFun (congrFun hmid i) j
        simp only [M, Matrix.of_apply, id_eq, Matrix.zero_apply] at hij'
        exact (mul_eq_zero.mp hij').resolve_left (sub_ne_zero.mpr (hinj.ne hij))
    apply Subtype.ext
    rw [ZeroMemClass.coe_zero, ← conj_self_mul_transpose_cancel hH.eigenvectorUnitary.property
        X.val, hUXU,
      Matrix.mul_zero, Matrix.zero_mul]
  exact (LinearMap.finrank_le_finrank_of_injective hproj_inj).trans_eq (Module.finrank_pi ℝ)

end CommutantKernel

/-! ### Invertible Gram Similarity and Logarithmic Sorted Eigenvalues -/

section GramLogarithm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For an invertible real matrix `F`, its right Gram matrix `Fᵀ * F` is positive definite. -/
theorem posDef_transpose_mul_of_isUnit_det {F : Matrix ι ι ℝ} (hF : IsUnit F.det) :
    (Fᵀ * F).PosDef := by
  simpa only [rightCauchyGreen_def] using
    posDef_rightCauchyGreen_of_isUnit ((isUnit_iff_isUnit_det F).mpr hF)

/-- For an invertible real matrix `F`, its left Gram matrix `F * Fᵀ` is positive definite. -/
theorem posDef_mul_transpose_of_isUnit_det {F : Matrix ι ι ℝ} (hF : IsUnit F.det) :
    (F * Fᵀ).PosDef := by
  have hFT : IsUnit Fᵀ.det := by rwa [det_transpose]
  simpa only [transpose_transpose] using posDef_transpose_mul_of_isUnit_det hFT

/-- **Orthogonal Gram similarity.** For invertible real `F`, `F * Fᵀ = Q * (Fᵀ * F) * Qᵀ` for an
orthogonal matrix `Q ∈ unitaryGroup ι ℝ` from the polar decomposition `F = P * Q`. -/
theorem mul_transpose_eq_conj_transpose_mul {F : Matrix ι ι ℝ} (hF : IsUnit F.det) :
    ∃ Q ∈ unitaryGroup ι ℝ, F * Fᵀ = Q * (Fᵀ * F) * Qᵀ := by
  let A : GL ι ℝ := ((isUnit_iff_isUnit_det F).mpr hF).unit
  obtain ⟨⟨P, Q⟩, ⟨hP, hPQ⟩, _⟩ := GeneralLinearGroup.existsUnique_posDef_mul_unitary A
  have hF_eq : P * (Q : Matrix ι ι ℝ) = F := hPQ
  have hPsymm : Pᵀ = P := hP.isHermitian.isSymm.eq
  refine ⟨(Q : Matrix ι ι ℝ), Q.property, ?_⟩
  have hFFt : F * Fᵀ = P * P := by
    rw [← hF_eq, transpose_mul, hPsymm]
    calc P * (Q : Matrix ι ι ℝ) * ((Q : Matrix ι ι ℝ)ᵀ * P)
        = P * ((Q : Matrix ι ι ℝ) * (Q : Matrix ι ι ℝ)ᵀ) * P := by simp only [Matrix.mul_assoc]
      _ = P * P := by rw [unitary_mul_transpose_self Q.property, Matrix.mul_one]
  have hFtF : Fᵀ * F = (Q : Matrix ι ι ℝ)ᵀ * (P * P) * (Q : Matrix ι ι ℝ) := by
    rw [← hF_eq, transpose_mul, hPsymm]; simp only [Matrix.mul_assoc]
  rw [hFFt, hFtF, conj_self_mul_transpose_cancel Q.property]

/-- The sorted eigenvalues of `cfc Real.log (F * Fᵀ)` and `cfc Real.log (Fᵀ * F)` coincide for
every invertible real square matrix `F`. -/
theorem eigenvalues₀_cfc_log_mul_transpose_eq {F : Matrix ι ι ℝ} (hF : IsUnit F.det) :
    (IsSelfAdjoint.cfc (R := ℝ) (f := Real.log) (a := F * Fᵀ)).isHermitian.eigenvalues₀ =
      (IsSelfAdjoint.cfc (R := ℝ) (f := Real.log) (a := Fᵀ * F)).isHermitian.eigenvalues₀ := by
  obtain ⟨Q, hQ, hsim⟩ := mul_transpose_eq_conj_transpose_mul hF
  have hint : (F * Fᵀ) * Q = Q * (Fᵀ * F) := by
    rw [hsim, Matrix.mul_assoc, unitary_transpose_mul_self hQ, Matrix.mul_one]
  have hcfc_int :=
    (posDef_mul_transpose_of_isUnit_det hF).isHermitian.cfc_mul_eq_mul_cfc
      (posDef_transpose_mul_of_isUnit_det hF).isHermitian hint Real.log
  have hcfc_sim : cfc Real.log (F * Fᵀ) = Q * cfc Real.log (Fᵀ * F) * star Q := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    calc cfc Real.log (F * Fᵀ) = cfc Real.log (F * Fᵀ) * (Q * Qᵀ) := by
          rw [unitary_mul_transpose_self hQ, Matrix.mul_one]
      _ = (cfc Real.log (F * Fᵀ) * Q) * Qᵀ := by rw [Matrix.mul_assoc]
      _ = Q * cfc Real.log (Fᵀ * F) * Qᵀ := by rw [hcfc_int]
  have hL : (cfc Real.log (F * Fᵀ)).IsHermitian :=
    (IsSelfAdjoint.cfc (R := ℝ) (f := Real.log) (a := F * Fᵀ)).isHermitian
  have hR : (cfc Real.log (Fᵀ * F)).IsHermitian :=
    (IsSelfAdjoint.cfc (R := ℝ) (f := Real.log) (a := Fᵀ * F)).isHermitian
  have hQ' : (Q * cfc Real.log (Fᵀ * F) * star Q).IsHermitian := hcfc_sim ▸ hL
  exact (hL.eigenvalues₀_congr hcfc_sim hQ').trans (hR.eigenvalues₀_mul_mul_star hQ hQ')

/-- Nonnegative real scalar multiplication scales every sorted eigenvalue `eigenvalues₀` by `c`. -/
theorem eigenvalues₀_smul_of_nonneg {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) (i : Fin (Fintype.card ι)) :
    (hA.smul (IsSelfAdjoint.all c)).eigenvalues₀ i = c * hA.eigenvalues₀ i := by
  have hchar : (c • A).charpoly = ∏ k : Fin (Fintype.card ι),
      (Polynomial.X - Polynomial.C (RCLike.ofReal (c * hA.eigenvalues₀ k) : 𝕜)) := by
    have hsmul : c • A = (hA.eigenvectorUnitary : Matrix ι ι 𝕜) *
        diagonal (fun j ↦ (RCLike.ofReal (c * hA.eigenvalues j) : 𝕜)) *
        star (hA.eigenvectorUnitary : Matrix ι ι 𝕜) := by
      conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
      congr 3; ext j
      simp only [Pi.smul_apply, Function.comp_apply, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
    rw [hsmul, charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
      charpoly_diagonal]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    exact Fintype.prod_equiv e.symm _ _ fun j ↦ by simp only [IsHermitian.eigenvalues, e]
  have hroots : (c • A).charpoly.roots =
      Multiset.map (fun k : Fin (Fintype.card ι) ↦ (RCLike.ofReal (c * hA.eigenvalues₀ k) : 𝕜))
        Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ (by
      rw [Finset.prod_ne_zero_iff]; exact fun k _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hanti : Antitone (fun k : Fin (Fintype.card ι) ↦ c * hA.eigenvalues₀ k) :=
    fun a b hab ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hab) hc
  have hsort : ((c • A).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      List.ofFn (fun k : Fin (Fintype.card ι) ↦ c * hA.eigenvalues₀ k) := by
    rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort]
    have hfn : (RCLike.re ∘ fun k : Fin (Fintype.card ι) ↦
        (RCLike.ofReal (c * hA.eigenvalues₀ k) : 𝕜)) = fun k ↦ c * hA.eigenvalues₀ k := by
      funext k; simp only [Function.comp_apply, RCLike.ofReal_re]
    rw [hfn]; apply List.mergeSort_of_pairwise
    simp only [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn
  have heq : (hA.smul (IsSelfAdjoint.all c)).eigenvalues₀ =
      fun k : Fin (Fintype.card ι) ↦ c * hA.eigenvalues₀ k :=
    List.ofFn_injective (by
      rw [← (hA.smul (IsSelfAdjoint.all c)).sort_roots_charpoly_eq_eigenvalues₀, hsort])
  exact congrFun heq i

/-- The sum of the sorted eigenvalues `eigenvalues₀` of a real symmetric matrix equals its trace. -/
theorem sum_eigenvalues₀_eq_trace {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∑ i : Fin (Fintype.card ι), hA.eigenvalues₀ i = A.trace := by
  simpa only [RCLike.re_to_real] using hA.sum_eigenvalues₀_eq_re_trace

end GramLogarithm

/-! ### Row-Major Matrix Vectorization and `2 × 2` Diagonal Representations -/

section RowVectorization

variable {ι κ R : Type*} [CommSemiring R]

/-- Row-major vectorization linear equivalence `Matrix ι κ R ≃ₗ[R] (ι × κ → R)`. -/
def rowVecEquiv : Matrix ι κ R ≃ₗ[R] (ι × κ → R) where
  toFun A p := A p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem rowVecEquiv_def (A : Matrix ι κ R) : rowVecEquiv A = fun p : ι × κ ↦ A p.1 p.2 := by rfl

@[simp, grind =]
theorem rowVecEquiv_apply (A : Matrix ι κ R) (p : ι × κ) : rowVecEquiv A p = A p.1 p.2 := by rfl

@[simp, grind =]
theorem rowVecEquiv_symm_apply (v : ι × κ → R) (i : ι) (j : κ) :
    rowVecEquiv.symm v i j = v (i, j) := by rfl

/-- Ordered row-major vectorization `Matrix (Fin 2) (Fin 2) R ≃ₗ[R] (Fin 4 → R)` mapping `A` to
`(A 0 0, A 0 1, A 1 0, A 1 1)`. -/
def rowVecFinTwoEquiv : Matrix (Fin 2) (Fin 2) R ≃ₗ[R] (Fin 4 → R) where
  toFun A | 0 => A 0 0 | 1 => A 0 1 | 2 => A 1 0 | 3 => A 1 1
  invFun v := Matrix.of fun | 0, 0 => v 0 | 0, 1 => v 1 | 1, 0 => v 2 | 1, 1 => v 3
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl
  left_inv _ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv _ := by ext k; fin_cases k <;> rfl

theorem rowVecFinTwoEquiv_def (A : Matrix (Fin 2) (Fin 2) R) :
    rowVecFinTwoEquiv A = ![A 0 0, A 0 1, A 1 0, A 1 1] := by ext k; fin_cases k <;> rfl

@[simp, grind =] theorem rowVecFinTwoEquiv_apply_zero (A : Matrix (Fin 2) (Fin 2) R) :
    rowVecFinTwoEquiv A 0 = A 0 0 := by rfl

@[simp, grind =] theorem rowVecFinTwoEquiv_apply_one (A : Matrix (Fin 2) (Fin 2) R) :
    rowVecFinTwoEquiv A 1 = A 0 1 := by rfl

@[simp, grind =] theorem rowVecFinTwoEquiv_apply_two (A : Matrix (Fin 2) (Fin 2) R) :
    rowVecFinTwoEquiv A 2 = A 1 0 := by rfl

@[simp, grind =] theorem rowVecFinTwoEquiv_apply_three (A : Matrix (Fin 2) (Fin 2) R) :
    rowVecFinTwoEquiv A 3 = A 1 1 := by rfl

theorem rowVecFinTwoEquiv_symm_eq (v : Fin 4 → R) :
    rowVecFinTwoEquiv.symm v = Matrix.of fun
      | 0, 0 => v 0 | 0, 1 => v 1 | 1, 0 => v 2 | 1, 1 => v 3 := by rfl

end RowVectorization

section RowVectorizationDiagonal

/-- Under `rowVecFinTwoEquiv`, `adCommutator (diagonal d)` is represented on `Fin 4 → R` by
`diagonal ![0, d 0 - d 1, d 1 - d 0, 0]`. -/
theorem rowVecFinTwoEquiv_conj_adCommutator_diagonal {R : Type*} [CommRing R] (d : Fin 2 → R) :
    (rowVecFinTwoEquiv (R := R)).toLinearMap.comp
        ((adCommutator (diagonal d)).comp (rowVecFinTwoEquiv (R := R)).symm.toLinearMap) =
      Matrix.toLin' (diagonal ![0, d 0 - d 1, d 1 - d 0, 0]) := by
  refine LinearMap.ext fun v ↦ ?_
  ext k; fin_cases k <;>
    (simp [adCommutator_apply, rowVecFinTwoEquiv_symm_eq, Matrix.mulVec_diagonal, diagonal_mul,
      mul_diagonal]; ring)

/-- Under `rowVecFinTwoEquiv`, `adSpectralLinearMap f (diagonal d)` is represented on `Fin 4 → ℝ`
by `diagonal ![f 0, f (d 0 - d 1), f (d 1 - d 0), f 0]`. -/
theorem rowVecFinTwoEquiv_conj_adSpectralLinearMap_diagonal (f : ℝ → ℝ) (d : Fin 2 → ℝ) :
    (rowVecFinTwoEquiv (R := ℝ)).toLinearMap.comp
        ((adSpectralLinearMap f (diagonal d)).comp (rowVecFinTwoEquiv (R := ℝ)).symm.toLinearMap) =
      Matrix.toLin' (diagonal ![f 0, f (d 0 - d 1), f (d 1 - d 0), f 0]) := by
  refine LinearMap.ext fun v ↦ ?_
  ext k; fin_cases k <;>
    simp [adSpectralLinearMap_apply, adSpectralMap_diagonal_apply, rowVecFinTwoEquiv_symm_eq,
      Matrix.mulVec_diagonal]

end RowVectorizationDiagonal

/-! ### Non-Vacuity and Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness that `adCommutator` is nontrivial on non-commuting matrices. -/
theorem exists_adCommutator_ne_zero_fin_two :
    ∃ L X : Matrix (Fin 2) (Fin 2) ℝ, L.IsSymm ∧ adCommutator L X ≠ 0 := by
  refine ⟨diagonal ![1, 0], Matrix.of fun | 0, 1 => 1 | _, _ => 0, isSymm_diagonal _, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [adCommutator_apply, diagonal_mul, mul_diagonal] at h01

/-- Concrete `Fin 2` witness for `adCommutator` vanishing on commuting diagonal matrices. -/
theorem adCommutator_diagonal_diagonal_fin_two (d₁ d₂ : Fin 2 → ℝ) :
    adCommutator (diagonal d₁) (diagonal d₂) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adCommutator_apply, mul_comm]

/-- Explicit `Fin 2` evaluation witness for `adSpectralMap` at a diagonal matrix. -/
theorem adSpectralMap_diagonal_fin_two (f : ℝ → ℝ) (d : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    adSpectralMap f (diagonal d) X = Matrix.of fun
      | 0, 0 => f 0 * X 0 0 | 0, 1 => f (d 0 - d 1) * X 0 1
      | 1, 0 => f (d 1 - d 0) * X 1 0 | 1, 1 => f 0 * X 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adSpectralMap_diagonal_apply]

end Witnesses

end Matrix
