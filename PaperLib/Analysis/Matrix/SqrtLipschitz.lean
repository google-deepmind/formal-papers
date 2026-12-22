module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Holder.GradientInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
import TauCeti.Analysis.InnerProductSpace.Sylvester.Integral
import TauCeti.Analysis.InnerProductSpace.Sylvester.Pairwise
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Stroock–Varadhan Lipschitz Regularity of the Matrix Square Root

This module proves the Stroock–Varadhan Lipschitz regularity theorem for the principal positive
square root `CFC.sqrt` of a $C^2$ symmetric positive-semidefinite operator or matrix field with
uniformly bounded second Fréchet derivative, even when the rank degenerates:

* On any real normed space $E$ and finite-dimensional real inner product space $H$ of dimension
  $n = \dim_{\mathbb{R}} H$, if $T : E \to (H \toL[\mathbb{R}] H)$ is $C^2$, satisfies $0 \le T(x)$
  everywhere, and obeys $\|D^2 T(y)\| \le M$ for all $y \in E$, then
  $$\|\mathrm{CFC.sqrt}(T(y)) - \mathrm{CFC.sqrt}(T(x))\| \le n \sqrt{M}\,\|y - x\|.$$
* The proof combines Krylov's pointwise gradient interpolation inequality
  (`ContDiff.norm_fderiv_sq_le_two_mul`) on quadratic forms $y \mapsto \langle T(y) v, v \rangle$
  with polarization in an orthonormal eigenbasis of $T(x)$, differentiation of the regularized
  square root $B_\varepsilon(t) = \mathrm{CFC.sqrt}(T(x + t(y - x)) + \varepsilon I)$ via the
  Sylvester coercivity bound (`ContinuousLinearMap.add_mul_norm_le_norm_comp_add_comp`), the mean
  value theorem, and the limit $\varepsilon \to 0^+$.
* Transporting via the isometric `*-algebra` equivalence `Matrix.toEuclideanCLM` yields the matrix
  version for $A : E \to \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$ equipped with the Euclidean
  spectral operator norm (`Matrix.Norms.L2Operator`).
* Non-vacuity and sharpness witnesses on $2 \times 2$ real matrices exhibit both a degenerate
  rank-dropping $C^2$ field $x \mapsto x^2 I_2$ and a $C^1$ positive-semidefinite field
  $x \mapsto |x|^{3/2} I_2$ whose square root fails to be globally Lipschitz.

## Main declarations

* `ContinuousLinearMap.inner_fderiv_sq_le_two_mul`: quadratic-form derivative interpolation for
  `⟪(fderiv ℝ T x w) v, v⟫_ℝ ^ 2`.
* `ContinuousLinearMap.abs_inner_fderiv_eigenvectorBasis_le`: eigenbasis matrix-coefficient bound
  `|⟪(fderiv ℝ T x w) (b j), b i⟫_ℝ| ≤ √M * ‖w‖ * (√(λ i) + √(λ j))`.
* `ContinuousLinearMap.norm_cfcSqrt_sub_le_of_contDiff_two`: operator-level Stroock–Varadhan
  Lipschitz bound `‖CFC.sqrt (T y) - CFC.sqrt (T x)‖ ≤ finrank ℝ H * √M * ‖y - x‖`.
* `ContinuousLinearMap.lipschitzWith_cfcSqrt_of_contDiff_two`,
  `ContinuousLinearMap.lipschitzWith_cfcSqrt_of_contDiff_two_ciSup`: bundled `LipschitzWith`
  statements on finite-dimensional real inner product spaces.
* `Matrix.toEuclideanCLM_cfcSqrt`: compatibility of `CFC.sqrt` with `Matrix.toEuclideanCLM`.
* `Matrix.norm_cfcSqrt_sub_le_of_contDiff_two`, `Matrix.lipschitzWith_cfcSqrt_of_contDiff_two`,
  `Matrix.lipschitzWith_cfcSqrt_of_contDiff_two_ciSup`: matrix-level Stroock–Varadhan theorem
  in the Euclidean spectral operator norm.
* `Matrix.cfcSqrt_smul_one`, `Matrix.exists_rankDrop_contDiff_two_cfcSqrt_lipschitz_finTwo`,
  `Matrix.not_lipschitzWith_cfcSqrt_abs_mul_sqrt_abs_finTwo`: non-vacuity and $C^1$ sharpness
  witnesses on `Matrix (Fin 2) (Fin 2) ℝ`.
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Operator-Level Stroock–Varadhan Theorem on Real Inner Product Spaces -/

namespace ContinuousLinearMap

section Helpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic-form evaluation functional `S ↦ ⟪S v, v⟫_ℝ` as a continuous linear map. -/
private def quadFormCLM (v : H) : (H →L[ℝ] H) →L[ℝ] ℝ :=
  (innerSL ℝ v).comp (apply ℝ H v)

private lemma quadFormCLM_apply (v : H) (S : H →L[ℝ] H) :
    quadFormCLM v S = ⟪S v, v⟫_ℝ := by
  simp [quadFormCLM, real_inner_comm]

private lemma norm_quadFormCLM_le (v : H) : ‖quadFormCLM v‖ ≤ ‖v‖ ^ 2 := by
  refine opNorm_le_bound _ (sq_nonneg ‖v‖) fun S ↦ ?_
  rw [quadFormCLM_apply, Real.norm_eq_abs]
  calc |⟪S v, v⟫_ℝ|
      ≤ ‖S v‖ * ‖v‖ := abs_real_inner_le_norm (S v) v
    _ ≤ (‖S‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (S.le_opNorm v) (norm_nonneg v)
    _ = ‖v‖ ^ 2 * ‖S‖ := by ring

private lemma opNorm_compL_le {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) :
    ‖compL ℝ E F G L‖ ≤ ‖L‖ :=
  opNorm_le_bound _ (norm_nonneg L) fun A ↦ by
    simpa [compL_apply] using L.opNorm_comp_le A

/-- Operator norm bound from uniform entrywise bounds in an orthonormal basis, via Parseval's
identity and Cauchy–Schwarz. -/
private lemma opNorm_le_card_mul_of_abs_inner_le {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ H) {X : H →L[ℝ] H} {C : ℝ} (hC : 0 ≤ C)
    (hX : ∀ i j, |⟪b i, X (b j)⟫_ℝ| ≤ C) :
    ‖X‖ ≤ (n : ℝ) * C := by
  refine opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hsq : ‖X u‖ ^ 2 ≤ ((n : ℝ) * C * ‖u‖) ^ 2 := by
    have hparseval : ‖X u‖ ^ 2 = ∑ i : Fin n, ⟪b i, X u⟫_ℝ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right (X u)).symm
    have hparseval_u : ∑ j : Fin n, ⟪b j, u⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right u
    rw [hparseval]
    have hrow (i : Fin n) : ⟪b i, X u⟫_ℝ ^ 2 ≤ (n : ℝ) * C ^ 2 * ‖u‖ ^ 2 := by
      have hexp :
          ⟪b i, X u⟫_ℝ = ∑ j : Fin n, ⟪b i, X (b j)⟫_ℝ * ⟪b j, u⟫_ℝ := by
        conv_lhs => rw [← b.sum_repr' u]
        simp only [map_sum, map_smul, inner_sum, inner_smul_right, mul_comm]
      rw [hexp]
      calc (∑ j : Fin n, ⟪b i, X (b j)⟫_ℝ * ⟪b j, u⟫_ℝ) ^ 2
          ≤ (∑ j : Fin n, ⟪b i, X (b j)⟫_ℝ ^ 2) * (∑ j : Fin n, ⟪b j, u⟫_ℝ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ ≤ (∑ _j : Fin n, C ^ 2) * ‖u‖ ^ 2 := by
            rw [hparseval_u]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖u‖)
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hle : |⟪b i, X (b j)⟫_ℝ| ≤ C := hX i j
            rw [← sq_abs (⟪b i, X (b j)⟫_ℝ)]
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = (n : ℝ) * C ^ 2 * ‖u‖ ^ 2 := by simp
    calc ∑ i : Fin n, ⟪b i, X u⟫_ℝ ^ 2
        ≤ ∑ _i : Fin n, (n : ℝ) * C ^ 2 * ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ((n : ℝ) * C * ‖u‖) ^ 2 := by simp; ring
  have hnonneg : 0 ≤ (n : ℝ) * C * ‖u‖ := by positivity
  nlinarith [norm_nonneg (X u)]

section Complete

variable [CompleteSpace H]

/-- The directional derivative of a differentiable family of self-adjoint operators is
self-adjoint. -/
private lemma isSelfAdjoint_fderiv_apply {T : E → (H →L[ℝ] H)}
    (hT_diff : Differentiable ℝ T) (hT_sa : ∀ x, IsSelfAdjoint (T x)) (x w : E) :
    IsSelfAdjoint (fderiv ℝ T x w) := by
  let adj : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : adj ∘ T = T := by
    ext y v
    exact congrArg (fun S : H →L[ℝ] H ↦ S v) (hT_sa y).adjoint_eq
  have hfd : fderiv ℝ T x = adj.comp (fderiv ℝ T x) := by
    calc fderiv ℝ T x
        = fderiv ℝ (adj ∘ T) x := by rw [hcomp]
      _ = adj.comp (fderiv ℝ T x) :=
          (adj.hasFDerivAt.comp x (hT_diff x).hasFDerivAt).fderiv
  have hval : (fderiv ℝ T x w).adjoint = fderiv ℝ T x w := by
    have := DFunLike.congr_fun hfd w
    simpa [adj] using this.symm
  exact isSelfAdjoint_iff'.mpr hval

private lemma nonneg_smul_one_real {c : ℝ} (hc : 0 ≤ c) :
    (0 : H →L[ℝ] H) ≤ c • (1 : H →L[ℝ] H) := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [IsSelfAdjoint, star_smul, star_one, star_trivial]
  · simp only [reApplyInnerSelf_apply, RCLike.re_to_real, smul_apply, one_apply_eq_self,
      inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    exact mul_nonneg hc (sq_nonneg ‖v‖)

end Complete

/-- **Pointwise quadratic-form derivative interpolation.** If `T : E → (H →L[ℝ] H)` is `C^2`
with `0 ≤ T x` everywhere and `‖fderiv ℝ (fderiv ℝ T) y‖ ≤ M` for all `y : E`, then
`⟪(fderiv ℝ T x w) v, v⟫_ℝ ^ 2 ≤ 2 * M * ‖w‖ ^ 2 * ‖v‖ ^ 2 * ⟪T x v, v⟫_ℝ`
for all `x, w : E` and `v : H`. -/
theorem inner_fderiv_sq_le_two_mul {T : E → (H →L[ℝ] H)} (hT : ContDiff ℝ 2 T)
    (hT_nonneg : ∀ x, 0 ≤ T x) {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ T) y‖ ≤ M)
    (x w : E) (v : H) :
    ⟪(fderiv ℝ T x w) v, v⟫_ℝ ^ 2 ≤
      2 * M * ‖w‖ ^ 2 * ‖v‖ ^ 2 * ⟪T x v, v⟫_ℝ := by
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hT_diff : Differentiable ℝ T := hT.differentiable (by decide)
  have hdT_diff : Differentiable ℝ (fderiv ℝ T) :=
    (hT.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  let Q : (H →L[ℝ] H) →L[ℝ] ℝ := quadFormCLM v
  let u : E → ℝ := Q ∘ T
  have hu : ContDiff ℝ 2 u := Q.contDiff.comp hT
  have hu_nonneg : ∀ y, 0 ≤ u y := fun y ↦ by
    have hy : 0 ≤ (T y).reApplyInnerSelf v := (nonneg_iff_isPositive.mp (hT_nonneg y)).2 v
    change 0 ≤ ⟪T y v, v⟫_ℝ at hy
    simpa only [u, Function.comp_apply, Q, quadFormCLM_apply] using hy
  have hdu : fderiv ℝ u = (compL ℝ E (H →L[ℝ] H) ℝ Q) ∘ fderiv ℝ T := by
    ext y z
    have h1 : fderiv ℝ u y = Q.comp (fderiv ℝ T y) :=
      (Q.hasFDerivAt.comp y (hT_diff y).hasFDerivAt).fderiv
    simp [h1]
  have hd2u : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M * ‖v‖ ^ 2 := fun y ↦ by
    rw [hdu]
    have hcomp : fderiv ℝ ((compL ℝ E (H →L[ℝ] H) ℝ Q) ∘ fderiv ℝ T) y =
        (compL ℝ E (H →L[ℝ] H) ℝ Q).comp (fderiv ℝ (fderiv ℝ T) y) :=
      ((compL ℝ E (H →L[ℝ] H) ℝ Q).hasFDerivAt.comp y (hdT_diff y).hasFDerivAt).fderiv
    rw [hcomp]
    calc ‖(compL ℝ E (H →L[ℝ] H) ℝ Q).comp (fderiv ℝ (fderiv ℝ T) y)‖
        ≤ ‖compL ℝ E (H →L[ℝ] H) ℝ Q‖ * ‖fderiv ℝ (fderiv ℝ T) y‖ :=
          opNorm_comp_le _ _
      _ ≤ ‖Q‖ * M := mul_le_mul (opNorm_compL_le Q) (hM y) (norm_nonneg _) (norm_nonneg Q)
      _ ≤ ‖v‖ ^ 2 * M := mul_le_mul_of_nonneg_right (norm_quadFormCLM_le v) hM_nonneg
      _ = M * ‖v‖ ^ 2 := mul_comm _ _
  have hgrad := hu.norm_fderiv_sq_le_two_mul hu_nonneg hd2u x
  have heval : fderiv ℝ u x w = ⟪(fderiv ℝ T x w) v, v⟫_ℝ := by
    have h1 : fderiv ℝ u x = Q.comp (fderiv ℝ T x) :=
      (Q.hasFDerivAt.comp x (hT_diff x).hasFDerivAt).fderiv
    simp [h1, Q, quadFormCLM_apply]
  have hle : |⟪(fderiv ℝ T x w) v, v⟫_ℝ| ≤ ‖fderiv ℝ u x‖ * ‖w‖ := by
    rw [← heval, ← Real.norm_eq_abs]
    exact (fderiv ℝ u x).le_opNorm w
  have hsq1 : ⟪(fderiv ℝ T x w) v, v⟫_ℝ ^ 2 ≤ ‖fderiv ℝ u x‖ ^ 2 * ‖w‖ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hle
    nlinarith [sq_abs (⟪(fderiv ℝ T x w) v, v⟫_ℝ)]
  have hsq2 :
      ‖fderiv ℝ u x‖ ^ 2 * ‖w‖ ^ 2 ≤ 2 * u x * (M * ‖v‖ ^ 2) * ‖w‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hgrad (sq_nonneg ‖w‖)
  have hux : u x = ⟪T x v, v⟫_ℝ := quadFormCLM_apply v (T x)
  rw [hux] at hsq2
  linarith

end Helpers

section OperatorLevel

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Eigenbasis derivative coefficient bound.** Under the hypotheses of
`inner_fderiv_sq_le_two_mul`, in an orthonormal eigenbasis `(b_i)` of `T x` with eigenvalues
`(λ_i)`, every matrix entry of the directional derivative `fderiv ℝ T x w` satisfies
`|⟪(fderiv ℝ T x w) (b j), b i⟫_ℝ| ≤ √M * ‖w‖ * (√(λ i) + √(λ j))`. -/
theorem abs_inner_fderiv_eigenvectorBasis_le {T : E → (H →L[ℝ] H)} (hT : ContDiff ℝ 2 T)
    (hT_nonneg : ∀ x, 0 ≤ T x) {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ T) y‖ ≤ M)
    (x w : E) {n : ℕ} (hn : Module.finrank ℝ H = n) (i j : Fin n) :
    let hsym := (nonneg_iff_isPositive.mp (hT_nonneg x)).isSelfAdjoint.isSymmetric
    |⟪(fderiv ℝ T x w) (hsym.eigenvectorBasis hn j), hsym.eigenvectorBasis hn i⟫_ℝ| ≤
      Real.sqrt M * ‖w‖ *
        (Real.sqrt (hsym.eigenvalues hn i) + Real.sqrt (hsym.eigenvalues hn j)) := by
  intro hsym
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hT_diff : Differentiable ℝ T := hT.differentiable (by decide)
  have hD_sa : IsSelfAdjoint (fderiv ℝ T x w) :=
    isSelfAdjoint_fderiv_apply hT_diff
      (fun y ↦ (nonneg_iff_isPositive.mp (hT_nonneg y)).isSelfAdjoint) x w
  set b := hsym.eigenvectorBasis hn
  set lam := hsym.eigenvalues hn
  set D := fderiv ℝ T x w
  have hlam_nonneg (k : Fin n) : 0 ≤ lam k := by
    have hk : 0 ≤ (T x).reApplyInnerSelf (b k) := (nonneg_iff_isPositive.mp (hT_nonneg x)).2 (b k)
    change 0 ≤ ⟪T x (b k), b k⟫_ℝ at hk
    have heig : T x (b k) = lam k • b k := hsym.apply_eigenvectorBasis hn k
    rw [heig, inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one k] at hk
    simpa using hk
  have hD_sym (u v : H) : ⟪D u, v⟫_ℝ = ⟪D v, u⟫_ℝ := by
    rw [hD_sa.isSymmetric.apply_clm, real_inner_comm]
  by_cases hij : i = j
  · subst hij
    have hq := inner_fderiv_sq_le_two_mul hT hT_nonneg hM x w (b i)
    have hbi : T x (b i) = lam i • b i := hsym.apply_eigenvectorBasis hn i
    rw [hbi, inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i] at hq
    simp only [one_pow, mul_one, conj_trivial] at hq
    have hbound_sq : ⟪D (b i), b i⟫_ℝ ^ 2 ≤
        (Real.sqrt M * ‖w‖ * (Real.sqrt (lam i) + Real.sqrt (lam i))) ^ 2 := by
      have h1 : (Real.sqrt M * ‖w‖ * (Real.sqrt (lam i) + Real.sqrt (lam i))) ^ 2 =
          4 * M * ‖w‖ ^ 2 * lam i := by
        have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_nonneg
        have hsql : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt (hlam_nonneg i)
        ring_nf
        rw [hsqM, hsql]
        ring
      rw [h1]
      have hprod : 0 ≤ M * ‖w‖ ^ 2 * lam i :=
        mul_nonneg (mul_nonneg hM_nonneg (sq_nonneg ‖w‖)) (hlam_nonneg i)
      linarith
    have hnonneg : 0 ≤ Real.sqrt M * ‖w‖ * (Real.sqrt (lam i) + Real.sqrt (lam i)) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg w))
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    nlinarith [sq_abs (⟪D (b i), b i⟫_ℝ), abs_nonneg (⟪D (b i), b i⟫_ℝ)]
  · have horth : ⟪b i, b j⟫_ℝ = 0 := b.orthonormal.2 hij
    have horth' : ⟪b j, b i⟫_ℝ = 0 := by rw [real_inner_comm, horth]
    have hnorm_add : ‖b i + b j‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j, horth]
      norm_num
    have hnorm_sub : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j, horth]
      norm_num
    have hT_add : ⟪T x (b i + b j), b i + b j⟫_ℝ = lam i + lam j := by
      have hi : T x (b i) = lam i • b i := hsym.apply_eigenvectorBasis hn i
      have hj : T x (b j) = lam j • b j := hsym.apply_eigenvectorBasis hn j
      rw [map_add, hi, hj, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j,
        horth, horth']
      simp
    have hT_sub : ⟪T x (b i - b j), b i - b j⟫_ℝ = lam i + lam j := by
      have hi : T x (b i) = lam i • b i := hsym.apply_eigenvectorBasis hn i
      have hj : T x (b j) = lam j • b j := hsym.apply_eigenvectorBasis hn j
      rw [map_sub, hi, hj, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j,
        horth, horth']
      simp
    have hD_add : ⟪D (b i + b j), b i + b j⟫_ℝ =
        ⟪D (b i), b i⟫_ℝ + ⟪D (b j), b j⟫_ℝ + 2 * ⟪D (b j), b i⟫_ℝ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hD_sym (b i) (b j)]
      ring
    have hD_sub : ⟪D (b i - b j), b i - b j⟫_ℝ =
        ⟪D (b i), b i⟫_ℝ + ⟪D (b j), b j⟫_ℝ - 2 * ⟪D (b j), b i⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hD_sym (b i) (b j)]
      ring
    have hq_add := inner_fderiv_sq_le_two_mul hT hT_nonneg hM x w (b i + b j)
    have hq_sub := inner_fderiv_sq_le_two_mul hT hT_nonneg hM x w (b i - b j)
    rw [hnorm_add, hT_add, hD_add] at hq_add
    rw [hnorm_sub, hT_sub, hD_sub] at hq_sub
    set R := 2 * Real.sqrt M * ‖w‖ * Real.sqrt (lam i + lam j)
    have hR_nonneg : 0 ≤ R := by positivity
    have hR_sq : R ^ 2 = 2 * M * ‖w‖ ^ 2 * 2 * (lam i + lam j) := by
      have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM_nonneg
      have hsql : Real.sqrt (lam i + lam j) ^ 2 = lam i + lam j :=
        Real.sq_sqrt (add_nonneg (hlam_nonneg i) (hlam_nonneg j))
      dsimp only [R]
      ring_nf
      rw [hsqM, hsql]
      ring
    have habs_add :
        |⟪D (b i), b i⟫_ℝ + ⟪D (b j), b j⟫_ℝ + 2 * ⟪D (b j), b i⟫_ℝ| ≤ R := by
      nlinarith [
        sq_abs (⟪D (b i), b i⟫_ℝ + ⟪D (b j), b j⟫_ℝ + 2 * ⟪D (b j), b i⟫_ℝ),
        abs_nonneg (⟪D (b i), b i⟫_ℝ + ⟪D (b j), b j⟫_ℝ + 2 * ⟪D (b j), b i⟫_ℝ)]
    have habs_sub :
        |⟪D (b i), b i⟫_ℝ + ⟪D (b j), b j⟫_ℝ - 2 * ⟪D (b j), b i⟫_ℝ| ≤ R := by
      nlinarith [
        sq_abs (⟪D (b i), b i⟫_ℝ + ⟪D (b j), b j⟫_ℝ - 2 * ⟪D (b j), b i⟫_ℝ),
        abs_nonneg (⟪D (b i), b i⟫_ℝ + ⟪D (b j), b j⟫_ℝ - 2 * ⟪D (b j), b i⟫_ℝ)]
    have h4 : 4 * |⟪D (b j), b i⟫_ℝ| ≤ 2 * R := by
      have hid : 4 * ⟪D (b j), b i⟫_ℝ =
          (⟪D (b i), b i⟫_ℝ + ⟪D (b j), b j⟫_ℝ + 2 * ⟪D (b j), b i⟫_ℝ) -
          (⟪D (b i), b i⟫_ℝ + ⟪D (b j), b j⟫_ℝ - 2 * ⟪D (b j), b i⟫_ℝ) := by ring
      calc 4 * |⟪D (b j), b i⟫_ℝ|
          = |4 * ⟪D (b j), b i⟫_ℝ| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ |⟪D (b i), b i⟫_ℝ + ⟪D (b j), b j⟫_ℝ + 2 * ⟪D (b j), b i⟫_ℝ| +
            |⟪D (b i), b i⟫_ℝ + ⟪D (b j), b j⟫_ℝ - 2 * ⟪D (b j), b i⟫_ℝ| := by
            rw [hid]; exact abs_sub _ _
        _ ≤ R + R := add_le_add habs_add habs_sub
        _ = 2 * R := by ring
    have hsqrt_add : Real.sqrt (lam i + lam j) ≤ Real.sqrt (lam i) + Real.sqrt (lam j) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hprod : 0 ≤ Real.sqrt (lam i) * Real.sqrt (lam j) := by positivity
      nlinarith [Real.sq_sqrt (hlam_nonneg i), Real.sq_sqrt (hlam_nonneg j)]
    calc |⟪D (b j), b i⟫_ℝ|
        ≤ Real.sqrt M * ‖w‖ * Real.sqrt (lam i + lam j) := by dsimp only [R] at h4; linarith
      _ ≤ Real.sqrt M * ‖w‖ * (Real.sqrt (lam i) + Real.sqrt (lam j)) :=
          mul_le_mul_of_nonneg_left hsqrt_add (by positivity)

/-- Regularized segment bound: for `ε > 0`, the shifted square root
`t ↦ CFC.sqrt (T (x + t • (y - x)) + ε • 1)` satisfies the uniform Lipschitz bound
on `[0, 1]`. -/
private lemma norm_cfcSqrt_add_smul_sub_le {T : E → (H →L[ℝ] H)} (hT : ContDiff ℝ 2 T)
    (hT_nonneg : ∀ x, 0 ≤ T x) {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ T) y‖ ≤ M)
    (x y : E) {ε : ℝ} (hε : 0 < ε) :
    ‖CFC.sqrt (T y + ε • (1 : H →L[ℝ] H)) -
        CFC.sqrt (T x + ε • (1 : H →L[ℝ] H))‖ ≤
      (Module.finrank ℝ H : ℝ) * Real.sqrt M * ‖y - x‖ := by
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hT_diff : Differentiable ℝ T := hT.differentiable (by decide)
  set n := Module.finrank ℝ H
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let S : ℝ → (H →L[ℝ] H) := fun t ↦ T (γ t) + ε • (1 : H →L[ℝ] H)
  let B : ℝ → (H →L[ℝ] H) := fun t ↦ CFC.sqrt (S t)
  have hS_ge (t : ℝ) : ε • (1 : H →L[ℝ] H) ≤ S t := by
    have hle : (ε • (1 : H →L[ℝ] H)) ≤ ε • (1 : H →L[ℝ] H) := le_rfl
    simpa only [zero_add] using add_le_add (hT_nonneg (γ t)) hle
  have hS_nonneg (t : ℝ) : 0 ≤ S t := (nonneg_smul_one_real hε.le).trans (hS_ge t)
  have hS_deriv (t : ℝ) : HasDerivAt S (fderiv ℝ T (γ t) (y - x)) t := by
    have hγ : HasDerivAt γ (y - x) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) ((1 : ℝ) • (y - x)) t :=
        ((hasDerivAt_id t).smul_const (y - x)).const_add x
      simpa only [one_smul] using h1
    exact ((hT_diff (γ t)).hasFDerivAt.comp_hasDerivAt t hγ).add_const
      (ε • (1 : H →L[ℝ] H))
  have hB_cont (t : ℝ) : ContinuousAt B t :=
    tendsto_cfcSqrt_of_tendsto (Eventually.of_forall hS_nonneg) (hS_deriv t).continuousAt
  have hB_coerc (t : ℝ) (v : H) : Real.sqrt ε * ‖v‖ ^ 2 ≤ RCLike.re ⟪B t v, v⟫_ℝ :=
    (lowerFormBoundOn_iff _ ⊤ _).mp
      ((smul_one_le_iff_lowerFormBoundOn (CFC.sqrt_nonneg (S t)).isSelfAdjoint).mp
        (sqrt_smul_one_le_cfcSqrt (hS_ge t))) v Submodule.mem_top
  have hB_deriv (t : ℝ) :
      ∃ X : H →L[ℝ] H,
        HasDerivAt B X t ∧ ‖X‖ ≤ (n : ℝ) * Real.sqrt M * ‖y - x‖ := by
    let hsym := (nonneg_iff_isPositive.mp (hT_nonneg (γ t))).isSelfAdjoint.isSymmetric
    let b : OrthonormalBasis (Fin n) ℝ H := hsym.eigenvectorBasis rfl
    let lam : Fin n → ℝ := hsym.eigenvalues rfl
    let mu : Fin n → ℝ := fun i ↦ Real.sqrt (lam i + ε)
    let D : H →L[ℝ] H := fderiv ℝ T (γ t) (y - x)
    have hlam_nonneg (i : Fin n) : 0 ≤ lam i := by
      have hi : 0 ≤ (T (γ t)).reApplyInnerSelf (b i) :=
        (nonneg_iff_isPositive.mp (hT_nonneg (γ t))).2 (b i)
      change 0 ≤ ⟪T (γ t) (b i), b i⟫_ℝ at hi
      have heig : T (γ t) (b i) = lam i • b i := hsym.apply_eigenvectorBasis rfl i
      rw [heig, inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i] at hi
      simpa using hi
    have hmu_pos (i : Fin n) : 0 < mu i := Real.sqrt_pos.mpr (by linarith [hlam_nonneg i])
    have hB_eig (i : Fin n) : B t (b i) = mu i • b i := by
      have hS_eig : S t (b i) = (lam i + ε) • b i := by
        simp only [S, add_apply, smul_apply, one_apply_eq_self, add_smul]
        exact congrArg (· + ε • b i) (hsym.apply_eigenvectorBasis rfl i)
      exact cfcSqrt_apply_of_apply_eq_smul (hS_nonneg t) hS_eig
    let X : H →L[ℝ] H :=
      ∑ i : Fin n, ∑ j : Fin n,
        ((mu i + mu j)⁻¹ * ⟪b i, D (b j)⟫_ℝ) • InnerProductSpace.rankOne ℝ (b i) (b j)
    have hlyap : B t ∘L X + X ∘L B t = D := by
      conv_rhs => rw [← b.sum_inner_smul_rankOne b D]
      have hcomp_left : B t ∘L X =
          ∑ i : Fin n, ∑ j : Fin n,
            ((mu i + mu j)⁻¹ * ⟪b i, D (b j)⟫_ℝ * mu i) •
              InnerProductSpace.rankOne ℝ (b i) (b j) := by
        simp only [X, comp_finsetSum, comp_smul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [InnerProductSpace.comp_rankOne, hB_eig i]
        ext v
        simp only [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
        congr 1
        ring
      have hcomp_right : X ∘L B t =
          ∑ i : Fin n, ∑ j : Fin n,
            ((mu i + mu j)⁻¹ * ⟪b i, D (b j)⟫_ℝ * mu j) •
              InnerProductSpace.rankOne ℝ (b i) (b j) := by
        simp only [X, finsetSum_comp, smul_comp]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hB_sa : IsSelfAdjoint (B t) := (CFC.sqrt_nonneg (S t)).isSelfAdjoint
        ext v
        have hinner : ⟪b j, B t v⟫_ℝ = mu j * ⟪b j, v⟫_ℝ := by
          rw [← hB_sa.isSymmetric.apply_clm (b j) v, hB_eig j, inner_smul_left, conj_trivial]
        simp only [comp_apply, smul_apply, InnerProductSpace.rankOne_apply, hinner, smul_smul]
        congr 1
        ring
      rw [hcomp_left, hcomp_right, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul]
      congr 1
      have hne : mu i + mu j ≠ 0 := (add_pos (hmu_pos i) (hmu_pos j)).ne'
      field_simp [hne]
    have hX_entry (i j : Fin n) : |⟪b i, X (b j)⟫_ℝ| ≤ Real.sqrt M * ‖y - x‖ := by
      have hcoef : ⟪b i, X (b j)⟫_ℝ = (mu i + mu j)⁻¹ * ⟪b i, D (b j)⟫_ℝ := by
        simp only [X, sum_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_sum,
          inner_smul_right]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [b.orthonormal.norm_eq_one]
          · intro k _ hkj
            simp [b.orthonormal.2 hkj]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        · intro k _ hki
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          simp [b.orthonormal.2 hki.symm]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hcoef, abs_mul, abs_inv, abs_of_pos (add_pos (hmu_pos i) (hmu_pos j)), inv_mul_eq_div,
        div_le_iff₀ (add_pos (hmu_pos i) (hmu_pos j))]
      have hstep1 :=
        abs_inner_fderiv_eigenvectorBasis_le hT hT_nonneg hM (γ t) (y - x) rfl i j
      have hstep2 : |⟪b i, D (b j)⟫_ℝ| ≤
          Real.sqrt M * ‖y - x‖ * (Real.sqrt (lam i) + Real.sqrt (lam j)) := by
        simpa only [D, b, lam, hsym, real_inner_comm (b i)] using hstep1
      have hmono : Real.sqrt (lam i) + Real.sqrt (lam j) ≤ mu i + mu j :=
        add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
      exact hstep2.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
    have hX_norm : ‖X‖ ≤ (n : ℝ) * Real.sqrt M * ‖y - x‖ := by
      simpa only [mul_assoc] using
        opNorm_le_card_mul_of_abs_inner_le b (by positivity) hX_entry
    have hX_deriv : HasDerivAt B X t := by
      rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
      let rhs : ℝ → (H →L[ℝ] H) :=
        fun h ↦ (h⁻¹ • (S (t + h) - S t) - D) - (B (t + h) - B t) ∘L X
      have hrhs_tendsto : Tendsto rhs (𝓝[≠] 0) (𝓝 0) := by
        have hS_slope :
            Tendsto (fun h : ℝ ↦ h⁻¹ • (S (t + h) - S t) - D) (𝓝[≠] 0) (𝓝 0) := by
          have hs := (hasDerivAt_iff_tendsto_slope_zero.mp (hS_deriv t)).sub_const D
          change Tendsto (fun h : ℝ ↦ h⁻¹ • (S (t + h) - S t) - D) (𝓝[≠] 0)
            (𝓝 (D - D)) at hs
          simpa only [sub_self] using hs
        have hB_lim :
            Tendsto (fun h : ℝ ↦ (B (t + h) - B t) ∘L X) (𝓝[≠] 0) (𝓝 0) := by
          have hadd : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) := by
            have hct : ContinuousAt (fun h : ℝ ↦ t + h) 0 :=
              (continuous_const.add continuous_id).continuousAt
            simpa only [add_zero] using hct.tendsto.mono_left nhdsWithin_le_nhds
          have hBsub : Tendsto (fun h : ℝ ↦ B (t + h) - B t) (𝓝[≠] 0) (𝓝 0) := by
            simpa only [Function.comp_def, sub_self] using
              ((hB_cont t).tendsto.comp hadd).sub_const (B t)
          have hcomp : Tendsto (fun h : ℝ ↦ (B (t + h) - B t) ∘L X) (𝓝[≠] 0)
              (𝓝 ((0 : H →L[ℝ] H) ∘L X)) :=
            (((compL ℝ H H H).flip X).continuous.tendsto 0).comp hBsub
          simpa only [zero_comp] using hcomp
        simpa only [sub_self] using hS_slope.sub hB_lim
      have hmaj : Tendsto (fun h : ℝ ↦ (2 * Real.sqrt ε)⁻¹ * ‖rhs h‖)
          (𝓝[≠] 0) (𝓝 0) := by
        simpa only [norm_zero, mul_zero] using hrhs_tendsto.norm.const_mul (2 * Real.sqrt ε)⁻¹
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
      refine Eventually.of_forall fun h ↦ ?_
      set Δ : H →L[ℝ] H := h⁻¹ • (B (t + h) - B t) - X
      have hsylv :
          (Real.sqrt ε + Real.sqrt ε) * ‖Δ‖ ≤ ‖B (t + h) ∘L Δ + Δ ∘L B t‖ :=
        add_mul_norm_le_norm_comp_add_comp (hB_coerc (t + h)) (hB_coerc t) Δ
      have hid : B (t + h) ∘L Δ + Δ ∘L B t = rhs h := by
        have hsq : B (t + h) ∘L (B (t + h) - B t) + (B (t + h) - B t) ∘L B t =
            S (t + h) - S t := by
          rw [comp_sub, sub_comp, cfcSqrt_comp_cfcSqrt (hS_nonneg (t + h)),
            cfcSqrt_comp_cfcSqrt (hS_nonneg t), sub_add_sub_cancel]
        have h1 : B (t + h) ∘L (h⁻¹ • (B (t + h) - B t)) +
            (h⁻¹ • (B (t + h) - B t)) ∘L B t = h⁻¹ • (S (t + h) - S t) := by
          rw [comp_smul, smul_comp, ← smul_add, hsq]
        have h2 : B (t + h) ∘L X + X ∘L B t = D + (B (t + h) - B t) ∘L X := by
          rw [sub_comp, ← hlyap]
          abel
        dsimp only [Δ, rhs]
        rw [comp_sub, sub_comp]
        calc (B (t + h) ∘L (h⁻¹ • (B (t + h) - B t)) - B (t + h) ∘L X) +
              ((h⁻¹ • (B (t + h) - B t)) ∘L B t - X ∘L B t)
            = (B (t + h) ∘L (h⁻¹ • (B (t + h) - B t)) +
                (h⁻¹ • (B (t + h) - B t)) ∘L B t) -
              (B (t + h) ∘L X + X ∘L B t) := by abel
          _ = h⁻¹ • (S (t + h) - S t) - (D + (B (t + h) - B t) ∘L X) := by rw [h1, h2]
          _ = (h⁻¹ • (S (t + h) - S t) - D) - (B (t + h) - B t) ∘L X := by abel
      rw [hid, ← two_mul] at hsylv
      have hpos : 0 < 2 * Real.sqrt ε := mul_pos (by norm_num) (Real.sqrt_pos.mpr hε)
      rwa [inv_mul_eq_div, le_div_iff₀' hpos]
    exact ⟨X, hX_deriv, hX_norm⟩
  choose f' hf'_deriv hf'_bound using hB_deriv
  have hmvt : ‖B 1 - B 0‖ ≤ (n : ℝ) * Real.sqrt M * ‖y - x‖ :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ ↦ (hf'_deriv t).hasDerivWithinAt) (fun t _ ↦ hf'_bound t)
  simpa [B, S, γ] using hmvt

/-- **Stroock–Varadhan square-root Lipschitz bound (operator level).**
Let `E` be a real normed space and `H` a finite-dimensional real inner product space. If
`T : E → (H →L[ℝ] H)` is `C^2`, everywhere positive semidefinite (`0 ≤ T x`), and satisfies
`‖fderiv ℝ (fderiv ℝ T) y‖ ≤ M` for all `y : E`, then for all `x, y : E`,
`‖CFC.sqrt (T y) - CFC.sqrt (T x)‖ ≤ Module.finrank ℝ H * √M * ‖y - x‖`. -/
theorem norm_cfcSqrt_sub_le_of_contDiff_two {T : E → (H →L[ℝ] H)} (hT : ContDiff ℝ 2 T)
    (hT_nonneg : ∀ x, 0 ≤ T x) {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ T) y‖ ≤ M)
    (x y : E) :
    ‖CFC.sqrt (T y) - CFC.sqrt (T x)‖ ≤
      (Module.finrank ℝ H : ℝ) * Real.sqrt M * ‖y - x‖ := by
  let seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hseq_pos (k : ℕ) : 0 < seq k := by positivity
  have hseq_lim : Tendsto seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_pt (z : E) :
      Tendsto (fun k ↦ CFC.sqrt (T z + seq k • (1 : H →L[ℝ] H))) atTop
        (𝓝 (CFC.sqrt (T z))) := by
    refine tendsto_cfcSqrt_of_tendsto ?_ ?_
    · exact Eventually.of_forall fun k ↦
        add_nonneg (hT_nonneg z) (nonneg_smul_one_real (hseq_pos k).le)
    · simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds.add (hseq_lim.smul_const (1 : H →L[ℝ] H)))
  have hlim_norm :
      Tendsto (fun k ↦
        ‖CFC.sqrt (T y + seq k • (1 : H →L[ℝ] H)) -
          CFC.sqrt (T x + seq k • (1 : H →L[ℝ] H))‖)
        atTop (𝓝 ‖CFC.sqrt (T y) - CFC.sqrt (T x)‖) :=
    ((hlim_pt y).sub (hlim_pt x)).norm
  exact le_of_tendsto hlim_norm
    (Eventually.of_forall fun k ↦ norm_cfcSqrt_add_smul_sub_le hT hT_nonneg hM x y (hseq_pos k))

/-- **Stroock–Varadhan square-root Lipschitz regularity (`LipschitzWith` form on
finite-dimensional real inner product spaces).** -/
theorem lipschitzWith_cfcSqrt_of_contDiff_two {T : E → (H →L[ℝ] H)} (hT : ContDiff ℝ 2 T)
    (hT_nonneg : ∀ x, 0 ≤ T x) {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ T) y‖ ≤ M) :
    LipschitzWith (Real.toNNReal ((Module.finrank ℝ H : ℝ) * Real.sqrt M))
      (fun x ↦ CFC.sqrt (T x)) := by
  refine LipschitzWith.of_dist_le_mul fun y x ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact norm_cfcSqrt_sub_le_of_contDiff_two hT hT_nonneg hM x y

/-- Supremum-seminorm version of `ContinuousLinearMap.lipschitzWith_cfcSqrt_of_contDiff_two`. -/
theorem lipschitzWith_cfcSqrt_of_contDiff_two_ciSup {T : E → (H →L[ℝ] H)}
    (hT : ContDiff ℝ 2 T) (hT_nonneg : ∀ x, 0 ≤ T x)
    (hbdd : BddAbove (range fun y ↦ ‖fderiv ℝ (fderiv ℝ T) y‖)) :
    LipschitzWith
      (Real.toNNReal
        ((Module.finrank ℝ H : ℝ) * Real.sqrt (⨆ y, ‖fderiv ℝ (fderiv ℝ T) y‖)))
      (fun x ↦ CFC.sqrt (T x)) :=
  lipschitzWith_cfcSqrt_of_contDiff_two hT hT_nonneg fun y ↦ le_ciSup hbdd y

end OperatorLevel

end ContinuousLinearMap

/-! ### Matrix-Level Stroock–Varadhan Theorem and Sharpness Witnesses -/

namespace Matrix

open scoped MatrixOrder Matrix.Norms.L2Operator

section MatrixLevel

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]

/-- `Matrix.toEuclideanCLM` preserves positive semidefiniteness as operator nonnegativity. -/
private lemma toEuclideanCLM_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ≤
      toEuclideanCLM (𝕜 := ℝ) A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun v ↦ ?_⟩
  · have htr : Aᵀ = A := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_toEuclideanCLM,
      conjTranspose_eq_transpose_of_trivial, htr]
  · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
    rw [real_inner_comm, inner_toEuclideanCLM]
    exact hA.dotProduct_mulVec_nonneg v.ofLp

/-- `Matrix.toEuclideanCLM` commutes with the continuous-functional-calculus square root
`CFC.sqrt` on positive-semidefinite real matrices. -/
theorem toEuclideanCLM_cfcSqrt {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) = CFC.sqrt (toEuclideanCLM (𝕜 := ℝ) A) := by
  have hsqrt_psd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hnonneg : (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) ≤
      toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) :=
    toEuclideanCLM_nonneg hsqrt_psd
  have hsq : toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) * toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) =
      toEuclideanCLM (𝕜 := ℝ) A := by
    rw [← map_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  exact (CFC.sqrt_unique hsq hnonneg).symm

/-- `Matrix.toEuclideanCLM` bundled as a continuous linear map for the `L2Operator` norm. -/
private def toEuclideanCLMCLM :
    Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) where
  toFun := toEuclideanCLM (𝕜 := ℝ)
  map_add' A B := map_add (toEuclideanCLM (𝕜 := ℝ)) A B
  map_smul' c A := map_smul (toEuclideanCLM (𝕜 := ℝ)) c A
  cont := continuous_toEuclideanCLM

/-- **Stroock–Varadhan square-root Lipschitz bound (matrix level).**
Let `E` be a real normed space and `ι` a finite index type, and equip `Matrix ι ι ℝ` with the
Euclidean spectral operator norm (`Matrix.Norms.L2Operator`). If `A : E → Matrix ι ι ℝ` is
`C^2`, everywhere positive semidefinite (`(A x).PosSemidef`), and satisfies
`‖fderiv ℝ (fderiv ℝ A) y‖ ≤ M` for all `y : E`, then for all `x, y : E`,
`‖CFC.sqrt (A y) - CFC.sqrt (A x)‖ ≤ Fintype.card ι * √M * ‖y - x‖`. -/
theorem norm_cfcSqrt_sub_le_of_contDiff_two {A : E → Matrix ι ι ℝ} (hA : ContDiff ℝ 2 A)
    (hA_psd : ∀ x, (A x).PosSemidef)
    {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ A) y‖ ≤ M) (x y : E) :
    ‖CFC.sqrt (A y) - CFC.sqrt (A x)‖ ≤
      (Fintype.card ι : ℝ) * Real.sqrt M * ‖y - x‖ := by
  let Φclm : Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    toEuclideanCLMCLM
  have hΦ_norm : ∀ B : Matrix ι ι ℝ, ‖Φclm B‖ = ‖B‖ := fun _ ↦ rfl
  let T : E → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) := Φclm ∘ A
  have hT : ContDiff ℝ 2 T := Φclm.contDiff.comp hA
  have hT_nonneg : ∀ z, 0 ≤ T z := fun z ↦ toEuclideanCLM_nonneg (hA_psd z)
  have hA_diff : Differentiable ℝ A := hA.differentiable (by decide)
  have hdA_diff : Differentiable ℝ (fderiv ℝ A) :=
    (hA.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  let L : (E →L[ℝ] Matrix ι ι ℝ) →L[ℝ]
      (E →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) :=
    ContinuousLinearMap.compL ℝ E (Matrix ι ι ℝ) _ Φclm
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [L, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      hΦ_norm, one_mul]
    exact f.le_opNorm v
  have hdT : fderiv ℝ T = L ∘ fderiv ℝ A := by
    ext z v
    have h1 : fderiv ℝ T z = Φclm.comp (fderiv ℝ A z) :=
      (Φclm.hasFDerivAt.comp z (hA_diff z).hasFDerivAt).fderiv
    simp [L, h1]
  have hT_M : ∀ z, ‖fderiv ℝ (fderiv ℝ T) z‖ ≤ M := fun z ↦ by
    rw [hdT]
    have hcomp : fderiv ℝ (L ∘ fderiv ℝ A) z = L.comp (fderiv ℝ (fderiv ℝ A) z) :=
      (L.hasFDerivAt.comp z (hdA_diff z).hasFDerivAt).fderiv
    rw [hcomp]
    calc ‖L.comp (fderiv ℝ (fderiv ℝ A) z)‖
        ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ A) z‖ := L.opNorm_comp_le _
      _ ≤ 1 * M := mul_le_mul hL_norm (hM z) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hbound := ContinuousLinearMap.norm_cfcSqrt_sub_le_of_contDiff_two hT hT_nonneg hT_M x y
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι :=
    finrank_euclideanSpace
  rw [hfinrank] at hbound
  have heq : ‖CFC.sqrt (A y) - CFC.sqrt (A x)‖ = ‖CFC.sqrt (T y) - CFC.sqrt (T x)‖ := by
    have h1 : toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (A y) - CFC.sqrt (A x)) =
        CFC.sqrt (T y) - CFC.sqrt (T x) := by
      rw [map_sub, toEuclideanCLM_cfcSqrt (hA_psd y), toEuclideanCLM_cfcSqrt (hA_psd x)]
      rfl
    rw [← l2_opNorm_toEuclideanCLM, h1]
  rwa [heq]

/-- **Stroock–Varadhan square-root Lipschitz regularity (`LipschitzWith` form for
matrices).** -/
theorem lipschitzWith_cfcSqrt_of_contDiff_two {A : E → Matrix ι ι ℝ} (hA : ContDiff ℝ 2 A)
    (hA_psd : ∀ x, (A x).PosSemidef)
    {M : ℝ} (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ A) y‖ ≤ M) :
    LipschitzWith (Real.toNNReal ((Fintype.card ι : ℝ) * Real.sqrt M))
      (fun x ↦ CFC.sqrt (A x)) := by
  refine LipschitzWith.of_dist_le_mul fun y x ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact norm_cfcSqrt_sub_le_of_contDiff_two hA hA_psd hM x y

/-- Supremum-seminorm version of `Matrix.lipschitzWith_cfcSqrt_of_contDiff_two`. -/
theorem lipschitzWith_cfcSqrt_of_contDiff_two_ciSup {A : E → Matrix ι ι ℝ}
    (hA : ContDiff ℝ 2 A) (hA_psd : ∀ x, (A x).PosSemidef)
    (hbdd : BddAbove (range fun y ↦ ‖fderiv ℝ (fderiv ℝ A) y‖)) :
    LipschitzWith
      (Real.toNNReal
        ((Fintype.card ι : ℝ) * Real.sqrt (⨆ y, ‖fderiv ℝ (fderiv ℝ A) y‖)))
      (fun x ↦ CFC.sqrt (A x)) :=
  lipschitzWith_cfcSqrt_of_contDiff_two hA hA_psd fun y ↦ le_ciSup hbdd y

end MatrixLevel

/-! ### Scalar-Multiple Formula, Non-Vacuity, and Sharpness Witnesses -/

section Witnesses

/-- For `c ≥ 0`, the principal square root of `c • (1 : Matrix ι ι ℝ)` is `(√c) • 1`. -/
theorem cfcSqrt_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c • (1 : Matrix ι ι ℝ)) = Real.sqrt c • (1 : Matrix ι ι ℝ) := by
  have hnonneg : (0 : Matrix ι ι ℝ) ≤ Real.sqrt c • (1 : Matrix ι ι ℝ) :=
    (PosSemidef.one.smul (Real.sqrt_nonneg c)).nonneg
  have hsq : (Real.sqrt c • (1 : Matrix ι ι ℝ)) * (Real.sqrt c • (1 : Matrix ι ι ℝ)) =
      c • (1 : Matrix ι ι ℝ) := by
    rw [smul_mul_smul_comm, mul_one, Real.mul_self_sqrt hc]
  exact CFC.sqrt_unique hsq hnonneg

private lemma l2_opNorm_one_finTwo : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [← l2_opNorm_toEuclideanCLM, map_one, norm_one]

/-- **Non-vacuity witness with rank degeneracy on `Matrix (Fin 2) (Fin 2) ℝ`.**
The `C^2` positive-semidefinite matrix field `A(x) = x ^ 2 • I₂` drops rank from `2` to `0` at
`x = 0`, has uniformly bounded second derivative (`‖D²A‖ ≤ 2`), and its square root
`CFC.sqrt (A x) = |x| • I₂` is globally Lipschitz. -/
theorem exists_rankDrop_contDiff_two_cfcSqrt_lipschitz_finTwo :
    ∃ A : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ContDiff ℝ 2 A ∧ (∀ x, (A x).PosSemidef) ∧
        (∀ y, ‖fderiv ℝ (fderiv ℝ A) y‖ ≤ 2) ∧
        A 0 = 0 ∧ A 1 = 1 ∧
        (∀ x, CFC.sqrt (A x) = |x| • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
        LipschitzWith (Real.toNNReal ((Fintype.card (Fin 2) : ℝ) * Real.sqrt 2))
          (fun x ↦ CFC.sqrt (A x)) := by
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x ↦ (x ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hA : ContDiff ℝ 2 A := (contDiff_id.pow 2).smul contDiff_const
  have hA_psd : ∀ x, (A x).PosSemidef := fun x ↦ PosSemidef.one.smul (sq_nonneg x)
  let L1 : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hL1_norm : ‖L1‖ = 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, l2_opNorm_one_finTwo]
    simp
  have hA_eq : A = L1 ∘ (fun x : ℝ ↦ x ^ 2) := by
    ext x i j
    simp [A, L1]
  have hM : ∀ y, ‖fderiv ℝ (fderiv ℝ A) y‖ ≤ 2 := fun y ↦ by
    have hsq_diff : Differentiable ℝ (fun x : ℝ ↦ x ^ 2) := differentiable_id.pow 2
    have hdsq_diff : Differentiable ℝ (fderiv ℝ (fun x : ℝ ↦ x ^ 2)) :=
      ((contDiff_id.pow 2 : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2)).fderiv_right (m := 1)
        (by decide)).differentiable (by decide)
    let CL : (ℝ →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :=
      ContinuousLinearMap.compL ℝ ℝ ℝ (Matrix (Fin 2) (Fin 2) ℝ) L1
    have hCL_norm : ‖CL‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
      simpa only [CL, ContinuousLinearMap.compL_apply, hL1_norm] using L1.opNorm_comp_le f
    have hdA : fderiv ℝ A = CL ∘ fderiv ℝ (fun x : ℝ ↦ x ^ 2) := by
      ext z w
      have h1 : fderiv ℝ A z = L1.comp (fderiv ℝ (fun x : ℝ ↦ x ^ 2) z) := by
        rw [hA_eq]
        exact (L1.hasFDerivAt.comp z (hsq_diff z).hasFDerivAt).fderiv
      simp [CL, h1]
    rw [hdA]
    have hcomp : fderiv ℝ (CL ∘ fderiv ℝ (fun x : ℝ ↦ x ^ 2)) y =
        CL.comp (fderiv ℝ (fderiv ℝ (fun x : ℝ ↦ x ^ 2)) y) :=
      (CL.hasFDerivAt.comp y (hdsq_diff y).hasFDerivAt).fderiv
    rw [hcomp]
    calc ‖CL.comp (fderiv ℝ (fderiv ℝ (fun x : ℝ ↦ x ^ 2)) y)‖
        ≤ ‖CL‖ * ‖fderiv ℝ (fderiv ℝ (fun x : ℝ ↦ x ^ 2)) y‖ :=
          CL.opNorm_comp_le _
      _ ≤ 1 * 2 := by
          rw [ContDiff.norm_fderiv_fderiv_sq_eq_two y]
          exact mul_le_mul_of_nonneg_right hCL_norm zero_le_two
      _ = 2 := one_mul 2
  refine ⟨A, hA, hA_psd, hM, by simp [A], by simp [A], fun x ↦ ?_,
    lipschitzWith_cfcSqrt_of_contDiff_two hA hA_psd hM⟩
  simp only [A, cfcSqrt_smul_one (sq_nonneg x), Real.sqrt_sq_eq_abs]

/-- **Sharpness witness (`C^1` regularity is insufficient for Lipschitz square roots).**
The `2 × 2` positive-semidefinite matrix field `A(x) = (|x| * √|x|) • I₂` is `C^1` on `ℝ`,
yet `x ↦ CFC.sqrt (A x)` fails to be globally Lipschitz at `0`. -/
theorem not_lipschitzWith_cfcSqrt_abs_mul_sqrt_abs_finTwo :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ (|x| * Real.sqrt |x|) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ContDiff ℝ 1 A ∧ (∀ x, (A x).PosSemidef) ∧
      ¬ ∃ K : NNReal, LipschitzWith K (fun x ↦ CFC.sqrt (A x)) := by
  let g : ℝ → ℝ := fun x ↦ |x| * Real.sqrt |x|
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ g x • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g ((3 / 2 : ℝ) * (x / |x|) * Real.sqrt |x|) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnhds : Iio (0 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hx
      have heq : g =ᶠ[𝓝 x] fun t : ℝ ↦ (-t) * Real.sqrt (-t) := by
        filter_upwards [hnhds] with t ht
        simp [g, abs_of_neg ht]
      have hneg_pos : 0 < -x := neg_pos.mpr hx
      have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t)) (-(1 / (2 * Real.sqrt (-x)))) x := by
        have hcomp := (Real.hasDerivAt_sqrt hneg_pos.ne').comp x h1
        refine hcomp.congr_deriv ?_
        ring
      have hmul := h1.mul h2
      refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_
      have hsq : Real.sqrt (-x) * Real.sqrt (-x) = -x := Real.mul_self_sqrt hneg_pos.le
      have hrt_ne : Real.sqrt (-x) ≠ 0 := (Real.sqrt_pos.mpr hneg_pos).ne'
      rw [abs_of_neg hx]
      field_simp [hx.ne, hrt_ne]
      nlinarith [hsq]
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hzero : (3 / 2 : ℝ) * (0 / |(0 : ℝ)|) * Real.sqrt |(0 : ℝ)| = 0 := by simp
      rw [hzero]
      have hlim : Tendsto (fun h : ℝ ↦ Real.sqrt |h|) (𝓝[≠] 0) (𝓝 0) := by
        have hct : ContinuousAt (fun h : ℝ ↦ Real.sqrt |h|) 0 :=
          (Real.continuous_sqrt.comp continuous_abs).continuousAt
        simpa only [abs_zero, Real.sqrt_zero] using hct.tendsto.mono_left nhdsWithin_le_nhds
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with h hh
      simp only [sub_zero, g, abs_zero, Real.sqrt_zero, mul_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_inv, abs_abs, zero_add]
      rw [abs_of_nonneg (Real.sqrt_nonneg |h|), ← mul_assoc,
        inv_mul_cancel₀ (abs_pos.mpr hh).ne', one_mul]
    · have hnhds : Ioi (0 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hx
      have heq : g =ᶠ[𝓝 x] fun t : ℝ ↦ t * Real.sqrt t := by
        filter_upwards [hnhds] with t ht
        simp [g, abs_of_pos ht]
      have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx.ne'
      have hmul := h1.mul h2
      refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have hrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      rw [abs_of_pos hx]
      field_simp [hx.ne', hrt_ne]
      nlinarith [hsq]
  have hg_c1 : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hg_deriv x).differentiableAt, ?_⟩
    have hderiv_eq : deriv g = fun x ↦ (3 / 2 : ℝ) * (x / |x|) * Real.sqrt |x| :=
      funext fun x ↦ (hg_deriv x).deriv
    rw [hderiv_eq]
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [ContinuousAt]
      have hval : (3 / 2 : ℝ) * (0 / |(0 : ℝ)|) * Real.sqrt |(0 : ℝ)| = 0 := by simp
      rw [hval, tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun t : ℝ ↦ (3 / 2 : ℝ) * Real.sqrt |t|) (𝓝 0) (𝓝 0) := by
        have hct : ContinuousAt (fun t : ℝ ↦ (3 / 2 : ℝ) * Real.sqrt |t|) 0 :=
          (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)).continuousAt
        simpa only [abs_zero, Real.sqrt_zero, mul_zero] using hct.tendsto
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
      refine Eventually.of_forall fun t ↦ ?_
      simp only [sub_zero, Real.norm_eq_abs, abs_mul, abs_div, abs_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), abs_of_nonneg (Real.sqrt_nonneg |t|)]
      by_cases ht : t = 0
      · simp [ht]
      · rw [div_self (abs_pos.mpr ht).ne', mul_one]
    · have hcont_abs : ContinuousAt (fun t : ℝ ↦ |t|) x := continuous_abs.continuousAt
      exact ((continuousAt_const.mul (continuousAt_id.div hcont_abs (abs_pos.mpr hx).ne')).mul
        (Real.continuous_sqrt.continuousAt.comp hcont_abs))
  have hA_c1 : ContDiff ℝ 1 A := hg_c1.smul contDiff_const
  have hA_psd : ∀ x, (A x).PosSemidef := fun x ↦
    PosSemidef.one.smul (mul_nonneg (abs_nonneg x) (Real.sqrt_nonneg |x|))
  refine ⟨hA_c1, hA_psd, ?_⟩
  rintro ⟨K, hK⟩
  set C : ℝ := (K : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  set t : ℝ := C ^ (-4 : ℤ)
  have ht_pos : 0 < t := zpow_pos hC_pos (-4)
  have hdist := hK.dist_le_mul t 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_pos ht_pos] at hdist
  have hsqrt_t :
      CFC.sqrt (A t) = Real.sqrt (t * Real.sqrt t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [A, g, abs_of_pos ht_pos]
    exact cfcSqrt_smul_one (mul_nonneg ht_pos.le (Real.sqrt_nonneg t))
  have hsqrt_0 : CFC.sqrt (A 0) = 0 := by
    simp only [A, g, abs_zero, Real.sqrt_zero, mul_zero, zero_smul, CFC.sqrt_zero]
  rw [hsqrt_t, hsqrt_0, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hdist
  rw [l2_opNorm_one_finTwo, mul_one] at hdist
  have hlhs : Real.sqrt (t * Real.sqrt t) = C ^ (-3 : ℤ) := by
    have hsqrt_t_eq : Real.sqrt t = C ^ (-2 : ℤ) := by
      have ht_sq : t = (C ^ (-2 : ℤ)) ^ 2 := by
        dsimp only [t]
        rw [sq, ← zpow_add₀ hC_pos.ne']
        norm_num
      rw [ht_sq, Real.sqrt_sq (zpow_nonneg hC_pos.le (-2))]
    rw [hsqrt_t_eq]
    have hprod : t * C ^ (-2 : ℤ) = (C ^ (-3 : ℤ)) ^ 2 := by
      dsimp only [t]
      rw [sq, ← zpow_add₀ hC_pos.ne', ← zpow_add₀ hC_pos.ne']
      norm_num
    rw [hprod, Real.sqrt_sq (zpow_nonneg hC_pos.le (-3))]
  rw [hlhs] at hdist
  have hmul_pos : 0 < C ^ (4 : ℤ) := zpow_pos hC_pos 4
  have hstep : C ^ (4 : ℤ) * C ^ (-3 : ℤ) ≤ C ^ (4 : ℤ) * ((K : ℝ) * t) :=
    mul_le_mul_of_nonneg_left hdist hmul_pos.le
  have hleft : C ^ (4 : ℤ) * C ^ (-3 : ℤ) = C := by
    rw [← zpow_add₀ hC_pos.ne']
    norm_num
  have hright : C ^ (4 : ℤ) * ((K : ℝ) * t) = (K : ℝ) := by
    dsimp only [t]
    rw [mul_left_comm, ← zpow_add₀ hC_pos.ne']
    norm_num
  rw [hleft, hright] at hstep
  linarith

end Witnesses
end Matrix
