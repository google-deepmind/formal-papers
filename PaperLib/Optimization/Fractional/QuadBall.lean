module

public import PaperLib.Optimization.Fractional.Rayleigh

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Box-Constrained 1D Quadratic Maximization and Ball-Constrained Hermitian Quadratic Optimization

This module formalizes two quadratic subproblem solvers used in fractional programming and
beamforming optimization:

1. **Box-constrained scalar quadratic maximization**
   (`PaperLib.Optimization.FractionalProgramming.boxQuadMax`):
   closed-form global maximizer `min u (max 0 (b / a))` of `x ↦ 2 * b * x - a * x ^ 2` on
   `Set.Icc 0 u` for `0 < a` and `0 ≤ u` (`isMaxOn_boxQuadMax`), together with the degenerate
   zero-curvature case `a = 0, b = 0` (`isMaxOn_boxQuadMax_of_eq_zero`).
2. **Ball-constrained Hermitian quadratic maximization on `EuclideanSpace ℂ (Fin M)`**
   (`PaperLib.Optimization.FractionalProgramming.quadBallObj`):
   maximizing `2 * Complex.re ⟪f, b⟫_ℂ - Complex.re ⟪f, A f⟫_ℂ` over `{f | ‖f‖ ^ 2 ≤ P}`,
   including:
   - Exact KKT sufficiency (`PaperLib.Optimization.FractionalProgramming.isMaxOn_quadBall_of_kkt`):
     for any positive operator `A`, if `‖fStar‖ ^ 2 ≤ P`, `0 ≤ η`,
     `(A + (η : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin M))) fStar = b`, and
     `η * (P - ‖fStar‖ ^ 2) = 0`, then `IsMaxOn (quadBallObj A b) {f | ‖f‖ ^ 2 ≤ P} fStar`.
   - KKT existence (`PaperLib.Optimization.FractionalProgramming.exists_kkt_quadBall`):
     for `A = ∑ k : ι, (c k : ℂ) • rankOneOp (u k)` (`∀ k, 0 ≤ c k`),
     `b = ∑ k : ι, d k • u k` (`∀ k, c k = 0 → d k = 0`), and `0 < P`, existence of a KKT pair
     `(fStar, η)` proved via `LinearMap.IsSymmetric.eigenvectorBasis` and the intermediate value
     theorem on `η ≥ 0`.
   - Unconditional global maximizer existence for all `0 ≤ P`
     (`PaperLib.Optimization.FractionalProgramming.exists_isMaxOn_quadBall`).

## Main declarations

- `PaperLib.Optimization.FractionalProgramming.boxQuadMax`,
  `PaperLib.Optimization.FractionalProgramming.boxQuadMax_def`,
  `PaperLib.Optimization.FractionalProgramming.boxQuadMax_zero_zero`,
  `PaperLib.Optimization.FractionalProgramming.boxQuadMax_mem_Icc`,
  `PaperLib.Optimization.FractionalProgramming.isMaxOn_boxQuadMax`,
  `PaperLib.Optimization.FractionalProgramming.isMaxOn_boxQuadMax_of_eq_zero`,
  `PaperLib.Optimization.FractionalProgramming.isMaxOn_boxQuadMax_of_nonneg`.
- `PaperLib.Optimization.FractionalProgramming.quadBallObj`,
  `PaperLib.Optimization.FractionalProgramming.quadBallObj_def`,
  `PaperLib.Optimization.FractionalProgramming.quadBallObj_zero`,
  `PaperLib.Optimization.FractionalProgramming.isPositive_sum_smul_rankOneOp`,
  `PaperLib.Optimization.FractionalProgramming.mem_range_sum_smul_rankOneOp`,
  `PaperLib.Optimization.FractionalProgramming.quadBallObj_sub_eq_of_kkt`,
  `PaperLib.Optimization.FractionalProgramming.isMaxOn_quadBall_of_kkt`,
  `PaperLib.Optimization.FractionalProgramming.exists_kkt_quadBall_of_isPositive`,
  `PaperLib.Optimization.FractionalProgramming.exists_kkt_quadBall`,
  `PaperLib.Optimization.FractionalProgramming.exists_isMaxOn_quadBall_of_isPositive`,
  `PaperLib.Optimization.FractionalProgramming.exists_isMaxOn_quadBall`.

## References

* Mohammad Movahednasab, Mohammad Reza Pakravan, Behrooz Makki, Tommy Svensson, *On Energy
  Allocation and Data Scheduling in Backscatter Networks with Multi-antenna Readers*,
  arXiv:2103.01502 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace PaperLib.Optimization.FractionalProgramming

/-! ### Box-Constrained 1D Quadratic Maximization -/

section BoxQuadratic

/-- Closed-form maximizer `min u (max 0 (b / a))` of `x ↦ 2 * b * x - a * x ^ 2` on `[0, u]`. -/
@[expose] noncomputable def boxQuadMax (a b u : ℝ) : ℝ :=
  min u (max 0 (b / a))

/-- Definitional equality for `boxQuadMax`. -/
theorem boxQuadMax_def (a b u : ℝ) :
    boxQuadMax a b u = min u (max 0 (b / a)) := rfl

/-- At `a = 0` and `b = 0`, `boxQuadMax 0 0 u = 0` for `0 ≤ u`. -/
@[simp]
theorem boxQuadMax_zero_zero {u : ℝ} (hu : 0 ≤ u) :
    boxQuadMax 0 0 u = 0 := by
  simp [boxQuadMax, hu]

/-- Feasibility of `boxQuadMax a b u` in `Set.Icc 0 u` for `0 ≤ u`. -/
theorem boxQuadMax_mem_Icc (a b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    boxQuadMax a b u ∈ Set.Icc 0 u :=
  ⟨le_min hu (le_max_left 0 (b / a)), min_le_left u (max 0 (b / a))⟩

/-- Global optimality of `boxQuadMax a b u` for `x ↦ 2 * b * x - a * x ^ 2` on `Set.Icc 0 u`
when `0 < a` and `0 ≤ u`. -/
theorem isMaxOn_boxQuadMax {a : ℝ} (ha : 0 < a) (b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    IsMaxOn (fun x ↦ 2 * b * x - a * x ^ 2) (Set.Icc 0 u) (boxQuadMax a b u) := by
  intro x hx
  rcases hx with ⟨hx0, hxu⟩
  set r : ℝ := b / a
  have hb : b = a * r := (mul_div_cancel₀ b ha.ne').symm
  dsimp only [Set.mem_ofPred_eq]
  rw [boxQuadMax_def]
  change 2 * b * x - a * x ^ 2 ≤ 2 * b * min u (max 0 r) - a * (min u (max 0 r)) ^ 2
  rw [hb]
  rcases le_or_gt r 0 with hr0 | hr_pos
  · have hmax : max 0 r = 0 := max_eq_left hr0
    have hmin : min u (0 : ℝ) = 0 := min_eq_right hu
    rw [hmax, hmin]
    have hprod : 0 ≤ a * x * (x - 2 * r) :=
      mul_nonneg (mul_nonneg ha.le hx0) (by linarith)
    linarith
  · have hmax : max 0 r = r := max_eq_right hr_pos.le
    rw [hmax]
    rcases le_or_gt r u with hru | hur
    · have hmin : min u r = r := min_eq_right hru
      rw [hmin]
      nlinarith [sq_nonneg (x - r)]
    · have hmin : min u r = u := min_eq_left hur.le
      rw [hmin]
      have hprod : 0 ≤ a * (u - x) * (2 * r - u - x) :=
        mul_nonneg (mul_nonneg ha.le (by linarith)) (by linarith)
      linarith

/-- Global optimality of `boxQuadMax 0 0 u = 0` on `Set.Icc 0 u` when `a = 0`, `b = 0`, and
`0 ≤ u`. -/
theorem isMaxOn_boxQuadMax_of_eq_zero {a b : ℝ} (ha : a = 0) (hb : b = 0) {u : ℝ} (hu : 0 ≤ u) :
    IsMaxOn (fun x ↦ 2 * b * x - a * x ^ 2) (Set.Icc 0 u) (boxQuadMax a b u) := by
  intro x _
  dsimp only [Set.mem_ofPred_eq]
  rw [ha, hb, boxQuadMax_zero_zero hu]
  simp

/-- Combined global optimality of `boxQuadMax a b u` on `Set.Icc 0 u` for `0 ≤ u` whenever
`0 < a` or `a = 0 ∧ b = 0`. -/
theorem isMaxOn_boxQuadMax_of_nonneg {a b : ℝ} (hab : 0 < a ∨ (a = 0 ∧ b = 0))
    {u : ℝ} (hu : 0 ≤ u) :
    IsMaxOn (fun x ↦ 2 * b * x - a * x ^ 2) (Set.Icc 0 u) (boxQuadMax a b u) := by
  rcases hab with ha | ⟨ha, hb⟩
  · exact isMaxOn_boxQuadMax ha b hu
  · exact isMaxOn_boxQuadMax_of_eq_zero ha hb hu

end BoxQuadratic

/-! ### Ball-Constrained Hermitian Quadratic Optimization -/

section QuadBall

/-- Hermitian quadratic ball objective `2 * Complex.re ⟪f, b⟫_ℂ - Complex.re ⟪f, A f⟫_ℂ`
on `EuclideanSpace ℂ (Fin M)`. -/
@[expose] noncomputable def quadBallObj {M : ℕ}
    (A : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M))
    (b f : EuclideanSpace ℂ (Fin M)) : ℝ :=
  2 * Complex.re ⟪f, b⟫_ℂ - Complex.re ⟪f, A f⟫_ℂ

/-- Definitional equality for `quadBallObj`. -/
theorem quadBallObj_def {M : ℕ}
    (A : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M))
    (b f : EuclideanSpace ℂ (Fin M)) :
    quadBallObj A b f = 2 * Complex.re ⟪f, b⟫_ℂ - Complex.re ⟪f, A f⟫_ℂ := rfl

/-- Evaluating `quadBallObj A b` at `0` yields `0`. -/
@[simp]
theorem quadBallObj_zero {M : ℕ}
    (A : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M))
    (b : EuclideanSpace ℂ (Fin M)) :
    quadBallObj A b 0 = 0 := by
  simp [quadBallObj]

/-- Positivity of any nonnegative real linear combination of rank-one operators
`∑ k : ι, (c k : ℂ) • rankOneOp (u k)`. -/
theorem isPositive_sum_smul_rankOneOp {M : ℕ} {ι : Type*} [Fintype ι]
    {c : ι → ℝ} (hc : ∀ k, 0 ≤ c k) (u : ι → EuclideanSpace ℂ (Fin M)) :
    (∑ k : ι, (c k : ℂ) • rankOneOp (u k)).IsPositive :=
  ContinuousLinearMap.isPositive_sum Finset.univ fun k _ ↦
    (rankOneOp_isPositive (u k)).smul_of_nonneg (by simp [hc k])

private lemma re_inner_sum_smul_rankOneOp {M : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (u : ι → EuclideanSpace ℂ (Fin M)) (f : EuclideanSpace ℂ (Fin M)) :
    Complex.re ⟪f, (∑ k : ι, (c k : ℂ) • rankOneOp (u k)) f⟫_ℂ =
      ∑ k : ι, c k * ‖⟪f, u k⟫_ℂ‖ ^ 2 := by
  rw [sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply, inner_smul_right, inner_rankOneOp_self]
  exact Complex.re_ofReal_mul _ _

/-- Exact KKT difference identity: for any self-adjoint operator `A` and any `fStar`, `η` with
`(A + (η : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin M))) fStar = b`,
`quadBallObj A b fStar - quadBallObj A b f =
  Complex.re ⟪fStar - f, A (fStar - f)⟫_ℂ + η * ‖fStar - f‖ ^ 2 +
    η * (P - ‖f‖ ^ 2) - η * (P - ‖fStar‖ ^ 2)`. -/
theorem quadBallObj_sub_eq_of_kkt {M : ℕ}
    {A : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)}
    (hA : IsSelfAdjoint A) (b f fStar : EuclideanSpace ℂ (Fin M)) (η P : ℝ)
    (hstat : (A + (η : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin M))) fStar = b) :
    quadBallObj A b fStar - quadBallObj A b f =
      Complex.re ⟪fStar - f, A (fStar - f)⟫_ℂ + η * ‖fStar - f‖ ^ 2 +
        η * (P - ‖f‖ ^ 2) - η * (P - ‖fStar‖ ^ 2) := by
  have hb_eq : b = A fStar + (η : ℂ) • fStar := by
    rw [← hstat, add_apply, smul_apply, ContinuousLinearMap.id_apply]
  have hre_self : Complex.re ⟪fStar, b⟫_ℂ = Complex.re ⟪fStar, A fStar⟫_ℂ + η * ‖fStar‖ ^ 2 := by
    rw [hb_eq, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
    have hnorm : Complex.re ⟪fStar, fStar⟫_ℂ = ‖fStar‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) fStar).symm
    rw [hnorm]
  have hre_cross : Complex.re ⟪f, b⟫_ℂ =
      Complex.re ⟪f, A fStar⟫_ℂ + η * Complex.re ⟪f, fStar⟫_ℂ := by
    rw [hb_eq, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  have hsymm : Complex.re ⟪fStar, A f⟫_ℂ = Complex.re ⟪f, A fStar⟫_ℂ := by
    have h1 : ⟪fStar, A f⟫_ℂ = ⟪A fStar, f⟫_ℂ := (hA.isSymmetric fStar f).symm
    rw [h1, ← inner_conj_symm f (A fStar), Complex.conj_re]
  have hquad_A : Complex.re ⟪fStar - f, A (fStar - f)⟫_ℂ =
      Complex.re ⟪fStar, A fStar⟫_ℂ - 2 * Complex.re ⟪f, A fStar⟫_ℂ +
        Complex.re ⟪f, A f⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [Complex.sub_re, hsymm]
    ring
  have hnorm_diff : ‖fStar - f‖ ^ 2 =
      ‖fStar‖ ^ 2 - 2 * Complex.re ⟪f, fStar⟫_ℂ + ‖f‖ ^ 2 := by
    have h1 : Complex.re ⟪fStar - f, fStar - f⟫_ℂ = ‖fStar - f‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) (fStar - f)).symm
    have hexp : ⟪fStar - f, fStar - f⟫_ℂ =
        ⟪fStar, fStar⟫_ℂ - ⟪fStar, f⟫_ℂ - ⟪f, fStar⟫_ℂ + ⟪f, f⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    have hre_conj : Complex.re ⟪fStar, f⟫_ℂ = Complex.re ⟪f, fStar⟫_ℂ := by
      rw [← inner_conj_symm f fStar, Complex.conj_re]
    have hre_ff : Complex.re ⟪fStar, fStar⟫_ℂ = ‖fStar‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) fStar).symm
    have hre_gg : Complex.re ⟪f, f⟫_ℂ = ‖f‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
    rw [← h1, hexp]
    simp only [Complex.add_re, Complex.sub_re, hre_ff, hre_gg, hre_conj]
    ring
  rw [quadBallObj_def, quadBallObj_def, hre_self, hre_cross, hquad_A, hnorm_diff]
  ring

/-- KKT sufficiency for ball-constrained Hermitian quadratic maximization: for any positive
operator `A`, if `‖fStar‖ ^ 2 ≤ P`, `0 ≤ η`,
`(A + (η : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin M))) fStar = b`, and
`η * (P - ‖fStar‖ ^ 2) = 0`, then `IsMaxOn (quadBallObj A b) {f | ‖f‖ ^ 2 ≤ P} fStar`. -/
theorem isMaxOn_quadBall_of_kkt {M : ℕ}
    {A : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)}
    (hA : A.IsPositive) {b fStar : EuclideanSpace ℂ (Fin M)} {P η : ℝ}
    (_hfStar : ‖fStar‖ ^ 2 ≤ P) (hη : 0 ≤ η)
    (hstat : (A + (η : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin M))) fStar = b)
    (hcompl : η * (P - ‖fStar‖ ^ 2) = 0) :
    IsMaxOn (quadBallObj A b) {f | ‖f‖ ^ 2 ≤ P} fStar := by
  intro f hf
  dsimp only [Set.mem_ofPred_eq] at hf ⊢
  rw [← sub_nonneg, quadBallObj_sub_eq_of_kkt hA.isSelfAdjoint b f fStar η P hstat, hcompl,
    sub_zero]
  have hA_nonneg : 0 ≤ Complex.re ⟪fStar - f, A (fStar - f)⟫_ℂ :=
    hA.re_inner_nonneg_right (fStar - f)
  have h1 : 0 ≤ η * ‖fStar - f‖ ^ 2 := mul_nonneg hη (sq_nonneg _)
  have h2 : 0 ≤ η * (P - ‖f‖ ^ 2) := mul_nonneg hη (sub_nonneg.mpr hf)
  linarith

/-- Range membership `b ∈ LinearMap.range A` for `A = ∑ k : ι, (c k : ℂ) • rankOneOp (u k)`
(`∀ k, 0 ≤ c k`) and `b = ∑ k : ι, d k • u k` when `∀ k, c k = 0 → d k = 0`. -/
theorem mem_range_sum_smul_rankOneOp {M : ℕ} {ι : Type*} [Fintype ι]
    {c : ι → ℝ} (hc : ∀ k, 0 ≤ c k) (u : ι → EuclideanSpace ℂ (Fin M))
    {d : ι → ℂ} (hcd : ∀ k, c k = 0 → d k = 0) :
    (∑ k : ι, d k • u k) ∈
      LinearMap.range ((∑ k : ι, (c k : ℂ) • rankOneOp (u k) :
        EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) :
        EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)) := by
  classical
  let A : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
    ∑ k : ι, (c k : ℂ) • rankOneOp (u k)
  let T : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) :=
    (A : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  have hApos : A.IsPositive := isPositive_sum_smul_rankOneOp hc u
  have hsym : T.IsSymmetric := hApos.isSymmetric
  let hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) = M := finrank_euclideanSpace_fin
  let e := hsym.eigenvectorBasis hn
  let lam := hsym.eigenvalues hn
  have hzero_inner : ∀ i : Fin M, lam i = 0 → ⟪e i, ∑ k : ι, d k • u k⟫_ℂ = 0 := by
    intro i hli
    have hAe : A (e i) = 0 := by
      have h1 : T (e i) = (lam i : ℂ) • e i := hsym.apply_eigenvectorBasis hn i
      change A (e i) = (lam i : ℂ) • e i at h1
      rw [h1, hli, Complex.ofReal_zero, zero_smul]
    have hre : ∑ k : ι, c k * ‖⟪e i, u k⟫_ℂ‖ ^ 2 = 0 := by
      rw [← re_inner_sum_smul_rankOneOp c u (e i), hAe, inner_zero_right, Complex.zero_re]
    have hterm : ∀ k ∈ Finset.univ, 0 ≤ c k * ‖⟪e i, u k⟫_ℂ‖ ^ 2 :=
      fun k _ ↦ mul_nonneg (hc k) (sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg hterm] at hre
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [inner_smul_right]
    rcases mul_eq_zero.mp (hre k hk) with hck | hnorm
    · rw [hcd k hck, zero_mul]
    · rw [sq_eq_zero_iff, norm_eq_zero] at hnorm
      rw [hnorm, mul_zero]
  refine ⟨∑ i : Fin M, ((lam i : ℂ)⁻¹ * ⟪e i, ∑ k : ι, d k • u k⟫_ℂ) • e i, ?_⟩
  change A (∑ i : Fin M, ((lam i : ℂ)⁻¹ * ⟪e i, ∑ k : ι, d k • u k⟫_ℂ) • e i) =
    ∑ k : ι, d k • u k
  rw [map_sum]
  conv_rhs => rw [← e.sum_repr (∑ k : ι, d k • u k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, e.repr_apply_apply]
  have hAe : A (e i) = (lam i : ℂ) • e i := hsym.apply_eigenvectorBasis hn i
  rw [hAe, smul_smul]
  by_cases hli : lam i = 0
  · rw [hzero_inner i hli, mul_zero, zero_mul]
  · have hne : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hli
    rw [mul_assoc, mul_comm ⟪e i, ∑ k : ι, d k • u k⟫_ℂ (lam i : ℂ), ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]

/-- Spectral KKT existence for any positive operator `A` on `EuclideanSpace ℂ (Fin M)` whenever
`b ∈ LinearMap.range A` and `0 < P`. -/
theorem exists_kkt_quadBall_of_isPositive {M : ℕ}
    {A : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)}
    (hA : A.IsPositive) {b : EuclideanSpace ℂ (Fin M)}
    (hb : b ∈ LinearMap.range (A : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)))
    {P : ℝ} (hP : 0 < P) :
    ∃ (fStar : EuclideanSpace ℂ (Fin M)) (η : ℝ),
      ‖fStar‖ ^ 2 ≤ P ∧ 0 ≤ η ∧
      (A + (η : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin M))) fStar = b ∧
      η * (P - ‖fStar‖ ^ 2) = 0 := by
  classical
  let T : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M) :=
    (A : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M))
  have hsym : T.IsSymmetric := hA.isSymmetric
  let hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin M)) = M := finrank_euclideanSpace_fin
  let e := hsym.eigenvectorBasis hn
  let lam := hsym.eigenvalues hn
  have hlam_nonneg : ∀ i : Fin M, 0 ≤ lam i := by
    intro i
    have hnonneg : 0 ≤ Complex.re ⟪A (e i), e i⟫_ℂ := hA.re_inner_nonneg_left (e i)
    have hAe : A (e i) = (lam i : ℂ) • e i := hsym.apply_eigenvectorBasis hn i
    have hre : Complex.re ⟪A (e i), e i⟫_ℂ = lam i := by
      rw [hAe, inner_smul_left, inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one i]
      simp
    linarith
  have hβ_zero : ∀ i : Fin M, lam i = 0 → ⟪e i, b⟫_ℂ = 0 := by
    intro i hli
    obtain ⟨x₀, hx₀⟩ := hb
    have hAe : A (e i) = 0 := by
      have h1 : A (e i) = (lam i : ℂ) • e i := hsym.apply_eigenvectorBasis hn i
      rw [h1, hli, Complex.ofReal_zero, zero_smul]
    change A x₀ = b at hx₀
    rw [← hx₀, ← hA.isSelfAdjoint.adjoint_eq, ContinuousLinearMap.adjoint_inner_right, hAe,
      inner_zero_left]
  let β : Fin M → ℂ := fun i ↦ ⟪e i, b⟫_ℂ
  let fCand : ℝ → EuclideanSpace ℂ (Fin M) :=
    fun η ↦ ∑ i : Fin M, (((1 / (lam i + η) : ℝ) : ℂ) * β i) • e i
  have hfCand_eq : ∀ η : ℝ, 0 ≤ η →
      (A + (η : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin M))) (fCand η) = b := by
    intro η hη
    rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    conv_rhs => rw [← e.sum_repr b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hAe : A (e i) = (lam i : ℂ) • e i := hsym.apply_eigenvectorBasis hn i
    rw [e.repr_apply_apply, map_smul, hAe, smul_smul, smul_smul, ← add_smul]
    congr 1
    by_cases hzero : lam i + η = 0
    · have hli : lam i = 0 := by linarith [hlam_nonneg i]
      simp [β, hβ_zero i hli]
    · have hne : ((lam i : ℂ) + (η : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr hzero
      push_cast
      dsimp only [β]
      field_simp [hne]
  let S : Finset (Fin M) := Finset.univ.filter (fun i ↦ 0 < lam i)
  let φ : ℝ → ℝ := fun η ↦ ∑ i ∈ S, ‖β i‖ ^ 2 / (lam i + η) ^ 2
  have hnorm_sq : ∀ η : ℝ, 0 ≤ η → ‖fCand η‖ ^ 2 = φ η := by
    intro η hη
    let w : EuclideanSpace ℂ (Fin M) :=
      WithLp.toLp 2 (fun i ↦ (((1 / (lam i + η) : ℝ) : ℂ) * β i))
    have hrepr : e.repr.symm w = fCand η := by
      rw [← e.sum_repr_symm w]
    rw [← hrepr, e.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
    have hterm_eq : ∀ i : Fin M,
        ‖w.ofLp i‖ ^ 2 = ‖β i‖ ^ 2 / (lam i + η) ^ 2 := by
      intro i
      change ‖(((1 / (lam i + η) : ℝ) : ℂ) * β i)‖ ^ 2 = ‖β i‖ ^ 2 / (lam i + η) ^ 2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (one_div_nonneg.mpr (add_nonneg (hlam_nonneg i) hη)), mul_pow, one_div, inv_pow,
        div_eq_mul_inv, mul_comm]
    simp_rw [hterm_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < lam i)]
    have hzero_sum : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 < lam i),
        ‖β i‖ ^ 2 / (lam i + η) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      have hli : lam i = 0 := le_antisymm (not_lt.mp hi.2) (hlam_nonneg i)
      simp [β, hβ_zero i hli]
    rw [hzero_sum, add_zero]
  by_cases h0 : φ 0 ≤ P
  · refine ⟨fCand 0, 0, ?_, le_rfl, hfCand_eq 0 le_rfl, by simp⟩
    rw [hnorm_sq 0 le_rfl]
    exact h0
  · push Not at h0
    let B : ℝ := ∑ i ∈ S, ‖β i‖ ^ 2
    have hB_pos : 0 < B := by
      by_contra hB
      push Not at hB
      have hB0 : B = 0 := le_antisymm hB (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hB0
      have hφ0 : φ 0 = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [hB0 i hi, zero_div]
      linarith
    let R : ℝ := Real.sqrt (B / P) + 1
    have hsqrt_nonneg : 0 ≤ Real.sqrt (B / P) := Real.sqrt_nonneg _
    have hR_pos : 0 < R := by linarith
    have hBR2 : B / R ^ 2 < P := by
      have hsq : Real.sqrt (B / P) ^ 2 = B / P := Real.sq_sqrt (div_nonneg hB_pos.le hP.le)
      have hR2_gt : B / P < R ^ 2 := by
        dsimp only [R]
        nlinarith
      have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
      rw [div_lt_iff₀ hR2_pos]
      have hBP_lt : B < P * R ^ 2 := by
        have h1 := mul_lt_mul_of_pos_left hR2_gt hP
        rwa [mul_div_cancel₀ _ hP.ne'] at h1
      linarith
    have hφR : φ R < P := by
      have hle : φ R ≤ B / R ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        have hli : 0 < lam i := hi.2
        have hden : R ^ 2 ≤ (lam i + R) ^ 2 := by nlinarith [hli]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hR_pos) hden
      linarith
    have hcont : ContinuousOn φ (Set.Ici 0) := by
      refine continuousOn_finsetSum S fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      have hli : 0 < lam i := hi.2
      refine ContinuousOn.div continuousOn_const
        ((continuous_const.add continuous_id).pow 2).continuousOn fun η hη ↦ ?_
      have hη0 : 0 ≤ η := hη
      exact pow_ne_zero 2 (by linarith [hli, hη0])
    obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc' hR_pos.le
      (hcont.mono fun x hx ↦ hx.1) ⟨hφR.le, h0.le⟩
    refine ⟨fCand η, η, ?_, hη_mem.1, hfCand_eq η hη_mem.1, ?_⟩
    · rw [hnorm_sq η hη_mem.1, hη_eq]
    · rw [hnorm_sq η hη_mem.1, hη_eq, sub_self, mul_zero]

/-- Spectral KKT existence for ball-constrained Hermitian quadratic maximization with
`A = ∑ k : ι, (c k : ℂ) • rankOneOp (u k)` (`∀ k, 0 ≤ c k`),
`b = ∑ k : ι, d k • u k` (`∀ k, c k = 0 → d k = 0`), and `0 < P`. -/
theorem exists_kkt_quadBall {M : ℕ} {ι : Type*} [Fintype ι]
    {c : ι → ℝ} (hc : ∀ k, 0 ≤ c k) (u : ι → EuclideanSpace ℂ (Fin M))
    {d : ι → ℂ} (hcd : ∀ k, c k = 0 → d k = 0) {P : ℝ} (hP : 0 < P) :
    ∃ (fStar : EuclideanSpace ℂ (Fin M)) (η : ℝ),
      ‖fStar‖ ^ 2 ≤ P ∧ 0 ≤ η ∧
      ((∑ k : ι, (c k : ℂ) • rankOneOp (u k)) +
        (η : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin M))) fStar =
          (∑ k : ι, d k • u k) ∧
      η * (P - ‖fStar‖ ^ 2) = 0 :=
  exists_kkt_quadBall_of_isPositive (isPositive_sum_smul_rankOneOp hc u)
    (mem_range_sum_smul_rankOneOp hc u hcd) hP

/-- Unconditional global maximizer existence on `{f | ‖f‖ ^ 2 ≤ P}` for any positive operator `A`
with `b ∈ LinearMap.range A` and `0 ≤ P` (including `P = 0`). -/
theorem exists_isMaxOn_quadBall_of_isPositive {M : ℕ}
    {A : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)}
    (hA : A.IsPositive) {b : EuclideanSpace ℂ (Fin M)}
    (hb : b ∈ LinearMap.range (A : EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)))
    {P : ℝ} (hP : 0 ≤ P) :
    ∃ fStar : EuclideanSpace ℂ (Fin M),
      ‖fStar‖ ^ 2 ≤ P ∧ IsMaxOn (quadBallObj A b) {f | ‖f‖ ^ 2 ≤ P} fStar := by
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · refine ⟨0, by simp, fun f hf ↦ ?_⟩
    dsimp only [Set.mem_ofPred_eq] at hf ⊢
    have hf0 : f = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hf (sq_nonneg _)))
    rw [hf0]
  · obtain ⟨fStar, η, hfStar, hη, hstat, hcompl⟩ :=
      exists_kkt_quadBall_of_isPositive hA hb hP_pos
    exact ⟨fStar, hfStar, isMaxOn_quadBall_of_kkt hA hfStar hη hstat hcompl⟩

/-- Unconditional global maximizer existence on `{f | ‖f‖ ^ 2 ≤ P}` for
`A = ∑ k : ι, (c k : ℂ) • rankOneOp (u k)` (`∀ k, 0 ≤ c k`),
`b = ∑ k : ι, d k • u k` (`∀ k, c k = 0 → d k = 0`), and `0 ≤ P`. -/
theorem exists_isMaxOn_quadBall {M : ℕ} {ι : Type*} [Fintype ι]
    {c : ι → ℝ} (hc : ∀ k, 0 ≤ c k) (u : ι → EuclideanSpace ℂ (Fin M))
    {d : ι → ℂ} (hcd : ∀ k, c k = 0 → d k = 0) {P : ℝ} (hP : 0 ≤ P) :
    ∃ fStar : EuclideanSpace ℂ (Fin M),
      ‖fStar‖ ^ 2 ≤ P ∧
      IsMaxOn (quadBallObj (∑ k : ι, (c k : ℂ) • rankOneOp (u k)) (∑ k : ι, d k • u k))
        {f | ‖f‖ ^ 2 ≤ P} fStar :=
  exists_isMaxOn_quadBall_of_isPositive (isPositive_sum_smul_rankOneOp hc u)
    (mem_range_sum_smul_rankOneOp hc u hcd) hP

end QuadBall

/-! ### Concrete `Fin 2` Witnesses -/

section Witnesses

-- Concrete witness for `boxQuadMax` demonstrating all three clipping regimes: lower clamp `0`,
-- interior optimum `b / a`, and upper clamp `u`, together with the degenerate zero-curvature case.
example :
    boxQuadMax 2 (-3) 5 = 0 ∧
    boxQuadMax 2 4 5 = 2 ∧
    boxQuadMax 2 14 5 = 5 ∧
    boxQuadMax 0 0 5 = 0 ∧
    IsMaxOn (fun x ↦ 2 * (4 : ℝ) * x - 2 * x ^ 2) (Set.Icc 0 5) (boxQuadMax 2 4 5) := by
  refine ⟨?_, ?_, ?_, boxQuadMax_zero_zero (by norm_num),
    isMaxOn_boxQuadMax (by norm_num) 4 (by norm_num)⟩
  · rw [boxQuadMax_def]
    norm_num
  · rw [boxQuadMax_def]
    norm_num
  · rw [boxQuadMax_def]
    norm_num

-- Concrete `Fin 2` witness for ball-constrained Hermitian quadratic maximization demonstrating
-- a singular positive-semidefinite operator `A` (`c = ![2, 0]`) with `b ∈ range A` (`d = ![3, 0]`)
-- and both the interior (`η = 0` at `P = 4`) and boundary (`η > 0` at `P = 1`) KKT regimes.
example :
    ∃ (c : Fin 2 → ℝ) (u : Fin 2 → EuclideanSpace ℂ (Fin 2)) (d : Fin 2 → ℂ)
      (fInt fBnd : EuclideanSpace ℂ (Fin 2)) (ηInt ηBnd : ℝ),
      (∀ k, 0 ≤ c k) ∧ (∀ k, c k = 0 → d k = 0) ∧
      ‖fInt‖ ^ 2 < 4 ∧ ηInt = 0 ∧
      ((∑ k, (c k : ℂ) • rankOneOp (u k)) +
        (ηInt : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) fInt =
          (∑ k, d k • u k) ∧
      IsMaxOn (quadBallObj (∑ k, (c k : ℂ) • rankOneOp (u k)) (∑ k, d k • u k))
        {f | ‖f‖ ^ 2 ≤ 4} fInt ∧
      ‖fBnd‖ ^ 2 = 1 ∧ 0 < ηBnd ∧
      ((∑ k, (c k : ℂ) • rankOneOp (u k)) +
        (ηBnd : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) fBnd =
          (∑ k, d k • u k) ∧
      IsMaxOn (quadBallObj (∑ k, (c k : ℂ) • rankOneOp (u k)) (∑ k, d k • u k))
        {f | ‖f‖ ^ 2 ≤ 1} fBnd := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let c : Fin 2 → ℝ := ![2, 0]
  let u : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![e0, e1]
  let d : Fin 2 → ℂ := ![3, 0]
  let fInt : EuclideanSpace ℂ (Fin 2) := ((3 / 2 : ℝ) : ℂ) • e0
  let fBnd : EuclideanSpace ℂ (Fin 2) := e0
  have hc : ∀ k, 0 ≤ c k := fun k ↦ by fin_cases k <;> norm_num [c]
  have hcd : ∀ k, c k = 0 → d k = 0 := fun k hk ↦ by
    fin_cases k
    · norm_num [c] at hk
    · rfl
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he00 : ⟪e0, e0⟫_ℂ = 1 := by simp [e0]
  have hfInt_norm : ‖fInt‖ ^ 2 < 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), he0_norm]
    norm_num
  have hfBnd_norm : ‖fBnd‖ ^ 2 = 1 := by
    rw [he0_norm, one_pow]
  have hb_eq : (∑ k, d k • u k) = (3 : ℂ) • e0 := by
    rw [Fin.sum_univ_two]
    simp [d, u]
  have hA_apply : ∀ v : EuclideanSpace ℂ (Fin 2),
      (∑ k, (c k : ℂ) • rankOneOp (u k)) v = (2 : ℂ) • (⟪e0, v⟫_ℂ • e0) := by
    intro v
    rw [sum_apply, Fin.sum_univ_two]
    simp [c, u, rankOneOp_apply]
  have hstat_int : ((∑ k, (c k : ℂ) • rankOneOp (u k)) +
      (0 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) fInt =
        (∑ k, d k • u k) := by
    rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, zero_smul, add_zero, hA_apply, hb_eq]
    simp only [fInt, inner_smul_right, he00, mul_one, smul_smul]
    norm_num
  have hstat_bnd : ((∑ k, (c k : ℂ) • rankOneOp (u k)) +
      ((1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) fBnd =
        (∑ k, d k • u k) := by
    rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, Complex.ofReal_one, one_smul,
      hA_apply, hb_eq]
    simp only [fBnd, he00, one_smul]
    module
  have hApos := isPositive_sum_smul_rankOneOp hc u
  refine ⟨c, u, d, fInt, fBnd, 0, 1, hc, hcd, hfInt_norm, rfl, hstat_int,
    isMaxOn_quadBall_of_kkt hApos hfInt_norm.le le_rfl hstat_int (by simp),
    hfBnd_norm, one_pos, hstat_bnd,
    isMaxOn_quadBall_of_kkt hApos hfBnd_norm.le one_pos.le hstat_bnd (by simp [hfBnd_norm])⟩

end Witnesses

end PaperLib.Optimization.FractionalProgramming
