module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Trace

/-!
# Eigenbasis Trace Identities and Symmetric Quadratic Trace Inequalities

This module develops trace formulas for linear endomorphisms admitting an eigenbasis, quadratic
trace nonnegativity and Cauchy--Schwarz bounds for symmetric endomorphisms on real inner product
spaces, eigenvalue and trace formulas for operators of the form `½ (U² - id)`, and norm
perturbation bounds for `(U - id) ∘ B` on rank-one operators.

## Main declarations

* `LinearMap.trace_of_eigenbasis`: trace of a real linear endomorphism equals the sum of its
  eigenvalues over any finite eigenbasis.
* `LinearMap.trace_mul_self_of_eigenbasis`: trace of `A * A` equals the sum of squared eigenvalues
  over any finite eigenbasis.
* `LinearMap.trace_sq_and_sq_trace_of_eigenbasis`: explicit 2-dimensional formulas for
  `(trace A)²` and `trace (A * A)` in an eigenbasis.
* `LinearMap.trace_mul_self_nonneg`: nonnegativity of `trace (A * A)` for symmetric endomorphisms
  on finite-dimensional real inner product spaces.
* `LinearMap.sq_trace_le_two_mul_trace_mul_self`: the 2-dimensional inequality
  `(trace A)² ≤ 2 * trace (A * A)` for symmetric endomorphisms.
* `LinearMap.quadratic_trace_nonneg`: nonnegativity of
  `(1 - ν) * trace (A * A) + ν * (trace A)²` on 2-dimensional inner product spaces for
  `-1 < ν < 1`.
* `LinearMap.eigenvalue_half_sq_sub_one`: if `U` acts diagonally on an orthonormal basis `w` with
  eigenvalues `λᵢ`, then `E = (1 / 2 : ℝ) • (U * U - LinearMap.id)` acts diagonally on `w` with
  eigenvalues `(1 / 2 : ℝ) * (λᵢ ^ 2 - 1)`.
* `LinearMap.uniaxial_trace_sq_eq`: in dimension 2 with `λ₀` and `λ₁ = 1`, both `trace (E * E)`
  and `(trace E)²` equal `(λ₀ ^ 2 - 1) ^ 2 / 4`.
* `LinearMap.rankOne_sub_id_apply`, `LinearMap.rankOne_sub_id_eq_zero_of_aligned`,
  `LinearMap.norm_rankOne_sub_id_le`: expansion, alignment vanishing, and norm stability bounds
  for `(U - LinearMap.id) (B Y)` on a rank-one operator `B Y = (C * ⟪Y, E_dir⟫) • E_dir`.

## Formalization notes

None.

## References

* Alastair L Gregory, Anurag Agarwal, Joan Lasenby, *Using geometric algebra to represent
  curvature in shell theory with applications to Starling resistors*, arXiv:1710.11542 (2017)
  (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

universe u v

namespace LinearMap

section EigenbasisTraces

/-- The trace of a linear endomorphism on a real vector space admitting a finite eigenbasis `b`
equals the sum of its eigenvalues. -/
theorem trace_of_eigenbasis {W : Type u} {ι : Type v} [AddCommGroup W] [Module ℝ W]
    [Fintype ι] (b : Module.Basis ι ℝ W) (A : Module.End ℝ W)
    (α : ι → ℝ) (hA : ∀ i, A (b i) = α i • b i) :
    LinearMap.trace ℝ W A = ∑ i, α i := by
  classical
  have : FiniteDimensional ℝ W := Module.Basis.finiteDimensional_of_finite b
  rw [LinearMap.trace_eq_matrix_trace ℝ b A, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hA i, map_smul, b.repr_self,
    smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- The trace of `A * A` for a linear endomorphism admitting a finite eigenbasis `b` equals the
sum of the squares of its eigenvalues. -/
theorem trace_mul_self_of_eigenbasis {W : Type u} {ι : Type v} [AddCommGroup W] [Module ℝ W]
    [Fintype ι] (b : Module.Basis ι ℝ W) (A : Module.End ℝ W)
    (α : ι → ℝ) (hA : ∀ i, A (b i) = α i • b i) :
    LinearMap.trace ℝ W (A * A) = ∑ i, α i ^ 2 := by
  have hA2 : ∀ i, (A * A) (b i) = (α i ^ 2) • b i := fun i ↦ by
    change A (A (b i)) = (α i ^ 2) • b i
    rw [hA i, map_smul, hA i, smul_smul, sq]
  exact trace_of_eigenbasis b (A * A) (fun i ↦ α i ^ 2) hA2

/-- For a linear endomorphism diagonal in a 2-dimensional eigenbasis `b` with eigenvalues
`α 0, α 1`, `(trace A)² = α 0 ^ 2 + 2 * α 0 * α 1 + α 1 ^ 2` and
`trace (A * A) = α 0 ^ 2 + α 1 ^ 2`. -/
theorem trace_sq_and_sq_trace_of_eigenbasis {W : Type u} [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin 2) ℝ W) (A : Module.End ℝ W) (α : Fin 2 → ℝ)
    (hA : ∀ i, A (b i) = α i • b i) :
    (LinearMap.trace ℝ W A) ^ 2 = α 0 ^ 2 + 2 * α 0 * α 1 + α 1 ^ 2 ∧
      LinearMap.trace ℝ W (A * A) = α 0 ^ 2 + α 1 ^ 2 := by
  have htr : LinearMap.trace ℝ W A = α 0 + α 1 := by
    simpa only [Fin.sum_univ_two] using trace_of_eigenbasis b A α hA
  have htr2 : LinearMap.trace ℝ W (A * A) = α 0 ^ 2 + α 1 ^ 2 := by
    simpa only [Fin.sum_univ_two] using trace_mul_self_of_eigenbasis b A α hA
  exact ⟨by rw [htr]; ring, htr2⟩

end EigenbasisTraces

section SymmetricTraceInequalities

/-- For a symmetric endomorphism `A` on a finite-dimensional real inner product space,
`trace (A * A)` is nonnegative. -/
theorem trace_mul_self_nonneg {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {A : Module.End ℝ W} (hA : A.IsSymmetric) :
    0 ≤ LinearMap.trace ℝ W (A * A) := by
  let b := stdOrthonormalBasis ℝ W
  rw [LinearMap.trace_eq_sum_inner (A * A) b]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [mul_apply_eq_comp, ← hA (b i) (A (b i)), real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- For a symmetric endomorphism `A` on a 2-dimensional real inner product space,
`(trace A)² ≤ 2 * trace (A * A)`. -/
theorem sq_trace_le_two_mul_trace_mul_self {W : Type u} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = 2)
    {A : Module.End ℝ W} (hA : A.IsSymmetric) :
    (LinearMap.trace ℝ W A) ^ 2 ≤ 2 * LinearMap.trace ℝ W (A * A) := by
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
  rw [LinearMap.trace_eq_sum_inner A b, LinearMap.trace_eq_sum_inner (A * A) b]
  simp only [Fin.sum_univ_two]
  have hnorm : ∀ i, ⟪b i, A (b i)⟫ ^ 2 ≤ ⟪b i, (A * A) (b i)⟫ := fun i ↦ by
    have hle : |⟪b i, A (b i)⟫| ≤ ‖b i‖ * ‖A (b i)‖ := abs_real_inner_le_norm (b i) (A (b i))
    rw [b.orthonormal.1 i, one_mul] at hle
    have hsq : ⟪b i, A (b i)⟫ ^ 2 ≤ ‖A (b i)‖ ^ 2 := by
      rw [← sq_abs ⟪b i, A (b i)⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    rwa [← real_inner_self_eq_norm_sq, hA (b i) (A (b i)), ← mul_apply_eq_comp] at hsq
  nlinarith [sq_nonneg (⟪b 0, A (b 0)⟫ - ⟪b 1, A (b 1)⟫), hnorm 0, hnorm 1]

/-- For a symmetric endomorphism `A` on a 2-dimensional real inner product space and parameter
`-1 < ν < 1`, the quadratic trace form `(1 - ν) * trace (A * A) + ν * (trace A)²` is
nonnegative. -/
theorem quadratic_trace_nonneg {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = 2) {ν : ℝ}
    (hν1 : -1 < ν) (hν2 : ν < 1) {A : Module.End ℝ W} (hA : A.IsSymmetric) :
    0 ≤ (1 - ν) * LinearMap.trace ℝ W (A * A) + ν * (LinearMap.trace ℝ W A) ^ 2 := by
  have htr2 : 0 ≤ LinearMap.trace ℝ W (A * A) := trace_mul_self_nonneg hA
  by_cases hν0 : 0 ≤ ν
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hν2.le) htr2) (mul_nonneg hν0 (sq_nonneg _))
  · have hνneg : ν ≤ 0 := (not_le.mp hν0).le
    have hsq := sq_trace_le_two_mul_trace_mul_self hdim hA
    have hmul : ν * (2 * LinearMap.trace ℝ W (A * A)) ≤ ν * (LinearMap.trace ℝ W A) ^ 2 :=
      mul_le_mul_of_nonpos_left hsq hνneg
    have hpos : 0 ≤ (1 + ν) * LinearMap.trace ℝ W (A * A) :=
      mul_nonneg (by linarith) htr2
    linarith

end SymmetricTraceInequalities

section HalfSquareSubId

/-- If `U` acts diagonally on an orthonormal basis `w` with eigenvalues `lam i`, then
`E = (1 / 2 : ℝ) • (U * U - LinearMap.id)` acts diagonally on `w` with eigenvalues
`(1 / 2 : ℝ) * (lam i ^ 2 - 1)`. -/
theorem eigenvalue_half_sq_sub_one {W : Type u} {ι : Type v} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [Fintype ι] (w : OrthonormalBasis ι ℝ W)
    (U E : Module.End ℝ W) (lam : ι → ℝ)
    (hU : ∀ i, U (w i) = lam i • w i)
    (hE : E = (1 / 2 : ℝ) • (U * U - LinearMap.id)) (i : ι) :
    E (w i) = ((1 / 2 : ℝ) * (lam i ^ 2 - 1)) • w i := by
  rw [hE, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
  change (1 / 2 : ℝ) • (U (U (w i)) - w i) = _
  rw [hU i, map_smul, hU i, smul_smul, ← sq,
    show lam i ^ 2 • w i - w i = (lam i ^ 2 - 1) • w i by rw [sub_smul, one_smul], smul_smul]

/-- For `E = (1 / 2 : ℝ) • (U * U - LinearMap.id)` in a 2-dimensional orthonormal eigenbasis `w`
of `U` with `lam 0 = lam₀` and `lam 1 = 1`, both `trace (E * E)` and `(trace E)²` equal
`(lam₀ ^ 2 - 1) ^ 2 / 4`. -/
theorem uniaxial_trace_sq_eq {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : OrthonormalBasis (Fin 2) ℝ W) (U E : Module.End ℝ W) (lam : Fin 2 → ℝ) (lam₀ : ℝ)
    (hU : ∀ i, U (w i) = lam i • w i) (hE : E = (1 / 2 : ℝ) • (U * U - LinearMap.id))
    (h0 : lam 0 = lam₀) (h1 : lam 1 = 1) :
    LinearMap.trace ℝ W (E * E) = (lam₀ ^ 2 - 1) ^ 2 / 4 ∧
      (LinearMap.trace ℝ W E) ^ 2 = (lam₀ ^ 2 - 1) ^ 2 / 4 := by
  have hE_basis : ∀ i : Fin 2,
      E (w.toBasis i) = ((1 / 2 : ℝ) * (lam i ^ 2 - 1)) • w.toBasis i := fun i ↦ by
    simpa only [OrthonormalBasis.coe_toBasis] using
      eigenvalue_half_sq_sub_one w U E lam hU hE i
  obtain ⟨hsq, htr2⟩ := trace_sq_and_sq_trace_of_eigenbasis w.toBasis E
    (fun i ↦ (1 / 2 : ℝ) * (lam i ^ 2 - 1)) hE_basis
  rw [h0, h1] at hsq htr2
  exact ⟨by rw [htr2]; ring, by rw [hsq]; ring⟩

end HalfSquareSubId

section RankOnePerturbation

private lemma repr_two_eq {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : OrthonormalBasis (Fin 2) ℝ W) (x : W) :
    x = ⟪x, w 0⟫ • w 0 + ⟪x, w 1⟫ • w 1 := by
  have h := (w.sum_repr' x).symm
  rwa [Fin.sum_univ_two, real_inner_comm x (w 0), real_inner_comm x (w 1)] at h

/-- Action of `U - LinearMap.id` on a rank-one operator `B Y = (C * ⟪Y, E_dir⟫) • E_dir`
expanded in a 2-dimensional orthonormal eigenbasis `w` of `U`. -/
theorem rankOne_sub_id_apply {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : OrthonormalBasis (Fin 2) ℝ W) (U B : Module.End ℝ W) (lam : Fin 2 → ℝ)
    (E_dir : W) (C : ℝ) (hU : ∀ i, U (w i) = lam i • w i)
    (hB : ∀ Y, B Y = (C * ⟪Y, E_dir⟫) • E_dir) (Y : W) :
    (U - (LinearMap.id : Module.End ℝ W)) (B Y) =
      (C * ⟪Y, E_dir⟫) •
        ((lam 0 * ⟪E_dir, w 0⟫) • w 0 + (lam 1 * ⟪E_dir, w 1⟫) • w 1 - E_dir) := by
  rw [LinearMap.sub_apply, LinearMap.id_apply, hB Y, map_smul, ← smul_sub]
  congr 1
  conv_lhs => lhs; rw [repr_two_eq w E_dir]
  rw [map_add, map_smul, map_smul, hU 0, hU 1, smul_smul, smul_smul,
    mul_comm (⟪E_dir, w 0⟫) (lam 0), mul_comm (⟪E_dir, w 1⟫) (lam 1)]

/-- When `E_dir` is orthogonal to `w 0` and `lam 1 = 1`, `(U - LinearMap.id) (B Y)` vanishes
identically for `B Y = (C * ⟪Y, E_dir⟫) • E_dir`. -/
theorem rankOne_sub_id_eq_zero_of_aligned {W : Type u} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (w : OrthonormalBasis (Fin 2) ℝ W) (U B : Module.End ℝ W)
    (lam : Fin 2 → ℝ) (E_dir : W) (C : ℝ) (hU : ∀ i, U (w i) = lam i • w i)
    (hB : ∀ Y, B Y = (C * ⟪Y, E_dir⟫) • E_dir)
    (h0 : ⟪E_dir, w 0⟫ = 0) (hlam1 : lam 1 = 1) (Y : W) :
    (U - (LinearMap.id : Module.End ℝ W)) (B Y) = 0 := by
  rw [rankOne_sub_id_apply w U B lam E_dir C hU hB Y]
  have hE : E_dir = ⟪E_dir, w 1⟫ • w 1 := by
    have h := repr_two_eq w E_dir
    rwa [h0, zero_smul, zero_add] at h
  rw [h0, mul_zero, zero_smul, zero_add, hlam1, one_mul, ← hE, sub_self, smul_zero]

/-- Norm stability bounds for `(U - LinearMap.id) (B Y)` when `‖E_dir‖ = 1` and
`B Y = (C * ⟪Y, E_dir⟫) • E_dir`. -/
theorem norm_rankOne_sub_id_le {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : OrthonormalBasis (Fin 2) ℝ W) (U B : Module.End ℝ W) (lam : Fin 2 → ℝ)
    (E_dir : W) (C : ℝ) (hE_norm : ‖E_dir‖ = 1) (hU : ∀ i, U (w i) = lam i • w i)
    (hB : ∀ Y, B Y = (C * ⟪Y, E_dir⟫) • E_dir) (Y : W) :
    ‖(U - (LinearMap.id : Module.End ℝ W)) (B Y)‖ ≤
        |C| * ‖Y‖ * (|lam 0 - 1| * |⟪E_dir, w 0⟫| + |lam 1 - 1|) ∧
      ‖(U - (LinearMap.id : Module.End ℝ W)) (B Y)‖ ≤
        |C| * ‖Y‖ * (|lam 0 - 1| * ‖w 1 - E_dir‖ + |lam 1 - 1|) := by
  have hdecomp :
      (lam 0 * ⟪E_dir, w 0⟫) • w 0 + (lam 1 * ⟪E_dir, w 1⟫) • w 1 - E_dir =
        ((lam 0 - 1) * ⟪E_dir, w 0⟫) • w 0 + ((lam 1 - 1) * ⟪E_dir, w 1⟫) • w 1 := by
    conv_lhs => rhs; rw [repr_two_eq w E_dir]
    module
  have hnorm_w0 : ‖w 0‖ = 1 := w.orthonormal.1 0
  have hnorm_w1 : ‖w 1‖ = 1 := w.orthonormal.1 1
  have hYE : |⟪Y, E_dir⟫| ≤ ‖Y‖ := by
    calc |⟪Y, E_dir⟫| ≤ ‖Y‖ * ‖E_dir‖ := abs_real_inner_le_norm Y E_dir
      _ = ‖Y‖ := by rw [hE_norm, mul_one]
  have hEw1 : |⟪E_dir, w 1⟫| ≤ 1 := by
    calc |⟪E_dir, w 1⟫| ≤ ‖E_dir‖ * ‖w 1‖ := abs_real_inner_le_norm E_dir (w 1)
      _ = 1 := by rw [hE_norm, hnorm_w1, mul_one]
  have hvec :
      ‖((lam 0 - 1) * ⟪E_dir, w 0⟫) • w 0 + ((lam 1 - 1) * ⟪E_dir, w 1⟫) • w 1‖ ≤
        |lam 0 - 1| * |⟪E_dir, w 0⟫| + |lam 1 - 1| := by
    calc ‖((lam 0 - 1) * ⟪E_dir, w 0⟫) • w 0 + ((lam 1 - 1) * ⟪E_dir, w 1⟫) • w 1‖
        ≤ ‖((lam 0 - 1) * ⟪E_dir, w 0⟫) • w 0‖ + ‖((lam 1 - 1) * ⟪E_dir, w 1⟫) • w 1‖ :=
          norm_add_le _ _
      _ = |lam 0 - 1| * |⟪E_dir, w 0⟫| + |lam 1 - 1| * |⟪E_dir, w 1⟫| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hnorm_w0, hnorm_w1,
            mul_one, mul_one, abs_mul, abs_mul]
      _ ≤ |lam 0 - 1| * |⟪E_dir, w 0⟫| + |lam 1 - 1| * 1 := by gcongr
      _ = |lam 0 - 1| * |⟪E_dir, w 0⟫| + |lam 1 - 1| := by rw [mul_one]
  have hfirst :
      ‖(U - (LinearMap.id : Module.End ℝ W)) (B Y)‖ ≤
        |C| * ‖Y‖ * (|lam 0 - 1| * |⟪E_dir, w 0⟫| + |lam 1 - 1|) := by
    rw [rankOne_sub_id_apply w U B lam E_dir C hU hB Y, hdecomp, norm_smul,
      Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (by gcongr) hvec (norm_nonneg _) (by positivity)
  refine ⟨hfirst, ?_⟩
  have hdist : |⟪E_dir, w 0⟫| ≤ ‖w 1 - E_dir‖ := by
    have hle := abs_real_inner_le_norm (w 1 - E_dir) (w 0)
    rwa [inner_sub_left, w.orthonormal.2 (by decide), zero_sub, abs_neg, hnorm_w0, mul_one] at hle
  exact le_trans hfirst (by gcongr)

end RankOnePerturbation

end LinearMap
