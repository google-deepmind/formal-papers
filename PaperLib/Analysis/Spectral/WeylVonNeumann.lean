module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import PaperLib.Analysis.Fredholm.CalkinAlgebra
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal
import TauCeti.MeasureTheory.Function.BoundedBorel.Exponential

/-!
# The Weyl--von Neumann Theorem

This module develops bounded diagonal operators on complex Hilbert spaces and proves the
Weyl--von Neumann theorem for both bounded self-adjoint operators and unitary operators on
separable complex Hilbert spaces.

A bounded operator $T \in \mathcal{B}(H)$ on a complex Hilbert space is *diagonal*
(`ContinuousLinearMap.IsDiagonalOperator`) if $H$ admits a Hilbert basis consisting of
eigenvectors of $T$. Every compact normal operator and every finite-dimensional self-adjoint
operator is diagonal, and diagonality is preserved by scalar multiplication, adjoints, unitary
conjugation, finite $\ell^2$-direct sums, and the Banach-algebra exponential.

The Weyl--von Neumann theorem shows that on a separable complex Hilbert space, every bounded
self-adjoint operator $T$ admits, for each $\varepsilon > 0$, a decomposition $T = D + K$ with $D$
self-adjoint and diagonal and $K$ self-adjoint and compact with $\|K\| < \varepsilon$. The proof
uses the spectral projection-valued measure of a self-adjoint operator to isolate, at each
inductive stage, a finite-dimensional subspace containing a prescribed vector that reduces a
small finite-rank self-adjoint perturbation. Applying the self-adjoint theorem to a bounded
Borel logarithm $A = \arg(U)$ of a unitary operator $U$ and exponentiating via the Calkin
$*$-homomorphism yields the unitary Weyl--von Neumann theorem: $U = D + K$ with $D$ unitary and
diagonal and $K$ compact with $\|K\| < \varepsilon$.

## Main declarations

* `ContinuousLinearMap.IsDiagonalOperator`, `ContinuousLinearMap.isDiagonalOperator_def`,
  `ContinuousLinearMap.isDiagonalOperator_of_hilbertBasis`,
  `ContinuousLinearMap.isDiagonalOperator_iff_exists_hilbertBasis_nat`: diagonal operators on
  complex Hilbert spaces and their natural-number basis characterization on separable
  infinite-dimensional spaces.
* `ContinuousLinearMap.isDiagonalOperator_of_isCompactOperator_isStarNormal`,
  `ContinuousLinearMap.isDiagonalOperator_of_isSelfAdjoint_finiteDimensional`,
  `ContinuousLinearMap.isDiagonalOperator_zero`, `ContinuousLinearMap.isDiagonalOperator_one`,
  `ContinuousLinearMap.IsDiagonalOperator.smul`, `ContinuousLinearMap.IsDiagonalOperator.adjoint`,
  `ContinuousLinearMap.IsDiagonalOperator.isStarNormal`,
  `ContinuousLinearMap.IsDiagonalOperator.conj`,
  `ContinuousLinearMap.IsDiagonalOperator.piLpDirectSum`,
  `ContinuousLinearMap.IsDiagonalOperator.exp`,
  `ContinuousLinearMap.opNorm_le_of_hilbertBasis_apply_eq_smul`,
  `ContinuousLinearMap.IsDiagonalOperator.opNorm_le_of_forall_norm_le`: spectral examples,
  closure properties, exponential action, and eigenvalue operator-norm bounds for diagonal
  operators.
* `ContinuousLinearMap.exists_finiteDim_reducing_sub_finiteRank`: single-step finite-rank
  self-adjoint perturbation isolating a finite-dimensional reducing subspace containing a given
  vector.
* `IsSelfAdjoint.exists_isDiagonalOperator_add_isCompactOperator`: the Weyl--von Neumann theorem
  for bounded self-adjoint operators on separable complex Hilbert spaces.
* `ContinuousLinearMap.exists_isDiagonalOperator_add_isCompactOperator_of_unitary`: the
  Weyl--von Neumann theorem for unitary operators on separable complex Hilbert spaces.
* `ContinuousLinearMap.isDiagonalOperator_diagonalCLM`,
  `ContinuousLinearMap.exists_isDiagonalOperator_l2`,
  `ContinuousLinearMap.not_isDiagonalOperator_jordanShiftFinTwo`,
  `ContinuousLinearMap.exists_not_isDiagonalOperator`: positive and negative non-vacuity
  witnesses.

## References

* Vladimir Müller, Yuri Tomilov, *On regularity of compressions and diagonals of operator
  functions*, arXiv:2512.15467 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal InnerProductSpace ComplexConjugate lp

universe u

namespace ContinuousLinearMap

section DiagonalOperators

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded linear operator `T` on a complex Hilbert space `H` is *diagonal* if there exists a
Hilbert basis of `H` consisting of eigenvectors of `T`. -/
def IsDiagonalOperator (T : H →L[ℂ] H) : Prop :=
  ∃ (s : Set H) (b : HilbertBasis s ℂ H) (d : s → ℂ),
    ⇑b = ((↑) : s → H) ∧ ∀ i : s, T (b i) = d i • b i

/-- Definitional characterization of `ContinuousLinearMap.IsDiagonalOperator`. -/
theorem isDiagonalOperator_def (T : H →L[ℂ] H) :
    T.IsDiagonalOperator ↔
      ∃ (s : Set H) (b : HilbertBasis s ℂ H) (d : s → ℂ),
        ⇑b = ((↑) : s → H) ∧ ∀ i : s, T (b i) = d i • b i :=
  Iff.rfl

private lemma countable_of_orthonormal_separable [TopologicalSpace.SeparableSpace H]
    {ι : Type*} {v : ι → H} (hv : Orthonormal ℂ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i ↦ Metric.ball (v i) (1 / 2)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  change Disjoint (Metric.ball (v i) (1 / 2)) (Metric.ball (v j) (1 / 2))
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hdist_lt : dist (v i) (v j) < 1 := by
    calc dist (v i) (v j) ≤ dist (v i) z + dist z (v j) := dist_triangle _ _ _
      _ = dist z (v i) + dist z (v j) := by rw [dist_comm]
      _ < 1 / 2 + 1 / 2 := add_lt_add hzi hzj
      _ = 1 := by norm_num
  have hdist_sq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (v i) (-v j)
        (by rw [inner_neg_right, hv.2 hij, neg_zero]),
      norm_neg, hv.1 i, hv.1 j]
    norm_num
  nlinarith [dist_nonneg (x := v i) (y := v j)]

/-- A scalar multiple of a diagonal operator is diagonal. -/
theorem IsDiagonalOperator.smul {T : H →L[ℂ] H} (hT : T.IsDiagonalOperator) (c : ℂ) :
    (c • T).IsDiagonalOperator := by
  obtain ⟨s, b, d, hb, hd⟩ := hT
  exact ⟨s, b, fun i ↦ c * d i, hb, fun i ↦ by simp [hd i, mul_smul]⟩

section CompleteDiagonal

variable [CompleteSpace H]

private noncomputable def reindexHilbertBasis {ι κ : Type*} (b : HilbertBasis ι ℂ H)
    (e : ι ≃ κ) : HilbertBasis κ ℂ H :=
  HilbertBasis.mk (b.orthonormal.comp e.symm e.symm.injective) (by
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]; exact b.dense_span.ge)

private lemma reindexHilbertBasis_apply {ι κ : Type*} (b : HilbertBasis ι ℂ H)
    (e : ι ≃ κ) (k : κ) : reindexHilbertBasis b e k = b (e.symm k) :=
  congrFun (HilbertBasis.coe_mk (b.orthonormal.comp e.symm e.symm.injective) _) k

/-- An operator diagonalized by a Hilbert basis indexed by an arbitrary type `ι` is diagonal. -/
theorem isDiagonalOperator_of_hilbertBasis {ι : Type*} {T : H →L[ℂ] H}
    (b : HilbertBasis ι ℂ H) (d : ι → ℂ) (hT : ∀ i, T (b i) = d i • b i) :
    T.IsDiagonalOperator := by
  let e : ι ≃ Set.range b := Equiv.ofInjective b b.orthonormal.linearIndependent.injective
  refine ⟨Set.range b, reindexHilbertBasis b e, fun x ↦ d (e.symm x), ?_, fun x ↦ ?_⟩
  · ext x; rw [reindexHilbertBasis_apply]; exact congrArg Subtype.val (e.apply_symm_apply x)
  · rw [reindexHilbertBasis_apply]; exact hT (e.symm x)

/-- On a separable infinite-dimensional complex Hilbert space, a bounded operator is diagonal if
and only if it is diagonalized by a Hilbert basis indexed by `ℕ`. -/
theorem isDiagonalOperator_iff_exists_hilbertBasis_nat [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    T.IsDiagonalOperator ↔
      ∃ (b : HilbertBasis ℕ ℂ H) (d : ℕ → ℂ), ∀ n, T (b n) = d n • b n := by
  refine ⟨fun ⟨s, b, d, _, hd⟩ ↦ ?_, fun ⟨b, d, hd⟩ ↦ isDiagonalOperator_of_hilbertBasis b d hd⟩
  have hcount : Countable s := countable_of_orthonormal_separable b.orthonormal
  have hinf_s : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Finite s := hfin
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have hspan_top : Submodule.span ℂ (Set.range b) = ⊤ := by
      have hcl : (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤ := b.dense_span
      rwa [Submodule.topologicalClosure_eq_self] at hcl
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := hspan_top ▸ inferInstance
    exact hinf (Module.Finite.equiv Submodule.topEquiv)
  have : Infinite s := hinf_s
  have : Encodable s := Encodable.ofCountable s
  have : Denumerable s := Denumerable.ofEncodableOfInfinite s
  let e : s ≃ ℕ := Denumerable.eqv s
  exact ⟨reindexHilbertBasis b e, fun n ↦ d (e.symm n), fun n ↦ by
    rw [reindexHilbertBasis_apply]; exact hd (e.symm n)⟩

omit [CompleteSpace H] in
/-- Diagonality is preserved under unitary conjugation by a linear isometric equivalence. -/
theorem IsDiagonalOperator.conj {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : H →L[ℂ] H} (hT : T.IsDiagonalOperator)
    (e : H ≃ₗᵢ[ℂ] K) :
    ((e : H →L[ℂ] K) ∘L T ∘L (e.symm : K →L[ℂ] H)).IsDiagonalOperator := by
  obtain ⟨s, b, d, _, hd⟩ := hT
  exact isDiagonalOperator_of_hilbertBasis (b.mapₗᵢ e) d fun i ↦ by simp [hd i]

/-- Every compact normal operator on a complex Hilbert space is diagonal. -/
theorem isDiagonalOperator_of_isCompactOperator_isStarNormal {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hN : IsStarNormal T) : T.IsDiagonalOperator := by
  obtain ⟨s, b, d, hb, hev⟩ := hN.exists_hilbertBasis_forall_hasEigenvector hK
  exact ⟨s, b, d, hb, fun i ↦ by simpa [hb] using Module.End.mem_eigenspace_iff.mp (hev i).1⟩

/-- Every bounded self-adjoint operator on a finite-dimensional complex Hilbert space is
diagonal. -/
theorem isDiagonalOperator_of_isSelfAdjoint_finiteDimensional [FiniteDimensional ℂ H]
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) : T.IsDiagonalOperator := by
  have hfin : (T : H →ₗ[ℂ] H).HasFiniteRange := Module.Finite.iff_fg.mp inferInstance
  exact isDiagonalOperator_of_isCompactOperator_isStarNormal hfin.isCompactOperator hT.isStarNormal

/-- The zero operator on a complex Hilbert space is diagonal. -/
theorem isDiagonalOperator_zero : (0 : H →L[ℂ] H).IsDiagonalOperator := by
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℂ H
  exact ⟨s, b, 0, hb, fun i ↦ by simp⟩

/-- The identity operator on a complex Hilbert space is diagonal. -/
theorem isDiagonalOperator_one : (1 : H →L[ℂ] H).IsDiagonalOperator := by
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℂ H
  exact ⟨s, b, 1, hb, fun i ↦ by simp⟩

private lemma adjoint_apply_of_hilbertBasis_apply_eq_smul {ι : Type*} {T : H →L[ℂ] H}
    (b : HilbertBasis ι ℂ H) (d : ι → ℂ) (hT : ∀ i, T (b i) = d i • b i) (i : ι) :
    (ContinuousLinearMap.adjoint T) (b i) = star (d i) • b i := by
  apply b.repr.injective
  ext j
  rw [b.repr_apply_apply, b.repr_apply_apply, adjoint_inner_right, hT j,
    inner_smul_left, inner_smul_right]
  by_cases hji : j = i
  · subst hji; rfl
  · simp [b.orthonormal.2 hji]

/-- The Hilbert-space adjoint of a diagonal operator is diagonal (with conjugated eigenvalues). -/
theorem IsDiagonalOperator.adjoint {T : H →L[ℂ] H} (hT : T.IsDiagonalOperator) :
    (ContinuousLinearMap.adjoint T).IsDiagonalOperator := by
  obtain ⟨s, b, d, hb, hd⟩ := hT
  exact ⟨s, b, fun i ↦ star (d i), hb, adjoint_apply_of_hilbertBasis_apply_eq_smul b d hd⟩

/-- Every diagonal operator on a complex Hilbert space is normal. -/
theorem IsDiagonalOperator.isStarNormal {T : H →L[ℂ] H} (hT : T.IsDiagonalOperator) :
    IsStarNormal T := by
  obtain ⟨s, b, d, _, hd⟩ := hT
  have hadj := adjoint_apply_of_hilbertBasis_apply_eq_smul b d hd
  rw [isStarNormal_iff, commute_iff_eq]
  refine HilbertBasis.ext_inner_apply b b fun i j ↦ ?_
  change ⟪b i, (ContinuousLinearMap.adjoint T) (T (b j))⟫_ℂ =
    ⟪b i, T ((ContinuousLinearMap.adjoint T) (b j))⟫_ℂ
  rw [hd j, hadj j, map_smul, map_smul, hadj j, hd j, smul_smul, smul_smul, mul_comm]

/-- A finite $\ell^2$-direct sum of diagonal operators is diagonal. -/
theorem IsDiagonalOperator.piLpDirectSum {ι : Type*} [Fintype ι]
    {E : ι → Type u} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    {T : ∀ i, E i →L[ℂ] E i} (hT : ∀ i, (T i).IsDiagonalOperator)
    {S : PiLp 2 E →L[ℂ] PiLp 2 E} (hS : ∀ x i, S x i = T i (x i)) :
    S.IsDiagonalOperator := by
  classical
  choose s b d _ hd using hT
  let v : (Σ i : ι, s i) → PiLp 2 E := fun p ↦ PiLp.single 2 p.1 (b p.1 p.2)
  have hv_orth : Orthonormal ℂ v := by
    refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · have hnn : ‖v p‖₊ = ‖b p.1 p.2‖₊ := PiLp.nnNorm_single (p := 2) (β := E) p.1 (b p.1 p.2)
      rw [show ‖v p‖ = ‖b p.1 p.2‖ from congrArg NNReal.toReal hnn, (b p.1).orthonormal.1 p.2]
    · simp only [v, PiLp.inner_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : k = p.1
      · subst h1
        by_cases h2 : p.1 = q.1
        · rcases p with ⟨i, j₁⟩; rcases q with ⟨i', j₂⟩; dsimp at h2 hpq; subst h2
          simpa using (b i).orthonormal.2 (fun h ↦ hpq (by subst h; rfl))
        · simp [Ne.symm h2]
      · simp [h1]
  have hv_span : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; ext i
    have hxi : x i = 0 := by
      apply (b i).repr.injective; ext j
      rw [map_zero, FunLike.coe_zero, Pi.zero_apply, (b i).repr_apply_apply]
      have h0 : ⟪v ⟨i, j⟩, x⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ x).mp hx _ (Submodule.subset_span ⟨⟨i, j⟩, rfl⟩)
      rw [PiLp.inner_apply] at h0
      have hsum : ∑ k : ι, ⟪(v ⟨i, j⟩) k, x k⟫_ℂ = ⟪b i j, x i⟫_ℂ := by
        rw [Finset.sum_eq_single i]
        · simp [v]
        · intro k _ hki; simp [v, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact hsum.symm.trans h0
    simpa using hxi
  let B : HilbertBasis (Σ i : ι, s i) ℂ (PiLp 2 E) :=
    HilbertBasis.mkOfOrthogonalEqBot hv_orth hv_span
  refine isDiagonalOperator_of_hilbertBasis B (fun p ↦ d p.1 p.2) fun p ↦ ?_
  rw [show B p = v p by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]]; ext k; rw [hS (v p) k]
  by_cases hki : k = p.1
  · subst hki; simp [v, hd p.1 p.2]
  · simp [v, hki]

private theorem exp_apply_of_apply_eq_smul (T : H →L[ℂ] H) {v : H} {μ : ℂ} (hv : T v = μ • v) :
    NormedSpace.exp T v = Complex.exp μ • v := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hpow : ∀ n : ℕ, (T ^ n) v = (μ ^ n) • v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]
  have hsum_v : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * μ ^ n) • v) (NormedSpace.exp T v) := by
    refine ((ContinuousLinearMap.apply ℂ H v).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T)).congr_fun fun n ↦ ?_
    simp [hpow n, smul_smul]
  have hsum_exp : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * μ ^ n) (Complex.exp μ) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [smul_eq_mul] using h
  exact hsum_v.unique (hsum_exp.smul_const v)

/-- The Banach-algebra exponential of a diagonal operator is diagonal. -/
theorem IsDiagonalOperator.exp {T : H →L[ℂ] H} (hT : T.IsDiagonalOperator) :
    (NormedSpace.exp T).IsDiagonalOperator := by
  obtain ⟨s, b, d, hb, hd⟩ := hT
  exact ⟨s, b, fun i ↦ Complex.exp (d i), hb, fun i ↦ exp_apply_of_apply_eq_smul T (hd i)⟩

/-- If `T` is diagonal in a Hilbert basis `b` with eigenvalues bounded by `C ≥ 0`, then
`‖T‖ ≤ C`. -/
theorem opNorm_le_of_hilbertBasis_apply_eq_smul {ι : Type*} {T : H →L[ℂ] H}
    (b : HilbertBasis ι ℂ H) (d : ι → ℂ) (hT : ∀ i, T (b i) = d i • b i)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) : ‖T‖ ≤ C := by
  have hadj := adjoint_apply_of_hilbertBasis_apply_eq_smul b d hT
  refine opNorm_le_bound T hC fun x ↦ ?_
  have hTx : HasSum (fun i ↦ ‖⟪b i, T x⟫_ℂ‖ ^ 2) (‖T x‖ ^ 2) := b.hasSum_norm_inner_sq (T x)
  have hx : HasSum (fun i ↦ ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := b.hasSum_norm_inner_sq x
  have hcoeff : ∀ i, ‖⟪b i, T x⟫_ℂ‖ ^ 2 ≤ C ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 := fun i ↦ by
    rw [← adjoint_inner_left, hadj i, inner_smul_left, norm_mul, mul_pow,
      show ‖(starRingEnd ℂ) (star (d i))‖ = ‖d i‖ by simp]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [norm_nonneg (d i)]) (hd i)) (sq_nonneg _)
  have hsq : ‖T x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [mul_pow, ← hTx.tsum_eq, ← (hx.mul_left (C ^ 2)).tsum_eq]
    exact hTx.summable.tsum_le_tsum hcoeff (hx.mul_left (C ^ 2)).summable
  nlinarith [norm_nonneg (T x), mul_nonneg hC (norm_nonneg x)]

/-- If `T` is diagonal and every eigenvalue of `T` has norm at most `C ≥ 0`, then `‖T‖ ≤ C`. -/
theorem IsDiagonalOperator.opNorm_le_of_forall_norm_le {T : H →L[ℂ] H}
    (hT : T.IsDiagonalOperator) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (μ : ℂ) (v : H), v ≠ 0 → T v = μ • v → ‖μ‖ ≤ C) : ‖T‖ ≤ C := by
  obtain ⟨s, b, d, _, hd⟩ := hT
  exact opNorm_le_of_hilbertBasis_apply_eq_smul b d hd hC fun i ↦
    h (d i) (b i) (b.orthonormal.ne_zero i) (hd i)

end CompleteDiagonal

/-- Every bounded diagonal multiplier `lp.diagonalCLM d` on `ℓ²(ι, ℂ)` is a diagonal operator. -/
theorem isDiagonalOperator_diagonalCLM {ι : Type*} (d : ℓ^∞(ι, ℂ)) :
    (lp.diagonalCLM (p := 2) d).IsDiagonalOperator := by
  classical
  let b : HilbertBasis ι ℂ ℓ²(ι, ℂ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ℓ²(ι, ℂ))
  refine isDiagonalOperator_of_hilbertBasis b (fun i ↦ d i) fun i ↦ ?_
  have hbi : b i = lp.single 2 i (1 : ℂ) := by rw [← HilbertBasis.repr_symm_single b i]; rfl
  rw [hbi, lp.diagonalCLM_single, mul_one, ← lp.single_smul, smul_eq_mul, mul_one]

end DiagonalOperators

/-! ### Single-Step Finite-Rank Reducing Perturbation -/

section SingleStep

private lemma proj_biUnion_finset {X W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (P : ProjValMeasure X W) {ι : Type*} (s : Finset ι)
    (B : ι → Set X) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) :
    P.proj (⋃ i ∈ s, B i) (Finset.measurableSet_biUnion s fun i _ ↦ hB i) =
      ∑ i ∈ s, P.proj (B i) (hB i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    exact P.proj_empty
  | @insert a s ha ih =>
    have hdisj_a : Disjoint (B a) (⋃ i ∈ s, B i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj (fun h ↦ ha (h ▸ hi))
    have hU : (⋃ i ∈ insert a s, B i) = B a ∪ ⋃ i ∈ s, B i := by ext x; simp
    rw [P.proj_congr hU _ ((hB a).union (Finset.measurableSet_biUnion s fun i _ ↦ hB i)),
      P.proj_union (hB a) (Finset.measurableSet_biUnion s fun i _ ↦ hB i) hdisj_a,
      ih, Finset.sum_insert ha]

private lemma hasFiniteRange_of_range_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {T : W →L[ℂ] W} {M : Submodule ℂ W}
    [Module.Finite ℂ M] (hle : LinearMap.range (T : W →ₗ[ℂ] W) ≤ M) :
    (T : W →ₗ[ℂ] W).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range]
  have : Module.Finite ℂ (LinearMap.range (T : W →ₗ[ℂ] W)) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact Module.Finite.iff_fg.mp inferInstance

private lemma hasFiniteRange_sum {W ι : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (s : Finset ι) (f : ι → W →L[ℂ] W)
    (hf : ∀ i ∈ s, ((f i : W →L[ℂ] W) : W →ₗ[ℂ] W).HasFiniteRange) :
    ((∑ i ∈ s, f i : W →L[ℂ] W) : W →ₗ[ℂ] W).HasFiniteRange := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, LinearMap.hasFiniteRange_iff_range]
    have hbot : LinearMap.range ((0 : W →L[ℂ] W) : W →ₗ[ℂ] W) = ⊥ := LinearMap.range_zero
    rw [hbot]; exact Submodule.fg_bot
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hA := LinearMap.hasFiniteRange_iff_range.mp (hf a (Finset.mem_insert_self a s))
    have hB := LinearMap.hasFiniteRange_iff_range.mp
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have : Module.Finite ℂ (LinearMap.range (f a : W →ₗ[ℂ] W)) := Module.Finite.iff_fg.mpr hA
    have : Module.Finite ℂ (LinearMap.range ((∑ i ∈ s, f i : W →L[ℂ] W) : W →ₗ[ℂ] W)) :=
      Module.Finite.iff_fg.mpr hB
    exact hasFiniteRange_of_range_le
      (M := LinearMap.range (f a : W →ₗ[ℂ] W) ⊔
        LinearMap.range ((∑ i ∈ s, f i : W →L[ℂ] W) : W →ₗ[ℂ] W))
      (by rintro _ ⟨x, rfl⟩; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩)

private lemma norm_mem_spectrum_le_opNorm {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] {S : W →L[ℂ] W} {z : ℂ}
    (hz : z ∈ spectrum ℂ S) : ‖z‖ ≤ ‖S‖ := by
  have h1 : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ S := by
    rw [spectralRadius]
    exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ quasispectrum ℂ S) ↦ (‖k‖₊ : ℝ≥0∞))
      z (spectrum_subset_quasispectrum ℂ S hz)
  exact_mod_cast h1.trans (spectralRadius_le_eNorm ℂ S)

private lemma borelCalculus_sub_smul_mul_proj {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] {S : W →L[ℂ] W} [IsStarNormal S]
    (hS : IsSelfAdjoint S) {B : Set (spectrum ℂ S)} (hB : MeasurableSet B) {c δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ z ∈ B, |z.val.re - c| ≤ δ) :
    ‖(S - (c : ℂ) • (1 : W →L[ℂ] W)) * S.spectralPVM.proj B hB‖ ≤ δ ∧
      IsSelfAdjoint ((S - (c : ℂ) • (1 : W →L[ℂ] W)) * S.spectralPVM.proj B hB) := by
  classical
  let idSym : BoundedBorelFunction (spectrum ℂ S) := S.spectrumId
  let cSym : BoundedBorelFunction (spectrum ℂ S) :=
    algebraMap ℂ (BoundedBorelFunction (spectrum ℂ S)) (c : ℂ)
  let indSym : BoundedBorelFunction (spectrum ℂ S) := BoundedBorelFunction.indicator B hB 1
  let symR : BoundedBorelFunction (spectrum ℂ S) := (idSym - cSym) * indSym
  have hsymR_apply : ∀ z : spectrum ℂ S, symR z = if z ∈ B then z.val - (c : ℂ) else 0 := fun z ↦ by
    have hmul : symR z = (idSym z - cSym z) * indSym z := rfl
    have hid : idSym z = z.val := by
      dsimp [idSym]; rw [ContinuousLinearMap.spectrumId_apply]
    have hc : cSym z = (c : ℂ) := rfl
    have hind : indSym z = B.indicator (fun _ ↦ (1 : ℂ)) z := by
      dsimp [indSym]; rw [BoundedBorelFunction.indicator_apply]; rfl
    rw [hmul, hid, hc, hind]; by_cases hz : z ∈ B <;> simp [hz]
  have hRop_eq : (S - (c : ℂ) • (1 : W →L[ℂ] W)) * S.spectralPVM.proj B hB =
      S.borelCalculus symR := by
    have h1 : S.borelCalculus idSym = S := S.borelCalculus_spectrumId
    have h2 : S.borelCalculus cSym = (c : ℂ) • (1 : W →L[ℂ] W) := by
      dsimp [cSym]; rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]; rfl
    have h3 : S.borelCalculus indSym = S.spectralPVM.proj B hB := S.borelCalculus_indicator hB
    calc (S - (c : ℂ) • (1 : W →L[ℂ] W)) * S.spectralPVM.proj B hB
        = (S.borelCalculus idSym - S.borelCalculus cSym) * S.borelCalculus indSym := by
          rw [h1, h2, h3]
      _ = S.borelCalculus (idSym - cSym) * S.borelCalculus indSym := by rw [← map_sub]
      _ = S.borelCalculus symR := by rw [← map_mul]
  refine ⟨?_, ?_⟩
  · rw [hRop_eq]
    refine S.norm_borelCalculus_le hδ fun z ↦ ?_
    rw [hsymR_apply z]
    by_cases hz : z ∈ B
    · simp only [hz, ↓reduceIte]
      rw [hS.mem_spectrum_eq_re z.property, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
      exact hbound z hz
    · simp [hz, hδ]
  · rw [isSelfAdjoint_iff, hRop_eq, ← map_star]; congr 1; ext z
    rw [BoundedBorelFunction.star_apply, hsymR_apply z]
    by_cases hz : z ∈ B
    · simp only [hz, ↓reduceIte]
      rw [hS.mem_spectrum_eq_re z.property, ← Complex.ofReal_sub, Complex.star_def,
          Complex.conj_ofReal]
    · simp [hz]

private lemma norm_sum_proj_comm_perturbation_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (P Q E Rop : Fin m → W →L[ℂ] W)
    (hP_sa : ∀ j, IsSelfAdjoint (P j))
    (hP_disj : ∀ {i j}, i ≠ j → P i * P j = 0)
    (hP_sum : ∑ j : Fin m, P j = 1)
    (hQ_sa : ∀ j, IsSelfAdjoint (Q j)) (hE_sa : ∀ j, IsSelfAdjoint (E j))
    (hEQ : ∀ j, E j * Q j = 0) (hQE : ∀ j, Q j * E j = 0)
    (hPE : ∀ j, P j * E j = E j) (hPQ : ∀ j, P j * Q j = Q j)
    (hQE_sum : ∀ j, Q j + E j = P j)
    (hE_norm : ∀ j (v : W), ‖E j v‖ ≤ ‖v‖) (hQ_norm : ∀ j (v : W), ‖Q j v‖ ≤ ‖v‖)
    (hRop_norm : ∀ j, ‖Rop j‖ ≤ δ) :
    ‖∑ j : Fin m, (E j * Rop j * Q j + Q j * Rop j * E j)‖ ≤ δ := by
  let Kj : Fin m → W →L[ℂ] W := fun j ↦ E j * Rop j * Q j + Q j * Rop j * E j
  have hPKj : ∀ j, P j * Kj j = Kj j := fun j ↦ by
    dsimp [Kj]; rw [mul_add, ← mul_assoc, ← mul_assoc, hPE j, ← mul_assoc, ← mul_assoc, hPQ j]
  refine opNorm_le_bound _ hδ fun x ↦ ?_
  have hKj_orth : Pairwise fun i j ↦ ⟪Kj i x, Kj j x⟫_ℂ = 0 := fun i j hij ↦ by
    calc ⟪Kj i x, Kj j x⟫_ℂ = ⟪P i (Kj i x), P j (Kj j x)⟫_ℂ := by
          rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hPKj i, hPKj j]
      _ = ⟪Kj i x, (P i * P j) (Kj j x)⟫_ℂ := by
          rw [mul_apply_eq_comp]; exact (hP_sa i).isSymmetric (Kj i x) (P j (Kj j x))
      _ = 0 := by rw [hP_disj hij, zero_apply, inner_zero_right]
  have hP_orth : Pairwise fun i j ↦ ⟪P i x, P j x⟫_ℂ = 0 := fun i j hij ↦ by
    calc ⟪P i x, P j x⟫_ℂ = ⟪x, (P i * P j) x⟫_ℂ := by
          rw [mul_apply_eq_comp]; exact (hP_sa i).isSymmetric x (P j x)
      _ = 0 := by rw [hP_disj hij, zero_apply, inner_zero_right]
  have hK_sq : ‖(∑ j : Fin m, Kj j) x‖ ^ 2 = ∑ j : Fin m, ‖Kj j x‖ ^ 2 := by
    rw [sum_apply]
    exact TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hKj_orth.set_pairwise _)
  have hP_sq : ∑ j : Fin m, ‖P j x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hP_orth.set_pairwise _),
      show (∑ j : Fin m, P j x) = x by simpa [sum_apply] using DFunLike.congr_fun hP_sum x]
  have hKj_bound : ∀ j : Fin m, ‖Kj j x‖ ^ 2 ≤ δ ^ 2 * ‖P j x‖ ^ 2 := fun j ↦ by
    have h12_orth : ⟪(E j * Rop j * Q j) x, (Q j * Rop j * E j) x⟫_ℂ = 0 := by
      calc ⟪E j (Rop j (Q j x)), Q j (Rop j (E j x))⟫_ℂ
          = ⟪Rop j (Q j x), (E j * Q j) (Rop j (E j x))⟫_ℂ := by
            rw [mul_apply_eq_comp]
            exact (hE_sa j).isSymmetric (Rop j (Q j x)) (Q j (Rop j (E j x)))
        _ = 0 := by rw [hEQ j, zero_apply, inner_zero_right]
    have hQE_orth : ⟪Q j x, E j x⟫_ℂ = 0 := by
      calc ⟪Q j x, E j x⟫_ℂ = ⟪x, (Q j * E j) x⟫_ℂ := by
            rw [mul_apply_eq_comp]; exact (hQ_sa j).isSymmetric x (E j x)
        _ = 0 := by rw [hQE j, zero_apply, inner_zero_right]
    have hpyth1 : ‖Kj j x‖ ^ 2 =
        ‖(E j * Rop j * Q j) x‖ ^ 2 + ‖(Q j * Rop j * E j) x‖ ^ 2 := by
      dsimp [Kj]; rw [add_apply, sq, sq, sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h12_orth
    have hpyth2 : ‖Q j x‖ ^ 2 + ‖E j x‖ ^ 2 = ‖P j x‖ ^ 2 := by
      rw [← show Q j x + E j x = P j x by
        simpa [add_apply] using DFunLike.congr_fun (hQE_sum j) x, sq, sq, sq]
      exact (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hQE_orth).symm
    have hb1 : ‖(E j * Rop j * Q j) x‖ ≤ δ * ‖Q j x‖ :=
      (hE_norm j _).trans ((le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hRop_norm j) (norm_nonneg _)))
    have hb2 : ‖(Q j * Rop j * E j) x‖ ≤ δ * ‖E j x‖ :=
      (hQ_norm j _).trans ((le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hRop_norm j) (norm_nonneg _)))
    have hnn1 := norm_nonneg ((E j * Rop j * Q j) x)
    have hnn2 := norm_nonneg ((Q j * Rop j * E j) x)
    have hnn1' : 0 ≤ δ * ‖Q j x‖ := mul_nonneg hδ (norm_nonneg _)
    have hnn2' : 0 ≤ δ * ‖E j x‖ := mul_nonneg hδ (norm_nonneg _)
    have hsq1 : ‖(E j * Rop j * Q j) x‖ ^ 2 ≤ (δ * ‖Q j x‖) ^ 2 := by nlinarith
    have hsq2 : ‖(Q j * Rop j * E j) x‖ ^ 2 ≤ (δ * ‖E j x‖) ^ 2 := by nlinarith
    rw [hpyth1, ← hpyth2]; nlinarith
  have hsq_tot : ‖(∑ j : Fin m, Kj j) x‖ ^ 2 ≤ (δ * ‖x‖) ^ 2 := by
    rw [hK_sq, mul_pow, ← hP_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hKj_bound j
  nlinarith [norm_nonneg ((∑ j : Fin m, Kj j) x), mul_nonneg hδ (norm_nonneg x)]

private lemma exists_spectrum_interval_partition {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] (S : W →L[ℂ] W) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (lam : Fin m → ℝ) (B : Fin m → Set (spectrum ℂ S)),
      (∀ j, MeasurableSet (B j)) ∧
      Pairwise (Function.onFun Disjoint B) ∧
      (⋃ j, B j) = Set.univ ∧
      ∀ j, ∀ z ∈ B j, |z.val.re - lam j| ≤ δ := by
  let R : ℝ := ‖S‖ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / δ)
  let m : ℕ := N + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let step : ℝ := 2 * R / (m : ℝ)
  have hstep_pos : 0 < step := div_pos (by positivity) hm_pos
  have hstep_le : step ≤ δ := by
    have hlt : 2 * R / δ < (m : ℝ) := lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
    exact (div_le_iff₀ hm_pos).mpr (by have h1 := (div_lt_iff₀ hδ).mp hlt; linarith)
  let lam : Fin m → ℝ := fun j ↦ -R + (j : ℝ) * step
  let B : Fin m → Set (spectrum ℂ S) := fun j ↦
    {z | z.val.re ∈ Set.Ico (lam j) (lam j + step)}
  refine ⟨m, lam, B, fun j ↦ measurableSet_Ico.preimage
    (Complex.continuous_re.measurable.comp continuous_subtypeVal.measurable), ?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    rcases lt_or_gt_of_ne (fun h : (i : ℕ) = (j : ℕ) ↦ hij (Fin.ext h)) with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : lam i + step ≤ lam j := by dsimp [lam]; nlinarith
      linarith [hzi.2, hzj.1]
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : lam j + step ≤ lam i := by dsimp [lam]; nlinarith
      linarith [hzj.2, hzi.1]
  · ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hre_abs : |z.val.re| ≤ ‖S‖ := (Complex.abs_re_le_norm z.val).trans
      (norm_mem_spectrum_le_opNorm z.property)
    let q : ℝ := (z.val.re + R) / step
    have hq_nn : 0 ≤ q := div_nonneg (by linarith [(abs_le.mp hre_abs).1]) hstep_pos.le
    have hq_lt : q < (m : ℝ) := by
      rw [div_lt_iff₀ hstep_pos]
      have hm_step : (m : ℝ) * step = 2 * R := by dsimp [step]; field_simp [hm_pos.ne']
      linarith [(abs_le.mp hre_abs).2]
    refine ⟨⟨Nat.floor q, (Nat.floor_lt hq_nn).mpr hq_lt⟩, ?_, ?_⟩
    · have h2 := (le_div_iff₀ hstep_pos).mp (Nat.floor_le hq_nn); dsimp [lam]; linarith
    · have h2 := (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one q); dsimp [lam]; linarith
  · intro j z hz
    rw [abs_of_nonneg (by linarith [hz.1])]; linarith [hz.2, hstep_le]

/-- **Single-step Weyl--von Neumann perturbation.** Given a bounded self-adjoint operator `S` on
a complex Hilbert space `W`, a vector `y : W`, and `δ > 0`, there exist a finite-dimensional
subspace `F ≤ W` containing `y` and a finite-rank self-adjoint operator `K : W →L[ℂ] W` with
`‖K‖ ≤ δ` such that `F` reduces `S - K`. -/
theorem exists_finiteDim_reducing_sub_finiteRank {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] {S : W →L[ℂ] W} (hS : IsSelfAdjoint S)
    (y : W) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Submodule ℂ W) (K : W →L[ℂ] W),
      FiniteDimensional ℂ F ∧ y ∈ F ∧ (K : W →ₗ[ℂ] W).HasFiniteRange ∧
        IsSelfAdjoint K ∧ ‖K‖ ≤ δ ∧ F.IsReducing ((S - K : W →L[ℂ] W) : Module.End ℂ W) := by
  have : IsStarNormal S := hS.isStarNormal
  obtain ⟨m, lam, B, hB_meas, hB_disj, hB_cov, hB_bound⟩ :=
    exists_spectrum_interval_partition S hδ
  let P : Fin m → W →L[ℂ] W := fun j ↦ S.spectralPVM.proj (B j) (hB_meas j)
  have hP_sa : ∀ j, IsSelfAdjoint (P j) := fun j ↦
    S.spectralPVM.isSelfAdjoint_proj (B j) (hB_meas j)
  have hP_idem : ∀ j, P j * P j = P j := fun j ↦ S.spectralPVM.proj_idem (B j) (hB_meas j)
  have hP_disj : ∀ {i j}, i ≠ j → P i * P j = 0 := fun hij ↦
    S.spectralPVM.proj_mul_eq_zero_of_disjoint (hB_meas _) (hB_meas _) (hB_disj hij)
  have hP_sum : ∑ j : Fin m, P j = 1 := by
    have hU : (⋃ j ∈ (Finset.univ : Finset (Fin m)), B j) = Set.univ := by simpa using hB_cov
    have h1 := proj_biUnion_finset S.spectralPVM Finset.univ B hB_meas hB_disj
    rw [S.spectralPVM.proj_congr hU _ MeasurableSet.univ, S.spectralPVM.proj_univ] at h1
    exact h1.symm
  have hP_comm : ∀ j, Commute S (P j) := fun j ↦ by
    dsimp [P]; rw [← S.borelCalculus_indicator (hB_meas j)]; exact S.commute_borelCalculus _
  let Rop : Fin m → W →L[ℂ] W := fun j ↦ (S - (lam j : ℂ) • (1 : W →L[ℂ] W)) * P j
  have hRop_props : ∀ j, ‖Rop j‖ ≤ δ ∧ IsSelfAdjoint (Rop j) := fun j ↦
    borelCalculus_sub_smul_mul_proj hS (hB_meas j) hδ.le (hB_bound j)
  have hRop_norm : ∀ j, ‖Rop j‖ ≤ δ := fun j ↦ (hRop_props j).1
  have hRop_sa : ∀ j, IsSelfAdjoint (Rop j) := fun j ↦ (hRop_props j).2
  have hP_Rop : ∀ j, P j * Rop j = Rop j := fun j ↦ by
    have hcomm := ((hP_comm j).symm.sub_right ((Commute.one_right (P j)).smul_right (lam j : ℂ))).eq
    calc P j * Rop j = P j * (S - (lam j : ℂ) • (1 : W →L[ℂ] W)) * P j := by
          dsimp [Rop]; rw [mul_assoc]
      _ = (S - (lam j : ℂ) • (1 : W →L[ℂ] W)) * (P j * P j) := by rw [hcomm, mul_assoc]
      _ = Rop j := by rw [hP_idem j]
  let u : Fin m → W := fun j ↦ P j y
  let L : Fin m → Submodule ℂ W := fun j ↦ ℂ ∙ u j
  have : ∀ j, FiniteDimensional ℂ (L j) := fun j ↦ inferInstance
  have : ∀ j, CompleteSpace (L j) := fun j ↦ FiniteDimensional.completeSpace ℂ (L j)
  let Q : Fin m → W →L[ℂ] W := fun j ↦ (L j).starProjection
  let E : Fin m → W →L[ℂ] W := fun j ↦ P j - Q j
  have hQ_sa : ∀ j, IsSelfAdjoint (Q j) := fun j ↦ isSelfAdjoint_starProjection (L j)
  have hQ_idem : ∀ j, Q j * Q j = Q j := fun j ↦ (L j).isIdempotentElem_starProjection
  have hPQ : ∀ j, P j * Q j = Q j := by
    intro j; ext x
    rcases Submodule.mem_span_singleton.mp (Submodule.starProjection_apply_mem (L j) x) with
      ⟨c, hc⟩
    rw [mul_apply_eq_comp, ← hc, map_smul]
    change c • P j (P j y) = c • u j; rw [← mul_apply_eq_comp, hP_idem j]
  have hQP : ∀ j, Q j * P j = Q j := fun j ↦ by
    simpa [star_mul, (hP_sa j).star_eq, (hQ_sa j).star_eq] using congrArg star (hPQ j)
  have hE_sa : ∀ j, IsSelfAdjoint (E j) := fun j ↦ (hP_sa j).sub (hQ_sa j)
  have hE_idem : ∀ j, E j * E j = E j := fun j ↦ by
    dsimp [E]; rw [sub_mul, mul_sub, mul_sub, hP_idem, hPQ, hQP, hQ_idem]; abel
  have hEQ : ∀ j, E j * Q j = 0 := fun j ↦ by dsimp [E]; rw [sub_mul, hPQ, hQ_idem, sub_self]
  have hQE : ∀ j, Q j * E j = 0 := fun j ↦ by dsimp [E]; rw [mul_sub, hQP, hQ_idem, sub_self]
  have hPE : ∀ j, P j * E j = E j := fun j ↦ by dsimp [E]; rw [mul_sub, hP_idem, hPQ]
  have hEP : ∀ j, E j * P j = E j := fun j ↦ by dsimp [E]; rw [sub_mul, hP_idem, hQP]
  have hE_norm_le : ∀ j (v : W), ‖E j v‖ ≤ ‖v‖ := fun j v ↦ by
    have hsp : IsStarProjection (E j) :=
      (isStarProjection_iff' (p := E j)).mpr ⟨hE_idem j, (hE_sa j).star_eq⟩
    simpa using (E j).le_of_opNorm_le hsp.norm_le v
  let Kj : Fin m → W →L[ℂ] W := fun j ↦ E j * Rop j * Q j + Q j * Rop j * E j
  let K : W →L[ℂ] W := ∑ j : Fin m, Kj j
  have hK_sa : IsSelfAdjoint K := by
    rw [isSelfAdjoint_iff]; dsimp [K]; rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : star (E j * Rop j * Q j) = Q j * Rop j * E j := by
      rw [star_mul, star_mul, (hQ_sa j).star_eq, (hRop_sa j).star_eq, (hE_sa j).star_eq,
        ← mul_assoc]
    have h2 : star (Q j * Rop j * E j) = E j * Rop j * Q j := by
      rw [star_mul, star_mul, (hE_sa j).star_eq, (hRop_sa j).star_eq, (hQ_sa j).star_eq,
        ← mul_assoc]
    change star (E j * Rop j * Q j + Q j * Rop j * E j) = E j * Rop j * Q j + Q j * Rop j * E j
    rw [star_add, h1, h2, add_comm]
  have hK_fin : (K : W →ₗ[ℂ] W).HasFiniteRange := by
    refine hasFiniteRange_sum Finset.univ Kj fun j _ ↦ ?_
    let Mj : Submodule ℂ W := Submodule.map ((E j * Rop j : W →L[ℂ] W) : W →ₗ[ℂ] W) (L j) ⊔ L j
    have : Module.Finite ℂ Mj := inferInstance
    refine hasFiniteRange_of_range_le (M := Mj) ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨Q j x, Submodule.starProjection_apply_mem (L j) x, rfl⟩
      (Submodule.starProjection_apply_mem (L j) _)
  have hK_norm : ‖K‖ ≤ δ :=
    norm_sum_proj_comm_perturbation_le hδ.le P Q E Rop hP_sa hP_disj hP_sum hQ_sa hE_sa
      hEQ hQE hPE hPQ (fun j ↦ by dsimp [E]; abel) hE_norm_le
      (fun j v ↦ (L j).norm_starProjection_apply_le v) hRop_norm
  let F : Submodule ℂ W := Submodule.span ℂ (Set.range u)
  have hyF : y ∈ F := by
    rw [show y = ∑ j : Fin m, u j by simpa [u, sum_apply] using (DFunLike.congr_fun hP_sum y).symm]
    exact Submodule.sum_mem F fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩
  have hF_inv : ∀ v ∈ F, (S - K) v ∈ F := by
    have hgen : ∀ j : Fin m, (S - K) (u j) ∈ F := fun j ↦ by
      have hPu : P j (u j) = u j := by
        change P j (P j y) = P j y; rw [← mul_apply_eq_comp, hP_idem j]
      have hQu : Q j (u j) = u j :=
        (L j).starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self (u j))
      have hEu : E j (u j) = 0 := by simp [E, hPu, hQu]
      have hKju : K (u j) = Rop j (u j) - Q j (Rop j (u j)) := by
        rw [show K (u j) = ∑ i : Fin m, Kj i (u j) by simp [K], Finset.sum_eq_single j]
        · have h1 : (E j * Rop j * Q j) (u j) = E j (Rop j (u j)) := by
            rw [mul_apply_eq_comp, mul_apply_eq_comp, hQu]
          have h2 : (Q j * Rop j * E j) (u j) = 0 := by
            rw [mul_apply_eq_comp, mul_apply_eq_comp, hEu, map_zero, map_zero]
          change (E j * Rop j * Q j) (u j) + (Q j * Rop j * E j) (u j) = _
          rw [h1, h2, add_zero]
          change P j (Rop j (u j)) - Q j (Rop j (u j)) = _
          rw [← mul_apply_eq_comp, hP_Rop j]
        · intro i _ hij
          have hPiu : P i (u j) = 0 := by
            change (P i * P j) y = 0; rw [hP_disj hij, zero_apply]
          have hQiu : Q i (u j) = 0 := by rw [← hQP i, mul_apply_eq_comp, hPiu, map_zero]
          have hEiu : E i (u j) = 0 := by rw [← hEP i, mul_apply_eq_comp, hPiu, map_zero]
          have h1 : (E i * Rop i * Q i) (u j) = 0 := by
            rw [mul_apply_eq_comp, mul_apply_eq_comp, hQiu, map_zero, map_zero]
          have h2 : (Q i * Rop i * E i) (u j) = 0 := by
            rw [mul_apply_eq_comp, mul_apply_eq_comp, hEiu, map_zero, map_zero]
          change (E i * Rop i * Q i) (u j) + (Q i * Rop i * E i) (u j) = 0; rw [h1, h2, add_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hSu : S (u j) = (lam j : ℂ) • u j + Rop j (u j) := by
        have h1 : Rop j (u j) = S (u j) - (lam j : ℂ) • u j := by
          change (S - (lam j : ℂ) • (1 : W →L[ℂ] W)) (P j (u j)) = _
          rw [hPu, sub_apply, smul_apply, one_apply_eq_self]
        rw [h1, add_sub_cancel]
      rw [show (S - K) (u j) = (lam j : ℂ) • u j + Q j (Rop j (u j)) by
        rw [sub_apply, hSu, hKju]; abel]
      have hL_le : L j ≤ F := Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨j, rfl⟩)
      exact F.add_mem (F.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
        (hL_le (Submodule.starProjection_apply_mem (L j) _))
    intro v hv
    refine Submodule.span_induction (by rintro _ ⟨j, rfl⟩; exact hgen j) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact F.add_mem ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact F.smul_mem c ha) hv
  have hF_red : F.IsReducing ((S - K : W →L[ℂ] W) : Module.End ℂ W) := by
    rw [((hS.sub hK_sa).isSymmetric).isReducing_iff_mem_invtSubmodule,
      Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    exact hF_inv
  exact ⟨F, K, FiniteDimensional.span_of_finite ℂ (Set.finite_range u),
    hyF, hK_fin, hK_sa, hK_norm, hF_red⟩

end SingleStep

/-! ### Weyl--von Neumann Theorem for Bounded Self-Adjoint Operators -/

section SelfAdjointWeylVonNeumann

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private structure WvNState (T : H →L[ℂ] H) where
  G : Submodule ℂ H
  hG_fin : FiniteDimensional ℂ G
  Hop : H →L[ℂ] H
  hH_sa : IsSelfAdjoint Hop
  hG_inv : ∀ v ∈ G, Hop v ∈ G

private lemma exists_wvn_step {T : H →L[ℂ] H} (st : WvNState T) (x : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Submodule ℂ H) (K : H →L[ℂ] H) (st' : WvNState T),
      FiniteDimensional ℂ F ∧ st'.G = st.G ⊔ F ∧ x ∈ st'.G ∧
        (K : H →ₗ[ℂ] H).HasFiniteRange ∧ IsSelfAdjoint K ∧ ‖K‖ ≤ δ ∧
        (∀ v ∈ st.G, K v = 0) ∧ st'.Hop = st.Hop - K ∧ (∀ v ∈ F, st'.Hop v ∈ F) := by
  have : FiniteDimensional ℂ st.G := st.hG_fin
  have : CompleteSpace st.G := FiniteDimensional.completeSpace ℂ st.G
  let W : Submodule ℂ H := st.Gᗮ
  have : CompleteSpace W := (Submodule.isClosed_orthogonal st.G).completeSpace_coe
  have hW_inv : ∀ w ∈ W, st.Hop w ∈ W := by
    have hred := (st.hH_sa.isSymmetric.isReducing_iff_mem_invtSubmodule st.G).mpr
      ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr st.hG_inv)
    exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
      hred.orthogonal_mem_invtSubmodule
  let S : W →L[ℂ] W := st.Hop.restrict hW_inv
  have hS_sa : IsSelfAdjoint S := by
    rw [isSelfAdjoint_iff, star_eq_adjoint, adjoint_restrict hW_inv
      (by simpa [← star_eq_adjoint, st.hH_sa.star_eq] using hW_inv)]
    ext w; simp [S, ← star_eq_adjoint, st.hH_sa.star_eq]
  let y : W := W.orthogonalProjectionOnto x
  obtain ⟨F', K', hF'_fin, hyF', hK'_fin, hK'_sa, hK'_norm, hF'_red⟩ :=
    exists_finiteDim_reducing_sub_finiteRank hS_sa y hδ
  have : FiniteDimensional ℂ F' := hF'_fin
  let F : Submodule ℂ H := F'.map W.subtype
  let K : H →L[ℂ] H := W.subtypeL.comp (K'.comp W.orthogonalProjectionOnto)
  have hK_sa : IsSelfAdjoint K := by
    rw [isSelfAdjoint_iff, star_eq_adjoint]; dsimp [K]
    rw [adjoint_comp, adjoint_comp, Submodule.adjoint_subtypeL,
      Submodule.adjoint_orthogonalProjectionOnto, ← star_eq_adjoint, hK'_sa.star_eq, comp_assoc]
  have hK_fin : (K : H →ₗ[ℂ] H).HasFiniteRange := by
    have : Module.Finite ℂ (LinearMap.range (K' : W →ₗ[ℂ] W)) :=
      Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp hK'_fin)
    exact hasFiniteRange_of_range_le
      (M := Submodule.map W.subtype (LinearMap.range (K' : W →ₗ[ℂ] W)))
      (by rintro _ ⟨v, rfl⟩
          exact ⟨K' (W.orthogonalProjectionOnto v), ⟨W.orthogonalProjectionOnto v, rfl⟩, rfl⟩)
  have hK_norm : ‖K‖ ≤ δ := by
    refine opNorm_le_bound K hδ.le fun v ↦ ?_
    change ‖(K' (W.orthogonalProjectionOnto v) : H)‖ ≤ δ * ‖v‖
    rw [Submodule.norm_coe]
    exact (le_opNorm _ _).trans (mul_le_mul hK'_norm (W.norm_orthogonalProjectionOnto_apply_le v)
      (norm_nonneg _) hδ.le)
  have hK_zero_G : ∀ v ∈ st.G, K v = 0 := fun v hv ↦ by
    have hvW : v ∈ Wᗮ := by rw [Submodule.orthogonal_orthogonal]; exact hv
    simp [K, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hvW]
  have hF_inv : ∀ v ∈ F, (st.Hop - K) v ∈ F := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(S - K') w,
      ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hF'_red.mem_invtSubmodule) w hw,
      by simp [S, K]⟩
  have hG_sup_inv : ∀ v ∈ st.G ⊔ F, (st.Hop - K) v ∈ st.G ⊔ F := by
    intro v hv
    rcases Submodule.mem_sup.mp hv with ⟨g, hg, f, hf, rfl⟩
    rw [map_add]
    refine Submodule.add_mem_sup ?_ (hF_inv f hf)
    rw [sub_apply, hK_zero_G g hg, sub_zero]; exact st.hG_inv g hg
  have hx_mem : x ∈ st.G ⊔ F := by
    rw [← st.G.starProjection_add_starProjection_orthogonal x]
    exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem st.G x) ⟨y, hyF', rfl⟩
  let st' : WvNState T :=
    { G := st.G ⊔ F, hG_fin := inferInstance, Hop := st.Hop - K,
      hH_sa := st.hH_sa.sub hK_sa, hG_inv := hG_sup_inv }
  exact ⟨F, K, st', inferInstance, rfl, hx_mem, hK_fin, hK_sa, hK_norm, hK_zero_G, rfl, hF_inv⟩

private noncomputable def wvnStep {T : H →L[ℂ] H} (x : ℕ → H) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n)
    (n : ℕ) (st : WvNState T) :
    Σ' (F : Submodule ℂ H) (K : H →L[ℂ] H) (st' : WvNState T),
      FiniteDimensional ℂ F ∧ st'.G = st.G ⊔ F ∧ x n ∈ st'.G ∧
        (K : H →ₗ[ℂ] H).HasFiniteRange ∧ IsSelfAdjoint K ∧ ‖K‖ ≤ δ n ∧
        (∀ v ∈ st.G, K v = 0) ∧ st'.Hop = st.Hop - K ∧ (∀ v ∈ F, st'.Hop v ∈ F) :=
  let h := exists_wvn_step st (x n) (hδ n)
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec⟩

private noncomputable def wvnStates {T : H →L[ℂ] H} (st0 : WvNState T)
    (x : ℕ → H) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) : ℕ → WvNState T
  | 0 => st0
  | n + 1 => (wvnStep x δ hδ n (wvnStates st0 x δ hδ n)).2.2.1

end SelfAdjointWeylVonNeumann

end ContinuousLinearMap

namespace IsSelfAdjoint

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open ContinuousLinearMap in
/-- **Weyl--von Neumann theorem for bounded self-adjoint operators.** Every bounded self-adjoint
operator `T` on a separable complex Hilbert space can be decomposed as `T = D + K`, where `D` is
a self-adjoint diagonal operator, `K` is a self-adjoint compact operator, and `‖K‖ < ε`. -/
theorem exists_isDiagonalOperator_add_isCompactOperator
    [TopologicalSpace.SeparableSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D K : H →L[ℂ] H,
      T = D + K ∧ D.IsDiagonalOperator ∧ IsSelfAdjoint D ∧
        IsCompactOperator K ∧ IsSelfAdjoint K ∧ ‖K‖ < ε := by
  have : Nonempty H := ⟨0⟩
  obtain ⟨x, hx_dense⟩ := TopologicalSpace.exists_dense_seq H
  let st0 : WvNState T :=
    { G := ⊥, hG_fin := inferInstance, Hop := T, hH_sa := hT,
      hG_inv := fun v hv ↦ by
        rw [Submodule.mem_bot] at hv; rw [hv, map_zero]; exact Submodule.zero_mem _ }
  let δ : ℕ → ℝ := fun n ↦ ε / (2 : ℝ) ^ (n + 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  let states : ℕ → WvNState T := wvnStates st0 x δ hδ_pos
  let F : ℕ → Submodule ℂ H := fun n ↦ (wvnStep x δ hδ_pos n (states n)).1
  let Kseq : ℕ → H →L[ℂ] H := fun n ↦ (wvnStep x δ hδ_pos n (states n)).2.1
  have hF_fin : ∀ n, FiniteDimensional ℂ (F n) := fun n ↦ (wvnStep x δ hδ_pos n (states n)).2.2.2.1
  have hG_succ : ∀ n, (states (n + 1)).G = (states n).G ⊔ F n :=
    fun n ↦ (wvnStep x δ hδ_pos n (states n)).2.2.2.2.1
  have hx_mem : ∀ n, x n ∈ (states (n + 1)).G :=
    fun n ↦ (wvnStep x δ hδ_pos n (states n)).2.2.2.2.2.1
  have hK_fin : ∀ n, ((Kseq n : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange :=
    fun n ↦ (wvnStep x δ hδ_pos n (states n)).2.2.2.2.2.2.1
  have hK_sa : ∀ n, IsSelfAdjoint (Kseq n) :=
    fun n ↦ (wvnStep x δ hδ_pos n (states n)).2.2.2.2.2.2.2.1
  have hK_norm : ∀ n, ‖Kseq n‖ ≤ δ n :=
    fun n ↦ (wvnStep x δ hδ_pos n (states n)).2.2.2.2.2.2.2.2.1
  have hK_zero : ∀ n, ∀ v ∈ (states n).G, Kseq n v = 0 :=
    fun n ↦ (wvnStep x δ hδ_pos n (states n)).2.2.2.2.2.2.2.2.2.1
  have hH_succ : ∀ n, (states (n + 1)).Hop = (states n).Hop - Kseq n :=
    fun n ↦ (wvnStep x δ hδ_pos n (states n)).2.2.2.2.2.2.2.2.2.2.1
  have hF_inv_succ : ∀ n, ∀ v ∈ F n, (states (n + 1)).Hop v ∈ F n :=
    fun n ↦ (wvnStep x δ hδ_pos n (states n)).2.2.2.2.2.2.2.2.2.2.2
  have hG_mono : Monotone (fun n ↦ (states n).G) :=
    monotone_nat_of_le_succ fun n ↦ by rw [hG_succ n]; exact le_sup_left
  have hG_le_iSup : ∀ n, (states n).G ≤ ⨆ k, F k := fun n ↦ by
    induction n with
    | zero => exact bot_le
    | succ n ih => rw [hG_succ n]; exact sup_le ih (le_iSup F n)
  have hH_eq : ∀ n, (states n).Hop = T - ∑ m ∈ Finset.range n, Kseq m := fun n ↦ by
    induction n with
    | zero => change T = T - ∑ m ∈ Finset.range 0, Kseq m; simp
    | succ n ih => rw [hH_succ n, ih, Finset.sum_range_succ, sub_add_eq_sub_sub]
  have hδ_hasSum : HasSum δ (ε / 2) := by
    have hgeom : HasSum (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) (1 - (2 : ℝ)⁻¹)⁻¹ :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [show (1 - (2 : ℝ)⁻¹)⁻¹ = 2 by norm_num] at hgeom
    have hmul := hgeom.mul_left (ε / 4)
    have hfun : (fun n : ℕ ↦ ε / 4 * ((2 : ℝ)⁻¹) ^ n) = δ := by
      ext n; dsimp [δ]
      rw [pow_add, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; norm_num; ring
    rw [hfun, show ε / 4 * 2 = ε / 2 by ring] at hmul; exact hmul
  have hK_norm_summable : Summable (fun n ↦ ‖Kseq n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hK_norm hδ_hasSum.summable
  have hK_summable : Summable Kseq := Summable.of_norm_bounded hδ_hasSum.summable hK_norm
  let K : H →L[ℂ] H := ∑' n, Kseq n
  have hK_hasSum : HasSum Kseq K := hK_summable.hasSum
  have hK_norm_lt : ‖K‖ < ε := by
    have h1 : ‖K‖ ≤ ∑' n, ‖Kseq n‖ := norm_tsum_le_tsum_norm hK_norm_summable
    have h2 : ∑' n, ‖Kseq n‖ ≤ ∑' n, δ n :=
      hK_norm_summable.tsum_le_tsum hK_norm hδ_hasSum.summable
    linarith [hδ_hasSum.tsum_eq]
  have hK_compact : IsCompactOperator K :=
    isCompactOperator_of_tendsto hK_hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦
      (hasFiniteRange_sum (Finset.range N) Kseq fun n _ ↦ hK_fin n).isCompactOperator)
  have hK_sa_tot : IsSelfAdjoint K := by
    rw [isSelfAdjoint_iff]
    have htend : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, Kseq n) atTop (𝓝 K) :=
      hK_hasSum.tendsto_sum_nat
    have htend_star : Tendsto (fun N ↦ star (∑ n ∈ Finset.range N, Kseq n)) atTop (𝓝 (star K)) :=
      (continuous_star.tendsto K).comp htend
    have hstar_eq : (fun N ↦ star (∑ n ∈ Finset.range N, Kseq n)) =
        fun N ↦ ∑ n ∈ Finset.range N, Kseq n :=
      funext fun N ↦ by rw [star_sum]; exact Finset.sum_congr rfl fun n _ ↦ (hK_sa n).star_eq
    rw [hstar_eq] at htend_star
    exact tendsto_nhds_unique htend_star htend
  let D : H →L[ℂ] H := T - K
  have hD_sa : IsSelfAdjoint D := hT.sub hK_sa_tot
  have hD_inv : ∀ k, ∀ v ∈ F k, D v ∈ F k := fun k v hv ↦ by
    have hKv : HasSum (fun m ↦ Kseq m v) (K v) :=
      (ContinuousLinearMap.apply ℂ H v).hasSum hK_hasSum
    have hzero_tail : ∀ m ∉ Finset.range (k + 1), Kseq m v = 0 := fun m hm ↦ by
      rw [Finset.mem_range, not_lt] at hm
      have hv1 : v ∈ (states (k + 1)).G := by rw [hG_succ k]; exact Submodule.mem_sup_right hv
      exact hK_zero m v (hG_mono hm hv1)
    have hKv_eq : K v = ∑ m ∈ Finset.range (k + 1), Kseq m v :=
      hKv.unique (hasSum_sum_of_ne_finset_zero hzero_tail)
    have hDv : D v = (states (k + 1)).Hop v := by rw [hH_eq (k + 1)]; simp [D, hKv_eq, sum_apply]
    rw [hDv]; exact hF_inv_succ k v hv
  have hF_le_eig : ∀ k, F k ≤ ⨆ μ : ℂ, Module.End.eigenspace (D : Module.End ℂ H) μ := fun k ↦ by
    have : FiniteDimensional ℂ (F k) := hF_fin k
    have : CompleteSpace (F k) := FiniteDimensional.completeSpace ℂ (F k)
    let Dk : F k →L[ℂ] F k := D.restrict (hD_inv k)
    have hDk_sa : IsSelfAdjoint Dk := by
      rw [isSelfAdjoint_iff, star_eq_adjoint, adjoint_restrict (hD_inv k)
        (by simpa [← star_eq_adjoint, hD_sa.star_eq] using hD_inv k)]
      ext w; simp [Dk, ← star_eq_adjoint, hD_sa.star_eq]
    have hDk_symm : (Dk : F k →ₗ[ℂ] F k).IsSymmetric := hDk_sa.isSymmetric
    let e := hDk_symm.eigenvectorBasis (rfl : Module.finrank ℂ (F k) = Module.finrank ℂ (F k))
    intro v hv
    rw [show v = ∑ i, (e.repr ⟨v, hv⟩ i) • (e i : H) by
      simpa using congrArg Subtype.val (e.sum_repr ⟨v, hv⟩).symm]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.mem_iSup_of_mem ((hDk_symm.eigenvalues rfl i : ℝ) : ℂ) ?_
    rw [Module.End.mem_eigenspace_iff]
    have hev : (Dk : F k →ₗ[ℂ] F k) (e i) = (hDk_symm.eigenvalues rfl i : ℝ) • e i :=
      hDk_symm.apply_eigenvectorBasis rfl i
    have h1 := congrArg Subtype.val hev
    rw [ContinuousLinearMap.coe_coe, Submodule.coe_smul_of_tower,
      ContinuousLinearMap.coe_restrict_apply] at h1
    rw [ContinuousLinearMap.coe_coe]; simpa only [← Complex.coe_smul] using h1
  have heig_dense : (⨆ μ : ℂ, Module.End.eigenspace (D : Module.End ℂ H) μ)ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]
    have hz_x : ∀ n, ⟪z, x n⟫_ℂ = 0 := fun n ↦
      (Submodule.mem_orthogonal' _ z).mp hz _ ((iSup_le hF_le_eig) (hG_le_iSup (n + 1) (hx_mem n)))
    have hz_all : ∀ w : H, ⟪z, w⟫_ℂ = 0 := fun w ↦ by
      have hcl := closure_minimal (show Set.range x ⊆ {w : H | ⟪z, w⟫_ℂ = 0} from by
        rintro _ ⟨n, rfl⟩; exact hz_x n)
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      rw [hx_dense.closure_eq] at hcl; exact hcl (Set.mem_univ w)
    exact inner_self_eq_zero.mp (hz_all z)
  have hD_diag : D.IsDiagonalOperator := by
    obtain ⟨s, b, d, hb, hev⟩ :=
      exists_hilbertBasis_forall_hasEigenvector_of_dense_eigenspaces
        hD_sa.isStarNormal.orthogonalFamily_eigenspaces heig_dense
    exact ⟨s, b, d, hb, fun i ↦ by simpa [hb] using Module.End.mem_eigenspace_iff.mp (hev i).1⟩
  exact ⟨D, K, (sub_add_cancel T K).symm, hD_diag, hD_sa, hK_compact, hK_sa_tot, hK_norm_lt⟩

end

end IsSelfAdjoint

namespace ContinuousLinearMap

/-! ### Weyl--von Neumann Theorem for Unitary Operators -/

section UnitaryWeylVonNeumann

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_pow_sub_pow_le {𝒜 : Type*} [NormedRing 𝒜] (X Y : 𝒜) (n : ℕ) :
    ‖X ^ (n + 1) - Y ^ (n + 1)‖ ≤ (n + 1 : ℝ) * (max ‖X‖ ‖Y‖) ^ n * ‖X - Y‖ := by
  let M : ℝ := max ‖X‖ ‖Y‖
  have hX : ‖X‖ ≤ M := le_max_left _ _
  have hY : ‖Y‖ ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (norm_nonneg X).trans hX
  induction n with
  | zero => simp
  | succ n ih =>
    have hdecomp : X ^ (n + 2) - Y ^ (n + 2) =
        (X - Y) * X ^ (n + 1) + Y * (X ^ (n + 1) - Y ^ (n + 1)) := by
      rw [pow_succ' X (n + 1), pow_succ' Y (n + 1), sub_mul, mul_sub]; abel
    rw [hdecomp]
    calc ‖(X - Y) * X ^ (n + 1) + Y * (X ^ (n + 1) - Y ^ (n + 1))‖
        ≤ ‖(X - Y) * X ^ (n + 1)‖ + ‖Y * (X ^ (n + 1) - Y ^ (n + 1))‖ := norm_add_le _ _
      _ ≤ ‖X - Y‖ * ‖X ^ (n + 1)‖ + ‖Y‖ * ‖X ^ (n + 1) - Y ^ (n + 1)‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖X - Y‖ * M ^ (n + 1) + M * ((n + 1 : ℝ) * M ^ n * ‖X - Y‖) :=
          add_le_add (mul_le_mul_of_nonneg_left
            ((norm_pow_le' X (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg X) hX _))
            (norm_nonneg _)) (mul_le_mul hY ih (norm_nonneg _) hM)
      _ = ((n + 1 : ℕ) + 1 : ℝ) * M ^ (n + 1) * ‖X - Y‖ := by push_cast; rw [pow_succ]; ring

private lemma norm_exp_sub_exp_le {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜]
    [CompleteSpace 𝒜] (X Y : 𝒜) :
    ‖NormedSpace.exp X - NormedSpace.exp Y‖ ≤ ‖X - Y‖ * Real.exp (max ‖X‖ ‖Y‖) := by
  let +nondep : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℂ 𝒜
  let M : ℝ := max ‖X‖ ‖Y‖
  have hM : 0 ≤ M := (norm_nonneg X).trans (le_max_left _ _)
  have hsub : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (X ^ n - Y ^ n))
      (NormedSpace.exp X - NormedSpace.exp Y) := by
    simpa [smul_sub] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).sub
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Y)
  have hshift : HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℂ)⁻¹ • (X ^ (k + 1) - Y ^ (k + 1)))
      (NormedSpace.exp X - NormedSpace.exp Y) := by
    have h0 : ((0 : ℕ).factorial : ℂ)⁻¹ • (X ^ 0 - Y ^ 0) = 0 := by simp
    rwa [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, sub_zero] at hsub
  have hexpM : HasSum (fun k : ℕ ↦ ‖X - Y‖ * ((k.factorial : ℝ)⁻¹ * M ^ k))
      (‖X - Y‖ * Real.exp M) := by
    have h0 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
    rw [← Real.exp_eq_exp_ℝ] at h0
    exact (by simpa [smul_eq_mul] using h0 : HasSum _ (Real.exp M)).mul_left ‖X - Y‖
  have hterm : ∀ k : ℕ,
      ‖((k + 1).factorial : ℂ)⁻¹ • (X ^ (k + 1) - Y ^ (k + 1))‖ ≤
        ‖X - Y‖ * ((k.factorial : ℝ)⁻¹ * M ^ k) := fun k ↦ by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc ((k + 1).factorial : ℝ)⁻¹ * ‖X ^ (k + 1) - Y ^ (k + 1)‖
        ≤ ((k + 1).factorial : ℝ)⁻¹ * ((k + 1 : ℝ) * M ^ k * ‖X - Y‖) :=
          mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le X Y k) (by positivity)
      _ = ‖X - Y‖ * ((k.factorial : ℝ)⁻¹ * M ^ k) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpos]
  have hsumm_norm : Summable (fun k : ℕ ↦
      ‖((k + 1).factorial : ℂ)⁻¹ • (X ^ (k + 1) - Y ^ (k + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hexpM.summable
  calc ‖NormedSpace.exp X - NormedSpace.exp Y‖
      = ‖∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ • (X ^ (k + 1) - Y ^ (k + 1))‖ := by
        rw [hshift.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖((k + 1).factorial : ℂ)⁻¹ • (X ^ (k + 1) - Y ^ (k + 1))‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' k : ℕ, ‖X - Y‖ * ((k.factorial : ℝ)⁻¹ * M ^ k) :=
        hsumm_norm.tsum_le_tsum hterm hexpM.summable
    _ = ‖X - Y‖ * Real.exp M := hexpM.tsum_eq

/-- **Weyl--von Neumann theorem for unitary operators.** Every unitary operator `U` on a
separable complex Hilbert space can be decomposed as `U = D + K`, where `D` is a unitary
diagonal operator, `K` is a compact operator, and `‖K‖ < ε`. -/
theorem exists_isDiagonalOperator_add_isCompactOperator_of_unitary
    [TopologicalSpace.SeparableSpace H] {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D K : H →L[ℂ] H,
      U = D + K ∧ D.IsDiagonalOperator ∧ D ∈ unitary (H →L[ℂ] H) ∧
        IsCompactOperator K ∧ ‖K‖ < ε := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  let +nondep : NormedAlgebra ℚ (BoundedBorelFunction (spectrum ℂ U)) :=
    .restrictScalars ℚ ℂ (BoundedBorelFunction (spectrum ℂ U))
  let +nondep : NormedAlgebra ℚ (CalkinAlgebra ℂ H) := .restrictScalars ℚ ℂ (CalkinAlgebra ℂ H)
  have : IsStarNormal U := by
    rw [isStarNormal_iff, commute_iff_eq]
    have h := Unitary.mem_iff.mp hU
    rw [h.1, h.2]
  let f : BoundedBorelFunction (spectrum ℂ U) :=
    BoundedBorelFunction.ofFunction (fun z ↦ (Complex.arg z.val : ℂ))
      (Complex.continuous_ofReal.measurable.comp
        (Complex.measurable_arg.comp continuous_subtypeVal.measurable))
      ⟨Real.pi, Real.pi_nonneg, fun z ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_arg_le_pi z.val⟩
  let A : H →L[ℂ] H := U.borelCalculus f
  have hA_sa : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff]
    dsimp [A]
    rw [← map_star]
    congr 1
    ext z
    simp [f]
  have hA_norm : ‖A‖ ≤ Real.pi := by
    refine U.norm_borelCalculus_le Real.pi_nonneg fun z ↦ ?_
    simp only [f, BoundedBorelFunction.ofFunction_apply, Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_arg_le_pi z.val
  have hexp_A : NormedSpace.exp (Complex.I • A) = U := by
    rw [show Complex.I • A = U.borelCalculus (Complex.I • f) from (map_smul _ _ _).symm,
      ← U.borelCalculus_exp]
    have hsym : NormedSpace.exp (Complex.I • f) = U.spectrumId := by
      ext z
      have hz : ‖(z : ℂ)‖ = 1 := spectrum.norm_eq_one_of_unitary hU z.property
      simp only [BoundedBorelFunction.exp_apply, smul_apply, smul_eq_mul, f,
        BoundedBorelFunction.ofFunction_apply, mul_comm Complex.I,
        ContinuousLinearMap.spectrumId_apply]
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [hsym, U.borelCalculus_spectrumId]
  let δ : ℝ := min 1 (ε / Real.exp (Real.pi + 1))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (Real.exp_pos _))
  obtain ⟨DA, KA, hA_eq, hDA_diag, hDA_sa, hKA_comp, _, hKA_norm⟩ :=
    hA_sa.exists_isDiagonalOperator_add_isCompactOperator hδ_pos
  let D : H →L[ℂ] H := NormedSpace.exp (Complex.I • DA)
  let K : H →L[ℂ] H := U - D
  have hD_diag : D.IsDiagonalOperator := (hDA_diag.smul Complex.I).exp
  have hD_unitary : D ∈ unitary (H →L[ℂ] H) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (hDA_sa.smul_mem_skewAdjoint Complex.conj_I)
  have hK_comp : IsCompactOperator K := by
    rw [← calkinMk_eq_zero_iff, ← calkinStarAlgHom_apply, map_sub, sub_eq_zero]
    have hcont_q : Continuous (calkinStarAlgHom H) :=
      continuous_iff_continuousAt.mpr fun X ↦ Metric.continuousAt_iff.mpr fun r hr ↦
        ⟨r, hr, fun Y hY ↦ by
          rw [dist_eq_norm, ← map_sub, calkinStarAlgHom_apply, norm_calkinMk]
          exact (essentialNorm_le_opNorm (Y - X)).trans_lt (by simpa [dist_eq_norm] using hY)⟩
    have hKA_q : calkinStarAlgHom H KA = 0 := by
      rw [calkinStarAlgHom_apply, calkinMk_eq_zero_iff]; exact hKA_comp
    have hq_eq : calkinStarAlgHom H (Complex.I • A) = calkinStarAlgHom H (Complex.I • DA) := by
      rw [hA_eq, map_smul, map_smul, map_add, hKA_q, add_zero]
    rw [← hexp_A, NormedSpace.map_exp (calkinStarAlgHom H) hcont_q, hq_eq,
      ← NormedSpace.map_exp (calkinStarAlgHom H) hcont_q]
  have hK_norm : ‖K‖ < ε := by
    have hDA_norm : ‖DA‖ ≤ Real.pi + 1 := by
      rw [eq_sub_of_add_eq hA_eq.symm]
      calc ‖A - KA‖ ≤ ‖A‖ + ‖KA‖ := norm_sub_le _ _
        _ ≤ Real.pi + δ := add_le_add hA_norm hKA_norm.le
        _ ≤ Real.pi + 1 := by linarith [min_le_left 1 (ε / Real.exp (Real.pi + 1))]
    have hmax : max ‖Complex.I • A‖ ‖Complex.I • DA‖ ≤ Real.pi + 1 := by
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
      exact max_le (by linarith) hDA_norm
    have hdiff : ‖Complex.I • A - Complex.I • DA‖ = ‖KA‖ := by
      rw [← smul_sub, hA_eq, add_sub_cancel_left, norm_smul, Complex.norm_I, one_mul]
    calc ‖K‖ = ‖NormedSpace.exp (Complex.I • A) - NormedSpace.exp (Complex.I • DA)‖ := by
          simp [K, D, hexp_A]
      _ ≤ ‖Complex.I • A - Complex.I • DA‖ * Real.exp (max ‖Complex.I • A‖ ‖Complex.I • DA‖) :=
          norm_exp_sub_exp_le _ _
      _ = ‖KA‖ * Real.exp (max ‖Complex.I • A‖ ‖Complex.I • DA‖) := by rw [hdiff]
      _ ≤ ‖KA‖ * Real.exp (Real.pi + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmax) (norm_nonneg _)
      _ < δ * Real.exp (Real.pi + 1) := mul_lt_mul_of_pos_right hKA_norm (Real.exp_pos _)
      _ ≤ (ε / Real.exp (Real.pi + 1)) * Real.exp (Real.pi + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ = ε := div_mul_cancel₀ ε (Real.exp_pos _).ne'
  exact ⟨D, K, (add_sub_cancel D U).symm, hD_diag, hD_unitary, hK_comp, hK_norm⟩

end UnitaryWeylVonNeumann

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness on `ℓ²(ℕ, ℂ)`: the identity multiplier `lp.diagonalCLM 1` is diagonal. -/
theorem exists_isDiagonalOperator_l2 :
    ∃ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), T.IsDiagonalOperator :=
  ⟨lp.diagonalCLM (p := 2) (1 : ℓ^∞(ℕ, ℂ)), isDiagonalOperator_diagonalCLM 1⟩

/-- Negative witness on `EuclideanSpace ℂ (Fin 2)`: the `2 × 2` nilpotent Jordan shift is not
diagonal, since it is not normal. -/
theorem not_isDiagonalOperator_jordanShiftFinTwo :
    ¬ jordanShiftFinTwo.IsDiagonalOperator := by
  intro hdiag
  have hnorm : IsStarNormal jordanShiftFinTwo := hdiag.isStarNormal
  have hcomm : star jordanShiftFinTwo * jordanShiftFinTwo =
      jordanShiftFinTwo * star jordanShiftFinTwo := (isStarNormal_iff _).mp hnorm |>.eq
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have hJ0 : jordanShiftFinTwo e₀ = 0 := by
    rw [jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply]; simp [e₀, e₁, h10]
  have hJ1 : jordanShiftFinTwo e₁ = e₀ := by
    rw [jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply]; simp [e₀, e₁]
  have hJadj0 : (star jordanShiftFinTwo) e₀ = e₁ := by
    rw [star_eq_adjoint, jordanShiftFinTwo_def, InnerProductSpace.adjoint_rankOne,
      InnerProductSpace.rankOne_apply]; simp [e₀, e₁]
  have heq : (star jordanShiftFinTwo) (jordanShiftFinTwo e₀) =
      jordanShiftFinTwo ((star jordanShiftFinTwo) e₀) := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hcomm e₀
  rw [hJ0, map_zero, hJadj0, hJ1] at heq
  exact horth.ne_zero 0 heq.symm

/-- There exists a bounded operator on `EuclideanSpace ℂ (Fin 2)` that is not diagonal. -/
theorem exists_not_isDiagonalOperator :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2), ¬ T.IsDiagonalOperator :=
  ⟨jordanShiftFinTwo, not_isDiagonalOperator_jordanShiftFinTwo⟩

end Witnesses

end ContinuousLinearMap
