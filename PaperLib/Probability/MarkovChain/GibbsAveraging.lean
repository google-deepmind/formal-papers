module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.ReversibleBernstein

/-!
# Weighted Frobenius Geometry, Gibbs Averaging Kernels, and Group-Action Projections

This module develops finite-state weighted $\ell^2(\pi)$ adjoints, weighted Frobenius inner products
and norms, partition-induced Gibbs averaging kernels, projection chains, partition coarsening, and
the finite group-action averaging formulation:

1. **Weighted $\ell^2(\pi)$-adjoint and weighted Frobenius geometry**: `weightedAdjoint`,
   `weightedFrobeniusInner`, `weightedFrobeniusNormSq`, and `weightedFrobeniusMixingTime`, together
   with their trace and `Matrix.symmetrizedMarkov` identities, involutivity, detailed-balance
   characterization, contraction under $\pi$-stationary stochastic kernels, and the $N - 1$ bound
   `weightedFrobeniusNormSq_sub_stationaryProj_le`.
2. **State-space partitions and Gibbs averaging kernels**: block masses `blockMass`, Gibbs
   averaging kernels `gibbsKernel`, projection and orthogonality identities (reversibility,
   stationarity, idempotence, commutation with `stationaryProj`, block-constant range, exact matrix
   ranks `rank_gibbsKernel` and `rank_gibbsKernel_sub_stationaryProj`, and symmetry/idempotence of
   `Matrix.symmetrizedMarkov`), the $G$-invariant family `IsGibbsInvariant` with its equivalence
   `gibbsKernel_mul_mul_eq_iff` and convexity, and the projection chain `projChain` with the lifted
   block form `gibbsAvg_apply`, power lifting `gibbsAvg_pow_apply`, and block flow cancellation.
3. **Partition coarsening**: `IsCoarserPartition` with nested Gibbs projection identities and
   containment of $G$-invariant families.
4. **Group-action averaging**: weighted orbit-average formula for `gibbsKernel`, uniform
   permutation-matrix averaging via `actionMatrix` under $\Gamma$-invariant $\pi$, and realization
   of every finite partition `b : S → I` as the orbit partition of its block-preserving permutation
   subgroup `partitionPermSubgroup b`.

## Main declarations

* `ProbabilityTheory.weightedAdjoint`, `ProbabilityTheory.weightedFrobeniusInner`,
  `ProbabilityTheory.weightedFrobeniusNormSq`, `ProbabilityTheory.weightedFrobeniusMixingTime`:
  $\ell^2(\pi)$-adjoint, weighted Frobenius inner product/norm, and Frobenius mixing time.
* `ProbabilityTheory.weightedFrobeniusNormSq_sub_stationaryProj_le`,
  `ProbabilityTheory.weightedFrobeniusNormSq_one_sub_stationaryProj`,
  `ProbabilityTheory.weightedFrobeniusNormSq_mul_le_of_isStochasticMatrix`,
  `ProbabilityTheory.weightedFrobeniusNormSq_pow_sub_stationaryProj_antitone`: contraction, exact
  identity-kernel norm, and monotonicity in $t$.
* `ProbabilityTheory.blockMass`, `ProbabilityTheory.gibbsKernel`,
  `ProbabilityTheory.isStochasticMatrix_gibbsKernel`,
  `ProbabilityTheory.isReversibleMeasure_gibbsKernel`,
  `ProbabilityTheory.isStationaryMeasure_gibbsKernel`, `ProbabilityTheory.gibbsKernel_mul_self`,
  `ProbabilityTheory.rank_gibbsKernel`, `ProbabilityTheory.rank_gibbsKernel_sub_stationaryProj`:
  partition Gibbs kernel and projection structure.
* `ProbabilityTheory.IsGibbsInvariant`, `ProbabilityTheory.gibbsKernel_mul_mul_eq_iff`,
  `ProbabilityTheory.projChain`, `ProbabilityTheory.gibbsAvg_apply`,
  `ProbabilityTheory.projChain_gibbsAvg`, `ProbabilityTheory.gibbsAvg_pow_apply`,
  `ProbabilityTheory.sum_block_sub_gibbsAvg_eq_zero`: $G$-invariant kernels and projection chain.
* `ProbabilityTheory.IsCoarserPartition`, `ProbabilityTheory.gibbsKernel_coarser_mul`,
  `ProbabilityTheory.mul_gibbsKernel_coarser`, `ProbabilityTheory.gibbsKernel_coarser_gibbsAvg`,
  `ProbabilityTheory.IsGibbsInvariant.of_isCoarserPartition`: partition coarsening.
* `ProbabilityTheory.actionMatrix`, `ProbabilityTheory.gibbsKernel_orbitRel_mulVec`,
  `ProbabilityTheory.gibbsKernel_orbitRel_eq_avg_actionMatrix`,
  `ProbabilityTheory.gibbsAvg_orbitRel_eq_avg_actionMatrix`,
  `ProbabilityTheory.partitionPermSubgroup`,
  `ProbabilityTheory.orbitRel_partitionPermSubgroup_iff`: group-action averaging and realization.

## References

* Ryan J. Y. Lim, Michael C. H. Choi, *Optimising two-block averaging kernels to speed up Markov
  chains*, arXiv:2603.10318 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace ProbabilityTheory

/-! ### 1. Weighted $\ell^2(\pi)$-adjoint and weighted Frobenius geometry -/

section WeightedAdjoint

variable {S : Type*}

/-- The $\ell^2(\pi)$-adjoint of a real matrix $A$ with respect to weights $\pi : S \to \mathbb{R}$,
entrywise $A^*(x, y) = (\pi(y) / \pi(x))\,A(y, x)$ (guard with $\forall x,\, \pi(x) > 0$). -/
noncomputable def weightedAdjoint (π : S → ℝ) (A : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ (π y / π x) * A y x

/-- Definitional equality for `ProbabilityTheory.weightedAdjoint`. -/
lemma weightedAdjoint_def (π : S → ℝ) (A : Matrix S S ℝ) :
    weightedAdjoint π A = Matrix.of fun x y ↦ (π y / π x) * A y x := rfl

@[simp, grind =]
lemma weightedAdjoint_apply (π : S → ℝ) (A : Matrix S S ℝ) (x y : S) :
    weightedAdjoint π A x y = (π y / π x) * A y x := rfl

/-- When every weight is nonzero, `weightedAdjoint π` is an involution. -/
theorem weightedAdjoint_involutive {π : S → ℝ} (hπ : ∀ x, π x ≠ 0) (A : Matrix S S ℝ) :
    weightedAdjoint π (weightedAdjoint π A) = A := by
  ext x y
  simp only [weightedAdjoint_apply]
  field_simp [hπ x, hπ y]

/-- When every weight is nonzero, `weightedAdjoint π` is anti-multiplicative. -/
theorem weightedAdjoint_mul [Fintype S] {π : S → ℝ} (hπ : ∀ x, π x ≠ 0) (A B : Matrix S S ℝ) :
    weightedAdjoint π (A * B) = weightedAdjoint π B * weightedAdjoint π A := by
  ext x y
  simp only [weightedAdjoint_apply, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  field_simp [hπ x, hπ y, hπ z]

/-- The $\ell^2(\pi)$-adjoint of the identity matrix is the identity matrix when $\pi \ne 0$. -/
theorem weightedAdjoint_one [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, π x ≠ 0) :
    weightedAdjoint π (1 : Matrix S S ℝ) = 1 := by
  ext x y
  simp only [weightedAdjoint_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp [div_self (hπ x)]
  · simp [hxy, Ne.symm hxy]

/-- The stationary projection `stationaryProj π` is self-adjoint in $\ell^2(\pi)$ when
$\pi \ne 0$. -/
theorem weightedAdjoint_stationaryProj {π : S → ℝ} (hπ : ∀ x, π x ≠ 0) :
    weightedAdjoint π (stationaryProj π) = stationaryProj π := by
  ext x y
  simp only [weightedAdjoint_apply, stationaryProj_apply]
  field_simp [hπ x]

/-- Detailed balance with respect to strictly positive weights $\pi$ is equivalent to
self-adjointness `weightedAdjoint π P = P`. -/
theorem isReversibleMeasure_iff_weightedAdjoint_eq {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (P : Matrix S S ℝ) : IsReversibleMeasure P π ↔ weightedAdjoint π P = P := by
  rw [isReversibleMeasure_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hx : π x ≠ 0 := (hπ x).ne'
  simp only [weightedAdjoint_apply]
  constructor
  · intro h; rw [div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hx]
  · intro h
    calc π x * P x y = π x * ((π y / π x) * P y x) := by rw [h]
      _ = π y * P y x := by field_simp [hx]

/-- Adjoint identity in $\ell^2(\pi)$:
$\langle A f, g \rangle_\pi = \langle f, A^* g \rangle_\pi$. -/
theorem l2Inner_mulVec_eq_weightedAdjoint [Fintype S] {π : S → ℝ} (hπ : ∀ x, π x ≠ 0)
    (A : Matrix S S ℝ) (f g : S → ℝ) :
    l2Inner π (A *ᵥ f) g = l2Inner π f (weightedAdjoint π A *ᵥ g) := by
  simp only [l2Inner_def, Matrix.mulVec, dotProduct, weightedAdjoint_apply]
  calc ∑ x, π x * ((∑ y, A x y * f y) * g x)
      = ∑ x, ∑ y, π x * A x y * f y * g x :=
        sum_congr rfl fun _ _ ↦ by rw [sum_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ y, ∑ x, π y * (f y * ((π x / π y) * A x y * g x)) := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by field_simp [hπ y]
    _ = ∑ y, π y * (f y * ∑ x, (π x / π y) * A x y * g x) :=
        sum_congr rfl fun _ _ ↦ by rw [← mul_sum, ← mul_sum]

/-- Similarity bridge: the symmetrized matrix of `weightedAdjoint π A` is the transpose of
`symmetrizedMarkov A π` when $\pi > 0$. -/
theorem symmetrizedMarkov_weightedAdjoint {π : S → ℝ} (hπ : ∀ x, 0 < π x) (A : Matrix S S ℝ) :
    symmetrizedMarkov (weightedAdjoint π A) π = (symmetrizedMarkov A π)ᵀ := by
  ext x y
  simp only [symmetrizedMarkov_apply, weightedAdjoint_apply, Matrix.transpose_apply]
  have hsx : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
  have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
  have hpx : π x ≠ 0 := (hπ x).ne'
  field_simp [hsx, hsy, hpx]
  rw [Real.sq_sqrt (hπ x).le, Real.sq_sqrt (hπ y).le]
  ring

end WeightedAdjoint

section WeightedFrobenius

variable {S : Type*} [Fintype S]

/-- The $\pi$-weighted Frobenius (Hilbert–Schmidt) inner product on $M_S(\mathbb{R})$:
$\langle A, B \rangle_{F,\pi} = \sum_{x, y} (\pi(x) / \pi(y)) A(x, y) B(x, y)$. -/
noncomputable def weightedFrobeniusInner (π : S → ℝ) (A B : Matrix S S ℝ) : ℝ :=
  ∑ x : S, ∑ y : S, (π x / π y) * A x y * B x y

/-- Definitional equality for `ProbabilityTheory.weightedFrobeniusInner`. -/
lemma weightedFrobeniusInner_def (π : S → ℝ) (A B : Matrix S S ℝ) :
    weightedFrobeniusInner π A B = ∑ x : S, ∑ y : S, (π x / π y) * A x y * B x y := rfl

lemma weightedFrobeniusInner_comm (π : S → ℝ) (A B : Matrix S S ℝ) :
    weightedFrobeniusInner π A B = weightedFrobeniusInner π B A :=
  sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

lemma weightedFrobeniusInner_add_left (π : S → ℝ) (A₁ A₂ B : Matrix S S ℝ) :
    weightedFrobeniusInner π (A₁ + A₂) B =
      weightedFrobeniusInner π A₁ B + weightedFrobeniusInner π A₂ B := by
  simp only [weightedFrobeniusInner_def, Matrix.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

lemma weightedFrobeniusInner_add_right (π : S → ℝ) (A B₁ B₂ : Matrix S S ℝ) :
    weightedFrobeniusInner π A (B₁ + B₂) =
      weightedFrobeniusInner π A B₁ + weightedFrobeniusInner π A B₂ := by
  rw [weightedFrobeniusInner_comm, weightedFrobeniusInner_add_left,
    weightedFrobeniusInner_comm π B₁, weightedFrobeniusInner_comm π B₂]

lemma weightedFrobeniusInner_smul_left (π : S → ℝ) (c : ℝ) (A B : Matrix S S ℝ) :
    weightedFrobeniusInner π (c • A) B = c * weightedFrobeniusInner π A B := by
  simp only [weightedFrobeniusInner_def, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

lemma weightedFrobeniusInner_smul_right (π : S → ℝ) (c : ℝ) (A B : Matrix S S ℝ) :
    weightedFrobeniusInner π A (c • B) = c * weightedFrobeniusInner π A B := by
  rw [weightedFrobeniusInner_comm, weightedFrobeniusInner_smul_left, weightedFrobeniusInner_comm]

/-- Trace representation: $\langle A, B \rangle_{F,\pi} = \mathrm{tr}(A^* B)$. -/
theorem weightedFrobeniusInner_eq_trace_weightedAdjoint_mul (π : S → ℝ) (A B : Matrix S S ℝ) :
    weightedFrobeniusInner π A B = (weightedAdjoint π A * B).trace := by
  rw [weightedFrobeniusInner_def, Matrix.trace, sum_comm]
  exact sum_congr rfl fun y _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, weightedAdjoint_apply]

/-- Bridge to `Matrix.symmetrizedMarkov`: $\langle A, B \rangle_{F,\pi}$ equals the Euclidean
Frobenius inner product of `symmetrizedMarkov A π` and `symmetrizedMarkov B π` when $\pi > 0$. -/
theorem weightedFrobeniusInner_eq_frobenius_symmetrizedMarkov {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (A B : Matrix S S ℝ) :
    weightedFrobeniusInner π A B =
      ∑ x : S, ∑ y : S, symmetrizedMarkov A π x y * symmetrizedMarkov B π x y := by
  rw [weightedFrobeniusInner_def]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [symmetrizedMarkov_apply]
  have hsx : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
  have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
  have hpy : π y ≠ 0 := (hπ y).ne'
  field_simp [hsx, hsy, hpy]
  rw [Real.sq_sqrt (hπ x).le, Real.sq_sqrt (hπ y).le]
  ring

/-- Squared $\pi$-weighted Frobenius norm $\|A\|_{F,\pi}^2 = \langle A, A \rangle_{F,\pi}$. -/
noncomputable def weightedFrobeniusNormSq (π : S → ℝ) (A : Matrix S S ℝ) : ℝ :=
  weightedFrobeniusInner π A A

/-- Definitional equality for `ProbabilityTheory.weightedFrobeniusNormSq`. -/
lemma weightedFrobeniusNormSq_def (π : S → ℝ) (A : Matrix S S ℝ) :
    weightedFrobeniusNormSq π A = weightedFrobeniusInner π A A := rfl

lemma weightedFrobeniusNormSq_eq_sum (π : S → ℝ) (A : Matrix S S ℝ) :
    weightedFrobeniusNormSq π A = ∑ x : S, ∑ y : S, (π x / π y) * (A x y) ^ 2 := by
  rw [weightedFrobeniusNormSq_def, weightedFrobeniusInner_def]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

lemma weightedFrobeniusNormSq_nonneg {π : S → ℝ} (hπ : ∀ x, 0 < π x) (A : Matrix S S ℝ) :
    0 ≤ weightedFrobeniusNormSq π A := by
  rw [weightedFrobeniusNormSq_eq_sum]
  exact sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
    mul_nonneg (div_nonneg (hπ x).le (hπ y).le) (sq_nonneg _)

/-- Positive-definiteness: when $\pi > 0$, $\|A\|_{F,\pi}^2 = 0$ if and only if $A = 0$. -/
theorem weightedFrobeniusNormSq_eq_zero_iff {π : S → ℝ} (hπ : ∀ x, 0 < π x) (A : Matrix S S ℝ) :
    weightedFrobeniusNormSq π A = 0 ↔ A = 0 := by
  rw [weightedFrobeniusNormSq_eq_sum]
  constructor
  · intro h
    have h1 := (sum_eq_zero_iff_of_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
      mul_nonneg (div_nonneg (hπ x).le (hπ y).le) (sq_nonneg (A x y))).mp h
    ext x y
    have hx := (sum_eq_zero_iff_of_nonneg fun z _ ↦
      mul_nonneg (div_nonneg (hπ x).le (hπ z).le) (sq_nonneg (A x z))).mp
        (h1 x (mem_univ x)) y (mem_univ y)
    rcases mul_eq_zero.mp hx with hdiv | hsq
    · exact absurd hdiv (div_pos (hπ x) (hπ y)).ne'
    · exact sq_eq_zero_iff.mp hsq
  · intro h; subst h; simp

/-- Bridge to Euclidean Frobenius norm squared of `symmetrizedMarkov A π`. -/
theorem weightedFrobeniusNormSq_eq_sum_sq_symmetrizedMarkov {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (A : Matrix S S ℝ) :
    weightedFrobeniusNormSq π A = ∑ x : S, ∑ y : S, (symmetrizedMarkov A π x y) ^ 2 := by
  rw [weightedFrobeniusNormSq_def, weightedFrobeniusInner_eq_frobenius_symmetrizedMarkov hπ]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ (sq _).symm

/-- Exact norm of $I - \Pi$ for a strictly positive probability distribution:
$\|I - \Pi\|_{F,\pi}^2 = |S| - 1$. -/
theorem weightedFrobeniusNormSq_one_sub_stationaryProj [DecidableEq S] {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    weightedFrobeniusNormSq π (1 - stationaryProj π) = (Fintype.card S : ℝ) - 1 := by
  rw [weightedFrobeniusNormSq_eq_sum]
  have hinner (x : S) : ∑ y : S, (π x / π y) * ((1 - stationaryProj π) x y) ^ 2 = 1 - π x := by
    have hsplit : ∑ y : S, (π x / π y) * ((1 - stationaryProj π) x y) ^ 2 =
        ∑ y : S, (if y = x then (1 - 2 * π x) else 0) + ∑ y : S, π x * π y := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ ↦ ?_
      simp only [Matrix.sub_apply, Matrix.one_apply, stationaryProj_apply]
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]; field_simp [(hπ y).ne']; ring
      · have hxy : x ≠ y := Ne.symm hyx
        simp only [hyx, hxy, ↓reduceIte, zero_sub, neg_sq, zero_add]
        field_simp [(hπ y).ne']
    rw [hsplit, sum_ite_eq', ← mul_sum, hπ_prob.sum_eq_one]
    simp only [mem_univ, ↓reduceIte, mul_one]
    ring
  simp_rw [hinner, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    hπ_prob.sum_eq_one]

/-- Left multiplication by a $\pi$-stationary stochastic matrix contracts the weighted Frobenius
norm: $\|P A\|_{F,\pi}^2 \le \|A\|_{F,\pi}^2$. -/
theorem weightedFrobeniusNormSq_mul_le_of_isStochasticMatrix {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 < π x)
    (A : Matrix S S ℝ) :
    weightedFrobeniusNormSq π (P * A) ≤ weightedFrobeniusNormSq π A := by
  rw [weightedFrobeniusNormSq_eq_sum, weightedFrobeniusNormSq_eq_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun y _ ↦ ?_
  have hpt (x : S) : ((P * A) x y) ^ 2 ≤ ∑ z : S, P x z * (A z y) ^ 2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset S)
      (fun z ↦ √(P x z)) (fun z ↦ √(P x z) * A z y)
    have h1 : ∑ z : S, √(P x z) * (√(P x z) * A z y) = (P * A) x y := by
      rw [Matrix.mul_apply]
      exact sum_congr rfl fun z _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hP.nonneg x z)]
    have h2 : ∑ z : S, (√(P x z)) ^ 2 = 1 := by
      simpa [Real.sq_sqrt (hP.nonneg x _)] using hP.row_sum x
    have h3 : ∑ z : S, (√(P x z) * A z y) ^ 2 = ∑ z : S, P x z * (A z y) ^ 2 :=
      sum_congr rfl fun z _ ↦ by rw [mul_pow, Real.sq_sqrt (hP.nonneg x z)]
    rwa [h1, h2, h3, one_mul] at hcs
  calc ∑ x : S, (π x / π y) * ((P * A) x y) ^ 2
      ≤ ∑ x : S, (π x / π y) * ∑ z : S, P x z * (A z y) ^ 2 :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (div_nonneg (hπ x).le (hπ y).le)
    _ = ∑ z : S, (∑ x : S, π x * P x z) / π y * (A z y) ^ 2 := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [sum_div, sum_mul]
        exact sum_congr rfl fun x _ ↦ by ring
    _ = ∑ z : S, (π z / π y) * (A z y) ^ 2 :=
        sum_congr rfl fun z _ ↦ by
          have hz := congrFun ((isStationaryMeasure_iff P π).mp hstat) z
          simp only [Matrix.vecMul, dotProduct] at hz
          rw [hz]

/-- Universal Frobenius upper bound: every $\pi$-stationary stochastic matrix satisfies
$\|P - \Pi\|_{F,\pi}^2 \le |S| - 1$. -/
theorem weightedFrobeniusNormSq_sub_stationaryProj_le {P : Matrix S S ℝ}
    {π : S → ℝ} (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    weightedFrobeniusNormSq π (P - stationaryProj π) ≤ (Fintype.card S : ℝ) - 1 := by
  classical
  have hfac : P * (1 - stationaryProj π) = P - stationaryProj π := by
    rw [Matrix.mul_sub, Matrix.mul_one, mul_stationaryProj_of_row_sum π hP.row_sum]
  rw [← hfac, ← weightedFrobeniusNormSq_one_sub_stationaryProj hπ_prob hπ]
  exact weightedFrobeniusNormSq_mul_le_of_isStochasticMatrix hP hstat hπ _

/-- Antitonicity of the squared weighted Frobenius distance $t \mapsto \|P^t - \Pi\|_{F,\pi}^2$. -/
theorem weightedFrobeniusNormSq_pow_sub_stationaryProj_antitone [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 < π x) :
    Antitone (fun t : ℕ ↦ weightedFrobeniusNormSq π (P ^ t - stationaryProj π)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hfac : P * (P ^ t - stationaryProj π) = P ^ (t + 1) - stationaryProj π := by
    rw [Matrix.mul_sub, ← pow_succ', mul_stationaryProj_of_row_sum π hP.row_sum]
  rw [← hfac]
  exact weightedFrobeniusNormSq_mul_le_of_isStochasticMatrix hP hstat hπ _

/-- Weighted Frobenius mixing time $t_{F,\pi}(\varepsilon) = \inf\{t \in \mathbb{N} :
\|P^t - \Pi\|_{F,\pi}^2 \le \varepsilon\}$ (guard with `∃ t, ...`). -/
noncomputable def weightedFrobeniusMixingTime [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ)
    (ε : ℝ) : ℕ :=
  sInf {t : ℕ | weightedFrobeniusNormSq π (P ^ t - stationaryProj π) ≤ ε}

/-- Definitional equality for `ProbabilityTheory.weightedFrobeniusMixingTime`. -/
lemma weightedFrobeniusMixingTime_def [DecidableEq S] (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    weightedFrobeniusMixingTime P π ε =
      sInf {t : ℕ | weightedFrobeniusNormSq π (P ^ t - stationaryProj π) ≤ ε} := rfl

lemma weightedFrobeniusMixingTime_le_of_le [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    {ε : ℝ} {t : ℕ} (ht : weightedFrobeniusNormSq π (P ^ t - stationaryProj π) ≤ ε) :
    weightedFrobeniusMixingTime P π ε ≤ t :=
  Nat.sInf_le ht

/-- Guarded attainment for `weightedFrobeniusMixingTime`. -/
theorem weightedFrobeniusNormSq_mixingTime_le [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    {ε : ℝ} (h : ∃ t : ℕ, weightedFrobeniusNormSq π (P ^ t - stationaryProj π) ≤ ε) :
    weightedFrobeniusNormSq π (P ^ weightedFrobeniusMixingTime P π ε - stationaryProj π) ≤ ε :=
  Nat.sInf_mem (show {t : ℕ | weightedFrobeniusNormSq π (P ^ t - stationaryProj π) ≤ ε}.Nonempty
    from h)

end WeightedFrobenius

/-! ### 2. State-space partitions, Gibbs averaging kernels, and projection chains -/

section PartitionDefs

variable {S I : Type*} [Fintype S] [DecidableEq I]

/-- Block mass distribution $\overline{\pi}(i) = \sum_{x \in b^{-1}(i)} \pi(x)$ induced by a
block-labeling map $b : S \to I$. -/
def blockMass (π : S → ℝ) (b : S → I) (i : I) : ℝ :=
  ∑ x : S, if b x = i then π x else 0

/-- Definitional equality for `ProbabilityTheory.blockMass`. -/
lemma blockMass_def (π : S → ℝ) (b : S → I) (i : I) :
    blockMass π b i = ∑ x : S, if b x = i then π x else 0 := rfl

lemma blockMass_nonneg {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (b : S → I) (i : I) :
    0 ≤ blockMass π b i :=
  sum_nonneg fun x _ ↦ by split_ifs <;> [exact hπ x; exact le_rfl]

/-- For a surjective block map and strictly positive $\pi$, every block has positive mass. -/
theorem blockMass_pos {π : S → ℝ} (hπ : ∀ x, 0 < π x) {b : S → I} (hb : Function.Surjective b)
    (i : I) : 0 < blockMass π b i := by
  obtain ⟨x₀, hx₀⟩ := hb i
  rw [blockMass_def]
  have hle := single_le_sum (f := fun x : S ↦ if b x = i then π x else 0)
    (fun x _ ↦ by split_ifs <;> [exact (hπ x).le; exact le_rfl]) (mem_univ x₀)
  simp only [hx₀, ↓reduceIte] at hle
  exact lt_of_lt_of_le (hπ x₀) hle

/-- The block mass of any element's own block is positive when $\pi > 0$. -/
lemma blockMass_apply_pos {π : S → ℝ} (hπ : ∀ x, 0 < π x) (b : S → I) (x : S) :
    0 < blockMass π b (b x) := by
  rw [blockMass_def]
  have hle := single_le_sum (f := fun z : S ↦ if b z = b x then π z else 0)
    (fun z _ ↦ by split_ifs <;> [exact (hπ z).le; exact le_rfl]) (mem_univ x)
  simp only [↓reduceIte] at hle
  exact lt_of_lt_of_le (hπ x) hle

/-- The block masses induced by any finite probability distribution form a probability distribution
on the block index type $I$. -/
theorem isProbDist_blockMass [Fintype I] {π : S → ℝ} (hπ : IsProbDist π) (b : S → I) :
    IsProbDist (blockMass π b) := by
  refine ⟨fun i ↦ blockMass_nonneg hπ.nonneg b i, ?_⟩
  simp only [blockMass_def]
  rw [sum_comm]
  simpa [sum_ite_eq] using hπ.sum_eq_one

/-- Gibbs averaging kernel $G$ associated with a partition map $b : S \to I$ and weights $\pi$:
$G(x, y) = \mathbf{1}_{b(y) = b(x)}\,\pi(y) / \overline{\pi}(b(x))$. -/
noncomputable def gibbsKernel (π : S → ℝ) (b : S → I) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ if b y = b x then π y / blockMass π b (b x) else 0

/-- Definitional equality for `ProbabilityTheory.gibbsKernel`. -/
lemma gibbsKernel_def (π : S → ℝ) (b : S → I) :
    gibbsKernel π b = Matrix.of fun x y ↦ if b y = b x then π y / blockMass π b (b x) else 0 :=
  rfl

@[simp, grind =]
lemma gibbsKernel_apply (π : S → ℝ) (b : S → I) (x y : S) :
    gibbsKernel π b x y = if b y = b x then π y / blockMass π b (b x) else 0 := rfl

end PartitionDefs

section GibbsProjection

variable {S I : Type*} [Fintype S] [DecidableEq I]

/-- The Gibbs averaging kernel is row-stochastic whenever $\pi > 0$. -/
theorem isStochasticMatrix_gibbsKernel {π : S → ℝ} (hπ : ∀ x, 0 < π x) (b : S → I) :
    IsStochasticMatrix (gibbsKernel π b) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [gibbsKernel_apply]
    split_ifs
    · exact div_nonneg (hπ y).le (blockMass_apply_pos hπ b x).le
    · exact le_rfl
  · simp only [gibbsKernel_apply]
    have hsum : ∑ y : S, (if b y = b x then π y / blockMass π b (b x) else 0) =
        (∑ y : S, if b y = b x then π y else 0) / blockMass π b (b x) := by
      rw [sum_div]
      exact sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    rw [hsum, ← blockMass_def, div_self (blockMass_apply_pos hπ b x).ne']

/-- The Gibbs averaging kernel satisfies detailed balance with respect to $\pi$. -/
theorem isReversibleMeasure_gibbsKernel (π : S → ℝ) (b : S → I) :
    IsReversibleMeasure (gibbsKernel π b) π := fun x y ↦ by
  simp only [gibbsKernel_apply]
  by_cases h : b y = b x
  · simp only [h, ↓reduceIte]; ring
  · simp [h, Ne.symm h]

/-- The Gibbs averaging kernel has stationary distribution $\pi$ whenever $\pi > 0$. -/
theorem isStationaryMeasure_gibbsKernel {π : S → ℝ} (hπ : ∀ x, 0 < π x) (b : S → I) :
    IsStationaryMeasure (gibbsKernel π b) π :=
  (isReversibleMeasure_gibbsKernel π b).isStationaryMeasure (isStochasticMatrix_gibbsKernel hπ b)

/-- Action of `gibbsKernel π b` on $f : S \to \mathbb{R}$ as conditional block average. -/
theorem gibbsKernel_mulVec (π : S → ℝ) (b : S → I) (f : S → ℝ) (x : S) :
    (gibbsKernel π b *ᵥ f) x =
      (blockMass π b (b x))⁻¹ * ∑ y : S, if b y = b x then π y * f y else 0 := by
  simp only [Matrix.mulVec, dotProduct, gibbsKernel_apply, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> ring

/-- `gibbsKernel π b *ᵥ f` is constant on each block of $b$. -/
lemma gibbsKernel_mulVec_eq_of_eq (π : S → ℝ) (b : S → I) (f : S → ℝ) {x₁ x₂ : S}
    (h : b x₁ = b x₂) : (gibbsKernel π b *ᵥ f) x₁ = (gibbsKernel π b *ᵥ f) x₂ := by
  simp only [gibbsKernel_mulVec, h]

/-- `gibbsKernel π b` fixes every block-constant function when $\pi > 0$. -/
theorem gibbsKernel_mulVec_of_block_const {π : S → ℝ} (hπ : ∀ x, 0 < π x) (b : S → I)
    {f : S → ℝ} (hf : ∀ x y, b x = b y → f x = f y) : gibbsKernel π b *ᵥ f = f := by
  ext x
  rw [gibbsKernel_mulVec]
  have hsum : ∑ y : S, (if b y = b x then π y * f y else 0) =
      blockMass π b (b x) * f x := by
    rw [blockMass_def, sum_mul]
    exact sum_congr rfl fun y _ ↦ by
      by_cases hy : b y = b x
      · simp [hy, hf y x hy]
      · simp [hy]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (blockMass_apply_pos hπ b x).ne', one_mul]

/-- The Gibbs averaging kernel is idempotent ($G^2 = G$) whenever $\pi > 0$. -/
theorem gibbsKernel_mul_self {π : S → ℝ} (hπ : ∀ x, 0 < π x) (b : S → I) :
    gibbsKernel π b * gibbsKernel π b = gibbsKernel π b := by
  classical
  ext x y
  have hcol : (gibbsKernel π b * gibbsKernel π b) *ᵥ (fun z ↦ if z = y then 1 else 0) =
      gibbsKernel π b *ᵥ (fun z ↦ if z = y then 1 else 0) := by
    rw [← Matrix.mulVec_mulVec]
    exact gibbsKernel_mulVec_of_block_const hπ b fun x₁ x₂ h ↦
      gibbsKernel_mulVec_eq_of_eq π b _ h
  simpa [Matrix.mulVec, dotProduct] using congrFun hcol x

/-- Right absorption of the stationary projection: $G \Pi = \Pi$ when $\pi > 0$. -/
theorem gibbsKernel_mul_stationaryProj {π : S → ℝ} (hπ : ∀ x, 0 < π x) (b : S → I) :
    gibbsKernel π b * stationaryProj π = stationaryProj π :=
  mul_stationaryProj_of_row_sum π (isStochasticMatrix_gibbsKernel hπ b).row_sum

/-- Left absorption of the stationary projection: $\Pi G = \Pi$ when $\pi > 0$. -/
theorem stationaryProj_mul_gibbsKernel {π : S → ℝ} (hπ : ∀ x, 0 < π x) (b : S → I) :
    stationaryProj π * gibbsKernel π b = stationaryProj π := by
  refine stationaryProj_mul_of_invariant fun y ↦ ?_
  have hy := congrFun ((isStationaryMeasure_iff _ _).mp (isStationaryMeasure_gibbsKernel hπ b)) y
  simpa [Matrix.vecMul, dotProduct] using hy

/-- Self-adjointness of `gibbsKernel π b` in $\ell^2(\pi)$. -/
theorem l2Inner_gibbsKernel_mulVec (π : S → ℝ) (b : S → I) (f g : S → ℝ) :
    l2Inner π (gibbsKernel π b *ᵥ f) g = l2Inner π f (gibbsKernel π b *ᵥ g) :=
  l2Inner_mulVec_eq (isReversibleMeasure_gibbsKernel π b) f g

/-- Symmetry of the symmetrized Gibbs kernel when $\pi > 0$. -/
theorem isSymm_symmetrizedMarkov_gibbsKernel {π : S → ℝ} (hπ : ∀ x, 0 < π x) (b : S → I) :
    (symmetrizedMarkov (gibbsKernel π b) π).IsSymm :=
  isSymm_symmetrizedMarkov (isReversibleMeasure_gibbsKernel π b) hπ

/-- Idempotence of the symmetrized Gibbs kernel when $\pi > 0$: it is an orthogonal projection in
`EuclideanSpace ℝ S`. -/
theorem symmetrizedMarkov_gibbsKernel_mul_self {π : S → ℝ} (hπ : ∀ x, 0 < π x) (b : S → I) :
    symmetrizedMarkov (gibbsKernel π b) π * symmetrizedMarkov (gibbsKernel π b) π =
      symmetrizedMarkov (gibbsKernel π b) π := by
  classical
  have h2 := symmetrizedMarkov_pow (P := gibbsKernel π b) hπ 2
  rw [sq, sq, gibbsKernel_mul_self hπ b] at h2
  exact h2

/-- Symmetry of `symmetrizedMarkov (gibbsKernel π b - stationaryProj π) π` when $\pi > 0$. -/
theorem isSymm_symmetrizedMarkov_gibbsKernel_sub_stationaryProj {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (b : S → I) : (symmetrizedMarkov (gibbsKernel π b - stationaryProj π) π).IsSymm := by
  refine isSymm_symmetrizedMarkov ?_ hπ
  intro x y
  simp only [Matrix.sub_apply, stationaryProj_apply, mul_sub]
  rw [isReversibleMeasure_gibbsKernel π b x y, mul_comm (π x) (π y)]

/-- Idempotence of `symmetrizedMarkov (gibbsKernel π b - stationaryProj π) π` when $\pi > 0$ is a
probability distribution: $G - \Pi$ induces an orthogonal projection on $\ell^2_0(\pi)$. -/
theorem symmetrizedMarkov_gibbsKernel_sub_stationaryProj_mul_self {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (b : S → I) :
    symmetrizedMarkov (gibbsKernel π b - stationaryProj π) π *
        symmetrizedMarkov (gibbsKernel π b - stationaryProj π) π =
      symmetrizedMarkov (gibbsKernel π b - stationaryProj π) π := by
  classical
  have hidem : (gibbsKernel π b - stationaryProj π) * (gibbsKernel π b - stationaryProj π) =
      gibbsKernel π b - stationaryProj π := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, gibbsKernel_mul_self hπ b,
      gibbsKernel_mul_stationaryProj hπ b, stationaryProj_mul_gibbsKernel hπ b,
      stationaryProj_mul_self hπ_prob.sum_eq_one]
    abel
  have h2 := symmetrizedMarkov_pow (P := gibbsKernel π b - stationaryProj π) hπ 2
  rw [sq, sq, hidem] at h2
  exact h2

/-- Exact rank of `gibbsKernel π b`: equals $|I|$ when $b : S \to I$ is surjective and $\pi > 0$. -/
theorem rank_gibbsKernel [Fintype I] {π : S → ℝ} (hπ : ∀ x, 0 < π x) {b : S → I}
    (hb : Function.Surjective b) : (gibbsKernel π b).rank = Fintype.card I := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun g x ↦ g (b x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hL_inj : Function.Injective L := fun g₁ g₂ h ↦ funext fun i ↦ by
    obtain ⟨x, rfl⟩ := hb i
    exact congrFun h x
  have hrange : LinearMap.range (gibbsKernel π b).mulVecLin = LinearMap.range L := by
    ext f
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨fun i ↦ (gibbsKernel π b *ᵥ v) (Classical.choose (hb i)), funext fun x ↦ ?_⟩
      exact gibbsKernel_mulVec_eq_of_eq π b v (Classical.choose_spec (hb (b x)))
    · rintro ⟨g, rfl⟩
      exact ⟨L g, gibbsKernel_mulVec_of_block_const hπ b fun x y hxy ↦ congrArg g hxy⟩
  rw [Matrix.rank, Matrix.cRank_toNat_eq_finrank, ← Matrix.range_mulVecLin, hrange,
    LinearMap.finrank_range_of_inj hL_inj, Module.finrank_pi]

/-- Exact rank of `gibbsKernel π b - stationaryProj π`: equals $|I| - 1$ when $b : S \to I$ is
surjective and $\pi > 0$ is a probability distribution. -/
theorem rank_gibbsKernel_sub_stationaryProj [Fintype I] {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {b : S → I} (hb : Function.Surjective b) :
    (gibbsKernel π b - stationaryProj π).rank = Fintype.card I - 1 := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun g x ↦ g (b x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φ : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∑ i : I, blockMass π b i * g i
      map_add' := fun g₁ g₂ ↦ by simp [mul_add, sum_add_distrib]
      map_smul' := fun c g ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring }
  have hL_inj : Function.Injective L := fun g₁ g₂ h ↦ funext fun i ↦ by
    obtain ⟨x, rfl⟩ := hb i
    exact congrFun h x
  have hsum_L (g : I → ℝ) : ∑ x : S, π x * g (b x) = φ g := by
    change ∑ x : S, π x * g (b x) = ∑ i : I, blockMass π b i * g i
    simp_rw [blockMass_def, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    simp [ite_mul]
  have hrange : LinearMap.range (gibbsKernel π b - stationaryProj π).mulVecLin =
      LinearMap.range (L.comp (LinearMap.ker φ).subtype) := by
    ext f
    simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Matrix.mulVecLin_apply, Subtype.exists, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩
      set c : ℝ := ∑ y : S, π y * v y
      refine ⟨fun i ↦ (gibbsKernel π b *ᵥ v) (Classical.choose (hb i)) - c, ?_, funext fun x ↦ ?_⟩
      · rw [← hsum_L]
        have hstep : ∑ x : S, π x * ((gibbsKernel π b *ᵥ v) (Classical.choose (hb (b x))) - c) =
            ∑ x : S, π x * (gibbsKernel π b *ᵥ v) x - c * ∑ x : S, π x := by
          simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mul_comm c]
          congr 1
          exact sum_congr rfl fun x _ ↦ by
            rw [gibbsKernel_mulVec_eq_of_eq π b v (Classical.choose_spec (hb (b x)))]
        have hG : ∑ x : S, π x * (gibbsKernel π b *ᵥ v) x = c := by
          have := l2Inner_gibbsKernel_mulVec π b v (fun _ ↦ 1)
          have h1 : gibbsKernel π b *ᵥ (fun _ : S ↦ (1 : ℝ)) = fun _ ↦ 1 :=
            gibbsKernel_mulVec_of_block_const hπ b fun _ _ _ ↦ rfl
          rw [h1] at this
          simpa [l2Inner_def, c] using this
        rw [hstep, hG, hπ_prob.sum_eq_one, mul_one, sub_self]
      · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sub_mulVec, Pi.sub_apply,
          stationaryProj_mulVec, c]
        rw [gibbsKernel_mulVec_eq_of_eq π b v (Classical.choose_spec (hb (b x)))]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨L g, ?_⟩
      have hGL : gibbsKernel π b *ᵥ L g = L g :=
        gibbsKernel_mulVec_of_block_const hπ b (f := L g) fun x y hxy ↦ congrArg g hxy
      rw [Matrix.sub_mulVec, hGL]
      ext x
      simp only [Pi.sub_apply, stationaryProj_mulVec, L, LinearMap.coe_mk, AddHom.coe_mk,
        hsum_L g, hg, sub_zero]
  have hφ_surj : Function.Surjective φ := fun r ↦ ⟨fun _ ↦ r, by
    change ∑ i : I, blockMass π b i * r = r
    rw [← sum_mul, (isProbDist_blockMass hπ_prob b).sum_eq_one, one_mul]⟩
  have hker_add := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self, Module.finrank_pi]
    at hker_add
  have hcomp_inj : Function.Injective (L.comp (LinearMap.ker φ).subtype) :=
    hL_inj.comp Subtype.val_injective
  rw [Matrix.rank, Matrix.cRank_toNat_eq_finrank, ← Matrix.range_mulVecLin, hrange,
    LinearMap.finrank_range_of_inj hcomp_inj]
  omega

end GibbsProjection

/-! ### 3. Gibbs-invariant kernels, projection chains, and partition coarsening -/

section GibbsInvariantAndProjChain

variable {S I : Type*} [Fintype S] [DecidableEq I]

/-- A transition matrix $Q$ belongs to the Gibbs-invariant family $\mathcal{G}$ for $(\pi, b)$ if it
is row-stochastic, $\pi$-stationary, and satisfies $G Q G = Q$. -/
def IsGibbsInvariant (π : S → ℝ) (b : S → I) (Q : Matrix S S ℝ) : Prop :=
  IsStochasticMatrix Q ∧ IsStationaryMeasure Q π ∧ gibbsKernel π b * Q * gibbsKernel π b = Q

/-- Definitional equality for `ProbabilityTheory.IsGibbsInvariant`. -/
lemma isGibbsInvariant_def (π : S → ℝ) (b : S → I) (Q : Matrix S S ℝ) :
    IsGibbsInvariant π b Q =
      (IsStochasticMatrix Q ∧ IsStationaryMeasure Q π ∧
        gibbsKernel π b * Q * gibbsKernel π b = Q) := rfl

@[simp, grind =]
lemma isGibbsInvariant_iff (π : S → ℝ) (b : S → I) (Q : Matrix S S ℝ) :
    IsGibbsInvariant π b Q ↔
      IsStochasticMatrix Q ∧ IsStationaryMeasure Q π ∧
        gibbsKernel π b * Q * gibbsKernel π b = Q := Iff.rfl

/-- Projection chain $\overline{P}$ on the block space $I$:
$\overline{P}(i, j) = \overline{\pi}(i)^{-1} \sum_{b(x) = i,\, b(y) = j} \pi(x) P(x, y)$. -/
noncomputable def projChain (π : S → ℝ) (b : S → I) (P : Matrix S S ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j ↦
    (blockMass π b i)⁻¹ * ∑ x : S, ∑ y : S, if b x = i ∧ b y = j then π x * P x y else 0

/-- Definitional equality for `ProbabilityTheory.projChain`. -/
lemma projChain_def (π : S → ℝ) (b : S → I) (P : Matrix S S ℝ) :
    projChain π b P = Matrix.of fun i j ↦
      (blockMass π b i)⁻¹ * ∑ x : S, ∑ y : S, if b x = i ∧ b y = j then π x * P x y else 0 := rfl

@[simp, grind =]
lemma projChain_apply (π : S → ℝ) (b : S → I) (P : Matrix S S ℝ) (i j : I) :
    projChain π b P i j =
      (blockMass π b i)⁻¹ * ∑ x : S, ∑ y : S, if b x = i ∧ b y = j then π x * P x y else 0 := rfl

/-- Entrywise block formula for the Gibbs-averaged kernel $G P G$:
$(G P G)(x, y) = \overline{P}(b(x), b(y))\,(\pi(y) / \overline{\pi}(b(y)))$. -/
theorem gibbsAvg_apply (π : S → ℝ) (b : S → I) (P : Matrix S S ℝ) (x y : S) :
    (gibbsKernel π b * P * gibbsKernel π b) x y =
      projChain π b P (b x) (b y) * (π y / blockMass π b (b y)) := by
  simp only [Matrix.mul_apply, gibbsKernel_apply, projChain_apply]
  calc ∑ w : S, (∑ z : S, (if b z = b x then π z / blockMass π b (b x) else 0) * P z w) *
          (if b y = b w then π y / blockMass π b (b w) else 0)
      = ∑ z : S, ∑ w : S,
          (if b z = b x ∧ b w = b y then π z * P z w else 0) *
            ((blockMass π b (b x))⁻¹ * (π y / blockMass π b (b y))) := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦ ?_
        by_cases hzx : b z = b x <;> by_cases hwy : b w = b y
        · simp only [hzx, hwy, ↓reduceIte, and_self]; ring
        · have hyw : b y ≠ b w := Ne.symm hwy
          simp [hzx, hwy, hyw]
        · simp [hzx, hwy]
        · simp [hzx, hwy]
    _ = (blockMass π b (b x))⁻¹ *
          (∑ z : S, ∑ w : S, if b z = b x ∧ b w = b y then π z * P z w else 0) *
          (π y / blockMass π b (b y)) := by
        simp_rw [← sum_mul]; ring

/-- Equivalences for the Gibbs-invariance equation $G Q G = Q$: equivalent both to two-sided
fixedness $G Q = Q \land Q G = Q$ and to block-constancy of transition densities
$Q(x, y) / \pi(y)$. -/
theorem gibbsKernel_mul_mul_eq_iff {π : S → ℝ} (hπ : ∀ x, 0 < π x) (b : S → I)
    (Q : Matrix S S ℝ) :
    (gibbsKernel π b * Q * gibbsKernel π b = Q ↔
        gibbsKernel π b * Q = Q ∧ Q * gibbsKernel π b = Q) ∧
      (gibbsKernel π b * Q * gibbsKernel π b = Q ↔
        ∀ x₁ x₂ y₁ y₂ : S, b x₁ = b x₂ → b y₁ = b y₂ → Q x₁ y₁ / π y₁ = Q x₂ y₂ / π y₂) := by
  have hGG := gibbsKernel_mul_self hπ b
  constructor
  · refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hL, hR⟩ ↦ by rw [hL, hR]⟩
    · calc gibbsKernel π b * Q = gibbsKernel π b * (gibbsKernel π b * Q * gibbsKernel π b) := by
            rw [h]
        _ = (gibbsKernel π b * gibbsKernel π b) * Q * gibbsKernel π b := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [hGG, h]
    · calc Q * gibbsKernel π b = (gibbsKernel π b * Q * gibbsKernel π b) * gibbsKernel π b := by
            rw [h]
        _ = gibbsKernel π b * Q * (gibbsKernel π b * gibbsKernel π b) := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [hGG, h]
  · constructor
    · intro h x₁ x₂ y₁ y₂ hx hy
      rw [← h, gibbsAvg_apply, gibbsAvg_apply, hx, hy]
      have h1 : π y₁ ≠ 0 := (hπ y₁).ne'
      have h2 : π y₂ ≠ 0 := (hπ y₂).ne'
      field_simp [h1, h2]
    · intro h
      ext x y
      rw [gibbsAvg_apply, projChain_apply]
      have hsum : ∑ u : S, ∑ v : S, (if b u = b x ∧ b v = b y then π u * Q u v else 0) =
          blockMass π b (b x) * blockMass π b (b y) * (Q x y / π y) := by
        have hterm (u v : S) :
            (if b u = b x ∧ b v = b y then π u * Q u v else 0) =
              (if b u = b x then π u else 0) * (if b v = b y then π v else 0) * (Q x y / π y) := by
          by_cases hu : b u = b x <;> by_cases hv : b v = b y
          · simp only [hu, hv, and_self, ↓reduceIte]
            have hq := h u x v y hu hv
            have hvy : π v ≠ 0 := (hπ v).ne'
            calc π u * Q u v = π u * (π v * (Q u v / π v)) := by rw [mul_div_cancel₀ _ hvy]
              _ = π u * π v * (Q x y / π y) := by rw [hq]; ring
          · simp [hu, hv]
          · simp [hu, hv]
          · simp [hu, hv]
        simp_rw [hterm, ← sum_mul, ← mul_sum, ← blockMass_def, ← sum_mul, ← blockMass_def]
      rw [hsum]
      have hbx : blockMass π b (b x) ≠ 0 := (blockMass_apply_pos hπ b x).ne'
      have hby : blockMass π b (b y) ≠ 0 := (blockMass_apply_pos hπ b y).ne'
      have hpy : π y ≠ 0 := (hπ y).ne'
      field_simp [hbx, hby, hpy]

/-- The stationary projection `stationaryProj π` is Gibbs-invariant whenever $\pi > 0$ is a
probability distribution. -/
theorem isGibbsInvariant_stationaryProj {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (b : S → I) : IsGibbsInvariant π b (stationaryProj π) := by
  refine ⟨⟨fun _ y ↦ hπ_prob.nonneg y, fun _ ↦ hπ_prob.sum_eq_one⟩, ?_, ?_⟩
  · ext y
    simp only [Matrix.vecMul, dotProduct, stationaryProj_apply, ← sum_mul, hπ_prob.sum_eq_one,
      one_mul]
  · rw [gibbsKernel_mul_stationaryProj hπ b, stationaryProj_mul_gibbsKernel hπ b]

/-- For every $\pi$-stationary stochastic matrix $P$, its Gibbs average $G P G$ belongs to
`IsGibbsInvariant π b`. -/
theorem isGibbsInvariant_gibbsAvg {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 < π x) (b : S → I) :
    IsGibbsInvariant π b (gibbsKernel π b * P * gibbsKernel π b) := by
  have hG := isStochasticMatrix_gibbsKernel hπ b
  have hGstat := isStationaryMeasure_gibbsKernel hπ b
  refine ⟨(hG.mul hP).mul hG, ?_, ?_⟩
  · rw [isStationaryMeasure_iff, Matrix.mul_assoc, ← Matrix.vecMul_vecMul, hGstat,
      ← Matrix.vecMul_vecMul, hstat, hGstat]
  · calc gibbsKernel π b * (gibbsKernel π b * P * gibbsKernel π b) * gibbsKernel π b
        = (gibbsKernel π b * gibbsKernel π b) * P * (gibbsKernel π b * gibbsKernel π b) := by
          simp only [Matrix.mul_assoc]
      _ = gibbsKernel π b * P * gibbsKernel π b := by rw [gibbsKernel_mul_self hπ b]

/-- The Gibbs-invariant family `IsGibbsInvariant π b` is convex. -/
theorem IsGibbsInvariant.convex_comb {π : S → ℝ} {b : S → I} {Q₁ Q₂ : Matrix S S ℝ} {t : ℝ}
    (h1 : IsGibbsInvariant π b Q₁) (h2 : IsGibbsInvariant π b Q₂) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsGibbsInvariant π b (t • Q₁ + (1 - t) • Q₂) := by
  refine ⟨⟨fun x y ↦ add_nonneg (mul_nonneg ht0 (h1.1.nonneg x y))
      (mul_nonneg (sub_nonneg.mpr ht1) (h2.1.nonneg x y)), fun x ↦ ?_⟩, ?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      h1.1.row_sum x, h2.1.row_sum x]
    ring
  · rw [isStationaryMeasure_iff, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul,
      h1.2.1, h2.2.1]
    ext y; simp; ring
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h1.2.2, h2.2.2]

/-- The projection chain $\overline{P}$ is row-stochastic when $b$ is surjective, $P$ is
row-stochastic, and $\pi > 0$. -/
theorem isStochasticMatrix_projChain [Fintype I] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : ∀ x, 0 < π x) {b : S → I} (hb : Function.Surjective b) :
    IsStochasticMatrix (projChain π b P) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [projChain_apply]
    refine mul_nonneg (inv_nonneg.mpr (blockMass_pos hπ hb i).le)
      (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ ?_)
    split_ifs
    · exact mul_nonneg (hπ x).le (hP.nonneg x y)
    · exact le_rfl
  · simp only [projChain_apply, ← mul_sum]
    have hsum : ∑ j : I, ∑ x : S, ∑ y : S, (if b x = i ∧ b y = j then π x * P x y else 0) =
        blockMass π b i := by
      rw [sum_comm]
      calc ∑ x : S, ∑ j : I, ∑ y : S, (if b x = i ∧ b y = j then π x * P x y else 0)
          = ∑ x : S, ∑ y : S, ∑ j : I, (if b x = i ∧ b y = j then π x * P x y else 0) :=
            sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ x : S, ∑ y : S, if b x = i then π x * P x y else 0 :=
            sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
              by_cases hx : b x = i <;> simp [hx]
        _ = ∑ x : S, if b x = i then π x else 0 :=
            sum_congr rfl fun x _ ↦ by
              by_cases hx : b x = i
              · simp only [hx, ↓reduceIte, ← mul_sum, hP.row_sum x, mul_one]
              · simp [hx]
        _ = blockMass π b i := rfl
    rw [hsum, inv_mul_cancel₀ (blockMass_pos hπ hb i).ne']

/-- The block mass distribution $\overline{\pi}$ is stationary for $\overline{P}$ whenever
$\pi$ is stationary for $P$, $b$ is surjective, and $\pi > 0$. -/
theorem isStationaryMeasure_projChain [Fintype I] {P : Matrix S S ℝ} {π : S → ℝ}
    (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 < π x) {b : S → I}
    (hb : Function.Surjective b) :
    IsStationaryMeasure (projChain π b P) (blockMass π b) := by
  ext j
  simp only [Matrix.vecMul, dotProduct, projChain_apply]
  have hcancel (i : I) :
      blockMass π b i * ((blockMass π b i)⁻¹ *
          ∑ x : S, ∑ y : S, if b x = i ∧ b y = j then π x * P x y else 0) =
        ∑ x : S, ∑ y : S, if b x = i ∧ b y = j then π x * P x y else 0 := by
    rw [← mul_assoc, mul_inv_cancel₀ (blockMass_pos hπ hb i).ne', one_mul]
  simp_rw [hcancel]
  rw [sum_comm]
  calc ∑ x : S, ∑ i : I, ∑ y : S, (if b x = i ∧ b y = j then π x * P x y else 0)
      = ∑ x : S, ∑ y : S, ∑ i : I, (if b x = i ∧ b y = j then π x * P x y else 0) :=
        sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ x : S, ∑ y : S, if b y = j then π x * P x y else 0 :=
        sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
          by_cases hy : b y = j <;> simp [hy]
    _ = ∑ y : S, if b y = j then ∑ x : S, π x * P x y else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ ↦ by by_cases hy : b y = j <;> simp [hy]
    _ = blockMass π b j := by
        rw [blockMass_def]
        refine sum_congr rfl fun y _ ↦ ?_
        have hy := congrFun ((isStationaryMeasure_iff P π).mp hstat) y
        simp only [Matrix.vecMul, dotProduct] at hy
        rw [hy]

/-- Detailed balance of $P$ with respect to $\pi$ descends to detailed balance of $\overline{P}$
with respect to $\overline{\pi}$. -/
theorem isReversibleMeasure_projChain {P : Matrix S S ℝ} {π : S → ℝ}
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) {b : S → I}
    (hb : Function.Surjective b) :
    IsReversibleMeasure (projChain π b P) (blockMass π b) := fun i j ↦ by
  simp only [projChain_apply, ← mul_assoc, mul_inv_cancel₀ (blockMass_pos hπ hb i).ne',
    mul_inv_cancel₀ (blockMass_pos hπ hb j).ne', one_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  by_cases h : b x = i ∧ b y = j
  · simp only [h, and_self, ↓reduceIte, hrev x y]
  · have h' : ¬ (b y = j ∧ b x = i) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    simp [h, h']

/-- The projection chain of the Gibbs average $G P G$ equals $\overline{P}$. -/
theorem projChain_gibbsAvg {π : S → ℝ} (hπ : ∀ x, 0 < π x) {b : S → I}
    (hb : Function.Surjective b) (P : Matrix S S ℝ) :
    projChain π b (gibbsKernel π b * P * gibbsKernel π b) = projChain π b P := by
  ext i j
  conv_lhs => rw [projChain_apply]
  simp_rw [gibbsAvg_apply]
  have hsum : ∑ x : S, ∑ y : S,
        (if b x = i ∧ b y = j then π x * (projChain π b P (b x) (b y) *
          (π y / blockMass π b (b y))) else 0) =
      blockMass π b i * projChain π b P i j := by
    have hterm (x y : S) :
        (if b x = i ∧ b y = j then
            π x * (projChain π b P (b x) (b y) * (π y / blockMass π b (b y))) else 0) =
          (if b x = i then π x else 0) *
            ((if b y = j then π y else 0) * (projChain π b P i j / blockMass π b j)) := by
      by_cases hx : b x = i <;> by_cases hy : b y = j
      · simp only [hx, hy, and_self, ↓reduceIte]; ring
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    simp_rw [hterm, ← mul_sum, ← sum_mul, ← blockMass_def]
    have hbj : blockMass π b j ≠ 0 := (blockMass_pos hπ hb j).ne'
    field_simp [hbj]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (blockMass_pos hπ hb i).ne', one_mul]

/-- Power lifting formula: for every $t \ge 1$,
$((G P G)^t)(x, y) = (\overline{P}^t)(b(x), b(y))\,(\pi(y) / \overline{\pi}(b(y)))$. -/
theorem gibbsAvg_pow_apply [DecidableEq S] [Fintype I] {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    {b : S → I} (hb : Function.Surjective b) (P : Matrix S S ℝ) {t : ℕ} (ht : 1 ≤ t) (x y : S) :
    ((gibbsKernel π b * P * gibbsKernel π b) ^ t) x y =
      ((projChain π b P) ^ t) (b x) (b y) * (π y / blockMass π b (b y)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  induction k generalizing x y with
  | zero => simp [gibbsAvg_apply]
  | succ k ih =>
    conv_lhs => rw [pow_succ, Matrix.mul_apply]
    conv_rhs => rw [pow_succ, Matrix.mul_apply]
    have hsum : ∑ z : S, ((gibbsKernel π b * P * gibbsKernel π b) ^ (k + 1)) x z *
          (gibbsKernel π b * P * gibbsKernel π b) z y =
        ∑ r : I, (∑ z : S, if b z = r then π z else 0) *
          (((projChain π b P) ^ (k + 1)) (b x) r / blockMass π b r *
            projChain π b P r (b y) * (π y / blockMass π b (b y))) := by
      simp_rw [ih, gibbsAvg_apply]
      rw [← sum_fiberwise_of_maps_to (g := b) (t := (univ : Finset I)) (fun _ _ ↦ mem_univ _)]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [sum_filter, sum_mul]
      refine sum_congr rfl fun z _ ↦ ?_
      by_cases hz : b z = r
      · simp only [hz, ↓reduceIte]; ring
      · simp [hz]
    rw [hsum, sum_mul]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← blockMass_def]
    have hbr : blockMass π b r ≠ 0 := (blockMass_pos hπ hb r).ne'
    field_simp [hbr]

/-- Block flow cancellation: $P$ and $G P G$ have identical total $\pi$-weighted transition flow
between every pair of blocks $(i, j)$. -/
theorem sum_block_sub_gibbsAvg_eq_zero {π : S → ℝ} (hπ : ∀ x, 0 < π x) {b : S → I}
    (hb : Function.Surjective b) (P : Matrix S S ℝ) (i j : I) :
    ∑ x : S, ∑ y : S,
      (if b x = i ∧ b y = j then π x * (P x y - (gibbsKernel π b * P * gibbsKernel π b) x y)
        else 0) = 0 := by
  have hsplit : ∑ x : S, ∑ y : S,
        (if b x = i ∧ b y = j then π x * (P x y - (gibbsKernel π b * P * gibbsKernel π b) x y)
          else 0) =
      (∑ x : S, ∑ y : S, if b x = i ∧ b y = j then π x * P x y else 0) -
        (∑ x : S, ∑ y : S,
          if b x = i ∧ b y = j then π x * (gibbsKernel π b * P * gibbsKernel π b) x y else 0) := by
    simp_rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  rw [hsplit]
  have hproj := congrFun (congrFun (projChain_gibbsAvg hπ hb P) i) j
  simp only [projChain_apply] at hproj
  have hbi : (blockMass π b i)⁻¹ ≠ 0 := inv_ne_zero (blockMass_pos hπ hb i).ne'
  rw [mul_left_cancel₀ hbi hproj, sub_self]

end GibbsInvariantAndProjChain

section CoarseningDefs

variable {S I J : Type*}

/-- Partition map $b' : S \to J$ is coarser than $b : S \to I$ if $b(x) = b(y)$ implies
$b'(x) = b'(y)$ for all $x, y \in S$. -/
def IsCoarserPartition (b : S → I) (b' : S → J) : Prop :=
  ∀ x y : S, b x = b y → b' x = b' y

/-- Definitional equality for `ProbabilityTheory.IsCoarserPartition`. -/
lemma isCoarserPartition_def (b : S → I) (b' : S → J) :
    IsCoarserPartition b b' = ∀ x y : S, b x = b y → b' x = b' y := rfl

@[simp, grind =]
lemma isCoarserPartition_iff (b : S → I) (b' : S → J) :
    IsCoarserPartition b b' ↔ ∀ x y : S, b x = b y → b' x = b' y := Iff.rfl

end CoarseningDefs

section Coarsening

variable {S I J : Type*} [Fintype S] [DecidableEq I] [DecidableEq J]

/-- Left nested Gibbs projection identity $G' G = G'$ for a coarser partition $b'$. -/
theorem gibbsKernel_coarser_mul {π : S → ℝ} (hπ : ∀ x, 0 < π x) {b : S → I} {b' : S → J}
    (hcoarse : IsCoarserPartition b b') :
    gibbsKernel π b' * gibbsKernel π b = gibbsKernel π b' := by
  have hG : gibbsKernel π b * gibbsKernel π b' = gibbsKernel π b' := by
    classical
    ext x y
    have hcol : (gibbsKernel π b * gibbsKernel π b') *ᵥ (fun z ↦ if z = y then 1 else 0) =
        gibbsKernel π b' *ᵥ (fun z ↦ if z = y then 1 else 0) := by
      rw [← Matrix.mulVec_mulVec]
      exact gibbsKernel_mulVec_of_block_const hπ b fun x₁ x₂ h ↦
        gibbsKernel_mulVec_eq_of_eq π b' _ (hcoarse x₁ x₂ h)
    simpa [Matrix.mulVec, dotProduct] using congrFun hcol x
  have hne : ∀ x, π x ≠ 0 := fun x ↦ (hπ x).ne'
  have hrev1 := (isReversibleMeasure_iff_weightedAdjoint_eq hπ _).mp
    (isReversibleMeasure_gibbsKernel π b)
  have hrev2 := (isReversibleMeasure_iff_weightedAdjoint_eq hπ _).mp
    (isReversibleMeasure_gibbsKernel π b')
  have hadj := congrArg (weightedAdjoint π) hG
  rw [weightedAdjoint_mul hne, hrev1, hrev2] at hadj
  exact hadj

/-- Right nested Gibbs projection identity $G G' = G'$ for a coarser partition $b'$. -/
theorem mul_gibbsKernel_coarser {π : S → ℝ} (hπ : ∀ x, 0 < π x) {b : S → I} {b' : S → J}
    (hcoarse : IsCoarserPartition b b') :
    gibbsKernel π b * gibbsKernel π b' = gibbsKernel π b' := by
  have hne : ∀ x, π x ≠ 0 := fun x ↦ (hπ x).ne'
  have hrev1 := (isReversibleMeasure_iff_weightedAdjoint_eq hπ _).mp
    (isReversibleMeasure_gibbsKernel π b)
  have hrev2 := (isReversibleMeasure_iff_weightedAdjoint_eq hπ _).mp
    (isReversibleMeasure_gibbsKernel π b')
  have hadj := congrArg (weightedAdjoint π) (gibbsKernel_coarser_mul hπ hcoarse)
  rw [weightedAdjoint_mul hne, hrev1, hrev2] at hadj
  exact hadj

/-- Iterated coarsening identity $G' (G P G) G' = G' P G'$. -/
theorem gibbsKernel_coarser_gibbsAvg {π : S → ℝ} (hπ : ∀ x, 0 < π x) {b : S → I} {b' : S → J}
    (hcoarse : IsCoarserPartition b b') (P : Matrix S S ℝ) :
    gibbsKernel π b' * (gibbsKernel π b * P * gibbsKernel π b) * gibbsKernel π b' =
      gibbsKernel π b' * P * gibbsKernel π b' := by
  calc gibbsKernel π b' * (gibbsKernel π b * P * gibbsKernel π b) * gibbsKernel π b'
      = (gibbsKernel π b' * gibbsKernel π b) * P * (gibbsKernel π b * gibbsKernel π b') := by
        simp only [Matrix.mul_assoc]
    _ = gibbsKernel π b' * P * gibbsKernel π b' := by
        rw [gibbsKernel_coarser_mul hπ hcoarse, mul_gibbsKernel_coarser hπ hcoarse]

/-- Nesting of Gibbs-invariant families: if $b'$ is coarser than $b$, then
$\mathcal{G}' \subseteq \mathcal{G}$. -/
theorem IsGibbsInvariant.of_isCoarserPartition {π : S → ℝ} (hπ : ∀ x, 0 < π x) {b : S → I}
    {b' : S → J} (hcoarse : IsCoarserPartition b b') {Q : Matrix S S ℝ}
    (hQ : IsGibbsInvariant π b' Q) : IsGibbsInvariant π b Q := by
  refine ⟨hQ.1, hQ.2.1, ?_⟩
  calc gibbsKernel π b * Q * gibbsKernel π b
      = gibbsKernel π b * (gibbsKernel π b' * Q * gibbsKernel π b') * gibbsKernel π b := by
        rw [hQ.2.2]
    _ = (gibbsKernel π b * gibbsKernel π b') * Q * (gibbsKernel π b' * gibbsKernel π b) := by
        simp only [Matrix.mul_assoc]
    _ = gibbsKernel π b' * Q * gibbsKernel π b' := by
        rw [mul_gibbsKernel_coarser hπ hcoarse, gibbsKernel_coarser_mul hπ hcoarse]
    _ = Q := hQ.2.2

end Coarsening

/-! ### 4. Group-action averaging and orbit realization of finite partitions -/

section GroupAveraging

variable {Γ S : Type*}

/-- Action permutation matrix $U_g$ for a group element $g \in \Gamma$ acting on $S$:
$(U_g)_{x, y} = 1$ if $y = g \cdot x$ and $0$ otherwise, so $(U_g f)(x) = f(g \cdot x)$. -/
def actionMatrix [Group Γ] [MulAction Γ S] [DecidableEq S] (g : Γ) : Matrix S S ℝ :=
  (MulAction.toPerm g).permMatrix ℝ

/-- Definitional equality for `ProbabilityTheory.actionMatrix`. -/
lemma actionMatrix_def [Group Γ] [MulAction Γ S] [DecidableEq S] (g : Γ) :
    actionMatrix (Γ := Γ) (S := S) g = (MulAction.toPerm g).permMatrix ℝ := rfl

@[simp, grind =]
lemma actionMatrix_apply [Group Γ] [MulAction Γ S] [DecidableEq S] (g : Γ) (x y : S) :
    actionMatrix g x y = if g • x = y then 1 else 0 := by
  simp only [actionMatrix_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    MulAction.toPerm_apply, Option.mem_def, Option.some.injEq]

lemma actionMatrix_mulVec [Group Γ] [Fintype S] [MulAction Γ S] [DecidableEq S]
    (g : Γ) (f : S → ℝ) (x : S) : (actionMatrix g *ᵥ f) x = f (g • x) := by
  rw [actionMatrix_def, Matrix.permMatrix_mulVec]
  rfl

private lemma sum_mulAction_eq_card_stabilizer_mul_orbit [Group Γ] [Fintype Γ] [Fintype S]
    [DecidableEq S] [MulAction Γ S] [DecidableEq (MulAction.orbitRel.Quotient Γ S)] (x : S)
    (h : S → ℝ) :
    ∑ g : Γ, h (g • x) =
      ((univ.filter (fun g : Γ ↦ g • x = x)).card : ℝ) *
        ∑ y : S, if Quotient.mk (MulAction.orbitRel Γ S) y =
            Quotient.mk (MulAction.orbitRel Γ S) x then h y else 0 := by
  have hfib := sum_fiberwise_of_maps_to (s := (univ : Finset Γ))
    (t := (univ : Finset S)) (g := fun g : Γ ↦ g • x) (f := fun g : Γ ↦ h (g • x))
    (fun _ _ ↦ mem_univ _)
  rw [← hfib, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  have hmem : Quotient.mk (MulAction.orbitRel Γ S) y = Quotient.mk (MulAction.orbitRel Γ S) x ↔
      ∃ g : Γ, g • x = y := by
    rw [Quotient.eq]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg⟩⟩
  by_cases hy : Quotient.mk (MulAction.orbitRel Γ S) y = Quotient.mk (MulAction.orbitRel Γ S) x
  · simp only [hy, ↓reduceIte]
    obtain ⟨g₀, hg₀⟩ := hmem.mp hy
    have hconst : ∑ g ∈ univ.filter (fun g : Γ ↦ g • x = y), h (g • x) =
        ((univ.filter (fun g : Γ ↦ g • x = y)).card : ℝ) * h y := by
      rw [sum_congr rfl (fun g hg ↦ by rw [(mem_filter.mp hg).2]), sum_const, nsmul_eq_mul]
    rw [hconst]
    congr 1
    exact_mod_cast (Finset.card_bij (s := univ.filter (fun g : Γ ↦ g • x = y))
      (t := univ.filter (fun g : Γ ↦ g • x = x)) (fun g _ ↦ g₀⁻¹ * g)
      (fun g hg ↦ mem_filter.mpr ⟨mem_univ _, by
        rw [mul_smul, (mem_filter.mp hg).2, ← hg₀, inv_smul_smul]⟩)
      (fun g₁ _ g₂ _ h12 ↦ mul_left_cancel h12)
      (fun s hs ↦ ⟨g₀ * s, mem_filter.mpr ⟨mem_univ _, by
        rw [mul_smul, (mem_filter.mp hs).2, hg₀]⟩, by simp⟩))
  · simp only [hy, ↓reduceIte, mul_zero]
    have hemp : univ.filter (fun g : Γ ↦ g • x = y) = ∅ := by
      rw [filter_eq_empty_iff]
      intro g _ hgx
      exact hy (hmem.mpr ⟨g, hgx⟩)
    rw [hemp, sum_empty]

/-- Weighted group-average formula for the Gibbs kernel of a finite group orbit partition:
$(G f)(x) = \left(\sum_{g \in \Gamma} \pi(g \cdot x) f(g \cdot x)\right) /
\left(\sum_{g \in \Gamma} \pi(g \cdot x)\right)$. -/
theorem gibbsKernel_orbitRel_mulVec [Group Γ] [Fintype Γ] [Fintype S] [MulAction Γ S]
    [DecidableEq (MulAction.orbitRel.Quotient Γ S)] (π : S → ℝ) (f : S → ℝ) (x : S) :
    (gibbsKernel π (Quotient.mk (MulAction.orbitRel Γ S)) *ᵥ f) x =
      (∑ g : Γ, π (g • x) * f (g • x)) / (∑ g : Γ, π (g • x)) := by
  classical
  have hnum := sum_mulAction_eq_card_stabilizer_mul_orbit (Γ := Γ) x (fun y ↦ π y * f y)
  have hden := sum_mulAction_eq_card_stabilizer_mul_orbit (Γ := Γ) x π
  have hstab_pos : (0 : ℝ) < (univ.filter (fun g : Γ ↦ g • x = x)).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, one_smul Γ x⟩⟩
  rw [hnum, hden, mul_div_mul_left _ _ hstab_pos.ne', gibbsKernel_mulVec, blockMass_def,
    div_eq_inv_mul]

/-- When $\pi$ is $\Gamma$-invariant, the orbit-partition Gibbs kernel is the uniform average of
the action permutation matrices: $G = |\Gamma|^{-1} \sum_{g \in \Gamma} U_g$. -/
theorem gibbsKernel_orbitRel_eq_avg_actionMatrix [Group Γ] [Fintype Γ] [Fintype S] [MulAction Γ S]
    [DecidableEq S] [DecidableEq (MulAction.orbitRel.Quotient Γ S)] {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hinv : ∀ (g : Γ) (x : S), π (g • x) = π x) :
    gibbsKernel π (Quotient.mk (MulAction.orbitRel Γ S)) =
      (Fintype.card Γ : ℝ)⁻¹ • ∑ g : Γ, actionMatrix g := by
  have hG : ∀ f : S → ℝ, gibbsKernel π (Quotient.mk (MulAction.orbitRel Γ S)) *ᵥ f =
      ((Fintype.card Γ : ℝ)⁻¹ • ∑ g : Γ, actionMatrix g) *ᵥ f := fun f ↦ by
    ext x
    rw [gibbsKernel_orbitRel_mulVec π f x]
    have hnum : ∑ g : Γ, π (g • x) * f (g • x) = π x * ∑ g : Γ, f (g • x) := by
      rw [mul_sum]
      exact sum_congr rfl fun g _ ↦ by rw [hinv g x]
    have hden : ∑ g : Γ, π (g • x) = (Fintype.card Γ : ℝ) * π x := by
      simp_rw [hinv _ x, sum_const, card_univ, nsmul_eq_mul]
    rw [hnum, hden, mul_comm (Fintype.card Γ : ℝ) (π x),
      mul_div_mul_left _ _ (hπ x).ne', div_eq_inv_mul]
    simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, actionMatrix_mulVec]
  ext x y
  have h := congrFun (hG (fun z ↦ if z = y then 1 else 0)) x
  simpa [Matrix.mulVec, dotProduct] using h

/-- Under $\Gamma$-invariant $\pi$, the Gibbs average $G P G$ equals the double uniform group
average $|\Gamma|^{-2} \sum_{g, h \in \Gamma} U_g P U_h$. -/
theorem gibbsAvg_orbitRel_eq_avg_actionMatrix [Group Γ] [Fintype Γ] [Fintype S] [MulAction Γ S]
    [DecidableEq S] [DecidableEq (MulAction.orbitRel.Quotient Γ S)] {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hinv : ∀ (g : Γ) (x : S), π (g • x) = π x) (P : Matrix S S ℝ) :
    gibbsKernel π (Quotient.mk (MulAction.orbitRel Γ S)) * P *
        gibbsKernel π (Quotient.mk (MulAction.orbitRel Γ S)) =
      ((Fintype.card Γ : ℝ) ^ 2)⁻¹ •
        ∑ g : Γ, ∑ h : Γ, actionMatrix g * P * actionMatrix h := by
  rw [gibbsKernel_orbitRel_eq_avg_actionMatrix hπ hinv, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← mul_inv, ← sq, Matrix.sum_mul, Matrix.sum_mul]
  congr 1
  refine sum_congr rfl fun g _ ↦ ?_
  rw [Matrix.mul_sum]

/-- The subgroup of permutations of $S$ preserving every fiber of $b : S \to I$. -/
def partitionPermSubgroup {I : Type*} (b : S → I) : Subgroup (Equiv.Perm S) where
  carrier := {σ : Equiv.Perm S | ∀ x : S, b (σ x) = b x}
  mul_mem' {σ τ} hσ hτ x := by
    change b (σ (τ x)) = b x
    exact (hσ (τ x)).trans (hτ x)
  one_mem' _ := rfl
  inv_mem' {σ} hσ x := by
    have h := hσ (σ⁻¹ x)
    change b (σ (σ⁻¹ x)) = b (σ⁻¹ x) at h
    simpa using h.symm

/-- Definitional characterization of membership in `ProbabilityTheory.partitionPermSubgroup`. -/
@[simp, grind =]
lemma mem_partitionPermSubgroup_iff {I : Type*} (b : S → I) (σ : Equiv.Perm S) :
    σ ∈ partitionPermSubgroup b ↔ ∀ x : S, b (σ x) = b x := Iff.rfl

/-- Every partition $b : S \to I$ is realized as the orbit partition of `partitionPermSubgroup b`
acting on $S$: two elements lie in the same orbit if and only if they have the same $b$-image. -/
theorem orbitRel_partitionPermSubgroup_iff {I : Type*} (b : S → I) (x y : S) :
    (MulAction.orbitRel (partitionPermSubgroup b) S).r x y ↔ b x = b y := by
  classical
  constructor
  · rintro ⟨⟨σ, hσ⟩, hxy⟩
    have h := hσ y
    change b (σ y) = b y at h
    rw [← h, ← hxy]
    rfl
  · intro hxy
    refine ⟨⟨Equiv.swap x y, fun z ↦ ?_⟩, ?_⟩
    · by_cases hzx : z = x
      · subst hzx; simp [hxy]
      · by_cases hzy : z = y
        · subst hzy; simp [hxy]
        · simp [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    · change Equiv.swap x y y = x
      exact Equiv.swap_apply_right x y

end GroupAveraging

/-! ### 5. Concrete nontrivial witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

private lemma isProbDist_unifFinTwo : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩

private lemma isProbDist_unifFinThree : IsProbDist (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩

/-- Positive witness on `Fin 2`: the uniform stationary projection is Gibbs-invariant for the
discrete partition `id : Fin 2 → Fin 2` and for the trivial partition `fun _ ↦ (0 : Fin 1)`. -/
lemma isGibbsInvariant_stationaryProj_finTwo :
    IsGibbsInvariant (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (0 : Fin 1))
      (stationaryProj (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) :=
  isGibbsInvariant_stationaryProj isProbDist_unifFinTwo (fun _ ↦ by norm_num) _

/-- Positive witness on `Fin 3`: collapsing `{0, 1}` into one block and `{2}` into another yields
a rank-2 Gibbs kernel and a nontrivial Gibbs-invariant averaged chain. -/
lemma exists_gibbsKernel_rank_two_finThree :
    ∃ (b : Fin 3 → Fin 2) (π : Fin 3 → ℝ), Function.Surjective b ∧ IsProbDist π ∧
      (∀ x, 0 < π x) ∧ (gibbsKernel π b).rank = 2 ∧
      (gibbsKernel π b - stationaryProj π).rank = 1 := by
  let b : Fin 3 → Fin 2 := fun x ↦ if x = 2 then 1 else 0
  have hb : Function.Surjective b := fun i ↦ by
    fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  refine ⟨b, fun _ ↦ 1 / 3, hb, isProbDist_unifFinThree, fun _ ↦ by norm_num, ?_, ?_⟩
  · simpa using rank_gibbsKernel (π := fun _ : Fin 3 ↦ (1 / 3 : ℝ)) (fun _ ↦ by norm_num) hb
  · simpa using rank_gibbsKernel_sub_stationaryProj isProbDist_unifFinThree (fun _ ↦ by norm_num) hb

/-- Negative witness on `Fin 2`: `swapMatrixFinTwo` is not Gibbs-invariant for the coarse
one-block partition `fun _ ↦ (0 : Fin 1)` under uniform $\pi$. -/
lemma not_isGibbsInvariant_swapMatrixFinTwo_coarse :
    ¬ IsGibbsInvariant (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (0 : Fin 1))
      swapMatrixFinTwo := by
  intro h
  have h00 := congrFun (congrFun h.2.2 0) 0
  rw [gibbsAvg_apply, projChain_apply] at h00
  have hbm : blockMass (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ : Fin 2 ↦ (0 : Fin 1)) 0 = 1 := by
    rw [blockMass_def]; norm_num [Fin.sum_univ_two]
  simp only [hbm, swapMatrixFinTwo_apply, Fin.sum_univ_two] at h00
  norm_num at h00

/-- Positive and negative witness for `IsCoarserPartition` on `Fin 3`: collapsing `{0, 1}` is
strictly coarser than `id : Fin 3 → Fin 3`, while `id` is not coarser than the collapsed map. -/
lemma exists_coarser_and_not_coarser_finThree :
    ∃ (b : Fin 3 → Fin 3) (b' : Fin 3 → Fin 2),
      IsCoarserPartition b b' ∧ ¬ IsCoarserPartition b' b := by
  refine ⟨id, fun x ↦ if x = 2 then 1 else 0, fun x y h ↦ by rw [id_eq, id_eq] at h; rw [h],
    fun h ↦ ?_⟩
  have h01 := h 0 1 (by decide)
  exact absurd h01 (by decide)

/-- Non-vacuity witness for `weightedFrobeniusNormSq`: on `Fin 2` with uniform $\pi$,
$\|I - \Pi\|_{F,\pi}^2 = 1$ and `swapMatrixFinTwo` attains the upper bound $N - 1 = 1$. -/
lemma weightedFrobeniusNormSq_swapMatrixFinTwo_sub_stationaryProj :
    weightedFrobeniusNormSq (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (swapMatrixFinTwo - stationaryProj (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) = 1 := by
  rw [weightedFrobeniusNormSq_eq_sum]
  norm_num [Fin.sum_univ_two, swapMatrixFinTwo_apply, stationaryProj_apply]

end Witnesses

end ProbabilityTheory
