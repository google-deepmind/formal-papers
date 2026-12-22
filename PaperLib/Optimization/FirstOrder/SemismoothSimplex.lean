module

public import PaperLib.Optimization.BoxProjection.Basic
public import PaperLib.Optimization.FirstOrder.SemismoothProjection

/-!
# Simplex and $\ell_1$-Ball Projections, Han–Sun Generalized Jacobians, and Strong Semismoothness

Euclidean metric projections onto the standard probability simplex `stdSimplex` and the
$\ell_1$-ball `l1Ball L` in `EuclideanSpace ℝ d`, their finite closed-convex piecewise-affine
decompositions, the Han–Sun generalized Jacobians (`hsJacobianSimplex`, `hsJacobianL1Ball`), the
explicit active-set formula `simplexActiveMatrix x = diagCLM r - (1 / nnz r) • rankOneCLM r r`,
symmetry and PSD bounds (`0 ≤ ⟪M v, v⟫ ≤ ‖v‖ ^ 2`), and strong semismoothness with respect to both
the Han–Sun and Clarke generalized Jacobians.

## Main declarations

- Standard simplex: `Optimization.stdSimplex`, `Optimization.projSimplex`,
  `Optimization.exists_projSimplex_eq_max`, `Optimization.eq_projSimplex_of_eq_max`,
  `Optimization.lipschitzWith_one_projSimplex`.
- Simplex generalized Jacobian: `Optimization.simplexIndicator`,
  `Optimization.simplexPieceJacobian`, `Optimization.simplexPiece`,
  `Optimization.hsJacobianSimplex`, `Optimization.simplexActiveSupport`,
  `Optimization.simplexActiveMatrix`, `Optimization.simplexActiveMatrix_eq_diag_sub_rankOne`,
  `Optimization.simplexActiveMatrix_mem_hsJacobianSimplex`,
  `Optimization.hsJacobianSimplex_symm_psd`, `Optimization.isStronglySemismoothWrtAt_projSimplex`,
  `Optimization.isStronglySemismoothWrtAt_clarkeJacobian_projSimplex`.
- $\ell_1$-ball projection & generalized Jacobian: `Optimization.l1Ball`,
  `Optimization.projL1Ball`, `Optimization.eq_projL1Ball_iff`,
  `Optimization.lipschitzWith_one_projL1Ball`, `Optimization.hsJacobianL1Ball`,
  `Optimization.hsJacobianL1Ball_of_lt`, `Optimization.hsJacobianL1Ball_of_gt`,
  `Optimization.projL1BallActiveMatrix`,
  `Optimization.projL1BallActiveMatrix_mem_hsJacobianL1Ball`,
  `Optimization.hsJacobianL1Ball_symm_psd`, `Optimization.isStronglySemismoothWrtAt_projL1Ball`,
  `Optimization.isStronglySemismoothWrtAt_clarkeJacobian_projL1Ball`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise RealInnerProductSpace

namespace Optimization

section SimplexProjection

/-- Standard probability simplex `{x : EuclideanSpace ℝ d | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}`. -/
def stdSimplex (d : Type*) [Fintype d] : Set (EuclideanSpace ℝ d) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

variable {d : Type*} [Fintype d]

theorem stdSimplex_def :
    stdSimplex d = {x : EuclideanSpace ℝ d | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := rfl

@[simp, grind =]
theorem mem_stdSimplex_iff {x : EuclideanSpace ℝ d} :
    x ∈ stdSimplex d ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := Iff.rfl

/-- Identification of `stdSimplex d` with `BoxProjection.boxSimplexSet 0 1 1`. -/
theorem stdSimplex_eq_boxSimplexSet :
    stdSimplex d = BoxProjection.boxSimplexSet (fun _ : d ↦ (0 : ℝ)) (fun _ ↦ 1) 1 := by
  ext x
  simp only [mem_stdSimplex_iff, BoxProjection.mem_boxSimplexSet_iff,
    BoxProjection.isBoxSimplexFeasible_iff]
  refine ⟨fun ⟨hnn, hsum⟩ ↦ ⟨fun i ↦ ⟨hnn i, ?_⟩, hsum⟩, fun ⟨hb, hsum⟩ ↦ ⟨fun i ↦ (hb i).1, hsum⟩⟩
  calc x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
    _ = 1 := hsum

theorem stdSimplex_nonempty [Nonempty d] : (stdSimplex d).Nonempty := by
  rw [stdSimplex_eq_boxSimplexSet, BoxProjection.boxSimplexSet_nonempty_iff]
  refine ⟨fun _ ↦ zero_le_one, by simp, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast Fintype.card_pos (α := d)

theorem convex_stdSimplex : Convex ℝ (stdSimplex d) := by
  rw [stdSimplex_eq_boxSimplexSet]
  exact BoxProjection.convex_boxSimplexSet _ _ _

theorem isClosed_stdSimplex : IsClosed (stdSimplex d) := by
  rw [stdSimplex_eq_boxSimplexSet]
  exact BoxProjection.isClosed_boxSimplexSet _ _ _

theorem isCompact_stdSimplex : IsCompact (stdSimplex d) := by
  rw [stdSimplex_eq_boxSimplexSet]
  exact BoxProjection.isCompact_boxSimplexSet _ _ _

theorem isComplete_stdSimplex : IsComplete (stdSimplex d) :=
  isCompact_stdSimplex.isComplete

/-- Euclidean metric projection onto `stdSimplex d`, realized via `BoxProjection.boxSimplexProj`. -/
noncomputable def projSimplex (x : EuclideanSpace ℝ d) : EuclideanSpace ℝ d :=
  BoxProjection.boxSimplexProj (fun _ : d ↦ (0 : ℝ)) (fun _ ↦ 1) 1 x

theorem projSimplex_def (x : EuclideanSpace ℝ d) :
    projSimplex x = BoxProjection.boxSimplexProj (fun _ : d ↦ (0 : ℝ)) (fun _ ↦ 1) 1 x := rfl

theorem projSimplex_mem [Nonempty d] (x : EuclideanSpace ℝ d) : projSimplex x ∈ stdSimplex d := by
  rw [stdSimplex_eq_boxSimplexSet]
  exact BoxProjection.boxSimplexProj_mem
    (stdSimplex_eq_boxSimplexSet (d := d) ▸ stdSimplex_nonempty) x

theorem projSimplex_nonneg [Nonempty d] (x : EuclideanSpace ℝ d) (i : d) :
    0 ≤ projSimplex x i := (projSimplex_mem x).1 i

theorem sum_projSimplex [Nonempty d] (x : EuclideanSpace ℝ d) : ∑ i, projSimplex x i = 1 :=
  (projSimplex_mem x).2

/-- Variational inequality characterizing `projSimplex x`. -/
theorem inner_sub_projSimplex_nonpos [Nonempty d] (x : EuclideanSpace ℝ d)
    {y : EuclideanSpace ℝ d} (hy : y ∈ stdSimplex d) :
    ⟪x - projSimplex x, y - projSimplex x⟫ ≤ 0 := by
  have hne : (BoxProjection.boxSimplexSet (fun _ : d ↦ (0 : ℝ)) (fun _ ↦ 1) 1).Nonempty :=
    stdSimplex_eq_boxSimplexSet (d := d) ▸ stdSimplex_nonempty
  have hvi := BoxProjection.isVariationalInequalitySol_boxSimplexProj hne x
  have hle := hvi.2 y (stdSimplex_eq_boxSimplexSet (d := d) ▸ hy)
  change 0 ≤ ⟪projSimplex x - x, y - projSimplex x⟫ at hle
  rwa [show projSimplex x - x = -(x - projSimplex x) by abel, inner_neg_left, neg_nonneg] at hle

/-- Uniqueness characterization of `projSimplex x` via membership and the variational inequality. -/
theorem eq_projSimplex_iff [Nonempty d] {x p : EuclideanSpace ℝ d} :
    p = projSimplex x ↔ p ∈ stdSimplex d ∧ ∀ y ∈ stdSimplex d, ⟪x - p, y - p⟫ ≤ 0 := by
  constructor
  · rintro rfl; exact ⟨projSimplex_mem x, fun _ hy ↦ inner_sub_projSimplex_nonpos x hy⟩
  · rintro ⟨hp, hvi⟩
    have h1 := hvi (projSimplex x) (projSimplex_mem x)
    have h2 := inner_sub_projSimplex_nonpos x hp
    have hsq : ‖p - projSimplex x‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hsum : ⟪x - p, projSimplex x - p⟫ + ⟪x - projSimplex x, p - projSimplex x⟫ =
          ⟪p - projSimplex x, p - projSimplex x⟫ := by
        rw [show projSimplex x - p = -(p - projSimplex x) by abel, inner_neg_right, add_comm,
          ← sub_eq_add_neg, ← inner_sub_left]
        have hdiff : (x - projSimplex x) - (x - p) = p - projSimplex x := by abel
        rw [hdiff]
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
      (by nlinarith [norm_nonneg (p - projSimplex x)]) (norm_nonneg _)))

@[simp] theorem projSimplex_eq_self {x : EuclideanSpace ℝ d} (hx : x ∈ stdSimplex d) :
    projSimplex x = x :=
  BoxProjection.boxSimplexProj_eq_self (stdSimplex_eq_boxSimplexSet (d := d) ▸ hx)

@[simp] theorem projSimplex_idem [Nonempty d] (x : EuclideanSpace ℝ d) :
    projSimplex (projSimplex x) = projSimplex x :=
  projSimplex_eq_self (projSimplex_mem x)

theorem lipschitzWith_one_projSimplex [Nonempty d] :
    LipschitzWith 1 (projSimplex (d := d)) :=
  BoxProjection.lipschitzWith_one_boxSimplexProj
    (stdSimplex_eq_boxSimplexSet (d := d) ▸ stdSimplex_nonempty)

theorem continuous_projSimplex [Nonempty d] : Continuous (projSimplex (d := d)) :=
  lipschitzWith_one_projSimplex.continuous

/-- Water-filling KKT representation of `projSimplex x`: there exists `lam : ℝ` such that
`projSimplex x i = max 0 (x i - lam)` for every `i`. -/
theorem exists_projSimplex_eq_max [Nonempty d] (x : EuclideanSpace ℝ d) :
    ∃ lam : ℝ, (∀ i, projSimplex x i = max 0 (x i - lam)) ∧ ∑ i, projSimplex x i = 1 := by
  classical
  let lam₀ : ℝ := BoxProjection.waterFillDualRoot (fun _ : d ↦ (0 : ℝ)) (fun _ ↦ 1) x 1
  have hp (i : d) : projSimplex x i = max 0 (min 1 (x i - lam₀)) := rfl
  by_cases hall : ∀ i, x i - lam₀ ≤ 1
  · exact ⟨lam₀, fun i ↦ by rw [hp i, min_eq_right (hall i)], sum_projSimplex x⟩
  · push Not at hall
    obtain ⟨i₁, hi₁⟩ := hall
    have hpi₁ : projSimplex x i₁ = 1 := by
      rw [hp i₁, min_eq_left hi₁.le, max_eq_right zero_le_one]
    have hzero : ∀ j, j ≠ i₁ → projSimplex x j = 0 := by
      intro j hj
      have hle : projSimplex x j + projSimplex x i₁ ≤ ∑ k, projSimplex x k := by
        have hsub : ({j, i₁} : Finset d) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ projSimplex_nonneg x k
        simpa [Finset.sum_pair hj] using hsum_le
      linarith [projSimplex_nonneg x j, sum_projSimplex x]
    refine ⟨x i₁ - 1, fun i ↦ ?_, sum_projSimplex x⟩
    by_cases hi : i = i₁
    · subst hi; simp [hpi₁]
    · have hxj : x i - lam₀ ≤ 0 := by
        have h0 := hzero i hi; rw [hp i] at h0
        have hmin0 : min 1 (x i - lam₀) ≤ 0 := by
          linarith [le_max_right (0 : ℝ) (min 1 (x i - lam₀))]
        rcases le_total 1 (x i - lam₀) with h1 | h1
        · rw [min_eq_left h1] at hmin0; linarith
        · rwa [min_eq_right h1] at hmin0
      rw [hzero i hi, max_eq_left (by linarith)]

/-- Any vector of the form `y i = max 0 (x i - lam)` with `∑ i, y i = 1` equals `projSimplex x`. -/
theorem eq_projSimplex_of_eq_max [Nonempty d] {x y : EuclideanSpace ℝ d} {lam : ℝ}
    (hy : ∀ i, y i = max 0 (x i - lam)) (hsum : ∑ i, y i = 1) : y = projSimplex x := by
  refine eq_projSimplex_iff.2 ⟨⟨fun i ↦ by rw [hy i]; exact le_max_left _ _, hsum⟩, fun z hz ↦ ?_⟩
  have hlam : ∑ i, lam * (z i - y i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hz.2, hsum, sub_self, mul_zero]
  have hinner : ⟪x - y, z - y⟫ = ∑ i, (x i - lam - y i) * (z i - y i) := by
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    calc ∑ i, (z i - y i) * (x i - y i)
        = ∑ i, (x i - lam - y i) * (z i - y i) + ∑ i, lam * (z i - y i) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, (x i - lam - y i) * (z i - y i) := by rw [hlam, add_zero]
  rw [hinner]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [hy i]
  rcases le_total (x i - lam) 0 with hle | hge
  · rw [max_eq_left hle, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hle (hz.1 i)
  · rw [max_eq_right hge, sub_self, zero_mul]

end SimplexProjection

section SimplexJacobian

variable {d : Type*}

/-- Indicator vector `r_S ∈ EuclideanSpace ℝ d` with `(r_S)_i = 1` if `i ∈ S` and `0` otherwise. -/
noncomputable def simplexIndicator (S : Finset d) : EuclideanSpace ℝ d :=
  WithLp.toLp 2 fun i ↦ by classical exact if i ∈ S then (1 : ℝ) else 0

theorem simplexIndicator_def (S : Finset d) :
    simplexIndicator S = WithLp.toLp 2 fun i ↦ by classical exact if i ∈ S then (1 : ℝ) else 0 :=
  rfl

@[simp, grind =]
theorem simplexIndicator_apply (S : Finset d) (i : d) :
    simplexIndicator S i = by classical exact if i ∈ S then (1 : ℝ) else 0 := rfl

/-- Exact active-set Jacobian matrix `Diag(r) - (1 / nnz(r)) • r rᵀ` for a support `S`. -/
noncomputable def simplexPieceJacobian [Fintype d] (S : Finset d) :
    EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
  diagCLM (fun i ↦ simplexIndicator S i) -
    (1 / (S.card : ℝ)) • rankOneCLM (simplexIndicator S) (simplexIndicator S)

theorem simplexPieceJacobian_def [Fintype d] (S : Finset d) :
    simplexPieceJacobian S = diagCLM (fun i ↦ simplexIndicator S i) -
      (1 / (S.card : ℝ)) • rankOneCLM (simplexIndicator S) (simplexIndicator S) := rfl

@[simp, grind =]
theorem simplexPieceJacobian_apply [Fintype d] (S : Finset d) (v : EuclideanSpace ℝ d) (i : d) :
    simplexPieceJacobian S v i = by
      classical exact if i ∈ S then v i - (∑ k ∈ S, v k) / (S.card : ℝ) else 0 := by
  classical
  have hinner : ⟪simplexIndicator S, v⟫ = ∑ k ∈ S, v k := by
    simp only [PiLp.inner_apply, simplexIndicator_apply, RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk ↦ by simp [hk])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  simp only [simplexPieceJacobian, sub_apply, smul_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diagCLM_apply, rankOneCLM_apply, hinner,
    simplexIndicator_apply]
  split_ifs <;> ring

/-- Symmetry, positive semidefiniteness, and `≤ I` bound for `simplexPieceJacobian S`. -/
theorem simplexPieceJacobian_symm_psd [Fintype d] (S : Finset d) (v w : EuclideanSpace ℝ d) :
    ⟪simplexPieceJacobian S v, w⟫ = ⟪v, simplexPieceJacobian S w⟫ ∧
      0 ≤ ⟪simplexPieceJacobian S v, v⟫ ∧ ⟪simplexPieceJacobian S v, v⟫ ≤ ‖v‖ ^ 2 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · simp only [simplexPieceJacobian, sub_apply, smul_apply,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      diagCLM_symm, rankOneCLM_symm]
  · have hquad : ⟪simplexPieceJacobian S v, v⟫ =
        (∑ i ∈ S, v i ^ 2) - (∑ i ∈ S, v i) ^ 2 / (S.card : ℝ) := by
      have hinner : ⟪simplexIndicator S, v⟫ = ∑ k ∈ S, v k := by
        simp only [PiLp.inner_apply, simplexIndicator_apply, RCLike.inner_apply, conj_trivial]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk ↦ by simp [hk])]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      have hdiag : ⟪diagCLM (fun i ↦ simplexIndicator S i) v, v⟫ = ∑ i ∈ S, v i ^ 2 := by
        simp only [PiLp.inner_apply, diagCLM_apply, simplexIndicator_apply, RCLike.inner_apply,
          conj_trivial]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk ↦ by simp [hk])]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk, sq]
      simp only [simplexPieceJacobian, sub_apply, smul_apply, inner_sub_left,
        real_inner_smul_left, rankOneCLM_apply, hdiag, hinner]
      ring
    rw [hquad]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hcard : (0 : ℝ) < S.card := Nat.cast_pos.2 hne.card_pos
      let avg : ℝ := (∑ i ∈ S, v i) / (S.card : ℝ)
      have hnn : 0 ≤ ∑ i ∈ S, (v i - avg) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ i ∈ S, (v i - avg) ^ 2 =
          (∑ i ∈ S, v i ^ 2) - (∑ i ∈ S, v i) ^ 2 / (S.card : ℝ) := by
        have h1 : ∑ i ∈ S, (v i - avg) ^ 2 =
            (∑ i ∈ S, v i ^ 2) - 2 * avg * (∑ i ∈ S, v i) + (S.card : ℝ) * avg ^ 2 := by
          have hterm (i : d) : (v i - avg) ^ 2 = v i ^ 2 - 2 * avg * v i + avg ^ 2 := by ring
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum]
        rw [h1]; simp only [avg]; field_simp [hcard.ne']; ring
      linarith
  · simp only [simplexPieceJacobian, sub_apply, smul_apply,
      inner_sub_left, real_inner_smul_left]
    have hdiag := (diagCLM_inner_nonneg_le_sq (q := fun i ↦ simplexIndicator S i) (fun i ↦ by
      simp only [simplexIndicator_apply]; split_ifs <;> simp) v).2
    have hrk : 0 ≤ (1 / (S.card : ℝ)) *
        ⟪rankOneCLM (simplexIndicator S) (simplexIndicator S) v, v⟫ :=
      mul_nonneg (by positivity) (rankOneCLM_nonneg _ _)
    linarith

/-- Idempotency of the orthogonal projection `simplexPieceJacobian S`. -/
theorem simplexPieceJacobian_comp_self [Fintype d] (S : Finset d) :
    (simplexPieceJacobian S).comp (simplexPieceJacobian S) = simplexPieceJacobian S := by
  classical
  ext v i
  simp only [ContinuousLinearMap.comp_apply, simplexPieceJacobian_apply]
  split_ifs with hi
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · simp at hi
    · have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
      have hsum : ∑ k ∈ S, (v k - (∑ j ∈ S, v j) / (S.card : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard,
          sub_self]
      rw [hsum, zero_div, sub_zero]
  · rfl

/-- Closed convex polyhedral piece `P(S)` where `projSimplex` has active support `S`. -/
def simplexPiece (S : Finset d) : Set (EuclideanSpace ℝ d) :=
  {x | (∀ i ∈ S, (∑ k ∈ S, x k - 1) / (S.card : ℝ) ≤ x i) ∧
    (∀ j ∉ S, x j ≤ (∑ k ∈ S, x k - 1) / (S.card : ℝ))}

theorem simplexPiece_def (S : Finset d) :
    simplexPiece S = {x : EuclideanSpace ℝ d |
      (∀ i ∈ S, (∑ k ∈ S, x k - 1) / (S.card : ℝ) ≤ x i) ∧
      (∀ j ∉ S, x j ≤ (∑ k ∈ S, x k - 1) / (S.card : ℝ))} := rfl

@[simp, grind =]
theorem mem_simplexPiece_iff {S : Finset d} {x : EuclideanSpace ℝ d} :
    x ∈ simplexPiece S ↔ (∀ i ∈ S, (∑ k ∈ S, x k - 1) / (S.card : ℝ) ≤ x i) ∧
      (∀ j ∉ S, x j ≤ (∑ k ∈ S, x k - 1) / (S.card : ℝ)) := Iff.rfl

theorem isClosed_simplexPiece [Finite d] (S : Finset d) : IsClosed (simplexPiece S) := by
  have : Fintype d := Fintype.ofFinite d
  let lam (x : EuclideanSpace ℝ d) : ℝ := (∑ k ∈ S, x k - 1) / (S.card : ℝ)
  have hlam : Continuous lam :=
    ((continuous_finsetSum S fun k _ ↦ PiLp.continuous_apply 2 _ k).sub
      continuous_const).div_const _
  have heq : simplexPiece S =
      (⋂ i ∈ S, {x | lam x ≤ x i}) ∩ (⋂ j : d, ⋂ (_ : j ∉ S), {x | x j ≤ lam x}) := by
    ext x; simp [lam]
  rw [heq]
  exact (isClosed_biInter fun i _ ↦ isClosed_le hlam (PiLp.continuous_apply 2 _ i)).inter
    (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (PiLp.continuous_apply 2 _ j) hlam)

theorem convex_simplexPiece (S : Finset d) : Convex ℝ (simplexPiece S) := by
  intro x hx y hy a b ha hb hab
  have hlam : (∑ k ∈ S, (a • x + b • y) k - 1) / (S.card : ℝ) =
      a * ((∑ k ∈ S, x k - 1) / (S.card : ℝ)) + b * ((∑ k ∈ S, y k - 1) / (S.card : ℝ)) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    conv_lhs => rw [show (1 : ℝ) = a + b from hab.symm]
    ring
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hlam]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 i hi) ha)
      (mul_le_mul_of_nonneg_left (hy.1 i hi) hb)
  · rw [hlam]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 j hj) ha)
      (mul_le_mul_of_nonneg_left (hy.2 j hj) hb)

/-- Affine formula for `projSimplex` on `simplexPiece S` (`S.Nonempty`). -/
theorem projSimplex_eq_on_simplexPiece [Fintype d] [Nonempty d] {S : Finset d} (hS : S.Nonempty)
    {x : EuclideanSpace ℝ d} (hx : x ∈ simplexPiece S) :
    projSimplex x = simplexPieceJacobian S x +
      WithLp.toLp 2 (fun i ↦ by classical exact if i ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) := by
  classical
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS.card_pos.ne'
  let lam : ℝ := (∑ k ∈ S, x k - 1) / (S.card : ℝ)
  let y : EuclideanSpace ℝ d :=
    simplexPieceJacobian S x +
      WithLp.toLp 2 (fun i ↦ if i ∈ S then (1 : ℝ) / (S.card : ℝ) else 0)
  have hy_i (i : d) : y i = max 0 (x i - lam) := by
    simp only [y, PiLp.add_apply, simplexPieceJacobian_apply, lam]
    split_ifs with hi
    · have hge : 0 ≤ x i - (∑ k ∈ S, x k - 1) / (S.card : ℝ) := sub_nonneg.2 (hx.1 i hi)
      rw [max_eq_right hge]; ring
    · have hle : x i - (∑ k ∈ S, x k - 1) / (S.card : ℝ) ≤ 0 := sub_nonpos.2 (hx.2 i hi)
      rw [max_eq_left hle, add_zero]
  have hy_sum : ∑ i, y i = 1 := by
    have hcongr : ∑ i, y i = ∑ i ∈ S, (x i - lam) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [y, PiLp.add_apply, simplexPieceJacobian_apply, hi, ↓reduceIte, lam]; ring
      · intro i _ hi
        simp only [y, PiLp.add_apply, simplexPieceJacobian_apply, hi, ↓reduceIte, add_zero]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    simp only [lam, mul_div_cancel₀ _ hcard]; ring
  exact (eq_projSimplex_of_eq_max hy_i hy_sum).symm

/-- Active positive support `S_+(x) = {i | projSimplex x i ≠ 0}` of the simplex projection. -/
noncomputable def simplexActiveSupport [Fintype d] (x : EuclideanSpace ℝ d) : Finset d := by
  classical exact Finset.univ.filter fun i ↦ projSimplex x i ≠ 0

theorem simplexActiveSupport_nonempty [Fintype d] [Nonempty d] (x : EuclideanSpace ℝ d) :
    (simplexActiveSupport x).Nonempty := by
  classical
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∀ i, projSimplex x i = 0 := fun i ↦ by
    by_contra hne
    have hmem : i ∈ simplexActiveSupport x := by simp [simplexActiveSupport, hne]
    rw [h] at hmem; exact Finset.notMem_empty i hmem
  have hsum := sum_projSimplex x
  simp [h0] at hsum

theorem mem_simplexPiece_simplexActiveSupport [Fintype d] [Nonempty d] (x : EuclideanSpace ℝ d) :
    x ∈ simplexPiece (simplexActiveSupport x) := by
  classical
  obtain ⟨lam, hmax, hsum⟩ := exists_projSimplex_eq_max x
  set S := simplexActiveSupport x
  have hS_ne : S.Nonempty := simplexActiveSupport_nonempty x
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS_ne.card_pos.ne'
  have hpos (i : d) (hi : i ∈ S) : projSimplex x i = x i - lam ∧ lam < x i := by
    have hne : projSimplex x i ≠ 0 := (Finset.mem_filter.1 hi).2
    have hgt : 0 < projSimplex x i := lt_of_le_of_ne (projSimplex_nonneg x i) hne.symm
    rw [hmax i] at hgt ⊢
    have hxl : 0 < x i - lam := by
      rcases le_total (x i - lam) 0 with h | h
      · rw [max_eq_left h] at hgt; exact absurd hgt (lt_irrefl _)
      · rwa [max_eq_right h] at hgt
    exact ⟨max_eq_right hxl.le, by linarith⟩
  have hzero (j : d) (hj : j ∉ S) : x j ≤ lam := by
    have h0 : projSimplex x j = 0 := by
      by_contra hne; exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
    rw [hmax j] at h0
    linarith [le_max_right (0 : ℝ) (x j - lam)]
  have hlam : lam = (∑ k ∈ S, x k - 1) / (S.card : ℝ) := by
    have h1 : (1 : ℝ) = ∑ k ∈ S, (x k - lam) := by
      rw [← hsum, ← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun k hk ↦ (hpos k hk).1
      · intro k _ hk; by_contra hne; exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, hne⟩)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    exact (eq_div_iff hcard).2 (by linarith)
  exact ⟨fun i hi ↦ hlam ▸ (hpos i hi).2.le, fun j hj ↦ hlam ▸ hzero j hj⟩

theorem iUnion_simplexPiece_eq_univ [Finite d] [Nonempty d] :
    (⋃ S : {S : Finset d // S.Nonempty}, simplexPiece S.val) = Set.univ := by
  have : Fintype d := Fintype.ofFinite d
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨⟨simplexActiveSupport x, simplexActiveSupport_nonempty x⟩,
    mem_simplexPiece_simplexActiveSupport x⟩

/-- Han–Sun generalized Jacobian of `projSimplex` at `x`: the finite active-set family
`{simplexPieceJacobian S | S.Nonempty ∧ x ∈ simplexPiece S}`. -/
noncomputable def hsJacobianSimplex [Fintype d] (x : EuclideanSpace ℝ d) :
    Set (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d) :=
  {T | ∃ S : Finset d, S.Nonempty ∧ x ∈ simplexPiece S ∧ simplexPieceJacobian S = T}

theorem hsJacobianSimplex_def [Fintype d] (x : EuclideanSpace ℝ d) :
    hsJacobianSimplex x =
      {T | ∃ S : Finset d, S.Nonempty ∧ x ∈ simplexPiece S ∧ simplexPieceJacobian S = T} := rfl

@[simp, grind =]
theorem mem_hsJacobianSimplex_iff [Fintype d] {x : EuclideanSpace ℝ d}
    {T : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d} :
    T ∈ hsJacobianSimplex x ↔
      ∃ S : Finset d, S.Nonempty ∧ x ∈ simplexPiece S ∧ simplexPieceJacobian S = T := Iff.rfl

theorem hsJacobianSimplex_symm_psd [Fintype d] {x : EuclideanSpace ℝ d}
    {M : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d} (hM : M ∈ hsJacobianSimplex x)
    (v w : EuclideanSpace ℝ d) :
    ⟪M v, w⟫ = ⟪v, M w⟫ ∧ 0 ≤ ⟪M v, v⟫ ∧ ⟪M v, v⟫ ≤ ‖v‖ ^ 2 := by
  obtain ⟨S, _, _, rfl⟩ := hM
  exact simplexPieceJacobian_symm_psd S v w

/-- Canonical computable active-set element `H̃ = Diag(r) - (1 / nnz(r)) • r rᵀ` in
`hsJacobianSimplex x`, where `r_i = 1` iff `(projSimplex x)_i ≠ 0`. -/
noncomputable def simplexActiveMatrix [Fintype d] (x : EuclideanSpace ℝ d) :
    EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
  simplexPieceJacobian (simplexActiveSupport x)

theorem simplexActiveMatrix_def [Fintype d] (x : EuclideanSpace ℝ d) :
    simplexActiveMatrix x = simplexPieceJacobian (simplexActiveSupport x) := rfl

/-- Exact algebraic formula `H̃ = Diag(r) - (1 / nnz(r)) • r rᵀ` for `simplexActiveMatrix x`. -/
theorem simplexActiveMatrix_eq_diag_sub_rankOne [Fintype d] (x : EuclideanSpace ℝ d) :
    let r := simplexIndicator (simplexActiveSupport x)
    simplexActiveMatrix x =
      diagCLM (fun i ↦ r i) - (1 / ((simplexActiveSupport x).card : ℝ)) • rankOneCLM r r := rfl

theorem simplexActiveMatrix_mem_hsJacobianSimplex [Fintype d] [Nonempty d]
    (x : EuclideanSpace ℝ d) :
    simplexActiveMatrix x ∈ hsJacobianSimplex x :=
  ⟨simplexActiveSupport x, simplexActiveSupport_nonempty x,
    mem_simplexPiece_simplexActiveSupport x, rfl⟩

/-- Strong semismoothness of `projSimplex` wrt the Han–Sun generalized Jacobian
`hsJacobianSimplex`. -/
theorem isStronglySemismoothWrtAt_projSimplex [Fintype d] [Nonempty d] (x : EuclideanSpace ℝ d) :
    IsStronglySemismoothWrtAt projSimplex hsJacobianSimplex x := by
  classical
  let ι := {S : Finset d // S.Nonempty}
  let P (S : ι) : Set (EuclideanSpace ℝ d) := simplexPiece S.val
  let A (S : ι) : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d := simplexPieceJacobian S.val
  let b (S : ι) : EuclideanSpace ℝ d :=
    WithLp.toLp 2 fun i ↦ if i ∈ S.val then (1 : ℝ) / (S.val.card : ℝ) else 0
  have hres := isStronglySemismoothWrtAt_piecewiseAffine_convex continuous_projSimplex
    (fun S : ι ↦ isClosed_simplexPiece S.val) (fun S : ι ↦ convex_simplexPiece S.val)
    iUnion_simplexPiece_eq_univ A b (fun S y hy ↦ projSimplex_eq_on_simplexPiece S.property hy) x
  have hM : (fun y ↦ {T | ∃ S : ι, y ∈ P S ∧ A S = T}) = hsJacobianSimplex := by
    ext y T
    simp only [P, A, mem_hsJacobianSimplex_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨S, hS⟩, hy, hT⟩ ↦ ⟨S, hS, hy, hT⟩, fun ⟨S, hS, hy, hT⟩ ↦ ⟨⟨S, hS⟩, hy, hT⟩⟩
  rwa [hM] at hres

/-- Strong semismoothness of `projSimplex` wrt `VariationalAnalysis.clarkeJacobian projSimplex`. -/
theorem isStronglySemismoothWrtAt_clarkeJacobian_projSimplex [Fintype d] [Nonempty d]
    (x : EuclideanSpace ℝ d) :
    IsStronglySemismoothWrtAt projSimplex (VariationalAnalysis.clarkeJacobian projSimplex) x := by
  classical
  let ι := {S : Finset d // S.Nonempty}
  let b (S : ι) : EuclideanSpace ℝ d :=
    WithLp.toLp 2 fun i ↦ if i ∈ S.val then (1 : ℝ) / (S.val.card : ℝ) else 0
  exact isStronglySemismoothWrtAt_clarkeJacobian_of_piecewiseAffine_convex continuous_projSimplex
    (fun S : ι ↦ isClosed_simplexPiece S.val) (fun S : ι ↦ convex_simplexPiece S.val)
    iUnion_simplexPiece_eq_univ (fun S : ι ↦ simplexPieceJacobian S.val) b
    (fun S y hy ↦ projSimplex_eq_on_simplexPiece S.property hy) x

end SimplexJacobian

section L1BallProjection

variable {d : Type*}

/-- Closed $\ell_1$-ball `{x : EuclideanSpace ℝ d | ∑ i, |x i| ≤ L}` of radius `L`. -/
def l1Ball [Fintype d] (L : ℝ) : Set (EuclideanSpace ℝ d) := {x | ∑ i, |x i| ≤ L}

theorem l1Ball_def [Fintype d] (L : ℝ) : l1Ball (d := d) L = {x | ∑ i, |x i| ≤ L} := rfl

@[simp, grind =]
theorem mem_l1Ball_iff [Fintype d] {L : ℝ} {x : EuclideanSpace ℝ d} :
    x ∈ l1Ball L ↔ ∑ i, |x i| ≤ L := Iff.rfl

theorem convex_l1Ball [Fintype d] (L : ℝ) : Convex ℝ (l1Ball (d := d) L) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_l1Ball_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  calc ∑ i, |a * x i + b * y i|
      ≤ ∑ i, (|a * x i| + |b * y i|) := Finset.sum_le_sum fun i _ ↦ abs_add_le _ _
    _ = a * ∑ i, |x i| + b * ∑ i, |y i| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (by assumption)]
    _ ≤ a * L + b * L := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = L := by rw [← add_mul, hab, one_mul]

theorem isClosed_l1Ball [Fintype d] (L : ℝ) : IsClosed (l1Ball (d := d) L) :=
  isClosed_le (continuous_finsetSum _ fun i _ ↦ (PiLp.continuous_apply 2 _ i).abs) continuous_const

/-- Euclidean metric projection onto `l1Ball L`: identity inside `l1Ball L`, and
`L • P_x (projSimplex ((1 / L) • P_x x))` outside. -/
noncomputable def projL1Ball [Fintype d] (L : ℝ) (x : EuclideanSpace ℝ d) : EuclideanSpace ℝ d :=
  if ∑ i, |x i| ≤ L then x
  else L • signDiagCLM x (projSimplex ((1 / L) • signDiagCLM x x))

theorem projL1Ball_def [Fintype d] (L : ℝ) (x : EuclideanSpace ℝ d) :
    projL1Ball L x = if ∑ i, |x i| ≤ L then x
      else L • signDiagCLM x (projSimplex ((1 / L) • signDiagCLM x x)) := rfl

theorem projL1Ball_of_mem [Fintype d] {L : ℝ} {x : EuclideanSpace ℝ d} (hx : x ∈ l1Ball L) :
    projL1Ball L x = x := by
  simp [projL1Ball, mem_l1Ball_iff.1 hx]

theorem projL1Ball_of_lt [Fintype d] {L : ℝ} {x : EuclideanSpace ℝ d} (hx : L < ∑ i, |x i|) :
    projL1Ball L x = L • signDiagCLM x (projSimplex ((1 / L) • signDiagCLM x x)) := by
  simp [projL1Ball, not_le.2 hx]

private lemma projL1Ball_outer_kkt [Fintype d] [Nonempty d] {L : ℝ} (hL : 0 < L)
    {x : EuclideanSpace ℝ d} (hx : L < ∑ i, |x i|) :
    let w := L • signDiagCLM x (projSimplex ((1 / L) • signDiagCLM x x))
    w ∈ l1Ball L ∧ ∀ y ∈ l1Ball L, ⟪x - w, y - w⟫ ≤ 0 := by
  let z : EuclideanSpace ℝ d := (1 / L) • signDiagCLM x x
  have hz_i (i : d) : z i = |x i| / L := by
    simp only [z, PiLp.smul_apply, smul_eq_mul, signDiagCLM_apply, one_div]
    rw [realSign_mul_self, div_eq_inv_mul]
  have hz_sum : 1 < ∑ i, z i := by
    have : ∑ i, z i = (∑ i, |x i|) / L := by
      simp only [hz_i, ← Finset.sum_div]
    rw [this, one_lt_div hL]; exact hx
  obtain ⟨lam, hmax, hsum⟩ := exists_projSimplex_eq_max z
  have hlam_pos : 0 < lam := by
    by_contra hle; push Not at hle
    have hge : ∀ i, z i ≤ projSimplex z i := fun i ↦ by
      rw [hmax i]; exact (by linarith : z i ≤ z i - lam).trans (le_max_right _ _)
    have : ∑ i, z i ≤ 1 := hsum ▸ Finset.sum_le_sum fun i _ ↦ hge i
    linarith
  let w : EuclideanSpace ℝ d := L • signDiagCLM x (projSimplex z)
  have hp_zero (i : d) (hxi : x i = 0) : projSimplex z i = 0 := by
    rw [hmax i, hz_i i, hxi, abs_zero, zero_div, zero_sub, max_eq_left (by linarith)]
  have hw_abs (i : d) : |w i| = L * projSimplex z i := by
    simp only [w, PiLp.smul_apply, smul_eq_mul, signDiagCLM_apply]
    by_cases hxi : x i = 0
    · simp [hp_zero i hxi]
    · rw [abs_mul, abs_mul, abs_of_pos hL, abs_realSign_of_ne_zero hxi, one_mul,
        abs_of_nonneg (projSimplex_nonneg z i)]
  have hw_mem : w ∈ l1Ball L := by
    simp only [mem_l1Ball_iff, hw_abs, ← Finset.mul_sum, hsum, mul_one, le_rfl]
  refine ⟨hw_mem, fun y hy ↦ ?_⟩
  let θ : ℝ := L * lam
  have hθ_pos : 0 < θ := mul_pos hL hlam_pos
  have hbound (i : d) : |x i - w i| ≤ θ := by
    simp only [w, PiLp.smul_apply, smul_eq_mul, signDiagCLM_apply]
    rcases le_total (|x i| / L) lam with hle | hge
    · have hp0 : projSimplex z i = 0 := by
        rw [hmax i, hz_i i, max_eq_left (sub_nonpos.2 hle)]
      rw [hp0, mul_zero, mul_zero, sub_zero]
      exact (div_le_iff₀ hL).1 hle |>.trans_eq (mul_comm lam L)
    · have hp : projSimplex z i = |x i| / L - lam := by
        rw [hmax i, hz_i i, max_eq_right (sub_nonneg.2 hge)]
      have hdiff : x i - L * (realSign (x i) * projSimplex z i) = θ * realSign (x i) := by
        rw [hp]
        have h1 : L * (realSign (x i) * (|x i| / L - lam)) =
            realSign (x i) * |x i| - L * lam * realSign (x i) := by field_simp [hL.ne']
        rw [h1, realSign_mul_abs]; simp only [θ]; ring
      rw [hdiff, abs_mul, abs_of_pos hθ_pos]
      exact mul_le_of_le_one_right hθ_pos.le (abs_realSign_le_one (x i))
  have hmatch (i : d) : (x i - w i) * w i = θ * (L * projSimplex z i) := by
    simp only [w, PiLp.smul_apply, smul_eq_mul, signDiagCLM_apply]
    by_cases hp0 : projSimplex z i = 0
    · simp [hp0]
    · have hxi : x i ≠ 0 := fun h ↦ hp0 (hp_zero i h)
      have hgt : 0 < projSimplex z i := lt_of_le_of_ne (projSimplex_nonneg z i) (Ne.symm hp0)
      have hp : projSimplex z i = |x i| / L - lam := by
        rw [hmax i, hz_i i] at hgt ⊢
        rcases le_total (|x i| / L - lam) 0 with h | h
        · rw [max_eq_left h] at hgt; exact absurd hgt (lt_irrefl _)
        · exact max_eq_right h
      have hdiff : x i - L * (realSign (x i) * projSimplex z i) = θ * realSign (x i) := by
        rw [hp]
        have h1 : L * (realSign (x i) * (|x i| / L - lam)) =
            realSign (x i) * |x i| - L * lam * realSign (x i) := by field_simp [hL.ne']
        rw [h1, realSign_mul_abs]; simp only [θ]; ring
      rw [hdiff]
      have hsq : realSign (x i) * realSign (x i) = 1 := by
        rw [← sq, realSign_sq_of_ne_zero hxi]
      calc θ * realSign (x i) * (L * (realSign (x i) * projSimplex z i))
          = θ * (L * projSimplex z i) * (realSign (x i) * realSign (x i)) := by ring
        _ = θ * (L * projSimplex z i) := by rw [hsq, mul_one]
  have hinner : ⟪x - w, y - w⟫ = ∑ i, (x i - w i) * y i - ∑ i, (x i - w i) * w i := by
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hinner]
  have h1 : ∑ i, (x i - w i) * y i ≤ θ * L := calc
    ∑ i, (x i - w i) * y i ≤ ∑ i, |(x i - w i) * y i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
    _ = ∑ i, |x i - w i| * |y i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i, θ * |y i| := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hbound i) (abs_nonneg _)
    _ = θ * ∑ i, |y i| := (Finset.mul_sum _ _ _).symm
    _ ≤ θ * L := mul_le_mul_of_nonneg_left hy hθ_pos.le
  have h2 : ∑ i, (x i - w i) * w i = θ * L := by
    simp only [hmatch, ← Finset.mul_sum, hsum, mul_one]
  linarith

theorem projL1Ball_mem [Fintype d] [Nonempty d] {L : ℝ} (hL : 0 ≤ L) (x : EuclideanSpace ℝ d) :
    projL1Ball L x ∈ l1Ball L := by
  by_cases hx : ∑ i, |x i| ≤ L
  · rwa [projL1Ball_of_mem hx]
  · rw [projL1Ball_of_lt (not_le.1 hx)]
    rcases hL.eq_or_lt with rfl | hLpos
    · simp [l1Ball]
    · exact (projL1Ball_outer_kkt hLpos (not_le.1 hx)).1

theorem inner_sub_projL1Ball_nonpos [Fintype d] [Nonempty d] {L : ℝ} (hL : 0 ≤ L)
    (x : EuclideanSpace ℝ d) {y : EuclideanSpace ℝ d} (hy : y ∈ l1Ball L) :
    ⟪x - projL1Ball L x, y - projL1Ball L x⟫ ≤ 0 := by
  by_cases hx : ∑ i, |x i| ≤ L
  · rw [projL1Ball_of_mem hx, sub_self, inner_zero_left]
  · rw [projL1Ball_of_lt (not_le.1 hx)]
    rcases hL.eq_or_lt with rfl | hLpos
    · have hy0 : y = 0 := by
        ext i
        have hsum0 : ∑ j, |y j| = 0 := le_antisymm hy (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        have habs0 : |y i| = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (y j)).1
            hsum0 i (Finset.mem_univ i)
        exact abs_eq_zero.1 habs0
      simp [hy0]
    · exact (projL1Ball_outer_kkt hLpos (not_le.1 hx)).2 y hy

/-- Variational characterization of `projL1Ball L x` (`0 ≤ L`). -/
theorem eq_projL1Ball_iff [Fintype d] [Nonempty d] {L : ℝ} (hL : 0 ≤ L)
    {x p : EuclideanSpace ℝ d} :
    p = projL1Ball L x ↔ p ∈ l1Ball L ∧ ∀ y ∈ l1Ball L, ⟪x - p, y - p⟫ ≤ 0 := by
  constructor
  · rintro rfl; exact ⟨projL1Ball_mem hL x, fun _ hy ↦ inner_sub_projL1Ball_nonpos hL x hy⟩
  · rintro ⟨hp, hvi⟩
    have h1 := hvi (projL1Ball L x) (projL1Ball_mem hL x)
    have h2 := inner_sub_projL1Ball_nonpos hL x hp
    have hsq : ‖p - projL1Ball L x‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hsum : ⟪x - p, projL1Ball L x - p⟫ + ⟪x - projL1Ball L x, p - projL1Ball L x⟫ =
          ⟪p - projL1Ball L x, p - projL1Ball L x⟫ := by
        rw [show projL1Ball L x - p = -(p - projL1Ball L x) by abel, inner_neg_right, add_comm,
          ← sub_eq_add_neg, ← inner_sub_left]
        have hdiff : (x - projL1Ball L x) - (x - p) = p - projL1Ball L x := by abel
        rw [hdiff]
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
      (by nlinarith [norm_nonneg (p - projL1Ball L x)]) (norm_nonneg _)))

theorem lipschitzWith_one_projL1Ball [Fintype d] [Nonempty d] {L : ℝ} (hL : 0 ≤ L) :
    LipschitzWith 1 (projL1Ball (d := d) L) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have h1 := inner_sub_projL1Ball_nonpos hL x (projL1Ball_mem hL y)
  have h2 := inner_sub_projL1Ball_nonpos hL y (projL1Ball_mem hL x)
  have hsq : ‖projL1Ball L x - projL1Ball L y‖ ^ 2 ≤ ⟪x - y, projL1Ball L x - projL1Ball L y⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have hid : ⟪x - projL1Ball L x, projL1Ball L y - projL1Ball L x⟫ +
        ⟪y - projL1Ball L y, projL1Ball L x - projL1Ball L y⟫ =
        ⟪projL1Ball L x - projL1Ball L y, projL1Ball L x - projL1Ball L y⟫ -
          ⟪x - y, projL1Ball L x - projL1Ball L y⟫ := by
      rw [show projL1Ball L y - projL1Ball L x = -(projL1Ball L x - projL1Ball L y) by abel,
        inner_neg_right, add_comm, ← sub_eq_add_neg, ← inner_sub_left]
      have hdiff : (y - projL1Ball L y) - (x - projL1Ball L x) =
          (projL1Ball L x - projL1Ball L y) - (x - y) := by abel
      rw [hdiff, inner_sub_left]
    linarith
  have hcs : ⟪x - y, projL1Ball L x - projL1Ball L y⟫ ≤
      ‖x - y‖ * ‖projL1Ball L x - projL1Ball L y‖ := real_inner_le_norm _ _
  have hle : ‖projL1Ball L x - projL1Ball L y‖ ^ 2 ≤ ‖x - y‖ * ‖projL1Ball L x - projL1Ball L y‖ :=
    hsq.trans hcs
  by_cases h0 : ‖projL1Ball L x - projL1Ball L y‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖projL1Ball L x - projL1Ball L y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem continuous_projL1Ball [Fintype d] [Nonempty d] {L : ℝ} (hL : 0 ≤ L) :
    Continuous (projL1Ball (d := d) L) :=
  (lipschitzWith_one_projL1Ball hL).continuous

/-- Sign vector `±1` encoded by a Boolean assignment `σ : d → Bool`. -/
def boolSign (σ : d → Bool) (i : d) : ℝ := if σ i then 1 else -1

@[simp, grind =]
theorem boolSign_apply (σ : d → Bool) (i : d) :
    boolSign σ i = if σ i then 1 else -1 := rfl

theorem boolSign_sq (σ : d → Bool) (i : d) : boolSign σ i ^ 2 = 1 := by
  cases h : σ i <;> simp [boolSign, h]

theorem abs_boolSign (σ : d → Bool) (i : d) : |boolSign σ i| = 1 := by
  cases h : σ i <;> simp [boolSign, h]

/-- Exterior closed convex polyhedral piece `Q(σ, S)` for `projL1Ball L`. -/
def l1BallExtPiece (L : ℝ) (σ : d → Bool) (S : Finset d) : Set (EuclideanSpace ℝ d) :=
  {x | 0 ≤ (∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ) ∧
    (∀ i ∈ S, (∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ) ≤ boolSign σ i * x i) ∧
    (∀ j ∉ S, |x j| ≤ (∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ))}

theorem l1BallExtPiece_def (L : ℝ) (σ : d → Bool) (S : Finset d) :
    l1BallExtPiece L σ S =
      {x | 0 ≤ (∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ) ∧
        (∀ i ∈ S, (∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ) ≤ boolSign σ i * x i) ∧
        (∀ j ∉ S, |x j| ≤ (∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ))} := rfl

/-- Linear part `P_σ ∘ simplexPieceJacobian S ∘ P_σ` of `projL1Ball L` on `l1BallExtPiece L σ S`. -/
noncomputable def l1BallExtJacobian [Fintype d] (σ : d → Bool) (S : Finset d) :
    EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
  (diagCLM (boolSign σ)).comp ((simplexPieceJacobian S).comp (diagCLM (boolSign σ)))

theorem l1BallExtJacobian_def [Fintype d] (σ : d → Bool) (S : Finset d) :
    l1BallExtJacobian σ S =
      (diagCLM (boolSign σ)).comp ((simplexPieceJacobian S).comp (diagCLM (boolSign σ))) := rfl

@[simp, grind =]
theorem l1BallExtJacobian_apply [Fintype d] (σ : d → Bool) (S : Finset d)
    (v : EuclideanSpace ℝ d) (i : d) :
    l1BallExtJacobian σ S v i = by
      classical
      exact if i ∈ S then
        v i - boolSign σ i * ((∑ k ∈ S, boolSign σ k * v k) / (S.card : ℝ))
      else 0 := by
  classical
  simp only [l1BallExtJacobian, ContinuousLinearMap.comp_apply, diagCLM_apply,
    simplexPieceJacobian_apply]
  split_ifs with hi
  · have hsq : boolSign σ i * boolSign σ i = 1 := by rw [← sq, boolSign_sq]
    calc boolSign σ i * (boolSign σ i * v i - (∑ k ∈ S, boolSign σ k * v k) / (S.card : ℝ))
        = (boolSign σ i * boolSign σ i) * v i -
            boolSign σ i * ((∑ k ∈ S, boolSign σ k * v k) / (S.card : ℝ)) := by ring
      _ = v i - boolSign σ i * ((∑ k ∈ S, boolSign σ k * v k) / (S.card : ℝ)) := by
          rw [hsq, one_mul]
  · simp

theorem l1BallExtJacobian_symm_psd [Fintype d] (σ : d → Bool) (S : Finset d)
    (v w : EuclideanSpace ℝ d) :
    ⟪l1BallExtJacobian σ S v, w⟫ = ⟪v, l1BallExtJacobian σ S w⟫ ∧
      0 ≤ ⟪l1BallExtJacobian σ S v, v⟫ ∧ ⟪l1BallExtJacobian σ S v, v⟫ ≤ ‖v‖ ^ 2 := by
  have hnorm (u : EuclideanSpace ℝ d) : ‖diagCLM (boolSign σ) u‖ ^ 2 = ‖u‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, diagCLM_apply, mul_pow, boolSign_sq, one_mul]
  have hinner (u₁ u₂ : EuclideanSpace ℝ d) :
      ⟪l1BallExtJacobian σ S u₁, u₂⟫ =
        ⟪simplexPieceJacobian S (diagCLM (boolSign σ) u₁), diagCLM (boolSign σ) u₂⟫ := by
    simp only [l1BallExtJacobian, ContinuousLinearMap.comp_apply, diagCLM_symm]
  have hsp := simplexPieceJacobian_symm_psd S (diagCLM (boolSign σ) v) (diagCLM (boolSign σ) w)
  refine ⟨?_, ?_, ?_⟩
  · rw [hinner v w, hsp.1, diagCLM_symm]
    simp only [l1BallExtJacobian, ContinuousLinearMap.comp_apply]
  · rw [hinner v v]; exact hsp.2.1
  · rw [hinner v v, ← hnorm v]; exact hsp.2.2

theorem isClosed_l1BallExtPiece [Finite d] (L : ℝ) (σ : d → Bool) (S : Finset d) :
    IsClosed (l1BallExtPiece L σ S) := by
  have : Fintype d := Fintype.ofFinite d
  let θ (x : EuclideanSpace ℝ d) : ℝ := (∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ)
  have hθ : Continuous θ :=
    ((continuous_finsetSum S fun k _ ↦
      continuous_const.mul (PiLp.continuous_apply 2 _ k)).sub continuous_const).div_const _
  have heq : l1BallExtPiece L σ S =
      {x | 0 ≤ θ x} ∩ (⋂ i ∈ S, {x | θ x ≤ boolSign σ i * x i}) ∩
        (⋂ j : d, ⋂ (_ : j ∉ S), {x | |x j| ≤ θ x}) := by
    ext x; simp [l1BallExtPiece, θ, and_assoc]
  rw [heq]
  exact ((isClosed_le continuous_const hθ).inter
    (isClosed_biInter fun i _ ↦
      isClosed_le hθ (continuous_const.mul (PiLp.continuous_apply 2 _ i)))).inter
    (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (PiLp.continuous_apply 2 _ j).abs hθ)

theorem convex_l1BallExtPiece (L : ℝ) (σ : d → Bool) (S : Finset d) :
    Convex ℝ (l1BallExtPiece L σ S) := by
  intro x hx y hy a b ha hb hab
  have hθ : (∑ k ∈ S, boolSign σ k * (a • x + b • y) k - L) / (S.card : ℝ) =
      a * ((∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ)) +
        b * ((∑ k ∈ S, boolSign σ k * y k - L) / (S.card : ℝ)) := by
    have hsum : ∑ k ∈ S, boolSign σ k * (a • x + b • y) k =
        a * ∑ k ∈ S, boolSign σ k * x k + b * ∑ k ∈ S, boolSign σ k * y k := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]
    conv_lhs => rw [show L = (a + b) * L by rw [hab, one_mul]]
    ring
  refine ⟨?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hθ]; exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  · rw [hθ]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add]
    have h1 : a * ((∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ)) ≤
        boolSign σ i * (a * x i) := by
      calc a * ((∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ))
          ≤ a * (boolSign σ i * x i) := mul_le_mul_of_nonneg_left (hx.2.1 i hi) ha
        _ = boolSign σ i * (a * x i) := by ring
    have h2 : b * ((∑ k ∈ S, boolSign σ k * y k - L) / (S.card : ℝ)) ≤
        boolSign σ i * (b * y i) := by
      calc b * ((∑ k ∈ S, boolSign σ k * y k - L) / (S.card : ℝ))
          ≤ b * (boolSign σ i * y i) := mul_le_mul_of_nonneg_left (hy.2.1 i hi) hb
        _ = boolSign σ i * (b * y i) := by ring
    linarith
  · rw [hθ]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 j hj) ha)
          (mul_le_mul_of_nonneg_left (hy.2.2 j hj) hb)

/-- Affine formula for `projL1Ball L` on `l1BallExtPiece L σ S` (`0 ≤ L`, `S.Nonempty`). -/
theorem projL1Ball_eq_on_extPiece [Fintype d] [Nonempty d] {L : ℝ} (hL : 0 ≤ L) {σ : d → Bool}
    {S : Finset d} (hS : S.Nonempty) {x : EuclideanSpace ℝ d} (hx : x ∈ l1BallExtPiece L σ S) :
    projL1Ball L x = l1BallExtJacobian σ S x +
      WithLp.toLp 2 (fun i ↦ by
        classical exact if i ∈ S then boolSign σ i * (L / (S.card : ℝ)) else 0) := by
  classical
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hS.card_pos.ne'
  let θ : ℝ := (∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ)
  let w : EuclideanSpace ℝ d := l1BallExtJacobian σ S x +
    WithLp.toLp 2 (fun i ↦ if i ∈ S then boolSign σ i * (L / (S.card : ℝ)) else 0)
  have hw_in (i : d) (hi : i ∈ S) : w i = x i - boolSign σ i * θ := by
    simp only [w, PiLp.add_apply, l1BallExtJacobian_apply, hi, ↓reduceIte, θ]; ring
  have hw_out (j : d) (hj : j ∉ S) : w j = 0 := by
    simp only [w, PiLp.add_apply, l1BallExtJacobian_apply, hj, ↓reduceIte, add_zero]
  have hw_abs (i : d) (hi : i ∈ S) : |w i| = boolSign σ i * x i - θ := by
    have hsg : boolSign σ i * w i = boolSign σ i * x i - θ := by
      rw [hw_in i hi]
      have hsq : boolSign σ i * boolSign σ i = 1 := by rw [← sq, boolSign_sq]
      calc boolSign σ i * (x i - boolSign σ i * θ)
          = boolSign σ i * x i - (boolSign σ i * boolSign σ i) * θ := by ring
        _ = boolSign σ i * x i - θ := by rw [hsq, one_mul]
    have hnn : 0 ≤ boolSign σ i * w i := by rw [hsg]; exact sub_nonneg.2 (hx.2.1 i hi)
    calc |w i| = |boolSign σ i| * |w i| := by rw [abs_boolSign, one_mul]
      _ = |boolSign σ i * w i| := (abs_mul _ _).symm
      _ = boolSign σ i * w i := abs_of_nonneg hnn
      _ = boolSign σ i * x i - θ := hsg
  have hw_sum : ∑ i, |w i| = L := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hw_out j hj])]
    rw [Finset.sum_congr rfl fun i hi ↦ hw_abs i hi, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    simp only [θ, mul_div_cancel₀ _ hcard]; ring
  refine (eq_projL1Ball_iff hL).2 ⟨hw_sum.le, fun y hy ↦ ?_⟩ |>.symm
  have hinner : ⟪x - w, y - w⟫ = ∑ i, (x i - w i) * y i - ∑ i, (x i - w i) * w i := by
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hinner]
  have h1 : ∑ i, (x i - w i) * y i ≤ θ * L := by
    calc ∑ i, (x i - w i) * y i ≤ ∑ i, |(x i - w i) * y i| :=
          Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ = ∑ i, |x i - w i| * |y i| := Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i, θ * |y i| := Finset.sum_le_sum fun i _ ↦ by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          by_cases hi : i ∈ S
          · rw [hw_in i hi, sub_sub_cancel, abs_mul, abs_boolSign, one_mul, abs_of_nonneg hx.1]
          · rw [hw_out i hi, sub_zero]; exact hx.2.2 i hi
      _ = θ * ∑ i, |y i| := (Finset.mul_sum _ _ _).symm
      _ ≤ θ * L := mul_le_mul_of_nonneg_left hy hx.1
  have h2 : ∑ i, (x i - w i) * w i = θ * L := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hw_out j hj])]
    have hterm : ∀ i ∈ S, (x i - w i) * w i = θ * |w i| := fun i hi ↦ by
      rw [hw_abs i hi, hw_in i hi, sub_sub_cancel]
      have hsq : boolSign σ i * boolSign σ i = 1 := by rw [← sq, boolSign_sq]
      calc boolSign σ i * θ * (x i - boolSign σ i * θ)
          = θ * (boolSign σ i * x i - (boolSign σ i * boolSign σ i) * θ) := by ring
        _ = θ * (boolSign σ i * x i - θ) := by rw [hsq, one_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsumS : ∑ i ∈ S, |w i| = L := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hw_out j hj]
    rw [hsumS]
  linarith

/-- Han–Sun generalized Jacobian of `projL1Ball L` at `x`: combines `{id}` on `l1Ball L` with
all active exterior piece Jacobians `l1BallExtJacobian σ S` at `x`. -/
noncomputable def hsJacobianL1Ball [Fintype d] (L : ℝ) (x : EuclideanSpace ℝ d) :
    Set (EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d) :=
  {T | (x ∈ l1Ball L ∧ T = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ d)) ∨
    ∃ (σ : d → Bool) (S : Finset d), S.Nonempty ∧ x ∈ l1BallExtPiece L σ S ∧
      l1BallExtJacobian σ S = T}

theorem hsJacobianL1Ball_def [Fintype d] (L : ℝ) (x : EuclideanSpace ℝ d) :
    hsJacobianL1Ball L x =
      {T | (x ∈ l1Ball L ∧ T = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ d)) ∨
        ∃ (σ : d → Bool) (S : Finset d), S.Nonempty ∧ x ∈ l1BallExtPiece L σ S ∧
          l1BallExtJacobian σ S = T} := rfl

theorem hsJacobianL1Ball_symm_psd [Fintype d] {L : ℝ} {x : EuclideanSpace ℝ d}
    {M : EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d} (hM : M ∈ hsJacobianL1Ball L x)
    (v w : EuclideanSpace ℝ d) :
    ⟪M v, w⟫ = ⟪v, M w⟫ ∧ 0 ≤ ⟪M v, v⟫ ∧ ⟪M v, v⟫ ≤ ‖v‖ ^ 2 := by
  rcases hM with ⟨_, rfl⟩ | ⟨σ, S, _, _, rfl⟩
  · exact ⟨rfl, real_inner_self_nonneg, by simp⟩
  · exact l1BallExtJacobian_symm_psd σ S v w

/-- Strictly inside `l1Ball L`, `hsJacobianL1Ball L x` reduces to `{id}`. -/
theorem hsJacobianL1Ball_of_lt [Fintype d] {L : ℝ} {x : EuclideanSpace ℝ d} (hx : ∑ i, |x i| < L) :
    hsJacobianL1Ball L x = {ContinuousLinearMap.id ℝ (EuclideanSpace ℝ d)} := by
  ext T; simp only [hsJacobianL1Ball, Set.mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨σ, S, hS, hxP, rfl⟩)
    · rfl
    · exfalso
      have hcard : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
      have hsum_le : ∑ k ∈ S, boolSign σ k * x k ≤ ∑ k, |x k| := calc
        ∑ k ∈ S, boolSign σ k * x k ≤ ∑ k ∈ S, |boolSign σ k * x k| :=
          Finset.sum_le_sum fun k _ ↦ le_abs_self _
        _ = ∑ k ∈ S, |x k| := Finset.sum_congr rfl fun k _ ↦ by
            rw [abs_mul, abs_boolSign, one_mul]
        _ ≤ ∑ k, |x k| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun _ _ _ ↦ abs_nonneg _
      have hneg : (∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hcard
      exact hneg.not_ge hxP.1
  · rintro rfl; exact Or.inl ⟨hx.le, rfl⟩

/-- Strictly outside `l1Ball L` (`0 < L`), `hsJacobianL1Ball L x` equals the sign-conjugated
simplex Han–Sun Jacobian `{P_x ∘ H ∘ P_x | H ∈ hsJacobianSimplex ((1 / L) • P_x x)}`. -/
theorem hsJacobianL1Ball_of_gt [Fintype d] {L : ℝ} (hL : 0 < L) {x : EuclideanSpace ℝ d}
    (hx : L < ∑ i, |x i|) :
    hsJacobianL1Ball L x =
      (fun H ↦ (signDiagCLM x).comp (H.comp (signDiagCLM x))) ''
        hsJacobianSimplex ((1 / L) • signDiagCLM x x) := by
  classical
  let z : EuclideanSpace ℝ d := (1 / L) • signDiagCLM x x
  have hz_i (i : d) : z i = |x i| / L := by
    simp only [z, PiLp.smul_apply, smul_eq_mul, signDiagCLM_apply, one_div]
    rw [realSign_mul_self, div_eq_inv_mul]
  ext T
  simp only [hsJacobianL1Ball, Set.mem_ofPred_eq, mem_image, mem_hsJacobianSimplex_iff]
  constructor
  · rintro (⟨hmem, _⟩ | ⟨σ, S, hS, hxP, rfl⟩)
    · exact absurd hx (not_lt.2 hmem)
    · have hcard : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
      have hθ_pos : 0 < (∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ) := by
        rcases hxP.1.eq_or_lt with h0 | hpos
        · exfalso
          have hsum_eq : ∑ k ∈ S, boolSign σ k * x k = L := by
            have := (div_eq_zero_iff.1 h0.symm).resolve_right hcard.ne'; linarith
          have hout : ∀ j ∉ S, x j = 0 := fun j hj ↦
            abs_eq_zero.1 (le_antisymm (h0 ▸ hxP.2.2 j hj) (abs_nonneg _))
          have hin : ∀ i ∈ S, |x i| = boolSign σ i * x i := fun i hi ↦ by
            have hnn : 0 ≤ boolSign σ i * x i := h0 ▸ hxP.2.1 i hi
            calc |x i| = |boolSign σ i| * |x i| := by rw [abs_boolSign, one_mul]
              _ = |boolSign σ i * x i| := (abs_mul _ _).symm
              _ = boolSign σ i * x i := abs_of_nonneg hnn
          have htot : ∑ k, |x k| = L := by
            rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hout j hj]),
              Finset.sum_congr rfl hin, hsum_eq]
          linarith
        · exact hpos
      have hsgn_eq : ∀ i ∈ S, boolSign σ i = realSign (x i) := fun i hi ↦ by
        have hpos : 0 < boolSign σ i * x i := hθ_pos.trans_le (hxP.2.1 i hi)
        cases hσ : σ i
        · simp only [boolSign, hσ, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hpos ⊢
          have hxneg : x i < 0 := by linarith
          simp [realSign_apply, hxneg, hxneg.not_gt]
        · simp only [boolSign, hσ, ↓reduceIte, one_mul] at hpos ⊢
          simp [realSign_apply, hpos]
      have hlam_eq : (∑ k ∈ S, z k - 1) / (S.card : ℝ) =
          ((∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ)) / L := by
        have hsum_z : ∑ k ∈ S, z k = (∑ k ∈ S, boolSign σ k * x k) / L := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hz_i k, hsgn_eq k hk, realSign_mul_self]
        rw [hsum_z]; field_simp [hL.ne', hcard.ne']
      refine ⟨simplexPieceJacobian S, ⟨S, hS, ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, rfl⟩, ?_⟩
      · rw [hlam_eq, hz_i i, div_le_div_iff_of_pos_right hL]
        calc (∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ)
            ≤ boolSign σ i * x i := hxP.2.1 i hi
          _ = |x i| := by rw [hsgn_eq i hi, realSign_mul_self]
      · rw [hlam_eq, hz_i j, div_le_div_iff_of_pos_right hL]
        exact hxP.2.2 j hj
      · ext v i
        simp only [ContinuousLinearMap.comp_apply, signDiagCLM_apply, simplexPieceJacobian_apply,
          l1BallExtJacobian_apply]
        split_ifs with hi
        · rw [← hsgn_eq i hi]
          have hsq : boolSign σ i * boolSign σ i = 1 := by rw [← sq, boolSign_sq]
          have hsum_eq : ∑ k ∈ S, realSign (x k) * v k = ∑ k ∈ S, boolSign σ k * v k :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hsgn_eq k hk]
          rw [hsum_eq]
          calc boolSign σ i * (boolSign σ i * v i - (∑ k ∈ S, boolSign σ k * v k) / (S.card : ℝ))
              = (boolSign σ i * boolSign σ i) * v i -
                  boolSign σ i * ((∑ k ∈ S, boolSign σ k * v k) / (S.card : ℝ)) := by ring
            _ = v i - boolSign σ i * ((∑ k ∈ S, boolSign σ k * v k) / (S.card : ℝ)) := by
                rw [hsq, one_mul]
        · simp
  · rintro ⟨_, ⟨S, hS, hzP, rfl⟩, rfl⟩
    have hcard : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
    let σ : d → Bool := fun i ↦ decide (0 < x i)
    let lam : ℝ := (∑ k ∈ S, z k - 1) / (S.card : ℝ)
    have hlam_pos : 0 < lam := by
      by_contra hle; push Not at hle
      have hge (k : d) : z k ≤ if k ∈ S then z k - lam else 0 := by
        split_ifs with hk
        · linarith
        · have : z k ≤ lam := hzP.2 k hk
          have hnn : 0 ≤ z k := by rw [hz_i k]; positivity
          linarith
      have hsum_le : ∑ k, z k ≤ 1 := by
        calc ∑ k, z k ≤ ∑ k, (if k ∈ S then z k - lam else 0) :=
              Finset.sum_le_sum fun k _ ↦ hge k
          _ = ∑ k ∈ S, (z k - lam) := by
              rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hj])]
              exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
          _ = 1 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
              simp only [lam, mul_div_cancel₀ _ hcard.ne']; ring
      have hz_sum : 1 < ∑ k, z k := by
        have : ∑ k, z k = (∑ k, |x k|) / L := by simp only [hz_i, ← Finset.sum_div]
        rw [this, one_lt_div hL]; exact hx
      linarith
    have hx_ne : ∀ i ∈ S, x i ≠ 0 := fun i hi h0 ↦ by
      have : lam ≤ z i := hzP.1 i hi
      rw [hz_i i, h0, abs_zero, zero_div] at this; linarith
    have hsgn : ∀ i ∈ S, boolSign σ i = realSign (x i) := fun i hi ↦ by
      rcases lt_or_gt_of_ne (hx_ne i hi) with hneg | hpos
      · simp [σ, boolSign, realSign_apply, hneg, hneg.not_gt]
      · simp [σ, boolSign, realSign_apply, hpos]
    have hθ_eq : (∑ k ∈ S, boolSign σ k * x k - L) / (S.card : ℝ) = L * lam := by
      have hsum_x : ∑ k ∈ S, boolSign σ k * x k = L * ∑ k ∈ S, z k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hsgn k hk, realSign_mul_self, hz_i k, mul_div_cancel₀ _ hL.ne']
      rw [hsum_x]; simp only [lam]; field_simp [hcard.ne']
    refine Or.inr ⟨σ, S, hS, ⟨?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
    · rw [hθ_eq]; exact (mul_pos hL hlam_pos).le
    · rw [hθ_eq, hsgn i hi, realSign_mul_self, mul_comm]
      have := hzP.1 i hi; rw [hz_i i] at this
      exact (le_div_iff₀ hL).1 this
    · rw [hθ_eq]
      have := hzP.2 j hj; rw [hz_i j] at this
      exact (div_le_iff₀ hL).1 this |>.trans_eq (mul_comm lam L)
    · ext v i
      simp only [ContinuousLinearMap.comp_apply, signDiagCLM_apply, simplexPieceJacobian_apply,
        l1BallExtJacobian_apply]
      split_ifs with hi
      · rw [hsgn i hi]
        have hsq : realSign (x i) * realSign (x i) = 1 := by
          rw [← sq, realSign_sq_of_ne_zero (hx_ne i hi)]
        have hsum_eq : ∑ k ∈ S, boolSign σ k * v k = ∑ k ∈ S, realSign (x k) * v k :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hsgn k hk]
        rw [hsum_eq]
        calc v i - realSign (x i) * ((∑ k ∈ S, realSign (x k) * v k) / (S.card : ℝ))
            = (realSign (x i) * realSign (x i)) * v i -
                realSign (x i) * ((∑ k ∈ S, realSign (x k) * v k) / (S.card : ℝ)) := by
                rw [hsq, one_mul]
          _ = realSign (x i) *
                (realSign (x i) * v i - (∑ k ∈ S, realSign (x k) * v k) / (S.card : ℝ)) := by ring
      · simp

/-- Canonical computable active-set element in `hsJacobianL1Ball L x`: `id` when `‖x‖₁ ≤ L`, and
`P_x ∘ simplexActiveMatrix ((1 / L) • P_x x) ∘ P_x` otherwise. -/
noncomputable def projL1BallActiveMatrix [Fintype d] (L : ℝ) (x : EuclideanSpace ℝ d) :
    EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
  if ∑ i, |x i| ≤ L then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ d)
  else (signDiagCLM x).comp
    ((simplexActiveMatrix ((1 / L) • signDiagCLM x x)).comp (signDiagCLM x))

theorem projL1BallActiveMatrix_def [Fintype d] (L : ℝ) (x : EuclideanSpace ℝ d) :
    projL1BallActiveMatrix L x =
      if ∑ i, |x i| ≤ L then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ d)
      else (signDiagCLM x).comp
        ((simplexActiveMatrix ((1 / L) • signDiagCLM x x)).comp (signDiagCLM x)) := rfl

theorem projL1BallActiveMatrix_mem_hsJacobianL1Ball [Fintype d] [Nonempty d] {L : ℝ} (hL : 0 < L)
    (x : EuclideanSpace ℝ d) :
    projL1BallActiveMatrix L x ∈ hsJacobianL1Ball L x := by
  dsimp only [projL1BallActiveMatrix]
  split_ifs with hx
  · exact Or.inl ⟨hx, rfl⟩
  · rw [hsJacobianL1Ball_of_gt hL (not_le.1 hx)]
    exact mem_image_of_mem _ (simplexActiveMatrix_mem_hsJacobianSimplex _)

private lemma iUnion_l1BallPieces_eq_univ [Fintype d] [Nonempty d] {L : ℝ} (hL : 0 ≤ L) :
    (⋃ idx : Unit ⊕ (d → Bool) × {S : Finset d // S.Nonempty},
      Sum.elim (fun _ ↦ l1Ball L) (fun p ↦ l1BallExtPiece L p.1 p.2.val) idx) = Set.univ := by
  classical
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hx : ∑ i, |x i| ≤ L
  · exact ⟨Sum.inl (), hx⟩
  · have hgt : L < ∑ i, |x i| := not_le.1 hx
    rcases hL.eq_or_lt with rfl | hLpos
    · obtain ⟨i₀, _, hi₀_max⟩ :=
        Finset.univ.exists_max_image (fun i : d ↦ |x i|) Finset.univ_nonempty
      let σ : d → Bool := fun i ↦ decide (0 ≤ x i)
      refine ⟨Sum.inr (σ, ⟨{i₀}, Finset.singleton_nonempty i₀⟩), ?_⟩
      have hsgn0 : boolSign σ i₀ * x i₀ = |x i₀| := by
        by_cases h0 : 0 ≤ x i₀
        · simp [σ, boolSign, h0, abs_of_nonneg h0]
        · simp [σ, boolSign, h0, abs_of_neg (not_le.1 h0)]
      simp only [Sum.elim_inr, l1BallExtPiece, Set.mem_ofPred_eq, Finset.sum_singleton,
        Finset.card_singleton, Nat.cast_one, sub_zero, div_one, hsgn0, Finset.mem_singleton]
      exact ⟨abs_nonneg _, fun i hi ↦ by subst hi; rw [hsgn0],
        fun j _ ↦ hi₀_max j (Finset.mem_univ j)⟩
    · have hmem : projL1BallActiveMatrix L x ∈ hsJacobianL1Ball L x :=
        projL1BallActiveMatrix_mem_hsJacobianL1Ball hLpos x
      rcases hmem with ⟨h0, _⟩ | ⟨σ, S, hS, hxP, _⟩
      · exact absurd hgt (not_lt.2 h0)
      · exact ⟨Sum.inr (σ, ⟨S, hS⟩), hxP⟩

/-- Strong semismoothness of `projL1Ball L` (`0 ≤ L`) wrt the Han–Sun generalized Jacobian
`hsJacobianL1Ball L`. -/
theorem isStronglySemismoothWrtAt_projL1Ball [Fintype d] [Nonempty d] {L : ℝ} (hL : 0 ≤ L)
    (x : EuclideanSpace ℝ d) :
    IsStronglySemismoothWrtAt (projL1Ball L) (hsJacobianL1Ball L) x := by
  classical
  let ι := Unit ⊕ (d → Bool) × {S : Finset d // S.Nonempty}
  let P : ι → Set (EuclideanSpace ℝ d) :=
    Sum.elim (fun _ ↦ l1Ball L) (fun p ↦ l1BallExtPiece L p.1 p.2.val)
  let A : ι → EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
    Sum.elim (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ d))
      (fun p ↦ l1BallExtJacobian p.1 p.2.val)
  let b : ι → EuclideanSpace ℝ d :=
    Sum.elim (fun _ ↦ 0) (fun p ↦ WithLp.toLp 2 fun i ↦
      if i ∈ p.2.val then boolSign p.1 i * (L / (p.2.val.card : ℝ)) else 0)
  have hPc : ∀ idx : ι, IsClosed (P idx) := fun idx ↦ by
    cases idx with
    | inl _ => exact isClosed_l1Ball L
    | inr p => exact isClosed_l1BallExtPiece L p.1 p.2.val
  have hPv : ∀ idx : ι, Convex ℝ (P idx) := fun idx ↦ by
    cases idx with
    | inl _ => exact convex_l1Ball L
    | inr p => exact convex_l1BallExtPiece L p.1 p.2.val
  have hG : ∀ idx : ι, ∀ y ∈ P idx, projL1Ball L y = A idx y + b idx := fun idx y hy ↦ by
    cases idx with
    | inl _ => simp [A, b, projL1Ball_of_mem hy]
    | inr p => exact projL1Ball_eq_on_extPiece hL p.2.property hy
  have hres := isStronglySemismoothWrtAt_piecewiseAffine_convex (continuous_projL1Ball hL)
    hPc hPv (iUnion_l1BallPieces_eq_univ hL) A b hG x
  have hM : (fun y ↦ {T | ∃ idx : ι, y ∈ P idx ∧ A idx = T}) = hsJacobianL1Ball L := by
    ext y T
    change (∃ idx : ι, y ∈ P idx ∧ A idx = T) ↔ T ∈ hsJacobianL1Ball L y
    constructor
    · rintro ⟨idx, hy, hT⟩
      cases idx with
      | inl _ => exact Or.inl ⟨hy, hT.symm⟩
      | inr p => exact Or.inr ⟨p.1, p.2.val, p.2.property, hy, hT⟩
    · rintro (⟨hy, hT⟩ | ⟨σ, S, hS, hy, hT⟩)
      · exact ⟨Sum.inl (), hy, hT.symm⟩
      · exact ⟨Sum.inr (σ, ⟨S, hS⟩), hy, hT⟩
  rwa [hM] at hres

/-- Strong semismoothness of `projL1Ball L` (`0 ≤ L`) wrt
`VariationalAnalysis.clarkeJacobian (projL1Ball L)`. -/
theorem isStronglySemismoothWrtAt_clarkeJacobian_projL1Ball [Fintype d] [Nonempty d]
    {L : ℝ} (hL : 0 ≤ L) (x : EuclideanSpace ℝ d) :
    IsStronglySemismoothWrtAt (projL1Ball L) (VariationalAnalysis.clarkeJacobian (projL1Ball L))
      x := by
  classical
  let ι := Unit ⊕ (d → Bool) × {S : Finset d // S.Nonempty}
  let P : ι → Set (EuclideanSpace ℝ d) :=
    Sum.elim (fun _ ↦ l1Ball L) (fun p ↦ l1BallExtPiece L p.1 p.2.val)
  let A : ι → EuclideanSpace ℝ d →L[ℝ] EuclideanSpace ℝ d :=
    Sum.elim (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ d))
      (fun p ↦ l1BallExtJacobian p.1 p.2.val)
  let b : ι → EuclideanSpace ℝ d :=
    Sum.elim (fun _ ↦ 0) (fun p ↦ WithLp.toLp 2 fun i ↦
      if i ∈ p.2.val then boolSign p.1 i * (L / (p.2.val.card : ℝ)) else 0)
  exact isStronglySemismoothWrtAt_clarkeJacobian_of_piecewiseAffine_convex
    (continuous_projL1Ball hL)
    (fun idx ↦ by cases idx with
      | inl _ => exact isClosed_l1Ball L
      | inr p => exact isClosed_l1BallExtPiece L p.1 p.2.val)
    (fun idx ↦ by cases idx with
      | inl _ => exact convex_l1Ball L
      | inr p => exact convex_l1BallExtPiece L p.1 p.2.val)
    (iUnion_l1BallPieces_eq_univ hL) A b
    (fun idx y hy ↦ by cases idx with
      | inl _ => simp [A, b, projL1Ball_of_mem hy]
      | inr p => exact projL1Ball_eq_on_extPiece hL p.2.property hy) x

end L1BallProjection

end Optimization
