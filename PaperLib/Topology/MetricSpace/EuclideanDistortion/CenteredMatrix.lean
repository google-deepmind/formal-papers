module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.PiLp
public import PaperLib.Topology.MetricSpace.NegativeType.Basic

/-!
# Centered Positive Semidefinite Matrices and Distorted Quadratic Forms

This module develops the finite-dimensional linear-algebraic, spectral, and topological theory of
centered positive semidefinite matrices $\mathcal{O}_\iota(\mathbb{R}) =
\{Q \in M_\iota^+(\mathbb{R}) \mid Q \mathbf{1} = 0\}$, entrywise positive/negative mass
functionals, the compact unit slice
$\{Q \in \mathcal{O}_\iota(\mathbb{R}) \mid \mathrm{pos}(Q) = 1\}$, and distorted quadratic forms
for bi-Lipschitz Euclidean embeddings:

1. **Centered positive semidefinite matrices (`Matrix.IsCenteredPosSemidef`)**: symmetry,
   vanishing row and column sums, diagonal nonnegativity, Cauchy--Schwarz entry bounds
   ($Q_{ij}^2 \le Q_{ii} Q_{jj}$, $|Q_{ij}| \le \sqrt{Q_{ii} Q_{jj}}$, and
   $|Q_{ij}| \le (Q_{ii} + Q_{jj})/2$), cone closure, rank-one zero-sum matrices, index transport
   along equivalences, spectral decomposition into nonzero rank-one centered matrices, kernel
   characterization $Q\xi = 0 \iff \xi \cdot (Q\xi) = 0$, and trace dominance
   $|Q_{ij}| \le \mathrm{tr}(Q)$.
2. **Entrywise positive and negative sums (`Matrix.posEntrySum`, `Matrix.negEntrySum`)**:
   homogeneity under nonnegative scaling, balance $\mathrm{pos}(Q) + \mathrm{neg}(Q) = 0$ on
   $\mathcal{O}_\iota(\mathbb{R})$, strict positivity/negativity for nonzero centered PSD matrices,
   entry bound $|Q_{ij}| \le \mathrm{pos}(Q)$, and continuity on $M_\iota(\mathbb{R})$.
3. **Compact unit slice (`Matrix.centeredPosSemidefUnit`)**: closedness of
   $\mathcal{O}_\iota(\mathbb{R})$, compactness of $\{Q \in \mathcal{O}_\iota(\mathbb{R}) \mid
   \mathrm{pos}(Q) = 1\}$, and nonemptiness whenever $|\iota| \ge 2$.
4. **Distorted quadratic forms (`Metric.distortedQuad`)**: scaling, $C = 1$ reduction to the
   standard quadratic form (and `Metric.pDistLin` on rank-one zero-sum matrices), monotonicity and
   strict monotonicity in $C$, and joint continuity in $(p, C, Q)$.

## Main declarations

* `Matrix.IsCenteredPosSemidef`, `Matrix.isCenteredPosSemidef_def`,
  `Matrix.isCenteredPosSemidef_iff`, `Matrix.IsCenteredPosSemidef.abs_entry_le_sqrt_diag`,
  `Matrix.IsCenteredPosSemidef.sum_vecMulVec_decomp`,
  `Matrix.IsCenteredPosSemidef.exists_sum_vecMulVec`,
  `Matrix.IsCenteredPosSemidef.exists_offDiag_neg_of_ne_zero`,
  `Matrix.IsCenteredPosSemidef.mulVec_eq_zero_iff_dotProduct_eq_zero`,
  `Matrix.IsCenteredPosSemidef.norm_entry_le_trace`.
* `Matrix.posEntrySum`, `Matrix.negEntrySum`, `Matrix.posEntrySum_add_negEntrySum`,
  `Matrix.IsCenteredPosSemidef.posEntrySum_add_negEntrySum_eq_zero`,
  `Matrix.IsCenteredPosSemidef.posEntrySum_eq_zero_iff`,
  `Matrix.IsCenteredPosSemidef.abs_entry_le_posEntrySum`,
  `Matrix.continuous_posEntrySum`, `Matrix.continuous_negEntrySum`.
* `Matrix.centeredPosSemidefUnit`, `Matrix.isClosed_isCenteredPosSemidef`,
  `Matrix.isCompact_centeredPosSemidefUnit`, `Matrix.nonempty_centeredPosSemidefUnit`.
* `Metric.distortedQuad`, `Metric.distortedQuad_one`, `Metric.distortedQuad_mono`,
  `Metric.distortedQuad_strict_mono`, `Metric.continuous_distortedQuad`,
  `Metric.continuous_distortedQuad_uncurry`.

## References

* Gavin Robertson, *Negative type and bi-lipschitz embeddings into Hilbert space*,
  arXiv:2309.16070 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Topology

/-! ### Centered Positive Semidefinite Matrices -/

namespace Matrix

section CenteredPosSemidef

/-- A real square matrix $Q \in M_\iota(\mathbb{R})$ is **centered positive semidefinite**
($Q \in \mathcal{O}_\iota(\mathbb{R})$) if it is positive semidefinite and all of its row sums
vanish: $\sum_{j \in \iota} Q_{ij} = 0$ for every $i \in \iota$. -/
def IsCenteredPosSemidef {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) : Prop :=
  Q.PosSemidef ∧ ∀ i : ι, ∑ j : ι, Q i j = 0

/-- Definitional unfolding of `Matrix.IsCenteredPosSemidef`. -/
theorem isCenteredPosSemidef_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) :
    IsCenteredPosSemidef Q = (Q.PosSemidef ∧ ∀ i : ι, ∑ j : ι, Q i j = 0) := by rfl

/-- Characterization of `Matrix.IsCenteredPosSemidef`. -/
@[simp, grind =]
theorem isCenteredPosSemidef_iff {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} :
    IsCenteredPosSemidef Q ↔ Q.PosSemidef ∧ ∀ i : ι, ∑ j : ι, Q i j = 0 := by rfl

private lemma posSemidef_two_var_quad_nonneg {ι : Type*} [Finite ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (i j : ι) (a b : ℝ) :
    0 ≤ a ^ 2 * Q i i + 2 * a * b * Q i j + b ^ 2 * Q j j := by
  classical
  have := Fintype.ofFinite ι
  let x : ι → ℝ := a • Pi.single i 1 + b • Pi.single j 1
  have hsymm : Q j i = Q i j := (isHermitian_iff_isSymm.mp hQ.isHermitian).apply i j
  have hx := hQ.dotProduct_mulVec_nonneg x
  have hdot : star x ⬝ᵥ (Q *ᵥ x) = a ^ 2 * Q i i + 2 * a * b * Q i j + b ^ 2 * Q j j := by
    simp only [x, star_trivial, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      mulVec_add, mulVec_smul, smul_eq_mul, single_dotProduct, mulVec_single_one, col_apply,
      one_mul]
    rw [hsymm]
    ring
  rwa [← hdot]

section Basic
variable {ι : Type*} [Fintype ι]

/-- A centered positive semidefinite matrix is positive semidefinite. -/
theorem IsCenteredPosSemidef.posSemidef {Q : Matrix ι ι ℝ} (hQ : IsCenteredPosSemidef Q) :
    Q.PosSemidef :=
  hQ.1

/-- Every row sum of a centered positive semidefinite matrix vanishes. -/
theorem IsCenteredPosSemidef.row_sum {Q : Matrix ι ι ℝ} (hQ : IsCenteredPosSemidef Q) (i : ι) :
    ∑ j : ι, Q i j = 0 :=
  hQ.2 i

/-- Every real centered positive semidefinite matrix is symmetric ($Q^T = Q$). -/
theorem IsCenteredPosSemidef.isSymm {Q : Matrix ι ι ℝ} (hQ : IsCenteredPosSemidef Q) :
    Q.IsSymm :=
  isHermitian_iff_isSymm.mp hQ.posSemidef.isHermitian

/-- Every column sum of a centered positive semidefinite matrix vanishes. -/
theorem IsCenteredPosSemidef.col_sum {Q : Matrix ι ι ℝ} (hQ : IsCenteredPosSemidef Q) (j : ι) :
    ∑ i : ι, Q i j = 0 :=
  (Finset.sum_congr rfl fun i _ ↦ hQ.isSymm.apply j i).trans (hQ.row_sum j)

/-- Applying a centered positive semidefinite matrix to the all-ones vector gives zero. -/
theorem IsCenteredPosSemidef.mulVec_one {Q : Matrix ι ι ℝ} (hQ : IsCenteredPosSemidef Q) :
    Q *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i
  simpa [mulVec, dotProduct] using hQ.row_sum i

/-- Every diagonal entry of a centered positive semidefinite matrix is nonnegative. -/
theorem IsCenteredPosSemidef.diag_nonneg {Q : Matrix ι ι ℝ} (hQ : IsCenteredPosSemidef Q)
    (i : ι) : 0 ≤ Q i i :=
  hQ.posSemidef.diag_nonneg

/-- Cauchy--Schwarz entry bound in squared form: $Q_{ij}^2 \le Q_{ii} Q_{jj}$. -/
theorem IsCenteredPosSemidef.sq_entry_le {Q : Matrix ι ι ℝ} (hQ : IsCenteredPosSemidef Q)
    (i j : ι) : Q i j ^ 2 ≤ Q i i * Q j j := by
  rcases (hQ.diag_nonneg j).eq_or_lt with hj0 | hjpos
  · have hij : Q i j = 0 := by
      by_contra hne
      have hquad := posSemidef_two_var_quad_nonneg hQ.posSemidef i j 1 (-(Q i i + 1) / (2 * Q i j))
      rw [← hj0, mul_zero, add_zero, one_pow, one_mul, mul_one] at hquad
      have hdiv : 2 * (-(Q i i + 1) / (2 * Q i j)) * Q i j = -(Q i i + 1) := by
        field_simp [hne]
      rw [hdiv] at hquad
      linarith
    rw [hij, ← hj0]
    simp
  · have hquad := posSemidef_two_var_quad_nonneg hQ.posSemidef i j (Q j j) (-Q i j)
    have hfac : Q j j ^ 2 * Q i i + 2 * Q j j * (-Q i j) * Q i j + (-Q i j) ^ 2 * Q j j =
        Q j j * (Q i i * Q j j - Q i j ^ 2) := by ring
    rw [hfac] at hquad
    linarith [nonneg_of_mul_nonneg_right hquad hjpos]

/-- Cauchy--Schwarz entry bound: $|Q_{ij}| \le \sqrt{Q_{ii} Q_{jj}}$. -/
theorem IsCenteredPosSemidef.abs_entry_le_sqrt_diag {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) (i j : ι) : |Q i j| ≤ Real.sqrt (Q i i * Q j j) :=
  Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hQ.sq_entry_le i j)

/-- Arithmetic-mean entry bound: $|Q_{ij}| \le (Q_{ii} + Q_{jj}) / 2$. -/
theorem IsCenteredPosSemidef.abs_entry_le_half_add_diag {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) (i j : ι) : |Q i j| ≤ (Q i i + Q j j) / 2 := by
  have hpos := posSemidef_two_var_quad_nonneg hQ.posSemidef i j 1 1
  have hneg := posSemidef_two_var_quad_nonneg hQ.posSemidef i j 1 (-1)
  rw [abs_le]
  constructor <;> linarith

/-- The zero matrix is centered positive semidefinite. -/
theorem IsCenteredPosSemidef.zero : IsCenteredPosSemidef (0 : Matrix ι ι ℝ) :=
  ⟨PosSemidef.zero, fun _ ↦ by simp⟩

/-- Centered positive semidefinite matrices are closed under addition. -/
theorem IsCenteredPosSemidef.add {P Q : Matrix ι ι ℝ} (hP : IsCenteredPosSemidef P)
    (hQ : IsCenteredPosSemidef Q) : IsCenteredPosSemidef (P + Q) :=
  ⟨hP.posSemidef.add hQ.posSemidef, fun i ↦ by
    simp only [Matrix.add_apply, Finset.sum_add_distrib, hP.row_sum i, hQ.row_sum i, add_zero]⟩

/-- Centered positive semidefinite matrices are closed under nonnegative scalar multiplication. -/
theorem IsCenteredPosSemidef.smul {c : ℝ} (hc : 0 ≤ c) {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) : IsCenteredPosSemidef (c • Q) :=
  ⟨hQ.posSemidef.smul hc, fun i ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hQ.row_sum i, mul_zero]⟩

/-- Finite sums of centered positive semidefinite matrices are centered positive semidefinite. -/
theorem IsCenteredPosSemidef.sum {κ : Type*} (s : Finset κ) {Q : κ → Matrix ι ι ℝ}
    (hQ : ∀ k ∈ s, IsCenteredPosSemidef (Q k)) : IsCenteredPosSemidef (∑ k ∈ s, Q k) :=
  ⟨posSemidef_sum s fun k hk ↦ (hQ k hk).posSemidef, fun i ↦ by
    simp_rw [Matrix.sum_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k hk ↦ (hQ k hk).row_sum i⟩

/-- Any rank-one matrix $(\xi_i \xi_j)_{i, j}$ built from a zero-sum vector $\xi$ is centered
positive semidefinite. -/
theorem IsCenteredPosSemidef.of_vecMulVec {ξ : ι → ℝ} (hξ : ∑ i : ι, ξ i = 0) :
    IsCenteredPosSemidef (Matrix.of (fun i j ↦ ξ i * ξ j)) := by
  have heq : Matrix.of (fun i j ↦ ξ i * ξ j) = vecMulVec ξ (star ξ) := by
    ext i j
    simp [vecMulVec_apply]
  exact ⟨heq ▸ posSemidef_vecMulVec_self_star ξ, fun i ↦ by
    simp only [of_apply, ← Finset.mul_sum, hξ, mul_zero]⟩

/-- Transport of centered positive semidefiniteness along an index equivalence. -/
theorem IsCenteredPosSemidef.equiv_reindex {κ : Type*} [Fintype κ] {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) (e : ι ≃ κ) : IsCenteredPosSemidef (Matrix.reindex e e Q) := by
  refine ⟨(posSemidef_submatrix_equiv e.symm).mpr hQ.posSemidef, fun k ↦ ?_⟩
  simp only [reindex_apply]
  exact (e.symm.sum_comp fun j ↦ Q (e.symm k) j).trans (hQ.row_sum (e.symm k))

/-- Equivalence invariance of `Matrix.IsCenteredPosSemidef` under reindexing. -/
theorem isCenteredPosSemidef_reindex_iff {κ : Type*} [Fintype κ] {Q : Matrix ι ι ℝ} (e : ι ≃ κ) :
    IsCenteredPosSemidef (Matrix.reindex e e Q) ↔ IsCenteredPosSemidef Q :=
  ⟨fun h ↦ by simpa using h.equiv_reindex e.symm, fun h ↦ h.equiv_reindex e⟩

/-- Explicit rank-one spectral decomposition of a centered positive semidefinite matrix $Q$ over
`Fin (Fintype.card {k : ι // 0 < hQ.posSemidef.isHermitian.eigenvalues k})`. -/
theorem IsCenteredPosSemidef.sum_vecMulVec_decomp [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) :
    ∃ ξ : Fin (Fintype.card {k : ι // 0 < hQ.posSemidef.isHermitian.eigenvalues k}) → ι → ℝ,
      (∀ k, ∑ i : ι, ξ k i = 0) ∧
      (∀ k, ξ k ≠ 0) ∧
      Q = ∑ k, Matrix.of (fun i j ↦ ξ k i * ξ k j) := by
  let hH : Q.IsHermitian := hQ.posSemidef.isHermitian
  let μ : ι → ℝ := hH.eigenvalues
  let v : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := hH.eigenvectorBasis
  have hsum_v (k : ι) (hk : 0 < μ k) : ∑ i : ι, (v k).ofLp i = 0 := by
    have heig : Q *ᵥ ⇑(v k) = μ k • ⇑(v k) := hH.mulVec_eigenvectorBasis k
    have h0 : ∑ i : ι, (Q *ᵥ ⇑(v k)) i = 0 := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul, hQ.col_sum j, zero_mul]
    have h1 : ∑ i : ι, (Q *ᵥ ⇑(v k)) i = μ k * ∑ i : ι, (v k).ofLp i := by
      simp only [heig, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_left_cancel₀ hk.ne' (h1.symm.trans (h0.trans (mul_zero (μ k)).symm))
  let S := {k : ι // 0 < μ k}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let ξ : Fin (Fintype.card S) → ι → ℝ := fun r i ↦
    Real.sqrt (μ (e r).val) * (v (e r).val).ofLp i
  refine ⟨ξ, fun r ↦ ?_, fun r ↦ ?_, ?_⟩
  · simp only [ξ, ← Finset.mul_sum, hsum_v (e r).val (e r).property, mul_zero]
  · intro hzero
    have hsqrt_pos : 0 < Real.sqrt (μ (e r).val) := Real.sqrt_pos.mpr (e r).property
    have hv_zero : v (e r).val = 0 := by
      ext i
      have hi := congr_fun hzero i
      simp only [ξ, Pi.zero_apply, mul_eq_zero] at hi
      exact hi.resolve_left hsqrt_pos.ne'
    exact (v.orthonormal.ne_zero (e r).val) hv_zero
  · ext i j
    have hspec : Q i j = ∑ k : ι, μ k * ((v k).ofLp i * (v k).ofLp j) := by
      conv_lhs => rw [hH.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, diagonal_apply,
        Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, star_apply,
        IsHermitian.eigenvectorUnitary_apply, star_trivial, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change _ = μ k * (⇑(v k) i * ⇑(v k) j)
      ring
    have hfilt : (∑ k : ι, μ k * ((v k).ofLp i * (v k).ofLp j)) =
        ∑ k : S, μ k.val * ((v k.val).ofLp i * (v k.val).ofLp j) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun k ↦ 0 < μ k)
        (fun k ↦ μ k * ((v k).ofLp i * (v k).ofLp j))]
      have hrest : (∑ k : {k : ι // ¬ 0 < μ k}, μ k.val * ((v k.val).ofLp i *
          (v k.val).ofLp j)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hk0 : μ k.val = 0 :=
            le_antisymm (not_lt.mp k.property) (hQ.posSemidef.eigenvalues_nonneg k.val)
          simp [hk0]
      rw [hrest, add_zero]
    rw [hspec, hfilt, ← e.sum_comp (fun k : S ↦ μ k.val * ((v k.val).ofLp i * (v k.val).ofLp j)),
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [of_apply, ξ]
    have hsq : Real.sqrt (μ (e r).val) * Real.sqrt (μ (e r).val) = μ (e r).val :=
      Real.mul_self_sqrt (e r).property.le
    calc μ (e r).val * ((v (e r).val).ofLp i * (v (e r).val).ofLp j)
        = (Real.sqrt (μ (e r).val) * Real.sqrt (μ (e r).val)) *
            ((v (e r).val).ofLp i * (v (e r).val).ofLp j) := by rw [hsq]
      _ = (Real.sqrt (μ (e r).val) * (v (e r).val).ofLp i) *
            (Real.sqrt (μ (e r).val) * (v (e r).val).ofLp j) := by ring

/-- Every centered positive semidefinite matrix decomposes as a finite sum of nonzero centered
rank-one matrices. -/
theorem IsCenteredPosSemidef.exists_sum_vecMulVec {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) :
    ∃ (r : ℕ) (ξ : Fin r → ι → ℝ),
      (∀ k, ∑ i : ι, ξ k i = 0) ∧
      (∀ k, ξ k ≠ 0) ∧
      Q = ∑ k : Fin r, Matrix.of (fun i j ↦ ξ k i * ξ k j) := by
  classical
  obtain ⟨ξ, hsum, hne, hQeq⟩ := hQ.sum_vecMulVec_decomp
  exact ⟨_, ξ, hsum, hne, hQeq⟩

/-- Every nonzero centered positive semidefinite matrix decomposes as a nonempty finite sum of
nonzero centered rank-one matrices. -/
theorem IsCenteredPosSemidef.exists_sum_vecMulVec_of_ne_zero {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) (hne : Q ≠ 0) :
    ∃ (r : ℕ) (ξ : Fin (r + 1) → ι → ℝ),
      (∀ k, ∑ i : ι, ξ k i = 0) ∧
      (∀ k, ξ k ≠ 0) ∧
      Q = ∑ k : Fin (r + 1), Matrix.of (fun i j ↦ ξ k i * ξ k j) := by
  obtain ⟨r, ξ, hsum, hξne, hQeq⟩ := hQ.exists_sum_vecMulVec
  cases r with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hQeq
    exact (hne hQeq).elim
  | succ m => exact ⟨m, ξ, hsum, hξne, hQeq⟩

/-- A diagonal entry $Q_{ii}$ of a centered positive semidefinite matrix vanishes if and only if
the entire $i$-th row vanishes. -/
theorem IsCenteredPosSemidef.diag_eq_zero_iff {Q : Matrix ι ι ℝ} (hQ : IsCenteredPosSemidef Q)
    (i : ι) : Q i i = 0 ↔ ∀ j : ι, Q i j = 0 := by
  refine ⟨fun hii j ↦ ?_, fun h ↦ h i⟩
  have hsq : Q i j ^ 2 ≤ 0 := by simpa [hii] using hQ.sq_entry_le i j
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

/-- Every nonzero centered positive semidefinite matrix has a strictly positive diagonal entry. -/
theorem IsCenteredPosSemidef.exists_diag_pos_of_ne_zero {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) (hne : Q ≠ 0) : ∃ i : ι, 0 < Q i i := by
  by_contra hnot
  push Not at hnot
  have hdiag : ∀ i : ι, Q i i = 0 := fun i ↦ le_antisymm (hnot i) (hQ.diag_nonneg i)
  exact hne (ext fun i j ↦ (hQ.diag_eq_zero_iff i).mp (hdiag i) j)

/-- Every nonzero centered positive semidefinite matrix has a strictly negative off-diagonal
entry. -/
theorem IsCenteredPosSemidef.exists_offDiag_neg_of_ne_zero {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) (hne : Q ≠ 0) : ∃ i j : ι, i ≠ j ∧ Q i j < 0 := by
  classical
  obtain ⟨i, hi⟩ := hQ.exists_diag_pos_of_ne_zero hne
  have hsum : Q i i + ∑ j ∈ Finset.univ.erase i, Q i j = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hQ.row_sum i
  have hneg : ∑ j ∈ Finset.univ.erase i, Q i j < 0 := by linarith
  by_contra hnot
  push Not at hnot
  have hge : 0 ≤ ∑ j ∈ Finset.univ.erase i, Q i j :=
    Finset.sum_nonneg fun j hj ↦ hnot i j (Finset.ne_of_mem_erase hj).symm
  exact hneg.not_ge hge

/-- For a centered positive semidefinite matrix $Q$, $Q \xi = 0$ if and only if
$\xi \cdot (Q \xi) = 0$. -/
theorem IsCenteredPosSemidef.mulVec_eq_zero_iff_dotProduct_eq_zero {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) {ξ : ι → ℝ} : Q *ᵥ ξ = 0 ↔ ξ ⬝ᵥ (Q *ᵥ ξ) = 0 := by
  simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_zero_iff.symm

/-- The trace of a centered positive semidefinite matrix equals the sum of its diagonal
entries. -/
theorem IsCenteredPosSemidef.trace_eq_sum_diag {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) : Q.trace = ∑ i : ι, Q i i := by
  cases hQ; rfl

/-- Every entry of a centered positive semidefinite matrix is bounded in absolute value by its
trace. -/
theorem IsCenteredPosSemidef.norm_entry_le_trace {Q : Matrix ι ι ℝ} (hQ : IsCenteredPosSemidef Q)
    (i j : ι) : |Q i j| ≤ Q.trace := by
  have hi : Q i i ≤ Q.trace :=
    Finset.single_le_sum (fun k _ ↦ hQ.diag_nonneg k) (Finset.mem_univ i)
  have hj : Q j j ≤ Q.trace :=
    Finset.single_le_sum (fun k _ ↦ hQ.diag_nonneg k) (Finset.mem_univ j)
  linarith [hQ.abs_entry_le_half_add_diag i j]

end Basic

end CenteredPosSemidef

/-! ### Entrywise Positive and Negative Sums -/

section EntrySums

/-- The sum of all strictly positive entries of a real square matrix $Q$:
$\mathrm{pos}(Q) = \sum_{Q_{ij} > 0} Q_{ij}$. -/
noncomputable def posEntrySum {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, if 0 < Q i j then Q i j else 0

/-- The sum of all strictly negative entries of a real square matrix $Q$:
$\mathrm{neg}(Q) = \sum_{Q_{ij} < 0} Q_{ij}$. -/
noncomputable def negEntrySum {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, if Q i j < 0 then Q i j else 0

/-- Definitional unfolding of `Matrix.posEntrySum`. -/
theorem posEntrySum_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) :
    posEntrySum Q = ∑ i : ι, ∑ j : ι, if 0 < Q i j then Q i j else 0 := by rfl

/-- Definitional unfolding of `Matrix.negEntrySum`. -/
theorem negEntrySum_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) :
    negEntrySum Q = ∑ i : ι, ∑ j : ι, if Q i j < 0 then Q i j else 0 := by rfl

section EntrySumProps
variable {ι : Type*} [Fintype ι]

/-- `Matrix.posEntrySum` vanishes on the zero matrix. -/
@[simp, grind =]
theorem posEntrySum_zero : posEntrySum (0 : Matrix ι ι ℝ) = 0 := by
  simp [posEntrySum_def]

/-- `Matrix.negEntrySum` vanishes on the zero matrix. -/
@[simp, grind =]
theorem negEntrySum_zero : negEntrySum (0 : Matrix ι ι ℝ) = 0 := by
  simp [negEntrySum_def]

/-- `Matrix.posEntrySum` is always nonnegative. -/
@[simp]
theorem posEntrySum_nonneg (Q : Matrix ι ι ℝ) : 0 ≤ posEntrySum Q :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs with h
    · exact h.le
    · exact le_rfl

/-- `Matrix.negEntrySum` is always nonpositive. -/
@[simp]
theorem negEntrySum_nonpos (Q : Matrix ι ι ℝ) : negEntrySum Q ≤ 0 :=
  Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ by
    split_ifs with h
    · exact h.le
    · exact le_rfl

private lemma ite_pos_mul_smul {c : ℝ} (hc : 0 < c) (x d : ℝ) :
    (if 0 < c * x then d * (c * x) else 0) = c * (if 0 < x then d * x else 0) := by
  rcases lt_or_ge 0 x with hx | hx
  · simp [hx, mul_pos hc hx]; ring
  · have hcx : ¬ 0 < c * x := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le hx)
    simp [hx.not_gt, hcx]

private lemma ite_neg_mul_smul {c : ℝ} (hc : 0 < c) (x d : ℝ) :
    (if c * x < 0 then d * (c * x) else 0) = c * (if x < 0 then d * x else 0) := by
  rcases lt_or_ge x 0 with hx | hx
  · simp [hx, mul_neg_of_pos_of_neg hc hx]; ring
  · have hcx : ¬ c * x < 0 := not_lt.mpr (mul_nonneg hc.le hx)
    simp [hx.not_gt, hcx]

/-- Nonnegative homogeneity of `Matrix.posEntrySum`. -/
@[simp, grind =]
theorem posEntrySum_smul {c : ℝ} (hc : 0 ≤ c) (Q : Matrix ι ι ℝ) :
    posEntrySum (c • Q) = c * posEntrySum Q := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · simp only [posEntrySum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simpa only [Matrix.smul_apply, smul_eq_mul, one_mul] using ite_pos_mul_smul hcpos (Q i j) 1

/-- Nonnegative homogeneity of `Matrix.negEntrySum`. -/
@[simp, grind =]
theorem negEntrySum_smul {c : ℝ} (hc : 0 ≤ c) (Q : Matrix ι ι ℝ) :
    negEntrySum (c • Q) = c * negEntrySum Q := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · simp only [negEntrySum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simpa only [Matrix.smul_apply, smul_eq_mul, one_mul] using ite_neg_mul_smul hcpos (Q i j) 1

/-- Reindexing invariance of `Matrix.posEntrySum`. -/
theorem posEntrySum_reindex {κ : Type*} [Fintype κ] (e : ι ≃ κ) (Q : Matrix ι ι ℝ) :
    posEntrySum (Matrix.reindex e e Q) = posEntrySum Q := by
  simp only [posEntrySum_def, reindex_apply, submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun i ↦ Fintype.sum_equiv e.symm _ _ fun j ↦ rfl

/-- Reindexing invariance of `Matrix.negEntrySum`. -/
theorem negEntrySum_reindex {κ : Type*} [Fintype κ] (e : ι ≃ κ) (Q : Matrix ι ι ℝ) :
    negEntrySum (Matrix.reindex e e Q) = negEntrySum Q := by
  simp only [negEntrySum_def, reindex_apply, submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun i ↦ Fintype.sum_equiv e.symm _ _ fun j ↦ rfl

/-- Decomposition of the total entry sum into positive and negative parts. -/
theorem posEntrySum_add_negEntrySum (Q : Matrix ι ι ℝ) :
    posEntrySum Q + negEntrySum Q = ∑ i : ι, ∑ j : ι, Q i j := by
  simp only [posEntrySum_def, negEntrySum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (Q i j) 0 with hlt | heq | hgt
  · simp [hlt, hlt.not_gt]
  · simp [heq]
  · simp [hgt, hgt.not_gt]

/-- For a centered positive semidefinite matrix, $\mathrm{pos}(Q) + \mathrm{neg}(Q) = 0$. -/
theorem IsCenteredPosSemidef.posEntrySum_add_negEntrySum_eq_zero {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) : posEntrySum Q + negEntrySum Q = 0 := by
  rw [posEntrySum_add_negEntrySum]
  exact Finset.sum_eq_zero fun i _ ↦ hQ.row_sum i

/-- For a centered positive semidefinite matrix, $\mathrm{neg}(Q) = -\mathrm{pos}(Q)$. -/
theorem IsCenteredPosSemidef.negEntrySum_eq_neg_posEntrySum {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) : negEntrySum Q = -posEntrySum Q :=
  eq_neg_of_add_eq_zero_right hQ.posEntrySum_add_negEntrySum_eq_zero

private lemma sum_lt_zero_of_nonpos {α : Type*} (s : Finset α) {f : α → ℝ}
    (hle : ∀ a ∈ s, f a ≤ 0) {a₀ : α} (ha₀ : a₀ ∈ s) (hlt : f a₀ < 0) :
    ∑ a ∈ s, f a < 0 := by
  simpa using Finset.sum_lt_sum hle ⟨a₀, ha₀, hlt⟩

/-- A nonzero centered positive semidefinite matrix has strictly negative `negEntrySum`. -/
theorem IsCenteredPosSemidef.negEntrySum_neg_of_ne_zero {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) (hne : Q ≠ 0) : negEntrySum Q < 0 := by
  obtain ⟨i₀, j₀, _, hij⟩ := hQ.exists_offDiag_neg_of_ne_zero hne
  have hle : ∀ i ∈ (Finset.univ : Finset ι),
      (∑ j : ι, if Q i j < 0 then Q i j else 0) ≤ 0 := fun i _ ↦
    Finset.sum_nonpos fun j _ ↦ by split_ifs with h <;> [exact h.le; exact le_rfl]
  have hi₀ : (∑ j : ι, if Q i₀ j < 0 then Q i₀ j else 0) < 0 := by
    have hj_le : ∀ j ∈ (Finset.univ : Finset ι), (if Q i₀ j < 0 then Q i₀ j else 0) ≤ 0 :=
      fun j _ ↦ by split_ifs with h <;> [exact h.le; exact le_rfl]
    exact sum_lt_zero_of_nonpos Finset.univ hj_le (Finset.mem_univ j₀) (by simp [hij])
  exact sum_lt_zero_of_nonpos Finset.univ hle (Finset.mem_univ i₀) hi₀

/-- A nonzero centered positive semidefinite matrix has strictly positive `posEntrySum`. -/
theorem IsCenteredPosSemidef.posEntrySum_pos_of_ne_zero {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) (hne : Q ≠ 0) : 0 < posEntrySum Q := by
  have hneg := hQ.negEntrySum_neg_of_ne_zero hne
  linarith [hQ.posEntrySum_add_negEntrySum_eq_zero]

/-- A centered positive semidefinite matrix has $\mathrm{pos}(Q) = 0$ if and only if $Q = 0$. -/
@[grind =]
theorem IsCenteredPosSemidef.posEntrySum_eq_zero_iff {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) : posEntrySum Q = 0 ↔ Q = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  by_contra hne
  exact (hQ.posEntrySum_pos_of_ne_zero hne).ne' h0

/-- A centered positive semidefinite matrix has $\mathrm{neg}(Q) = 0$ if and only if $Q = 0$. -/
@[grind =]
theorem IsCenteredPosSemidef.negEntrySum_eq_zero_iff {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) : negEntrySum Q = 0 ↔ Q = 0 := by
  rw [hQ.negEntrySum_eq_neg_posEntrySum, neg_eq_zero, hQ.posEntrySum_eq_zero_iff]

/-- The trace of a centered positive semidefinite matrix is bounded above by `posEntrySum Q`. -/
theorem IsCenteredPosSemidef.trace_le_posEntrySum {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) : Q.trace ≤ posEntrySum Q := by
  rw [hQ.trace_eq_sum_diag, posEntrySum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiag : Q i i = if 0 < Q i i then Q i i else 0 := by
    rcases (hQ.diag_nonneg i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · simp [hpos]
  rw [hdiag]
  exact Finset.single_le_sum (f := fun j ↦ if 0 < Q i j then Q i j else 0)
    (fun j _ ↦ by split_ifs with h <;> [exact h.le; exact le_rfl]) (Finset.mem_univ i)

/-- Every entry of a centered positive semidefinite matrix satisfies
$|Q_{ij}| \le \mathrm{pos}(Q)$. -/
theorem IsCenteredPosSemidef.abs_entry_le_posEntrySum {Q : Matrix ι ι ℝ}
    (hQ : IsCenteredPosSemidef Q) (i j : ι) : |Q i j| ≤ posEntrySum Q :=
  (hQ.norm_entry_le_trace i j).trans hQ.trace_le_posEntrySum

/-- Continuity of `Matrix.posEntrySum` on `Matrix ι ι ℝ`. -/
@[continuity, fun_prop]
theorem continuous_posEntrySum : Continuous (posEntrySum (ι := ι)) := by
  have heq : posEntrySum (ι := ι) = fun Q ↦ ∑ i : ι, ∑ j : ι, max (Q i j) 0 := by
    ext Q
    rw [posEntrySum_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_or_ge 0 (Q i j) with h | h
    · simp [h, max_eq_left h.le]
    · simp [h.not_gt, max_eq_right h]
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp (continuous_apply i)).max continuous_const

/-- Continuity of `Matrix.negEntrySum` on `Matrix ι ι ℝ`. -/
@[continuity, fun_prop]
theorem continuous_negEntrySum : Continuous (negEntrySum (ι := ι)) := by
  have heq : negEntrySum (ι := ι) = fun Q ↦ ∑ i : ι, ∑ j : ι, min (Q i j) 0 := by
    ext Q
    rw [negEntrySum_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_or_ge (Q i j) 0 with h | h
    · simp [h, min_eq_left h.le]
    · simp [h.not_gt, min_eq_right h]
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp (continuous_apply i)).min continuous_const

end EntrySumProps

end EntrySums

/-! ### Compact Unit Slice of Centered Positive Semidefinite Matrices -/

section UnitSlice

/-- The normalized unit slice
$\{Q \in \mathcal{O}_\iota(\mathbb{R}) \mid \mathrm{pos}(Q) = 1\}$. -/
def centeredPosSemidefUnit (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℝ) :=
  {Q | IsCenteredPosSemidef Q ∧ posEntrySum Q = 1}

/-- Definitional unfolding of `Matrix.centeredPosSemidefUnit`. -/
theorem centeredPosSemidefUnit_def (ι : Type*) [Fintype ι] :
    centeredPosSemidefUnit ι = {Q | IsCenteredPosSemidef Q ∧ posEntrySum Q = 1} := by rfl

/-- Membership characterization for `Matrix.centeredPosSemidefUnit`. -/
@[simp, grind =]
theorem mem_centeredPosSemidefUnit_iff {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} :
    Q ∈ centeredPosSemidefUnit ι ↔ IsCenteredPosSemidef Q ∧ posEntrySum Q = 1 := by rfl

/-- The set of centered positive semidefinite matrices is closed in `Matrix ι ι ℝ`. -/
theorem isClosed_isCenteredPosSemidef (ι : Type*) [Fintype ι] :
    IsClosed {Q : Matrix ι ι ℝ | IsCenteredPosSemidef Q} := by
  have heq : {Q : Matrix ι ι ℝ | IsCenteredPosSemidef Q} =
      {Q : Matrix ι ι ℝ | Q.PosSemidef} ∩ ⋂ i : ι, {Q : Matrix ι ι ℝ | ∑ j : ι, Q i j = 0} := by
    ext Q
    simp [isCenteredPosSemidef_iff]
  rw [heq]
  refine isClosed_setOfPred_posSemidef.inter (isClosed_iInter fun i ↦ ?_)
  refine isClosed_eq ?_ continuous_const
  exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp (continuous_apply i)

/-- The unit slice $\{Q \in \mathcal{O}_\iota(\mathbb{R}) \mid \mathrm{pos}(Q) = 1\}$ is compact
in `Matrix ι ι ℝ`. -/
theorem isCompact_centeredPosSemidefUnit (ι : Type*) [Fintype ι] :
    IsCompact (centeredPosSemidefUnit ι) := by
  have hclosed : IsClosed (centeredPosSemidefUnit ι) := by
    have heq : centeredPosSemidefUnit ι =
        {Q : Matrix ι ι ℝ | IsCenteredPosSemidef Q} ∩ (posEntrySum ⁻¹' {1}) := by
      ext Q
      simp [mem_centeredPosSemidefUnit_iff]
    rw [heq]
    exact (isClosed_isCenteredPosSemidef ι).inter
      (isClosed_singleton.preimage continuous_posEntrySum)
  have hsub : centeredPosSemidefUnit ι ⊆
      Set.pi Set.univ fun _ : ι ↦ Set.pi Set.univ fun _ : ι ↦ Set.Icc (-1 : ℝ) 1 := by
    intro Q hQ i _ j _
    rw [mem_centeredPosSemidefUnit_iff] at hQ
    rw [Set.mem_Icc, ← abs_le, ← hQ.2]
    exact hQ.1.abs_entry_le_posEntrySum i j
  have hbox : IsCompact
      (Set.pi Set.univ fun _ : ι ↦ Set.pi Set.univ fun _ : ι ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset hclosed hsub

/-- When $\iota$ is nontrivial ($|\iota| \ge 2$), the unit slice `Matrix.centeredPosSemidefUnit ι`
is nonempty. -/
theorem nonempty_centeredPosSemidefUnit (ι : Type*) [Fintype ι] [Nontrivial ι] :
    (centeredPosSemidefUnit ι).Nonempty := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let v := Metric.pairZeroSumVec a b
  let Q₀ : Matrix ι ι ℝ := Matrix.of fun i j ↦ v.ofLp i * v.ofLp j
  have hQ₀ : IsCenteredPosSemidef Q₀ :=
    IsCenteredPosSemidef.of_vecMulVec
      (EuclideanSpace.mem_zeroSumSubmodule_iff.mp (Metric.pairZeroSumVec_mem_zeroSumSubmodule a b))
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    have ha := congr_fun (congr_fun h0 a) a
    simp [Q₀, v, Metric.ofLp_pairZeroSumVec_left hab] at ha
  have hpos : 0 < posEntrySum Q₀ := hQ₀.posEntrySum_pos_of_ne_zero hQ₀_ne
  refine ⟨(posEntrySum Q₀)⁻¹ • Q₀, ?_⟩
  rw [mem_centeredPosSemidefUnit_iff]
  exact ⟨hQ₀.smul (inv_nonneg.mpr hpos.le), by
    rw [posEntrySum_smul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩

/-- When $2 \le \mathrm{card}(\iota)$, the unit slice `Matrix.centeredPosSemidefUnit ι` is
nonempty. -/
theorem nonempty_centeredPosSemidefUnit_of_two_le_card {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) : (centeredPosSemidefUnit ι).Nonempty := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact nonempty_centeredPosSemidefUnit ι

end UnitSlice

end Matrix

/-! ### Distorted Quadratic Forms -/

namespace Metric

section DistortedQuad

/-- The $C$-distorted quadratic form associated with a kernel $d \colon \iota \times \iota \to
\mathbb{R}$, distortion parameter $C \in \mathbb{R}$, and matrix $Q \in M_\iota(\mathbb{R})$:
$$\sum_{Q_{ij} > 0} d(i, j)\, Q_{ij} + C^2 \sum_{Q_{ij} < 0} d(i, j)\, Q_{ij}.$$ -/
noncomputable def distortedQuad {ι : Type*} [Fintype ι] (d : ι → ι → ℝ) (C : ℝ)
    (Q : Matrix ι ι ℝ) : ℝ :=
  (∑ i : ι, ∑ j : ι, if 0 < Q i j then d i j * Q i j else 0) +
    C ^ 2 * (∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j * Q i j else 0)

/-- Definitional unfolding of `Metric.distortedQuad`. -/
theorem distortedQuad_def {ι : Type*} [Fintype ι] (d : ι → ι → ℝ) (C : ℝ) (Q : Matrix ι ι ℝ) :
    distortedQuad d C Q =
      (∑ i : ι, ∑ j : ι, if 0 < Q i j then d i j * Q i j else 0) +
        C ^ 2 * (∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j * Q i j else 0) := by rfl

section Props
variable {ι : Type*} [Fintype ι]

/-- `Metric.distortedQuad` vanishes at $Q = 0$. -/
@[simp, grind =]
theorem distortedQuad_zero (d : ι → ι → ℝ) (C : ℝ) :
    distortedQuad d C (0 : Matrix ι ι ℝ) = 0 := by
  simp [distortedQuad_def]

/-- Sign symmetry in the distortion parameter $C$. -/
@[simp]
theorem distortedQuad_neg_param (d : ι → ι → ℝ) (C : ℝ) (Q : Matrix ι ι ℝ) :
    distortedQuad d (-C) Q = distortedQuad d C Q := by
  simp [distortedQuad_def]

/-- Nonnegative homogeneity of `Metric.distortedQuad` in the matrix $Q$. -/
theorem distortedQuad_smul (d : ι → ι → ℝ) (C : ℝ) {c : ℝ} (hc : 0 ≤ c) (Q : Matrix ι ι ℝ) :
    distortedQuad d C (c • Q) = c * distortedQuad d C Q := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · have hpos : (∑ i : ι, ∑ j : ι, if 0 < (c • Q) i j then d i j * (c • Q) i j else 0) =
        c * ∑ i : ι, ∑ j : ι, if 0 < Q i j then d i j * Q i j else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa only [Matrix.smul_apply, smul_eq_mul] using
        Matrix.ite_pos_mul_smul hcpos (Q i j) (d i j)
    have hneg : (∑ i : ι, ∑ j : ι, if (c • Q) i j < 0 then d i j * (c • Q) i j else 0) =
        c * ∑ i : ι, ∑ j : ι, if Q i j < 0 then d i j * Q i j else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa only [Matrix.smul_apply, smul_eq_mul] using
        Matrix.ite_neg_mul_smul hcpos (Q i j) (d i j)
    rw [distortedQuad_def, distortedQuad_def, hpos, hneg]
    ring

/-- At distortion $C = 1$, `Metric.distortedQuad d 1 Q` reduces to the ordinary quadratic pairing
$\sum_{i, j} d(i, j) Q_{ij}$. -/
@[simp]
theorem distortedQuad_one (d : ι → ι → ℝ) (Q : Matrix ι ι ℝ) :
    distortedQuad d 1 Q = ∑ i : ι, ∑ j : ι, d i j * Q i j := by
  simp only [distortedQuad_def, one_pow, one_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (Q i j) 0 with hlt | heq | hgt
  · simp [hlt, hlt.not_gt]
  · simp [heq]
  · simp [hgt, hgt.not_gt]

/-- Reindexing invariance of `Metric.distortedQuad`. -/
theorem distortedQuad_reindex {κ : Type*} [Fintype κ] (e : ι ≃ κ) (d : κ → κ → ℝ) (C : ℝ)
    (Q : Matrix ι ι ℝ) :
    distortedQuad d C (Matrix.reindex e e Q) =
      distortedQuad (fun i j ↦ d (e i) (e j)) C Q := by
  simp only [distortedQuad_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  congr 1
  · exact Fintype.sum_equiv e.symm _ _ fun i ↦ Fintype.sum_equiv e.symm _ _ fun j ↦ by
      simp only [Equiv.apply_symm_apply]; rfl
  · congr 1
    exact Fintype.sum_equiv e.symm _ _ fun i ↦ Fintype.sum_equiv e.symm _ _ fun j ↦ by
      simp only [Equiv.apply_symm_apply]; rfl

/-- On a rank-one matrix $(\xi_i \xi_j)_{i, j}$, `Metric.distortedQuad d 1` equals
$\sum_{i, j} d(i, j) \xi_i \xi_j$. -/
theorem distortedQuad_one_vecMulVec (d : ι → ι → ℝ) (ξ : ι → ℝ) :
    distortedQuad d 1 (Matrix.of fun i j ↦ ξ i * ξ j) = ∑ i : ι, ∑ j : ι, d i j * ξ i * ξ j := by
  rw [distortedQuad_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.of_apply]
  ring

/-- On a finite pseudometric space $X$, `Metric.distortedQuad (distPow p) 1` evaluated on the
rank-one matrix $(\xi_x \xi_y)$ recovers $\langle D_p \xi, \xi \rangle$. -/
theorem distortedQuad_distPow_one_vecMulVec {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (p : ℝ) (ξ : EuclideanSpace ℝ X) :
    distortedQuad (distPow p) 1 (Matrix.of fun x y ↦ ξ.ofLp x * ξ.ofLp y) =
      ⟪pDistLin p X ξ, ξ⟫_ℝ := by
  rw [distortedQuad_one_vecMulVec, inner_pDistLin_self]

/-- Antitonicity of `Metric.distortedQuad` in the distortion parameter $C$: for a nonnegative
kernel $d$ and $0 \le C_1 \le C_2$, we have
$\mathrm{distortedQuad}(d, C_2, Q) \le \mathrm{distortedQuad}(d, C_1, Q)$. -/
theorem distortedQuad_mono {d : ι → ι → ℝ} (hd : ∀ i j : ι, 0 ≤ d i j) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (Q : Matrix ι ι ℝ) :
    distortedQuad d C₂ Q ≤ distortedQuad d C₁ Q := by
  rw [distortedQuad_def, distortedQuad_def]
  have hneg : ∑ i : ι, ∑ j : ι, (if Q i j < 0 then d i j * Q i j else 0) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ by
      split_ifs with h
      · exact mul_nonpos_of_nonneg_of_nonpos (hd i j) h.le
      · exact le_rfl
  have hsq : C₁ ^ 2 ≤ C₂ ^ 2 := by nlinarith
  nlinarith

/-- Strict antitonicity of `Metric.distortedQuad` in the distortion parameter $C$: when
$0 \le C_1 < C_2$, $Q \in \mathcal{O}_\iota(\mathbb{R})$ is nonzero, and $d(i, j) > 0$ for all
$i \neq j$, we have $\mathrm{distortedQuad}(d, C_2, Q) < \mathrm{distortedQuad}(d, C_1, Q)$. -/
theorem distortedQuad_strict_mono {d : ι → ι → ℝ} (hd : ∀ i j : ι, i ≠ j → 0 < d i j)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ < C₂) {Q : Matrix ι ι ℝ}
    (hQ : Q.IsCenteredPosSemidef) (hne : Q ≠ 0) :
    distortedQuad d C₂ Q < distortedQuad d C₁ Q := by
  obtain ⟨i₀, j₀, hij₀, hQij₀⟩ := hQ.exists_offDiag_neg_of_ne_zero hne
  have hterm_le (i j : ι) : (if Q i j < 0 then d i j * Q i j else 0) ≤ 0 := by
    split_ifs with h
    · rcases eq_or_ne i j with rfl | hij
      · exact absurd h (hQ.diag_nonneg i).not_gt
      · exact (mul_neg_of_pos_of_neg (hd i j hij) h).le
    · exact le_rfl
  have hi₀ : (∑ j : ι, if Q i₀ j < 0 then d i₀ j * Q i₀ j else 0) < 0 := by
    simpa using Finset.sum_lt_sum (g := fun _ : ι ↦ (0 : ℝ)) (fun j _ ↦ hterm_le i₀ j)
      ⟨j₀, Finset.mem_univ j₀, by simp [hQij₀, mul_neg_of_pos_of_neg (hd i₀ j₀ hij₀) hQij₀]⟩
  have hneg : ∑ i : ι, ∑ j : ι, (if Q i j < 0 then d i j * Q i j else 0) < 0 := by
    simpa using Finset.sum_lt_sum (g := fun _ : ι ↦ (0 : ℝ))
      (fun i _ ↦ Finset.sum_nonpos fun j _ ↦ hterm_le i j) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hsq : C₁ ^ 2 < C₂ ^ 2 := by nlinarith
  rw [distortedQuad_def, distortedQuad_def]
  nlinarith

/-- Continuity of `Metric.distortedQuad` along continuous families of kernels, distortion
parameters, and matrices. -/
theorem continuous_distortedQuad {α : Type*} [TopologicalSpace α] {d : α → ι → ι → ℝ}
    (hd : ∀ i j : ι, Continuous fun a ↦ d a i j) {C : α → ℝ} (hC : Continuous C)
    {Q : α → Matrix ι ι ℝ} (hQ : Continuous Q) :
    Continuous fun a ↦ distortedQuad (d a) (C a) (Q a) := by
  have heq : (fun a ↦ distortedQuad (d a) (C a) (Q a)) = fun a ↦
      (∑ i : ι, ∑ j : ι, d a i j * max (Q a i j) 0) +
        (C a) ^ 2 * (∑ i : ι, ∑ j : ι, d a i j * min (Q a i j) 0) := by
    ext a
    rw [distortedQuad_def]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy (Q a i j) 0 with hlt | heq0 | hgt
      · simp [hlt.not_gt, max_eq_right hlt.le]
      · simp [heq0]
      · simp [hgt, max_eq_left hgt.le]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy (Q a i j) 0 with hlt | heq0 | hgt
      · simp [hlt, min_eq_left hlt.le]
      · simp [heq0]
      · simp [hgt.not_gt, min_eq_right hgt.le]
  rw [heq]
  have hpos : Continuous fun a ↦ ∑ i : ι, ∑ j : ι, d a i j * max (Q a i j) 0 :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (hd i j).mul
        ((((continuous_apply j).comp (continuous_apply i)).comp hQ).max continuous_const)
  have hneg : Continuous fun a ↦ ∑ i : ι, ∑ j : ι, d a i j * min (Q a i j) 0 :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (hd i j).mul
        ((((continuous_apply j).comp (continuous_apply i)).comp hQ).min continuous_const)
  exact hpos.add ((hC.pow 2).mul hneg)

/-- Joint continuity of `(p, C, Q) ↦ distortedQuad (fun i j ↦ if d i j = 0 then 0 else d i j ^ p)
C Q` on $\mathbb{R} \times \mathbb{R} \times M_\iota(\mathbb{R})$. -/
theorem continuous_distortedQuad_uncurry (d : ι → ι → ℝ) :
    Continuous fun x : ℝ × ℝ × Matrix ι ι ℝ ↦
      distortedQuad (fun i j ↦ if d i j = 0 then 0 else d i j ^ x.1) x.2.1 x.2.2 := by
  refine continuous_distortedQuad (fun i j ↦ ?_) (continuous_fst.comp continuous_snd)
    (continuous_snd.comp continuous_snd)
  by_cases h : d i j = 0
  · simp only [h, ↓reduceIte, continuous_const]
  · simp only [h, ↓reduceIte]
    exact (Real.continuous_const_rpow h).comp continuous_fst

/-- Joint continuity of `(p, C, Q) ↦ distortedQuad (distPow p) C Q` on
$\mathbb{R} \times \mathbb{R} \times M_X(\mathbb{R})$ for any finite pseudometric space $X$. -/
theorem continuous_distortedQuad_distPow (X : Type*) [PseudoMetricSpace X] [Fintype X] :
    Continuous fun x : ℝ × ℝ × Matrix X X ℝ ↦ distortedQuad (distPow x.1) x.2.1 x.2.2 :=
  continuous_distortedQuad (fun x y ↦ (continuous_distPow_left x y).comp continuous_fst)
    (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)

end Props

end DistortedQuad

end Metric
