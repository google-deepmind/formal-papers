module

public import PaperLib.Optimization.Control.ModalAnalysis
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases

/-!
# Parametric and Conjugate-Pair Eigenstructure Assignment

Matrix-theoretic eigenstructure assignment for finite-dimensional linear time-invariant control
systems $\dot{x}(t) = A x(t) + B u(t)$ under full-state feedback $u = F x$, proved under standard
Lean axioms:

1. **Rosenbrock controllability pencil**: `Matrix.ctrlPencil` ($[A - s I_n \;\; B]$), kernel
   dimension and basis extraction (`Matrix.finrank_ker_ctrlPencil_of_rank_eq`,
   `Matrix.exists_ctrlPencil_kernel_basis`), full row rank from real Kalman controllability
   (`Matrix.rank_ctrlPencil_eq_card_of_isControllable`), and assignable eigenpairs.
2. **Distinct-eigenvalue modal nonsingularity**: `Matrix.linearIndependent_col_of_mul_diagonal`,
   `Matrix.isUnit_det_of_mul_diagonal`, and `Matrix.ModalDecomposition.ofDistinctModes`.
3. **Parametric eigenstructure assignment**: `Matrix.feedbackGainOfAssign`
   ($F = Z \widehat{V}^{-1}$), closed-loop modal identities, and charpoly invariance.
4. **Conjugate-pair surgical replacement, real feedback, and left-modal perturbation**:
   `Matrix.replacePairCols`, `Matrix.twoColInputMatrix`, `Matrix.conjugatePairAssign_realFeedback`,
   `Matrix.replacePairCols_inv_transpose_col_eq_iff`, and a `Fin 4`, `q = 3` benchmark.

## Main declarations

- `Matrix.ctrlPencil`, `Matrix.finrank_ker_ctrlPencil_of_rank_eq`,
  `Matrix.exists_ctrlPencil_kernel_basis`, `Matrix.rank_ctrlPencil_eq_card_of_isControllable`,
  `Matrix.assignable_eigenpair_of_mul_eq_zero`, `Matrix.mulVec_top_ne_zero_of_injective_right`.
- `Matrix.linearIndependent_col_of_mul_diagonal`, `Matrix.isUnit_det_of_mul_diagonal`,
  `Matrix.ModalDecomposition.ofDistinctModes`.
- `Matrix.feedbackGainOfAssign`, `Matrix.closedLoop_mul_rightModal_of_assign`,
  `Matrix.closedLoop_mulVec_col_of_assign`, `Matrix.closedLoop_leftModal_of_assign`,
  `Matrix.closedLoop_charpoly_eq_diagonal`, `Matrix.closedLoop_charpoly_eq`.
- `Matrix.replacePairCols`, `Matrix.twoColInputMatrix`, `Matrix.conj_assignable_eigenpair`,
  `Matrix.conjugatePairAssign_closedLoop`, `Matrix.conjugatePairAssign_gain_im_eq_zero`,
  `Matrix.conjugatePairAssign_gain_map_re_ofReal`, `Matrix.conjugatePairAssign_realFeedback`,
  `Matrix.replacePairCols_inv_transpose_col_eq_iff`,
  `Matrix.exists_conjugatePair_realFeedback_fin_four`.

## References

* Rajasekhar Anguluri, Abdullah Al Maruf, *Mode Participation and Inter-Area-Observability
  Blocking Controllers for Power Networks*, arXiv:2504.04023 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Matrix

/-! ### 1. Rosenbrock controllability pencil and assignable subspace -/

section RosenbrockPencil

/-- The Rosenbrock controllability pencil
$[A - s I_n \;\; B] \in M_{n \times (n \oplus q)}(\mathbb{K})$ of `(A, B)` at scalar `s`. -/
def ctrlPencil {n q 𝕜 : Type*} [DecidableEq n] [Ring 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n q 𝕜) (s : 𝕜) : Matrix n (n ⊕ q) 𝕜 :=
  fromCols (A - s • (1 : Matrix n n 𝕜)) B

/-- Block-column formula for `Matrix.ctrlPencil`. -/
theorem ctrlPencil_def {n q 𝕜 : Type*} [DecidableEq n] [Ring 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n q 𝕜) (s : 𝕜) :
    ctrlPencil A B s = fromCols (A - s • 1) B := by rfl

@[simp, grind =]
theorem ctrlPencil_apply_inl {n q 𝕜 : Type*} [DecidableEq n] [Ring 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n q 𝕜) (s : 𝕜) (i j : n) :
    ctrlPencil A B s i (Sum.inl j) = (A - s • (1 : Matrix n n 𝕜)) i j := by rfl

@[simp, grind =]
theorem ctrlPencil_apply_inr {n q 𝕜 : Type*} [DecidableEq n] [Ring 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n q 𝕜) (s : 𝕜) (i : n) (j : q) :
    ctrlPencil A B s i (Sum.inr j) = B i j := by rfl

/-- Action of `Matrix.ctrlPencil` on a partitioned state-input vector `Sum.elim v z`. -/
@[simp, grind =]
theorem ctrlPencil_mulVec_elim {n q 𝕜 : Type*} [Fintype n] [Fintype q] [DecidableEq n] [Ring 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n q 𝕜) (s : 𝕜) (v : n → 𝕜) (z : q → 𝕜) :
    (ctrlPencil A B s) *ᵥ (Sum.elim v z) = (A - s • 1) *ᵥ v + B *ᵥ z := by
  rw [ctrlPencil_def, fromCols_mulVec_sumElim]

/-- Under full row rank, the kernel of `Matrix.ctrlPencil A B s` has dimension equal to the input
cardinality `Fintype.card q`. -/
theorem finrank_ker_ctrlPencil_of_rank_eq {n q 𝕜 : Type*}
    [Fintype n] [Fintype q] [DecidableEq n] [Field 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n q 𝕜) (s : 𝕜)
    (hrank : (ctrlPencil A B s).rank = Fintype.card n) :
    Module.finrank 𝕜 (LinearMap.ker (ctrlPencil A B s).mulVecLin) = Fintype.card q := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (ctrlPencil A B s).mulVecLin
  rw [Matrix.finrank_range_mulVecLin] at hrn
  rw [hrank, Module.finrank_pi, Fintype.card_sum] at hrn
  exact Nat.add_left_cancel hrn

private theorem mul_apply_eq_mulVec_col {m n k R : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring R] (A : Matrix m n R) (B : Matrix n k R) (r : m) (j : k) :
    (A * B) r j = (A *ᵥ B.col j) r := rfl

/-- Under full row rank, there exists a matrix `N : Matrix (n ⊕ q) q 𝕜` whose columns are linearly
independent, span the kernel of `(ctrlPencil A B s).mulVecLin`, and satisfy the partitioned matrix
identity `(A - s • 1) * N₁ + B * N₂ = 0`. -/
theorem exists_ctrlPencil_kernel_basis {n q 𝕜 : Type*}
    [Fintype n] [Fintype q] [DecidableEq n] [Field 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n q 𝕜) (s : 𝕜)
    (hrank : (ctrlPencil A B s).rank = Fintype.card n) :
    ∃ N : Matrix (n ⊕ q) q 𝕜,
      LinearIndependent 𝕜 N.col ∧
      Submodule.span 𝕜 (Set.range N.col) = LinearMap.ker (ctrlPencil A B s).mulVecLin ∧
      (A - s • 1) * N.submatrix Sum.inl id + B * N.submatrix Sum.inr id = 0 := by
  classical
  have hker := finrank_ker_ctrlPencil_of_rank_eq A B s hrank
  let K := LinearMap.ker (ctrlPencil A B s).mulVecLin
  let b : Module.Basis q 𝕜 K :=
    (Module.finBasisOfFinrankEq 𝕜 K hker).reindex (Fintype.equivFin q).symm
  let N : Matrix (n ⊕ q) q 𝕜 := Matrix.of fun i j ↦ (b j : n ⊕ q → 𝕜) i
  have hcol : N.col = K.subtype ∘ b := by ext j i; rfl
  refine ⟨N, ?_, ?_, ?_⟩
  · rw [hcol]
    exact b.linearIndependent.map' K.subtype (Submodule.ker_subtype K)
  · rw [hcol, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  · have hN : fromRows (N.submatrix Sum.inl id) (N.submatrix Sum.inr id) = N := fromRows_toRows N
    rw [← fromCols_mul_fromRows, hN, ← ctrlPencil_def]
    ext i j; rw [mul_apply_eq_mulVec_col]; exact congr_fun (b j).property i

/-- If `(A, B)` is Kalman controllable over `ℝ`, then its complexified Rosenbrock controllability
pencil has full row rank `Fintype.card n` at every complex scalar `lam : ℂ`. -/
theorem rank_ctrlPencil_eq_card_of_isControllable {n q : Type*}
    [Fintype n] [Fintype q] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} (hctrl : IsControllable A B) (lam : ℂ) :
    (ctrlPencil (A.map Complex.ofReal) (B.map Complex.ofReal) lam).rank = Fintype.card n := by
  let A_C := A.map Complex.ofReal
  let B_C := B.map Complex.ofReal
  have htr : (ctrlPencil A_C B_C lam)ᵀ = pbhObsMatrix A_Cᵀ B_Cᵀ lam := by
    ext (i | j) k <;> simp [Matrix.one_apply, eq_comm]
  rw [← rank_transpose, htr]
  have hle := (pbhObsMatrix A_Cᵀ B_Cᵀ lam).rank_le_card_width
  by_contra hne
  obtain ⟨v, hv_ne, hAv, hBv⟩ :=
    exists_eigenvector_unobservable_iff_rank_lt.mpr (lt_of_le_of_ne hle hne)
  exact isControllable_real_iff_pbh.mp hctrl lam v hv_ne
    (by simpa [A_C, transpose_map] using hAv) (by simpa [B_C, transpose_map] using hBv)

/-- Every parameter vector `h : q → 𝕜` yields an assignable eigenpair `(N₁ *ᵥ h, N₂ *ᵥ h)` at `s`
whenever `(A - s • 1) * N₁ + B * N₂ = 0`. -/
theorem assignable_eigenpair_of_mul_eq_zero {n q 𝕜 : Type*}
    [Fintype n] [Fintype q] [DecidableEq n] [Ring 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n q 𝕜} {s : 𝕜} {N₁ : Matrix n q 𝕜} {N₂ : Matrix q q 𝕜}
    (hker : (A - s • 1) * N₁ + B * N₂ = 0) (h : q → 𝕜) :
    (A - s • 1) *ᵥ (N₁ *ᵥ h) + B *ᵥ (N₂ *ᵥ h) = 0 := by
  rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, hker, zero_mulVec]

/-- When `B.mulVec` is injective and `fromRows N₁ N₂` has linearly independent columns, every
nonzero parameter vector `h ≠ 0` produces a nonzero state-eigenvector direction `N₁ *ᵥ h ≠ 0`. -/
theorem mulVec_top_ne_zero_of_injective_right {n q 𝕜 : Type*}
    [Fintype n] [Fintype q] [DecidableEq n] [CommRing 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n q 𝕜} {s : 𝕜}
    {N₁ : Matrix n q 𝕜} {N₂ : Matrix q q 𝕜} {h : q → 𝕜}
    (hker : (A - s • 1) * N₁ + B * N₂ = 0) (hB : Function.Injective B.mulVec)
    (hli : LinearIndependent 𝕜 (fromRows N₁ N₂).col) (hh : h ≠ 0) :
    N₁ *ᵥ h ≠ 0 := by
  intro hN₁
  have ha := assignable_eigenpair_of_mul_eq_zero hker h
  rw [hN₁, mulVec_zero, zero_add] at ha
  have hN₂ : N₂ *ᵥ h = 0 := hB (ha.trans (mulVec_zero B).symm)
  have hN : (fromRows N₁ N₂) *ᵥ h = 0 := by
    rw [fromRows_mulVec, hN₁, hN₂]; ext (_ | _) <;> rfl
  have hsum : ∑ j : q, h j • (fromRows N₁ N₂).col j = 0 := by
    ext i
    have hi := congr_fun hN i
    simp only [mulVec_eq_sum, col, transpose_apply, Pi.zero_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    exact (Finset.sum_congr rfl fun j _ ↦ mul_comm (h j) _).trans hi
  exact hh (funext ((Fintype.linearIndependent_iff.mp hli) h hsum))

end RosenbrockPencil

/-! ### 2. Distinct-eigenvalue modal nonsingularity -/

section DistinctModes
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]

/-- Over a field, if `A * V = V * diagonal modes` with `modes` injective and every column of `V`
nonzero, then the columns of `V` are linearly independent. -/
theorem linearIndependent_col_of_mul_diagonal {A V : Matrix n n 𝕜} {modes : n → 𝕜}
    (hAV : A * V = V * diagonal modes) (hinj : Function.Injective modes)
    (hcol : ∀ i, V.col i ≠ 0) :
    LinearIndependent 𝕜 V.col := by
  have heig : ∀ i : n, A *ᵥ V.col i = modes i • V.col i := fun i ↦ by
    ext r
    simpa [mulVec, dotProduct, Matrix.mul_apply, diagonal_apply, mul_comm] using
      congr_fun (congr_fun hAV r) i
  have hfin : ∀ (s : Finset n) (c : n → 𝕜),
      ∑ i ∈ s, c i • V.col i = 0 → ∀ i ∈ s, c i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ i hi; exact False.elim (Finset.notMem_empty i hi)
    | insert a s ha ih =>
      intro c hsum
      rw [Finset.sum_insert ha] at hsum
      have hA_sum : A *ᵥ (c a • V.col a + ∑ i ∈ s, c i • V.col i) = 0 := by
        rw [hsum, mulVec_zero]
      have hA_rest : A *ᵥ ∑ i ∈ s, c i • V.col i = ∑ i ∈ s, (c i * modes i) • V.col i := by
        change A.mulVecLin (∑ i ∈ s, c i • V.col i) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearMap.map_smul, mulVecLin_apply, heig i, smul_smul]
      rw [mulVec_add, mulVec_smul, heig a, hA_rest] at hA_sum
      have hlam_sum : modes a • (c a • V.col a + ∑ i ∈ s, c i • V.col i) = 0 := by
        rw [hsum, smul_zero]
      rw [smul_add, smul_comm (modes a) (c a), Finset.smul_sum] at hlam_sum
      have hdiff : ∑ i ∈ s, (c i * (modes i - modes a)) • V.col i = 0 := by
        have hsub := sub_eq_zero.mpr (hA_sum.trans hlam_sum.symm)
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hsub
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsub
        rw [mul_sub, sub_smul, smul_smul, mul_comm (modes a) (c i)]
      have hcs : ∀ i ∈ s, c i = 0 := fun i hi ↦
        (mul_eq_zero.mp (ih (fun j ↦ c j * (modes j - modes a)) hdiff i hi)).resolve_right
          (sub_ne_zero.mpr (hinj.ne (ne_of_mem_of_not_mem hi ha)))
      rw [Finset.sum_eq_zero (fun i hi ↦ by rw [hcs i hi, zero_smul]), add_zero] at hsum
      have hca : c a = 0 := (smul_eq_zero.mp hsum).resolve_right (hcol a)
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hca
      · exact hcs i his
  exact Fintype.linearIndependent_iff.mpr fun c hc i ↦ hfin Finset.univ c hc i (Finset.mem_univ i)

/-- Over a field, if `A * V = V * diagonal modes` with `modes` injective and every column of `V`
nonzero, then `V` has unit determinant. -/
theorem isUnit_det_of_mul_diagonal {A V : Matrix n n 𝕜} {modes : n → 𝕜}
    (hAV : A * V = V * diagonal modes) (hinj : Function.Injective modes)
    (hcol : ∀ i, V.col i ≠ 0) :
    IsUnit V.det :=
  (isUnit_iff_isUnit_det V).mp
    (linearIndependent_col_iff_isUnit.mp (linearIndependent_col_of_mul_diagonal hAV hinj hcol))

/-- Construct a `Matrix.ModalDecomposition` from a right eigenvector matrix `V` with pairwise
distinct eigenvalues `modes` and nonvanishing columns. -/
noncomputable def ModalDecomposition.ofDistinctModes {A : Matrix n n 𝕜}
    (V : Matrix n n 𝕜) (modes : n → 𝕜)
    (hAV : A * V = V * diagonal modes) (hinj : Function.Injective modes)
    (hcol : ∀ i, V.col i ≠ 0) : ModalDecomposition A :=
  ModalDecomposition.ofRightModal V modes hAV (isUnit_det_of_mul_diagonal hAV hinj hcol)

@[simp]
lemma ModalDecomposition.ofDistinctModes_rightModal {A : Matrix n n 𝕜} (V : Matrix n n 𝕜)
    (modes : n → 𝕜) (hAV : A * V = V * diagonal modes) (hinj : Function.Injective modes)
    (hcol : ∀ i, V.col i ≠ 0) :
    (ModalDecomposition.ofDistinctModes V modes hAV hinj hcol).rightModal = V := by
  simp [ModalDecomposition.ofDistinctModes]

@[simp]
lemma ModalDecomposition.ofDistinctModes_leftModal {A : Matrix n n 𝕜} (V : Matrix n n 𝕜)
    (modes : n → 𝕜) (hAV : A * V = V * diagonal modes) (hinj : Function.Injective modes)
    (hcol : ∀ i, V.col i ≠ 0) :
    (ModalDecomposition.ofDistinctModes V modes hAV hinj hcol).leftModal = (V⁻¹)ᵀ := by
  simp [ModalDecomposition.ofDistinctModes]

@[simp]
lemma ModalDecomposition.ofDistinctModes_modes {A : Matrix n n 𝕜} (V : Matrix n n 𝕜)
    (modes : n → 𝕜) (hAV : A * V = V * diagonal modes) (hinj : Function.Injective modes)
    (hcol : ∀ i, V.col i ≠ 0) :
    (ModalDecomposition.ofDistinctModes V modes hAV hinj hcol).modes = modes := by
  simp [ModalDecomposition.ofDistinctModes]

end DistinctModes

/-! ### 3. Parametric full-state feedback eigenstructure assignment -/

section ParametricAssignment

/-- Full-state feedback gain matrix $F := Z \widehat{V}^{-1}$ associated with assigned right modal
matrix `V_hat` and input-direction matrix `Z`. -/
noncomputable def feedbackGainOfAssign {n q 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (V_hat : Matrix n n 𝕜) (Z : Matrix q n 𝕜) : Matrix q n 𝕜 := Z * V_hat⁻¹

/-- Matrix-product formula for `Matrix.feedbackGainOfAssign`. -/
theorem feedbackGainOfAssign_def {n q 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    (V_hat : Matrix n n 𝕜) (Z : Matrix q n 𝕜) :
    feedbackGainOfAssign V_hat Z = Z * V_hat⁻¹ := by rfl

section ClosedLoop
variable {n q 𝕜 : Type*} [Fintype n] [Fintype q] [DecidableEq n] [CommRing 𝕜]

private theorem mul_add_mul_eq_mul_diagonal_of_col (A : Matrix n n 𝕜) (B : Matrix n q 𝕜)
    (modes : n → 𝕜) (V_hat : Matrix n n 𝕜) (Z : Matrix q n 𝕜)
    (hassign : ∀ j : n, A *ᵥ (V_hat.col j) + B *ᵥ (Z.col j) = modes j • (V_hat.col j)) :
    A * V_hat + B * Z = V_hat * diagonal modes := by
  ext r j
  rw [Matrix.add_apply, mul_apply_eq_mulVec_col, mul_apply_eq_mulVec_col, ← Pi.add_apply,
    congr_fun (hassign j) r]
  simp [col, mul_diagonal, mul_comm]

/-- Parametric eigenstructure assignment: if `(V_hat.col j, Z.col j)` satisfies
`A *ᵥ V_hat.col j + B *ᵥ Z.col j = modes j • V_hat.col j` for every `j` and `V_hat` has unit
determinant, then `F = feedbackGainOfAssign V_hat Z` assigns `V_hat` as a right modal matrix of
`A + B * F` with eigenvalues `modes`. -/
theorem closedLoop_mul_rightModal_of_assign (A : Matrix n n 𝕜) (B : Matrix n q 𝕜) (modes : n → 𝕜)
    (V_hat : Matrix n n 𝕜) (Z : Matrix q n 𝕜)
    (hassign : ∀ j : n, A *ᵥ (V_hat.col j) + B *ᵥ (Z.col j) = modes j • (V_hat.col j))
    (hdet : IsUnit V_hat.det) :
    (A + B * feedbackGainOfAssign V_hat Z) * V_hat = V_hat * diagonal modes := by
  rw [feedbackGainOfAssign_def, add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    nonsing_inv_mul V_hat hdet, Matrix.mul_one]
  exact mul_add_mul_eq_mul_diagonal_of_col A B modes V_hat Z hassign

/-- Columnwise right-eigenvector identity for `Matrix.closedLoop_mul_rightModal_of_assign`. -/
theorem closedLoop_mulVec_col_of_assign (A : Matrix n n 𝕜) (B : Matrix n q 𝕜) (modes : n → 𝕜)
    (V_hat : Matrix n n 𝕜) (Z : Matrix q n 𝕜)
    (hassign : ∀ j : n, A *ᵥ (V_hat.col j) + B *ᵥ (Z.col j) = modes j • (V_hat.col j))
    (hdet : IsUnit V_hat.det) :
    ∀ j : n,
      (A + B * feedbackGainOfAssign V_hat Z) *ᵥ (V_hat.col j) = modes j • (V_hat.col j) := by
  intro j; ext r
  rw [← mul_apply_eq_mulVec_col, closedLoop_mul_rightModal_of_assign A B modes V_hat Z hassign hdet]
  simp [mul_diagonal, col, mul_comm]

/-- Left modal matrix and biorthogonality identities for `W_hat := (V_hat⁻¹)ᵀ` under parametric
eigenstructure assignment. -/
theorem closedLoop_leftModal_of_assign (A : Matrix n n 𝕜) (B : Matrix n q 𝕜) (modes : n → 𝕜)
    (V_hat : Matrix n n 𝕜) (Z : Matrix q n 𝕜)
    (hassign : ∀ j : n, A *ᵥ (V_hat.col j) + B *ᵥ (Z.col j) = modes j • (V_hat.col j))
    (hdet : IsUnit V_hat.det) :
    let W_hat := (V_hat⁻¹)ᵀ
    W_hatᵀ * (A + B * feedbackGainOfAssign V_hat Z) = diagonal modes * W_hatᵀ ∧
      W_hatᵀ * V_hat = 1 := by
  intro W_hat
  rw [show W_hatᵀ = V_hat⁻¹ from transpose_transpose _]
  refine ⟨?_, nonsing_inv_mul V_hat hdet⟩
  calc V_hat⁻¹ * (A + B * feedbackGainOfAssign V_hat Z)
      = V_hat⁻¹ * ((A + B * feedbackGainOfAssign V_hat Z) * V_hat) * V_hat⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv V_hat hdet, Matrix.mul_one]
    _ = diagonal modes * V_hat⁻¹ := by
          rw [closedLoop_mul_rightModal_of_assign A B modes V_hat Z hassign hdet,
            ← Matrix.mul_assoc, nonsing_inv_mul V_hat hdet, Matrix.one_mul]

private theorem charpoly_eq_of_mul_eq {M N U : Matrix n n 𝕜}
    (hMU : M * U = U * N) (hU : IsUnit U.det) : M.charpoly = N.charpoly := by
  rw [show M = U * N * U⁻¹ by rw [← hMU, Matrix.mul_assoc, mul_nonsing_inv U hU, Matrix.mul_one],
    charpoly_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul U hU, Matrix.one_mul]

/-- The closed-loop characteristic polynomial under parametric eigenstructure assignment equals the
characteristic polynomial of `diagonal modes`. -/
theorem closedLoop_charpoly_eq_diagonal (A : Matrix n n 𝕜) (B : Matrix n q 𝕜) (modes : n → 𝕜)
    (V_hat : Matrix n n 𝕜) (Z : Matrix q n 𝕜)
    (hassign : ∀ j : n, A *ᵥ (V_hat.col j) + B *ᵥ (Z.col j) = modes j • (V_hat.col j))
    (hdet : IsUnit V_hat.det) :
    (A + B * feedbackGainOfAssign V_hat Z).charpoly = (diagonal modes).charpoly :=
  charpoly_eq_of_mul_eq (closedLoop_mul_rightModal_of_assign A B modes V_hat Z hassign hdet) hdet

/-- Isospectrality of parametric eigenstructure assignment: when `A` has right modal matrix `V`
with unit determinant and eigenvalues `modes`, `A + B * feedbackGainOfAssign V_hat Z` has the same
characteristic polynomial as `A`. -/
theorem closedLoop_charpoly_eq (A : Matrix n n 𝕜) (B : Matrix n q 𝕜) (modes : n → 𝕜)
    (V V_hat : Matrix n n 𝕜) (Z : Matrix q n 𝕜)
    (hAV : A * V = V * diagonal modes) (hVdet : IsUnit V.det)
    (hassign : ∀ j : n, A *ᵥ (V_hat.col j) + B *ᵥ (Z.col j) = modes j • (V_hat.col j))
    (hdet : IsUnit V_hat.det) :
    (A + B * feedbackGainOfAssign V_hat Z).charpoly = A.charpoly := by
  rw [closedLoop_charpoly_eq_diagonal A B modes V_hat Z hassign hdet,
    ← charpoly_eq_of_mul_eq hAV hVdet]

end ClosedLoop

end ParametricAssignment

/-! ### 4. Conjugate-pair surgical assignment, real feedback, and left-modal perturbation -/

section SurgicalPairAssignment

section ReplacePairCols
variable {n R : Type*} [DecidableEq n]

/-- Replace columns `i` and `j` of a square matrix `V` with vectors `u` and `w`. -/
def replacePairCols (V : Matrix n n R) (i j : n) (u w : n → R) : Matrix n n R :=
  Matrix.of fun r c ↦ if c = i then u r else if c = j then w r else V r c

/-- Entrywise formula for `Matrix.replacePairCols`. -/
theorem replacePairCols_def (V : Matrix n n R) (i j : n) (u w : n → R) :
    replacePairCols V i j u w =
      Matrix.of fun r c ↦ if c = i then u r else if c = j then w r else V r c := by rfl

@[simp, grind =]
theorem replacePairCols_apply (V : Matrix n n R) (i j : n) (u w : n → R) (r c : n) :
    replacePairCols V i j u w r c = if c = i then u r else if c = j then w r else V r c := by rfl

@[simp, grind =]
theorem replacePairCols_col_left (V : Matrix n n R) (i j : n) (u w : n → R) :
    (replacePairCols V i j u w).col i = u := by ext r; simp [col]

@[simp, grind =]
theorem replacePairCols_col_right (V : Matrix n n R) {i j : n} (hij : i ≠ j) (u w : n → R) :
    (replacePairCols V i j u w).col j = w := by ext r; simp [col, hij.symm]

@[simp, grind =]
theorem replacePairCols_col_ne (V : Matrix n n R) {i j k : n}
    (hki : k ≠ i) (hkj : k ≠ j) (u w : n → R) :
    (replacePairCols V i j u w).col k = V.col k := by ext r; simp [col, hki, hkj]

end ReplacePairCols

/-- Input-direction matrix in $M_{q \times n}(R)$ with column `i` equal to `z`, column `j` equal
to `w`, and all remaining columns zero. -/
def twoColInputMatrix (q : Type*) {n R : Type*} [DecidableEq n] [Zero R]
    (i j : n) (z w : q → R) : Matrix q n R :=
  Matrix.of fun r c ↦ if c = i then z r else if c = j then w r else 0

/-- Entrywise formula for `Matrix.twoColInputMatrix`. -/
theorem twoColInputMatrix_def (q : Type*) {n R : Type*} [DecidableEq n] [Zero R]
    (i j : n) (z w : q → R) :
    twoColInputMatrix q i j z w =
      Matrix.of fun r c ↦ if c = i then z r else if c = j then w r else 0 := by rfl

@[simp, grind =]
theorem twoColInputMatrix_apply (q : Type*) {n R : Type*} [DecidableEq n] [Zero R]
    (i j : n) (z w : q → R) (r : q) (c : n) :
    twoColInputMatrix q i j z w r c = if c = i then z r else if c = j then w r else 0 := by rfl

@[simp, grind =]
theorem twoColInputMatrix_col_left (q : Type*) {n R : Type*} [DecidableEq n] [Zero R]
    (i j : n) (z w : q → R) :
    (twoColInputMatrix q i j z w).col i = z := by ext r; simp [col]

@[simp, grind =]
theorem twoColInputMatrix_col_right (q : Type*) {n R : Type*} [DecidableEq n] [Zero R]
    {i j : n} (hij : i ≠ j) (z w : q → R) :
    (twoColInputMatrix q i j z w).col j = w := by ext r; simp [col, hij.symm]

@[simp, grind =]
theorem twoColInputMatrix_col_ne (q : Type*) {n R : Type*} [DecidableEq n] [Zero R]
    {i j k : n} (hki : k ≠ i) (hkj : k ≠ j) (z w : q → R) :
    (twoColInputMatrix q i j z w).col k = 0 := by ext r; simp [col, hki, hkj]

/-- Entrywise complex conjugation maps an assignable eigenpair `(v_hat, z_hat)` at `lam` of a real
pair `(A, B)` to an assignable eigenpair `(star v_hat, star z_hat)` at `star lam`. -/
theorem conj_assignable_eigenpair {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (lam : ℂ) (v_hat : n → ℂ) (z_hat : q → ℂ)
    (h : (A.map Complex.ofReal - lam • 1) *ᵥ v_hat + (B.map Complex.ofReal) *ᵥ z_hat = 0) :
    (A.map Complex.ofReal - star lam • 1) *ᵥ (star v_hat) +
      (B.map Complex.ofReal) *ᵥ (star z_hat) = 0 := by
  ext r
  have hr := congr_arg star (congr_fun h r)
  have hstar_one : ∀ a b : n, star ((1 : Matrix n n ℂ) a b) = (1 : Matrix n n ℂ) a b := by
    intro a b; simp only [Matrix.one_apply]; split_ifs <;> simp
  simpa [mulVec, dotProduct, hstar_one] using hr

private theorem mulVec_add_mulVec_of_sub_mulVec_add {n q 𝕜 : Type*}
    [Fintype n] [Fintype q] [DecidableEq n] [Ring 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n q 𝕜} {s : 𝕜} {v : n → 𝕜} {z : q → 𝕜}
    (h : (A - s • 1) *ᵥ v + B *ᵥ z = 0) : A *ᵥ v + B *ᵥ z = s • v := by
  rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_add_eq_add_sub, sub_eq_zero] at h

/-- Complex closed-loop modal identity under surgical replacement of a conjugate mode pair `(i, j)`.
-/
theorem conjugatePairAssign_closedLoop {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (V : Matrix n n ℂ) (modes : n → ℂ)
    (hAV : A.map Complex.ofReal * V = V * diagonal modes)
    {i j : n} (hij : i ≠ j) (hmode : modes j = star (modes i))
    (v_hat : n → ℂ) (z_hat : q → ℂ)
    (heig : (A.map Complex.ofReal - modes i • 1) *ᵥ v_hat + (B.map Complex.ofReal) *ᵥ z_hat = 0)
    (hdet : IsUnit (replacePairCols V i j v_hat (star v_hat)).det) :
    let F_C := feedbackGainOfAssign (replacePairCols V i j v_hat (star v_hat))
      (twoColInputMatrix q i j z_hat (star z_hat))
    (A.map Complex.ofReal + B.map Complex.ofReal * F_C) *
        replacePairCols V i j v_hat (star v_hat) =
      replacePairCols V i j v_hat (star v_hat) * diagonal modes := by
  refine closedLoop_mul_rightModal_of_assign (A.map Complex.ofReal) (B.map Complex.ofReal) modes
    (replacePairCols V i j v_hat (star v_hat)) (twoColInputMatrix q i j z_hat (star z_hat))
    (fun k ↦ ?_) hdet
  rcases eq_or_ne k i with rfl | hki
  · rw [replacePairCols_col_left, twoColInputMatrix_col_left]
    exact mulVec_add_mulVec_of_sub_mulVec_add heig
  · rcases eq_or_ne k j with rfl | hkj
    · rw [replacePairCols_col_right V hij, twoColInputMatrix_col_right q hij, hmode]
      exact mulVec_add_mulVec_of_sub_mulVec_add
        (conj_assignable_eigenpair A B (modes i) v_hat z_hat heig)
    · rw [replacePairCols_col_ne V hki hkj, twoColInputMatrix_col_ne q hki hkj, mulVec_zero,
        add_zero]
      ext r; rw [← mul_apply_eq_mulVec_col, hAV]; simp [mul_diagonal, col, mul_comm]

private theorem map_star_eq_conjTranspose_transpose {m n : Type*} (M : Matrix m n ℂ) :
    M.map star = (Mᴴ)ᵀ := by ext r c; rfl

private theorem map_star_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    (M⁻¹).map star = (M.map star)⁻¹ := by
  rw [map_star_eq_conjTranspose_transpose, map_star_eq_conjTranspose_transpose,
    ← transpose_nonsing_inv (Mᴴ), ← conjTranspose_nonsing_inv M]

private theorem replacePairCols_map_star {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℂ) {i j : n} (hij : i ≠ j) (v_hat : n → ℂ)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k)) :
    (replacePairCols V i j v_hat (star v_hat)).map star =
      replacePairCols V i j v_hat (star v_hat) * σ.permMatrix ℂ := by
  ext r c
  rw [map_apply, mul_apply_eq_vecMul, vecMul_permMatrix, Function.comp_apply,
    (Equiv.symm_apply_eq σ).mpr (hσ c).symm]
  rcases eq_or_ne c i with rfl | hci
  · rw [hσi]; simp [hij.symm]
  · rcases eq_or_ne c j with rfl | hcj
    · rw [hσj]; simp [hij.symm]
    · have hσci : σ c ≠ i := fun h ↦ hcj (σ.injective (h.trans hσj.symm))
      have hσcj : σ c ≠ j := fun h ↦ hci (σ.injective (h.trans hσi.symm))
      have hcol := congr_fun (hV c hci hcj) r
      simp only [col, transpose_apply] at hcol
      simp [hci, hcj, hσci, hσcj, hcol]

private theorem twoColInputMatrix_map_star (q : Type*) {n : Type*} [Fintype n] [DecidableEq n]
    {i j : n} (hij : i ≠ j) (z_hat : q → ℂ)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i) :
    (twoColInputMatrix q i j z_hat (star z_hat)).map star =
      twoColInputMatrix q i j z_hat (star z_hat) * σ.permMatrix ℂ := by
  ext r c
  rw [map_apply, mul_apply_eq_vecMul, vecMul_permMatrix, Function.comp_apply,
    (Equiv.symm_apply_eq σ).mpr (hσ c).symm]
  rcases eq_or_ne c i with rfl | hci
  · rw [hσi]; simp [hij.symm]
  · rcases eq_or_ne c j with rfl | hcj
    · rw [hσj]; simp [hij.symm]
    · have hσci : σ c ≠ i := fun h ↦ hcj (σ.injective (h.trans hσj.symm))
      have hσcj : σ c ≠ j := fun h ↦ hci (σ.injective (h.trans hσi.symm))
      simp [hci, hcj, hσci, hσcj]

private theorem map_star_feedbackGain {n q : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℂ) {i j : n} (hij : i ≠ j) (v_hat : n → ℂ) (z_hat : q → ℂ)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k)) :
    (feedbackGainOfAssign (replacePairCols V i j v_hat (star v_hat))
      (twoColInputMatrix q i j z_hat (star z_hat))).map star =
      feedbackGainOfAssign (replacePairCols V i j v_hat (star v_hat))
        (twoColInputMatrix q i j z_hat (star z_hat)) := by
  let V_hat := replacePairCols V i j v_hat (star v_hat)
  let Z := twoColInputMatrix q i j z_hat (star z_hat)
  let P := σ.permMatrix ℂ
  have hPdet : IsUnit P.det := by
    rw [det_permutation]
    exact (Units.map (Int.castRingHom ℂ).toMonoidHom (Equiv.Perm.sign σ)).isUnit
  have hmul : (Z * V_hat⁻¹).map star = Z.map star * (V_hat⁻¹).map star := by
    rw [map_star_eq_conjTranspose_transpose, conjTranspose_mul, transpose_mul,
      ← map_star_eq_conjTranspose_transpose, ← map_star_eq_conjTranspose_transpose]
  rw [feedbackGainOfAssign_def, hmul, map_star_nonsing_inv,
    replacePairCols_map_star V hij v_hat σ hσ hσi hσj hV,
    twoColInputMatrix_map_star q hij z_hat σ hσ hσi hσj,
    mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc P P⁻¹ V_hat⁻¹,
    mul_nonsing_inv P hPdet, Matrix.one_mul]

/-- Under conjugate-pair involution symmetry `σ` on the unperturbed columns of `V`, every entry of
the complex feedback gain `F_C = Z * V_hat⁻¹` has zero imaginary part. -/
theorem conjugatePairAssign_gain_im_eq_zero {n q : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℂ) {i j : n} (hij : i ≠ j) (v_hat : n → ℂ) (z_hat : q → ℂ)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k)) (r : q) (c : n) :
    (feedbackGainOfAssign (replacePairCols V i j v_hat (star v_hat))
      (twoColInputMatrix q i j z_hat (star z_hat)) r c).im = 0 := by
  have hmap := congr_fun (congr_fun
    (map_star_feedbackGain V hij v_hat z_hat σ hσ hσi hσj hV) r) c
  rwa [map_apply, Complex.star_def, Complex.conj_eq_iff_im] at hmap

/-- Under conjugate-pair involution symmetry `σ` on the unperturbed columns of `V`, the real-part
projection `F_C.map Complex.re` embeds back to `F_C` under `Complex.ofReal`. -/
theorem conjugatePairAssign_gain_map_re_ofReal {n q : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℂ) {i j : n} (hij : i ≠ j) (v_hat : n → ℂ) (z_hat : q → ℂ)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k)) :
    ((feedbackGainOfAssign (replacePairCols V i j v_hat (star v_hat))
      (twoColInputMatrix q i j z_hat (star z_hat))).map Complex.re).map Complex.ofReal =
      feedbackGainOfAssign (replacePairCols V i j v_hat (star v_hat))
        (twoColInputMatrix q i j z_hat (star z_hat)) := by
  ext r c
  exact Complex.ext rfl
    (by simp [conjugatePairAssign_gain_im_eq_zero V hij v_hat z_hat σ hσ hσi hσj hV r c])

/-- Real feedback preservation under conjugate-pair surgical eigenvector assignment: the real gain
matrix `F_R := F_C.map Complex.re` satisfies `(A + B * F_R)_ℂ * V_hat = V_hat * diagonal modes`. -/
theorem conjugatePairAssign_realFeedback {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (V : Matrix n n ℂ) (modes : n → ℂ)
    (hAV : A.map Complex.ofReal * V = V * diagonal modes)
    {i j : n} (hij : i ≠ j) (hmode : modes j = star (modes i))
    (v_hat : n → ℂ) (z_hat : q → ℂ)
    (heig : (A.map Complex.ofReal - modes i • 1) *ᵥ v_hat + (B.map Complex.ofReal) *ᵥ z_hat = 0)
    (hdet : IsUnit (replacePairCols V i j v_hat (star v_hat)).det)
    (σ : Equiv.Perm n) (hσ : ∀ k, σ (σ k) = k) (hσi : σ i = j) (hσj : σ j = i)
    (hV : ∀ k, k ≠ i → k ≠ j → V.col (σ k) = star (V.col k)) :
    let F_C := feedbackGainOfAssign (replacePairCols V i j v_hat (star v_hat))
      (twoColInputMatrix q i j z_hat (star z_hat))
    ((A + B * F_C.map Complex.re).map Complex.ofReal) *
        replacePairCols V i j v_hat (star v_hat) =
      replacePairCols V i j v_hat (star v_hat) * diagonal modes := by
  intro F_C
  have hre : (F_C.map Complex.re).map Complex.ofReal = F_C :=
    conjugatePairAssign_gain_map_re_ofReal V hij v_hat z_hat σ hσ hσi hσj hV
  have hmap : (A + B * F_C.map Complex.re).map Complex.ofReal =
      A.map Complex.ofReal + B.map Complex.ofReal * F_C := by
    rw [← hre]; ext r c; simp [Matrix.mul_apply]
  rw [hmap]
  exact conjugatePairAssign_closedLoop A B V modes hAV hij hmode v_hat z_hat heig hdet

/-- Characterization of left-eigenvector invariance for an unperturbed mode `k` (`k ≠ i`, `k ≠ j`)
under nonsingular two-column replacement: column `k` of `(V_hat⁻¹)ᵀ` agrees with `M.leftModal.col k`
if and only if both replacement columns `u` and `w` have zero `k`-th modal coordinate relative to
`M.leftModal`. -/
theorem replacePairCols_inv_transpose_col_eq_iff {n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [Field 𝕜] {A : Matrix n n 𝕜}
    (M : ModalDecomposition A) {i j k : n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (u w : n → 𝕜) (hdet : IsUnit (replacePairCols M.rightModal i j u w).det) :
    ((replacePairCols M.rightModal i j u w)⁻¹)ᵀ.col k = M.leftModal.col k ↔
      modalCoord M.leftModal u k = 0 ∧ modalCoord M.leftModal w k = 0 := by
  let V_hat := replacePairCols M.rightModal i j u w
  have hmul_lhs : ∀ c : n, (V_hatᵀ *ᵥ ((V_hat⁻¹)ᵀ.col k)) c = (1 : Matrix n n 𝕜) k c := fun c ↦ by
    simpa [mulVec, dotProduct, col, Matrix.mul_apply, mul_comm] using
      congr_fun (congr_fun (nonsing_inv_mul V_hat hdet) k) c
  have hmul_i : (V_hatᵀ *ᵥ M.leftModal.col k) i = modalCoord M.leftModal u k := by
    simp [V_hat, mulVec, dotProduct, col, modalCoord_apply, mul_comm]
  have hmul_j : (V_hatᵀ *ᵥ M.leftModal.col k) j = modalCoord M.leftModal w k := by
    simp [V_hat, mulVec, dotProduct, col, modalCoord_apply, hij.symm, mul_comm]
  have hmul_ne : ∀ c : n, c ≠ i → c ≠ j →
      (V_hatᵀ *ᵥ M.leftModal.col k) c = (1 : Matrix n n 𝕜) k c := fun c hci hcj ↦ by
    simpa [V_hat, mulVec, dotProduct, col, Matrix.mul_apply, hci, hcj, mul_comm] using
      congr_fun (congr_fun M.leftModal_mul_rightModal k) c
  constructor
  · intro heq
    have hprod := congr_arg (V_hatᵀ *ᵥ ·) heq
    have hi := (hmul_lhs i).symm.trans (congr_fun hprod i)
    have hj := (hmul_lhs j).symm.trans (congr_fun hprod j)
    rw [hmul_i, one_apply_ne hki] at hi
    rw [hmul_j, one_apply_ne hkj] at hj
    exact ⟨hi.symm, hj.symm⟩
  · rintro ⟨hu0, hw0⟩
    have hprod : V_hatᵀ *ᵥ ((V_hat⁻¹)ᵀ.col k) = V_hatᵀ *ᵥ M.leftModal.col k := by
      ext c; rw [hmul_lhs c]
      rcases eq_or_ne c i with rfl | hci
      · rw [hmul_i, hu0, one_apply_ne hki]
      · rcases eq_or_ne c j with rfl | hcj
        · rw [hmul_j, hw0, one_apply_ne hkj]
        · exact (hmul_ne c hci hcj).symm
    have hmul := congr_arg ((V_hat⁻¹)ᵀ *ᵥ ·) hprod
    have hinv_tr : (V_hat⁻¹)ᵀ * V_hatᵀ = 1 := by
      rw [← transpose_mul, mul_nonsing_inv V_hat hdet, transpose_one]
    simpa only [mulVec_mulVec, hinv_tr, one_mulVec] using hmul

end SurgicalPairAssignment

/-! ### 5. Concrete `Fin 4`, `q = 3` real-feedback benchmark -/

section ConcreteBenchmark

private def witnessStateMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 3]]

private def witnessInputMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]

private def witnessRightModal : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 1, 0, 0], ![Complex.I, -Complex.I, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

private def witnessModes : Fin 4 → ℂ := ![-Complex.I, Complex.I, 2, 3]

private theorem witnessRightModal_det : witnessRightModal.det = -2 * Complex.I := by
  simp [witnessRightModal, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.sum_univ_two, Fin.succAbove]
  ring

private theorem witnessRightModal_conj_cols :
    ∀ k : Fin 4, k ≠ 0 → k ≠ 1 →
      witnessRightModal.col (Equiv.swap (0 : Fin 4) 1 k) = star (witnessRightModal.col k) := by
  intro k hk0 hk1
  fin_cases k
  · exact False.elim (hk0 rfl)
  · exact False.elim (hk1 rfl)
  · dsimp; rw [show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide]
    ext r; fin_cases r <;> simp [witnessRightModal, col]
  · dsimp; rw [show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]
    ext r; fin_cases r <;> simp [witnessRightModal, col]

private theorem witness_eigen_eq :
    witnessStateMatrix.map Complex.ofReal * witnessRightModal =
      witnessRightModal * diagonal witnessModes := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [witnessStateMatrix, witnessRightModal, witnessModes, Matrix.mul_apply,
      Fin.sum_univ_four, diagonal]

/-- Concrete $4$-state, $3$-input real system benchmark with complex-conjugate eigenvalues $\mp i$
and real eigenvalues $2, 3$, exhibiting a surgical conjugate-pair eigenvector replacement with
unit-determinant closed-loop modal matrix, real feedback gain matrix, and preserved spectrum. -/
theorem exists_conjugatePair_realFeedback_fin_four :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 3) ℝ)
      (V : Matrix (Fin 4) (Fin 4) ℂ) (modes : Fin 4 → ℂ)
      (v_hat : Fin 4 → ℂ) (z_hat : Fin 3 → ℂ),
      A.map Complex.ofReal * V = V * diagonal modes ∧
      IsUnit V.det ∧
      modes 0 = -Complex.I ∧ modes 1 = Complex.I ∧
      v_hat 3 = 0 ∧
      (A.map Complex.ofReal - modes 0 • 1) *ᵥ v_hat +
        (B.map Complex.ofReal) *ᵥ z_hat = 0 ∧
      let V_hat := replacePairCols V 0 1 v_hat (star v_hat)
      let F_C := feedbackGainOfAssign V_hat
        (twoColInputMatrix (Fin 3) 0 1 z_hat (star z_hat))
      IsUnit V_hat.det ∧
      (F_C.map Complex.re).map Complex.ofReal = F_C ∧
      ((A + B * F_C.map Complex.re).map Complex.ofReal) * V_hat =
        V_hat * diagonal modes := by
  let v_hat : Fin 4 → ℂ := ![1, 2 * Complex.I, 1, 0]
  let z_hat : Fin 3 → ℂ := ![Complex.I, 1, -(2 + Complex.I)]
  let V_hat := replacePairCols witnessRightModal 0 1 v_hat (star v_hat)
  have hV_unit : IsUnit witnessRightModal.det := by
    rw [witnessRightModal_det]; exact Ne.isUnit (by simp)
  have hVhat_det : V_hat.det = -4 * Complex.I := by
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := star_ofNat 2
    simp [V_hat, v_hat, witnessRightModal, replacePairCols, Matrix.det_succ_row_zero,
      Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Fin.succAbove, h2]
    ring
  have hVhat_unit : IsUnit V_hat.det := by rw [hVhat_det]; exact Ne.isUnit (by simp)
  have heig : (witnessStateMatrix.map Complex.ofReal - witnessModes 0 • 1) *ᵥ v_hat +
      (witnessInputMatrix.map Complex.ofReal) *ᵥ z_hat = 0 := by
    have hI2 : Complex.I * (2 * Complex.I) = -2 := by linear_combination 2 * Complex.I_mul_I
    have hIc : Complex.I + -(2 * Complex.I) + Complex.I = 0 := by ring
    have h121 : (1 : ℂ) + -2 + 1 = 0 := by norm_num
    ext r; fin_cases r <;>
      simp [witnessStateMatrix, witnessInputMatrix, witnessModes, v_hat, z_hat,
        mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, hIc, hI2, h121]
  refine ⟨witnessStateMatrix, witnessInputMatrix, witnessRightModal, witnessModes, v_hat, z_hat,
    witness_eigen_eq, hV_unit, rfl, rfl, rfl, heig, hVhat_unit,
    conjugatePairAssign_gain_map_re_ofReal witnessRightModal (by decide) v_hat z_hat
      (Equiv.swap (0 : Fin 4) 1) (fun k ↦ Equiv.swap_apply_self 0 1 k)
      (Equiv.swap_apply_left 0 1) (Equiv.swap_apply_right 0 1) witnessRightModal_conj_cols,
    conjugatePairAssign_realFeedback witnessStateMatrix witnessInputMatrix
      witnessRightModal witnessModes witness_eigen_eq (by decide) (by simp [witnessModes])
      v_hat z_hat heig hVhat_unit (Equiv.swap (0 : Fin 4) 1)
      (fun k ↦ Equiv.swap_apply_self 0 1 k) (Equiv.swap_apply_left 0 1)
      (Equiv.swap_apply_right 0 1) witnessRightModal_conj_cols⟩

end ConcreteBenchmark

end Matrix

end
