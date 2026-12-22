module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Frobenius Distance to the Special Orthogonal Group and Planar Rigidity

This module develops the matrix-analytic and planar simplex-rigidity foundations of nonlinear
continuum elasticity and crystallization theory under standard Lean axioms:

1. **Frobenius distance to $\mathrm{SO}(n)$** (`Matrix.distSpecialOrthogonal`): compactness of
   $\mathrm{SO}(n)$ (`Matrix.isCompact_specialOrthogonalGroup`), minimum attainment, $1$-Lipschitz
   continuity and Borel measurability, and left/right $\mathrm{SO}(n)$ and transpose invariance,
   together with the one-dimensional identity `Matrix.distSpecialOrthogonal_fin_one`.
2. **Exact planar closed-form $\mathrm{SO}(2)$ distance and Cauchy–Green domination**
   (`Matrix.distSpecialOrthogonal_fin_two_sq`,
   `Matrix.distSpecialOrthogonal_fin_two_sq_le_norm_transpose_mul_self_sub_one_sq`,
   `Matrix.det_and_norm_and_distSpecialOrthogonal_diagonal_one_neg_one`): for every
   $A \in \mathbb{R}^{2 \times 2}$, $\lVert A \rVert^2 + 2\,\mathrm{det}(A) =
   (A_{00} + A_{11})^2 + (A_{10} - A_{01})^2 \ge 0$ and
   $(\mathrm{dist}(A, \mathrm{SO}(2)))^2 = \lVert A \rVert^2 + 2 -
   2\sqrt{\lVert A \rVert^2 + 2\,\mathrm{det}(A)}$; when $0 \le \mathrm{det}(A)$,
   $(\mathrm{dist}(A, \mathrm{SO}(2)))^2 \le \lVert A^{\mathsf{T}} A - I_2 \rVert^2$, whereas
   $A_0 = \mathrm{diag}(1, -1)$ satisfies $\mathrm{det}(A_0) = -1 < 0$, $\lVert A_0^{\mathsf{T}}
   A_0 - I_2 \rVert^2 = 0$, and $(\mathrm{dist}(A_0, \mathrm{SO}(2)))^2 = 4$.
3. **Unit equilateral-triangle edge frame and Theil's quantitative rigidity lemma**
   (`Matrix.equilateralEdge₁`, `Matrix.equilateralEdge₂`, `Matrix.equilateralEdge₃`,
   `Matrix.equilateralEdge`, `Matrix.frobenius_norm_transpose_mul_self_sub_one_sq_equilateral`,
   `Matrix.distSpecialOrthogonal_sq_le_equilateral_of_le`,
   `Matrix.distSpecialOrthogonal_sq_le_fifty_eight_mul_equilateral`,
   `Matrix.exists_pos_distSpecialOrthogonal_sq_le_equilateral`): exact reconstruction of
   $\lVert A^{\mathsf{T}} A - I_2 \rVert^2$ from the three unit equilateral-triangle edge stretches
   and quantitative bound $\frac{58}{9}(\alpha_0 + 2)^2$ for arbitrary $\alpha_0 \ge 0$,
   specializing at $\alpha_0 = 1$ to the explicit constant $C = 58 > 0$ (F. Theil, *Commun. Math.
   Phys.* 262 (2006), 209–236, Lemma 4.2).

## Main declarations

* `Matrix.distSpecialOrthogonal`, `Matrix.isCompact_specialOrthogonalGroup`,
  `Matrix.exists_mem_specialOrthogonalGroup_norm_sub_eq`,
  `Matrix.distSpecialOrthogonal_eq_zero_iff`, `Matrix.distSpecialOrthogonal_mul_left`,
  `Matrix.distSpecialOrthogonal_mul_right`, `Matrix.distSpecialOrthogonal_transpose`,
  `Matrix.eq_one_of_mem_specialOrthogonalGroup_fin_one`, `Matrix.distSpecialOrthogonal_fin_one`.
* `Matrix.frobenius_norm_sq_fin_two`, `Matrix.frobenius_norm_sq_add_two_mul_det_fin_two`,
  `Matrix.frobenius_norm_sq_add_two_mul_det_fin_two_nonneg`,
  `Matrix.frobenius_norm_sq_sub_two_mul_det_fin_two`, `Matrix.distSpecialOrthogonal_fin_two_sq`,
  `Matrix.frobenius_norm_transpose_mul_self_sub_one_sq_fin_two`,
  `Matrix.distSpecialOrthogonal_fin_two_sq_le_norm_transpose_mul_self_sub_one_sq`,
  `Matrix.distSpecialOrthogonal_fin_two_le_norm_transpose_mul_self_sub_one`,
  `Matrix.det_and_norm_and_distSpecialOrthogonal_diagonal_one_neg_one`.
* `Matrix.equilateralEdge₁`, `Matrix.equilateralEdge₂`, `Matrix.equilateralEdge₃`,
  `Matrix.equilateralEdge`, `Matrix.norm_equilateralEdge`,
  `Matrix.frobenius_norm_transpose_mul_self_sub_one_sq_equilateral`,
  `Matrix.distSpecialOrthogonal_sq_le_equilateral_of_le`,
  `Matrix.distSpecialOrthogonal_sq_le_fifty_eight_mul_equilateral`,
  `Matrix.distSpecialOrthogonal_sq_le_fifty_eight_mul_sum_equilateral`,
  `Matrix.exists_pos_distSpecialOrthogonal_sq_le_equilateral`,
  `Matrix.exists_pos_distSpecialOrthogonal_sq_le_max_equilateral`.

## References

* Alexisz Tamás Gaál, *Long range order in a hard disk model in statistical mechanics*,
  arXiv:1311.5523 (2013) (source licensed under CC BY 3.0).
-/

public section

open Bornology Metric Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Matrix

/-! ### 1. Frobenius Distance to $\mathrm{SO}(n)$, Compactness, and Bi-Orthogonal Invariance -/

private theorem mem_orthogonalGroup_real_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (mem_unitaryGroup_iff (A := Q))

private theorem mem_orthogonalGroup_real_iff' {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (mem_unitaryGroup_iff' (A := Q))

private theorem frobenius_norm_sq_eq_sum_sq_aux {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private theorem frobenius_norm_sq_eq_trace_transpose_mul_self_aux {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

/-- Every orthogonal `n × n` real matrix has squared Frobenius norm `n`. -/
theorem frobenius_norm_sq_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖Q‖ ^ 2 = (n : ℝ) := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self_aux, mem_orthogonalGroup_real_iff'.mp hQ,
    trace_one, Fintype.card_fin]

private theorem frobenius_norm_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖Q‖ = √(n : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg Q), frobenius_norm_sq_of_mem_orthogonalGroup hQ]

/-- Left multiplication by `Q ∈ O(n)` preserves the Frobenius norm. -/
theorem frobenius_norm_mul_left_of_mem_orthogonalGroup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖Q * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self_aux,
    frobenius_norm_sq_eq_trace_transpose_mul_self_aux,
    transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q A,
    mem_orthogonalGroup_real_iff'.mp hQ, Matrix.one_mul]

/-- Right multiplication by `Q ∈ O(n)` preserves the Frobenius norm. -/
theorem frobenius_norm_mul_right_of_mem_orthogonalGroup {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖A * Q‖ = ‖A‖ := by
  have hQT : Qᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [mem_orthogonalGroup_real_iff']
    simpa only [transpose_transpose] using mem_orthogonalGroup_real_iff.mp hQ
  calc ‖A * Q‖ = ‖(A * Q)ᵀ‖ := (frobenius_norm_transpose _).symm
    _ = ‖Qᵀ * Aᵀ‖ := by rw [transpose_mul]
    _ = ‖Aᵀ‖ := frobenius_norm_mul_left_of_mem_orthogonalGroup Aᵀ hQT
    _ = ‖A‖ := frobenius_norm_transpose A

/-- If `Q ∈ SO(n)`, then its transpose `Qᵀ` also belongs to `SO(n)`. -/
theorem transpose_mem_specialOrthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  rw [mem_specialOrthogonalGroup_iff] at hQ ⊢
  refine ⟨?_, by rw [det_transpose, hQ.2]⟩
  rw [mem_orthogonalGroup_real_iff]
  simpa only [transpose_transpose] using mem_orthogonalGroup_real_iff'.mp hQ.1

/-- The special orthogonal group `SO(n)` is a closed subset of `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isClosed_specialOrthogonalGroup {n : ℕ} :
    IsClosed (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have heq : (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {R | R * Rᵀ = 1} ∩ {R | R.det = 1} := by
    ext R
    simp [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_real_iff]
  rw [heq]
  have h1 : Continuous (fun R : Matrix (Fin n) (Fin n) ℝ ↦ R * Rᵀ) := by fun_prop
  have h2 : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by fun_prop
  exact (isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)

/-- The special orthogonal group `SO(n)` is a compact subset of `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isCompact_specialOrthogonalGroup {n : ℕ} :
    IsCompact (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_specialOrthogonalGroup <|
    isBounded_iff_forall_norm_le.mpr ⟨√(n : ℝ), fun _ hR ↦
      (frobenius_norm_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hR).1).le⟩

/-- The special orthogonal group `SO(n)` is nonempty. -/
theorem nonempty_specialOrthogonalGroup {n : ℕ} :
    (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty :=
  ⟨1, Submonoid.one_mem _⟩

/-- Pointwise Frobenius distance $\mathrm{dist}(A, \mathrm{SO}(n)) = \inf_{R \in \mathrm{SO}(n)}
\lVert A - R \rVert$ from a real $n \times n$ matrix $A$ to $\mathrm{SO}(n)$. -/
noncomputable def distSpecialOrthogonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  @Metric.infDist (Matrix (Fin n) (Fin n) ℝ)
    Matrix.frobeniusNormedAddCommGroup.toPseudoMetricSpace A
    (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `Matrix.distSpecialOrthogonal`. -/
theorem distSpecialOrthogonal_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.distSpecialOrthogonal = Metric.infDist A
      (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- `Matrix.distSpecialOrthogonal A` is always nonnegative. -/
theorem distSpecialOrthogonal_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ A.distSpecialOrthogonal := Metric.infDist_nonneg

@[simp, grind =]
theorem distSpecialOrthogonal_of_mem {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    R.distSpecialOrthogonal = 0 := Metric.infDist_zero_of_mem hR

/-- The identity matrix has zero Frobenius distance to `SO(n)`. -/
@[grind =]
theorem distSpecialOrthogonal_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).distSpecialOrthogonal = 0 :=
  distSpecialOrthogonal_of_mem (Submonoid.one_mem _)

/-- Upper bound `A.distSpecialOrthogonal ≤ ‖A - R‖` for every rotation `R ∈ SO(n)`. -/
theorem distSpecialOrthogonal_le_norm_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    A.distSpecialOrthogonal ≤ ‖A - R‖ := by
  rw [distSpecialOrthogonal_def, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hR

/-- `Matrix.distSpecialOrthogonal` is `1`-Lipschitz with respect to the Frobenius norm. -/
theorem lipschitzWith_distSpecialOrthogonal {n : ℕ} :
    LipschitzWith 1 (Matrix.distSpecialOrthogonal (n := n)) := Metric.lipschitz_infDist_pt _

/-- `Matrix.distSpecialOrthogonal` is continuous. -/
@[fun_prop]
theorem continuous_distSpecialOrthogonal {n : ℕ} :
    Continuous (Matrix.distSpecialOrthogonal (n := n)) :=
  lipschitzWith_distSpecialOrthogonal.continuous

/-- `Matrix.distSpecialOrthogonal` is Borel measurable. -/
@[fun_prop]
theorem measurable_distSpecialOrthogonal {n : ℕ} :
    Measurable (Matrix.distSpecialOrthogonal (n := n)) :=
  continuous_distSpecialOrthogonal.measurable

/-- Compactness attainment: for every `A : Matrix (Fin n) (Fin n) ℝ`, there exists `R ∈ SO(n)`
attaining `‖A - R‖ = A.distSpecialOrthogonal`. -/
theorem exists_mem_specialOrthogonalGroup_norm_sub_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ‖A - R‖ = A.distSpecialOrthogonal := by
  obtain ⟨R, hR, hdist⟩ :=
    isCompact_specialOrthogonalGroup.exists_infDist_eq_dist nonempty_specialOrthogonalGroup A
  exact ⟨R, hR, by rw [← dist_eq_norm, ← hdist, distSpecialOrthogonal_def]⟩

/-- `A.distSpecialOrthogonal = 0` if and only if `A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ`. -/
theorem distSpecialOrthogonal_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A.distSpecialOrthogonal = 0 ↔ A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  refine ⟨fun h0 ↦ ?_, distSpecialOrthogonal_of_mem⟩
  obtain ⟨R, hR, hAR⟩ := exists_mem_specialOrthogonalGroup_norm_sub_eq A
  rw [h0, norm_eq_zero, sub_eq_zero] at hAR; exact hAR ▸ hR

/-- Left `SO(n)` multiplication invariance of `Matrix.distSpecialOrthogonal`. -/
theorem distSpecialOrthogonal_mul_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (Q * A).distSpecialOrthogonal = A.distSpecialOrthogonal := by
  have hle : ∀ (B : Matrix (Fin n) (Fin n) ℝ) {P : Matrix (Fin n) (Fin n) ℝ},
      P ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ →
        (P * B).distSpecialOrthogonal ≤ B.distSpecialOrthogonal := fun B _ hP ↦ by
    obtain ⟨R, hR, hBR⟩ := exists_mem_specialOrthogonalGroup_norm_sub_eq B
    calc (_ * B).distSpecialOrthogonal
        ≤ ‖_ * B - _ * R‖ := distSpecialOrthogonal_le_norm_sub _ (Submonoid.mul_mem _ hP hR)
      _ = ‖B - R‖ := by
          rw [← mul_sub]
          exact frobenius_norm_mul_left_of_mem_orthogonalGroup _
            (mem_specialOrthogonalGroup_iff.mp hP).1
      _ = B.distSpecialOrthogonal := hBR
  refine le_antisymm (hle A hQ) ?_
  have hQTA : Qᵀ * (Q * A) = A := by
    rw [← Matrix.mul_assoc,
      mem_orthogonalGroup_real_iff'.mp (mem_specialOrthogonalGroup_iff.mp hQ).1, Matrix.one_mul]
  simpa only [hQTA] using hle (Q * A) (transpose_mem_specialOrthogonalGroup hQ)

/-- Right `SO(n)` multiplication invariance of `Matrix.distSpecialOrthogonal`. -/
theorem distSpecialOrthogonal_mul_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (A * Q).distSpecialOrthogonal = A.distSpecialOrthogonal := by
  have hle : ∀ (B : Matrix (Fin n) (Fin n) ℝ) {P : Matrix (Fin n) (Fin n) ℝ},
      P ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ →
        (B * P).distSpecialOrthogonal ≤ B.distSpecialOrthogonal := fun B _ hP ↦ by
    obtain ⟨R, hR, hBR⟩ := exists_mem_specialOrthogonalGroup_norm_sub_eq B
    calc (B * _).distSpecialOrthogonal
        ≤ ‖B * _ - R * _‖ := distSpecialOrthogonal_le_norm_sub _ (Submonoid.mul_mem _ hR hP)
      _ = ‖B - R‖ := by
          rw [← sub_mul]
          exact frobenius_norm_mul_right_of_mem_orthogonalGroup _
            (mem_specialOrthogonalGroup_iff.mp hP).1
      _ = B.distSpecialOrthogonal := hBR
  refine le_antisymm (hle A hQ) ?_
  have hAQT : A * Q * Qᵀ = A := by
    rw [Matrix.mul_assoc,
      mem_orthogonalGroup_real_iff.mp (mem_specialOrthogonalGroup_iff.mp hQ).1, Matrix.mul_one]
  simpa only [hAQT] using hle (A * Q) (transpose_mem_specialOrthogonalGroup hQ)

/-- Transpose invariance of `Matrix.distSpecialOrthogonal`. -/
@[simp, grind =]
theorem distSpecialOrthogonal_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Aᵀ.distSpecialOrthogonal = A.distSpecialOrthogonal := by
  have hle : ∀ B : Matrix (Fin n) (Fin n) ℝ,
      Bᵀ.distSpecialOrthogonal ≤ B.distSpecialOrthogonal := fun B ↦ by
    obtain ⟨R, hR, hBR⟩ := exists_mem_specialOrthogonalGroup_norm_sub_eq B
    calc Bᵀ.distSpecialOrthogonal
        ≤ ‖Bᵀ - Rᵀ‖ := distSpecialOrthogonal_le_norm_sub _ (transpose_mem_specialOrthogonalGroup hR)
      _ = ‖B - R‖ := by rw [← transpose_sub, frobenius_norm_transpose]
      _ = B.distSpecialOrthogonal := hBR
  exact le_antisymm (hle A) (by simpa only [transpose_transpose] using hle Aᵀ)

/-- Every `1 × 1` special orthogonal matrix over `ℝ` equals `1`. -/
theorem eq_one_of_mem_specialOrthogonalGroup_fin_one {R : Matrix (Fin 1) (Fin 1) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 1) ℝ) : R = 1 := by
  have hdet : R 0 0 = 1 := by
    simpa only [Matrix.det_fin_one] using (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
  ext i j; fin_cases i; fin_cases j; exact hdet

@[simp, grind =]
theorem distSpecialOrthogonal_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    A.distSpecialOrthogonal = ‖A - 1‖ := by
  obtain ⟨R, hR, hAR⟩ := exists_mem_specialOrthogonalGroup_norm_sub_eq A
  rw [← hAR, eq_one_of_mem_specialOrthogonalGroup_fin_one hR]

/-! ### 2. Exact Closed-Form Planar $\mathrm{SO}(2)$ Distance Formula -/

/-- Entrywise expansion of the squared Frobenius norm of a `2 × 2` real matrix. -/
theorem frobenius_norm_sq_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq_aux, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Algebraic sum-of-squares identity
`‖A‖ ^ 2 + 2 * A.det = (A 0 0 + A 1 1) ^ 2 + (A 1 0 - A 0 1) ^ 2` for every `2 × 2` real matrix. -/
theorem frobenius_norm_sq_add_two_mul_det_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 + 2 * A.det = (A 0 0 + A 1 1) ^ 2 + (A 1 0 - A 0 1) ^ 2 := by
  rw [frobenius_norm_sq_fin_two, det_fin_two]
  ring

/-- `‖A‖ ^ 2 + 2 * A.det` is nonnegative for every `A : Matrix (Fin 2) (Fin 2) ℝ` (even when
`A.det < 0`). -/
theorem frobenius_norm_sq_add_two_mul_det_fin_two_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ ‖A‖ ^ 2 + 2 * A.det := by
  rw [frobenius_norm_sq_add_two_mul_det_fin_two]
  positivity

/-- Companion algebraic sum-of-squares identity
`‖A‖ ^ 2 - 2 * A.det = (A 0 0 - A 1 1) ^ 2 + (A 1 0 + A 0 1) ^ 2`. -/
theorem frobenius_norm_sq_sub_two_mul_det_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 - 2 * A.det = (A 0 0 - A 1 1) ^ 2 + (A 1 0 + A 0 1) ^ 2 := by
  rw [frobenius_norm_sq_fin_two, det_fin_two]
  ring

private def planarRotation (x z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => x
    | 0, 1 => -z
    | 1, 0 => z
    | 1, 1 => x

private theorem mem_specialOrthogonalGroup_planarRotation {x z : ℝ} (h : x ^ 2 + z ^ 2 = 1) :
    planarRotation x z ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · refine mem_unitaryGroup_iff.mpr ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planarRotation, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith
  · rw [det_fin_two]
    simp only [planarRotation, of_apply]
    nlinarith

private theorem eq_planarRotation_of_mem_specialOrthogonalGroup_fin_two
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    R = planarRotation (R 0 0) (R 1 0) ∧ R 0 0 ^ 2 + R 1 0 ^ 2 = 1 := by
  have hnorm : R 0 0 ^ 2 + R 0 1 ^ 2 + R 1 0 ^ 2 + R 1 1 ^ 2 = 2 := by
    have hsq := frobenius_norm_sq_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.mp hR).1
    rw [frobenius_norm_sq_fin_two] at hsq
    norm_num at hsq
    exact hsq
  have hdet : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by
    simpa only [det_fin_two] using (mem_specialOrthogonalGroup_iff.mp hR).2
  have hsum_sq : (R 0 0 - R 1 1) ^ 2 + (R 0 1 + R 1 0) ^ 2 = 0 := by nlinarith
  have h11 : R 1 1 = R 0 0 := by nlinarith [sq_nonneg (R 0 1 + R 1 0)]
  have h01 : R 0 1 = -R 1 0 := by nlinarith [sq_nonneg (R 0 0 - R 1 1)]
  rw [h11, h01] at hdet
  refine ⟨?_, by linarith⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planarRotation, h11, h01]

private theorem norm_sub_planarRotation_sq (A : Matrix (Fin 2) (Fin 2) ℝ) {x z : ℝ}
    (hxz : x ^ 2 + z ^ 2 = 1) :
    ‖A - planarRotation x z‖ ^ 2 =
      ‖A‖ ^ 2 + 2 - 2 * ((A 0 0 + A 1 1) * x + (A 1 0 - A 0 1) * z) := by
  have h00 : (A - planarRotation x z) 0 0 = A 0 0 - x := by simp [planarRotation]
  have h01 : (A - planarRotation x z) 0 1 = A 0 1 + z := by simp [planarRotation]
  have h10 : (A - planarRotation x z) 1 0 = A 1 0 - z := by simp [planarRotation]
  have h11 : (A - planarRotation x z) 1 1 = A 1 1 - x := by simp [planarRotation]
  rw [frobenius_norm_sq_fin_two (A - planarRotation x z), frobenius_norm_sq_fin_two A,
    h00, h01, h10, h11]
  nlinarith

/-- **Closed-form $2 \times 2$ rotation-distance formula**: for every
`A : Matrix (Fin 2) (Fin 2) ℝ`,
`(A.distSpecialOrthogonal) ^ 2 = ‖A‖ ^ 2 + 2 - 2 * √(‖A‖ ^ 2 + 2 * A.det)`. -/
theorem distSpecialOrthogonal_fin_two_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.distSpecialOrthogonal) ^ 2 = ‖A‖ ^ 2 + 2 - 2 * √(‖A‖ ^ 2 + 2 * A.det) := by
  set u : ℝ := A 0 0 + A 1 1
  set v : ℝ := A 1 0 - A 0 1
  set s : ℝ := √(‖A‖ ^ 2 + 2 * A.det)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = u ^ 2 + v ^ 2 := by
    rw [Real.sq_sqrt (frobenius_norm_sq_add_two_mul_det_fin_two_nonneg A),
      frobenius_norm_sq_add_two_mul_det_fin_two]
  apply le_antisymm
  · rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
    · have hu0 : u = 0 := by nlinarith [hs0.symm, sq_nonneg v]
      have hv0 : v = 0 := by nlinarith [hs0.symm, sq_nonneg u]
      have h1 : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
      have hle := pow_le_pow_left₀ (distSpecialOrthogonal_nonneg A)
        (distSpecialOrthogonal_le_norm_sub A (mem_specialOrthogonalGroup_planarRotation h1)) 2
      rw [norm_sub_planarRotation_sq A h1] at hle
      change (A.distSpecialOrthogonal) ^ 2 ≤ ‖A‖ ^ 2 + 2 - 2 * s
      nlinarith [hs0.symm]
    · set x : ℝ := u / s
      set z : ℝ := v / s
      have hxz : x ^ 2 + z ^ 2 = 1 := by
        simp only [x, z]
        field_simp [hs_pos.ne']
        linarith
      have huxvz : u * x + v * z = s := by
        simp only [x, z]
        field_simp [hs_pos.ne']
        linarith
      have hle := pow_le_pow_left₀ (distSpecialOrthogonal_nonneg A)
        (distSpecialOrthogonal_le_norm_sub A (mem_specialOrthogonalGroup_planarRotation hxz)) 2
      rw [norm_sub_planarRotation_sq A hxz] at hle
      change (A.distSpecialOrthogonal) ^ 2 ≤ ‖A‖ ^ 2 + 2 - 2 * s
      linarith
  · obtain ⟨R, hR, hAR⟩ := exists_mem_specialOrthogonalGroup_norm_sub_eq A
    obtain ⟨hR_eq, hR_sq⟩ := eq_planarRotation_of_mem_specialOrthogonalGroup_fin_two hR
    rw [← hAR, hR_eq, norm_sub_planarRotation_sq A hR_sq]
    have hcs_sq : (u * R 0 0 + v * R 1 0) ^ 2 ≤ s ^ 2 := by
      have hlagrange : (u * R 0 0 + v * R 1 0) ^ 2 + (u * R 1 0 - v * R 0 0) ^ 2 =
          (u ^ 2 + v ^ 2) * (R 0 0 ^ 2 + R 1 0 ^ 2) := by ring
      nlinarith [sq_nonneg (u * R 1 0 - v * R 0 0)]
    have hcs : u * R 0 0 + v * R 1 0 ≤ s :=
      (le_abs_self _).trans ((abs_le_of_sq_le_sq hcs_sq hs_nonneg))
    change ‖A‖ ^ 2 + 2 - 2 * s ≤ _
    linarith

/-! ### 3. Cauchy–Green Strain Domination and Orientation Sharpness -/

private theorem frobenius_norm_transpose_mul_self_sub_one_sq_entries
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖Aᵀ * A - 1‖ ^ 2 =
      (A 0 0 ^ 2 + A 1 0 ^ 2 - 1) ^ 2 +
        2 * (A 0 0 * A 0 1 + A 1 0 * A 1 1) ^ 2 +
        (A 0 1 ^ 2 + A 1 1 ^ 2 - 1) ^ 2 := by
  have h00 : (Aᵀ * A - 1) 0 0 = A 0 0 ^ 2 + A 1 0 ^ 2 - 1 := by
    change (Aᵀ * A) 0 0 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [transpose_apply, Matrix.one_apply_eq]
    ring
  have h01 : (Aᵀ * A - 1) 0 1 = A 0 0 * A 0 1 + A 1 0 * A 1 1 := by
    change (Aᵀ * A) 0 1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [transpose_apply]
  have h10 : (Aᵀ * A - 1) 1 0 = A 0 0 * A 0 1 + A 1 0 * A 1 1 := by
    change (Aᵀ * A) 1 0 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [transpose_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have h11 : (Aᵀ * A - 1) 1 1 = A 0 1 ^ 2 + A 1 1 ^ 2 - 1 := by
    change (Aᵀ * A) 1 1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [transpose_apply, Matrix.one_apply_eq]
    ring
  rw [frobenius_norm_sq_fin_two (Aᵀ * A - 1), h00, h01, h10, h11]
  ring

/-- Exact polynomial identity for the squared Frobenius norm of the planar Cauchy–Green defect:
`‖Aᵀ * A - 1‖ ^ 2 = ‖A‖ ^ 4 - 2 * A.det ^ 2 - 2 * ‖A‖ ^ 2 + 2`. -/
theorem frobenius_norm_transpose_mul_self_sub_one_sq_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖Aᵀ * A - 1‖ ^ 2 = ‖A‖ ^ 4 - 2 * A.det ^ 2 - 2 * ‖A‖ ^ 2 + 2 := by
  rw [show ‖A‖ ^ 4 = (‖A‖ ^ 2) ^ 2 by ring, frobenius_norm_transpose_mul_self_sub_one_sq_entries,
    frobenius_norm_sq_fin_two A, det_fin_two]
  ring

/-- **Cauchy–Green strain domination**: for every `2 × 2` real matrix `A` with `0 ≤ A.det`,
`(A.distSpecialOrthogonal) ^ 2 ≤ ‖Aᵀ * A - 1‖ ^ 2`. -/
theorem distSpecialOrthogonal_fin_two_sq_le_norm_transpose_mul_self_sub_one_sq
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 ≤ A.det) :
    (A.distSpecialOrthogonal) ^ 2 ≤ ‖Aᵀ * A - 1‖ ^ 2 := by
  have hplus : 0 ≤ ‖A‖ ^ 2 + 2 * A.det := frobenius_norm_sq_add_two_mul_det_fin_two_nonneg A
  have hminus : 0 ≤ ‖A‖ ^ 2 - 2 * A.det := by
    rw [frobenius_norm_sq_sub_two_mul_det_fin_two]; positivity
  set s : ℝ := √(‖A‖ ^ 2 + 2 * A.det)
  set t : ℝ := √(‖A‖ ^ 2 - 2 * A.det)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht_le_s : t ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hs_sq : s ^ 2 = ‖A‖ ^ 2 + 2 * A.det := Real.sq_sqrt hplus
  have ht_sq : t ^ 2 = ‖A‖ ^ 2 - 2 * A.det := Real.sq_sqrt hminus
  set σ₁ : ℝ := (s + t) / 2
  set σ₂ : ℝ := (s - t) / 2
  have hσ₁_nonneg : 0 ≤ σ₁ := by simp only [σ₁]; linarith
  have hσ₂_nonneg : 0 ≤ σ₂ := by simp only [σ₂]; linarith
  have hsum : σ₁ + σ₂ = s := by simp only [σ₁, σ₂]; ring
  have hnorm_sq : ‖A‖ ^ 2 = σ₁ ^ 2 + σ₂ ^ 2 := by simp only [σ₁, σ₂]; linarith
  have hdet_eq : A.det = σ₁ * σ₂ := by simp only [σ₁, σ₂]; linarith
  have hnorm_fourth : ‖A‖ ^ 4 = (σ₁ ^ 2 + σ₂ ^ 2) ^ 2 := by
    calc ‖A‖ ^ 4 = (‖A‖ ^ 2) ^ 2 := by ring
      _ = (σ₁ ^ 2 + σ₂ ^ 2) ^ 2 := by rw [hnorm_sq]
  rw [distSpecialOrthogonal_fin_two_sq, frobenius_norm_transpose_mul_self_sub_one_sq_fin_two]
  change ‖A‖ ^ 2 + 2 - 2 * s ≤ ‖A‖ ^ 4 - 2 * A.det ^ 2 - 2 * ‖A‖ ^ 2 + 2
  rw [hnorm_fourth, hnorm_sq, hdet_eq, ← hsum]
  have hdiff :
      ((σ₁ ^ 2 + σ₂ ^ 2) ^ 2 - 2 * (σ₁ * σ₂) ^ 2 - 2 * (σ₁ ^ 2 + σ₂ ^ 2) + 2) -
        (σ₁ ^ 2 + σ₂ ^ 2 + 2 - 2 * (σ₁ + σ₂)) =
      σ₁ * (σ₁ + 2) * (σ₁ - 1) ^ 2 + σ₂ * (σ₂ + 2) * (σ₂ - 1) ^ 2 := by
    ring
  have hnonneg : 0 ≤ σ₁ * (σ₁ + 2) * (σ₁ - 1) ^ 2 + σ₂ * (σ₂ + 2) * (σ₂ - 1) ^ 2 := by positivity
  linarith

/-- Non-squared Cauchy–Green domination `A.distSpecialOrthogonal ≤ ‖Aᵀ * A - 1‖` for `0 ≤ A.det`. -/
theorem distSpecialOrthogonal_fin_two_le_norm_transpose_mul_self_sub_one
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : 0 ≤ A.det) :
    A.distSpecialOrthogonal ≤ ‖Aᵀ * A - 1‖ :=
  (sq_le_sq₀ (distSpecialOrthogonal_nonneg A) (norm_nonneg _)).mp
    (distSpecialOrthogonal_fin_two_sq_le_norm_transpose_mul_self_sub_one_sq hdet)

/-- **Orientation-reversal sharpness (`O(2) \ SO(2)`)**: for the reflection
`A = Matrix.diagonal ![1, (-1 : ℝ)]`, one has `A.det = -1 < 0`, `‖Matrix.toEuclideanLin A v‖ = ‖v‖`
for all `v`, and `‖Aᵀ * A - 1‖ ^ 2 = 0`, yet `(A.distSpecialOrthogonal) ^ 2 = 4`. -/
theorem det_and_norm_and_distSpecialOrthogonal_diagonal_one_neg_one :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (-1 : ℝ)]
    A.det = -1 ∧ A.det < 0 ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ‖Matrix.toEuclideanLin A v‖ = ‖v‖) ∧
      ‖Aᵀ * A - 1‖ ^ 2 = 0 ∧
      (A.distSpecialOrthogonal) ^ 2 = 4 := by
  intro A
  have hdet : A.det = -1 := by simp [A, det_diagonal, Fin.prod_univ_two]
  have hATA : Aᵀ * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hiso : ∀ v : EuclideanSpace ℝ (Fin 2), ‖Matrix.toEuclideanLin A v‖ = ‖v‖ := fun v ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖(A *ᵥ v.ofLp) 0‖ ^ 2 + ‖(A *ᵥ v.ofLp) 1‖ ^ 2 = ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hnormA : ‖A‖ ^ 2 = 2 := by
    rw [frobenius_norm_sq_fin_two]; simp [A]; norm_num
  refine ⟨hdet, by linarith, hiso, by simp [hATA], ?_⟩
  rw [distSpecialOrthogonal_fin_two_sq, hnormA, hdet]
  norm_num

/-! ### 4. Equilateral-Triangle Edge Frame and Theil's Quantitative $\mathrm{SO}(2)$ Rigidity -/

/-- First unit edge vector `(1, 0)` of the standard planar equilateral triangle. -/
noncomputable def equilateralEdge₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Definitional unfolding of `Matrix.equilateralEdge₁`. -/
theorem equilateralEdge₁_def : equilateralEdge₁ = WithLp.toLp 2 ![1, 0] := by rfl

@[simp, grind =]
theorem equilateralEdge₁_apply_zero : equilateralEdge₁ 0 = 1 := by rfl

@[simp, grind =]
theorem equilateralEdge₁_apply_one : equilateralEdge₁ 1 = 0 := by rfl

/-- Second unit edge vector `(1 / 2, √3 / 2)` of the standard planar equilateral triangle. -/
noncomputable def equilateralEdge₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, √3 / 2]

/-- Definitional unfolding of `Matrix.equilateralEdge₂`. -/
theorem equilateralEdge₂_def : equilateralEdge₂ = WithLp.toLp 2 ![1 / 2, √3 / 2] := by rfl

@[simp, grind =]
theorem equilateralEdge₂_apply_zero : equilateralEdge₂ 0 = 1 / 2 := by rfl

@[simp, grind =]
theorem equilateralEdge₂_apply_one : equilateralEdge₂ 1 = √3 / 2 := by rfl

/-- Third unit edge vector `equilateralEdge₁ - equilateralEdge₂ = (1 / 2, -√3 / 2)` of the standard
planar equilateral triangle. -/
noncomputable def equilateralEdge₃ : EuclideanSpace ℝ (Fin 2) := equilateralEdge₁ - equilateralEdge₂

/-- Definitional unfolding of `Matrix.equilateralEdge₃`. -/
theorem equilateralEdge₃_def : equilateralEdge₃ = equilateralEdge₁ - equilateralEdge₂ := by rfl

@[simp, grind =]
theorem equilateralEdge₃_apply_zero : equilateralEdge₃ 0 = 1 / 2 := by
  change (1 : ℝ) - 1 / 2 = 1 / 2
  norm_num

@[simp, grind =]
theorem equilateralEdge₃_apply_one : equilateralEdge₃ 1 = -(√3 / 2) := by
  change (0 : ℝ) - √3 / 2 = -(√3 / 2)
  ring

/-- Indexed family `![equilateralEdge₁, equilateralEdge₂, equilateralEdge₃]` of the three unit
equilateral-triangle edge vectors in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def equilateralEdge : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![equilateralEdge₁, equilateralEdge₂, equilateralEdge₃]

/-- Definitional unfolding of `Matrix.equilateralEdge`. -/
theorem equilateralEdge_def :
    equilateralEdge = ![equilateralEdge₁, equilateralEdge₂, equilateralEdge₃] := by rfl

@[simp, grind =]
theorem equilateralEdge_zero : equilateralEdge 0 = equilateralEdge₁ := by rfl

@[simp, grind =]
theorem equilateralEdge_one : equilateralEdge 1 = equilateralEdge₂ := by rfl

@[simp, grind =]
theorem equilateralEdge_two : equilateralEdge 2 = equilateralEdge₃ := by rfl

@[simp, grind =]
theorem norm_equilateralEdge₁ : ‖equilateralEdge₁‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [equilateralEdge₁]

@[simp, grind =]
theorem norm_equilateralEdge₂ : ‖equilateralEdge₂‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [equilateralEdge₂, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
  norm_num

@[simp, grind =]
theorem norm_equilateralEdge₃ : ‖equilateralEdge₃‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [equilateralEdge₃, equilateralEdge₁, equilateralEdge₂, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by positivity)
  nlinarith

@[simp, grind =]
theorem norm_equilateralEdge (i : Fin 3) : ‖equilateralEdge i‖ = 1 := by
  fin_cases i
  · exact norm_equilateralEdge₁
  · exact norm_equilateralEdge₂
  · exact norm_equilateralEdge₃

private theorem norm_toEuclideanLin_equilateralEdge₁_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖Matrix.toEuclideanLin A equilateralEdge₁‖ ^ 2 = A 0 0 ^ 2 + A 1 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖(A *ᵥ equilateralEdge₁.ofLp) 0‖ ^ 2 + ‖(A *ᵥ equilateralEdge₁.ofLp) 1‖ ^ 2 = _
  simp [equilateralEdge₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem norm_toEuclideanLin_equilateralEdge₂_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖Matrix.toEuclideanLin A equilateralEdge₂‖ ^ 2 =
      (A 0 0 * (1 / 2) + A 0 1 * (√3 / 2)) ^ 2 +
        (A 1 0 * (1 / 2) + A 1 1 * (√3 / 2)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖(A *ᵥ equilateralEdge₂.ofLp) 0‖ ^ 2 + ‖(A *ᵥ equilateralEdge₂.ofLp) 1‖ ^ 2 = _
  simp [equilateralEdge₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem norm_toEuclideanLin_equilateralEdge₃_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖Matrix.toEuclideanLin A equilateralEdge₃‖ ^ 2 =
      (A 0 0 * (1 / 2) - A 0 1 * (√3 / 2)) ^ 2 +
        (A 1 0 * (1 / 2) - A 1 1 * (√3 / 2)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖(A *ᵥ equilateralEdge₃.ofLp) 0‖ ^ 2 + ‖(A *ᵥ equilateralEdge₃.ofLp) 1‖ ^ 2 = _
  simp only [equilateralEdge₃, equilateralEdge₁, equilateralEdge₂, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  ring

/-- **Exact Cauchy–Green strain reconstruction from equilateral-triangle edge stretches**: for every
`A : Matrix (Fin 2) (Fin 2) ℝ`, `‖Aᵀ * A - 1‖ ^ 2` is an exact nonnegative quadratic combination of
`δ_i = ‖A v_i‖ ^ 2 - 1` (`i = 1, 2, 3`). -/
theorem frobenius_norm_transpose_mul_self_sub_one_sq_equilateral (A : Matrix (Fin 2) (Fin 2) ℝ) :
    let δ₁ := ‖Matrix.toEuclideanLin A equilateralEdge₁‖ ^ 2 - 1
    let δ₂ := ‖Matrix.toEuclideanLin A equilateralEdge₂‖ ^ 2 - 1
    let δ₃ := ‖Matrix.toEuclideanLin A equilateralEdge₃‖ ^ 2 - 1
    ‖Aᵀ * A - 1‖ ^ 2 =
      δ₁ ^ 2 + 2 / 3 * (δ₂ - δ₃) ^ 2 + 1 / 9 * (2 * δ₂ + 2 * δ₃ - δ₁) ^ 2 := by
  intro δ₁ δ₂ δ₃
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have he11 : A 0 0 ^ 2 + A 1 0 ^ 2 - 1 = δ₁ := by
    simp only [δ₁, norm_toEuclideanLin_equilateralEdge₁_sq]
  have hδ_diff : δ₂ - δ₃ = √3 * (A 0 0 * A 0 1 + A 1 0 * A 1 1) := by
    simp only [δ₂, δ₃, norm_toEuclideanLin_equilateralEdge₂_sq,
      norm_toEuclideanLin_equilateralEdge₃_sq]; ring
  have he12 : 2 * (A 0 0 * A 0 1 + A 1 0 * A 1 1) ^ 2 = 2 / 3 * (δ₂ - δ₃) ^ 2 := by
    rw [hδ_diff]; nlinarith [h3]
  have he22 : A 0 1 ^ 2 + A 1 1 ^ 2 - 1 = (2 * δ₂ + 2 * δ₃ - δ₁) / 3 := by
    simp only [δ₁, δ₂, δ₃, norm_toEuclideanLin_equilateralEdge₁_sq,
      norm_toEuclideanLin_equilateralEdge₂_sq, norm_toEuclideanLin_equilateralEdge₃_sq]
    nlinarith [h3]
  rw [frobenius_norm_transpose_mul_self_sub_one_sq_entries A, he11, he12, he22]
  ring

/-- **Theil's quantitative equilateral-triangle $\mathrm{SO}(2)$ rigidity lemma (general
$\alpha_0 \ge 0$)**: if `0 ≤ α₀`, `0 ≤ A.det`, and `|‖A (equilateralEdge i)‖ - 1| ≤ α₀` for all
`i : Fin 3`, then `(A.distSpecialOrthogonal) ^ 2` is bounded by
`58 / 9 * (α₀ + 2) ^ 2 * max_i |‖A (equilateralEdge i)‖ - 1| ^ 2`. -/
theorem distSpecialOrthogonal_sq_le_equilateral_of_le {A : Matrix (Fin 2) (Fin 2) ℝ} {α₀ : ℝ}
    (hα₀ : 0 ≤ α₀) (hdet : 0 ≤ A.det)
    (hA : ∀ i : Fin 3, |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ≤ α₀) :
    (A.distSpecialOrthogonal) ^ 2 ≤
      58 / 9 * (α₀ + 2) ^ 2 *
        Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 3 ↦ |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ^ 2) := by
  set S : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin 3 ↦ |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ^ 2)
  have hS_nonneg : 0 ≤ S :=
    (sq_nonneg _).trans (Finset.le_sup'
      (fun i : Fin 3 ↦ |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ^ 2)
      (Finset.mem_univ 0))
  set ε : ℝ := √S
  have hε_nonneg : 0 ≤ ε := Real.sqrt_nonneg S
  have hε_sq : ε ^ 2 = S := Real.sq_sqrt hS_nonneg
  have hη_le : ∀ i : Fin 3, |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ≤ ε := fun i ↦ by
    refine le_of_sq_le_sq ?_ hε_nonneg
    rw [hε_sq]
    exact Finset.le_sup'
      (fun j : Fin 3 ↦ |‖Matrix.toEuclideanLin A (equilateralEdge j)‖ - 1| ^ 2)
      (Finset.mem_univ i)
  set M : ℝ := (α₀ + 2) * ε
  have hM_nonneg : 0 ≤ M := mul_nonneg (by linarith) hε_nonneg
  have hδ_le : ∀ i : Fin 3,
      |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ ^ 2 - 1| ≤ M := fun i ↦ by
    set r : ℝ := ‖Matrix.toEuclideanLin A (equilateralEdge i)‖
    have hr_nonneg : 0 ≤ r := norm_nonneg _
    have hr_sub : |r - 1| ≤ α₀ := hA i
    have hr_eps : |r - 1| ≤ ε := hη_le i
    have hr_le : r + 1 ≤ α₀ + 2 := by linarith [(abs_le.mp hr_sub).2]
    have hfac : |r ^ 2 - 1| = (r + 1) * |r - 1| := by
      rw [show r ^ 2 - 1 = (r + 1) * (r - 1) by ring, abs_mul, abs_of_nonneg (by positivity)]
    rw [hfac]
    exact mul_le_mul hr_le hr_eps (abs_nonneg _) (by positivity)
  set δ₁ := ‖Matrix.toEuclideanLin A equilateralEdge₁‖ ^ 2 - 1
  set δ₂ := ‖Matrix.toEuclideanLin A equilateralEdge₂‖ ^ 2 - 1
  set δ₃ := ‖Matrix.toEuclideanLin A equilateralEdge₃‖ ^ 2 - 1
  obtain ⟨h1l, h1u⟩ := abs_le.mp (hδ_le 0)
  obtain ⟨h2l, h2u⟩ := abs_le.mp (hδ_le 1)
  obtain ⟨h3l, h3u⟩ := abs_le.mp (hδ_le 2)
  simp only [equilateralEdge_zero] at h1l h1u
  simp only [equilateralEdge_one] at h2l h2u
  simp only [equilateralEdge_two] at h3l h3u
  have hsq1 : δ₁ ^ 2 ≤ M ^ 2 := by change (-M ≤ δ₁) at h1l; change (δ₁ ≤ M) at h1u; nlinarith
  have hsq23 : (δ₂ - δ₃) ^ 2 ≤ (2 * M) ^ 2 := by
    change (-M ≤ δ₂) at h2l; change (δ₂ ≤ M) at h2u
    change (-M ≤ δ₃) at h3l; change (δ₃ ≤ M) at h3u
    nlinarith
  have hsq_lin : (2 * δ₂ + 2 * δ₃ - δ₁) ^ 2 ≤ (5 * M) ^ 2 := by
    change (-M ≤ δ₁) at h1l; change (δ₁ ≤ M) at h1u
    change (-M ≤ δ₂) at h2l; change (δ₂ ≤ M) at h2u
    change (-M ≤ δ₃) at h3l; change (δ₃ ≤ M) at h3u
    nlinarith
  have hCG : ‖Aᵀ * A - 1‖ ^ 2 ≤ 58 / 9 * (α₀ + 2) ^ 2 * S := by
    rw [frobenius_norm_transpose_mul_self_sub_one_sq_equilateral A]
    have hM_sq : M ^ 2 = (α₀ + 2) ^ 2 * S := by
      calc M ^ 2 = (α₀ + 2) ^ 2 * ε ^ 2 := by simp only [M]; ring
        _ = (α₀ + 2) ^ 2 * S := by rw [hε_sq]
    nlinarith
  exact (distSpecialOrthogonal_fin_two_sq_le_norm_transpose_mul_self_sub_one_sq hdet).trans hCG

/-- **Theil's equilateral-triangle $\mathrm{SO}(2)$ rigidity lemma at $\alpha_0 = 1$ with explicit
constant $C = 58$**: if `0 ≤ A.det` and `|‖A (equilateralEdge i)‖ - 1| ≤ 1` for all `i : Fin 3`,
then `(A.distSpecialOrthogonal) ^ 2 ≤ 58 * max_i |‖A (equilateralEdge i)‖ - 1| ^ 2`. -/
theorem distSpecialOrthogonal_sq_le_fifty_eight_mul_equilateral {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 ≤ A.det)
    (hA : ∀ i : Fin 3, |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ≤ 1) :
    (A.distSpecialOrthogonal) ^ 2 ≤
      58 * Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ^ 2) :=
  calc (A.distSpecialOrthogonal) ^ 2
      ≤ 58 / 9 * ((1 : ℝ) + 2) ^ 2 * Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 3 ↦ |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ^ 2) :=
        distSpecialOrthogonal_sq_le_equilateral_of_le zero_le_one hdet hA
    _ = 58 * Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin 3 ↦ |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ^ 2) := by
        ring

/-- Sum-of-squares form of Theil's $\alpha_0 = 1$ equilateral-triangle $\mathrm{SO}(2)$ rigidity
bound with explicit constant $C = 58$. -/
theorem distSpecialOrthogonal_sq_le_fifty_eight_mul_sum_equilateral {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 ≤ A.det)
    (hA : ∀ i : Fin 3, |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ≤ 1) :
    (A.distSpecialOrthogonal) ^ 2 ≤
      58 * ∑ i : Fin 3, (‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1) ^ 2 := by
  refine (distSpecialOrthogonal_sq_le_fifty_eight_mul_equilateral hdet hA).trans ?_
  gcongr
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  rw [sq_abs]
  exact Finset.single_le_sum
    (f := fun j : Fin 3 ↦ (‖Matrix.toEuclideanLin A (equilateralEdge j)‖ - 1) ^ 2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- **Theil's quantitative equilateral-triangle $\mathrm{SO}(2)$ rigidity theorem** (existential
positive-constant form): there exists `C > 0` (explicitly `C = 58`) such that for every `2 × 2`
real matrix `A` with `0 < A.det` and `|‖A (equilateralEdge i)‖ - 1| ≤ 1` for all `i : Fin 3`,
`(A.distSpecialOrthogonal) ^ 2 ≤ C * sup_i |‖A (equilateralEdge i)‖ - 1| ^ 2`. -/
theorem exists_pos_distSpecialOrthogonal_sq_le_equilateral :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < A.det →
      (∀ i : Fin 3, |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ≤ 1) →
        (A.distSpecialOrthogonal) ^ 2 ≤
          C * Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin 3 ↦ |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ^ 2) :=
  ⟨58, by norm_num, fun _ hdet hA ↦
    distSpecialOrthogonal_sq_le_fifty_eight_mul_equilateral hdet.le hA⟩

/-- Unindexed binary-`max` form of Theil's quantitative equilateral-triangle $\mathrm{SO}(2)$
rigidity theorem on `equilateralEdge₁`, `equilateralEdge₂`, and `equilateralEdge₃`. -/
theorem exists_pos_distSpecialOrthogonal_sq_le_max_equilateral :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < A.det →
      |‖Matrix.toEuclideanLin A equilateralEdge₁‖ - 1| ≤ 1 →
      |‖Matrix.toEuclideanLin A equilateralEdge₂‖ - 1| ≤ 1 →
      |‖Matrix.toEuclideanLin A equilateralEdge₃‖ - 1| ≤ 1 →
        (A.distSpecialOrthogonal) ^ 2 ≤
          C * max (|‖Matrix.toEuclideanLin A equilateralEdge₁‖ - 1| ^ 2)
            (max (|‖Matrix.toEuclideanLin A equilateralEdge₂‖ - 1| ^ 2)
              (|‖Matrix.toEuclideanLin A equilateralEdge₃‖ - 1| ^ 2)) := by
  refine ⟨58, by norm_num, fun A hdet h1 h2 h3 ↦ ?_⟩
  have hA : ∀ i : Fin 3, |‖Matrix.toEuclideanLin A (equilateralEdge i)‖ - 1| ≤ 1 := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  refine (distSpecialOrthogonal_sq_le_fifty_eight_mul_equilateral hdet.le hA).trans ?_
  gcongr
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end Matrix

end
