module

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.Probability.Concentration.LeverageScoreSampling

import TauCeti.Analysis.InnerProductSpace.Projection.Trace
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Subspace Coherence, Khatri–Rao Full Rank, and Column-Pivoted QR

This module develops subspace coherence in finite-dimensional Euclidean spaces
(`namespace PaperLib.Submodule`) together with leverage-score bridges, Khatri–Rao full-column-rank
criteria, and constructive greedy column-pivoted QR factorization (`namespace PaperLib.Matrix`)
for low-rank matrix completion and tensor recovery.

## Main declarations

- `PaperLib.Submodule.coherence`, `PaperLib.Submodule.coherence_def`,
  `PaperLib.Submodule.coherence_bot`, `PaperLib.Submodule.coherence_nonneg`,
  `PaperLib.Submodule.coherence_top`,
  `PaperLib.Submodule.one_le_coherence`, `PaperLib.Submodule.coherence_le_card_div_finrank`,
  `PaperLib.Submodule.norm_sq_starProjection_single_le`,
  `PaperLib.Submodule.norm_starProjection_mono`, `PaperLib.Submodule.norm_sq_starProjection_mono`,
  `PaperLib.Submodule.norm_sq_apply_le_norm_sq_mul_starProjection`,
  `PaperLib.Submodule.norm_sq_apply_le_coherence`: subspace coherence
  `(n / r) * max_i ‖P_U e_i‖²` (guarded to `0` at `U = ⊥`), projection monotonicity under `V ≤ U`,
  range bounds `1 ≤ μ(U) ≤ n / r`, and unit-vector coordinate delocalization bounds.
- `PaperLib.Matrix.starProjection_range_toEuclideanLin_of_isUnitaryCols`,
  `PaperLib.Matrix.leverageScore_eq_norm_sq_starProjection`,
  `PaperLib.Matrix.coherence_range_toEuclideanLin_of_isUnitaryCols`,
  `PaperLib.Matrix.finrank_range_toEuclideanLin_eq_rank`: bridge between orthonormal-column bases
  (`Qᴴ * Q = 1`), orthogonal range projections `Q * Qᴴ`, row leverage scores, and subspace
  coherence.
- `PaperLib.Matrix.mulVec_injective_khatriRao`,
  `PaperLib.Matrix.mulVec_injective_khatriRao_of_injective`,
  `PaperLib.Matrix.rank_khatriRao_eq_card`: full column rank of the column-wise Khatri–Rao product
  `A.khatriRao B` over any integral domain (assuming nonzero columns in `A` and injective
  `B.mulVec`).
- `PaperLib.Matrix.colPivotPerm`, `PaperLib.Matrix.colPivotPerm_zero_left`,
  `PaperLib.Matrix.colPivotPerm_zero_right`, `PaperLib.Matrix.colPivotPerm_succ_succ_spec`,
  `PaperLib.Matrix.exists_qr_colPivot`,
  `PaperLib.Matrix.mulVec_injective_transpose_submatrix_colPivot`,
  `PaperLib.Matrix.exists_isUnit_row_submatrix_of_mulVec_injective`: constructive greedy
  column-pivoted Householder QR factorization (`Golub–Van Loan` Algorithm 5.4.1) and
  rank-revealing row/column submatrix selection.
- `PaperLib.Submodule.coherence_top_fin_two`, `PaperLib.Submodule.coherence_span_single_fin_two`,
  `PaperLib.Submodule.coherence_span_ones_fin_two`,
  `PaperLib.Matrix.mulVec_injective_khatriRao_fin_two`,
  `PaperLib.Matrix.not_mulVec_injective_khatriRao_zero_fin_two`,
  `PaperLib.Matrix.witnessTwoThree`, `PaperLib.Matrix.colPivotPerm_witness_fin_two_three`,
  `PaperLib.Matrix.exists_qr_colPivot_witness_fin_two_three`: concrete `Fin 2` / `Fin 3` sharpness
  and non-vacuity witnesses.

## References

* Cullen Haselby, Santhosh Karnik, Mark Iwen, *Tensor Sandwich: Tensor Completion for Low
  CP-Rank Tensors via Adaptive Random Sampling*, arXiv:2307.01297 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

/-! ### 1. Subspace coherence and orthogonal projection bounds (`namespace PaperLib.Submodule`) -/

namespace PaperLib.Submodule

open _root_.Submodule

section ProjectionMono

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Monotonicity of orthogonal projection norm**: if `V ≤ U` are complete subspaces of an inner
product space `E`, then `‖V.starProjection x‖ ≤ ‖U.starProjection x‖` for every `x : E`. -/
theorem norm_starProjection_mono {V U : Submodule 𝕜 E} [CompleteSpace V] [CompleteSpace U]
    (hVU : V ≤ U) (x : E) : ‖V.starProjection x‖ ≤ ‖U.starProjection x‖ := by
  calc ‖V.starProjection x‖
      = ‖V.starProjection (U.starProjection x)‖ := by
        rw [← ContinuousLinearMap.comp_apply, starProjection_comp_starProjection_of_le hVU]
    _ ≤ ‖U.starProjection x‖ := V.norm_starProjection_apply_le _

/-- **Monotonicity of squared orthogonal projection norm**: if `V ≤ U` are complete subspaces,
then `‖V.starProjection x‖ ^ 2 ≤ ‖U.starProjection x‖ ^ 2`. -/
theorem norm_sq_starProjection_mono {V U : Submodule 𝕜 E} [CompleteSpace V] [CompleteSpace U]
    (hVU : V ≤ U) (x : E) : ‖V.starProjection x‖ ^ 2 ≤ ‖U.starProjection x‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_starProjection_mono hVU x) 2

end ProjectionMono

section CoherenceHelpers

private lemma nonempty_of_finrank_submodule_ne_zero {𝕜 ι : Type*} [RCLike 𝕜]
    {U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)} (hU : Module.finrank 𝕜 U ≠ 0) : Nonempty ι := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  let _ : IsEmpty ι := hempty
  exact hU Module.finrank_zero_of_subsingleton

private lemma univ_nonempty_of_finrank_submodule_ne_zero {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)} (hU : Module.finrank 𝕜 U ≠ 0) :
    (Finset.univ : Finset ι).Nonempty :=
  Finset.univ_nonempty_iff.mpr (nonempty_of_finrank_submodule_ne_zero hU)

end CoherenceHelpers

section Coherence

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The **subspace coherence** `μ(U) = (n / r) * max_i ‖U.starProjection e_i‖ ^ 2` of a subspace
`U ≤ EuclideanSpace 𝕜 ι` (`n = Fintype.card ι`, `r = Module.finrank 𝕜 U`), guarded to `0` when
`Module.finrank 𝕜 U = 0` (`U = ⊥`). -/
noncomputable def coherence (U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) : ℝ :=
  if h : Module.finrank 𝕜 U = 0 then 0
  else ((Fintype.card ι : ℝ) / (Module.finrank 𝕜 U : ℝ)) *
    Finset.univ.sup' (univ_nonempty_of_finrank_submodule_ne_zero h)
      (fun i : ι ↦ ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2)

/-- Definitional expansion of `PaperLib.Submodule.coherence`. -/
theorem coherence_def (U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    coherence U =
      if h : Module.finrank 𝕜 U = 0 then 0
      else ((Fintype.card ι : ℝ) / (Module.finrank 𝕜 U : ℝ)) *
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (by
          by_contra hempty
          rw [not_nonempty_iff] at hempty
          let _ : IsEmpty ι := hempty
          exact h Module.finrank_zero_of_subsingleton))
          (fun i : ι ↦ ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2) := by
  rfl

/-- Guarded totalization: the trivial subspace `⊥` has coherence `0`. -/
@[simp, grind =] theorem coherence_bot :
    coherence (⊥ : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) = 0 := by
  simp [coherence_def]

/-- Simplified formula for `PaperLib.Submodule.coherence` when `U ≠ ⊥` and `ι` is nonempty. -/
theorem coherence_eq_of_ne_bot [Nonempty ι] {U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)}
    (hU : U ≠ ⊥) :
    coherence U = ((Fintype.card ι : ℝ) / (Module.finrank 𝕜 U : ℝ)) *
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : ι ↦ ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2) := by
  have hpos : Module.finrank 𝕜 U ≠ 0 := mt Submodule.finrank_eq_zero.mp hU
  simp [coherence_def, hpos]

/-- Coherence is always nonnegative (`0 ≤ coherence U`). -/
theorem coherence_nonneg (U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) : 0 ≤ coherence U := by
  rw [coherence_def]
  split_ifs with h
  · exact le_rfl
  · obtain ⟨i₀, hi₀⟩ := univ_nonempty_of_finrank_submodule_ne_zero h
    refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    exact (sq_nonneg _).trans (Finset.le_sup'
      (f := fun i : ι ↦ ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2) hi₀)

/-- Over a nonempty coordinate index type `ι`, the full space `⊤` has coherence `1`. -/
theorem coherence_top [Nonempty ι] :
    coherence (⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) = 1 := by
  have htop : Module.finrank 𝕜 (⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) = Fintype.card ι := by
    rw [finrank_top, finrank_euclideanSpace]
  rw [coherence_eq_of_ne_bot top_ne_bot, htop,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  have hsingle (i : ι) :
      ‖(⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 ι)).starProjection
          (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 = 1 := by
    rw [Submodule.starProjection_top, ContinuousLinearMap.id_apply,
      PiLp.norm_single, norm_one, one_pow]
  simp_rw [hsingle]
  exact Finset.sup'_const Finset.univ_nonempty (1 : ℝ)

/-- Any nontrivial subspace `U ≠ ⊥` has coherence at least `1`. -/
theorem one_le_coherence {U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)} (hU : U ≠ ⊥) :
    1 ≤ coherence U := by
  have hne : Module.finrank 𝕜 U ≠ 0 := mt Submodule.finrank_eq_zero.mp hU
  have : Nonempty ι := nonempty_of_finrank_submodule_ne_zero hne
  have hr_pos : (0 : ℝ) < Module.finrank 𝕜 U := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [coherence_eq_of_ne_bot hU]
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : ι ↦ ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2)
  have hsum_le : (Module.finrank 𝕜 U : ℝ) ≤ (Fintype.card ι : ℝ) * M := by
    have hsum := U.sum_norm_sq_starProjection (EuclideanSpace.basisFun ι 𝕜)
    simp_rw [EuclideanSpace.basisFun_apply] at hsum
    rw [← hsum]
    calc ∑ i : ι, ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2
        ≤ ∑ _i : ι, M := Finset.sum_le_sum fun i hi ↦ Finset.le_sup'
          (f := fun j : ι ↦ ‖U.starProjection (EuclideanSpace.single j (1 : 𝕜))‖ ^ 2) hi
      _ = (Fintype.card ι : ℝ) * M := by simp
  have hdiv : (Module.finrank 𝕜 U : ℝ) / (Fintype.card ι : ℝ) ≤ M :=
    (div_le_iff₀' hn_pos).mpr hsum_le
  calc (1 : ℝ) = ((Fintype.card ι : ℝ) / (Module.finrank 𝕜 U : ℝ)) *
        ((Module.finrank 𝕜 U : ℝ) / (Fintype.card ι : ℝ)) := by
          field_simp [hn_pos.ne', hr_pos.ne']
    _ ≤ ((Fintype.card ι : ℝ) / (Module.finrank 𝕜 U : ℝ)) * M :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)

/-- Subspace coherence is never zero on a nontrivial subspace (`coherence U = 0 ↔ U = ⊥`). -/
@[simp, grind =] theorem coherence_eq_zero_iff {U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)} :
    coherence U = 0 ↔ U = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ by rw [hbot, coherence_bot]⟩
  by_contra hne
  have h1 := one_le_coherence hne
  linarith

/-- Subspace coherence is always bounded above by `Fintype.card ι / Module.finrank 𝕜 U`. -/
theorem coherence_le_card_div_finrank (U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    coherence U ≤ (Fintype.card ι : ℝ) / (Module.finrank 𝕜 U : ℝ) := by
  rw [coherence_def]
  split_ifs with h
  · simp [h]
  · have hsup : Finset.univ.sup' (univ_nonempty_of_finrank_submodule_ne_zero h)
        (fun i : ι ↦ ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2) ≤ 1 := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have h1 : ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ≤ 1 :=
        (U.norm_starProjection_apply_le _).trans_eq
          (by rw [PiLp.norm_single, norm_one])
      nlinarith [norm_nonneg (U.starProjection (EuclideanSpace.single i (1 : 𝕜)))]
    calc ((Fintype.card ι : ℝ) / (Module.finrank 𝕜 U : ℝ)) * _
        ≤ ((Fintype.card ι : ℝ) / (Module.finrank 𝕜 U : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hsup (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (Fintype.card ι : ℝ) / (Module.finrank 𝕜 U : ℝ) := mul_one _

/-- Every coordinate projection squared norm is bounded by `coherence U * r / n`. -/
theorem norm_sq_starProjection_single_le (U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) (i : ι) :
    ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 ≤
      coherence U * (Module.finrank 𝕜 U : ℝ) / (Fintype.card ι : ℝ) := by
  have : Nonempty ι := ⟨i⟩
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hU : U = ⊥
  · subst hU; simp
  · have hr : Module.finrank 𝕜 U ≠ 0 := mt Submodule.finrank_eq_zero.mp hU
    have hr_pos : (0 : ℝ) < Module.finrank 𝕜 U := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    rw [coherence_eq_of_ne_bot hU]
    have heq : ((Fintype.card ι : ℝ) / (Module.finrank 𝕜 U : ℝ)) *
          Finset.univ.sup' Finset.univ_nonempty
            (fun j : ι ↦ ‖U.starProjection (EuclideanSpace.single j (1 : 𝕜))‖ ^ 2) *
          (Module.finrank 𝕜 U : ℝ) / (Fintype.card ι : ℝ) =
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : ι ↦ ‖U.starProjection (EuclideanSpace.single j (1 : 𝕜))‖ ^ 2) := by
      field_simp [hn_pos.ne', hr_pos.ne']
    rw [heq]
    exact Finset.le_sup'
      (f := fun j : ι ↦ ‖U.starProjection (EuclideanSpace.single j (1 : 𝕜))‖ ^ 2)
      (Finset.mem_univ i)

/-- **Coordinate delocalization via projection norm**: every `y ∈ U` satisfies
`|y_i|² ≤ ‖y‖² * ‖U.starProjection e_i‖²`. -/
theorem norm_sq_apply_le_norm_sq_mul_starProjection
    {U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)} {y : EuclideanSpace 𝕜 ι} (hy : y ∈ U) (i : ι) :
    ‖y.ofLp i‖ ^ 2 ≤
      ‖y‖ ^ 2 * ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 := by
  have hy_eq : y.ofLp i = ⟪U.starProjection (EuclideanSpace.single i (1 : 𝕜)), y⟫_𝕜 := by
    calc y.ofLp i = ⟪EuclideanSpace.single i (1 : 𝕜), y⟫_𝕜 := by
          rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      _ = ⟪EuclideanSpace.single i (1 : 𝕜), U.starProjection y⟫_𝕜 := by
          rw [U.starProjection_eq_self_iff.mpr hy]
      _ = ⟪U.starProjection (EuclideanSpace.single i (1 : 𝕜)), y⟫_𝕜 :=
          (U.inner_starProjection_left_eq_right _ _).symm
  have hcs : ‖y.ofLp i‖ ≤ ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ * ‖y‖ := by
    rw [hy_eq]; exact norm_inner_le_norm _ _
  calc ‖y.ofLp i‖ ^ 2
      ≤ (‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = ‖y‖ ^ 2 * ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 := by ring

/-- **Coordinate delocalization via subspace coherence**: every unit vector `y ∈ U` satisfies
`|y_i|² ≤ coherence U * r / n`. -/
theorem norm_sq_apply_le_coherence {U : Submodule 𝕜 (EuclideanSpace 𝕜 ι)}
    {y : EuclideanSpace 𝕜 ι} (hy : y ∈ U) (hnorm : ‖y‖ = 1) (i : ι) :
    ‖y.ofLp i‖ ^ 2 ≤ coherence U * (Module.finrank 𝕜 U : ℝ) / (Fintype.card ι : ℝ) := by
  calc ‖y.ofLp i‖ ^ 2
      ≤ ‖y‖ ^ 2 * ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 :=
        norm_sq_apply_le_norm_sq_mul_starProjection hy i
    _ = ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 := by rw [hnorm, one_pow, one_mul]
    _ ≤ coherence U * (Module.finrank 𝕜 U : ℝ) / (Fintype.card ι : ℝ) :=
        norm_sq_starProjection_single_le U i

end Coherence

end PaperLib.Submodule

/-! ### 2. Leverage-score bridges, Khatri–Rao rank,
  and column-pivoted QR (`namespace PaperLib.Matrix`) -/

namespace PaperLib.Matrix

open _root_.Matrix

section LeverageCoherenceBridge

variable {𝕜 ι κ : Type*} [RCLike 𝕜]

/-- **Orthogonal range projection of an orthonormal-column matrix**: if `Q : Matrix ι κ 𝕜` has
unitary columns (`Qᴴ * Q = 1`), then the orthogonal projection onto
`LinearMap.range Q.toEuclideanLin` is `(Q * Qᴴ).toEuclideanLin`. -/
theorem starProjection_range_toEuclideanLin_of_isUnitaryCols
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Q : Matrix ι κ 𝕜} (hQ : Q.IsUnitaryCols) (x : EuclideanSpace 𝕜 ι) :
    (LinearMap.range Q.toEuclideanLin).starProjection x = (Q * Qᴴ).toEuclideanLin x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · refine ⟨Qᴴ.toEuclideanLin x, ?_⟩
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  · rintro _ ⟨v, rfl⟩
    rw [inner_sub_left, sub_eq_zero]
    have hQQ : (Qᴴ * Q).toEuclideanLin v = v := by
      rw [isUnitaryCols_iff.mp hQ, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
    have h1 : ⟪(Q * Qᴴ).toEuclideanLin x, Q.toEuclideanLin v⟫_𝕜 =
        ⟪Qᴴ.toEuclideanLin x, Qᴴ.toEuclideanLin (Q.toEuclideanLin v)⟫_𝕜 := by
      rw [show (Q * Qᴴ).toEuclideanLin x = Q.toEuclideanLin (Qᴴ.toEuclideanLin x) by
            simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply],
          ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
    have h2 : Qᴴ.toEuclideanLin (Q.toEuclideanLin v) = v := by
      simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hQQ
    rw [h1, h2, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- **Leverage score = squared projection norm**: when `Q.IsUnitaryCols`, the `i`-th row leverage
score `Matrix.leverageScore Q i` equals `‖(range Q.toEuclideanLin).starProjection e_i‖²`. -/
theorem leverageScore_eq_norm_sq_starProjection
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Q : Matrix ι κ 𝕜} (hQ : Q.IsUnitaryCols) (i : ι) :
    Q.leverageScore i =
      ‖(LinearMap.range Q.toEuclideanLin).starProjection
        (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 := by
  set U := LinearMap.range Q.toEuclideanLin
  have hre : ‖U.starProjection (EuclideanSpace.single i (1 : 𝕜))‖ ^ 2 =
      RCLike.re ⟪U.starProjection (EuclideanSpace.single i (1 : 𝕜)),
        EuclideanSpace.single i (1 : 𝕜)⟫_𝕜 := by
    rw [Submodule.re_inner_starProjection_eq_normSq, Submodule.starProjection_apply,
      Submodule.norm_coe]
  rw [hre, starProjection_range_toEuclideanLin_of_isUnitaryCols hQ,
    EuclideanSpace.inner_single_right, one_mul, RCLike.conj_re]
  have hentry : ((Q * Qᴴ).toEuclideanLin (EuclideanSpace.single i (1 : 𝕜))).ofLp i =
      (Q * Qᴴ) i i := by
    rw [toLpLin_apply, WithLp.ofLp_toLp, EuclideanSpace.single, PiLp.ofLp_single,
      mulVec_single_one, col_apply]
  rw [hentry, Matrix.mul_apply, map_sum, leverageScore_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- **Column-space dimension equals matrix rank**:
`Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin) = A.rank`. -/
theorem finrank_range_toEuclideanLin_eq_rank
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ 𝕜) :
    Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin) = A.rank :=
  (Matrix.rank_eq_finrank_range_toEuclideanLin A).symm

/-- **Coherence of an orthonormal-column range**: when `Q.IsUnitaryCols` and `[Nonempty κ]`,
`PaperLib.Submodule.coherence (LinearMap.range Q.toEuclideanLin)` equals
`(card ι / card κ) * max_i Q.leverageScore i`. -/
theorem coherence_range_toEuclideanLin_of_isUnitaryCols
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {Q : Matrix ι κ 𝕜} (hQ : Q.IsUnitaryCols) :
    PaperLib.Submodule.coherence (LinearMap.range Q.toEuclideanLin) =
      ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) *
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
          (Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hQ.card_le)))
          (fun i : ι ↦ Q.leverageScore i) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hQ.card_le)
  have hfin : Module.finrank 𝕜 (LinearMap.range Q.toEuclideanLin) = Fintype.card κ := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hQ.rank_eq_card]
  have hne_bot : LinearMap.range Q.toEuclideanLin ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfin
    exact Fintype.card_ne_zero hfin.symm
  rw [PaperLib.Submodule.coherence_eq_of_ne_bot hne_bot, hfin]
  simp_rw [← leverageScore_eq_norm_sq_starProjection hQ]

end LeverageCoherenceBridge

section KhatriRaoRank

/-- **Full column rank of the Khatri–Rao product**: over an integral domain `K`, if every column
of `A : Matrix m k K` has at least one nonzero entry and `B.mulVec` is injective, then
`(A.khatriRao B).mulVec` is injective. -/
theorem mulVec_injective_khatriRao {m n k K : Type*} [CommRing K] [IsDomain K]
    [Fintype k] {A : Matrix m k K} {B : Matrix n k K}
    (hA : ∀ c : k, ∃ i : m, A i c ≠ 0) (hB : Function.Injective B.mulVec) :
    Function.Injective (A.khatriRao B).mulVec := by
  intro x y hxy
  have hrow (i : m) : (fun c ↦ A i c * x c) = (fun c ↦ A i c * y c) := by
    apply hB
    ext j
    have hij := congr_fun hxy (i, j)
    have hsum : ∀ z : k → K,
        ∑ c : k, B j c * (A i c * z c) = ∑ c : k, (A.khatriRao B) (i, j) c * z c := fun z ↦
      Finset.sum_congr rfl fun c _ ↦ by rw [khatriRao_apply]; ring
    simpa only [mulVec, dotProduct, hsum] using hij
  ext c
  obtain ⟨i, hic⟩ := hA c
  exact mul_left_cancel₀ hic (congr_fun (hrow i) c)

/-- **Khatri–Rao injectivity from factor injectivities**: over an integral domain `K`, if both
`A.mulVec` and `B.mulVec` are injective, then `(A.khatriRao B).mulVec` is injective. -/
theorem mulVec_injective_khatriRao_of_injective {m n k K : Type*} [CommRing K] [IsDomain K]
    [Fintype k] {A : Matrix m k K} {B : Matrix n k K}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    Function.Injective (A.khatriRao B).mulVec := by
  classical
  refine mulVec_injective_khatriRao (fun c ↦ ?_) hB
  by_contra hzero
  push Not at hzero
  have h0 : A *ᵥ (Pi.single c (1 : K)) = A *ᵥ 0 := by
    ext i
    simp [mulVec_single, hzero i]
  have h1 := congr_fun (hA h0) c
  simp at h1

/-- Over any field `K`, if `A.mulVec` and `B.mulVec` are injective, then
`(A.khatriRao B).rank = Fintype.card k`. -/
theorem rank_khatriRao_eq_card {m n k K : Type*} [Field K]
    [Fintype k] {A : Matrix m k K} {B : Matrix n k K}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    (A.khatriRao B).rank = Fintype.card k :=
  (rank_eq_card_iff_mulVec_injective (A.khatriRao B)).mpr
    (mulVec_injective_khatriRao_of_injective hA hB)

end KhatriRaoRank

section ColPivotQR

private noncomputable def argmaxFin : {N : ℕ} → (Fin (N + 1) → ℝ) → Fin (N + 1)
  | 0, _ => 0
  | N + 1, f =>
    let j := argmaxFin (fun k : Fin (N + 1) ↦ f k.castSucc)
    if f j.castSucc < f (Fin.last (N + 1)) then Fin.last (N + 1) else j.castSucc

private lemma argmaxFin_succ {N : ℕ} (f : Fin (N + 2) → ℝ) :
    argmaxFin f =
      let j := argmaxFin (fun k : Fin (N + 1) ↦ f k.castSucc)
      if f j.castSucc < f (Fin.last (N + 1)) then Fin.last (N + 1) else j.castSucc := rfl

private lemma le_apply_argmaxFin :
    ∀ {N : ℕ} (f : Fin (N + 1) → ℝ) (k : Fin (N + 1)), f k ≤ f (argmaxFin f)
  | 0, _, k => by rw [Fin.eq_zero k]; exact le_rfl
  | N + 1, f, k => by
    classical
    rw [argmaxFin_succ]
    dsimp only
    set j := argmaxFin (fun t : Fin (N + 1) ↦ f t.castSucc)
    cases k using Fin.lastCases with
    | last =>
      split_ifs with hlt
      · exact le_rfl
      · exact not_lt.mp hlt
    | cast k' =>
      have hk' := le_apply_argmaxFin (fun t : Fin (N + 1) ↦ f t.castSucc) k'
      split_ifs with hlt
      · exact hk'.trans hlt.le
      · exact hk'

private def liftZeroPerm {N : ℕ} (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (π j).succ)
  invFun := Fin.cases 0 (fun j ↦ (π.symm j).succ)
  left_inv j := by cases j using Fin.cases <;> simp
  right_inv j := by cases j using Fin.cases <;> simp

@[simp] private lemma liftZeroPerm_zero {N : ℕ} (π : Equiv.Perm (Fin N)) :
    liftZeroPerm π 0 = 0 := rfl

@[simp] private lemma liftZeroPerm_succ {N : ℕ} (π : Equiv.Perm (Fin N)) (j : Fin N) :
    liftZeroPerm π j.succ = (π j).succ := rfl

private def liftOrthogonal {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp] private lemma liftOrthogonal_zero_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    liftOrthogonal U 0 0 = 1 := rfl

@[simp] private lemma liftOrthogonal_zero_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (j : Fin m) : liftOrthogonal U 0 j.succ = 0 := rfl

@[simp] private lemma liftOrthogonal_succ_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) : liftOrthogonal U i.succ 0 = 0 := rfl

@[simp] private lemma liftOrthogonal_succ_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) : liftOrthogonal U i.succ j.succ = U i j := rfl

private lemma liftOrthogonal_transpose {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) :
    (liftOrthogonal U)ᵀ = liftOrthogonal Uᵀ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftOrthogonal_mul {m : ℕ} (U V : Matrix (Fin m) (Fin m) ℝ) :
    liftOrthogonal U * liftOrthogonal V = liftOrthogonal (U * V) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

private lemma liftOrthogonal_one {m : ℕ} :
    liftOrthogonal (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftOrthogonal_mem_orthogonalGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    liftOrthogonal U ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hU ⊢
  rw [liftOrthogonal_transpose, liftOrthogonal_mul, hU, liftOrthogonal_one]

/-- Constructive greedy column-pivoting permutation (`Golub–Van Loan` Algorithm 5.4.1) for a real
`m × N` matrix `M`: at each step, selects a column `j₀` maximizing `∑ i, M i j ^ 2`, swaps it into
the leading column, applies a Householder reflection to eliminate subdiagonal entries in column `0`,
and recurses on the trailing `(m - 1) × (N - 1)` submatrix. -/
noncomputable def colPivotPerm : {m N : ℕ} → Matrix (Fin m) (Fin N) ℝ → Equiv.Perm (Fin N)
  | 0, _, _ => 1
  | _ + 1, 0, _ => 1
  | _ + 1, _ + 1, M =>
    let j₀ := argmaxFin (fun j ↦ ∑ i, M i j ^ 2)
    let σ₀ : Equiv.Perm (Fin _) := Equiv.swap 0 j₀
    let Msw := M.submatrix id σ₀
    let x : EuclideanSpace ℝ (Fin _) := WithLp.toLp 2 fun i ↦ Msw i 0
    let H := householder (householderElimVec 0 x)
    let B₁ : Matrix (Fin _) (Fin _) ℝ := Matrix.of fun i j ↦ (H * Msw) i.succ j.succ
    σ₀ * liftZeroPerm (colPivotPerm B₁)

/-- When `m = 0`, `PaperLib.Matrix.colPivotPerm` is the identity permutation. -/
@[simp, grind =] theorem colPivotPerm_zero_left {N : ℕ} (M : Matrix (Fin 0) (Fin N) ℝ) :
    colPivotPerm M = 1 := by rfl

/-- When `N = 0`, `PaperLib.Matrix.colPivotPerm` is the identity permutation. -/
@[simp, grind =] theorem colPivotPerm_zero_right {m : ℕ} (M : Matrix (Fin m) (Fin 0) ℝ) :
    colPivotPerm M = 1 := by
  cases m <;> rfl

/-- Recursive characterization of `PaperLib.Matrix.colPivotPerm` in the `(m + 1) × (N + 1)` case:
there exists a column index `j₀` maximizing the column Euclidean norm squared such that
`colPivotPerm M` puts `j₀` at position `0` and permutes the remaining columns via
`Equiv.swap 0 j₀` composed with the trailing recursive permutation. -/
theorem colPivotPerm_succ_succ_spec {m N : ℕ} (M : Matrix (Fin (m + 1)) (Fin (N + 1)) ℝ) :
    ∃ j₀ : Fin (N + 1),
      (∀ j : Fin (N + 1), ∑ i : Fin (m + 1), M i j ^ 2 ≤ ∑ i : Fin (m + 1), M i j₀ ^ 2) ∧
      let σ₀ : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 j₀
      let Msw := M.submatrix id σ₀
      let H := householder (householderElimVec 0 (WithLp.toLp 2 fun i ↦ Msw i 0))
      let B₁ : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun i j ↦ (H * Msw) i.succ j.succ
      colPivotPerm M 0 = j₀ ∧
        ∀ j : Fin N, colPivotPerm M j.succ = σ₀ (colPivotPerm B₁ j).succ := by
  let j₀ := argmaxFin (fun j : Fin (N + 1) ↦ ∑ i : Fin (m + 1), M i j ^ 2)
  let σ₀ : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 j₀
  let Msw := M.submatrix id σ₀
  let H := householder (householderElimVec 0 (WithLp.toLp 2 fun i ↦ Msw i 0))
  let B₁ : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun i j ↦ (H * Msw) i.succ j.succ
  refine ⟨j₀, fun j ↦ le_apply_argmaxFin (fun t : Fin (N + 1) ↦ ∑ i : Fin (m + 1), M i t ^ 2) j,
    ?_, ?_⟩
  · change (σ₀ * liftZeroPerm (colPivotPerm B₁)) 0 = j₀
    simp [σ₀]
  · intro j
    change (σ₀ * liftZeroPerm (colPivotPerm B₁)) j.succ = σ₀ (colPivotPerm B₁ j).succ
    simp

private lemma rank_orthogonal_mul {m N : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (R : Matrix (Fin m) (Fin N) ℝ) :
    (Q * R).rank = R.rank :=
  le_antisymm (rank_mul_le_right Q R) <| by
    have h : R = Qᵀ * (Q * R) := by
      rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ, Matrix.one_mul]
    calc R.rank = (Qᵀ * (Q * R)).rank := by rw [← h]
      _ ≤ (Q * R).rank := rank_mul_le_right Qᵀ (Q * R)

private lemma householder_orthogonal_elim {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ∃ U₀ ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      U₀ᵀ *ᵥ x.ofLp = ‖x‖ • Pi.single 0 1 ∧
      ∀ (v : Fin (m + 1) → ℝ) (i : Fin m),
        (U₀ᵀ *ᵥ v) i.succ = (householder (householderElimVec 0 x) *ᵥ v) i.succ := by
  let H := householder (householderElimVec 0 x)
  let ω : ℝ := -householderPhase (x.ofLp 0)
  have hω_sq : ω * ω = 1 := by
    have hnorm : ‖ω‖ = 1 := by simp [ω]
    rw [Real.norm_eq_abs, abs_eq zero_le_one] at hnorm
    rcases hnorm with h1 | h1 <;> simp [h1]
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := diagonal (Fin.cases ω (fun _ ↦ 1))
  have hH_orth : H ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
    have hHu := mem_unitaryGroup_iff'.mp (householder_mem_unitaryGroup (householderElimVec 0 x))
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hHu
    exact (Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).mpr hHu
  have hD_orth : D ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff', diagonal_transpose, diagonal_mul_diagonal]
    convert diagonal_one (n := Fin (m + 1)) (α := ℝ) with i
    cases i using Fin.cases <;> simp [hω_sq]
  have hHT : Hᵀ = H := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using conjTranspose_householder
      (householderElimVec 0 x)
  refine ⟨H * D, Submonoid.mul_mem _ hH_orth hD_orth, ?_, ?_⟩
  · have hHx : H *ᵥ x.ofLp = (ω * ‖x‖) • Pi.single 0 1 := by
      simpa [H, ω, toLpLin_apply, householderTarget_def] using
        congrArg WithLp.ofLp (householder_householderElimVec_toEuclideanLin 0 x)
    rw [transpose_mul, diagonal_transpose, ← mulVec_mulVec, hHT, hHx]
    ext i; cases i using Fin.cases
    · simp [mulVec_diagonal, ← mul_assoc, hω_sq]
    · simp [mulVec_diagonal]
  · intro v i
    rw [transpose_mul, diagonal_transpose, ← mulVec_mulVec, hHT]
    simp [mulVec_diagonal]; rfl

private lemma rank_block_upper_succ {m N : ℕ} {r₀₀ : ℝ} (hr₀₀ : r₀₀ ≠ 0)
    (w : Fin N → ℝ) (R₁ : Matrix (Fin m) (Fin N) ℝ)
    {R : Matrix (Fin (m + 1)) (Fin (N + 1)) ℝ}
    (hR00 : R 0 0 = r₀₀) (hR0s : ∀ j : Fin N, R 0 j.succ = w j)
    (hRs0 : ∀ i : Fin m, R i.succ 0 = 0)
    (hRss : ∀ (i : Fin m) (j : Fin N), R i.succ j.succ = R₁ i j) :
    R.rank = 1 + R₁.rank := by
  let e0 : Fin (m + 1) → ℝ := Pi.single 0 1
  let S₀ : Submodule ℝ (Fin (m + 1) → ℝ) := Submodule.span ℝ {e0}
  let ins : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := Fin.cons (α := fun _ ↦ ℝ) 0
      map_add' := fun u v ↦ by ext i; cases i using Fin.cases <;> simp
      map_smul' := fun c u ↦ by ext i; cases i using Fin.cases <;> simp }
  let S₁ : Submodule ℝ (Fin (m + 1) → ℝ) := Submodule.map ins (LinearMap.range R₁.mulVecLin)
  have hins_inj : Function.Injective ins := fun u v huv ↦ by
    ext i; simpa [ins] using congr_fun huv i.succ
  have hrange : LinearMap.range R.mulVecLin = S₀ ⊔ S₁ := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hmul : R *ᵥ v = ((R *ᵥ v) 0 • e0) + ins (R₁ *ᵥ (fun j ↦ v j.succ)) := by
        ext i; cases i using Fin.cases with
        | zero => simp [e0, ins]
        | succ i' =>
          simp only [mulVec, dotProduct, Fin.sum_univ_succ, hRs0 i', zero_mul, zero_add,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, Pi.single_eq_of_ne (Fin.succ_ne_zero i'),
            mul_zero, ins, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hRss i' j]
      rw [mulVecLin_apply, hmul]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (Submodule.mem_sup_right ⟨R₁ *ᵥ (fun j ↦ v j.succ), ⟨_, rfl⟩, rfl⟩)
    · refine sup_le ?_ ?_
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        refine ⟨r₀₀⁻¹ • Pi.single 0 1, ?_⟩
        ext i; cases i using Fin.cases with
        | zero => simp [hR00, e0, inv_mul_cancel₀ hr₀₀]
        | succ i' => simp [hRs0 i', e0]
      · rintro _ ⟨_, ⟨v', rfl⟩, rfl⟩
        let v₀ : ℝ := -r₀₀⁻¹ * (w ⬝ᵥ v')
        refine ⟨Fin.cons v₀ v', ?_⟩
        ext i; cases i using Fin.cases with
        | zero =>
          simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
            Fin.cons_succ, hR00, ins, LinearMap.coe_mk, AddHom.coe_mk]
          have hsum : ∑ j : Fin N, R 0 j.succ * v' j = w ⬝ᵥ v' :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hR0s j]
          rw [hsum]
          simp only [v₀]
          field_simp [hr₀₀]
          ring
        | succ i' =>
          simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
            Fin.cons_succ, hRs0 i', zero_mul, zero_add, ins, LinearMap.coe_mk, AddHom.coe_mk]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hRss i' j]
  have hdisj : S₀ ⊓ S₁ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx₀, hx₁⟩
    rcases Submodule.mem_span_singleton.mp hx₀ with ⟨c, rfl⟩
    rcases hx₁ with ⟨y, -, hy⟩
    have hc : c = 0 := by
      have h0 := congr_fun hy 0
      simpa [e0, ins] using h0.symm
    simp [hc]
  have hdim0 : Module.finrank ℝ S₀ = 1 := finrank_span_singleton (by
    intro h0; have h1 := congr_fun h0 0; simp [e0] at h1)
  have hdim1 : Module.finrank ℝ S₁ = R₁.rank := by
    rw [← Matrix.finrank_range_mulVecLin]
    exact ((LinearMap.range R₁.mulVecLin).equivMapOfInjective ins hins_inj).finrank_eq.symm
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq S₀ S₁
  rw [hdisj, finrank_bot, add_zero, ← hrange, Matrix.finrank_range_mulVecLin, hdim0, hdim1] at hsup
  exact hsup

private lemma exists_qr_colPivot_step {m N : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (N + 1)) ℝ)
    (j₀ : Fin (N + 1)) (hj₀_max : ∀ j, ∑ i, M i j ^ 2 ≤ ∑ i, M i j₀ ^ 2)
    (B₁ : Matrix (Fin m) (Fin N) ℝ)
    (hB₁_eq : ∀ (i : Fin m) (j : Fin N),
      B₁ i j = (householder (householderElimVec 0
        (WithLp.toLp 2 fun a ↦ (M.submatrix id (Equiv.swap 0 j₀)) a 0)) *
        M.submatrix id (Equiv.swap 0 j₀)) i.succ j.succ)
    (hperm : colPivotPerm M = Equiv.swap 0 j₀ * liftZeroPerm (colPivotPerm B₁))
    (Q₁ : Matrix (Fin m) (Fin m) ℝ) (R₁ : Matrix (Fin m) (Fin N) ℝ)
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hR₁_trap : R₁.IsUpperTrapezoidal)
    (hR₁_diag : ∀ i : Fin m, ∀ j : Fin N, (i : ℕ) = (j : ℕ) → 0 ≤ R₁ i j)
    (hR₁_pos : ∀ k : Fin B₁.rank,
      0 < R₁ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (B₁.rank_le_card_height.trans_eq
          (Fintype.card_fin m))⟩
        ⟨k.val, Nat.lt_of_lt_of_le k.isLt (B₁.rank_le_card_width.trans_eq (Fintype.card_fin N))⟩)
    (hB₁ : B₁.submatrix id (colPivotPerm B₁) = Q₁ * R₁) :
    ∃ (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      (R : Matrix (Fin (m + 1)) (Fin (N + 1)) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ ∧
      R.IsUpperTrapezoidal ∧
      (∀ i : Fin (m + 1), ∀ j : Fin (N + 1), (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧
      (∀ k : Fin M.rank,
        0 < R ⟨k.val, Nat.lt_of_lt_of_le k.isLt (M.rank_le_card_height.trans_eq
            (Fintype.card_fin _))⟩
          ⟨k.val, Nat.lt_of_lt_of_le k.isLt (M.rank_le_card_width.trans_eq (Fintype.card_fin _))⟩) ∧
      M.submatrix id (colPivotPerm M) = Q * R := by
  let σ₀ : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 j₀
  let Msw := M.submatrix id σ₀
  let x : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i ↦ Msw i 0
  obtain ⟨U₀, hU₀, hU₀_col, hU₀_tail⟩ := householder_orthogonal_elim x
  let Q := U₀ * liftOrthogonal Q₁
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ :=
    Submonoid.mul_mem _ hU₀ (liftOrthogonal_mem_orthogonalGroup hQ₁)
  let R := Qᵀ * M.submatrix id (colPivotPerm M)
  have hQR : M.submatrix id (colPivotPerm M) = Q * R := by
    dsimp [R]
    rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mp hQ, Matrix.one_mul]
  have hsub_perm : M.submatrix id (colPivotPerm M) =
      Msw.submatrix id (liftZeroPerm (colPivotPerm B₁)) := by
    rw [hperm]; ext i j; rfl
  have hR_eq : R = (liftOrthogonal Q₁)ᵀ * (U₀ᵀ * Msw).submatrix id
      (liftZeroPerm (colPivotPerm B₁)) := by
    rw [show R = (liftOrthogonal Q₁)ᵀ * (U₀ᵀ * M.submatrix id (colPivotPerm M)) by
      simp [R, Q, transpose_mul, Matrix.mul_assoc], hsub_perm]
    ext i j
    simp [Matrix.mul_apply]
  have hU₀M_col0 : ∀ i : Fin (m + 1), (U₀ᵀ * Msw) i 0 = (‖x‖ • Pi.single (0 : Fin (m + 1)) 1) i :=
    fun i ↦ by simpa [mulVec, dotProduct, Matrix.mul_apply, x] using congr_fun hU₀_col i
  have hU₀M_tail (i : Fin m) (j : Fin N) : (U₀ᵀ * Msw) i.succ j.succ = B₁ i j := by
    have ht := hU₀_tail (fun k ↦ Msw k j.succ) i
    have h1 : (U₀ᵀ *ᵥ fun k ↦ Msw k j.succ) i.succ = (U₀ᵀ * Msw) i.succ j.succ := rfl
    have h2 : (householder (householderElimVec 0 x) *ᵥ fun k ↦ Msw k j.succ) i.succ = B₁ i j :=
      (hB₁_eq i j).symm
    exact h1.symm.trans (ht.trans h2)
  have hR00 : R 0 0 = ‖x‖ := by
    rw [hR_eq, liftOrthogonal_transpose, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [hU₀M_col0]
  have hRs0 (i : Fin m) : R i.succ 0 = 0 := by
    rw [hR_eq, liftOrthogonal_transpose, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [hU₀M_col0]
  have hRss (i : Fin m) (j : Fin N) : R i.succ j.succ = R₁ i j := by
    have hQ₁R₁ : Q₁ᵀ * B₁.submatrix id (colPivotPerm B₁) = R₁ := by
      rw [hB₁, ← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hQ₁,
        Matrix.one_mul]
    rw [← hQ₁R₁, hR_eq, liftOrthogonal_transpose, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [Matrix.mul_apply, hU₀M_tail]
  have hR_trap : R.IsUpperTrapezoidal := by
    rw [isUpperTrapezoidal_iff]; intro i j hji
    cases i using Fin.cases with
    | zero => simp at hji
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact hRs0 i'
      | succ j' =>
        rw [hRss]
        exact isUpperTrapezoidal_iff.mp hR₁_trap i' j' (Nat.succ_lt_succ_iff.mp hji)
  have hR_diag : ∀ i : Fin (m + 1), ∀ j : Fin (N + 1), (i : ℕ) = (j : ℕ) → 0 ≤ R i j := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rw [hR00]; exact norm_nonneg _
      | succ _ => simp at hij
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' => rw [hRss]; exact hR₁_diag i' j' (Nat.succ.inj hij)
  refine ⟨Q, R, hQ, hR_trap, hR_diag, fun k ↦ ?_, hQR⟩
  by_cases hx0 : x = 0
  · exfalso
    have hM0 : M = 0 := by
      ext i j
      have hj_le : ∑ a : Fin (m + 1), M a j ^ 2 ≤ ∑ a : Fin (m + 1), M a j₀ ^ 2 := hj₀_max j
      have hj0 : ∑ a : Fin (m + 1), M a j₀ ^ 2 = 0 := by
        have hx0' (a : Fin (m + 1)) : x.ofLp a = 0 := by rw [hx0]; rfl
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hMa : M a j₀ = x.ofLp a := by simp [x, Msw, σ₀]
        rw [hMa, hx0' a, zero_pow two_ne_zero]
      have hj_sum : ∑ a : Fin (m + 1), M a j ^ 2 = 0 :=
        le_antisymm (hj_le.trans_eq hj0) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hj_sum i
        (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp ha
    exact Nat.not_lt_zero k.val (lt_of_lt_of_eq k.isLt (by rw [hM0, rank_zero]))
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hR_rank : R.rank = 1 + R₁.rank :=
      rank_block_upper_succ hnorm_pos.ne' (fun j ↦ R 0 j.succ) R₁ hR00 (fun _ ↦ rfl) hRs0 hRss
    have hM_rank : M.rank = R.rank := by
      calc M.rank = (M.submatrix (Equiv.refl (Fin (m + 1))) (colPivotPerm M)).rank :=
            (rank_submatrix M (Equiv.refl (Fin (m + 1))) (colPivotPerm M)).symm
        _ = (M.submatrix id (colPivotPerm M)).rank := rfl
        _ = (Q * R).rank := by rw [hQR]
        _ = R.rank := rank_orthogonal_mul hQ R
    have hB₁_rank : B₁.rank = R₁.rank := by
      calc B₁.rank = (B₁.submatrix (Equiv.refl (Fin m)) (colPivotPerm B₁)).rank :=
            (rank_submatrix B₁ (Equiv.refl (Fin m)) (colPivotPerm B₁)).symm
        _ = (B₁.submatrix id (colPivotPerm B₁)).rank := rfl
        _ = (Q₁ * R₁).rank := by rw [hB₁]
        _ = R₁.rank := rank_orthogonal_mul hQ₁ R₁
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
      change 0 < R 0 0
      rwa [hR00]
    | succ k' =>
      have hk' : k' < B₁.rank := by omega
      have hkpos := hR₁_pos ⟨k', hk'⟩
      have hidx_m :
          (⟨k' + 1, Nat.lt_of_lt_of_le hkv (M.rank_le_card_height.trans_eq (Fintype.card_fin _))⟩ :
            Fin (m + 1)) =
          (⟨k', Nat.lt_of_lt_of_le hk' (B₁.rank_le_card_height.trans_eq (Fintype.card_fin _))⟩ :
            Fin m).succ := by
        ext; rfl
      have hidx_N :
          (⟨k' + 1, Nat.lt_of_lt_of_le hkv (M.rank_le_card_width.trans_eq (Fintype.card_fin _))⟩ :
            Fin (N + 1)) =
          (⟨k', Nat.lt_of_lt_of_le hk' (B₁.rank_le_card_width.trans_eq (Fintype.card_fin _))⟩ :
            Fin N).succ := by
        ext; rfl
      rw [hidx_m, hidx_N, hRss]
      exact hkpos

/-- **Constructive greedy column-pivoted QR factorization** (`Golub–Van Loan` Algorithm 5.4.1):
for every `M : Matrix (Fin m) (Fin N) ℝ`, `M.submatrix id (colPivotPerm M) = Q * R` where `Q` is
orthogonal, `R` is upper trapezoidal with nonnegative diagonal entries, and the leading `M.rank`
diagonal entries of `R` are strictly positive. -/
theorem exists_qr_colPivot :
    ∀ {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℝ),
      ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin m) (Fin N) ℝ),
        Q ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
        R.IsUpperTrapezoidal ∧
        (∀ i : Fin m, ∀ j : Fin N, (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧
        (∀ k : Fin M.rank,
          0 < R ⟨k.val, Nat.lt_of_lt_of_le k.isLt (M.rank_le_card_height.trans_eq
              (Fintype.card_fin m))⟩
            ⟨k.val, Nat.lt_of_lt_of_le k.isLt (M.rank_le_card_width.trans_eq
                (Fintype.card_fin N))⟩) ∧
        M.submatrix id (colPivotPerm M) = Q * R
  | 0, _, M => by
    have hr : M.rank = 0 := Nat.eq_zero_of_le_zero (by simpa using M.rank_le_card_height)
    refine ⟨1, M, Submonoid.one_mem _, isUpperTrapezoidal_iff.mpr (fun i ↦ Fin.elim0 i),
      fun i ↦ Fin.elim0 i, fun k ↦ False.elim (Nat.not_lt_zero k.val (lt_of_lt_of_eq k.isLt hr)),
      by simp⟩
  | _ + 1, 0, M => by
    have hr : M.rank = 0 := Nat.eq_zero_of_le_zero (by simpa using M.rank_le_card_width)
    refine ⟨1, M, Submonoid.one_mem _, isUpperTrapezoidal_iff.mpr (fun _ j ↦ Fin.elim0 j),
      fun _ j ↦ Fin.elim0 j, fun k ↦ False.elim (Nat.not_lt_zero k.val (lt_of_lt_of_eq k.isLt hr)),
      by simp⟩
  | m + 1, N + 1, M => by
    let j₀ := argmaxFin (fun j : Fin (N + 1) ↦ ∑ i : Fin (m + 1), M i j ^ 2)
    let σ₀ : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 j₀
    let Msw := M.submatrix id σ₀
    let x : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i ↦ Msw i 0
    let H := householder (householderElimVec 0 x)
    let B₁ : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun i j ↦ (H * Msw) i.succ j.succ
    obtain ⟨Q₁, R₁, hQ₁, hR₁_trap, hR₁_diag, hR₁_pos, hB₁⟩ := exists_qr_colPivot B₁
    exact exists_qr_colPivot_step M j₀
      (fun j ↦ le_apply_argmaxFin (fun t : Fin (N + 1) ↦ ∑ i : Fin (m + 1), M i t ^ 2) j)
      B₁ (fun _ _ ↦ rfl) rfl Q₁ R₁ hQ₁ hR₁_trap hR₁_diag hR₁_pos hB₁

/-- **Rank-preserving row selection via column-pivoted QR**: given `A : Matrix (Fin N) (Fin r) ℝ`
with injective `A.mulVec` and `r ≤ p ≤ N`, selecting the first `p` rows under `colPivotPerm Aᵀ`
yields a matrix `A.submatrix sel id` whose `mulVec` map remains injective. -/
theorem mulVec_injective_transpose_submatrix_colPivot {N r p : ℕ}
    {A : Matrix (Fin N) (Fin r) ℝ} (hA : Function.Injective A.mulVec)
    (hrp : r ≤ p) (hpN : p ≤ N) :
    let sel : Fin p → Fin N := (colPivotPerm Aᵀ) ∘ Fin.castLE hpN
    Function.Injective (A.submatrix sel id).mulVec := by
  intro sel
  obtain ⟨Q, R, hQ, hR_trap, -, hR_pos, hQR⟩ := exists_qr_colPivot Aᵀ
  have hrank : Aᵀ.rank = r := by
    rw [rank_transpose, (rank_eq_card_iff_mulVec_injective A).mpr hA, Fintype.card_fin]
  let R_p : Matrix (Fin r) (Fin p) ℝ := R.submatrix id (Fin.castLE hpN)
  have hsubT : (A.submatrix sel id)ᵀ = Q * R_p := by
    ext i j
    have hqr := congr_fun (congr_fun hQR i) (Fin.castLE hpN j)
    simpa only [transpose_apply, submatrix_apply, id_eq, sel, Function.comp_apply, R_p,
      Matrix.mul_apply] using hqr
  have hsub : A.submatrix sel id = R_pᵀ * Qᵀ := by
    calc A.submatrix sel id = ((A.submatrix sel id)ᵀ)ᵀ := (transpose_transpose _).symm
      _ = (Q * R_p)ᵀ := by rw [hsubT]
      _ = R_pᵀ * Qᵀ := transpose_mul Q R_p
  let R_lead : Matrix (Fin r) (Fin r) ℝ := R_p.submatrix id (Fin.castLE hrp)
  have hR_lead_tri : R_lead.IsUpperTriangular := fun i j hji ↦
    isUpperTrapezoidal_iff.mp hR_trap i (Fin.castLE hpN (Fin.castLE hrp j)) (by simpa using hji)
  have hR_lead_pos : ∀ k : Fin r, 0 < R_lead k k := fun k ↦ by
    have hk : k.val < Aᵀ.rank := by rw [hrank]; exact k.isLt
    exact hR_pos ⟨k.val, hk⟩
  have hR_lead_det : R_leadᵀ.det ≠ 0 := by
    rw [det_transpose, det_of_isUpperTriangular hR_lead_tri]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hR_lead_pos k).ne'
  have hR_lead_inj : Function.Injective R_leadᵀ.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det R_leadᵀ).mpr (isUnit_iff_ne_zero.mpr
      hR_lead_det))
  have hR_p_inj : Function.Injective R_pᵀ.mulVec := by
    intro u v huv
    apply hR_lead_inj
    ext k
    have hk := congr_fun huv (Fin.castLE hrp k)
    simpa [R_lead, R_p, mulVec, dotProduct] using hk
  have hQT_inj : Function.Injective Qᵀ.mulVec := by
    intro u v huv
    have hmul : (Q * Qᵀ) *ᵥ u = (Q * Qᵀ) *ᵥ v := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, huv]
    rw [(Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ, one_mulVec, one_mulVec] at hmul
    exact hmul
  have hcomp : (R_pᵀ * Qᵀ).mulVec = R_pᵀ.mulVec ∘ Qᵀ.mulVec :=
    funext fun v ↦ (mulVec_mulVec v R_pᵀ Qᵀ).symm
  rw [hsub, hcomp]
  exact hR_p_inj.comp hQT_inj

/-- **Invertible `k × k` row submatrix extraction**: for any `Q : Matrix (Fin n) (Fin k) ℝ` with
injective `Q.mulVec`, there exists a row selector `τ : Fin k → Fin n` such that `Q.submatrix τ id`
is a unit in `Matrix (Fin k) (Fin k) ℝ`. -/
theorem exists_isUnit_row_submatrix_of_mulVec_injective {n k : ℕ}
    {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Function.Injective Q.mulVec) :
    ∃ τ : Fin k → Fin n, IsUnit (Q.submatrix τ id) := by
  have hkn : k ≤ n := by
    have hr := (rank_eq_card_iff_mulVec_injective Q).mpr hQ
    rw [Fintype.card_fin] at hr
    simpa only [Fintype.card_fin, ← hr] using Q.rank_le_card_height
  let τ : Fin k → Fin n := (colPivotPerm Qᵀ) ∘ Fin.castLE hkn
  refine ⟨τ, mulVec_injective_iff_isUnit.mp ?_⟩
  exact mulVec_injective_transpose_submatrix_colPivot hQ le_rfl hkn

end ColPivotQR

end PaperLib.Matrix

/-! ### 3. Concrete `Fin 2` and `Fin 3` sharpness and non-vacuity witnesses -/

namespace PaperLib.Submodule

open _root_.Submodule

/-- Concrete `Fin 2` coherence witness:
`coherence (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 1`. -/
theorem coherence_top_fin_two :
    coherence (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 1 :=
  coherence_top

private lemma norm_sq_starProjection_span_single_zero (i : Fin 2) :
    ‖(Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}).starProjection
        (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = if i = 0 then 1 else 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [Submodule.starProjection_unit_singleton ℝ he₀, EuclideanSpace.inner_single_left,
    map_one, one_mul]
  fin_cases i
  · simp [e₀, he₀]
  · simp [e₀]

/-- **Upper-bound sharpness witness**: on `ℝ²`, the coordinate line `span {e₀}` has rank `1` and
coherence `2 = 2 / 1`, showing `PaperLib.Submodule.coherence_le_card_div_finrank` is sharp. -/
theorem coherence_span_single_fin_two :
    coherence (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}) = 2 := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
  have hne : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h0; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
  have hfin : Module.finrank ℝ U = 1 := finrank_span_singleton hne
  have hne_bot : U ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin
    omega
  rw [coherence_eq_of_ne_bot hne_bot, hfin, Fintype.card_fin]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 2 ↦ ‖U.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2) = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [norm_sq_starProjection_span_single_zero]; split_ifs <;> norm_num
    · calc (1 : ℝ) = ‖U.starProjection (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 := by
            rw [norm_sq_starProjection_span_single_zero]; simp
        _ ≤ _ := Finset.le_sup'
          (f := fun i : Fin 2 ↦ ‖U.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2)
          (Finset.mem_univ (0 : Fin 2))
  rw [hsup]; norm_num

/-- **Lower-bound sharpness witness for proper subspaces**: on `ℝ²`, the diagonal line
`span {![1, 1]}` has rank `1 < 2` and coherence `1`, achieving the universal minimum `1`. -/
theorem coherence_span_ones_fin_two :
    coherence (Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 1]}) = 1 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v}
  have hv_norm_sq : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_two]; norm_num
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hv_norm_sq; norm_num at hv_norm_sq
  have hfin : Module.finrank ℝ U = 1 := finrank_span_singleton hv_ne
  have hne_bot : U ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega
  have hproj (i : Fin 2) :
      ‖U.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Submodule.starProjection_singleton ℝ, hv_norm_sq, norm_smul, mul_pow, hv_norm_sq,
      Real.norm_eq_abs, sq_abs]
    have hin : ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 1 := by
      rw [EuclideanSpace.inner_single_right]; fin_cases i <;> simp [v]
    rw [hin]; norm_num
  rw [coherence_eq_of_ne_bot hne_bot, hfin, Fintype.card_fin]
  simp_rw [hproj, Finset.sup'_const]
  norm_num

end PaperLib.Submodule

namespace PaperLib.Matrix

open _root_.Matrix

/-- **Khatri–Rao injectivity witness on `Fin 2 × Fin 2`**: even when `A` is the rank-`1` all-ones
matrix (so `¬ Function.Injective A.mulVec`), every column of `A` is nonzero and `1.mulVec` is
injective, so `(A.khatriRao 1).mulVec` is injective. -/
theorem mulVec_injective_khatriRao_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    ¬ Function.Injective A.mulVec ∧
      Function.Injective (A.khatriRao (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec := by
  intro A
  refine ⟨fun hinj ↦ ?_, mulVec_injective_khatriRao (fun c ↦ ⟨0, by simp [A]⟩) ?_⟩
  · have heq : A *ᵥ ![1, -1] = A *ᵥ 0 := by
      ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    have h0 := congr_fun (hinj heq) 0
    simp at h0
  · intro x y hxy; simpa only [one_mulVec] using hxy

/-- **Sharpness witness for `PaperLib.Matrix.mulVec_injective_khatriRao`**: when the right factor
is `0`, `(A.khatriRao 0).mulVec` fails injectivity. -/
theorem not_mulVec_injective_khatriRao_zero_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    ¬ Function.Injective (A.khatriRao (0 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec := by
  intro A hinj
  have heq : (A.khatriRao (0 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![1, 0] =
      (A.khatriRao (0 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ 0 := by
    simp
  have h0 := congr_fun (hinj heq) 0
  simp at h0

/-- The `2 × 3` test matrix `[[0, 1, 0], [0, 0, 2]]` with a leading zero column, used to witness
rank-revealing column pivoting. -/
def witnessTwoThree : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 2 else 0

/-- Definitional expansion of `PaperLib.Matrix.witnessTwoThree`. -/
theorem witnessTwoThree_def :
    witnessTwoThree =
      Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
        if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 2 then 2 else 0 := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.witnessTwoThree`. -/
@[simp, grind =] theorem witnessTwoThree_apply (i : Fin 2) (j : Fin 3) :
    witnessTwoThree i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 2 else 0 := by rfl

/-- **Column-pivoted permutation witness on `2 × 3` matrix `[[0, 1, 0], [0, 0, 2]]`**:
`colPivotPerm` moves columns `2` and `1` into the leading `2` positions and pushes the zero column
`0` to position `2`. -/
theorem colPivotPerm_witness_fin_two_three :
    colPivotPerm witnessTwoThree 0 = 2 ∧
    colPivotPerm witnessTwoThree 1 = 1 ∧
    colPivotPerm witnessTwoThree 2 = 0 := by
  obtain ⟨j₀, hj₀_max, hj₀_0, hj₀_succ⟩ := colPivotPerm_succ_succ_spec witnessTwoThree
  have hcol0 : ∑ i : Fin 2, witnessTwoThree i 0 ^ 2 = 0 := by simp
  have hcol1 : ∑ i : Fin 2, witnessTwoThree i 1 ^ 2 = 1 := by simp
  have hcol2 : ∑ i : Fin 2, witnessTwoThree i 2 ^ 2 = 4 := by simp; norm_num
  have hj₀_eq : j₀ = 2 := by
    have h4 := hj₀_max 2
    rw [hcol2] at h4
    fin_cases j₀
    · simp only [Fin.zero_eta, Fin.isValue] at h4; linarith [hcol0]
    · simp only [Fin.mk_one, Fin.isValue] at h4; linarith [hcol1]
    · rfl
  subst hj₀_eq
  let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let Msw := witnessTwoThree.submatrix id σ₀
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ Msw i 0
  let H := householder (householderElimVec 0 x)
  let B₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun i j ↦ (H * Msw) i.succ j.succ
  have hH_orth : H ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    have hHu := mem_unitaryGroup_iff'.mp (householder_mem_unitaryGroup (householderElimVec 0 x))
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hHu
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr hHu
  have hHT : Hᵀ = H := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using conjTranspose_householder
      (householderElimVec 0 x)
  have hdot : ∀ u v : Fin 2 → ℝ, (H *ᵥ u) ⬝ᵥ (H *ᵥ v) = u ⬝ᵥ v := fun u v ↦ by
    have hHH := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hH_orth
    rw [hHT] at hHH
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hHT, hHH, one_mulVec]
  have hHx : H *ᵥ x.ofLp = householderTarget 0 x • Pi.single 0 1 := by
    simpa [H, toLpLin_apply] using
      congrArg WithLp.ofLp (householder_householderElimVec_toEuclideanLin 0 x)
  have hx_norm : ‖x‖ = 2 := by
    have hsq : ‖x‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, Msw, σ₀]; norm_num
    nlinarith [norm_nonneg x]
  have hτ_ne : householderTarget 0 x ≠ 0 := by
    intro h0
    have hn := norm_householderTarget 0 x
    rw [h0, norm_zero, hx_norm] at hn
    norm_num at hn
  have hσ1 : σ₀ 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hσ2 : σ₀ 2 = 0 := Equiv.swap_apply_right 0 2
  have hMsw1 : (fun i : Fin 2 ↦ Msw i 1) = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [Msw, hσ1]
  have hMsw2 : (fun i : Fin 2 ↦ Msw i 2) = 0 := by
    ext i; fin_cases i <;> simp [Msw, hσ2]
  have hσ0 : σ₀ 0 = 2 := Equiv.swap_apply_left 0 2
  have hx_dot_1 : x.ofLp ⬝ᵥ (fun i : Fin 2 ↦ Msw i 1) = 0 := by
    rw [hMsw1]; simp [x, Msw, hσ0]
  have hHM1_0 : (H * Msw) 0 1 = 0 := by
    have h1 := hdot x.ofLp (fun i : Fin 2 ↦ Msw i 1)
    rw [hHx, hx_dot_1, smul_dotProduct, smul_eq_mul] at h1
    have hsingle : (Pi.single (0 : Fin 2) (1 : ℝ)) ⬝ᵥ (H *ᵥ (fun i : Fin 2 ↦ Msw i 1)) =
        (H * Msw) 0 1 := by
      simp [dotProduct, mulVec, Matrix.mul_apply]
    rw [hsingle] at h1
    exact (mul_eq_zero.mp h1).resolve_left hτ_ne
  have hHM1_sq : (H * Msw) 0 1 ^ 2 + (H * Msw) 1 1 ^ 2 = 1 := by
    have hnorm2 := hdot (fun i : Fin 2 ↦ Msw i 1) (fun i : Fin 2 ↦ Msw i 1)
    have hrhs : (fun i : Fin 2 ↦ Msw i 1) ⬝ᵥ (fun i : Fin 2 ↦ Msw i 1) = 1 := by
      rw [hMsw1]; simp [dotProduct]
    have hlhs : (H *ᵥ (fun i : Fin 2 ↦ Msw i 1)) ⬝ᵥ (H *ᵥ (fun i : Fin 2 ↦ Msw i 1)) =
        (H * Msw) 0 1 ^ 2 + (H * Msw) 1 1 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two, mulVec, Matrix.mul_apply, sq]
    linarith
  have hB10 : B₁ 0 0 ^ 2 = 1 := by
    have h01 : B₁ 0 0 = (H * Msw) 1 1 := rfl
    rw [h01]
    rw [hHM1_0, zero_pow two_ne_zero, zero_add] at hHM1_sq
    exact hHM1_sq
  have hB11 : B₁ 0 1 = 0 := by
    have h02 : B₁ 0 1 = (H *ᵥ (fun i : Fin 2 ↦ Msw i 2)) 1 := by
      simp [B₁, mulVec, dotProduct, Matrix.mul_apply]
    rw [h02, hMsw2, mulVec_zero]; rfl
  obtain ⟨j₁, hj₁_max, hj₁_0, hj₁_succ⟩ := colPivotPerm_succ_succ_spec B₁
  have hj₁_eq : j₁ = 0 := by
    have h1 := hj₁_max 0
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hB10] at h1
    fin_cases j₁
    · rfl
    · simp only [Fin.mk_one, Fin.isValue, hB11, zero_pow two_ne_zero] at h1; norm_num at h1
  subst hj₁_eq
  have hpermB0 : colPivotPerm B₁ 0 = 0 := hj₁_0
  have hpermB1 : colPivotPerm B₁ 1 = 1 := by
    have h1 := hj₁_succ 0
    rw [colPivotPerm_zero_left] at h1
    simpa using h1
  refine ⟨hj₀_0, ?_, ?_⟩
  · have h1 := hj₀_succ 0
    change colPivotPerm witnessTwoThree 1 = σ₀ (colPivotPerm B₁ 0).succ at h1
    rw [h1, hpermB0]; decide
  · have h2 := hj₀_succ 1
    change colPivotPerm witnessTwoThree 2 = σ₀ (colPivotPerm B₁ 1).succ at h2
    rw [h2, hpermB1]; decide

/-- **Rank-revealing QR witness on `2 × 3` matrix `[[0, 1, 0], [0, 0, 2]]`**:
`witnessTwoThree.rank = 2` and `exists_qr_colPivot` produces `Q, R` with strictly positive leading
diagonal entries `0 < R 0 0` and `0 < R 1 1`. -/
theorem exists_qr_colPivot_witness_fin_two_three :
    witnessTwoThree.rank = 2 ∧
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 3) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      R.IsUpperTrapezoidal ∧
      0 < R 0 0 ∧ 0 < R 1 1 ∧
      witnessTwoThree.submatrix id (colPivotPerm witnessTwoThree) = Q * R := by
  have hrank : witnessTwoThree.rank = 2 := by
    refine le_antisymm (by simpa using witnessTwoThree.rank_le_card_height) ?_
    let J : Fin 2 → Fin 3 := ![1, 2]
    have hsub : witnessTwoThree.submatrix id J = Matrix.diagonal ![1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J]
    have hdet : (witnessTwoThree.submatrix id J).det ≠ 0 := by
      rw [hsub, det_diagonal]; norm_num
    have hinj : Function.Injective (witnessTwoThree.submatrix id J).mulVec :=
      mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hrsub : (witnessTwoThree.submatrix id J).rank = 2 := by
      simpa using (rank_eq_card_iff_mulVec_injective _).mpr hinj
    simpa [hrsub] using rank_submatrix_le witnessTwoThree id J
  obtain ⟨Q, R, hQ, hR_trap, -, hR_pos, hQR⟩ := exists_qr_colPivot witnessTwoThree
  have h0 : 0 < R 0 0 := hR_pos ⟨0, by omega⟩
  have h1 : 0 < R 1 1 := hR_pos ⟨1, by omega⟩
  exact ⟨hrank, Q, R, hQ, hR_trap, h0, h1, hQR⟩

end PaperLib.Matrix
