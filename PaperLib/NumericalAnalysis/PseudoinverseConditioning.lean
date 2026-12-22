module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Order.Filter.ENNReal

/-!
# Moore--Penrose Pseudoinverse Conditioning and Relative Map Condition Numbers

This module bridges the algebraic matrix Moore--Penrose pseudoinverse (`Matrix.pinv`) with the
Hilbert-space singular-system Moore--Penrose operator (`LinearMap.moorePenroseInverse`),
establishes the Euclidean spectral norm and rectangular condition number calculus for `Matrix.pinv`,
and proves sharp relative conditioning bounds for differentiable and linear maps on normed and
Euclidean spaces.

## Main declarations

- `Matrix.toEuclideanLin_pinv`: identifies `A.pinv.toEuclideanLin` with
  `A.toEuclideanLin.moorePenroseInverse`.
- `Matrix.l2_opNorm_pinv`, `Matrix.l2_opNorm_pinv_pos_iff`: proves
  `‖A.pinv‖ = (A.minPosSingularValue)⁻¹` and `0 < ‖A.pinv‖ ↔ A ≠ 0`.
- `Matrix.pinvL2CondNumber`, `Matrix.pinvL2CondNumber_def`, `Matrix.pinvL2CondNumber_zero`,
  `Matrix.pinvL2CondNumber_nonneg`, `Matrix.pinvL2CondNumber_conjTranspose`,
  `Matrix.one_le_pinvL2CondNumber`, `Matrix.pinvL2CondNumber_eq_l2CondNumber_of_isUnit`,
  `Matrix.pinvL2CondNumber_eq_div_minPosSingularValue`,
  `Matrix.pinvL2CondNumber_eq_div_singularValues_of_rank_eq`: rectangular pseudoinverse spectral
  condition number $\kappa_2^+(A) = \|A\|_2 \|A^+\|_2$ and its singular-value formulas.
- `Matrix.norm_le_l2_opNorm_pinv_mul_of_mem_orthogonal_ker`,
  `Matrix.norm_le_l2_opNorm_pinv_mul_of_injective`,
  `Matrix.exists_norm_gt_l2_opNorm_pinv_mul_of_ker_ne_bot`: coercivity on
  $(\ker A)^\perp$ and unboundedness of the norm-to-image ratio when $\ker A \ne \{0\}$.
- `NumericalAnalysis.relCondNumber`, `NumericalAnalysis.relCondNumber_def`,
  `NumericalAnalysis.relCondNumber_eq_top_of_eq_zero`,
  `NumericalAnalysis.relCondNumber_eq_of_hasFDerivAt`,
  `NumericalAnalysis.relCondNumber_eq_of_differentiableAt`,
  `NumericalAnalysis.relCondNumber_continuousLinearMap_eq`,
  `NumericalAnalysis.relCondNumber_toEuclideanLin_eq`: pointwise relative condition number of maps
  between real normed spaces and its exact Fr\'echet-derivative evaluation.
- `NumericalAnalysis.l2_opNorm_mul_norm_div_le_pinvL2CondNumber_of_mem_orthogonal_ker`,
  `NumericalAnalysis.relCondNumber_toEuclideanLin_le_pinvL2CondNumber_of_mem_orthogonal_ker`,
  `NumericalAnalysis.relCondNumber_toEuclideanLin_le_pinvL2CondNumber_of_injective`,
  `NumericalAnalysis.relCondNumber_toEuclideanLin_le_l2CondNumber_of_isUnit`,
  `NumericalAnalysis.exists_relCondNumber_toEuclideanLin_gt_pinvL2CondNumber_of_ker_ne_bot`:
  sharp rectangular conditioning bounds on $(\ker A)^\perp$, injective and nonsingular
  specializations, and kernel-amplification counterexamples.
- `NumericalAnalysis.pinvL2CondNumber_fin_one_two_witness`,
  `NumericalAnalysis.pinvL2CondNumber_diag_fin_two_witness`: concrete $1 \times 2$ and $2 \times 2$
  sharpness and kernel-amplification witnesses.

## References

* Jan Schröder, Yair Censor, Philipp Süss, Karl-Heinz Küfer, *Immunity to Increasing Condition
  Numbers of Linear Superiorization versus Linear Programming*, arXiv:2407.18709 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Moore--Penrose pseudoinverse norm and rectangular spectral condition number -/

section PinvL2Operator

open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

private lemma smallestNonzeroSingularValue_toEuclideanCLM_eq {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    ((toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A).smallestNonzeroSingularValue =
      A.minPosSingularValue := by
  let T := (toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A
  change T.smallestNonzeroSingularValue = A.minPosSingularValue
  rw [ContinuousLinearMap.smallestNonzeroSingularValue_def]
  have hto : T.toLinearMap = A.toEuclideanLin := rfl
  rw [hto, ← A.rank_eq_finrank_range_toEuclideanLin]
  split_ifs with hr0
  · have hA0 : A = 0 := by
      by_contra hne
      have hpos : 0 < A.rank := by
        rw [Nat.pos_iff_ne_zero, ne_eq, A.rank_eq_finrank_range_toEuclideanLin,
          Submodule.finrank_eq_zero, LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff]
        exact hne
      omega
    rw [hA0, minPosSingularValue_zero]
  · rw [minPosSingularValue_def]

private lemma norm_moorePenroseInverse_toContinuousLinearMap {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →L[𝕜] F) :
    ‖T.toLinearMap.moorePenroseInverse.toContinuousLinearMap‖ =
      (T.smallestNonzeroSingularValue)⁻¹ := by
  let M : F →L[𝕜] E := T.toLinearMap.moorePenroseInverse.toContinuousLinearMap
  change ‖M‖ = (T.smallestNonzeroSingularValue)⁻¹
  rcases eq_or_ne T 0 with rfl | hT
  · have hM0 : M = 0 := by
      ext y
      simp [M]
    rw [hM0, norm_zero, ContinuousLinearMap.smallestNonzeroSingularValue_zero]
    simp
  · set σ : ℝ := T.smallestNonzeroSingularValue
    have hσ_pos : 0 < σ := (ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff T).mpr hT
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound M (inv_nonneg.mpr hσ_pos.le) fun y ↦ ?_
      have hmem : M y ∈ (LinearMap.ker T.toLinearMap)ᗮ :=
        ContinuousLinearMap.moorePenroseInverse_mem_ker_orthogonal T y
      have hcoerc : σ * ‖M y‖ ≤ ‖T (M y)‖ :=
        ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hmem
      have hproj : T (M y) = (LinearMap.range T.toLinearMap).starProjection y :=
        (ContinuousLinearMap.isLeastSquaresSol_iff_apply_eq_starProjection).mp
          (ContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse T y)
      have hle_y : ‖T (M y)‖ ≤ ‖y‖ := by
        rw [hproj]
        exact (LinearMap.range T.toLinearMap).norm_starProjection_apply_le y
      rw [inv_mul_eq_div, le_div_iff₀' hσ_pos]
      exact hcoerc.trans hle_y
    · obtain ⟨v, hv_mem, hv_norm, hv_eq⟩ :=
        ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hT
      have hsol : ContinuousLinearMap.IsLeastSquaresSol T (T v) v := fun z ↦ by
        rw [sub_self, norm_zero]
        exact norm_nonneg _
      have hv_mp : v = M (T v) :=
        ContinuousLinearMap.eq_moorePenroseInverse_of_isLeastSquaresSol_of_mem_ker_orthogonal
          hsol hv_mem
      have hle : 1 ≤ σ * ‖M‖ := by
        calc (1 : ℝ) = ‖v‖ := hv_norm.symm
          _ = ‖M (T v)‖ := congrArg norm hv_mp
          _ ≤ ‖M‖ * ‖T v‖ := M.le_opNorm (T v)
          _ = σ * ‖M‖ := by rw [hv_eq, mul_comm]
      rw [← one_div, div_le_iff₀' hσ_pos]
      exact hle

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The Euclidean linear map induced by the matrix Moore--Penrose pseudoinverse `A.pinv` agrees
with the operator Moore--Penrose inverse `A.toEuclideanLin.moorePenroseInverse`. -/
theorem toEuclideanLin_pinv (A : Matrix m n 𝕜) :
    A.pinv.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse :=
  (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse A.toEuclideanLin).mp
    (isMoorePenroseInverse_toEuclideanLin_of_penrose (mul_pinv_mul_self A)
      (pinv_mul_self_mul_pinv A) (isHermitian_mul_pinv A) (isHermitian_pinv_mul A))

/-- The Euclidean spectral operator norm of the Moore--Penrose pseudoinverse `A.pinv` equals the
reciprocal of the smallest positive singular value `A.minPosSingularValue` (with `0⁻¹ = 0` when
`A = 0`). -/
theorem l2_opNorm_pinv (A : Matrix m n 𝕜) : ‖A.pinv‖ = (A.minPosSingularValue)⁻¹ := by
  have hM : ((toEuclideanLin (𝕜 := 𝕜) (m := n) (n := m)).trans
      LinearMap.toContinuousLinearMap A.pinv) =
      ((toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap A).toLinearMap.moorePenroseInverse.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun y ↦ LinearMap.congr_fun (toEuclideanLin_pinv A) y
  change ‖(toEuclideanLin (𝕜 := 𝕜) (m := n) (n := m)).trans
    LinearMap.toContinuousLinearMap A.pinv‖ = (A.minPosSingularValue)⁻¹
  rw [hM, norm_moorePenroseInverse_toContinuousLinearMap,
    smallestNonzeroSingularValue_toEuclideanCLM_eq]

/-- The rectangular Moore--Penrose Euclidean spectral condition number
$\kappa_2^+(A) = \|A\|_2 \|A^+\|_2$ of `A : Matrix m n 𝕜`. -/
noncomputable def pinvL2CondNumber (A : Matrix m n 𝕜) : ℝ :=
  ‖A‖ * ‖A.pinv‖

/-- Definitional expansion of `Matrix.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_def (A : Matrix m n 𝕜) : A.pinvL2CondNumber = ‖A‖ * ‖A.pinv‖ := rfl

/-- The rectangular pseudoinverse spectral condition number of the zero matrix is `0`. -/
@[simp, grind =]
theorem pinvL2CondNumber_zero : (0 : Matrix m n 𝕜).pinvL2CondNumber = 0 := by
  rw [pinvL2CondNumber_def, norm_zero, zero_mul]

/-- The rectangular pseudoinverse spectral condition number is unconditionally nonnegative. -/
theorem pinvL2CondNumber_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.pinvL2CondNumber :=
  mul_nonneg (norm_nonneg A) (norm_nonneg A.pinv)

/-- Conjugate transposition preserves `Matrix.pinvL2CondNumber`. -/
@[simp, grind =]
theorem pinvL2CondNumber_conjTranspose (A : Matrix m n 𝕜) :
    Aᴴ.pinvL2CondNumber = A.pinvL2CondNumber := by
  rw [pinvL2CondNumber_def, pinvL2CondNumber_def, pinv_conjTranspose, l2_opNorm_conjTranspose,
    l2_opNorm_conjTranspose]

/-- Every nonzero rectangular matrix `A : Matrix m n 𝕜` satisfies `1 ≤ A.pinvL2CondNumber`. -/
theorem one_le_pinvL2CondNumber {A : Matrix m n 𝕜} (hA : A ≠ 0) : 1 ≤ A.pinvL2CondNumber := by
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hmul : 1 * ‖A‖ ≤ A.pinvL2CondNumber * ‖A‖ := by
    calc (1 : ℝ) * ‖A‖ = ‖A * A.pinv * A‖ := by rw [one_mul, mul_pinv_mul_self]
      _ ≤ ‖A * A.pinv‖ * ‖A‖ := l2_opNorm_mul (A * A.pinv) A
      _ ≤ (‖A‖ * ‖A.pinv‖) * ‖A‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul A A.pinv) (norm_nonneg A)
      _ = A.pinvL2CondNumber * ‖A‖ := rfl
  exact le_of_mul_le_mul_right hmul hA_pos

/-- For a nonsingular square matrix `A : Matrix n n 𝕜`, `A.pinvL2CondNumber` agrees with
`A.l2CondNumber`. -/
theorem pinvL2CondNumber_eq_l2CondNumber_of_isUnit {A : Matrix n n 𝕜} (hA : IsUnit A) :
    A.pinvL2CondNumber = A.l2CondNumber := by
  rw [pinvL2CondNumber_def, l2CondNumber_def, IsUnit.pinv_eq_inv hA]

/-- Expresses `A.pinvL2CondNumber` as `‖A‖ / A.minPosSingularValue`. -/
theorem pinvL2CondNumber_eq_div_minPosSingularValue (A : Matrix m n 𝕜) :
    A.pinvL2CondNumber = ‖A‖ / A.minPosSingularValue := by
  rw [pinvL2CondNumber_def, l2_opNorm_pinv, div_eq_mul_inv]

/-- For a nonzero matrix `A : Matrix m n 𝕜` of positive rank `A.rank = q`, `A.pinvL2CondNumber`
equals the ratio $\sigma_0(A) / \sigma_{q-1}(A)$ of its largest and smallest positive singular
values. -/
theorem pinvL2CondNumber_eq_div_singularValues_of_rank_eq (A : Matrix m n 𝕜) {q : ℕ}
    (hr : 0 < A.rank) (hq : A.rank = q) :
    A.pinvL2CondNumber =
      A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (q - 1) := by
  have hq_pos : 0 < q := hr.trans_eq hq
  have hpos : 0 < A.toEuclideanLin.singularValues (q - 1) := by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin, hq]
    exact Nat.sub_lt hq_pos Nat.one_pos
  rw [eq_div_iff hpos.ne', pinvL2CondNumber_def, l2_opNorm_pinv, l2_opNorm_eq_singularValues_zero,
    minPosSingularValue_def, hq, inv_mul_cancel_right₀ hpos.ne']

/-- **Orthogonal-kernel coercivity**: for every vector `x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ`,
`‖x‖ ≤ ‖A.pinv‖ * ‖A.toEuclideanLin x‖`. -/
theorem norm_le_l2_opNorm_pinv_mul_of_mem_orthogonal_ker (A : Matrix m n 𝕜)
    {x : EuclideanSpace 𝕜 n} (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    ‖x‖ ≤ ‖A.pinv‖ * ‖A.toEuclideanLin x‖ := by
  let T := (toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A
  have hsol : ContinuousLinearMap.IsLeastSquaresSol T (T x) x := fun z ↦ by
    rw [sub_self, norm_zero]
    exact norm_nonneg _
  have hx_mp : x = A.pinv.toEuclideanLin (A.toEuclideanLin x) := by
    rw [toEuclideanLin_pinv]
    exact ContinuousLinearMap.eq_moorePenroseInverse_of_isLeastSquaresSol_of_mem_ker_orthogonal
      hsol hx
  conv_lhs => rw [hx_mp]
  exact ContinuousLinearMap.le_opNorm
    ((toEuclideanLin (𝕜 := 𝕜) (m := n) (n := m)).trans LinearMap.toContinuousLinearMap A.pinv)
    (A.toEuclideanLin x)

/-- **Full-column-rank global coercivity**: when `Function.Injective A.toEuclideanLin`, every
`x : EuclideanSpace 𝕜 n` satisfies `‖x‖ ≤ ‖A.pinv‖ * ‖A.toEuclideanLin x‖`. -/
theorem norm_le_l2_opNorm_pinv_mul_of_injective (A : Matrix m n 𝕜)
    (hinj : Function.Injective A.toEuclideanLin) (x : EuclideanSpace 𝕜 n) :
    ‖x‖ ≤ ‖A.pinv‖ * ‖A.toEuclideanLin x‖ := by
  refine norm_le_l2_opNorm_pinv_mul_of_mem_orthogonal_ker A ?_
  rw [LinearMap.ker_eq_bot.mpr hinj, Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

end PinvL2Operator

section PinvPosIff

open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The Euclidean spectral operator norm of `A.pinv` is strictly positive if and only if
`A ≠ 0`. -/
theorem l2_opNorm_pinv_pos_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n 𝕜) : 0 < ‖A.pinv‖ ↔ A ≠ 0 := by
  classical
  rw [l2_opNorm_pinv, inv_pos, minPosSingularValue_pos_iff]

end PinvPosIff

section KerAmplification

open scoped Matrix.Norms.L2Operator InnerProductSpace

/-- **Kernel amplification**: whenever `A ≠ 0` and `LinearMap.ker A.toEuclideanLin ≠ ⊥`, the ratio
`‖x‖ / ‖A.toEuclideanLin x‖` is unbounded above over vectors `x` with `A.toEuclideanLin x ≠ 0`. -/
theorem exists_norm_gt_l2_opNorm_pinv_mul_of_ker_ne_bot {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (hA : A ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ≠ ⊥) (M : ℝ) :
    ∃ x : EuclideanSpace 𝕜 n, A.toEuclideanLin x ≠ 0 ∧ M * ‖A.toEuclideanLin x‖ < ‖x‖ := by
  have hAlin : A.toEuclideanLin ≠ 0 := by
    intro h0
    exact hA (toEuclideanLin.injective (h0.trans (map_zero _).symm))
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace 𝕜 n, A.toEuclideanLin w ≠ 0 := by
    by_contra! hall
    exact hAlin (LinearMap.ext hall)
  have hAw_pos : 0 < ‖A.toEuclideanLin w‖ := norm_pos_iff.mpr hw
  let u : EuclideanSpace 𝕜 n := ((‖A.toEuclideanLin w‖ : 𝕜)⁻¹) • w
  have hAu_norm : ‖A.toEuclideanLin u‖ = 1 := by
    rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hAw_pos,
      inv_mul_cancel₀ hAw_pos.ne']
  obtain ⟨k, hk_mem, hk_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
  let v : EuclideanSpace 𝕜 n := ((‖k‖ : 𝕜)⁻¹) • k
  have hv_ker : A.toEuclideanLin v = 0 := by
    rw [map_smul, LinearMap.mem_ker.mp hk_mem, smul_zero]
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hk_pos, inv_mul_cancel₀ hk_pos.ne']
  let t : ℝ := max 0 (M + ‖u‖ + 1)
  have ht_nonneg : 0 ≤ t := le_max_left _ _
  have ht_gt : M + ‖u‖ < t := by
    have hlt : M + ‖u‖ < M + ‖u‖ + 1 := lt_add_one _
    exact hlt.trans_le (le_max_right _ _)
  let x : EuclideanSpace 𝕜 n := u + (t : 𝕜) • v
  have hAx : A.toEuclideanLin x = A.toEuclideanLin u := by
    rw [map_add, map_smul A.toEuclideanLin (t : 𝕜) v, hv_ker, smul_zero, add_zero]
  have hAx_ne : A.toEuclideanLin x ≠ 0 := by
    rw [hAx, ← norm_ne_zero_iff, hAu_norm]
    exact one_ne_zero
  have hnorm_tv : ‖(t : 𝕜) • v‖ = t := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht_nonneg, hv_norm, mul_one]
  have hnorm_x : t - ‖u‖ ≤ ‖x‖ := by
    have hsub := norm_sub_norm_le ((t : 𝕜) • v) (-u)
    rw [sub_neg_eq_add, add_comm, norm_neg, hnorm_tv] at hsub
    exact hsub
  refine ⟨x, hAx_ne, ?_⟩
  rw [hAx, hAu_norm, mul_one]
  linarith

end KerAmplification

end Matrix

namespace NumericalAnalysis

/-! ### Pointwise relative condition number and sharp pseudoinverse conditioning -/

open Filter Topology
open scoped ENNReal

section RelCondNumber

/-- Pointwise **relative condition number** of a map `f : E → F` at `x : E`, defined as `⊤` when
`f x = 0` and otherwise as the upper limit along `𝓝[≠] x` of
`ENNReal.ofReal ((‖f y - f x‖ / ‖y - x‖) * (‖x‖ / ‖f x‖))`. -/
noncomputable def relCondNumber {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) : ℝ≥0∞ := by
  classical
  exact if f x = 0 then ⊤
    else Filter.limsup (fun y ↦ ENNReal.ofReal ((‖f y - f x‖ / ‖y - x‖) * (‖x‖ / ‖f x‖)))
      (𝓝[≠] x)

/-- Definitional expansion of `NumericalAnalysis.relCondNumber`. -/
theorem relCondNumber_def {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) :
    relCondNumber f x = by
      classical
      exact if f x = 0 then ⊤
        else Filter.limsup (fun y ↦ ENNReal.ofReal ((‖f y - f x‖ / ‖y - x‖) * (‖x‖ / ‖f x‖)))
          (𝓝[≠] x) :=
  rfl

/-- At a zero value `f x = 0`, the relative condition number `relCondNumber f x` is `⊤`. -/
@[simp, grind =]
theorem relCondNumber_eq_top_of_eq_zero {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {x : E} (h : f x = 0) :
    relCondNumber f x = ⊤ := by
  classical
  rw [relCondNumber_def]
  exact ite_eq_left h

private lemma limsup_ofReal_norm_sub_div_eq_of_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x) :
    Filter.limsup (fun y ↦ ENNReal.ofReal (‖f y - f x‖ / ‖y - x‖)) (𝓝[≠] x) =
      ENNReal.ofReal ‖f'‖ := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    set ε : ℝ := (δ : ℝ)
    have hε : 0 < ε := NNReal.coe_pos.mpr hδ
    have hbound : ∀ᶠ y in 𝓝 x, ‖f y - f x - f' (y - x)‖ ≤ ε * ‖y - x‖ :=
      hf.isLittleO.bound hε
    have hev : ∀ᶠ y in 𝓝[≠] x,
        ENNReal.ofReal (‖f y - f x‖ / ‖y - x‖) ≤ ENNReal.ofReal (‖f'‖ + ε) := by
      filter_upwards [nhdsWithin_le_nhds hbound, self_mem_nhdsWithin] with y hy hy_ne
      have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
      have htri : ‖f y - f x‖ ≤ (‖f'‖ + ε) * ‖y - x‖ := by
        calc ‖f y - f x‖
            = ‖f' (y - x) + (f y - f x - f' (y - x))‖ := by abel_nf
          _ ≤ ‖f' (y - x)‖ + ‖f y - f x - f' (y - x)‖ := norm_add_le _ _
          _ ≤ ‖f'‖ * ‖y - x‖ + ε * ‖y - x‖ := add_le_add (f'.le_opNorm _) hy
          _ = (‖f'‖ + ε) * ‖y - x‖ := by ring
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hyx_pos).mpr htri)
    calc Filter.limsup (fun y ↦ ENNReal.ofReal (‖f y - f x‖ / ‖y - x‖)) (𝓝[≠] x)
        ≤ ENNReal.ofReal (‖f'‖ + ε) := Filter.limsup_le_of_le (by isBoundedDefault) hev
      _ = ENNReal.ofReal ‖f'‖ + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (norm_nonneg f') hε.le, ENNReal.ofReal_coe_nnreal]
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    set ε : ℝ := (δ : ℝ)
    have hε : 0 < ε := NNReal.coe_pos.mpr hδ
    rcases le_or_gt ‖f'‖ ε with hle | hlt
    · exact (ENNReal.ofReal_le_ofReal hle).trans (by simp [ε])
    · set ε' : ℝ := ε / 2
      have hε' : 0 < ε' := half_pos hε
      have hlt' : ‖f'‖ - ε' < ‖f'‖ := sub_lt_self ‖f'‖ hε'
      have hnonneg : 0 ≤ ‖f'‖ - ε' := by dsimp [ε']; linarith
      obtain ⟨v, hv_lt⟩ := f'.exists_mul_lt_of_lt_opNorm hnonneg hlt'
      have hv_ne : v ≠ 0 := by
        rintro rfl
        simp at hv_lt
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let u : E := ‖v‖⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
      have hfu_gt : ‖f'‖ - ε' < ‖f' u‖ := by
        rw [map_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hv_pos]
        exact (lt_inv_mul_iff₀ hv_pos).mpr (by simpa [mul_comm] using hv_lt)
      have htend_nhds : Tendsto (fun t : ℝ ↦ x + t • u) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        have hcont : Tendsto (fun t : ℝ ↦ x + t • u) (𝓝 (0 : ℝ)) (𝓝 (x + (0 : ℝ) • u)) :=
          tendsto_const_nhds.add ((continuous_id.smul continuous_const).tendsto 0)
        rw [zero_smul, add_zero] at hcont
        exact hcont.mono_left nhdsWithin_le_nhds
      have htend_within : Tendsto (fun t : ℝ ↦ x + t • u) (𝓝[>] (0 : ℝ)) (𝓝[≠] x) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨htend_nhds, eventually_mem_nhdsWithin.mono fun t ht hEq ↦ ?_⟩
        have ht0 : t • u = 0 := add_left_cancel (hEq.trans (add_zero x).symm)
        rcases smul_eq_zero.mp ht0 with rfl | hu0
        · exact lt_irrefl 0 ht
        · exact hu_ne hu0
      have hbound : ∀ᶠ y in 𝓝 x, ‖f y - f x - f' (y - x)‖ ≤ ε' * ‖y - x‖ :=
        hf.isLittleO.bound hε'
      have hev_gt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ENNReal.ofReal (‖f'‖ - ε) ≤
            ENNReal.ofReal (‖f (x + t • u) - f x‖ / ‖(x + t • u) - x‖) := by
        filter_upwards [htend_nhds.eventually hbound, self_mem_nhdsWithin] with t ht_err ht_pos
        change (0 : ℝ) < t at ht_pos
        have hdx : ‖(x + t • u) - x‖ = t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm,
            mul_one]
        have htu : ‖t • u‖ = t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm, mul_one]
        rw [add_sub_cancel_left, htu, map_smul] at ht_err
        have hsub := norm_sub_norm_le (f' (t • u)) (f (x + t • u) - f x)
        rw [norm_sub_rev (f' (t • u)) (f (x + t • u) - f x), map_smul, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht_pos] at hsub
        have hlow : (‖f' u‖ - ε') * t ≤ ‖f (x + t • u) - f x‖ := by linarith
        have hdiv : ‖f'‖ - ε ≤ ‖f (x + t • u) - f x‖ / ‖(x + t • u) - x‖ := by
          rw [hdx, le_div_iff₀ ht_pos]
          have hsub_le : ‖f'‖ - ε ≤ ‖f' u‖ - ε' := by dsimp [ε'] at hfu_gt ⊢; linarith
          exact (mul_le_mul_of_nonneg_right hsub_le ht_pos.le).trans hlow
        exact ENNReal.ofReal_le_ofReal hdiv
      have hfreq : ∃ᶠ y in 𝓝[≠] x,
          ENNReal.ofReal (‖f'‖ - ε) ≤ ENNReal.ofReal (‖f y - f x‖ / ‖y - x‖) :=
        htend_within.frequently hev_gt.frequently
      have hle_lim : ENNReal.ofReal (‖f'‖ - ε) ≤
          Filter.limsup (fun y ↦ ENNReal.ofReal (‖f y - f x‖ / ‖y - x‖)) (𝓝[≠] x) :=
        Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault)
      have hsplit : ENNReal.ofReal ‖f'‖ ≤ ENNReal.ofReal (‖f'‖ - ε) + (δ : ℝ≥0∞) := by
        calc ENNReal.ofReal ‖f'‖
            = ENNReal.ofReal ((‖f'‖ - ε) + ε) := by ring_nf
          _ ≤ ENNReal.ofReal (‖f'‖ - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
          _ = ENNReal.ofReal (‖f'‖ - ε) + (δ : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
      exact hsplit.trans (by gcongr)

/-- For a map `f : E → F` with Fr\'echet derivative `f'` at `x` and `f x ≠ 0`, the relative
condition number equals `ENNReal.ofReal (‖f'‖ * ‖x‖ / ‖f x‖)`. -/
theorem relCondNumber_eq_of_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hfx : f x ≠ 0) (hf : HasFDerivAt f f' x) :
    relCondNumber f x = ENNReal.ofReal (‖f'‖ * ‖x‖ / ‖f x‖) := by
  classical
  rw [relCondNumber_def, ite_eq_right hfx]
  have hc_nonneg : 0 ≤ ‖x‖ / ‖f x‖ := div_nonneg (norm_nonneg x) (norm_nonneg (f x))
  have hfun : (fun y ↦ ENNReal.ofReal ((‖f y - f x‖ / ‖y - x‖) * (‖x‖ / ‖f x‖))) =
      fun y ↦ ENNReal.ofReal (‖x‖ / ‖f x‖) * ENNReal.ofReal (‖f y - f x‖ / ‖y - x‖) := by
    ext y
    rw [mul_comm, ENNReal.ofReal_mul hc_nonneg]
  rw [hfun, ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top,
    limsup_ofReal_norm_sub_div_eq_of_hasFDerivAt hf, ← ENNReal.ofReal_mul hc_nonneg,
    mul_comm, mul_div_assoc]

/-- For a map `f : E → F` differentiable at `x` with `f x ≠ 0`, the relative condition number
equals `ENNReal.ofReal (‖fderiv ℝ f x‖ * ‖x‖ / ‖f x‖)`. -/
theorem relCondNumber_eq_of_differentiableAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hfx : f x ≠ 0) (hf : DifferentiableAt ℝ f x) :
    relCondNumber f x = ENNReal.ofReal (‖fderiv ℝ f x‖ * ‖x‖ / ‖f x‖) :=
  relCondNumber_eq_of_hasFDerivAt hfx hf.hasFDerivAt

/-- For a continuous real-linear map `L : E →L[ℝ] F` and `x` with `L x ≠ 0`, the relative
condition number equals `ENNReal.ofReal (‖L‖ * ‖x‖ / ‖L x‖)`. -/
theorem relCondNumber_continuousLinearMap_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {x : E} (hx : L x ≠ 0) :
    relCondNumber L x = ENNReal.ofReal (‖L‖ * ‖x‖ / ‖L x‖) :=
  relCondNumber_eq_of_hasFDerivAt hx L.hasFDerivAt

end RelCondNumber

section MatrixRelCondNumber

open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

/-- For a real matrix `A : Matrix m n ℝ` and vector `x` with `A.toEuclideanLin x ≠ 0`, the
relative condition number of `A.toEuclideanLin` at `x` equals
`ENNReal.ofReal (‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖)`. -/
theorem relCondNumber_toEuclideanLin_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {x : EuclideanSpace ℝ n}
    (hx : A.toEuclideanLin x ≠ 0) :
    relCondNumber A.toEuclideanLin x =
      ENNReal.ofReal (‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖) := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap A
  have hL : (L : EuclideanSpace ℝ n → EuclideanSpace ℝ m) = A.toEuclideanLin := rfl
  rw [← hL, relCondNumber_continuousLinearMap_eq L hx]
  rfl

/-- Real-valued orthogonal-kernel conditioning inequality: for any `x ∈ (LinearMap.ker
A.toEuclideanLin)ᗮ` with `A.toEuclideanLin x ≠ 0`,
`‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖ ≤ A.pinvL2CondNumber`. -/
theorem l2_opNorm_mul_norm_div_le_pinvL2CondNumber_of_mem_orthogonal_ker
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n 𝕜) {x : EuclideanSpace 𝕜 n}
    (hx_orth : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) (hx : A.toEuclideanLin x ≠ 0) :
    ‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖ ≤ A.pinvL2CondNumber := by
  have hAx_pos : 0 < ‖A.toEuclideanLin x‖ := norm_pos_iff.mpr hx
  have hle : ‖x‖ ≤ ‖A.pinv‖ * ‖A.toEuclideanLin x‖ :=
    Matrix.norm_le_l2_opNorm_pinv_mul_of_mem_orthogonal_ker A hx_orth
  have hdiv : ‖x‖ / ‖A.toEuclideanLin x‖ ≤ ‖A.pinv‖ := (div_le_iff₀ hAx_pos).mpr hle
  rw [mul_div_assoc, Matrix.pinvL2CondNumber_def]
  exact mul_le_mul_of_nonneg_left hdiv (norm_nonneg A)

/-- **Sharp orthogonal-kernel relative condition bound**: for `A : Matrix m n ℝ`, if
`x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ` and `A.toEuclideanLin x ≠ 0`, then
`relCondNumber A.toEuclideanLin x ≤ ENNReal.ofReal A.pinvL2CondNumber`. -/
theorem relCondNumber_toEuclideanLin_le_pinvL2CondNumber_of_mem_orthogonal_ker
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {x : EuclideanSpace ℝ n}
    (hx_orth : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) (hx : A.toEuclideanLin x ≠ 0) :
    relCondNumber A.toEuclideanLin x ≤ ENNReal.ofReal A.pinvL2CondNumber := by
  rw [relCondNumber_toEuclideanLin_eq A hx]
  exact ENNReal.ofReal_le_ofReal
    (l2_opNorm_mul_norm_div_le_pinvL2CondNumber_of_mem_orthogonal_ker A hx_orth hx)

/-- **Full-column-rank relative condition bound**: if `Function.Injective A.toEuclideanLin` and
`x ≠ 0`, then `relCondNumber A.toEuclideanLin x ≤ ENNReal.ofReal A.pinvL2CondNumber`. -/
theorem relCondNumber_toEuclideanLin_le_pinvL2CondNumber_of_injective
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (hinj : Function.Injective A.toEuclideanLin)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    relCondNumber A.toEuclideanLin x ≤ ENNReal.ofReal A.pinvL2CondNumber := by
  have hAx : A.toEuclideanLin x ≠ 0 := (map_ne_zero_iff A.toEuclideanLin hinj).mpr hx
  have hx_orth : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [LinearMap.ker_eq_bot.mpr hinj, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  exact relCondNumber_toEuclideanLin_le_pinvL2CondNumber_of_mem_orthogonal_ker A hx_orth hAx

/-- **Nonsingular square relative condition bound**: if `A : Matrix n n ℝ` satisfies `IsUnit A`
and `x ≠ 0`, then `relCondNumber A.toEuclideanLin x ≤ ENNReal.ofReal A.l2CondNumber`. -/
theorem relCondNumber_toEuclideanLin_le_l2CondNumber_of_isUnit
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsUnit A) {x : EuclideanSpace ℝ n} (hx : x ≠ 0) :
    relCondNumber A.toEuclideanLin x ≤ ENNReal.ofReal A.l2CondNumber := by
  have hinj : Function.Injective A.toEuclideanLin := fun u v huv ↦
    WithLp.ofLp_injective 2
      ((Matrix.mulVec_injective_iff_isUnit.mpr hA) (congrArg WithLp.ofLp huv))
  rw [← Matrix.pinvL2CondNumber_eq_l2CondNumber_of_isUnit hA]
  exact relCondNumber_toEuclideanLin_le_pinvL2CondNumber_of_injective A hinj hx

/-- **Kernel-amplification strict exceedance**: whenever `A : Matrix m n ℝ` satisfies `A ≠ 0` and
`LinearMap.ker A.toEuclideanLin ≠ ⊥`, there exists `x : EuclideanSpace ℝ n` with
`A.toEuclideanLin x ≠ 0` such that
`ENNReal.ofReal A.pinvL2CondNumber < relCondNumber A.toEuclideanLin x`. -/
theorem exists_relCondNumber_toEuclideanLin_gt_pinvL2CondNumber_of_ker_ne_bot
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (hA : A ≠ 0) (hker : LinearMap.ker A.toEuclideanLin ≠ ⊥) :
    ∃ x : EuclideanSpace ℝ n, A.toEuclideanLin x ≠ 0 ∧
      ENNReal.ofReal A.pinvL2CondNumber < relCondNumber A.toEuclideanLin x := by
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  obtain ⟨x, hx_ne, hx_gt⟩ :=
    Matrix.exists_norm_gt_l2_opNorm_pinv_mul_of_ker_ne_bot A hA hker
      ((A.pinvL2CondNumber + 1) / ‖A‖)
  have hAx_pos : 0 < ‖A.toEuclideanLin x‖ := norm_pos_iff.mpr hx_ne
  have hdiv_lt : (A.pinvL2CondNumber + 1) / ‖A‖ < ‖x‖ / ‖A.toEuclideanLin x‖ :=
    (lt_div_iff₀ hAx_pos).mpr hx_gt
  have hlt_real : A.pinvL2CondNumber < ‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖ := by
    have hmul := mul_lt_mul_of_pos_left hdiv_lt hA_pos
    rw [mul_div_cancel₀ _ hA_pos.ne', ← mul_div_assoc] at hmul
    linarith
  have hpos_real : 0 < ‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖ :=
    (Matrix.pinvL2CondNumber_nonneg A).trans_lt hlt_real
  refine ⟨x, hx_ne, ?_⟩
  rw [relCondNumber_toEuclideanLin_eq A hx_ne]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos_real).mpr hlt_real

end MatrixRelCondNumber

section Witnesses

open scoped Matrix.Norms.L2Operator InnerProductSpace

private lemma norm_toLp_finTwo (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_finOne (a : ℝ) :
    ‖(WithLp.toLp 2 ![a] : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Concrete $1 \times 2$ row-projection witness: $A = \begin{pmatrix} 1 & 0 \end{pmatrix}$ has
$\kappa_2^+(A) = 1$, whereas at $x = (1, 2)^\top \notin (\ker A)^\perp$ the relative condition
number of $A$ is $\sqrt{5} > 1$. -/
theorem pinvL2CondNumber_fin_one_two_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    A.pinvL2CondNumber = 1 ∧
      relCondNumber A.toEuclideanLin x = ENNReal.ofReal (Real.sqrt 5) ∧
      (1 : ℝ≥0∞) < relCondNumber A.toEuclideanLin x := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hAG : A * G = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]
  have hGA : G * A = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply]
  have hpinv : A.pinv = G := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hAG, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hAG, Matrix.mul_one]
    · rw [hAG]
      exact Matrix.isHermitian_one
    · rw [hGA]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
  have hA_act (v : EuclideanSpace ℝ (Fin 2)) :
      A.toEuclideanLin v = WithLp.toLp 2 ![v 0] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    simp [A, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hG_act (w : EuclideanSpace ℝ (Fin 1)) :
      G.toEuclideanLin w = WithLp.toLp 2 ![w 0, 0] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [G, Matrix.toLpLin_apply, dotProduct]
  have hnormA : ‖A‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      change ‖A.toEuclideanLin v‖ ≤ 1 * ‖v‖
      rw [hA_act v, norm_toLp_finOne, one_mul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hle : (v 0) ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
        exact le_add_of_nonneg_right (sq_nonneg _)
      calc |v 0| = Real.sqrt ((v 0) ^ 2) := (Real.sqrt_sq_eq_abs (v 0)).symm
        _ ≤ Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := Real.sqrt_le_sqrt hle
    · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have he₀_norm : ‖e₀‖ = 1 := by rw [norm_toLp_finTwo]; norm_num
      have hAe₀_norm : ‖A.toEuclideanLin e₀‖ = 1 := by
        rw [hA_act e₀, norm_toLp_finOne]
        simp [e₀]
      have hle := ContinuousLinearMap.le_opNorm
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin 2)).trans
          LinearMap.toContinuousLinearMap A) e₀
      change ‖A.toEuclideanLin e₀‖ ≤ ‖A‖ * ‖e₀‖ at hle
      rwa [hAe₀_norm, he₀_norm, mul_one] at hle
  have hnormG : ‖G‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
      change ‖G.toEuclideanLin w‖ ≤ 1 * ‖w‖
      rw [hG_act w, norm_toLp_finTwo, one_mul, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs]
    · let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      have hw₀_norm : ‖w₀‖ = 1 := by rw [norm_toLp_finOne]; simp
      have hGw₀_norm : ‖G.toEuclideanLin w₀‖ = 1 := by
        rw [hG_act w₀, norm_toLp_finTwo]
        simp [w₀]
      have hle := ContinuousLinearMap.le_opNorm
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 1)).trans
          LinearMap.toContinuousLinearMap G) w₀
      change ‖G.toEuclideanLin w₀‖ ≤ ‖G‖ * ‖w₀‖ at hle
      rwa [hGw₀_norm, hw₀_norm, mul_one] at hle
  have hcond : A.pinvL2CondNumber = 1 := by
    rw [Matrix.pinvL2CondNumber_def, hpinv, hnormA, hnormG, mul_one]
  have hx_norm : ‖x‖ = Real.sqrt 5 := by
    rw [norm_toLp_finTwo]
    norm_num
  have hAx_norm : ‖A.toEuclideanLin x‖ = 1 := by
    rw [hA_act x, norm_toLp_finOne]
    simp [x]
  have hAx_ne : A.toEuclideanLin x ≠ 0 := norm_ne_zero_iff.mp (by rw [hAx_norm]; exact one_ne_zero)
  have hrel : relCondNumber A.toEuclideanLin x = ENNReal.ofReal (Real.sqrt 5) := by
    rw [relCondNumber_toEuclideanLin_eq A hAx_ne, hnormA, hx_norm, hAx_norm, one_mul, div_one]
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine ⟨hcond, hrel, ?_⟩
  rw [hrel, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsqrt_gt

/-- Concrete $2 \times 2$ rank-one diagonal witness: $A = \mathrm{diag}(2, 0)$ is singular
(`A.l2CondNumber = 0`) yet has $\kappa_2^+(A) = 1$, attained sharply at $x_0 = (1, 0)^\top \in
(\ker A)^\perp$, while at $x_1 = (1, 1)^\top \notin (\ker A)^\perp$ the relative condition number
is $\sqrt{2} > \kappa_2^+(A)$. -/
theorem pinvL2CondNumber_diag_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    A ≠ 0 ∧ A.l2CondNumber = 0 ∧ A.pinvL2CondNumber = 1 ∧
      x₀ ∈ (LinearMap.ker A.toEuclideanLin)ᗮ ∧
      relCondNumber A.toEuclideanLin x₀ = ENNReal.ofReal A.pinvL2CondNumber ∧
      relCondNumber A.toEuclideanLin x₁ = ENNReal.ofReal (Real.sqrt 2) ∧
      ENNReal.ofReal A.pinvL2CondNumber < relCondNumber A.toEuclideanLin x₁ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2⁻¹, 0]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp [A] at h00
  have hAdet : A.det = 0 := by simp [A, Matrix.det_diagonal, Fin.prod_univ_two]
  have hl2_zero : A.l2CondNumber = 0 := Matrix.l2CondNumber_eq_zero_of_det_eq_zero hAdet
  have hpinv : A.pinv = G := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]
    · have hAG : A * G = Matrix.diagonal ![1, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hAG]
      exact Matrix.isHermitian_diagonal _
    · have hGA : G * A = Matrix.diagonal ![1, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hGA]
      exact Matrix.isHermitian_diagonal _
  have hnormA : ‖A‖ = 2 := by
    rw [show A = Matrix.diagonal ![2, 0] from rfl, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm ![(2 : ℝ), 0] 0)
    fin_cases i <;> simp
  have hnormG : ‖G‖ = 2⁻¹ := by
    rw [show G = Matrix.diagonal ![2⁻¹, 0] from rfl, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ![(2⁻¹ : ℝ), 0] 0)
    fin_cases i <;> simp
  have hcond : A.pinvL2CondNumber = 1 := by
    rw [Matrix.pinvL2CondNumber_def, hpinv, hnormA, hnormG]
    norm_num
  have hA_act (a b : ℝ) :
      A.toEuclideanLin (WithLp.toLp 2 ![a, b]) = WithLp.toLp 2 ![2 * a, 0] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hx₀_orth : x₀ ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu0 : u 0 = 0 := by
      have huA : A.toEuclideanLin u = 0 := LinearMap.mem_ker.mp hu
      have h0 : 2 * u 0 = 0 := by
        simpa [A, Matrix.toLpLin_apply, Matrix.mulVec_diagonal] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) huA
      linarith
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [x₀, hu0]
  have hx₀_norm : ‖x₀‖ = 1 := by rw [norm_toLp_finTwo]; norm_num
  have hAx₀_norm : ‖A.toEuclideanLin x₀‖ = 2 := by
    rw [show x₀ = WithLp.toLp 2 ![1, 0] from rfl, hA_act, norm_toLp_finTwo]
    rw [show (2 * 1) ^ 2 + (0 : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAx₀_ne : A.toEuclideanLin x₀ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hAx₀_norm]; norm_num)
  have hrel₀ : relCondNumber A.toEuclideanLin x₀ = ENNReal.ofReal A.pinvL2CondNumber := by
    rw [relCondNumber_toEuclideanLin_eq A hAx₀_ne, hnormA, hx₀_norm, hAx₀_norm, hcond]
    norm_num
  have hx₁_norm : ‖x₁‖ = Real.sqrt 2 := by rw [norm_toLp_finTwo]; norm_num
  have hAx₁_norm : ‖A.toEuclideanLin x₁‖ = 2 := by
    rw [show x₁ = WithLp.toLp 2 ![1, 1] from rfl, hA_act, norm_toLp_finTwo]
    rw [show (2 * 1) ^ 2 + (0 : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAx₁_ne : A.toEuclideanLin x₁ ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hAx₁_norm]; norm_num)
  have hrel₁ : relCondNumber A.toEuclideanLin x₁ = ENNReal.ofReal (Real.sqrt 2) := by
    rw [relCondNumber_toEuclideanLin_eq A hAx₁_ne, hnormA, hx₁_norm, hAx₁_norm]
    ring_nf
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine ⟨hA_ne, hl2_zero, hcond, hx₀_orth, hrel₀, hrel₁, ?_⟩
  rw [hcond, hrel₁]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsqrt2_gt

end Witnesses

end NumericalAnalysis
