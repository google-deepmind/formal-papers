module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Tight Operator Frames and Block Operator Splittings on Direct-Sum Hilbert Spaces

Tight-frame restriction and synthesis operators between a complete real Hilbert space `H` and an
`ℓ²` finite direct sum `PiLp 2 Hα` of complete real Hilbert spaces `Hα α`, together with lifted
block operators, block-diagonal operators, positivity and coercivity characterizations, sharp
diagonal-dominance inequalities, and alternating lower/upper triangular block splittings.

## Main declarations

* `PaperLib.NumericalAnalysis.SolutionSplitting.IsTightFrame`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isTightFrame_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.isTightFrame_iff`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.frameSynthesis`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.frameSynthesis_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.frameSynthesis_apply`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.frameSynthesis_adjoint_apply`:
  tight operator frames `∑ α, (R α).adjoint ∘L R α = 1` and the `ℓ²` synthesis operator
  `frameSynthesis R : PiLp 2 Hα →L[ℝ] H`.
* `PaperLib.NumericalAnalysis.SolutionSplitting.frameSynthesis_comp_adjoint`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.inner_frameSynthesis_adjoint`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.frameSynthesis_adjoint_norm`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.norm_frameSynthesis_le_one`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.norm_frameSynthesis_adjoint_le_one`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.norm_restriction_le_one`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.norm_restriction_adjoint_le_one`:
  coisometry, isometric analysis, and operator-norm bounds for tight operator frames.
* `PaperLib.NumericalAnalysis.SolutionSplitting.liftedBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.liftedBlockOp_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.liftedBlockOp_apply`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.liftedBlockOp_component`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.inner_liftedBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.liftedBlockOp_isSymmetric`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.nonneg_liftedBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.liftedBlockOp_hasDerivAt_adjoint`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.diagBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.diagBlockOp_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.diagBlockOp_apply`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.inner_diagBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.diagBlockOp_isSymmetric`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.nonneg_diagBlockOp`:
  full lifted block operator, block-diagonal operator, symmetry/positivity preservation, and
  evolution-equation pullback under `(frameSynthesis R).adjoint`.
* `PaperLib.NumericalAnalysis.SolutionSplitting.frameSynthesis_injective_iff_adjoint_comp_eq_one`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.frameSynthesis_injective_iff_isometry`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.frameSynthesis_injective_iff_bounded_below`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.liftedBlockOp_strictPos_iff`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.liftedBlockOp_coercive_iff`:
  necessary and sufficient injectivity conditions for strict positivity and coercivity of the
  lifted block operator.
* `PaperLib.NumericalAnalysis.SolutionSplitting.liftedBlockOp_le_card_smul_diagBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.card_inv_smul_liftedBlockOp_le_diagBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.norm_diagBlockOp_adjoint_le`:
  sharp `Fintype.card ι` block-diagonal upper bound via the pairwise Lagrange identity and norm
  estimate on lifted states.
* `PaperLib.NumericalAnalysis.SolutionSplitting.lowerTriBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.lowerTriBlockOp_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.lowerTriBlockOp_apply`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.upperTriBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.upperTriBlockOp_def`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.upperTriBlockOp_apply`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.lowerTriBlockOp_add_upperTriBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.lowerTriBlockOp_adjoint`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.upperTriBlockOp_adjoint`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.lowerTriBlockOp_comp_upperTriBlockOp_isSymmetric`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.nonneg_lowerTriBlockOp_comp_upperTriBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.two_mul_inner_lowerTriBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.two_mul_inner_upperTriBlockOp`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.
  norm_lowerTriBlockOp_comp_upperTriBlockOp_adjoint_le`:
  half-diagonal lower and upper triangular block splittings, mutual adjointness, positivity of the
  product, quadratic-form halving, and lifted product norm bound.
* `PaperLib.NumericalAnalysis.SolutionSplitting.isTightFrame_euclideanSpace_proj`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.injective_frameSynthesis_euclideanSpace_proj`,
  `PaperLib.NumericalAnalysis.SolutionSplitting.exists_isTightFrame_redundant_sharp_finTwo`:
  canonical coordinate-projection tight frame and redundant tight-frame sharpness witness on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* O. Christensen, *An Introduction to Frames and Riesz Bases*, 2nd ed., Birkhäuser / Springer,
  2016, doi:10.1007/978-3-319-25613-9.
* P. N. Vabishchevich, *Additive Operator-Difference Schemes: Splitting Schemes*, Walter de
  Gruyter, Berlin, 2013, doi:10.1515/9783110321463.
* P. Vabishchevich, *On a new class of additive (splitting) operator-difference schemes*,
  Math. Comp. **81** (2011), no. 277, 267–276, doi:10.1090/s0025-5718-2011-02492-0.
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, New York, 1991.
* Petr N. Vabishchevich, *Subdomain solution decomposition method for nonstationary problems*,
  arXiv:2206.12143 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace PaperLib.NumericalAnalysis.SolutionSplitting

section Helpers

variable {ι : Type*} [Fintype ι]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]

private lemma piLp_norm_sq_eq (v : PiLp 2 Hα) : ‖v‖ ^ 2 = ∑ α, ‖v α‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun α _ ↦ real_inner_self_eq_norm_sq (v α)

private lemma sum_sq_le_sq_sum {f : ι → ℝ} (hf : ∀ α, 0 ≤ f α) :
    ∑ α, f α ^ 2 ≤ (∑ α, f α) ^ 2 := by
  classical
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun α hα ↦ ?_
  rw [Finset.mul_sum, sq]
  exact Finset.single_le_sum (fun β _ ↦ mul_nonneg (hf α) (hf β)) hα

end Helpers

/-! ### 1. Tight-Frame Restriction and Synthesis on `PiLp 2 Hα` -/

section TightFrame

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- A finite family of continuous linear restriction operators `R : ∀ α, H →L[ℝ] Hα α` forms a
Parseval tight operator frame if `∑ α, (R α).adjoint.comp (R α) = 1`. -/
def IsTightFrame (R : ∀ α, H →L[ℝ] Hα α) : Prop :=
  ∑ α, (R α).adjoint.comp (R α) = 1

theorem isTightFrame_def (R : ∀ α, H →L[ℝ] Hα α) :
    IsTightFrame R = (∑ α, (R α).adjoint.comp (R α) = 1) := by rfl

@[grind =]
theorem isTightFrame_iff (R : ∀ α, H →L[ℝ] Hα α) :
    IsTightFrame R ↔ ∑ α, (R α).adjoint.comp (R α) = 1 := by rfl

private lemma IsTightFrame.sum_adjoint_apply {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    (u : H) : ∑ α, (R α).adjoint (R α u) = u := by
  have h := DFunLike.congr_fun ((isTightFrame_iff R).mp hR) u
  simpa [sum_apply, one_apply_eq_self] using h

/-- The `ℓ²` frame synthesis operator `PiLp 2 Hα →L[ℝ] H` sending `v` to
`∑ α, (R α).adjoint (v α)`. -/
def frameSynthesis (R : ∀ α, H →L[ℝ] Hα α) : PiLp 2 Hα →L[ℝ] H :=
  ∑ α, (R α).adjoint.comp (PiLp.proj 2 Hα α)

theorem frameSynthesis_def (R : ∀ α, H →L[ℝ] Hα α) :
    frameSynthesis R = ∑ α, (R α).adjoint.comp (PiLp.proj 2 Hα α) := by rfl

@[grind =]
theorem frameSynthesis_apply (R : ∀ α, H →L[ℝ] Hα α) (v : PiLp 2 Hα) :
    frameSynthesis R v = ∑ α, (R α).adjoint (v α) := by
  simp [frameSynthesis_def]

/-- The Hilbert-space adjoint `(frameSynthesis R).adjoint : H →L[ℝ] PiLp 2 Hα` acts componentwise
as the restriction family `u ↦ (α ↦ R α u)`. -/
@[simp, grind =]
theorem frameSynthesis_adjoint_apply (R : ∀ α, H →L[ℝ] Hα α) (u : H) (α : ι) :
    ((frameSynthesis R).adjoint u) α = R α u := by
  classical
  refine ext_inner_right ℝ fun w : Hα α ↦ ?_
  let y : PiLp 2 Hα := (PiLp.continuousLinearEquiv 2 ℝ Hα).symm (Pi.single α w)
  have hy_same : y α = w := Pi.single_eq_same α w
  have hy_ne : ∀ β, β ≠ α → y β = 0 := fun β hne ↦ Pi.single_eq_of_ne hne w
  have h1 : ⟪(frameSynthesis R).adjoint u, y⟫_ℝ = ⟪((frameSynthesis R).adjoint u) α, w⟫_ℝ := by
    rw [PiLp.inner_apply, Fintype.sum_eq_single α fun β hne ↦ by rw [hy_ne β hne, inner_zero_right],
      hy_same]
  have h2 : ⟪(frameSynthesis R).adjoint u, y⟫_ℝ = ⟪R α u, w⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, frameSynthesis_apply,
      Fintype.sum_eq_single α fun β hne ↦ by rw [hy_ne β hne, map_zero], hy_same,
      ContinuousLinearMap.adjoint_inner_right]
  exact h1.symm.trans h2

/-- If `R` is a tight operator frame, `frameSynthesis R` is a right-invertible coisometry with
right inverse `(frameSynthesis R).adjoint`. -/
theorem frameSynthesis_comp_adjoint {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R) :
    frameSynthesis R ∘L (frameSynthesis R).adjoint = 1 := by
  ext u
  simp [frameSynthesis_apply, frameSynthesis_adjoint_apply, hR.sum_adjoint_apply]

/-- If `R` is a tight operator frame, `(frameSynthesis R).adjoint` preserves inner products. -/
theorem inner_frameSynthesis_adjoint {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R) (u v : H) :
    ⟪(frameSynthesis R).adjoint u, (frameSynthesis R).adjoint v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪u, (frameSynthesis R ∘L (frameSynthesis R).adjoint) v⟫_ℝ = ⟪u, v⟫_ℝ
  rw [frameSynthesis_comp_adjoint hR, one_apply_eq_self]

/-- If `R` is a tight operator frame, `(frameSynthesis R).adjoint` is norm-preserving. -/
theorem frameSynthesis_adjoint_norm {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R) (u : H) :
    ‖(frameSynthesis R).adjoint u‖ = ‖u‖ := by
  have hsq : ‖(frameSynthesis R).adjoint u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_frameSynthesis_adjoint hR, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Operator-norm bound `‖(frameSynthesis R).adjoint‖ ≤ 1` for a tight operator frame. -/
theorem norm_frameSynthesis_adjoint_le_one {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R) :
    ‖(frameSynthesis R).adjoint‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, frameSynthesis_adjoint_norm hR]

/-- Operator-norm bound `‖frameSynthesis R‖ ≤ 1` for a tight operator frame. -/
theorem norm_frameSynthesis_le_one {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R) :
    ‖frameSynthesis R‖ ≤ 1 := by
  rw [← ContinuousLinearMap.adjoint.norm_map]
  exact norm_frameSynthesis_adjoint_le_one hR

/-- Every restriction operator `R α` in a tight operator frame has operator norm at most `1`. -/
theorem norm_restriction_le_one {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R) (α : ι) :
    ‖R α‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  have hle : ‖R α u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    calc ‖R α u‖ ^ 2 = ‖((frameSynthesis R).adjoint u) α‖ ^ 2 := by
          rw [frameSynthesis_adjoint_apply]
      _ ≤ ∑ β, ‖((frameSynthesis R).adjoint u) β‖ ^ 2 :=
          Finset.single_le_sum (f := fun β ↦ ‖((frameSynthesis R).adjoint u) β‖ ^ 2)
            (fun β _ ↦ sq_nonneg _) (Finset.mem_univ α)
      _ = ‖(frameSynthesis R).adjoint u‖ ^ 2 := (piLp_norm_sq_eq _).symm
      _ = ‖u‖ ^ 2 := by rw [frameSynthesis_adjoint_norm hR]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- Every prolongation operator `(R α).adjoint` in a tight operator frame has operator norm at
most `1`. -/
theorem norm_restriction_adjoint_le_one {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R) (α : ι) :
    ‖(R α).adjoint‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact norm_restriction_le_one hR α

end TightFrame

/-! ### 2. Lifted Block Operator, Diagonal Block Operator, and Evolution Pullback -/

section BlockOperators

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- The full lifted block operator `(frameSynthesis R).adjoint ∘L A ∘L frameSynthesis R` on
`PiLp 2 Hα` induced by `A : H →L[ℝ] H`. -/
def liftedBlockOp (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) : PiLp 2 Hα →L[ℝ] PiLp 2 Hα :=
  (frameSynthesis R).adjoint.comp (A.comp (frameSynthesis R))

theorem liftedBlockOp_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) :
    liftedBlockOp R A = (frameSynthesis R).adjoint.comp (A.comp (frameSynthesis R)) := by rfl

@[grind =]
theorem liftedBlockOp_apply (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (v : PiLp 2 Hα) :
    liftedBlockOp R A v = (frameSynthesis R).adjoint (A (frameSynthesis R v)) := by rfl

/-- Block-matrix entry formula for `liftedBlockOp R A`: the `α`-th component is
`∑ β, R α (A ((R β).adjoint (v β)))`. -/
theorem liftedBlockOp_component (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (v : PiLp 2 Hα) (α : ι) :
    (liftedBlockOp R A v) α = ∑ β, R α (A ((R β).adjoint (v β))) := by
  rw [liftedBlockOp_apply, frameSynthesis_adjoint_apply, frameSynthesis_apply, map_sum, map_sum]

/-- Inner-product identity
`⟪liftedBlockOp R A v, y⟫_ℝ = ⟪A (frameSynthesis R v), frameSynthesis R y⟫_ℝ`. -/
theorem inner_liftedBlockOp (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (v y : PiLp 2 Hα) :
    ⟪liftedBlockOp R A v, y⟫_ℝ = ⟪A (frameSynthesis R v), frameSynthesis R y⟫_ℝ := by
  rw [liftedBlockOp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- If `A` is symmetric on `H`, then `liftedBlockOp R A` is symmetric on `PiLp 2 Hα`. -/
theorem liftedBlockOp_isSymmetric {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : A.IsSymmetric) :
    (liftedBlockOp R A).IsSymmetric := by
  intro v y
  change ⟪liftedBlockOp R A v, y⟫_ℝ = ⟪v, liftedBlockOp R A y⟫_ℝ
  rw [inner_liftedBlockOp, real_inner_comm (liftedBlockOp R A y) v, inner_liftedBlockOp]
  exact (hA.apply_clm (frameSynthesis R v) (frameSynthesis R y)).trans (real_inner_comm _ _)

/-- If `0 ≤ A` on `H`, then `0 ≤ liftedBlockOp R A` on `PiLp 2 Hα`. -/
theorem nonneg_liftedBlockOp {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : 0 ≤ A) :
    0 ≤ liftedBlockOp R A := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨liftedBlockOp_isSymmetric hApos.isSymmetric, fun v ↦ ?_⟩
  rw [inner_liftedBlockOp]
  exact hApos.inner_nonneg_left (frameSynthesis R v)

/-- Evolution-equation pullback under `(frameSynthesis R).adjoint`: if `R` is a tight operator
frame and `v` satisfies `v'(t) = φ t - A (v t)` at `t`, then
`y(s) = (frameSynthesis R).adjoint (v s)` satisfies
`y'(t) = (frameSynthesis R).adjoint (φ t) - liftedBlockOp R A (y(t))`. -/
theorem liftedBlockOp_hasDerivAt_adjoint {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    {A : H →L[ℝ] H} {v φ : ℝ → H} {t : ℝ} (hv : HasDerivAt v (φ t - A (v t)) t) :
    HasDerivAt (fun s ↦ (frameSynthesis R).adjoint (v s))
      ((frameSynthesis R).adjoint (φ t) - liftedBlockOp R A ((frameSynthesis R).adjoint (v t)))
      t := by
  have hcomp := (frameSynthesis R).adjoint.hasFDerivAt.comp_hasDerivAt t hv
  have heq : (frameSynthesis R).adjoint (φ t - A (v t)) =
      (frameSynthesis R).adjoint (φ t) - liftedBlockOp R A ((frameSynthesis R).adjoint (v t)) := by
    rw [map_sub, liftedBlockOp_apply]
    have hvt : frameSynthesis R ((frameSynthesis R).adjoint (v t)) = v t :=
      DFunLike.congr_fun (frameSynthesis_comp_adjoint hR) (v t)
    rw [hvt]
  exact heq ▸ hcomp

omit [Fintype ι] in
/-- The diagonal block operator on `PiLp 2 Hα` with `α`-th diagonal block
`R α ∘L A ∘L (R α).adjoint`. -/
def diagBlockOp (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) : PiLp 2 Hα →L[ℝ] PiLp 2 Hα :=
  (PiLp.continuousLinearEquiv 2 ℝ Hα).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun α ↦
      (R α).comp (A.comp ((R α).adjoint.comp (PiLp.proj 2 Hα α))))

omit [Fintype ι] in
theorem diagBlockOp_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) :
    diagBlockOp R A =
      (PiLp.continuousLinearEquiv 2 ℝ Hα).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun α ↦
          (R α).comp (A.comp ((R α).adjoint.comp (PiLp.proj 2 Hα α)))) := by rfl

omit [Fintype ι] in
@[simp, grind =]
theorem diagBlockOp_apply (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (v : PiLp 2 Hα) (α : ι) :
    (diagBlockOp R A v) α = R α (A ((R α).adjoint (v α))) := by
  simp [diagBlockOp_def]

/-- Inner-product formula for `diagBlockOp R A`. -/
theorem inner_diagBlockOp (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (v y : PiLp 2 Hα) :
    ⟪diagBlockOp R A v, y⟫_ℝ = ∑ α, ⟪A ((R α).adjoint (v α)), (R α).adjoint (y α)⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [diagBlockOp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- If `A` is symmetric on `H`, then `diagBlockOp R A` is symmetric on `PiLp 2 Hα`. -/
theorem diagBlockOp_isSymmetric {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : A.IsSymmetric) :
    (diagBlockOp R A).IsSymmetric := by
  intro v y
  change ⟪diagBlockOp R A v, y⟫_ℝ = ⟪v, diagBlockOp R A y⟫_ℝ
  rw [inner_diagBlockOp, real_inner_comm (diagBlockOp R A y) v, inner_diagBlockOp]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  exact (hA.apply_clm ((R α).adjoint (v α)) ((R α).adjoint (y α))).trans (real_inner_comm _ _)

/-- If `0 ≤ A` on `H`, then `0 ≤ diagBlockOp R A` on `PiLp 2 Hα`. -/
theorem nonneg_diagBlockOp {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : 0 ≤ A) :
    0 ≤ diagBlockOp R A := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨diagBlockOp_isSymmetric hApos.isSymmetric, fun v ↦ ?_⟩
  rw [inner_diagBlockOp]
  exact Finset.sum_nonneg fun α _ ↦ hApos.inner_nonneg_left _

end BlockOperators

/-! ### 3. Positivity and Coercivity Characterizations -/

section Coercivity

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- For a tight operator frame `R`, `frameSynthesis R` is injective if and only if
`(frameSynthesis R).adjoint ∘L frameSynthesis R = 1`. -/
theorem frameSynthesis_injective_iff_adjoint_comp_eq_one {R : ∀ α, H →L[ℝ] Hα α}
    (hR : IsTightFrame R) :
    Function.Injective (frameSynthesis R) ↔
      (frameSynthesis R).adjoint ∘L frameSynthesis R = 1 := by
  constructor
  · intro hinj
    ext v α
    suffices h : (frameSynthesis R).adjoint (frameSynthesis R v) = v by
      exact congrArg (fun z : PiLp 2 Hα ↦ z α) h
    apply hinj
    change (frameSynthesis R ∘L (frameSynthesis R).adjoint) (frameSynthesis R v) =
      frameSynthesis R v
    rw [frameSynthesis_comp_adjoint hR, one_apply_eq_self]
  · intro hcomp v₁ v₂ hv
    have h1 := DFunLike.congr_fun hcomp v₁
    have h2 := DFunLike.congr_fun hcomp v₂
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h1 h2
    rw [← h1, ← h2, hv]

/-- For a tight operator frame `R`, `frameSynthesis R` is injective if and only if it is an
isometry. -/
theorem frameSynthesis_injective_iff_isometry {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R) :
    Function.Injective (frameSynthesis R) ↔ Isometry (frameSynthesis R) := by
  constructor
  · intro hinj
    have hcomp := (frameSynthesis_injective_iff_adjoint_comp_eq_one hR).mp hinj
    refine AddMonoidHomClass.isometry_of_norm (frameSynthesis R) fun v ↦ ?_
    have hsq : ‖frameSynthesis R v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left]
      change ⟪((frameSynthesis R).adjoint ∘L frameSynthesis R) v, v⟫_ℝ = ‖v‖ ^ 2
      rw [hcomp, one_apply_eq_self, real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · exact Isometry.injective

/-- For a tight operator frame `R`, `frameSynthesis R` is injective if and only if it is bounded
from below on `PiLp 2 Hα`. -/
theorem frameSynthesis_injective_iff_bounded_below {R : ∀ α, H →L[ℝ] Hα α}
    (hR : IsTightFrame R) :
    Function.Injective (frameSynthesis R) ↔
      ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖frameSynthesis R v‖ := by
  constructor
  · intro hinj
    have hiso := (frameSynthesis_injective_iff_isometry hR).mp hinj
    refine ⟨1, one_pos, fun v ↦ ?_⟩
    rw [one_mul, hiso.norm_map_of_map_zero (map_zero _)]
  · rintro ⟨c, hc, hbound⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hle := hbound v
    rw [hv, norm_zero] at hle
    have hv0 : ‖v‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hc
    exact norm_le_zero_iff.mp hv0

/-- If `A` is strictly positive on nonzero vectors (`∀ u ≠ 0, 0 < ⟪u, A u⟫_ℝ`), then
`liftedBlockOp R A` is strictly positive on nonzero vectors if and only if `frameSynthesis R` is
injective. -/
theorem liftedBlockOp_strictPos_iff {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H}
    (hA : ∀ u ≠ 0, 0 < ⟪u, A u⟫_ℝ) :
    (∀ v ≠ 0, 0 < ⟪v, liftedBlockOp R A v⟫_ℝ) ↔ Function.Injective (frameSynthesis R) := by
  have hquad : ∀ v : PiLp 2 Hα,
      ⟪v, liftedBlockOp R A v⟫_ℝ = ⟪frameSynthesis R v, A (frameSynthesis R v)⟫_ℝ := fun v ↦ by
    rw [real_inner_comm (liftedBlockOp R A v) v, inner_liftedBlockOp,
      real_inner_comm (frameSynthesis R v)]
  constructor
  · intro hpos
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hlt := hpos v hv0
    rw [hquad, hv, map_zero, inner_zero_right] at hlt
    exact lt_irrefl 0 hlt
  · intro hinj v hv0
    rw [hquad]
    refine hA (frameSynthesis R v) fun hSv ↦ hv0 ?_
    exact hinj (hSv.trans (map_zero _).symm)

/-- For a tight operator frame `R` and a coercive operator `A`
(`∃ δ > 0, ∀ u, δ * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ`), `liftedBlockOp R A` is coercive on `PiLp 2 Hα` if and
only if `frameSynthesis R` is injective. -/
theorem liftedBlockOp_coercive_iff {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R) {A : H →L[ℝ] H}
    (hA : ∃ δ > 0, ∀ u, δ * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ) :
    (∃ δ' > 0, ∀ v, δ' * ‖v‖ ^ 2 ≤ ⟪v, liftedBlockOp R A v⟫_ℝ) ↔
      Function.Injective (frameSynthesis R) := by
  have hquad : ∀ v : PiLp 2 Hα,
      ⟪v, liftedBlockOp R A v⟫_ℝ = ⟪frameSynthesis R v, A (frameSynthesis R v)⟫_ℝ := fun v ↦ by
    rw [real_inner_comm (liftedBlockOp R A v) v, inner_liftedBlockOp,
      real_inner_comm (frameSynthesis R v)]
  constructor
  · rintro ⟨δ', hδ', hbound⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hle := hbound v
    rw [hquad, hv, map_zero, inner_zero_right] at hle
    have hsq0 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hδ'
    have hsq_eq : ‖v‖ ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)
  · intro hinj
    obtain ⟨δ, hδ, hA_bound⟩ := hA
    have hiso := (frameSynthesis_injective_iff_isometry hR).mp hinj
    refine ⟨δ, hδ, fun v ↦ ?_⟩
    rw [hquad, ← hiso.norm_map_of_map_zero (map_zero _)]
    exact hA_bound (frameSynthesis R v)

end Coercivity

/-! ### 4. Sharp Diagonal Block Inequality and Lifted Norm Bounds -/

section DiagonalBound

variable {ι : Type*} [Fintype ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

private lemma lagrange_diag_sub_lifted (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (v : PiLp 2 Hα) :
    2 * ((Fintype.card ι : ℝ) * ⟪diagBlockOp R A v, v⟫_ℝ - ⟪liftedBlockOp R A v, v⟫_ℝ) =
      ∑ α : ι, ∑ β : ι,
        ⟪A ((R α).adjoint (v α) - (R β).adjoint (v β)),
          (R α).adjoint (v α) - (R β).adjoint (v β)⟫_ℝ := by
  let w : ι → H := fun α ↦ (R α).adjoint (v α)
  have hdiag : ⟪diagBlockOp R A v, v⟫_ℝ = ∑ α, ⟪A (w α), w α⟫_ℝ := inner_diagBlockOp R A v v
  have hlift : ⟪liftedBlockOp R A v, v⟫_ℝ = ∑ α, ∑ β, ⟪A (w α), w β⟫_ℝ := by
    rw [inner_liftedBlockOp, frameSynthesis_apply, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [inner_sum]
  have hterm : ∀ α β : ι,
      ⟪A (w α - w β), w α - w β⟫_ℝ =
        (⟪A (w α), w α⟫_ℝ - ⟪A (w α), w β⟫_ℝ) + (⟪A (w β), w β⟫_ℝ - ⟪A (w β), w α⟫_ℝ) := by
    intro α β
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  change 2 * ((Fintype.card ι : ℝ) * ⟪diagBlockOp R A v, v⟫_ℝ - ⟪liftedBlockOp R A v, v⟫_ℝ) =
    ∑ α : ι, ∑ β : ι, ⟪A (w α - w β), w α - w β⟫_ℝ
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : (∑ α : ι, ∑ _β : ι, ⟪A (w α), w α⟫_ℝ) =
      (Fintype.card ι : ℝ) * ∑ α, ⟪A (w α), w α⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs2 : (∑ _α : ι, ∑ β : ι, ⟪A (w β), w β⟫_ℝ) =
      (Fintype.card ι : ℝ) * ∑ β, ⟪A (w β), w β⟫_ℝ := by
    rw [Finset.sum_comm]
    exact hs1
  have hs3 : (∑ α : ι, ∑ β : ι, ⟪A (w β), w α⟫_ℝ) = ∑ α, ∑ β, ⟪A (w α), w β⟫_ℝ :=
    Finset.sum_comm
  rw [hs1, hs2, hs3, ← hdiag, ← hlift]
  ring

/-- **Sharp diagonal-dominance inequality**: for `0 ≤ A`, the quadratic form of `liftedBlockOp R A`
is bounded above by `Fintype.card ι` times that of `diagBlockOp R A`. -/
theorem liftedBlockOp_le_card_smul_diagBlockOp (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H}
    (hA : 0 ≤ A) (v : PiLp 2 Hα) :
    ⟪liftedBlockOp R A v, v⟫_ℝ ≤ (Fintype.card ι : ℝ) * ⟪diagBlockOp R A v, v⟫_ℝ := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hnonneg : 0 ≤ ∑ α : ι, ∑ β : ι,
      ⟪A ((R α).adjoint (v α) - (R β).adjoint (v β)),
        (R α).adjoint (v α) - (R β).adjoint (v β)⟫_ℝ :=
    Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ hApos.inner_nonneg_left _
  rw [← lagrange_diag_sub_lifted] at hnonneg
  linarith

/-- Operator-order formulation `(1 / Fintype.card ι) • liftedBlockOp R A ≤ diagBlockOp R A` when
`ι` is nonempty and `0 ≤ A`. -/
theorem card_inv_smul_liftedBlockOp_le_diagBlockOp [Nonempty ι] {R : ∀ α, H →L[ℝ] Hα α}
    {A : H →L[ℝ] H} (hA : 0 ≤ A) :
    (1 / (Fintype.card ι : ℝ)) • liftedBlockOp R A ≤ diagBlockOp R A := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
  refine ⟨?_, fun v ↦ ?_⟩
  · exact (diagBlockOp_isSymmetric hApos.isSymmetric).sub
      ((liftedBlockOp_isSymmetric hApos.isSymmetric).smul RCLike.conj_to_real)
  · rw [sub_apply, smul_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real, sub_nonneg]
    have hle := liftedBlockOp_le_card_smul_diagBlockOp R hA v
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / Fintype.card ι)
    have hcancel :
        (1 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * ⟪diagBlockOp R A v, v⟫_ℝ) =
          ⟪diagBlockOp R A v, v⟫_ℝ := by
      field_simp [hcard.ne']
    rwa [hcancel] at hmul

/-- Lifted state norm estimate for `diagBlockOp R A` when `R` is a tight operator frame:
`‖diagBlockOp R A ((frameSynthesis R).adjoint u)‖ ≤ ∑ α, ‖A ((R α).adjoint (R α u))‖`. -/
theorem norm_diagBlockOp_adjoint_le {R : ∀ α, H →L[ℝ] Hα α} (hR : IsTightFrame R)
    (A : H →L[ℝ] H) (u : H) :
    ‖diagBlockOp R A ((frameSynthesis R).adjoint u)‖ ≤ ∑ α, ‖A ((R α).adjoint (R α u))‖ := by
  have hcomp : ∀ α : ι,
      ‖(diagBlockOp R A ((frameSynthesis R).adjoint u)) α‖ ≤ ‖A ((R α).adjoint (R α u))‖ := by
    intro α
    rw [diagBlockOp_apply, frameSynthesis_adjoint_apply]
    calc ‖R α (A ((R α).adjoint (R α u)))‖
        ≤ ‖R α‖ * ‖A ((R α).adjoint (R α u))‖ := (R α).le_opNorm _
      _ ≤ 1 * ‖A ((R α).adjoint (R α u))‖ :=
          mul_le_mul_of_nonneg_right (norm_restriction_le_one hR α) (norm_nonneg _)
      _ = ‖A ((R α).adjoint (R α u))‖ := one_mul _
  have hsq : ‖diagBlockOp R A ((frameSynthesis R).adjoint u)‖ ^ 2 ≤
      (∑ α, ‖A ((R α).adjoint (R α u))‖) ^ 2 := by
    calc ‖diagBlockOp R A ((frameSynthesis R).adjoint u)‖ ^ 2
        = ∑ α, ‖(diagBlockOp R A ((frameSynthesis R).adjoint u)) α‖ ^ 2 := piLp_norm_sq_eq _
      _ ≤ ∑ α, ‖A ((R α).adjoint (R α u))‖ ^ 2 :=
          Finset.sum_le_sum fun α _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hcomp α) 2
      _ ≤ (∑ α, ‖A ((R α).adjoint (R α u))‖) ^ 2 :=
          sum_sq_le_sq_sum fun α ↦ norm_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun α _ ↦ norm_nonneg _)).mp hsq

end DiagonalBound

/-! ### 5. Lower and Upper Triangular Block Splittings -/

section TriangularSplitting

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Hα : ι → Type*} [∀ α, NormedAddCommGroup (Hα α)] [∀ α, InnerProductSpace ℝ (Hα α)]
  [∀ α, CompleteSpace (Hα α)]

/-- Lower triangular block operator on `PiLp 2 Hα` with half-diagonal blocks
`(1 / 2) • R α ∘L A ∘L (R α).adjoint` and strict lower off-diagonal blocks `β < α`. -/
def lowerTriBlockOp (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) : PiLp 2 Hα →L[ℝ] PiLp 2 Hα :=
  (PiLp.continuousLinearEquiv 2 ℝ Hα).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun α ↦
      (1 / 2 : ℝ) • ((R α).comp (A.comp ((R α).adjoint.comp (PiLp.proj 2 Hα α)))) +
        ∑ β with β < α, (R α).comp (A.comp ((R β).adjoint.comp (PiLp.proj 2 Hα β))))

theorem lowerTriBlockOp_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) :
    lowerTriBlockOp R A =
      (PiLp.continuousLinearEquiv 2 ℝ Hα).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun α ↦
          (1 / 2 : ℝ) • ((R α).comp (A.comp ((R α).adjoint.comp (PiLp.proj 2 Hα α)))) +
            ∑ β with β < α, (R α).comp (A.comp ((R β).adjoint.comp (PiLp.proj 2 Hα β)))) := by rfl

@[simp, grind =]
theorem lowerTriBlockOp_apply (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (v : PiLp 2 Hα) (α : ι) :
    (lowerTriBlockOp R A v) α =
      (1 / 2 : ℝ) • R α (A ((R α).adjoint (v α))) +
        ∑ β with β < α, R α (A ((R β).adjoint (v β))) := by
  simp [lowerTriBlockOp_def]

/-- Upper triangular block operator on `PiLp 2 Hα` with half-diagonal blocks
`(1 / 2) • R α ∘L A ∘L (R α).adjoint` and strict upper off-diagonal blocks `α < β`. -/
def upperTriBlockOp (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) : PiLp 2 Hα →L[ℝ] PiLp 2 Hα :=
  (PiLp.continuousLinearEquiv 2 ℝ Hα).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun α ↦
      (1 / 2 : ℝ) • ((R α).comp (A.comp ((R α).adjoint.comp (PiLp.proj 2 Hα α)))) +
        ∑ β with α < β, (R α).comp (A.comp ((R β).adjoint.comp (PiLp.proj 2 Hα β))))

theorem upperTriBlockOp_def (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) :
    upperTriBlockOp R A =
      (PiLp.continuousLinearEquiv 2 ℝ Hα).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun α ↦
          (1 / 2 : ℝ) • ((R α).comp (A.comp ((R α).adjoint.comp (PiLp.proj 2 Hα α)))) +
            ∑ β with α < β, (R α).comp (A.comp ((R β).adjoint.comp (PiLp.proj 2 Hα β)))) := by rfl

@[simp, grind =]
theorem upperTriBlockOp_apply (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) (v : PiLp 2 Hα) (α : ι) :
    (upperTriBlockOp R A v) α =
      (1 / 2 : ℝ) • R α (A ((R α).adjoint (v α))) +
        ∑ β with α < β, R α (A ((R β).adjoint (v β))) := by
  simp [upperTriBlockOp_def]

private lemma sum_eq_self_add_lt_add_gt {M : Type*} [AddCommMonoid M] (α : ι) (f : ι → M) :
    ∑ β, f β = f α + (∑ β with β < α, f β) + (∑ β with α < β, f β) := by
  classical
  let s_lt : Finset ι := Finset.univ.filter (· < α)
  let s_gt : Finset ι := Finset.univ.filter (α < ·)
  have hdisj1 : Disjoint ({α} : Finset ι) s_lt := by
    rw [Finset.disjoint_singleton_left]
    simp [s_lt]
  have hdisj2 : Disjoint ({α} ∪ s_lt) s_gt := by
    rw [Finset.disjoint_left]
    intro β hβ hgt
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, s_lt, s_gt] at hβ hgt
    rcases hβ with rfl | hlt
    · exact lt_irrefl _ hgt
    · exact lt_asymm hlt hgt
  have huniv : (Finset.univ : Finset ι) = ({α} ∪ s_lt) ∪ s_gt := by
    ext β
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      true_and, true_iff, s_lt, s_gt]
    rcases lt_trichotomy β α with hlt | rfl | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr hgt
  change ∑ β ∈ Finset.univ, f β = f α + (∑ β ∈ s_lt, f β) + (∑ β ∈ s_gt, f β)
  rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]

/-- Additive splitting `lowerTriBlockOp R A + upperTriBlockOp R A = liftedBlockOp R A`. -/
theorem lowerTriBlockOp_add_upperTriBlockOp (R : ∀ α, H →L[ℝ] Hα α) (A : H →L[ℝ] H) :
    lowerTriBlockOp R A + upperTriBlockOp R A = liftedBlockOp R A := by
  ext v : 1
  ext α
  rw [add_apply, PiLp.add_apply, lowerTriBlockOp_apply, upperTriBlockOp_apply,
    liftedBlockOp_component, sum_eq_self_add_lt_add_gt α]
  set d := R α (A ((R α).adjoint (v α)))
  set sl := ∑ β with β < α, R α (A ((R β).adjoint (v β)))
  set su := ∑ β with α < β, R α (A ((R β).adjoint (v β)))
  have hhalf : (1 / 2 : ℝ) • d + (1 / 2 : ℝ) • d = d := by
    rw [← add_smul]
    norm_num
  calc ((1 / 2 : ℝ) • d + sl) + ((1 / 2 : ℝ) • d + su)
      = ((1 / 2 : ℝ) • d + (1 / 2 : ℝ) • d) + sl + su := by abel
    _ = d + sl + su := by rw [hhalf]

/-- If `A` is symmetric on `H`, then `(lowerTriBlockOp R A).adjoint = upperTriBlockOp R A`. -/
theorem lowerTriBlockOp_adjoint {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : A.IsSymmetric) :
    (lowerTriBlockOp R A).adjoint = upperTriBlockOp R A := by
  ext v : 1
  refine ext_inner_right ℝ fun y : PiLp 2 Hα ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [lowerTriBlockOp_apply, upperTriBlockOp_apply, inner_add_right, inner_add_left,
    Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_left (R α),
      ← ContinuousLinearMap.adjoint_inner_right (R α)]
    exact (hA.apply_clm ((R α).adjoint (v α)) ((R α).adjoint (y α))).symm
  · have hswap :
        (∑ α : ι, ⟪v α, ∑ β with β < α, R α (A ((R β).adjoint (y β)))⟫_ℝ) =
          ∑ β : ι, ∑ α with β < α, ⟪A ((R α).adjoint (v α)), (R β).adjoint (y β)⟫_ℝ := by
      calc (∑ α : ι, ⟪v α, ∑ β with β < α, R α (A ((R β).adjoint (y β)))⟫_ℝ)
          = ∑ α : ι, ∑ β with β < α, ⟪v α, R α (A ((R β).adjoint (y β)))⟫_ℝ := by
            refine Finset.sum_congr rfl fun α _ ↦ inner_sum _ _ _
        _ = ∑ α : ι, ∑ β : ι,
              if β < α then ⟪A ((R α).adjoint (v α)), (R β).adjoint (y β)⟫_ℝ else 0 := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            split_ifs with hlt
            · rw [← ContinuousLinearMap.adjoint_inner_left]
              exact (hA.apply_clm ((R α).adjoint (v α)) ((R β).adjoint (y β))).symm
            · rfl
        _ = ∑ β : ι, ∑ α : ι,
              if β < α then ⟪A ((R α).adjoint (v α)), (R β).adjoint (y β)⟫_ℝ else 0 :=
            Finset.sum_comm
        _ = ∑ β : ι, ∑ α with β < α, ⟪A ((R α).adjoint (v α)), (R β).adjoint (y β)⟫_ℝ := by
            refine Finset.sum_congr rfl fun β _ ↦ (Finset.sum_filter _ _).symm
    rw [hswap]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]

/-- If `A` is symmetric on `H`, then `(upperTriBlockOp R A).adjoint = lowerTriBlockOp R A`. -/
theorem upperTriBlockOp_adjoint {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H} (hA : A.IsSymmetric) :
    (upperTriBlockOp R A).adjoint = lowerTriBlockOp R A := by
  rw [← lowerTriBlockOp_adjoint hA, ContinuousLinearMap.adjoint_adjoint]

/-- If `A` is symmetric on `H`, the alternating product `lowerTriBlockOp R A ∘L upperTriBlockOp R A`
is positive semidefinite. -/
theorem nonneg_lowerTriBlockOp_comp_upperTriBlockOp {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H}
    (hA : A.IsSymmetric) :
    0 ≤ lowerTriBlockOp R A ∘L upperTriBlockOp R A := by
  rw [← upperTriBlockOp_adjoint hA, ContinuousLinearMap.nonneg_iff_isPositive]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self (upperTriBlockOp R A)

/-- If `A` is symmetric on `H`, the alternating product `lowerTriBlockOp R A ∘L upperTriBlockOp R A`
is symmetric. -/
theorem lowerTriBlockOp_comp_upperTriBlockOp_isSymmetric {R : ∀ α, H →L[ℝ] Hα α} {A : H →L[ℝ] H}
    (hA : A.IsSymmetric) :
    (lowerTriBlockOp R A ∘L upperTriBlockOp R A).IsSymmetric :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (nonneg_lowerTriBlockOp_comp_upperTriBlockOp hA)).isSymmetric

/-- For symmetric `A`, `2 * ⟪lowerTriBlockOp R A v, v⟫_ℝ = ⟪liftedBlockOp R A v, v⟫_ℝ`. -/
theorem two_mul_inner_lowerTriBlockOp (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H}
    (hA : A.IsSymmetric) (v : PiLp 2 Hα) :
    2 * ⟪lowerTriBlockOp R A v, v⟫_ℝ = ⟪liftedBlockOp R A v, v⟫_ℝ := by
  have heq : ⟪upperTriBlockOp R A v, v⟫_ℝ = ⟪lowerTriBlockOp R A v, v⟫_ℝ := by
    rw [← lowerTriBlockOp_adjoint hA, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  rw [← lowerTriBlockOp_add_upperTriBlockOp, add_apply, inner_add_left, heq]
  ring

/-- For symmetric `A`, `2 * ⟪upperTriBlockOp R A v, v⟫_ℝ = ⟪liftedBlockOp R A v, v⟫_ℝ`. -/
theorem two_mul_inner_upperTriBlockOp (R : ∀ α, H →L[ℝ] Hα α) {A : H →L[ℝ] H}
    (hA : A.IsSymmetric) (v : PiLp 2 Hα) :
    2 * ⟪upperTriBlockOp R A v, v⟫_ℝ = ⟪liftedBlockOp R A v, v⟫_ℝ := by
  have heq : ⟪upperTriBlockOp R A v, v⟫_ℝ = ⟪lowerTriBlockOp R A v, v⟫_ℝ := by
    rw [← lowerTriBlockOp_adjoint hA, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  rw [heq]
  exact two_mul_inner_lowerTriBlockOp R hA v

private lemma half_add_sum_lt_le_sum (α : ι) (f : ι → ℝ) (hf : ∀ β, 0 ≤ f β) :
    (1 / 2 : ℝ) * f α + (∑ β with β < α, f β) ≤ ∑ β, f β := by
  rw [sum_eq_self_add_lt_add_gt α]
  have h1 : (1 / 2 : ℝ) * f α ≤ f α := by linarith [hf α]
  have h2 : 0 ≤ ∑ β with α < β, f β := Finset.sum_nonneg fun β _ ↦ hf β
  linarith

private lemma half_add_sum_gt_le_sum (α : ι) (f : ι → ℝ) (hf : ∀ β, 0 ≤ f β) :
    (1 / 2 : ℝ) * f α + (∑ β with α < β, f β) ≤ ∑ β, f β := by
  rw [sum_eq_self_add_lt_add_gt α]
  have h1 : (1 / 2 : ℝ) * f α ≤ f α := by linarith [hf α]
  have h2 : 0 ≤ ∑ β with β < α, f β := Finset.sum_nonneg fun β _ ↦ hf β
  linarith

/-- Norm estimate for the alternating product `lowerTriBlockOp R A ∘L upperTriBlockOp R A` applied
to a lifted state `(frameSynthesis R).adjoint u` when `R` is a tight operator frame. -/
theorem norm_lowerTriBlockOp_comp_upperTriBlockOp_adjoint_le {R : ∀ α, H →L[ℝ] Hα α}
    (hR : IsTightFrame R) (A : H →L[ℝ] H) (u : H) :
    ‖(lowerTriBlockOp R A ∘L upperTriBlockOp R A) ((frameSynthesis R).adjoint u)‖ ≤
      (Fintype.card ι : ℝ) *
        ∑ α, ∑ β, ‖A ((R α).adjoint (R α (A ((R β).adjoint (R β u)))))‖ := by
  let y : PiLp 2 Hα := (frameSynthesis R).adjoint u
  let w : PiLp 2 Hα := upperTriBlockOp R A y
  let z : ι → ι → H := fun α β ↦ A ((R α).adjoint (R α (A ((R β).adjoint (R β u)))))
  let S : ℝ := ∑ α, ∑ β, ‖z α β‖
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hw_term : ∀ α : ι, ‖A ((R α).adjoint (w α))‖ ≤ ∑ β, ‖z α β‖ := by
    intro α
    have hw_eq : A ((R α).adjoint (w α)) = (1 / 2 : ℝ) • z α α + ∑ β with α < β, z α β := by
      dsimp only [w, y, z]
      rw [upperTriBlockOp_apply, map_add, map_smul, map_sum, map_add, map_smul, map_sum]
      simp [frameSynthesis_adjoint_apply]
    rw [hw_eq]
    calc ‖(1 / 2 : ℝ) • z α α + ∑ β with α < β, z α β‖
        ≤ ‖(1 / 2 : ℝ) • z α α‖ + ‖∑ β with α < β, z α β‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖z α α‖ + ∑ β with α < β, ‖z α β‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          exact add_le_add le_rfl (norm_sum_le _ _)
      _ ≤ ∑ β, ‖z α β‖ := half_add_sum_gt_le_sum α (fun β ↦ ‖z α β‖) fun _ ↦ norm_nonneg _
  have hcomp : ∀ δ : ι, ‖(lowerTriBlockOp R A w) δ‖ ≤ S := by
    intro δ
    let q : H := (1 / 2 : ℝ) • A ((R δ).adjoint (w δ)) +
      ∑ α with α < δ, A ((R α).adjoint (w α))
    have hδ_eq : (lowerTriBlockOp R A w) δ = R δ q := by
      dsimp only [q]
      rw [lowerTriBlockOp_apply, map_add, map_smul, map_sum]
    rw [hδ_eq]
    calc ‖R δ q‖ ≤ ‖R δ‖ * ‖q‖ := (R δ).le_opNorm q
      _ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right (norm_restriction_le_one hR δ) (norm_nonneg _)
      _ = ‖q‖ := one_mul _
      _ ≤ ‖(1 / 2 : ℝ) • A ((R δ).adjoint (w δ))‖ +
            ‖∑ α with α < δ, A ((R α).adjoint (w α))‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖A ((R δ).adjoint (w δ))‖ +
            ∑ α with α < δ, ‖A ((R α).adjoint (w α))‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          exact add_le_add le_rfl (norm_sum_le _ _)
      _ ≤ ∑ α, ‖A ((R α).adjoint (w α))‖ :=
          half_add_sum_lt_le_sum δ (fun α ↦ ‖A ((R α).adjoint (w α))‖) fun _ ↦ norm_nonneg _
      _ ≤ S := Finset.sum_le_sum fun α _ ↦ hw_term α
  have hcard_sq : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr hpos
      nlinarith
  have hsq : ‖(lowerTriBlockOp R A ∘L upperTriBlockOp R A) y‖ ^ 2 ≤
      ((Fintype.card ι : ℝ) * S) ^ 2 := by
    change ‖lowerTriBlockOp R A w‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * S) ^ 2
    calc ‖lowerTriBlockOp R A w‖ ^ 2
        = ∑ δ, ‖(lowerTriBlockOp R A w) δ‖ ^ 2 := piLp_norm_sq_eq _
      _ ≤ ∑ _δ : ι, S ^ 2 :=
          Finset.sum_le_sum fun δ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp δ) 2
      _ = (Fintype.card ι : ℝ) * S ^ 2 := by simp [Finset.sum_const]
      _ ≤ (Fintype.card ι : ℝ) ^ 2 * S ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_sq (sq_nonneg S)
      _ = ((Fintype.card ι : ℝ) * S) ^ 2 := (mul_pow _ _ 2).symm
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hS_nonneg)).mp hsq

end TriangularSplitting

/-! ### 6. Canonical Coordinate Tight Frame and Redundant Sharpness Witness -/

section Witnesses

/-- Coordinate projections `EuclideanSpace.proj : ∀ α : ι, EuclideanSpace ℝ ι →L[ℝ] ℝ` form a
tight operator frame on `EuclideanSpace ℝ ι`. -/
theorem isTightFrame_euclideanSpace_proj (ι : Type*) [Fintype ι] :
    IsTightFrame (fun α : ι ↦ (EuclideanSpace.proj α : EuclideanSpace ℝ ι →L[ℝ] ℝ)) := by
  rw [isTightFrame_iff]
  ext u : 1
  refine ext_inner_right ℝ fun w : EuclideanSpace ℝ ι ↦ ?_
  rw [sum_apply, one_apply_eq_self, sum_inner]
  have hterm : ∀ α : ι,
      ⟪((EuclideanSpace.proj α : EuclideanSpace ℝ ι →L[ℝ] ℝ).adjoint (EuclideanSpace.proj α u)),
        w⟫_ℝ = ⟪u α, w α⟫_ℝ := by
    intro α
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun α _ ↦ hterm α

/-- The synthesis operator of the coordinate-projection tight frame on `EuclideanSpace ℝ ι` is
injective. -/
theorem injective_frameSynthesis_euclideanSpace_proj (ι : Type*) [Fintype ι] :
    Function.Injective
      (frameSynthesis (fun α : ι ↦ (EuclideanSpace.proj α : EuclideanSpace ℝ ι →L[ℝ] ℝ))) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro v hv
  ext α
  have hinner := congrArg (fun z : EuclideanSpace ℝ ι ↦ ⟪z, EuclideanSpace.single α (1 : ℝ)⟫_ℝ) hv
  rw [frameSynthesis_apply, sum_inner, inner_zero_left] at hinner
  have hsum : ∑ β : ι,
      ⟪(EuclideanSpace.proj β : EuclideanSpace ℝ ι →L[ℝ] ℝ).adjoint (v β),
        EuclideanSpace.single α (1 : ℝ)⟫_ℝ = v α := by
    rw [Fintype.sum_eq_single α]
    · rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.coe_proj]
      change ⟪v α, Pi.single (M := fun _ : ι ↦ ℝ) α (1 : ℝ) α⟫_ℝ = v α
      rw [Pi.single_eq_same, RCLike.inner_apply, conj_trivial, one_mul]
    · intro β hβα
      rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.coe_proj]
      change ⟪v β, Pi.single (M := fun _ : ι ↦ ℝ) α (1 : ℝ) β⟫_ℝ = 0
      rw [Pi.single_eq_of_ne hβα, inner_zero_right]
  exact hsum.symm.trans hinner

/-- **Redundant tight-frame sharpness witness**: on `H = EuclideanSpace ℝ (Fin 2)` with two copies
of `H`, there exists a tight operator frame `R` whose synthesis operator is not injective (so
`liftedBlockOp R 1` fails strict positivity despite `1` being coercive), and which attains exact
equality with factor `Fintype.card (Fin 2) = 2` in `liftedBlockOp_le_card_smul_diagBlockOp` on a
nonzero vector. -/
theorem exists_isTightFrame_redundant_sharp_finTwo :
    ∃ (R : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (v_ker v_eq : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))),
      IsTightFrame R ∧
        ¬ Function.Injective (frameSynthesis R) ∧
        v_ker ≠ 0 ∧
        ⟪v_ker, liftedBlockOp R 1 v_ker⟫_ℝ = 0 ∧
        v_eq ≠ 0 ∧
        0 < ⟪diagBlockOp R 1 v_eq, v_eq⟫_ℝ ∧
        ⟪liftedBlockOp R 1 v_eq, v_eq⟫_ℝ =
          (Fintype.card (Fin 2) : ℝ) * ⟪diagBlockOp R 1 v_eq, v_eq⟫_ℝ := by
  let c : ℝ := Real.sqrt (1 / 2)
  have hc_sq : c * c = 1 / 2 := by
    dsimp only [c]
    rw [← sq, Real.sq_sqrt (by norm_num)]
  let R : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ c • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
  have hadj : ∀ α : Fin 2, (R α).adjoint = R α := fun α ↦ by
    dsimp only [R]
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, star_trivial, star_one]
  have htight : IsTightFrame R := by
    rw [isTightFrame_iff, Fin.sum_univ_two]
    simp_rw [hadj]
    ext u
    simp only [R, add_apply, ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self,
      smul_smul, hc_sq, ← add_smul]
    norm_num
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at he₀_norm
    norm_num at he₀_norm
  let v_ker : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm ![e₀, -e₀]
  let v_eq : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuousLinearEquiv 2 ℝ _).symm ![e₀, e₀]
  have hv_ker_ne : v_ker ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : PiLp 2 _ ↦ z 0) h
    exact he₀_ne h0
  have hv_eq_ne : v_eq ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : PiLp 2 _ ↦ z 0) h
    exact he₀_ne h0
  have hS_ker : frameSynthesis R v_ker = 0 := by
    rw [frameSynthesis_apply, Fin.sum_univ_two]
    simp_rw [hadj]
    simp [R, v_ker]
  have hnot_inj : ¬ Function.Injective (frameSynthesis R) := fun hinj ↦
    hv_ker_ne (hinj (hS_ker.trans (map_zero _).symm))
  have hdiag_eq : ⟪diagBlockOp R 1 v_eq, v_eq⟫_ℝ = 1 := by
    rw [inner_diagBlockOp, Fin.sum_univ_two]
    simp_rw [hadj]
    simp only [one_apply_eq_self, R, v_eq, PiLp.continuousLinearEquiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀_norm, mul_one, hc_sq]
    norm_num
  have hlift_eq : ⟪liftedBlockOp R 1 v_eq, v_eq⟫_ℝ = 2 := by
    have hS_eq : frameSynthesis R v_eq = (2 * c) • e₀ := by
      rw [frameSynthesis_apply, Fin.sum_univ_two]
      simp_rw [hadj]
      simp only [R, v_eq, PiLp.continuousLinearEquiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_apply, one_apply_eq_self]
      module
    rw [inner_liftedBlockOp, one_apply_eq_self, hS_eq, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀_norm, mul_one]
    calc 2 * c * (2 * c) = 4 * (c * c) := by ring
      _ = 2 := by rw [hc_sq]; norm_num
  refine ⟨R, v_ker, v_eq, htight, hnot_inj, hv_ker_ne, ?_, hv_eq_ne, ?_, ?_⟩
  · rw [real_inner_comm _ v_ker, inner_liftedBlockOp, hS_ker, map_zero, inner_zero_left]
  · rw [hdiag_eq]
    exact one_pos
  · rw [hlift_eq, hdiag_eq, Fintype.card_fin]
    norm_num

end Witnesses

end PaperLib.NumericalAnalysis.SolutionSplitting
