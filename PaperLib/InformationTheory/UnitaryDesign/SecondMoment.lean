module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Unitary 2-Designs and Schur–Weyl Second-Moment Haar Twirling

Two-copy swap operator calculus on `Fin 2 → d`, measure-based and `ε`-approximate unitary
`k`-designs on `Matrix.unitaryGroup d ℂ`, `2 → 1` design-order lowering, the Schur–Weyl two-copy
unitary commutant theorem, and Weingarten and symmetric second-moment Haar twirl formulas under
standard Lean axioms (Weingarten 1978; Dankert, Cleve, Emerson & Livine 2009; Brandão, Harrow &
Horodecki 2016).

## Main declarations
* `Matrix.swapTensor`, `Matrix.trace_swapTensor`, `Matrix.commute_piKronecker_swapTensor`,
  `Matrix.trace_piKronecker_two`, `Matrix.trace_piKronecker_two_mul_swapTensor`: two-copy swap
  operator on `Fin 2 → d` and Kronecker swap-trace identities.
* `Matrix.measureTwirl`, `Matrix.measureTensorTwirl`, `Matrix.IsMeasureUnitaryDesign`,
  `Matrix.IsApproxUnitaryDesign`, `Matrix.IsApproxUnitaryDesign.one_of_two`,
  `Matrix.IsMeasureUnitaryDesign.one_of_two`: Bochner twirling against Borel measures on
  `Matrix.unitaryGroup d ℂ`, exact and `ε`-approximate unitary `k`-designs, and `2 → 1` lowering.
* `Matrix.commute_forall_unitaryGroup_two_iff`, `Matrix.haarTensorTwirl_two_eq`,
  `Matrix.haarTensorTwirl_two_of_card_le_one`, `Matrix.haarTensorTwirl_two_of_mul_swapTensor`,
  `Matrix.haarTensorTwirl_two_piKronecker_vecMulVec`: Schur–Weyl two-copy commutant, Weingarten
  second-moment formula, and symmetric/pure-state twirl `((|d|(|d| + 1))⁻¹) • (1 + swapTensor d)`.

## References

* Chinonso Onah, Roman Firt, Kristel Michielsen, *Empirical Quantum Advantage in Constrained
  Optimization from Encoded Unitary Designs*, arXiv:2511.14296 (2025) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

private def finTwoProdEquiv (d : Type*) : (Fin 2 → d) ≃ d × d where
  toFun σ := (σ 0, σ 1)
  invFun p := ![p.1, p.2]
  left_inv σ := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

@[simp] private lemma finTwoProdEquiv_symm_apply {d : Type*} (p : d × d) :
    (finTwoProdEquiv d).symm p = ![p.1, p.2] := rfl

/-! ### 1. Two-copy swap operator and Kronecker trace identities -/

section SwapTensor

/-- The two-copy tensor swap operator on `Fin 2 → d`, with `(σ, τ)`-entry equal to `1` when
`σ 0 = τ 1 ∧ σ 1 = τ 0` and `0` otherwise. -/
def swapTensor (d : Type*) [DecidableEq d] : Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
  Matrix.of fun σ τ ↦ if σ 0 = τ 1 ∧ σ 1 = τ 0 then 1 else 0

/-- Definitional expansion of `Matrix.swapTensor`. -/
theorem swapTensor_def (d : Type*) [DecidableEq d] :
    swapTensor d = Matrix.of fun σ τ ↦ if σ 0 = τ 1 ∧ σ 1 = τ 0 then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.swapTensor`. -/
@[simp, grind =] theorem swapTensor_apply {d : Type*} [DecidableEq d] (σ τ : Fin 2 → d) :
    swapTensor d σ τ = if σ 0 = τ 1 ∧ σ 1 = τ 0 then 1 else 0 := by rfl

/-- The two-copy swap operator equals its conjugate transpose. -/
@[simp, grind =] theorem swapTensor_conjTranspose {d : Type*} [DecidableEq d] :
    (swapTensor d)ᴴ = swapTensor d := by
  ext σ τ; simp [conjTranspose_apply, swapTensor_apply, eq_comm, and_comm]

/-- The two-copy swap operator is Hermitian. -/
theorem isHermitian_swapTensor {d : Type*} [DecidableEq d] :
    (swapTensor d).IsHermitian := swapTensor_conjTranspose

/-- Trace of a two-factor `piKronecker ![A, B]` factors as `A.trace * B.trace`. -/
@[simp, grind =] theorem trace_piKronecker_two {d : Type*} [Fintype d] (A B : Matrix d d ℂ) :
    (piKronecker ![A, B]).trace = A.trace * B.trace := by
  rw [trace_piKronecker, Fin.prod_univ_two]; rfl

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Right multiplication by `swapTensor d` swaps the two column coordinates of a matrix. -/
@[simp, grind =]
theorem mul_swapTensor_apply (M : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) (σ τ : Fin 2 → d) :
    (M * swapTensor d) σ τ = M σ ![τ 1, τ 0] := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ![τ 1, τ 0]]
  · simp [swapTensor_apply]
  · intro ρ _ hne
    have hnot : ¬ (ρ 0 = τ 1 ∧ ρ 1 = τ 0) := fun ⟨h0, h1⟩ ↦
      hne <| funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    simp [swapTensor_apply, hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Left multiplication by `swapTensor d` swaps the two row coordinates of a matrix. -/
@[simp, grind =]
theorem swapTensor_mul_apply (M : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) (σ τ : Fin 2 → d) :
    (swapTensor d * M) σ τ = M ![σ 1, σ 0] τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ![σ 1, σ 0]]
  · simp [swapTensor_apply]
  · intro ρ _ hne
    have hnot : ¬ (σ 0 = ρ 1 ∧ σ 1 = ρ 0) := fun ⟨h0, h1⟩ ↦
      hne <| funext fun i ↦ by fin_cases i <;> simp [h0, h1]
    simp [swapTensor_apply, hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The two-copy swap operator is an involution: `swapTensor d * swapTensor d = 1`. -/
@[simp, grind =]
theorem swapTensor_mul_self : swapTensor d * swapTensor d = 1 := by
  ext σ τ; rw [swapTensor_mul_apply]
  simp [swapTensor_apply, Matrix.one_apply, funext_iff, Fin.forall_fin_two, and_comm]

/-- The two-copy swap operator belongs to `Matrix.unitaryGroup (Fin 2 → d) ℂ`. -/
theorem swapTensor_mem_unitaryGroup : swapTensor d ∈ Matrix.unitaryGroup (Fin 2 → d) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, swapTensor_conjTranspose, swapTensor_mul_self]

/-- The trace of `swapTensor d` equals the single-copy dimension `Fintype.card d`. -/
@[simp, grind =]
theorem trace_swapTensor : (swapTensor d).trace = Fintype.card d := by
  rw [trace, ← (finTwoProdEquiv d).symm.sum_comp, Fintype.sum_prod_type]
  have hrow (a : d) : (∑ b : d, diag (swapTensor d) ((finTwoProdEquiv d).symm (a, b))) = 1 := by
    rw [Finset.sum_eq_single a]
    · simp [swapTensor_apply]
    · intro b _ hb; simp [swapTensor_apply, hb.symm]
    · intro h; exact (h (Finset.mem_univ a)).elim
  simp_rw [hrow]; simp

/-- Every two-fold Kronecker power `A ⊗ A` commutes with `swapTensor d`. -/
theorem commute_piKronecker_swapTensor (A : Matrix d d ℂ) :
    Commute (piKronecker (fun _ : Fin 2 ↦ A)) (swapTensor d) := by
  rw [Commute, SemiconjBy]; ext σ τ; rw [mul_swapTensor_apply, swapTensor_mul_apply]
  simp [piKronecker_apply, Fin.prod_univ_two, mul_comm]

/-- **Two-copy swap-trace identity:** `Tr((A ⊗ B) F) = Tr(A B)`. -/
@[simp, grind =]
theorem trace_piKronecker_two_mul_swapTensor (A B : Matrix d d ℂ) :
    (piKronecker ![A, B] * swapTensor d).trace = (A * B).trace := by
  simp only [trace, diag_apply]; simp_rw [mul_swapTensor_apply]
  rw [← (finTwoProdEquiv d).symm.sum_comp, Fintype.sum_prod_type]
  simp [piKronecker_apply, Fin.prod_univ_two, Matrix.mul_apply]

end SwapTensor

/-! ### 2. Measure-based twirling and approximate unitary designs -/

private def matrixApplyCLM' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (i : m) (j : n) : Matrix m n ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact norm_apply_le_l2_opNorm M i j

private lemma integral_matrix_apply' {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) (i j : m) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ :=
  ((matrixApplyCLM' i j).integral_comp_comm hf).symm

private def mulLeftRightRectCLM {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix n m ℂ) (B : Matrix m n ℂ) : Matrix m m ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ A * X * B
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (‖A‖ * ‖B‖) fun X ↦ by
      change ‖A * X * B‖ ≤ (‖A‖ * ‖B‖) * ‖X‖
      refine (l2_opNorm_mul (A * X) B).trans ?_
      exact (mul_le_mul_of_nonneg_right (l2_opNorm_mul A X) (norm_nonneg B)).trans_eq (by ring)

private lemma mul_integral_mul' {α m n : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ)
    (A : Matrix n m ℂ) (B : Matrix m n ℂ) :
    A * (∫ x, f x ∂μ) * B = ∫ x, A * f x * B ∂μ :=
  ((mulLeftRightRectCLM A B).integral_comp_comm hf).symm

private def traceCLM' {m : Type*} [Fintype m] [DecidableEq m] : Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous (traceLinearMap m ℂ ℂ) (Fintype.card m) norm_trace_le_card_mul_l2_opNorm

private lemma trace_integral' {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).trace = ∫ x, (f x).trace ∂μ :=
  (traceCLM'.integral_comp_comm hf).symm

private lemma l2_opNorm_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (M : Matrix n n ℂ) : ‖M.submatrix e e‖ = ‖M‖ := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hconj : toEuclideanCLM (n := m) (𝕜 := ℂ) (M.submatrix e e) =
      (U.symm.toContinuousLinearEquiv : _ →L[ℂ] _).comp
        ((toEuclideanCLM (n := n) (𝕜 := ℂ) M).comp (U.toContinuousLinearEquiv : _ →L[ℂ] _)) := by
    ext v i
    simp only [ContinuousLinearMap.comp_apply, U, LinearIsometryEquiv.piLpCongrLeft_symm,
      ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, submatrix_apply]
    change ∑ j : m, M (e i) (e j) * v.ofLp j = ∑ y : n, M (e i) y * v.ofLp (e.symm y)
    simpa using Equiv.sum_comp e fun y ↦ M (e i) y * v.ofLp (e.symm y)
  rw [← l2_opNorm_toEuclideanCLM, ← l2_opNorm_toEuclideanCLM, hconj,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

section MeasureDesigns

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- First-order twirl of `O : Matrix d d ℂ` against a Borel measure `μ` on
`Matrix.unitaryGroup d ℂ`. -/
def measureTwirl (μ : Measure (Matrix.unitaryGroup d ℂ)) (O : Matrix d d ℂ) : Matrix d d ℂ :=
  ∫ U : Matrix.unitaryGroup d ℂ, (U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ ∂μ

/-- Definitional expansion of `Matrix.measureTwirl`. -/
theorem measureTwirl_def (μ : Measure (Matrix.unitaryGroup d ℂ)) (O : Matrix d d ℂ) :
    measureTwirl μ O =
      ∫ U : Matrix.unitaryGroup d ℂ, (U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ ∂μ := by rfl

/-- `k`-fold tensor twirl of `O : Matrix (Fin k → d) (Fin k → d) ℂ` against a Borel measure `μ` on
`Matrix.unitaryGroup d ℂ`. -/
def measureTensorTwirl (μ : Measure (Matrix.unitaryGroup d ℂ)) (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  ∫ U : Matrix.unitaryGroup d ℂ,
    piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
      (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ ∂μ

/-- Definitional expansion of `Matrix.measureTensorTwirl`. -/
theorem measureTensorTwirl_def (μ : Measure (Matrix.unitaryGroup d ℂ)) (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    measureTensorTwirl μ k O =
      ∫ U : Matrix.unitaryGroup d ℂ,
        piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
          (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ ∂μ := by rfl

/-- First-order measure twirl against `TauCeti.haarProb` agrees with `Matrix.haarTwirl`. -/
@[simp, grind =] theorem measureTwirl_haarProb (O : Matrix d d ℂ) :
    measureTwirl (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) O = haarTwirl O := by
  rw [measureTwirl_def, haarTwirl_def]

/-- `k`-fold measure tensor twirl against `TauCeti.haarProb` agrees with
`Matrix.haarTensorTwirl`. -/
@[simp, grind =]
theorem measureTensorTwirl_haarProb (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    measureTensorTwirl (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) k O = haarTensorTwirl k O := by
  rw [measureTensorTwirl_def, haarTensorTwirl_def]

/-- Unitary conjugation `U ↦ U * O * Uᴴ` is Bochner-integrable against any finite Borel measure on
`Matrix.unitaryGroup d ℂ`. -/
theorem integrable_unitaryGroup_conj_measure (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ] (O : Matrix d d ℂ) :
    Integrable (fun U : Matrix.unitaryGroup d ℂ ↦
      (U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ) μ :=
  (continuous_unitaryGroup_conj O).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- `k`-fold unitary Kronecker conjugation is Bochner-integrable against any finite Borel measure on
`Matrix.unitaryGroup d ℂ`. -/
theorem integrable_unitaryGroup_piKronecker_conj_measure (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ] (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup d ℂ ↦
      piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
        (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) μ :=
  (continuous_unitaryGroup_piKronecker_conj k O).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- First-order twirling against any probability measure on `Matrix.unitaryGroup d ℂ` preserves
trace. -/
@[simp] theorem trace_measureTwirl (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ]
    (O : Matrix d d ℂ) : (measureTwirl μ O).trace = O.trace := by
  rw [measureTwirl_def, trace_integral' (integrable_unitaryGroup_conj_measure μ O)]
  have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
      ((U : Matrix d d ℂ) * O * (U : Matrix d d ℂ)ᴴ).trace) = fun _ ↦ O.trace := by
    funext U
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem U.property, Matrix.one_mul]
  rw [hfun, integral_const, probReal_univ, one_smul]

/-- `k`-fold tensor twirling against any probability measure on `Matrix.unitaryGroup d ℂ` preserves
trace. -/
@[simp] theorem trace_measureTensorTwirl (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ] (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    (measureTensorTwirl μ k O).trace = O.trace := by
  rw [measureTensorTwirl_def,
    trace_integral' (integrable_unitaryGroup_piKronecker_conj_measure μ k O)]
  have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
      (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
        (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ).trace) = fun _ ↦ O.trace := by
    funext U
    have hU : (U : Matrix d d ℂ)ᴴ * (U : Matrix d d ℂ) = 1 := by
      rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem U.property
    refine trace_conj_of_conjTranspose_mul_self ?_ O
    rw [piKronecker_conjTranspose, piKronecker_mul]; simp [hU]
  rw [hfun, integral_const, probReal_univ, one_smul]

/-- `k`-fold Haar twirling preserves matrix trace. -/
@[simp] theorem trace_haarTensorTwirl (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    (haarTensorTwirl k O).trace = O.trace := by
  rw [← measureTensorTwirl_haarProb, trace_measureTensorTwirl]

/-- A Borel measure `μ` on `Matrix.unitaryGroup d ℂ` is an *exact unitary `k`-design* if `μ` is a
probability measure whose `k`-fold tensor twirl coincides with `haarTensorTwirl k`. -/
def IsMeasureUnitaryDesign (k : ℕ) (μ : Measure (Matrix.unitaryGroup d ℂ)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ O : Matrix (Fin k → d) (Fin k → d) ℂ, measureTensorTwirl μ k O = haarTensorTwirl k O

/-- Definitional expansion of `Matrix.IsMeasureUnitaryDesign`. -/
theorem isMeasureUnitaryDesign_def (k : ℕ) (μ : Measure (Matrix.unitaryGroup d ℂ)) :
    IsMeasureUnitaryDesign k μ ↔ IsProbabilityMeasure μ ∧
      ∀ O : Matrix (Fin k → d) (Fin k → d) ℂ, measureTensorTwirl μ k O = haarTensorTwirl k O := by
  rfl

/-- Normalized Haar probability measure is an exact unitary `k`-design for every `k : ℕ`. -/
@[simp] theorem isMeasureUnitaryDesign_haarProb (k : ℕ) :
    IsMeasureUnitaryDesign k (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
  ⟨inferInstance, fun O ↦ measureTensorTwirl_haarProb k O⟩

/-- A Borel measure `μ` on `Matrix.unitaryGroup d ℂ` is an *`ε`-approximate unitary `k`-design*
(in Euclidean `ℓ²` operator norm) if `μ` is a probability measure, `0 ≤ ε`, and
`‖measureTensorTwirl μ k O - haarTensorTwirl k O‖ ≤ ε * ‖O‖` for all `O`. -/
def IsApproxUnitaryDesign (k : ℕ) (ε : ℝ) (μ : Measure (Matrix.unitaryGroup d ℂ)) : Prop :=
  IsProbabilityMeasure μ ∧ 0 ≤ ε ∧
    ∀ O : Matrix (Fin k → d) (Fin k → d) ℂ,
      ‖measureTensorTwirl μ k O - haarTensorTwirl k O‖ ≤ ε * ‖O‖

/-- Definitional expansion of `Matrix.IsApproxUnitaryDesign`. -/
theorem isApproxUnitaryDesign_def (k : ℕ) (ε : ℝ) (μ : Measure (Matrix.unitaryGroup d ℂ)) :
    IsApproxUnitaryDesign k ε μ ↔ IsProbabilityMeasure μ ∧ 0 ≤ ε ∧
      ∀ O : Matrix (Fin k → d) (Fin k → d) ℂ,
        ‖measureTensorTwirl μ k O - haarTensorTwirl k O‖ ≤ ε * ‖O‖ := by rfl

/-- An `ε`-approximate unitary `k`-design at `ε = 0` is equivalent to an exact unitary
`k`-design. -/
@[simp, grind =] theorem isApproxUnitaryDesign_zero_iff {k : ℕ}
    {μ : Measure (Matrix.unitaryGroup d ℂ)} :
    IsApproxUnitaryDesign k 0 μ ↔ IsMeasureUnitaryDesign k μ := by
  rw [isApproxUnitaryDesign_def, isMeasureUnitaryDesign_def]
  refine ⟨fun ⟨hp, _, h⟩ ↦ ⟨hp, fun O ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h O))⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, le_rfl, fun O ↦ by simp [h O]⟩⟩

/-- Every exact unitary `k`-design is an `ε`-approximate unitary `k`-design for any `0 ≤ ε`. -/
theorem IsMeasureUnitaryDesign.isApproxUnitaryDesign {k : ℕ}
    {μ : Measure (Matrix.unitaryGroup d ℂ)} (hμ : IsMeasureUnitaryDesign k μ) {ε : ℝ}
    (hε : 0 ≤ ε) : IsApproxUnitaryDesign k ε μ :=
  ⟨hμ.1, hε, fun O ↦ by rw [hμ.2 O, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg O)⟩

/-- Monotonicity of `IsApproxUnitaryDesign k ε μ` in the error parameter `ε`. -/
theorem IsApproxUnitaryDesign.mono {k : ℕ} {ε₁ ε₂ : ℝ}
    {μ : Measure (Matrix.unitaryGroup d ℂ)} (h : IsApproxUnitaryDesign k ε₁ μ) (hle : ε₁ ≤ ε₂) :
    IsApproxUnitaryDesign k ε₂ μ :=
  ⟨h.1, h.2.1.trans hle, fun O ↦ (h.2.2 O).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg O))⟩

private lemma measureTensorTwirl_one_eq_submatrix (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ] (O : Matrix (Fin 1 → d) (Fin 1 → d) ℂ) :
    measureTensorTwirl μ 1 O =
      (measureTwirl μ (O.submatrix (Equiv.funUnique (Fin 1) d).symm
        (Equiv.funUnique (Fin 1) d).symm)).submatrix
          (Equiv.funUnique (Fin 1) d) (Equiv.funUnique (Fin 1) d) := by
  let e := Equiv.funUnique (Fin 1) d
  rw [measureTensorTwirl_def, measureTwirl_def]; ext σ τ
  rw [integral_matrix_apply' (integrable_unitaryGroup_piKronecker_conj_measure μ 1 O) σ τ,
    submatrix_apply,
    integral_matrix_apply' (integrable_unitaryGroup_conj_measure μ (O.submatrix e.symm e.symm))
      (e σ) (e τ)]
  congr 1; funext U
  have hpi : piKronecker (fun _ : Fin 1 ↦ (U : Matrix d d ℂ)) =
      (U : Matrix d d ℂ).submatrix e e := by ext x y; simp [piKronecker_apply, e, Equiv.funUnique]
  have hct : ((U : Matrix d d ℂ).submatrix e e)ᴴ = (U : Matrix d d ℂ)ᴴ.submatrix e e := rfl
  have hO : O = (O.submatrix e.symm e.symm).submatrix e e := by ext x y; simp
  rw [hpi, hct]; conv_lhs => rw [hO]
  rw [submatrix_mul_equiv _ _ _ e, submatrix_mul_equiv _ _ _ e, submatrix_apply]

/-- Equivalence between `IsMeasureUnitaryDesign 1 μ` and direct first-order twirling equality
`measureTwirl μ O = haarTwirl O` on `Matrix d d ℂ`. -/
theorem isMeasureUnitaryDesign_one_iff {μ : Measure (Matrix.unitaryGroup d ℂ)} :
    IsMeasureUnitaryDesign 1 μ ↔
      IsProbabilityMeasure μ ∧ ∀ O : Matrix d d ℂ, measureTwirl μ O = haarTwirl O := by
  let e := Equiv.funUnique (Fin 1) d
  refine ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun O₀ ↦ ?_⟩, fun ⟨hp, h⟩ ↦ ⟨hp, fun O ↦ ?_⟩⟩
  · have := hp; have h1 := h (O₀.submatrix e e)
    rw [measureTensorTwirl_one_eq_submatrix, ← measureTensorTwirl_haarProb,
      measureTensorTwirl_one_eq_submatrix, measureTwirl_haarProb] at h1
    have hsub : (O₀.submatrix e e).submatrix e.symm e.symm = O₀ := by ext i j; simp
    rw [hsub] at h1; exact submatrix_injective e.surjective e.surjective h1
  · have := hp
    rw [measureTensorTwirl_one_eq_submatrix, ← measureTensorTwirl_haarProb,
      measureTensorTwirl_one_eq_submatrix, measureTwirl_haarProb, h]

/-- For any exact `1`-design measure `μ`, `measureTwirl μ O = haarTwirl O`. -/
theorem IsMeasureUnitaryDesign.measureTwirl_eq {μ : Measure (Matrix.unitaryGroup d ℂ)}
    (hμ : IsMeasureUnitaryDesign 1 μ) (O : Matrix d d ℂ) :
    measureTwirl μ O = haarTwirl O :=
  (isMeasureUnitaryDesign_one_iff.mp hμ).2 O

/-- Direct `Matrix d d ℂ` operator-norm error bound for an `ε`-approximate unitary `1`-design. -/
theorem IsApproxUnitaryDesign.norm_measureTwirl_sub_haarTwirl_le {ε : ℝ}
    {μ : Measure (Matrix.unitaryGroup d ℂ)} (hμ : IsApproxUnitaryDesign 1 ε μ)
    (O : Matrix d d ℂ) : ‖measureTwirl μ O - haarTwirl O‖ ≤ ε * ‖O‖ := by
  have := hμ.1; let e := Equiv.funUnique (Fin 1) d
  have hsub : (measureTwirl μ O - haarTwirl O).submatrix e e =
      measureTensorTwirl μ 1 (O.submatrix e e) - haarTensorTwirl 1 (O.submatrix e e) := by
    have hOO : (O.submatrix e e).submatrix e.symm e.symm = O := by ext i j; simp
    rw [measureTensorTwirl_one_eq_submatrix, ← measureTensorTwirl_haarProb,
      measureTensorTwirl_one_eq_submatrix, measureTwirl_haarProb, hOO]
    ext σ τ; simp [e]
  rw [← l2_opNorm_submatrix_equiv e (measureTwirl μ O - haarTwirl O), hsub,
    ← l2_opNorm_submatrix_equiv e O]
  exact hμ.2.2 (O.submatrix e e)

private lemma l2_opNorm_piKronecker_one_right_le (O : Matrix d d ℂ) :
    ‖piKronecker ![O, (1 : Matrix d d ℂ)]‖ ≤ ‖O‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg O) fun w ↦ ?_
  have hsq : ‖toEuclideanCLM (n := Fin 2 → d) (𝕜 := ℂ) (piKronecker ![O, 1]) w‖ ^ 2 ≤
      (‖O‖ * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
      ← (finTwoProdEquiv d).symm.sum_comp, ← (finTwoProdEquiv d).symm.sum_comp]
    simp only [finTwoProdEquiv_symm_apply, Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    nth_rw 2 [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    let wc : EuclideanSpace ℂ d := WithLp.toLp 2 fun b ↦ w.ofLp ![b, c]
    have hrow (a : d) :
        (toEuclideanCLM (n := Fin 2 → d) (𝕜 := ℂ) (piKronecker ![O, 1]) w).ofLp ![a, c] =
          (toEuclideanCLM (n := d) (𝕜 := ℂ) O wc).ofLp a := by
      simp only [ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, piKronecker_apply,
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
      rw [← (finTwoProdEquiv d).symm.sum_comp]; simp [Fintype.sum_prod_type, wc]
    simp_rw [hrow]
    have hbound := (toEuclideanCLM (n := d) (𝕜 := ℂ) O).le_opNorm wc
    rw [l2_opNorm_toEuclideanCLM] at hbound
    simpa only [EuclideanSpace.norm_sq_eq, mul_pow, Finset.mul_sum, wc] using
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
  nlinarith [norm_nonneg (toEuclideanCLM (n := Fin 2 → d) (𝕜 := ℂ) (piKronecker ![O, 1]) w),
    mul_nonneg (norm_nonneg O) (norm_nonneg w)]

/-- **Order lowering (`2 → 1`) for approximate unitary designs:** on a nonempty index set `d`,
every `ε`-approximate unitary `2`-design is an `ε`-approximate unitary `1`-design. -/
theorem IsApproxUnitaryDesign.one_of_two [Nonempty d] {ε : ℝ}
    {μ : Measure (Matrix.unitaryGroup d ℂ)} (hμ : IsApproxUnitaryDesign 2 ε μ) :
    IsApproxUnitaryDesign 1 ε μ := by
  have := hμ.1; obtain ⟨x₀⟩ := ‹Nonempty d›
  let ι : d → (Fin 2 → d) := fun i ↦ ![i, x₀]
  let E : Matrix d (Fin 2 → d) ℂ := Matrix.of fun i σ ↦ if ι i = σ then 1 else 0
  have hι : Function.Injective ι := fun a b h ↦ congrFun h 0
  have hEE : E * Eᴴ = 1 := by
    ext i j; simp [E, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, hι.eq_iff]
  have hEnorm : ‖Eᴴ‖ ≤ 1 := by
    have hsq : ‖Eᴴ‖ * ‖Eᴴ‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_conjTranspose, hEE]
      exact l2_opNorm_one_le
    nlinarith [norm_nonneg Eᴴ]
  have hEnorm' : ‖E‖ ≤ 1 := by rwa [← l2_opNorm_conjTranspose]
  have hE_proj (M : Matrix d d ℂ) : E * piKronecker ![M, (1 : Matrix d d ℂ)] * Eᴴ = M := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (ι j)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (ι i)]
      · simp [E, ι, piKronecker_apply, Fin.prod_univ_two]
      · intro σ _ hne; simp [E, Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro σ _ hne; simp [E, conjTranspose_apply, Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have htwirl (ν : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure ν] (M : Matrix d d ℂ) :
      E * measureTensorTwirl ν 2 (piKronecker ![M, (1 : Matrix d d ℂ)]) * Eᴴ =
        measureTwirl ν M := by
    rw [measureTensorTwirl_def, measureTwirl_def,
      mul_integral_mul' (integrable_unitaryGroup_piKronecker_conj_measure ν 2 _) E Eᴴ]
    congr 1; funext U
    have hconj : piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) *
        piKronecker ![M, (1 : Matrix d d ℂ)] *
        (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ =
        piKronecker ![(U : Matrix d d ℂ) * M * (U : Matrix d d ℂ)ᴴ, (1 : Matrix d d ℂ)] := by
      rw [piKronecker_conjTranspose, piKronecker_mul, piKronecker_mul]
      congr 1; funext r; fin_cases r
      · rfl
      · change (U : Matrix d d ℂ) * 1 * (U : Matrix d d ℂ)ᴴ = 1
        rw [Matrix.mul_one, ← star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem U.property
    rw [hconj, hE_proj]
  refine ⟨hμ.1, hμ.2.1, fun O ↦ ?_⟩
  let e := Equiv.funUnique (Fin 1) d
  let O₀ : Matrix d d ℂ := O.submatrix e.symm e.symm
  have hsub : measureTensorTwirl μ 1 O - haarTensorTwirl 1 O =
      (measureTwirl μ O₀ - haarTwirl O₀).submatrix e e := by
    rw [measureTensorTwirl_one_eq_submatrix, ← measureTensorTwirl_haarProb,
      measureTensorTwirl_one_eq_submatrix, measureTwirl_haarProb]
    ext σ τ; simp [O₀, e]
  have hdiff : measureTwirl μ O₀ - haarTwirl O₀ =
      E * (measureTensorTwirl μ 2 (piKronecker ![O₀, 1]) -
        haarTensorTwirl 2 (piKronecker ![O₀, 1])) * Eᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, htwirl μ O₀, ← measureTensorTwirl_haarProb, htwirl _ O₀,
      measureTwirl_haarProb]
  rw [hsub, l2_opNorm_submatrix_equiv, hdiff]
  let Δ := measureTensorTwirl μ 2 (piKronecker ![O₀, 1]) - haarTensorTwirl 2 (piKronecker ![O₀, 1])
  calc
    ‖E * Δ * Eᴴ‖ ≤ ‖E‖ * ‖Δ‖ * ‖Eᴴ‖ :=
      (l2_opNorm_mul _ Eᴴ).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul E _) (norm_nonneg Eᴴ))
    _ ≤ 1 * (ε * ‖piKronecker ![O₀, (1 : Matrix d d ℂ)]‖) * 1 :=
      mul_le_mul (mul_le_mul hEnorm' (hμ.2.2 _) (norm_nonneg Δ) zero_le_one) hEnorm
        (norm_nonneg Eᴴ) (mul_nonneg zero_le_one (mul_nonneg hμ.2.1 (norm_nonneg _)))
    _ ≤ ε * ‖O₀‖ := by
      rw [one_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (l2_opNorm_piKronecker_one_right_le O₀) hμ.2.1
    _ = ε * ‖O‖ := by rw [l2_opNorm_submatrix_equiv e.symm O]

/-- **Order lowering (`2 → 1`) for exact unitary designs:** on a nonempty index set `d`, every
exact unitary `2`-design measure is an exact unitary `1`-design measure. -/
theorem IsMeasureUnitaryDesign.one_of_two [Nonempty d] {μ : Measure (Matrix.unitaryGroup d ℂ)}
    (hμ : IsMeasureUnitaryDesign 2 μ) : IsMeasureUnitaryDesign 1 μ := by
  rw [← isApproxUnitaryDesign_zero_iff] at hμ ⊢; exact hμ.one_of_two

end MeasureDesigns

/-! ### 3. Two-copy Schur–Weyl unitary commutant and Weingarten second-moment formulas -/

private lemma vecMulVec_star_mul_self {m : Type*} [Fintype m] (v : m → ℂ) :
    vecMulVec v (star v) * vecMulVec v (star v) = (star v ⬝ᵥ v) • vecMulVec v (star v) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, dotProduct,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma piKronecker_two_diagonal {d : Type*} [DecidableEq d] (v : d → ℂ) :
    piKronecker (fun _ : Fin 2 ↦ diagonal v) =
      diagonal (fun σ : Fin 2 → d ↦ v (σ 0) * v (σ 1)) := by
  ext σ τ; simp only [piKronecker_apply, Fin.prod_univ_two]
  by_cases h : σ = τ
  · subst h; simp
  · have h01 : ¬ (σ 0 = τ 0 ∧ σ 1 = τ 1) := fun ⟨h0, h1⟩ ↦
      h <| funext fun i ↦ by fin_cases i <;> assumption
    rw [diagonal_apply_ne _ h]
    by_cases h0 : σ 0 = τ 0
    · simp [diagonal_apply_ne _ (fun h1 ↦ h01 ⟨h0, h1⟩)]
    · simp [diagonal_apply_ne _ h0]

section SecondMomentHaar

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- For every `k : ℕ` and `O : Matrix (Fin k → d) (Fin k → d) ℂ`, `haarTensorTwirl k O` commutes
with the `k`-fold Kronecker power of every `V : Matrix.unitaryGroup d ℂ`. -/
theorem commute_haarTensorTwirl_unitary (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ)
    (V : Matrix.unitaryGroup d ℂ) :
    haarTensorTwirl k O * piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ)) =
      piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ)) * haarTensorTwirl k O := by
  let VK := piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ))
  have hVK : VKᴴ * VK = 1 := by
    simp only [VK, piKronecker_conjTranspose, piKronecker_mul]
    have hV' : (V : Matrix d d ℂ)ᴴ * (V : Matrix d d ℂ) = 1 := by
      rw [← star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem V.property
    simp [hV']
  calc
    haarTensorTwirl k O * VK = (VK * haarTensorTwirl k O * VKᴴ) * VK := by
      rw [unitary_piKronecker_conj_haarTensorTwirl k O V]
    _ = VK * haarTensorTwirl k O * (VKᴴ * VK) := by simp only [Matrix.mul_assoc]
    _ = VK * haarTensorTwirl k O := by rw [hVK, Matrix.mul_one]

/-- Right multiplication by `swapTensor d` commutes with `haarTensorTwirl 2`. -/
theorem haarTensorTwirl_two_mul_swapTensor (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    haarTensorTwirl 2 O * swapTensor d = haarTensorTwirl 2 (O * swapTensor d) := by
  have hm := mul_integral_mul' (integrable_unitaryGroup_piKronecker_conj 2 O)
    (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) (swapTensor d)
  rw [Matrix.one_mul] at hm; rw [haarTensorTwirl_def, haarTensorTwirl_def, hm]
  congr 1; funext U
  simp only [Matrix.one_mul, Matrix.mul_assoc, piKronecker_conjTranspose,
    (commute_piKronecker_swapTensor (U : Matrix d d ℂ)ᴴ).eq]

private lemma phaseDiag_mem_unitaryGroup (r : d) :
    (diagonal fun x : d ↦ if x = r then Complex.I else 1) ∈ Matrix.unitaryGroup d ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hct : (diagonal fun x : d ↦ if x = r then Complex.I else 1)ᴴ =
      diagonal fun x : d ↦ if x = r then -Complex.I else 1 := by
    ext a b; by_cases hab : a = b
    · subst hab; by_cases har : a = r <;> simp [har]
    · simp [diagonal_apply_ne _ hab, diagonal_apply_ne _ (Ne.symm hab)]
  rw [hct, diagonal_mul_diagonal]
  ext a b; by_cases hab : a = b
  · subst hab; by_cases har : a = r <;> simp [har]
  · simp [diagonal_apply_ne _ hab, one_apply_ne hab]

private lemma householderTwo_mem_unitaryGroup {a₀ b₀ : d} (hab : a₀ ≠ b₀) :
    let v : d → ℂ := fun x ↦ if x = a₀ then 1 else if x = b₀ then 2 else 0
    ((1 : Matrix d d ℂ) - (2 / 5 : ℂ) • vecMulVec v (star v)) ∈ Matrix.unitaryGroup d ℂ := by
  intro v
  have hv : star v ⬝ᵥ v = 5 := by
    have hsub : ∑ x : d, star (v x) * v x = ∑ x ∈ ({a₀, b₀} : Finset d), star (v x) * v x := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; simp [v, hx.1, hx.2]
    change ∑ x : d, star (v x) * v x = 5; rw [hsub, Finset.sum_pair hab]
    simp only [v, ↓reduceIte, hab.symm, star_one, star_ofNat]; norm_num
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hv_herm : (vecMulVec v (star v))ᴴ = vecMulVec v (star v) := by
    ext i j; simp [vecMulVec_apply, mul_comm]
  have hct : ((1 : Matrix d d ℂ) - (2 / 5 : ℂ) • vecMulVec v (star v))ᴴ =
      (1 : Matrix d d ℂ) - (2 / 5 : ℂ) • vecMulVec v (star v) := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hv_herm]; congr 1; norm_num
  rw [hct]
  simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    vecMulVec_star_mul_self, hv, smul_smul]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring

private lemma supp_of_commute_phase {M : Matrix (Fin 2 → d) (Fin 2 → d) ℂ}
    (hM : ∀ U : Matrix.unitaryGroup d ℂ,
      piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * M =
        M * piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))
    (σ τ : Fin 2 → d) (hnot : ¬ (σ = τ ∨ (σ 0 = τ 1 ∧ σ 1 = τ 0))) : M σ τ = 0 := by
  by_contra hne
  have hphase : ∀ r : d,
      (if σ 0 = r then Complex.I else 1) * (if σ 1 = r then Complex.I else 1) =
        (if τ 0 = r then Complex.I else 1) * (if τ 1 = r then Complex.I else 1) := fun r ↦ by
    let Ur : Matrix.unitaryGroup d ℂ := ⟨_, phaseDiag_mem_unitaryGroup r⟩
    have hUr := congrArg (fun X ↦ X σ τ) (hM Ur)
    simp only [Ur, piKronecker_two_diagonal, diagonal_mul, mul_diagonal] at hUr
    exact mul_right_cancel₀ hne (by simpa [mul_comm] using hUr)
  have hI1 : (Complex.I : ℂ) ≠ 1 := fun h ↦ by simpa using congrArg Complex.re h
  have hIm1 : (Complex.I : ℂ) ≠ -1 := fun h ↦ by simpa using congrArg Complex.re h
  have hm11 : (-1 : ℂ) ≠ 1 := by norm_num
  by_cases hσ : σ 1 = σ 0
  · have hr := hphase (σ 0); simp only [hσ, ↓reduceIte, Complex.I_mul_I] at hr
    have hτ : τ 0 = σ 0 ∧ τ 1 = σ 0 := by
      by_cases h0 : τ 0 = σ 0 <;> by_cases h1 : τ 1 = σ 0
      · exact ⟨h0, h1⟩
      · simp only [h0, h1, ↓reduceIte, mul_one] at hr; exact (hIm1 hr.symm).elim
      · simp only [h0, h1, ↓reduceIte, one_mul] at hr; exact (hIm1 hr.symm).elim
      · simp only [h0, h1, ↓reduceIte, mul_one] at hr; exact (hm11 hr).elim
    exact hnot (Or.inr ⟨hτ.2.symm, hσ.trans hτ.1.symm⟩)
  · have hr0 := hphase (σ 0); have hr1 := hphase (σ 1)
    simp only [↓reduceIte, hσ, Ne.symm hσ, mul_one, one_mul] at hr0 hr1
    have hτ0 : (τ 0 = σ 0 ∧ τ 1 ≠ σ 0) ∨ (τ 0 ≠ σ 0 ∧ τ 1 = σ 0) := by
      by_cases h0 : τ 0 = σ 0 <;> by_cases h1 : τ 1 = σ 0
      · simp only [h0, h1, ↓reduceIte, Complex.I_mul_I] at hr0; exact (hIm1 hr0).elim
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
      · simp only [h0, h1, ↓reduceIte, mul_one] at hr0; exact (hI1 hr0).elim
    have hτ1 : τ 0 = σ 1 ∨ τ 1 = σ 1 := by
      by_contra hn; push Not at hn
      simp only [hn.1, hn.2, ↓reduceIte, mul_one] at hr1; exact hI1 hr1
    rcases hτ0 with ⟨h0, _⟩ | ⟨_, h1⟩ <;> rcases hτ1 with h0' | h1'
    · exact hσ (h0'.symm.trans h0)
    · exact hnot (Or.inl <| funext fun i ↦ by fin_cases i <;> simp [h0, h1'])
    · exact hnot (Or.inr ⟨h1.symm, h0'.symm⟩)
    · exact hσ (h1'.symm.trans h1)

/-- **Two-copy Schur–Weyl unitary commutant theorem:** a matrix
`M : Matrix (Fin 2 → d) (Fin 2 → d) ℂ` commutes with `U ⊗ U` for every
`U : Matrix.unitaryGroup d ℂ` if and only if `M = α • 1 + β • swapTensor d` for some `α β : ℂ`. -/
theorem commute_forall_unitaryGroup_two_iff {M : Matrix (Fin 2 → d) (Fin 2 → d) ℂ} :
    (∀ U : Matrix.unitaryGroup d ℂ,
      piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * M =
        M * piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ))) ↔
      ∃ α β : ℂ, M = α • 1 + β • swapTensor d := by
  refine ⟨fun hM ↦ ?_, fun ⟨α, β, h⟩ U ↦ ?_⟩
  · rcases isEmpty_or_nonempty d with hd | hd
    · refine ⟨0, 0, ?_⟩; ext σ; exact (IsEmpty.false (σ 0)).elim
    by_cases hnt : Nontrivial d
    · obtain ⟨a₀, b₀, hab₀⟩ := hnt
      have hsupp := supp_of_commute_phase hM
      have hperm : ∀ (π : Equiv.Perm d) (σ τ : Fin 2 → d), M (π ∘ σ) (π ∘ τ) = M σ τ := by
        intro π σ τ
        let Uπ : Matrix.unitaryGroup d ℂ := Matrix.permutationUnitary (R := ℂ) π⁻¹
        let π₂ : Equiv.Perm (Fin 2 → d) := Equiv.arrowCongr (Equiv.refl (Fin 2)) π
        have hπ₂ : piKronecker (fun _ : Fin 2 ↦ (Uπ : Matrix d d ℂ)) =
            (Matrix.permMatrixHom (R := ℂ) π₂⁻¹ : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) := by
          ext x y
          rw [Matrix.permMatrixHom_apply, ← Matrix.coe_permutationUnitary]
          simp only [Uπ, piKronecker_apply, Fin.prod_univ_two,
            Matrix.coe_permutationUnitary_apply, inv_inv]
          have hxy : y = π₂ x ↔ y 0 = π (x 0) ∧ y 1 = π (x 1) := by
            rw [funext_iff, Fin.forall_fin_two]; rfl
          by_cases h0 : y 0 = π (x 0) <;> by_cases h1 : y 1 = π (x 1) <;> simp [hxy, h0, h1]
        have hEq := congrArg (fun X ↦ X σ (π₂ τ)) (hM Uπ)
        rw [hπ₂, Matrix.permMatrixHom_mul_apply, Matrix.mul_permMatrixHom_apply] at hEq
        simpa [π₂, Equiv.arrowCongr, Function.comp_def] using hEq
      let c₀ : ℂ := M ![a₀, a₀] ![a₀, a₀]
      let α : ℂ := M ![a₀, b₀] ![a₀, b₀]
      let β : ℂ := M ![a₀, b₀] ![b₀, a₀]
      have hdiag_eq : ∀ a : d, M ![a, a] ![a, a] = c₀ := fun a ↦ by
        have hp := hperm (Equiv.swap a₀ a) ![a₀, a₀] ![a₀, a₀]
        have hcomp : (Equiv.swap a₀ a) ∘ ![a₀, a₀] = ![a, a] := by ext i; fin_cases i <;> simp
        rwa [hcomp] at hp
      have hoff_eq : ∀ {a b : d}, a ≠ b → M ![a, b] ![a, b] = α ∧ M ![a, b] ![b, a] = β := by
        intro a b hab
        let π₁ := Equiv.swap a₀ a
        let π := π₁.trans (Equiv.swap (π₁ b₀) b)
        have hπa : π a₀ = a := by
          have hne1 : a ≠ π₁ b₀ := fun h ↦ hab₀ (π₁.injective (by simpa [π₁] using h))
          simp [π, π₁, Equiv.swap_apply_of_ne_of_ne hne1 hab]
        have hπb : π b₀ = b := by simp [π]
        have hc1 : π ∘ ![a₀, b₀] = ![a, b] := by ext i; fin_cases i <;> simp [hπa, hπb]
        have hc2 : π ∘ ![b₀, a₀] = ![b, a] := by ext i; fin_cases i <;> simp [hπa, hπb]
        exact ⟨by simpa [hc1] using hperm π ![a₀, b₀] ![a₀, b₀],
          by simpa [hc1, hc2] using hperm π ![a₀, b₀] ![b₀, a₀]⟩
      have hc₀ : c₀ = α + β := by
        let v : d → ℂ := fun x ↦ if x = a₀ then 1 else if x = b₀ then 2 else 0
        let H : Matrix d d ℂ := 1 - (2 / 5 : ℂ) • vecMulVec v (star v)
        let UH : Matrix.unitaryGroup d ℂ := ⟨H, householderTwo_mem_unitaryGroup hab₀⟩
        have hUH := congrArg (fun X ↦ X ![a₀, a₀] ![a₀, b₀]) (hM UH)
        have hHaa : H a₀ a₀ = 3 / 5 := by
          simp only [H, v, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, vecMulVec_apply,
            Pi.star_apply, ↓reduceIte, star_one, smul_eq_mul]; norm_num
        have hHab : H a₀ b₀ = -4 / 5 := by
          simp only [H, v, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, vecMulVec_apply,
            Pi.star_apply, ↓reduceIte, hab₀, hab₀.symm, star_ofNat, smul_eq_mul]; norm_num
        have hpair_ne : (![a₀, b₀] : Fin 2 → d) ≠ ![b₀, a₀] := fun h ↦ hab₀ (congrFun h 0)
        have hlhs : (piKronecker (fun _ : Fin 2 ↦ H) * M) ![a₀, a₀] ![a₀, b₀] =
            (-12 / 25 : ℂ) * (α + β) := by
          rw [Matrix.mul_apply]
          have hsub : ∑ ρ : Fin 2 → d,
              piKronecker (fun _ : Fin 2 ↦ H) ![a₀, a₀] ρ * M ρ ![a₀, b₀] =
              ∑ ρ ∈ ({![a₀, b₀], ![b₀, a₀]} : Finset (Fin 2 → d)),
                piKronecker (fun _ : Fin 2 ↦ H) ![a₀, a₀] ρ * M ρ ![a₀, b₀] := by
            refine (Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ ↦ ?_).symm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hρ
            rw [hsupp ρ ![a₀, b₀] (fun h ↦ h.elim (fun h1 ↦ hρ.1 h1)
              (fun ⟨h0, h1⟩ ↦ hρ.2 (funext fun i ↦ by fin_cases i <;> simp [h0, h1]))), mul_zero]
          rw [hsub, Finset.sum_pair hpair_ne]
          simp only [piKronecker_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, hHaa, hHab, (hoff_eq hab₀.symm).2]
          change ((3 / 5 : ℂ) * (-4 / 5)) * α + ((-4 / 5 : ℂ) * (3 / 5)) * β = _; ring
        have hrhs : (M * piKronecker (fun _ : Fin 2 ↦ H)) ![a₀, a₀] ![a₀, b₀] =
            (-12 / 25 : ℂ) * c₀ := by
          rw [Matrix.mul_apply, Finset.sum_eq_single ![a₀, a₀]]
          · simp only [piKronecker_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, hHaa, hHab]
            change c₀ * ((3 / 5 : ℂ) * (-4 / 5)) = _; ring
          · intro ρ _ hne
            rw [hsupp ![a₀, a₀] ρ (fun h ↦ hne (h.elim Eq.symm
              (fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> simp [h0.symm, h1.symm]))),
              zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
        change (piKronecker (fun _ : Fin 2 ↦ H) * M) ![a₀, a₀] ![a₀, b₀] =
          (M * piKronecker (fun _ : Fin 2 ↦ H)) ![a₀, a₀] ![a₀, b₀] at hUH
        rw [hlhs, hrhs] at hUH; linear_combination (25 / 12 : ℂ) * hUH
      refine ⟨α, β, ?_⟩; ext σ τ
      have hσ_eta : σ = ![σ 0, σ 1] := by ext i; fin_cases i <;> rfl
      have hτ_eta : τ = ![τ 0, τ 1] := by ext i; fin_cases i <;> rfl
      by_cases hst : σ = τ
      · subst hst; by_cases h01 : σ 0 = σ 1
        · conv_lhs => rw [hσ_eta, h01, hdiag_eq (σ 1), hc₀]
          simp [swapTensor_apply, h01]
        · conv_lhs => rw [hσ_eta, (hoff_eq h01).1]
          simp [swapTensor_apply, h01]
      · by_cases hsw : σ 0 = τ 1 ∧ σ 1 = τ 0
        · have h01 : σ 0 ≠ σ 1 := fun h01 ↦ hst <| by rw [hσ_eta, hτ_eta, ← hsw.1, ← hsw.2, h01]
          have hτ_sw : τ = ![σ 1, σ 0] := by rw [hτ_eta, ← hsw.1, ← hsw.2]
          conv_lhs => rw [hσ_eta, hτ_sw, (hoff_eq h01).2]
          simp [hst, swapTensor_apply, hsw]
        · rw [hsupp σ τ (not_or.mpr ⟨hst, hsw⟩)]; simp [hst, swapTensor_apply, hsw]
    · have : Subsingleton d := not_nontrivial_iff_subsingleton.mp hnt
      obtain ⟨x₀⟩ := hd; refine ⟨M (fun _ ↦ x₀) (fun _ ↦ x₀), 0, ?_⟩; ext σ τ
      rw [Subsingleton.elim σ (fun _ ↦ x₀), Subsingleton.elim τ (fun _ ↦ x₀)]; simp
  · subst h
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, (commute_piKronecker_swapTensor (U : Matrix d d ℂ)).eq]

private lemma exists_haarTensorTwirl_two_eq (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    ∃ α β : ℂ, haarTensorTwirl 2 O = α • 1 + β • swapTensor d ∧
      (Fintype.card d : ℂ) ^ 2 * α + (Fintype.card d : ℂ) * β = O.trace ∧
      (Fintype.card d : ℂ) * α + (Fintype.card d : ℂ) ^ 2 * β = (O * swapTensor d).trace := by
  obtain ⟨α, β, hM⟩ := commute_forall_unitaryGroup_two_iff.mp
    fun U ↦ (commute_haarTensorTwirl_unitary 2 O U).symm
  have htr1 : (haarTensorTwirl 2 O).trace = O.trace := trace_haarTensorTwirl 2 O
  have htr2 : (haarTensorTwirl 2 O * swapTensor d).trace = (O * swapTensor d).trace := by
    rw [haarTensorTwirl_two_mul_swapTensor, trace_haarTensorTwirl]
  have hcard2 : Fintype.card (Fin 2 → d) = Fintype.card d ^ 2 := by simp
  rw [hM, trace_add, trace_smul, trace_one, hcard2, trace_smul, trace_swapTensor] at htr1
  rw [hM, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, swapTensor_mul_self,
    trace_add, trace_smul, trace_swapTensor, trace_smul, trace_one, hcard2] at htr2
  refine ⟨α, β, hM, by push_cast at htr1; linear_combination htr1,
    by push_cast at htr2; linear_combination htr2⟩

/-- **Weingarten second-moment Haar twirl formula (`|d| ≥ 2`):** expresses `haarTensorTwirl 2 O`
in the basis `{1, swapTensor d}` from `O.trace` and `(O * swapTensor d).trace`. -/
theorem haarTensorTwirl_two_eq (hd : 2 ≤ Fintype.card d)
    (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    haarTensorTwirl 2 O =
      (((Fintype.card d : ℂ) * O.trace - (O * swapTensor d).trace) /
        ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) ^ 2 - 1))) • 1 +
      (((Fintype.card d : ℂ) * (O * swapTensor d).trace - O.trace) /
        ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) ^ 2 - 1))) • swapTensor d := by
  obtain ⟨α, β, hM, htr1, htr2⟩ := exists_haarTensorTwirl_two_eq O
  set D : ℂ := (Fintype.card d : ℂ)
  have hD_real : (2 : ℝ) ≤ Fintype.card d := by exact_mod_cast hd
  have hden_real : (0 : ℝ) < (Fintype.card d : ℝ) * ((Fintype.card d : ℝ) ^ 2 - 1) := by nlinarith
  have hden : D * (D ^ 2 - 1) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [D, Complex.mul_re, Complex.sub_re, sq, Complex.natCast_re, Complex.natCast_im,
      Complex.one_re, Complex.zero_re] at hre; linarith
  have hα : α = (D * O.trace - (O * swapTensor d).trace) / (D * (D ^ 2 - 1)) := by
    rw [eq_div_iff hden]; linear_combination D * htr1 - htr2
  have hβ : β = (D * (O * swapTensor d).trace - O.trace) / (D * (D ^ 2 - 1)) := by
    rw [eq_div_iff hden]; linear_combination D * htr2 - htr1
  rw [hM, hα, hβ]

/-- Degenerate-dimension second-moment Haar twirl (`|d| ≤ 1`). -/
theorem haarTensorTwirl_two_of_card_le_one (hd : Fintype.card d ≤ 1)
    (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    haarTensorTwirl 2 O = O.trace • (1 : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) := by
  interval_cases hcard : Fintype.card d
  · have := Fintype.card_eq_zero_iff.mp hcard; ext σ; exact (IsEmpty.false (σ 0)).elim
  · obtain ⟨α, β, hM, htr1, _⟩ := exists_haarTensorTwirl_two_eq O
    have : Subsingleton d := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hswap : swapTensor d = 1 := by
      ext σ τ; rw [Subsingleton.elim σ τ]; simp [swapTensor_apply, Subsingleton.elim (τ 0) (τ 1)]
    rw [hM, hswap, ← add_smul]
    congr 1; rw [hcard] at htr1; norm_num at htr1; linear_combination htr1

/-- **Uniform symmetric second-moment Haar twirl (`|d| ≥ 1`):** if `O * swapTensor d = O` on a
nonempty index set `d`, then `haarTensorTwirl 2 O = (O.trace / (|d|(|d| + 1))) • (1 + F)`. -/
theorem haarTensorTwirl_two_of_mul_swapTensor [Nonempty d]
    {O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ} (hO : O * swapTensor d = O) :
    haarTensorTwirl 2 O =
      (O.trace / ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1))) • (1 + swapTensor d) := by
  obtain ⟨α, β, hM, htr1, htr2⟩ := exists_haarTensorTwirl_two_eq O
  rw [hO] at htr2
  have hfix : haarTensorTwirl 2 O * swapTensor d = haarTensorTwirl 2 O := by
    rw [haarTensorTwirl_two_mul_swapTensor, hO]
  have h2M : (2 : ℂ) • haarTensorTwirl 2 O = (α + β) • (1 + swapTensor d) := by
    rw [two_smul]; nth_rw 2 [← hfix]
    rw [hM, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, swapTensor_mul_self]
    simp only [smul_add, add_smul]; abel
  set D : ℂ := (Fintype.card d : ℂ)
  have hD0 : D ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hD1 : D + 1 ≠ 0 := by dsimp only [D]; exact_mod_cast Nat.succ_ne_zero (Fintype.card d)
  have hsum : (α + β) = (2 : ℂ) * (O.trace / (D * (D + 1))) := by
    rw [mul_div_assoc', eq_div_iff (mul_ne_zero hD0 hD1)]; linear_combination htr1 + htr2
  rw [hsum, ← smul_smul] at h2M
  exact smul_right_injective _ two_ne_zero h2M

/-- Any two-fold pure-state tensor power `(vecMulVec φ (star φ))^{\otimes 2}` is right-invariant
under `swapTensor d`. -/
theorem piKronecker_two_vecMulVec_mul_swapTensor (φ : d → ℂ) :
    piKronecker (fun _ : Fin 2 ↦ vecMulVec φ (star φ)) * swapTensor d =
      piKronecker (fun _ : Fin 2 ↦ vecMulVec φ (star φ)) := by
  ext σ τ; rw [mul_swapTensor_apply]
  simp only [piKronecker_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    vecMulVec_apply, Pi.star_apply]; ring

/-- **Symmetric second-moment Haar twirl of a pure state:** for any unit vector `φ : d → ℂ`
(`star φ ⬝ᵥ φ = 1`), the two-copy Haar twirl of `(vecMulVec φ (star φ))^{\otimes 2}` equals
`((|d|(|d| + 1))⁻¹) • (1 + swapTensor d)`. -/
theorem haarTensorTwirl_two_piKronecker_vecMulVec {φ : d → ℂ} (hφ : star φ ⬝ᵥ φ = 1) :
    haarTensorTwirl 2 (piKronecker (fun _ : Fin 2 ↦ vecMulVec φ (star φ))) =
      ((Fintype.card d * (Fintype.card d + 1) : ℂ)⁻¹) • (1 + swapTensor d) := by
  have : Nonempty d := by by_contra hemp; rw [not_nonempty_iff] at hemp; simp [dotProduct] at hφ
  have htr : (vecMulVec φ (star φ)).trace = 1 := by
    rw [show (vecMulVec φ (star φ)).trace = star φ ⬝ᵥ φ by
      simp [trace, dotProduct, vecMulVec_apply, mul_comm], hφ]
  rw [haarTensorTwirl_two_of_mul_swapTensor (piKronecker_two_vecMulVec_mul_swapTensor φ),
    trace_piKronecker, Fin.prod_univ_two, htr, mul_one, one_div]

end SecondMomentHaar

end Matrix
