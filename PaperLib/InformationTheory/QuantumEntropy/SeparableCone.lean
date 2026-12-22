module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumDimension
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Bipartite Separable and Maximal Tensor Cones and Local Unitary Invariance

This module constructs the closed proper cone of unnormalized bipartite separable operators and its
inner-dual maximal tensor cone (block-positive operators / entanglement witnesses) on
`Matrix.HermFrobenius (m × n)` under standard Lean axioms:

1. **Bundled Kronecker products** (`QuantumInformation.hermKronecker`): bilinear Kronecker product
   `A ⊗ₖ B` on `Matrix.HermFrobenius`, preserving identity units, Frobenius inner products, and
   positive semidefiniteness.
2. **Separable and maximal proper cones** (`QuantumInformation.sepConvexCone`,
   `QuantumInformation.sepProperCone`, `QuantumInformation.maxSepProperCone`): topological
   closedness of `sepConvexCone m n` (`isClosed_sepConvexCone`) proved via compactness of the
   product density-matrix slice and Carathéodory's theorem, cone inclusions
   `sepProperCone m n ≤ hermPsdCone (m × n) ≤ maxSepProperCone m n`, bipolar duality
   (`innerDual_maxSepProperCone`), and characterizations of `maxSepProperCone m n` by nonnegative
   pairing against all product PSD operators (`mem_maxSepProperCone_iff_forall_posSemidef`) and
   all rank-one product projectors (`mem_maxSepProperCone_iff_forall_vecMulVec`).
3. **Local unitary invariance** (`QuantumInformation.hermUnitaryConj`,
   `QuantumInformation.kroneckerUnitary`): preservation of both `sepProperCone m n` and
   `maxSepProperCone m n` under local unitary conjugation `(U ⊗ₖ V) X (U ⊗ₖ V)ᴴ`.

## Main declarations

- `QuantumInformation.hermKronecker`, `QuantumInformation.inner_hermKronecker`,
  `QuantumInformation.hermKronecker_mem_hermPsdCone`.
- `QuantumInformation.sepConvexCone`, `QuantumInformation.isClosed_sepConvexCone`,
  `QuantumInformation.sepProperCone`, `QuantumInformation.maxSepProperCone`,
  `QuantumInformation.sepProperCone_le_hermPsdCone`,
  `QuantumInformation.hermPsdCone_le_maxSepProperCone`,
  `QuantumInformation.innerDual_maxSepProperCone`,
  `QuantumInformation.mem_maxSepProperCone_iff_forall_posSemidef`,
  `QuantumInformation.mem_maxSepProperCone_iff_forall_vecMulVec`.
- `QuantumInformation.hermUnitaryConj`, `QuantumInformation.kroneckerUnitary`,
  `QuantumInformation.hermUnitaryConj_kronecker_mem_sepProperCone`,
  `QuantumInformation.hermUnitaryConj_kronecker_mem_maxSepProperCone`.

## References

* Sahil Gopalkrishna Naik, Edwin Peter Lobo, Samrat Sen, Ramkrishna Patra, Mir Alimuddin, et
  al., *Composition of multipartite quantum systems: perspective from time-like paradigm*,
  arXiv:2107.08675 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Kronecker Pointwise Topology

namespace QuantumInformation

private lemma im_trace_mul_eq_zero {p : Type*} [Fintype p] {X Y : Matrix p p ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) : (X * Y).trace.im = 0 := by
  have hconj : star (X * Y).trace = (X * Y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.eq,
      Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

private def nonnegLeftInnerCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : E) : ConvexCone ℝ E where
  carrier := {Z | 0 ≤ ⟪Z, X⟫_ℝ}
  smul_mem' c hc Z hZ := by
    dsimp only [Set.mem_ofPred_eq] at hZ ⊢
    rw [inner_smul_left]
    exact mul_nonneg hc.le hZ
  add_mem' Z₁ hZ₁ Z₂ hZ₂ := by
    dsimp only [Set.mem_ofPred_eq] at hZ₁ hZ₂ ⊢
    rw [inner_add_left]
    exact add_nonneg hZ₁ hZ₂

/-! ### 1. Bipartite Kronecker products and separable / maximal cones -/

section BipartiteCones

/-- Kronecker product `A ⊗ₖ B` bundled on `Matrix.HermFrobenius`. -/
def hermKronecker {m n : Type*} (A : Matrix.HermFrobenius m) (B : Matrix.HermFrobenius n) :
    Matrix.HermFrobenius (m × n) :=
  Matrix.HermFrobenius.ofIsHermitian (A.toMatrix ⊗ₖ B.toMatrix)
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      A.conjTranspose_toMatrix, B.conjTranspose_toMatrix])

/-- Definitional expansion of `QuantumInformation.hermKronecker`. -/
theorem hermKronecker_def {m n : Type*} (A : Matrix.HermFrobenius m)
    (B : Matrix.HermFrobenius n) :
    hermKronecker A B = Matrix.HermFrobenius.ofIsHermitian (A.toMatrix ⊗ₖ B.toMatrix)
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
        A.conjTranspose_toMatrix, B.conjTranspose_toMatrix]) := by
  rfl

/-- Underlying matrix of `QuantumInformation.hermKronecker A B`. -/
@[simp, grind =]
theorem toMatrix_hermKronecker {m n : Type*} (A : Matrix.HermFrobenius m)
    (B : Matrix.HermFrobenius n) :
    (hermKronecker A B).toMatrix = A.toMatrix ⊗ₖ B.toMatrix := by
  rfl

/-- Left additivity of `QuantumInformation.hermKronecker`. -/
theorem hermKronecker_add_left {m n : Type*}
    (A₁ A₂ : Matrix.HermFrobenius m) (B : Matrix.HermFrobenius n) :
    hermKronecker (A₁ + A₂) B = hermKronecker A₁ B + hermKronecker A₂ B := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp [Matrix.add_kronecker]

/-- Right additivity of `QuantumInformation.hermKronecker`. -/
theorem hermKronecker_add_right {m n : Type*}
    (A : Matrix.HermFrobenius m) (B₁ B₂ : Matrix.HermFrobenius n) :
    hermKronecker A (B₁ + B₂) = hermKronecker A B₁ + hermKronecker A B₂ := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp [Matrix.kronecker_add]

/-- Left real scalar compatibility of `QuantumInformation.hermKronecker`. -/
theorem hermKronecker_smul_left {m n : Type*}
    (r : ℝ) (A : Matrix.HermFrobenius m) (B : Matrix.HermFrobenius n) :
    hermKronecker (r • A) B = r • hermKronecker A B := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp [Matrix.smul_kronecker]

/-- Right real scalar compatibility of `QuantumInformation.hermKronecker`. -/
theorem hermKronecker_smul_right {m n : Type*}
    (r : ℝ) (A : Matrix.HermFrobenius m) (B : Matrix.HermFrobenius n) :
    hermKronecker A (r • B) = r • hermKronecker A B := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp [Matrix.kronecker_smul]

/-- Left zero absorption for `QuantumInformation.hermKronecker`. -/
@[simp]
theorem hermKronecker_zero_left {m n : Type*} (B : Matrix.HermFrobenius n) :
    hermKronecker (0 : Matrix.HermFrobenius m) B = 0 := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp

/-- Right zero absorption for `QuantumInformation.hermKronecker`. -/
@[simp]
theorem hermKronecker_zero_right {m n : Type*} (A : Matrix.HermFrobenius m) :
    hermKronecker A (0 : Matrix.HermFrobenius n) = 0 := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp

/-- Kronecker product of identity units equals the bipartite identity unit. -/
@[simp]
theorem hermKronecker_unit (m n : Type*) [DecidableEq m] [DecidableEq n] :
    hermKronecker (hermUnit m) (hermUnit n) = hermUnit (m × n) := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp

/-- Multiplicativity of the real Frobenius inner product under `hermKronecker`. -/
theorem inner_hermKronecker {m n : Type*} [Fintype m] [Fintype n]
    (A₁ A₂ : Matrix.HermFrobenius m) (B₁ B₂ : Matrix.HermFrobenius n) :
    ⟪hermKronecker A₁ B₁, hermKronecker A₂ B₂⟫_ℝ = ⟪A₁, A₂⟫_ℝ * ⟪B₁, B₂⟫_ℝ := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, Matrix.HermFrobenius.inner_eq_re_trace_mul,
    Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_hermKronecker, toMatrix_hermKronecker,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re,
    im_trace_mul_eq_zero A₁.isHermitian_toMatrix A₂.isHermitian_toMatrix,
    im_trace_mul_eq_zero B₁.isHermitian_toMatrix B₂.isHermitian_toMatrix, mul_zero, sub_zero]

/-- The Kronecker product of two Hermitian PSD matrices is Hermitian PSD. -/
theorem hermKronecker_mem_hermPsdCone {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix.HermFrobenius m} {B : Matrix.HermFrobenius n}
    (hA : A ∈ ProperCone.hermPsdCone m) (hB : B ∈ ProperCone.hermPsdCone n) :
    hermKronecker A B ∈ ProperCone.hermPsdCone (m × n) := by
  rw [ProperCone.mem_hermPsdCone_iff, toMatrix_hermKronecker]
  exact hA.kronecker hB

/-- The convex cone of unnormalized bipartite separable operators on `m × n`, generated by
all product operators `A ⊗ₖ B` with `A ∈ hermPsdCone m` and `B ∈ hermPsdCone n`. -/
def sepConvexCone (m n : Type*) [Fintype m] [Fintype n] :
    ConvexCone ℝ (Matrix.HermFrobenius (m × n)) :=
  ConvexCone.hull ℝ
    {X | ∃ A ∈ ProperCone.hermPsdCone m, ∃ B ∈ ProperCone.hermPsdCone n, X = hermKronecker A B}

/-- Definitional expansion of `QuantumInformation.sepConvexCone`. -/
theorem sepConvexCone_def (m n : Type*) [Fintype m] [Fintype n] :
    sepConvexCone m n = ConvexCone.hull ℝ
      {X | ∃ A ∈ ProperCone.hermPsdCone m,
        ∃ B ∈ ProperCone.hermPsdCone n, X = hermKronecker A B} := by
  rfl

/-- Every product of PSD Hermitian operators lies in `sepConvexCone m n`. -/
theorem hermKronecker_mem_sepConvexCone {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix.HermFrobenius m} {B : Matrix.HermFrobenius n}
    (hA : A ∈ ProperCone.hermPsdCone m) (hB : B ∈ ProperCone.hermPsdCone n) :
    hermKronecker A B ∈ sepConvexCone m n := by
  rw [sepConvexCone_def]
  exact ConvexCone.subset_hull ⟨A, hA, B, hB, rfl⟩

/-- The zero operator belongs to `sepConvexCone m n`. -/
theorem zero_mem_sepConvexCone (m n : Type*) [Fintype m] [Fintype n] :
    (0 : Matrix.HermFrobenius (m × n)) ∈ sepConvexCone m n := by
  rw [← hermKronecker_zero_left (0 : Matrix.HermFrobenius n)]
  exact hermKronecker_mem_sepConvexCone
    (ProperCone.hermPsdCone m).zero_mem (ProperCone.hermPsdCone n).zero_mem

private lemma continuous_hermKronecker (m n : Type*) [Fintype m] [Fintype n] :
    Continuous (fun p : Matrix.HermFrobenius m × Matrix.HermFrobenius n =>
      hermKronecker p.1 p.2) := by
  let B : Matrix.HermFrobenius m →ₗ[ℝ] Matrix.HermFrobenius n →ₗ[ℝ]
      Matrix.HermFrobenius (m × n) :=
    LinearMap.mk₂ ℝ hermKronecker hermKronecker_add_left hermKronecker_smul_left
      hermKronecker_add_right hermKronecker_smul_right
  have hB : ∀ A C, ‖B A C‖ ≤ 1 * ‖A‖ * ‖C‖ := fun A C => by
    have hsq : ‖hermKronecker A C‖ ^ 2 = (1 * ‖A‖ * ‖C‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_hermKronecker, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      ring
    exact (abs_le_of_sq_le_sq' hsq.le (by positivity)).2
  exact (B.mkContinuous₂ 1 hB).continuous₂

private lemma isClosed_nonnegSmul_of_isCompact_inner_eq_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} {K : Set E} (hK : IsCompact K) (hu : ∀ Y ∈ K, ⟪u, Y⟫_ℝ = 1) :
    IsClosed {X : E | ∃ r : ℝ, 0 ≤ r ∧ ∃ Y ∈ K, r • Y = X} := by
  refine IsSeqClosed.isClosed fun seq X hseq htend => ?_
  choose r hrY using hseq
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k => (hrY k).1
  have hY_mem : ∀ k, (hrY k).2.choose ∈ K := fun k => (hrY k).2.choose_spec.1
  have hseq_eq : ∀ k, r k • (hrY k).2.choose = seq k := fun k => (hrY k).2.choose_spec.2
  have hr_eq : ∀ k, r k = ⟪u, seq k⟫_ℝ := fun k => by
    rw [← hseq_eq k, inner_smul_right, hu _ (hY_mem k), mul_one]
  have hr_tend : Filter.Tendsto r Filter.atTop (𝓝 ⟪u, X⟫_ℝ) := by
    rw [funext hr_eq]
    exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp htend
  have hr₀ : 0 ≤ ⟪u, X⟫_ℝ := ge_of_tendsto' hr_tend hr_nonneg
  rcases hr₀.eq_or_lt with hzero | hpos
  · obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    have hnorm_le : ∀ k, ‖seq k‖ ≤ r k * C := fun k => by
      rw [← hseq_eq k, norm_smul, Real.norm_of_nonneg (hr_nonneg k)]
      exact mul_le_mul_of_nonneg_left (hC _ (hY_mem k)) (hr_nonneg k)
    have hmul_tend : Filter.Tendsto (fun k => r k * C) Filter.atTop (𝓝 0) := by
      simpa [← hzero] using hr_tend.mul_const C
    have hnorm_tend : Filter.Tendsto (fun k => ‖seq k‖) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_tend
        (Filter.Eventually.of_forall fun k => norm_nonneg _)
        (Filter.Eventually.of_forall hnorm_le)
    have hX0 : X = 0 := norm_eq_zero.mp (tendsto_nhds_unique htend.norm hnorm_tend)
    exact ⟨0, le_rfl, (hrY 0).2.choose, hY_mem 0, by simp [hX0]⟩
  · have hinv_tend : Filter.Tendsto (fun k => (r k)⁻¹ • seq k) Filter.atTop
        (𝓝 ((⟪u, X⟫_ℝ)⁻¹ • X)) :=
      (hr_tend.inv₀ hpos.ne').smul htend
    have hev : ∀ᶠ k in Filter.atTop, (r k)⁻¹ • seq k ∈ K := by
      filter_upwards [hr_tend.eventually (Ioi_mem_nhds hpos)] with k hk
      rw [← hseq_eq k, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
      exact hY_mem k
    exact ⟨⟪u, X⟫_ℝ, hpos.le, (⟪u, X⟫_ℝ)⁻¹ • X, hK.isClosed.mem_of_tendsto hinv_tend hev,
      smul_inv_smul₀ hpos.ne' X⟩

private lemma isCompact_hermDensitySet (m : Type*) [Fintype m] [DecidableEq m] :
    IsCompact {A : Matrix.HermFrobenius m |
      A ∈ ProperCone.hermPsdCone m ∧ ⟪hermUnit m, A⟫_ℝ = 1} := by
  let D : Set (Matrix.HermFrobenius m) :=
    (ProperCone.hermPsdCone m : Set (Matrix.HermFrobenius m)) ∩ {A | ⟪hermUnit m, A⟫_ℝ = 1}
  have hclosed : IsClosed D :=
    (ProperCone.hermPsdCone m).isClosed.inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have hsub : D ⊆ Metric.closedBall 0 1 := by
    intro A ⟨hA_psd, hA_tr⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change A ∈ ProperCone.hermPsdCone m at hA_psd
    change ⟪hermUnit m, A⟫_ℝ = 1 at hA_tr
    rw [ProperCone.mem_hermPsdCone_iff] at hA_psd
    rw [inner_hermUnit_left] at hA_tr
    have h1A : (1 - A.toMatrix).PosSemidef := by
      simpa [hA_tr] using posSemidef_re_trace_smul_one_sub hA_psd
    have hinner : 0 ≤ Matrix.hermTraceInner A.toMatrix (1 - A.toMatrix) :=
      hA_psd.hermTraceInner_nonneg h1A
    rw [Matrix.hermTraceInner_sub_right, Matrix.hermTraceInner_def A.toMatrix 1, Matrix.mul_one,
      hA_tr, Matrix.hermTraceInner_def A.toMatrix A.toMatrix,
      ← Matrix.HermFrobenius.inner_eq_re_trace_mul, real_inner_self_eq_norm_sq,
      sub_nonneg] at hinner
    have hsq : ‖A‖ ^ 2 ≤ 1 ^ 2 := by simpa using hinner
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  exact (isCompact_closedBall (0 : Matrix.HermFrobenius m) 1).of_isClosed_subset hclosed hsub

/-- The bipartite separable convex cone `sepConvexCone m n` is closed in
`Matrix.HermFrobenius (m × n)`. -/
theorem isClosed_sepConvexCone (m n : Type*) [Fintype m] [Fintype n] :
    IsClosed (sepConvexCone m n : Set (Matrix.HermFrobenius (m × n))) := by
  classical
  rcases isEmpty_or_nonempty m with hm | hne_m
  · have heq : (sepConvexCone m n : Set (Matrix.HermFrobenius (m × n))) = Set.univ :=
      Set.eq_univ_of_forall fun X => Subsingleton.elim X 0 ▸ zero_mem_sepConvexCone m n
    rw [heq]; exact isClosed_univ
  rcases isEmpty_or_nonempty n with hn | hne_n
  · have heq : (sepConvexCone m n : Set (Matrix.HermFrobenius (m × n))) = Set.univ :=
      Set.eq_univ_of_forall fun X => Subsingleton.elim X 0 ▸ zero_mem_sepConvexCone m n
    rw [heq]; exact isClosed_univ
  let Dm : Set (Matrix.HermFrobenius m) :=
    {A | A ∈ ProperCone.hermPsdCone m ∧ ⟪hermUnit m, A⟫_ℝ = 1}
  let Dn : Set (Matrix.HermFrobenius n) :=
    {B | B ∈ ProperCone.hermPsdCone n ∧ ⟪hermUnit n, B⟫_ℝ = 1}
  have hDm_ne : Dm.Nonempty := by
    have hc : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨(Fintype.card m : ℝ)⁻¹ • hermUnit m,
      (ProperCone.hermPsdCone m).smul_mem (hermUnit_mem_hermPsdCone m) (inv_nonneg.mpr hc.le), ?_⟩
    rw [inner_smul_right, inner_hermUnit_self, inv_mul_cancel₀ hc.ne']
  have hDn_ne : Dn.Nonempty := by
    have hc : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨(Fintype.card n : ℝ)⁻¹ • hermUnit n,
      (ProperCone.hermPsdCone n).smul_mem (hermUnit_mem_hermPsdCone n) (inv_nonneg.mpr hc.le), ?_⟩
    rw [inner_smul_right, inner_hermUnit_self, inv_mul_cancel₀ hc.ne']
  let P : Set (Matrix.HermFrobenius (m × n)) :=
    (fun p : Matrix.HermFrobenius m × Matrix.HermFrobenius n => hermKronecker p.1 p.2) ''
      (Dm ×ˢ Dn)
  have hP_comp : IsCompact P :=
    ((isCompact_hermDensitySet m).prod (isCompact_hermDensitySet n)).image
      (continuous_hermKronecker m n)
  have hP_ne : P.Nonempty := (hDm_ne.prod hDn_ne).image _
  let K : Set (Matrix.HermFrobenius (m × n)) := convexHull ℝ P
  have hK_comp : IsCompact K := hP_comp.convexHull
  have hK_unit : ∀ Y ∈ K, ⟪hermUnit (m × n), Y⟫_ℝ = 1 := by
    have hconv : Convex ℝ {Y : Matrix.HermFrobenius (m × n) | ⟪hermUnit (m × n), Y⟫_ℝ = 1} := by
      intro x hx y hy a b _ _ hab
      dsimp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [inner_add_right, inner_smul_right, inner_smul_right, hx, hy, mul_one, mul_one, hab]
    refine convexHull_min ?_ hconv
    rintro _ ⟨⟨A, B⟩, ⟨⟨_, hA⟩, ⟨_, hB⟩⟩, rfl⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [← hermKronecker_unit, inner_hermKronecker, hA, hB, mul_one]
  have hK_sub : K ⊆ sepConvexCone m n := by
    refine convexHull_min ?_ (sepConvexCone m n).convex
    rintro _ ⟨⟨A, B⟩, ⟨⟨hA, _⟩, ⟨hB, _⟩⟩, rfl⟩
    exact hermKronecker_mem_sepConvexCone hA hB
  let C_cone : ConvexCone ℝ (Matrix.HermFrobenius (m × n)) := {
    carrier := {X | ∃ r : ℝ, 0 ≤ r ∧ ∃ Y ∈ K, r • Y = X}
    smul_mem' := by
      rintro c hc _ ⟨r, hr, Y, hY, rfl⟩
      exact ⟨c * r, mul_nonneg hc.le hr, Y, hY, mul_smul c r Y⟩
    add_mem' := by
      rintro _ ⟨r₁, hr₁, Y₁, hY₁, rfl⟩ _ ⟨r₂, hr₂, Y₂, hY₂, rfl⟩
      rcases (add_nonneg hr₁ hr₂).eq_or_lt with h0 | hpos
      · have hr10 : r₁ = 0 := by linarith
        have hr20 : r₂ = 0 := by linarith
        obtain ⟨Y₀, hY₀⟩ := hP_ne
        exact ⟨0, le_rfl, Y₀, subset_convexHull ℝ P hY₀, by simp [hr10, hr20]⟩
      · refine ⟨r₁ + r₂, hpos.le,
          (r₁ / (r₁ + r₂)) • Y₁ + (r₂ / (r₁ + r₂)) • Y₂, ?_, ?_⟩
        · exact (convex_convexHull ℝ P) hY₁ hY₂ (div_nonneg hr₁ hpos.le)
            (div_nonneg hr₂ hpos.le) (by field_simp [hpos.ne'])
        · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
            mul_div_cancel₀ _ hpos.ne']
  }
  have hcone_eq : (sepConvexCone m n : Set (Matrix.HermFrobenius (m × n))) = C_cone := by
    apply Set.Subset.antisymm
    · rw [sepConvexCone_def]
      refine ConvexCone.hull_min ?_
      rintro _ ⟨A, hA, B, hB, rfl⟩
      by_cases hA0 : A = 0
      · obtain ⟨Y₀, hY₀⟩ := hP_ne
        exact ⟨0, le_rfl, Y₀, subset_convexHull ℝ P hY₀, by simp [hA0]⟩
      by_cases hB0 : B = 0
      · obtain ⟨Y₀, hY₀⟩ := hP_ne
        exact ⟨0, le_rfl, Y₀, subset_convexHull ℝ P hY₀, by simp [hB0]⟩
      have ha : 0 < ⟪hermUnit m, A⟫_ℝ := by
        rw [inner_hermUnit_left]
        exact (ProperCone.mem_hermPsdCone_iff.mp hA).re_trace_pos_of_ne_zero
          (mt Matrix.HermFrobenius.toMatrix_eq_zero_iff.mp hA0)
      have hb : 0 < ⟪hermUnit n, B⟫_ℝ := by
        rw [inner_hermUnit_left]
        exact (ProperCone.mem_hermPsdCone_iff.mp hB).re_trace_pos_of_ne_zero
          (mt Matrix.HermFrobenius.toMatrix_eq_zero_iff.mp hB0)
      have hAmem : (⟪hermUnit m, A⟫_ℝ)⁻¹ • A ∈ Dm :=
        ⟨(ProperCone.hermPsdCone m).smul_mem hA (inv_nonneg.mpr ha.le),
          by rw [inner_smul_right, inv_mul_cancel₀ ha.ne']⟩
      have hBmem : (⟪hermUnit n, B⟫_ℝ)⁻¹ • B ∈ Dn :=
        ⟨(ProperCone.hermPsdCone n).smul_mem hB (inv_nonneg.mpr hb.le),
          by rw [inner_smul_right, inv_mul_cancel₀ hb.ne']⟩
      refine ⟨⟪hermUnit m, A⟫_ℝ * ⟪hermUnit n, B⟫_ℝ, mul_nonneg ha.le hb.le,
        hermKronecker ((⟪hermUnit m, A⟫_ℝ)⁻¹ • A) ((⟪hermUnit n, B⟫_ℝ)⁻¹ • B),
        subset_convexHull ℝ P ⟨(_, _), ⟨hAmem, hBmem⟩, rfl⟩, ?_⟩
      rw [hermKronecker_smul_left, hermKronecker_smul_right, smul_smul, smul_smul]
      have hmul : ⟪hermUnit m, A⟫_ℝ * ⟪hermUnit n, B⟫_ℝ *
          (⟪hermUnit m, A⟫_ℝ)⁻¹ * (⟪hermUnit n, B⟫_ℝ)⁻¹ = 1 := by
        field_simp [ha.ne', hb.ne']
      rw [hmul, one_smul]
    · rintro _ ⟨r, hr, Y, hY, rfl⟩
      rcases hr.eq_or_lt with rfl | hpos
      · simpa using zero_mem_sepConvexCone m n
      · exact (sepConvexCone m n).smul_mem hpos (hK_sub hY)
  rw [hcone_eq]
  exact isClosed_nonnegSmul_of_isCompact_inner_eq_one hK_comp hK_unit

/-- The proper cone of unnormalized bipartite separable operators on `Matrix.HermFrobenius (m × n)`.
-/
def sepProperCone (m n : Type*) [Fintype m] [Fintype n] :
    ProperCone ℝ (Matrix.HermFrobenius (m × n)) where
  carrier := sepConvexCone m n
  add_mem' hX hY := (sepConvexCone m n).add_mem hX hY
  zero_mem' := zero_mem_sepConvexCone m n
  smul_mem' c {X} hX := by
    rcases c.val_nonneg.eq_or_lt with hc | hc
    · change (c : ℝ) • X ∈ sepConvexCone m n
      rw [← hc, zero_smul]
      exact zero_mem_sepConvexCone m n
    · exact (sepConvexCone m n).smul_mem hc hX
  isClosed' := isClosed_sepConvexCone m n

/-- Definitional expansion of `QuantumInformation.sepProperCone`. -/
theorem sepProperCone_def (m n : Type*) [Fintype m] [Fintype n] :
    (sepProperCone m n : Set (Matrix.HermFrobenius (m × n))) = sepConvexCone m n := by
  rfl

/-- Membership equivalence for `QuantumInformation.sepProperCone`. -/
@[simp, grind =]
theorem mem_sepProperCone_iff {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix.HermFrobenius (m × n)} :
    X ∈ sepProperCone m n ↔ X ∈ sepConvexCone m n := by
  rfl

/-- The maximal tensor proper cone `maxSepProperCone m n` (entanglement witnesses / block-positive
operators), defined as the inner dual of `sepProperCone m n`. -/
def maxSepProperCone (m n : Type*) [Fintype m] [Fintype n] :
    ProperCone ℝ (Matrix.HermFrobenius (m × n)) :=
  ProperCone.innerDual (sepProperCone m n : Set (Matrix.HermFrobenius (m × n)))

/-- Definitional expansion of `QuantumInformation.maxSepProperCone`. -/
theorem maxSepProperCone_def (m n : Type*) [Fintype m] [Fintype n] :
    maxSepProperCone m n =
      ProperCone.innerDual (sepProperCone m n : Set (Matrix.HermFrobenius (m × n))) := by
  rfl

/-- Membership equivalence for `QuantumInformation.maxSepProperCone`. -/
@[simp, grind =]
theorem mem_maxSepProperCone_iff {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix.HermFrobenius (m × n)} :
    X ∈ maxSepProperCone m n ↔ ∀ ⦃Y : Matrix.HermFrobenius (m × n)⦄,
      Y ∈ sepProperCone m n → 0 ≤ ⟪Y, X⟫_ℝ := by
  rfl

/-- Every separable operator is positive semidefinite: `sepProperCone m n ≤ hermPsdCone (m × n)`.
-/
theorem sepProperCone_le_hermPsdCone (m n : Type*) [Fintype m] [Fintype n] :
    sepProperCone m n ≤ ProperCone.hermPsdCone (m × n) := by
  intro X hX
  rw [mem_sepProperCone_iff, sepConvexCone_def] at hX
  refine ConvexCone.hull_min
    (C := (ProperCone.hermPsdCone (m × n)).toPointedCone.toConvexCone) ?_ hX
  rintro _ ⟨A, hA, B, hB, rfl⟩
  exact hermKronecker_mem_hermPsdCone hA hB

/-- Every positive semidefinite operator belongs to the maximal tensor cone:
`hermPsdCone (m × n) ≤ maxSepProperCone m n`. -/
theorem hermPsdCone_le_maxSepProperCone (m n : Type*) [Fintype m] [Fintype n] :
    ProperCone.hermPsdCone (m × n) ≤ maxSepProperCone m n := by
  calc
    ProperCone.hermPsdCone (m × n)
        = ProperCone.innerDual (ProperCone.hermPsdCone (m × n) : Set _) :=
            (ProperCone.innerDual_hermPsdCone (m × n)).symm
    _ ≤ ProperCone.innerDual (sepProperCone m n : Set _) :=
            ProperCone.innerDual_le_innerDual (sepProperCone_le_hermPsdCone m n)
    _ = maxSepProperCone m n := (maxSepProperCone_def m n).symm

/-- Bipolar duality: the inner dual of `maxSepProperCone m n` equals `sepProperCone m n`. -/
@[simp]
theorem innerDual_maxSepProperCone (m n : Type*) [Fintype m] [Fintype n] :
    ProperCone.innerDual (maxSepProperCone m n : Set (Matrix.HermFrobenius (m × n))) =
      sepProperCone m n := by
  rw [maxSepProperCone_def]
  exact ProperCone.innerDual_innerDual (sepProperCone m n)

/-- Characterization of `maxSepProperCone m n` by nonnegative pairing with all product PSD
operators `A ⊗ₖ B`. -/
theorem mem_maxSepProperCone_iff_forall_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix.HermFrobenius (m × n)} :
    X ∈ maxSepProperCone m n ↔
      ∀ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
        A.PosSemidef → B.PosSemidef → 0 ≤ ((X.toMatrix * (A ⊗ₖ B)).trace).re := by
  rw [mem_maxSepProperCone_iff]
  constructor
  · intro hX A B hA hB
    have hmem : hermKronecker
        (Matrix.HermFrobenius.ofIsHermitian A hA.isHermitian)
        (Matrix.HermFrobenius.ofIsHermitian B hB.isHermitian) ∈ sepProperCone m n := by
      rw [mem_sepProperCone_iff]
      exact hermKronecker_mem_sepConvexCone hA hB
    have hpos := hX hmem
    rwa [real_inner_comm, Matrix.HermFrobenius.inner_eq_re_trace_mul,
      toMatrix_hermKronecker] at hpos
  · intro h Y hY
    rw [mem_sepProperCone_iff, sepConvexCone_def] at hY
    refine ConvexCone.hull_min (C := nonnegLeftInnerCone X) ?_ hY
    rintro _ ⟨A, hA, B, hB, rfl⟩
    change 0 ≤ ⟪hermKronecker A B, X⟫_ℝ
    rw [real_inner_comm, Matrix.HermFrobenius.inner_eq_re_trace_mul, toMatrix_hermKronecker]
    exact h A.toMatrix B.toMatrix hA hB

private lemma posSemidef_eq_sum_eigenvalues_vecMulVec {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℂ} (hA : A.PosSemidef) :
    A = ∑ i : p, (hA.isHermitian.eigenvalues i) •
      Matrix.vecMulVec ⇑(hA.isHermitian.eigenvectorBasis i)
        (star ⇑(hA.isHermitian.eigenvectorBasis i)) := by
  have hspec := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
  ext a b
  conv_lhs => rw [hspec]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Complex.real_smul, Function.comp_apply, Pi.star_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_eq_complex_ofReal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Characterization of `maxSepProperCone m n` by nonnegative pairing with all rank-one product
projectors `(x xᴴ) ⊗ₖ (y yᴴ)`. -/
theorem mem_maxSepProperCone_iff_forall_vecMulVec {m n : Type*} [Fintype m] [Fintype n]
    {X : Matrix.HermFrobenius (m × n)} :
    X ∈ maxSepProperCone m n ↔
      ∀ (x : m → ℂ) (y : n → ℂ),
        0 ≤ ((X.toMatrix *
          (Matrix.vecMulVec x (star x) ⊗ₖ Matrix.vecMulVec y (star y))).trace).re := by
  classical
  rw [mem_maxSepProperCone_iff_forall_posSemidef]
  refine ⟨fun h x y => h _ _ (Matrix.posSemidef_vecMulVec_self_star x)
    (Matrix.posSemidef_vecMulVec_self_star y), fun h A B hA hB => ?_⟩
  rw [posSemidef_eq_sum_eigenvalues_vecMulVec hA, posSemidef_eq_sum_eigenvalues_vecMulVec hB]
  let f : m → Matrix m m ℂ := fun i =>
    Matrix.vecMulVec ⇑(hA.isHermitian.eigenvectorBasis i)
      (star ⇑(hA.isHermitian.eigenvectorBasis i))
  let g : n → Matrix n n ℂ := fun j =>
    Matrix.vecMulVec ⇑(hB.isHermitian.eigenvectorBasis j)
      (star ⇑(hB.isHermitian.eigenvectorBasis j))
  have hkron : (∑ i : m, hA.isHermitian.eigenvalues i • f i) ⊗ₖ
      (∑ j : n, hB.isHermitian.eigenvalues j • g j) =
      ∑ i : m, ∑ j : n, (hA.isHermitian.eigenvalues i * hB.isHermitian.eigenvalues j) •
        (f i ⊗ₖ g j) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
  change 0 ≤ ((X.toMatrix *
    ((∑ i : m, hA.isHermitian.eigenvalues i • f i) ⊗ₖ
      (∑ j : n, hB.isHermitian.eigenvalues j • g j))).trace).re
  rw [hkron]
  simp_rw [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum,
    Complex.real_smul, Complex.re_ofReal_mul]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j)) (h _ _)

end BipartiteCones

/-! ### 2. Local unitary conjugation invariance -/

section LocalUnitary

/-- Unitary conjugation `U * X * Uᴴ` on `Matrix.HermFrobenius m`. -/
def hermUnitaryConj {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (X : Matrix.HermFrobenius m) :
    Matrix.HermFrobenius m :=
  Matrix.HermFrobenius.ofIsHermitian
    ((U : Matrix m m ℂ) * X.toMatrix * (U : Matrix m m ℂ)ᴴ)
    (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, X.conjTranspose_toMatrix, Matrix.mul_assoc])

/-- Definitional expansion of `QuantumInformation.hermUnitaryConj`. -/
theorem hermUnitaryConj_def {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (X : Matrix.HermFrobenius m) :
    hermUnitaryConj U X = Matrix.HermFrobenius.ofIsHermitian
      ((U : Matrix m m ℂ) * X.toMatrix * (U : Matrix m m ℂ)ᴴ)
      (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, X.conjTranspose_toMatrix, Matrix.mul_assoc]) := by
  rfl

/-- Underlying matrix of `QuantumInformation.hermUnitaryConj U X`. -/
@[simp, grind =]
theorem toMatrix_hermUnitaryConj {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (X : Matrix.HermFrobenius m) :
    (hermUnitaryConj U X).toMatrix = (U : Matrix m m ℂ) * X.toMatrix * (U : Matrix m m ℂ)ᴴ := by
  rfl

/-- Additivity of `QuantumInformation.hermUnitaryConj`. -/
theorem hermUnitaryConj_add {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (X Y : Matrix.HermFrobenius m) :
    hermUnitaryConj U (X + Y) = hermUnitaryConj U X + hermUnitaryConj U Y := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp [Matrix.mul_add, Matrix.add_mul]

/-- Real scalar compatibility of `QuantumInformation.hermUnitaryConj`. -/
theorem hermUnitaryConj_smul {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (r : ℝ) (X : Matrix.HermFrobenius m) :
    hermUnitaryConj U (r • X) = r • hermUnitaryConj U X := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp

/-- Unitary conjugation fixes `hermUnit m`. -/
@[simp]
theorem hermUnitaryConj_unit {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) :
    hermUnitaryConj U (hermUnit m) = hermUnit m := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp [← star_eq_conjTranspose]

/-- Unitary conjugation preserves the real Frobenius inner product. -/
theorem inner_hermUnitaryConj {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (X Y : Matrix.HermFrobenius m) :
    ⟪hermUnitaryConj U X, hermUnitaryConj U Y⟫_ℝ = ⟪X, Y⟫_ℝ := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, Matrix.HermFrobenius.inner_eq_re_trace_mul,
    toMatrix_hermUnitaryConj, toMatrix_hermUnitaryConj]
  have hUU : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hmul : ((U : Matrix m m ℂ) * X.toMatrix * (U : Matrix m m ℂ)ᴴ) *
      ((U : Matrix m m ℂ) * Y.toMatrix * (U : Matrix m m ℂ)ᴴ) =
      (U : Matrix m m ℂ) * (X.toMatrix * Y.toMatrix) * (U : Matrix m m ℂ)ᴴ := by
    calc
      ((U : Matrix m m ℂ) * X.toMatrix * (U : Matrix m m ℂ)ᴴ) *
          ((U : Matrix m m ℂ) * Y.toMatrix * (U : Matrix m m ℂ)ᴴ)
          = (U : Matrix m m ℂ) * X.toMatrix *
              ((U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ)) * Y.toMatrix * (U : Matrix m m ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
      _ = (U : Matrix m m ℂ) * (X.toMatrix * Y.toMatrix) * (U : Matrix m m ℂ)ᴴ := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

/-- Unitary conjugation preserves `ProperCone.hermPsdCone m`. -/
theorem hermUnitaryConj_mem_hermPsdCone {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) {X : Matrix.HermFrobenius m}
    (hX : X ∈ ProperCone.hermPsdCone m) :
    hermUnitaryConj U X ∈ ProperCone.hermPsdCone m := by
  rw [ProperCone.mem_hermPsdCone_iff, toMatrix_hermUnitaryConj]
  exact hX.mul_mul_conjTranspose_same (U : Matrix m m ℂ)

/-- Kronecker product of two unitary matrices bundled in `Matrix.unitaryGroup (m × n) ℂ`. -/
def kroneckerUnitary {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ) :
    Matrix.unitaryGroup (m × n) ℂ :=
  ⟨(U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ), Matrix.kronecker_mem_unitary U.property V.property⟩

/-- Underlying matrix of `QuantumInformation.kroneckerUnitary U V`. -/
@[simp]
theorem coe_kroneckerUnitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ) :
    (kroneckerUnitary U V : Matrix (m × n) (m × n) ℂ) =
      (U : Matrix m m ℂ) ⊗ₖ (V : Matrix n n ℂ) := by
  rfl

/-- Local unitary conjugation distributes over `hermKronecker`. -/
theorem hermUnitaryConj_kronecker_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ)
    (A : Matrix.HermFrobenius m) (B : Matrix.HermFrobenius n) :
    hermUnitaryConj (kroneckerUnitary U V) (hermKronecker A B) =
      hermKronecker (hermUnitaryConj U A) (hermUnitaryConj V B) := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp only [toMatrix_hermUnitaryConj, coe_kroneckerUnitary, toMatrix_hermKronecker,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

/-- The bipartite separable cone `sepProperCone m n` is invariant under local unitary conjugation
`(U ⊗ V) X (U ⊗ V)ᴴ`. -/
theorem hermUnitaryConj_kronecker_mem_sepProperCone {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ)
    {X : Matrix.HermFrobenius (m × n)} (hX : X ∈ sepProperCone m n) :
    hermUnitaryConj (kroneckerUnitary U V) X ∈ sepProperCone m n := by
  rw [mem_sepProperCone_iff, sepConvexCone_def] at hX
  rw [mem_sepProperCone_iff]
  let K_cone : ConvexCone ℝ (Matrix.HermFrobenius (m × n)) := {
    carrier := {Z | hermUnitaryConj (kroneckerUnitary U V) Z ∈ sepConvexCone m n}
    smul_mem' := fun c hc Z hZ => by
      dsimp only [Set.mem_ofPred_eq] at hZ ⊢
      rw [hermUnitaryConj_smul]
      exact (sepConvexCone m n).smul_mem hc hZ
    add_mem' := fun Z₁ hZ₁ Z₂ hZ₂ => by
      dsimp only [Set.mem_ofPred_eq] at hZ₁ hZ₂ ⊢
      rw [hermUnitaryConj_add]
      exact (sepConvexCone m n).add_mem hZ₁ hZ₂
  }
  refine ConvexCone.hull_min (C := K_cone) ?_ hX
  rintro _ ⟨A, hA, B, hB, rfl⟩
  change hermUnitaryConj (kroneckerUnitary U V) (hermKronecker A B) ∈ sepConvexCone m n
  rw [hermUnitaryConj_kronecker_eq]
  exact hermKronecker_mem_sepConvexCone
    (hermUnitaryConj_mem_hermPsdCone U hA) (hermUnitaryConj_mem_hermPsdCone V hB)

/-- The maximal tensor cone `maxSepProperCone m n` is invariant under local unitary conjugation
`(U ⊗ V) X (U ⊗ V)ᴴ`. -/
theorem hermUnitaryConj_kronecker_mem_maxSepProperCone {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup m ℂ) (V : Matrix.unitaryGroup n ℂ)
    {X : Matrix.HermFrobenius (m × n)} (hX : X ∈ maxSepProperCone m n) :
    hermUnitaryConj (kroneckerUnitary U V) X ∈ maxSepProperCone m n := by
  rw [mem_maxSepProperCone_iff] at hX ⊢
  intro Y hY
  let W : Matrix.unitaryGroup (m × n) ℂ := kroneckerUnitary U V
  let W' : Matrix.unitaryGroup (m × n) ℂ := kroneckerUnitary (star U) (star V)
  have hY' : hermUnitaryConj W' Y ∈ sepProperCone m n :=
    hermUnitaryConj_kronecker_mem_sepProperCone (star U) (star V) hY
  have hW_cancel : hermUnitaryConj W (hermUnitaryConj W' Y) = Y := by
    apply Matrix.HermFrobenius.toMatrix_injective
    have h1 : (W : Matrix (m × n) (m × n) ℂ) * (W' : Matrix (m × n) (m × n) ℂ) = 1 := by
      simp [W, W', ← Matrix.mul_kronecker_mul]
    have h2 : (W' : Matrix (m × n) (m × n) ℂ)ᴴ * (W : Matrix (m × n) (m × n) ℂ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
    calc
      (hermUnitaryConj W (hermUnitaryConj W' Y)).toMatrix
          = ((W : Matrix (m × n) (m × n) ℂ) * (W' : Matrix (m × n) (m × n) ℂ)) * Y.toMatrix *
              ((W' : Matrix (m × n) (m × n) ℂ)ᴴ * (W : Matrix (m × n) (m × n) ℂ)ᴴ) := by
              simp [Matrix.mul_assoc]
      _ = Y.toMatrix := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  calc
    0 ≤ ⟪hermUnitaryConj W' Y, X⟫_ℝ := hX hY'
    _ = ⟪hermUnitaryConj W (hermUnitaryConj W' Y), hermUnitaryConj W X⟫_ℝ :=
        (inner_hermUnitaryConj W _ _).symm
    _ = ⟪Y, hermUnitaryConj W X⟫_ℝ := by rw [hW_cancel]

end LocalUnitary

end QuantumInformation
