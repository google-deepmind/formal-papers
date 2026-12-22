module

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# Canonical Real Symmetric Semidefinite Programming and Slater Strong Duality

Real symmetric semidefinite programming (`Optimization.SymmSDP`) in standard primal–dual form
over `ℝ`, instantiating `PaperLib.Optimization.Conic.Duality` on `Matrix.SymmFrobenius N` and
`ProperCone.psdCone N`:

1. **Real symmetric trace pairing (`Matrix.symmTraceInner`)**: real trace inner product
   `symmTraceInner A B = (A * B).trace` with linearity APIs, symmetric commutativity
   `Matrix.IsSymm.symmTraceInner_comm`, PSD nonnegativity
   `Matrix.PosSemidef.symmTraceInner_nonneg`, and zero-trace product orthogonality
   `Matrix.PosSemidef.symmTraceInner_eq_zero_iff_mul_eq_zero`.
2. **Canonical real symmetric SDP (`Optimization.SymmSDP`)**: primal–dual specification
   `(cost, constraint, rhs)`, symmetry predicate `Optimization.SymmSDP.IsSymm`,
   `Matrix.SymmFrobenius` cost bundling `Optimization.SymmSDP.costSymm`, `EuclideanSpace` vector
   bundling `Optimization.SymmSDP.rhsVec`, primal and dual objectives, slacks, feasibility
   predicates, extended-real and real optimal values, and adjoint conic operators
   `Optimization.SymmSDP.primalMap` and `Optimization.SymmSDP.dualAdjoint`.
3. **Weak duality, Slater strong duality, primal attainment, and complementary slackness**:
   duality gap identity `Optimization.SymmSDP.primalObjective_sub_dualObjective`, weak duality
   `Optimization.SymmSDP.weak_duality`, extended-real Slater strong duality
   `Optimization.SymmSDP.dualOptVal_eq_primalOptVal_of_slater`, primal attainment
   `Optimization.SymmSDP.exists_primalOptimal_of_slater`, real-valued strong duality
   `Optimization.SymmSDP.dualValue_eq_primalValue_of_slater`, and complementary slackness
   `Optimization.SymmSDP.mul_dualSlack_eq_zero_of_eq` /
   `Optimization.SymmSDP.isOptimal_and_eq_iff`.
4. **Concrete `Fin 2` witnesses**: a non-vacuous `2 × 2` symmetric SDP attaining
   `dualValue = primalValue = -2` under strict dual feasibility, and a boundary `2 × 2` SDP
   failing `IsStrictlyDualFeasible` everywhere with unattained primal optimum `0`.

## Main declarations

- `Matrix.symmTraceInner`, `Matrix.symmTraceInner_def`, `Matrix.symmTraceInner_comm`,
  `Matrix.IsSymm.symmTraceInner_comm`, `Matrix.PosSemidef.symmTraceInner_nonneg`,
  `Matrix.PosSemidef.symmTraceInner_eq_zero_iff_mul_eq_zero`,
  `Matrix.IsSymm.posSemidef_iff_forall_symmTraceInner_nonneg`.
- `Optimization.SymmSDP`, `Optimization.SymmSDP.IsSymm`, `Optimization.SymmSDP.costSymm`,
  `Optimization.SymmSDP.rhsVec`.
- `Optimization.SymmSDP.primalObjective`, `Optimization.SymmSDP.IsPrimalFeasible`,
  `Optimization.SymmSDP.primalObjectiveSet`, `Optimization.SymmSDP.primalOptVal`,
  `Optimization.SymmSDP.primalValue`, `Optimization.SymmSDP.IsPrimalOptimal`,
  `Optimization.SymmSDP.dualObjective`, `Optimization.SymmSDP.dualSlack`,
  `Optimization.SymmSDP.IsDualFeasible`, `Optimization.SymmSDP.IsStrictlyDualFeasible`,
  `Optimization.SymmSDP.dualObjectiveSet`, `Optimization.SymmSDP.dualOptVal`,
  `Optimization.SymmSDP.dualValue`, `Optimization.SymmSDP.IsDualOptimal`.
- `Optimization.SymmSDP.primalMap`, `Optimization.SymmSDP.dualAdjoint`,
  `Optimization.SymmSDP.primalMap_adjoint_eq_dualAdjoint`.
- `Optimization.SymmSDP.primalObjective_sub_dualObjective`, `Optimization.SymmSDP.weak_duality`,
  `Optimization.SymmSDP.bddBelow_primalObjectiveSet`,
  `Optimization.SymmSDP.bddAbove_dualObjectiveSet`,
  `Optimization.SymmSDP.dualOptVal_le_primalOptVal`,
  `Optimization.SymmSDP.dualOptVal_eq_primalOptVal_of_slater`,
  `Optimization.SymmSDP.exists_primalOptimal_of_slater`,
  `Optimization.SymmSDP.dualValue_eq_primalValue_of_slater`,
  `Optimization.SymmSDP.primalObjective_eq_dualObjective_iff`,
  `Optimization.SymmSDP.mul_dualSlack_eq_zero_of_eq`, `Optimization.SymmSDP.isOptimal_and_eq_iff`.
- `Optimization.SymmSDP.slaterWitnessSDP`, `Optimization.SymmSDP.slaterWitnessPrimalOpt`,
  `Optimization.SymmSDP.slaterWitnessSDP_strong_duality`, `Optimization.SymmSDP.boundaryWitnessSDP`,
  `Optimization.SymmSDP.boundaryWitnessSDP_slater_sharpness`.

## References

* Meiling Wang, Yong Xia, *The Projected Hessian Quantification Theorem: Exact Duality For
  Constrained Eigenvalues*, arXiv:2609.18538 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Real symmetric trace inner product and PSD orthogonality -/

section SymmTraceInner
variable {n : Type*} [Fintype n]

/-- Real trace pairing $\mathrm{tr}(A B)$ of square real `n × n` matrices `A` and `B`. -/
def symmTraceInner (A B : Matrix n n ℝ) : ℝ := (A * B).trace

/-- Definitional formula for `Matrix.symmTraceInner`. -/
lemma symmTraceInner_def (A B : Matrix n n ℝ) : symmTraceInner A B = (A * B).trace := rfl

@[simp, grind =] lemma symmTraceInner_zero_left (B : Matrix n n ℝ) :
    symmTraceInner 0 B = 0 := by
  simp [symmTraceInner_def]

@[simp, grind =] lemma symmTraceInner_zero_right (A : Matrix n n ℝ) :
    symmTraceInner A 0 = 0 := by
  simp [symmTraceInner_def]

@[simp, grind =] lemma symmTraceInner_add_left (A₁ A₂ B : Matrix n n ℝ) :
    symmTraceInner (A₁ + A₂) B = symmTraceInner A₁ B + symmTraceInner A₂ B := by
  simp [symmTraceInner_def, Matrix.add_mul]

@[simp, grind =] lemma symmTraceInner_add_right (A B₁ B₂ : Matrix n n ℝ) :
    symmTraceInner A (B₁ + B₂) = symmTraceInner A B₁ + symmTraceInner A B₂ := by
  simp [symmTraceInner_def, Matrix.mul_add]

@[simp, grind =] lemma symmTraceInner_sub_left (A₁ A₂ B : Matrix n n ℝ) :
    symmTraceInner (A₁ - A₂) B = symmTraceInner A₁ B - symmTraceInner A₂ B := by
  simp [symmTraceInner_def, Matrix.sub_mul]

@[simp, grind =] lemma symmTraceInner_sub_right (A B₁ B₂ : Matrix n n ℝ) :
    symmTraceInner A (B₁ - B₂) = symmTraceInner A B₁ - symmTraceInner A B₂ := by
  simp [symmTraceInner_def, Matrix.mul_sub]

@[simp, grind =] lemma symmTraceInner_neg_left (A B : Matrix n n ℝ) :
    symmTraceInner (-A) B = -symmTraceInner A B := by
  simp [symmTraceInner_def]

@[simp, grind =] lemma symmTraceInner_neg_right (A B : Matrix n n ℝ) :
    symmTraceInner A (-B) = -symmTraceInner A B := by
  simp [symmTraceInner_def]

@[simp, grind =] lemma symmTraceInner_smul_left (r : ℝ) (A B : Matrix n n ℝ) :
    symmTraceInner (r • A) B = r * symmTraceInner A B := by
  simp [symmTraceInner_def, Matrix.smul_mul]

@[simp, grind =] lemma symmTraceInner_smul_right (r : ℝ) (A B : Matrix n n ℝ) :
    symmTraceInner A (r • B) = r * symmTraceInner A B := by
  simp [symmTraceInner_def, Matrix.mul_smul]

/-- Left finite-sum linearity for `Matrix.symmTraceInner`. -/
lemma symmTraceInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ)
    (B : Matrix n n ℝ) :
    symmTraceInner (∑ i ∈ s, f i) B = ∑ i ∈ s, symmTraceInner (f i) B := by
  simp [symmTraceInner_def, Finset.sum_mul]

/-- Right finite-sum linearity for `Matrix.symmTraceInner`. -/
lemma symmTraceInner_sum_right {ι : Type*} (s : Finset ι) (A : Matrix n n ℝ)
    (f : ι → Matrix n n ℝ) :
    symmTraceInner A (∑ i ∈ s, f i) = ∑ i ∈ s, symmTraceInner A (f i) := by
  simp [symmTraceInner_def, Finset.mul_sum]

/-- Commutativity of `Matrix.symmTraceInner` on square real matrices. -/
theorem symmTraceInner_comm (A B : Matrix n n ℝ) : symmTraceInner A B = symmTraceInner B A := by
  rw [symmTraceInner_def, symmTraceInner_def, Matrix.trace_mul_comm]

/-- Dot-notation commutativity of `Matrix.symmTraceInner` for symmetric matrices. -/
theorem IsSymm.symmTraceInner_comm {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    symmTraceInner A B = symmTraceInner B A := by
  rw [symmTraceInner_def, symmTraceInner_def]
  conv_lhs => rw [← hA.eq, ← hB.eq, ← Matrix.transpose_mul, Matrix.trace_transpose]

/-- Nonnegativity of `Matrix.symmTraceInner X S` for real PSD matrices `X, S`. -/
theorem PosSemidef.symmTraceInner_nonneg {X S : Matrix n n ℝ}
    (hX : X.PosSemidef) (hS : S.PosSemidef) : 0 ≤ symmTraceInner X S :=
  hX.trace_mul_nonneg hS

/-- Zero-trace orthogonality for real PSD matrices (`symmTraceInner X S = 0 ↔ X * S = 0`). -/
theorem PosSemidef.symmTraceInner_eq_zero_iff_mul_eq_zero {X S : Matrix n n ℝ}
    (hX : X.PosSemidef) (hS : S.PosSemidef) : symmTraceInner X S = 0 ↔ X * S = 0 :=
  hX.trace_mul_eq_zero_iff hS

/-- **Fejér's trace theorem** on `Matrix n n ℝ`: a symmetric matrix `A` is PSD iff
`0 ≤ symmTraceInner A B` for every PSD matrix `B`. -/
theorem IsSymm.posSemidef_iff_forall_symmTraceInner_nonneg {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.PosSemidef ↔ ∀ B : Matrix n n ℝ, B.PosSemidef → 0 ≤ symmTraceInner A B :=
  hA.posSemidef_iff_forall_trace_mul_nonneg

end SymmTraceInner

namespace SymmFrobenius

/-- The Frobenius inner product on `Matrix.SymmFrobenius n` agrees with
`Matrix.symmTraceInner`. -/
theorem inner_eq_symmTraceInner {n : Type*} [Fintype n] (X Y : SymmFrobenius n) :
    inner ℝ X Y = symmTraceInner X.toMatrix Y.toMatrix :=
  X.inner_eq_trace_mul Y

end SymmFrobenius

end Matrix

/-! ### Canonical real symmetric SDP and Slater strong duality -/

namespace Optimization

/-- A canonical real symmetric semidefinite program in standard primal–dual form. -/
@[ext]
structure SymmSDP (L N : Type*) where
  /-- Cost matrix $C \in \mathbb{R}^{N \times N}$. -/
  cost : Matrix N N ℝ
  /-- Constraint matrices $A_\ell \in \mathbb{R}^{N \times N}$ indexed by $\ell \in L$. -/
  constraint : L → Matrix N N ℝ
  /-- Right-hand side vector $b \in \mathbb{R}^L$. -/
  rhs : L → ℝ

namespace SymmSDP

section Basic
variable {L N : Type*}

/-- Predicate asserting that the cost matrix and all constraint matrices of `P` are symmetric. -/
def IsSymm (P : SymmSDP L N) : Prop :=
  P.cost.IsSymm ∧ ∀ l : L, (P.constraint l).IsSymm

/-- Definitional equality for `SymmSDP.IsSymm`. -/
lemma isSymm_def (P : SymmSDP L N) :
    P.IsSymm = (P.cost.IsSymm ∧ ∀ l : L, (P.constraint l).IsSymm) := rfl

@[simp, grind =] lemma isSymm_iff {P : SymmSDP L N} :
    P.IsSymm ↔ P.cost.IsSymm ∧ ∀ l : L, (P.constraint l).IsSymm := .rfl

/-- Bundled symmetric cost matrix `C ∈ Matrix.SymmFrobenius N`. -/
def costSymm (P : SymmSDP L N) (hP : P.IsSymm) : Matrix.SymmFrobenius N :=
  Matrix.SymmFrobenius.ofIsSymm P.cost hP.1

/-- Definitional formula for `SymmSDP.costSymm`. -/
lemma costSymm_def (P : SymmSDP L N) (hP : P.IsSymm) :
    P.costSymm hP = Matrix.SymmFrobenius.ofIsSymm P.cost hP.1 := rfl

@[simp, grind =] lemma toMatrix_costSymm (P : SymmSDP L N) (hP : P.IsSymm) :
    (P.costSymm hP).toMatrix = P.cost := rfl

/-- Bundled right-hand side vector `b ∈ EuclideanSpace ℝ L`. -/
def rhsVec (P : SymmSDP L N) : EuclideanSpace ℝ L := WithLp.toLp 2 P.rhs

/-- Definitional formula for `SymmSDP.rhsVec`. -/
lemma rhsVec_def (P : SymmSDP L N) : P.rhsVec = WithLp.toLp 2 P.rhs := rfl

@[simp, grind =] lemma rhsVec_ofLp (P : SymmSDP L N) (l : L) : P.rhsVec.ofLp l = P.rhs l := rfl

end Basic

section PrimalDefs
variable {L N : Type*} [Fintype N]

/-- Primal objective value $\mathrm{tr}(C X)$. -/
def primalObjective (P : SymmSDP L N) (X : Matrix N N ℝ) : ℝ :=
  Matrix.symmTraceInner P.cost X

/-- Definitional formula for `SymmSDP.primalObjective`. -/
lemma primalObjective_def (P : SymmSDP L N) (X : Matrix N N ℝ) :
    P.primalObjective X = Matrix.symmTraceInner P.cost X := rfl

@[simp, grind =] lemma primalObjective_zero (P : SymmSDP L N) : P.primalObjective 0 = 0 := by
  simp [primalObjective_def]

@[simp, grind =] lemma primalObjective_add (P : SymmSDP L N) (X Y : Matrix N N ℝ) :
    P.primalObjective (X + Y) = P.primalObjective X + P.primalObjective Y := by
  simp [primalObjective_def]

@[simp, grind =] lemma primalObjective_sub (P : SymmSDP L N) (X Y : Matrix N N ℝ) :
    P.primalObjective (X - Y) = P.primalObjective X - P.primalObjective Y := by
  simp [primalObjective_def]

@[simp, grind =] lemma primalObjective_neg (P : SymmSDP L N) (X : Matrix N N ℝ) :
    P.primalObjective (-X) = -P.primalObjective X := by
  simp [primalObjective_def]

@[simp, grind =] lemma primalObjective_smul (P : SymmSDP L N) (r : ℝ) (X : Matrix N N ℝ) :
    P.primalObjective (r • X) = r * P.primalObjective X := by
  simp [primalObjective_def]

/-- Primal feasibility of `X : Matrix N N ℝ` for `P`. -/
def IsPrimalFeasible (P : SymmSDP L N) (X : Matrix N N ℝ) : Prop :=
  X.PosSemidef ∧ ∀ l : L, Matrix.symmTraceInner (P.constraint l) X = P.rhs l

/-- Definitional equality for `SymmSDP.IsPrimalFeasible`. -/
lemma isPrimalFeasible_def (P : SymmSDP L N) (X : Matrix N N ℝ) :
    P.IsPrimalFeasible X =
      (X.PosSemidef ∧ ∀ l : L, Matrix.symmTraceInner (P.constraint l) X = P.rhs l) := rfl

@[simp, grind =] lemma isPrimalFeasible_iff {P : SymmSDP L N} {X : Matrix N N ℝ} :
    P.IsPrimalFeasible X ↔
      X.PosSemidef ∧ ∀ l : L, Matrix.symmTraceInner (P.constraint l) X = P.rhs l := .rfl

/-- Every primal feasible matrix is positive semidefinite. -/
theorem IsPrimalFeasible.posSemidef {P : SymmSDP L N} {X : Matrix N N ℝ}
    (hX : P.IsPrimalFeasible X) : X.PosSemidef := hX.1

/-- Every primal feasible matrix is symmetric. -/
theorem IsPrimalFeasible.isSymm {P : SymmSDP L N} {X : Matrix N N ℝ}
    (hX : P.IsPrimalFeasible X) : X.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hX.1.isHermitian

/-- The primal feasible set of `P` is convex. -/
theorem convex_isPrimalFeasible (P : SymmSDP L N) :
    Convex ℝ {X : Matrix N N ℝ | P.IsPrimalFeasible X} := by
  rintro X hX Y hY a b ha hb hab
  refine ⟨(hX.1.smul ha).add (hY.1.smul hb), fun l ↦ ?_⟩
  rw [Matrix.symmTraceInner_add_right, Matrix.symmTraceInner_smul_right,
    Matrix.symmTraceInner_smul_right, hX.2 l, hY.2 l, ← add_mul, hab, one_mul]

/-- Set of primal objective values over all primal feasible matrices. -/
def primalObjectiveSet (P : SymmSDP L N) : Set ℝ :=
  P.primalObjective '' {X : Matrix N N ℝ | P.IsPrimalFeasible X}

/-- Definitional set equality for `SymmSDP.primalObjectiveSet`. -/
lemma primalObjectiveSet_def (P : SymmSDP L N) :
    P.primalObjectiveSet = P.primalObjective '' {X : Matrix N N ℝ | P.IsPrimalFeasible X} := rfl

@[simp, grind =] lemma mem_primalObjectiveSet_iff {P : SymmSDP L N} {r : ℝ} :
    r ∈ P.primalObjectiveSet ↔ ∃ X : Matrix N N ℝ, P.IsPrimalFeasible X ∧ P.primalObjective X = r :=
  .rfl

/-- Primal optimal value in `EReal` (`⊤` when primal infeasible). -/
noncomputable def primalOptVal (P : SymmSDP L N) : EReal :=
  sInf ((fun r : ℝ ↦ (r : EReal)) '' P.primalObjectiveSet)

/-- Definitional formula for `SymmSDP.primalOptVal`. -/
lemma primalOptVal_def (P : SymmSDP L N) :
    P.primalOptVal = sInf ((fun r : ℝ ↦ (r : EReal)) '' P.primalObjectiveSet) := rfl

/-- Universal lower-bound characterization of `SymmSDP.primalOptVal` in `EReal`. -/
theorem le_primalOptVal_iff {P : SymmSDP L N} {v : EReal} :
    v ≤ P.primalOptVal ↔
      ∀ X : Matrix N N ℝ, P.IsPrimalFeasible X → v ≤ (P.primalObjective X : EReal) := by
  rw [primalOptVal_def, le_sInf_iff, Set.forall_mem_image, primalObjectiveSet_def,
    Set.forall_mem_image]
  rfl

/-- Every primal feasible matrix upper-bounds `SymmSDP.primalOptVal`. -/
theorem primalOptVal_le_of_mem {P : SymmSDP L N} {X : Matrix N N ℝ} (hX : P.IsPrimalFeasible X) :
    P.primalOptVal ≤ (P.primalObjective X : EReal) :=
  sInf_le ⟨P.primalObjective X, ⟨X, hX, rfl⟩, rfl⟩

/-- Real primal optimal value `sInf P.primalObjectiveSet` (meaningful when nonempty and bounded
below). -/
noncomputable def primalValue (P : SymmSDP L N) : ℝ := sInf P.primalObjectiveSet

/-- Definitional formula for `SymmSDP.primalValue`. -/
lemma primalValue_def (P : SymmSDP L N) : P.primalValue = sInf P.primalObjectiveSet := rfl

/-- Every primal feasible matrix upper-bounds `P.primalValue` when `P.primalObjectiveSet` is
bounded below. -/
theorem primalValue_le_of_mem {P : SymmSDP L N} (hb : BddBelow P.primalObjectiveSet)
    {X : Matrix N N ℝ} (hX : P.IsPrimalFeasible X) :
    P.primalValue ≤ P.primalObjective X :=
  csInf_le hb ⟨X, hX, rfl⟩

/-- Universal lower-bound characterization of `P.primalValue` when a primal feasible matrix
exists and `P.primalObjectiveSet` is bounded below. -/
theorem le_primalValue_iff {P : SymmSDP L N} (hb : BddBelow P.primalObjectiveSet)
    {X₀ : Matrix N N ℝ} (hX₀ : P.IsPrimalFeasible X₀) {r : ℝ} :
    r ≤ P.primalValue ↔ ∀ X : Matrix N N ℝ, P.IsPrimalFeasible X → r ≤ P.primalObjective X := by
  rw [primalValue_def, le_csInf_iff hb ⟨P.primalObjective X₀, X₀, hX₀, rfl⟩,
    primalObjectiveSet_def, Set.forall_mem_image]
  rfl

/-- Predicate asserting that `X` is primal optimal for `P`. -/
def IsPrimalOptimal (P : SymmSDP L N) (X : Matrix N N ℝ) : Prop :=
  P.IsPrimalFeasible X ∧ ∀ X' : Matrix N N ℝ, P.IsPrimalFeasible X' →
    P.primalObjective X ≤ P.primalObjective X'

/-- Definitional equality for `SymmSDP.IsPrimalOptimal`. -/
lemma isPrimalOptimal_def (P : SymmSDP L N) (X : Matrix N N ℝ) :
    P.IsPrimalOptimal X =
      (P.IsPrimalFeasible X ∧ ∀ X' : Matrix N N ℝ, P.IsPrimalFeasible X' →
        P.primalObjective X ≤ P.primalObjective X') := rfl

@[simp, grind =] lemma isPrimalOptimal_iff {P : SymmSDP L N} {X : Matrix N N ℝ} :
    P.IsPrimalOptimal X ↔
      P.IsPrimalFeasible X ∧ ∀ X' : Matrix N N ℝ, P.IsPrimalFeasible X' →
        P.primalObjective X ≤ P.primalObjective X' := .rfl

/-- Every primal optimal matrix is primal feasible. -/
theorem IsPrimalOptimal.isPrimalFeasible {P : SymmSDP L N} {X : Matrix N N ℝ}
    (hX : P.IsPrimalOptimal X) : P.IsPrimalFeasible X := hX.1

/-- A primal optimal matrix minimizes `P.primalObjective` over all primal feasible matrices. -/
theorem IsPrimalOptimal.le {P : SymmSDP L N} {X X' : Matrix N N ℝ}
    (hX : P.IsPrimalOptimal X) (hX' : P.IsPrimalFeasible X') :
    P.primalObjective X ≤ P.primalObjective X' := hX.2 X' hX'

/-- Primal optimality is equivalent to primal feasibility together with attainment of
`P.primalOptVal`. -/
theorem isPrimalOptimal_iff_primalOptVal_eq {P : SymmSDP L N} {X : Matrix N N ℝ} :
    P.IsPrimalOptimal X ↔
      P.IsPrimalFeasible X ∧ P.primalOptVal = (P.primalObjective X : EReal) := by
  rw [isPrimalOptimal_iff]
  refine ⟨fun ⟨hX, hle⟩ ↦ ⟨hX, le_antisymm (primalOptVal_le_of_mem hX)
    (le_primalOptVal_iff.mpr fun X' hX' ↦ EReal.coe_le_coe_iff.mpr (hle X' hX'))⟩,
    fun ⟨hX, heq⟩ ↦ ⟨hX, fun X' hX' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ primalOptVal_le_of_mem hX')⟩⟩

private lemma inner_costSymm_eq (P : SymmSDP L N) (hP : P.IsSymm)
    (X : Matrix.SymmFrobenius N) : inner ℝ (P.costSymm hP) X = P.primalObjective X.toMatrix :=
  (Matrix.SymmFrobenius.inner_eq_trace_mul _ _).trans rfl

end PrimalDefs

section DualDefs
variable {L N : Type*} [Fintype L]

/-- Dual objective value $\sum_{\ell \in L} b_\ell y_\ell$. -/
def dualObjective (P : SymmSDP L N) (y : L → ℝ) : ℝ := ∑ l : L, P.rhs l * y l

/-- Definitional formula for `SymmSDP.dualObjective`. -/
lemma dualObjective_def (P : SymmSDP L N) (y : L → ℝ) :
    P.dualObjective y = ∑ l : L, P.rhs l * y l := rfl

@[simp, grind =] lemma dualObjective_zero (P : SymmSDP L N) : P.dualObjective 0 = 0 := by
  simp [dualObjective_def]

@[simp, grind =] lemma dualObjective_add (P : SymmSDP L N) (y₁ y₂ : L → ℝ) :
    P.dualObjective (y₁ + y₂) = P.dualObjective y₁ + P.dualObjective y₂ := by
  simp [dualObjective_def, mul_add, Finset.sum_add_distrib]

@[simp, grind =] lemma dualObjective_sub (P : SymmSDP L N) (y₁ y₂ : L → ℝ) :
    P.dualObjective (y₁ - y₂) = P.dualObjective y₁ - P.dualObjective y₂ := by
  simp [dualObjective_def, mul_sub, Finset.sum_sub_distrib]

@[simp, grind =] lemma dualObjective_neg (P : SymmSDP L N) (y : L → ℝ) :
    P.dualObjective (-y) = -P.dualObjective y := by
  simp [dualObjective_def, Finset.sum_neg_distrib]

@[simp, grind =] lemma dualObjective_smul (P : SymmSDP L N) (r : ℝ) (y : L → ℝ) :
    P.dualObjective (r • y) = r * P.dualObjective y := by
  simp only [dualObjective_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Dual slack matrix $C - \sum_{\ell \in L} y_\ell A_\ell$. -/
noncomputable def dualSlack (P : SymmSDP L N) (y : L → ℝ) : Matrix N N ℝ :=
  P.cost - ∑ l : L, y l • P.constraint l

/-- Definitional formula for `SymmSDP.dualSlack`. -/
lemma dualSlack_def (P : SymmSDP L N) (y : L → ℝ) :
    P.dualSlack y = P.cost - ∑ l : L, y l • P.constraint l := rfl

@[simp, grind =] lemma dualSlack_apply (P : SymmSDP L N) (y : L → ℝ) (i j : N) :
    P.dualSlack y i j = P.cost i j - ∑ l : L, y l * P.constraint l i j := by
  simp [dualSlack_def, Matrix.sum_apply]

@[simp, grind =] lemma dualSlack_zero (P : SymmSDP L N) : P.dualSlack 0 = P.cost := by
  simp [dualSlack_def]

/-- `P.dualSlack` preserves affine combinations `a • y₁ + b • y₂` with `a + b = 1`. -/
theorem dualSlack_affine_combo (P : SymmSDP L N) {y₁ y₂ : L → ℝ} {a b : ℝ} (hab : a + b = 1) :
    P.dualSlack (a • y₁ + b • y₂) = a • P.dualSlack y₁ + b • P.dualSlack y₂ := by
  ext i j
  simp only [dualSlack_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply]
  have hsum : ∑ l : L, (a * y₁ l + b * y₂ l) * P.constraint l i j =
      a * (∑ l : L, y₁ l * P.constraint l i j) + b * (∑ l : L, y₂ l * P.constraint l i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]
  calc P.cost i j - (a * ∑ l : L, y₁ l * P.constraint l i j +
        b * ∑ l : L, y₂ l * P.constraint l i j)
    _ = (a + b) * P.cost i j - (a * ∑ l : L, y₁ l * P.constraint l i j +
          b * ∑ l : L, y₂ l * P.constraint l i j) := by rw [hab, one_mul]
    _ = a * (P.cost i j - ∑ l : L, y₁ l * P.constraint l i j) +
          b * (P.cost i j - ∑ l : L, y₂ l * P.constraint l i j) := by ring

/-- When `P.IsSymm`, `P.dualSlack y` is symmetric for every `y : L → ℝ`. -/
theorem isSymm_dualSlack (P : SymmSDP L N) (hP : P.IsSymm) (y : L → ℝ) :
    (P.dualSlack y).IsSymm := by
  rw [dualSlack_def]
  refine hP.1.sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.transpose_smul, (hP.2 l).eq]

/-- Dual feasibility of `y : L → ℝ` for `P`. -/
def IsDualFeasible (P : SymmSDP L N) (y : L → ℝ) : Prop := (P.dualSlack y).PosSemidef

/-- Definitional equality for `SymmSDP.IsDualFeasible`. -/
lemma isDualFeasible_def (P : SymmSDP L N) (y : L → ℝ) :
    P.IsDualFeasible y = (P.dualSlack y).PosSemidef := rfl

@[simp, grind =] lemma isDualFeasible_iff {P : SymmSDP L N} {y : L → ℝ} :
    P.IsDualFeasible y ↔ (P.dualSlack y).PosSemidef := .rfl

/-- Unpacks `P.IsDualFeasible y` as `(P.dualSlack y).PosSemidef`. -/
theorem IsDualFeasible.posSemidef {P : SymmSDP L N} {y : L → ℝ} (hy : P.IsDualFeasible y) :
    (P.dualSlack y).PosSemidef := hy

/-- The dual feasible set of `P` is convex. -/
theorem convex_isDualFeasible (P : SymmSDP L N) :
    Convex ℝ {y : L → ℝ | P.IsDualFeasible y} := by
  rintro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isDualFeasible_iff, dualSlack_affine_combo P hab]
  exact (hy₁.smul ha).add (hy₂.smul hb)

/-- Strict dual feasibility (dual Slater point) of `y : L → ℝ` for `P`. -/
def IsStrictlyDualFeasible (P : SymmSDP L N) (y : L → ℝ) : Prop := (P.dualSlack y).PosDef

/-- Definitional equality for `SymmSDP.IsStrictlyDualFeasible`. -/
lemma isStrictlyDualFeasible_def (P : SymmSDP L N) (y : L → ℝ) :
    P.IsStrictlyDualFeasible y = (P.dualSlack y).PosDef := rfl

@[simp, grind =] lemma isStrictlyDualFeasible_iff {P : SymmSDP L N} {y : L → ℝ} :
    P.IsStrictlyDualFeasible y ↔ (P.dualSlack y).PosDef := .rfl

/-- Unpacks `P.IsStrictlyDualFeasible y` as `(P.dualSlack y).PosDef`. -/
theorem IsStrictlyDualFeasible.posDef {P : SymmSDP L N} {y : L → ℝ}
    (hy : P.IsStrictlyDualFeasible y) : (P.dualSlack y).PosDef := hy

/-- Every strictly dual feasible multiplier is dual feasible. -/
theorem IsStrictlyDualFeasible.isDualFeasible {P : SymmSDP L N} {y : L → ℝ}
    (hy : P.IsStrictlyDualFeasible y) : P.IsDualFeasible y := hy.posSemidef

/-- Set of dual objective values over all dual feasible vectors. -/
def dualObjectiveSet (P : SymmSDP L N) : Set ℝ :=
  P.dualObjective '' {y : L → ℝ | P.IsDualFeasible y}

/-- Definitional set equality for `SymmSDP.dualObjectiveSet`. -/
lemma dualObjectiveSet_def (P : SymmSDP L N) :
    P.dualObjectiveSet = P.dualObjective '' {y : L → ℝ | P.IsDualFeasible y} := rfl

@[simp, grind =] lemma mem_dualObjectiveSet_iff {P : SymmSDP L N} {r : ℝ} :
    r ∈ P.dualObjectiveSet ↔ ∃ y : L → ℝ, P.IsDualFeasible y ∧ P.dualObjective y = r := .rfl

/-- Dual optimal value in `EReal` (`⊥` when dual infeasible). -/
noncomputable def dualOptVal (P : SymmSDP L N) : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) '' P.dualObjectiveSet)

/-- Definitional formula for `SymmSDP.dualOptVal`. -/
lemma dualOptVal_def (P : SymmSDP L N) :
    P.dualOptVal = sSup ((fun r : ℝ ↦ (r : EReal)) '' P.dualObjectiveSet) := rfl

/-- Universal upper-bound characterization of `SymmSDP.dualOptVal` in `EReal`. -/
theorem dualOptVal_le_iff {P : SymmSDP L N} {v : EReal} :
    P.dualOptVal ≤ v ↔ ∀ y : L → ℝ, P.IsDualFeasible y → (P.dualObjective y : EReal) ≤ v := by
  rw [dualOptVal_def, sSup_le_iff, Set.forall_mem_image, dualObjectiveSet_def,
    Set.forall_mem_image]
  rfl

/-- Every dual feasible multiplier lower-bounds `SymmSDP.dualOptVal`. -/
theorem le_dualOptVal_of_mem {P : SymmSDP L N} {y : L → ℝ} (hy : P.IsDualFeasible y) :
    (P.dualObjective y : EReal) ≤ P.dualOptVal :=
  le_sSup ⟨P.dualObjective y, ⟨y, hy, rfl⟩, rfl⟩

/-- Real dual optimal value `sSup P.dualObjectiveSet` (meaningful when nonempty and bounded
above). -/
noncomputable def dualValue (P : SymmSDP L N) : ℝ := sSup P.dualObjectiveSet

/-- Definitional formula for `SymmSDP.dualValue`. -/
lemma dualValue_def (P : SymmSDP L N) : P.dualValue = sSup P.dualObjectiveSet := rfl

/-- Every dual feasible multiplier lower-bounds `P.dualValue` when `P.dualObjectiveSet` is
bounded above. -/
theorem le_dualValue_of_mem {P : SymmSDP L N} (hb : BddAbove P.dualObjectiveSet)
    {y : L → ℝ} (hy : P.IsDualFeasible y) :
    P.dualObjective y ≤ P.dualValue :=
  le_csSup hb ⟨y, hy, rfl⟩

/-- Universal upper-bound characterization of `P.dualValue` when a dual feasible multiplier
exists and `P.dualObjectiveSet` is bounded above. -/
theorem dualValue_le_iff {P : SymmSDP L N} (hb : BddAbove P.dualObjectiveSet)
    {y₀ : L → ℝ} (hy₀ : P.IsDualFeasible y₀) {r : ℝ} :
    P.dualValue ≤ r ↔ ∀ y : L → ℝ, P.IsDualFeasible y → P.dualObjective y ≤ r := by
  rw [dualValue_def, csSup_le_iff hb ⟨P.dualObjective y₀, y₀, hy₀, rfl⟩,
    dualObjectiveSet_def, Set.forall_mem_image]
  rfl

/-- Predicate asserting that `y` is dual optimal for `P`. -/
def IsDualOptimal (P : SymmSDP L N) (y : L → ℝ) : Prop :=
  P.IsDualFeasible y ∧ ∀ y' : L → ℝ, P.IsDualFeasible y' → P.dualObjective y' ≤ P.dualObjective y

/-- Definitional equality for `SymmSDP.IsDualOptimal`. -/
lemma isDualOptimal_def (P : SymmSDP L N) (y : L → ℝ) :
    P.IsDualOptimal y =
      (P.IsDualFeasible y ∧ ∀ y' : L → ℝ, P.IsDualFeasible y' →
        P.dualObjective y' ≤ P.dualObjective y) := rfl

@[simp, grind =] lemma isDualOptimal_iff {P : SymmSDP L N} {y : L → ℝ} :
    P.IsDualOptimal y ↔
      P.IsDualFeasible y ∧ ∀ y' : L → ℝ, P.IsDualFeasible y' →
        P.dualObjective y' ≤ P.dualObjective y := .rfl

/-- Every dual optimal multiplier is dual feasible. -/
theorem IsDualOptimal.isDualFeasible {P : SymmSDP L N} {y : L → ℝ} (hy : P.IsDualOptimal y) :
    P.IsDualFeasible y := hy.1

/-- A dual optimal multiplier maximizes `P.dualObjective` over all dual feasible multipliers. -/
theorem IsDualOptimal.le {P : SymmSDP L N} {y y' : L → ℝ} (hy : P.IsDualOptimal y)
    (hy' : P.IsDualFeasible y') : P.dualObjective y' ≤ P.dualObjective y := hy.2 y' hy'

/-- Dual optimality is equivalent to dual feasibility together with attainment of `P.dualOptVal`. -/
theorem isDualOptimal_iff_dualOptVal_eq {P : SymmSDP L N} {y : L → ℝ} :
    P.IsDualOptimal y ↔
      P.IsDualFeasible y ∧ P.dualOptVal = (P.dualObjective y : EReal) := by
  rw [isDualOptimal_iff]
  refine ⟨fun ⟨hy, hle⟩ ↦ ⟨hy, le_antisymm
    (dualOptVal_le_iff.mpr fun y' hy' ↦ EReal.coe_le_coe_iff.mpr (hle y' hy'))
    (le_dualOptVal_of_mem hy)⟩,
    fun ⟨hy, heq⟩ ↦ ⟨hy, fun y' hy' ↦
      EReal.coe_le_coe_iff.mp (heq ▸ le_dualOptVal_of_mem hy')⟩⟩

private lemma inner_rhsVec_eq (P : SymmSDP L N) (y : EuclideanSpace ℝ L) :
    inner ℝ P.rhsVec y = P.dualObjective y.ofLp := by
  rw [PiLp.inner_apply, dualObjective_def]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [rhsVec_ofLp, RCLike.inner_apply, mul_comm]

end DualDefs

section ConicForm
variable {L N : Type*} [Fintype L] [Fintype N]

/-- Continuous `ℝ`-linear primal constraint operator
`Matrix.SymmFrobenius N →L[ℝ] EuclideanSpace ℝ L`. -/
noncomputable def primalMap (P : SymmSDP L N) :
    Matrix.SymmFrobenius N →L[ℝ] EuclideanSpace ℝ L :=
  LinearMap.toContinuousLinearMap
    { toFun X := WithLp.toLp 2 fun l ↦ Matrix.symmTraceInner (P.constraint l) X.toMatrix
      map_add' _ _ := by ext l; simp [Matrix.symmTraceInner_add_right]
      map_smul' _ _ := by ext l; simp [Matrix.symmTraceInner_smul_right] }

/-- Definitional formula for `SymmSDP.primalMap`. -/
lemma primalMap_def (P : SymmSDP L N) (X : Matrix.SymmFrobenius N) :
    P.primalMap X = WithLp.toLp 2 fun l ↦ Matrix.symmTraceInner (P.constraint l) X.toMatrix := rfl

@[simp, grind =] lemma primalMap_apply (P : SymmSDP L N) (X : Matrix.SymmFrobenius N) (l : L) :
    (P.primalMap X).ofLp l = Matrix.symmTraceInner (P.constraint l) X.toMatrix := rfl

/-- Explicit continuous `ℝ`-linear dual adjoint operator
`EuclideanSpace ℝ L →L[ℝ] Matrix.SymmFrobenius N`. -/
noncomputable def dualAdjoint (P : SymmSDP L N) (hP : P.IsSymm) :
    EuclideanSpace ℝ L →L[ℝ] Matrix.SymmFrobenius N :=
  LinearMap.toContinuousLinearMap
    { toFun y := ∑ l : L, y.ofLp l • Matrix.SymmFrobenius.ofIsSymm (P.constraint l) (hP.2 l)
      map_add' _ _ := by
        simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' _ _ := by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          Finset.smul_sum] }

/-- Definitional formula for `SymmSDP.dualAdjoint`. -/
lemma dualAdjoint_def (P : SymmSDP L N) (hP : P.IsSymm) (y : EuclideanSpace ℝ L) :
    P.dualAdjoint hP y =
      ∑ l : L, y.ofLp l • Matrix.SymmFrobenius.ofIsSymm (P.constraint l) (hP.2 l) := rfl

@[simp, grind =] lemma toMatrix_dualAdjoint (P : SymmSDP L N) (hP : P.IsSymm)
    (y : EuclideanSpace ℝ L) :
    (P.dualAdjoint hP y).toMatrix = ∑ l : L, y.ofLp l • P.constraint l := by
  rw [dualAdjoint_def, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm]

/-- The Hilbert adjoint of `P.primalMap` is `P.dualAdjoint hP`. -/
theorem primalMap_adjoint_eq_dualAdjoint (P : SymmSDP L N) (hP : P.IsSymm) :
    P.primalMap.adjoint = P.dualAdjoint hP := by
  apply ContinuousLinearMap.ext; intro y; apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply,
    Matrix.SymmFrobenius.inner_eq_symmTraceInner, toMatrix_dualAdjoint,
    Matrix.symmTraceInner_sum_right]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [primalMap_apply, Matrix.symmTraceInner_smul_right,
    Matrix.symmTraceInner_comm X.toMatrix (P.constraint l), RCLike.inner_apply, conj_trivial]

/-! ### Weak duality, complementary slackness, and Slater strong duality -/

/-- Exact duality gap identity for `SymmSDP`:
`P.primalObjective X - P.dualObjective y = Matrix.symmTraceInner (P.dualSlack y) X`. -/
theorem primalObjective_sub_dualObjective {P : SymmSDP L N} {X : Matrix N N ℝ} {y : L → ℝ}
    (hX : P.IsPrimalFeasible X) :
    P.primalObjective X - P.dualObjective y = Matrix.symmTraceInner (P.dualSlack y) X := by
  rw [primalObjective_def, dualObjective_def, dualSlack_def, Matrix.symmTraceInner_sub_left,
    Matrix.symmTraceInner_sum_left]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [Matrix.symmTraceInner_smul_left, hX.2 l, mul_comm]

/-- Pointwise weak duality for `SymmSDP`: `P.dualObjective y ≤ P.primalObjective X`. -/
theorem weak_duality {P : SymmSDP L N} {X : Matrix N N ℝ} {y : L → ℝ}
    (hX : P.IsPrimalFeasible X) (hy : P.IsDualFeasible y) :
    P.dualObjective y ≤ P.primalObjective X :=
  sub_nonneg.mp <| (primalObjective_sub_dualObjective hX).symm ▸ hy.symmTraceInner_nonneg hX.1

/-- Any dual feasible multiplier lower-bounds `P.primalObjectiveSet`. -/
theorem bddBelow_primalObjectiveSet {P : SymmSDP L N} {y : L → ℝ} (hy : P.IsDualFeasible y) :
    BddBelow P.primalObjectiveSet :=
  ⟨P.dualObjective y, by rintro _ ⟨X, hX, rfl⟩; exact weak_duality hX hy⟩

/-- Any primal feasible matrix upper-bounds `P.dualObjectiveSet`. -/
theorem bddAbove_dualObjectiveSet {P : SymmSDP L N} {X : Matrix N N ℝ}
    (hX : P.IsPrimalFeasible X) : BddAbove P.dualObjectiveSet :=
  ⟨P.primalObjective X, by rintro _ ⟨y, hy, rfl⟩; exact weak_duality hX hy⟩

/-- Unconditional weak duality in `EReal`: `P.dualOptVal ≤ P.primalOptVal`. -/
theorem dualOptVal_le_primalOptVal (P : SymmSDP L N) : P.dualOptVal ≤ P.primalOptVal :=
  dualOptVal_le_iff.mpr fun _ hy ↦
    le_primalOptVal_iff.mpr fun _ hx ↦ EReal.coe_le_coe_iff.mpr (weak_duality hx hy)

/-- Complementary slackness characterization for feasible `(X, y)`:
`P.primalObjective X = P.dualObjective y ↔ X * P.dualSlack y = 0`. -/
theorem primalObjective_eq_dualObjective_iff {P : SymmSDP L N} {X : Matrix N N ℝ} {y : L → ℝ}
    (hX : P.IsPrimalFeasible X) (hy : P.IsDualFeasible y) :
    P.primalObjective X = P.dualObjective y ↔ X * P.dualSlack y = 0 := by
  rw [← sub_eq_zero, primalObjective_sub_dualObjective hX, Matrix.symmTraceInner_comm,
    hX.1.symmTraceInner_eq_zero_iff_mul_eq_zero hy]

/-- Matrix-product complementary slackness from equality of primal and dual objective values. -/
theorem mul_dualSlack_eq_zero_of_eq {P : SymmSDP L N} {X : Matrix N N ℝ} {y : L → ℝ}
    (hX : P.IsPrimalFeasible X) (hy : P.IsDualFeasible y)
    (heq : P.primalObjective X = P.dualObjective y) :
    X * P.dualSlack y = 0 :=
  (primalObjective_eq_dualObjective_iff hX hy).mp heq

/-- **Symmetric SDP KKT complementary slackness theorem**: `(X, y)` is primal–dual optimal with
zero duality gap `P.primalOptVal = P.dualOptVal` if and only if `X` is primal feasible, `y` is
dual feasible, and the matrix product `X * P.dualSlack y` vanishes. -/
theorem isOptimal_and_eq_iff {P : SymmSDP L N} {X : Matrix N N ℝ} {y : L → ℝ} :
    (P.IsPrimalOptimal X ∧ P.IsDualOptimal y ∧ P.primalOptVal = P.dualOptVal) ↔
      (P.IsPrimalFeasible X ∧ P.IsDualFeasible y ∧ X * P.dualSlack y = 0) := by
  refine ⟨fun ⟨hxOpt, hyOpt, heq⟩ ↦ ?_, fun ⟨hx, hy, hcompl⟩ ↦ ?_⟩
  · obtain ⟨hx, hp⟩ := isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt
    obtain ⟨hy, hd⟩ := isDualOptimal_iff_dualOptVal_eq.mp hyOpt
    have hval : P.primalObjective X = P.dualObjective y :=
      EReal.coe_eq_coe_iff.mp (hp.symm.trans (heq.trans hd))
    exact ⟨hx, hy, mul_dualSlack_eq_zero_of_eq hx hy hval⟩
  · have hval : P.primalObjective X = P.dualObjective y :=
      (primalObjective_eq_dualObjective_iff hx hy).mpr hcompl
    have hxOpt : P.IsPrimalOptimal X :=
      ⟨hx, fun X' hX' ↦ hval.symm ▸ weak_duality hX' hy⟩
    have hyOpt : P.IsDualOptimal y :=
      ⟨hy, fun y' hy' ↦ hval ▸ weak_duality hx hy'⟩
    have hp := (isPrimalOptimal_iff_primalOptVal_eq.mp hxOpt).2
    have hd := (isDualOptimal_iff_dualOptVal_eq.mp hyOpt).2
    exact ⟨hxOpt, hyOpt, hp.trans ((congrArg (fun r : ℝ ↦ (r : EReal)) hval).trans hd.symm)⟩

private lemma primalOptVal_eq_cone (P : SymmSDP L N) (hP : P.IsSymm) :
    P.primalOptVal =
      (ProperCone.psdCone N).primalOptVal P.primalMap P.rhsVec (P.costSymm hP) := by
  rw [primalOptVal_def, ProperCone.primalOptVal_def]; congr 1; ext v; constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    refine ⟨Matrix.SymmFrobenius.ofIsSymm X hX.isSymm, ?_,
      congrArg ((↑) : ℝ → EReal) (inner_costSymm_eq P hP _)⟩
    rw [ProperCone.mem_primalFeasible_iff, ProperCone.mem_psdCone_iff]
    exact ⟨hX.1, by ext l; exact hX.2 l⟩
  · rintro ⟨X, hX, rfl⟩
    rw [ProperCone.mem_primalFeasible_iff, ProperCone.mem_psdCone_iff] at hX
    exact ⟨P.primalObjective X.toMatrix,
      ⟨X.toMatrix, ⟨hX.1, fun l ↦ congrArg (fun z : EuclideanSpace ℝ L ↦ z.ofLp l) hX.2⟩, rfl⟩,
      congrArg ((↑) : ℝ → EReal) (inner_costSymm_eq P hP X).symm⟩

private lemma dualOptVal_eq_cone (P : SymmSDP L N) (hP : P.IsSymm) :
    P.dualOptVal = (ProperCone.psdCone N).dualOptVal P.primalMap P.rhsVec (P.costSymm hP) := by
  rw [dualOptVal_def, ProperCone.dualOptVal_def]; congr 1; ext v; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨WithLp.toLp 2 y, ?_, congrArg ((↑) : ℝ → EReal) (inner_rhsVec_eq P (WithLp.toLp 2 y))⟩
    rwa [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone,
      ProperCone.mem_psdCone_iff, primalMap_adjoint_eq_dualAdjoint P hP, map_sub,
      toMatrix_dualAdjoint, toMatrix_costSymm, ← dualSlack_def]
  · rintro ⟨y, hy, rfl⟩
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone,
      ProperCone.mem_psdCone_iff, primalMap_adjoint_eq_dualAdjoint P hP, map_sub,
      toMatrix_dualAdjoint, toMatrix_costSymm, ← dualSlack_def] at hy
    exact ⟨P.dualObjective y.ofLp, ⟨y.ofLp, hy, rfl⟩,
      congrArg ((↑) : ℝ → EReal) (inner_rhsVec_eq P y).symm⟩

private lemma hasDualSlater_of_strictlyDualFeasible {P : SymmSDP L N} (hP : P.IsSymm)
    {y : L → ℝ} (hy : P.IsStrictlyDualFeasible y) :
    (ProperCone.psdCone N).HasDualSlater P.primalMap (P.costSymm hP) := by
  refine ProperCone.hasDualSlater_iff.mpr ⟨WithLp.toLp 2 y, ?_⟩
  rwa [ProperCone.innerDual_psdCone, ProperCone.mem_interior_psdCone_iff,
    primalMap_adjoint_eq_dualAdjoint P hP, map_sub, toMatrix_dualAdjoint, toMatrix_costSymm,
    ← dualSlack_def]

/-- **Symmetric SDP Slater strong duality** (in `EReal`): strict dual feasibility guarantees
zero conic duality gap `P.dualOptVal = P.primalOptVal`. -/
theorem dualOptVal_eq_primalOptVal_of_slater {P : SymmSDP L N} (hP : P.IsSymm)
    {y : L → ℝ} (hy : P.IsStrictlyDualFeasible y) : P.dualOptVal = P.primalOptVal := by
  rw [dualOptVal_eq_cone P hP, primalOptVal_eq_cone P hP]
  exact (hasDualSlater_of_strictlyDualFeasible hP hy).dualOptVal_eq_primalOptVal

/-- **Symmetric SDP Slater primal attainment** under finite dual value: strict dual feasibility
together with `P.dualOptVal < ⊤` yields a primal optimal matrix attaining `P.dualOptVal`. -/
theorem exists_primalOptimal_of_slater {P : SymmSDP L N} (hP : P.IsSymm)
    {y : L → ℝ} (hy : P.IsStrictlyDualFeasible y) (hfin : P.dualOptVal < ⊤) :
    ∃ X : Matrix N N ℝ, P.IsPrimalOptimal X ∧ (P.primalObjective X : EReal) = P.dualOptVal := by
  have hD := hasDualSlater_of_strictlyDualFeasible hP hy
  rw [dualOptVal_eq_cone P hP] at hfin ⊢
  obtain ⟨X, hXopt, hXeq⟩ := hD.exists_isPrimalOptimal_of_dualOptVal_lt_top hfin
  rw [ProperCone.isPrimalOptimal_iff, ProperCone.mem_primalFeasible_iff,
    ProperCone.mem_psdCone_iff] at hXopt
  refine ⟨X.toMatrix, ⟨⟨hXopt.1.1, fun l ↦
    congrArg (fun z : EuclideanSpace ℝ L ↦ z.ofLp l) hXopt.1.2⟩, fun X' hX' ↦ ?_⟩,
    (congrArg ((↑) : ℝ → EReal) (inner_costSymm_eq P hP X).symm).trans hXeq⟩
  let X's := Matrix.SymmFrobenius.ofIsSymm X' hX'.isSymm
  have hle := hXopt.2 X's (by
    rw [ProperCone.mem_primalFeasible_iff, ProperCone.mem_psdCone_iff]
    exact ⟨hX'.1, by ext l; exact hX'.2 l⟩)
  rwa [inner_costSymm_eq P hP X, inner_costSymm_eq P hP X's] at hle

/-- **Real-valued symmetric SDP Slater strong duality** and primal attainment: if `P` is
symmetric, primal feasible, and strictly dual feasible, then `P.dualValue = P.primalValue` and
some primal feasible matrix attains `P.primalValue`. -/
theorem dualValue_eq_primalValue_of_slater {P : SymmSDP L N} (hP : P.IsSymm)
    {X₀ : Matrix N N ℝ} (hX₀ : P.IsPrimalFeasible X₀)
    {y₀ : L → ℝ} (hy₀ : P.IsStrictlyDualFeasible y₀) :
    P.dualValue = P.primalValue ∧
      ∃ X : Matrix N N ℝ, P.IsPrimalFeasible X ∧ P.primalObjective X = P.primalValue := by
  have hfin : P.dualOptVal < ⊤ := lt_of_le_of_lt
    (dualOptVal_le_iff.mpr fun y hy ↦ EReal.coe_le_coe_iff.mpr (weak_duality hX₀ hy))
    (EReal.coe_lt_top (P.primalObjective X₀))
  obtain ⟨X, hXopt, hXeq⟩ := exists_primalOptimal_of_slater hP hy₀ hfin
  have hpVal : P.primalValue = P.primalObjective X :=
    le_antisymm (primalValue_le_of_mem (bddBelow_primalObjectiveSet hy₀.isDualFeasible) hXopt.1)
      ((le_primalValue_iff (bddBelow_primalObjectiveSet hy₀.isDualFeasible) hXopt.1).mpr
        fun X' hX' ↦ hXopt.le hX')
  have hdVal : P.dualValue = P.primalObjective X := by
    refine le_antisymm
      ((dualValue_le_iff (bddAbove_dualObjectiveSet hXopt.1) hy₀.isDualFeasible).mpr
        fun y hy ↦ weak_duality hXopt.1 hy) ?_
    by_contra hlt; push Not at hlt
    have hsup : P.dualOptVal ≤ (P.dualValue : EReal) := dualOptVal_le_iff.mpr fun y hy ↦
      EReal.coe_le_coe_iff.mpr (le_dualValue_of_mem (bddAbove_dualObjectiveSet hXopt.1) hy)
    rw [← hXeq, EReal.coe_le_coe_iff] at hsup; linarith
  exact ⟨hdVal.trans hpVal.symm, X, hXopt.1, hpVal.symm⟩

end ConicForm

/-! ### Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `2 × 2` real symmetric SDP with indefinite off-diagonal cost `[[0, 1], [1, 0]]`,
diagonal constraints `A₀ = -E₀₀`, `A₁ = -E₁₁`, and `b = (-1, -1)`. -/
def slaterWitnessSDP : SymmSDP (Fin 2) (Fin 2) where
  cost := Matrix.of fun i j ↦ if i = j then 0 else 1
  constraint
    | 0 => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -1 else 0
    | 1 => Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 0
  rhs := ![-1, -1]

/-- Primal optimal matrix `[[1, -1], [-1, 1]]` for `SymmSDP.slaterWitnessSDP`. -/
def slaterWitnessPrimalOpt : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec ![1, -1] ![1, -1]

/-- **Non-vacuity witness** on `Fin 2`: `SymmSDP.slaterWitnessSDP` is symmetric, admits both
primal feasible matrices and the strictly dual feasible point `![2, 2]`, satisfies
`dualValue = primalValue = -2` (by `SymmSDP.dualValue_eq_primalValue_of_slater`), and attains its
primal–dual optima at `slaterWitnessPrimalOpt` and `![1, 1]` with zero complementary slackness
product. -/
theorem slaterWitnessSDP_strong_duality :
    slaterWitnessSDP.IsSymm ∧
      slaterWitnessSDP.IsStrictlyDualFeasible ![2, 2] ∧
      slaterWitnessSDP.IsPrimalOptimal slaterWitnessPrimalOpt ∧
      slaterWitnessSDP.IsDualOptimal ![1, 1] ∧
      slaterWitnessSDP.dualValue = slaterWitnessSDP.primalValue ∧
      slaterWitnessSDP.primalValue = -2 ∧
      slaterWitnessSDP.dualValue = -2 ∧
      slaterWitnessPrimalOpt * slaterWitnessSDP.dualSlack ![1, 1] = 0 := by
  have hP : slaterWitnessSDP.IsSymm := by
    refine ⟨?_, fun l ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [slaterWitnessSDP]
    · ext i j; fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [slaterWitnessSDP]
  have hXfeas : slaterWitnessSDP.IsPrimalFeasible slaterWitnessPrimalOpt := by
    refine ⟨?_, fun l ↦ ?_⟩
    · rw [slaterWitnessPrimalOpt, ← star_trivial (![1, -1] : Fin 2 → ℝ)]
      exact Matrix.posSemidef_vecMulVec_self_star (![1, -1] : Fin 2 → ℝ)
    · fin_cases l <;>
        simp [slaterWitnessSDP, slaterWitnessPrimalOpt, Matrix.symmTraceInner_def,
          Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hSlater : slaterWitnessSDP.IsStrictlyDualFeasible ![2, 2] := by
    have hH : (slaterWitnessSDP.dualSlack ![2, 2]).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (slaterWitnessSDP.isSymm_dualSlack hP ![2, 2])
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h0
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h0])
    have hq : star v ⬝ᵥ (slaterWitnessSDP.dualSlack ![2, 2]).mulVec v =
        (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, dualSlack_apply,
        slaterWitnessSDP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      ring
    rw [hq]
    rcases hv01 with h0 | h1
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h0)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos
        (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero h1)
  have hyFeas : slaterWitnessSDP.IsDualFeasible ![1, 1] := by
    have heq : slaterWitnessSDP.dualSlack ![1, 1] =
        Matrix.vecMulVec ![1, 1] (star ![1, 1]) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [slaterWitnessSDP, Matrix.vecMulVec_apply, Fin.sum_univ_two]
    rw [isDualFeasible_iff, heq]
    exact Matrix.posSemidef_vecMulVec_self_star ![1, 1]
  have hcompl : slaterWitnessPrimalOpt * slaterWitnessSDP.dualSlack ![1, 1] = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [slaterWitnessPrimalOpt, slaterWitnessSDP, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hXopt, hyOpt, _⟩ :=
    isOptimal_and_eq_iff.mpr ⟨hXfeas, hyFeas, hcompl⟩
  have hstrong := (slaterWitnessSDP.dualValue_eq_primalValue_of_slater hP hXfeas hSlater).1
  have hpObj : slaterWitnessSDP.primalObjective slaterWitnessPrimalOpt = -2 := by
    simp [primalObjective_def, slaterWitnessSDP, slaterWitnessPrimalOpt,
      Matrix.symmTraceInner_def, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hpVal : slaterWitnessSDP.primalValue = -2 := by
    rw [← hpObj]
    exact le_antisymm
      (primalValue_le_of_mem (bddBelow_primalObjectiveSet hyFeas) hXfeas)
      ((le_primalValue_iff (bddBelow_primalObjectiveSet hyFeas) hXfeas).mpr
        fun X' hX' ↦ hXopt.le hX')
  have hdVal : slaterWitnessSDP.dualValue = -2 := hstrong.trans hpVal
  exact ⟨hP, hSlater, hXopt, hyOpt, hstrong, hpVal, hdVal, hcompl⟩

/-- Concrete `2 × 2` boundary symmetric SDP with `C = E₀₀`, single constraint `A₀ = E₀₁ + E₁₀`,
and `b₀ = 2`. -/
def boundaryWitnessSDP : SymmSDP (Fin 1) (Fin 2) where
  cost := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  constraint := fun _ ↦ Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  rhs := fun _ ↦ 2

/-- **Boundary-Slater sharpness witness** on `Fin 2`: `SymmSDP.boundaryWitnessSDP` is symmetric,
both primal and dual feasible sets are nonempty (`y = 0` is boundary dual feasible),
`dualValue = primalValue = 0`, yet `IsStrictlyDualFeasible` fails for every multiplier `y` and no
primal feasible matrix attains the optimal value `0`. -/
theorem boundaryWitnessSDP_slater_sharpness :
    boundaryWitnessSDP.IsSymm ∧
      boundaryWitnessSDP.IsPrimalFeasible (Matrix.vecMulVec ![1, 1] ![1, 1]) ∧
      boundaryWitnessSDP.IsDualFeasible 0 ∧
      (¬ ∃ y : Fin 1 → ℝ, boundaryWitnessSDP.IsStrictlyDualFeasible y) ∧
      boundaryWitnessSDP.dualValue = 0 ∧
      boundaryWitnessSDP.primalValue = 0 ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℝ,
        boundaryWitnessSDP.IsPrimalFeasible X → 0 < boundaryWitnessSDP.primalObjective X) ∧
      (¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ, boundaryWitnessSDP.IsPrimalOptimal X) := by
  have hP : boundaryWitnessSDP.IsSymm := by
    refine ⟨?_, fun l ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [boundaryWitnessSDP]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [boundaryWitnessSDP]
  have hX₀ : boundaryWitnessSDP.IsPrimalFeasible (Matrix.vecMulVec ![1, 1] ![1, 1]) := by
    refine ⟨?_, fun l ↦ ?_⟩
    · rw [← star_trivial (![1, 1] : Fin 2 → ℝ)]
      exact Matrix.posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ)
    · fin_cases l
      simp [boundaryWitnessSDP, Matrix.symmTraceInner_def, Matrix.trace, Matrix.mul_apply,
        Fin.sum_univ_two]
      norm_num
  have hy₀ : boundaryWitnessSDP.IsDualFeasible 0 := by
    rw [isDualFeasible_iff, dualSlack_zero]
    have hcost : boundaryWitnessSDP.cost = Matrix.vecMulVec ![1, 0] (star ![1, 0]) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [boundaryWitnessSDP, Matrix.vecMulVec_apply]
    rw [hcost]
    exact Matrix.posSemidef_vecMulVec_self_star ![1, 0]
  have hNoSlater : ¬ ∃ y : Fin 1 → ℝ, boundaryWitnessSDP.IsStrictlyDualFeasible y := by
    rintro ⟨y, hpd⟩
    let e₁ : Fin 2 → ℝ := ![0, 1]
    have he₁ : e₁ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 1)
    have hpos := hpd.dotProduct_mulVec_pos he₁
    have hzero : star e₁ ⬝ᵥ (boundaryWitnessSDP.dualSlack y).mulVec e₁ = 0 := by
      simp [e₁, boundaryWitnessSDP, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    linarith
  have hPos : ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
      boundaryWitnessSDP.IsPrimalFeasible X → 0 < boundaryWitnessSDP.primalObjective X := by
    intro X hX
    have hsym : X 1 0 = X 0 1 := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun hX.1.isHermitian.eq 0) 1
    have h01 : X 0 1 = 1 := by
      have htr := hX.2 0
      simp only [Matrix.symmTraceInner_def, boundaryWitnessSDP, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, ne_eq] at htr
      norm_num [hsym] at htr
      linarith
    have h00_nonneg : 0 ≤ X 0 0 := hX.1.diag_nonneg
    have h11_nonneg : 0 ≤ X 1 1 := hX.1.diag_nonneg
    have hobj : boundaryWitnessSDP.primalObjective X = X 0 0 := by
      simp [primalObjective_def, Matrix.symmTraceInner_def, boundaryWitnessSDP, Matrix.trace,
        Matrix.mul_apply, Fin.sum_univ_two]
    rw [hobj]
    refine lt_of_le_of_ne h00_nonneg fun h00 ↦ ?_
    let v : Fin 2 → ℝ := ![X 1 1 + 1, -1]
    have hq := hX.1.dotProduct_mulVec_nonneg v
    have hval : star v ⬝ᵥ X.mulVec v = -X 1 1 - 2 := by
      simp only [v, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, ← h00, h01, hsym]
      ring
    linarith
  have hEps : ∀ ε : ℝ, 0 < ε →
      ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
        boundaryWitnessSDP.IsPrimalFeasible X ∧ boundaryWitnessSDP.primalObjective X = ε := by
    intro ε hε
    let Xε : Matrix (Fin 2) (Fin 2) ℝ := ε⁻¹ • Matrix.vecMulVec ![ε, 1] ![ε, 1]
    refine ⟨Xε, ⟨?_, fun l ↦ ?_⟩, ?_⟩
    · dsimp only [Xε]
      rw [← star_trivial (![ε, 1] : Fin 2 → ℝ)]
      exact (Matrix.posSemidef_vecMulVec_self_star (![ε, 1] : Fin 2 → ℝ)).smul
        (inv_nonneg.mpr hε.le)
    · fin_cases l
      simp only [Xε, Matrix.symmTraceInner_def, boundaryWitnessSDP, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ne_eq]
      norm_num
      have hne : ε ≠ 0 := hε.ne'
      field_simp
      ring
    · simp only [primalObjective_def, Xε, Matrix.symmTraceInner_def, boundaryWitnessSDP,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.vecMulVec_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
      have hne : ε ≠ 0 := hε.ne'
      field_simp
  have hpVal : boundaryWitnessSDP.primalValue = 0 := by
    refine le_antisymm ?_
      ((le_primalValue_iff (bddBelow_primalObjectiveSet hy₀) hX₀).mpr fun X hX ↦ (hPos X hX).le)
    by_contra hgt; push Not at hgt
    obtain ⟨X, hXfeas, hXobj⟩ := hEps (boundaryWitnessSDP.primalValue / 2) (half_pos hgt)
    have hle := primalValue_le_of_mem (bddBelow_primalObjectiveSet hy₀) hXfeas
    linarith
  have hdVal : boundaryWitnessSDP.dualValue = 0 := by
    refine le_antisymm ?_ ?_
    · refine (dualValue_le_iff (bddAbove_dualObjectiveSet hX₀) hy₀).mpr fun y hy ↦ ?_
      by_contra hgt; push Not at hgt
      obtain ⟨X, hXfeas, hXobj⟩ := hEps (boundaryWitnessSDP.dualObjective y / 2) (half_pos hgt)
      linarith [weak_duality hXfeas hy]
    · have h0 : boundaryWitnessSDP.dualObjective 0 = 0 := boundaryWitnessSDP.dualObjective_zero
      rw [← h0]
      exact le_dualValue_of_mem (bddAbove_dualObjectiveSet hX₀) hy₀
  have hNoOpt : ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℝ, boundaryWitnessSDP.IsPrimalOptimal X := by
    rintro ⟨X, hXopt⟩
    have hpos := hPos X hXopt.isPrimalFeasible
    obtain ⟨X', hX'feas, hX'obj⟩ := hEps (boundaryWitnessSDP.primalObjective X / 2) (half_pos hpos)
    linarith [hXopt.le hX'feas]
  exact ⟨hP, hX₀, hy₀, hNoSlater, hdVal, hpVal, hPos, hNoOpt⟩

end Witnesses

end SymmSDP

end Optimization
