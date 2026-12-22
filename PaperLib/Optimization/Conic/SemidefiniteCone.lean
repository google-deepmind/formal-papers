module

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Matrix.Order

/-!
# Positive Semidefinite Cones, Fejér Self-Duality, Spectral Projections, and Arrow LMIs

Building on `Matrix.SymmFrobenius`, this module develops the positive semidefinite proper cone
`ProperCone.psdCone n`, Fejér self-duality and positive-definite interior characterization, the
Moreau–Eckart–Young Frobenius spectral projection onto `ProperCone.psdCone n`, and the
Schur-complement block arrow matrix linear matrix inequality:

1. **Positive semidefinite cone and Fejér self-duality**: `ProperCone.psdCone n`,
   `ProperCone.innerDual_psdCone`, `ProperCone.isSelfDual_psdCone`, `ProperCone.isRegular_psdCone`,
   zero-pairing product orthogonality `ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone`,
   and positive-definite interior `ProperCone.mem_interior_psdCone_iff`.
2. **Moreau–Eckart–Young Frobenius spectral projection**: spectral modulus
   `Matrix.SymmFrobenius.absSymm`, positive and negative parts `Matrix.SymmFrobenius.posPart` and
   `Matrix.SymmFrobenius.negPart`, and exact metric projection formulas
   `ProperCone.psdCone_proj_eq_posPart` and `ProperCone.polar_psdCone_proj_eq_negPart`.
3. **Schur-complement arrow matrix LMI**: block arrow symmetric matrices `Matrix.arrowSymm t x` on
   `Unit ⊕ n`, continuous linear embedding `Matrix.arrowSymmCLM`, Frobenius norm identity
   `Matrix.norm_arrowSymm_sq`, and `PosSemidef` (`‖x‖ ≤ t`) / `PosDef` (`‖x‖ < t`) equivalences.
4. **Nontrivial `Fin 2` witnesses**: positive-definite interior, rank-one boundary, indefinite
   spectral-projection, and Pythagorean arrow-matrix witnesses on `Fin 2`.

## Main declarations

- `ProperCone.psdCone`, `ProperCone.innerDual_psdCone`, `ProperCone.isSelfDual_psdCone`,
  `ProperCone.isRegular_psdCone`, `ProperCone.mem_interior_psdCone_iff`,
  `ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone`.
- `Matrix.SymmFrobenius.absSymm`, `Matrix.SymmFrobenius.posPart`, `Matrix.SymmFrobenius.negPart`,
  `ProperCone.psdCone_proj_eq_posPart`, `ProperCone.polar_psdCone_proj_eq_negPart`.
- `Matrix.arrowSymm`, `Matrix.arrowSymmLinearMap`, `Matrix.arrowSymmCLM`,
  `Matrix.posSemidef_toMatrix_arrowSymm_iff`, `Matrix.posDef_toMatrix_arrowSymm_iff`,
  `Matrix.norm_arrowSymm_sq`.

## References

* Victor Magron, Jie Wang, *SONC Optimization and Exact Nonnegativity Certificates via
  Second-Order Cone Programming*, arXiv:2012.07903 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Positive semidefinite cone, Fejér self-duality, and positive-definite interior -/

namespace ProperCone

/-- The positive semidefinite proper cone $\mathbb{S}_+^n = \{X \in \mathbb{S}^n : X \succeq 0\}$ in
`Matrix.SymmFrobenius n`. -/
noncomputable def psdCone (n : Type*) [Fintype n] : ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {X | X.toMatrix.PosSemidef}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, map_add] at hX hY ⊢
    exact hX.add hY
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact Matrix.PosSemidef.zero
  smul_mem' c {X} hX := by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    change ((c : ℝ) • X).toMatrix.PosSemidef
    rw [map_smul]
    exact hX.smul c.val_nonneg
  isClosed' := isClosed_setOfPred_posSemidef.preimage Matrix.SymmFrobenius.continuous_toMatrix

/-- Definitional carrier equality for `ProperCone.psdCone n`. -/
lemma psdCone_def (n : Type*) [Fintype n] :
    (psdCone n : Set (Matrix.SymmFrobenius n)) = {X | X.toMatrix.PosSemidef} := rfl

section PsdCone
variable {n : Type*} [Fintype n]

/-- Membership in `ProperCone.psdCone n` means positive semidefiniteness of `X.toMatrix`. -/
@[simp, grind =] lemma mem_psdCone_iff {X : Matrix.SymmFrobenius n} :
    X ∈ psdCone n ↔ X.toMatrix.PosSemidef := .rfl

/-- Every rank-one symmetric outer product `outerSelf v` belongs to `ProperCone.psdCone n`. -/
theorem outerSelf_mem_psdCone (v : EuclideanSpace ℝ n) :
    Matrix.SymmFrobenius.outerSelf v ∈ psdCone n :=
  Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf v

/-- Every diagonal symmetric unit `symmSingle i i` belongs to `ProperCone.psdCone n`. -/
theorem symmSingle_self_mem_psdCone (i : n) :
    Matrix.SymmFrobenius.symmSingle i i ∈ psdCone n :=
  Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self i

/-- Nonnegativity of the Frobenius inner product on `ProperCone.psdCone n`. -/
theorem inner_nonneg_of_mem_psdCone {X S : Matrix.SymmFrobenius n}
    (hX : X ∈ psdCone n) (hS : S ∈ psdCone n) :
    0 ≤ inner ℝ X S := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
  exact hX.trace_mul_nonneg hS

/-- Complementary slackness for `ProperCone.psdCone n`: for `X, S ∈ psdCone n`, the scalar pairing
`inner ℝ X S` vanishes if and only if the matrix product `X.toMatrix * S.toMatrix` vanishes. -/
theorem inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone {X S : Matrix.SymmFrobenius n}
    (hX : X ∈ psdCone n) (hS : S ∈ psdCone n) :
    inner ℝ X S = 0 ↔ X.toMatrix * S.toMatrix = 0 := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
  exact hX.trace_mul_eq_zero_iff hS

/-- Reversed-product form of complementary slackness on `ProperCone.psdCone n`: for
`X, S ∈ psdCone n`, `inner ℝ X S = 0` iff `S.toMatrix * X.toMatrix = 0`. -/
theorem inner_eq_zero_iff_comm_mul_eq_zero_of_mem_psdCone {X S : Matrix.SymmFrobenius n}
    (hX : X ∈ psdCone n) (hS : S ∈ psdCone n) :
    inner ℝ X S = 0 ↔ S.toMatrix * X.toMatrix = 0 :=
  (inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX hS).trans (X.toMatrix_mul_eq_zero_comm S)

/-- **Fejér self-duality characterization** on `Matrix.SymmFrobenius n`: `A ∈ psdCone n` iff
`0 ≤ inner ℝ A B` for every `B ∈ psdCone n`. -/
theorem mem_psdCone_iff_forall_inner_nonneg {A : Matrix.SymmFrobenius n} :
    A ∈ psdCone n ↔ ∀ B ∈ psdCone n, 0 ≤ inner ℝ A B := by
  rw [mem_psdCone_iff, A.isSymm_toMatrix.posSemidef_iff_forall_trace_mul_nonneg]
  refine ⟨fun h B hB ↦ ?_, fun h B hB ↦ ?_⟩
  · rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
    exact h B.toMatrix hB
  · let Bs : Matrix.SymmFrobenius n :=
      Matrix.SymmFrobenius.ofIsSymm B (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian)
    have hBs : 0 ≤ inner ℝ A Bs := h Bs (mem_psdCone_iff.mpr hB)
    rwa [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hBs

end PsdCone

section PsdConeExplicit
variable (n : Type*) [Fintype n]

/-- **Fejér's theorem**: the inner dual cone of `ProperCone.psdCone n` in `Matrix.SymmFrobenius n`
is `ProperCone.psdCone n` itself. -/
@[simp] theorem innerDual_psdCone :
    ProperCone.innerDual (psdCone n : Set (Matrix.SymmFrobenius n)) = psdCone n := by
  ext A
  rw [mem_innerDual, mem_psdCone_iff_forall_inner_nonneg]
  exact forall_congr' fun B ↦ imp_congr_right fun _ ↦ by rw [real_inner_comm]

/-- `ProperCone.psdCone n` is self-dual in `Matrix.SymmFrobenius n`. -/
theorem isSelfDual_psdCone : (psdCone n).IsSelfDual :=
  isSelfDual_iff.mpr (innerDual_psdCone n)

/-- `ProperCone.psdCone n` is regular (both salient and solid) for every finite index type `n`. -/
theorem isRegular_psdCone : (psdCone n).IsRegular :=
  (isSelfDual_psdCone n).isRegular

/-- `ProperCone.psdCone n` is salient (pointed). -/
theorem isSalient_psdCone : (psdCone n).IsSalient :=
  (isRegular_psdCone n).isSalient

/-- `ProperCone.psdCone n` is solid (has nonempty topological interior). -/
theorem isSolid_psdCone : (psdCone n).IsSolid :=
  (isRegular_psdCone n).isSolid

end PsdConeExplicit

section PsdConeInterior
variable {n : Type*} [Fintype n]

/-- Membership in the polar cone `(psdCone n).polar` is equivalent to `-Y ∈ psdCone n`. -/
theorem mem_polar_psdCone_iff {Y : Matrix.SymmFrobenius n} :
    Y ∈ (psdCone n).polar ↔ -Y ∈ psdCone n := by
  rw [mem_polar_iff_neg_mem_innerDual, innerDual_psdCone]

/-- The topological interior of `ProperCone.psdCone n` in `Matrix.SymmFrobenius n` is the set of
positive definite symmetric matrices (for all `[Fintype n]`, including empty `n`). -/
@[simp] theorem mem_interior_psdCone_iff {X : Matrix.SymmFrobenius n} :
    X ∈ interior (psdCone n : Set (Matrix.SymmFrobenius n)) ↔ X.toMatrix.PosDef := by
  rw [mem_interior_iff_forall_innerDual_pos, innerDual_psdCone]
  refine ⟨fun h ↦ ?_, fun hX B hB hB0 ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos X.isHermitian_toMatrix fun x hx ↦ ?_
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hpos := h (Matrix.SymmFrobenius.outerSelf v) (outerSelf_mem_psdCone v)
      (Matrix.SymmFrobenius.outerSelf_eq_zero_iff.not.mpr hv)
    rwa [Matrix.SymmFrobenius.inner_outerSelf_right, WithLp.ofLp_toLp, ← star_trivial x] at hpos
  · classical
    open scoped MatrixOrder in
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
    let R := CFC.sqrt B.toMatrix
    have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B.toMatrix)).isHermitian
    have hRR : R * R = B.toMatrix := CFC.sqrt_mul_sqrt_self B.toMatrix hB.nonneg
    have hRne : R ≠ 0 := fun h0 ↦ hB0 <| Matrix.SymmFrobenius.toMatrix_eq_zero_iff.mp <| by
      rw [← hRR, h0, Matrix.mul_zero]
    have hex : ∃ i j : n, R j i ≠ 0 := by
      by_contra! hall
      exact hRne (Matrix.ext fun j i ↦ hall i j)
    obtain ⟨i₀, j₀, hij₀⟩ := hex
    have htr : (X.toMatrix * B.toMatrix).trace =
        ∑ i : n, (fun j ↦ R j i) ⬝ᵥ X.toMatrix.mulVec (fun j ↦ R j i) := by
      rw [← hRR, ← Matrix.mul_assoc, Matrix.trace_mul_cycle X.toMatrix R R]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hRi : ∀ j, R i j = R j i := fun j ↦ by
        simpa only [Matrix.conjTranspose_apply, star_trivial] using
          congrFun (congrFun hR j) i
      calc ∑ j : n, (∑ k : n, R i k * X.toMatrix k j) * R j i
        _ = ∑ k : n, R k i * ∑ j : n, X.toMatrix k j * R j i := by
            simp only [Finset.sum_mul, Finset.mul_sum, hRi]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [htr]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · simpa only [star_trivial] using hX.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ R j i)
    · have hci₀ : (fun j ↦ R j i₀) ≠ 0 := fun h0 ↦ hij₀ (congrFun h0 j₀)
      simpa only [star_trivial] using hX.dotProduct_mulVec_pos hci₀

end PsdConeInterior

end ProperCone

/-! ### Moreau–Eckart–Young Frobenius spectral projection onto `ProperCone.psdCone` -/

namespace Matrix.SymmFrobenius

section SpectralProjection
variable {n : Type*} [Fintype n]

/-- Spectral absolute value $|A| = (A^2)^{1/2} \in \mathbb{S}_+^n$ of
`A : Matrix.SymmFrobenius n`. -/
noncomputable def absSymm (A : SymmFrobenius n) : SymmFrobenius n := by
  classical
  open scoped MatrixOrder in
  exact ofIsSymm (CFC.sqrt (A.toMatrix * A.toMatrix))
    (Matrix.isHermitian_iff_isSymm.mp
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (A.toMatrix * A.toMatrix))).isHermitian)

open scoped MatrixOrder in
/-- Underlying matrix of `A.absSymm` equals `CFC.sqrt (A.toMatrix * A.toMatrix)`. -/
theorem toMatrix_absSymm (A : SymmFrobenius n) :
    let _ := Classical.decEq n
    A.absSymm.toMatrix = CFC.sqrt (A.toMatrix * A.toMatrix) := by
  classical
  dsimp only [absSymm]
  convert toMatrix_ofIsSymm (CFC.sqrt (A.toMatrix * A.toMatrix)) _

open scoped MatrixOrder in
/-- Definitional characterization of `Matrix.SymmFrobenius.absSymm` via `ofIsSymm` and
`CFC.sqrt`. -/
lemma absSymm_def (A : SymmFrobenius n) :
    let _ := Classical.decEq n
    A.absSymm = ofIsSymm (CFC.sqrt (A.toMatrix * A.toMatrix))
      (Matrix.isHermitian_iff_isSymm.mp
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (A.toMatrix * A.toMatrix))).isHermitian) :=
  toMatrix_injective (A.toMatrix_absSymm.trans (toMatrix_ofIsSymm _ _).symm)

/-- Positive spectral part $A_+ = \frac{1}{2}(A + |A|)$ of `A : Matrix.SymmFrobenius n`. -/
noncomputable def posPart (A : SymmFrobenius n) : SymmFrobenius n :=
  (1 / 2 : ℝ) • (A + A.absSymm)

/-- Definitional formula for `Matrix.SymmFrobenius.posPart`. -/
lemma posPart_def (A : SymmFrobenius n) : A.posPart = (1 / 2 : ℝ) • (A + A.absSymm) := rfl

/-- Negative spectral part $A_- = \frac{1}{2}(A - |A|)$ of `A : Matrix.SymmFrobenius n` (with
$A = A_+ + A_-$ and $-A_- \in \mathbb{S}_+^n$). -/
noncomputable def negPart (A : SymmFrobenius n) : SymmFrobenius n :=
  (1 / 2 : ℝ) • (A - A.absSymm)

/-- Definitional formula for `Matrix.SymmFrobenius.negPart`. -/
lemma negPart_def (A : SymmFrobenius n) : A.negPart = (1 / 2 : ℝ) • (A - A.absSymm) := rfl

private lemma cfcAbs_spec_aux (A : SymmFrobenius n) :
    Commute A.absSymm.toMatrix A.toMatrix ∧
      A.posPart.toMatrix.PosSemidef ∧ (-A.negPart).toMatrix.PosSemidef := by
  classical
  open scoped MatrixOrder in
  have habs : A.absSymm.toMatrix = CFC.abs A.toMatrix := by
    rw [A.toMatrix_absSymm, CFC.abs, Matrix.star_eq_conjTranspose, A.conjTranspose_toMatrix]
  refine ⟨?_, ?_, ?_⟩
  · rw [habs]
    have hN : IsStarNormal A.toMatrix :=
      ⟨by rw [Matrix.star_eq_conjTranspose, A.conjTranspose_toMatrix]⟩
    exact CFC.commute_abs_self A.toMatrix
  · have h2 : CFC.abs A.toMatrix + A.toMatrix = 2 • (A.toMatrix)⁺ :=
      CFC.abs_add_self A.toMatrix A.isHermitian_toMatrix.isSelfAdjoint
    have hpos : A.posPart.toMatrix = (A.toMatrix)⁺ := calc
      A.posPart.toMatrix = (1 / 2 : ℝ) • (A.toMatrix + CFC.abs A.toMatrix) := by
        rw [posPart_def, map_smul, map_add, habs]
      _ = (1 / 2 : ℝ) • (2 • (A.toMatrix)⁺) := by rw [add_comm, h2]
      _ = (A.toMatrix)⁺ := by module
    rw [hpos]
    exact Matrix.LE.le.posSemidef (CFC.posPart_nonneg A.toMatrix)
  · have h2 : CFC.abs A.toMatrix - A.toMatrix = 2 • (A.toMatrix)⁻ :=
      CFC.abs_sub_self A.toMatrix A.isHermitian_toMatrix.isSelfAdjoint
    have hneg : (-A.negPart).toMatrix = (A.toMatrix)⁻ := calc
      (-A.negPart).toMatrix = -((1 / 2 : ℝ) • (A.toMatrix - CFC.abs A.toMatrix)) := by
        rw [map_neg, negPart_def, map_smul, map_sub, habs]
      _ = (1 / 2 : ℝ) • (CFC.abs A.toMatrix - A.toMatrix) := by module
      _ = (1 / 2 : ℝ) • (2 • (A.toMatrix)⁻) := by rw [h2]
      _ = (A.toMatrix)⁻ := by module
    rw [hneg]
    exact Matrix.LE.le.posSemidef (CFC.negPart_nonneg A.toMatrix)

/-- The spectral absolute value `A.absSymm` belongs to `ProperCone.psdCone n`. -/
theorem absSymm_mem_psdCone (A : SymmFrobenius n) : A.absSymm ∈ ProperCone.psdCone n := by
  classical
  open scoped MatrixOrder in
  rw [ProperCone.mem_psdCone_iff, A.toMatrix_absSymm]
  exact Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (A.toMatrix * A.toMatrix))

/-- `A.absSymm.toMatrix` commutes with `A.toMatrix`. -/
theorem commute_toMatrix_absSymm (A : SymmFrobenius n) :
    Commute A.absSymm.toMatrix A.toMatrix :=
  (A.cfcAbs_spec_aux).1

/-- $|A|^2 = A^2$ in product form
`A.absSymm.toMatrix * A.absSymm.toMatrix = A.toMatrix * A.toMatrix`. -/
@[simp] theorem toMatrix_absSymm_mul_self (A : SymmFrobenius n) :
    A.absSymm.toMatrix * A.absSymm.toMatrix = A.toMatrix * A.toMatrix := by
  classical
  open scoped MatrixOrder in
  have hnn : 0 ≤ A.toMatrix * A.toMatrix := by
    simpa only [Matrix.nonneg_iff_posSemidef, A.conjTranspose_toMatrix] using
      Matrix.posSemidef_conjTranspose_mul_self A.toMatrix
  rw [A.toMatrix_absSymm, CFC.sqrt_mul_sqrt_self _ hnn]

/-- Decomposition `A.posPart + A.negPart = A`. -/
@[simp] theorem posPart_add_negPart (A : SymmFrobenius n) :
    A.posPart + A.negPart = A := by
  rw [posPart_def, negPart_def]
  module

/-- Difference identity `A.posPart - A.negPart = A.absSymm`. -/
theorem posPart_sub_negPart (A : SymmFrobenius n) :
    A.posPart - A.negPart = A.absSymm := by
  rw [posPart_def, negPart_def]
  module

/-- The positive spectral part `A.posPart` belongs to `ProperCone.psdCone n`. -/
theorem posPart_mem_psdCone (A : SymmFrobenius n) : A.posPart ∈ ProperCone.psdCone n :=
  ProperCone.mem_psdCone_iff.mpr (A.cfcAbs_spec_aux).2.1

/-- The negated negative spectral part `-A.negPart` belongs to `ProperCone.psdCone n`. -/
theorem neg_negPart_mem_psdCone (A : SymmFrobenius n) : -A.negPart ∈ ProperCone.psdCone n :=
  ProperCone.mem_psdCone_iff.mpr (A.cfcAbs_spec_aux).2.2

/-- `A.negPart` belongs to the polar cone `(ProperCone.psdCone n).polar`. -/
theorem negPart_mem_polar_psdCone (A : SymmFrobenius n) :
    A.negPart ∈ (ProperCone.psdCone n).polar :=
  ProperCone.mem_polar_psdCone_iff.mpr A.neg_negPart_mem_psdCone

/-- Matrix product orthogonality `A.posPart.toMatrix * A.negPart.toMatrix = 0`. -/
@[simp] theorem toMatrix_posPart_mul_toMatrix_negPart (A : SymmFrobenius n) :
    A.posPart.toMatrix * A.negPart.toMatrix = 0 := by
  rw [posPart_def, negPart_def, map_smul, map_smul, map_add, map_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmul : (A.toMatrix + A.absSymm.toMatrix) * (A.toMatrix - A.absSymm.toMatrix) = 0 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, A.commute_toMatrix_absSymm.eq,
      A.toMatrix_absSymm_mul_self]
    abel
  rw [hmul, smul_zero]

/-- Reversed matrix product orthogonality `A.negPart.toMatrix * A.posPart.toMatrix = 0`. -/
@[simp] theorem toMatrix_negPart_mul_toMatrix_posPart (A : SymmFrobenius n) :
    A.negPart.toMatrix * A.posPart.toMatrix = 0 :=
  (A.posPart.toMatrix_mul_eq_zero_comm A.negPart).mp A.toMatrix_posPart_mul_toMatrix_negPart

/-- Frobenius inner-product orthogonality `inner ℝ A.posPart A.negPart = 0`. -/
@[simp] theorem inner_posPart_negPart (A : SymmFrobenius n) :
    inner ℝ A.posPart A.negPart = 0 := by
  rw [inner_eq_trace_mul, toMatrix_posPart_mul_toMatrix_negPart, Matrix.trace_zero]

/-- On `ProperCone.psdCone n`, `absSymm` acts as the identity. -/
theorem absSymm_of_mem_psdCone {A : SymmFrobenius n} (hA : A ∈ ProperCone.psdCone n) :
    A.absSymm = A := by
  classical
  open scoped MatrixOrder in
  apply toMatrix_injective
  rw [A.toMatrix_absSymm]
  exact CFC.sqrt_mul_self A.toMatrix (ProperCone.mem_psdCone_iff.mp hA).nonneg

/-- The spectral absolute value of `0` is `0`. -/
@[simp] lemma absSymm_zero : (0 : SymmFrobenius n).absSymm = 0 :=
  absSymm_of_mem_psdCone (ProperCone.psdCone n).zero_mem

/-- The positive spectral part of `0` is `0`. -/
@[simp] lemma posPart_zero : (0 : SymmFrobenius n).posPart = 0 := by
  simp [posPart_def]

/-- The negative spectral part of `0` is `0`. -/
@[simp] lemma negPart_zero : (0 : SymmFrobenius n).negPart = 0 := by
  simp [negPart_def]

end SpectralProjection

end Matrix.SymmFrobenius

namespace ProperCone

section SpectralProjectionMoreau
variable {n : Type*} [Fintype n]

/-- **Moreau–Eckart–Young Frobenius projection theorem**: the metric projection of
`A : Matrix.SymmFrobenius n` onto `ProperCone.psdCone n` is its positive spectral part
`A.posPart`. -/
@[simp] theorem psdCone_proj_eq_posPart (A : Matrix.SymmFrobenius n) :
    (psdCone n).proj A = A.posPart :=
  ((eq_proj_and_polar_proj_iff (K := psdCone n) (z := A) (x := A.posPart) (y := A.negPart)).mpr
    ⟨A.posPart_mem_psdCone, A.negPart_mem_polar_psdCone, A.inner_posPart_negPart,
      A.posPart_add_negPart.symm⟩).1.symm

/-- Metric projection of `A : Matrix.SymmFrobenius n` onto the polar cone `(psdCone n).polar` is
its negative spectral part `A.negPart`. -/
@[simp] theorem polar_psdCone_proj_eq_negPart (A : Matrix.SymmFrobenius n) :
    (psdCone n).polar.proj A = A.negPart :=
  ((eq_proj_and_polar_proj_iff (K := psdCone n) (z := A) (x := A.posPart) (y := A.negPart)).mpr
    ⟨A.posPart_mem_psdCone, A.negPart_mem_polar_psdCone, A.inner_posPart_negPart,
      A.posPart_add_negPart.symm⟩).2.symm

/-- Frobenius distance from `A` to `ProperCone.psdCone n` equals `‖A.negPart‖`. -/
theorem norm_sub_psdCone_proj (A : Matrix.SymmFrobenius n) :
    ‖A - (psdCone n).proj A‖ = ‖A.negPart‖ := by
  rw [psdCone_proj_eq_posPart, eq_sub_of_add_eq' A.posPart_add_negPart]

end SpectralProjectionMoreau

end ProperCone

/-! ### Schur-complement arrow matrix LMI for Euclidean norm bounds -/

namespace Matrix

section ArrowDef
variable {n : Type*}

/-- The symmetric block arrow matrix $\mathrm{Arrow}(t, x) \in \mathbb{S}^{\mathrm{Unit} \oplus n}$
with `(inl (), inl ())`-entry `t`, border entries `x`, and `n × n` scalar block `t I`. -/
noncomputable def arrowSymm (t : ℝ) (x : EuclideanSpace ℝ n) : SymmFrobenius (Unit ⊕ n) := by
  classical
  exact SymmFrobenius.ofIsSymm
    (Matrix.of fun a b ↦ match a, b with
      | .inl (), .inl () => t
      | .inl (), .inr j => x.ofLp j
      | .inr i, .inl () => x.ofLp i
      | .inr i, .inr j => if i = j then t else 0)
    (by
      ext a b
      rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j
      · rfl
      · rfl
      · rfl
      · simp only [Matrix.transpose_apply, Matrix.of_apply]
        by_cases h : i = j <;> simp [h, eq_comm])

/-- Top-left entry `(inl (), inl ())` of `(Matrix.arrowSymm t x).toMatrix` equals `t`. -/
@[simp, grind =] lemma toMatrix_arrowSymm_inl_inl (t : ℝ) (x : EuclideanSpace ℝ n) :
    (arrowSymm t x).toMatrix (.inl ()) (.inl ()) = t := rfl

/-- Top-row border entry `(inl (), inr i)` of `(Matrix.arrowSymm t x).toMatrix` equals
`x.ofLp i`. -/
@[simp, grind =] lemma toMatrix_arrowSymm_inl_inr (t : ℝ) (x : EuclideanSpace ℝ n) (i : n) :
    (arrowSymm t x).toMatrix (.inl ()) (.inr i) = x.ofLp i := rfl

/-- Left-column border entry `(inr i, inl ())` of `(Matrix.arrowSymm t x).toMatrix` equals
`x.ofLp i`. -/
@[simp, grind =] lemma toMatrix_arrowSymm_inr_inl (t : ℝ) (x : EuclideanSpace ℝ n) (i : n) :
    (arrowSymm t x).toMatrix (.inr i) (.inl ()) = x.ofLp i := rfl

/-- Bottom-right block entry `(inr i, inr j)` of `(Matrix.arrowSymm t x).toMatrix` equals `t` on
the diagonal and `0` off the diagonal. -/
@[simp] lemma toMatrix_arrowSymm_inr_inr [DecidableEq n] (t : ℝ) (x : EuclideanSpace ℝ n)
    (i j : n) :
    (arrowSymm t x).toMatrix (.inr i) (.inr j) = if i = j then t else 0 := by
  simp only [arrowSymm, SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply]
  congr 1

/-- Diagonal entry `(inr i, inr i)` of `(Matrix.arrowSymm t x).toMatrix` equals `t`. -/
@[simp, grind =] lemma toMatrix_arrowSymm_inr_inr_self (t : ℝ) (x : EuclideanSpace ℝ n) (i : n) :
    (arrowSymm t x).toMatrix (.inr i) (.inr i) = t := by
  classical
  simp

/-- Off-diagonal entry `(inr i, inr j)` (`i ≠ j`) of `(Matrix.arrowSymm t x).toMatrix` is `0`. -/
lemma toMatrix_arrowSymm_inr_inr_of_ne (t : ℝ) (x : EuclideanSpace ℝ n) {i j : n} (hij : i ≠ j) :
    (arrowSymm t x).toMatrix (.inr i) (.inr j) = 0 := by
  classical
  simp [hij]

/-- `Matrix.arrowSymm 0 0` equals `0`. -/
@[simp] lemma arrowSymm_zero : arrowSymm (0 : ℝ) (0 : EuclideanSpace ℝ n) = 0 := by
  classical
  ext a b
  rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j
  · simp
  · simp
  · simp
  · by_cases hij : i = j <;> simp [hij]

/-- Additivity of `(t, x) ↦ Matrix.arrowSymm t x`. -/
theorem arrowSymm_add (t₁ t₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ n) :
    arrowSymm (t₁ + t₂) (x₁ + x₂) = arrowSymm t₁ x₁ + arrowSymm t₂ x₂ := by
  classical
  ext a b
  rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j
  · simp
  · simp
  · simp
  · by_cases hij : i = j <;> simp [hij]

/-- Real homogeneity of `(t, x) ↦ Matrix.arrowSymm t x`. -/
theorem arrowSymm_smul (r t : ℝ) (x : EuclideanSpace ℝ n) :
    arrowSymm (r * t) (r • x) = r • arrowSymm t x := by
  classical
  ext a b
  rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j
  · simp
  · simp
  · simp
  · by_cases hij : i = j <;> simp [hij]

/-- Negation compatibility of `(t, x) ↦ Matrix.arrowSymm t x`. -/
theorem arrowSymm_neg (t : ℝ) (x : EuclideanSpace ℝ n) :
    arrowSymm (-t) (-x) = -arrowSymm t x := by
  simpa only [neg_one_mul, neg_one_smul] using arrowSymm_smul (-1) t x

/-- Subtraction compatibility of `(t, x) ↦ Matrix.arrowSymm t x`. -/
theorem arrowSymm_sub (t₁ t₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ n) :
    arrowSymm (t₁ - t₂) (x₁ - x₂) = arrowSymm t₁ x₁ - arrowSymm t₂ x₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, arrowSymm_add, arrowSymm_neg, sub_eq_add_neg]

/-- Injectivity of `(t, x) ↦ Matrix.arrowSymm t x`. -/
theorem arrowSymm_injective {t₁ t₂ : ℝ} {x₁ x₂ : EuclideanSpace ℝ n}
    (h : arrowSymm t₁ x₁ = arrowSymm t₂ x₂) :
    t₁ = t₂ ∧ x₁ = x₂ := by
  refine ⟨?_, ?_⟩
  · have ht := congrFun (congrFun (congrArg SymmFrobenius.toMatrix h) (.inl ())) (.inl ())
    simpa only [toMatrix_arrowSymm_inl_inl] using ht
  · ext i
    have hi := congrFun (congrFun (congrArg SymmFrobenius.toMatrix h) (.inl ())) (.inr i)
    simpa only [toMatrix_arrowSymm_inl_inr] using hi

/-- `ℝ`-linear map `WithLp 2 (ℝ × EuclideanSpace ℝ n) →ₗ[ℝ] Matrix.SymmFrobenius (Unit ⊕ n)`
sending `(t, x)` to `Matrix.arrowSymm t x`. -/
noncomputable def arrowSymmLinearMap (n : Type*) :
    WithLp 2 (ℝ × EuclideanSpace ℝ n) →ₗ[ℝ] SymmFrobenius (Unit ⊕ n) where
  toFun z := arrowSymm z.fst z.snd
  map_add' z₁ z₂ := arrowSymm_add z₁.fst z₂.fst z₁.snd z₂.snd
  map_smul' r z := arrowSymm_smul r z.fst z.snd

/-- Definitional function equality for `Matrix.arrowSymmLinearMap n`. -/
lemma arrowSymmLinearMap_def (n : Type*) :
    ⇑(arrowSymmLinearMap n) = fun z ↦ arrowSymm z.fst z.snd := rfl

/-- Evaluation formula `arrowSymmLinearMap n z = arrowSymm z.fst z.snd`. -/
@[simp, grind =] lemma arrowSymmLinearMap_apply (z : WithLp 2 (ℝ × EuclideanSpace ℝ n)) :
    arrowSymmLinearMap n z = arrowSymm z.fst z.snd := rfl

/-- `Matrix.arrowSymmLinearMap n` is injective. -/
theorem arrowSymmLinearMap_injective : Function.Injective (arrowSymmLinearMap n) := by
  intro z₁ z₂ h
  obtain ⟨ht, hx⟩ := arrowSymm_injective h
  exact (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ n)).injective (Prod.ext ht hx)

end ArrowDef

section ArrowLMI
variable {n : Type*} [Fintype n]

/-- Quadratic form expansion of `Matrix.arrowSymm t x` on `w : Unit ⊕ n → ℝ`:
`w ⬝ᵥ (arrowSymm t x *ᵥ w) = t α² + 2 α ⟪x, v⟫ + t ‖v‖²`. -/
theorem dotProduct_toMatrix_arrowSymm_mulVec (t : ℝ) (x : EuclideanSpace ℝ n) (w : Unit ⊕ n → ℝ) :
    w ⬝ᵥ ((arrowSymm t x).toMatrix *ᵥ w) =
      t * w (.inl ()) ^ 2 +
        2 * w (.inl ()) * inner ℝ x (WithLp.toLp 2 fun i ↦ w (.inr i)) +
        t * ‖(WithLp.toLp 2 fun i ↦ w (.inr i) : EuclideanSpace ℝ n)‖ ^ 2 := by
  classical
  set α : ℝ := w (.inl ())
  set v : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ w (.inr i)
  have hinl : ((arrowSymm t x).toMatrix *ᵥ w) (.inl ()) = t * α + inner ℝ x v := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, toMatrix_arrowSymm_inl_inl,
      toMatrix_arrowSymm_inl_inr, α, v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      mul_comm (w _)]
  have hinr :
      ∀ i : n, ((arrowSymm t x).toMatrix *ᵥ w) (.inr i) = x.ofLp i * α + t * w (.inr i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, toMatrix_arrowSymm_inr_inl,
      toMatrix_arrowSymm_inr_inr, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      α]
  simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, hinl, hinr, EuclideanSpace.norm_sq_eq, v, Real.norm_eq_abs, sq_abs]
  have hxv : ∑ i : n, w (.inr i) * (x.ofLp i * α + t * w (.inr i)) =
      α * inner ℝ x v + t * ∑ i : n, w (.inr i) ^ 2 := by
    calc ∑ i : n, w (.inr i) * (x.ofLp i * α + t * w (.inr i))
      _ = (∑ i : n, α * (w (.inr i) * x.ofLp i)) + ∑ i : n, t * w (.inr i) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = α * (∑ i : n, w (.inr i) * x.ofLp i) + t * ∑ i : n, w (.inr i) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = α * inner ℝ x v + t * ∑ i : n, w (.inr i) ^ 2 := by
          simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [hxv]
  change α * (t * α + inner ℝ x v) + (α * inner ℝ x v + t * ∑ i : n, w (.inr i) ^ 2) = _
  ring

/-- **Schur-complement arrow matrix LMI (semidefinite form)**: `(Matrix.arrowSymm t x).toMatrix`
is positive semidefinite if and only if `‖x‖ ≤ t` (including `t = 0` and empty `n`). -/
@[simp, grind =] theorem posSemidef_toMatrix_arrowSymm_iff {t : ℝ} {x : EuclideanSpace ℝ n} :
    (arrowSymm t x).toMatrix.PosSemidef ↔ ‖x‖ ≤ t := by
  refine ⟨fun h ↦ ?_, fun hxt ↦ ?_⟩
  · have ht0 : 0 ≤ t := by
      let w₀ : Unit ⊕ n → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
      have h₀ := h.dotProduct_mulVec_nonneg w₀
      rw [star_trivial, dotProduct_toMatrix_arrowSymm_mulVec] at h₀
      have hv₀ : (WithLp.toLp 2 fun i ↦ w₀ (.inr i) : EuclideanSpace ℝ n) = 0 := by
        ext i; rfl
      rw [hv₀, inner_zero_right, norm_zero] at h₀
      simp only [w₀, Sum.elim_inl] at h₀
      linarith
    rcases eq_or_lt_of_le (norm_nonneg x) with hnx0 | hnx
    · linarith
    · let w₁ : Unit ⊕ n → ℝ := Sum.elim (fun _ ↦ 1) (fun i ↦ -(‖x‖⁻¹ * x.ofLp i))
      have h₁ := h.dotProduct_mulVec_nonneg w₁
      rw [star_trivial, dotProduct_toMatrix_arrowSymm_mulVec] at h₁
      have hv₁ : (WithLp.toLp 2 fun i ↦ w₁ (.inr i) : EuclideanSpace ℝ n) = -(‖x‖⁻¹ • x) := by
        ext i; simp [w₁]
      have hnorm₁ : ‖-(‖x‖⁻¹ • x : EuclideanSpace ℝ n)‖ = 1 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
          inv_mul_cancel₀ hnx.ne']
      have hinner₁ : inner ℝ x (-(‖x‖⁻¹ • x)) = -‖x‖ := by
        rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hnx.ne', one_mul]
      rw [hv₁, hnorm₁, hinner₁] at h₁
      simp only [w₁, Sum.elim_inl] at h₁
      linarith
  · have ht : 0 ≤ t := (norm_nonneg x).trans hxt
    refine PosSemidef.of_dotProduct_mulVec_nonneg (arrowSymm t x).isHermitian_toMatrix fun w ↦ ?_
    rw [star_trivial, dotProduct_toMatrix_arrowSymm_mulVec]
    set α : ℝ := w (.inl ())
    set v : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ w (.inr i)
    have hcs : |α * inner ℝ x v| ≤ t * (|α| * ‖v‖) := calc
      |α * inner ℝ x v| = |α| * |inner ℝ x v| := abs_mul α _
      _ ≤ |α| * (‖x‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (abs_nonneg α)
      _ ≤ |α| * (t * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxt (norm_nonneg v)) (abs_nonneg α)
      _ = t * (|α| * ‖v‖) := by ring
    have hlow : -t * (|α| * ‖v‖) ≤ α * inner ℝ x v := by
      linarith [(abs_le.mp hcs).1]
    have hsq : 0 ≤ t * (|α| - ‖v‖) ^ 2 := mul_nonneg ht (sq_nonneg _)
    have habs : |α| ^ 2 = α ^ 2 := sq_abs α
    nlinarith

/-- Membership of `Matrix.arrowSymm t x` in `ProperCone.psdCone (Unit ⊕ n)` is equivalent to the
second-order cone bound `‖x‖ ≤ t`. -/
theorem arrowSymm_mem_psdCone_iff {t : ℝ} {x : EuclideanSpace ℝ n} :
    arrowSymm t x ∈ ProperCone.psdCone (Unit ⊕ n) ↔ ‖x‖ ≤ t :=
  posSemidef_toMatrix_arrowSymm_iff

/-- **Schur-complement arrow matrix LMI (positive-definite form)**:
`(Matrix.arrowSymm t x).toMatrix` is positive definite if and only if `‖x‖ < t`. -/
@[simp, grind =] theorem posDef_toMatrix_arrowSymm_iff {t : ℝ} {x : EuclideanSpace ℝ n} :
    (arrowSymm t x).toMatrix.PosDef ↔ ‖x‖ < t := by
  refine ⟨fun h ↦ ?_, fun hxt ↦ ?_⟩
  · let w₀ : Unit ⊕ n → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    have hw₀ : w₀ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (.inl ()))
    have ht0 : 0 < t := by
      have h₀ := h.dotProduct_mulVec_pos hw₀
      rw [star_trivial, dotProduct_toMatrix_arrowSymm_mulVec] at h₀
      have hv₀ : (WithLp.toLp 2 fun i ↦ w₀ (.inr i) : EuclideanSpace ℝ n) = 0 := by ext i; rfl
      rw [hv₀, inner_zero_right, norm_zero] at h₀
      simp only [w₀, Sum.elim_inl] at h₀
      linarith
    rcases eq_or_lt_of_le (norm_nonneg x) with hnx0 | hnx
    · linarith
    · let w₁ : Unit ⊕ n → ℝ := Sum.elim (fun _ ↦ 1) (fun i ↦ -(‖x‖⁻¹ * x.ofLp i))
      have hw₁ : w₁ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (.inl ()))
      have h₁ := h.dotProduct_mulVec_pos hw₁
      rw [star_trivial, dotProduct_toMatrix_arrowSymm_mulVec] at h₁
      have hv₁ : (WithLp.toLp 2 fun i ↦ w₁ (.inr i) : EuclideanSpace ℝ n) = -(‖x‖⁻¹ • x) := by
        ext i; simp [w₁]
      have hnorm₁ : ‖-(‖x‖⁻¹ • x : EuclideanSpace ℝ n)‖ = 1 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le),
          inv_mul_cancel₀ hnx.ne']
      have hinner₁ : inner ℝ x (-(‖x‖⁻¹ • x)) = -‖x‖ := by
        rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hnx.ne', one_mul]
      rw [hv₁, hnorm₁, hinner₁] at h₁
      simp only [w₁, Sum.elim_inl] at h₁
      linarith
  · have ht : 0 < t := (norm_nonneg x).trans_lt hxt
    refine PosDef.of_dotProduct_mulVec_pos (arrowSymm t x).isHermitian_toMatrix fun w hw ↦ ?_
    rw [star_trivial, dotProduct_toMatrix_arrowSymm_mulVec]
    set α : ℝ := w (.inl ())
    set v : EuclideanSpace ℝ n := WithLp.toLp 2 fun i ↦ w (.inr i)
    rcases eq_or_ne α 0 with hα | hα
    · have hv : v ≠ 0 := by
        intro hv0
        apply hw
        ext k
        rcases k with ⟨⟨⟩⟩ | i
        · exact hα
        · exact congrFun (congrArg WithLp.ofLp hv0) i
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      change 0 < t * α ^ 2 + 2 * α * inner ℝ x v + t * ‖v‖ ^ 2
      rw [hα]
      nlinarith [mul_pos ht (sq_pos_of_pos hvn)]
    · rcases eq_or_ne v 0 with hv | hv
      · rw [hv, inner_zero_right, norm_zero]
        have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
        nlinarith
      · have hαp : 0 < |α| := abs_pos.mpr hα
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hcs : |α * inner ℝ x v| < t * (|α| * ‖v‖) := calc
          |α * inner ℝ x v| = |α| * |inner ℝ x v| := abs_mul α _
          _ ≤ |α| * (‖x‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) hαp.le
          _ < |α| * (t * ‖v‖) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hxt hvn) hαp
          _ = t * (|α| * ‖v‖) := by ring
        have hlow : -t * (|α| * ‖v‖) < α * inner ℝ x v := by
          linarith [(abs_lt.mp hcs).1]
        have hsq : 0 ≤ t * (|α| - ‖v‖) ^ 2 := mul_nonneg ht.le (sq_nonneg _)
        have habs : |α| ^ 2 = α ^ 2 := sq_abs α
        nlinarith

/-- Membership of `Matrix.arrowSymm t x` in `interior (ProperCone.psdCone (Unit ⊕ n))` is
equivalent to the strict Euclidean norm bound `‖x‖ < t`. -/
theorem arrowSymm_mem_interior_psdCone_iff {t : ℝ} {x : EuclideanSpace ℝ n} :
    arrowSymm t x ∈ interior (ProperCone.psdCone (Unit ⊕ n) : Set _) ↔ ‖x‖ < t := by
  rw [ProperCone.mem_interior_psdCone_iff, posDef_toMatrix_arrowSymm_iff]

/-- Exact squared Frobenius norm identity for `Matrix.arrowSymm t x`:
`‖Matrix.arrowSymm t x‖ ^ 2 = ((Fintype.card n : ℝ) + 1) * t ^ 2 + 2 * ‖x‖ ^ 2`. -/
theorem norm_arrowSymm_sq (t : ℝ) (x : EuclideanSpace ℝ n) :
    ‖arrowSymm t x‖ ^ 2 = ((Fintype.card n : ℝ) + 1) * t ^ 2 + 2 * ‖x‖ ^ 2 := by
  classical
  rw [SymmFrobenius.norm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, toMatrix_arrowSymm_inl_inl, toMatrix_arrowSymm_inl_inr,
    toMatrix_arrowSymm_inr_inl, toMatrix_arrowSymm_inr_inr, Real.norm_eq_abs, sq_abs]
  have hdiag : ∑ i : n, ∑ j : n, (if i = j then t else 0) ^ 2 = (Fintype.card n : ℝ) * t ^ 2 := by
    have hrow : ∀ i : n, ∑ j : n, (if i = j then t else 0) ^ 2 = t ^ 2 := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, hdiag]
  ring

end ArrowLMI

section ArrowCLM

/-- Continuous `ℝ`-linear arrow embedding
`WithLp 2 (ℝ × EuclideanSpace ℝ n) →L[ℝ] Matrix.SymmFrobenius (Unit ⊕ n)` sending `(t, x)` to
`Matrix.arrowSymm t x`. -/
noncomputable def arrowSymmCLM (n : Type*) [Fintype n] :
    WithLp 2 (ℝ × EuclideanSpace ℝ n) →L[ℝ] SymmFrobenius (Unit ⊕ n) where
  toLinearMap := arrowSymmLinearMap n
  cont := LinearMap.continuous_of_finiteDimensional (arrowSymmLinearMap n)

/-- Definitional function equality for `Matrix.arrowSymmCLM n`. -/
lemma arrowSymmCLM_def (n : Type*) [Fintype n] :
    ⇑(arrowSymmCLM n) = fun z ↦ arrowSymm z.fst z.snd := rfl

/-- Evaluation formula `arrowSymmCLM n z = arrowSymm z.fst z.snd`. -/
@[simp, grind =] lemma arrowSymmCLM_apply {n : Type*} [Fintype n]
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ n)) :
    arrowSymmCLM n z = arrowSymm z.fst z.snd := rfl

/-- The underlying linear map of `Matrix.arrowSymmCLM n` is `Matrix.arrowSymmLinearMap n`. -/
@[simp] lemma toLinearMap_arrowSymmCLM (n : Type*) [Fintype n] :
    (arrowSymmCLM n).toLinearMap = arrowSymmLinearMap n := rfl

/-- `Matrix.arrowSymmCLM n` is injective. -/
theorem arrowSymmCLM_injective {n : Type*} [Fintype n] : Function.Injective (arrowSymmCLM n) :=
  arrowSymmLinearMap_injective

end ArrowCLM

end Matrix

/-! ### Nontrivial `Fin 2` witnesses -/

namespace ProperCone

/-- Strictly positive-definite interior witness `E₀₀ + E₁₁` in `ProperCone.psdCone (Fin 2)`. -/
theorem exists_mem_interior_psdCone_fin_two :
    ∃ X : Matrix.SymmFrobenius (Fin 2),
      X ∈ interior (psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) ∧ X ≠ 0 := by
  let I₂ : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1
  refine ⟨I₂, ?_, ?_⟩
  · rw [mem_interior_psdCone_iff]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos I₂.isHermitian_toMatrix fun x hx ↦ ?_
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0
      apply hx; ext i; fin_cases i <;> simp [h0]
    have hval : star x ⬝ᵥ I₂.toMatrix.mulVec x = x 0 ^ 2 + x 1 ^ 2 := by
      simp only [I₂, map_add, Matrix.SymmFrobenius.toMatrix_symmSingle_self, star_trivial,
        dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply, Matrix.single_apply]
      norm_num
      ring
    rw [hval]
    rcases hx01 with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  · intro h0
    have h00 : I₂.toMatrix 0 0 = 0 := by rw [h0, map_zero]; rfl
    have h1 : I₂.toMatrix 0 0 = 1 := by
      simp [I₂, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    linarith

/-- Rank-one boundary witness `E₀₀ ∈ psdCone (Fin 2)` that is nonzero yet lies outside
`interior (psdCone (Fin 2))`. -/
theorem exists_mem_psdCone_not_mem_interior_fin_two :
    ∃ X : Matrix.SymmFrobenius (Fin 2),
      X ∈ psdCone (Fin 2) ∧ X ≠ 0 ∧
        X ∉ interior (psdCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) := by
  refine ⟨Matrix.SymmFrobenius.symmSingle 0 0, symmSingle_self_mem_psdCone 0,
    Matrix.SymmFrobenius.symmSingle_ne_zero 0 0, ?_⟩
  rw [mem_interior_psdCone_iff]
  intro hpd
  let e₁ : Fin 2 → ℝ := ![0, 1]
  have he₁ : e₁ ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 1)
  have hpos := hpd.dotProduct_mulVec_pos he₁
  have hzero :
      star e₁ ⬝ᵥ (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix.mulVec e₁ = 0 := by
    simp [e₁, Matrix.SymmFrobenius.toMatrix_symmSingle_self, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]
  linarith

/-- Indefinite symmetric `2 × 2` witness `A = E₀₀ - E₁₁` outside both `psdCone (Fin 2)` and
`-psdCone (Fin 2)` whose primal and polar cone projections `A.posPart` and `A.negPart` are both
nonzero. -/
theorem exists_indefinite_symmFrobenius_fin_two :
    ∃ A : Matrix.SymmFrobenius (Fin 2),
      A ∉ psdCone (Fin 2) ∧ -A ∉ psdCone (Fin 2) ∧
        (psdCone (Fin 2)).proj A ≠ 0 ∧ (psdCone (Fin 2)).polar.proj A ≠ 0 := by
  let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let A : Matrix.SymmFrobenius (Fin 2) := E₀ - E₁
  have hnotA : A ∉ psdCone (Fin 2) := by
    rw [mem_psdCone_iff]
    intro hpsd
    have hdiag := hpsd.diag_nonneg (i := 1)
    have h11 : A.toMatrix 1 1 = -1 := by
      simp [A, E₀, E₁, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    linarith
  have hnotNegA : -A ∉ psdCone (Fin 2) := by
    rw [mem_psdCone_iff]
    intro hpsd
    have hdiag := hpsd.diag_nonneg (i := 0)
    have h00 : (-A).toMatrix 0 0 = -1 := by
      simp [A, E₀, E₁, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    linarith
  refine ⟨A, hnotA, hnotNegA, ?_, ?_⟩
  · rw [ne_eq, proj_eq_zero_iff, mem_polar_psdCone_iff]
    exact hnotNegA
  · rw [ne_eq, proj_eq_zero_iff, polar_polar]
    exact hnotA

end ProperCone

namespace Matrix

/-- Concrete Pythagorean `(3, 4, 5)` arrow-matrix witness on `EuclideanSpace ℝ (Fin 2)` separating
exterior (`t = 4`), boundary (`t = 5`), and interior (`t = 6`) of
`ProperCone.psdCone (Unit ⊕ Fin 2)`. -/
theorem exists_arrowSymm_boundary_and_interior_fin_two :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      arrowSymm 4 x ∉ ProperCone.psdCone (Unit ⊕ Fin 2) ∧
      arrowSymm 5 x ∈ ProperCone.psdCone (Unit ⊕ Fin 2) ∧
      arrowSymm 5 x ∉ interior (ProperCone.psdCone (Unit ⊕ Fin 2) : Set _) ∧
      arrowSymm 6 x ∈ interior (ProperCone.psdCone (Unit ⊕ Fin 2) : Set _) := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]
  have hnorm : ‖x‖ = 5 := by
    have hsq : ‖x‖ ^ 2 = 5 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg x) (by positivity)).mp hsq
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · rw [arrowSymm_mem_psdCone_iff, hnorm]; norm_num
  · rw [arrowSymm_mem_psdCone_iff, hnorm]
  · rw [arrowSymm_mem_interior_psdCone_iff, hnorm]; norm_num
  · rw [arrowSymm_mem_interior_psdCone_iff, hnorm]; norm_num

end Matrix
