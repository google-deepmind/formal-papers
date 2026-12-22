module

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Topology.Algebra.Group.Units

import PaperLib.Probability.MarkovProcess.ContinuousMixing
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The Stochastic Matrix Lie Group and Poole's Affine Group Isomorphism

This module formalizes the stochastic matrix group $S(S, \mathbb{R}) \le \mathrm{GL}_S(\mathbb{R})$
of nonsingular real matrices with row sums equal to $1$ (Poole 1995), the generalized
doubly-stochastic matrix group $\Omega^1(S, \mathbb{R}) \cap \mathrm{GL}_S(\mathbb{R})$ (Mourad
2004), their closedness in $\mathrm{GL}_S(\mathbb{R})$ and Lie-algebra characterizations via
matrix exponential lines, the failure of entrywise nonnegativity under inversion in
$S(2, \mathbb{R})$, and Poole's topological group isomorphism
$S(n + 1, \mathbb{R}) \simeq \mathrm{Aff}_n(\mathbb{R})$ with the real affine matrix subgroup.

## Main declarations

* `Matrix.stochasticGroup`, `Matrix.mem_stochasticGroup_iff`,
  `Matrix.mem_stochasticGroup_iff_mulVec_one`, `Matrix.isClosed_stochasticGroup`,
  `Matrix.forall_exp_smul_mem_stochasticGroup_iff`.
* `Matrix.doublyStochasticGroup`, `Matrix.mem_doublyStochasticGroup_iff`,
  `Matrix.doublyStochasticGroup_le_stochasticGroup`, `Matrix.isClosed_doublyStochasticGroup`,
  `Matrix.forall_exp_smul_mem_doublyStochasticGroup_iff`.
* `Matrix.expFlipUnitFinTwo`, `Matrix.expFlipUnitFinTwo_mem_doublyStochasticGroup`,
  `Matrix.isStochasticMatrix_coe_expFlipUnitFinTwo_one`,
  `Matrix.coe_expFlipUnitFinTwo_inv_one_apply_lt_zero`,
  `Matrix.exists_mem_stochasticGroup_isStochasticMatrix_and_neg_inv_entry`,
  `Matrix.doublyStochasticGroup_lt_stochasticGroup_fin_two`.
* `Matrix.realAffineSubgroup`, `Matrix.mem_realAffineSubgroup_iff`,
  `Matrix.isClosed_realAffineSubgroup`, `Matrix.pooleBasisGL`,
  `Matrix.stochasticGroupContinuousMulEquivAffine`.

## References

* Fernando Montaner, Irene Paniello, *Continuous Evolution Algebras*, arXiv:2202.02803 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. The stochastic group and its Lie-algebra characterization -/

section RowSumHelpers

variable {S : Type*} [Fintype S]

private lemma mulVec_one_iff_forall_row_sum (A : Matrix S S ℝ) :
    A *ᵥ 1 = 1 ↔ ∀ i : S, ∑ j : S, A i j = 1 := by
  simp [funext_iff, mulVec, dotProduct]

private lemma one_vecMul_iff_forall_col_sum (A : Matrix S S ℝ) :
    (1 : S → ℝ) ᵥ* A = 1 ↔ ∀ j : S, ∑ i : S, A i j = 1 := by
  simp [funext_iff, vecMul, dotProduct]

/-- Right-multiplying any matrix by a zero-row-sum matrix preserves zero row sums. -/
theorem sum_mul_row_eq_zero (Q₁ : Matrix S S ℝ) {Q₂ : Matrix S S ℝ}
    (h₂ : ∀ i : S, ∑ j : S, Q₂ i j = 0) (i : S) :
    ∑ j : S, (Q₁ * Q₂) i j = 0 := by
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h₂, mul_zero, Finset.sum_const_zero]

/-- The matrix commutator `Q₁ * Q₂ - Q₂ * Q₁` of two zero-row-sum matrices has zero row sums. -/
theorem sum_commutator_row_eq_zero {Q₁ Q₂ : Matrix S S ℝ}
    (h₁ : ∀ i : S, ∑ j : S, Q₁ i j = 0) (h₂ : ∀ i : S, ∑ j : S, Q₂ i j = 0) (i : S) :
    ∑ j : S, (Q₁ * Q₂ - Q₂ * Q₁) i j = 0 := by
  simp [Matrix.sub_apply, Finset.sum_sub_distrib, sum_mul_row_eq_zero Q₁ h₂ i,
    sum_mul_row_eq_zero Q₂ h₁ i]

end RowSumHelpers

section StochasticGroup

variable {S : Type*} [Fintype S] [DecidableEq S]

variable (S) in
/-- The **stochastic group** $S(S, \mathbb{R}) \le \mathrm{GL}_S(\mathbb{R})$ of nonsingular real
matrices indexed by a finite state space $S$ whose row sums equal $1$. -/
def stochasticGroup : Subgroup (GL S ℝ) where
  carrier := {g : GL S ℝ | ∀ i : S, ∑ j : S, (g : Matrix S S ℝ) i j = 1}
  one_mem' := (mulVec_one_iff_forall_row_sum (1 : GL S ℝ).val).mp (one_mulVec 1)
  mul_mem' {a b} ha hb := by
    have ha' : a.val *ᵥ 1 = 1 := (mulVec_one_iff_forall_row_sum a.val).mpr ha
    have hb' : b.val *ᵥ 1 = 1 := (mulVec_one_iff_forall_row_sum b.val).mpr hb
    refine (mulVec_one_iff_forall_row_sum (a * b).val).mp ?_
    rw [Units.val_mul, ← mulVec_mulVec, hb', ha']
  inv_mem' {a} ha := by
    have ha' : a.val *ᵥ 1 = 1 := (mulVec_one_iff_forall_row_sum a.val).mpr ha
    refine (mulVec_one_iff_forall_row_sum (a⁻¹).val).mp ?_
    calc
      (a⁻¹).val *ᵥ 1 = (a⁻¹).val *ᵥ (a.val *ᵥ 1) := by rw [ha']
      _ = (a⁻¹ * a).val *ᵥ 1 := by rw [Units.val_mul, mulVec_mulVec]
      _ = 1 := by simp

/-- Definitional carrier characterization of `Matrix.stochasticGroup`. -/
theorem stochasticGroup_def :
    (stochasticGroup S : Set (GL S ℝ)) =
      {g : GL S ℝ | ∀ i : S, ∑ j : S, (g : Matrix S S ℝ) i j = 1} :=
  (rfl)

@[simp, grind =]
theorem mem_stochasticGroup_iff {g : GL S ℝ} :
    g ∈ stochasticGroup S ↔ ∀ i : S, ∑ j : S, (g : Matrix S S ℝ) i j = 1 :=
  Iff.rfl

/-- A nonsingular matrix belongs to `Matrix.stochasticGroup S` iff it fixes the all-ones column
vector under right multiplication. -/
theorem mem_stochasticGroup_iff_mulVec_one {g : GL S ℝ} :
    g ∈ stochasticGroup S ↔ (g : Matrix S S ℝ) *ᵥ 1 = 1 :=
  (mulVec_one_iff_forall_row_sum g.val).symm

/-- Every nonsingular row-stochastic matrix belongs to `Matrix.stochasticGroup S`. -/
theorem mem_stochasticGroup_of_isStochasticMatrix {g : GL S ℝ}
    (hg : ProbabilityTheory.IsStochasticMatrix (g : Matrix S S ℝ)) :
    g ∈ stochasticGroup S :=
  hg.row_sum

/-- Every nonsingular matrix in `Matrix.rowStochastic ℝ S` belongs to `Matrix.stochasticGroup S`. -/
theorem mem_stochasticGroup_of_mem_rowStochastic {g : GL S ℝ}
    (hg : (g : Matrix S S ℝ) ∈ rowStochastic ℝ S) :
    g ∈ stochasticGroup S :=
  sum_row_of_mem_rowStochastic hg

/-- The stochastic group `Matrix.stochasticGroup S` is a closed subgroup of `GL S ℝ`. -/
theorem isClosed_stochasticGroup : IsClosed (stochasticGroup S : Set (GL S ℝ)) := by
  have heq : (stochasticGroup S : Set (GL S ℝ)) =
      Units.val ⁻¹' ⋂ i : S, {M : Matrix S S ℝ | ∑ j : S, M i j = 1} := by
    ext g; simp
  rw [heq]
  refine IsClosed.preimage Units.continuous_val (isClosed_iInter fun i ↦ ?_)
  exact isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_id.matrix_elem i j)
    continuous_const

/-- If every row of `Q` sums to `0`, then `(Matrix.isUnit_exp (t • Q)).unit` belongs to
`Matrix.stochasticGroup S` for every `t : ℝ`. -/
theorem isUnit_exp_smul_mem_stochasticGroup_of_row_sum_eq_zero {Q : Matrix S S ℝ}
    (hQ : ∀ i : S, ∑ j : S, Q i j = 0) (t : ℝ) :
    (Matrix.isUnit_exp (t • Q)).unit ∈ stochasticGroup S := by
  rw [mem_stochasticGroup_iff]
  intro i
  change ∑ j : S, (Matrix.isUnit_exp (t • Q)).unit.val i j = 1
  rw [IsUnit.unit_spec]
  exact sum_exp_smul_row_eq_one hQ t i

/-- **Lie-algebra characterization of `Matrix.stochasticGroup`:** the matrix exponential line
`t ↦ NormedSpace.exp (t • Q)` lies in `Matrix.stochasticGroup S` for all `t : ℝ` if and only if
every row of `Q` sums to `0`. -/
theorem forall_exp_smul_mem_stochasticGroup_iff (Q : Matrix S S ℝ) :
    (∀ t : ℝ, ∃ g ∈ stochasticGroup S, (g : Matrix S S ℝ) = NormedSpace.exp (t • Q)) ↔
      ∀ i : S, ∑ j : S, Q i j = 0 := by
  refine ⟨fun h i ↦ ?_, fun hQ t ↦ ⟨(Matrix.isUnit_exp (t • Q)).unit,
    isUnit_exp_smul_mem_stochasticGroup_of_row_sum_eq_zero hQ t, IsUnit.unit_spec _⟩⟩
  have hconst : (fun t : ℝ ↦ ∑ j : S, NormedSpace.exp (t • Q) i j) = fun _ ↦ (1 : ℝ) := by
    funext t
    obtain ⟨g, hg, hval⟩ := h t
    rw [← hval]
    exact mem_stochasticGroup_iff.mp hg i
  have hd0 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Q)) Q 0 := by
    simpa using hasDerivAt_exp_smul Q 0
  have hentry (j : S) : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Q) i j) (Q i j) 0 :=
    HasFDerivAtFilter.of_isLittleOTVS ((hd0.isLittleOTVS.proj i).proj j)
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j : S, NormedSpace.exp (t • Q) i j)
      (∑ j : S, Q i j) 0 :=
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hentry j
  rw [hconst] at hsum
  exact hsum.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))

end StochasticGroup

/-! ### 2. Generalized doubly-stochastic Lie group -/

section DoublyStochasticGroup

variable {S : Type*} [Fintype S] [DecidableEq S]

variable (S) in
/-- The **generalized doubly-stochastic group**
$\Omega^1(S, \mathbb{R}) \cap \mathrm{GL}_S(\mathbb{R}) \le \mathrm{GL}_S(\mathbb{R})$ of
nonsingular real matrices whose row sums and column sums equal $1$. -/
def doublyStochasticGroup : Subgroup (GL S ℝ) where
  carrier := {g : GL S ℝ | (∀ i : S, ∑ j : S, (g : Matrix S S ℝ) i j = 1) ∧
    ∀ j : S, ∑ i : S, (g : Matrix S S ℝ) i j = 1}
  one_mem' := ⟨mem_stochasticGroup_iff.mp (stochasticGroup S).one_mem,
    (one_vecMul_iff_forall_col_sum (1 : GL S ℝ).val).mp (vecMul_one 1)⟩
  mul_mem' {a b} ha hb := by
    have ha' : (1 : S → ℝ) ᵥ* a.val = 1 := (one_vecMul_iff_forall_col_sum a.val).mpr ha.2
    have hb' : (1 : S → ℝ) ᵥ* b.val = 1 := (one_vecMul_iff_forall_col_sum b.val).mpr hb.2
    refine ⟨mem_stochasticGroup_iff.mp ((stochasticGroup S).mul_mem ha.1 hb.1),
      (one_vecMul_iff_forall_col_sum (a * b).val).mp ?_⟩
    rw [Units.val_mul, ← vecMul_vecMul, ha', hb']
  inv_mem' {a} ha := by
    have ha' : (1 : S → ℝ) ᵥ* a.val = 1 := (one_vecMul_iff_forall_col_sum a.val).mpr ha.2
    refine ⟨mem_stochasticGroup_iff.mp ((stochasticGroup S).inv_mem ha.1),
      (one_vecMul_iff_forall_col_sum (a⁻¹).val).mp ?_⟩
    calc
      (1 : S → ℝ) ᵥ* (a⁻¹).val = ((1 : S → ℝ) ᵥ* a.val) ᵥ* (a⁻¹).val := by rw [ha']
      _ = (1 : S → ℝ) ᵥ* (a * a⁻¹).val := by rw [Units.val_mul, vecMul_vecMul]
      _ = 1 := by simp

/-- Definitional carrier characterization of `Matrix.doublyStochasticGroup`. -/
theorem doublyStochasticGroup_def :
    (doublyStochasticGroup S : Set (GL S ℝ)) =
      {g : GL S ℝ | (∀ i : S, ∑ j : S, (g : Matrix S S ℝ) i j = 1) ∧
        ∀ j : S, ∑ i : S, (g : Matrix S S ℝ) i j = 1} :=
  (rfl)

@[simp, grind =]
theorem mem_doublyStochasticGroup_iff {g : GL S ℝ} :
    g ∈ doublyStochasticGroup S ↔
      (∀ i : S, ∑ j : S, (g : Matrix S S ℝ) i j = 1) ∧
        ∀ j : S, ∑ i : S, (g : Matrix S S ℝ) i j = 1 :=
  Iff.rfl

/-- `Matrix.doublyStochasticGroup S` is a subgroup of `Matrix.stochasticGroup S`. -/
theorem doublyStochasticGroup_le_stochasticGroup :
    doublyStochasticGroup S ≤ stochasticGroup S :=
  fun _ hg ↦ hg.1

/-- Every nonsingular matrix in `Matrix.doublyStochastic ℝ S` belongs to
`Matrix.doublyStochasticGroup S`. -/
theorem mem_doublyStochasticGroup_of_mem_doublyStochastic {g : GL S ℝ}
    (hg : (g : Matrix S S ℝ) ∈ doublyStochastic ℝ S) :
    g ∈ doublyStochasticGroup S := by
  rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic] at hg
  exact ⟨sum_row_of_mem_rowStochastic hg.1, sum_col_of_mem_colStochastic hg.2⟩

/-- The generalized doubly-stochastic group `Matrix.doublyStochasticGroup S` is closed in
`GL S ℝ`. -/
theorem isClosed_doublyStochasticGroup : IsClosed (doublyStochasticGroup S : Set (GL S ℝ)) := by
  have heq : (doublyStochasticGroup S : Set (GL S ℝ)) =
      (stochasticGroup S : Set (GL S ℝ)) ∩
        Units.val ⁻¹' ⋂ j : S, {M : Matrix S S ℝ | ∑ i : S, M i j = 1} := by
    ext g; simp
  rw [heq]
  refine isClosed_stochasticGroup.inter (IsClosed.preimage Units.continuous_val ?_)
  exact isClosed_iInter fun j ↦
    isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_id.matrix_elem i j) continuous_const

/-- **Lie-algebra characterization of `Matrix.doublyStochasticGroup`:** the matrix exponential line
`t ↦ NormedSpace.exp (t • Q)` lies in `Matrix.doublyStochasticGroup S` for all `t : ℝ` if and only
if both every row sum and every column sum of `Q` equal `0`. -/
theorem forall_exp_smul_mem_doublyStochasticGroup_iff (Q : Matrix S S ℝ) :
    (∀ t : ℝ, ∃ g ∈ doublyStochasticGroup S, (g : Matrix S S ℝ) = NormedSpace.exp (t • Q)) ↔
      (∀ i : S, ∑ j : S, Q i j = 0) ∧ ∀ j : S, ∑ i : S, Q i j = 0 := by
  constructor
  · intro h
    have hrow : ∀ i : S, ∑ j : S, Q i j = 0 :=
      (forall_exp_smul_mem_stochasticGroup_iff Q).mp fun t ↦
        let ⟨g, hg, hval⟩ := h t
        ⟨g, doublyStochasticGroup_le_stochasticGroup hg, hval⟩
    have hcol : ∀ j : S, ∑ i : S, Qᵀ j i = 0 :=
      (forall_exp_smul_mem_stochasticGroup_iff Qᵀ).mp fun t ↦ by
        obtain ⟨g, hg, hval⟩ := h t
        refine ⟨(GeneralLinearGroup.transposeMulEquiv S g).unop, ?_, ?_⟩
        · rw [mem_stochasticGroup_iff]
          intro j
          simpa [transpose_apply] using (mem_doublyStochasticGroup_iff.mp hg).2 j
        · rw [GeneralLinearGroup.coe_unop_transposeMulEquiv, hval, ← Matrix.exp_transpose,
            transpose_smul]
    exact ⟨hrow, fun j ↦ by simpa [transpose_apply] using hcol j⟩
  · rintro ⟨hrow, hcol⟩ t
    refine ⟨(Matrix.isUnit_exp (t • Q)).unit, ?_, IsUnit.unit_spec _⟩
    rw [mem_doublyStochasticGroup_iff]
    refine ⟨mem_stochasticGroup_iff.mp
      (isUnit_exp_smul_mem_stochasticGroup_of_row_sum_eq_zero hrow t), fun j ↦ ?_⟩
    have hcol' : ∀ k : S, ∑ i : S, Qᵀ k i = 0 := fun k ↦ by
      simpa [transpose_apply] using hcol k
    have hT := sum_exp_smul_row_eq_one hcol' t j
    rw [← transpose_smul, Matrix.exp_transpose] at hT
    simpa [IsUnit.unit_spec, transpose_apply] using hT

end DoublyStochasticGroup

/-! ### 3. Two-state flip-flop curves and non-closure of nonnegativity under inversion -/

section FinTwoWitnesses

/-- The nonsingular matrix exponential `exp (t • (lam • flipGeneratorFinTwo))` packaged as an
element of `GL (Fin 2) ℝ`. -/
noncomputable def expFlipUnitFinTwo (lam t : ℝ) : GL (Fin 2) ℝ :=
  (Matrix.isUnit_exp (t • (lam • flipGeneratorFinTwo))).unit

/-- Definitional unfolding of `Matrix.expFlipUnitFinTwo`. -/
theorem expFlipUnitFinTwo_def (lam t : ℝ) :
    expFlipUnitFinTwo lam t = (Matrix.isUnit_exp (t • (lam • flipGeneratorFinTwo))).unit :=
  (rfl)

@[simp, grind =]
theorem coe_expFlipUnitFinTwo (lam t : ℝ) :
    (expFlipUnitFinTwo lam t : Matrix (Fin 2) (Fin 2) ℝ) =
      NormedSpace.exp (t • (lam • flipGeneratorFinTwo)) :=
  IsUnit.unit_spec _

@[simp]
theorem expFlipUnitFinTwo_zero (lam : ℝ) : expFlipUnitFinTwo lam 0 = 1 := by
  ext i j
  simp

/-- Inversion of `Matrix.expFlipUnitFinTwo` negates the time parameter `t`. -/
@[simp]
theorem expFlipUnitFinTwo_inv (lam t : ℝ) :
    (expFlipUnitFinTwo lam t)⁻¹ = expFlipUnitFinTwo lam (-t) := by
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  rw [Units.val_mul, Units.val_one, coe_expFlipUnitFinTwo, coe_expFlipUnitFinTwo, neg_smul]
  open scoped Matrix.Norms.Operator in
  exact Matrix.exp_mul_exp_neg (t • (lam • flipGeneratorFinTwo))

/-- For every rate `lam : ℝ` and time `t : ℝ`, `expFlipUnitFinTwo lam t` lies in
`Matrix.doublyStochasticGroup (Fin 2)`. -/
theorem expFlipUnitFinTwo_mem_doublyStochasticGroup (lam t : ℝ) :
    expFlipUnitFinTwo lam t ∈ doublyStochasticGroup (Fin 2) := by
  have hmem : ∀ s : ℝ, ∃ g ∈ doublyStochasticGroup (Fin 2),
      (g : Matrix (Fin 2) (Fin 2) ℝ) = NormedSpace.exp (s • (lam • flipGeneratorFinTwo)) := by
    rw [forall_exp_smul_mem_doublyStochasticGroup_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> norm_num [flipGeneratorFinTwo_apply, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [flipGeneratorFinTwo_apply, Fin.sum_univ_two]
  obtain ⟨g, hg, hval⟩ := hmem t
  have heq : expFlipUnitFinTwo lam t = g := by
    apply Units.ext
    rw [coe_expFlipUnitFinTwo, hval]
  exact heq ▸ hg

/-- For every rate `lam : ℝ` and time `t : ℝ`, `expFlipUnitFinTwo lam t` lies in
`Matrix.stochasticGroup (Fin 2)`. -/
theorem expFlipUnitFinTwo_mem_stochasticGroup (lam t : ℝ) :
    expFlipUnitFinTwo lam t ∈ stochasticGroup (Fin 2) :=
  doublyStochasticGroup_le_stochasticGroup (expFlipUnitFinTwo_mem_doublyStochasticGroup lam t)

/-- At `lam = 1` and `t = 1`, the underlying matrix of `expFlipUnitFinTwo 1 1` is row-stochastic. -/
theorem isStochasticMatrix_coe_expFlipUnitFinTwo_one :
    ProbabilityTheory.IsStochasticMatrix (expFlipUnitFinTwo 1 1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [coe_expFlipUnitFinTwo, one_smul]
  exact isStochasticMatrix_exp_smul isMarkovGenerator_flipGeneratorFinTwo zero_le_one

/-- At `lam = 1` and `t = 1`, the `(0, 1)` entry of the inverse `(expFlipUnitFinTwo 1 1)⁻¹` equals
`(1 - exp 2) / 2` and is strictly negative. -/
theorem coe_expFlipUnitFinTwo_inv_one_apply_lt_zero :
    (((expFlipUnitFinTwo 1 1)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 < 0 := by
  rw [expFlipUnitFinTwo_inv, coe_expFlipUnitFinTwo, one_smul,
    exp_smul_flipGeneratorFinTwo_apply (-1) 0 1]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, mul_neg, neg_neg, mul_one]
  have hexp : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

/-- **Failure of entrywise nonnegativity under inversion in `stochasticGroup (Fin 2)`:** there
exists `g ∈ stochasticGroup (Fin 2)` whose matrix is row-stochastic while `g⁻¹` has a strictly
negative entry (hence is not row-stochastic). -/
theorem exists_mem_stochasticGroup_isStochasticMatrix_and_neg_inv_entry :
    ∃ g ∈ stochasticGroup (Fin 2),
      ProbabilityTheory.IsStochasticMatrix (g : Matrix (Fin 2) (Fin 2) ℝ) ∧
        (∃ i j : Fin 2, ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j < 0) ∧
        ¬ ProbabilityTheory.IsStochasticMatrix ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨expFlipUnitFinTwo 1 1, expFlipUnitFinTwo_mem_stochasticGroup 1 1,
    isStochasticMatrix_coe_expFlipUnitFinTwo_one,
    ⟨0, 1, coe_expFlipUnitFinTwo_inv_one_apply_lt_zero⟩,
    fun h ↦ not_lt_of_ge (h.nonneg 0 1) coe_expFlipUnitFinTwo_inv_one_apply_lt_zero⟩

/-- `Matrix.doublyStochasticGroup (Fin 2)` is a proper subgroup of `Matrix.stochasticGroup (Fin 2)`.
-/
theorem doublyStochasticGroup_lt_stochasticGroup_fin_two :
    doublyStochasticGroup (Fin 2) < stochasticGroup (Fin 2) := by
  rw [lt_iff_le_and_ne]
  refine ⟨doublyStochasticGroup_le_stochasticGroup, fun h ↦ ?_⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 1 / 2
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else if j = 0 then -1 else 2
  have hAB : A * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hBA : B * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  let g : GL (Fin 2) ℝ := ⟨A, B, hAB, hBA⟩
  have hgS : g ∈ stochasticGroup (Fin 2) := by
    rw [mem_stochasticGroup_iff]
    intro i; fin_cases i <;> norm_num [g, A, Fin.sum_univ_two]
  have hgD : g ∉ doublyStochasticGroup (Fin 2) := by
    rw [mem_doublyStochasticGroup_iff]
    rintro ⟨-, hcol⟩
    have h0 := hcol 0
    norm_num [g, A, Fin.sum_univ_two] at h0
  exact hgD (h.symm ▸ hgS)

end FinTwoWitnesses

/-! ### 4. The real affine matrix subgroup and Poole's topological group isomorphism -/

section PooleIsomorphism

private lemma single_last_vecMul_iff (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Pi.single (Fin.last n) (1 : ℝ) ᵥ* A = Pi.single (Fin.last n) (1 : ℝ) ↔
      ∀ j : Fin (n + 1), A (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [single_vecMul, one_smul, Pi.single_apply]
  by_cases hj : j = Fin.last n <;> simp [hj]

/-- The **real affine matrix subgroup**
$\mathrm{Aff}_n(\mathbb{R}) \le \mathrm{GL}_{n+1}(\mathbb{R})$ of nonsingular $(n + 1) \times
(n + 1)$ real matrices whose final row equals $e_n^\top = (0, \dots, 0, 1)$. -/
def realAffineSubgroup (n : ℕ) : Subgroup (GL (Fin (n + 1)) ℝ) where
  carrier := {g : GL (Fin (n + 1)) ℝ |
    ∀ j : Fin (n + 1),
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) j =
        if j = Fin.last n then 1 else 0}
  one_mem' j := by simp [Matrix.one_apply, eq_comm]
  mul_mem' {a b} ha hb := by
    have ha' := (single_last_vecMul_iff n a.val).mpr ha
    have hb' := (single_last_vecMul_iff n b.val).mpr hb
    refine (single_last_vecMul_iff n (a * b).val).mp ?_
    rw [Units.val_mul, ← vecMul_vecMul, ha', hb']
  inv_mem' {a} ha := by
    have ha' := (single_last_vecMul_iff n a.val).mpr ha
    refine (single_last_vecMul_iff n (a⁻¹).val).mp ?_
    calc
      Pi.single (Fin.last n) (1 : ℝ) ᵥ* (a⁻¹).val =
          (Pi.single (Fin.last n) (1 : ℝ) ᵥ* a.val) ᵥ* (a⁻¹).val := by rw [ha']
      _ = Pi.single (Fin.last n) (1 : ℝ) ᵥ* (a * a⁻¹).val := by
        rw [Units.val_mul, vecMul_vecMul]
      _ = Pi.single (Fin.last n) (1 : ℝ) := by simp

/-- Definitional carrier characterization of `Matrix.realAffineSubgroup`. -/
theorem realAffineSubgroup_def (n : ℕ) :
    (realAffineSubgroup n : Set (GL (Fin (n + 1)) ℝ)) =
      {g : GL (Fin (n + 1)) ℝ |
        ∀ j : Fin (n + 1),
          (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) j =
            if j = Fin.last n then 1 else 0} :=
  (rfl)

@[simp, grind =]
theorem mem_realAffineSubgroup_iff {n : ℕ} {g : GL (Fin (n + 1)) ℝ} :
    g ∈ realAffineSubgroup n ↔
      ∀ j : Fin (n + 1),
        (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Fin.last n) j =
          if j = Fin.last n then 1 else 0 :=
  Iff.rfl

/-- Membership in `Matrix.realAffineSubgroup n` is equivalent to fixing `Pi.single (Fin.last n) 1`
under left row-vector multiplication. -/
theorem mem_realAffineSubgroup_iff_vecMul {n : ℕ} {g : GL (Fin (n + 1)) ℝ} :
    g ∈ realAffineSubgroup n ↔
      Pi.single (Fin.last n) (1 : ℝ) ᵥ* (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        Pi.single (Fin.last n) (1 : ℝ) :=
  (single_last_vecMul_iff n g.val).symm

/-- `Matrix.realAffineSubgroup n` is a closed subgroup of `GL (Fin (n + 1)) ℝ`. -/
theorem isClosed_realAffineSubgroup (n : ℕ) :
    IsClosed (realAffineSubgroup n : Set (GL (Fin (n + 1)) ℝ)) := by
  have heq : (realAffineSubgroup n : Set (GL (Fin (n + 1)) ℝ)) =
      Units.val ⁻¹' ⋂ j : Fin (n + 1),
        {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ |
          M (Fin.last n) j = if j = Fin.last n then 1 else 0} := by
    ext g; simp
  rw [heq]
  refine IsClosed.preimage Units.continuous_val (isClosed_iInter fun j ↦ ?_)
  exact isClosed_eq (continuous_id.matrix_elem (Fin.last n) j) continuous_const

private noncomputable def pooleNilpotent (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  ∑ i : Fin n, Matrix.single i.castSucc (Fin.last n) 1

private lemma pooleNilpotent_apply (n : ℕ) (i j : Fin (n + 1)) :
    pooleNilpotent n i j = if i ≠ Fin.last n ∧ j = Fin.last n then 1 else 0 := by
  rw [pooleNilpotent, Matrix.sum_apply]
  cases i using Fin.lastCases with
  | last =>
    simp [Fin.castSucc_ne_last]
  | cast k =>
    rw [Finset.sum_eq_single k]
    · by_cases hj : j = Fin.last n <;> simp [hj, Fin.castSucc_ne_last, eq_comm]
    · intro b _ hbk
      have hne : b.castSucc ≠ k.castSucc := fun h ↦ hbk (Fin.castSucc_injective n h)
      simp [hne]
    · simp

private lemma pooleNilpotent_mul_self (n : ℕ) :
    pooleNilpotent n * pooleNilpotent n = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [pooleNilpotent_apply, pooleNilpotent_apply]
  by_cases hk : k = Fin.last n <;> simp [hk]

/-- Poole's upper-unitriangular basis-change matrix
$P = I_{n+1} + \sum_{i=0}^{n-1} E_{i, n} \in \mathrm{GL}_{n+1}(\mathbb{R})$ with explicit inverse
$I_{n+1} - \sum_{i=0}^{n-1} E_{i, n}$. -/
noncomputable def pooleBasisGL (n : ℕ) : GL (Fin (n + 1)) ℝ where
  val := 1 + pooleNilpotent n
  inv := 1 - pooleNilpotent n
  val_inv := by
    calc
      (1 + pooleNilpotent n) * (1 - pooleNilpotent n) =
          1 - pooleNilpotent n + pooleNilpotent n - pooleNilpotent n * pooleNilpotent n := by
        noncomm_ring
      _ = 1 := by rw [pooleNilpotent_mul_self]; abel
  inv_val := by
    calc
      (1 - pooleNilpotent n) * (1 + pooleNilpotent n) =
          1 + pooleNilpotent n - pooleNilpotent n - pooleNilpotent n * pooleNilpotent n := by
        noncomm_ring
      _ = 1 := by rw [pooleNilpotent_mul_self]; abel

@[simp]
theorem coe_pooleBasisGL (n : ℕ) :
    (pooleBasisGL n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      1 + ∑ i : Fin n, Matrix.single i.castSucc (Fin.last n) 1 :=
  (rfl)

/-- Underlying matrix of the inverse change-of-basis unit `(Matrix.pooleBasisGL n)⁻¹`. -/
@[grind =]
theorem coe_pooleBasisGL_inv (n : ℕ) :
    (((pooleBasisGL n)⁻¹ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      1 - ∑ i : Fin n, Matrix.single i.castSucc (Fin.last n) 1 :=
  (rfl)

/-- `Matrix.pooleBasisGL n` maps the final standard basis vector `Pi.single (Fin.last n) 1` to the
all-ones vector `1`. -/
theorem pooleBasisGL_mulVec_single_last (n : ℕ) :
    (pooleBasisGL n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ
      Pi.single (Fin.last n) (1 : ℝ) = 1 := by
  ext i
  rw [Pi.one_apply]
  change ((1 + pooleNilpotent n) *ᵥ Pi.single (Fin.last n) (1 : ℝ)) i = 1
  rw [add_mulVec, one_mulVec, Pi.add_apply, mulVec_single_one, Matrix.col_apply,
    pooleNilpotent_apply]
  by_cases hi : i = Fin.last n <;> simp [hi]

/-- `(Matrix.pooleBasisGL n)⁻¹` maps the all-ones vector `1` to `Pi.single (Fin.last n) 1`. -/
theorem pooleBasisGL_inv_mulVec_one (n : ℕ) :
    (((pooleBasisGL n)⁻¹ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ 1 =
      Pi.single (Fin.last n) (1 : ℝ) := by
  rw [← pooleBasisGL_mulVec_single_last n, mulVec_mulVec]
  change ((pooleBasisGL n)⁻¹ * pooleBasisGL n).val *ᵥ Pi.single (Fin.last n) (1 : ℝ) = _
  rw [inv_mul_cancel, Units.val_one, one_mulVec]

private def contragredientUnit {m : Type*} [Fintype m] [DecidableEq m] (u : GL m ℝ) : GL m ℝ where
  val := (u⁻¹).valᵀ
  inv := u.valᵀ
  val_inv := by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]
  inv_val := by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]

private def contragredientContinuousMulEquiv (m : Type*) [Fintype m] [DecidableEq m] :
    GL m ℝ ≃ₜ* GL m ℝ where
  toFun := contragredientUnit
  invFun := contragredientUnit
  left_inv u := by ext i j; simp [contragredientUnit]
  right_inv u := by ext i j; simp [contragredientUnit]
  map_mul' u v := by
    apply Units.ext
    change ((u * v)⁻¹).valᵀ = (u⁻¹).valᵀ * (v⁻¹).valᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul]
  continuous_toFun := Units.continuous_iff.mpr
    ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
  continuous_invFun := Units.continuous_iff.mpr
    ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩

private def conjContinuousMulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (p : G) : G ≃ₜ* G where
  __ := MulAut.conj p
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

private noncomputable def pooleAmbientEquiv (n : ℕ) :
    GL (Fin (n + 1)) ℝ ≃ₜ* GL (Fin (n + 1)) ℝ :=
  (conjContinuousMulEquiv (pooleBasisGL n)⁻¹).trans (contragredientContinuousMulEquiv (Fin (n + 1)))

private lemma mem_stochasticGroup_iff_pooleAmbientEquiv_mem (n : ℕ) (M : GL (Fin (n + 1)) ℝ) :
    M ∈ stochasticGroup (Fin (n + 1)) ↔ pooleAmbientEquiv n M ∈ realAffineSubgroup n := by
  let P := pooleBasisGL n
  let e : Fin (n + 1) → ℝ := Pi.single (Fin.last n) 1
  let U : GL (Fin (n + 1)) ℝ := P⁻¹ * M * P
  rw [mem_stochasticGroup_iff_mulVec_one, mem_realAffineSubgroup_iff_vecMul]
  change M.val *ᵥ 1 = 1 ↔ e ᵥ* (U⁻¹).valᵀ = e
  rw [vecMul_transpose, ← pooleBasisGL_mulVec_single_last n]
  change M.val *ᵥ (P.val *ᵥ e) = P.val *ᵥ e ↔ (U⁻¹).val *ᵥ e = e
  have hMP : M.val *ᵥ (P.val *ᵥ e) = P.val *ᵥ e ↔ U.val *ᵥ e = e := by
    constructor
    · intro h
      calc
        U.val *ᵥ e = (P⁻¹).val *ᵥ (M.val *ᵥ (P.val *ᵥ e)) := by
          simp [U, mul_assoc, mulVec_mulVec]
        _ = (P⁻¹).val *ᵥ (P.val *ᵥ e) := by rw [h]
        _ = e := by rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    · intro h
      calc
        M.val *ᵥ (P.val *ᵥ e) = P.val *ᵥ (U.val *ᵥ e) := by
          simp [U, mulVec_mulVec, ← mul_assoc]
        _ = P.val *ᵥ e := by rw [h]
  have hUinv : U.val *ᵥ e = e ↔ (U⁻¹).val *ᵥ e = e := by
    constructor
    · intro h
      calc
        (U⁻¹).val *ᵥ e = (U⁻¹).val *ᵥ (U.val *ᵥ e) := by rw [h]
        _ = e := by rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    · intro h
      calc
        U.val *ᵥ e = U.val *ᵥ ((U⁻¹).val *ᵥ e) := by rw [h]
        _ = e := by rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  exact hMP.trans hUinv

/-- **Poole's Theorem (Poole 1995, Theorem B):** topological group isomorphism
$S(n + 1, \mathbb{R}) \simeq \mathrm{Aff}_n(\mathbb{R})$ induced by contragredient conjugation
$M \mapsto ((P^{-1} M P)^{-1})^\top$ with $P = \mathrm{pooleBasisGL}\,n$. -/
noncomputable def stochasticGroupContinuousMulEquivAffine (n : ℕ) :
    stochasticGroup (Fin (n + 1)) ≃ₜ* realAffineSubgroup n where
  toFun M := ⟨pooleAmbientEquiv n M.val,
      (mem_stochasticGroup_iff_pooleAmbientEquiv_mem n M.val).mp M.property⟩
  invFun B := ⟨(pooleAmbientEquiv n).symm B.val, by
    rw [mem_stochasticGroup_iff_pooleAmbientEquiv_mem, ContinuousMulEquiv.apply_symm_apply]
    exact B.property⟩
  left_inv M := Subtype.ext ((pooleAmbientEquiv n).symm_apply_apply M.val)
  right_inv B := Subtype.ext ((pooleAmbientEquiv n).apply_symm_apply B.val)
  map_mul' M₁ M₂ := Subtype.ext (map_mul (pooleAmbientEquiv n) M₁.val M₂.val)
  continuous_toFun :=
    ((pooleAmbientEquiv n).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((pooleAmbientEquiv n).symm.continuous.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_stochasticGroupContinuousMulEquivAffine_apply (n : ℕ)
    (M : stochasticGroup (Fin (n + 1))) :
    (((stochasticGroupContinuousMulEquivAffine n M : realAffineSubgroup n) :
        GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      ((((pooleBasisGL n)⁻¹ * M.val * pooleBasisGL n)⁻¹ : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ := by
  change (contragredientUnit (MulAut.conj (pooleBasisGL n)⁻¹ M.val)).val = _
  simp [contragredientUnit]

@[simp]
theorem coe_stochasticGroupContinuousMulEquivAffine_symm_apply (n : ℕ)
    (B : realAffineSubgroup n) :
    ((((stochasticGroupContinuousMulEquivAffine n).symm B : stochasticGroup (Fin (n + 1))) :
        GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      (pooleBasisGL n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
        ((B.val⁻¹ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ *
        (((pooleBasisGL n)⁻¹ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  change ((MulAut.conj (pooleBasisGL n)⁻¹).symm (contragredientUnit B.val)).val = _
  simp [contragredientUnit]

/-- Poole's isomorphism inverts determinants: `det (Φ M) = (det M)⁻¹`. -/
theorem det_stochasticGroupContinuousMulEquivAffine (n : ℕ)
    (M : stochasticGroup (Fin (n + 1))) :
    (((stochasticGroupContinuousMulEquivAffine n M : realAffineSubgroup n) :
        GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det =
      ((M : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det⁻¹ := by
  rw [coe_stochasticGroupContinuousMulEquivAffine_apply, det_transpose]
  let U : GL (Fin (n + 1)) ℝ := (pooleBasisGL n)⁻¹ * M.val * pooleBasisGL n
  have hinv : (U⁻¹).val.det = U.val.det⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
  change (U⁻¹).val.det = M.val.val.det⁻¹
  rw [hinv]
  congr 1
  let P := pooleBasisGL n
  have hUdet : U.val.det = (P⁻¹).val.det * M.val.val.det * P.val.det := by
    dsimp only [U, P]
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul]
  have hP : (P⁻¹).val.det * P.val.det = 1 := by
    rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
  rw [hUdet]
  calc
    (P⁻¹).val.det * M.val.val.det * P.val.det = ((P⁻¹).val.det * P.val.det) * M.val.val.det := by
        ring
    _ = M.val.val.det := by rw [hP, one_mul]

end PooleIsomorphism

end Matrix
