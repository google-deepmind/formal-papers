module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiple-Choice RLT1 Bilinear Linearization and Guignard Row-Column Splitting

Reusable optimization infrastructure over `ℝ` for bilinear multiple-choice programs,
built on `Optimization.IsBinary`, `Optimization.IsBinaryVec`, `Optimization.IsUnitIntervalVec`
(`PaperLib.Optimization.IntegerProgramming.BlockFixing`) and `PaperLib.UnitCommitment.rowSum`,
`PaperLib.UnitCommitment.colSum`, `PaperLib.UnitCommitment.grandSum`,
`PaperLib.UnitCommitment.IsBinaryMatrix`, `PaperLib.UnitCommitment.IsUnitBoxMatrix`
(`PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum`):

1. **Multiple-choice simplex and binary selection vectors**: `IsMultipleChoiceVec`,
   `IsBinaryMultipleChoiceVec`, index nonemptiness, unique active coordinate `activeCoord`,
   convexity and compactness of the simplex, finiteness, and canonical equivalence and cardinality
   `|A|` of binary multiple-choice vectors (`equivIsBinaryMultipleChoiceVec`,
   `card_isBinaryMultipleChoiceVec`).
2. **Outer products, bilinear pairings, and RLT1 coupling**: `outerProdMatrix`, `bilinearSum`,
   `IsRLTCoupled`, one-sided row and column relaxations `IsRLTRowRelaxed` and `IsRLTColRelaxed`,
   transposition duality, nonemptiness, convexity, closedness, and compactness.
3. **Sherali--Adams RLT1 exactness**: one-sided binary sufficiency
   (`eq_outerProdMatrix_of_binary_left`, `eq_outerProdMatrix_of_binary_right`), uniqueness
   (`isRLTCoupled_iff_eq_outerProdMatrix`), integrality and logical equivalences
   (`IsRLTCoupled.isBinaryMatrix`, `IsRLTCoupled.entry_eq_zero_iff`,
   `IsRLTCoupled.entry_eq_one_iff`), objective preservation, bundled equivalence
   `rltMultipleChoiceEquiv`, objective image and infimum equality (`rltMultipleChoice_image_eq`,
   `sInf_rltMultipleChoice_eq`), and global-minimizer equivalence (`isMinOn_rltMultipleChoice_iff`).
4. **Guignard symmetric row-column half-splitting**: exact half-split identity
   `bilinearSum_half_split`, explicit vertex minimizers `rowMinMatrix` and `colMinMatrix` attaining
   row- and column-relaxed minima with closed-form `Finset.inf'` values, and combined Guignard
   lower bounds `guignard_halfSplit_le` and `guignard_halfSplit_minMatrix_le`.
5. **Sharpness and benchmark witnesses**: `Fin 2` fractional RLT1 non-uniqueness and strict LP
   relaxation gap under `G = 1`, `Fin 1` infeasibility under inequality-choice weakening, and
   non-vacuous `Fin 2` binary RLT1 uniqueness.

## Main declarations

- **Multiple-choice vectors**: `Optimization.IsMultipleChoiceVec`,
  `Optimization.IsBinaryMultipleChoiceVec`, `Optimization.IsMultipleChoiceVec.nonempty`,
  `Optimization.IsBinaryMultipleChoiceVec.existsUnique_eq_one`, `Optimization.activeCoord`,
  `Optimization.activeCoord_spec`, `Optimization.eq_zero_of_ne_activeCoord`,
  `Optimization.apply_eq_ite_activeCoord`, `Optimization.convex_isMultipleChoiceVec`,
  `Optimization.isCompact_isMultipleChoiceVec`, `Optimization.finite_isBinaryMultipleChoiceVec`,
  `Optimization.equivIsBinaryMultipleChoiceVec`, `Optimization.card_isBinaryMultipleChoiceVec`.
- **Outer products & RLT1 systems**: `Optimization.outerProdMatrix`, `Optimization.bilinearSum`,
  `Optimization.IsRLTCoupled`, `Optimization.IsRLTRowRelaxed`, `Optimization.IsRLTColRelaxed`,
  `Optimization.rowSum_outerProdMatrix`, `Optimization.colSum_outerProdMatrix`,
  `Optimization.bilinearSum_outerProdMatrix`, `Optimization.continuous_bilinearSum`,
  `Optimization.isRLTCoupled_outerProdMatrix`, `Optimization.nonempty_isRLTRowRelaxed`,
  `Optimization.nonempty_isRLTColRelaxed`, `Optimization.nonempty_isRLTCoupled`,
  `Optimization.convex_isRLTCoupled`, `Optimization.isCompact_isRLTCoupled`.
- **Sherali--Adams RLT1 exactness**: `Optimization.eq_outerProdMatrix_of_binary_left`,
  `Optimization.eq_outerProdMatrix_of_binary_right`,
  `Optimization.IsRLTCoupled.eq_outerProdMatrix_of_left`,
  `Optimization.IsRLTCoupled.eq_outerProdMatrix_of_right`,
  `Optimization.isRLTCoupled_iff_eq_outerProdMatrix`,
  `Optimization.IsRLTCoupled.isBinaryMatrix`, `Optimization.IsRLTCoupled.entry_eq_zero_iff`,
  `Optimization.IsRLTCoupled.entry_eq_one_iff`, `Optimization.IsRLTCoupled.bilinearSum_eq`,
  `Optimization.rltMultipleChoiceEquiv`, `Optimization.rltMultipleChoice_image_eq`,
  `Optimization.sInf_rltMultipleChoice_eq`, `Optimization.isMinOn_rltMultipleChoice_iff`.
- **Guignard half-split relaxation**: `Optimization.bilinearSum_half_split`,
  `Optimization.rowArgMin`, `Optimization.rowMinMatrix`,
  `Optimization.isRLTRowRelaxed_rowMinMatrix`, `Optimization.isBinaryMatrix_rowMinMatrix`,
  `Optimization.bilinearSum_rowMinMatrix`, `Optimization.bilinearSum_rowMinMatrix_le`,
  `Optimization.isMinOn_bilinearSum_rowMinMatrix`, `Optimization.colArgMin`,
  `Optimization.colMinMatrix`, `Optimization.isRLTColRelaxed_colMinMatrix`,
  `Optimization.isBinaryMatrix_colMinMatrix`, `Optimization.bilinearSum_colMinMatrix`,
  `Optimization.bilinearSum_colMinMatrix_le`, `Optimization.isMinOn_bilinearSum_colMinMatrix`,
  `Optimization.guignard_halfSplit_le`, `Optimization.guignard_halfSplit_minMatrix_le`,
  `Optimization.guignard_halfSplit_inf'_le`.
- **Sharpness & witnesses**: `Optimization.exists_fractional_rlt_nonunique_witness`,
  `Optimization.exists_rlt_strict_lp_gap_witness`,
  `Optimization.not_isRLTCoupled_ineq_choice_fin_one`,
  `Optimization.exists_binary_rlt_unique_fin_two`.

## References

* Laureano F. Escudero, M. Araceli Garín, Aitziber Unzueta, *A methodology for the cross-dock
  door platforms design under uncertainty*, arXiv:2403.03686 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Optimization

open scoped Matrix

/-! ### 1. Multiple-choice vectors and active coordinates -/

section MultipleChoiceVec

variable {A : Type*} [Fintype A]

/-- A real vector `x : A → ℝ` is a continuous multiple-choice (probability simplex) vector if
`x ∈ [0, 1]^A` and `∑ a : A, x a = 1`. -/
def IsMultipleChoiceVec (x : A → ℝ) : Prop :=
  IsUnitIntervalVec x ∧ ∑ a : A, x a = 1

lemma isMultipleChoiceVec_def (x : A → ℝ) :
    IsMultipleChoiceVec x = (IsUnitIntervalVec x ∧ ∑ a : A, x a = 1) := rfl

@[simp, grind =]
lemma isMultipleChoiceVec_iff {x : A → ℝ} :
    IsMultipleChoiceVec x ↔ IsUnitIntervalVec x ∧ ∑ a : A, x a = 1 := Iff.rfl

/-- Every coordinate of a multiple-choice vector lies in `[0, 1]`. -/
theorem IsMultipleChoiceVec.isUnitIntervalVec {x : A → ℝ} (hx : IsMultipleChoiceVec x) :
    IsUnitIntervalVec x := hx.1

/-- Every coordinate of a multiple-choice vector is nonnegative. -/
theorem IsMultipleChoiceVec.nonneg {x : A → ℝ} (hx : IsMultipleChoiceVec x) (a : A) :
    0 ≤ x a := ((isUnitIntervalVec_iff.mp hx.1) a).1

/-- Every coordinate of a multiple-choice vector is at most `1`. -/
theorem IsMultipleChoiceVec.le_one {x : A → ℝ} (hx : IsMultipleChoiceVec x) (a : A) :
    x a ≤ 1 := ((isUnitIntervalVec_iff.mp hx.1) a).2

/-- The coordinates of a multiple-choice vector sum to `1`. -/
theorem IsMultipleChoiceVec.sum_eq_one {x : A → ℝ} (hx : IsMultipleChoiceVec x) :
    ∑ a : A, x a = 1 := hx.2

/-- Nonnegativity and unit sum automatically imply `IsMultipleChoiceVec x` (bounding each entry by
`1`). -/
theorem isMultipleChoiceVec_of_nonneg_of_sum_eq_one {x : A → ℝ}
    (hx0 : ∀ a : A, 0 ≤ x a) (hx1 : ∑ a : A, x a = 1) : IsMultipleChoiceVec x := by
  refine ⟨isUnitIntervalVec_iff.mpr fun a ↦ ⟨hx0 a, ?_⟩, hx1⟩
  have hLe : x a ≤ ∑ a' : A, x a' :=
    Finset.single_le_sum (fun a' _ ↦ hx0 a') (Finset.mem_univ a)
  linarith

/-- Any index type supporting a multiple-choice vector is nonempty. -/
theorem IsMultipleChoiceVec.nonempty {x : A → ℝ} (hx : IsMultipleChoiceVec x) : Nonempty A := by
  by_contra hEmpty
  have hZero : ∑ a : A, x a = 0 := Finset.sum_eq_zero fun a _ ↦ False.elim (hEmpty ⟨a⟩)
  linarith [hx.sum_eq_one]

/-- A real vector `x : A → ℝ` is a binary multiple-choice vector if `x ∈ {0, 1}^A` and
`∑ a : A, x a = 1`. -/
def IsBinaryMultipleChoiceVec (x : A → ℝ) : Prop :=
  IsBinaryVec x ∧ ∑ a : A, x a = 1

lemma isBinaryMultipleChoiceVec_def (x : A → ℝ) :
    IsBinaryMultipleChoiceVec x = (IsBinaryVec x ∧ ∑ a : A, x a = 1) := rfl

@[simp, grind =]
lemma isBinaryMultipleChoiceVec_iff {x : A → ℝ} :
    IsBinaryMultipleChoiceVec x ↔ IsBinaryVec x ∧ ∑ a : A, x a = 1 := Iff.rfl

/-- Every binary multiple-choice vector is binary. -/
theorem IsBinaryMultipleChoiceVec.isBinaryVec {x : A → ℝ} (hx : IsBinaryMultipleChoiceVec x) :
    IsBinaryVec x := hx.1

/-- Every binary multiple-choice vector is a multiple-choice vector. -/
theorem IsBinaryMultipleChoiceVec.isMultipleChoiceVec {x : A → ℝ}
    (hx : IsBinaryMultipleChoiceVec x) : IsMultipleChoiceVec x :=
  ⟨hx.1.isUnitIntervalVec, hx.2⟩

/-- Any index type supporting a binary multiple-choice vector is nonempty. -/
theorem IsBinaryMultipleChoiceVec.nonempty {x : A → ℝ} (hx : IsBinaryMultipleChoiceVec x) :
    Nonempty A := hx.isMultipleChoiceVec.nonempty

/-- Every standard basis vector `a ↦ if a = a₀ then 1 else 0` is binary multiple-choice. -/
theorem isBinaryMultipleChoiceVec_ite [DecidableEq A] (a₀ : A) :
    IsBinaryMultipleChoiceVec (fun a ↦ if a = a₀ then (1 : ℝ) else 0) := by
  refine ⟨isBinaryVec_iff.mpr fun a ↦ ?_, ?_⟩
  · by_cases h : a = a₀ <;> simp [h, isBinary_iff]
  · simp

/-- On any nonempty finite index type `A`, there exists a binary multiple-choice vector. -/
theorem exists_isBinaryMultipleChoiceVec [Nonempty A] :
    ∃ x : A → ℝ, IsBinaryMultipleChoiceVec x := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact ⟨_, isBinaryMultipleChoiceVec_ite a₀⟩

/-- Every binary multiple-choice vector has a unique active coordinate `a` with `x a = 1`. -/
theorem IsBinaryMultipleChoiceVec.existsUnique_eq_one {x : A → ℝ}
    (hx : IsBinaryMultipleChoiceVec x) : ∃! a : A, x a = 1 := by
  classical
  have hEx : ∃ a : A, x a = 1 := by
    by_contra hNo
    push Not at hNo
    have hAllZero : ∀ a : A, x a = 0 := fun a ↦
      ((isBinary_iff (x a)).mp ((isBinaryVec_iff.mp hx.1) a)).resolve_right (hNo a)
    have hSum : ∑ a : A, x a = 0 := Finset.sum_eq_zero fun a _ ↦ hAllZero a
    linarith [hx.2]
  obtain ⟨aStar, haStar⟩ := hEx
  refine ⟨aStar, haStar, fun a ha ↦ ?_⟩
  by_contra hne
  have hSub : ({a, aStar} : Finset A) ⊆ Finset.univ := Finset.subset_univ _
  have hLe : ∑ a' ∈ ({a, aStar} : Finset A), x a' ≤ ∑ a' : A, x a' :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub fun a' _ _ ↦ hx.isMultipleChoiceVec.nonneg a'
  rw [Finset.sum_pair hne, ha, haStar, hx.2] at hLe
  linarith

/-- The unique active coordinate `a* : A` satisfying `x a* = 1` for a binary multiple-choice
vector `x`. -/
noncomputable def activeCoord {x : A → ℝ} (hx : IsBinaryMultipleChoiceVec x) : A :=
  Classical.choose hx.existsUnique_eq_one.exists

/-- Specification of `activeCoord`: `x (activeCoord hx) = 1`. -/
theorem activeCoord_spec {x : A → ℝ} (hx : IsBinaryMultipleChoiceVec x) :
    x (activeCoord hx) = 1 :=
  Classical.choose_spec hx.existsUnique_eq_one.exists

/-- Any coordinate `a` with `x a = 1` equals `activeCoord hx`. -/
theorem eq_activeCoord_of_eq_one {x : A → ℝ} (hx : IsBinaryMultipleChoiceVec x) {a : A}
    (ha : x a = 1) : a = activeCoord hx :=
  hx.existsUnique_eq_one.unique ha (activeCoord_spec hx)

/-- Every coordinate `a ≠ activeCoord hx` of a binary multiple-choice vector vanishes. -/
theorem eq_zero_of_ne_activeCoord {x : A → ℝ} (hx : IsBinaryMultipleChoiceVec x) {a : A}
    (ha : a ≠ activeCoord hx) : x a = 0 := by
  have hBin := (isBinary_iff (x a)).mp ((isBinaryVec_iff.mp hx.1) a)
  exact hBin.resolve_right fun h1 ↦ ha (eq_activeCoord_of_eq_one hx h1)

/-- Indicator evaluation formula `x a = if a = activeCoord hx then 1 else 0` for a binary
multiple-choice vector `x`. -/
theorem apply_eq_ite_activeCoord {x : A → ℝ} (hx : IsBinaryMultipleChoiceVec x) (a : A)
    [Decidable (a = activeCoord hx)] :
    x a = if a = activeCoord hx then 1 else 0 := by
  split_ifs with h
  · rw [h, activeCoord_spec hx]
  · exact eq_zero_of_ne_activeCoord hx h

/-- Distinct coordinates of a binary multiple-choice vector have zero product. -/
theorem IsBinaryMultipleChoiceVec.mul_eq_zero_of_ne {x : A → ℝ}
    (hx : IsBinaryMultipleChoiceVec x) {a₁ a₂ : A} (hne : a₁ ≠ a₂) :
    x a₁ * x a₂ = 0 := by
  by_cases h1 : a₁ = activeCoord hx
  · have h2 : a₂ ≠ activeCoord hx := fun hEq ↦ hne (h1.trans hEq.symm)
    rw [eq_zero_of_ne_activeCoord hx h2, mul_zero]
  · rw [eq_zero_of_ne_activeCoord hx h1, zero_mul]

/-- The multiple-choice simplex `{x : A → ℝ | IsMultipleChoiceVec x}` is convex over `ℝ`. -/
theorem convex_isMultipleChoiceVec : Convex ℝ {x : A → ℝ | IsMultipleChoiceVec x} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, isMultipleChoiceVec_iff, isUnitIntervalVec_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact convex_Icc (0 : ℝ) 1 (hx.1 i) (hy.1 i) ha hb hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2, hy.2]
    linarith

/-- The multiple-choice simplex `{x : A → ℝ | IsMultipleChoiceVec x}` is closed in `A → ℝ`. -/
theorem isClosed_isMultipleChoiceVec : IsClosed {x : A → ℝ | IsMultipleChoiceVec x} := by
  have hEq : {x : A → ℝ | IsMultipleChoiceVec x} =
      (⋂ a : A, {x : A → ℝ | 0 ≤ x a} ∩ {x : A → ℝ | x a ≤ 1}) ∩
        {x : A → ℝ | ∑ a : A, x a = 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, isMultipleChoiceVec_iff, isUnitIntervalVec_iff,
      Set.mem_inter_iff, Set.mem_iInter]
  rw [hEq]
  refine IsClosed.inter (isClosed_iInter fun a ↦ IsClosed.inter ?_ ?_) ?_
  · exact isClosed_le continuous_const (continuous_apply a)
  · exact isClosed_le (continuous_apply a) continuous_const
  · exact isClosed_eq (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a)
      continuous_const

/-- The multiple-choice simplex `{x : A → ℝ | IsMultipleChoiceVec x}` is compact in `A → ℝ`. -/
theorem isCompact_isMultipleChoiceVec : IsCompact {x : A → ℝ | IsMultipleChoiceVec x} := by
  have hBox : IsCompact (Set.pi Set.univ fun _ : A ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hBox.of_isClosed_subset isClosed_isMultipleChoiceVec fun x hx a _ ↦ ?_
  exact ⟨hx.nonneg a, hx.le_one a⟩

/-- The set of binary multiple-choice vectors over a finite index type `A` is finite. -/
theorem finite_isBinaryMultipleChoiceVec : {x : A → ℝ | IsBinaryMultipleChoiceVec x}.Finite :=
  PaperLib.UnitCommitment.finite_isBinaryVec.subset fun x h a ↦
    (isBinary_iff (x a)).mp ((isBinaryVec_iff.mp h.1) a)

/-- Canonical bijection between coordinates `a : A` and binary multiple-choice vectors over `A`. -/
noncomputable def equivIsBinaryMultipleChoiceVec :
    A ≃ {x : A → ℝ // IsBinaryMultipleChoiceVec x} where
  toFun a := ⟨fun a' ↦ @ite _ (a' = a) (Classical.propDecidable _) 1 0, by
    classical exact isBinaryMultipleChoiceVec_ite a⟩
  invFun x := activeCoord x.property
  left_inv a := by
    classical
    exact (eq_activeCoord_of_eq_one (isBinaryMultipleChoiceVec_ite a) (by simp)).symm
  right_inv x := by
    classical
    exact Subtype.ext (funext fun a ↦ (apply_eq_ite_activeCoord x.property a).symm)

@[simp]
lemma equivIsBinaryMultipleChoiceVec_symm_apply
    (x : {x : A → ℝ // IsBinaryMultipleChoiceVec x}) :
    equivIsBinaryMultipleChoiceVec.symm x = activeCoord x.property := rfl

/-- The finite set of binary multiple-choice vectors over `A` has cardinality `Fintype.card A`. -/
theorem card_isBinaryMultipleChoiceVec :
    (finite_isBinaryMultipleChoiceVec (A := A)).toFinset.card = Fintype.card A := by
  refine Finset.card_bij (fun x hx ↦ activeCoord ((Set.Finite.mem_toFinset _).mp hx))
    (fun _ _ ↦ Finset.mem_univ _) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_) fun a _ ↦ ?_
  · classical
    ext a'
    rw [apply_eq_ite_activeCoord ((Set.Finite.mem_toFinset _).mp hx₁) a',
      apply_eq_ite_activeCoord ((Set.Finite.mem_toFinset _).mp hx₂) a', hEq]
  · refine ⟨(equivIsBinaryMultipleChoiceVec a).val,
      (Set.Finite.mem_toFinset _).mpr (equivIsBinaryMultipleChoiceVec a).property, ?_⟩
    exact equivIsBinaryMultipleChoiceVec.left_inv a

end MultipleChoiceVec

/-! ### 2. Outer products and bilinear matrix pairings -/

section OuterProductAndBilinearSum

variable {A B : Type*}

/-- The outer-product matrix `x ⊗ y : Matrix A B ℝ` with `(a, b)`-entry `x a * y b`. -/
def outerProdMatrix (x : A → ℝ) (y : B → ℝ) : Matrix A B ℝ :=
  Matrix.of fun a b ↦ x a * y b

lemma outerProdMatrix_def (x : A → ℝ) (y : B → ℝ) :
    outerProdMatrix x y = Matrix.of fun a b ↦ x a * y b := rfl

@[simp, grind =]
lemma outerProdMatrix_apply (x : A → ℝ) (y : B → ℝ) (a : A) (b : B) :
    outerProdMatrix x y a b = x a * y b := rfl

/-- Transposing an outer-product matrix swaps its factor vectors. -/
theorem outerProdMatrix_transpose (x : A → ℝ) (y : B → ℝ) :
    (outerProdMatrix x y)ᵀ = outerProdMatrix y x := by
  ext b a
  simp only [Matrix.transpose_apply, outerProdMatrix_apply, mul_comm]

/-- Row sums of `outerProdMatrix x y` scale `x` by `∑ b : B, y b`. -/
theorem rowSum_outerProdMatrix_eq_smul [Fintype B] (x : A → ℝ) (y : B → ℝ) :
    PaperLib.UnitCommitment.rowSum (outerProdMatrix x y) = (∑ b : B, y b) • x := by
  ext a
  rw [PaperLib.UnitCommitment.rowSum_apply]
  simp only [outerProdMatrix_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Column sums of `outerProdMatrix x y` scale `y` by `∑ a : A, x a`. -/
theorem colSum_outerProdMatrix_eq_smul [Fintype A] (x : A → ℝ) (y : B → ℝ) :
    PaperLib.UnitCommitment.colSum (outerProdMatrix x y) = (∑ a : A, x a) • y := by
  ext b
  rw [PaperLib.UnitCommitment.colSum_apply]
  simp only [outerProdMatrix_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul]

/-- When `∑ b : B, y b = 1`, the row-sum vector of `outerProdMatrix x y` equals `x`. -/
theorem rowSum_outerProdMatrix [Fintype B] {x : A → ℝ} {y : B → ℝ} (hy : ∑ b : B, y b = 1) :
    PaperLib.UnitCommitment.rowSum (outerProdMatrix x y) = x := by
  rw [rowSum_outerProdMatrix_eq_smul, hy, one_smul]

/-- When `∑ a : A, x a = 1`, the column-sum vector of `outerProdMatrix x y` equals `y`. -/
theorem colSum_outerProdMatrix [Fintype A] {x : A → ℝ} {y : B → ℝ} (hx : ∑ a : A, x a = 1) :
    PaperLib.UnitCommitment.colSum (outerProdMatrix x y) = y := by
  rw [colSum_outerProdMatrix_eq_smul, hx, one_smul]

/-- The outer product of two unit-interval vectors lies in the matrix unit box `[0, 1]^{A × B}`. -/
theorem isUnitBoxMatrix_outerProdMatrix {x : A → ℝ} {y : B → ℝ}
    (hx : IsUnitIntervalVec x) (hy : IsUnitIntervalVec y) :
    PaperLib.UnitCommitment.IsUnitBoxMatrix (outerProdMatrix x y) := by
  rw [PaperLib.UnitCommitment.isUnitBoxMatrix_iff]
  intro a b
  have hxa := (isUnitIntervalVec_iff.mp hx) a
  have hyb := (isUnitIntervalVec_iff.mp hy) b
  exact ⟨mul_nonneg hxa.1 hyb.1, (mul_le_of_le_one_left hyb.1 hxa.2).trans hyb.2⟩

/-- The outer product of two binary vectors is a binary matrix. -/
theorem isBinaryMatrix_outerProdMatrix {x : A → ℝ} {y : B → ℝ}
    (hx : IsBinaryVec x) (hy : IsBinaryVec y) :
    PaperLib.UnitCommitment.IsBinaryMatrix (outerProdMatrix x y) := by
  rw [PaperLib.UnitCommitment.isBinaryMatrix_iff]
  intro a b
  exact (isBinary_iff _).mp (((isBinaryVec_iff.mp hx) a).mul ((isBinaryVec_iff.mp hy) b))

/-- Bilinear matrix pairing `⟨G, V⟩ := ∑ a : A, ∑ b : B, G a b * V a b`. -/
def bilinearSum [Fintype A] [Fintype B] (G V : Matrix A B ℝ) : ℝ :=
  ∑ a : A, ∑ b : B, G a b * V a b

lemma bilinearSum_def [Fintype A] [Fintype B] (G V : Matrix A B ℝ) :
    bilinearSum G V = ∑ a : A, ∑ b : B, G a b * V a b := rfl

@[simp, grind =]
lemma bilinearSum_apply [Fintype A] [Fintype B] (G V : Matrix A B ℝ) :
    bilinearSum G V = ∑ a : A, ∑ b : B, G a b * V a b := rfl

/-- `bilinearSum G V` coincides with the grand sum of the Hadamard product `G ⊙ V`. -/
theorem bilinearSum_eq_grandSum_hadamard [Fintype A] [Fintype B] (G V : Matrix A B ℝ) :
    bilinearSum G V = PaperLib.UnitCommitment.grandSum (G ⊙ V) := by
  rw [bilinearSum_apply, PaperLib.UnitCommitment.grandSum_def]
  rfl

/-- `bilinearSum G V` coincides with the Frobenius trace `(Gᵀ * V).trace`. -/
theorem bilinearSum_eq_trace [Fintype A] [Fintype B] (G V : Matrix A B ℝ) :
    bilinearSum G V = (Gᵀ * V).trace := by
  rw [bilinearSum_eq_grandSum_hadamard, PaperLib.UnitCommitment.grandSum_hadamard_eq_trace]

/-- Transposing both arguments leaves `bilinearSum` invariant. -/
theorem bilinearSum_transpose [Fintype A] [Fintype B] (G V : Matrix A B ℝ) :
    bilinearSum Gᵀ Vᵀ = bilinearSum G V := by
  simp only [bilinearSum_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- `bilinearSum G 0 = 0`. -/
theorem bilinearSum_zero_right [Fintype A] [Fintype B] (G : Matrix A B ℝ) :
    bilinearSum G 0 = 0 := by
  simp [bilinearSum_apply]

/-- Additivity of `bilinearSum` in its second argument. -/
theorem bilinearSum_add_right [Fintype A] [Fintype B] (G V₁ V₂ : Matrix A B ℝ) :
    bilinearSum G (V₁ + V₂) = bilinearSum G V₁ + bilinearSum G V₂ := by
  simp only [bilinearSum_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtraction identity for `bilinearSum` in its second argument. -/
theorem bilinearSum_sub_right [Fintype A] [Fintype B] (G V₁ V₂ : Matrix A B ℝ) :
    bilinearSum G (V₁ - V₂) = bilinearSum G V₁ - bilinearSum G V₂ := by
  simp only [bilinearSum_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `bilinearSum` in its left matrix argument. -/
theorem bilinearSum_smul_left [Fintype A] [Fintype B] (γ : ℝ) (G V : Matrix A B ℝ) :
    bilinearSum (γ • G) V = γ * bilinearSum G V := by
  simp only [bilinearSum_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Scalar homogeneity of `bilinearSum` in its right matrix argument. -/
theorem bilinearSum_smul_right [Fintype A] [Fintype B] (γ : ℝ) (G V : Matrix A B ℝ) :
    bilinearSum G (γ • V) = γ * bilinearSum G V := by
  simp only [bilinearSum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Evaluating `bilinearSum G` on `outerProdMatrix x y` recovers `∑ a, ∑ b, G a b * x a * y b`. -/
theorem bilinearSum_outerProdMatrix [Fintype A] [Fintype B]
    (G : Matrix A B ℝ) (x : A → ℝ) (y : B → ℝ) :
    bilinearSum G (outerProdMatrix x y) = ∑ a : A, ∑ b : B, G a b * x a * y b := by
  simp only [bilinearSum_apply, outerProdMatrix_apply, mul_assoc]

/-- `bilinearSum G` is continuous on `Matrix A B ℝ`. -/
theorem continuous_bilinearSum [Fintype A] [Fintype B] (G : Matrix A B ℝ) :
    Continuous (fun V : Matrix A B ℝ ↦ bilinearSum G V) := by
  simp only [bilinearSum_def]
  exact continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
    continuous_const.mul (continuous_id.matrix_elem a b)

end OuterProductAndBilinearSum

/-! ### 3. RLT1 coupling systems and one-sided row/column relaxations -/

section RLTCoupling

variable {A B : Type*}

/-- One-sided RLT1 row relaxation: `V ∈ [0, 1]^{A × B}` with `rowSum V = x`. -/
def IsRLTRowRelaxed [Fintype B] (x : A → ℝ) (V : Matrix A B ℝ) : Prop :=
  PaperLib.UnitCommitment.IsUnitBoxMatrix V ∧ PaperLib.UnitCommitment.rowSum V = x

lemma isRLTRowRelaxed_def [Fintype B] (x : A → ℝ) (V : Matrix A B ℝ) :
    IsRLTRowRelaxed x V =
      (PaperLib.UnitCommitment.IsUnitBoxMatrix V ∧ PaperLib.UnitCommitment.rowSum V = x) := rfl

@[simp, grind =]
lemma isRLTRowRelaxed_iff [Fintype B] {x : A → ℝ} {V : Matrix A B ℝ} :
    IsRLTRowRelaxed x V ↔
      PaperLib.UnitCommitment.IsUnitBoxMatrix V ∧ PaperLib.UnitCommitment.rowSum V = x := Iff.rfl

/-- One-sided RLT1 column relaxation: `V ∈ [0, 1]^{A × B}` with `colSum V = y`. -/
def IsRLTColRelaxed [Fintype A] (y : B → ℝ) (V : Matrix A B ℝ) : Prop :=
  PaperLib.UnitCommitment.IsUnitBoxMatrix V ∧ PaperLib.UnitCommitment.colSum V = y

lemma isRLTColRelaxed_def [Fintype A] (y : B → ℝ) (V : Matrix A B ℝ) :
    IsRLTColRelaxed y V =
      (PaperLib.UnitCommitment.IsUnitBoxMatrix V ∧ PaperLib.UnitCommitment.colSum V = y) := rfl

@[simp, grind =]
lemma isRLTColRelaxed_iff [Fintype A] {y : B → ℝ} {V : Matrix A B ℝ} :
    IsRLTColRelaxed y V ↔
      PaperLib.UnitCommitment.IsUnitBoxMatrix V ∧ PaperLib.UnitCommitment.colSum V = y := Iff.rfl

/-- Level-1 Reformulation--Linearization Technique (RLT1) coupling system for `(x, y)`:
`V ∈ [0, 1]^{A × B}` with `rowSum V = x` and `colSum V = y`. -/
def IsRLTCoupled [Fintype A] [Fintype B] (x : A → ℝ) (y : B → ℝ) (V : Matrix A B ℝ) : Prop :=
  PaperLib.UnitCommitment.IsUnitBoxMatrix V ∧
    PaperLib.UnitCommitment.rowSum V = x ∧ PaperLib.UnitCommitment.colSum V = y

lemma isRLTCoupled_def [Fintype A] [Fintype B] (x : A → ℝ) (y : B → ℝ) (V : Matrix A B ℝ) :
    IsRLTCoupled x y V = (PaperLib.UnitCommitment.IsUnitBoxMatrix V ∧
      PaperLib.UnitCommitment.rowSum V = x ∧ PaperLib.UnitCommitment.colSum V = y) := rfl

@[simp, grind =]
lemma isRLTCoupled_iff [Fintype A] [Fintype B] {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ} :
    IsRLTCoupled x y V ↔
      PaperLib.UnitCommitment.IsUnitBoxMatrix V ∧
        PaperLib.UnitCommitment.rowSum V = x ∧ PaperLib.UnitCommitment.colSum V = y :=
  Iff.rfl

/-- Every entry of a row-relaxed RLT1 matrix is nonnegative. -/
theorem IsRLTRowRelaxed.nonneg [Fintype B] {x : A → ℝ} {V : Matrix A B ℝ}
    (h : IsRLTRowRelaxed x V) (a : A) (b : B) : 0 ≤ V a b :=
  ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff V).mp h.1 a b).1

/-- Every entry of a row-relaxed RLT1 matrix is at most `1`. -/
theorem IsRLTRowRelaxed.le_one [Fintype B] {x : A → ℝ} {V : Matrix A B ℝ}
    (h : IsRLTRowRelaxed x V) (a : A) (b : B) : V a b ≤ 1 :=
  ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff V).mp h.1 a b).2

/-- Every entry of a column-relaxed RLT1 matrix is nonnegative. -/
theorem IsRLTColRelaxed.nonneg [Fintype A] {y : B → ℝ} {V : Matrix A B ℝ}
    (h : IsRLTColRelaxed y V) (a : A) (b : B) : 0 ≤ V a b :=
  ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff V).mp h.1 a b).1

/-- Every entry of a column-relaxed RLT1 matrix is at most `1`. -/
theorem IsRLTColRelaxed.le_one [Fintype A] {y : B → ℝ} {V : Matrix A B ℝ}
    (h : IsRLTColRelaxed y V) (a : A) (b : B) : V a b ≤ 1 :=
  ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff V).mp h.1 a b).2

/-- Every entry of an RLT1-coupled matrix is nonnegative. -/
theorem IsRLTCoupled.nonneg [Fintype A] [Fintype B] {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ}
    (h : IsRLTCoupled x y V) (a : A) (b : B) : 0 ≤ V a b :=
  ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff V).mp h.1 a b).1

/-- Every entry of an RLT1-coupled matrix is at most `1`. -/
theorem IsRLTCoupled.le_one [Fintype A] [Fintype B] {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ}
    (h : IsRLTCoupled x y V) (a : A) (b : B) : V a b ≤ 1 :=
  ((PaperLib.UnitCommitment.isUnitBoxMatrix_iff V).mp h.1 a b).2

/-- An RLT1-coupled matrix satisfies the one-sided row relaxation. -/
theorem IsRLTCoupled.isRLTRowRelaxed [Fintype A] [Fintype B]
    {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ} (h : IsRLTCoupled x y V) :
    IsRLTRowRelaxed x V := ⟨h.1, h.2.1⟩

/-- An RLT1-coupled matrix satisfies the one-sided column relaxation. -/
theorem IsRLTCoupled.isRLTColRelaxed [Fintype A] [Fintype B]
    {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ} (h : IsRLTCoupled x y V) :
    IsRLTColRelaxed y V := ⟨h.1, h.2.2⟩

/-- `IsRLTCoupled x y V` is the conjunction of `IsRLTRowRelaxed x V` and `IsRLTColRelaxed y V`. -/
theorem isRLTCoupled_iff_row_and_col [Fintype A] [Fintype B]
    (x : A → ℝ) (y : B → ℝ) (V : Matrix A B ℝ) :
    IsRLTCoupled x y V ↔ IsRLTRowRelaxed x V ∧ IsRLTColRelaxed y V :=
  ⟨fun h ↦ ⟨h.isRLTRowRelaxed, h.isRLTColRelaxed⟩, fun ⟨hR, hC⟩ ↦ ⟨hR.1, hR.2, hC.2⟩⟩

/-- Column-relaxation membership is equivalent to row-relaxation membership of the transpose. -/
theorem isRLTColRelaxed_iff_isRLTRowRelaxed_transpose [Fintype A]
    (y : B → ℝ) (V : Matrix A B ℝ) :
    IsRLTColRelaxed y V ↔ IsRLTRowRelaxed y Vᵀ := by
  simp only [isRLTColRelaxed_iff, isRLTRowRelaxed_iff, PaperLib.UnitCommitment.isUnitBoxMatrix_iff,
    PaperLib.UnitCommitment.rowSum_transpose]
  exact and_congr_left' ⟨fun h b a ↦ h a b, fun h a b ↦ h b a⟩

/-- Transposition swaps `(x, y)` in `IsRLTCoupled`. -/
theorem isRLTCoupled_transpose_iff [Fintype A] [Fintype B]
    (x : A → ℝ) (y : B → ℝ) (V : Matrix A B ℝ) :
    IsRLTCoupled y x Vᵀ ↔ IsRLTCoupled x y V := by
  simp only [isRLTCoupled_iff, PaperLib.UnitCommitment.isUnitBoxMatrix_iff,
    PaperLib.UnitCommitment.rowSum_transpose, PaperLib.UnitCommitment.colSum_transpose]
  exact ⟨fun ⟨hBox, h1, h2⟩ ↦ ⟨fun a b ↦ hBox b a, h2, h1⟩,
    fun ⟨hBox, h1, h2⟩ ↦ ⟨fun b a ↦ hBox a b, h2, h1⟩⟩

/-- For any multiple-choice vectors `x` and `y`, `outerProdMatrix x y` is RLT1-coupled to
`(x, y)`. -/
theorem isRLTCoupled_outerProdMatrix [Fintype A] [Fintype B]
    {x : A → ℝ} {y : B → ℝ} (hx : IsMultipleChoiceVec x) (hy : IsMultipleChoiceVec y) :
    IsRLTCoupled x y (outerProdMatrix x y) :=
  ⟨isUnitBoxMatrix_outerProdMatrix hx.isUnitIntervalVec hy.isUnitIntervalVec,
    rowSum_outerProdMatrix hy.sum_eq_one, colSum_outerProdMatrix hx.sum_eq_one⟩

/-- When `x` and `y` are multiple-choice vectors, the RLT1-coupled feasible set is nonempty. -/
theorem nonempty_isRLTCoupled [Fintype A] [Fintype B]
    {x : A → ℝ} {y : B → ℝ} (hx : IsMultipleChoiceVec x) (hy : IsMultipleChoiceVec y) :
    {V : Matrix A B ℝ | IsRLTCoupled x y V}.Nonempty :=
  ⟨outerProdMatrix x y, isRLTCoupled_outerProdMatrix hx hy⟩

/-- The one-sided RLT1 row-relaxation set `{V | IsRLTRowRelaxed x V}` is convex over `ℝ`. -/
theorem convex_isRLTRowRelaxed [Fintype B] (x : A → ℝ) :
    Convex ℝ {V : Matrix A B ℝ | IsRLTRowRelaxed x V} := by
  intro V₁ hV₁ V₂ hV₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isRLTRowRelaxed_iff] at hV₁ hV₂ ⊢
  refine ⟨PaperLib.UnitCommitment.convex_isUnitBoxMatrix hV₁.1 hV₂.1 ha hb hab, ?_⟩
  rw [PaperLib.UnitCommitment.rowSum_add, PaperLib.UnitCommitment.rowSum_smul,
    PaperLib.UnitCommitment.rowSum_smul, hV₁.2, hV₂.2, ← add_smul, hab, one_smul]

/-- The one-sided RLT1 column-relaxation set `{V | IsRLTColRelaxed y V}` is convex over `ℝ`. -/
theorem convex_isRLTColRelaxed [Fintype A] (y : B → ℝ) :
    Convex ℝ {V : Matrix A B ℝ | IsRLTColRelaxed y V} := by
  intro V₁ hV₁ V₂ hV₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isRLTColRelaxed_iff] at hV₁ hV₂ ⊢
  refine ⟨PaperLib.UnitCommitment.convex_isUnitBoxMatrix hV₁.1 hV₂.1 ha hb hab, ?_⟩
  rw [PaperLib.UnitCommitment.colSum_add, PaperLib.UnitCommitment.colSum_smul,
    PaperLib.UnitCommitment.colSum_smul, hV₁.2, hV₂.2, ← add_smul, hab, one_smul]

/-- The RLT1 coupling polytope `{V | IsRLTCoupled x y V}` is convex over `ℝ`. -/
theorem convex_isRLTCoupled [Fintype A] [Fintype B] (x : A → ℝ) (y : B → ℝ) :
    Convex ℝ {V : Matrix A B ℝ | IsRLTCoupled x y V} := by
  have hEq : {V : Matrix A B ℝ | IsRLTCoupled x y V} =
      {V | IsRLTRowRelaxed x V} ∩ {V | IsRLTColRelaxed y V} := by
    ext V
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isRLTCoupled_iff_row_and_col]
  rw [hEq]
  exact (convex_isRLTRowRelaxed x).inter (convex_isRLTColRelaxed y)

private lemma continuous_matrix_entry {a : A} {b : B} :
    Continuous (fun V : Matrix A B ℝ ↦ V a b) :=
  continuous_id.matrix_elem a b

/-- The one-sided RLT1 row-relaxation set `{V | IsRLTRowRelaxed x V}` is closed. -/
theorem isClosed_isRLTRowRelaxed [Fintype B] (x : A → ℝ) :
    IsClosed {V : Matrix A B ℝ | IsRLTRowRelaxed x V} := by
  have hEq : {V : Matrix A B ℝ | IsRLTRowRelaxed x V} =
      (⋂ a : A, ⋂ b : B, {V : Matrix A B ℝ | 0 ≤ V a b} ∩ {V : Matrix A B ℝ | V a b ≤ 1}) ∩
        (⋂ a : A, {V : Matrix A B ℝ | ∑ b : B, V a b = x a}) := by
    ext V
    simp only [Set.mem_ofPred_eq, isRLTRowRelaxed_iff, PaperLib.UnitCommitment.isUnitBoxMatrix_iff,
      Set.mem_inter_iff, Set.mem_iInter, funext_iff, PaperLib.UnitCommitment.rowSum_apply]
  rw [hEq]
  refine IsClosed.inter (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    IsClosed.inter (isClosed_le continuous_const continuous_matrix_entry)
      (isClosed_le continuous_matrix_entry continuous_const)) ?_
  refine isClosed_iInter fun a ↦ isClosed_eq ?_ continuous_const
  exact continuous_finsetSum Finset.univ fun b _ ↦ continuous_matrix_entry

/-- The one-sided RLT1 column-relaxation set `{V | IsRLTColRelaxed y V}` is closed. -/
theorem isClosed_isRLTColRelaxed [Fintype A] (y : B → ℝ) :
    IsClosed {V : Matrix A B ℝ | IsRLTColRelaxed y V} := by
  have hEq : {V : Matrix A B ℝ | IsRLTColRelaxed y V} =
      (⋂ a : A, ⋂ b : B, {V : Matrix A B ℝ | 0 ≤ V a b} ∩ {V : Matrix A B ℝ | V a b ≤ 1}) ∩
        (⋂ b : B, {V : Matrix A B ℝ | ∑ a : A, V a b = y b}) := by
    ext V
    simp only [Set.mem_ofPred_eq, isRLTColRelaxed_iff, PaperLib.UnitCommitment.isUnitBoxMatrix_iff,
      Set.mem_inter_iff, Set.mem_iInter, funext_iff, PaperLib.UnitCommitment.colSum_apply]
  rw [hEq]
  refine IsClosed.inter (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
    IsClosed.inter (isClosed_le continuous_const continuous_matrix_entry)
      (isClosed_le continuous_matrix_entry continuous_const)) ?_
  refine isClosed_iInter fun b ↦ isClosed_eq ?_ continuous_const
  exact continuous_finsetSum Finset.univ fun a _ ↦ continuous_matrix_entry

/-- The RLT1 coupling polytope `{V | IsRLTCoupled x y V}` is closed. -/
theorem isClosed_isRLTCoupled [Fintype A] [Fintype B] (x : A → ℝ) (y : B → ℝ) :
    IsClosed {V : Matrix A B ℝ | IsRLTCoupled x y V} := by
  have hEq : {V : Matrix A B ℝ | IsRLTCoupled x y V} =
      {V | IsRLTRowRelaxed x V} ∩ {V | IsRLTColRelaxed y V} := by
    ext V
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isRLTCoupled_iff_row_and_col]
  rw [hEq]
  exact (isClosed_isRLTRowRelaxed x).inter (isClosed_isRLTColRelaxed y)

private lemma isCompact_isUnitBoxMatrix (A B : Type*) :
    IsCompact {V : Matrix A B ℝ | PaperLib.UnitCommitment.IsUnitBoxMatrix V} := by
  have hEq : {V : Matrix A B ℝ | PaperLib.UnitCommitment.IsUnitBoxMatrix V} =
      (Set.Icc (0 : ℝ) 1).matrix := by
    ext V
    simp [PaperLib.UnitCommitment.isUnitBoxMatrix_iff, Set.matrix, Set.mem_Icc]
  rw [hEq]
  exact isCompact_Icc.matrix

/-- The one-sided RLT1 row-relaxation set `{V | IsRLTRowRelaxed x V}` is compact. -/
theorem isCompact_isRLTRowRelaxed [Fintype B] (x : A → ℝ) :
    IsCompact {V : Matrix A B ℝ | IsRLTRowRelaxed x V} :=
  (isCompact_isUnitBoxMatrix A B).of_isClosed_subset
    (isClosed_isRLTRowRelaxed x) fun _ h ↦ h.1

/-- The one-sided RLT1 column-relaxation set `{V | IsRLTColRelaxed y V}` is compact. -/
theorem isCompact_isRLTColRelaxed [Fintype A] (y : B → ℝ) :
    IsCompact {V : Matrix A B ℝ | IsRLTColRelaxed y V} :=
  (isCompact_isUnitBoxMatrix A B).of_isClosed_subset
    (isClosed_isRLTColRelaxed y) fun _ h ↦ h.1

/-- The RLT1 coupling polytope `{V | IsRLTCoupled x y V}` is compact. -/
theorem isCompact_isRLTCoupled [Fintype A] [Fintype B] (x : A → ℝ) (y : B → ℝ) :
    IsCompact {V : Matrix A B ℝ | IsRLTCoupled x y V} :=
  (isCompact_isUnitBoxMatrix A B).of_isClosed_subset
    (isClosed_isRLTCoupled x y) fun _ h ↦ h.1

end RLTCoupling

/-! ### 4. Sherali--Adams RLT1 exactness for multiple-choice vectors -/

section SheraliAdamsExactness

variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Sherali--Adams RLT1 One-Sided Left Exactness**: if `x` is a binary multiple-choice vector,
`V` is entrywise nonnegative, `rowSum V = x`, and `colSum V = y` (with no binarity or simplex
restriction on `y`), then `V = outerProdMatrix x y`. -/
theorem eq_outerProdMatrix_of_binary_left {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ}
    (hx : IsBinaryMultipleChoiceVec x) (hV_nonneg : ∀ a b, 0 ≤ V a b)
    (hRow : PaperLib.UnitCommitment.rowSum V = x) (hCol : PaperLib.UnitCommitment.colSum V = y) :
    V = outerProdMatrix x y := by
  classical
  let aStar := activeCoord hx
  have hOffZero : ∀ a ≠ aStar, ∀ b : B, V a b = 0 := by
    intro a ha b
    have hLe : V a b ≤ ∑ b' : B, V a b' :=
      Finset.single_le_sum (fun b' _ ↦ hV_nonneg a b') (Finset.mem_univ b)
    have hRowA : ∑ b' : B, V a b' = 0 := by
      rw [← PaperLib.UnitCommitment.rowSum_apply V a, hRow]
      exact eq_zero_of_ne_activeCoord hx ha
    exact le_antisymm (hLe.trans hRowA.le) (hV_nonneg a b)
  ext a b
  rw [outerProdMatrix_apply]
  by_cases ha : a = aStar
  · subst ha
    have hColB : ∑ a' : A, V a' b = y b := by
      rw [← PaperLib.UnitCommitment.colSum_apply V b, hCol]
    have hSum : ∑ a' : A, V a' b = V aStar b := by
      refine Finset.sum_eq_single aStar ?_ (fun hMem ↦ absurd (Finset.mem_univ aStar) hMem)
      intro a' _ ha'
      exact hOffZero a' ha' b
    rw [activeCoord_spec hx, one_mul, ← hSum, hColB]
  · rw [hOffZero a ha b, eq_zero_of_ne_activeCoord hx ha, zero_mul]

/-- **Sherali--Adams RLT1 One-Sided Right Exactness**: symmetric to
`eq_outerProdMatrix_of_binary_left`, assuming `y` is a binary multiple-choice vector. -/
theorem eq_outerProdMatrix_of_binary_right {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ}
    (hy : IsBinaryMultipleChoiceVec y) (hV_nonneg : ∀ a b, 0 ≤ V a b)
    (hRow : PaperLib.UnitCommitment.rowSum V = x) (hCol : PaperLib.UnitCommitment.colSum V = y) :
    V = outerProdMatrix x y := by
  have hT : Vᵀ = outerProdMatrix y x :=
    eq_outerProdMatrix_of_binary_left hy (fun b a ↦ hV_nonneg a b)
      (by rw [PaperLib.UnitCommitment.rowSum_transpose, hCol])
      (by rw [PaperLib.UnitCommitment.colSum_transpose, hRow])
  have hTT := congrArg Matrix.transpose hT
  simpa [outerProdMatrix_transpose] using hTT

/-- Any matrix RLT1-coupled to `(x, y)` with binary multiple-choice `x` equals
`outerProdMatrix x y`. -/
theorem IsRLTCoupled.eq_outerProdMatrix_of_left {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ}
    (h : IsRLTCoupled x y V) (hx : IsBinaryMultipleChoiceVec x) :
    V = outerProdMatrix x y :=
  eq_outerProdMatrix_of_binary_left hx h.nonneg h.2.1 h.2.2

/-- Any matrix RLT1-coupled to `(x, y)` with binary multiple-choice `y` equals
`outerProdMatrix x y`. -/
theorem IsRLTCoupled.eq_outerProdMatrix_of_right {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ}
    (h : IsRLTCoupled x y V) (hy : IsBinaryMultipleChoiceVec y) :
    V = outerProdMatrix x y :=
  eq_outerProdMatrix_of_binary_right hy h.nonneg h.2.1 h.2.2

/-- Unique characterization of RLT1 coupling when `x` is binary multiple-choice and `y` is
multiple-choice: `IsRLTCoupled x y V ↔ V = outerProdMatrix x y`. -/
theorem isRLTCoupled_iff_eq_outerProdMatrix_of_left {x : A → ℝ} {y : B → ℝ}
    (hx : IsBinaryMultipleChoiceVec x) (hy : IsMultipleChoiceVec y) (V : Matrix A B ℝ) :
    IsRLTCoupled x y V ↔ V = outerProdMatrix x y :=
  ⟨fun h ↦ h.eq_outerProdMatrix_of_left hx,
    fun h ↦ h ▸ isRLTCoupled_outerProdMatrix hx.isMultipleChoiceVec hy⟩

/-- Unique characterization of RLT1 coupling when `x` is multiple-choice and `y` is binary
multiple-choice: `IsRLTCoupled x y V ↔ V = outerProdMatrix x y`. -/
theorem isRLTCoupled_iff_eq_outerProdMatrix_of_right {x : A → ℝ} {y : B → ℝ}
    (hx : IsMultipleChoiceVec x) (hy : IsBinaryMultipleChoiceVec y) (V : Matrix A B ℝ) :
    IsRLTCoupled x y V ↔ V = outerProdMatrix x y :=
  ⟨fun h ↦ h.eq_outerProdMatrix_of_right hy,
    fun h ↦ h ▸ isRLTCoupled_outerProdMatrix hx hy.isMultipleChoiceVec⟩

/-- For binary multiple-choice vectors `x` and `y`, `V` is RLT1-coupled to `(x, y)` if and only if
`V = outerProdMatrix x y`. -/
theorem isRLTCoupled_iff_eq_outerProdMatrix {x : A → ℝ} {y : B → ℝ}
    (hx : IsBinaryMultipleChoiceVec x) (hy : IsBinaryMultipleChoiceVec y) (V : Matrix A B ℝ) :
    IsRLTCoupled x y V ↔ V = outerProdMatrix x y :=
  isRLTCoupled_iff_eq_outerProdMatrix_of_left hx hy.isMultipleChoiceVec V

/-- Any matrix RLT1-coupled to a pair of binary multiple-choice vectors is automatically binary. -/
theorem IsRLTCoupled.isBinaryMatrix {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ}
    (h : IsRLTCoupled x y V) (hx : IsBinaryMultipleChoiceVec x)
    (hy : IsBinaryMultipleChoiceVec y) : PaperLib.UnitCommitment.IsBinaryMatrix V := by
  rw [h.eq_outerProdMatrix_of_left hx]
  exact isBinaryMatrix_outerProdMatrix hx.isBinaryVec hy.isBinaryVec

/-- Logical zero-product equivalence: for binary multiple-choice `(x, y)` and RLT1-coupled `V`,
`V a b = 0 ↔ x a = 0 ∨ y b = 0`. -/
theorem IsRLTCoupled.entry_eq_zero_iff {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ}
    (h : IsRLTCoupled x y V) (hx : IsBinaryMultipleChoiceVec x)
    (hy : IsBinaryMultipleChoiceVec y) (a : A) (b : B) :
    V a b = 0 ↔ x a = 0 ∨ y b = 0 := by
  rw [h.eq_outerProdMatrix_of_left hx, outerProdMatrix_apply]
  exact ((isBinaryVec_iff.mp hx.1) a).mul_eq_zero_iff ((isBinaryVec_iff.mp hy.1) b)

/-- Logical conjunction equivalence: for binary multiple-choice `(x, y)` and RLT1-coupled `V`,
`V a b = 1 ↔ x a = 1 ∧ y b = 1`. -/
theorem IsRLTCoupled.entry_eq_one_iff {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ}
    (h : IsRLTCoupled x y V) (hx : IsBinaryMultipleChoiceVec x)
    (hy : IsBinaryMultipleChoiceVec y) (a : A) (b : B) :
    V a b = 1 ↔ x a = 1 ∧ y b = 1 := by
  rw [h.eq_outerProdMatrix_of_left hx, outerProdMatrix_apply]
  exact ((isBinaryVec_iff.mp hx.1) a).mul_eq_one_iff ((isBinaryVec_iff.mp hy.1) b)

/-- Objective preservation: for binary multiple-choice `x` (or `y`) and RLT1-coupled `V`,
`bilinearSum G V = ∑ a : A, ∑ b : B, G a b * x a * y b`. -/
theorem IsRLTCoupled.bilinearSum_eq {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ}
    (h : IsRLTCoupled x y V) (hx : IsBinaryMultipleChoiceVec x) (G : Matrix A B ℝ) :
    bilinearSum G V = ∑ a : A, ∑ b : B, G a b * x a * y b := by
  rw [h.eq_outerProdMatrix_of_left hx, bilinearSum_outerProdMatrix]

/-- Bundled equivalence between binary multiple-choice pairs `(x, y)` satisfying `P x y` and
RLT1-linearized triples `(x, y, V)` satisfying `P x y ∧ IsRLTCoupled x y V`. -/
def rltMultipleChoiceEquiv (P : (A → ℝ) → (B → ℝ) → Prop) :
    {p : (A → ℝ) × (B → ℝ) //
      IsBinaryMultipleChoiceVec p.1 ∧ IsBinaryMultipleChoiceVec p.2 ∧ P p.1 p.2} ≃
    {q : (A → ℝ) × (B → ℝ) × Matrix A B ℝ //
      IsBinaryMultipleChoiceVec q.1 ∧ IsBinaryMultipleChoiceVec q.2.1 ∧
        P q.1 q.2.1 ∧ IsRLTCoupled q.1 q.2.1 q.2.2} where
  toFun p :=
    ⟨(p.val.1, p.val.2, outerProdMatrix p.val.1 p.val.2), p.property.1, p.property.2.1,
      p.property.2.2,
      isRLTCoupled_outerProdMatrix p.property.1.isMultipleChoiceVec
        p.property.2.1.isMultipleChoiceVec⟩
  invFun q := ⟨(q.val.1, q.val.2.1), q.property.1, q.property.2.1, q.property.2.2.1⟩
  left_inv p := Subtype.ext rfl
  right_inv q := by
    apply Subtype.ext
    have hV : q.val.2.2 = outerProdMatrix q.val.1 q.val.2.1 :=
      q.property.2.2.2.eq_outerProdMatrix_of_left q.property.1
    exact Prod.ext rfl (Prod.ext rfl hV.symm)

@[simp]
lemma rltMultipleChoiceEquiv_apply (P : (A → ℝ) → (B → ℝ) → Prop)
    (p : {p : (A → ℝ) × (B → ℝ) //
      IsBinaryMultipleChoiceVec p.1 ∧ IsBinaryMultipleChoiceVec p.2 ∧ P p.1 p.2}) :
    (rltMultipleChoiceEquiv P p).val = (p.val.1, p.val.2, outerProdMatrix p.val.1 p.val.2) := rfl

@[simp]
lemma rltMultipleChoiceEquiv_symm_apply (P : (A → ℝ) → (B → ℝ) → Prop)
    (q : {q : (A → ℝ) × (B → ℝ) × Matrix A B ℝ //
      IsBinaryMultipleChoiceVec q.1 ∧ IsBinaryMultipleChoiceVec q.2.1 ∧
        P q.1 q.2.1 ∧ IsRLTCoupled q.1 q.2.1 q.2.2}) :
    ((rltMultipleChoiceEquiv P).symm q).val = (q.val.1, q.val.2.1) := rfl

/-- The RLT1 linearization equivalence `rltMultipleChoiceEquiv` preserves objective values. -/
theorem rltMultipleChoiceEquiv_obj (P : (A → ℝ) → (B → ℝ) → Prop)
    (c₀ : (A → ℝ) → (B → ℝ) → ℝ) (G : Matrix A B ℝ)
    (p : {p : (A → ℝ) × (B → ℝ) //
      IsBinaryMultipleChoiceVec p.1 ∧ IsBinaryMultipleChoiceVec p.2 ∧ P p.1 p.2}) :
    c₀ (rltMultipleChoiceEquiv P p).val.1 (rltMultipleChoiceEquiv P p).val.2.1 +
        bilinearSum G (rltMultipleChoiceEquiv P p).val.2.2 =
      c₀ p.val.1 p.val.2 + ∑ a : A, ∑ b : B, G a b * p.val.1 a * p.val.2 b := by
  simp only [rltMultipleChoiceEquiv_apply, bilinearSum_outerProdMatrix]

/-- Exact equality of objective value images between the binary bilinear multiple-choice program
and its RLT1-linearized MILP reformulation. -/
theorem rltMultipleChoice_image_eq (P : (A → ℝ) → (B → ℝ) → Prop)
    (c₀ : (A → ℝ) → (B → ℝ) → ℝ) (G : Matrix A B ℝ) :
    ((fun p : (A → ℝ) × (B → ℝ) ↦
        c₀ p.1 p.2 + ∑ a : A, ∑ b : B, G a b * p.1 a * p.2 b) ''
      {p | IsBinaryMultipleChoiceVec p.1 ∧ IsBinaryMultipleChoiceVec p.2 ∧ P p.1 p.2}) =
    ((fun q : (A → ℝ) × (B → ℝ) × Matrix A B ℝ ↦ c₀ q.1 q.2.1 + bilinearSum G q.2.2) ''
      {q | IsBinaryMultipleChoiceVec q.1 ∧ IsBinaryMultipleChoiceVec q.2.1 ∧
        P q.1 q.2.1 ∧ IsRLTCoupled q.1 q.2.1 q.2.2}) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(rltMultipleChoiceEquiv P ⟨p, hp⟩).val, (rltMultipleChoiceEquiv P ⟨p, hp⟩).property, ?_⟩
    exact rltMultipleChoiceEquiv_obj P c₀ G ⟨p, hp⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(q.1, q.2.1), ⟨hq.1, hq.2.1, hq.2.2.1⟩, ?_⟩
    dsimp only
    rw [hq.2.2.2.bilinearSum_eq hq.1 G]

/-- Coincidence of optimal infimal values (`sInf`) between the binary bilinear multiple-choice
program and its RLT1-linearized MILP reformulation. -/
theorem sInf_rltMultipleChoice_eq (P : (A → ℝ) → (B → ℝ) → Prop)
    (c₀ : (A → ℝ) → (B → ℝ) → ℝ) (G : Matrix A B ℝ) :
    sInf ((fun p : (A → ℝ) × (B → ℝ) ↦
        c₀ p.1 p.2 + ∑ a : A, ∑ b : B, G a b * p.1 a * p.2 b) ''
      {p | IsBinaryMultipleChoiceVec p.1 ∧ IsBinaryMultipleChoiceVec p.2 ∧ P p.1 p.2}) =
    sInf ((fun q : (A → ℝ) × (B → ℝ) × Matrix A B ℝ ↦ c₀ q.1 q.2.1 + bilinearSum G q.2.2) ''
      {q | IsBinaryMultipleChoiceVec q.1 ∧ IsBinaryMultipleChoiceVec q.2.1 ∧
        P q.1 q.2.1 ∧ IsRLTCoupled q.1 q.2.1 q.2.2}) := by
  rw [rltMultipleChoice_image_eq P c₀ G]

/-- Equivalence of `IsMinOn` between the binary bilinear multiple-choice program and its
RLT1-linearized MILP reformulation at `(x, y)` and `(x, y, outerProdMatrix x y)`. -/
theorem isMinOn_rltMultipleChoice_iff (P : (A → ℝ) → (B → ℝ) → Prop)
    (c₀ : (A → ℝ) → (B → ℝ) → ℝ) (G : Matrix A B ℝ) (x : A → ℝ) (y : B → ℝ) :
    IsMinOn (fun p : (A → ℝ) × (B → ℝ) ↦
        c₀ p.1 p.2 + ∑ a : A, ∑ b : B, G a b * p.1 a * p.2 b)
      {p | IsBinaryMultipleChoiceVec p.1 ∧ IsBinaryMultipleChoiceVec p.2 ∧ P p.1 p.2} (x, y) ↔
    IsMinOn (fun q : (A → ℝ) × (B → ℝ) × Matrix A B ℝ ↦ c₀ q.1 q.2.1 + bilinearSum G q.2.2)
      {q | IsBinaryMultipleChoiceVec q.1 ∧ IsBinaryMultipleChoiceVec q.2.1 ∧
        P q.1 q.2.1 ∧ IsRLTCoupled q.1 q.2.1 q.2.2}
      (x, y, outerProdMatrix x y) := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hMin q hq
    have hLe := hMin (q.1, q.2.1) ⟨hq.1, hq.2.1, hq.2.2.1⟩
    dsimp only at hLe ⊢
    rw [bilinearSum_outerProdMatrix, hq.2.2.2.bilinearSum_eq hq.1 G]
    exact hLe
  · intro hMin p hp
    have hLe := hMin (p.1, p.2, outerProdMatrix p.1 p.2)
      ⟨hp.1, hp.2.1, hp.2.2,
        isRLTCoupled_outerProdMatrix hp.1.isMultipleChoiceVec hp.2.1.isMultipleChoiceVec⟩
    dsimp only at hLe ⊢
    rw [bilinearSum_outerProdMatrix, bilinearSum_outerProdMatrix] at hLe
    exact hLe

end SheraliAdamsExactness

/-! ### 5. Guignard symmetric row-column splitting relaxation -/

section GuignardHalfSplit

section HalfSplitBasic

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Symmetric half-split identity `(1 / 2) * bilinearSum G V + (1 / 2) * bilinearSum G V =
bilinearSum G V`. -/
theorem bilinearSum_half_split (G V : Matrix A B ℝ) :
    (1 / 2 : ℝ) * bilinearSum G V + (1 / 2 : ℝ) * bilinearSum G V = bilinearSum G V := by
  ring

/-- Scaled symmetric half-split identity `bilinearSum ((1 / 2) • G) V + bilinearSum ((1 / 2) • G) V
= bilinearSum G V`. -/
theorem bilinearSum_half_smul_add (G V : Matrix A B ℝ) :
    bilinearSum ((1 / 2 : ℝ) • G) V + bilinearSum ((1 / 2 : ℝ) • G) V = bilinearSum G V := by
  rw [bilinearSum_smul_left, bilinearSum_half_split]

end HalfSplitBasic

section RowMin

variable {A B : Type*} [Fintype B] [Nonempty B]

/-- Chosen minimizing column index `b*(a) : B` for `b ↦ G a b` on a nonempty finite type `B`. -/
noncomputable def rowArgMin (G : Matrix A B ℝ) (a : A) : B :=
  Classical.choose (Finset.exists_min_image (Finset.univ : Finset B) (fun b ↦ G a b)
    Finset.univ_nonempty)

/-- Optimality specification of `rowArgMin`: `G a (rowArgMin G a) ≤ G a b` for every `b : B`. -/
theorem rowArgMin_spec (G : Matrix A B ℝ) (a : A) (b : B) :
    G a (rowArgMin G a) ≤ G a b :=
  (Classical.choose_spec (Finset.exists_min_image (Finset.univ : Finset B) (fun b' ↦ G a b')
    Finset.univ_nonempty)).2 b (Finset.mem_univ b)

/-- Closed-form identification of `G a (rowArgMin G a)` with `Finset.univ.inf'`. -/
theorem rowArgMin_eq_inf' (G : Matrix A B ℝ) (a : A) :
    G a (rowArgMin G a) = Finset.univ.inf' Finset.univ_nonempty (fun b ↦ G a b) :=
  le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun b _ ↦ rowArgMin_spec G a b)
    (Finset.inf'_le (fun b ↦ G a b) (Finset.mem_univ (rowArgMin G a)))

/-- Closed-form identification of `G a (rowArgMin G a)` with `sInf (Set.range fun b ↦ G a b)`. -/
theorem rowArgMin_eq_sInf (G : Matrix A B ℝ) (a : A) :
    G a (rowArgMin G a) = sInf (Set.range fun b ↦ G a b) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨G a (rowArgMin G a), rowArgMin G a, rfl⟩ ?_
    rintro _ ⟨b, rfl⟩
    exact rowArgMin_spec G a b
  · exact csInf_le ⟨G a (rowArgMin G a), by rintro _ ⟨b, rfl⟩; exact rowArgMin_spec G a b⟩
      ⟨rowArgMin G a, rfl⟩

/-- Explicit extreme row-relaxation vertex matrix placing the entire row weight `x a` in column
`rowArgMin G a` and `0` in all other columns. -/
noncomputable def rowMinMatrix (G : Matrix A B ℝ) (x : A → ℝ) : Matrix A B ℝ := by
  classical
  exact Matrix.of fun a b ↦ if b = rowArgMin G a then x a else 0

lemma rowMinMatrix_def (G : Matrix A B ℝ) (x : A → ℝ) :
    rowMinMatrix G x = by
      classical
      exact Matrix.of fun a b ↦ if b = rowArgMin G a then x a else 0 := rfl

@[simp]
lemma rowMinMatrix_apply_self (G : Matrix A B ℝ) (x : A → ℝ) (a : A) :
    rowMinMatrix G x a (rowArgMin G a) = x a := by
  classical
  simp [rowMinMatrix]

@[simp]
lemma rowMinMatrix_apply_ne (G : Matrix A B ℝ) (x : A → ℝ) {a : A} {b : B}
    (hb : b ≠ rowArgMin G a) : rowMinMatrix G x a b = 0 := by
  classical
  simp [rowMinMatrix, hb]

lemma rowMinMatrix_apply (G : Matrix A B ℝ) (x : A → ℝ) (a : A) (b : B)
    [Decidable (b = rowArgMin G a)] :
    rowMinMatrix G x a b = if b = rowArgMin G a then x a else 0 := by
  split_ifs with h
  · rw [h, rowMinMatrix_apply_self]
  · exact rowMinMatrix_apply_ne G x h

/-- The row sum of `rowMinMatrix G x` equals `x`. -/
theorem rowSum_rowMinMatrix (G : Matrix A B ℝ) (x : A → ℝ) :
    PaperLib.UnitCommitment.rowSum (rowMinMatrix G x) = x := by
  ext a
  rw [PaperLib.UnitCommitment.rowSum_apply]
  rw [Finset.sum_eq_single (rowArgMin G a)
    (fun b _ hb ↦ rowMinMatrix_apply_ne G x hb)
    (fun hMem ↦ absurd (Finset.mem_univ _) hMem)]
  exact rowMinMatrix_apply_self G x a

/-- Whenever `x ∈ [0, 1]^A`, `rowMinMatrix G x` lies in the matrix unit box `[0, 1]^{A × B}`. -/
theorem isUnitBoxMatrix_rowMinMatrix (G : Matrix A B ℝ) {x : A → ℝ}
    (hx : IsUnitIntervalVec x) : PaperLib.UnitCommitment.IsUnitBoxMatrix (rowMinMatrix G x) := by
  rw [PaperLib.UnitCommitment.isUnitBoxMatrix_iff]
  intro a b
  classical
  rw [rowMinMatrix_apply]
  split_ifs
  · exact (isUnitIntervalVec_iff.mp hx) a
  · exact ⟨le_rfl, zero_le_one⟩

/-- Whenever `x ∈ [0, 1]^A` (in particular, when `IsMultipleChoiceVec x`), `rowMinMatrix G x`
is row-relaxation feasible for `x`. -/
theorem isRLTRowRelaxed_rowMinMatrix (G : Matrix A B ℝ) {x : A → ℝ}
    (hx : IsUnitIntervalVec x) : IsRLTRowRelaxed x (rowMinMatrix G x) :=
  ⟨isUnitBoxMatrix_rowMinMatrix G hx, rowSum_rowMinMatrix G x⟩

/-- Whenever `B` is nonempty and `x ∈ [0, 1]^A`, the one-sided row-relaxation set
`{V | IsRLTRowRelaxed x V}` is nonempty. -/
theorem nonempty_isRLTRowRelaxed {x : A → ℝ} (hx : IsUnitIntervalVec x) :
    {V : Matrix A B ℝ | IsRLTRowRelaxed x V}.Nonempty :=
  ⟨rowMinMatrix (0 : Matrix A B ℝ) x, isRLTRowRelaxed_rowMinMatrix 0 hx⟩

/-- Whenever `x` is binary (in particular, when `IsBinaryMultipleChoiceVec x`), `rowMinMatrix G x`
is a binary matrix. -/
theorem isBinaryMatrix_rowMinMatrix (G : Matrix A B ℝ) {x : A → ℝ}
    (hx : IsBinaryVec x) : PaperLib.UnitCommitment.IsBinaryMatrix (rowMinMatrix G x) := by
  rw [PaperLib.UnitCommitment.isBinaryMatrix_iff]
  intro a b
  classical
  rw [rowMinMatrix_apply]
  split_ifs
  · exact (isBinary_iff (x a)).mp ((isBinaryVec_iff.mp hx) a)
  · exact Or.inl rfl

end RowMin

section RowMinSum

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]

/-- Closed-form evaluation of `bilinearSum (γ • G) (rowMinMatrix G x)`. -/
theorem bilinearSum_rowMinMatrix (γ : ℝ) (G : Matrix A B ℝ) (x : A → ℝ) :
    bilinearSum (γ • G) (rowMinMatrix G x) = ∑ a : A, x a * (γ * G a (rowArgMin G a)) := by
  rw [bilinearSum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (rowArgMin G a)
    (fun b _ hb ↦ by rw [rowMinMatrix_apply_ne G x hb, mul_zero])
    (fun hMem ↦ absurd (Finset.mem_univ _) hMem)]
  simp only [Matrix.smul_apply, smul_eq_mul, rowMinMatrix_apply_self]
  ring

/-- Closed-form `Finset.inf'` evaluation of `bilinearSum (γ • G) (rowMinMatrix G x)` for
`0 ≤ γ`. -/
theorem bilinearSum_rowMinMatrix_eq_sum_inf' {γ : ℝ} (hγ : 0 ≤ γ)
    (G : Matrix A B ℝ) (x : A → ℝ) :
    bilinearSum (γ • G) (rowMinMatrix G x) =
      ∑ a : A, x a * Finset.univ.inf' Finset.univ_nonempty (fun b ↦ γ * G a b) := by
  rw [bilinearSum_rowMinMatrix]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' Finset.univ_nonempty _ fun b _ ↦
      mul_le_mul_of_nonneg_left (rowArgMin_spec G a b) hγ
  · exact Finset.inf'_le (fun b ↦ γ * G a b) (Finset.mem_univ (rowArgMin G a))

/-- `rowMinMatrix G x` attains the global minimum of `bilinearSum (γ • G)` over all
row-relaxed matrices `V` satisfying `IsRLTRowRelaxed x V` whenever `0 ≤ γ`. -/
theorem bilinearSum_rowMinMatrix_le {γ : ℝ} (hγ : 0 ≤ γ)
    (G : Matrix A B ℝ) {x : A → ℝ} {V : Matrix A B ℝ} (hV : IsRLTRowRelaxed x V) :
    bilinearSum (γ • G) (rowMinMatrix G x) ≤ bilinearSum (γ • G) V := by
  rw [bilinearSum_rowMinMatrix, bilinearSum_apply]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hRowA : ∑ b : B, V a b = x a := by
    rw [← PaperLib.UnitCommitment.rowSum_apply V a, hV.2]
  calc
    x a * (γ * G a (rowArgMin G a)) = (γ * G a (rowArgMin G a)) * ∑ b : B, V a b := by
      rw [hRowA, mul_comm]
    _ = ∑ b : B, (γ * G a (rowArgMin G a)) * V a b := Finset.mul_sum _ _ _
    _ ≤ ∑ b : B, (γ • G) a b * V a b := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rowArgMin_spec G a b) hγ) (hV.nonneg a b)

/-- `IsMinOn` formulation of Guignard row-relaxation vertex attainment. -/
theorem isMinOn_bilinearSum_rowMinMatrix {γ : ℝ} (hγ : 0 ≤ γ)
    (G : Matrix A B ℝ) (x : A → ℝ) :
    IsMinOn (bilinearSum (γ • G)) {V : Matrix A B ℝ | IsRLTRowRelaxed x V}
      (rowMinMatrix G x) :=
  fun _ hV ↦ bilinearSum_rowMinMatrix_le hγ G hV

end RowMinSum

section ColMin

variable {A B : Type*} [Fintype A] [Nonempty A]

/-- Chosen minimizing row index `a*(b) : A` for `a ↦ G a b` on a nonempty finite type `A`. -/
noncomputable def colArgMin (G : Matrix A B ℝ) (b : B) : A :=
  rowArgMin Gᵀ b

/-- Optimality specification of `colArgMin`: `G (colArgMin G b) b ≤ G a b` for every `a : A`. -/
theorem colArgMin_spec (G : Matrix A B ℝ) (a : A) (b : B) :
    G (colArgMin G b) b ≤ G a b :=
  rowArgMin_spec Gᵀ b a

/-- Closed-form identification of `G (colArgMin G b) b` with `Finset.univ.inf'`. -/
theorem colArgMin_eq_inf' (G : Matrix A B ℝ) (b : B) :
    G (colArgMin G b) b = Finset.univ.inf' Finset.univ_nonempty (fun a ↦ G a b) :=
  rowArgMin_eq_inf' Gᵀ b

/-- Explicit extreme column-relaxation vertex matrix placing the entire column weight `y b` in row
`colArgMin G b` and `0` in all other rows. -/
noncomputable def colMinMatrix (G : Matrix A B ℝ) (y : B → ℝ) : Matrix A B ℝ :=
  (rowMinMatrix Gᵀ y)ᵀ

lemma colMinMatrix_def (G : Matrix A B ℝ) (y : B → ℝ) :
    colMinMatrix G y = (rowMinMatrix Gᵀ y)ᵀ := rfl

@[simp]
lemma colMinMatrix_apply_self (G : Matrix A B ℝ) (y : B → ℝ) (b : B) :
    colMinMatrix G y (colArgMin G b) b = y b :=
  rowMinMatrix_apply_self Gᵀ y b

@[simp]
lemma colMinMatrix_apply_ne (G : Matrix A B ℝ) (y : B → ℝ) {a : A} {b : B}
    (ha : a ≠ colArgMin G b) : colMinMatrix G y a b = 0 :=
  rowMinMatrix_apply_ne Gᵀ y ha

lemma colMinMatrix_apply (G : Matrix A B ℝ) (y : B → ℝ) (a : A) (b : B)
    [Decidable (a = colArgMin G b)] :
    colMinMatrix G y a b = if a = colArgMin G b then y b else 0 := by
  split_ifs with h
  · rw [h, colMinMatrix_apply_self]
  · exact colMinMatrix_apply_ne G y h

/-- The column sum of `colMinMatrix G y` equals `y`. -/
theorem colSum_colMinMatrix (G : Matrix A B ℝ) (y : B → ℝ) :
    PaperLib.UnitCommitment.colSum (colMinMatrix G y) = y := by
  rw [colMinMatrix_def, PaperLib.UnitCommitment.colSum_transpose]
  exact rowSum_rowMinMatrix Gᵀ y

/-- Whenever `y ∈ [0, 1]^B`, `colMinMatrix G y` lies in the matrix unit box `[0, 1]^{A × B}`. -/
theorem isUnitBoxMatrix_colMinMatrix (G : Matrix A B ℝ) {y : B → ℝ}
    (hy : IsUnitIntervalVec y) : PaperLib.UnitCommitment.IsUnitBoxMatrix (colMinMatrix G y) := by
  rw [PaperLib.UnitCommitment.isUnitBoxMatrix_iff]
  intro a b
  exact (PaperLib.UnitCommitment.isUnitBoxMatrix_iff _).mp (isUnitBoxMatrix_rowMinMatrix Gᵀ hy) b a

/-- Whenever `y ∈ [0, 1]^B` (in particular, when `IsMultipleChoiceVec y`), `colMinMatrix G y`
is column-relaxation feasible for `y`. -/
theorem isRLTColRelaxed_colMinMatrix (G : Matrix A B ℝ) {y : B → ℝ}
    (hy : IsUnitIntervalVec y) : IsRLTColRelaxed y (colMinMatrix G y) :=
  ⟨isUnitBoxMatrix_colMinMatrix G hy, colSum_colMinMatrix G y⟩

/-- Whenever `A` is nonempty and `y ∈ [0, 1]^B`, the one-sided column-relaxation set
`{V' | IsRLTColRelaxed y V'}` is nonempty. -/
theorem nonempty_isRLTColRelaxed {y : B → ℝ} (hy : IsUnitIntervalVec y) :
    {V' : Matrix A B ℝ | IsRLTColRelaxed y V'}.Nonempty :=
  ⟨colMinMatrix (0 : Matrix A B ℝ) y, isRLTColRelaxed_colMinMatrix 0 hy⟩

/-- Whenever `y` is binary (in particular, when `IsBinaryMultipleChoiceVec y`), `colMinMatrix G y`
is a binary matrix. -/
theorem isBinaryMatrix_colMinMatrix (G : Matrix A B ℝ) {y : B → ℝ}
    (hy : IsBinaryVec y) : PaperLib.UnitCommitment.IsBinaryMatrix (colMinMatrix G y) := by
  rw [PaperLib.UnitCommitment.isBinaryMatrix_iff]
  intro a b
  exact (PaperLib.UnitCommitment.isBinaryMatrix_iff _).mp (isBinaryMatrix_rowMinMatrix Gᵀ hy) b a

end ColMin

section ColMinSum

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]

/-- Closed-form evaluation of `bilinearSum (γ • G) (colMinMatrix G y)`. -/
theorem bilinearSum_colMinMatrix (γ : ℝ) (G : Matrix A B ℝ) (y : B → ℝ) :
    bilinearSum (γ • G) (colMinMatrix G y) = ∑ b : B, y b * (γ * G (colArgMin G b) b) := by
  rw [colMinMatrix_def, ← bilinearSum_transpose, Matrix.transpose_smul]
  exact bilinearSum_rowMinMatrix γ Gᵀ y

/-- Closed-form `Finset.inf'` evaluation of `bilinearSum (γ • G) (colMinMatrix G y)` for
`0 ≤ γ`. -/
theorem bilinearSum_colMinMatrix_eq_sum_inf' {γ : ℝ} (hγ : 0 ≤ γ)
    (G : Matrix A B ℝ) (y : B → ℝ) :
    bilinearSum (γ • G) (colMinMatrix G y) =
      ∑ b : B, y b * Finset.univ.inf' Finset.univ_nonempty (fun a ↦ γ * G a b) := by
  rw [colMinMatrix_def, ← bilinearSum_transpose, Matrix.transpose_smul]
  exact bilinearSum_rowMinMatrix_eq_sum_inf' hγ Gᵀ y

/-- `colMinMatrix G y` attains the global minimum of `bilinearSum (γ • G)` over all
column-relaxed matrices `V'` satisfying `IsRLTColRelaxed y V'` whenever `0 ≤ γ`. -/
theorem bilinearSum_colMinMatrix_le {γ : ℝ} (hγ : 0 ≤ γ)
    (G : Matrix A B ℝ) {y : B → ℝ} {V' : Matrix A B ℝ} (hV' : IsRLTColRelaxed y V') :
    bilinearSum (γ • G) (colMinMatrix G y) ≤ bilinearSum (γ • G) V' := by
  rw [colMinMatrix_def, ← bilinearSum_transpose, Matrix.transpose_smul]
  have hCol : IsRLTRowRelaxed y V'ᵀ :=
    (isRLTColRelaxed_iff_isRLTRowRelaxed_transpose y V').mp hV'
  calc
    bilinearSum (γ • Gᵀ) (rowMinMatrix Gᵀ y)
        ≤ bilinearSum (γ • Gᵀ) V'ᵀ := bilinearSum_rowMinMatrix_le hγ Gᵀ hCol
    _ = bilinearSum (γ • G) V' := by rw [← Matrix.transpose_smul, bilinearSum_transpose]

/-- `IsMinOn` formulation of Guignard column-relaxation vertex attainment. -/
theorem isMinOn_bilinearSum_colMinMatrix {γ : ℝ} (hγ : 0 ≤ γ)
    (G : Matrix A B ℝ) (y : B → ℝ) :
    IsMinOn (bilinearSum (γ • G)) {V' : Matrix A B ℝ | IsRLTColRelaxed y V'}
      (colMinMatrix G y) :=
  fun _ hV' ↦ bilinearSum_colMinMatrix_le hγ G hV'

end ColMinSum

section CombinedGuignard

variable {A B : Type*} [Fintype A] [Fintype B]

/-- **Guignard Symmetric Half-Split Relaxation Lower Bound**: for any minimizers `Vrow` on
`{M | IsRLTRowRelaxed x M}` and `Vcol` on `{M' | IsRLTColRelaxed y M'}` with respect to
`(1 / 2) • G`, their objective sum bounds `bilinearSum G V` from below for every RLT1-coupled
matrix `V`. -/
theorem guignard_halfSplit_le (G : Matrix A B ℝ) {x : A → ℝ} {y : B → ℝ}
    {Vrow Vcol V : Matrix A B ℝ}
    (hRowMin : IsMinOn (bilinearSum ((1 / 2 : ℝ) • G))
      {M : Matrix A B ℝ | IsRLTRowRelaxed x M} Vrow)
    (hColMin : IsMinOn (bilinearSum ((1 / 2 : ℝ) • G))
      {M' : Matrix A B ℝ | IsRLTColRelaxed y M'} Vcol)
    (hV : IsRLTCoupled x y V) :
    bilinearSum ((1 / 2 : ℝ) • G) Vrow + bilinearSum ((1 / 2 : ℝ) • G) Vcol ≤
      bilinearSum G V := by
  have h1 : bilinearSum ((1 / 2 : ℝ) • G) Vrow ≤ bilinearSum ((1 / 2 : ℝ) • G) V :=
    hRowMin hV.isRLTRowRelaxed
  have h2 : bilinearSum ((1 / 2 : ℝ) • G) Vcol ≤ bilinearSum ((1 / 2 : ℝ) • G) V :=
    hColMin hV.isRLTColRelaxed
  linarith [bilinearSum_half_smul_add G V]

/-- Explicit vertex-matrix form of the Guignard symmetric half-split lower bound, together with
row- and column-relaxation feasibility of `rowMinMatrix G x` and `colMinMatrix G y`. -/
theorem guignard_halfSplit_minMatrix_le [Nonempty A] [Nonempty B] (G : Matrix A B ℝ)
    {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ}
    (hx : IsUnitIntervalVec x) (hy : IsUnitIntervalVec y) (hV : IsRLTCoupled x y V) :
    IsRLTRowRelaxed x (rowMinMatrix G x) ∧ IsRLTColRelaxed y (colMinMatrix G y) ∧
      bilinearSum ((1 / 2 : ℝ) • G) (rowMinMatrix G x) +
          bilinearSum ((1 / 2 : ℝ) • G) (colMinMatrix G y) ≤
        bilinearSum G V :=
  ⟨isRLTRowRelaxed_rowMinMatrix G hx, isRLTColRelaxed_colMinMatrix G hy,
    guignard_halfSplit_le G
      (isMinOn_bilinearSum_rowMinMatrix (by norm_num) G x)
      (isMinOn_bilinearSum_colMinMatrix (by norm_num) G y)
      hV⟩

/-- Closed-form `Finset.inf'` Guignard symmetric half-split lower bound on any RLT1-coupled
matrix `V`. -/
theorem guignard_halfSplit_inf'_le [Nonempty A] [Nonempty B] (G : Matrix A B ℝ)
    {x : A → ℝ} {y : B → ℝ} {V : Matrix A B ℝ} (hV : IsRLTCoupled x y V) :
    (1 / 2 : ℝ) * (∑ a : A, x a * Finset.univ.inf' Finset.univ_nonempty (fun b ↦ G a b)) +
        (1 / 2 : ℝ) * (∑ b : B, y b * Finset.univ.inf' Finset.univ_nonempty (fun a ↦ G a b)) ≤
      bilinearSum G V := by
  have hHalf := guignard_halfSplit_le G
    (isMinOn_bilinearSum_rowMinMatrix (by norm_num) G x)
    (isMinOn_bilinearSum_colMinMatrix (by norm_num) G y)
    hV
  rw [bilinearSum_rowMinMatrix, bilinearSum_colMinMatrix] at hHalf
  have hEq1 : ∑ a : A, x a * ((1 / 2 : ℝ) * G a (rowArgMin G a)) =
      (1 / 2 : ℝ) * ∑ a : A, x a * Finset.univ.inf' Finset.univ_nonempty (fun b ↦ G a b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [rowArgMin_eq_inf' G a]
    ring
  have hEq2 : ∑ b : B, y b * ((1 / 2 : ℝ) * G (colArgMin G b) b) =
      (1 / 2 : ℝ) * ∑ b : B, y b * Finset.univ.inf' Finset.univ_nonempty (fun a ↦ G a b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [colArgMin_eq_inf' G b]
    ring
  linarith

end CombinedGuignard

end GuignardHalfSplit

/-! ### 6. Sharpness and benchmark witnesses -/

section Witnesses

/-- Fractional non-uniqueness on `Fin 2`: at `xHalf = (1 / 2, 1 / 2)`, `xHalf` is a non-binary
multiple-choice vector admitting three distinct RLT1-coupled matrices (`VDiag = (1 / 2) • 1`,
`VOut = outerProdMatrix xHalf xHalf`, and `VAnti`) with strictly separated `I₂`-pairings
`0 < 1 / 2 < 1`. -/
theorem exists_fractional_rlt_nonunique_witness :
    let xHalf : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let VDiag : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 / 2 else 0
    let VOut : Matrix (Fin 2) (Fin 2) ℝ := outerProdMatrix xHalf xHalf
    let VAnti : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1 / 2
    IsMultipleChoiceVec xHalf ∧ ¬ IsBinaryMultipleChoiceVec xHalf ∧
      IsRLTCoupled xHalf xHalf VDiag ∧ IsRLTCoupled xHalf xHalf VOut ∧
      IsRLTCoupled xHalf xHalf VAnti ∧ VDiag ≠ VOut ∧ VAnti ≠ VOut ∧
      bilinearSum (1 : Matrix (Fin 2) (Fin 2) ℝ) VAnti = 0 ∧
      bilinearSum (1 : Matrix (Fin 2) (Fin 2) ℝ) VOut = 1 / 2 ∧
      bilinearSum (1 : Matrix (Fin 2) (Fin 2) ℝ) VDiag = 1 := by
  intro xHalf VDiag VOut VAnti
  have hxMC : IsMultipleChoiceVec xHalf := by
    refine ⟨isUnitIntervalVec_iff.mpr fun _ ↦ by norm_num [xHalf], ?_⟩
    simp [xHalf]
  have hxNotBin : ¬ IsBinaryMultipleChoiceVec xHalf := by
    intro h
    have h0 := (isBinary_iff (xHalf 0)).mp ((isBinaryVec_iff.mp h.1) 0)
    norm_num [xHalf] at h0
  have hDiag : IsRLTCoupled xHalf xHalf VDiag := by
    refine ⟨(PaperLib.UnitCommitment.isUnitBoxMatrix_iff _).mpr fun i j ↦ ?_, ?_, ?_⟩
    · dsimp [VDiag]; split_ifs <;> norm_num
    · ext i; fin_cases i <;> simp [PaperLib.UnitCommitment.rowSum_apply, VDiag, xHalf]
    · ext j; fin_cases j <;> simp [PaperLib.UnitCommitment.colSum_apply, VDiag, xHalf]
  have hOut : IsRLTCoupled xHalf xHalf VOut := isRLTCoupled_outerProdMatrix hxMC hxMC
  have hAnti : IsRLTCoupled xHalf xHalf VAnti := by
    refine ⟨(PaperLib.UnitCommitment.isUnitBoxMatrix_iff _).mpr fun i j ↦ ?_, ?_, ?_⟩
    · dsimp [VAnti]; split_ifs <;> norm_num
    · ext i; fin_cases i <;> simp [PaperLib.UnitCommitment.rowSum_apply, VAnti, xHalf]
    · ext j; fin_cases j <;> simp [PaperLib.UnitCommitment.colSum_apply, VAnti, xHalf]
  have hNe1 : VDiag ≠ VOut := by
    intro hEq
    have h00 := congr_fun (congr_fun hEq 0) 0
    simp [VDiag, VOut, xHalf] at h00
  have hNe2 : VAnti ≠ VOut := by
    intro hEq
    have h00 := congr_fun (congr_fun hEq 0) 0
    simp [VAnti, VOut, xHalf] at h00
  refine ⟨hxMC, hxNotBin, hDiag, hOut, hAnti, hNe1, hNe2, ?_, ?_, ?_⟩
  · simp [bilinearSum_apply, Fin.sum_univ_two, VAnti]
  · simp [bilinearSum_apply, Fin.sum_univ_two, VOut, xHalf]; norm_num
  · simp [bilinearSum_apply, VDiag]

/-- Strict LP relaxation gap on `Fin 2` under `G = 1` (`I₂`) and symmetry constraint `x = y`:
every binary multiple-choice pair `(x, y)` with `x = y` has bilinear value `1`, whereas the
continuous RLT1 relaxation attains `0 < 1`. -/
theorem exists_rlt_strict_lp_gap_witness :
    (∀ (x y : Fin 2 → ℝ), IsBinaryMultipleChoiceVec x → IsBinaryMultipleChoiceVec y → x = y →
        bilinearSum (1 : Matrix (Fin 2) (Fin 2) ℝ) (outerProdMatrix x y) = 1) ∧
      ∃ (x : Fin 2 → ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ),
        IsMultipleChoiceVec x ∧ IsRLTCoupled x x V ∧
          bilinearSum (1 : Matrix (Fin 2) (Fin 2) ℝ) V < 1 := by
  refine ⟨fun x y hx _ hxy ↦ ?_, ?_⟩
  · subst hxy
    rw [bilinearSum_outerProdMatrix]
    simp only [Fin.sum_univ_two, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      one_mul, zero_mul, add_zero, zero_add]
    rcases (isBinary_iff (x 0)).mp ((isBinaryVec_iff.mp hx.1) 0) with h0 | h0 <;>
      rcases (isBinary_iff (x 1)).mp ((isBinaryVec_iff.mp hx.1) 1) with h1 | h1
    · have hSum := hx.2; simp only [Fin.sum_univ_two, h0, h1, add_zero] at hSum; norm_num at hSum
    · norm_num [h0, h1]
    · norm_num [h0, h1]
    · have hSum := hx.2; simp only [Fin.sum_univ_two, h0, h1] at hSum; norm_num at hSum
  · obtain ⟨hMC, _, _, _, hAnti, _, _, hVal0, _, _⟩ := exists_fractional_rlt_nonunique_witness
    exact ⟨_, _, hMC, hAnti, by linarith⟩

/-- Infeasibility under inequality-choice weakening on `Fin 1`: for `x = (1)` and `y = (0)`
(which satisfies `∑ b, y b ≤ 1` but not `∑ b, y b = 1`), no matrix `V` satisfies `rowSum V = x`
and `colSum V = y`; in particular, `¬ IsRLTCoupled x y V`. -/
theorem not_isRLTCoupled_ineq_choice_fin_one :
    let xOne : Fin 1 → ℝ := fun _ ↦ 1
    let yZero : Fin 1 → ℝ := fun _ ↦ 0
    IsBinaryMultipleChoiceVec xOne ∧ IsBinaryVec yZero ∧
      (∑ b : Fin 1, yZero b ≤ 1) ∧ ¬ IsMultipleChoiceVec yZero ∧
      (∀ V : Matrix (Fin 1) (Fin 1) ℝ,
        PaperLib.UnitCommitment.rowSum V = xOne →
          PaperLib.UnitCommitment.colSum V = yZero → False) ∧
      (∀ V : Matrix (Fin 1) (Fin 1) ℝ, ¬ IsRLTCoupled xOne yZero V) := by
  intro xOne yZero
  have hx : IsBinaryMultipleChoiceVec xOne :=
    ⟨isBinaryVec_iff.mpr fun _ ↦ isBinary_one, by simp [xOne]⟩
  have hyBin : IsBinaryVec yZero := isBinaryVec_iff.mpr fun _ ↦ isBinary_zero
  have hyIneq : ∑ b : Fin 1, yZero b ≤ 1 := by simp [yZero]
  have hyNotMC : ¬ IsMultipleChoiceVec yZero := fun h ↦ by
    have h1 := h.2
    simp [yZero] at h1
  have hInfeas : ∀ V : Matrix (Fin 1) (Fin 1) ℝ,
      PaperLib.UnitCommitment.rowSum V = xOne →
        PaperLib.UnitCommitment.colSum V = yZero → False := by
    intro V hR hC
    have hR0 := congr_fun hR 0
    have hC0 := congr_fun hC 0
    rw [PaperLib.UnitCommitment.rowSum_apply, Fin.sum_univ_one] at hR0
    rw [PaperLib.UnitCommitment.colSum_apply, Fin.sum_univ_one] at hC0
    simp only [xOne, yZero] at hR0 hC0
    linarith
  exact ⟨hx, hyBin, hyIneq, hyNotMC, hInfeas, fun V hRLT ↦ hInfeas V hRLT.2.1 hRLT.2.2⟩

/-- Non-vacuous positive uniqueness witness on `Fin 2 × Fin 2` for distinct standard basis
vectors `e₀ = (1, 0)` and `e₁ = (0, 1)`. -/
theorem exists_binary_rlt_unique_fin_two :
    let e0 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let e1 : Fin 2 → ℝ := fun j ↦ if j = 1 then 1 else 0
    let V : Matrix (Fin 2) (Fin 2) ℝ := outerProdMatrix e0 e1
    IsBinaryMultipleChoiceVec e0 ∧ IsBinaryMultipleChoiceVec e1 ∧
      IsRLTCoupled e0 e1 V ∧ PaperLib.UnitCommitment.IsBinaryMatrix V ∧ V 0 1 = 1 ∧
      ∀ V' : Matrix (Fin 2) (Fin 2) ℝ, IsRLTCoupled e0 e1 V' → V' = V := by
  intro e0 e1 V
  have h0 : IsBinaryMultipleChoiceVec e0 := isBinaryMultipleChoiceVec_ite 0
  have h1 : IsBinaryMultipleChoiceVec e1 := isBinaryMultipleChoiceVec_ite 1
  have hRLT : IsRLTCoupled e0 e1 V :=
    isRLTCoupled_outerProdMatrix h0.isMultipleChoiceVec h1.isMultipleChoiceVec
  refine ⟨h0, h1, hRLT, hRLT.isBinaryMatrix h0 h1, ?_, fun V' h' ↦ h'.eq_outerProdMatrix_of_left h0⟩
  simp [V, e0, e1]

end Witnesses

end Optimization
