module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Horizontal Linear Complementarity: W-Property, Mixed-P, and Mixed-P₀ Matrices

Theory of column representatives, the `W`-property, and the mixed-`P` / mixed-`P₀` matrix classes
for the Horizontal Linear Complementarity Problem (HLCP) `A x + B y + C z = q`, `x ≥ 0`, `y ≥ 0`,
`x ⬝ᵥ y = 0` over finite real index types:

1. **Column representatives and the `W`-property (`Matrix.columnRep`, `Matrix.HasWProperty`)**:
   selection of columns from `W₀` on `s : Finset ι` and `W₁` off `s`, sign-consistency of all
   `2 ^ |ι|` column-representative determinants, symmetry (`Matrix.hasWProperty_symm`),
   single-matrix specialization (`Matrix.hasWProperty_self_iff`), and the pairwise-product
   characterization (`Matrix.hasWProperty_iff_forall_mul_pos`).
2. **Column convex combinations and multilinearity (`Matrix.convexComboCols`)**:
   indicator specialization (`Matrix.convexComboCols_indicator`), partition-of-unity weight sum
   (`Matrix.sum_prod_weight_eq_one`), multilinearity determinant expansion
   (`Matrix.det_convexComboCols`), and equivalence between `Matrix.HasWProperty` and
   determinant nonvanishing across the hypercube `[0, 1]^ι`
   (`Matrix.HasWProperty.det_convexComboCols_pos_or_neg`,
   `Matrix.HasWProperty.det_convexComboCols_ne_zero`, `Matrix.HasWProperty.isUnit_convexComboCols`,
   `Matrix.hasWProperty_iff_forall_det_convexComboCols_ne_zero`).
3. **Mixed-`P` and mixed-`P₀` triples (`Complementarity.IsMixedP`, `Complementarity.IsMixedP0`)**:
   kernel-sign-reversal definitions, inclusion `IsMixedP.isMixedP0`, column-representative
   injectivity, linear independence, and unit determinant
   (`Complementarity.IsMixedP.mulVec_injective_mixedColRep`,
   `Complementarity.IsMixedP.linearIndependent_cols_mixedColRep`,
   `Complementarity.IsMixedP.isUnit_det_mixedColRep`,
   `Complementarity.IsMixedP.isUnit_det_reindex_mixedColRep`).
4. **Interior-point Jacobian block and homotopy bridge**:
   exact equivalence between `Complementarity.IsMixedP0` and injectivity of the interior-point
   block matrix `Complementarity.interiorBlock` for all positive weight pairs `w, y > 0`
   (`Complementarity.isMixedP0_iff_forall_injective_interiorBlock`,
   `Complementarity.IsMixedP0.isUnit_det_interiorBlock`,
   `Complementarity.IsMixedP0.existsUnique_mulVec_interiorBlock`), together with the homotopy bridge
   from `Complementarity.IsMixedP A B C` to `Matrix.HasWProperty [A | C] [-B | C]`
   (`Complementarity.IsMixedP.hasWProperty`).
5. **Concrete witnesses and separations**:
   non-symmetric `Fin 2 × Fin 2` `HasWProperty` and non-`HasWProperty` pairs, `Fin 1`/`Fin 1` and
   `Fin 2`/`Fin 0` `IsMixedP` witnesses, a `Fin 1`/`Fin 0` `IsMixedP` triple whose column
   representative is not positive definite, and a separating `IsMixedP0` / `¬ IsMixedP` witness.

## Main declarations

- `Matrix.columnRep`, `Matrix.columnRep_def`, `Matrix.columnRep_apply`,
  `Matrix.columnRep_apply_mem`, `Matrix.columnRep_apply_notMem`, `Matrix.columnRep_univ`,
  `Matrix.columnRep_empty`.
- `Matrix.HasWProperty`, `Matrix.hasWProperty_def`, `Matrix.hasWProperty_iff`,
  `Matrix.HasWProperty.det_ne_zero`, `Matrix.HasWProperty.isUnit`,
  `Matrix.hasWProperty_iff_forall_mul_pos`, `Matrix.hasWProperty_symm`,
  `Matrix.hasWProperty_self_iff`.
- `Matrix.convexComboCols`, `Matrix.convexComboCols_def`, `Matrix.convexComboCols_apply`,
  `Matrix.convexComboCols_indicator`, `Matrix.sum_prod_weight_eq_one`,
  `Matrix.det_convexComboCols`, `Matrix.HasWProperty.det_convexComboCols_pos_or_neg`,
  `Matrix.HasWProperty.det_convexComboCols_ne_zero`,
  `Matrix.HasWProperty.isUnit_convexComboCols`,
  `Matrix.hasWProperty_iff_forall_det_convexComboCols_ne_zero`.
- `Complementarity.IsMixedP`, `Complementarity.isMixedP_def`, `Complementarity.isMixedP_iff`,
  `Complementarity.IsMixedP.injective_C`, `Complementarity.IsMixedP.isMixedP0`,
  `Complementarity.IsMixedP0`, `Complementarity.isMixedP0_def`, `Complementarity.isMixedP0_iff`,
  `Complementarity.IsMixedP0.injective_C`.
- `Complementarity.mixedColRep`, `Complementarity.mixedColRep_def`,
  `Complementarity.mixedColRep_apply`, `Complementarity.IsMixedP.mulVec_injective_mixedColRep`,
  `Complementarity.IsMixedP.linearIndependent_cols_mixedColRep`,
  `Complementarity.IsMixedP.isUnit_det_mixedColRep`,
  `Complementarity.IsMixedP.isUnit_det_reindex_mixedColRep`.
- `Complementarity.interiorBlock`, `Complementarity.interiorBlock_def`,
  `Complementarity.isMixedP0_iff_forall_injective_interiorBlock`,
  `Complementarity.IsMixedP0.isUnit_det_reindex_interiorBlock`,
  `Complementarity.IsMixedP0.isUnit_det_interiorBlock`,
  `Complementarity.IsMixedP0.existsUnique_mulVec_interiorBlock`.
- `Complementarity.IsMixedP.hasWProperty`.
- `Matrix.exists_hasWProperty_not_isSymm_fin_two`,
  `Matrix.exists_not_hasWProperty_isUnit_fin_two`,
  `Complementarity.exists_isMixedP_fin_one_fin_one`,
  `Complementarity.exists_isMixedP_fin_two_fin_zero`,
  `Complementarity.exists_isMixedP_not_posDef_mixedColRep_fin_one`,
  `Complementarity.exists_isMixedP0_not_isMixedP`.

## References

* Jiguang Yu, *Optimization Workshop Notes for Mathematical Programming with Equilibrium
  Constraints Algorithms: Penalty Interior-Point, Implicit-Programming, and Piecewise SQP*,
  arXiv:2604.15690 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Column representatives and the W-property -/

section ColumnRep

variable {ι R : Type*} [DecidableEq ι]

/-- Column representative matrix selecting column `j` from `W₀` when `j ∈ s` and from `W₁`
when `j ∉ s`. -/
@[expose]
def columnRep (W₀ W₁ : Matrix ι ι R) (s : Finset ι) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if j ∈ s then W₀ i j else W₁ i j

/-- Definitional equality for `Matrix.columnRep`. -/
theorem columnRep_def (W₀ W₁ : Matrix ι ι R) (s : Finset ι) :
    columnRep W₀ W₁ s = Matrix.of fun i j ↦ if j ∈ s then W₀ i j else W₁ i j :=
  rfl

/-- Entrywise evaluation of `Matrix.columnRep`. -/
@[simp, grind =]
theorem columnRep_apply (W₀ W₁ : Matrix ι ι R) (s : Finset ι) (i j : ι) :
    columnRep W₀ W₁ s i j = if j ∈ s then W₀ i j else W₁ i j :=
  rfl

/-- Entry of `Matrix.columnRep` in a column `j ∈ s`. -/
theorem columnRep_apply_mem {W₀ W₁ : Matrix ι ι R} {s : Finset ι} {i j : ι} (hj : j ∈ s) :
    columnRep W₀ W₁ s i j = W₀ i j := by
  simp [hj]

/-- Entry of `Matrix.columnRep` in a column `j ∉ s`. -/
theorem columnRep_apply_notMem {W₀ W₁ : Matrix ι ι R} {s : Finset ι} {i j : ι} (hj : j ∉ s) :
    columnRep W₀ W₁ s i j = W₁ i j := by
  simp [hj]

/-- Choosing all columns `Finset.univ` in `Matrix.columnRep` recovers `W₀`. -/
@[simp, grind =]
theorem columnRep_univ [Fintype ι] (W₀ W₁ : Matrix ι ι R) :
    columnRep W₀ W₁ Finset.univ = W₀ := by
  ext i j; simp

/-- Choosing no columns `∅` in `Matrix.columnRep` recovers `W₁`. -/
@[simp, grind =]
theorem columnRep_empty (W₀ W₁ : Matrix ι ι R) :
    columnRep W₀ W₁ ∅ = W₁ := by
  ext i j; simp

/-- Choosing columns from the complement `sᶜ` swaps `W₀` and `W₁` in `Matrix.columnRep`. -/
theorem columnRep_compl [Fintype ι] (W₀ W₁ : Matrix ι ι R) (s : Finset ι) :
    columnRep W₀ W₁ sᶜ = columnRep W₁ W₀ s := by
  ext i j
  by_cases hj : j ∈ s <;> simp [hj]

/-- Column representative of identical matrices `(W, W)` is `W`. -/
@[simp, grind =]
theorem columnRep_self (W : Matrix ι ι R) (s : Finset ι) :
    columnRep W W s = W := by
  ext i j; simp

end ColumnRep

section HasWProperty

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A pair `(W₀, W₁)` of real square matrices satisfies the **W-property** if all `2 ^ |ι|`
column-representative determinants `(columnRep W₀ W₁ s).det` share a single strict sign (either
all strictly positive or all strictly negative). -/
@[expose]
def HasWProperty (W₀ W₁ : Matrix ι ι ℝ) : Prop :=
  (∀ s : Finset ι, 0 < (columnRep W₀ W₁ s).det) ∨
    (∀ s : Finset ι, (columnRep W₀ W₁ s).det < 0)

/-- Definitional expansion of `Matrix.HasWProperty`. -/
theorem hasWProperty_def (W₀ W₁ : Matrix ι ι ℝ) :
    HasWProperty W₀ W₁ ↔
      (∀ s : Finset ι, 0 < (columnRep W₀ W₁ s).det) ∨
        (∀ s : Finset ι, (columnRep W₀ W₁ s).det < 0) :=
  Iff.rfl

/-- Logical equivalence unfolding `Matrix.HasWProperty`. -/
theorem hasWProperty_iff {W₀ W₁ : Matrix ι ι ℝ} :
    HasWProperty W₀ W₁ ↔
      (∀ s : Finset ι, 0 < (columnRep W₀ W₁ s).det) ∨
        (∀ s : Finset ι, (columnRep W₀ W₁ s).det < 0) :=
  Iff.rfl

/-- Every column representative of a `HasWProperty` pair has nonzero determinant. -/
theorem HasWProperty.det_ne_zero {W₀ W₁ : Matrix ι ι ℝ} (h : HasWProperty W₀ W₁) (s : Finset ι) :
    (columnRep W₀ W₁ s).det ≠ 0 :=
  h.elim (fun hpos ↦ (hpos s).ne') (fun hneg ↦ (hneg s).ne)

/-- Every column representative of a `HasWProperty` pair is a unit matrix. -/
theorem HasWProperty.isUnit {W₀ W₁ : Matrix ι ι ℝ} (h : HasWProperty W₀ W₁) (s : Finset ι) :
    IsUnit (columnRep W₀ W₁ s) :=
  (columnRep W₀ W₁ s).isUnit_iff_isUnit_det.mpr (h.det_ne_zero s).isUnit

/-- `(W₀, W₁)` has the W-property if and only if every pair of column-representative determinants
has strictly positive product. -/
theorem hasWProperty_iff_forall_mul_pos (W₀ W₁ : Matrix ι ι ℝ) :
    HasWProperty W₀ W₁ ↔
      ∀ s₁ s₂ : Finset ι, 0 < (columnRep W₀ W₁ s₁).det * (columnRep W₀ W₁ s₂).det := by
  constructor
  · intro h s₁ s₂
    rcases h with hpos | hneg
    · exact mul_pos (hpos s₁) (hpos s₂)
    · exact mul_pos_of_neg_of_neg (hneg s₁) (hneg s₂)
  · intro hmul
    have h0 := hmul ∅ ∅
    have hne : (columnRep W₀ W₁ ∅).det ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at h0
      exact lt_irrefl 0 h0
    rcases lt_or_gt_of_ne hne with hneg0 | hpos0
    · right
      intro s
      have hs := hmul ∅ s
      nlinarith
    · left
      intro s
      have hs := hmul ∅ s
      exact pos_of_mul_pos_right hs hpos0.le

/-- Symmetry of `Matrix.HasWProperty`. -/
theorem HasWProperty.symm {W₀ W₁ : Matrix ι ι ℝ} (h : HasWProperty W₀ W₁) :
    HasWProperty W₁ W₀ := by
  rcases h with hpos | hneg
  · left
    intro s
    rw [← columnRep_compl]
    exact hpos sᶜ
  · right
    intro s
    rw [← columnRep_compl]
    exact hneg sᶜ

/-- Symmetry equivalence `HasWProperty W₀ W₁ ↔ HasWProperty W₁ W₀`. -/
theorem hasWProperty_symm (W₀ W₁ : Matrix ι ι ℝ) :
    HasWProperty W₀ W₁ ↔ HasWProperty W₁ W₀ :=
  ⟨HasWProperty.symm, HasWProperty.symm⟩

/-- A diagonal pair `(W, W)` satisfies `HasWProperty` if and only if `W.det` is a unit. -/
theorem hasWProperty_self_iff (W : Matrix ι ι ℝ) :
    HasWProperty W W ↔ IsUnit W.det := by
  rw [hasWProperty_iff]
  simp only [columnRep_self, isUnit_iff_ne_zero, ne_eq]
  constructor
  · rintro (hpos | hneg)
    · exact (hpos ∅).ne'
    · exact (hneg ∅).ne
  · intro hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact Or.inr fun _ ↦ hneg
    · exact Or.inl fun _ ↦ hpos

end HasWProperty

/-! ### Column convex combinations and multilinearity -/

section ConvexComboCols

/-- Columnwise affine/convex combination of `W₀` and `W₁` with column weights `θ : ι → R`,
whose `j`-th column is `θ j • (W₀ · j) + (1 - θ j) • (W₁ · j)`. -/
@[expose]
def convexComboCols {ι R : Type*} [CommRing R] (W₀ W₁ : Matrix ι ι R) (θ : ι → R) :
    Matrix ι ι R :=
  Matrix.of fun i j ↦ θ j * W₀ i j + (1 - θ j) * W₁ i j

/-- Definitional equality for `Matrix.convexComboCols`. -/
theorem convexComboCols_def {ι R : Type*} [CommRing R] (W₀ W₁ : Matrix ι ι R) (θ : ι → R) :
    convexComboCols W₀ W₁ θ = Matrix.of fun i j ↦ θ j * W₀ i j + (1 - θ j) * W₁ i j :=
  rfl

/-- Entrywise evaluation of `Matrix.convexComboCols`. -/
@[simp, grind =]
theorem convexComboCols_apply {ι R : Type*} [CommRing R] (W₀ W₁ : Matrix ι ι R) (θ : ι → R)
    (i j : ι) :
    convexComboCols W₀ W₁ θ i j = θ j * W₀ i j + (1 - θ j) * W₁ i j :=
  rfl

/-- Evaluating `Matrix.convexComboCols` at the `{0, 1}`-indicator of `s` yields
`Matrix.columnRep W₀ W₁ s`. -/
theorem convexComboCols_indicator {ι R : Type*} [CommRing R] [DecidableEq ι]
    (W₀ W₁ : Matrix ι ι R) (s : Finset ι) :
    convexComboCols W₀ W₁ (fun j ↦ if j ∈ s then 1 else 0) = columnRep W₀ W₁ s := by
  ext i j
  by_cases hj : j ∈ s <;> simp [hj]

/-- Sum of the `2 ^ |ι|` multilinear subset weights equals `1` over any commutative ring. -/
theorem sum_prod_weight_eq_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (θ : ι → R) :
    ∑ s : Finset ι, (∏ j ∈ s, θ j) * (∏ j ∉ s, (1 - θ j)) = 1 := by
  have hprod := Finset.prod_add θ (fun j ↦ 1 - θ j) Finset.univ
  have hlhs : ∏ j ∈ (Finset.univ : Finset ι), (θ j + (1 - θ j)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ add_sub_cancel (θ j) 1
  rw [hlhs, Finset.powerset_univ] at hprod
  simpa [Finset.compl_eq_univ_sdiff] using hprod.symm

/-- Column-multilinearity determinant expansion of `Matrix.convexComboCols` as a weighted sum over
all `2 ^ |ι|` column representatives `Matrix.columnRep W₀ W₁ s`. -/
theorem det_convexComboCols {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (W₀ W₁ : Matrix ι ι R) (θ : ι → R) :
    (convexComboCols W₀ W₁ θ).det =
      ∑ s : Finset ι, (∏ j ∈ s, θ j) * (∏ j ∉ s, (1 - θ j)) * (columnRep W₀ W₁ s).det := by
  let u : ι → ι → R := fun j i ↦ θ j * W₀ i j
  let v : ι → ι → R := fun j i ↦ (1 - θ j) * W₁ i j
  have htr : (convexComboCols W₀ W₁ θ)ᵀ = u + v := by
    ext j i
    simp [u, v]
  rw [← det_transpose, htr]
  change detRowAlternating (u + v) = _
  rw [detRowAlternating.map_add_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpiece : Matrix.of (s.piecewise u v) =
      Matrix.of fun j i ↦ (if j ∈ s then θ j else 1 - θ j) * (columnRep W₀ W₁ s)ᵀ j i := by
    ext j i
    by_cases hj : j ∈ s <;> simp [Finset.piecewise, hj, u, v]
  change (Matrix.of (s.piecewise u v)).det = _
  rw [hpiece, det_mul_column, det_transpose,
    ← Finset.prod_mul_prod_compl s (fun j ↦ if j ∈ s then θ j else 1 - θ j)]
  have hprod₁ : ∏ j ∈ s, (if j ∈ s then θ j else 1 - θ j) = ∏ j ∈ s, θ j :=
    Finset.prod_congr rfl fun j hj ↦ by simp [hj]
  have hprod₂ : ∏ j ∈ sᶜ, (if j ∈ s then θ j else 1 - θ j) = ∏ j ∉ s, (1 - θ j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.mem_compl.mp hj]
  rw [hprod₁, hprod₂]

private lemma exists_pos_weight_of_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {θ : ι → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s₀ : Finset ι, 0 < (∏ j ∈ s₀, θ j) * (∏ j ∉ s₀, (1 - θ j)) := by
  let w : Finset ι → ℝ := fun s ↦ (∏ j ∈ s, θ j) * (∏ j ∉ s, (1 - θ j))
  have hw_nonneg : ∀ s : Finset ι, 0 ≤ w s := fun s ↦
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hθ j).1)
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hθ j).2)
  have hsum_w : ∑ s : Finset ι, w s = 1 := sum_prod_weight_eq_one θ
  obtain ⟨s₀, -, hs₀_ne⟩ : ∃ s₀ ∈ (Finset.univ : Finset (Finset ι)), w s₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hz : ∑ s : Finset ι, w s = 0 := Finset.sum_eq_zero fun s hs ↦ hall s hs
    linarith
  exact ⟨s₀, (hw_nonneg s₀).lt_of_ne' hs₀_ne⟩

private lemma det_convexComboCols_pos_of_forall_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W₀ W₁ : Matrix ι ι ℝ} (hpos : ∀ s : Finset ι, 0 < (columnRep W₀ W₁ s).det)
    {θ : ι → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) :
    0 < (convexComboCols W₀ W₁ θ).det := by
  let w : Finset ι → ℝ := fun s ↦ (∏ j ∈ s, θ j) * (∏ j ∉ s, (1 - θ j))
  have hw_nonneg : ∀ s : Finset ι, 0 ≤ w s := fun s ↦
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hθ j).1)
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hθ j).2)
  obtain ⟨s₀, hs₀_pos⟩ := exists_pos_weight_of_Icc hθ
  rw [det_convexComboCols]
  exact Finset.sum_pos' (fun s _ ↦ mul_nonneg (hw_nonneg s) (hpos s).le)
    ⟨s₀, Finset.mem_univ s₀, mul_pos hs₀_pos (hpos s₀)⟩

private lemma det_convexComboCols_neg_of_forall_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W₀ W₁ : Matrix ι ι ℝ} (hneg : ∀ s : Finset ι, (columnRep W₀ W₁ s).det < 0)
    {θ : ι → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) :
    (convexComboCols W₀ W₁ θ).det < 0 := by
  let w : Finset ι → ℝ := fun s ↦ (∏ j ∈ s, θ j) * (∏ j ∉ s, (1 - θ j))
  have hw_nonneg : ∀ s : Finset ι, 0 ≤ w s := fun s ↦
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hθ j).1)
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hθ j).2)
  obtain ⟨s₀, hs₀_pos⟩ := exists_pos_weight_of_Icc hθ
  have hpos_neg : 0 < -(convexComboCols W₀ W₁ θ).det := by
    rw [det_convexComboCols, ← Finset.sum_neg_distrib]
    simp_rw [← mul_neg]
    exact Finset.sum_pos' (fun s _ ↦ mul_nonneg (hw_nonneg s) (neg_nonneg.mpr (hneg s).le))
      ⟨s₀, Finset.mem_univ s₀, mul_pos hs₀_pos (neg_pos.mpr (hneg s₀))⟩
  linarith

/-- For any column weights `θ` in `[0, 1]^ι`, the determinant of `convexComboCols W₀ W₁ θ` is
strictly positive or strictly negative under `Matrix.HasWProperty`. -/
theorem HasWProperty.det_convexComboCols_pos_or_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W₀ W₁ : Matrix ι ι ℝ} (h : HasWProperty W₀ W₁)
    {θ : ι → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) :
    0 < (convexComboCols W₀ W₁ θ).det ∨ (convexComboCols W₀ W₁ θ).det < 0 :=
  h.elim (fun hpos ↦ Or.inl (det_convexComboCols_pos_of_forall_pos hpos hθ))
    (fun hneg ↦ Or.inr (det_convexComboCols_neg_of_forall_neg hneg hθ))

/-- Every column convex combination of a `HasWProperty` pair has nonzero determinant. -/
theorem HasWProperty.det_convexComboCols_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W₀ W₁ : Matrix ι ι ℝ} (h : HasWProperty W₀ W₁)
    {θ : ι → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) :
    (convexComboCols W₀ W₁ θ).det ≠ 0 :=
  (h.det_convexComboCols_pos_or_neg hθ).elim ne_of_gt ne_of_lt

/-- Every column convex combination of a `HasWProperty` pair is a unit matrix. -/
theorem HasWProperty.isUnit_convexComboCols {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W₀ W₁ : Matrix ι ι ℝ} (h : HasWProperty W₀ W₁)
    {θ : ι → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (convexComboCols W₀ W₁ θ) :=
  (convexComboCols W₀ W₁ θ).isUnit_iff_isUnit_det.mpr (h.det_convexComboCols_ne_zero hθ).isUnit

private lemma convexComboCols_linear_interp {ι : Type*} [DecidableEq ι]
    (W₀ W₁ : Matrix ι ι ℝ) (s₁ s₂ : Finset ι) (t : ℝ) :
    convexComboCols W₀ W₁
        (fun j ↦ (1 - t) * (if j ∈ s₁ then (1 : ℝ) else 0) +
          t * (if j ∈ s₂ then (1 : ℝ) else 0)) =
      (1 - t) • columnRep W₀ W₁ s₁ + t • columnRep W₀ W₁ s₂ := by
  ext i j
  by_cases h₁ : j ∈ s₁ <;> by_cases h₂ : j ∈ s₂ <;> simp [h₁, h₂] <;> ring

private lemma mul_pos_of_continuous_homotopy_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℝ → Matrix ι ι ℝ) (hcont : Continuous M)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0) :
    0 < (M 0).det * (M 1).det := by
  have hdet : Continuous fun t ↦ (M t).det := hcont.matrix_det
  have h0ne : (M 0).det ≠ 0 := hne 0 ⟨le_rfl, zero_le_one⟩
  have h1ne : (M 1).det ≠ 0 := hne 1 ⟨zero_le_one, le_rfl⟩
  rcases lt_or_gt_of_ne h0ne with h0lt | h0gt
  · rcases lt_or_gt_of_ne h1ne with h1lt | h1gt
    · exact mul_pos_of_neg_of_neg h0lt h1lt
    · exfalso
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hdet.continuousOn
        ⟨h0lt.le, h1gt.le⟩
      exact hne t ht ht0
  · rcases lt_or_gt_of_ne h1ne with h1lt | h1gt
    · exfalso
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hdet.continuousOn
        ⟨h1lt.le, h0gt.le⟩
      exact hne t ht ht0
    · exact mul_pos h0gt h1gt

/-- A pair `(W₀, W₁)` has the W-property if and only if every column convex combination
`convexComboCols W₀ W₁ θ` with `θ ∈ [0, 1]^ι` is nonsingular. -/
theorem hasWProperty_iff_forall_det_convexComboCols_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W₀ W₁ : Matrix ι ι ℝ) :
    HasWProperty W₀ W₁ ↔
      ∀ θ : ι → ℝ, (∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) → (convexComboCols W₀ W₁ θ).det ≠ 0 := by
  refine ⟨fun h _ hθ ↦ h.det_convexComboCols_ne_zero hθ, fun hdet ↦ ?_⟩
  rw [hasWProperty_iff_forall_mul_pos]
  intro s₁ s₂
  let M : ℝ → Matrix ι ι ℝ := fun t ↦ (1 - t) • columnRep W₀ W₁ s₁ + t • columnRep W₀ W₁ s₂
  have hcont : Continuous M :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0 := fun t ht ↦ by
    let θ : ι → ℝ := fun j ↦
      (1 - t) * (if j ∈ s₁ then (1 : ℝ) else 0) + t * (if j ∈ s₂ then (1 : ℝ) else 0)
    have hθ : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
      have hb₁ : (if j ∈ s₁ then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
        split_ifs <;> simp
      have hb₂ : (if j ∈ s₂ then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
        split_ifs <;> simp
      refine ⟨?_, ?_⟩
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hb₁.1) (mul_nonneg ht.1 hb₂.1)
      · nlinarith [ht.1, ht.2, hb₁.2, hb₂.2]
    dsimp only [M]
    rw [← convexComboCols_linear_interp W₀ W₁ s₁ s₂ t]
    exact hdet θ hθ
  simpa [M] using mul_pos_of_continuous_homotopy_det_ne_zero M hcont hne

end ConvexComboCols

section Witnesses

/-- Concrete positive `HasWProperty` witness on non-symmetric `Fin 2 × Fin 2` real matrices:
`W₀ = ![![2, 1], ![-1, 2]]` and `W₁ = ![![1, -1], ![1, 2]]` have column-representative
determinants `{3, 3, 1, 5}`, all strictly positive. -/
theorem exists_hasWProperty_not_isSymm_fin_two :
    ∃ W₀ W₁ : Matrix (Fin 2) (Fin 2) ℝ,
      HasWProperty W₀ W₁ ∧ ¬ W₀.IsSymm ∧ ¬ W₁.IsSymm := by
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![-1, 2]]
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![1, 2]]
  have hW : HasWProperty W₀ W₁ := by
    left
    intro s
    rw [det_fin_two]
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;>
      simp [W₀, W₁, h0, h1] <;> norm_num
  have hns0 : ¬ W₀.IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    norm_num [W₀] at h01
  have hns1 : ¬ W₁.IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    norm_num [W₁] at h01
  exact ⟨W₀, W₁, hW, hns0, hns1⟩

/-- Negative `HasWProperty` sharpness witness on `Fin 2 × Fin 2`: `(I, -I)` has `det I = 1 > 0`,
`det (-I) = 1 > 0`, and every column representative is a unit, yet `(I, -I)` fails `HasWProperty`
because switching a single column flips the determinant sign to `-1`. -/
theorem exists_not_hasWProperty_isUnit_fin_two :
    ∃ W₀ W₁ : Matrix (Fin 2) (Fin 2) ℝ,
      0 < W₀.det ∧ 0 < W₁.det ∧ (∀ s, IsUnit (columnRep W₀ W₁ s)) ∧
        ¬ HasWProperty W₀ W₁ := by
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1]]
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, -1]]
  have hd0 : 0 < W₀.det := by rw [det_fin_two]; norm_num [W₀]
  have hd1 : 0 < W₁.det := by rw [det_fin_two]; norm_num [W₁]
  have hunit : ∀ s : Finset (Fin 2), IsUnit (columnRep W₀ W₁ s) := fun s ↦ by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;>
      simp [W₀, W₁, h0, h1]
  have hnot : ¬ HasWProperty W₀ W₁ := by
    rintro (hpos | hneg)
    · have hlt := hpos {0}
      rw [det_fin_two] at hlt
      norm_num [W₀, W₁] at hlt
    · have hgt := hneg ∅
      rw [columnRep_empty, det_fin_two] at hgt
      norm_num [W₁] at hgt
  exact ⟨W₀, W₁, hd0, hd1, hunit, hnot⟩

end Witnesses

end Matrix

namespace Complementarity

open Matrix

/-! ### Mixed-P and mixed-P₀ matrix triples -/

section MixedP

variable {ρ ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A matrix triple `(A, B, C)` with `A, B : Matrix ρ ι ℝ` and `C : Matrix ρ κ ℝ` is a
**mixed-P triple** if `C.mulVec` is injective and every nontrivial kernel vector `(r, s, t)` of
`[A B C]` (`r ≠ 0 ∨ s ≠ 0`) admits an index `i : ι` with `0 < r i * s i`. -/
@[expose]
def IsMixedP (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) : Prop :=
  Function.Injective C.mulVec ∧
    ∀ (r s : ι → ℝ) (t : κ → ℝ),
      A *ᵥ r + B *ᵥ s + C *ᵥ t = 0 → r ≠ 0 ∨ s ≠ 0 → ∃ i : ι, 0 < r i * s i

/-- Definitional expansion of `Complementarity.IsMixedP`. -/
theorem isMixedP_def (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) :
    IsMixedP A B C ↔
      Function.Injective C.mulVec ∧
        ∀ (r s : ι → ℝ) (t : κ → ℝ),
          A *ᵥ r + B *ᵥ s + C *ᵥ t = 0 → r ≠ 0 ∨ s ≠ 0 → ∃ i : ι, 0 < r i * s i :=
  Iff.rfl

/-- Logical equivalence unfolding `Complementarity.IsMixedP`. -/
theorem isMixedP_iff {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} :
    IsMixedP A B C ↔
      Function.Injective C.mulVec ∧
        ∀ (r s : ι → ℝ) (t : κ → ℝ),
          A *ᵥ r + B *ᵥ s + C *ᵥ t = 0 → r ≠ 0 ∨ s ≠ 0 → ∃ i : ι, 0 < r i * s i :=
  Iff.rfl

/-- `C.mulVec` is injective for any mixed-P triple `(A, B, C)`. -/
theorem IsMixedP.injective_C {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} (h : IsMixedP A B C) :
    Function.Injective C.mulVec :=
  h.1

/-- A matrix triple `(A, B, C)` with `A, B : Matrix ρ ι ℝ` and `C : Matrix ρ κ ℝ` is a
**mixed-P₀ triple** if `C.mulVec` is injective and every nontrivial kernel vector `(r, s, t)` of
`[A B C]` (`r ≠ 0 ∨ s ≠ 0`) admits an index `i : ι` with `r i ≠ 0 ∨ s i ≠ 0` and
`0 ≤ r i * s i`. -/
@[expose]
def IsMixedP0 (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) : Prop :=
  Function.Injective C.mulVec ∧
    ∀ (r s : ι → ℝ) (t : κ → ℝ),
      A *ᵥ r + B *ᵥ s + C *ᵥ t = 0 → r ≠ 0 ∨ s ≠ 0 →
        ∃ i : ι, (r i ≠ 0 ∨ s i ≠ 0) ∧ 0 ≤ r i * s i

/-- Definitional expansion of `Complementarity.IsMixedP0`. -/
theorem isMixedP0_def (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) :
    IsMixedP0 A B C ↔
      Function.Injective C.mulVec ∧
        ∀ (r s : ι → ℝ) (t : κ → ℝ),
          A *ᵥ r + B *ᵥ s + C *ᵥ t = 0 → r ≠ 0 ∨ s ≠ 0 →
            ∃ i : ι, (r i ≠ 0 ∨ s i ≠ 0) ∧ 0 ≤ r i * s i :=
  Iff.rfl

/-- Logical equivalence unfolding `Complementarity.IsMixedP0`. -/
theorem isMixedP0_iff {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} :
    IsMixedP0 A B C ↔
      Function.Injective C.mulVec ∧
        ∀ (r s : ι → ℝ) (t : κ → ℝ),
          A *ᵥ r + B *ᵥ s + C *ᵥ t = 0 → r ≠ 0 ∨ s ≠ 0 →
            ∃ i : ι, (r i ≠ 0 ∨ s i ≠ 0) ∧ 0 ≤ r i * s i :=
  Iff.rfl

/-- `C.mulVec` is injective for any mixed-P₀ triple `(A, B, C)`. -/
theorem IsMixedP0.injective_C {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} (h : IsMixedP0 A B C) :
    Function.Injective C.mulVec :=
  h.1

/-- Every mixed-P triple `(A, B, C)` is a mixed-P₀ triple. -/
theorem IsMixedP.isMixedP0 {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} (h : IsMixedP A B C) :
    IsMixedP0 A B C := by
  refine ⟨h.1, fun r s t hsum hne ↦ ?_⟩
  obtain ⟨i, hi⟩ := h.2 r s t hsum hne
  have hri : r i ≠ 0 := fun hr0 ↦ by rw [hr0, zero_mul] at hi; exact lt_irrefl 0 hi
  exact ⟨i, Or.inl hri, hi.le⟩

end MixedP

/-! ### Column representatives of mixed-P triples -/

section MixedColRep

/-- Mixed column representative matrix selecting column `j` from `A` for `j ∈ s` and from `B`
for `j ∉ s`, augmented with all columns of `C`. -/
@[expose]
def mixedColRep {ρ ι κ : Type*} [DecidableEq ι]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) (s : Finset ι) : Matrix ρ (ι ⊕ κ) ℝ :=
  Matrix.of fun row col ↦
    Sum.elim (fun j ↦ if j ∈ s then A row j else B row j) (fun k ↦ C row k) col

/-- Definitional expansion of `Complementarity.mixedColRep`. -/
theorem mixedColRep_def {ρ ι κ : Type*} [DecidableEq ι]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) (s : Finset ι) :
    mixedColRep A B C s =
      Matrix.of fun row col ↦
        Sum.elim (fun j ↦ if j ∈ s then A row j else B row j) (fun k ↦ C row k) col :=
  rfl

/-- Entrywise evaluation of `Complementarity.mixedColRep`. -/
@[simp, grind =]
theorem mixedColRep_apply {ρ ι κ : Type*} [DecidableEq ι]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) (s : Finset ι) (row : ρ) (col : ι ⊕ κ) :
    mixedColRep A B C s row col =
      Sum.elim (fun j ↦ if j ∈ s then A row j else B row j) (fun k ↦ C row k) col :=
  rfl

/-- Entry of `Complementarity.mixedColRep` in the `A`/`B` block when `j ∈ s`. -/
theorem mixedColRep_apply_inl_mem {ρ ι κ : Type*} [DecidableEq ι]
    {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} {s : Finset ι} {row : ρ} {j : ι} (hj : j ∈ s) :
    mixedColRep A B C s row (Sum.inl j) = A row j := by
  simp [hj]

/-- Entry of `Complementarity.mixedColRep` in the `A`/`B` block when `j ∉ s`. -/
theorem mixedColRep_apply_inl_notMem {ρ ι κ : Type*} [DecidableEq ι]
    {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} {s : Finset ι} {row : ρ} {j : ι} (hj : j ∉ s) :
    mixedColRep A B C s row (Sum.inl j) = B row j := by
  simp [hj]

/-- Entry of `Complementarity.mixedColRep` in the `C` block. -/
theorem mixedColRep_apply_inr {ρ ι κ : Type*} [DecidableEq ι]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) (s : Finset ι) (row : ρ) (k : κ) :
    mixedColRep A B C s row (Sum.inr k) = C row k :=
  rfl

private lemma mixedColRep_mulVec {ρ ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) (s : Finset ι) (v : ι ⊕ κ → ℝ) :
    mixedColRep A B C s *ᵥ v =
      A *ᵥ (fun j ↦ if j ∈ s then v (Sum.inl j) else 0) +
        B *ᵥ (fun j ↦ if j ∈ s then 0 else v (Sum.inl j)) +
        C *ᵥ (fun k ↦ v (Sum.inr k)) := by
  ext row
  simp only [mulVec, dotProduct, mixedColRep_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.add_apply]
  have hAB : (∑ j : ι, (if j ∈ s then A row j else B row j) * v (Sum.inl j)) =
      (∑ j : ι, A row j * if j ∈ s then v (Sum.inl j) else 0) +
        (∑ j : ι, B row j * if j ∈ s then 0 else v (Sum.inl j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ s <;> simp [hj]
  rw [hAB, add_assoc]

/-- For a mixed-P triple `(A, B, C)`, every column-representative matrix `mixedColRep A B C s`
has injective `mulVec`. -/
theorem IsMixedP.mulVec_injective_mixedColRep {ρ ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} (h : IsMixedP A B C)
    (s : Finset ι) :
    Function.Injective (mixedColRep A B C s).mulVec := by
  intro v₁ v₂ hveq
  let v : ι ⊕ κ → ℝ := v₁ - v₂
  have hv : mixedColRep A B C s *ᵥ v = 0 := by rw [mulVec_sub, hveq, sub_self]
  let r : ι → ℝ := fun j ↦ if j ∈ s then v (Sum.inl j) else 0
  let s' : ι → ℝ := fun j ↦ if j ∈ s then 0 else v (Sum.inl j)
  let t : κ → ℝ := fun k ↦ v (Sum.inr k)
  have hsum : A *ᵥ r + B *ᵥ s' + C *ᵥ t = 0 := by
    rw [← mixedColRep_mulVec]
    exact hv
  have hrs_le : ∀ i : ι, r i * s' i ≤ 0 := fun i ↦ by
    by_cases hi : i ∈ s <;> simp [r, s', hi]
  have hnot : ¬ (r ≠ 0 ∨ s' ≠ 0) := by
    intro hne
    obtain ⟨i, hi⟩ := h.2 r s' t hsum hne
    exact absurd hi (not_lt_of_ge (hrs_le i))
  push Not at hnot
  rcases hnot with ⟨hr0, hs0⟩
  have hvinl : ∀ j : ι, v (Sum.inl j) = 0 := fun j ↦ by
    by_cases hj : j ∈ s
    · simpa [r, hj] using congrFun hr0 j
    · simpa [s', hj] using congrFun hs0 j
  have hCt : C *ᵥ t = C *ᵥ 0 := by
    rw [mulVec_zero]
    simpa [hr0, hs0] using hsum
  have ht0 : t = 0 := h.1 hCt
  have h0 : v = 0 := by
    ext col
    rcases col with j | k
    · exact hvinl j
    · exact congrFun ht0 k
  exact sub_eq_zero.mp h0

/-- For a mixed-P triple `(A, B, C)`, the columns of `mixedColRep A B C s` are linearly
independent over `ℝ`. -/
theorem IsMixedP.linearIndependent_cols_mixedColRep {ρ ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} (h : IsMixedP A B C)
    (s : Finset ι) :
    LinearIndependent ℝ (fun col row ↦ mixedColRep A B C s row col) :=
  Matrix.mulVec_injective_iff.mp (h.mulVec_injective_mixedColRep s)

/-- When `ρ = ι ⊕ κ`, every column-representative matrix `mixedColRep A B C s` of a mixed-P
triple has unit determinant. -/
theorem IsMixedP.isUnit_det_mixedColRep {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A B : Matrix (ι ⊕ κ) ι ℝ} {C : Matrix (ι ⊕ κ) κ ℝ} (h : IsMixedP A B C)
    (s : Finset ι) :
    IsUnit (mixedColRep A B C s).det :=
  (mixedColRep A B C s).isUnit_iff_isUnit_det.mp
    (Matrix.mulVec_injective_iff_isUnit.mp (h.mulVec_injective_mixedColRep s))

/-- For any equivalence `e : ρ ≃ ι ⊕ κ`, the reindexed square column representative
`Matrix.reindex e (Equiv.refl (ι ⊕ κ)) (mixedColRep A B C s)` of a mixed-P triple has unit
determinant. -/
theorem IsMixedP.isUnit_det_reindex_mixedColRep {ρ ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} (h : IsMixedP A B C)
    (e : ρ ≃ ι ⊕ κ) (s : Finset ι) :
    IsUnit (Matrix.reindex e (Equiv.refl (ι ⊕ κ)) (mixedColRep A B C s)).det := by
  have hinj : Function.Injective
      (Matrix.reindex e (Equiv.refl (ι ⊕ κ)) (mixedColRep A B C s)).mulVec := by
    intro v₁ v₂ hveq
    apply h.mulVec_injective_mixedColRep s
    ext row
    have hrow := congrFun hveq (e row)
    simpa [mulVec, dotProduct] using hrow
  exact (Matrix.reindex e (Equiv.refl (ι ⊕ κ)) (mixedColRep A B C s)).isUnit_iff_isUnit_det.mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)

end MixedColRep

/-! ### Interior-point block characterization of mixed-P₀ triples -/

section InteriorBlock

/-- Interior-point Jacobian block matrix `[[A, B, C], [diagonal w, diagonal y, 0]]`. -/
@[expose]
def interiorBlock {ρ ι κ : Type*} [DecidableEq ι]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) (w y : ι → ℝ) :
    Matrix (ρ ⊕ ι) (ι ⊕ ι ⊕ κ) ℝ :=
  Matrix.fromRows
    (Matrix.fromCols A (Matrix.fromCols B C))
    (Matrix.fromCols (Matrix.diagonal w) (Matrix.fromCols (Matrix.diagonal y) 0))

/-- Definitional expansion of `Complementarity.interiorBlock`. -/
theorem interiorBlock_def {ρ ι κ : Type*} [DecidableEq ι]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) (w y : ι → ℝ) :
    interiorBlock A B C w y =
      Matrix.fromRows
        (Matrix.fromCols A (Matrix.fromCols B C))
        (Matrix.fromCols (Matrix.diagonal w) (Matrix.fromCols (Matrix.diagonal y) 0)) :=
  rfl

/-- Top-row evaluation of `Complementarity.interiorBlock`. -/
@[simp, grind =]
theorem interiorBlock_apply_inl {ρ ι κ : Type*} [DecidableEq ι]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) (w y : ι → ℝ) (row : ρ) (col : ι ⊕ ι ⊕ κ) :
    interiorBlock A B C w y (Sum.inl row) col =
      Sum.elim (A row) (Sum.elim (B row) (C row)) col := by
  rcases col with j | (j | k) <;> rfl

/-- Bottom-row evaluation of `Complementarity.interiorBlock`. -/
@[simp, grind =]
theorem interiorBlock_apply_inr {ρ ι κ : Type*} [DecidableEq ι]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) (w y : ι → ℝ) (i : ι) (col : ι ⊕ ι ⊕ κ) :
    interiorBlock A B C w y (Sum.inr i) col =
      Sum.elim (Matrix.diagonal w i) (Sum.elim (Matrix.diagonal y i) 0) col := by
  rcases col with j | (j | k) <;> rfl

/-- Action of `Complementarity.interiorBlock` on a partitioned vector `(r, s, t)`. -/
theorem interiorBlock_mulVec {ρ ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) (w y : ι → ℝ) (v : ι ⊕ ι ⊕ κ → ℝ) :
    interiorBlock A B C w y *ᵥ v =
      Sum.elim
        (A *ᵥ (v ∘ Sum.inl) + B *ᵥ (v ∘ Sum.inr ∘ Sum.inl) + C *ᵥ (v ∘ Sum.inr ∘ Sum.inr))
        (fun i ↦ w i * v (Sum.inl i) + y i * v (Sum.inr (Sum.inl i))) := by
  rw [interiorBlock_def, fromRows_mulVec]
  congr 1
  · simp [add_assoc]
    rfl
  · ext i
    simp [mulVec_diagonal]

/-- Exact characterization of `Complementarity.IsMixedP0`: `(A, B, C)` is mixed-P₀ if and only if
the interior-point block matrix `interiorBlock A B C w y` has injective `mulVec` for all strictly
positive weight vectors `w, y > 0`. -/
theorem isMixedP0_iff_forall_injective_interiorBlock {ρ ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A B : Matrix ρ ι ℝ) (C : Matrix ρ κ ℝ) :
    IsMixedP0 A B C ↔
      ∀ w y : ι → ℝ, (∀ i, 0 < w i) → (∀ i, 0 < y i) →
        Function.Injective (interiorBlock A B C w y).mulVec := by
  constructor
  · intro h w y hw hy v₁ v₂ hveq
    let v : ι ⊕ ι ⊕ κ → ℝ := v₁ - v₂
    have hv : interiorBlock A B C w y *ᵥ v = 0 := by rw [mulVec_sub, hveq, sub_self]
    rw [interiorBlock_mulVec] at hv
    let r : ι → ℝ := v ∘ Sum.inl
    let s : ι → ℝ := v ∘ Sum.inr ∘ Sum.inl
    let t : κ → ℝ := v ∘ Sum.inr ∘ Sum.inr
    have htop : A *ᵥ r + B *ᵥ s + C *ᵥ t = 0 := funext fun row ↦ congrFun hv (Sum.inl row)
    have hbot : ∀ i : ι, w i * r i + y i * s i = 0 := fun i ↦ congrFun hv (Sum.inr i)
    have hneg : ∀ i : ι, r i ≠ 0 ∨ s i ≠ 0 → r i * s i < 0 := fun i hne ↦ by
      have hwy : 0 < w i * y i := mul_pos (hw i) (hy i)
      have hwr : y i * s i = -(w i * r i) := by linarith [hbot i]
      have hprod : w i * y i * (r i * s i) = -(w i * r i) ^ 2 := by
        calc w i * y i * (r i * s i) = (w i * r i) * (y i * s i) := by ring
          _ = (w i * r i) * (-(w i * r i)) := by rw [hwr]
          _ = -(w i * r i) ^ 2 := by ring
      have hsq : 0 < (w i * r i) ^ 2 := by
        rcases hne with hr | hs
        · exact sq_pos_of_ne_zero (mul_ne_zero (hw i).ne' hr)
        · have hyne : y i * s i ≠ 0 := mul_ne_zero (hy i).ne' hs
          have hwr : w i * r i = -(y i * s i) := by linarith [hbot i]
          rw [hwr, neg_sq]
          exact sq_pos_of_ne_zero hyne
      nlinarith
    have hzero : ¬ (r ≠ 0 ∨ s ≠ 0) := by
      intro hne
      obtain ⟨i, hne_i, hnonneg_i⟩ := h.2 r s t htop hne
      exact absurd (hneg i hne_i) (not_lt_of_ge hnonneg_i)
    push Not at hzero
    rcases hzero with ⟨hr0, hs0⟩
    have hCt : C *ᵥ t = C *ᵥ 0 := by
      rw [mulVec_zero]
      simpa [hr0, hs0] using htop
    have ht0 : t = 0 := h.1 hCt
    have hv0 : v = 0 := by
      ext col
      rcases col with i | (i | k)
      · exact congrFun hr0 i
      · exact congrFun hs0 i
      · exact congrFun ht0 k
    exact sub_eq_zero.mp hv0
  · intro hinj
    refine ⟨?_, fun r s t hsum hne ↦ ?_⟩
    · intro t₁ t₂ ht
      have hdiff : C *ᵥ (t₁ - t₂) = 0 := by rw [mulVec_sub, ht, sub_self]
      have h1 : ∀ i : ι, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
      have heq := hinj (fun _ ↦ 1) (fun _ ↦ 1) h1 h1
        (show interiorBlock A B C (fun _ ↦ 1) (fun _ ↦ 1) *ᵥ Sum.elim 0 (Sum.elim 0 (t₁ - t₂)) =
            interiorBlock A B C (fun _ ↦ 1) (fun _ ↦ 1) *ᵥ 0 by
          rw [interiorBlock_mulVec, mulVec_zero]
          ext row
          rcases row with row | i
          · simp only [Sum.elim_inl]
            change (A *ᵥ 0 + B *ᵥ 0 + C *ᵥ (t₁ - t₂)) row = 0
            rw [mulVec_zero, mulVec_zero, zero_add, zero_add]
            exact congrFun hdiff row
          · simp [Function.comp_def])
      ext k
      have hk := congrFun heq (Sum.inr (Sum.inr k))
      simpa [sub_eq_zero] using hk
    · by_contra hno
      push Not at hno
      let w : ι → ℝ := fun i ↦ if r i = 0 ∧ s i = 0 then 1 else |s i|
      let y : ι → ℝ := fun i ↦ if r i = 0 ∧ s i = 0 then 1 else |r i|
      have hw : ∀ i : ι, 0 < w i := fun i ↦ by
        by_cases hi : r i = 0 ∧ s i = 0
        · simp [w, hi]
        · have hlt : r i * s i < 0 := hno i (not_and_or.mp hi)
          have hs0 : s i ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at hlt; exact lt_irrefl 0 hlt
          simp [w, hi, abs_pos.mpr hs0]
      have hy : ∀ i : ι, 0 < y i := fun i ↦ by
        by_cases hi : r i = 0 ∧ s i = 0
        · simp [y, hi]
        · have hlt : r i * s i < 0 := hno i (not_and_or.mp hi)
          have hr0 : r i ≠ 0 := fun hz ↦ by rw [hz, zero_mul] at hlt; exact lt_irrefl 0 hlt
          simp [y, hi, abs_pos.mpr hr0]
      have hbot : ∀ i : ι, w i * r i + y i * s i = 0 := fun i ↦ by
        by_cases hi : r i = 0 ∧ s i = 0
        · simp [w, y, hi]
        · have hlt : r i * s i < 0 := hno i (not_and_or.mp hi)
          have hri_ne : r i ≠ 0 := fun hr0 ↦ by rw [hr0, zero_mul] at hlt; exact lt_irrefl 0 hlt
          simp only [w, y, hi, ↓reduceIte]
          rcases lt_or_gt_of_ne hri_ne with hrlt | hrgt
          · have hsgt : 0 < s i := by nlinarith
            rw [abs_of_pos hsgt, abs_of_neg hrlt]
            ring
          · have hslt : s i < 0 := by nlinarith
            rw [abs_of_neg hslt, abs_of_pos hrgt]
            ring
      have hv0 : interiorBlock A B C w y *ᵥ Sum.elim r (Sum.elim s t) =
          interiorBlock A B C w y *ᵥ 0 := by
        rw [interiorBlock_mulVec, mulVec_zero]
        ext row
        rcases row with row | i
        · simpa [Function.comp_def] using congrFun hsum row
        · simpa [Function.comp_def] using hbot i
      have heq := hinj w y hw hy hv0
      rcases hne with hrne | hsne
      · apply hrne
        ext i
        exact congrFun heq (Sum.inl i)
      · apply hsne
        ext i
        exact congrFun heq (Sum.inr (Sum.inl i))

/-- For any equivalence `e : ρ ⊕ ι ≃ ι ⊕ ι ⊕ κ`, the reindexed square interior-point Jacobian
block of a mixed-P₀ triple with positive weights `w, y > 0` has unit determinant. -/
theorem IsMixedP0.isUnit_det_reindex_interiorBlock {ρ ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A B : Matrix ρ ι ℝ} {C : Matrix ρ κ ℝ} (h : IsMixedP0 A B C)
    {w y : ι → ℝ} (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i)
    (e : ρ ⊕ ι ≃ ι ⊕ ι ⊕ κ) :
    IsUnit (Matrix.reindex e (Equiv.refl (ι ⊕ ι ⊕ κ)) (interiorBlock A B C w y)).det := by
  have hinj0 := (isMixedP0_iff_forall_injective_interiorBlock A B C).mp h w y hw hy
  have hinj : Function.Injective
      (Matrix.reindex e (Equiv.refl (ι ⊕ ι ⊕ κ)) (interiorBlock A B C w y)).mulVec := by
    intro v₁ v₂ hveq
    apply hinj0
    ext row
    have hrow := congrFun hveq (e row)
    simpa [mulVec, dotProduct] using hrow
  let M : Matrix (ι ⊕ ι ⊕ κ) (ι ⊕ ι ⊕ κ) ℝ :=
    Matrix.reindex e (Equiv.refl (ι ⊕ ι ⊕ κ)) (interiorBlock A B C w y)
  exact M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

/-- When `ρ = ι ⊕ κ`, the square reindexing of `interiorBlock A B C w y` under `Equiv.sumComm`
has unit determinant for every mixed-P₀ triple and every positive weight pair `w, y > 0`. -/
theorem IsMixedP0.isUnit_det_interiorBlock {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A B : Matrix (ι ⊕ κ) ι ℝ} {C : Matrix (ι ⊕ κ) κ ℝ} (h : IsMixedP0 A B C)
    {w y : ι → ℝ} (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i) :
    IsUnit (Matrix.reindex (Equiv.sumComm (ι ⊕ κ) ι) (Equiv.refl (ι ⊕ ι ⊕ κ))
      (interiorBlock A B C w y)).det :=
  h.isUnit_det_reindex_interiorBlock hw hy (Equiv.sumComm (ι ⊕ κ) ι)

/-- When `ρ = ι ⊕ κ`, the interior-point linear system `interiorBlock A B C w y *ᵥ v = rhs` has a
unique solution for every mixed-P₀ triple, every positive weight pair `w, y > 0`, and every
right-hand side `rhs`. -/
theorem IsMixedP0.existsUnique_mulVec_interiorBlock {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {A B : Matrix (ι ⊕ κ) ι ℝ} {C : Matrix (ι ⊕ κ) κ ℝ} (h : IsMixedP0 A B C)
    {w y : ι → ℝ} (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i)
    (rhs : (ι ⊕ κ) ⊕ ι → ℝ) :
    ∃! v : ι ⊕ ι ⊕ κ → ℝ, interiorBlock A B C w y *ᵥ v = rhs := by
  classical
  let e : (ι ⊕ κ) ⊕ ι ≃ ι ⊕ ι ⊕ κ := Equiv.sumComm (ι ⊕ κ) ι
  let M : Matrix (ι ⊕ ι ⊕ κ) (ι ⊕ ι ⊕ κ) ℝ :=
    Matrix.reindex e (Equiv.refl (ι ⊕ ι ⊕ κ)) (interiorBlock A B C w y)
  have hunit : IsUnit M := M.isUnit_iff_isUnit_det.mpr (h.isUnit_det_interiorBlock hw hy)
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit (rhs ∘ e.symm)
  refine ⟨v, ?_, fun v' hv' ↦ ?_⟩
  · ext row
    have hrow := congrFun hv (e row)
    simpa [M, e, mulVec, dotProduct] using hrow
  · exact (isMixedP0_iff_forall_injective_interiorBlock A B C).mp h w y hw hy (by
      rw [hv']
      ext row
      have hrow := congrFun hv (e row)
      simpa [M, e, mulVec, dotProduct] using hrow.symm)

end InteriorBlock

/-! ### Homotopy bridge from mixed-P triples to the W-property -/

section HomotopyBridge

/-- **Homotopy bridge**: for `A, B : Matrix (ι ⊕ κ) ι ℝ` and `C : Matrix (ι ⊕ κ) κ ℝ` satisfying
`Complementarity.IsMixedP A B C`, the square pair `W₀ = [A | C]` and `W₁ = [-B | C]` satisfies
`Matrix.HasWProperty W₀ W₁`. -/
theorem IsMixedP.hasWProperty {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A B : Matrix (ι ⊕ κ) ι ℝ} {C : Matrix (ι ⊕ κ) κ ℝ} (h : IsMixedP A B C) :
    Matrix.HasWProperty
      (Matrix.of fun row col ↦ Sum.elim (A row) (C row) col)
      (Matrix.of fun row col ↦ Sum.elim (fun j ↦ -B row j) (C row) col) := by
  let W₀ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.of fun row col ↦ Sum.elim (A row) (C row) col
  let W₁ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
    Matrix.of fun row col ↦ Sum.elim (fun j ↦ -B row j) (C row) col
  rw [hasWProperty_iff_forall_det_convexComboCols_ne_zero]
  intro θ hθ
  have hinj : Function.Injective (convexComboCols W₀ W₁ θ).mulVec := by
    intro v₁ v₂ hveq
    let v : ι ⊕ κ → ℝ := v₁ - v₂
    have hv : convexComboCols W₀ W₁ θ *ᵥ v = 0 := by rw [mulVec_sub, hveq, sub_self]
    let r : ι → ℝ := fun j ↦ θ (Sum.inl j) * v (Sum.inl j)
    let s : ι → ℝ := fun j ↦ -(1 - θ (Sum.inl j)) * v (Sum.inl j)
    let t : κ → ℝ := fun k ↦ v (Sum.inr k)
    have hsum : A *ᵥ r + B *ᵥ s + C *ᵥ t = 0 := by
      rw [← hv]
      ext row
      simp only [mulVec, dotProduct, convexComboCols_apply, W₀, W₁, of_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, r, s, t]
      have hAB : (∑ j : ι, A row j * (θ (Sum.inl j) * v (Sum.inl j))) +
          ∑ j : ι, B row j * (-(1 - θ (Sum.inl j)) * v (Sum.inl j)) =
          ∑ j : ι, (θ (Sum.inl j) * A row j + (1 - θ (Sum.inl j)) * -B row j) *
            v (Sum.inl j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hC : ∑ k : κ, C row k * v (Sum.inr k) =
          ∑ k : κ, (θ (Sum.inr k) * C row k + (1 - θ (Sum.inr k)) * C row k) *
            v (Sum.inr k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [add_assoc, ← hC, ← add_assoc, hAB]
    have hrs_le : ∀ i : ι, r i * s i ≤ 0 := fun i ↦ by
      have hprod : r i * s i =
          -(θ (Sum.inl i) * (1 - θ (Sum.inl i)) * v (Sum.inl i) ^ 2) := by
        simp only [r, s]; ring
      rw [hprod, neg_nonpos]
      exact mul_nonneg (mul_nonneg (hθ (Sum.inl i)).1 (sub_nonneg.mpr (hθ (Sum.inl i)).2))
        (sq_nonneg _)
    have hnot : ¬ (r ≠ 0 ∨ s ≠ 0) := by
      intro hne
      obtain ⟨i, hi⟩ := h.2 r s t hsum hne
      exact absurd hi (not_lt_of_ge (hrs_le i))
    push Not at hnot
    rcases hnot with ⟨hr0, hs0⟩
    have hvinl : ∀ j : ι, v (Sum.inl j) = 0 := fun j ↦ by
      have hrj := congrFun hr0 j
      have hsj := congrFun hs0 j
      simp only [r, s, Pi.zero_apply] at hrj hsj
      linarith
    have hCt : C *ᵥ t = C *ᵥ 0 := by
      rw [mulVec_zero]
      simpa [hr0, hs0] using hsum
    have ht0 : t = 0 := h.1 hCt
    have hv0 : v = 0 := by
      ext col
      rcases col with j | k
      · exact hvinl j
      · exact congrFun ht0 k
    exact sub_eq_zero.mp hv0
  exact isUnit_iff_ne_zero.mp
    ((convexComboCols W₀ W₁ θ).isUnit_iff_isUnit_det.mp
      (Matrix.mulVec_injective_iff_isUnit.mp hinj))

end HomotopyBridge

/-! ### Concrete witnesses and separation examples -/

section Witnesses

/-- Concrete positive `Complementarity.IsMixedP` witness with `ι = Fin 1` and `κ = Fin 1`
where all three blocks `A`, `B`, and `C` are nonzero and coupled. -/
theorem exists_isMixedP_fin_one_fin_one :
    ∃ (A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ IsMixedP A B C := by
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun row _ ↦ Sum.elim (fun _ ↦ -1) (fun _ ↦ 0) row
  let C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun row _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 2) row
  have hA : A ≠ 0 := fun h ↦ by
    have h0 := congr_fun₂ h (Sum.inl 0) 0
    norm_num [A] at h0
  have hB : B ≠ 0 := fun h ↦ by
    have h0 := congr_fun₂ h (Sum.inl 0) 0
    norm_num [B] at h0
  have hC : C ≠ 0 := fun h ↦ by
    have h0 := congr_fun₂ h (Sum.inl 0) 0
    norm_num [C] at h0
  have hCinj : Function.Injective C.mulVec := fun t₁ t₂ ht ↦ by
    have hr := congrFun ht (Sum.inr 0)
    simp only [mulVec, dotProduct, C, of_apply, Sum.elim_inr, Fin.sum_univ_one] at hr
    ext j
    fin_cases j
    change t₁ 0 = t₂ 0
    linarith
  have hMP : IsMixedP A B C := by
    refine ⟨hCinj, fun r s t hsum hne ↦ ⟨0, ?_⟩⟩
    have h0 := congrFun hsum (Sum.inl 0)
    have h1 := congrFun hsum (Sum.inr 0)
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, A, B, C, of_apply,
      Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one] at h0 h1
    have hrs : s 0 = r 0 / 2 := by linarith
    have hr0 : r 0 ≠ 0 := by
      intro hz
      have hs0 : s 0 = 0 := by linarith
      rcases hne with hne_r | hne_s
      · exact hne_r (funext fun j ↦ by fin_cases j; exact hz)
      · exact hne_s (funext fun j ↦ by fin_cases j; exact hs0)
    rw [hrs]
    have hsq : 0 < r 0 * r 0 := mul_self_pos.mpr hr0
    linarith
  exact ⟨A, B, C, hA, hB, hC, hMP⟩

/-- Concrete positive `Complementarity.IsMixedP` witness with `ι = Fin 2` and `κ = Fin 0`, using
non-symmetric matrices `A = ![![2, 1], ![-1, 2]]` and `B = ![![-1, 1], ![-1, -2]]`. -/
theorem exists_isMixedP_fin_two_fin_zero :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 0) ℝ),
      ¬ A.IsSymm ∧ ¬ B.IsSymm ∧ IsMixedP A B C := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![-1, 2]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 1], ![-1, -2]]
  let C : Matrix (Fin 2) (Fin 0) ℝ := Matrix.of fun _ k ↦ Fin.elim0 k
  have hnsA : ¬ A.IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    norm_num [A] at h01
  have hnsB : ¬ B.IsSymm := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    norm_num [B] at h01
  have hCinj : Function.Injective C.mulVec := fun t₁ t₂ _ ↦ funext fun k ↦ Fin.elim0 k
  have hMP : IsMixedP A B C := by
    refine ⟨hCinj, fun r s _ hsum hne ↦ ?_⟩
    have h0 := congrFun hsum 0
    have h1 := congrFun hsum 1
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, A, B, C, of_apply,
      Fin.sum_univ_two, Fin.sum_univ_zero, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hs_ne : s 0 ≠ 0 ∨ s 1 ≠ 0 := by
      by_contra hs0
      push Not at hs0
      rcases hs0 with ⟨hs00, hs01⟩
      have hr00 : r 0 = 0 := by linarith
      have hr01 : r 1 = 0 := by linarith
      rcases hne with hne_r | hne_s
      · exact hne_r (funext fun i ↦ by fin_cases i <;> assumption)
      · exact hne_s (funext fun i ↦ by fin_cases i <;> assumption)
    have hpos_sum : 0 < 5 * (r 0 * s 0 + r 1 * s 1) := by
      have hr0 : 5 * r 0 = s 0 - 4 * s 1 := by linarith
      have hr1 : 5 * r 1 = 3 * s 0 + 3 * s 1 := by linarith
      have hid : 5 * (r 0 * s 0 + r 1 * s 1) =
          s 0 ^ 2 - s 0 * s 1 + 3 * s 1 ^ 2 := by
        calc 5 * (r 0 * s 0 + r 1 * s 1) = (5 * r 0) * s 0 + (5 * r 1) * s 1 := by ring
          _ = (s 0 - 4 * s 1) * s 0 + (3 * s 0 + 3 * s 1) * s 1 := by rw [hr0, hr1]
          _ = s 0 ^ 2 - s 0 * s 1 + 3 * s 1 ^ 2 := by ring
      rw [hid]
      rcases hs_ne with hne0 | hne1
      · nlinarith [sq_pos_of_ne_zero hne0, sq_nonneg (s 0 - s 1 / 2), sq_nonneg (s 1)]
      · nlinarith [sq_pos_of_ne_zero hne1, sq_nonneg (s 0 - s 1 / 2)]
    by_contra hno
    push Not at hno
    linarith [hno 0, hno 1]
  exact ⟨A, B, C, hnsA, hnsB, hMP⟩

/-- Negative definiteness witness: `A = ![![-1]]` and `B = ![![1]]` on `Fin 1` with `κ = Fin 0`
satisfy `Complementarity.IsMixedP`, yet the column representative `mixedColRep A B C Finset.univ`
(reindexed to `Matrix (Fin 1) (Fin 1) ℝ`) equals `A` and is therefore not positive definite. -/
theorem exists_isMixedP_not_posDef_mixedColRep_fin_one :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin 0) ℝ),
      IsMixedP A B C ∧
        ¬ (Matrix.reindex (Equiv.refl (Fin 1)) (Equiv.sumEmpty (Fin 1) (Fin 0))
          (mixedColRep A B C Finset.univ)).PosDef := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 : ℝ)]]
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  let C : Matrix (Fin 1) (Fin 0) ℝ := Matrix.of fun _ k ↦ Fin.elim0 k
  have hMP : IsMixedP A B C := by
    refine ⟨fun t₁ t₂ _ ↦ funext fun k ↦ Fin.elim0 k, fun r s _ hsum hne ↦ ⟨0, ?_⟩⟩
    have h0 := congrFun hsum 0
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, A, B, C, of_apply,
      Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, Matrix.cons_val_fin_one] at h0
    have hrs : s 0 = r 0 := by linarith
    have hr0 : r 0 ≠ 0 := by
      intro hz
      have hs0 : s 0 = 0 := by linarith
      rcases hne with hne_r | hne_s
      · exact hne_r (funext fun i ↦ by fin_cases i; exact hz)
      · exact hne_s (funext fun i ↦ by fin_cases i; exact hs0)
    rw [hrs]
    exact mul_self_pos.mpr hr0
  have hnot_pd :
      ¬ (Matrix.reindex (Equiv.refl (Fin 1)) (Equiv.sumEmpty (Fin 1) (Fin 0))
        (mixedColRep A B C Finset.univ)).PosDef := by
    intro hpd
    let x : Fin 1 → ℝ := ![1]
    have hx : x ≠ 0 := fun h ↦ by
      have h0 := congrFun h 0
      norm_num [x] at h0
    have hpos := hpd.dotProduct_mulVec_pos hx
    simp only [x, dotProduct, mulVec, reindex_apply, submatrix_apply, Equiv.refl_symm,
      Equiv.coe_refl, id_eq, Equiv.sumEmpty_symm_apply, mixedColRep_apply, Sum.elim_inl,
      Finset.mem_univ, ↓reduceIte, A, of_apply, Fin.sum_univ_one,
      Matrix.cons_val_fin_one] at hpos
    norm_num at hpos
  exact ⟨A, B, C, hMP, hnot_pd⟩

/-- Separation witness between `Complementarity.IsMixedP0` and `Complementarity.IsMixedP`:
there exist nonzero `A, B, C` on `ι = Fin 1`, `κ = Fin 1` satisfying `IsMixedP0 A B C` while
failing `IsMixedP A B C`. -/
theorem exists_isMixedP0_not_isMixedP :
    ∃ (A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ IsMixedP0 A B C ∧ ¬ IsMixedP A B C := by
  let A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun row _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) row
  let B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun row _ ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) row
  let C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
    Matrix.of fun row _ ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) row
  have hA : A ≠ 0 := fun h ↦ by
    have h0 := congr_fun₂ h (Sum.inl 0) 0
    norm_num [A] at h0
  have hB : B ≠ 0 := fun h ↦ by
    have h0 := congr_fun₂ h (Sum.inr 0) 0
    norm_num [B] at h0
  have hC : C ≠ 0 := fun h ↦ by
    have h0 := congr_fun₂ h (Sum.inr 0) 0
    norm_num [C] at h0
  have hCinj : Function.Injective C.mulVec := fun t₁ t₂ ht ↦ by
    have hr := congrFun ht (Sum.inr 0)
    simp only [mulVec, dotProduct, C, of_apply, Sum.elim_inr, Fin.sum_univ_one] at hr
    ext j
    fin_cases j
    change t₁ 0 = t₂ 0
    linarith
  have hMP0 : IsMixedP0 A B C := by
    refine ⟨hCinj, fun r s t hsum hne ↦ ⟨0, ?_⟩⟩
    have h0 := congrFun hsum (Sum.inl 0)
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, A, B, C, of_apply,
      Sum.elim_inl, Fin.sum_univ_one] at h0
    have hr0 : r 0 = 0 := by linarith
    have hs0 : s 0 ≠ 0 := by
      intro hz
      rcases hne with hne_r | hne_s
      · exact hne_r (funext fun j ↦ by fin_cases j; exact hr0)
      · exact hne_s (funext fun j ↦ by fin_cases j; exact hz)
    refine ⟨Or.inr hs0, ?_⟩
    rw [hr0, zero_mul]
  have hnotMP : ¬ IsMixedP A B C := by
    intro hMP
    have hsum : A *ᵥ (0 : Fin 1 → ℝ) + B *ᵥ (1 : Fin 1 → ℝ) + C *ᵥ (-1 : Fin 1 → ℝ) = 0 := by
      ext row
      rcases row with i | i <;>
        simp [mulVec, dotProduct, A, B, C]
    have hne : (0 : Fin 1 → ℝ) ≠ 0 ∨ (1 : Fin 1 → ℝ) ≠ 0 := Or.inr one_ne_zero
    obtain ⟨i, hi⟩ := hMP.2 0 1 (-1) hsum hne
    simp at hi
  exact ⟨A, B, C, hA, hB, hC, hMP0, hnotMP⟩

end Witnesses

end Complementarity
