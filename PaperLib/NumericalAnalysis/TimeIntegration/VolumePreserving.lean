module

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability

/-!
# Volume-Preserving Integrators, Special Symplectic Tableaus, and Divergence-Free Classes
Special symplectic Runge–Kutta Butcher tableaus, canonical 2-stage Gauss–Legendre and equal-node
symplectic tableaus, coordinate Jacobian calculus for volume-preserving maps and divergence-free
vector fields on `n → ℝ`, and the Bader–McLaren–Quispel–Webb classes
$\mathcal{H}$, $\mathcal{S}$, $\mathcal{F}^{(\infty)}$, and $\mathcal{F}^{(2)}$.

## Main declarations
- `ButcherTableau.HasNonzeroWeights`, `ButcherTableau.IsSpecialSymplecticTableau`,
  `ButcherTableau.diagWeightMatrix`, `ButcherTableau.rankOneWeightMatrix`,
  `gaussLegendreTwoTableau`, `equalNodeSymplecticTwoTableau`.
- `NumericalAnalysis.jacobianMatrix`, `NumericalAnalysis.differentiable_mulVec`,
  `NumericalAnalysis.differentiableAt_mulVec`, `NumericalAnalysis.IsVolumePreservingMap`,
  `NumericalAnalysis.IsDivergenceFree`.
- `NumericalAnalysis.trace_eq_zero_of_conj_eq_neg_transpose`,
  `NumericalAnalysis.trace_eq_zero_of_conj_eq_neg`, `NumericalAnalysis.IsInClassH`,
  `NumericalAnalysis.IsInClassS`, `NumericalAnalysis.IsHamiltonianVectorField`,
  `NumericalAnalysis.partitionedVectorField`, `NumericalAnalysis.partialJacobian1`,
  `NumericalAnalysis.partialJacobian2`, `NumericalAnalysis.IsInClassFInfty`,
  `NumericalAnalysis.IsInClassF2`, `NumericalAnalysis.threeDimRotationMatrix`,
  `NumericalAnalysis.diagOneTwoNegThreeMatrix`,
  `NumericalAnalysis.exists_vp_class_separation_witnesses`.
-/

@[expose] public section

open scoped Matrix

/-! ### Special Symplectic Butcher Tableaus -/

namespace ButcherTableau
section SpecialSymplectic
variable {s : ℕ}
/-- A Butcher tableau has nonzero quadrature weights if `b_i ≠ 0` for every stage `i : Fin s`. -/
def HasNonzeroWeights (T : ButcherTableau s) : Prop := ∀ i : Fin s, T.weights i ≠ 0

lemma hasNonzeroWeights_def (T : ButcherTableau s) :
    T.HasNonzeroWeights = ∀ i : Fin s, T.weights i ≠ 0 := rfl

@[simp, grind =] lemma hasNonzeroWeights_iff {T : ButcherTableau s} :
    T.HasNonzeroWeights ↔ ∀ i : Fin s, T.weights i ≠ 0 := Iff.rfl

/-- A Butcher tableau `T` is special symplectic if it is symplectic and has nonzero weights. -/
def IsSpecialSymplecticTableau (T : ButcherTableau s) : Prop :=
  T.IsSymplecticTableau ∧ T.HasNonzeroWeights

lemma isSpecialSymplecticTableau_def (T : ButcherTableau s) :
    T.IsSpecialSymplecticTableau = (T.IsSymplecticTableau ∧ T.HasNonzeroWeights) := rfl

@[simp, grind =] lemma isSpecialSymplecticTableau_iff {T : ButcherTableau s} :
    T.IsSpecialSymplecticTableau ↔ T.IsSymplecticTableau ∧ T.HasNonzeroWeights := Iff.rfl

/-- Every special symplectic Butcher tableau is symplectic. -/
theorem IsSpecialSymplecticTableau.isSymplecticTableau {T : ButcherTableau s}
    (h : T.IsSpecialSymplecticTableau) : T.IsSymplecticTableau := h.1

/-- Every special symplectic Butcher tableau has nonzero quadrature weights. -/
theorem IsSpecialSymplecticTableau.hasNonzeroWeights {T : ButcherTableau s}
    (h : T.IsSpecialSymplecticTableau) : T.HasNonzeroWeights := h.2

/-- The diagonal weight matrix $B = \mathrm{diag}(b_1, \dots, b_s)$ of a Butcher tableau. -/
def diagWeightMatrix (T : ButcherTableau s) : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal T.weights

lemma diagWeightMatrix_def (T : ButcherTableau s) :
    T.diagWeightMatrix = Matrix.diagonal T.weights := rfl

@[simp, grind =] lemma diagWeightMatrix_apply (T : ButcherTableau s) (i j : Fin s) :
    T.diagWeightMatrix i j = if i = j then T.weights i else 0 := by
  simp [diagWeightMatrix_def, Matrix.diagonal_apply]

/-- The rank-one weight matrix $\mathbf{1} b^{\mathsf{T}}$ with $(i, j)$-entry $b_j$. -/
def rankOneWeightMatrix (T : ButcherTableau s) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun _ j ↦ T.weights j

lemma rankOneWeightMatrix_def (T : ButcherTableau s) :
    T.rankOneWeightMatrix = Matrix.of fun _ j ↦ T.weights j := rfl

@[simp, grind =] lemma rankOneWeightMatrix_apply (T : ButcherTableau s) (i j : Fin s) :
    T.rankOneWeightMatrix i j = T.weights j := rfl

/-- For a special symplectic Butcher tableau, `T.diagWeightMatrix` has unit determinant. -/
theorem IsSpecialSymplecticTableau.isUnit_det_diagWeightMatrix {T : ButcherTableau s}
    (h : T.IsSpecialSymplecticTableau) : IsUnit T.diagWeightMatrix.det := by
  rw [diagWeightMatrix_def, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun i _ ↦ h.hasNonzeroWeights i

/-- Entrywise conjugation identity `b_i * (a_{ij} - b_j) * b_j⁻¹ = -a_{ji}`. -/
theorem IsSpecialSymplecticTableau.mul_sub_mul_inv_eq_neg_transpose {T : ButcherTableau s}
    (h : T.IsSpecialSymplecticTableau) (i j : Fin s) :
    T.weights i * (T.matrix i j - T.weights j) * (T.weights j)⁻¹ = -T.matrix j i := by
  have hsymp := isSymplecticTableau_iff_forall.mp h.isSymplecticTableau i j
  have hnum : T.weights i * (T.matrix i j - T.weights j) = -(T.matrix j i * T.weights j) := by
    linarith
  rw [hnum, neg_mul, mul_inv_cancel_right₀ (h.hasNonzeroWeights j)]

/-- Matrix conjugation identity $B (A - \mathbf{1} b^{\mathsf{T}}) B^{-1} = -A^{\mathsf{T}}$. -/
theorem IsSpecialSymplecticTableau.diagWeightMatrix_mul_sub_rankOne_mul_inv {T : ButcherTableau s}
    (h : T.IsSpecialSymplecticTableau) :
    T.diagWeightMatrix * (T.matrix - T.rankOneWeightMatrix) * T.diagWeightMatrix⁻¹ =
      -T.matrixᵀ := by
  have hinv : T.diagWeightMatrix⁻¹ = Matrix.diagonal (fun j ↦ (T.weights j)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_; rw [diagWeightMatrix_def, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (h.hasNonzeroWeights i)]
    · simp [hij]
  rw [hinv, diagWeightMatrix_def]; ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply, rankOneWeightMatrix_apply,
    Matrix.neg_apply, Matrix.transpose_apply]
  exact h.mul_sub_mul_inv_eq_neg_transpose i j
end SpecialSymplectic
end ButcherTableau

/-! ### Canonical 1-Stage and 2-Stage Special Symplectic Tableaus -/

section CanonicalSpecialSymplectic
/-- The 1-stage Implicit Midpoint tableau has nonzero weights (`b_0 = 1 ≠ 0`). -/
theorem implicitMidpointTableau_hasNonzeroWeights :
    implicitMidpointTableau.HasNonzeroWeights := fun _ ↦ by simp

/-- The 1-stage Implicit Midpoint tableau is a special symplectic Butcher tableau. -/
theorem implicitMidpointTableau_isSpecialSymplecticTableau :
    implicitMidpointTableau.IsSpecialSymplecticTableau :=
  ⟨implicitMidpointTableau_isSymplecticTableau, implicitMidpointTableau_hasNonzeroWeights⟩

/-- The 2-stage, 4th-order Gauss–Legendre Runge–Kutta Butcher tableau. -/
noncomputable def gaussLegendreTwoTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1 / 4 | 0, 1 => 1 / 4 - Real.sqrt 3 / 6
    | 1, 0 => 1 / 4 + Real.sqrt 3 / 6 | _, _ => 1 / 4
  weights := fun _ ↦ 1 / 2
  nodes := fun i ↦ match i.val with | 0 => 1 / 2 - Real.sqrt 3 / 6 | _ => 1 / 2 + Real.sqrt 3 / 6

lemma gaussLegendreTwoTableau_def : gaussLegendreTwoTableau =
    ⟨Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => 1 / 4 | 0, 1 => 1 / 4 - Real.sqrt 3 / 6
      | 1, 0 => 1 / 4 + Real.sqrt 3 / 6 | _, _ => 1 / 4, fun _ ↦ 1 / 2,
    fun i ↦ match i.val with | 0 => 1 / 2 - Real.sqrt 3 / 6 | _ => 1 / 2 + Real.sqrt 3 / 6⟩ := rfl

@[simp, grind =] lemma gaussLegendreTwoTableau_matrix_zero_zero :
    gaussLegendreTwoTableau.matrix 0 0 = 1 / 4 := rfl

@[simp, grind =] lemma gaussLegendreTwoTableau_matrix_zero_one :
    gaussLegendreTwoTableau.matrix 0 1 = 1 / 4 - Real.sqrt 3 / 6 := rfl

@[simp, grind =] lemma gaussLegendreTwoTableau_matrix_one_zero :
    gaussLegendreTwoTableau.matrix 1 0 = 1 / 4 + Real.sqrt 3 / 6 := rfl

@[simp, grind =] lemma gaussLegendreTwoTableau_matrix_one_one :
    gaussLegendreTwoTableau.matrix 1 1 = 1 / 4 := rfl

@[simp, grind =] lemma gaussLegendreTwoTableau_weights_apply (i : Fin 2) :
    gaussLegendreTwoTableau.weights i = 1 / 2 := rfl

@[simp, grind =] lemma gaussLegendreTwoTableau_nodes_zero :
    gaussLegendreTwoTableau.nodes 0 = 1 / 2 - Real.sqrt 3 / 6 := rfl

@[simp, grind =] lemma gaussLegendreTwoTableau_nodes_one :
    gaussLegendreTwoTableau.nodes 1 = 1 / 2 + Real.sqrt 3 / 6 := rfl

/-- The 2-stage Gauss–Legendre tableau is symplectic. -/
theorem gaussLegendreTwoTableau_isSymplecticTableau :
    gaussLegendreTwoTableau.IsSymplecticTableau := by
  rw [ButcherTableau.isSymplecticTableau_iff_forall]
  intro i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The 2-stage Gauss–Legendre tableau has nonzero weights (`b_i = 1 / 2 ≠ 0`). -/
theorem gaussLegendreTwoTableau_hasNonzeroWeights :
    gaussLegendreTwoTableau.HasNonzeroWeights := fun _ ↦ by norm_num

/-- The 2-stage Gauss–Legendre tableau is a special symplectic Butcher tableau. -/
theorem gaussLegendreTwoTableau_isSpecialSymplecticTableau :
    gaussLegendreTwoTableau.IsSpecialSymplecticTableau :=
  ⟨gaussLegendreTwoTableau_isSymplecticTableau, gaussLegendreTwoTableau_hasNonzeroWeights⟩

/-- The 2-stage Gauss–Legendre tableau is node-consistent (`∑_j a_{ij} = c_i`). -/
theorem gaussLegendreTwoTableau_isNodeConsistent : gaussLegendreTwoTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; rw [Fin.sum_univ_two]; fin_cases i <;> simp <;> ring

/-- The 2-stage Gauss–Legendre tableau satisfies the order-1 Butcher condition. -/
theorem gaussLegendreTwoTableau_isOrderOne : gaussLegendreTwoTableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]; norm_num

/-- The 2-stage Gauss–Legendre tableau satisfies the order-2 Butcher conditions. -/
theorem gaussLegendreTwoTableau_isOrderTwo : gaussLegendreTwoTableau.IsOrderTwo :=
  ⟨gaussLegendreTwoTableau_isOrderOne, by rw [Fin.sum_univ_two]; simp; ring⟩

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma gaussLegendreTwo_row_nodes (i : Fin 2) :
    (∑ j : Fin 2, gaussLegendreTwoTableau.matrix i j * gaussLegendreTwoTableau.nodes j) =
      gaussLegendreTwoTableau.nodes i ^ 2 / 2 := by
  rw [Fin.sum_univ_two]; fin_cases i <;> simp <;> nlinarith [sq_sqrt_three]

/-- The 2-stage Gauss–Legendre tableau satisfies the order-3 Butcher conditions. -/
theorem gaussLegendreTwoTableau_isOrderThree : gaussLegendreTwoTableau.IsOrderThree := by
  have hquad : (∑ i : Fin 2, gaussLegendreTwoTableau.weights i *
      gaussLegendreTwoTableau.nodes i ^ 2) = 1 / 3 := by
    rw [Fin.sum_univ_two]; simp; nlinarith [sq_sqrt_three]
  refine ⟨gaussLegendreTwoTableau_isOrderTwo, hquad, ?_⟩
  have hrow : ∀ i : Fin 2, (∑ j : Fin 2, gaussLegendreTwoTableau.weights i *
      gaussLegendreTwoTableau.matrix i j * gaussLegendreTwoTableau.nodes j) =
      gaussLegendreTwoTableau.weights i * (gaussLegendreTwoTableau.nodes i ^ 2 / 2) := fun i ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, gaussLegendreTwo_row_nodes]
  simp_rw [hrow, ← mul_div_assoc, ← Finset.sum_div, hquad]; norm_num

/-- Fourth-order bushy-tree Butcher condition `∑_i b_i c_i^3 = 1 / 4`. -/
theorem gaussLegendreTwoTableau_orderFour_bushy :
    (∑ i : Fin 2, gaussLegendreTwoTableau.weights i * gaussLegendreTwoTableau.nodes i ^ 3) =
      1 / 4 := by
  rw [Fin.sum_univ_two]; simp
  have hcub : ∀ r : ℝ, (1 / 2 - r / 6) ^ 3 + (1 / 2 + r / 6) ^ 3 = 1 / 4 + r ^ 2 / 12 :=
    fun r ↦ by ring
  nlinarith [hcub (Real.sqrt 3), sq_sqrt_three]

/-- Fourth-order mixed-tree Butcher condition `∑_{i,j} b_i c_i a_{ij} c_j = 1 / 8`. -/
theorem gaussLegendreTwoTableau_orderFour_mixed :
    (∑ i : Fin 2, ∑ j : Fin 2, gaussLegendreTwoTableau.weights i *
      gaussLegendreTwoTableau.nodes i * gaussLegendreTwoTableau.matrix i j *
      gaussLegendreTwoTableau.nodes j) = 1 / 8 := by
  have hrow : ∀ i : Fin 2, (∑ j : Fin 2, gaussLegendreTwoTableau.weights i *
      gaussLegendreTwoTableau.nodes i * gaussLegendreTwoTableau.matrix i j *
      gaussLegendreTwoTableau.nodes j) =
      (gaussLegendreTwoTableau.weights i * gaussLegendreTwoTableau.nodes i ^ 3) / 2 := fun i ↦ by
    simp_rw [mul_assoc (gaussLegendreTwoTableau.weights i * gaussLegendreTwoTableau.nodes i),
      ← Finset.mul_sum, gaussLegendreTwo_row_nodes]; ring
  simp_rw [hrow, ← Finset.sum_div, gaussLegendreTwoTableau_orderFour_bushy]; norm_num

/-- Fourth-order tall-bush Butcher condition `∑_{i,j} b_i a_{ij} c_j^2 = 1 / 12`. -/
theorem gaussLegendreTwoTableau_orderFour_tall :
    (∑ i : Fin 2, ∑ j : Fin 2, gaussLegendreTwoTableau.weights i *
      gaussLegendreTwoTableau.matrix i j * gaussLegendreTwoTableau.nodes j ^ 2) = 1 / 12 := by
  simp only [Fin.sum_univ_two, gaussLegendreTwoTableau_weights_apply,
    gaussLegendreTwoTableau_matrix_zero_zero, gaussLegendreTwoTableau_matrix_zero_one,
    gaussLegendreTwoTableau_matrix_one_zero, gaussLegendreTwoTableau_matrix_one_one,
    gaussLegendreTwoTableau_nodes_zero, gaussLegendreTwoTableau_nodes_one]
  nlinarith [sq_sqrt_three]

/-- Fourth-order chain-tree Butcher condition `∑_{i,j,k} b_i a_{ij} a_{jk} c_k = 1 / 24`. -/
theorem gaussLegendreTwoTableau_orderFour_chain :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, gaussLegendreTwoTableau.weights i *
      gaussLegendreTwoTableau.matrix i j * gaussLegendreTwoTableau.matrix j k *
      gaussLegendreTwoTableau.nodes k) = 1 / 24 := by
  have hinner : ∀ i j : Fin 2, (∑ k : Fin 2, gaussLegendreTwoTableau.weights i *
      gaussLegendreTwoTableau.matrix i j * gaussLegendreTwoTableau.matrix j k *
      gaussLegendreTwoTableau.nodes k) =
      (gaussLegendreTwoTableau.weights i * gaussLegendreTwoTableau.matrix i j *
        gaussLegendreTwoTableau.nodes j ^ 2) / 2 := fun i j ↦ by
    simp_rw [mul_assoc (gaussLegendreTwoTableau.weights i * gaussLegendreTwoTableau.matrix i j),
      ← Finset.mul_sum, gaussLegendreTwo_row_nodes]; ring
  simp_rw [hinner, ← Finset.sum_div, gaussLegendreTwoTableau_orderFour_tall]; norm_num

/-- The two stage nodes of the 2-stage Gauss–Legendre tableau are distinct. -/
theorem gaussLegendreTwoTableau_nodes_ne :
    gaussLegendreTwoTableau.nodes 0 ≠ gaussLegendreTwoTableau.nodes 1 := by
  simp only [gaussLegendreTwoTableau_nodes_zero, gaussLegendreTwoTableau_nodes_one]
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- Two-parameter family of 2-stage symplectic Butcher tableaus with equal stage nodes
$c_0 = c_1 = \frac{1}{2}$ and weights $b = (w, 1 - w)$. -/
noncomputable def equalNodeSymplecticTwoTableau (d w : ℝ) : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => w / 2 | 0, 1 => (1 - w) / 2 + d * (1 - w)
    | 1, 0 => w / 2 - d * w | _, _ => (1 - w) / 2
  weights := fun i ↦ match i.val with | 0 => w | _ => 1 - w
  nodes := fun _ ↦ 1 / 2

lemma equalNodeSymplecticTwoTableau_def (d w : ℝ) : equalNodeSymplecticTwoTableau d w =
    ⟨Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => w / 2 | 0, 1 => (1 - w) / 2 + d * (1 - w)
      | 1, 0 => w / 2 - d * w | _, _ => (1 - w) / 2,
    fun i ↦ match i.val with | 0 => w | _ => 1 - w, fun _ ↦ 1 / 2⟩ := rfl

@[simp, grind =] lemma equalNodeSymplecticTwoTableau_matrix_zero_zero (d w : ℝ) :
    (equalNodeSymplecticTwoTableau d w).matrix 0 0 = w / 2 := rfl

@[simp, grind =] lemma equalNodeSymplecticTwoTableau_matrix_zero_one (d w : ℝ) :
    (equalNodeSymplecticTwoTableau d w).matrix 0 1 = (1 - w) / 2 + d * (1 - w) := rfl

@[simp, grind =] lemma equalNodeSymplecticTwoTableau_matrix_one_zero (d w : ℝ) :
    (equalNodeSymplecticTwoTableau d w).matrix 1 0 = w / 2 - d * w := rfl

@[simp, grind =] lemma equalNodeSymplecticTwoTableau_matrix_one_one (d w : ℝ) :
    (equalNodeSymplecticTwoTableau d w).matrix 1 1 = (1 - w) / 2 := rfl

@[simp, grind =] lemma equalNodeSymplecticTwoTableau_weights_zero (d w : ℝ) :
    (equalNodeSymplecticTwoTableau d w).weights 0 = w := rfl

@[simp, grind =] lemma equalNodeSymplecticTwoTableau_weights_one (d w : ℝ) :
    (equalNodeSymplecticTwoTableau d w).weights 1 = 1 - w := rfl

@[simp, grind =] lemma equalNodeSymplecticTwoTableau_nodes_apply (d w : ℝ) (i : Fin 2) :
    (equalNodeSymplecticTwoTableau d w).nodes i = 1 / 2 := rfl

/-- The two stage nodes of `equalNodeSymplecticTwoTableau d w` coincide (`c_0 = c_1`). -/
theorem equalNodeSymplecticTwoTableau_nodes_eq (d w : ℝ) :
    (equalNodeSymplecticTwoTableau d w).nodes 0 = (equalNodeSymplecticTwoTableau d w).nodes 1 := rfl

/-- Every tableau in `equalNodeSymplecticTwoTableau d w` is symplectic. -/
theorem equalNodeSymplecticTwoTableau_isSymplecticTableau (d w : ℝ) :
    (equalNodeSymplecticTwoTableau d w).IsSymplecticTableau := by
  rw [ButcherTableau.isSymplecticTableau_iff_forall]
  intro i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `equalNodeSymplecticTwoTableau d w` has nonzero weights whenever `w ≠ 0` and `w ≠ 1`. -/
theorem equalNodeSymplecticTwoTableau_hasNonzeroWeights (d : ℝ) {w : ℝ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) : (equalNodeSymplecticTwoTableau d w).HasNonzeroWeights := by
  intro i; fin_cases i
  · exact hw0
  · exact sub_ne_zero.mpr hw1.symm

/-- `equalNodeSymplecticTwoTableau d w` is special symplectic whenever `w ≠ 0` and `w ≠ 1`. -/
theorem equalNodeSymplecticTwoTableau_isSpecialSymplecticTableau (d : ℝ) {w : ℝ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) : (equalNodeSymplecticTwoTableau d w).IsSpecialSymplecticTableau :=
  ⟨equalNodeSymplecticTwoTableau_isSymplecticTableau d w,
    equalNodeSymplecticTwoTableau_hasNonzeroWeights d hw0 hw1⟩

/-- Every tableau in `equalNodeSymplecticTwoTableau d w` satisfies order-1 consistency. -/
theorem equalNodeSymplecticTwoTableau_isOrderOne (d w : ℝ) :
    (equalNodeSymplecticTwoTableau d w).IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]; simp

/-- Every tableau in `equalNodeSymplecticTwoTableau d w` satisfies order-2 consistency. -/
theorem equalNodeSymplecticTwoTableau_isOrderTwo (d w : ℝ) :
    (equalNodeSymplecticTwoTableau d w).IsOrderTwo :=
  ⟨equalNodeSymplecticTwoTableau_isOrderOne d w, by rw [Fin.sum_univ_two]; simp; ring⟩

/-- Negative witness: Forward Euler is not a special symplectic Butcher tableau. -/
theorem not_isSpecialSymplecticTableau_forwardEulerTableau :
    ¬ forwardEulerTableau.IsSpecialSymplecticTableau := fun h ↦ by
  have h00 := ButcherTableau.isSymplecticTableau_iff_forall.mp h.isSymplecticTableau 0 0
  norm_num at h00

/-- Negative witness: Backward Euler is not a special symplectic Butcher tableau. -/
theorem not_isSpecialSymplecticTableau_backwardEulerTableau :
    ¬ backwardEulerTableau.IsSpecialSymplecticTableau :=
  fun h ↦ not_backwardEulerTableau_isSymplecticTableau h.isSymplecticTableau
end CanonicalSpecialSymplectic

/-! ### Coordinate Jacobian, Volume-Preserving Maps, and Divergence-Free Vector Fields -/

namespace NumericalAnalysis
section LinearMulVecDiff
variable {n : Type*} [Fintype n]
/-- Linear matrix multiplication `y ↦ A *ᵥ y` is globally differentiable on `n → ℝ`. -/
theorem differentiable_mulVec (A : Matrix n n ℝ) :
    Differentiable ℝ (fun y : n → ℝ ↦ A *ᵥ y) :=
  (LinearMap.toContinuousLinearMap A.mulVecLin).differentiable

/-- Linear matrix multiplication `z ↦ A *ᵥ z` is differentiable at every point `y : n → ℝ`. -/
theorem differentiableAt_mulVec (A : Matrix n n ℝ) (y : n → ℝ) :
    DifferentiableAt ℝ (fun z : n → ℝ ↦ A *ᵥ z) y := differentiable_mulVec A y
end LinearMulVecDiff

section CoordinateJacobian
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Coordinate Jacobian matrix `J_f(y) : Matrix n n ℝ` representing `fderiv ℝ f y`. -/
noncomputable def jacobianMatrix (f : (n → ℝ) → (n → ℝ)) (y : n → ℝ) : Matrix n n ℝ :=
  LinearMap.toMatrix' (fderiv ℝ f y).toLinearMap

lemma jacobianMatrix_def (f : (n → ℝ) → (n → ℝ)) (y : n → ℝ) :
    jacobianMatrix f y = LinearMap.toMatrix' (fderiv ℝ f y).toLinearMap := rfl

@[simp, grind =] lemma jacobianMatrix_apply (f : (n → ℝ) → (n → ℝ)) (y : n → ℝ) (i j : n) :
    jacobianMatrix f y i j = fderiv ℝ f y (Pi.single j 1) i := by
  rw [jacobianMatrix_def, LinearMap.toMatrix'_apply]; rfl

@[simp, grind =] lemma jacobianMatrix_mulVec (f : (n → ℝ) → (n → ℝ)) (y v : n → ℝ) :
    jacobianMatrix f y *ᵥ v = fderiv ℝ f y v := by
  rw [jacobianMatrix_def, LinearMap.toMatrix'_mulVec]; rfl

/-- Computing `jacobianMatrix f y` from an explicit Fréchet derivative `HasFDerivAt f L y`. -/
theorem jacobianMatrix_of_hasFDerivAt {f : (n → ℝ) → (n → ℝ)} {L : (n → ℝ) →L[ℝ] (n → ℝ)}
    {y : n → ℝ} (hf : HasFDerivAt f L y) :
    jacobianMatrix f y = LinearMap.toMatrix' L.toLinearMap := by rw [jacobianMatrix_def, hf.fderiv]

/-- The Jacobian matrix of the identity map is the identity matrix. -/
@[simp, grind =] theorem jacobianMatrix_id (y : n → ℝ) :
    jacobianMatrix (id : (n → ℝ) → (n → ℝ)) y = 1 := by
  rw [jacobianMatrix_of_hasFDerivAt (hasFDerivAt_id y)]; exact LinearMap.toMatrix'_id

/-- The Jacobian matrix of a constant map vanishes identically. -/
@[simp] theorem jacobianMatrix_const (c y : n → ℝ) :
    jacobianMatrix (fun _ : n → ℝ ↦ c) y = 0 := by
  rw [jacobianMatrix_of_hasFDerivAt (hasFDerivAt_const c y)]; simp

/-- The Jacobian matrix of the linear map `z ↦ A *ᵥ z` equals `A` at every point `y`. -/
@[simp, grind =] theorem jacobianMatrix_mulVec_map (A : Matrix n n ℝ) (y : n → ℝ) :
    jacobianMatrix (fun z : n → ℝ ↦ A *ᵥ z) y = A := by
  have h : HasFDerivAt (fun z : n → ℝ ↦ A *ᵥ z)
      (LinearMap.toContinuousLinearMap A.mulVecLin) y :=
    (LinearMap.toContinuousLinearMap A.mulVecLin).hasFDerivAt
  rw [jacobianMatrix_of_hasFDerivAt h]; exact Matrix.toMatrix'_mulVecLin A

/-- Additivity of `jacobianMatrix` at a point of differentiability. -/
theorem jacobianMatrix_add {f g : (n → ℝ) → (n → ℝ)} {y : n → ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    jacobianMatrix (fun z ↦ f z + g z) y = jacobianMatrix f y + jacobianMatrix g y := by
  change jacobianMatrix (f + g) y = _
  rw [jacobianMatrix_of_hasFDerivAt (hf.hasFDerivAt.add hg.hasFDerivAt)]; simp [jacobianMatrix_def]

/-- Subtractivity of `jacobianMatrix` at a point of differentiability. -/
theorem jacobianMatrix_sub {f g : (n → ℝ) → (n → ℝ)} {y : n → ℝ}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    jacobianMatrix (fun z ↦ f z - g z) y = jacobianMatrix f y - jacobianMatrix g y := by
  change jacobianMatrix (f - g) y = _
  rw [jacobianMatrix_of_hasFDerivAt (hf.hasFDerivAt.sub hg.hasFDerivAt)]; simp [jacobianMatrix_def]

/-- Scalar homogeneity of `jacobianMatrix` at a point of differentiability. -/
theorem jacobianMatrix_smul {f : (n → ℝ) → (n → ℝ)} {y : n → ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f y) :
    jacobianMatrix (fun z ↦ c • f z) y = c • jacobianMatrix f y := by
  change jacobianMatrix (c • f) y = _
  rw [jacobianMatrix_of_hasFDerivAt (hf.hasFDerivAt.const_smul c)]; simp [jacobianMatrix_def]

/-- Finite-sum linearity of `jacobianMatrix` at a point of differentiability. -/
theorem jacobianMatrix_finset_sum {ι : Type*} {s : Finset ι} {f : ι → (n → ℝ) → (n → ℝ)}
    {y : n → ℝ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) :
    jacobianMatrix (fun z ↦ ∑ i ∈ s, f i z) y = ∑ i ∈ s, jacobianMatrix (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_d : ∀ i ∈ s, DifferentiableAt ℝ (f i) y :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [jacobianMatrix_add (hf a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hs_d),
      ih hs_d]

/-- Chain rule for `jacobianMatrix` under composition of differentiable maps. -/
theorem jacobianMatrix_comp {g f : (n → ℝ) → (n → ℝ)} {y : n → ℝ}
    (hg : DifferentiableAt ℝ g (f y)) (hf : DifferentiableAt ℝ f y) :
    jacobianMatrix (g ∘ f) y = jacobianMatrix g (f y) * jacobianMatrix f y := by
  rw [jacobianMatrix_of_hasFDerivAt (hg.hasFDerivAt.comp y hf.hasFDerivAt)]
  exact LinearMap.toMatrix'_comp (fderiv ℝ g (f y)).toLinearMap (fderiv ℝ f y).toLinearMap
end CoordinateJacobian

section VolumePreservingAndDivergenceFree
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- A map `Φ` is volume-preserving if it is differentiable with unit Jacobian determinant. -/
def IsVolumePreservingMap (Φ : (n → ℝ) → (n → ℝ)) : Prop :=
  Differentiable ℝ Φ ∧ ∀ y : n → ℝ, (jacobianMatrix Φ y).det = 1

lemma isVolumePreservingMap_def (Φ : (n → ℝ) → (n → ℝ)) :
    IsVolumePreservingMap Φ = (Differentiable ℝ Φ ∧ ∀ y, (jacobianMatrix Φ y).det = 1) := rfl

@[simp, grind =] lemma isVolumePreservingMap_iff {Φ : (n → ℝ) → (n → ℝ)} :
    IsVolumePreservingMap Φ ↔ Differentiable ℝ Φ ∧ ∀ y, (jacobianMatrix Φ y).det = 1 := Iff.rfl

/-- The identity map on `n → ℝ` is volume-preserving. -/
theorem isVolumePreservingMap_id : IsVolumePreservingMap (id : (n → ℝ) → (n → ℝ)) :=
  ⟨differentiable_id, fun y ↦ by rw [jacobianMatrix_id, Matrix.det_one]⟩

/-- Volume-preserving maps are closed under composition. -/
theorem IsVolumePreservingMap.comp {Ψ Φ : (n → ℝ) → (n → ℝ)}
    (hΨ : IsVolumePreservingMap Ψ) (hΦ : IsVolumePreservingMap Φ) :
    IsVolumePreservingMap (Ψ ∘ Φ) := by
  refine ⟨hΨ.1.comp hΦ.1, fun y ↦ ?_⟩
  rw [jacobianMatrix_comp (hΨ.1 (Φ y)) (hΦ.1 y), Matrix.det_mul, hΨ.2 (Φ y), hΦ.2 y, mul_one]

/-- Every finite iterate `Φ^[k]` of a volume-preserving map is volume-preserving. -/
theorem IsVolumePreservingMap.iterate {Φ : (n → ℝ) → (n → ℝ)}
    (hΦ : IsVolumePreservingMap Φ) (k : ℕ) : IsVolumePreservingMap (Φ^[k]) := by
  induction k with
  | zero => exact isVolumePreservingMap_id
  | succ k ih => rw [Function.iterate_succ']; exact hΦ.comp ih

/-- Any finite composition `L.foldr Function.comp id` of volume-preserving maps is
volume-preserving. -/
theorem IsVolumePreservingMap.list_foldr_comp (L : List ((n → ℝ) → (n → ℝ)))
    (hL : ∀ Φ ∈ L, IsVolumePreservingMap Φ) :
    IsVolumePreservingMap (L.foldr Function.comp id) := by
  induction L with
  | nil => exact isVolumePreservingMap_id
  | cons Φ tl ih =>
    exact (hL Φ List.mem_cons_self).comp (ih fun Ψ hΨ ↦ hL Ψ (List.mem_cons_of_mem Φ hΨ))

/-- Negative witness on `[Nontrivial n]`: a constant map is not volume-preserving. -/
theorem not_isVolumePreservingMap_const [Nontrivial n] (c : n → ℝ) :
    ¬ IsVolumePreservingMap (fun _ : n → ℝ ↦ c) := fun h ↦ by
  have hdet := h.2 0; rw [jacobianMatrix_const, Matrix.det_zero] at hdet; exact zero_ne_one hdet

/-- Positive and negative witnesses for `IsVolumePreservingMap` on any `[Nontrivial n]`. -/
theorem exists_isVolumePreservingMap_and_not [Nontrivial n] :
    (∃ Φ : (n → ℝ) → (n → ℝ), IsVolumePreservingMap Φ) ∧
      (∃ Φ : (n → ℝ) → (n → ℝ), ¬ IsVolumePreservingMap Φ) :=
  ⟨⟨id, isVolumePreservingMap_id⟩, ⟨fun _ ↦ 0, not_isVolumePreservingMap_const 0⟩⟩

/-- A vector field `f` is divergence-free if it is differentiable with traceless Jacobian. -/
def IsDivergenceFree (f : (n → ℝ) → (n → ℝ)) : Prop :=
  Differentiable ℝ f ∧ ∀ y : n → ℝ, (jacobianMatrix f y).trace = 0

lemma isDivergenceFree_def (f : (n → ℝ) → (n → ℝ)) :
    IsDivergenceFree f = (Differentiable ℝ f ∧ ∀ y, (jacobianMatrix f y).trace = 0) := rfl

@[simp, grind =] lemma isDivergenceFree_iff {f : (n → ℝ) → (n → ℝ)} :
    IsDivergenceFree f ↔ Differentiable ℝ f ∧ ∀ y, (jacobianMatrix f y).trace = 0 := Iff.rfl

/-- Every constant vector field is divergence-free. -/
theorem isDivergenceFree_const (c : n → ℝ) : IsDivergenceFree (fun _ : n → ℝ ↦ c) :=
  ⟨differentiable_const c, fun y ↦ by rw [jacobianMatrix_const, Matrix.trace_zero]⟩

/-- The sum of two divergence-free vector fields is divergence-free. -/
theorem IsDivergenceFree.add {f g : (n → ℝ) → (n → ℝ)}
    (hf : IsDivergenceFree f) (hg : IsDivergenceFree g) : IsDivergenceFree (fun y ↦ f y + g y) :=
  ⟨hf.1.add hg.1, fun y ↦ by
    rw [jacobianMatrix_add (hf.1 y) (hg.1 y), Matrix.trace_add, hf.2 y, hg.2 y, add_zero]⟩

/-- Any real scalar multiple of a divergence-free vector field is divergence-free. -/
theorem IsDivergenceFree.smul {f : (n → ℝ) → (n → ℝ)} (c : ℝ) (hf : IsDivergenceFree f) :
    IsDivergenceFree (fun y ↦ c • f y) :=
  ⟨hf.1.const_smul c, fun y ↦ by
    rw [jacobianMatrix_smul c (hf.1 y), Matrix.trace_smul, hf.2 y, smul_zero]⟩

/-- A linear vector field `y ↦ A *ᵥ y` is divergence-free if and only if `A.trace = 0`. -/
theorem isDivergenceFree_mulVec_iff (A : Matrix n n ℝ) :
    IsDivergenceFree (fun y : n → ℝ ↦ A *ᵥ y) ↔ A.trace = 0 :=
  ⟨fun h ↦ by simpa using h.2 0,
    fun htr ↦ ⟨differentiable_mulVec A, fun y ↦ by rw [jacobianMatrix_mulVec_map, htr]⟩⟩

/-- Negative witness on `[Nontrivial n]`: `id` is not divergence-free. -/
theorem not_isDivergenceFree_id [Nontrivial n] : ¬ IsDivergenceFree (id : (n → ℝ) → (n → ℝ)) :=
  fun h ↦ by
    have htr := h.2 0; rw [jacobianMatrix_id, Matrix.trace_one] at htr
    linarith [show (0 : ℝ) < (Fintype.card n : ℝ) from Nat.cast_pos.mpr Fintype.card_pos]

/-- Positive and negative witnesses for `IsDivergenceFree` on any `[Nontrivial n]`. -/
theorem exists_isDivergenceFree_and_not [Nontrivial n] :
    (∃ f : (n → ℝ) → (n → ℝ), IsDivergenceFree f) ∧
      (∃ f : (n → ℝ) → (n → ℝ), ¬ IsDivergenceFree f) :=
  ⟨⟨fun _ ↦ 0, isDivergenceFree_const 0⟩, ⟨id, not_isDivergenceFree_id⟩⟩
end VolumePreservingAndDivergenceFree

/-! ### Bader–McLaren–Quispel–Webb Divergence-Free Classes -/

section MatrixTraceConjugation
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma conj_pow_eq {P A : Matrix n n ℝ} (hP : IsUnit P.det) (k : ℕ) :
    P * A ^ k * P⁻¹ = (P * A * P⁻¹) ^ k := by
  induction k with
  | zero => simp [Matrix.mul_nonsing_inv _ hP]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    have hmid : (P * A ^ k * P⁻¹) * (P * A * P⁻¹) = P * A ^ k * (P⁻¹ * P) * A * P⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- If `P` is invertible and `P * A * P⁻¹ = -Aᵀ`, then `A.trace = 0`. -/
theorem trace_eq_zero_of_conj_eq_neg_transpose {P A : Matrix n n ℝ}
    (hP : IsUnit P.det) (h : P * A * P⁻¹ = -Aᵀ) : A.trace = 0 := by
  have htr : (P * A * P⁻¹).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
  rw [h, Matrix.trace_neg, Matrix.trace_transpose] at htr; linarith

/-- If `P` is invertible and `P * A * P⁻¹ = -A`, then `A.trace = 0`. -/
theorem trace_eq_zero_of_conj_eq_neg {P A : Matrix n n ℝ}
    (hP : IsUnit P.det) (h : P * A * P⁻¹ = -A) : A.trace = 0 := by
  have htr : (P * A * P⁻¹).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
  rw [h, Matrix.trace_neg] at htr; linarith

/-- If `P` is invertible and `P * A * P⁻¹ = -Aᵀ`, then `(A ^ k).trace = 0` for every odd `k`. -/
theorem trace_pow_odd_eq_zero_of_conj_eq_neg_transpose {P A : Matrix n n ℝ}
    (hP : IsUnit P.det) (h : P * A * P⁻¹ = -Aᵀ) {k : ℕ} (hk : Odd k) : (A ^ k).trace = 0 := by
  refine trace_eq_zero_of_conj_eq_neg_transpose hP ?_
  rw [conj_pow_eq hP k, h, hk.neg_pow, Matrix.transpose_pow]

/-- If `P` is invertible and `P * A * P⁻¹ = -A`, then `(A ^ k).trace = 0` for every odd `k`. -/
theorem trace_pow_odd_eq_zero_of_conj_eq_neg {P A : Matrix n n ℝ}
    (hP : IsUnit P.det) (h : P * A * P⁻¹ = -A) {k : ℕ} (hk : Odd k) : (A ^ k).trace = 0 := by
  refine trace_eq_zero_of_conj_eq_neg hP ?_; rw [conj_pow_eq hP k, h, hk.neg_pow]
end MatrixTraceConjugation

section ClassesHSHamiltonian
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Class $\mathcal{H}$ with invertible witness `P`: `P * f'(y) * P⁻¹ = -f'(y)ᵀ` for all `y`. -/
def IsInClassHWith (P : Matrix n n ℝ) (f : (n → ℝ) → (n → ℝ)) : Prop :=
  IsUnit P.det ∧ Differentiable ℝ f ∧ ∀ y, P * jacobianMatrix f y * P⁻¹ = -(jacobianMatrix f y)ᵀ

lemma isInClassHWith_def (P : Matrix n n ℝ) (f : (n → ℝ) → (n → ℝ)) :
    IsInClassHWith P f = (IsUnit P.det ∧ Differentiable ℝ f ∧
      ∀ y, P * jacobianMatrix f y * P⁻¹ = -(jacobianMatrix f y)ᵀ) := rfl

@[simp, grind =] lemma isInClassHWith_iff {P : Matrix n n ℝ} {f : (n → ℝ) → (n → ℝ)} :
    IsInClassHWith P f ↔ IsUnit P.det ∧ Differentiable ℝ f ∧
      ∀ y, P * jacobianMatrix f y * P⁻¹ = -(jacobianMatrix f y)ᵀ := Iff.rfl

/-- A vector field `f` belongs to class $\mathcal{H}$ if `IsInClassHWith P f` holds for some `P`. -/
def IsInClassH (f : (n → ℝ) → (n → ℝ)) : Prop := ∃ P : Matrix n n ℝ, IsInClassHWith P f

lemma isInClassH_def (f : (n → ℝ) → (n → ℝ)) : IsInClassH f = ∃ P, IsInClassHWith P f := rfl

@[simp, grind =] lemma isInClassH_iff {f : (n → ℝ) → (n → ℝ)} :
    IsInClassH f ↔ ∃ P, IsInClassHWith P f := Iff.rfl

/-- Class $\mathcal{S}$ with invertible witness `P`: `P * f'(y) * P⁻¹ = -f'(y)` for all `y`. -/
def IsInClassSWith (P : Matrix n n ℝ) (f : (n → ℝ) → (n → ℝ)) : Prop :=
  IsUnit P.det ∧ Differentiable ℝ f ∧ ∀ y, P * jacobianMatrix f y * P⁻¹ = -jacobianMatrix f y

lemma isInClassSWith_def (P : Matrix n n ℝ) (f : (n → ℝ) → (n → ℝ)) :
    IsInClassSWith P f = (IsUnit P.det ∧ Differentiable ℝ f ∧
      ∀ y, P * jacobianMatrix f y * P⁻¹ = -jacobianMatrix f y) := rfl

@[simp, grind =] lemma isInClassSWith_iff {P : Matrix n n ℝ} {f : (n → ℝ) → (n → ℝ)} :
    IsInClassSWith P f ↔ IsUnit P.det ∧ Differentiable ℝ f ∧
      ∀ y, P * jacobianMatrix f y * P⁻¹ = -jacobianMatrix f y := Iff.rfl

/-- A vector field `f` belongs to class $\mathcal{S}$ if `IsInClassSWith P f` holds for some `P`. -/
def IsInClassS (f : (n → ℝ) → (n → ℝ)) : Prop := ∃ P : Matrix n n ℝ, IsInClassSWith P f

lemma isInClassS_def (f : (n → ℝ) → (n → ℝ)) : IsInClassS f = ∃ P, IsInClassSWith P f := rfl

@[simp, grind =] lemma isInClassS_iff {f : (n → ℝ) → (n → ℝ)} :
    IsInClassS f ↔ ∃ P, IsInClassSWith P f := Iff.rfl

/-- Hamiltonian vector field `f y = J⁻¹ *ᵥ gradH y` with invertible skew-symmetric `J`. -/
def IsHamiltonianVectorFieldWith (J : Matrix n n ℝ) (f : (n → ℝ) → (n → ℝ)) : Prop :=
  IsUnit J.det ∧ Jᵀ = -J ∧ ∃ gradH : (n → ℝ) → (n → ℝ), Differentiable ℝ gradH ∧
    (∀ y, (jacobianMatrix gradH y)ᵀ = jacobianMatrix gradH y) ∧ ∀ y, f y = J⁻¹ *ᵥ gradH y

lemma isHamiltonianVectorFieldWith_def (J : Matrix n n ℝ) (f : (n → ℝ) → (n → ℝ)) :
    IsHamiltonianVectorFieldWith J f = (IsUnit J.det ∧ Jᵀ = -J ∧
      ∃ gradH : (n → ℝ) → (n → ℝ), Differentiable ℝ gradH ∧
        (∀ y, (jacobianMatrix gradH y)ᵀ = jacobianMatrix gradH y) ∧
        ∀ y, f y = J⁻¹ *ᵥ gradH y) := rfl

@[simp, grind =] lemma isHamiltonianVectorFieldWith_iff {J : Matrix n n ℝ}
    {f : (n → ℝ) → (n → ℝ)} : IsHamiltonianVectorFieldWith J f ↔ IsUnit J.det ∧ Jᵀ = -J ∧
      ∃ gradH : (n → ℝ) → (n → ℝ), Differentiable ℝ gradH ∧
        (∀ y, (jacobianMatrix gradH y)ᵀ = jacobianMatrix gradH y) ∧
        ∀ y, f y = J⁻¹ *ᵥ gradH y := Iff.rfl

/-- A vector field `f` is Hamiltonian if `IsHamiltonianVectorFieldWith J f` holds for some `J`. -/
def IsHamiltonianVectorField (f : (n → ℝ) → (n → ℝ)) : Prop :=
  ∃ J : Matrix n n ℝ, IsHamiltonianVectorFieldWith J f

lemma isHamiltonianVectorField_def (f : (n → ℝ) → (n → ℝ)) :
    IsHamiltonianVectorField f = ∃ J, IsHamiltonianVectorFieldWith J f := rfl

@[simp, grind =] lemma isHamiltonianVectorField_iff {f : (n → ℝ) → (n → ℝ)} :
    IsHamiltonianVectorField f ↔ ∃ J, IsHamiltonianVectorFieldWith J f := Iff.rfl

/-- Linear-part extraction for `IsInClassHWith`: if `f y = K *ᵥ y + g y`, `P * K * P⁻¹ = -Kᵀ`. -/
theorem linear_part_eq_neg_transpose_of_isInClassHWith {P K : Matrix n n ℝ}
    {f g : (n → ℝ) → (n → ℝ)} (hf : IsInClassHWith P f) (hg : IsInClassHWith P g)
    (hsplit : ∀ y : n → ℝ, f y = K *ᵥ y + g y) : P * K * P⁻¹ = -Kᵀ := by
  have hjac : jacobianMatrix f 0 = K + jacobianMatrix g 0 := by
    rw [funext hsplit, jacobianMatrix_add (differentiableAt_mulVec K 0) (hg.2.1 0),
      jacobianMatrix_mulVec_map]
  rw [eq_sub_of_add_eq hjac.symm, Matrix.mul_sub, Matrix.sub_mul, hf.2.2 0, hg.2.2 0,
    Matrix.transpose_sub]; abel

/-- Linear-part extraction for `IsInClassSWith`: if `f y = K *ᵥ y + g y`, `P * K * P⁻¹ = -K`. -/
theorem linear_part_eq_neg_of_isInClassSWith {P K : Matrix n n ℝ}
    {f g : (n → ℝ) → (n → ℝ)} (hf : IsInClassSWith P f) (hg : IsInClassSWith P g)
    (hsplit : ∀ y : n → ℝ, f y = K *ᵥ y + g y) : P * K * P⁻¹ = -K := by
  have hjac : jacobianMatrix f 0 = K + jacobianMatrix g 0 := by
    rw [funext hsplit, jacobianMatrix_add (differentiableAt_mulVec K 0) (hg.2.1 0),
      jacobianMatrix_mulVec_map]
  rw [eq_sub_of_add_eq hjac.symm, Matrix.mul_sub, Matrix.sub_mul, hf.2.2 0, hg.2.2 0]; abel

/-- Every vector field in class $\mathcal{H}$ with witness `P` is divergence-free. -/
theorem IsInClassHWith.isDivergenceFree {P : Matrix n n ℝ} {f : (n → ℝ) → (n → ℝ)}
    (hf : IsInClassHWith P f) : IsDivergenceFree f :=
  ⟨hf.2.1, fun y ↦ trace_eq_zero_of_conj_eq_neg_transpose hf.1 (hf.2.2 y)⟩

/-- Every vector field in class $\mathcal{H}$ is divergence-free. -/
theorem IsInClassH.isDivergenceFree {f : (n → ℝ) → (n → ℝ)} (hf : IsInClassH f) :
    IsDivergenceFree f := let ⟨_, hP⟩ := hf; hP.isDivergenceFree

/-- Every vector field in class $\mathcal{S}$ with witness `P` is divergence-free. -/
theorem IsInClassSWith.isDivergenceFree {P : Matrix n n ℝ} {f : (n → ℝ) → (n → ℝ)}
    (hf : IsInClassSWith P f) : IsDivergenceFree f :=
  ⟨hf.2.1, fun y ↦ trace_eq_zero_of_conj_eq_neg hf.1 (hf.2.2 y)⟩

/-- Every vector field in class $\mathcal{S}$ is divergence-free. -/
theorem IsInClassS.isDivergenceFree {f : (n → ℝ) → (n → ℝ)} (hf : IsInClassS f) :
    IsDivergenceFree f := let ⟨_, hP⟩ := hf; hP.isDivergenceFree

/-- Every Hamiltonian vector field with structure matrix `J` lies in `IsInClassHWith J`. -/
theorem IsHamiltonianVectorFieldWith.isInClassHWith {J : Matrix n n ℝ} {f : (n → ℝ) → (n → ℝ)}
    (hf : IsHamiltonianVectorFieldWith J f) : IsInClassHWith J f := by
  obtain ⟨hJunit, hJskew, gradH, hdiff, hsymm, hfeq⟩ := hf
  have hf_comp : f = (fun z : n → ℝ ↦ J⁻¹ *ᵥ z) ∘ gradH := funext hfeq
  have hinvT : (J⁻¹)ᵀ = -J⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hJskew]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv _ hJunit]
  refine ⟨hJunit, hf_comp ▸ (differentiable_mulVec J⁻¹).comp hdiff, fun y ↦ ?_⟩
  have hjac : jacobianMatrix f y = J⁻¹ * jacobianMatrix gradH y := by
    rw [hf_comp, jacobianMatrix_comp (differentiableAt_mulVec J⁻¹ (gradH y)) (hdiff y),
      jacobianMatrix_mulVec_map]
  rw [hjac, Matrix.transpose_mul, hsymm y, hinvT, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hJunit, Matrix.one_mul]

/-- Every Hamiltonian vector field lies in class $\mathcal{H}$. -/
theorem IsHamiltonianVectorField.isInClassH {f : (n → ℝ) → (n → ℝ)}
    (hf : IsHamiltonianVectorField f) : IsInClassH f := let ⟨J, hJ⟩ := hf; ⟨J, hJ.isInClassHWith⟩
end ClassesHSHamiltonian

/-! ### Partitioned Vector Fields and Recursive Classes -/

section PartitionedAlgebraic
variable {m n : Type*}
/-- Block-triangular partitioned vector field `y ↦ (u(y₁), v(y₁, y₂))` on `m ⊕ n → ℝ`. -/
def partitionedVectorField (u : (m → ℝ) → (m → ℝ)) (v : (m → ℝ) → (n → ℝ) → (n → ℝ))
    (y : m ⊕ n → ℝ) : m ⊕ n → ℝ := Sum.elim (u (y ∘ Sum.inl)) (v (y ∘ Sum.inl) (y ∘ Sum.inr))

lemma partitionedVectorField_def (u : (m → ℝ) → (m → ℝ)) (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) :
    partitionedVectorField u v =
      fun y ↦ Sum.elim (u (y ∘ Sum.inl)) (v (y ∘ Sum.inl) (y ∘ Sum.inr)) := rfl

@[simp, grind =] lemma partitionedVectorField_inl (u : (m → ℝ) → (m → ℝ))
    (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) (y : m ⊕ n → ℝ) (i : m) :
    partitionedVectorField u v y (Sum.inl i) = u (y ∘ Sum.inl) i := rfl

@[simp, grind =] lemma partitionedVectorField_inr (u : (m → ℝ) → (m → ℝ))
    (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) (y : m ⊕ n → ℝ) (j : n) :
    partitionedVectorField u v y (Sum.inr j) = v (y ∘ Sum.inl) (y ∘ Sum.inr) j := rfl

private def sumInlProj : (m ⊕ n → ℝ) →L[ℝ] (m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inl i)

private def sumInrProj : (m ⊕ n → ℝ) →L[ℝ] (n → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inr j)

private def sumInlIncl : (m → ℝ) →L[ℝ] (m ⊕ n → ℝ) :=
  ContinuousLinearMap.pi fun k ↦
    match k with | Sum.inl i => ContinuousLinearMap.proj (R := ℝ) i | Sum.inr _ => 0

private def sumInrIncl : (n → ℝ) →L[ℝ] (m ⊕ n → ℝ) :=
  ContinuousLinearMap.pi fun k ↦
    match k with | Sum.inl _ => 0 | Sum.inr j => ContinuousLinearMap.proj (R := ℝ) j

@[simp] private lemma comp_inl_add_incl (y₁ : m → ℝ) (y₂ : n → ℝ) :
    (sumInlIncl y₁ + sumInrIncl y₂) ∘ Sum.inl = y₁ := by ext i; simp [sumInlIncl, sumInrIncl]

@[simp] private lemma comp_inr_add_incl (y₁ : m → ℝ) (y₂ : n → ℝ) :
    (sumInlIncl y₁ + sumInrIncl y₂) ∘ Sum.inr = y₂ := by ext i; simp [sumInlIncl, sumInrIncl]

private lemma add_incl_eq_elim (y₁ : m → ℝ) (y₂ : n → ℝ) :
    sumInlIncl y₁ + sumInrIncl y₂ = Sum.elim y₁ y₂ := by
  ext k; cases k <;> simp [sumInlIncl, sumInrIncl]

private lemma sumInlIncl_single [DecidableEq m] [DecidableEq n] (j : m) :
    sumInlIncl (n := n) (Pi.single j (1 : ℝ)) = Pi.single (Sum.inl j) 1 := by
  ext k; cases k <;> simp [sumInlIncl, Pi.single_apply]

private lemma sumInrIncl_single [DecidableEq m] [DecidableEq n] (j : n) :
    sumInrIncl (m := m) (Pi.single j (1 : ℝ)) = Pi.single (Sum.inr j) 1 := by
  ext k; cases k <;> simp [sumInrIncl, Pi.single_apply]

private lemma partitionedVectorField_eq_decomp (u : (m → ℝ) → (m → ℝ))
    (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) : partitionedVectorField u v =
      fun z ↦ sumInlIncl (u (sumInlProj z)) + sumInrIncl (v (sumInlProj z) (sumInrProj z)) := by
  ext z k; cases k <;> simp [sumInlIncl, sumInrIncl, Function.comp_def, sumInlProj, sumInrProj]
end PartitionedAlgebraic

section PartitionedCalculus
variable {m n : Type*} [Finite m] [Finite n]
private lemma differentiableAt_second_slice {v : (m → ℝ) → (n → ℝ) → (n → ℝ)} {y₁ : m → ℝ}
    {y₂ : n → ℝ} (hv : DifferentiableAt ℝ (fun z : m ⊕ n → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr))
      (Sum.elim y₁ y₂)) : DifferentiableAt ℝ (v y₁) y₂ := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  have hslice : v y₁ = (fun z : m ⊕ n → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)) ∘
      (fun z₂ ↦ sumInlIncl y₁ + sumInrIncl z₂) := by ext z₂ j; simp [Function.comp_apply]
  rw [hslice]; exact DifferentiableAt.comp y₂ ((add_incl_eq_elim y₁ y₂).symm ▸ hv)
    ((differentiableAt_const (sumInlIncl y₁)).add (sumInrIncl (m := m).differentiableAt))

/-- Differentiability of a partitioned vector field from differentiability of its two blocks. -/
theorem differentiableAt_partitionedVectorField {u : (m → ℝ) → (m → ℝ)}
    {v : (m → ℝ) → (n → ℝ) → (n → ℝ)} {y : m ⊕ n → ℝ}
    (hu : DifferentiableAt ℝ u (y ∘ Sum.inl))
    (hv : DifferentiableAt ℝ (fun z : m ⊕ n → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)) y) :
    DifferentiableAt ℝ (partitionedVectorField u v) y := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  rw [partitionedVectorField_eq_decomp]
  exact ((sumInlIncl (n := n).differentiableAt).comp y
    (hu.comp y (sumInlProj (m := m) (n := n).differentiableAt))).add
    ((sumInrIncl (m := m).differentiableAt).comp y hv)

/-- Global differentiability of a partitioned vector field from differentiability of its blocks. -/
theorem differentiable_partitionedVectorField {u : (m → ℝ) → (m → ℝ)}
    {v : (m → ℝ) → (n → ℝ) → (n → ℝ)} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ (fun z : m ⊕ n → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr))) :
    Differentiable ℝ (partitionedVectorField u v) :=
  fun y ↦ differentiableAt_partitionedVectorField (hu (y ∘ Sum.inl)) (hv y)
end PartitionedCalculus

section PartialJacobians
/-- Partial Jacobian matrix $\partial_{y_1} v(y_1, y_2)$ with respect to `y₁`. -/
noncomputable def partialJacobian1 {m n : Type*} [Fintype m] [DecidableEq m]
    (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) (y₁ : m → ℝ) (y₂ : n → ℝ) : Matrix n m ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun z₁ ↦ v z₁ y₂) y₁).toLinearMap

lemma partialJacobian1_def {m n : Type*} [Fintype m] [DecidableEq m]
    (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) (y₁ : m → ℝ) (y₂ : n → ℝ) :
    partialJacobian1 v y₁ y₂ =
      LinearMap.toMatrix' (fderiv ℝ (fun z₁ ↦ v z₁ y₂) y₁).toLinearMap := rfl

section SecondBlockOnly
variable {m n : Type*} [Fintype n] [DecidableEq n]
/-- Partial Jacobian matrix $\partial_{y_2} v(y_1, y_2)$ with respect to `y₂`. -/
noncomputable def partialJacobian2 (v : (m → ℝ) → (n → ℝ) → (n → ℝ))
    (y₁ : m → ℝ) (y₂ : n → ℝ) : Matrix n n ℝ := jacobianMatrix (v y₁) y₂

lemma partialJacobian2_def (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) (y₁ : m → ℝ) (y₂ : n → ℝ) :
    partialJacobian2 v y₁ y₂ = jacobianMatrix (v y₁) y₂ := rfl

/-- Adding a linear term `K *ᵥ y₂` to `v y₁ y₂` shifts `partialJacobian2` by `K`. -/
theorem partialJacobian2_add_mulVec {v : (m → ℝ) → (n → ℝ) → (n → ℝ)} {y₁ : m → ℝ} {y₂ : n → ℝ}
    (K : Matrix n n ℝ) (hv : DifferentiableAt ℝ (v y₁) y₂) :
    partialJacobian2 (fun z₁ z₂ ↦ K *ᵥ z₂ + v z₁ z₂) y₁ y₂ = K + partialJacobian2 v y₁ y₂ := by
  rw [partialJacobian2_def, partialJacobian2_def,
    jacobianMatrix_add (differentiableAt_mulVec K y₂) hv, jacobianMatrix_mulVec_map]

/-- Second-component class $\mathcal{H}$ with witness `P` for `v(y₁, y₂)`. -/
def HasSecondComponentInHWith (P : Matrix n n ℝ) (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) : Prop :=
  IsUnit P.det ∧ Differentiable ℝ (fun z : m ⊕ n → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)) ∧
    ∀ y₁ y₂, P * partialJacobian2 v y₁ y₂ * P⁻¹ = -(partialJacobian2 v y₁ y₂)ᵀ

lemma hasSecondComponentInHWith_def (P : Matrix n n ℝ) (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) :
    HasSecondComponentInHWith P v = (IsUnit P.det ∧
      Differentiable ℝ (fun z : m ⊕ n → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)) ∧
      ∀ y₁ y₂, P * partialJacobian2 v y₁ y₂ * P⁻¹ = -(partialJacobian2 v y₁ y₂)ᵀ) := rfl

@[simp, grind =] lemma hasSecondComponentInHWith_iff {P : Matrix n n ℝ}
    {v : (m → ℝ) → (n → ℝ) → (n → ℝ)} : HasSecondComponentInHWith P v ↔ IsUnit P.det ∧
      Differentiable ℝ (fun z : m ⊕ n → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)) ∧
      ∀ y₁ y₂, P * partialJacobian2 v y₁ y₂ * P⁻¹ = -(partialJacobian2 v y₁ y₂)ᵀ := Iff.rfl

/-- `v(y₁, y₂)` has its second component in class $\mathcal{H}$ for some witness `P`. -/
def HasSecondComponentInH (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) : Prop :=
  ∃ P : Matrix n n ℝ, HasSecondComponentInHWith P v

lemma hasSecondComponentInH_def (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) :
    HasSecondComponentInH v = ∃ P, HasSecondComponentInHWith P v := rfl

@[simp, grind =] lemma hasSecondComponentInH_iff {v : (m → ℝ) → (n → ℝ) → (n → ℝ)} :
    HasSecondComponentInH v ↔ ∃ P, HasSecondComponentInHWith P v := Iff.rfl

/-- Second-component class $\mathcal{S}$ with witness `P` for `v(y₁, y₂)`. -/
def HasSecondComponentInSWith (P : Matrix n n ℝ) (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) : Prop :=
  IsUnit P.det ∧ Differentiable ℝ (fun z : m ⊕ n → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)) ∧
    ∀ y₁ y₂, P * partialJacobian2 v y₁ y₂ * P⁻¹ = -partialJacobian2 v y₁ y₂

lemma hasSecondComponentInSWith_def (P : Matrix n n ℝ) (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) :
    HasSecondComponentInSWith P v = (IsUnit P.det ∧
      Differentiable ℝ (fun z : m ⊕ n → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)) ∧
      ∀ y₁ y₂, P * partialJacobian2 v y₁ y₂ * P⁻¹ = -partialJacobian2 v y₁ y₂) := rfl

@[simp, grind =] lemma hasSecondComponentInSWith_iff {P : Matrix n n ℝ}
    {v : (m → ℝ) → (n → ℝ) → (n → ℝ)} : HasSecondComponentInSWith P v ↔ IsUnit P.det ∧
      Differentiable ℝ (fun z : m ⊕ n → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)) ∧
      ∀ y₁ y₂, P * partialJacobian2 v y₁ y₂ * P⁻¹ = -partialJacobian2 v y₁ y₂ := Iff.rfl

/-- `v(y₁, y₂)` has its second component in class $\mathcal{S}$ for some witness `P`. -/
def HasSecondComponentInS (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) : Prop :=
  ∃ P : Matrix n n ℝ, HasSecondComponentInSWith P v

lemma hasSecondComponentInS_def (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) :
    HasSecondComponentInS v = ∃ P, HasSecondComponentInSWith P v := rfl

@[simp, grind =] lemma hasSecondComponentInS_iff {v : (m → ℝ) → (n → ℝ) → (n → ℝ)} :
    HasSecondComponentInS v ↔ ∃ P, HasSecondComponentInSWith P v := Iff.rfl

/-- Second-component $\mathcal{F}^{(2)}$ coupling with witness `P` for `v(y₁, y₂)`. -/
def HasSecondComponentInF2With (P : Matrix n n ℝ) (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) : Prop :=
  HasSecondComponentInHWith P v ∨ HasSecondComponentInSWith P v

lemma hasSecondComponentInF2With_def (P : Matrix n n ℝ) (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) :
    HasSecondComponentInF2With P v =
      (HasSecondComponentInHWith P v ∨ HasSecondComponentInSWith P v) := rfl

@[simp, grind =] lemma hasSecondComponentInF2With_iff {P : Matrix n n ℝ}
    {v : (m → ℝ) → (n → ℝ) → (n → ℝ)} : HasSecondComponentInF2With P v ↔
      HasSecondComponentInHWith P v ∨ HasSecondComponentInSWith P v := Iff.rfl

/-- `v(y₁, y₂)` satisfies the $\mathcal{F}^{(2)}$ coupling condition for some witness `P`. -/
def HasSecondComponentInF2 (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) : Prop :=
  ∃ P : Matrix n n ℝ, HasSecondComponentInF2With P v

lemma hasSecondComponentInF2_def (v : (m → ℝ) → (n → ℝ) → (n → ℝ)) :
    HasSecondComponentInF2 v = ∃ P, HasSecondComponentInF2With P v := rfl

@[simp, grind =] lemma hasSecondComponentInF2_iff {v : (m → ℝ) → (n → ℝ) → (n → ℝ)} :
    HasSecondComponentInF2 v ↔ HasSecondComponentInH v ∨ HasSecondComponentInS v := by
  simp only [HasSecondComponentInF2, HasSecondComponentInF2With, HasSecondComponentInH,
    HasSecondComponentInS, exists_or]

/-- Linear-part extraction for `HasSecondComponentInHWith`: `P * K * P⁻¹ = -Kᵀ`. -/
theorem linear_part_eq_neg_transpose_of_hasSecondComponentInHWith [Finite m] {P K : Matrix n n ℝ}
    {v g₂ : (m → ℝ) → (n → ℝ) → (n → ℝ)}
    (hv : HasSecondComponentInHWith P v) (hg : HasSecondComponentInHWith P g₂)
    (hsplit : ∀ y₁ y₂, v y₁ y₂ = K *ᵥ y₂ + g₂ y₁ y₂) : P * K * P⁻¹ = -Kᵀ := by
  have hjac : partialJacobian2 v 0 0 = K + partialJacobian2 g₂ 0 0 := by
    rw [funext₂ hsplit,
      partialJacobian2_add_mulVec K (differentiableAt_second_slice (hg.2.1 (Sum.elim 0 0)))]
  rw [eq_sub_of_add_eq hjac.symm, Matrix.mul_sub, Matrix.sub_mul, hv.2.2 0 0, hg.2.2 0 0,
    Matrix.transpose_sub]; abel

/-- Linear-part extraction for `HasSecondComponentInSWith`: `P * K * P⁻¹ = -K`. -/
theorem linear_part_eq_neg_of_hasSecondComponentInSWith [Finite m] {P K : Matrix n n ℝ}
    {v g₂ : (m → ℝ) → (n → ℝ) → (n → ℝ)}
    (hv : HasSecondComponentInSWith P v) (hg : HasSecondComponentInSWith P g₂)
    (hsplit : ∀ y₁ y₂, v y₁ y₂ = K *ᵥ y₂ + g₂ y₁ y₂) : P * K * P⁻¹ = -K := by
  have hjac : partialJacobian2 v 0 0 = K + partialJacobian2 g₂ 0 0 := by
    rw [funext₂ hsplit,
      partialJacobian2_add_mulVec K (differentiableAt_second_slice (hg.2.1 (Sum.elim 0 0)))]
  rw [eq_sub_of_add_eq hjac.symm, Matrix.mul_sub, Matrix.sub_mul, hv.2.2 0 0, hg.2.2 0 0]; abel
end SecondBlockOnly

section PartitionedBlockJacobian
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
/-- Lower block-triangular Jacobian formula for a partitioned vector field on `m ⊕ n → ℝ`. -/
theorem jacobianMatrix_partitionedVectorField_eq_fromBlocks {u : (m → ℝ) → (m → ℝ)}
    {v : (m → ℝ) → (n → ℝ) → (n → ℝ)} {y : m ⊕ n → ℝ}
    (hu : DifferentiableAt ℝ u (y ∘ Sum.inl))
    (hv : DifferentiableAt ℝ (fun z : m ⊕ n → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)) y) :
    jacobianMatrix (partitionedVectorField u v) y =
      Matrix.fromBlocks (jacobianMatrix u (y ∘ Sum.inl)) 0
        (partialJacobian1 v (y ∘ Sum.inl) (y ∘ Sum.inr))
        (partialJacobian2 v (y ∘ Sum.inl) (y ∘ Sum.inr)) := by
  let fv : (m ⊕ n → ℝ) → (n → ℝ) := fun z ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)
  have hL : HasFDerivAt (partitionedVectorField u v)
      (sumInlIncl.comp ((fderiv ℝ u (y ∘ Sum.inl)).comp sumInlProj) +
        sumInrIncl.comp (fderiv ℝ fv y)) y := by
    rw [partitionedVectorField_eq_decomp]
    exact ((sumInlIncl (n := n).hasFDerivAt).comp y
      (hu.hasFDerivAt.comp y (sumInlProj (m := m) (n := n).hasFDerivAt))).add
      ((sumInrIncl (m := m).hasFDerivAt).comp y hv.hasFDerivAt)
  have hfv_base : HasFDerivAt fv (fderiv ℝ fv y)
      (sumInlIncl (y ∘ Sum.inl) + sumInrIncl (y ∘ Sum.inr)) :=
    ((add_incl_eq_elim _ _).trans (Sum.elim_comp_inl_inr y)).symm ▸ hv.hasFDerivAt
  have hfv1 : HasFDerivAt (fun z₁ ↦ v z₁ (y ∘ Sum.inr)) ((fderiv ℝ fv y).comp sumInlIncl)
      (y ∘ Sum.inl) := by
    have hfn : (fun z₁ ↦ v z₁ (y ∘ Sum.inr)) =
        fv ∘ (fun z₁ ↦ sumInlIncl z₁ + sumInrIncl (y ∘ Sum.inr)) := by ext z₁ i; simp [fv]
    rw [hfn]; refine hfv_base.comp (y ∘ Sum.inl) ?_
    simpa using (sumInlIncl (n := n).hasFDerivAt (x := y ∘ Sum.inl)).add
      (hasFDerivAt_const (sumInrIncl (y ∘ Sum.inr)) (y ∘ Sum.inl))
  have hfv2 : HasFDerivAt (v (y ∘ Sum.inl)) ((fderiv ℝ fv y).comp sumInrIncl) (y ∘ Sum.inr) := by
    have hfn : v (y ∘ Sum.inl) = fv ∘ (fun z₂ ↦ sumInlIncl (y ∘ Sum.inl) + sumInrIncl z₂) := by
      ext z₂ i; simp [fv]
    rw [hfn]; refine hfv_base.comp (y ∘ Sum.inr) ?_
    simpa using (hasFDerivAt_const (sumInlIncl (y ∘ Sum.inl)) (y ∘ Sum.inr)).add
      (sumInrIncl (m := m).hasFDerivAt (x := y ∘ Sum.inr))
  ext p q; rw [jacobianMatrix_of_hasFDerivAt hL, LinearMap.toMatrix'_apply]
  rcases p with i | i <;> rcases q with j | j
  · have hproj : sumInlProj (Pi.single (Sum.inl j : m ⊕ n) (1 : ℝ)) = Pi.single j 1 := by
      ext a; simp [sumInlProj, Pi.single_apply]
    simp [Matrix.fromBlocks_apply₁₁, jacobianMatrix_apply, sumInlIncl, sumInrIncl, hproj]
  · have hproj : sumInlProj (Pi.single (Sum.inr j : m ⊕ n) (1 : ℝ)) = (0 : m → ℝ) := by
      ext a; simp [sumInlProj]
    simp [Matrix.fromBlocks_apply₁₂, sumInlIncl, sumInrIncl, hproj]
  · simp only [Matrix.fromBlocks_apply₂₁, partialJacobian1_def, hfv1.fderiv,
      LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, add_apply,
      ContinuousLinearMap.comp_apply, Pi.add_apply, sumInlIncl_single]
    simp [sumInlIncl, sumInrIncl]
  · simp only [Matrix.fromBlocks_apply₂₂, partialJacobian2_def,
      jacobianMatrix_of_hasFDerivAt hfv2, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
      add_apply, ContinuousLinearMap.comp_apply, Pi.add_apply, sumInrIncl_single]
    simp [sumInlIncl, sumInrIncl]
end PartitionedBlockJacobian
end PartialJacobians

section RecursiveClasses
universe u
/-- Bader–McLaren–Quispel–Webb recursive class $\mathcal{F}^{(\infty)}$. -/
inductive IsInClassFInfty :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ((ι → ℝ) → (ι → ℝ)) → Prop
  | of_classH {ι : Type u} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → (ι → ℝ)}
      (hf : IsInClassH f) : IsInClassFInfty f
  | of_partitioned {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      {u : (m → ℝ) → (m → ℝ)} {v : (m → ℝ) → (n → ℝ) → (n → ℝ)}
      (hu : IsInClassFInfty u) (hv : HasSecondComponentInH v) :
      IsInClassFInfty (partitionedVectorField u v)

/-- Bader–McLaren–Quispel–Webb recursive class $\mathcal{F}^{(2)}$. -/
inductive IsInClassF2 :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ((ι → ℝ) → (ι → ℝ)) → Prop
  | of_classH {ι : Type u} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → (ι → ℝ)}
      (hf : IsInClassH f) : IsInClassF2 f
  | of_classS {ι : Type u} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → (ι → ℝ)}
      (hf : IsInClassS f) : IsInClassF2 f
  | of_partitioned {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      {u : (m → ℝ) → (m → ℝ)} {v : (m → ℝ) → (n → ℝ) → (n → ℝ)}
      (hu : IsInClassF2 u) (hv : HasSecondComponentInF2 v) :
      IsInClassF2 (partitionedVectorField u v)

/-- Class $\mathcal{H}$ embeds into $\mathcal{F}^{(\infty)}$. -/
theorem IsInClassH.isInClassFInfty {ι : Type u} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : IsInClassH f) : IsInClassFInfty f := .of_classH hf

/-- Class $\mathcal{F}^{(\infty)}$ embeds into $\mathcal{F}^{(2)}$. -/
theorem IsInClassFInfty.isInClassF2 {ι : Type u} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : IsInClassFInfty f) : IsInClassF2 f := by
  induction hf with
  | of_classH h => exact .of_classH h
  | of_partitioned _ hv ih => exact .of_partitioned ih (hasSecondComponentInF2_iff.mpr (Or.inl hv))

/-- Class $\mathcal{S}$ embeds into $\mathcal{F}^{(2)}$. -/
theorem IsInClassS.isInClassF2 {ι : Type u} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : IsInClassS f) : IsInClassF2 f := .of_classS hf

private lemma trace_fromBlocks {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Every vector field in $\mathcal{F}^{(2)}$ is divergence-free. -/
theorem IsInClassF2.isDivergenceFree {ι : Type u} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : IsInClassF2 f) : IsDivergenceFree f := by
  induction hf with
  | of_classH h => exact h.isDivergenceFree
  | of_classS h => exact h.isDivergenceFree
  | of_partitioned _ hv ih =>
    rcases hasSecondComponentInF2_iff.mp hv with ⟨P, hP⟩ | ⟨P, hP⟩ <;>
      refine ⟨differentiable_partitionedVectorField ih.1 hP.2.1, fun y ↦ ?_⟩ <;>
      rw [jacobianMatrix_partitionedVectorField_eq_fromBlocks (ih.1 (y ∘ Sum.inl)) (hP.2.1 y),
        trace_fromBlocks, ih.2 (y ∘ Sum.inl)]
    · rw [trace_eq_zero_of_conj_eq_neg_transpose hP.1 (hP.2.2 _ _), add_zero]
    · rw [trace_eq_zero_of_conj_eq_neg hP.1 (hP.2.2 _ _), add_zero]

/-- Every vector field in $\mathcal{F}^{(\infty)}$ is divergence-free. -/
theorem IsInClassFInfty.isDivergenceFree {ι : Type u} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} (hf : IsInClassFInfty f) : IsDivergenceFree f :=
  hf.isInClassF2.isDivergenceFree
end RecursiveClasses

/-! ### Non-Vacuity and Strict Separation Witnesses -/

section SeparationWitnesses
/-- No vector field on an odd-dimensional coordinate space `n → ℝ` is Hamiltonian. -/
theorem not_isHamiltonianVectorField_of_odd_card {n : Type*} [Fintype n] [DecidableEq n]
    (hodd : Odd (Fintype.card n)) (f : (n → ℝ) → (n → ℝ)) : ¬ IsHamiltonianVectorField f := by
  rintro ⟨J, hJunit, hJskew, _⟩
  have hdet := (Matrix.det_transpose J).symm.trans (hJskew ▸ Matrix.det_neg J)
  rw [hodd.neg_one_pow, neg_one_mul] at hdet; exact (isUnit_iff_ne_zero.mp hJunit) (by linarith)

/-- Canonical $3 \times 3$ skew-symmetric rotation generator on `Fin 3 → ℝ`. -/
def threeDimRotationMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0

lemma threeDimRotationMatrix_def : threeDimRotationMatrix =
    Matrix.of fun i j ↦ match i.val, j.val with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0 := rfl

/-- `threeDimRotationMatrix` is skew-symmetric (`Aᵀ = -A`). -/
theorem transpose_threeDimRotationMatrix : threeDimRotationMatrixᵀ = -threeDimRotationMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [threeDimRotationMatrix_def]

/-- The 3D linear rotation vector field lies in class $\mathcal{H}$ (with `P = 1`). -/
theorem isInClassH_threeDimRotation :
    IsInClassH (fun y : Fin 3 → ℝ ↦ threeDimRotationMatrix *ᵥ y) :=
  ⟨1, by simp, differentiable_mulVec threeDimRotationMatrix,
    fun _ ↦ by simp [transpose_threeDimRotationMatrix]⟩

/-- The 3D linear rotation vector field is not Hamiltonian (odd dimension `3`). -/
theorem not_isHamiltonianVectorField_threeDimRotation :
    ¬ IsHamiltonianVectorField (fun y : Fin 3 → ℝ ↦ threeDimRotationMatrix *ᵥ y) :=
  not_isHamiltonianVectorField_of_odd_card (by decide) _

/-- The traceless $3 \times 3$ diagonal matrix $\mathrm{diag}(1, 2, -3)$ on `Fin 3 → ℝ`. -/
def diagOneTwoNegThreeMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i : Fin 3 ↦ match i.val with | 0 => 1 | 1 => 2 | _ => -3

lemma diagOneTwoNegThreeMatrix_def : diagOneTwoNegThreeMatrix =
    Matrix.diagonal fun i : Fin 3 ↦ match i.val with | 0 => 1 | 1 => 2 | _ => -3 := rfl

/-- The linear vector field `y ↦ diagOneTwoNegThreeMatrix *ᵥ y` is divergence-free. -/
theorem isDivergenceFree_diagOneTwoNegThree :
    IsDivergenceFree (fun y : Fin 3 → ℝ ↦ diagOneTwoNegThreeMatrix *ᵥ y) := by
  rw [isDivergenceFree_mulVec_iff, diagOneTwoNegThreeMatrix_def, Matrix.trace_diagonal,
    Fin.sum_univ_three]; norm_num

private lemma trace_cube_diagOneTwoNegThree : (diagOneTwoNegThreeMatrix ^ 3).trace = -18 := by
  rw [diagOneTwoNegThreeMatrix_def, Matrix.diagonal_pow, Matrix.trace_diagonal, Fin.sum_univ_three]
  norm_num

/-- `y ↦ diagOneTwoNegThreeMatrix *ᵥ y` is not in class $\mathcal{H}$ ($\mathrm{tr}(A^3) = -18$). -/
theorem not_isInClassH_diagOneTwoNegThree :
    ¬ IsInClassH (fun y : Fin 3 → ℝ ↦ diagOneTwoNegThreeMatrix *ᵥ y) := by
  rintro ⟨P, hPunit, _, hconj⟩
  have htr := trace_pow_odd_eq_zero_of_conj_eq_neg_transpose hPunit
    (by simpa using hconj 0) (by decide : Odd 3)
  rw [trace_cube_diagOneTwoNegThree] at htr; norm_num at htr

/-- `y ↦ diagOneTwoNegThreeMatrix *ᵥ y` is not in class $\mathcal{S}$ ($\mathrm{tr}(A^3) = -18$). -/
theorem not_isInClassS_diagOneTwoNegThree :
    ¬ IsInClassS (fun y : Fin 3 → ℝ ↦ diagOneTwoNegThreeMatrix *ᵥ y) := by
  rintro ⟨P, hPunit, _, hconj⟩
  have htr := trace_pow_odd_eq_zero_of_conj_eq_neg hPunit
    (by simpa using hconj 0) (by decide : Odd 3)
  rw [trace_cube_diagOneTwoNegThree] at htr; norm_num at htr

/-- Canonical 2D harmonic oscillator witness: `y ↦ J₂⁻¹ *ᵥ y` is Hamiltonian on `Fin 2 → ℝ`. -/
theorem exists_isHamiltonianVectorField_fin2 :
    ∃ f : (Fin 2 → ℝ) → (Fin 2 → ℝ), IsHamiltonianVectorField f := by
  let J : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i.val, j.val with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
  have hJdet : J.det = 1 := by rw [Matrix.det_fin_two]; norm_num [J]
  have hJskew : Jᵀ = -J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  exact ⟨fun y ↦ J⁻¹ *ᵥ y, J, hJdet ▸ isUnit_one, hJskew, id, differentiable_id,
    fun y ↦ by rw [jacobianMatrix_id, Matrix.transpose_one], fun _ ↦ rfl⟩

/-- Canonical 2D saddle witness: `y ↦ diag(1, -1) *ᵥ y` lies in class $\mathcal{S}$ on `Fin 2`. -/
theorem exists_isInClassS_fin2 : ∃ f : (Fin 2 → ℝ) → (Fin 2 → ℝ), IsInClassS f := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i.val = 0 then 1 else -1
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hPsq : P * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hPdet : P.det = -1 := by rw [Matrix.det_fin_two]; norm_num [P]
  refine ⟨fun y ↦ A *ᵥ y, P, by rw [hPdet]; exact isUnit_iff_ne_zero.mpr (by norm_num),
    differentiable_mulVec A, fun y ↦ ?_⟩
  rw [jacobianMatrix_mulVec_map, Matrix.inv_eq_right_inv hPsq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, P, Matrix.mul_apply, Fin.sum_univ_two]

/-- Strict separation and non-vacuity witnesses for the BMQW hierarchy on `Fin 2` and `Fin 3`. -/
theorem exists_vp_class_separation_witnesses :
    (∃ f : (Fin 2 → ℝ) → (Fin 2 → ℝ), IsHamiltonianVectorField f) ∧
      (∃ f : (Fin 2 → ℝ) → (Fin 2 → ℝ), IsInClassS f) ∧
      (∃ f : (Fin 3 → ℝ) → (Fin 3 → ℝ), IsInClassH f ∧ ¬ IsHamiltonianVectorField f) ∧
      (∃ f : (Fin 3 → ℝ) → (Fin 3 → ℝ),
        IsDivergenceFree f ∧ ¬ IsInClassH f ∧ ¬ IsInClassS f) :=
  ⟨exists_isHamiltonianVectorField_fin2, exists_isInClassS_fin2,
    ⟨fun y ↦ threeDimRotationMatrix *ᵥ y, isInClassH_threeDimRotation,
      not_isHamiltonianVectorField_threeDimRotation⟩,
    ⟨fun y ↦ diagOneTwoNegThreeMatrix *ᵥ y, isDivergenceFree_diagOneTwoNegThree,
      not_isInClassH_diagOneTwoNegThree, not_isInClassS_diagOneTwoNegThree⟩⟩
end SeparationWitnesses

end NumericalAnalysis
