module

public import PaperLib.NumericalAnalysis.TimeIntegration.RadauRungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK

/-!
# Lobatto IIIC Runge–Kutta Methods

Exact algebraic, order, invertibility, and stability properties of the canonical 2-stage
(second-order) and 3-stage (fourth-order) Lobatto IIIC implicit Runge–Kutta Butcher tableaus
(`ButcherTableau.lobattoIIICTwoTableau` and `ButcherTableau.lobattoIIICThreeTableau`), including
node consistency, stiff accuracy, determinant and explicit inverse formulas, sharp quadrature order
$B(2)$ / $B(4)$ and stage order $C(1)$ / $C(2)$, classical order 2 / 4, rank-one algebraic
stability, $A$-stability, and $L$-stability.

## Main declarations

- `ButcherTableau.lobattoIIICTwoTableau`: 2-stage, 2nd-order Lobatto IIIC Butcher tableau with
  nodes `![0, 1]`, weights `![1 / 2, 1 / 2]`, and invertible coefficient matrix.
- `ButcherTableau.lobattoIIICTwoTableau_det`,
  `ButcherTableau.isUnit_lobattoIIICTwoTableau_matrix`,
  `ButcherTableau.inv_lobattoIIICTwoTableau_matrix`,
  `ButcherTableau.lobattoIIICTwoTableau_isNodeConsistent`,
  `ButcherTableau.lobattoIIICTwoTableau_isStifflyAccurate`,
  `ButcherTableau.lobattoIIICTwoTableau_hasQuadratureOrder_two`,
  `ButcherTableau.not_lobattoIIICTwoTableau_hasQuadratureOrder_three`,
  `ButcherTableau.lobattoIIICTwoTableau_hasStageOrder_one`,
  `ButcherTableau.not_lobattoIIICTwoTableau_hasStageOrder_two`,
  `ButcherTableau.lobattoIIICTwoTableau_isOrderTwo`,
  `ButcherTableau.not_lobattoIIICTwoTableau_isOrderThree`,
  `ButcherTableau.lobattoIIICTwoTableau_burrageButcher_quad`,
  `ButcherTableau.lobattoIIICTwoTableau_isAlgebraicallyStable`,
  `ButcherTableau.lobattoIIICTwoTableau_stabilityFunction`,
  `ButcherTableau.lobattoIIICTwoTableau_isAStable`,
  `ButcherTableau.lobattoIIICTwoTableau_isLStable`.
- `ButcherTableau.lobattoIIICThreeTableau`: 3-stage, 4th-order Lobatto IIIC Butcher tableau with
  nodes `![0, 1 / 2, 1]`, weights `![1 / 6, 2 / 3, 1 / 6]`, and invertible coefficient matrix.
- `ButcherTableau.lobattoIIICThreeTableau_det`,
  `ButcherTableau.isUnit_lobattoIIICThreeTableau_matrix`,
  `ButcherTableau.inv_lobattoIIICThreeTableau_matrix`,
  `ButcherTableau.lobattoIIICThreeTableau_isNodeConsistent`,
  `ButcherTableau.lobattoIIICThreeTableau_isStifflyAccurate`,
  `ButcherTableau.lobattoIIICThreeTableau_hasQuadratureOrder_four`,
  `ButcherTableau.not_lobattoIIICThreeTableau_hasQuadratureOrder_five`,
  `ButcherTableau.lobattoIIICThreeTableau_hasStageOrder_two`,
  `ButcherTableau.not_lobattoIIICThreeTableau_hasStageOrder_three`,
  `ButcherTableau.lobattoIIICThreeTableau_isOrderFour`,
  `ButcherTableau.lobattoIIICThreeTableau_burrageButcher_quad`,
  `ButcherTableau.lobattoIIICThreeTableau_isAlgebraicallyStable`,
  `ButcherTableau.lobattoIIICThreeTableau_stabilityFunction`,
  `ButcherTableau.lobattoIIICThreeTableau_isAStable`,
  `ButcherTableau.lobattoIIICThreeTableau_isLStable`.

## References

* Gauthier Wissocq, Rémi Abgrall, *A new local and explicit kinetic method for linear and
  non-linear convection-diffusion problems with finite kinetic speeds: II. Multi-dimensional
  case*, arXiv:2312.16323 (2023) (source licensed under CC0 1.0).
-/

public section

open scoped Topology Matrix

namespace ButcherTableau

/-! ### 2-Stage Second-Order Lobatto IIIC Tableau -/

section LobattoIIICTwo

/-- The 2-stage, second-order Lobatto IIIC Butcher tableau with `A = [[1/2, -1/2], [1/2, 1/2]]`,
`b = ![1 / 2, 1 / 2]`, and `c = ![0, 1]`. -/
@[expose] noncomputable def lobattoIIICTwoTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 2
    | 0, 1 => -1 / 2
    | 1, 0 => 1 / 2
    | _, _ => 1 / 2
  weights := ![1 / 2, 1 / 2]
  nodes := ![0, 1]

lemma lobattoIIICTwoTableau_def :
    lobattoIIICTwoTableau =
      { matrix := Matrix.of fun i j ↦
          match i.val, j.val with
          | 0, 0 => 1 / 2
          | 0, 1 => -1 / 2
          | 1, 0 => 1 / 2
          | _, _ => 1 / 2
        weights := ![1 / 2, 1 / 2]
        nodes := ![0, 1] } := rfl

@[simp, grind =] lemma lobattoIIICTwoTableau_matrix_apply (i j : Fin 2) :
    lobattoIIICTwoTableau.matrix i j =
      match i.val, j.val with
      | 0, 0 => 1 / 2
      | 0, 1 => -1 / 2
      | 1, 0 => 1 / 2
      | _, _ => 1 / 2 := rfl

@[simp, grind =] lemma lobattoIIICTwoTableau_weights_apply (i : Fin 2) :
    lobattoIIICTwoTableau.weights i = (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := rfl

@[simp, grind =] lemma lobattoIIICTwoTableau_nodes_apply (i : Fin 2) :
    lobattoIIICTwoTableau.nodes i = (![0, 1] : Fin 2 → ℝ) i := rfl

/-- All quadrature weights of `lobattoIIICTwoTableau` are strictly positive. -/
theorem lobattoIIICTwoTableau_weights_pos (i : Fin 2) :
    0 < lobattoIIICTwoTableau.weights i := by
  fin_cases i <;> norm_num

/-- Determinant of the coefficient matrix of `lobattoIIICTwoTableau`: `det A = 1 / 2`. -/
theorem lobattoIIICTwoTableau_det :
    lobattoIIICTwoTableau.matrix.det = 1 / 2 := by
  rw [Matrix.det_fin_two]
  norm_num

/-- The coefficient matrix of `lobattoIIICTwoTableau` is a unit (`IsUnit A`). -/
theorem isUnit_lobattoIIICTwoTableau_matrix :
    IsUnit lobattoIIICTwoTableau.matrix := by
  rw [Matrix.isUnit_iff_isUnit_det, lobattoIIICTwoTableau_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Explicit inverse of the coefficient matrix of `lobattoIIICTwoTableau`:
`A⁻¹ = [[1, 1], [-1, 1]]`. -/
theorem inv_lobattoIIICTwoTableau_matrix :
    lobattoIIICTwoTableau.matrix⁻¹ = Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => -1
      | _, _ => 1 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `lobattoIIICTwoTableau` is node-consistent. -/
theorem lobattoIIICTwoTableau_isNodeConsistent :
    lobattoIIICTwoTableau.IsNodeConsistent := by
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- `lobattoIIICTwoTableau` is stiffly accurate. -/
theorem lobattoIIICTwoTableau_isStifflyAccurate :
    lobattoIIICTwoTableau.IsStifflyAccurate := by
  intro j
  fin_cases j <;> norm_num

/-- `lobattoIIICTwoTableau` is not explicit. -/
theorem not_lobattoIIICTwoTableau_isExplicit :
    ¬ lobattoIIICTwoTableau.IsExplicit := fun h ↦ by
  have h00 := h 0 0 le_rfl
  norm_num at h00

/-- `lobattoIIICTwoTableau` is not diagonally implicit. -/
theorem not_lobattoIIICTwoTableau_isDiagonallyImplicit :
    ¬ lobattoIIICTwoTableau.IsDiagonallyImplicit := fun h ↦ by
  have h01 := h 0 1 (by decide)
  norm_num at h01

/-- `lobattoIIICTwoTableau` satisfies quadrature order `B(2)`. -/
theorem lobattoIIICTwoTableau_hasQuadratureOrder_two :
    lobattoIIICTwoTableau.HasQuadratureOrder 2 := by
  intro k hk1 hk2
  interval_cases k <;> norm_num [Fin.sum_univ_two]

/-- `lobattoIIICTwoTableau` fails quadrature order `B(3)`. -/
theorem not_lobattoIIICTwoTableau_hasQuadratureOrder_three :
    ¬ lobattoIIICTwoTableau.HasQuadratureOrder 3 := fun h ↦ by
  have h3 := h 3 (by omega) le_rfl
  norm_num [Fin.sum_univ_two] at h3

/-- `lobattoIIICTwoTableau` satisfies stage order `C(1)`. -/
theorem lobattoIIICTwoTableau_hasStageOrder_one :
    lobattoIIICTwoTableau.HasStageOrder 1 := by
  intro i k hk1 hk1'
  have hk : k = 1 := by omega
  subst hk
  fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- `lobattoIIICTwoTableau` fails stage order `C(2)`. -/
theorem not_lobattoIIICTwoTableau_hasStageOrder_two :
    ¬ lobattoIIICTwoTableau.HasStageOrder 2 := fun h ↦ by
  have h02 := h 0 2 (by omega) le_rfl
  norm_num [Fin.sum_univ_two] at h02

/-- `lobattoIIICTwoTableau` satisfies the classical second-order Runge–Kutta conditions. -/
theorem lobattoIIICTwoTableau_isOrderTwo :
    lobattoIIICTwoTableau.IsOrderTwo :=
  lobattoIIICTwoTableau_hasQuadratureOrder_two.isOrderTwo le_rfl

/-- `lobattoIIICTwoTableau` does not reach classical order 3. -/
theorem not_lobattoIIICTwoTableau_isOrderThree :
    ¬ lobattoIIICTwoTableau.IsOrderThree := fun h ↦ by
  have h3 := (isOrderThree_iff.mp h).2.1
  norm_num [Fin.sum_univ_two] at h3

/-- The inverse-weight vector of `lobattoIIICTwoTableau` is `![0, 1]`. -/
theorem lobattoIIICTwoTableau_invWeights :
    lobattoIIICTwoTableau.invWeights = ![0, 1] := by
  rw [lobattoIIICTwoTableau.invWeights_eq_single (k := 1)
    (by rw [lobattoIIICTwoTableau_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
    (by ext j; fin_cases j <;> norm_num)]
  ext j
  fin_cases j <;> simp

/-- `lobattoIIICTwoTableau` has stability limit at infinity `R(∞) = 0`. -/
theorem lobattoIIICTwoTableau_stabilityAtInfinity :
    lobattoIIICTwoTableau.stabilityAtInfinity = 0 :=
  lobattoIIICTwoTableau.stabilityAtInfinity_eq_zero
    (by rw [lobattoIIICTwoTableau_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
    ⟨1, by ext j; fin_cases j <;> norm_num⟩

/-- Rank-one quadratic form identity for the Burrage–Butcher matrix of `lobattoIIICTwoTableau`:
`xᵀ M x = (1 / 4) * (x₀ - x₁)²`. -/
theorem lobattoIIICTwoTableau_burrageButcher_quad (x : Fin 2 → ℝ) :
    dotProduct x (lobattoIIICTwoTableau.burrageButcherMatrix *ᵥ x) =
      (1 / 4 : ℝ) * (x 0 - x 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, burrageButcherMatrix_apply,
    lobattoIIICTwoTableau_weights_apply, lobattoIIICTwoTableau_matrix_apply]
  norm_num
  ring

/-- `lobattoIIICTwoTableau` is algebraically stable. -/
theorem lobattoIIICTwoTableau_isAlgebraicallyStable :
    lobattoIIICTwoTableau.IsAlgebraicallyStable := by
  rw [isAlgebraicallyStable_iff]
  refine ⟨fun i ↦ (lobattoIIICTwoTableau_weights_pos i).le,
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨lobattoIIICTwoTableau.isHermitian_burrageButcherMatrix, fun x ↦ ?_⟩⟩
  rw [star_trivial, lobattoIIICTwoTableau_burrageButcher_quad]
  positivity

/-- Stability pencil determinant of `lobattoIIICTwoTableau`:
`det(I₂ - z A_ℂ) = 1 - z + z² / 2`. -/
theorem det_lobattoIIICTwoTableau_stabilityPencil (z : ℂ) :
    (lobattoIIICTwoTableau.stabilityPencil z).det = 1 - z + z ^ 2 / 2 := by
  rw [Matrix.det_fin_two]
  simp only [stabilityPencil_apply, Matrix.one_apply, Fin.isValue,
    lobattoIIICTwoTableau_matrix_apply]
  norm_num
  ring

/-- Non-singularity of the `lobattoIIICTwoTableau` stability pencil on `Re z ≤ 0`. -/
theorem det_lobattoIIICTwoTableau_stabilityPencil_ne_zero {z : ℂ} (hz : z.re ≤ 0) :
    (lobattoIIICTwoTableau.stabilityPencil z).det ≠ 0 := by
  rcases hz.lt_or_eq with hlt | heq
  · exact lobattoIIICTwoTableau.det_stabilityPencil_ne_zero_of_re_neg
      lobattoIIICTwoTableau_isAlgebraicallyStable lobattoIIICTwoTableau_weights_pos hlt
  · rw [det_lobattoIIICTwoTableau_stabilityPencil]
    intro h0
    have hz_eq : z = Complex.I * (z.im : ℂ) := Complex.ext (by simp [heq]) (by simp)
    rw [hz_eq] at h0
    have hform :
        1 - Complex.I * (z.im : ℂ) + (Complex.I * (z.im : ℂ)) ^ 2 / 2 =
          ((1 - z.im ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((-z.im : ℝ) : ℂ) := by
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      calc
        1 - Complex.I * (z.im : ℂ) + (Complex.I * (z.im : ℂ)) ^ 2 / 2
            = 1 - Complex.I * (z.im : ℂ) + Complex.I ^ 2 * (z.im : ℂ) ^ 2 / 2 := by ring
        _ = (1 - (z.im : ℂ) ^ 2 / 2) + Complex.I * (-(z.im : ℂ)) := by rw [hi2]; ring
        _ = ((1 - z.im ^ 2 / 2 : ℝ) : ℂ) + Complex.I * ((-z.im : ℝ) : ℂ) := by push_cast; ring
    rw [hform] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
    have him0 : z.im = 0 := by linarith
    rw [him0] at hre
    norm_num at hre

/-- Closed-form stability function of `lobattoIIICTwoTableau`:
`R(z) = 1 / (1 - z + z² / 2)` whenever `1 - z + z² / 2 ≠ 0`. -/
theorem lobattoIIICTwoTableau_stabilityFunction {z : ℂ}
    (hz : 1 - z + z ^ 2 / 2 ≠ 0) :
    lobattoIIICTwoTableau.stabilityFunction z = 1 / (1 - z + z ^ 2 / 2) := by
  have hdet : (lobattoIIICTwoTableau.stabilityPencil z).det ≠ 0 := by
    rw [det_lobattoIIICTwoTableau_stabilityPencil]; exact hz
  rw [lobattoIIICTwoTableau.stabilityFunction_eq_det_div hdet,
    det_lobattoIIICTwoTableau_stabilityPencil]
  congr 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, stabilityPencil_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, complexWeights_apply, smul_eq_mul, Fin.isValue,
    lobattoIIICTwoTableau_matrix_apply, lobattoIIICTwoTableau_weights_apply]
  norm_num

/-- `lobattoIIICTwoTableau` is $A$-stable. -/
theorem lobattoIIICTwoTableau_isAStable :
    lobattoIIICTwoTableau.IsAStable :=
  lobattoIIICTwoTableau_isAlgebraicallyStable.isAStable
    fun _ hz ↦ det_lobattoIIICTwoTableau_stabilityPencil_ne_zero hz

/-- `lobattoIIICTwoTableau` is $L$-stable. -/
theorem lobattoIIICTwoTableau_isLStable :
    lobattoIIICTwoTableau.IsLStable :=
  ⟨lobattoIIICTwoTableau_isAStable,
    lobattoIIICTwoTableau.tendsto_stabilityFunction_cobounded_zero
      (by rw [lobattoIIICTwoTableau_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
      ⟨1, fun j ↦ by fin_cases j <;> norm_num⟩⟩

/-- Nonlinear $B$-stability corollary for `lobattoIIICTwoTableau` on any real inner product
space. -/
theorem lobattoIIICTwoTableau_norm_stageOut_sub_le_of_dissipative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → H} {h : ℝ} (hh : 0 ≤ h)
    (hdiss : ∀ u v : H, @inner ℝ H _ (f u - f v) (u - v) ≤ 0) {y₀ y₀' : H} {Y Y' : Fin 2 → H}
    (hY : lobattoIIICTwoTableau.IsStageSolution f h y₀ Y)
    (hY' : lobattoIIICTwoTableau.IsStageSolution f h y₀' Y') :
    ‖lobattoIIICTwoTableau.stageOut f h y₀ Y - lobattoIIICTwoTableau.stageOut f h y₀' Y'‖ ≤
      ‖y₀ - y₀'‖ :=
  lobattoIIICTwoTableau.norm_stageOut_sub_le_of_dissipative
    lobattoIIICTwoTableau_isAlgebraicallyStable hh hdiss hY hY'

end LobattoIIICTwo

/-! ### 3-Stage Fourth-Order Lobatto IIIC Tableau -/

section LobattoIIICThree

/-- The 3-stage, fourth-order Lobatto IIIC Butcher tableau with
`A = [[1/6, -1/3, 1/6], [1/6, 5/12, -1/12], [1/6, 2/3, 1/6]]`,
`b = ![1 / 6, 2 / 3, 1 / 6]`, and `c = ![0, 1 / 2, 1]`. -/
@[expose] noncomputable def lobattoIIICThreeTableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 / 6
    | 0, 1 => -1 / 3
    | 0, 2 => 1 / 6
    | 1, 0 => 1 / 6
    | 1, 1 => 5 / 12
    | 1, 2 => -1 / 12
    | 2, 0 => 1 / 6
    | 2, 1 => 2 / 3
    | _, _ => 1 / 6
  weights := ![1 / 6, 2 / 3, 1 / 6]
  nodes := ![0, 1 / 2, 1]

lemma lobattoIIICThreeTableau_def :
    lobattoIIICThreeTableau =
      { matrix := Matrix.of fun i j ↦
          match i.val, j.val with
          | 0, 0 => 1 / 6
          | 0, 1 => -1 / 3
          | 0, 2 => 1 / 6
          | 1, 0 => 1 / 6
          | 1, 1 => 5 / 12
          | 1, 2 => -1 / 12
          | 2, 0 => 1 / 6
          | 2, 1 => 2 / 3
          | _, _ => 1 / 6
        weights := ![1 / 6, 2 / 3, 1 / 6]
        nodes := ![0, 1 / 2, 1] } := rfl

@[simp, grind =] lemma lobattoIIICThreeTableau_matrix_apply (i j : Fin 3) :
    lobattoIIICThreeTableau.matrix i j =
      match i.val, j.val with
      | 0, 0 => 1 / 6
      | 0, 1 => -1 / 3
      | 0, 2 => 1 / 6
      | 1, 0 => 1 / 6
      | 1, 1 => 5 / 12
      | 1, 2 => -1 / 12
      | 2, 0 => 1 / 6
      | 2, 1 => 2 / 3
      | _, _ => 1 / 6 := rfl

@[simp, grind =] lemma lobattoIIICThreeTableau_weights_apply (i : Fin 3) :
    lobattoIIICThreeTableau.weights i = (![1 / 6, 2 / 3, 1 / 6] : Fin 3 → ℝ) i := rfl

@[simp, grind =] lemma lobattoIIICThreeTableau_nodes_apply (i : Fin 3) :
    lobattoIIICThreeTableau.nodes i = (![0, 1 / 2, 1] : Fin 3 → ℝ) i := rfl

/-- All quadrature weights of `lobattoIIICThreeTableau` are strictly positive. -/
theorem lobattoIIICThreeTableau_weights_pos (i : Fin 3) :
    0 < lobattoIIICThreeTableau.weights i := by
  fin_cases i <;> norm_num

/-- Determinant of the coefficient matrix of `lobattoIIICThreeTableau`: `det A = 1 / 24`. -/
theorem lobattoIIICThreeTableau_det :
    lobattoIIICThreeTableau.matrix.det = 1 / 24 := by
  rw [Matrix.det_fin_three]
  norm_num

/-- The coefficient matrix of `lobattoIIICThreeTableau` is a unit (`IsUnit A`). -/
theorem isUnit_lobattoIIICThreeTableau_matrix :
    IsUnit lobattoIIICThreeTableau.matrix := by
  rw [Matrix.isUnit_iff_isUnit_det, lobattoIIICThreeTableau_det]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Explicit inverse of the coefficient matrix of `lobattoIIICThreeTableau`:
`A⁻¹ = [[3, 4, -1], [-1, 0, 1], [1, -4, 3]]`. -/
theorem inv_lobattoIIICThreeTableau_matrix :
    lobattoIIICThreeTableau.matrix⁻¹ = Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 3
      | 0, 1 => 4
      | 0, 2 => -1
      | 1, 0 => -1
      | 1, 1 => 0
      | 1, 2 => 1
      | 2, 0 => 1
      | 2, 1 => -4
      | _, _ => 3 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- `lobattoIIICThreeTableau` is node-consistent. -/
theorem lobattoIIICThreeTableau_isNodeConsistent :
    lobattoIIICThreeTableau.IsNodeConsistent := by
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_three]

/-- `lobattoIIICThreeTableau` is stiffly accurate. -/
theorem lobattoIIICThreeTableau_isStifflyAccurate :
    lobattoIIICThreeTableau.IsStifflyAccurate := by
  intro j
  fin_cases j <;> norm_num

/-- `lobattoIIICThreeTableau` is not explicit. -/
theorem not_lobattoIIICThreeTableau_isExplicit :
    ¬ lobattoIIICThreeTableau.IsExplicit := fun h ↦ by
  have h00 := h 0 0 le_rfl
  norm_num at h00

/-- `lobattoIIICThreeTableau` is not diagonally implicit. -/
theorem not_lobattoIIICThreeTableau_isDiagonallyImplicit :
    ¬ lobattoIIICThreeTableau.IsDiagonallyImplicit := fun h ↦ by
  have h01 := h 0 1 (by decide)
  norm_num at h01

/-- `lobattoIIICThreeTableau` satisfies quadrature order `B(4)`. -/
theorem lobattoIIICThreeTableau_hasQuadratureOrder_four :
    lobattoIIICThreeTableau.HasQuadratureOrder 4 := by
  intro k hk1 hk4
  interval_cases k <;> norm_num [Fin.sum_univ_three]

/-- `lobattoIIICThreeTableau` fails quadrature order `B(5)`. -/
theorem not_lobattoIIICThreeTableau_hasQuadratureOrder_five :
    ¬ lobattoIIICThreeTableau.HasQuadratureOrder 5 := fun h ↦ by
  have h5 := h 5 (by omega) le_rfl
  norm_num [Fin.sum_univ_three] at h5

/-- `lobattoIIICThreeTableau` satisfies stage order `C(2)`. -/
theorem lobattoIIICThreeTableau_hasStageOrder_two :
    lobattoIIICThreeTableau.HasStageOrder 2 := by
  intro i k hk1 hk2
  interval_cases k <;> fin_cases i <;> norm_num [Fin.sum_univ_three]

/-- `lobattoIIICThreeTableau` fails stage order `C(3)`. -/
theorem not_lobattoIIICThreeTableau_hasStageOrder_three :
    ¬ lobattoIIICThreeTableau.HasStageOrder 3 := fun h ↦ by
  have h03 := h 0 3 (by omega) le_rfl
  norm_num [Fin.sum_univ_three] at h03

/-- `lobattoIIICThreeTableau` satisfies the classical fourth-order Runge–Kutta conditions. -/
theorem lobattoIIICThreeTableau_isOrderFour :
    lobattoIIICThreeTableau.IsOrderFour := by
  rw [isOrderFour_iff]
  refine ⟨isOrderThree_of_hasStageOrder_two
    (lobattoIIICThreeTableau_hasQuadratureOrder_four.mono (by omega))
    lobattoIIICThreeTableau_hasStageOrder_two, ?_, ?_, ?_, ?_⟩ <;>
  norm_num [Fin.sum_univ_three]

/-- The inverse-weight vector of `lobattoIIICThreeTableau` is `![0, 0, 1]`. -/
theorem lobattoIIICThreeTableau_invWeights :
    lobattoIIICThreeTableau.invWeights = ![0, 0, 1] := by
  rw [lobattoIIICThreeTableau.invWeights_eq_single (k := 2)
    (by rw [lobattoIIICThreeTableau_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
    (by ext j; fin_cases j <;> norm_num)]
  ext j
  fin_cases j <;> simp

/-- `lobattoIIICThreeTableau` has stability limit at infinity `R(∞) = 0`. -/
theorem lobattoIIICThreeTableau_stabilityAtInfinity :
    lobattoIIICThreeTableau.stabilityAtInfinity = 0 :=
  lobattoIIICThreeTableau.stabilityAtInfinity_eq_zero
    (by rw [lobattoIIICThreeTableau_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
    ⟨2, by ext j; fin_cases j <;> norm_num⟩

/-- Rank-one quadratic form identity for the Burrage–Butcher matrix of
`lobattoIIICThreeTableau`: `xᵀ M x = (1 / 36) * (x₀ - 2 x₁ + x₂)²`. -/
theorem lobattoIIICThreeTableau_burrageButcher_quad (x : Fin 3 → ℝ) :
    dotProduct x (lobattoIIICThreeTableau.burrageButcherMatrix *ᵥ x) =
      (1 / 36 : ℝ) * (x 0 - 2 * x 1 + x 2) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, burrageButcherMatrix_apply,
    lobattoIIICThreeTableau_weights_apply, lobattoIIICThreeTableau_matrix_apply]
  norm_num
  ring

/-- `lobattoIIICThreeTableau` is algebraically stable. -/
theorem lobattoIIICThreeTableau_isAlgebraicallyStable :
    lobattoIIICThreeTableau.IsAlgebraicallyStable := by
  rw [isAlgebraicallyStable_iff]
  refine ⟨fun i ↦ (lobattoIIICThreeTableau_weights_pos i).le,
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨lobattoIIICThreeTableau.isHermitian_burrageButcherMatrix, fun x ↦ ?_⟩⟩
  rw [star_trivial, lobattoIIICThreeTableau_burrageButcher_quad]
  positivity

/-- Stability pencil determinant of `lobattoIIICThreeTableau`:
`det(I₃ - z A_ℂ) = 1 - (3 / 4) z + (1 / 4) z² - (1 / 24) z³`. -/
theorem det_lobattoIIICThreeTableau_stabilityPencil (z : ℂ) :
    (lobattoIIICThreeTableau.stabilityPencil z).det =
      1 - (3 / 4 : ℂ) * z + (1 / 4 : ℂ) * z ^ 2 - (1 / 24 : ℂ) * z ^ 3 := by
  rw [Matrix.det_fin_three]
  simp only [stabilityPencil_apply, Matrix.one_apply, Fin.isValue,
    lobattoIIICThreeTableau_matrix_apply]
  norm_num
  ring

/-- Non-singularity of the `lobattoIIICThreeTableau` stability pencil on `Re z ≤ 0`. -/
theorem det_lobattoIIICThreeTableau_stabilityPencil_ne_zero {z : ℂ} (hz : z.re ≤ 0) :
    (lobattoIIICThreeTableau.stabilityPencil z).det ≠ 0 := by
  rcases hz.lt_or_eq with hlt | heq
  · exact lobattoIIICThreeTableau.det_stabilityPencil_ne_zero_of_re_neg
      lobattoIIICThreeTableau_isAlgebraicallyStable lobattoIIICThreeTableau_weights_pos hlt
  · rw [det_lobattoIIICThreeTableau_stabilityPencil]
    intro h0
    have hz_eq : z = Complex.I * (z.im : ℂ) := Complex.ext (by simp [heq]) (by simp)
    rw [hz_eq] at h0
    have hform :
        1 - (3 / 4 : ℂ) * (Complex.I * (z.im : ℂ)) +
          (1 / 4 : ℂ) * (Complex.I * (z.im : ℂ)) ^ 2 -
          (1 / 24 : ℂ) * (Complex.I * (z.im : ℂ)) ^ 3 =
        ((1 - z.im ^ 2 / 4 : ℝ) : ℂ) +
          Complex.I * (((-3 / 4 * z.im + z.im ^ 3 / 24 : ℝ)) : ℂ) := by
      push_cast
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hi3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [hi2]; ring
      calc
        1 - (3 / 4 : ℂ) * (Complex.I * (z.im : ℂ)) +
            (1 / 4 : ℂ) * (Complex.I * (z.im : ℂ)) ^ 2 -
            (1 / 24 : ℂ) * (Complex.I * (z.im : ℂ)) ^ 3
            = 1 - (3 / 4 : ℂ) * Complex.I * (z.im : ℂ) +
                (1 / 4 : ℂ) * Complex.I ^ 2 * (z.im : ℂ) ^ 2 -
                (1 / 24 : ℂ) * Complex.I ^ 3 * (z.im : ℂ) ^ 3 := by ring
        _ = (1 - (z.im : ℂ) ^ 2 / 4) +
              Complex.I * (-3 / 4 * (z.im : ℂ) + (z.im : ℂ) ^ 3 / 24) := by
            rw [hi2, hi3]; ring
    rw [hform] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at him
    have hy2 : z.im ^ 2 = 4 := by linarith
    rw [show z.im ^ 3 = z.im * z.im ^ 2 by ring, hy2] at him
    have him0 : z.im = 0 := by linarith
    rw [him0] at hy2
    norm_num at hy2

/-- Closed-form stability function of `lobattoIIICThreeTableau`:
`R(z) = (1 + z / 4) / (1 - (3 / 4) z + (1 / 4) z² - (1 / 24) z³)` whenever the denominator
is nonzero. -/
theorem lobattoIIICThreeTableau_stabilityFunction {z : ℂ}
    (hz : 1 - (3 / 4 : ℂ) * z + (1 / 4 : ℂ) * z ^ 2 - (1 / 24 : ℂ) * z ^ 3 ≠ 0) :
    lobattoIIICThreeTableau.stabilityFunction z =
      (1 + z / 4) / (1 - (3 / 4 : ℂ) * z + (1 / 4 : ℂ) * z ^ 2 - (1 / 24 : ℂ) * z ^ 3) := by
  have hdet : (lobattoIIICThreeTableau.stabilityPencil z).det ≠ 0 := by
    rw [det_lobattoIIICThreeTableau_stabilityPencil]; exact hz
  rw [lobattoIIICThreeTableau.stabilityFunction_eq_det_div hdet,
    det_lobattoIIICThreeTableau_stabilityPencil]
  congr 1
  rw [Matrix.det_fin_three]
  simp only [Matrix.add_apply, stabilityPencil_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, complexWeights_apply, smul_eq_mul, Fin.isValue,
    lobattoIIICThreeTableau_matrix_apply, lobattoIIICThreeTableau_weights_apply]
  norm_num
  ring

/-- `lobattoIIICThreeTableau` is $A$-stable. -/
theorem lobattoIIICThreeTableau_isAStable :
    lobattoIIICThreeTableau.IsAStable :=
  lobattoIIICThreeTableau_isAlgebraicallyStable.isAStable
    fun _ hz ↦ det_lobattoIIICThreeTableau_stabilityPencil_ne_zero hz

/-- `lobattoIIICThreeTableau` is $L$-stable. -/
theorem lobattoIIICThreeTableau_isLStable :
    lobattoIIICThreeTableau.IsLStable :=
  ⟨lobattoIIICThreeTableau_isAStable,
    lobattoIIICThreeTableau.tendsto_stabilityFunction_cobounded_zero
      (by rw [lobattoIIICThreeTableau_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
      ⟨2, fun j ↦ by fin_cases j <;> norm_num⟩⟩

/-- Nonlinear $B$-stability corollary for `lobattoIIICThreeTableau` on any real inner product
space. -/
theorem lobattoIIICThreeTableau_norm_stageOut_sub_le_of_dissipative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → H} {h : ℝ} (hh : 0 ≤ h)
    (hdiss : ∀ u v : H, @inner ℝ H _ (f u - f v) (u - v) ≤ 0) {y₀ y₀' : H} {Y Y' : Fin 3 → H}
    (hY : lobattoIIICThreeTableau.IsStageSolution f h y₀ Y)
    (hY' : lobattoIIICThreeTableau.IsStageSolution f h y₀' Y') :
    ‖lobattoIIICThreeTableau.stageOut f h y₀ Y - lobattoIIICThreeTableau.stageOut f h y₀' Y'‖ ≤
      ‖y₀ - y₀'‖ :=
  lobattoIIICThreeTableau.norm_stageOut_sub_le_of_dissipative
    lobattoIIICThreeTableau_isAlgebraicallyStable hh hdiss hY hY'

end LobattoIIICThree

end ButcherTableau
