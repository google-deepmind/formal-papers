module

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.Collocation
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

/-!
# Symmetric Adjoint Tableaus and Inner/Outer Theta-Methods

Symmetric adjoint Runge–Kutta tableaus $T^\dagger = (\mathbf{1} b^\top - A, b, \mathbf{1} - c)$
and stage-reversed reflections, exact step-reversal invariance, determinant formula for linear
stability functions, imaginary-axis unitary cancellation, and inner/outer $\theta$-methods with
exact $A$/$L$-stability characterizations.

## Main declarations

- `ButcherTableau.symmAdjoint`, `ButcherTableau.reflectedAdjoint`: symmetric adjoint
  $(\mathbf{1} b^\top - A, b, \mathbf{1} - c)$ and stage-reversed symmetric adjoint.
- `ButcherTableau.isStageSolution_symmAdjoint_neg_iff`,
  `ButcherTableau.stageOut_symmAdjoint_neg_eq`,
  `ButcherTableau.isStageSolution_reflectedAdjoint_neg_iff`,
  `ButcherTableau.stageOut_reflectedAdjoint_neg_eq`: exact step-reversal identities
  $\Phi_h \circ \Phi_{-h}^* = \mathrm{id}$.
- `ButcherTableau.stabilityFunction_eq_det_symmAdjoint_div`,
  `ButcherTableau.symmAdjoint_stabilityFunction_eq_inv`,
  `ButcherTableau.stabilityFunction_mul_conj_symmAdjoint_imag`,
  `ButcherTableau.det_stabilityPencil_reflectedAdjoint`,
  `ButcherTableau.stabilityFunction_reflectedAdjoint`: determinant formula
  $R_T(z) = \det(I_s + z A^\dagger) / \det(I_s - z A)$, reciprocity
  $R_{T^\dagger}(z) = R_T(-z)^{-1}$, and imaginary-axis unitary cancellation
  $R_T(iy)\,\overline{R_{T^\dagger}(iy)} = 1$.
- `ButcherTableau.innerThetaTableau`, `ButcherTableau.outerThetaTableau`,
  `ButcherTableau.innerThetaTableau_isAStable_iff`,
  `ButcherTableau.innerThetaTableau_isLStable_iff`,
  `ButcherTableau.outerThetaTableau_isAStable_iff`,
  `ButcherTableau.outerThetaTableau_isLStable_iff`,
  `ButcherTableau.not_outerThetaTableau_half_isSymplecticTableau`.

## References

* Kevin You, Juntian Zheng, Minchen Li, *Energy-Controllable Time Integration for Elastodynamic
  Contact*, arXiv:2602.08094 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Topology

namespace ButcherTableau

/-! ### 1. Symmetric Adjoint and Stage-Reversed Butcher Tableaus -/

section SymmAdjoint
variable {s : ℕ}

/-- The symmetric adjoint Butcher tableau `T† = (1 bᵀ - A, b, 1 - c)` associated with `T`. -/
def symmAdjoint (T : ButcherTableau s) : ButcherTableau s where
  matrix := Matrix.of fun i j ↦ T.weights j - T.matrix i j
  weights := T.weights
  nodes i := 1 - T.nodes i

lemma symmAdjoint_def (T : ButcherTableau s) :
    T.symmAdjoint =
      ⟨Matrix.of fun i j ↦ T.weights j - T.matrix i j, T.weights, fun i ↦ 1 - T.nodes i⟩ :=
  rfl

@[simp, grind =] lemma symmAdjoint_matrix_apply (T : ButcherTableau s) (i j : Fin s) :
    T.symmAdjoint.matrix i j = T.weights j - T.matrix i j := rfl

@[simp, grind =] lemma symmAdjoint_weights_apply (T : ButcherTableau s) (i : Fin s) :
    T.symmAdjoint.weights i = T.weights i := rfl

@[simp, grind =] lemma symmAdjoint_nodes_apply (T : ButcherTableau s) (i : Fin s) :
    T.symmAdjoint.nodes i = 1 - T.nodes i := rfl

/-- Taking the symmetric adjoint twice recovers `T` unconditionally. -/
@[simp, grind =] theorem symmAdjoint_symmAdjoint (T : ButcherTableau s) :
    T.symmAdjoint.symmAdjoint = T := by
  ext i j
  · simp
  · rfl
  · simp

/-- Node consistency is preserved by `symmAdjoint` whenever weights sum to `1`. -/
theorem IsNodeConsistent.symmAdjoint {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    (h1 : T.IsOrderOne) : T.symmAdjoint.IsNodeConsistent := by
  rw [isNodeConsistent_iff] at hnc ⊢
  rw [isOrderOne_iff] at h1
  intro i
  simp only [symmAdjoint_nodes_apply, symmAdjoint_matrix_apply, Finset.sum_sub_distrib, h1, hnc i]

/-- Backward Euler and forward Euler are symmetric adjoints of each other. -/
@[simp] theorem symmAdjoint_backwardEulerTableau :
    backwardEulerTableau.symmAdjoint = forwardEulerTableau := by
  ext i j
  · simp
  · rfl
  · simp

/-- Forward Euler's symmetric adjoint is backward Euler. -/
@[simp] theorem symmAdjoint_forwardEulerTableau :
    forwardEulerTableau.symmAdjoint = backwardEulerTableau := by
  rw [← symmAdjoint_backwardEulerTableau, symmAdjoint_symmAdjoint]

/-- Implicit midpoint is self-adjoint under `symmAdjoint`. -/
@[simp] theorem symmAdjoint_implicitMidpointTableau :
    implicitMidpointTableau.symmAdjoint = implicitMidpointTableau := by
  ext i j <;> simp <;> norm_num

/-- Stage-reversed symmetric adjoint `(b_{s-1-j} - a_{s-1-i, s-1-j}, b_{s-1-i}, 1 - c_{s-1-i})`. -/
def reflectedAdjoint (T : ButcherTableau s) : ButcherTableau s where
  matrix := Matrix.of fun i j ↦ T.weights (Fin.rev j) - T.matrix (Fin.rev i) (Fin.rev j)
  weights i := T.weights (Fin.rev i)
  nodes i := 1 - T.nodes (Fin.rev i)

lemma reflectedAdjoint_def (T : ButcherTableau s) :
    T.reflectedAdjoint =
      ⟨Matrix.of fun i j ↦ T.weights (Fin.rev j) - T.matrix (Fin.rev i) (Fin.rev j),
        fun i ↦ T.weights (Fin.rev i), fun i ↦ 1 - T.nodes (Fin.rev i)⟩ := rfl

@[simp, grind =] lemma reflectedAdjoint_matrix_apply (T : ButcherTableau s) (i j : Fin s) :
    T.reflectedAdjoint.matrix i j =
      T.weights (Fin.rev j) - T.matrix (Fin.rev i) (Fin.rev j) := rfl

@[simp, grind =] lemma reflectedAdjoint_weights_apply (T : ButcherTableau s) (i : Fin s) :
    T.reflectedAdjoint.weights i = T.weights (Fin.rev i) := rfl

@[simp, grind =] lemma reflectedAdjoint_nodes_apply (T : ButcherTableau s) (i : Fin s) :
    T.reflectedAdjoint.nodes i = 1 - T.nodes (Fin.rev i) := rfl

/-- Taking the stage-reversed symmetric adjoint twice recovers `T`. -/
@[simp, grind =] theorem reflectedAdjoint_reflectedAdjoint (T : ButcherTableau s) :
    T.reflectedAdjoint.reflectedAdjoint = T := by
  ext i j
  · simp [Fin.rev_rev]
  · simp [Fin.rev_rev]
  · simp [Fin.rev_rev]

/-- Exact stage-reversal equivalence (`Φ_h ∘ Φ_{-h}^* = id`): `Y` is a stage solution for `T` at
step `h` from `y₀` with output `y₁ = T.stageOut f h y₀ Y` iff `Y` is a stage solution for
`T.symmAdjoint` at step `-h` from `y₁`. -/
theorem isStageSolution_symmAdjoint_neg_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.IsStageSolution f h y₀ Y ↔
      T.symmAdjoint.IsStageSolution f (-h) (T.stageOut f h y₀ Y) Y := by
  rw [isStageSolution_iff_forall, isStageSolution_iff_forall]
  refine forall_congr' fun i ↦ ?_
  have hsum : (∑ j : Fin s, T.symmAdjoint.matrix i j • f (Y j)) =
      (∑ j : Fin s, T.weights j • f (Y j)) - ∑ j : Fin s, T.matrix i j • f (Y j) := by
    simp_rw [symmAdjoint_matrix_apply, sub_smul, Finset.sum_sub_distrib]
  rw [stageOut_apply, hsum, neg_smul, smul_sub, neg_sub]
  have hcalc : y₀ + h • ∑ x : Fin s, T.weights x • f (Y x) +
      (h • ∑ j : Fin s, T.matrix i j • f (Y j) - h • ∑ j : Fin s, T.weights j • f (Y j)) =
      y₀ + h • ∑ j : Fin s, T.matrix i j • f (Y j) := by abel
  rw [hcalc]

/-- Stepped backward along `T.symmAdjoint` with `-h`, the output of `T.stageOut f h y₀ Y`
returns identically to `y₀`. -/
theorem stageOut_symmAdjoint_neg_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.symmAdjoint.stageOut f (-h) (T.stageOut f h y₀ Y) Y = y₀ := by
  simp [stageOut_apply, symmAdjoint_weights_apply, neg_smul]

/-- Stage reversal preserves `IsStageSolution` up to composing stages with `Fin.rev`. -/
theorem isStageSolution_reflectedAdjoint_neg_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.IsStageSolution f h y₀ Y ↔
      T.reflectedAdjoint.IsStageSolution f (-h) (T.stageOut f h y₀ Y)
        (fun i ↦ Y (Fin.rev i)) := by
  rw [isStageSolution_symmAdjoint_neg_iff, isStageSolution_iff_forall, isStageSolution_iff_forall]
  let e : Fin s ≃ Fin s := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  constructor
  · intro hS i
    have hi := hS (Fin.rev i)
    rw [← Equiv.sum_comp e]
    simpa [e] using hi
  · intro hR i
    have hi := hR (Fin.rev i)
    rw [← Equiv.sum_comp e] at hi
    simpa [e, Fin.rev_rev] using hi

/-- Stage-reversed backward step also recovers `y₀` identically. -/
theorem stageOut_reflectedAdjoint_neg_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.reflectedAdjoint.stageOut f (-h) (T.stageOut f h y₀ Y) (fun i ↦ Y (Fin.rev i)) = y₀ := by
  let e : Fin s ≃ Fin s := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  rw [stageOut_apply, stageOut_apply, ← Equiv.sum_comp e]
  simp [e, reflectedAdjoint_weights_apply, neg_smul]

end SymmAdjoint

/-! ### 2. Determinant Formula and Imaginary-Axis Unitary Cancellation -/

section StabilityFormula
variable {s : ℕ}

private lemma stabilityPencil_add_vecMulVec_eq (T : ButcherTableau s) (z : ℂ) :
    T.stabilityPencil z + z • Matrix.vecMulVec (1 : Fin s → ℂ) T.complexWeights =
      1 + z • T.symmAdjoint.complexMatrix := by
  ext i j
  simp only [Matrix.add_apply, stabilityPencil_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, complexWeights_apply, smul_eq_mul, Matrix.one_apply, complexMatrix_apply,
    symmAdjoint_matrix_apply, Complex.ofReal_sub]
  ring

/-- **Determinant Representation via Symmetric Adjoint**: whenever `(T.stabilityPencil z).det ≠ 0`,
`R_T(z) = det(I_s + z A†_ℂ) / det(I_s - z A_ℂ)`. -/
theorem stabilityFunction_eq_det_symmAdjoint_div (T : ButcherTableau s) {z : ℂ}
    (hz : (T.stabilityPencil z).det ≠ 0) :
    T.stabilityFunction z =
      (1 + z • T.symmAdjoint.complexMatrix).det / (T.stabilityPencil z).det := by
  rw [T.stabilityFunction_eq_det_div hz, stabilityPencil_add_vecMulVec_eq]

/-- Relation between `1 + z • T.complexMatrix` and the stability pencil at `-z`. -/
lemma stabilityPencil_neg_eq_one_add (T : ButcherTableau s) (z : ℂ) :
    T.stabilityPencil (-z) = 1 + z • T.complexMatrix := by
  ext i j; simp [stabilityPencil_apply]

/-- **Symmetric-Adjoint Stability Reciprocity**: `R_{T†}(z) = R_T(-z)⁻¹` whenever both
stability pencils are nonsingular. -/
theorem symmAdjoint_stabilityFunction_eq_inv (T : ButcherTableau s) {z : ℂ}
    (hz1 : (T.stabilityPencil (-z)).det ≠ 0)
    (hz2 : (T.symmAdjoint.stabilityPencil z).det ≠ 0) :
    T.symmAdjoint.stabilityFunction z = (T.stabilityFunction (-z))⁻¹ := by
  rw [T.stabilityFunction_eq_det_symmAdjoint_div hz1,
    T.symmAdjoint.stabilityFunction_eq_det_symmAdjoint_div hz2, symmAdjoint_symmAdjoint,
    ← stabilityPencil_neg_eq_one_add T.symmAdjoint (-z), neg_neg,
    ← stabilityPencil_neg_eq_one_add T z, inv_div]

private lemma det_one_sub_imag_conj (T : ButcherTableau s) (y : ℝ) :
    star ((T.stabilityPencil (Complex.I * y)).det) =
      (1 + (Complex.I * y) • T.complexMatrix).det := by
  have hmap : star ((T.stabilityPencil (Complex.I * y)).det) =
      ((starRingEnd ℂ).mapMatrix (T.stabilityPencil (Complex.I * y))).det := by
    rw [← RingHom.map_det]; rfl
  rw [hmap]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, stabilityPencil_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.smul_apply, complexMatrix_apply, smul_eq_mul]
  split_ifs <;> simp [Complex.conj_ofReal]

/-- **Imaginary-Axis Unitary Cancellation**: for any tableau `T` and any `y : ℝ`, whenever
`I_s - i y A` and `I_s - i y A†` are invertible, `R_T(i y) * conj(R_{T†}(i y)) = 1`. -/
theorem stabilityFunction_mul_conj_symmAdjoint_imag (T : ButcherTableau s) (y : ℝ)
    (h1 : (T.stabilityPencil (Complex.I * y)).det ≠ 0)
    (h2 : (T.symmAdjoint.stabilityPencil (Complex.I * y)).det ≠ 0) :
    T.stabilityFunction (Complex.I * y) *
      star (T.symmAdjoint.stabilityFunction (Complex.I * y)) = 1 := by
  rw [T.stabilityFunction_eq_det_symmAdjoint_div h1,
    T.symmAdjoint.stabilityFunction_eq_det_symmAdjoint_div h2, symmAdjoint_symmAdjoint]
  have hc1 : star ((T.symmAdjoint.stabilityPencil (Complex.I * y)).det) =
      (1 + (Complex.I * y) • T.symmAdjoint.complexMatrix).det :=
    det_one_sub_imag_conj T.symmAdjoint y
  have hc2 : star ((1 + (Complex.I * y) • T.complexMatrix).det) =
      (T.stabilityPencil (Complex.I * y)).det := by
    rw [← det_one_sub_imag_conj T y, star_star]
  have hstar_div :
      star ((1 + (Complex.I * y) • T.complexMatrix).det /
        (T.symmAdjoint.stabilityPencil (Complex.I * y)).det) =
      (T.stabilityPencil (Complex.I * y)).det /
        (1 + (Complex.I * y) • T.symmAdjoint.complexMatrix).det := by
    change (starRingEnd ℂ) ((1 + (Complex.I * y) • T.complexMatrix).det /
        (T.symmAdjoint.stabilityPencil (Complex.I * y)).det) = _
    rw [map_div₀]
    change star _ / star _ = _
    rw [hc1, hc2]
  have hnum_ne : (1 + (Complex.I * y) • T.symmAdjoint.complexMatrix).det ≠ 0 := by
    rw [← hc1]
    exact star_ne_zero.mpr h2
  rw [hstar_div, div_mul_div_comm,
    mul_comm (1 + (Complex.I * y) • T.symmAdjoint.complexMatrix).det,
    div_self (mul_ne_zero h1 hnum_ne)]

/-- `reflectedAdjoint` has the exact same stability pencil determinant as `symmAdjoint`. -/
theorem det_stabilityPencil_reflectedAdjoint (T : ButcherTableau s) (z : ℂ) :
    (T.reflectedAdjoint.stabilityPencil z).det = (T.symmAdjoint.stabilityPencil z).det := by
  let P : Matrix (Fin s) (Fin s) ℂ := Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0
  have hPP : P * P = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Fin.rev i)]
    · simp [eq_comm]
    · intro k _ hk; simp [hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hconj : T.reflectedAdjoint.stabilityPencil z =
      P * T.symmAdjoint.stabilityPencil z * P := by
    ext i j
    simp only [Matrix.mul_apply, P, stabilityPencil_apply, reflectedAdjoint_matrix_apply,
      symmAdjoint_matrix_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Fin.rev j)]
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_eq_single (Fin.rev i)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro l _ hl
      have hl' : j ≠ Fin.rev l := fun h ↦ hl (by rw [h, Fin.rev_rev])
      simp [hl']
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hPP,
    Matrix.det_one, one_mul]

/-- `reflectedAdjoint` has the exact same stability function as `symmAdjoint`. -/
theorem stabilityFunction_reflectedAdjoint (T : ButcherTableau s) (z : ℂ) :
    T.reflectedAdjoint.stabilityFunction z = T.symmAdjoint.stabilityFunction z := by
  by_cases hdet : (T.symmAdjoint.stabilityPencil z).det = 0
  · have hdet' : (T.reflectedAdjoint.stabilityPencil z).det = 0 := by
      rw [det_stabilityPencil_reflectedAdjoint, hdet]
    rw [stabilityFunction_of_det_eq_zero _ hdet', stabilityFunction_of_det_eq_zero _ hdet]
  · have hdet' : (T.reflectedAdjoint.stabilityPencil z).det ≠ 0 := by
      rw [det_stabilityPencil_reflectedAdjoint]; exact hdet
    rw [stabilityFunction_eq_det_symmAdjoint_div _ hdet',
      stabilityFunction_eq_det_symmAdjoint_div _ hdet]
    have hden_eq : (T.reflectedAdjoint.stabilityPencil z).det =
        (T.symmAdjoint.stabilityPencil z).det := det_stabilityPencil_reflectedAdjoint T z
    rw [hden_eq]
    congr 1
    let P : Matrix (Fin s) (Fin s) ℂ := Matrix.of fun i j ↦ if j = Fin.rev i then 1 else 0
    have hPP : P * P = 1 := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (Fin.rev i)]
      · simp [eq_comm]
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hnum : 1 + z • T.reflectedAdjoint.symmAdjoint.complexMatrix =
        P * (1 + z • T.symmAdjoint.symmAdjoint.complexMatrix) * P := by
      ext i j
      simp only [Matrix.mul_apply, P, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        complexMatrix_apply, symmAdjoint_matrix_apply, reflectedAdjoint_matrix_apply,
        reflectedAdjoint_weights_apply, symmAdjoint_weights_apply, smul_eq_mul, sub_sub_cancel]
      rw [Finset.sum_eq_single (Fin.rev j)]
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_eq_single (Fin.rev i)]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro l _ hl
        have hl' : j ≠ Fin.rev l := fun h ↦ hl (by rw [h, Fin.rev_rev])
        simp [hl']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hnum, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hPP,
      Matrix.det_one, one_mul]

end StabilityFormula

/-! ### 3. Inner and Outer $\theta$-Methods and $A$/$L$-Stability -/

section ThetaMethods

/-- The 1-stage inner $\theta$-method tableau `z_{n+1} = z_n + h f((1 - θ) z_n + θ z_{n+1})`. -/
def innerThetaTableau (θ : ℝ) : ButcherTableau 1 where
  matrix := Matrix.of fun _ _ ↦ θ
  weights := fun _ ↦ 1
  nodes := fun _ ↦ θ

lemma innerThetaTableau_def (θ : ℝ) :
    innerThetaTableau θ = ⟨Matrix.of fun _ _ ↦ θ, fun _ ↦ 1, fun _ ↦ θ⟩ := rfl

@[simp, grind =] lemma innerThetaTableau_matrix_apply (θ : ℝ) (i j : Fin 1) :
    (innerThetaTableau θ).matrix i j = θ := rfl

@[simp, grind =] lemma innerThetaTableau_weights_apply (θ : ℝ) (i : Fin 1) :
    (innerThetaTableau θ).weights i = 1 := rfl

@[simp, grind =] lemma innerThetaTableau_nodes_apply (θ : ℝ) (i : Fin 1) :
    (innerThetaTableau θ).nodes i = θ := rfl

@[simp] theorem innerThetaTableau_zero : innerThetaTableau 0 = forwardEulerTableau := by
  ext i j <;> simp

@[simp] theorem innerThetaTableau_one : innerThetaTableau 1 = backwardEulerTableau := by
  ext i j <;> simp

theorem innerThetaTableau_half :
    innerThetaTableau (1 / 2) = implicitMidpointTableau := by
  ext i j <;> simp

@[simp] theorem symmAdjoint_innerThetaTableau (θ : ℝ) :
    (innerThetaTableau θ).symmAdjoint = innerThetaTableau (1 - θ) := by
  ext i j <;> simp

/-- Determinant of the stability pencil of `innerThetaTableau θ`. -/
theorem det_innerThetaTableau_stabilityPencil (θ : ℝ) (z : ℂ) :
    ((innerThetaTableau θ).stabilityPencil z).det = 1 - (θ : ℂ) * z := by
  rw [Matrix.det_unique]; simp; ring

/-- Closed-form stability function of `innerThetaTableau θ`. -/
theorem innerThetaTableau_stabilityFunction {θ : ℝ} {z : ℂ} (hz : 1 - (θ : ℂ) * z ≠ 0) :
    (innerThetaTableau θ).stabilityFunction z =
      (1 + ((1 - θ : ℝ) : ℂ) * z) / (1 - (θ : ℂ) * z) := by
  have hdet : ((innerThetaTableau θ).stabilityPencil z).det ≠ 0 := by
    rw [det_innerThetaTableau_stabilityPencil]; exact hz
  rw [(innerThetaTableau θ).stabilityFunction_eq_det_symmAdjoint_div hdet,
    det_innerThetaTableau_stabilityPencil]
  congr 1; rw [Matrix.det_unique]; simp; ring

/-- The 2-stage stiffly accurate outer $\theta$-method tableau
`z_{n+1} = z_n + h ((1 - θ) f(z_n) + θ f(z_{n+1}))`. -/
def outerThetaTableau (θ : ℝ) : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦
    match i.val, j.val with
    | 1, 0 => 1 - θ
    | 1, 1 => θ
    | _, _ => 0
  weights i := match i.val with | 0 => 1 - θ | _ => θ
  nodes i := match i.val with | 0 => 0 | _ => 1

lemma outerThetaTableau_def (θ : ℝ) :
    outerThetaTableau θ =
      ⟨Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 - θ | 1, 1 => θ | _, _ => 0,
        fun i ↦ match i.val with | 0 => 1 - θ | _ => θ,
        fun i ↦ match i.val with | 0 => 0 | _ => 1⟩ := rfl

@[simp, grind =] lemma outerThetaTableau_matrix_zero_zero (θ : ℝ) :
    (outerThetaTableau θ).matrix 0 0 = 0 := rfl

@[simp, grind =] lemma outerThetaTableau_matrix_zero_one (θ : ℝ) :
    (outerThetaTableau θ).matrix 0 1 = 0 := rfl

@[simp, grind =] lemma outerThetaTableau_matrix_one_zero (θ : ℝ) :
    (outerThetaTableau θ).matrix 1 0 = 1 - θ := rfl

@[simp, grind =] lemma outerThetaTableau_matrix_one_one (θ : ℝ) :
    (outerThetaTableau θ).matrix 1 1 = θ := rfl

@[simp, grind =] lemma outerThetaTableau_weights_zero (θ : ℝ) :
    (outerThetaTableau θ).weights 0 = 1 - θ := rfl

@[simp, grind =] lemma outerThetaTableau_weights_one (θ : ℝ) :
    (outerThetaTableau θ).weights 1 = θ := rfl

@[simp, grind =] lemma outerThetaTableau_nodes_zero (θ : ℝ) :
    (outerThetaTableau θ).nodes 0 = 0 := rfl

@[simp, grind =] lemma outerThetaTableau_nodes_one (θ : ℝ) :
    (outerThetaTableau θ).nodes 1 = 1 := rfl

/-- The outer $\theta$-method is stiffly accurate for every parameter $\theta$. -/
theorem outerThetaTableau_isStifflyAccurate (θ : ℝ) :
    (outerThetaTableau θ).IsStifflyAccurate := by
  rw [isStifflyAccurate_iff]
  intro j; fin_cases j <;> rfl

/-- The outer $\theta$-method is node-consistent for every parameter $\theta$. -/
theorem outerThetaTableau_isNodeConsistent (θ : ℝ) :
    (outerThetaTableau θ).IsNodeConsistent := by
  rw [isNodeConsistent_iff]
  intro i; fin_cases i <;> simp [Fin.sum_univ_two]

/-- Stage-reversed symmetric adjoint of `outerThetaTableau θ` equals
`outerThetaTableau (1 - θ)`. -/
@[simp] theorem reflectedAdjoint_outerThetaTableau (θ : ℝ) :
    (outerThetaTableau θ).reflectedAdjoint = outerThetaTableau (1 - θ) := by
  ext i j
  · fin_cases i <;> fin_cases j <;> simp [Fin.rev]
  · fin_cases i <;> simp [Fin.rev]
  · fin_cases i <;> simp [Fin.rev]

/-- At $\theta = 1/2$, `outerThetaTableau` equals the 2-stage Lobatto IIIA / trapezoidal
collocation tableau. -/
theorem outerThetaTableau_half_eq_trapezoidal :
    outerThetaTableau (1 / 2) = ButcherTableau.collocation ![(0 : ℝ), 1] := by
  rw [ButcherTableau.collocation_trapezoidal]
  ext i j
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> rfl

/-- Determinant of the stability pencil of `outerThetaTableau θ`. -/
theorem det_outerThetaTableau_stabilityPencil (θ : ℝ) (z : ℂ) :
    ((outerThetaTableau θ).stabilityPencil z).det = 1 - (θ : ℂ) * z := by
  rw [Matrix.det_fin_two]
  simp only [stabilityPencil_apply, Matrix.one_apply, Fin.isValue]
  norm_num
  ring

/-- Closed-form stability function of `outerThetaTableau θ`. -/
theorem outerThetaTableau_stabilityFunction {θ : ℝ} {z : ℂ} (hz : 1 - (θ : ℂ) * z ≠ 0) :
    (outerThetaTableau θ).stabilityFunction z =
      (1 + ((1 - θ : ℝ) : ℂ) * z) / (1 - (θ : ℂ) * z) := by
  have hdet : ((outerThetaTableau θ).stabilityPencil z).det ≠ 0 := by
    rw [det_outerThetaTableau_stabilityPencil]; exact hz
  rw [(outerThetaTableau θ).stabilityFunction_eq_det_symmAdjoint_div hdet,
    det_outerThetaTableau_stabilityPencil]
  congr 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, complexMatrix_apply,
    symmAdjoint_matrix_apply, smul_eq_mul, Fin.isValue, outerThetaTableau_weights_zero,
    outerThetaTableau_weights_one, outerThetaTableau_matrix_zero_zero,
    outerThetaTableau_matrix_zero_one, outerThetaTableau_matrix_one_zero,
    outerThetaTableau_matrix_one_one]
  push_cast
  ring

private lemma theta_norm_ratio_le_one {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    ∀ z : ℂ, z.re ≤ 0 →
      1 - (θ : ℂ) * z ≠ 0 ∧ ‖(1 + ((1 - θ : ℝ) : ℂ) * z) / (1 - (θ : ℂ) * z)‖ ≤ 1 := by
  intro z hz
  have hθ_pos : 0 < θ := by linarith
  have hre : 0 < (1 - (θ : ℂ) * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hne : 1 - (θ : ℂ) * z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; linarith
  refine ⟨hne, ?_⟩
  rw [norm_div, div_le_one (norm_pos_iff.mpr hne), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, zero_add, add_zero]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma not_theta_isAStable_of_lt_half {θ : ℝ} (hθ : θ < 1 / 2) :
    ¬ ∀ z : ℂ, z.re ≤ 0 →
      1 - (θ : ℂ) * z ≠ 0 ∧ ‖(1 + ((1 - θ : ℝ) : ℂ) * z) / (1 - (θ : ℂ) * z)‖ ≤ 1 := by
  intro h
  have hI := (h Complex.I (by simp)).2
  have hden : 0 < ‖1 - (θ : ℂ) * Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.sub_im,
      Complex.one_im, Complex.mul_im, mul_one, zero_sub]
    nlinarith [sq_nonneg θ]
  rw [norm_div, ← sq_le_sq₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num),
    one_pow, div_pow, div_le_one hden, Complex.sq_norm, Complex.sq_norm] at hI
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add,
    add_zero, zero_sub] at hI
  linarith

private lemma not_theta_tendsto_zero {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hne : θ ≠ 1)
    {R : ℂ → ℂ} (hR : ∀ z : ℂ, 1 - (θ : ℂ) * z ≠ 0 →
      R z = (1 + ((1 - θ : ℝ) : ℂ) * z) / (1 - (θ : ℂ) * z)) :
    ¬ Filter.Tendsto R (Bornology.cobounded ℂ) (𝓝 0) := by
  intro htend
  have hθ_pos : 0 < θ := by linarith
  have hnat : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ))
      Filter.atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hcast : (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℂ)‖) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) := by
      funext n; exact Complex.norm_natCast (n + 1)
    rw [hcast]
    exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have hseq : Filter.Tendsto (fun n : ℕ ↦ -((n + 1 : ℕ) : ℂ))
      Filter.atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hcast : (fun n : ℕ ↦ ‖-((n + 1 : ℕ) : ℂ)‖) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) := by
      funext n; rw [norm_neg, Complex.norm_natCast]
    rw [hcast]
    exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ R (-((n + 1 : ℕ) : ℂ))) Filter.atTop (𝓝 0) :=
    htend.comp hseq
  have hval : Filter.Tendsto (fun n : ℕ ↦ R (-((n + 1 : ℕ) : ℂ))) Filter.atTop
      (𝓝 (((θ - 1 : ℝ) : ℂ) / (θ : ℂ))) := by
    have hformula : ∀ n : ℕ, R (-((n + 1 : ℕ) : ℂ)) =
        (((n + 1 : ℕ) : ℂ)⁻¹ - ((1 - θ : ℝ) : ℂ)) / (((n + 1 : ℕ) : ℂ)⁻¹ + (θ : ℂ)) :=
      fun n ↦ by
        have hne' : 1 - (θ : ℂ) * (-((n + 1 : ℕ) : ℂ)) ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.neg_re, Complex.natCast_re, Complex.zero_re] at hre
          nlinarith [Nat.cast_nonneg (α := ℝ) (n + 1)]
        rw [hR _ hne']
        have hnC : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        field_simp [hnC]
        push_cast
        ring
    simp_rw [hformula]
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) Filter.atTop (𝓝 0) :=
      Filter.tendsto_inv₀_cobounded.comp hnat
    have hdiv := (hinv.sub_const (((1 - θ : ℝ) : ℂ))).div (hinv.add_const (θ : ℂ))
      (by simpa using hθ_pos.ne')
    convert hdiv using 2
    push_cast; ring
  have heq : (0 : ℂ) = ((θ - 1 : ℝ) : ℂ) / (θ : ℂ) := tendsto_nhds_unique hlim hval
  have hre : ((θ - 1 : ℝ) : ℂ) = 0 := by
    have hmul := congrArg (· * (θ : ℂ)) heq
    rw [zero_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hθ_pos.ne')] at hmul
    exact hmul.symm
  have hreal : θ - 1 = 0 := Complex.ofReal_eq_zero.mp hre
  exact hne (sub_eq_zero.mp hreal)

/-- The inner $\theta$-method is $A$-stable iff $\theta \ge 1/2$. -/
theorem innerThetaTableau_isAStable_iff {θ : ℝ} :
    (innerThetaTableau θ).IsAStable ↔ 1 / 2 ≤ θ := by
  constructor
  · intro hA
    by_contra hlt
    push Not at hlt
    apply not_theta_isAStable_of_lt_half hlt
    intro z hz
    obtain ⟨hdet, hnorm⟩ := hA z hz
    rw [det_innerThetaTableau_stabilityPencil] at hdet
    rw [innerThetaTableau_stabilityFunction hdet] at hnorm
    exact ⟨hdet, hnorm⟩
  · intro hθ
    rw [isAStable_iff]
    intro z hz
    obtain ⟨hne, hnorm⟩ := theta_norm_ratio_le_one hθ z hz
    refine ⟨?_, ?_⟩
    · rw [det_innerThetaTableau_stabilityPencil]; exact hne
    · rw [innerThetaTableau_stabilityFunction hne]; exact hnorm

/-- The outer $\theta$-method is $A$-stable iff $\theta \ge 1/2$. -/
theorem outerThetaTableau_isAStable_iff {θ : ℝ} :
    (outerThetaTableau θ).IsAStable ↔ 1 / 2 ≤ θ := by
  constructor
  · intro hA
    by_contra hlt
    push Not at hlt
    apply not_theta_isAStable_of_lt_half hlt
    intro z hz
    obtain ⟨hdet, hnorm⟩ := hA z hz
    rw [det_outerThetaTableau_stabilityPencil] at hdet
    rw [outerThetaTableau_stabilityFunction hdet] at hnorm
    exact ⟨hdet, hnorm⟩
  · intro hθ
    rw [isAStable_iff]
    intro z hz
    obtain ⟨hne, hnorm⟩ := theta_norm_ratio_le_one hθ z hz
    refine ⟨?_, ?_⟩
    · rw [det_outerThetaTableau_stabilityPencil]; exact hne
    · rw [outerThetaTableau_stabilityFunction hne]; exact hnorm

/-- The inner $\theta$-method is $L$-stable iff $\theta = 1$ (backward Euler). -/
theorem innerThetaTableau_isLStable_iff {θ : ℝ} :
    (innerThetaTableau θ).IsLStable ↔ θ = 1 := by
  constructor
  · intro ⟨hA, hT⟩
    have hθ : 1 / 2 ≤ θ := innerThetaTableau_isAStable_iff.mp hA
    by_contra hne
    exact not_theta_tendsto_zero hθ hne
      (fun z hz ↦ innerThetaTableau_stabilityFunction hz) hT
  · rintro rfl
    rw [innerThetaTableau_one]
    exact backwardEulerTableau_isLStable

/-- The outer $\theta$-method is $L$-stable iff $\theta = 1$ (backward Euler). -/
theorem outerThetaTableau_isLStable_iff {θ : ℝ} :
    (outerThetaTableau θ).IsLStable ↔ θ = 1 := by
  constructor
  · intro ⟨hA, hT⟩
    have hθ : 1 / 2 ≤ θ := outerThetaTableau_isAStable_iff.mp hA
    by_contra hne
    exact not_theta_tendsto_zero hθ hne
      (fun z hz ↦ outerThetaTableau_stabilityFunction hz) hT
  · rintro rfl
    refine ⟨outerThetaTableau_isAStable_iff.mpr (by norm_num), ?_⟩
    have hR : (outerThetaTableau 1).stabilityFunction =
        backwardEulerTableau.stabilityFunction := by
      funext z
      by_cases hz : (1 : ℂ) - z = 0
      · have hd1 : ((outerThetaTableau 1).stabilityPencil z).det = 0 := by
          rw [det_outerThetaTableau_stabilityPencil]; simpa using hz
        have hd2 : (backwardEulerTableau.stabilityPencil z).det = 0 := by
          rw [det_backwardEulerTableau_stabilityPencil]; exact hz
        rw [stabilityFunction_of_det_eq_zero _ hd1, stabilityFunction_of_det_eq_zero _ hd2]
      · have hz1 : z ≠ 1 := fun h ↦ hz (by rw [h, sub_self])
        rw [outerThetaTableau_stabilityFunction (by simpa using hz),
          backwardEulerTableau_stabilityFunction hz1]
        simp [one_div]
    rw [hR]
    exact backwardEulerTableau_isLStable.2

/-- The outer $\theta$-method is not symplectic for $\theta = 1/2$ (trapezoidal rule). -/
theorem not_outerThetaTableau_half_isSymplecticTableau :
    ¬ (outerThetaTableau (1 / 2)).IsSymplecticTableau := by
  rw [isSymplecticTableau_iff_forall]
  intro h
  have h00 := h 0 0
  simp at h00
  norm_num at h00

end ThetaMethods

end ButcherTableau
