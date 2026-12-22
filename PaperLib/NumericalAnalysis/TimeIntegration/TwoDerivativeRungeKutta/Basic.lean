module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Two-Derivative Runge–Kutta Tableaus, Order Conditions, and Stage Solvability

Two-derivative Runge–Kutta (TDRK) Butcher tableaus `(A^{(1)}, A^{(2)}, b^{(1)}, b^{(2)}, c)` on
`s` stages, structural predicates (node consistency, explicitness, diagonal implicitness,
unit-interval abscissae, explicit zero stage, global stiff accuracy), quadrature and stage order
conditions together with polynomial and Banach-valued integral exactness characterizations,
Banach-space Taylor remainder bounds, stage/quadrature operators, Banach contraction stage
solvability, and canonical standard Lean axioms tableau witnesses.

## Main declarations (in `namespace NumericalAnalysis`)

- `TwoDerivativeButcherTableau`: `s`-stage two-derivative Butcher tableau with coefficient matrices
  `matrix1`, `matrix2`, weight vectors `weights1`, `weights2`, and abscissae `nodes`.
- `TwoDerivativeButcherTableau.IsNodeConsistent`, `TwoDerivativeButcherTableau.IsExplicit`,
  `TwoDerivativeButcherTableau.IsDiagonallyImplicit`,
  `TwoDerivativeButcherTableau.IsExplicit.isDiagonallyImplicit`,
  `TwoDerivativeButcherTableau.IsInUnitInterval`,
  `TwoDerivativeButcherTableau.IsExplicitStageZero`,
  `TwoDerivativeButcherTableau.IsGloballyStifflyAccurate`: structural tableau predicates.
- `TwoDerivativeButcherTableau.HasQuadratureOrder`,
  `TwoDerivativeButcherTableau.HasRowStageOrder`, `TwoDerivativeButcherTableau.HasStageOrder`,
  `TwoDerivativeButcherTableau.HasQuadratureOrder.mono`,
  `TwoDerivativeButcherTableau.HasRowStageOrder.mono`,
  `TwoDerivativeButcherTableau.HasStageOrder.mono`,
  `TwoDerivativeButcherTableau.HasStageOrder.isNodeConsistent`,
  `TwoDerivativeButcherTableau.hasStageOrder_one_iff_isNodeConsistent`,
  `TwoDerivativeButcherTableau.HasStageOrder.hasQuadratureOrder_of_isGloballyStifflyAccurate`,
  `TwoDerivativeButcherTableau.hasQuadratureOrder_iff_poly`,
  `TwoDerivativeButcherTableau.hasRowStageOrder_iff_poly`,
  `TwoDerivativeButcherTableau.hasStageOrder_iff_poly`: two-derivative quadrature and stage order
  conditions and polynomial exactness equivalences.
- `TwoDerivativeButcherTableau.rowSumNorm1`, `TwoDerivativeButcherTableau.rowSumNorm2`,
  `TwoDerivativeButcherTableau.weightNorm1`, `TwoDerivativeButcherTableau.weightNorm2`,
  `TwoDerivativeButcherTableau.sum_abs_matrix1_le_rowSumNorm1`,
  `TwoDerivativeButcherTableau.sum_abs_matrix2_le_rowSumNorm2`: matrix row-sum and weight norms.
- `TwoDerivativeButcherTableau.quadRule`, `TwoDerivativeButcherTableau.quadOut`,
  `TwoDerivativeButcherTableau.stageMap`, `TwoDerivativeButcherTableau.stageOut`,
  `TwoDerivativeButcherTableau.IsStageSolution`, `TwoDerivativeButcherTableau.quadRule_sub`,
  `TwoDerivativeButcherTableau.quadOut_sub`, `TwoDerivativeButcherTableau.norm_quadRule_le`,
  `TwoDerivativeButcherTableau.norm_quadOut_le`,
  `TwoDerivativeButcherTableau.stageOut_eq_last_of_isStageSolution`,
  `TwoDerivativeButcherTableau.stageMap_zero_eq_of_isExplicitStageZero`,
  `TwoDerivativeButcherTableau.stageMap_comp_eq_add_quadRule`,
  `TwoDerivativeButcherTableau.stageOut_comp_eq_add_quadOut`,
  `TwoDerivativeButcherTableau.quadOut_smul_poly`,
  `TwoDerivativeButcherTableau.quadRule_smul_poly_of_hasRowStageOrder`,
  `TwoDerivativeButcherTableau.quadRule_smul_poly`: quadrature/stage operators, algebraic
  identities, norm bounds, and Banach-valued polynomial exactness.
- `norm_sub_taylorWithinEval_le_abs`: Banach-space Lagrange-form Taylor remainder estimate.
- `TwoDerivativeButcherTableau.contractingWith_stageMap`, `TwoDerivativeButcherTableau.stages`,
  `TwoDerivativeButcherTableau.isStageSolution_stages`,
  `TwoDerivativeButcherTableau.stageMap_stages`, `TwoDerivativeButcherTableau.stages_apply_eq`,
  `TwoDerivativeButcherTableau.eq_stages_of_isStageSolution`,
  `TwoDerivativeButcherTableau.existsUnique_isStageSolution`,
  `TwoDerivativeButcherTableau.norm_stages_sub_le`, `TwoDerivativeButcherTableau.tdrkStep`,
  `TwoDerivativeButcherTableau.norm_tdrkStep_sub_le`: Banach contraction stage solvability and
  one-step Lipschitz stability.
- `tdrkForwardEulerTableau`, `tdrkTaylorTwoTableau`, `tdrkLobattoHermite4Tableau` and their order,
  structural, and sharpness witness lemmas.

## References

* Jochen Schütz, David C. Seal, Jonas Zeifang, *Parallel-in-time high-order multiderivative IMEX
  solvers*, arXiv:2101.07846 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace NumericalAnalysis

/-- An `s`-stage two-derivative Runge–Kutta Butcher tableau
`(A^{(1)}, A^{(2)}, b^{(1)}, b^{(2)}, c)` with first- and second-derivative stage matrices, output
weights, and stage nodes. -/
@[ext]
structure TwoDerivativeButcherTableau (s : ℕ) where
  /-- The `s × s` first-derivative stage coefficient matrix `A^{(1)} = (a^{(1)}_{ij})`. -/
  matrix1 : Matrix (Fin s) (Fin s) ℝ
  /-- The `s × s` second-derivative stage coefficient matrix `A^{(2)} = (a^{(2)}_{ij})`. -/
  matrix2 : Matrix (Fin s) (Fin s) ℝ
  /-- The `s`-component first-derivative quadrature weight vector `b^{(1)}`. -/
  weights1 : Fin s → ℝ
  /-- The `s`-component second-derivative quadrature weight vector `b^{(2)}`. -/
  weights2 : Fin s → ℝ
  /-- The `s`-component stage abscissa (node) vector `c`. -/
  nodes : Fin s → ℝ

namespace TwoDerivativeButcherTableau

/-! ### Structural Predicates and Order Conditions -/

section Predicates
variable {s : ℕ}

/-- A two-derivative Butcher tableau `T` is node-consistent if `c_i = ∑_j a^{(1)}_{ij}` for
every stage `i : Fin s`. -/
@[expose] def IsNodeConsistent (T : TwoDerivativeButcherTableau s) : Prop :=
  ∀ i : Fin s, T.nodes i = ∑ j : Fin s, T.matrix1 i j

/-- Definitional equality unfolding `IsNodeConsistent`. -/
lemma isNodeConsistent_def (T : TwoDerivativeButcherTableau s) :
    T.IsNodeConsistent = ∀ i : Fin s, T.nodes i = ∑ j : Fin s, T.matrix1 i j := rfl

/-- Characterization of `IsNodeConsistent` via first-derivative matrix row sums. -/
@[grind =] lemma isNodeConsistent_iff {T : TwoDerivativeButcherTableau s} :
    T.IsNodeConsistent ↔ ∀ i : Fin s, T.nodes i = ∑ j : Fin s, T.matrix1 i j := Iff.rfl

/-- A two-derivative Butcher tableau `T` is explicit if both `A^{(1)}` and `A^{(2)}` are
strictly lower-triangular (`a^{(1)}_{ij} = a^{(2)}_{ij} = 0` whenever `i ≤ j`). -/
@[expose] def IsExplicit (T : TwoDerivativeButcherTableau s) : Prop :=
  ∀ i j : Fin s, i ≤ j → T.matrix1 i j = 0 ∧ T.matrix2 i j = 0

/-- Definitional equality unfolding `IsExplicit`. -/
lemma isExplicit_def (T : TwoDerivativeButcherTableau s) :
    T.IsExplicit = ∀ i j : Fin s, i ≤ j → T.matrix1 i j = 0 ∧ T.matrix2 i j = 0 := rfl

/-- Characterization of `IsExplicit` as strict lower-triangularity of both stage matrices. -/
@[grind =] lemma isExplicit_iff {T : TwoDerivativeButcherTableau s} :
    T.IsExplicit ↔ ∀ i j : Fin s, i ≤ j → T.matrix1 i j = 0 ∧ T.matrix2 i j = 0 := Iff.rfl

/-- A two-derivative Butcher tableau `T` is diagonally implicit if both `A^{(1)}` and `A^{(2)}`
are lower-triangular (`a^{(1)}_{ij} = a^{(2)}_{ij} = 0` whenever `i < j`). -/
@[expose] def IsDiagonallyImplicit (T : TwoDerivativeButcherTableau s) : Prop :=
  ∀ i j : Fin s, i < j → T.matrix1 i j = 0 ∧ T.matrix2 i j = 0

/-- Definitional equality unfolding `IsDiagonallyImplicit`. -/
lemma isDiagonallyImplicit_def (T : TwoDerivativeButcherTableau s) :
    T.IsDiagonallyImplicit = ∀ i j : Fin s, i < j → T.matrix1 i j = 0 ∧ T.matrix2 i j = 0 := rfl

/-- Characterization of `IsDiagonallyImplicit` as lower-triangularity of both stage matrices. -/
@[grind =] lemma isDiagonallyImplicit_iff {T : TwoDerivativeButcherTableau s} :
    T.IsDiagonallyImplicit ↔ ∀ i j : Fin s, i < j → T.matrix1 i j = 0 ∧ T.matrix2 i j = 0 :=
  Iff.rfl

/-- Every explicit two-derivative Butcher tableau is diagonally implicit. -/
theorem IsExplicit.isDiagonallyImplicit {T : TwoDerivativeButcherTableau s} (h : T.IsExplicit) :
    T.IsDiagonallyImplicit := fun i j hij ↦ h i j hij.le

/-- A two-derivative Butcher tableau `T` has unit-interval nodes if `c_i ∈ [0, 1]` for every
stage `i : Fin s`. -/
@[expose] def IsInUnitInterval (T : TwoDerivativeButcherTableau s) : Prop :=
  ∀ i : Fin s, T.nodes i ∈ Set.Icc (0 : ℝ) 1

/-- Definitional equality unfolding `IsInUnitInterval`. -/
lemma isInUnitInterval_def (T : TwoDerivativeButcherTableau s) :
    T.IsInUnitInterval = ∀ i : Fin s, T.nodes i ∈ Set.Icc (0 : ℝ) 1 := rfl

/-- Characterization of `IsInUnitInterval` via `T.nodes i ∈ Set.Icc 0 1`. -/
@[grind =] lemma isInUnitInterval_iff {T : TwoDerivativeButcherTableau s} :
    T.IsInUnitInterval ↔ ∀ i : Fin s, T.nodes i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- An `(s + 1)`-stage two-derivative Butcher tableau has an explicit zero stage if `c_0 = 0` and
row `0` vanishes in both `A^{(1)}` and `A^{(2)}`. -/
@[expose] def IsExplicitStageZero {s : ℕ} (T : TwoDerivativeButcherTableau (s + 1)) : Prop :=
  T.nodes 0 = 0 ∧ ∀ j : Fin (s + 1), T.matrix1 0 j = 0 ∧ T.matrix2 0 j = 0

/-- Definitional equality unfolding `IsExplicitStageZero`. -/
lemma isExplicitStageZero_def {s : ℕ} (T : TwoDerivativeButcherTableau (s + 1)) :
    T.IsExplicitStageZero =
      (T.nodes 0 = 0 ∧ ∀ j : Fin (s + 1), T.matrix1 0 j = 0 ∧ T.matrix2 0 j = 0) := rfl

/-- Characterization of `IsExplicitStageZero`. -/
@[grind =] lemma isExplicitStageZero_iff {s : ℕ} {T : TwoDerivativeButcherTableau (s + 1)} :
    T.IsExplicitStageZero ↔
      T.nodes 0 = 0 ∧ ∀ j : Fin (s + 1), T.matrix1 0 j = 0 ∧ T.matrix2 0 j = 0 := Iff.rfl

/-- An `(s + 1)`-stage two-derivative Butcher tableau is globally stiffly accurate (FSAL) if its
weight vectors `b^{(1)}, b^{(2)}` coincide with the terminal rows of `A^{(1)}, A^{(2)}`. -/
@[expose] def IsGloballyStifflyAccurate {s : ℕ} (T : TwoDerivativeButcherTableau (s + 1)) : Prop :=
  ∀ j : Fin (s + 1),
    T.weights1 j = T.matrix1 (Fin.last s) j ∧ T.weights2 j = T.matrix2 (Fin.last s) j

/-- Definitional equality unfolding `IsGloballyStifflyAccurate`. -/
lemma isGloballyStifflyAccurate_def {s : ℕ} (T : TwoDerivativeButcherTableau (s + 1)) :
    T.IsGloballyStifflyAccurate = ∀ j : Fin (s + 1),
      T.weights1 j = T.matrix1 (Fin.last s) j ∧ T.weights2 j = T.matrix2 (Fin.last s) j := rfl

/-- Characterization of `IsGloballyStifflyAccurate` via terminal matrix rows. -/
@[grind =] lemma isGloballyStifflyAccurate_iff {s : ℕ}
    {T : TwoDerivativeButcherTableau (s + 1)} :
    T.IsGloballyStifflyAccurate ↔ ∀ j : Fin (s + 1),
      T.weights1 j = T.matrix1 (Fin.last s) j ∧ T.weights2 j = T.matrix2 (Fin.last s) j :=
  Iff.rfl

end Predicates

section OrderConditions
variable {s : ℕ}

/-- Two-derivative quadrature order `p`: for every `1 ≤ m ≤ p`,
`∑_j b^{(1)}_j c_j^{m-1} + (m - 1) ∑_j b^{(2)}_j c_j^{m-2} = m⁻¹`. -/
@[expose] def HasQuadratureOrder (T : TwoDerivativeButcherTableau s) (p : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ p →
    (∑ j : Fin s, T.weights1 j * T.nodes j ^ (m - 1)) +
      ((m : ℝ) - 1) * (∑ j : Fin s, T.weights2 j * T.nodes j ^ (m - 2)) = (m : ℝ)⁻¹

/-- Definitional equality unfolding `HasQuadratureOrder`. -/
lemma hasQuadratureOrder_def (T : TwoDerivativeButcherTableau s) (p : ℕ) :
    T.HasQuadratureOrder p = ∀ m : ℕ, 1 ≤ m → m ≤ p →
      (∑ j : Fin s, T.weights1 j * T.nodes j ^ (m - 1)) +
        ((m : ℝ) - 1) * (∑ j : Fin s, T.weights2 j * T.nodes j ^ (m - 2)) = (m : ℝ)⁻¹ := rfl

/-- Characterization of `HasQuadratureOrder`. -/
@[grind =] lemma hasQuadratureOrder_iff {T : TwoDerivativeButcherTableau s} {p : ℕ} :
    T.HasQuadratureOrder p ↔ ∀ m : ℕ, 1 ≤ m → m ≤ p →
      (∑ j : Fin s, T.weights1 j * T.nodes j ^ (m - 1)) +
        ((m : ℝ) - 1) * (∑ j : Fin s, T.weights2 j * T.nodes j ^ (m - 2)) = (m : ℝ)⁻¹ :=
  Iff.rfl

/-- Row-wise two-derivative stage order `p` at stage `i : Fin s`: for every `1 ≤ m ≤ p`,
`∑_j a^{(1)}_{ij} c_j^{m-1} + (m - 1) ∑_j a^{(2)}_{ij} c_j^{m-2} = c_i^m / m`. -/
@[expose] def HasRowStageOrder (T : TwoDerivativeButcherTableau s) (i : Fin s) (p : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ p →
    (∑ j : Fin s, T.matrix1 i j * T.nodes j ^ (m - 1)) +
      ((m : ℝ) - 1) * (∑ j : Fin s, T.matrix2 i j * T.nodes j ^ (m - 2)) = T.nodes i ^ m / m

/-- Definitional equality unfolding `HasRowStageOrder`. -/
lemma hasRowStageOrder_def (T : TwoDerivativeButcherTableau s) (i : Fin s) (p : ℕ) :
    T.HasRowStageOrder i p = ∀ m : ℕ, 1 ≤ m → m ≤ p →
      (∑ j : Fin s, T.matrix1 i j * T.nodes j ^ (m - 1)) +
        ((m : ℝ) - 1) * (∑ j : Fin s, T.matrix2 i j * T.nodes j ^ (m - 2)) =
          T.nodes i ^ m / m := rfl

/-- Characterization of `HasRowStageOrder`. -/
@[grind =] lemma hasRowStageOrder_iff {T : TwoDerivativeButcherTableau s} {i : Fin s} {p : ℕ} :
    T.HasRowStageOrder i p ↔ ∀ m : ℕ, 1 ≤ m → m ≤ p →
      (∑ j : Fin s, T.matrix1 i j * T.nodes j ^ (m - 1)) +
        ((m : ℝ) - 1) * (∑ j : Fin s, T.matrix2 i j * T.nodes j ^ (m - 2)) =
          T.nodes i ^ m / m := Iff.rfl

/-- Two-derivative stage order `p`: for every stage `i : Fin s` and `1 ≤ m ≤ p`,
`∑_j a^{(1)}_{ij} c_j^{m-1} + (m - 1) ∑_j a^{(2)}_{ij} c_j^{m-2} = c_i^m / m`. -/
@[expose] def HasStageOrder (T : TwoDerivativeButcherTableau s) (p : ℕ) : Prop :=
  ∀ i : Fin s, ∀ m : ℕ, 1 ≤ m → m ≤ p →
    (∑ j : Fin s, T.matrix1 i j * T.nodes j ^ (m - 1)) +
      ((m : ℝ) - 1) * (∑ j : Fin s, T.matrix2 i j * T.nodes j ^ (m - 2)) = T.nodes i ^ m / m

/-- Definitional equality unfolding `HasStageOrder`. -/
lemma hasStageOrder_def (T : TwoDerivativeButcherTableau s) (p : ℕ) :
    T.HasStageOrder p = ∀ i : Fin s, ∀ m : ℕ, 1 ≤ m → m ≤ p →
      (∑ j : Fin s, T.matrix1 i j * T.nodes j ^ (m - 1)) +
        ((m : ℝ) - 1) * (∑ j : Fin s, T.matrix2 i j * T.nodes j ^ (m - 2)) =
          T.nodes i ^ m / m := rfl

/-- Characterization of `HasStageOrder`. -/
@[grind =] lemma hasStageOrder_iff {T : TwoDerivativeButcherTableau s} {p : ℕ} :
    T.HasStageOrder p ↔ ∀ i : Fin s, ∀ m : ℕ, 1 ≤ m → m ≤ p →
      (∑ j : Fin s, T.matrix1 i j * T.nodes j ^ (m - 1)) +
        ((m : ℝ) - 1) * (∑ j : Fin s, T.matrix2 i j * T.nodes j ^ (m - 2)) =
          T.nodes i ^ m / m := Iff.rfl

/-- Quadrature order is downward-monotone in `p`. -/
theorem HasQuadratureOrder.mono {T : TwoDerivativeButcherTableau s} {p q : ℕ}
    (h : T.HasQuadratureOrder p) (hqp : q ≤ p) : T.HasQuadratureOrder q :=
  fun m hm1 hmq ↦ h m hm1 (hmq.trans hqp)

/-- Row-wise stage order is downward-monotone in `p`. -/
theorem HasRowStageOrder.mono {T : TwoDerivativeButcherTableau s} {i : Fin s} {p q : ℕ}
    (h : T.HasRowStageOrder i p) (hqp : q ≤ p) : T.HasRowStageOrder i q :=
  fun m hm1 hmq ↦ h m hm1 (hmq.trans hqp)

/-- Stage order is downward-monotone in `p`. -/
theorem HasStageOrder.mono {T : TwoDerivativeButcherTableau s} {p q : ℕ}
    (h : T.HasStageOrder p) (hqp : q ≤ p) : T.HasStageOrder q :=
  fun i m hm1 hmq ↦ h i m hm1 (hmq.trans hqp)

/-- Stage order `p ≥ 1` implies node consistency `c_i = ∑_j a^{(1)}_{ij}`. -/
theorem HasStageOrder.isNodeConsistent {T : TwoDerivativeButcherTableau s} {p : ℕ}
    (h : T.HasStageOrder p) (hp : 1 ≤ p) : T.IsNodeConsistent := fun i ↦ by
  simpa using (h i 1 le_rfl hp).symm

/-- Stage order `1` is equivalent to node consistency. -/
theorem hasStageOrder_one_iff_isNodeConsistent {T : TwoDerivativeButcherTableau s} :
    T.HasStageOrder 1 ↔ T.IsNodeConsistent := by
  refine ⟨fun h ↦ h.isNodeConsistent le_rfl, fun h i m hm1 hmp ↦ ?_⟩
  have hm : m = 1 := by omega
  subst hm
  simpa using (h i).symm

/-- For a globally stiffly accurate `(s + 1)`-stage tableau with `c_s = 1`, stage order `p`
implies quadrature order `p`. -/
theorem HasStageOrder.hasQuadratureOrder_of_isGloballyStifflyAccurate {s : ℕ}
    {T : TwoDerivativeButcherTableau (s + 1)} {p : ℕ} (hS : T.HasStageOrder p)
    (hGSA : T.IsGloballyStifflyAccurate) (hc : T.nodes (Fin.last s) = 1) :
    T.HasQuadratureOrder p := by
  intro m hm1 hmp
  have hlast := hS (Fin.last s) m hm1 hmp
  have h1 : (∑ j : Fin (s + 1), T.weights1 j * T.nodes j ^ (m - 1)) =
      ∑ j : Fin (s + 1), T.matrix1 (Fin.last s) j * T.nodes j ^ (m - 1) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [(hGSA j).1]
  have h2 : (∑ j : Fin (s + 1), T.weights2 j * T.nodes j ^ (m - 2)) =
      ∑ j : Fin (s + 1), T.matrix2 (Fin.last s) j * T.nodes j ^ (m - 2) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [(hGSA j).2]
  rw [h1, h2, hlast, hc, one_pow, one_div]

private lemma sum_mul_derivative_X_pow_eval (w₂ nodes : Fin s → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ j : Fin s, w₂ j * (Polynomial.X ^ (m - 1) : ℝ[X]).derivative.eval (nodes j)) =
      ((m : ℝ) - 1) * (∑ j : Fin s, w₂ j * nodes j ^ (m - 2)) := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · simp
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, m = r + 2 := ⟨m - 2, by omega⟩
    have hm1_eq : m - 1 = r + 1 := by omega
    have hm2_eq : m - 2 = r := by omega
    have hm_cast : ((m : ℝ) - 1) = (r : ℝ) + 1 := by
      rw [hr]
      push_cast
      ring
    rw [hm1_eq, hm2_eq, hm_cast]
    simp only [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma quadPair_order_iff_poly (w₁ w₂ nodes : Fin s → ℝ) (c : ℝ) (p : ℕ) :
    (∀ m : ℕ, 1 ≤ m → m ≤ p →
      (∑ j : Fin s, w₁ j * nodes j ^ (m - 1)) +
        ((m : ℝ) - 1) * (∑ j : Fin s, w₂ j * nodes j ^ (m - 2)) = c ^ m / m) ↔
      ∀ q : ℝ[X], q.natDegree < p →
        (∑ j : Fin s, w₁ j * q.eval (nodes j)) +
          (∑ j : Fin s, w₂ j * q.derivative.eval (nodes j)) =
        ∫ τ in (0 : ℝ)..c, q.eval τ := by
  constructor
  · intro hm q hq
    have hexp : q = ∑ k ∈ Finset.range p, Polynomial.C (q.coeff k) * Polynomial.X ^ k := by
      simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' q p hq
    have hev (x : ℝ) : q.eval x = ∑ k ∈ Finset.range p, q.coeff k * x ^ k :=
      Polynomial.eval_eq_sum_range' hq x
    have hderiv (x : ℝ) : q.derivative.eval x =
        ∑ k ∈ Finset.range p, q.coeff k * (Polynomial.X ^ k : ℝ[X]).derivative.eval x := by
      conv_lhs => rw [hexp, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    have hint : (∫ τ in (0 : ℝ)..c, q.eval τ) =
        ∑ k ∈ Finset.range p, q.coeff k * (c ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
      simp_rw [hev]
      rw [intervalIntegral.integral_finsetSum (f := fun k τ ↦ q.coeff k * τ ^ k) fun k _ ↦
        (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 c]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
        sub_zero, Nat.cast_add, Nat.cast_one]
    have hlhs : (∑ j : Fin s, w₁ j * q.eval (nodes j)) +
        (∑ j : Fin s, w₂ j * q.derivative.eval (nodes j)) =
        ∑ k ∈ Finset.range p, q.coeff k *
          ((∑ j : Fin s, w₁ j * nodes j ^ k) +
            ∑ j : Fin s, w₂ j * (Polynomial.X ^ k : ℝ[X]).derivative.eval (nodes j)) := by
      simp_rw [hev, hderiv, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.range p),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs, hint]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hkp : k + 1 ≤ p := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hmon := hm (k + 1) hk1 hkp
    have hder := sum_mul_derivative_X_pow_eval w₂ nodes hk1
    simp only [Nat.add_sub_cancel] at hmon hder
    rw [hder, hmon]
  · intro hpoly m hm1 hmp
    have hdeg : (Polynomial.X ^ (m - 1) : ℝ[X]).natDegree < p := by
      rw [Polynomial.natDegree_X_pow]; omega
    have hspec := hpoly (Polynomial.X ^ (m - 1)) hdeg
    have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    have hint : (∫ τ in (0 : ℝ)..c, (Polynomial.X ^ (m - 1) : ℝ[X]).eval τ) = c ^ m / m := by
      simp only [Polynomial.eval_pow, Polynomial.eval_X, integral_pow, hm_sub,
        zero_pow (by omega : m ≠ 0), sub_zero]
      have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm_sub
      rw [hm_cast]
    rw [sum_mul_derivative_X_pow_eval w₂ nodes hm1, hint] at hspec
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using hspec

/-- Polynomial exactness characterization of quadrature order `p`: `T.HasQuadratureOrder p` iff
the quadrature rule integrates every polynomial `q` with `q.natDegree < p` (pairing `q` with `q'`)
exactly over `[0, 1]`. -/
theorem hasQuadratureOrder_iff_poly {T : TwoDerivativeButcherTableau s} {p : ℕ} :
    T.HasQuadratureOrder p ↔
      ∀ q : ℝ[X], q.natDegree < p →
        (∑ j : Fin s, T.weights1 j * q.eval (T.nodes j)) +
          (∑ j : Fin s, T.weights2 j * q.derivative.eval (T.nodes j)) =
        ∫ τ in (0 : ℝ)..1, q.eval τ := by
  simpa [HasQuadratureOrder, one_pow, one_div] using
    quadPair_order_iff_poly T.weights1 T.weights2 T.nodes 1 p

/-- Polynomial exactness characterization of row-wise stage order `p`: `T.HasRowStageOrder i p`
iff stage row `i` integrates every polynomial `q` with `q.natDegree < p` (pairing `q` with `q'`)
exactly over `[0, c_i]`. -/
theorem hasRowStageOrder_iff_poly {T : TwoDerivativeButcherTableau s} {i : Fin s} {p : ℕ} :
    T.HasRowStageOrder i p ↔
      ∀ q : ℝ[X], q.natDegree < p →
        (∑ j : Fin s, T.matrix1 i j * q.eval (T.nodes j)) +
          (∑ j : Fin s, T.matrix2 i j * q.derivative.eval (T.nodes j)) =
        ∫ τ in (0 : ℝ)..T.nodes i, q.eval τ :=
  quadPair_order_iff_poly (T.matrix1 i) (T.matrix2 i) T.nodes (T.nodes i) p

/-- Polynomial exactness characterization of stage order `p`: `T.HasStageOrder p` iff every stage
row `i` integrates every polynomial `q` with `q.natDegree < p` (pairing `q` with `q'`) exactly
over `[0, c_i]`. -/
theorem hasStageOrder_iff_poly {T : TwoDerivativeButcherTableau s} {p : ℕ} :
    T.HasStageOrder p ↔
      ∀ i : Fin s, ∀ q : ℝ[X], q.natDegree < p →
        (∑ j : Fin s, T.matrix1 i j * q.eval (T.nodes j)) +
          (∑ j : Fin s, T.matrix2 i j * q.derivative.eval (T.nodes j)) =
        ∫ τ in (0 : ℝ)..T.nodes i, q.eval τ := by
  simp only [HasStageOrder]
  exact forall_congr' fun i ↦ quadPair_order_iff_poly (T.matrix1 i) (T.matrix2 i) T.nodes
    (T.nodes i) p

end OrderConditions

/-! ### Tableau Norms -/

section Norms
variable {s : ℕ}

/-- The `ℓ^∞` row-sum norm `‖A^{(1)}‖_∞ = max_i ∑_j |a^{(1)}_{ij}|` (`0` when `s = 0`). -/
@[expose] noncomputable def rowSumNorm1 (T : TwoDerivativeButcherTableau s) : ℝ :=
  ↑(Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.matrix1 i j‖₊)

/-- Definitional unfolding of `rowSumNorm1`. -/
lemma rowSumNorm1_def (T : TwoDerivativeButcherTableau s) :
    T.rowSumNorm1 = ↑(Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.matrix1 i j‖₊) := rfl

/-- The first-derivative row-sum matrix norm is non-negative. -/
theorem rowSumNorm1_nonneg (T : TwoDerivativeButcherTableau s) : 0 ≤ T.rowSumNorm1 :=
  NNReal.coe_nonneg _

/-- The `ℓ^∞` row-sum norm `‖A^{(2)}‖_∞ = max_i ∑_j |a^{(2)}_{ij}|` (`0` when `s = 0`). -/
@[expose] noncomputable def rowSumNorm2 (T : TwoDerivativeButcherTableau s) : ℝ :=
  ↑(Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.matrix2 i j‖₊)

/-- Definitional unfolding of `rowSumNorm2`. -/
lemma rowSumNorm2_def (T : TwoDerivativeButcherTableau s) :
    T.rowSumNorm2 = ↑(Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.matrix2 i j‖₊) := rfl

/-- The second-derivative row-sum matrix norm is non-negative. -/
theorem rowSumNorm2_nonneg (T : TwoDerivativeButcherTableau s) : 0 ≤ T.rowSumNorm2 :=
  NNReal.coe_nonneg _

private lemma sum_abs_le_sup_nnnorm (M : Matrix (Fin s) (Fin s) ℝ) (i : Fin s) :
    (∑ j : Fin s, |M i j|) ≤ ↑(Finset.univ.sup fun k : Fin s ↦ ∑ j : Fin s, ‖M k j‖₊) := by
  have hsup : ((∑ j : Fin s, ‖M i j‖₊ : NNReal) : ℝ) ≤
      ↑(Finset.univ.sup fun k : Fin s ↦ ∑ j : Fin s, ‖M k j‖₊) :=
    NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k : Fin s ↦ ∑ j : Fin s, ‖M k j‖₊) (Finset.mem_univ i))
  simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hsup

/-- Every row's absolute entry sum in `T.matrix1` is bounded above by `T.rowSumNorm1`. -/
theorem sum_abs_matrix1_le_rowSumNorm1 (T : TwoDerivativeButcherTableau s) (i : Fin s) :
    (∑ j : Fin s, |T.matrix1 i j|) ≤ T.rowSumNorm1 := sum_abs_le_sup_nnnorm T.matrix1 i

/-- Every row's absolute entry sum in `T.matrix2` is bounded above by `T.rowSumNorm2`. -/
theorem sum_abs_matrix2_le_rowSumNorm2 (T : TwoDerivativeButcherTableau s) (i : Fin s) :
    (∑ j : Fin s, |T.matrix2 i j|) ≤ T.rowSumNorm2 := sum_abs_le_sup_nnnorm T.matrix2 i

/-- The `ℓ^1` first-derivative weight norm `‖b^{(1)}‖_1 = ∑_i |b^{(1)}_i|`. -/
@[expose] noncomputable def weightNorm1 (T : TwoDerivativeButcherTableau s) : ℝ :=
  ∑ i : Fin s, |T.weights1 i|

/-- Definitional unfolding of `weightNorm1`. -/
lemma weightNorm1_def (T : TwoDerivativeButcherTableau s) :
    T.weightNorm1 = ∑ i : Fin s, |T.weights1 i| := rfl

/-- The first-derivative weight norm is non-negative. -/
theorem weightNorm1_nonneg (T : TwoDerivativeButcherTableau s) : 0 ≤ T.weightNorm1 :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (T.weights1 i)

/-- The `ℓ^1` second-derivative weight norm `‖b^{(2)}‖_1 = ∑_i |b^{(2)}_i|`. -/
@[expose] noncomputable def weightNorm2 (T : TwoDerivativeButcherTableau s) : ℝ :=
  ∑ i : Fin s, |T.weights2 i|

/-- Definitional unfolding of `weightNorm2`. -/
lemma weightNorm2_def (T : TwoDerivativeButcherTableau s) :
    T.weightNorm2 = ∑ i : Fin s, |T.weights2 i| := rfl

/-- The second-derivative weight norm is non-negative. -/
theorem weightNorm2_nonneg (T : TwoDerivativeButcherTableau s) : 0 ≤ T.weightNorm2 :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (T.weights2 i)

end Norms

/-! ### Quadrature and Stage Operators -/

section Operators

section Monoid
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The two-derivative internal quadrature rule
`dt • ∑_j a^{(1)}_{ij} • f(t₀ + dt * c_j) + dt^2 • ∑_j a^{(2)}_{ij} • g(t₀ + dt * c_j)`. -/
@[expose] def quadRule (T : TwoDerivativeButcherTableau s) (f g : ℝ → E) (t₀ dt : ℝ)
    (i : Fin s) : E :=
  dt • ∑ j : Fin s, T.matrix1 i j • f (t₀ + dt * T.nodes j) +
    dt ^ 2 • ∑ j : Fin s, T.matrix2 i j • g (t₀ + dt * T.nodes j)

/-- Definitional unfolding of `quadRule`. -/
lemma quadRule_def (T : TwoDerivativeButcherTableau s) (f g : ℝ → E) (t₀ dt : ℝ) :
    T.quadRule f g t₀ dt = fun i ↦
      dt • ∑ j : Fin s, T.matrix1 i j • f (t₀ + dt * T.nodes j) +
        dt ^ 2 • ∑ j : Fin s, T.matrix2 i j • g (t₀ + dt * T.nodes j) := rfl

@[simp, grind =] lemma quadRule_apply (T : TwoDerivativeButcherTableau s) (f g : ℝ → E)
    (t₀ dt : ℝ) (i : Fin s) :
    T.quadRule f g t₀ dt i =
      dt • ∑ j : Fin s, T.matrix1 i j • f (t₀ + dt * T.nodes j) +
        dt ^ 2 • ∑ j : Fin s, T.matrix2 i j • g (t₀ + dt * T.nodes j) := rfl

/-- Evaluating `quadRule` at step size `0` yields `0`. -/
theorem quadRule_zero_step (T : TwoDerivativeButcherTableau s) (f g : ℝ → E)
    (t₀ : ℝ) (i : Fin s) : T.quadRule f g t₀ 0 i = 0 := by simp [quadRule_apply]

/-- The two-derivative step quadrature rule
`dt • ∑_j b^{(1)}_j • f(t₀ + dt * c_j) + dt^2 • ∑_j b^{(2)}_j • g(t₀ + dt * c_j)`. -/
@[expose] def quadOut (T : TwoDerivativeButcherTableau s) (f g : ℝ → E) (t₀ dt : ℝ) : E :=
  dt • ∑ j : Fin s, T.weights1 j • f (t₀ + dt * T.nodes j) +
    dt ^ 2 • ∑ j : Fin s, T.weights2 j • g (t₀ + dt * T.nodes j)

/-- Definitional unfolding of `quadOut`. -/
lemma quadOut_def (T : TwoDerivativeButcherTableau s) (f g : ℝ → E) (t₀ : ℝ) :
    T.quadOut f g t₀ = fun dt ↦
      dt • ∑ j : Fin s, T.weights1 j • f (t₀ + dt * T.nodes j) +
        dt ^ 2 • ∑ j : Fin s, T.weights2 j • g (t₀ + dt * T.nodes j) := rfl

@[simp, grind =] lemma quadOut_apply (T : TwoDerivativeButcherTableau s) (f g : ℝ → E)
    (t₀ dt : ℝ) :
    T.quadOut f g t₀ dt =
      dt • ∑ j : Fin s, T.weights1 j • f (t₀ + dt * T.nodes j) +
        dt ^ 2 • ∑ j : Fin s, T.weights2 j • g (t₀ + dt * T.nodes j) := rfl

/-- Evaluating `quadOut` at step size `0` yields `0`. -/
theorem quadOut_zero_step (T : TwoDerivativeButcherTableau s) (f g : ℝ → E)
    (t₀ : ℝ) : T.quadOut f g t₀ 0 = 0 := by simp [quadOut_apply]

/-- The two-derivative Runge–Kutta stage fixed-point map
`Y ↦ (i ↦ y₀ + dt • ∑_j a^{(1)}_{ij} f(...) + dt^2 • ∑_j a^{(2)}_{ij} g(...))`. -/
@[expose] def stageMap (T : TwoDerivativeButcherTableau s) (f g : ℝ → E → E) (t₀ dt : ℝ) (y₀ : E)
    (Y : Fin s → E) (i : Fin s) : E :=
  y₀ + dt • ∑ j : Fin s, T.matrix1 i j • f (t₀ + dt * T.nodes j) (Y j) +
    dt ^ 2 • ∑ j : Fin s, T.matrix2 i j • g (t₀ + dt * T.nodes j) (Y j)

/-- Definitional unfolding of `stageMap`. -/
lemma stageMap_def (T : TwoDerivativeButcherTableau s) (f g : ℝ → E → E) (t₀ dt : ℝ) (y₀ : E)
    (Y : Fin s → E) :
    T.stageMap f g t₀ dt y₀ Y = fun i ↦
      y₀ + dt • ∑ j : Fin s, T.matrix1 i j • f (t₀ + dt * T.nodes j) (Y j) +
        dt ^ 2 • ∑ j : Fin s, T.matrix2 i j • g (t₀ + dt * T.nodes j) (Y j) := rfl

@[simp, grind =] lemma stageMap_apply (T : TwoDerivativeButcherTableau s) (f g : ℝ → E → E)
    (t₀ dt : ℝ) (y₀ : E) (Y : Fin s → E) (i : Fin s) :
    T.stageMap f g t₀ dt y₀ Y i =
      y₀ + dt • ∑ j : Fin s, T.matrix1 i j • f (t₀ + dt * T.nodes j) (Y j) +
        dt ^ 2 • ∑ j : Fin s, T.matrix2 i j • g (t₀ + dt * T.nodes j) (Y j) := rfl

/-- Evaluating `stageMap` at step size `0` returns `y₀`. -/
theorem stageMap_zero_step (T : TwoDerivativeButcherTableau s) (f g : ℝ → E → E)
    (t₀ : ℝ) (y₀ : E) (Y : Fin s → E) (i : Fin s) :
    T.stageMap f g t₀ 0 y₀ Y i = y₀ := by simp [stageMap_apply]

/-- The two-derivative Runge–Kutta stage readout map
`y₀ + dt • ∑_j b^{(1)}_j • f(t₀ + dt * c_j, Y_j) + dt^2 • ∑_j b^{(2)}_j • g(t₀ + dt * c_j, Y_j)`. -/
@[expose] def stageOut (T : TwoDerivativeButcherTableau s) (f g : ℝ → E → E) (t₀ dt : ℝ) (y₀ : E)
    (Y : Fin s → E) : E :=
  y₀ + dt • ∑ j : Fin s, T.weights1 j • f (t₀ + dt * T.nodes j) (Y j) +
    dt ^ 2 • ∑ j : Fin s, T.weights2 j • g (t₀ + dt * T.nodes j) (Y j)

/-- Definitional unfolding of `stageOut`. -/
lemma stageOut_def (T : TwoDerivativeButcherTableau s) (f g : ℝ → E → E) (t₀ dt : ℝ) :
    T.stageOut f g t₀ dt = fun y₀ Y ↦
      y₀ + dt • ∑ j : Fin s, T.weights1 j • f (t₀ + dt * T.nodes j) (Y j) +
        dt ^ 2 • ∑ j : Fin s, T.weights2 j • g (t₀ + dt * T.nodes j) (Y j) := rfl

@[simp, grind =] lemma stageOut_apply (T : TwoDerivativeButcherTableau s) (f g : ℝ → E → E)
    (t₀ dt : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.stageOut f g t₀ dt y₀ Y =
      y₀ + dt • ∑ j : Fin s, T.weights1 j • f (t₀ + dt * T.nodes j) (Y j) +
        dt ^ 2 • ∑ j : Fin s, T.weights2 j • g (t₀ + dt * T.nodes j) (Y j) := rfl

/-- Evaluating `stageOut` at step size `0` returns `y₀`. -/
theorem stageOut_zero_step (T : TwoDerivativeButcherTableau s) (f g : ℝ → E → E)
    (t₀ : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.stageOut f g t₀ 0 y₀ Y = y₀ := by simp [stageOut_apply]

/-- A tuple `Y : Fin s → E` is a two-derivative Runge–Kutta stage solution at `(t₀, dt, y₀)`
if `T.stageMap f g t₀ dt y₀ Y = Y`. -/
@[expose] def IsStageSolution (T : TwoDerivativeButcherTableau s) (f g : ℝ → E → E)
    (t₀ dt : ℝ) (y₀ : E) (Y : Fin s → E) : Prop :=
  T.stageMap f g t₀ dt y₀ Y = Y

/-- Definitional equality unfolding `IsStageSolution`. -/
lemma isStageSolution_def (T : TwoDerivativeButcherTableau s) (f g : ℝ → E → E) (t₀ dt : ℝ)
    (y₀ : E) (Y : Fin s → E) :
    T.IsStageSolution f g t₀ dt y₀ Y = (T.stageMap f g t₀ dt y₀ Y = Y) := rfl

@[simp, grind =] lemma isStageSolution_iff {T : TwoDerivativeButcherTableau s}
    {f g : ℝ → E → E} {t₀ dt : ℝ} {y₀ : E} {Y : Fin s → E} :
    T.IsStageSolution f g t₀ dt y₀ Y ↔ T.stageMap f g t₀ dt y₀ Y = Y := Iff.rfl

/-- Componentwise characterization of a two-derivative Runge–Kutta stage solution. -/
theorem isStageSolution_iff_forall {T : TwoDerivativeButcherTableau s} {f g : ℝ → E → E}
    {t₀ dt : ℝ} {y₀ : E} {Y : Fin s → E} :
    T.IsStageSolution f g t₀ dt y₀ Y ↔ ∀ i : Fin s,
      y₀ + dt • ∑ j : Fin s, T.matrix1 i j • f (t₀ + dt * T.nodes j) (Y j) +
        dt ^ 2 • ∑ j : Fin s, T.matrix2 i j • g (t₀ + dt * T.nodes j) (Y j) = Y i :=
  funext_iff

/-- For a globally stiffly accurate `(s + 1)`-stage tableau, `stageOut` of any stage solution
coincides with its terminal stage `Y (Fin.last s)`. -/
theorem stageOut_eq_last_of_isStageSolution {T : TwoDerivativeButcherTableau (s + 1)}
    {f g : ℝ → E → E} {t₀ dt : ℝ} {y₀ : E} {Y : Fin (s + 1) → E}
    (hGSA : T.IsGloballyStifflyAccurate) (hY : T.IsStageSolution f g t₀ dt y₀ Y) :
    T.stageOut f g t₀ dt y₀ Y = Y (Fin.last s) := by
  have hlast := isStageSolution_iff_forall.mp hY (Fin.last s)
  rw [stageOut_apply, ← hlast]
  congr 2
  · congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(hGSA j).1]
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [(hGSA j).2]

/-- For a tableau with an explicit zero stage, `T.stageMap f g t₀ dt y₀ Y 0 = y₀`. -/
theorem stageMap_zero_eq_of_isExplicitStageZero {T : TwoDerivativeButcherTableau (s + 1)}
    (hT : T.IsExplicitStageZero) (f g : ℝ → E → E) (t₀ dt : ℝ) (y₀ : E) (Y : Fin (s + 1) → E) :
    T.stageMap f g t₀ dt y₀ Y 0 = y₀ := by
  rw [stageMap_apply]
  simp [hT.2]

/-- Along a trajectory `y : ℝ → E`, evaluating `stageMap` at `j ↦ y (t₀ + dt * c_j)` decomposes
as `y₀ + T.quadRule (fun t ↦ f t (y t)) (fun t ↦ g t (y t)) t₀ dt i`. -/
theorem stageMap_comp_eq_add_quadRule (T : TwoDerivativeButcherTableau s) (f g : ℝ → E → E)
    (y : ℝ → E) (t₀ dt : ℝ) (y₀ : E) (i : Fin s) :
    T.stageMap f g t₀ dt y₀ (fun j ↦ y (t₀ + dt * T.nodes j)) i =
      y₀ + T.quadRule (fun t ↦ f t (y t)) (fun t ↦ g t (y t)) t₀ dt i := by
  rw [stageMap_apply, quadRule_apply, add_assoc]

/-- Along a trajectory `y : ℝ → E`, evaluating `stageOut` at `j ↦ y (t₀ + dt * c_j)` decomposes
as `y₀ + T.quadOut (fun t ↦ f t (y t)) (fun t ↦ g t (y t)) t₀ dt`. -/
theorem stageOut_comp_eq_add_quadOut (T : TwoDerivativeButcherTableau s) (f g : ℝ → E → E)
    (y : ℝ → E) (t₀ dt : ℝ) (y₀ : E) :
    T.stageOut f g t₀ dt y₀ (fun j ↦ y (t₀ + dt * T.nodes j)) =
      y₀ + T.quadOut (fun t ↦ f t (y t)) (fun t ↦ g t (y t)) t₀ dt := by
  rw [stageOut_apply, quadOut_apply, add_assoc]

end Monoid

section Group
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Linearity of `quadRule` in the integrand pair `(f, g)` under subtraction. -/
theorem quadRule_sub (T : TwoDerivativeButcherTableau s) (f₁ f₂ g₁ g₂ : ℝ → E) (t₀ dt : ℝ)
    (i : Fin s) :
    T.quadRule f₁ g₁ t₀ dt i - T.quadRule f₂ g₂ t₀ dt i =
      T.quadRule (fun t ↦ f₁ t - f₂ t) (fun t ↦ g₁ t - g₂ t) t₀ dt i := by
  simp only [quadRule_apply, smul_sub, Finset.sum_sub_distrib]
  abel

/-- Linearity of `quadOut` in the integrand pair `(f, g)` under subtraction. -/
theorem quadOut_sub (T : TwoDerivativeButcherTableau s) (f₁ f₂ g₁ g₂ : ℝ → E) (t₀ dt : ℝ) :
    T.quadOut f₁ g₁ t₀ dt - T.quadOut f₂ g₂ t₀ dt =
      T.quadOut (fun t ↦ f₁ t - f₂ t) (fun t ↦ g₁ t - g₂ t) t₀ dt := by
  simp only [quadOut_apply, smul_sub, Finset.sum_sub_distrib]
  abel

end Group

section Normed
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_sum_smul_le (w : Fin s → ℝ) (v : Fin s → E) {M : ℝ}
    (hv : ∀ j : Fin s, ‖v j‖ ≤ M) :
    ‖∑ j : Fin s, w j • v j‖ ≤ (∑ j : Fin s, |w j|) * M := by
  calc
    ‖∑ j : Fin s, w j • v j‖ ≤ ∑ j : Fin s, ‖w j • v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin s, |w j| * ‖v j‖ := by simp [norm_smul]
    _ ≤ ∑ j : Fin s, |w j| * M :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j : Fin s, |w j|) * M := by rw [← Finset.sum_mul]

private lemma norm_twoDeriv_quad_le (w₁ w₂ : Fin s → ℝ) (u v : Fin s → E) {dt M₁ M₂ : ℝ}
    (hu : ∀ j : Fin s, ‖u j‖ ≤ M₁) (hv : ∀ j : Fin s, ‖v j‖ ≤ M₂) :
    ‖dt • ∑ j : Fin s, w₁ j • u j + dt ^ 2 • ∑ j : Fin s, w₂ j • v j‖ ≤
      |dt| * (∑ j : Fin s, |w₁ j|) * M₁ + |dt| ^ 2 * (∑ j : Fin s, |w₂ j|) * M₂ := by
  calc
    ‖dt • ∑ j : Fin s, w₁ j • u j + dt ^ 2 • ∑ j : Fin s, w₂ j • v j‖
        ≤ ‖dt • ∑ j : Fin s, w₁ j • u j‖ + ‖dt ^ 2 • ∑ j : Fin s, w₂ j • v j‖ :=
          norm_add_le _ _
    _ = |dt| * ‖∑ j : Fin s, w₁ j • u j‖ + |dt| ^ 2 * ‖∑ j : Fin s, w₂ j • v j‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    _ ≤ |dt| * ((∑ j : Fin s, |w₁ j|) * M₁) + |dt| ^ 2 * ((∑ j : Fin s, |w₂ j|) * M₂) :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_sum_smul_le w₁ u hu) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (norm_sum_smul_le w₂ v hv) (sq_nonneg _))
    _ = |dt| * (∑ j : Fin s, |w₁ j|) * M₁ + |dt| ^ 2 * (∑ j : Fin s, |w₂ j|) * M₂ := by ring

/-- Norm bound on `quadRule`: if `‖f (t₀ + dt * c_j)‖ ≤ M₁` and `‖g (t₀ + dt * c_j)‖ ≤ M₂` for
all `j : Fin s`, then
`‖T.quadRule f g t₀ dt i‖ ≤ |dt| * T.rowSumNorm1 * M₁ + |dt| ^ 2 * T.rowSumNorm2 * M₂`. -/
theorem norm_quadRule_le (T : TwoDerivativeButcherTableau s) {f g : ℝ → E} {t₀ dt M₁ M₂ : ℝ}
    (hf : ∀ j : Fin s, ‖f (t₀ + dt * T.nodes j)‖ ≤ M₁)
    (hg : ∀ j : Fin s, ‖g (t₀ + dt * T.nodes j)‖ ≤ M₂) (i : Fin s) :
    ‖T.quadRule f g t₀ dt i‖ ≤ |dt| * T.rowSumNorm1 * M₁ + |dt| ^ 2 * T.rowSumNorm2 * M₂ := by
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (hf i)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (hg i)
  refine (norm_twoDeriv_quad_le (T.matrix1 i) (T.matrix2 i)
    (fun j ↦ f (t₀ + dt * T.nodes j)) (fun j ↦ g (t₀ + dt * T.nodes j)) hf hg).trans ?_
  refine add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (T.sum_abs_matrix1_le_rowSumNorm1 i) (abs_nonneg dt)) hM₁
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (T.sum_abs_matrix2_le_rowSumNorm2 i) (sq_nonneg _)) hM₂

/-- Norm bound on `quadOut`: if `‖f (t₀ + dt * c_j)‖ ≤ M₁` and `‖g (t₀ + dt * c_j)‖ ≤ M₂` for
all `j : Fin s`, then
`‖T.quadOut f g t₀ dt‖ ≤ |dt| * T.weightNorm1 * M₁ + |dt| ^ 2 * T.weightNorm2 * M₂`. -/
theorem norm_quadOut_le (T : TwoDerivativeButcherTableau s) {f g : ℝ → E} {t₀ dt M₁ M₂ : ℝ}
    (hf : ∀ j : Fin s, ‖f (t₀ + dt * T.nodes j)‖ ≤ M₁)
    (hg : ∀ j : Fin s, ‖g (t₀ + dt * T.nodes j)‖ ≤ M₂) :
    ‖T.quadOut f g t₀ dt‖ ≤ |dt| * T.weightNorm1 * M₁ + |dt| ^ 2 * T.weightNorm2 * M₂ := by
  simpa [quadOut_apply, weightNorm1_def, weightNorm2_def] using
    norm_twoDeriv_quad_le T.weights1 T.weights2
      (fun j ↦ f (t₀ + dt * T.nodes j)) (fun j ↦ g (t₀ + dt * T.nodes j)) hf hg

section BanachPoly
variable [CompleteSpace E]

private lemma quadPair_smul_poly (w₁ w₂ nodes : Fin s → ℝ) (c : ℝ) {p : ℕ}
    (hord : ∀ m : ℕ, 1 ≤ m → m ≤ p →
      (∑ j : Fin s, w₁ j * nodes j ^ (m - 1)) +
        ((m : ℝ) - 1) * (∑ j : Fin s, w₂ j * nodes j ^ (m - 2)) = c ^ m / m)
    {q : ℝ[X]} (hq : q.natDegree < p) (v : E) (t₀ dt : ℝ) :
    dt • ∑ j : Fin s, w₁ j • (q.eval (t₀ + dt * nodes j) • v) +
        dt ^ 2 • ∑ j : Fin s, w₂ j • (q.derivative.eval (t₀ + dt * nodes j) • v) =
      ∫ t in t₀..(t₀ + dt * c), q.eval t • v := by
  let a : ℝ[X] := Polynomial.C t₀ + Polynomial.C dt * Polynomial.X
  let r : ℝ[X] := q.comp a
  have ha_deg : a.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp only [Polynomial.natDegree_C, zero_le, sup_of_le_right]
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hr_deg : r.natDegree < p :=
    (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left q.natDegree ha_deg)).trans_lt
      (by simpa using hq)
  have hr_eval (τ : ℝ) : r.eval τ = q.eval (t₀ + dt * τ) := by
    simp [r, a, Polynomial.eval_comp]
  have hr_deriv (τ : ℝ) : r.derivative.eval τ = dt * q.derivative.eval (t₀ + dt * τ) := by
    have ha_der : a.derivative = Polynomial.C dt := by simp [a]
    rw [show r.derivative = a.derivative * (q.derivative.comp a) from
        Polynomial.derivative_comp q a,
      ha_der, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C]
    simp [a]
  have hlhs : dt • ∑ j : Fin s, w₁ j • (q.eval (t₀ + dt * nodes j) • v) +
        dt ^ 2 • ∑ j : Fin s, w₂ j • (q.derivative.eval (t₀ + dt * nodes j) • v) =
      (dt * ((∑ j : Fin s, w₁ j * r.eval (nodes j)) +
        (∑ j : Fin s, w₂ j * r.derivative.eval (nodes j)))) • v := by
    simp_rw [smul_smul, ← Finset.sum_smul, smul_smul, ← add_smul, hr_eval, hr_deriv]
    congr 1
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs, (quadPair_order_iff_poly w₁ w₂ nodes c p).mp hord r hr_deg]
  have hcomp := intervalIntegral.smul_integral_comp_add_mul (fun t ↦ q.eval t) dt t₀ (a := 0)
    (b := c)
  simp only [mul_zero, add_zero, smul_eq_mul] at hcomp
  have hr_int : (∫ τ in (0 : ℝ)..c, r.eval τ) = ∫ τ in (0 : ℝ)..c, q.eval (t₀ + dt * τ) :=
    intervalIntegral.integral_congr fun τ _ ↦ hr_eval τ
  rw [hr_int, hcomp, intervalIntegral.integral_smul_const]

/-- Banach-valued polynomial exactness of `quadOut`: if `T.HasQuadratureOrder p`, then for
every `q : ℝ[X]` with `q.natDegree < p`, `v : E`, and `t₀ dt : ℝ`, `T.quadOut` integrates
`t ↦ q.eval t • v` exactly over `[t₀, t₀ + dt]`. -/
theorem quadOut_smul_poly {T : TwoDerivativeButcherTableau s} {p : ℕ}
    (hT : T.HasQuadratureOrder p) {q : ℝ[X]} (hq : q.natDegree < p) (v : E) (t₀ dt : ℝ) :
    T.quadOut (fun t ↦ q.eval t • v) (fun t ↦ q.derivative.eval t • v) t₀ dt =
      ∫ t in t₀..(t₀ + dt), q.eval t • v := by
  have hord : ∀ m : ℕ, 1 ≤ m → m ≤ p →
      (∑ j : Fin s, T.weights1 j * T.nodes j ^ (m - 1)) +
        ((m : ℝ) - 1) * (∑ j : Fin s, T.weights2 j * T.nodes j ^ (m - 2)) =
          (1 : ℝ) ^ m / m := fun m hm1 hmp ↦ by
    simpa [one_pow, one_div] using hT m hm1 hmp
  simpa [quadOut_apply] using
    quadPair_smul_poly T.weights1 T.weights2 T.nodes 1 hord hq v t₀ dt

/-- Banach-valued polynomial exactness of row `i` of `quadRule`: if `T.HasRowStageOrder i p`,
then for every `q : ℝ[X]` with `q.natDegree < p`, `v : E`, and `t₀ dt : ℝ`, `T.quadRule ... i`
integrates `t ↦ q.eval t • v` exactly over `[t₀, t₀ + dt * c_i]`. -/
theorem quadRule_smul_poly_of_hasRowStageOrder {T : TwoDerivativeButcherTableau s} {i : Fin s}
    {p : ℕ} (hT : T.HasRowStageOrder i p) {q : ℝ[X]} (hq : q.natDegree < p) (v : E)
    (t₀ dt : ℝ) :
    T.quadRule (fun t ↦ q.eval t • v) (fun t ↦ q.derivative.eval t • v) t₀ dt i =
      ∫ t in t₀..(t₀ + dt * T.nodes i), q.eval t • v := by
  simpa [quadRule_apply] using
    quadPair_smul_poly (T.matrix1 i) (T.matrix2 i) T.nodes (T.nodes i) hT hq v t₀ dt

/-- Banach-valued polynomial exactness of `quadRule`: if `T.HasStageOrder p`, then for every
`q : ℝ[X]` with `q.natDegree < p`, `v : E`, `t₀ dt : ℝ`, and stage `i : Fin s`, `T.quadRule`
integrates `t ↦ q.eval t • v` exactly over `[t₀, t₀ + dt * c_i]`. -/
theorem quadRule_smul_poly {T : TwoDerivativeButcherTableau s} {p : ℕ} (hT : T.HasStageOrder p)
    {q : ℝ[X]} (hq : q.natDegree < p) (v : E) (t₀ dt : ℝ) (i : Fin s) :
    T.quadRule (fun t ↦ q.eval t • v) (fun t ↦ q.derivative.eval t • v) t₀ dt i =
      ∫ t in t₀..(t₀ + dt * T.nodes i), q.eval t • v :=
  T.quadRule_smul_poly_of_hasRowStageOrder (hT i) hq v t₀ dt

end BanachPoly

end Normed

end Operators

/-! ### Banach Contraction Stage Solvability and Step Regularity -/

section ContractionSolvability
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_stageMap_sub_le (T : TwoDerivativeButcherTableau s) {f g : ℝ → E → E}
    {L₁ L₂ θ t₀ dt : ℝ}
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + dt * T.nodes j) u - f (t₀ + dt * T.nodes j) v‖ ≤ L₁ * ‖u - v‖)
    (hg : ∀ j : Fin s, ∀ u v : E,
      ‖g (t₀ + dt * T.nodes j) u - g (t₀ + dt * T.nodes j) v‖ ≤ L₂ * ‖u - v‖)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hdt : |dt| * T.rowSumNorm1 * L₁ + |dt| ^ 2 * T.rowSumNorm2 * L₂ ≤ θ)
    (y₀ : E) (Y Z : Fin s → E) (i : Fin s) :
    ‖T.stageMap f g t₀ dt y₀ Y i - T.stageMap f g t₀ dt y₀ Z i‖ ≤ θ * ‖Y - Z‖ := by
  have hdiff : T.stageMap f g t₀ dt y₀ Y i - T.stageMap f g t₀ dt y₀ Z i =
      dt • ∑ j : Fin s, T.matrix1 i j •
          (f (t₀ + dt * T.nodes j) (Y j) - f (t₀ + dt * T.nodes j) (Z j)) +
        dt ^ 2 • ∑ j : Fin s, T.matrix2 i j •
          (g (t₀ + dt * T.nodes j) (Y j) - g (t₀ + dt * T.nodes j) (Z j)) := by
    simp only [stageMap_apply, smul_sub, Finset.sum_sub_distrib]
    abel
  have hbound := norm_twoDeriv_quad_le (T.matrix1 i) (T.matrix2 i)
    (fun j ↦ f (t₀ + dt * T.nodes j) (Y j) - f (t₀ + dt * T.nodes j) (Z j))
    (fun j ↦ g (t₀ + dt * T.nodes j) (Y j) - g (t₀ + dt * T.nodes j) (Z j))
    (dt := dt) (M₁ := L₁ * ‖Y - Z‖) (M₂ := L₂ * ‖Y - Z‖)
    (fun j ↦ (hf j (Y j) (Z j)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - Z) j) hL₁))
    (fun j ↦ (hg j (Y j) (Z j)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - Z) j) hL₂))
  rw [← hdiff] at hbound
  refine hbound.trans ?_
  calc
    |dt| * (∑ j : Fin s, |T.matrix1 i j|) * (L₁ * ‖Y - Z‖) +
        |dt| ^ 2 * (∑ j : Fin s, |T.matrix2 i j|) * (L₂ * ‖Y - Z‖)
        ≤ |dt| * T.rowSumNorm1 * (L₁ * ‖Y - Z‖) + |dt| ^ 2 * T.rowSumNorm2 * (L₂ * ‖Y - Z‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (T.sum_abs_matrix1_le_rowSumNorm1 i) (abs_nonneg _))
              (mul_nonneg hL₁ (norm_nonneg _)))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (T.sum_abs_matrix2_le_rowSumNorm2 i) (sq_nonneg _))
              (mul_nonneg hL₂ (norm_nonneg _)))
    _ = (|dt| * T.rowSumNorm1 * L₁ + |dt| ^ 2 * T.rowSumNorm2 * L₂) * ‖Y - Z‖ := by ring
    _ ≤ θ * ‖Y - Z‖ := mul_le_mul_of_nonneg_right hdt (norm_nonneg _)

/-- Under stage-time Lipschitz continuity of `f` (`L₁ ≥ 0`) and `g` (`L₂ ≥ 0`), `θ ∈ [0, 1)`, and
`|dt| * T.rowSumNorm1 * L₁ + |dt| ^ 2 * T.rowSumNorm2 * L₂ ≤ θ`, `T.stageMap f g t₀ dt y₀` is a
`θ`-contraction on `Fin s → E` equipped with the supremum norm. -/
theorem contractingWith_stageMap (T : TwoDerivativeButcherTableau s) {f g : ℝ → E → E}
    {L₁ L₂ θ t₀ dt : ℝ}
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + dt * T.nodes j) u - f (t₀ + dt * T.nodes j) v‖ ≤ L₁ * ‖u - v‖)
    (hg : ∀ j : Fin s, ∀ u v : E,
      ‖g (t₀ + dt * T.nodes j) u - g (t₀ + dt * T.nodes j) v‖ ≤ L₂ * ‖u - v‖)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hdt : |dt| * T.rowSumNorm1 * L₁ + |dt| ^ 2 * T.rowSumNorm2 * L₂ ≤ θ) (y₀ : E) :
    ContractingWith ⟨θ, hθ.1⟩ (T.stageMap f g t₀ dt y₀) := by
  refine ⟨by exact_mod_cast hθ.2, LipschitzWith.of_dist_le_mul fun Y Z ↦ ?_⟩
  change dist (T.stageMap f g t₀ dt y₀ Y) (T.stageMap f g t₀ dt y₀ Z) ≤ θ * dist Y Z
  rw [dist_eq_norm, dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hθ.1 (norm_nonneg _))).2 fun i ↦
    T.norm_stageMap_sub_le hf hg hL₁ hL₂ hdt y₀ Y Z i

section Complete
variable [CompleteSpace E] (T : TwoDerivativeButcherTableau s) {f g : ℝ → E → E}
  {L₁ L₂ θ t₀ dt : ℝ}
  (hf : ∀ j : Fin s, ∀ u v : E,
    ‖f (t₀ + dt * T.nodes j) u - f (t₀ + dt * T.nodes j) v‖ ≤ L₁ * ‖u - v‖)
  (hg : ∀ j : Fin s, ∀ u v : E,
    ‖g (t₀ + dt * T.nodes j) u - g (t₀ + dt * T.nodes j) v‖ ≤ L₂ * ‖u - v‖)
  (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
  (hdt : |dt| * T.rowSumNorm1 * L₁ + |dt| ^ 2 * T.rowSumNorm2 * L₂ ≤ θ)

/-- The unique two-derivative Runge–Kutta stage tuple solving `T.stageMap f g t₀ dt y₀ Y = Y` on
a Banach space `E` under `|dt| * T.rowSumNorm1 * L₁ + |dt| ^ 2 * T.rowSumNorm2 * L₂ ≤ θ < 1`. -/
@[expose] noncomputable def stages (y₀ : E) : Fin s → E :=
  (T.contractingWith_stageMap hf hg hL₁ hL₂ hθ hdt y₀).fixedPoint (T.stageMap f g t₀ dt y₀)

/-- Definitional unfolding of `TwoDerivativeButcherTableau.stages`. -/
lemma stages_def (y₀ : E) :
    T.stages hf hg hL₁ hL₂ hθ hdt y₀ =
      (T.contractingWith_stageMap hf hg hL₁ hL₂ hθ hdt y₀).fixedPoint
        (T.stageMap f g t₀ dt y₀) := rfl

/-- The contraction fixed point `T.stages` solves the two-derivative stage equation. -/
theorem isStageSolution_stages (y₀ : E) :
    T.IsStageSolution f g t₀ dt y₀ (T.stages hf hg hL₁ hL₂ hθ hdt y₀) :=
  (T.contractingWith_stageMap hf hg hL₁ hL₂ hθ hdt y₀).fixedPoint_isFixedPt

/-- Fixed-point identity `T.stageMap f g t₀ dt y₀ (T.stages ... y₀) = T.stages ... y₀`. -/
@[simp, grind =] lemma stageMap_stages (y₀ : E) :
    T.stageMap f g t₀ dt y₀ (T.stages hf hg hL₁ hL₂ hθ hdt y₀) =
      T.stages hf hg hL₁ hL₂ hθ hdt y₀ :=
  T.isStageSolution_stages hf hg hL₁ hL₂ hθ hdt y₀

/-- Componentwise fixed-point equation satisfied by `T.stages`. -/
theorem stages_apply_eq (y₀ : E) (i : Fin s) :
    T.stages hf hg hL₁ hL₂ hθ hdt y₀ i =
      y₀ + dt • ∑ j : Fin s, T.matrix1 i j •
          f (t₀ + dt * T.nodes j) (T.stages hf hg hL₁ hL₂ hθ hdt y₀ j) +
        dt ^ 2 • ∑ j : Fin s, T.matrix2 i j •
          g (t₀ + dt * T.nodes j) (T.stages hf hg hL₁ hL₂ hθ hdt y₀ j) := by
  simpa [stageMap_apply] using (congrFun (T.stageMap_stages hf hg hL₁ hL₂ hθ hdt y₀) i).symm

/-- Uniqueness of two-derivative Runge–Kutta stage solutions under the contraction bound. -/
theorem eq_stages_of_isStageSolution {y₀ : E} {Y : Fin s → E}
    (hY : T.IsStageSolution f g t₀ dt y₀ Y) :
    Y = T.stages hf hg hL₁ hL₂ hθ hdt y₀ :=
  (T.contractingWith_stageMap hf hg hL₁ hL₂ hθ hdt y₀).fixedPoint_unique hY

include hf hg hL₁ hL₂ hθ hdt in
/-- Existence and uniqueness (`∃!`) of two-derivative Runge–Kutta stage solutions on a Banach
space `E` under `|dt| * T.rowSumNorm1 * L₁ + |dt| ^ 2 * T.rowSumNorm2 * L₂ ≤ θ < 1`. -/
theorem existsUnique_isStageSolution (y₀ : E) :
    ∃! Y : Fin s → E, T.IsStageSolution f g t₀ dt y₀ Y :=
  ⟨_, T.isStageSolution_stages hf hg hL₁ hL₂ hθ hdt y₀,
    fun _ ↦ T.eq_stages_of_isStageSolution hf hg hL₁ hL₂ hθ hdt⟩

/-- Lipschitz stability of two-derivative Runge–Kutta stage solutions:
`‖Y(t₀, dt, u) - Y(t₀, dt, v)‖_∞ ≤ (1 - θ)⁻¹ * ‖u - v‖`. -/
theorem norm_stages_sub_le (u v : E) :
    ‖T.stages hf hg hL₁ hL₂ hθ hdt u - T.stages hf hg hL₁ hL₂ hθ hdt v‖ ≤
      (1 - θ)⁻¹ * ‖u - v‖ := by
  let Y := T.stages hf hg hL₁ hL₂ hθ hdt u
  let Z := T.stages hf hg hL₁ hL₂ hθ hdt v
  have hcomp : ∀ i : Fin s, ‖Y i - Z i‖ ≤ ‖u - v‖ + θ * ‖Y - Z‖ := fun i ↦ by
    have hYi : Y i = T.stageMap f g t₀ dt u Y i :=
      (congrFun (T.stageMap_stages hf hg hL₁ hL₂ hθ hdt u) i).symm
    have hZi : Z i = T.stageMap f g t₀ dt v Z i :=
      (congrFun (T.stageMap_stages hf hg hL₁ hL₂ hθ hdt v) i).symm
    have hsplit : T.stageMap f g t₀ dt u Y i - T.stageMap f g t₀ dt v Z i =
        (u - v) + (T.stageMap f g t₀ dt v Y i - T.stageMap f g t₀ dt v Z i) := by
      simp [stageMap_apply]
      abel
    rw [hYi, hZi, hsplit]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl (T.norm_stageMap_sub_le hf hg hL₁ hL₂ hdt v Y Z i))
  have hsup : ‖Y - Z‖ ≤ ‖u - v‖ + θ * ‖Y - Z‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hθ.1 (norm_nonneg _)))).2
      hcomp
  rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hθ.2)]
  linarith

/-- The two-derivative Runge–Kutta one-step map `T.stageOut f g t₀ dt y₀ (T.stages ... y₀)`. -/
@[expose] noncomputable def tdrkStep (y₀ : E) : E :=
  T.stageOut f g t₀ dt y₀ (T.stages hf hg hL₁ hL₂ hθ hdt y₀)

/-- Definitional unfolding of `TwoDerivativeButcherTableau.tdrkStep`. -/
lemma tdrkStep_def :
    T.tdrkStep hf hg hL₁ hL₂ hθ hdt =
      fun y₀ ↦ T.stageOut f g t₀ dt y₀ (T.stages hf hg hL₁ hL₂ hθ hdt y₀) := rfl

/-- Evaluation formula for `TwoDerivativeButcherTableau.tdrkStep`. -/
@[simp, grind =] lemma tdrkStep_apply (y₀ : E) :
    T.tdrkStep hf hg hL₁ hL₂ hθ hdt y₀ =
      y₀ + dt • ∑ j : Fin s, T.weights1 j •
          f (t₀ + dt * T.nodes j) (T.stages hf hg hL₁ hL₂ hθ hdt y₀ j) +
        dt ^ 2 • ∑ j : Fin s, T.weights2 j •
          g (t₀ + dt * T.nodes j) (T.stages hf hg hL₁ hL₂ hθ hdt y₀ j) := rfl

/-- One-step Lipschitz stability bound for `T.tdrkStep` in terms of `T.weightNorm1` and
`T.weightNorm2`. -/
theorem norm_tdrkStep_sub_le (u v : E) :
    ‖T.tdrkStep hf hg hL₁ hL₂ hθ hdt u - T.tdrkStep hf hg hL₁ hL₂ hθ hdt v‖ ≤
      (1 + (|dt| * T.weightNorm1 * L₁ + |dt| ^ 2 * T.weightNorm2 * L₂) / (1 - θ)) * ‖u - v‖ := by
  let Y := T.stages hf hg hL₁ hL₂ hθ hdt u
  let Z := T.stages hf hg hL₁ hL₂ hθ hdt v
  have hsplit : T.tdrkStep hf hg hL₁ hL₂ hθ hdt u - T.tdrkStep hf hg hL₁ hL₂ hθ hdt v =
      (u - v) + (dt • ∑ j : Fin s, T.weights1 j •
          (f (t₀ + dt * T.nodes j) (Y j) - f (t₀ + dt * T.nodes j) (Z j)) +
        dt ^ 2 • ∑ j : Fin s, T.weights2 j •
          (g (t₀ + dt * T.nodes j) (Y j) - g (t₀ + dt * T.nodes j) (Z j))) := by
    simp only [tdrkStep_apply, smul_sub, Finset.sum_sub_distrib, Y, Z]
    abel
  have hquad := norm_twoDeriv_quad_le T.weights1 T.weights2
    (fun j ↦ f (t₀ + dt * T.nodes j) (Y j) - f (t₀ + dt * T.nodes j) (Z j))
    (fun j ↦ g (t₀ + dt * T.nodes j) (Y j) - g (t₀ + dt * T.nodes j) (Z j))
    (dt := dt) (M₁ := L₁ * ‖Y - Z‖) (M₂ := L₂ * ‖Y - Z‖)
    (fun j ↦ (hf j (Y j) (Z j)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - Z) j) hL₁))
    (fun j ↦ (hg j (Y j) (Z j)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - Z) j) hL₂))
  rw [← weightNorm1_def, ← weightNorm2_def] at hquad
  have hstage := T.norm_stages_sub_le hf hg hL₁ hL₂ hθ hdt u v
  have hquad_uv :
      ‖dt • ∑ j : Fin s, T.weights1 j •
            (f (t₀ + dt * T.nodes j) (Y j) - f (t₀ + dt * T.nodes j) (Z j)) +
          dt ^ 2 • ∑ j : Fin s, T.weights2 j •
            (g (t₀ + dt * T.nodes j) (Y j) - g (t₀ + dt * T.nodes j) (Z j))‖ ≤
        (|dt| * T.weightNorm1 * L₁ + |dt| ^ 2 * T.weightNorm2 * L₂) / (1 - θ) * ‖u - v‖ := by
    refine hquad.trans ?_
    calc
      |dt| * T.weightNorm1 * (L₁ * ‖Y - Z‖) + |dt| ^ 2 * T.weightNorm2 * (L₂ * ‖Y - Z‖)
          = (|dt| * T.weightNorm1 * L₁ + |dt| ^ 2 * T.weightNorm2 * L₂) * ‖Y - Z‖ := by ring
      _ ≤ (|dt| * T.weightNorm1 * L₁ + |dt| ^ 2 * T.weightNorm2 * L₂) *
            ((1 - θ)⁻¹ * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left hstage
            (by positivity [T.weightNorm1_nonneg, T.weightNorm2_nonneg])
      _ = (|dt| * T.weightNorm1 * L₁ + |dt| ^ 2 * T.weightNorm2 * L₂) / (1 - θ) * ‖u - v‖ := by
          ring
  have hnorm := hsplit ▸ norm_add_le (u - v) _
  linarith

end Complete

end ContractionSolvability

end TwoDerivativeButcherTableau

/-! ### Banach-Space Taylor Remainder Estimate -/

section BanachTaylor

private lemma iteratedDerivWithin_clm_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) (φ : StrongDual ℝ E) {k : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ k f (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.Icc a b) s =
      φ (iteratedDerivWithin k f (Set.Icc a b) s) := by
  have h := φ.iteratedFDerivWithin_comp_left (hf s hs) (uniqueDiffOn_Icc hab) hs le_rfl
  change (iteratedFDerivWithin ℝ k (φ ∘ f) (Set.Icc a b) s) (fun _ ↦ 1) =
    φ ((iteratedFDerivWithin ℝ k f (Set.Icc a b) s) (fun _ ↦ 1))
  rw [h]
  rfl

/-- **Banach-space Lagrange-form Taylor remainder bound** on `[a, b]`: if `f : ℝ → E` is `C^{d+1}`
on `[a, b]` with `‖iteratedDerivWithin (d + 1) f [a, b] s‖ ≤ B` for all `s ∈ [a, b]`, then
`‖f x - taylorWithinEval f d [a, b] t₀ x‖ ≤ B / (d + 1)! * |x - t₀| ^ (d + 1)`. -/
theorem norm_sub_taylorWithinEval_le_abs {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b B t₀ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Set.Icc a b) {f : ℝ → E}
    (hf : ContDiffOn ℝ (d + 1) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (d + 1) f (Set.Icc a b) s‖ ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖f x - taylorWithinEval f d (Set.Icc a b) t₀ x‖ ≤
      B / ((d + 1).factorial : ℝ) * |x - t₀| ^ (d + 1) := by
  by_cases hxt : x = t₀
  · subst hxt
    simp [taylorWithinEval_self]
  · obtain ⟨φ, hφ_norm, hφ_eq⟩ :=
      exists_dual_vector'' ℝ (f x - taylorWithinEval f d (Set.Icc a b) t₀ x)
    have hφ_cd : ContDiffOn ℝ (d + 1) (fun t ↦ φ (f t)) (Set.Icc a b) :=
      φ.contDiff.comp_contDiffOn hf
    have hsub : Set.uIcc t₀ x ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht₀ hx
    have hmin_lt : min t₀ x < max t₀ x := by
      rcases lt_or_gt_of_ne hxt with h | h <;> simp [h.le, h]
    have hudiff : UniqueDiffOn ℝ (Set.uIcc t₀ x) := uniqueDiffOn_Icc hmin_lt
    have hderiv_sub : ∀ k ≤ d + 1, ∀ s ∈ Set.uIcc t₀ x,
        iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.uIcc t₀ x) s =
          iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.Icc a b) s := fun k hk s hs ↦
      congrArg (fun m ↦ m (fun _ ↦ 1))
        (iteratedFDerivWithin_subset hsub hudiff (uniqueDiffOn_Icc hab)
          (hφ_cd.of_le (by exact_mod_cast hk)) hs)
    have hφ_taylor : φ (taylorWithinEval f d (Set.Icc a b) t₀ x) =
        taylorWithinEval (fun t ↦ φ (f t)) d (Set.uIcc t₀ x) t₀ x := by
      rw [taylor_within_apply, taylor_within_apply, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ d)
      rw [map_smul, smul_eq_mul, smul_eq_mul,
        hderiv_sub k hkd t₀ Set.left_mem_uIcc,
        iteratedDerivWithin_clm_comp hab φ (hf.of_le (by exact_mod_cast hkd)) ht₀]
    have hφ_cd_u : ContDiffOn ℝ (d + 1) (fun t ↦ φ (f t)) (Set.uIcc t₀ x) := hφ_cd.mono hsub
    obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange (Ne.symm hxt) hφ_cd_u.of_succ
      ((hφ_cd_u.differentiableOn_iteratedDerivWithin (mod_cast Nat.lt_succ_self d)
        hudiff).mono Set.Ioo_subset_Icc_self)
    have hc_u : c ∈ Set.uIcc t₀ x := Set.Ioo_subset_Icc_self hc_mem
    have hc_bound : |iteratedDerivWithin (d + 1) (fun t ↦ φ (f t)) (Set.uIcc t₀ x) c| ≤ B := by
      rw [hderiv_sub (d + 1) le_rfl c hc_u,
        iteratedDerivWithin_clm_comp hab φ hf (hsub hc_u), ← Real.norm_eq_abs]
      exact (φ.le_opNorm _).trans
        ((mul_le_mul hφ_norm (hB c (hsub hc_u)) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul]))
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc ‖f x - taylorWithinEval f d (Set.Icc a b) t₀ x‖
        = |φ (f x - taylorWithinEval f d (Set.Icc a b) t₀ x)| := by
            rw [hφ_eq, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg _)]
      _ = |φ (f x) - taylorWithinEval (fun t ↦ φ (f t)) d (Set.uIcc t₀ x) t₀ x| := by
            rw [map_sub, hφ_taylor]
      _ = |iteratedDerivWithin (d + 1) (fun t ↦ φ (f t)) (Set.uIcc t₀ x) c| /
            ((d + 1).factorial : ℝ) * |x - t₀| ^ (d + 1) := by
            rw [hc_eq, abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos, mul_div_right_comm]
      _ ≤ B / ((d + 1).factorial : ℝ) * |x - t₀| ^ (d + 1) := by gcongr

end BanachTaylor

/-! ### Canonical Two-Derivative Butcher Tableaus and Sharpness Witnesses -/

section CanonicalTableaus

/-- The 1-stage explicit Forward Euler two-derivative Butcher tableau
(`A^{(1)} = (0)`, `A^{(2)} = (0)`, `b^{(1)} = (1)`, `b^{(2)} = (0)`, `c = (0)`). -/
@[expose] def tdrkForwardEulerTableau : TwoDerivativeButcherTableau 1 :=
  ⟨Matrix.of fun _ _ ↦ 0, Matrix.of fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩

/-- Definitional unfolding of `tdrkForwardEulerTableau`. -/
lemma tdrkForwardEulerTableau_def :
    tdrkForwardEulerTableau =
      ⟨Matrix.of fun _ _ ↦ 0, Matrix.of fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0⟩ := rfl

@[simp, grind =] lemma tdrkForwardEulerTableau_matrix1_apply (i j : Fin 1) :
    tdrkForwardEulerTableau.matrix1 i j = 0 := rfl

@[simp, grind =] lemma tdrkForwardEulerTableau_matrix2_apply (i j : Fin 1) :
    tdrkForwardEulerTableau.matrix2 i j = 0 := rfl

@[simp, grind =] lemma tdrkForwardEulerTableau_weights1_apply (i : Fin 1) :
    tdrkForwardEulerTableau.weights1 i = 1 := rfl

@[simp, grind =] lemma tdrkForwardEulerTableau_weights2_apply (i : Fin 1) :
    tdrkForwardEulerTableau.weights2 i = 0 := rfl

@[simp, grind =] lemma tdrkForwardEulerTableau_nodes_apply (i : Fin 1) :
    tdrkForwardEulerTableau.nodes i = 0 := rfl

/-- `tdrkForwardEulerTableau` is explicit. -/
theorem tdrkForwardEulerTableau_isExplicit : tdrkForwardEulerTableau.IsExplicit := by
  intro i j _
  simp

/-- `tdrkForwardEulerTableau` is node-consistent. -/
theorem tdrkForwardEulerTableau_isNodeConsistent : tdrkForwardEulerTableau.IsNodeConsistent := by
  intro i
  simp

/-- `tdrkForwardEulerTableau` satisfies quadrature order `1`. -/
theorem tdrkForwardEulerTableau_hasQuadratureOrder_one :
    tdrkForwardEulerTableau.HasQuadratureOrder 1 := by
  intro m hm1 hmp
  have hm : m = 1 := by omega
  subst hm
  simp

/-- `tdrkForwardEulerTableau` violates quadrature order `2`. -/
theorem not_tdrkForwardEulerTableau_hasQuadratureOrder_two :
    ¬ tdrkForwardEulerTableau.HasQuadratureOrder 2 := fun h ↦ by
  have h2 := h 2 (by omega) le_rfl
  norm_num at h2

/-- The 1-stage explicit 2nd-order Taylor two-derivative Butcher tableau
(`A^{(1)} = (0)`, `A^{(2)} = (0)`, `b^{(1)} = (1)`, `b^{(2)} = (1/2)`, `c = (0)`). -/
@[expose] noncomputable def tdrkTaylorTwoTableau : TwoDerivativeButcherTableau 1 :=
  ⟨Matrix.of fun _ _ ↦ 0, Matrix.of fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1 / 2, fun _ ↦ 0⟩

/-- Definitional unfolding of `tdrkTaylorTwoTableau`. -/
lemma tdrkTaylorTwoTableau_def :
    tdrkTaylorTwoTableau =
      ⟨Matrix.of fun _ _ ↦ 0, Matrix.of fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1 / 2, fun _ ↦ 0⟩ := rfl

@[simp, grind =] lemma tdrkTaylorTwoTableau_matrix1_apply (i j : Fin 1) :
    tdrkTaylorTwoTableau.matrix1 i j = 0 := rfl

@[simp, grind =] lemma tdrkTaylorTwoTableau_matrix2_apply (i j : Fin 1) :
    tdrkTaylorTwoTableau.matrix2 i j = 0 := rfl

@[simp, grind =] lemma tdrkTaylorTwoTableau_weights1_apply (i : Fin 1) :
    tdrkTaylorTwoTableau.weights1 i = 1 := rfl

@[simp, grind =] lemma tdrkTaylorTwoTableau_weights2_apply (i : Fin 1) :
    tdrkTaylorTwoTableau.weights2 i = 1 / 2 := rfl

@[simp, grind =] lemma tdrkTaylorTwoTableau_nodes_apply (i : Fin 1) :
    tdrkTaylorTwoTableau.nodes i = 0 := rfl

/-- `tdrkTaylorTwoTableau` is explicit. -/
theorem tdrkTaylorTwoTableau_isExplicit : tdrkTaylorTwoTableau.IsExplicit := by
  intro i j _
  simp

/-- `tdrkTaylorTwoTableau` is node-consistent. -/
theorem tdrkTaylorTwoTableau_isNodeConsistent : tdrkTaylorTwoTableau.IsNodeConsistent := by
  intro i
  simp

/-- `tdrkTaylorTwoTableau` satisfies quadrature order `2`. -/
theorem tdrkTaylorTwoTableau_hasQuadratureOrder_two :
    tdrkTaylorTwoTableau.HasQuadratureOrder 2 := by
  intro m hm1 hmp
  interval_cases m <;> norm_num

/-- `tdrkTaylorTwoTableau` violates quadrature order `3`. -/
theorem not_tdrkTaylorTwoTableau_hasQuadratureOrder_three :
    ¬ tdrkTaylorTwoTableau.HasQuadratureOrder 3 := fun h ↦ by
  have h3 := h 3 (by omega) le_rfl
  norm_num at h3

/-- The 2-stage, 4th-order Hermite–Birkhoff / Lobatto two-derivative Butcher tableau with nodes
`c = [0, 1]`, `A^{(1)} = [[0, 0], [1/2, 1/2]]`, `A^{(2)} = [[0, 0], [1/12, -1/12]]`,
`b^{(1)} = [1/2, 1/2]`, and `b^{(2)} = [1/12, -1/12]`. -/
@[expose] noncomputable def tdrkLobattoHermite4Tableau : TwoDerivativeButcherTableau 2 where
  matrix1 := Matrix.of fun i _ ↦ if i = 0 then 0 else 1 / 2
  matrix2 := Matrix.of fun i j ↦ if i = 0 then 0 else if j = 0 then 1 / 12 else -1 / 12
  weights1 := ![1 / 2, 1 / 2]
  weights2 := ![1 / 12, -1 / 12]
  nodes := ![0, 1]

/-- Definitional unfolding of `tdrkLobattoHermite4Tableau`. -/
lemma tdrkLobattoHermite4Tableau_def :
    tdrkLobattoHermite4Tableau =
      ⟨Matrix.of fun i _ ↦ if i = 0 then 0 else 1 / 2,
        Matrix.of fun i j ↦ if i = 0 then 0 else if j = 0 then 1 / 12 else -1 / 12,
        ![1 / 2, 1 / 2], ![1 / 12, -1 / 12], ![0, 1]⟩ := rfl

@[simp, grind =] lemma tdrkLobattoHermite4Tableau_matrix1_zero (j : Fin 2) :
    tdrkLobattoHermite4Tableau.matrix1 0 j = 0 := rfl

@[simp, grind =] lemma tdrkLobattoHermite4Tableau_matrix1_one (j : Fin 2) :
    tdrkLobattoHermite4Tableau.matrix1 1 j = 1 / 2 := rfl

@[simp, grind =] lemma tdrkLobattoHermite4Tableau_matrix2_zero (j : Fin 2) :
    tdrkLobattoHermite4Tableau.matrix2 0 j = 0 := rfl

@[simp, grind =] lemma tdrkLobattoHermite4Tableau_matrix2_one_zero :
    tdrkLobattoHermite4Tableau.matrix2 1 0 = 1 / 12 := rfl

@[simp, grind =] lemma tdrkLobattoHermite4Tableau_matrix2_one_one :
    tdrkLobattoHermite4Tableau.matrix2 1 1 = -1 / 12 := rfl

@[simp, grind =] lemma tdrkLobattoHermite4Tableau_weights1_zero :
    tdrkLobattoHermite4Tableau.weights1 0 = 1 / 2 := rfl

@[simp, grind =] lemma tdrkLobattoHermite4Tableau_weights1_one :
    tdrkLobattoHermite4Tableau.weights1 1 = 1 / 2 := rfl

@[simp, grind =] lemma tdrkLobattoHermite4Tableau_weights2_zero :
    tdrkLobattoHermite4Tableau.weights2 0 = 1 / 12 := rfl

@[simp, grind =] lemma tdrkLobattoHermite4Tableau_weights2_one :
    tdrkLobattoHermite4Tableau.weights2 1 = -1 / 12 := rfl

@[simp, grind =] lemma tdrkLobattoHermite4Tableau_nodes_zero :
    tdrkLobattoHermite4Tableau.nodes 0 = 0 := rfl

@[simp, grind =] lemma tdrkLobattoHermite4Tableau_nodes_one :
    tdrkLobattoHermite4Tableau.nodes 1 = 1 := rfl

/-- `tdrkLobattoHermite4Tableau` has all nodes in `[0, 1]`. -/
theorem tdrkLobattoHermite4Tableau_isInUnitInterval :
    tdrkLobattoHermite4Tableau.IsInUnitInterval := by
  intro i
  fin_cases i <;> norm_num

/-- `tdrkLobattoHermite4Tableau` has an explicit zero stage (`c_0 = 0` and zero row `0`). -/
theorem tdrkLobattoHermite4Tableau_isExplicitStageZero :
    tdrkLobattoHermite4Tableau.IsExplicitStageZero := by
  refine ⟨rfl, fun j ↦ ⟨rfl, rfl⟩⟩

/-- `tdrkLobattoHermite4Tableau` is globally stiffly accurate. -/
theorem tdrkLobattoHermite4Tableau_isGloballyStifflyAccurate :
    tdrkLobattoHermite4Tableau.IsGloballyStifflyAccurate := by
  intro j
  fin_cases j <;> simp

/-- `tdrkLobattoHermite4Tableau` satisfies stage order `4`. -/
theorem tdrkLobattoHermite4Tableau_hasStageOrder_four :
    tdrkLobattoHermite4Tableau.HasStageOrder 4 := by
  intro i m hm1 hmp
  fin_cases i
  · have hm0 : m ≠ 0 := by omega
    simp [zero_pow hm0]
  · interval_cases m <;> norm_num [Fin.sum_univ_two]

/-- `tdrkLobattoHermite4Tableau` is node-consistent. -/
theorem tdrkLobattoHermite4Tableau_isNodeConsistent :
    tdrkLobattoHermite4Tableau.IsNodeConsistent :=
  tdrkLobattoHermite4Tableau_hasStageOrder_four.isNodeConsistent (by omega)

/-- `tdrkLobattoHermite4Tableau` satisfies quadrature order `4`. -/
theorem tdrkLobattoHermite4Tableau_hasQuadratureOrder_four :
    tdrkLobattoHermite4Tableau.HasQuadratureOrder 4 :=
  tdrkLobattoHermite4Tableau_hasStageOrder_four.hasQuadratureOrder_of_isGloballyStifflyAccurate
    tdrkLobattoHermite4Tableau_isGloballyStifflyAccurate rfl

/-- `tdrkLobattoHermite4Tableau` violates quadrature order `5`. -/
theorem not_tdrkLobattoHermite4Tableau_hasQuadratureOrder_five :
    ¬ tdrkLobattoHermite4Tableau.HasQuadratureOrder 5 := fun h ↦ by
  have h5 := h 5 (by omega) le_rfl
  norm_num [Fin.sum_univ_two] at h5

/-- `tdrkLobattoHermite4Tableau` is not explicit. -/
theorem not_tdrkLobattoHermite4Tableau_isExplicit :
    ¬ tdrkLobattoHermite4Tableau.IsExplicit := fun h ↦ by
  have h11 := (h 1 1 le_rfl).1
  norm_num at h11

/-- `tdrkLobattoHermite4Tableau` is diagonally implicit. -/
theorem tdrkLobattoHermite4Tableau_isDiagonallyImplicit :
    tdrkLobattoHermite4Tableau.IsDiagonallyImplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

end CanonicalTableaus

end NumericalAnalysis
