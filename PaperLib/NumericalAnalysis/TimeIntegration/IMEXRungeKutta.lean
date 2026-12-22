module

public import PaperLib.NumericalAnalysis.TimeIntegration.Collocation

/-!
# Stiffly Accurate Implicit–Explicit Runge–Kutta Methods for Semi-Discrete DAEs

Stiff accuracy for Runge–Kutta Butcher tableaus, composite implicit–explicit (IMEX) Butcher
tableaus with classical and coupled order conditions up to order 3, semi-discrete
differential–algebraic equation (DAE) stage systems and their Kronecker-product block matrix
formulation, forward-substitution unique solvability under shifted-pencil invertibility, algebraic
constraint preservation for singular block mass matrices $\mathrm{diag}(I, 0)$, and canonical
Ascher–Ruuth–Spiteri tableaus `ars111Tableau` and `ars443Tableau`.

## Main declarations

- `ButcherTableau.IsStifflyAccurate`, `ButcherTableau.stageOut_eq_last_of_isStageSolution`,
  `ButcherTableau.collocation_isStifflyAccurate_of_last_eq_one`,
  `backwardEulerTableau_isStifflyAccurate`, `not_forwardEulerTableau_isStifflyAccurate`,
  `not_implicitMidpointTableau_isStifflyAccurate`.
- `IMEXButcherTableau`, `IMEXButcherTableau.HasSharedNodes`, `IMEXButcherTableau.IsDIRKExplicit`,
  `IMEXButcherTableau.IsNodeConsistent`, `IMEXButcherTableau.IsStifflyAccurate`,
  `IMEXButcherTableau.IsIMEXOrderOne`, `IMEXButcherTableau.IsIMEXOrderTwo`,
  `IMEXButcherTableau.IsIMEXOrderThree`,
  `IMEXButcherTableau.isIMEXOrderThree_iff_of_hasSharedNodes`,
  `IMEXButcherTableau.exists_not_isIMEXOrderThree_mixed_bushy`.
- `IMEXButcherTableau.IsDAEStageSolution`, `IMEXButcherTableau.odeStageOut`,
  `IMEXButcherTableau.odeStageOut_eq_last_of_isDAEStageSolution`,
  `IMEXButcherTableau.isDAEStageSolution_toLin'_iff_kronecker_mulVec`.
- `IMEXButcherTableau.forwardDAEStages`,
  `IMEXButcherTableau.isDAEStageSolution_forwardDAEStages`,
  `IMEXButcherTableau.eq_forwardDAEStages_of_isDAEStageSolution`,
  `IMEXButcherTableau.existsUnique_isDAEStageSolution`.
- `daeMassOp`, `not_injective_daeMassOp`,
  `IMEXButcherTableau.sum_implicit_matrix_smul_snd_eq_zero`,
  `IMEXButcherTableau.snd_comp_eq_zero_of_isDiagonallyImplicit`,
  `IMEXButcherTableau.snd_comp_eq_zero_of_isDiagonallyImplicit_succ`,
  `IMEXButcherTableau.snd_comp_succ_eq_zero_of_first_col_zero`,
  `IMEXButcherTableau.exists_odeStageOut_snd_comp_ne_zero`.
- `ars111Tableau`, `ars111Tableau_isNodeConsistent`, `ars111Tableau_isDIRKExplicit`,
  `ars111Tableau_isStifflyAccurate`, `ars111Tableau_isIMEXOrderOne`,
  `not_ars111Tableau_isIMEXOrderTwo`, `ars111Tableau_stage_one_eq`,
  `ars111Tableau_snd_comp_last_eq_zero`.
- `ars443Tableau`, `ars443Tableau_isNodeConsistent`, `ars443Tableau_isDIRKExplicit`,
  `ars443Tableau_isStifflyAccurate`, `ars443Tableau_isIMEXOrderThree`,
  `ars443Tableau_implicit_diag_succ`, `ars443Tableau_snd_comp_last_eq_zero`.

## References

* Sergey Tkachenko, Sergey Gavrilyuk, Jacques Massoni, *Extended Lagrangian approach for the
  numerical study of multidimensional dispersive waves: applications to the Serre-Green-Naghdi
  equations*, arXiv:2203.10901 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Kronecker Matrix

/-! ### Stiff Accuracy on `ButcherTableau` -/

namespace ButcherTableau

section StiffAccuracy
variable {s : ℕ}

/-- An `(s + 1)`-stage Butcher tableau `T` is stiffly accurate if the last row of its matrix
coincides with its weight vector: `a_{s, j} = b_j` for every `j : Fin (s + 1)`. -/
def IsStifflyAccurate (T : ButcherTableau (s + 1)) : Prop :=
  ∀ j : Fin (s + 1), T.matrix (Fin.last s) j = T.weights j

lemma isStifflyAccurate_def (T : ButcherTableau (s + 1)) :
    T.IsStifflyAccurate = ∀ j : Fin (s + 1), T.matrix (Fin.last s) j = T.weights j := rfl

@[simp, grind =] lemma isStifflyAccurate_iff {T : ButcherTableau (s + 1)} :
    T.IsStifflyAccurate ↔ ∀ j : Fin (s + 1), T.matrix (Fin.last s) j = T.weights j := Iff.rfl

/-- For a stiffly accurate `(s + 1)`-stage Butcher tableau, the stage readout `stageOut` of any
stage solution coincides with the final internal stage `Y (Fin.last s)`. -/
theorem stageOut_eq_last_of_isStageSolution {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {T : ButcherTableau (s + 1)} {f : E → E} {h : ℝ} {y₀ : E} {Y : Fin (s + 1) → E}
    (hSA : T.IsStifflyAccurate) (hY : T.IsStageSolution f h y₀ Y) :
    T.stageOut f h y₀ Y = Y (Fin.last s) := by
  have hlast := isStageSolution_iff_forall.mp hY (Fin.last s)
  rw [stageOut_apply, ← hlast]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hSA j]

/-- Every `(M + 1)`-stage collocation tableau whose final node satisfies `ξ (Fin.last M) = 1` is
stiffly accurate. -/
theorem collocation_isStifflyAccurate_of_last_eq_one {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : ξ (Fin.last M) = 1) : (collocation ξ).IsStifflyAccurate :=
  fun j ↦ collocation_matrix_eq_weights_of_node_one hξ j

end StiffAccuracy
end ButcherTableau

section CanonicalStiffAccuracy

/-- Backward Euler is stiffly accurate. -/
theorem backwardEulerTableau_isStifflyAccurate : backwardEulerTableau.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]; intro j; simp

/-- Forward Euler is not stiffly accurate. -/
theorem not_forwardEulerTableau_isStifflyAccurate : ¬ forwardEulerTableau.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]; intro h; have h0 := h 0; simp at h0

/-- The implicit midpoint tableau is not stiffly accurate. -/
theorem not_implicitMidpointTableau_isStifflyAccurate :
    ¬ implicitMidpointTableau.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]; intro h; have h0 := h 0; norm_num at h0

/-- The 2-stage Lobatto (trapezoidal) collocation tableau on `![0, 1]` is stiffly accurate. -/
theorem collocation_trapezoidal_isStifflyAccurate :
    (ButcherTableau.collocation ![(0 : ℝ), 1]).IsStifflyAccurate :=
  ButcherTableau.collocation_isStifflyAccurate_of_last_eq_one rfl

end CanonicalStiffAccuracy

/-! ### Composite IMEX Butcher Tableaus and Coupled Order Conditions -/

/-- A composite `s`-stage implicit–explicit (IMEX) Runge–Kutta Butcher tableau pairing an implicit
Butcher tableau `(A, b, c)` with an explicit Butcher tableau `(Â, b̂, ĉ)`. -/
@[ext]
structure IMEXButcherTableau (s : ℕ) where
  /-- The implicit Runge–Kutta Butcher tableau `(A, b, c)` acting on the stiff linear operator. -/
  implicit : ButcherTableau s
  /-- The explicit Runge–Kutta Butcher tableau `(Â, b̂, ĉ)` acting on the non-stiff operator. -/
  explicit : ButcherTableau s

namespace IMEXButcherTableau

section Predicates
variable {s : ℕ}

/-- An IMEX Butcher tableau has shared nodes if `c = ĉ`. -/
def HasSharedNodes (T : IMEXButcherTableau s) : Prop := T.implicit.nodes = T.explicit.nodes

lemma hasSharedNodes_def (T : IMEXButcherTableau s) :
    T.HasSharedNodes = (T.implicit.nodes = T.explicit.nodes) := rfl

@[simp, grind =] lemma hasSharedNodes_iff {T : IMEXButcherTableau s} :
    T.HasSharedNodes ↔ T.implicit.nodes = T.explicit.nodes := Iff.rfl

/-- Componentwise node equality for an IMEX Butcher tableau with shared nodes. -/
theorem HasSharedNodes.apply {T : IMEXButcherTableau s} (h : T.HasSharedNodes) (i : Fin s) :
    T.implicit.nodes i = T.explicit.nodes i := congrFun h i

/-- An IMEX Butcher tableau is DIRK–explicit if its implicit part is diagonally implicit and its
explicit part is explicit. -/
def IsDIRKExplicit (T : IMEXButcherTableau s) : Prop :=
  T.implicit.IsDiagonallyImplicit ∧ T.explicit.IsExplicit

lemma isDIRKExplicit_def (T : IMEXButcherTableau s) :
    T.IsDIRKExplicit = (T.implicit.IsDiagonallyImplicit ∧ T.explicit.IsExplicit) := rfl

@[simp, grind =] lemma isDIRKExplicit_iff {T : IMEXButcherTableau s} :
    T.IsDIRKExplicit ↔ T.implicit.IsDiagonallyImplicit ∧ T.explicit.IsExplicit := Iff.rfl

/-- An IMEX Butcher tableau is node-consistent if both constituent tableaus are node-consistent and
share the same stage nodes `c = ĉ`. -/
def IsNodeConsistent (T : IMEXButcherTableau s) : Prop :=
  T.implicit.IsNodeConsistent ∧ T.explicit.IsNodeConsistent ∧ T.HasSharedNodes

lemma isNodeConsistent_def (T : IMEXButcherTableau s) :
    T.IsNodeConsistent =
      (T.implicit.IsNodeConsistent ∧ T.explicit.IsNodeConsistent ∧ T.HasSharedNodes) := rfl

@[simp, grind =] lemma isNodeConsistent_iff {T : IMEXButcherTableau s} :
    T.IsNodeConsistent ↔
      T.implicit.IsNodeConsistent ∧ T.explicit.IsNodeConsistent ∧ T.HasSharedNodes := Iff.rfl

/-- An `(s + 1)`-stage IMEX Butcher tableau is stiffly accurate if both its implicit and explicit
constituent tableaus are stiffly accurate. -/
def IsStifflyAccurate (T : IMEXButcherTableau (s + 1)) : Prop :=
  T.implicit.IsStifflyAccurate ∧ T.explicit.IsStifflyAccurate

lemma isStifflyAccurate_def (T : IMEXButcherTableau (s + 1)) :
    T.IsStifflyAccurate = (T.implicit.IsStifflyAccurate ∧ T.explicit.IsStifflyAccurate) := rfl

@[simp, grind =] lemma isStifflyAccurate_iff {T : IMEXButcherTableau (s + 1)} :
    T.IsStifflyAccurate ↔ T.implicit.IsStifflyAccurate ∧ T.explicit.IsStifflyAccurate := Iff.rfl

/-- Classical order-1 IMEX conditions: both implicit and explicit tableaus satisfy order 1. -/
def IsIMEXOrderOne (T : IMEXButcherTableau s) : Prop :=
  T.implicit.IsOrderOne ∧ T.explicit.IsOrderOne

lemma isIMEXOrderOne_def (T : IMEXButcherTableau s) :
    T.IsIMEXOrderOne = (T.implicit.IsOrderOne ∧ T.explicit.IsOrderOne) := rfl

@[simp, grind =] lemma isIMEXOrderOne_iff {T : IMEXButcherTableau s} :
    T.IsIMEXOrderOne ↔ T.implicit.IsOrderOne ∧ T.explicit.IsOrderOne := Iff.rfl

/-- Classical order-2 IMEX conditions: both constituent tableaus satisfy order 2 together with the
two coupled order-2 cross-tree conditions `∑_i b_i ĉ_i = 1 / 2` and `∑_i b̂_i c_i = 1 / 2`. -/
def IsIMEXOrderTwo (T : IMEXButcherTableau s) : Prop :=
  T.implicit.IsOrderTwo ∧ T.explicit.IsOrderTwo ∧
    (∑ i : Fin s, T.implicit.weights i * T.explicit.nodes i) = 1 / 2 ∧
    (∑ i : Fin s, T.explicit.weights i * T.implicit.nodes i) = 1 / 2

lemma isIMEXOrderTwo_def (T : IMEXButcherTableau s) :
    T.IsIMEXOrderTwo = (T.implicit.IsOrderTwo ∧ T.explicit.IsOrderTwo ∧
      (∑ i : Fin s, T.implicit.weights i * T.explicit.nodes i) = 1 / 2 ∧
      (∑ i : Fin s, T.explicit.weights i * T.implicit.nodes i) = 1 / 2) := rfl

@[simp, grind =] lemma isIMEXOrderTwo_iff {T : IMEXButcherTableau s} :
    T.IsIMEXOrderTwo ↔ T.implicit.IsOrderTwo ∧ T.explicit.IsOrderTwo ∧
      (∑ i : Fin s, T.implicit.weights i * T.explicit.nodes i) = 1 / 2 ∧
      (∑ i : Fin s, T.explicit.weights i * T.implicit.nodes i) = 1 / 2 := Iff.rfl

/-- Order-2 IMEX conditions imply the order-1 IMEX conditions. -/
theorem IsIMEXOrderTwo.isIMEXOrderOne {T : IMEXButcherTableau s} (h : T.IsIMEXOrderTwo) :
    T.IsIMEXOrderOne := ⟨h.1.isOrderOne, h.2.1.isOrderOne⟩

/-- Under shared nodes `c = ĉ`, the order-2 IMEX conditions reduce to individual order-2 conditions
on the implicit and explicit tableaus. -/
theorem isIMEXOrderTwo_iff_of_hasSharedNodes {T : IMEXButcherTableau s} (hc : T.HasSharedNodes) :
    T.IsIMEXOrderTwo ↔ T.implicit.IsOrderTwo ∧ T.explicit.IsOrderTwo := by
  rw [isIMEXOrderTwo_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hi, he⟩ ↦ ⟨hi, he, ?_, ?_⟩⟩
  · rw [← hc]; exact (ButcherTableau.isOrderTwo_iff.mp hi).2
  · rw [hc]; exact (ButcherTableau.isOrderTwo_iff.mp he).2

/-- Classical order-3 IMEX conditions: `IsIMEXOrderTwo`, individual order-3 conditions on both
constituent tableaus, and all ten coupled order-3 cross-tree conditions (four bushy cubic and
six tall cubic P-series trees). -/
def IsIMEXOrderThree (T : IMEXButcherTableau s) : Prop :=
  T.IsIMEXOrderTwo ∧ T.implicit.IsOrderThree ∧ T.explicit.IsOrderThree ∧
    (∑ i, T.implicit.weights i * T.explicit.nodes i ^ 2) = 1 / 3 ∧
    (∑ i, T.explicit.weights i * T.implicit.nodes i ^ 2) = 1 / 3 ∧
    (∑ i, T.implicit.weights i * T.implicit.nodes i * T.explicit.nodes i) = 1 / 3 ∧
    (∑ i, T.explicit.weights i * T.implicit.nodes i * T.explicit.nodes i) = 1 / 3 ∧
    (∑ i, ∑ j, T.implicit.weights i * T.implicit.matrix i j * T.explicit.nodes j) = 1 / 6 ∧
    (∑ i, ∑ j, T.implicit.weights i * T.explicit.matrix i j * T.implicit.nodes j) = 1 / 6 ∧
    (∑ i, ∑ j, T.implicit.weights i * T.explicit.matrix i j * T.explicit.nodes j) = 1 / 6 ∧
    (∑ i, ∑ j, T.explicit.weights i * T.implicit.matrix i j * T.implicit.nodes j) = 1 / 6 ∧
    (∑ i, ∑ j, T.explicit.weights i * T.implicit.matrix i j * T.explicit.nodes j) = 1 / 6 ∧
    (∑ i, ∑ j, T.explicit.weights i * T.explicit.matrix i j * T.implicit.nodes j) = 1 / 6

lemma isIMEXOrderThree_def (T : IMEXButcherTableau s) :
    T.IsIMEXOrderThree = (T.IsIMEXOrderTwo ∧ T.implicit.IsOrderThree ∧ T.explicit.IsOrderThree ∧
      (∑ i, T.implicit.weights i * T.explicit.nodes i ^ 2) = 1 / 3 ∧
      (∑ i, T.explicit.weights i * T.implicit.nodes i ^ 2) = 1 / 3 ∧
      (∑ i, T.implicit.weights i * T.implicit.nodes i * T.explicit.nodes i) = 1 / 3 ∧
      (∑ i, T.explicit.weights i * T.implicit.nodes i * T.explicit.nodes i) = 1 / 3 ∧
      (∑ i, ∑ j, T.implicit.weights i * T.implicit.matrix i j * T.explicit.nodes j) = 1 / 6 ∧
      (∑ i, ∑ j, T.implicit.weights i * T.explicit.matrix i j * T.implicit.nodes j) = 1 / 6 ∧
      (∑ i, ∑ j, T.implicit.weights i * T.explicit.matrix i j * T.explicit.nodes j) = 1 / 6 ∧
      (∑ i, ∑ j, T.explicit.weights i * T.implicit.matrix i j * T.implicit.nodes j) = 1 / 6 ∧
      (∑ i, ∑ j, T.explicit.weights i * T.implicit.matrix i j * T.explicit.nodes j) = 1 / 6 ∧
      (∑ i, ∑ j, T.explicit.weights i * T.explicit.matrix i j * T.implicit.nodes j) = 1 / 6) := rfl

@[simp, grind =] lemma isIMEXOrderThree_iff {T : IMEXButcherTableau s} :
    T.IsIMEXOrderThree ↔ T.IsIMEXOrderTwo ∧ T.implicit.IsOrderThree ∧ T.explicit.IsOrderThree ∧
      (∑ i, T.implicit.weights i * T.explicit.nodes i ^ 2) = 1 / 3 ∧
      (∑ i, T.explicit.weights i * T.implicit.nodes i ^ 2) = 1 / 3 ∧
      (∑ i, T.implicit.weights i * T.implicit.nodes i * T.explicit.nodes i) = 1 / 3 ∧
      (∑ i, T.explicit.weights i * T.implicit.nodes i * T.explicit.nodes i) = 1 / 3 ∧
      (∑ i, ∑ j, T.implicit.weights i * T.implicit.matrix i j * T.explicit.nodes j) = 1 / 6 ∧
      (∑ i, ∑ j, T.implicit.weights i * T.explicit.matrix i j * T.implicit.nodes j) = 1 / 6 ∧
      (∑ i, ∑ j, T.implicit.weights i * T.explicit.matrix i j * T.explicit.nodes j) = 1 / 6 ∧
      (∑ i, ∑ j, T.explicit.weights i * T.implicit.matrix i j * T.implicit.nodes j) = 1 / 6 ∧
      (∑ i, ∑ j, T.explicit.weights i * T.implicit.matrix i j * T.explicit.nodes j) = 1 / 6 ∧
      (∑ i, ∑ j, T.explicit.weights i * T.explicit.matrix i j * T.implicit.nodes j) = 1 / 6 :=
  Iff.rfl

/-- Order-3 IMEX conditions imply the order-2 IMEX conditions. -/
theorem IsIMEXOrderThree.isIMEXOrderTwo {T : IMEXButcherTableau s} (h : T.IsIMEXOrderThree) :
    T.IsIMEXOrderTwo := h.1

/-- Order-3 IMEX conditions imply the order-1 IMEX conditions. -/
theorem IsIMEXOrderThree.isIMEXOrderOne {T : IMEXButcherTableau s} (h : T.IsIMEXOrderThree) :
    T.IsIMEXOrderOne := h.1.isIMEXOrderOne

/-- Under shared nodes `c = ĉ`, `IsIMEXOrderThree` simplifies to individual order-3 conditions on
both tableaus together with the two remaining cross-tree conditions `∑_{i,j} b_i â_{ij} c_j = 1 / 6`
and `∑_{i,j} b̂_i a_{ij} c_j = 1 / 6`. -/
theorem isIMEXOrderThree_iff_of_hasSharedNodes {T : IMEXButcherTableau s} (hc : T.HasSharedNodes) :
    T.IsIMEXOrderThree ↔
      T.implicit.IsOrderThree ∧ T.explicit.IsOrderThree ∧
        (∑ i : Fin s, ∑ j : Fin s,
          T.implicit.weights i * T.explicit.matrix i j * T.implicit.nodes j) = 1 / 6 ∧
        (∑ i : Fin s, ∑ j : Fin s,
          T.explicit.weights i * T.implicit.matrix i j * T.implicit.nodes j) = 1 / 6 := by
  rw [isIMEXOrderThree_iff, isIMEXOrderTwo_iff_of_hasSharedNodes hc]
  constructor
  · rintro ⟨_, hi, he, _, _, _, _, _, h1, _, h2, _, _⟩; exact ⟨hi, he, h1, h2⟩
  · rintro ⟨hi, he, h1, h2⟩
    have hi' := ButcherTableau.isOrderThree_iff.mp hi
    have he' := ButcherTableau.isOrderThree_iff.mp he
    refine ⟨⟨hi'.1, he'.1⟩, hi, he, ?_, ?_, ?_, ?_, ?_, h1, ?_, h2, ?_, ?_⟩
    · rw [← hc]; exact hi'.2.1
    · rw [hc]; exact he'.2.1
    · rw [← hc]; simpa [mul_assoc, sq] using hi'.2.1
    · rw [hc]; simpa [mul_assoc, sq] using he'.2.1
    · rw [← hc]; exact hi'.2.2
    · rw [← hc]; exact h1
    · rw [← hc]; exact h2
    · rw [hc]; exact he'.2.2

/-- Negative separation witness for `IsIMEXOrderThree`: a 4-stage DIRK–explicit IMEX tableau with
distinct nodes (`c ≠ ĉ`) whose constituent tableaus are node-consistent and individually order-3,
and which satisfies all eight unmixed-bushy and tall coupled cubic conditions, yet fails the
mixed-bushy cubic conditions `∑ b_i c_i ĉ_i = 1 / 3` and `∑ b̂_i c_i ĉ_i = 1 / 3` (both equal
`1 / 6`), so `¬ T.IsIMEXOrderThree`. -/
theorem exists_not_isIMEXOrderThree_mixed_bushy :
    ∃ T : IMEXButcherTableau 4,
      T.IsDIRKExplicit ∧ T.implicit.IsNodeConsistent ∧ T.explicit.IsNodeConsistent ∧
      T.IsIMEXOrderTwo ∧ T.implicit.IsOrderThree ∧ T.explicit.IsOrderThree ∧
      ¬ T.IsIMEXOrderThree := by
  let b : Fin 4 → ℝ := ![0, 1 / 6, 1 / 6, 2 / 3]
  let c : Fin 4 → ℝ := ![0, 0, 1, 1 / 2]
  let chat : Fin 4 → ℝ := ![0, 1, 0, 1 / 2]
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 2, 1 => 1
    | 3, 0 => 1 / 4
    | 3, 2 => 1 / 4
    | _, _ => 0
  let Ahat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 1, 0 => 1
    | 3, 1 => 1 / 4
    | 3, 2 => 1 / 4
    | _, _ => 0
  refine ⟨⟨⟨A, b, c⟩, ⟨Ahat, b, chat⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ahat]
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_four, A, c]
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_four, Ahat, chat]
  · simp only [isIMEXOrderTwo_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
      Fin.sum_univ_four]
    norm_num [b, c, chat]
  · simp only [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
      ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]
    norm_num [A, b, c]
  · simp only [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
      ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]
    norm_num [Ahat, b, chat]
  · intro h
    have hmb := (isIMEXOrderThree_iff.mp h).2.2.2.2.2.1
    simp only [Fin.sum_univ_four] at hmb
    norm_num [b, c, chat] at hmb

end Predicates

/-! ### Semi-Discrete DAE Stage System and Kronecker-Product Equivalence -/

section DAEStageSystem

section Readout
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The explicit-style IMEX ODE stage readout
`u₀ + dt • ∑_i b_i • L (X i) + dt • ∑_i b̂_i • N (X i)`. -/
def odeStageOut (T : IMEXButcherTableau s) (L : E →ₗ[ℝ] E) (N : E → E) (dt : ℝ)
    (u₀ : E) (X : Fin s → E) : E :=
  u₀ + dt • ∑ i : Fin s, T.implicit.weights i • L (X i) +
    dt • ∑ i : Fin s, T.explicit.weights i • N (X i)

lemma odeStageOut_def (T : IMEXButcherTableau s) (L : E →ₗ[ℝ] E) (N : E → E) (dt : ℝ) :
    T.odeStageOut L N dt = fun u₀ X ↦ u₀ + dt • ∑ i : Fin s, T.implicit.weights i • L (X i) +
      dt • ∑ i : Fin s, T.explicit.weights i • N (X i) := rfl

@[simp, grind =] lemma odeStageOut_apply (T : IMEXButcherTableau s) (L : E →ₗ[ℝ] E) (N : E → E)
    (dt : ℝ) (u₀ : E) (X : Fin s → E) :
    T.odeStageOut L N dt u₀ X = u₀ + dt • ∑ i : Fin s, T.implicit.weights i • L (X i) +
      dt • ∑ i : Fin s, T.explicit.weights i • N (X i) := rfl

end Readout

section StageEquations
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A stage tuple `X : Fin s → E` solves the semi-discrete IMEX-RK DAE stage system
`M (X i) - dt • ∑_j a_{ij} • L (X j) = M u₀ + dt • ∑_j â_{ij} • N (X j)` for every stage
`i : Fin s`. -/
def IsDAEStageSolution (T : IMEXButcherTableau s) (M L : E →ₗ[ℝ] E) (N : E → E) (dt : ℝ)
    (u₀ : E) (X : Fin s → E) : Prop :=
  ∀ i : Fin s, M (X i) - dt • ∑ j : Fin s, T.implicit.matrix i j • L (X j) =
    M u₀ + dt • ∑ j : Fin s, T.explicit.matrix i j • N (X j)

lemma isDAEStageSolution_def (T : IMEXButcherTableau s) (M L : E →ₗ[ℝ] E) (N : E → E)
    (dt : ℝ) (u₀ : E) (X : Fin s → E) :
    T.IsDAEStageSolution M L N dt u₀ X =
      ∀ i : Fin s, M (X i) - dt • ∑ j : Fin s, T.implicit.matrix i j • L (X j) =
        M u₀ + dt • ∑ j : Fin s, T.explicit.matrix i j • N (X j) := rfl

@[simp, grind =] lemma isDAEStageSolution_iff {T : IMEXButcherTableau s} {M L : E →ₗ[ℝ] E}
    {N : E → E} {dt : ℝ} {u₀ : E} {X : Fin s → E} :
    T.IsDAEStageSolution M L N dt u₀ X ↔
      ∀ i : Fin s, M (X i) - dt • ∑ j : Fin s, T.implicit.matrix i j • L (X j) =
        M u₀ + dt • ∑ j : Fin s, T.explicit.matrix i j • N (X j) := Iff.rfl

/-- For a stiffly accurate `(s + 1)`-stage IMEX Butcher tableau and identity mass operator
`M = LinearMap.id`, the ODE stage readout `odeStageOut` of any DAE stage solution coincides with
its final internal stage `X (Fin.last s)`. -/
theorem odeStageOut_eq_last_of_isDAEStageSolution {T : IMEXButcherTableau (s + 1)}
    {L : E →ₗ[ℝ] E} {N : E → E} {dt : ℝ} {u₀ : E} {X : Fin (s + 1) → E}
    (hSA : T.IsStifflyAccurate) (hX : T.IsDAEStageSolution LinearMap.id L N dt u₀ X) :
    T.odeStageOut L N dt u₀ X = X (Fin.last s) := by
  have hlast := hX (Fin.last s)
  simp only [LinearMap.id_apply] at hlast
  have himp : (∑ j : Fin (s + 1), T.implicit.weights j • L (X j)) =
      ∑ j : Fin (s + 1), T.implicit.matrix (Fin.last s) j • L (X j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hSA.1 j]
  have hexp : (∑ j : Fin (s + 1), T.explicit.weights j • N (X j)) =
      ∑ j : Fin (s + 1), T.explicit.matrix (Fin.last s) j • N (X j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hSA.2 j]
  rw [odeStageOut_apply, himp, hexp, eq_add_of_sub_eq hlast]
  abel

end StageEquations

section KroneckerEquivalence

private lemma kronecker_mulVec_uncurry {s : ℕ} {n : Type*} [Fintype n]
    (A : Matrix (Fin s) (Fin s) ℝ) (B : Matrix n n ℝ) (Y : Fin s → (n → ℝ))
    (i : Fin s) (k : n) :
    ((A ⊗ₖ B) *ᵥ Function.uncurry Y) (i, k) = ∑ j : Fin s, A i j * (B *ᵥ Y j) k := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Function.uncurry_apply_pair]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- **Kronecker-product block matrix equivalence**: on `n → ℝ` with finite index type `n`, a stage
tuple `X : Fin s → (n → ℝ)` satisfies the semi-discrete IMEX-RK DAE stage equations for matrix
operators `M_mat.toLin'` and `L_mat.toLin'` if and only if the stacked vector `Function.uncurry X`
solves the Kronecker-product block system
`(1 ⊗ₖ M_mat - dt • (A ⊗ₖ L_mat)) *ᵥ X = dt • ((Â ⊗ₖ 1) *ᵥ N(X)) + (1 ⊗ₖ M_mat) *ᵥ X₀`. -/
theorem isDAEStageSolution_toLin'_iff_kronecker_mulVec {s : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n] (T : IMEXButcherTableau s)
    (M_mat L_mat : Matrix n n ℝ) (N_vec : (n → ℝ) → (n → ℝ)) (dt : ℝ)
    (u₀ : n → ℝ) (X : Fin s → (n → ℝ)) :
    T.IsDAEStageSolution M_mat.toLin' L_mat.toLin' N_vec dt u₀ X ↔
      (((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ M_mat - dt • (T.implicit.matrix ⊗ₖ L_mat)) *ᵥ
          Function.uncurry X =
        dt • ((T.explicit.matrix ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ
            Function.uncurry (fun j ↦ N_vec (X j))) +
          ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ M_mat) *ᵥ Function.uncurry (fun _ ↦ u₀)) := by
  rw [isDAEStageSolution_iff, funext_iff, Prod.forall]
  refine forall_congr' fun i ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    kronecker_mulVec_uncurry, Matrix.one_mulVec]
  have h1X : (∑ j : Fin s, (1 : Matrix (Fin s) (Fin s) ℝ) i j * (M_mat *ᵥ X j) k) =
      (M_mat *ᵥ X i) k := by simp [Matrix.one_apply]
  have h1u : (∑ j : Fin s, (1 : Matrix (Fin s) (Fin s) ℝ) i j * (M_mat *ᵥ u₀) k) =
      (M_mat *ᵥ u₀) k := by simp [Matrix.one_apply]
  rw [h1X, h1u, add_comm ((M_mat *ᵥ u₀) k)]

end KroneckerEquivalence

end DAEStageSystem

/-! ### Forward-Substitution Unique Solvability -/

section ForwardSolvability
variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma sum_fin_lt_eq_sum_filter {M : Type*} [AddCommMonoid M]
    (i : Fin s) (f : Fin s → M) :
    (∑ j : Fin i.val, f ⟨j.val, lt_trans j.isLt i.isLt⟩) =
        ∑ j ∈ Finset.univ.filter (· < i), f j := by
  refine Finset.sum_bij (fun j _ ↦ ⟨j.val, lt_trans j.isLt i.isLt⟩) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
  · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin s → ℕ) h)
  · intro j hj; exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

private lemma sum_eq_diag_add_filter_lt_of_isDiagonallyImplicit {T : ButcherTableau s}
    (hDI : T.IsDiagonallyImplicit) (i : Fin s) (g : Fin s → E) :
    (∑ j : Fin s, T.matrix i j • g j) =
      T.matrix i i • g i + ∑ j ∈ Finset.univ.filter (· < i), T.matrix i j • g j := by
  have hsub : (∑ j : Fin s, T.matrix i j • g j) =
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.matrix i j • g j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hlt : i < j := lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    rw [hDI i j hlt, zero_smul]
  have hpart : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j; simp [le_iff_eq_or_lt, eq_comm]
  rw [hsub, hpart, Finset.sum_insert (by simp)]

private lemma sum_eq_filter_lt_of_isExplicit {T : ButcherTableau s}
    (hE : T.IsExplicit) (i : Fin s) (g : Fin s → E) :
    (∑ j : Fin s, T.matrix i j • g j) =
      ∑ j ∈ Finset.univ.filter (· < i), T.matrix i j • g j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hle : i ≤ j := le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  rw [hE i j hle, zero_smul]

/-- For a DIRK–explicit IMEX tableau, the semi-discrete DAE stage system is equivalent at each
stage `i` to the triangular shifted-pencil equation
`(M - (dt * a_{ii}) • L) (X i) = M u₀ + dt • ∑_{j < i} a_{ij} • L (X j) +
dt • ∑_{j < i} â_{ij} • N (X j)`. -/
theorem isDAEStageSolution_iff_pencil_eq_of_isDIRKExplicit {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) (M L : E →ₗ[ℝ] E) (N : E → E) (dt : ℝ)
    (u₀ : E) (X : Fin s → E) :
    T.IsDAEStageSolution M L N dt u₀ X ↔
      ∀ i : Fin s, (M - (dt * T.implicit.matrix i i) • L) (X i) =
        M u₀ + dt • ∑ j ∈ Finset.univ.filter (· < i), T.implicit.matrix i j • L (X j) +
          dt • ∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j • N (X j) := by
  rw [isDAEStageSolution_iff]
  refine forall_congr' fun i ↦ ?_
  rw [sum_eq_diag_add_filter_lt_of_isDiagonallyImplicit hDIRK.1 i (fun j ↦ L (X j)),
    sum_eq_filter_lt_of_isExplicit hDIRK.2 i (fun j ↦ N (X j)), smul_add, smul_smul]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, sub_add_eq_sub_sub, sub_eq_iff_eq_add,
    add_right_comm]

/-- Forward-substitution stage sequence for a DIRK–explicit IMEX-RK DAE system, defined by strong
recursion on `i : Fin s` using stagewise pencil inverses `P_inv : Fin s → E → E`. -/
def forwardDAEStages (T : IMEXButcherTableau s) (M L : E →ₗ[ℝ] E) (N : E → E)
    (P_inv : Fin s → E → E) (dt : ℝ) (u₀ : E) (i : Fin s) : E :=
  P_inv i (M u₀ +
    dt • ∑ j : Fin i.val, T.implicit.matrix i ⟨j.val, lt_trans j.isLt i.isLt⟩ •
      L (forwardDAEStages T M L N P_inv dt u₀ ⟨j.val, lt_trans j.isLt i.isLt⟩) +
    dt • ∑ j : Fin i.val, T.explicit.matrix i ⟨j.val, lt_trans j.isLt i.isLt⟩ •
      N (forwardDAEStages T M L N P_inv dt u₀ ⟨j.val, lt_trans j.isLt i.isLt⟩))
termination_by i.val

/-- Recursive unfolding identity for `forwardDAEStages` expressed via sums over strictly earlier
stages `j < i`. -/
theorem forwardDAEStages_apply (T : IMEXButcherTableau s) (M L : E →ₗ[ℝ] E) (N : E → E)
    (P_inv : Fin s → E → E) (dt : ℝ) (u₀ : E) (i : Fin s) :
    T.forwardDAEStages M L N P_inv dt u₀ i =
      P_inv i (M u₀ +
        dt • ∑ j ∈ Finset.univ.filter (· < i),
          T.implicit.matrix i j • L (T.forwardDAEStages M L N P_inv dt u₀ j) +
        dt • ∑ j ∈ Finset.univ.filter (· < i),
          T.explicit.matrix i j • N (T.forwardDAEStages M L N P_inv dt u₀ j)) := by
  rw [forwardDAEStages,
    sum_fin_lt_eq_sum_filter i
      (fun j ↦ T.implicit.matrix i j • L (T.forwardDAEStages M L N P_inv dt u₀ j)),
    sum_fin_lt_eq_sum_filter i
      (fun j ↦ T.explicit.matrix i j • N (T.forwardDAEStages M L N P_inv dt u₀ j))]

/-- If `T` is DIRK–explicit and each `P_inv i` is a right inverse of the shifted linear pencil
`M - (dt * a_{ii}) • L`, then `T.forwardDAEStages M L N P_inv dt u₀` solves the semi-discrete DAE
stage system. -/
theorem isDAEStageSolution_forwardDAEStages {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) {M L : E →ₗ[ℝ] E} {N : E → E} {P_inv : Fin s → E → E}
    {dt : ℝ} {u₀ : E}
    (hright : ∀ i : Fin s, ∀ y : E,
      (M - (dt * T.implicit.matrix i i) • L) (P_inv i y) = y) :
    T.IsDAEStageSolution M L N dt u₀ (T.forwardDAEStages M L N P_inv dt u₀) := by
  rw [isDAEStageSolution_iff_pencil_eq_of_isDIRKExplicit hDIRK]
  intro i
  rw [forwardDAEStages_apply, hright]

/-- Uniqueness of forward-substitution stages: if `T` is DIRK–explicit and each `P_inv i` is a left
inverse of `M - (dt * a_{ii}) • L`, then every DAE stage solution coincides with
`T.forwardDAEStages M L N P_inv dt u₀`. -/
theorem eq_forwardDAEStages_of_isDAEStageSolution {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) {M L : E →ₗ[ℝ] E} {N : E → E} {P_inv : Fin s → E → E}
    {dt : ℝ} {u₀ : E} {X : Fin s → E}
    (hleft : ∀ i : Fin s, ∀ x : E,
      P_inv i ((M - (dt * T.implicit.matrix i i) • L) x) = x)
    (hX : T.IsDAEStageSolution M L N dt u₀ X) :
    X = T.forwardDAEStages M L N P_inv dt u₀ := by
  have hpencil := (isDAEStageSolution_iff_pencil_eq_of_isDIRKExplicit hDIRK M L N dt u₀ X).mp hX
  funext i
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let i : Fin s := ⟨k, hk⟩
    have hprev : ∀ j ∈ Finset.univ.filter (· < i),
        X j = T.forwardDAEStages M L N P_inv dt u₀ j := fun j hj ↦
      ih j.val (Finset.mem_filter.mp hj).2 j.isLt
    have hEq := congrArg (P_inv i) (hpencil i)
    rw [hleft i (X i)] at hEq
    rw [hEq, forwardDAEStages_apply]
    congr 1
    have hsumL : (∑ j ∈ Finset.univ.filter (· < i), T.implicit.matrix i j • L (X j)) =
        ∑ j ∈ Finset.univ.filter (· < i),
          T.implicit.matrix i j • L (T.forwardDAEStages M L N P_inv dt u₀ j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hprev j hj]
    have hsumN : (∑ j ∈ Finset.univ.filter (· < i), T.explicit.matrix i j • N (X j)) =
        ∑ j ∈ Finset.univ.filter (· < i),
          T.explicit.matrix i j • N (T.forwardDAEStages M L N P_inv dt u₀ j) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hprev j hj]
    rw [hsumL, hsumN]

/-- **Forward-substitution unique solvability**: for any DIRK–explicit IMEX Butcher tableau `T`, if
every shifted stage pencil `M - (dt * a_{ii}) • L : E →ₗ[ℝ] E` is bijective, then the semi-discrete
DAE stage system admits a unique stage solution `X : Fin s → E`. -/
theorem existsUnique_isDAEStageSolution {T : IMEXButcherTableau s}
    (hDIRK : T.IsDIRKExplicit) (M L : E →ₗ[ℝ] E) (N : E → E) (dt : ℝ) (u₀ : E)
    (hbij : ∀ i : Fin s, Function.Bijective (M - (dt * T.implicit.matrix i i) • L)) :
    ∃! X : Fin s → E, T.IsDAEStageSolution M L N dt u₀ X := by
  let P : Fin s → (E ≃ₗ[ℝ] E) := fun i ↦ LinearEquiv.ofBijective _ (hbij i)
  let P_inv : Fin s → E → E := fun i y ↦ (P i).symm y
  exact ⟨T.forwardDAEStages M L N P_inv dt u₀,
    T.isDAEStageSolution_forwardDAEStages hDIRK (fun i y ↦ (P i).apply_symm_apply y),
    fun _ hX ↦ T.eq_forwardDAEStages_of_isDAEStageSolution hDIRK
      (fun i x ↦ (P i).symm_apply_apply x) hX⟩

end ForwardSolvability
end IMEXButcherTableau

/-! ### Algebraic Constraint Preservation for Singular Block Mass Matrices -/

section SingularBlockMassMatrix

section MassOperator
variable (V P : Type*) [AddCommMonoid V] [Module ℝ V] [AddCommMonoid P] [Module ℝ P]

/-- The singular block mass operator `diag(I, 0) : (V × P) →ₗ[ℝ] (V × P)` sending `(v, p)` to
`(v, 0)`, modeling differential variables in `V` coupled to algebraic variables in `P`. -/
def daeMassOp : (V × P) →ₗ[ℝ] (V × P) :=
  (LinearMap.inl ℝ V P).comp (LinearMap.fst ℝ V P)

lemma daeMassOp_def : daeMassOp V P = (LinearMap.inl ℝ V P).comp (LinearMap.fst ℝ V P) := rfl

@[simp, grind =] lemma daeMassOp_apply (x : V × P) : daeMassOp V P x = (x.1, 0) := rfl

@[simp, grind =] lemma daeMassOp_comp_daeMassOp :
    (daeMassOp V P).comp (daeMassOp V P) = daeMassOp V P := by ext x <;> simp

/-- Whenever the algebraic space `P` is nontrivial, `daeMassOp V P` is singular (not injective). -/
theorem not_injective_daeMassOp [Nontrivial P] : ¬ Function.Injective (daeMassOp V P) := by
  intro hinj
  obtain ⟨p, hp⟩ := exists_ne (0 : P)
  exact hp (congrArg Prod.snd (hinj (show daeMassOp V P (0, p) = daeMassOp V P (0, 0) by simp)))

end MassOperator

namespace IMEXButcherTableau
section ConstraintPreservation
variable {s : ℕ} {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]

/-- For a semi-discrete DAE with singular block mass matrix `daeMassOp V P` and purely differential
explicit term `(N x).2 = 0`, any stage solution at `dt ≠ 0` satisfies the stagewise weighted
algebraic constraint `∑_j a_{ij} • C (X j) = 0`, where `C = (LinearMap.snd ℝ V P).comp L`. -/
theorem sum_implicit_matrix_smul_snd_eq_zero {T : IMEXButcherTableau s}
    {L : (V × P) →ₗ[ℝ] (V × P)} {N : (V × P) → (V × P)} {dt : ℝ} {u₀ : V × P}
    {X : Fin s → V × P} (hdt : dt ≠ 0) (hN : ∀ x : V × P, (N x).2 = 0)
    (hX : T.IsDAEStageSolution (daeMassOp V P) L N dt u₀ X) (i : Fin s) :
    ∑ j : Fin s, T.implicit.matrix i j • ((LinearMap.snd ℝ V P).comp L) (X j) = 0 := by
  have h2 := congrArg Prod.snd (hX i)
  have hlhs :
      (daeMassOp V P (X i) - dt • ∑ j : Fin s, T.implicit.matrix i j • L (X j)).2 =
        -(dt • ∑ j : Fin s, T.implicit.matrix i j • ((LinearMap.snd ℝ V P).comp L) (X j)) := by
    simp only [Prod.snd_sub, daeMassOp_apply, zero_sub, Prod.smul_snd, Prod.snd_sum]; rfl
  have hrhs : (daeMassOp V P u₀ + dt • ∑ j : Fin s, T.explicit.matrix i j • N (X j)).2 = 0 := by
    simp only [Prod.snd_add, daeMassOp_apply, zero_add, Prod.smul_snd, Prod.snd_sum, hN,
      smul_zero, Finset.sum_const_zero]
  rw [hlhs, hrhs, neg_eq_zero] at h2
  exact (smul_eq_zero.mp h2).resolve_left hdt

private lemma snd_comp_eq_zero_of_prev_zero {T : IMEXButcherTableau s}
    {L : (V × P) →ₗ[ℝ] (V × P)} {N : (V × P) → (V × P)} {dt : ℝ} {u₀ : V × P}
    {X : Fin s → V × P} (hDI : T.implicit.IsDiagonallyImplicit) (hdt : dt ≠ 0)
    (hN : ∀ x : V × P, (N x).2 = 0)
    (hX : T.IsDAEStageSolution (daeMassOp V P) L N dt u₀ X) {i : Fin s}
    (hdiag : T.implicit.matrix i i ≠ 0)
    (hprev : ∀ j : Fin s, j < i →
      T.implicit.matrix i j • ((LinearMap.snd ℝ V P).comp L) (X j) = 0) :
    ((LinearMap.snd ℝ V P).comp L) (X i) = 0 := by
  have hsum := sum_implicit_matrix_smul_snd_eq_zero hdt hN hX i
  rw [sum_eq_diag_add_filter_lt_of_isDiagonallyImplicit hDI i
    (fun j ↦ ((LinearMap.snd ℝ V P).comp L) (X j)),
    Finset.sum_eq_zero fun j hj ↦ hprev j (Finset.mem_filter.mp hj).2, add_zero] at hsum
  exact (smul_eq_zero.mp hsum).resolve_left hdiag

/-- If `T.implicit` is diagonally implicit with all diagonal entries nonzero and `dt ≠ 0`, then
every stage `X i` of a singular-mass DAE solution satisfies the algebraic constraint
`((LinearMap.snd ℝ V P).comp L) (X i) = 0` unconditionally. -/
theorem snd_comp_eq_zero_of_isDiagonallyImplicit {T : IMEXButcherTableau s}
    {L : (V × P) →ₗ[ℝ] (V × P)} {N : (V × P) → (V × P)} {dt : ℝ} {u₀ : V × P}
    {X : Fin s → V × P} (hDI : T.implicit.IsDiagonallyImplicit)
    (hdiag : ∀ i : Fin s, T.implicit.matrix i i ≠ 0) (hdt : dt ≠ 0)
    (hN : ∀ x : V × P, (N x).2 = 0)
    (hX : T.IsDAEStageSolution (daeMassOp V P) L N dt u₀ X) (i : Fin s) :
    ((LinearMap.snd ℝ V P).comp L) (X i) = 0 := by
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    exact snd_comp_eq_zero_of_prev_zero hDI hdt hN hX (hdiag ⟨k, hk⟩) fun j hj ↦ by
      rw [ih j.val hj j.isLt, smul_zero]

/-- For an `(s + 1)`-stage diagonally implicit IMEX tableau whose stages `1, ..., s` have nonzero
implicit diagonal entries `a_{i+1, i+1} ≠ 0`, if stage `0` satisfies the algebraic constraint
`C (X 0) = 0` and `dt ≠ 0`, then every stage `X i` (in particular `X (Fin.last s)`) satisfies
`C (X i) = 0`. -/
theorem snd_comp_eq_zero_of_isDiagonallyImplicit_succ {T : IMEXButcherTableau (s + 1)}
    {L : (V × P) →ₗ[ℝ] (V × P)} {N : (V × P) → (V × P)} {dt : ℝ} {u₀ : V × P}
    {X : Fin (s + 1) → V × P} (hDI : T.implicit.IsDiagonallyImplicit)
    (hdiag : ∀ i : Fin s, T.implicit.matrix i.succ i.succ ≠ 0) (hdt : dt ≠ 0)
    (hN : ∀ x : V × P, (N x).2 = 0)
    (hX : T.IsDAEStageSolution (daeMassOp V P) L N dt u₀ X)
    (h0 : ((LinearMap.snd ℝ V P).comp L) (X 0) = 0) (i : Fin (s + 1)) :
    ((LinearMap.snd ℝ V P).comp L) (X i) = 0 := by
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact h0
    | succ m =>
      exact snd_comp_eq_zero_of_prev_zero hDI hdt hN hX
        (hdiag ⟨m, Nat.lt_of_succ_lt_succ hk⟩) fun j hj ↦ by rw [ih j.val hj j.isLt, smul_zero]

/-- For an ARS-padded `(s + 1)`-stage diagonally implicit IMEX tableau whose first implicit column
vanishes on stages `1, ..., s` (`a_{i+1, 0} = 0`) and whose subsequent implicit diagonal entries
are nonzero (`a_{i+1, i+1} ≠ 0`), every stage `i.succ` satisfies the algebraic constraint
`((LinearMap.snd ℝ V P).comp L) (X i.succ) = 0` unconditionally (even without initial
consistency of `X 0`). -/
theorem snd_comp_succ_eq_zero_of_first_col_zero {T : IMEXButcherTableau (s + 1)}
    {L : (V × P) →ₗ[ℝ] (V × P)} {N : (V × P) → (V × P)} {dt : ℝ} {u₀ : V × P}
    {X : Fin (s + 1) → V × P} (hDI : T.implicit.IsDiagonallyImplicit)
    (hcol0 : ∀ i : Fin s, T.implicit.matrix i.succ 0 = 0)
    (hdiag : ∀ i : Fin s, T.implicit.matrix i.succ i.succ ≠ 0) (hdt : dt ≠ 0)
    (hN : ∀ x : V × P, (N x).2 = 0)
    (hX : T.IsDAEStageSolution (daeMassOp V P) L N dt u₀ X) (i : Fin s) :
    ((LinearMap.snd ℝ V P).comp L) (X i.succ) = 0 := by
  obtain ⟨m, hm⟩ := i
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let idx : Fin s := ⟨m, hm⟩
    exact snd_comp_eq_zero_of_prev_zero hDI hdt hN hX (hdiag idx) fun j hj ↦ by
      cases j using Fin.cases with
      | zero => rw [hcol0 idx, zero_smul]
      | succ r => rw [ih r.val (Nat.lt_of_succ_lt_succ hj) r.isLt, smul_zero]

/-- **Sharp negative witness for non-stiffly-accurate readout**: on any nontrivial real vector
space `V`, there exist a DIRK–explicit, order-1, non-stiffly-accurate IMEX tableau `T`, a linear
DAE operator `L : (V × V) →ₗ[ℝ] (V × V)`, a purely differential explicit term `N`, a consistent
initial state `u₀` (`C u₀ = 0`), and a stage solution `X` satisfying `∀ i, C (X i) = 0` whose
readout `T.odeStageOut L N 1 u₀ X` violates the algebraic constraint `C y₁ = 0`. -/
theorem exists_odeStageOut_snd_comp_ne_zero [Nontrivial V] :
    ∃ (T : IMEXButcherTableau 1) (L : (V × V) →ₗ[ℝ] (V × V)) (N : (V × V) → (V × V))
      (u₀ : V × V) (X : Fin 1 → V × V),
      T.IsDIRKExplicit ∧ T.IsIMEXOrderOne ∧ ¬ T.IsStifflyAccurate ∧ (∀ x, (N x).2 = 0) ∧
        ((LinearMap.snd ℝ V V).comp L) u₀ = 0 ∧
        T.IsDAEStageSolution (daeMassOp V V) L N 1 u₀ X ∧
        (∀ i : Fin 1, ((LinearMap.snd ℝ V V).comp L) (X i) = 0) ∧
        ((LinearMap.snd ℝ V V).comp L) (T.odeStageOut L N 1 u₀ X) ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  let T : IMEXButcherTableau 1 := ⟨implicitMidpointTableau, forwardEulerTableau⟩
  let L : (V × V) →ₗ[ℝ] (V × V) := (LinearMap.snd ℝ V V).prod (LinearMap.fst ℝ V V)
  let N : (V × V) → (V × V) := fun _ ↦ (w, 0)
  refine ⟨T, L, N, (0, 0), fun _ ↦ (0, 0),
    ⟨implicitMidpointTableau_isDiagonallyImplicit, forwardEulerTableau_isExplicit⟩,
    ⟨implicitMidpointTableau_isOrderTwo.isOrderOne, forwardEulerTableau_isOrderOne⟩,
    fun hSA ↦ not_implicitMidpointTableau_isStifflyAccurate hSA.1, fun _ ↦ rfl, rfl, ?_,
    fun _ ↦ rfl, ?_⟩
  · intro i; ext <;> simp [T, L, N]
  · simp [T, L, N, hw]

/-- Negative separation witnesses for `HasSharedNodes`, `IsDIRKExplicit`, `IsNodeConsistent`, and
`IsIMEXOrderOne` on 1-stage IMEX tableaus. -/
theorem exists_not_imex_predicates :
    (∃ T : IMEXButcherTableau 1, ¬ T.HasSharedNodes ∧ ¬ T.IsNodeConsistent) ∧
    (∃ T : IMEXButcherTableau 1, ¬ T.IsDIRKExplicit) ∧
    (∃ T : IMEXButcherTableau 1, ¬ T.IsIMEXOrderOne) := by
  refine ⟨⟨⟨implicitMidpointTableau, forwardEulerTableau⟩, ?_, ?_⟩,
    ⟨⟨backwardEulerTableau, backwardEulerTableau⟩,
      fun hDIRK ↦ not_backwardEulerTableau_isExplicit hDIRK.2⟩,
    ⟨⟨⟨Matrix.of fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩, forwardEulerTableau⟩, ?_⟩⟩
  · intro hc
    have h0 := congrFun hc 0
    norm_num [implicitMidpointTableau_nodes_apply, forwardEulerTableau_nodes_apply] at h0
  · intro hnc
    have h0 := congrFun hnc.2.2 0
    norm_num [implicitMidpointTableau_nodes_apply, forwardEulerTableau_nodes_apply] at h0
  · intro h1; have hi := ButcherTableau.isOrderOne_iff.mp h1.1; simp at hi

/-- Negative witness for `IsDAEStageSolution`: on any nontrivial real vector space `E`, the zero
stage tuple fails to solve the identity-mass system with nonzero initial state `u₀`. -/
theorem exists_not_isDAEStageSolution {E : Type*} [AddCommGroup E] [Module ℝ E] [Nontrivial E]
    (T : IMEXButcherTableau (s + 1)) :
    ∃ u₀ : E, ¬ T.IsDAEStageSolution LinearMap.id 0 (fun _ ↦ 0) 1 u₀ (fun _ ↦ 0) := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  exact ⟨u₀, fun hX ↦ by have h0 := hX 0; simp at h0; exact hu₀ h0.symm⟩

end ConstraintPreservation
end IMEXButcherTableau
end SingularBlockMassMatrix

/-! ### Canonical Ascher–Ruuth–Spiteri IMEX-RK Tableaus -/

section CanonicalARSTableaus

/-- The 2-stage (1-implicit, 1-explicit, order-1) stiffly accurate Ascher–Ruuth–Spiteri IMEX-RK
tableau `ARS(1,1,1)` (`RK111`): implicit `(A, b, c)` with `A = [[0, 0], [0, 1]]`, `b = [0, 1]`,
`c = [0, 1]`, and explicit `(Â, b̂, ĉ)` with `Â = [[0, 0], [1, 0]]`, `b̂ = [1, 0]`, `ĉ = [0, 1]`. -/
def ars111Tableau : IMEXButcherTableau 2 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.val, j.val with | 1, 1 => 1 | _, _ => 0
      weights := fun i ↦ match i.val with | 0 => 0 | _ => 1
      nodes := fun i ↦ match i.val with | 0 => 0 | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 | _, _ => 0
      weights := fun i ↦ match i.val with | 0 => 1 | _ => 0
      nodes := fun i ↦ match i.val with | 0 => 0 | _ => 1 }

lemma ars111Tableau_def :
    ars111Tableau =
      ⟨⟨Matrix.of fun i j ↦ match i.val, j.val with | 1, 1 => 1 | _, _ => 0,
        fun i ↦ match i.val with | 0 => 0 | _ => 1,
        fun i ↦ match i.val with | 0 => 0 | _ => 1⟩,
       ⟨Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 | _, _ => 0,
        fun i ↦ match i.val with | 0 => 1 | _ => 0,
        fun i ↦ match i.val with | 0 => 0 | _ => 1⟩⟩ := rfl

@[simp, grind =] lemma ars111Tableau_implicit_matrix_zero_zero :
    ars111Tableau.implicit.matrix 0 0 = 0 := rfl

@[simp, grind =] lemma ars111Tableau_implicit_matrix_zero_one :
    ars111Tableau.implicit.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma ars111Tableau_implicit_matrix_one_zero :
    ars111Tableau.implicit.matrix 1 0 = 0 := rfl

@[simp, grind =] lemma ars111Tableau_implicit_matrix_one_one :
    ars111Tableau.implicit.matrix 1 1 = 1 := rfl

@[simp, grind =] lemma ars111Tableau_implicit_weights_zero :
    ars111Tableau.implicit.weights 0 = 0 := rfl

@[simp, grind =] lemma ars111Tableau_implicit_weights_one :
    ars111Tableau.implicit.weights 1 = 1 := rfl

@[simp, grind =] lemma ars111Tableau_implicit_nodes_zero :
    ars111Tableau.implicit.nodes 0 = 0 := rfl

@[simp, grind =] lemma ars111Tableau_implicit_nodes_one :
    ars111Tableau.implicit.nodes 1 = 1 := rfl

@[simp, grind =] lemma ars111Tableau_explicit_matrix_zero_zero :
    ars111Tableau.explicit.matrix 0 0 = 0 := rfl

@[simp, grind =] lemma ars111Tableau_explicit_matrix_zero_one :
    ars111Tableau.explicit.matrix 0 1 = 0 := rfl

@[simp, grind =] lemma ars111Tableau_explicit_matrix_one_zero :
    ars111Tableau.explicit.matrix 1 0 = 1 := rfl

@[simp, grind =] lemma ars111Tableau_explicit_matrix_one_one :
    ars111Tableau.explicit.matrix 1 1 = 0 := rfl

@[simp, grind =] lemma ars111Tableau_explicit_weights_zero :
    ars111Tableau.explicit.weights 0 = 1 := rfl

@[simp, grind =] lemma ars111Tableau_explicit_weights_one :
    ars111Tableau.explicit.weights 1 = 0 := rfl

@[simp, grind =] lemma ars111Tableau_explicit_nodes_zero :
    ars111Tableau.explicit.nodes 0 = 0 := rfl

@[simp, grind =] lemma ars111Tableau_explicit_nodes_one :
    ars111Tableau.explicit.nodes 1 = 1 := rfl

/-- `ars111Tableau` is node-consistent (including shared nodes `c = ĉ`). -/
theorem ars111Tableau_isNodeConsistent : ars111Tableau.IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff, IMEXButcherTableau.hasSharedNodes_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, rfl⟩ <;> fin_cases i <;> simp [Fin.sum_univ_two]

/-- `ars111Tableau` is DIRK–explicit. -/
theorem ars111Tableau_isDIRKExplicit : ars111Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;> simp_all

/-- `ars111Tableau` is stiffly accurate in both its implicit and explicit components. -/
theorem ars111Tableau_isStifflyAccurate : ars111Tableau.IsStifflyAccurate := by
  rw [IMEXButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff,
    ButcherTableau.isStifflyAccurate_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> rfl

/-- `ars111Tableau` satisfies the classical order-1 IMEX conditions. -/
theorem ars111Tableau_isIMEXOrderOne : ars111Tableau.IsIMEXOrderOne := by
  rw [IMEXButcherTableau.isIMEXOrderOne_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderOne_iff]
  simp [Fin.sum_univ_two]

/-- `ars111Tableau` does not satisfy the order-2 IMEX conditions. -/
theorem not_ars111Tableau_isIMEXOrderTwo : ¬ ars111Tableau.IsIMEXOrderTwo := by
  rw [IMEXButcherTableau.isIMEXOrderTwo_iff, ButcherTableau.isOrderTwo_iff]
  intro h; have h2 := h.1.2; simp [Fin.sum_univ_two] at h2

/-- Stage-1 reduction for `ars111Tableau`: when `X 0 = u₀`, the semi-discrete DAE stage system
reduces to a single implicit linear solve `(M - dt • L) (X 1) = M u₀ + dt • N u₀`. -/
theorem ars111Tableau_stage_one_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M L : E →ₗ[ℝ] E} {N : E → E} {dt : ℝ} {u₀ : E} {X : Fin 2 → E}
    (hX : ars111Tableau.IsDAEStageSolution M L N dt u₀ X) (h0 : X 0 = u₀) :
    (M - dt • L) (X 1) = M u₀ + dt • N u₀ := by
  have h1 := hX 1
  simp only [Fin.sum_univ_two, ars111Tableau_implicit_matrix_one_zero,
    ars111Tableau_implicit_matrix_one_one, ars111Tableau_explicit_matrix_one_zero,
    ars111Tableau_explicit_matrix_one_one, zero_smul, one_smul, zero_add, add_zero, h0] at h1
  simpa [LinearMap.sub_apply, LinearMap.smul_apply] using h1

/-- Exact characterization of `ars111Tableau` DAE stage solutions with `X 0 = u₀`. -/
theorem ars111Tableau_isDAEStageSolution_iff_of_stage_zero {E : Type*} [AddCommGroup E]
    [Module ℝ E] {M L : E →ₗ[ℝ] E} {N : E → E} {dt : ℝ} {u₀ : E} {X : Fin 2 → E}
    (h0 : X 0 = u₀) :
    ars111Tableau.IsDAEStageSolution M L N dt u₀ X ↔ (M - dt • L) (X 1) = M u₀ + dt • N u₀ := by
  refine ⟨fun hX ↦ ars111Tableau_stage_one_eq hX h0, fun h1 i ↦ ?_⟩
  fin_cases i
  · simp [Fin.sum_univ_two, h0]
  · simpa [Fin.sum_univ_two, h0, LinearMap.sub_apply, LinearMap.smul_apply] using h1

/-- Unconditional algebraic constraint preservation at the final stage of `ars111Tableau` for
singular block mass matrices `daeMassOp V P` when `dt ≠ 0` and `(N x).2 = 0`. -/
theorem ars111Tableau_snd_comp_last_eq_zero {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup P] [Module ℝ P] {L : (V × P) →ₗ[ℝ] (V × P)} {N : (V × P) → (V × P)}
    {dt : ℝ} {u₀ : V × P} {X : Fin 2 → V × P} (hdt : dt ≠ 0) (hN : ∀ x, (N x).2 = 0)
    (hX : ars111Tableau.IsDAEStageSolution (daeMassOp V P) L N dt u₀ X) :
    ((LinearMap.snd ℝ V P).comp L) (X (Fin.last 1)) = 0 :=
  ars111Tableau.snd_comp_succ_eq_zero_of_first_col_zero ars111Tableau_isDIRKExplicit.1
    (fun i ↦ by fin_cases i; rfl) (fun i ↦ by fin_cases i; norm_num) hdt hN hX 0

/-- The 5-stage (4-implicit, 4-explicit, order-3) stiffly accurate Ascher–Ruuth–Spiteri IMEX-RK
tableau `ARS(4,4,3)` (`RK443`) with shared nodes `c = ĉ = (0, 1/2, 2/3, 1/2, 1)` and uniform
implicit diagonal `γ = 1 / 2` on stages `1, 2, 3, 4`. -/
noncomputable def ars443Tableau : IMEXButcherTableau 5 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.val, j.val with
        | 1, 1 => 1 / 2 | 2, 1 => 1 / 6 | 2, 2 => 1 / 2
        | 3, 1 => -1 / 2 | 3, 2 => 1 / 2 | 3, 3 => 1 / 2
        | 4, 1 => 3 / 2 | 4, 2 => -3 / 2 | 4, 3 => 1 / 2 | 4, 4 => 1 / 2 | _, _ => 0
      weights := fun i ↦ match i.val with
        | 0 => 0 | 1 => 3 / 2 | 2 => -3 / 2 | 3 => 1 / 2 | _ => 1 / 2
      nodes := fun i ↦ match i.val with
        | 0 => 0 | 1 => 1 / 2 | 2 => 2 / 3 | 3 => 1 / 2 | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.val, j.val with
        | 1, 0 => 1 / 2 | 2, 0 => 11 / 18 | 2, 1 => 1 / 18
        | 3, 0 => 5 / 6 | 3, 1 => -5 / 6 | 3, 2 => 1 / 2
        | 4, 0 => 1 / 4 | 4, 1 => 7 / 4 | 4, 2 => 3 / 4 | 4, 3 => -7 / 4 | _, _ => 0
      weights := fun i ↦ match i.val with
        | 0 => 1 / 4 | 1 => 7 / 4 | 2 => 3 / 4 | 3 => -7 / 4 | _ => 0
      nodes := fun i ↦ match i.val with
        | 0 => 0 | 1 => 1 / 2 | 2 => 2 / 3 | 3 => 1 / 2 | _ => 1 }

lemma ars443Tableau_def :
    ars443Tableau =
      ⟨⟨Matrix.of fun i j ↦ match i.val, j.val with
          | 1, 1 => 1 / 2 | 2, 1 => 1 / 6 | 2, 2 => 1 / 2
          | 3, 1 => -1 / 2 | 3, 2 => 1 / 2 | 3, 3 => 1 / 2
          | 4, 1 => 3 / 2 | 4, 2 => -3 / 2 | 4, 3 => 1 / 2 | 4, 4 => 1 / 2 | _, _ => 0,
        fun i ↦ match i.val with | 0 => 0 | 1 => 3 / 2 | 2 => -3 / 2 | 3 => 1 / 2 | _ => 1 / 2,
        fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 2 | 2 => 2 / 3 | 3 => 1 / 2 | _ => 1⟩,
       ⟨Matrix.of fun i j ↦ match i.val, j.val with
          | 1, 0 => 1 / 2 | 2, 0 => 11 / 18 | 2, 1 => 1 / 18
          | 3, 0 => 5 / 6 | 3, 1 => -5 / 6 | 3, 2 => 1 / 2
          | 4, 0 => 1 / 4 | 4, 1 => 7 / 4 | 4, 2 => 3 / 4 | 4, 3 => -7 / 4 | _, _ => 0,
        fun i ↦ match i.val with | 0 => 1 / 4 | 1 => 7 / 4 | 2 => 3 / 4 | 3 => -7 / 4 | _ => 0,
        fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 2 | 2 => 2 / 3 | 3 => 1 / 2 | _ => 1⟩⟩ := rfl

/-- All four implicit stages `1, 2, 3, 4` of `ars443Tableau` share the uniform diagonal entry
`1 / 2`. -/
@[simp, grind =] theorem ars443Tableau_implicit_diag_succ (i : Fin 4) :
    ars443Tableau.implicit.matrix i.succ i.succ = 1 / 2 := by fin_cases i <;> rfl

/-- Column `0` of the implicit matrix of `ars443Tableau` vanishes identically. -/
@[simp, grind =] theorem ars443Tableau_implicit_col_zero (i : Fin 5) :
    ars443Tableau.implicit.matrix i 0 = 0 := by fin_cases i <;> rfl

/-- `ars443Tableau` has shared stage nodes `c = ĉ`. -/
theorem ars443Tableau_hasSharedNodes : ars443Tableau.HasSharedNodes := rfl

/-- `ars443Tableau` is node-consistent (including shared nodes `c = ĉ`). -/
theorem ars443Tableau_isNodeConsistent : ars443Tableau.IsNodeConsistent := by
  rw [IMEXButcherTableau.isNodeConsistent_iff, ButcherTableau.isNodeConsistent_iff,
    ButcherTableau.isNodeConsistent_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ars443Tableau_hasSharedNodes⟩ <;>
    fin_cases i <;> simp [Fin.sum_univ_five, ars443Tableau] <;> norm_num

/-- `ars443Tableau` is DIRK–explicit. -/
theorem ars443Tableau_isDIRKExplicit : ars443Tableau.IsDIRKExplicit := by
  rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
    ButcherTableau.isExplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp_all [ars443Tableau]

/-- `ars443Tableau` is stiffly accurate in both its implicit and explicit components. -/
theorem ars443Tableau_isStifflyAccurate : ars443Tableau.IsStifflyAccurate := by
  rw [IMEXButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff,
    ButcherTableau.isStifflyAccurate_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> rfl

/-- `ars443Tableau` satisfies all classical and coupled order-3 IMEX Butcher conditions. -/
theorem ars443Tableau_isIMEXOrderThree : ars443Tableau.IsIMEXOrderThree := by
  rw [IMEXButcherTableau.isIMEXOrderThree_iff_of_hasSharedNodes ars443Tableau_hasSharedNodes,
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff,
    ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [Fin.sum_univ_five] <;>
    norm_num [ars443Tableau]

/-- Unconditional algebraic constraint preservation at the final stage of `ars443Tableau` for
singular block mass matrices `daeMassOp V P` when `dt ≠ 0` and `(N x).2 = 0`. -/
theorem ars443Tableau_snd_comp_last_eq_zero {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup P] [Module ℝ P] {L : (V × P) →ₗ[ℝ] (V × P)} {N : (V × P) → (V × P)}
    {dt : ℝ} {u₀ : V × P} {X : Fin 5 → V × P} (hdt : dt ≠ 0) (hN : ∀ x, (N x).2 = 0)
    (hX : ars443Tableau.IsDAEStageSolution (daeMassOp V P) L N dt u₀ X) :
    ((LinearMap.snd ℝ V P).comp L) (X (Fin.last 4)) = 0 :=
  ars443Tableau.snd_comp_succ_eq_zero_of_first_col_zero ars443Tableau_isDIRKExplicit.1
    (fun i ↦ ars443Tableau_implicit_col_zero i.succ)
    (fun i ↦ by rw [ars443Tableau_implicit_diag_succ]; norm_num)
    hdt hN hX (Fin.last 3)

end CanonicalARSTableaus
