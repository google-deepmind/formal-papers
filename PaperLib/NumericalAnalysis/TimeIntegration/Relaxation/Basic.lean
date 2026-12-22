module

public import PaperLib.NumericalAnalysis.TimeIntegration.Relaxation.AnalyticOrder

/-!
# Embedded Runge–Kutta Sets, Multiple Relaxation Operators, and Linear/Affine Invariants

Embedded Runge–Kutta sets `(A, b^0, ..., b^{ℓ-1}, c)` (`EmbeddedButcherSet`), order-profile and
consistency predicates, multiple-relaxation Runge–Kutta (MRRK) search directions, relaxation
updates, Euclidean synthesis and Jacobian–direction operators, and exact preservation of linear,
autonomous affine, and space–time affine invariants.

## Main declarations

- `NumericalAnalysis.EmbeddedButcherSet`, `NumericalAnalysis.EmbeddedButcherSet.toButcherTableau`
  (`toButcherTableau_def`, `toButcherTableau_matrix`, `toButcherTableau_weights`,
  `toButcherTableau_nodes`).
- `NumericalAnalysis.EmbeddedButcherSet.IsNodeConsistent`,
  `NumericalAnalysis.EmbeddedButcherSet.IsExplicit`,
  `NumericalAnalysis.EmbeddedButcherSet.IsWeightConsistent`,
  `NumericalAnalysis.EmbeddedButcherSet.HasOrderProfile`,
  `NumericalAnalysis.EmbeddedButcherSet.HasMinOrder`.
- `NumericalAnalysis.EmbeddedButcherSet.mrrkTotalGamma`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkTotalTime`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkDirection`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkStepUpdate`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkUpdate`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkUpdate_eq_add_smul_effWeights`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkStepUpdate_add_neg_single_zero`.
- `NumericalAnalysis.EmbeddedButcherSet.mrrkDirOp`,
  `NumericalAnalysis.EmbeddedButcherSet.norm_mrrkDirOp_apply_le`,
  `NumericalAnalysis.EmbeddedButcherSet.norm_mrrkDirOp_le`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkGradDirMatrix`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkGradDirMatrix_toEuclideanLin`.
- `NumericalAnalysis.EmbeddedButcherSet.mrrkStepUpdate_preserves_affine`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkUpdate_preserves_affine`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkUpdate_preserves_linear`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkUpdate_spaceTime_sub_eq`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkUpdate_preserves_spaceTime_iff`,
  `NumericalAnalysis.EmbeddedButcherSet.mrrkUpdate_preserves_spaceTime_iff_weightConsistent`.

## References

* Abhijit Biswas, David I. Ketcheson, *Multiple-Relaxation Runge Kutta Methods for Conservative
  Dynamical Systems*, arXiv:2302.05235 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

/-! ### Embedded Runge–Kutta Sets, MRRK Operators, and Linear/Affine Invariants -/

/-- An `ℓ`-embedded `s`-stage Runge–Kutta set `(A, b⁰, ..., b^{ℓ-1}, c)` pairing a shared
`s × s` stage matrix `A` and node vector `c` with `ℓ` readout weight vectors `b^i`. -/
@[ext]
structure EmbeddedButcherSet (s ℓ : ℕ) where
  /-- The shared `s × s` Runge–Kutta stage matrix `A = (a_{jk})`. -/
  matrix : Matrix (Fin s) (Fin s) ℝ
  /-- The `ℓ` readout weight vectors `b^i : Fin s → ℝ` (`i : Fin ℓ`). -/
  weights : Fin ℓ → Fin s → ℝ
  /-- The shared `s`-component stage abscissa (node) vector `c = (c_j)`. -/
  nodes : Fin s → ℝ

namespace EmbeddedButcherSet

section Predicates
variable {s ℓ : ℕ}

/-- The `i`-th component Butcher tableau `(T.matrix, T.weights i, T.nodes)` of `T`. -/
@[expose] def toButcherTableau (T : EmbeddedButcherSet s ℓ) (i : Fin ℓ) : ButcherTableau s :=
  ⟨T.matrix, T.weights i, T.nodes⟩

/-- Definitional unfolding of `EmbeddedButcherSet.toButcherTableau`. -/
lemma toButcherTableau_def (T : EmbeddedButcherSet s ℓ) (i : Fin ℓ) :
    T.toButcherTableau i = ⟨T.matrix, T.weights i, T.nodes⟩ := by rfl

/-- The stage matrix of `T.toButcherTableau i` equals `T.matrix`. -/
@[simp, grind =] lemma toButcherTableau_matrix (T : EmbeddedButcherSet s ℓ) (i : Fin ℓ) :
    (T.toButcherTableau i).matrix = T.matrix := by rfl

/-- The weight vector of `T.toButcherTableau i` equals `T.weights i`. -/
@[simp, grind =] lemma toButcherTableau_weights (T : EmbeddedButcherSet s ℓ) (i : Fin ℓ) :
    (T.toButcherTableau i).weights = T.weights i := by rfl

/-- The node vector of `T.toButcherTableau i` equals `T.nodes`. -/
@[simp, grind =] lemma toButcherTableau_nodes (T : EmbeddedButcherSet s ℓ) (i : Fin ℓ) :
    (T.toButcherTableau i).nodes = T.nodes := by rfl

/-- An embedded Runge–Kutta set `T` is node-consistent if `c_j = ∑ k, a_{jk}` for all `j`. -/
@[expose] def IsNodeConsistent (T : EmbeddedButcherSet s ℓ) : Prop :=
  ∀ j : Fin s, T.nodes j = ∑ k : Fin s, T.matrix j k

/-- Definitional unfolding of `EmbeddedButcherSet.IsNodeConsistent`. -/
lemma isNodeConsistent_def (T : EmbeddedButcherSet s ℓ) :
    T.IsNodeConsistent = ∀ j : Fin s, T.nodes j = ∑ k : Fin s, T.matrix j k := by rfl

/-- Characterization of `EmbeddedButcherSet.IsNodeConsistent`. -/
@[simp, grind =] lemma isNodeConsistent_iff {T : EmbeddedButcherSet s ℓ} :
    T.IsNodeConsistent ↔ ∀ j : Fin s, T.nodes j = ∑ k : Fin s, T.matrix j k := by
  exact Iff.rfl

/-- Transfer of node consistency from `EmbeddedButcherSet` to `toButcherTableau i`. -/
theorem IsNodeConsistent.toButcherTableau {T : EmbeddedButcherSet s ℓ}
    (h : T.IsNodeConsistent) (i : Fin ℓ) : (T.toButcherTableau i).IsNodeConsistent := h

/-- An embedded Runge–Kutta set `T` is explicit if `a_{jk} = 0` whenever `j ≤ k`. -/
@[expose] def IsExplicit (T : EmbeddedButcherSet s ℓ) : Prop :=
  ∀ j k : Fin s, j ≤ k → T.matrix j k = 0

/-- Definitional unfolding of `EmbeddedButcherSet.IsExplicit`. -/
lemma isExplicit_def (T : EmbeddedButcherSet s ℓ) :
    T.IsExplicit = ∀ j k : Fin s, j ≤ k → T.matrix j k = 0 := by rfl

/-- Characterization of `EmbeddedButcherSet.IsExplicit`. -/
@[simp, grind =] lemma isExplicit_iff {T : EmbeddedButcherSet s ℓ} :
    T.IsExplicit ↔ ∀ j k : Fin s, j ≤ k → T.matrix j k = 0 := by exact Iff.rfl

/-- Transfer of explicitness from `EmbeddedButcherSet` to `toButcherTableau i`. -/
theorem IsExplicit.toButcherTableau {T : EmbeddedButcherSet s ℓ}
    (h : T.IsExplicit) (i : Fin ℓ) : (T.toButcherTableau i).IsExplicit := h

/-- An embedded Runge–Kutta set `T` is weight-consistent if `∑ j, b^i_j = 1` for every `i`. -/
@[expose] def IsWeightConsistent (T : EmbeddedButcherSet s ℓ) : Prop :=
  ∀ i : Fin ℓ, (∑ j : Fin s, T.weights i j) = 1

/-- Definitional unfolding of `EmbeddedButcherSet.IsWeightConsistent`. -/
lemma isWeightConsistent_def (T : EmbeddedButcherSet s ℓ) :
    T.IsWeightConsistent = ∀ i : Fin ℓ, (∑ j : Fin s, T.weights i j) = 1 := by rfl

/-- Characterization of `EmbeddedButcherSet.IsWeightConsistent`. -/
@[simp, grind =] lemma isWeightConsistent_iff {T : EmbeddedButcherSet s ℓ} :
    T.IsWeightConsistent ↔ ∀ i : Fin ℓ, (∑ j : Fin s, T.weights i j) = 1 := by exact Iff.rfl

/-- Transfer of weight consistency from `EmbeddedButcherSet` to `IsOrderOne` on `i`. -/
theorem IsWeightConsistent.isOrderOne_toButcherTableau {T : EmbeddedButcherSet s ℓ}
    (h : T.IsWeightConsistent) (i : Fin ℓ) : (T.toButcherTableau i).IsOrderOne := h i

/-- An embedded Runge–Kutta set `T` has order profile `p : Fin ℓ → ℕ` at universe `u` if each
component `T.toButcherTableau i` has analytic order `p i`. -/
@[expose] def HasOrderProfile.{u} (T : EmbeddedButcherSet s ℓ) (p : Fin ℓ → ℕ) : Prop :=
  ∀ i : Fin ℓ, (T.toButcherTableau i).HasOrder.{u} (p i)

/-- Definitional unfolding of `EmbeddedButcherSet.HasOrderProfile`. -/
lemma hasOrderProfile_def.{u} (T : EmbeddedButcherSet s ℓ) (p : Fin ℓ → ℕ) :
    T.HasOrderProfile.{u} p = ∀ i : Fin ℓ, (T.toButcherTableau i).HasOrder.{u} (p i) := by rfl

/-- Characterization of `EmbeddedButcherSet.HasOrderProfile`. -/
@[simp, grind =] lemma hasOrderProfile_iff.{u} {T : EmbeddedButcherSet s ℓ} {p : Fin ℓ → ℕ} :
    T.HasOrderProfile.{u} p ↔ ∀ i : Fin ℓ, (T.toButcherTableau i).HasOrder.{u} (p i) := by
  exact Iff.rfl

/-- Transfer of `HasOrderProfile` to `toButcherTableau i`. -/
theorem HasOrderProfile.toButcherTableau.{u} {T : EmbeddedButcherSet s ℓ} {p : Fin ℓ → ℕ}
    (h : T.HasOrderProfile.{u} p) (i : Fin ℓ) : (T.toButcherTableau i).HasOrder.{u} (p i) := h i

/-- An embedded Runge–Kutta set `T` has minimum analytic order `p : ℕ` at universe `u` if every
component `T.toButcherTableau i` has analytic order `p`. -/
@[expose] def HasMinOrder.{u} (T : EmbeddedButcherSet s ℓ) (p : ℕ) : Prop :=
  ∀ i : Fin ℓ, (T.toButcherTableau i).HasOrder.{u} p

/-- Definitional unfolding of `EmbeddedButcherSet.HasMinOrder`. -/
lemma hasMinOrder_def.{u} (T : EmbeddedButcherSet s ℓ) (p : ℕ) :
    T.HasMinOrder.{u} p = ∀ i : Fin ℓ, (T.toButcherTableau i).HasOrder.{u} p := by rfl

/-- Characterization of `EmbeddedButcherSet.HasMinOrder`. -/
@[simp, grind =] lemma hasMinOrder_iff.{u} {T : EmbeddedButcherSet s ℓ} {p : ℕ} :
    T.HasMinOrder.{u} p ↔ ∀ i : Fin ℓ, (T.toButcherTableau i).HasOrder.{u} p := by exact Iff.rfl

/-- Transfer of `HasMinOrder` to `toButcherTableau i`. -/
theorem HasMinOrder.toButcherTableau.{u} {T : EmbeddedButcherSet s ℓ} {p : ℕ}
    (h : T.HasMinOrder.{u} p) (i : Fin ℓ) : (T.toButcherTableau i).HasOrder.{u} p := h i

/-- A uniform minimum order `p` induces the constant order profile `fun _ ↦ p`. -/
theorem HasMinOrder.hasOrderProfile.{u} {T : EmbeddedButcherSet s ℓ} {p : ℕ}
    (h : T.HasMinOrder.{u} p) : T.HasOrderProfile.{u} (fun _ ↦ p) := h

end Predicates

section StepOperators
variable {s ℓ : ℕ}

/-- Total relaxation parameter `Γ = ∑ i, γ i`. -/
def mrrkTotalGamma (γ : Fin ℓ → ℝ) : ℝ := ∑ i : Fin ℓ, γ i

/-- Definitional unfolding of `mrrkTotalGamma`. -/
lemma mrrkTotalGamma_def : mrrkTotalGamma = fun γ : Fin ℓ → ℝ ↦ ∑ i : Fin ℓ, γ i := by rfl

/-- Evaluation formula for `mrrkTotalGamma`. -/
@[simp, grind =] lemma mrrkTotalGamma_apply (γ : Fin ℓ → ℝ) :
    mrrkTotalGamma γ = ∑ i : Fin ℓ, γ i := by rfl

/-- Total relaxation parameter at `γ = 0` equals `0`. -/
@[grind =] lemma mrrkTotalGamma_zero : mrrkTotalGamma (0 : Fin ℓ → ℝ) = 0 := by
  simp [mrrkTotalGamma]

/-- Total relaxation parameter at `-Pi.single k 1` equals `-1`. -/
@[grind =] lemma mrrkTotalGamma_neg_single (k : Fin ℓ) :
    mrrkTotalGamma (-Pi.single k (1 : ℝ)) = -1 := by simp [mrrkTotalGamma]

/-- Relaxation-shifted time node `t₀ + (1 + Γ) * h`. -/
def mrrkTotalTime (t₀ h Γ : ℝ) : ℝ := t₀ + (1 + Γ) * h

/-- Definitional unfolding of `mrrkTotalTime`. -/
lemma mrrkTotalTime_def (t₀ h : ℝ) : mrrkTotalTime t₀ h = fun Γ ↦ t₀ + (1 + Γ) * h := by rfl

/-- Evaluation formula for `mrrkTotalTime`. -/
@[simp, grind =] lemma mrrkTotalTime_apply (t₀ h Γ : ℝ) :
    mrrkTotalTime t₀ h Γ = t₀ + (1 + Γ) * h := by rfl

/-- At `Γ = -1`, `mrrkTotalTime t₀ h (-1)` returns `t₀`. -/
@[grind =] lemma mrrkTotalTime_neg_one (t₀ h : ℝ) : mrrkTotalTime t₀ h (-1) = t₀ := by simp

section Algebraic
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Embedded search-direction increment `d_i = ∑ j, b^i_j • f(t₀ + h c_j, Y_j)` for `i : Fin ℓ`. -/
def mrrkDirection (T : EmbeddedButcherSet s ℓ) (f : ℝ → E → E) (t₀ h : ℝ) (Y : Fin s → E)
    (i : Fin ℓ) : E :=
  ∑ j : Fin s, T.weights i j • f (t₀ + h * T.nodes j) (Y j)

/-- Definitional unfolding of `mrrkDirection`. -/
lemma mrrkDirection_def (T : EmbeddedButcherSet s ℓ) (f : ℝ → E → E) (t₀ h : ℝ) (Y : Fin s → E) :
    T.mrrkDirection f t₀ h Y =
      fun i ↦ ∑ j : Fin s, T.weights i j • f (t₀ + h * T.nodes j) (Y j) := by rfl

/-- Evaluation formula for `mrrkDirection`. -/
@[simp, grind =] lemma mrrkDirection_apply (T : EmbeddedButcherSet s ℓ) (f : ℝ → E → E)
    (t₀ h : ℝ) (Y : Fin s → E) (i : Fin ℓ) :
    T.mrrkDirection f t₀ h Y i = ∑ j : Fin s, T.weights i j • f (t₀ + h * T.nodes j) (Y j) := by
  rfl

/-- Generalized MRRK state update `uNext + h • ∑ i, γ i • d i` along search directions `d`. -/
def mrrkStepUpdate (uNext : E) (h : ℝ) (d : Fin ℓ → E) (γ : Fin ℓ → ℝ) : E :=
  uNext + h • ∑ i : Fin ℓ, γ i • d i

/-- Definitional unfolding of `mrrkStepUpdate`. -/
lemma mrrkStepUpdate_def (uNext : E) (h : ℝ) (d : Fin ℓ → E) :
    mrrkStepUpdate uNext h d = fun γ ↦ uNext + h • ∑ i : Fin ℓ, γ i • d i := by rfl

/-- Evaluation formula for `mrrkStepUpdate`. -/
@[simp, grind =] lemma mrrkStepUpdate_apply (uNext : E) (h : ℝ) (d : Fin ℓ → E)
    (γ : Fin ℓ → ℝ) : mrrkStepUpdate uNext h d γ = uNext + h • ∑ i : Fin ℓ, γ i • d i := by rfl

/-- At `γ = 0`, `mrrkStepUpdate` reduces to the base step `uNext`. -/
@[grind =] lemma mrrkStepUpdate_zero (uNext : E) (h : ℝ) (d : Fin ℓ → E) :
    mrrkStepUpdate uNext h d 0 = uNext := by simp

/-- Canonical MRRK update formed from the primary tableau `T.toButcherTableau 0` and embedded
search directions `T.mrrkDirection f t₀ h Y`. -/
def mrrkUpdate [NeZero ℓ] (T : EmbeddedButcherSet s ℓ) (f : ℝ → E → E) (t₀ h : ℝ)
    (y₀ : E) (Y : Fin s → E) (γ : Fin ℓ → ℝ) : E :=
  mrrkStepUpdate ((T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y) h
    (T.mrrkDirection f t₀ h Y) γ

/-- Definitional unfolding of `mrrkUpdate`. -/
lemma mrrkUpdate_def [NeZero ℓ] (T : EmbeddedButcherSet s ℓ) (f : ℝ → E → E) (t₀ h : ℝ)
    (y₀ : E) (Y : Fin s → E) :
    T.mrrkUpdate f t₀ h y₀ Y =
      fun γ ↦ mrrkStepUpdate ((T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y) h
        (T.mrrkDirection f t₀ h Y) γ := by rfl

/-- Evaluation formula for `mrrkUpdate`. -/
@[simp, grind =] lemma mrrkUpdate_apply [NeZero ℓ] (T : EmbeddedButcherSet s ℓ)
    (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) (γ : Fin ℓ → ℝ) :
    T.mrrkUpdate f t₀ h y₀ Y γ =
      mrrkStepUpdate ((T.toButcherTableau 0).stageOutNonauto f t₀ h y₀ Y) h
        (T.mrrkDirection f t₀ h Y) γ := by rfl

/-- Expanded effective-weight formula `y₀ + h • ∑ j, (b⁰_j + ∑ i, γ_i b^i_j) • f_j` for
`mrrkUpdate`. -/
theorem mrrkUpdate_eq_add_smul_effWeights [NeZero ℓ] (T : EmbeddedButcherSet s ℓ)
    (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) (γ : Fin ℓ → ℝ) :
    T.mrrkUpdate f t₀ h y₀ Y γ =
      y₀ + h • ∑ j : Fin s,
        (T.weights 0 j + ∑ i : Fin ℓ, γ i * T.weights i j) • f (t₀ + h * T.nodes j) (Y j) := by
  rw [mrrkUpdate_apply, mrrkStepUpdate_apply, ButcherTableau.stageOutNonauto_apply]
  simp only [toButcherTableau_weights, toButcherTableau_nodes, mrrkDirection_apply, add_assoc,
    ← smul_add]
  congr 2; simp_rw [Finset.smul_sum, smul_smul]; conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_smul, add_smul]

end Algebraic

section GroupSpurious
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Spurious zero-step root `γ = -Pi.single 0 1`: evaluating `mrrkStepUpdate (y₀ + h • d 0)` at
`-Pi.single 0 1` returns `y₀`. -/
theorem mrrkStepUpdate_add_neg_single_zero [NeZero ℓ] (y₀ : E) (h : ℝ) (d : Fin ℓ → E) :
    mrrkStepUpdate (y₀ + h • d 0) h d (-Pi.single 0 1) = y₀ := by
  rw [mrrkStepUpdate_apply]
  have hsum : (∑ i : Fin ℓ, (-Pi.single (0 : Fin ℓ) (1 : ℝ) : Fin ℓ → ℝ) i • d i) = -d 0 := by
    simp [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  rw [hsum, smul_neg, add_assoc, add_neg_cancel, add_zero]

end GroupSpurious

section NormedOperators

/-- Continuous linear synthesis operator `D γ = ∑ i, γ i • d i` from `EuclideanSpace ℝ (Fin ℓ)`
into `E`. -/
noncomputable def mrrkDirOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Fin ℓ → E) : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] E :=
  ∑ i : Fin ℓ, (PiLp.proj 2 (fun _ : Fin ℓ ↦ ℝ) i).smulRight (d i)

/-- Definitional unfolding of `mrrkDirOp`. -/
lemma mrrkDirOp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : Fin ℓ → E) :
    mrrkDirOp d = ∑ i : Fin ℓ, (PiLp.proj 2 (fun _ : Fin ℓ ↦ ℝ) i).smulRight (d i) := by rfl

/-- Component evaluation of `mrrkDirOp`. -/
@[simp, grind =] lemma mrrkDirOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Fin ℓ → E) (γ : EuclideanSpace ℝ (Fin ℓ)) :
    mrrkDirOp d γ = ∑ i : Fin ℓ, γ i • d i := by simp [mrrkDirOp, PiLp.proj_apply]

/-- Pointwise operator bound `‖mrrkDirOp d γ‖ ≤ (∑ i, ‖d i‖) * ‖γ‖`. -/
theorem norm_mrrkDirOp_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Fin ℓ → E) (γ : EuclideanSpace ℝ (Fin ℓ)) :
    ‖mrrkDirOp d γ‖ ≤ (∑ i : Fin ℓ, ‖d i‖) * ‖γ‖ := by
  rw [mrrkDirOp_apply]; refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin ℓ, ‖γ i • d i‖
      = ∑ i : Fin ℓ, ‖γ i‖ * ‖d i‖ := by simp [norm_smul]
    _ ≤ ∑ i : Fin ℓ, ‖γ‖ * ‖d i‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (PiLp.norm_apply_le γ i) (norm_nonneg _)
    _ = (∑ i : Fin ℓ, ‖d i‖) * ‖γ‖ := by rw [← Finset.mul_sum, mul_comm]

/-- Operator norm bound `‖mrrkDirOp d‖ ≤ ∑ i, ‖d i‖`. -/
theorem norm_mrrkDirOp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Fin ℓ → E) : ‖mrrkDirOp d‖ ≤ ∑ i : Fin ℓ, ‖d i‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (norm_mrrkDirOp_apply_le d)

/-- The `ℓ × ℓ` Jacobian–direction matrix `(DG (d j))_r` representing `DG ∘ mrrkDirOp d`. -/
noncomputable def mrrkGradDirMatrix {m : ℕ}
    (DG : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
    (d : Fin ℓ → EuclideanSpace ℝ (Fin m)) : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of fun r j ↦ DG (d j) r

/-- Definitional unfolding of `mrrkGradDirMatrix`. -/
lemma mrrkGradDirMatrix_def {m : ℕ}
    (DG : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
    (d : Fin ℓ → EuclideanSpace ℝ (Fin m)) :
    mrrkGradDirMatrix DG d = Matrix.of fun r j ↦ DG (d j) r := by rfl

/-- Entrywise evaluation formula for `mrrkGradDirMatrix`. -/
@[simp, grind =] lemma mrrkGradDirMatrix_apply {m : ℕ}
    (DG : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
    (d : Fin ℓ → EuclideanSpace ℝ (Fin m)) (r j : Fin ℓ) :
    mrrkGradDirMatrix DG d r j = DG (d j) r := by rfl

/-- `Matrix.toEuclideanLin (mrrkGradDirMatrix DG d)` equals
`(DG.comp (mrrkDirOp d)).toLinearMap`. -/
theorem mrrkGradDirMatrix_toEuclideanLin {m : ℕ}
    (DG : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
    (d : Fin ℓ → EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin (mrrkGradDirMatrix DG d) = (DG.comp (mrrkDirOp d)).toLinearMap := by
  ext1 γ; ext r
  change (Matrix.toLpLin 2 2 (mrrkGradDirMatrix DG d) γ) r = (DG (mrrkDirOp d γ)) r
  rw [Matrix.toLpLin_apply, mrrkDirOp_apply, map_sum]
  simp only [Matrix.mulVec, dotProduct, mrrkGradDirMatrix_apply, map_smul, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end NormedOperators

section AffineInvariants
variable {E W : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid W] [Module ℝ W]

/-- A generalized MRRK step preserves every affine invariant `u ↦ Λ u + w₀` when the base
update satisfies `Λ uNext = Λ y₀` and each search direction satisfies `Λ (d i) = 0`. -/
theorem mrrkStepUpdate_preserves_affine (Λ : E →ₗ[ℝ] W) (w₀ : W) {uNext y₀ : E}
    (hu : Λ uNext = Λ y₀) (h : ℝ) {d : Fin ℓ → E} (hd : ∀ i : Fin ℓ, Λ (d i) = 0)
    (γ : Fin ℓ → ℝ) : Λ (mrrkStepUpdate uNext h d γ) + w₀ = Λ y₀ + w₀ := by
  rw [mrrkStepUpdate_apply, map_add, map_smul, map_sum]; simp [hd, hu]

/-- The MRRK update `T.mrrkUpdate` preserves every affine invariant `u ↦ Λ u + w₀` whenever
`Λ (f t u) = 0` for all `(t, u)`. -/
theorem mrrkUpdate_preserves_affine [NeZero ℓ] (T : EmbeddedButcherSet s ℓ)
    (Λ : E →ₗ[ℝ] W) (w₀ : W) (f : ℝ → E → E) (hf : ∀ t u, Λ (f t u) = 0)
    (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) (γ : Fin ℓ → ℝ) :
    Λ (T.mrrkUpdate f t₀ h y₀ Y γ) + w₀ = Λ y₀ + w₀ := by
  refine mrrkStepUpdate_preserves_affine Λ w₀ ?_ h ?_ γ
  · rw [ButcherTableau.stageOutNonauto_apply, map_add, map_smul, map_sum]; simp [hf]
  · intro i; rw [mrrkDirection_apply, map_sum]; simp [hf]

/-- The MRRK update `T.mrrkUpdate` preserves every linear invariant `Λ : E →ₗ[ℝ] W` whenever
`Λ (f t u) = 0` for all `(t, u)`. -/
theorem mrrkUpdate_preserves_linear [NeZero ℓ] (T : EmbeddedButcherSet s ℓ)
    (Λ : E →ₗ[ℝ] W) (f : ℝ → E → E) (hf : ∀ t u, Λ (f t u) = 0)
    (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) (γ : Fin ℓ → ℝ) :
    Λ (T.mrrkUpdate f t₀ h y₀ Y γ) = Λ y₀ := by
  simpa using T.mrrkUpdate_preserves_affine Λ 0 f hf t₀ h y₀ Y γ

end AffineInvariants

section SpaceTimeInvariants
variable {E W : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]

/-- Exact space–time affine defect formula for `T.mrrkUpdate` under `Λ (f t u) + v₀ = 0`:
`L(t^{n+1}_γ, u^{n+1}_γ) - L(t_n, u^n) = (h * ((1 + Γ) - ∑ b^0 - ∑ γ_i ∑ b^i)) • v₀`. -/
theorem mrrkUpdate_spaceTime_sub_eq [NeZero ℓ] (T : EmbeddedButcherSet s ℓ)
    (Λ : E →ₗ[ℝ] W) (v₀ w₀ : W) (f : ℝ → E → E) (hf : ∀ t u, Λ (f t u) + v₀ = 0)
    (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) (γ : Fin ℓ → ℝ) (Γ : ℝ) :
    (Λ (T.mrrkUpdate f t₀ h y₀ Y γ) + mrrkTotalTime t₀ h Γ • v₀ + w₀) -
        (Λ y₀ + t₀ • v₀ + w₀) =
      (h * ((1 + Γ) - (∑ j : Fin s, T.weights 0 j) -
        ∑ i : Fin ℓ, γ i * (∑ j : Fin s, T.weights i j))) • v₀ := by
  have hfn : ∀ t u, Λ (f t u) = -v₀ := fun t u ↦ eq_neg_of_add_eq_zero_left (hf t u)
  rw [T.mrrkUpdate_eq_add_smul_effWeights, map_add, map_smul, map_sum, mrrkTotalTime_apply]
  simp_rw [map_smul, hfn, smul_neg, Finset.sum_neg_distrib, ← Finset.sum_smul, smul_neg, smul_smul]
  have hsum : (∑ j : Fin s, (T.weights 0 j + ∑ i : Fin ℓ, γ i * T.weights i j)) =
      (∑ j : Fin s, T.weights 0 j) + ∑ i : Fin ℓ, γ i * (∑ j : Fin s, T.weights i j) := by
    rw [Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
  rw [hsum, add_smul]
  have hdiff : Λ y₀ + -((h * ((∑ j : Fin s, T.weights 0 j) +
      ∑ i : Fin ℓ, γ i * ∑ j : Fin s, T.weights i j)) • v₀) +
      (t₀ • v₀ + ((1 + Γ) * h) • v₀) + w₀ - (Λ y₀ + t₀ • v₀ + w₀) =
      ((1 + Γ) * h) • v₀ - (h * ((∑ j : Fin s, T.weights 0 j) +
        ∑ i : Fin ℓ, γ i * (∑ j : Fin s, T.weights i j))) • v₀ := by abel
  rw [hdiff, ← sub_smul]; congr 1; ring

/-- Exact space–time affine invariant preservation holds (for `h ≠ 0`, `v₀ ≠ 0`) if and only if
`1 + Γ = ∑ b^0 + ∑ γ_i ∑ b^i`. -/
theorem mrrkUpdate_preserves_spaceTime_iff [NeZero ℓ] (T : EmbeddedButcherSet s ℓ)
    (Λ : E →ₗ[ℝ] W) (v₀ w₀ : W) (f : ℝ → E → E) (hf : ∀ t u, Λ (f t u) + v₀ = 0)
    (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (hv : v₀ ≠ 0) (y₀ : E) (Y : Fin s → E)
    (γ : Fin ℓ → ℝ) (Γ : ℝ) :
    Λ (T.mrrkUpdate f t₀ h y₀ Y γ) + mrrkTotalTime t₀ h Γ • v₀ + w₀ =
        Λ y₀ + t₀ • v₀ + w₀ ↔
      1 + Γ = (∑ j : Fin s, T.weights 0 j) + ∑ i : Fin ℓ, γ i * (∑ j : Fin s, T.weights i j) := by
  rw [← sub_eq_zero, T.mrrkUpdate_spaceTime_sub_eq Λ v₀ w₀ f hf t₀ h y₀ Y γ Γ, smul_eq_zero,
    or_iff_left hv, mul_eq_zero, or_iff_right hh, sub_sub, sub_eq_zero]

/-- For a weight-consistent embedded set `T`, space–time affine invariant preservation holds
(for `h ≠ 0`, `v₀ ≠ 0`) if and only if `Γ = mrrkTotalGamma γ`. -/
theorem mrrkUpdate_preserves_spaceTime_iff_weightConsistent [NeZero ℓ]
    {T : EmbeddedButcherSet s ℓ} (hW : T.IsWeightConsistent)
    (Λ : E →ₗ[ℝ] W) (v₀ w₀ : W) (f : ℝ → E → E) (hf : ∀ t u, Λ (f t u) + v₀ = 0)
    (t₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (hv : v₀ ≠ 0) (y₀ : E) (Y : Fin s → E)
    (γ : Fin ℓ → ℝ) (Γ : ℝ) :
    Λ (T.mrrkUpdate f t₀ h y₀ Y γ) + mrrkTotalTime t₀ h Γ • v₀ + w₀ =
        Λ y₀ + t₀ • v₀ + w₀ ↔
      Γ = mrrkTotalGamma γ := by
  rw [T.mrrkUpdate_preserves_spaceTime_iff Λ v₀ w₀ f hf t₀ hh hv y₀ Y γ Γ]
  simp [isWeightConsistent_iff.mp hW, mrrkTotalGamma_apply]

end SpaceTimeInvariants

end StepOperators

end EmbeddedButcherSet

end NumericalAnalysis
