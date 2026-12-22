module

public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus

/-!
# Singly Diagonally Implicit Runge–Kutta Tableaus and Fourth-Order Algebraic Stability

Structural predicates for singly diagonally implicit Runge–Kutta (`IsSDIRK`) and classical
fourth-order (`IsOrderFour`) Butcher tableaus, together with full order, algebraic $B$-stability,
$A$-stability, and non-$L$-stability verification for the 2-stage 3rd-order Nørsett (1974) and
3-stage 4th-order Crouzeix (1979) SDIRK tableaus.

## Main declarations

- `ButcherTableau.IsSDIRK`, `ButcherTableau.isSDIRK_def`, `ButcherTableau.isSDIRK_iff`,
  `ButcherTableau.IsSDIRK.isDiagonallyImplicit`, `ButcherTableau.IsSDIRK.diag_eq`,
  `ButcherTableau.not_isSDIRK_of_diag_ne`, `implicitMidpointTableau_isSDIRK`,
  `dirk2Tableau_isSDIRK`, `dirk3Tableau_isSDIRK`, `exists_isDiagonallyImplicit_not_isSDIRK`.
- `ButcherTableau.IsOrderFour`, `ButcherTableau.isOrderFour_def`,
  `ButcherTableau.isOrderFour_iff`, `ButcherTableau.IsOrderFour.isOrderThree`,
  `ButcherTableau.IsOrderFour.isOrderTwo`, `ButcherTableau.IsOrderFour.isOrderOne`,
  `not_implicitMidpointTableau_isOrderFour`.
- `norsettSdirk3Gamma`, `norsettSdirk3Tableau`, `norsettSdirk3Tableau_isNodeConsistent`,
  `norsettSdirk3Tableau_isSDIRK`, `norsettSdirk3Tableau_isOrderThree`,
  `not_norsettSdirk3Tableau_isOrderFour`, `norsettSdirk3Tableau_burrageButcher_quad`,
  `norsettSdirk3Tableau_isAlgebraicallyStable`, `norsettSdirk3Tableau_stabilityFunction`,
  `norsettSdirk3Tableau_isAStable`, `not_norsettSdirk3Tableau_isLStable`,
  `norsettSdirk3Tableau_norm_stageOut_sub_le_of_dissipative`.
- `crouzeixSdirk4Alpha`, `crouzeixSdirk4Diag`, `crouzeixSdirk4Tableau`,
  `crouzeixSdirk4Tableau_isNodeConsistent`, `crouzeixSdirk4Tableau_isSDIRK`,
  `crouzeixSdirk4Tableau_isOrderFour`, `crouzeixSdirk4Tableau_quad5_gt`,
  `crouzeixSdirk4Tableau_weights_pos`, `crouzeixSdirk4Tableau_burrageButcher_quad`,
  `crouzeixSdirk4Tableau_isAlgebraicallyStable`, `crouzeixSdirk4Tableau_stabilityFunction`,
  `crouzeixSdirk4Tableau_isAStable`, `not_crouzeixSdirk4Tableau_isLStable`,
  `crouzeixSdirk4Tableau_norm_stageOut_sub_le_of_dissipative`.

## References

* César Herrera, John Driscoll, Sigal Gottlieb, Zachary J. Grant, Tej Sai Kakumanu, et al.,
  *Performance Evaluation of Stabilized Corrections for Mixed Precision Runge--Kutta Methods*,
  arXiv:2607.10967 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology Matrix

/-! ### SDIRK Predicate and Classical Order-Four Butcher Conditions -/

namespace ButcherTableau
section SDIRKAndOrderFour
variable {s : ℕ}

/-- A Butcher tableau `T` is singly diagonally implicit (`IsSDIRK`) if `T` is diagonally implicit
(`a_{ij} = 0` for `i < j`) and all diagonal entries `a_{ii}` are equal. -/
@[expose] def IsSDIRK (T : ButcherTableau s) : Prop :=
  T.IsDiagonallyImplicit ∧ ∀ i j : Fin s, T.matrix i i = T.matrix j j

/-- Definitional equality unfolding `IsSDIRK`. -/
lemma isSDIRK_def (T : ButcherTableau s) :
    T.IsSDIRK = (T.IsDiagonallyImplicit ∧ ∀ i j : Fin s, T.matrix i i = T.matrix j j) := rfl

/-- Characterization of `IsSDIRK` as lower triangularity with constant diagonal. -/
@[simp, grind =] lemma isSDIRK_iff {T : ButcherTableau s} :
    T.IsSDIRK ↔ T.IsDiagonallyImplicit ∧ ∀ i j : Fin s, T.matrix i i = T.matrix j j := Iff.rfl

/-- Every SDIRK Butcher tableau is diagonally implicit. -/
theorem IsSDIRK.isDiagonallyImplicit {T : ButcherTableau s} (h : T.IsSDIRK) :
    T.IsDiagonallyImplicit := h.1

/-- All diagonal entries of an SDIRK Butcher tableau coincide. -/
theorem IsSDIRK.diag_eq {T : ButcherTableau s} (h : T.IsSDIRK) (i j : Fin s) :
    T.matrix i i = T.matrix j j := h.2 i j

/-- Any Butcher tableau with two distinct diagonal entries is not SDIRK. -/
theorem not_isSDIRK_of_diag_ne {T : ButcherTableau s} {i j : Fin s}
    (h : T.matrix i i ≠ T.matrix j j) : ¬ T.IsSDIRK := fun hs ↦ h (hs.diag_eq i j)

/-- A Butcher tableau satisfies the classical order-4 conditions if `IsOrderThree` holds together
with the four quartic rooted-tree conditions `∑_i b_i c_i^3 = 1 / 4`,
`∑_{i,j} b_i c_i a_{ij} c_j = 1 / 8`, `∑_{i,j} b_i a_{ij} c_j^2 = 1 / 12`, and
`∑_{i,j,k} b_i a_{ij} a_{jk} c_k = 1 / 24`. -/
@[expose] def IsOrderFour (T : ButcherTableau s) : Prop :=
  T.IsOrderThree ∧
    (∑ i : Fin s, T.weights i * T.nodes i ^ 3 = 1 / 4) ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j = 1 / 8) ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2 = 1 / 12) ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k = 1 / 24)

/-- Definitional equality unfolding `IsOrderFour`. -/
lemma isOrderFour_def (T : ButcherTableau s) :
    T.IsOrderFour = (T.IsOrderThree ∧
      (∑ i : Fin s, T.weights i * T.nodes i ^ 3 = 1 / 4) ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j = 1 / 8) ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2 = 1 / 12) ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.nodes k = 1 / 24)) := rfl

/-- Characterization of `IsOrderFour` via `IsOrderThree` and the four quartic tree conditions. -/
@[simp, grind =] lemma isOrderFour_iff {T : ButcherTableau s} :
    T.IsOrderFour ↔ T.IsOrderThree ∧
      (∑ i : Fin s, T.weights i * T.nodes i ^ 3 = 1 / 4) ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j = 1 / 8) ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2 = 1 / 12) ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.nodes k = 1 / 24) := Iff.rfl

/-- Order-4 Butcher conditions imply the order-3 conditions. -/
theorem IsOrderFour.isOrderThree {T : ButcherTableau s} (h : T.IsOrderFour) : T.IsOrderThree := h.1

/-- Order-4 Butcher conditions imply the order-2 conditions. -/
theorem IsOrderFour.isOrderTwo {T : ButcherTableau s} (h : T.IsOrderFour) : T.IsOrderTwo :=
  h.isOrderThree.isOrderTwo

/-- Order-4 Butcher conditions imply the order-1 condition. -/
theorem IsOrderFour.isOrderOne {T : ButcherTableau s} (h : T.IsOrderFour) : T.IsOrderOne :=
  h.isOrderThree.isOrderOne

end SDIRKAndOrderFour
end ButcherTableau

section SDIRKCanonicalExamples

/-- The 1-stage Implicit Midpoint tableau is SDIRK. -/
theorem implicitMidpointTableau_isSDIRK : implicitMidpointTableau.IsSDIRK :=
  ⟨implicitMidpointTableau_isDiagonallyImplicit, fun i j ↦ by rw [Subsingleton.elim i j]⟩

/-- The 2-stage 2nd-order stiffly accurate tableau `dirk2Tableau` is SDIRK. -/
theorem dirk2Tableau_isSDIRK : dirk2Tableau.IsSDIRK :=
  ⟨dirk2Tableau_isDiagonallyImplicit, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩

/-- The 3-stage 3rd-order stiffly accurate tableau `dirk3Tableau` is SDIRK. -/
theorem dirk3Tableau_isSDIRK : dirk3Tableau.IsSDIRK :=
  ⟨dirk3Tableau_isDiagonallyImplicit, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩

/-- Witness of a 2-stage diagonally implicit Butcher tableau that is not SDIRK (the 2-stage
trapezoidal tableau with diagonal entries `0` and `1 / 2`). -/
theorem exists_isDiagonallyImplicit_not_isSDIRK :
    ∃ T : ButcherTableau 2, T.IsDiagonallyImplicit ∧ ¬ T.IsSDIRK := by
  refine ⟨⟨Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 2 | 1, 1 => 1 / 2 | _, _ => 0,
    fun _ ↦ 1 / 2, fun i ↦ match i.val with | 0 => 0 | _ => 1⟩, ?_, ?_⟩
  · rw [ButcherTableau.isDiagonallyImplicit_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · exact ButcherTableau.not_isSDIRK_of_diag_ne (i := 0) (j := 1) (by norm_num)

/-- The 1-stage Implicit Midpoint tableau violates the classical order-4 Butcher conditions. -/
theorem not_implicitMidpointTableau_isOrderFour : ¬ implicitMidpointTableau.IsOrderFour :=
  fun h ↦ not_implicitMidpointTableau_isOrderThree h.isOrderThree

end SDIRKCanonicalExamples

/-! ### Cobounded Helpers for Non-$L$-Stability -/

private lemma tendsto_neg_natCast_cobounded :
    Filter.Tendsto (fun n : ℕ ↦ -(n : ℂ)) Filter.atTop (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  simpa [norm_neg] using tendsto_natCast_atTop_atTop (R := ℝ)

private lemma tendsto_natCast_inv_zero :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹)) Filter.atTop (𝓝 0) := by
  have hreal : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal :
      Filter.Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ ((n : ℝ)⁻¹)) Filter.atTop (𝓝 (0 : ℂ)))

private lemma one_sub_ofReal_mul_neg_nat_ne_zero {c : ℝ} (hc : 0 < c) (n : ℕ) :
    1 - (c : ℂ) * (-(n : ℂ)) ≠ 0 := by
  rw [show 1 - (c : ℂ) * (-(n : ℂ)) = ((1 + c * (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_ne_zero]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma natCast_inv_add_ofReal_ne_zero {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ)⁻¹ + (c : ℂ) ≠ 0 := by
  rw [show (n : ℂ)⁻¹ + (c : ℂ) = (((n : ℝ)⁻¹ + c : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_ne_zero]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  positivity

private lemma not_isLStable_of_tendsto_neg_nat {s : ℕ} {T : ButcherTableau s} {L : ℂ}
    (hL_ne : L ≠ 0)
    (htend : Filter.Tendsto (fun n : ℕ ↦ T.stabilityFunction (-(n : ℂ))) Filter.atTop (𝓝 L)) :
    ¬ T.IsLStable := fun hL ↦
  hL_ne (tendsto_nhds_unique htend (hL.2.comp tendsto_neg_natCast_cobounded))

/-! ### Nørsett (1974) Two-Stage Third-Order SDIRK Tableau -/

section NorsettSDIRK3

/-- Diagonal parameter `γ = (√3 + 3) / 6` of the 2-stage, 3rd-order Nørsett SDIRK tableau. -/
noncomputable def norsettSdirk3Gamma : ℝ := (Real.sqrt 3 + 3) / 6

/-- Definitional unfolding of `norsettSdirk3Gamma`. -/
lemma norsettSdirk3Gamma_def : norsettSdirk3Gamma = (Real.sqrt 3 + 3) / 6 := by
  unfold norsettSdirk3Gamma; rfl

/-- Defining quadratic identity `6 γ^2 - 6 γ + 1 = 0` satisfied by `norsettSdirk3Gamma`. -/
theorem norsettSdirk3Gamma_sq :
    6 * norsettSdirk3Gamma ^ 2 - 6 * norsettSdirk3Gamma + 1 = 0 := by
  rw [norsettSdirk3Gamma_def]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 6 : ℝ) * hsq

/-- Strict lower bound `1 / 2 < norsettSdirk3Gamma`. -/
theorem norsettSdirk3Gamma_gt_half : 1 / 2 < norsettSdirk3Gamma := by
  rw [norsettSdirk3Gamma_def]; linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]

/-- Strict upper bound `norsettSdirk3Gamma < 1`. -/
theorem norsettSdirk3Gamma_lt_one : norsettSdirk3Gamma < 1 := by
  rw [norsettSdirk3Gamma_def]
  linarith [Real.sqrt_lt' (by norm_num) |>.mpr (show (3 : ℝ) < 3 ^ 2 by norm_num)]

/-- Positivity `0 < norsettSdirk3Gamma`. -/
theorem norsettSdirk3Gamma_pos : 0 < norsettSdirk3Gamma := by linarith [norsettSdirk3Gamma_gt_half]

/-- Nonvanishing `norsettSdirk3Gamma ≠ 0`. -/
theorem norsettSdirk3Gamma_ne_zero : norsettSdirk3Gamma ≠ 0 := norsettSdirk3Gamma_pos.ne'

/-- The 2-stage, 3rd-order $A$-stable Nørsett (1974) SDIRK Butcher tableau with parameter
`γ = (√3 + 3) / 6`: `A = [[γ, 0], [1 - 2γ, γ]]`, `b = [1 / 2, 1 / 2]`, `c = [γ, 1 - γ]`. -/
noncomputable def norsettSdirk3Tableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => norsettSdirk3Gamma
    | 1, 0 => 1 - 2 * norsettSdirk3Gamma
    | 1, 1 => norsettSdirk3Gamma
    | _, _ => 0
  weights := fun _ ↦ 1 / 2
  nodes := fun i ↦ match i.val with | 0 => norsettSdirk3Gamma | _ => 1 - norsettSdirk3Gamma

/-- Definitional unfolding of `norsettSdirk3Tableau`. -/
lemma norsettSdirk3Tableau_def : norsettSdirk3Tableau =
    ⟨Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => norsettSdirk3Gamma | 1, 0 => 1 - 2 * norsettSdirk3Gamma
        | 1, 1 => norsettSdirk3Gamma | _, _ => 0,
      fun _ ↦ 1 / 2,
      fun i ↦ match i.val with | 0 => norsettSdirk3Gamma | _ => 1 - norsettSdirk3Gamma⟩ := by
  unfold norsettSdirk3Tableau; rfl

@[simp, grind =] lemma norsettSdirk3Tableau_matrix_zero_zero :
    norsettSdirk3Tableau.matrix 0 0 = norsettSdirk3Gamma := by
  rw [norsettSdirk3Tableau_def]; rfl

@[simp, grind =] lemma norsettSdirk3Tableau_matrix_zero_one :
    norsettSdirk3Tableau.matrix 0 1 = 0 := by
  rw [norsettSdirk3Tableau_def]; rfl

@[simp, grind =] lemma norsettSdirk3Tableau_matrix_one_zero :
    norsettSdirk3Tableau.matrix 1 0 = 1 - 2 * norsettSdirk3Gamma := by
  rw [norsettSdirk3Tableau_def]; rfl

@[simp, grind =] lemma norsettSdirk3Tableau_matrix_one_one :
    norsettSdirk3Tableau.matrix 1 1 = norsettSdirk3Gamma := by
  rw [norsettSdirk3Tableau_def]; rfl

@[simp, grind =] lemma norsettSdirk3Tableau_weights_apply (i : Fin 2) :
    norsettSdirk3Tableau.weights i = 1 / 2 := by
  rw [norsettSdirk3Tableau_def]

@[simp, grind =] lemma norsettSdirk3Tableau_nodes_zero :
    norsettSdirk3Tableau.nodes 0 = norsettSdirk3Gamma := by
  rw [norsettSdirk3Tableau_def]; rfl

@[simp, grind =] lemma norsettSdirk3Tableau_nodes_one :
    norsettSdirk3Tableau.nodes 1 = 1 - norsettSdirk3Gamma := by
  rw [norsettSdirk3Tableau_def]; rfl

/-- `norsettSdirk3Tableau` is node-consistent. -/
theorem norsettSdirk3Tableau_isNodeConsistent : norsettSdirk3Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two]
  ring

/-- `norsettSdirk3Tableau` is SDIRK. -/
theorem norsettSdirk3Tableau_isSDIRK : norsettSdirk3Tableau.IsSDIRK := by
  rw [ButcherTableau.isSDIRK_iff, ButcherTableau.isDiagonallyImplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp

/-- `norsettSdirk3Tableau` is not explicit. -/
theorem not_norsettSdirk3Tableau_isExplicit : ¬ norsettSdirk3Tableau.IsExplicit := by
  intro h
  have h00 := h 0 0 le_rfl
  simp only [norsettSdirk3Tableau_matrix_zero_zero] at h00
  exact norsettSdirk3Gamma_ne_zero h00

/-- `norsettSdirk3Tableau` satisfies all classical order-3 Butcher conditions. -/
theorem norsettSdirk3Tableau_isOrderThree : norsettSdirk3Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_two, norsettSdirk3Tableau_weights_apply,
    norsettSdirk3Tableau_nodes_zero, norsettSdirk3Tableau_nodes_one,
    norsettSdirk3Tableau_matrix_zero_zero, norsettSdirk3Tableau_matrix_zero_one,
    norsettSdirk3Tableau_matrix_one_zero, norsettSdirk3Tableau_matrix_one_one]
  refine ⟨⟨by ring, by ring⟩, ?_, ?_⟩
  · linear_combination (1 / 6 : ℝ) * norsettSdirk3Gamma_sq
  · linear_combination -(1 / 6 : ℝ) * norsettSdirk3Gamma_sq

/-- Exact quartic tall-tree defect `bᵀ A² c = -√3 / 36` for `norsettSdirk3Tableau`. -/
theorem norsettSdirk3Tableau_tall4_eq :
    (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      norsettSdirk3Tableau.weights i * norsettSdirk3Tableau.matrix i j *
        norsettSdirk3Tableau.matrix j k * norsettSdirk3Tableau.nodes k) = -Real.sqrt 3 / 36 := by
  simp only [Fin.sum_univ_two, norsettSdirk3Tableau_weights_apply,
    norsettSdirk3Tableau_nodes_zero, norsettSdirk3Tableau_nodes_one,
    norsettSdirk3Tableau_matrix_zero_zero, norsettSdirk3Tableau_matrix_zero_one,
    norsettSdirk3Tableau_matrix_one_zero, norsettSdirk3Tableau_matrix_one_one]
  rw [← sub_eq_zero]
  trans (1 - 2 * norsettSdirk3Gamma + Real.sqrt 3 / 3) / 12
  · linear_combination (-(1 / 3 : ℝ) * norsettSdirk3Gamma - 1 / 12) * norsettSdirk3Gamma_sq
  · rw [norsettSdirk3Gamma_def]; ring

/-- `norsettSdirk3Tableau` does not satisfy the classical order-4 Butcher conditions. -/
theorem not_norsettSdirk3Tableau_isOrderFour : ¬ norsettSdirk3Tableau.IsOrderFour := by
  intro h
  have htall := (ButcherTableau.isOrderFour_iff.mp h).2.2.2.2
  rw [norsettSdirk3Tableau_tall4_eq] at htall
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Rank-one quadratic form identity for the Burrage–Butcher matrix of `norsettSdirk3Tableau`:
`xᵀ M x = (γ - 1 / 4) (x₀ - x₁)²`. -/
theorem norsettSdirk3Tableau_burrageButcher_quad (x : Fin 2 → ℝ) :
    dotProduct x (norsettSdirk3Tableau.burrageButcherMatrix *ᵥ x) =
      (norsettSdirk3Gamma - 1 / 4) * (x 0 - x 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ButcherTableau.burrageButcherMatrix_apply,
    norsettSdirk3Tableau_weights_apply, norsettSdirk3Tableau_matrix_zero_zero,
    norsettSdirk3Tableau_matrix_zero_one, norsettSdirk3Tableau_matrix_one_zero,
    norsettSdirk3Tableau_matrix_one_one]
  ring

/-- `norsettSdirk3Tableau` is algebraically stable. -/
theorem norsettSdirk3Tableau_isAlgebraicallyStable :
    norsettSdirk3Tableau.IsAlgebraicallyStable := by
  rw [ButcherTableau.isAlgebraicallyStable_iff]
  refine ⟨fun i ↦ by simp, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨norsettSdirk3Tableau.isHermitian_burrageButcherMatrix, fun x ↦ ?_⟩⟩
  rw [star_trivial, norsettSdirk3Tableau_burrageButcher_quad]
  exact mul_nonneg (by linarith [norsettSdirk3Gamma_gt_half]) (sq_nonneg _)

/-- Determinant of the `norsettSdirk3Tableau` stability pencil: `det(I₂ - z A_ℂ) = (1 - γ z)²`. -/
theorem det_norsettSdirk3Tableau_stabilityPencil (z : ℂ) :
    (norsettSdirk3Tableau.stabilityPencil z).det = (1 - (norsettSdirk3Gamma : ℂ) * z) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply, Fin.isValue,
    norsettSdirk3Tableau_matrix_zero_zero, norsettSdirk3Tableau_matrix_zero_one,
    norsettSdirk3Tableau_matrix_one_zero, norsettSdirk3Tableau_matrix_one_one]
  norm_num
  ring

/-- Non-singularity of the `norsettSdirk3Tableau` stability pencil on `Re z ≤ 0`. -/
theorem det_norsettSdirk3Tableau_stabilityPencil_ne_zero {z : ℂ} (hz : z.re ≤ 0) :
    (norsettSdirk3Tableau.stabilityPencil z).det ≠ 0 := by
  rw [det_norsettSdirk3Tableau_stabilityPencil]
  have hre : 0 < (1 - (norsettSdirk3Gamma : ℂ) * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [norsettSdirk3Gamma_pos]
  exact pow_ne_zero 2 fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre

/-- Explicit rational stability function
`R(z) = (1 + (1 - 2γ) z + (γ² - 2γ + 1/2) z²) / (1 - γ z)²` for `norsettSdirk3Tableau`
whenever `1 - γ z ≠ 0`. -/
theorem norsettSdirk3Tableau_stabilityFunction {z : ℂ}
    (hz : 1 - (norsettSdirk3Gamma : ℂ) * z ≠ 0) :
    norsettSdirk3Tableau.stabilityFunction z =
      (1 + (1 - 2 * (norsettSdirk3Gamma : ℂ)) * z +
        ((norsettSdirk3Gamma : ℂ) ^ 2 - 2 * (norsettSdirk3Gamma : ℂ) + 1 / 2) * z ^ 2) /
          (1 - (norsettSdirk3Gamma : ℂ) * z) ^ 2 := by
  have hdet_ne : (norsettSdirk3Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_norsettSdirk3Tableau_stabilityPencil]
    exact pow_ne_zero 2 hz
  rw [norsettSdirk3Tableau.stabilityFunction_eq_det_div hdet_ne,
    det_norsettSdirk3Tableau_stabilityPencil]
  congr 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
    Matrix.one_apply, Fin.isValue, norsettSdirk3Tableau_matrix_zero_zero,
    norsettSdirk3Tableau_matrix_zero_one, norsettSdirk3Tableau_matrix_one_zero,
    norsettSdirk3Tableau_matrix_one_one, norsettSdirk3Tableau_weights_apply]
  push_cast
  ring

/-- `norsettSdirk3Tableau` is $A$-stable. -/
theorem norsettSdirk3Tableau_isAStable : norsettSdirk3Tableau.IsAStable :=
  norsettSdirk3Tableau_isAlgebraicallyStable.isAStable
    fun _ hz ↦ det_norsettSdirk3Tableau_stabilityPencil_ne_zero hz

/-- `norsettSdirk3Tableau` is not $L$-stable, since `R(-r) → (γ² - 2γ + 1/2) / γ² ≠ 0` as
`r → +∞`. -/
theorem not_norsettSdirk3Tableau_isLStable : ¬ norsettSdirk3Tableau.IsLStable := by
  let c2 : ℂ := (norsettSdirk3Gamma : ℂ) ^ 2 - 2 * (norsettSdirk3Gamma : ℂ) + 1 / 2
  let c1 : ℂ := 1 - 2 * (norsettSdirk3Gamma : ℂ)
  have hrat_tendsto : Filter.Tendsto
      (fun n : ℕ ↦
        ((n : ℂ)⁻¹ ^ 2 - c1 * (n : ℂ)⁻¹ + c2) / ((n : ℂ)⁻¹ + (norsettSdirk3Gamma : ℂ)) ^ 2)
      Filter.atTop (𝓝 (c2 / (norsettSdirk3Gamma : ℂ) ^ 2)) := by
    have hnum := ((tendsto_natCast_inv_zero.pow 2).sub
      ((tendsto_const_nhds (x := c1)).mul tendsto_natCast_inv_zero)).add
      (tendsto_const_nhds (x := c2))
    have hden := (tendsto_natCast_inv_zero.add
      (tendsto_const_nhds (x := (norsettSdirk3Gamma : ℂ)))).pow 2
    rw [show c2 / (norsettSdirk3Gamma : ℂ) ^ 2 =
        ((0 : ℂ) ^ 2 - c1 * 0 + c2) / (0 + (norsettSdirk3Gamma : ℂ)) ^ 2 by ring]
    exact hnum.div hden (by simp [norsettSdirk3Gamma_ne_zero])
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℂ)⁻¹ ^ 2 - c1 * (n : ℂ)⁻¹ + c2) / ((n : ℂ)⁻¹ + (norsettSdirk3Gamma : ℂ)) ^ 2 =
        norsettSdirk3Tableau.stabilityFunction (-(n : ℂ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [norsettSdirk3Tableau_stabilityFunction
      (one_sub_ofReal_mul_neg_nat_ne_zero norsettSdirk3Gamma_pos n)]
    have hden_ne := natCast_inv_add_ofReal_ne_zero norsettSdirk3Gamma_pos hn
    change _ = (1 + c1 * (-(n : ℂ)) + c2 * (-(n : ℂ)) ^ 2) /
        (1 - (norsettSdirk3Gamma : ℂ) * (-(n : ℂ))) ^ 2
    field_simp [hn_ne, hden_ne]; ring
  have hc2_ne : c2 ≠ 0 := by
    have hc2_real : norsettSdirk3Gamma ^ 2 - 2 * norsettSdirk3Gamma + 1 / 2 ≠ 0 := by
      have : norsettSdirk3Gamma ^ 2 - 2 * norsettSdirk3Gamma + 1 / 2 = 1 / 3 - norsettSdirk3Gamma :=
        by linear_combination (1 / 6 : ℝ) * norsettSdirk3Gamma_sq
      linarith [norsettSdirk3Gamma_gt_half]
    rw [show c2 = ((norsettSdirk3Gamma ^ 2 - 2 * norsettSdirk3Gamma + 1 / 2 : ℝ) : ℂ) by
      dsimp only [c2]; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hc2_real
  exact not_isLStable_of_tendsto_neg_nat
    (div_ne_zero hc2_ne (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr norsettSdirk3Gamma_ne_zero)))
    (hrat_tendsto.congr' hev)

/-- Nonlinear $B$-stability corollary for `norsettSdirk3Tableau` on any real inner product space. -/
theorem norsettSdirk3Tableau_norm_stageOut_sub_le_of_dissipative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → H} {h : ℝ} (hh : 0 ≤ h)
    (hdiss : ∀ u v : H, @inner ℝ H _ (f u - f v) (u - v) ≤ 0) {y₀ y₀' : H} {Y Y' : Fin 2 → H}
    (hY : norsettSdirk3Tableau.IsStageSolution f h y₀ Y)
    (hY' : norsettSdirk3Tableau.IsStageSolution f h y₀' Y') :
    ‖norsettSdirk3Tableau.stageOut f h y₀ Y - norsettSdirk3Tableau.stageOut f h y₀' Y'‖ ≤
      ‖y₀ - y₀'‖ :=
  norsettSdirk3Tableau.norm_stageOut_sub_le_of_dissipative
    norsettSdirk3Tableau_isAlgebraicallyStable hh hdiss hY hY'

end NorsettSDIRK3

/-! ### Crouzeix (1979) Three-Stage Fourth-Order SDIRK Tableau -/

section CrouzeixSDIRK4

/-- Cubic parameter `α = (2 / √3) cos(π / 18)` of the 3-stage, 4th-order Crouzeix SDIRK tableau. -/
noncomputable def crouzeixSdirk4Alpha : ℝ := 2 / Real.sqrt 3 * Real.cos (Real.pi / 18)

/-- Definitional unfolding of `crouzeixSdirk4Alpha`. -/
lemma crouzeixSdirk4Alpha_def :
    crouzeixSdirk4Alpha = 2 / Real.sqrt 3 * Real.cos (Real.pi / 18) := by
  unfold crouzeixSdirk4Alpha; rfl

/-- Defining cubic polynomial identity `3 α³ - 3 α - 1 = 0` satisfied by `crouzeixSdirk4Alpha`. -/
theorem crouzeixSdirk4Alpha_poly :
    3 * crouzeixSdirk4Alpha ^ 3 - 3 * crouzeixSdirk4Alpha - 1 = 0 := by
  have hcos3 : Real.cos (Real.pi / 6) =
      4 * Real.cos (Real.pi / 18) ^ 3 - 3 * Real.cos (Real.pi / 18) := by
    have hmul : Real.pi / 6 = 3 * (Real.pi / 18) := by ring
    rw [hmul, Real.cos_three_mul]
  rw [Real.cos_pi_div_six] at hcos3
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hcos_eq : Real.cos (Real.pi / 18) = Real.sqrt 3 / 2 * crouzeixSdirk4Alpha := by
    rw [crouzeixSdirk4Alpha_def]; field_simp [hsqrt_ne]
  rw [hcos_eq] at hcos3
  have hsqrt3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  have hfactor : Real.sqrt 3 / 2 * (3 * crouzeixSdirk4Alpha ^ 3 - 3 * crouzeixSdirk4Alpha - 1) =
      0 := by
    linear_combination -hcos3 - (1 / 2 : ℝ) * crouzeixSdirk4Alpha ^ 3 * hsqrt3
  exact (mul_eq_zero.mp hfactor).resolve_left (div_ne_zero hsqrt_ne (by norm_num))

/-- Strict lower bound `1 < crouzeixSdirk4Alpha`. -/
theorem one_lt_crouzeixSdirk4Alpha : 1 < crouzeixSdirk4Alpha := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_pos
  have hlt : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 18) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith)
  rw [Real.cos_pi_div_six] at hlt
  have hmul : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) <
      2 / Real.sqrt 3 * Real.cos (Real.pi / 18) :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  have h1 : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by field_simp [hsqrt_pos.ne']
  linarith [crouzeixSdirk4Alpha_def]

/-- Strict upper bound `crouzeixSdirk4Alpha < 2 / √3`. -/
theorem crouzeixSdirk4Alpha_lt_two_div_sqrt_three :
    crouzeixSdirk4Alpha < 2 / Real.sqrt 3 := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpi := Real.pi_pos
  have hlt : Real.cos (Real.pi / 18) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨by positivity, by linarith⟩ (by linarith)
  rw [Real.cos_zero] at hlt
  simpa [crouzeixSdirk4Alpha_def] using
    mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 / Real.sqrt 3)

/-- Strict rational upper bound `crouzeixSdirk4Alpha < 7 / 6`. -/
theorem crouzeixSdirk4Alpha_lt : crouzeixSdirk4Alpha < 7 / 6 := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h12 : (12 : ℝ) < 7 * Real.sqrt 3 := by
    have h144 : (144 : ℝ) < (7 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  exact crouzeixSdirk4Alpha_lt_two_div_sqrt_three.trans
    ((div_lt_div_iff₀ hsqrt_pos (by norm_num)).mpr (by linarith))

/-- Positivity `0 < crouzeixSdirk4Alpha`. -/
theorem crouzeixSdirk4Alpha_pos : 0 < crouzeixSdirk4Alpha := by
  linarith [one_lt_crouzeixSdirk4Alpha]

/-- Nonvanishing `crouzeixSdirk4Alpha ≠ 0`. -/
theorem crouzeixSdirk4Alpha_ne_zero : crouzeixSdirk4Alpha ≠ 0 := crouzeixSdirk4Alpha_pos.ne'

/-- Shared diagonal entry `(1 + α) / 2` of the 3-stage, 4th-order Crouzeix SDIRK tableau. -/
noncomputable def crouzeixSdirk4Diag : ℝ := (1 + crouzeixSdirk4Alpha) / 2

/-- Definitional unfolding of `crouzeixSdirk4Diag`. -/
lemma crouzeixSdirk4Diag_def : crouzeixSdirk4Diag = (1 + crouzeixSdirk4Alpha) / 2 := by
  unfold crouzeixSdirk4Diag; rfl

/-- Strict lower bound `1 < crouzeixSdirk4Diag`. -/
theorem one_lt_crouzeixSdirk4Diag : 1 < crouzeixSdirk4Diag := by
  rw [crouzeixSdirk4Diag_def]; linarith [one_lt_crouzeixSdirk4Alpha]

/-- Positivity `0 < crouzeixSdirk4Diag`. -/
theorem crouzeixSdirk4Diag_pos : 0 < crouzeixSdirk4Diag := by linarith [one_lt_crouzeixSdirk4Diag]

/-- Nonvanishing `crouzeixSdirk4Diag ≠ 0`. -/
theorem crouzeixSdirk4Diag_ne_zero : crouzeixSdirk4Diag ≠ 0 := crouzeixSdirk4Diag_pos.ne'

/-- The 3-stage, 4th-order $A$-stable and algebraically stable Crouzeix (1979) SDIRK Butcher
tableau with `α = (2 / √3) cos(π / 18)` and diagonal `(1 + α) / 2`. -/
noncomputable def crouzeixSdirk4Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => crouzeixSdirk4Diag | 1, 0 => -crouzeixSdirk4Alpha / 2
    | 1, 1 => crouzeixSdirk4Diag | 2, 0 => 1 + crouzeixSdirk4Alpha
    | 2, 1 => -(1 + 2 * crouzeixSdirk4Alpha) | 2, 2 => crouzeixSdirk4Diag | _, _ => 0
  weights := fun i ↦ match i.val with
    | 0 => 1 / (6 * crouzeixSdirk4Alpha ^ 2) | 1 => 1 - 1 / (3 * crouzeixSdirk4Alpha ^ 2)
    | _ => 1 / (6 * crouzeixSdirk4Alpha ^ 2)
  nodes := fun i ↦ match i.val with
    | 0 => crouzeixSdirk4Diag | 1 => 1 / 2 | _ => (1 - crouzeixSdirk4Alpha) / 2

/-- Definitional unfolding of `crouzeixSdirk4Tableau`. -/
lemma crouzeixSdirk4Tableau_def : crouzeixSdirk4Tableau =
    ⟨Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => crouzeixSdirk4Diag | 1, 0 => -crouzeixSdirk4Alpha / 2
        | 1, 1 => crouzeixSdirk4Diag | 2, 0 => 1 + crouzeixSdirk4Alpha
        | 2, 1 => -(1 + 2 * crouzeixSdirk4Alpha) | 2, 2 => crouzeixSdirk4Diag | _, _ => 0,
      fun i ↦ match i.val with
        | 0 => 1 / (6 * crouzeixSdirk4Alpha ^ 2) | 1 => 1 - 1 / (3 * crouzeixSdirk4Alpha ^ 2)
        | _ => 1 / (6 * crouzeixSdirk4Alpha ^ 2),
      fun i ↦ match i.val with
        | 0 => crouzeixSdirk4Diag | 1 => 1 / 2 | _ => (1 - crouzeixSdirk4Alpha) / 2⟩ := by
  unfold crouzeixSdirk4Tableau; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_matrix_zero_zero :
    crouzeixSdirk4Tableau.matrix 0 0 = crouzeixSdirk4Diag := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_matrix_zero_one :
    crouzeixSdirk4Tableau.matrix 0 1 = 0 := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_matrix_zero_two :
    crouzeixSdirk4Tableau.matrix 0 2 = 0 := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_matrix_one_zero :
    crouzeixSdirk4Tableau.matrix 1 0 = -crouzeixSdirk4Alpha / 2 := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_matrix_one_one :
    crouzeixSdirk4Tableau.matrix 1 1 = crouzeixSdirk4Diag := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_matrix_one_two :
    crouzeixSdirk4Tableau.matrix 1 2 = 0 := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_matrix_two_zero :
    crouzeixSdirk4Tableau.matrix 2 0 = 1 + crouzeixSdirk4Alpha := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_matrix_two_one :
    crouzeixSdirk4Tableau.matrix 2 1 = -(1 + 2 * crouzeixSdirk4Alpha) := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_matrix_two_two :
    crouzeixSdirk4Tableau.matrix 2 2 = crouzeixSdirk4Diag := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_weights_zero :
    crouzeixSdirk4Tableau.weights 0 = 1 / (6 * crouzeixSdirk4Alpha ^ 2) := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_weights_one :
    crouzeixSdirk4Tableau.weights 1 = 1 - 1 / (3 * crouzeixSdirk4Alpha ^ 2) := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_weights_two :
    crouzeixSdirk4Tableau.weights 2 = 1 / (6 * crouzeixSdirk4Alpha ^ 2) := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_nodes_zero :
    crouzeixSdirk4Tableau.nodes 0 = crouzeixSdirk4Diag := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_nodes_one :
    crouzeixSdirk4Tableau.nodes 1 = 1 / 2 := by
  rw [crouzeixSdirk4Tableau_def]; rfl

@[simp, grind =] lemma crouzeixSdirk4Tableau_nodes_two :
    crouzeixSdirk4Tableau.nodes 2 = (1 - crouzeixSdirk4Alpha) / 2 := by
  rw [crouzeixSdirk4Tableau_def]; rfl

/-- `crouzeixSdirk4Tableau` is node-consistent. -/
theorem crouzeixSdirk4Tableau_isNodeConsistent : crouzeixSdirk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_three, crouzeixSdirk4Diag_def] <;> ring

/-- `crouzeixSdirk4Tableau` is SDIRK. -/
theorem crouzeixSdirk4Tableau_isSDIRK : crouzeixSdirk4Tableau.IsSDIRK := by
  rw [ButcherTableau.isSDIRK_iff, ButcherTableau.isDiagonallyImplicit_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp

/-- `crouzeixSdirk4Tableau` is not explicit. -/
theorem not_crouzeixSdirk4Tableau_isExplicit : ¬ crouzeixSdirk4Tableau.IsExplicit := by
  intro h
  have h00 := h 0 0 le_rfl
  simp only [crouzeixSdirk4Tableau_matrix_zero_zero] at h00
  exact crouzeixSdirk4Diag_ne_zero h00

/-- `crouzeixSdirk4Tableau` satisfies all eight classical order-4 Butcher conditions. -/
theorem crouzeixSdirk4Tableau_isOrderFour : crouzeixSdirk4Tableau.IsOrderFour := by
  rw [ButcherTableau.isOrderFour_iff, ButcherTableau.isOrderThree_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three, crouzeixSdirk4Tableau_weights_zero,
    crouzeixSdirk4Tableau_weights_one, crouzeixSdirk4Tableau_weights_two,
    crouzeixSdirk4Tableau_nodes_zero, crouzeixSdirk4Tableau_nodes_one,
    crouzeixSdirk4Tableau_nodes_two, crouzeixSdirk4Tableau_matrix_zero_zero,
    crouzeixSdirk4Tableau_matrix_zero_one, crouzeixSdirk4Tableau_matrix_zero_two,
    crouzeixSdirk4Tableau_matrix_one_zero, crouzeixSdirk4Tableau_matrix_one_one,
    crouzeixSdirk4Tableau_matrix_one_two, crouzeixSdirk4Tableau_matrix_two_zero,
    crouzeixSdirk4Tableau_matrix_two_one, crouzeixSdirk4Tableau_matrix_two_two,
    crouzeixSdirk4Diag_def]
  have ha : crouzeixSdirk4Alpha ≠ 0 := crouzeixSdirk4Alpha_ne_zero
  have hp := crouzeixSdirk4Alpha_poly
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · field_simp [ha]; ring
  · field_simp [ha]; ring
  · field_simp [ha]; ring
  · rw [← sub_eq_zero]
    exact Eq.trans (by field_simp [ha]; ring :
      _ = -(3 * crouzeixSdirk4Alpha ^ 3 - 3 * crouzeixSdirk4Alpha - 1) / (12 * crouzeixSdirk4Alpha))
      (by rw [hp]; ring)
  · field_simp [ha]; ring
  · rw [← sub_eq_zero]
    exact Eq.trans (by field_simp [ha]; ring :
      _ = -(3 * crouzeixSdirk4Alpha ^ 3 - 3 * crouzeixSdirk4Alpha - 1) / (24 * crouzeixSdirk4Alpha))
      (by rw [hp]; ring)
  · rw [← sub_eq_zero]
    exact Eq.trans (by field_simp [ha]; ring :
      _ = -((crouzeixSdirk4Alpha + 2) *
        (3 * crouzeixSdirk4Alpha ^ 3 - 3 * crouzeixSdirk4Alpha - 1)) / (24 * crouzeixSdirk4Alpha))
      (by rw [hp]; ring)
  · rw [← sub_eq_zero]
    exact Eq.trans (by field_simp [ha]; ring :
      _ = -((2 * crouzeixSdirk4Alpha + 3) *
        (3 * crouzeixSdirk4Alpha ^ 3 - 3 * crouzeixSdirk4Alpha - 1)) / (24 * crouzeixSdirk4Alpha))
      (by rw [hp]; ring)

/-- Strict fifth-order quadrature separation `1 / 5 < ∑_i b_i c_i⁴` for `crouzeixSdirk4Tableau`. -/
theorem crouzeixSdirk4Tableau_quad5_gt :
    1 / 5 < ∑ i : Fin 3, crouzeixSdirk4Tableau.weights i * crouzeixSdirk4Tableau.nodes i ^ 4 := by
  simp only [Fin.sum_univ_three, crouzeixSdirk4Tableau_weights_zero,
    crouzeixSdirk4Tableau_weights_one, crouzeixSdirk4Tableau_weights_two,
    crouzeixSdirk4Tableau_nodes_zero, crouzeixSdirk4Tableau_nodes_one,
    crouzeixSdirk4Tableau_nodes_two, crouzeixSdirk4Diag_def]
  have ha : crouzeixSdirk4Alpha ≠ 0 := crouzeixSdirk4Alpha_ne_zero
  have heq : (1 / (6 * crouzeixSdirk4Alpha ^ 2) * ((1 + crouzeixSdirk4Alpha) / 2) ^ 4 +
      (1 - 1 / (3 * crouzeixSdirk4Alpha ^ 2)) * (1 / 2) ^ 4 +
      1 / (6 * crouzeixSdirk4Alpha ^ 2) * ((1 - crouzeixSdirk4Alpha) / 2) ^ 4) =
      (crouzeixSdirk4Alpha ^ 2 + 9) / 48 := by
    field_simp [ha]; ring
  rw [heq]
  nlinarith [one_lt_crouzeixSdirk4Alpha]

/-- Strict positivity of every quadrature weight of `crouzeixSdirk4Tableau`. -/
theorem crouzeixSdirk4Tableau_weights_pos (i : Fin 3) :
    0 < crouzeixSdirk4Tableau.weights i := by
  have ha1 : 1 < crouzeixSdirk4Alpha := one_lt_crouzeixSdirk4Alpha
  have ha_sq : 1 < crouzeixSdirk4Alpha ^ 2 := by nlinarith
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, crouzeixSdirk4Tableau_weights_zero]; positivity
  · simp only [Fin.reduceFinMk, crouzeixSdirk4Tableau_weights_one, sub_pos]
    rw [div_lt_one (by positivity)]
    linarith
  · simp only [Fin.reduceFinMk, crouzeixSdirk4Tableau_weights_two]; positivity

/-- Rank-one quadratic form identity for the Burrage–Butcher matrix of `crouzeixSdirk4Tableau`:
`xᵀ M x = ((6α² + 6α + 1) / (36α⁴)) (x₀ - 2x₁ + x₂)²`. -/
theorem crouzeixSdirk4Tableau_burrageButcher_quad (x : Fin 3 → ℝ) :
    dotProduct x (crouzeixSdirk4Tableau.burrageButcherMatrix *ᵥ x) =
      ((6 * crouzeixSdirk4Alpha ^ 2 + 6 * crouzeixSdirk4Alpha + 1) /
        (36 * crouzeixSdirk4Alpha ^ 4)) * (x 0 - 2 * x 1 + x 2) ^ 2 := by
  let M := crouzeixSdirk4Tableau.burrageButcherMatrix
  let k : ℝ := (6 * crouzeixSdirk4Alpha ^ 2 + 6 * crouzeixSdirk4Alpha + 1) /
    (36 * crouzeixSdirk4Alpha ^ 4)
  have ha : crouzeixSdirk4Alpha ≠ 0 := crouzeixSdirk4Alpha_ne_zero
  have hp := crouzeixSdirk4Alpha_poly
  have hsym : ∀ i j : Fin 3, M i j = M j i := fun i j ↦ by
    simp only [M, ButcherTableau.burrageButcherMatrix_apply]; ring
  let p3 := 3 * crouzeixSdirk4Alpha ^ 3 - 3 * crouzeixSdirk4Alpha - 1
  have h00 : M 0 0 = k := by
    simp only [M, k, ButcherTableau.burrageButcherMatrix_apply, crouzeixSdirk4Tableau_weights_zero,
      crouzeixSdirk4Tableau_matrix_zero_zero, crouzeixSdirk4Diag_def]
    rw [← sub_eq_zero]
    exact Eq.trans (by field_simp [ha]; ring : _ = p3 / (18 * crouzeixSdirk4Alpha ^ 4))
      (by simp only [p3, hp, zero_div])
  have h22 : M 2 2 = k := h00
  have h02 : M 0 2 = k := by
    simp only [M, k, ButcherTableau.burrageButcherMatrix_apply, crouzeixSdirk4Tableau_weights_zero,
      crouzeixSdirk4Tableau_weights_two, crouzeixSdirk4Tableau_matrix_zero_two,
      crouzeixSdirk4Tableau_matrix_two_zero]
    rw [← sub_eq_zero]
    exact Eq.trans (by field_simp [ha]; ring : _ = p3 / (18 * crouzeixSdirk4Alpha ^ 4))
      (by simp only [p3, hp, zero_div])
  have h01 : M 0 1 = -2 * k := by
    simp only [M, k, ButcherTableau.burrageButcherMatrix_apply, crouzeixSdirk4Tableau_weights_zero,
      crouzeixSdirk4Tableau_weights_one, crouzeixSdirk4Tableau_matrix_zero_one,
      crouzeixSdirk4Tableau_matrix_one_zero]
    rw [← sub_eq_zero]
    exact Eq.trans (by field_simp [ha]; ring :
        _ = -((3 * crouzeixSdirk4Alpha ^ 2 + 2) * p3) / (18 * crouzeixSdirk4Alpha ^ 4))
      (by simp only [p3, hp, mul_zero, neg_zero, zero_div])
  have h12 : M 1 2 = -2 * k := by
    simp only [M, k, ButcherTableau.burrageButcherMatrix_apply, crouzeixSdirk4Tableau_weights_one,
      crouzeixSdirk4Tableau_weights_two, crouzeixSdirk4Tableau_matrix_one_two,
      crouzeixSdirk4Tableau_matrix_two_one]
    rw [← sub_eq_zero]
    exact Eq.trans (by field_simp [ha]; ring : _ = -p3 / (9 * crouzeixSdirk4Alpha ^ 4))
      (by simp only [p3, hp, neg_zero, zero_div])
  have h11 : M 1 1 = 4 * k := by
    simp only [M, k, ButcherTableau.burrageButcherMatrix_apply, crouzeixSdirk4Tableau_weights_one,
      crouzeixSdirk4Tableau_matrix_one_one, crouzeixSdirk4Diag_def]
    rw [← sub_eq_zero]
    exact Eq.trans (by field_simp [ha]; ring :
        _ = ((3 * crouzeixSdirk4Alpha ^ 2 + 2) * p3) / (9 * crouzeixSdirk4Alpha ^ 4))
      (by simp only [p3, hp, mul_zero, zero_div])
  have h10 : M 1 0 = -2 * k := (hsym 1 0).trans h01
  have h20 : M 2 0 = k := (hsym 2 0).trans h02
  have h21 : M 2 1 = -2 * k := (hsym 2 1).trans h12
  change dotProduct x (M *ᵥ x) = k * (x 0 - 2 * x 1 + x 2) ^ 2
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, h00, h01, h02, h10, h11, h12,
    h20, h21, h22]
  ring

/-- `crouzeixSdirk4Tableau` is algebraically stable. -/
theorem crouzeixSdirk4Tableau_isAlgebraicallyStable :
    crouzeixSdirk4Tableau.IsAlgebraicallyStable := by
  rw [ButcherTableau.isAlgebraicallyStable_iff]
  refine ⟨fun i ↦ (crouzeixSdirk4Tableau_weights_pos i).le,
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨crouzeixSdirk4Tableau.isHermitian_burrageButcherMatrix, fun x ↦ ?_⟩⟩
  have hpos : 0 ≤ (6 * crouzeixSdirk4Alpha ^ 2 + 6 * crouzeixSdirk4Alpha + 1) /
      (36 * crouzeixSdirk4Alpha ^ 4) := by
    have ha := crouzeixSdirk4Alpha_pos
    positivity
  rw [star_trivial, crouzeixSdirk4Tableau_burrageButcher_quad]
  exact mul_nonneg hpos (sq_nonneg _)

/-- Determinant of the `crouzeixSdirk4Tableau` stability pencil:
`det(I₃ - z A_ℂ) = (1 - crouzeixSdirk4Diag * z)³`. -/
theorem det_crouzeixSdirk4Tableau_stabilityPencil (z : ℂ) :
    (crouzeixSdirk4Tableau.stabilityPencil z).det = (1 - (crouzeixSdirk4Diag : ℂ) * z) ^ 3 := by
  rw [Matrix.det_fin_three]
  simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply, Fin.isValue,
    crouzeixSdirk4Tableau_matrix_zero_zero, crouzeixSdirk4Tableau_matrix_zero_one,
    crouzeixSdirk4Tableau_matrix_zero_two, crouzeixSdirk4Tableau_matrix_one_zero,
    crouzeixSdirk4Tableau_matrix_one_one, crouzeixSdirk4Tableau_matrix_one_two,
    crouzeixSdirk4Tableau_matrix_two_zero, crouzeixSdirk4Tableau_matrix_two_one,
    crouzeixSdirk4Tableau_matrix_two_two]
  norm_num
  ring

/-- Non-singularity of the `crouzeixSdirk4Tableau` stability pencil on `Re z ≤ 0`. -/
theorem det_crouzeixSdirk4Tableau_stabilityPencil_ne_zero {z : ℂ} (hz : z.re ≤ 0) :
    (crouzeixSdirk4Tableau.stabilityPencil z).det ≠ 0 := by
  rw [det_crouzeixSdirk4Tableau_stabilityPencil]
  have hre : 0 < (1 - (crouzeixSdirk4Diag : ℂ) * z).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [crouzeixSdirk4Diag_pos]
  exact pow_ne_zero 3 fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre

/-- Explicit rational stability function for `crouzeixSdirk4Tableau` whenever
`1 - crouzeixSdirk4Diag * z ≠ 0`. -/
theorem crouzeixSdirk4Tableau_stabilityFunction {z : ℂ}
    (hz : 1 - (crouzeixSdirk4Diag : ℂ) * z ≠ 0) :
    crouzeixSdirk4Tableau.stabilityFunction z =
      (1 - ((1 + 3 * (crouzeixSdirk4Alpha : ℂ)) / 2) * z +
        ((3 * (crouzeixSdirk4Alpha : ℂ) ^ 2 - 1) / 4) * z ^ 2 +
        ((crouzeixSdirk4Alpha : ℂ) * (3 * (crouzeixSdirk4Alpha : ℂ) + 2) / 8) * z ^ 3) /
          (1 - (crouzeixSdirk4Diag : ℂ) * z) ^ 3 := by
  have hdet_ne : (crouzeixSdirk4Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_crouzeixSdirk4Tableau_stabilityPencil]
    exact pow_ne_zero 3 hz
  have hu_det : IsUnit (crouzeixSdirk4Tableau.stabilityPencil z).det :=
    isUnit_iff_ne_zero.mpr hdet_ne
  rw [crouzeixSdirk4Tableau.stabilityFunction_of_isUnit hu_det]
  let α : ℂ := (crouzeixSdirk4Alpha : ℂ)
  let d : ℂ := 1 - (crouzeixSdirk4Diag : ℂ) * z
  have hd : d ≠ 0 := hz
  let n1 : ℂ := 1 - (1 + 2 * α) / 2 * z
  let n2 : ℂ := d ^ 2 + (1 + α) * z * d - (1 + 2 * α) * z * n1
  let u : Fin 3 → ℂ := fun i ↦ match i.val with | 0 => 1 / d | 1 => n1 / d ^ 2 | _ => n2 / d ^ 3
  have hPu : crouzeixSdirk4Tableau.stabilityPencil z *ᵥ u = 1 := by
    ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.zero_eta, Fin.reduceFinMk,
        ButcherTableau.stabilityPencil_apply, Matrix.one_apply, Fin.isValue,
        crouzeixSdirk4Tableau_matrix_zero_zero, crouzeixSdirk4Tableau_matrix_zero_one,
        crouzeixSdirk4Tableau_matrix_zero_two, crouzeixSdirk4Tableau_matrix_one_zero,
        crouzeixSdirk4Tableau_matrix_one_one, crouzeixSdirk4Tableau_matrix_one_two,
        crouzeixSdirk4Tableau_matrix_two_zero, crouzeixSdirk4Tableau_matrix_two_one,
        crouzeixSdirk4Tableau_matrix_two_two, Pi.one_apply, u, Fin.val_zero, Fin.val_one,
        Fin.val_two] <;>
      norm_num
    · rw [show (1 - z * (crouzeixSdirk4Diag : ℂ)) = d by dsimp only [d]; ring]
      exact mul_inv_cancel₀ hd
    · rw [show -(z * (-α / 2) * d⁻¹) = (α / 2 * z) / d by rw [div_eq_mul_inv]; ring]
      rw [show (1 - z * (crouzeixSdirk4Diag : ℂ)) = d by dsimp only [d]; ring, pow_two,
        mul_div_assoc', mul_div_mul_left _ _ hd, ← add_div]
      rw [show α / 2 * z + n1 = d by
        dsimp only [n1, d, α]; rw [crouzeixSdirk4Diag_def]; push_cast; ring]
      exact div_self hd
    · rw [show -(z * (1 + α) * d⁻¹) = (-(1 + α) * z * d) / d ^ 2 by
        rw [pow_two, mul_div_mul_right _ _ hd, div_eq_mul_inv]; ring]
      rw [show -(z * (-(2 * α) + -1) * (n1 / d ^ 2)) = ((1 + 2 * α) * z * n1) / d ^ 2 by
        rw [mul_div_assoc']; ring]
      rw [show (1 - z * (crouzeixSdirk4Diag : ℂ)) = d by dsimp only [d]; ring]
      rw [show d * (n2 / d ^ 3) = n2 / d ^ 2 by
        rw [pow_succ', mul_div_assoc', mul_div_mul_left _ _ hd]]
      simp only [← add_div]
      rw [show -(1 + α) * z * d + (1 + 2 * α) * z * n1 + n2 = d ^ 2 by dsimp only [n2]; ring]
      exact div_self (pow_ne_zero 2 hd)
  have hinv_eq : (crouzeixSdirk4Tableau.stabilityPencil z)⁻¹ *ᵥ 1 = u := by
    rw [← hPu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu_det, Matrix.one_mulVec]
  rw [hinv_eq, eq_div_iff (pow_ne_zero 3 hd)]
  simp only [dotProduct, Fin.sum_univ_three, ButcherTableau.complexWeights_apply,
    crouzeixSdirk4Tableau_weights_zero, crouzeixSdirk4Tableau_weights_one,
    crouzeixSdirk4Tableau_weights_two, u, Fin.val_zero, Fin.val_one, Fin.val_two]
  have ha : α ≠ 0 := Complex.ofReal_ne_zero.mpr crouzeixSdirk4Alpha_ne_zero
  have hp : 3 * α ^ 3 - 3 * α - 1 = 0 := by
    dsimp only [α]; exact_mod_cast crouzeixSdirk4Alpha_poly
  have hclear_d : (1 + z * (((1 / (6 * crouzeixSdirk4Alpha ^ 2) : ℝ) : ℂ) * (1 / d) +
      ((1 - 1 / (3 * crouzeixSdirk4Alpha ^ 2) : ℝ) : ℂ) * (n1 / d ^ 2) +
        ((1 / (6 * crouzeixSdirk4Alpha ^ 2) : ℝ) : ℂ) * (n2 / d ^ 3))) * d ^ 3 =
      d ^ 3 + z * ((1 / (6 * α ^ 2)) * d ^ 2 +
        (1 - 1 / (3 * α ^ 2)) * (n1 * d) + (1 / (6 * α ^ 2)) * n2) := by
    push_cast [α]; field_simp [hd]
  rw [hclear_d]
  have hclear_a : (24 * α ^ 2) * (d ^ 3 + z * ((1 / (6 * α ^ 2)) * d ^ 2 +
      (1 - 1 / (3 * α ^ 2)) * (n1 * d) + (1 / (6 * α ^ 2)) * n2)) =
      24 * α ^ 2 * d ^ 3 + z * (4 * d ^ 2 + (24 * α ^ 2 - 8) * (n1 * d) + 4 * n2) := by
    field_simp [ha]; ring
  have hclear_rhs : (24 * α ^ 2) * (1 - ((1 + 3 * α) / 2) * z +
      ((3 * α ^ 2 - 1) / 4) * z ^ 2 + (α * (3 * α + 2) / 8) * z ^ 3) =
      24 * α ^ 2 - 12 * α ^ 2 * (1 + 3 * α) * z +
        6 * α ^ 2 * (3 * α ^ 2 - 1) * z ^ 2 + 3 * α ^ 3 * (3 * α + 2) * z ^ 3 := by ring
  apply mul_left_cancel₀ (show (24 * α ^ 2 : ℂ) ≠ 0 by
    have h24 : (24 : ℂ) ≠ 0 := by norm_num
    exact mul_ne_zero h24 (pow_ne_zero 2 ha))
  rw [hclear_a, hclear_rhs]
  have hd2 : 2 * d = 2 - (1 + α) * z := by
    dsimp only [d, α]; rw [crouzeixSdirk4Diag_def]; push_cast; ring
  have hn1 : 2 * n1 = 2 - (1 + 2 * α) * z := by dsimp only [n1]; ring
  have hn2 : 4 * n2 = (2 - (1 + α) * z) ^ 2 + 2 * (1 + α) * z * (2 - (1 + α) * z) -
      2 * (1 + 2 * α) * z * (2 - (1 + 2 * α) * z) := by
    rw [← hd2, ← hn1]; dsimp only [n2]; ring
  apply mul_left_cancel₀ (show (8 : ℂ) ≠ 0 by norm_num)
  have hpoly : 8 * (24 * α ^ 2 * d ^ 3 + z * (4 * d ^ 2 + (24 * α ^ 2 - 8) * (n1 * d) + 4 * n2)) =
      24 * α ^ 2 * (2 * d) ^ 3 +
        z * (8 * (2 * d) ^ 2 + 2 * (24 * α ^ 2 - 8) * ((2 * n1) * (2 * d)) + 8 * (4 * n2)) := by
    ring
  rw [hpoly, hd2, hn1, hn2, ← sub_eq_zero]
  linear_combination (-8 * (α ^ 2 + 2 * α) * z ^ 3) * hp

/-- `crouzeixSdirk4Tableau` is $A$-stable. -/
theorem crouzeixSdirk4Tableau_isAStable : crouzeixSdirk4Tableau.IsAStable :=
  crouzeixSdirk4Tableau_isAlgebraicallyStable.isAStable
    fun _ hz ↦ det_crouzeixSdirk4Tableau_stabilityPencil_ne_zero hz

/-- `crouzeixSdirk4Tableau` is not $L$-stable, since
`R(-r) → -α (3α + 2) / (1 + α)³ ≠ 0` as `r → +∞`. -/
theorem not_crouzeixSdirk4Tableau_isLStable : ¬ crouzeixSdirk4Tableau.IsLStable := by
  let c1 : ℂ := (1 + 3 * (crouzeixSdirk4Alpha : ℂ)) / 2
  let c2 : ℂ := (3 * (crouzeixSdirk4Alpha : ℂ) ^ 2 - 1) / 4
  let c3 : ℂ := (crouzeixSdirk4Alpha : ℂ) * (3 * (crouzeixSdirk4Alpha : ℂ) + 2) / 8
  have hrat_tendsto : Filter.Tendsto (fun n : ℕ ↦
        ((n : ℂ)⁻¹ ^ 3 + c1 * (n : ℂ)⁻¹ ^ 2 + c2 * (n : ℂ)⁻¹ - c3) /
          ((n : ℂ)⁻¹ + (crouzeixSdirk4Diag : ℂ)) ^ 3)
      Filter.atTop (𝓝 (-c3 / (crouzeixSdirk4Diag : ℂ) ^ 3)) := by
    have hnum := (((tendsto_natCast_inv_zero.pow 3).add
      ((tendsto_const_nhds (x := c1)).mul (tendsto_natCast_inv_zero.pow 2))).add
      ((tendsto_const_nhds (x := c2)).mul tendsto_natCast_inv_zero)).sub
      (tendsto_const_nhds (x := c3))
    have hden := (tendsto_natCast_inv_zero.add
      (tendsto_const_nhds (x := (crouzeixSdirk4Diag : ℂ)))).pow 3
    rw [show -c3 / (crouzeixSdirk4Diag : ℂ) ^ 3 = ((0 : ℂ) ^ 3 + c1 * (0 : ℂ) ^ 2 + c2 * 0 - c3) /
        (0 + (crouzeixSdirk4Diag : ℂ)) ^ 3 by ring]
    exact hnum.div hden (by simp [crouzeixSdirk4Diag_ne_zero])
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℂ)⁻¹ ^ 3 + c1 * (n : ℂ)⁻¹ ^ 2 + c2 * (n : ℂ)⁻¹ - c3) /
          ((n : ℂ)⁻¹ + (crouzeixSdirk4Diag : ℂ)) ^ 3 =
        crouzeixSdirk4Tableau.stabilityFunction (-(n : ℂ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [crouzeixSdirk4Tableau_stabilityFunction
      (one_sub_ofReal_mul_neg_nat_ne_zero crouzeixSdirk4Diag_pos n)]
    have hden_ne := natCast_inv_add_ofReal_ne_zero crouzeixSdirk4Diag_pos hn
    change _ = (1 - c1 * (-(n : ℂ)) + c2 * (-(n : ℂ)) ^ 2 + c3 * (-(n : ℂ)) ^ 3) /
        (1 - (crouzeixSdirk4Diag : ℂ) * (-(n : ℂ))) ^ 3
    field_simp [hn_ne, hden_ne]; ring
  have hc3_ne : c3 ≠ 0 := by
    have hc3_real : crouzeixSdirk4Alpha * (3 * crouzeixSdirk4Alpha + 2) / 8 ≠ 0 := by
      have ha := crouzeixSdirk4Alpha_pos; positivity
    rw [show c3 = ((crouzeixSdirk4Alpha * (3 * crouzeixSdirk4Alpha + 2) / 8 : ℝ) : ℂ) by
      dsimp only [c3]; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hc3_real
  exact not_isLStable_of_tendsto_neg_nat
    (div_ne_zero (neg_ne_zero.mpr hc3_ne)
      (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr crouzeixSdirk4Diag_ne_zero)))
    (hrat_tendsto.congr' hev)

/-- Nonlinear $B$-stability corollary for `crouzeixSdirk4Tableau` on any real inner product
space. -/
theorem crouzeixSdirk4Tableau_norm_stageOut_sub_le_of_dissipative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → H} {h : ℝ} (hh : 0 ≤ h)
    (hdiss : ∀ u v : H, @inner ℝ H _ (f u - f v) (u - v) ≤ 0) {y₀ y₀' : H} {Y Y' : Fin 3 → H}
    (hY : crouzeixSdirk4Tableau.IsStageSolution f h y₀ Y)
    (hY' : crouzeixSdirk4Tableau.IsStageSolution f h y₀' Y') :
    ‖crouzeixSdirk4Tableau.stageOut f h y₀ Y - crouzeixSdirk4Tableau.stageOut f h y₀' Y'‖ ≤
      ‖y₀ - y₀'‖ :=
  crouzeixSdirk4Tableau.norm_stageOut_sub_le_of_dissipative
    crouzeixSdirk4Tableau_isAlgebraicallyStable hh hdiss hY hY'

end CrouzeixSDIRK4
