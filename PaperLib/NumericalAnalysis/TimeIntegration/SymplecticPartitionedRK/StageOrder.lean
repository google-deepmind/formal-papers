module

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import PaperLib.NumericalAnalysis.TimeIntegration.SymplecticPartitionedRK.Basic

/-!
# Internal Stage Orders and Canonical Explicit and Implicit Tableaus

Per-stage primal, adjoint, and tall-tree stage-order conditions together with exact stage-order
and OCP-order classifications for the explicit Heun (RK2), classical RK3, classical RK4,
implicit trapezoidal, and one-parameter explicit 3-stage OCP-order-3 tableaus.

## Main declarations

- `ButcherTableau.HasStageOrderAt`, `ButcherTableau.HasAdjointStageOrderAt`,
  `ButcherTableau.HasTallStageOrderThreeAt`, `ButcherTableau.HasStageOrderAt.mono`,
  `ButcherTableau.HasAdjointStageOrderAt.mono`, `ButcherTableau.hasStageOrderAt_two_iff`,
  `ButcherTableau.hasAdjointStageOrderAt_two_iff`, `ButcherTableau.hasStageOrderAt_three_iff`,
  `ButcherTableau.hasStageOrderAt_four_iff`.
- `rk3ClassicalTableau`, `rk4ClassicalTableau`, `implicitTrapezoidalTableau`,
  `explicitRK3OCPTableau`, `heunTableau_isOCPOrderTwo`, `heunTableau_hasEqualAdjointNodes`,
  `rk3ClassicalTableau_isOCPOrderThree`, `rk3ClassicalTableau_hasAdjointStageOrderAt_two_five`,
  `rk4ClassicalTableau_isOCPOrderFour`, `rk4ClassicalTableau_hasAdjointStageOrderAt_three_five`,
  `implicitTrapezoidalTableau_isOCPOrderTwo`,
  `not_hasEqualAdjointNodes_implicitTrapezoidalTableau`,
  `explicitRK3OCPTableau_isOCPOrderThree`.

## References

* Zuodi Xie, Tieqiang Gang, *Discrete LQR and ILQR methods based on high order Runge-Kutta
  methods*, arXiv:2112.15261 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace ButcherTableau

/-! ### Per-Stage Primal, Adjoint, and Tall-Tree Stage-Order Conditions -/

section StageOrderAt
variable {s : ℕ}

/-- Primal internal-stage order `q` at stage `i`:
`∑_j a_{ij} c_j^{l-2} = c_i^{l-1} / (l - 1)` for every `2 ≤ l ≤ q`.
Here `q` denotes the local stage error order `O(h^q)`, corresponding to Butcher's simplifying
assumption `C(q - 1)`. -/
@[expose] def HasStageOrderAt (T : ButcherTableau s) (i : Fin s) (q : ℕ) : Prop :=
  ∀ l : ℕ, 2 ≤ l → l ≤ q →
    (∑ j : Fin s, T.matrix i j * T.nodes j ^ (l - 2)) = T.nodes i ^ (l - 1) / (l - 1 : ℝ)

/-- Definitional equality unfolding `ButcherTableau.HasStageOrderAt`. -/
lemma hasStageOrderAt_def (T : ButcherTableau s) (i : Fin s) (q : ℕ) :
    T.HasStageOrderAt i q =
      ∀ l : ℕ, 2 ≤ l → l ≤ q →
        (∑ j : Fin s, T.matrix i j * T.nodes j ^ (l - 2)) =
          T.nodes i ^ (l - 1) / (l - 1 : ℝ) := rfl

/-- Equivalence unfolding `ButcherTableau.HasStageOrderAt`. -/
lemma hasStageOrderAt_iff {T : ButcherTableau s} {i : Fin s} {q : ℕ} :
    T.HasStageOrderAt i q ↔
      ∀ l : ℕ, 2 ≤ l → l ≤ q →
        (∑ j : Fin s, T.matrix i j * T.nodes j ^ (l - 2)) =
          T.nodes i ^ (l - 1) / (l - 1 : ℝ) := Iff.rfl

/-- Adjoint internal-stage order `q` at stage `i`:
`∑_j ā_{ij} c_j^{l-2} = c_i^{l-1} / (l - 1)` for every `2 ≤ l ≤ q`.
Here `q` denotes the local stage error order `O(h^q)`, corresponding to Butcher's simplifying
assumption `C(q - 1)` for the symplectic adjoint tableau. -/
@[expose] def HasAdjointStageOrderAt (T : ButcherTableau s) (i : Fin s) (q : ℕ) : Prop :=
  ∀ l : ℕ, 2 ≤ l → l ≤ q →
    (∑ j : Fin s, T.symplecticAdjoint.matrix i j * T.nodes j ^ (l - 2)) =
      T.nodes i ^ (l - 1) / (l - 1 : ℝ)

/-- Definitional equality unfolding `ButcherTableau.HasAdjointStageOrderAt`. -/
lemma hasAdjointStageOrderAt_def (T : ButcherTableau s) (i : Fin s) (q : ℕ) :
    T.HasAdjointStageOrderAt i q =
      ∀ l : ℕ, 2 ≤ l → l ≤ q →
        (∑ j : Fin s, T.symplecticAdjoint.matrix i j * T.nodes j ^ (l - 2)) =
          T.nodes i ^ (l - 1) / (l - 1 : ℝ) := rfl

/-- Equivalence unfolding `ButcherTableau.HasAdjointStageOrderAt`. -/
lemma hasAdjointStageOrderAt_iff {T : ButcherTableau s} {i : Fin s} {q : ℕ} :
    T.HasAdjointStageOrderAt i q ↔
      ∀ l : ℕ, 2 ≤ l → l ≤ q →
        (∑ j : Fin s, T.symplecticAdjoint.matrix i j * T.nodes j ^ (l - 2)) =
          T.nodes i ^ (l - 1) / (l - 1 : ℝ) := Iff.rfl

/-- Cubic tall-tree internal-stage condition at stage `i`:
`∑_{j,k} a_{ij} a_{jk} c_k = c_i^3 / 6`. -/
@[expose] def HasTallStageOrderThreeAt (T : ButcherTableau s) (i : Fin s) : Prop :=
  (∑ j : Fin s, ∑ k : Fin s, T.matrix i j * T.matrix j k * T.nodes k) = T.nodes i ^ 3 / 6

/-- Definitional equality unfolding `ButcherTableau.HasTallStageOrderThreeAt`. -/
lemma hasTallStageOrderThreeAt_def (T : ButcherTableau s) (i : Fin s) :
    T.HasTallStageOrderThreeAt i =
      ((∑ j : Fin s, ∑ k : Fin s, T.matrix i j * T.matrix j k * T.nodes k) =
        T.nodes i ^ 3 / 6) := rfl

@[simp, grind =] lemma hasTallStageOrderThreeAt_iff {T : ButcherTableau s} {i : Fin s} :
    T.HasTallStageOrderThreeAt i ↔
      (∑ j : Fin s, ∑ k : Fin s, T.matrix i j * T.matrix j k * T.nodes k) =
        T.nodes i ^ 3 / 6 := Iff.rfl

/-- Primal per-stage order `HasStageOrderAt` is downward-monotone in `q`. -/
theorem HasStageOrderAt.mono {T : ButcherTableau s} {i : Fin s} {q r : ℕ}
    (h : T.HasStageOrderAt i q) (hrq : r ≤ q) : T.HasStageOrderAt i r :=
  fun l hl2 hlr ↦ h l hl2 (hlr.trans hrq)

/-- Adjoint per-stage order `HasAdjointStageOrderAt` is downward-monotone in `q`. -/
theorem HasAdjointStageOrderAt.mono {T : ButcherTableau s} {i : Fin s} {q r : ℕ}
    (h : T.HasAdjointStageOrderAt i q) (hrq : r ≤ q) : T.HasAdjointStageOrderAt i r :=
  fun l hl2 hlr ↦ h l hl2 (hlr.trans hrq)

/-- Primal stage order 2 at stage `i` is equivalent to the row-sum condition `∑_j a_{ij} = c_i`. -/
theorem hasStageOrderAt_two_iff {T : ButcherTableau s} {i : Fin s} :
    T.HasStageOrderAt i 2 ↔ (∑ j : Fin s, T.matrix i j) = T.nodes i := by
  constructor
  · intro h; have h2 := h 2 le_rfl le_rfl; norm_num at h2; exact h2
  · intro h l hl2 hle; have hl : l = 2 := by omega
    subst hl; norm_num; exact h

/-- Adjoint stage order 2 at stage `i` is equivalent to `c̄_i = c_i`. -/
theorem hasAdjointStageOrderAt_two_iff {T : ButcherTableau s} {i : Fin s} :
    T.HasAdjointStageOrderAt i 2 ↔ T.symplecticAdjoint.nodes i = T.nodes i := by
  constructor
  · intro h; have h2 := h 2 le_rfl le_rfl
    norm_num [symplecticAdjoint_nodes_apply] at h2 ⊢; exact h2
  · intro h l hl2 hle; have hl : l = 2 := by omega
    subst hl; norm_num [symplecticAdjoint_nodes_apply] at h ⊢; exact h

/-- Primal stage order 3 at stage `i` is equivalent to `∑_j a_{ij} = c_i` and
`∑_j a_{ij} c_j = c_i^2 / 2`. -/
theorem hasStageOrderAt_three_iff {T : ButcherTableau s} {i : Fin s} :
    T.HasStageOrderAt i 3 ↔
      (∑ j : Fin s, T.matrix i j) = T.nodes i ∧
        (∑ j : Fin s, T.matrix i j * T.nodes j) = T.nodes i ^ 2 / 2 := by
  constructor
  · intro h; refine ⟨hasStageOrderAt_two_iff.mp (h.mono (by omega)), ?_⟩
    have h3 := h 3 (by omega) le_rfl; norm_num at h3; exact h3
  · rintro ⟨h2, h3⟩ l hl2 hle; interval_cases l
    · exact hasStageOrderAt_two_iff.mpr h2 2 le_rfl le_rfl
    · norm_num; exact h3

/-- Primal stage order 4 at stage `i` is equivalent to `HasStageOrderAt i 3` together with
`∑_j a_{ij} c_j^2 = c_i^3 / 3`. -/
theorem hasStageOrderAt_four_iff {T : ButcherTableau s} {i : Fin s} :
    T.HasStageOrderAt i 4 ↔
      T.HasStageOrderAt i 3 ∧
        (∑ j : Fin s, T.matrix i j * T.nodes j ^ 2) = T.nodes i ^ 3 / 3 := by
  constructor
  · intro h; refine ⟨h.mono (by omega), ?_⟩
    have h4 := h 4 (by omega) le_rfl; norm_num at h4; exact h4
  · rintro ⟨h3, h4⟩ l hl2 hle; interval_cases l
    · exact h3 2 le_rfl (by omega)
    · exact h3 3 (by omega) le_rfl
    · norm_num; exact h4
end StageOrderAt

end ButcherTableau

/-! ### Canonical Tableaus and Exact Stage-Order Classifications -/

section CanonicalTableaus

/-- The explicit Heun tableau satisfies OCP order 2. -/
theorem heunTableau_isOCPOrderTwo : heunTableau.IsOCPOrderTwo :=
  ⟨⟨fun _ ↦ by norm_num, heunTableau_isOrderOne⟩, heunTableau_isOrderTwo⟩

/-- The explicit Heun tableau satisfies `c_i = c̄_i` for both stages. -/
theorem heunTableau_hasEqualAdjointNodes : heunTableau.HasEqualAdjointNodes := fun i ↦ by
  fin_cases i <;> norm_num [ButcherTableau.symplecticAdjoint_nodes_apply, Fin.sum_univ_two]

/-- Stage 0 of `heunTableau` has primal stage order `q` for every `q : ℕ`. -/
theorem heunTableau_hasStageOrderAt_zero (q : ℕ) : heunTableau.HasStageOrderAt 0 q := by
  intro l hl2 _; have h1 : l - 1 ≠ 0 := by omega
  simp [zero_pow h1]

/-- Stage 1 of `heunTableau` has primal stage order 2, not 3. -/
theorem heunTableau_hasStageOrderAt_one_two :
    heunTableau.HasStageOrderAt 1 2 ∧ ¬ heunTableau.HasStageOrderAt 1 3 := by
  refine ⟨ButcherTableau.hasStageOrderAt_two_iff.mpr (by norm_num [Fin.sum_univ_two]), ?_⟩
  rw [ButcherTableau.hasStageOrderAt_three_iff]; norm_num [Fin.sum_univ_two]

/-- Both stages of `heunTableau` have adjoint stage order 2. -/
theorem heunTableau_hasAdjointStageOrderAt_two (i : Fin 2) :
    heunTableau.HasAdjointStageOrderAt i 2 :=
  ButcherTableau.hasAdjointStageOrderAt_two_iff.mpr (heunTableau_hasEqualAdjointNodes i).symm

/-- Stage 0 of `heunTableau` violates adjoint stage order 3 (`-1 / 2 ≠ 0`). -/
theorem not_heunTableau_hasAdjointStageOrderAt_zero_three :
    ¬ heunTableau.HasAdjointStageOrderAt 0 3 := fun h ↦ by
  have h3 := h 3 (by omega) le_rfl; norm_num [Fin.sum_univ_two] at h3

/-- Stage 1 of `heunTableau` has adjoint stage order 3, not 4 (`1 / 2 ≠ 1 / 3`). -/
theorem heunTableau_hasAdjointStageOrderAt_one_three :
    heunTableau.HasAdjointStageOrderAt 1 3 ∧ ¬ heunTableau.HasAdjointStageOrderAt 1 4 := by
  refine ⟨fun l hl2 hle ↦ by interval_cases l <;> norm_num [Fin.sum_univ_two], fun h ↦ ?_⟩
  have h4 := h 4 (by omega) le_rfl; norm_num [Fin.sum_univ_two] at h4

/-- The classical 3-stage explicit Kutta RK3 tableau:
`A = [[0, 0, 0], [1/2, 0, 0], [-1, 2, 0]]`, `b = (1/6, 2/3, 1/6)`, `c = (0, 1/2, 1)`. -/
@[expose] noncomputable def rk3ClassicalTableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.val, j.val with | 1, 0 => 1 / 2 | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0
  weights := fun i ↦ match i.val with | 0 => 1 / 6 | 1 => 2 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 2 | _ => 1

/-- Definitional unfolding of `rk3ClassicalTableau`. -/
lemma rk3ClassicalTableau_def :
    rk3ClassicalTableau =
      ⟨Matrix.of fun i j ↦
          match i.val, j.val with | 1, 0 => 1 / 2 | 2, 0 => -1 | 2, 1 => 2 | _, _ => 0,
        fun i ↦ match i.val with | 0 => 1 / 6 | 1 => 2 / 3 | _ => 1 / 6,
        fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 2 | _ => 1⟩ := rfl

@[simp, grind =] lemma rk3ClassicalTableau_matrix_of_le {i j : Fin 3} (hij : i ≤ j) :
    rk3ClassicalTableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [rk3ClassicalTableau]

@[simp, grind =] lemma rk3ClassicalTableau_matrix_one_zero :
    rk3ClassicalTableau.matrix 1 0 = 1 / 2 := rfl

@[simp, grind =] lemma rk3ClassicalTableau_matrix_two_zero :
    rk3ClassicalTableau.matrix 2 0 = -1 := rfl

@[simp, grind =] lemma rk3ClassicalTableau_matrix_two_one :
    rk3ClassicalTableau.matrix 2 1 = 2 := rfl

@[simp, grind =] lemma rk3ClassicalTableau_weights_zero :
    rk3ClassicalTableau.weights 0 = 1 / 6 := rfl

@[simp, grind =] lemma rk3ClassicalTableau_weights_one :
    rk3ClassicalTableau.weights 1 = 2 / 3 := rfl

@[simp, grind =] lemma rk3ClassicalTableau_weights_two :
    rk3ClassicalTableau.weights 2 = 1 / 6 := rfl

@[simp, grind =] lemma rk3ClassicalTableau_nodes_zero : rk3ClassicalTableau.nodes 0 = 0 := rfl

@[simp, grind =] lemma rk3ClassicalTableau_nodes_one : rk3ClassicalTableau.nodes 1 = 1 / 2 := rfl

@[simp, grind =] lemma rk3ClassicalTableau_nodes_two : rk3ClassicalTableau.nodes 2 = 1 := rfl

/-- `rk3ClassicalTableau` is explicit. -/
theorem rk3ClassicalTableau_isExplicit : rk3ClassicalTableau.IsExplicit :=
  fun _ _ hij ↦ rk3ClassicalTableau_matrix_of_le hij

/-- `rk3ClassicalTableau` is node-consistent. -/
theorem rk3ClassicalTableau_isNodeConsistent : rk3ClassicalTableau.IsNodeConsistent := fun i ↦ by
  fin_cases i <;> norm_num [Fin.sum_univ_three]

/-- `rk3ClassicalTableau` satisfies classical order 3. -/
theorem rk3ClassicalTableau_isOrderThree : rk3ClassicalTableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  norm_num [Fin.sum_univ_three]

/-- `rk3ClassicalTableau` satisfies `c_i = c̄_i` for all three stages. -/
theorem rk3ClassicalTableau_hasEqualAdjointNodes : rk3ClassicalTableau.HasEqualAdjointNodes :=
  fun i ↦ by fin_cases i <;> norm_num [ButcherTableau.symplecticAdjoint_nodes_apply,
    Fin.sum_univ_three]

/-- `rk3ClassicalTableau` satisfies OCP order 3. -/
theorem rk3ClassicalTableau_isOCPOrderThree : rk3ClassicalTableau.IsOCPOrderThree := by
  have hpos : ∀ i : Fin 3, 0 < rk3ClassicalTableau.weights i := fun i ↦ by fin_cases i <;> norm_num
  exact (ButcherTableau.isOCPOrderThree_iff_hasEqualAdjointNodes
    ⟨⟨hpos, rk3ClassicalTableau_isOrderThree.isOrderOne⟩,
      rk3ClassicalTableau_isOrderThree.isOrderTwo⟩
    rk3ClassicalTableau_isOrderThree).mpr rk3ClassicalTableau_hasEqualAdjointNodes

/-- Stage 0 of `rk3ClassicalTableau` has primal stage order `q` for every `q : ℕ`. -/
theorem rk3ClassicalTableau_hasStageOrderAt_zero (q : ℕ) :
    rk3ClassicalTableau.HasStageOrderAt 0 q := by
  intro l hl2 _; have h1 : l - 1 ≠ 0 := by omega
  simp [zero_pow h1]

/-- Stage 1 of `rk3ClassicalTableau` has primal stage order 2, not 3. -/
theorem rk3ClassicalTableau_hasStageOrderAt_one_two :
    rk3ClassicalTableau.HasStageOrderAt 1 2 ∧ ¬ rk3ClassicalTableau.HasStageOrderAt 1 3 := by
  refine ⟨ButcherTableau.hasStageOrderAt_two_iff.mpr (by norm_num [Fin.sum_univ_three]), ?_⟩
  rw [ButcherTableau.hasStageOrderAt_three_iff]; norm_num [Fin.sum_univ_three]

/-- Stage 2 of `rk3ClassicalTableau` has primal stage order 2, not 3. -/
theorem rk3ClassicalTableau_hasStageOrderAt_two_two :
    rk3ClassicalTableau.HasStageOrderAt 2 2 ∧ ¬ rk3ClassicalTableau.HasStageOrderAt 2 3 := by
  refine ⟨ButcherTableau.hasStageOrderAt_two_iff.mpr (by norm_num [Fin.sum_univ_three]), ?_⟩
  rw [ButcherTableau.hasStageOrderAt_three_iff]; norm_num [Fin.sum_univ_three]

/-- Stage 0 of `rk3ClassicalTableau` has adjoint stage order 2, not 3. -/
theorem rk3ClassicalTableau_hasAdjointStageOrderAt_zero_two :
    rk3ClassicalTableau.HasAdjointStageOrderAt 0 2 ∧
      ¬ rk3ClassicalTableau.HasAdjointStageOrderAt 0 3 := by
  refine ⟨ButcherTableau.hasAdjointStageOrderAt_two_iff.mpr
      (rk3ClassicalTableau_hasEqualAdjointNodes 0).symm, fun h ↦ ?_⟩
  have h3 := h 3 (by omega) le_rfl; norm_num [Fin.sum_univ_three] at h3

/-- Stage 1 of `rk3ClassicalTableau` has adjoint stage order 2, not 3. -/
theorem rk3ClassicalTableau_hasAdjointStageOrderAt_one_two :
    rk3ClassicalTableau.HasAdjointStageOrderAt 1 2 ∧
      ¬ rk3ClassicalTableau.HasAdjointStageOrderAt 1 3 := by
  refine ⟨ButcherTableau.hasAdjointStageOrderAt_two_iff.mpr
      (rk3ClassicalTableau_hasEqualAdjointNodes 1).symm, fun h ↦ ?_⟩
  have h3 := h 3 (by omega) le_rfl; norm_num [Fin.sum_univ_three] at h3

/-- Stage 2 of `rk3ClassicalTableau` has exact adjoint stage order 5 (corresponding to Butcher
`C(4)` / Simpson quadrature `ā_{2j} = b_j`), not 6 (`∑ b_j c_j^4 = 5/24 ≠ 1/5`). -/
theorem rk3ClassicalTableau_hasAdjointStageOrderAt_two_five :
    rk3ClassicalTableau.HasAdjointStageOrderAt 2 5 ∧
      ¬ rk3ClassicalTableau.HasAdjointStageOrderAt 2 6 := by
  refine ⟨fun l hl2 hle ↦ by interval_cases l <;> norm_num [Fin.sum_univ_three], fun h ↦ ?_⟩
  have h6 := h 6 (by omega) le_rfl; norm_num [Fin.sum_univ_three] at h6

/-- Stage 2 of `rk3ClassicalTableau` has adjoint stage order at least 3 (in fact 5; see
`rk3ClassicalTableau_hasAdjointStageOrderAt_two_five`), not 6. -/
theorem rk3ClassicalTableau_hasAdjointStageOrderAt_two_three :
    rk3ClassicalTableau.HasAdjointStageOrderAt 2 3 ∧
      ¬ rk3ClassicalTableau.HasAdjointStageOrderAt 2 6 :=
  ⟨rk3ClassicalTableau_hasAdjointStageOrderAt_two_five.1.mono (by omega),
    rk3ClassicalTableau_hasAdjointStageOrderAt_two_five.2⟩

/-- The classical 4-stage explicit RK4 tableau, reusing canonical `classicRK4Tableau`:
`a_{10} = 1/2`, `a_{21} = 1/2`, `a_{32} = 1`, `b = (1/6, 1/3, 1/3, 1/6)`,
`c = (0, 1/2, 1/2, 1)`. -/
noncomputable abbrev rk4ClassicalTableau : ButcherTableau 4 := classicRK4Tableau

/-- Definitional unfolding of `rk4ClassicalTableau`. -/
lemma rk4ClassicalTableau_def :
    rk4ClassicalTableau =
      ⟨Matrix.of fun i j ↦
          match i.val, j.val with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0,
        fun i ↦ match i.val with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6,
        fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := rfl

lemma rk4ClassicalTableau_matrix_of_le {i j : Fin 4} (hij : i ≤ j) :
    rk4ClassicalTableau.matrix i j = 0 := classicRK4Tableau_isExplicit i j hij

lemma rk4ClassicalTableau_matrix_one_zero :
    rk4ClassicalTableau.matrix 1 0 = 1 / 2 := rfl

lemma rk4ClassicalTableau_matrix_two_zero :
    rk4ClassicalTableau.matrix 2 0 = 0 := rfl

lemma rk4ClassicalTableau_matrix_two_one :
    rk4ClassicalTableau.matrix 2 1 = 1 / 2 := rfl

lemma rk4ClassicalTableau_matrix_three_zero :
    rk4ClassicalTableau.matrix 3 0 = 0 := rfl

lemma rk4ClassicalTableau_matrix_three_one :
    rk4ClassicalTableau.matrix 3 1 = 0 := rfl

lemma rk4ClassicalTableau_matrix_three_two :
    rk4ClassicalTableau.matrix 3 2 = 1 := rfl

lemma rk4ClassicalTableau_weights_zero :
    rk4ClassicalTableau.weights 0 = 1 / 6 := rfl

lemma rk4ClassicalTableau_weights_one :
    rk4ClassicalTableau.weights 1 = 1 / 3 := rfl

lemma rk4ClassicalTableau_weights_two :
    rk4ClassicalTableau.weights 2 = 1 / 3 := rfl

lemma rk4ClassicalTableau_weights_three :
    rk4ClassicalTableau.weights 3 = 1 / 6 := rfl

lemma rk4ClassicalTableau_nodes_zero : rk4ClassicalTableau.nodes 0 = 0 := rfl

lemma rk4ClassicalTableau_nodes_one : rk4ClassicalTableau.nodes 1 = 1 / 2 := rfl

lemma rk4ClassicalTableau_nodes_two : rk4ClassicalTableau.nodes 2 = 1 / 2 := rfl

lemma rk4ClassicalTableau_nodes_three : rk4ClassicalTableau.nodes 3 = 1 := rfl

/-- `rk4ClassicalTableau` is explicit. -/
theorem rk4ClassicalTableau_isExplicit : rk4ClassicalTableau.IsExplicit :=
  classicRK4Tableau_isExplicit

/-- `rk4ClassicalTableau` is node-consistent. -/
theorem rk4ClassicalTableau_isNodeConsistent : rk4ClassicalTableau.IsNodeConsistent :=
  classicRK4Tableau_isNodeConsistent

/-- `rk4ClassicalTableau` satisfies `c_i = c̄_i` for all four stages. -/
theorem rk4ClassicalTableau_hasEqualAdjointNodes : rk4ClassicalTableau.HasEqualAdjointNodes :=
  fun i ↦ by fin_cases i <;> norm_num [ButcherTableau.symplecticAdjoint_nodes_apply,
    Fin.sum_univ_four]

/-- `rk4ClassicalTableau` satisfies classical order 4. -/
theorem rk4ClassicalTableau_isOrderFour : rk4ClassicalTableau.IsOrderFour := by
  rw [ButcherTableau.isOrderFour_iff, ButcherTableau.isOrderThree_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_four]

/-- `rk4ClassicalTableau` satisfies OCP order 4. -/
theorem rk4ClassicalTableau_isOCPOrderFour : rk4ClassicalTableau.IsOCPOrderFour := by
  have hpos : ∀ i : Fin 4, 0 < rk4ClassicalTableau.weights i := fun i ↦ by fin_cases i <;> norm_num
  have h4 := rk4ClassicalTableau_isOrderFour
  have h3ocp : rk4ClassicalTableau.IsOCPOrderThree :=
    (ButcherTableau.isOCPOrderThree_iff_hasEqualAdjointNodes
      ⟨⟨hpos, h4.isOrderThree.isOrderOne⟩, h4.isOrderThree.isOrderTwo⟩ h4.isOrderThree).mpr
      rk4ClassicalTableau_hasEqualAdjointNodes
  have hce : ∀ i : Fin 4,
      rk4ClassicalTableau.symplecticAdjoint.nodes i = rk4ClassicalTableau.nodes i := fun i ↦
    (rk4ClassicalTableau_hasEqualAdjointNodes i).symm
  refine ⟨h3ocp, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [hce]; exact h4.2.1
  · norm_num [Fin.sum_univ_four]
  · simp_rw [hce]; exact h4.2.2.1
  · simp_rw [hce]; norm_num [Fin.sum_univ_four]
  · simp_rw [hce]; exact h4.2.2.2.1
  · norm_num [Fin.sum_univ_four]
  · simp_rw [hce]; norm_num [Fin.sum_univ_four]
  · norm_num [Fin.sum_univ_four]
  · norm_num [Fin.sum_univ_four]
  · norm_num [Fin.sum_univ_four]

/-- Stage 0 of `rk4ClassicalTableau` has primal stage order `q` for every `q : ℕ`. -/
theorem rk4ClassicalTableau_hasStageOrderAt_zero (q : ℕ) :
    rk4ClassicalTableau.HasStageOrderAt 0 q := by
  intro l hl2 _; have h1 : l - 1 ≠ 0 := by omega
  simp [zero_pow h1]

/-- Stage 1 of `rk4ClassicalTableau` has primal stage order 2, not 3. -/
theorem rk4ClassicalTableau_hasStageOrderAt_one_two :
    rk4ClassicalTableau.HasStageOrderAt 1 2 ∧ ¬ rk4ClassicalTableau.HasStageOrderAt 1 3 := by
  refine ⟨ButcherTableau.hasStageOrderAt_two_iff.mpr (by norm_num [Fin.sum_univ_four]), ?_⟩
  rw [ButcherTableau.hasStageOrderAt_three_iff]; norm_num [Fin.sum_univ_four]

/-- Stage 2 of `rk4ClassicalTableau` has primal stage order 2, not 3. -/
theorem rk4ClassicalTableau_hasStageOrderAt_two_two :
    rk4ClassicalTableau.HasStageOrderAt 2 2 ∧ ¬ rk4ClassicalTableau.HasStageOrderAt 2 3 := by
  refine ⟨ButcherTableau.hasStageOrderAt_two_iff.mpr (by norm_num [Fin.sum_univ_four]), ?_⟩
  rw [ButcherTableau.hasStageOrderAt_three_iff]; norm_num [Fin.sum_univ_four]

/-- Stage 3 of `rk4ClassicalTableau` has primal stage order 3, not 4. -/
theorem rk4ClassicalTableau_hasStageOrderAt_three_three :
    rk4ClassicalTableau.HasStageOrderAt 3 3 ∧ ¬ rk4ClassicalTableau.HasStageOrderAt 3 4 := by
  refine ⟨ButcherTableau.hasStageOrderAt_three_iff.mpr (by norm_num [Fin.sum_univ_four]), ?_⟩
  rw [ButcherTableau.hasStageOrderAt_four_iff]; norm_num [Fin.sum_univ_four]

/-- Stage 3 of `rk4ClassicalTableau` violates the cubic tall-tree condition
(`∑_{j,k} a_{3j} a_{jk} c_k = 1 / 4 ≠ 1 / 6`). -/
theorem not_rk4ClassicalTableau_hasTallStageOrderThreeAt_three :
    ¬ rk4ClassicalTableau.HasTallStageOrderThreeAt 3 := by
  rw [ButcherTableau.hasTallStageOrderThreeAt_iff]; norm_num [Fin.sum_univ_four]

/-- Stage 0 of `rk4ClassicalTableau` has adjoint stage order 3, not 4 (`-1 / 12 ≠ 0`). -/
theorem rk4ClassicalTableau_hasAdjointStageOrderAt_zero_three :
    rk4ClassicalTableau.HasAdjointStageOrderAt 0 3 ∧
      ¬ rk4ClassicalTableau.HasAdjointStageOrderAt 0 4 := by
  refine ⟨fun l hl2 hle ↦ by interval_cases l <;> norm_num [Fin.sum_univ_four], fun h ↦ ?_⟩
  have h4 := h 4 (by omega) le_rfl; norm_num [Fin.sum_univ_four] at h4

/-- Stage 1 of `rk4ClassicalTableau` has adjoint stage order 2, not 3. -/
theorem rk4ClassicalTableau_hasAdjointStageOrderAt_one_two :
    rk4ClassicalTableau.HasAdjointStageOrderAt 1 2 ∧
      ¬ rk4ClassicalTableau.HasAdjointStageOrderAt 1 3 := by
  refine ⟨ButcherTableau.hasAdjointStageOrderAt_two_iff.mpr
      (rk4ClassicalTableau_hasEqualAdjointNodes 1).symm, fun h ↦ ?_⟩
  have h3 := h 3 (by omega) le_rfl; norm_num [Fin.sum_univ_four] at h3

/-- Stage 2 of `rk4ClassicalTableau` has adjoint stage order 2, not 3. -/
theorem rk4ClassicalTableau_hasAdjointStageOrderAt_two_two :
    rk4ClassicalTableau.HasAdjointStageOrderAt 2 2 ∧
      ¬ rk4ClassicalTableau.HasAdjointStageOrderAt 2 3 := by
  refine ⟨ButcherTableau.hasAdjointStageOrderAt_two_iff.mpr
      (rk4ClassicalTableau_hasEqualAdjointNodes 2).symm, fun h ↦ ?_⟩
  have h3 := h 3 (by omega) le_rfl; norm_num [Fin.sum_univ_four] at h3

/-- Stage 3 of `rk4ClassicalTableau` has exact adjoint stage order 5 (corresponding to Butcher
`C(4)` / Simpson quadrature `ā_{3j} = b_j`), not 6 (`∑ b_j c_j^4 = 5/24 ≠ 1/5`). -/
theorem rk4ClassicalTableau_hasAdjointStageOrderAt_three_five :
    rk4ClassicalTableau.HasAdjointStageOrderAt 3 5 ∧
      ¬ rk4ClassicalTableau.HasAdjointStageOrderAt 3 6 := by
  refine ⟨fun l hl2 hle ↦ by interval_cases l <;> norm_num [Fin.sum_univ_four], fun h ↦ ?_⟩
  have h6 := h 6 (by omega) le_rfl; norm_num [Fin.sum_univ_four] at h6

/-- Stage 3 of `rk4ClassicalTableau` has adjoint stage order at least 4 (in fact 5; see
`rk4ClassicalTableau_hasAdjointStageOrderAt_three_five`), not 6. -/
theorem rk4ClassicalTableau_hasAdjointStageOrderAt_three_four :
    rk4ClassicalTableau.HasAdjointStageOrderAt 3 4 ∧
      ¬ rk4ClassicalTableau.HasAdjointStageOrderAt 3 6 :=
  ⟨rk4ClassicalTableau_hasAdjointStageOrderAt_three_five.1.mono (by omega),
    rk4ClassicalTableau_hasAdjointStageOrderAt_three_five.2⟩

/-- The 2-stage implicit trapezoidal (Lobatto IIIA) Butcher tableau:
`A = [[0, 0], [1/2, 1/2]]`, `b = (1/2, 1/2)`, `c = (0, 1)`. -/
@[expose] noncomputable def implicitTrapezoidalTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 2 | 1, 1 => 1 / 2 | _, _ => 0
  weights := fun _ ↦ 1 / 2
  nodes := fun i ↦ match i.val with | 0 => 0 | _ => 1

/-- Definitional unfolding of `implicitTrapezoidalTableau`. -/
lemma implicitTrapezoidalTableau_def :
    implicitTrapezoidalTableau =
      ⟨Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 2 | 1, 1 => 1 / 2 | _, _ => 0,
        fun _ ↦ 1 / 2, fun i ↦ match i.val with | 0 => 0 | _ => 1⟩ := rfl

@[simp, grind =] lemma implicitTrapezoidalTableau_matrix_zero (j : Fin 2) :
    implicitTrapezoidalTableau.matrix 0 j = 0 := by fin_cases j <;> rfl

@[simp, grind =] lemma implicitTrapezoidalTableau_matrix_one (j : Fin 2) :
    implicitTrapezoidalTableau.matrix 1 j = 1 / 2 := by fin_cases j <;> rfl

@[simp, grind =] lemma implicitTrapezoidalTableau_weights_apply (i : Fin 2) :
    implicitTrapezoidalTableau.weights i = 1 / 2 := rfl

@[simp, grind =] lemma implicitTrapezoidalTableau_nodes_zero :
    implicitTrapezoidalTableau.nodes 0 = 0 := rfl

@[simp, grind =] lemma implicitTrapezoidalTableau_nodes_one :
    implicitTrapezoidalTableau.nodes 1 = 1 := rfl

/-- `implicitTrapezoidalTableau` is node-consistent. -/
theorem implicitTrapezoidalTableau_isNodeConsistent :
    implicitTrapezoidalTableau.IsNodeConsistent := fun i ↦ by
  fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- `implicitTrapezoidalTableau` is not explicit (`a_{11} = 1 / 2 ≠ 0`). -/
theorem not_implicitTrapezoidalTableau_isExplicit : ¬ implicitTrapezoidalTableau.IsExplicit :=
  fun h ↦ by have h11 := h 1 1 le_rfl; norm_num at h11

/-- `implicitTrapezoidalTableau` satisfies OCP order 2. -/
theorem implicitTrapezoidalTableau_isOCPOrderTwo : implicitTrapezoidalTableau.IsOCPOrderTwo := by
  rw [ButcherTableau.isOCPOrderTwo_iff, ButcherTableau.isOCPOrderOne_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨fun _ ↦ by norm_num, ?_⟩, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_two]

/-- Adjoint nodes of `implicitTrapezoidalTableau` equal `1 / 2` at both stages. -/
@[grind =] lemma implicitTrapezoidalTableau_symplecticAdjoint_nodes (i : Fin 2) :
    implicitTrapezoidalTableau.symplecticAdjoint.nodes i = 1 / 2 := by
  fin_cases i <;> norm_num [ButcherTableau.symplecticAdjoint_nodes_apply, Fin.sum_univ_two]

/-- `implicitTrapezoidalTableau` fails `HasEqualAdjointNodes` (`c_0 = 0 ≠ 1 / 2 = c̄_0` and
`c_1 = 1 ≠ 1 / 2 = c̄_1`). -/
theorem not_hasEqualAdjointNodes_implicitTrapezoidalTableau :
    ¬ implicitTrapezoidalTableau.HasEqualAdjointNodes := fun h ↦ by
  have h0 := h 0
  rw [implicitTrapezoidalTableau_nodes_zero,
    implicitTrapezoidalTableau_symplecticAdjoint_nodes] at h0
  norm_num at h0

/-- Both stages of `implicitTrapezoidalTableau` violate adjoint stage order 2. -/
theorem not_implicitTrapezoidalTableau_hasAdjointStageOrderAt_two (i : Fin 2) :
    ¬ implicitTrapezoidalTableau.HasAdjointStageOrderAt i 2 := by
  rw [ButcherTableau.hasAdjointStageOrderAt_two_iff,
    implicitTrapezoidalTableau_symplecticAdjoint_nodes]
  fin_cases i <;> norm_num

/-- The one-parameter family of 3-stage explicit OCP-order-3 Butcher tableaus parameterized by
`c₂ : ℝ` (well-defined with positive weights for `1 / 3 < c₂ < 2 / 3`). -/
@[expose] noncomputable def explicitRK3OCPTableau (c₂ : ℝ) : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.val, j.val with
    | 1, 0 => c₂
    | 2, 0 => (3 * c₂ - 1 - 3 * c₂ ^ 2) / (c₂ * (2 - 3 * c₂))
    | 2, 1 => (1 - c₂) / (c₂ * (2 - 3 * c₂))
    | _, _ => 0
  weights := fun i ↦
    match i.val with
    | 0 => (c₂ - 1 / 3) / (2 * c₂)
    | 1 => 1 / (6 * c₂ * (1 - c₂))
    | _ => (2 - 3 * c₂) / (6 * (1 - c₂))
  nodes := fun i ↦ match i.val with | 0 => 0 | 1 => c₂ | _ => 1

/-- Definitional unfolding of `explicitRK3OCPTableau`. -/
lemma explicitRK3OCPTableau_def (c₂ : ℝ) :
    explicitRK3OCPTableau c₂ =
      ⟨Matrix.of fun i j ↦
          match i.val, j.val with
          | 1, 0 => c₂
          | 2, 0 => (3 * c₂ - 1 - 3 * c₂ ^ 2) / (c₂ * (2 - 3 * c₂))
          | 2, 1 => (1 - c₂) / (c₂ * (2 - 3 * c₂))
          | _, _ => 0,
        fun i ↦
          match i.val with
          | 0 => (c₂ - 1 / 3) / (2 * c₂)
          | 1 => 1 / (6 * c₂ * (1 - c₂))
          | _ => (2 - 3 * c₂) / (6 * (1 - c₂)),
        fun i ↦ match i.val with | 0 => 0 | 1 => c₂ | _ => 1⟩ := rfl

@[simp, grind =] lemma explicitRK3OCPTableau_matrix_of_le (c₂ : ℝ) {i j : Fin 3} (hij : i ≤ j) :
    (explicitRK3OCPTableau c₂).matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [explicitRK3OCPTableau]

@[simp, grind =] lemma explicitRK3OCPTableau_matrix_one_zero (c₂ : ℝ) :
    (explicitRK3OCPTableau c₂).matrix 1 0 = c₂ := rfl

@[simp, grind =] lemma explicitRK3OCPTableau_matrix_two_zero (c₂ : ℝ) :
    (explicitRK3OCPTableau c₂).matrix 2 0 = (3 * c₂ - 1 - 3 * c₂ ^ 2) / (c₂ * (2 - 3 * c₂)) := rfl

@[simp, grind =] lemma explicitRK3OCPTableau_matrix_two_one (c₂ : ℝ) :
    (explicitRK3OCPTableau c₂).matrix 2 1 = (1 - c₂) / (c₂ * (2 - 3 * c₂)) := rfl

@[simp, grind =] lemma explicitRK3OCPTableau_weights_zero (c₂ : ℝ) :
    (explicitRK3OCPTableau c₂).weights 0 = (c₂ - 1 / 3) / (2 * c₂) := rfl

@[simp, grind =] lemma explicitRK3OCPTableau_weights_one (c₂ : ℝ) :
    (explicitRK3OCPTableau c₂).weights 1 = 1 / (6 * c₂ * (1 - c₂)) := rfl

@[simp, grind =] lemma explicitRK3OCPTableau_weights_two (c₂ : ℝ) :
    (explicitRK3OCPTableau c₂).weights 2 = (2 - 3 * c₂) / (6 * (1 - c₂)) := rfl

@[simp, grind =] lemma explicitRK3OCPTableau_nodes_zero (c₂ : ℝ) :
    (explicitRK3OCPTableau c₂).nodes 0 = 0 := rfl

@[simp, grind =] lemma explicitRK3OCPTableau_nodes_one (c₂ : ℝ) :
    (explicitRK3OCPTableau c₂).nodes 1 = c₂ := rfl

@[simp, grind =] lemma explicitRK3OCPTableau_nodes_two (c₂ : ℝ) :
    (explicitRK3OCPTableau c₂).nodes 2 = 1 := rfl

/-- At `c₂ = 1 / 2`, `explicitRK3OCPTableau (1 / 2)` specializes to `rk3ClassicalTableau`. -/
theorem explicitRK3OCPTableau_half : explicitRK3OCPTableau (1 / 2) = rk3ClassicalTableau := by
  ext i j
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num

/-- `explicitRK3OCPTableau c₂` is explicit for every `c₂ : ℝ`. -/
theorem explicitRK3OCPTableau_isExplicit (c₂ : ℝ) : (explicitRK3OCPTableau c₂).IsExplicit :=
  fun _ _ hij ↦ explicitRK3OCPTableau_matrix_of_le c₂ hij

/-- `explicitRK3OCPTableau c₂` is node-consistent whenever `c₂ ≠ 0` and `2 - 3 * c₂ ≠ 0`. -/
theorem explicitRK3OCPTableau_isNodeConsistent {c₂ : ℝ} (hc0 : c₂ ≠ 0) (hc2 : 2 - 3 * c₂ ≠ 0) :
    (explicitRK3OCPTableau c₂).IsNodeConsistent := fun i ↦ by
  fin_cases i
  · simp
  · simp [Fin.sum_univ_three]
  · simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceFinMk,
      explicitRK3OCPTableau_nodes_two, explicitRK3OCPTableau_matrix_two_zero,
      explicitRK3OCPTableau_matrix_two_one, explicitRK3OCPTableau_matrix_of_le c₂ le_rfl, add_zero]
    field_simp [hc0, hc2]; ring

/-- For `1 / 3 < c₂ < 2 / 3`, `explicitRK3OCPTableau c₂` satisfies OCP order 3 and has equal
primal and adjoint nodes. -/
theorem explicitRK3OCPTableau_isOCPOrderThree {c₂ : ℝ} (hl : 1 / 3 < c₂) (hu : c₂ < 2 / 3) :
    (explicitRK3OCPTableau c₂).IsOCPOrderThree := by
  have hc0 : c₂ ≠ 0 := by linarith
  have hc1 : 1 - c₂ ≠ 0 := by linarith
  have hc2 : 2 - 3 * c₂ ≠ 0 := by linarith
  have hpos : ∀ i : Fin 3, 0 < (explicitRK3OCPTableau c₂).weights i := fun i ↦ by
    fin_cases i
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos one_pos (by nlinarith)
    · exact div_pos (by linarith) (by linarith)
  have h3 : (explicitRK3OCPTableau c₂).IsOrderThree := by
    rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
      ButcherTableau.isOrderOne_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [Fin.sum_univ_three, Fin.isValue, explicitRK3OCPTableau_weights_zero,
        explicitRK3OCPTableau_weights_one, explicitRK3OCPTableau_weights_two]
      field_simp [hc0, hc1]; ring
    · simp only [Fin.sum_univ_three, Fin.isValue, explicitRK3OCPTableau_weights_zero,
        explicitRK3OCPTableau_weights_one, explicitRK3OCPTableau_weights_two,
        explicitRK3OCPTableau_nodes_zero, explicitRK3OCPTableau_nodes_one,
        explicitRK3OCPTableau_nodes_two]
      field_simp [hc0, hc1]; ring
    · simp only [Fin.sum_univ_three, Fin.isValue, explicitRK3OCPTableau_weights_zero,
        explicitRK3OCPTableau_weights_one, explicitRK3OCPTableau_weights_two,
        explicitRK3OCPTableau_nodes_zero, explicitRK3OCPTableau_nodes_one,
        explicitRK3OCPTableau_nodes_two]
      field_simp [hc0, hc1]; ring
    · simp only [Fin.sum_univ_three, Fin.isValue, explicitRK3OCPTableau_weights_zero,
        explicitRK3OCPTableau_weights_one, explicitRK3OCPTableau_weights_two,
        explicitRK3OCPTableau_nodes_zero, explicitRK3OCPTableau_nodes_one,
        explicitRK3OCPTableau_nodes_two, explicitRK3OCPTableau_matrix_one_zero,
        explicitRK3OCPTableau_matrix_two_zero, explicitRK3OCPTableau_matrix_two_one,
        explicitRK3OCPTableau_matrix_of_le c₂ (le_refl _),
        explicitRK3OCPTableau_matrix_of_le c₂ (show (0 : Fin 3) ≤ 1 by decide),
        explicitRK3OCPTableau_matrix_of_le c₂ (show (0 : Fin 3) ≤ 2 by decide),
        explicitRK3OCPTableau_matrix_of_le c₂ (show (1 : Fin 3) ≤ 2 by decide)]
      have hc2' : 2 - c₂ * 3 ≠ 0 := by linarith
      field_simp [hc0, hc1, hc2, hc2']; ring
  refine (ButcherTableau.isOCPOrderThree_iff_hasEqualAdjointNodes
    ⟨⟨hpos, h3.isOrderOne⟩, h3.isOrderTwo⟩ h3).mpr ?_
  rw [ButcherTableau.hasEqualAdjointNodes_iff_weights_sub_sum h3.isOrderOne
    fun i ↦ (hpos i).ne']
  have hc2' : 2 - c₂ * 3 ≠ 0 := by linarith
  have h1c' : 6 - c₂ * 6 ≠ 0 := by linarith
  have hc1' : c₂ * 6 - c₂ ^ 2 * 6 ≠ 0 := by nlinarith
  intro i; rw [Fin.sum_univ_three]; fin_cases i
  · change (explicitRK3OCPTableau c₂).weights 0 -
        ((explicitRK3OCPTableau c₂).weights 0 * (explicitRK3OCPTableau c₂).matrix 0 0 +
          (explicitRK3OCPTableau c₂).weights 1 * (explicitRK3OCPTableau c₂).matrix 1 0 +
          (explicitRK3OCPTableau c₂).weights 2 * (explicitRK3OCPTableau c₂).matrix 2 0) =
      (explicitRK3OCPTableau c₂).weights 0 * (explicitRK3OCPTableau c₂).nodes 0
    simp only [explicitRK3OCPTableau_weights_zero, explicitRK3OCPTableau_weights_one,
      explicitRK3OCPTableau_weights_two, explicitRK3OCPTableau_matrix_one_zero,
      explicitRK3OCPTableau_matrix_two_zero, explicitRK3OCPTableau_nodes_zero,
      explicitRK3OCPTableau_matrix_of_le c₂ le_rfl]
    field_simp [hc0, hc1, hc2, hc2', h1c', hc1']; ring
  · change (explicitRK3OCPTableau c₂).weights 1 -
        ((explicitRK3OCPTableau c₂).weights 0 * (explicitRK3OCPTableau c₂).matrix 0 1 +
          (explicitRK3OCPTableau c₂).weights 1 * (explicitRK3OCPTableau c₂).matrix 1 1 +
          (explicitRK3OCPTableau c₂).weights 2 * (explicitRK3OCPTableau c₂).matrix 2 1) =
      (explicitRK3OCPTableau c₂).weights 1 * (explicitRK3OCPTableau c₂).nodes 1
    simp only [explicitRK3OCPTableau_weights_zero, explicitRK3OCPTableau_weights_one,
      explicitRK3OCPTableau_weights_two, explicitRK3OCPTableau_matrix_two_one,
      explicitRK3OCPTableau_nodes_one,
      explicitRK3OCPTableau_matrix_of_le c₂ (show (0 : Fin 3) ≤ 1 by decide),
      explicitRK3OCPTableau_matrix_of_le c₂ le_rfl]
    field_simp [hc0, hc1, hc2, hc2', h1c', hc1']; ring
  · change (explicitRK3OCPTableau c₂).weights 2 -
        ((explicitRK3OCPTableau c₂).weights 0 * (explicitRK3OCPTableau c₂).matrix 0 2 +
          (explicitRK3OCPTableau c₂).weights 1 * (explicitRK3OCPTableau c₂).matrix 1 2 +
          (explicitRK3OCPTableau c₂).weights 2 * (explicitRK3OCPTableau c₂).matrix 2 2) =
      (explicitRK3OCPTableau c₂).weights 2 * (explicitRK3OCPTableau c₂).nodes 2
    simp only [explicitRK3OCPTableau_nodes_two,
      explicitRK3OCPTableau_matrix_of_le c₂ (show (0 : Fin 3) ≤ 2 by decide),
      explicitRK3OCPTableau_matrix_of_le c₂ (show (1 : Fin 3) ≤ 2 by decide),
      explicitRK3OCPTableau_matrix_of_le c₂ le_rfl]
    ring
end CanonicalTableaus
