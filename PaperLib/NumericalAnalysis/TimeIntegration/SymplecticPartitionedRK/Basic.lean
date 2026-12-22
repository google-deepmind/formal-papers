module

public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK

/-!
# Symplectic Adjoint Butcher Tableaus and OCP Order Conditions

Symplectic adjoint Butcher tableaus $\bar{a}_{ij} = b_j - b_j a_{ji} / b_i$, equal primal-adjoint
nodes, and Hager's optimal control problem (OCP) / symplectic partitioned Runge–Kutta (SPRK)
order conditions up to order 4.

## Main declarations

- `ButcherTableau.symplecticAdjoint`, `ButcherTableau.symplecticAdjoint_isNodeConsistent`,
  `ButcherTableau.weights_mul_symplecticAdjoint_add`,
  `ButcherTableau.symplecticAdjoint_symplecticAdjoint`,
  `ButcherTableau.symplecticAdjoint_eq_self_iff`, `ButcherTableau.HasEqualAdjointNodes`,
  `ButcherTableau.hasEqualAdjointNodes_iff_weights_sub_sum`.
- `ButcherTableau.IsOCPOrderOne`, `ButcherTableau.IsOCPOrderTwo`,
  `ButcherTableau.IsOCPOrderThree`, `ButcherTableau.IsOCPOrderFour`,
  `ButcherTableau.IsOCPOrderTwo.sum_weights_mul_adjoint_nodes`,
  `ButcherTableau.sum_weights_mul_nodes_mul_adjoint_nodes_eq`,
  `ButcherTableau.isOCPOrderThree_iff_hasEqualAdjointNodes`,
  `ButcherTableau.isOCPOrderFour_of_isSymplecticTableau`.

## References

* Zuodi Xie, Tieqiang Gang, *Discrete LQR and ILQR methods based on high order Runge-Kutta
  methods*, arXiv:2112.15261 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ButcherTableau

/-! ### Symplectic Adjoint Tableau and Equal-Node Characterization -/

section SymplecticAdjoint
variable {s : ℕ}

/-- The symplectic adjoint Butcher tableau `T̄` associated with `T`, defined by
`ā_{ij} = b_j - b_j a_{ji} / b_i`, `b̄_i = b_i`, and `c̄_i = ∑_j ā_{ij}`.
Intended for tableaus with nonzero weights `∀ i, T.weights i ≠ 0`. -/
noncomputable def symplecticAdjoint (T : ButcherTableau s) : ButcherTableau s where
  matrix := Matrix.of fun i j ↦ T.weights j - T.weights j * T.matrix j i / T.weights i
  weights := T.weights
  nodes := fun i ↦ ∑ j : Fin s, (T.weights j - T.weights j * T.matrix j i / T.weights i)

/-- Definitional unfolding of `ButcherTableau.symplecticAdjoint`. -/
lemma symplecticAdjoint_def (T : ButcherTableau s) :
    T.symplecticAdjoint =
      ⟨Matrix.of fun i j ↦ T.weights j - T.weights j * T.matrix j i / T.weights i,
        T.weights,
        fun i ↦ ∑ j : Fin s, (T.weights j - T.weights j * T.matrix j i / T.weights i)⟩ := rfl

@[simp, grind =] lemma symplecticAdjoint_matrix_apply (T : ButcherTableau s) (i j : Fin s) :
    T.symplecticAdjoint.matrix i j = T.weights j - T.weights j * T.matrix j i / T.weights i := rfl

@[simp, grind =] lemma symplecticAdjoint_weights_apply (T : ButcherTableau s) (i : Fin s) :
    T.symplecticAdjoint.weights i = T.weights i := rfl

@[simp, grind =] lemma symplecticAdjoint_nodes_apply (T : ButcherTableau s) (i : Fin s) :
    T.symplecticAdjoint.nodes i =
      ∑ j : Fin s, (T.weights j - T.weights j * T.matrix j i / T.weights i) := rfl

/-- The symplectic adjoint tableau is always node-consistent (`c̄_i = ∑_j ā_{ij}`). -/
theorem symplecticAdjoint_isNodeConsistent (T : ButcherTableau s) :
    T.symplecticAdjoint.IsNodeConsistent := fun _ ↦ rfl

/-- Partitioned symplecticity identity `b_i ā_{ij} + b_j a_{ji} = b_i b_j` whenever
`T.weights i ≠ 0`. -/
theorem weights_mul_symplecticAdjoint_add (T : ButcherTableau s) {i : Fin s}
    (hbi : T.weights i ≠ 0) (j : Fin s) :
    T.weights i * T.symplecticAdjoint.matrix i j + T.weights j * T.matrix j i =
      T.weights i * T.weights j := by
  rw [symplecticAdjoint_matrix_apply]; field_simp [hbi]; ring

/-- The symplectic adjoint is an involution on node-consistent tableaus with nonzero weights
(`T̄̄ = T`). -/
theorem symplecticAdjoint_symplecticAdjoint (T : ButcherTableau s)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) (hc : T.IsNodeConsistent) :
    T.symplecticAdjoint.symplecticAdjoint = T := by
  ext i j
  · simp only [symplecticAdjoint_matrix_apply, symplecticAdjoint_weights_apply]
    have hbi := hb i; have hbj := hb j; field_simp [hbi, hbj]; ring
  · rfl
  · simp only [symplecticAdjoint_nodes_apply, symplecticAdjoint_matrix_apply,
      symplecticAdjoint_weights_apply]
    rw [isNodeConsistent_iff.mp hc i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbi := hb i; have hbj := hb j; field_simp [hbi, hbj]; ring

/-- For a tableau with nonzero weights, `T.symplecticAdjoint = T` holds if and only if `T` is
both a symplectic tableau and node-consistent. -/
theorem symplecticAdjoint_eq_self_iff (T : ButcherTableau s)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) :
    T.symplecticAdjoint = T ↔ T.IsSymplecticTableau ∧ T.IsNodeConsistent := by
  constructor
  · intro h
    refine ⟨isSymplecticTableau_iff_forall.mpr fun i j ↦ ?_, fun i ↦ ?_⟩
    · have hmat : T.symplecticAdjoint.matrix i j = T.matrix i j := by rw [h]
      have hsym := T.weights_mul_symplecticAdjoint_add (hb i) j
      rw [hmat] at hsym; linarith
    · have hnode : T.symplecticAdjoint.nodes i = T.nodes i := by rw [h]
      rw [← hnode]
      exact (T.symplecticAdjoint_isNodeConsistent i).trans
        (Finset.sum_congr rfl fun j _ ↦ by rw [h])
  · rintro ⟨hsymp, hc⟩
    have hm := isSymplecticTableau_iff_forall.mp hsymp
    ext i j
    · rw [symplecticAdjoint_matrix_apply]
      have hbi := hb i; have hji := hm i j; field_simp [hbi]; linarith
    · rfl
    · rw [symplecticAdjoint_nodes_apply, isNodeConsistent_iff.mp hc i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbi := hb i; have hji := hm i j; field_simp [hbi]; linarith

/-- A Butcher tableau has equal adjoint nodes if `c_i = c̄_i` for every stage `i : Fin s`. -/
def HasEqualAdjointNodes (T : ButcherTableau s) : Prop :=
  ∀ i : Fin s, T.nodes i = T.symplecticAdjoint.nodes i

/-- Definitional equality unfolding `ButcherTableau.HasEqualAdjointNodes`. -/
lemma hasEqualAdjointNodes_def (T : ButcherTableau s) :
    T.HasEqualAdjointNodes = ∀ i : Fin s, T.nodes i = T.symplecticAdjoint.nodes i := rfl

@[simp, grind =] lemma hasEqualAdjointNodes_iff {T : ButcherTableau s} :
    T.HasEqualAdjointNodes ↔ ∀ i : Fin s, T.nodes i = T.symplecticAdjoint.nodes i := Iff.rfl

private lemma weights_mul_symplecticAdjoint_nodes_eq {T : ButcherTableau s} (h1 : T.IsOrderOne)
    {i : Fin s} (hbi : T.weights i ≠ 0) :
    T.weights i * T.symplecticAdjoint.nodes i =
      T.weights i - ∑ j : Fin s, T.weights j * T.matrix j i := by
  rw [symplecticAdjoint_nodes_apply, Finset.mul_sum]
  have hterm : ∀ j : Fin s,
      T.weights i * (T.weights j - T.weights j * T.matrix j i / T.weights i) =
        T.weights i * T.weights j - T.weights j * T.matrix j i := fun j ↦ by
    field_simp [hbi]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, isOrderOne_iff.mp h1, mul_one]

/-- Under classical order 1 and nonzero weights, `c̄_i = c_i` for all `i` is equivalent to the
column-sum identity `b_i - ∑_j b_j a_{ji} = b_i c_i` for all `i`. -/
theorem hasEqualAdjointNodes_iff_weights_sub_sum {T : ButcherTableau s} (h1 : T.IsOrderOne)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) :
    T.HasEqualAdjointNodes ↔
      ∀ i : Fin s, T.weights i - ∑ j : Fin s, T.weights j * T.matrix j i =
        T.weights i * T.nodes i := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · rw [← weights_mul_symplecticAdjoint_nodes_eq h1 (hb i), ← h i]
  · exact mul_left_cancel₀ (hb i) (by rw [weights_mul_symplecticAdjoint_nodes_eq h1 (hb i), h i])
end SymplecticAdjoint

/-! ### Hager OCP / SPRK Order Conditions -/

section OrderFourAndOCP
variable {s : ℕ}

/-- Hager OCP order 1: strictly positive quadrature weights (`∀ i, 0 < b_i`) and `IsOrderOne`. -/
def IsOCPOrderOne (T : ButcherTableau s) : Prop :=
  (∀ i : Fin s, 0 < T.weights i) ∧ T.IsOrderOne

/-- Definitional equality unfolding `ButcherTableau.IsOCPOrderOne`. -/
lemma isOCPOrderOne_def (T : ButcherTableau s) :
    T.IsOCPOrderOne = ((∀ i : Fin s, 0 < T.weights i) ∧ T.IsOrderOne) := rfl

@[simp, grind =] lemma isOCPOrderOne_iff {T : ButcherTableau s} :
    T.IsOCPOrderOne ↔ (∀ i : Fin s, 0 < T.weights i) ∧ T.IsOrderOne := Iff.rfl

/-- Hager OCP order 2: `IsOCPOrderOne` and classical `IsOrderTwo`. -/
def IsOCPOrderTwo (T : ButcherTableau s) : Prop := T.IsOCPOrderOne ∧ T.IsOrderTwo

/-- Definitional equality unfolding `ButcherTableau.IsOCPOrderTwo`. -/
lemma isOCPOrderTwo_def (T : ButcherTableau s) :
    T.IsOCPOrderTwo = (T.IsOCPOrderOne ∧ T.IsOrderTwo) := rfl

@[simp, grind =] lemma isOCPOrderTwo_iff {T : ButcherTableau s} :
    T.IsOCPOrderTwo ↔ T.IsOCPOrderOne ∧ T.IsOrderTwo := Iff.rfl

/-- OCP order 2 implies strictly positive weights. -/
theorem IsOCPOrderTwo.weights_pos {T : ButcherTableau s} (h : T.IsOCPOrderTwo) (i : Fin s) :
    0 < T.weights i := h.1.1 i

/-- OCP order 2 implies classical order 2. -/
theorem IsOCPOrderTwo.isOrderTwo {T : ButcherTableau s} (h : T.IsOCPOrderTwo) : T.IsOrderTwo := h.2

/-- For a node-consistent OCP-order-2 tableau, the adjoint quadrature moment `∑_i b_i c̄_i = 1 / 2`
holds automatically from symplecticity. -/
theorem IsOCPOrderTwo.sum_weights_mul_adjoint_nodes {T : ButcherTableau s}
    (h : T.IsOCPOrderTwo) (hc : T.IsNodeConsistent) :
    (∑ i : Fin s, T.weights i * T.symplecticAdjoint.nodes i) = 1 / 2 := by
  calc
    (∑ i : Fin s, T.weights i * T.symplecticAdjoint.nodes i)
        = ∑ i : Fin s, (T.weights i - ∑ j : Fin s, T.weights j * T.matrix j i) :=
          Finset.sum_congr rfl fun i _ ↦
            weights_mul_symplecticAdjoint_nodes_eq h.1.2 (h.weights_pos i).ne'
    _ = (∑ i : Fin s, T.weights i) -
          ∑ i : Fin s, ∑ j : Fin s, T.weights j * T.matrix j i := Finset.sum_sub_distrib _ _
    _ = 1 - ∑ j : Fin s, T.weights j * ∑ i : Fin s, T.matrix j i := by
          rw [isOrderOne_iff.mp h.1.2, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ = 1 - ∑ j : Fin s, T.weights j * T.nodes j := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← isNodeConsistent_iff.mp hc j]
    _ = 1 / 2 := by rw [h.2.2]; norm_num

/-- Mixed primal-adjoint moment identity: for any tableau with `IsOCPOrderTwo`,
`∑_i b_i c_i c̄_i = 1 / 2 - ∑_{i,j} b_i a_{ij} c_j`. -/
theorem sum_weights_mul_nodes_mul_adjoint_nodes_eq {T : ButcherTableau s}
    (h : T.IsOCPOrderTwo) :
    (∑ i : Fin s, T.weights i * T.nodes i * T.symplecticAdjoint.nodes i) =
      1 / 2 - ∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j := by
  have hterm : ∀ i : Fin s,
      T.weights i * T.nodes i * T.symplecticAdjoint.nodes i =
        T.weights i * T.nodes i -
          ∑ j : Fin s, T.weights j * T.matrix j i * T.nodes i := fun i ↦ by
    have hmul := weights_mul_symplecticAdjoint_nodes_eq h.1.2 (h.weights_pos i).ne'
    calc
      T.weights i * T.nodes i * T.symplecticAdjoint.nodes i
          = (T.weights i * T.symplecticAdjoint.nodes i) * T.nodes i := by ring
      _ = (T.weights i - ∑ j : Fin s, T.weights j * T.matrix j i) * T.nodes i := by rw [hmul]
      _ = T.weights i * T.nodes i -
            ∑ j : Fin s, T.weights j * T.matrix j i * T.nodes i := by
            rw [sub_mul, Finset.sum_mul]
  calc
    (∑ i : Fin s, T.weights i * T.nodes i * T.symplecticAdjoint.nodes i)
        = ∑ i : Fin s,
            (T.weights i * T.nodes i - ∑ j : Fin s, T.weights j * T.matrix j i * T.nodes i) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : Fin s, T.weights i * T.nodes i) -
          ∑ i : Fin s, ∑ j : Fin s, T.weights j * T.matrix j i * T.nodes i :=
          Finset.sum_sub_distrib _ _
    _ = 1 / 2 - ∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j := by
          rw [h.2.2, Finset.sum_comm]

/-- Hager OCP order 3: `IsOCPOrderTwo`, classical `IsOrderThree`, and the adjoint quadratic
quadrature condition `∑_i b_i c̄_i^2 = 1 / 3`. -/
def IsOCPOrderThree (T : ButcherTableau s) : Prop :=
  T.IsOCPOrderTwo ∧ T.IsOrderThree ∧
    (∑ i : Fin s, T.weights i * T.symplecticAdjoint.nodes i ^ 2) = 1 / 3

/-- Definitional equality unfolding `ButcherTableau.IsOCPOrderThree`. -/
lemma isOCPOrderThree_def (T : ButcherTableau s) :
    T.IsOCPOrderThree = (T.IsOCPOrderTwo ∧ T.IsOrderThree ∧
      (∑ i : Fin s, T.weights i * T.symplecticAdjoint.nodes i ^ 2) = 1 / 3) := rfl

@[simp, grind =] lemma isOCPOrderThree_iff {T : ButcherTableau s} :
    T.IsOCPOrderThree ↔ T.IsOCPOrderTwo ∧ T.IsOrderThree ∧
      (∑ i : Fin s, T.weights i * T.symplecticAdjoint.nodes i ^ 2) = 1 / 3 := Iff.rfl

/-- Under `IsOCPOrderTwo` and classical `IsOrderThree`, OCP order 3 holds if and only if
primal and adjoint nodes agree (`c_i = c̄_i` for all `i`). -/
theorem isOCPOrderThree_iff_hasEqualAdjointNodes {T : ButcherTableau s}
    (h2 : T.IsOCPOrderTwo) (h3 : T.IsOrderThree) :
    T.IsOCPOrderThree ↔ T.HasEqualAdjointNodes := by
  have hmix : (∑ i : Fin s, T.weights i * T.nodes i * T.symplecticAdjoint.nodes i) = 1 / 3 := by
    rw [sum_weights_mul_nodes_mul_adjoint_nodes_eq h2, h3.2.2]; norm_num
  have hsq_id :
      (∑ i : Fin s, T.weights i * (T.nodes i - T.symplecticAdjoint.nodes i) ^ 2) =
        (∑ i : Fin s, T.weights i * T.symplecticAdjoint.nodes i ^ 2) - 1 / 3 := by
    have hexp : ∀ i : Fin s,
        T.weights i * (T.nodes i - T.symplecticAdjoint.nodes i) ^ 2 =
          T.weights i * T.nodes i ^ 2 + T.weights i * T.symplecticAdjoint.nodes i ^ 2 -
            2 * (T.weights i * T.nodes i * T.symplecticAdjoint.nodes i) := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h3.2.1, hmix]
    ring
  constructor
  · intro h3ocp i
    have hsum0 :
        (∑ j : Fin s, T.weights j * (T.nodes j - T.symplecticAdjoint.nodes j) ^ 2) = 0 := by
      rw [hsq_id, h3ocp.2.2, sub_self]
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin s)),
        0 ≤ T.weights j * (T.nodes j - T.symplecticAdjoint.nodes j) ^ 2 := fun j _ ↦
      mul_nonneg (h2.weights_pos j).le (sq_nonneg _)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
    have hdiff0 := (mul_eq_zero.mp hi0).resolve_left (h2.weights_pos i).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
  · intro heq
    refine ⟨h2, h3, ?_⟩
    have hsum0 :
        (∑ i : Fin s, T.weights i * (T.nodes i - T.symplecticAdjoint.nodes i) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [heq i, sub_self, zero_pow two_ne_zero, mul_zero]
    linarith

/-- Hager OCP / SPRK order 4: `IsOCPOrderThree`, classical `IsOrderFour`, and the ten additional
partitioned order-4 tree conditions coupling `T` and `T.symplecticAdjoint`. -/
def IsOCPOrderFour (T : ButcherTableau s) : Prop :=
  let Ta := T.symplecticAdjoint
  T.IsOCPOrderThree ∧ T.IsOrderFour ∧
    (∑ i : Fin s, T.weights i * Ta.nodes i ^ 3) = 1 / 4 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * Ta.matrix i j * T.nodes j) = 1 / 8 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * Ta.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * Ta.nodes i * Ta.matrix i j * T.nodes j) = 1 / 8 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * Ta.nodes j ^ 2) = 1 / 12 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * Ta.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * Ta.matrix i j * Ta.nodes j ^ 2) = 1 / 12 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * Ta.matrix j k * T.nodes k) = 1 / 24 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * Ta.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * Ta.matrix i j * Ta.matrix j k * T.nodes k) = 1 / 24

/-- Definitional equality unfolding `ButcherTableau.IsOCPOrderFour`. -/
lemma isOCPOrderFour_def (T : ButcherTableau s) :
    T.IsOCPOrderFour = (let Ta := T.symplecticAdjoint; T.IsOCPOrderThree ∧ T.IsOrderFour ∧
      (∑ i : Fin s, T.weights i * Ta.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * Ta.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * Ta.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * Ta.nodes i * Ta.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * Ta.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * Ta.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * Ta.matrix i j * Ta.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * Ta.matrix j k * T.nodes k) = 1 / 24 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * Ta.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * Ta.matrix i j * Ta.matrix j k * T.nodes k) = 1 / 24) := rfl

@[simp, grind =] lemma isOCPOrderFour_iff {T : ButcherTableau s} :
    T.IsOCPOrderFour ↔ let Ta := T.symplecticAdjoint; T.IsOCPOrderThree ∧ T.IsOrderFour ∧
      (∑ i : Fin s, T.weights i * Ta.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * Ta.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * Ta.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * Ta.nodes i * Ta.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * Ta.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * Ta.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * Ta.matrix i j * Ta.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * Ta.matrix j k * T.nodes k) = 1 / 24 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * Ta.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * Ta.matrix i j * Ta.matrix j k * T.nodes k) = 1 / 24 := Iff.rfl

/-- Every symplectic, node-consistent Butcher tableau with strictly positive weights and classical
order 4 automatically satisfies OCP order 4 (since `T.symplecticAdjoint = T`). -/
theorem isOCPOrderFour_of_isSymplecticTableau {T : ButcherTableau s}
    (hsymp : T.IsSymplecticTableau) (hc : T.IsNodeConsistent)
    (hb : ∀ i : Fin s, 0 < T.weights i) (h4 : T.IsOrderFour) :
    T.IsOCPOrderFour := by
  have hadj : T.symplecticAdjoint = T :=
    (T.symplecticAdjoint_eq_self_iff fun i ↦ (hb i).ne').mpr ⟨hsymp, hc⟩
  rcases h4 with ⟨h3, hc3, hcac, hac2, haac⟩
  have h2ocp : T.IsOCPOrderTwo := ⟨⟨hb, h3.isOrderOne⟩, h3.isOrderTwo⟩
  have h3ocp : T.IsOCPOrderThree := ⟨h2ocp, h3, by rw [hadj]; exact h3.2.1⟩
  refine ⟨h3ocp, ⟨h3, hc3, hcac, hac2, haac⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [hadj]
  · exact hc3
  · exact hcac
  · exact hcac
  · exact hcac
  · exact hac2
  · exact hac2
  · exact hac2
  · exact haac
  · exact haac
  · exact haac
end OrderFourAndOCP

end ButcherTableau
