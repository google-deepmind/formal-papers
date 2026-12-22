module

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

/-!
# Implicit Midpoint Method with Explicit Corrector Iterations

Formalization of the $n$-stage implicit midpoint method augmented by $n - 1$ explicit fixed-point
corrector steps (`correctedMidpoint n`): its Butcher tableau structure, node consistency,
diagonal implicitness, classical order $2$, simplifying assumptions $B(2)$ and $C(1)$ (and
failure of order $3$, $B(3)$, and $C(2)$), equivalence with explicit fixed-point corrector
iterations (`correctedMidpointIter`, `correctedMidpointStep`), linear-system contraction
convergence versus spectral-radius divergence (including complex conjugate eigenvalues of real
matrices), and arbitrary-step $A$-stability with explicit lower-triangular stability-pencil
inversion, non-$L$-stability, and failure of algebraic stability for $n \ge 2$.

## Main declarations

- `ButcherTableau.correctedMidpoint`, `ButcherTableau.correctedMidpoint_def`,
  `ButcherTableau.correctedMidpoint_matrix_apply`,
  `ButcherTableau.correctedMidpoint_weights_apply`,
  `ButcherTableau.correctedMidpoint_nodes_apply`,
  `ButcherTableau.correctedMidpoint_rowSumNorm`,
  `ButcherTableau.correctedMidpoint_weightNorm`,
  `ButcherTableau.correctedMidpoint_one_eq_implicitMidpointTableau`:
  the $n$-stage corrected implicit midpoint Butcher tableau, entry/norm API, and identification
  with `implicitMidpointTableau` at $n = 1$.
- `ButcherTableau.correctedMidpoint_isNodeConsistent`,
  `ButcherTableau.correctedMidpoint_isDiagonallyImplicit`,
  `ButcherTableau.not_correctedMidpoint_isExplicit`,
  `ButcherTableau.correctedMidpoint_isOrderOne`,
  `ButcherTableau.correctedMidpoint_isOrderTwo`,
  `ButcherTableau.not_correctedMidpoint_isOrderThree`,
  `ButcherTableau.correctedMidpoint_hasQuadratureOrder_two`,
  `ButcherTableau.not_correctedMidpoint_hasQuadratureOrder_three`,
  `ButcherTableau.correctedMidpoint_hasStageOrder_one`,
  `ButcherTableau.not_correctedMidpoint_hasStageOrder_two`:
  structural properties, classical order conditions, and Butcher simplifying assumptions.
- `ButcherTableau.correctedMidpointIter`, `ButcherTableau.correctedMidpointStep`,
  `ButcherTableau.isStageSolution_correctedMidpoint_of_step1`,
  `ButcherTableau.isStageSolution_correctedMidpoint_iff`,
  `ButcherTableau.stageOut_correctedMidpointIter_eq`,
  `ButcherTableau.rkStep_correctedMidpoint_eq`:
  stepwise explicit-corrector fixed-point iteration, stage-equation equivalence, and readout
  agreement.
- `ButcherTableau.norm_correctedMidpointIter_linear_sub_le`,
  `ButcherTableau.tendsto_correctedMidpointIter_linear`,
  `ButcherTableau.tendsto_correctedMidpointStep_linear`,
  `ButcherTableau.existsUnique_correctedMidpoint_linear_fixedPt`,
  `ButcherTableau.tendsto_correctedMidpointIter_matrix`,
  `ButcherTableau.diverges_correctedMidpointIter_of_real_eig`,
  `ButcherTableau.diverges_correctedMidpointIter_of_complex_eig`:
  Banach-space and matrix contraction convergence when $\|(\tau / 2) K\| < 1$, and divergence
  under real or complex eigenvalues with modulus strictly exceeding $1$.
- `ButcherTableau.det_correctedMidpoint_stabilityPencil`,
  `ButcherTableau.correctedMidpointStabilityPencilInv`,
  `ButcherTableau.correctedMidpoint_stabilityPencil_mul_inv`,
  `ButcherTableau.correctedMidpoint_inv_mul_stabilityPencil`,
  `ButcherTableau.correctedMidpoint_inv_coeff_eq`,
  `ButcherTableau.correctedMidpoint_veceq_stab_scalar`,
  `ButcherTableau.correctedMidpoint_stabilityPencil_inv_mulVec_one`,
  `ButcherTableau.correctedMidpoint_stabilityFunction`,
  `ButcherTableau.correctedMidpoint_isAStable`,
  `ButcherTableau.not_correctedMidpoint_isLStable`,
  `ButcherTableau.not_correctedMidpoint_isAlgebraicallyStable`,
  `ButcherTableau.not_correctedMidpoint_isSymplecticTableau`:
  arbitrary-step stability-pencil inversion, invariant $(1, 1)$-Padé stability function
  $(z + 2) / (2 - z)$, $A$-stability for all $n \ge 1$, non-$L$-stability, and non-algebraic
  stability for $n \ge 2$, together with $n = 1, 2, 3$, pole $z = 2$, and stability-separation
  witnesses.

## References

* Ivo Dravins, Marcel Koch, Victoria Griehl, Katharina Kormann, *Performance evaluation of
  mixed-precision Runge-Kutta methods for the solution of partial differential equations*,
  arXiv:2412.16638 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology Matrix

namespace ButcherTableau

/-! ### Corrected Midpoint Butcher Tableau, Structure, and Order Conditions -/

section CorrectedTableau

/-- The `n`-stage corrected implicit midpoint Butcher tableau `(A, b, c)`: stage `0` uses the
implicit midpoint entry `a_{0,0} = 1 / 2`, each corrector stage `i = j + 1` uses
`a_{j+1,j} = 1 / 2`, the final weight is `b_{n-1} = 1` (all others `0`), and every node is
`c_i = 1 / 2`. -/
noncomputable def correctedMidpoint (n : ℕ) : ButcherTableau n where
  matrix := Matrix.of fun i j ↦
    if (i.val = 0 ∧ j.val = 0) ∨ i.val = j.val + 1 then (1 / 2 : ℝ) else 0
  weights := fun i ↦ if i.val + 1 = n then 1 else 0
  nodes := fun _ ↦ 1 / 2

/-- Definitional unfolding of `correctedMidpoint`. -/
lemma correctedMidpoint_def (n : ℕ) :
    correctedMidpoint n =
      ⟨Matrix.of fun i j ↦
          if (i.val = 0 ∧ j.val = 0) ∨ i.val = j.val + 1 then (1 / 2 : ℝ) else 0,
        fun i ↦ if i.val + 1 = n then 1 else 0,
        fun _ ↦ 1 / 2⟩ := rfl

/-- Entrywise evaluation of `(correctedMidpoint n).matrix`. -/
@[simp, grind =] lemma correctedMidpoint_matrix_apply (n : ℕ) (i j : Fin n) :
    (correctedMidpoint n).matrix i j =
      if (i.val = 0 ∧ j.val = 0) ∨ i.val = j.val + 1 then (1 / 2 : ℝ) else 0 := rfl

/-- Componentwise evaluation of `(correctedMidpoint n).weights`. -/
@[simp, grind =] lemma correctedMidpoint_weights_apply (n : ℕ) (i : Fin n) :
    (correctedMidpoint n).weights i = if i.val + 1 = n then 1 else 0 := rfl

/-- Componentwise evaluation of `(correctedMidpoint n).nodes`. -/
@[simp, grind =] lemma correctedMidpoint_nodes_apply (n : ℕ) (i : Fin n) :
    (correctedMidpoint n).nodes i = 1 / 2 := rfl

/-- The `1`-stage corrected midpoint tableau coincides with `implicitMidpointTableau`. -/
theorem correctedMidpoint_one_eq_implicitMidpointTableau :
    correctedMidpoint 1 = implicitMidpointTableau := by
  ext i j
  · fin_cases i; fin_cases j; simp
  · fin_cases i; simp
  · fin_cases i; simp

private lemma correctedMidpoint_row_sum_eq_half {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, (correctedMidpoint n).matrix i j) = 1 / 2 := by
  rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
  · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
    rw [Finset.sum_eq_single ⟨0, i.pos⟩]
    · simp [hi0]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hi0, hj0]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · let j₀ : Fin n := ⟨i.val - 1, by omega⟩
    have hj₀_val : j₀.val = i.val - 1 := rfl
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀_val, Nat.sub_add_cancel hi_pos]
    · intro j _ hj
      have hj_ne : i.val ≠ j.val + 1 := fun h ↦ hj (Fin.ext (by omega))
      simp [hi_pos.ne', hj_ne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma correctedMidpoint_row_abs_sum_eq_half {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, ‖(correctedMidpoint n).matrix i j‖₊) = (1 / 2 : NNReal) := by
  have hreal : ((∑ j : Fin n, ‖(correctedMidpoint n).matrix i j‖₊ : NNReal) : ℝ) = 1 / 2 := by
    rw [NNReal.coe_sum]
    have hnonneg : ∀ j : Fin n, 0 ≤ (correctedMidpoint n).matrix i j := fun j ↦ by
      rw [correctedMidpoint_matrix_apply]
      split_ifs <;> norm_num
    have heq : (∑ j : Fin n, (‖(correctedMidpoint n).matrix i j‖₊ : ℝ)) =
        ∑ j : Fin n, (correctedMidpoint n).matrix i j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (hnonneg j)]
    rw [heq, correctedMidpoint_row_sum_eq_half]
  exact NNReal.coe_injective (by simpa using hreal)

/-- For every `n ≥ 1`, the row-sum matrix norm of `correctedMidpoint n` equals `1 / 2`. -/
@[simp, grind =] theorem correctedMidpoint_rowSumNorm (n : ℕ) [NeZero n] :
    (correctedMidpoint n).rowSumNorm = 1 / 2 := by
  rw [rowSumNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin n, ‖(correctedMidpoint n).matrix i j‖₊) =
      (1 / 2 : NNReal) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ (correctedMidpoint_row_abs_sum_eq_half i).le) ?_
    have h0 : (∑ j : Fin n, ‖(correctedMidpoint n).matrix 0 j‖₊) = (1 / 2 : NNReal) :=
      correctedMidpoint_row_abs_sum_eq_half 0
    exact h0 ▸ Finset.le_sup
      (f := fun i : Fin n ↦ ∑ j : Fin n, ‖(correctedMidpoint n).matrix i j‖₊)
      (Finset.mem_univ (0 : Fin n))
  rw [hsup]
  norm_num

private lemma correctedMidpoint_sum_weights_eq_one {n : ℕ} [NeZero n] :
    (∑ i : Fin n, (correctedMidpoint n).weights i) = 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hlast : last.val + 1 = n := Nat.sub_add_cancel hn
  rw [Finset.sum_eq_single last]
  · simp [hlast]
  · intro i _ hi
    have hi_ne : i.val + 1 ≠ n := fun h ↦ hi (Fin.ext (by dsimp [last]; omega))
    simp [hi_ne]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- For every `n ≥ 1`, the `ℓ¹` weight norm of `correctedMidpoint n` equals `1`. -/
@[simp, grind =] theorem correctedMidpoint_weightNorm (n : ℕ) [NeZero n] :
    (correctedMidpoint n).weightNorm = 1 := by
  rw [weightNorm_def]
  have hnonneg : ∀ i : Fin n, 0 ≤ (correctedMidpoint n).weights i := fun i ↦ by
    rw [correctedMidpoint_weights_apply]
    split_ifs <;> norm_num
  calc
    (∑ i : Fin n, |(correctedMidpoint n).weights i|)
        = ∑ i : Fin n, (correctedMidpoint n).weights i :=
          Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hnonneg i)
    _ = 1 := correctedMidpoint_sum_weights_eq_one

/-- For every `n : ℕ`, `correctedMidpoint n` is node-consistent. -/
theorem correctedMidpoint_isNodeConsistent (n : ℕ) :
    (correctedMidpoint n).IsNodeConsistent := by
  rw [isNodeConsistent_iff]
  intro i
  rw [correctedMidpoint_nodes_apply, correctedMidpoint_row_sum_eq_half]

/-- For every `n : ℕ`, `correctedMidpoint n` is diagonally implicit. -/
theorem correctedMidpoint_isDiagonallyImplicit (n : ℕ) :
    (correctedMidpoint n).IsDiagonallyImplicit := by
  rw [isDiagonallyImplicit_iff]
  intro i j hij
  have hij_nat : i.val < j.val := Fin.lt_def.mp hij
  have hcond : ¬ ((i.val = 0 ∧ j.val = 0) ∨ i.val = j.val + 1) := by omega
  simp [hcond]

/-- For every `n ≥ 1`, `correctedMidpoint n` is not explicit (`a_{0,0} = 1 / 2 ≠ 0`). -/
theorem not_correctedMidpoint_isExplicit (n : ℕ) [NeZero n] :
    ¬ (correctedMidpoint n).IsExplicit := fun hexp ↦ by
  have h00 := hexp 0 0 le_rfl
  norm_num at h00

/-- For every `n ≥ 1`, `correctedMidpoint n` satisfies the order-1 Butcher condition. -/
theorem correctedMidpoint_isOrderOne (n : ℕ) [NeZero n] :
    (correctedMidpoint n).IsOrderOne := by
  rw [isOrderOne_iff]
  exact correctedMidpoint_sum_weights_eq_one

/-- For every `n ≥ 1`, `correctedMidpoint n` satisfies the order-2 Butcher conditions. -/
theorem correctedMidpoint_isOrderTwo (n : ℕ) [NeZero n] :
    (correctedMidpoint n).IsOrderTwo := by
  refine ⟨correctedMidpoint_isOrderOne n, ?_⟩
  simp only [correctedMidpoint_nodes_apply, ← Finset.sum_mul,
    correctedMidpoint_sum_weights_eq_one, one_mul]

/-- For every `n : ℕ`, `correctedMidpoint n` violates the order-3 Butcher conditions. -/
theorem not_correctedMidpoint_isOrderThree (n : ℕ) :
    ¬ (correctedMidpoint n).IsOrderThree := by
  intro h3
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 := h3.isOrderOne
    rw [isOrderOne_iff] at h1
    simp at h1
  · have : NeZero n := ⟨hn.ne'⟩
    have hsq := h3.2.1
    simp only [correctedMidpoint_nodes_apply, ← Finset.sum_mul,
      correctedMidpoint_sum_weights_eq_one, one_mul] at hsq
    norm_num at hsq

/-- For every `n ≥ 1`, `correctedMidpoint n` satisfies quadrature order `B(2)`. -/
theorem correctedMidpoint_hasQuadratureOrder_two (n : ℕ) [NeZero n] :
    (correctedMidpoint n).HasQuadratureOrder 2 := by
  intro k hk1 hk2
  interval_cases k
  · simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_one, inv_one]
    exact correctedMidpoint_sum_weights_eq_one
  · simp only [Nat.reduceSub, pow_one, correctedMidpoint_nodes_apply, ← Finset.sum_mul,
      correctedMidpoint_sum_weights_eq_one, one_mul]
    norm_num

/-- For every `n : ℕ`, `correctedMidpoint n` violates quadrature order `B(3)`. -/
theorem not_correctedMidpoint_hasQuadratureOrder_three (n : ℕ) :
    ¬ (correctedMidpoint n).HasQuadratureOrder 3 := fun hB3 ↦ by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 := hB3 1 le_rfl (by omega)
    simp at h1
  · have : NeZero n := ⟨hn.ne'⟩
    have h3 := hB3 3 (by omega) le_rfl
    simp only [show 3 - 1 = 2 by rfl, correctedMidpoint_nodes_apply, ← Finset.sum_mul,
      correctedMidpoint_sum_weights_eq_one, one_mul] at h3
    norm_num at h3

/-- For every `n : ℕ`, `correctedMidpoint n` satisfies stage order `C(1)`. -/
theorem correctedMidpoint_hasStageOrder_one (n : ℕ) :
    (correctedMidpoint n).HasStageOrder 1 := by
  intro i k hk1 hk_le
  have hk : k = 1 := by omega
  subst hk
  simp only [Nat.sub_self, pow_zero, mul_one, pow_one, Nat.cast_one, div_one,
    correctedMidpoint_nodes_apply]
  exact correctedMidpoint_row_sum_eq_half i

/-- For every `n ≥ 1`, `correctedMidpoint n` violates stage order `C(2)`. -/
theorem not_correctedMidpoint_hasStageOrder_two (n : ℕ) [NeZero n] :
    ¬ (correctedMidpoint n).HasStageOrder 2 := fun hC2 ↦ by
  have h2 := hC2 0 2 (by omega) le_rfl
  simp only [show 2 - 1 = 1 by rfl, pow_one, correctedMidpoint_nodes_apply, ← Finset.sum_mul,
    correctedMidpoint_row_sum_eq_half] at h2
  norm_num at h2

end CorrectedTableau

/-! ### Stepwise Explicit-Corrector Fixed-Point Iteration and Linear Systems -/

section StepwiseIteration

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Explicit fixed-point corrector iteration `y_{[0]} = y₀`,
`y_{[k+1]} = u₀ + (τ / 2) • f y_{[k]}` associated with the corrected midpoint method. -/
noncomputable def correctedMidpointIter (f : E → E) (τ : ℝ) (u₀ y₀ : E) : ℕ → E
  | 0 => y₀
  | k + 1 => u₀ + (τ / 2) • f (correctedMidpointIter f τ u₀ y₀ k)

/-- Definitional unfolding of `correctedMidpointIter` as `Function.iterate`. -/
lemma correctedMidpointIter_def (f : E → E) (τ : ℝ) (u₀ y₀ : E) :
    correctedMidpointIter f τ u₀ y₀ =
      fun k ↦ (fun y ↦ u₀ + (τ / 2) • f y)^[k] y₀ := by
  ext k
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [correctedMidpointIter, ih, Function.iterate_succ_apply']

/-- Base iterate `k = 0` of `correctedMidpointIter` equals the initial stage `y₀`. -/
@[simp, grind =] lemma correctedMidpointIter_zero (f : E → E) (τ : ℝ) (u₀ y₀ : E) :
    correctedMidpointIter f τ u₀ y₀ 0 = y₀ := rfl

/-- Recursive step `k + 1` of `correctedMidpointIter`. -/
@[simp, grind =] lemma correctedMidpointIter_succ (f : E → E) (τ : ℝ) (u₀ y₀ : E) (k : ℕ) :
    correctedMidpointIter f τ u₀ y₀ (k + 1) =
      u₀ + (τ / 2) • f (correctedMidpointIter f τ u₀ y₀ k) := rfl

/-- The `n`-stage corrected midpoint one-step readout
`u₀ + τ • f (correctedMidpointIter f τ u₀ y₀ (n - 1))`. -/
noncomputable def correctedMidpointStep (n : ℕ) (f : E → E) (τ : ℝ) (u₀ y₀ : E) : E :=
  u₀ + τ • f (correctedMidpointIter f τ u₀ y₀ (n - 1))

/-- Definitional unfolding of `correctedMidpointStep`. -/
lemma correctedMidpointStep_def (n : ℕ) (f : E → E) (τ : ℝ) :
    correctedMidpointStep n f τ =
      fun u₀ y₀ ↦ u₀ + τ • f (correctedMidpointIter f τ u₀ y₀ (n - 1)) := rfl

/-- Evaluation formula for `correctedMidpointStep`. -/
@[simp, grind =] lemma correctedMidpointStep_apply (n : ℕ) (f : E → E) (τ : ℝ) (u₀ y₀ : E) :
    correctedMidpointStep n f τ u₀ y₀ =
      u₀ + τ • f (correctedMidpointIter f τ u₀ y₀ (n - 1)) := rfl

/-- If `y₀` solves the implicit midpoint equation `y₀ = u₀ + (τ / 2) • f y₀`, then every iterate
`correctedMidpointIter f τ u₀ y₀ k` remains equal to `y₀`. -/
theorem correctedMidpointIter_eq_self_of_fixedPt {f : E → E} {τ : ℝ} {u₀ y₀ : E}
    (hy₀ : y₀ = u₀ + (τ / 2) • f y₀) (k : ℕ) :
    correctedMidpointIter f τ u₀ y₀ k = y₀ := by
  induction k with
  | zero => rfl
  | succ m ih => rw [correctedMidpointIter_succ, ih, ← hy₀]

/-- For every `n ≥ 1`, evaluating `(correctedMidpoint n).stageOut` on the corrector iterates
`i ↦ correctedMidpointIter f τ u₀ y₀ i.1` coincides unconditionally with
`correctedMidpointStep n f τ u₀ y₀`. -/
theorem stageOut_correctedMidpointIter_eq (n : ℕ) [NeZero n] (f : E → E) (τ : ℝ) (u₀ y₀ : E) :
    (correctedMidpoint n).stageOut f τ u₀
        (fun i : Fin n ↦ correctedMidpointIter f τ u₀ y₀ i.val) =
      correctedMidpointStep n f τ u₀ y₀ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hlast_add : last.val + 1 = n := Nat.sub_add_cancel hn
  have hlast_val : last.val = n - 1 := rfl
  rw [stageOut_apply, correctedMidpointStep_apply]
  congr 1
  rw [Finset.sum_eq_single last]
  · have hlast_eq : (correctedMidpoint n).weights last = 1 := by
      rw [correctedMidpoint_weights_apply, ite_eq_left hlast_add]
    rw [hlast_eq, hlast_val, one_smul]
  · intro i _ hi
    have hi_ne : i.val + 1 ≠ n := fun h ↦ hi (Fin.ext (by dsimp [last]; omega))
    rw [correctedMidpoint_weights_apply, ite_eq_right hi_ne, zero_smul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- If `y₀` solves Step 1 (`y₀ = u₀ + (τ / 2) • f y₀`), then for every `n ≥ 1` the corrector
iterate tuple `i ↦ correctedMidpointIter f τ u₀ y₀ i.1` is a Runge–Kutta stage solution of
`correctedMidpoint n`. -/
theorem isStageSolution_correctedMidpoint_of_step1 (n : ℕ) [NeZero n] {f : E → E} {τ : ℝ}
    {u₀ y₀ : E} (hy₀ : y₀ = u₀ + (τ / 2) • f y₀) :
    (correctedMidpoint n).IsStageSolution f τ u₀
      (fun i : Fin n ↦ correctedMidpointIter f τ u₀ y₀ i.val) := by
  rw [isStageSolution_iff_forall]
  intro i
  rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
  · rw [Finset.sum_eq_single ⟨0, i.pos⟩]
    · simp only [correctedMidpoint_matrix_apply, hi0, and_self, true_or, ↓reduceIte,
        correctedMidpointIter_zero, smul_smul]
      rw [show τ * (1 / 2 : ℝ) = τ / 2 by ring, ← hy₀]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hi0, hj0]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · let prev : Fin n := ⟨i.val - 1, by omega⟩
    have hprev_val : prev.val = i.val - 1 := rfl
    rw [Finset.sum_eq_single prev]
    · simp only [correctedMidpoint_matrix_apply, hprev_val, Nat.sub_add_cancel hi_pos, or_true,
        ↓reduceIte, smul_smul]
      rw [show τ * (1 / 2 : ℝ) = τ / 2 by ring, ← correctedMidpointIter_succ,
        Nat.sub_add_cancel hi_pos]
    · intro j _ hj
      have hj_ne : i.val ≠ j.val + 1 := fun h ↦ hj (Fin.ext (by dsimp [prev]; omega))
      simp [hi_pos.ne', hj_ne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Full characterization of stage solutions of `correctedMidpoint n` for `n ≥ 1`: a stage tuple
`Y` solves `(correctedMidpoint n).IsStageSolution f τ u₀ Y` if and only if `Y 0` solves the
implicit midpoint equation and every stage `i` equals `correctedMidpointIter f τ u₀ (Y 0) i.1`. -/
theorem isStageSolution_correctedMidpoint_iff (n : ℕ) [NeZero n] (f : E → E) (τ : ℝ) (u₀ : E)
    (Y : Fin n → E) :
    (correctedMidpoint n).IsStageSolution f τ u₀ Y ↔
      Y 0 = u₀ + (τ / 2) • f (Y 0) ∧
        ∀ i : Fin n, Y i = correctedMidpointIter f τ u₀ (Y 0) i.val := by
  refine ⟨fun hY ↦ ?_, fun ⟨h0, hall⟩ ↦ ?_⟩
  · have hcomp := isStageSolution_iff_forall.mp hY
    have h0_eq : Y 0 = u₀ + (τ / 2) • f (Y 0) := by
      have h0_raw := hcomp 0
      rw [Finset.sum_eq_single 0] at h0_raw
      · simp only [correctedMidpoint_matrix_apply, Fin.val_zero, and_self, true_or, ↓reduceIte,
          smul_smul] at h0_raw
        rw [show τ * (1 / 2 : ℝ) = τ / 2 by ring] at h0_raw
        exact h0_raw.symm
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj0]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    refine ⟨h0_eq, fun i ↦ ?_⟩
    suffices hrec : ∀ k : ℕ, ∀ m : Fin n, m.val = k →
        Y m = correctedMidpointIter f τ u₀ (Y 0) m.val from hrec i.val i rfl
    intro k
    induction k with
    | zero =>
      intro m hm
      have hm0 : m = 0 := Fin.ext hm
      subst hm0
      simp
    | succ r ih =>
      intro m hm
      let prev : Fin n := ⟨r, by omega⟩
      have hprev_val : prev.val = r := rfl
      have hm_raw := hcomp m
      rw [Finset.sum_eq_single prev] at hm_raw
      · simp only [correctedMidpoint_matrix_apply, hprev_val, hm, or_true, ↓reduceIte,
          smul_smul] at hm_raw
        rw [show τ * (1 / 2 : ℝ) = τ / 2 by ring, ih prev rfl] at hm_raw
        rw [hm, correctedMidpointIter_succ, ← hm_raw]
      · intro j _ hj
        have hjr : j.val ≠ r := fun h ↦ hj (Fin.ext h)
        have hcond : ¬ ((m.val = 0 ∧ j.val = 0) ∨ m.val = j.val + 1) := by omega
        rw [correctedMidpoint_matrix_apply, ite_eq_right hcond, zero_smul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · have hY_eq : Y = fun i : Fin n ↦ correctedMidpointIter f τ u₀ (Y 0) i.val := funext hall
    rw [hY_eq]
    exact isStageSolution_correctedMidpoint_of_step1 n h0

end StepwiseIteration

section StepwiseBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Under the contraction step-size bound `|τ| * (1 / 2) * L ≤ θ < 1` for an `L`-Lipschitz
vector field `f` on a Banach space `E`, the Runge–Kutta step `(correctedMidpoint n).rkStep` agrees
with `correctedMidpointStep n f τ u₀ (y_star)` initialized at the unique implicit midpoint stage
fixed point. -/
theorem rkStep_correctedMidpoint_eq (n : ℕ) [NeZero n] {f : E → E} {L θ τ : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hτ : |τ| * (correctedMidpoint n).rowSumNorm * L ≤ θ) (u₀ : E) :
    let y_star := (correctedMidpoint n).stages hf hL hθ hτ u₀ 0
    y_star = u₀ + (τ / 2) • f y_star ∧
      (correctedMidpoint n).rkStep hf hL hθ hτ u₀ =
        correctedMidpointStep n f τ u₀ y_star := by
  intro y_star
  have hsol := (correctedMidpoint n).isStageSolution_stages hf hL hθ hτ u₀
  obtain ⟨h0, hall⟩ := (isStageSolution_correctedMidpoint_iff n f τ u₀ _).mp hsol
  refine ⟨h0, ?_⟩
  change (correctedMidpoint n).stageOut f τ u₀ ((correctedMidpoint n).stages hf hL hθ hτ u₀) =
    correctedMidpointStep n f τ u₀ y_star
  rw [show (correctedMidpoint n).stages hf hL hθ hτ u₀ =
    fun i : Fin n ↦ correctedMidpointIter f τ u₀ y_star i.val from funext hall]
  exact stageOut_correctedMidpointIter_eq n f τ u₀ y_star

end StepwiseBanach

/-! ### Linear ODE Contraction Convergence and Spectral-Radius Divergence -/

section LinearODESystems

section LinearBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Geometric contraction error bound for linear autonomous ODEs `y' = K y`: whenever
`y_star = u₀ + (τ / 2) • K y_star`, every corrector iterate satisfies
`‖correctedMidpointIter (fun y ↦ K y) τ u₀ y₀ k - y_star‖ ≤ ‖(τ / 2) • K‖ ^ k * ‖y₀ - y_star‖`.
-/
theorem norm_correctedMidpointIter_linear_sub_le (K : E →L[ℝ] E) (τ : ℝ) (u₀ y₀ y_star : E)
    (hy_star : y_star = u₀ + (τ / 2) • K y_star) (k : ℕ) :
    ‖correctedMidpointIter (fun y ↦ K y) τ u₀ y₀ k - y_star‖ ≤
      ‖(τ / 2) • K‖ ^ k * ‖y₀ - y_star‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hdiff : correctedMidpointIter (fun y ↦ K y) τ u₀ y₀ (m + 1) - y_star =
        ((τ / 2) • K) (correctedMidpointIter (fun y ↦ K y) τ u₀ y₀ m - y_star) := by
      rw [correctedMidpointIter_succ]
      conv_lhs => arg 2; rw [hy_star]
      rw [FunLike.coe_smul, Pi.smul_apply, map_sub, smul_sub]
      abel
    calc
      ‖correctedMidpointIter (fun y ↦ K y) τ u₀ y₀ (m + 1) - y_star‖
          = ‖((τ / 2) • K) (correctedMidpointIter (fun y ↦ K y) τ u₀ y₀ m - y_star)‖ := by
            rw [hdiff]
      _ ≤ ‖(τ / 2) • K‖ * ‖correctedMidpointIter (fun y ↦ K y) τ u₀ y₀ m - y_star‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(τ / 2) • K‖ * (‖(τ / 2) • K‖ ^ m * ‖y₀ - y_star‖) :=
            mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖(τ / 2) • K‖ ^ (m + 1) * ‖y₀ - y_star‖ := by rw [pow_succ', mul_assoc]

/-- Contraction convergence of `correctedMidpointIter` on linear ODEs `y' = K y` when
`‖(τ / 2) • K‖ < 1`. -/
theorem tendsto_correctedMidpointIter_linear (K : E →L[ℝ] E) (τ : ℝ) (u₀ y₀ y_star : E)
    (hlt : ‖(τ / 2) • K‖ < 1) (hy_star : y_star = u₀ + (τ / 2) • K y_star) :
    Filter.Tendsto (correctedMidpointIter (fun y ↦ K y) τ u₀ y₀) Filter.atTop (𝓝 y_star) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _)
    (norm_correctedMidpointIter_linear_sub_le K τ u₀ y₀ y_star hy_star) ?_
  have hpow : Filter.Tendsto (fun k : ℕ ↦ ‖(τ / 2) • K‖ ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt
  simpa using hpow.mul_const ‖y₀ - y_star‖

/-- Convergence of the `n`-stage linear corrected midpoint step `correctedMidpointStep n` to the
exact implicit midpoint step `u₀ + τ • K y_star` as `n → ∞` when `‖(τ / 2) • K‖ < 1`. -/
theorem tendsto_correctedMidpointStep_linear (K : E →L[ℝ] E) (τ : ℝ) (u₀ y₀ y_star : E)
    (hlt : ‖(τ / 2) • K‖ < 1) (hy_star : y_star = u₀ + (τ / 2) • K y_star) :
    Filter.Tendsto (fun n : ℕ ↦ correctedMidpointStep n (fun y ↦ K y) τ u₀ y₀) Filter.atTop
      (𝓝 (u₀ + τ • K y_star)) := by
  have hsub : Filter.Tendsto (fun n : ℕ ↦ n - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
  have hiter := (tendsto_correctedMidpointIter_linear K τ u₀ y₀ y_star hlt hy_star).comp hsub
  have hcont : Continuous fun y : E ↦ u₀ + τ • K y :=
    continuous_const.add (continuous_const.smul K.continuous)
  simpa [Function.comp_def, correctedMidpointStep_apply] using hcont.continuousAt.tendsto.comp hiter

/-- On a real Banach space `E`, if `‖(τ / 2) • K‖ < 1`, then the implicit midpoint stage equation
`y_star = u₀ + (τ / 2) • K y_star` has a unique solution `y_star`, to which
`correctedMidpointIter (fun y ↦ K y) τ u₀ y₀` converges for every initial guess `y₀ : E`. -/
theorem existsUnique_correctedMidpoint_linear_fixedPt [CompleteSpace E] (K : E →L[ℝ] E)
    (τ : ℝ) (u₀ : E) (hlt : ‖(τ / 2) • K‖ < 1) :
    ∃! y_star : E, y_star = u₀ + (τ / 2) • K y_star ∧
      ∀ y₀ : E,
        Filter.Tendsto (correctedMidpointIter (fun y ↦ K y) τ u₀ y₀) Filter.atTop (𝓝 y_star) := by
  let G : E → E := fun y ↦ u₀ + (τ / 2) • K y
  let θ : NNReal := ⟨‖(τ / 2) • K‖, norm_nonneg _⟩
  have hG : ContractingWith θ G := by
    refine ⟨by exact_mod_cast hlt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    change dist (u₀ + (τ / 2) • K u) (u₀ + (τ / 2) • K v) ≤ ‖(τ / 2) • K‖ * dist u v
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : (u₀ + (τ / 2) • K u) - (u₀ + (τ / 2) • K v) = ((τ / 2) • K) (u - v) := by
      rw [FunLike.coe_smul, Pi.smul_apply, map_sub, smul_sub]
      abel
    rw [hdiff]
    exact ContinuousLinearMap.le_opNorm _ _
  let y_star := hG.fixedPoint G
  have hfix : y_star = u₀ + (τ / 2) • K y_star := hG.fixedPoint_isFixedPt.symm
  refine ⟨y_star, ⟨hfix, fun y₀ ↦ tendsto_correctedMidpointIter_linear K τ u₀ y₀ y_star hlt hfix⟩,
    ?_⟩
  intro y ⟨hy_fix, _⟩
  exact hG.fixedPoint_unique hy_fix.symm

/-- Spectral-radius divergence for a real eigenvector: if `v ≠ 0` satisfies `(τ / 2) • K v = μ • v`
with `1 < |μ|` and `y_star = u₀ + (τ / 2) • K y_star`, then setting `y₀ = y_star + v` produces
unbounded corrector iterates `∀ R : ℝ, ∃ k : ℕ, R < ‖iter k - y_star‖`. -/
theorem diverges_correctedMidpointIter_of_real_eig (K : E →L[ℝ] E) (τ : ℝ) (u₀ y_star v : E)
    (hv : v ≠ 0) {μ : ℝ} (hμ : 1 < |μ|) (heig : (τ / 2) • K v = μ • v)
    (hy_star : y_star = u₀ + (τ / 2) • K y_star) :
    ∀ R : ℝ, ∃ k : ℕ,
      R < ‖correctedMidpointIter (fun y ↦ K y) τ u₀ (y_star + v) k - y_star‖ := by
  have hiter : ∀ k : ℕ,
      correctedMidpointIter (fun y ↦ K y) τ u₀ (y_star + v) k - y_star = (μ ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hsub : correctedMidpointIter (fun y ↦ K y) τ u₀ (y_star + v) (m + 1) - y_star =
          (τ / 2) • K (correctedMidpointIter (fun y ↦ K y) τ u₀ (y_star + v) m - y_star) := by
        rw [correctedMidpointIter_succ]
        conv_lhs => arg 2; rw [hy_star]
        rw [map_sub, smul_sub]
        abel
      rw [hsub, ih, map_smul, smul_comm, heig, smul_smul, pow_succ]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have htend : Filter.Tendsto (fun k : ℕ ↦ |μ| ^ k * ‖v‖) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hμ).atTop_mul_const hv_pos
  intro R
  obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop R).exists
  refine ⟨k, ?_⟩
  simpa [hiter k, norm_smul, Real.norm_eq_abs, abs_pow] using hk

end LinearBanach

section LinearMatrix

/-- Matrix contraction convergence for `y' = K *ᵥ y` on `Fin d → ℝ` under a strict row-sum
contraction bound `∀ i, ∑ j, |(τ / 2) * K i j| ≤ θ` with `θ < 1`. -/
theorem tendsto_correctedMidpointIter_matrix {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hrow : ∀ i : Fin d, (∑ j : Fin d, |(τ / 2) * K i j|) ≤ θ)
    (u₀ y₀ y_star : Fin d → ℝ) (hy_star : y_star = u₀ + (τ / 2) • (K *ᵥ y_star)) :
    Filter.Tendsto (correctedMidpointIter (fun y ↦ K *ᵥ y) τ u₀ y₀) Filter.atTop (𝓝 y_star) := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := K.mulVecLin.toContinuousLinearMap
  have hL_eq : ∀ y : Fin d → ℝ, L y = K *ᵥ y := fun _ ↦ rfl
  have hnorm_le : ‖(τ / 2) • L‖ ≤ θ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hθ0 fun x ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hθ0 (norm_nonneg x))).2 fun i ↦ ?_
    have hentry : ((τ / 2) • L) x i = ∑ j : Fin d, ((τ / 2) * K i j) * x j := by
      simp only [FunLike.coe_smul, Pi.smul_apply, hL_eq, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hentry, Real.norm_eq_abs]
    calc
      |∑ j : Fin d, ((τ / 2) * K i j) * x j|
          ≤ ∑ j : Fin d, |((τ / 2) * K i j) * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |(τ / 2) * K i j| * ‖x j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin d, |(τ / 2) * K i j| * ‖x‖ :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
      _ = (∑ j : Fin d, |(τ / 2) * K i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ θ * ‖x‖ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg x)
  have hlt : ‖(τ / 2) • L‖ < 1 := hnorm_le.trans_lt hθ1
  simpa [hL_eq] using tendsto_correctedMidpointIter_linear L τ u₀ y₀ y_star hlt hy_star

private lemma complex_mulVec_re_im {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (z : Fin d → ℂ) :
    (fun j ↦ ((((τ / 2) • K.map Complex.ofReal) *ᵥ z) j).re) =
      (τ / 2) • (K *ᵥ fun j ↦ (z j).re) ∧
    (fun j ↦ ((((τ / 2) • K.map Complex.ofReal) *ᵥ z) j).im) =
      (τ / 2) • (K *ᵥ fun j ↦ (z j).im) := by
  constructor <;> ext j
  · simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply,
      Complex.real_smul, Complex.re_sum, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply,
      Complex.real_smul, Complex.im_sum, ← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- Spectral-radius divergence for real matrices under complex eigenvalues: if the complexification
`(τ / 2) • K.map Complex.ofReal` has a nonzero eigenvector `w : Fin d → ℂ` with eigenvalue `μ : ℂ`
satisfying `1 < ‖μ‖`, and `y_star = u₀ + (τ / 2) • (K *ᵥ y_star)`, then there exists a real
initial state `y₀ : Fin d → ℝ` for which the real corrector iterates diverge. -/
theorem diverges_correctedMidpointIter_of_complex_eig {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (u₀ y_star : Fin d → ℝ) (w : Fin d → ℂ) (hw : w ≠ 0) {μ : ℂ} (hμ : 1 < ‖μ‖)
    (heig : ((τ / 2) • K.map Complex.ofReal) *ᵥ w = μ • w)
    (hy_star : y_star = u₀ + (τ / 2) • (K *ᵥ y_star)) :
    ∃ y₀ : Fin d → ℝ, ∀ R : ℝ, ∃ k : ℕ,
      R < ‖correctedMidpointIter (fun y ↦ K *ᵥ y) τ u₀ y₀ k - y_star‖ := by
  classical
  let wRe : Fin d → ℝ := fun j ↦ (w j).re
  let wIm : Fin d → ℝ := fun j ↦ (w j).im
  have hpow_eig : ∀ k : ℕ, ((τ / 2) • K.map Complex.ofReal) *ᵥ (μ ^ k • w) = μ ^ (k + 1) • w :=
    fun k ↦ by
      rw [Matrix.mulVec_smul, heig, smul_smul, ← pow_succ]
  have hiter_re : ∀ k : ℕ,
      correctedMidpointIter (fun y ↦ K *ᵥ y) τ u₀ (y_star + wRe) k - y_star =
        fun j ↦ (μ ^ k * w j).re := by
    intro k
    induction k with
    | zero => ext j; simp [wRe]
    | succ m ih =>
      have hstep : correctedMidpointIter (fun y ↦ K *ᵥ y) τ u₀ (y_star + wRe) (m + 1) - y_star =
          (τ / 2) • (K *ᵥ
            (correctedMidpointIter (fun y ↦ K *ᵥ y) τ u₀ (y_star + wRe) m - y_star)) := by
        rw [correctedMidpointIter_succ]
        conv_lhs => arg 2; rw [hy_star]
        rw [Matrix.mulVec_sub, smul_sub]
        abel
      rw [hstep, ih]
      have hre := (complex_mulVec_re_im K τ (μ ^ m • w)).1
      rw [hpow_eig m] at hre
      simpa [Pi.smul_apply, smul_eq_mul] using hre.symm
  have hiter_im : ∀ k : ℕ,
      correctedMidpointIter (fun y ↦ K *ᵥ y) τ u₀ (y_star + wIm) k - y_star =
        fun j ↦ (μ ^ k * w j).im := by
    intro k
    induction k with
    | zero => ext j; simp [wIm]
    | succ m ih =>
      have hstep : correctedMidpointIter (fun y ↦ K *ᵥ y) τ u₀ (y_star + wIm) (m + 1) - y_star =
          (τ / 2) • (K *ᵥ
            (correctedMidpointIter (fun y ↦ K *ᵥ y) τ u₀ (y_star + wIm) m - y_star)) := by
        rw [correctedMidpointIter_succ]
        conv_lhs => arg 2; rw [hy_star]
        rw [Matrix.mulVec_sub, smul_sub]
        abel
      rw [hstep, ih]
      have him := (complex_mulVec_re_im K τ (μ ^ m • w)).2
      rw [hpow_eig m] at him
      simpa [Pi.smul_apply, smul_eq_mul] using him.symm
  by_contra hnot
  push Not at hnot
  obtain ⟨R₁, hR₁⟩ := hnot (y_star + wRe)
  obtain ⟨R₂, hR₂⟩ := hnot (y_star + wIm)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, w j₀ ≠ 0 := Function.ne_iff.mp hw
  have hw_pos : 0 < ‖w j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
  have hsq_pos : 1 < ‖μ‖ ^ 2 := by nlinarith
  have htend : Filter.Tendsto (fun k : ℕ ↦ (‖μ‖ ^ 2) ^ k * ‖w j₀‖ ^ 2) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hsq_pos).atTop_mul_const hw_pos
  obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop (R₁ ^ 2 + R₂ ^ 2)).exists
  have hre_le : |(μ ^ k * w j₀).re| ≤ R₁ := by
    have h1 := norm_le_pi_norm (fun j ↦ (μ ^ k * w j).re) j₀
    rw [Real.norm_eq_abs, ← hiter_re k] at h1
    exact h1.trans (hR₁ k)
  have him_le : |(μ ^ k * w j₀).im| ≤ R₂ := by
    have h2 := norm_le_pi_norm (fun j ↦ (μ ^ k * w j).im) j₀
    rw [Real.norm_eq_abs, ← hiter_im k] at h2
    exact h2.trans (hR₂ k)
  have hnormSq : ‖μ ^ k * w j₀‖ ^ 2 = (μ ^ k * w j₀).re ^ 2 + (μ ^ k * w j₀).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hbound : ‖μ ^ k * w j₀‖ ^ 2 ≤ R₁ ^ 2 + R₂ ^ 2 := by
    rw [hnormSq]
    have hre_sq : (μ ^ k * w j₀).re ^ 2 ≤ R₁ ^ 2 := by nlinarith [abs_le.mp hre_le]
    have him_sq : (μ ^ k * w j₀).im ^ 2 ≤ R₂ ^ 2 := by nlinarith [abs_le.mp him_le]
    exact add_le_add hre_sq him_sq
  have hpow_eq : ‖μ ^ k * w j₀‖ ^ 2 = (‖μ‖ ^ 2) ^ k * ‖w j₀‖ ^ 2 := by
    rw [norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  linarith

end LinearMatrix

end LinearODESystems

/-! ### Arbitrary-Step $A$-Stability and Stability-Notion Separations -/

section ArbitraryStepAStability

private lemma stabilityPencil_correctedMidpoint_apply (n : ℕ) (z : ℂ) (i j : Fin n) :
    (correctedMidpoint n).stabilityPencil z i j =
      (if i = j then 1 else 0) -
        if (i.val = 0 ∧ j.val = 0) ∨ i.val = j.val + 1 then z / 2 else 0 := by
  rw [stabilityPencil_apply, correctedMidpoint_matrix_apply, Matrix.one_apply]
  split_ifs <;> simp [div_eq_mul_inv]

/-- For every `n ≥ 1` and `z : ℂ`, the stability pencil determinant of `correctedMidpoint n`
equals `1 - z / 2`. -/
theorem det_correctedMidpoint_stabilityPencil (n : ℕ) [NeZero n] (z : ℂ) :
    ((correctedMidpoint n).stabilityPencil z).det = 1 - z / 2 := by
  have hlower : ((correctedMidpoint n).stabilityPencil z).IsLowerTriangular := by
    intro i j hij
    have hij_nat : i.val < j.val := hij
    have hne : i ≠ j := Fin.ne_of_lt hij_nat
    have hcond : ¬ ((i.val = 0 ∧ j.val = 0) ∨ i.val = j.val + 1) := by omega
    rw [stabilityPencil_correctedMidpoint_apply, ite_eq_right hne, ite_eq_right hcond, sub_zero]
  rw [Matrix.det_of_isLowerTriangular _ hlower]
  have h0 : (0 : Fin n) ∈ Finset.univ := Finset.mem_univ 0
  rw [Finset.prod_eq_single 0]
  · rw [stabilityPencil_correctedMidpoint_apply, ite_eq_left rfl, ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    have hcond : ¬ ((i.val = 0 ∧ i.val = 0) ∨ i.val = i.val + 1) := by omega
    rw [stabilityPencil_correctedMidpoint_apply, ite_eq_left rfl, ite_eq_right hcond, sub_zero]
  · intro hmem; exact (hmem h0).elim

/-- Explicit closed-form inverse `(I_n - z A_ℂ)⁻¹` of the `correctedMidpoint n` stability
pencil for `z ≠ 2`. -/
noncomputable def correctedMidpointStabilityPencilInv (n : ℕ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if i.val < j.val then 0
    else if j.val = 0 then (-2 / (z - 2)) * (z / 2) ^ i.val
    else (z / 2) ^ (i.val - j.val)

/-- Definitional unfolding of `correctedMidpointStabilityPencilInv`. -/
lemma correctedMidpointStabilityPencilInv_def (n : ℕ) (z : ℂ) :
    correctedMidpointStabilityPencilInv n z =
      Matrix.of fun i j ↦
        if i.val < j.val then 0
        else if j.val = 0 then (-2 / (z - 2)) * (z / 2) ^ i.val
        else (z / 2) ^ (i.val - j.val) := rfl

/-- Entrywise evaluation of `correctedMidpointStabilityPencilInv`. -/
@[simp, grind =] lemma correctedMidpointStabilityPencilInv_apply (n : ℕ) (z : ℂ) (i j : Fin n) :
    correctedMidpointStabilityPencilInv n z i j =
      if i.val < j.val then 0
      else if j.val = 0 then (-2 / (z - 2)) * (z / 2) ^ i.val
      else (z / 2) ^ (i.val - j.val) := rfl

/-- Strictly upper-triangular entries (`i.1 < j.1`) of `correctedMidpointStabilityPencilInv`
vanish. -/
lemma correctedMidpointStabilityPencilInv_of_lt {n : ℕ} (z : ℂ) {i j : Fin n}
    (hij : i.val < j.val) : correctedMidpointStabilityPencilInv n z i j = 0 := by
  simp [hij]

/-- Column-`0` entries of `correctedMidpointStabilityPencilInv` equal
`(-2 / (z - 2)) * (z / 2) ^ i.1`. -/
lemma correctedMidpointStabilityPencilInv_col_zero {n : ℕ} (z : ℂ) (i j : Fin n) (hj : j.val = 0) :
    correctedMidpointStabilityPencilInv n z i j = (-2 / (z - 2)) * (z / 2) ^ i.val := by
  simp [hj]

/-- Subdiagonal and diagonal entries with `0 < j.1 ≤ i.1` equal `(z / 2) ^ (i.1 - j.1)`. -/
lemma correctedMidpointStabilityPencilInv_of_pos_le {n : ℕ} (z : ℂ) {i j : Fin n}
    (hj : 0 < j.val) (hji : j.val ≤ i.val) :
    correctedMidpointStabilityPencilInv n z i j = (z / 2) ^ (i.val - j.val) := by
  have hlt : ¬ i.val < j.val := by omega
  simp [hlt, hj.ne']

/-- Right-inverse identity `(I_n - z A_ℂ) * correctedMidpointStabilityPencilInv n z = 1` for all
`n : ℕ` and `z ≠ 2`. -/
theorem correctedMidpoint_stabilityPencil_mul_inv (n : ℕ) {z : ℂ} (hz : z ≠ 2) :
    (correctedMidpoint n).stabilityPencil z * correctedMidpointStabilityPencilInv n z = 1 := by
  have hz2 : z - 2 ≠ 0 := sub_ne_zero.mpr hz
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
  · have hi_eq : i = ⟨0, i.pos⟩ := Fin.ext hi0
    rw [Finset.sum_eq_single i]
    · by_cases hik : i = k
      · subst hik
        rw [stabilityPencil_correctedMidpoint_apply, ite_eq_left rfl,
          ite_eq_left (Or.inl ⟨hi0, hi0⟩), correctedMidpointStabilityPencilInv_col_zero z i i hi0,
          hi0, pow_zero, mul_one]
        field_simp
        ring
      · have hk0 : k.val ≠ 0 := fun h ↦ hik (Fin.ext (hi0.trans h.symm))
        have hlt : i.val < k.val := by omega
        rw [correctedMidpointStabilityPencilInv_of_lt z hlt, mul_zero, ite_eq_right hik]
    · intro l _ hl
      have hl_ne : l.val ≠ 0 := fun h ↦ hl (Fin.ext (h.trans hi0.symm))
      have hcond : ¬ ((i.val = 0 ∧ l.val = 0) ∨ i.val = l.val + 1) := by omega
      rw [stabilityPencil_correctedMidpoint_apply, ite_eq_right hl.symm, ite_eq_right hcond,
        sub_zero, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · let prev : Fin n := ⟨i.val - 1, by omega⟩
    have hprev_val : prev.val = i.val - 1 := rfl
    have hprev_ne : prev ≠ i := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [prev]; omega))
    have hsum_two : (∑ l : Fin n,
          (correctedMidpoint n).stabilityPencil z i l *
            correctedMidpointStabilityPencilInv n z l k) =
        correctedMidpointStabilityPencilInv n z i k -
          (z / 2) * correctedMidpointStabilityPencilInv n z prev k := by
      have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
      have hp_mem : prev ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hprev_ne, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ _ hi_mem,
        ← Finset.add_sum_erase (Finset.univ.erase i) _ hp_mem]
      have hzero : (∑ l ∈ (Finset.univ.erase i).erase prev,
          (correctedMidpoint n).stabilityPencil z i l *
            correctedMidpointStabilityPencilInv n z l k) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hlp : l ≠ prev := (Finset.mem_erase.mp hl).1
        have hl_ne : i.val ≠ l.val + 1 := fun h ↦ hlp (Fin.ext (by dsimp [prev]; omega))
        have hcond : ¬ ((i.val = 0 ∧ l.val = 0) ∨ i.val = l.val + 1) := by omega
        rw [stabilityPencil_correctedMidpoint_apply, ite_eq_right hli.symm, ite_eq_right hcond,
          sub_zero, zero_mul]
      have hself : (correctedMidpoint n).stabilityPencil z i i = 1 := by
        have hcond : ¬ ((i.val = 0 ∧ i.val = 0) ∨ i.val = i.val + 1) := by omega
        rw [stabilityPencil_correctedMidpoint_apply, ite_eq_left rfl, ite_eq_right hcond, sub_zero]
      have hsub : (correctedMidpoint n).stabilityPencil z i prev = -(z / 2) := by
        have hcond : (i.val = 0 ∧ prev.val = 0) ∨ i.val = prev.val + 1 :=
          Or.inr (Nat.sub_add_cancel hi_pos).symm
        rw [stabilityPencil_correctedMidpoint_apply, ite_eq_right hprev_ne.symm, ite_eq_left hcond,
          zero_sub]
      rw [hzero, add_zero, hself, one_mul, hsub]
      ring
    rw [hsum_two]
    by_cases hik : i = k
    · subst hik
      have hpi : prev.val < i.val := by dsimp [prev]; omega
      rw [correctedMidpointStabilityPencilInv_of_lt z hpi,
        correctedMidpointStabilityPencilInv_of_pos_le z hi_pos le_rfl]
      simp
    · simp only [hik, ↓reduceIte]
      rcases lt_or_ge i.val k.val with hlt | hle
      · have hlt_prev : prev.val < k.val := by dsimp [prev]; omega
        rw [correctedMidpointStabilityPencilInv_of_lt z hlt,
          correctedMidpointStabilityPencilInv_of_lt z hlt_prev]
        ring
      · have hk_le_prev : k.val ≤ prev.val := by
          have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
          dsimp [prev]; omega
        rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
        · rw [correctedMidpointStabilityPencilInv_col_zero z i k hk0,
            correctedMidpointStabilityPencilInv_col_zero z prev k hk0]
          have hpow_i : (z / 2) ^ i.val = (z / 2) ^ prev.val * (z / 2) := by
            rw [← pow_succ]; congr 1; dsimp [prev]; omega
          rw [hpow_i]
          ring
        · rw [correctedMidpointStabilityPencilInv_of_pos_le z hk_pos hle,
            correctedMidpointStabilityPencilInv_of_pos_le z hk_pos hk_le_prev]
          have hpow_i : (z / 2) ^ (i.val - k.val) = (z / 2) ^ (prev.val - k.val) * (z / 2) := by
            rw [← pow_succ]; congr 1; dsimp [prev]; omega
          rw [hpow_i]
          ring

/-- Left-inverse identity `correctedMidpointStabilityPencilInv n z * (I_n - z A_ℂ) = 1` for all
`n : ℕ` and `z ≠ 2`. -/
theorem correctedMidpoint_inv_mul_stabilityPencil (n : ℕ) {z : ℂ} (hz : z ≠ 2) :
    correctedMidpointStabilityPencilInv n z * (correctedMidpoint n).stabilityPencil z = 1 :=
  mul_eq_one_comm.mp (correctedMidpoint_stabilityPencil_mul_inv n hz)

/-- Exact inverse equality `((correctedMidpoint n).stabilityPencil z)⁻¹ =
correctedMidpointStabilityPencilInv n z` for `z ≠ 2`. -/
theorem correctedMidpoint_stabilityPencil_inv_eq (n : ℕ) {z : ℂ} (hz : z ≠ 2) :
    ((correctedMidpoint n).stabilityPencil z)⁻¹ = correctedMidpointStabilityPencilInv n z :=
  Matrix.inv_eq_right_inv (correctedMidpoint_stabilityPencil_mul_inv n hz)

/-- Algebraic column-`0` coefficient identity from Appendix A:
`(-2 / (z - 2)) * (z / 2) ^ k = -z ^ k / ((2 : ℂ) ^ ((k : ℤ) - 1) * z - (2 : ℂ) ^ k)`
for every `k : ℕ` and `z ≠ 2`. -/
theorem correctedMidpoint_inv_coeff_eq (k : ℕ) {z : ℂ} (hz : z ≠ 2) :
    (-2 / (z - 2)) * (z / 2) ^ k =
      -z ^ k / ((2 : ℂ) ^ ((k : ℤ) - 1) * z - (2 : ℂ) ^ k) := by
  have hz2 : z - 2 ≠ 0 := sub_ne_zero.mpr hz
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have h2pow : (2 : ℂ) ^ k = (2 : ℂ) ^ ((k : ℤ) - 1) * 2 := by
    rw [← zpow_natCast (2 : ℂ) k]
    conv_rhs => arg 2; rw [← zpow_one (2 : ℂ)]
    rw [← zpow_add₀ h2ne]
    congr 1
    ring
  have hden : (2 : ℂ) ^ ((k : ℤ) - 1) * z - (2 : ℂ) ^ k =
      (2 : ℂ) ^ ((k : ℤ) - 1) * (z - 2) := by
    rw [h2pow]
    ring
  have hden_ne : (2 : ℂ) ^ ((k : ℤ) - 1) * (z - 2) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ h2ne) hz2
  rw [hden, div_pow, h2pow]
  field_simp

/-- Scalar row-sum telescoping identity from Appendix A:
`(-2 / (z - 2)) * (z / 2) ^ k + ∑ i ∈ Finset.range k, (z / 2) ^ i = -2 / (z - 2)`
for every `k : ℕ` and `z ≠ 2`. -/
theorem correctedMidpoint_veceq_stab_scalar (k : ℕ) {z : ℂ} (hz : z ≠ 2) :
    (-2 / (z - 2)) * (z / 2) ^ k + ∑ i ∈ Finset.range k, (z / 2) ^ i = -2 / (z - 2) := by
  have hz2 : z - 2 ≠ 0 := sub_ne_zero.mpr hz
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hpull : (∑ i ∈ Finset.range m, (z / 2) ^ (i + 1)) =
        (z / 2) * ∑ i ∈ Finset.range m, (z / 2) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
    have hcalc : (-2 / (z - 2)) * (z / 2) ^ (m + 1) +
          ((∑ i ∈ Finset.range m, (z / 2) ^ (i + 1)) + (z / 2) ^ 0) =
        (z / 2) * ((-2 / (z - 2)) * (z / 2) ^ m + ∑ i ∈ Finset.range m, (z / 2) ^ i) + 1 := by
      rw [hpull, pow_succ', pow_zero]
      ring
    rw [hcalc, ih]
    field_simp
    ring

/-- Action of the inverse stability pencil on the all-ones vector:
`((correctedMidpoint n).stabilityPencil z)⁻¹ *ᵥ 1 = (-2 / (z - 2)) • 1` for `n ≥ 1` and `z ≠ 2`. -/
theorem correctedMidpoint_stabilityPencil_inv_mulVec_one (n : ℕ) [NeZero n] {z : ℂ} (hz : z ≠ 2) :
    ((correctedMidpoint n).stabilityPencil z)⁻¹ *ᵥ 1 = (-2 / (z - 2)) • 1 := by
  rw [correctedMidpoint_stabilityPencil_inv_eq n hz]
  ext k
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  have h0 : (0 : Fin n) ∈ Finset.univ := Finset.mem_univ 0
  rw [← Finset.add_sum_erase Finset.univ _ h0]
  have hterm0 : correctedMidpointStabilityPencilInv n z k 0 * (1 : Fin n → ℂ) 0 =
      (-2 / (z - 2)) * (z / 2) ^ k.val := by
    rw [correctedMidpointStabilityPencilInv_col_zero z k 0 rfl, Pi.one_apply, mul_one]
  have htail : (∑ j ∈ Finset.univ.erase (0 : Fin n),
        correctedMidpointStabilityPencilInv n z k j * (1 : Fin n → ℂ) j) =
      ∑ i ∈ Finset.range k.val, (z / 2) ^ i := by
    let S : Finset (Fin n) := (Finset.univ.erase (0 : Fin n)).filter fun j ↦ j.val ≤ k.val
    have hsplit : (∑ j ∈ Finset.univ.erase (0 : Fin n),
          correctedMidpointStabilityPencilInv n z k j * (1 : Fin n → ℂ) j) =
        ∑ j ∈ S, (z / 2) ^ (k.val - j.val) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase (0 : Fin n))
        (fun j : Fin n ↦ j.val ≤ k.val)]
      have hrest : (∑ j ∈ (Finset.univ.erase (0 : Fin n)).filter (fun j : Fin n ↦ ¬ j.val ≤ k.val),
          correctedMidpointStabilityPencilInv n z k j * (1 : Fin n → ℂ) j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt : k.val < j.val := Nat.lt_of_not_le (Finset.mem_filter.mp hj).2
        rw [correctedMidpointStabilityPencilInv_of_lt z hlt, zero_mul]
      rw [hrest, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_mem := Finset.mem_filter.mp hj
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦
        (Finset.mem_erase.mp hj_mem.1).1 (Fin.ext h)
      rw [correctedMidpointStabilityPencilInv_of_pos_le z hj_pos hj_mem.2, Pi.one_apply, mul_one]
    rw [hsplit]
    refine Finset.sum_nbij' (fun j : Fin n ↦ k.val - j.val)
      (fun i : ℕ ↦ ⟨k.val - i, by omega⟩) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro j hj
      have hj_mem := Finset.mem_filter.mp hj
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦
        (Finset.mem_erase.mp hj_mem.1).1 (Fin.ext h)
      exact Finset.mem_range.mpr (by omega)
    · intro i hi
      have hi_lt : i < k.val := Finset.mem_range.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro h0_eq
        have hk0 : k.val - i = 0 := congrArg Fin.val h0_eq
        omega
      · exact Nat.sub_le _ _
    · intro j hj
      have hj_mem := Finset.mem_filter.mp hj
      ext
      dsimp only
      omega
    · intro i hi
      have hi_lt : i < k.val := Finset.mem_range.mp hi
      dsimp only
      omega
  rw [hterm0, htail]
  exact correctedMidpoint_veceq_stab_scalar k.val hz

/-- Explicit `(1, 1)`-Padé stability function `(z + 2) / (2 - z)` of `correctedMidpoint n` for
every `n ≥ 1` and `z ≠ 2`. -/
theorem correctedMidpoint_stabilityFunction (n : ℕ) [NeZero n] {z : ℂ} (hz : z ≠ 2) :
    (correctedMidpoint n).stabilityFunction z = (z + 2) / (2 - z) := by
  have hz2 : z - 2 ≠ 0 := sub_ne_zero.mpr hz
  have hdet : ((correctedMidpoint n).stabilityPencil z).det ≠ 0 := by
    rw [det_correctedMidpoint_stabilityPencil]
    intro h0
    apply hz
    linear_combination -2 * h0
  rw [stabilityFunction_of_det_ne_zero _ hdet,
    correctedMidpoint_stabilityPencil_inv_mulVec_one n hz, dotProduct_smul, smul_eq_mul]
  have hsum_b : dotProduct (correctedMidpoint n).complexWeights (1 : Fin n → ℂ) = 1 := by
    simp only [dotProduct, complexWeights_apply, Pi.one_apply, mul_one]
    have hcast : (∑ i : Fin n, ((correctedMidpoint n).weights i : ℂ)) =
        ((∑ i : Fin n, (correctedMidpoint n).weights i : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, correctedMidpoint_sum_weights_eq_one, Complex.ofReal_one]
  rw [hsum_b, mul_one]
  field_simp
  ring

/-- **Arbitrary-Step $A$-Stability**: for every `n ≥ 1`, `correctedMidpoint n` is $A$-stable. -/
theorem correctedMidpoint_isAStable (n : ℕ) [NeZero n] :
    (correctedMidpoint n).IsAStable := by
  rw [isAStable_iff]
  intro z hz
  have hz_ne : z ≠ 2 := fun h ↦ by subst h; norm_num at hz
  have hdet : ((correctedMidpoint n).stabilityPencil z).det ≠ 0 := by
    rw [det_correctedMidpoint_stabilityPencil]
    intro h0
    apply hz_ne
    linear_combination -2 * h0
  refine ⟨hdet, ?_⟩
  rw [correctedMidpoint_stabilityFunction n hz_ne, norm_div]
  have h2z_ne : (2 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  have h2z_pos : 0 < ‖(2 : ℂ) - z‖ := norm_pos_iff.mpr h2z_ne
  rw [div_le_one h2z_pos]
  have hsq : ‖z + 2‖ ^ 2 ≤ ‖(2 : ℂ) - z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero,
      Complex.sub_re, Complex.sub_im, zero_sub, mul_neg]
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- For every `n : ℕ`, `correctedMidpoint n` is not $L$-stable. -/
theorem not_correctedMidpoint_isLStable (n : ℕ) : ¬ (correctedMidpoint n).IsLStable := by
  intro hL
  have hseq : Filter.Tendsto (fun k : ℕ ↦ Complex.I * (k : ℂ)) Filter.atTop
      (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa [norm_mul] using tendsto_natCast_atTop_atTop (R := ℝ)
  have h0 : Filter.Tendsto
      (fun k : ℕ ↦ ‖(correctedMidpoint n).stabilityFunction (Complex.I * (k : ℂ))‖)
      Filter.atTop (𝓝 0) := by
    have hc := continuous_norm.continuousAt.tendsto.comp (hL.2.comp hseq)
    simpa [Function.comp_def] using hc
  have hconst : (fun k : ℕ ↦ ‖(correctedMidpoint n).stabilityFunction (Complex.I * (k : ℂ))‖) =
      fun _ ↦ (1 : ℝ) := by
    ext k
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hdet : ((correctedMidpoint 0).stabilityPencil (Complex.I * (k : ℂ))).det ≠ 0 := by
        simp [Matrix.det_fin_zero]
      rw [stabilityFunction_of_det_ne_zero _ hdet]
      simp [dotProduct]
    · have : NeZero n := ⟨hn.ne'⟩
      have hne : Complex.I * (k : ℂ) ≠ 2 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp at hre
      rw [correctedMidpoint_stabilityFunction n hne, norm_div]
      have hconj : (2 : ℂ) - Complex.I * (k : ℂ) = starRingEnd ℂ (Complex.I * (k : ℂ) + 2) := by
        rw [map_add, map_mul, Complex.conj_I, Complex.conj_natCast, map_ofNat]
        ring
      have hden : Complex.I * (k : ℂ) + 2 ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp at hre
      rw [hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden)]
  rw [hconst] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- For every `n ≥ 2`, the `(n - 1, n - 1)` entry of `(correctedMidpoint n).burrageButcherMatrix`
equals `-1`. -/
theorem correctedMidpoint_burrageButcherMatrix_last_last (n : ℕ) (hn : 2 ≤ n) :
    (correctedMidpoint n).burrageButcherMatrix ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = -1 := by
  have h1 : (n - 1 : ℕ) + 1 = n := by omega
  have hne0 : (n - 1 : ℕ) ≠ 0 := by omega
  have hne_n : (n - 1 : ℕ) ≠ n := by omega
  simp [burrageButcherMatrix_apply, h1, hne0, hne_n]

/-- For every `n ≥ 2`, `correctedMidpoint n` is NOT algebraically stable (`M_{n-1,n-1} = -1 < 0`).
-/
theorem not_correctedMidpoint_isAlgebraicallyStable (n : ℕ) (hn : 2 ≤ n) :
    ¬ (correctedMidpoint n).IsAlgebraicallyStable := by
  intro hAlg
  let last : Fin n := ⟨n - 1, by omega⟩
  have hquad := hAlg.2.dotProduct_mulVec_nonneg (Pi.single last 1)
  have hdot : star (Pi.single last (1 : ℝ)) ⬝ᵥ
      ((correctedMidpoint n).burrageButcherMatrix *ᵥ Pi.single last 1) =
      (correctedMidpoint n).burrageButcherMatrix last last := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul]
  rw [hdot, correctedMidpoint_burrageButcherMatrix_last_last n hn] at hquad
  linarith

/-- For every `n ≥ 2`, `correctedMidpoint n` is NOT a symplectic tableau. -/
theorem not_correctedMidpoint_isSymplecticTableau (n : ℕ) (hn : 2 ≤ n) :
    ¬ (correctedMidpoint n).IsSymplecticTableau := fun hSymp ↦ by
  have : NeZero n := ⟨by omega⟩
  have hb : ∀ i : Fin n, 0 ≤ (correctedMidpoint n).weights i := fun i ↦ by
    rw [correctedMidpoint_weights_apply]
    split_ifs <;> norm_num
  exact not_correctedMidpoint_isAlgebraicallyStable n hn (hSymp.isAlgebraicallyStable hb)

end ArbitraryStepAStability

/-! ### Concrete Tableau, Pole, Divergence, and Separation Witnesses -/

section ConcreteWitnesses

/-- Explicit matrix formula for the `2`-stage corrected midpoint tableau
`A = [[1/2, 0], [1/2, 0]]`. -/
theorem correctedMidpoint_two_matrix :
    (correctedMidpoint 2).matrix =
      Matrix.of fun i j : Fin 2 ↦
        match i.val, j.val with
        | 0, 0 => 1 / 2
        | 1, 0 => 1 / 2
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit weight and node formulas for the `2`-stage corrected midpoint tableau:
`b = (0, 1)` and `c = (1/2, 1/2)`. -/
theorem correctedMidpoint_two_weights_nodes :
    (correctedMidpoint 2).weights 0 = 0 ∧ (correctedMidpoint 2).weights 1 = 1 ∧
      (correctedMidpoint 2).nodes = fun _ ↦ 1 / 2 := by
  refine ⟨by simp, by simp, rfl⟩

/-- Explicit matrix formula for the `3`-stage corrected midpoint tableau
`A = [[1/2, 0, 0], [1/2, 0, 0], [0, 1/2, 0]]`. -/
theorem correctedMidpoint_three_matrix :
    (correctedMidpoint 3).matrix =
      Matrix.of fun i j : Fin 3 ↦
        match i.val, j.val with
        | 0, 0 => 1 / 2
        | 1, 0 => 1 / 2
        | 2, 1 => 1 / 2
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit weight and node formulas for the `3`-stage corrected midpoint tableau:
`b = (0, 0, 1)` and `c = (1/2, 1/2, 1/2)`. -/
theorem correctedMidpoint_three_weights_nodes :
    (correctedMidpoint 3).weights 0 = 0 ∧ (correctedMidpoint 3).weights 1 = 0 ∧
      (correctedMidpoint 3).weights 2 = 1 ∧
      (correctedMidpoint 3).nodes = fun _ ↦ 1 / 2 := by
  refine ⟨by simp, by simp, by simp, rfl⟩

/-- Explicit `n = 1, 2, 3` stability-function evaluation witness: at `z = -2`,
`R(z) = 0` for `n = 1, 2, 3`, and at `z = 0`, `R(0) = 1`. -/
theorem correctedMidpoint_one_two_three_stability_witness :
    ((correctedMidpoint 1).stabilityFunction (-2) = 0 ∧
      (correctedMidpoint 2).stabilityFunction (-2) = 0 ∧
      (correctedMidpoint 3).stabilityFunction (-2) = 0) ∧
      ((correctedMidpoint 1).stabilityFunction 0 = 1 ∧
        (correctedMidpoint 2).stabilityFunction 0 = 1 ∧
        (correctedMidpoint 3).stabilityFunction 0 = 1) := by
  have hm2 : (-2 : ℂ) ≠ 2 := by norm_num
  have h0 : (0 : ℂ) ≠ 2 := by norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    first
    | (rw [correctedMidpoint_stabilityFunction _ hm2]; norm_num)
    | (rw [correctedMidpoint_stabilityFunction _ h0]; norm_num)

/-- Pole witness at `z = 2` (open right half-plane `0 < (2 : ℂ).re`): for every `n ≥ 1`,
`det(I_n - 2 A_ℂ) = 0` and the totalized stability function takes default value `0`. -/
theorem correctedMidpoint_pole_two_witness (n : ℕ) [NeZero n] :
    0 < (2 : ℂ).re ∧
      ((correctedMidpoint n).stabilityPencil 2).det = 0 ∧
      (correctedMidpoint n).stabilityFunction 2 = 0 := by
  have hdet : ((correctedMidpoint n).stabilityPencil 2).det = 0 := by
    rw [det_correctedMidpoint_stabilityPencil]
    norm_num
  exact ⟨by norm_num, hdet, stabilityFunction_of_det_eq_zero _ hdet⟩

/-- Concrete `n = 2` witness separating $A$-stability from algebraic stability and $L$-stability,
contrasted with `n = 1` (`implicitMidpointTableau`) which is both $A$-stable and algebraically
stable. -/
theorem exists_aStable_and_not_algebraicallyStable_witness :
    ((correctedMidpoint 1).IsAStable ∧ (correctedMidpoint 1).IsAlgebraicallyStable) ∧
      ((correctedMidpoint 2).IsAStable ∧ ¬ (correctedMidpoint 2).IsAlgebraicallyStable ∧
        ¬ (correctedMidpoint 2).IsLStable) ∧
      (∃ T : ButcherTableau 2, T.IsAStable ∧ ¬ T.IsAlgebraicallyStable) :=
  ⟨⟨correctedMidpoint_isAStable 1,
      correctedMidpoint_one_eq_implicitMidpointTableau ▸
        implicitMidpointTableau_isAlgebraicallyStable⟩,
    ⟨correctedMidpoint_isAStable 2,
      not_correctedMidpoint_isAlgebraicallyStable 2 le_rfl,
      not_correctedMidpoint_isLStable 2⟩,
    ⟨correctedMidpoint 2, correctedMidpoint_isAStable 2,
      not_correctedMidpoint_isAlgebraicallyStable 2 le_rfl⟩⟩

/-- Concrete scalar contraction witness on `ℝ`: for `y' = y` (`K = id`), `τ = 1`, and any `u₀, y₀`,
the corrector iterates converge exponentially to `y_star = 2 * u₀`. -/
theorem correctedMidpoint_linear_contraction_witness (u₀ y₀ : ℝ) :
    Filter.Tendsto (correctedMidpointIter id 1 u₀ y₀) Filter.atTop (𝓝 (2 * u₀)) := by
  let K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hnorm : ‖((1 : ℝ) / 2) • K‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id]
    norm_num
  have hfix : 2 * u₀ = u₀ + ((1 : ℝ) / 2) • K (2 * u₀) := by
    simp only [K, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]
    ring
  have hfun : (fun y : ℝ ↦ K y) = id := rfl
  rw [← hfun]
  exact tendsto_correctedMidpointIter_linear K 1 u₀ y₀ (2 * u₀) hnorm hfix

/-- Concrete real-eigenvalue divergence witness on `ℝ`: for `y' = y` (`K = id`) and `τ = 4`,
`(τ / 2) • K` has eigenvalue `2`, so starting at `y₀ = -u₀ + 1` diverges from `y_star = -u₀`. -/
theorem correctedMidpoint_linear_real_divergence_witness (u₀ : ℝ) :
    ∀ R : ℝ, ∃ k : ℕ,
      R < ‖correctedMidpointIter id 4 u₀ (-u₀ + 1) k - (-u₀)‖ := by
  let K : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have heig : ((4 : ℝ) / 2) • K (1 : ℝ) = (2 : ℝ) • (1 : ℝ) := by
    simp [K, smul_eq_mul]; norm_num
  have hfix : -u₀ = u₀ + ((4 : ℝ) / 2) • K (-u₀) := by
    simp only [K, ContinuousLinearMap.coe_id', id_eq, smul_eq_mul]
    ring
  have hfun : (fun y : ℝ ↦ K y) = id := rfl
  rw [← hfun]
  exact diverges_correctedMidpointIter_of_real_eig K 4 u₀ (-u₀) 1
    one_ne_zero (by norm_num) heig hfix

/-- Concrete complex-eigenvalue divergence witness for a real `2 × 2` rotation matrix
`K = [[0, -1], [1, 0]]` with `τ = 4`: `(τ / 2) • K_ℂ` has eigenvalue `2i` (`‖2i‖ = 2 > 1`) and
eigenvector `w = (1, -i)`, yielding a real initial vector `y₀` from which corrector iterates
diverge from `y_star = 0`. -/
theorem correctedMidpoint_matrix_complex_divergence_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i.val, j.val with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
    ∃ y₀ : Fin 2 → ℝ, ∀ R : ℝ, ∃ k : ℕ,
      R < ‖correctedMidpointIter (fun y ↦ K *ᵥ y) 4 0 y₀ k - 0‖ := by
  intro K
  let w : Fin 2 → ℂ := fun i ↦ if i.val = 0 then 1 else -Complex.I
  have hw : w ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [w] at h0
  have heig : (((4 : ℝ) / 2) • K.map Complex.ofReal) *ᵥ w = (2 * Complex.I) • w := by
    have hI : (2 : ℂ) * Complex.I * (-Complex.I) = 2 := by
      rw [mul_neg, mul_assoc, Complex.I_mul_I]
      norm_num
    ext i
    fin_cases i
    · simp [K, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.real_smul]; ring
    · simp [K, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.real_smul, hI]
      norm_num
  have hμ : 1 < ‖2 * Complex.I‖ := by
    rw [norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hfix : (0 : Fin 2 → ℝ) = 0 + ((4 : ℝ) / 2) • (K *ᵥ 0) := by simp
  exact diverges_correctedMidpointIter_of_complex_eig K 4 0 0 w hw hμ heig hfix

end ConcreteWitnesses

end ButcherTableau
