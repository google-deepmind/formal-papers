module

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Explicit Runge–Kutta Evaluation and Heun Second-Order Convergence

Lipschitz-free recursive stage evaluation for explicit Butcher tableaus over arbitrary real
modules, unconditional stability and consistency of explicit rollouts, complete characterization of
the classical two-stage explicit Heun (improved Euler / RK2) method, sharp third-order local
truncation error via the trapezoidal Peano antiderivative, and second-order global convergence for
`TauCeti.flowOfLipschitz`.

## Main declarations

- `ButcherTableau.explicitStages`, `ButcherTableau.explicitStep`, `ButcherTableau.explicitRollout`,
  `ButcherTableau.isStageSolution_explicitStages`,
  `ButcherTableau.eq_explicitStages_of_isStageSolution`,
  `ButcherTableau.existsUnique_isStageSolution_of_isExplicit`,
  `ButcherTableau.norm_explicitStages_sub_le`, `ButcherTableau.hasLipschitzIncrement_explicitStep`,
  `ButcherTableau.stages_eq_explicitStages`, `ButcherTableau.rkStep_eq_explicitStep`:
  Lipschitz-free recursive computation, uniqueness, unconditional increment regularity, and
  contraction agreement for explicit Runge–Kutta stages and steps.
- `heunTableau`, `heunTableau_isNodeConsistent`, `heunTableau_isExplicit`,
  `heunTableau_isOrderOne`, `heunTableau_isOrderTwo`, `not_heunTableau_isOrderThree`,
  `det_heunTableau_stabilityPencil`, `heunTableau_stabilityFunction`,
  `not_heunTableau_isAStable`, `not_heunTableau_isAlgebraicallyStable`,
  `not_heunTableau_isSymplecticTableau`: classical 2-stage explicit Heun Butcher tableau,
  classical order properties, quadratic polynomial stability function, and non-$A$/algebraic
  stability.
- `heunStep`, `heunTableau_explicitStep_eq_heunStep`, `isStageSolution_heunTableau_iff`,
  `heunStep_eq_rkStep`, `heun_hasLipschitzIncrement`: closed-form explicit Heun map, tableau
  equivalence, and sharp Lipschitz increment constant `L + h₀ * L ^ 2 / 2`.
- `norm_heunStep_local_error_le`, `norm_heunStep_iterate_sub_flowOfLipschitz_le`,
  `exists_heunStep_iterate_sub_flowOfLipschitz_le`: sharp third-order local truncation error
  `(L * M₂ / 4 + M₃ / 12) * h ^ 3` and $O(h^2)$ global convergence along
  `TauCeti.flowOfLipschitz`.
- `exists_explicit_order_separation`, `heunStep_id_ne_forwardEulerStep_id`,
  `heun_hasLipschitzIncrement_id_and_not`, `heunStep_local_error_quadratic_witness`: order and
  stability separation witnesses across explicit and implicit schemes on `[Nontrivial E]`.
-/

@[expose] public section

/-! ### Lipschitz-Free Explicit Runge–Kutta Stage Computation -/

namespace ButcherTableau

section ExplicitStages
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Recursive stage vector of an explicit Runge–Kutta tableau `T` over any real module `E`,
computed purely from the strict lower-triangular matrix entries `j.1 < i.1` with no Lipschitz or
completeness assumptions. -/
def explicitStages (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) : Fin s → E
  | i =>
    y₀ + h • ∑ j : Fin s,
      if _ : j.val < i.val then T.matrix i j • f (T.explicitStages f h y₀ j) else 0
termination_by i => i.val

/-- Definitional unfolding of `ButcherTableau.explicitStages`. -/
lemma explicitStages_def (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) :
    T.explicitStages f h y₀ = fun i ↦
      y₀ + h • ∑ j : Fin s,
        if j.val < i.val then T.matrix i j • f (T.explicitStages f h y₀ j) else 0 := by
  ext i
  conv_lhs => rw [explicitStages]
  rfl

/-- Componentwise recursive formula for `ButcherTableau.explicitStages`. -/
@[grind =] lemma explicitStages_apply (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E)
    (i : Fin s) :
    T.explicitStages f h y₀ i =
      y₀ + h • ∑ j : Fin s,
        if j.val < i.val then T.matrix i j • f (T.explicitStages f h y₀ j) else 0 :=
  congrFun (T.explicitStages_def f h y₀) i

/-- Stage `0` of `ButcherTableau.explicitStages` always equals the initial state `y₀`. -/
@[simp, grind =] lemma explicitStages_zero [NeZero s] (T : ButcherTableau s) (f : E → E) (h : ℝ)
    (y₀ : E) : T.explicitStages f h y₀ 0 = y₀ := by
  rw [explicitStages_apply]
  simp

/-- At zero step size `h = 0`, every stage of `ButcherTableau.explicitStages` equals `y₀`. -/
@[simp, grind =] lemma explicitStages_zero_step (T : ButcherTableau s) (f : E → E) (y₀ : E)
    (i : Fin s) : T.explicitStages f 0 y₀ i = y₀ := by
  rw [explicitStages_apply]
  simp

/-- Congruence of `ButcherTableau.explicitStages` under strict lower-triangular matrix and
vector-field equality. -/
theorem explicitStages_congr {T₁ T₂ : ButcherTableau s} {f₁ f₂ : E → E} (h : ℝ) (y₀ : E)
    (hA : ∀ i j : Fin s, j.val < i.val → T₁.matrix i j = T₂.matrix i j)
    (hf : ∀ y : E, f₁ y = f₂ y) :
    T₁.explicitStages f₁ h y₀ = T₂.explicitStages f₂ h y₀ := by
  ext i
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k →
      T₁.explicitStages f₁ h y₀ m = T₂.explicitStages f₂ h y₀ m from hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [explicitStages_apply, explicitStages_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < m.val
    · have ihj := ih j.val (hm ▸ hj) j rfl
      simp [hj, hA m j hj, hf, ihj]
    · simp [hj]

/-- For an explicit Butcher tableau `T`, `T.explicitStages f h y₀` solves the Runge–Kutta stage
equation `T.IsStageSolution f h y₀` over any real module `E`. -/
theorem isStageSolution_explicitStages {T : ButcherTableau s} (hT : T.IsExplicit) (f : E → E)
    (h : ℝ) (y₀ : E) : T.IsStageSolution f h y₀ (T.explicitStages f h y₀) := by
  rw [isStageSolution_iff_forall]
  intro i
  conv_rhs => rw [explicitStages_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j.val < i.val
  · simp [hj]
  · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
    simp [hj, (isExplicit_iff.mp hT) i j hij]

/-- Uniqueness of stage solutions for any explicit Butcher tableau over an arbitrary real module
`E`, requiring no Lipschitz or completeness assumptions. -/
theorem eq_explicitStages_of_isStageSolution {T : ButcherTableau s} (hT : T.IsExplicit)
    {f : E → E} {h : ℝ} {y₀ : E} {Y : Fin s → E} (hY : T.IsStageSolution f h y₀ Y) :
    Y = T.explicitStages f h y₀ := by
  ext i
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k → Y m = T.explicitStages f h y₀ m from
    hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    have hYm := (isStageSolution_iff_forall.mp hY m).symm
    rw [hYm, explicitStages_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val < m.val
    · have ihj := ih j.val (hm ▸ hj) j rfl
      simp [hj, ihj]
    · have hij : m ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
      simp [hj, (isExplicit_iff.mp hT) m j hij]

/-- Existence and uniqueness (`∃!`) of stage solutions for any explicit Butcher tableau over an
arbitrary real module `E`. -/
theorem existsUnique_isStageSolution_of_isExplicit {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : E → E) (h : ℝ) (y₀ : E) : ∃! Y : Fin s → E, T.IsStageSolution f h y₀ Y :=
  ⟨T.explicitStages f h y₀, T.isStageSolution_explicitStages hT f h y₀,
    fun _ hY ↦ T.eq_explicitStages_of_isStageSolution hT hY⟩

/-- The explicit Runge–Kutta one-step map `T.stageOut f h y₀ (T.explicitStages f h y₀)` defined
over any real module `E` without contraction or completeness hypotheses. -/
def explicitStep (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) : E :=
  T.stageOut f h y₀ (T.explicitStages f h y₀)

/-- Definitional unfolding of `ButcherTableau.explicitStep`. -/
lemma explicitStep_def (T : ButcherTableau s) (f : E → E) (h : ℝ) :
    T.explicitStep f h = fun y₀ ↦ T.stageOut f h y₀ (T.explicitStages f h y₀) := rfl

/-- Evaluation formula for `ButcherTableau.explicitStep`. -/
lemma explicitStep_apply (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) :
    T.explicitStep f h y₀ = T.stageOut f h y₀ (T.explicitStages f h y₀) := rfl

/-- Expanded weighted sum formula for `ButcherTableau.explicitStep`. -/
theorem explicitStep_eq_add_smul (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) :
    T.explicitStep f h y₀ = y₀ + h • ∑ i : Fin s, T.weights i • f (T.explicitStages f h y₀ i) :=
  T.stageOut_apply f h y₀ (T.explicitStages f h y₀)

/-- At zero step size `h = 0`, `ButcherTableau.explicitStep` returns `y₀`. -/
@[simp, grind =] lemma explicitStep_zero_step (T : ButcherTableau s) (f : E → E) (y₀ : E) :
    T.explicitStep f 0 y₀ = y₀ := by
  rw [explicitStep_eq_add_smul, zero_smul, add_zero]

/-- Congruence of `ButcherTableau.explicitStep` under strict lower-triangular matrix, weight, and
vector-field agreement. -/
theorem explicitStep_congr {T₁ T₂ : ButcherTableau s} {f₁ f₂ : E → E} (h : ℝ) (y₀ : E)
    (hA : ∀ i j : Fin s, j.val < i.val → T₁.matrix i j = T₂.matrix i j)
    (hb : T₁.weights = T₂.weights) (hf : ∀ y : E, f₁ y = f₂ y) :
    T₁.explicitStep f₁ h y₀ = T₂.explicitStep f₂ h y₀ := by
  rw [explicitStep_apply, explicitStep_apply, stageOut_apply, stageOut_apply,
    explicitStages_congr h y₀ hA hf]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hb, hf]

/-- Variable-step rollout trajectory generated by repeated evaluation of `T.explicitStep f (hs n)`
from initial state `y₀`. -/
def explicitRollout (T : ButcherTableau s) (f : E → E) (hs : ℕ → ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | n + 1 => T.explicitStep f (hs n) (T.explicitRollout f hs y₀ n)

/-- Base step `n = 0` of `ButcherTableau.explicitRollout` equals `y₀`. -/
@[simp, grind =] lemma explicitRollout_zero (T : ButcherTableau s) (f : E → E) (hs : ℕ → ℝ)
    (y₀ : E) : T.explicitRollout f hs y₀ 0 = y₀ := rfl

/-- Recursive step `n + 1` of `ButcherTableau.explicitRollout`. -/
@[simp, grind =] lemma explicitRollout_succ (T : ButcherTableau s) (f : E → E) (hs : ℕ → ℝ)
    (y₀ : E) (n : ℕ) :
    T.explicitRollout f hs y₀ (n + 1) =
      T.explicitStep f (hs n) (T.explicitRollout f hs y₀ n) := rfl

/-- Constant-step `ButcherTableau.explicitRollout` coincides with `Function.iterate` of
`T.explicitStep f h`. -/
theorem explicitRollout_const_step (T : ButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E) (n : ℕ) :
    T.explicitRollout f (fun _ ↦ h) y₀ n = (T.explicitStep f h)^[n] y₀ := by
  induction n with
  | zero => rfl
  | succ m ih => rw [explicitRollout_succ, Function.iterate_succ_apply', ih]

end ExplicitStages

section ExplicitNormed
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unconditional stage Lipschitz stability of `ButcherTableau.explicitStages` for every step size
`h : ℝ` when `f` is `L`-Lipschitz (`0 ≤ L`), requiring neither contraction step bounds nor
`CompleteSpace E`. -/
theorem norm_explicitStages_sub_le (T : ButcherTableau s) {f : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (h : ℝ) (u v : E) (i : Fin s) :
    ‖T.explicitStages f h u i - T.explicitStages f h v i‖ ≤
      (1 + |h| * T.rowSumNorm * L) ^ i.val * ‖u - v‖ := by
  let α : ℝ := |h| * T.rowSumNorm * L
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hL
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k →
      ‖T.explicitStages f h u m - T.explicitStages f h v m‖ ≤ (1 + α) ^ m.val * ‖u - v‖ from
    hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
    · rw [explicitStages_apply, explicitStages_apply, hm0, pow_zero, one_mul]
      simp
    · have hsub_eq : T.explicitStages f h u m - T.explicitStages f h v m =
          (u - v) + h • ∑ j : Fin s, if j.val < m.val then
            T.matrix m j • (f (T.explicitStages f h u j) - f (T.explicitStages f h v j))
          else 0 := by
        rw [explicitStages_apply, explicitStages_apply, add_sub_add_comm, ← smul_sub,
          ← Finset.sum_sub_distrib]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.val < m.val <;> simp [hj, smul_sub]
      have hterm_le : ∀ j : Fin s,
          ‖if j.val < m.val then
              T.matrix m j • (f (T.explicitStages f h u j) - f (T.explicitStages f h v j))
            else 0‖ ≤
            |T.matrix m j| * (L * ((1 + α) ^ (m.val - 1) * ‖u - v‖)) := fun j ↦ by
        by_cases hj : j.val < m.val
        · rw [ite_eq_left hj, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hL))
            (abs_nonneg _)
          have hpow_le : (1 + α) ^ j.val ≤ (1 + α) ^ (m.val - 1) :=
            pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt hj)
          exact (ih j.val (hm ▸ hj) j rfl).trans
            (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
        · rw [ite_eq_right hj, norm_zero]
          exact mul_nonneg (abs_nonneg _)
            (mul_nonneg hL (mul_nonneg (by positivity) (norm_nonneg _)))
      have hsum_le : ‖∑ j : Fin s, if j.val < m.val then
              T.matrix m j • (f (T.explicitStages f h u j) - f (T.explicitStages f h v j))
            else 0‖ ≤ T.rowSumNorm * (L * ((1 + α) ^ (m.val - 1) * ‖u - v‖)) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm_le j).trans ?_)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm m)
          (mul_nonneg hL (mul_nonneg (by positivity) (norm_nonneg _)))
      have htri := hsub_eq ▸ norm_add_le (u - v) (h • ∑ j : Fin s, if j.val < m.val then
        T.matrix m j • (f (T.explicitStages f h u j) - f (T.explicitStages f h v j)) else 0)
      rw [norm_smul, Real.norm_eq_abs] at htri
      have hm_succ : (1 + α) ^ m.val = (1 + α) ^ (m.val - 1) * (1 + α) := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      have hone_le : 1 ≤ (1 + α) ^ (m.val - 1) := one_le_pow₀ (by linarith)
      have hbound : ‖u - v‖ + |h| * (T.rowSumNorm * (L * ((1 + α) ^ (m.val - 1) * ‖u - v‖))) ≤
          (1 + α) ^ m.val * ‖u - v‖ := by
        rw [hm_succ]
        have hstep : ‖u - v‖ + α * ((1 + α) ^ (m.val - 1) * ‖u - v‖) ≤
            (1 + α) ^ (m.val - 1) * (1 + α) * ‖u - v‖ := by
          have h1 : ‖u - v‖ ≤ (1 + α) ^ (m.val - 1) * ‖u - v‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hone_le
          linarith
        calc
          ‖u - v‖ + |h| * (T.rowSumNorm * (L * ((1 + α) ^ (m.val - 1) * ‖u - v‖)))
              = ‖u - v‖ + α * ((1 + α) ^ (m.val - 1) * ‖u - v‖) := by dsimp only [α]; ring
          _ ≤ (1 + α) ^ (m.val - 1) * (1 + α) * ‖u - v‖ := hstep
      exact htri.trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg h))).trans hbound)

/-- Unconditional Lipschitz increment constant for `T.explicitStep f` on `(0, h₀]` when `f` is
`L`-Lipschitz (`0 ≤ L`), requiring neither contraction step bounds nor `CompleteSpace E`. -/
theorem hasLipschitzIncrement_explicitStep (T : ButcherTableau s) {f : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (h₀ : ℝ) :
    HasLipschitzIncrement (T.explicitStep f) h₀
      (T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1)) := by
  intro h hh u v
  have hh_pos : 0 < h := hh.1
  have hh_le : h ≤ h₀ := hh.2
  rw [oneStepIncrement_of_ne_zero _ hh_pos.ne', oneStepIncrement_of_ne_zero _ hh_pos.ne',
    explicitStep_eq_add_smul, explicitStep_eq_add_smul]
  have hinc : ∀ w : E,
      h⁻¹ • (w + h • (∑ i : Fin s, T.weights i • f (T.explicitStages f h w i)) - w) =
        ∑ i : Fin s, T.weights i • f (T.explicitStages f h w i) := fun w ↦ by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
  rw [hinc u, hinc v, ← Finset.sum_sub_distrib]
  have hTL : 0 ≤ T.rowSumNorm * L := mul_nonneg T.rowSumNorm_nonneg hL
  have hα_prod_nn : 0 ≤ |h| * T.rowSumNorm * L := mul_nonneg (mul_nonneg (abs_nonneg h)
    T.rowSumNorm_nonneg) hL
  have hα_le : 1 + |h| * T.rowSumNorm * L ≤ 1 + h₀ * T.rowSumNorm * L := by
    rw [abs_of_pos hh_pos, mul_assoc h, mul_assoc h₀]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hh_le hTL)
  have hα_nn : 0 ≤ 1 + |h| * T.rowSumNorm * L := add_nonneg zero_le_one hα_prod_nn
  calc
    ‖∑ i : Fin s, (T.weights i • f (T.explicitStages f h u i) -
        T.weights i • f (T.explicitStages f h v i))‖
        ≤ ∑ i : Fin s, ‖T.weights i •
            (f (T.explicitStages f h u i) - f (T.explicitStages f h v i))‖ := by
          refine (norm_sum_le _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_sub]
    _ = ∑ i : Fin s, |T.weights i| *
          ‖f (T.explicitStages f h u i) - f (T.explicitStages f h v i)‖ := by simp [norm_smul]
    _ ≤ ∑ i : Fin s, |T.weights i| *
          (L * ((1 + h₀ * T.rowSumNorm * L) ^ (s - 1) * ‖u - v‖)) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
        refine (T.norm_explicitStages_sub_le hL hf h u v i).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (pow_le_pow_left₀ hα_nn hα_le i.val).trans
          (pow_le_pow_right₀ (by linarith [hα_prod_nn, hα_le]) (Nat.le_pred_of_lt i.isLt))
    _ = T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1) * ‖u - v‖ := by
        rw [← Finset.sum_mul, weightNorm_def]; ring

end ExplicitNormed

section ExplicitBanach
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- When `T` is explicit and `|h| * T.rowSumNorm * L ≤ θ < 1`, the Banach contraction fixed
point `T.stages` coincides with `T.explicitStages`. -/
theorem stages_eq_explicitStages {T : ButcherTableau s} (hT : T.IsExplicit)
    {f : E → E} {L θ h : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ) (y₀ : E) :
    T.stages hf hL hθ hh y₀ = T.explicitStages f h y₀ :=
  T.eq_explicitStages_of_isStageSolution hT (T.isStageSolution_stages hf hL hθ hh y₀)

/-- When `T` is explicit and `|h| * T.rowSumNorm * L ≤ θ < 1`, the contraction Runge–Kutta step
`T.rkStep` equals `T.explicitStep`. -/
theorem rkStep_eq_explicitStep {T : ButcherTableau s} (hT : T.IsExplicit)
    {f : E → E} {L θ h : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ) (y₀ : E) :
    T.rkStep hf hL hθ hh y₀ = T.explicitStep f h y₀ := by
  change T.stageOut f h y₀ (T.stages hf hL hθ hh y₀) = T.stageOut f h y₀ (T.explicitStages f h y₀)
  rw [T.stages_eq_explicitStages hT hf hL hθ hh y₀]

end ExplicitBanach

end ButcherTableau

/-! ### Classical Two-Stage Explicit Heun Butcher Tableau -/

section HeunTableau

/-- The classical 2-stage explicit Heun (improved Euler / RK2) Butcher tableau with
`A = [[0, 0], [1, 0]]`, `b = (1 / 2, 1 / 2)`, and `c = (0, 1)`. -/
noncomputable def heunTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 | _, _ => 0
  weights := fun _ ↦ 1 / 2
  nodes := fun i ↦ match i.val with | 0 => 0 | _ => 1

/-- Definitional unfolding of `heunTableau`. -/
lemma heunTableau_def : heunTableau =
    ⟨Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 | _, _ => 0,
      fun _ ↦ 1 / 2, fun i ↦ match i.val with | 0 => 0 | _ => 1⟩ := rfl

/-- Upper-triangular entries `i ≤ j` of `heunTableau.matrix` vanish. -/
@[simp, grind =] lemma heunTableau_matrix_of_le {i j : Fin 2} (hij : i ≤ j) :
    heunTableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [heunTableau]

/-- Subdiagonal matrix entry `a_{10} = 1` of `heunTableau`. -/
@[simp, grind =] lemma heunTableau_matrix_one_zero : heunTableau.matrix 1 0 = 1 := rfl

/-- Quadrature weight formula `b_i = 1 / 2` for `heunTableau`. -/
@[simp, grind =] lemma heunTableau_weights_apply (i : Fin 2) : heunTableau.weights i = 1 / 2 := rfl

/-- First stage node `c_0 = 0` of `heunTableau`. -/
@[simp, grind =] lemma heunTableau_nodes_zero : heunTableau.nodes 0 = 0 := rfl

/-- Second stage node `c_1 = 1` of `heunTableau`. -/
@[simp, grind =] lemma heunTableau_nodes_one : heunTableau.nodes 1 = 1 := rfl

/-- The row-sum matrix norm of `heunTableau` is `1`. -/
@[simp, grind =] lemma heunTableau_rowSumNorm : heunTableau.rowSumNorm = 1 := by
  rw [ButcherTableau.rowSumNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖heunTableau.matrix i j‖₊) = 1 := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · rw [Fin.sum_univ_two]
      fin_cases i <;> simp
    · have hmem : (1 : NNReal) ≤ Finset.univ.sup
          (fun i : Fin 2 ↦ ∑ j : Fin 2, ‖heunTableau.matrix i j‖₊) := by
        simp [Fin.sum_univ_two]
      exact hmem
  rw [hsup, NNReal.coe_one]

/-- The weight $\ell^1$-norm of `heunTableau` is `1`. -/
@[simp, grind =] lemma heunTableau_weightNorm : heunTableau.weightNorm = 1 := by
  rw [ButcherTableau.weightNorm_def, Fin.sum_univ_two]
  norm_num

/-- The explicit Heun tableau is node-consistent. -/
theorem heunTableau_isNodeConsistent : heunTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp

/-- The explicit Heun tableau is explicit. -/
theorem heunTableau_isExplicit : heunTableau.IsExplicit :=
  fun _ _ hij ↦ heunTableau_matrix_of_le hij

/-- The explicit Heun tableau satisfies the order-1 Butcher condition. -/
theorem heunTableau_isOrderOne : heunTableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]
  norm_num

/-- The explicit Heun tableau satisfies the order-2 Butcher conditions. -/
theorem heunTableau_isOrderTwo : heunTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]
  norm_num [Fin.sum_univ_two]

/-- The explicit Heun tableau violates the order-3 Butcher conditions. -/
theorem not_heunTableau_isOrderThree : ¬ heunTableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]
  norm_num [Fin.sum_univ_two]

/-- Determinant of the Heun stability pencil: `det(I_2 - z A_ℂ) = 1` for all `z : ℂ`. -/
theorem det_heunTableau_stabilityPencil (z : ℂ) : (heunTableau.stabilityPencil z).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [ButcherTableau.stabilityPencil_apply]

/-- Explicit quadratic stability polynomial `R(z) = 1 + z + z ^ 2 / 2` for `heunTableau`. -/
theorem heunTableau_stabilityFunction (z : ℂ) :
    heunTableau.stabilityFunction z = 1 + z + z ^ 2 / 2 := by
  have hdet : (heunTableau.stabilityPencil z).det ≠ 0 := by
    rw [det_heunTableau_stabilityPencil]
    exact one_ne_zero
  rw [heunTableau.stabilityFunction_eq_det_div hdet, det_heunTableau_stabilityPencil, div_one,
    Matrix.det_fin_two]
  simp [ButcherTableau.stabilityPencil_apply, ButcherTableau.complexWeights_apply]
  ring

/-- The explicit Heun tableau is NOT $A$-stable (`|R(-3)| = 5 / 2 > 1` on `Re(-3) ≤ 0`). -/
theorem not_heunTableau_isAStable : ¬ heunTableau.IsAStable := by
  rw [ButcherTableau.isAStable_iff]
  intro hA
  have h3 := (hA (-3) (by simp)).2
  rw [heunTableau_stabilityFunction] at h3
  norm_num at h3

/-- Top-left Burrage–Butcher matrix entry `M_{00} = -1 / 4` of `heunTableau`. -/
theorem heunTableau_burrageButcherMatrix_zero_zero :
    heunTableau.burrageButcherMatrix 0 0 = -1 / 4 := by
  rw [ButcherTableau.burrageButcherMatrix_apply]
  norm_num

/-- The explicit Heun tableau is NOT algebraically stable (`M_{00} = -1 / 4 < 0`). -/
theorem not_heunTableau_isAlgebraicallyStable : ¬ heunTableau.IsAlgebraicallyStable := by
  rw [ButcherTableau.isAlgebraicallyStable_iff]
  intro hAlg
  have h00 := hAlg.2.dotProduct_mulVec_nonneg (Pi.single 0 1)
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Pi.single_apply,
    Fin.isValue] at h00
  norm_num [heunTableau_burrageButcherMatrix_zero_zero] at h00

/-- The explicit Heun tableau is NOT a symplectic tableau (`M_{00} = -1 / 4 ≠ 0`). -/
theorem not_heunTableau_isSymplecticTableau : ¬ heunTableau.IsSymplecticTableau := by
  rw [ButcherTableau.isSymplecticTableau_iff_forall]
  intro hSymp
  have h00 := hSymp 0 0
  simp only [heunTableau_weights_apply, heunTableau_matrix_of_le (le_refl (0 : Fin 2)), mul_zero,
    add_zero, zero_sub] at h00
  norm_num at h00

end HeunTableau

/-! ### Direct Heun Step Map, Tableau Identification, and Lipschitz Increment -/

section HeunStepAlgebraic
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Direct closed-form explicit Heun (improved Euler / trapezoidal predictor-corrector) step map
`y₀ + (h / 2) • (f y₀ + f (y₀ + h • f y₀))` on any real module `E`. -/
noncomputable def heunStep (f : E → E) (h : ℝ) (y₀ : E) : E :=
  y₀ + (h / 2) • (f y₀ + f (y₀ + h • f y₀))

/-- Definitional unfolding of `heunStep`. -/
lemma heunStep_def (f : E → E) (h : ℝ) :
    heunStep f h = fun y₀ ↦ y₀ + (h / 2) • (f y₀ + f (y₀ + h • f y₀)) := rfl

/-- Evaluation formula for `heunStep`. -/
@[simp, grind =] lemma heunStep_apply (f : E → E) (h : ℝ) (y₀ : E) :
    heunStep f h y₀ = y₀ + (h / 2) • (f y₀ + f (y₀ + h • f y₀)) := rfl

/-- First explicit Heun stage `Y₀ = y₀`. -/
lemma heunTableau_explicitStages_zero (f : E → E) (h : ℝ) (y₀ : E) :
    heunTableau.explicitStages f h y₀ 0 = y₀ :=
  heunTableau.explicitStages_zero f h y₀

/-- Second explicit Heun stage `Y₁ = y₀ + h • f y₀`. -/
@[simp, grind =] lemma heunTableau_explicitStages_one (f : E → E) (h : ℝ) (y₀ : E) :
    heunTableau.explicitStages f h y₀ 1 = y₀ + h • f y₀ := by
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_two]
  simp

/-- The explicit Butcher step `heunTableau.explicitStep f h y₀` coincides with `heunStep f h y₀`
over every real module `E`. -/
theorem heunTableau_explicitStep_eq_heunStep (f : E → E) (h : ℝ) (y₀ : E) :
    heunTableau.explicitStep f h y₀ = heunStep f h y₀ := by
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_two, heunStep_apply]
  simp only [Fin.isValue, heunTableau_weights_apply, heunTableau_explicitStages_zero,
    heunTableau_explicitStages_one, ← smul_add, smul_smul]
  rw [show h * (1 / 2 : ℝ) = h / 2 by ring]

/-- Characterization of stage solutions of `heunTableau` over any real module `E`. -/
theorem isStageSolution_heunTableau_iff (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin 2 → E) :
    heunTableau.IsStageSolution f h y₀ Y ↔ Y 0 = y₀ ∧ Y 1 = y₀ + h • f y₀ := by
  refine ⟨fun hY ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have hEq := heunTableau.eq_explicitStages_of_isStageSolution heunTableau_isExplicit hY
    rw [hEq]
    exact ⟨heunTableau_explicitStages_zero f h y₀, heunTableau_explicitStages_one f h y₀⟩
  · have hEq : Y = heunTableau.explicitStages f h y₀ := by
      ext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    rw [hEq]
    exact heunTableau.isStageSolution_explicitStages heunTableau_isExplicit f h y₀

end HeunStepAlgebraic

section HeunStepGroup
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Increment evaluation of `heunStep f` at nonzero step size `h ≠ 0`. -/
lemma oneStepIncrement_heunStep_of_ne_zero (f : E → E) {h : ℝ} (hh : h ≠ 0) (y₀ : E) :
    oneStepIncrement (heunStep f) h y₀ = (1 / 2 : ℝ) • (f y₀ + f (y₀ + h • f y₀)) := by
  rw [oneStepIncrement_of_ne_zero _ hh, heunStep_apply, add_sub_cancel_left, smul_smul,
    show h⁻¹ * (h / 2) = 1 / 2 by field_simp]

end HeunStepGroup

section HeunStepNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a Banach space `E`, when `|h| * heunTableau.rowSumNorm * L ≤ θ < 1`, `heunStep f h y₀`
coincides with the contraction Runge–Kutta step `heunTableau.rkStep`. -/
theorem heunStep_eq_rkStep [CompleteSpace E] {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * heunTableau.rowSumNorm * L ≤ θ) (y₀ : E) :
    heunStep f h y₀ = heunTableau.rkStep hf hL hθ hh y₀ := by
  rw [← heunTableau_explicitStep_eq_heunStep,
    heunTableau.rkStep_eq_explicitStep heunTableau_isExplicit hf hL hθ hh y₀]

/-- Sharp Lipschitz increment bound for `heunStep f`: if `f` is `L`-Lipschitz (`0 ≤ L`), then
`heunStep f` has Lipschitz increment constant `L + h₀ * L ^ 2 / 2` on `(0, h₀]`. -/
theorem heun_hasLipschitzIncrement {f : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (h₀ : ℝ) :
    HasLipschitzIncrement (heunStep f) h₀ (L + h₀ * L ^ 2 / 2) := by
  intro h hh u v
  have hh_pos : 0 < h := hh.1
  have hh_le : h ≤ h₀ := hh.2
  rw [oneStepIncrement_heunStep_of_ne_zero f hh_pos.ne',
    oneStepIncrement_heunStep_of_ne_zero f hh_pos.ne', ← smul_sub]
  have hpred : ‖(u + h • f u) - (v + h • f v)‖ ≤ (1 + h * L) * ‖u - v‖ := by
    have hsplit : (u + h • f u) - (v + h • f v) = (u - v) + h • (f u - f v) := by
      rw [smul_sub]; abel
    have hnorm := hsplit ▸ norm_add_le (u - v) (h • (f u - f v))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos] at hnorm
    linarith [mul_le_mul_of_nonneg_left (hf u v) hh_pos.le]
  have hdiff : ‖(f u + f (u + h • f u)) - (f v + f (v + h • f v))‖ ≤
      (2 * L + h * L ^ 2) * ‖u - v‖ := by
    have hsplit : (f u + f (u + h • f u)) - (f v + f (v + h • f v)) =
        (f u - f v) + (f (u + h • f u) - f (v + h • f v)) := by abel
    have hnorm := hsplit ▸ norm_add_le (f u - f v) (f (u + h • f u) - f (v + h • f v))
    have h2 : ‖f (u + h • f u) - f (v + h • f v)‖ ≤ L * ((1 + h * L) * ‖u - v‖) :=
      (hf _ _).trans (mul_le_mul_of_nonneg_left hpred hL)
    linarith [hf u v, show L * ‖u - v‖ + L * ((1 + h * L) * ‖u - v‖) =
      (2 * L + h * L ^ 2) * ‖u - v‖ by ring]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : (1 / 2 : ℝ) * ((2 * L + h * L ^ 2) * ‖u - v‖) = (L + h * L ^ 2 / 2) * ‖u - v‖ := by
    ring
  have h2 : L + h * L ^ 2 / 2 ≤ L + h₀ * L ^ 2 / 2 := by
    have hsq : 0 ≤ L ^ 2 / 2 := by positivity
    linarith [mul_le_mul_of_nonneg_right hh_le hsq]
  exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans
    (h1 ▸ mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

end HeunStepNormed

/-! ### Sharp Third-Order Local Error and Global Convergence of Heun's Method -/

section HeunConvergence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_le_of_hasDerivWithinAt_le {G G' : ℝ → E} {B B' : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG : ∀ u ∈ Set.Icc 0 b, HasDerivWithinAt G (G' u) (Set.Icc 0 b) u)
    (hB : ∀ u, HasDerivAt B (B' u) u)
    (hbound : ∀ u ∈ Set.Ico 0 b, ‖G' u‖ ≤ B' u) : ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hG0, hB0]) hB hbound ⟨hb, le_rfl⟩

private lemma hasDerivWithinAt_iteratedDerivWithin_of_lt {y : ℝ → E} {h : ℝ} {k : ℕ}
    (hh : 0 < h) (hk : (k : WithTop ℕ∞) < 3) (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    {t : ℝ} (ht : t ∈ Set.Icc 0 h) :
    HasDerivWithinAt (iteratedDerivWithin k y (Set.Icc 0 h))
      (iteratedDerivWithin (k + 1) y (Set.Icc 0 h) t) (Set.Icc 0 h) t := by
  rw [iteratedDerivWithin_succ]
  exact (hy.differentiableOn_iteratedDerivWithin hk (uniqueDiffOn_Icc hh) t ht).hasDerivWithinAt

private lemma hasDerivWithinAt_iterated_sub {y : ℝ → E} {h u : ℝ} {k : ℕ} (hh : 0 < h)
    (hk : (k : WithTop ℕ∞) < 3) (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    (hu : u ∈ Set.Icc 0 h) :
    HasDerivWithinAt (fun s ↦ iteratedDerivWithin k y (Set.Icc 0 h) (h - s))
      ((-1 : ℝ) • iteratedDerivWithin (k + 1) y (Set.Icc 0 h) (h - u)) (Set.Icc 0 h) u :=
  have hm : Set.MapsTo (fun s : ℝ ↦ h - s) (Set.Icc 0 h) (Set.Icc 0 h) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  (hasDerivWithinAt_iteratedDerivWithin_of_lt hh hk hy (hm hu)).scomp u
    (by simpa using (hasDerivWithinAt_id u (Set.Icc 0 h)).const_sub h) hm

private lemma norm_euler_quad_remainder_le {y : ℝ → E} {h M₂ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂) :
    ‖y 0 + h • iteratedDerivWithin 1 y (Set.Icc 0 h) 0 - y h‖ ≤ M₂ / 2 * h ^ 2 := by
  let y1 := iteratedDerivWithin 1 y (Set.Icc 0 h)
  let y2 := iteratedDerivWithin 2 y (Set.Icc 0 h)
  let G : ℝ → E := fun u ↦ y (h - u) + u • y1 (h - u) - y h
  have hres := norm_le_of_hasDerivWithinAt_le (G := G) (G' := fun u ↦ -(u • y2 (h - u)))
    (B := fun u ↦ M₂ * u ^ 2 / 2) (B' := fun u ↦ M₂ * u) (b := h) hh.le
    (by simp [G]) (by simp)
    (fun u hu ↦ by
      have h0 : HasDerivWithinAt (fun s ↦ y (h - s)) ((-1 : ℝ) • y1 (h - u)) (Set.Icc 0 h) u := by
        simpa [y1] using hasDerivWithinAt_iterated_sub (k := 0) hh (by norm_num) hy hu
      have h1 := hasDerivWithinAt_iterated_sub (k := 1) hh (by norm_num) hy hu
      exact ((h0.add ((hasDerivWithinAt_id u _).smul h1)).sub_const (y h)).congr_deriv
        (by dsimp only [y1, y2, id]; module))
    (fun u ↦ (((hasDerivAt_pow 2 u).const_mul M₂).div_const 2).congr_deriv (by ring))
    (fun u hu ↦ by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1, mul_comm M₂ u]
      exact mul_le_mul_of_nonneg_left (hM₂ (h - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩) hu.1)
  have heq : y 0 + h • y1 0 - y h = G h := by simp [G]
  rw [heq]
  exact hres.trans_eq (by ring)

private lemma norm_trapezoidal_cubic_remainder_le {y : ℝ → E} {h M₃ : ℝ} (hh : 0 < h)
    (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    (hM₃ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 3 y (Set.Icc 0 h) t‖ ≤ M₃) :
    ‖y 0 + (h / 2) • (iteratedDerivWithin 1 y (Set.Icc 0 h) 0 +
        iteratedDerivWithin 1 y (Set.Icc 0 h) h) - y h‖ ≤ M₃ / 12 * h ^ 3 := by
  let y1 := iteratedDerivWithin 1 y (Set.Icc 0 h)
  let y2 := iteratedDerivWithin 2 y (Set.Icc 0 h)
  let y3 := iteratedDerivWithin 3 y (Set.Icc 0 h)
  let Φ : ℝ → E := fun u ↦
    -y u + (u - h / 2) • y1 u + (u * (h - u) / 2) • y2 u + y 0 + (h / 2) • y1 0
  have hres := norm_le_of_hasDerivWithinAt_le (G := Φ) (G' := fun u ↦ (u * (h - u) / 2) • y3 u)
    (B := fun u ↦ M₃ * (h * u ^ 2 / 4 - u ^ 3 / 6))
    (B' := fun u ↦ M₃ * (h * u / 2 - u ^ 2 / 2)) (b := h) hh.le
    (by simp [Φ]) (by simp)
    (fun u hu ↦ by
      have hy0 : HasDerivWithinAt y (y1 u) (Set.Icc 0 h) u := by
        simpa [y1] using hasDerivWithinAt_iteratedDerivWithin_of_lt (k := 0) hh (by norm_num) hy hu
      have hy1 := hasDerivWithinAt_iteratedDerivWithin_of_lt (k := 1) hh (by norm_num) hy hu
      have hy2 := hasDerivWithinAt_iteratedDerivWithin_of_lt (k := 2) hh (by norm_num) hy hu
      have hc1 : HasDerivWithinAt (fun s : ℝ ↦ s - h / 2) 1 (Set.Icc 0 h) u :=
        (hasDerivWithinAt_id u _).sub_const (h / 2)
      have hc2 : HasDerivWithinAt (fun s : ℝ ↦ s * (h - s) / 2) (h / 2 - u) (Set.Icc 0 h) u :=
        (((hasDerivWithinAt_id u _).fun_mul
          ((hasDerivWithinAt_const u _ h).fun_sub (hasDerivWithinAt_id u _))).div_const
          2).congr_deriv (by dsimp only [id]; ring)
      exact ((((hy0.neg.fun_add (hc1.fun_smul hy1)).fun_add (hc2.fun_smul hy2)).add_const
        (y 0)).add_const ((h / 2) • y1 0)).congr_deriv (by dsimp only [y1, y2, y3]; module))
    (fun u ↦ ((((hasDerivAt_pow 2 u).const_mul h).div_const 4).sub
      ((hasDerivAt_pow 3 u).div_const 6)).const_mul M₃ |>.congr_deriv (by ring))
    (fun u hu ↦ by
      have hquad_nn : 0 ≤ u * (h - u) / 2 :=
        div_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2.le)) zero_le_two
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hquad_nn]
      exact (mul_le_mul_of_nonneg_left (hM₃ u (Set.Ico_subset_Icc_self hu)) hquad_nn).trans_eq
        (by ring))
  have heq : y 0 + (h / 2) • (y1 0 + y1 h) - y h = Φ h := by
    simp only [Φ, sub_self, mul_zero, zero_div, zero_smul, add_zero]
    rw [show h - h / 2 = h / 2 by ring]
    module
  rw [heq]
  exact hres.trans_eq (by ring)

/-- Sharp third-order local truncation error for `heunStep f`: along any `C^3` solution `y` of
`y' = f ∘ y` on `[0, h]` (`0 < h`) with `‖y''‖ ≤ M₂` and `‖y'''‖ ≤ M₃` and `L`-Lipschitz `f`
(`0 ≤ L`), `‖heunStep f h (y 0) - y h‖ ≤ (L * M₂ / 4 + M₃ / 12) * h ^ 3`. -/
theorem norm_heunStep_local_error_le {f : E → E} {y : ℝ → E} {L h M₂ M₃ : ℝ}
    (hh : 0 < h) (hL : 0 ≤ L) (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hy : ContDiffOn ℝ 3 y (Set.Icc 0 h))
    (hy_ode : ∀ t ∈ Set.Icc 0 h, HasDerivWithinAt y (f (y t)) (Set.Icc 0 h) t)
    (hM₂ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 2 y (Set.Icc 0 h) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc 0 h, ‖iteratedDerivWithin 3 y (Set.Icc 0 h) t‖ ≤ M₃) :
    ‖heunStep f h (y 0) - y h‖ ≤ (L * M₂ / 4 + M₃ / 12) * h ^ 3 := by
  have hy1_eq : ∀ t ∈ Set.Icc 0 h, iteratedDerivWithin 1 y (Set.Icc 0 h) t = f (y t) :=
    fun t ht ↦ by
      rw [iteratedDerivWithin_one]
      exact (hy_ode t ht).derivWithin (uniqueDiffOn_Icc hh t ht)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh.le⟩
  have hh_mem : h ∈ Set.Icc 0 h := ⟨hh.le, le_rfl⟩
  have hy1_0 : iteratedDerivWithin 1 y (Set.Icc 0 h) 0 = f (y 0) := hy1_eq 0 h0_mem
  have hy1_h : iteratedDerivWithin 1 y (Set.Icc 0 h) h = f (y h) := hy1_eq h hh_mem
  have heuler : ‖y 0 + h • f (y 0) - y h‖ ≤ M₂ / 2 * h ^ 2 := by
    simpa [hy1_0] using norm_euler_quad_remainder_le hh hy hM₂
  have htrap : ‖y 0 + (h / 2) • (f (y 0) + f (y h)) - y h‖ ≤ M₃ / 12 * h ^ 3 := by
    simpa [hy1_0, hy1_h] using norm_trapezoidal_cubic_remainder_le hh hy hM₃
  have hsplit : heunStep f h (y 0) - y h =
      (h / 2) • (f (y 0 + h • f (y 0)) - f (y h)) +
        (y 0 + (h / 2) • (f (y 0) + f (y h)) - y h) := by
    rw [heunStep_apply, smul_sub, smul_add, smul_add]
    abel
  have hnorm := hsplit ▸ norm_add_le ((h / 2) • (f (y 0 + h • f (y 0)) - f (y h)))
    (y 0 + (h / 2) • (f (y 0) + f (y h)) - y h)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hnorm
  have hpred_err : (h / 2) * ‖f (y 0 + h • f (y 0)) - f (y h)‖ ≤ (L * M₂ / 4) * h ^ 3 := by
    have hfl := (hf (y 0 + h • f (y 0)) (y h)).trans (mul_le_mul_of_nonneg_left heuler hL)
    exact (mul_le_mul_of_nonneg_left hfl (by positivity)).trans_eq (by ring)
  linarith

section Complete
variable [CompleteSpace E]

/-- Second-order global convergence bound for `heunStep f` along `TauCeti.flowOfLipschitz`:
if `f` is `K`-Lipschitz and `C^3`, with `‖y''‖ ≤ M₂` and `‖y'''‖ ≤ M₃` along the orbit
`y(t) = φ_t(x₀)` on `[0, T]`, then for all `h ∈ (0, h₀]` and `n h ≤ T`,
`‖(heunStep f h)^[n] y₀ - φ_{n h}(x₀)‖ ≤ exp(Λ n h) ‖y₀ - x₀‖ + C_loc h^2 ψ_Λ(n h)`. -/
theorem norm_heunStep_iterate_sub_flowOfLipschitz_le {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ 3 f) {h₀ T M₂ M₃ h : ℝ} {n : ℕ}
    (y₀ x₀ : E)
    (hM₂ : ∀ t ∈ Set.Icc 0 T,
      ‖iteratedDeriv 2 (fun s ↦ TauCeti.flowOfLipschitz f hf s x₀) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc 0 T,
      ‖iteratedDeriv 3 (fun s ↦ TauCeti.flowOfLipschitz f hf s x₀) t‖ ≤ M₃)
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T) :
    let Λ : ℝ := (K : ℝ) + h₀ * (K : ℝ) ^ 2 / 2
    ‖(heunStep f h)^[n] y₀ - TauCeti.flowOfLipschitz f hf (n * h) x₀‖ ≤
      Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ +
        ((K : ℝ) * M₂ / 4 + M₃ / 12) * h ^ 2 * gronwallEnvelope Λ (n * h) := by
  intro Λ
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hh.1.le).trans hnT
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_nn⟩
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 h0T)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 h0T)
  have hh₀_nn : 0 ≤ h₀ := hh.1.le.trans hh.2
  have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hC_nn : 0 ≤ (K : ℝ) * M₂ / 4 + M₃ / 12 := by positivity
  have hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ by
    simpa [dist_eq_norm] using hf.dist_le_mul u v
  have hflow_cd : ContDiff ℝ 3 (Function.uncurry (TauCeti.flowOfLipschitz f hf)) :=
    TauCeti.contDiff_flowOfLipschitz 2 f hf (by exact_mod_cast hf_cd)
  have horb_cd : ContDiff ℝ 3 (fun s ↦ TauCeti.flowOfLipschitz f hf s x₀) :=
    hflow_cd.comp (contDiff_id.prodMk contDiff_const)
  refine norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope hf y₀ x₀
    (heun_hasLipschitzIncrement K.coe_nonneg hf_lip h₀) hΛ_nn hC_nn (fun τ hτ t ht ↦ ?_) hh hnT
  let z : ℝ → E := fun s ↦ TauCeti.flowOfLipschitz f hf s (TauCeti.flowOfLipschitz f hf t x₀)
  have hz_eq : z = fun s ↦ TauCeti.flowOfLipschitz f hf (s + t) x₀ := by
    ext s; dsimp only [z]; rw [Flow.map_add]
  have hz_cd : ContDiff ℝ 3 z := by
    rw [hz_eq]
    exact horb_cd.comp (contDiff_id.add contDiff_const)
  have hz_ode : ∀ s ∈ Set.Icc 0 τ, HasDerivWithinAt z (f (z s)) (Set.Icc 0 τ) s := fun s _ ↦
    (TauCeti.hasDerivAt_flowOfLipschitz hf (TauCeti.flowOfLipschitz f hf t x₀) s).hasDerivWithinAt
  have hiter_eq : ∀ (k : ℕ), (k : WithTop ℕ∞) ≤ 3 → ∀ s ∈ Set.Icc 0 τ,
      iteratedDerivWithin k z (Set.Icc 0 τ) s =
        iteratedDeriv k (fun u ↦ TauCeti.flowOfLipschitz f hf u x₀) (s + t) := fun k hk s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ.1)
      (hz_cd.contDiffAt.of_le hk) hs, hz_eq]
    exact congrFun (iteratedDeriv_comp_add_const k (fun u ↦ TauCeti.flowOfLipschitz f hf u x₀) t) s
  have hz0 : z 0 = TauCeti.flowOfLipschitz f hf t x₀ := by
    dsimp only [z]; rw [Flow.map_zero_apply]
  have hzτ : TauCeti.flowOfLipschitz f hf τ (TauCeti.flowOfLipschitz f hf t x₀) = z τ := rfl
  rw [localTruncationDefect_apply, hzτ, ← hz0]
  refine norm_heunStep_local_error_le hτ.1 K.coe_nonneg hf_lip hz_cd.contDiffOn hz_ode
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [hiter_eq 2 (by norm_num) s hs]
    exact hM₂ (s + t) ⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2]⟩
  · rw [hiter_eq 3 (by norm_num) s hs]
    exact hM₃ (s + t) ⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2]⟩

/-- Uniform $O(h^2)$ global convergence for `heunStep f` along `TauCeti.flowOfLipschitz` for any
globally `K`-Lipschitz `C^3` vector field `f` and compact horizon `[0, T]`, deriving derivative
bounds from compactness. -/
theorem exists_heunStep_iterate_sub_flowOfLipschitz_le {f : E → E} {K : NNReal}
    (hf : LipschitzWith K f) (hf_cd : ContDiff ℝ 3 f) (h₀ T : ℝ) (x₀ : E) :
    ∃ C ≥ 0, ∀ {h : ℝ}, h ∈ Set.Ioc 0 h₀ → ∀ (y₀ : E) {n : ℕ}, (n : ℝ) * h ≤ T →
      let Λ : ℝ := (K : ℝ) + h₀ * (K : ℝ) ^ 2 / 2
      ‖(heunStep f h)^[n] y₀ - TauCeti.flowOfLipschitz f hf (n * h) x₀‖ ≤
        Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ + C * h ^ 2 := by
  have hflow_cd : ContDiff ℝ 3 (Function.uncurry (TauCeti.flowOfLipschitz f hf)) :=
    TauCeti.contDiff_flowOfLipschitz 2 f hf (by exact_mod_cast hf_cd)
  have horb_cd : ContDiff ℝ 3 (fun s ↦ TauCeti.flowOfLipschitz f hf s x₀) :=
    hflow_cd.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (horb_cd.continuous_iteratedDeriv 2 (by norm_num)).continuousOn
  obtain ⟨M₃, hM₃⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (horb_cd.continuous_iteratedDeriv 3 (by norm_num)).continuousOn
  let M₂' : ℝ := max M₂ 0
  let M₃' : ℝ := max M₃ 0
  let Λ : ℝ := (K : ℝ) + h₀ * (K : ℝ) ^ 2 / 2
  refine ⟨((K : ℝ) * M₂' / 4 + M₃' / 12) * gronwallEnvelope (max Λ 0) (max T 0), ?_, ?_⟩
  · exact mul_nonneg (by positivity) (gronwallEnvelope_nonneg (le_max_right _ _) (le_max_right _ _))
  · intro h hh y₀ n hnT
    have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hh.1.le).trans hnT
    have hh₀_nn : 0 ≤ h₀ := hh.1.le.trans hh.2
    have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
    have hC_nn : 0 ≤ (K : ℝ) * M₂' / 4 + M₃' / 12 := by positivity
    have hconv := norm_heunStep_iterate_sub_flowOfLipschitz_le (M₂ := M₂') (M₃ := M₃') hf hf_cd
      y₀ x₀ (fun t ht ↦ (hM₂ t ht).trans (le_max_left _ _))
      (fun t ht ↦ (hM₃ t ht).trans (le_max_left _ _)) hh hnT
    have henv_le : gronwallEnvelope Λ (n * h) ≤ gronwallEnvelope (max Λ 0) (max T 0) := by
      rw [max_eq_left hΛ_nn, max_eq_left hT_nn]
      rcases hΛ_nn.eq_or_lt with hΛ0 | hΛ_pos
      · simp [← hΛ0, hnT]
      · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
        refine div_le_div_of_nonneg_right ?_ hΛ_nn
        exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnT hΛ_nn)) 1
    calc
      ‖(heunStep f h)^[n] y₀ - TauCeti.flowOfLipschitz f hf (n * h) x₀‖
          ≤ Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ +
              ((K : ℝ) * M₂' / 4 + M₃' / 12) * h ^ 2 * gronwallEnvelope Λ (n * h) := hconv
      _ ≤ Real.exp (Λ * (n * h)) * ‖y₀ - x₀‖ +
            ((K : ℝ) * M₂' / 4 + M₃' / 12) * gronwallEnvelope (max Λ 0) (max T 0) * h ^ 2 := by
          have hmul : ((K : ℝ) * M₂' / 4 + M₃' / 12) * h ^ 2 * gronwallEnvelope Λ (n * h) ≤
              ((K : ℝ) * M₂' / 4 + M₃' / 12) * gronwallEnvelope (max Λ 0) (max T 0) * h ^ 2 := by
            rw [mul_assoc, mul_comm (h ^ 2), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left henv_le hC_nn) (sq_nonneg h)
          linarith

end Complete

end HeunConvergence

/-! ### Domain-Authentic Order and Stability Separation Witnesses -/

section HeunWitnesses

/-- Separation witness across canonical Butcher tableaus: explicit order 1 (`forwardEulerTableau`),
explicit order 2 non-$A$-stable (`heunTableau`), explicit order 3 (`shuOsherRK3Tableau`), and
implicit order 2 $A$-stable (`implicitMidpointTableau`). -/
theorem exists_explicit_order_separation :
    (forwardEulerTableau.IsExplicit ∧ forwardEulerTableau.IsOrderOne ∧
        ¬ forwardEulerTableau.IsOrderTwo) ∧
      (heunTableau.IsExplicit ∧ heunTableau.IsOrderTwo ∧ ¬ heunTableau.IsOrderThree ∧
        ¬ heunTableau.IsAStable ∧ ¬ heunTableau.IsAlgebraicallyStable) ∧
      (shuOsherRK3Tableau.IsExplicit ∧ shuOsherRK3Tableau.IsOrderThree) ∧
      (¬ implicitMidpointTableau.IsExplicit ∧ implicitMidpointTableau.IsOrderTwo ∧
        implicitMidpointTableau.IsAStable) :=
  ⟨⟨forwardEulerTableau_isExplicit, forwardEulerTableau_isOrderOne,
      not_forwardEulerTableau_isOrderTwo⟩,
    ⟨heunTableau_isExplicit, heunTableau_isOrderTwo, not_heunTableau_isOrderThree,
      not_heunTableau_isAStable, not_heunTableau_isAlgebraicallyStable⟩,
    ⟨shuOsherRK3Tableau_isExplicit, shuOsherRK3Tableau_isOrderThree⟩,
    ⟨not_implicitMidpointTableau_isExplicit, implicitMidpointTableau_isOrderTwo,
      implicitMidpointTableau_isAStable⟩⟩

/-- Closed-form action of `heunStep id h` on the linear vector field `id`:
`heunStep id h y₀ = (1 + h + h ^ 2 / 2) • y₀`. -/
theorem heunStep_id_apply {E : Type*} [AddCommMonoid E] [Module ℝ E] (h : ℝ) (y₀ : E) :
    heunStep id h y₀ = (1 + h + h ^ 2 / 2) • y₀ := by
  rw [heunStep_apply, id_eq, id_eq]
  have h1 : y₀ + h • y₀ = (1 + h) • y₀ := by rw [add_smul, one_smul]
  have h2 : y₀ + (1 + h) • y₀ = (2 + h) • y₀ := by
    rw [show (2 + h : ℝ) = 1 + (1 + h) by ring, add_smul 1 (1 + h) y₀, one_smul]
  rw [h1, h2, smul_smul, show y₀ + (h / 2 * (2 + h)) • y₀ = (1 + h / 2 * (2 + h)) • y₀ by
    rw [add_smul, one_smul]]
  congr 1
  ring

/-- On every nontrivial real vector space `E`, `heunStep id 1` differs from `forwardEulerStep id 1`
at nonzero states. -/
theorem heunStep_id_ne_forwardEulerStep_id {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Nontrivial E] : ∃ y₀ : E, heunStep id 1 y₀ ≠ forwardEulerStep id 1 y₀ := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  refine ⟨y₀, fun hEq ↦ hy₀ ?_⟩
  have hdiff : heunStep id 1 y₀ - forwardEulerStep id 1 y₀ = (1 / 2 : ℝ) • y₀ := by
    rw [heunStep_id_apply, forwardEulerStep_apply, id_eq, one_smul,
      show y₀ + y₀ = (2 : ℝ) • y₀ by rw [two_smul], ← sub_smul]
    congr 1
    norm_num
  rw [hEq, sub_self] at hdiff
  have hhalf : (1 / 2 : ℝ) • y₀ = 0 := hdiff.symm
  have hsmul := congrArg ((2 : ℝ) • ·) hhalf
  simpa [smul_smul] using hsmul

/-- Active witness and sharpness of the Lipschitz increment bound `1 + h₀ / 2` for `heunStep id`
on every nontrivial normed space `E` whenever `0 < h₀`. -/
theorem heun_hasLipschitzIncrement_id_and_not {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {h₀ : ℝ} (hh₀ : 0 < h₀) :
    HasLipschitzIncrement (heunStep (id : E → E)) h₀ (1 + h₀ / 2) ∧
      ¬ HasLipschitzIncrement (heunStep (id : E → E)) h₀ (1 + h₀ / 4) := by
  refine ⟨?_, fun hbad ↦ ?_⟩
  · have hLip : ∀ u v : E, ‖id u - id v‖ ≤ (1 : ℝ) * ‖u - v‖ := fun u v ↦ by simp
    simpa using heun_hasLipschitzIncrement zero_le_one hLip h₀
  · obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hbound := hbad h₀ ⟨hh₀, le_rfl⟩ u 0
    rw [oneStepIncrement_heunStep_of_ne_zero (id : E → E) hh₀.ne',
      oneStepIncrement_heunStep_of_ne_zero (id : E → E) hh₀.ne'] at hbound
    simp only [id_eq, smul_zero, add_zero, sub_zero] at hbound
    have hsimp : (1 / 2 : ℝ) • (u + (u + h₀ • u)) = (1 + h₀ / 2) • u := by
      have h1 : u + (u + h₀ • u) = (2 + h₀) • u := by
        rw [show (2 + h₀ : ℝ) = 1 + (1 + h₀) by ring, add_smul, one_smul, add_smul, one_smul]
      rw [h1, smul_smul, show (1 / 2 : ℝ) * (2 + h₀) = 1 + h₀ / 2 by ring]
    rw [hsimp, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hbound
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hlt : (1 + h₀ / 4) * ‖u‖ < (1 + h₀ / 2) * ‖u‖ :=
      mul_lt_mul_of_pos_right (by linarith) hpos
    linarith

/-- On every nontrivial real normed space `E`, `heunStep id 1` strictly outperforms
`forwardEulerStep id 1` against the exact exponential flow `exp 1 • y₀` at nonzero states. -/
theorem heunStep_local_error_quadratic_witness {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ y₀ : E, ‖heunStep id 1 y₀ - Real.exp 1 • y₀‖ <
      ‖forwardEulerStep id 1 y₀ - Real.exp 1 • y₀‖ := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  refine ⟨y₀, ?_⟩
  have hexp_ge : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat, one_pow] at hsum
    norm_num [Nat.factorial] at hsum
    linarith
  rw [heunStep_id_apply, forwardEulerStep_apply, id_eq, one_smul, ← sub_smul,
    show y₀ + y₀ - Real.exp 1 • y₀ = (2 - Real.exp 1) • y₀ by
      rw [show (y₀ + y₀ : E) = (2 : ℝ) • y₀ by rw [two_smul], ← sub_smul],
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : |1 + 1 + 1 ^ 2 / 2 - Real.exp 1| = Real.exp 1 - 5 / 2 := by
    rw [abs_of_neg (by linarith)]
    ring
  have h2 : |2 - Real.exp 1| = Real.exp 1 - 2 := by
    rw [abs_of_neg (by linarith)]
    ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.mpr hy₀)

end HeunWitnesses

