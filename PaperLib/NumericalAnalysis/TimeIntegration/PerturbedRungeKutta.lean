module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun

/-!
# Mixed-Precision Perturbed Runge–Kutta Schemes and Linear-Autonomous Stage Expansions

Banach-space perturbation analysis for Runge–Kutta schemes with a low-precision or approximate
stage right-hand side (`perturbedExplicitStep`, `perturbedStep`) following Grant's mixed-precision
Runge–Kutta local truncation error estimate, together with recursive linear-autonomous stage
polynomials (`iterStageCoeff`), linear-autonomous order conditions (`IsLinearAutonomousOrder`),
exact truncated exponential Taylor expansions for explicit linear Runge–Kutta steps, and the
canonical $p$-stage $p$th-order explicit linear Taylor Butcher tableau (`linearTaylorTableau`).

## Main declarations

- `ButcherTableau.perturbedExplicitStep`, `ButcherTableau.perturbedStep`:
  mixed-precision Runge–Kutta one-step maps combining an approximate stage vector field `fPert`
  with an exact readout vector field `f` via `stageOut`, `explicitStages`, and `stages`.
- `ButcherTableau.norm_explicitStages_perturbed_sub_le`,
  `ButcherTableau.norm_perturbedExplicitStep_sub_explicitStep_le`,
  `ButcherTableau.norm_perturbedExplicitStep_sub_le`,
  `ButcherTableau.norm_perturbedExplicitStep_local_error_le`,
  `ButcherTableau.norm_stages_perturbed_sub_le`,
  `ButcherTableau.norm_perturbedStep_sub_rkStep_le`,
  `ButcherTableau.norm_perturbedStep_local_error_le`:
  Grant-type $\mathcal{O}(\varepsilon h^2)$ stage and one-step perturbation bounds and
  $\mathcal{O}(|h|^{p+1}) + \mathcal{O}(\varepsilon h^2)$ local truncation error estimates on
  real normed and Banach spaces without requiring derivatives of `fPert - f`.
- `ButcherTableau.iterStageCoeff`, `ButcherTableau.iterStageCoeff_eq_zero_of_lt`,
  `ButcherTableau.explicitStages_linearMap`, `ButcherTableau.explicitStep_linearMap`,
  `ButcherTableau.perturbedExplicitStep_linearMap`,
  `ButcherTableau.IsLinearAutonomousOrder`,
  `ButcherTableau.explicitStep_linearMap_eq_taylor`:
  recursive stage polynomial coefficients $d_{i,l}$, exact finite power-series expansions of
  explicit and mixed-precision Runge–Kutta steps on linear autonomous systems, and reduction to
  the exact truncated exponential series when `IsLinearAutonomousOrder s` holds.
- `ButcherTableau.linearTaylorTableau`,
  `ButcherTableau.linearTaylorTableau_isExplicit`,
  `ButcherTableau.linearTaylorTableau_isNodeConsistent`,
  `ButcherTableau.linearTaylorTableau_isLinearAutonomousOrder`:
  canonical $p$-stage $p$th-order explicit linear Taylor Butcher tableau for every $p \ge 1$.
- `ButcherTableau.exists_isLinearAutonomousOrder_and_not`,
  `ButcherTableau.exists_perturbedExplicitStep_ne_explicitStep`:
  nontrivial positive and negative separation witnesses.
-/

@[expose] public section

namespace ButcherTableau

/-! ### Mixed-Precision Perturbed Runge–Kutta Steps -/

section PerturbedStepAlgebraic
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Mixed-precision explicit Runge–Kutta one-step map evaluating inner stages with `fPert` and
the final stage readout with `f`:
`T.stageOut f h y₀ (T.explicitStages fPert h y₀)`. -/
def perturbedExplicitStep (T : ButcherTableau s) (f fPert : E → E) (h : ℝ) (y₀ : E) : E :=
  T.stageOut f h y₀ (T.explicitStages fPert h y₀)

/-- Definitional unfolding of `ButcherTableau.perturbedExplicitStep`. -/
lemma perturbedExplicitStep_def (T : ButcherTableau s) (f fPert : E → E) (h : ℝ) :
    T.perturbedExplicitStep f fPert h =
      fun y₀ ↦ T.stageOut f h y₀ (T.explicitStages fPert h y₀) := rfl

/-- Evaluation formula for `ButcherTableau.perturbedExplicitStep`. -/
@[simp, grind =] lemma perturbedExplicitStep_apply (T : ButcherTableau s) (f fPert : E → E)
    (h : ℝ) (y₀ : E) :
    T.perturbedExplicitStep f fPert h y₀ =
      y₀ + h • ∑ i : Fin s, T.weights i • f (T.explicitStages fPert h y₀ i) := rfl

/-- When the stage right-hand side is unperturbed (`fPert = f`), `perturbedExplicitStep` reduces
to `explicitStep`. -/
@[grind =] lemma perturbedExplicitStep_self (T : ButcherTableau s) (f : E → E) (h : ℝ)
    (y₀ : E) : T.perturbedExplicitStep f f h y₀ = T.explicitStep f h y₀ := rfl

/-- At zero step size `h = 0`, `perturbedExplicitStep` returns `y₀`. -/
@[grind =] lemma perturbedExplicitStep_zero_step (T : ButcherTableau s) (f fPert : E → E)
    (y₀ : E) : T.perturbedExplicitStep f fPert 0 y₀ = y₀ := by
  simp [perturbedExplicitStep_apply]

/-- Congruence of `perturbedExplicitStep` under strict lower-triangular matrix agreement, weight
equality, and pointwise agreement of both vector fields. -/
theorem perturbedExplicitStep_congr {T₁ T₂ : ButcherTableau s}
    {f₁ f₂ fPert₁ fPert₂ : E → E} (h : ℝ) (y₀ : E)
    (hA : ∀ i j : Fin s, j.val < i.val → T₁.matrix i j = T₂.matrix i j)
    (hb : T₁.weights = T₂.weights)
    (hf : ∀ y : E, f₁ y = f₂ y) (hfPert : ∀ y : E, fPert₁ y = fPert₂ y) :
    T₁.perturbedExplicitStep f₁ fPert₁ h y₀ =
      T₂.perturbedExplicitStep f₂ fPert₂ h y₀ := by
  rw [perturbedExplicitStep_apply, perturbedExplicitStep_apply,
    explicitStages_congr h y₀ hA hfPert]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hb, hf]

end PerturbedStepAlgebraic

section PerturbedStepBanach
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Mixed-precision (possibly implicit) Runge–Kutta one-step map on a Banach space `E`, solving
the stage equations with the contracting map `fPert` and evaluating the readout with `f`. -/
noncomputable def perturbedStep (T : ButcherTableau s) (f : E → E) {fPert : E → E}
    {L θ h : ℝ} (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (y₀ : E) : E :=
  T.stageOut f h y₀ (T.stages hfPert hL hθ hh y₀)

/-- Definitional unfolding of `ButcherTableau.perturbedStep`. -/
lemma perturbedStep_def (T : ButcherTableau s) (f : E → E) {fPert : E → E} {L θ h : ℝ}
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ) :
    T.perturbedStep f hfPert hL hθ hh =
      fun y₀ ↦ T.stageOut f h y₀ (T.stages hfPert hL hθ hh y₀) := rfl

/-- Evaluation formula for `ButcherTableau.perturbedStep`. -/
@[simp, grind =] lemma perturbedStep_apply (T : ButcherTableau s) (f : E → E) {fPert : E → E}
    {L θ h : ℝ} (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (y₀ : E) :
    T.perturbedStep f hfPert hL hθ hh y₀ =
      y₀ + h • ∑ i : Fin s, T.weights i • f (T.stages hfPert hL hθ hh y₀ i) := rfl

/-- When the stage vector field equals the readout vector field (`fPert = f`), `perturbedStep`
coincides with `rkStep`. -/
@[simp, grind =] lemma perturbedStep_self (T : ButcherTableau s) {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ) (y₀ : E) :
    T.perturbedStep f hf hL hθ hh y₀ = T.rkStep hf hL hθ hh y₀ := rfl

/-- For an explicit tableau `T` under the contraction bound on `fPert`, `perturbedStep` coincides
with `perturbedExplicitStep`. -/
theorem perturbedStep_eq_perturbedExplicitStep {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : E → E) {fPert : E → E} {L θ h : ℝ}
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ) (y₀ : E) :
    T.perturbedStep f hfPert hL hθ hh y₀ = T.perturbedExplicitStep f fPert h y₀ := by
  change T.stageOut f h y₀ (T.stages hfPert hL hθ hh y₀) =
    T.stageOut f h y₀ (T.explicitStages fPert h y₀)
  rw [T.stages_eq_explicitStages hT hfPert hL hθ hh y₀]

end PerturbedStepBanach

/-! ### Grant-Type Mixed-Precision Perturbation and Local Truncation Error Bounds -/

section PerturbationBounds
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit Runge–Kutta stage perturbation bound: if `f` is `L`-Lipschitz (`0 ≤ L`) and
`‖fPert y - f y‖ ≤ ε` (`0 ≤ ε`) for all `y : E`, then every explicit stage satisfies
`‖Y_pert i - Y_exact i‖ ≤ |h| * T.rowSumNorm * ε * (1 + |h| * T.rowSumNorm * L) ^ i.1`. -/
theorem norm_explicitStages_perturbed_sub_le (T : ButcherTableau s) {f fPert : E → E} {L ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (h : ℝ) (y₀ : E) (i : Fin s) :
    ‖T.explicitStages fPert h y₀ i - T.explicitStages f h y₀ i‖ ≤
      |h| * T.rowSumNorm * ε * (1 + |h| * T.rowSumNorm * L) ^ i.val := by
  let R : ℝ := |h| * T.rowSumNorm * L
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hL
  have hbase : 0 ≤ |h| * T.rowSumNorm * ε :=
    mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hε
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k →
      ‖T.explicitStages fPert h y₀ m - T.explicitStages f h y₀ m‖ ≤
        |h| * T.rowSumNorm * ε * (1 + R) ^ m.val from hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m.val with hm0 | hm_pos
    · rw [explicitStages_apply, explicitStages_apply, hm0, pow_zero, mul_one]
      simp [hbase]
    · have hsub : T.explicitStages fPert h y₀ m - T.explicitStages f h y₀ m =
          h • ∑ j : Fin s, if j.val < m.val then
            T.matrix m j • (fPert (T.explicitStages fPert h y₀ j) -
              f (T.explicitStages f h y₀ j))
          else 0 := by
        rw [explicitStages_apply, explicitStages_apply, add_sub_add_left_eq_sub, ← smul_sub,
          ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.val < m.val <;> simp [hj, smul_sub]
      have hterm : ∀ j : Fin s,
          ‖if j.val < m.val then
              T.matrix m j • (fPert (T.explicitStages fPert h y₀ j) -
                f (T.explicitStages f h y₀ j))
            else 0‖ ≤
            |T.matrix m j| *
              (ε + L * (|h| * T.rowSumNorm * ε * (1 + R) ^ (m.val - 1))) := fun j ↦ by
        by_cases hj : j.val < m.val
        · rw [ite_eq_left hj, norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have htri :
              ‖fPert (T.explicitStages fPert h y₀ j) - f (T.explicitStages f h y₀ j)‖ ≤
                ‖fPert (T.explicitStages fPert h y₀ j) -
                  f (T.explicitStages fPert h y₀ j)‖ +
                  ‖f (T.explicitStages fPert h y₀ j) - f (T.explicitStages f h y₀ j)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          have hpow : (1 + R) ^ j.val ≤ (1 + R) ^ (m.val - 1) :=
            pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt hj)
          have hstage := (ih j.val (hm ▸ hj) j rfl).trans
            (mul_le_mul_of_nonneg_left hpow hbase)
          have hlip := (hf _ _).trans (mul_le_mul_of_nonneg_left hstage hL)
          exact htri.trans (add_le_add (hpert _) hlip)
        · rw [ite_eq_right hj, norm_zero]
          exact mul_nonneg (abs_nonneg _) (by positivity)
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hsum : ‖∑ j : Fin s, if j.val < m.val then
              T.matrix m j • (fPert (T.explicitStages fPert h y₀ j) -
                f (T.explicitStages f h y₀ j))
            else 0‖ ≤
          T.rowSumNorm * (ε + L * (|h| * T.rowSumNorm * ε * (1 + R) ^ (m.val - 1))) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm m) (by positivity)
      have hone_le : 1 ≤ (1 + R) ^ (m.val - 1) := one_le_pow₀ (by linarith)
      have hm_succ : (1 + R) ^ m.val = (1 + R) ^ (m.val - 1) * (1 + R) := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      calc
        |h| * ‖∑ j : Fin s, if j.val < m.val then
            T.matrix m j • (fPert (T.explicitStages fPert h y₀ j) -
              f (T.explicitStages f h y₀ j))
          else 0‖
            ≤ |h| * (T.rowSumNorm * (ε + L * (|h| * T.rowSumNorm * ε * (1 + R) ^ (m.val - 1)))) :=
              mul_le_mul_of_nonneg_left hsum (abs_nonneg h)
        _ = |h| * T.rowSumNorm * ε + |h| * T.rowSumNorm * ε * (1 + R) ^ (m.val - 1) * R := by
              dsimp only [R]; ring
        _ ≤ |h| * T.rowSumNorm * ε * (1 + R) ^ (m.val - 1) +
              |h| * T.rowSumNorm * ε * (1 + R) ^ (m.val - 1) * R :=
              add_le_add (le_mul_of_one_le_right hbase hone_le) le_rfl
        _ = |h| * T.rowSumNorm * ε * (1 + R) ^ m.val := by rw [hm_succ]; ring

/-- Mixed-precision explicit Runge–Kutta one-step perturbation estimate (sharp exponent `s - 1`):
the step difference scales quadratically in `h` and linearly in `ε` with no smoothness
assumptions on `fPert - f`. -/
theorem norm_perturbedExplicitStep_sub_explicitStep_le (T : ButcherTableau s) {f fPert : E → E}
    {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (h : ℝ) (y₀ : E) :
    ‖T.perturbedExplicitStep f fPert h y₀ - T.explicitStep f h y₀‖ ≤
      T.weightNorm * T.rowSumNorm * L * (1 + |h| * T.rowSumNorm * L) ^ (s - 1) * ε * h ^ 2 := by
  have hsub : T.perturbedExplicitStep f fPert h y₀ - T.explicitStep f h y₀ =
      h • ∑ i : Fin s, T.weights i •
        (f (T.explicitStages fPert h y₀ i) - f (T.explicitStages f h y₀ i)) := by
    rw [perturbedExplicitStep_apply, explicitStep_eq_add_smul, add_sub_add_left_eq_sub,
      ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_sub]
  let R : ℝ := |h| * T.rowSumNorm * L
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hL
  have hbase : 0 ≤ |h| * T.rowSumNorm * ε :=
    mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hε
  rw [hsub, norm_smul, Real.norm_eq_abs]
  calc
    |h| * ‖∑ i : Fin s, T.weights i •
        (f (T.explicitStages fPert h y₀ i) - f (T.explicitStages f h y₀ i))‖
        ≤ |h| * ∑ i : Fin s, ‖T.weights i •
            (f (T.explicitStages fPert h y₀ i) - f (T.explicitStages f h y₀ i))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
    _ = |h| * ∑ i : Fin s, |T.weights i| *
          ‖f (T.explicitStages fPert h y₀ i) - f (T.explicitStages f h y₀ i)‖ := by
          simp [norm_smul]
    _ ≤ |h| * ∑ i : Fin s, |T.weights i| *
          (L * (|h| * T.rowSumNorm * ε * (1 + R) ^ (s - 1))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg h)
          refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
          have hpow : (1 + R) ^ i.val ≤ (1 + R) ^ (s - 1) :=
            pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt i.isLt)
          exact (T.norm_explicitStages_perturbed_sub_le hL hε hf hpert h y₀ i).trans
            (mul_le_mul_of_nonneg_left hpow hbase)
    _ = |h| * (T.weightNorm * (L * (|h| * T.rowSumNorm * ε * (1 + R) ^ (s - 1)))) := by
          rw [← Finset.sum_mul, weightNorm_def]
    _ = T.weightNorm * T.rowSumNorm * L * (1 + |h| * T.rowSumNorm * L) ^ (s - 1) * ε * h ^ 2 := by
          have hsq : |h| * |h| = h ^ 2 := by rw [← sq, sq_abs]
          dsimp only [R]
          calc
            |h| * (T.weightNorm * (L * (|h| * T.rowSumNorm * ε *
                (1 + |h| * T.rowSumNorm * L) ^ (s - 1))))
                = T.weightNorm * T.rowSumNorm * L * (1 + |h| * T.rowSumNorm * L) ^ (s - 1) * ε *
                    (|h| * |h|) := by ring
            _ = T.weightNorm * T.rowSumNorm * L * (1 + |h| * T.rowSumNorm * L) ^ (s - 1) * ε *
                  h ^ 2 := by rw [hsq]

/-- Uniform $\mathcal{O}(\varepsilon h^2)$ explicit perturbation estimate on `|h| ≤ h₀`:
replacing the `h`-dependent amplification factor with `(1 + h₀ * T.rowSumNorm * L) ^ (s - 1)`. -/
theorem norm_perturbedExplicitStep_sub_le (T : ButcherTableau s) {f fPert : E → E}
    {L ε h₀ h : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hh : |h| ≤ h₀)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (y₀ : E) :
    ‖T.perturbedExplicitStep f fPert h y₀ - T.explicitStep f h y₀‖ ≤
      T.weightNorm * T.rowSumNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1) * ε * h ^ 2 := by
  have hTL : 0 ≤ T.rowSumNorm * L := mul_nonneg T.rowSumNorm_nonneg hL
  have h1 : 0 ≤ 1 + |h| * T.rowSumNorm * L :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hL)
  have hle : 1 + |h| * T.rowSumNorm * L ≤ 1 + h₀ * T.rowSumNorm * L := by
    rw [mul_assoc |h|, mul_assoc h₀]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hTL)
  have hpow := pow_le_pow_left₀ h1 hle (s - 1)
  have hC : 0 ≤ T.weightNorm * T.rowSumNorm * L :=
    mul_nonneg (mul_nonneg T.weightNorm_nonneg T.rowSumNorm_nonneg) hL
  have hεh : 0 ≤ ε * h ^ 2 := mul_nonneg hε (sq_nonneg h)
  refine (T.norm_perturbedExplicitStep_sub_explicitStep_le hL hε hf hpert h y₀).trans ?_
  calc
    T.weightNorm * T.rowSumNorm * L * (1 + |h| * T.rowSumNorm * L) ^ (s - 1) * ε * h ^ 2
        = (T.weightNorm * T.rowSumNorm * L) * (1 + |h| * T.rowSumNorm * L) ^ (s - 1) *
            (ε * h ^ 2) := by ring
    _ ≤ (T.weightNorm * T.rowSumNorm * L) * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1) *
          (ε * h ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hεh
    _ = T.weightNorm * T.rowSumNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1) * ε * h ^ 2 := by
        ring

/-- Grant-type mixed-precision local truncation error bound for explicit Runge–Kutta schemes:
combining an unperturbed $p$th-order local error bound `C_rk * |h| ^ (p + 1)` with a stage
perturbation bound `‖fPert y - f y‖ ≤ ε` yields total local error
`C_rk * |h| ^ (p + 1) + C_pert * ε * h ^ 2` for `|h| ≤ h₀`. -/
theorem norm_perturbedExplicitStep_local_error_le (T : ButcherTableau s) {f fPert : E → E}
    {φ : ℝ → E → E} {L ε h₀ h C_rk : ℝ} {p : ℕ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hh : |h| ≤ h₀)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (y₀ : E)
    (hlte : ‖T.explicitStep f h y₀ - φ h y₀‖ ≤ C_rk * |h| ^ (p + 1)) :
    ‖T.perturbedExplicitStep f fPert h y₀ - φ h y₀‖ ≤
      C_rk * |h| ^ (p + 1) +
        T.weightNorm * T.rowSumNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1) * ε * h ^ 2 := by
  have htri : ‖T.perturbedExplicitStep f fPert h y₀ - φ h y₀‖ ≤
      ‖T.perturbedExplicitStep f fPert h y₀ - T.explicitStep f h y₀‖ +
        ‖T.explicitStep f h y₀ - φ h y₀‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      (T.perturbedExplicitStep f fPert h y₀ - T.explicitStep f h y₀)
      (T.explicitStep f h y₀ - φ h y₀)
  linarith [T.norm_perturbedExplicitStep_sub_le hL hε hh hf hpert y₀]

/-- Stage perturbation bound for any (possibly implicit) Runge–Kutta stage solutions `Y_pert` and
`Y_exact`: under `|h| * T.rowSumNorm * L ≤ θ < 1`, `L`-Lipschitz `f`, and
`‖fPert y - f y‖ ≤ ε`, the stage difference is bounded by
`(1 - θ)⁻¹ * |h| * T.rowSumNorm * ε`. -/
theorem norm_isStageSolution_perturbed_sub_le (T : ButcherTableau s) {f fPert : E → E}
    {L θ ε h : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) {y₀ : E} {Y_pert Y_exact : Fin s → E}
    (hYp : T.IsStageSolution fPert h y₀ Y_pert)
    (hYe : T.IsStageSolution f h y₀ Y_exact) :
    ‖Y_pert - Y_exact‖ ≤ (1 - θ)⁻¹ * |h| * T.rowSumNorm * ε := by
  have hcomp : ∀ i : Fin s,
      ‖Y_pert i - Y_exact i‖ ≤
        |h| * T.rowSumNorm * ε + θ * ‖Y_pert - Y_exact‖ := fun i ↦ by
    have hpi : Y_pert i = y₀ + h • ∑ j : Fin s, T.matrix i j • fPert (Y_pert j) :=
      (isStageSolution_iff_forall.mp hYp i).symm
    have hei : Y_exact i = y₀ + h • ∑ j : Fin s, T.matrix i j • f (Y_exact j) :=
      (isStageSolution_iff_forall.mp hYe i).symm
    have hdiff : Y_pert i - Y_exact i =
        h • ∑ j : Fin s, T.matrix i j • (fPert (Y_pert j) - f (Y_exact j)) := by
      rw [hpi, hei, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_sub]
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    calc
      |h| * ‖∑ j : Fin s, T.matrix i j • (fPert (Y_pert j) - f (Y_exact j))‖
          ≤ |h| * ∑ j : Fin s, ‖T.matrix i j • (fPert (Y_pert j) - f (Y_exact j))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
      _ = |h| * ∑ j : Fin s, |T.matrix i j| * ‖fPert (Y_pert j) - f (Y_exact j)‖ := by
            simp [norm_smul]
      _ ≤ |h| * ∑ j : Fin s, |T.matrix i j| * (ε + L * ‖Y_pert - Y_exact‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg h)
            have htri : ‖fPert (Y_pert j) - f (Y_exact j)‖ ≤
                ‖fPert (Y_pert j) - f (Y_pert j)‖ + ‖f (Y_pert j) - f (Y_exact j)‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le
                (fPert (Y_pert j) - f (Y_pert j)) (f (Y_pert j) - f (Y_exact j))
            have hlip := (hf (Y_pert j) (Y_exact j)).trans
              (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y_pert - Y_exact) j) hL)
            exact htri.trans (add_le_add (hpert _) hlip)
      _ = |h| * (∑ j : Fin s, |T.matrix i j|) * (ε + L * ‖Y_pert - Y_exact‖) := by
            rw [← Finset.sum_mul]; ring
      _ ≤ |h| * T.rowSumNorm * (ε + L * ‖Y_pert - Y_exact‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm i) (abs_nonneg h))
              (add_nonneg hε (mul_nonneg hL (norm_nonneg _)))
      _ = |h| * T.rowSumNorm * ε + (|h| * T.rowSumNorm * L) * ‖Y_pert - Y_exact‖ := by ring
      _ ≤ |h| * T.rowSumNorm * ε + θ * ‖Y_pert - Y_exact‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  have hsup : ‖Y_pert - Y_exact‖ ≤ |h| * T.rowSumNorm * ε + θ * ‖Y_pert - Y_exact‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hε)
      (mul_nonneg hθ.1 (norm_nonneg _)))).2 hcomp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hmul : (1 - θ) * ‖Y_pert - Y_exact‖ ≤ |h| * T.rowSumNorm * ε := by linarith
  calc
    ‖Y_pert - Y_exact‖ ≤ (|h| * T.rowSumNorm * ε) / (1 - θ) :=
      (le_div_iff₀ h1θ).mpr (by linarith)
    _ = (1 - θ)⁻¹ * |h| * T.rowSumNorm * ε := by ring

section Complete
variable [CompleteSpace E]

/-- Stage perturbation bound for Banach contraction stage solutions `T.stages`: under
`|h| * T.rowSumNorm * L ≤ θ < 1` and `|h| * T.rowSumNorm * L_p ≤ θ_p < 1`,
`‖T.stages fPert - T.stages f‖ ≤ (1 - θ)⁻¹ * |h| * T.rowSumNorm * ε`. -/
theorem norm_stages_perturbed_sub_le (T : ButcherTableau s) {f fPert : E → E}
    {L Lp θ θp ε h : ℝ} (hL : 0 ≤ L) (hLp : 0 ≤ Lp) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.rowSumNorm * L ≤ θ) (hhp : |h| * T.rowSumNorm * Lp ≤ θp)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (y₀ : E) :
    ‖T.stages hfPert hLp hθp hhp y₀ - T.stages hf hL hθ hh y₀‖ ≤
      (1 - θ)⁻¹ * |h| * T.rowSumNorm * ε :=
  T.norm_isStageSolution_perturbed_sub_le hL hε hθ hh hf hpert
    (T.isStageSolution_stages hfPert hLp hθp hhp y₀)
    (T.isStageSolution_stages hf hL hθ hh y₀)

/-- Mixed-precision (possibly implicit) Runge–Kutta one-step perturbation bound on a Banach
space `E`, scaling as `(1 - θ)⁻¹ * ‖b‖₁ * ‖A‖_∞ * L * ε * h ^ 2`. -/
theorem norm_perturbedStep_sub_rkStep_le (T : ButcherTableau s) {f fPert : E → E}
    {L Lp θ θp ε h : ℝ} (hL : 0 ≤ L) (hLp : 0 ≤ Lp) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.rowSumNorm * L ≤ θ) (hhp : |h| * T.rowSumNorm * Lp ≤ θp)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (y₀ : E) :
    ‖T.perturbedStep f hfPert hLp hθp hhp y₀ - T.rkStep hf hL hθ hh y₀‖ ≤
      (1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * ε * h ^ 2 := by
  let Yp := T.stages hfPert hLp hθp hhp y₀
  let Ye := T.stages hf hL hθ hh y₀
  have hsub : T.perturbedStep f hfPert hLp hθp hhp y₀ - T.rkStep hf hL hθ hh y₀ =
      h • ∑ i : Fin s, T.weights i • (f (Yp i) - f (Ye i)) := by
    rw [perturbedStep_apply, rkStep_apply, add_sub_add_left_eq_sub, ← smul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_sub]
  have hstage := T.norm_stages_perturbed_sub_le hL hLp hε hθ hθp hh hhp hf hfPert hpert y₀
  rw [hsub, norm_smul, Real.norm_eq_abs]
  calc
    |h| * ‖∑ i : Fin s, T.weights i • (f (Yp i) - f (Ye i))‖
        ≤ |h| * ∑ i : Fin s, ‖T.weights i • (f (Yp i) - f (Ye i))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
    _ = |h| * ∑ i : Fin s, |T.weights i| * ‖f (Yp i) - f (Ye i)‖ := by simp [norm_smul]
    _ ≤ |h| * ∑ i : Fin s, |T.weights i| * (L * ((1 - θ)⁻¹ * |h| * T.rowSumNorm * ε)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg h)
          exact (hf (Yp i) (Ye i)).trans (mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm (Yp - Ye) i).trans hstage) hL)
    _ = |h| * (T.weightNorm * (L * ((1 - θ)⁻¹ * |h| * T.rowSumNorm * ε))) := by
          rw [← Finset.sum_mul, weightNorm_def]
    _ = (1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * ε * h ^ 2 := by
          have hsq : |h| * |h| = h ^ 2 := by rw [← sq, sq_abs]
          calc
            |h| * (T.weightNorm * (L * ((1 - θ)⁻¹ * |h| * T.rowSumNorm * ε)))
                = (1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * ε * (|h| * |h|) := by ring
            _ = (1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * ε * h ^ 2 := by rw [hsq]

/-- Grant-type mixed-precision local truncation error bound for general (possibly implicit)
contracting Runge–Kutta schemes on a Banach space `E`. -/
theorem norm_perturbedStep_local_error_le (T : ButcherTableau s) {f fPert : E → E}
    {φ : ℝ → E → E} {L Lp θ θp ε h C_rk : ℝ} {p : ℕ}
    (hL : 0 ≤ L) (hLp : 0 ≤ Lp) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.rowSumNorm * L ≤ θ) (hhp : |h| * T.rowSumNorm * Lp ≤ θp)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (y₀ : E)
    (hlte : ‖T.rkStep hf hL hθ hh y₀ - φ h y₀‖ ≤ C_rk * |h| ^ (p + 1)) :
    ‖T.perturbedStep f hfPert hLp hθp hhp y₀ - φ h y₀‖ ≤
      C_rk * |h| ^ (p + 1) + (1 - θ)⁻¹ * T.weightNorm * T.rowSumNorm * L * ε * h ^ 2 := by
  have htri : ‖T.perturbedStep f hfPert hLp hθp hhp y₀ - φ h y₀‖ ≤
      ‖T.perturbedStep f hfPert hLp hθp hhp y₀ - T.rkStep hf hL hθ hh y₀‖ +
        ‖T.rkStep hf hL hθ hh y₀ - φ h y₀‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith [T.norm_perturbedStep_sub_rkStep_le hL hLp hε hθ hθp hh hhp hf hfPert hpert y₀]

end Complete
end PerturbationBounds

/-! ### Linear-Autonomous Stage Coefficients and Order Theory -/

section LinearStageCoeffs
variable {s : ℕ}

/-- Recursive linear-autonomous stage polynomial coefficients $d_{i,l} = (A^l \mathbf{1})_i$ for a
Butcher tableau `T`: $d_{i,0} = 1$ and $d_{i,l+1} = \sum_m a_{i,m} d_{m,l}$. -/
def iterStageCoeff (T : ButcherTableau s) (i : Fin s) : ℕ → ℝ
  | 0 => 1
  | l + 1 => ∑ m : Fin s, T.matrix i m * T.iterStageCoeff m l

/-- Definitional unfolding of `iterStageCoeff` at degree `0`. -/
@[simp, grind =] lemma iterStageCoeff_zero (T : ButcherTableau s) (i : Fin s) :
    T.iterStageCoeff i 0 = 1 := rfl

/-- Recursive unfolding of `iterStageCoeff` at degree `l + 1`. -/
@[simp, grind =] lemma iterStageCoeff_succ (T : ButcherTableau s) (i : Fin s) (l : ℕ) :
    T.iterStageCoeff i (l + 1) = ∑ m : Fin s, T.matrix i m * T.iterStageCoeff m l := rfl

/-- At degree `1`, `iterStageCoeff T i 1` equals the `i`-th row sum `∑ m, T.matrix i m`. -/
theorem iterStageCoeff_one (T : ButcherTableau s) (i : Fin s) :
    T.iterStageCoeff i 1 = ∑ m : Fin s, T.matrix i m := by
  simp [iterStageCoeff_succ]

/-- For a node-consistent tableau `T`, `iterStageCoeff T i 1 = T.nodes i`. -/
theorem iterStageCoeff_one_eq_nodes {T : ButcherTableau s} (hT : T.IsNodeConsistent) (i : Fin s) :
    T.iterStageCoeff i 1 = T.nodes i := by
  rw [iterStageCoeff_one, (isNodeConsistent_iff.mp hT) i]

/-- For an explicit Butcher tableau `T`, all coefficients `iterStageCoeff T i l` with `i.1 < l`
vanish identically. -/
theorem iterStageCoeff_eq_zero_of_lt {T : ButcherTableau s} (hT : T.IsExplicit) :
    ∀ {l : ℕ} {i : Fin s}, i.val < l → T.iterStageCoeff i l = 0
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | l + 1, i, hi => by
    rw [iterStageCoeff_succ]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmi : m.val < i.val
    · have hml : m.val < l := Nat.lt_of_lt_of_le hmi (Nat.le_of_lt_succ hi)
      rw [iterStageCoeff_eq_zero_of_lt hT hml, mul_zero]
    · have him : i ≤ m := Fin.le_def.mpr (Nat.le_of_not_lt hmi)
      rw [(isExplicit_iff.mp hT) i m him, zero_mul]

/-- For an explicit Butcher tableau `T`, every coefficient `iterStageCoeff T i l` with `s ≤ l`
vanishes. -/
theorem iterStageCoeff_eq_zero_of_le {T : ButcherTableau s} (hT : T.IsExplicit) {l : ℕ}
    (hl : s ≤ l) (i : Fin s) : T.iterStageCoeff i l = 0 :=
  T.iterStageCoeff_eq_zero_of_lt hT (lt_of_lt_of_le i.isLt hl)

/-- Linear-autonomous order-$p$ condition for a Butcher tableau `T`:
`∑ i, b_i * d_{i,l} = 1 / (l + 1)!` for all `l < p`. -/
def IsLinearAutonomousOrder (T : ButcherTableau s) (p : ℕ) : Prop :=
  ∀ l ∈ Finset.range p, ∑ i : Fin s, T.weights i * T.iterStageCoeff i l =
    1 / ((l + 1).factorial : ℝ)

/-- Definitional equality unfolding `IsLinearAutonomousOrder`. -/
lemma isLinearAutonomousOrder_def (T : ButcherTableau s) (p : ℕ) :
    T.IsLinearAutonomousOrder p =
      ∀ l ∈ Finset.range p, ∑ i : Fin s, T.weights i * T.iterStageCoeff i l =
        1 / ((l + 1).factorial : ℝ) := rfl

/-- Characterization of `IsLinearAutonomousOrder` via the weighted stage-coefficient moments
$\sum_i b_i d_{i,l} = 1 / (l + 1)!$ for $0 \le l < p$. -/
@[simp, grind =] lemma isLinearAutonomousOrder_iff {T : ButcherTableau s} {p : ℕ} :
    T.IsLinearAutonomousOrder p ↔
      ∀ l ∈ Finset.range p, ∑ i : Fin s, T.weights i * T.iterStageCoeff i l =
        1 / ((l + 1).factorial : ℝ) := Iff.rfl

/-- Linear-autonomous order is downward-monotone in `p`. -/
theorem IsLinearAutonomousOrder.mono {T : ButcherTableau s} {p q : ℕ}
    (h : T.IsLinearAutonomousOrder p) (hqp : q ≤ p) : T.IsLinearAutonomousOrder q :=
  fun l hl ↦ h l (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hl) hqp))

/-- Linear-autonomous order `p ≥ 1` implies the classical order-1 condition `IsOrderOne`. -/
theorem IsLinearAutonomousOrder.isOrderOne {T : ButcherTableau s} {p : ℕ}
    (h : T.IsLinearAutonomousOrder p) (hp : 1 ≤ p) : T.IsOrderOne := by
  simpa [isOrderOne_iff] using h 0 (Finset.mem_range.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp))

/-- For a node-consistent tableau `T`, linear-autonomous order `p ≥ 2` implies `IsOrderTwo`. -/
theorem IsLinearAutonomousOrder.isOrderTwo {T : ButcherTableau s} {p : ℕ}
    (h : T.IsLinearAutonomousOrder p) (hnc : T.IsNodeConsistent) (hp : 2 ≤ p) : T.IsOrderTwo := by
  refine ⟨h.isOrderOne (by omega), ?_⟩
  have h1 := h 1 (Finset.mem_range.mpr (by omega))
  simp_rw [iterStageCoeff_one_eq_nodes hnc] at h1
  simpa using h1

end LinearStageCoeffs

section LinearAutonomousExpansion
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Exact finite operator polynomial expansion of `T.explicitStages` on a linear autonomous
vector field `fun y ↦ A y` for an explicit Butcher tableau `T`:
`Y_i = ∑_{l=0}^{s-1} (d_{i,l} h^l) • A^l y₀`. -/
theorem explicitStages_linearMap {T : ButcherTableau s} (hT : T.IsExplicit)
    (A : Module.End ℝ E) (h : ℝ) (y₀ : E) (i : Fin s) :
    T.explicitStages (fun y ↦ A y) h y₀ i =
      ∑ l ∈ Finset.range s, (T.iterStageCoeff i l * h ^ l) • (A ^ l) y₀ := by
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k →
      T.explicitStages (fun y ↦ A y) h y₀ m =
        ∑ l ∈ Finset.range s, (T.iterStageCoeff m l * h ^ l) • (A ^ l) y₀ from
    hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rcases s with _ | s'
    · exact Fin.elim0 m
    · rw [explicitStages_apply, Finset.sum_range_succ']
      simp only [iterStageCoeff_zero, pow_zero, mul_one, one_apply_eq_self, one_smul]
      rw [add_comm]
      congr 1
      have hstage_sum :
          (∑ j : Fin (s' + 1), if j.val < m.val then
              T.matrix m j • A (T.explicitStages (fun y ↦ A y) h y₀ j)
            else 0) =
            ∑ j : Fin (s' + 1), T.matrix m j •
              ∑ l ∈ Finset.range (s' + 1),
                (T.iterStageCoeff j l * h ^ l) • (A ^ (l + 1)) y₀ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.val < m.val
        · rw [ite_eq_left hj, ih j.val (hm ▸ hj) j rfl, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_smul, pow_succ', mul_apply_eq_comp]
        · have hmj : m ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
          rw [ite_eq_right hj, (isExplicit_iff.mp hT) m j hmj, zero_smul]
      rw [hstage_sum, Finset.smul_sum]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, Finset.sum_range_succ]
      have hlast :
          (∑ j : Fin (s' + 1), (h * (T.matrix m j * (T.iterStageCoeff j s' * h ^ s'))) •
              (A ^ (s' + 1)) y₀) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hjm : j.val < m.val
        · have hjs : j.val < s' := by omega
          rw [T.iterStageCoeff_eq_zero_of_lt hT hjs]
          simp
        · have hmj : m ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hjm)
          rw [(isExplicit_iff.mp hT) m j hmj]
          simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [iterStageCoeff_succ, Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [pow_succ']
      ring

/-- Exact finite operator polynomial expansion of a mixed-precision explicit Runge–Kutta step
with linear stage operator `A` and linear readout operator `B`:
`Φ^{pert}_h(y₀) = y₀ + ∑_{l=0}^{s-1} ((∑_i b_i d_{i,l}) h^{l+1}) • B (A^l y₀)`. -/
theorem perturbedExplicitStep_linearMap {T : ButcherTableau s} (hT : T.IsExplicit)
    (B A : Module.End ℝ E) (h : ℝ) (y₀ : E) :
    T.perturbedExplicitStep (fun y ↦ B y) (fun y ↦ A y) h y₀ =
      y₀ + ∑ l ∈ Finset.range s,
        ((∑ i : Fin s, T.weights i * T.iterStageCoeff i l) * h ^ (l + 1)) •
          B ((A ^ l) y₀) := by
  rw [perturbedExplicitStep_apply]
  congr 1
  calc
    h • ∑ i : Fin s, T.weights i • B (T.explicitStages (fun y ↦ A y) h y₀ i)
        = h • ∑ i : Fin s, T.weights i •
            ∑ l ∈ Finset.range s, (T.iterStageCoeff i l * h ^ l) • B ((A ^ l) y₀) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [T.explicitStages_linearMap hT A h y₀ i, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_smul]
    _ = ∑ i : Fin s, ∑ l ∈ Finset.range s,
          (h * (T.weights i * (T.iterStageCoeff i l * h ^ l))) • B ((A ^ l) y₀) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.smul_sum, smul_smul]
    _ = ∑ l ∈ Finset.range s,
          ((∑ i : Fin s, T.weights i * T.iterStageCoeff i l) * h ^ (l + 1)) •
            B ((A ^ l) y₀) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          rw [pow_succ']
          ring

/-- Exact finite operator polynomial expansion of `T.explicitStep` on a linear autonomous vector
field `fun y ↦ A y` for an explicit Butcher tableau `T`:
`Φ_h(y₀) = y₀ + ∑_{l=0}^{s-1} ((∑_i b_i d_{i,l}) h^{l+1}) • A^{l+1} y₀`. -/
theorem explicitStep_linearMap {T : ButcherTableau s} (hT : T.IsExplicit)
    (A : Module.End ℝ E) (h : ℝ) (y₀ : E) :
    T.explicitStep (fun y ↦ A y) h y₀ =
      y₀ + ∑ l ∈ Finset.range s,
        ((∑ i : Fin s, T.weights i * T.iterStageCoeff i l) * h ^ (l + 1)) •
          (A ^ (l + 1)) y₀ := by
  have hstep := T.perturbedExplicitStep_linearMap hT A A h y₀
  rw [perturbedExplicitStep_self] at hstep
  rw [hstep]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pow_succ' A l, mul_apply_eq_comp]

/-- If an explicit $s$-stage tableau `T` satisfies `IsLinearAutonomousOrder s`, then a single
mixed-precision linear step equals
`y₀ + h • B (∑_{l=0}^{s-1} (h^l / (l+1)!) • A^l y₀)`. -/
theorem perturbedExplicitStep_linearMap_of_order {T : ButcherTableau s} (hT : T.IsExplicit)
    (hord : T.IsLinearAutonomousOrder s) (B A : Module.End ℝ E) (h : ℝ) (y₀ : E) :
    T.perturbedExplicitStep (fun y ↦ B y) (fun y ↦ A y) h y₀ =
      y₀ + h • B (∑ l ∈ Finset.range s,
        (h ^ l / ((l + 1).factorial : ℝ)) • (A ^ l) y₀) := by
  rw [T.perturbedExplicitStep_linearMap hT B A h y₀, map_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [hord l hl, map_smul, smul_smul]
  congr 1
  rw [pow_succ']
  ring

/-- Exact truncated exponential Taylor series identity: if an explicit $s$-stage Butcher tableau
`T` satisfies `IsLinearAutonomousOrder s`, then `T.explicitStep (fun y ↦ A y) h y₀` equals
`∑_{l=0}^{s} (h^l / l!) • A^l y₀`. -/
theorem explicitStep_linearMap_eq_taylor {T : ButcherTableau s} (hT : T.IsExplicit)
    (hord : T.IsLinearAutonomousOrder s) (A : Module.End ℝ E) (h : ℝ) (y₀ : E) :
    T.explicitStep (fun y ↦ A y) h y₀ =
      ∑ l ∈ Finset.range (s + 1), (h ^ l / (l.factorial : ℝ)) • (A ^ l) y₀ := by
  rw [T.explicitStep_linearMap hT A h y₀, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_apply_eq_self, one_smul]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [hord l hl]
  congr 1
  ring

end LinearAutonomousExpansion

/-! ### Canonical $p$-Stage $p$th-Order Explicit Linear Taylor Butcher Tableau -/

section LinearTaylorTableau

/-- Canonical $p$-stage explicit linear Taylor Butcher tableau: subdiagonal entries
$a_{j+1, j} = 1 / (p - j)$ for $0 \le j < p - 1$, final weight $b_{p-1} = 1$ (and $0$ elsewhere),
and consistent nodes $c_i = \sum_j a_{ij}$. For every $p \ge 1$ it is explicit, node-consistent,
and achieves linear-autonomous order $p$. -/
noncomputable def linearTaylorTableau (p : ℕ) : ButcherTableau p where
  matrix := Matrix.of fun i j ↦
    if i.val = j.val + 1 then 1 / ((p - j.val : ℕ) : ℝ) else 0
  weights := fun i ↦ if i.val + 1 = p then 1 else 0
  nodes := fun i ↦ if 0 < i.val then 1 / ((p - (i.val - 1) : ℕ) : ℝ) else 0

/-- Definitional unfolding of `linearTaylorTableau`. -/
lemma linearTaylorTableau_def (p : ℕ) :
    linearTaylorTableau p =
      ⟨Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 / ((p - j.val : ℕ) : ℝ) else 0,
        fun i ↦ if i.val + 1 = p then 1 else 0,
        fun i ↦ if 0 < i.val then 1 / ((p - (i.val - 1) : ℕ) : ℝ) else 0⟩ := rfl

/-- Matrix entry formula for `linearTaylorTableau`. -/
@[simp, grind =] lemma linearTaylorTableau_matrix_apply (p : ℕ) (i j : Fin p) :
    (linearTaylorTableau p).matrix i j =
      if i.val = j.val + 1 then 1 / ((p - j.val : ℕ) : ℝ) else 0 := rfl

/-- Quadrature weight formula for `linearTaylorTableau`. -/
@[simp, grind =] lemma linearTaylorTableau_weights_apply (p : ℕ) (i : Fin p) :
    (linearTaylorTableau p).weights i = if i.val + 1 = p then 1 else 0 := rfl

/-- Stage node formula for `linearTaylorTableau`. -/
@[simp, grind =] lemma linearTaylorTableau_nodes_apply (p : ℕ) (i : Fin p) :
    (linearTaylorTableau p).nodes i =
      if 0 < i.val then 1 / ((p - (i.val - 1) : ℕ) : ℝ) else 0 := rfl

/-- `linearTaylorTableau p` is explicit for every `p : ℕ`. -/
theorem linearTaylorTableau_isExplicit (p : ℕ) : (linearTaylorTableau p).IsExplicit := by
  intro i j hij
  rw [linearTaylorTableau_matrix_apply, ite_eq_right]
  intro heq
  have hle : i.val ≤ j.val := Fin.le_def.mp hij
  omega

/-- `linearTaylorTableau p` is node-consistent for every `p : ℕ`. -/
theorem linearTaylorTableau_isNodeConsistent (p : ℕ) :
    (linearTaylorTableau p).IsNodeConsistent := by
  intro i
  rw [linearTaylorTableau_nodes_apply]
  rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
  · rw [ite_eq_right (by omega)]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [linearTaylorTableau_matrix_apply, ite_eq_right (by omega)]
  · rw [ite_eq_left hi_pos]
    let j₀ : Fin p := ⟨i.val - 1, by omega⟩
    symm
    rw [Finset.sum_eq_single j₀]
    · rw [linearTaylorTableau_matrix_apply, ite_eq_left (by dsimp only [j₀]; omega)]
    · intro j _ hne
      rw [linearTaylorTableau_matrix_apply, ite_eq_right]
      intro heq
      apply hne
      ext
      dsimp only [j₀]
      omega
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem

/-- Closed-form stage coefficients of `linearTaylorTableau p`: for `l ≤ i.1`,
`iterStageCoeff (linearTaylorTableau p) i l = ((p - i.1)! : ℝ) / ((p - i.1 + l)! : ℝ)`. -/
theorem iterStageCoeff_linearTaylorTableau (p : ℕ) :
    ∀ (l : ℕ) (i : Fin p), l ≤ i.val →
      (linearTaylorTableau p).iterStageCoeff i l =
        (((p - i.val).factorial : ℝ)) / (((p - i.val + l).factorial : ℝ))
  | 0, i, _ => by
    rw [iterStageCoeff_zero, add_zero, div_self]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  | l + 1, i, hli => by
    rw [iterStageCoeff_succ]
    let j₀ : Fin p := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have hji : i.val = j₀.val + 1 := by dsimp only [j₀]; omega
      have hlj : l ≤ j₀.val := by dsimp only [j₀]; omega
      rw [linearTaylorTableau_matrix_apply, ite_eq_left hji,
        iterStageCoeff_linearTaylorTableau p l j₀ hlj]
      have hsub2 : p - j₀.val + l = p - i.val + (l + 1) := by dsimp only [j₀]; omega
      have hsub1 : p - j₀.val = p - i.val + 1 := by dsimp only [j₀]; omega
      rw [hsub2, hsub1, Nat.factorial_succ (p - i.val)]
      have hnz1 : ((p - i.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hnz2 : (((p - i.val + (l + 1)).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp
    · intro m _ hne
      rw [linearTaylorTableau_matrix_apply, ite_eq_right]
      · simp
      · intro heq
        apply hne
        ext
        dsimp only [j₀]
        omega
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem

/-- For every `p ≥ 1`, `linearTaylorTableau p` achieves linear-autonomous order `p`. -/
theorem linearTaylorTableau_isLinearAutonomousOrder {p : ℕ} (hp : 1 ≤ p) :
    (linearTaylorTableau p).IsLinearAutonomousOrder p := by
  intro l hl
  have hlp : l < p := Finset.mem_range.mp hl
  let iLast : Fin p := ⟨p - 1, by omega⟩
  rw [Finset.sum_eq_single iLast]
  · have hlast : iLast.val + 1 = p := by dsimp only [iLast]; omega
    have hli : l ≤ iLast.val := by dsimp only [iLast]; omega
    rw [linearTaylorTableau_weights_apply, ite_eq_left hlast, one_mul,
      iterStageCoeff_linearTaylorTableau p l iLast hli]
    have hpi : p - iLast.val = 1 := by dsimp only [iLast]; omega
    rw [hpi, Nat.factorial_one, Nat.cast_one, add_comm 1 l]
  · intro i _ hne
    rw [linearTaylorTableau_weights_apply, ite_eq_right]
    · simp
    · intro heq
      apply hne
      ext
      dsimp only [iLast]
      omega
  · intro hmem
    exact absurd (Finset.mem_univ iLast) hmem

end LinearTaylorTableau

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Forward Euler achieves linear-autonomous order `1`. -/
theorem forwardEulerTableau_isLinearAutonomousOrder_one :
    forwardEulerTableau.IsLinearAutonomousOrder 1 := by
  intro l hl
  have hl0 : l = 0 := Finset.mem_range.mp hl |> Nat.lt_one_iff.mp
  subst hl0
  simp

/-- Forward Euler violates linear-autonomous order `2`. -/
theorem not_forwardEulerTableau_isLinearAutonomousOrder_two :
    ¬ forwardEulerTableau.IsLinearAutonomousOrder 2 := fun h ↦ by
  have h1 := h 1 (Finset.mem_range.mpr (by omega))
  norm_num [iterStageCoeff_succ] at h1

/-- Explicit 2-stage Heun achieves linear-autonomous order `2`. -/
theorem heunTableau_isLinearAutonomousOrder_two :
    heunTableau.IsLinearAutonomousOrder 2 := by
  intro l hl
  have hl2 : l < 2 := Finset.mem_range.mp hl
  interval_cases l
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two, iterStageCoeff_succ]

/-- Explicit 2-stage Heun violates linear-autonomous order `3`. -/
theorem not_heunTableau_isLinearAutonomousOrder_three :
    ¬ heunTableau.IsLinearAutonomousOrder 3 := fun h ↦ by
  have h2 := h 2 (Finset.mem_range.mpr (by omega))
  norm_num [Fin.sum_univ_two, iterStageCoeff_succ] at h2

/-- Nontrivial positive and negative witness separating `IsLinearAutonomousOrder` on explicit
2-stage tableaus (`heunTableau` vs `linearTaylorTableau 2` and order `3`). -/
theorem exists_isLinearAutonomousOrder_and_not :
    (∃ T : ButcherTableau 2, T.IsExplicit ∧ T.IsLinearAutonomousOrder 2) ∧
      (∃ T : ButcherTableau 2, T.IsExplicit ∧ ¬ T.IsLinearAutonomousOrder 3) :=
  ⟨⟨linearTaylorTableau 2, linearTaylorTableau_isExplicit 2,
      linearTaylorTableau_isLinearAutonomousOrder (by omega)⟩,
    ⟨heunTableau, heunTableau_isExplicit, not_heunTableau_isLinearAutonomousOrder_three⟩⟩

/-- On any nontrivial real normed space `E`, `perturbedExplicitStep` strictly differs from
`explicitStep` for Heun's tableau under a constant nonzero stage perturbation. -/
theorem exists_perturbedExplicitStep_ne_explicitStep {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f fPert : E → E) (h : ℝ) (y₀ : E),
      heunTableau.perturbedExplicitStep f fPert h y₀ ≠ heunTableau.explicitStep f h y₀ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨id, fun _ ↦ v, 1, 0, ?_⟩
  intro heq
  rw [perturbedExplicitStep_apply, explicitStep_eq_add_smul, Fin.sum_univ_two, Fin.sum_univ_two]
    at heq
  simp only [Fin.isValue, heunTableau_weights_apply, heunTableau_explicitStages_zero,
    heunTableau_explicitStages_one, id_eq, zero_add, one_smul, smul_zero, add_zero] at heq
  have hv0 : (1 / 2 : ℝ) • v = 0 := heq
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  exact hv ((smul_eq_zero.mp hv0).resolve_left hne)

end Witnesses

end ButcherTableau
