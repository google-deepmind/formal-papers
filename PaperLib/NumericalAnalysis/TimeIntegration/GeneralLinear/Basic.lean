module

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# General Linear Time-Integration Methods: Stage Propagation, Strict Stability, and Base Cases

Core theory of $r$-stage general linear time-integration methods on real vector and Banach spaces:
stage propagation operators $B \otimes I_E$, one-step stage maps, iterated discrete trajectories,
strict zero-stability (uniform $\ell^\infty$ power boundedness together with a simple principal
eigenvalue at $1$ and no other eigenvalues on the unit circle), and asymptotic starting-error
expansions.

Under standard Lean axioms, we establish three foundational results:
1. Smooth starting-procedure Taylor expansion (`hasStageStartingExpansion_of_contDiff`), deriving a
   truncated stage starting expansion of arbitrary length $L$ on any real Banach space from
   $C^{p+L}$ smoothness and an $O(h^p)$ starting bound.
2. An unconditional scalar forward Euler global error expansion
   (`forwardEulerLinearGLM_asymptotic_expansion`) for the test problem $y' = y$, $y(0) = 1$,
   proving $(1 + h)^N = e^{Nh} - \frac{1}{2} h (Nh) e^{Nh} + O(h^2)$ uniformly for $Nh \le 1$.
3. Sharpness of strict stability (`parasiticOscillationGLM_no_asymptotic_expansion`), exhibiting a
   power-bounded $2$-stage method with a parasitic eigenvalue $-1$ on the unit circle whose
   trajectories violate any smooth leading-order global error expansion.

## Main declarations

- `NumericalAnalysis.GeneralLinearMethod`, `NumericalAnalysis.stageAction`,
  `NumericalAnalysis.GeneralLinearMethod.step`,
  `NumericalAnalysis.GeneralLinearMethod.trajectory`: stage propagation action, single-step map,
  and iterated discrete stage trajectories.
- `NumericalAnalysis.norm_stageAction_le`: operator-norm bound
  $\|(B \otimes I_E) Y\|_\infty \le \|B\|_\infty \|Y\|_\infty$.
- `NumericalAnalysis.GeneralLinearMethod.IsStrictlyStable`,
  `NumericalAnalysis.HasStageStartingExpansion`: strict stability and truncated stage starting
  error expansions.
- `NumericalAnalysis.hasStageStartingExpansion_of_contDiff`: $C^{p+L}$ Banach-space starting
  expansion theorem.
- `NumericalAnalysis.forwardEulerLinearGLM`,
  `NumericalAnalysis.isStrictlyStable_forwardEulerLinearGLM`,
  `NumericalAnalysis.forwardEulerLinearGLM_trajectory_apply`,
  `NumericalAnalysis.forwardEulerLinearGLM_asymptotic_expansion`: unconditional forward Euler base
  case.
- `NumericalAnalysis.parasiticOscillationGLM`,
  `NumericalAnalysis.parasiticOscillationGLM_powerBounded`,
  `NumericalAnalysis.not_isStrictlyStable_parasiticOscillationGLM`,
  `NumericalAnalysis.parasiticOscillationGLM_no_asymptotic_expansion`: power-bounded parasitic-root
  counterexample refuting smooth global error expansions without strict stability.

## References

* Imre Fekete, Lajos Lóczi, *Linear multistep methods with repeated global Richardson
  extrapolation*, arXiv:2307.01345 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace NumericalAnalysis

open Polynomial

/-! ### Stage propagation action, single-step map, and discrete trajectories -/

/-- An $r$-stage general linear time-integration method on a state space $E$, specified by its
stage propagation matrix $B \in \mathbb{R}^{r \times r}$ and stage increment map
$\Phi : \mathbb{R} \to E^r \to \mathbb{R} \to E^r$ representing the discrete update
$Y^{[n+1]} = (B \otimes I_E) Y^{[n]} + h\,\Phi(t_n, Y^{[n]}, h)$. -/
@[ext]
structure GeneralLinearMethod (r : ℕ) (E : Type u) where
  /-- Stage propagation matrix $B \in \mathbb{R}^{r \times r}$. -/
  propMatrix : Matrix (Fin r) (Fin r) ℝ
  /-- Stage increment map $\Phi(t, Y, h)$ taking $(t, Y, h) \in \mathbb{R} \times E^r \times
  \mathbb{R}$ to $E^r$. -/
  increment : ℝ → (Fin r → E) → ℝ → (Fin r → E)

section StageAlgebra

variable {r : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Tensor-product stage propagation action $(B \otimes I_E) Y$ of a real $r \times r$ matrix $B$
on a stage vector $Y \in E^r$, given componentwise by $((B \otimes I_E) Y)_i = \sum_j B_{ij} Y_j$.
-/
def stageAction (B : Matrix (Fin r) (Fin r) ℝ) (Y : Fin r → E) : Fin r → E :=
  fun i ↦ ∑ j : Fin r, B i j • Y j

/-- Unapplied definitional unfolding of `stageAction`. -/
theorem stageAction_def (B : Matrix (Fin r) (Fin r) ℝ) (Y : Fin r → E) :
    stageAction B Y = fun i ↦ ∑ j : Fin r, B i j • Y j := by
  rfl

/-- Componentwise evaluation of `stageAction`. -/
@[simp, grind =]
theorem stageAction_apply (B : Matrix (Fin r) (Fin r) ℝ) (Y : Fin r → E) (i : Fin r) :
    stageAction B Y i = ∑ j : Fin r, B i j • Y j := by
  rfl

/-- `stageAction` sends the zero stage vector to zero. -/
@[simp]
theorem stageAction_zero (B : Matrix (Fin r) (Fin r) ℝ) :
    stageAction B (0 : Fin r → E) = 0 := by
  ext i
  simp

/-- The zero matrix acts as zero on every stage vector. -/
@[simp]
theorem zero_stageAction (Y : Fin r → E) :
    stageAction (0 : Matrix (Fin r) (Fin r) ℝ) Y = 0 := by
  ext i
  simp

/-- Additivity of `stageAction` in the stage vector argument. -/
theorem stageAction_add (B : Matrix (Fin r) (Fin r) ℝ) (Y₁ Y₂ : Fin r → E) :
    stageAction B (Y₁ + Y₂) = stageAction B Y₁ + stageAction B Y₂ := by
  ext i
  simp [smul_add, Finset.sum_add_distrib]

/-- Additivity of `stageAction` in the matrix argument. -/
theorem add_stageAction (A B : Matrix (Fin r) (Fin r) ℝ) (Y : Fin r → E) :
    stageAction (A + B) Y = stageAction A Y + stageAction B Y := by
  ext i
  simp [add_smul, Finset.sum_add_distrib]

/-- Compatibility of `stageAction` with subtraction in the stage vector argument. -/
theorem stageAction_sub (B : Matrix (Fin r) (Fin r) ℝ) (Y₁ Y₂ : Fin r → E) :
    stageAction B (Y₁ - Y₂) = stageAction B Y₁ - stageAction B Y₂ := by
  ext i
  simp [smul_sub, Finset.sum_sub_distrib]

/-- Compatibility of `stageAction` with subtraction in the matrix argument. -/
theorem sub_stageAction (A B : Matrix (Fin r) (Fin r) ℝ) (Y : Fin r → E) :
    stageAction (A - B) Y = stageAction A Y - stageAction B Y := by
  ext i
  simp [sub_smul, Finset.sum_sub_distrib]

/-- Real scalar homogeneity of `stageAction` in the stage vector argument. -/
theorem stageAction_smul (B : Matrix (Fin r) (Fin r) ℝ) (c : ℝ) (Y : Fin r → E) :
    stageAction B (c • Y) = c • stageAction B Y := by
  ext i
  simp only [stageAction_apply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm]

/-- Real scalar homogeneity of `stageAction` in the matrix argument. -/
theorem smul_stageAction (c : ℝ) (B : Matrix (Fin r) (Fin r) ℝ) (Y : Fin r → E) :
    stageAction (c • B) Y = c • stageAction B Y := by
  ext i
  simp [Matrix.smul_apply, mul_smul, Finset.smul_sum]

/-- The $r \times r$ identity matrix acts as the identity on $E^r$. -/
@[simp]
theorem stageAction_one (Y : Fin r → E) :
    stageAction (1 : Matrix (Fin r) (Fin r) ℝ) Y = Y := by
  ext i
  simp [Matrix.one_apply]

/-- Associativity of `stageAction` with matrix multiplication:
$((A B) \otimes I_E) Y = (A \otimes I_E) ((B \otimes I_E) Y)$. -/
theorem stageAction_mul (A B : Matrix (Fin r) (Fin r) ℝ) (Y : Fin r → E) :
    stageAction (A * B) Y = stageAction A (stageAction B Y) := by
  ext i
  simp only [stageAction_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

/-- One-step update map $Y \mapsto (B \otimes I_E) Y + h\,\Phi(t, Y, h)$ of a general linear
method at time $t$ and step size $h$. -/
def GeneralLinearMethod.step (G : GeneralLinearMethod r E) (t h : ℝ)
    (Y : Fin r → E) : Fin r → E :=
  stageAction G.propMatrix Y + h • G.increment t Y h

/-- Unapplied definitional unfolding of `GeneralLinearMethod.step`. -/
theorem GeneralLinearMethod.step_def (G : GeneralLinearMethod r E) :
    G.step = fun t h Y ↦ stageAction G.propMatrix Y + h • G.increment t Y h := by
  rfl

/-- Evaluation of `GeneralLinearMethod.step` at $(t, h, Y)$. -/
@[simp, grind =]
theorem GeneralLinearMethod.step_apply (G : GeneralLinearMethod r E) (t h : ℝ)
    (Y : Fin r → E) :
    G.step t h Y = stageAction G.propMatrix Y + h • G.increment t Y h := by
  rfl

/-- Discrete stage trajectory $n \mapsto Y^{[n]}$ generated by iterating `G.step` from initial
stage vector $Y_0$ along the uniform grid $t_n = t_0 + n h$. -/
def GeneralLinearMethod.trajectory (G : GeneralLinearMethod r E) (t₀ h : ℝ)
    (Y₀ : Fin r → E) : ℕ → Fin r → E
  | 0 => Y₀
  | n + 1 => G.step (t₀ + (n : ℝ) * h) h (G.trajectory t₀ h Y₀ n)

/-- Initial condition of `GeneralLinearMethod.trajectory` at step $0$. -/
@[simp, grind =]
theorem GeneralLinearMethod.trajectory_zero (G : GeneralLinearMethod r E) (t₀ h : ℝ)
    (Y₀ : Fin r → E) :
    G.trajectory t₀ h Y₀ 0 = Y₀ := by
  rfl

/-- Recurrence step of `GeneralLinearMethod.trajectory` from $n$ to $n + 1$. -/
@[simp, grind =]
theorem GeneralLinearMethod.trajectory_succ (G : GeneralLinearMethod r E) (t₀ h : ℝ)
    (Y₀ : Fin r → E) (n : ℕ) :
    G.trajectory t₀ h Y₀ (n + 1) =
      G.step (t₀ + (n : ℝ) * h) h (G.trajectory t₀ h Y₀ n) := by
  rfl

/-- Pattern-matching characterization of `GeneralLinearMethod.trajectory`. -/
theorem GeneralLinearMethod.trajectory_def (G : GeneralLinearMethod r E) (t₀ h : ℝ)
    (Y₀ : Fin r → E) (n : ℕ) :
    G.trajectory t₀ h Y₀ n =
      match n with
      | 0 => Y₀
      | m + 1 => G.step (t₀ + (m : ℝ) * h) h (G.trajectory t₀ h Y₀ m) := by
  cases n <;> rfl

end StageAlgebra

section StageNorm

variable {r : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the maximum stage norm on $E^r$, the tensor-product stage operator $B \otimes I_E$ has
operator norm bounded above by the row-sum matrix norm $\|B\|_\infty$:
$\|(B \otimes I_E) Y\| \le \|B\|_\infty \|Y\|$. -/
theorem norm_stageAction_le (B : Matrix (Fin r) (Fin r) ℝ) (Y : Fin r → E) :
    ‖stageAction B Y‖ ≤ LinearMultistep.matrixInfNorm B * ‖Y‖ := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (LinearMultistep.matrixInfNorm_nonneg B) (norm_nonneg Y))).mpr fun i ↦ ?_
  rw [stageAction_apply]
  calc
    ‖∑ j : Fin r, B i j • Y j‖
        ≤ ∑ j : Fin r, ‖B i j • Y j‖ := norm_sum_le _ _
    _ = ∑ j : Fin r, |B i j| * ‖Y j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin r, |B i j| * ‖Y‖ :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm Y j) (abs_nonneg _)
    _ = (∑ j : Fin r, |B i j|) * ‖Y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ LinearMultistep.matrixInfNorm B * ‖Y‖ :=
        mul_le_mul_of_nonneg_right (LinearMultistep.row_sum_le_matrixInfNorm B i) (norm_nonneg Y)

end StageNorm

/-! ### Strict stability and starting-error expansions -/

/-- A general linear method is *strictly stable* if the powers of its propagation matrix $B$ are
uniformly bounded in the row-sum norm $\|B^n\|_\infty \le K$ ($K \ge 1$), $\zeta = 1$ is a root of
the characteristic polynomial $\chi_B$, and every complex root $\zeta$ of $\chi_B$ satisfies
$|\zeta| \le 1$ with $|\zeta| = 1 \implies \zeta = 1$. -/
def GeneralLinearMethod.IsStrictlyStable {r : ℕ} {E : Type u}
    (G : GeneralLinearMethod r E) : Prop :=
  (∃ K ≥ (1 : ℝ), ∀ n : ℕ, LinearMultistep.matrixInfNorm (G.propMatrix ^ n) ≤ K) ∧
    Polynomial.aeval (1 : ℂ) G.propMatrix.charpoly = 0 ∧
    ∀ ζ : ℂ, Polynomial.aeval ζ G.propMatrix.charpoly = 0 →
      ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1)

/-- Definitional equality unfolding `GeneralLinearMethod.IsStrictlyStable`. -/
theorem GeneralLinearMethod.isStrictlyStable_def {r : ℕ} {E : Type u}
    (G : GeneralLinearMethod r E) :
    G.IsStrictlyStable =
      ((∃ K ≥ (1 : ℝ), ∀ n : ℕ, LinearMultistep.matrixInfNorm (G.propMatrix ^ n) ≤ K) ∧
        Polynomial.aeval (1 : ℂ) G.propMatrix.charpoly = 0 ∧
        ∀ ζ : ℂ, Polynomial.aeval ζ G.propMatrix.charpoly = 0 →
          ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1)) := by
  rfl

/-- Logical characterization of `GeneralLinearMethod.IsStrictlyStable`. -/
@[simp, grind =]
theorem GeneralLinearMethod.isStrictlyStable_iff {r : ℕ} {E : Type u}
    {G : GeneralLinearMethod r E} :
    G.IsStrictlyStable ↔
      (∃ K ≥ (1 : ℝ), ∀ n : ℕ, LinearMultistep.matrixInfNorm (G.propMatrix ^ n) ≤ K) ∧
        Polynomial.aeval (1 : ℂ) G.propMatrix.charpoly = 0 ∧
        ∀ ζ : ℂ, Polynomial.aeval ζ G.propMatrix.charpoly = 0 →
          ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1) := by
  rfl

/-- A starting procedure $Y_0 : \mathbb{R} \to E^r$ admits a *stage starting expansion* of order
$p$ and length $L$ relative to a reference stage profile $Z : \mathbb{R} \to \mathbb{R} \to E^r$ at
initial time $t_0$ on $(0, h_0]$ with remainder bound $C_{\mathrm{init}}$ if there exist
step-size-independent coefficients $c_0, \dots, c_{L-1} \in E^r$ and a remainder map
$R_0 : \mathbb{R} \to E^r$ such that for all $h \in (0, h_0]$,
$Y_0(h) - Z(t_0, h) = \sum_{q=0}^{L-1} h^{p+q} c_q + h^{p+L} R_0(h)$ with
$\|R_0(h)\| \le C_{\mathrm{init}}$. -/
def HasStageStartingExpansion {r : ℕ} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p L : ℕ) (Z : ℝ → ℝ → Fin r → E) (Y₀ : ℝ → Fin r → E) (t₀ h₀ C_init : ℝ) : Prop :=
  ∃ (c : ℕ → Fin r → E) (R₀ : ℝ → Fin r → E),
    ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
      Y₀ h - Z t₀ h =
        (∑ q ∈ Finset.range L, (h ^ (p + q)) • c q) + (h ^ (p + L)) • R₀ h ∧
      ‖R₀ h‖ ≤ C_init

/-- Definitional equality unfolding `HasStageStartingExpansion`. -/
theorem hasStageStartingExpansion_def {r : ℕ} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p L : ℕ) (Z : ℝ → ℝ → Fin r → E) (Y₀ : ℝ → Fin r → E) (t₀ h₀ C_init : ℝ) :
    HasStageStartingExpansion p L Z Y₀ t₀ h₀ C_init =
      (∃ (c : ℕ → Fin r → E) (R₀ : ℝ → Fin r → E),
        ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
          Y₀ h - Z t₀ h =
            (∑ q ∈ Finset.range L, (h ^ (p + q)) • c q) + (h ^ (p + L)) • R₀ h ∧
          ‖R₀ h‖ ≤ C_init) := by
  rfl

/-- Logical characterization of `HasStageStartingExpansion`. -/
@[simp, grind =]
theorem hasStageStartingExpansion_iff {r : ℕ} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p L : ℕ} {Z : ℝ → ℝ → Fin r → E} {Y₀ : ℝ → Fin r → E} {t₀ h₀ C_init : ℝ} :
    HasStageStartingExpansion p L Z Y₀ t₀ h₀ C_init ↔
      ∃ (c : ℕ → Fin r → E) (R₀ : ℝ → Fin r → E),
        ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
          Y₀ h - Z t₀ h =
            (∑ q ∈ Finset.range L, (h ^ (p + q)) • c q) + (h ^ (p + L)) • R₀ h ∧
          ‖R₀ h‖ ≤ C_init := by
  rfl

/-! ### Smooth Banach-space starting-procedure Taylor expansion -/

private lemma taylor_integral_at_zero {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : ℝ → F) (n : ℕ) (h : ℝ) (hg : ContDiff ℝ (n + 1 : ℕ) g) :
    g h =
      ∑ q ∈ Finset.range (n + 1),
        ((h ^ q / (q.factorial : ℝ)) • iteratedDeriv q g 0) +
      ∫ s in (0 : ℝ)..h, ((h - s) ^ n / (n.factorial : ℝ)) • iteratedDeriv (n + 1) g s := by
  rcases eq_or_ne (0 : ℝ) h with rfl | hh
  · simp [Finset.sum_range_succ']
  have hu : UniqueDiffOn ℝ (Set.uIcc 0 h) := uniqueDiffOn_uIcc hh
  have hrem := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := h) (n := n) hg.contDiffOn
  have hpoly : taylorWithinEval g n (Set.uIcc 0 h) 0 h =
      ∑ q ∈ Finset.range (n + 1),
        ((h ^ q / (q.factorial : ℝ)) • iteratedDeriv q g 0) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_le : (q : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)).trans (Nat.le_succ n)
    rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv hu (hg.contDiffAt.of_le hq_le)
      Set.left_mem_uIcc, div_eq_inv_mul]
  rw [hpoly, intervalIntegral.integral_congr fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hg.contDiffAt hs]] at hrem
  exact eq_add_of_sub_eq' hrem

private lemma norm_taylor_rem_at_zero_le {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ → F) (n : ℕ) (h B : ℝ) (hh : 0 ≤ h)
    (hφ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖φ s‖ ≤ B) :
    ‖∫ s in (0 : ℝ)..h, ((h - s) ^ n / (n.factorial : ℝ)) • φ s‖ ≤
      B * h ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hint : IntervalIntegrable (fun s ↦ ((h - s) ^ n / (n.factorial : ℝ)) * B)
      MeasureTheory.volume 0 h := Continuous.intervalIntegrable (by fun_prop) 0 h
  have hdom : ∀ s ∈ Set.Ioc (0 : ℝ) h,
      ‖((h - s) ^ n / (n.factorial : ℝ)) • φ s‖ ≤
        ((h - s) ^ n / (n.factorial : ℝ)) * B := by
    intro s hs
    have hs0 : 0 ≤ h - s := sub_nonneg.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hφ s (Set.Ioc_subset_Icc_self hs)) (by positivity)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hh
    (Filter.Eventually.of_forall hdom) hint
  have hint_pow : ∫ s in (0 : ℝ)..h, (h - s) ^ n / (n.factorial : ℝ) =
      h ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) h,
      sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, div_div,
      Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  rw [intervalIntegral.integral_mul_const, hint_pow] at h1
  exact h1.trans_eq (by ring)

private lemma exists_nonneg_bound_on_Icc {F : Type u} [NormedAddCommGroup F]
    {φ : ℝ → F} (hcont : Continuous φ) (h₀ : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) h₀, ‖φ s‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨max B 0, le_max_right B 0, fun s hs ↦ (hB s hs).trans (le_max_left B 0)⟩

private lemma eq_zero_of_le_mul_on_Ioc {A M h₀ : ℝ} (hA : 0 ≤ A) (hh₀ : 0 < h₀)
    (hle : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, A ≤ M * h) : A = 0 := by
  by_contra hne
  have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm hne)
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let h : ℝ := min h₀ (A / (2 * M'))
  have hh_pos : 0 < h := lt_min hh₀ (div_pos hpos (by positivity))
  have hh_mem : h ∈ Set.Ioc (0 : ℝ) h₀ := ⟨hh_pos, min_le_left _ _⟩
  have hh_le : h ≤ A / (2 * M') := min_le_right _ _
  have h1 : A ≤ M * h := hle h hh_mem
  have h2 : M * h ≤ M' * h := mul_le_mul_of_nonneg_right (le_max_left M 1) hh_pos.le
  have h3 : M' * h ≤ M' * (A / (2 * M')) := mul_le_mul_of_nonneg_left hh_le hM'_pos.le
  have h4 : M' * (A / (2 * M')) = A / 2 := by
    field_simp [hM'_pos.ne']
  linarith

/-- Smooth starting-procedure Taylor expansion on a real Banach space: if $h \mapsto Y_0(h) -
Z(t_0, h)$ is $C^{p+L}$ on $\mathbb{R}$ ($p \ge 1$) and satisfies $\|Y_0(h) - Z(t_0, h)\| \le
C_0 h^p$ for all $h \in (0, h_0]$ ($h_0 > 0$), then $Y_0$ admits a stage starting expansion of
order $p$ and length $L$ on $(0, h_0]$ with a nonnegative remainder constant $C_{\mathrm{init}}$.
-/
theorem hasStageStartingExpansion_of_contDiff
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r p : ℕ} (L : ℕ) (hp : 1 ≤ p)
    {Z : ℝ → ℝ → Fin r → E} {Y₀ : ℝ → Fin r → E} {t₀ h₀ C₀ : ℝ}
    (hh₀ : 0 < h₀)
    (hcd : ContDiff ℝ (p + L : ℕ) (fun h ↦ Y₀ h - Z t₀ h))
    (hbound : ∀ h ∈ Set.Ioc (0 : ℝ) h₀, ‖Y₀ h - Z t₀ h‖ ≤ C₀ * h ^ p) :
    ∃ C_init ≥ (0 : ℝ), HasStageStartingExpansion p L Z Y₀ t₀ h₀ C_init := by
  let g : ℝ → (Fin r → E) := fun h ↦ Y₀ h - Z t₀ h
  have hg_cd := contDiff_nat_iff_iteratedDeriv.mp hcd
  have hzero_deriv : ∀ q < p, iteratedDeriv q g 0 = 0 := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hqp
      have hq_cd : ContDiff ℝ (q + 1 : ℕ) g :=
        hcd.of_le (by exact_mod_cast (Nat.succ_le_of_lt hqp).trans (Nat.le_add_right p L))
      have hcont_q : Continuous (iteratedDeriv (q + 1) g) :=
        hg_cd.1 (q + 1) (by omega)
      obtain ⟨Bq, hBq0, hBq⟩ := exists_nonneg_bound_on_Icc hcont_q h₀
      let C' : ℝ := max C₀ 0
      have hC'0 : 0 ≤ C' := le_max_right C₀ 0
      let M : ℝ := C' * h₀ ^ (p - (q + 1)) + Bq / ((q + 1).factorial : ℝ)
      have hnorm_zero : ‖iteratedDeriv q g 0‖ / (q.factorial : ℝ) = 0 := by
        refine eq_zero_of_le_mul_on_Ioc (M := M) (by positivity) hh₀ fun h hh ↦ ?_
        have htaylor := taylor_integral_at_zero g q h hq_cd
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
          rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).trans hqp), smul_zero],
          zero_add] at htaylor
        have hterm_eq : ((h ^ q / (q.factorial : ℝ)) • iteratedDeriv q g 0) =
            g h - ∫ s in (0 : ℝ)..h,
              ((h - s) ^ q / (q.factorial : ℝ)) • iteratedDeriv (q + 1) g s :=
          eq_sub_of_add_eq htaylor.symm
        have hrem_le : ‖∫ s in (0 : ℝ)..h,
              ((h - s) ^ q / (q.factorial : ℝ)) • iteratedDeriv (q + 1) g s‖ ≤
            Bq * h ^ (q + 1) / ((q + 1).factorial : ℝ) :=
          norm_taylor_rem_at_zero_le _ q h Bq hh.1.le fun s hs ↦
            hBq s ⟨hs.1, hs.2.trans hh.2⟩
        have hg_le : ‖g h‖ ≤ C' * h ^ p :=
          (hbound h hh).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
            (pow_nonneg hh.1.le p))
        have hp_split : h ^ p ≤ h₀ ^ (p - (q + 1)) * h ^ (q + 1) := by
          have hp_eq : p = (p - (q + 1)) + (q + 1) := by omega
          conv_lhs => rw [hp_eq, pow_add]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hh.1.le hh.2 (p - (q + 1))) (pow_nonneg hh.1.le _)
        have hcomb : (h ^ q) * (‖iteratedDeriv q g 0‖ / (q.factorial : ℝ)) ≤
            (h ^ q) * (M * h) := by
          calc
            (h ^ q) * (‖iteratedDeriv q g 0‖ / (q.factorial : ℝ))
                = ‖(h ^ q / (q.factorial : ℝ)) • iteratedDeriv q g 0‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
                  (div_nonneg (pow_nonneg hh.1.le q) (Nat.cast_nonneg _))]
                ring
            _ ≤ ‖g h‖ + ‖∫ s in (0 : ℝ)..h,
                  ((h - s) ^ q / (q.factorial : ℝ)) • iteratedDeriv (q + 1) g s‖ := by
                rw [hterm_eq]
                exact norm_sub_le _ _
            _ ≤ C' * (h₀ ^ (p - (q + 1)) * h ^ (q + 1)) +
                  Bq * h ^ (q + 1) / ((q + 1).factorial : ℝ) :=
                add_le_add (hg_le.trans (mul_le_mul_of_nonneg_left hp_split hC'0)) hrem_le
            _ = (h ^ q) * (M * h) := by
                dsimp [M]
                rw [pow_succ h q]
                ring
        exact le_of_mul_le_mul_left hcomb (pow_pos hh.1 q)
      have hfac_ne : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
      exact norm_eq_zero.mp ((div_eq_zero_iff.mp hnorm_zero).resolve_right hfac_ne)
  let N : ℕ := p + L - 1
  have hN : N + 1 = p + L := by omega
  have hN_cd : ContDiff ℝ (N + 1 : ℕ) g := by rwa [hN]
  have hcont_N : Continuous (iteratedDeriv (p + L) g) := hg_cd.1 (p + L) le_rfl
  obtain ⟨BN, hBN0, hBN⟩ := exists_nonneg_bound_on_Icc hcont_N h₀
  let C_init : ℝ := BN / ((p + L).factorial : ℝ)
  refine ⟨C_init, by positivity, ?_⟩
  rw [hasStageStartingExpansion_iff]
  let c : ℕ → Fin r → E := fun q ↦
    (((p + q).factorial : ℝ))⁻¹ • iteratedDeriv (p + q) g 0
  let R₀ : ℝ → Fin r → E := fun h ↦
    (h ^ (p + L))⁻¹ • ∫ s in (0 : ℝ)..h,
      ((h - s) ^ N / (N.factorial : ℝ)) • iteratedDeriv (p + L) g s
  refine ⟨c, R₀, fun h hh ↦ ⟨?_, ?_⟩⟩
  · have htaylor := taylor_integral_at_zero g N h hN_cd
    rw [hN, Finset.sum_range_add, Finset.sum_eq_zero fun j hj ↦ by
      rw [hzero_deriv j (Finset.mem_range.mp hj), smul_zero], zero_add] at htaylor
    have hsum_eq :
        (∑ q ∈ Finset.range L,
          ((h ^ (p + q) / ((p + q).factorial : ℝ)) • iteratedDeriv (p + q) g 0)) =
        ∑ q ∈ Finset.range L, (h ^ (p + q)) • c q := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp [c]
      rw [smul_smul, div_eq_mul_inv]
    have hrem_eq : (h ^ (p + L)) • R₀ h =
        ∫ s in (0 : ℝ)..h,
          ((h - s) ^ N / (N.factorial : ℝ)) • iteratedDeriv (p + L) g s := by
      dsimp [R₀]
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero (p + L) hh.1.ne'), one_smul]
    rw [← hsum_eq, hrem_eq]
    exact htaylor
  · have hrem_le := norm_taylor_rem_at_zero_le (iteratedDeriv (p + L) g) N h BN hh.1.le
      fun s hs ↦ hBN s ⟨hs.1, hs.2.trans hh.2⟩
    rw [hN] at hrem_le
    dsimp [R₀, C_init]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hh.1 (p + L)))]
    calc
      (h ^ (p + L))⁻¹ * ‖∫ s in (0 : ℝ)..h,
          ((h - s) ^ N / (N.factorial : ℝ)) • iteratedDeriv (p + L) g s‖
          ≤ (h ^ (p + L))⁻¹ * (BN * h ^ (p + L) / ((p + L).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hrem_le (inv_nonneg.mpr (pow_nonneg hh.1.le _))
      _ = BN / ((p + L).factorial : ℝ) := by
          have hh_ne : h ^ (p + L) ≠ 0 := pow_ne_zero (p + L) hh.1.ne'
          field_simp [hh_ne]

/-! ### Unconditional forward Euler base case -/

/-- The $1$-stage scalar general linear method representing forward Euler integration on the
linear test equation $y' = y$: propagation matrix $B = [1]$ and stage increment $\Phi(t, Y, h) = Y$.
-/
def forwardEulerLinearGLM : GeneralLinearMethod 1 ℝ where
  propMatrix := 1
  increment := fun _ Y _ ↦ Y

/-- Propagation matrix of `forwardEulerLinearGLM`. -/
@[simp, grind =]
theorem forwardEulerLinearGLM_propMatrix :
    forwardEulerLinearGLM.propMatrix = 1 := by
  rfl

/-- Increment map of `forwardEulerLinearGLM`. -/
@[simp, grind =]
theorem forwardEulerLinearGLM_increment (t : ℝ) (Y : Fin 1 → ℝ) (h : ℝ) :
    forwardEulerLinearGLM.increment t Y h = Y := by
  rfl

/-- `forwardEulerLinearGLM` is strictly stable: $\|I_1^n\|_\infty = 1$ and $\chi_{I_1}(\zeta) =
\zeta - 1$ has the unique simple root $\zeta = 1$. -/
theorem isStrictlyStable_forwardEulerLinearGLM :
    forwardEulerLinearGLM.IsStrictlyStable := by
  rw [GeneralLinearMethod.isStrictlyStable_iff, forwardEulerLinearGLM_propMatrix]
  refine ⟨⟨1, le_rfl, fun n ↦ ?_⟩, ?_, fun ζ hζ ↦ ?_⟩
  · rw [one_pow, LinearMultistep.matrixInfNorm_le_iff zero_le_one]
    intro i
    fin_cases i
    simp [Matrix.one_apply]
  · rw [Matrix.charpoly_one]
    simp
  · rw [Matrix.charpoly_one] at hζ
    simp only [Fintype.card_fin, pow_one, map_sub, aeval_X, map_one, sub_eq_zero] at hζ
    subst hζ
    exact ⟨by simp, fun _ ↦ rfl⟩

/-- Closed-form discrete trajectory of `forwardEulerLinearGLM` from unit initial condition
$Y_0 = (1)$: at step $N$, stage $0$ equals $(1 + h)^N$. -/
theorem forwardEulerLinearGLM_trajectory_apply (h : ℝ) (N : ℕ) :
    forwardEulerLinearGLM.trajectory 0 h (fun _ ↦ 1) N 0 = (1 + h) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp [ih, pow_succ', add_mul, mul_comm h]

private lemma log_one_add_sub_quadratic_bounds {h : ℝ} (hh0 : 0 ≤ h) :
    0 ≤ Real.log (1 + h) - (h - h ^ 2 / 2) ∧
      Real.log (1 + h) - (h - h ^ 2 / 2) ≤ h ^ 3 / 3 := by
  let f₁ : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2)
  let f₂ : ℝ → ℝ := fun u ↦ u ^ 3 / 3 - (Real.log (1 + u) - (u - u ^ 2 / 2))
  have hderiv₁ : ∀ u ≥ (0 : ℝ), HasDerivAt f₁ (u ^ 2 / (1 + u)) u := fun u hu ↦ by
    have h1u : (0 : ℝ) < 1 + u := by linarith
    have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 : ℝ) / (1 + u)) u :=
      ((hasDerivAt_id' u).const_add 1).log h1u.ne'
    have hd_quad : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - u) u := by
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (2 * u ^ (2 - 1) / 2) u :=
        (hasDerivAt_pow 2 u).div_const 2
      convert (hasDerivAt_id' u).sub hd2 using 1
      ring
    convert hd_log.sub hd_quad using 1
    field_simp [h1u.ne']
    ring
  have hderiv₂ : ∀ u ≥ (0 : ℝ), HasDerivAt f₂ (u ^ 3 / (1 + u)) u := fun u hu ↦ by
    have h1u : (0 : ℝ) < 1 + u := by linarith
    have hd_cub : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (u ^ 2) u := by
      convert (hasDerivAt_pow 3 u).div_const 3 using 1
      ring
    convert hd_cub.sub (hderiv₁ u hu) using 1
    field_simp [h1u.ne']
    ring
  have hmono₁ : MonotoneOn f₁ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu ↦ (hderiv₁ u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hderiv₁ u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : (0 : ℝ) ≤ u := interior_subset hu
      rw [(hderiv₁ u hu0).deriv]
      positivity
  have hmono₂ : MonotoneOn f₂ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu ↦ (hderiv₂ u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦ (hderiv₂ u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : (0 : ℝ) ≤ u := interior_subset hu
      rw [(hderiv₂ u hu0).deriv]
      positivity
  have h1 : f₁ 0 ≤ f₁ h := hmono₁ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh0) hh0
  have h2 : f₂ 0 ≤ f₂ h := hmono₂ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hh0) hh0
  simp only [f₁, f₂, add_zero, Real.log_one] at h1 h2
  constructor <;> linarith

/-- Unconditional scalar base case of the global error expansion for `forwardEulerLinearGLM`:
there exists $C \ge 0$ such that for every $h \in (0, 1/2]$ and every $N \in \mathbb{N}$ with
$N h \le 1$, the forward Euler trajectory $Y^{[N]}_0 = (1 + h)^N$ satisfies
$|(1 + h)^N - e^{N h} - h\,(-\frac{1}{2} (N h) e^{N h})| \le C h^2$. -/
theorem forwardEulerLinearGLM_asymptotic_expansion :
    ∃ C ≥ (0 : ℝ), ∀ h ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ N : ℕ, (N : ℝ) * h ≤ 1 →
      |forwardEulerLinearGLM.trajectory 0 h (fun _ ↦ 1) N 0 - Real.exp ((N : ℝ) * h) -
        h * (-(1 / 2 : ℝ) * ((N : ℝ) * h) * Real.exp ((N : ℝ) * h))| ≤ C * h ^ 2 := by
  refine ⟨(4 / 3 : ℝ) * Real.exp 1, by positivity, fun h hh N hNh ↦ ?_⟩
  rw [forwardEulerLinearGLM_trajectory_apply]
  obtain ⟨hh_pos, hh_half⟩ := hh
  have h1h_pos : 0 < 1 + h := by linarith
  let t : ℝ := (N : ℝ) * h
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := hNh
  let rem : ℝ := Real.log (1 + h) - (h - h ^ 2 / 2)
  obtain ⟨hrem0, hrem_ub⟩ := log_one_add_sub_quadratic_bounds hh_pos.le
  have hNrem0 : 0 ≤ (N : ℝ) * rem := by positivity
  have hNrem_ub : (N : ℝ) * rem ≤ h ^ 2 / 3 := by
    calc
      (N : ℝ) * rem ≤ (N : ℝ) * (h ^ 3 / 3) :=
          mul_le_mul_of_nonneg_left hrem_ub (Nat.cast_nonneg N)
      _ = t * (h ^ 2 / 3) := by
          dsimp [t]
          ring
      _ ≤ 1 * (h ^ 2 / 3) := mul_le_mul_of_nonneg_right ht1 (by positivity)
      _ = h ^ 2 / 3 := one_mul _
  let x : ℝ := (N : ℝ) * Real.log (1 + h) - t
  have hx_eq : x = -(1 / 2 : ℝ) * t * h + (N : ℝ) * rem := by
    dsimp [x, t, rem]
    ring
  have hx_abs_le_h : |x| ≤ h := by
    rw [hx_eq, abs_le]
    have hth0 : 0 ≤ t * h := by positivity
    have hth : t * h ≤ h := by nlinarith
    have hh2 : h ^ 2 ≤ h / 2 := by nlinarith
    constructor <;> linarith
  have hx_abs_le_one : |x| ≤ 1 := by linarith
  have hx_sq : x ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs x, ← sq_abs h]
    exact pow_le_pow_left₀ (abs_nonneg x) (hx_abs_le_h.trans (le_abs_self h)) 2
  have hpow_eq : (1 + h) ^ N = Real.exp t * Real.exp x := by
    rw [← Real.exp_add, show t + x = (N : ℝ) * Real.log (1 + h) by dsimp [x]; ring,
      mul_comm (N : ℝ), Real.exp_mul, Real.exp_log h1h_pos, Real.rpow_natCast]
  have herr_eq :
      (1 + h) ^ N - Real.exp t - h * (-(1 / 2 : ℝ) * t * Real.exp t) =
        Real.exp t * ((Real.exp x - 1 - x) + (N : ℝ) * rem) := by
    rw [hpow_eq, hx_eq]
    ring
  have hexp_le : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht1
  have hexp_quad : |Real.exp x - 1 - x| ≤ x ^ 2 :=
    Real.abs_exp_sub_one_sub_id_le hx_abs_le_one
  change |(1 + h) ^ N - Real.exp t - h * (-(1 / 2 : ℝ) * t * Real.exp t)| ≤
    ((4 / 3 : ℝ) * Real.exp 1) * h ^ 2
  rw [herr_eq, abs_mul, abs_of_pos (Real.exp_pos t)]
  calc
    Real.exp t * |(Real.exp x - 1 - x) + (N : ℝ) * rem|
        ≤ Real.exp 1 * (|Real.exp x - 1 - x| + |(N : ℝ) * rem|) :=
        mul_le_mul hexp_le (abs_add_le _ _) (abs_nonneg _) (Real.exp_pos 1).le
    _ ≤ Real.exp 1 * (x ^ 2 + h ^ 2 / 3) := by
        rw [abs_of_nonneg hNrem0]
        exact mul_le_mul_of_nonneg_left (add_le_add hexp_quad hNrem_ub) (Real.exp_pos 1).le
    _ ≤ Real.exp 1 * (h ^ 2 + h ^ 2 / 3) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
    _ = ((4 / 3 : ℝ) * Real.exp 1) * h ^ 2 := by ring

/-! ### Sharpness of strict stability: parasitic unit-circle oscillation counterexample -/

/-- A $2$-stage scalar general linear method with diagonal propagation matrix
$B = \mathrm{diag}(1, -1)$ and zero increment $\Phi \equiv 0$, representing pure propagation with a
simple parasitic root $\zeta = -1$ on the unit circle. -/
def parasiticOscillationGLM : GeneralLinearMethod 2 ℝ where
  propMatrix := Matrix.of ![![1, 0], ![0, -1]]
  increment := fun _ _ _ ↦ 0

/-- Propagation matrix of `parasiticOscillationGLM`. -/
@[simp, grind =]
theorem parasiticOscillationGLM_propMatrix :
    parasiticOscillationGLM.propMatrix = Matrix.of ![![1, 0], ![0, -1]] := by
  rfl

/-- Increment map of `parasiticOscillationGLM`. -/
@[simp, grind =]
theorem parasiticOscillationGLM_increment (t : ℝ) (Y : Fin 2 → ℝ) (h : ℝ) :
    parasiticOscillationGLM.increment t Y h = 0 := by
  rfl

private lemma parasiticOscillationGLM_propMatrix_pow (n : ℕ) :
    parasiticOscillationGLM.propMatrix ^ n =
      Matrix.of ![![1, 0], ![0, (-1 : ℝ) ^ n]] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [pow_succ', ih, parasiticOscillationGLM_propMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ']

/-- `parasiticOscillationGLM` is zero-stable (power-bounded): every power of its propagation
matrix has row-sum norm equal to $1$. -/
theorem parasiticOscillationGLM_powerBounded (n : ℕ) :
    LinearMultistep.matrixInfNorm (parasiticOscillationGLM.propMatrix ^ n) = 1 := by
  rw [parasiticOscillationGLM_propMatrix_pow]
  apply le_antisymm
  · rw [LinearMultistep.matrixInfNorm_le_iff zero_le_one]
    intro i
    fin_cases i
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two]
  · have hrow := LinearMultistep.row_sum_le_matrixInfNorm
      (Matrix.of ![![(1 : ℝ), 0], ![0, (-1 : ℝ) ^ n]]) 0
    simpa [Fin.sum_univ_two] using hrow

/-- `parasiticOscillationGLM` is *not* strictly stable because $\zeta = -1$ is a root of its
characteristic polynomial $\chi_B(\zeta) = \zeta^2 - 1$ on the unit circle distinct from $1$. -/
theorem not_isStrictlyStable_parasiticOscillationGLM :
    ¬ parasiticOscillationGLM.IsStrictlyStable := by
  intro hstab
  rw [GeneralLinearMethod.isStrictlyStable_iff] at hstab
  have hchar : parasiticOscillationGLM.propMatrix.charpoly = X ^ 2 - 1 := by
    rw [Matrix.charpoly_fin_two, parasiticOscillationGLM_propMatrix]
    have htr : (Matrix.of ![![(1 : ℝ), 0], ![0, -1]]).trace = 0 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hdet : (Matrix.of ![![(1 : ℝ), 0], ![0, -1]]).det = -1 := by
      simp [Matrix.det_fin_two]
    rw [htr, hdet, map_zero, zero_mul, sub_zero, map_neg, map_one]
    ring
  have hroot : Polynomial.aeval (-1 : ℂ) parasiticOscillationGLM.propMatrix.charpoly = 0 := by
    rw [hchar]
    simp
  have h1 : (-1 : ℂ) = 1 := (hstab.2.2 (-1 : ℂ) hroot).2 (by simp)
  norm_num at h1

private lemma parasiticOscillationGLM_trajectory_eq (h : ℝ) (N : ℕ) :
    parasiticOscillationGLM.trajectory 0 h ![0, h] N = ![0, (-1 : ℝ) ^ N * h] := by
  induction N with
  | zero =>
    ext i
    fin_cases i <;> simp
  | succ n ih =>
    rw [GeneralLinearMethod.trajectory_succ, GeneralLinearMethod.step_apply,
      parasiticOscillationGLM_increment, smul_zero, add_zero, ih,
      parasiticOscillationGLM_propMatrix]
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two, pow_succ', neg_mul]

/-- Sharpness of strict stability for smooth global error expansions: although
`parasiticOscillationGLM` is power-bounded (`parasiticOscillationGLM_powerBounded`) and the
starting vector $Y_0(h) = (0, h)^\top$ satisfies a smooth order-$1$ starting expansion relative to
$Z \equiv 0$, there exist no $h^* > 0$, leading error coefficient $e_0 : \mathbb{R} \to
\mathbb{R}^2$, and remainder constant $C_{\mathrm{rem}} \ge 0$ such that
$\|Y^{[N]} - h\,e_0(N h)\| \le C_{\mathrm{rem}} h^2$ holds for all $h \in (0, h^*]$ and $N \in
\mathbb{N}$ with $1/2 \le N h \le 1$. -/
theorem parasiticOscillationGLM_no_asymptotic_expansion :
    ¬ ∃ (hStar : ℝ) (e₀ : ℝ → Fin 2 → ℝ) (C_rem : ℝ),
      0 < hStar ∧ 0 ≤ C_rem ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ N : ℕ,
        (1 / 2 : ℝ) ≤ (N : ℝ) * h →
        (N : ℝ) * h ≤ 1 →
        ‖parasiticOscillationGLM.trajectory 0 h ![0, h] N -
          h • e₀ ((N : ℝ) * h)‖ ≤ C_rem * h ^ 2 := by
  rintro ⟨hStar, e₀, C_rem, hhStar, hC_rem, hbound⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / hStar) (max C_rem 1))
  have hm_one : (1 : ℝ) < (m : ℝ) :=
    lt_of_le_of_lt ((le_max_right C_rem 1).trans (le_max_right _ _)) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans zero_lt_one hm_one
  have hm_hStar : 1 / hStar < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hm_C : C_rem < (m : ℝ) :=
    lt_of_le_of_lt ((le_max_left C_rem 1).trans (le_max_right _ _)) hm
  let N₁ : ℕ := 2 * m
  let N₂ : ℕ := 2 * m + 1
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by
    dsimp [N₁]
    push_cast
    linarith
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by
    dsimp [N₂]
    push_cast
    linarith
  let h₁ : ℝ := 1 / (N₁ : ℝ)
  let h₂ : ℝ := 1 / (N₂ : ℝ)
  have hh₁_pos : 0 < h₁ := div_pos one_pos hN₁_pos
  have hh₂_pos : 0 < h₂ := div_pos one_pos hN₂_pos
  have hN₁_gt : 1 / hStar < (N₁ : ℝ) := by
    dsimp [N₁]
    push_cast
    linarith
  have hh₁_lt : h₁ < hStar := by
    have h1 := one_div_lt_one_div_of_lt (div_pos one_pos hhStar) hN₁_gt
    rwa [one_div_one_div] at h1
  have hh₂_le_h₁ : h₂ ≤ h₁ :=
    one_div_le_one_div_of_le hN₁_pos (by dsimp [N₁, N₂]; push_cast; linarith)
  have hh₁_mem : h₁ ∈ Set.Ioc (0 : ℝ) hStar := ⟨hh₁_pos, hh₁_lt.le⟩
  have hh₂_mem : h₂ ∈ Set.Ioc (0 : ℝ) hStar := ⟨hh₂_pos, hh₂_le_h₁.trans hh₁_lt.le⟩
  have hprod₁ : (N₁ : ℝ) * h₁ = 1 := mul_one_div_cancel hN₁_pos.ne'
  have hprod₂ : (N₂ : ℝ) * h₂ = 1 := mul_one_div_cancel hN₂_pos.ne'
  have hCh₁_lt : C_rem * h₁ < 1 / 2 := by
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hN₁_eq : (N₁ : ℝ) = 2 * (m : ℝ) := by dsimp [N₁]; push_cast; rfl
    rw [show C_rem * h₁ = C_rem / (2 * (m : ℝ)) by dsimp [h₁]; rw [hN₁_eq]; ring]
    calc
      C_rem / (2 * (m : ℝ)) < (m : ℝ) / (2 * (m : ℝ)) :=
          div_lt_div_of_pos_right hm_C h2m_pos
      _ = 1 / 2 := by field_simp [hm_pos.ne']
  have hCh₂_lt : C_rem * h₂ < 1 / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh₂_le_h₁ hC_rem) hCh₁_lt
  have hb₁ := (norm_le_pi_norm _ 1).trans
    (hbound h₁ hh₁_mem N₁ (by linarith [hprod₁]) (by linarith [hprod₁]))
  rw [parasiticOscillationGLM_trajectory_eq, hprod₁] at hb₁
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero, Real.norm_eq_abs, N₁, pow_mul, neg_one_sq, one_pow, one_mul] at hb₁
  have habs₁ : |1 - e₀ 1 1| < 1 / 2 := by
    have hmul : h₁ * |1 - e₀ 1 1| ≤ h₁ * (C_rem * h₁) := by
      calc
        h₁ * |1 - e₀ 1 1| = |h₁ * (1 - e₀ 1 1)| := by
            rw [abs_mul, abs_of_pos hh₁_pos]
        _ = |h₁ - h₁ * e₀ 1 1| := by ring_nf
        _ ≤ C_rem * h₁ ^ 2 := hb₁
        _ = h₁ * (C_rem * h₁) := by ring
    exact lt_of_le_of_lt (le_of_mul_le_mul_left hmul hh₁_pos) hCh₁_lt
  have hb₂ := (norm_le_pi_norm _ 1).trans
    (hbound h₂ hh₂_mem N₂ (by linarith [hprod₂]) (by linarith [hprod₂]))
  rw [parasiticOscillationGLM_trajectory_eq, hprod₂] at hb₂
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
    Matrix.cons_val_zero, Real.norm_eq_abs, N₂, pow_add, pow_mul, neg_one_sq, one_pow,
    pow_one, one_mul, neg_mul] at hb₂
  have habs₂ : |-1 - e₀ 1 1| < 1 / 2 := by
    have hmul : h₂ * |-1 - e₀ 1 1| ≤ h₂ * (C_rem * h₂) := by
      calc
        h₂ * |-1 - e₀ 1 1| = |h₂ * (-1 - e₀ 1 1)| := by
            rw [abs_mul, abs_of_pos hh₂_pos]
        _ = |-h₂ - h₂ * e₀ 1 1| := by ring_nf
        _ ≤ C_rem * h₂ ^ 2 := hb₂
        _ = h₂ * (C_rem * h₂) := by ring
    exact lt_of_le_of_lt (le_of_mul_le_mul_left hmul hh₂_pos) hCh₂_lt
  obtain ⟨_, hu₁⟩ := abs_lt.mp habs₁
  obtain ⟨hl₂, _⟩ := abs_lt.mp habs₂
  linarith

end NumericalAnalysis
