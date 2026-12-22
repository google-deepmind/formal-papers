module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Newton--Kantorovich, Secant, and Halley Root-Finding Convergence Theory

Quantitative semilocal and local convergence theory for three classical root-finding methods under
standard Lean axioms:
1. **Kantorovich scalar majorant calculus**: `kantorovichMajorant`, `kantorovichMajorantDeriv`,
   `kantorovichMinorRoot`, `kantorovichMajorRoot`, `kantorovichMajorantSeq`, exact linear ($h=1/2$)
   and Gragg--Tapia ($h<1/2$) error formulas, and $t^* - t_k \le (\beta L 2^k)^{-1}(2h)^{2^k}$.
2. **Banach-space Newton--Kantorovich**: `newtonKantorovich_semilocal_convergence`,
   `newtonKantorovich_uniqueness_ball`, and `newtonKantorovich_uniqueness_closedBall_of_eq_half`.
3. **Secant method**: `secantStep`, `secantIter`, and `secant_goldenRatio_superlinear_order`.
4. **Halley's method**: `halleyStep`, `halleyIter`, and `halley_cubic_local_convergence`.
5. **Concrete non-degenerate witnesses** on real quadratic polynomials.

## References

* José Eduardo Carvajal-Rubio, Juan Diego Sánchez-Torres, Michael Defoort, Mohamed Djemai,
  Alexander G. Loukianov, *On the Efficient Implementation of an Implicit Discrete-Time
  Differentiator*, arXiv:2105.00126 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v
open Filter Set
open scoped Topology

namespace NumericalAnalysis.RootFinding

/-! ### 1. Kantorovich Scalar Majorant Calculus -/

/-- The Kantorovich quadratic scalar majorant $\psi(t) = \frac{\beta L}{2} t^2 - t + \eta$. -/
@[expose] noncomputable def kantorovichMajorant (β L η t : ℝ) : ℝ := (β * L / 2) * t ^ 2 - t + η

/-- Unfolding identity for `kantorovichMajorant`. -/
@[simp] theorem kantorovichMajorant_def (β L η t : ℝ) :
    kantorovichMajorant β L η t = (β * L / 2) * t ^ 2 - t + η := rfl

/-- Derivative of the Kantorovich quadratic scalar majorant, $\psi'(t) = \beta L t - 1$. -/
@[expose] noncomputable def kantorovichMajorantDeriv (β L t : ℝ) : ℝ := β * L * t - 1

/-- Unfolding identity for `kantorovichMajorantDeriv`. -/
@[simp] theorem kantorovichMajorantDeriv_def (β L t : ℝ) :
    kantorovichMajorantDeriv β L t = β * L * t - 1 := rfl

/-- Smaller root $t^* = (1 - \sqrt{1 - 2\beta L\eta}) / (\beta L)$ of the majorant. -/
@[expose] noncomputable def kantorovichMinorRoot (β L η : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 2 * (β * L * η))) / (β * L)

/-- Unfolding identity for `kantorovichMinorRoot`. -/
@[simp] theorem kantorovichMinorRoot_def (β L η : ℝ) :
    kantorovichMinorRoot β L η = (1 - Real.sqrt (1 - 2 * (β * L * η))) / (β * L) := rfl

/-- Larger root $t^{**} = (1 + \sqrt{1 - 2\beta L\eta}) / (\beta L)$ of the majorant. -/
@[expose] noncomputable def kantorovichMajorRoot (β L η : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 2 * (β * L * η))) / (β * L)

/-- Unfolding identity for `kantorovichMajorRoot`. -/
@[simp] theorem kantorovichMajorRoot_def (β L η : ℝ) :
    kantorovichMajorRoot β L η = (1 + Real.sqrt (1 - 2 * (β * L * η))) / (β * L) := rfl

/-- Scalar Newton majorant sequence with $t_0 = 0$ and $t_{k+1} = t_k - \psi(t_k)/\psi'(t_k)$. -/
@[expose] noncomputable def kantorovichMajorantSeq (β L η : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => let t := kantorovichMajorantSeq β L η k
    t - kantorovichMajorant β L η t / kantorovichMajorantDeriv β L t

/-- Base case of `kantorovichMajorantSeq`. -/
@[simp] theorem kantorovichMajorantSeq_zero (β L η : ℝ) : kantorovichMajorantSeq β L η 0 = 0 := rfl

/-- Inductive step of `kantorovichMajorantSeq`. -/
@[simp] theorem kantorovichMajorantSeq_succ (β L η : ℝ) (k : ℕ) :
    kantorovichMajorantSeq β L η (k + 1) = kantorovichMajorantSeq β L η k -
      kantorovichMajorant β L η (kantorovichMajorantSeq β L η k) /
        kantorovichMajorantDeriv β L (kantorovichMajorantSeq β L η k) := rfl

/-- `kantorovichMajorantDeriv` is the derivative of `kantorovichMajorant`. -/
theorem hasDerivAt_kantorovichMajorant (β L η t : ℝ) :
    HasDerivAt (kantorovichMajorant β L η) (kantorovichMajorantDeriv β L t) t := by
  have h2 := (((hasDerivAt_pow 2 t).const_mul (β * L / 2)).sub (hasDerivAt_id t)).add_const η
  convert h2 using 1
  · funext s; simp [kantorovichMajorant_def]
  · rw [kantorovichMajorantDeriv_def]; ring

private lemma kantorovichMajorant_factor {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hh : β * L * η ≤ 1 / 2) (t : ℝ) :
    kantorovichMajorant β L η t =
      (β * L / 2) * (t - kantorovichMinorRoot β L η) * (t - kantorovichMajorRoot β L η) := by
  have hβL : 0 < β * L := mul_pos hβ hL
  have hs_sq : Real.sqrt (1 - 2 * (β * L * η)) ^ 2 = 1 - 2 * (β * L * η) :=
    Real.sq_sqrt (by linarith)
  simp only [kantorovichMajorant_def, kantorovichMinorRoot_def, kantorovichMajorRoot_def]
  field_simp [hβL.ne']
  have hsq : Real.sqrt (1 - β * L * 2 * η) ^ 2 = 1 - 2 * (β * L * η) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hs_sq
  nlinarith [hsq]

/-- Properties of the roots $t^*$ and $t^{**}$ of the Kantorovich quadratic majorant. -/
theorem kantorovichMajorant_roots {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L) (hη : 0 ≤ η)
    (hh : β * L * η ≤ 1 / 2) :
    (0 ≤ kantorovichMinorRoot β L η ∧ kantorovichMinorRoot β L η ≤ (β * L)⁻¹ ∧
      (β * L)⁻¹ ≤ kantorovichMajorRoot β L η) ∧
    kantorovichMajorant β L η (kantorovichMinorRoot β L η) = 0 ∧
    kantorovichMajorant β L η (kantorovichMajorRoot β L η) = 0 ∧
    (∀ t : ℝ, kantorovichMajorant β L η t =
      (β * L / 2) * (t - kantorovichMinorRoot β L η) * (t - kantorovichMajorRoot β L η)) ∧
    (kantorovichMinorRoot β L η = kantorovichMajorRoot β L η ↔ β * L * η = 1 / 2) := by
  have hβL : 0 < β * L := mul_pos hβ hL
  have hs0 : 0 ≤ Real.sqrt (1 - 2 * (β * L * η)) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 - 2 * (β * L * η)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [mul_nonneg hβL.le hη]⟩
  have hs_sq : Real.sqrt (1 - 2 * (β * L * η)) ^ 2 = 1 - 2 * (β * L * η) :=
    Real.sq_sqrt (by linarith)
  have hfact := kantorovichMajorant_factor (η := η) hβ hL hh
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hs1) hβL.le,
    by rw [kantorovichMinorRoot_def, div_eq_mul_inv]
       exact mul_le_of_le_one_left (inv_nonneg.mpr hβL.le) (by linarith),
    by rw [kantorovichMajorRoot_def, div_eq_mul_inv]
       exact le_mul_of_one_le_left (inv_nonneg.mpr hβL.le) (by linarith)⟩,
    by rw [hfact, sub_self, mul_zero, zero_mul], by rw [hfact, sub_self, mul_zero], hfact,
    ⟨fun heq ↦ by
      simp only [kantorovichMinorRoot_def, kantorovichMajorRoot_def] at heq
      have h1 := (div_eq_div_iff hβL.ne' hβL.ne').mp heq
      have hs0' : Real.sqrt (1 - 2 * (β * L * η)) = 0 := by nlinarith
      nlinarith [hs_sq],
    fun hh_eq ↦ by simp only [kantorovichMinorRoot_def, kantorovichMajorRoot_def, hh_eq]; norm_num⟩⟩

private lemma kantorovich_root_sum {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    kantorovichMinorRoot β L η + kantorovichMajorRoot β L η = 2 / (β * L) := by
  simp only [kantorovichMinorRoot_def, kantorovichMajorRoot_def]; field_simp [(mul_pos hβ hL).ne']
  ring

private lemma kantorovich_root_diff {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    kantorovichMajorRoot β L η - kantorovichMinorRoot β L η =
      2 * Real.sqrt (1 - 2 * (β * L * η)) / (β * L) := by
  simp only [kantorovichMinorRoot_def, kantorovichMajorRoot_def]; field_simp [(mul_pos hβ hL).ne']
  ring

private lemma kantorovichMajorantDeriv_eq_gap {β L η t : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    kantorovichMajorantDeriv β L t =
      -(β * L / 2) * ((kantorovichMinorRoot β L η - t) + (kantorovichMajorRoot β L η - t)) := by
  have hsum_t : (kantorovichMinorRoot β L η - t) + (kantorovichMajorRoot β L η - t) =
      2 / (β * L) - 2 * t := by linear_combination kantorovich_root_sum (η := η) hβ hL
  rw [kantorovichMajorantDeriv_def, hsum_t]; field_simp [(mul_pos hβ hL).ne']; ring

private lemma kantorovich_gap_step {β L η t : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hh : β * L * η ≤ 1 / 2) (ht : t < (β * L)⁻¹) :
    let δ := kantorovichMinorRoot β L η - t; let Δ := kantorovichMajorRoot β L η - t
    let t' := t - kantorovichMajorant β L η t / kantorovichMajorantDeriv β L t
    kantorovichMinorRoot β L η - t' = δ ^ 2 / (δ + Δ) ∧
    kantorovichMajorRoot β L η - t' = Δ ^ 2 / (δ + Δ) := by
  have hβL : 0 < β * L := mul_pos hβ hL
  have hdn : kantorovichMajorantDeriv β L t < 0 := by
    rw [kantorovichMajorantDeriv_def]
    have := mul_lt_mul_of_pos_left ht hβL; rw [mul_inv_cancel₀ hβL.ne'] at this; linarith
  have hdg := kantorovichMajorantDeriv_eq_gap (η := η) (t := t) hβ hL
  have hsum_ne : (kantorovichMinorRoot β L η - t) + (kantorovichMajorRoot β L η - t) ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hdg; linarith
  have hψ : kantorovichMajorant β L η t =
      (β * L / 2) * (kantorovichMinorRoot β L η - t) * (kantorovichMajorRoot β L η - t) := by
    rw [kantorovichMajorant_factor (η := η) hβ hL hh t]; ring
  dsimp only; rw [hψ, hdg]; constructor <;> · field_simp [hsum_ne, hβL.ne']; ring

/-- When $\eta = 0$, the scalar majorant sequence vanishes identically. -/
theorem kantorovichMajorantSeq_of_eta_zero (β L : ℝ) (k : ℕ) :
    kantorovichMajorantSeq β L 0 k = 0 := by
      induction k with | zero => simp | succ _ ih => simp [ih]

/-- When $\eta > 0$ and $\beta L \eta \le 1/2$, every iterate $t_k$ strictly precedes $t^*$. -/
theorem kantorovichMajorantSeq_lt_minorRoot {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hη : 0 < η) (hh : β * L * η ≤ 1 / 2) (k : ℕ) :
    kantorovichMajorantSeq β L η k < kantorovichMinorRoot β L η := by
  have hβL := mul_pos hβ hL; have hroots := kantorovichMajorant_roots hβ hL hη.le hh
  have h0 : 0 < kantorovichMinorRoot β L η :=
    div_pos (sub_pos.mpr ((Real.sqrt_lt' one_pos).mpr (by nlinarith))) hβL
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hgap := (kantorovich_gap_step hβ hL hh (lt_of_lt_of_le ih hroots.1.2.1)).1
    have hδ := sub_pos.mpr ih
    have hΔ := sub_pos.mpr (lt_of_lt_of_le ih (le_trans hroots.1.2.1 hroots.1.2.2))
    rw [kantorovichMajorantSeq_succ]
    linarith [show 0 < kantorovichMinorRoot β L η - (kantorovichMajorantSeq β L η k -
      kantorovichMajorant β L η (kantorovichMajorantSeq β L η k) /
        kantorovichMajorantDeriv β L (kantorovichMajorantSeq β L η k)) from by
      rw [hgap]; exact div_pos (sq_pos_of_pos hδ) (add_pos hδ hΔ)]

/-- Upper bound $t_k \le t^*$. -/
theorem kantorovichMajorantSeq_le_minorRoot {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2) (k : ℕ) :
    kantorovichMajorantSeq β L η k ≤ kantorovichMinorRoot β L η := by
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · rw [kantorovichMajorantSeq_of_eta_zero]; exact (kantorovichMajorant_roots hβ hL le_rfl hh).1.1
  · exact (kantorovichMajorantSeq_lt_minorRoot hβ hL hη_pos hh k).le

/-- Every iterate satisfies $\beta L t_k < 1$, so $\psi'(t_k) < 0$. -/
theorem mul_kantorovichMajorantSeq_lt_one {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2) (k : ℕ) :
    β * L * kantorovichMajorantSeq β L η k < 1 := by
  have hβL := mul_pos hβ hL
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · rw [kantorovichMajorantSeq_of_eta_zero, mul_zero]; exact one_pos
  · have hlt := lt_of_lt_of_le (kantorovichMajorantSeq_lt_minorRoot hβ hL hη_pos hh k)
      (kantorovichMajorant_roots hβ hL hη_pos.le hh).1.2.1
    exact (mul_lt_mul_of_pos_left hlt hβL).trans_eq (mul_inv_cancel₀ hβL.ne')

private lemma kantorovichMajorantSeq_step_nonneg {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2) (k : ℕ) :
    kantorovichMajorantSeq β L η k ≤ kantorovichMajorantSeq β L η (k + 1) := by
  have hderiv : kantorovichMajorantDeriv β L (kantorovichMajorantSeq β L η k) < 0 := by
    rw [kantorovichMajorantDeriv_def]; linarith [mul_kantorovichMajorantSeq_lt_one hβ hL hη hh k]
  have hle := kantorovichMajorantSeq_le_minorRoot hβ hL hη hh k
  have hmaj : 0 ≤ kantorovichMajorant β L η (kantorovichMajorantSeq β L η k) := by
    rw [kantorovichMajorant_factor hβ hL hh, mul_assoc]
    have hroots := (kantorovichMajorant_roots hβ hL hη hh).1.2
    exact mul_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hle) (sub_nonpos.mpr (le_trans hle (le_trans hroots.1 hroots.2))))
  rw [kantorovichMajorantSeq_succ]; linarith [div_nonpos_of_nonneg_of_nonpos hmaj hderiv.le]

/-- Nonnegativity of `kantorovichMajorantSeq`. -/
theorem kantorovichMajorantSeq_nonneg {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2) (k : ℕ) : 0 ≤ kantorovichMajorantSeq β L η k := by
  induction k with
  | zero => simp
  | succ k ih => exact le_trans ih (kantorovichMajorantSeq_step_nonneg hβ hL hη hh k)

/-- Monotonicity of `kantorovichMajorantSeq`. -/
theorem kantorovichMajorantSeq_mono {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2) : Monotone (kantorovichMajorantSeq β L η) :=
  monotone_nat_of_le_succ (kantorovichMajorantSeq_step_nonneg hβ hL hη hh)

/-- Quadratic majorant identity $\psi(t_{k+1}) = \frac{\beta L}{2} (t_{k+1} - t_k)^2$. -/
theorem kantorovichMajorant_seq_succ_eq {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2) (k : ℕ) :
    kantorovichMajorant β L η (kantorovichMajorantSeq β L η (k + 1)) =
      (β * L / 2) * (kantorovichMajorantSeq β L η (k + 1) -
        kantorovichMajorantSeq β L η k) ^ 2 := by
  have hdn : β * L * kantorovichMajorantSeq β L η k - 1 ≠ 0 := by
    linarith [mul_kantorovichMajorantSeq_lt_one hβ hL hη hh k]
  simp only [kantorovichMajorantSeq_succ, kantorovichMajorant_def, kantorovichMajorantDeriv_def]
  field_simp [hdn]; ring

private lemma kantorovichMajorantSeq_lt_inv {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2) (k : ℕ) :
    kantorovichMajorantSeq β L η k < (β * L)⁻¹ := by
  rw [← one_div,
    lt_div_iff₀' (mul_pos hβ hL)]; exact mul_kantorovichMajorantSeq_lt_one hβ hL hη hh k

/-- Exact step identity for the larger root gap:
$t^{**} - t_{k+1} = \frac{(\beta L / 2)(t^{**} - t_k)^2}{1 - \beta L t_k}$. -/
theorem kantorovichMajorRoot_sub_seq_succ {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2) (k : ℕ) :
    kantorovichMajorRoot β L η - kantorovichMajorantSeq β L η (k + 1) =
      (β * L / 2) * (kantorovichMajorRoot β L η - kantorovichMajorantSeq β L η k) ^ 2 /
        (1 - β * L * kantorovichMajorantSeq β L η k) := by
  have hβL : 0 < β * L := mul_pos hβ hL
  have hden_pos : 0 < 1 - β * L * kantorovichMajorantSeq β L η k :=
    sub_pos.mpr (mul_kantorovichMajorantSeq_lt_one hβ hL hη hh k)
  have hgap := (kantorovich_gap_step hβ hL hh (kantorovichMajorantSeq_lt_inv hβ hL hη hh k)).2
  have hdg := kantorovichMajorantDeriv_eq_gap (η := η) (t := kantorovichMajorantSeq β L η k) hβ hL
  have hden : 1 - β * L * kantorovichMajorantSeq β L η k =
      (β * L / 2) * ((kantorovichMinorRoot β L η - kantorovichMajorantSeq β L η k) +
        (kantorovichMajorRoot β L η - kantorovichMajorantSeq β L η k)) := by
    rw [kantorovichMajorantDeriv_def] at hdg; linarith
  have hsum_ne : (kantorovichMinorRoot β L η - kantorovichMajorantSeq β L η k) +
      (kantorovichMajorRoot β L η - kantorovichMajorantSeq β L η k) ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hden; linarith
  rw [kantorovichMajorantSeq_succ, hgap, hden]; field_simp [hden_pos.ne', hsum_ne, hβL.ne']

/-- Exact linear error formula at $h = \beta L \eta = 1/2$:
$t^* - t_k = (\beta L \cdot 2^k)^{-1}$. -/
theorem kantorovichMinorRoot_sub_seq_of_eq_half {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hh : β * L * η = 1 / 2) (k : ℕ) :
    kantorovichMinorRoot β L η - kantorovichMajorantSeq β L η k = (β * L * 2 ^ k)⁻¹ := by
  have hβL : 0 < β * L := mul_pos hβ hL; have hη : 0 < η := by nlinarith
  have ht_eq : kantorovichMinorRoot β L η = (β * L)⁻¹ := by
    simp only [kantorovichMinorRoot_def, hh]; norm_num
  have hmaj_eq : kantorovichMajorRoot β L η = kantorovichMinorRoot β L η :=
    ((kantorovichMajorant_roots hβ hL hη.le hh.le).2.2.2.2.mpr hh).symm
  induction k with
  | zero => simp only [kantorovichMajorantSeq_zero, sub_zero, pow_zero, mul_one, ht_eq]
  | succ k ih =>
    have hlt_inv : kantorovichMajorantSeq β L η k < (β * L)⁻¹ := by
      rw [← ht_eq]; exact kantorovichMajorantSeq_lt_minorRoot hβ hL hη hh.le k
    have hgap := (kantorovich_gap_step hβ hL hh.le hlt_inv).1
    have hδ_ne : kantorovichMinorRoot β L η - kantorovichMajorantSeq β L η k ≠ 0 := by
      rw [ih]; positivity
    rw [kantorovichMajorantSeq_succ, hgap, hmaj_eq, ih]; field_simp [hδ_ne, hβL.ne']; ring

/-- Exact Gragg--Tapia error formula for $h = \beta L \eta < 1/2$:
with $\theta = \frac{1 - \sqrt{1 - 2h}}{1 + \sqrt{1 - 2h}}$,
$t^* - t_k = (t^{**} - t^*) \frac{\theta^{2^k}}{1 - \theta^{2^k}}$. -/
theorem kantorovichMinorRoot_sub_seq_of_lt_half {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hη : 0 ≤ η) (hh : β * L * η < 1 / 2) (k : ℕ) :
    let θ := (1 - Real.sqrt (1 - 2 * (β * L * η))) / (1 + Real.sqrt (1 - 2 * (β * L * η)))
    kantorovichMinorRoot β L η - kantorovichMajorantSeq β L η k =
      (kantorovichMajorRoot β L η - kantorovichMinorRoot β L η) * θ ^ (2 ^ k) /
        (1 - θ ^ (2 ^ k)) := by
  have hβL : 0 < β * L := mul_pos hβ hL; set s := Real.sqrt (1 - 2 * (β * L * η))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith); set θ := (1 - s) / (1 + s)
  have hθ_lt : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hs_le : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [mul_nonneg hβL.le hη]⟩
  have hΔ_pos : ∀ n : ℕ, 0 < kantorovichMajorRoot β L η - kantorovichMajorantSeq β L η n :=
    fun n ↦ by
    have := kantorovichMajorantSeq_le_minorRoot hβ hL hη hh.le n
    have := kantorovich_root_diff (η := η) hβ hL
    have : 0 < 2 * s / (β * L) := div_pos (by linarith) hβL; linarith
  have hratio : ∀ n : ℕ,
      (kantorovichMinorRoot β L η - kantorovichMajorantSeq β L η n) /
        (kantorovichMajorRoot β L η - kantorovichMajorantSeq β L η n) = θ ^ (2 ^ n) := fun n ↦ by
    induction n with
    | zero =>
      simp only [pow_zero, pow_one, kantorovichMajorantSeq_zero, sub_zero,
        kantorovichMinorRoot_def, kantorovichMajorRoot_def]
      change (1 - s) / (β * L) / ((1 + s) / (β * L)) = (1 - s) / (1 + s)
      field_simp [hβL.ne', show 1 + s ≠ 0 by linarith]
    | succ n ihn =>
      have hgap := kantorovich_gap_step hβ hL hh.le (kantorovichMajorantSeq_lt_inv hβ hL hη hh.le n)
      have hsum_pos : 0 < (kantorovichMinorRoot β L η - kantorovichMajorantSeq β L η n) +
          (kantorovichMajorRoot β L η - kantorovichMajorantSeq β L η n) := by
        have := kantorovichMajorantSeq_le_minorRoot hβ hL hη hh.le n; linarith [hΔ_pos n]
      rw [kantorovichMajorantSeq_succ, hgap.1, hgap.2,
        show θ ^ (2 ^ (n + 1)) = (θ ^ (2 ^ n)) ^ 2 by rw [pow_succ, pow_mul], ← ihn]
      field_simp [hsum_pos.ne', (hΔ_pos n).ne']
  have hδ_eq := (div_eq_iff (hΔ_pos k).ne').mp (hratio k)
  have hθ_pow_lt : θ ^ (2 ^ k) < 1 :=
    pow_lt_one₀ (div_nonneg (by linarith) (by linarith)) hθ_lt (by positivity)
  have hΔ_eq : kantorovichMajorRoot β L η - kantorovichMajorantSeq β L η k =
      (kantorovichMajorRoot β L η - kantorovichMinorRoot β L η) / (1 - θ ^ (2 ^ k)) :=
    (eq_div_iff (by linarith)).mpr (by linarith)
  rw [hδ_eq, hΔ_eq]; ring

private lemma pow_two_pow_sub_ge {s : ℝ} (hs0 : 0 ≤ s) (k : ℕ) :
    2 ^ (k + 1) * s ≤ (1 + s) ^ (2 ^ k) - (1 - s) ^ (2 ^ k) ∧
    (2 : ℝ) ≤ (1 + s) ^ (2 ^ k) + (1 - s) ^ (2 ^ k) := by
  induction k with
  | zero => simp only [zero_add, pow_one, pow_zero]; constructor <;> linarith
  | succ k ih =>
    have hadd : (2 : ℝ) ≤ (1 + s) ^ (2 ^ (k + 1)) + (1 - s) ^ (2 ^ (k + 1)) := by
      rw [pow_succ, pow_mul, pow_mul]
      nlinarith [sq_nonneg ((1 + s) ^ (2 ^ k) - (1 - s) ^ (2 ^ k)), ih.2]
    exact ⟨calc (2 : ℝ) ^ (k + 1 + 1) * s = (2 ^ (k + 1) * s) * 2 := by ring
      _ ≤ ((1 + s) ^ (2 ^ k) - (1 - s) ^ (2 ^ k)) * ((1 + s) ^ (2 ^ k) + (1 - s) ^ (2 ^ k)) :=
          mul_le_mul ih.1 ih.2 (by positivity) (le_trans (by positivity) ih.1)
      _ = (1 + s) ^ (2 ^ (k + 1)) - (1 - s) ^ (2 ^ (k + 1)) := by
          rw [pow_succ, pow_mul, pow_mul]; ring, hadd⟩

/-- Sharp unified a priori error bound for all $0 \le \beta L \eta \le 1/2$:
$t^* - t_k \le (\beta L \cdot 2^k)^{-1} (2 \beta L \eta)^{2^k}$. -/
theorem kantorovichMinorRoot_sub_seq_le {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2) (k : ℕ) :
    kantorovichMinorRoot β L η - kantorovichMajorantSeq β L η k ≤
      (β * L * 2 ^ k)⁻¹ * (2 * (β * L * η)) ^ (2 ^ k) := by
  have hβL : 0 < β * L := mul_pos hβ hL
  rcases eq_or_lt_of_le hh with hh_eq | hh_lt
  · rw [kantorovichMinorRoot_sub_seq_of_eq_half hβ hL hh_eq k, hh_eq]; norm_num
  · set s := Real.sqrt (1 - 2 * (β * L * η))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_le : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [mul_nonneg hβL.le hη]⟩
    have hs_sq : s ^ 2 = 1 - 2 * (β * L * η) := Real.sq_sqrt (by linarith)
    have hgt := kantorovichMinorRoot_sub_seq_of_lt_half hβ hL hη hh_lt k; dsimp only at hgt
    have hpow_pos : 0 < (1 + s) ^ (2 ^ k) := pow_pos (by linarith) _
    have hθ_rewr : ((1 - s) / (1 + s)) ^ (2 ^ k) / (1 - ((1 - s) / (1 + s)) ^ (2 ^ k)) =
        (1 - s) ^ (2 ^ k) / ((1 + s) ^ (2 ^ k) - (1 - s) ^ (2 ^ k)) := by
      rw [div_pow]; field_simp [hpow_pos.ne']
    rw [hgt, kantorovich_root_diff hβ hL, mul_div_assoc, hθ_rewr]
    have hstep1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (pow_nonneg (sub_nonneg.mpr hs_le) (2 ^ k)) (by positivity : 0 < 2 ^ (k + 1) * s)
      (pow_two_pow_sub_ge hs_pos.le k).1) (by positivity : 0 ≤ 2 * s / (β * L))
    have hstep2 : (2 * s / (β * L)) * ((1 - s) ^ (2 ^ k) / (2 ^ (k + 1) * s)) =
        (β * L * 2 ^ k)⁻¹ * (1 - s) ^ (2 ^ k) := by
      rw [pow_succ]; field_simp [hβL.ne', hs_pos.ne', show (2 : ℝ) ^ k ≠ 0 by positivity]
    have hstep3 : (1 - s) ^ (2 ^ k) ≤ (2 * (β * L * η)) ^ (2 ^ k) :=
      pow_le_pow_left₀ (by linarith) (by
        rw [show 2 * (β * L * η) = (1 - s) * (1 + s) by nlinarith [hs_sq]]
        exact le_mul_of_one_le_right (by linarith) (by linarith)) _
    exact le_trans hstep1 (by rw [hstep2]; exact mul_le_mul_of_nonneg_left hstep3 (by positivity))

/-- Convergence of `kantorovichMajorantSeq` to `kantorovichMinorRoot`. -/
theorem tendsto_kantorovichMajorantSeq {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2) :
    Tendsto (kantorovichMajorantSeq β L η) atTop (𝓝 (kantorovichMinorRoot β L η)) := by
  have hβL : 0 < β * L := mul_pos hβ hL
  have h0 : Tendsto (fun k : ℕ ↦ (β * L * (2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    simpa [mul_inv, inv_pow, mul_comm] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul
        (β * L)⁻¹
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0
  rw [Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (kantorovichMajorantSeq_le_minorRoot hβ hL hη hh k))]
  exact le_trans (kantorovichMinorRoot_sub_seq_le hβ hL hη hh k)
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by linarith)))

/-! ### 2. Banach-Space Newton--Kantorovich Convergence and Uniqueness -/

private lemma norm_sub_sub_fderiv_le_of_lipschitzOn {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {g : E → F'} {g' : E → (E →L[ℝ] F')} {S : Set E} {L : ℝ}
    (hS : Convex ℝ S) (hg : ∀ x ∈ S, HasFDerivAt g (g' x) x)
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ‖g' x - g' y‖ ≤ L * ‖x - y‖) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖g y - g x - g' x (y - x)‖ ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun s ↦ x + s • (y - x)
  let φ : ℝ → F' := fun s ↦ g (γ s) - g x - s • g' x (y - x)
  let B : ℝ → ℝ := fun s ↦ (L / 2) * ‖y - x‖ ^ 2 * s ^ 2
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S := fun s hs ↦ hS.add_smul_sub_mem hx hy hs
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ ((g' (γ s) - g' x) (y - x)) s := fun s hs ↦ by
    have hγd : HasDerivAt γ (y - x) s := by
      simpa [γ] using ((hasDerivAt_id s).smul_const (y - x)).const_add x
    have hsd : HasDerivAt (fun t : ℝ ↦ t • g' x (y - x)) (g' x (y - x)) s := by
      simpa using (hasDerivAt_id s).smul_const (g' x (y - x))
    exact ((hg (γ s) (hγ_mem s hs)).comp_hasDerivAt s hγd |>.sub_const (g x)).sub hsd
  have hB : ∀ s : ℝ, HasDerivAt B (L * ‖y - x‖ ^ 2 * s) s := fun s ↦ by
    convert (hasDerivAt_pow 2 s).const_mul ((L / 2) * ‖y - x‖ ^ 2) using 1; ring
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖(g' (γ s) - g' x) (y - x)‖ ≤ L * ‖y - x‖ ^ 2 * s :=
    fun s hs ↦ by
      calc ‖(g' (γ s) - g' x) (y - x)‖ ≤ ‖g' (γ s) - g' x‖ * ‖y - x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (L * ‖γ s - x‖) * ‖y - x‖ := mul_le_mul_of_nonneg_right
            (hLip (γ s) (hγ_mem s (Ico_subset_Icc_self hs)) x hx) (norm_nonneg _)
        _ = L * ‖y - x‖ ^ 2 * s := by simp [γ, norm_smul, Real.norm_of_nonneg hs.1]; ring
  simpa [φ, γ, B] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs ↦ (hφ s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hφ s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [φ, γ, B]) hB hbound ⟨zero_le_one, le_rfl⟩

private lemma continuousLinearEquiv_of_perturbation {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (A₀ : E ≃L[ℝ] F') (T : E →L[ℝ] F') {c : ℝ}
    (hc : ‖(A₀.symm : F' →L[ℝ] E).comp ((A₀ : E →L[ℝ] F') - T)‖ ≤ c) (hc1 : c < 1) :
    ∃ e : E ≃L[ℝ] F', (e : E →L[ℝ] F') = T ∧
      ∀ v : F', ‖e.symm v‖ ≤ (1 - c)⁻¹ * ‖A₀.symm v‖ := by
  let S : E →L[ℝ] E := (A₀.symm : F' →L[ℝ] E).comp ((A₀ : E →L[ℝ] F') - T)
  let u : (E →L[ℝ] E)ˣ := Units.oneSub S (lt_of_le_of_lt hc hc1)
  let e : E ≃L[ℝ] F' := (ContinuousLinearEquiv.ofUnit u).trans A₀
  refine ⟨e, ?_, fun v ↦ ?_⟩
  · ext x; change A₀ ((u : E →L[ℝ] E) x) = T x; rw [Units.val_oneSub]; simp [S]
  · let w : E := e.symm v
    have hwu : (1 - S) w = A₀.symm v := by
      have hw1 : (u : E →L[ℝ] E) w = A₀.symm v := by
        change (ContinuousLinearEquiv.ofUnit u) w = A₀.symm v; simp [w, e]
      rwa [Units.val_oneSub] at hw1
    have hw_eq : w = A₀.symm v + S w := eq_add_of_sub_eq (by simpa [sub_apply] using hwu)
    have hw_norm : ‖w‖ ≤ ‖A₀.symm v‖ + c * ‖w‖ := by
      calc ‖w‖ = ‖A₀.symm v + S w‖ := by conv_lhs => rw [hw_eq]
        _ ≤ ‖A₀.symm v‖ + ‖S w‖ := norm_add_le _ _
        _ ≤ ‖A₀.symm v‖ + c * ‖w‖ := by gcongr; exact le_trans (S.le_opNorm w) (by gcongr)
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    calc ‖w‖ = (1 - c)⁻¹ * ((1 - c) * ‖w‖) := by field_simp [h1c.ne']
      _ ≤ (1 - c)⁻¹ * ‖A₀.symm v‖ := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h1c.le)

private noncomputable def nkIter {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E → F') (f' : E → (E →L[ℝ] F')) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
    let _ := Classical.propDecidable; let x := nkIter f f' x₀ k
    if h : ∃ e : E ≃L[ℝ] F', (e : E →L[ℝ] F') = f' x then x - h.choose.symm (f x) else x

private lemma nkIter_step {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E → F') (f' : E → (E →L[ℝ] F')) (x₀ : E) (k : ℕ)
    {e : E ≃L[ℝ] F'} (he : (e : E →L[ℝ] F') = f' (nkIter f f' x₀ k)) :
    nkIter f f' x₀ (k + 1) = nkIter f f' x₀ k - e.symm (f (nkIter f f' x₀ k)) := by
  classical
  have hex : ∃ e' : E ≃L[ℝ] F', (e' : E →L[ℝ] F') = f' (nkIter f f' x₀ k) := ⟨e, he⟩
  have hch : hex.choose = e := by
    ext y; change (hex.choose : E →L[ℝ] F') y = (e : E →L[ℝ] F') y; rw [hex.choose_spec, he]
  change (if h : ∃ e' : E ≃L[ℝ] F', (e' : E →L[ℝ] F') = f' (nkIter f f' x₀ k) then
    nkIter f f' x₀ k - h.choose.symm (f (nkIter f f' x₀ k)) else nkIter f f' x₀ k) = _
  rw [dite_eq_left hex]; simp [hch]

private lemma nk_perturbation_at {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f' : E → (E →L[ℝ] F')} {U : Set E} {x₀ : E} {A₀ : E ≃L[ℝ] F'} {β L r : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (hx₀U : x₀ ∈ U)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hA₀ : (A₀ : E →L[ℝ] F') = f' x₀) (hA₀_norm : ‖(A₀.symm : F' →L[ℝ] E)‖ ≤ β)
    {x : E} (hxU : x ∈ U) (hx_dist : ‖x - x₀‖ ≤ r) (hr : β * L * r < 1) :
    ∃ e : E ≃L[ℝ] F', (e : E →L[ℝ] F') = f' x ∧
      ∀ v : F', ‖e.symm v‖ ≤ (1 - β * L * r)⁻¹ * ‖A₀.symm v‖ :=
  continuousLinearEquiv_of_perturbation A₀ (f' x) (by
    calc ‖(A₀.symm : F' →L[ℝ] E).comp ((A₀ : E →L[ℝ] F') - f' x)‖
        ≤ ‖(A₀.symm : F' →L[ℝ] E)‖ * ‖(A₀ : E →L[ℝ] F') - f' x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ β * (L * ‖x₀ - x‖) := by
          rw [hA₀]; exact mul_le_mul hA₀_norm (hLip x₀ hx₀U x hxU) (norm_nonneg _) hβ.le
      _ = β * L * ‖x - x₀‖ := by rw [norm_sub_rev]; ring
      _ ≤ β * L * r := mul_le_mul_of_nonneg_left hx_dist (mul_nonneg hβ.le hL.le)) hr

private lemma nk_precond_taylor {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : E → F'} {f' : E → (E →L[ℝ] F')} {U S : Set E} (A₀ : E ≃L[ℝ] F') {β L : ℝ}
    (hβ : 0 < β) (hS_conv : Convex ℝ S) (hS_U : S ⊆ U)
    (hF : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hA₀_norm : ‖(A₀.symm : F' →L[ℝ] E)‖ ≤ β) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖A₀.symm (f y) - A₀.symm (f x) - ((A₀.symm : F' →L[ℝ] E).comp (f' x)) (y - x)‖ ≤
      (β * L / 2) * ‖y - x‖ ^ 2 :=
  norm_sub_sub_fderiv_le_of_lipschitzOn hS_conv
    (fun z hz ↦ A₀.symm.toContinuousLinearMap.hasFDerivAt.comp z (hF z (hS_U hz)))
    (fun z hz w hw ↦ by
      rw [← ContinuousLinearMap.comp_sub]
      calc ‖(A₀.symm : F' →L[ℝ] E).comp (f' z - f' w)‖
          ≤ ‖(A₀.symm : F' →L[ℝ] E)‖ * ‖f' z - f' w‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ β * (L * ‖z - w‖) :=
          mul_le_mul hA₀_norm (hLip z (hS_U hz) w (hS_U hw)) (norm_nonneg _) hβ.le
        _ = (β * L) * ‖z - w‖ := by ring) hx hy

private lemma nk_iter_facts {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E → F') (f' : E → (E →L[ℝ] F')) (U : Set E) (x₀ : E) (A₀ : E ≃L[ℝ] F')
    (β L η : ℝ) (hβ : 0 < β) (hL : 0 < L) (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2)
    (hU : Metric.closedBall x₀ (kantorovichMinorRoot β L η) ⊆ U)
    (hF : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hA₀ : (A₀ : E →L[ℝ] F') = f' x₀) (hA₀_norm : ‖(A₀.symm : F' →L[ℝ] E)‖ ≤ β)
    (hstep₀ : ‖A₀.symm (f x₀)‖ ≤ η) :
    let x := nkIter f f' x₀; let t := kantorovichMajorantSeq β L η
    (∀ k : ℕ, ‖x k - x₀‖ ≤ t k ∧
      (∃ e : E ≃L[ℝ] F', (e : E →L[ℝ] F') = f' (x k) ∧ x (k + 1) = x k - e.symm (f (x k)) ∧
        ∀ v : F', ‖e.symm v‖ ≤ (1 - β * L * t k)⁻¹ * ‖A₀.symm v‖) ∧
      ‖x (k + 1) - x k‖ ≤ t (k + 1) - t k) ∧
    ∃ xStar : E, xStar ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) ∧
      f xStar = 0 ∧ Tendsto x atTop (𝓝 xStar) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ kantorovichMinorRoot β L η - t k) := by
  have ht0 : 0 ≤ kantorovichMinorRoot β L η := (kantorovichMajorant_roots hβ hL hη hh).1.1
  have hx₀U : x₀ ∈ U := hU (Metric.mem_closedBall_self ht0)
  let x : ℕ → E := nkIter f f' x₀; let t : ℕ → ℝ := kantorovichMajorantSeq β L η
  have hle_tstar := kantorovichMajorantSeq_le_minorRoot hβ hL hη hh
  have hinv_t := mul_kantorovichMajorantSeq_lt_one hβ hL hη hh
  have hmain : ∀ k : ℕ, ‖x k - x₀‖ ≤ t k ∧
      (∃ e : E ≃L[ℝ] F', (e : E →L[ℝ] F') = f' (x k) ∧ x (k + 1) = x k - e.symm (f (x k)) ∧
        ∀ v : F', ‖e.symm v‖ ≤ (1 - β * L * t k)⁻¹ * ‖A₀.symm v‖) ∧
      ‖x (k + 1) - x k‖ ≤ t (k + 1) - t k := fun k ↦ by
    induction k with
    | zero =>
      have hx1 : x 1 = x₀ - A₀.symm (f x₀) := nkIter_step f f' x₀ 0 hA₀
      have ht1 : t 1 = η := by simp [t, kantorovichMajorantSeq_succ]; ring
      refine ⟨by simp [x, t, nkIter], ⟨A₀, hA₀, hx1, fun v ↦ by simp [t]⟩, ?_⟩
      change ‖x 1 - x₀‖ ≤
        t 1 - 0; rw [ht1, sub_zero, hx1, sub_sub_cancel_left, norm_neg]; exact hstep₀
    | succ k ih =>
      rcases ih with ⟨hk_dist, ⟨ek, hek_eq, hxk1, _⟩, hk_step⟩
      have hxk_ball : x k ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) := by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact le_trans hk_dist (hle_tstar k)
      have hk1_dist : ‖x (k + 1) - x₀‖ ≤ t (k + 1) := by
        calc ‖x (k + 1) - x₀‖ = ‖(x (k + 1) - x k) + (x k - x₀)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖x (k + 1) - x k‖ + ‖x k - x₀‖ := norm_add_le _ _
          _ ≤ (t (k + 1) - t k) + t k := add_le_add hk_step hk_dist
          _ = t (k + 1) := by ring
      have hxk1_ball : x (k + 1) ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) := by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact le_trans hk1_dist (hle_tstar (k + 1))
      obtain ⟨ek1, hek1_eq, hek1_bound⟩ := nk_perturbation_at hβ hL hx₀U hLip hA₀ hA₀_norm
        (hU hxk1_ball) hk1_dist (hinv_t (k + 1))
      have hxk2 : x (k + 1 + 1) = x (k + 1) - ek1.symm (f (x (k + 1))) :=
        nkIter_step f f' x₀ (k + 1) hek1_eq
      have hcancel :
          A₀.symm (f (x k)) + ((A₀.symm : F' →L[ℝ] E).comp (f' (x k))) (x (k + 1) - x k) = 0 := by
        rw [hxk1, sub_sub_cancel_left, ContinuousLinearMap.comp_apply, map_neg, ← hek_eq]; simp
      have hmaj_k1 : ‖A₀.symm (f (x (k + 1)))‖ ≤ kantorovichMajorant β L η (t (k + 1)) :=
        calc ‖A₀.symm (f (x (k + 1)))‖
            = ‖A₀.symm (f (x (k + 1))) - A₀.symm (f (x k)) -
                ((A₀.symm : F' →L[ℝ] E).comp (f' (x k))) (x (k + 1) - x k)‖ := by
                  rw [sub_sub, hcancel, sub_zero]
          _ ≤ (β * L / 2) * ‖x (k + 1) - x k‖ ^ 2 :=
              nk_precond_taylor A₀ hβ (convex_closedBall x₀ _) hU hF hLip hA₀_norm
                hxk_ball hxk1_ball
          _ ≤ (β * L / 2) * (t (k + 1) - t k) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk_step 2) (by positivity)
          _ = kantorovichMajorant β L η (t (k + 1)) :=
              (kantorovichMajorant_seq_succ_eq hβ hL hη hh k).symm
      have hden_pos : 0 < 1 - β * L * t (k + 1) := sub_pos.mpr (hinv_t (k + 1))
      have ht2 : t (k + 1 + 1) - t (k + 1) =
          (1 - β * L * t (k + 1))⁻¹ * kantorovichMajorant β L η (t (k + 1)) := by
        have hden_ne : β * L * t (k + 1) - 1 ≠ 0 := by linarith
        change t (k + 1) - kantorovichMajorant β L η (t (k + 1)) / (β * L * t (k + 1) - 1) -
          t (k + 1) = _
        rw [sub_sub_cancel_left]; field_simp [hden_ne, hden_pos.ne']; ring
      refine ⟨hk1_dist, ⟨ek1, hek1_eq, hxk2, hek1_bound⟩, ?_⟩
      rw [hxk2, sub_sub_cancel_left, norm_neg, ht2]
      exact le_trans (hek1_bound _) (mul_le_mul_of_nonneg_left hmaj_k1 (inv_nonneg.mpr hden_pos.le))
  have hdist_le : ∀ {m n : ℕ}, m ≤ n → ‖x n - x m‖ ≤ t n - t m := fun {m n} hmn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [← add_assoc]
      calc ‖x (m + d + 1) - x m‖ = ‖(x (m + d + 1) - x (m + d)) + (x (m + d) - x m)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖x (m + d + 1) - x (m + d)‖ + ‖x (m + d) - x m‖ := norm_add_le _ _
        _ ≤ (t (m + d + 1) - t (m + d)) + (t (m + d) - t m) :=
          add_le_add (hmain (m + d)).2.2 (ihd (Nat.le_add_right m d))
        _ = t (m + d + 1) - t m := by ring
  have hcauchy_x : CauchySeq x := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp ((tendsto_kantorovichMajorantSeq hβ hL hη hh).cauchySeq) ε hε
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · rw [dist_eq_norm]; exact lt_of_le_of_lt (hdist_le hmn)
        (lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hN n hn m hm))
    · rw [dist_comm, dist_eq_norm]; exact lt_of_le_of_lt (hdist_le hnm)
        (lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hN m hm n hn))
  obtain ⟨xStar, hxStar_tend⟩ := cauchySeq_tendsto_of_complete hcauchy_x
  have hx_ball : ∀ k, x k ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact le_trans (hmain k).1 (hle_tstar k)
  have hxStar_ball : xStar ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) :=
    Metric.isClosed_closedBall.mem_of_tendsto hxStar_tend (Eventually.of_forall hx_ball)
  have ht_tend := tendsto_kantorovichMajorantSeq hβ hL hη hh
  have hx_err : ∀ k : ℕ, ‖x k - xStar‖ ≤ kantorovichMinorRoot β L η - t k := fun k ↦ by
    rw [norm_sub_rev]
    exact le_of_tendsto_of_tendsto (hxStar_tend.sub_const (x k)).norm (ht_tend.sub_const (t k))
      (eventually_atTop.mpr ⟨k, fun n hn ↦ hdist_le hn⟩)
  have hf_zero : f xStar = 0 := by
    have hf_lim := (hF xStar (hU hxStar_ball)).continuousAt.tendsto.comp hxStar_tend
    have hf_norm_le : ∀ k, ‖f (x k)‖ ≤
        (‖f' x₀‖ + L * kantorovichMinorRoot β L η) * (t (k + 1) - t k) := fun k ↦ by
      rcases (hmain k).2.1 with ⟨ek, hek_eq, hxk1, _⟩
      have hfk_eq : f (x k) = f' (x k) (x k - x (k + 1)) := by
        rw [hxk1, sub_sub_cancel, ← hek_eq]; simp
      have hf'_bound : ‖f' (x k)‖ ≤ ‖f' x₀‖ + L * kantorovichMinorRoot β L η :=
        calc ‖f' (x k)‖ = ‖f' x₀ + (f' (x k) - f' x₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖f' x₀‖ + ‖f' (x k) - f' x₀‖ := norm_add_le _ _
          _ ≤ ‖f' x₀‖ + L * ‖x k - x₀‖ := by gcongr; exact hLip (x k) (hU (hx_ball k)) x₀ hx₀U
          _ ≤ ‖f' x₀‖ + L * kantorovichMinorRoot β L η := by
              gcongr; rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp (hx_ball k)
      calc ‖f (x k)‖ = ‖f' (x k) (x k - x (k + 1))‖ := by rw [hfk_eq]
        _ ≤ ‖f' (x k)‖ * ‖x k - x (k + 1)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖f' x₀‖ + L * kantorovichMinorRoot β L η) * (t (k + 1) - t k) := by
            rw [norm_sub_rev]; exact mul_le_mul hf'_bound (hmain k).2.2 (norm_nonneg _)
              (add_nonneg (norm_nonneg _) (mul_nonneg hL.le ht0))
    have hsub : Tendsto (fun k ↦ t (k + 1) - t k) atTop (𝓝 0) := by
      have h := (ht_tend.comp (tendsto_add_atTop_nat 1)).sub ht_tend; rwa [sub_self] at h
    exact tendsto_nhds_unique hf_lim (tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hf_norm_le
        (by simpa using hsub.const_mul (‖f' x₀‖ + L * kantorovichMinorRoot β L η))))
  exact ⟨hmain, ⟨xStar, hxStar_ball, hf_zero, hxStar_tend, hx_err⟩⟩

/-- Banach-space Newton--Kantorovich semilocal convergence theorem. -/
theorem newtonKantorovich_semilocal_convergence {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E → F') (f' : E → (E →L[ℝ] F')) (U : Set E) (x₀ : E) (A₀ : E ≃L[ℝ] F')
    (β L η : ℝ) (hβ : 0 < β) (hL : 0 < L) (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2)
    (hU : Metric.closedBall x₀ (kantorovichMinorRoot β L η) ⊆ U)
    (hF : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hA₀ : (A₀ : E →L[ℝ] F') = f' x₀) (hA₀_norm : ‖(A₀.symm : F' →L[ℝ] E)‖ ≤ β)
    (hstep₀ : ‖A₀.symm (f x₀)‖ ≤ η) :
    ∃ (x : ℕ → E) (xStar : E),
      xStar ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) ∧ x 0 = x₀ ∧
      (∀ k : ℕ, x k ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) ∧
        ∃ e : E ≃L[ℝ] F', (e : E →L[ℝ] F') = f' (x k) ∧ x (k + 1) = x k - e.symm (f (x k))) ∧
      f xStar = 0 ∧ Tendsto x atTop (𝓝 xStar) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ kantorovichMinorRoot β L η - kantorovichMajorantSeq β L η k) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ (β * L * 2 ^ k)⁻¹ * (2 * (β * L * η)) ^ (2 ^ k)) := by
  obtain ⟨hmain, ⟨xStar, hxStar_ball, hf_zero, hxStar_tend, hx_err⟩⟩ :=
    nk_iter_facts f f' U x₀ A₀ β L η hβ hL hη hh hU hF hLip hA₀ hA₀_norm hstep₀
  refine ⟨nkIter f f' x₀, xStar, hxStar_ball, rfl, fun k ↦ ?_, hf_zero, hxStar_tend, hx_err,
    fun k ↦ le_trans (hx_err k) (kantorovichMinorRoot_sub_seq_le hβ hL hη hh k)⟩
  rcases (hmain k).2.1 with ⟨e, he_eq, hstep, _⟩
  exact ⟨(Metric.mem_closedBall.trans (by rw [dist_eq_norm])).mpr
    (le_trans (hmain k).1 (kantorovichMajorantSeq_le_minorRoot hβ hL hη hh k)), ⟨e, he_eq, hstep⟩⟩

private lemma nk_zero_eq_limit_of_convex {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : E → F'} {f' : E → (E →L[ℝ] F')} {U S : Set E} {x₀ : E} {A₀ : E ≃L[ℝ] F'}
    {β L η c : ℝ} (hβ : 0 < β) (hL : 0 < L) (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2)
    (hU : Metric.closedBall x₀ (kantorovichMinorRoot β L η) ⊆ U)
    (hS_conv : Convex ℝ S) (hS_U : S ⊆ U)
    (hclosed_S : Metric.closedBall x₀ (kantorovichMinorRoot β L η) ⊆ S)
    (hF : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hA₀ : (A₀ : E →L[ℝ] F') = f' x₀) (hA₀_norm : ‖(A₀.symm : F' →L[ℝ] E)‖ ≤ β)
    (hstep₀ : ‖A₀.symm (f x₀)‖ ≤ η) {y : E} (hyS : y ∈ S) (hfy : f y = 0)
    (hy_bound : ‖y - x₀‖ ≤ c * kantorovichMajorRoot β L η)
    (hconv_zero : Tendsto (fun k : ℕ ↦ c ^ (2 ^ k) *
      (kantorovichMajorRoot β L η - kantorovichMajorantSeq β L η k)) atTop (𝓝 0)) :
    Tendsto (nkIter f f' x₀) atTop (𝓝 y) := by
  obtain ⟨hmain, _⟩ := nk_iter_facts f f' U x₀ A₀ β L η hβ hL hη hh hU hF hLip hA₀ hA₀_norm hstep₀
  let x := nkIter f f' x₀; let t := kantorovichMajorantSeq β L η
  have hind : ∀ k : ℕ, ‖y - x k‖ ≤ c ^ (2 ^ k) * (kantorovichMajorRoot β L η - t k) := fun k ↦ by
    induction k with
    | zero => change ‖y - x₀‖ ≤ c ^ 2 ^ 0 * (kantorovichMajorRoot β L η - 0); simpa using hy_bound
    | succ k ih =>
      rcases (hmain k).2.1 with ⟨ek, hek_eq, hxk1, hek_bound⟩
      have hxk_ball : x k ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact le_trans (hmain k).1 (kantorovichMajorantSeq_le_minorRoot hβ hL hη hh k)
      have hdiff_eq : y - x (k + 1) = ek.symm (-(f y - f (x k) - f' (x k) (y - x k))) := by
        rw [ek.eq_symm_apply]
        change ek (y - nkIter f f' x₀ (k + 1)) = -(f y - f (x k) - (f' (x k)) (y - x k))
        rw [hxk1, map_sub, map_sub, ContinuousLinearEquiv.apply_symm_apply, hfy]
        have hek_apply : ek y - ek (nkIter f f' x₀ k) = (f' (x k)) (y - x k) := by
          rw [← map_sub]; change (ek : E →L[ℝ] F') (y - x k) = _; rw [hek_eq]
        rw [show ek y - (ek (nkIter f f' x₀ k) - f (nkIter f f' x₀ k)) =
          (ek y - ek (nkIter f f' x₀ k)) + f (x k) by abel, hek_apply]; abel
      have hden_pos : 0 < 1 - β * L * t k :=
        sub_pos.mpr (mul_kantorovichMajorantSeq_lt_one hβ hL hη hh k)
      calc ‖y - x (k + 1)‖ = ‖ek.symm (-(f y - f (x k) - f' (x k) (y - x k)))‖ := by rw [hdiff_eq]
        _ ≤ (1 - β * L * t k)⁻¹ * ‖A₀.symm (-(f y - f (x k) - f' (x k) (y - x k)))‖ := hek_bound _
        _ = (1 - β * L * t k)⁻¹ * ‖A₀.symm (f y) - A₀.symm (f (x k)) -
              ((A₀.symm : F' →L[ℝ] E).comp (f' (x k))) (y - x k)‖ := by
            rw [show A₀.symm (-(f y - f (x k) - f' (x k) (y - x k))) = -(A₀.symm (f y) -
              A₀.symm (f (x k)) - ((A₀.symm : F' →L[ℝ] E).comp (f' (x k))) (y - x k)) by
                simp [ContinuousLinearMap.comp_apply], norm_neg]
        _ ≤ (1 - β * L * t k)⁻¹ * ((β * L / 2) * ‖y - x k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (nk_precond_taylor A₀ hβ hS_conv hS_U hF hLip hA₀_norm (hclosed_S hxk_ball) hyS)
            (inv_nonneg.mpr hden_pos.le)
        _ ≤ (1 - β * L * t k)⁻¹ * ((β * L / 2) * (c ^ (2 ^ k) * (kantorovichMajorRoot β L η -
          t k)) ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) ih 2) (by positivity)) (inv_nonneg.mpr hden_pos.le)
        _ = c ^ (2 ^ (k + 1)) * (kantorovichMajorRoot β L η - t (k + 1)) := by
            rw [kantorovichMajorRoot_sub_seq_succ hβ hL hη hh k, mul_pow, ← pow_mul, pow_succ]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by rw [norm_sub_rev]; exact hind k) hconv_zero

private lemma nk_conv_closedBall_of_eq_half {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f : E → F'} {f' : E → (E →L[ℝ] F')} {U : Set E} {x₀ : E} {A₀ : E ≃L[ℝ] F'}
    {β L η : ℝ} (hβ : 0 < β) (hL : 0 < L) (hη : 0 ≤ η) (hh : β * L * η = 1 / 2)
    (hU : Metric.closedBall x₀ (kantorovichMinorRoot β L η) ⊆ U)
    (hF : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hA₀ : (A₀ : E →L[ℝ] F') = f' x₀) (hA₀_norm : ‖(A₀.symm : F' →L[ℝ] E)‖ ≤ β)
    (hstep₀ : ‖A₀.symm (f x₀)‖ ≤ η) {z : E}
    (hz : z ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η)) (hfz : f z = 0) :
    Tendsto (nkIter f f' x₀) atTop (𝓝 z) := by
  have ht_eq := (kantorovichMajorant_roots hβ hL hη hh.le).2.2.2.2.mpr hh
  refine nk_zero_eq_limit_of_convex hβ hL hη hh.le hU (convex_closedBall x₀ _) hU Subset.rfl
    hF hLip hA₀ hA₀_norm hstep₀ hz hfz
    (by rw [one_mul, ← ht_eq, ← dist_eq_norm]; exact Metric.mem_closedBall.mp hz) ?_
  simp only [one_pow, one_mul, ← ht_eq]
  simpa using (tendsto_const_nhds (x := kantorovichMinorRoot β L η)).sub
    (tendsto_kantorovichMajorantSeq hβ hL hη hh.le)

/-- Uniqueness of the root in the open ball $B(x_0, t^{**})$ for all $\beta L \eta \le 1/2$. -/
theorem newtonKantorovich_uniqueness_ball {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E → F') (f' : E → (E →L[ℝ] F')) (U : Set E) (x₀ : E) (A₀ : E ≃L[ℝ] F')
    (β L η : ℝ) (hβ : 0 < β) (hL : 0 < L) (hη : 0 ≤ η) (hh : β * L * η ≤ 1 / 2)
    (hU : Metric.closedBall x₀ (kantorovichMinorRoot β L η) ⊆ U)
    (hU_ball : Metric.ball x₀ (kantorovichMajorRoot β L η) ⊆ U)
    (hF : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hA₀ : (A₀ : E →L[ℝ] F') = f' x₀) (hA₀_norm : ‖(A₀.symm : F' →L[ℝ] E)‖ ≤ β)
    (hstep₀ : ‖A₀.symm (f x₀)‖ ≤ η) :
    ∀ {xStar y : E}, xStar ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) → f xStar = 0 →
      y ∈ Metric.ball x₀ (kantorovichMajorRoot β L η) → f y = 0 → y = xStar := by
  intro xStar y hxStar_ball hfxStar hy_ball hfy
  have hroots := kantorovichMajorant_roots hβ hL hη hh
  have ht_maj_pos : 0 < kantorovichMajorRoot β L η :=
    lt_of_lt_of_le (inv_pos.mpr (mul_pos hβ hL)) hroots.1.2.2
  have hconv_of_ball : ∀ {z : E}, z ∈ Metric.ball x₀ (kantorovichMajorRoot β L η) → f z = 0 →
      Tendsto (nkIter f f' x₀) atTop (𝓝 z) := fun {z} hz_ball hfz ↦ by
    rcases eq_or_lt_of_le hh with hh_eq | hh_lt
    · exact nk_conv_closedBall_of_eq_half hβ hL hη hh_eq hU hF hLip hA₀ hA₀_norm hstep₀
        (by rw [hroots.2.2.2.2.mpr hh_eq]; exact Metric.ball_subset_closedBall hz_ball) hfz
    · let c := ‖z - x₀‖ / kantorovichMajorRoot β L η
      have hc0 : 0 ≤ c := div_nonneg (norm_nonneg _) ht_maj_pos.le
      have hc1 : c < 1 := by
        rw [div_lt_one ht_maj_pos, ← dist_eq_norm]; exact Metric.mem_ball.mp hz_ball
      have hpow_lim : Tendsto (fun k : ℕ ↦ c ^ (2 ^ k)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp
          (tendsto_atTop_mono (fun k ↦ Nat.lt_two_pow_self.le) tendsto_id)
      exact nk_zero_eq_limit_of_convex hβ hL hη hh hU (convex_ball x₀ _) hU_ball
        (Metric.closedBall_subset_ball (lt_of_le_of_ne (le_trans hroots.1.2.1 hroots.1.2.2)
          (mt hroots.2.2.2.2.mp hh_lt.ne))) hF hLip hA₀ hA₀_norm hstep₀ hz_ball hfz
        (by rw [div_mul_cancel₀ _ ht_maj_pos.ne'])
        (squeeze_zero (fun k ↦ mul_nonneg (pow_nonneg hc0 _) (sub_nonneg.mpr (le_trans
            (kantorovichMajorantSeq_le_minorRoot hβ hL hη hh k)
              (le_trans hroots.1.2.1 hroots.1.2.2))))
          (fun k ↦ mul_le_mul_of_nonneg_left
            (sub_le_self _ (kantorovichMajorantSeq_nonneg hβ hL hη hh k)) (pow_nonneg hc0 _))
          (by simpa using hpow_lim.mul_const (kantorovichMajorRoot β L η)))
  have hxStar_lim : Tendsto (nkIter f f' x₀) atTop (𝓝 xStar) := by
    rcases eq_or_lt_of_le hh with hh_eq | hh_lt
    · exact nk_conv_closedBall_of_eq_half hβ hL hη hh_eq hU hF hLip hA₀ hA₀_norm hstep₀ hxStar_ball
        hfxStar
    · exact hconv_of_ball (Metric.closedBall_subset_ball (lt_of_le_of_ne
        (le_trans hroots.1.2.1 hroots.1.2.2) (mt hroots.2.2.2.2.mp hh_lt.ne)) hxStar_ball) hfxStar
  exact tendsto_nhds_unique (hconv_of_ball hy_ball hfy) hxStar_lim

/-- Corollary of `newtonKantorovich_uniqueness_ball` at the critical threshold $\beta L \eta = 1/2$:
uniqueness holds on the closed ball $\overline{B}(x_0, t^*)$. -/
theorem newtonKantorovich_uniqueness_closedBall_of_eq_half {E : Type u} {F' : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : E → F') (f' : E → (E →L[ℝ] F')) (U : Set E) (x₀ : E) (A₀ : E ≃L[ℝ] F')
    (β L η : ℝ) (hβ : 0 < β) (hL : 0 < L) (hη : 0 ≤ η) (hh : β * L * η = 1 / 2)
    (hU : Metric.closedBall x₀ (kantorovichMinorRoot β L η) ⊆ U)
    (hF : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hLip : ∀ x ∈ U, ∀ y ∈ U, ‖f' x - f' y‖ ≤ L * ‖x - y‖)
    (hA₀ : (A₀ : E →L[ℝ] F') = f' x₀) (hA₀_norm : ‖(A₀.symm : F' →L[ℝ] E)‖ ≤ β)
    (hstep₀ : ‖A₀.symm (f x₀)‖ ≤ η) :
    ∀ {xStar y : E}, xStar ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) → f xStar = 0 →
      y ∈ Metric.closedBall x₀ (kantorovichMinorRoot β L η) → f y = 0 → y = xStar :=
  fun hxStar hfxStar hy hfy ↦ tendsto_nhds_unique
    (nk_conv_closedBall_of_eq_half hβ hL hη hh hU hF hLip hA₀ hA₀_norm hstep₀ hy hfy)
    (nk_conv_closedBall_of_eq_half hβ hL hη hh hU hF hLip hA₀ hA₀_norm hstep₀ hxStar hfxStar)

/-! ### 3. Secant Method with Golden-Ratio Superlinear Order -/

/-- One step of the scalar secant method. -/
@[expose] noncomputable def secantStep (f : ℝ → ℝ) (xPrev xCurr : ℝ) : ℝ :=
  xCurr - f xCurr * (xCurr - xPrev) / (f xCurr - f xPrev)

/-- Unfolding identity for `secantStep`. -/
@[simp] theorem secantStep_def (f : ℝ → ℝ) (xPrev xCurr : ℝ) :
    secantStep f xPrev xCurr = xCurr - f xCurr * (xCurr - xPrev) / (f xCurr - f xPrev) := rfl

/-- Sequence generated by the scalar secant method from two initial points `x₀` and `x₁`. -/
@[expose] noncomputable def secantIter (f : ℝ → ℝ) (x₀ x₁ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | 1 => x₁
  | k + 2 => secantStep f (secantIter f x₀ x₁ k) (secantIter f x₀ x₁ (k + 1))

/-- Base case at 0 for `secantIter`. -/
@[simp] theorem secantIter_zero (f : ℝ → ℝ) (x₀ x₁ : ℝ) : secantIter f x₀ x₁ 0 = x₀ := rfl

/-- Base case at 1 for `secantIter`. -/
@[simp] theorem secantIter_one (f : ℝ → ℝ) (x₀ x₁ : ℝ) : secantIter f x₀ x₁ 1 = x₁ := rfl

/-- Recurrence relation for `secantIter`. -/
@[simp] theorem secantIter_add_two (f : ℝ → ℝ) (x₀ x₁ : ℝ) (k : ℕ) :
    secantIter f x₀ x₁ (k + 2) =
      secantStep f (secantIter f x₀ x₁ k) (secantIter f x₀ x₁ (k + 1)) := rfl

private lemma closedBall_Icc_subset {c δ a b : ℝ}
    (ha : a ∈ Metric.closedBall c δ) (hb : b ∈ Metric.closedBall c δ) :
    Icc a b ⊆ Metric.closedBall c δ := fun z hz ↦ by
  have ha' := abs_le.mp (by simpa [Real.dist_eq] using Metric.mem_closedBall.mp ha)
  have hb' := abs_le.mp (by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hb)
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

private noncomputable def divDiff2 (f : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  f a / ((a - b) * (a - c)) + f b / ((b - a) * (b - c)) + f c / ((c - a) * (c - b))

private lemma divDiff2_swap12 (f : ℝ → ℝ) (a b c : ℝ) :
    divDiff2 f b a c = divDiff2 f a b c := by simp only [divDiff2]; ring

private lemma divDiff2_swap23 (f : ℝ → ℝ) (a b c : ℝ) :
    divDiff2 f a c b = divDiff2 f a b c := by simp only [divDiff2]; ring

private lemma divDiff2_eq_half_fderiv2_ordered {f f' f'' : ℝ → ℝ} {c₀ δ : ℝ}
    (hf : ∀ x ∈ Metric.closedBall c₀ δ, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Metric.closedBall c₀ δ, HasDerivAt f' (f'' x) x)
    {a b c : ℝ} (ha : a ∈ Metric.closedBall c₀ δ) (_hb : b ∈ Metric.closedBall c₀ δ)
    (hc : c ∈ Metric.closedBall c₀ δ) (hab : a < b) (hbc : b < c) :
    ∃ ζ ∈ Metric.closedBall c₀ δ, divDiff2 f a b c = f'' ζ / 2 := by
  have hac : a < c := lt_trans hab hbc
  let s : ℝ := (f b - f a) / (b - a); let Q : ℝ := divDiff2 f a b c
  let p : ℝ → ℝ := fun t ↦ f t - f a - s * (t - a) - Q * (t - a) * (t - b)
  let p' : ℝ → ℝ := fun t ↦ f' t - s - Q * (2 * t - a - b); let p'' : ℝ → ℝ := fun t ↦ f'' t - 2 * Q
  have hp_a : p a = 0 := by simp [p]
  have hp_b : p b = 0 := by
    simp only [p, s, sub_self, mul_zero, sub_zero]; field_simp [(sub_pos.mpr hab).ne']; ring
  have hp_c : p c = 0 := by
    simp only [p, s, Q, divDiff2]
    field_simp [sub_ne_zero.mpr hab.ne, sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hbc.ne,
      sub_ne_zero.mpr hbc.ne', sub_ne_zero.mpr hac.ne, sub_ne_zero.mpr hac.ne']; ring
  have hp_d : ∀ t ∈ Icc a c, HasDerivAt p (p' t) t := fun t ht ↦ by
    have hd2 : HasDerivAt (fun x ↦ s * (x - a)) s t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul s
    have hd3 : HasDerivAt (fun x ↦ Q * (x - a) * (x - b)) (Q * (2 * t - a - b)) t := by
      convert (((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).sub_const b)).const_mul
        Q using 1
      · funext x; simp only [id_eq, Pi.mul_apply]; ring
      · simp only [id_eq]; ring
    convert (((hf t (closedBall_Icc_subset ha hc ht)).sub_const (f a)).sub hd2).sub hd3 using 1
  have hp'_d : ∀ t ∈ Icc a c, HasDerivAt p' (p'' t) t := fun t ht ↦ by
    have hd2 : HasDerivAt (fun x ↦ Q * (2 * x - a - b)) (2 * Q) t := by
      convert ((((hasDerivAt_id t).const_mul 2).sub_const a).sub_const b).const_mul Q using 1
      · funext x; simp
      · ring
    convert ((hf' t (closedBall_Icc_subset ha hc ht)).sub_const s).sub hd2 using 1
  obtain ⟨ξ₁, hξ₁, hp'₁⟩ := exists_hasDerivAt_eq_zero hab
    (fun t ht ↦ (hp_d t (Icc_subset_Icc_right hbc.le ht)).continuousAt.continuousWithinAt)
    (hp_a.trans hp_b.symm)
    fun t ht ↦ hp_d t (Icc_subset_Icc_right hbc.le (Ioo_subset_Icc_self ht))
  obtain ⟨ξ₂, hξ₂, hp'₂⟩ := exists_hasDerivAt_eq_zero hbc
    (fun t ht ↦ (hp_d t (Icc_subset_Icc_left hab.le ht)).continuousAt.continuousWithinAt)
    (hp_b.trans hp_c.symm)
    fun t ht ↦ hp_d t (Icc_subset_Icc_left hab.le (Ioo_subset_Icc_self ht))
  have hξ₁_m : ξ₁ ∈ Icc a c := ⟨hξ₁.1.le, (lt_trans hξ₁.2 hbc).le⟩
  have hξ₂_m : ξ₂ ∈ Icc a c := ⟨(lt_trans hab hξ₂.1).le, hξ₂.2.le⟩
  obtain ⟨ζ, hζ, hp''⟩ := exists_hasDerivAt_eq_zero (lt_trans hξ₁.2 hξ₂.1)
    (fun t ht ↦ (hp'_d t (Icc_subset_Icc hξ₁_m.1 hξ₂_m.2 ht)).continuousAt.continuousWithinAt)
    (hp'₁.trans hp'₂.symm)
    fun t ht ↦ hp'_d t (Icc_subset_Icc hξ₁_m.1 hξ₂_m.2 (Ioo_subset_Icc_self ht))
  refine ⟨ζ, closedBall_Icc_subset ha hc (Icc_subset_Icc hξ₁_m.1 hξ₂_m.2 (Ioo_subset_Icc_self hζ)),
    ?_⟩
  change f'' ζ - 2 * Q = 0 at hp''; linarith

private lemma divDiff2_eq_half_fderiv2 {f f' f'' : ℝ → ℝ} {c₀ δ : ℝ}
    (hf : ∀ x ∈ Metric.closedBall c₀ δ, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Metric.closedBall c₀ δ, HasDerivAt f' (f'' x) x)
    {x₁ x₂ x₃ : ℝ} (h₁ : x₁ ∈ Metric.closedBall c₀ δ) (h₂ : x₂ ∈ Metric.closedBall c₀ δ)
    (h₃ : x₃ ∈ Metric.closedBall c₀ δ) (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₁₃ : x₁ ≠ x₃) :
    ∃ ζ ∈ Metric.closedBall c₀ δ, divDiff2 f x₁ x₂ x₃ = f'' ζ / 2 := by
  wlog h12 : x₁ < x₂ generalizing x₁ x₂
  · rw [← divDiff2_swap12]
    exact this h₂ h₁ h₁₂.symm h₁₃ h₂₃ (lt_of_le_of_ne (not_lt.mp h12) h₁₂.symm)
  rcases lt_or_gt_of_ne h₂₃ with h23 | h32
  · exact divDiff2_eq_half_fderiv2_ordered hf hf' h₁ h₂ h₃ h12 h23
  · rcases lt_or_gt_of_ne h₁₃ with h13 | h31
    · rw [← divDiff2_swap23]; exact divDiff2_eq_half_fderiv2_ordered hf hf' h₁ h₃ h₂ h13 h32
    · rw [← divDiff2_swap23, ← divDiff2_swap12]
      exact divDiff2_eq_half_fderiv2_ordered hf hf' h₃ h₁ h₂ h31 h12

private lemma secantStep_error_bound {f f' f'' : ℝ → ℝ} {xStar δ m M₂ : ℝ} (hδ : 0 < δ)
    (hf : ∀ x ∈ Metric.closedBall xStar δ, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Metric.closedBall xStar δ, HasDerivAt f' (f'' x) x) (hroot : f xStar = 0)
    (hm : 0 < m) (hlow : ∀ x ∈ Metric.closedBall xStar δ, m ≤ |f' x|)
    (hhigh : ∀ x ∈ Metric.closedBall xStar δ, |f'' x| ≤ M₂)
    {u v : ℝ} (hu : u ∈ Metric.closedBall xStar δ) (hv : v ∈ Metric.closedBall xStar δ)
    (huv_or : u = v → v = xStar) :
    |secantStep f u v - xStar| ≤ (M₂ / (2 * m)) * |v - xStar| * |u - xStar| ∧
    (v ≠ xStar → secantStep f u v ≠ v) := by
  have hM₂_nonneg : 0 ≤ M₂ := le_trans (abs_nonneg _) (hhigh u hu)
  have hslope_ord : ∀ {a b : ℝ}, a ∈ Metric.closedBall xStar δ → b ∈ Metric.closedBall xStar δ →
      a < b → m ≤ |(f b - f a) / (b - a)| := fun ha hb hlt ↦ by
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun z hz ↦ (hf z (closedBall_Icc_subset ha hb hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hf z (closedBall_Icc_subset ha hb (Ioo_subset_Icc_self hz)))
    rw [← hξ_eq]; exact hlow ξ (closedBall_Icc_subset ha hb (Ioo_subset_Icc_self hξ))
  have hslope_bound : ∀ {a b : ℝ}, a ∈ Metric.closedBall xStar δ → b ∈ Metric.closedBall xStar δ →
      a ≠ b → m ≤ |(f b - f a) / (b - a)| := fun {a b} ha hb hab ↦ by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hslope_ord ha hb hlt
    · rw [show (f b - f a) / (b - a) = (f a - f b) / (a - b) by
        field_simp [sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hab]; ring]
      exact hslope_ord hb ha hgt
  have hxStar_mem : xStar ∈ Metric.closedBall xStar δ := Metric.mem_closedBall_self hδ.le
  have hf_ne_zero : ∀ {z : ℝ}, z ∈ Metric.closedBall xStar δ → z ≠ xStar → f z ≠ 0 :=
    fun hz hzx hf0 ↦ by
    have hm_le := hslope_bound hxStar_mem hz (Ne.symm hzx)
    rw [hf0, hroot, sub_zero, zero_div, abs_zero] at hm_le; linarith
  by_cases hvx : v = xStar
  · subst hvx; have hstep : secantStep f u v = v := by simp [secantStep_def, hroot]
    rw [hstep, sub_self, abs_zero]; exact ⟨by positivity, fun h ↦ absurd rfl h⟩
  · have huv : u ≠ v := fun h ↦ hvx (huv_or h); have hfv_ne : f v ≠ 0 := hf_ne_zero hv hvx
    have hslope_ge : m ≤ |(f v - f u) / (v - u)| := hslope_bound hu hv huv
    have hfvu_ne : f v - f u ≠ 0 := fun h0 ↦ by rw [h0, zero_div, abs_zero] at hslope_ge; linarith
    have hstep_ne : secantStep f u v ≠ v := by
      rw [secantStep_def]; intro h
      rcases mul_eq_zero.mp ((div_eq_zero_iff.mp (by linarith :
          f v * (v - u) / (f v - f u) = 0)).resolve_right hfvu_ne) with hfv0 | hvu0
      · exact hfv_ne hfv0
      · exact huv (sub_eq_zero.mp hvu0).symm
    refine ⟨?_, fun _ ↦ hstep_ne⟩
    by_cases hux : u = xStar
    · subst hux
      have hstep_x : secantStep f u v = u := by
        rw [secantStep_def, hroot, sub_zero]; field_simp [hfv_ne]; ring
      rw [hstep_x, sub_self, abs_zero]; positivity
    · obtain ⟨ζ, hζ, hdd⟩ := divDiff2_eq_half_fderiv2 hf hf' hu hv hxStar_mem huv hvx hux
      have hdd_eq : divDiff2 f u v xStar = ((u - xStar) * f v - (v - xStar) * f u) /
          ((v - u) * (u - xStar) * (v - xStar)) := by
        simp only [divDiff2, hroot, zero_div, add_zero]
        field_simp [sub_ne_zero.mpr huv, sub_ne_zero.mpr huv.symm, sub_ne_zero.mpr hux,
          sub_ne_zero.mpr hvx]; ring
      have herr_eq : secantStep f u v - xStar =
          divDiff2 f u v xStar * (v - xStar) * (u - xStar) / ((f v - f u) / (v - u)) := by
        rw [secantStep_def, hdd_eq]
        field_simp [hfvu_ne, sub_ne_zero.mpr huv.symm, sub_ne_zero.mpr hux,
          sub_ne_zero.mpr hvx]; ring
      rw [herr_eq, abs_div, abs_mul, abs_mul, hdd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |f'' ζ| / 2 * |v - xStar| * |u - xStar| / |(f v - f u) / (v - u)|
          ≤ (M₂ / 2) * |v - xStar| * |u - xStar| / |(f v - f u) / (v - u)| := by
            have := hhigh ζ hζ; gcongr
        _ ≤ (M₂ / 2) * |v - xStar| * |u - xStar| / m := by gcongr
        _ = (M₂ / (2 * m)) * |v - xStar| * |u - xStar| := by ring

private lemma goldenRatio_pow_le_fib (k : ℕ) :
    Real.goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · norm_num [Nat.fib_add_two]
    · norm_num [Nat.fib_add_two]; exact Real.goldenRatio_lt_two.le
    · rw [show Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) by
          rw [pow_add, Real.goldenRatio_sq]; ring,
        show (Nat.fib (k + 2 + 2) : ℝ) = (Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 1 + 2) : ℝ) by
          rw [Nat.fib_add_two]; push_cast; ring]
      exact add_le_add (ih k (by omega)) (ih (k + 1) (by omega))

/-- Local convergence of the scalar secant method with golden-ratio superlinear order
$\varphi = (1 + \sqrt{5})/2$. -/
theorem secant_goldenRatio_superlinear_order
    (f f' f'' : ℝ → ℝ) (xStar δ m M₂ q : ℝ)
    (hδ : 0 < δ) (hm : 0 < m) (hM₂ : 0 < M₂) (hroot : f xStar = 0)
    (hf : ∀ x ∈ Metric.closedBall xStar δ,
      HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x ∧ m ≤ |f' x| ∧ |f'' x| ≤ M₂)
    (x₀ x₁ : ℝ) (hx_init : x₀ = x₁ → x₀ = xStar)
    (hx₀ : x₀ ∈ Metric.closedBall xStar δ) (hx₁ : x₁ ∈ Metric.closedBall xStar δ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hK₀ : (M₂ / (2 * m)) * |x₀ - xStar| ≤ q) (hK₁ : (M₂ / (2 * m)) * |x₁ - xStar| ≤ q) :
    let K := M₂ / (2 * m); let x := secantIter f x₀ x₁
    (∀ k : ℕ, x k ∈ Metric.closedBall xStar δ) ∧
    (∀ k : ℕ, |x (k + 2) - xStar| ≤ K * |x (k + 1) - xStar| * |x k - xStar|) ∧
    (∀ k : ℕ, K * |x k - xStar| ≤ q ^ (Nat.fib (k + 1))) ∧
    (∀ k : ℕ, 1 ≤ k → |x k - xStar| ≤ K⁻¹ * q ^ (Real.goldenRatio ^ (k - 1))) ∧
    Tendsto x atTop (𝓝 xStar) := by
  let K : ℝ := M₂ / (2 * m); let x : ℕ → ℝ := secantIter f x₀ x₁
  have hK_pos : 0 < K := by positivity
  have hsb : ∀ {u v : ℝ}, u ∈ Metric.closedBall xStar δ → v ∈ Metric.closedBall xStar δ →
      (u = v → v = xStar) →
      |secantStep f u v - xStar| ≤ K * |v - xStar| * |u - xStar| ∧
      (v ≠ xStar → secantStep f u v ≠ v) :=
    fun hu hv huv ↦ secantStep_error_bound hδ (fun z hz ↦ (hf z hz).1)
      (fun z hz ↦ (hf z hz).2.1) hroot hm (fun z hz ↦ (hf z hz).2.2.1)
      (fun z hz ↦ (hf z hz).2.2.2) hu hv huv
  have hind : ∀ k : ℕ, x k ∈ Metric.closedBall xStar δ ∧ K * |x k - xStar| ≤ q ^ (Nat.fib (k + 1)) ∧
      (x k = x (k + 1) → x (k + 1) = xStar) ∧
      (x (k + 1) ∈ Metric.closedBall xStar δ →
        |x (k + 2) - xStar| ≤ K * |x (k + 1) - xStar| * |x k - xStar|) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · refine ⟨hx₀, by change K * |x₀ - xStar| ≤ q ^ 1; simpa only [pow_one] using hK₀,
          fun h ↦ by change x₀ = x₁ at h; rw [show x (0 + 1) = x₁ from rfl, ← h]; exact hx_init h,
          fun _ ↦ (hsb hx₀ hx₁ (fun h ↦ by rw [← h]; exact hx_init h)).1⟩
      · have h0 := (hsb hx₀ hx₁ (fun h ↦ by rw [← h]; exact hx_init h)).2
        have h12_or : x 1 = x 2 → x 2 = xStar := fun h12 ↦ by
          change x₁ = secantStep f x₀ x₁ at h12; change secantStep f x₀ x₁ = xStar
          rw [← h12]; by_contra h1x; exact h0 h1x h12.symm
        exact ⟨hx₁, by change K * |x₁ - xStar| ≤ q ^ 1; simpa only [pow_one] using hK₁, h12_or,
          fun hx2 ↦ (hsb hx₁ hx2 h12_or).1⟩
      · have ih_k := ih k (by omega); have ih_k1 := ih (k + 1) (by omega)
        have hx_k2_ball : x (k + 2) ∈ Metric.closedBall xStar δ := by
          rw [Metric.mem_closedBall, Real.dist_eq]
          calc |x (k + 2) - xStar| ≤ K * |x (k + 1) - xStar| * |x k - xStar| := ih_k.2.2.2 ih_k1.1
            _ ≤ q ^ (Nat.fib (k + 2)) * |x k - xStar| :=
              mul_le_mul_of_nonneg_right ih_k1.2.1 (abs_nonneg _)
            _ ≤ 1 * |x k - xStar| :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1.le) (abs_nonneg _)
            _ ≤ δ := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp ih_k.1
        have hK_k2 : K * |x (k + 2) - xStar| ≤ q ^ (Nat.fib (k + 3)) := by
          rw [Nat.fib_add_two, add_comm (Nat.fib (k + 1)), pow_add]
          calc K * |x (k + 2) - xStar|
              ≤ K * (K * |x (k + 1) - xStar| * |x k - xStar|) :=
                  mul_le_mul_of_nonneg_left (ih_k.2.2.2 ih_k1.1) hK_pos.le
            _ = (K * |x (k + 1) - xStar|) * (K * |x k - xStar|) := by ring
            _ ≤ q ^ (Nat.fib (k + 2)) * q ^ (Nat.fib (k + 1)) :=
                mul_le_mul ih_k1.2.1 ih_k.2.1 (by positivity) (pow_nonneg hq0 _)
        have h_or : x (k + 2) = x (k + 3) → x (k + 3) = xStar := fun h23 ↦ by
          have hs := (hsb ih_k1.1 hx_k2_ball ih_k1.2.2.1).2
          change x (k + 2) = secantStep f (x (k + 1)) (x (k + 2)) at h23
          change secantStep f (x (k + 1)) (x (k + 2)) = xStar
          rw [← h23]; by_contra h2x; exact hs h2x h23.symm
        exact ⟨hx_k2_ball, hK_k2, h_or, fun hx_k3 ↦ (hsb hx_k2_ball hx_k3 h_or).1⟩
  have hfib_err : ∀ k, K * |x k - xStar| ≤ q ^ (Nat.fib (k + 1)) := fun k ↦ (hind k).2.1
  have hfib_ge : ∀ k : ℕ, k ≤ Nat.fib (k + 1) := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      rcases k with _ | _ | k
      · simp
      · simp
      · rw [Nat.fib_add_two]; have := ihk k (by omega); have := ihk (k + 1) (by omega)
        have : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega); omega
  have h_tend : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul K⁻¹)
    calc |x k - xStar| = K⁻¹ * (K * |x k - xStar|) := by field_simp [hK_pos.ne']
      _ ≤ K⁻¹ * q ^ (Nat.fib (k + 1)) := mul_le_mul_of_nonneg_left (hfib_err k) (by positivity)
      _ ≤ K⁻¹ * q ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le (hfib_ge k)) (by positivity)
  refine ⟨fun k ↦ (hind k).1, fun k ↦ (hind k).2.2.2 (hind (k + 1)).1, hfib_err,
    fun k hk ↦ ?_, h_tend⟩
  have hpow_le : Real.goldenRatio ^ (k - 1) ≤ (Nat.fib (k + 1) : ℝ) := by
    have h := goldenRatio_pow_le_fib (k - 1); rwa [show k - 1 + 2 = k + 1 by omega] at h
  have hq_pow : q ^ (Nat.fib (k + 1)) ≤ q ^ (Real.goldenRatio ^ (k - 1)) := by
    rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · rw [zero_pow (Nat.fib_pos.mpr (by omega)).ne',
        Real.zero_rpow (pow_ne_zero _ Real.goldenRatio_ne_zero)]
    · rw [← Real.rpow_natCast q (Nat.fib (k + 1))]
      exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq1.le hpow_le
  calc |x k - xStar| = K⁻¹ * (K * |x k - xStar|) := by field_simp [hK_pos.ne']
    _ ≤ K⁻¹ * q ^ (Nat.fib (k + 1)) := mul_le_mul_of_nonneg_left (hfib_err k) (by positivity)
    _ ≤ K⁻¹ * q ^ (Real.goldenRatio ^ (k - 1)) := mul_le_mul_of_nonneg_left hq_pow (by positivity)

/-! ### 4. Halley's Method with Local Cubic Convergence -/

/-- One step of Halley's third-order method:
$x_{\mathrm{next}} = x - \frac{2 f(x) f'(x)}{2 f'(x)^2 - f(x) f''(x)}$. -/
@[expose] noncomputable def halleyStep (f f' f'' : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - (2 * f x * f' x) / (2 * (f' x) ^ 2 - f x * f'' x)

/-- Unfolding identity for `halleyStep`. -/
@[simp] theorem halleyStep_def (f f' f'' : ℝ → ℝ) (x : ℝ) :
    halleyStep f f' f'' x = x - (2 * f x * f' x) / (2 * (f' x) ^ 2 - f x * f'' x) := rfl

/-- Sequence generated by Halley's method from initial point `x₀`. -/
@[expose] noncomputable def halleyIter (f f' f'' : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => halleyStep f f' f'' (halleyIter f f' f'' x₀ k)

/-- Base case for `halleyIter`. -/
@[simp] theorem halleyIter_zero (f f' f'' : ℝ → ℝ) (x₀ : ℝ) : halleyIter f f' f'' x₀ 0 = x₀ := rfl

/-- Recurrence step for `halleyIter`. -/
@[simp] theorem halleyIter_succ (f f' f'' : ℝ → ℝ) (x₀ : ℝ) (k : ℕ) :
    halleyIter f f' f'' x₀ (k + 1) = halleyStep f f' f'' (halleyIter f f' f'' x₀ k) := rfl

private lemma mvt_pow_bound {φ φ' : ℝ → ℝ} {C : ℝ} {n : ℕ}
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s) (h0 : φ 0 = 0)
    (hbd : ∀ s ∈ Ico (0 : ℝ) 1, |φ' s| ≤ C * s ^ n) :
    ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ (C / ((n : ℝ) + 1)) * s ^ (n + 1) := by
  let B : ℝ → ℝ := fun s ↦ (C / ((n : ℝ) + 1)) * s ^ (n + 1)
  have hB : ∀ s : ℝ, HasDerivAt B (C * s ^ n) s := fun s ↦ by
    have h := (hasDerivAt_pow (n + 1) s).const_mul (C / ((n : ℝ) + 1))
    convert h using 1; have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]; push_cast; field_simp [hne]
  intro s hs
  simpa [B, Real.norm_eq_abs] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [B, h0]) hB (fun t ht ↦ by simpa [Real.norm_eq_abs] using hbd t ht) hs

private lemma halley_taylor_remainders {f f' f'' f''' : ℝ → ℝ} {xStar δ M₃ : ℝ}
    (hδ : 0 < δ) (hroot : f xStar = 0)
    (hf : ∀ x ∈ Metric.closedBall xStar δ,
      HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x ∧ HasDerivAt f'' (f''' x) x ∧ |f''' x| ≤ M₃)
    {x : ℝ} (hx : x ∈ Metric.closedBall xStar δ) :
    let e := x - xStar; let a₁ := f' xStar; let a₂ := f'' xStar
    |f'' x - a₂| ≤ M₃ * |e| ∧ |f' x - (a₁ + a₂ * e)| ≤ (M₃ / 2) * |e| ^ 2 ∧
    |f x - (a₁ * e + (a₂ / 2) * e ^ 2)| ≤ (M₃ / 6) * |e| ^ 3 := by
  let e : ℝ := x - xStar; let a₁ : ℝ := f' xStar; let a₂ : ℝ := f'' xStar
  let γ : ℝ → ℝ := fun s ↦ xStar + s * e
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Metric.closedBall xStar δ := fun s hs ↦ by
    simpa [γ, e, smul_eq_mul] using
      (convex_closedBall xStar δ).add_smul_sub_mem (Metric.mem_closedBall_self hδ.le) hx hs
  have hγd : ∀ s : ℝ, HasDerivAt γ e s := fun s ↦ by
    simpa [γ] using (((hasDerivAt_id s).mul_const e).const_add xStar)
  have hb2 : ∀ s ∈ Icc (0 : ℝ) 1, |f'' (γ s) - a₂| ≤ M₃ * |e| * s := fun s hs ↦
    le_trans (mvt_pow_bound (n := 0) (C := M₃ * |e|)
      (fun t ht ↦ ((hf (γ t) (hγ_mem t ht)).2.2.1.comp t (hγd t)).sub_const a₂) (by simp [γ, a₂])
      (fun t ht ↦ by
        rw [pow_zero, mul_one, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hf (γ t) (hγ_mem t (Ico_subset_Icc_self ht))).2.2.2)
          (abs_nonneg _)) s hs) (le_of_eq (by norm_num))
  have hb1 : ∀ s ∈ Icc (0 : ℝ) 1, |f' (γ s) - a₁ - a₂ * e * s| ≤ (M₃ / 2) * |e| ^ 2 * s ^ 2 :=
    fun s hs ↦ le_trans (mvt_pow_bound (n := 1) (C := M₃ * |e| ^ 2)
      (φ' := fun t ↦ (f'' (γ t) - a₂) * e)
      (fun t ht ↦ by
        have h12 := (((hf (γ t) (hγ_mem t ht)).2.1.comp t (hγd t)).sub_const a₁).sub
          (by simpa using (hasDerivAt_id t).const_mul (a₂ * e))
        rwa [show f'' (γ t) * e - a₂ * e = (f'' (γ t) - a₂) * e by ring] at h12) (by simp [γ, a₁])
      (fun t ht ↦ by
        rw [pow_one, abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (hb2 t (Ico_subset_Icc_self ht))
          (abs_nonneg _)) (le_of_eq (by ring))) s hs) (le_of_eq (by push_cast; ring))
  have hb0 : ∀ s ∈ Icc (0 : ℝ) 1,
      |f (γ s) - a₁ * e * s - (a₂ / 2) * e ^ 2 * s ^ 2| ≤ (M₃ / 6) * |e| ^ 3 * s ^ 3 :=
    fun s hs ↦ le_trans (mvt_pow_bound (n := 2) (C := (M₃ / 2) * |e| ^ 3)
      (φ' := fun t ↦ (f' (γ t) - a₁ - a₂ * e * t) * e)
      (fun t ht ↦ by
        have h3 : HasDerivAt (fun u ↦ (a₂ / 2) * e ^ 2 * u ^ 2) ((a₂ / 2) * e ^ 2 * (2 * t)) t := by
          convert (hasDerivAt_pow 2 t).const_mul ((a₂ / 2) * e ^ 2) using 1; ring
        have h123 := (((hf (γ t) (hγ_mem t ht)).1.comp t (hγd t)).sub
          (by simpa using (hasDerivAt_id t).const_mul (a₁ * e))).sub h3
        rwa [show f' (γ t) * e - a₁ * e - a₂ / 2 * e ^ 2 * (2 * t) =
          (f' (γ t) - a₁ - a₂ * e * t) * e by ring] at h123) (by simp [γ, hroot])
      (fun t ht ↦ by
        rw [abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (hb1 t (Ico_subset_Icc_self ht))
          (abs_nonneg _)) (le_of_eq (by ring))) s hs) (le_of_eq (by push_cast; ring))
  refine ⟨by simpa [γ, e, a₂] using hb2 1 ⟨zero_le_one, le_rfl⟩,
    by simpa [γ, e, a₁, a₂, sub_sub] using hb1 1 ⟨zero_le_one, le_rfl⟩,
    by simpa [γ, e, a₁, a₂, sub_sub] using hb0 1 ⟨zero_le_one, le_rfl⟩⟩

private lemma halley_den_lower (a₁ a₂ e r₀ r₁ r₂ M₃ B_d r : ℝ)
    (hM₃ : 0 ≤ M₃) (he_le : |e| ≤ r) (hr1 : r ≤ 1)
    (hr0 : |r₀| ≤ (M₃ / 6) * |e| ^ 3) (hr1_bd : |r₁| ≤ (M₃ / 2) * |e| ^ 2) (hr2 : |r₂| ≤ M₃ * |e|)
    (hBd : B_d = 4 * |a₁| * (|a₂| + M₃ / 2) + 2 * (|a₂| + M₃ / 2) ^ 2 +
      (|a₁| + |a₂| / 2 + M₃ / 6) * (|a₂| + M₃) + 1) (hr_Bd : r ≤ a₁ ^ 2 / B_d) :
    a₁ ^ 2 ≤ 2 * (a₁ + a₂ * e + r₁) ^ 2 - (a₁ * e + (a₂ / 2) * e ^ 2 + r₀) * (a₂ + r₂) := by
  have he1 : |e| ≤ 1 := le_trans he_le hr1
  have he2 : |e| ^ 2 ≤ |e| := by nlinarith [abs_nonneg e]
  have he3 : |e| ^ 3 ≤ |e| := by nlinarith [abs_nonneg e, sq_nonneg (|e|)]
  have hlin : |a₂ * e + r₁| ≤ (|a₂| + M₃ / 2) * |e| := by
    have := abs_add_le (a₂ * e) r₁; rw [abs_mul] at this; nlinarith [abs_nonneg a₂, hr1_bd, he2]
  have hsq : |(a₂ * e + r₁) ^ 2| ≤ (|a₂| + M₃ / 2) ^ 2 * |e| := by
    rw [abs_pow]
    exact le_trans (by simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hlin 2)
      (mul_le_mul_of_nonneg_left he2 (sq_nonneg _))
  have hfx : |a₁ * e + (a₂ / 2) * e ^ 2 + r₀| ≤ (|a₁| + |a₂| / 2 + M₃ / 6) * |e| := by
    have htr := le_trans (abs_add_le _ r₀)
      (add_le_add (abs_add_le (a₁ * e) ((a₂ / 2) * e ^ 2)) le_rfl)
    simp only [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow] at htr
    nlinarith [abs_nonneg a₂, hr0, he2, he3]
  have hf'' : |a₂ + r₂| ≤ |a₂| + M₃ := by have := abs_add_le a₂ r₂; nlinarith [hr2, hM₃, he1]
  let D := 2 * (a₁ + a₂ * e + r₁) ^ 2 - (a₁ * e + (a₂ / 2) * e ^ 2 + r₀) * (a₂ + r₂)
  have hD_err : |D - 2 * a₁ ^ 2| ≤ B_d * |e| := by
    rw [show D - 2 * a₁ ^ 2 = 4 * a₁ * (a₂ * e + r₁) + 2 * (a₂ * e + r₁) ^ 2 -
        (a₁ * e + (a₂ / 2) * e ^ 2 + r₀) * (a₂ + r₂) by dsimp [D]; ring]
    refine (abs_sub _ _).trans (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 4 * |a₁|)
    have h2 := mul_le_mul_of_nonneg_left hsq zero_le_two
    have h3 := mul_le_mul hfx hf'' (abs_nonneg _) (by positivity)
    nlinarith [hBd, abs_nonneg e]
  have hBd_pos : 0 < B_d := by rw [hBd]; positivity
  have hBd_mul : B_d * |e| ≤ a₁ ^ 2 := le_trans (mul_le_mul_of_nonneg_left (le_trans he_le hr_Bd)
    hBd_pos.le) (by rw [mul_div_cancel₀ _ hBd_pos.ne'])
  have hD_sub : 2 * a₁ ^ 2 - D ≤ |D - 2 * a₁ ^ 2| := by rw [abs_sub_comm]; exact le_abs_self _
  change a₁ ^ 2 ≤ D; linarith

private lemma halley_num_id (a₁ a₂ e r₀ r₁ r₂ : ℝ) :
    e * (2 * (a₁ + a₂ * e + r₁) ^ 2 - (a₁ * e + (a₂ / 2) * e ^ 2 + r₀) * (a₂ + r₂)) -
      2 * (a₁ * e + (a₂ / 2) * e ^ 2 + r₀) * (a₁ + a₂ * e + r₁) =
    e ^ 3 * (a₂ ^ 2 / 2) + r₀ * (-2 * a₁ - 3 * a₂ * e - 2 * r₁ - r₂ * e) +
    r₁ * (2 * a₁ * e + 3 * a₂ * e ^ 2 + 2 * r₁ * e) + r₂ * (-a₁ * e ^ 2 - (a₂ / 2) * e ^ 3) := by
  ring

private lemma halley_num_bound (a₁ a₂ e r₀ r₁ r₂ M₃ K_num : ℝ)
    (hM₃ : 0 ≤ M₃) (he1 : |e| ≤ 1)
    (hr0 : |r₀| ≤ (M₃ / 6) * |e| ^ 3) (hr1 : |r₁| ≤ (M₃ / 2) * |e| ^ 2) (hr2 : |r₂| ≤ M₃ * |e|)
    (hK : K_num = (1 / 2) * |a₂| ^ 2 + (M₃ / 6) * (2 * |a₁| + 3 * |a₂| + 2 * (M₃ / 2) + M₃) +
      (M₃ / 2) * (2 * |a₁| + 3 * |a₂| + 2 * (M₃ / 2)) + M₃ * (|a₁| + |a₂| / 2)) :
    |e * (2 * (a₁ + a₂ * e + r₁) ^ 2 - (a₁ * e + (a₂ / 2) * e ^ 2 + r₀) * (a₂ + r₂)) -
      2 * (a₁ * e + (a₂ / 2) * e ^ 2 + r₀) * (a₁ + a₂ * e + r₁)| ≤ K_num * |e| ^ 3 := by
  have he2 : |e| ^ 2 ≤ |e| := by nlinarith [abs_nonneg e]
  have he32 : |e| ^ 3 ≤ |e| ^ 2 := by nlinarith [abs_nonneg e, sq_nonneg (|e|)]
  have hr1_half : |r₁| ≤ M₃ / 2 := le_trans hr1 (by nlinarith [abs_nonneg e])
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have h_a2 : |e ^ 3 * (a₂ ^ 2 / 2)| ≤ (1 / 2) * |a₂| ^ 2 * |e| ^ 3 := by
    simp only [abs_mul, abs_div, abs_pow, abs_of_pos h2pos]; exact le_of_eq (by ring)
  have h_r0 : |r₀ * (-2 * a₁ - 3 * a₂ * e - 2 * r₁ - r₂ * e)| ≤
      ((M₃ / 6) * (2 * |a₁| + 3 * |a₂| + 2 * (M₃ / 2) + M₃)) * |e| ^ 3 := by
    have hc : |-2 * a₁ - 3 * a₂ * e - 2 * r₁ - r₂ * e| ≤
      2 * |a₁| + 3 * |a₂| + 2 * (M₃ / 2) + M₃ := by
      refine (abs_sub _ _).trans (le_trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (abs_sub _ _) le_rfl)) le_rfl) ?_)
      simp only [abs_mul, abs_neg, abs_of_pos h2pos, abs_of_pos h3pos]
      nlinarith [abs_nonneg a₂, abs_nonneg e, hr2, hr1_half]
    rw [abs_mul]; exact le_trans (mul_le_mul hr0 hc (abs_nonneg _) (by positivity))
      (by ring_nf; rfl)
  have h_r1 : |r₁ * (2 * a₁ * e + 3 * a₂ * e ^ 2 + 2 * r₁ * e)| ≤
      ((M₃ / 2) * (2 * |a₁| + 3 * |a₂| + 2 * (M₃ / 2))) * |e| ^ 3 := by
    have hc : |2 * a₁ * e + 3 * a₂ * e ^ 2 + 2 * r₁ * e| ≤
        (2 * |a₁| + 3 * |a₂| + 2 * (M₃ / 2)) * |e| := by
      refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
      simp only [abs_mul, abs_pow, abs_of_pos h2pos, abs_of_pos h3pos]
      nlinarith [abs_nonneg a₂, abs_nonneg e, hr1_half]
    rw [abs_mul]; exact le_trans (mul_le_mul hr1 hc (abs_nonneg _) (by positivity))
      (by ring_nf; rfl)
  have h_r2 : |r₂ * (-a₁ * e ^ 2 - (a₂ / 2) * e ^ 3)| ≤ (M₃ * (|a₁| + |a₂| / 2)) * |e| ^ 3 := by
    have hc : |-a₁ * e ^ 2 - (a₂ / 2) * e ^ 3| ≤ (|a₁| + |a₂| / 2) * |e| ^ 2 := by
      refine (abs_sub _ _).trans ?_
      simp only [abs_mul, abs_neg, abs_div, abs_of_pos h2pos, abs_pow]
      nlinarith [abs_nonneg a₂, he32]
    rw [abs_mul]; exact le_trans (mul_le_mul hr2 hc (abs_nonneg _) (by positivity))
      (by ring_nf; rfl)
  rw [halley_num_id]
  refine (abs_add_le _ _).trans (le_trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl) ?_)
  linarith [h_a2, h_r0, h_r1, h_r2, show K_num * |e| ^ 3 = (1 / 2) * |a₂| ^ 2 * |e| ^ 3 +
    ((M₃ / 6) * (2 * |a₁| + 3 * |a₂| + 2 * (M₃ / 2) + M₃)) * |e| ^ 3 +
    ((M₃ / 2) * (2 * |a₁| + 3 * |a₂| + 2 * (M₃ / 2))) * |e| ^ 3 +
    (M₃ * (|a₁| + |a₂| / 2)) * |e| ^ 3 by rw [hK]; ring]

private lemma halley_step_pointwise {f f' f'' f''' : ℝ → ℝ} {xStar δ M₃ : ℝ}
    (hδ : 0 < δ) (hM₃ : 0 ≤ M₃) (hroot : f xStar = 0) (hderiv : f' xStar ≠ 0)
    (hf : ∀ x ∈ Metric.closedBall xStar δ,
      HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x ∧ HasDerivAt f'' (f''' x) x ∧ |f''' x| ≤ M₃)
    {B_d r K_num C : ℝ}
    (hBd_def : B_d = 4 * |f' xStar| * (|f'' xStar| + M₃ / 2) + 2 * (|f'' xStar| + M₃ / 2) ^ 2 +
      (|f' xStar| + |f'' xStar| / 2 + M₃ / 6) * (|f'' xStar| + M₃) + 1)
    (hr_δ : r ≤ δ) (hr_1 : r ≤ 1) (hr_Bd : r ≤ (f' xStar) ^ 2 / B_d)
    (hK_def : K_num = (1 / 2) * |f'' xStar| ^ 2 +
      (M₃ / 6) * (2 * |f' xStar| + 3 * |f'' xStar| + 2 * (M₃ / 2) + M₃) +
      (M₃ / 2) * (2 * |f' xStar| + 3 * |f'' xStar| + 2 * (M₃ / 2)) +
      M₃ * (|f' xStar| + |f'' xStar| / 2))
    (hC_ge : K_num / (f' xStar) ^ 2 ≤ C) {x : ℝ} (hx : x ∈ Metric.closedBall xStar r) :
    2 * (f' x) ^ 2 - f x * f'' x ≠ 0 ∧ |halleyStep f f' f'' x - xStar| ≤ C * |x - xStar| ^ 3 := by
  let a₁ : ℝ := f' xStar; let a₂ : ℝ := f'' xStar; let e : ℝ := x - xStar
  have ha1_pos : 0 < a₁ ^ 2 := sq_pos_iff.mpr hderiv
  have hK_nonneg : 0 ≤ K_num := by rw [hK_def]; positivity
  have he_le_r : |e| ≤ r := by simpa [Real.dist_eq, e] using Metric.mem_closedBall.mp hx
  obtain ⟨hr2_le, hr1_le, hr0_le⟩ :=
    halley_taylor_remainders hδ hroot hf (Metric.closedBall_subset_closedBall hr_δ hx)
  let r₀ := f x - (a₁ * e + (a₂ / 2) * e ^ 2); let r₁ := f' x - (a₁ + a₂ * e); let r₂ := f'' x - a₂
  have hf_eq : f x = a₁ * e + (a₂ / 2) * e ^ 2 + r₀ := by dsimp [r₀]; ring
  have hf'_eq : f' x = a₁ + a₂ * e + r₁ := by dsimp [r₁]; ring
  have hf''_eq : f'' x = a₂ + r₂ := by dsimp [r₂]; ring
  have hD_low : a₁ ^ 2 ≤ 2 * (f' x) ^ 2 - f x * f'' x := by
    rw [hf_eq, hf'_eq, hf''_eq]
    exact halley_den_lower a₁ a₂ e r₀ r₁ r₂ M₃ B_d r hM₃ he_le_r hr_1 hr0_le hr1_le hr2_le
      hBd_def hr_Bd
  have hD_pos : 0 < 2 * (f' x) ^ 2 - f x * f'' x := lt_of_lt_of_le ha1_pos hD_low
  have hnum_bd : |e * (2 * (f' x) ^ 2 - f x * f'' x) - 2 * f x * f' x| ≤ K_num * |e| ^ 3 := by
    rw [hf_eq, hf'_eq, hf''_eq]
    exact halley_num_bound a₁ a₂ e r₀ r₁ r₂ M₃ K_num hM₃ (le_trans he_le_r hr_1)
      hr0_le hr1_le hr2_le hK_def
  refine ⟨hD_pos.ne', ?_⟩
  rw [show halleyStep f f' f'' x - xStar =
    (e * (2 * (f' x) ^ 2 - f x * f'' x) - 2 * f x * f' x) / (2 * (f' x) ^ 2 - f x * f'' x) by
      rw [halleyStep_def]; field_simp [hD_pos.ne']; dsimp [e]; ring, abs_div, abs_of_pos hD_pos]
  calc _ ≤ (K_num * |e| ^ 3) / (2 * (f' x) ^ 2 - f x * f'' x) :=
        div_le_div_of_nonneg_right hnum_bd hD_pos.le
    _ ≤ (K_num * |e| ^ 3) / a₁ ^ 2 := div_le_div_of_nonneg_left
        (mul_nonneg hK_nonneg (pow_nonneg (abs_nonneg e) 3)) ha1_pos hD_low
    _ ≤ C * |e| ^ 3 := by
        rw [← div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_right hC_ge (by positivity)

/-- Local cubic convergence of Halley's method at a simple zero. -/
theorem halley_cubic_local_convergence
    (f f' f'' f''' : ℝ → ℝ) (xStar δ M₃ : ℝ)
    (hδ : 0 < δ) (hM₃ : 0 ≤ M₃) (hroot : f xStar = 0) (hderiv : f' xStar ≠ 0)
    (hf : ∀ x ∈ Metric.closedBall xStar δ,
      HasDerivAt f (f' x) x ∧ HasDerivAt f' (f'' x) x ∧ HasDerivAt f'' (f''' x) x ∧ |f''' x| ≤ M₃) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ δ ∧ 0 < C ∧
      (∀ x ∈ Metric.closedBall xStar r,
        2 * (f' x) ^ 2 - f x * f'' x ≠ 0 ∧ |halleyStep f f' f'' x - xStar| ≤ C * |x - xStar| ^ 3) ∧
      (∀ x₀ q : ℝ, |x₀ - xStar| ≤ r → 0 ≤ q → q < 1 → C * |x₀ - xStar| ^ 2 ≤ q →
        (∀ k : ℕ, |halleyIter f f' f'' x₀ k - xStar| ≤ |x₀ - xStar| * q ^ ((3 ^ k - 1) / 2)) ∧
        Tendsto (halleyIter f f' f'' x₀) atTop (𝓝 xStar)) := by
  let a₁ : ℝ := f' xStar; let a₂ : ℝ := f'' xStar
  let B_d : ℝ := 4 * |a₁| * (|a₂| + M₃ / 2) + 2 * (|a₂| + M₃ / 2) ^ 2 +
    (|a₁| + |a₂| / 2 + M₃ / 6) * (|a₂| + M₃) + 1
  let r : ℝ := min δ (min 1 (a₁ ^ 2 / B_d))
  have ha1_pos : 0 < a₁ ^ 2 := sq_pos_iff.mpr hderiv; have hBd_pos : 0 < B_d := by positivity
  let K_num : ℝ := (1 / 2) * |a₂| ^ 2 + (M₃ / 6) * (2 * |a₁| + 3 * |a₂| + 2 * (M₃ / 2) + M₃) +
    (M₃ / 2) * (2 * |a₁| + 3 * |a₂| + 2 * (M₃ / 2)) + M₃ * (|a₁| + |a₂| / 2)
  let C : ℝ := max 1 (K_num / a₁ ^ 2)
  have hstep_bound : ∀ x ∈ Metric.closedBall xStar r,
      2 * (f' x) ^ 2 - f x * f'' x ≠ 0 ∧ |halleyStep f f' f'' x - xStar| ≤ C * |x - xStar| ^ 3 :=
    fun x hx ↦ halley_step_pointwise hδ hM₃ hroot hderiv hf rfl (min_le_left _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _)) rfl (le_max_right _ _) hx
  refine ⟨r, C, lt_min hδ (lt_min one_pos (div_pos ha1_pos hBd_pos)), min_le_left _ _,
    lt_of_lt_of_le one_pos (le_max_left _ _), hstep_bound, fun x₀ q hx₀ hq0 hq1 hCq ↦ ?_⟩
  have hind : ∀ k : ℕ, |halleyIter f f' f'' x₀ k - xStar| ≤ |x₀ - xStar| * q ^ ((3 ^ k - 1) / 2) ∧
      |halleyIter f f' f'' x₀ k - xStar| ≤ r := fun k ↦ by
    induction k with
    | zero => simpa using hx₀
    | succ k ih =>
      have hstep := (hstep_bound _ (by rw [Metric.mem_closedBall, Real.dist_eq]; exact ih.2)).2
      have hpow_id : 3 * ((3 ^ k - 1) / 2) + 1 = (3 ^ (k + 1) - 1) / 2 := by
        have h1 : 3 ^ k % 2 = 1 := by simp [Nat.pow_mod]
        have h2 : 3 ^ (k + 1) % 2 = 1 := by simp [Nat.pow_mod]
        have h3 := Nat.one_le_pow k 3 (by omega); rw [pow_succ']; omega
      have herr : |halleyIter f f' f'' x₀ (k + 1) - xStar| ≤
          |x₀ - xStar| * q ^ ((3 ^ (k + 1) - 1) / 2) := by
        rw [halleyIter_succ]
        calc _ ≤ C * |halleyIter f f' f'' x₀ k - xStar| ^ 3 := hstep
          _ ≤ C * (|x₀ - xStar| * q ^ ((3 ^ k - 1) / 2)) ^ 3 := by gcongr; exact ih.1
          _ = (C * |x₀ - xStar| ^ 2) * |x₀ - xStar| * (q ^ ((3 ^ k - 1) / 2)) ^ 3 := by ring
          _ ≤ q * |x₀ - xStar| * (q ^ ((3 ^ k - 1) / 2)) ^ 3 := by gcongr
          _ = |x₀ - xStar| * q ^ ((3 ^ (k + 1) - 1) / 2) := by
              rw [← hpow_id, ← pow_mul, pow_succ']; ring
      exact ⟨herr, le_trans herr (le_trans (mul_le_mul_of_nonneg_left
        (pow_le_one₀ hq0 hq1.le) (abs_nonneg _)) (by rw [mul_one]; exact hx₀))⟩
  have h1 : ∀ k : ℕ, |halleyIter f f' f'' x₀ k - xStar| ≤ |x₀ - xStar| * q ^ ((3 ^ k - 1) / 2) :=
    fun k ↦ (hind k).1
  have hexp_ge : ∀ k : ℕ, k ≤ (3 ^ k - 1) / 2 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k _ => have := Nat.one_le_pow k 3 (by omega); rw [pow_succ']; omega
  refine ⟨h1, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ le_trans (h1 k)
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le (hexp_ge k)) (abs_nonneg _)))
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul |x₀ - xStar|)

/-! ### 5. Concrete Non-Degenerate Witnesses -/

/-- Concrete non-degenerate witness for `newtonKantorovich_semilocal_convergence` and
`newtonKantorovich_uniqueness_ball` on $F(x) = x^2 - 2$ at $x_0 = 3/2$ with $h = 1/18 < 1/2$. -/
theorem witness_newtonKantorovich_sq_sub_two :
    ∃ (x : ℕ → ℝ) (xStar : ℝ),
      xStar ∈ Metric.closedBall (3 / 2 : ℝ) (kantorovichMinorRoot (1 / 3) 2 (1 / 12)) ∧
      x 0 = 3 / 2 ∧
      (∀ k : ℕ, x k ∈ Metric.closedBall (3 / 2 : ℝ) (kantorovichMinorRoot (1 / 3) 2 (1 / 12)) ∧
        2 * x k ≠ 0 ∧ x (k + 1) = x k - (x k ^ 2 - 2) / (2 * x k)) ∧
      xStar ^ 2 - 2 = 0 ∧ Tendsto x atTop (𝓝 xStar) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ (2 / 3 * 2 ^ k)⁻¹ * (1 / 6) ^ (2 ^ k)) ∧
      (∀ y ∈ Metric.ball (3 / 2 : ℝ) (kantorovichMajorRoot (1 / 3) 2 (1 / 12)),
        y ^ 2 - 2 = 0 → y = xStar) := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 - 2
  let f' : ℝ → (ℝ →L[ℝ] ℝ) := fun t ↦ (2 * t) • ContinuousLinearMap.id ℝ ℝ
  let A₀ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (3 : ℝ) (by norm_num))
  have hA₀ : (A₀ : ℝ →L[ℝ] ℝ) = f' (3 / 2 : ℝ) := by ext; simp [A₀, f']; ring
  have hA₀_symm : ∀ v : ℝ, A₀.symm v = v / 3 := fun v ↦ by
    simp only [A₀, ContinuousLinearEquiv.unitsEquivAut_apply_symm]; change v * (3 : ℝ)⁻¹ = v / 3
    ring
  have hA₀_norm : ‖(A₀.symm : ℝ →L[ℝ] ℝ)‖ ≤ (1 / 3 : ℝ) :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
      change |A₀.symm v| ≤ (1 / 3 : ℝ) * |v|
      rw [hA₀_symm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have hstep₀ : ‖A₀.symm (f (3 / 2 : ℝ))‖ ≤ (1 / 12 : ℝ) := by
    change |A₀.symm ((3 / 2 : ℝ) ^ 2 - 2)| ≤ 1 / 12; rw [hA₀_symm]; norm_num
  have hF : ∀ t ∈ (Set.univ : Set ℝ), HasFDerivAt f (f' t) t := fun t _ ↦ by
    convert ((hasDerivAt_pow 2 t).sub_const (2 : ℝ)).hasFDerivAt using 1; ext; simp [f']
  have hLip : ∀ s ∈ (Set.univ : Set ℝ), ∀ t ∈ (Set.univ : Set ℝ), ‖f' s - f' t‖ ≤ 2 * ‖s - t‖ :=
    fun s _ t _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change |2 * s * v - 2 * t * v| ≤ 2 * |s - t| * |v|
      rw [show 2 * s * v - 2 * t * v = 2 * (s - t) * v by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨x, xStar, hxStar_ball, hx0, hstep, hfStar, htend, _, hrate⟩ :=
    newtonKantorovich_semilocal_convergence f f' Set.univ (3 / 2 : ℝ) A₀ (1 / 3) 2 (1 / 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Set.subset_univ _) hF hLip hA₀
      hA₀_norm hstep₀
  refine ⟨x, xStar, hxStar_ball, hx0, fun k ↦ ?_, hfStar, htend, fun k ↦ ?_,
    fun y hy hfy ↦ newtonKantorovich_uniqueness_ball f f' Set.univ (3 / 2 : ℝ) A₀ (1 / 3) 2 (1 / 12)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Set.subset_univ _)
      (Set.subset_univ _) hF hLip hA₀ hA₀_norm hstep₀ hxStar_ball hfStar hy hfy⟩
  · rcases hstep k with ⟨hxk_ball, ⟨e, he_eq, hxk1⟩⟩
    have he_app : ∀ v : ℝ, e v = (2 * x k) * v := fun v ↦ by
      have := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v) he_eq; simpa [f'] using this
    have hne : 2 * x k ≠ 0 := fun h0 ↦ one_ne_zero (e.injective (by simp [he_app, h0]))
    have hinv : e.symm (f (x k)) = (x k ^ 2 - 2) / (2 * x k) :=
      e.symm_apply_eq.mpr (by rw [he_app, mul_div_cancel₀ _ hne])
    exact ⟨hxk_ball, hne, by rw [hxk1, hinv]⟩
  · have h := hrate k
    rw [show (1 / 3 : ℝ) * 2 * (2 : ℝ) ^ k = 2 / 3 * 2 ^ k by ring,
      show 2 * ((1 / 3 : ℝ) * 2 * (1 / 12)) = 1 / 9 by norm_num] at h
    exact le_trans h (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (by positivity))

/-- Concrete witness for `secant_goldenRatio_superlinear_order` on $f(x) = x^2 - 2$. -/
theorem witness_secant_sq_sub_two :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 - 2; let x := secantIter f (3 / 2) (17 / 12)
    (∀ k : ℕ, 1 ≤ k → |x k - Real.sqrt 2| ≤ 1 * (1 / 4) ^ (Real.goldenRatio ^ (k - 1))) ∧
    Tendsto x atTop (𝓝 (Real.sqrt 2)) := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 - 2; let f' : ℝ → ℝ := fun t ↦ 2 * t; let f'' : ℝ → ℝ := fun _ ↦ 2
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_gt14 : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hf_all : ∀ z ∈ Metric.closedBall (Real.sqrt 2) (1 / 4 : ℝ),
      HasDerivAt f (f' z) z ∧ HasDerivAt f' (f'' z) z ∧ (1 : ℝ) ≤ |f' z| ∧ |f'' z| ≤ 2 :=
    fun z hz ↦ by
      have hz_low : 1 ≤ z := by
        linarith [(abs_le.mp (by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hz)).1]
      exact ⟨by simpa [f, f'] using (hasDerivAt_pow 2 z).sub_const (2 : ℝ),
        by simpa [f', f''] using (hasDerivAt_id z).const_mul (2 : ℝ),
        by rw [abs_of_pos (by linarith : 0 < f' z)]; change 1 ≤ 2 * z; linarith, by norm_num [f'']⟩
  have hK0 : (2 / (2 * 1 : ℝ)) * |(3 / 2 : ℝ) - Real.sqrt 2| ≤ 1 / 4 := by
    rw [abs_of_pos (by linarith)]; linarith
  have hK1 : (2 / (2 * 1 : ℝ)) * |(17 / 12 : ℝ) - Real.sqrt 2| ≤ 1 / 4 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩))]; linarith
  obtain ⟨_, _, _, hphi, htend⟩ := secant_goldenRatio_superlinear_order f f' f'' (Real.sqrt 2)
    (1 / 4) 1 2 (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by simp [f]) hf_all (3 / 2)
    (17 / 12) (fun h ↦ by norm_num at h)
    (by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith)
    (by rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith)
    (by norm_num) (by norm_num) hK0 hK1
  exact ⟨fun k hk ↦ by simpa [show (2 / (2 * (1 : ℝ)))⁻¹ = 1 by norm_num] using hphi k hk, htend⟩

/-- Concrete witness for `halley_cubic_local_convergence` on $f(x) = x^2 - 1$ at $x^* = 1$. -/
theorem witness_halley_sq_sub_one :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 - 1; let f' : ℝ → ℝ := fun t ↦ 2 * t; let f'' :=
      fun _ : ℝ ↦ (2 : ℝ)
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      (∀ x₀ q : ℝ, |x₀ - 1| ≤ r → 0 ≤ q → q < 1 → C * |x₀ - 1| ^ 2 ≤ q →
        (∀ k : ℕ, |halleyIter f f' f'' x₀ k - 1| ≤ |x₀ - 1| * q ^ ((3 ^ k - 1) / 2)) ∧
        Tendsto (halleyIter f f' f'' x₀) atTop (𝓝 1)) := by
  let f : ℝ → ℝ := fun t ↦ t ^ 2 - 1; let f' : ℝ → ℝ := fun t ↦ 2 * t
  let f'' : ℝ → ℝ := fun _ ↦ 2; let f''' : ℝ → ℝ := fun _ ↦ 0
  obtain ⟨r, C, hr_pos, _, hC_pos, _, hconv⟩ := halley_cubic_local_convergence f f' f'' f'''
    1 1 0 (by norm_num) (by norm_num) (by norm_num [f]) (by norm_num [f']) fun z _ ↦
    ⟨by simpa [f, f'] using (hasDerivAt_pow 2 z).sub_const (1 : ℝ),
      by simpa [f', f''] using (hasDerivAt_id z).const_mul (2 : ℝ),
      by simpa [f'', f'''] using hasDerivAt_const z (2 : ℝ), by simp [f''']⟩
  exact ⟨r, C, hr_pos, hC_pos, hconv⟩

end NumericalAnalysis.RootFinding
