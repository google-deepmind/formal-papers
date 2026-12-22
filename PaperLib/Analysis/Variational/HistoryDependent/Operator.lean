module

public import PaperLib.Probability.ParabolicSPDE.MildSolution
public import Mathlib.Analysis.InnerProductSpace.Defs

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# History-Dependent Operators, Banach–Bielecki Contraction, and Sofonea–Migórski Inversion

Theory of history-dependent (Volterra-memory) operators on the Banach space $C([0, T], X)$ of
continuous trajectories, closure calculus and Volterra integral operators, the Banach–Bielecki
fixed-point theorem with Grönwall perturbation stability, and the Sofonea–Migórski inversion
theorem for coercive-plus-history-dependent operators $A + \mathcal{S}$ on real Hilbert spaces.

## Main declarations

* `PaperLib.ContinuousMap.IsHistoryDependentWith`, `PaperLib.ContinuousMap.IsHistoryDependent`,
  `PaperLib.ContinuousMap.integral_projIcc_eq_setIntegral_Icc`,
  `PaperLib.ContinuousMap.IsHistoryDependentWith.apply_zero_eq`,
  `PaperLib.ContinuousMap.IsHistoryDependentWith.norm_sub_le`,
  `PaperLib.ContinuousMap.IsHistoryDependentWith.lipschitzWith`,
  `PaperLib.ContinuousMap.volterraOperator`,
  `PaperLib.ContinuousMap.isHistoryDependent_volterraOperator`,
  `PaperLib.ContinuousMap.not_isHistoryDependent_id`,
  `PaperLib.ContinuousMap.IsHistoryDependentWith.bieleckiNorm_sub_le`,
  `PaperLib.ContinuousMap.IsHistoryDependent.existsUnique_fixedPoint`,
  `PaperLib.ContinuousMap.fixedPoint`, `PaperLib.ContinuousMap.fixedPoint_spec`,
  `PaperLib.ContinuousMap.fixedPoint_eq`, `PaperLib.ContinuousMap.norm_fixedPoint_sub_le`,
  `PaperLib.ContinuousMap.coerciveLinearEquiv`,
  `PaperLib.ContinuousMap.norm_coerciveLinearEquiv_symm_apply_le`,
  `PaperLib.ContinuousMap.le_inner_coerciveLinearEquiv_symm_apply`,
  `PaperLib.ContinuousMap.exists_pos_coercive_coerciveLinearEquiv_symm`,
  `PaperLib.ContinuousMap.addPointwiseCLM`,
  `PaperLib.ContinuousMap.historyDependentResolvent`,
  `PaperLib.ContinuousMap.isHistoryDependent_historyDependentResolvent`,
  `PaperLib.ContinuousMap.bijective_addPointwiseCLM`,
  `PaperLib.ContinuousMap.addPointwiseHomeomorph`,
  `PaperLib.ContinuousMap.existsUnique_historyDependent_inverse_addPointwiseCLM`.

## References

* M. Sofonea and A. Matei, *History-dependent quasi-variational inequalities arising in contact
  mechanics*, European Journal of Applied Mathematics (2011), DOI `10.1017/s0956792511000192`.
* W. Han, S. Migórski, and M. Sofonea, *A Class of Variational-Hemivariational Inequalities with
  Applications to Frictional Contact Problems*, SIAM Journal on Mathematical Analysis (2014),
  DOI `10.1137/140963248`.
* K. Bartosz and M. Sofonea, *The Rothe Method for Variational-Hemivariational Inequalities with
  Applications to Contact Mechanics*, SIAM Journal on Mathematical Analysis (2016),
  DOI `10.1137/151005610`.
* H. Attouch, G. Buttazzo, and G. Michaille, *Variational Analysis in Sobolev and BV Spaces*,
  Society for Industrial and Applied Mathematics (2006), DOI `10.1137/1.9780898718782`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer (2010), DOI `10.1007/978-0-387-70914-7`.
* Piotr Bartman, Anna Ochal, Mircea Sofonea, *Duality Arguments in the Analysis of a
  Viscoelastic Contact Problem*, arXiv:2309.04356 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set Real Topology
open scoped NNReal InnerProductSpace

namespace PaperLib.ContinuousMap

/-! ### 1. History-Dependent Operators and Core Properties -/

section Defs
/-- An operator $S \colon C([0, T], X) \to C([0, T], X)$ is history-dependent with constant $L$ if
$\|S u(t) - S v(t)\| \le L \int_0^t \|u(s) - v(s)\|\,\mathrm{d}s$ on $[0, T]$. -/
def IsHistoryDependentWith {T : ℝ} (hT : 0 ≤ T) {X : Type*} [SeminormedAddCommGroup X]
    (L : ℝ) (S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) : Prop :=
  ∀ u v : C(Icc (0 : ℝ) T, X), ∀ t : Icc (0 : ℝ) T,
    ‖S u t - S v t‖ ≤ L * ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖

/-- An operator $S \colon C([0, T], X) \to C([0, T], X)$ is history-dependent if it satisfies
`PaperLib.ContinuousMap.IsHistoryDependentWith` for some constant $L > 0$. -/
def IsHistoryDependent {T : ℝ} (hT : 0 ≤ T) {X : Type*} [SeminormedAddCommGroup X]
    (S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) : Prop :=
  ∃ L : ℝ, 0 < L ∧ IsHistoryDependentWith hT L S

/-- Definitional unfolding of `PaperLib.ContinuousMap.IsHistoryDependentWith`. -/
theorem isHistoryDependentWith_def {T : ℝ} (hT : 0 ≤ T) {X : Type*} [SeminormedAddCommGroup X]
    (L : ℝ) (S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) :
    IsHistoryDependentWith hT L S = (∀ u v : C(Icc (0 : ℝ) T, X), ∀ t : Icc (0 : ℝ) T,
      ‖S u t - S v t‖ ≤
        L * ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖) := by rfl

@[grind =] theorem isHistoryDependentWith_iff {T : ℝ} (hT : 0 ≤ T) {X : Type*}
    [SeminormedAddCommGroup X] (L : ℝ) (S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) :
    IsHistoryDependentWith hT L S ↔ ∀ u v : C(Icc (0 : ℝ) T, X), ∀ t : Icc (0 : ℝ) T,
      ‖S u t - S v t‖ ≤
        L * ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ := by rfl

/-- Definitional unfolding of `PaperLib.ContinuousMap.IsHistoryDependent`. -/
theorem isHistoryDependent_def {T : ℝ} (hT : 0 ≤ T) {X : Type*} [SeminormedAddCommGroup X]
    (S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) :
    IsHistoryDependent hT S = (∃ L : ℝ, 0 < L ∧ IsHistoryDependentWith hT L S) := by rfl

@[grind =] theorem isHistoryDependent_iff {T : ℝ} (hT : 0 ≤ T) {X : Type*}
    [SeminormedAddCommGroup X] (S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) :
    IsHistoryDependent hT S ↔ ∃ L : ℝ, 0 < L ∧ IsHistoryDependentWith hT L S := by rfl
end Defs

section BasicProperties
variable {T : ℝ} {hT : 0 ≤ T} {X : Type*} [SeminormedAddCommGroup X]
  {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}

/-- Equivalence between $\int_0^t$ and the set integral over $[0, t]$ on $[0, T]$. -/
theorem integral_projIcc_eq_setIntegral_Icc (hT : 0 ≤ T)
    (u v : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) :
    (∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖) =
      ∫ s in Icc (0 : ℝ) (t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ := by
  rw [intervalIntegral.integral_of_le t.property.1, integral_Icc_eq_integral_Ioc]

/-- Characterization of `PaperLib.ContinuousMap.IsHistoryDependentWith` via set integrals over
$[0, t]$. -/
theorem isHistoryDependentWith_iff_setIntegral_Icc (hT : 0 ≤ T) (L : ℝ)
    (S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) :
    IsHistoryDependentWith hT L S ↔ ∀ u v : C(Icc (0 : ℝ) T, X), ∀ t : Icc (0 : ℝ) T,
      ‖S u t - S v t‖ ≤
        L * ∫ s in Icc (0 : ℝ) (t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ := by
  simp_rw [isHistoryDependentWith_iff, integral_projIcc_eq_setIntegral_Icc]

private theorem integral_norm_projIcc_sub_nonneg (hT : 0 ≤ T)
    (u v : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) :
    0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ :=
  intervalIntegral.integral_nonneg t.property.1 fun _ _ ↦ norm_nonneg _

private theorem intervalIntegrable_norm_projIcc_sub (hT : 0 ≤ T)
    (u v : C(Icc (0 : ℝ) T, X)) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖) volume a b :=
  (by fun_prop : Continuous fun s : ℝ ↦
    ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖).intervalIntegrable a b

/-- Monotonicity of `PaperLib.ContinuousMap.IsHistoryDependentWith` in the constant $L$. -/
theorem IsHistoryDependentWith.mono {L L' : ℝ} (hS : IsHistoryDependentWith hT L S) (hL : L ≤ L') :
    IsHistoryDependentWith hT L' S := fun u v t ↦
  (hS u v t).trans (mul_le_mul_of_nonneg_right hL (integral_norm_projIcc_sub_nonneg hT u v t))

/-- Any operator satisfying `PaperLib.ContinuousMap.IsHistoryDependentWith` is
history-dependent. -/
theorem IsHistoryDependentWith.isHistoryDependent {L : ℝ} (hS : IsHistoryDependentWith hT L S) :
    IsHistoryDependent hT S := ⟨max L 1, by positivity, hS.mono (le_max_left L 1)⟩

/-- Global $L T$-Lipschitz seminorm bound on $C([0, T], X)$ when $L \ge 0$. -/
theorem IsHistoryDependentWith.norm_sub_le {L : ℝ} (hL : 0 ≤ L)
    (hS : IsHistoryDependentWith hT L S) (u v : C(Icc (0 : ℝ) T, X)) :
    ‖S u - S v‖ ≤ (L * T) * ‖u - v‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have hle : ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ ≤
      (t : ℝ) * ‖u - v‖ :=
    (intervalIntegral.integral_mono_on t.property.1 (intervalIntegrable_norm_projIcc_sub hT u v 0 t)
      intervalIntegrable_const fun s _ ↦ (u - v).norm_coe_le_norm (projIcc 0 T hT s)).trans_eq
      (by simp)
  calc ‖(S u - S v) t‖ ≤ L * ((t : ℝ) * ‖u - v‖) :=
        (hS u v t).trans (mul_le_mul_of_nonneg_left hle hL)
    _ ≤ (L * T) * ‖u - v‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.property.2 hL) (norm_nonneg _)

/-- Global $L T$-Lipschitz continuity on $C([0, T], X)$ when $L \ge 0$. -/
theorem IsHistoryDependentWith.lipschitzWith {L : ℝ} (hL : 0 ≤ L)
    (hS : IsHistoryDependentWith hT L S) : LipschitzWith (Real.toNNReal (L * T)) S :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [Real.coe_toNNReal (L * T) (mul_nonneg hL hT), dist_eq_norm, dist_eq_norm]
    exact hS.norm_sub_le hL u v

/-- Every history-dependent operator on $C([0, T], X)$ is globally Lipschitz continuous. -/
theorem IsHistoryDependent.exists_lipschitzWith (hS : IsHistoryDependent hT S) :
    ∃ K : ℝ≥0, LipschitzWith K S :=
  let ⟨L, hL, hSL⟩ := hS; ⟨Real.toNNReal (L * T), hSL.lipschitzWith hL.le⟩

/-- Every history-dependent operator on $C([0, T], X)$ is continuous. -/
theorem IsHistoryDependent.continuous (hS : IsHistoryDependent hT S) : Continuous S :=
  let ⟨_, hK⟩ := hS.exists_lipschitzWith; hK.continuous
end BasicProperties

section InitialValue
variable {T : ℝ} {hT : 0 ≤ T} {X : Type*} [NormedAddCommGroup X]
  {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
/-- Initial-value invariance: $S u(0) = S v(0)$ whenever $S$ is history-dependent with $L$. -/
theorem IsHistoryDependentWith.apply_zero_eq {L : ℝ} (hS : IsHistoryDependentWith hT L S)
    (u v : C(Icc (0 : ℝ) T, X)) : S u ⟨0, le_rfl, hT⟩ = S v ⟨0, le_rfl, hT⟩ := by
  have h0 := hS u v ⟨0, le_rfl, hT⟩
  simp only [intervalIntegral.integral_same, mul_zero] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- Initial-value invariance for any history-dependent operator: $S u(0) = S v(0)$. -/
theorem IsHistoryDependent.apply_zero_eq (hS : IsHistoryDependent hT S)
    (u v : C(Icc (0 : ℝ) T, X)) : S u ⟨0, le_rfl, hT⟩ = S v ⟨0, le_rfl, hT⟩ :=
  let ⟨_, _, hSL⟩ := hS; hSL.apply_zero_eq u v
end InitialValue

/-! ### 2. Algebraic, Lipschitz, and Volterra Calculus -/

section Calculus
variable {T : ℝ} {hT : 0 ≤ T} {X : Type*} [SeminormedAddCommGroup X]
  {S S₁ S₂ : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
/-- Any constant operator on $C([0, T], X)$ is history-dependent with constant $L \ge 0$. -/
theorem isHistoryDependentWith_const (hT : 0 ≤ T) {L : ℝ} (hL : 0 ≤ L) (c : C(Icc (0 : ℝ) T, X)) :
    IsHistoryDependentWith hT L (fun _ : C(Icc (0 : ℝ) T, X) ↦ c) := fun u v t ↦ by
  simp only [sub_self, norm_zero]; exact mul_nonneg hL (integral_norm_projIcc_sub_nonneg hT u v t)

/-- Any constant operator on $C([0, T], X)$ is history-dependent. -/
theorem isHistoryDependent_const (hT : 0 ≤ T) (c : C(Icc (0 : ℝ) T, X)) :
    IsHistoryDependent hT (fun _ : C(Icc (0 : ℝ) T, X) ↦ c) :=
  (isHistoryDependentWith_const hT zero_le_one c).isHistoryDependent

/-- The zero operator on $C([0, T], X)$ is history-dependent with constant $L \ge 0$. -/
theorem isHistoryDependentWith_zero (hT : 0 ≤ T) {L : ℝ} (hL : 0 ≤ L) :
    IsHistoryDependentWith hT L (0 : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) :=
  isHistoryDependentWith_const hT hL 0

/-- The zero operator on $C([0, T], X)$ is history-dependent. -/
theorem isHistoryDependent_zero (hT : 0 ≤ T) :
    IsHistoryDependent hT (0 : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) :=
  (isHistoryDependentWith_zero hT zero_le_one).isHistoryDependent

/-- Closure of `PaperLib.ContinuousMap.IsHistoryDependentWith` under operator addition. -/
theorem IsHistoryDependentWith.add {L₁ L₂ : ℝ} (hS₁ : IsHistoryDependentWith hT L₁ S₁)
    (hS₂ : IsHistoryDependentWith hT L₂ S₂) : IsHistoryDependentWith hT (L₁ + L₂) (S₁ + S₂) :=
  fun u v t ↦ by
    calc ‖(S₁ + S₂) u t - (S₁ + S₂) v t‖ = ‖(S₁ u t - S₁ v t) + (S₂ u t - S₂ v t)‖ := by
          change ‖(S₁ u t + S₂ u t) - (S₁ v t + S₂ v t)‖ = _; congr 1; abel
      _ ≤ (L₁ + L₂) * ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ := by
          simpa [add_mul] using (norm_add_le _ _).trans (add_le_add (hS₁ u v t) (hS₂ u v t))

/-- Closure of `PaperLib.ContinuousMap.IsHistoryDependent` under operator addition. -/
theorem IsHistoryDependent.add (hS₁ : IsHistoryDependent hT S₁) (hS₂ : IsHistoryDependent hT S₂) :
    IsHistoryDependent hT (S₁ + S₂) :=
  let ⟨_, _, h₁⟩ := hS₁; let ⟨_, _, h₂⟩ := hS₂; (h₁.add h₂).isHistoryDependent

/-- Closure of `PaperLib.ContinuousMap.IsHistoryDependentWith` under operator negation. -/
theorem IsHistoryDependentWith.neg {L : ℝ} (hS : IsHistoryDependentWith hT L S) :
    IsHistoryDependentWith hT L (-S) := fun u v t ↦ by
  have hnorm : ‖(-S) u t - (-S) v t‖ = ‖S u t - S v t‖ := by
    change ‖-S u t - -S v t‖ = ‖S u t - S v t‖; rw [← norm_neg (S u t - S v t)]; congr 1; abel
  rw [hnorm]; exact hS u v t

/-- Closure of `PaperLib.ContinuousMap.IsHistoryDependent` under operator negation. -/
theorem IsHistoryDependent.neg (hS : IsHistoryDependent hT S) : IsHistoryDependent hT (-S) :=
  let ⟨L, hL, hSL⟩ := hS; ⟨L, hL, hSL.neg⟩

/-- Closure of `PaperLib.ContinuousMap.IsHistoryDependentWith` under operator subtraction. -/
theorem IsHistoryDependentWith.sub {L₁ L₂ : ℝ} (hS₁ : IsHistoryDependentWith hT L₁ S₁)
    (hS₂ : IsHistoryDependentWith hT L₂ S₂) : IsHistoryDependentWith hT (L₁ + L₂) (S₁ - S₂) :=
  sub_eq_add_neg S₁ S₂ ▸ hS₁.add hS₂.neg

/-- Closure of `PaperLib.ContinuousMap.IsHistoryDependent` under operator subtraction. -/
theorem IsHistoryDependent.sub (hS₁ : IsHistoryDependent hT S₁) (hS₂ : IsHistoryDependent hT S₂) :
    IsHistoryDependent hT (S₁ - S₂) := sub_eq_add_neg S₁ S₂ ▸ hS₁.add hS₂.neg

/-- Closure of `PaperLib.ContinuousMap.IsHistoryDependentWith` under real scalar multiplication. -/
theorem IsHistoryDependentWith.smul [NormedSpace ℝ X] {L : ℝ} (c : ℝ)
    (hS : IsHistoryDependentWith hT L S) : IsHistoryDependentWith hT (|c| * L) (c • S) :=
  fun u v t ↦ by
    calc ‖(c • S) u t - (c • S) v t‖ = |c| * ‖S u t - S v t‖ := by
          change ‖c • S u t - c • S v t‖ = _; rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      _ ≤ (|c| * L) * ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hS u v t) (abs_nonneg c)

/-- Closure of `PaperLib.ContinuousMap.IsHistoryDependent` under real scalar multiplication. -/
theorem IsHistoryDependent.smul [NormedSpace ℝ X] (c : ℝ) (hS : IsHistoryDependent hT S) :
    IsHistoryDependent hT (c • S) := let ⟨_, _, hSL⟩ := hS; (hSL.smul c).isHistoryDependent

/-- Pointwise post-composition with a `K`-Lipschitz map $F \colon X \to X$ has constant $K L$. -/
theorem IsHistoryDependentWith.postcomp_lipschitzWith {K : ℝ≥0} {F : X → X}
    (hF : LipschitzWith K F) {L : ℝ} (hS : IsHistoryDependentWith hT L S) :
    IsHistoryDependentWith hT ((K : ℝ) * L)
      (fun u ↦ (ContinuousMap.mk F hF.continuous).comp (S u)) := fun u v t ↦ by
  calc ‖F (S u t) - F (S v t)‖ ≤ (K : ℝ) * ‖S u t - S v t‖ := hF.norm_sub_le (S u t) (S v t)
    _ ≤ ((K : ℝ) * L) *
          ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hS u v t) K.val_nonneg

/-- Post-composition with a Lipschitz map $F \colon X \to X$ preserves history-dependence. -/
theorem IsHistoryDependent.postcomp_lipschitzWith {K : ℝ≥0} {F : X → X} (hF : LipschitzWith K F)
    (hS : IsHistoryDependent hT S) :
    IsHistoryDependent hT (fun u ↦ (ContinuousMap.mk F hF.continuous).comp (S u)) :=
  let ⟨_, _, hSL⟩ := hS; (hSL.postcomp_lipschitzWith hF).isHistoryDependent

/-- Pointwise post-composition with $B \in \mathcal{L}(X)$ has constant $\|B\| L$. -/
theorem IsHistoryDependentWith.postcomp_clm [NormedSpace ℝ X] (B : X →L[ℝ] X) {L : ℝ}
    (hS : IsHistoryDependentWith hT L S) :
    IsHistoryDependentWith hT (‖B‖ * L) (fun u ↦ (ContinuousMap.mk B B.continuous).comp (S u)) := by
  simpa only [coe_nnNorm] using hS.postcomp_lipschitzWith B.lipschitzWith

/-- Pointwise post-composition with $B \in \mathcal{L}(X)$ preserves history-dependence. -/
theorem IsHistoryDependent.postcomp_clm [NormedSpace ℝ X] (B : X →L[ℝ] X)
    (hS : IsHistoryDependent hT S) :
    IsHistoryDependent hT (fun u ↦ (ContinuousMap.mk B B.continuous).comp (S u)) :=
  hS.postcomp_lipschitzWith B.lipschitzWith

/-- Pre-composition ($L \ge 0$) with a `K`-Lipschitz map $G \colon X \to X$ has constant $L K$. -/
theorem IsHistoryDependentWith.precomp_lipschitzWith {K : ℝ≥0} {G : X → X}
    (hG : LipschitzWith K G) {L : ℝ} (hL : 0 ≤ L) (hS : IsHistoryDependentWith hT L S) :
    IsHistoryDependentWith hT (L * (K : ℝ))
      (fun u ↦ S ((ContinuousMap.mk G hG.continuous).comp u)) := fun u v t ↦ by
  let G' : C(X, X) := ContinuousMap.mk G hG.continuous
  have hle : ∫ s in (0 : ℝ)..(t : ℝ),
      ‖(G'.comp u) (projIcc 0 T hT s) - (G'.comp v) (projIcc 0 T hT s)‖ ≤
        (K : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on t.property.1
      (intervalIntegrable_norm_projIcc_sub hT (G'.comp u) (G'.comp v) 0 t)
      ((intervalIntegrable_norm_projIcc_sub hT u v 0 t).const_mul _) fun s _ ↦
        hG.norm_sub_le (u (projIcc 0 T hT s)) (v (projIcc 0 T hT s))
  calc ‖S (G'.comp u) t - S (G'.comp v) t‖
    _ ≤ L * ((K : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖) :=
        (hS (G'.comp u) (G'.comp v) t).trans (mul_le_mul_of_nonneg_left hle hL)
    _ = (L * (K : ℝ)) * ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ :=
        (mul_assoc _ _ _).symm

/-- Pre-composition with a Lipschitz map $G \colon X \to X$ preserves history-dependence. -/
theorem IsHistoryDependent.precomp_lipschitzWith {K : ℝ≥0} {G : X → X} (hG : LipschitzWith K G)
    (hS : IsHistoryDependent hT S) :
    IsHistoryDependent hT (fun u ↦ S ((ContinuousMap.mk G hG.continuous).comp u)) :=
  let ⟨_, hL, hSL⟩ := hS; (hSL.precomp_lipschitzWith hG hL.le).isHistoryDependent

/-- Pointwise pre-composition with $B \in \mathcal{L}(X)$ ($L \ge 0$) has constant $L \|B\|$. -/
theorem IsHistoryDependentWith.precomp_clm [NormedSpace ℝ X] (B : X →L[ℝ] X) {L : ℝ} (hL : 0 ≤ L)
    (hS : IsHistoryDependentWith hT L S) :
    IsHistoryDependentWith hT (L * ‖B‖) (fun u ↦ S ((ContinuousMap.mk B B.continuous).comp u)) := by
  simpa only [coe_nnNorm] using hS.precomp_lipschitzWith B.lipschitzWith hL

/-- Pointwise pre-composition with $B \in \mathcal{L}(X)$ preserves history-dependence. -/
theorem IsHistoryDependent.precomp_clm [NormedSpace ℝ X] (B : X →L[ℝ] X)
    (hS : IsHistoryDependent hT S) :
    IsHistoryDependent hT (fun u ↦ S ((ContinuousMap.mk B B.continuous).comp u)) :=
  hS.precomp_lipschitzWith B.lipschitzWith
end Calculus

section VolterraOp
variable {T : ℝ} (hT : 0 ≤ T) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (K : Icc (0 : ℝ) T → ℝ → X → X)
  (hK : Continuous fun p : Icc (0 : ℝ) T × ℝ × X ↦ K p.1 p.2.1 p.2.2)

/-- Volterra integral operator $u \mapsto (t \mapsto \int_0^t K(t, s, u(s))\,\mathrm{d}s)$. -/
noncomputable def volterraOperator (u : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, X) where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ), K t s (u (projIcc 0 T hT s))
  continuous_toFun := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_
      continuous_subtypeVal
    exact hK.comp (by fun_prop : Continuous fun q : Icc (0 : ℝ) T × ℝ ↦
      (q.1, q.2, u (projIcc 0 T hT q.2)))

/-- Function-coercion characterization of `PaperLib.ContinuousMap.volterraOperator`. -/
theorem coe_volterraOperator (u : C(Icc (0 : ℝ) T, X)) :
    ⇑(volterraOperator hT K hK u) =
      fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ), K t s (u (projIcc 0 T hT s)) := by rfl

@[simp, grind =] theorem volterraOperator_apply (u : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) :
    volterraOperator hT K hK u t = ∫ s in (0 : ℝ)..(t : ℝ), K t s (u (projIcc 0 T hT s)) := by rfl

/-- A continuous Volterra kernel $K(t, s, \cdot)$ that is $L$-Lipschitz on $s \in [0, t]$ defines a
history-dependent operator with constant $L$. -/
theorem isHistoryDependentWith_volterraOperator {L : ℝ≥0}
    (hLip : ∀ t : Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) (t : ℝ), LipschitzWith L (K t s)) :
    IsHistoryDependentWith hT (L : ℝ) (volterraOperator hT K hK) := fun u v t ↦ by
  have hint (w : C(Icc (0 : ℝ) T, X)) :
      IntervalIntegrable (fun s : ℝ ↦ K t s (w (projIcc 0 T hT s))) volume 0 (t : ℝ) :=
    (hK.comp (by fun_prop : Continuous fun s : ℝ ↦ (t, s, w (projIcc 0 T hT s)))).intervalIntegrable
      _ _
  rw [volterraOperator_apply, volterraOperator_apply,
    ← intervalIntegral.integral_sub (hint u) (hint v)]
  calc ‖∫ s in (0 : ℝ)..(t : ℝ), (K t s (u (projIcc 0 T hT s)) - K t s (v (projIcc 0 T hT s)))‖
    _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖K t s (u (projIcc 0 T hT s)) - K t s (v (projIcc 0 T hT s))‖ :=
        intervalIntegral.norm_integral_le_integral_norm t.property.1
    _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), (L : ℝ) * ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ :=
        intervalIntegral.integral_mono_on t.property.1 ((hint u).sub (hint v)).norm
          ((intervalIntegrable_norm_projIcc_sub hT u v 0 t).const_mul _) fun s hs ↦
            (hLip t s hs).norm_sub_le _ _
    _ = (L : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ :=
        intervalIntegral.integral_const_mul _ _

/-- Every Volterra integral operator with continuous state-Lipschitz kernel is history-dependent. -/
theorem isHistoryDependent_volterraOperator {L : ℝ≥0}
    (hLip : ∀ t : Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) (t : ℝ), LipschitzWith L (K t s)) :
    IsHistoryDependent hT (volterraOperator hT K hK) :=
  (isHistoryDependentWith_volterraOperator hT K hK hLip).isHistoryDependent
end VolterraOp

/-- On any nontrivial normed group $X$, the identity on $C([0, T], X)$ is not history-dependent. -/
theorem not_isHistoryDependent_id {T : ℝ} (hT : 0 ≤ T) (X : Type*) [NormedAddCommGroup X]
    [Nontrivial X] : ¬ IsHistoryDependent hT (id : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) := by
  intro hid; obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact hx (by simpa using hid.apply_zero_eq (ContinuousMap.const _ x) 0)

/-! ### 3. Banach–Bielecki Fixed-Point Theorem and Grönwall Stability -/

section GronwallFixedPoint

variable {T : ℝ} {hT : 0 ≤ T} {X : Type*} [SeminormedAddCommGroup X]
  {S₁ S₂ : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)} {u₁ u₂ : C(Icc (0 : ℝ) T, X)}

/-- Pointwise Grönwall bound between fixed points $S_1 u_1 = u_1$ and $S_2 u_2 = u_2$. -/
theorem IsHistoryDependentWith.norm_sub_apply_le_of_fixedPoint {L : ℝ} (hL : 0 ≤ L)
    (hS₁ : IsHistoryDependentWith hT L S₁) (hu₁ : S₁ u₁ = u₁) (hu₂ : S₂ u₂ = u₂)
    (t : Icc (0 : ℝ) T) : ‖u₁ t - u₂ t‖ ≤ exp (L * (t : ℝ)) * ‖S₁ u₂ - S₂ u₂‖ := by
  let φ : ℝ → ℝ := fun s ↦ ‖u₁ (projIcc 0 T hT s) - u₂ (projIcc 0 T hT s)‖
  have hφ : ContinuousOn φ (Icc 0 T) := (by fun_prop : Continuous φ).continuousOn
  have hstep : ∀ s ∈ Icc (0 : ℝ) T, φ s ≤ ‖S₁ u₂ - S₂ u₂‖ + L * ∫ τ in (0 : ℝ)..s, φ τ := by
    intro s hs
    let s' : Icc (0 : ℝ) T := ⟨s, hs⟩
    change ‖u₁ (projIcc 0 T hT s) - u₂ (projIcc 0 T hT s)‖ ≤ _; rw [projIcc_of_mem hT hs]
    calc ‖u₁ s' - u₂ s'‖ = ‖S₁ u₁ s' - S₂ u₂ s'‖ := by rw [hu₁, hu₂]
      _ = ‖(S₁ u₂ s' - S₂ u₂ s') + (S₁ u₁ s' - S₁ u₂ s')‖ := by congr 1; abel
      _ ≤ ‖S₁ u₂ - S₂ u₂‖ + L * ∫ τ in (0 : ℝ)..s, φ τ := (norm_add_le _ _).trans
          (add_le_add ((S₁ u₂ - S₂ u₂).norm_coe_le_norm s') (hS₁ u₁ u₂ s'))
  simpa [φ, projIcc_val hT t, sub_zero, mul_comm] using
    TauCeti.le_mul_exp_of_le_add_mul_integral hφ.integrableOn_Icc hL
      (ae_restrict_of_forall_mem measurableSet_Icc hstep) t.property (hstep (t : ℝ) t.property)

/-- Supremum-norm Grönwall bound between fixed points $S_1 u_1 = u_1$ and $S_2 u_2 = u_2$. -/
theorem IsHistoryDependentWith.norm_sub_le_of_fixedPoint {L : ℝ} (hL : 0 ≤ L)
    (hS₁ : IsHistoryDependentWith hT L S₁) (hu₁ : S₁ u₁ = u₁) (hu₂ : S₂ u₂ = u₂) :
    ‖u₁ - u₂‖ ≤ exp (L * T) * ‖S₁ u₂ - S₂ u₂‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦
    (hS₁.norm_sub_apply_le_of_fixedPoint hL hu₁ hu₂ t).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hL))
        (norm_nonneg _))

end GronwallFixedPoint

section BanachBielecki

variable {T : ℝ} {hT : 0 ≤ T} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S S₁ S₂ : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}

/-- In Bielecki's norm with $\beta > L > 0$, any operator history-dependent with constant $L$ is a
contraction with factor $L / \beta < 1$. -/
theorem IsHistoryDependentWith.bieleckiNorm_sub_le {L β : ℝ} (hL : 0 < L) (hβ : L < β)
    (hS : IsHistoryDependentWith hT L S) (u v : C(Icc (0 : ℝ) T, X)) :
    ProbabilityTheory.bieleckiNorm β T (S u - S v) ≤
      (L / β) * ProbabilityTheory.bieleckiNorm β T (u - v) := by
  have hβ0 : 0 < β := hL.trans hβ
  set B := ProbabilityTheory.bieleckiNorm β T (u - v)
  have hB : 0 ≤ B := ProbabilityTheory.bieleckiNorm_nonneg β T (u - v)
  refine (ProbabilityTheory.bieleckiNorm_le_iff (by positivity) (S u - S v)).mpr fun t ↦ ?_
  have hint₂ : IntervalIntegrable (fun s : ℝ ↦ exp (β * s) * B) volume 0 (t : ℝ) :=
    (by fun_prop : Continuous fun s : ℝ ↦ exp (β * s) * B).intervalIntegrable _ _
  have hint_le : ∫ s in (0 : ℝ)..(t : ℝ),
      ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖ ≤ (exp (β * (t : ℝ)) / β) * B := by
    calc ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - v (projIcc 0 T hT s)‖
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), exp (β * s) * B := by
          refine intervalIntegral.integral_mono_on t.property.1
            (intervalIntegrable_norm_projIcc_sub hT u v 0 t) hint₂ fun s hs ↦ ?_
          have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.property.2⟩
          rw [projIcc_of_mem hT hsT]
          exact ProbabilityTheory.norm_apply_le_exp_mul_bieleckiNorm β T (u - v) ⟨s, hsT⟩
      _ = ((exp (β * (t : ℝ)) - 1) / β) * B := by
          rw [intervalIntegral.integral_mul_const,
            intervalIntegral.integral_comp_mul_left (fun s ↦ exp s) hβ0.ne', integral_exp,
            mul_zero, exp_zero, smul_eq_mul, inv_mul_eq_div]
      _ ≤ (exp (β * (t : ℝ)) / β) * B := by gcongr; linarith
  calc exp (-β * (t : ℝ)) * ‖(S u - S v) t‖
    _ ≤ exp (-β * (t : ℝ)) * (L * ((exp (β * (t : ℝ)) / β) * B)) := by
        gcongr; exact (hS u v t).trans (mul_le_mul_of_nonneg_left hint_le hL.le)
    _ = (L / β) * (exp (-β * (t : ℝ)) * exp (β * (t : ℝ))) * B := by ring
    _ = (L / β) * B := by
        rw [← exp_add, show -β * (t : ℝ) + β * (t : ℝ) = 0 by ring, exp_zero, mul_one]

/-- **Banach–Bielecki Fixed-Point Theorem**: on a complete normed space $X$, every
history-dependent operator $S \colon C([0, T], X) \to C([0, T], X)$ admits a unique fixed point. -/
theorem IsHistoryDependent.existsUnique_fixedPoint [CompleteSpace X]
    (hS : IsHistoryDependent hT S) : ∃! u : C(Icc (0 : ℝ) T, X), S u = u := by
  rcases hS with ⟨L, hL, hSL⟩
  let β : ℝ := L + 1; have hβ : L < β := lt_add_one L; have hβ0 : 0 < β := by linarith
  let W := ProbabilityTheory.bieleckiRescale X β T
  let Sβ : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X) := fun w ↦ W (S (W.symm w))
  have hContract : ContractingWith ⟨L / β, by positivity⟩ Sβ :=
    ⟨(div_lt_one hβ0).mpr hβ, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have h₁ : ‖Sβ w₁ - Sβ w₂‖ =
          ProbabilityTheory.bieleckiNorm β T (S (W.symm w₁) - S (W.symm w₂)) := by
        rw [ProbabilityTheory.bieleckiNorm_def, map_sub]
      have h₂ : ProbabilityTheory.bieleckiNorm β T (W.symm w₁ - W.symm w₂) = ‖w₁ - w₂‖ := by
        rw [← map_sub, ProbabilityTheory.bieleckiNorm_symm]
      rw [h₁, ← h₂]; exact hSL.bieleckiNorm_sub_le hL hβ (W.symm w₁) (W.symm w₂)⟩
  let _ : Nonempty C(Icc (0 : ℝ) T, X) := ⟨0⟩
  let wStar := hContract.fixedPoint Sβ
  refine ⟨W.symm wStar, ?_, fun u hu ↦ ?_⟩
  · have hw : Sβ wStar = wStar := hContract.fixedPoint_isFixedPt
    exact W.injective (by simpa [Sβ] using hw)
  · have hu' : Sβ (W u) = W u := by dsimp only [Sβ]; rw [W.symm_apply_apply, hu]
    have hw_eq : W u = wStar := hContract.fixedPoint_unique hu'
    exact (W.symm_apply_apply u).symm.trans (congrArg W.symm hw_eq)

/-- The unique fixed point in $C([0, T], X)$ of a history-dependent operator $S$. -/
noncomputable def fixedPoint [CompleteSpace X] (hS : IsHistoryDependent hT S) :
    C(Icc (0 : ℝ) T, X) := hS.existsUnique_fixedPoint.choose

/-- Definitional unfolding of `PaperLib.ContinuousMap.fixedPoint`. -/
theorem fixedPoint_def [CompleteSpace X] (hS : IsHistoryDependent hT S) :
    fixedPoint hS = hS.existsUnique_fixedPoint.choose := by rfl

/-- The trajectory `PaperLib.ContinuousMap.fixedPoint hS` is a fixed point of $S$. -/
theorem fixedPoint_spec [CompleteSpace X] (hS : IsHistoryDependent hT S) :
    S (fixedPoint hS) = fixedPoint hS := hS.existsUnique_fixedPoint.choose_spec.1

/-- Uniqueness characterization: if $S u = u$, then `fixedPoint hS = u`. -/
theorem fixedPoint_eq [CompleteSpace X] (hS : IsHistoryDependent hT S)
    {u : C(Icc (0 : ℝ) T, X)} (hu : S u = u) : fixedPoint hS = u :=
  (hS.existsUnique_fixedPoint.choose_spec.2 u hu).symm

/-- Grönwall stability of `PaperLib.ContinuousMap.fixedPoint` under operator perturbations. -/
theorem norm_fixedPoint_sub_le [CompleteSpace X] {L : ℝ} (hL : 0 ≤ L)
    (hS₁_L : IsHistoryDependentWith hT L S₁) (hS₁ : IsHistoryDependent hT S₁)
    (hS₂ : IsHistoryDependent hT S₂) :
    ‖fixedPoint hS₁ - fixedPoint hS₂‖ ≤
      exp (L * T) * ‖S₁ (fixedPoint hS₂) - S₂ (fixedPoint hS₂)‖ :=
  hS₁_L.norm_sub_le_of_fixedPoint hL (fixedPoint_spec hS₁) (fixedPoint_spec hS₂)

end BanachBielecki

/-! ### 4. Sofonea–Migórski Operator Inversion Theorem -/

section CoerciveLinearEquiv
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {A : X →L[ℝ] X} (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ)

/-- Lax–Milgram continuous linear equivalence $X \simeq_L X$ induced by coercive
$A \in \mathcal{L}(X)$ ($\langle A u, u \rangle \ge m \|u\|^2$, $m > 0$). -/
noncomputable def coerciveLinearEquiv : X ≃L[ℝ] X :=
  have hB : IsCoercive ((innerSL ℝ).comp A) := by
    rcases hm with ⟨m, hm_pos, hA⟩
    exact ⟨m, hm_pos, fun u ↦ by simpa [sq, mul_assoc] using hA u⟩
  have heq : (hB.continuousLinearEquivOfBilin : X →L[ℝ] X) = A := by
    ext u; exact (hB.unique_continuousLinearEquivOfBilin fun _ ↦ rfl).symm
  have hbij : Function.Bijective A := heq ▸ hB.continuousLinearEquivOfBilin.bijective
  ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

@[simp] theorem toContinuousLinearMap_coerciveLinearEquiv :
    (coerciveLinearEquiv hm : X →L[ℝ] X) = A := by rfl

@[simp, grind =] theorem coerciveLinearEquiv_apply (u : X) : coerciveLinearEquiv hm u = A u := by
  rfl

@[simp, grind =] theorem apply_coerciveLinearEquiv_symm (y : X) :
    A ((coerciveLinearEquiv hm).symm y) = y := (coerciveLinearEquiv hm).apply_symm_apply y

@[simp, grind =] theorem coerciveLinearEquiv_symm_apply_apply (u : X) :
    (coerciveLinearEquiv hm).symm (A u) = u := (coerciveLinearEquiv hm).symm_apply_apply u

/-- Inverse Lipschitz bound $\|A^{-1} y\| \le m^{-1} \|y\|$ for coercivity constant $m > 0$. -/
theorem norm_coerciveLinearEquiv_symm_apply_le {m : ℝ} (hm_pos : 0 < m)
    (hA : ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (y : X) :
    ‖(coerciveLinearEquiv hm).symm y‖ ≤ m⁻¹ * ‖y‖ := by
  set u := (coerciveLinearEquiv hm).symm y
  by_cases hu : ‖u‖ = 0
  · rw [hu]; positivity
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have h1 : m * ‖u‖ * ‖u‖ ≤ ‖y‖ * ‖u‖ := by
      calc m * ‖u‖ * ‖u‖ = m * ‖u‖ ^ 2 := by ring
        _ ≤ ⟪A u, u⟫_ℝ := hA u
        _ = ⟪y, u⟫_ℝ := by rw [apply_coerciveLinearEquiv_symm]
        _ ≤ ‖y‖ * ‖u‖ := real_inner_le_norm y u
    exact (le_inv_mul_iff₀ hm_pos).mpr (le_of_mul_le_mul_right h1 hu_pos)

/-- Operator norm bound $\|A^{-1}\| \le m^{-1}$ for coercivity constant $m > 0$. -/
theorem norm_coerciveLinearEquiv_symm_le {m : ℝ} (hm_pos : 0 < m)
    (hA : ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) :
    ‖(coerciveLinearEquiv hm).symm.toContinuousLinearMap‖ ≤ m⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm_pos.le)
    (norm_coerciveLinearEquiv_symm_apply_le hm hm_pos hA)

/-- Quantitative coercivity of $A^{-1}$:
$\langle A^{-1} y, y \rangle \ge (m / \max(\|A\|, m)^2) \|y\|^2$. -/
theorem le_inner_coerciveLinearEquiv_symm_apply {m : ℝ} (hm_pos : 0 < m)
    (hA : ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (y : X) :
    (m / max ‖A‖ m ^ 2) * ‖y‖ ^ 2 ≤ ⟪(coerciveLinearEquiv hm).symm y, y⟫_ℝ := by
  set u := (coerciveLinearEquiv hm).symm y; set M := max ‖A‖ m
  have hM : 0 < M := lt_of_lt_of_le hm_pos (le_max_right _ _)
  have hy : ‖y‖ ≤ M * ‖u‖ := by
    calc ‖y‖ = ‖A u‖ := by rw [apply_coerciveLinearEquiv_symm]
      _ ≤ M * ‖u‖ := (A.le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
  have hsq : ‖y‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg y) hy 2
  calc (m / M ^ 2) * ‖y‖ ^ 2 ≤ (m / M ^ 2) * (M ^ 2 * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = m * ‖u‖ ^ 2 := by field_simp
    _ ≤ ⟪A u, u⟫_ℝ := hA u
    _ = ⟪u, y⟫_ℝ := by rw [real_inner_comm, apply_coerciveLinearEquiv_symm]

/-- The continuous linear inverse $A^{-1}$ of a coercive operator $A \in \mathcal{L}(X)$ is
coercive. -/
theorem exists_pos_coercive_coerciveLinearEquiv_symm :
    ∃ m' : ℝ, 0 < m' ∧ ∀ y : X, m' * ‖y‖ ^ 2 ≤ ⟪(coerciveLinearEquiv hm).symm y, y⟫_ℝ := by
  rcases hm with ⟨m, hm_pos, hA⟩
  exact ⟨m / max ‖A‖ m ^ 2, by positivity,
    le_inner_coerciveLinearEquiv_symm_apply ⟨m, hm_pos, hA⟩ hm_pos hA⟩
end CoerciveLinearEquiv

section SofoneaMigorski
/-- Pointwise sum $A + S \colon C([0, T], X) \to C([0, T], X)$ sending $u$ to
$t \mapsto A(u(t)) + S u(t)$. -/
def addPointwiseCLM (T : ℝ) {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] X) (S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X))
    (u : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, X) :=
  (ContinuousMap.mk A A.continuous).comp u + S u

/-- Definitional unfolding of `PaperLib.ContinuousMap.addPointwiseCLM`. -/
theorem addPointwiseCLM_def (T : ℝ) {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] X) (S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) (u : C(Icc (0 : ℝ) T, X)) :
    addPointwiseCLM T A S u = (ContinuousMap.mk A A.continuous).comp u + S u := by rfl

@[simp, grind =] theorem addPointwiseCLM_apply (T : ℝ) {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (A : X →L[ℝ] X)
    (S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) (u : C(Icc (0 : ℝ) T, X))
    (t : Icc (0 : ℝ) T) : addPointwiseCLM T A S u t = A (u t) + S u t := by rfl

/-- If $S$ is history-dependent on $C([0, T], X)$, then $A + S$ is continuous on $C([0, T], X)$. -/
theorem continuous_addPointwiseCLM {T : ℝ} {hT : 0 ≤ T} {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] (A : X →L[ℝ] X)
    {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)} (hS : IsHistoryDependent hT S) :
    Continuous (addPointwiseCLM T A S) := by
  have hA : Continuous (fun u : C(Icc (0 : ℝ) T, X) ↦
      (ContinuousMap.mk A A.continuous).comp u) := by
    refine (LipschitzWith.of_dist_le_mul (K := ‖A‖₊) fun u v ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, coe_nnNorm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    calc ‖A (u t) - A (v t)‖ = ‖A (u t - v t)‖ := by rw [map_sub]
      _ ≤ ‖A‖ * ‖u - v‖ := (A.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((u - v).norm_coe_le_norm t) (norm_nonneg A))
  exact hA.add hS.continuous

section HilbertInversion
variable {T : ℝ} {hT : 0 ≤ T} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] {A : X →L[ℝ] X} {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}

private noncomputable def invFixedPointMap
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ)
    (S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X))
    (w v : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, X) :=
  let Ainv : X →L[ℝ] X := (coerciveLinearEquiv hm).symm.toContinuousLinearMap
  (ContinuousMap.mk Ainv Ainv.continuous).comp w -
    (ContinuousMap.mk Ainv Ainv.continuous).comp (S v)

private theorem isHistoryDependent_invFixedPointMap
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ)
    (hS : IsHistoryDependent hT S) (w : C(Icc (0 : ℝ) T, X)) :
    IsHistoryDependent hT (invFixedPointMap hm S w) := by
  let Ainv : X →L[ℝ] X := (coerciveLinearEquiv hm).symm.toContinuousLinearMap
  exact (isHistoryDependent_const hT ((ContinuousMap.mk Ainv Ainv.continuous).comp w)).sub
    (IsHistoryDependent.postcomp_clm Ainv hS)

/-- The Sofonea–Migórski history-dependent resolvent operator $\mathcal{R}$ such that
$A^{-1} + \mathcal{R}$ is the two-sided inverse of $A + S$ on $C([0, T], X)$. -/
noncomputable def historyDependentResolvent
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ)
    (hS : IsHistoryDependent hT S) (w : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, X) :=
  let Ainv : X →L[ℝ] X := (coerciveLinearEquiv hm).symm.toContinuousLinearMap
  fixedPoint (isHistoryDependent_invFixedPointMap hm hS w) -
    (ContinuousMap.mk Ainv Ainv.continuous).comp w

private theorem historyDependentResolvent_eq_neg_inv_apply
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ)
    (hS : IsHistoryDependent hT S) (w : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) :
    historyDependentResolvent hm hS w t =
      -(coerciveLinearEquiv hm).symm
        (S (fixedPoint (isHistoryDependent_invFixedPointMap hm hS w)) t) := by
  let hΛ := isHistoryDependent_invFixedPointMap hm hS w
  have hfp := DFunLike.congr_fun (fixedPoint_spec hΛ) t
  change fixedPoint hΛ t - (coerciveLinearEquiv hm).symm (w t) = _
  change (coerciveLinearEquiv hm).symm (w t) -
    (coerciveLinearEquiv hm).symm (S (fixedPoint hΛ) t) = fixedPoint hΛ t at hfp
  rw [← hfp]; abel

private theorem addPointwiseCLM_symm_historyDependentResolvent_eq_fixedPoint
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ)
    (hS : IsHistoryDependent hT S) (w : C(Icc (0 : ℝ) T, X)) :
    addPointwiseCLM T (coerciveLinearEquiv hm).symm.toContinuousLinearMap
      (historyDependentResolvent hm hS) w =
        fixedPoint (isHistoryDependent_invFixedPointMap hm hS w) := by
  ext t
  change (coerciveLinearEquiv hm).symm (w t) +
    (fixedPoint (isHistoryDependent_invFixedPointMap hm hS w) t -
      (coerciveLinearEquiv hm).symm (w t)) = _
  abel

@[simp, grind =] theorem addPointwiseCLM_apply_historyDependentResolvent
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ)
    (hS : IsHistoryDependent hT S) (w : C(Icc (0 : ℝ) T, X)) :
    addPointwiseCLM T A S (addPointwiseCLM T (coerciveLinearEquiv hm).symm.toContinuousLinearMap
      (historyDependentResolvent hm hS) w) = w := by
  rw [addPointwiseCLM_symm_historyDependentResolvent_eq_fixedPoint]
  let hΛ := isHistoryDependent_invFixedPointMap hm hS w; ext t
  have hAp := congrArg A (DFunLike.congr_fun (fixedPoint_spec hΛ) t)
  change A ((coerciveLinearEquiv hm).symm (w t) -
    (coerciveLinearEquiv hm).symm (S (fixedPoint hΛ) t)) = A (fixedPoint hΛ t) at hAp
  rw [map_sub, apply_coerciveLinearEquiv_symm, apply_coerciveLinearEquiv_symm] at hAp
  change A (fixedPoint hΛ t) + S (fixedPoint hΛ) t = w t; rw [← hAp]; abel

@[simp, grind =] theorem addPointwiseCLM_historyDependentResolvent_apply
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ)
    (hS : IsHistoryDependent hT S) (u : C(Icc (0 : ℝ) T, X)) :
    addPointwiseCLM T (coerciveLinearEquiv hm).symm.toContinuousLinearMap
      (historyDependentResolvent hm hS) (addPointwiseCLM T A S u) = u := by
  rw [addPointwiseCLM_symm_historyDependentResolvent_eq_fixedPoint]
  refine fixedPoint_eq (isHistoryDependent_invFixedPointMap hm hS (addPointwiseCLM T A S u)) ?_
  ext t
  change (coerciveLinearEquiv hm).symm (A (u t) + S u t) - (coerciveLinearEquiv hm).symm (S u t) = _
  rw [map_add, coerciveLinearEquiv_symm_apply_apply]; abel

/-- Quantitative history-dependent estimate for
`PaperLib.ContinuousMap.historyDependentResolvent` with constant $(L / m^2) e^{L T / m}$. -/
theorem isHistoryDependentWith_historyDependentResolvent
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ)
    (hS : IsHistoryDependent hT S) {m L : ℝ} (hm_pos : 0 < m)
    (hA : ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (hL_pos : 0 < L)
    (hSL : IsHistoryDependentWith hT L S) :
    IsHistoryDependentWith hT (L / m ^ 2 * exp (L * T / m))
      (historyDependentResolvent hm hS) := fun w₁ w₂ t ↦ by
  set R := historyDependentResolvent hm hS
  set u₁ := fixedPoint (isHistoryDependent_invFixedPointMap hm hS w₁)
  set u₂ := fixedPoint (isHistoryDependent_invFixedPointMap hm hS w₂)
  let φ : ℝ → ℝ := fun s ↦ ‖R w₁ (projIcc 0 T hT s) - R w₂ (projIcc 0 T hT s)‖
  let ψ : ℝ → ℝ := fun s ↦ ‖w₁ (projIcc 0 T hT s) - w₂ (projIcc 0 T hT s)‖
  have hφ_cont : Continuous φ := by fun_prop
  have hψ_cont : Continuous ψ := by fun_prop
  set c := L / m ^ 2 * ∫ τ in (0 : ℝ)..(t : ℝ), ψ τ
  have hu_diff (τ : ℝ) : ‖u₁ (projIcc 0 T hT τ) - u₂ (projIcc 0 T hT τ)‖ ≤ m⁻¹ * ψ τ + φ τ := by
    set p := projIcc 0 T hT τ
    have hu₁ : u₁ p = (coerciveLinearEquiv hm).symm (w₁ p) + R w₁ p :=
      (DFunLike.congr_fun
        (addPointwiseCLM_symm_historyDependentResolvent_eq_fixedPoint hm hS w₁) p).symm
    have hu₂ : u₂ p = (coerciveLinearEquiv hm).symm (w₂ p) + R w₂ p :=
      (DFunLike.congr_fun
        (addPointwiseCLM_symm_historyDependentResolvent_eq_fixedPoint hm hS w₂) p).symm
    calc ‖u₁ p - u₂ p‖ = ‖(coerciveLinearEquiv hm).symm (w₁ p - w₂ p) + (R w₁ p - R w₂ p)‖ := by
          rw [hu₁, hu₂, map_sub]; congr 1; abel
      _ ≤ m⁻¹ * ψ τ + φ τ := (norm_add_le _ _).trans
          (add_le_add (norm_coerciveLinearEquiv_symm_apply_le hm hm_pos hA _) le_rfl)
  have hstep : ∀ s ∈ Icc (0 : ℝ) (t : ℝ), φ s ≤ c + (L / m) * ∫ τ in (0 : ℝ)..s, φ τ := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.property.2⟩
    let s' : Icc (0 : ℝ) T := ⟨s, hsT⟩
    have hR_le : φ s ≤
        (L / m) * ∫ τ in (0 : ℝ)..s, ‖u₁ (projIcc 0 T hT τ) - u₂ (projIcc 0 T hT τ)‖ := by
      change ‖R w₁ (projIcc 0 T hT s) - R w₂ (projIcc 0 T hT s)‖ ≤ _
      rw [projIcc_of_mem hT hsT, historyDependentResolvent_eq_neg_inv_apply,
        historyDependentResolvent_eq_neg_inv_apply,
        show -(coerciveLinearEquiv hm).symm (S u₁ s') - -(coerciveLinearEquiv hm).symm (S u₂ s') =
          (coerciveLinearEquiv hm).symm (S u₂ s' - S u₁ s') by rw [map_sub]; abel]
      calc ‖(coerciveLinearEquiv hm).symm (S u₂ s' - S u₁ s')‖
        _ ≤ m⁻¹ * ‖S u₁ s' - S u₂ s'‖ := by
            rw [norm_sub_rev]; exact norm_coerciveLinearEquiv_symm_apply_le hm hm_pos hA _
        _ ≤ (L / m) * ∫ τ in (0 : ℝ)..s, ‖u₁ (projIcc 0 T hT τ) - u₂ (projIcc 0 T hT τ)‖ := by
            rw [div_eq_inv_mul L m, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hSL u₁ u₂ s') (inv_nonneg.mpr hm_pos.le)
    have hint_ψ : IntervalIntegrable (fun τ : ℝ ↦ m⁻¹ * ψ τ) volume 0 s :=
      (hψ_cont.const_mul _).intervalIntegrable _ _
    have hint_φ : IntervalIntegrable φ volume 0 s := hφ_cont.intervalIntegrable _ _
    have hint_bound : ∫ τ in (0 : ℝ)..s, ‖u₁ (projIcc 0 T hT τ) - u₂ (projIcc 0 T hT τ)‖ ≤
        m⁻¹ * (∫ τ in (0 : ℝ)..s, ψ τ) + ∫ τ in (0 : ℝ)..s, φ τ :=
      (intervalIntegral.integral_mono_on hs.1 (intervalIntegrable_norm_projIcc_sub hT u₁ u₂ 0 s)
        (hint_ψ.add hint_φ) fun τ _ ↦ hu_diff τ).trans_eq
        (by rw [intervalIntegral.integral_add hint_ψ hint_φ, intervalIntegral.integral_const_mul])
    have hψ_mono : ∫ τ in (0 : ℝ)..s, ψ τ ≤ ∫ τ in (0 : ℝ)..(t : ℝ), ψ τ :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hψ_cont.intervalIntegrable _ _)
    calc φ s
      _ ≤ (L / m) * (m⁻¹ * (∫ τ in (0 : ℝ)..s, ψ τ) + ∫ τ in (0 : ℝ)..s, φ τ) :=
          hR_le.trans (mul_le_mul_of_nonneg_left hint_bound (by positivity))
      _ = (L / m ^ 2) * (∫ τ in (0 : ℝ)..s, ψ τ) + (L / m) * ∫ τ in (0 : ℝ)..s, φ τ := by ring
      _ ≤ c + (L / m) * ∫ τ in (0 : ℝ)..s, φ τ :=
          add_le_add (mul_le_mul_of_nonneg_left hψ_mono (by positivity)) le_rfl
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.continuousOn.integrableOn_Icc
    (by positivity) (ae_restrict_of_forall_mem measurableSet_Icc hstep)
    ⟨t.property.1, le_rfl⟩ (hstep (t : ℝ) ⟨t.property.1, le_rfl⟩)
  have hexp : exp ((L / m) * ((t : ℝ) - 0)) ≤ exp (L * T / m) := by
    rw [sub_zero, div_mul_eq_mul_div]
    exact exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t.property.2 hL_pos.le) hm_pos.le)
  have hc_nonneg : 0 ≤ c :=
    mul_nonneg (by positivity) (integral_norm_projIcc_sub_nonneg hT w₁ w₂ t)
  calc ‖R w₁ t - R w₂ t‖ = φ (t : ℝ) := by simp [φ, projIcc_val hT t]
    _ ≤ c * exp (L * T / m) := hgr.trans (mul_le_mul_of_nonneg_left hexp hc_nonneg)
    _ = (L / m ^ 2 * exp (L * T / m)) *
          ∫ τ in (0 : ℝ)..(t : ℝ), ‖w₁ (projIcc 0 T hT τ) - w₂ (projIcc 0 T hT τ)‖ := by
        dsimp only [c, ψ]; ring

/-- The Sofonea–Migórski resolvent `PaperLib.ContinuousMap.historyDependentResolvent hm hS` is
history-dependent. -/
theorem isHistoryDependent_historyDependentResolvent
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (hS : IsHistoryDependent hT S) :
    IsHistoryDependent hT (historyDependentResolvent hm hS) := by
  rcases hm with ⟨m, hm_pos, hA⟩; rcases hS with ⟨L, hL_pos, hSL⟩
  exact ⟨L / m ^ 2 * exp (L * T / m), by positivity,
    isHistoryDependentWith_historyDependentResolvent ⟨m, hm_pos, hA⟩ ⟨L, hL_pos, hSL⟩
      hm_pos hA hL_pos hSL⟩

/-- Left-inverse property of $A^{-1} + \mathcal{R}$ with respect to $A + S$. -/
theorem leftInverse_historyDependentResolvent
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (hS : IsHistoryDependent hT S) :
    Function.LeftInverse (addPointwiseCLM T (coerciveLinearEquiv hm).symm.toContinuousLinearMap
      (historyDependentResolvent hm hS)) (addPointwiseCLM T A S) :=
  addPointwiseCLM_historyDependentResolvent_apply hm hS

/-- Right-inverse property of $A^{-1} + \mathcal{R}$ with respect to $A + S$. -/
theorem rightInverse_historyDependentResolvent
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (hS : IsHistoryDependent hT S) :
    Function.RightInverse (addPointwiseCLM T (coerciveLinearEquiv hm).symm.toContinuousLinearMap
      (historyDependentResolvent hm hS)) (addPointwiseCLM T A S) :=
  addPointwiseCLM_apply_historyDependentResolvent hm hS

/-- Bijectivity of $A + S$ on $C([0, T], X)$ for coercive $A$ and history-dependent $S$. -/
theorem bijective_addPointwiseCLM
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (hS : IsHistoryDependent hT S) :
    Function.Bijective (addPointwiseCLM T A S) :=
  ⟨(leftInverse_historyDependentResolvent hm hS).injective,
    (rightInverse_historyDependentResolvent hm hS).surjective⟩

/-- Continuity of the inverse operator $A^{-1} + \mathcal{R}$ on $C([0, T], X)$. -/
theorem continuous_addPointwiseCLM_historyDependentResolvent
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (hS : IsHistoryDependent hT S) :
    Continuous (addPointwiseCLM T (coerciveLinearEquiv hm).symm.toContinuousLinearMap
      (historyDependentResolvent hm hS)) :=
  continuous_addPointwiseCLM _ (isHistoryDependent_historyDependentResolvent hm hS)

/-- Homeomorphism $C([0, T], X) \simeq_t C([0, T], X)$ induced by $A + S$ with inverse
$A^{-1} + \mathcal{R}$. -/
noncomputable def addPointwiseHomeomorph
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (hS : IsHistoryDependent hT S) :
    C(Icc (0 : ℝ) T, X) ≃ₜ C(Icc (0 : ℝ) T, X) where
  toFun := addPointwiseCLM T A S
  invFun := addPointwiseCLM T (coerciveLinearEquiv hm).symm.toContinuousLinearMap
    (historyDependentResolvent hm hS)
  left_inv := leftInverse_historyDependentResolvent hm hS
  right_inv := rightInverse_historyDependentResolvent hm hS
  continuous_toFun := continuous_addPointwiseCLM A hS
  continuous_invFun := continuous_addPointwiseCLM_historyDependentResolvent hm hS

@[simp, grind =] theorem addPointwiseHomeomorph_apply
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (hS : IsHistoryDependent hT S)
    (u : C(Icc (0 : ℝ) T, X)) : addPointwiseHomeomorph hm hS u = addPointwiseCLM T A S u := by rfl

@[simp, grind =] theorem addPointwiseHomeomorph_symm_apply
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (hS : IsHistoryDependent hT S)
    (w : C(Icc (0 : ℝ) T, X)) :
    (addPointwiseHomeomorph hm hS).symm w =
      addPointwiseCLM T (coerciveLinearEquiv hm).symm.toContinuousLinearMap
        (historyDependentResolvent hm hS) w := by rfl

/-- **Sofonea–Migórski Operator Inversion Theorem**: on a real Hilbert space $X$, if
$A \in \mathcal{L}(X)$ is coercive and $S$ is history-dependent on $C([0, T], X)$, then there
exists a unique history-dependent operator $R$ such that $A^{-1} + R$ is a two-sided inverse to
$A + S$. -/
theorem existsUnique_historyDependent_inverse_addPointwiseCLM
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ) (hS : IsHistoryDependent hT S) :
    ∃! R : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X),
      IsHistoryDependent hT R ∧
        Function.LeftInverse
          (addPointwiseCLM T (coerciveLinearEquiv hm).symm.toContinuousLinearMap R)
          (addPointwiseCLM T A S) ∧
        Function.RightInverse
          (addPointwiseCLM T (coerciveLinearEquiv hm).symm.toContinuousLinearMap R)
          (addPointwiseCLM T A S) := by
  refine ⟨historyDependentResolvent hm hS,
    ⟨isHistoryDependent_historyDependentResolvent hm hS,
      leftInverse_historyDependentResolvent hm hS,
      rightInverse_historyDependentResolvent hm hS⟩, ?_⟩
  rintro R ⟨_, hleft, _⟩; funext w
  obtain ⟨u, rfl⟩ := (rightInverse_historyDependentResolvent hm hS).surjective w
  ext t; exact add_left_cancel (DFunLike.congr_fun
    ((hleft u).trans (leftInverse_historyDependentResolvent hm hS u).symm) t)

end HilbertInversion
end SofoneaMigorski

/-! ### 5. Concrete Volterra Witnesses and Counterexamples on $\mathbb{R}$ -/

section Witnesses

/-- Concrete Volterra integration operator $(\mathcal{V} u)(t) = \int_0^t u(s)\,\mathrm{d}s$ on
$C([0, T], \mathbb{R})$. -/
noncomputable def realVolterraIntegral {T : ℝ} (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ) :=
  volterraOperator hT (fun _ _ x ↦ x) continuous_snd.snd

@[simp, grind =] theorem realVolterraIntegral_apply {T : ℝ} (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, ℝ)) (t : Icc (0 : ℝ) T) :
    realVolterraIntegral hT u t = ∫ s in (0 : ℝ)..(t : ℝ), u (projIcc 0 T hT s) := by rfl

/-- Concrete positive witness: Volterra integration on $C([0, T], \mathbb{R})$ is
history-dependent. -/
theorem isHistoryDependent_realVolterraIntegral {T : ℝ} (hT : 0 ≤ T) :
    IsHistoryDependent hT (realVolterraIntegral hT) :=
  isHistoryDependent_volterraOperator hT (fun _ _ x ↦ x) continuous_snd.snd (L := 1)
    fun _ _ _ ↦ LipschitzWith.id

/-- Concrete negative witness: for $T > 0$, the identity map on $C([0, T], \mathbb{R})$ is not
history-dependent. -/
theorem not_isHistoryDependent_id_real {T : ℝ} (hT : 0 < T) :
    ¬ IsHistoryDependent hT.le (id : C(Icc (0 : ℝ) T, ℝ) → C(Icc (0 : ℝ) T, ℝ)) :=
  not_isHistoryDependent_id hT.le ℝ

/-- Concrete instantiation of Sofonea–Migórski inversion on $C([0, T], \mathbb{R})$:
$u \mapsto (t \mapsto u(t) + \int_0^t u(s)\,\mathrm{d}s)$ is bijective. -/
theorem bijective_id_add_realVolterraIntegral {T : ℝ} (hT : 0 ≤ T) :
    Function.Bijective (addPointwiseCLM T (ContinuousLinearMap.id ℝ ℝ) (realVolterraIntegral hT)) :=
  bijective_addPointwiseCLM ⟨1, zero_lt_one, fun u ↦ by simp [sq]⟩
    (isHistoryDependent_realVolterraIntegral hT)
end Witnesses
end PaperLib.ContinuousMap
