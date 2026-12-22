module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Span Seminorm Contraction for Relative Value Iteration Under Minorization

This module develops the span oscillation seminorm on real-valued functions over general types,
state-dependent Bellman and relative value iteration operators on measurable state spaces, and
ergodic span-seminorm contraction and uniform geometric convergence to the average-cost optimality
equation (ACOE) under uniform one-step Doeblin minorization:

1. **Span seminorm on `Z → ℝ`**: `ProbabilityTheory.spanSeminorm` with a guarded API requiring
   explicit `BddAbove (Set.range u)` / `BddBelow (Set.range u)` (or uniform `|u z| ≤ B` bounds)
   and `[Nonempty Z]` where needed (`bddAbove_range_of_abs_le`, `bddBelow_range_of_abs_le`,
   `spanSeminorm_nonneg`, `sub_le_spanSeminorm`, `abs_sub_le_spanSeminorm`, `spanSeminorm_le_iff`,
   subadditivity, constant-shift invariance, positive homogeneity, `2 * B` bound, constant-kernel
   characterization, and anchored evaluation estimate `abs_sub_le_spanSeminorm_of_eval_eq`).
2. **State-dependent Bellman & relative value iteration operators**:
   `ProbabilityTheory.stateActionBellmanOp` via `sInf` over `(fun a ↦ k z a + ∫ z', v z' ∂η z a) ''
   U z`, `ProbabilityTheory.relBellmanOp` relative to a reference state `z₀`, uniform transition
   minorization `ProbabilityTheory.IsMinorizedTransition`, and uniform bounds
   (`abs_stateActionBellmanOp_le`, `abs_relBellmanOp_le`).
3. **Minorization oscillation, span contraction, and ACOE convergence**:
   `ProbabilityTheory.integral_sub_integral_le_one_sub_mul_spanSeminorm`,
   `ProbabilityTheory.spanSeminorm_relBellmanOp_sub_le`,
   `ProbabilityTheory.exists_relBellmanOp_fixedPt_of_iterates`, and the companion
   `ProbabilityTheory.exists_relBellmanOp_fixedPt_of_nullMeasurable` deriving uniform geometric
   convergence and the ACOE equation from `NullMeasurable` iterates.
4. **Sharp `Bool` witnesses**: a minorized two-state, two-action MDP exhibiting exact contraction
   rate `1 - α = 1 / 2 < 1` and explicit ACOE fixed point, alongside non-minorized deterministic
   swap and identity MDPs where `spanSeminorm` does not contract and relative iterates oscillate.

## Main declarations

* `ProbabilityTheory.spanSeminorm`, `ProbabilityTheory.bddAbove_range_of_abs_le`,
  `ProbabilityTheory.bddBelow_range_of_abs_le`, `ProbabilityTheory.spanSeminorm_nonneg`,
  `ProbabilityTheory.sub_le_spanSeminorm`, `ProbabilityTheory.abs_sub_le_spanSeminorm`,
  `ProbabilityTheory.spanSeminorm_le_iff`, `ProbabilityTheory.spanSeminorm_add_le`,
  `ProbabilityTheory.spanSeminorm_sub_le`, `ProbabilityTheory.spanSeminorm_add_const`,
  `ProbabilityTheory.spanSeminorm_sub_const`, `ProbabilityTheory.spanSeminorm_const`,
  `ProbabilityTheory.spanSeminorm_smul`, `ProbabilityTheory.spanSeminorm_le_two_mul_bound`,
  `ProbabilityTheory.spanSeminorm_eq_zero_iff_exists_const`,
  `ProbabilityTheory.abs_sub_le_spanSeminorm_of_eval_eq`.
* `ProbabilityTheory.stateActionBellmanOp`, `ProbabilityTheory.relBellmanOp`,
  `ProbabilityTheory.IsMinorizedTransition`, `ProbabilityTheory.abs_stateActionBellmanOp_le`,
  `ProbabilityTheory.abs_relBellmanOp_le`.
* `ProbabilityTheory.integral_sub_integral_le_one_sub_mul_spanSeminorm`,
  `ProbabilityTheory.abs_integral_sub_integral_le_one_sub_mul_spanSeminorm`,
  `ProbabilityTheory.spanSeminorm_relBellmanOp_sub_le`,
  `ProbabilityTheory.exists_relBellmanOp_fixedPt_of_iterates`,
  `ProbabilityTheory.exists_relBellmanOp_fixedPt_of_nullMeasurable`.
* `ProbabilityTheory.boolMinorizedKernel`, `ProbabilityTheory.boolMinorizedCost`,
  `ProbabilityTheory.exists_bool_minorized_span_contraction`,
  `ProbabilityTheory.exists_bool_nonminorized_swap_noncontractive`,
  `ProbabilityTheory.exists_bool_nonminorized_id_noncontractive`.

## References

* Erhan Bayraktar, Ali D. Kara, *Infinite Horizon Average Cost Optimality Criteria for
  Mean-Field Control*, arXiv:2309.11744 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### 1. Span Seminorm on Bounded Functions `Z → ℝ` -/

section SpanSeminorm

/-- The span (oscillation) seminorm $\mathrm{sp}(u) = \sup_{z \in Z} u(z) - \inf_{z \in Z} u(z)$
of a function $u : Z \to \mathbb{R}$. -/
noncomputable def spanSeminorm {Z : Type*} (u : Z → ℝ) : ℝ :=
  sSup (Set.range u) - sInf (Set.range u)

/-- Functional unfolding of `ProbabilityTheory.spanSeminorm`. -/
lemma spanSeminorm_def {Z : Type*} :
    (spanSeminorm : (Z → ℝ) → ℝ) = fun u ↦ sSup (Set.range u) - sInf (Set.range u) :=
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.spanSeminorm`. -/
lemma spanSeminorm_apply {Z : Type*} (u : Z → ℝ) :
    spanSeminorm u = sSup (Set.range u) - sInf (Set.range u) :=
  rfl

/-- Any function $u : Z \to \mathbb{R}$ satisfying $|u(z)| \le B$ everywhere has a range bounded
above by $B$. -/
theorem bddAbove_range_of_abs_le {Z : Type*} {u : Z → ℝ} {B : ℝ} (hB : ∀ z, |u z| ≤ B) :
    BddAbove (Set.range u) :=
  ⟨B, Set.forall_mem_range.mpr fun z ↦ (le_abs_self _).trans (hB z)⟩

/-- Any function $u : Z \to \mathbb{R}$ satisfying $|u(z)| \le B$ everywhere has a range bounded
below by $-B$. -/
theorem bddBelow_range_of_abs_le {Z : Type*} {u : Z → ℝ} {B : ℝ} (hB : ∀ z, |u z| ≤ B) :
    BddBelow (Set.range u) :=
  ⟨-B, Set.forall_mem_range.mpr fun z ↦ (abs_le.mp (hB z)).1⟩

private lemma bddAbove_range_add {Z : Type*} {u v : Z → ℝ}
    (hu : BddAbove (Set.range u)) (hv : BddAbove (Set.range v)) :
    BddAbove (Set.range (u + v)) := by
  obtain ⟨Mu, hMu⟩ := hu
  obtain ⟨Mv, hMv⟩ := hv
  refine ⟨Mu + Mv, Set.forall_mem_range.mpr fun z ↦ ?_⟩
  exact add_le_add (hMu ⟨z, rfl⟩) (hMv ⟨z, rfl⟩)

private lemma bddBelow_range_add {Z : Type*} {u v : Z → ℝ}
    (hu : BddBelow (Set.range u)) (hv : BddBelow (Set.range v)) :
    BddBelow (Set.range (u + v)) := by
  obtain ⟨mu, hmu⟩ := hu
  obtain ⟨mv, hmv⟩ := hv
  refine ⟨mu + mv, Set.forall_mem_range.mpr fun z ↦ ?_⟩
  exact add_le_add (hmu ⟨z, rfl⟩) (hmv ⟨z, rfl⟩)

private lemma bddAbove_range_sub {Z : Type*} {u v : Z → ℝ}
    (hu : BddAbove (Set.range u)) (hv : BddBelow (Set.range v)) :
    BddAbove (Set.range (u - v)) := by
  obtain ⟨Mu, hMu⟩ := hu
  obtain ⟨mv, hmv⟩ := hv
  refine ⟨Mu - mv, Set.forall_mem_range.mpr fun z ↦ ?_⟩
  exact sub_le_sub (hMu ⟨z, rfl⟩) (hmv ⟨z, rfl⟩)

private lemma bddBelow_range_sub {Z : Type*} {u v : Z → ℝ}
    (hu : BddBelow (Set.range u)) (hv : BddAbove (Set.range v)) :
    BddBelow (Set.range (u - v)) := by
  obtain ⟨mu, hmu⟩ := hu
  obtain ⟨Mv, hMv⟩ := hv
  refine ⟨mu - Mv, Set.forall_mem_range.mpr fun z ↦ ?_⟩
  exact sub_le_sub (hmu ⟨z, rfl⟩) (hMv ⟨z, rfl⟩)

private lemma bddAbove_range_const {Z : Type*} (c : ℝ) :
    BddAbove (Set.range (Function.const Z c)) :=
  ⟨c, Set.forall_mem_range.mpr fun _ ↦ le_rfl⟩

private lemma bddBelow_range_const {Z : Type*} (c : ℝ) :
    BddBelow (Set.range (Function.const Z c)) :=
  ⟨c, Set.forall_mem_range.mpr fun _ ↦ le_rfl⟩

/-- Pointwise difference bound $u(z_1) - u(z_2) \le \mathrm{sp}(u)$ for bounded $u : Z \to
\mathbb{R}$. -/
theorem sub_le_spanSeminorm {Z : Type*} {u : Z → ℝ}
    (hu_above : BddAbove (Set.range u)) (hu_below : BddBelow (Set.range u)) (z₁ z₂ : Z) :
    u z₁ - u z₂ ≤ spanSeminorm u :=
  sub_le_sub (le_csSup hu_above ⟨z₁, rfl⟩) (csInf_le hu_below ⟨z₂, rfl⟩)

/-- Absolute difference bound $|u(z_1) - u(z_2)| \le \mathrm{sp}(u)$ for bounded $u : Z \to
\mathbb{R}$. -/
theorem abs_sub_le_spanSeminorm {Z : Type*} {u : Z → ℝ}
    (hu_above : BddAbove (Set.range u)) (hu_below : BddBelow (Set.range u)) (z₁ z₂ : Z) :
    |u z₁ - u z₂| ≤ spanSeminorm u :=
  abs_sub_le_iff.mpr
    ⟨sub_le_spanSeminorm hu_above hu_below z₁ z₂, sub_le_spanSeminorm hu_above hu_below z₂ z₁⟩

/-- Nonnegativity $0 \le \mathrm{sp}(u)$ for any bounded function $u : Z \to \mathbb{R}$. -/
theorem spanSeminorm_nonneg {Z : Type*} {u : Z → ℝ}
    (hu_above : BddAbove (Set.range u)) (hu_below : BddBelow (Set.range u)) :
    0 ≤ spanSeminorm u := by
  by_cases hZ : Nonempty Z
  · obtain ⟨z⟩ := hZ
    simpa only [sub_self] using sub_le_spanSeminorm hu_above hu_below z z
  · rw [not_nonempty_iff] at hZ
    rw [spanSeminorm_apply, Set.range_eq_empty, Real.sSup_empty, Real.sInf_empty, sub_self]

/-- Upper bound $\mathrm{sp}(u) \le c$ on a nonempty domain $Z$ from all pointwise differences
$u(z_1) - u(z_2) \le c$. -/
theorem spanSeminorm_le_of_sub_le {Z : Type*} [Nonempty Z] {u : Z → ℝ} {c : ℝ}
    (h : ∀ z₁ z₂ : Z, u z₁ - u z₂ ≤ c) :
    spanSeminorm u ≤ c := by
  rw [spanSeminorm_apply, sub_le_iff_le_add]
  refine csSup_le (Set.range_nonempty u) ?_
  rintro _ ⟨z₁, rfl⟩
  rw [← sub_le_iff_le_add']
  refine le_csInf (Set.range_nonempty u) ?_
  rintro _ ⟨z₂, rfl⟩
  linarith [h z₁ z₂]

/-- Characterization $\mathrm{sp}(u) \le c \iff \forall z_1, z_2 \in Z,\; u(z_1) - u(z_2) \le c$
for bounded $u : Z \to \mathbb{R}$ on a nonempty domain $Z$. -/
theorem spanSeminorm_le_iff {Z : Type*} [Nonempty Z] {u : Z → ℝ}
    (hu_above : BddAbove (Set.range u)) (hu_below : BddBelow (Set.range u)) {c : ℝ} :
    spanSeminorm u ≤ c ↔ ∀ z₁ z₂ : Z, u z₁ - u z₂ ≤ c :=
  ⟨fun h z₁ z₂ ↦ (sub_le_spanSeminorm hu_above hu_below z₁ z₂).trans h, spanSeminorm_le_of_sub_le⟩

/-- Constant functions have zero span seminorm. -/
@[simp, grind =]
lemma spanSeminorm_const {Z : Type*} (c : ℝ) :
    spanSeminorm (Function.const Z c) = 0 := by
  by_cases hZ : Nonempty Z
  · change sSup (Set.range (fun _ : Z ↦ c)) - sInf (Set.range (fun _ : Z ↦ c)) = 0
    rw [Set.range_const, csSup_singleton, csInf_singleton, sub_self]
  · rw [not_nonempty_iff] at hZ
    rw [spanSeminorm_apply, Set.range_eq_empty, Real.sSup_empty, Real.sInf_empty, sub_self]

/-- The zero function has zero span seminorm. -/
@[simp, grind =]
lemma spanSeminorm_zero {Z : Type*} :
    spanSeminorm (0 : Z → ℝ) = 0 :=
  spanSeminorm_const 0

/-- Negation invariance $\mathrm{sp}(-u) = \mathrm{sp}(u)$. -/
@[simp, grind =]
lemma spanSeminorm_neg {Z : Type*} (u : Z → ℝ) :
    spanSeminorm (-u) = spanSeminorm u := by
  open scoped Pointwise in
  rw [spanSeminorm_apply, spanSeminorm_apply]
  have hneg : Set.range (-u) = -Set.range u := by
    ext y
    simp only [Set.mem_range, Pi.neg_apply, Set.mem_neg]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, neg_eq_iff_eq_neg.mp hz⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, by rw [hz, neg_neg]⟩⟩
  rw [hneg, Real.sSup_neg, Real.sInf_neg]
  ring

/-- Subadditivity $\mathrm{sp}(u + v) \le \mathrm{sp}(u) + \mathrm{sp}(v)$ for bounded functions. -/
theorem spanSeminorm_add_le {Z : Type*} {u v : Z → ℝ}
    (hu_above : BddAbove (Set.range u)) (hu_below : BddBelow (Set.range u))
    (hv_above : BddAbove (Set.range v)) (hv_below : BddBelow (Set.range v)) :
    spanSeminorm (u + v) ≤ spanSeminorm u + spanSeminorm v := by
  by_cases hZ : Nonempty Z
  · refine spanSeminorm_le_of_sub_le fun z₁ z₂ ↦ ?_
    calc
      (u + v) z₁ - (u + v) z₂ = (u z₁ - u z₂) + (v z₁ - v z₂) := by
        simp only [Pi.add_apply]; ring
      _ ≤ spanSeminorm u + spanSeminorm v :=
        add_le_add (sub_le_spanSeminorm hu_above hu_below z₁ z₂)
          (sub_le_spanSeminorm hv_above hv_below z₁ z₂)
  · rw [not_nonempty_iff] at hZ
    simp only [spanSeminorm_apply, Set.range_eq_empty, Real.sSup_empty, Real.sInf_empty, sub_self,
      add_zero, le_refl]

/-- Triangle inequality $\mathrm{sp}(u - v) \le \mathrm{sp}(u) + \mathrm{sp}(v)$ for bounded
functions. -/
theorem spanSeminorm_sub_le {Z : Type*} {u v : Z → ℝ}
    (hu_above : BddAbove (Set.range u)) (hu_below : BddBelow (Set.range u))
    (hv_above : BddAbove (Set.range v)) (hv_below : BddBelow (Set.range v)) :
    spanSeminorm (u - v) ≤ spanSeminorm u + spanSeminorm v := by
  by_cases hZ : Nonempty Z
  · refine spanSeminorm_le_of_sub_le fun z₁ z₂ ↦ ?_
    calc
      (u - v) z₁ - (u - v) z₂ = (u z₁ - u z₂) + (v z₂ - v z₁) := by
        simp only [Pi.sub_apply]; ring
      _ ≤ spanSeminorm u + spanSeminorm v :=
        add_le_add (sub_le_spanSeminorm hu_above hu_below z₁ z₂)
          (sub_le_spanSeminorm hv_above hv_below z₂ z₁)
  · rw [not_nonempty_iff] at hZ
    simp only [spanSeminorm_apply, Set.range_eq_empty, Real.sSup_empty, Real.sInf_empty, sub_self,
      add_zero, le_refl]

/-- Shift invariance $\mathrm{sp}(u + c\mathbf{1}) = \mathrm{sp}(u)$ for bounded functions. -/
theorem spanSeminorm_add_const {Z : Type*} {u : Z → ℝ}
    (hu_above : BddAbove (Set.range u)) (hu_below : BddBelow (Set.range u)) (c : ℝ) :
    spanSeminorm (u + Function.const Z c) = spanSeminorm u := by
  refine le_antisymm ?_ ?_
  · exact (spanSeminorm_add_le hu_above hu_below
      (bddAbove_range_const c) (bddBelow_range_const c)).trans_eq (by simp)
  · have hsum := spanSeminorm_add_le
      (bddAbove_range_add hu_above (bddAbove_range_const c))
      (bddBelow_range_add hu_below (bddBelow_range_const c))
      (bddAbove_range_const (-c)) (bddBelow_range_const (-c))
    have heq : (u + Function.const Z c) + Function.const Z (-c) = u := by
      ext z; simp [Function.const]
    simpa only [heq, spanSeminorm_const, add_zero] using hsum

/-- Shift invariance $\mathrm{sp}(u - c\mathbf{1}) = \mathrm{sp}(u)$ for bounded functions. -/
theorem spanSeminorm_sub_const {Z : Type*} {u : Z → ℝ}
    (hu_above : BddAbove (Set.range u)) (hu_below : BddBelow (Set.range u)) (c : ℝ) :
    spanSeminorm (u - Function.const Z c) = spanSeminorm u := by
  have heq : u - Function.const Z c = u + Function.const Z (-c) := by
    ext z; simp [Function.const, sub_eq_add_neg]
  rw [heq]
  exact spanSeminorm_add_const hu_above hu_below (-c)

/-- Nonnegative homogeneity $\mathrm{sp}(c \cdot u) = c\,\mathrm{sp}(u)$ for $c \ge 0$ and
bounded $u : Z \to \mathbb{R}$. -/
theorem spanSeminorm_smul {Z : Type*} {u : Z → ℝ}
    (hu_above : BddAbove (Set.range u)) (hu_below : BddBelow (Set.range u))
    {c : ℝ} (hc : 0 ≤ c) :
    spanSeminorm (c • u) = c * spanSeminorm u := by
  by_cases hZ : Nonempty Z
  · rcases hc.eq_or_lt with rfl | hc_pos
    · simp only [zero_smul, spanSeminorm_zero, zero_mul]
    · have hle : ∀ {w : Z → ℝ} {a : ℝ}, 0 ≤ a → BddAbove (Set.range w) →
          BddBelow (Set.range w) → spanSeminorm (a • w) ≤ a * spanSeminorm w := by
        intro w a ha hw_a hw_b
        refine spanSeminorm_le_of_sub_le fun z₁ z₂ ↦ ?_
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
        exact mul_le_mul_of_nonneg_left (sub_le_spanSeminorm hw_a hw_b z₁ z₂) ha
      refine le_antisymm (hle hc hu_above hu_below) ?_
      have hcu_above : BddAbove (Set.range (c • u)) := by
        obtain ⟨M, hM⟩ := hu_above
        refine ⟨c * M, Set.forall_mem_range.mpr fun z ↦ ?_⟩
        exact mul_le_mul_of_nonneg_left (hM ⟨z, rfl⟩) hc
      have hcu_below : BddBelow (Set.range (c • u)) := by
        obtain ⟨m, hm⟩ := hu_below
        refine ⟨c * m, Set.forall_mem_range.mpr fun z ↦ ?_⟩
        exact mul_le_mul_of_nonneg_left (hm ⟨z, rfl⟩) hc
      have hinv := hle (inv_nonneg.mpr hc) hcu_above hcu_below
      have heq : c⁻¹ • (c • u) = u := by
        ext z
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
      rw [heq] at hinv
      exact (le_div_iff₀' hc_pos).mp (by simpa [div_eq_inv_mul] using hinv)
  · rw [not_nonempty_iff] at hZ
    simp only [spanSeminorm_apply, Set.range_eq_empty, Real.sSup_empty, Real.sInf_empty, sub_self,
      mul_zero]

/-- Uniform bound $\mathrm{sp}(u) \le 2 B$ on a nonempty domain $Z$ whenever $|u(z)| \le B$ for
all $z \in Z$. -/
theorem spanSeminorm_le_two_mul_bound {Z : Type*} [Nonempty Z] {u : Z → ℝ} {B : ℝ}
    (hB : ∀ z, |u z| ≤ B) :
    spanSeminorm u ≤ 2 * B :=
  spanSeminorm_le_of_sub_le fun z₁ z₂ ↦ by linarith [abs_le.mp (hB z₁), abs_le.mp (hB z₂)]

/-- Kernel characterization: a bounded function $u : Z \to \mathbb{R}$ has $\mathrm{sp}(u) = 0$ if
and only if $u$ is constant. -/
theorem spanSeminorm_eq_zero_iff_exists_const {Z : Type*} {u : Z → ℝ}
    (hu_above : BddAbove (Set.range u)) (hu_below : BddBelow (Set.range u)) :
    spanSeminorm u = 0 ↔ ∃ c : ℝ, u = Function.const Z c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ spanSeminorm_const c⟩
  by_cases hZ : Nonempty Z
  · obtain ⟨z₀⟩ := hZ
    refine ⟨u z₀, funext fun z ↦ ?_⟩
    have hle := abs_sub_le_spanSeminorm hu_above hu_below z z₀
    rw [h] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · exact ⟨0, funext fun z ↦ False.elim (hZ ⟨z⟩)⟩

/-- Anchored pointwise difference bound: if $u - v$ is bounded and $u(z_0) = v(z_0)$, then
$|u(z) - v(z)| \le \mathrm{sp}(u - v)$ for every $z \in Z$. -/
theorem abs_sub_le_spanSeminorm_of_eval_eq {Z : Type*} {u v : Z → ℝ}
    (h_above : BddAbove (Set.range (u - v))) (h_below : BddBelow (Set.range (u - v)))
    {z₀ : Z} (hz₀ : u z₀ = v z₀) (z : Z) :
    |u z - v z| ≤ spanSeminorm (u - v) := by
  have hle := abs_sub_le_spanSeminorm h_above h_below z z₀
  simpa only [Pi.sub_apply, hz₀, sub_self, sub_zero] using hle

end SpanSeminorm

/-! ### 2. State-Dependent Bellman Operators, Minorized Transitions, and Bounds -/

section BellmanAndMinorization

open MeasureTheory

/-- State-dependent undiscounted Bellman optimality operator
$(\mathcal{T} v)(z) = \inf_{a \in U(z)} \bigl(k(z, a) + \int_Z v(z')\,\eta(z, a, \mathrm{d}z')
\bigr)$ using `sInf` on the image over $U(z)$. -/
noncomputable def stateActionBellmanOp {Z A : Type*} [MeasurableSpace Z]
    (U : Z → Set A) (k : Z → A → ℝ) (η : Z → A → Measure Z) (v : Z → ℝ) (z : Z) : ℝ :=
  sInf ((fun a ↦ k z a + ∫ z', v z' ∂η z a) '' U z)

/-- Function-level definitional formula for `ProbabilityTheory.stateActionBellmanOp`. -/
lemma stateActionBellmanOp_def {Z A : Type*} [MeasurableSpace Z]
    (U : Z → Set A) (k : Z → A → ℝ) (η : Z → A → Measure Z) (v : Z → ℝ) :
    stateActionBellmanOp U k η v =
      fun z ↦ sInf ((fun a ↦ k z a + ∫ z', v z' ∂η z a) '' U z) :=
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.stateActionBellmanOp`. -/
@[simp, grind =]
lemma stateActionBellmanOp_apply {Z A : Type*} [MeasurableSpace Z]
    (U : Z → Set A) (k : Z → A → ℝ) (η : Z → A → Measure Z) (v : Z → ℝ) (z : Z) :
    stateActionBellmanOp U k η v z = sInf ((fun a ↦ k z a + ∫ z', v z' ∂η z a) '' U z) :=
  rfl

/-- Reference-state relative value iteration Bellman operator
$(\mathcal{T}_{z_0} v)(z) = (\mathcal{T} v)(z) - (\mathcal{T} v)(z_0)$. -/
noncomputable def relBellmanOp {Z A : Type*} [MeasurableSpace Z]
    (U : Z → Set A) (k : Z → A → ℝ) (η : Z → A → Measure Z) (z₀ : Z) (v : Z → ℝ) (z : Z) :
    ℝ :=
  stateActionBellmanOp U k η v z - stateActionBellmanOp U k η v z₀

/-- Function-level definitional formula for `ProbabilityTheory.relBellmanOp`. -/
lemma relBellmanOp_def {Z A : Type*} [MeasurableSpace Z]
    (U : Z → Set A) (k : Z → A → ℝ) (η : Z → A → Measure Z) (z₀ : Z) (v : Z → ℝ) :
    relBellmanOp U k η z₀ v =
      fun z ↦ stateActionBellmanOp U k η v z - stateActionBellmanOp U k η v z₀ :=
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.relBellmanOp`. -/
@[simp, grind =]
lemma relBellmanOp_apply {Z A : Type*} [MeasurableSpace Z]
    (U : Z → Set A) (k : Z → A → ℝ) (η : Z → A → Measure Z) (z₀ : Z) (v : Z → ℝ) (z : Z) :
    relBellmanOp U k η z₀ v z =
      stateActionBellmanOp U k η v z - stateActionBellmanOp U k η v z₀ :=
  rfl

/-- Vanishing of `ProbabilityTheory.relBellmanOp` at the reference state `z₀`. -/
-- Intentionally `@[grind =]` rather than `@[simp]` (`simp` proves this via `relBellmanOp_apply`
-- and `sub_self`, respecting `simpNF`).
@[grind =]
lemma relBellmanOp_ref_eq_zero {Z A : Type*} [MeasurableSpace Z]
    (U : Z → Set A) (k : Z → A → ℝ) (η : Z → A → Measure Z) (z₀ : Z) (v : Z → ℝ) :
    relBellmanOp U k η z₀ v z₀ = 0 :=
  sub_self _

/-- Uniform one-step Doeblin minorization of a state-action transition family $\eta$ on admissible
action sets $U(z)$ with weight $\alpha \ge 0$ and reference probability measure $\nu$:
$\alpha\,\nu(B) \le \eta(z, a, B)$ for every $z \in Z$, $a \in U(z)$, and measurable $B \subseteq
Z$. -/
def IsMinorizedTransition {Z A : Type*} [MeasurableSpace Z] (U : Z → Set A)
    (η : Z → A → Measure Z) (α : ℝ) (ν : Measure Z) : Prop :=
  0 ≤ α ∧ IsProbabilityMeasure ν ∧
    ∀ z, ∀ a ∈ U z, ∀ ⦃B : Set Z⦄, MeasurableSet B → ENNReal.ofReal α * ν B ≤ η z a B

/-- Definitional unfolding of `ProbabilityTheory.IsMinorizedTransition`. -/
lemma isMinorizedTransition_def {Z A : Type*} [MeasurableSpace Z] (U : Z → Set A)
    (η : Z → A → Measure Z) (α : ℝ) (ν : Measure Z) :
    IsMinorizedTransition U η α ν =
      (0 ≤ α ∧ IsProbabilityMeasure ν ∧
        ∀ z, ∀ a ∈ U z, ∀ ⦃B : Set Z⦄, MeasurableSet B → ENNReal.ofReal α * ν B ≤ η z a B) :=
  rfl

/-- Logical characterization of `ProbabilityTheory.IsMinorizedTransition`. -/
@[simp, grind =]
lemma isMinorizedTransition_iff {Z A : Type*} [MeasurableSpace Z] {U : Z → Set A}
    {η : Z → A → Measure Z} {α : ℝ} {ν : Measure Z} :
    IsMinorizedTransition U η α ν ↔
      0 ≤ α ∧ IsProbabilityMeasure ν ∧
        ∀ z, ∀ a ∈ U z, ∀ ⦃B : Set Z⦄, MeasurableSet B → ENNReal.ofReal α * ν B ≤ η z a B :=
  Iff.rfl

/-- Nonnegativity $\alpha \ge 0$ extracted from `ProbabilityTheory.IsMinorizedTransition`. -/
lemma IsMinorizedTransition.alpha_nonneg {Z A : Type*} [MeasurableSpace Z] {U : Z → Set A}
    {η : Z → A → Measure Z} {α : ℝ} {ν : Measure Z} (h : IsMinorizedTransition U η α ν) :
    0 ≤ α :=
  h.1

/-- Reference probability measure extracted from `ProbabilityTheory.IsMinorizedTransition`. -/
lemma IsMinorizedTransition.isProbabilityMeasure {Z A : Type*} [MeasurableSpace Z] {U : Z → Set A}
    {η : Z → A → Measure Z} {α : ℝ} {ν : Measure Z} (h : IsMinorizedTransition U η α ν) :
    IsProbabilityMeasure ν :=
  h.2.1

/-- Eventwise minorization bound $\alpha\,\nu(B) \le \eta(z, a, B)$ for $a \in U(z)$ and measurable
$B$. -/
lemma IsMinorizedTransition.le_apply {Z A : Type*} [MeasurableSpace Z] {U : Z → Set A}
    {η : Z → A → Measure Z} {α : ℝ} {ν : Measure Z} (h : IsMinorizedTransition U η α ν)
    (z : Z) {a : A} (ha : a ∈ U z) {B : Set Z} (hB : MeasurableSet B) :
    ENNReal.ofReal α * ν B ≤ η z a B :=
  h.2.2 z a ha hB

/-- Measure-order minorization bound $\alpha \cdot \nu \le \eta(z, a)$ for $a \in U(z)$. -/
lemma IsMinorizedTransition.smul_le {Z A : Type*} [MeasurableSpace Z] {U : Z → Set A}
    {η : Z → A → Measure Z} {α : ℝ} {ν : Measure Z} (h : IsMinorizedTransition U η α ν)
    (z : Z) {a : A} (ha : a ∈ U z) :
    ENNReal.ofReal α • ν ≤ η z a := by
  refine Measure.le_iff.2 fun B hB ↦ ?_
  simpa only [_root_.smul_apply, smul_eq_mul] using h.le_apply z ha hB

/-- Upper bound $\alpha \le 1$ whenever at least one state $z$ has a nonempty admissible action set
with probability transitions. -/
theorem IsMinorizedTransition.alpha_le_one {Z A : Type*} [MeasurableSpace Z] {U : Z → Set A}
    {η : Z → A → Measure Z} {α : ℝ} {ν : Measure Z} (h : IsMinorizedTransition U η α ν)
    {z : Z} (hUz : (U z).Nonempty) (hηz : ∀ a ∈ U z, IsProbabilityMeasure (η z a)) :
    α ≤ 1 := by
  obtain ⟨a, ha⟩ := hUz
  let _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure (η z a) := hηz a ha
  have hle := h.le_apply z ha MeasurableSet.univ
  rw [measure_univ, mul_one, measure_univ] at hle
  exact ENNReal.ofReal_le_one.mp hle

private lemma abs_stateAction_term_le {Z A : Type*} [MeasurableSpace Z]
    {k : Z → A → ℝ} {η : Z → A → Measure Z} {v : Z → ℝ}
    {Ck Cv : ℝ} {z : Z} {a : A} (hk : |k z a| ≤ Ck)
    (hη : IsProbabilityMeasure (η z a)) (hv : ∀ z', |v z'| ≤ Cv) :
    |k z a + ∫ z', v z' ∂η z a| ≤ Ck + Cv := by
  have hint : |∫ z', v z' ∂η z a| ≤ Cv := by
    have hnorm := norm_integral_le_of_norm_le_const (μ := η z a) (f := v) (C := Cv)
      (ae_of_all _ fun z' ↦ by simpa only [Real.norm_eq_abs] using hv z')
    rw [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one, Real.norm_eq_abs] at hnorm
    exact hnorm
  exact (abs_add_le _ _).trans (add_le_add hk hint)

private lemma bddBelow_stateAction_image {Z A : Type*} [MeasurableSpace Z]
    {U : Z → Set A} {k : Z → A → ℝ} {η : Z → A → Measure Z} {v : Z → ℝ}
    {Ck Cv : ℝ} {z : Z} (hk : ∀ a ∈ U z, |k z a| ≤ Ck)
    (hη : ∀ a ∈ U z, IsProbabilityMeasure (η z a)) (hv : ∀ z', |v z'| ≤ Cv) :
    BddBelow ((fun a ↦ k z a + ∫ z', v z' ∂η z a) '' U z) := by
  refine ⟨-(Ck + Cv), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (abs_le.mp (abs_stateAction_term_le (hk a ha) (hη a ha) hv)).1

/-- Pointwise bound $|(\mathcal{T} v)(z)| \le C_k + C_v$ when $U(z)$ is nonempty, stage costs
satisfy $|k(z, a)| \le C_k$ on $U(z)$, transitions $\eta(z, a)$ are probability measures on $U(z)$,
and $|v| \le C_v$. -/
theorem abs_stateActionBellmanOp_le {Z A : Type*} [MeasurableSpace Z]
    {U : Z → Set A} {k : Z → A → ℝ} {η : Z → A → Measure Z} {v : Z → ℝ}
    {Ck Cv : ℝ} {z : Z} (hU : (U z).Nonempty) (hk : ∀ a ∈ U z, |k z a| ≤ Ck)
    (hη : ∀ a ∈ U z, IsProbabilityMeasure (η z a)) (hv : ∀ z', |v z'| ≤ Cv) :
    |stateActionBellmanOp U k η v z| ≤ Ck + Cv := by
  rw [stateActionBellmanOp_apply, abs_le]
  obtain ⟨a₀, ha₀⟩ := hU
  refine ⟨le_csInf (Set.Nonempty.image _ ⟨a₀, ha₀⟩) ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (abs_le.mp (abs_stateAction_term_le (hk a ha) (hη a ha) hv)).1
  · exact (csInf_le (bddBelow_stateAction_image hk hη hv) ⟨a₀, ha₀, rfl⟩).trans
      (abs_le.mp (abs_stateAction_term_le (hk a₀ ha₀) (hη a₀ ha₀) hv)).2

/-- Pointwise bound $|(\mathcal{T}_{z_0} v)(z)| \le 2(C_k + C_v)$ on the relative Bellman
operator when admissible action sets are nonempty, stage costs are bounded by $C_k$, transitions
are probability measures, and $|v| \le C_v$. -/
theorem abs_relBellmanOp_le {Z A : Type*} [MeasurableSpace Z]
    {U : Z → Set A} {k : Z → A → ℝ} {η : Z → A → Measure Z} {z₀ : Z} {v : Z → ℝ}
    {Ck Cv : ℝ} (hU : ∀ y, (U y).Nonempty)
    (hk : ∀ y, ∀ a ∈ U y, |k y a| ≤ Ck)
    (hη : ∀ y, ∀ a ∈ U y, IsProbabilityMeasure (η y a))
    (hv : ∀ y, |v y| ≤ Cv) (z : Z) :
    |relBellmanOp U k η z₀ v z| ≤ 2 * (Ck + Cv) := by
  rw [relBellmanOp_apply]
  exact ((abs_sub _ _).trans (add_le_add
    (abs_stateActionBellmanOp_le (hU z) (hk z) (hη z) hv)
    (abs_stateActionBellmanOp_le (hU z₀) (hk z₀) (hη z₀) hv))).trans_eq (two_mul _).symm

end BellmanAndMinorization

/-! ### 3. Minorization Oscillation, Span Contraction, and ACOE Convergence -/

section MinorizationContraction

open Filter MeasureTheory Topology

/-- Minorization integral oscillation inequality: if probability measures $\mu_1, \mu_2$ both
dominate $\alpha\,\nu$ for a probability measure $\nu$ and $\alpha \ge 0$, then for every
bounded function $h : Z \to \mathbb{R}$ integrable with respect to $\mu_1$ and $\mu_2$,
$\int_Z h\,\mathrm{d}\mu_1 - \int_Z h\,\mathrm{d}\mu_2 \le (1 - \alpha)\,\mathrm{sp}(h)$. -/
theorem integral_sub_integral_le_one_sub_mul_spanSeminorm {Z : Type*} [MeasurableSpace Z]
    {μ₁ μ₂ ν : Measure Z} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 ≤ α)
    (hμ₁ : ENNReal.ofReal α • ν ≤ μ₁) (hμ₂ : ENNReal.ofReal α • ν ≤ μ₂)
    {h : Z → ℝ} (hh_above : BddAbove (Set.range h)) (hh_below : BddBelow (Set.range h))
    (hh₁ : Integrable h μ₁) (hh₂ : Integrable h μ₂) :
    ∫ z, h z ∂μ₁ - ∫ z, h z ∂μ₂ ≤ (1 - α) * spanSeminorm h := by
  have hα_le : α ≤ 1 := by
    have h1 := hμ₁ Set.univ
    simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one] at h1
    exact ENNReal.ofReal_le_one.mp h1
  let ν₀ : Measure Z := ENNReal.ofReal α • ν
  let ρ₁ : Measure Z := μ₁ - ν₀
  let ρ₂ : Measure Z := μ₂ - ν₀
  let _ : IsFiniteMeasure ν₀ := isFiniteMeasure_of_le μ₁ hμ₁
  have hadd₁ : ρ₁ + ν₀ = μ₁ := Measure.sub_add_cancel_of_le hμ₁
  have hadd₂ : ρ₂ + ν₀ = μ₂ := Measure.sub_add_cancel_of_le hμ₂
  have hρ₁_int : Integrable h ρ₁ := hh₁.mono_measure Measure.sub_le
  have hρ₂_int : Integrable h ρ₂ := hh₂.mono_measure Measure.sub_le
  have hν₀_int : Integrable h ν₀ := hh₁.mono_measure hμ₁
  have hint₁ : ∫ z, h z ∂μ₁ = ∫ z, h z ∂ρ₁ + ∫ z, h z ∂ν₀ := by
    rw [← hadd₁, integral_add_measure hρ₁_int hν₀_int]
  have hint₂ : ∫ z, h z ∂μ₂ = ∫ z, h z ∂ρ₂ + ∫ z, h z ∂ν₀ := by
    rw [← hadd₂, integral_add_measure hρ₂_int hν₀_int]
  have hρ₁_real : ρ₁.real Set.univ = 1 - α := by
    rw [measureReal_def, Measure.sub_apply MeasurableSet.univ hμ₁]
    simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hα,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα_le)]
  have hρ₂_real : ρ₂.real Set.univ = 1 - α := by
    rw [measureReal_def, Measure.sub_apply MeasurableSet.univ hμ₂]
    simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hα,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα_le)]
  have hup : ∫ z, h z ∂ρ₁ ≤ (1 - α) * sSup (Set.range h) := by
    have hm := integral_mono hρ₁_int (integrable_const (sSup (Set.range h)))
      fun z ↦ le_csSup hh_above ⟨z, rfl⟩
    simpa only [integral_const, smul_eq_mul, hρ₁_real] using hm
  have hlo : (1 - α) * sInf (Set.range h) ≤ ∫ z, h z ∂ρ₂ := by
    have hm := integral_mono (integrable_const (sInf (Set.range h))) hρ₂_int
      fun z ↦ csInf_le hh_below ⟨z, rfl⟩
    simpa only [integral_const, smul_eq_mul, hρ₂_real] using hm
  rw [hint₁, hint₂, add_sub_add_right_eq_sub, spanSeminorm_apply, mul_sub]
  linarith

/-- Symmetric absolute minorization oscillation inequality
$\left|\int_Z h\,\mathrm{d}\mu_1 - \int_Z h\,\mathrm{d}\mu_2\right| \le (1 - \alpha)\,
\mathrm{sp}(h)$. -/
theorem abs_integral_sub_integral_le_one_sub_mul_spanSeminorm {Z : Type*} [MeasurableSpace Z]
    {μ₁ μ₂ ν : Measure Z} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν] {α : ℝ} (hα : 0 ≤ α)
    (hμ₁ : ENNReal.ofReal α • ν ≤ μ₁) (hμ₂ : ENNReal.ofReal α • ν ≤ μ₂)
    {h : Z → ℝ} (hh_above : BddAbove (Set.range h)) (hh_below : BddBelow (Set.range h))
    (hh₁ : Integrable h μ₁) (hh₂ : Integrable h μ₂) :
    |∫ z, h z ∂μ₁ - ∫ z, h z ∂μ₂| ≤ (1 - α) * spanSeminorm h :=
  abs_sub_le_iff.mpr
    ⟨integral_sub_integral_le_one_sub_mul_spanSeminorm hα hμ₁ hμ₂ hh_above hh_below hh₁ hh₂,
      integral_sub_integral_le_one_sub_mul_spanSeminorm hα hμ₂ hμ₁ hh_above hh_below hh₂ hh₁⟩

private lemma stateActionBellmanOp_sub_le_integral_add {Z A : Type*} [MeasurableSpace Z]
    {U : Z → Set A} {k : Z → A → ℝ} {η : Z → A → Measure Z} {z : Z}
    (hUz : (U z).Nonempty) {Ck Cu Cv : ℝ} (hk : ∀ a ∈ U z, |k z a| ≤ Ck)
    (hη : ∀ a ∈ U z, IsProbabilityMeasure (η z a))
    {u v : Z → ℝ} (hu : ∀ z', |u z'| ≤ Cu) (hv : ∀ z', |v z'| ≤ Cv)
    (hu_int : ∀ a ∈ U z, Integrable u (η z a)) (hv_int : ∀ a ∈ U z, Integrable v (η z a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ U z,
      stateActionBellmanOp U k η u z - stateActionBellmanOp U k η v z ≤
        ∫ z', (u - v) z' ∂η z a + ε := by
  have hv_bdd := bddBelow_stateAction_image hk hη hv
  have hv_ne : ((fun a ↦ k z a + ∫ z', v z' ∂η z a) '' U z).Nonempty := hUz.image _
  obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ :=
    (csInf_lt_iff hv_bdd hv_ne).mp (lt_add_of_pos_right (stateActionBellmanOp U k η v z) hε)
  have hu_bdd := bddBelow_stateAction_image hk hη hu
  have hu_le := csInf_le hu_bdd ⟨a, ha, rfl⟩
  refine ⟨a, ha, ?_⟩
  have hsub : ∫ z', (u - v) z' ∂η z a = ∫ z', u z' ∂η z a - ∫ z', v z' ∂η z a :=
    integral_sub (hu_int a ha) (hv_int a ha)
  rw [stateActionBellmanOp_apply, stateActionBellmanOp_apply]
  rw [stateActionBellmanOp_apply] at hlt
  linarith

/-- Span-seminorm contraction of the relative Bellman operator under uniform transition
minorization:
$\mathrm{sp}(\mathcal{T}_{z_0} f - \mathcal{T}_{z_0} g) \le (1 - \alpha)\,\mathrm{sp}(f - g)$. -/
theorem spanSeminorm_relBellmanOp_sub_le {Z A : Type*} [MeasurableSpace Z]
    {U : Z → Set A} {k : Z → A → ℝ} {η : Z → A → Measure Z} {α : ℝ} {ν : Measure Z}
    (hU : ∀ z, (U z).Nonempty)
    {Ck : ℝ} (hk : ∀ z, ∀ a ∈ U z, |k z a| ≤ Ck)
    (hη : ∀ z, ∀ a ∈ U z, IsProbabilityMeasure (η z a))
    (hmin : IsMinorizedTransition U η α ν)
    (z₀ : Z) {f g : Z → ℝ} {Cf Cg : ℝ}
    (hf : ∀ z, |f z| ≤ Cf) (hg : ∀ z, |g z| ≤ Cg)
    (hf_int : ∀ z, ∀ a ∈ U z, Integrable f (η z a))
    (hg_int : ∀ z, ∀ a ∈ U z, Integrable g (η z a)) :
    spanSeminorm (relBellmanOp U k η z₀ f - relBellmanOp U k η z₀ g) ≤
      (1 - α) * spanSeminorm (f - g) := by
  let _ : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
  let _ : Nonempty Z := nonempty_of_isProbabilityMeasure ν
  have hfg_bdd : ∀ z, |(f - g) z| ≤ Cf + Cg := fun z ↦
    (abs_sub _ _).trans (add_le_add (hf z) (hg z))
  have hfg_above := bddAbove_range_of_abs_le hfg_bdd
  have hfg_below := bddBelow_range_of_abs_le hfg_bdd
  refine spanSeminorm_le_of_sub_le fun z₁ z₂ ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨a₁, ha₁, h1⟩ := stateActionBellmanOp_sub_le_integral_add (hU z₁) (hk z₁) (hη z₁) hf hg
    (hf_int z₁) (hg_int z₁) (half_pos hε)
  obtain ⟨a₂, ha₂, h2⟩ := stateActionBellmanOp_sub_le_integral_add (hU z₂) (hk z₂) (hη z₂) hg hf
    (hg_int z₂) (hf_int z₂) (half_pos hε)
  have hint_neg : ∫ z', (g - f) z' ∂η z₂ a₂ = -∫ z', (f - g) z' ∂η z₂ a₂ := by
    rw [← integral_neg]
    congr 1
    ext z'
    simp only [Pi.sub_apply, neg_sub]
  let _ : IsProbabilityMeasure (η z₁ a₁) := hη z₁ a₁ ha₁
  let _ : IsProbabilityMeasure (η z₂ a₂) := hη z₂ a₂ ha₂
  have hosc := integral_sub_integral_le_one_sub_mul_spanSeminorm hmin.alpha_nonneg
    (hmin.smul_le z₁ ha₁) (hmin.smul_le z₂ ha₂) hfg_above hfg_below
    ((hf_int z₁ a₁ ha₁).sub (hg_int z₁ a₁ ha₁))
    ((hf_int z₂ a₂ ha₂).sub (hg_int z₂ a₂ ha₂))
  simp only [Pi.sub_apply, relBellmanOp_apply]
  linarith

private lemma iterate_relBellmanOp_bdd {Z A : Type*} [MeasurableSpace Z]
    {U : Z → Set A} {k : Z → A → ℝ} {η : Z → A → Measure Z}
    (hU : ∀ z, (U z).Nonempty) {Ck : ℝ} (hk : ∀ z, ∀ a ∈ U z, |k z a| ≤ Ck)
    (hη : ∀ z, ∀ a ∈ U z, IsProbabilityMeasure (η z a))
    (z₀ : Z) {v₀ : Z → ℝ} {C₀ : ℝ} (hv₀ : ∀ z, |v₀ z| ≤ C₀) (n : ℕ) :
    ∃ B : ℝ, ∀ z, |((relBellmanOp U k η z₀)^[n] v₀) z| ≤ B := by
  induction n with
  | zero => exact ⟨C₀, hv₀⟩
  | succ n ih =>
    obtain ⟨Bn, hBn⟩ := ih
    refine ⟨2 * (Ck + Bn), fun z ↦ ?_⟩
    rw [Function.iterate_succ_apply']
    exact abs_relBellmanOp_le hU hk hη hBn z

/-- Uniform geometric convergence of relative value iteration and existence of an integrable
solution to the average-cost optimality equation (ACOE) under positive uniform transition
minorization $\alpha > 0$. -/
theorem exists_relBellmanOp_fixedPt_of_iterates {Z A : Type*} [MeasurableSpace Z]
    {U : Z → Set A} {k : Z → A → ℝ} {η : Z → A → Measure Z} {α : ℝ} {ν : Measure Z}
    (hU : ∀ z, (U z).Nonempty)
    {Ck : ℝ} (hk : ∀ z, ∀ a ∈ U z, |k z a| ≤ Ck)
    (hη : ∀ z, ∀ a ∈ U z, IsProbabilityMeasure (η z a))
    (hmin : IsMinorizedTransition U η α ν)
    (hα : 0 < α)
    (z₀ : Z) {v₀ : Z → ℝ} {C₀ : ℝ} (hv₀ : ∀ z, |v₀ z| ≤ C₀)
    (h_int : ∀ n z, ∀ a ∈ U z, Integrable ((relBellmanOp U k η z₀)^[n] v₀) (η z a)) :
    ∃ h : Z → ℝ,
      (∃ B : ℝ, ∀ z, |h z| ≤ B) ∧
      h z₀ = 0 ∧
      (∀ z, ∀ a ∈ U z, Integrable h (η z a)) ∧
      Integrable h ν ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ n z, |(relBellmanOp U k η z₀)^[n] v₀ z - h z| ≤ C * (1 - α) ^ n) ∧
      TendstoUniformly (fun n ↦ (relBellmanOp U k η z₀)^[n] v₀) h atTop ∧
      ∀ z, stateActionBellmanOp U k η h z₀ + h z = stateActionBellmanOp U k η h z := by
  let _ : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
  let _ : Nonempty Z := nonempty_of_isProbabilityMeasure ν
  let T := relBellmanOp U k η z₀
  let v : ℕ → Z → ℝ := fun n ↦ T^[n] v₀
  have hv_bdd : ∀ n, ∃ Bn : ℝ, ∀ z, |v n z| ≤ Bn :=
    iterate_relBellmanOp_bdd hU hk hη z₀ hv₀
  have hα_le : α ≤ 1 := hmin.alpha_le_one (hU z₀) (hη z₀)
  have h1α_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have h1α_lt : 1 - α < 1 := sub_lt_self 1 hα
  have hspan_step : ∀ n : ℕ, spanSeminorm (v (n + 1) - v n) ≤
      (1 - α) ^ n * spanSeminorm (v 1 - v 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨Bn1, hBn1⟩ := hv_bdd (n + 1)
      obtain ⟨Bn, hBn⟩ := hv_bdd n
      have hsub : v (n + 2) - v (n + 1) = T (v (n + 1)) - T (v n) := by
        simp only [v, Function.iterate_succ_apply']
      rw [hsub, pow_succ', mul_assoc]
      exact (spanSeminorm_relBellmanOp_sub_le hU hk hη hmin z₀ hBn1 hBn (h_int (n + 1))
        (h_int n)).trans (mul_le_mul_of_nonneg_left ih h1α_nonneg)
  have hv_z0 : ∀ n : ℕ, v (n + 1) z₀ = 0 := fun n ↦ by
    simp only [v, Function.iterate_succ_apply', T, relBellmanOp_ref_eq_zero]
  have hdist_step : ∀ (z : Z) (n : ℕ), dist (v (n + 1) z) (v (n + 2) z) ≤
      ((1 - α) * spanSeminorm (v 1 - v 0)) * (1 - α) ^ n := by
    intro z n
    obtain ⟨Bn2, hBn2⟩ := hv_bdd (n + 2)
    obtain ⟨Bn1, hBn1⟩ := hv_bdd (n + 1)
    have hdiff_bdd : ∀ y, |(v (n + 2) - v (n + 1)) y| ≤ Bn2 + Bn1 := fun y ↦
      (abs_sub _ _).trans (add_le_add (hBn2 y) (hBn1 y))
    rw [Real.dist_eq, abs_sub_comm]
    calc
      |v (n + 2) z - v (n + 1) z| ≤ spanSeminorm (v (n + 2) - v (n + 1)) :=
        abs_sub_le_spanSeminorm_of_eval_eq (bddAbove_range_of_abs_le hdiff_bdd)
          (bddBelow_range_of_abs_le hdiff_bdd) (by rw [hv_z0 (n + 1), hv_z0 n]) z
      _ ≤ (1 - α) ^ (n + 1) * spanSeminorm (v 1 - v 0) := hspan_step (n + 1)
      _ = ((1 - α) * spanSeminorm (v 1 - v 0)) * (1 - α) ^ n := by rw [pow_succ']; ring
  have hcauchy : ∀ z : Z, CauchySeq (fun n : ℕ ↦ v (n + 1) z) := fun z ↦
    cauchySeq_of_le_geometric (1 - α) ((1 - α) * spanSeminorm (v 1 - v 0)) h1α_lt
      (hdist_step z)
  have hlim_ex : ∀ z : Z, ∃ y : ℝ, Tendsto (fun n : ℕ ↦ v (n + 1) z) atTop (𝓝 y) := fun z ↦
    cauchySeq_tendsto_of_complete (hcauchy z)
  choose h hh_lim using hlim_ex
  have hh_lim0 : ∀ z : Z, Tendsto (fun n : ℕ ↦ v n z) atTop (𝓝 (h z)) := fun z ↦
    (tendsto_add_atTop_iff_nat 1).mp (hh_lim z)
  let D : ℝ := spanSeminorm (v 1 - v 0) / α
  have hspan10_nonneg : 0 ≤ spanSeminorm (v 1 - v 0) := by
    obtain ⟨B1, hB1⟩ := hv_bdd 1
    have h10 : ∀ y, |(v 1 - v 0) y| ≤ B1 + C₀ := fun y ↦
      (abs_sub _ _).trans (add_le_add (hB1 y) (hv₀ y))
    exact spanSeminorm_nonneg (bddAbove_range_of_abs_le h10) (bddBelow_range_of_abs_le h10)
  have hD_nonneg : 0 ≤ D := div_nonneg hspan10_nonneg hα.le
  have hsucc_bound : ∀ (n : ℕ) (z : Z), |v (n + 1) z - h z| ≤ D * (1 - α) ^ (n + 1) := by
    intro n z
    have hdl := dist_le_of_le_geometric_of_tendsto (1 - α)
      ((1 - α) * spanSeminorm (v 1 - v 0)) h1α_lt (hdist_step z) (hh_lim z) n
    rw [Real.dist_eq] at hdl
    refine hdl.trans_eq ?_
    have hden : 1 - (1 - α) = α := by ring
    rw [hden, pow_succ']
    dsimp only [D]
    ring
  have hv1_bound : ∀ z : Z, |v 1 z| ≤ 2 * (Ck + C₀) := fun z ↦ by
    change |T v₀ z| ≤ 2 * (Ck + C₀)
    exact abs_relBellmanOp_le hU hk hη hv₀ z
  let C : ℝ := max D (C₀ + 2 * (Ck + C₀) + D * (1 - α))
  have hC_nonneg : 0 ≤ C := hD_nonneg.trans (le_max_left _ _)
  have hgeom_bound : ∀ (n : ℕ) (z : Z), |v n z - h z| ≤ C * (1 - α) ^ n := by
    intro n z
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      have h01 := abs_sub_le (v 0 z) (v 1 z) (h z)
      have hv01 : |v 0 z - v 1 z| ≤ C₀ + 2 * (Ck + C₀) :=
        (abs_sub _ _).trans (add_le_add (hv₀ z) (hv1_bound z))
      have h1h := hsucc_bound 0 z
      rw [pow_one] at h1h
      exact (h01.trans (add_le_add hv01 h1h)).trans (le_max_right _ _)
    | succ n =>
      exact (hsucc_bound n z).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h1α_nonneg _))
  have hh_z0 : h z₀ = 0 := by
    have hconst0 : Tendsto (fun n : ℕ ↦ v (n + 1) z₀) atTop (𝓝 0) := by
      simpa only [hv_z0] using tendsto_const_nhds
    exact tendsto_nhds_unique (hh_lim z₀) hconst0
  let B : ℝ := C₀ + C
  have hh_bdd : ∀ z : Z, |h z| ≤ B := fun z ↦ by
    have h0 := hgeom_bound 0 z
    rw [pow_zero, mul_one, abs_sub_comm] at h0
    calc
      |h z| = |(h z - v 0 z) + v 0 z| := by ring_nf
      _ ≤ |h z - v 0 z| + |v 0 z| := abs_add_le _ _
      _ ≤ C + C₀ := add_le_add h0 (hv₀ z)
      _ = B := add_comm C C₀
  have hunif : TendstoUniformly v h atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hpow0 : Tendsto (fun n : ℕ ↦ C * (1 - α) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one h1α_nonneg h1α_lt).const_mul C
    filter_upwards [(hpow0.eventually (gt_mem_nhds hε))] with n hn z
    rw [Real.dist_eq, abs_sub_comm]
    exact (hgeom_bound n z).trans_lt hn
  have hh_int_eta : ∀ z, ∀ a ∈ U z, Integrable h (η z a) := by
    intro z a ha
    let _ : IsProbabilityMeasure (η z a) := hη z a ha
    have haes : AEStronglyMeasurable h (η z a) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (h_int n z a ha).aestronglyMeasurable)
        (ae_of_all _ hh_lim0)
    exact Integrable.of_bound haes B
      (ae_of_all _ fun z' ↦ by simpa only [Real.norm_eq_abs] using hh_bdd z')
  have hh_int_nu : Integrable h ν := by
    obtain ⟨a₀, ha₀⟩ := hU z₀
    have h_ofReal_pos : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
    have hsmul_int : Integrable h (ENNReal.ofReal α • ν) :=
      (hh_int_eta z₀ a₀ ha₀).mono_measure (hmin.smul_le z₀ ha₀)
    have hnu_eq : ν = (ENNReal.ofReal α)⁻¹ • (ENNReal.ofReal α • ν) := by
      rw [smul_smul, ENNReal.inv_mul_cancel h_ofReal_pos ENNReal.ofReal_ne_top, one_smul]
    rw [hnu_eq]
    exact hsmul_int.smul_measure (ENNReal.inv_ne_top.mpr h_ofReal_pos)
  have hfp : ∀ z : Z, T h z = h z := by
    intro z
    have hTh_bdd : ∀ y, |T h y| ≤ 2 * (Ck + B) := abs_relBellmanOp_le hU hk hη hh_bdd
    have hzero : ∀ n : ℕ, |T h z - h z| ≤ 3 * C * (1 - α) ^ (n + 1) := by
      intro n
      obtain ⟨Bn, hBn⟩ := hv_bdd n
      obtain ⟨Bn1, hBn1⟩ := hv_bdd (n + 1)
      have hTh_sub_bdd : ∀ y, |(T h - v (n + 1)) y| ≤ 2 * (Ck + B) + Bn1 := fun y ↦
        (abs_sub _ _).trans (add_le_add (hTh_bdd y) (hBn1 y))
      have hTh_z0 : T h z₀ = v (n + 1) z₀ := by
        rw [hv_z0 n]; exact relBellmanOp_ref_eq_zero U k η z₀ h
      have h1 : |T h z - v (n + 1) z| ≤ spanSeminorm (T h - v (n + 1)) :=
        abs_sub_le_spanSeminorm_of_eval_eq (bddAbove_range_of_abs_le hTh_sub_bdd)
          (bddBelow_range_of_abs_le hTh_sub_bdd) hTh_z0 z
      have h2 : spanSeminorm (T h - v (n + 1)) ≤ (1 - α) * spanSeminorm (h - v n) := by
        have hv_eq : v (n + 1) = T (v n) := Function.iterate_succ_apply' T n v₀
        rw [hv_eq]
        exact spanSeminorm_relBellmanOp_sub_le hU hk hη hmin z₀ hh_bdd hBn hh_int_eta (h_int n)
      have h3 : spanSeminorm (h - v n) ≤ 2 * (C * (1 - α) ^ n) :=
        spanSeminorm_le_two_mul_bound fun y ↦ by
          simpa only [Pi.sub_apply, abs_sub_comm] using hgeom_bound n y
      have h4 : |T h z - v (n + 1) z| ≤ 2 * C * (1 - α) ^ (n + 1) := by
        calc
          |T h z - v (n + 1) z| ≤ (1 - α) * spanSeminorm (h - v n) := h1.trans h2
          _ ≤ (1 - α) * (2 * (C * (1 - α) ^ n)) := mul_le_mul_of_nonneg_left h3 h1α_nonneg
          _ = 2 * C * (1 - α) ^ (n + 1) := by rw [pow_succ']; ring
      calc
        |T h z - h z| ≤ |T h z - v (n + 1) z| + |v (n + 1) z - h z| := abs_sub_le _ _ _
        _ ≤ 2 * C * (1 - α) ^ (n + 1) + C * (1 - α) ^ (n + 1) :=
          add_le_add h4 (hgeom_bound (n + 1) z)
        _ = 3 * C * (1 - α) ^ (n + 1) := by ring
    have hpow_lim : Tendsto (fun n : ℕ ↦ 3 * C * (1 - α) ^ (n + 1)) atTop (𝓝 0) := by
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one h1α_nonneg h1α_lt).comp
        (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, mul_zero] using hp.const_mul (3 * C)
    have hle0 : |T h z - h z| ≤ 0 := ge_of_tendsto hpow_lim (Eventually.of_forall hzero)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  refine ⟨h, ⟨B, hh_bdd⟩, hh_z0, hh_int_eta, hh_int_nu, ⟨C, hC_nonneg, hgeom_bound⟩, hunif, ?_⟩
  intro z
  have hz := hfp z
  dsimp only [T] at hz
  rw [relBellmanOp_apply] at hz
  linarith

/-- Companion convergence theorem under `NullMeasurable` iterates: when each iterate of the
relative Bellman operator is `NullMeasurable` with respect to every transition measure $\eta(z, a)$,
boundedness supplies integrability of every iterate and of the uniform limit $h$ (both `Integrable`
and `NullMeasurable` with respect to $\eta(z, a)$ and $\nu$), yielding geometric convergence and
an ACOE solution. -/
theorem exists_relBellmanOp_fixedPt_of_nullMeasurable {Z A : Type*} [MeasurableSpace Z]
    {U : Z → Set A} {k : Z → A → ℝ} {η : Z → A → Measure Z} {α : ℝ} {ν : Measure Z}
    (hU : ∀ z, (U z).Nonempty)
    {Ck : ℝ} (hk : ∀ z, ∀ a ∈ U z, |k z a| ≤ Ck)
    (hη : ∀ z, ∀ a ∈ U z, IsProbabilityMeasure (η z a))
    (hmin : IsMinorizedTransition U η α ν)
    (hα : 0 < α)
    (z₀ : Z) {v₀ : Z → ℝ} {C₀ : ℝ} (hv₀ : ∀ z, |v₀ z| ≤ C₀)
    (h_nm : ∀ n z, ∀ a ∈ U z, NullMeasurable ((relBellmanOp U k η z₀)^[n] v₀) (η z a)) :
    ∃ h : Z → ℝ,
      (∃ B : ℝ, ∀ z, |h z| ≤ B) ∧
      h z₀ = 0 ∧
      (∀ z, ∀ a ∈ U z, Integrable h (η z a)) ∧
      (∀ z, ∀ a ∈ U z, NullMeasurable h (η z a)) ∧
      Integrable h ν ∧
      NullMeasurable h ν ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ n z, |(relBellmanOp U k η z₀)^[n] v₀ z - h z| ≤ C * (1 - α) ^ n) ∧
      TendstoUniformly (fun n ↦ (relBellmanOp U k η z₀)^[n] v₀) h atTop ∧
      ∀ z, stateActionBellmanOp U k η h z₀ + h z = stateActionBellmanOp U k η h z := by
  have h_int : ∀ n z, ∀ a ∈ U z, Integrable ((relBellmanOp U k η z₀)^[n] v₀) (η z a) := by
    intro n z a ha
    obtain ⟨Bn, hBn⟩ := iterate_relBellmanOp_bdd hU hk hη z₀ hv₀ n
    let _ : IsProbabilityMeasure (η z a) := hη z a ha
    have haes : AEStronglyMeasurable ((relBellmanOp U k η z₀)^[n] v₀) (η z a) :=
      aestronglyMeasurable_iff_nullMeasurable_separable.mpr
        ⟨h_nm n z a ha, Set.univ, TopologicalSpace.isSeparable_univ_iff.mpr inferInstance,
          ae_of_all _ fun _ ↦ Set.mem_univ _⟩
    exact Integrable.of_bound haes Bn
      (ae_of_all _ fun z' ↦ by simpa only [Real.norm_eq_abs] using hBn z')
  obtain ⟨h, hB, hz0, hint_eta, hint_nu, hgeom, hunif, hacoe⟩ :=
    exists_relBellmanOp_fixedPt_of_iterates hU hk hη hmin hα z₀ hv₀ h_int
  refine ⟨h, hB, hz0, hint_eta,
    fun z a ha ↦ (hint_eta z a ha).aestronglyMeasurable.aemeasurable.nullMeasurable,
    hint_nu, hint_nu.aestronglyMeasurable.aemeasurable.nullMeasurable, hgeom, hunif, hacoe⟩

end MinorizationContraction

/-! ### 4. Positive and Negative Witnesses on `Bool` -/

section BoolWitnesses

open Filter MeasureTheory

/-- Concrete two-state, two-action transition kernel on `Bool` uniformly minorized by
`(1 / 2) • Measure.dirac false`. -/
noncomputable def boolMinorizedKernel (z a : Bool) : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac false +
    ENNReal.ofReal (1 / 2) • (if a then Measure.dirac true else Measure.dirac z)

/-- Concrete stage-cost function on `Bool × Bool` paired with
`ProbabilityTheory.boolMinorizedKernel`, having ACOE scalar gain `1` and bias
`z ↦ if z then 2 else 0`. -/
def boolMinorizedCost (z a : Bool) : ℝ :=
  if z then (if a then 2 else 3) else (if a then 3 else 1)

private lemma boolMinorizedKernel_isProbability (z a : Bool) :
    IsProbabilityMeasure (boolMinorizedKernel z a) := by
  refine ⟨?_⟩
  rw [boolMinorizedKernel, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
    smul_eq_mul, measure_univ, mul_one]
  have h1 : (if a then (Measure.dirac true : Measure Bool) else Measure.dirac z) Set.univ = 1 := by
    cases a <;> simp
  rw [h1, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma bool_integrable_of_isProbability {μ : Measure Bool} [IsProbabilityMeasure μ]
    (f : Bool → ℝ) : Integrable f μ :=
  Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable)
    (max |f false| |f true|)
    (ae_of_all _ fun z ↦ by
      cases z <;> simp only [Real.norm_eq_abs, le_max_iff, le_refl, true_or, or_true])

private lemma integral_boolMinorizedKernel (z a : Bool) (f : Bool → ℝ) :
    ∫ z', f z' ∂boolMinorizedKernel z a =
      (1 / 2) * f false + (1 / 2) * (if a then f true else f z) := by
  have hint1 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac false) :=
    (bool_integrable_of_isProbability f).smul_measure ENNReal.ofReal_ne_top
  have hprob2 : IsProbabilityMeasure
      (if a then (Measure.dirac true : Measure Bool) else Measure.dirac z) := by
    cases a <;> dsimp <;> infer_instance
  have hint2 : Integrable f (ENNReal.ofReal (1 / 2) •
      if a then (Measure.dirac true : Measure Bool) else Measure.dirac z) :=
    (bool_integrable_of_isProbability f).smul_measure ENNReal.ofReal_ne_top
  rw [boolMinorizedKernel, integral_add_measure hint1 hint2, integral_smul_measure,
    integral_smul_measure, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num)]
  cases a <;> simp

private lemma spanSeminorm_bool (u : Bool → ℝ) :
    spanSeminorm u = |u true - u false| := by
  rw [spanSeminorm_apply]
  have hr : Set.range u = {u false, u true} := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨b, rfl⟩; cases b <;> tauto
    · rintro (rfl | rfl)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  rw [hr, sSup_pair, sInf_pair]
  rcases le_total (u false) (u true) with h | h
  · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [sup_eq_left.mpr h, inf_eq_right.mpr h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

private lemma boolMinorized_image (v : Bool → ℝ) (z : Bool) :
    (fun a ↦ boolMinorizedCost z a + ∫ z', v z' ∂boolMinorizedKernel z a) '' Set.univ =
      {boolMinorizedCost z false + ∫ z', v z' ∂boolMinorizedKernel z false,
        boolMinorizedCost z true + ∫ z', v z' ∂boolMinorizedKernel z true} := by
  ext y
  simp only [Set.image_univ, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl⟩; cases a <;> tauto
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

private lemma not_isMinorized_bool_dirac {A : Type*} {U : Bool → Set A}
    {η : Bool → A → Measure Bool} {σ : Bool → Bool} (hσ : Function.Surjective σ)
    (hη : ∀ z, ∃ a ∈ U z, η z a = Measure.dirac (σ z))
    {α : ℝ} {ν : Measure Bool} (hα : 0 < α) :
    ¬ IsMinorizedTransition U η α ν := by
  intro hmin
  let _ : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
  obtain ⟨z₀, hz₀⟩ := hσ false
  obtain ⟨z₁, hz₁⟩ := hσ true
  obtain ⟨a₀, ha₀, hη₀⟩ := hη z₀
  obtain ⟨a₁, ha₁, hη₁⟩ := hη z₁
  have h1 := hmin.le_apply z₀ ha₀ (measurableSet_singleton true)
  have h2 := hmin.le_apply z₁ ha₁ (measurableSet_singleton false)
  rw [hη₀, hz₀, Measure.dirac_apply, Set.indicator_of_notMem (by simp)] at h1
  rw [hη₁, hz₁, Measure.dirac_apply, Set.indicator_of_notMem (by simp)] at h2
  have hsum : ENNReal.ofReal α * (ν {true} + ν {false}) ≤ 0 + 0 := by
    rw [mul_add]; exact add_le_add h1 h2
  have huniv : ({true} ∪ {false} : Set Bool) = Set.univ := by ext b; cases b <;> simp
  have hnu : ν {true} + ν {false} = 1 := by
    rw [← measure_union (by simp) (measurableSet_singleton false), huniv, measure_univ]
  rw [hnu, mul_one, add_zero] at hsum
  exact (ENNReal.ofReal_pos.mpr hα).not_ge hsum

/-- Positive witness on `Bool`: `boolMinorizedKernel` satisfies `IsMinorizedTransition` with
`α = 1 / 2 > 0` and reference law `Measure.dirac false`, contracts `spanSeminorm` by
`1 - α = 1 / 2`, attains equality `(1 / 2) * spanSeminorm (f - g) > 0` on a concrete pair, and
solves the ACOE with gain `1` and bias `z ↦ if z then 2 else 0`. -/
theorem exists_bool_minorized_span_contraction :
    IsMinorizedTransition (fun _ : Bool ↦ (Set.univ : Set Bool)) boolMinorizedKernel
      (1 / 2) (Measure.dirac false) ∧
    (∀ f g : Bool → ℝ,
      spanSeminorm (relBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost boolMinorizedKernel false f -
        relBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost boolMinorizedKernel false g) ≤
        (1 / 2) * spanSeminorm (f - g)) ∧
    (∃ f g : Bool → ℝ,
      spanSeminorm (f - g) = 1 ∧
      spanSeminorm (relBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost boolMinorizedKernel false f -
        relBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost boolMinorizedKernel false g) =
        (1 / 2) * spanSeminorm (f - g)) ∧
    (let h : Bool → ℝ := fun z ↦ if z then 2 else 0
     h false = 0 ∧
     stateActionBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost boolMinorizedKernel h false = 1 ∧
     ∀ z : Bool, 1 + h z =
       stateActionBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost boolMinorizedKernel h z) := by
  have hmin : IsMinorizedTransition (fun _ : Bool ↦ (Set.univ : Set Bool)) boolMinorizedKernel
      (1 / 2) (Measure.dirac false) := by
    refine ⟨by norm_num, inferInstance, fun z a _ B _ ↦ ?_⟩
    rw [boolMinorizedKernel, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    exact le_self_add
  have hcontr : ∀ f g : Bool → ℝ,
      spanSeminorm (relBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost boolMinorizedKernel false f -
        relBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost boolMinorizedKernel false g) ≤
        (1 / 2) * spanSeminorm (f - g) := by
    intro f g
    have hf : ∀ z, |f z| ≤ max |f false| |f true| := fun z ↦ by cases z <;> simp
    have hg : ∀ z, |g z| ≤ max |g false| |g true| := fun z ↦ by cases z <;> simp
    have hk : ∀ z, ∀ a ∈ (Set.univ : Set Bool), |boolMinorizedCost z a| ≤ 3 := fun z a _ ↦ by
      cases z <;> cases a <;> simp [boolMinorizedCost]
      norm_num
    have hη : ∀ z, ∀ a ∈ (Set.univ : Set Bool),
        IsProbabilityMeasure (boolMinorizedKernel z a) :=
      fun z a _ ↦ boolMinorizedKernel_isProbability z a
    have h_int : ∀ (v : Bool → ℝ) z, ∀ a ∈ (Set.univ : Set Bool),
        Integrable v (boolMinorizedKernel z a) := fun v z a _ ↦
      let _ := boolMinorizedKernel_isProbability z a
      bool_integrable_of_isProbability v
    have hle := spanSeminorm_relBellmanOp_sub_le (fun _ ↦ Set.univ_nonempty) hk hη hmin false
      hf hg (h_int f) (h_int g)
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hle
  have hpair : ∃ f g : Bool → ℝ,
      spanSeminorm (f - g) = 1 ∧
      spanSeminorm (relBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost boolMinorizedKernel false f -
        relBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost boolMinorizedKernel false g) =
        (1 / 2) * spanSeminorm (f - g) := by
    let f : Bool → ℝ := fun _ ↦ 0
    let g : Bool → ℝ := fun z ↦ if z then 1 else 0
    have hTf : ∀ z, stateActionBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost
        boolMinorizedKernel f z = if z then 2 else 1 := fun z ↦ by
      rw [stateActionBellmanOp_apply, boolMinorized_image, sInf_pair]
      cases z <;> simp [f, boolMinorizedCost]
      norm_num
    have hTg : ∀ z, stateActionBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost
        boolMinorizedKernel g z = if z then 5 / 2 else 1 := fun z ↦ by
      rw [stateActionBellmanOp_apply, boolMinorized_image, sInf_pair]
      cases z <;> simp [g, boolMinorizedCost, integral_boolMinorizedKernel] <;> norm_num
    refine ⟨f, g, ?_, ?_⟩
    · rw [spanSeminorm_bool]
      simp [f, g]
    · rw [spanSeminorm_bool, spanSeminorm_bool]
      simp only [Pi.sub_apply, relBellmanOp_apply, hTf, hTg]
      simp [f, g]
      norm_num
  refine ⟨hmin, hcontr, hpair, ?_⟩
  dsimp only
  have hTh : ∀ z : Bool, stateActionBellmanOp (fun _ ↦ Set.univ) boolMinorizedCost
      boolMinorizedKernel (fun z' ↦ if z' then 2 else 0) z = if z then 3 else 1 := fun z ↦ by
    rw [stateActionBellmanOp_apply, boolMinorized_image, sInf_pair]
    cases z <;> simp [boolMinorizedCost, integral_boolMinorizedKernel]
    norm_num
  refine ⟨rfl, by simpa using hTh false, fun z ↦ ?_⟩
  rw [hTh z]
  cases z <;> norm_num

/-- Negative witness (deterministic swap on `Bool`): the swap kernel `η z _ := Measure.dirac (!z)`
with zero costs fails `IsMinorizedTransition` for every `α > 0` and probability measure `ν`, does
not contract `spanSeminorm` for any factor `< 1`, and produces period-2 non-convergent relative
value iterates. -/
theorem exists_bool_nonminorized_swap_noncontractive :
    let U : Bool → Set Unit := fun _ ↦ Set.univ
    let k : Bool → Unit → ℝ := fun _ _ ↦ 0
    let η : Bool → Unit → Measure Bool := fun z _ ↦ Measure.dirac (!z)
    (∀ (α : ℝ) (ν : Measure Bool), 0 < α → ¬ IsMinorizedTransition U η α ν) ∧
    (∃ f g : Bool → ℝ, spanSeminorm (f - g) = 1 ∧
      spanSeminorm (relBellmanOp U k η false f - relBellmanOp U k η false g) =
        spanSeminorm (f - g)) ∧
    (let v₀ : Bool → ℝ := fun z ↦ if z then 1 else 0
     ∀ n : ℕ,
       ((relBellmanOp U k η false)^[2 * n] v₀) true = 1 ∧
       ((relBellmanOp U k η false)^[2 * n + 1] v₀) true = -1) := by
  dsimp only
  let U : Bool → Set Unit := fun _ ↦ Set.univ
  let k : Bool → Unit → ℝ := fun _ _ ↦ 0
  let η : Bool → Unit → Measure Bool := fun z _ ↦ Measure.dirac (!z)
  have hT : ∀ (v : Bool → ℝ) (z : Bool),
      relBellmanOp U k η false v z = v (!z) - v true := by
    intro v z
    have himg : ∀ y : Bool,
        (fun a : Unit ↦ k y a + ∫ z', v z' ∂η y a) '' U y = {v (!y)} := by
      intro y
      ext w
      simp only [U, k, η, Set.image_univ, Set.mem_range, Set.mem_singleton_iff, zero_add,
        integral_dirac]
      exact ⟨fun ⟨_, hw⟩ ↦ hw.symm, fun hw ↦ ⟨(), hw.symm⟩⟩
    rw [relBellmanOp_apply, stateActionBellmanOp_apply, stateActionBellmanOp_apply,
      himg z, himg false, csInf_singleton, csInf_singleton]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro α ν hα
    exact not_isMinorized_bool_dirac (fun b ↦ ⟨!b, Bool.not_not b⟩)
      (fun z ↦ ⟨(), Set.mem_univ (), rfl⟩) hα
  · refine ⟨fun _ ↦ 0, fun z ↦ if z then 1 else 0, ?_, ?_⟩
    · rw [spanSeminorm_bool]; simp
    · rw [spanSeminorm_bool, spanSeminorm_bool]
      simp only [Pi.sub_apply]
      rw [hT, hT, hT, hT]
      norm_num
  · intro n
    let T := relBellmanOp U k η false
    let v₀ : Bool → ℝ := fun z ↦ if z then 1 else 0
    have hperiod : ∀ m : ℕ, T^[2 * m] v₀ = v₀ ∧
        T^[2 * m + 1] v₀ = fun z ↦ if z then -1 else 0 := by
      intro m
      induction m with
      | zero =>
        refine ⟨rfl, funext fun z ↦ ?_⟩
        rw [Nat.mul_zero, zero_add, Function.iterate_one]
        dsimp only [T]; rw [hT]
        cases z <;> simp [v₀]
      | succ m ih =>
        have hstep1 : T^[2 * (m + 1)] v₀ = T (T^[2 * m + 1] v₀) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply']
        have hstep2 : T^[2 * (m + 1) + 1] v₀ = T (T^[2 * (m + 1)] v₀) :=
          Function.iterate_succ_apply' T (2 * (m + 1)) v₀
        have heven : T^[2 * (m + 1)] v₀ = v₀ := by
          rw [hstep1, ih.2]
          ext z
          dsimp only [T]; rw [hT]
          cases z <;> simp [v₀]
        refine ⟨heven, ?_⟩
        rw [hstep2, heven]
        ext z
        dsimp only [T]; rw [hT]
        cases z <;> simp [v₀]
    exact ⟨congrFun (hperiod n).1 true, congrFun (hperiod n).2 true⟩

/-- Negative witness (deterministic identity on `Bool`): the identity kernel
`η z _ := Measure.dirac z` with zero costs fails `IsMinorizedTransition` for every `α > 0` and
probability measure `ν`, and leaves `relBellmanOp` as a span-preserving projection. -/
theorem exists_bool_nonminorized_id_noncontractive :
    let U : Bool → Set Unit := fun _ ↦ Set.univ
    let k : Bool → Unit → ℝ := fun _ _ ↦ 0
    let η : Bool → Unit → Measure Bool := fun z _ ↦ Measure.dirac z
    (∀ (α : ℝ) (ν : Measure Bool), 0 < α → ¬ IsMinorizedTransition U η α ν) ∧
    (∃ f g : Bool → ℝ, spanSeminorm (f - g) = 1 ∧
      spanSeminorm (relBellmanOp U k η false f - relBellmanOp U k η false g) =
        spanSeminorm (f - g)) := by
  dsimp only
  let U : Bool → Set Unit := fun _ ↦ Set.univ
  let k : Bool → Unit → ℝ := fun _ _ ↦ 0
  let η : Bool → Unit → Measure Bool := fun z _ ↦ Measure.dirac z
  have hT : ∀ (v : Bool → ℝ) (z : Bool),
      relBellmanOp U k η false v z = v z - v false := by
    intro v z
    have himg : ∀ y : Bool,
        (fun a : Unit ↦ k y a + ∫ z', v z' ∂η y a) '' U y = {v y} := by
      intro y
      ext w
      simp only [U, k, η, Set.image_univ, Set.mem_range, Set.mem_singleton_iff, zero_add,
        integral_dirac]
      exact ⟨fun ⟨_, hw⟩ ↦ hw.symm, fun hw ↦ ⟨(), hw.symm⟩⟩
    rw [relBellmanOp_apply, stateActionBellmanOp_apply, stateActionBellmanOp_apply,
      himg z, himg false, csInf_singleton, csInf_singleton]
  refine ⟨?_, ?_⟩
  · intro α ν hα
    exact not_isMinorized_bool_dirac Function.surjective_id
      (fun z ↦ ⟨(), Set.mem_univ (), rfl⟩) hα
  · refine ⟨fun _ ↦ 0, fun z ↦ if z then 1 else 0, ?_, ?_⟩
    · rw [spanSeminorm_bool]; simp
    · rw [spanSeminorm_bool, spanSeminorm_bool]
      simp only [Pi.sub_apply]
      rw [hT, hT, hT, hT]
      norm_num

end BoolWitnesses

end ProbabilityTheory
