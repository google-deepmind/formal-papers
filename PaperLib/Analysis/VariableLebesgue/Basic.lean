/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VariableLebesgue.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Variable Exponent Calculus, Maximal Rescaling, Base Cases, and Endpoint Sharpness

Standard Lean axioms structural foundations, nontrivial base cases, and endpoint sharpness
counterexamples for
variable exponent Lebesgue spaces $L^{q(\cdot)}(\mathbb{R}^n)$ and the maximal-boundedness class
$\mathscr{B}(\mathbb{R}^n)$:

- **Conjugate and rescaling exponent calculus**: pointwise and global involution $(q')' = q$,
  closure of $\mathscr{P}(\mathbb{R}^n)$ under Hölder conjugation and division by
  $p_0 \in (0, p_-)$, and exact global extremum formulas $q'_- = q_+ / (q_+ - 1)$ and
  $q'_+ = q_- / (q_- - 1)$.
- **Luxemburg norm calculus**: monotonicity, almost-everywhere congruence, positive homogeneity,
  power homogeneity $\|g^s\|_{L^{q(\cdot)}(\Omega)} = \|g\|_{L^{s q(\cdot)}(\Omega)}^s$ ($s > 0$),
  explicit constant-exponent identification $\|g\|_{L^c(\Omega)} = (\int_\Omega g^c)^{1/c}$, and
  equivalence of $\mathscr{B}(\mathbb{R}^n)$ between extended nonnegative functions and real-valued
  elements of $L^{q(\cdot)}(\mathbb{R}^n)$.
- **Measurable lower-envelope reduction, cube Jensen inequality, and power-rescaling closure**:
  existence of a Borel measurable minorant $h \le g$ satisfying $M h = M g$ everywhere, Jensen's
  power inequality $(\mathrm{Avg}_Q g)^{p_0} \le \mathrm{Avg}_Q(g^{p_0})$ for $p_0 \ge 1$, and the
  unconditional rescaling implication $p / p_0 \in \mathscr{B}(\mathbb{R}^n) \implies
  p \in \mathscr{B}(\mathbb{R}^n)$ ($p_0 > 1$).
- **Nontrivial base cases (under standard Lean axioms)**:
  1. Dimension $n = 0$: `memClassB_zero_dim` and the complete four-way equivalence
     `memClassB_zero_dim_tfae`.
  2. Constant exponents $c > 1$ in arbitrary dimension $n$: weak-$(1, 1)$ Vitali inequality,
     strong-$L^c$ Marcinkiewicz interpolation, `memClassB_const`, `memClassB_conjExponent_const`,
     and `exists_div_memClassB_const`.
- **Endpoint sharpness counterexamples (under standard Lean axioms)**:
  1. Lower endpoint $p_- = 1$ ($n \ge 1$): divergence of
     $\|M \mathds{1}_{Q_0}\|_{L^1(\mathbb{R}^n)}$
     (`lintegral_hardyLittlewoodMaximalENNReal_unit_indicator_eq_top`), refutation of any strong
     $(1, 1)$ Luxemburg norm bound (`not_exists_hardyLittlewoodMaximal_bound_const_one`), and
     `not_memClassB_const_one`.
  2. Upper endpoint $p_+ = \infty$ ($n \ge 1$): for $p(x) = 2 + \|x\|$, `expInfUniv p = 2 > 1`
     while `¬ BddAbove (Set.range p)`, `¬ MemP p`, and the conjugate exponent degenerates to
     `expInfUniv (conjExponent p) = 1` (`not_memP_conjExponent_two_add_norm`,
     `not_memClassB_conjExponent_two_add_norm`).

## Main declarations

- `MeasureTheory.VariableLebesgue.conjExponent_conjExponent`,
  `MeasureTheory.VariableLebesgue.MemP.conjExponent`,
  `MeasureTheory.VariableLebesgue.expInfUniv_conjExponent`,
  `MeasureTheory.VariableLebesgue.expSupUniv_conjExponent`,
  `MeasureTheory.VariableLebesgue.MemP.div_const`,
  `MeasureTheory.VariableLebesgue.varLpNormENNReal_rpow`,
  `MeasureTheory.VariableLebesgue.varLpNormENNReal_const`.
- `MeasureTheory.VariableLebesgue.exists_measurable_le_maximal_eq`,
  `MeasureTheory.VariableLebesgue.cubeAverageENNReal_rpow_le`,
  `MeasureTheory.VariableLebesgue.memClassB_of_div_memClassB`,
  `MeasureTheory.VariableLebesgue.memClassB_div_of_le`,
  `MeasureTheory.VariableLebesgue.memClassB_iff_memVarLp`.
- `MeasureTheory.VariableLebesgue.memClassB_zero_dim`,
  `MeasureTheory.VariableLebesgue.memClassB_zero_dim_tfae`,
  `MeasureTheory.VariableLebesgue.weak_type_one_hardyLittlewoodMaximalENNReal`,
  `MeasureTheory.VariableLebesgue.lintegral_hardyLittlewoodMaximalENNReal_rpow_le`,
  `MeasureTheory.VariableLebesgue.memClassB_const`,
  `MeasureTheory.VariableLebesgue.memClassB_conjExponent_const`,
  `MeasureTheory.VariableLebesgue.exists_div_memClassB_const`.
- `MeasureTheory.VariableLebesgue.not_memClassB_const_one`,
  `MeasureTheory.VariableLebesgue.lintegral_hardyLittlewoodMaximalENNReal_unit_indicator_eq_top`,
  `MeasureTheory.VariableLebesgue.not_exists_hardyLittlewoodMaximal_bound_const_one`,
  `MeasureTheory.VariableLebesgue.not_bddAbove_range_two_add_norm`,
  `MeasureTheory.VariableLebesgue.not_memP_two_add_norm`,
  `MeasureTheory.VariableLebesgue.expInfUniv_conjExponent_two_add_norm`,
  `MeasureTheory.VariableLebesgue.not_memP_conjExponent_two_add_norm`,
  `MeasureTheory.VariableLebesgue.not_memClassB_conjExponent_two_add_norm`.
-/

@[expose] public section

namespace MeasureTheory.VariableLebesgue

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Conjugate and rescaling exponent calculus -/

section ExponentCalculus

variable {n : ℕ} {p q : EuclideanSpace ℝ (Fin n) → ℝ} {E : Set (EuclideanSpace ℝ (Fin n))}
  {x : EuclideanSpace ℝ (Fin n)}

/-- Reciprocal Hölder identity $\frac{1}{q(x)} + \frac{1}{q'(x)} = 1$ for
$q(x) \notin \{0, 1\}$. -/
lemma one_div_add_one_div_conjExponent (hq0 : q x ≠ 0) (hq1 : q x ≠ 1) :
    1 / q x + 1 / conjExponent q x = 1 := by
  have hsub : q x - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [conjExponent_apply]; field_simp; ring

/-- Pointwise involution $(q')'(x) = q(x)$ whenever $q(x) \ne 1$. -/
theorem conjExponent_conjExponent_apply (hq1 : q x ≠ 1) :
    conjExponent (conjExponent q) x = q x := by
  have hsub : q x - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h' : conjExponent q x - 1 = 1 / (q x - 1) := by
    rw [conjExponent_apply]; field_simp; ring
  rw [conjExponent_apply, h', conjExponent_apply]; field_simp

/-- Global involution $(q')' = q$ whenever $q(x) \ne 1$ everywhere. -/
theorem conjExponent_conjExponent (hq1 : ∀ y, q y ≠ 1) :
    conjExponent (conjExponent q) = q :=
  funext fun y ↦ conjExponent_conjExponent_apply (hq1 y)

/-- Pointwise strict inequality $q'(x) > 1$ whenever $q(x) > 1$. -/
lemma conjExponent_gt_one (hq : 1 < q x) : 1 < conjExponent q x := by
  rw [conjExponent_apply, one_lt_div (sub_pos.mpr hq)]; linarith

/-- Borel measurability of the pointwise conjugate exponent $q'$. -/
lemma conjExponent_measurable (hq : Measurable q) : Measurable (conjExponent q) :=
  hq.div (hq.sub measurable_const)

private lemma le_div_sub_one_comm {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    a ≤ b / (b - 1) ↔ b ≤ a / (a - 1) := by
  rw [le_div_iff₀ (sub_pos.mpr hb), le_div_iff₀ (sub_pos.mpr ha)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma div_sub_one_le_comm {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    b / (b - 1) ≤ a ↔ a / (a - 1) ≤ b := by
  rw [div_le_iff₀ (sub_pos.mpr hb), div_le_iff₀ (sub_pos.mpr ha)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma div_sub_one_antitoneOn : AntitoneOn (fun t : ℝ ↦ t / (t - 1)) (Set.Ioi 1) :=
  fun _ ha _ hb hab ↦ (div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)).mpr (by linarith)

/-- Inclusion $\mathscr{P}(\mathbb{R}^n) \subseteq \mathscr{P}_1(\mathbb{R}^n)$. -/
lemma MemP.memP1 (hq : MemP q) : MemP1 q := ⟨hq.1, hq.2.1.le, hq.2.2⟩

/-- Inclusion $\mathscr{P}_1(\mathbb{R}^n) \subseteq \mathscr{P}_0(\mathbb{R}^n)$. -/
lemma MemP1.memP0 (hq : MemP1 q) : MemP0 q := ⟨hq.1, zero_lt_one.trans_le hq.2.1, hq.2.2⟩

/-- Every exponent $q \in \mathscr{P}_0(\mathbb{R}^n)$ has bounded-below range. -/
lemma MemP0.bddBelow_range (hq : MemP0 q) : BddBelow (Set.range q) := by
  by_contra hnot
  linarith [hq.2.1, show expInfUniv q = 0 by
    rw [expInfUniv_eq_sInf_range, csInf_of_not_bddBelow hnot, Real.sInf_empty]]

/-- Pointwise lower bound $q_- \le q(x)$ for $q \in \mathscr{P}_0(\mathbb{R}^n)$. -/
lemma MemP0.expInfUniv_le (hq : MemP0 q) (x : EuclideanSpace ℝ (Fin n)) : expInfUniv q ≤ q x := by
  rw [expInfUniv_eq_sInf_range]; exact csInf_le hq.bddBelow_range ⟨x, rfl⟩

/-- Pointwise upper bound $q(x) \le q_+$ for $q \in \mathscr{P}_0(\mathbb{R}^n)$. -/
lemma MemP0.le_expSupUniv (hq : MemP0 q) (x : EuclideanSpace ℝ (Fin n)) : q x ≤ expSupUniv q := by
  rw [expSupUniv_eq_sSup_range]; exact le_csSup hq.2.2 ⟨x, rfl⟩

/-- Pointwise positivity $0 < q(x)$ for $q \in \mathscr{P}_0(\mathbb{R}^n)$. -/
lemma MemP0.pos (hq : MemP0 q) (x : EuclideanSpace ℝ (Fin n)) : 0 < q x :=
  hq.2.1.trans_le (hq.expInfUniv_le x)

/-- Positivity $0 < q_+$ for $q \in \mathscr{P}_0(\mathbb{R}^n)$. -/
lemma MemP0.expSupUniv_pos (hq : MemP0 q) : 0 < expSupUniv q :=
  (hq.pos 0).trans_le (hq.le_expSupUniv 0)

/-- Local lower bound $q_-(E) \le q(x)$ for $q \in \mathscr{P}_0(\mathbb{R}^n)$ and $x \in E$. -/
lemma MemP0.expInf_le (hq : MemP0 q) (hx : x ∈ E) : expInf q E ≤ q x := by
  rw [expInf_def]
  exact csInf_le ⟨expInfUniv q, by rintro _ ⟨y, _, rfl⟩; exact hq.expInfUniv_le y⟩ ⟨x, hx, rfl⟩

/-- Local upper bound $q(x) \le q_+(E)$ for $q \in \mathscr{P}_0(\mathbb{R}^n)$ and $x \in E$. -/
lemma MemP0.le_expSup (hq : MemP0 q) (hx : x ∈ E) : q x ≤ expSup q E := by
  rw [expSup_def]
  exact le_csSup ⟨expSupUniv q, by rintro _ ⟨y, _, rfl⟩; exact hq.le_expSupUniv y⟩ ⟨x, hx, rfl⟩

/-- Pointwise bound $1 \le q(x)$ for $q \in \mathscr{P}_1(\mathbb{R}^n)$. -/
lemma MemP1.one_le (hq : MemP1 q) (x : EuclideanSpace ℝ (Fin n)) : 1 ≤ q x :=
  hq.2.1.trans (hq.memP0.expInfUniv_le x)

/-- Pointwise strict bound $1 < q(x)$ for $q \in \mathscr{P}(\mathbb{R}^n)$. -/
lemma MemP.one_lt (hq : MemP q) (x : EuclideanSpace ℝ (Fin n)) : 1 < q x :=
  hq.2.1.trans_le (hq.memP1.memP0.expInfUniv_le x)

/-- Global involution $(q')' = q$ for $q \in \mathscr{P}(\mathbb{R}^n)$. -/
theorem MemP.conjExponent_conjExponent (hq : MemP q) :
    conjExponent (conjExponent q) = q :=
  VariableLebesgue.conjExponent_conjExponent fun y ↦ (hq.one_lt y).ne'

/-- Explicit uniform-bounds characterization of `MemP0`. -/
lemma memP0_iff_exists_bounds :
    MemP0 q ↔ Measurable q ∧ (∃ m > 0, ∀ y, m ≤ q y) ∧ (∃ M, ∀ y, q y ≤ M) :=
  ⟨fun hq ↦ ⟨hq.1, ⟨expInfUniv q, hq.2.1, hq.expInfUniv_le⟩, ⟨expSupUniv q, hq.le_expSupUniv⟩⟩,
   fun ⟨hm, ⟨m, hm0, hlo⟩, ⟨M, hhi⟩⟩ ↦ ⟨hm, hm0.trans_le (expInfUniv_eq_sInf_range q ▸
     le_csInf (Set.range_nonempty q) (by rintro _ ⟨y, rfl⟩; exact hlo y)),
     ⟨M, by rintro _ ⟨y, rfl⟩; exact hhi y⟩⟩⟩

/-- Explicit uniform-bounds characterization of `MemP1`. -/
lemma memP1_iff_exists_bounds :
    MemP1 q ↔ Measurable q ∧ (∀ y, 1 ≤ q y) ∧ (∃ M, ∀ y, q y ≤ M) :=
  ⟨fun hq ↦ ⟨hq.1, hq.one_le, ⟨expSupUniv q, hq.memP0.le_expSupUniv⟩⟩,
   fun ⟨hm, hlo, ⟨M, hhi⟩⟩ ↦ ⟨hm, expInfUniv_eq_sInf_range q ▸ le_csInf (Set.range_nonempty q)
     (by rintro _ ⟨y, rfl⟩; exact hlo y), ⟨M, by rintro _ ⟨y, rfl⟩; exact hhi y⟩⟩⟩

/-- Explicit uniform-bounds characterization of `MemP`. -/
lemma memP_iff_exists_bounds :
    MemP q ↔ Measurable q ∧ (∃ m > 1, ∀ y, m ≤ q y) ∧ (∃ M, ∀ y, q y ≤ M) :=
  ⟨fun hq ↦ ⟨hq.1, ⟨expInfUniv q, hq.2.1, hq.memP1.memP0.expInfUniv_le⟩,
    ⟨expSupUniv q, hq.memP1.memP0.le_expSupUniv⟩⟩,
   fun ⟨hm, ⟨m, hm1, hlo⟩, ⟨M, hhi⟩⟩ ↦ ⟨hm, hm1.trans_le (expInfUniv_eq_sInf_range q ▸
     le_csInf (Set.range_nonempty q) (by rintro _ ⟨y, rfl⟩; exact hlo y)),
     ⟨M, by rintro _ ⟨y, rfl⟩; exact hhi y⟩⟩⟩

/-- Positive scalar multiplication preserves $\mathscr{P}_0(\mathbb{R}^n)$. -/
lemma MemP0.const_mul (hq : MemP0 q) {s : ℝ} (hs : 0 < s) : MemP0 (fun y ↦ s * q y) :=
  memP0_iff_exists_bounds.mpr ⟨hq.1.const_mul s, ⟨s * expInfUniv q, mul_pos hs hq.2.1,
    fun y ↦ mul_le_mul_of_nonneg_left (hq.expInfUniv_le y) hs.le⟩,
    ⟨s * expSupUniv q, fun y ↦ mul_le_mul_of_nonneg_left (hq.le_expSupUniv y) hs.le⟩⟩

/-- Positive scalar division preserves $\mathscr{P}_0(\mathbb{R}^n)$. -/
lemma MemP0.div_const (hq : MemP0 q) {s : ℝ} (hs : 0 < s) : MemP0 (fun y ↦ q y / s) := by
  simpa [div_eq_inv_mul] using hq.const_mul (inv_pos.mpr hs)

/-- Scaling identity $(q / s)_- = q_- / s$ for $q \in \mathscr{P}_0(\mathbb{R}^n)$ and $s > 0$. -/
theorem expInfUniv_div_const (hq : MemP0 q) {s : ℝ} (hs : 0 < s) :
    expInfUniv (fun y ↦ q y / s) = expInfUniv q / s := by
  have hqs := hq.div_const hs
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hs, expInfUniv_eq_sInf_range q]
    refine le_csInf (Set.range_nonempty q) ?_
    rintro _ ⟨y, hy⟩
    rw [← hy]
    exact (le_div_iff₀ hs).mp (hqs.expInfUniv_le y)
  · rw [expInfUniv_eq_sInf_range (fun y ↦ q y / s)]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, hy⟩
    rw [← hy]
    exact div_le_div_of_nonneg_right (hq.expInfUniv_le y) hs.le

/-- Scaling identity $(q / s)_+ = q_+ / s$ for $q \in \mathscr{P}_0(\mathbb{R}^n)$ and $s > 0$. -/
theorem expSupUniv_div_const (hq : MemP0 q) {s : ℝ} (hs : 0 < s) :
    expSupUniv (fun y ↦ q y / s) = expSupUniv q / s := by
  have hqs := hq.div_const hs
  refine le_antisymm ?_ ?_
  · rw [expSupUniv_eq_sSup_range (fun y ↦ q y / s)]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, hy⟩
    rw [← hy]
    exact div_le_div_of_nonneg_right (hq.le_expSupUniv y) hs.le
  · rw [div_le_iff₀ hs, expSupUniv_eq_sSup_range q]
    refine csSup_le (Set.range_nonempty q) ?_
    rintro _ ⟨y, hy⟩
    rw [← hy]
    exact (div_le_iff₀ hs).mp (hqs.le_expSupUniv y)

/-- Rescaling closure: if $p \in \mathscr{P}(\mathbb{R}^n)$ and $0 < p_0 < p_-$, then
$p / p_0 \in \mathscr{P}(\mathbb{R}^n)$. -/
theorem MemP.div_const (hp : MemP p) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀_lt : p₀ < expInfUniv p) :
    MemP (fun y ↦ p y / p₀) :=
  memP_iff_exists_bounds.mpr ⟨hp.1.div_const p₀,
    ⟨expInfUniv p / p₀, (one_lt_div hp₀).mpr hp₀_lt,
      fun y ↦ div_le_div_of_nonneg_right (hp.memP1.memP0.expInfUniv_le y) hp₀.le⟩,
    ⟨expSupUniv p / p₀,
      fun y ↦ div_le_div_of_nonneg_right (hp.memP1.memP0.le_expSupUniv y) hp₀.le⟩⟩

/-- Upward rescaling closure: if $p_0 \ge 1$ and $p / p_0 \in \mathscr{P}(\mathbb{R}^n)$, then
$p \in \mathscr{P}(\mathbb{R}^n)$. -/
theorem MemP.of_div_const {p₀ : ℝ} (hp₀ : 1 ≤ p₀) (h : MemP (fun y ↦ p y / p₀)) : MemP p := by
  have hp₀0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  obtain ⟨hm, ⟨m, hm1, hlo⟩, ⟨M, hhi⟩⟩ := memP_iff_exists_bounds.mp h
  refine memP_iff_exists_bounds.mpr ⟨?_, ⟨p₀ * m, ?_, fun y ↦ ?_⟩, ⟨p₀ * M, fun y ↦ ?_⟩⟩
  · have heq : p = fun y ↦ p₀ * (p y / p₀) := funext fun y ↦ (mul_div_cancel₀ (p y) hp₀0.ne').symm
    rw [heq]; exact hm.const_mul p₀
  · nlinarith
  · linarith [(le_div_iff₀ hp₀0).mp (hlo y)]
  · linarith [(div_le_iff₀ hp₀0).mp (hhi y)]

/-- Closure of $\mathscr{P}(\mathbb{R}^n)$ under pointwise Hölder conjugation. -/
theorem MemP.conjExponent (hq : MemP q) : MemP (VariableLebesgue.conjExponent q) := by
  have hsup : 1 < expSupUniv q := (hq.one_lt 0).trans_le (hq.memP1.memP0.le_expSupUniv 0)
  exact memP_iff_exists_bounds.mpr ⟨conjExponent_measurable hq.1,
    ⟨expSupUniv q / (expSupUniv q - 1), (one_lt_div (sub_pos.mpr hsup)).mpr (by linarith),
      fun y ↦ div_sub_one_antitoneOn (hq.one_lt y) hsup (hq.memP1.memP0.le_expSupUniv y)⟩,
    ⟨expInfUniv q / (expInfUniv q - 1),
      fun y ↦ div_sub_one_antitoneOn hq.2.1 (hq.one_lt y) (hq.memP1.memP0.expInfUniv_le y)⟩⟩

/-- Global infimum of the conjugate exponent: for $q \in \mathscr{P}(\mathbb{R}^n)$,
$q'_- = \frac{q_+}{q_+ - 1}$. -/
theorem expInfUniv_conjExponent (hq : MemP q) :
    expInfUniv (conjExponent q) = expSupUniv q / (expSupUniv q - 1) := by
  have hsup : 1 < expSupUniv q := (hq.one_lt 0).trans_le (hq.memP1.memP0.le_expSupUniv 0)
  have hq' := hq.conjExponent
  refine le_antisymm ?_ (expInfUniv_eq_sInf_range _ ▸ le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨y, rfl⟩
    exact div_sub_one_antitoneOn (hq.one_lt y) hsup (hq.memP1.memP0.le_expSupUniv y)))
  rw [le_div_sub_one_comm hq'.2.1 hsup, expSupUniv_eq_sSup_range]
  refine csSup_le (Set.range_nonempty q) fun _ ⟨y, hy⟩ ↦ ?_
  rw [← hy, ← le_div_sub_one_comm hq'.2.1 (hq.one_lt y), ← conjExponent_apply]
  exact hq'.memP1.memP0.expInfUniv_le y

/-- Global supremum of the conjugate exponent: for $q \in \mathscr{P}(\mathbb{R}^n)$,
$q'_+ = \frac{q_-}{q_- - 1}$. -/
theorem expSupUniv_conjExponent (hq : MemP q) :
    expSupUniv (conjExponent q) = expInfUniv q / (expInfUniv q - 1) := by
  have hq' := hq.conjExponent
  have hgt1 : 1 < expSupUniv (conjExponent q) :=
    (hq'.one_lt 0).trans_le (hq'.memP1.memP0.le_expSupUniv 0)
  refine le_antisymm (expSupUniv_eq_sSup_range _ ▸ csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨y, rfl⟩
    exact div_sub_one_antitoneOn hq.2.1 (hq.one_lt y) (hq.memP1.memP0.expInfUniv_le y))) ?_
  rw [div_sub_one_le_comm hgt1 hq.2.1, expInfUniv_eq_sInf_range]
  refine le_csInf (Set.range_nonempty q) fun _ ⟨y, hy⟩ ↦ ?_
  rw [← hy, ← div_sub_one_le_comm hgt1 (hq.one_lt y), ← conjExponent_apply]
  exact hq'.memP1.memP0.le_expSupUniv y

end ExponentCalculus

/-! ### Variable modular and Luxemburg norm calculus -/

section LuxemburgCalculus

variable {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
  {Ω Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
  {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
  {g g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}

private lemma ennreal_le_of_forall_pos_le_add {a b : ℝ≥0∞} (hb : b ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ENNReal.ofReal ε) : a ≤ b := by
  have htop : ∀ ε : ℝ, b + ENNReal.ofReal ε ≠ ⊤ := fun _ ↦
    ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (htop 1) (h 1 one_pos)),
    ← ENNReal.ofReal_toReal hb]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hmono := ENNReal.toReal_mono (htop ε) (h ε hε)
  rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hmono

/-- Pointwise monotonicity of `varModular` when $q \ge 0$. -/
lemma varModular_mono (hq : ∀ x, 0 ≤ q x) (hfg : ∀ x, |f₁ x| ≤ |f₂ x|) :
    varModular q Ω f₁ ≤ varModular q Ω f₂ := by
  rw [varModular_def, varModular_def]
  exact lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hfg x)) (hq x)

/-- Almost-everywhere congruence of `varModular` on $\Omega$. -/
lemma varModular_congr_ae (hfg : f₁ =ᵐ[volume.restrict Ω] f₂) :
    varModular q Ω f₁ = varModular q Ω f₂ := by
  rw [varModular_def, varModular_def]
  exact lintegral_congr_ae (hfg.mono fun x hx ↦ by simp [hx])

/-- Upper bound for `varLpNorm` from an admissible `ℝ≥0∞` parameter $\eta$. -/
lemma varLpNorm_le_of_varModular_le_one {f : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ≥0∞}
    (hη0 : 0 < η) (hηtop : η < ⊤) (hmod : varModular q Ω (fun x ↦ f x / η.toReal) ≤ 1) :
    varLpNorm q Ω f ≤ η := by
  rw [varLpNorm_def]; exact sInf_le ⟨hη0, hηtop, hmod⟩

private lemma varLpNorm_le_ofReal {f : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ} (hη : 0 < η)
    (hmod : varModular q Ω (fun x ↦ f x / η) ≤ 1) : varLpNorm q Ω f ≤ ENNReal.ofReal η :=
  varLpNorm_le_of_varModular_le_one (ENNReal.ofReal_pos.mpr hη) ENNReal.ofReal_lt_top
    (by simpa [ENNReal.toReal_ofReal hη.le] using hmod)

@[simp]
lemma varLpNorm_zero (hq : ∀ x, 0 < q x) : varLpNorm q Ω 0 = 0 :=
  le_antisymm (ennreal_le_of_forall_pos_le_add ENNReal.zero_ne_top fun ε hε ↦ by
    rw [zero_add]; refine varLpNorm_le_ofReal hε ?_
    rw [show (fun x ↦ (0 : EuclideanSpace ℝ (Fin n) → ℝ) x / ε) = 0 by ext x; simp,
      varModular_zero hq]; exact zero_le_one) zero_le

/-- Pointwise monotonicity of `varModularENNReal` when $q \ge 0$. -/
lemma varModularENNReal_mono (hq : ∀ x, 0 ≤ q x) (hfg : ∀ x, g₁ x ≤ g₂ x) :
    varModularENNReal q Ω g₁ ≤ varModularENNReal q Ω g₂ := by
  rw [varModularENNReal_def, varModularENNReal_def]
  exact lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hfg x) (hq x)

/-- Domain monotonicity of `varModularENNReal`. -/
lemma varModularENNReal_mono_set (hΩ : Ω₁ ⊆ Ω₂) :
    varModularENNReal q Ω₁ g ≤ varModularENNReal q Ω₂ g := by
  rw [varModularENNReal_def, varModularENNReal_def]
  exact lintegral_mono' (Measure.restrict_mono hΩ le_rfl) le_rfl

/-- Almost-everywhere congruence of `varModularENNReal` on $\Omega$. -/
lemma varModularENNReal_congr_ae (hfg : g₁ =ᵐ[volume.restrict Ω] g₂) :
    varModularENNReal q Ω g₁ = varModularENNReal q Ω g₂ := by
  rw [varModularENNReal_def, varModularENNReal_def]
  exact lintegral_congr_ae (hfg.mono fun x hx ↦ by simp [hx])

/-- Upper bound for `varLpNormENNReal` from an admissible parameter $\eta \in (0, \infty)$. -/
lemma varLpNormENNReal_le_of_varModularENNReal_le_one {η : ℝ≥0∞} (hη0 : 0 < η)
    (hηtop : η < ⊤) (hmod : varModularENNReal q Ω (fun x ↦ g x / η) ≤ 1) :
    varLpNormENNReal q Ω g ≤ η := by
  rw [varLpNormENNReal_def]; exact sInf_le ⟨hη0, hηtop, hmod⟩

/-- Compatibility between `varLpNormENNReal` and `varLpNorm` on `ENNReal.ofReal |f x|`. -/
theorem varLpNormENNReal_ofReal_abs (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    varLpNormENNReal q Ω (fun x ↦ ENNReal.ofReal |f x|) = varLpNorm q Ω f := by
  rw [varLpNormENNReal_def, varLpNorm_def]; congr 1; ext η
  refine and_congr_right fun hη0 ↦ and_congr_right fun hηtop ↦ ?_
  have hηr := ENNReal.toReal_pos hη0.ne' hηtop.ne
  rw [varModularENNReal_def, varModular_def]
  simp_rw [show ∀ x, ENNReal.ofReal |f x| / η = ENNReal.ofReal |f x / η.toReal| from fun x ↦ by
    rw [abs_div, abs_of_pos hηr, ENNReal.ofReal_div_of_pos hηr, ENNReal.ofReal_toReal hηtop.ne]]

@[simp]
lemma varLpNormENNReal_zero (hq : ∀ x, 0 < q x) :
    varLpNormENNReal q Ω (fun _ ↦ 0) = 0 := by
  rw [show (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ≥0∞)) =
      fun x ↦ ENNReal.ofReal |(0 : EuclideanSpace ℝ (Fin n) → ℝ) x| by ext; simp,
    varLpNormENNReal_ofReal_abs, varLpNorm_zero hq]

/-- Pointwise monotonicity of `varLpNormENNReal` when $q \ge 0$. -/
theorem varLpNormENNReal_mono (hq : ∀ x, 0 ≤ q x) (hfg : ∀ x, g₁ x ≤ g₂ x) :
    varLpNormENNReal q Ω g₁ ≤ varLpNormENNReal q Ω g₂ := by
  rw [varLpNormENNReal_def, varLpNormENNReal_def]
  exact sInf_le_sInf fun η ⟨hη0, hηtop, hmod⟩ ↦ ⟨hη0, hηtop,
    (varModularENNReal_mono hq fun x ↦ ENNReal.div_le_div_right (hfg x) η).trans hmod⟩

/-- Domain monotonicity of `varLpNormENNReal`. -/
lemma varLpNormENNReal_mono_set (hΩ : Ω₁ ⊆ Ω₂) :
    varLpNormENNReal q Ω₁ g ≤ varLpNormENNReal q Ω₂ g := by
  rw [varLpNormENNReal_def, varLpNormENNReal_def]
  exact sInf_le_sInf fun _ ⟨hη0, hηtop, hmod⟩ ↦ ⟨hη0, hηtop,
    (varModularENNReal_mono_set hΩ).trans hmod⟩

/-- Almost-everywhere congruence of `varLpNormENNReal` on $\Omega$. -/
theorem varLpNormENNReal_congr_ae (hfg : g₁ =ᵐ[volume.restrict Ω] g₂) :
    varLpNormENNReal q Ω g₁ = varLpNormENNReal q Ω g₂ := by
  rw [varLpNormENNReal_def, varLpNormENNReal_def]; congr 1; ext η
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    rw [varModularENNReal_congr_ae (g₂ := fun x ↦ g₂ x / η) (hfg.mono fun x hx ↦ by simp [hx])]

private lemma le_sInf_mul {S : Set ℝ≥0∞} {a b : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ⊤)
    (h : ∀ ξ ∈ S, a ≤ ξ * b) : a ≤ sInf S * b :=
  (ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hbt)).mp <|
    le_sInf fun ξ hξ ↦ (ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl hbt)).mpr (h ξ hξ)

private lemma varLpNormENNReal_const_mul_le {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) :
    varLpNormENNReal q Ω (fun x ↦ c * g x) ≤ c * varLpNormENNReal q Ω g := by
  rw [varLpNormENNReal_def (g := g), mul_comm]
  refine le_sInf_mul hc0 hc fun ξ ⟨hξ0, hξtop, hmod⟩ ↦ mul_comm c ξ ▸
    varLpNormENNReal_le_of_varModularENNReal_le_one (ENNReal.mul_pos hc0 hξ0.ne')
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) hξtop) (by
        rw [varModularENNReal_def] at hmod ⊢
        refine hmod.trans_eq' (lintegral_congr fun x ↦ ?_)
        congr 1
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl hc0) (Or.inl hc), mul_comm c⁻¹ ξ⁻¹, mul_assoc,
          ← mul_assoc c⁻¹ c, ENNReal.inv_mul_cancel hc0 hc, one_mul])

/-- Positive homogeneity of `varLpNormENNReal` for finite scalars $c \in [0, \infty)$. -/
theorem varLpNormENNReal_const_mul (hq : ∀ x, 0 < q x) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    varLpNormENNReal q Ω (fun x ↦ c * g x) = c * varLpNormENNReal q Ω g := by
  by_cases hc0 : c = 0
  · subst hc0; simp [varLpNormENNReal_zero hq]
  · refine le_antisymm (varLpNormENNReal_const_mul_le hc0 hc) ?_
    have hinv := varLpNormENNReal_const_mul_le (q := q) (Ω := Ω) (g := fun x ↦ c * g x)
      (ENNReal.inv_ne_zero.mpr hc) (ENNReal.inv_ne_top.mpr hc0)
    rw [show (fun x ↦ c⁻¹ * (c * g x)) = g from funext fun x ↦ by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc, one_mul]] at hinv
    exact (mul_le_mul_right hinv c).trans_eq
      (by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul])

private lemma rpow_varLpNormENNReal_le {s : ℝ} (hs : 0 < s)
    (q : EuclideanSpace ℝ (Fin n) → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    varLpNormENNReal (fun x ↦ s * q x) Ω g ^ s ≤ varLpNormENNReal q Ω (fun x ↦ g x ^ s) := by
  rw [varLpNormENNReal_def (q := q)]
  exact le_sInf fun η ⟨hη0, hηtop, hmod⟩ ↦ (ENNReal.rpow_le_rpow
    (varLpNormENNReal_le_of_varModularENNReal_le_one (ENNReal.rpow_pos (p := 1 / s) hη0 hηtop.ne)
      (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hηtop.ne))
      (by
        rw [varModularENNReal_def] at hmod ⊢
        exact hmod.trans_eq' <| lintegral_congr fun x ↦ by
          rw [ENNReal.rpow_mul, ENNReal.div_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hs.ne', ENNReal.rpow_one])) hs.le).trans_eq
    (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one])

/-- Exponent power homogeneity:
$\|g^s\|_{L^{q(\cdot)}(\Omega)} = \|g\|_{L^{s q(\cdot)}(\Omega)}^s$ for $s > 0$. -/
theorem varLpNormENNReal_rpow {s : ℝ} (hs : 0 < s) :
    varLpNormENNReal q Ω (fun x ↦ g x ^ s) = varLpNormENNReal (fun x ↦ s * q x) Ω g ^ s := by
  refine le_antisymm ?_ (rpow_varLpNormENNReal_le hs q g)
  have h := rpow_varLpNormENNReal_le (Ω := Ω) (inv_pos.mpr hs) (fun x ↦ s * q x) (fun x ↦ g x ^ s)
  rw [show (fun x ↦ s⁻¹ * (s * q x)) = q from funext fun x ↦ inv_mul_cancel_left₀ hs.ne' (q x),
    show (fun x ↦ (g x ^ s) ^ s⁻¹) = g from funext fun x ↦ by
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]] at h
  exact (ENNReal.rpow_le_rpow h hs.le).trans_eq'
    (by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one])

/-- Explicit constant-exponent evaluation: for $c > 0$,
$\|g\|_{L^c(\Omega)} = (\int_\Omega g(x)^c\,dx)^{1/c}$. -/
theorem varLpNormENNReal_const {c : ℝ} (hc : 0 < c)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    varLpNormENNReal (fun _ ↦ c) Ω g = (∫⁻ x in Ω, g x ^ c) ^ (1 / c) := by
  set I : ℝ≥0∞ := ∫⁻ x in Ω, g x ^ c
  have hset : {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧
      varModularENNReal (fun _ ↦ c) Ω (fun x ↦ g x / η) ≤ 1} =
      {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ I ^ (1 / c) ≤ η} := by
    ext η; refine and_congr_right fun hη0 ↦ and_congr_right fun hηtop ↦ ?_
    have hmod_eq : varModularENNReal (fun _ ↦ c) Ω (fun x ↦ g x / η) = I * (η ^ c)⁻¹ := by
      rw [varModularENNReal_def]
      simp_rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hc.le, ENNReal.inv_rpow]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hη0 hηtop.ne).ne'),
        mul_comm]
    rw [hmod_eq, ← div_eq_mul_inv, ENNReal.div_le_iff (ENNReal.rpow_pos hη0 hηtop.ne).ne'
      (ENNReal.rpow_ne_top_of_nonneg hc.le hηtop.ne), one_mul]
    exact ⟨fun hle ↦ (ENNReal.rpow_le_rpow hle (one_div_nonneg.mpr hc.le)).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hc.ne', ENNReal.rpow_one]),
      fun hle ↦ (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hc.ne', ENNReal.rpow_one] :
        I = (I ^ (1 / c)) ^ c).trans_le (ENNReal.rpow_le_rpow hle hc.le)⟩
  rw [varLpNormENNReal_def, hset]; set a := I ^ (1 / c)
  refine le_antisymm ?_ (le_sInf fun _ hη ↦ hη.2.2)
  by_cases ha : a = ⊤
  · rw [ha]; exact le_top
  · exact ennreal_le_of_forall_pos_le_add ha fun ε hε ↦ sInf_le
      ⟨(ENNReal.ofReal_pos.mpr hε).trans_le le_add_self,
        ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr ha, ENNReal.ofReal_lt_top⟩, le_self_add⟩

/-- Explicit constant-exponent $L^1$ evaluation:
$\|g\|_{L^1(\Omega)} = \int_\Omega g(x)\,dx$. -/
@[simp]
theorem varLpNormENNReal_const_one (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    varLpNormENNReal (fun _ ↦ 1) Ω g = ∫⁻ x in Ω, g x := by
  simp [varLpNormENNReal_const zero_lt_one]

/-- For $q \in \mathscr{P}_0(\mathbb{R}^n)$ and a.e. strongly measurable $f$, membership
$f \in L^{q(\cdot)}(\Omega)$ is equivalent to $\|f\|_{L^{q(\cdot)}(\Omega)} < \infty$. -/
theorem memVarLp_iff_varLpNorm_lt_top {f : EuclideanSpace ℝ (Fin n) → ℝ} (hq : MemP0 q)
    (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    MemVarLp q Ω f ↔ varLpNorm q Ω f < ⊤ := by
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨_, η, hη, hmod⟩
    set M := varModular q Ω (fun x ↦ f x / η)
    set t : ℝ := max 1 (M.toReal ^ (1 / expInfUniv q))
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hpos_t : 0 < ENNReal.ofReal t ^ expInfUniv q :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht_pos) ENNReal.ofReal_ne_top
    refine (varLpNorm_le_ofReal (mul_pos ht_pos hη) ?_).trans_lt ENNReal.ofReal_lt_top
    calc varModular q Ω (fun x ↦ f x / (t * η))
      _ ≤ ∫⁻ x in Ω, (ENNReal.ofReal t ^ expInfUniv q)⁻¹ * ENNReal.ofReal |f x / η| ^ q x := by
          rw [varModular_def]
          exact lintegral_mono fun x ↦ by
            rw [show |f x / (t * η)| = t⁻¹ * |f x / η| by
                rw [mul_comm t η, ← div_div, div_eq_inv_mul, abs_mul, abs_inv, abs_of_pos ht_pos],
              ENNReal.ofReal_mul (inv_nonneg.mpr ht_pos.le),
              ENNReal.mul_rpow_of_nonneg _ _ (hq.pos x).le,
              ENNReal.ofReal_inv_of_pos ht_pos, ENNReal.inv_rpow]
            exact mul_le_mul_left (ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow_of_exponent_le
              (ENNReal.one_le_ofReal.mpr ht1) (hq.expInfUniv_le x))) _
      _ = (ENNReal.ofReal t ^ expInfUniv q)⁻¹ * M := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hpos_t.ne'), ← varModular_def]
      _ ≤ 1 := (mul_le_mul_right (by
            rw [← ENNReal.ofReal_toReal hmod.ne, ENNReal.ofReal_rpow_of_nonneg ht_pos.le hq.2.1.le]
            exact ENNReal.ofReal_le_ofReal ((by
              rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hq.2.1.ne',
                Real.rpow_one] : M.toReal = (M.toReal ^ (1 / expInfUniv q)) ^ expInfUniv q).trans_le
              (Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _)
                (le_max_right _ _) hq.2.1.le))) _).trans_eq (ENNReal.inv_mul_cancel hpos_t.ne'
            (ENNReal.rpow_ne_top_of_nonneg hq.2.1.le ENNReal.ofReal_ne_top))
  · rw [varLpNorm_def] at hlt
    obtain ⟨η, ⟨h0, ht, hm⟩, _⟩ := sInf_lt_iff.mp hlt
    exact ⟨hf, η.toReal, ENNReal.toReal_pos h0.ne' ht.ne, hm.trans_lt ENNReal.one_lt_top⟩

/-- Every a.e. measurable function with finite `varLpNormENNReal` ($q \in \mathscr{P}_0$) is
finite almost everywhere. -/
lemma ae_ne_top_of_varLpNormENNReal_lt_top (hq : MemP0 q)
    (hg : AEMeasurable g (volume.restrict Ω)) (hfin : varLpNormENNReal q Ω g < ⊤) :
    ∀ᵐ x ∂volume.restrict Ω, g x ≠ ⊤ := by
  rw [varLpNormENNReal_def] at hfin
  obtain ⟨η, ⟨_, hηt, hmod⟩, _⟩ := sInf_lt_iff.mp hfin
  rw [varModularENNReal_def] at hmod
  filter_upwards [ae_lt_top' ((hg.div_const η).pow hq.1.aemeasurable)
    (hmod.trans_lt ENNReal.one_lt_top).ne] with x hx htop
  rw [htop, ENNReal.top_div_of_ne_top hηt.ne, ENNReal.top_rpow_of_pos (hq.pos x)] at hx
  exact lt_irrefl ⊤ hx

/-- Identification of `varLpNormENNReal` with `varLpNorm` of `toReal` when finite. -/
lemma varLpNormENNReal_eq_varLpNorm_toReal (hq : MemP0 q)
    (hg : AEMeasurable g (volume.restrict Ω)) (hfin : varLpNormENNReal q Ω g < ⊤) :
    varLpNormENNReal q Ω g = varLpNorm q Ω (fun x ↦ (g x).toReal) :=
  (varLpNormENNReal_congr_ae ((ae_ne_top_of_varLpNormENNReal_lt_top hq hg hfin).mono
    fun x hx ↦ by rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx])).trans
    (varLpNormENNReal_ofReal_abs q Ω _)

end LuxemburgCalculus

/-! ### Maximal operator regularity, measurable envelope, Jensen, and power rescaling -/

section MaximalRescaling

variable {n : ℕ} {p q : EuclideanSpace ℝ (Fin n) → ℝ}
  {g g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {x : EuclideanSpace ℝ (Fin n)}

/-- Every cube average over a cube containing `x` is bounded by `hardyLittlewoodMaximalENNReal`. -/
lemma cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal (Q : AxisCube n) (hx : x ∈ Q.toSet) :
    cubeAverageENNReal Q g ≤ hardyLittlewoodMaximalENNReal g x := by
  rw [hardyLittlewoodMaximalENNReal_def]; exact le_iSup₂_of_le Q hx le_rfl

/-- Pointwise monotonicity of `hardyLittlewoodMaximalENNReal`. -/
lemma hardyLittlewoodMaximalENNReal_mono (hfg : ∀ y, g₁ y ≤ g₂ y) (x : EuclideanSpace ℝ (Fin n)) :
    hardyLittlewoodMaximalENNReal g₁ x ≤ hardyLittlewoodMaximalENNReal g₂ x := by
  rw [hardyLittlewoodMaximalENNReal_def, hardyLittlewoodMaximalENNReal_def]
  exact iSup₂_mono fun Q _ ↦ cubeAverageENNReal_mono Q fun y _ ↦ hfg y

/-- Subadditivity of `hardyLittlewoodMaximalENNReal`. -/
lemma hardyLittlewoodMaximalENNReal_add_le (hg₁ : AEMeasurable g₁ volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    hardyLittlewoodMaximalENNReal (fun y ↦ g₁ y + g₂ y) x ≤
      hardyLittlewoodMaximalENNReal g₁ x + hardyLittlewoodMaximalENNReal g₂ x := by
  rw [hardyLittlewoodMaximalENNReal_def]
  exact iSup₂_le fun Q hx ↦ (by
    simp only [cubeAverageENNReal_def, lintegral_add_left' hg₁.restrict, mul_add] :
    cubeAverageENNReal Q (fun y ↦ g₁ y + g₂ y) =
      cubeAverageENNReal Q g₁ + cubeAverageENNReal Q g₂).trans_le (add_le_add
        (cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal Q hx)
        (cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal Q hx))

/-- Positive homogeneity of `hardyLittlewoodMaximalENNReal` for finite scalars. -/
lemma hardyLittlewoodMaximalENNReal_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    hardyLittlewoodMaximalENNReal (fun y ↦ c * g y) x =
      c * hardyLittlewoodMaximalENNReal g x := by
  rw [hardyLittlewoodMaximalENNReal_def, hardyLittlewoodMaximalENNReal_def]
  simp_rw [show ∀ Q : AxisCube n,
      cubeAverageENNReal Q (fun y ↦ c * g y) = c * cubeAverageENNReal Q g
    from fun Q ↦ by simp only [cubeAverageENNReal_def, lintegral_const_mul' _ _ hc]; ring,
    ENNReal.mul_iSup]

/-- A uniform pointwise bound `g ≤ c` implies `hardyLittlewoodMaximalENNReal g x ≤ c`. -/
lemma hardyLittlewoodMaximalENNReal_le_const {c : ℝ≥0∞} (hg : ∀ y, g y ≤ c)
    (x : EuclideanSpace ℝ (Fin n)) : hardyLittlewoodMaximalENNReal g x ≤ c := by
  rw [hardyLittlewoodMaximalENNReal_def]
  exact iSup₂_le fun Q _ ↦
    (cubeAverageENNReal_mono Q fun y _ ↦ hg y).trans_eq (cubeAverageENNReal_const Q c)

@[simp]
lemma hardyLittlewoodMaximalENNReal_const (c : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    hardyLittlewoodMaximalENNReal (fun _ ↦ c) x = c :=
  le_antisymm (hardyLittlewoodMaximalENNReal_le_const (fun _ ↦ le_rfl) x) <|
    (cubeAverageENNReal_const ⟨x, 1, one_pos⟩ c).symm.trans_le
      (cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal _ (AxisCube.center_mem_toSet _))

/-- Almost-everywhere congruence of `hardyLittlewoodMaximalENNReal` across `volume`. -/
lemma hardyLittlewoodMaximalENNReal_congr_ae (hfg : g₁ =ᵐ[volume] g₂) :
    hardyLittlewoodMaximalENNReal g₁ = hardyLittlewoodMaximalENNReal g₂ := by
  funext x
  rw [hardyLittlewoodMaximalENNReal_def, hardyLittlewoodMaximalENNReal_def]
  congr 1; funext Q; congr 1; funext _
  rw [cubeAverageENNReal_def, cubeAverageENNReal_def, lintegral_congr_ae hfg.restrict]

/-- Lower semicontinuity: every superlevel set `{x | ENNReal.ofReal t < M g x}` is open. -/
theorem isOpen_lt_hardyLittlewoodMaximalENNReal (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (t : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) |
      ENNReal.ofReal t < hardyLittlewoodMaximalENNReal g x} := by
  rw [isOpen_iff_mem_nhds]; intro x hx
  have hx' : ENNReal.ofReal t < ⨆ (Q : AxisCube n) (_ : x ∈ Q.toSet), cubeAverageENNReal Q g := by
    rwa [← hardyLittlewoodMaximalENNReal_def]
  obtain ⟨Q, hQ⟩ := lt_iSup_iff.mp hx'
  obtain ⟨hxQ, hlt⟩ := lt_iSup_iff.mp hQ
  have hcont : Tendsto (fun lam : ℝ ↦ (ENNReal.ofReal (lam ^ n))⁻¹ * cubeAverageENNReal Q g)
      (𝓝[>] 1) (𝓝 (cubeAverageENNReal Q g)) := by
    simpa [Function.comp_def] using ENNReal.Tendsto.mul_const
      (((continuous_inv.comp (ENNReal.continuous_ofReal.comp
        (continuous_pow n))).continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
      (Or.inl (by simp))
  obtain ⟨lam, hlam_lt, hlam1⟩ :=
    ((hcont.eventually (Ioi_mem_nhds hlt)).and self_mem_nhdsWithin).exists
  have hlam0 : 0 < lam := zero_lt_one.trans hlam1
  let Q' : AxisCube n := Q.dilate lam hlam0
  refine Filter.mem_of_superset ((isOpen_iInter_of_finite fun i : Fin n ↦ isOpen_lt
    (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).sub continuous_const).abs)
    continuous_const).mem_nhds (mem_iInter.mpr fun i ↦ lt_of_le_of_lt (hxQ i) (by
      simp only [Q', AxisCube.dilate_sideLength]; nlinarith [Q.sideLength_pos])))
    fun y hy ↦ hlam_lt.trans_le <| (by
      rw [cubeAverageENNReal_def, cubeAverageENNReal_def, Q.dilate_volume lam hlam0,
        ENNReal.ofReal_mul (pow_nonneg hlam0.le n), ENNReal.mul_inv
          (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hlam0 n)).ne') (Or.inl ENNReal.ofReal_ne_top),
        mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (lintegral_mono'
        (Measure.restrict_mono (Q.toSet_subset_dilate hlam1.le) le_rfl) le_rfl) _) _ :
      (ENNReal.ofReal (lam ^ n))⁻¹ * cubeAverageENNReal Q g ≤ cubeAverageENNReal Q' g).trans
      (cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal Q' fun i ↦ (mem_iInter.mp hy i).le)

/-- For every `g`, `hardyLittlewoodMaximalENNReal g` is Borel measurable without any measurability
assumption on `g`. -/
theorem measurable_hardyLittlewoodMaximalENNReal (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    Measurable (hardyLittlewoodMaximalENNReal g) :=
  measurable_of_Ioi fun a ↦ by
    by_cases ha : a = ⊤
    · subst ha; simp
    · rw [← ENNReal.ofReal_toReal ha]
      exact (isOpen_lt_hardyLittlewoodMaximalENNReal g a.toReal).measurableSet

/-- For every `f`, `hardyLittlewoodMaximal f` is Borel measurable. -/
theorem measurable_hardyLittlewoodMaximal (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measurable (hardyLittlewoodMaximal f) := by
  rw [funext (hardyLittlewoodMaximal_def f)]
  exact measurable_hardyLittlewoodMaximalENNReal _

/-- Measurable lower-envelope reduction: for any (possibly non-measurable) function
`g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞`, there exists a Borel measurable minorant `h ≤ g` such that
`hardyLittlewoodMaximalENNReal h = hardyLittlewoodMaximalENNReal g` everywhere. -/
theorem exists_measurable_le_maximal_eq (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, Measurable h ∧ h ≤ g ∧
      hardyLittlewoodMaximalENNReal h = hardyLittlewoodMaximalENNReal g := by
  obtain ⟨h, hm, hle, hset⟩ := exists_measurable_le_forall_setLIntegral_eq volume g
  refine ⟨h, hm, hle, funext fun y ↦ ?_⟩
  rw [hardyLittlewoodMaximalENNReal_def, hardyLittlewoodMaximalENNReal_def]
  congr 1; funext Q; congr 1; funext _
  simp only [cubeAverageENNReal_def, hset Q.toSet]

/-- Boundedness of the real-valued Hardy–Littlewood maximal operator on $L^{q(\cdot)}(\mathbb{R}^n)$
for $q \in \mathscr{B}(\mathbb{R}^n)$. -/
theorem MemClassB.varLpNormENNReal_hardyLittlewoodMaximal_le (hq : MemClassB q) :
    ∃ C > 0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemVarLp q Set.univ f →
      varLpNormENNReal q Set.univ (hardyLittlewoodMaximal f) ≤
        ENNReal.ofReal C * varLpNorm q Set.univ f := by
  obtain ⟨hqP, C, hC, hbound⟩ := hq
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  rw [funext (hardyLittlewoodMaximal_def f), ← varLpNormENNReal_ofReal_abs]
  exact hbound (fun y ↦ ENNReal.ofReal |f y|) ((varLpNormENNReal_ofReal_abs q Set.univ f).symm ▸
    (memVarLp_iff_varLpNorm_lt_top hqP.memP1.memP0 hf.1).mp hf)

/-- Equivalence between `MemClassB` on arbitrary `ℝ≥0∞`-valued functions and maximal boundedness on
real-valued functions $f \in L^{q(\cdot)}(\mathbb{R}^n)$. -/
theorem memClassB_iff_memVarLp :
    MemClassB q ↔ MemP q ∧ ∃ C > 0, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemVarLp q Set.univ f →
      varLpNormENNReal q Set.univ (hardyLittlewoodMaximal f) ≤
        ENNReal.ofReal C * varLpNorm q Set.univ f := by
  refine ⟨fun hq ↦ ⟨hq.memP, hq.varLpNormENNReal_hardyLittlewoodMaximal_le⟩, ?_⟩
  rintro ⟨hqP, C, hC, hreal⟩
  refine ⟨hqP, C, hC, fun g hg ↦ ?_⟩
  obtain ⟨h, hh_meas, hh_le, hh_M⟩ := exists_measurable_le_maximal_eq g
  have hP0 := hqP.memP1.memP0
  have hh_norm : varLpNormENNReal q Set.univ h ≤ varLpNormENNReal q Set.univ g :=
    varLpNormENNReal_mono (fun y ↦ (hP0.pos y).le) hh_le
  have hh_fin : varLpNormENNReal q Set.univ h < ⊤ := hh_norm.trans_lt hg
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (h y).toReal
  have hf_meas : AEStronglyMeasurable f (volume.restrict Set.univ) :=
    hh_meas.ennreal_toReal.aestronglyMeasurable
  have hf_norm : varLpNorm q Set.univ f = varLpNormENNReal q Set.univ h :=
    (varLpNormENNReal_eq_varLpNorm_toReal hP0 hh_meas.aemeasurable hh_fin).symm
  have hf_mem : MemVarLp q Set.univ f :=
    (memVarLp_iff_varLpNorm_lt_top hP0 hf_meas).mpr (hf_norm ▸ hh_fin)
  have hae : (fun y ↦ ENNReal.ofReal |f y|) =ᵐ[volume] h := by
    have htop := ae_ne_top_of_varLpNormENNReal_lt_top hP0 hh_meas.aemeasurable hh_fin
    rw [Measure.restrict_univ] at htop
    exact htop.mono fun y hy ↦ by
      simp [f, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy]
  have hMf : hardyLittlewoodMaximal f = hardyLittlewoodMaximalENNReal g := by
    rw [funext (hardyLittlewoodMaximal_def f), hardyLittlewoodMaximalENNReal_congr_ae hae, hh_M]
  calc varLpNormENNReal q Set.univ (hardyLittlewoodMaximalENNReal g)
      = varLpNormENNReal q Set.univ (hardyLittlewoodMaximal f) := by rw [hMf]
    _ ≤ ENNReal.ofReal C * varLpNorm q Set.univ f := hreal f hf_mem
    _ = ENNReal.ofReal C * varLpNormENNReal q Set.univ h := by rw [hf_norm]
    _ ≤ ENNReal.ofReal C * varLpNormENNReal q Set.univ g := mul_le_mul_right hh_norm _

/-- Almost-everywhere congruence invariance of $\mathscr{B}(\mathbb{R}^n)$ within
$\mathscr{P}(\mathbb{R}^n)$. -/
theorem MemClassB.congr_ae (hp : MemClassB p) (hq : MemP q) (hpq : p =ᵐ[volume] q) :
    MemClassB q := by
  have hnorm_eq : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      varLpNormENNReal q Set.univ u = varLpNormENNReal p Set.univ u := fun u ↦ by
    rw [varLpNormENNReal_def, varLpNormENNReal_def]; congr 1; ext η
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [varModularENNReal_def, varModularENNReal_def, Measure.restrict_univ,
      lintegral_congr_ae (hpq.mono fun y hy ↦ by rw [← hy])]
  obtain ⟨_, C, hC, hbd⟩ := hp
  refine ⟨hq, C, hC, fun g hg ↦ ?_⟩
  rw [hnorm_eq, hnorm_eq]
  exact hbd g ((hnorm_eq g).symm ▸ hg)

/-- Jensen's power inequality on axis-parallel cubes: for $p_0 \ge 1$ and a.e. measurable $g$ on
$Q$, $(\mathrm{Avg}_Q g)^{p_0} \le \mathrm{Avg}_Q(g^{p_0})$. -/
theorem cubeAverageENNReal_rpow_le (Q : AxisCube n) {p₀ : ℝ} (hp₀ : 1 ≤ p₀)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict Q.toSet)) :
    cubeAverageENNReal Q g ^ p₀ ≤ cubeAverageENNReal Q (fun y ↦ g y ^ p₀) := by
  rcases hp₀.eq_or_lt with rfl | hr1
  · simp
  · have hr0 : 0 < p₀ := zero_lt_one.trans hr1
    have hr1' : 0 < p₀ - 1 := sub_pos.mpr hr1
    have hconj : p₀.HolderConjugate (p₀ / (p₀ - 1)) :=
      Real.holderConjugate_iff.mpr ⟨hr1, by field_simp [hr0.ne', hr1'.ne']; ring⟩
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Q.toSet) hconj hg
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, Q.measure_toSet, one_mul] at hholder
    rw [cubeAverageENNReal_def (g := g)]
    exact (ENNReal.rpow_le_rpow ((mul_le_mul_right hholder _).trans_eq (by
      rw [mul_comm ((∫⁻ y in Q.toSet, g y ^ p₀) ^ (1 / p₀)), ← mul_assoc,
        show (ENNReal.ofReal Q.volume)⁻¹ * ENNReal.ofReal Q.volume ^ (1 / (p₀ / (p₀ - 1))) =
            (ENNReal.ofReal Q.volume)⁻¹ ^ (1 / p₀) by
          rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _
            (ENNReal.ofReal_pos.mpr Q.volume_pos).ne' ENNReal.ofReal_ne_top, ← ENNReal.rpow_neg]
          congr 1; have := hconj.inv_add_inv_eq_one; simp only [one_div]; linarith,
        ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← cubeAverageENNReal_def]))
      hr0.le).trans_eq (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one])

/-- Unconditional power-rescaling closure: if $p \in \mathscr{P}(\mathbb{R}^n)$, $p_0 > 1$, and
$p / p_0 \in \mathscr{B}(\mathbb{R}^n)$, then $p \in \mathscr{B}(\mathbb{R}^n)$. -/
theorem memClassB_of_div_memClassB (hp : MemP p) {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hdiv : MemClassB (fun x ↦ p x / p₀)) : MemClassB p := by
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  have hinv_pos : 0 < p₀⁻¹ := inv_pos.mpr hp₀_pos
  obtain ⟨_, C, hC, hbd⟩ := hdiv
  refine ⟨hp, C ^ p₀⁻¹, Real.rpow_pos_of_pos hC p₀⁻¹, fun g hg ↦ ?_⟩
  obtain ⟨h, hh_meas, hh_le, hh_M⟩ := exists_measurable_le_maximal_eq g
  have hpoint : ∀ y, hardyLittlewoodMaximalENNReal g y ≤
      hardyLittlewoodMaximalENNReal (fun z ↦ h z ^ p₀) y ^ p₀⁻¹ := fun y ↦ by
    rw [← hh_M, hardyLittlewoodMaximalENNReal_def]
    exact iSup₂_le fun Q hyQ ↦ by
      have hr := ENNReal.rpow_le_rpow
        (cubeAverageENNReal_rpow_le Q hp₀.le hh_meas.aemeasurable) hinv_pos.le
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp₀_pos.ne', ENNReal.rpow_one] at hr
      exact hr.trans (ENNReal.rpow_le_rpow
        (cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal Q hyQ) hinv_pos.le)
  have hnorm_eq : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      varLpNormENNReal p Set.univ (fun y ↦ u y ^ p₀⁻¹) =
        varLpNormENNReal (fun y ↦ p y / p₀) Set.univ u ^ p₀⁻¹ := fun u ↦ by
    have hmul : (fun y ↦ p₀⁻¹ * p y) = fun y ↦ p y / p₀ := by ext y; rw [div_eq_inv_mul]
    simpa [hmul] using varLpNormENNReal_rpow (q := p) (Ω := Set.univ) (g := u) hinv_pos
  have hh_pow_eq : varLpNormENNReal (fun y ↦ p y / p₀) Set.univ (fun z ↦ h z ^ p₀) =
      varLpNormENNReal p Set.univ h ^ p₀ := by
    have hmul : (fun y ↦ p₀ * (p y / p₀)) = p := by ext y; exact mul_div_cancel₀ _ hp₀_pos.ne'
    simpa [hmul] using
      varLpNormENNReal_rpow (q := fun y ↦ p y / p₀) (Ω := Set.univ) (g := h) hp₀_pos
  have hh_norm_le : varLpNormENNReal p Set.univ h ≤ varLpNormENNReal p Set.univ g :=
    varLpNormENNReal_mono (fun y ↦ (hp.memP1.memP0.pos y).le) hh_le
  have hh_pow : varLpNormENNReal (fun y ↦ p y / p₀) Set.univ (fun z ↦ h z ^ p₀) < ⊤ := by
    rw [hh_pow_eq]; exact ENNReal.rpow_lt_top_of_nonneg hp₀_pos.le (hh_norm_le.trans_lt hg).ne
  calc varLpNormENNReal p Set.univ (hardyLittlewoodMaximalENNReal g)
      ≤ varLpNormENNReal p Set.univ
          (fun y ↦ hardyLittlewoodMaximalENNReal (fun z ↦ h z ^ p₀) y ^ p₀⁻¹) :=
        varLpNormENNReal_mono (fun y ↦ (hp.memP1.memP0.pos y).le) hpoint
    _ = varLpNormENNReal (fun y ↦ p y / p₀) Set.univ
          (hardyLittlewoodMaximalENNReal (fun z ↦ h z ^ p₀)) ^ p₀⁻¹ := hnorm_eq _
    _ ≤ (ENNReal.ofReal C * varLpNormENNReal (fun y ↦ p y / p₀) Set.univ
          (fun z ↦ h z ^ p₀)) ^ p₀⁻¹ :=
        ENNReal.rpow_le_rpow (hbd (fun z ↦ h z ^ p₀) hh_pow) hinv_pos.le
    _ = ENNReal.ofReal (C ^ p₀⁻¹) * varLpNormENNReal p Set.univ h := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hinv_pos.le, ENNReal.ofReal_rpow_of_pos hC,
          hh_pow_eq, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp₀_pos.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (C ^ p₀⁻¹) * varLpNormENNReal p Set.univ g :=
        mul_le_mul_right hh_norm_le _

/-- Interval downward closure of rescaled maximal boundedness: if $1 < p_1 \le p_2$ and
$p / p_2 \in \mathscr{B}(\mathbb{R}^n)$, then $p / p_1 \in \mathscr{B}(\mathbb{R}^n)$. -/
theorem memClassB_div_of_le {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hp₂ : MemClassB (fun x ↦ p x / p₂)) : MemClassB (fun x ↦ p x / p₁) := by
  rcases hp₁₂.eq_or_lt with rfl | hlt
  · exact hp₂
  · have hp₂_pos : 0 < p₂ := hp₁.trans hlt
    have hr : 1 < p₂ / p₁ := (one_lt_div hp₁).mpr hlt
    have hp₁P : MemP (fun x ↦ p x / p₁) := by
      have hdiv_eq : (fun x ↦ (p x / p₁) / (p₂ / p₁)) = fun x ↦ p x / p₂ := by
        ext x; field_simp [hp₁.ne', hp₂_pos.ne']
      exact MemP.of_div_const hr.le (hdiv_eq ▸ hp₂.memP)
    refine memClassB_of_div_memClassB hp₁P hr ?_
    convert hp₂ using 1; ext x; field_simp [hp₁.ne', hp₂_pos.ne']

end MaximalRescaling

/-! ### Nontrivial base cases (under standard Lean axioms) -/

section ZeroDimBaseCase

/-- In dimension `0`, the Hardy–Littlewood maximal operator is the identity. -/
@[simp]
theorem hardyLittlewoodMaximalENNReal_zero_dim (g : EuclideanSpace ℝ (Fin 0) → ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin 0)) : hardyLittlewoodMaximalENNReal g x = g x := by
  conv_lhs => rw [show g = fun _ ↦ g x from funext fun y ↦ congrArg g (Subsingleton.elim y x)]
  exact hardyLittlewoodMaximalENNReal_const (g x) x

/-- Standard Lean axioms zero-dimensional base case: every $p \in \mathscr{P}(\mathbb{R}^0)$ belongs
  to
$\mathscr{B}(\mathbb{R}^0)$. -/
theorem memClassB_zero_dim {p : EuclideanSpace ℝ (Fin 0) → ℝ} (hp : MemP p) : MemClassB p := by
  refine ⟨hp, 1, zero_lt_one, fun g _ ↦ ?_⟩
  simp [funext (hardyLittlewoodMaximalENNReal_zero_dim g)]

/-- In dimension `0`, $\mathscr{B}(\mathbb{R}^0)$ coincides with $\mathscr{P}(\mathbb{R}^0)$. -/
theorem memClassB_zero_dim_iff_memP {p : EuclideanSpace ℝ (Fin 0) → ℝ} :
    MemClassB p ↔ MemP p :=
  ⟨MemClassB.memP, memClassB_zero_dim⟩

/-- Standard Lean axioms four-way Diening equivalence in dimension `0`: for every
$p \in \mathscr{P}(\mathbb{R}^0)$, all four conditions hold unconditionally. -/
theorem memClassB_zero_dim_tfae {p : EuclideanSpace ℝ (Fin 0) → ℝ} (hp : MemP p) :
    [MemClassB p,
     MemClassB (conjExponent p),
     ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv p ∧ MemClassB (fun x ↦ p x / p₀),
     ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv p ∧
       MemClassB (conjExponent (fun x ↦ p x / p₀))].TFAE := by
  have hp₀_1 : 1 < (1 + expInfUniv p) / 2 := by linarith [hp.2.1]
  have hp₀_lt : (1 + expInfUniv p) / 2 < expInfUniv p := by linarith [hp.2.1]
  have hdiv : MemP (fun x ↦ p x / ((1 + expInfUniv p) / 2)) :=
    hp.div_const (zero_lt_one.trans hp₀_1) hp₀_lt
  tfae_have 1 → 2 := fun _ ↦ memClassB_zero_dim hp.conjExponent
  tfae_have 2 → 3 := fun _ ↦ ⟨(1 + expInfUniv p) / 2, hp₀_1, hp₀_lt, memClassB_zero_dim hdiv⟩
  tfae_have 3 → 4 := fun _ ↦
    ⟨(1 + expInfUniv p) / 2, hp₀_1, hp₀_lt, memClassB_zero_dim hdiv.conjExponent⟩
  tfae_have 4 → 1 := fun _ ↦ memClassB_zero_dim hp
  tfae_finish

end ZeroDimBaseCase

section ConstantExponentBaseCase

variable {n : ℕ}

/-- Classical weak-$(1, 1)$ Vitali covering inequality for the Hardy–Littlewood maximal operator
over axis-parallel cubes in `EuclideanSpace ℝ (Fin n)`. -/
theorem weak_type_one_hardyLittlewoodMaximalENNReal (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    {t : ℝ} (ht : 0 < t) :
    volume {x : EuclideanSpace ℝ (Fin n) | ENNReal.ofReal t < hardyLittlewoodMaximalENNReal g x} ≤
      ENNReal.ofReal ((8 * (Real.sqrt n + 1)) ^ n / t) * ∫⁻ y, g y := by
  classical
  let Cw : ℝ := (8 * (Real.sqrt n + 1)) ^ n
  rw [(isOpen_lt_hardyLittlewoodMaximalENNReal g t).measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKU ↦ iSup_le fun hKcomp ↦ ?_
  have hchoose (x : K) :
      ∃ Q : AxisCube n, x.val ∈ Q.toSet ∧ ENNReal.ofReal t < cubeAverageENNReal Q g := by
    have hx := hKU x.property
    rw [Set.mem_ofPred_eq, hardyLittlewoodMaximalENNReal_def] at hx
    obtain ⟨Q, hQ⟩ := lt_iSup_iff.mp hx
    obtain ⟨hxQ, hlt⟩ := lt_iSup_iff.mp hQ
    exact ⟨Q, hxQ, hlt⟩
  let Q (x : K) : AxisCube n := (hchoose x).choose
  let rad (x : K) : ℝ := (Real.sqrt n + 1) * (Q x).sideLength
  have hQ_ball (x : K) : (Q x).toSet ⊆ Metric.ball (Q x).center (rad x) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    nlinarith [(Q x).norm_sub_center_le hy, (Q x).sideLength_pos, Real.sqrt_nonneg n]
  obtain ⟨F, hKF⟩ := hKcomp.elim_finite_subcover (fun x : K ↦ Metric.ball (Q x).center (rad x))
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
      mem_iUnion.mpr ⟨⟨x, hx⟩, hQ_ball ⟨x, hx⟩ (hchoose ⟨x, hx⟩).choose_spec.1⟩
  obtain ⟨u, huF, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (F : Set K)
      (fun a ↦ (Q a).center) rad (∑ b ∈ F, rad b) (fun a ha ↦ Finset.single_le_sum (f := rad)
        (fun b _ ↦ mul_nonneg (by positivity) (Q b).sideLength_nonneg) ha) 4 (by norm_num)
  let uFin : Finset K := F.filter (· ∈ u)
  have hQ_disj : (uFin : Set K).PairwiseDisjoint (fun b ↦ (Q b).toSet) := fun a ha b hb hab ↦
    (hu_disj (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab).mono
      ((hQ_ball a).trans Metric.ball_subset_closedBall)
      ((hQ_ball b).trans Metric.ball_subset_closedBall)
  refine (((measure_mono (show K ⊆ ⋃ b ∈ uFin, Metric.closedBall (Q b).center (4 * rad b) from
      fun x hx ↦ let ⟨a, haF, hxa⟩ := mem_iUnion₂.mp (hKF hx)
        let ⟨b, hbu, hab⟩ := hu_cov a haF
        mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨huF hbu, hbu⟩,
          hab (Metric.ball_subset_closedBall hxa)⟩)).trans (measure_biUnion_finset_le _ _)).trans <|
    Finset.sum_le_sum fun b _ ↦ (measure_mono (show Metric.closedBall (Q b).center (4 * rad b) ⊆
        ((Q b).dilate (8 * (Real.sqrt n + 1)) (by positivity)).toSet from fun y hy i ↦ by
      have hcoord := (show |y i - (Q b).center i| ≤ ‖y - (Q b).center‖ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - (Q b).center) i).trans
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
      simp only [AxisCube.dilate_center, AxisCube.dilate_sideLength]
      dsimp only [rad] at hcoord; linarith)).trans_eq
        (by rw [AxisCube.measure_toSet, AxisCube.dilate_volume, ENNReal.ofReal_mul (by positivity)])
    ).trans <| (by
    rw [ENNReal.ofReal_div_of_pos ht, div_eq_mul_inv, mul_assoc,
      lintegral_biUnion_finset hQ_disj (fun b _ ↦ (Q b).measurableSet_toSet), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_right ?_ _
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr ht).ne') (Or.inl ENNReal.ofReal_ne_top)]
    have h1 := mul_le_mul_right (hchoose b).choose_spec.2.le (ENNReal.ofReal (Q b).volume)
    rwa [cubeAverageENNReal_def, ← mul_assoc, ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr (Q b).volume_pos).ne' ENNReal.ofReal_ne_top, one_mul] at h1 :
    ∑ b ∈ uFin, ENNReal.ofReal Cw * ENNReal.ofReal (Q b).volume ≤
      ENNReal.ofReal (Cw / t) * ∫⁻ y in (⋃ b ∈ uFin, (Q b).toSet), g y).trans
    (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)

private lemma lintegral_Ioi_rpow_indicator {α : ℝ} (hα : 0 < α) (y : ℝ≥0∞) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
      {t : ℝ | ENNReal.ofReal t < y}.indicator (fun t ↦ ENNReal.ofReal (α * t ^ (α - 1))) t =
      y ^ α := by
  have hIoo (r : ℝ) (hr : 0 ≤ r) :
      ∫⁻ t in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (α * t ^ (α - 1)) = ENNReal.ofReal (r ^ α) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul α))
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
          mul_nonneg hα.le (Real.rpow_nonneg ht.1.le _)),
      ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero,
      mul_div_cancel₀ _ hα.ne']
  by_cases hy : y = ⊤
  · subst hy; rw [ENNReal.top_rpow_of_pos hα]
    refine eq_top_iff.mpr <| le_of_forall_lt fun c hc ↦ ?_
    set r : ℝ := (c.toReal + 1) ^ (1 / α)
    have hrα : r ^ α = c.toReal + 1 := by
      dsimp only [r]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    exact (by simpa [ENNReal.ofReal_toReal hc.ne, hrα] using
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one c.toReal) :
      c < ENNReal.ofReal (r ^ α)).trans_le <| (hIoo r (by positivity)).symm.trans_le <|
      (lintegral_mono' (Measure.restrict_mono Set.Ioo_subset_Ioi_self le_rfl) le_rfl).trans
        (setLIntegral_mono' measurableSet_Ioi fun _ _ ↦ by simp [ENNReal.ofReal_lt_top])
  · have hm := measurableSet_lt ENNReal.measurable_ofReal measurable_const (g := fun _ : ℝ ↦ y)
    rw [lintegral_indicator hm, Measure.restrict_restrict hm, Set.inter_comm,
      show Set.Ioi (0 : ℝ) ∩ {t : ℝ | ENNReal.ofReal t < y} = Set.Ioo 0 y.toReal from
        Set.ext fun t ↦ and_congr_right fun ht0 ↦ by
          change ENNReal.ofReal t < y ↔ t < y.toReal; conv_lhs => rw [← ENNReal.ofReal_toReal hy]
          exact ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp,
            fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (ht0.trans h)).mpr h⟩,
      hIoo y.toReal ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα.le, ENNReal.ofReal_toReal hy]

/-- Classical strong-$L^s$ Hardy–Littlewood maximal inequality ($1 < s < \infty$) for all
`ℝ≥0∞`-valued functions on `EuclideanSpace ℝ (Fin n)`. -/
theorem lintegral_hardyLittlewoodMaximalENNReal_rpow_le {s : ℝ} (hs : 1 < s) :
    ∃ C > 0, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      ∫⁻ x, hardyLittlewoodMaximalENNReal g x ^ s ≤ ENNReal.ofReal C * ∫⁻ y, g y ^ s := by
  let M := hardyLittlewoodMaximalENNReal (n := n)
  let Cw : ℝ := (8 * (Real.sqrt n + 1)) ^ n; let C : ℝ := 2 ^ s * Cw * s / (s - 1)
  have hs0 : 0 < s := zero_lt_one.trans hs; have hs1 : 0 < s - 1 := sub_pos.mpr hs
  refine ⟨C, by positivity, fun g ↦ ?_⟩
  obtain ⟨h, hh_meas, hh_le, hh_M⟩ := exists_measurable_le_maximal_eq g; rw [← hh_M]
  let F (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
    h y * {t : ℝ | ENNReal.ofReal t < 2 * h y}.indicator
      (fun t ↦ ENNReal.ofReal ((s - 1) * t ^ (s - 2))) t
  have htail (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) : volume {x | ENNReal.ofReal t < M h x} ≤
      ENNReal.ofReal (2 * Cw / t) * ∫⁻ y, {y | ENNReal.ofReal t < 2 * h y}.indicator h y := by
    have ht0 : 0 < t := ht; let h₁ := {y | ENNReal.ofReal t < 2 * h y}.indicator h
    have hh₁ : Measurable h₁ :=
      hh_meas.indicator (measurableSet_lt measurable_const (hh_meas.const_mul 2))
    refine (measure_mono (fun x hx ↦ by_contra fun hle ↦ not_lt_of_ge
      ((((hardyLittlewoodMaximalENNReal_mono (g₂ := fun y ↦ h₁ y + ENNReal.ofReal (t / 2))
        (fun y ↦ by
          by_cases hy : ENNReal.ofReal t < 2 * h y
          · simp [h₁, hy]
          · simp only [h₁, Set.indicator, Set.mem_ofPred_eq, hy, ↓reduceIte, zero_add]
            rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.le_div_iff_mul_le
              (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]; exact le_of_not_gt hy)
        x).trans (hardyLittlewoodMaximalENNReal_add_le hh₁.aemeasurable x)).trans_eq
        (by rw [hardyLittlewoodMaximalENNReal_const])).trans <|
        (add_le_add_left (not_lt.mp hle) _).trans_eq
          (by rw [← ENNReal.ofReal_add (half_pos ht0).le (half_pos ht0).le, add_halves])) hx
      : {x | ENNReal.ofReal t < M h x} ⊆ {x | ENNReal.ofReal (t / 2) < M h₁ x})).trans
      ((weak_type_one_hardyLittlewoodMaximalENNReal h₁ (half_pos ht0)).trans_eq
        (by rw [div_div_eq_mul_div, mul_comm Cw 2]))
  refine le_trans ?_
    (mul_le_mul_right (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (hh_le y) hs0.le) _)
  calc ∫⁻ x, M h x ^ s
      = ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (s * t ^ (s - 1)) * volume {x | ENNReal.ofReal t < M h x} :=
        ((lintegral_congr fun x ↦ (lintegral_Ioi_rpow_indicator hs0 _).symm).trans
          (lintegral_lintegral_swap (((ENNReal.measurable_ofReal.comp
            (measurable_const.mul (measurable_snd.pow_const (s - 1)))).indicator
            (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
              ((measurable_hardyLittlewoodMaximalENNReal h).comp measurable_fst)))
            ).aemeasurable)).trans (setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          simpa [Set.indicator] using lintegral_indicator_const
            (c := ENNReal.ofReal (s * t ^ (s - 1)))
            (isOpen_lt_hardyLittlewoodMaximalENNReal h t).measurableSet)
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * Cw * s / (s - 1)) * ∫⁻ y, F t y :=
        setLIntegral_mono' measurableSet_Ioi fun t ht ↦ (mul_le_mul_right (htail t ht) _).trans_eq
          (by have ht0 : 0 < t := ht
              rw [show (fun y ↦ F t y) = fun y ↦ ENNReal.ofReal ((s - 1) * t ^ (s - 2)) *
                    {y | ENNReal.ofReal t < 2 * h y}.indicator h y by
                  ext y; dsimp only [F]; by_cases hy : ENNReal.ofReal t < 2 * h y
                  · simp only [Set.indicator, Set.mem_ofPred_eq, hy, ↓reduceIte]; exact mul_comm _ _
                  · simp [Set.indicator, hy],
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc,
                ← ENNReal.ofReal_mul (mul_nonneg hs0.le (Real.rpow_nonneg ht0.le _)),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2; rw [show s - 2 = (s - 1) - 1 by ring, Real.rpow_sub_one ht0.ne' (s - 1)]
              field_simp [hs1.ne', ht0.ne'])
    _ = ENNReal.ofReal (2 * Cw * s / (s - 1)) * ∫⁻ y, ∫⁻ t in Set.Ioi (0 : ℝ), F t y := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap
          ((hh_meas.comp measurable_snd).mul ((ENNReal.measurable_ofReal.comp
            (measurable_const.mul (measurable_fst.pow_const (s - 2)))).indicator
            (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
              ((hh_meas.comp measurable_snd).const_mul 2)))).aemeasurable]
    _ = ENNReal.ofReal C * ∫⁻ y, h y ^ s := by
        rw [show (∫⁻ y, ∫⁻ t in Set.Ioi (0 : ℝ), F t y) = ∫⁻ y, (2 : ℝ≥0∞) ^ (s - 1) * h y ^ s from
          lintegral_congr fun y ↦ by
            dsimp only [F]
            rw [lintegral_const_mul (h y) (f := {t : ℝ | ENNReal.ofReal t < 2 * h y}.indicator
                  (fun t ↦ ENNReal.ofReal ((s - 1) * t ^ (s - 2))))
                ((ENNReal.measurable_ofReal.comp
                  (measurable_const.mul (measurable_id.pow_const (s - 2)))).indicator
                  (measurableSet_lt ENNReal.measurable_ofReal measurable_const)),
              show s - 2 = (s - 1) - 1 by ring, lintegral_Ioi_rpow_indicator hs1 (2 * h y),
              ENNReal.mul_rpow_of_nonneg _ _ hs1.le, mul_left_comm,
              show h y * h y ^ (s - 1) = h y ^ s by
                nth_rw 1 [← ENNReal.rpow_one (h y)]
                rw [← ENNReal.rpow_add_of_nonneg (x := h y) 1 (s - 1) zero_le_one hs1.le,
                  add_sub_cancel]],
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hs1.le ENNReal.ofNat_ne_top),
          ← mul_assoc, show (2 : ℝ≥0∞) ^ (s - 1) = ENNReal.ofReal ((2 : ℝ) ^ (s - 1)) by
            rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two hs1.le, ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp only [C]
        rw [show (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) by
          rw [mul_comm, ← Real.rpow_add_one two_pos.ne', sub_add_cancel]]; ring

/-- Standard Lean axioms constant-exponent base case: every constant exponent $c > 1$ belongs to
$\mathscr{B}(\mathbb{R}^n)$ in arbitrary dimension $n$. -/
theorem memClassB_const {c : ℝ} (hc : 1 < c) :
    MemClassB (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hcP : MemP (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) :=
    ⟨measurable_const, by simpa using hc, ⟨c, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  obtain ⟨K, hK, hstrong⟩ := lintegral_hardyLittlewoodMaximalENNReal_rpow_le (n := n) hc
  refine ⟨hcP, K ^ (1 / c), Real.rpow_pos_of_pos hK _, fun g _ ↦ ?_⟩
  rw [varLpNormENNReal_const hc0, varLpNormENNReal_const hc0, Measure.restrict_univ,
    ← ENNReal.ofReal_rpow_of_pos hK, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hc0.le)]
  exact ENNReal.rpow_le_rpow (hstrong g) (one_div_nonneg.mpr hc0.le)

/-- Standard Lean axioms conjugate maximal boundedness for every constant exponent $c > 1$. -/
theorem memClassB_conjExponent_const {c : ℝ} (hc : 1 < c) :
    MemClassB (conjExponent (fun _ : EuclideanSpace ℝ (Fin n) ↦ c)) := by
  have hconj_eq : conjExponent (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) =
      fun _ ↦ c / (c - 1) := rfl
  rw [hconj_eq]
  exact memClassB_const ((one_lt_div (sub_pos.mpr hc)).mpr (by linarith))

/-- Standard Lean axioms left-openness witness for every constant exponent $c > 1$. -/
theorem exists_div_memClassB_const {c : ℝ} (hc : 1 < c) :
    ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < expInfUniv (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) ∧
      MemClassB (fun _ : EuclideanSpace ℝ (Fin n) ↦ c / p₀) := by
  refine ⟨(1 + c) / 2, by linarith, by simp; linarith, ?_⟩
  exact memClassB_const ((one_lt_div (by linarith)).mpr (by linarith))

end ConstantExponentBaseCase

/-! ### endpoint sharpness counterexamples (under standard Lean axioms) -/

section EndpointSharpness

/-- Strictness at the lower endpoint: the constant exponent `1` does not belong to
$\mathscr{P}(\mathbb{R}^n)$. -/
theorem not_memP_const_one {n : ℕ} :
    ¬ MemP (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) := by simp

/-- Lower-endpoint sharpness: the constant exponent `1` does not belong to
$\mathscr{B}(\mathbb{R}^n)$. -/
theorem not_memClassB_const_one {n : ℕ} :
    ¬ MemClassB (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) :=
  fun h ↦ not_memP_const_one h.memP

/-- For dimension $n \ge 1$, the Hardy–Littlewood maximal function of the indicator of the unit
cube `AxisCube.unit n` has infinite $L^1(\mathbb{R}^n)$ integral. -/
theorem lintegral_hardyLittlewoodMaximalENNReal_unit_indicator_eq_top {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ x, hardyLittlewoodMaximalENNReal ((AxisCube.unit n).toSet.indicator 1) x = ⊤ := by
  let Q₀ : AxisCube n := AxisCube.unit n
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := Q₀.toSet.indicator 1
  let R (k : ℕ) : AxisCube n := Q₀.dilate ((2 : ℝ) ^ k) (by positivity)
  have hR_sub {j k : ℕ} (hjk : j ≤ k) : (R j).toSet ⊆ (R k).toSet :=
    Q₀.dilate_toSet_subset (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjk)
  have hQ₀_sub (k : ℕ) : Q₀.toSet ⊆ (R k).toSet := by
    have hR0 : R 0 = Q₀ := by simp [R]
    simpa [hR0] using hR_sub (Nat.zero_le k)
  have hMg_ge (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (R k).toSet) :
      (ENNReal.ofReal ((R k).volume))⁻¹ ≤ hardyLittlewoodMaximalENNReal g x := by
    refine le_trans ?_ (cubeAverageENNReal_le_hardyLittlewoodMaximalENNReal (R k) hx)
    rw [cubeAverageENNReal_def]
    have hint : ∫⁻ y in (R k).toSet, g y = 1 := by
      dsimp only [g]
      rw [setLIntegral_indicator Q₀.measurableSet_toSet,
        Set.inter_eq_left.mpr (hQ₀_sub k)]
      simp only [Pi.one_apply, setLIntegral_one, Q₀.measure_toSet]
      simp [Q₀]
    rw [hint, mul_one]
  let A (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := (R (k + 1)).toSet \ (R k).toSet
  have hA_meas (k : ℕ) : MeasurableSet (A k) :=
    (R (k + 1)).measurableSet_toSet.diff (R k).measurableSet_toSet
  have hA_disj : Set.PairwiseDisjoint (Set.univ : Set ℕ) A := by
    intro j _ k _ hjk
    refine Set.disjoint_left.mpr fun x hxj hxk ↦ ?_
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact hxk.2 (hR_sub hlt hxj.1)
    · exact hxj.2 (hR_sub hgt hxk.1)
  have h2n_ge : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hshell (k : ℕ) :
      ENNReal.ofReal (1 / 2) ≤ ∫⁻ x in A k, hardyLittlewoodMaximalENNReal g x := by
    have hvol_R (m : ℕ) : (R m).volume = ((2 : ℝ) ^ n) ^ m := by
      dsimp only [R, Q₀]
      simp only [AxisCube.dilate_volume, AxisCube.unit_volume, mul_one, ← pow_mul, mul_comm m n]
    have hmeas_A : volume (A k) = ENNReal.ofReal ((((2 : ℝ) ^ n) - 1) * ((2 : ℝ) ^ n) ^ k) := by
      rw [measure_sdiff (hR_sub (Nat.le_succ k)) (R k).measurableSet_toSet.nullMeasurableSet
          (R k).measure_toSet_ne_top,
        (R (k + 1)).measure_toSet, (R k).measure_toSet, hvol_R (k + 1), hvol_R k,
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; rw [pow_succ]; ring
    calc ENNReal.ofReal (1 / 2)
        ≤ ENNReal.ofReal ((((2 : ℝ) ^ n) - 1) / (2 : ℝ) ^ n) :=
          ENNReal.ofReal_le_ofReal (by
            rw [div_le_div_iff₀ two_pos (by positivity)]; linarith)
      _ = (ENNReal.ofReal ((R (k + 1)).volume))⁻¹ * volume (A k) := by
          rw [hvol_R (k + 1), hmeas_A, ← ENNReal.ofReal_inv_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [pow_succ]; field_simp
      _ = ∫⁻ _x in A k, (ENNReal.ofReal ((R (k + 1)).volume))⁻¹ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in A k, hardyLittlewoodMaximalENNReal g x :=
          setLIntegral_mono' (hA_meas k) fun x hx ↦ hMg_ge (k + 1) hx.1
  refine eq_top_iff.mpr (le_of_forall_lt fun c hc ↦ ?_)
  let N : ℕ := Nat.floor (2 * c.toReal) + 2
  have hc_lt : c < (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2) := by
    have hNgt : 2 * c.toReal < (N : ℝ) := by
      dsimp only [N]; push_cast
      linarith [Nat.lt_floor_add_one (2 * c.toReal)]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ← ENNReal.ofReal_toReal hc.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := c)])).mpr
      (by linarith)
  refine hc_lt.trans_le ?_
  calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2)
      = ∑ _k ∈ Finset.range N, ENNReal.ofReal (1 / 2) := by simp
    _ ≤ ∑ k ∈ Finset.range N, ∫⁻ x in A k, hardyLittlewoodMaximalENNReal g x :=
        Finset.sum_le_sum fun k _ ↦ hshell k
    _ = ∫⁻ x in (⋃ k ∈ Finset.range N, A k), hardyLittlewoodMaximalENNReal g x :=
        (lintegral_biUnion_finset (hA_disj.subset (Set.subset_univ _))
          (fun k _ ↦ hA_meas k) _).symm
    _ ≤ ∫⁻ x, hardyLittlewoodMaximalENNReal g x := setLIntegral_le_lintegral _ _

/-- Strong lower-endpoint sharpness ($p_- = 1$): in dimension $n \ge 1$, there is no constant
$C > 0$ bounding the $L^1(\mathbb{R}^n)$ Luxemburg norm of `hardyLittlewoodMaximalENNReal g` by
$C \|g\|_{L^1(\mathbb{R}^n)}$. -/
theorem not_exists_hardyLittlewoodMaximal_bound_const_one {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ C > 0, ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      varLpNormENNReal (fun _ ↦ 1) Set.univ g < ⊤ →
      varLpNormENNReal (fun _ ↦ 1) Set.univ (hardyLittlewoodMaximalENNReal g) ≤
        ENNReal.ofReal C * varLpNormENNReal (fun _ ↦ 1) Set.univ g := by
  rintro ⟨C, _, hbd⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := (AxisCube.unit n).toSet.indicator 1
  have hg_norm : varLpNormENNReal (fun _ ↦ 1) Set.univ g = 1 := by
    rw [varLpNormENNReal_const_one, Measure.restrict_univ]
    dsimp only [g]
    rw [lintegral_indicator (AxisCube.unit n).measurableSet_toSet]
    simp [(AxisCube.unit n).measure_toSet]
  have hle := hbd g (by rw [hg_norm]; exact ENNReal.one_lt_top)
  rw [varLpNormENNReal_const_one, Measure.restrict_univ,
    lintegral_hardyLittlewoodMaximalENNReal_unit_indicator_eq_top hn, hg_norm, mul_one] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

private lemma le_norm_const_toLp {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ ‖(WithLp.toLp 2 (fun _ : Fin n ↦ t) : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin n,
      ‖(WithLp.toLp 2 (fun _ : Fin n ↦ t) : EuclideanSpace ℝ (Fin n)) i‖ ^ 2) =
      (n : ℝ) * t ^ 2 := by
    simp [Real.norm_of_nonneg ht]
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq ht]
  have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
  nlinarith

/-- The radial variable exponent $p(x) = 2 + \|x\|$ is Borel measurable. -/
lemma measurable_two_add_norm {n : ℕ} :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 + ‖x‖) :=
  measurable_const.add continuous_norm.measurable

/-- The radial variable exponent $p(x) = 2 + \|x\|$ has global infimum $p_- = 2 > 1$. -/
@[simp]
theorem expInfUniv_two_add_norm {n : ℕ} :
    expInfUniv (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 + ‖x‖) = 2 := by
  let p : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 2 + ‖x‖
  rw [expInfUniv_eq_sInf_range]
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty p) fun _ ⟨y, hy⟩ ↦ ?_)
  · have hmem : (2 : ℝ) ∈ Set.range p := ⟨0, by simp [p]⟩
    exact csInf_le ⟨2, fun _ ⟨y, hy⟩ ↦ by rw [← hy]; dsimp [p]; linarith [norm_nonneg y]⟩ hmem
  · rw [← hy]; dsimp [p]; linarith [norm_nonneg y]

/-- Upper-endpoint sharpness ($p_+ = \infty$): in dimension $n \ge 1$, the radial exponent
$p(x) = 2 + \|x\|$ has unbounded-above range. -/
theorem not_bddAbove_range_two_add_norm {n : ℕ} (hn : 1 ≤ n) :
    ¬ BddAbove (Set.range (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 + ‖x‖)) := by
  rintro ⟨M, hM⟩
  let t : ℝ := max 0 M
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ t)
  have hx_ge : t ≤ ‖x‖ := le_norm_const_toLp hn (le_max_left 0 M)
  have hle : 2 + ‖x‖ ≤ M := hM ⟨x, rfl⟩
  linarith [le_max_right 0 M]

/-- Upper-endpoint sharpness ($p_+ = \infty$): in dimension $n \ge 1$, $p(x) = 2 + \|x\|$ fails
`MemP` despite satisfying `Measurable p` and `expInfUniv p = 2 > 1`. -/
theorem not_memP_two_add_norm {n : ℕ} (hn : 1 ≤ n) :
    ¬ MemP (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 + ‖x‖) :=
  fun h ↦ not_bddAbove_range_two_add_norm hn h.2.2

/-- Upper-endpoint conjugate collapse: in dimension $n \ge 1$, the conjugate of
$p(x) = 2 + \|x\|$ satisfies $(p')_- = 1$. -/
theorem expInfUniv_conjExponent_two_add_norm {n : ℕ} (hn : 1 ≤ n) :
    expInfUniv (conjExponent (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 + ‖x‖)) = 1 := by
  let p : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 2 + ‖x‖
  have hlo_pt (x : EuclideanSpace ℝ (Fin n)) : 1 ≤ conjExponent p x := by
    have hpos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
    rw [conjExponent_apply, show p x - 1 = 1 + ‖x‖ by dsimp [p]; ring, le_div_iff₀ hpos]
    dsimp [p]; linarith
  have hbdd : BddBelow (Set.range (conjExponent p)) :=
    ⟨1, fun _ ⟨y, hy⟩ ↦ hy ▸ hlo_pt y⟩
  rw [expInfUniv_eq_sInf_range]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf (Set.range_nonempty (conjExponent p)) fun _ ⟨y, hy⟩ ↦ hy ▸ hlo_pt y)
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ 1 / ε)
  have hx_ge : 1 / ε ≤ ‖x‖ := le_norm_const_toLp hn (by positivity)
  have hmem : conjExponent p x ∈ Set.range (conjExponent p) := ⟨x, rfl⟩
  refine (csInf_le hbdd hmem).trans ?_
  have hpos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  rw [conjExponent_apply, show p x - 1 = 1 + ‖x‖ by dsimp [p]; ring, div_le_iff₀ hpos]
  dsimp [p]
  have hmul : 1 ≤ ε * ‖x‖ := by
    have h1 := mul_le_mul_of_nonneg_left hx_ge hε.le
    rwa [mul_one_div_cancel hε.ne'] at h1
  linarith

/-- In dimension $n \ge 1$, the conjugate of $p(x) = 2 + \|x\|$ does not belong to
$\mathscr{P}(\mathbb{R}^n)$. -/
theorem not_memP_conjExponent_two_add_norm {n : ℕ} (hn : 1 ≤ n) :
    ¬ MemP (conjExponent (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 + ‖x‖)) := by
  intro h
  have h1 := h.2.1
  rw [expInfUniv_conjExponent_two_add_norm hn] at h1
  exact lt_irrefl 1 h1

/-- In dimension $n \ge 1$, the conjugate of $p(x) = 2 + \|x\|$ does not belong to
$\mathscr{B}(\mathbb{R}^n)$. -/
theorem not_memClassB_conjExponent_two_add_norm {n : ℕ} (hn : 1 ≤ n) :
    ¬ MemClassB (conjExponent (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 + ‖x‖)) :=
  fun h ↦ not_memP_conjExponent_two_add_norm hn h.memP

end EndpointSharpness

end MeasureTheory.VariableLebesgue
