module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Collision-Free Configurations and Mass-Weighted Geometry for the $N$-Body Problem

This module provides the foundational configuration-space predicates and mass-weighted Euclidean
geometry used in McGehee's polar blow-up of total collision for the Newtonian $N$-body problem on
an arbitrary real inner-product space $E$:

- **Collision-free configurations**: the pairwise-distinctness predicate `Dynamics.IsCollisionFree`,
  together with negation, nonzero-difference, norm-positivity, nonzero-scaling invariance lemmas,
  and nontrivial positive and negative two-body witnesses.
- **Mass-weighted inner product and norm**: the mass-weighted inner product `Dynamics.massInner`,
  its continuous linear pairing functional `Dynamics.massInnerSL`, the moment-of-inertia squared
  norm `Dynamics.massNormSq`, the mass norm `Dynamics.massNorm`, positivity and unit-sphere
  characterizations, and time-derivative rules along differentiable curves
  (`Dynamics.hasDerivAt_massInner`, `Dynamics.hasDerivAt_massNormSq`,
  `Dynamics.hasDerivAt_massNorm`).

## Main declarations

- `Dynamics.IsCollisionFree`, `Dynamics.isCollisionFree_smul_iff`,
  `Dynamics.exists_isCollisionFree_and_not_fin_two`: pairwise distinctness of particle positions,
  invariance under nonzero real scaling, and nontrivial two-body witnesses.
- `Dynamics.massInner`, `Dynamics.massInnerSL`: mass-weighted inner product and its continuous
  linear functional representation on `Fin N → E`.
- `Dynamics.massNormSq`, `Dynamics.massNorm`: mass-weighted squared norm (moment of inertia) and
  mass-weighted norm on `Fin N → E`.
- `Dynamics.hasDerivAt_massInner`, `Dynamics.hasDerivAt_massNormSq`,
  `Dynamics.hasDerivAt_massNorm`: time derivatives of the mass inner product, squared mass norm,
  and mass norm along differentiable curves.

## References

* Alexei Tsygvintsev, *On some collinear configurations in the planar three-body problem*,
  arXiv:2211.02512 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace

/-! ### Collision-free configurations -/

section CollisionFree

variable {N : ℕ}

/-- A configuration $q : \mathrm{Fin}\, N \to E$ is collision-free if distinct bodies occupy
distinct positions. -/
def IsCollisionFree {E : Type*} (q : Fin N → E) : Prop :=
  ∀ a b : Fin N, a ≠ b → q a ≠ q b

/-- Definitional equality for `Dynamics.IsCollisionFree`. -/
lemma isCollisionFree_def {E : Type*} (q : Fin N → E) :
    IsCollisionFree q = ∀ a b : Fin N, a ≠ b → q a ≠ q b := by rfl

/-- Unfolding characterization of `Dynamics.IsCollisionFree`. -/
@[simp, grind =]
lemma isCollisionFree_iff {E : Type*} {q : Fin N → E} :
    IsCollisionFree q ↔ ∀ a b : Fin N, a ≠ b → q a ≠ q b := by rfl

/-- Distinct particles in a collision-free configuration occupy distinct positions. -/
lemma IsCollisionFree.ne {E : Type*} {q : Fin N → E} (hq : IsCollisionFree q) {a b : Fin N}
    (hab : a ≠ b) : q a ≠ q b :=
  hq a b hab

/-- The separation vector between distinct particles in a collision-free configuration is
nonzero. -/
lemma IsCollisionFree.sub_ne_zero {E : Type*} [AddGroup E] {q : Fin N → E}
    (hq : IsCollisionFree q) {a b : Fin N} (hab : a ≠ b) : q a - q b ≠ 0 :=
  _root_.sub_ne_zero.mpr (hq a b hab)

/-- Negating all particle positions preserves the collision-free property. -/
@[grind =]
lemma isCollisionFree_neg_iff {E : Type*} [InvolutiveNeg E] {q : Fin N → E} :
    IsCollisionFree (-q) ↔ IsCollisionFree q := by
  simp only [isCollisionFree_iff, Pi.neg_apply, neg_injective.ne_iff]

/-- Negation of a collision-free configuration is collision-free. -/
lemma IsCollisionFree.neg {E : Type*} [InvolutiveNeg E] {q : Fin N → E}
    (hq : IsCollisionFree q) : IsCollisionFree (-q) :=
  isCollisionFree_neg_iff.mpr hq

/-- Pairwise Euclidean distances between distinct particles in a collision-free configuration are
strictly positive. -/
lemma IsCollisionFree.norm_sub_pos {E : Type*} [NormedAddCommGroup E] {q : Fin N → E}
    (hq : IsCollisionFree q) {a b : Fin N} (hab : a ≠ b) : 0 < ‖q a - q b‖ :=
  norm_pos_iff.mpr (hq.sub_ne_zero hab)

/-- Pairwise Euclidean distances between distinct particles in a collision-free configuration are
nonzero. -/
lemma IsCollisionFree.norm_sub_ne_zero {E : Type*} [NormedAddCommGroup E] {q : Fin N → E}
    (hq : IsCollisionFree q) {a b : Fin N} (hab : a ≠ b) : ‖q a - q b‖ ≠ 0 :=
  (hq.norm_sub_pos hab).ne'

/-- Scaling a configuration by a nonzero real scalar preserves the collision-free property. -/
theorem isCollisionFree_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : r ≠ 0) {q : Fin N → E} :
    IsCollisionFree (r • q) ↔ IsCollisionFree q := by
  simp only [isCollisionFree_iff, Pi.smul_apply, (smul_right_injective E hr).ne_iff]

/-- Nonzero real scaling of a collision-free configuration is collision-free. -/
lemma IsCollisionFree.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : r ≠ 0) {q : Fin N → E} (hq : IsCollisionFree q) :
    IsCollisionFree (r • q) :=
  (isCollisionFree_smul_iff hr).mpr hq

/-- Negative witness for `Dynamics.IsCollisionFree`: for $N \ge 2$, any constant configuration
(all bodies occupying the same point $x$) has a collision. -/
theorem not_isCollisionFree_const {E : Type*} (hN : 2 ≤ N) (x : E) :
    ¬ IsCollisionFree (fun _ : Fin N ↦ x) := by
  intro h
  exact h ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) rfl

/-- Positive witness for `Dynamics.IsCollisionFree`: on any nontrivial carrier $E$, there exists a
collision-free two-body configuration. -/
theorem exists_isCollisionFree_fin_two {E : Type*} [Nontrivial E] :
    ∃ q : Fin 2 → E, IsCollisionFree q := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  refine ⟨![x, y], fun a b hab ↦ ?_⟩
  fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]

/-- On any nontrivial carrier $E$, there exist both a collision-free and a colliding two-body
configuration. -/
theorem exists_isCollisionFree_and_not_fin_two {E : Type*} [Nontrivial E] :
    ∃ q₁ q₂ : Fin 2 → E, IsCollisionFree q₁ ∧ ¬ IsCollisionFree q₂ := by
  obtain ⟨q₁, hq₁⟩ := exists_isCollisionFree_fin_two (E := E)
  exact ⟨q₁, fun _ ↦ q₁ 0, hq₁, not_isCollisionFree_const le_rfl (q₁ 0)⟩

end CollisionFree

/-! ### Mass-weighted inner product and norm -/

section MassGeometry

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mass-weighted inner product $\langle q, w \rangle_M = \sum_a m_a \langle q_a, w_a \rangle$
on the $N$-body configuration space $\mathrm{Fin}\, N \to E$. -/
def massInner (m : Fin N → ℝ) (q w : Fin N → E) : ℝ :=
  ∑ a, m a * ⟪q a, w a⟫_ℝ

/-- Definitional equality for `Dynamics.massInner`. -/
lemma massInner_def (m : Fin N → ℝ) (q w : Fin N → E) :
    massInner m q w = ∑ a, m a * ⟪q a, w a⟫_ℝ := by rfl

/-- The mass-weighted inner product vanishes when the left configuration is zero. -/
@[simp, grind =]
lemma massInner_zero_left (m : Fin N → ℝ) (w : Fin N → E) : massInner m 0 w = 0 := by
  simp [massInner]

/-- The mass-weighted inner product vanishes when the right configuration is zero. -/
@[simp, grind =]
lemma massInner_zero_right (m : Fin N → ℝ) (q : Fin N → E) : massInner m q 0 = 0 := by
  simp [massInner]

/-- The mass-weighted inner product vanishes identically for the zero mass vector. -/
@[simp, grind =]
lemma massInner_zero_mass (q w : Fin N → E) : massInner 0 q w = 0 := by simp [massInner]

/-- Symmetry of the mass-weighted inner product. -/
lemma massInner_comm (m : Fin N → ℝ) (q w : Fin N → E) :
    massInner m q w = massInner m w q := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [real_inner_comm]

/-- Left additivity of the mass-weighted inner product. -/
@[simp, grind =]
lemma massInner_add_left (m : Fin N → ℝ) (q₁ q₂ w : Fin N → E) :
    massInner m (q₁ + q₂) w = massInner m q₁ w + massInner m q₂ w := by
  simp only [massInner, Pi.add_apply, inner_add_left, mul_add, Finset.sum_add_distrib]

/-- Right additivity of the mass-weighted inner product. -/
@[simp, grind =]
lemma massInner_add_right (m : Fin N → ℝ) (q w₁ w₂ : Fin N → E) :
    massInner m q (w₁ + w₂) = massInner m q w₁ + massInner m q w₂ := by
  simp only [massInner, Pi.add_apply, inner_add_right, mul_add, Finset.sum_add_distrib]

/-- Negation in the left argument of `Dynamics.massInner`. -/
@[simp, grind =]
lemma massInner_neg_left (m : Fin N → ℝ) (q w : Fin N → E) :
    massInner m (-q) w = -massInner m q w := by simp [massInner, mul_neg, Finset.sum_neg_distrib]

/-- Negation in the right argument of `Dynamics.massInner`. -/
@[simp, grind =]
lemma massInner_neg_right (m : Fin N → ℝ) (q w : Fin N → E) :
    massInner m q (-w) = -massInner m q w := by simp [massInner, mul_neg, Finset.sum_neg_distrib]

/-- Subtraction in the left argument of `Dynamics.massInner`. -/
@[simp, grind =]
lemma massInner_sub_left (m : Fin N → ℝ) (q₁ q₂ w : Fin N → E) :
    massInner m (q₁ - q₂) w = massInner m q₁ w - massInner m q₂ w := by
  rw [sub_eq_add_neg, massInner_add_left, massInner_neg_left, sub_eq_add_neg]

/-- Subtraction in the right argument of `Dynamics.massInner`. -/
@[simp, grind =]
lemma massInner_sub_right (m : Fin N → ℝ) (q w₁ w₂ : Fin N → E) :
    massInner m q (w₁ - w₂) = massInner m q w₁ - massInner m q w₂ := by
  rw [sub_eq_add_neg, massInner_add_right, massInner_neg_right, sub_eq_add_neg]

/-- Scalar multiplication in the left argument of `Dynamics.massInner`. -/
@[simp, grind =]
lemma massInner_smul_left (m : Fin N → ℝ) (c : ℝ) (q w : Fin N → E) :
    massInner m (c • q) w = c * massInner m q w := by
  simp only [massInner, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Scalar multiplication in the right argument of `Dynamics.massInner`. -/
@[simp, grind =]
lemma massInner_smul_right (m : Fin N → ℝ) (c : ℝ) (q w : Fin N → E) :
    massInner m q (c • w) = c * massInner m q w := by
  simp only [massInner, Pi.smul_apply, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Continuous linear functional $\delta q \mapsto \langle w, \delta q \rangle_M$ representing
pairing against $w$ in the mass inner product. -/
noncomputable def massInnerSL (m : Fin N → ℝ) (w : Fin N → E) : (Fin N → E) →L[ℝ] ℝ :=
  ∑ a, m a • (innerSL ℝ (w a)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) a)

/-- Definitional equality for `Dynamics.massInnerSL`. -/
lemma massInnerSL_def (m : Fin N → ℝ) (w : Fin N → E) :
    massInnerSL m w =
      ∑ a, m a •
        (innerSL ℝ (w a)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) a) := by rfl

/-- Evaluation of `Dynamics.massInnerSL` agrees with `Dynamics.massInner`. -/
@[simp, grind =]
lemma massInnerSL_apply (m : Fin N → ℝ) (w δq : Fin N → E) :
    massInnerSL m w δq = massInner m w δq := by simp [massInnerSL, massInner]

/-- Mass-weighted squared norm $\|q\|_M^2 = \langle q, q \rangle_M = \sum_a m_a \|q_a\|^2$
(moment of inertia). -/
def massNormSq (m : Fin N → ℝ) (q : Fin N → E) : ℝ :=
  massInner m q q

/-- Definitional equality for `Dynamics.massNormSq`. -/
lemma massNormSq_def (m : Fin N → ℝ) (q : Fin N → E) :
    massNormSq m q = massInner m q q := by rfl

/-- Sum representation $\|q\|_M^2 = \sum_a m_a \|q_a\|^2$ of `Dynamics.massNormSq`. -/
lemma massNormSq_eq_sum (m : Fin N → ℝ) (q : Fin N → E) :
    massNormSq m q = ∑ a, m a * ‖q a‖ ^ 2 := by simp [massNormSq, massInner]

/-- The squared mass norm of the zero configuration is $0$. -/
@[simp, grind =]
lemma massNormSq_zero (m : Fin N → ℝ) : massNormSq m (0 : Fin N → E) = 0 := by simp [massNormSq]

/-- The squared mass norm vanishes identically for the zero mass vector. -/
@[simp, grind =]
lemma massNormSq_zero_mass (q : Fin N → E) : massNormSq 0 q = 0 := by simp [massNormSq]

/-- The squared mass norm is invariant under negation. -/
@[simp, grind =]
lemma massNormSq_neg (m : Fin N → ℝ) (q : Fin N → E) :
    massNormSq m (-q) = massNormSq m q := by simp [massNormSq]

/-- Quadratic homogeneity $\|c q\|_M^2 = c^2 \|q\|_M^2$ of `Dynamics.massNormSq`. -/
@[simp, grind =]
lemma massNormSq_smul (m : Fin N → ℝ) (c : ℝ) (q : Fin N → E) :
    massNormSq m (c • q) = c ^ 2 * massNormSq m q := by
  rw [massNormSq, massInner_smul_left, massInner_smul_right, ← massNormSq]
  ring

/-- Expansion of $\|q + w\|_M^2$ in terms of `Dynamics.massNormSq` and `Dynamics.massInner`. -/
lemma massNormSq_add (m : Fin N → ℝ) (q w : Fin N → E) :
    massNormSq m (q + w) = massNormSq m q + 2 * massInner m q w + massNormSq m w := by
  rw [massNormSq, massInner_add_left, massInner_add_right, massInner_add_right,
    massInner_comm m w q, ← massNormSq, ← massNormSq]
  ring

/-- Expansion of $\|q - w\|_M^2$ in terms of `Dynamics.massNormSq` and `Dynamics.massInner`. -/
lemma massNormSq_sub (m : Fin N → ℝ) (q w : Fin N → E) :
    massNormSq m (q - w) = massNormSq m q - 2 * massInner m q w + massNormSq m w := by
  rw [massNormSq, massInner_sub_left, massInner_sub_right, massInner_sub_right,
    massInner_comm m w q, ← massNormSq, ← massNormSq]
  ring

/-- Nonnegativity of `Dynamics.massNormSq` for nonnegative masses. -/
lemma massNormSq_nonneg {m : Fin N → ℝ} (hm : ∀ a, 0 ≤ m a) (q : Fin N → E) :
    0 ≤ massNormSq m q := by
  rw [massNormSq_eq_sum]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hm a) (sq_nonneg _)

/-- For strictly positive masses, $\|q\|_M^2 = 0$ if and only if $q = 0$. -/
lemma massNormSq_eq_zero_iff {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {q : Fin N → E} :
    massNormSq m q = 0 ↔ q = 0 := by
  rw [massNormSq_eq_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ mul_nonneg (hm a).le (sq_nonneg _))]
  refine ⟨fun h ↦ funext fun a ↦ ?_, fun h a _ ↦ by simp [h]⟩
  have ha := h a (Finset.mem_univ a)
  rcases mul_eq_zero.mp ha with hma | hqa
  · exact absurd hma (hm a).ne'
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hqa)

/-- For strictly positive masses, $\|q\|_M^2 > 0$ if and only if $q \ne 0$. -/
lemma massNormSq_pos_iff {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {q : Fin N → E} :
    0 < massNormSq m q ↔ q ≠ 0 :=
  ⟨fun h h0 ↦ h.ne' (by simp [h0]), fun h ↦
    (massNormSq_nonneg (fun a ↦ (hm a).le) q).lt_of_ne' ((massNormSq_eq_zero_iff hm).not.mpr h)⟩

/-- Mass-weighted norm $\|q\|_M = \sqrt{\langle q, q \rangle_M}$. -/
noncomputable def massNorm (m : Fin N → ℝ) (q : Fin N → E) : ℝ :=
  Real.sqrt (massNormSq m q)

/-- Definitional equality for `Dynamics.massNorm`. -/
lemma massNorm_def (m : Fin N → ℝ) (q : Fin N → E) :
    massNorm m q = Real.sqrt (massNormSq m q) := by rfl

/-- The mass norm of the zero configuration is $0$. -/
@[simp, grind =]
lemma massNorm_zero (m : Fin N → ℝ) : massNorm m (0 : Fin N → E) = 0 := by simp [massNorm]

/-- The mass norm vanishes identically for the zero mass vector. -/
@[simp, grind =]
lemma massNorm_zero_mass (q : Fin N → E) : massNorm 0 q = 0 := by simp [massNorm]

/-- The mass norm is invariant under negation. -/
@[simp, grind =]
lemma massNorm_neg (m : Fin N → ℝ) (q : Fin N → E) : massNorm m (-q) = massNorm m q := by
  simp [massNorm]

/-- Nonnegativity of `Dynamics.massNorm`. -/
lemma massNorm_nonneg (m : Fin N → ℝ) (q : Fin N → E) : 0 ≤ massNorm m q :=
  Real.sqrt_nonneg _

/-- Positive homogeneity $\|c q\|_M = |c| \|q\|_M$ of `Dynamics.massNorm`. -/
lemma massNorm_smul (m : Fin N → ℝ) (c : ℝ) (q : Fin N → E) :
    massNorm m (c • q) = |c| * massNorm m q := by
  rw [massNorm, massNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← massNorm]

/-- Squaring `Dynamics.massNorm` recovers `Dynamics.massNormSq` for nonnegative masses. -/
lemma sq_massNorm {m : Fin N → ℝ} (hm : ∀ a, 0 ≤ m a) (q : Fin N → E) :
    massNorm m q ^ 2 = massNormSq m q :=
  Real.sq_sqrt (massNormSq_nonneg hm q)

/-- Strict positivity of `Dynamics.massNorm` implies strict positivity of `Dynamics.massNormSq`. -/
lemma massNormSq_pos_of_massNorm_pos {m : Fin N → ℝ} {q : Fin N → E}
    (hr : 0 < massNorm m q) : 0 < massNormSq m q := by
  by_contra hle
  push Not at hle
  rw [massNorm, Real.sqrt_eq_zero_of_nonpos hle] at hr
  exact lt_irrefl 0 hr

/-- Squaring a strictly positive `Dynamics.massNorm` recovers `Dynamics.massNormSq`. -/
lemma sq_massNorm_of_pos {m : Fin N → ℝ} {q : Fin N → E} (hr : 0 < massNorm m q) :
    massNorm m q ^ 2 = massNormSq m q :=
  Real.sq_sqrt (massNormSq_pos_of_massNorm_pos hr).le

/-- Unit mass norm implies unit squared mass norm. -/
lemma massNormSq_eq_one_of_massNorm_eq_one {m : Fin N → ℝ} {q : Fin N → E}
    (h : massNorm m q = 1) : massNormSq m q = 1 := by
  have hr : 0 < massNorm m q := by rw [h]; exact zero_lt_one
  rw [← sq_massNorm_of_pos hr, h, one_pow]

/-- Characterization of unit mass norm via unit squared mass norm. -/
lemma massNorm_eq_one_iff {m : Fin N → ℝ} {q : Fin N → E} :
    massNorm m q = 1 ↔ massNormSq m q = 1 :=
  ⟨massNormSq_eq_one_of_massNorm_eq_one, fun h ↦ by rw [massNorm_def, h, Real.sqrt_one]⟩

/-- For strictly positive masses, $\|q\|_M = 0$ if and only if $q = 0$. -/
lemma massNorm_eq_zero_iff {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {q : Fin N → E} :
    massNorm m q = 0 ↔ q = 0 := by
  rw [massNorm, Real.sqrt_eq_zero (massNormSq_nonneg (fun a ↦ (hm a).le) q),
    massNormSq_eq_zero_iff hm]

/-- For strictly positive masses, $\|q\|_M > 0$ if and only if $q \ne 0$. -/
lemma massNorm_pos_iff {m : Fin N → ℝ} (hm : ∀ a, 0 < m a) {q : Fin N → E} :
    0 < massNorm m q ↔ q ≠ 0 := by rw [massNorm, Real.sqrt_pos, massNormSq_pos_iff hm]

/-- Time derivative of the mass-weighted inner product along two differentiable curves. -/
lemma hasDerivAt_massInner (m : Fin N → ℝ) {q w : ℝ → Fin N → E} {q' w' : Fin N → E} {t : ℝ}
    (hq : HasDerivAt q q' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ massInner m (q s) (w s))
      (massInner m q' (w t) + massInner m (q t) w') t := by
  have hqa := hasDerivAt_pi.mp hq
  have hwa := hasDerivAt_pi.mp hw
  have hsum := HasDerivAt.sum (u := Finset.univ)
    fun a _ ↦ ((hqa a).inner ℝ (hwa a)).const_mul (m a)
  refine hsum.congr_of_eventuallyEq (.of_forall fun s ↦ by simp [massInner]) |>.congr_deriv ?_
  simp only [massInner, mul_add, Finset.sum_add_distrib]
  ring

/-- Time derivative of the squared mass norm along a differentiable curve. -/
lemma hasDerivAt_massNormSq (m : Fin N → ℝ) {q : ℝ → Fin N → E} {q' : Fin N → E} {t : ℝ}
    (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s ↦ massNormSq m (q s)) (2 * massInner m (q t) q') t := by
  refine (hasDerivAt_massInner m hq hq).congr_deriv ?_
  rw [massInner_comm m q' (q t)]
  ring

/-- Time derivative of the mass norm away from total collision. -/
lemma hasDerivAt_massNorm (m : Fin N → ℝ) {q : ℝ → Fin N → E} {q' : Fin N → E} {t : ℝ}
    (hr : 0 < massNorm m (q t)) (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s ↦ massNorm m (q s)) ((massNorm m (q t))⁻¹ * massInner m (q t) q') t := by
  have hsq_ne : massNormSq m (q t) ≠ 0 := (massNormSq_pos_of_massNorm_pos hr).ne'
  refine ((hasDerivAt_massNormSq m hq).sqrt hsq_ne).congr_deriv ?_
  rw [← massNorm]
  field_simp [hr.ne']

end MassGeometry

end Dynamics
