module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The Thompson Part Metric, Point Reflections, and Operator Geometric Means

This module develops (under standard Lean axioms) Thompson's part metric
$d_T(x, y) = \|\mathrm{log}(x^{-1/2} y x^{-1/2})\|$, point reflections $S_a(x) = a x^{-1} a$, and
the operator geometric mean $x \# y = x^{1/2} (x^{-1/2} y x^{-1/2})^{1/2} x^{1/2}$ on the strictly
positive cone $A_+^{-1}$ (`IsStrictlyPositive`) of a unital $C^*$-algebra $A$.

We establish the positive-lower-bound characterization of $A_+^{-1}$, order preservation under
invertible congruence, the exponential order characterization
$d_T(x, y) \le r \iff e^{-r} x \le y \le e^r x$, the metric axioms and equivalence between the
Thompson metric topology and the relative norm topology on $A_+^{-1}$, invariance under invertible
congruence and operator inversion, distance doubling for point reflections, the Riccati equation
characterization of $x \# y$, and Väisälä's reflection theorem showing that every surjective
Thompson isometry preserves operator geometric means and point reflections.

## Main declarations

* Strictly positive cone:
  `CStarAlgebra.isStrictlyPositive_iff_exists_pos_smul_one_le`.
* Thompson metric, point reflections, and operator geometric mean:
  `CStarAlgebra.thompsonDist`, `CStarAlgebra.thompsonDist_def`,
  `CStarAlgebra.thompsonReflect`, `CStarAlgebra.thompsonReflect_def`,
  `CStarAlgebra.geomMean`, `CStarAlgebra.geomMean_def`, `CStarAlgebra.geomMean_self`,
  `CStarAlgebra.geomMean_one_left`, `CStarAlgebra.geomMean_one_right`.
* Order characterization, metric axioms, and norm topology comparison:
  `CStarAlgebra.thompsonDist_le_iff`, `CStarAlgebra.thompsonDist_bounds`,
  `CStarAlgebra.thompsonDist_nonneg`, `CStarAlgebra.thompsonDist_self`,
  `CStarAlgebra.thompsonDist_eq_zero_iff`, `CStarAlgebra.thompsonDist_comm`,
  `CStarAlgebra.thompsonDist_triangle`,
  `CStarAlgebra.norm_sub_le_exp_thompsonDist_sub_one_mul`,
  `CStarAlgebra.thompsonDist_le_of_norm_sub_le`,
  `CStarAlgebra.tendsto_thompsonDist_zero_iff_tendsto_norm`.
* Congruence invariance, inversion invariance, reflections, and Riccati equation:
  `CStarAlgebra.thompsonDist_conj`, `CStarAlgebra.thompsonDist_ringInverse`,
  `CStarAlgebra.thompsonReflect_isStrictlyPositive`, `CStarAlgebra.thompsonReflect_involutive`,
  `CStarAlgebra.thompsonDist_thompsonReflect`, `CStarAlgebra.thompsonDist_thompsonReflect_self`,
  `CStarAlgebra.thompsonReflect_eq_self_iff`, `CStarAlgebra.geomMean_isStrictlyPositive`,
  `CStarAlgebra.thompsonReflect_geomMean`, `CStarAlgebra.thompsonReflect_eq_iff_eq_geomMean`,
  `CStarAlgebra.geomMean_comm`, `CStarAlgebra.thompsonDist_geomMean_left`,
  `CStarAlgebra.thompsonDist_geomMean_right`.
* Väisälä's midpoint and reflection preservation (subtype and unbundled forms):
  `CStarAlgebra.injective_of_thompsonIsometry`,
  `CStarAlgebra.bijective_of_surjective_thompsonIsometry`,
  `CStarAlgebra.continuous_of_thompsonIsometry`,
  `CStarAlgebra.geomMean_map_of_surjective_thompsonIsometry`,
  `CStarAlgebra.thompsonReflect_map_of_surjective_thompsonIsometry`,
  `CStarAlgebra.injOn_of_thompsonIsometry`,
  `CStarAlgebra.continuousOn_of_thompsonIsometry`,
  `CStarAlgebra.map_geomMean_of_surjOn_thompsonIsometry`,
  `CStarAlgebra.map_thompsonReflect_of_surjOn_thompsonIsometry`,
  `CStarAlgebra.map_ringInverse_of_surjOn_thompsonIsometry_of_map_one`.

## References

* Michiya Mori, Shiho Oi, *Multiplicatively spectrum-preserving maps on $C^{*}$-algebras*,
  arXiv:2404.04563 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology Ring

namespace CStarAlgebra

/-! ### Section 1: Invertible Congruence Helper -/

private lemma inv_conj_of_isUnit {A : Type*} [Semiring A] [StarRing A] {c u : A} (hc : IsUnit c) :
    (↑hc.unit⁻¹ : A) * (c * u * star c) * star (↑hc.unit⁻¹ : A) = u := by
  let g : A := ↑hc.unit⁻¹
  have hg : g * c = 1 := hc.val_inv_mul
  have hsg : star c * star g = 1 := by simpa only [star_mul, star_one] using congrArg star hg
  calc g * (c * u * star c) * star g
      = (g * c) * u * (star c * star g) := by simp only [mul_assoc]
    _ = u := by rw [hg, hsg, one_mul, mul_one]

private lemma le_conj_iff_of_isUnit {A : Type*} [Semiring A] [PartialOrder A] [StarRing A]
    [StarOrderedRing A] {c u v : A} (hc : IsUnit c) :
    c * u * star c ≤ c * v * star c ↔ u ≤ v :=
  ⟨fun h ↦ by
      simpa only [inv_conj_of_isUnit hc] using star_right_conjugate_le_conjugate h ↑hc.unit⁻¹,
    fun huv ↦ star_right_conjugate_le_conjugate huv c⟩

/-! ### Section 2: Point Reflections, Thompson Metric, and Operator Geometric Mean -/

section ThompsonReflectRing

variable {A : Type*} [Ring A]

/-- The **point reflection** $S_a(x) = a x^{-1} a$ at $a$ in a unital ring $A$, written via
`Ring.inverse` (`x⁻¹ʳ`). -/
noncomputable def thompsonReflect (a x : A) : A :=
  a * x⁻¹ʳ * a

/-- Definitional unfolding of `CStarAlgebra.thompsonReflect`. -/
theorem thompsonReflect_def (a x : A) : thompsonReflect a x = a * x⁻¹ʳ * a := rfl

@[simp, grind =]
theorem thompsonReflect_one_left (x : A) : thompsonReflect 1 x = x⁻¹ʳ := by
  simp [thompsonReflect_def]

@[simp, grind =]
theorem thompsonReflect_one_right (a : A) : thompsonReflect a 1 = a * a := by
  simp [thompsonReflect_def]

@[simp, grind =]
theorem thompsonReflect_zero_left (x : A) : thompsonReflect 0 x = 0 := by
  simp [thompsonReflect_def]

@[simp, grind =]
theorem thompsonReflect_zero_right (a : A) : thompsonReflect a 0 = 0 := by
  simp [thompsonReflect_def]

/-- For an invertible element `a`, the point reflection `thompsonReflect a` fixes `a`. -/
theorem thompsonReflect_self_of_isUnit {a : A} (ha : IsUnit a) :
    thompsonReflect a a = a := by
  rw [thompsonReflect_def, Ring.mul_inverse_cancel a ha, one_mul]

/-- For invertible elements `a` and `x`, the point reflection `thompsonReflect a` is involutive at
`x`: $S_a(S_a(x)) = x$. -/
theorem thompsonReflect_involutive_of_isUnit {a x : A} (ha : IsUnit a) (hx : IsUnit x) :
    thompsonReflect a (thompsonReflect a x) = x := by
  lift a to Aˣ using ha
  lift x to Aˣ using hx
  simp only [thompsonReflect_def, Ring.inverse_unit, ← Units.val_mul]
  exact congrArg Units.val (by group : a * (a * x⁻¹ * a)⁻¹ * a = x)

end ThompsonReflectRing

section ThompsonReflectStrictlyPositive

variable {A : Type*} [Ring A] [LE A]

/-- Every strictly positive element `a` is a fixed point of `thompsonReflect a`. -/
theorem thompsonReflect_self {a : A} (ha : IsStrictlyPositive a) :
    thompsonReflect a a = a :=
  thompsonReflect_self_of_isUnit ha.isUnit

/-- On strictly positive elements, the point reflection `thompsonReflect a` is an involution:
$S_a(S_a(x)) = x$. -/
theorem thompsonReflect_involutive {a x : A}
    (ha : IsStrictlyPositive a) (hx : IsStrictlyPositive x) :
    thompsonReflect a (thompsonReflect a x) = x :=
  thompsonReflect_involutive_of_isUnit ha.isUnit hx.isUnit

end ThompsonReflectStrictlyPositive

private lemma ringInverse_pos_smul {A : Type*} [Ring A] [Algebra ℝ A] {c : ℝ} (hc : 0 < c)
    {x : A} (hx : IsUnit x) : (c • x)⁻¹ʳ = c⁻¹ • x⁻¹ʳ := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  lift x to Aˣ using hx
  let u : Aˣ :=
    ⟨c • (x : A), c⁻¹ • (↑x⁻¹ : A),
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc0, Units.mul_inv, one_smul],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc0, Units.inv_mul, one_smul]⟩
  change Ring.inverse (u : A) = c⁻¹ • Ring.inverse (x : A)
  rw [Ring.inverse_unit, Ring.inverse_unit]
  rfl

section ConeAndMetric

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- An element $x$ of a unital $C^*$-algebra is strictly positive ($x \in A_+ \cap A^\times$) if
and only if $x$ is self-adjoint and bounded below by a positive scalar multiple of the identity
($\exists c > 0,\, c \cdot 1_A \le x$). -/
theorem isStrictlyPositive_iff_exists_pos_smul_one_le (x : A) :
    IsStrictlyPositive x ↔ IsSelfAdjoint x ∧ ∃ c : ℝ, 0 < c ∧ c • (1 : A) ≤ x := by
  obtain (_ | _) := subsingleton_or_nontrivial A
  · simp [Subsingleton.elim x 0, Subsingleton.elim (1 : A) 0,
      IsStrictlyPositive.iff_of_unital, show ∃ c : ℝ, 0 < c from ⟨1, one_pos⟩]
  · rw [isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos]
    refine and_congr_right fun hx ↦ ?_
    simpa only [Algebra.algebraMap_eq_smul_one] using (CFC.exists_pos_algebraMap_le_iff x hx).symm

/-- **Thompson's part metric** $d_T(x, y) = \|\mathrm{log}(x^{-1/2} y x^{-1/2})\|$ on a unital
$C^*$-algebra $A$. -/
noncomputable def thompsonDist (x y : A) : ℝ :=
  ‖CFC.log (CFC.conjSqrt x⁻¹ʳ y)‖

/-- Definitional unfolding of `CStarAlgebra.thompsonDist`. -/
theorem thompsonDist_def (x y : A) :
    thompsonDist x y = ‖CFC.log (CFC.conjSqrt x⁻¹ʳ y)‖ := rfl

@[simp, grind =]
theorem thompsonDist_one_left (y : A) : thompsonDist 1 y = ‖CFC.log y‖ := by
  simp [thompsonDist_def, CFC.conjSqrt_apply]

@[simp, grind =]
theorem thompsonDist_zero_left (y : A) : thompsonDist 0 y = 0 := by
  simp [thompsonDist_def, CFC.conjSqrt_apply]

@[simp, grind =]
theorem thompsonDist_zero_right (x : A) : thompsonDist x 0 = 0 := by
  simp [thompsonDist_def]

/-- The **operator geometric mean** $x \# y = x^{1/2}(x^{-1/2} y x^{-1/2})^{1/2} x^{1/2}$ on a
unital $C^*$-algebra $A$. -/
noncomputable def geomMean (x y : A) : A :=
  CFC.conjSqrt x (CFC.sqrt (CFC.conjSqrt x⁻¹ʳ y))

/-- Definitional unfolding of `CStarAlgebra.geomMean`. -/
theorem geomMean_def (x y : A) :
    geomMean x y = CFC.conjSqrt x (CFC.sqrt (CFC.conjSqrt x⁻¹ʳ y)) := rfl

@[simp, grind =]
theorem geomMean_one_left (y : A) : geomMean 1 y = CFC.sqrt y := by
  simp [geomMean_def, CFC.conjSqrt_apply]

@[simp, grind =]
theorem geomMean_zero_left (y : A) : geomMean 0 y = 0 := by
  simp [geomMean_def, CFC.conjSqrt_apply]

@[simp, grind =]
theorem geomMean_zero_right (x : A) : geomMean x 0 = 0 := by
  simp [geomMean_def]

/-- Idempotence of the operator geometric mean on the strictly positive cone: $x \# x = x$. -/
@[simp, grind =]
theorem geomMean_self {x : A} (hx : IsStrictlyPositive x) : geomMean x x = x := by
  rw [geomMean_def, CFC.conjSqrt_ringInverse_self x hx, CFC.sqrt_one,
    CFC.conjSqrt_one x hx.nonneg]

/-- For a strictly positive element $x$, $x \# 1 = x^{1/2}$. -/
theorem geomMean_one_right {x : A} (hx : IsStrictlyPositive x) :
    geomMean x 1 = CFC.sqrt x := by
  rw [geomMean_def, CFC.conjSqrt_one x⁻¹ʳ hx.ringInverse.nonneg, CFC.sqrt_ringInverse,
    CFC.conjSqrt_apply, Ring.mul_inverse_cancel _ hx.sqrt.isUnit, one_mul]

/-! ### Section 3: Order Characterization, Metric Axioms, and Norm Comparison -/

/-- Nonnegativity of `CStarAlgebra.thompsonDist`. -/
theorem thompsonDist_nonneg (x y : A) : 0 ≤ thompsonDist x y :=
  norm_nonneg _

/-- Vanishing of `CStarAlgebra.thompsonDist` along the diagonal of the strictly positive cone. -/
@[simp, grind =]
theorem thompsonDist_self {x : A} (hx : IsStrictlyPositive x) : thompsonDist x x = 0 := by
  rw [thompsonDist_def, CFC.conjSqrt_ringInverse_self x hx, CFC.log_one, norm_zero]

private lemma conjSqrt_ringInverse_le_iff {x a b : A} (hx : IsStrictlyPositive x) :
    CFC.conjSqrt x⁻¹ʳ a ≤ CFC.conjSqrt x⁻¹ʳ b ↔ a ≤ b :=
  ⟨fun h ↦ by
      simpa [CFC.conjSqrt_conjSqrt_ringInverse x _ hx] using CFC.conjSqrt_le_conjSqrt (c := x) h,
    CFC.conjSqrt_le_conjSqrt⟩

/-- **Order characterization of Thompson's metric:** for strictly positive elements $x, y \in A$
and any radius $r \ge 0$, $d_T(x, y) \le r$ if and only if $e^{-r} x \le y \le e^r x$. -/
theorem thompsonDist_le_iff {x y : A} (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y)
    {r : ℝ} (hr : 0 ≤ r) :
    thompsonDist x y ≤ r ↔ Real.exp (-r) • x ≤ y ∧ y ≤ Real.exp r • x := by
  obtain (_ | _) := subsingleton_or_nontrivial A
  · simp [thompsonDist_def, Subsingleton.elim (CFC.conjSqrt x⁻¹ʳ y) 0, hr,
      Subsingleton.elim (Real.exp (-r) • x) y, Subsingleton.elim (Real.exp r • x) y]
  · let w : A := CFC.conjSqrt x⁻¹ʳ y
    have hw : IsStrictlyPositive w :=
      (CFC.isStrictlyPositive_conjSqrt_iff x⁻¹ʳ y hx.ringInverse).mpr hy
    have hw_sa : IsSelfAdjoint w := hw.isSelfAdjoint
    have hw_pos : ∀ s ∈ spectrum ℝ w, 0 < s :=
      (isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hw).2
    have hcont : ContinuousOn Real.log (spectrum ℝ w) :=
      Real.continuousOn_log.mono fun s hs ↦ ne_of_gt (hw_pos s hs)
    have hlow : Real.exp (-r) • x ≤ y ↔ algebraMap ℝ A (Real.exp (-r)) ≤ w := by
      rw [← conjSqrt_ringInverse_le_iff hx, map_smul, CFC.conjSqrt_ringInverse_self x hx,
        Algebra.algebraMap_eq_smul_one]
    have hhigh : y ≤ Real.exp r • x ↔ w ≤ algebraMap ℝ A (Real.exp r) := by
      rw [← conjSqrt_ringInverse_le_iff hx, map_smul, CFC.conjSqrt_ringInverse_self x hx,
        Algebra.algebraMap_eq_smul_one]
    rw [thompsonDist_def, show CFC.conjSqrt x⁻¹ʳ y = w from rfl, CFC.log,
      norm_cfc_le_iff Real.log w hr hcont hw_sa, hlow, hhigh,
      algebraMap_le_iff_le_spectrum hw_sa, le_algebraMap_iff_spectrum_le hw_sa, ← forall₂_and]
    refine forall₂_congr fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_le, Real.le_log_iff_exp_le (hw_pos s hs),
      Real.log_le_iff_le_exp (hw_pos s hs)]

/-- Sharp two-sided exponential order bounds $e^{-d_T(x, y)} x \le y \le e^{d_T(x, y)} x$ for
strictly positive elements $x, y \in A$. -/
theorem thompsonDist_bounds {x y : A} (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    Real.exp (-thompsonDist x y) • x ≤ y ∧ y ≤ Real.exp (thompsonDist x y) • x :=
  (thompsonDist_le_iff hx hy (thompsonDist_nonneg x y)).mp le_rfl

/-- Separation axiom for Thompson's metric on the strictly positive cone: $d_T(x, y) = 0$ if and
only if $x = y$. -/
theorem thompsonDist_eq_zero_iff {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    thompsonDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ thompsonDist_self hx⟩
  have hle := (thompsonDist_le_iff hx hy le_rfl).mp h.le
  simp only [neg_zero, Real.exp_zero, one_smul] at hle
  exact le_antisymm hle.1 hle.2

private lemma thompsonDist_le_comm {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    thompsonDist y x ≤ thompsonDist x y := by
  let r : ℝ := thompsonDist x y
  obtain ⟨hlow, hhigh⟩ := thompsonDist_bounds hx hy
  refine (thompsonDist_le_iff hy hx (thompsonDist_nonneg x y)).mpr ⟨?_, ?_⟩
  · calc Real.exp (-r) • y
        ≤ Real.exp (-r) • (Real.exp r • x) :=
          smul_le_smul_of_nonneg_left hhigh (Real.exp_nonneg _)
      _ = x := by rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  · calc x
        = Real.exp r • (Real.exp (-r) • x) := by
          rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
      _ ≤ Real.exp r • y := smul_le_smul_of_nonneg_left hlow (Real.exp_nonneg _)

/-- Symmetry of Thompson's metric on the strictly positive cone: $d_T(x, y) = d_T(y, x)$. -/
theorem thompsonDist_comm {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    thompsonDist x y = thompsonDist y x :=
  le_antisymm (thompsonDist_le_comm hy hx) (thompsonDist_le_comm hx hy)

/-- Triangle inequality for Thompson's metric on the strictly positive cone:
$d_T(x, z) \le d_T(x, y) + d_T(y, z)$. -/
theorem thompsonDist_triangle {x y z : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) (hz : IsStrictlyPositive z) :
    thompsonDist x z ≤ thompsonDist x y + thompsonDist y z := by
  let r : ℝ := thompsonDist x y
  let s : ℝ := thompsonDist y z
  obtain ⟨hxy₁, hxy₂⟩ := thompsonDist_bounds hx hy
  obtain ⟨hyz₁, hyz₂⟩ := thompsonDist_bounds hy hz
  refine (thompsonDist_le_iff hx hz
    (add_nonneg (thompsonDist_nonneg x y) (thompsonDist_nonneg y z))).mpr ⟨?_, ?_⟩
  · calc Real.exp (-(r + s)) • x
        = Real.exp (-s) • (Real.exp (-r) • x) := by
          rw [smul_smul, ← Real.exp_add, neg_add_rev]
      _ ≤ Real.exp (-s) • y := smul_le_smul_of_nonneg_left hxy₁ (Real.exp_nonneg _)
      _ ≤ z := hyz₁
  · calc z ≤ Real.exp s • y := hyz₂
      _ ≤ Real.exp s • (Real.exp r • x) := smul_le_smul_of_nonneg_left hxy₂ (Real.exp_nonneg _)
      _ = Real.exp (r + s) • x := by rw [smul_smul, ← Real.exp_add, add_comm s r]

private lemma one_sub_exp_neg_le_exp_sub_one {r : ℝ} :
    1 - Real.exp (-r) ≤ Real.exp r - 1 := by
  have hexp : Real.exp (-r) * Real.exp r = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsq : 0 ≤ Real.exp (-r) * (Real.exp r - 1) ^ 2 := by positivity
  linarith [show Real.exp (-r) * (Real.exp r - 1) ^ 2 =
    (Real.exp r - 1) - (1 - Real.exp (-r)) by linear_combination (Real.exp r - 2) * hexp]

/-- **Norm upper bound from Thompson distance:** for strictly positive elements $x, y \in A$,
$\|y - x\| \le (e^{d_T(x, y)} - 1)\|x\|$. -/
theorem norm_sub_le_exp_thompsonDist_sub_one_mul {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    ‖y - x‖ ≤ (Real.exp (thompsonDist x y) - 1) * ‖x‖ := by
  let r : ℝ := thompsonDist x y
  have hr : 0 ≤ r := thompsonDist_nonneg x y
  have hexp_nonneg : 0 ≤ Real.exp r - 1 := sub_nonneg.mpr (Real.one_le_exp hr)
  obtain ⟨hlow, hhigh⟩ := thompsonDist_bounds hx hy
  have h₁ : -((Real.exp r - 1) • x) ≤ y - x := by
    calc -((Real.exp r - 1) • x)
        = (-(Real.exp r - 1)) • x := (neg_smul _ _).symm
      _ ≤ (Real.exp (-r) - 1) • x :=
          smul_le_smul_of_nonneg_right (by linarith [one_sub_exp_neg_le_exp_sub_one (r := r)])
            hx.nonneg
      _ = Real.exp (-r) • x - x := by rw [sub_smul, one_smul]
      _ ≤ y - x := sub_le_sub_right hlow x
  have h₂ : y - x ≤ (Real.exp r - 1) • x := by
    calc y - x ≤ Real.exp r • x - x := sub_le_sub_right hhigh x
      _ = (Real.exp r - 1) • x := by rw [sub_smul, one_smul]
  have hsa : IsSelfAdjoint (y - x) := hy.isSelfAdjoint.sub hx.isSelfAdjoint
  calc ‖y - x‖
      ≤ max ‖-((Real.exp r - 1) • x)‖ ‖(Real.exp r - 1) • x‖ :=
        hsa.norm_le_max_of_le_of_le h₁ h₂
    _ = (Real.exp r - 1) * ‖x‖ := by
        rw [norm_neg, max_self, norm_smul, Real.norm_of_nonneg hexp_nonneg]

/-- **Local Thompson distance bound from norm distance:** if $x, y \in A$ are strictly positive,
$r \ge 0$, and $\|x^{-1}\| \cdot \|y - x\| \le 1 - e^{-r}$, then $d_T(x, y) \le r$. -/
theorem thompsonDist_le_of_norm_sub_le {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y)
    {r : ℝ} (hr : 0 ≤ r) (h : ‖x⁻¹ʳ‖ * ‖y - x‖ ≤ 1 - Real.exp (-r)) :
    thompsonDist x y ≤ r := by
  let u : A := CFC.conjSqrt x⁻¹ʳ (y - x)
  have hu_eq : u = CFC.conjSqrt x⁻¹ʳ y - 1 := by
    dsimp only [u]
    rw [map_sub, CFC.conjSqrt_ringInverse_self x hx]
  have hu_sa : IsSelfAdjoint u := by
    rw [hu_eq]
    exact ((CFC.isStrictlyPositive_conjSqrt_iff x⁻¹ʳ y hx.ringInverse).mpr hy).isSelfAdjoint.sub
      (IsSelfAdjoint.one A)
  have hsqrt_norm : ‖CFC.sqrt x⁻¹ʳ‖ ^ 2 = ‖x⁻¹ʳ‖ := by
    rw [← CFC.norm_mul_self ℝ (CFC.sqrt x⁻¹ʳ) (CFC.sqrt_nonneg _).isSelfAdjoint,
      CFC.sqrt_mul_sqrt_self x⁻¹ʳ hx.ringInverse.nonneg]
  have hu_norm : ‖u‖ ≤ 1 - Real.exp (-r) := by
    calc ‖u‖ = ‖CFC.sqrt x⁻¹ʳ * (y - x) * CFC.sqrt x⁻¹ʳ‖ := rfl
      _ ≤ ‖CFC.sqrt x⁻¹ʳ‖ * ‖y - x‖ * ‖CFC.sqrt x⁻¹ʳ‖ := norm_mul₃_le ..
      _ = ‖CFC.sqrt x⁻¹ʳ‖ ^ 2 * ‖y - x‖ := by ring
      _ = ‖x⁻¹ʳ‖ * ‖y - x‖ := by rw [hsqrt_norm]
      _ ≤ 1 - Real.exp (-r) := h
  have hu_norm' : ‖u‖ ≤ Real.exp r - 1 := hu_norm.trans one_sub_exp_neg_le_exp_sub_one
  refine (thompsonDist_le_iff hx hy hr).mpr ⟨?_, ?_⟩
  · rw [← conjSqrt_ringInverse_le_iff hx, map_smul, CFC.conjSqrt_ringInverse_self x hx,
      ← Algebra.algebraMap_eq_smul_one]
    have hlow : -(algebraMap ℝ A (1 - Real.exp (-r))) ≤ u := by
      calc -(algebraMap ℝ A (1 - Real.exp (-r)))
          = -((1 - Real.exp (-r)) • (1 : A)) := by rw [Algebra.algebraMap_eq_smul_one]
        _ ≤ -(‖u‖ • (1 : A)) :=
            neg_le_neg (smul_le_smul_of_nonneg_right hu_norm zero_le_one)
        _ = -(algebraMap ℝ A ‖u‖) := by rw [Algebra.algebraMap_eq_smul_one]
        _ ≤ u := hu_sa.neg_algebraMap_norm_le_self
    rw [hu_eq, neg_le_sub_iff_le_add] at hlow
    calc algebraMap ℝ A (Real.exp (-r))
        = 1 - algebraMap ℝ A (1 - Real.exp (-r)) := by rw [map_sub, map_one, sub_sub_cancel]
      _ ≤ CFC.conjSqrt x⁻¹ʳ y := sub_le_iff_le_add.mpr hlow
  · rw [← conjSqrt_ringInverse_le_iff hx, map_smul, CFC.conjSqrt_ringInverse_self x hx,
      ← Algebra.algebraMap_eq_smul_one]
    have hhigh : u ≤ algebraMap ℝ A (Real.exp r - 1) := by
      calc u ≤ algebraMap ℝ A ‖u‖ := hu_sa.le_algebraMap_norm_self
        _ = ‖u‖ • (1 : A) := Algebra.algebraMap_eq_smul_one _
        _ ≤ (Real.exp r - 1) • (1 : A) := smul_le_smul_of_nonneg_right hu_norm' zero_le_one
        _ = algebraMap ℝ A (Real.exp r - 1) := (Algebra.algebraMap_eq_smul_one _).symm
    rw [hu_eq, sub_le_iff_le_add] at hhigh
    calc CFC.conjSqrt x⁻¹ʳ y ≤ algebraMap ℝ A (Real.exp r - 1) + 1 := hhigh
      _ = algebraMap ℝ A (Real.exp r) := by rw [map_sub, map_one, sub_add_cancel]

/-- **Equivalence of Thompson convergence and norm convergence:** for a family $u : \iota \to A$ of
strictly positive elements and a strictly positive limit $x \in A$, $d_T(u_i, x) \to 0$ along a
filter $l$ if and only if $u_i \to x$ in the norm topology along $l$. -/
theorem tendsto_thompsonDist_zero_iff_tendsto_norm {ι : Type*} {l : Filter ι}
    {u : ι → A} {x : A} (hu : ∀ i, IsStrictlyPositive (u i)) (hx : IsStrictlyPositive x) :
    Tendsto (fun i ↦ thompsonDist (u i) x) l (𝓝 0) ↔ Tendsto u l (𝓝 x) := by
  conv_rhs => rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hupper : Tendsto (fun i ↦ (Real.exp (thompsonDist (u i) x) - 1) * ‖x‖) l (𝓝 0) := by
      simpa only [Function.comp_def, Real.exp_zero, sub_self, zero_mul] using
        ((Real.continuous_exp.tendsto 0).comp h |>.sub_const 1).mul_const ‖x‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun i ↦ norm_nonneg _) fun i ↦ ?_
    rw [← thompsonDist_comm hx (hu i)]
    exact norm_sub_le_exp_thompsonDist_sub_one_mul hx (hu i)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hexp_pos : 0 < 1 - Real.exp (-(ε / 2)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hmul : Tendsto (fun i ↦ ‖x⁻¹ʳ‖ * ‖u i - x‖) l (𝓝 0) := by
      simpa only [mul_zero] using h.const_mul ‖x⁻¹ʳ‖
    filter_upwards [(tendsto_order.mp hmul).2 _ hexp_pos] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (thompsonDist_nonneg _ _),
      thompsonDist_comm (hu i) hx]
    exact (thompsonDist_le_of_norm_sub_le hx (hu i) (by positivity) hi.le).trans_lt (by linarith)

/-! ### Section 4: Congruence Invariance, Inversion Invariance, Reflections, and `geomMean` -/

/-- **Congruence invariance of Thompson's metric:** for every invertible element $c \in A^\times$
and strictly positive elements $x, y \in A$, $d_T(c x c^*, c y c^*) = d_T(x, y)$. -/
theorem thompsonDist_conj {c x y : A} (hc : IsUnit c)
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    thompsonDist (c * x * star c) (c * y * star c) = thompsonDist x y := by
  have hx' := hc.isStrictlyPositive_star_right_conjugate_iff.mpr hx
  have hy' := hc.isStrictlyPositive_star_right_conjugate_iff.mpr hy
  have hiff {r : ℝ} (hr : 0 ≤ r) :
      thompsonDist (c * x * star c) (c * y * star c) ≤ r ↔ thompsonDist x y ≤ r := by
    rw [thompsonDist_le_iff hx' hy' hr, thompsonDist_le_iff hx hy hr]
    have hsmul (s : ℝ) : s • (c * x * star c) = c * (s • x) * star c := by
      rw [← smul_mul_assoc, ← mul_smul_comm]
    rw [hsmul, hsmul, le_conj_iff_of_isUnit hc, le_conj_iff_of_isUnit hc]
  exact le_antisymm ((hiff (thompsonDist_nonneg x y)).mpr le_rfl)
    ((hiff (thompsonDist_nonneg _ _)).mp le_rfl)

private lemma thompsonDist_ringInverse_le {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    thompsonDist x⁻¹ʳ y⁻¹ʳ ≤ thompsonDist x y := by
  let r : ℝ := thompsonDist x y
  obtain ⟨hlow, hhigh⟩ := thompsonDist_bounds hx hy
  have hx_exp : IsStrictlyPositive (Real.exp (-r) • x) := by
    rw [IsStrictlyPositive.iff_of_unital]
    refine ⟨smul_nonneg (Real.exp_nonneg _) hx.nonneg, ?_⟩
    rw [Algebra.smul_def]
    exact ((IsUnit.mk0 _ (Real.exp_ne_zero _)).map (algebraMap ℝ A)).mul hx.isUnit
  refine (thompsonDist_le_iff hx.ringInverse hy.ringInverse (thompsonDist_nonneg x y)).mpr ⟨?_, ?_⟩
  · have h₁ := CStarAlgebra.ringInverse_le_ringInverse hhigh hy
    rwa [ringInverse_pos_smul (Real.exp_pos r) hx.isUnit, ← Real.exp_neg] at h₁
  · have h₂ := CStarAlgebra.ringInverse_le_ringInverse hlow hx_exp
    rwa [ringInverse_pos_smul (Real.exp_pos (-r)) hx.isUnit, ← Real.exp_neg, neg_neg] at h₂

/-- **Inversion invariance of Thompson's metric:** for strictly positive elements $x, y \in A$,
$d_T(x^{-1}, y^{-1}) = d_T(x, y)$. -/
theorem thompsonDist_ringInverse {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    thompsonDist x⁻¹ʳ y⁻¹ʳ = thompsonDist x y := by
  refine le_antisymm (thompsonDist_ringInverse_le hx hy) ?_
  simpa only [Ring.inverse_inverse hx.isUnit, Ring.inverse_inverse hy.isUnit] using
    thompsonDist_ringInverse_le hx.ringInverse hy.ringInverse

/-- Point reflection $S_a(x) = a x^{-1} a$ maps the strictly positive cone into itself. -/
theorem thompsonReflect_isStrictlyPositive {a x : A}
    (ha : IsStrictlyPositive a) (hx : IsStrictlyPositive x) :
    IsStrictlyPositive (thompsonReflect a x) := by
  rw [thompsonReflect_def]
  nth_rw 2 [← ha.isSelfAdjoint.star_eq]
  exact ha.isUnit.isStrictlyPositive_star_right_conjugate_iff.mpr hx.ringInverse

/-- For every strictly positive element $a \in A$, the point reflection $S_a$ is a Thompson
isometry on the strictly positive cone: $d_T(S_a(x), S_a(y)) = d_T(x, y)$. -/
theorem thompsonDist_thompsonReflect {a x y : A}
    (ha : IsStrictlyPositive a) (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    thompsonDist (thompsonReflect a x) (thompsonReflect a y) = thompsonDist x y := by
  rw [thompsonReflect_def, thompsonReflect_def]
  conv_lhs =>
    rw [show a * x⁻¹ʳ * a = a * x⁻¹ʳ * star a by rw [ha.isSelfAdjoint.star_eq],
      show a * y⁻¹ʳ * a = a * y⁻¹ʳ * star a by rw [ha.isSelfAdjoint.star_eq]]
  rw [thompsonDist_conj ha.isUnit hx.ringInverse hy.ringInverse, thompsonDist_ringInverse hx hy]

private lemma conjSqrt_ringInverse_thompsonReflect (a : A) {x : A} (hx : IsStrictlyPositive x) :
    CFC.conjSqrt x⁻¹ʳ (thompsonReflect a x) = (CFC.conjSqrt x⁻¹ʳ a) ^ 2 := by
  rw [thompsonReflect_def, CFC.conjSqrt_apply, CFC.conjSqrt_apply, sq]
  nth_rw 2 [← CFC.sqrt_mul_sqrt_self x⁻¹ʳ hx.ringInverse.nonneg]
  simp only [mul_assoc]

/-- **Distance-doubling identity:** for strictly positive elements $a, x \in A$,
$d_T(S_a(x), x) = 2\,d_T(x, a)$. -/
theorem thompsonDist_thompsonReflect_self {a x : A}
    (ha : IsStrictlyPositive a) (hx : IsStrictlyPositive x) :
    thompsonDist (thompsonReflect a x) x = 2 * thompsonDist x a := by
  let w : A := CFC.conjSqrt x⁻¹ʳ a
  have hw : IsStrictlyPositive w :=
    (CFC.isStrictlyPositive_conjSqrt_iff x⁻¹ʳ a hx.ringInverse).mpr ha
  rw [thompsonDist_comm (thompsonReflect_isStrictlyPositive ha hx) hx, thompsonDist_def,
    conjSqrt_ringInverse_thompsonReflect a hx, CFC.log_pow' 2 w hw,
    ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, norm_smul, Real.norm_of_nonneg zero_le_two,
    thompsonDist_def]

/-- In the strictly positive cone, $a$ is the unique fixed point of the reflection $S_a$:
$S_a(x) = x \iff x = a$. -/
theorem thompsonReflect_eq_self_iff {a x : A}
    (ha : IsStrictlyPositive a) (hx : IsStrictlyPositive x) :
    thompsonReflect a x = x ↔ x = a := by
  rw [← thompsonDist_eq_zero_iff (thompsonReflect_isStrictlyPositive ha hx) hx,
    thompsonDist_thompsonReflect_self ha hx, mul_eq_zero, or_iff_right two_ne_zero,
    thompsonDist_eq_zero_iff hx ha]

/-- The operator geometric mean $x \# y$ of strictly positive elements $x, y \in A$ is strictly
positive. -/
theorem geomMean_isStrictlyPositive {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    IsStrictlyPositive (geomMean x y) := by
  rw [geomMean_def, CFC.isStrictlyPositive_conjSqrt_iff x _ hx]
  exact IsStrictlyPositive.sqrt _
    ((CFC.isStrictlyPositive_conjSqrt_iff x⁻¹ʳ y hx.ringInverse).mpr hy)

/-- **Riccati characterization of the operator geometric mean:** for strictly positive elements
$x, y, m \in A$, $m x^{-1} m = y$ if and only if $m = x \# y$. -/
theorem thompsonReflect_eq_iff_eq_geomMean {x y m : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) (hm : IsStrictlyPositive m) :
    thompsonReflect m x = y ↔ m = geomMean x y := by
  have hw_y : IsStrictlyPositive (CFC.conjSqrt x⁻¹ʳ y) :=
    (CFC.isStrictlyPositive_conjSqrt_iff x⁻¹ʳ y hx.ringInverse).mpr hy
  have hw_m : IsStrictlyPositive (CFC.conjSqrt x⁻¹ʳ m) :=
    (CFC.isStrictlyPositive_conjSqrt_iff x⁻¹ʳ m hx.ringInverse).mpr hm
  have hinj : Function.Injective (CFC.conjSqrt x⁻¹ʳ) :=
    Function.LeftInverse.injective (fun z ↦ CFC.conjSqrt_conjSqrt_ringInverse x z hx)
  rw [← hinj.eq_iff, conjSqrt_ringInverse_thompsonReflect m hx,
    ← CFC.sq_sqrt (CFC.conjSqrt x⁻¹ʳ y) hw_y.nonneg,
    CFC.sq_eq_sq_iff _ _ hw_m.nonneg (CFC.sqrt_nonneg _), geomMean_def]
  exact ⟨fun h ↦ by rw [← h, CFC.conjSqrt_conjSqrt_ringInverse x m hx],
    fun h ↦ by rw [h, CFC.conjSqrt_ringInverse_conjSqrt x _ hx]⟩

/-- The operator geometric mean $m = x \# y$ solves the Riccati equation $m x^{-1} m = y$, i.e.,
$S_{x \# y}(x) = y$. -/
theorem thompsonReflect_geomMean {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    thompsonReflect (geomMean x y) x = y :=
  (thompsonReflect_eq_iff_eq_geomMean hx hy (geomMean_isStrictlyPositive hx hy)).mpr rfl

/-- **Symmetry of the operator geometric mean:** for strictly positive elements $x, y \in A$,
$x \# y = y \# x$. -/
theorem geomMean_comm {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    geomMean x y = geomMean y x := by
  have hm := geomMean_isStrictlyPositive hx hy
  refine (thompsonReflect_eq_iff_eq_geomMean hy hx hm).mp ?_
  nth_rw 2 [← thompsonReflect_geomMean hx hy]
  exact thompsonReflect_involutive hm hx

/-- Midpoint distance identity on the left: $d_T(x, x \# y) = \tfrac{1}{2}\,d_T(x, y)$. -/
theorem thompsonDist_geomMean_left {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    thompsonDist x (geomMean x y) = 2⁻¹ * thompsonDist x y := by
  have h := thompsonDist_thompsonReflect_self (geomMean_isStrictlyPositive hx hy) hx
  rw [thompsonReflect_geomMean hx hy, thompsonDist_comm hy hx] at h
  linarith

/-- Midpoint distance identity on the right: $d_T(y, x \# y) = \tfrac{1}{2}\,d_T(x, y)$. -/
theorem thompsonDist_geomMean_right {x y : A}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    thompsonDist y (geomMean x y) = 2⁻¹ * thompsonDist x y := by
  rw [geomMean_comm hx hy, thompsonDist_geomMean_left hy hx, thompsonDist_comm hy hx]

private lemma thompsonReflect_geomMean_mem_midpoints {x y z : A} {r : ℝ}
    (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) (hz : IsStrictlyPositive z)
    (h : thompsonDist x z ≤ r ∧ thompsonDist y z ≤ r) :
    thompsonDist x (thompsonReflect (geomMean x y) z) ≤ r ∧
      thompsonDist y (thompsonReflect (geomMean x y) z) ≤ r := by
  have hm := geomMean_isStrictlyPositive hx hy
  have hmx : thompsonReflect (geomMean x y) x = y := thompsonReflect_geomMean hx hy
  have hmy : thompsonReflect (geomMean x y) y = x := by
    nth_rw 2 [← hmx]
    exact thompsonReflect_involutive hm hx
  refine ⟨?_, ?_⟩
  · nth_rw 1 [← hmy]
    rw [thompsonDist_thompsonReflect hm hy hz]
    exact h.2
  · nth_rw 1 [← hmx]
    rw [thompsonDist_thompsonReflect hm hx hz]
    exact h.1

end ConeAndMetric

/-! ### Section 5: Väisälä's Midpoint and Reflection Preservation -/

section Vaisala

variable {A B : Type*}
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Every Thompson isometry between strictly positive cones is injective. -/
theorem injective_of_thompsonIsometry
    {Φ : {x : A // IsStrictlyPositive x} → {y : B // IsStrictlyPositive y}}
    (hiso : ∀ x y, thompsonDist (Φ x).val (Φ y).val = thompsonDist x.val y.val) :
    Function.Injective Φ := by
  intro x y hxy
  apply Subtype.ext
  rw [← thompsonDist_eq_zero_iff x.property y.property, ← hiso x y, hxy,
    thompsonDist_self (Φ y).property]

/-- Every surjective Thompson isometry between strictly positive cones is bijective. -/
theorem bijective_of_surjective_thompsonIsometry
    {Φ : {x : A // IsStrictlyPositive x} → {y : B // IsStrictlyPositive y}}
    (hsurj : Function.Surjective Φ)
    (hiso : ∀ x y, thompsonDist (Φ x).val (Φ y).val = thompsonDist x.val y.val) :
    Function.Bijective Φ :=
  ⟨injective_of_thompsonIsometry hiso, hsurj⟩

/-- Every Thompson isometry between strictly positive cones is continuous for the relative norm
topologies. -/
theorem continuous_of_thompsonIsometry
    {Φ : {x : A // IsStrictlyPositive x} → {y : B // IsStrictlyPositive y}}
    (hiso : ∀ x y, thompsonDist (Φ x).val (Φ y).val = thompsonDist x.val y.val) :
    Continuous Φ := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_subtype_rng]
  have hx₀ : Tendsto (fun z : {x : A // IsStrictlyPositive x} ↦ z.val) (𝓝 x₀) (𝓝 x₀.val) :=
    continuous_subtypeVal.continuousAt
  have hd : Tendsto (fun z : {x : A // IsStrictlyPositive x} ↦ thompsonDist z.val x₀.val)
      (𝓝 x₀) (𝓝 0) :=
    (tendsto_thompsonDist_zero_iff_tendsto_norm (fun z ↦ z.property) x₀.property).mpr hx₀
  have hd' : Tendsto (fun z : {x : A // IsStrictlyPositive x} ↦ thompsonDist (Φ z).val (Φ x₀).val)
      (𝓝 x₀) (𝓝 0) := by
    simpa only [hiso _ x₀] using hd
  exact (tendsto_thompsonDist_zero_iff_tendsto_norm (fun z ↦ (Φ z).property) (Φ x₀).property).mp hd'

/-- **Väisälä's midpoint theorem (subtype form):** every surjective Thompson isometry
$\Phi : A_+^{-1} \to B_+^{-1}$ between the strictly positive cones of unital $C^*$-algebras
preserves operator geometric means: $\Phi(x \# y) = \Phi(x) \# \Phi(y)$. -/
theorem geomMean_map_of_surjective_thompsonIsometry
    {Φ : {x : A // IsStrictlyPositive x} → {y : B // IsStrictlyPositive y}}
    (hsurj : Function.Surjective Φ)
    (hiso : ∀ x y, thompsonDist (Φ x).val (Φ y).val = thompsonDist x.val y.val)
    (x y : {x : A // IsStrictlyPositive x}) :
    (Φ ⟨geomMean x.val y.val, geomMean_isStrictlyPositive x.property y.property⟩).val =
      geomMean (Φ x).val (Φ y).val := by
  let e := Equiv.ofBijective Φ (bijective_of_surjective_thompsonIsometry hsurj hiso)
  have he_iso (u v : {x : A // IsStrictlyPositive x}) :
      thompsonDist (e u).val (e v).val = thompsonDist u.val v.val := hiso u v
  let r : ℝ := 2⁻¹ * thompsonDist x.val y.val
  let inMidA (z : {x : A // IsStrictlyPositive x}) : Prop :=
    thompsonDist x.val z.val ≤ r ∧ thompsonDist y.val z.val ≤ r
  let inMidB (w : {y : B // IsStrictlyPositive y}) : Prop :=
    thompsonDist (Φ x).val w.val ≤ r ∧ thompsonDist (Φ y).val w.val ≤ r
  have hmid_iff (z : {x : A // IsStrictlyPositive x}) : inMidB (e z) ↔ inMidA z := by
    dsimp only [inMidB, inMidA]
    change thompsonDist (e x).val (e z).val ≤ r ∧ thompsonDist (e y).val (e z).val ≤ r ↔ _
    rw [he_iso x z, he_iso y z]
  let SA (a z : {x : A // IsStrictlyPositive x}) : {x : A // IsStrictlyPositive x} :=
    ⟨thompsonReflect a.val z.val, thompsonReflect_isStrictlyPositive a.property z.property⟩
  let SB (b w : {y : B // IsStrictlyPositive y}) : {y : B // IsStrictlyPositive y} :=
    ⟨thompsonReflect b.val w.val, thompsonReflect_isStrictlyPositive b.property w.property⟩
  let m : {x : A // IsStrictlyPositive x} :=
    ⟨geomMean x.val y.val, geomMean_isStrictlyPositive x.property y.property⟩
  let m' : {y : B // IsStrictlyPositive y} :=
    ⟨geomMean (Φ x).val (Φ y).val, geomMean_isStrictlyPositive (Φ x).property (Φ y).property⟩
  let q : {y : B // IsStrictlyPositive y} := e m
  have hm_mid : inMidA m :=
    ⟨(thompsonDist_geomMean_left x.property y.property).le,
      (thompsonDist_geomMean_right x.property y.property).le⟩
  have hq_mid : inMidB q := (hmid_iff m).mpr hm_mid
  have hm'_mid : inMidB m' := by
    refine ⟨?_, ?_⟩
    · rw [thompsonDist_geomMean_left (Φ x).property (Φ y).property, hiso x y]
    · rw [thompsonDist_geomMean_right (Φ x).property (Φ y).property, hiso x y]
  have hSAm_mid {z : {x : A // IsStrictlyPositive x}} (hz : inMidA z) : inMidA (SA m z) :=
    thompsonReflect_geomMean_mem_midpoints x.property y.property z.property hz
  have hSBm'_mid {w : {y : B // IsStrictlyPositive y}} (hw : inMidB w) : inMidB (SB m' w) :=
    thompsonReflect_geomMean_mem_midpoints (Φ x).property (Φ y).property w.property hw
  let g (w : {y : B // IsStrictlyPositive y}) : {y : B // IsStrictlyPositive y} :=
    e (SA m (e.symm w))
  have hg_mid {w : {y : B // IsStrictlyPositive y}} (hw : inMidB w) : inMidB (g w) := by
    refine (hmid_iff _).mpr (hSAm_mid ((hmid_iff (e.symm w)).mp ?_))
    simpa only [e.apply_symm_apply] using hw
  have hg_fix : g q = q := by
    dsimp only [g, q]
    rw [e.symm_apply_apply]
    congr 1
    exact Subtype.ext (thompsonReflect_self m.property)
  have hg_iso (w₁ w₂ : {y : B // IsStrictlyPositive y}) :
      thompsonDist (g w₁).val (g w₂).val = thompsonDist w₁.val w₂.val := by
    dsimp only [g]
    rw [he_iso, thompsonDist_thompsonReflect m.property (e.symm w₁).property (e.symm w₂).property,
      ← he_iso,
      e.apply_symm_apply, e.apply_symm_apply]
  have hg_double (w : {y : B // IsStrictlyPositive y}) :
      thompsonDist (g w).val w.val = 2 * thompsonDist w.val q.val := by
    calc thompsonDist (g w).val w.val
        = thompsonDist (e (SA m (e.symm w))).val (e (e.symm w)).val := by rw [e.apply_symm_apply]
      _ = thompsonDist (SA m (e.symm w)).val (e.symm w).val := he_iso _ _
      _ = 2 * thompsonDist (e.symm w).val m.val :=
        thompsonDist_thompsonReflect_self m.property (e.symm w).property
      _ = 2 * thompsonDist (e (e.symm w)).val (e m).val := by rw [he_iso]
      _ = 2 * thompsonDist w.val q.val := by rw [e.apply_symm_apply]
  let u : ℕ → {y : B // IsStrictlyPositive y} :=
    Nat.rec q fun _ uk ↦ g (SB m' uk)
  let v (k : ℕ) : {y : B // IsStrictlyPositive y} := SB m' (u k)
  let δ : ℝ := thompsonDist q.val m'.val
  let a (k : ℕ) : ℝ := thompsonDist (u k).val m'.val
  let b (k : ℕ) : ℝ := thompsonDist (v k).val q.val
  have hind (k : ℕ) : inMidB (u k) ∧ δ ≤ b k - a k ∧ (2 * (k : ℝ) + 1) * δ ≤ a k := by
    induction k with
    | zero =>
      refine ⟨hq_mid, ?_, ?_⟩
      · have hb0 : b 0 = 2 * δ := thompsonDist_thompsonReflect_self m'.property q.property
        have ha0 : a 0 = δ := rfl
        linarith
      · have ha0 : a 0 = δ := rfl
        simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, ha0, le_rfl]
    | succ k ih =>
      obtain ⟨huk_mid, hba, hak⟩ := ih
      have hvk_mid : inMidB (v k) := hSBm'_mid huk_mid
      have huk1_mid : inMidB (u (k + 1)) := hg_mid hvk_mid
      have h1 : 2 * b k ≤ a (k + 1) + a k := by
        have hdouble : thompsonDist (u (k + 1)).val (v k).val = 2 * b k := hg_double (v k)
        have hvm' : thompsonDist m'.val (v k).val = a k := by
          have hm'_fix : SB m' m' = m' := Subtype.ext (thompsonReflect_self m'.property)
          calc thompsonDist m'.val (v k).val
              = thompsonDist (SB m' m').val (SB m' (u k)).val := by rw [hm'_fix]
            _ = thompsonDist m'.val (u k).val :=
              thompsonDist_thompsonReflect m'.property m'.property (u k).property
            _ = a k := thompsonDist_comm m'.property (u k).property
        calc 2 * b k = thompsonDist (u (k + 1)).val (v k).val := hdouble.symm
          _ ≤ thompsonDist (u (k + 1)).val m'.val + thompsonDist m'.val (v k).val :=
              thompsonDist_triangle (u (k + 1)).property m'.property (v k).property
          _ = a (k + 1) + a k := by rw [hvm']
      have hak1_sub : δ ≤ a (k + 1) - b k := by linarith
      have h2 : 2 * a (k + 1) ≤ b (k + 1) + b k := by
        have hdouble : thompsonDist (v (k + 1)).val (u (k + 1)).val = 2 * a (k + 1) :=
          thompsonDist_thompsonReflect_self m'.property (u (k + 1)).property
        have hqu : thompsonDist q.val (u (k + 1)).val = b k := by
          calc thompsonDist q.val (u (k + 1)).val
              = thompsonDist (g q).val (g (v k)).val := by rw [hg_fix]
            _ = thompsonDist q.val (v k).val := hg_iso q (v k)
            _ = b k := thompsonDist_comm q.property (v k).property
        calc 2 * a (k + 1) = thompsonDist (v (k + 1)).val (u (k + 1)).val := hdouble.symm
          _ ≤ thompsonDist (v (k + 1)).val q.val + thompsonDist q.val (u (k + 1)).val :=
              thompsonDist_triangle (v (k + 1)).property q.property (u (k + 1)).property
          _ = b (k + 1) + b k := by rw [hqu]
      refine ⟨huk1_mid, by linarith, ?_⟩
      push_cast
      linarith
  have hδ0 : δ = 0 := by
    by_contra hδ
    have hδ_pos : 0 < δ := lt_of_le_of_ne (thompsonDist_nonneg _ _) (Ne.symm hδ)
    obtain ⟨k, hk⟩ := exists_nat_gt (r / δ)
    obtain ⟨huk_mid, -, hak⟩ := hind k
    have hak_le : a k ≤ 2 * r := by
      calc a k ≤ thompsonDist (u k).val (Φ x).val + thompsonDist (Φ x).val m'.val :=
            thompsonDist_triangle (u k).property (Φ x).property m'.property
        _ = thompsonDist (Φ x).val (u k).val + thompsonDist (Φ x).val m'.val := by
            rw [thompsonDist_comm (u k).property (Φ x).property]
        _ ≤ r + r := add_le_add huk_mid.1 hm'_mid.1
        _ = 2 * r := by ring
    have hr_lt : r < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
    linarith
  exact (thompsonDist_eq_zero_iff q.property m'.property).mp hδ0

/-- **Väisälä's reflection theorem (subtype form):** every surjective Thompson isometry
$\Phi : A_+^{-1} \to B_+^{-1}$ between the strictly positive cones of unital $C^*$-algebras
preserves point reflections: $\Phi(a x^{-1} a) = \Phi(a)\,\Phi(x)^{-1}\,\Phi(a)$. -/
theorem thompsonReflect_map_of_surjective_thompsonIsometry
    {Φ : {x : A // IsStrictlyPositive x} → {y : B // IsStrictlyPositive y}}
    (hsurj : Function.Surjective Φ)
    (hiso : ∀ x y, thompsonDist (Φ x).val (Φ y).val = thompsonDist x.val y.val)
    (a x : {x : A // IsStrictlyPositive x}) :
    (Φ ⟨thompsonReflect a.val x.val,
      thompsonReflect_isStrictlyPositive a.property x.property⟩).val =
      thompsonReflect (Φ a).val (Φ x).val := by
  let y : {x : A // IsStrictlyPositive x} :=
    ⟨thompsonReflect a.val x.val, thompsonReflect_isStrictlyPositive a.property x.property⟩
  have ha_eq : a = ⟨geomMean x.val y.val, geomMean_isStrictlyPositive x.property y.property⟩ :=
    Subtype.ext <| (thompsonReflect_eq_iff_eq_geomMean x.property y.property a.property).mp rfl
  have hΦa : (Φ a).val = geomMean (Φ x).val (Φ y).val := by
    rw [ha_eq, geomMean_map_of_surjective_thompsonIsometry hsurj hiso x y]
  exact ((thompsonReflect_eq_iff_eq_geomMean (Φ x).property (Φ y).property
    (Φ a).property).mpr hΦa).symm

/-- Unbundled injectivity: any map $\Phi : A \to B$ preserving `thompsonDist` on strictly positive
elements is injective on $\{x : A \mid \mathrm{IsStrictlyPositive}\,x\}$. -/
theorem injOn_of_thompsonIsometry {Φ : A → B}
    (hmaps : Set.MapsTo Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hiso : ∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (Φ x) (Φ y) = thompsonDist x y) :
    Set.InjOn Φ {x : A | IsStrictlyPositive x} := by
  intro x hx y hy hxy
  let Φ' : {z : A // IsStrictlyPositive z} → {w : B // IsStrictlyPositive w} :=
    fun z ↦ ⟨Φ z.val, hmaps z.property⟩
  have hinj := injective_of_thompsonIsometry (Φ :=
    Φ') fun u v ↦ hiso u.val v.val u.property v.property
  exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext hxy))

/-- Unbundled norm continuity: any map $\Phi : A \to B$ mapping the strictly positive cone into the
strictly positive cone and preserving `thompsonDist` is norm-continuous on
$\{x : A \mid \mathrm{IsStrictlyPositive}\,x\}$. -/
theorem continuousOn_of_thompsonIsometry {Φ : A → B}
    (hmaps : Set.MapsTo Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hiso : ∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (Φ x) (Φ y) = thompsonDist x y) :
    ContinuousOn Φ {x : A | IsStrictlyPositive x} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let Φ' : {z : A // IsStrictlyPositive z} → {w : B // IsStrictlyPositive w} :=
    fun z ↦ ⟨Φ z.val, hmaps z.property⟩
  have hcont := continuous_of_thompsonIsometry (Φ :=
    Φ') fun u v ↦ hiso u.val v.val u.property v.property
  exact continuous_subtypeVal.comp hcont

/-- **Väisälä's midpoint theorem (unbundled form):** if $\Phi : A \to B$ maps the strictly positive
cone of $A$ surjectively onto the strictly positive cone of $B$ and preserves `thompsonDist`, then
$\Phi(x \# y) = \Phi(x) \# \Phi(y)$ for all strictly positive $x, y \in A$. -/
theorem map_geomMean_of_surjOn_thompsonIsometry {Φ : A → B}
    (hmaps : Set.MapsTo Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hsurj : Set.SurjOn Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hiso : ∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (Φ x) (Φ y) = thompsonDist x y)
    {x y : A} (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    Φ (geomMean x y) = geomMean (Φ x) (Φ y) := by
  let Φ' : {z : A // IsStrictlyPositive z} → {w : B // IsStrictlyPositive w} :=
    fun z ↦ ⟨Φ z.val, hmaps z.property⟩
  have hsurj' : Function.Surjective Φ' := fun w ↦ by
    obtain ⟨z, hz, hzw⟩ := hsurj w.property
    exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩
  exact geomMean_map_of_surjective_thompsonIsometry hsurj'
    (fun u v ↦ hiso u.val v.val u.property v.property) ⟨x, hx⟩ ⟨y, hy⟩

/-- **Väisälä's reflection theorem (unbundled form):** if $\Phi : A \to B$ maps the strictly
positive cone of $A$ surjectively onto the strictly positive cone of $B$ and preserves
`thompsonDist`, then $\Phi(a x^{-1} a) = \Phi(a)\,\Phi(x)^{-1}\,\Phi(a)$ for all strictly positive
$a, x \in A$. -/
theorem map_thompsonReflect_of_surjOn_thompsonIsometry {Φ : A → B}
    (hmaps : Set.MapsTo Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hsurj : Set.SurjOn Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hiso : ∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (Φ x) (Φ y) = thompsonDist x y)
    {a x : A} (ha : IsStrictlyPositive a) (hx : IsStrictlyPositive x) :
    Φ (thompsonReflect a x) = thompsonReflect (Φ a) (Φ x) := by
  let Φ' : {z : A // IsStrictlyPositive z} → {w : B // IsStrictlyPositive w} :=
    fun z ↦ ⟨Φ z.val, hmaps z.property⟩
  have hsurj' : Function.Surjective Φ' := fun w ↦ by
    obtain ⟨z, hz, hzw⟩ := hsurj w.property
    exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩
  exact thompsonReflect_map_of_surjective_thompsonIsometry hsurj'
    (fun u v ↦ hiso u.val v.val u.property v.property) ⟨a, ha⟩ ⟨x, hx⟩

/-- A unital ($\Phi(1) = 1$) surjective Thompson isometry preserves operator inverses on the
strictly positive cone: $\Phi(x^{-1}) = \Phi(x)^{-1}$. -/
theorem map_ringInverse_of_surjOn_thompsonIsometry_of_map_one {Φ : A → B}
    (hmaps : Set.MapsTo Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hsurj : Set.SurjOn Φ {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y})
    (hiso : ∀ x y, IsStrictlyPositive x → IsStrictlyPositive y →
      thompsonDist (Φ x) (Φ y) = thompsonDist x y)
    (h1 : Φ 1 = 1) {x : A} (hx : IsStrictlyPositive x) :
    Φ x⁻¹ʳ = (Φ x)⁻¹ʳ := by
  have h1A : IsStrictlyPositive (1 : A) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩
  simpa only [thompsonReflect_one_left, h1] using
    map_thompsonReflect_of_surjOn_thompsonIsometry hmaps hsurj hiso h1A hx

end Vaisala

end CStarAlgebra
