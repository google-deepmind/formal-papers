module

public import PaperLib.Topology.FixedPoint.ExpansiveBase
public import PaperLib.Topology.FixedPoint.WeakContraction

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Expansive Mappings and Generalized $(\varphi, \eta)$-Expansive Fixed-Point Theory

This module develops expansive fixed-point theory on metric and partially ordered metric spaces on
top of `PaperLib.Topology.FixedPoint.ExpansiveBase`, covering Wang $q$-expansive mappings,
ordered and unordered $(\varphi, \eta)$-expansive mappings, ordered $(\theta, \eta)$-expansive
mappings with Jleli–Samet $\Theta$ controls, relative $(\varphi, \eta)$-expansive pairs, Wang's
expansive fixed-point theorem, the Popescu–Păcurar ordered $(\varphi, \eta)$-expansive fixed-point
theorem and its Yeşilkaya–Aydın $\theta$-expansive specialization, the continuous unordered
$(\varphi, \eta)$-expansive uniqueness theorem, and the common fixed-point theorem for weakly
compatible $(\varphi, \eta)$-expansive pairs.

## Main declarations

- `IsExpansiveWith`, `IsOrderedPhiExpansiveWith`, `IsOrderedPhiExpansive`, `IsPhiExpansiveWith`,
  `IsPhiExpansive`, `IsPhiExpansiveWrtWith`, `IsPhiExpansiveWrt`, `IsOrderedThetaExpansiveWith`,
  `IsOrderedThetaExpansive`: expansive mapping predicates and comparison bridges.
- `IsExpansiveWith.existsUnique_fixedPt`, `IsExpansiveWith.fixedPoint`,
  `IsExpansiveWith.isFixedPt_fixedPoint`, `IsExpansiveWith.eq_fixedPoint_of_isFixedPt`:
  Wang's expansive fixed-point theorem, positive model `2 * x`, and negative witness `id`.
- `IsOrderedPhiExpansiveWith.exists_fixedPt`, `IsOrderedPhiExpansive.exists_fixedPt`,
  `IsOrderedThetaExpansiveWith.exists_fixedPt`, `IsOrderedThetaExpansive.exists_fixedPt`:
  Popescu–Păcurar ordered $(\varphi, \eta)$-expansive theorem and Yeşilkaya–Aydın specialization.
- `IsPhiExpansiveWith.existsUnique_fixedPt`, `IsPhiExpansive.existsUnique_fixedPt`:
  continuous surjective $(\varphi, \eta)$-expansive fixed-point uniqueness theorem.
- `IsPhiExpansiveWrtWith.existsUnique_commonFixedPt`,
  `IsPhiExpansiveWrt.existsUnique_commonFixedPt`,
  `exists_nontrivial_isPhiExpansiveWrt_commonFixedPt`: common fixed-point theorem for weakly
  compatible pairs and non-commuting witness $U(x) = -2x$, $V(x) = |x|$.

## References

* Ovidiu Popescu, Cristina Maria Pacurar, *Some remarks on expansive mappings in metric spaces*,
  arXiv:2307.04524 (2023) (source licensed under CC BY 4.0).
-/

public section

section ExpansiveDefinitions

open Set

variable {X : Type*} {φ θ : ℝ → ℝ} {η q : ℝ} {U V : X → X}

/-- A self-mapping $U : X \to X$ on a pseudometric space is *$q$-expansive* (Wang 1984) if
$1 < q$ and $q \, d(x, y) \le d(U x, U y)$ for all $x, y \in X$. -/
@[expose]
def IsExpansiveWith [PseudoMetricSpace X] (q : ℝ) (U : X → X) : Prop :=
  1 < q ∧ ∀ x y : X, q * dist x y ≤ dist (U x) (U y)

/-- Unfolding identity for `IsExpansiveWith`. -/
lemma isExpansiveWith_def [PseudoMetricSpace X] (q : ℝ) (U : X → X) :
    IsExpansiveWith q U = (1 < q ∧ ∀ x y : X, q * dist x y ≤ dist (U x) (U y)) := rfl

/-- Unfolding characterization of `IsExpansiveWith`. -/
@[grind =]
lemma isExpansiveWith_iff [PseudoMetricSpace X] :
    IsExpansiveWith q U ↔ 1 < q ∧ ∀ x y : X, q * dist x y ≤ dist (U x) (U y) := Iff.rfl

/-- The expansion constant of a $q$-expansive mapping satisfies $1 < q$. -/
lemma IsExpansiveWith.one_lt [PseudoMetricSpace X] (hU : IsExpansiveWith q U) : 1 < q := hU.1

/-- Fundamental distance expansion inequality $q \, d(x, y) \le d(U x, U y)$ for a $q$-expansive
mapping. -/
lemma IsExpansiveWith.mul_dist_le [PseudoMetricSpace X] (hU : IsExpansiveWith q U) (x y : X) :
    q * dist x y ≤ dist (U x) (U y) := hU.2 x y

/-- Every $q$-expansive self-map on a metric space is injective. -/
lemma IsExpansiveWith.injective [MetricSpace X] (hU : IsExpansiveWith q U) :
    Function.Injective U := fun x y hxy ↦ by
  have hle : q * dist x y ≤ 0 := by simpa [hxy] using hU.2 x y
  exact dist_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle (lt_trans zero_lt_one hU.1)) dist_nonneg)

/-- Any two fixed points of a $q$-expansive self-map on a metric space coincide. -/
theorem IsExpansiveWith.eq_of_isFixedPt [MetricSpace X] (hU : IsExpansiveWith q U)
    {p₁ p₂ : X} (hp₁ : Function.IsFixedPt U p₁) (hp₂ : Function.IsFixedPt U p₂) : p₁ = p₂ := by
  have hle : q * dist p₁ p₂ ≤ dist p₁ p₂ := by simpa only [hp₁.eq, hp₂.eq] using hU.2 p₁ p₂
  exact dist_eq_zero.mp (by nlinarith [hU.1, dist_nonneg (x := p₁) (y := p₂)])

/-- The fixed-point set of a $q$-expansive self-map on a metric space is a subsingleton. -/
theorem IsExpansiveWith.subsingleton_fixedPoints [MetricSpace X] (hU : IsExpansiveWith q U) :
    (Function.fixedPoints U).Subsingleton := fun _ hp₁ _ hp₂ ↦ hU.eq_of_isFixedPt hp₁ hp₂

/-- Ordered $(\varphi, \eta)$-expansive mapping on a preordered pseudometric space. -/
@[expose]
def IsOrderedPhiExpansiveWith [PseudoMetricSpace X] [Preorder X]
    (φ : ℝ → ℝ) (η : ℝ) (U : X → X) : Prop :=
  (∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η ∧
    ∀ x y : X, x ≤ y → 0 < dist x y → 0 < dist (U x) (U y) →
      (φ (dist x y)) ^ η ≤ φ (dist (U x) (U y))

/-- Unfolding identity for `IsOrderedPhiExpansiveWith`. -/
lemma isOrderedPhiExpansiveWith_def [PseudoMetricSpace X] [Preorder X]
    (φ : ℝ → ℝ) (η : ℝ) (U : X → X) :
    IsOrderedPhiExpansiveWith φ η U =
      ((∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η ∧
        ∀ x y : X, x ≤ y → 0 < dist x y → 0 < dist (U x) (U y) →
          (φ (dist x y)) ^ η ≤ φ (dist (U x) (U y))) := rfl

/-- Unfolding characterization of `IsOrderedPhiExpansiveWith`. -/
@[grind =]
lemma isOrderedPhiExpansiveWith_iff [PseudoMetricSpace X] [Preorder X] :
    IsOrderedPhiExpansiveWith φ η U ↔
      (∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η ∧
        ∀ x y : X, x ≤ y → 0 < dist x y → 0 < dist (U x) (U y) →
          (φ (dist x y)) ^ η ≤ φ (dist (U x) (U y)) :=
  Iff.rfl

/-- Strict $> 1$ bound on the control function $\varphi$ over $(0, \infty)$. -/
lemma IsOrderedPhiExpansiveWith.one_lt [PseudoMetricSpace X] [Preorder X]
    (hU : IsOrderedPhiExpansiveWith φ η U) {t : ℝ} (ht : 0 < t) : 1 < φ t := hU.1 t ht

/-- Monotonicity of the control function $\varphi$ on $(0, \infty)$. -/
lemma IsOrderedPhiExpansiveWith.monotoneOn [PseudoMetricSpace X] [Preorder X]
    (hU : IsOrderedPhiExpansiveWith φ η U) : MonotoneOn φ (Ioi 0) := hU.2.1

/-- The exponent of an ordered $(\varphi, \eta)$-expansive mapping satisfies $1 < \eta$. -/
lemma IsOrderedPhiExpansiveWith.one_lt_eta [PseudoMetricSpace X] [Preorder X]
    (hU : IsOrderedPhiExpansiveWith φ η U) : 1 < η := hU.2.2.1

/-- Power expansion inequality for an ordered $(\varphi, \eta)$-expansive mapping on comparable
points with $0 < d(x, y)$ and $0 < d(U x, U y)$. -/
lemma IsOrderedPhiExpansiveWith.rpow_le [PseudoMetricSpace X] [Preorder X]
    (hU : IsOrderedPhiExpansiveWith φ η U) {x y : X} (hxy : x ≤ y)
    (hpos : 0 < dist x y) (hUpos : 0 < dist (U x) (U y)) :
    (φ (dist x y)) ^ η ≤ φ (dist (U x) (U y)) := hU.2.2.2 x y hxy hpos hUpos

/-- Ordered $(\varphi, \eta)$-expansiveness is preserved when replacing $\varphi$ by a function
agreeing on $(0, \infty)$. -/
theorem IsOrderedPhiExpansiveWith.congr [PseudoMetricSpace X] [Preorder X] {φ₁ φ₂ : ℝ → ℝ}
    (hU : IsOrderedPhiExpansiveWith φ₁ η U) (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsOrderedPhiExpansiveWith φ₂ η U := by
  refine ⟨fun t ht ↦ heq ht ▸ hU.1 t ht, hU.2.1.congr heq, hU.2.2.1,
    fun x y hxy hpos hUpos ↦ ?_⟩
  rw [← heq hpos, ← heq hUpos]
  exact hU.2.2.2 x y hxy hpos hUpos

/-- Congruence equivalence for `IsOrderedPhiExpansiveWith` along control functions agreeing on
$(0, \infty)$. -/
theorem isOrderedPhiExpansiveWith_congr [PseudoMetricSpace X] [Preorder X] {φ₁ φ₂ : ℝ → ℝ}
    (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsOrderedPhiExpansiveWith φ₁ η U ↔ IsOrderedPhiExpansiveWith φ₂ η U :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Existential ordered $\varphi$-expansiveness. -/
@[expose]
def IsOrderedPhiExpansive [PseudoMetricSpace X] [Preorder X] (U : X → X) : Prop :=
  ∃ φ η, IsOrderedPhiExpansiveWith φ η U

/-- Unfolding identity for `IsOrderedPhiExpansive`. -/
lemma isOrderedPhiExpansive_def [PseudoMetricSpace X] [Preorder X] (U : X → X) :
    IsOrderedPhiExpansive U = ∃ φ η, IsOrderedPhiExpansiveWith φ η U := rfl

/-- Unfolding characterization of `IsOrderedPhiExpansive`. -/
@[grind =]
lemma isOrderedPhiExpansive_iff [PseudoMetricSpace X] [Preorder X] :
    IsOrderedPhiExpansive U ↔ ∃ φ η, IsOrderedPhiExpansiveWith φ η U := Iff.rfl

/-- Witness constructor for existential ordered $\varphi$-expansiveness from explicit $(\varphi,
\eta)$. -/
lemma IsOrderedPhiExpansiveWith.isOrderedPhiExpansive [PseudoMetricSpace X] [Preorder X]
    (hU : IsOrderedPhiExpansiveWith φ η U) : IsOrderedPhiExpansive U := ⟨φ, η, hU⟩

/-- Unordered $(\varphi, \eta)$-expansive mapping on a pseudometric space. -/
@[expose]
def IsPhiExpansiveWith [PseudoMetricSpace X] (φ : ℝ → ℝ) (η : ℝ) (U : X → X) : Prop :=
  (∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η ∧
    ∀ x y : X, 0 < dist x y → 0 < dist (U x) (U y) → (φ (dist x y)) ^ η ≤ φ (dist (U x) (U y))

/-- Unfolding identity for `IsPhiExpansiveWith`. -/
lemma isPhiExpansiveWith_def [PseudoMetricSpace X] (φ : ℝ → ℝ) (η : ℝ) (U : X → X) :
    IsPhiExpansiveWith φ η U =
      ((∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η ∧
        ∀ x y : X, 0 < dist x y → 0 < dist (U x) (U y) →
          (φ (dist x y)) ^ η ≤ φ (dist (U x) (U y))) := rfl

/-- Unfolding characterization of `IsPhiExpansiveWith`. -/
@[grind =]
lemma isPhiExpansiveWith_iff [PseudoMetricSpace X] :
    IsPhiExpansiveWith φ η U ↔
      (∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η ∧
        ∀ x y : X, 0 < dist x y → 0 < dist (U x) (U y) →
          (φ (dist x y)) ^ η ≤ φ (dist (U x) (U y)) := Iff.rfl

/-- Strict $> 1$ bound on the control function $\varphi$ over $(0, \infty)$. -/
lemma IsPhiExpansiveWith.one_lt [PseudoMetricSpace X] (hU : IsPhiExpansiveWith φ η U)
    {t : ℝ} (ht : 0 < t) : 1 < φ t := hU.1 t ht

/-- Monotonicity of the control function $\varphi$ on $(0, \infty)$. -/
lemma IsPhiExpansiveWith.monotoneOn [PseudoMetricSpace X] (hU : IsPhiExpansiveWith φ η U) :
    MonotoneOn φ (Ioi 0) := hU.2.1

/-- The exponent of a $(\varphi, \eta)$-expansive mapping satisfies $1 < \eta$. -/
lemma IsPhiExpansiveWith.one_lt_eta [PseudoMetricSpace X] (hU : IsPhiExpansiveWith φ η U) :
    1 < η := hU.2.2.1

/-- Power expansion inequality for a $(\varphi, \eta)$-expansive mapping on points with
$0 < d(x, y)$ and $0 < d(U x, U y)$. -/
lemma IsPhiExpansiveWith.rpow_le [PseudoMetricSpace X] (hU : IsPhiExpansiveWith φ η U)
    {x y : X} (hpos : 0 < dist x y) (hUpos : 0 < dist (U x) (U y)) :
    (φ (dist x y)) ^ η ≤ φ (dist (U x) (U y)) :=
  hU.2.2.2 x y hpos hUpos

/-- Every unordered $(\varphi, \eta)$-expansive mapping is ordered $(\varphi, \eta)$-expansive
with respect to any preorder. -/
lemma IsPhiExpansiveWith.isOrderedPhiExpansiveWith [PseudoMetricSpace X] [Preorder X]
    (hU : IsPhiExpansiveWith φ η U) : IsOrderedPhiExpansiveWith φ η U :=
  ⟨hU.1, hU.2.1, hU.2.2.1, fun x y _ hpos hUpos ↦ hU.2.2.2 x y hpos hUpos⟩

/-- Any two fixed points of a $(\varphi, \eta)$-expansive self-map on a metric space coincide. -/
theorem IsPhiExpansiveWith.eq_of_isFixedPt [MetricSpace X] (hU : IsPhiExpansiveWith φ η U)
    {p₁ p₂ : X} (hp₁ : Function.IsFixedPt U p₁) (hp₂ : Function.IsFixedPt U p₂) : p₁ = p₂ := by
  by_contra hne
  have hpos : 0 < dist p₁ p₂ := dist_pos.mpr hne
  have hUpos : 0 < dist (U p₁) (U p₂) := by simpa only [hp₁.eq, hp₂.eq] using hpos
  have hineq : (φ (dist p₁ p₂)) ^ η ≤ φ (dist p₁ p₂) := by
    simpa only [hp₁.eq, hp₂.eq] using hU.rpow_le hpos hUpos
  have hpow : φ (dist p₁ p₂) < (φ (dist p₁ p₂)) ^ η := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (hU.one_lt hpos) hU.one_lt_eta
  linarith

/-- The fixed-point set of a $(\varphi, \eta)$-expansive self-map on a metric space is a
subsingleton. -/
theorem IsPhiExpansiveWith.subsingleton_fixedPoints [MetricSpace X]
    (hU : IsPhiExpansiveWith φ η U) : (Function.fixedPoints U).Subsingleton :=
  fun _ hp₁ _ hp₂ ↦ hU.eq_of_isFixedPt hp₁ hp₂

/-- Unordered $(\varphi, \eta)$-expansiveness is preserved when replacing $\varphi$ by a function
agreeing on $(0, \infty)$. -/
theorem IsPhiExpansiveWith.congr [PseudoMetricSpace X] {φ₁ φ₂ : ℝ → ℝ}
    (hU : IsPhiExpansiveWith φ₁ η U) (heq : EqOn φ₁ φ₂ (Ioi 0)) : IsPhiExpansiveWith φ₂ η U := by
  refine ⟨fun t ht ↦ heq ht ▸ hU.1 t ht, hU.2.1.congr heq, hU.2.2.1, fun x y hpos hUpos ↦ ?_⟩
  rw [← heq hpos, ← heq hUpos]
  exact hU.2.2.2 x y hpos hUpos

/-- Congruence equivalence for `IsPhiExpansiveWith` along control functions agreeing on
$(0, \infty)$. -/
theorem isPhiExpansiveWith_congr [PseudoMetricSpace X] {φ₁ φ₂ : ℝ → ℝ}
    (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsPhiExpansiveWith φ₁ η U ↔ IsPhiExpansiveWith φ₂ η U :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Every Wang $q$-expansive mapping is $(\exp, q)$-expansive. -/
theorem IsExpansiveWith.isPhiExpansiveWith [PseudoMetricSpace X] (hU : IsExpansiveWith q U) :
    IsPhiExpansiveWith Real.exp q U := by
  refine ⟨fun t ht ↦ Real.one_lt_exp_iff.mpr ht, Real.exp_monotone.monotoneOn _, hU.1,
    fun x y _ _ ↦ ?_⟩
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  exact Real.exp_le_exp.mpr (hU.2 x y)

/-- Existential $\varphi$-expansiveness. -/
@[expose]
def IsPhiExpansive [PseudoMetricSpace X] (U : X → X) : Prop := ∃ φ η, IsPhiExpansiveWith φ η U

/-- Unfolding identity for `IsPhiExpansive`. -/
lemma isPhiExpansive_def [PseudoMetricSpace X] (U : X → X) :
    IsPhiExpansive U = ∃ φ η, IsPhiExpansiveWith φ η U := rfl

/-- Unfolding characterization of `IsPhiExpansive`. -/
@[grind =]
lemma isPhiExpansive_iff [PseudoMetricSpace X] :
    IsPhiExpansive U ↔ ∃ φ η, IsPhiExpansiveWith φ η U := Iff.rfl

/-- Witness constructor for existential $\varphi$-expansiveness from explicit $(\varphi, \eta)$. -/
lemma IsPhiExpansiveWith.isPhiExpansive [PseudoMetricSpace X] (hU : IsPhiExpansiveWith φ η U) :
    IsPhiExpansive U := ⟨φ, η, hU⟩

/-- Every unordered $\varphi$-expansive mapping is ordered $\varphi$-expansive with respect to
any preorder. -/
lemma IsPhiExpansive.isOrderedPhiExpansive [PseudoMetricSpace X] [Preorder X]
    (hU : IsPhiExpansive U) : IsOrderedPhiExpansive U :=
  let ⟨φ, η, h⟩ := hU; ⟨φ, η, h.isOrderedPhiExpansiveWith⟩

/-- Any two fixed points of a $\varphi$-expansive self-map on a metric space coincide. -/
theorem IsPhiExpansive.eq_of_isFixedPt [MetricSpace X] (hU : IsPhiExpansive U)
    {p₁ p₂ : X} (hp₁ : Function.IsFixedPt U p₁) (hp₂ : Function.IsFixedPt U p₂) : p₁ = p₂ :=
  let ⟨_, _, h⟩ := hU; h.eq_of_isFixedPt hp₁ hp₂

/-- The fixed-point set of a $\varphi$-expansive self-map on a metric space is a subsingleton. -/
theorem IsPhiExpansive.subsingleton_fixedPoints [MetricSpace X] (hU : IsPhiExpansive U) :
    (Function.fixedPoints U).Subsingleton := fun _ hp₁ _ hp₂ ↦ hU.eq_of_isFixedPt hp₁ hp₂

/-- Relative $(\varphi, \eta)$-expansiveness of $U$ with respect to a companion map $V$. -/
@[expose]
def IsPhiExpansiveWrtWith [PseudoMetricSpace X] (φ : ℝ → ℝ) (η : ℝ) (U V : X → X) : Prop :=
  (∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η ∧
    ∀ x y : X, 0 < dist (V x) (V y) →
      0 < dist (U x) (U y) ∧ (φ (dist (V x) (V y))) ^ η ≤ φ (dist (U x) (U y))

/-- Unfolding identity for `IsPhiExpansiveWrtWith`. -/
lemma isPhiExpansiveWrtWith_def [PseudoMetricSpace X] (φ : ℝ → ℝ) (η : ℝ) (U V : X → X) :
    IsPhiExpansiveWrtWith φ η U V =
      ((∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η ∧
        ∀ x y : X, 0 < dist (V x) (V y) →
          0 < dist (U x) (U y) ∧ (φ (dist (V x) (V y))) ^ η ≤ φ (dist (U x) (U y))) := rfl

/-- Unfolding characterization of `IsPhiExpansiveWrtWith`. -/
@[grind =]
lemma isPhiExpansiveWrtWith_iff [PseudoMetricSpace X] :
    IsPhiExpansiveWrtWith φ η U V ↔
      (∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η ∧
        ∀ x y : X, 0 < dist (V x) (V y) →
          0 < dist (U x) (U y) ∧ (φ (dist (V x) (V y))) ^ η ≤ φ (dist (U x) (U y)) := Iff.rfl

/-- Strict $> 1$ bound on the control function $\varphi$ over $(0, \infty)$. -/
lemma IsPhiExpansiveWrtWith.one_lt [PseudoMetricSpace X] (hUV : IsPhiExpansiveWrtWith φ η U V)
    {t : ℝ} (ht : 0 < t) : 1 < φ t := hUV.1 t ht

/-- Monotonicity of the control function $\varphi$ on $(0, \infty)$. -/
lemma IsPhiExpansiveWrtWith.monotoneOn [PseudoMetricSpace X]
    (hUV : IsPhiExpansiveWrtWith φ η U V) : MonotoneOn φ (Ioi 0) := hUV.2.1

/-- The exponent of a $(\varphi, \eta)$-expansive pair satisfies $1 < \eta$. -/
lemma IsPhiExpansiveWrtWith.one_lt_eta [PseudoMetricSpace X]
    (hUV : IsPhiExpansiveWrtWith φ η U V) : 1 < η := hUV.2.2.1

/-- Positivity of $d(U x, U y)$ whenever $0 < d(V x, V y)$ for a $(\varphi, \eta)$-expansive
pair $(U, V)$. -/
lemma IsPhiExpansiveWrtWith.dist_apply_pos [PseudoMetricSpace X]
    (hUV : IsPhiExpansiveWrtWith φ η U V) {x y : X} (hV : 0 < dist (V x) (V y)) :
    0 < dist (U x) (U y) :=
  (hUV.2.2.2 x y hV).1

/-- Power expansion inequality for a $(\varphi, \eta)$-expansive pair $(U, V)$ whenever
$0 < d(V x, V y)$. -/
lemma IsPhiExpansiveWrtWith.rpow_le [PseudoMetricSpace X] (hUV : IsPhiExpansiveWrtWith φ η U V)
    {x y : X} (hV : 0 < dist (V x) (V y)) :
    (φ (dist (V x) (V y))) ^ η ≤ φ (dist (U x) (U y)) :=
  (hUV.2.2.2 x y hV).2

/-- Relative $(\varphi, \eta)$-expansiveness with respect to `id` implies unordered
$(\varphi, \eta)$-expansiveness. -/
lemma IsPhiExpansiveWrtWith.isPhiExpansiveWith_of_id [PseudoMetricSpace X]
    (hU : IsPhiExpansiveWrtWith φ η U id) : IsPhiExpansiveWith φ η U :=
  ⟨hU.1, hU.2.1, hU.2.2.1, fun _ _ hpos _ ↦ hU.rpow_le hpos⟩

/-- Relative $(\varphi, \eta)$-expansiveness of any map $U$ with respect to a constant map holds
trivially whenever $\varphi > 1$ and nondecreasing on $(0, \infty)$ and $1 < \eta$. -/
theorem isPhiExpansiveWrtWith_const_right [PseudoMetricSpace X] {c : X} :
    IsPhiExpansiveWrtWith φ η U (fun _ ↦ c) ↔
      (∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2, fun _ _ hpos ↦ by simp at hpos⟩⟩

/-- Every constant map is $(\varphi, \eta)$-expansive only vacuously (it is always so on any space
because $0 < d(c, c)$ never holds). -/
theorem isPhiExpansiveWith_const [PseudoMetricSpace X] {c : X} :
    IsPhiExpansiveWith φ η (fun _ : X ↦ c) ↔
      (∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2, fun _ _ _ hpos ↦ by simp at hpos⟩⟩

/-- Relative $(\varphi, \eta)$-expansiveness is preserved when replacing $\varphi$ by a function
agreeing on $(0, \infty)$. -/
theorem IsPhiExpansiveWrtWith.congr [PseudoMetricSpace X] {φ₁ φ₂ : ℝ → ℝ}
    (hUV : IsPhiExpansiveWrtWith φ₁ η U V) (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsPhiExpansiveWrtWith φ₂ η U V := by
  refine ⟨fun t ht ↦ heq ht ▸ hUV.1 t ht, hUV.2.1.congr heq, hUV.2.2.1, fun x y hV ↦ ?_⟩
  obtain ⟨hpos, hle⟩ := hUV.2.2.2 x y hV
  refine ⟨hpos, ?_⟩
  rwa [← heq hV, ← heq hpos]

/-- Congruence equivalence for `IsPhiExpansiveWrtWith` along control functions agreeing on
$(0, \infty)$. -/
theorem isPhiExpansiveWrtWith_congr [PseudoMetricSpace X] {φ₁ φ₂ : ℝ → ℝ}
    (heq : EqOn φ₁ φ₂ (Ioi 0)) :
    IsPhiExpansiveWrtWith φ₁ η U V ↔ IsPhiExpansiveWrtWith φ₂ η U V :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Existential relative $\varphi$-expansiveness. -/
@[expose]
def IsPhiExpansiveWrt [PseudoMetricSpace X] (U V : X → X) : Prop :=
  ∃ φ η, IsPhiExpansiveWrtWith φ η U V

/-- Unfolding identity for `IsPhiExpansiveWrt`. -/
lemma isPhiExpansiveWrt_def [PseudoMetricSpace X] (U V : X → X) :
    IsPhiExpansiveWrt U V = ∃ φ η, IsPhiExpansiveWrtWith φ η U V := rfl

/-- Unfolding characterization of `IsPhiExpansiveWrt`. -/
@[grind =]
lemma isPhiExpansiveWrt_iff [PseudoMetricSpace X] :
    IsPhiExpansiveWrt U V ↔ ∃ φ η, IsPhiExpansiveWrtWith φ η U V := Iff.rfl

/-- Witness constructor for existential relative $\varphi$-expansiveness from explicit
$(\varphi, \eta)$. -/
lemma IsPhiExpansiveWrtWith.isPhiExpansiveWrt [PseudoMetricSpace X]
    (hUV : IsPhiExpansiveWrtWith φ η U V) : IsPhiExpansiveWrt U V := ⟨φ, η, hUV⟩

/-- Ordered $(\theta, \eta)$-expansive mapping with Jleli–Samet control function $\theta$. -/
@[expose]
def IsOrderedThetaExpansiveWith [PseudoMetricSpace X] [Preorder X]
    (θ : ℝ → ℝ) (η : ℝ) (U : X → X) : Prop :=
  IsJleliSametTheta θ ∧ 1 < η ∧
    ∀ x y : X, x ≤ y → 0 < dist x y → 0 < dist (U x) (U y) →
      (θ (dist x y)) ^ η ≤ θ (dist (U x) (U y))

/-- Unfolding identity for `IsOrderedThetaExpansiveWith`. -/
lemma isOrderedThetaExpansiveWith_def [PseudoMetricSpace X] [Preorder X]
    (θ : ℝ → ℝ) (η : ℝ) (U : X → X) :
    IsOrderedThetaExpansiveWith θ η U =
      (IsJleliSametTheta θ ∧ 1 < η ∧
        ∀ x y : X, x ≤ y → 0 < dist x y → 0 < dist (U x) (U y) →
          (θ (dist x y)) ^ η ≤ θ (dist (U x) (U y))) := rfl

/-- Unfolding characterization of `IsOrderedThetaExpansiveWith`. -/
@[grind =]
lemma isOrderedThetaExpansiveWith_iff [PseudoMetricSpace X] [Preorder X] :
    IsOrderedThetaExpansiveWith θ η U ↔
      IsJleliSametTheta θ ∧ 1 < η ∧
        ∀ x y : X, x ≤ y → 0 < dist x y → 0 < dist (U x) (U y) →
          (θ (dist x y)) ^ η ≤ θ (dist (U x) (U y)) :=
  Iff.rfl

/-- The control function $\theta$ belongs to the Jleli–Samet class $\Theta$. -/
lemma IsOrderedThetaExpansiveWith.isJleliSametTheta [PseudoMetricSpace X] [Preorder X]
    (hU : IsOrderedThetaExpansiveWith θ η U) : IsJleliSametTheta θ := hU.1

/-- The exponent of an ordered $(\theta, \eta)$-expansive mapping satisfies $1 < \eta$. -/
lemma IsOrderedThetaExpansiveWith.one_lt_eta [PseudoMetricSpace X] [Preorder X]
    (hU : IsOrderedThetaExpansiveWith θ η U) : 1 < η := hU.2.1

/-- Power expansion inequality for an ordered $(\theta, \eta)$-expansive mapping on comparable
points with $0 < d(x, y)$ and $0 < d(U x, U y)$. -/
lemma IsOrderedThetaExpansiveWith.rpow_le [PseudoMetricSpace X] [Preorder X]
    (hU : IsOrderedThetaExpansiveWith θ η U) {x y : X} (hxy : x ≤ y)
    (hpos : 0 < dist x y) (hUpos : 0 < dist (U x) (U y)) :
    (θ (dist x y)) ^ η ≤ θ (dist (U x) (U y)) :=
  hU.2.2 x y hxy hpos hUpos

/-- Every ordered $(\theta, \eta)$-expansive mapping is ordered $(\varphi, \eta)$-expansive with
control $\varphi = \theta$. -/
lemma IsOrderedThetaExpansiveWith.isOrderedPhiExpansiveWith [PseudoMetricSpace X] [Preorder X]
    (hU : IsOrderedThetaExpansiveWith θ η U) : IsOrderedPhiExpansiveWith θ η U :=
  ⟨hU.1.1, hU.1.2.1, hU.2.1, hU.2.2⟩

/-- Ordered $(\theta, \eta)$-expansiveness is preserved when replacing $\theta$ by a function
agreeing on $(0, \infty)$. -/
theorem IsOrderedThetaExpansiveWith.congr [PseudoMetricSpace X] [Preorder X] {θ₁ θ₂ : ℝ → ℝ}
    (hU : IsOrderedThetaExpansiveWith θ₁ η U) (heq : EqOn θ₁ θ₂ (Ioi 0)) :
    IsOrderedThetaExpansiveWith θ₂ η U := by
  refine ⟨hU.1.congr heq, hU.2.1, fun x y hxy hpos hUpos ↦ ?_⟩
  rw [← heq hpos, ← heq hUpos]
  exact hU.2.2 x y hxy hpos hUpos

/-- Congruence equivalence for `IsOrderedThetaExpansiveWith` along control functions agreeing on
$(0, \infty)$. -/
theorem isOrderedThetaExpansiveWith_congr [PseudoMetricSpace X] [Preorder X] {θ₁ θ₂ : ℝ → ℝ}
    (heq : EqOn θ₁ θ₂ (Ioi 0)) :
    IsOrderedThetaExpansiveWith θ₁ η U ↔ IsOrderedThetaExpansiveWith θ₂ η U :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Existential ordered $\theta$-expansiveness. -/
@[expose]
def IsOrderedThetaExpansive [PseudoMetricSpace X] [Preorder X] (U : X → X) : Prop :=
  ∃ θ η, IsOrderedThetaExpansiveWith θ η U

/-- Unfolding identity for `IsOrderedThetaExpansive`. -/
lemma isOrderedThetaExpansive_def [PseudoMetricSpace X] [Preorder X] (U : X → X) :
    IsOrderedThetaExpansive U = ∃ θ η, IsOrderedThetaExpansiveWith θ η U := rfl

/-- Unfolding characterization of `IsOrderedThetaExpansive`. -/
@[grind =]
lemma isOrderedThetaExpansive_iff [PseudoMetricSpace X] [Preorder X] :
    IsOrderedThetaExpansive U ↔ ∃ θ η, IsOrderedThetaExpansiveWith θ η U := Iff.rfl

/-- Witness constructor for existential ordered $\theta$-expansiveness from explicit
$(\theta, \eta)$. -/
lemma IsOrderedThetaExpansiveWith.isOrderedThetaExpansive [PseudoMetricSpace X] [Preorder X]
    (hU : IsOrderedThetaExpansiveWith θ η U) : IsOrderedThetaExpansive U := ⟨θ, η, hU⟩

/-- Every ordered $\theta$-expansive map is ordered $\varphi$-expansive. -/
theorem IsOrderedThetaExpansive.isOrderedPhiExpansive [PseudoMetricSpace X] [Preorder X]
    (hU : IsOrderedThetaExpansive U) : IsOrderedPhiExpansive U :=
  let ⟨θ, η, h⟩ := hU; ⟨θ, η, h.isOrderedPhiExpansiveWith⟩

end ExpansiveDefinitions

section ExpansiveFixedPoints

open Set Filter Function
open scoped Topology NNReal

variable {X : Type*} {φ θ : ℝ → ℝ} {η q : ℝ} {U V : X → X}

/-- **Wang's Expansive Fixed-Point Theorem (1984)**: every surjective $q$-expansive self-map
($q > 1$) on a nonempty complete metric space has a unique fixed point. -/
theorem IsExpansiveWith.existsUnique_fixedPt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hU : IsExpansiveWith q U) (hsurj : Surjective U) : ∃! p : X, IsFixedPt U p := by
  obtain ⟨V, hV⟩ := surjective_iff_hasRightInverse.mp hsurj
  have hq_pos : 0 < q := lt_trans zero_lt_one hU.1
  let K : ℝ≥0 := ⟨1 / q, by positivity⟩
  have hK_lt : K < 1 := by change (1 / q : ℝ) < 1; exact (div_lt_one hq_pos).mpr hU.1
  have hcontr : ContractingWith K V := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have hmul : q * dist (V x) (V y) ≤ dist x y := by
      simpa only [hV x, hV y] using hU.2 (V x) (V y)
    change dist (V x) (V y) ≤ (1 / q) * dist x y
    rw [one_div_mul_eq_div, le_div_iff₀' hq_pos]
    exact hmul
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp_fix, -⟩ := hcontr.exists_fixedPoint x₀ (edist_ne_top _ _)
  have hUp : IsFixedPt U p := by change U p = p; calc U p = U (V p) := by rw [hp_fix.eq]
    _ = p := hV p
  exact ⟨p, hUp, fun r hr ↦ hU.eq_of_isFixedPt hr hUp⟩

/-- Distinguished fixed point of a surjective $q$-expansive mapping. -/
@[expose]
noncomputable def IsExpansiveWith.fixedPoint [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hU : IsExpansiveWith q U) (hsurj : Surjective U) : X :=
  (hU.existsUnique_fixedPt hsurj).choose

/-- Unfolding identity for `IsExpansiveWith.fixedPoint`. -/
lemma IsExpansiveWith.fixedPoint_def [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hU : IsExpansiveWith q U) (hsurj : Surjective U) :
    hU.fixedPoint hsurj = (hU.existsUnique_fixedPt hsurj).choose := rfl

/-- The distinguished point `IsExpansiveWith.fixedPoint` is a fixed point of $U$. -/
theorem IsExpansiveWith.isFixedPt_fixedPoint [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hU : IsExpansiveWith q U) (hsurj : Surjective U) : IsFixedPt U (hU.fixedPoint hsurj) :=
  (hU.existsUnique_fixedPt hsurj).choose_spec.1

/-- Any fixed point of $U$ coincides with `IsExpansiveWith.fixedPoint`. -/
theorem IsExpansiveWith.eq_fixedPoint_of_isFixedPt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hU : IsExpansiveWith q U) (hsurj : Surjective U) {r : X} (hr : IsFixedPt U r) :
    r = hU.fixedPoint hsurj :=
  (hU.existsUnique_fixedPt hsurj).choose_spec.2 r hr

/-- Non-vacuity witness: `fun x : ℝ ↦ 2 * x` is $2$-expansive on $\mathbb{R}$. -/
theorem isExpansiveWith_two_mul : IsExpansiveWith 2 (fun x : ℝ ↦ 2 * x) :=
  ⟨one_lt_two, fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num]⟩

/-- Negative witness: the identity map on $\mathbb{R}$ is not $q$-expansive for any $q$. -/
theorem not_isExpansiveWith_id (q : ℝ) : ¬ IsExpansiveWith q (id : ℝ → ℝ) :=
  fun h ↦ zero_ne_one (h.eq_of_isFixedPt (isFixedPt_id 0) (isFixedPt_id 1))

private lemma monotone_iterate_of_le {X : Type*} [Preorder X] {Ustar : X → X}
    (hmono : Monotone Ustar) {x₀ : X} (hx₀ : x₀ ≤ Ustar x₀) :
    Monotone (fun n ↦ Ustar^[n] x₀) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => simpa using hx₀
  | succ k ih => simpa only [iterate_succ_apply'] using hmono ih

/-- **Ordered $(\varphi, \eta)$-Expansive Fixed-Point Theorem**: on a complete partially ordered
metric space, if $U$ is ordered $(\varphi, \eta)$-expansive, $U^*$ is a monotone right inverse of
$U$ with $x_0 \le U^*(x_0)$, and either $U$ is continuous or $X$ is a regular ordered space, then
$U$ admits a fixed point. -/
theorem IsOrderedPhiExpansiveWith.exists_fixedPt [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    (hU : IsOrderedPhiExpansiveWith φ η U) (Ustar : X → X) (hinv : ∀ x, U (Ustar x) = x)
    (hmono : Monotone Ustar) (x₀ : X) (hx₀ : x₀ ≤ Ustar x₀)
    (hreg : Continuous U ∨ IsRegularOrderedSpace X) : ∃ p : X, IsFixedPt U p := by
  let x : ℕ → X := fun n ↦ Ustar^[n] x₀
  have hx_mono : Monotone x := monotone_iterate_of_le hmono hx₀
  have hUx : ∀ n, U (x (n + 1)) = x n := fun n ↦ by
    simp only [x, iterate_succ_apply']; exact hinv (Ustar^[n] x₀)
  by_cases hhit : ∃ n, x n = x (n + 1)
  · obtain ⟨n, hn⟩ := hhit
    exact ⟨x n, by change U (x n) = x n; rw [hn, hUx n, ← hn]⟩
  · push Not at hhit
    have hstep_pos : ∀ n, 0 < dist (x n) (x (n + 1)) := fun n ↦ dist_pos.mpr (hhit n)
    have hpair : ∀ m n, m < n → 0 < dist (x m) (x n) → 0 < dist (x (m + 1)) (x (n + 1)) →
        (φ (dist (x (m + 1)) (x (n + 1)))) ^ η ≤ φ (dist (x m) (x n)) :=
      fun m n hmn hpos hpos' ↦ by
      have hUpos : 0 < dist (U (x (m + 1))) (U (x (n + 1))) := by
        simpa only [hUx m, hUx n] using hpos
      simpa only [hUx m, hUx n] using hU.rpow_le (hx_mono (Nat.succ_le_succ hmn.le)) hpos' hUpos
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_monotoneOn_rpow_le hU.1 hU.2.1 hU.2.2.1 hstep_pos hpair)
    refine ⟨p, ?_⟩
    rcases hreg with hcont | hord
    · have hU_tend : Tendsto (fun n ↦ U (x (n + 1))) atTop (nhds (U p)) :=
        (hcont.tendsto p).comp ((tendsto_add_atTop_iff_nat 1).mpr hp)
      have hU_tend' : Tendsto (fun n ↦ U (x (n + 1))) atTop (nhds p) := by
        simpa only [hUx] using hp
      exact tendsto_nhds_unique hU_tend hU_tend'
    · have hle_p : ∀ n, x n ≤ p := hord.le_of_monotone_tendsto hx_mono hp
      by_cases heq_p : ∃ n, x n = p
      · obtain ⟨n, rfl⟩ := heq_p
        have hstep_eq : x (n + 1) = x n := le_antisymm (hle_p (n + 1)) (hx_mono (Nat.le_succ n))
        change U (x n) = x n; conv_lhs => rw [← hstep_eq]; exact hUx n
      · push Not at heq_p
        have hUstar_p : Ustar p = p := by
          by_contra hne
          have hpos_star : 0 < dist p (Ustar p) := dist_pos.mpr (Ne.symm hne)
          let δ : ℝ := dist p (Ustar p) / 2
          have hδ : 0 < δ := half_pos hpos_star
          have h1 : ∀ᶠ n in atTop, dist (x n) p < δ :=
            (tendsto_iff_dist_tendsto_zero.mp hp).eventually (gt_mem_nhds hδ)
          have h2 : ∀ᶠ n in atTop, δ < dist (x (n + 1)) (Ustar p) := by
            have ht :
                Tendsto (fun n ↦ dist (x (n + 1)) (Ustar p)) atTop (nhds (dist p (Ustar p))) :=
              ((tendsto_add_atTop_iff_nat 1).mpr hp).dist tendsto_const_nhds
            exact ht.eventually (lt_mem_nhds (by dsimp only [δ]; linarith))
          obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
          have hle_star : x (n + 1) ≤ Ustar p := by
            simpa only [x, iterate_succ_apply'] using hmono (hle_p n)
          have hpos_xn : 0 < dist (U (x (n + 1))) (U (Ustar p)) := by
            rw [hUx n, hinv p]; exact dist_pos.mpr (heq_p n)
          have hineq : (φ (dist (x (n + 1)) (Ustar p))) ^ η ≤ φ (dist (x n) p) := by
            simpa only [hUx n, hinv p] using hU.rpow_le hle_star (lt_trans hδ hn2) hpos_xn
          have hphi_mono : φ (dist (x n) p) ≤ φ (dist (x (n + 1)) (Ustar p)) :=
            hU.monotoneOn (dist_pos.mpr (heq_p n)) (lt_trans hδ hn2) (by linarith)
          have hpow_lt :
              φ (dist (x (n + 1)) (Ustar p)) < (φ (dist (x (n + 1)) (Ustar p))) ^ η := by
            simpa only [Real.rpow_one] using
              Real.rpow_lt_rpow_of_exponent_lt (hU.one_lt (lt_trans hδ hn2)) hU.one_lt_eta
          linarith
        change U p = p; calc U p = U (Ustar p) := by rw [hUstar_p]
          _ = p := hinv p

/-- Ordered $\varphi$-expansive fixed-point theorem. -/
theorem IsOrderedPhiExpansive.exists_fixedPt [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    (hU : IsOrderedPhiExpansive U) (Ustar : X → X) (hinv : ∀ x, U (Ustar x) = x)
    (hmono : Monotone Ustar) (x₀ : X) (hx₀ : x₀ ≤ Ustar x₀)
    (hreg : Continuous U ∨ IsRegularOrderedSpace X) : ∃ p : X, IsFixedPt U p :=
  let ⟨_, _, h⟩ := hU; h.exists_fixedPt Ustar hinv hmono x₀ hx₀ hreg

/-- Ordered $(\theta, \eta)$-expansive fixed-point theorem. -/
theorem IsOrderedThetaExpansiveWith.exists_fixedPt [MetricSpace X] [CompleteSpace X]
    [PartialOrder X] (hU : IsOrderedThetaExpansiveWith θ η U) (Ustar : X → X)
    (hinv : ∀ x, U (Ustar x) = x) (hmono : Monotone Ustar) (x₀ : X) (hx₀ : x₀ ≤ Ustar x₀)
    (hreg : Continuous U ∨ IsRegularOrderedSpace X) : ∃ p : X, IsFixedPt U p :=
  hU.isOrderedPhiExpansiveWith.exists_fixedPt Ustar hinv hmono x₀ hx₀ hreg

/-- Ordered $\theta$-expansive fixed-point theorem with Jleli–Samet control function. -/
theorem IsOrderedThetaExpansive.exists_fixedPt [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    (hU : IsOrderedThetaExpansive U) (Ustar : X → X) (hinv : ∀ x, U (Ustar x) = x)
    (hmono : Monotone Ustar) (x₀ : X) (hx₀ : x₀ ≤ Ustar x₀)
    (hreg : Continuous U ∨ IsRegularOrderedSpace X) : ∃ p : X, IsFixedPt U p :=
  hU.isOrderedPhiExpansive.exists_fixedPt Ustar hinv hmono x₀ hx₀ hreg

/-- **Continuous $(\varphi, \eta)$-Expansive Fixed-Point Corollary**: every continuous surjective
$(\varphi, \eta)$-expansive self-map on a nonempty complete metric space has a unique fixed point.
-/
theorem IsPhiExpansiveWith.existsUnique_fixedPt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hU : IsPhiExpansiveWith φ η U) (hcont : Continuous U) (hsurj : Surjective U) :
    ∃! p : X, IsFixedPt U p := by
  obtain ⟨Ustar, hinv⟩ := surjective_iff_hasRightInverse.mp hsurj
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let x : ℕ → X := fun n ↦ Ustar^[n] x₀
  have hUx : ∀ n, U (x (n + 1)) = x n := fun n ↦ by
    simp only [x, iterate_succ_apply']; exact hinv (Ustar^[n] x₀)
  have hex : ∃ p : X, IsFixedPt U p := by
    by_cases hhit : ∃ n, x n = x (n + 1)
    · obtain ⟨n, hn⟩ := hhit
      exact ⟨x n, by change U (x n) = x n; rw [hn, hUx n, ← hn]⟩
    · push Not at hhit
      have hstep_pos : ∀ n, 0 < dist (x n) (x (n + 1)) := fun n ↦ dist_pos.mpr (hhit n)
      have hpair : ∀ m n, m < n → 0 < dist (x m) (x n) → 0 < dist (x (m + 1)) (x (n + 1)) →
          (φ (dist (x (m + 1)) (x (n + 1)))) ^ η ≤ φ (dist (x m) (x n)) :=
        fun m n _ hpos hpos' ↦ by
        have hUpos : 0 < dist (U (x (m + 1))) (U (x (n + 1))) := by
          simpa only [hUx m, hUx n] using hpos
        simpa only [hUx m, hUx n] using hU.rpow_le hpos' hUpos
      obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_monotoneOn_rpow_le hU.1 hU.2.1 hU.2.2.1 hstep_pos hpair)
      have hU_tend : Tendsto (fun n ↦ U (x (n + 1))) atTop (nhds (U p)) :=
        (hcont.tendsto p).comp ((tendsto_add_atTop_iff_nat 1).mpr hp)
      have hU_tend' : Tendsto (fun n ↦ U (x (n + 1))) atTop (nhds p) := by
        simpa only [hUx] using hp
      exact ⟨p, tendsto_nhds_unique hU_tend hU_tend'⟩
  obtain ⟨p, hp⟩ := hex
  exact ⟨p, hp, fun r hr ↦ hU.eq_of_isFixedPt hr hp⟩

/-- **Continuous $\varphi$-Expansive Fixed-Point Corollary**: every continuous surjective
$\varphi$-expansive self-map on a nonempty complete metric space has a unique fixed point. -/
theorem IsPhiExpansive.existsUnique_fixedPt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hU : IsPhiExpansive U) (hcont : Continuous U) (hsurj : Surjective U) :
    ∃! p : X, IsFixedPt U p :=
  let ⟨_, _, h⟩ := hU; h.existsUnique_fixedPt hcont hsurj

/-- **Relative $(\varphi, \eta)$-Expansive Common Fixed-Point Theorem**: on a nonempty metric
space, if $U$ is $(\varphi, \eta)$-expansive with respect to $V$, $U$ and $V$ are weakly
compatible, $V(X) \subseteq U(X)$, and either $U(X)$ or $V(X)$ is complete, then $U$ and $V$ admit
a unique common fixed point. -/
theorem IsPhiExpansiveWrtWith.existsUnique_commonFixedPt [MetricSpace X] [Nonempty X]
    (hUV : IsPhiExpansiveWrtWith φ η U V) (hcompat : WeaklyCompatible U V)
    (hrange : range V ⊆ range U) (hcomp : IsComplete (range U) ∨ IsComplete (range V)) :
    ∃! z : X, U z = z ∧ V z = z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hlift : ∀ x : X, ∃ y : X, U y = V x := fun x ↦ hrange ⟨x, rfl⟩
  choose g hg using hlift
  let x : ℕ → X := Nat.rec x₀ (fun _ prev ↦ g prev)
  have hx_succ : ∀ n, U (x (n + 1)) = V (x n) := fun n ↦ hg (x n)
  let y : ℕ → X := fun n ↦ V (x n)
  have hcoinc : ∃ w : X, U w = V w := by
    by_cases hhit : ∃ n, y n = y (n + 1)
    · obtain ⟨n, hn⟩ := hhit
      exact ⟨x (n + 1), (hx_succ n).trans hn⟩
    · push Not at hhit
      have hstep_pos : ∀ n, 0 < dist (y n) (y (n + 1)) := fun n ↦ dist_pos.mpr (hhit n)
      have hpair : ∀ m n, m < n → 0 < dist (y m) (y n) → 0 < dist (y (m + 1)) (y (n + 1)) →
          (φ (dist (y (m + 1)) (y (n + 1)))) ^ η ≤ φ (dist (y m) (y n)) := fun m n _ _ h2 ↦ by
        simpa only [y, hx_succ] using hUV.rpow_le h2
      have hcauchy : CauchySeq y :=
        cauchySeq_of_monotoneOn_rpow_le hUV.1 hUV.2.1 hUV.2.2.1 hstep_pos hpair
      have hlim_U : ∃ z ∈ range U, Tendsto y atTop (nhds z) := by
        rcases hcomp with hU_comp | hV_comp
        · have hy_mem : ∀ n, y (n + 1) ∈ range U := fun n ↦ ⟨x (n + 2), by simp only [y, hx_succ]⟩
          obtain ⟨z, hzU, hz_tend⟩ := cauchySeq_tendsto_of_isComplete hU_comp hy_mem
            (hcauchy.comp_tendsto (tendsto_add_atTop_nat 1))
          exact ⟨z, hzU, (tendsto_add_atTop_iff_nat 1).mp hz_tend⟩
        · obtain ⟨z, hzV, hz_tend⟩ :=
            cauchySeq_tendsto_of_isComplete hV_comp (fun n ↦ ⟨x n, rfl⟩) hcauchy
          exact ⟨z, hrange hzV, hz_tend⟩
      obtain ⟨z, ⟨w, hw⟩, hz_tend⟩ := hlim_U
      refine ⟨w, ?_⟩
      rw [hw]
      by_contra hne
      have ha : 0 < dist z (V w) := dist_pos.mpr hne
      have h1 : ∀ᶠ n in atTop, dist (y n) z < dist z (V w) / 2 :=
        (tendsto_iff_dist_tendsto_zero.mp hz_tend).eventually (gt_mem_nhds (half_pos ha))
      have h2 : ∀ᶠ n in atTop, dist z (V w) / 2 < dist (y (n + 1)) (V w) := by
        have ht : Tendsto (fun n ↦ dist (y (n + 1)) (V w)) atTop (nhds (dist z (V w))) :=
          ((tendsto_add_atTop_iff_nat 1).mpr hz_tend).dist tendsto_const_nhds
        exact ht.eventually (lt_mem_nhds (by linarith))
      obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
      have hV : 0 < dist (V (x (n + 1))) (V w) := lt_trans (half_pos ha) hn2
      have hpos_y : 0 < dist (y n) z := (hUV.dist_apply_pos hV).trans_eq (by rw [hx_succ, hw])
      have hineq : (φ (dist (y (n + 1)) (V w))) ^ η ≤ φ (dist (y n) z) := by
        simpa only [y, hx_succ, hw] using hUV.rpow_le hV
      have hmono : φ (dist (y n) z) ≤ φ (dist (y (n + 1)) (V w)) :=
        hUV.monotoneOn hpos_y (lt_trans (half_pos ha) hn2) (by linarith)
      have hpow : φ (dist (y (n + 1)) (V w)) < (φ (dist (y (n + 1)) (V w))) ^ η := by
        simpa only [Real.rpow_one] using
          Real.rpow_lt_rpow_of_exponent_lt (hUV.one_lt (lt_trans (half_pos ha) hn2)) hUV.one_lt_eta
      linarith
  obtain ⟨w, hw⟩ := hcoinc
  let z : X := V w
  have hUz_Vz : U z = V z := by simpa only [z, ← hw] using hcompat.commute_of_eq hw
  have hVz : V z = z := by
    by_contra hne
    have hpos : 0 < dist (V z) (V w) := dist_pos.mpr hne
    have hineq : (φ (dist (V z) (V w))) ^ η ≤ φ (dist (U z) (U w)) := hUV.rpow_le hpos
    rw [hUz_Vz, hw] at hineq
    have hpow : φ (dist (V z) (V w)) < (φ (dist (V z) (V w))) ^ η := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt (hUV.one_lt hpos) hUV.one_lt_eta
    linarith
  refine ⟨z, ⟨hUz_Vz.trans hVz, hVz⟩, fun r ⟨hUr, hVr⟩ ↦ ?_⟩
  by_contra hne
  have hpos : 0 < dist r z := dist_pos.mpr hne
  have hV : 0 < dist (V r) (V z) := by simpa only [hVr, hVz] using hpos
  have hineq : (φ (dist r z)) ^ η ≤ φ (dist r z) := by
    simpa only [hUr, hUz_Vz.trans hVz, hVr, hVz] using hUV.rpow_le hV
  have hpow : φ (dist r z) < (φ (dist r z)) ^ η := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (hUV.one_lt hpos) hUV.one_lt_eta
  linarith

/-- Relative $\varphi$-expansive common fixed-point theorem for weakly compatible pairs. -/
theorem IsPhiExpansiveWrt.existsUnique_commonFixedPt [MetricSpace X] [Nonempty X]
    (hUV : IsPhiExpansiveWrt U V) (hcompat : WeaklyCompatible U V)
    (hrange : range V ⊆ range U) (hcomp : IsComplete (range U) ∨ IsComplete (range V)) :
    ∃! z : X, U z = z ∧ V z = z :=
  let ⟨_, _, h⟩ := hUV; h.existsUnique_commonFixedPt hcompat hrange hcomp

/-- Non-vacuity non-commuting witness for `IsPhiExpansiveWrt`: $U(x) = -2x$ and $V(x) = |x|$ on
$\mathbb{R}$ are weakly compatible, do not commute, and admit the unique common fixed point $0$. -/
theorem exists_nontrivial_isPhiExpansiveWrt_commonFixedPt :
    ∃ (U V : ℝ → ℝ), V ≠ id ∧ WeaklyCompatible U V ∧ U ∘ V ≠ V ∘ U ∧
      range V ⊆ range U ∧ IsComplete (range U) ∧ IsPhiExpansiveWrt U V ∧
      ∃! z : ℝ, U z = z ∧ V z = z := by
  let U : ℝ → ℝ := fun x ↦ -2 * x
  let V : ℝ → ℝ := abs
  have hV_ne : V ≠ id := fun h ↦ by have h1 := congr_fun h (-1); norm_num [V] at h1
  have hcompat : WeaklyCompatible U V := fun x hx ↦ by
    have hx0 : x = 0 := by
      rcases le_total 0 x with h | h
      · simp only [U, V, abs_of_nonneg h] at hx; linarith
      · simp only [U, V, abs_of_nonpos h] at hx; linarith
    subst hx0; norm_num [U, V]
  have hncomm : U ∘ V ≠ V ∘ U := fun h ↦ by
    have h1 := congr_fun h (-1)
    simp only [Function.comp_apply, U, V] at h1
    norm_num at h1
  have hrangeU : range U = univ := eq_univ_of_forall fun y ↦ ⟨-y / 2, by dsimp [U]; ring⟩
  have hrange : range V ⊆ range U := hrangeU ▸ subset_univ _
  have hcomp : IsComplete (range U) := hrangeU ▸ isComplete_univ
  have hUV : IsPhiExpansiveWrtWith Real.exp 2 U V := by
    refine ⟨fun t ht ↦ Real.one_lt_exp_iff.mpr ht, Real.exp_monotone.monotoneOn _,
      one_lt_two, fun x y hV ↦ ?_⟩
    have hdist : 2 * dist (V x) (V y) ≤ dist (U x) (U y) := by
      simp only [U, V, Real.dist_eq, show -2 * x - -2 * y = (-2) * (x - y) by ring, abs_mul,
        show |(-2 : ℝ)| = 2 by norm_num]
      linarith [abs_abs_sub_abs_le_abs_sub x y]
    refine ⟨lt_of_lt_of_le (by linarith) hdist, ?_⟩
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    exact Real.exp_le_exp.mpr hdist
  exact ⟨U, V, hV_ne, hcompat, hncomm, hrange, hcomp, hUV.isPhiExpansiveWrt,
    hUV.existsUnique_commonFixedPt hcompat hrange (Or.inl hcomp)⟩

end ExpansiveFixedPoints
