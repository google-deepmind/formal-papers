module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Riemann–Liouville and Caputo Fractional Calculus and Backward Abel Integrals

Develops left-sided Riemann–Liouville fractional integrals, Riemann–Liouville fractional
derivatives, and Caputo fractional derivatives on Banach spaces over $\mathbb{R}$, together with
the backward quadratic Abel integral transform on compact intervals: integrability criteria and
nontriviality witnesses, linearity, $L^\infty$ norm bounds, continuity on compact intervals, Euler
Beta power rules and singular kernel annihilation, the Riemann–Liouville fractional semigroup
identity, generalized Abel left-inversion, the Caputo–Riemann–Liouville boundary defect and
Caputo–Volterra right-inverse, and the backward quadratic Abel half-integral bridge and exact
square-root evaluation.

## Main declarations

- `MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.RiemannLiouvilleIntegrable`,
  `MeasureTheory.riemannLiouvilleIntegrableSubmodule`, `MeasureTheory.riemannLiouvilleLinearMap`:
  Bochner left-sided Riemann–Liouville fractional integral, integrability predicate, and bundled
  $\mathbb{R}$-linear operator.
- `MeasureTheory.riemannLiouvilleDeriv`, `MeasureTheory.caputoDeriv`: Riemann–Liouville and Caputo
  fractional derivatives of order $\alpha$ anchored at $a$.
- `MeasureTheory.norm_riemannLiouvilleIntegral_le`,
  `MeasureTheory.riemannLiouvilleIntegral_one`,
  `MeasureTheory.riemannLiouvilleIntegral_comp_sub_right`,
  `MeasureTheory.continuousOn_riemannLiouvilleIntegral`: $L^\infty$ bound, order-$1$ reduction,
  translation invariance, and continuity on $[a, b]$.
- `MeasureTheory.riemannLiouvilleIntegral_sub_rpow`,
  `MeasureTheory.riemannLiouvilleIntegral_const`,
  `MeasureTheory.riemannLiouvilleDeriv_sub_rpow_self`, `MeasureTheory.caputoDeriv_const`,
  `MeasureTheory.caputoDeriv_sub_rpow`: Beta power rules and kernel annihilation.
- `MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral`: fractional semigroup theorem
  $I_{a^+}^\alpha I_{a^+}^\beta f = I_{a^+}^{\alpha + \beta} f$ on $[a, b]$.
- `MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral`,
  `MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add`,
  `MeasureTheory.riemannLiouvilleIntegral_caputoDeriv`: generalized Abel inversion, boundary defect
  formula, and Caputo–Volterra right-inverse.
- `MeasureTheory.backwardAbel`, `MeasureTheory.BackwardAbelIntegrable`,
  `MeasureTheory.backwardAbelLinearMap`,
  `MeasureTheory.backwardAbel_two_mul_comp_sq_sub_sq`, `MeasureTheory.backwardAbel_id`: backward
  quadratic Abel operator, Riemann–Liouville half-integral reduction, and $\sqrt{b^2 - s^2}$
  evaluation.
-/

@[expose] public section

open Filter ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

namespace MeasureTheory

/-! ### Definitions, Integrability Guards, and Nontriviality Witnesses -/

section BanachDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Riemann–Liouville fractional integral
$(I_{a^+}^\alpha f)(x) =
\int_{(a, x)} \frac{(x - t)^{\alpha - 1}}{\Gamma(\alpha)} f(t)\,\mathrm{d}t$
of order $\alpha \in \mathbb{R}$ anchored at $a \in \mathbb{R}$. -/
noncomputable def riemannLiouvilleIntegral (α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in Ioo a x, ((x - t) ^ (α - 1) / Real.Gamma α) • f t

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleIntegral`. -/
lemma riemannLiouvilleIntegral_def (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α a f x =
      ∫ t in Ioo a x, ((x - t) ^ (α - 1) / Real.Gamma α) • f t := rfl

/-- Integrability predicate for the left-sided Riemann–Liouville fractional integral of order
$\alpha$ anchored at $a$ evaluated at $x$. -/
def RiemannLiouvilleIntegrable (α a : ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) • f t) (Ioo a x)

/-- Unfolding equivalence for `MeasureTheory.RiemannLiouvilleIntegrable`. -/
@[simp, grind =] theorem riemannLiouvilleIntegrable_iff {α a : ℝ} {f : ℝ → E} {x : ℝ} :
    RiemannLiouvilleIntegrable α a f x ↔
      IntegrableOn (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) • f t) (Ioo a x) := Iff.rfl

/-- Left-sided Riemann–Liouville fractional derivative
$(D_{a^+}^\alpha f)(x) = \frac{\mathrm{d}}{\mathrm{d}x}(I_{a^+}^{1 - \alpha} f)(x)$. -/
noncomputable def riemannLiouvilleDeriv (α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  deriv (riemannLiouvilleIntegral (1 - α) a f) x

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleDeriv`. -/
lemma riemannLiouvilleDeriv_def (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDeriv α a f x = deriv (riemannLiouvilleIntegral (1 - α) a f) x := rfl

/-- Left-sided Caputo fractional derivative
$({}^C D_{a^+}^\alpha f)(x) = (I_{a^+}^{1 - \alpha} f')(x)$. -/
noncomputable def caputoDeriv (α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  riemannLiouvilleIntegral (1 - α) a (deriv f) x

/-- Definitional unfolding of `MeasureTheory.caputoDeriv`. -/
lemma caputoDeriv_def (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDeriv α a f x = riemannLiouvilleIntegral (1 - α) a (deriv f) x := rfl

/-- Whenever $x \le a$, every function is vacuously Riemann–Liouville integrable at
$(\alpha, a, x)$. -/
theorem riemannLiouvilleIntegrable_of_le {α a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    RiemannLiouvilleIntegrable α a f x := by
  rw [riemannLiouvilleIntegrable_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

/-- The zero function is Riemann–Liouville integrable at every `(α, a, x)`. -/
theorem riemannLiouvilleIntegrable_zero (α a x : ℝ) :
    RiemannLiouvilleIntegrable α a (0 : ℝ → E) x := by simp [RiemannLiouvilleIntegrable]

/-- `RiemannLiouvilleIntegrable` is closed under negation. -/
theorem RiemannLiouvilleIntegrable.neg {α a x : ℝ} {f : ℝ → E}
    (hf : RiemannLiouvilleIntegrable α a f x) : RiemannLiouvilleIntegrable α a (-f) x := by
  rw [riemannLiouvilleIntegrable_iff] at hf ⊢; simp_rw [Pi.neg_apply, smul_neg]; exact hf.neg

/-- `RiemannLiouvilleIntegrable` is closed under real scalar multiplication. -/
theorem RiemannLiouvilleIntegrable.smul {α a x : ℝ} {f : ℝ → E} (c : ℝ)
    (hf : RiemannLiouvilleIntegrable α a f x) : RiemannLiouvilleIntegrable α a (c • f) x := by
  rw [riemannLiouvilleIntegrable_iff] at hf ⊢
  simp_rw [Pi.smul_apply, smul_comm _ c]; exact hf.smul c

/-- `RiemannLiouvilleIntegrable` is closed under addition. -/
theorem RiemannLiouvilleIntegrable.add {α a x : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrable α a f x) (hg : RiemannLiouvilleIntegrable α a g x) :
    RiemannLiouvilleIntegrable α a (f + g) x := by
  rw [riemannLiouvilleIntegrable_iff] at hf hg ⊢
  simp_rw [Pi.add_apply, smul_add]; exact hf.add hg

/-- `RiemannLiouvilleIntegrable` is closed under subtraction. -/
theorem RiemannLiouvilleIntegrable.sub {α a x : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrable α a f x) (hg : RiemannLiouvilleIntegrable α a g x) :
    RiemannLiouvilleIntegrable α a (f - g) x := by
  rw [riemannLiouvilleIntegrable_iff] at hf hg ⊢
  simp_rw [Pi.sub_apply, smul_sub]; exact hf.sub hg

private lemma integrableOn_sub_rpow_Ioo {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1)) (Ioo a x) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (α - 1)) volume a x := by
    simpa [sub_self] using (h0.comp_sub_left x).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp h1

private lemma integral_sub_rpow_Ioo {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    (∫ t in Ioo a x, (x - t) ^ (α - 1)) = (x - a) ^ α / α := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel,
      Real.zero_rpow hα.ne', sub_zero]

omit [NormedSpace ℝ E] in
private lemma exists_continuous_eqOn_Icc_norm_le {a b : ℝ} {f : ℝ → E} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → E, Continuous g ∧ EqOn g f (Icc a b) ∧ ∃ M ≥ 0, ∀ t, ‖g t‖ ≤ M := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hmem : ∀ t, clamp t ∈ Icc a b := fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcont : Continuous fun t ↦ f (clamp t) :=
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨fun t ↦ f (clamp t), hcont, fun t ht ↦ ?_, M,
    (norm_nonneg (f a)).trans (hM a ⟨le_rfl, hab⟩), fun t ↦ hM (clamp t) (hmem t)⟩
  simp [clamp, min_eq_right ht.2, max_eq_right ht.1]

/-- For $\alpha > 0$, every function $f : \mathbb{R} \to E$ continuous on $[a, x]$ satisfies
`RiemannLiouvilleIntegrable α a f x`. -/
theorem ContinuousOn.riemannLiouvilleIntegrable {α a x : ℝ} {f : ℝ → E} (hα : 0 < α)
    (hf : ContinuousOn f (Icc a x)) : RiemannLiouvilleIntegrable α a f x := by
  rcases le_or_gt x a with hle | hlt
  · exact riemannLiouvilleIntegrable_of_le hle f
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hdom : IntegrableOn (fun t : ℝ ↦ (C / Real.Gamma α) * (x - t) ^ (α - 1)) (Ioo a x) :=
      (integrableOn_sub_rpow_Ioo hα hlt.le).const_mul _
    have hmeas : AEStronglyMeasurable (fun t ↦ ((x - t) ^ (α - 1) / Real.Gamma α) • f t)
        (volume.restrict (Ioo a x)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine ((ContinuousOn.rpow_const ((continuousOn_const (s := Ioo a x)).sub continuousOn_id)
        fun t ht ↦ Or.inl (sub_ne_zero.mpr ht.2.ne')).div_const _).smul
        (hf.mono Ioo_subset_Icc_self)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hxt _),
      abs_of_pos hG, div_mul_eq_mul_div, mul_comm ((x - t) ^ _), ← div_mul_eq_mul_div]
    gcongr
    exact hC t (Ioo_subset_Icc_self ht)

/-- Positive non-vacuity witness: on any `[Nontrivial E]` normed space, for $\alpha > 0$ and
$a, x \in \mathbb{R}$, there exists a nonzero Riemann–Liouville integrable function. -/
theorem exists_riemannLiouvilleIntegrable [Nontrivial E] {α a x : ℝ} (hα : 0 < α) :
    ∃ f : ℝ → E, f ≠ 0 ∧ RiemannLiouvilleIntegrable α a f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun _ ↦ v, fun h ↦ hv (congrFun h 0), ?_⟩
  exact ContinuousOn.riemannLiouvilleIntegrable hα continuousOn_const

/-- Negative non-tautology witness: on any `[Nontrivial E]` normed space, for $\alpha > 0$ and
$a < x$, there exists a function failing `RiemannLiouvilleIntegrable α a f x`. -/
theorem exists_not_riemannLiouvilleIntegrable [Nontrivial E] {α a x : ℝ}
    (hα : 0 < α) (hax : a < x) :
    ∃ f : ℝ → E, ¬ RiemannLiouvilleIntegrable α a f x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun t ↦ (x - t) ^ (-α) • v, fun h ↦ ?_⟩
  rw [riemannLiouvilleIntegrable_iff] at h
  have hnorm : IntegrableOn
      (fun t ↦ ‖((x - t) ^ (α - 1) / Real.Gamma α) • (x - t) ^ (-α) • v‖) (Ioo a x) := h.norm
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hcongr : IntegrableOn (fun t : ℝ ↦ (‖v‖ / Real.Gamma α) * (x - t)⁻¹) (Ioo a x) := by
    refine hnorm.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    dsimp only
    rw [smul_smul, norm_smul, Real.norm_eq_abs, mul_comm (_ / _), ← mul_div_assoc,
      ← Real.rpow_add hxt, show -α + (α - 1) = -1 by ring, Real.rpow_neg_one,
      abs_div, abs_of_pos (inv_pos.mpr hxt), abs_of_pos hG]
    ring
  have hinv_x : IntegrableOn (fun t : ℝ ↦ (x - t)⁻¹) (Ioo a x) := by
    have hu : IsUnit (‖v‖ / Real.Gamma α) := isUnit_iff_ne_zero.mpr (div_ne_zero hv_pos.ne' hG.ne')
    exact (integrable_const_mul_iff hu _).mp hcongr
  have hI : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 (x - a) := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mpr hinv_x
    simpa [sub_self] using (h1.comp_sub_left x).symm
  rw [intervalIntegrable_inv_iff] at hI
  rcases hI with h0 | h1
  · linarith
  · exact h1 (by rw [uIcc_of_le (sub_pos.mpr hax).le]; exact ⟨le_rfl, (sub_pos.mpr hax).le⟩)

/-! ### Boundary Vanishing, Linearity, Norm Bound, Order-1 Reduction, and Continuity -/

/-- `riemannLiouvilleIntegral α a f x` depends only on the values of `f` on `Set.Ioo a x`. -/
theorem riemannLiouvilleIntegral_congr {α a x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a x)) :
    riemannLiouvilleIntegral α a f x = riemannLiouvilleIntegral α a g x :=
  setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [h ht]

/-- Whenever $x \le a$, `riemannLiouvilleIntegral α a f x = 0`. -/
@[grind =] theorem riemannLiouvilleIntegral_of_le {α a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    riemannLiouvilleIntegral α a f x = 0 := by
  rw [riemannLiouvilleIntegral_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- At the basepoint `x = a`, `riemannLiouvilleIntegral α a f a = 0`. -/
@[simp, grind =] theorem riemannLiouvilleIntegral_same (α a : ℝ) (f : ℝ → E) :
    riemannLiouvilleIntegral α a f a = 0 := riemannLiouvilleIntegral_of_le le_rfl f

/-- `riemannLiouvilleIntegral` maps the zero function to `0`. -/
@[simp, grind =] theorem riemannLiouvilleIntegral_zero (α a x : ℝ) :
    riemannLiouvilleIntegral α a (0 : ℝ → E) x = 0 := by simp [riemannLiouvilleIntegral_def]

/-- `riemannLiouvilleIntegral` commutes with negation. -/
@[simp, grind =] theorem riemannLiouvilleIntegral_neg (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α a (-f) x = -riemannLiouvilleIntegral α a f x := by
  simp [riemannLiouvilleIntegral_def, integral_neg]

/-- `riemannLiouvilleIntegral` commutes with real scalar multiplication. -/
@[simp, grind =] theorem riemannLiouvilleIntegral_const_smul (α a c : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α a (c • f) x = c • riemannLiouvilleIntegral α a f x := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ smul_comm _ c (f t)

/-- Additivity of `riemannLiouvilleIntegral` on Riemann–Liouville integrable functions. -/
theorem riemannLiouvilleIntegral_add {α a x : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrable α a f x) (hg : RiemannLiouvilleIntegrable α a g x) :
    riemannLiouvilleIntegral α a (f + g) x =
      riemannLiouvilleIntegral α a f x + riemannLiouvilleIntegral α a g x := by
  simp only [riemannLiouvilleIntegral_def, Pi.add_apply, smul_add]
  exact integral_add hf hg

/-- Subtractivity of `riemannLiouvilleIntegral` on Riemann–Liouville integrable functions. -/
theorem riemannLiouvilleIntegral_sub {α a x : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrable α a f x) (hg : RiemannLiouvilleIntegrable α a g x) :
    riemannLiouvilleIntegral α a (f - g) x =
      riemannLiouvilleIntegral α a f x - riemannLiouvilleIntegral α a g x := by
  simp only [riemannLiouvilleIntegral_def, Pi.sub_apply, smul_sub]
  exact integral_sub hf hg

end BanachDefs

/-- The $\mathbb{R}$-submodule of functions satisfying `RiemannLiouvilleIntegrable α a f x`. -/
def riemannLiouvilleIntegrableSubmodule (α a : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℝ) : Submodule ℝ (ℝ → E) where
  carrier := {f | RiemannLiouvilleIntegrable α a f x}
  add_mem' hf hg := hf.add hg
  zero_mem' := riemannLiouvilleIntegrable_zero α a x
  smul_mem' c _ hf := hf.smul c

section NormedProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership characterization of `riemannLiouvilleIntegrableSubmodule`. -/
@[simp, grind =] theorem mem_riemannLiouvilleIntegrableSubmodule_iff {α a x : ℝ} {f : ℝ → E} :
    f ∈ riemannLiouvilleIntegrableSubmodule α a E x ↔ RiemannLiouvilleIntegrable α a f x :=
  Iff.rfl

/-- Bundled $\mathbb{R}$-linear Riemann–Liouville evaluation map on
`riemannLiouvilleIntegrableSubmodule`. -/
noncomputable def riemannLiouvilleLinearMap (α a x : ℝ) :
    riemannLiouvilleIntegrableSubmodule α a E x →ₗ[ℝ] E where
  toFun f := riemannLiouvilleIntegral α a f.val x
  map_add' f g := riemannLiouvilleIntegral_add f.property g.property
  map_smul' c f := by simp [riemannLiouvilleIntegral_const_smul]

/-- Evaluation formula for `riemannLiouvilleLinearMap`. -/
@[simp, grind =] theorem riemannLiouvilleLinearMap_apply (α a x : ℝ)
    (f : riemannLiouvilleIntegrableSubmodule α a E x) :
    riemannLiouvilleLinearMap α a x f = riemannLiouvilleIntegral α a f.val x := rfl

/-- At order $\alpha = 1$, `riemannLiouvilleIntegral` reduces to
$\int_{(a, x)} f(t)\,\mathrm{d}t$. -/
@[simp, grind =] theorem riemannLiouvilleIntegral_one (a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral 1 a f x = ∫ t in Ioo a x, f t := by
  simp [riemannLiouvilleIntegral_def]

/-- Translation invariance of `riemannLiouvilleIntegral`. -/
theorem riemannLiouvilleIntegral_comp_sub_right (α a c : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α (a + c) (fun t ↦ f (t - c)) (x + c) =
      riemannLiouvilleIntegral α a f x := by
  rcases le_or_gt x a with hle | hlt
  · rw [riemannLiouvilleIntegral_of_le (by linarith), riemannLiouvilleIntegral_of_le hle]
  · rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : a + c ≤ x + c),
      ← intervalIntegral.integral_of_le hlt.le]
    have hcongr : (∫ u in a + c..x + c, ((x + c - u) ^ (α - 1) / Real.Gamma α) • f (u - c)) =
        ∫ u in a + c..x + c, ((x - (u - c)) ^ (α - 1) / Real.Gamma α) • f (u - c) :=
      intervalIntegral.integral_congr fun u _ ↦ by rw [show x + c - u = x - (u - c) by ring]
    rw [hcongr, intervalIntegral.integral_comp_sub_right
      (fun v ↦ ((x - v) ^ (α - 1) / Real.Gamma α) • f v) c,
      add_sub_cancel_right, add_sub_cancel_right]

/-- Quantitative $L^\infty$ norm bound $\|I_{a^+}^\alpha f(x)\| \le M (x - a)^\alpha /
\Gamma(\alpha + 1)$ for $\alpha > 0$ and $a \le x$. -/
theorem norm_riemannLiouvilleIntegral_le {α a x M : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hax : a ≤ x) (hM : ∀ t ∈ Ioo a x, ‖f t‖ ≤ M) :
    ‖riemannLiouvilleIntegral α a f x‖ ≤ M * (x - a) ^ α / Real.Gamma (α + 1) := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · have hM_nn : 0 ≤ M :=
      (norm_nonneg (f ((a + x) / 2))).trans (hM _ ⟨by linarith, by linarith⟩)
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hdom : IntegrableOn (fun t : ℝ ↦ (M / Real.Gamma α) * (x - t) ^ (α - 1)) (Ioo a x) :=
      (integrableOn_sub_rpow_Ioo hα hlt.le).const_mul _
    calc ‖riemannLiouvilleIntegral α a f x‖
        ≤ ∫ t in Ioo a x, (M / Real.Gamma α) * (x - t) ^ (α - 1) := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hxt : 0 < x - t := sub_pos.mpr ht.2
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hxt _),
            abs_of_pos hG]
          calc (x - t) ^ (α - 1) / Real.Gamma α * ‖f t‖
              ≤ (x - t) ^ (α - 1) / Real.Gamma α * M :=
                mul_le_mul_of_nonneg_left (hM t ht) (by positivity)
            _ = M / Real.Gamma α * (x - t) ^ (α - 1) := by ring
      _ = M * (x - a) ^ α / Real.Gamma (α + 1) := by
          rw [integral_const_mul, integral_sub_rpow_Ioo hα hlt.le, Real.Gamma_add_one hα.ne']
          field_simp [hα.ne', hG.ne']

/-- For $\alpha > 0$, `riemannLiouvilleIntegral` preserves nonnegativity of real-valued functions
on $(a, x)$. -/
theorem riemannLiouvilleIntegral_nonneg {α a x : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hf : ∀ t ∈ Ioo a x, 0 ≤ f t) :
    0 ≤ riemannLiouvilleIntegral α a f x := by
  refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
  have hxt : 0 < x - t := sub_pos.mpr ht.2
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hft : 0 ≤ f t := hf t ht
  rw [smul_eq_mul]
  positivity

/-- For $\alpha > 0$, `riemannLiouvilleIntegral` is monotone on Riemann–Liouville integrable
real-valued functions ordered pointwise on $(a, x)$. -/
theorem riemannLiouvilleIntegral_mono_on {α a x : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hf : RiemannLiouvilleIntegrable α a f x)
    (hg : RiemannLiouvilleIntegrable α a g x) (hfg : ∀ t ∈ Ioo a x, f t ≤ g t) :
    riemannLiouvilleIntegral α a f x ≤ riemannLiouvilleIntegral α a g x := by
  rw [← sub_nonneg, ← riemannLiouvilleIntegral_sub hg hf]
  exact riemannLiouvilleIntegral_nonneg hα fun t ht ↦ sub_nonneg.mpr (hfg t ht)

/-- For $\alpha > 0$, $a \le b$, and $f : \mathbb{R} \to E$ continuous on $[a, b]$, the fractional
integral $x \mapsto (I_{a^+}^\alpha f)(x)$ is continuous on $[a, b]$. -/
theorem continuousOn_riemannLiouvilleIntegral {α a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (riemannLiouvilleIntegral α a f) (Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [continuousOn_singleton]
  · obtain ⟨fext, hfext_cont, hfext_eq, M, hM_nn, hfext_le⟩ :=
      exists_continuous_eqOn_Icc_norm_le hab hf
    let μ : Measure ℝ := volume.restrict (Ioo 0 (b - a))
    let F : ℝ → ℝ → E := fun x u ↦
      (Ioo 0 (x - a)).indicator (fun u ↦ (u ^ (α - 1) / Real.Gamma α) • fext (x - u)) u
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hdom : Integrable (fun u : ℝ ↦ (M / Real.Gamma α) * u ^ (α - 1)) μ := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (b - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hlt).le).mp h0).const_mul _
    have hcont : Continuous (fun x ↦ ∫ u, F x u ∂μ) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      refine continuousAt_of_dominated ?_ ?_ hdom ?_
      · exact Eventually.of_forall fun x ↦ AEStronglyMeasurable.indicator
          ((((measurable_id.pow_const (α - 1)).div_const _).aestronglyMeasurable).smul
            (hfext_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          measurableSet_Ioo
      · refine Eventually.of_forall fun x ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        by_cases hux : u ∈ Ioo 0 (x - a)
        · simp only [F, indicator_of_mem hux, norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos hu.1 _), abs_of_pos hG]
          calc u ^ (α - 1) / Real.Gamma α * ‖fext (x - u)‖
              ≤ u ^ (α - 1) / Real.Gamma α * M :=
                mul_le_mul_of_nonneg_left (hfext_le _)
                  (div_nonneg (Real.rpow_nonneg hu.1.le _) hG.le)
            _ = M / Real.Gamma α * u ^ (α - 1) := by ring
        · simp only [F, indicator_of_notMem hux, norm_zero]
          exact mul_nonneg (div_nonneg hM_nn hG.le) (Real.rpow_nonneg hu.1.le _)
      · have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ x₀ - a := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with u hu hne'
        rcases lt_or_gt_of_ne hne' with hlt_u | hgt_u
        · have hcont_pt : ContinuousAt
              (fun x ↦ (u ^ (α - 1) / Real.Gamma α) • fext (x - u)) x₀ :=
            continuousAt_const.smul (hfext_cont.continuousAt.comp
              (continuousAt_id.sub continuousAt_const))
          refine hcont_pt.congr ?_
          filter_upwards [Ioi_mem_nhds (by linarith : u + a < x₀)] with x hx
          dsimp only [F]
          rw [indicator_of_mem (s := Ioo 0 (x - a)) ⟨hu.1, by linarith [mem_Ioi.mp hx]⟩]
        · refine (continuousAt_const (y := (0 : E))).congr ?_
          filter_upwards [Iio_mem_nhds (by linarith : x₀ < u + a)] with x hx
          dsimp only [F]
          rw [indicator_of_notMem (s := Ioo 0 (x - a)) fun h ↦ by linarith [h.2, mem_Iio.mp hx]]
    refine hcont.continuousOn.congr fun x hx ↦ ?_
    have hsub : Ioo 0 (x - a) ⊆ Ioo 0 (b - a) := Ioo_subset_Ioo_right (sub_le_sub_right hx.2 a)
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · simp
    · have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u ↦ (u ^ (α - 1) / Real.Gamma α) • fext (x - u)) x (a := a) (b := x)
      simp only [sub_self] at hcomp
      rw [riemannLiouvilleIntegral_def]
      have h1 : (∫ t in Ioo a x, ((x - t) ^ (α - 1) / Real.Gamma α) • f t) =
          ∫ t in Ioo a x, ((x - t) ^ (α - 1) / Real.Gamma α) • fext (x - (x - t)) :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          rw [sub_sub_cancel, hfext_eq ⟨ht.1.le, ht.2.le.trans hx.2⟩]
      rw [h1]; symm
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (sub_pos.mpr hax).le,
        ← intervalIntegral.integral_of_le hax.le, ← hcomp]

/-! ### Beta Power Rules and Singular Kernel Annihilation -/

/-- Euler Beta power rule for the left-sided Riemann–Liouville fractional integral:
for $\alpha > 0$, $\beta > -1$, and $a < x$,
$(I_{a^+}^\alpha (t \mapsto (t - a)^\beta))(x) =
\frac{\Gamma(\beta + 1)}{\Gamma(\alpha + \beta + 1)} (x - a)^{\alpha + \beta}$. -/
theorem riemannLiouvilleIntegral_sub_rpow {α β a x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hax : a < x) :
    riemannLiouvilleIntegral α a (fun t ↦ (t - a) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (x - a) ^ (α + β) := by
  let L := x - a
  have hL : 0 < L := sub_pos.mpr hax
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hshift : ∫ t in Ioo a x, (x - t) ^ (α - 1) * (t - a) ^ β =
      ∫ s in Ioo 0 L, (L - s) ^ (α - 1) * s ^ β := by
    have hcomp := intervalIntegral.integral_comp_sub_right (fun s ↦ (L - s) ^ (α - 1) * s ^ β) a
      (a := a) (b := x)
    simp only [sub_self] at hcomp
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hax.le, ← intervalIntegral.integral_of_le hL.le,
      ← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [L]
    rw [show x - a - (t - a) = x - t by ring]
  have hscale : ∫ s in Ioo 0 L, (L - s) ^ (α - 1) * s ^ β =
      L ^ (α + β) * beta (β + 1) α := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun s ↦ (L - s) ^ (α - 1) * s ^ β) (a := (0 : ℝ)) (b := 1) hL.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    have hmul' : ∫ s in (0 : ℝ)..L, (L - s) ^ (α - 1) * s ^ β =
        L * ∫ u in (0 : ℝ)..1, (L - L * u) ^ (α - 1) * (L * u) ^ β := by
      rw [hmul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
    rw [hmul', intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ u in Ioo (0 : ℝ) 1, (L - L * u) ^ (α - 1) * (L * u) ^ β =
        L ^ (α - 1 + β) * ∫ u in Ioo (0 : ℝ) 1, u ^ ((β + 1) - 1) * (1 - u) ^ (α - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu0 : 0 < u := hu.1
      have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
      rw [show L - L * u = L * (1 - u) by ring, Real.mul_rpow hL.le hu1.le,
        Real.mul_rpow hL.le hu0.le, Real.rpow_add hL, add_sub_cancel_right]
      ring
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) hα, ← mul_assoc]
    congr 1
    calc L * L ^ (α - 1 + β) = L ^ (1 : ℝ) * L ^ (α - 1 + β) := by rw [Real.rpow_one]
      _ = L ^ (α + β) := by rw [← Real.rpow_add hL]; congr 1; ring
  have hpull : riemannLiouvilleIntegral α a (fun t ↦ (t - a) ^ β) x =
      (Real.Gamma α)⁻¹ * ∫ t in Ioo a x, (x - t) ^ (α - 1) * (t - a) ^ β := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [smul_eq_mul]; ring
  rw [hpull, hshift, hscale, ProbabilityTheory.beta, show β + 1 + α = α + β + 1 by ring]
  dsimp only [L]; field_simp [hG.ne']

/-- On a real Banach space $E$, for $\alpha > 0$, $a \le x$, and $c \in E$,
$(I_{a^+}^\alpha (t \mapsto c))(x) = \frac{(x - a)^\alpha}{\Gamma(\alpha + 1)} c$. -/
theorem riemannLiouvilleIntegral_const [CompleteSpace E] {α a x : ℝ}
    (hα : 0 < α) (hax : a ≤ x) (c : E) :
    riemannLiouvilleIntegral α a (fun _ ↦ c) x = ((x - a) ^ α / Real.Gamma (α + 1)) • c := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  rw [riemannLiouvilleIntegral_def, integral_smul_const, integral_div,
    integral_sub_rpow_Ioo hα hax, Real.Gamma_add_one hα.ne']
  congr 1
  field_simp [hα.ne', hG.ne']

/-- Singular kernel annihilation for the Riemann–Liouville fractional derivative: for
$0 < \alpha < 1$ and $a < x$, $(D_{a^+}^\alpha (t \mapsto (t - a)^{\alpha - 1}))(x) = 0$. -/
theorem riemannLiouvilleDeriv_sub_rpow_self {α a x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hax : a < x) :
    riemannLiouvilleDeriv α a (fun t ↦ (t - a) ^ (α - 1)) x = 0 := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - α) a (fun t ↦ (t - a) ^ (α - 1)) =ᶠ[𝓝 x]
      fun _ ↦ Real.Gamma α := by
    filter_upwards [Ioi_mem_nhds hax] with y hy
    rw [riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) (mem_Ioi.mp hy),
      show α - 1 + 1 = α by ring, show 1 - α + (α - 1) + 1 = 1 by ring,
      show 1 - α + (α - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one]
  exact ((hasDerivAt_const x (Real.Gamma α)).congr_of_eventuallyEq hev).deriv

/-- The Caputo fractional derivative of a constant function vanishes identically. -/
@[simp] theorem caputoDeriv_const (α a : ℝ) (c : E) (x : ℝ) :
    caputoDeriv α a (fun _ ↦ c) x = 0 := by
  rw [caputoDeriv_def]
  have hd : deriv (fun _ : ℝ ↦ c) = 0 := by ext t; exact deriv_const t c
  rw [hd, riemannLiouvilleIntegral_zero]

/-- Power rule for the Caputo fractional derivative: for $\alpha < 1$, $\beta > 0$, and
$a < x$,
$({}^C D_{a^+}^\alpha (t \mapsto (t - a)^\beta))(x) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - \alpha)} (x - a)^{\beta - \alpha}$. -/
theorem caputoDeriv_sub_rpow {α β a x : ℝ}
    (hα1 : α < 1) (hβ : 0 < β) (hax : a < x) :
    caputoDeriv α a (fun t ↦ (t - a) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * (x - a) ^ (β - α) := by
  rw [caputoDeriv_def]
  have hcongr : riemannLiouvilleIntegral (1 - α) a (deriv fun t ↦ (t - a) ^ β) x =
      riemannLiouvilleIntegral (1 - α) a (fun t ↦ β • (t - a) ^ (β - 1)) x := by
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ (s - a) ^ β) (1 * β * (t - a) ^ (β - 1)) t :=
      ((hasDerivAt_id' t).sub_const a).rpow_const (p := β) (Or.inl (sub_pos.mpr ht.1).ne')
    simpa [smul_eq_mul] using hd.deriv
  rw [hcongr]
  change riemannLiouvilleIntegral (1 - α) a (β • fun t ↦ (t - a) ^ (β - 1)) x = _
  rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) hax,
    show β - 1 + 1 = β by ring, show 1 - α + (β - 1) + 1 = β + 1 - α by ring,
    show 1 - α + (β - 1) = β - α by ring, ← mul_assoc, ← mul_div_assoc,
    ← Real.Gamma_add_one hβ.ne']

end NormedProps

/-! ### Semigroup Identity, Fractional Fundamental Theorem, and Caputo–Volterra Duality -/

section BanachCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Riemann–Liouville fractional semigroup theorem**: on a real Banach space $E$,
for $\alpha > 0$,
$\beta > 0$, $f : \mathbb{R} \to E$ continuous on $[a, b]$, and $x \in [a, b]$,
$(I_{a^+}^\alpha (I_{a^+}^\beta f))(x) = (I_{a^+}^{\alpha + \beta} f)(x)$. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral {α β a b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x =
      riemannLiouvilleIntegral (α + β) a f x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  · have hf_ax : ContinuousOn f (Icc a x) := hf.mono (Icc_subset_Icc_right hx.2)
    obtain ⟨fext, hfext_cont, hfext_eq, M, hM_nn, hfext_le⟩ :=
      exists_continuous_eqOn_Icc_norm_le hax.le hf_ax
    let μ : Measure ℝ := volume.restrict (Ioo a x)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → E := S.indicator fun p ↦
      (((x - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (β - 1) / Real.Gamma β)) • fext p.2
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hm1 : Measurable fun p : ℝ × ℝ ↦ (x - p.1) ^ (α - 1) / Real.Gamma α :=
        ((measurable_const.sub measurable_fst).pow_const _).div_const _
      have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (β - 1) / Real.Gamma β :=
        ((measurable_fst.sub measurable_snd).pow_const _).div_const _
      exact (hm1.mul hm2).aestronglyMeasurable.smul
        (hfext_cont.comp continuous_snd).aestronglyMeasurable
    have hK_slice_t : ∀ t ∈ Ioo a x, ∀ s ∈ Ioo a x, K (t, s) = (Ioo a t).indicator
        (fun s ↦ ((x - t) ^ (α - 1) / Real.Gamma α) •
          (((t - s) ^ (β - 1) / Real.Gamma β) • f s)) s := by
      intro t ht s hs
      by_cases hst : s < t
      · have hmem : s ∈ Ioo a t := ⟨hs.1, hst⟩
        simp [K, S, hst, indicator_of_mem hmem, smul_smul, hfext_eq (Ioo_subset_Icc_self hs)]
      · have hnot : s ∉ Ioo a t := fun h ↦ hst h.2
        simp [K, S, hst]
    have hK_int : IntegrableOn K (Ioo a x ×ˢ Ioo a x) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hsub : Ioo a t ⊆ Ioo a x := Ioo_subset_Ioo_right ht.2.le
        have hint : Integrable
            ((Ioo a t).indicator fun s ↦ ((x - t) ^ (α - 1) / Real.Gamma α) •
              (((t - s) ^ (β - 1) / Real.Gamma β) • f s)) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
          exact Integrable.smul ((x - t) ^ (α - 1) / Real.Gamma α)
            (ContinuousOn.riemannLiouvilleIntegrable hβ
              (hf_ax.mono (Icc_subset_Icc_right ht.2.le)))
        exact hint.congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact (hK_slice_t t ht s hs).symm)
      · have hdom : Integrable
            (fun t : ℝ ↦ (M * (x - a) ^ β / (Real.Gamma α * Real.Gamma (β + 1))) *
              (x - t) ^ (α - 1)) μ :=
          (integrableOn_sub_rpow_Ioo hα hax.le).const_mul _
        refine hdom.mono' hK_meas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hsub : Ioo a t ⊆ Ioo a x := Ioo_subset_Ioo_right ht.2.le
        have hnn : 0 ≤ ∫ s, ‖K (t, s)‖ ∂μ := integral_nonneg fun s ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have heq_norm : ∫ s, ‖K (t, s)‖ ∂μ = ∫ s in Ioo a t,
            ((x - t) ^ (α - 1) / Real.Gamma α) *
              (((t - s) ^ (β - 1) / Real.Gamma β) * ‖f s‖) := by
          calc ∫ s, ‖K (t, s)‖ ∂μ
              = ∫ s, (Ioo a t).indicator (fun s ↦ ((x - t) ^ (α - 1) / Real.Gamma α) *
                  (((t - s) ^ (β - 1) / Real.Gamma β) * ‖f s‖)) s ∂μ := by
                refine integral_congr_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                rw [hK_slice_t t ht s hs, norm_indicator_eq_indicator_norm]
                by_cases hst : s ∈ Ioo a t
                · have hxt : 0 < x - t := sub_pos.mpr ht.2
                  have hts : 0 < t - s := sub_pos.mpr hst.2
                  simp [indicator_of_mem hst, norm_smul,
                    abs_of_pos (Real.rpow_pos_of_pos hxt _),
                    abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hGα, abs_of_pos hGβ]
                · simp [indicator_of_notMem hst]
            _ = _ := by
              rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
        rw [heq_norm, integral_const_mul]
        have hinner : ∫ s in Ioo a t, ((t - s) ^ (β - 1) / Real.Gamma β) * ‖f s‖ ≤
            M * (x - a) ^ β / Real.Gamma (β + 1) := by
          have hdom_s : IntegrableOn
              (fun s : ℝ ↦ (M / Real.Gamma β) * (t - s) ^ (β - 1)) (Ioo a t) :=
            (integrableOn_sub_rpow_Ioo hβ ht.1.le).const_mul _
          have h1 : ∫ s in Ioo a t, ((t - s) ^ (β - 1) / Real.Gamma β) * ‖f s‖ ≤
              ∫ s in Ioo a t, (M / Real.Gamma β) * (t - s) ^ (β - 1) := by
            refine setIntegral_mono_on ?_ hdom_s measurableSet_Ioo fun s hs ↦ ?_
            · have hf_norm : ContinuousOn (fun s ↦ ‖f s‖) (Icc a t) :=
                (hf_ax.mono (Icc_subset_Icc_right ht.2.le)).norm
              simpa [smul_eq_mul] using ContinuousOn.riemannLiouvilleIntegrable hβ hf_norm
            · have hts : 0 < t - s := sub_pos.mpr hs.2
              have hfs : ‖f s‖ ≤ M := by
                rw [← hfext_eq ⟨hs.1.le, hs.2.le.trans ht.2.le⟩]; exact hfext_le s
              calc (t - s) ^ (β - 1) / Real.Gamma β * ‖f s‖
                  ≤ (t - s) ^ (β - 1) / Real.Gamma β * M :=
                    mul_le_mul_of_nonneg_left hfs (by positivity)
                _ = M / Real.Gamma β * (t - s) ^ (β - 1) := by ring
          have h2 : ∫ s in Ioo a t, (M / Real.Gamma β) * (t - s) ^ (β - 1) =
              M * (t - a) ^ β / Real.Gamma (β + 1) := by
            rw [integral_const_mul, integral_sub_rpow_Ioo hβ ht.1.le, Real.Gamma_add_one hβ.ne']
            field_simp [hβ.ne', hGβ.ne']
          refine h1.trans (h2.trans_le ?_)
          have hta : 0 ≤ t - a := (sub_pos.mpr ht.1).le
          have hGβ1 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
          gcongr
          linarith [ht.2]
        have hxt : 0 < x - t := sub_pos.mpr ht.2
        calc (x - t) ^ (α - 1) / Real.Gamma α *
              ∫ s in Ioo a t, ((t - s) ^ (β - 1) / Real.Gamma β) * ‖f s‖
            ≤ (x - t) ^ (α - 1) / Real.Gamma α * (M * (x - a) ^ β / Real.Gamma (β + 1)) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
          _ = M * (x - a) ^ β / (Real.Gamma α * Real.Gamma (β + 1)) * (x - t) ^ (α - 1) := by ring
    have hlhs : riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x =
        ∫ t in Ioo a x, ∫ s in Ioo a x, K (t, s) := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hsub : Ioo a t ⊆ Ioo a x := Ioo_subset_Ioo_right ht.2.le
      have hslice : ∫ s in Ioo a x, K (t, s) = ∫ s in Ioo a x, (Ioo a t).indicator
          (fun s ↦ ((x - t) ^ (α - 1) / Real.Gamma α) •
            (((t - s) ^ (β - 1) / Real.Gamma β) • f s)) s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hK_slice_t t ht s hs
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul, riemannLiouvilleIntegral_def]
    have hrhs : ∫ s in Ioo a x, ∫ t in Ioo a x, K (t, s) =
        riemannLiouvilleIntegral (α + β) a f x := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Ioo s x ⊆ Ioo a x := Ioo_subset_Ioo_left hs.1.le
      have hslice : ∫ t in Ioo a x, K (t, s) = ∫ t in Ioo a x, (Ioo s x).indicator
          (fun t ↦ (((x - t) ^ (α - 1) / Real.Gamma α) *
            ((t - s) ^ (β - 1) / Real.Gamma β)) • f s) t := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        by_cases hst : s < t
        · have hmem : t ∈ Ioo s x := ⟨hst, ht.2⟩
          simp [K, S, hst, indicator_of_mem hmem, hfext_eq (Ioo_subset_Icc_self hs)]
        · simp [K, S, hst]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul_const]
      congr 1
      have hpull : ∫ t in Ioo s x,
          ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β) =
          (Real.Gamma β)⁻¹ * riemannLiouvilleIntegral α s (fun t ↦ (t - s) ^ (β - 1)) x := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [smul_eq_mul]; ring
      rw [hpull, riemannLiouvilleIntegral_sub_rpow hα (by linarith) hs.2,
        show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
        show α + (β - 1) = α + β - 1 by ring]
      field_simp [hGβ.ne']
    rw [hlhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
      setIntegral_prod (fun p : ℝ × ℝ ↦ K p.swap) hK_int.swap]
    exact hrhs

private lemma hasDerivAt_setIntegral_Ioo_of_continuousOn {a b x : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y ↦ ∫ t in Ioo a y, f t) (f x) x := by
  obtain ⟨fext, hfext, hfext_eq, -⟩ :=
    exists_continuous_eqOn_Icc_norm_le (hx.1.le.trans hx.2.le) hf
  have hderiv : HasDerivAt (fun y ↦ ∫ t in a..y, fext t) (fext x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable a x)
      hfext.aestronglyMeasurable.stronglyMeasurableAtFilter hfext.continuousAt
  rw [hfext_eq (Ioo_subset_Icc_self hx)] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
    (hfext_eq ⟨ht.1.le, ht.2.le.trans hy.2.le⟩).symm

/-- **Generalized Abel left-inversion (Fractional Fundamental Theorem of Calculus)**: on a real
Banach space $E$, for $0 < \alpha < 1$, $f : \mathbb{R} \to E$ continuous on $[a, b]$, and
$x \in (a, b)$, $(D_{a^+}^\alpha (I_{a^+}^\alpha f))(x) = f(x)$. -/
theorem riemannLiouvilleDeriv_riemannLiouvilleIntegral {α a b x : ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    riemannLiouvilleDeriv α a (riemannLiouvilleIntegral α a f) x = f x := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - α) a (riemannLiouvilleIntegral α a f) =ᶠ[𝓝 x]
      fun y ↦ ∫ t in Ioo a y, f t := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) hα0 hf
      (Ioo_subset_Icc_self hy), sub_add_cancel, riemannLiouvilleIntegral_one]
  exact ((hasDerivAt_setIntegral_Ioo_of_continuousOn hf hx).congr_of_eventuallyEq hev).deriv

private lemma contDiffOn_Icc_derivWithin_eq_and_integral {a b : ℝ} {f : ℝ → E}
    (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ContinuousOn (derivWithin f (Icc a b)) (Icc a b) ∧
      (∀ t ∈ Ioo a b, derivWithin f (Icc a b) t = deriv f t) ∧
      (∀ y ∈ Icc a b, ∫ t in Ioo a y, derivWithin f (Icc a b) t = f y - f a) := by
  refine ⟨hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl,
    fun t ht ↦ derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), fun y hy ↦ ?_⟩
  have hcongr : ∫ t in Ioo a y, derivWithin f (Icc a b) t = ∫ t in Ioo a y, deriv f t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hy.2))
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1]
  exact intervalIntegral.integral_deriv_of_contDiffOn_Icc (hf.mono (Icc_subset_Icc_right hy.2)) hy.1

/-- **Caputo–Riemann–Liouville boundary defect formula**: on a real Banach space $E$, for
$\alpha < 1$, $f : \mathbb{R} \to E$ continuously differentiable on $[a, b]$, and
$x \in (a, b)$,
$(D_{a^+}^\alpha f)(x) = ({}^C D_{a^+}^\alpha f)(x) +
\frac{(x - a)^{-\alpha}}{\Gamma(1 - \alpha)} f(a)$. -/
theorem riemannLiouvilleDeriv_eq_caputoDeriv_add {α a b x : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Ioo a b) :
    riemannLiouvilleDeriv α a f x =
      caputoDeriv α a f x + ((x - a) ^ (-α) / Real.Gamma (1 - α)) • f a := by
  have hab : a < b := hx.1.trans hx.2
  let g : ℝ → E := derivWithin f (Icc a b)
  obtain ⟨hg_cont, hg_eq, hg_int⟩ := contDiffOn_Icc_derivWithin_eq_and_integral hab hf
  have hcap_x : riemannLiouvilleIntegral (1 - α) a g x = caputoDeriv α a f x := by
    rw [caputoDeriv_def]
    exact riemannLiouvilleIntegral_congr fun t ht ↦ hg_eq t ⟨ht.1, ht.2.trans hx.2⟩
  have hev : riemannLiouvilleIntegral (1 - α) a f =ᶠ[𝓝 x] fun y ↦
      (∫ t in Ioo a y, riemannLiouvilleIntegral (1 - α) a g t) +
        ((y - a) ^ (1 - α) / Real.Gamma (2 - α)) • f a := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hsplit : riemannLiouvilleIntegral (1 - α) a f y =
        riemannLiouvilleIntegral (1 - α) a ((fun _ ↦ f a) + riemannLiouvilleIntegral 1 a g) y := by
      refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      dsimp only [Pi.add_apply]
      rw [riemannLiouvilleIntegral_one, hg_int t ⟨ht.1.le, ht.2.le.trans hy.2.le⟩, add_sub_cancel]
    have hint1 : RiemannLiouvilleIntegrable (1 - α) a (fun _ : ℝ ↦ f a) y :=
      ContinuousOn.riemannLiouvilleIntegrable (by linarith) continuousOn_const
    have hint2 : RiemannLiouvilleIntegrable (1 - α) a (riemannLiouvilleIntegral 1 a g) y :=
      ContinuousOn.riemannLiouvilleIntegrable (by linarith)
        ((continuousOn_riemannLiouvilleIntegral one_pos hab.le hg_cont).mono
          (Icc_subset_Icc_right hy.2.le))
    rw [hsplit, riemannLiouvilleIntegral_add hint1 hint2,
      riemannLiouvilleIntegral_const (by linarith) hy.1.le (f a),
      show 1 - α + 1 = 2 - α by ring,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral (by linarith) one_pos hg_cont
        (Ioo_subset_Icc_self hy),
      add_comm (1 - α) 1,
      ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos (by linarith) hg_cont
        (Ioo_subset_Icc_self hy),
      riemannLiouvilleIntegral_one, add_comm]
  have hd1 : HasDerivAt (fun y ↦ ∫ t in Ioo a y, riemannLiouvilleIntegral (1 - α) a g t)
      (caputoDeriv α a f x) x := by
    rw [← hcap_x]
    exact hasDerivAt_setIntegral_Ioo_of_continuousOn
      (continuousOn_riemannLiouvilleIntegral (by linarith) hab.le hg_cont) hx
  have hd2 : HasDerivAt (fun y ↦ ((y - a) ^ (1 - α) / Real.Gamma (2 - α)) • f a)
      (((x - a) ^ (-α) / Real.Gamma (1 - α)) • f a) x := by
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have h1α : (1 : ℝ) - α ≠ 0 := by linarith
    have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hpow : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (1 - α)) (1 * (x - a) ^ (-α) * (1 - α)) x :=
      (((hasDerivAt_id' x).sub_const a).rpow_const (p := 1 - α) (Or.inl hxa.ne')).congr_deriv
        (by rw [show 1 - α - 1 = -α by ring]; ring)
    have hdiv : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (1 - α) / Real.Gamma (2 - α))
        ((x - a) ^ (-α) / Real.Gamma (1 - α)) x := by
      refine (hpow.div_const (Real.Gamma (2 - α))).congr_deriv ?_
      rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α]
      field_simp [h1α, hG.ne']
    exact hdiv.smul_const (f a)
  rw [riemannLiouvilleDeriv_def]
  exact ((hd1.add hd2).congr_of_eventuallyEq hev).deriv

/-- **Caputo–Volterra right-inverse theorem**: on a real Banach space $E$, for $0 < \alpha < 1$,
$f : \mathbb{R} \to E$ continuously differentiable on $[a, b]$, and $x \in [a, b]$,
$(I_{a^+}^\alpha ({}^C D_{a^+}^\alpha f))(x) = f(x) - f(a)$. -/
theorem riemannLiouvilleIntegral_caputoDeriv {α a b x : ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral α a (caputoDeriv α a f) x = f x - f a := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  · have hab : a < b := hax.trans_le hx.2
    obtain ⟨hg_cont, hg_eq, hg_int⟩ := contDiffOn_Icc_derivWithin_eq_and_integral hab hf
    have hcongr : riemannLiouvilleIntegral α a (caputoDeriv α a f) x =
        riemannLiouvilleIntegral α a
          (riemannLiouvilleIntegral (1 - α) a (derivWithin f (Icc a b))) x := by
      refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
      rw [caputoDeriv_def]
      exact riemannLiouvilleIntegral_congr fun s hs ↦
        (hg_eq s ⟨hs.1, hs.2.trans (ht.2.trans_le hx.2)⟩).symm
    rw [hcongr, riemannLiouvilleIntegral_riemannLiouvilleIntegral hα0 (by linarith) hg_cont hx,
      add_sub_cancel, riemannLiouvilleIntegral_one, hg_int x hx]

end BanachCalculus

/-! ### Backward Quadratic Abel Integral Transform -/

/-- Backward quadratic Abel integral
$(\mathcal{A}_b g)(s) = \int_{(s, b)} \frac{g(m)}{\sqrt{m^2 - s^2}}\,\mathrm{d}m$. -/
noncomputable def backwardAbel (b : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ m in Ioo s b, g m / Real.sqrt (m ^ 2 - s ^ 2)

/-- Definitional unfolding of `MeasureTheory.backwardAbel`. -/
lemma backwardAbel_def (b : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    backwardAbel b g s = ∫ m in Ioo s b, g m / Real.sqrt (m ^ 2 - s ^ 2) := rfl

/-- Integrability predicate for the backward quadratic Abel integral at $(b, s)$. -/
def BackwardAbelIntegrable (b : ℝ) (g : ℝ → ℝ) (s : ℝ) : Prop :=
  IntegrableOn (fun m ↦ g m / Real.sqrt (m ^ 2 - s ^ 2)) (Ioo s b)

/-- Unfolding equivalence for `MeasureTheory.BackwardAbelIntegrable`. -/
@[simp, grind =] theorem backwardAbelIntegrable_iff {b : ℝ} {g : ℝ → ℝ} {s : ℝ} :
    BackwardAbelIntegrable b g s ↔
      IntegrableOn (fun m ↦ g m / Real.sqrt (m ^ 2 - s ^ 2)) (Ioo s b) := Iff.rfl

/-- Whenever $b \le s$, every function is vacuously backward Abel integrable at $(b, s)$. -/
theorem backwardAbelIntegrable_of_le {b s : ℝ} (h : b ≤ s) (g : ℝ → ℝ) :
    BackwardAbelIntegrable b g s := by
  rw [backwardAbelIntegrable_iff, Ioo_eq_empty_of_le h]; exact integrableOn_empty

/-- The zero function is backward Abel integrable at every `(b, s)`. -/
theorem backwardAbelIntegrable_zero (b s : ℝ) :
    BackwardAbelIntegrable b 0 s := by simp [BackwardAbelIntegrable]

/-- `BackwardAbelIntegrable` is closed under negation. -/
theorem BackwardAbelIntegrable.neg {b s : ℝ} {g : ℝ → ℝ}
    (hg : BackwardAbelIntegrable b g s) : BackwardAbelIntegrable b (-g) s := by
  rw [backwardAbelIntegrable_iff] at hg ⊢; simp_rw [Pi.neg_apply, neg_div]; exact hg.neg

/-- `BackwardAbelIntegrable` is closed under real scalar multiplication. -/
theorem BackwardAbelIntegrable.smul {b s : ℝ} {g : ℝ → ℝ} (c : ℝ)
    (hg : BackwardAbelIntegrable b g s) : BackwardAbelIntegrable b (c • g) s := by
  rw [backwardAbelIntegrable_iff] at hg ⊢
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]; exact hg.const_mul c

/-- `BackwardAbelIntegrable` is closed under addition. -/
theorem BackwardAbelIntegrable.add {b s : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : BackwardAbelIntegrable b g₁ s) (hg₂ : BackwardAbelIntegrable b g₂ s) :
    BackwardAbelIntegrable b (g₁ + g₂) s := by
  rw [backwardAbelIntegrable_iff] at hg₁ hg₂ ⊢
  simp_rw [Pi.add_apply, add_div]; exact hg₁.add hg₂

/-- `BackwardAbelIntegrable` is closed under subtraction. -/
theorem BackwardAbelIntegrable.sub {b s : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : BackwardAbelIntegrable b g₁ s) (hg₂ : BackwardAbelIntegrable b g₂ s) :
    BackwardAbelIntegrable b (g₁ - g₂) s := by
  rw [backwardAbelIntegrable_iff] at hg₁ hg₂ ⊢
  simp_rw [Pi.sub_apply, sub_div]; exact hg₁.sub hg₂

/-- `backwardAbel b g s` depends only on the values of `g` on `Set.Ioo s b`. -/
theorem backwardAbel_congr {b s : ℝ} {g₁ g₂ : ℝ → ℝ} (h : EqOn g₁ g₂ (Ioo s b)) :
    backwardAbel b g₁ s = backwardAbel b g₂ s :=
  setIntegral_congr_fun measurableSet_Ioo fun m hm ↦ by rw [h hm]

/-- Whenever $b \le s$, `backwardAbel b g s = 0`. -/
@[grind =] theorem backwardAbel_of_le {b s : ℝ} (h : b ≤ s) (g : ℝ → ℝ) :
    backwardAbel b g s = 0 := by
  rw [backwardAbel_def, Ioo_eq_empty_of_le h, setIntegral_empty]

/-- At equal endpoints $s = b$, `backwardAbel b g b = 0`. -/
@[simp, grind =] theorem backwardAbel_same (b : ℝ) (g : ℝ → ℝ) :
    backwardAbel b g b = 0 := backwardAbel_of_le le_rfl g

/-- `backwardAbel` vanishes on the zero function. -/
@[simp, grind =] theorem backwardAbel_zero (b s : ℝ) :
    backwardAbel b 0 s = 0 := by simp [backwardAbel_def]

/-- `backwardAbel` commutes with pointwise negation. -/
@[simp, grind =] theorem backwardAbel_neg (b : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    backwardAbel b (-g) s = -backwardAbel b g s := by
  simp [backwardAbel_def, neg_div, integral_neg]

/-- `backwardAbel` commutes with scalar multiplication. -/
@[simp, grind =] theorem backwardAbel_const_smul (b c : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    backwardAbel b (c • g) s = c * backwardAbel b g s := by
  simp only [backwardAbel_def, Pi.smul_apply, smul_eq_mul, mul_div_assoc, integral_const_mul]

/-- Additivity of `backwardAbel` on backward Abel integrable functions. -/
theorem backwardAbel_add {b s : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : BackwardAbelIntegrable b g₁ s) (hg₂ : BackwardAbelIntegrable b g₂ s) :
    backwardAbel b (g₁ + g₂) s = backwardAbel b g₁ s + backwardAbel b g₂ s := by
  simp only [backwardAbel_def, Pi.add_apply, add_div]
  exact integral_add hg₁ hg₂

/-- Subtractivity of `backwardAbel` on backward Abel integrable functions. -/
theorem backwardAbel_sub {b s : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : BackwardAbelIntegrable b g₁ s) (hg₂ : BackwardAbelIntegrable b g₂ s) :
    backwardAbel b (g₁ - g₂) s = backwardAbel b g₁ s - backwardAbel b g₂ s := by
  simp only [backwardAbel_def, Pi.sub_apply, sub_div]
  exact integral_sub hg₁ hg₂

/-- The $\mathbb{R}$-submodule of functions satisfying `BackwardAbelIntegrable b g s`. -/
def backwardAbelIntegrableSubmodule (b s : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | BackwardAbelIntegrable b g s}
  add_mem' hg₁ hg₂ := hg₁.add hg₂
  zero_mem' := backwardAbelIntegrable_zero b s
  smul_mem' c _ hg := hg.smul c

/-- Membership characterization of `backwardAbelIntegrableSubmodule`. -/
@[simp, grind =] theorem mem_backwardAbelIntegrableSubmodule_iff {b s : ℝ} {g : ℝ → ℝ} :
    g ∈ backwardAbelIntegrableSubmodule b s ↔ BackwardAbelIntegrable b g s := Iff.rfl

/-- Bundled $\mathbb{R}$-linear backward quadratic Abel functional on
`backwardAbelIntegrableSubmodule`. -/
noncomputable def backwardAbelLinearMap (b s : ℝ) :
    backwardAbelIntegrableSubmodule b s →ₗ[ℝ] ℝ where
  toFun g := backwardAbel b g.val s
  map_add' g₁ g₂ := backwardAbel_add g₁.property g₂.property
  map_smul' c g := by simp [backwardAbel_const_smul]

/-- Evaluation formula for `backwardAbelLinearMap`. -/
@[simp, grind =] theorem backwardAbelLinearMap_apply (b s : ℝ)
    (g : backwardAbelIntegrableSubmodule b s) :
    backwardAbelLinearMap b s g = backwardAbel b g.val s := rfl

/-- `backwardAbel` preserves nonnegativity of functions nonnegative on $(s, b)$. -/
theorem backwardAbel_nonneg {b s : ℝ} {g : ℝ → ℝ} (hg : ∀ m ∈ Ioo s b, 0 ≤ g m) :
    0 ≤ backwardAbel b g s :=
  setIntegral_nonneg measurableSet_Ioo fun m hm ↦ div_nonneg (hg m hm) (Real.sqrt_nonneg _)

/-- `backwardAbel` is monotone on backward Abel integrable functions ordered pointwise on
$(s, b)$. -/
theorem backwardAbel_mono_on {b s : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : BackwardAbelIntegrable b g₁ s) (hg₂ : BackwardAbelIntegrable b g₂ s)
    (h12 : ∀ m ∈ Ioo s b, g₁ m ≤ g₂ m) :
    backwardAbel b g₁ s ≤ backwardAbel b g₂ s := by
  rw [← sub_nonneg, ← backwardAbel_sub hg₂ hg₁]
  exact backwardAbel_nonneg fun m hm ↦ sub_nonneg.mpr (h12 m hm)

/-- For $s > 0$, every function $g : \mathbb{R} \to \mathbb{R}$ continuous on $[s, b]$ satisfies
`BackwardAbelIntegrable b g s`. -/
theorem ContinuousOn.backwardAbelIntegrable {b s : ℝ} {g : ℝ → ℝ}
    (hs : 0 < s) (hg : ContinuousOn g (Icc s b)) :
    BackwardAbelIntegrable b g s := by
  rcases le_or_gt b s with hle | hlt
  · exact backwardAbelIntegrable_of_le hle g
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hM_nn : 0 ≤ M := (norm_nonneg (g s)).trans (hM s ⟨le_rfl, hlt.le⟩)
    have hpow0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 (b - s) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hpow : IntegrableOn (fun m : ℝ ↦ (m - s) ^ (-(1 / 2 : ℝ))) (Ioo s b) := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp ?_
      simpa [sub_self] using hpow0.comp_sub_right s
    have hdom : IntegrableOn
        (fun m : ℝ ↦ (M / Real.sqrt (2 * s)) * (m - s) ^ (-(1 / 2 : ℝ))) (Ioo s b) :=
      hpow.const_mul _
    have hmeas : AEStronglyMeasurable (fun m ↦ g m / Real.sqrt (m ^ 2 - s ^ 2))
        (volume.restrict (Ioo s b)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine (hg.mono Ioo_subset_Icc_self).div ?_ fun m hm ↦ ?_
      · exact Real.continuous_sqrt.comp_continuousOn
          ((continuousOn_id.pow 2).sub continuousOn_const)
      · exact (Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hm.1 hs.le two_ne_zero))).ne'
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
    have hms : 0 < m - s := sub_pos.mpr hm.1
    have h2s : 0 < 2 * s := by positivity
    have hsq : 2 * s * (m - s) ≤ m ^ 2 - s ^ 2 := by nlinarith [hm.1, hs]
    have hsqrt_le : Real.sqrt (2 * s) * Real.sqrt (m - s) ≤ Real.sqrt (m ^ 2 - s ^ 2) := by
      rw [← Real.sqrt_mul h2s.le]
      exact Real.sqrt_le_sqrt hsq
    have hsqrt_pos : 0 < Real.sqrt (2 * s) * Real.sqrt (m - s) :=
      mul_pos (Real.sqrt_pos.mpr h2s) (Real.sqrt_pos.mpr hms)
    have hrpow : (Real.sqrt (m - s))⁻¹ = (m - s) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hms.le, Real.sqrt_eq_rpow]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hsqrt_pos.trans_le hsqrt_le), ← Real.norm_eq_abs]
    calc ‖g m‖ / Real.sqrt (m ^ 2 - s ^ 2)
        ≤ M / (Real.sqrt (2 * s) * Real.sqrt (m - s)) := by
          gcongr
          exact hM m (Ioo_subset_Icc_self hm)
      _ = M / Real.sqrt (2 * s) * (Real.sqrt (m - s))⁻¹ := by ring
      _ = M / Real.sqrt (2 * s) * (m - s) ^ (-(1 / 2 : ℝ)) := by rw [hrpow]

/-- For $s \ge 0$ and all $b \in \mathbb{R}$, the identity function satisfies
`BackwardAbelIntegrable b id s`. -/
theorem backwardAbelIntegrable_id (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    BackwardAbelIntegrable b id s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rcases le_or_gt b 0 with hle | hb
    · exact backwardAbelIntegrable_of_le hle id
    · rw [backwardAbelIntegrable_iff]
      refine (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne).congr_fun
        (fun m hm ↦ ?_) measurableSet_Ioo
      dsimp only [id]
      rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hm.1.le, div_self hm.1.ne']
  · exact ContinuousOn.backwardAbelIntegrable hs_pos continuousOn_id

/-- Positive non-vacuity witness: for $s \ge 0$ and $b \in \mathbb{R}$, there exists a nonzero
function satisfying `BackwardAbelIntegrable b g s`. -/
theorem exists_backwardAbelIntegrable (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ g : ℝ → ℝ, g ≠ 0 ∧ BackwardAbelIntegrable b g s :=
  ⟨id, fun h ↦ one_ne_zero (congrFun h 1), backwardAbelIntegrable_id b hs⟩

/-- Negative non-tautology witness at $(b, s) = (1, 0)$: the constant function $1$ is not backward
Abel integrable on $(0, 1)$. -/
theorem not_backwardAbelIntegrable_one_zero :
    ¬ BackwardAbelIntegrable 1 (fun _ ↦ 1) 0 := by
  intro h
  rw [backwardAbelIntegrable_iff] at h
  have hinv : IntegrableOn (fun m : ℝ ↦ m⁻¹) (Ioo 0 1) := by
    refine h.congr_fun (fun m hm ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hm.1.le, one_div]
  have hI : IntervalIntegrable (fun m : ℝ ↦ m⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hinv
  rw [intervalIntegrable_inv_iff] at hI
  rcases hI with h0 | h1
  · norm_num at h0
  · exact h1 (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)

/-- Negative non-tautology witness: for $0 \le s < b$, there exists a function failing
`BackwardAbelIntegrable b g s`. -/
theorem exists_not_backwardAbelIntegrable {b s : ℝ} (hs : 0 ≤ s) (hsb : s < b) :
    ∃ g : ℝ → ℝ, ¬ BackwardAbelIntegrable b g s := by
  refine ⟨fun m ↦ Real.sqrt (m ^ 2 - s ^ 2) * (m - s)⁻¹, fun h ↦ ?_⟩
  rw [backwardAbelIntegrable_iff] at h
  have hinv : IntegrableOn (fun m : ℝ ↦ (m - s)⁻¹) (Ioo s b) := by
    refine h.congr_fun (fun m hm ↦ ?_) measurableSet_Ioo
    dsimp only
    have hpos : 0 < Real.sqrt (m ^ 2 - s ^ 2) :=
      Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hm.1 hs two_ne_zero))
    exact mul_div_cancel_left₀ _ hpos.ne'
  have hI0 : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 (b - s) := by
    have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hsb.le).mpr hinv
    simpa [sub_self] using (hI.comp_add_right s)
  rw [intervalIntegrable_inv_iff] at hI0
  rcases hI0 with h0 | h1
  · linarith
  · exact h1 (by rw [uIcc_of_le (sub_pos.mpr hsb).le]; exact ⟨le_rfl, (sub_pos.mpr hsb).le⟩)

/-- **Backward quadratic Abel to Riemann–Liouville half-integral reduction**: for $0 \le s \le b$
and every $h : \mathbb{R} \to \mathbb{R}$,
$(\mathcal{A}_b (m \mapsto 2 m\,h(b^2 - m^2)))(s) = \Gamma(1/2)\,(I_{0^+}^{1/2} h)(b^2 - s^2)$. -/
theorem backwardAbel_two_mul_comp_sq_sub_sq {b s : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) (h : ℝ → ℝ) :
    backwardAbel b (fun m ↦ 2 * m * h (b ^ 2 - m ^ 2)) s =
      Real.Gamma (1 / 2) * riemannLiouvilleIntegral (1 / 2) 0 h (b ^ 2 - s ^ 2) := by
  rcases eq_or_lt_of_le hsb with rfl | hlt
  · simp
  · let φ : ℝ → ℝ := fun m ↦ b ^ 2 - m ^ 2
    have hφ_deriv : ∀ m ∈ Ioo s b, HasDerivWithinAt φ (-(2 * m)) (Ioo s b) m := by
      intro m _
      have hd : HasDerivAt φ (0 - (2 : ℕ) * m ^ (2 - 1)) m :=
        (hasDerivAt_const m (b ^ 2)).sub (hasDerivAt_pow 2 m)
      exact (hd.congr_deriv (by push_cast; ring)).hasDerivWithinAt
    have hφ_anti : AntitoneOn φ (Ioo s b) := fun m₁ hm₁ m₂ _ hm12 ↦
      sub_le_sub_left (pow_le_pow_left₀ (hs.trans hm₁.1.le) hm12 2) _
    have hφ_img : φ '' Ioo s b = Ioo 0 (b ^ 2 - s ^ 2) := by
      ext u
      constructor
      · rintro ⟨m, hm, rfl⟩
        exact ⟨sub_pos.mpr (pow_lt_pow_left₀ hm.2 (hs.trans hm.1.le) two_ne_zero),
          sub_lt_sub_left (pow_lt_pow_left₀ hm.1 hs two_ne_zero) _⟩
      · intro hu
        have hb0 : 0 < b := hs.trans_lt hlt
        have hbu_gt : s ^ 2 < b ^ 2 - u := by linarith [hu.2]
        have hbu_lt : b ^ 2 - u < b ^ 2 := by linarith [hu.1]
        have hbu_nn : 0 ≤ b ^ 2 - u := (sq_nonneg s).trans hbu_gt.le
        refine ⟨Real.sqrt (b ^ 2 - u), ⟨?_, ?_⟩, ?_⟩
        · calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs).symm
            _ < Real.sqrt (b ^ 2 - u) := Real.sqrt_lt_sqrt (sq_nonneg s) hbu_gt
        · calc Real.sqrt (b ^ 2 - u) < Real.sqrt (b ^ 2) := Real.sqrt_lt_sqrt hbu_nn hbu_lt
            _ = b := Real.sqrt_sq hb0.le
        · dsimp only [φ]
          rw [Real.sq_sqrt hbu_nn]
          ring
    have hcov := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioo
      hφ_deriv hφ_anti (fun u : ℝ ↦ h u / Real.sqrt (b ^ 2 - s ^ 2 - u))
    rw [hφ_img] at hcov
    have hrhs : ∫ m in Ioo s b, (- -(2 * m)) •
          (h (φ m) / Real.sqrt (b ^ 2 - s ^ 2 - φ m)) =
        backwardAbel b (fun m ↦ 2 * m * h (b ^ 2 - m ^ 2)) s := by
      rw [backwardAbel_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun m _ ↦ ?_
      dsimp only [φ]
      rw [neg_neg, smul_eq_mul, show b ^ 2 - s ^ 2 - (b ^ 2 - m ^ 2) = m ^ 2 - s ^ 2 by ring,
        mul_div_assoc]
    have hlhs : ∫ u in Ioo 0 (b ^ 2 - s ^ 2), h u / Real.sqrt (b ^ 2 - s ^ 2 - u) =
        Real.Gamma (1 / 2) * riemannLiouvilleIntegral (1 / 2) 0 h (b ^ 2 - s ^ 2) := by
      have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hpos : 0 < b ^ 2 - s ^ 2 - u := sub_pos.mpr hu.2
      have hrpow : (b ^ 2 - s ^ 2 - u) ^ ((1 : ℝ) / 2 - 1) =
          (Real.sqrt (b ^ 2 - s ^ 2 - u))⁻¹ := by
        rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hpos.le, Real.sqrt_eq_rpow]
      rw [hrpow, smul_eq_mul]
      field_simp [hG.ne', (Real.sqrt_pos.mpr hpos).ne']
    rw [← hrhs, ← hcov, hlhs]

/-- Exact evaluation of the backward quadratic Abel transform on the linear profile $m \mapsto m$:
for $0 \le s \le b$, $(\mathcal{A}_b \mathrm{id})(s) = \sqrt{b^2 - s^2}$. -/
theorem backwardAbel_id {b s : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) :
    backwardAbel b id s = Real.sqrt (b ^ 2 - s ^ 2) := by
  have hid : (id : ℝ → ℝ) = fun m ↦ 2 * m * (fun _ : ℝ ↦ (1 / 2 : ℝ)) (b ^ 2 - m ^ 2) := by
    ext m; dsimp only [id]; ring
  have hnn : 0 ≤ b ^ 2 - s ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hs hsb 2)
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  rw [hid, backwardAbel_two_mul_comp_sq_sub_sq hs hsb (fun _ : ℝ ↦ (1 / 2 : ℝ)),
    riemannLiouvilleIntegral_const (by norm_num) hnn, sub_zero, smul_eq_mul,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), ← Real.sqrt_eq_rpow]
  field_simp [hG.ne']

end MeasureTheory
