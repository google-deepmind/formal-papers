module

public import PaperLib.Analysis.PDE.IntervalHeat.Modes
public import PaperLib.Analysis.PDE.NeumannEvolution.Parabolic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Linear Homogeneous Neumann Heat Equation on Bounded Intervals

For an open interval `(a, b) ⊂ ℝ` (`a < b`), horizon `T > 0`, diffusivity `κ > 0`, initial datum
`u₀ ∈ W^{1,2}(a, b)`, and source `f ∈ L²(0, T; L²(a, b))`, this module develops strong-in-time
well-posedness, quantitative energy and contraction estimates, and spatial `W^{2,2}(a, b)`
regularity of the linear homogeneous Neumann heat equation
`κ ∂_t u - ∂_{xx} u = f` on `(a, b) × (0, T)` with `∂_x u(a, t) = ∂_x u(b, t) = 0`.

## Main declarations

* Solution predicate & linearity: `TauCeti.PDE.IsIntervalNeumannHeatSol`,
  `TauCeti.PDE.isIntervalNeumannHeatSol_def`, `TauCeti.PDE.isIntervalNeumannHeatSol_iff`,
  `TauCeti.PDE.isIntervalNeumannHeatSol_iff_isLinearNeumannParabolicSolution`,
  `TauCeti.PDE.isIntervalNeumannHeatSol_zero`, `TauCeti.PDE.isIntervalNeumannHeatSol_add`,
  `TauCeti.PDE.isIntervalNeumannHeatSol_smul`, `TauCeti.PDE.isIntervalNeumannHeatSol_neg`,
  `TauCeti.PDE.isIntervalNeumannHeatSol_sub`.
* $L^2$ energy, contraction & uniqueness: `TauCeti.PDE.intervalNeumannHeat_l2_energy_identity`,
  `TauCeti.PDE.intervalNeumannHeat_l2_sub_bound`,
  `TauCeti.PDE.eqOn_and_ae_eq_of_isIntervalNeumannHeatSol`.
* Spectral existence, $H^1$ gradient energy & canonical solver:
  `TauCeti.PDE.existsUnique_intervalNeumannHeat`,
  `TauCeti.PDE.intervalNeumannHeat_h1_energy_identity`,
  `TauCeti.PDE.intervalNeumannHeat_h1_energy_sub_bound`,
  `TauCeti.PDE.intervalNeumannHeat_h1_full_sub_bound`,
  `TauCeti.PDE.intervalNeumannHeatSol`, `TauCeti.PDE.intervalNeumannHeatDeriv`,
  `TauCeti.PDE.intervalNeumannHeatSol_def`, `TauCeti.PDE.intervalNeumannHeatDeriv_def`,
  `TauCeti.PDE.intervalNeumannHeatSol_spec`, `TauCeti.PDE.intervalNeumannHeatDeriv_spec`,
  `TauCeti.PDE.intervalNeumannHeatSol_eq`, `TauCeti.PDE.intervalNeumannHeatDeriv_eq`,
  `TauCeti.PDE.intervalNeumannHeatSol_energy`, `TauCeti.PDE.intervalNeumannHeatSol_l2_energy`.
* One-dimensional `W^{2,2}(a, b)` elliptic & parabolic regularity:
  `TauCeti.PDE.wkpTwo_of_weak_neumann_laplacian`,
  `TauCeti.PDE.intervalNeumannHeat_ae_existsUnique_wkpTwo`,
  `TauCeti.PDE.intervalNeumannHeat_ae_wkpTwo`,
  `TauCeti.PDE.intervalNeumannHeat_setIntegral_iteratedGradient_sq_eq`,
  `TauCeti.PDE.intervalNeumannHeat_maximal_regularity_identity`.
* Witnesses on `(0, π)`: `TauCeti.PDE.intervalCosineW1p_zero_pi_one_ne_zero`,
  `TauCeti.PDE.isIntervalNeumannHeatSol_cosine_decay_zero_pi`,
  `TauCeti.PDE.not_isIntervalNeumannHeatSol_zero_init_cosine_zero_pi`,
  `TauCeti.PDE.not_isIntervalNeumannHeatSol_stationary_cosine_zero_pi`.

## References

* Piotr Michał Bies, Tomasz Cieślak, *Global-in-time regular unique solutions with positive
  temperature to the 1d thermoelasticity*, arXiv:2303.12522 (2023) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Interval Real Topology

section Helpers
private lemma isFiniteMeasure_Ioo_local (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.2 (by simp)

private lemma intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in a..b, f x = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma inner_lp_eq_setIntegral_Ioo {a b : ℝ} (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo a b, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma inner_lp_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) : ⟪f, g⟫_ℝ = ∫ x in a..b, f x * g x := by
  rw [inner_lp_eq_setIntegral_Ioo, intervalIntegral_eq_setIntegral_Ioo hab]

private lemma norm_clm_real_eq_abs_apply_one (A : ℝ →L[ℝ] ℝ) : ‖A‖ = |A 1| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_)
    (by simpa only [Real.norm_eq_abs, norm_one, mul_one] using A.le_opNorm (1 : ℝ))
  have hx : A x = x • A 1 := by simpa only [smul_eq_mul, mul_one] using map_smul A x (1 : ℝ)
  rw [hx, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
end Helpers

/-! ### Part 1: Solution predicate and linearity -/

section SolutionPredicate

/-- Strong-in-time homogeneous Neumann heat solution on `(a, b) × (0, T)` with diffusivity `κ`,
initial datum `u₀ ∈ W^{1,2}(a, b)`, and forcing `f : ℝ → L²(a, b)`:
`u ∈ C⁰([0, T]; W^{1,2}(a, b))`, `u 0 = u₀`, `u' ∈ L²(0, T; L²(a, b))`,
`W1p.value (u t) = W1p.value u₀ + ∫₀ᵗ u'(s) ds` on `[0, T]`, and for a.e. `t ∈ (0, T)` and all
`v ∈ W^{1,2}(a, b)`, `κ ⟪u'(t), v⟫_{L²} + ⟪∂_x u(t), ∂_x v⟫_{L²} = ⟪f(t), v⟫_{L²}`. -/
@[expose] def IsIntervalNeumannHeatSol (a b T κ : ℝ) (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))) (u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧ MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
    (∀ t ∈ Icc 0 T, W1p.value (u t) = W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s) ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      κ * ⟪u' t, W1p.value v⟫_ℝ + ⟪W1p.gradient (u t), W1p.gradient v⟫_ℝ = ⟪f t, W1p.value v⟫_ℝ

/-- Definitional expansion of `TauCeti.PDE.IsIntervalNeumannHeatSol`. -/
theorem isIntervalNeumannHeatSol_def (a b T κ : ℝ) (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))) (u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))) :
    IsIntervalNeumannHeatSol a b T κ u₀ f u u' =
      (ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧ MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ t ∈ Icc 0 T, W1p.value (u t) = W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
          κ * ⟪u' t, W1p.value v⟫_ℝ + ⟪W1p.gradient (u t), W1p.gradient v⟫_ℝ =
            ⟪f t, W1p.value v⟫_ℝ) := rfl

/-- Unfolding characterization of `TauCeti.PDE.IsIntervalNeumannHeatSol`. -/
@[simp, grind =] theorem isIntervalNeumannHeatSol_iff {a b T κ : ℝ}
    {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} :
    IsIntervalNeumannHeatSol a b T κ u₀ f u u' ↔
      ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧ MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ t ∈ Icc 0 T, W1p.value (u t) = W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
          κ * ⟪u' t, W1p.value v⟫_ℝ + ⟪W1p.gradient (u t), W1p.gradient v⟫_ℝ =
            ⟪f t, W1p.value v⟫_ℝ := Iff.rfl

/-- Equivalence between `IsIntervalNeumannHeatSol` and `IsLinearNeumannParabolicSolution`. -/
theorem isIntervalNeumannHeatSol_iff_isLinearNeumannParabolicSolution {a b T κ : ℝ}
    {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} :
    IsIntervalNeumannHeatSol a b T κ u₀ f u u' ↔
      IsLinearNeumannParabolicSolution ⟨Ioo a b, isOpen_Ioo⟩ T κ u₀ f u u' := by
  rw [isIntervalNeumannHeatSol_iff, isLinearNeumannParabolicSolution_iff]

/-- The zero trajectory solves the homogeneous Neumann heat equation with zero data. -/
theorem isIntervalNeumannHeatSol_zero (a b T κ : ℝ) : IsIntervalNeumannHeatSol a b T κ 0 0 0 0 :=
  ⟨continuousOn_const, rfl, MemLp.zero, fun _ _ ↦ by simp,
    .of_forall fun _ _ ↦ by simp⟩

/-- Linearity of `IsIntervalNeumannHeatSol` under addition of solutions. -/
theorem isIntervalNeumannHeatSol_add {a b T κ : ℝ} {u₀₁ u₀₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f₁ f₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {u₁ u₂ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u₁' u₂' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (h₁ : IsIntervalNeumannHeatSol a b T κ u₀₁ f₁ u₁ u₁')
    (h₂ : IsIntervalNeumannHeatSol a b T κ u₀₂ f₂ u₂ u₂') :
    IsIntervalNeumannHeatSol a b T κ (u₀₁ + u₀₂) (fun t ↦ f₁ t + f₂ t)
      (fun t ↦ u₁ t + u₂ t) (fun t ↦ u₁' t + u₂' t) := by
  have := isFiniteMeasure_Ioo_local 0 T
  refine ⟨h₁.1.add h₂.1, by simp [h₁.2.1, h₂.2.1], h₁.2.2.1.add h₂.2.2.1, fun t ht ↦ ?_, ?_⟩
  · have hi₁ : IntervalIntegrable u₁' volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        ((h₁.2.2.1.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
    have hi₂ : IntervalIntegrable u₂' volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        ((h₂.2.2.1.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
    rw [map_add, map_add, h₁.2.2.2.1 t ht, h₂.2.2.2.1 t ht,
      intervalIntegral.integral_add hi₁ hi₂, add_add_add_comm]
  · filter_upwards [h₁.2.2.2.2, h₂.2.2.2.2] with t ht₁ ht₂ v
    rw [map_add, inner_add_left, inner_add_left, inner_add_left]; linarith [ht₁ v, ht₂ v]

/-- Linearity of `IsIntervalNeumannHeatSol` under real scalar multiplication. -/
theorem isIntervalNeumannHeatSol_smul {a b T κ : ℝ} {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} {u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (c : ℝ)
    (hsol : IsIntervalNeumannHeatSol a b T κ u₀ f u u') :
    IsIntervalNeumannHeatSol a b T κ (c • u₀) (fun t ↦ c • f t)
      (fun t ↦ c • u t) (fun t ↦ c • u' t) := by
  refine ⟨hsol.1.const_smul c, by simp [hsol.2.1], hsol.2.2.1.const_smul c, fun t ht ↦ ?_, ?_⟩
  · rw [map_smul, map_smul, hsol.2.2.2.1 t ht, smul_add, intervalIntegral.integral_smul]
  · filter_upwards [hsol.2.2.2.2] with t ht v
    rw [map_smul, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    linear_combination c * ht v

/-- Linearity of `IsIntervalNeumannHeatSol` under negation. -/
theorem isIntervalNeumannHeatSol_neg {a b T κ : ℝ} {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} {u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hsol : IsIntervalNeumannHeatSol a b T κ u₀ f u u') :
    IsIntervalNeumannHeatSol a b T κ (-u₀) (fun t ↦ -f t) (fun t ↦ -u t) (fun t ↦ -u' t) := by
  have h := isIntervalNeumannHeatSol_smul (-1 : ℝ) hsol
  rwa [neg_one_smul ℝ u₀, show (fun t ↦ (-1 : ℝ) • f t) = fun t ↦ -f t from
      funext fun t ↦ neg_one_smul ℝ (f t),
    show (fun t ↦ (-1 : ℝ) • u t) = fun t ↦ -u t from funext fun t ↦ neg_one_smul ℝ (u t),
    show (fun t ↦ (-1 : ℝ) • u' t) = fun t ↦ -u' t from funext fun t ↦ neg_one_smul ℝ (u' t)] at h

/-- Linearity of `IsIntervalNeumannHeatSol` under subtraction of solutions. -/
theorem isIntervalNeumannHeatSol_sub {a b T κ : ℝ} {u₀₁ u₀₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f₁ f₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {u₁ u₂ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u₁' u₂' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (h₁ : IsIntervalNeumannHeatSol a b T κ u₀₁ f₁ u₁ u₁')
    (h₂ : IsIntervalNeumannHeatSol a b T κ u₀₂ f₂ u₂ u₂') :
    IsIntervalNeumannHeatSol a b T κ (u₀₁ - u₀₂) (fun t ↦ f₁ t - f₂ t)
      (fun t ↦ u₁ t - u₂ t) (fun t ↦ u₁' t - u₂' t) := by
  have h := isIntervalNeumannHeatSol_add h₁ (isIntervalNeumannHeatSol_neg h₂)
  rwa [← sub_eq_add_neg,
    show (fun t ↦ f₁ t + -f₂ t) = fun t ↦ f₁ t - f₂ t from funext fun _ ↦ (sub_eq_add_neg _ _).symm,
    show (fun t ↦ u₁ t + -u₂ t) = fun t ↦ u₁ t - u₂ t from funext fun _ ↦ (sub_eq_add_neg _ _).symm,
    show (fun t ↦ u₁' t + -u₂' t) = fun t ↦ u₁' t - u₂' t from
      funext fun _ ↦ (sub_eq_add_neg _ _).symm] at h

end SolutionPredicate

/-! ### Part 2: $L^2$ energy identity, $L^2$ contraction bound, and uniqueness -/

section L2EnergyAndUniqueness

/-- **$L^2(a, b)$ energy identity** for any strong-in-time homogeneous Neumann heat solution:
`(κ / 2) ‖u(t)‖_{L²}² + ∫₀ᵗ ‖∂_x u(s)‖_{L²}² ds =
  (κ / 2) ‖u₀‖_{L²}² + ∫₀ᵗ ⟪f(s), u(s)⟫_{L²} ds`. -/
theorem intervalNeumannHeat_l2_energy_identity {a b T κ : ℝ} (hT : 0 ≤ T)
    {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hsol : IsIntervalNeumannHeatSol a b T κ u₀ f u u') {t : ℝ} (ht : t ∈ Icc 0 T) :
    (κ / 2) * ‖W1p.value (u t)‖ ^ 2 + ∫ s in (0 : ℝ)..t, ‖W1p.gradient (u s)‖ ^ 2 =
      (κ / 2) * ‖W1p.value u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪f s, W1p.value (u s)⟫_ℝ :=
  linearNeumannParabolic_l2_energy_identity hT
    (isIntervalNeumannHeatSol_iff_isLinearNeumannParabolicSolution.mp hsol) ht

/-- **$L^2(a, b)$ stability / contraction bound** for the difference of any two strong-in-time
homogeneous Neumann heat solutions on `[0, T]` (`κ > 0`) with integrable forcing in
`L¹(0, T; L²(a, b))`:
`‖u₁(t) - u₂(t)‖_{L²} ≤ ‖u₀₁ - u₀₂‖_{L²} + (2 / κ) ∫₀ᵗ ‖f₁(s) - f₂(s)‖_{L²} ds`. -/
theorem intervalNeumannHeat_l2_sub_bound {a b T κ : ℝ} (hκ : 0 < κ)
    {u₀₁ u₀₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f₁ f₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {u₁ u₂ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u₁' u₂' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hf₁ : IntegrableOn f₁ (Ioo 0 T) volume) (hf₂ : IntegrableOn f₂ (Ioo 0 T) volume)
    (h₁ : IsIntervalNeumannHeatSol a b T κ u₀₁ f₁ u₁ u₁')
    (h₂ : IsIntervalNeumannHeatSol a b T κ u₀₂ f₂ u₂ u₂') {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖W1p.value (u₁ t - u₂ t)‖ ≤
      ‖W1p.value (u₀₁ - u₀₂)‖ + (2 / κ) * ∫ s in (0 : ℝ)..t, ‖f₁ s - f₂ s‖ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  set w : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun s ↦ u₁ s - u₂ s
  set g : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun s ↦ f₁ s - f₂ s
  have hw_sol := isIntervalNeumannHeatSol_sub h₁ h₂
  have hg_int : IntegrableOn g (Ioo 0 T) volume := hf₁.sub hf₂
  have hφ_cont : ContinuousOn (fun s ↦ ‖W1p.value (w s)‖) (Icc 0 t) :=
    ((W1p.value (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).continuous.comp_continuousOn (hw_sol.1.mono (Icc_subset_Icc_right ht.2))).norm
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht.1⟩ hφ_cont
  set M : ℝ := ‖W1p.value (w t₀)‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have ht_le_M : ‖W1p.value (w t)‖ ≤ M := hmax (right_mem_Icc.mpr ht.1)
  have hen := intervalNeumannHeat_l2_energy_identity hT hw_sol ⟨ht₀.1, ht₀.2.trans ht.2⟩
  have hgrad_nn : 0 ≤ ∫ s in (0 : ℝ)..t₀, ‖W1p.gradient (w s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht₀.1 fun _ _ ↦ sq_nonneg _
  have hg_t0 : IntegrableOn g (Ioo 0 t₀) volume :=
    hg_int.mono_set (Ioo_subset_Ioo_right (ht₀.2.trans ht.2))
  have hw_val_meas : AEStronglyMeasurable (fun s ↦ W1p.value (w s))
      (volume.restrict (Ioo 0 t₀)) :=
    (((W1p.value (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (p := 2)).continuous.comp_continuousOn
      (hw_sol.1.mono (Icc_subset_Icc_right (ht₀.2.trans ht.2)))).aestronglyMeasurable
        measurableSet_Icc).mono_set Ioo_subset_Icc_self
  have hinner_int : IntervalIntegrable (fun s ↦ ⟪g s, W1p.value (w s)⟫_ℝ) volume 0 t₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀.1]
    refine (hg_t0.norm.mul_const M).mono' (hg_t0.aestronglyMeasurable.inner hw_val_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hmax ⟨hs.1.le, hs.2.le.trans ht₀.2⟩) (norm_nonneg _))
  have hnorm_g_t0 : IntervalIntegrable (fun s ↦ ‖g s‖ * M) volume 0 t₀ :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀.1).mpr hg_t0.norm).mul_const M
  have hforc_le : ∫ s in (0 : ℝ)..t₀, ⟪g s, W1p.value (w s)⟫_ℝ ≤
      M * ∫ s in (0 : ℝ)..t, ‖g s‖ := by
    calc ∫ s in (0 : ℝ)..t₀, ⟪g s, W1p.value (w s)⟫_ℝ
        ≤ ∫ s in (0 : ℝ)..t₀, ‖g s‖ * M :=
          intervalIntegral.integral_mono_on ht₀.1 hinner_int hnorm_g_t0 fun s hs ↦
            (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
              (hmax ⟨hs.1, hs.2.trans ht₀.2⟩) (norm_nonneg _))
      _ = M * ∫ s in (0 : ℝ)..t₀, ‖g s‖ := by rw [intervalIntegral.integral_mul_const, mul_comm]
      _ ≤ M * ∫ s in (0 : ℝ)..t, ‖g s‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hM_nn
          rw [intervalIntegral_eq_setIntegral_Ioo ht₀.1, intervalIntegral_eq_setIntegral_Ioo ht.1]
          exact setIntegral_mono_set ((hg_int.mono_set (Ioo_subset_Ioo_right ht.2)).norm)
            (.of_forall fun _ ↦ norm_nonneg _) (Ioo_subset_Ioo_right ht₀.2).eventuallySubset
  set A : ℝ := ‖W1p.value (u₀₁ - u₀₂)‖; set I : ℝ := ∫ s in (0 : ℝ)..t, ‖g s‖
  have hA_nn : 0 ≤ A := norm_nonneg _
  have hB_nn : 0 ≤ I / κ :=
    div_nonneg (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _) hκ.le
  have hquad : (κ / 2) * M ^ 2 ≤ (κ / 2) * A ^ 2 + M * I := by linarith [hen, hgrad_nn, hforc_le]
  have hmul_quad : M ^ 2 ≤ A ^ 2 + 2 * (I / κ) * M := by
    have h1 := mul_le_mul_of_nonneg_left hquad (div_pos two_pos hκ).le
    have h2 : (2 / κ) * ((κ / 2) * M ^ 2) = M ^ 2 := by field_simp [hκ.ne']
    have h3 : (2 / κ) * ((κ / 2) * A ^ 2 + M * I) = A ^ 2 + 2 * (I / κ) * M := by
      field_simp [hκ.ne']
    linarith
  have habs := abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg hA_nn hB_nn] :
    (M - I / κ) ^ 2 ≤ (A + I / κ) ^ 2) (add_nonneg hA_nn hB_nn)
  exact ht_le_M.trans (by linarith [habs.2, show (2 / κ) * I = 2 * (I / κ) by ring])

/-- **Uniqueness of strong-in-time interval Neumann heat solutions.** Any two solutions on `[0, T]`
(`0 ≤ T`, `κ > 0`) with the same initial datum `u₀` and forcing `f` agree everywhere on `[0, T]`,
and their time derivatives agree almost everywhere on `(0, T)`. -/
theorem eqOn_and_ae_eq_of_isIntervalNeumannHeatSol {a b T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ)
    {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {u₁ u₂ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u₁' u₂' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (h₁ : IsIntervalNeumannHeatSol a b T κ u₀ f u₁ u₁')
    (h₂ : IsIntervalNeumannHeatSol a b T κ u₀ f u₂ u₂') :
    EqOn u₁ u₂ (Icc 0 T) ∧ u₁' =ᵐ[volume.restrict (Ioo 0 T)] u₂' :=
  eqOn_and_ae_eq_of_isLinearNeumannParabolicSolution hT hκ
    (isIntervalNeumannHeatSol_iff_isLinearNeumannParabolicSolution.mp h₁)
    (isIntervalNeumannHeatSol_iff_isLinearNeumannParabolicSolution.mp h₂)

end L2EnergyAndUniqueness

/-! ### Part 3: Spectral existence, uniqueness, $H^1$ gradient energy, and canonical solver -/

section SpectralExistence

private def modeCoeff (κ μ c₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(μ / κ) * t) * c₀ +
    κ⁻¹ * Real.exp (-(μ / κ) * t) * ∫ s in (0 : ℝ)..t, Real.exp ((μ / κ) * s) * g s

private def modeDeriv (κ μ c₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  κ⁻¹ * (g t - μ * modeCoeff κ μ c₀ g t)

private lemma modeCoeff_zero (κ μ c₀ : ℝ) (g : ℝ → ℝ) : modeCoeff κ μ c₀ g 0 = c₀ := by
  simp [modeCoeff]

private lemma mode_ode_pointwise {κ : ℝ} (hκ : 0 < κ) (μ c₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    κ * modeDeriv κ μ c₀ g t + μ * modeCoeff κ μ c₀ g t = g t := by
  dsimp only [modeDeriv]; rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]; ring

private lemma exp_mul_integrableOn {T : ℝ} (α : ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 T) volume) :
    IntegrableOn (fun s ↦ Real.exp (α * s) * g s) (Ioo 0 T) volume := by
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (α * s)) := by fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := T)
    |>.exists_bound_of_continuousOn hcont.continuousOn
  refine (hg.norm.const_mul M).mono' (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM s (Ioo_subset_Icc_self hs)) (norm_nonneg _)

private lemma continuousOn_modeCoeff {T : ℝ} (hT : 0 ≤ T) (κ μ c₀ : ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 T) volume) : ContinuousOn (modeCoeff κ μ c₀ g) (Icc 0 T) :=
  ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(μ / κ) * t) * c₀).continuousOn).add <|
    ((by fun_prop : Continuous fun t : ℝ ↦ κ⁻¹ * Real.exp (-(μ / κ) * t)).continuousOn).mul
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        (exp_mul_integrableOn (μ / κ) hg) ⟨le_rfl, hT⟩)

private lemma modeCoeff_ftc {T : ℝ} (hT : 0 ≤ T) {κ : ℝ} (hκ : 0 < κ) (μ c₀ : ℝ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 T) volume) {t : ℝ} (ht : t ∈ Icc 0 T) :
    modeCoeff κ μ c₀ g t = c₀ + ∫ s in (0 : ℝ)..t, modeDeriv κ μ c₀ g s := by
  have hint : IntervalIntegrable (fun s ↦ Real.exp ((μ / κ) * s) * g s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr (exp_mul_integrableOn (μ / κ) hg)
  have hc1 : ContDiff ℝ 1 (fun r : ℝ ↦ Real.exp (-(μ / κ) * r) * c₀) := by fun_prop
  have hc2 : ContDiff ℝ 1 (fun r : ℝ ↦ κ⁻¹ * Real.exp (-(μ / κ) * r)) := by fun_prop
  have hac_T : AbsolutelyContinuousOnInterval (modeCoeff κ μ c₀ g) 0 T :=
    hc1.contDiffOn.absolutelyContinuousOnInterval.add
      (hc2.contDiffOn.absolutelyContinuousOnInterval.fun_mul
        (hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc))
  have hftc := (hac_T.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)).integral_deriv_eq_sub
  rw [modeCoeff_zero] at hftc
  have hd_eq : ∫ s in (0 : ℝ)..t, deriv (modeCoeff κ μ c₀ g) s =
      ∫ s in (0 : ℝ)..t, modeDeriv κ μ c₀ g s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hint.ae_hasDerivAt_integral] with s hs hs_mem
    rw [uIoc_of_le ht.1] at hs_mem
    have hs_T : s ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩
    have hd_e1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(μ / κ) * r))
        (Real.exp (-(μ / κ) * s) * -(μ / κ)) s :=
      (((hasDerivAt_id' s).const_mul (-(μ / κ))).congr_deriv (mul_one _)).exp
    refine (((hd_e1.mul_const c₀).add
      ((hd_e1.const_mul κ⁻¹).mul (hs hs_T 0 left_mem_uIcc))).congr_deriv ?_).deriv
    have hexp : Real.exp (-(μ / κ) * s) * Real.exp ((μ / κ) * s) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    dsimp only [modeDeriv, modeCoeff]
    have hrew : κ⁻¹ * (Real.exp (-(μ / κ) * s) * -(μ / κ)) *
          (∫ r in (0 : ℝ)..s, Real.exp ((μ / κ) * r) * g r) +
        κ⁻¹ * Real.exp (-(μ / κ) * s) * (Real.exp ((μ / κ) * s) * g s) =
        κ⁻¹ * (Real.exp (-(μ / κ) * s) * Real.exp ((μ / κ) * s)) * g s -
          κ⁻¹ * μ * (κ⁻¹ * Real.exp (-(μ / κ) * s) *
            ∫ r in (0 : ℝ)..s, Real.exp ((μ / κ) * r) * g r) := by field_simp [hκ.ne']; ring
    rw [hrew, hexp, mul_one]; field_simp [hκ.ne']; ring
  linarith

private lemma memLp_modeDeriv {T : ℝ} (hT : 0 ≤ T) (κ μ c₀ : ℝ)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    MemLp (modeDeriv κ μ c₀ g) 2 (volume.restrict (Ioo 0 T)) := by
  have := isFiniteMeasure_Ioo_local 0 T
  exact (hg.sub (((continuousOn_modeCoeff hT κ μ c₀ (hg.integrable one_le_two))
    |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2)
    |>.const_mul μ)).const_mul κ⁻¹

private lemma sq_intervalIntegral_le_mul_setIntegral_sq {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    (∫ s in (0 : ℝ)..t, f s) ^ 2 ≤ T * ∫ s in Ioo 0 T, f s ^ 2 := by
  rw [intervalIntegral_eq_setIntegral_Ioo ht.1]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [Ioo_self, Measure.restrict_empty, integral_zero_measure, zero_pow two_ne_zero]
    exact mul_nonneg hT (integral_nonneg fun _ ↦ sq_nonneg _)
  · have := isFiniteMeasure_Ioo_local 0 t
    have hf_t := hf.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo 0 t)) := memLp_const 1
    have hcs := norm_inner_le_norm (𝕜 := ℝ) (h1.toLp _) (hf_t.toLp f)
    have hin : ⟪h1.toLp (fun _ : ℝ ↦ (1 : ℝ)), hf_t.toLp f⟫_ℝ = ∫ s in Ioo 0 t, f s := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [h1.coeFn_toLp, hf_t.coeFn_toLp] with s hs1 hsf
      change ⟪(h1.toLp _) s, (hf_t.toLp f) s⟫_ℝ = f s
      rw [hs1, hsf, RCLike.inner_apply, conj_trivial, mul_one]
    have hn1 : ‖h1.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ ^ 2 = t := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, integral_congr_ae
        (h1.coeFn_toLp.mono fun s hs ↦ by rw [hs, norm_one, one_pow]), setIntegral_const,
        Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht.1, smul_eq_mul, mul_one]
    have hnf : ‖hf_t.toLp f‖ ^ 2 ≤ ∫ s in Ioo 0 T, f s ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, integral_congr_ae
        (hf_t.coeFn_toLp.mono fun s hs ↦ by rw [hs, Real.norm_eq_abs, sq_abs])]
      exact setIntegral_mono_set hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
        (Ioo_subset_Ioo_right ht.2).eventuallySubset
    rw [hin, Real.norm_eq_abs] at hcs
    calc (∫ s in Ioo 0 t, f s) ^ 2 = |∫ s in Ioo 0 t, f s| ^ 2 := (sq_abs _).symm
      _ ≤ (‖h1.toLp _‖ * ‖hf_t.toLp f‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = t * ‖hf_t.toLp f‖ ^ 2 := by rw [mul_pow, hn1]
      _ ≤ T * ∫ s in Ioo 0 T, f s ^ 2 := mul_le_mul ht.2 hnf (sq_nonneg _) hT

private lemma mode_energy_identity {T : ℝ} (hT : 0 ≤ T) {κ : ℝ} (hκ : 0 < κ) {μ : ℝ} (hμ : 0 ≤ μ)
    (c₀ : ℝ) {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    κ * (∫ s in (0 : ℝ)..t, modeDeriv κ μ c₀ g s ^ 2) + (μ / 2) * modeCoeff κ μ c₀ g t ^ 2 =
      (μ / 2) * c₀ ^ 2 + (∫ s in (0 : ℝ)..t, g s * modeDeriv κ μ c₀ g s) ∧
    κ * (∫ s in (0 : ℝ)..T, modeDeriv κ μ c₀ g s ^ 2) + μ * modeCoeff κ μ c₀ g t ^ 2 ≤
      2 * (μ * c₀ ^ 2 + κ⁻¹ * ∫ s in Ioo 0 T, g s ^ 2) := by
  have := isFiniteMeasure_Ioo_local 0 T
  set c := modeCoeff κ μ c₀ g; set c' := modeDeriv κ μ c₀ g
  have hg_int : IntegrableOn g (Ioo 0 T) volume := hg.integrable one_le_two
  have hc'_mem : MemLp c' 2 (volume.restrict (Ioo 0 T)) := memLp_modeDeriv hT κ μ c₀ hg
  have hc_mem : MemLp c 2 (volume.restrict (Ioo 0 T)) :=
    (continuousOn_modeCoeff hT κ μ c₀ hg_int).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hident : ∀ r ∈ Icc 0 T, κ * (∫ s in (0 : ℝ)..r, c' s ^ 2) + (μ / 2) * c r ^ 2 =
      (μ / 2) * c₀ ^ 2 + ∫ s in (0 : ℝ)..r, g s * c' s := fun r hr ↦ by
    have hboch := half_norm_sq_bochner_primitive_eq hT c₀ hc'_mem hr
    rw [← modeCoeff_ftc hT hκ μ c₀ hg_int hr, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs,
      sq_abs] at hboch
    have hprim_eq : ∫ s in (0 : ℝ)..r, ⟪c' s, c₀ + ∫ q in (0 : ℝ)..s, c' q⟫_ℝ =
        ∫ s in (0 : ℝ)..r, c s * c' s := by
      refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hr.1] at hs
      rw [← modeCoeff_ftc hT hκ μ c₀ hg_int ⟨hs.1.le, hs.2.trans hr.2⟩,
        RCLike.inner_apply, conj_trivial]
    rw [hprim_eq] at hboch
    have hi1 : IntervalIntegrable (fun s ↦ κ * c' s ^ 2) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
        ((hc'_mem.integrable_sq.const_mul κ).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl))
    have hi2 : IntervalIntegrable (fun s ↦ μ * (c s * c' s)) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
        (((hc_mem.integrable_mul hc'_mem).const_mul μ).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl))
    have hode_int : (∫ s in (0 : ℝ)..r, κ * c' s ^ 2) + (∫ s in (0 : ℝ)..r, μ * (c s * c' s)) =
        ∫ s in (0 : ℝ)..r, g s * c' s := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr_ae (.of_forall fun s _ ↦ ?_)
      calc κ * c' s ^ 2 + μ * (c s * c' s) = (κ * c' s + μ * c s) * c' s := by ring
        _ = g s * c' s := by rw [mode_ode_pointwise hκ μ c₀ g s]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hode_int
    linear_combination hode_int + μ * hboch
  refine ⟨hident t ht, ?_⟩
  have hyoung : ∀ r ∈ Icc 0 T, (κ / 2) * (∫ s in (0 : ℝ)..r, c' s ^ 2) + (μ / 2) * c r ^ 2 ≤
      (μ / 2) * c₀ ^ 2 + (1 / (2 * κ)) * ∫ s in Ioo 0 T, g s ^ 2 := fun r hr ↦ by
    have hsub : Measure.restrict volume (Ioo 0 r) ≤ volume.restrict (Ioo 0 T) :=
      Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl
    have hi_gc' : Integrable (fun s ↦ g s * c' s) (volume.restrict (Ioo 0 r)) :=
      (hg.integrable_mul hc'_mem).mono_measure hsub
    have hi_c : Integrable (fun s ↦ (κ / 2) * c' s ^ 2) (volume.restrict (Ioo 0 r)) :=
      (hc'_mem.integrable_sq.const_mul (κ / 2)).mono_measure hsub
    have hi_g : Integrable (fun s ↦ (1 / (2 * κ)) * g s ^ 2) (volume.restrict (Ioo 0 r)) :=
      (hg.integrable_sq.const_mul (1 / (2 * κ))).mono_measure hsub
    have hle_y : ∫ s in (0 : ℝ)..r, g s * c' s ≤
        (κ / 2) * (∫ s in (0 : ℝ)..r, c' s ^ 2) + (1 / (2 * κ)) * ∫ s in Ioo 0 r, g s ^ 2 := by
      rw [intervalIntegral_eq_setIntegral_Ioo hr.1, intervalIntegral_eq_setIntegral_Ioo hr.1]
      have h1 := integral_mono hi_gc' (hi_c.add hi_g) fun s ↦ by
        simp only [Pi.add_apply]
        have hdiff : (κ / 2) * c' s ^ 2 + (1 / (2 * κ)) * g s ^ 2 - g s * c' s =
            (1 / (2 * κ)) * (κ * c' s - g s) ^ 2 := by field_simp [hκ.ne']; ring
        linarith [show 0 ≤ (1 / (2 * κ)) * (κ * c' s - g s) ^ 2 by positivity]
      rwa [Pi.add_def, integral_add hi_c hi_g, integral_const_mul, integral_const_mul] at h1
    have hg_mono := setIntegral_mono_set hg.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
      (Ioo_subset_Ioo_right hr.2).eventuallySubset
    nlinarith [hident r hr, mul_le_mul_of_nonneg_left hg_mono (show 0 ≤ 1 / (2 * κ) by positivity)]
  have hT_bd := hyoung T ⟨hT, le_rfl⟩; have ht_bd := hyoung t ht
  rw [show 1 / (2 * κ) = (1 / 2) * κ⁻¹ by ring] at hT_bd ht_bd
  have hc'_nn : 0 ≤ ∫ s in (0 : ℝ)..t, c' s ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg (c' s)
  nlinarith [hc'_nn, show 0 ≤ (μ / 2) * c T ^ 2 by positivity]

private lemma hasSum_setIntegral_inner_sq_of_hilbertBasis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {T : ℝ} {h : ℝ → H}
    (hh : MemLp h 2 (volume.restrict (Ioo 0 T))) :
    HasSum (fun i ↦ ∫ s in Ioo 0 T, ⟪h s, b i⟫_ℝ ^ 2) (∫ s in Ioo 0 T, ‖h s‖ ^ 2) := by
  let ν := volume.restrict (Ioo 0 T)
  have hh_sq : Integrable (fun s ↦ ‖h s‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have hpt : ∀ s, HasSum (fun i ↦ ⟪h s, b i⟫_ℝ ^ 2) (‖h s‖ ^ 2) := fun s ↦ by
    rw [← real_inner_self_eq_norm_sq]
    exact (b.hasSum_inner_mul_inner (h s) (h s)).congr_fun fun i ↦ by
      rw [real_inner_comm (b i) (h s), sq]
  have hmeas : ∀ i, AEStronglyMeasurable (fun s ↦ ⟪h s, b i⟫_ℝ ^ 2) ν := fun i ↦
    (hh.aestronglyMeasurable.inner aestronglyMeasurable_const).pow 2
  have hl : ∫⁻ s, ∑' i, ENNReal.ofReal (⟪h s, b i⟫_ℝ ^ 2) ∂ν =
      ∑' i, ∫⁻ s, ENNReal.ofReal (⟪h s, b i⟫_ℝ ^ 2) ∂ν :=
    lintegral_tsum fun i ↦ (hmeas i).aemeasurable.ennreal_ofReal
  have hl_lhs : ∫⁻ s, ∑' i, ENNReal.ofReal (⟪h s, b i⟫_ℝ ^ 2) ∂ν =
      ENNReal.ofReal (∫ s, ‖h s‖ ^ 2 ∂ν) :=
    (lintegral_congr fun s ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hpt s).summable,
        (hpt s).tsum_eq]).trans
      (ofReal_integral_eq_lintegral_ofReal hh_sq (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hi_int : ∀ i, Integrable (fun s ↦ ⟪h s, b i⟫_ℝ ^ 2) ν := fun i ↦ by
    refine hh_sq.mono' (hmeas i) (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := real_inner_le_norm (h s) (b i); have h2 := real_inner_le_norm (-(h s)) (b i)
    rw [b.orthonormal.1 i, mul_one] at h1 h2; rw [inner_neg_left, norm_neg] at h2
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, h1⟩) 2
  have hl_rhs : ∀ i, ∫⁻ s, ENNReal.ofReal (⟪h s, b i⟫_ℝ ^ 2) ∂ν =
      ENNReal.ofReal (∫ s, ⟪h s, b i⟫_ℝ ^ 2 ∂ν) := fun i ↦
    (ofReal_integral_eq_lintegral_ofReal (hi_int i) (.of_forall fun _ ↦ sq_nonneg _)).symm
  simp_rw [hl_rhs] at hl; rw [hl_lhs] at hl
  have hsummable : Summable (fun i ↦ ∫ s, ⟪h s, b i⟫_ℝ ^ 2 ∂ν) :=
    (ENNReal.summable_toReal (hl ▸ ENNReal.ofReal_ne_top)).congr fun _ ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)
  have h1 := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsummable
  rw [← hl] at h1
  rw [← (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp h1]
  exact hsummable.hasSum

private lemma hasSum_intervalIntegral_inner_of_hilbertBasis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {T t : ℝ}
    (ht : t ∈ Icc 0 T) {h u' : ℝ → H} {c' : ℕ → ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (Ioo 0 T))) (hu' : MemLp u' 2 (volume.restrict (Ioo 0 T)))
    (hu'_coord : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ i, ⟪u' s, b i⟫_ℝ = c' i s) :
    HasSum (fun i ↦ ∫ s in (0 : ℝ)..t, ⟪h s, b i⟫_ℝ * c' i s)
      (∫ s in (0 : ℝ)..t, ⟪h s, u' s⟫_ℝ) := by
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hh_p : MemLp (fun s ↦ h s + u' s) 2 (volume.restrict (Ioo 0 t)) :=
    (hh.add hu').mono_measure (Measure.restrict_mono hsub le_rfl)
  have hh_m : MemLp (fun s ↦ h s - u' s) 2 (volume.restrict (Ioo 0 t)) :=
    (hh.sub hu').mono_measure (Measure.restrict_mono hsub le_rfl)
  have hpolar := ((hasSum_setIntegral_inner_sq_of_hilbertBasis b hh_p).sub
    (hasSum_setIntegral_inner_sq_of_hilbertBasis b hh_m)).mul_left (1 / 4 : ℝ)
  rw [intervalIntegral_eq_setIntegral_Ioo ht.1]
  have hrhs : (1 / 4 : ℝ) * ((∫ s in Ioo 0 t, ‖h s + u' s‖ ^ 2) -
      ∫ s in Ioo 0 t, ‖h s - u' s‖ ^ 2) = ∫ s in Ioo 0 t, ⟪h s, u' s⟫_ℝ := by
    rw [← integral_sub ((memLp_two_iff_integrable_sq_norm hh_p.aestronglyMeasurable).mp hh_p)
      ((memLp_two_iff_integrable_sq_norm hh_m.aestronglyMeasurable).mp hh_m), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun s ↦ by
      dsimp only; rw [norm_add_sq_real, norm_sub_sq_real]; ring)
  rw [hrhs] at hpolar; refine hpolar.congr_fun fun i ↦ ?_
  rw [intervalIntegral_eq_setIntegral_Ioo ht.1]
  have hp_int : Integrable (fun s ↦ ⟪h s + u' s, b i⟫_ℝ ^ 2) (volume.restrict (Ioo 0 t)) :=
    (((innerSL ℝ (b i)).comp_memLp' hh_p).integrable_sq).congr (.of_forall fun s ↦ by
      change ⟪b i, h s + u' s⟫_ℝ ^ 2 = ⟪h s + u' s, b i⟫_ℝ ^ 2; rw [real_inner_comm])
  have hm_int : Integrable (fun s ↦ ⟪h s - u' s, b i⟫_ℝ ^ 2) (volume.restrict (Ioo 0 t)) :=
    (((innerSL ℝ (b i)).comp_memLp' hh_m).integrable_sq).congr (.of_forall fun s ↦ by
      change ⟪b i, h s - u' s⟫_ℝ ^ 2 = ⟪h s - u' s, b i⟫_ℝ ^ 2; rw [real_inner_comm])
  rw [← integral_sub hp_int hm_int, ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hu'_coord] with s hs
  rw [inner_add_left, inner_sub_left, hs i]; ring

private lemma exists_continuousOn_of_hilbertBasis_modes {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (fV : HilbertBasis ℕ ℝ V) {T : ℝ} (hT : 0 ≤ T)
    (u₀ : V) {q : ℕ → ℝ → ℝ} {M : ℕ → ℝ} (hM_sum : Summable M)
    (hq_cont : ∀ i, ContinuousOn (q i) (Icc 0 T)) (hq_bd : ∀ i, ∀ t ∈ Icc 0 T, q i t ^ 2 ≤ M i)
    (hq0 : ∀ i, q i 0 = fV.repr u₀ i) :
    ∃ u : ℝ → V,
      ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧ ∀ t ∈ Icc 0 T, ∀ i, fV.repr (u t) i = q i t := by
  classical
  have hmem : ∀ t ∈ Icc 0 T, Memℓp (fun i ↦ q i t) 2 := fun t ht ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hM_sum
    · rw [ENNReal.toReal_ofNat, Real.rpow_two]; exact sq_nonneg _
    · rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]; exact hq_bd i t ht
  let u : ℝ → V := fun t ↦
    if ht : t ∈ Icc 0 T then fV.repr.symm ⟨fun i ↦ q i t, hmem t ht⟩ else u₀
  have hu_repr : ∀ t ∈ Icc 0 T, ∀ i, fV.repr (u t) i = q i t := fun t ht i ↦ by
    rw [show u t = fV.repr.symm ⟨fun j ↦ q j t, hmem t ht⟩ from dite_eq_left ht,
      LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
  refine ⟨u, ?_,
    fV.repr.injective (lp.ext (funext fun i ↦ (hu_repr 0 ⟨le_rfl, hT⟩ i).trans (hq0 i))), hu_repr⟩
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hM_sum.hasSum (ε ^ 2 / 8) (by positivity))
  have hfin_cont : ContinuousOn (fun t ↦ ∑ i ∈ S, (q i t - q i t₀) ^ 2) (Icc 0 T) :=
    continuousOn_finsetSum S fun i _ ↦ ((hq_cont i).sub continuousOn_const).pow 2
  obtain ⟨δ, hδ, hfin_lt⟩ :=
    Metric.continuousOn_iff.mp hfin_cont t₀ ht₀ (ε ^ 2 / 2) (by positivity)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hnorm_sq : ‖u t - u t₀‖ ^ 2 = ∑' i, (q i t - q i t₀) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    refine ((fV.hasSum_inner_mul_inner (u t - u t₀) (u t - u t₀)).congr_fun
      fun i ↦ ?_).tsum_eq.symm
    rw [real_inner_comm (fV i) _, ← fV.repr_apply_apply, map_sub, FunLike.coe_sub, Pi.sub_apply,
      hu_repr t ht i, hu_repr t₀ ht₀ i, sq]
  have hterm_le : ∀ i, (q i t - q i t₀) ^ 2 ≤ 4 * M i := fun i ↦ by
    nlinarith [hq_bd i t ht, hq_bd i t₀ ht₀, sq_nonneg (q i t + q i t₀)]
  have hsum_diff := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le (hM_sum.mul_left 4)
  let Sc : Set ℕ := (S : Set ℕ)ᶜ
  have hsplit := (hsum_diff.sum_add_tsum_compl (s := S)).symm
  have htail_M : ∑' i : Sc, M i < ε ^ 2 / 8 := by
    have h1 := eq_sub_iff_add_eq'.mpr (hM_sum.sum_add_tsum_compl (s := S))
    have h2 := hS S le_rfl
    rw [Real.dist_eq, abs_of_nonpos] at h2
    · linarith
    · linarith [hM_sum.sum_le_tsum S (fun i _ ↦ (sq_nonneg (q i t₀)).trans (hq_bd i t₀ ht₀))]
  have htail_le : ∑' i : Sc, (q i t - q i t₀) ^ 2 ≤ 4 * ∑' i : Sc, M i := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun i ↦ hterm_le i) (hsum_diff.subtype (· ∈ Sc))
      ((hM_sum.mul_left 4).subtype (· ∈ Sc))
  have hf := hfin_lt t ht hdist
  simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, Real.dist_eq, sub_zero] at hf
  have hfin_val := (le_abs_self _).trans_lt hf
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (u t - u t₀), show ‖u t - u t₀‖ ^ 2 < ε ^ 2 by linarith]

private lemma exists_memLp_of_hilbertBasis_sq_summable {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {T : ℝ}
    {c' : ℕ → ℝ → ℝ} (hc'_mem : ∀ i, MemLp (c' i) 2 (volume.restrict (Ioo 0 T)))
    (hsum_int : Summable (fun i ↦ ∫ s in Ioo 0 T, c' i s ^ 2)) :
    ∃ u' : ℝ → H, MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ i, ⟪u' s, b i⟫_ℝ = c' i s) ∧
      (∀ t ∈ Icc 0 T, HasSum (fun i ↦ ∫ s in (0 : ℝ)..t, c' i s ^ 2)
        (∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2)) := by
  classical
  have : SeparableSpace H := separableSpace_of_hilbertBasis b
  let ν := volume.restrict (Ioo 0 T)
  have hmeas_sq : ∀ i, AEMeasurable (fun s ↦ ENNReal.ofReal (c' i s ^ 2)) ν := fun i ↦
    ((hc'_mem i).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal
  have hl_tsum : ∫⁻ s, ∑' i, ENNReal.ofReal (c' i s ^ 2) ∂ν =
      ENNReal.ofReal (∑' i, ∫ s, c' i s ^ 2 ∂ν) := by
    rw [lintegral_tsum hmeas_sq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_int]
    exact tsum_congr fun i ↦ (ofReal_integral_eq_lintegral_ofReal (hc'_mem i).integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hae_fin := ae_lt_top' (AEMeasurable.tsum hmeas_sq) (hl_tsum.symm ▸ ENNReal.ofReal_ne_top)
  let S_good : Set ℝ := {s | ∑' i, ENNReal.ofReal (c' i s ^ 2) < ∞}
  have hgood_sum : ∀ s ∈ S_good, Memℓp (fun i ↦ c' i s) 2 := fun s hs ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact (ENNReal.summable_toReal hs.ne).congr fun i ↦ by
      rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofNat, Real.norm_eq_abs,
        Real.rpow_two, sq_abs]
  let u' : ℝ → H := fun s ↦
    if hs : s ∈ S_good then b.repr.symm ⟨fun i ↦ c' i s, hgood_sum s hs⟩ else 0
  have hu'_coord : ∀ᵐ s ∂ν, ∀ i, ⟪u' s, b i⟫_ℝ = c' i s := by
    filter_upwards [hae_fin] with s hs i
    rw [show u' s = b.repr.symm ⟨fun j ↦ c' j s, hgood_sum s hs⟩ from dite_eq_left hs,
      real_inner_comm, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
  have hu'_norm_sq : (fun s ↦ ‖u' s‖ ^ 2) =ᵐ[ν] fun s ↦ ∑' i, c' i s ^ 2 := by
    filter_upwards [hu'_coord] with s hs; rw [← real_inner_self_eq_norm_sq]
    refine ((b.hasSum_inner_mul_inner (u' s) (u' s)).congr_fun fun i ↦ ?_).tsum_eq.symm
    rw [real_inner_comm (u' s) (b i), hs i, sq]
  have hu'_aemeas : AEStronglyMeasurable u' ν := by
    rw [TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)]; intro v
    have hv_sum : ∀ᵐ s ∂ν, HasSum (fun i ↦ ⟪v, b i⟫_ℝ * c' i s) ⟪v, u' s⟫_ℝ := by
      filter_upwards [hu'_coord] with s hs
      exact (b.hasSum_inner_mul_inner v (u' s)).congr_fun fun i ↦ by
        rw [real_inner_comm (u' s) (b i), hs i]
    exact aestronglyMeasurable_of_tendsto_ae _ (fun S ↦ Finset.aestronglyMeasurable_fun_sum S
      fun i _ ↦ (hc'_mem i).aestronglyMeasurable.const_mul _) (hv_sum.mono fun _ hs ↦ hs)
  have hu'_int_sq : Integrable (fun s ↦ ‖u' s‖ ^ 2) ν := by
    refine ⟨hu'_aemeas.norm.pow 2, (hasFiniteIntegral_congr hu'_norm_sq).mpr ?_⟩
    refine (lintegral_congr_ae ?_).trans_lt (hl_tsum.trans_lt ENNReal.ofReal_lt_top)
    filter_upwards [hae_fin] with s hs
    rw [Real.eNorm_eq_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
        ((ENNReal.summable_toReal hs.ne).congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _))]
  have hu'_mem : MemLp u' 2 ν := (memLp_two_iff_integrable_sq_norm hu'_aemeas).mpr hu'_int_sq
  refine ⟨u', hu'_mem, hu'_coord, fun t ht ↦ ?_⟩
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  rw [intervalIntegral_eq_setIntegral_Ioo ht.1]
  refine (hasSum_setIntegral_inner_sq_of_hilbertBasis b
    (hu'_mem.mono_measure (Measure.restrict_mono hsub le_rfl))).congr_fun fun i ↦ ?_
  rw [intervalIntegral_eq_setIntegral_Ioo ht.1]
  exact integral_congr_ae <| (ae_restrict_of_ae_restrict_of_subset hsub hu'_coord).mono fun s hs ↦
    by dsimp only; rw [hs i]

/-- **Spectral existence, uniqueness, and exact $H^1$ gradient energy identity** for the
homogeneous Neumann heat equation on `(a, b) × (0, T)` (`a < b`, `T > 0`, `κ > 0`) with initial
datum `u₀ ∈ W^{1,2}(a, b)` and source `f ∈ L²(0, T; L²(a, b))`. -/
theorem existsUnique_intervalNeumannHeat {a b T κ : ℝ} (hab : a < b) (hT : 0 < T) (hκ : 0 < κ)
    (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∃ (u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
      (u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
      IsIntervalNeumannHeatSol a b T κ u₀ f u u' ∧
      (∀ t ∈ Icc 0 T,
        κ * (∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2) + (1 / 2) * ‖W1p.gradient (u t)‖ ^ 2 =
          (1 / 2) * ‖W1p.gradient u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪f s, u' s⟫_ℝ) ∧
      ∀ (v : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
        (v' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))),
        IsIntervalNeumannHeatSol a b T κ u₀ f v v' →
          EqOn v u (Icc 0 T) ∧ v' =ᵐ[volume.restrict (Ioo 0 T)] u' := by
  have := isFiniteMeasure_Ioo_local 0 T
  let B := intervalCosineHilbertBasis hab; let BV := intervalCosineW1pHilbertBasis hab
  let μ := intervalCosineEigenvalue a b
  have hμ : ∀ k, 0 ≤ μ k := intervalCosineEigenvalue_nonneg a b
  have hg_mem : ∀ k, MemLp (fun s ↦ ⟪f s, B k⟫_ℝ) 2 (volume.restrict (Ioo 0 T)) := fun k ↦
    ((innerSL ℝ (B k)).comp_memLp' hf).ae_eq (.of_forall fun s ↦ real_inner_comm (f s) (B k))
  have hparseval_sq := hasSum_mul_inner_sq_norm_gradient_sq ⟨Ioo a b, isOpen_Ioo⟩ B
    (intervalCosineW1p hab) μ hμ (value_intervalCosineW1p hab)
    (inner_gradient_intervalCosineW1p hab)
  have hparseval_bilin := hasSum_mul_inner_mul_inner_gradient ⟨Ioo a b, isOpen_Ioo⟩ B
    (intervalCosineW1p hab) μ hμ (value_intervalCosineW1p hab)
    (inner_gradient_intervalCosineW1p hab)
  have hg_sum := (hasSum_setIntegral_inner_sq_of_hilbertBasis B hf).summable
  have hc₀_sum : Summable (fun k ↦ ⟪W1p.value u₀, B k⟫_ℝ ^ 2) :=
    ((B.hasSum_inner_mul_inner (W1p.value u₀) (W1p.value u₀)).congr_fun fun k ↦ by
      rw [real_inner_comm (W1p.value u₀) (B k), sq]).summable
  have hc'_sum : Summable (fun k ↦ ∫ s in Ioo 0 T,
      modeDeriv κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) s ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (((hparseval_sq u₀).summable.add (hg_sum.mul_left κ⁻¹)).mul_left (2 * κ⁻¹))
    have hen := (mode_energy_identity hT.le hκ (hμ k) ⟪W1p.value u₀, B k⟫_ℝ (hg_mem k)
      ⟨hT.le, le_rfl⟩).2
    rw [intervalIntegral_eq_setIntegral_Ioo hT.le] at hen
    have h1 := le_trans (le_add_of_nonneg_right (mul_nonneg (hμ k) (sq_nonneg _))) hen
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hκ.le)
    rw [inv_mul_cancel_left₀ hκ.ne'] at h2; linarith
  have hM_sum : Summable (fun k ↦ 2 * ⟪W1p.value u₀, B k⟫_ℝ ^ 2 +
      2 * (μ k * ⟪W1p.value u₀, B k⟫_ℝ ^ 2) +
      2 * T * (∫ s in Ioo 0 T,
        modeDeriv κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) s ^ 2) +
      2 * κ⁻¹ * ∫ s in Ioo 0 T, ⟪f s, B k⟫_ℝ ^ 2) :=
    (((hc₀_sum.mul_left 2).add ((hparseval_sq u₀).summable.mul_left 2)).add
      (hc'_sum.mul_left (2 * T))).add (hg_sum.mul_left (2 * κ⁻¹))
  have hq_cont : ∀ k, ContinuousOn (fun t ↦ Real.sqrt (1 + μ k) *
      modeCoeff κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) t) (Icc 0 T) :=
    fun k ↦ continuousOn_const.mul (continuousOn_modeCoeff hT.le κ (μ k) _
      ((hg_mem k).integrable one_le_two))
  have hq_bd : ∀ k, ∀ t ∈ Icc 0 T, (Real.sqrt (1 + μ k) *
        modeCoeff κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) t) ^ 2 ≤
      2 * ⟪W1p.value u₀, B k⟫_ℝ ^ 2 + 2 * (μ k * ⟪W1p.value u₀, B k⟫_ℝ ^ 2) +
        2 * T * (∫ s in Ioo 0 T,
          modeDeriv κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) s ^ 2) +
        2 * κ⁻¹ * ∫ s in Ioo 0 T, ⟪f s, B k⟫_ℝ ^ 2 := fun k t ht ↦ by
    rw [mul_pow, Real.sq_sqrt (by linarith [hμ k])]
    have hftc := modeCoeff_ftc hT.le hκ (μ k) ⟪W1p.value u₀, B k⟫_ℝ
      ((hg_mem k).integrable one_le_two) ht
    have hcs := sq_intervalIntegral_le_mul_setIntegral_sq hT.le ht
      (memLp_modeDeriv hT.le κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (hg_mem k))
    have hc_sq : modeCoeff κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) t ^ 2 ≤
        2 * ⟪W1p.value u₀, B k⟫_ℝ ^ 2 + 2 * T * ∫ s in Ioo 0 T,
          modeDeriv κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) s ^ 2 := by
      rw [hftc]; nlinarith [sq_nonneg (⟪W1p.value u₀, B k⟫_ℝ -
        ∫ s in (0 : ℝ)..t, modeDeriv κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun r ↦ ⟪f r, B k⟫_ℝ) s)]
    have hen := (mode_energy_identity hT.le hκ (hμ k) ⟪W1p.value u₀, B k⟫_ℝ (hg_mem k) ht).2
    have hc'_nn : 0 ≤ κ * ∫ s in (0 : ℝ)..T,
        modeDeriv κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) s ^ 2 :=
      mul_nonneg hκ.le (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
    linarith
  have hq0 : ∀ k, Real.sqrt (1 + μ k) *
      modeCoeff κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) 0 = BV.repr u₀ k :=
    fun k ↦ by rw [intervalCosineW1pHilbertBasis_repr_apply hab u₀ k, modeCoeff_zero]
  obtain ⟨u, hu_cont, hu0, hu_repr⟩ :=
    exists_continuousOn_of_hilbertBasis_modes BV hT.le u₀ hM_sum hq_cont hq_bd hq0
  have hu_coord : ∀ t ∈ Icc 0 T, ∀ k, ⟪W1p.value (u t), B k⟫_ℝ =
      modeCoeff κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) t := fun t ht k ↦ by
    have h1 := hu_repr t ht k
    rw [intervalCosineW1pHilbertBasis_repr_apply hab (u t) k] at h1
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (by linarith [hμ k])).ne' h1
  obtain ⟨u', hu'_mem, hu'_coord, hu'_parseval⟩ :=
    exists_memLp_of_hilbertBasis_sq_summable B (fun k ↦ memLp_modeDeriv hT.le κ (μ k)
      ⟪W1p.value u₀, B k⟫_ℝ (hg_mem k)) hc'_sum
  have hu_ftc : ∀ t ∈ Icc 0 T, W1p.value (u t) = W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s := by
    intro t ht
    have hint_u' : IntervalIntegrable u' volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
        ((hu'_mem.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
    apply B.repr.injective; refine lp.ext (funext fun k ↦ ?_)
    rw [map_add, FunLike.coe_add, Pi.add_apply, B.repr_apply_apply, B.repr_apply_apply,
      B.repr_apply_apply, real_inner_comm (W1p.value (u t)) (B k), hu_coord t ht k,
      real_inner_comm (W1p.value u₀) (B k),
      modeCoeff_ftc hT.le hκ (μ k) _ ((hg_mem k).integrable one_le_two) ht]
    congr 1
    have hcomm := (innerSL ℝ (B k)).intervalIntegral_comp_comm hint_u'
    change (∫ s in (0 : ℝ)..t, _) = (innerSL ℝ (B k)) (∫ s in (0 : ℝ)..t, u' s)
    rw [← hcomm, intervalIntegral_eq_setIntegral_Ioo ht.1, intervalIntegral_eq_setIntegral_Ioo ht.1]
    exact integral_congr_ae <| (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right ht.2) hu'_coord).mono fun s hs ↦ by
        change _ = ⟪B k, u' s⟫_ℝ; rw [real_inner_comm (u' s) (B k), hs k]
  have hpde : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      κ * ⟪u' t, W1p.value v⟫_ℝ + ⟪W1p.gradient (u t), W1p.gradient v⟫_ℝ =
        ⟪f t, W1p.value v⟫_ℝ := by
    filter_upwards [hu'_coord, ae_restrict_mem measurableSet_Ioo] with t ht_u' ht_mem v
    have hs1 := ((B.hasSum_inner_mul_inner (u' t) (W1p.value v)).mul_left κ).congr_fun fun k ↦ by
      rw [ht_u' k, real_inner_comm (W1p.value v) (B k)]
    have hs2 := (hparseval_bilin (u t) v).congr_fun fun k ↦ by
      rw [hu_coord t (Ioo_subset_Icc_self ht_mem) k]
    have hs3 := (B.hasSum_inner_mul_inner (f t) (W1p.value v)).congr_fun fun k ↦ by
      rw [real_inner_comm (W1p.value v) (B k)]
    refine (hs1.add hs2).unique (hs3.congr_fun fun k ↦ ?_)
    have hode := mode_ode_pointwise hκ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) t
    calc κ * (modeDeriv κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) t *
            ⟪W1p.value v, B k⟫_ℝ) +
          μ k * modeCoeff κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) t *
            ⟪W1p.value v, B k⟫_ℝ
        = (κ * modeDeriv κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) t +
            μ k * modeCoeff κ (μ k) ⟪W1p.value u₀, B k⟫_ℝ (fun s ↦ ⟪f s, B k⟫_ℝ) t) *
            ⟪W1p.value v, B k⟫_ℝ := by ring
      _ = ⟪f t, B k⟫_ℝ * ⟪W1p.value v, B k⟫_ℝ := by rw [hode]
  have hsol : IsIntervalNeumannHeatSol a b T κ u₀ f u u' := ⟨hu_cont, hu0, hu'_mem, hu_ftc, hpde⟩
  refine ⟨u, u', hsol, fun t ht ↦ ?_, fun v v' hv ↦
    eqOn_and_ae_eq_of_isIntervalNeumannHeatSol hT.le hκ hv hsol⟩
  have hs_u' := (hu'_parseval t ht).mul_left κ
  have hs_grad_t := ((hparseval_sq (u t)).mul_left (1 / 2)).congr_fun fun k ↦ by
    rw [hu_coord t ht k]
  have hs_grad_0 := (hparseval_sq u₀).mul_left (1 / 2)
  have hs_forcing := hasSum_intervalIntegral_inner_of_hilbertBasis B ht hf hu'_mem hu'_coord
  refine (hs_u'.add hs_grad_t).unique ((hs_grad_0.add hs_forcing).congr_fun fun k ↦ ?_)
  linarith [(mode_energy_identity hT.le hκ (hμ k) ⟪W1p.value u₀, B k⟫_ℝ (hg_mem k) ht).1]

/-- **Exact $H^1(a, b)$ gradient energy identity** for every strong-in-time homogeneous Neumann heat
solution on `(a, b) × (0, T)` (`a < b`, `T > 0`, `κ > 0`) with `f ∈ L²(0, T; L²(a, b))`:
`κ ∫₀ᵗ ‖u'(s)‖_{L²}² ds + (1 / 2) ‖∂_x u(t)‖_{L²}² =
  (1 / 2) ‖∂_x u₀‖_{L²}² + ∫₀ᵗ ⟪f(s), u'(s)⟫_{L²} ds`. -/
theorem intervalNeumannHeat_h1_energy_identity {a b T κ : ℝ} (hab : a < b) (hT : 0 < T)
    (hκ : 0 < κ) {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} {u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hsol : IsIntervalNeumannHeatSol a b T κ u₀ f u u') {t : ℝ} (ht : t ∈ Icc 0 T) :
    κ * (∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2) + (1 / 2) * ‖W1p.gradient (u t)‖ ^ 2 =
      (1 / 2) * ‖W1p.gradient u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪f s, u' s⟫_ℝ := by
  obtain ⟨w, w', _, henergy, huniq⟩ := existsUnique_intervalNeumannHeat hab hT hκ u₀ hf
  obtain ⟨heq_u, hae_u'⟩ := huniq u u' hsol
  have hae_t := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hae_u'
  have hint_sq : ∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2 = ∫ s in (0 : ℝ)..t, ‖w' s‖ ^ 2 := by
    rw [intervalIntegral_eq_setIntegral_Ioo ht.1, intervalIntegral_eq_setIntegral_Ioo ht.1]
    exact integral_congr_ae (hae_t.mono fun s hs ↦ by dsimp only; rw [hs])
  have hint_in : ∫ s in (0 : ℝ)..t, ⟪f s, u' s⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪f s, w' s⟫_ℝ := by
    rw [intervalIntegral_eq_setIntegral_Ioo ht.1, intervalIntegral_eq_setIntegral_Ioo ht.1]
    exact integral_congr_ae (hae_t.mono fun s hs ↦ by dsimp only; rw [hs])
  rw [heq_u ht, hint_sq, hint_in]; exact henergy t ht

/-- **Sharp $H^1$ gradient-and-dissipation difference bound on `[0, t]`** for any two solutions on
`[0, T]` (`a < b`, `T > 0`, `κ > 0`) with `f₁, f₂ ∈ L²(0, T; L²(a, b))`:
`κ ∫₀ᵗ ‖u₁'(s) - u₂'(s)‖² ds + ‖∂_x(u₁(t) - u₂(t))‖² ≤
  ‖∂_x(u₀₁ - u₀₂)‖² + κ⁻¹ ∫₀ᵀ ‖f₁(s) - f₂(s)‖² ds`. -/
theorem intervalNeumannHeat_h1_energy_sub_bound {a b T κ : ℝ} (hab : a < b) (hT : 0 < T)
    (hκ : 0 < κ) {u₀₁ u₀₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f₁ f₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {u₁ u₂ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u₁' u₂' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo 0 T))) (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo 0 T)))
    (h₁ : IsIntervalNeumannHeatSol a b T κ u₀₁ f₁ u₁ u₁')
    (h₂ : IsIntervalNeumannHeatSol a b T κ u₀₂ f₂ u₂ u₂') {t : ℝ} (ht : t ∈ Icc 0 T) :
    κ * (∫ s in (0 : ℝ)..t, ‖u₁' s - u₂' s‖ ^ 2) + ‖W1p.gradient (u₁ t - u₂ t)‖ ^ 2 ≤
      ‖W1p.gradient (u₀₁ - u₀₂)‖ ^ 2 + κ⁻¹ * ∫ s in (0 : ℝ)..T, ‖f₁ s - f₂ s‖ ^ 2 := by
  have := isFiniteMeasure_Ioo_local 0 T
  set g : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun s ↦ f₁ s - f₂ s
  set w' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun s ↦ u₁' s - u₂' s
  have hg : MemLp g 2 (volume.restrict (Ioo 0 T)) := hf₁.sub hf₂
  have hw_sol := isIntervalNeumannHeatSol_sub h₁ h₂
  have hw' : MemLp w' 2 (volume.restrict (Ioo 0 T)) := hw_sol.2.2.1
  have hen := intervalNeumannHeat_h1_energy_identity hab hT hκ hg hw_sol ht
  have hsub : Measure.restrict volume (Ioo 0 t) ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
  have hi_in : Integrable (fun s ↦ ⟪g s, w' s⟫_ℝ) (volume.restrict (Ioo 0 t)) :=
    (hg.integrable_inner hw').mono_measure hsub
  have hi_w : Integrable (fun s ↦ (κ / 2) * ‖w' s‖ ^ 2) (volume.restrict (Ioo 0 t)) :=
    ((hw'.norm.integrable_sq).const_mul (κ / 2)).mono_measure hsub
  have hi_g : Integrable (fun s ↦ (1 / (2 * κ)) * ‖g s‖ ^ 2) (volume.restrict (Ioo 0 t)) :=
    ((hg.norm.integrable_sq).const_mul (1 / (2 * κ))).mono_measure hsub
  have hyoung : ∫ s in (0 : ℝ)..t, ⟪g s, w' s⟫_ℝ ≤
      (κ / 2) * (∫ s in (0 : ℝ)..t, ‖w' s‖ ^ 2) + (1 / (2 * κ)) * ∫ s in Ioo 0 t, ‖g s‖ ^ 2 := by
    rw [intervalIntegral_eq_setIntegral_Ioo ht.1, intervalIntegral_eq_setIntegral_Ioo ht.1]
    have h1 := integral_mono hi_in (hi_w.add hi_g) fun s ↦ by
      simp only [Pi.add_apply]
      have hcs := real_inner_le_norm (g s) (w' s)
      have hexp : (κ / 2) * ‖w' s‖ ^ 2 + (1 / (2 * κ)) * ‖g s‖ ^ 2 - ‖g s‖ * ‖w' s‖ =
          (1 / (2 * κ)) * (κ * ‖w' s‖ - ‖g s‖) ^ 2 := by field_simp [hκ.ne']; ring
      linarith [show 0 ≤ (1 / (2 * κ)) * (κ * ‖w' s‖ - ‖g s‖) ^ 2 by positivity]
    rwa [Pi.add_def, integral_add hi_w hi_g, integral_const_mul, integral_const_mul] at h1
  have hg_mono : ∫ s in Ioo 0 t, ‖g s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, ‖g s‖ ^ 2 := by
    rw [intervalIntegral_eq_setIntegral_Ioo hT.le]
    exact setIntegral_mono_set hg.norm.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
      (Ioo_subset_Ioo_right ht.2).eventuallySubset
  rw [show 1 / (2 * κ) = (1 / 2) * κ⁻¹ by ring] at hyoung
  linarith [mul_le_mul_of_nonneg_left hg_mono (show 0 ≤ (1 / 2) * κ⁻¹ by positivity)]

/-- **Combined full-horizon dissipation and pointwise gradient difference bound** on `[0, T]`:
`κ ∫₀ᵀ ‖u₁'(s) - u₂'(s)‖² ds + ‖∂_x(u₁(t) - u₂(t))‖² ≤
  2 (‖∂_x(u₀₁ - u₀₂)‖² + κ⁻¹ ∫₀ᵀ ‖f₁(s) - f₂(s)‖² ds)`. -/
theorem intervalNeumannHeat_h1_full_sub_bound {a b T κ : ℝ} (hab : a < b) (hT : 0 < T)
    (hκ : 0 < κ) {u₀₁ u₀₂ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f₁ f₂ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {u₁ u₂ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u₁' u₂' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo 0 T))) (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo 0 T)))
    (h₁ : IsIntervalNeumannHeatSol a b T κ u₀₁ f₁ u₁ u₁')
    (h₂ : IsIntervalNeumannHeatSol a b T κ u₀₂ f₂ u₂ u₂') {t : ℝ} (ht : t ∈ Icc 0 T) :
    κ * (∫ s in (0 : ℝ)..T, ‖u₁' s - u₂' s‖ ^ 2) + ‖W1p.gradient (u₁ t - u₂ t)‖ ^ 2 ≤
      2 * (‖W1p.gradient (u₀₁ - u₀₂)‖ ^ 2 + κ⁻¹ * ∫ s in (0 : ℝ)..T, ‖f₁ s - f₂ s‖ ^ 2) := by
  have hb_t := intervalNeumannHeat_h1_energy_sub_bound hab hT hκ hf₁ hf₂ h₁ h₂ ht
  have hb_T := intervalNeumannHeat_h1_energy_sub_bound hab hT hκ hf₁ hf₂ h₁ h₂ ⟨hT.le, le_rfl⟩
  have hnn_t : 0 ≤ κ * ∫ s in (0 : ℝ)..t, ‖u₁' s - u₂' s‖ ^ 2 :=
    mul_nonneg hκ.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
  linarith [sq_nonneg ‖W1p.gradient (u₁ T - u₂ T)‖]

section BundledSolver
variable {a b T κ : ℝ} (hab : a < b) (hT : 0 < T) (hκ : 0 < κ)

/-- Canonical bundled trajectory `t ↦ u(t) ∈ W^{1,2}(a, b)` solving `IsIntervalNeumannHeatSol`. -/
@[expose] def intervalNeumannHeatSol (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  (existsUnique_intervalNeumannHeat hab hT hκ u₀ hf).choose

/-- Canonical bundled weak time derivative `t ↦ u'(t) ∈ L²(a, b)` of `intervalNeumannHeatSol`. -/
@[expose] def intervalNeumannHeatDeriv (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (existsUnique_intervalNeumannHeat hab hT hκ u₀ hf).choose_spec.choose

/-- Definitional formula for `TauCeti.PDE.intervalNeumannHeatSol`. -/
theorem intervalNeumannHeatSol_def (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    intervalNeumannHeatSol hab hT hκ u₀ hf =
      (existsUnique_intervalNeumannHeat hab hT hκ u₀ hf).choose := rfl

/-- Definitional formula for `TauCeti.PDE.intervalNeumannHeatDeriv`. -/
theorem intervalNeumannHeatDeriv_def (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    intervalNeumannHeatDeriv hab hT hκ u₀ hf =
      (existsUnique_intervalNeumannHeat hab hT hκ u₀ hf).choose_spec.choose := rfl

/-- Specification of `intervalNeumannHeatSol` and `intervalNeumannHeatDeriv`. -/
theorem intervalNeumannHeatSol_spec (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    IsIntervalNeumannHeatSol a b T κ u₀ f
      (intervalNeumannHeatSol hab hT hκ u₀ hf) (intervalNeumannHeatDeriv hab hT hκ u₀ hf) :=
  (existsUnique_intervalNeumannHeat hab hT hκ u₀ hf).choose_spec.choose_spec.1

/-- `L²(0, T; L²(a, b))` integrability of `intervalNeumannHeatDeriv`. -/
theorem intervalNeumannHeatDeriv_spec (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    MemLp (intervalNeumannHeatDeriv hab hT hκ u₀ hf) 2 (volume.restrict (Ioo 0 T)) :=
  (intervalNeumannHeatSol_spec hab hT hκ u₀ hf).2.2.1

@[simp] theorem intervalNeumannHeatSol_zero (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    intervalNeumannHeatSol hab hT hκ u₀ hf 0 = u₀ :=
  (intervalNeumannHeatSol_spec hab hT hκ u₀ hf).2.1

/-- Uniqueness characterization of `intervalNeumannHeatSol` on `[0, T]`. -/
theorem intervalNeumannHeatSol_eq {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {v : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {v' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hv : IsIntervalNeumannHeatSol a b T κ u₀ f v v') :
    EqOn v (intervalNeumannHeatSol hab hT hκ u₀ hf) (Icc 0 T) :=
  ((existsUnique_intervalNeumannHeat hab hT hκ u₀ hf).choose_spec.choose_spec.2.2 v v' hv).1

/-- Almost-everywhere uniqueness characterization of `intervalNeumannHeatDeriv` on `(0, T)`. -/
theorem intervalNeumannHeatDeriv_eq {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {v : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {v' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hv : IsIntervalNeumannHeatSol a b T κ u₀ f v v') :
    v' =ᵐ[volume.restrict (Ioo 0 T)] intervalNeumannHeatDeriv hab hT hκ u₀ hf :=
  ((existsUnique_intervalNeumannHeat hab hT hκ u₀ hf).choose_spec.choose_spec.2.2 v v' hv).2

/-- Exact $H^1$ gradient energy identity for `intervalNeumannHeatSol` and
`intervalNeumannHeatDeriv`. -/
theorem intervalNeumannHeatSol_energy (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    κ * (∫ s in (0 : ℝ)..t, ‖intervalNeumannHeatDeriv hab hT hκ u₀ hf s‖ ^ 2) +
        (1 / 2) * ‖W1p.gradient (intervalNeumannHeatSol hab hT hκ u₀ hf t)‖ ^ 2 =
      (1 / 2) * ‖W1p.gradient u₀‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, ⟪f s, intervalNeumannHeatDeriv hab hT hκ u₀ hf s⟫_ℝ :=
  (existsUnique_intervalNeumannHeat hab hT hκ u₀ hf).choose_spec.choose_spec.2.1 t ht

/-- Exact $L^2$ energy identity for `intervalNeumannHeatSol`. -/
theorem intervalNeumannHeatSol_l2_energy (u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (κ / 2) * ‖W1p.value (intervalNeumannHeatSol hab hT hκ u₀ hf t)‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, ‖W1p.gradient (intervalNeumannHeatSol hab hT hκ u₀ hf s)‖ ^ 2 =
      (κ / 2) * ‖W1p.value u₀‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, ⟪f s, W1p.value (intervalNeumannHeatSol hab hT hκ u₀ hf s)⟫_ℝ :=
  intervalNeumannHeat_l2_energy_identity hT.le (intervalNeumannHeatSol_spec hab hT hκ u₀ hf) ht

end BundledSolver
end SpectralExistence

/-! ### Part 4: One-dimensional `W^{2,2}(a, b)` elliptic & parabolic regularity -/

section EllipticAndParabolicWkpTwo

/-- **One-dimensional `W^{2,2}(a, b)` elliptic regularity and homogeneous Neumann boundary trace.**
If `u ∈ W^{1,2}(a, b)` and `g ∈ L²(a, b)` (`a < b`) satisfy `⟪∂_x u, ∂_x v⟫_{L²} = ⟪g, v⟫_{L²}` for
all `v ∈ W^{1,2}(a, b)`, then there exists a unique `U ∈ W^{2,2}(a, b)` lifting `u`, satisfying
`∂_{xx} U = -g` a.e. on `(a, b)`, vanishing derivative traces at `a` and `b`, and
`‖Wkp.iteratedGradient 1 U‖ = ‖g‖`. -/
theorem wkpTwo_of_weak_neumann_laplacian {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hweak : ∀ v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ = ⟪g, W1p.value v⟫_ℝ) :
    ∃! U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      Wkp.lowerOrder 1 U = u ∧
      (fun x ↦ Wkp.iteratedGradient 1 U x 1) =ᵐ[volume.restrict (Ioo a b)] (fun x ↦ -g x) ∧
      Wkp.derivIntervalRepresentativeL hab U ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
      Wkp.derivIntervalRepresentativeL hab U ⟨b, right_mem_Icc.2 hab.le⟩ = 0 ∧
      ‖Wkp.iteratedGradient 1 U‖ = ‖g‖ := by
  have := isFiniteMeasure_Ioo_local a b
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hu_mem := Lp.memLp (W1p.value u); have hu'_mem := Lp.memLp (W1p.gradient u)
  have hu''_mem : MemLp (fun x ↦ -g x) 2 (volume.restrict (Ioo a b)) := (Lp.memLp g).neg
  have hd₁ : HasWeakLineDerivOn volume Ω (W1p.value u) (W1p.gradient u) 1 := by
    simpa using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
  have hd₂ : HasWeakLineDerivOn volume Ω (W1p.gradient u) (fun x ↦ -g x) 1 := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, IntegrableOn.locallyIntegrableOn (hu'_mem.integrable one_le_two),
        IntegrableOn.locallyIntegrableOn (hu''_mem.integrable one_le_two), fun φ ↦ ?_⟩
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (Ω := Ω) φ 1,
      ← TauCeti.setIntegral_smul_eq_integral_smul (Ω := Ω) φ]
    let vφ : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 φ
    have hv_val := W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ
    have hv_grad : (W1p.gradient vφ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] deriv (φ : ℝ → ℝ) := by
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx, gradient_eq_deriv']
    have hL : ∫ x in (Ω : Set ℝ), lineDeriv ℝ (φ : ℝ → ℝ) x 1 • W1p.gradient u x =
        ⟪W1p.gradient u, W1p.gradient vφ⟫_ℝ := by
      rw [inner_lp_eq_setIntegral_Ioo]; refine integral_congr_ae (hv_grad.mono fun x hx ↦ ?_)
      dsimp only [Ω]; rw [TauCeti.lineDeriv_one, smul_eq_mul, hx, mul_comm]
    have hR : -∫ x in (Ω : Set ℝ), (φ : ℝ → ℝ) x • (-g x) = ⟪g, W1p.value vφ⟫_ℝ := by
      rw [inner_lp_eq_setIntegral_Ioo, ← integral_neg]
      refine integral_congr_ae (hv_val.mono fun x hx ↦ ?_)
      dsimp only [Ω]; rw [smul_eq_mul, hx]; ring
    rw [hL, hR]; exact hweak vφ
  obtain ⟨U, hU0, _, hU2⟩ :=
    Wkp.exists_two_of_hasWeakLineDerivOn hu_mem hu'_mem hu''_mem hd₁ hd₂
  have hU_lo : Wkp.lowerOrder 1 U = u :=
    W1p.ext_value ((Wkp.value_lowerOrder_one U).trans (Lp.ext hU0))
  have hU_norm : ‖Wkp.iteratedGradient 1 U‖ = ‖g‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hU2.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [norm_clm_real_eq_abs_apply_one, hx, abs_neg, Real.norm_eq_abs])
  let dU : W1p volume Ω 2 := Wkp.derivW1pL a b 2 U
  have hdU_val : W1p.value dU = W1p.gradient u := by rw [Wkp.value_derivW1pL, hU_lo]
  have hdU_grad := (Wkp.gradient_derivW1pL_ae U).trans hU2
  have htrace_pair : ∀ v : W1p volume Ω 2,
      (W1p.intervalTraceL hab dU).2 * (W1p.intervalTraceL hab v).2 -
        (W1p.intervalTraceL hab dU).1 * (W1p.intervalTraceL hab v).1 = 0 := fun v ↦ by
    have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab dU v
    have h1 : ∫ t in a..b, W1p.intervalRepresentativeL hab dU (projIcc a b hab.le t) *
        W1p.gradient v t = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
      rw [inner_lp_eq_intervalIntegral hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le,
        intervalIntegral_eq_setIntegral_Ioo hab.le]
      exact integral_congr_ae ((W1p.value_ae_eq_intervalRepresentativeL hab dU).mono
        fun t ht ↦ by dsimp only at ht ⊢; rw [← ht, hdU_val])
    have h2 : ∫ t in a..b, W1p.gradient dU t *
        W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) = -⟪g, W1p.value v⟫_ℝ := by
      rw [inner_lp_eq_intervalIntegral hab.le, ← intervalIntegral.integral_neg,
        intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
      refine integral_congr_ae ?_
      filter_upwards [hdU_grad, W1p.value_ae_eq_intervalRepresentativeL hab v] with t htg htv
      rw [htg, ← htv]; ring
    linarith [hibp, h1, h2, hweak v]
  have ha0 : Wkp.derivIntervalRepresentativeL hab U ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    have h := htrace_pair (W1p.intervalLiftL (p := 2) a b (1, 0))
    rw [W1p.intervalTraceL_intervalLiftL hab (1, 0), W1p.intervalTraceL_apply] at h
    rw [Wkp.derivIntervalRepresentativeL_def]; dsimp only [dU] at h ⊢; linarith
  have hb0 : Wkp.derivIntervalRepresentativeL hab U ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
    have h := htrace_pair (W1p.intervalLiftL (p := 2) a b (0, 1))
    rw [W1p.intervalTraceL_intervalLiftL hab (0, 1), W1p.intervalTraceL_apply] at h
    rw [Wkp.derivIntervalRepresentativeL_def]; dsimp only [dU] at h ⊢; linarith
  refine ⟨U, ⟨hU_lo, hU2, ha0, hb0, hU_norm⟩, fun U' hU' ↦ ?_⟩
  apply Wkp.ext 2; rw [← Wkp.value_lowerOrder_one U', ← Wkp.value_lowerOrder_one U, hU'.1, hU_lo]

/-- **Pointwise-in-time a.e. `W^{2,2}(a, b)` regularity** for any strong-in-time homogeneous
Neumann heat solution on `(a, b) × (0, T)` (`a < b`). -/
theorem intervalNeumannHeat_ae_existsUnique_wkpTwo {a b T κ : ℝ} (hab : a < b)
    {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hsol : IsIntervalNeumannHeatSol a b T κ u₀ f u u') :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∃! U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
        Wkp.lowerOrder 1 U = u t ∧
        (fun x ↦ Wkp.iteratedGradient 1 U x 1) =ᵐ[volume.restrict (Ioo a b)]
          (fun x ↦ -(f t - κ • u' t) x) ∧
        Wkp.derivIntervalRepresentativeL hab U ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
        Wkp.derivIntervalRepresentativeL hab U ⟨b, right_mem_Icc.2 hab.le⟩ = 0 ∧
        ‖Wkp.iteratedGradient 1 U‖ = ‖f t - κ • u' t‖ := by
  filter_upwards [hsol.2.2.2.2] with t ht
  refine wkpTwo_of_weak_neumann_laplacian hab (u t) (f t - κ • u' t) fun v ↦ ?_
  rw [inner_sub_left, real_inner_smul_left]; linarith [ht v]

/-- **Time-parametrized `W^{2,2}(a, b)` trajectory lift** for any strong-in-time homogeneous
Neumann heat solution on `(a, b) × (0, T)` (`a < b`). -/
theorem intervalNeumannHeat_ae_wkpTwo {a b T κ : ℝ} (hab : a < b)
    {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hsol : IsIntervalNeumannHeatSol a b T κ u₀ f u u') :
    ∃ U : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        Wkp.lowerOrder 1 (U t) = u t ∧
        (fun x ↦ Wkp.iteratedGradient 1 (U t) x 1) =ᵐ[volume.restrict (Ioo a b)]
          (fun x ↦ -(f t - κ • u' t) x) ∧
        Wkp.derivIntervalRepresentativeL hab (U t) ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
        Wkp.derivIntervalRepresentativeL hab (U t) ⟨b, right_mem_Icc.2 hab.le⟩ = 0 ∧
        ‖Wkp.iteratedGradient 1 (U t)‖ = ‖f t - κ • u' t‖ := by
  classical
  let P : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 → Prop := fun t W ↦
    Wkp.lowerOrder 1 W = u t ∧
    (fun x ↦ Wkp.iteratedGradient 1 W x 1) =ᵐ[volume.restrict (Ioo a b)]
      (fun x ↦ -(f t - κ • u' t) x) ∧
    Wkp.derivIntervalRepresentativeL hab W ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
    Wkp.derivIntervalRepresentativeL hab W ⟨b, right_mem_Icc.2 hab.le⟩ = 0 ∧
    ‖Wkp.iteratedGradient 1 W‖ = ‖f t - κ • u' t‖
  refine ⟨fun t ↦ if ht : ∃ W, P t W then ht.choose else 0, ?_⟩
  filter_upwards [intervalNeumannHeat_ae_existsUnique_wkpTwo hab hsol] with t ht
  exact dite_eq_left ht.exists ▸ ht.exists.choose_spec

/-- **$L^2(0, T)$ second-derivative isometric identity** for any `W^{2,2}(a, b)` lift `U` of an
interval Neumann heat solution with `f ∈ L²(0, T; L²(a, b))`:
`∫_{(0, T)} ‖Wkp.iteratedGradient 1 (U t)‖² dt = ∫_{(0, T)} ‖f(t) - κ • u'(t)‖² dt`. -/
theorem intervalNeumannHeat_setIntegral_iteratedGradient_sq_eq {a b T κ : ℝ} (hab : a < b)
    {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (hsol : IsIntervalNeumannHeatSol a b T κ u₀ f u u')
    {U : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hU : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Wkp.lowerOrder 1 (U t) = u t) :
    IntegrableOn (fun t ↦ ‖Wkp.iteratedGradient 1 (U t)‖ ^ 2) (Ioo 0 T) volume ∧
      ∫ t in Ioo 0 T, ‖Wkp.iteratedGradient 1 (U t)‖ ^ 2 =
        ∫ t in Ioo 0 T, ‖f t - κ • u' t‖ ^ 2 := by
  have hae_eq : (fun t ↦ ‖Wkp.iteratedGradient 1 (U t)‖ ^ 2) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ‖f t - κ • u' t‖ ^ 2 := by
    filter_upwards [intervalNeumannHeat_ae_existsUnique_wkpTwo hab hsol, hU] with t ht hUt
    obtain ⟨W, hW, _⟩ := ht
    have hUW : U t = W := Wkp.ext 2 (by
      rw [← Wkp.value_lowerOrder_one (U t), ← Wkp.value_lowerOrder_one W, hUt, hW.1])
    change ‖Wkp.iteratedGradient 1 (U t)‖ ^ 2 = ‖f t - κ • u' t‖ ^ 2; rw [hUW, hW.2.2.2.2]
  have hrhs_int : IntegrableOn (fun t ↦ ‖f t - κ • u' t‖ ^ 2) (Ioo 0 T) volume :=
    (hf.sub (hsol.2.2.1.const_smul κ)).norm.integrable_sq
  exact ⟨hrhs_int.congr hae_eq.symm, integral_congr_ae hae_eq⟩

/-- **Exact maximal parabolic $L^2(0, T; W^{2,2}(a, b))$ regularity identity** on `(a, b) × (0, T)`
(`a < b`, `T > 0`, `κ > 0`):
`∫_{(0, T)} ‖D²U(t)‖² dt + κ² ∫_{(0, T)} ‖u'(t)‖² dt + κ ‖∂_x u(T)‖² =
  κ ‖∂_x u₀‖² + ∫_{(0, T)} ‖f(t)‖² dt`. -/
theorem intervalNeumannHeat_maximal_regularity_identity {a b T κ : ℝ} (hab : a < b) (hT : 0 < T)
    (hκ : 0 < κ) {u₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {f : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} {u : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))} (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    (hsol : IsIntervalNeumannHeatSol a b T κ u₀ f u u')
    {U : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hU : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Wkp.lowerOrder 1 (U t) = u t) :
    (∫ t in Ioo 0 T, ‖Wkp.iteratedGradient 1 (U t)‖ ^ 2) +
        κ ^ 2 * (∫ t in Ioo 0 T, ‖u' t‖ ^ 2) + κ * ‖W1p.gradient (u T)‖ ^ 2 =
      κ * ‖W1p.gradient u₀‖ ^ 2 + ∫ t in Ioo 0 T, ‖f t‖ ^ 2 := by
  have := isFiniteMeasure_Ioo_local 0 T
  have hu' : MemLp u' 2 (volume.restrict (Ioo 0 T)) := hsol.2.2.1
  have hD2 := (intervalNeumannHeat_setIntegral_iteratedGradient_sq_eq hab hf hsol hU).2
  have hen := intervalNeumannHeat_h1_energy_identity hab hT hκ hf hsol ⟨hT.le, le_rfl⟩
  rw [intervalIntegral_eq_setIntegral_Ioo hT.le, intervalIntegral_eq_setIntegral_Ioo hT.le] at hen
  have hf_sq := hf.norm.integrable_sq; have hu'_sq := hu'.norm.integrable_sq
  have hfu'_int : Integrable (fun t ↦ ⟪f t, u' t⟫_ℝ) (volume.restrict (Ioo 0 T)) :=
    hf.integrable_inner hu'
  have hexpand : ∫ t in Ioo 0 T, ‖f t - κ • u' t‖ ^ 2 =
      (∫ t in Ioo 0 T, ‖f t‖ ^ 2) - 2 * κ * (∫ t in Ioo 0 T, ⟪f t, u' t⟫_ℝ) +
        κ ^ 2 * ∫ t in Ioo 0 T, ‖u' t‖ ^ 2 := by
    calc ∫ t in Ioo 0 T, ‖f t - κ • u' t‖ ^ 2
        = ∫ t in Ioo 0 T, ((‖f t‖ ^ 2 - 2 * κ * ⟪f t, u' t⟫_ℝ) + κ ^ 2 * ‖u' t‖ ^ 2) :=
          integral_congr_ae (.of_forall fun t ↦ by
            dsimp only
            rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
              sq_abs]
            ring)
      _ = (∫ t in Ioo 0 T, (‖f t‖ ^ 2 - 2 * κ * ⟪f t, u' t⟫_ℝ)) +
            ∫ t in Ioo 0 T, κ ^ 2 * ‖u' t‖ ^ 2 :=
          integral_add (hf_sq.sub (hfu'_int.const_mul (2 * κ))) (hu'_sq.const_mul (κ ^ 2))
      _ = (∫ t in Ioo 0 T, ‖f t‖ ^ 2) - 2 * κ * (∫ t in Ioo 0 T, ⟪f t, u' t⟫_ℝ) +
            κ ^ 2 * ∫ t in Ioo 0 T, ‖u' t‖ ^ 2 := by
          rw [integral_sub hf_sq (hfu'_int.const_mul (2 * κ)), integral_const_mul,
            integral_const_mul]
  rw [hD2, hexpand]; linear_combination 2 * κ * hen

end EllipticAndParabolicWkpTwo

/-! ### Part 5: Nontrivial positive and negative witnesses on `(0, π)` -/

section Witnesses

/-- **Nontrivial mode witness:** the first Neumann cosine lift `intervalCosineW1p Real.pi_pos 1`
on `(0, π)` is nonzero. -/
theorem intervalCosineW1p_zero_pi_one_ne_zero : intervalCosineW1p Real.pi_pos 1 ≠ 0 := by
  intro h0
  have hval : W1p.value (intervalCosineW1p Real.pi_pos 1) = 0 := by rw [h0, map_zero]
  rw [value_intervalCosineW1p] at hval
  have hnorm := (intervalCosineHilbertBasis Real.pi_pos).orthonormal.1 1
  rw [hval, norm_zero] at hnorm; norm_num at hnorm

/-- **Positive trajectory witness on `(0, π) × (0, 1)`:** the exponentially decaying cosine mode
`u(t) = e^{-t} intervalCosineW1p Real.pi_pos 1` with weak time derivative
`u'(t) = -e^{-t} intervalCosineHilbertBasis Real.pi_pos 1` solves `IsIntervalNeumannHeatSol`
on `(0, π) × (0, 1)` with diffusivity `κ = 1` and zero source. -/
theorem isIntervalNeumannHeatSol_cosine_decay_zero_pi :
    IsIntervalNeumannHeatSol 0 π 1 1 (intervalCosineW1p Real.pi_pos 1) 0
      (fun t ↦ Real.exp (-t) • intervalCosineW1p Real.pi_pos 1)
      (fun t ↦ -Real.exp (-t) • intervalCosineHilbertBasis Real.pi_pos 1) := by
  have := isFiniteMeasure_Ioo_local 0 1
  set e₁ := intervalCosineW1p Real.pi_pos 1; set b₁ := intervalCosineHilbertBasis Real.pi_pos 1
  have hu_cont : Continuous (fun t : ℝ ↦ Real.exp (-t) • e₁) := by fun_prop
  have hu'_cont : Continuous (fun t : ℝ ↦ -Real.exp (-t) • b₁) := by fun_prop
  refine ⟨hu_cont.continuousOn, by simp [e₁], ?_, fun t _ ↦ ?_, .of_forall fun t v ↦ ?_⟩
  · exact hu'_cont.continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  · have hftc_exp : ∫ s in (0 : ℝ)..t, -Real.exp (-s) = Real.exp (-t) - 1 := by
      have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s :=
        fun s _ ↦ by simpa using (hasDerivAt_neg s).exp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 0 t), neg_zero,
        Real.exp_zero]
    rw [map_smul, value_intervalCosineW1p, intervalIntegral.integral_smul_const, hftc_exp,
      sub_smul, one_smul, add_sub_cancel]
  · dsimp only
    rw [one_mul, real_inner_smul_left, map_smul, real_inner_smul_left,
      inner_gradient_intervalCosineW1p Real.pi_pos 1 v, intervalCosineEigenvalue_zero_pi_one,
      one_mul, value_intervalCosineW1p, Pi.zero_apply, inner_zero_left]
    ring

/-- **Negative witness (initial-datum mismatch) on `(0, π) × (0, 1)`:** the constant nonzero mode
curve `t ↦ intervalCosineW1p Real.pi_pos 1` does not solve `IsIntervalNeumannHeatSol`
for `u₀ = 0`. -/
theorem not_isIntervalNeumannHeatSol_zero_init_cosine_zero_pi :
    ¬ IsIntervalNeumannHeatSol 0 π 1 1 0 0 (fun _ ↦ intervalCosineW1p Real.pi_pos 1) 0 :=
  fun hsol ↦ intervalCosineW1p_zero_pi_one_ne_zero hsol.2.1

/-- **Negative witness (PDE dissipation mismatch) on `(0, π) × (0, 1)`:** the stationary
non-constant mode `t ↦ intervalCosineW1p Real.pi_pos 1` with zero time derivative does not solve
the unforced homogeneous Neumann heat equation on `(0, π) × (0, 1)`. -/
theorem not_isIntervalNeumannHeatSol_stationary_cosine_zero_pi :
    ¬ IsIntervalNeumannHeatSol 0 π 1 1 (intervalCosineW1p Real.pi_pos 1) 0
      (fun _ ↦ intervalCosineW1p Real.pi_pos 1) 0 := by
  intro hsol
  have huniq := (eqOn_and_ae_eq_of_isIntervalNeumannHeatSol (by norm_num : (0 : ℝ) ≤ 1) one_pos
    hsol isIntervalNeumannHeatSol_cosine_decay_zero_pi).1 (right_mem_Icc.mpr zero_le_one)
  dsimp only at huniq
  have hval := congrArg W1p.value huniq
  rw [map_smul, value_intervalCosineW1p] at hval
  have hnorm := congrArg norm hval
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    (intervalCosineHilbertBasis Real.pi_pos).orthonormal.1 1, mul_one] at hnorm
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end Witnesses
end TauCeti.PDE
end
