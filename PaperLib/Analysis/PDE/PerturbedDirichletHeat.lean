module

public import PaperLib.Analysis.PDE.DirichletInhomogeneousHeat

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Perturbed Dirichlet Heat Evolution: Weak Solutions and Forward Uniqueness

Variational weak solution predicates, algebraic closure, forward $L^2(\Omega)$ energy growth,
and uniqueness from initial data for homogeneous perturbed Dirichlet heat equations
`\partial_t u - \Delta u = P u` on an open subset `\Omega \subseteq E` of a finite-dimensional
real inner product space under standard Lean axioms.

## Main declarations

* `MeasureTheory.IsPerturbedDirichletHeatOn`, `MeasureTheory.IsPerturbedDirichletHeat`:
  variational weak solution predicates on `[0, T]` and `[0, ∞)`, with linearity and time-shift
  closure.
* `MeasureTheory.norm_sq_le_exp_mul_of_isPerturbedDirichletHeatOn`,
  `MeasureTheory.eqOn_of_isPerturbedDirichletHeatOn`,
  `MeasureTheory.eqOn_of_isPerturbedDirichletHeat`: forward `L²` exponential growth bound and
  uniqueness from initial data under a relative form bound.

## References

* Can Zhang, *Quantitative unique continuation for the heat equation with Coulomb potentials*,
  arXiv:1707.07744 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter InnerProductSpace Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Perturbed Dirichlet heat evolution predicate and algebraic closure -/

section PerturbedPredicate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Variational weak solution predicate for the homogeneous perturbed Dirichlet heat equation
`\partial_t u - \Delta u = P u` on `(0, T) × Ω`: `u` is a weak Dirichlet heat evolution with
forcing `t ↦ P (dirichletHeatLift Ω u t)`. -/
def IsPerturbedDirichletHeatOn (Ω : Opens E)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (T : ℝ) (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) : Prop :=
  IsWeakDirichletHeatEvolution Ω T (fun t ↦ P (dirichletHeatLift Ω u t)) u

/-- Definitional equality for `IsPerturbedDirichletHeatOn`. -/
theorem isPerturbedDirichletHeatOn_def (Ω : Opens E)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (T : ℝ) (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    IsPerturbedDirichletHeatOn Ω P T u =
      IsWeakDirichletHeatEvolution Ω T (fun t ↦ P (dirichletHeatLift Ω u t)) u := by
  rw [IsPerturbedDirichletHeatOn]

/-- Characterization of `IsPerturbedDirichletHeatOn`. -/
@[simp, grind =]
theorem isPerturbedDirichletHeatOn_iff (Ω : Opens E)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (T : ℝ) (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    IsPerturbedDirichletHeatOn Ω P T u ↔
      IsWeakDirichletHeatEvolution Ω T (fun t ↦ P (dirichletHeatLift Ω u t)) u := by
  rw [isPerturbedDirichletHeatOn_def]

private lemma isFiniteMeasure_restrict_Ioo_local (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegral_eq_Ioo {a b : ℝ} (hab : a ≤ b) (φ : ℝ → ℝ) :
    ∫ τ in a..b, φ τ = ∫ τ in Ioo a b, φ τ := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma continuousOn_Icc_memLp_Ioo {F : Type*} [NormedAddCommGroup F] (a b : ℝ)
    {g : ℝ → F} (hg : ContinuousOn g (Icc a b)) : MemLp g 2 (volume.restrict (Ioo a b)) :=
  hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private def w1p0GradientL (Ω : Opens E) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp E 2 (volume.restrict (Ω : Set E)) :=
  (TauCeti.W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).comp
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtypeL

private lemma w1p0GradientL_apply (Ω : Opens E) (w : TauCeti.W1p0 volume Ω 2) :
    w1p0GradientL Ω w = TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) := by
  simp [w1p0GradientL]

private lemma isWeakDirichletHeatEvolution_congr_forcing {Ω : Opens E} {T : ℝ}
    {f₁ f₂ u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h : IsWeakDirichletHeatEvolution Ω T f₁ u)
    (hf : f₁ =ᵐ[volume.restrict (Ioo 0 T)] f₂) :
    IsWeakDirichletHeatEvolution Ω T f₂ u := by
  rcases (isWeakDirichletHeatEvolution_iff Ω T f₁ u).1 h with
    ⟨hT, hcont, hf₁, uV, u', huV, hae, hu', hwd, hpde⟩
  refine (isWeakDirichletHeatEvolution_iff Ω T f₂ u).2
    ⟨hT, hcont, hf₁.ae_eq hf, uV, u', huV, hae, hu', hwd, ?_⟩
  filter_upwards [hpde, hf] with t ht htf v
  rw [← htf]; exact ht v

private lemma dirichletHeatLift_shift (Ω : Opens E)
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) (t₀ s : ℝ) :
    dirichletHeatLift Ω (fun τ ↦ u (t₀ + τ)) s = dirichletHeatLift Ω u (t₀ + s) := by
  simp only [dirichletHeatLift_def]

/-- The zero curve solves the perturbed Dirichlet heat equation on `(0, T)`. -/
theorem isPerturbedDirichletHeatOn_zero {Ω : Opens E}
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    {T : ℝ} (hT : 0 < T) :
    IsPerturbedDirichletHeatOn Ω P T 0 := by
  refine (isPerturbedDirichletHeatOn_iff Ω P T 0).2 ?_
  have h0 : (fun t ↦ P (dirichletHeatLift Ω (0 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) t)) =
      0 := by
    funext t; simp only [dirichletHeatLift_zero, map_zero, Pi.zero_apply]
  rw [h0]; exact isWeakDirichletHeatEvolution_zero (Ω := Ω) hT

/-- Sums of perturbed Dirichlet heat evolutions on `[0, T]` are again solutions. -/
theorem IsPerturbedDirichletHeatOn.add {Ω : Opens E}
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {T : ℝ} {u₁ u₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h₁ : IsPerturbedDirichletHeatOn Ω P T u₁)
    (h₂ : IsPerturbedDirichletHeatOn Ω P T u₂) :
    IsPerturbedDirichletHeatOn Ω P T (u₁ + u₂) := by
  have hw₁ := (isPerturbedDirichletHeatOn_iff Ω P T u₁).1 h₁
  have hw₂ := (isPerturbedDirichletHeatOn_iff Ω P T u₂).1 h₂
  refine (isPerturbedDirichletHeatOn_iff Ω P T (u₁ + u₂)).2
    (isWeakDirichletHeatEvolution_congr_forcing (hw₁.add hw₂) ?_)
  filter_upwards [hw₁.ae_dirichletHeatLift_eq.1, hw₂.ae_dirichletHeatLift_eq.1] with t ht₁ ht₂
  have hl : dirichletHeatLift Ω (u₁ + u₂) t =
      dirichletHeatLift Ω u₁ t + dirichletHeatLift Ω u₂ t :=
    dirichletHeatLift_eq_of_valueL_eq Ω (by simp [map_add, ht₁, ht₂])
  simp only [Pi.add_apply, hl, map_add]

/-- Scalar multiples of perturbed Dirichlet heat evolutions on `[0, T]` are again solutions. -/
theorem IsPerturbedDirichletHeatOn.smul {Ω : Opens E}
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {T : ℝ} (c : ℝ) {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h : IsPerturbedDirichletHeatOn Ω P T u) :
    IsPerturbedDirichletHeatOn Ω P T (c • u) := by
  have hw := (isPerturbedDirichletHeatOn_iff Ω P T u).1 h
  refine (isPerturbedDirichletHeatOn_iff Ω P T (c • u)).2
    (isWeakDirichletHeatEvolution_congr_forcing (hw.smul c) ?_)
  filter_upwards [hw.ae_dirichletHeatLift_eq.1] with t ht
  have hl : dirichletHeatLift Ω (c • u) t = c • dirichletHeatLift Ω u t :=
    dirichletHeatLift_eq_of_valueL_eq Ω (by simp [map_smul, ht])
  simp only [Pi.smul_apply, hl, map_smul]

/-- Differences of perturbed Dirichlet heat evolutions on `[0, T]` are again solutions. -/
theorem IsPerturbedDirichletHeatOn.sub {Ω : Opens E}
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {T : ℝ} {u₁ u₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h₁ : IsPerturbedDirichletHeatOn Ω P T u₁)
    (h₂ : IsPerturbedDirichletHeatOn Ω P T u₂) :
    IsPerturbedDirichletHeatOn Ω P T (u₁ - u₂) := by
  rw [sub_eq_add_neg]; simpa only [neg_one_smul] using h₁.add (h₂.smul (-1))

/-- Time translation of a perturbed Dirichlet heat evolution from `[t₀, T]` (`0 ≤ t₀ < T`) to
`[0, T - t₀]`. -/
theorem IsPerturbedDirichletHeatOn.shift_time {Ω : Opens E}
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {T t₀ : ℝ} {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h : IsPerturbedDirichletHeatOn Ω P T u) (ht₀0 : 0 ≤ t₀) (ht₀T : t₀ < T) :
    IsPerturbedDirichletHeatOn Ω P (T - t₀) (fun s ↦ u (t₀ + s)) := by
  have hw := ((isPerturbedDirichletHeatOn_iff Ω P T u).1 h).shift_time ht₀0 ht₀T
  refine (isPerturbedDirichletHeatOn_iff Ω P (T - t₀) _).2 ?_
  simpa only [dirichletHeatLift_shift] using hw

/-- Global variational weak solution predicate for `\partial_t u - \Delta u = P u` on
`[0, ∞) × Ω`. -/
def IsPerturbedDirichletHeat (Ω : Opens E)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) : Prop :=
  ∀ T : ℝ, 0 < T → IsPerturbedDirichletHeatOn Ω P T u

/-- Definitional equality for `IsPerturbedDirichletHeat`. -/
theorem isPerturbedDirichletHeat_def (Ω : Opens E)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    IsPerturbedDirichletHeat Ω P u = ∀ T : ℝ, 0 < T → IsPerturbedDirichletHeatOn Ω P T u := by
  rw [IsPerturbedDirichletHeat]

/-- Characterization of `IsPerturbedDirichletHeat`. -/
@[simp, grind =]
theorem isPerturbedDirichletHeat_iff (Ω : Opens E)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    IsPerturbedDirichletHeat Ω P u ↔ ∀ T : ℝ, 0 < T → IsPerturbedDirichletHeatOn Ω P T u := by
  rw [isPerturbedDirichletHeat_def]

/-- Restriction of a global perturbed Dirichlet heat evolution to a finite horizon `(0, T)`. -/
theorem IsPerturbedDirichletHeat.on {Ω : Opens E}
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu : IsPerturbedDirichletHeat Ω P u) {T : ℝ} (hT : 0 < T) :
    IsPerturbedDirichletHeatOn Ω P T u :=
  (isPerturbedDirichletHeat_iff Ω P u).1 hu T hT

/-- The zero curve is a global perturbed Dirichlet heat evolution. -/
theorem isPerturbedDirichletHeat_zero (Ω : Opens E)
    (P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    IsPerturbedDirichletHeat Ω P 0 :=
  (isPerturbedDirichletHeat_iff Ω P 0).2 fun _ hT ↦ isPerturbedDirichletHeatOn_zero P hT

/-- Sums of global perturbed Dirichlet heat evolutions are again global solutions. -/
theorem IsPerturbedDirichletHeat.add {Ω : Opens E}
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u₁ u₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h₁ : IsPerturbedDirichletHeat Ω P u₁) (h₂ : IsPerturbedDirichletHeat Ω P u₂) :
    IsPerturbedDirichletHeat Ω P (u₁ + u₂) :=
  (isPerturbedDirichletHeat_iff Ω P (u₁ + u₂)).2 fun _ hT ↦ (h₁.on hT).add (h₂.on hT)

/-- Scalar multiples of global perturbed Dirichlet heat evolutions are again global solutions. -/
theorem IsPerturbedDirichletHeat.smul {Ω : Opens E}
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (c : ℝ) {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h : IsPerturbedDirichletHeat Ω P u) :
    IsPerturbedDirichletHeat Ω P (c • u) :=
  (isPerturbedDirichletHeat_iff Ω P (c • u)).2 fun _ hT ↦ (h.on hT).smul c

/-- Differences of global perturbed Dirichlet heat evolutions are again global solutions. -/
theorem IsPerturbedDirichletHeat.sub {Ω : Opens E}
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u₁ u₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h₁ : IsPerturbedDirichletHeat Ω P u₁) (h₂ : IsPerturbedDirichletHeat Ω P u₂) :
    IsPerturbedDirichletHeat Ω P (u₁ - u₂) :=
  (isPerturbedDirichletHeat_iff Ω P (u₁ - u₂)).2 fun _ hT ↦ (h₁.on hT).sub (h₂.on hT)

/-- Time translation of a global perturbed Dirichlet heat evolution by any `t₀ ≥ 0`. -/
theorem IsPerturbedDirichletHeat.shift_time {Ω : Opens E}
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {t₀ : ℝ} {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h : IsPerturbedDirichletHeat Ω P u) (ht₀ : 0 ≤ t₀) :
    IsPerturbedDirichletHeat Ω P (fun s ↦ u (t₀ + s)) :=
  (isPerturbedDirichletHeat_iff Ω P _).2 fun T hT ↦ by
    have hsh := (h.on (show 0 < t₀ + T by linarith)).shift_time ht₀ (by linarith)
    simpa only [add_sub_cancel_left] using hsh

end PerturbedPredicate

/-! ### Forward `L²` energy growth and uniqueness from initial data -/

section EnergyAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Forward `L²` exponential growth bound** under a relative form upper bound
`|⟪P w, w⟫| ≤ θ ‖∇w‖² + C₀ ‖w‖²` with `θ ≤ 1` and `C₀ ≥ 0`. -/
theorem norm_sq_le_exp_mul_of_isPerturbedDirichletHeatOn {Ω : Opens E}
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {T : ℝ} {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hu : IsPerturbedDirichletHeatOn Ω P T u) {θ C₀ : ℝ} (hθ : θ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ‖u t‖ ^ 2 ≤ Real.exp (2 * C₀ * (t - s)) * ‖u s‖ ^ 2 := by
  have := isFiniteMeasure_restrict_Ioo_local 0 T
  have hw := (isPerturbedDirichletHeatOn_iff Ω P T u).1 hu
  rcases (isWeakDirichletHeatEvolution_iff Ω T _ u).1 hw with ⟨hT, hcont, hf, _⟩
  have hlift := hw.ae_dirichletHeatLift_eq
  have hgrad_mem := (w1p0GradientL Ω).comp_memLp' hlift.2
  have hgrad_int : IntegrableOn (fun σ ↦ ‖TauCeti.W1p.gradient
      (dirichletHeatLift Ω u σ : TauCeti.W1p volume Ω 2)‖ ^ 2) (Ioo 0 T) volume := by
    change Integrable _ _
    simpa only [Function.comp_def, w1p0GradientL_apply] using
      (memLp_two_iff_integrable_sq_norm hgrad_mem.aestronglyMeasurable).mp hgrad_mem
  have hu_mem : MemLp u 2 (volume.restrict (Ioo 0 T)) := continuousOn_Icc_memLp_Ioo 0 T hcont
  have hP_int : IntegrableOn (fun σ ↦ ⟪P (dirichletHeatLift Ω u σ), u σ⟫_ℝ) (Ioo 0 T) volume :=
    hf.integrable_inner hu_mem
  have hC_int : IntegrableOn (fun σ ↦ C₀ * ‖u σ‖ ^ 2) (Ioo 0 T) volume :=
    ((memLp_two_iff_integrable_sq_norm hu_mem.aestronglyMeasurable).mp hu_mem).const_mul C₀
  have hgron : ∀ τ ∈ Icc s t, ‖u τ‖ ^ 2 ≤ ‖u s‖ ^ 2 + (2 * C₀) * ∫ σ in s..τ, ‖u σ‖ ^ 2 := by
    intro τ hτ
    have hen := hw.norm_sq_eq ⟨hs0, hst.trans htT⟩ ⟨hs0.trans hτ.1, hτ.2.trans htT⟩ hτ.1
    have hsub : Ioo s τ ⊆ Ioo 0 T := Ioo_subset_Ioo hs0 (hτ.2.trans htT)
    have hmono : ∫ σ in Ioo s τ,
        (⟪P (dirichletHeatLift Ω u σ), u σ⟫_ℝ - ‖TauCeti.W1p.gradient
          (dirichletHeatLift Ω u σ : TauCeti.W1p volume Ω 2)‖ ^ 2) ≤
        ∫ σ in Ioo s τ, C₀ * ‖u σ‖ ^ 2 := by
      refine integral_mono_ae ((hP_int.mono_set hsub).sub (hgrad_int.mono_set hsub))
        (hC_int.mono_set hsub) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hlift.1] with σ hσ
      rw [← hσ]
      have hb := (le_abs_self _).trans (hbound (dirichletHeatLift Ω u σ))
      have hnonneg : (θ - 1) * ‖TauCeti.W1p.gradient
          (dirichletHeatLift Ω u σ : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hθ) (sq_nonneg _)
      linarith
    rw [integral_sub (hP_int.mono_set hsub) (hgrad_int.mono_set hsub),
      ← intervalIntegral_eq_Ioo hτ.1, ← intervalIntegral_eq_Ioo hτ.1,
      ← intervalIntegral_eq_Ioo hτ.1, intervalIntegral.integral_const_mul] at hmono
    linarith
  have hφ : ContinuousOn (fun τ ↦ ‖u τ‖ ^ 2) (Icc s t) :=
    (hcont.mono (Icc_subset_Icc hs0 htT)).norm.pow 2
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral hφ.integrableOn_Icc (by positivity)
    ((ae_restrict_mem measurableSet_Icc).mono hgron) ⟨hst, le_rfl⟩ (hgron t ⟨hst, le_rfl⟩)
  linarith [mul_comm (‖u s‖ ^ 2) (Real.exp (2 * C₀ * (t - s)))]

/-- **Uniqueness on `[0, T]`:** two perturbed Dirichlet heat evolutions with the same initial
datum agree everywhere on `[0, T]`. -/
theorem eqOn_of_isPerturbedDirichletHeatOn {Ω : Opens E}
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {T : ℝ} {u₁ u₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h₁ : IsPerturbedDirichletHeatOn Ω P T u₁) (h₂ : IsPerturbedDirichletHeatOn Ω P T u₂)
    {θ C₀ : ℝ} (hθ : θ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2)
    (h₀ : u₁ 0 = u₂ 0) :
    EqOn u₁ u₂ (Icc 0 T) := fun t ht ↦ by
  have hle := norm_sq_le_exp_mul_of_isPerturbedDirichletHeatOn (h₁.sub h₂) hθ hC₀ hbound
    le_rfl ht.1 ht.2
  rw [Pi.sub_apply, Pi.sub_apply, h₀, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
  have hzero : ‖u₁ t - u₂ t‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  simpa only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] using hzero

/-- **Global uniqueness:** two global perturbed Dirichlet heat evolutions with the same initial
datum agree for all `t ≥ 0`. -/
theorem eqOn_of_isPerturbedDirichletHeat {Ω : Opens E}
    {P : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u₁ u₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (h₁ : IsPerturbedDirichletHeat Ω P u₁) (h₂ : IsPerturbedDirichletHeat Ω P u₂)
    {θ C₀ : ℝ} (hθ : θ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hbound : ∀ w : TauCeti.W1p0 volume Ω 2,
      |⟪P w, TauCeti.W1p0.valueL w⟫_ℝ| ≤
        θ * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 +
          C₀ * ‖TauCeti.W1p0.valueL w‖ ^ 2)
    (h₀ : u₁ 0 = u₂ 0) :
    ∀ t : ℝ, 0 ≤ t → u₁ t = u₂ t := fun t ht ↦
  eqOn_of_isPerturbedDirichletHeatOn (h₁.on (show 0 < max t 1 by positivity))
    (h₂.on (show 0 < max t 1 by positivity)) hθ hC₀ hbound h₀ ⟨ht, le_max_left t 1⟩

end EnergyAndUniqueness

end MeasureTheory

end
