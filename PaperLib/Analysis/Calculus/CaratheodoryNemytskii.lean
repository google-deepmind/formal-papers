/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.CaratheodorySpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Coupled Carathéodory Nemytskii Superposition Operators and Fréchet Calculus

This module develops the Fréchet differential calculus of coupled Carathéodory superposition
(Nemytskii) operators `(x, g) ↦ (t ↦ f t (x t) (g.rep t (x t)))` acting from
`Lp E ⊤ μ × CaratheodoryCk μ E F k` into `Lp G ⊤ μ` over an arbitrary measure space `(Ω, μ)` and
arbitrary real normed spaces `E`, `F`, `G` without finite-dimensionality or separability
hypotheses.

Given a kernel `f : Ω → E → F → G` satisfying `MeasureTheory.IsCaratheodoryC1LocLip μ f`, we prove:
1. **Kernel algebra and bounded-ball bounds**: null-set invariance, vector-space closure,
   post-composition with continuous linear maps, and uniform `μ`-a.e. partial-derivative and
   mean-value Lipschitz/growth bounds on `Metric.closedBall 0 R`.
2. **Coupled superposition (`caratheodoryNemytskiiLp`)**: membership in `Lp G ⊤ μ` for all `k : ℕ`
   and compatibility with `CaratheodoryCk.castLE`.
3. **Candidate derivative (`caratheodoryNemytskiiFDeriv`) and pointwise calculus (`1 ≤ k`)**:
   difference-quotient Carathéodory measurability and `HasFDerivAt` whenever `fderiv ℝ (g.rep t)`
   is `μ`-uniformly Lipschitz on bounded balls.
4. **Global `C^1` smoothness and locally Lipschitz derivative (`2 ≤ k`)**: unconditional
   `HasFDerivAt`, `LipschitzOnWith` continuity of `caratheodoryNemytskiiFDeriv` on bounded balls
   (hence `LocallyLipschitz`), and `ContDiff ℝ 1` regularity.
5. **Concrete examples and counterexamples**: concrete bilinear kernel `(t, x, y) ↦ x * y` on
   `volume.restrict (Ioo 0 1)` with nonzero derivative evaluation, plus non-smooth `(|x|)` and
   origin-unbounded `(t⁻¹)` counterexamples.

## Main declarations

* `MeasureTheory.IsCaratheodoryC1LocLip`, `MeasureTheory.isCaratheodoryC1LocLip_def`,
  `MeasureTheory.isCaratheodoryC1LocLip_iff`: locally Lipschitz `C^1`-Carathéodory kernel predicate,
  algebraic closure, and bounded-ball derivative/Lipschitz bounds.
* `MeasureTheory.memLp_caratheodoryNemytskii`, `MeasureTheory.caratheodoryNemytskiiLp`,
  `MeasureTheory.coeFn_caratheodoryNemytskiiLp`, `MeasureTheory.caratheodoryNemytskiiLp_castLE`:
  coupled Nemytskii operator into `Lp G ⊤ μ`.
* `MeasureTheory.memLp_caratheodoryNemytskiiFDeriv`, `MeasureTheory.caratheodoryNemytskiiFDeriv`,
  `MeasureTheory.coeFn_caratheodoryNemytskiiFDeriv`,
  `MeasureTheory.hasFDerivAt_caratheodoryNemytskiiLp_of_locLip`: candidate bounded linear Fréchet
  derivative and pointwise differentiability for `1 ≤ k`.
* `MeasureTheory.hasFDerivAt_caratheodoryNemytskiiLp`,
  `MeasureTheory.exists_lipschitzOnWith_caratheodoryNemytskiiFDeriv`,
  `MeasureTheory.locallyLipschitz_caratheodoryNemytskiiFDeriv`,
  `MeasureTheory.contDiff_one_caratheodoryNemytskiiLp`,
  `MeasureTheory.fderiv_caratheodoryNemytskiiLp`: global `C^1` calculus for `2 ≤ k`.
* `MeasureTheory.mulKernelWitness`, `MeasureTheory.absKernelWitness`,
  `MeasureTheory.invTimeKernelWitness`: concrete bilinear example and sharpness counterexamples.

## References

* Jonathan R. Cangelosi, Matthias Heinkenschloss, *Sensitivity of ODE Solutions and Quantities
  of Interest with Respect to Component Functions in the Dynamics*, arXiv:2411.09655 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology ContDiff ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Locally Lipschitz `C^1`-Carathéodory kernels and bounded-ball estimates -/

section NormHelpers

private lemma norm_add3_le {G : Type*} [SeminormedAddCommGroup G] (a b c : G) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)

private lemma norm_add4_le {G : Type*} [SeminormedAddCommGroup G] (a b c d : G) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_add_le (a + b + c) d).trans (add_le_add (norm_add3_le a b c) le_rfl)

private lemma ae_norm_lp_top_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} (x : Lp E ⊤ μ) : ∀ᵐ t ∂μ, ‖x t‖ ≤ ‖x‖ := by
  have hle := ae_le_eLpNormEssSup (f := x) (μ := μ)
  have hnorm : ‖x‖ = (eLpNorm x ⊤ μ).toReal := Lp.norm_def x
  have htop : eLpNorm x ⊤ μ ≠ ⊤ := Lp.eLpNorm_ne_top x
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable x)] at hnorm htop
  filter_upwards [hle] with _ ht
  rw [hnorm]; simpa only [toReal_eNorm] using ENNReal.toReal_mono htop ht

end NormHelpers

section KernelPredicate

variable {Ω E F G G' : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- A parameter-dependent two-variable kernel `f : Ω → E → F → G` satisfies
`IsCaratheodoryC1LocLip μ f` if `t ↦ f t 0 0` belongs to `Lp G ⊤ μ`, `(x, y) ↦ f t x y` is `C^1`
for `μ`-almost every `t`, `t ↦ f t x y` is `μ`-almost everywhere strongly measurable at each
`(x, y)`, both partial Fréchet derivatives at `(0, 0)` are `μ`-essentially bounded, and both
partial Fréchet derivatives are `μ`-uniformly Lipschitz on every closed ball around `(0, 0)`. -/
@[expose]
def IsCaratheodoryC1LocLip (μ : Measure Ω) (f : Ω → E → F → G) : Prop :=
  MemLp (fun t ↦ f t 0 0) ⊤ μ ∧
    (∀ᵐ t ∂μ, ContDiff ℝ 1 (Function.uncurry (f t))) ∧
    (∀ (x : E) (y : F), AEStronglyMeasurable (fun t ↦ f t x y) μ) ∧
    (∃ K : ℝ, ∀ᵐ t ∂μ,
      ‖fderiv ℝ (fun x ↦ f t x 0) 0‖ ≤ K ∧ ‖fderiv ℝ (fun y ↦ f t 0 y) 0‖ ≤ K) ∧
    (∀ R > 0, ∃ L : ℝ, ∀ᵐ t ∂μ,
      ∀ x₁ ∈ Metric.closedBall (0 : E) R, ∀ x₂ ∈ Metric.closedBall (0 : E) R,
      ∀ y₁ ∈ Metric.closedBall (0 : F) R, ∀ y₂ ∈ Metric.closedBall (0 : F) R,
        ‖fderiv ℝ (fun x ↦ f t x y₁) x₁ - fderiv ℝ (fun x ↦ f t x y₂) x₂‖ +
          ‖fderiv ℝ (fun y ↦ f t x₁ y) y₁ - fderiv ℝ (fun y ↦ f t x₂ y) y₂‖ ≤
          L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))

theorem isCaratheodoryC1LocLip_def (μ : Measure Ω) (f : Ω → E → F → G) :
    IsCaratheodoryC1LocLip μ f ↔
      MemLp (fun t ↦ f t 0 0) ⊤ μ ∧ (∀ᵐ t ∂μ, ContDiff ℝ 1 (Function.uncurry (f t))) ∧
        (∀ (x : E) (y : F), AEStronglyMeasurable (fun t ↦ f t x y) μ) ∧
        (∃ K : ℝ, ∀ᵐ t ∂μ,
          ‖fderiv ℝ (fun x ↦ f t x 0) 0‖ ≤ K ∧ ‖fderiv ℝ (fun y ↦ f t 0 y) 0‖ ≤ K) ∧
        (∀ R > 0, ∃ L : ℝ, ∀ᵐ t ∂μ,
          ∀ x₁ ∈ Metric.closedBall (0 : E) R, ∀ x₂ ∈ Metric.closedBall (0 : E) R,
          ∀ y₁ ∈ Metric.closedBall (0 : F) R, ∀ y₂ ∈ Metric.closedBall (0 : F) R,
            ‖fderiv ℝ (fun x ↦ f t x y₁) x₁ - fderiv ℝ (fun x ↦ f t x y₂) x₂‖ +
              ‖fderiv ℝ (fun y ↦ f t x₁ y) y₁ - fderiv ℝ (fun y ↦ f t x₂ y) y₂‖ ≤
              L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) := Iff.rfl

theorem isCaratheodoryC1LocLip_iff {μ : Measure Ω} {f : Ω → E → F → G} :
    IsCaratheodoryC1LocLip μ f ↔
      MemLp (fun t ↦ f t 0 0) ⊤ μ ∧ (∀ᵐ t ∂μ, ContDiff ℝ 1 (Function.uncurry (f t))) ∧
        (∀ (x : E) (y : F), AEStronglyMeasurable (fun t ↦ f t x y) μ) ∧
        (∃ K : ℝ, ∀ᵐ t ∂μ,
          ‖fderiv ℝ (fun x ↦ f t x 0) 0‖ ≤ K ∧ ‖fderiv ℝ (fun y ↦ f t 0 y) 0‖ ≤ K) ∧
        (∀ R > 0, ∃ L : ℝ, ∀ᵐ t ∂μ,
          ∀ x₁ ∈ Metric.closedBall (0 : E) R, ∀ x₂ ∈ Metric.closedBall (0 : E) R,
          ∀ y₁ ∈ Metric.closedBall (0 : F) R, ∀ y₂ ∈ Metric.closedBall (0 : F) R,
            ‖fderiv ℝ (fun x ↦ f t x y₁) x₁ - fderiv ℝ (fun x ↦ f t x y₂) x₂‖ +
              ‖fderiv ℝ (fun y ↦ f t x₁ y) y₁ - fderiv ℝ (fun y ↦ f t x₂ y) y₂‖ ≤
              L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) := Iff.rfl

theorem IsCaratheodoryC1LocLip.memLp_zero_zero {μ : Measure Ω} {f : Ω → E → F → G}
    (hf : IsCaratheodoryC1LocLip μ f) : MemLp (fun t ↦ f t 0 0) ⊤ μ := hf.1

theorem IsCaratheodoryC1LocLip.ae_contDiff {μ : Measure Ω} {f : Ω → E → F → G}
    (hf : IsCaratheodoryC1LocLip μ f) : ∀ᵐ t ∂μ, ContDiff ℝ 1 (Function.uncurry (f t)) := hf.2.1

theorem IsCaratheodoryC1LocLip.aestronglyMeasurable {μ : Measure Ω} {f : Ω → E → F → G}
    (hf : IsCaratheodoryC1LocLip μ f) (x : E) (y : F) :
    AEStronglyMeasurable (fun t ↦ f t x y) μ := hf.2.2.1 x y

theorem IsCaratheodoryC1LocLip.exists_ae_norm_fderiv_zero_le {μ : Measure Ω} {f : Ω → E → F → G}
    (hf : IsCaratheodoryC1LocLip μ f) :
    ∃ K : ℝ, ∀ᵐ t ∂μ,
      ‖fderiv ℝ (fun x ↦ f t x 0) 0‖ ≤ K ∧ ‖fderiv ℝ (fun y ↦ f t 0 y) 0‖ ≤ K := hf.2.2.2.1

theorem IsCaratheodoryC1LocLip.exists_ae_fderiv_lipschitz_closedBall {μ : Measure Ω}
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f) {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, ∀ᵐ t ∂μ,
      ∀ x₁ ∈ Metric.closedBall (0 : E) R, ∀ x₂ ∈ Metric.closedBall (0 : E) R,
      ∀ y₁ ∈ Metric.closedBall (0 : F) R, ∀ y₂ ∈ Metric.closedBall (0 : F) R,
        ‖fderiv ℝ (fun x ↦ f t x y₁) x₁ - fderiv ℝ (fun x ↦ f t x y₂) x₂‖ +
          ‖fderiv ℝ (fun y ↦ f t x₁ y) y₁ - fderiv ℝ (fun y ↦ f t x₂ y) y₂‖ ≤
          L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := hf.2.2.2.2 R hR

private lemma hasFDerivAt_fst_of_contDiff {h : E → F → G}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (x : E) (y : F) :
    HasFDerivAt (fun u ↦ h u y)
      ((fderiv ℝ (Function.uncurry h) (x, y)).comp (ContinuousLinearMap.inl ℝ E F)) x := by
  have hin : HasFDerivAt (fun u ↦ (u, y)) (ContinuousLinearMap.inl ℝ E F) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) y x)).congr_fderiv
      (by ext v : 1; simp)
  exact ((contDiff_one_iff_fderiv.mp hh).1 (x, y)).hasFDerivAt.comp x hin

private lemma hasFDerivAt_snd_of_contDiff {h : E → F → G}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (x : E) (y : F) :
    HasFDerivAt (fun v ↦ h x v)
      ((fderiv ℝ (Function.uncurry h) (x, y)).comp (ContinuousLinearMap.inr ℝ E F)) y :=
  (((contDiff_one_iff_fderiv.mp hh).1 (x, y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))).congr_fderiv
    (by ext; simp)

private lemma differentiable_fst_of_contDiff {h : E → F → G}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (y : F) : Differentiable ℝ (fun u ↦ h u y) :=
  fun x ↦ (hasFDerivAt_fst_of_contDiff hh x y).differentiableAt

private lemma differentiable_snd_of_contDiff {h : E → F → G}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (x : E) : Differentiable ℝ (fun v ↦ h x v) :=
  fun y ↦ (hasFDerivAt_snd_of_contDiff hh x y).differentiableAt

private lemma hasFDerivAt_comp_of_contDiff {h : E → F → G}
    (hh : ContDiff ℝ 1 (Function.uncurry h)) {φ : E → F} {x : E}
    (hφ : DifferentiableAt ℝ φ x) :
    HasFDerivAt (fun u ↦ h u (φ u))
      (fderiv ℝ (fun u ↦ h u (φ x)) x +
        (fderiv ℝ (fun v ↦ h x v) (φ x)).comp (fderiv ℝ φ x)) x := by
  have hd := ((contDiff_one_iff_fderiv.mp hh).1 (x, φ x)).hasFDerivAt
  refine (hd.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hφ.hasFDerivAt)).congr_fderiv ?_
  ext w
  rw [(hasFDerivAt_fst_of_contDiff hh x (φ x)).fderiv,
    (hasFDerivAt_snd_of_contDiff hh x (φ x)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  rw [show (w, fderiv ℝ φ x w) = (w, (0 : F)) + ((0 : E), fderiv ℝ φ x w) by simp, map_add]

/-- Null-set invariance of `IsCaratheodoryC1LocLip`. -/
theorem IsCaratheodoryC1LocLip.congr_ae {μ : Measure Ω} {f₁ f₂ : Ω → E → F → G}
    (hf₁ : IsCaratheodoryC1LocLip μ f₁) (h : ∀ᵐ t ∂μ, ∀ (x : E) (y : F), f₁ t x y = f₂ t x y) :
    IsCaratheodoryC1LocLip μ f₂ := by
  have hfn : ∀ᵐ t ∂μ, f₁ t = f₂ t := h.mono fun _ ht ↦ funext fun x ↦ funext (ht x)
  have h00 : (fun t ↦ f₁ t 0 0) =ᵐ[μ] fun t ↦ f₂ t 0 0 := h.mono fun _ ht ↦ ht 0 0
  obtain ⟨K, hK⟩ := hf₁.exists_ae_norm_fderiv_zero_le
  refine ⟨(memLp_congr_ae h00).mp hf₁.memLp_zero_zero,
    (hf₁.ae_contDiff.and hfn).mono fun _ ⟨hc, ht⟩ ↦ ht ▸ hc,
    fun x y ↦ (hf₁.aestronglyMeasurable x y).congr (h.mono fun _ ht ↦ ht x y),
    ⟨K, (hK.and hfn).mono fun _ ⟨hk, ht⟩ ↦ ht ▸ hk⟩, fun R hR ↦ ?_⟩
  obtain ⟨L, hL⟩ := hf₁.exists_ae_fderiv_lipschitz_closedBall hR
  exact ⟨L, (hL.and hfn).mono fun _ ⟨hl, ht⟩ ↦ ht ▸ hl⟩

/-- The zero kernel satisfies `IsCaratheodoryC1LocLip`. -/
theorem isCaratheodoryC1LocLip_zero (μ : Measure Ω) :
    IsCaratheodoryC1LocLip μ (0 : Ω → E → F → G) :=
  ⟨MemLp.zero, ae_of_all μ fun _ ↦ contDiff_const, fun _ _ ↦ aestronglyMeasurable_const,
    ⟨0, ae_of_all μ fun _ ↦ by simp [fderiv_const_apply]⟩,
    fun _ _ ↦ ⟨0, ae_of_all μ fun _ _ _ _ _ _ _ _ _ ↦ by simp [fderiv_const_apply]⟩⟩

/-- Any spatially constant kernel `(t, _x, _y) ↦ δ t` with `δ : Lp G ⊤ μ` satisfies
`IsCaratheodoryC1LocLip`. -/
theorem isCaratheodoryC1LocLip_constXY {μ : Measure Ω} (δ : Lp G ⊤ μ) :
    IsCaratheodoryC1LocLip μ (fun t (_ : E) (_ : F) ↦ δ t) :=
  ⟨Lp.memLp δ, ae_of_all μ fun _ ↦ contDiff_const, fun _ _ ↦ Lp.aestronglyMeasurable δ,
    ⟨0, ae_of_all μ fun _ ↦ by simp [fderiv_const_apply]⟩,
    fun _ _ ↦ ⟨0, ae_of_all μ fun _ _ _ _ _ _ _ _ _ ↦ by simp [fderiv_const_apply]⟩⟩

/-- Any constant kernel `(_t, _x, _y) ↦ c` satisfies `IsCaratheodoryC1LocLip`. -/
theorem isCaratheodoryC1LocLip_const (μ : Measure Ω) (c : G) :
    IsCaratheodoryC1LocLip μ (fun (_ : Ω) (_ : E) (_ : F) ↦ c) :=
  ⟨memLp_top_const c, ae_of_all μ fun _ ↦ contDiff_const, fun _ _ ↦ aestronglyMeasurable_const,
    ⟨0, ae_of_all μ fun _ ↦ by simp [fderiv_const_apply]⟩,
    fun _ _ ↦ ⟨0, ae_of_all μ fun _ _ _ _ _ _ _ _ _ ↦ by simp [fderiv_const_apply]⟩⟩

/-- Closure of `IsCaratheodoryC1LocLip` under addition. -/
theorem IsCaratheodoryC1LocLip.add {μ : Measure Ω} {f₁ f₂ : Ω → E → F → G}
    (hf₁ : IsCaratheodoryC1LocLip μ f₁) (hf₂ : IsCaratheodoryC1LocLip μ f₂) :
    IsCaratheodoryC1LocLip μ (f₁ + f₂) := by
  obtain ⟨K₁, hK₁⟩ := hf₁.exists_ae_norm_fderiv_zero_le
  obtain ⟨K₂, hK₂⟩ := hf₂.exists_ae_norm_fderiv_zero_le
  refine ⟨hf₁.memLp_zero_zero.add hf₂.memLp_zero_zero,
    (hf₁.ae_contDiff.and hf₂.ae_contDiff).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.add h₂,
    fun x y ↦ (hf₁.aestronglyMeasurable x y).add (hf₂.aestronglyMeasurable x y),
    ⟨K₁ + K₂, ?_⟩, fun R hR ↦ ?_⟩
  · filter_upwards [hf₁.ae_contDiff, hf₂.ae_contDiff, hK₁, hK₂] with t hc₁ hc₂ hk₁ hk₂
    have hfx : fderiv ℝ (fun u ↦ (f₁ + f₂) t u 0) 0 =
        fderiv ℝ (fun u ↦ f₁ t u 0) 0 + fderiv ℝ (fun u ↦ f₂ t u 0) 0 :=
      fderiv_add (differentiable_fst_of_contDiff hc₁ 0 0) (differentiable_fst_of_contDiff hc₂ 0 0)
    have hfy : fderiv ℝ (fun v ↦ (f₁ + f₂) t 0 v) 0 =
        fderiv ℝ (fun v ↦ f₁ t 0 v) 0 + fderiv ℝ (fun v ↦ f₂ t 0 v) 0 :=
      fderiv_add (differentiable_snd_of_contDiff hc₁ 0 0) (differentiable_snd_of_contDiff hc₂ 0 0)
    exact ⟨by rw [hfx]; exact (norm_add_le _ _).trans (add_le_add hk₁.1 hk₂.1),
      by rw [hfy]; exact (norm_add_le _ _).trans (add_le_add hk₁.2 hk₂.2)⟩
  · obtain ⟨L₁, hL₁⟩ := hf₁.exists_ae_fderiv_lipschitz_closedBall hR
    obtain ⟨L₂, hL₂⟩ := hf₂.exists_ae_fderiv_lipschitz_closedBall hR
    refine ⟨L₁ + L₂, ?_⟩
    filter_upwards [hf₁.ae_contDiff, hf₂.ae_contDiff, hL₁, hL₂] with
      t hc₁ hc₂ hl₁ hl₂ x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
    have hfx : ∀ x y, fderiv ℝ (fun u ↦ (f₁ + f₂) t u y) x =
        fderiv ℝ (fun u ↦ f₁ t u y) x + fderiv ℝ (fun u ↦ f₂ t u y) x := fun x y ↦
      fderiv_add (differentiable_fst_of_contDiff hc₁ y x) (differentiable_fst_of_contDiff hc₂ y x)
    have hfy : ∀ x y, fderiv ℝ (fun v ↦ (f₁ + f₂) t x v) y =
        fderiv ℝ (fun v ↦ f₁ t x v) y + fderiv ℝ (fun v ↦ f₂ t x v) y := fun x y ↦
      fderiv_add (differentiable_snd_of_contDiff hc₁ x y) (differentiable_snd_of_contDiff hc₂ x y)
    rw [hfx x₁ y₁, hfx x₂ y₂, hfy x₁ y₁, hfy x₂ y₂, add_sub_add_comm, add_sub_add_comm]
    linarith [norm_add_le (fderiv ℝ (fun x ↦ f₁ t x y₁) x₁ - fderiv ℝ (fun x ↦ f₁ t x y₂) x₂)
        (fderiv ℝ (fun x ↦ f₂ t x y₁) x₁ - fderiv ℝ (fun x ↦ f₂ t x y₂) x₂),
      norm_add_le (fderiv ℝ (fun y ↦ f₁ t x₁ y) y₁ - fderiv ℝ (fun y ↦ f₁ t x₂ y) y₂)
        (fderiv ℝ (fun y ↦ f₂ t x₁ y) y₁ - fderiv ℝ (fun y ↦ f₂ t x₂ y) y₂),
      hl₁ x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂, hl₂ x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂]

/-- Closure of `IsCaratheodoryC1LocLip` under post-composition with `T : G →L[ℝ] G'`. -/
theorem IsCaratheodoryC1LocLip.comp_continuousLinearMap {μ : Measure Ω}
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f) (T : G →L[ℝ] G') :
    IsCaratheodoryC1LocLip μ (fun t x y ↦ T (f t x y)) := by
  obtain ⟨K, hK⟩ := hf.exists_ae_norm_fderiv_zero_le
  refine ⟨MemLp.of_le_mul hf.memLp_zero_zero
      (T.continuous.comp_aestronglyMeasurable hf.memLp_zero_zero.aestronglyMeasurable)
      (ae_of_all μ fun t ↦ T.le_opNorm (f t 0 0)),
    hf.ae_contDiff.mono fun _ hc ↦ T.contDiff.comp hc,
    fun x y ↦ T.continuous.comp_aestronglyMeasurable (hf.aestronglyMeasurable x y),
    ⟨‖T‖ * max K 0, ?_⟩, fun R hR ↦ ?_⟩
  · filter_upwards [hf.ae_contDiff, hK] with t hc hk
    have hfx : fderiv ℝ (fun u ↦ T (f t u 0)) 0 = T.comp (fderiv ℝ (fun u ↦ f t u 0) 0) :=
      (T.hasFDerivAt.comp 0 (differentiable_fst_of_contDiff hc 0 0).hasFDerivAt).fderiv
    have hfy : fderiv ℝ (fun v ↦ T (f t 0 v)) 0 = T.comp (fderiv ℝ (fun v ↦ f t 0 v) 0) :=
      (T.hasFDerivAt.comp 0 (differentiable_snd_of_contDiff hc 0 0).hasFDerivAt).fderiv
    rw [hfx, hfy]
    exact ⟨(T.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
        (hk.1.trans (le_max_left K 0)) (norm_nonneg T)),
      (T.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
        (hk.2.trans (le_max_left K 0)) (norm_nonneg T))⟩
  · obtain ⟨L, hL⟩ := hf.exists_ae_fderiv_lipschitz_closedBall hR
    refine ⟨‖T‖ * max L 0, ?_⟩
    filter_upwards [hf.ae_contDiff, hL] with t hc hl x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
    have hfx : ∀ x y, fderiv ℝ (fun u ↦ T (f t u y)) x = T.comp (fderiv ℝ (fun u ↦ f t u y) x) :=
      fun x y ↦ (T.hasFDerivAt.comp x (differentiable_fst_of_contDiff hc y x).hasFDerivAt).fderiv
    have hfy : ∀ x y, fderiv ℝ (fun v ↦ T (f t x v)) y = T.comp (fderiv ℝ (fun v ↦ f t x v) y) :=
      fun x y ↦ (T.hasFDerivAt.comp y (differentiable_snd_of_contDiff hc x y).hasFDerivAt).fderiv
    rw [hfx x₁ y₁, hfx x₂ y₂, hfy x₁ y₁, hfy x₂ y₂, ← T.comp_sub, ← T.comp_sub]
    have hb₁ := T.opNorm_comp_le (fderiv ℝ (fun u ↦ f t u y₁) x₁ - fderiv ℝ (fun u ↦ f t u y₂) x₂)
    have hb₂ := T.opNorm_comp_le (fderiv ℝ (fun v ↦ f t x₁ v) y₁ - fderiv ℝ (fun v ↦ f t x₂ v) y₂)
    calc
      _ ≤ ‖T‖ * (‖fderiv ℝ (fun u ↦ f t u y₁) x₁ - fderiv ℝ (fun u ↦ f t u y₂) x₂‖ +
            ‖fderiv ℝ (fun v ↦ f t x₁ v) y₁ - fderiv ℝ (fun v ↦ f t x₂ v) y₂‖) := by linarith
      _ ≤ ‖T‖ * (max L 0 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) :=
        mul_le_mul_of_nonneg_left ((hl x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂).trans
          (mul_le_mul_of_nonneg_right (le_max_left L 0) (by positivity))) (norm_nonneg T)
      _ = ‖T‖ * max L 0 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by ring

/-- Closure of `IsCaratheodoryC1LocLip` under real scalar multiplication. -/
theorem IsCaratheodoryC1LocLip.smul {μ : Measure Ω} (c : ℝ) {f : Ω → E → F → G}
    (hf : IsCaratheodoryC1LocLip μ f) : IsCaratheodoryC1LocLip μ (c • f) :=
  hf.comp_continuousLinearMap (c • ContinuousLinearMap.id ℝ G)

/-- Closure of `IsCaratheodoryC1LocLip` under negation. -/
theorem IsCaratheodoryC1LocLip.neg {μ : Measure Ω} {f : Ω → E → F → G}
    (hf : IsCaratheodoryC1LocLip μ f) : IsCaratheodoryC1LocLip μ (-f) := by
  simpa using hf.smul (-1 : ℝ)

/-- Closure of `IsCaratheodoryC1LocLip` under subtraction. -/
theorem IsCaratheodoryC1LocLip.sub {μ : Measure Ω} {f₁ f₂ : Ω → E → F → G}
    (hf₁ : IsCaratheodoryC1LocLip μ f₁) (hf₂ : IsCaratheodoryC1LocLip μ f₂) :
    IsCaratheodoryC1LocLip μ (f₁ - f₂) :=
  sub_eq_add_neg f₁ f₂ ▸ hf₁.add hf₂.neg

/-- Uniform `μ`-a.e. norm bound on both partial Fréchet derivatives of `f` over
`Metric.closedBall 0 R × Metric.closedBall 0 R` for any `R > 0`. -/
theorem IsCaratheodoryC1LocLip.exists_ae_norm_fderiv_le_closedBall {μ : Measure Ω}
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f) {R : ℝ} (hR : 0 < R) :
    ∃ Rf : ℝ, 0 ≤ Rf ∧ ∀ᵐ t ∂μ,
      ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : F) R,
        ‖fderiv ℝ (fun u ↦ f t u y) x‖ ≤ Rf ∧ ‖fderiv ℝ (fun v ↦ f t x v) y‖ ≤ Rf := by
  obtain ⟨K, hK⟩ := hf.exists_ae_norm_fderiv_zero_le
  obtain ⟨L, hL⟩ := hf.exists_ae_fderiv_lipschitz_closedBall hR
  refine ⟨max K 0 + max L 0 * (2 * R), by positivity, ?_⟩
  have h0E : (0 : E) ∈ Metric.closedBall (0 : E) R := Metric.mem_closedBall_self hR.le
  have h0F : (0 : F) ∈ Metric.closedBall (0 : F) R := Metric.mem_closedBall_self hR.le
  filter_upwards [hK, hL] with t hk hl x hx y hy
  have hxy := hl x hx 0 h0E y hy 0 h0F
  rw [sub_zero, sub_zero] at hxy
  have hx_le : ‖x‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hx
  have hy_le : ‖y‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hy
  have hsum : ‖fderiv ℝ (fun u ↦ f t u y) x - fderiv ℝ (fun u ↦ f t u 0) 0‖ +
      ‖fderiv ℝ (fun v ↦ f t x v) y - fderiv ℝ (fun v ↦ f t 0 v) 0‖ ≤ max L 0 * (2 * R) :=
    hxy.trans ((mul_le_mul_of_nonneg_right (le_max_left L 0) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (le_max_right L 0)))
  have htri₁ := norm_le_insert' (fderiv ℝ (fun u ↦ f t u y) x) (fderiv ℝ (fun u ↦ f t u 0) 0)
  have htri₂ := norm_le_insert' (fderiv ℝ (fun v ↦ f t x v) y) (fderiv ℝ (fun v ↦ f t 0 v) 0)
  have hk₁ : ‖fderiv ℝ (fun u ↦ f t u 0) 0‖ ≤ max K 0 := hk.1.trans (le_max_left K 0)
  have hk₂ : ‖fderiv ℝ (fun v ↦ f t 0 v) 0‖ ≤ max K 0 := hk.2.trans (le_max_left K 0)
  have hn₁ := norm_nonneg (fderiv ℝ (fun u ↦ f t u y) x - fderiv ℝ (fun u ↦ f t u 0) 0)
  have hn₂ := norm_nonneg (fderiv ℝ (fun v ↦ f t x v) y - fderiv ℝ (fun v ↦ f t 0 v) 0)
  exact ⟨by linarith, by linarith⟩

/-- Mean-value Lipschitz and growth estimates on `Metric.closedBall 0 R × Metric.closedBall 0 R`
deduced directly from any `μ`-a.e. partial-derivative bound `Rf`. -/
theorem IsCaratheodoryC1LocLip.ae_lipschitz_closedBall_of_fderiv_le {μ : Measure Ω}
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f) {R Rf : ℝ} (hR : 0 < R)
    (hbd : ∀ᵐ t ∂μ, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : F) R,
      ‖fderiv ℝ (fun u ↦ f t u y) x‖ ≤ Rf ∧ ‖fderiv ℝ (fun v ↦ f t x v) y‖ ≤ Rf) :
    ∀ᵐ t ∂μ,
      (∀ x₁ ∈ Metric.closedBall (0 : E) R, ∀ x₂ ∈ Metric.closedBall (0 : E) R,
        ∀ y₁ ∈ Metric.closedBall (0 : F) R, ∀ y₂ ∈ Metric.closedBall (0 : F) R,
          ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ Rf * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
      (∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : F) R,
        ‖f t x y‖ ≤ ‖f t 0 0‖ + Rf * (‖x‖ + ‖y‖)) := by
  have h0E : (0 : E) ∈ Metric.closedBall (0 : E) R := Metric.mem_closedBall_self hR.le
  have h0F : (0 : F) ∈ Metric.closedBall (0 : F) R := Metric.mem_closedBall_self hR.le
  filter_upwards [hf.ae_contDiff, hbd] with t hc ht
  have hlip : ∀ x₁ ∈ Metric.closedBall (0 : E) R, ∀ x₂ ∈ Metric.closedBall (0 : E) R,
      ∀ y₁ ∈ Metric.closedBall (0 : F) R, ∀ y₂ ∈ Metric.closedBall (0 : F) R,
        ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ Rf * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
    intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
    have hmvt₁ := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ differentiable_fst_of_contDiff hc y₁ u) (fun u hu ↦ (ht u hu y₁ hy₁).1) hx₂ hx₁
    have hmvt₂ := (convex_closedBall (0 : F) R).norm_image_sub_le_of_norm_fderiv_le
      (fun v _ ↦ differentiable_snd_of_contDiff hc x₂ v) (fun v hv ↦ (ht x₂ hx₂ v hv).2) hy₂ hy₁
    rw [show f t x₁ y₁ - f t x₂ y₂ = (f t x₁ y₁ - f t x₂ y₁) + (f t x₂ y₁ - f t x₂ y₂) by abel]
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨hlip, fun x hx y hy ↦ ?_⟩
  have h0 := hlip x hx 0 h0E y hy 0 h0F
  rw [sub_zero, sub_zero] at h0
  linarith [norm_le_insert' (f t x y) (f t 0 0)]

/-- Convex Mean Value Theorem Lipschitz bound on `f t` over
`Metric.closedBall 0 R × Metric.closedBall 0 R` for any `R > 0`. -/
theorem IsCaratheodoryC1LocLip.exists_ae_norm_sub_le_closedBall {μ : Measure Ω}
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f) {R : ℝ} (hR : 0 < R) :
    ∃ Rf : ℝ, 0 ≤ Rf ∧ ∀ᵐ t ∂μ,
      ∀ x₁ ∈ Metric.closedBall (0 : E) R, ∀ x₂ ∈ Metric.closedBall (0 : E) R,
      ∀ y₁ ∈ Metric.closedBall (0 : F) R, ∀ y₂ ∈ Metric.closedBall (0 : F) R,
        ‖f t x₁ y₁ - f t x₂ y₂‖ ≤ Rf * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  obtain ⟨Rf, hRf0, hbd⟩ := hf.exists_ae_norm_fderiv_le_closedBall hR
  exact ⟨Rf, hRf0, (hf.ae_lipschitz_closedBall_of_fderiv_le hR hbd).mono fun _ h ↦ h.1⟩

/-- Pointwise `μ`-a.e. linear-over-origin norm bound on `f t x y` over
`Metric.closedBall 0 R × Metric.closedBall 0 R` for any `R > 0`. -/
theorem IsCaratheodoryC1LocLip.exists_ae_norm_le_closedBall {μ : Measure Ω}
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f) {R : ℝ} (hR : 0 < R) :
    ∃ Rf : ℝ, 0 ≤ Rf ∧ ∀ᵐ t ∂μ,
      ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : F) R,
        ‖f t x y‖ ≤ ‖f t 0 0‖ + Rf * (‖x‖ + ‖y‖) := by
  obtain ⟨Rf, hRf0, hbd⟩ := hf.exists_ae_norm_fderiv_le_closedBall hR
  exact ⟨Rf, hRf0, (hf.ae_lipschitz_closedBall_of_fderiv_le hR hbd).mono fun _ h ↦ h.2⟩

end KernelPredicate

/-! ### 2. Coupled Carathéodory Nemytskii superposition operator `caratheodoryNemytskiiLp` -/

section NemytskiiOperator

variable {Ω E F G G' : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- For any `hf : IsCaratheodoryC1LocLip μ f`, `k : ℕ`, `x : Lp E ⊤ μ`, and
`g : CaratheodoryCk μ E F k`, the coupled composite `t ↦ f t (x t) (g.rep t (x t))` belongs to
`MemLp · ⊤ μ`. -/
theorem memLp_caratheodoryNemytskii {μ : Measure Ω} {k : ℕ} {f : Ω → E → F → G}
    (hf : IsCaratheodoryC1LocLip μ f) (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) :
    MemLp (fun t ↦ f t (x t) (g.rep t (x t))) ⊤ μ := by
  have hmeas : AEStronglyMeasurable (fun t ↦ f t (x t) (g.rep t (x t))) μ :=
    AEStronglyMeasurable.apply_of_forall_of_continuousAt
      ((Lp.aestronglyMeasurable x).prodMk (CaratheodoryCk.memLp_rep_comp x g).aestronglyMeasurable)
      (g := fun t (p : E × F) ↦ Function.uncurry (f t) p)
      (fun p ↦ hf.aestronglyMeasurable p.1 p.2)
      (hf.ae_contDiff.mono fun _ hc ↦ hc.continuous.continuousAt)
  let R : ℝ := ‖x‖ + ‖g‖ + 1
  obtain ⟨Rf, hRf0, hbd⟩ := hf.exists_ae_norm_le_closedBall (R := R) (by positivity)
  set f₀ := hf.memLp_zero_zero.toLp (fun t ↦ f t 0 0)
  refine memLp_top_of_bound hmeas (‖f₀‖ + Rf * (‖x‖ + ‖g‖)) ?_
  filter_upwards [hbd, ae_norm_lp_top_le x, CaratheodoryCk.ae_norm_rep_le g,
    hf.memLp_zero_zero.coeFn_toLp, ae_norm_lp_top_le f₀] with t ht hx hg hf₀ hf₀_bd
  have hxR : x t ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg g]
  have hgR : g.rep t (x t) ∈ Metric.closedBall (0 : F) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [hg (x t), norm_nonneg x]
  exact (ht (x t) hxR (g.rep t (x t)) hgR).trans
    (add_le_add (by rwa [← hf₀]) (mul_le_mul_of_nonneg_left (add_le_add hx (hg (x t))) hRf0))

/-- Coupled Carathéodory Nemytskii superposition operator
`Lp E ⊤ μ × CaratheodoryCk μ E F k → Lp G ⊤ μ` sending `(x, g)` to the `Lp G ⊤ μ` class of
`t ↦ f t (x t) (g.rep t (x t))`. -/
@[expose]
noncomputable def caratheodoryNemytskiiLp (μ : Measure Ω) (k : ℕ) {f : Ω → E → F → G}
    (hf : IsCaratheodoryC1LocLip μ f) (p : Lp E ⊤ μ × CaratheodoryCk μ E F k) : Lp G ⊤ μ :=
  (memLp_caratheodoryNemytskii hf p.1 p.2).toLp (fun t ↦ f t (p.1 t) (p.2.rep t (p.1 t)))

theorem caratheodoryNemytskiiLp_def (μ : Measure Ω) (k : ℕ) {f : Ω → E → F → G}
    (hf : IsCaratheodoryC1LocLip μ f) (p : Lp E ⊤ μ × CaratheodoryCk μ E F k) :
    caratheodoryNemytskiiLp μ k hf p =
      (memLp_caratheodoryNemytskii hf p.1 p.2).toLp (fun t ↦ f t (p.1 t) (p.2.rep t (p.1 t))) := rfl

/-- Pointwise `μ`-a.e. evaluation of `caratheodoryNemytskiiLp μ k hf (x, g)`. -/
theorem coeFn_caratheodoryNemytskiiLp {μ : Measure Ω} {k : ℕ} {f : Ω → E → F → G}
    (hf : IsCaratheodoryC1LocLip μ f) (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) :
    caratheodoryNemytskiiLp μ k hf (x, g) =ᵐ[μ] fun t ↦ f t (x t) (g.rep t (x t)) :=
  (memLp_caratheodoryNemytskii hf x g).coeFn_toLp

/-- Compatibility of `caratheodoryNemytskiiLp` with `CaratheodoryCk.castLE`. -/
@[simp, grind =]
theorem caratheodoryNemytskiiLp_castLE {μ : Measure Ω} {k l : ℕ} (hkl : k ≤ l)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F l) :
    caratheodoryNemytskiiLp μ k hf (x, CaratheodoryCk.castLE hkl g) =
      caratheodoryNemytskiiLp μ l hf (x, g) := by
  apply Lp.ext
  filter_upwards [coeFn_caratheodoryNemytskiiLp hf x (CaratheodoryCk.castLE hkl g),
    coeFn_caratheodoryNemytskiiLp hf x g, CaratheodoryCk.rep_castLE_ae hkl g] with t h₁ h₂ hrep
  rw [h₁, h₂, hrep (x t)]

/-- Null-set invariance of `caratheodoryNemytskiiLp` with respect to the kernel `f`. -/
theorem caratheodoryNemytskiiLp_congr_ae {μ : Measure Ω} {k : ℕ} {f₁ f₂ : Ω → E → F → G}
    (hf₁ : IsCaratheodoryC1LocLip μ f₁) (hf₂ : IsCaratheodoryC1LocLip μ f₂)
    (h : ∀ᵐ t ∂μ, ∀ (x : E) (y : F), f₁ t x y = f₂ t x y)
    (p : Lp E ⊤ μ × CaratheodoryCk μ E F k) :
    caratheodoryNemytskiiLp μ k hf₁ p = caratheodoryNemytskiiLp μ k hf₂ p := by
  apply Lp.ext
  filter_upwards [coeFn_caratheodoryNemytskiiLp hf₁ p.1 p.2,
    coeFn_caratheodoryNemytskiiLp hf₂ p.1 p.2, h] with t h₁ h₂ ht
  rw [h₁, h₂, ht (p.1 t) (p.2.rep t (p.1 t))]

/-- Kernel additivity of `caratheodoryNemytskiiLp`. -/
theorem caratheodoryNemytskiiLp_add {μ : Measure Ω} {k : ℕ} {f₁ f₂ : Ω → E → F → G}
    (hf₁ : IsCaratheodoryC1LocLip μ f₁) (hf₂ : IsCaratheodoryC1LocLip μ f₂)
    (p : Lp E ⊤ μ × CaratheodoryCk μ E F k) :
    caratheodoryNemytskiiLp μ k (hf₁.add hf₂) p =
      caratheodoryNemytskiiLp μ k hf₁ p + caratheodoryNemytskiiLp μ k hf₂ p := by
  apply Lp.ext
  filter_upwards [coeFn_caratheodoryNemytskiiLp (hf₁.add hf₂) p.1 p.2,
    Lp.coeFn_add (caratheodoryNemytskiiLp μ k hf₁ p) (caratheodoryNemytskiiLp μ k hf₂ p),
    coeFn_caratheodoryNemytskiiLp hf₁ p.1 p.2,
    coeFn_caratheodoryNemytskiiLp hf₂ p.1 p.2] with t hsum hadd h₁ h₂
  simp only [hsum, hadd, Pi.add_apply, h₁, h₂]

/-- Continuous linear map post-composition commutes with `caratheodoryNemytskiiLp` `μ`-a.e. -/
theorem coeFn_caratheodoryNemytskiiLp_comp_continuousLinearMap {μ : Measure Ω} {k : ℕ}
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f) (T : G →L[ℝ] G')
    (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) :
    caratheodoryNemytskiiLp μ k (hf.comp_continuousLinearMap T) (x, g) =ᵐ[μ]
      fun t ↦ T (caratheodoryNemytskiiLp μ k hf (x, g) t) := by
  filter_upwards [coeFn_caratheodoryNemytskiiLp (hf.comp_continuousLinearMap T) x g,
    coeFn_caratheodoryNemytskiiLp hf x g] with t h₁ h₂
  rw [h₁, h₂]

end NemytskiiOperator

/-! ### 3. Candidate Fréchet derivative and pointwise differentiability for `1 ≤ k` -/

section PointwiseDifferentiability

variable {Ω E F G : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma aestronglyMeasurable_fderiv_fst_comp_aux {μ : Measure Ω}
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {h : Ω → X → Y → Z}
    (hh_cd : ∀ᵐ t ∂μ, ContDiff ℝ 1 (Function.uncurry (h t)))
    (hh_meas : ∀ (x : X) (y : Y), AEStronglyMeasurable (fun t ↦ h t x y) μ)
    {u : Ω → X} (hu : AEStronglyMeasurable u μ)
    {v : Ω → Y} (hv : AEStronglyMeasurable v μ)
    {w : Ω → X} (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun x ↦ h t x (v t)) (u t) (w t)) μ := by
  have hconst : ∀ (x₀ : X) (y₀ : Y) (w₀ : X),
      AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun x ↦ h t x y₀) x₀ w₀) μ := fun x₀ y₀ w₀ ↦ by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (m : ℕ) t ↦ ((m : ℝ) + 1) • (h t (x₀ + ((m : ℝ) + 1)⁻¹ • w₀) y₀ - h t x₀ y₀))
      (fun _ ↦ ((hh_meas _ y₀).sub (hh_meas x₀ y₀)).const_smul _) ?_
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop),
        Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity)⟩
    filter_upwards [hh_cd] with t hcd
    have hd : HasFDerivAt (fun x ↦ h t x y₀) (fderiv ℝ (fun x ↦ h t x y₀) x₀)
        (x₀ + (0 : ℝ) • w₀) := by
      simpa only [zero_smul, add_zero] using (differentiable_fst_of_contDiff hcd y₀ x₀).hasFDerivAt
    have haff : HasDerivAt (fun s : ℝ ↦ x₀ + s • w₀) w₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w₀).const_add x₀
    simpa only [Function.comp_def, slope, vsub_eq_sub, sub_zero, zero_smul, add_zero, inv_inv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul] using
      (hasDerivAt_iff_tendsto_slope.mp (hd.comp_hasDerivAt 0 haff)).comp hinv
  refine AEStronglyMeasurable.apply_of_forall_of_continuousAt
    (hu.prodMk (hv.prodMk hw))
    (g := fun t (p : X × Y × X) ↦ fderiv ℝ (fun x ↦ h t x p.2.1) p.1 p.2.2)
    (fun p ↦ hconst p.1 p.2.1 p.2.2) ?_
  filter_upwards [hh_cd] with t hcd
  rw [show (fun p : X × Y × X ↦ fderiv ℝ (fun x ↦ h t x p.2.1) p.1 p.2.2) =
      fun p ↦ fderiv ℝ (Function.uncurry (h t)) (p.1, p.2.1) (p.2.2, 0) by
    ext p; rw [(hasFDerivAt_fst_of_contDiff hcd p.1 p.2.1).fderiv]; rfl]
  exact (isBoundedBilinearMap_apply.continuous.comp
    (((contDiff_one_iff_fderiv.mp hcd).2.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_const))).continuousAt

/-- `μ`-a.e. strong measurability of `t ↦ fderiv ℝ (fun x ↦ f t x (v t)) (u t) (w t)` along
`μ`-a.e. strongly measurable maps `u, v, w`, without separability assumptions on `E` or `F`. -/
theorem IsCaratheodoryC1LocLip.aestronglyMeasurable_fderiv_fst_comp {μ : Measure Ω}
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    {u : Ω → E} (hu : AEStronglyMeasurable u μ)
    {v : Ω → F} (hv : AEStronglyMeasurable v μ)
    {w : Ω → E} (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun x ↦ f t x (v t)) (u t) (w t)) μ :=
  aestronglyMeasurable_fderiv_fst_comp_aux hf.ae_contDiff hf.aestronglyMeasurable hu hv hw

/-- `μ`-a.e. strong measurability of `t ↦ fderiv ℝ (fun y ↦ f t (u t) y) (v t) (z t)` along
`μ`-a.e. strongly measurable maps `u, v, z`, without separability assumptions on `E` or `F`. -/
theorem IsCaratheodoryC1LocLip.aestronglyMeasurable_fderiv_snd_comp {μ : Measure Ω}
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    {u : Ω → E} (hu : AEStronglyMeasurable u μ)
    {v : Ω → F} (hv : AEStronglyMeasurable v μ)
    {z : Ω → F} (hz : AEStronglyMeasurable z μ) :
    AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun y ↦ f t (u t) y) (v t) (z t)) μ :=
  aestronglyMeasurable_fderiv_fst_comp_aux (h := fun t (y : F) (x : E) ↦ f t x y)
    (hf.ae_contDiff.mono fun _ hcd ↦ hcd.comp (ContinuousLinearEquiv.prodComm ℝ F E).contDiff)
    (fun y x ↦ hf.aestronglyMeasurable x y) hv hu hz

private lemma ae_norm_cand_fderiv_le {μ : Measure Ω} {k : ℕ} (hk : 1 ≤ k)
    {f : Ω → E → F → G} {x : Lp E ⊤ μ} {g : CaratheodoryCk μ E F k}
    {R Rf : ℝ} (hRf0 : 0 ≤ Rf) (hR : ‖x‖ + ‖g‖ + 1 ≤ R)
    (hbd : ∀ᵐ t ∂μ, ∀ u ∈ Metric.closedBall (0 : E) R, ∀ v ∈ Metric.closedBall (0 : F) R,
      ‖fderiv ℝ (fun w ↦ f t w v) u‖ ≤ Rf ∧ ‖fderiv ℝ (fun w ↦ f t u w) v‖ ≤ Rf)
    (δx : Lp E ⊤ μ) (δg : CaratheodoryCk μ E F k) :
    ∀ᵐ t ∂μ, ‖fderiv ℝ (fun u ↦ f t u (g.rep t (x t))) (x t) (δx t) +
        fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (fderiv ℝ (g.rep t) (x t) (δx t)) +
        fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (δg.rep t (x t))‖ ≤
      Rf * (1 + ‖g‖) * ‖δx‖ + Rf * ‖δg‖ := by
  filter_upwards [hbd, ae_norm_lp_top_le x, CaratheodoryCk.ae_norm_rep_le g,
    ae_norm_lp_top_le δx, CaratheodoryCk.ae_norm_fderiv_rep_le hk g,
    CaratheodoryCk.ae_norm_rep_le δg] with t ht hx hg hδx hgx hδg
  have hxR : x t ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg g]
  have hgR : g.rep t (x t) ∈ Metric.closedBall (0 : F) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [hg (x t), norm_nonneg x]
  obtain ⟨hfx, hfy⟩ := ht (x t) hxR (g.rep t (x t)) hgR
  have hb₁ : ‖fderiv ℝ (fun u ↦ f t u (g.rep t (x t))) (x t) (δx t)‖ ≤ Rf * ‖δx‖ :=
    ((fderiv ℝ _ (x t)).le_opNorm (δx t)).trans
      ((mul_le_mul hfx hδx (norm_nonneg _) hRf0))
  have hgx_bd : ‖fderiv ℝ (g.rep t) (x t) (δx t)‖ ≤ ‖g‖ * ‖δx‖ :=
    ((fderiv ℝ (g.rep t) (x t)).le_opNorm (δx t)).trans
      (mul_le_mul (hgx (x t)) hδx (norm_nonneg _) (norm_nonneg g))
  have hb₂ : ‖fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t))
      (fderiv ℝ (g.rep t) (x t) (δx t))‖ ≤ Rf * (‖g‖ * ‖δx‖) :=
    ((fderiv ℝ _ _).le_opNorm _).trans (mul_le_mul hfy hgx_bd (norm_nonneg _) hRf0)
  have hb₃ : ‖fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (δg.rep t (x t))‖ ≤ Rf * ‖δg‖ :=
    ((fderiv ℝ _ _).le_opNorm _).trans (mul_le_mul hfy (hδg (x t)) (norm_nonneg _) hRf0)
  calc
    _ ≤ Rf * ‖δx‖ + Rf * (‖g‖ * ‖δx‖) + Rf * ‖δg‖ :=
      (norm_add3_le _ _ _).trans (add_le_add (add_le_add hb₁ hb₂) hb₃)
    _ = Rf * (1 + ‖g‖) * ‖δx‖ + Rf * ‖δg‖ := by ring

/-- Membership in `MemLp · ⊤ μ` for the pointwise candidate Fréchet derivative of
`caratheodoryNemytskiiLp` when `1 ≤ k`. -/
theorem memLp_caratheodoryNemytskiiFDeriv {μ : Measure Ω} {k : ℕ} (hk : 1 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k)
    (δx : Lp E ⊤ μ) (δg : CaratheodoryCk μ E F k) :
    MemLp (fun t ↦
      fderiv ℝ (fun u ↦ f t u (g.rep t (x t))) (x t) (δx t) +
        fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (fderiv ℝ (g.rep t) (x t) (δx t)) +
        fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (δg.rep t (x t))) ⊤ μ := by
  have hx_m := Lp.aestronglyMeasurable x
  have hg_m := (CaratheodoryCk.memLp_rep_comp x g).aestronglyMeasurable
  have hm := ((hf.aestronglyMeasurable_fderiv_fst_comp hx_m hg_m (Lp.aestronglyMeasurable δx)).add
    (hf.aestronglyMeasurable_fderiv_snd_comp hx_m hg_m
      (CaratheodoryCk.memLp_fderiv_rep_comp hk x g δx).aestronglyMeasurable)).add
    (hf.aestronglyMeasurable_fderiv_snd_comp hx_m hg_m
      (CaratheodoryCk.memLp_rep_comp x δg).aestronglyMeasurable)
  obtain ⟨Rf, hRf0, hbd⟩ :=
    hf.exists_ae_norm_fderiv_le_closedBall (R := ‖x‖ + ‖g‖ + 1) (by positivity)
  exact memLp_top_of_bound hm (Rf * (1 + ‖g‖) * ‖δx‖ + Rf * ‖δg‖)
    (ae_norm_cand_fderiv_le hk hRf0 le_rfl hbd δx δg)

/-- Continuous linear candidate Fréchet derivative operator
`(Lp E ⊤ μ × CaratheodoryCk μ E F k) →L[ℝ] Lp G ⊤ μ` of `caratheodoryNemytskiiLp` at `(x, g)`
when `1 ≤ k`. -/
noncomputable def caratheodoryNemytskiiFDeriv (μ : Measure Ω) {k : ℕ} (hk : 1 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) :
    (Lp E ⊤ μ × CaratheodoryCk μ E F k) →L[ℝ] Lp G ⊤ μ :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ (memLp_caratheodoryNemytskiiFDeriv hk hf x g p.1 p.2).toLp
        (fun t ↦
          fderiv ℝ (fun u ↦ f t u (g.rep t (x t))) (x t) (p.1 t) +
            fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (fderiv ℝ (g.rep t) (x t) (p.1 t)) +
            fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (p.2.rep t (x t)))
      map_add' := fun p₁ p₂ ↦ by
        apply Lp.ext
        filter_upwards [
          (memLp_caratheodoryNemytskiiFDeriv hk hf x g (p₁.1 + p₂.1) (p₁.2 + p₂.2)).coeFn_toLp,
          Lp.coeFn_add ((memLp_caratheodoryNemytskiiFDeriv hk hf x g p₁.1 p₁.2).toLp _)
            ((memLp_caratheodoryNemytskiiFDeriv hk hf x g p₂.1 p₂.2).toLp _),
          (memLp_caratheodoryNemytskiiFDeriv hk hf x g p₁.1 p₁.2).coeFn_toLp,
          (memLp_caratheodoryNemytskiiFDeriv hk hf x g p₂.1 p₂.2).coeFn_toLp,
          Lp.coeFn_add p₁.1 p₂.1, CaratheodoryCk.rep_add_ae p₁.2 p₂.2] with
          t ht hadd ht₁ ht₂ hx_add hg_add
        dsimp only [Prod.fst_add, Prod.snd_add]
        rw [ht, hadd, Pi.add_apply, ht₁, ht₂, hx_add, Pi.add_apply, hg_add (x t)]
        simp only [map_add]; abel
      map_smul' := fun c p ↦ by
        rw [RingHom.id_apply]; apply Lp.ext
        filter_upwards [
          (memLp_caratheodoryNemytskiiFDeriv hk hf x g (c • p.1) (c • p.2)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_caratheodoryNemytskiiFDeriv hk hf x g p.1 p.2).toLp _),
          (memLp_caratheodoryNemytskiiFDeriv hk hf x g p.1 p.2).coeFn_toLp,
          Lp.coeFn_smul c p.1, CaratheodoryCk.rep_smul_ae c p.2] with t ht hsmul htp hx_sm hg_sm
        dsimp only [Prod.smul_fst, Prod.smul_snd]
        rw [ht, hsmul, Pi.smul_apply, htp, hx_sm, Pi.smul_apply, hg_sm (x t)]
        simp only [map_smul, smul_add] }
    ((hf.exists_ae_norm_fderiv_le_closedBall
        (R := ‖x‖ + ‖g‖ + 1) (by positivity)).choose * (2 + ‖g‖))
    fun p ↦ by
      have hRf_spec := (hf.exists_ae_norm_fderiv_le_closedBall
        (R := ‖x‖ + ‖g‖ + 1) (by positivity)).choose_spec
      set Rf := (hf.exists_ae_norm_fderiv_le_closedBall
        (R := ‖x‖ + ‖g‖ + 1) (by positivity)).choose
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, eLpNorm_exponent_top
        (memLp_caratheodoryNemytskiiFDeriv hk hf x g p.1 p.2).aestronglyMeasurable]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound ?_)).trans
        (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hRf_spec.1 (by positivity))
          (norm_nonneg p))).le
      filter_upwards [ae_norm_cand_fderiv_le hk hRf_spec.1 le_rfl hRf_spec.2 p.1 p.2] with t ht
      exact ht.trans (by
        have h1 : Rf * (1 + ‖g‖) * ‖p.1‖ ≤ Rf * (1 + ‖g‖) * ‖p‖ :=
          mul_le_mul_of_nonneg_left (norm_fst_le p) (mul_nonneg hRf_spec.1 (by positivity))
        have h2 : Rf * ‖p.2‖ ≤ Rf * ‖p‖ := mul_le_mul_of_nonneg_left (norm_snd_le p) hRf_spec.1
        linarith)

/-- Pointwise `μ`-a.e. formula for `caratheodoryNemytskiiFDeriv μ hk hf x g (δx, δg)`. -/
theorem coeFn_caratheodoryNemytskiiFDeriv {μ : Measure Ω} {k : ℕ} (hk : 1 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k)
    (δx : Lp E ⊤ μ) (δg : CaratheodoryCk μ E F k) :
    caratheodoryNemytskiiFDeriv μ hk hf x g (δx, δg) =ᵐ[μ] fun t ↦
      fderiv ℝ (fun u ↦ f t u (g.rep t (x t))) (x t) (δx t) +
        fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (fderiv ℝ (g.rep t) (x t) (δx t)) +
        fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (δg.rep t (x t)) :=
  (memLp_caratheodoryNemytskiiFDeriv hk hf x g δx δg).coeFn_toLp

/-- Pointwise `μ`-a.e. formula for the state-direction action `(δx, 0)`. -/
theorem coeFn_caratheodoryNemytskiiFDeriv_inl {μ : Measure Ω} {k : ℕ} (hk : 1 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) (δx : Lp E ⊤ μ) :
    caratheodoryNemytskiiFDeriv μ hk hf x g (δx, 0) =ᵐ[μ] fun t ↦
      fderiv ℝ (fun u ↦ f t u (g.rep t (x t))) (x t) (δx t) +
        fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (fderiv ℝ (g.rep t) (x t) (δx t)) := by
  filter_upwards [coeFn_caratheodoryNemytskiiFDeriv hk hf x g δx 0,
    CaratheodoryCk.rep_zero_ae (μ := μ) (E := E) (F := F) (k := k)] with t ht h0
  rw [ht, h0 (x t), map_zero, add_zero]

/-- Pointwise `μ`-a.e. formula for the component-direction action `(0, δg)`. -/
theorem coeFn_caratheodoryNemytskiiFDeriv_inr {μ : Measure Ω} {k : ℕ} (hk : 1 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    (x : Lp E ⊤ μ) (g δg : CaratheodoryCk μ E F k) :
    caratheodoryNemytskiiFDeriv μ hk hf x g (0, δg) =ᵐ[μ] fun t ↦
      fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (δg.rep t (x t)) := by
  filter_upwards [coeFn_caratheodoryNemytskiiFDeriv hk hf x g 0 δg,
    Lp.coeFn_zero E ⊤ μ] with t ht h0
  rw [ht, h0, Pi.zero_apply]; simp

/-- Compatibility of `caratheodoryNemytskiiFDeriv` with `CaratheodoryCk.castLE`. -/
@[simp, grind =]
theorem caratheodoryNemytskiiFDeriv_castLE {μ : Measure Ω} {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    (x δx : Lp E ⊤ μ) (g δg : CaratheodoryCk μ E F l) :
    caratheodoryNemytskiiFDeriv μ hk hf x (CaratheodoryCk.castLE hkl g)
        (δx, CaratheodoryCk.castLE hkl δg) =
      caratheodoryNemytskiiFDeriv μ (hk.trans hkl) hf x g (δx, δg) := by
  apply Lp.ext
  filter_upwards [
    coeFn_caratheodoryNemytskiiFDeriv hk hf x (CaratheodoryCk.castLE hkl g) δx
      (CaratheodoryCk.castLE hkl δg),
    coeFn_caratheodoryNemytskiiFDeriv (hk.trans hkl) hf x g δx δg,
    CaratheodoryCk.rep_castLE_ae hkl g,
    CaratheodoryCk.rep_castLE_ae hkl δg] with t h₁ h₂ hg_rep hδg_rep
  rw [h₁, h₂, show (CaratheodoryCk.castLE hkl g).rep t = g.rep t from funext hg_rep, hδg_rep (x t)]

private lemma hasFDerivAt_of_norm_sub_le_sq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F₀ : X → Y} {F₀' : X →L[ℝ] Y} {x₀ : X} {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ h : X, ‖h‖ ≤ 1 → ‖F₀ (x₀ + h) - F₀ x₀ - F₀' h‖ ≤ C * ‖h‖ ^ 2) :
    HasFDerivAt F₀ F₀' x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hC1 : 0 < C + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0 : X) (lt_min zero_lt_one (div_pos hc hC1))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hCh : C * ‖h‖ ≤ c := by
    have hmul : (C + 1) * ‖h‖ ≤ c := by
      simpa [mul_div_cancel₀ c hC1.ne'] using
        mul_le_mul_of_nonneg_left (hh.le.trans (min_le_right _ _)) hC1.le
    linarith [norm_nonneg h]
  calc
    ‖F₀ (x₀ + h) - F₀ x₀ - F₀' h‖ ≤ C * ‖h‖ ^ 2 := hbd h (hh.le.trans (min_le_left _ _))
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)

private lemma segment_sub_left_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x₀ h z : X} (hz : z ∈ segment ℝ x₀ (x₀ + h)) : ‖z - x₀‖ ≤ ‖h‖ := by
  rcases hz with ⟨a, b, _, hb, hab, rfl⟩
  rw [show a • x₀ + b • (x₀ + h) - x₀ = b • h by
      rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left],
    norm_smul, Real.norm_of_nonneg hb]
  exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)).trans_eq (one_mul ‖h‖)

private lemma norm_pointwise_nemytskii_rem_le
    {ft : E → F → G} {gt dgt : E → F} {x₀ dx : E}
    {R Lf Rf Lg Mg Mh : ℝ}
    (hLf0 : 0 ≤ Lf) (hRf0 : 0 ≤ Rf) (hLg0 : 0 ≤ Lg) (hMg0 : 0 ≤ Mg) (hMh0 : 0 ≤ Mh)
    (hcd_f : ContDiff ℝ 1 (Function.uncurry ft)) (hg_diff : Differentiable ℝ gt)
    (hx₀R : x₀ ∈ Metric.closedBall (0 : E) R) (hx₁R : x₀ + dx ∈ Metric.closedBall (0 : E) R)
    (hgtR : ∀ u : E, gt u ∈ Metric.closedBall (0 : F) R)
    (hy₁R : gt (x₀ + dx) + dgt (x₀ + dx) ∈ Metric.closedBall (0 : F) R)
    (hlf : ∀ x₁ ∈ Metric.closedBall (0 : E) R, ∀ x₂ ∈ Metric.closedBall (0 : E) R,
      ∀ y₁ ∈ Metric.closedBall (0 : F) R, ∀ y₂ ∈ Metric.closedBall (0 : F) R,
        ‖fderiv ℝ (fun x ↦ ft x y₁) x₁ - fderiv ℝ (fun x ↦ ft x y₂) x₂‖ +
          ‖fderiv ℝ (fun y ↦ ft x₁ y) y₁ - fderiv ℝ (fun y ↦ ft x₂ y) y₂‖ ≤
          Lf * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hrf : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : F) R,
      ‖fderiv ℝ (fun u ↦ ft u y) x‖ ≤ Rf ∧ ‖fderiv ℝ (fun v ↦ ft x v) y‖ ≤ Rf)
    (hlg : ∀ x₁ ∈ Metric.closedBall (0 : E) R, ∀ x₂ ∈ Metric.closedBall (0 : E) R,
      ‖fderiv ℝ gt x₁ - fderiv ℝ gt x₂‖ ≤ Lg * ‖x₁ - x₂‖)
    (hgx_bd : ‖fderiv ℝ gt x₀‖ ≤ Mg) (hg_sub : ∀ u₁ u₂ : E, ‖gt u₁ - gt u₂‖ ≤ Mg * ‖u₁ - u₂‖)
    (hdx_h : ‖dx‖ ≤ Mh) (hdgt_bd : ‖dgt (x₀ + dx)‖ ≤ Mh)
    (hdgt_sub : ‖dgt (x₀ + dx) - dgt x₀‖ ≤ Mh ^ 2) :
    ‖ft (x₀ + dx) (gt (x₀ + dx) + dgt (x₀ + dx)) - ft x₀ (gt x₀) -
      (fderiv ℝ (fun u ↦ ft u (gt x₀)) x₀ dx +
        fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀) (fderiv ℝ gt x₀ dx) +
        fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀) (dgt x₀))‖ ≤
      (Lf * (1 + Mg) * (1 + Mg) + Rf * Lg + Lf + Lf * (1 + Mg) + Rf) * Mh ^ 2 := by
  let x₁ := x₀ + dx
  let C₁ := Lf * (1 + Mg) * (1 + Mg) + Rf * Lg
  have hC₁0 : 0 ≤ C₁ := by positivity
  let A : E → (E →L[ℝ] G) := fun u ↦
    fderiv ℝ (fun w ↦ ft w (gt u)) u + (fderiv ℝ (fun v ↦ ft u v) (gt u)).comp (fderiv ℝ gt u)
  have hφ : ∀ u : E, HasFDerivAt (fun w ↦ ft w (gt w)) (A u) u :=
    fun u ↦ hasFDerivAt_comp_of_contDiff hcd_f (hg_diff u)
  have hA_seg : ∀ z ∈ segment ℝ x₀ x₁, ‖fderiv ℝ (fun w ↦ ft w (gt w)) z - A x₀‖ ≤ C₁ * ‖dx‖ := by
    intro z hz
    rw [(hφ z).fderiv]
    have hzx₀ : ‖z - x₀‖ ≤ ‖dx‖ := segment_sub_left_norm_le hz
    have hzR : z ∈ Metric.closedBall (0 : E) R :=
      (convex_closedBall (0 : E) R).segment_subset hx₀R hx₁R hz
    have hsum_z : ‖z - x₀‖ + ‖gt z - gt x₀‖ ≤ (1 + Mg) * ‖dx‖ := by
      have hgz := (hg_sub z x₀).trans (mul_le_mul_of_nonneg_left hzx₀ hMg0)
      linarith
    have hfg : ‖fderiv ℝ (fun w ↦ ft w (gt z)) z - fderiv ℝ (fun w ↦ ft w (gt x₀)) x₀‖ +
        ‖fderiv ℝ (fun v ↦ ft z v) (gt z) - fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀)‖ ≤
        Lf * (1 + Mg) * ‖dx‖ := by
      calc
        _ ≤ Lf * (‖z - x₀‖ + ‖gt z - gt x₀‖) := hlf z hzR x₀ hx₀R (gt z) (hgtR z) (gt x₀) (hgtR x₀)
        _ ≤ Lf * ((1 + Mg) * ‖dx‖) := mul_le_mul_of_nonneg_left hsum_z hLf0
        _ = Lf * (1 + Mg) * ‖dx‖ := by ring
    have hfy_z : ‖fderiv ℝ (fun v ↦ ft z v) (gt z) - fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀)‖ ≤
        Lf * (1 + Mg) * ‖dx‖ :=
      by linarith [norm_nonneg (fderiv ℝ (fun w ↦ ft w (gt z)) z -
          fderiv ℝ (fun w ↦ ft w (gt x₀)) x₀)]
    have hfx_z : ‖fderiv ℝ (fun w ↦ ft w (gt z)) z - fderiv ℝ (fun w ↦ ft w (gt x₀)) x₀‖ ≤
        Lf * (1 + Mg) * ‖dx‖ :=
      by linarith [norm_nonneg (fderiv ℝ (fun v ↦ ft z v) (gt z) -
          fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀))]
    have ht₂ : ‖(fderiv ℝ (fun v ↦ ft z v) (gt z) - fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀)).comp
        (fderiv ℝ gt x₀)‖ ≤ Lf * (1 + Mg) * Mg * ‖dx‖ := by
      calc
        _ ≤ ‖fderiv ℝ (fun v ↦ ft z v) (gt z) - fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀)‖ *
              ‖fderiv ℝ gt x₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (Lf * (1 + Mg) * ‖dx‖) * Mg := mul_le_mul hfy_z hgx_bd (norm_nonneg _) (by positivity)
        _ = Lf * (1 + Mg) * Mg * ‖dx‖ := by ring
    have ht₃ : ‖(fderiv ℝ (fun v ↦ ft z v) (gt z)).comp (fderiv ℝ gt z - fderiv ℝ gt x₀)‖ ≤
        Rf * Lg * ‖dx‖ := by
      calc
        _ ≤ ‖fderiv ℝ (fun v ↦ ft z v) (gt z)‖ * ‖fderiv ℝ gt z - fderiv ℝ gt x₀‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Rf * (Lg * ‖dx‖) := mul_le_mul (hrf z hzR (gt z) (hgtR z)).2
          ((hlg z hzR x₀ hx₀R).trans (mul_le_mul_of_nonneg_left hzx₀ hLg0)) (norm_nonneg _) hRf0
        _ = Rf * Lg * ‖dx‖ := by ring
    rw [show A z - A x₀ =
        (fderiv ℝ (fun w ↦ ft w (gt z)) z - fderiv ℝ (fun w ↦ ft w (gt x₀)) x₀) +
        (fderiv ℝ (fun v ↦ ft z v) (gt z) - fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀)).comp
          (fderiv ℝ gt x₀) +
        (fderiv ℝ (fun v ↦ ft z v) (gt z)).comp (fderiv ℝ gt z - fderiv ℝ gt x₀) by
      ext v; simp only [A, add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]; abel]
    calc
      _ ≤ Lf * (1 + Mg) * ‖dx‖ + Lf * (1 + Mg) * Mg * ‖dx‖ + Rf * Lg * ‖dx‖ :=
        (norm_add3_le _ _ _).trans (add_le_add (add_le_add hfx_z ht₂) ht₃)
      _ = C₁ * ‖dx‖ := by dsimp only [C₁]; ring
  have hr₁ : ‖ft x₁ (gt x₁) - ft x₀ (gt x₀) -
      (fderiv ℝ (fun u ↦ ft u (gt x₀)) x₀ dx +
        fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀) (fderiv ℝ gt x₀ dx))‖ ≤ C₁ * Mh ^ 2 := by
    have hmvt := (convex_segment x₀ x₁).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ ↦ (hφ z).differentiableAt) hA_seg
      (left_mem_segment ℝ x₀ x₁) (right_mem_segment ℝ x₀ x₁)
    rw [show x₁ - x₀ = dx from add_sub_cancel_left x₀ dx] at hmvt
    calc
      _ ≤ C₁ * ‖dx‖ * ‖dx‖ := hmvt
      _ = C₁ * ‖dx‖ ^ 2 := by ring
      _ ≤ C₁ * Mh ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg dx) hdx_h 2) hC₁0
  have hr₂₁ : ‖ft x₁ (gt x₁ + dgt x₁) - ft x₁ (gt x₁) -
      fderiv ℝ (fun v ↦ ft x₁ v) (gt x₁) (dgt x₁)‖ ≤ Lf * Mh ^ 2 := by
    have hseg_y : ∀ w ∈ segment ℝ (gt x₁) (gt x₁ + dgt x₁),
        ‖fderiv ℝ (fun v ↦ ft x₁ v) w - fderiv ℝ (fun v ↦ ft x₁ v) (gt x₁)‖ ≤ Lf * ‖dgt x₁‖ := by
      intro w hw
      have hwR := (convex_closedBall (0 : F) R).segment_subset (hgtR x₁) hy₁R hw
      have hl := hlf x₁ hx₁R x₁ hx₁R w hwR (gt x₁) (hgtR x₁)
      rw [sub_self, norm_zero, zero_add] at hl
      have hp := norm_nonneg (fderiv ℝ (fun x ↦ ft x w) x₁ - fderiv ℝ (fun x ↦ ft x (gt x₁)) x₁)
      exact (by linarith : _ ≤ Lf * ‖w - gt x₁‖).trans
        (mul_le_mul_of_nonneg_left (segment_sub_left_norm_le hw) hLf0)
    have hmvt := (convex_segment (gt x₁) (gt x₁ + dgt x₁)).norm_image_sub_le_of_norm_fderiv_le'
      (fun w _ ↦ differentiable_snd_of_contDiff hcd_f x₁ w) hseg_y
      (left_mem_segment ℝ (gt x₁) (gt x₁ + dgt x₁))
      (right_mem_segment ℝ (gt x₁) (gt x₁ + dgt x₁))
    rw [add_sub_cancel_left] at hmvt
    calc
      _ ≤ Lf * ‖dgt x₁‖ * ‖dgt x₁‖ := hmvt
      _ = Lf * ‖dgt x₁‖ ^ 2 := by ring
      _ ≤ Lf * Mh ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdgt_bd 2) hLf0
  have hr₂₂ : ‖fderiv ℝ (fun v ↦ ft x₁ v) (gt x₁) (dgt x₁) -
      fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀) (dgt x₁)‖ ≤ Lf * (1 + Mg) * Mh ^ 2 := by
    rw [← sub_apply]
    have hl := hlf x₁ hx₁R x₀ hx₀R (gt x₁) (hgtR x₁) (gt x₀) (hgtR x₀)
    have hp₁ :=
      norm_nonneg (fderiv ℝ (fun u ↦ ft u (gt x₁)) x₁ - fderiv ℝ (fun u ↦ ft u (gt x₀)) x₀)
    have hsum : ‖x₁ - x₀‖ + ‖gt x₁ - gt x₀‖ ≤ (1 + Mg) * Mh := by
      have hgx : ‖gt x₁ - gt x₀‖ ≤ Mg * Mh :=
        (hg_sub x₁ x₀).trans (by
          rw [show x₁ - x₀ = dx from add_sub_cancel_left x₀ dx]
          exact mul_le_mul_of_nonneg_left hdx_h hMg0)
      rw [show x₁ - x₀ = dx from add_sub_cancel_left x₀ dx]; linarith
    have hfg : ‖fderiv ℝ (fun v ↦ ft x₁ v) (gt x₁) - fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀)‖ ≤
        Lf * (1 + Mg) * Mh := by
      calc
        _ ≤ Lf * (‖x₁ - x₀‖ + ‖gt x₁ - gt x₀‖) := by linarith
        _ ≤ Lf * ((1 + Mg) * Mh) := mul_le_mul_of_nonneg_left hsum hLf0
        _ = Lf * (1 + Mg) * Mh := by ring
    calc
      _ ≤ ‖fderiv ℝ (fun v ↦ ft x₁ v) (gt x₁) - fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀)‖ * ‖dgt x₁‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Lf * (1 + Mg) * Mh) * Mh := mul_le_mul hfg hdgt_bd (norm_nonneg _) (by positivity)
      _ = Lf * (1 + Mg) * Mh ^ 2 := by ring
  have hr₂₃ : ‖fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀) (dgt x₁ - dgt x₀)‖ ≤ Rf * Mh ^ 2 :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hrf x₀ hx₀R (gt x₀) (hgtR x₀)).2 hdgt_sub (norm_nonneg _) hRf0)
  rw [show ft (x₀ + dx) (gt (x₀ + dx) + dgt (x₀ + dx)) - ft x₀ (gt x₀) -
      (fderiv ℝ (fun u ↦ ft u (gt x₀)) x₀ dx +
        fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀) (fderiv ℝ gt x₀ dx) +
        fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀) (dgt x₀)) =
      (ft x₁ (gt x₁) - ft x₀ (gt x₀) -
        (fderiv ℝ (fun u ↦ ft u (gt x₀)) x₀ dx +
          fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀) (fderiv ℝ gt x₀ dx))) +
      (ft x₁ (gt x₁ + dgt x₁) - ft x₁ (gt x₁) - fderiv ℝ (fun v ↦ ft x₁ v) (gt x₁) (dgt x₁)) +
      (fderiv ℝ (fun v ↦ ft x₁ v) (gt x₁) (dgt x₁) -
        fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀) (dgt x₁)) +
      fderiv ℝ (fun v ↦ ft x₀ v) (gt x₀) (dgt x₁ - dgt x₀) by
    dsimp only [x₁]; rw [map_sub]; abel]
  calc
    _ ≤ C₁ * Mh ^ 2 + Lf * Mh ^ 2 + Lf * (1 + Mg) * Mh ^ 2 + Rf * Mh ^ 2 :=
      (norm_add4_le _ _ _ _).trans (add_le_add (add_le_add (add_le_add hr₁ hr₂₁) hr₂₂) hr₂₃)
    _ = (Lf * (1 + Mg) * (1 + Mg) + Rf * Lg + Lf + Lf * (1 + Mg) + Rf) * Mh ^ 2 := by
      dsimp only [C₁]; ring

/-- Pointwise Fréchet differentiability of `caratheodoryNemytskiiLp μ k hf` at `(x, g)` when
`1 ≤ k` and `fderiv ℝ (g.rep t)` is `μ`-uniformly Lipschitz on every bounded ball in `E`. -/
theorem hasFDerivAt_caratheodoryNemytskiiLp_of_locLip {μ : Measure Ω} {k : ℕ} (hk : 1 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k)
    (hg_lip : ∀ R > 0, ∃ Lg : ℝ, ∀ᵐ t ∂μ,
      ∀ x₁ ∈ Metric.closedBall (0 : E) R, ∀ x₂ ∈ Metric.closedBall (0 : E) R,
        ‖fderiv ℝ (g.rep t) x₁ - fderiv ℝ (g.rep t) x₂‖ ≤ Lg * ‖x₁ - x₂‖) :
    HasFDerivAt (caratheodoryNemytskiiLp μ k hf)
      (caratheodoryNemytskiiFDeriv μ hk hf x g) (x, g) := by
  let R : ℝ := ‖x‖ + ‖g‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨Lf₀, hLf⟩ := hf.exists_ae_fderiv_lipschitz_closedBall hR
  obtain ⟨Rf, hRf0, hRf⟩ := hf.exists_ae_norm_fderiv_le_closedBall hR
  obtain ⟨Lg₀, hLg⟩ := hg_lip R hR
  let Lf : ℝ := max Lf₀ 0
  let Lg : ℝ := max Lg₀ 0
  let C : ℝ := Lf * (1 + ‖g‖) * (1 + ‖g‖) + Rf * Lg + Lf + Lf * (1 + ‖g‖) + Rf
  refine hasFDerivAt_of_norm_sub_le_sq (C := C) (by positivity) fun h hh1 ↦ ?_
  let δx : Lp E ⊤ μ := h.1; let δg : CaratheodoryCk μ E F k := h.2
  have hδx_le : ‖δx‖ ≤ ‖h‖ := norm_fst_le h
  have hδg_le : ‖δg‖ ≤ ‖h‖ := norm_snd_le h
  let rem := caratheodoryNemytskiiLp μ k hf ((x, g) + h) -
    caratheodoryNemytskiiLp μ k hf (x, g) - caratheodoryNemytskiiFDeriv μ hk hf x g h
  change ‖rem‖ ≤ C * ‖h‖ ^ 2
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable rem)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound ?_)).trans (ENNReal.toReal_ofReal (by positivity)).le
  filter_upwards [
    Lp.coeFn_sub (caratheodoryNemytskiiLp μ k hf ((x, g) + h) -
      caratheodoryNemytskiiLp μ k hf (x, g)) (caratheodoryNemytskiiFDeriv μ hk hf x g h),
    Lp.coeFn_sub (caratheodoryNemytskiiLp μ k hf ((x, g) + h))
      (caratheodoryNemytskiiLp μ k hf (x, g)),
    coeFn_caratheodoryNemytskiiLp hf (x + δx) (g + δg),
    coeFn_caratheodoryNemytskiiLp hf x g,
    coeFn_caratheodoryNemytskiiFDeriv hk hf x g δx δg,
    Lp.coeFn_add x δx, CaratheodoryCk.rep_add_ae g δg,
    hf.ae_contDiff, g.ae_contDiff_rep, hLf, hRf, hLg,
    ae_norm_lp_top_le x, ae_norm_lp_top_le δx,
    CaratheodoryCk.ae_norm_rep_le g, CaratheodoryCk.ae_norm_fderiv_rep_le hk g,
    CaratheodoryCk.ae_norm_rep_sub_le hk g,
    CaratheodoryCk.ae_norm_rep_le δg, CaratheodoryCk.ae_norm_rep_sub_le hk δg] with
    t hrem₁ hrem₂ hN₁ hN₀ hFD hx_add hg_add hcd_f hcd_g
    hlf hrf hlg hx_bd hδx_bd hg_bd hgx_bd hg_sub hδg_bd hδg_sub
  have hrem_eq : rem t =
      f t (x t + δx t) (g.rep t (x t + δx t) + δg.rep t (x t + δx t)) -
        f t (x t) (g.rep t (x t)) -
        (fderiv ℝ (fun u ↦ f t u (g.rep t (x t))) (x t) (δx t) +
          fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (fderiv ℝ (g.rep t) (x t) (δx t)) +
          fderiv ℝ (fun v ↦ f t (x t) v) (g.rep t (x t)) (δg.rep t (x t))) := by
    rw [hrem₁, Pi.sub_apply, hrem₂, Pi.sub_apply]
    change (caratheodoryNemytskiiLp μ k hf (x + δx, g + δg)) t -
      (caratheodoryNemytskiiLp μ k hf (x, g)) t -
      (caratheodoryNemytskiiFDeriv μ hk hf x g (δx, δg)) t = _
    rw [hN₁, hN₀, hFD, hx_add, Pi.add_apply, hg_add (x t + δx t)]
  rw [hrem_eq]
  refine norm_pointwise_nemytskii_rem_le (le_max_right Lf₀ 0) hRf0 (le_max_right Lg₀ 0)
    (norm_nonneg g) (norm_nonneg h) hcd_f
    ((contDiff_one_iff_fderiv.mp (hcd_g.of_le (by exact_mod_cast hk))).1)
    (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_nonneg g])
    (by rw [Metric.mem_closedBall, dist_zero_right]
        linarith [norm_add_le (x t) (δx t), hδx_le.trans hh1, norm_nonneg g])
    (fun u ↦ by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hg_bd u, norm_nonneg x])
    (by rw [Metric.mem_closedBall, dist_zero_right]
        linarith [norm_add_le (g.rep t (x t + δx t)) (δg.rep t (x t + δx t)),
          hg_bd (x t + δx t), hδg_bd (x t + δx t), hδg_le.trans hh1, norm_nonneg x])
    (fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ ↦ (hlf x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left Lf₀ 0) (by positivity)))
    hrf
    (fun x₁ hx₁ x₂ hx₂ ↦ (hlg x₁ hx₁ x₂ hx₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left Lg₀ 0) (norm_nonneg _)))
    (hgx_bd (x t)) hg_sub (hδx_bd.trans hδx_le) ((hδg_bd _).trans hδg_le) ?_
  calc
    ‖δg.rep t (x t + δx t) - δg.rep t (x t)‖
      ≤ ‖δg‖ * ‖(x t + δx t) - x t‖ := hδg_sub _ _
    _ = ‖δg‖ * ‖δx t‖ := by rw [add_sub_cancel_left]
    _ ≤ ‖h‖ * ‖h‖ := mul_le_mul hδg_le (hδx_bd.trans hδx_le) (norm_nonneg _) (norm_nonneg h)
    _ = ‖h‖ ^ 2 := by ring

end PointwiseDifferentiability

/-! ### 4. Global `C^1` smoothness and locally Lipschitz derivative for `2 ≤ k` -/

section GlobalC1

variable {Ω E F G : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Unconditional Fréchet differentiability of `caratheodoryNemytskiiLp μ k hf` at every
`(x, g) : Lp E ⊤ μ × CaratheodoryCk μ E F k` when `2 ≤ k`. -/
theorem hasFDerivAt_caratheodoryNemytskiiLp {μ : Measure Ω} {k : ℕ} (hk : 2 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) :
    HasFDerivAt (caratheodoryNemytskiiLp μ k hf)
      (caratheodoryNemytskiiFDeriv μ (by omega) hf x g) (x, g) :=
  hasFDerivAt_caratheodoryNemytskiiLp_of_locLip (by omega) hf x g fun _ _ ↦
    ⟨‖g‖, (CaratheodoryCk.ae_norm_fderiv_rep_sub_le hk g).mono fun _ ht x₁ _ x₂ _ ↦ ht x₁ x₂⟩

/-- Global Fréchet differentiability of `caratheodoryNemytskiiLp μ k hf` when `2 ≤ k`. -/
theorem differentiable_caratheodoryNemytskiiLp {μ : Measure Ω} {k : ℕ} (hk : 2 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f) :
    Differentiable ℝ (caratheodoryNemytskiiLp μ k hf) :=
  fun p ↦ (hasFDerivAt_caratheodoryNemytskiiLp hk hf p.1 p.2).differentiableAt

/-- Exact identification of `fderiv ℝ (caratheodoryNemytskiiLp μ k hf) (x, g)` when `2 ≤ k`. -/
@[simp]
theorem fderiv_caratheodoryNemytskiiLp {μ : Measure Ω} {k : ℕ} (hk : 2 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) :
    fderiv ℝ (caratheodoryNemytskiiLp μ k hf) (x, g) =
      caratheodoryNemytskiiFDeriv μ (by omega) hf x g :=
  (hasFDerivAt_caratheodoryNemytskiiLp hk hf x g).fderiv

/-- Partial Fréchet derivative of `x ↦ caratheodoryNemytskiiLp μ k hf (x, g)` when `2 ≤ k`. -/
theorem hasFDerivAt_caratheodoryNemytskiiLp_fst {μ : Measure Ω} {k : ℕ} (hk : 2 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) :
    HasFDerivAt (fun x' ↦ caratheodoryNemytskiiLp μ k hf (x', g))
      ((caratheodoryNemytskiiFDeriv μ (by omega) hf x g).comp
        (ContinuousLinearMap.inl ℝ (Lp E ⊤ μ) (CaratheodoryCk μ E F k))) x := by
  have hin : HasFDerivAt (fun x' ↦ (x', g))
      (ContinuousLinearMap.inl ℝ (Lp E ⊤ μ) (CaratheodoryCk μ E F k)) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) g x)).congr_fderiv
      (by ext v : 1; simp)
  exact (hasFDerivAt_caratheodoryNemytskiiLp hk hf x g).comp x hin

/-- Partial Fréchet derivative of `g ↦ caratheodoryNemytskiiLp μ k hf (x, g)` when `2 ≤ k`. -/
theorem hasFDerivAt_caratheodoryNemytskiiLp_snd {μ : Measure Ω} {k : ℕ} (hk : 2 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f)
    (x : Lp E ⊤ μ) (g : CaratheodoryCk μ E F k) :
    HasFDerivAt (fun g' ↦ caratheodoryNemytskiiLp μ k hf (x, g'))
      ((caratheodoryNemytskiiFDeriv μ (by omega) hf x g).comp
        (ContinuousLinearMap.inr ℝ (Lp E ⊤ μ) (CaratheodoryCk μ E F k))) g :=
  ((hasFDerivAt_caratheodoryNemytskiiLp hk hf x g).comp g
    ((hasFDerivAt_const (𝕜 := ℝ) x g).prodMk (hasFDerivAt_id (𝕜 := ℝ) g))).congr_fderiv
    (by ext; simp)

private lemma norm_three_term_fderiv_diff_le
    {fx₁ fx₂ : E →L[ℝ] G} {fy₁ fy₂ : F →L[ℝ] G} {gx₁ gx₂ : E →L[ℝ] F}
    {dx : E} {dg₁ dg₂ : F} {R Lf Rf dp dh : ℝ}
    (hR : 0 ≤ R) (hLf0 : 0 ≤ Lf) (hRf0 : 0 ≤ Rf) (hdp0 : 0 ≤ dp)
    (hfx_lip : ‖fx₁ - fx₂‖ ≤ Lf * (2 + R) * dp) (hfy_lip : ‖fy₁ - fy₂‖ ≤ Lf * (2 + R) * dp)
    (hfy₁ : ‖fy₁‖ ≤ Rf) (hfy₂ : ‖fy₂‖ ≤ Rf)
    (hgx₁ : ‖gx₁‖ ≤ R) (hgx_diff : ‖gx₁ - gx₂‖ ≤ (R + 1) * dp)
    (hdx : ‖dx‖ ≤ dh) (hdg₂ : ‖dg₂‖ ≤ dh) (hdg_sub : ‖dg₁ - dg₂‖ ≤ dh * dp) :
    ‖(fx₁ dx + fy₁ (gx₁ dx) + fy₁ dg₁) - (fx₂ dx + fy₂ (gx₂ dx) + fy₂ dg₂)‖ ≤
      (Lf * (2 + R) * (2 + R) + Rf * (R + 2)) * dp * dh := by
  have hS₁ : ‖(fx₁ - fx₂) dx‖ ≤ Lf * (2 + R) * dp * dh :=
    ((fx₁ - fx₂).le_opNorm dx).trans (mul_le_mul hfx_lip hdx (norm_nonneg dx) (by positivity))
  have hg₁_dx : ‖gx₁ dx‖ ≤ R * dh :=
    (gx₁.le_opNorm dx).trans (mul_le_mul hgx₁ hdx (norm_nonneg dx) hR)
  have hS₂a : ‖(fy₁ - fy₂) (gx₁ dx)‖ ≤ Lf * (2 + R) * R * dp * dh := by
    calc
      _ ≤ ‖fy₁ - fy₂‖ * ‖gx₁ dx‖ := (fy₁ - fy₂).le_opNorm _
      _ ≤ (Lf * (2 + R) * dp) * (R * dh) :=
        mul_le_mul hfy_lip hg₁_dx (norm_nonneg _) (by positivity)
      _ = Lf * (2 + R) * R * dp * dh := by ring
  have hgx_dx : ‖(gx₁ - gx₂) dx‖ ≤ (R + 1) * dp * dh :=
    ((gx₁ - gx₂).le_opNorm dx).trans (mul_le_mul hgx_diff hdx (norm_nonneg dx) (by positivity))
  have hS₂b : ‖fy₂ ((gx₁ - gx₂) dx)‖ ≤ Rf * (R + 1) * dp * dh := by
    calc
      _ ≤ ‖fy₂‖ * ‖(gx₁ - gx₂) dx‖ := fy₂.le_opNorm _
      _ ≤ Rf * ((R + 1) * dp * dh) := mul_le_mul hfy₂ hgx_dx (norm_nonneg _) hRf0
      _ = Rf * (R + 1) * dp * dh := by ring
  have hS₃a : ‖fy₁ (dg₁ - dg₂)‖ ≤ Rf * dp * dh := by
    calc
      _ ≤ ‖fy₁‖ * ‖dg₁ - dg₂‖ := fy₁.le_opNorm _
      _ ≤ Rf * (dh * dp) := mul_le_mul hfy₁ hdg_sub (norm_nonneg _) hRf0
      _ = Rf * dp * dh := by ring
  have hS₃b : ‖(fy₁ - fy₂) dg₂‖ ≤ Lf * (2 + R) * dp * dh :=
    ((fy₁ - fy₂).le_opNorm dg₂).trans (mul_le_mul hfy_lip hdg₂ (norm_nonneg dg₂) (by positivity))
  rw [show (fx₁ dx + fy₁ (gx₁ dx) + fy₁ dg₁) - (fx₂ dx + fy₂ (gx₂ dx) + fy₂ dg₂) =
      (fx₁ - fx₂) dx + ((fy₁ - fy₂) (gx₁ dx) + fy₂ ((gx₁ - gx₂) dx)) +
        (fy₁ (dg₁ - dg₂) + (fy₁ - fy₂) dg₂) by
    simp only [sub_apply, map_sub]; abel]
  calc
    _ ≤ ‖(fx₁ - fx₂) dx‖ + (‖(fy₁ - fy₂) (gx₁ dx)‖ + ‖fy₂ ((gx₁ - gx₂) dx)‖) +
          (‖fy₁ (dg₁ - dg₂)‖ + ‖(fy₁ - fy₂) dg₂‖) :=
      (norm_add3_le _ _ _).trans (add_le_add (add_le_add le_rfl (norm_add_le _ _))
        (norm_add_le _ _))
    _ ≤ Lf * (2 + R) * dp * dh + (Lf * (2 + R) * R * dp * dh + Rf * (R + 1) * dp * dh) +
          (Rf * dp * dh + Lf * (2 + R) * dp * dh) := by linarith
    _ = (Lf * (2 + R) * (2 + R) + Rf * (R + 2)) * dp * dh := by ring

/-- On every closed ball `Metric.closedBall 0 R` (`R > 0`) in
`Lp E ⊤ μ × CaratheodoryCk μ E F k` with `2 ≤ k`, the Fréchet derivative map
`p ↦ caratheodoryNemytskiiFDeriv μ (by omega) hf p.1 p.2` is `LipschitzOnWith C` for some
`C : ℝ≥0`. -/
theorem exists_lipschitzOnWith_caratheodoryNemytskiiFDeriv {μ : Measure Ω} {k : ℕ} (hk : 2 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0, LipschitzOnWith C
      (fun p : Lp E ⊤ μ × CaratheodoryCk μ E F k ↦
        caratheodoryNemytskiiFDeriv μ (by omega) hf p.1 p.2)
      (Metric.closedBall (0 : Lp E ⊤ μ × CaratheodoryCk μ E F k) R) := by
  have hk₁ : 1 ≤ k := by omega
  obtain ⟨Lf₀, hLf⟩ := hf.exists_ae_fderiv_lipschitz_closedBall hR
  obtain ⟨Rf, hRf0, hRf⟩ := hf.exists_ae_norm_fderiv_le_closedBall hR
  let Lf : ℝ := max Lf₀ 0
  have hLf0 : 0 ≤ Lf := le_max_right Lf₀ 0
  let C_real : ℝ := Lf * (2 + R) * (2 + R) + Rf * (R + 2)
  have hC0 : 0 ≤ C_real := by positivity
  refine ⟨⟨C_real, hC0⟩, LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  change dist (caratheodoryNemytskiiFDeriv μ hk₁ hf p₁.1 p₁.2)
    (caratheodoryNemytskiiFDeriv μ hk₁ hf p₂.1 p₂.2) ≤ C_real * dist p₁ p₂
  rw [dist_eq_norm, dist_eq_norm]
  let x₁ := p₁.1; let g₁ := p₁.2; let x₂ := p₂.1; let g₂ := p₂.2
  have hp₁_norm : ‖p₁‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hp₁
  have hp₂_norm : ‖p₂‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hp₂
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg _)) fun h ↦ ?_
  let δx := h.1; let δg := h.2
  let diffLp := (caratheodoryNemytskiiFDeriv μ hk₁ hf x₁ g₁ -
    caratheodoryNemytskiiFDeriv μ hk₁ hf x₂ g₂) h
  change ‖diffLp‖ ≤ C_real * ‖p₁ - p₂‖ * ‖h‖
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable diffLp)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound ?_)).trans (ENNReal.toReal_ofReal (by positivity)).le
  filter_upwards [
    Lp.coeFn_sub (caratheodoryNemytskiiFDeriv μ hk₁ hf x₁ g₁ h)
      (caratheodoryNemytskiiFDeriv μ hk₁ hf x₂ g₂ h),
    coeFn_caratheodoryNemytskiiFDeriv hk₁ hf x₁ g₁ δx δg,
    coeFn_caratheodoryNemytskiiFDeriv hk₁ hf x₂ g₂ δx δg,
    Lp.coeFn_sub x₁ x₂, ae_norm_lp_top_le (x₁ - x₂),
    ae_norm_lp_top_le x₁, ae_norm_lp_top_le x₂, ae_norm_lp_top_le δx,
    CaratheodoryCk.ae_norm_rep_le g₁, CaratheodoryCk.ae_norm_rep_le g₂,
    CaratheodoryCk.ae_norm_fderiv_rep_le hk₁ g₁, CaratheodoryCk.ae_norm_rep_sub_le hk₁ g₁,
    CaratheodoryCk.ae_norm_fderiv_rep_sub_le hk g₁, CaratheodoryCk.rep_sub_ae g₁ g₂,
    CaratheodoryCk.ae_norm_rep_le (g₁ - g₂), CaratheodoryCk.ae_norm_fderiv_rep_le hk₁ (g₁ - g₂),
    g₁.ae_contDiff_rep, g₂.ae_contDiff_rep,
    CaratheodoryCk.ae_norm_rep_le δg, CaratheodoryCk.ae_norm_rep_sub_le hk₁ δg,
    hLf, hRf] with
    t hsub hFD₁ hFD₂ hx_sub hx_sub_bd hx₁_t hx₂_t hδx_t
    hg₁_bd hg₂_bd hg₁x_bd hg₁_sub hg₁x_sub hg_rep_sub hg_diff_bd hgx_diff_bd
    hcd_g₁ hcd_g₂ hδg_bd hδg_sub hlf hrf
  let u₁ := x₁ t; let u₂ := x₂ t; let y₁ := g₁.rep t u₁; let y₂ := g₂.rep t u₂
  have hu_diff : ‖u₁ - u₂‖ ≤ ‖p₁ - p₂‖ := by
    have heq : (x₁ - x₂) t = u₁ - u₂ := by rw [hx_sub, Pi.sub_apply]
    exact (heq ▸ hx_sub_bd).trans (norm_fst_le (p₁ - p₂))
  have hu₁R : u₁ ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx₁_t.trans ((norm_fst_le p₁).trans hp₁_norm)
  have hu₂R : u₂ ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx₂_t.trans ((norm_fst_le p₂).trans hp₂_norm)
  have hy₁R : y₁ ∈ Metric.closedBall (0 : F) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hg₁_bd u₁).trans ((norm_snd_le p₁).trans hp₁_norm)
  have hy₂R : y₂ ∈ Metric.closedBall (0 : F) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hg₂_bd u₂).trans ((norm_snd_le p₂).trans hp₂_norm)
  have hy_diff : ‖y₁ - y₂‖ ≤ (R + 1) * ‖p₁ - p₂‖ := by
    have h₁ := (hg₁_sub u₁ u₂).trans
      (mul_le_mul ((norm_snd_le p₁).trans hp₁_norm) hu_diff (norm_nonneg _) hR.le)
    have h₂ : ‖g₁.rep t u₂ - g₂.rep t u₂‖ ≤ ‖p₁ - p₂‖ := by
      rw [← hg_rep_sub u₂]; exact (hg_diff_bd u₂).trans (norm_snd_le (p₁ - p₂))
    rw [show y₁ - y₂ = (g₁.rep t u₁ - g₁.rep t u₂) + (g₁.rep t u₂ - g₂.rep t u₂) by abel]
    exact (norm_add_le _ _).trans (by linarith)
  have hsum_uy : ‖u₁ - u₂‖ + ‖y₁ - y₂‖ ≤ (2 + R) * ‖p₁ - p₂‖ := by linarith
  have hfg_lip : ‖fderiv ℝ (fun u ↦ f t u y₁) u₁ - fderiv ℝ (fun u ↦ f t u y₂) u₂‖ +
      ‖fderiv ℝ (fun v ↦ f t u₁ v) y₁ - fderiv ℝ (fun v ↦ f t u₂ v) y₂‖ ≤
      Lf * (2 + R) * ‖p₁ - p₂‖ := by
    calc
      _ ≤ Lf₀ * (‖u₁ - u₂‖ + ‖y₁ - y₂‖) := hlf u₁ hu₁R u₂ hu₂R y₁ hy₁R y₂ hy₂R
      _ ≤ Lf * (‖u₁ - u₂‖ + ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_right (le_max_left Lf₀ 0) (by positivity)
      _ ≤ Lf * ((2 + R) * ‖p₁ - p₂‖) := mul_le_mul_of_nonneg_left hsum_uy hLf0
      _ = Lf * (2 + R) * ‖p₁ - p₂‖ := by ring
  have hgx_diff : ‖fderiv ℝ (g₁.rep t) u₁ - fderiv ℝ (g₂.rep t) u₂‖ ≤ (R + 1) * ‖p₁ - p₂‖ := by
    have h₁ := (hg₁x_sub u₁ u₂).trans
      (mul_le_mul ((norm_snd_le p₁).trans hp₁_norm) hu_diff (norm_nonneg _) hR.le)
    have hd₁ := (contDiff_one_iff_fderiv.mp (hcd_g₁.of_le (by exact_mod_cast hk₁))).1 u₂
    have hd₂ := (contDiff_one_iff_fderiv.mp (hcd_g₂.of_le (by exact_mod_cast hk₁))).1 u₂
    have h₂ : ‖fderiv ℝ (g₁.rep t) u₂ - fderiv ℝ (g₂.rep t) u₂‖ ≤ ‖p₁ - p₂‖ := by
      rw [← fderiv_sub hd₁ hd₂, ← show (g₁ - g₂).rep t = g₁.rep t - g₂.rep t from funext hg_rep_sub]
      exact (hgx_diff_bd u₂).trans (norm_snd_le (p₁ - p₂))
    rw [show fderiv ℝ (g₁.rep t) u₁ - fderiv ℝ (g₂.rep t) u₂ =
        (fderiv ℝ (g₁.rep t) u₁ - fderiv ℝ (g₁.rep t) u₂) +
        (fderiv ℝ (g₁.rep t) u₂ - fderiv ℝ (g₂.rep t) u₂) by abel]
    exact (norm_add_le _ _).trans (by linarith)
  have hdiff_eq : diffLp t =
      (fderiv ℝ (fun u ↦ f t u y₁) u₁ (δx t) +
        fderiv ℝ (fun v ↦ f t u₁ v) y₁ (fderiv ℝ (g₁.rep t) u₁ (δx t)) +
        fderiv ℝ (fun v ↦ f t u₁ v) y₁ (δg.rep t u₁)) -
      (fderiv ℝ (fun u ↦ f t u y₂) u₂ (δx t) +
        fderiv ℝ (fun v ↦ f t u₂ v) y₂ (fderiv ℝ (g₂.rep t) u₂ (δx t)) +
        fderiv ℝ (fun v ↦ f t u₂ v) y₂ (δg.rep t u₂)) := by
    change ((caratheodoryNemytskiiFDeriv μ hk₁ hf x₁ g₁ -
      caratheodoryNemytskiiFDeriv μ hk₁ hf x₂ g₂) h) t = _
    rw [sub_apply, hsub, Pi.sub_apply]
    change (caratheodoryNemytskiiFDeriv μ hk₁ hf x₁ g₁ (δx, δg)) t -
      (caratheodoryNemytskiiFDeriv μ hk₁ hf x₂ g₂ (δx, δg)) t = _
    rw [hFD₁, hFD₂]
  rw [hdiff_eq]
  exact norm_three_term_fderiv_diff_le hR.le hLf0 hRf0 (norm_nonneg _)
    (by linarith [norm_nonneg (fderiv ℝ (fun v ↦ f t u₁ v) y₁ - fderiv ℝ (fun v ↦ f t u₂ v) y₂)])
    (by linarith [norm_nonneg (fderiv ℝ (fun u ↦ f t u y₁) u₁ - fderiv ℝ (fun u ↦ f t u y₂) u₂)])
    (hrf u₁ hu₁R y₁ hy₁R).2 (hrf u₂ hu₂R y₂ hy₂R).2
    ((hg₁x_bd u₁).trans ((norm_snd_le p₁).trans hp₁_norm)) hgx_diff
    (hδx_t.trans (norm_fst_le h)) ((hδg_bd u₂).trans (norm_snd_le h))
    ((hδg_sub u₁ u₂).trans (mul_le_mul (norm_snd_le h) hu_diff (norm_nonneg _) (norm_nonneg h)))

/-- Local Lipschitz continuity of `p ↦ caratheodoryNemytskiiFDeriv μ (by omega) hf p.1 p.2` on the
entire product space `Lp E ⊤ μ × CaratheodoryCk μ E F k` when `2 ≤ k`. -/
theorem locallyLipschitz_caratheodoryNemytskiiFDeriv {μ : Measure Ω} {k : ℕ} (hk : 2 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f) :
    LocallyLipschitz (fun p : Lp E ⊤ μ × CaratheodoryCk μ E F k ↦
      caratheodoryNemytskiiFDeriv μ (by omega) hf p.1 p.2) := fun p₀ ↦ by
  obtain ⟨C, hC⟩ :=
    exists_lipschitzOnWith_caratheodoryNemytskiiFDeriv hk hf (R := ‖p₀‖ + 1) (by positivity)
  refine ⟨C, Metric.closedBall 0 (‖p₀‖ + 1), ?_, hC⟩
  refine mem_of_superset (Metric.ball_mem_nhds p₀ zero_lt_one) fun p hp ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hp_lt : ‖p - p₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hp
  linarith [norm_le_insert' p p₀]

/-- Continuity of `p ↦ caratheodoryNemytskiiFDeriv μ (by omega) hf p.1 p.2` when `2 ≤ k`. -/
theorem continuous_caratheodoryNemytskiiFDeriv {μ : Measure Ω} {k : ℕ} (hk : 2 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f) :
    Continuous (fun p : Lp E ⊤ μ × CaratheodoryCk μ E F k ↦
      caratheodoryNemytskiiFDeriv μ (by omega) hf p.1 p.2) :=
  (locallyLipschitz_caratheodoryNemytskiiFDeriv hk hf).continuous

/-- Global `C^1` Fréchet smoothness of `caratheodoryNemytskiiLp μ k hf` on
`Lp E ⊤ μ × CaratheodoryCk μ E F k` when `2 ≤ k`. -/
theorem contDiff_one_caratheodoryNemytskiiLp {μ : Measure Ω} {k : ℕ} (hk : 2 ≤ k)
    {f : Ω → E → F → G} (hf : IsCaratheodoryC1LocLip μ f) :
    ContDiff ℝ 1 (caratheodoryNemytskiiLp μ k hf) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_caratheodoryNemytskiiLp hk hf, ?_⟩
  rw [show fderiv ℝ (caratheodoryNemytskiiLp μ k hf) =
      fun p : Lp E ⊤ μ × CaratheodoryCk μ E F k ↦
        caratheodoryNemytskiiFDeriv μ (by omega) hf p.1 p.2 from
    funext fun p ↦ fderiv_caratheodoryNemytskiiLp hk hf p.1 p.2]
  exact continuous_caratheodoryNemytskiiFDeriv hk hf

end GlobalC1

/-! ### 5. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Concrete bilinear superposition kernel `mulKernelWitness t x y = x * y` on `ℝ × ℝ`
(locally Lipschitz `C^∞`, yet not globally Lipschitz on `ℝ × ℝ`). -/
@[expose]
def mulKernelWitness (_t x y : ℝ) : ℝ := x * y

theorem mulKernelWitness_def (t x y : ℝ) : mulKernelWitness t x y = x * y := rfl

@[simp, grind =]
theorem mulKernelWitness_apply (t x y : ℝ) : mulKernelWitness t x y = x * y := rfl

/-- `mulKernelWitness` satisfies `IsCaratheodoryC1LocLip` over every measure space `(Ω, μ)`. -/
theorem isCaratheodoryC1LocLip_mulKernelWitness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    IsCaratheodoryC1LocLip μ (fun (_ : Ω) (x y : ℝ) ↦ x * y) := by
  have hfx : ∀ x y : ℝ, fderiv ℝ (fun u : ℝ ↦ u * y) x = y • ContinuousLinearMap.id ℝ ℝ :=
    fun x y ↦ (((hasFDerivAt_id (𝕜 := ℝ) x).mul_const y).congr_fderiv (by ext; simp)).fderiv
  have hfy : ∀ x y : ℝ, fderiv ℝ (fun v : ℝ ↦ x * v) y = x • ContinuousLinearMap.id ℝ ℝ :=
    fun x y ↦ ((hasFDerivAt_id (𝕜 := ℝ) y).const_mul x).fderiv
  refine ⟨by simp, ae_of_all μ fun _ ↦ contDiff_fst.mul contDiff_snd,
    fun _ _ ↦ aestronglyMeasurable_const, ⟨0, ae_of_all μ fun _ ↦ by rw [hfx, hfy]; simp⟩,
    fun _ _ ↦ ⟨1, ae_of_all μ fun _ x₁ _ x₂ _ y₁ _ y₂ _ ↦ ?_⟩⟩
  rw [hfx x₁ y₁, hfx x₂ y₂, hfy x₁ y₁, hfy x₂ y₂, ← sub_smul, ← sub_smul,
    norm_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, mul_one, one_mul, add_comm]

private lemma ae_neBot_volume_restrict_Ioo :
    (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
  ae_neBot.mpr fun h0 ↦ by
    have hm : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 0)).ne' hm

/-- Nontriviality of the product domain
`Lp ℝ ⊤ (volume.restrict (Ioo 0 1)) × CaratheodoryCk (volume.restrict (Ioo 0 1)) ℝ ℝ 2`. -/
theorem nontrivial_lp_prod_caratheodoryCk_unitInterval :
    Nontrivial (Lp ℝ ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) ×
      CaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) ℝ ℝ 2) :=
  ⟨(0, indicatorSinCk), (0, 0), fun h ↦ indicatorSinCk_ne_zero (Prod.mk.inj h).2⟩

/-- Active `C^1` witness and non-zero Fréchet derivative evaluation for `mulKernelWitness` on
`volume.restrict (Ioo (0 : ℝ) 1)`. -/
theorem contDiff_one_and_fderiv_ne_zero_mulKernelWitness :
    let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
    let hf := isCaratheodoryC1LocLip_mulKernelWitness μ₀
    ContDiff ℝ 1 (caratheodoryNemytskiiLp μ₀ 2 hf) ∧
      ∃ (x : Lp ℝ ⊤ μ₀) (g : CaratheodoryCk μ₀ ℝ ℝ 2),
        caratheodoryNemytskiiFDeriv μ₀ (by decide) hf x g (x, g) ≠ 0 := by
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let hf := isCaratheodoryC1LocLip_mulKernelWitness μ₀
  refine ⟨contDiff_one_caratheodoryNemytskiiLp (by decide) hf, ?_⟩
  let x₁ : Lp ℝ ⊤ μ₀ := (memLp_top_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let g₁ : CaratheodoryCk μ₀ ℝ ℝ 2 := CaratheodoryCk.constX ℝ 2 x₁
  refine ⟨x₁, g₁, fun hzero ↦ ?_⟩
  have hne : (ae μ₀).NeBot := ae_neBot_volume_restrict_Ioo
  have hae : ∀ᵐ t ∂μ₀, (2 : ℝ) = 0 := by
    filter_upwards [coeFn_caratheodoryNemytskiiFDeriv (by decide) hf x₁ g₁ x₁ g₁,
      Lp.coeFn_zero ℝ ⊤ μ₀, (memLp_top_const (1 : ℝ)).coeFn_toLp (μ := μ₀),
      CaratheodoryCk.rep_constX_ae ℝ 2 x₁] with t hFD h0 hx₁ hg₁
    have hlhs : (caratheodoryNemytskiiFDeriv μ₀ (by decide) hf x₁ g₁ (x₁, g₁)) t = 0 := by
      rw [hzero, h0, Pi.zero_apply]
    have hg_fn : g₁.rep t = fun _ : ℝ ↦ (1 : ℝ) := funext fun u ↦ (hg₁ u).trans hx₁
    have hfx1 : fderiv ℝ (fun u : ℝ ↦ u * (1 : ℝ)) 1 1 = 1 := by simp
    have hfy1 : fderiv ℝ (fun v : ℝ ↦ (1 : ℝ) * v) 1 1 = 1 := by simp
    rw [hFD, hx₁, hg_fn] at hlhs
    simp only [fderiv_const_apply, zero_apply, map_zero, add_zero, hfx1, hfy1] at hlhs
    norm_num at hlhs
  exact (by norm_num : (2 : ℝ) ≠ 0) hae.exists.choose_spec

/-- Non-smooth Lipschitz kernel `absKernelWitness t x y = |x|`, failing `C^1` regularity at `0`. -/
@[expose]
def absKernelWitness (_t x _y : ℝ) : ℝ := |x|

theorem absKernelWitness_def (t x y : ℝ) : absKernelWitness t x y = |x| := rfl

@[simp, grind =]
theorem absKernelWitness_apply (t x y : ℝ) : absKernelWitness t x y = |x| := rfl

private lemma not_differentiableAt_abs_zero_aux : ¬ DifferentiableAt ℝ abs (0 : ℝ) := by
  intro hd
  let L := fderiv ℝ abs (0 : ℝ)
  have ho := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd.hasFDerivAt) (c := 1 / 2) (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ho
  have hp := hball (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  have hn := hball (y := -(δ / 2))
    (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
  simp only [zero_add, abs_zero, sub_zero, Real.norm_eq_abs, abs_neg, map_neg,
    abs_of_pos (half_pos hδ)] at hp hn
  linarith [(abs_le.mp hp).2, (abs_le.mp hn).2]

/-- `absKernelWitness` is bounded at `(0, 0)`, strongly measurable in `t`, and globally Lipschitz in
`(x, y)`, yet fails `IsCaratheodoryC1LocLip` on `volume.restrict (Ioo (0 : ℝ) 1)`. -/
theorem not_isCaratheodoryC1LocLip_absKernelWitness :
    ¬ IsCaratheodoryC1LocLip (volume.restrict (Ioo (0 : ℝ) 1)) absKernelWitness := fun hf ↦ by
  have hne := ae_neBot_volume_restrict_Ioo
  obtain ⟨_, ht⟩ := hf.ae_contDiff.exists
  exact not_differentiableAt_abs_zero_aux (differentiable_fst_of_contDiff ht 0 0)

/-- Smooth spatially constant kernel `invTimeKernelWitness t x y = t⁻¹`, failing `L^∞` boundedness
at `(0, 0)` on `(0, 1)`. -/
@[expose]
noncomputable def invTimeKernelWitness (t _x _y : ℝ) : ℝ := t⁻¹

theorem invTimeKernelWitness_def (t x y : ℝ) : invTimeKernelWitness t x y = t⁻¹ := rfl

@[simp, grind =]
theorem invTimeKernelWitness_apply (t x y : ℝ) : invTimeKernelWitness t x y = t⁻¹ := rfl

/-- `invTimeKernelWitness` is `C^∞` (constant) in `(x, y)` with identically zero spatial
derivatives and measurable in `t`, yet fails `IsCaratheodoryC1LocLip` on
`volume.restrict (Ioo (0 : ℝ) 1)`. -/
theorem not_isCaratheodoryC1LocLip_invTimeKernelWitness :
    ¬ IsCaratheodoryC1LocLip (volume.restrict (Ioo (0 : ℝ) 1)) invTimeKernelWitness := by
  intro hf
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  let f₀ : Lp ℝ ⊤ μ₀ := hf.memLp_zero_zero.toLp (fun t ↦ invTimeKernelWitness t 0 0)
  have hae : ∀ᵐ t : ℝ ∂μ₀, ‖t⁻¹‖ ≤ ‖f₀‖ := by
    filter_upwards [hf.memLp_zero_zero.coeFn_toLp, ae_norm_lp_top_le f₀] with t ht hbd
    rwa [← invTimeKernelWitness_apply t 0 0, ← ht]
  let δ : ℝ := min (1 / 2) ((‖f₀‖ + 1)⁻¹)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (inv_pos.mpr (by positivity))
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsub : Ioo (0 : ℝ) δ ⊆ {t : ℝ | ¬ ‖t⁻¹‖ ≤ ‖f₀‖} := fun t ht hbd ↦ by
    have ht_inv : ‖f₀‖ + 1 < t⁻¹ :=
      (lt_inv_comm₀ ht.1 (by positivity)).mp (ht.2.trans_le (min_le_right _ _))
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)] at hbd
    linarith
  have hnull : μ₀ (Ioo (0 : ℝ) δ) = 0 := measure_mono_null hsub (ae_iff.mp hae)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hδ_lt1.le), Real.volume_Ioo,
    sub_zero] at hnull
  exact (ENNReal.ofReal_pos.mpr hδ_pos).ne' hnull

end Witnesses

end MeasureTheory
