/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedHardy.Basic
public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.Complex.WeightedHardy.Kacnelson
import PaperLib.Analysis.Fourier.HardyComposition
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Composition Operators and Multipliers on Weighted Hardy Spaces

This module develops holomorphic disc self-maps, Möbius disc automorphisms, origin-fixing
factorizations, composition operators $C_\varphi$, pointwise multipliers $M_w$, and conditional
$(w, \varphi)$-multipliers $M_{w,\varphi} f = w \cdot (f \circ \varphi)$ on weighted Hardy Hilbert
spaces `Complex.WeightedHardySpace β` ($H^2(\beta)$).

## Main declarations

* `Complex.IsDiscSelfMap`, `Complex.IsNonconstantDiscSymbol`, `Complex.discAutMap`,
  `Complex.originFactor`: holomorphic self-maps of `Metric.ball (0 : ℂ) 1`, nonconstant symbols,
  Möbius disc automorphisms $T_a(z) = (a + z)/(1 + \overline{a} z) = b_{-a}(z)$, and
  canonical origin-fixing factorization $\varphi = T_{\varphi(0)} \circ \psi$ with $\psi(0) = 0$.
* `Complex.MapsToWeightedHardy`, `Complex.WeightedHardySpace.compositionCLM`,
  `Complex.WeightedHardySpace.discAutCompositionEquiv`: Closed Graph
  construction of bounded composition operators $C_\varphi$ on $H^2(\beta)$, constant/identity/
  functorial/rotation/automorphism properties, reproducing-kernel adjoint $C_\varphi^* K_z =
  K_{\varphi(z)}$, monomial matrix entries, and lower-triangularity when $\varphi(0) = 0$.
* `Complex.WeightedHardySpace.mapsToWeightedHardy_const_one`,
  `Complex.WeightedHardySpace.mapsToWeightedHardy_of_antitone_of_map_zero`,
  `Complex.IsEssentiallyDecreasing.mapsToWeightedHardy_of_map_zero`: Littlewood subordination on
  $H^2 = H^2(1)$ and Kacnel'son's origin-fixing contraction and essential-decreasingness bounds.
* `Complex.IsWeightedMultiplier`, `Complex.WeightedHardySpace.multiplierCLM`,
  `Complex.WeightedHardySpace.multiplierToHInfty`,
  `Complex.IsEssentiallyDecreasing.isWeightedMultiplier_iff_isBoundedHolomorphicOn`: Closed Graph
  pointwise multipliers $M_w$, reproducing-kernel eigenfunction adjoint, $H^\infty(\mathbb{D})$
  embedding, and Kacnel'son converse for bounded holomorphic symbols under essential
  decreasingness.
* `Complex.IsConditionalMultiplier`, `Complex.WeightedHardySpace.conditionalMultiplierCLM`,
  `Complex.IsEssentiallyDecreasing.isConditionalMultiplier_of_map_zero`: Closed Graph conditional
  $(w, \varphi)$-multipliers, kernel-ratio norm lower bound, lower-triangularity at $\varphi(0)=0$,
  and Kacnel'son lifting from $H^2(1)$ to $H^2(\beta)$ for origin-fixing symbols.

## References

* J. H. Shapiro, *Composition Operators and Classical Function Theory*, Springer (1993).
* K. Zhu, *Operator Theory in Function Spaces*, AMS (2007).
* B. D. MacCluer, J. H. Shapiro, *Angular Derivatives and Compact Composition Operators on the
  Hardy and Bergman Spaces*, Canad. J. Math. 38 (1986), 878–906.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Complex

/-! ### Section 1: Holomorphic Disc Self-Maps, Nonconstant Symbols, and Möbius Automorphisms -/

/-- A map `φ : ℂ → ℂ` is a *holomorphic disc self-map* if it is complex-differentiable on
`Metric.ball (0 : ℂ) 1` and maps `Metric.ball (0 : ℂ) 1` into itself. -/
@[expose] def IsDiscSelfMap (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
    Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)

theorem isDiscSelfMap_def (φ : ℂ → ℂ) :
    IsDiscSelfMap φ = (DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) := rfl

@[simp, grind =] theorem isDiscSelfMap_iff {φ : ℂ → ℂ} :
    IsDiscSelfMap φ ↔ DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := Iff.rfl

/-- Analyticity on neighborhoods of `Metric.ball (0 : ℂ) 1` for a holomorphic disc self-map. -/
theorem IsDiscSelfMap.analyticOnNhd {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) 1) := hφ.1.analyticOnNhd isOpen_ball

/-- Every holomorphic disc self-map satisfies `‖φ 0‖ < 1`. -/
theorem IsDiscSelfMap.norm_apply_zero_lt_one {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) : ‖φ 0‖ < 1 :=
  mem_ball_zero_iff.mp (hφ.2 (mem_ball_self zero_lt_one))

/-- The identity map is a holomorphic disc self-map. -/
theorem isDiscSelfMap_id : IsDiscSelfMap id := ⟨differentiableOn_id, mapsTo_id _⟩

/-- Any map agreeing on `Metric.ball (0 : ℂ) 1` with `c ∈ Metric.ball (0 : ℂ) 1` is a disc
self-map. -/
theorem isDiscSelfMap_of_eqOn_const {φ : ℂ → ℂ} {c : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1)
    (hφ : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c) : IsDiscSelfMap φ :=
  ⟨(differentiableOn_const c).congr hφ, fun z hz ↦ (hφ z hz).symm ▸ hc⟩

/-- Constant map into `Metric.ball (0 : ℂ) 1` is a holomorphic disc self-map. -/
theorem isDiscSelfMap_const {c : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1) :
    IsDiscSelfMap (fun _ : ℂ ↦ c) := isDiscSelfMap_of_eqOn_const hc fun _ _ ↦ rfl

/-- Negative witness: the constant boundary map `z ↦ 1` is not a disc self-map. -/
theorem not_isDiscSelfMap_const_one : ¬ IsDiscSelfMap (fun _ : ℂ ↦ (1 : ℂ)) := fun h ↦ by
  have h0 := mem_ball_zero_iff.mp (h.2 (mem_ball_self zero_lt_one)); norm_num at h0

/-- Composition of holomorphic disc self-maps is a holomorphic disc self-map. -/
theorem IsDiscSelfMap.comp {φ ψ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hψ : IsDiscSelfMap ψ) :
    IsDiscSelfMap (φ ∘ ψ) := ⟨hφ.1.comp hψ.1 hψ.2, hφ.2.comp hψ.2⟩

/-- Congruence of `IsDiscSelfMap` under equality on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscSelfMap.congr {φ₁ φ₂ : ℂ → ℂ} (hφ₁ : IsDiscSelfMap φ₁)
    (heq : Set.EqOn φ₁ φ₂ (Metric.ball (0 : ℂ) 1)) : IsDiscSelfMap φ₂ :=
  ⟨hφ₁.1.congr heq.symm, fun _ hz ↦ heq hz ▸ hφ₁.2 hz⟩

/-- Unit-circle rotation `z ↦ u * z` (`u : Circle`) is a holomorphic disc self-map. -/
theorem isDiscSelfMap_rotation (u : Circle) : IsDiscSelfMap (fun z : ℂ ↦ (u : ℂ) * z) :=
  ⟨differentiableOn_id.const_mul (u : ℂ), fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]; exact mem_ball_zero_iff.mp hz⟩

/-- A *nonconstant disc symbol* is a holomorphic self-map `φ` of `Metric.ball (0 : ℂ) 1` taking at
least one value on `Metric.ball (0 : ℂ) 1` distinct from `φ 0`. -/
@[expose] def IsNonconstantDiscSymbol (φ : ℂ → ℂ) : Prop :=
  IsDiscSelfMap φ ∧ ∃ z ∈ Metric.ball (0 : ℂ) 1, φ z ≠ φ 0

theorem isNonconstantDiscSymbol_def (φ : ℂ → ℂ) :
    IsNonconstantDiscSymbol φ = (IsDiscSelfMap φ ∧ ∃ z ∈ Metric.ball (0 : ℂ) 1, φ z ≠ φ 0) := rfl

@[simp, grind =] theorem isNonconstantDiscSymbol_iff {φ : ℂ → ℂ} :
    IsNonconstantDiscSymbol φ ↔ IsDiscSelfMap φ ∧ ∃ z ∈ Metric.ball (0 : ℂ) 1, φ z ≠ φ 0 :=
  Iff.rfl

/-- Positive witness: `id` is a nonconstant disc symbol. -/
theorem isNonconstantDiscSymbol_id : IsNonconstantDiscSymbol id :=
  ⟨isDiscSelfMap_id, (1 / 2 : ℂ), by simp; norm_num, by norm_num⟩

/-- Negative witness: no constant map is a nonconstant disc symbol. -/
theorem not_isNonconstantDiscSymbol_const (c : ℂ) :
    ¬ IsNonconstantDiscSymbol (fun _ : ℂ ↦ c) := by simp [IsNonconstantDiscSymbol]

/-- Congruence of `IsNonconstantDiscSymbol` under equality on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNonconstantDiscSymbol.congr {φ₁ φ₂ : ℂ → ℂ} (hφ₁ : IsNonconstantDiscSymbol φ₁)
    (heq : Set.EqOn φ₁ φ₂ (Metric.ball (0 : ℂ) 1)) : IsNonconstantDiscSymbol φ₂ := by
  obtain ⟨hs, z, hz, hne⟩ := hφ₁
  exact ⟨hs.congr heq, z, hz, by rwa [← heq hz, ← heq (mem_ball_self zero_lt_one)]⟩

/-- The Möbius disc automorphism `discAutMap a z = (a + z) / (1 + conj a * z) =
Complex.blaschkeFactor (-a) z`. -/
@[expose] def discAutMap (a z : ℂ) : ℂ := blaschkeFactor (-a) z

theorem discAutMap_def (a z : ℂ) : discAutMap a z = (a + z) / (1 + starRingEnd ℂ a * z) := by
  rw [discAutMap, blaschkeFactor_def, map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add,
    add_comm a z]

@[simp, grind =] theorem discAutMap_zero_left (z : ℂ) : discAutMap 0 z = z := by simp [discAutMap]

@[simp, grind =] theorem discAutMap_apply_zero (a : ℂ) : discAutMap a 0 = a := by simp [discAutMap]

@[simp] theorem discAutMap_apply_neg_self (a : ℂ) : discAutMap a (-a) = 0 := by simp [discAutMap]

/-- Identification of `discAutMap a z` with `blaschkeFactor (-a) z`. -/
theorem discAutMap_eq_blaschkeFactor_neg (a z : ℂ) : discAutMap a z = blaschkeFactor (-a) z := rfl

/-- When `‖a‖ < 1`, `discAutMap a` is analytic on neighborhoods of `Metric.closedBall (0 : ℂ) 1`. -/
theorem analyticOnNhd_discAutMap_closedBall {a : ℂ} (ha : ‖a‖ < 1) :
    AnalyticOnNhd ℂ (discAutMap a) (Metric.closedBall (0 : ℂ) 1) :=
  analyticOnNhd_blaschkeFactor_closedBall (by simpa using ha)

/-- Inverse law `discAutMap (-a) (discAutMap a z) = z` on `Metric.ball (0 : ℂ) 1`. -/
theorem discAutMap_neg_discAutMap {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    discAutMap (-a) (discAutMap a z) = z := by
  simpa [discAutMap] using
    blaschkeFactor_comp_neg (a := a) ha (ball_subset_closedBall hz)

/-- Symmetric involution `discAutMap a (discAutMap (-a) z) = z` on `Metric.ball (0 : ℂ) 1`. -/
theorem discAutMap_discAutMap_neg {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    discAutMap a (discAutMap (-a) z) = z := by
  simpa [discAutMap] using
    blaschkeFactor_neg_comp (a := a) ha (ball_subset_closedBall hz)

/-- For `‖a‖ < 1`, `discAutMap a` is a holomorphic disc self-map. -/
theorem isDiscSelfMap_discAutMap {a : ℂ} (ha : ‖a‖ < 1) : IsDiscSelfMap (discAutMap a) :=
  ⟨differentiableOn_blaschkeFactor_ball (by simpa using ha),
   mapsTo_ball_blaschkeFactor (by simpa using ha)⟩

/-- For `‖a‖ < 1`, `discAutMap a` is a nonconstant disc symbol. -/
theorem isNonconstantDiscSymbol_discAutMap {a : ℂ} (ha : ‖a‖ < 1) :
    IsNonconstantDiscSymbol (discAutMap a) := by
  refine ⟨isDiscSelfMap_discAutMap ha, ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; exact ⟨1 / 2, by simp; norm_num, by simp⟩
  · exact ⟨-a, by simpa using ha, by simp [Ne.symm ha0]⟩

/-- The canonical origin-fixing factor `originFactor φ z = discAutMap (-φ 0) (φ z)` of a map `φ`. -/
@[expose] def originFactor (φ : ℂ → ℂ) (z : ℂ) : ℂ := discAutMap (-φ 0) (φ z)

theorem originFactor_def (φ : ℂ → ℂ) (z : ℂ) : originFactor φ z = discAutMap (-φ 0) (φ z) := rfl

@[simp, grind =] theorem originFactor_apply (φ : ℂ → ℂ) (z : ℂ) :
    originFactor φ z = discAutMap (-φ 0) (φ z) := rfl

theorem originFactor_zero (φ : ℂ → ℂ) : originFactor φ 0 = 0 := by
  simp [originFactor, discAutMap]

/-- For any holomorphic disc self-map `φ`, `originFactor φ` is a holomorphic disc self-map. -/
theorem IsDiscSelfMap.originFactor {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    IsDiscSelfMap (Complex.originFactor φ) :=
  (isDiscSelfMap_discAutMap (by simpa using hφ.norm_apply_zero_lt_one)).comp hφ

/-- Canonical origin-fixing factorization `φ z = discAutMap (φ 0) (originFactor φ z)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscSelfMap.eq_discAutMap_originFactor {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    φ z = discAutMap (φ 0) (Complex.originFactor φ z) :=
  (discAutMap_discAutMap_neg hφ.norm_apply_zero_lt_one (hφ.2 hz)).symm

/-- Nonconstancy is preserved by the origin-fixing factorization. -/
theorem IsDiscSelfMap.isNonconstantDiscSymbol_originFactor_iff {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    IsNonconstantDiscSymbol (Complex.originFactor φ) ↔ IsNonconstantDiscSymbol φ := by
  refine ⟨fun ⟨_, z, hz, hne⟩ ↦ ⟨hφ, z, hz, fun heq ↦ hne ?_⟩,
    fun ⟨_, z, hz, hne⟩ ↦ ⟨hφ.originFactor, z, hz, fun heq ↦ hne ?_⟩⟩
  · rw [originFactor_apply, originFactor_apply, heq]
  · rw [hφ.eq_discAutMap_originFactor hz, heq, originFactor_zero, discAutMap_apply_zero]

/-! ### Section 2: Composition Operators on `WeightedHardySpace β` -/

/-- `MapsToWeightedHardy β φ` asserts that precomposition with `φ` maps `WeightedHardySpace β`
into itself on `Metric.ball (0 : ℂ) 1`. -/
@[expose] def MapsToWeightedHardy (β : ℕ → ℝ) [IsDiscWeight β] (φ : ℂ → ℂ) : Prop :=
  ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β, Set.EqOn g (f ∘ φ) (Metric.ball (0 : ℂ) 1)

theorem mapsToWeightedHardy_def (β : ℕ → ℝ) [IsDiscWeight β] (φ : ℂ → ℂ) :
    MapsToWeightedHardy β φ = (∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
      Set.EqOn g (f ∘ φ) (Metric.ball (0 : ℂ) 1)) := rfl

@[simp, grind =] theorem mapsToWeightedHardy_iff {β : ℕ → ℝ} [IsDiscWeight β] {φ : ℂ → ℂ} :
    MapsToWeightedHardy β φ ↔ ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
      Set.EqOn g (f ∘ φ) (Metric.ball (0 : ℂ) 1) := Iff.rfl

/-- Negative witness: `z ↦ 2 * z` does not map `WeightedHardySpace β` into itself. -/
theorem not_mapsToWeightedHardy_two_mul (β : ℕ → ℝ) [IsDiscWeight β] :
    ¬ MapsToWeightedHardy β (fun z : ℂ ↦ 2 * z) := fun hmap ↦ by
  obtain ⟨g, hg⟩ := hmap (WeightedHardySpace.monomial β 0)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hg0 : g 0 = 1 := by
    simpa [Function.comp_apply, WeightedHardySpace.monomial_apply_of_mem β 0 h0] using hg h0
  have hev : g =ᶠ[𝓝 (3 / 4 : ℂ)] 0 := by
    refine Filter.eventually_of_mem
      (Metric.ball_mem_nhds (3 / 4 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)) fun z hz ↦ ?_
    rw [mem_ball, dist_eq_norm] at hz
    have h1 : ‖z‖ ≤ ‖(3 / 4 : ℂ)‖ + ‖z - 3 / 4‖ := by
      simpa using norm_add_le (3 / 4 : ℂ) (z - 3 / 4)
    have h2 : ‖(3 / 4 : ℂ)‖ ≤ ‖z‖ + ‖3 / 4 - z‖ := by simpa using norm_add_le z (3 / 4 - z)
    rw [norm_sub_rev] at h2
    have hz_in : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num at h1; linarith
    have hz_out : 2 * z ∉ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]; norm_num at h2; linarith
    rw [hg hz_in, Function.comp_apply, WeightedHardySpace.monomial_apply_of_notMem β 0 hz_out,
      Pi.zero_apply]
  have hzero := g.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (by simp; norm_num) hev h0
  exact one_ne_zero (hg0.symm.trans hzero)

namespace WeightedHardySpace

/-- Closed Graph constructor for continuous linear operators on `WeightedHardySpace β` acting as
`f ↦ (z ↦ w z * f (φ z))` on `Metric.ball (0 : ℂ) 1`. -/
def weightedCompCLM (β : ℕ → ℝ) [IsDiscWeight β] {φ w : ℂ → ℂ}
    (hφ : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hex : ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
      Set.EqOn g (fun z ↦ w z * f (φ z)) (Metric.ball (0 : ℂ) 1)) :
    WeightedHardySpace β →L[ℂ] WeightedHardySpace β := by
  let L : WeightedHardySpace β →ₗ[ℂ] WeightedHardySpace β :=
    { toFun := fun f ↦ (hex f).choose
      map_add' := fun f₁ f₂ ↦ ext fun z hz ↦ by
        rw [add_apply, (hex (f₁ + f₂)).choose_spec hz, (hex f₁).choose_spec hz,
          (hex f₂).choose_spec hz]; dsimp only; rw [add_apply, mul_add]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        rw [RingHom.id_apply, smul_apply, (hex (c • f)).choose_spec hz, (hex f).choose_spec hz]
        dsimp only; rw [smul_apply, mul_left_comm] }
  refine { toLinearMap := L, cont := L.continuous_of_seq_closed_graph fun u f g hu hLu ↦ ?_ }
  refine ext fun z hz ↦ ?_
  have h1 : Tendsto (fun k ↦ L (u k) z) atTop (𝓝 (g z)) := by
    simpa only [Function.comp_def, evalCLM_apply] using
      ((evalCLM β hz).continuous.tendsto g).comp hLu
  have h2 : Tendsto (fun k ↦ w z * u k (φ z)) atTop (𝓝 (w z * f (φ z))) := by
    have hev := ((evalCLM β (hφ hz)).continuous.tendsto f).comp hu
    simpa only [Function.comp_def, evalCLM_apply] using hev.const_mul (w z)
  have heq : (fun k ↦ L (u k) z) = fun k ↦ w z * u k (φ z) :=
    funext fun k ↦ (hex (u k)).choose_spec hz
  have hLf : L f z = w z * f (φ z) := (hex f).choose_spec hz
  rw [heq] at h1; rw [← hLf] at h2; exact tendsto_nhds_unique h1 h2

@[simp, grind =] theorem weightedCompCLM_apply_of_mem (β : ℕ → ℝ) [IsDiscWeight β] {φ w : ℂ → ℂ}
    (hφ : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hex : ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
      Set.EqOn g (fun z ↦ w z * f (φ z)) (Metric.ball (0 : ℂ) 1))
    (f : WeightedHardySpace β) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    weightedCompCLM β hφ hex f z = w z * f (φ z) := (hex f).choose_spec hz

theorem weightedCompCLM_def (β : ℕ → ℝ) [IsDiscWeight β] {φ w : ℂ → ℂ}
    (hφ : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hex : ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
      Set.EqOn g (fun z ↦ w z * f (φ z)) (Metric.ball (0 : ℂ) 1))
    (f : WeightedHardySpace β) (z : ℂ) :
    weightedCompCLM β hφ hex f z =
      (Metric.ball (0 : ℂ) 1).indicator (fun ζ ↦ w ζ * f (φ ζ)) z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [indicator_of_mem hz, weightedCompCLM_apply_of_mem β hφ hex f hz]
  · rw [indicator_of_notMem hz, (weightedCompCLM β hφ hex f).eq_zero_of_notMem hz]

private lemma adjoint_weightedCompCLM_reproducingKernel (β : ℕ → ℝ) [IsDiscWeight β] {φ w : ℂ → ℂ}
    (hφ : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hex : ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
      Set.EqOn g (fun z ↦ w z * f (φ z)) (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (weightedCompCLM β hφ hex).adjoint (reproducingKernel β hz) =
      starRingEnd ℂ (w z) • reproducingKernel β (hφ hz) :=
  ext_inner_right ℂ fun f ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel_left,
      weightedCompCLM_apply_of_mem β hφ hex f hz, inner_smul_left, Complex.conj_conj,
      inner_reproducingKernel_left]

private lemma norm_mul_reproducingKernel_le_weightedCompCLM (β : ℕ → ℝ) [IsDiscWeight β]
    {φ w : ℂ → ℂ} (hφ : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hex : ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
      Set.EqOn g (fun z ↦ w z * f (φ z)) (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖w z‖ * ‖reproducingKernel β (hφ hz)‖ ≤
      ‖weightedCompCLM β hφ hex‖ * ‖reproducingKernel β hz‖ := by
  calc
    ‖w z‖ * ‖reproducingKernel β (hφ hz)‖ =
        ‖starRingEnd ℂ (w z) • reproducingKernel β (hφ hz)‖ := by rw [norm_smul, Complex.norm_conj]
    _ = ‖(weightedCompCLM β hφ hex).adjoint (reproducingKernel β hz)‖ := by
      rw [adjoint_weightedCompCLM_reproducingKernel]
    _ ≤ ‖(weightedCompCLM β hφ hex).adjoint‖ * ‖reproducingKernel β hz‖ :=
      (weightedCompCLM β hφ hex).adjoint.le_opNorm _
    _ = ‖weightedCompCLM β hφ hex‖ * ‖reproducingKernel β hz‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]

private lemma coeff_weightedCompCLM_monomial (β : ℕ → ℝ) [IsDiscWeight β] {φ w : ℂ → ℂ}
    (hφ : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hex : ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
      Set.EqOn g (fun z ↦ w z * f (φ z)) (Metric.ball (0 : ℂ) 1)) (n m : ℕ) :
    (weightedCompCLM β hφ hex (monomial β n)).coeff m =
      iteratedDeriv m (fun z : ℂ ↦ w z * (φ z) ^ n) 0 / (m.factorial : ℂ) := by
  rw [coeff_eq_iteratedDeriv]
  have heq : Set.EqOn (weightedCompCLM β hφ hex (monomial β n) : ℂ → ℂ)
      (fun z : ℂ ↦ w z * (φ z) ^ n) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [weightedCompCLM_apply_of_mem β hφ hex _ hz, monomial_apply_of_mem β n (hφ hz)]
  rw [heq.iteratedDeriv_of_isOpen isOpen_ball m (mem_ball_self zero_lt_one)]

private lemma iteratedDeriv_pow_mul_zero_of_lt {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {m n : ℕ} (hmn : m < n) :
    iteratedDeriv m (fun z : ℂ ↦ z ^ n * g z) 0 = 0 := by
  have hcg : ContDiffAt ℂ m g 0 :=
    (hg.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt.of_le le_top
  rw [iteratedDeriv_fun_mul (contDiffAt_fun_id.pow n) hcg]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hin : i ≠ n := by have := Finset.mem_range.mp hi; omega
  rw [iteratedDeriv_fun_pow_zero, ite_eq_right hin]; simp

private lemma coeff_weightedCompCLM_monomial_eq_zero_of_lt (β : ℕ → ℝ) [IsDiscWeight β]
    {φ w : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hw : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1))
    (hex : ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
      Set.EqOn g (fun z ↦ w z * f (φ z)) (Metric.ball (0 : ℂ) 1))
    (hφ0 : φ 0 = 0) {m n : ℕ} (hmn : m < n) :
    (weightedCompCLM β hφ.2 hex (monomial β n)).coeff m = 0 := by
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ w z * (dslope φ 0 z) ^ n) (Metric.ball (0 : ℂ) 1) :=
    hw.mul (((differentiableOn_dslope (isOpen_ball.mem_nhds
      (mem_ball_self zero_lt_one))).mpr hφ.1).pow n)
  have hfac : (fun z : ℂ ↦ w z * (φ z) ^ n) =
      fun z : ℂ ↦ z ^ n * (w z * (dslope φ 0 z) ^ n) := funext fun z ↦ by
    have hz : z * dslope φ 0 z = φ z := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hφ0 z
    rw [← hz, mul_pow]; ring
  rw [coeff_weightedCompCLM_monomial, hfac, iteratedDeriv_pow_mul_zero_of_lt hd hmn, zero_div]

private lemma inner_hilbertBasis_weightedCompCLM_eq_zero_of_lt (β : ℕ → ℝ) [IsDiscWeight β]
    {φ w : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hw : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1))
    (hex : ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
      Set.EqOn g (fun z ↦ w z * f (φ z)) (Metric.ball (0 : ℂ) 1))
    (hφ0 : φ 0 = 0) {m n : ℕ} (hmn : m < n) :
    ⟪hilbertBasis β m, weightedCompCLM β hφ.2 hex (hilbertBasis β n)⟫_ℂ = 0 := by
  rw [← (hilbertBasis β).repr_apply_apply, hilbertBasis_repr_apply, hilbertBasis_apply, map_smul,
    coeff_smul, coeff_weightedCompCLM_monomial_eq_zero_of_lt β hφ hw hex hφ0 hmn, mul_zero,
    zero_mul]

/-- **Bounded Composition Operator on `WeightedHardySpace β`**, constructed via the Closed Graph
Theorem when `φ` is a holomorphic disc self-map satisfying `MapsToWeightedHardy β φ`. -/
def compositionCLM (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ) :
    WeightedHardySpace β →L[ℂ] WeightedHardySpace β :=
  weightedCompCLM (w := fun _ ↦ 1) β hφ.2 fun f ↦ by
    obtain ⟨g, hg⟩ := hmap f
    exact ⟨g, fun _ hz ↦ by simpa only [one_mul, Function.comp_apply] using hg hz⟩

@[simp, grind =] theorem compositionCLM_apply_of_mem (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (f : WeightedHardySpace β) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    compositionCLM β hφ hmap f z = f (φ z) := by simp [compositionCLM, hz]

@[simp] theorem compositionCLM_apply_of_notMem (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (f : WeightedHardySpace β) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    compositionCLM β hφ hmap f z = 0 := (compositionCLM β hφ hmap f).eq_zero_of_notMem hz

/-- Pointwise indicator formula for `compositionCLM`. -/
theorem compositionCLM_def (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (f : WeightedHardySpace β) (z : ℂ) :
    compositionCLM β hφ hmap f z = (Metric.ball (0 : ℂ) 1).indicator (f ∘ φ) z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1 <;> simp [hz]

/-- Uniqueness of `compositionCLM` from its pointwise action on `Metric.ball (0 : ℂ) 1`. -/
theorem eq_compositionCLM_of_apply_eq (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β)
    (hT : ∀ (f : WeightedHardySpace β) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → T f z = f (φ z)) :
    T = compositionCLM β hφ hmap := by
  ext f z hz; rw [hT f hz, compositionCLM_apply_of_mem β hφ hmap f hz]

/-- Closed-Graph equivalence between `MapsToWeightedHardy β φ` and existence of a CLM. -/
theorem mapsToWeightedHardy_iff_exists_clm (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) :
    MapsToWeightedHardy β φ ↔ ∃ T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
      ∀ (f : WeightedHardySpace β) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → T f z = f (φ z) :=
  ⟨fun hmap ↦ ⟨compositionCLM β hφ hmap, fun f _ hz ↦ compositionCLM_apply_of_mem β hφ hmap f hz⟩,
   fun ⟨T, hT⟩ f ↦ ⟨T f, fun _ hz ↦ hT f hz⟩⟩

/-- Any map agreeing on `Metric.ball (0 : ℂ) 1` with `c` satisfies `MapsToWeightedHardy β φ`. -/
theorem mapsToWeightedHardy_of_eqOn_const (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ} (c : ℂ)
    (hφ : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c) : MapsToWeightedHardy β φ := fun f ↦
  ⟨f c • monomial β 0, fun z hz ↦ by
    rw [smul_apply, monomial_apply_of_mem β 0 hz, pow_zero, mul_one, Function.comp_apply, hφ z hz]⟩

/-- Constant maps `z ↦ c` satisfy `MapsToWeightedHardy β`. -/
theorem mapsToWeightedHardy_const (β : ℕ → ℝ) [IsDiscWeight β] (c : ℂ) :
    MapsToWeightedHardy β (fun _ : ℂ ↦ c) := mapsToWeightedHardy_of_eqOn_const β c fun _ _ ↦ rfl

/-- When `φ` vanishes identically on `Metric.ball (0 : ℂ) 1`, `‖compositionCLM β hφ hmap‖ = 1`. -/
theorem norm_compositionCLM_of_eqOn_zero (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    (hφ0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = 0) : ‖compositionCLM β hφ hmap‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_) ?_
  · have hcf : compositionCLM β hφ hmap f = f.coeff 0 • monomial β 0 := ext fun z hz ↦ by
      rw [compositionCLM_apply_of_mem β hφ hmap f hz, hφ0 z hz, apply_zero, smul_apply,
        monomial_apply_of_mem β 0 hz, pow_zero, mul_one]
    have hsq : 0 < Real.sqrt (β 0) := Real.sqrt_pos.mpr (IsDiscWeight.pos 0)
    rw [hcf, norm_smul, norm_monomial, one_mul]
    exact (mul_le_mul_of_nonneg_right (norm_coeff_le f 0) hsq.le).trans_eq (by field_simp [hsq.ne'])
  · have hfix : compositionCLM β hφ hmap (hilbertBasis β 0) = hilbertBasis β 0 := ext fun z hz ↦ by
      rw [compositionCLM_apply_of_mem β hφ hmap _ hz, hφ0 z hz, hilbertBasis_apply, smul_apply,
        smul_apply, monomial_apply_of_mem β 0 (mem_ball_self zero_lt_one),
        monomial_apply_of_mem β 0 hz, pow_zero, pow_zero]
    have hle := (compositionCLM β hφ hmap).le_opNorm (hilbertBasis β 0)
    rwa [hfix, (hilbertBasis β).orthonormal.1 0, mul_one] at hle

/-- The identity map satisfies `MapsToWeightedHardy β id`. -/
theorem mapsToWeightedHardy_id (β : ℕ → ℝ) [IsDiscWeight β] : MapsToWeightedHardy β id :=
  fun f ↦ ⟨f, fun _ _ ↦ rfl⟩

@[simp] theorem compositionCLM_id (β : ℕ → ℝ) [IsDiscWeight β] :
    compositionCLM β isDiscSelfMap_id (mapsToWeightedHardy_id β) =
      ContinuousLinearMap.id ℂ (WeightedHardySpace β) := by ext f z hz; simp [hz]

/-- Composition closure for `MapsToWeightedHardy`. -/
theorem mapsToWeightedHardy_comp {β : ℕ → ℝ} [IsDiscWeight β] {φ ψ : ℂ → ℂ}
    (hψ : Set.MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hmapφ : MapsToWeightedHardy β φ) (hmapψ : MapsToWeightedHardy β ψ) :
    MapsToWeightedHardy β (φ ∘ ψ) := fun f ↦ by
  obtain ⟨g, hg⟩ := hmapφ f; obtain ⟨k, hk⟩ := hmapψ g
  exact ⟨k, fun _ hz ↦ (hk hz).trans (hg (hψ hz))⟩

/-- Contravariant functoriality `C_{φ ∘ ψ} = C_ψ ∘L C_φ` on `WeightedHardySpace β`. -/
theorem compositionCLM_comp (β : ℕ → ℝ) [IsDiscWeight β] {φ ψ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hψ : IsDiscSelfMap ψ)
    (hmapφ : MapsToWeightedHardy β φ) (hmapψ : MapsToWeightedHardy β ψ) :
    compositionCLM β (hφ.comp hψ) (mapsToWeightedHardy_comp hψ.2 hmapφ hmapψ) =
      (compositionCLM β hψ hmapψ).comp (compositionCLM β hφ hmapφ) := by
  ext f z hz; simp [hz, hψ.2 hz]

/-- Congruence of `MapsToWeightedHardy` under equality on `Metric.ball (0 : ℂ) 1`. -/
theorem mapsToWeightedHardy_congr {β : ℕ → ℝ} [IsDiscWeight β] {φ₁ φ₂ : ℂ → ℂ}
    (heq : Set.EqOn φ₁ φ₂ (Metric.ball (0 : ℂ) 1)) :
    MapsToWeightedHardy β φ₁ ↔ MapsToWeightedHardy β φ₂ :=
  forall_congr' fun f ↦ exists_congr fun _ ↦
    ⟨fun h _ hz ↦ (h hz).trans (congrArg f (heq hz)),
     fun h _ hz ↦ (h hz).trans (congrArg f (heq hz).symm)⟩

/-- Congruence of `compositionCLM` under equality of symbols on `Metric.ball (0 : ℂ) 1`. -/
theorem compositionCLM_congr (β : ℕ → ℝ) [IsDiscWeight β] {φ₁ φ₂ : ℂ → ℂ}
    (hφ₁ : IsDiscSelfMap φ₁) (hφ₂ : IsDiscSelfMap φ₂)
    (hmap₁ : MapsToWeightedHardy β φ₁) (hmap₂ : MapsToWeightedHardy β φ₂)
    (heq : Set.EqOn φ₁ φ₂ (Metric.ball (0 : ℂ) 1)) :
    compositionCLM β hφ₁ hmap₁ = compositionCLM β hφ₂ hmap₂ := by
  ext f z hz
  rw [compositionCLM_apply_of_mem β hφ₁ hmap₁ f hz,
    compositionCLM_apply_of_mem β hφ₂ hmap₂ f hz, heq hz]

/-- Every circle rotation `z ↦ u * z` satisfies `MapsToWeightedHardy β`. -/
theorem mapsToWeightedHardy_rotation (β : ℕ → ℝ) [IsDiscWeight β] (u : Circle) :
    MapsToWeightedHardy β (fun z : ℂ ↦ (u : ℂ) * z) := fun f ↦ ⟨rotationIso β u f, fun _ _ ↦ rfl⟩

/-- `compositionCLM` for a circle rotation coincides with `rotationIso`. -/
theorem compositionCLM_rotation (β : ℕ → ℝ) [IsDiscWeight β] (u : Circle) :
    compositionCLM β (isDiscSelfMap_rotation u) (mapsToWeightedHardy_rotation β u) =
      (rotationIso β u).toLinearIsometry.toContinuousLinearMap := by ext f z hz; simp [hz]

/-- Continuous linear equivalence on `WeightedHardySpace β` induced by `discAutMap a`. -/
def discAutCompositionEquiv (β : ℕ → ℝ) [IsDiscWeight β] {a : ℂ}
    (ha : ‖a‖ < 1) (hmap : MapsToWeightedHardy β (discAutMap a))
    (hmap_neg : MapsToWeightedHardy β (discAutMap (-a))) :
    WeightedHardySpace β ≃L[ℂ] WeightedHardySpace β :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (compositionCLM β (isDiscSelfMap_discAutMap ha) hmap)
    (compositionCLM β (isDiscSelfMap_discAutMap (by simpa using ha)) hmap_neg)
    (ContinuousLinearMap.ext fun f ↦ ext fun z hz ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        compositionCLM_apply_of_mem β _ hmap _ hz,
        compositionCLM_apply_of_mem β _ hmap_neg f ((isDiscSelfMap_discAutMap ha).2 hz),
        discAutMap_neg_discAutMap ha hz])
    (ContinuousLinearMap.ext fun f ↦ ext fun z hz ↦ by
      have ha' : ‖-a‖ < 1 := by simpa using ha
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        compositionCLM_apply_of_mem β _ hmap_neg _ hz,
        compositionCLM_apply_of_mem β _ hmap f ((isDiscSelfMap_discAutMap ha').2 hz),
        discAutMap_discAutMap_neg ha hz])

theorem discAutCompositionEquiv_def (β : ℕ → ℝ) [IsDiscWeight β] {a : ℂ}
    (ha : ‖a‖ < 1) (hmap : MapsToWeightedHardy β (discAutMap a))
    (hmap_neg : MapsToWeightedHardy β (discAutMap (-a))) :
    (discAutCompositionEquiv β ha hmap hmap_neg :
      WeightedHardySpace β →L[ℂ] WeightedHardySpace β) =
      compositionCLM β (isDiscSelfMap_discAutMap ha) hmap := by
  unfold discAutCompositionEquiv
  rfl

@[simp, grind =] theorem discAutCompositionEquiv_apply_of_mem
    (β : ℕ → ℝ) [IsDiscWeight β] {a : ℂ} (ha : ‖a‖ < 1)
    (hmap : MapsToWeightedHardy β (discAutMap a))
    (hmap_neg : MapsToWeightedHardy β (discAutMap (-a)))
    (f : WeightedHardySpace β) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    discAutCompositionEquiv β ha hmap hmap_neg f z = f (discAutMap a z) := by
  unfold discAutCompositionEquiv
  exact compositionCLM_apply_of_mem β (isDiscSelfMap_discAutMap ha) hmap f hz

@[simp] theorem discAutCompositionEquiv_symm_apply_of_mem
    (β : ℕ → ℝ) [IsDiscWeight β] {a : ℂ} (ha : ‖a‖ < 1)
    (hmap : MapsToWeightedHardy β (discAutMap a))
    (hmap_neg : MapsToWeightedHardy β (discAutMap (-a)))
    (f : WeightedHardySpace β) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (discAutCompositionEquiv β ha hmap hmap_neg).symm f z =
      f (discAutMap (-a) z) := by
  unfold discAutCompositionEquiv
  exact compositionCLM_apply_of_mem β (isDiscSelfMap_discAutMap (by simpa using ha)) hmap_neg f hz

/-- Adjoint action `(compositionCLM β hφ hmap).adjoint K_z = K_{φ z}`. -/
@[simp] theorem adjoint_compositionCLM_reproducingKernel (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (compositionCLM β hφ hmap).adjoint (reproducingKernel β hz) = reproducingKernel β (hφ.2 hz) :=
  by
    simpa [compositionCLM] using
      adjoint_weightedCompCLM_reproducingKernel (w := fun _ ↦ 1) β hφ.2 _ hz

/-- Reproducing-kernel norm lower bound for `compositionCLM`. -/
theorem norm_reproducingKernel_comp_le (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖reproducingKernel β (hφ.2 hz)‖ ≤ ‖compositionCLM β hφ hmap‖ * ‖reproducingKernel β hz‖ := by
  simpa [compositionCLM] using
    norm_mul_reproducingKernel_le_weightedCompCLM (w := fun _ ↦ 1) β hφ.2 _ hz

/-- For any origin-fixing disc self-map (`φ 0 = 0`), `1 ≤ ‖compositionCLM β hφ hmap‖`. -/
theorem one_le_norm_compositionCLM_of_map_zero (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ) (hφ0 : φ 0 = 0) :
    1 ≤ ‖compositionCLM β hφ hmap‖ := by
  have hz0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hk_eq : reproducingKernel β (hφ.2 hz0) = reproducingKernel β hz0 :=
    ext_coeff fun n ↦ by simp [coeff_reproducingKernel, hφ0]
  have hle := norm_reproducingKernel_comp_le β hφ hmap hz0; rw [hk_eq] at hle
  exact (le_mul_iff_one_le_left (norm_pos_iff.mpr (reproducingKernel_ne_zero β hz0))).mp hle

/-- Taylor coefficient formula for `compositionCLM β hφ hmap (monomial β n)`. -/
theorem coeff_compositionCLM_monomial (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ) (n m : ℕ) :
    (compositionCLM β hφ hmap (monomial β n)).coeff m =
      iteratedDeriv m (fun z : ℂ ↦ (φ z) ^ n) 0 / (m.factorial : ℂ) := by
  simpa [compositionCLM] using coeff_weightedCompCLM_monomial (w := fun _ ↦ 1) β hφ.2 _ n m

/-- Matrix entries of `compositionCLM` with respect to `hilbertBasis β`. -/
theorem inner_hilbertBasis_compositionCLM (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ) (m n : ℕ) :
    ⟪hilbertBasis β m, compositionCLM β hφ hmap (hilbertBasis β n)⟫_ℂ =
      ((Real.sqrt (β m) / Real.sqrt (β n) : ℝ) : ℂ) *
        (iteratedDeriv m (fun z : ℂ ↦ (φ z) ^ n) 0 / (m.factorial : ℂ)) := by
  rw [← (hilbertBasis β).repr_apply_apply, hilbertBasis_repr_apply, hilbertBasis_apply, map_smul,
    coeff_smul, coeff_compositionCLM_monomial, Complex.ofReal_div]; ring

/-- Lower-triangularity of Taylor coefficients of `compositionCLM` when `φ 0 = 0`. -/
theorem coeff_compositionCLM_monomial_eq_zero_of_lt (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ) (hφ0 : φ 0 = 0)
    {m n : ℕ} (hmn : m < n) : (compositionCLM β hφ hmap (monomial β n)).coeff m = 0 :=
  coeff_weightedCompCLM_monomial_eq_zero_of_lt β hφ (differentiableOn_const 1) _ hφ0 hmn

/-- Lower-triangularity of `compositionCLM` with respect to `hilbertBasis β` when `φ 0 = 0`. -/
theorem inner_hilbertBasis_compositionCLM_eq_zero_of_lt (β : ℕ → ℝ) [IsDiscWeight β] {φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ) (hφ0 : φ 0 = 0)
    {m n : ℕ} (hmn : m < n) :
    ⟪hilbertBasis β m, compositionCLM β hφ hmap (hilbertBasis β n)⟫_ℂ = 0 :=
  inner_hilbertBasis_weightedCompCLM_eq_zero_of_lt β hφ (differentiableOn_const 1) _ hφ0 hmn

/-! #### Littlewood Subordination on `H²(1)` and Kacnel'son Origin-Fixing Lifting -/

private lemma exists_clm_of_kacnelson_antitone {β : ℕ → ℝ} [IsDiscWeight β] (hβ : Antitone β)
    {ψ w : ℂ → ℂ} (hψ : Set.MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (M₁ : WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) →L[ℂ] WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)))
    (hM₁_mono : ∀ (n : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      M₁ (monomial (fun _ : ℕ ↦ (1 : ℝ)) n) z = w z * (ψ z) ^ n)
    (hM₁_lt : ∀ m n : ℕ, m < n →
      ⟪hilbertBasis (fun _ : ℕ ↦ (1 : ℝ)) m, M₁ (hilbertBasis (fun _ : ℕ ↦ (1 : ℝ)) n)⟫_ℂ = 0) :
    ∃ T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
      ‖T‖ ≤ ‖M₁‖ ∧ ∀ (f : WeightedHardySpace β) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
        T f z = w z * f (ψ z) := by
  let b₁ := hilbertBasis (fun _ : ℕ ↦ (1 : ℝ))
  let γ : ℕ → ℝ := fun n ↦ (Real.sqrt (β n))⁻¹
  have hγ_pos : ∀ n : ℕ, 0 < γ n := fun n ↦ inv_pos.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos n))
  have hγ_mono : Monotone γ := fun m n hmn ↦
    inv_anti₀ (Real.sqrt_pos.mpr (IsDiscWeight.pos n)) (Real.sqrt_le_sqrt (hβ hmn))
  let K := b₁.kacnelsonConjCLM M₁ γ hγ_pos hγ_mono hM₁_lt
  let U : WeightedHardySpace β ≃ₗᵢ[ℂ] WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) :=
    (weightedEll2Iso β).trans (weightedEll2Iso (fun _ : ℕ ↦ (1 : ℝ))).symm
  let T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β :=
    U.symm.toLinearIsometry.toContinuousLinearMap ∘L K ∘L U.toLinearIsometry.toContinuousLinearMap
  have hT_norm : ‖T‖ ≤ ‖M₁‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M₁) fun f ↦ ?_
    change ‖U.symm (K (U f))‖ ≤ ‖M₁‖ * ‖f‖; rw [U.symm.norm_map]
    exact (K.le_opNorm (U f)).trans ((mul_le_mul_of_nonneg_right
      (b₁.norm_kacnelsonConjCLM_le M₁ γ hγ_pos hγ_mono hM₁_lt) (norm_nonneg _)).trans_eq
      (by rw [U.norm_map]))
  have hU_basis : ∀ n : ℕ, U (hilbertBasis β n) = b₁ n := fun n ↦ by
    apply (weightedEll2Iso (fun _ : ℕ ↦ (1 : ℝ))).injective
    change weightedEll2Iso (fun _ : ℕ ↦ (1 : ℝ))
      ((weightedEll2Iso (fun _ : ℕ ↦ (1 : ℝ))).symm (weightedEll2Iso β (hilbertBasis β n))) =
      weightedEll2Iso (fun _ : ℕ ↦ (1 : ℝ)) (b₁ n)
    rw [LinearIsometryEquiv.apply_symm_apply, ← hilbertBasis_repr, ← hilbertBasis_repr,
      (hilbertBasis β).repr_self, b₁.repr_self]
  have hT_coeff : ∀ n m : ℕ,
      (T (monomial β n)).coeff m = (M₁ (monomial (fun _ : ℕ ↦ (1 : ℝ)) n)).coeff m := fun n m ↦ by
    have hsqm : (Real.sqrt (β m) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos m)).ne'
    have hsqn : (Real.sqrt (β n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos n)).ne'
    have hmon : monomial β n = (Real.sqrt (β n) : ℂ) • hilbertBasis β n := by
      rw [hilbertBasis_apply, smul_smul, mul_inv_cancel₀ hsqn, one_smul]
    have hlhs : (T (monomial β n)).coeff m * (Real.sqrt (β m) : ℂ) =
        ((Real.sqrt (β m) : ℂ) * ⟪b₁ m, M₁ (b₁ n)⟫_ℂ) := by
      rw [← hilbertBasis_repr_apply, (hilbertBasis β).repr_apply_apply, hmon, map_smul,
        inner_smul_right]
      have hin : ⟪hilbertBasis β m, T (hilbertBasis β n)⟫_ℂ = ⟪b₁ m, K (b₁ n)⟫_ℂ := by
        change ⟪hilbertBasis β m, U.symm (K (U (hilbertBasis β n)))⟫_ℂ = _
        rw [← U.inner_map_map, U.apply_symm_apply, hU_basis, hU_basis]
      rw [hin, b₁.inner_kacnelsonConjCLM_basis]
      have hrat : (Real.sqrt (β n) : ℂ) * ((γ n / γ m : ℝ) : ℂ) = (Real.sqrt (β m) : ℂ) := by
        dsimp only [γ]; push_cast; field_simp [hsqm, hsqn]
      rw [← mul_assoc, hrat]
    have hrhs : ⟪b₁ m, M₁ (b₁ n)⟫_ℂ = (M₁ (monomial (fun _ : ℕ ↦ (1 : ℝ)) n)).coeff m := by
      have hb₁_eq : b₁ n = monomial (fun _ : ℕ ↦ (1 : ℝ)) n := by rw [hilbertBasis_apply]; simp
      rw [← b₁.repr_apply_apply, hilbertBasis_repr_apply, hb₁_eq]; simp
    exact mul_right_cancel₀ hsqm (hlhs.trans (by rw [hrhs, mul_comm]))
  have hT_mono : ∀ (n : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      T (monomial β n) z = w z * (ψ z) ^ n := fun n z hz ↦ by
    rw [(T (monomial β n)).apply_of_mem hz, ← hM₁_mono n hz,
      (M₁ (monomial (fun _ : ℕ ↦ (1 : ℝ)) n)).apply_of_mem hz]
    exact tsum_congr fun m ↦ by rw [hT_coeff n m]
  refine ⟨T, hT_norm, fun f z hz ↦ ?_⟩
  have hs1 := ((evalCLM β hz).comp T).hasSum (hasSum_coeff_smul_monomial f)
  have hs2 := (f.hasSum_coeff_mul_pow (hψ hz)).mul_left (w z)
  simpa using hs1.unique (hs2.congr_fun fun n ↦ by
    change (evalCLM β hz) (T (f.coeff n • monomial β n)) = w z * (f.coeff n * (ψ z) ^ n)
    rw [map_smul, map_smul, evalCLM_apply, hT_mono n hz, smul_eq_mul]; ring)

private lemma exists_clm_of_kacnelson_le_mul {β : ℕ → ℝ} [IsDiscWeight β] {C : ℝ}
    (hC : 1 ≤ C) (hle : ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n)
    {ψ w : ℂ → ℂ} (hψ : Set.MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (M₁ : WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) →L[ℂ] WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)))
    (hM₁_mono : ∀ (n : ℕ) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      M₁ (monomial (fun _ : ℕ ↦ (1 : ℝ)) n) z = w z * (ψ z) ^ n)
    (hM₁_lt : ∀ m n : ℕ, m < n →
      ⟪hilbertBasis (fun _ : ℕ ↦ (1 : ℝ)) m, M₁ (hilbertBasis (fun _ : ℕ ↦ (1 : ℝ)) n)⟫_ℂ = 0) :
    ∃ S : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
      ‖S‖ ≤ Real.sqrt C * ‖M₁‖ ∧ ∀ (f : WeightedHardySpace β) {z : ℂ},
        z ∈ Metric.ball (0 : ℂ) 1 → S f z = w z * f (ψ z) := by
  have hed : IsEssentiallyDecreasing β := ⟨C, hC, hle⟩
  let : IsDiscWeight (supTailWeight β) := IsDiscWeight.supTailWeight hed.bddAbove
  obtain ⟨T, hT_norm, hT_apply⟩ :=
    exists_clm_of_kacnelson_antitone (antitone_supTailWeight β) hψ M₁ hM₁_mono hM₁_lt
  have hlo : ∀ n : ℕ, β n ≤ 1 * supTailWeight β n := fun n ↦ by
    simpa using le_supTailWeight hed.bddAbove n
  have hhi : ∀ n : ℕ, supTailWeight β n ≤ C * β n := fun n ↦
    csSup_le ⟨β n, n, Set.self_mem_Ici, rfl⟩ (by rintro _ ⟨m, hm, rfl⟩; exact hle hm)
  let J₁ : WeightedHardySpace (supTailWeight β) →L[ℂ] WeightedHardySpace β := inclusionCLM hlo
  let J₂ : WeightedHardySpace β →L[ℂ] WeightedHardySpace (supTailWeight β) := inclusionCLM hhi
  refine ⟨J₁ ∘L T ∘L J₂, ?_, fun f z hz ↦ ?_⟩
  · have hJ₁ : ‖J₁‖ ≤ 1 := by simpa using norm_inclusionCLM_le hlo
    have hJ₂ : ‖J₂‖ ≤ Real.sqrt C := norm_inclusionCLM_le hhi
    exact (ContinuousLinearMap.opNorm_comp_le J₁ (T ∘L J₂)).trans
      ((mul_le_mul hJ₁ (ContinuousLinearMap.opNorm_comp_le T J₂) (norm_nonneg _) zero_le_one).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul hT_norm hJ₂ (norm_nonneg _) (norm_nonneg M₁))
        zero_le_one).trans_eq (by ring)))
  · change J₁ (T (J₂ f)) z = w z * f (ψ z)
    rw [inclusionCLM_apply, hT_apply (J₂ f) hz, inclusionCLM_apply]

/-- **Littlewood Subordination on `WeightedHardySpace (fun _ ↦ 1)`**. -/
theorem mapsToWeightedHardy_const_one {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) :
    MapsToWeightedHardy (fun _ : ℕ ↦ (1 : ℝ)) φ := fun f ↦
  ⟨hardySpaceIso.symm (TauCeti.HardySpace.compositionOp φ hφ.1 hφ.2 (hardySpaceIso f)),
   fun z hz ↦ by
     rw [hardySpaceIso_symm_apply_of_mem _ hz,
       TauCeti.HardySpace.diskFunction_compositionOp hφ.1 hφ.2 _ hz,
       diskFunction_hardySpaceIso_of_mem f (hφ.2 hz), Function.comp_apply]⟩

/-- **Littlewood Subordination Norm Bound** on `WeightedHardySpace (fun _ ↦ 1)`. -/
theorem norm_compositionCLM_const_one_le {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (hmap : MapsToWeightedHardy (fun _ : ℕ ↦ (1 : ℝ)) φ) :
    ‖compositionCLM (fun _ : ℕ ↦ (1 : ℝ)) hφ hmap‖ ≤
      Real.sqrt ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) := by
  let L : WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) →L[ℂ]
      WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) :=
    hardySpaceIso.symm.toLinearIsometry.toContinuousLinearMap ∘L
      TauCeti.HardySpace.compositionOp φ hφ.1 hφ.2 ∘L
      hardySpaceIso.toLinearIsometry.toContinuousLinearMap
  have hL : L = compositionCLM (fun _ : ℕ ↦ (1 : ℝ)) hφ hmap :=
    eq_compositionCLM_of_apply_eq _ hφ hmap L fun f z hz ↦ by
      change hardySpaceIso.symm
        (TauCeti.HardySpace.compositionOp φ hφ.1 hφ.2 (hardySpaceIso f)) z = f (φ z)
      rw [hardySpaceIso_symm_apply_of_mem _ hz,
        TauCeti.HardySpace.diskFunction_compositionOp hφ.1 hφ.2 _ hz,
        diskFunction_hardySpaceIso_of_mem f (hφ.2 hz)]
  rw [← hL]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  change ‖hardySpaceIso.symm (TauCeti.HardySpace.compositionOp φ hφ.1 hφ.2 (hardySpaceIso f))‖ ≤ _
  rw [hardySpaceIso.symm.norm_map]
  exact ((TauCeti.HardySpace.compositionOp φ hφ.1 hφ.2).le_opNorm (hardySpaceIso f)).trans
    ((mul_le_mul_of_nonneg_right (TauCeti.HardySpace.norm_compositionOp_le hφ.1 hφ.2)
      (norm_nonneg _)).trans_eq (by rw [hardySpaceIso.norm_map]))

/-- When `φ 0 = 0`, `‖compositionCLM (fun _ ↦ 1) hφ hmap‖ = 1`. -/
theorem norm_compositionCLM_const_one_of_map_zero {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (hmap : MapsToWeightedHardy (fun _ : ℕ ↦ (1 : ℝ)) φ) (hφ0 : φ 0 = 0) :
    ‖compositionCLM (fun _ : ℕ ↦ (1 : ℝ)) hφ hmap‖ = 1 :=
  le_antisymm (by simpa [hφ0] using norm_compositionCLM_const_one_le hφ hmap)
    (one_le_norm_compositionCLM_of_map_zero _ hφ hmap hφ0)

private lemma exists_comp_clm_of_le_mul_of_map_zero {β : ℕ → ℝ} [IsDiscWeight β] {C : ℝ}
    (hC : 1 ≤ C) (hle : ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n)
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 = 0) :
    ∃ S : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
      ‖S‖ ≤ Real.sqrt C ∧ ∀ (f : WeightedHardySpace β) {z : ℂ},
        z ∈ Metric.ball (0 : ℂ) 1 → S f z = f (φ z) := by
  let hmap₁ := mapsToWeightedHardy_const_one hφ
  let M₁ := compositionCLM (fun _ : ℕ ↦ (1 : ℝ)) hφ hmap₁
  obtain ⟨S, hS_norm, hS_apply⟩ := exists_clm_of_kacnelson_le_mul (w := fun _ ↦ 1) hC hle hφ.2 M₁
    (fun n z hz ↦ by
      rw [compositionCLM_apply_of_mem _ hφ hmap₁ _ hz, monomial_apply_of_mem _ n (hφ.2 hz),
        one_mul])
    (fun m n hmn ↦ inner_hilbertBasis_compositionCLM_eq_zero_of_lt _ hφ hmap₁ hφ0 hmn)
  exact ⟨S, hS_norm.trans_eq (by rw [norm_compositionCLM_const_one_of_map_zero hφ hmap₁ hφ0,
    mul_one]), fun f _ hz ↦ by simpa only [one_mul] using hS_apply f hz⟩

/-- Quantitative essential-decreasingness sufficiency for origin-fixing composition operators. -/
theorem mapsToWeightedHardy_of_le_mul_of_map_zero {β : ℕ → ℝ} [IsDiscWeight β] {C : ℝ}
    (hC : 1 ≤ C) (hle : ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n)
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 = 0) : MapsToWeightedHardy β φ := by
  obtain ⟨S, _, hS⟩ := exists_comp_clm_of_le_mul_of_map_zero hC hle hφ hφ0
  exact (mapsToWeightedHardy_iff_exists_clm β hφ).mpr ⟨S, hS⟩

/-- Quantitative norm bound `‖compositionCLM β hφ hmap‖ ≤ √C` when `φ 0 = 0`. -/
theorem norm_compositionCLM_le_of_le_mul_of_map_zero {β : ℕ → ℝ} [IsDiscWeight β] {C : ℝ}
    (hC : 1 ≤ C) (hle : ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n)
    {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hmap : MapsToWeightedHardy β φ) (hφ0 : φ 0 = 0) :
    ‖compositionCLM β hφ hmap‖ ≤ Real.sqrt C := by
  obtain ⟨S, hSn, hSa⟩ := exists_comp_clm_of_le_mul_of_map_zero hC hle hφ hφ0
  rwa [← eq_compositionCLM_of_apply_eq β hφ hmap S hSa]

/-- **Kacnel'son Origin-Fixing Contraction**: when `Antitone β` and `φ 0 = 0`,
`MapsToWeightedHardy β φ` holds. -/
theorem mapsToWeightedHardy_of_antitone_of_map_zero {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : Antitone β) {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 = 0) :
    MapsToWeightedHardy β φ :=
  mapsToWeightedHardy_of_le_mul_of_map_zero (le_rfl : (1 : ℝ) ≤ 1)
    (fun _ _ hnm ↦ by simpa using hβ hnm) hφ hφ0

/-- **Kacnel'son Origin-Fixing Isometric Norm**: when `Antitone β` and `φ 0 = 0`,
`‖compositionCLM β hφ hmap‖ = 1`. -/
theorem norm_compositionCLM_of_antitone_of_map_zero {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : Antitone β) {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (hmap : MapsToWeightedHardy β φ) (hφ0 : φ 0 = 0) : ‖compositionCLM β hφ hmap‖ = 1 := by
  refine le_antisymm ?_ (one_le_norm_compositionCLM_of_map_zero β hφ hmap hφ0)
  have h1 := norm_compositionCLM_le_of_le_mul_of_map_zero (le_rfl : (1 : ℝ) ≤ 1)
    (fun _ _ hnm ↦ by simpa using hβ hnm) hφ hmap hφ0
  simpa using h1

end WeightedHardySpace

/-- For any essentially decreasing disc weight `β`, every origin-fixing holomorphic disc self-map
`φ` (`φ 0 = 0`) satisfies `MapsToWeightedHardy β φ`. -/
theorem IsEssentiallyDecreasing.mapsToWeightedHardy_of_map_zero {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : IsEssentiallyDecreasing β) {φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hφ0 : φ 0 = 0) :
    MapsToWeightedHardy β φ := by
  obtain ⟨C, hC, hle⟩ := hβ
  exact WeightedHardySpace.mapsToWeightedHardy_of_le_mul_of_map_zero hC hle hφ hφ0

/-! ### Section 3: Multipliers and Conditional `(w, φ)`-Multipliers on `WeightedHardySpace β` -/

/-- A function `w : ℂ → ℂ` is a *weighted multiplier* on `WeightedHardySpace β` if it is
holomorphic on `ball 0 1` and pointwise multiplication by `w` preserves `WeightedHardySpace β`. -/
@[expose] def IsWeightedMultiplier (β : ℕ → ℝ) [IsDiscWeight β] (w : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1) ∧ ∀ f : WeightedHardySpace β,
    ∃ g : WeightedHardySpace β, Set.EqOn g (fun z ↦ w z * f z) (Metric.ball (0 : ℂ) 1)

theorem isWeightedMultiplier_def (β : ℕ → ℝ) [IsDiscWeight β] (w : ℂ → ℂ) :
    IsWeightedMultiplier β w = (DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1) ∧
      ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
        Set.EqOn g (fun z ↦ w z * f z) (Metric.ball (0 : ℂ) 1)) := rfl

@[simp, grind =] theorem isWeightedMultiplier_iff {β : ℕ → ℝ} [IsDiscWeight β] {w : ℂ → ℂ} :
    IsWeightedMultiplier β w ↔ DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1) ∧
      ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
        Set.EqOn g (fun z ↦ w z * f z) (Metric.ball (0 : ℂ) 1) := Iff.rfl

/-- Positive witness: every constant function `z ↦ c` is a weighted multiplier. -/
theorem isWeightedMultiplier_const (β : ℕ → ℝ) [IsDiscWeight β] (c : ℂ) :
    IsWeightedMultiplier β (fun _ : ℂ ↦ c) :=
  ⟨differentiableOn_const c, fun f ↦ ⟨c • f, fun _ _ ↦ rfl⟩⟩

namespace WeightedHardySpace

/-- **Bounded Multiplier Operator `M_w` on `WeightedHardySpace β`**, via Closed Graph. -/
def multiplierCLM (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ} (hw : IsWeightedMultiplier β w) :
    WeightedHardySpace β →L[ℂ] WeightedHardySpace β :=
  weightedCompCLM (φ := id) β (mapsTo_id _) hw.2

@[simp, grind =] theorem multiplierCLM_apply_of_mem (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) (f : WeightedHardySpace β)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : multiplierCLM β hw f z = w z * f z := by
  simp [multiplierCLM, hz]

@[simp] theorem multiplierCLM_apply_of_notMem (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) (f : WeightedHardySpace β)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : multiplierCLM β hw f z = 0 :=
  (multiplierCLM β hw f).eq_zero_of_notMem hz

/-- Pointwise indicator formula for `multiplierCLM`. -/
theorem multiplierCLM_def (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) (f : WeightedHardySpace β) (z : ℂ) :
    multiplierCLM β hw f z = (Metric.ball (0 : ℂ) 1).indicator (fun ζ ↦ w ζ * f ζ) z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1 <;> simp [hz]

/-- Uniqueness of `multiplierCLM` from its pointwise action on `Metric.ball (0 : ℂ) 1`. -/
theorem eq_multiplierCLM_of_apply_eq (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) (T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β)
    (hT : ∀ (f : WeightedHardySpace β) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → T f z = w z * f z) :
    T = multiplierCLM β hw := by ext f z hz; rw [hT f hz, multiplierCLM_apply_of_mem β hw f hz]

/-- Adjoint eigenfunction identity `(multiplierCLM β hw).adjoint K_z = conj (w z) • K_z`. -/
@[simp] theorem adjoint_multiplierCLM_reproducingKernel (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (multiplierCLM β hw).adjoint (reproducingKernel β hz) =
      starRingEnd ℂ (w z) • reproducingKernel β hz :=
  adjoint_weightedCompCLM_reproducingKernel β (mapsTo_id _) hw.2 hz

/-- Uniform modulus bound `‖w z‖ ≤ ‖multiplierCLM β hw‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le_norm_multiplierCLM (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖w z‖ ≤ ‖multiplierCLM β hw‖ :=
  le_of_mul_le_mul_right (norm_mul_reproducingKernel_le_weightedCompCLM β (mapsTo_id _) hw.2 hz)
    (norm_pos_iff.mpr (reproducingKernel_ne_zero β hz))

end WeightedHardySpace

/-- Negative witness: `(1 - z)⁻¹` is not a weighted multiplier on `WeightedHardySpace β`. -/
theorem not_isWeightedMultiplier_inv_one_sub (β : ℕ → ℝ) [IsDiscWeight β] :
    ¬ IsWeightedMultiplier β (fun z : ℂ ↦ (1 - z)⁻¹) := fun hw ↦ by
  let M := ‖WeightedHardySpace.multiplierCLM β hw‖
  have hM : 0 ≤ M := norm_nonneg _
  let r : ℝ := 1 - (M + 2)⁻¹
  have hr_pos : 0 < (M + 2)⁻¹ := inv_pos.mpr (by linarith)
  have hr_lt : (M + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by dsimp [r]; linarith)]
    dsimp [r]; linarith
  have hle := WeightedHardySpace.norm_apply_le_norm_multiplierCLM β hw hz
  have h1 : (1 : ℂ) - (r : ℂ) = (((M + 2)⁻¹ : ℝ) : ℂ) := by dsimp [r]; push_cast; ring
  have hval : ‖(1 - (r : ℂ))⁻¹‖ = M + 2 := by
    rw [h1, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, inv_inv]
  linarith [hval]

/-- Every weighted multiplier on `WeightedHardySpace β` is bounded holomorphic on `ball 0 1`. -/
theorem IsWeightedMultiplier.isBoundedHolomorphicOn {β : ℕ → ℝ} [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) w :=
  isBoundedHolomorphicOn_iff.mpr ⟨hw.1, ‖WeightedHardySpace.multiplierCLM β hw‖,
    norm_nonneg _, fun _ hz ↦ WeightedHardySpace.norm_apply_le_norm_multiplierCLM β hw hz⟩

namespace WeightedHardySpace

/-- Canonical embedding of a weighted multiplier symbol into `HInftyBanachAlg (ball 0 1)`. -/
@[expose] def multiplierToHInfty (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) : HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  toHInftyBanachAlg hw.isBoundedHolomorphicOn

theorem multiplierToHInfty_def (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) :
    multiplierToHInfty β hw = toHInftyBanachAlg hw.isBoundedHolomorphicOn := rfl

@[simp, grind =] theorem coe_multiplierToHInfty_apply (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) (z : Metric.ball (0 : ℂ) 1) :
    (multiplierToHInfty β hw).val z = w z.val := rfl

/-- Supremum norm bound `‖multiplierToHInfty β hw‖ ≤ ‖multiplierCLM β hw‖`. -/
theorem norm_multiplierToHInfty_le (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) : ‖multiplierToHInfty β hw‖ ≤ ‖multiplierCLM β hw‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun z ↦
    norm_apply_le_norm_multiplierCLM β hw z.property

/-- Taylor coefficient formula for `multiplierCLM β hw (monomial β n)`. -/
theorem coeff_multiplierCLM_monomial (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) (n m : ℕ) :
    (multiplierCLM β hw (monomial β n)).coeff m =
      iteratedDeriv m (fun z : ℂ ↦ w z * z ^ n) 0 / (m.factorial : ℂ) :=
  coeff_weightedCompCLM_monomial β (mapsTo_id _) hw.2 n m

/-- Lower-triangularity of Taylor coefficients of `multiplierCLM`. -/
theorem coeff_multiplierCLM_monomial_eq_zero_of_lt (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) {m n : ℕ} (hmn : m < n) :
    (multiplierCLM β hw (monomial β n)).coeff m = 0 :=
  coeff_weightedCompCLM_monomial_eq_zero_of_lt β isDiscSelfMap_id hw.1 hw.2 rfl hmn

/-- Lower-triangularity of `multiplierCLM` with respect to `hilbertBasis β`. -/
theorem inner_hilbertBasis_multiplierCLM_eq_zero_of_lt (β : ℕ → ℝ) [IsDiscWeight β] {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier β w) {m n : ℕ} (hmn : m < n) :
    ⟪hilbertBasis β m, multiplierCLM β hw (hilbertBasis β n)⟫_ℂ = 0 :=
  inner_hilbertBasis_weightedCompCLM_eq_zero_of_lt β isDiscSelfMap_id hw.1 hw.2 rfl hmn

/-! #### Kacnel'son Converse for Bounded Holomorphic Multipliers -/

private lemma summable_taylor_dilate_const_one {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦
      ‖iteratedDeriv n g 0 / (n.factorial : ℂ) * (r : ℂ) ^ n‖ ^ 2 * (1 : ℝ)) := by
  let ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hrρ_lt : r / ρ < 1 := (div_lt_one hρ_pos).mpr (by dsimp [ρ]; linarith)
  have hg_dc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) ρ) :=
    (hg.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ_lt))).diffContOnCl
  obtain ⟨B₀, hB₀⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hg.continuousOn.mono (sphere_subset_ball hρ_lt))
  let B : ℝ := max B₀ 0
  have hbound : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ‖g ζ‖ ≤ B :=
    fun ζ hζ ↦ (hB₀ ζ hζ).trans (le_max_left _ _)
  have hgeom : Summable (fun n : ℕ ↦ B ^ 2 * ((r / ρ) ^ 2) ^ n) :=
    (summable_geometric_of_lt_one (sq_nonneg _)
      (by nlinarith [div_nonneg hr0.le hρ_pos.le])).mul_left (B ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ_pos hg_dc hbound
  have hbn : ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ≤ B / ρ ^ n := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
    linarith [show B / ρ ^ n * (n.factorial : ℝ) = (n.factorial : ℝ) * B / ρ ^ n by ring]
  have hterm : ‖iteratedDeriv n g 0 / (n.factorial : ℂ) * (r : ℂ) ^ n‖ ≤ B * (r / ρ) ^ n := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_pow]
    exact (mul_le_mul_of_nonneg_right hbn (pow_nonneg hr0.le n)).trans_eq (by ring)
  rw [mul_one]
  exact (pow_le_pow_left₀ (norm_nonneg _) hterm 2).trans_eq
    (by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2])

private lemma summable_taylor_mul_const_one_and_tsum_le {w : ℂ → ℂ}
    (hd : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1)) {M : ℝ}
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖w z‖ ≤ M)
    (f : WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))) :
    let b : ℕ → ℂ := fun n ↦ iteratedDeriv n (fun z ↦ w z * f z) 0 / (n.factorial : ℂ)
    Summable (fun n : ℕ ↦ ‖b n‖ ^ 2 * (1 : ℝ)) ∧
      ∑' n : ℕ, ‖b n‖ ^ 2 * (1 : ℝ) ≤ M ^ 2 * ‖f‖ ^ 2 := by
  intro b
  let g : ℂ → ℂ := fun z ↦ w z * f z
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := hd.mul f.differentiableOn
  have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 ≤ M ^ 2 * ‖f‖ ^ 2 := fun N ↦ by
    have hcont : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n)) := by
      fun_prop
    have hlim : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n))
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ Finset.range N, ‖b n‖ ^ 2)) := by
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
    have hg_sum := summable_taylor_dilate_const_one hg_diff hr0 hr1
    have hf_sum : Summable (fun n : ℕ ↦ ‖f.coeff n * (r : ℂ) ^ n‖ ^ 2 * (1 : ℝ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
        rw [mul_one, mul_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (pow_le_one₀ (pow_nonneg hr0.le n) (pow_le_one₀ hr0.le hr1.le))) f.summable_norm_sq_mul
    let gr := ofCoeff (β := fun _ : ℕ ↦ (1 : ℝ)) (fun n ↦ b n * (r : ℂ) ^ n) hg_sum
    let fr := ofCoeff (β := fun _ : ℕ ↦ (1 : ℝ)) (fun n ↦ f.coeff n * (r : ℂ) ^ n) hf_sum
    have hrz_mem : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 :=
      fun {z} hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    have hgr_pt : ∀ z ∈ Metric.ball (0 : ℂ) 1, gr z = w ((r : ℂ) * z) * fr z := fun z hz ↦ by
      have h1 : gr z = g ((r : ℂ) * z) := by
        rw [gr.apply_of_mem hz,
          ← Complex.taylorSeries_eq_on_ball' (c := 0) (r := 1) (hrz_mem hz) hg_diff]
        exact tsum_congr fun n ↦ by
          simp only [gr, coeff_ofCoeff, b, g, sub_zero, div_eq_inv_mul, mul_pow]; ring
      have h2 : fr z = f ((r : ℂ) * z) := by
        rw [fr.apply_of_mem hz, f.apply_of_mem (hrz_mem hz)]
        exact tsum_congr fun n ↦ by simp only [fr, coeff_ofCoeff, mul_pow]; ring
      rw [h1, h2]
    have hgr_le_fr : ‖gr‖ ^ 2 ≤ M ^ 2 * ‖fr‖ ^ 2 := by
      rw [← hardySpaceIso.norm_map gr, ← hardySpaceIso.norm_map fr]
      refine le_of_tendsto_of_tendsto
        (hardySpaceIso gr).tendsto_circleAverage_norm_sq_diskFunction
        ((hardySpaceIso fr).tendsto_circleAverage_norm_sq_diskFunction.const_mul (M ^ 2)) ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s ⟨hs0, hs1⟩
      have hsub : Metric.sphere (0 : ℂ) |s| ⊆ Metric.ball (0 : ℂ) 1 := by
        rw [abs_of_pos hs0]; exact sphere_subset_ball hs1
      have hci₁ := (((hardySpaceIso gr).analyticOnNhd_diskFunction.continuousOn.mono hsub).norm.pow
        2).circleIntegrable'
      have hci₂ := (((hardySpaceIso fr).analyticOnNhd_diskFunction.continuousOn.mono hsub).norm.pow
        2).circleIntegrable'
      rw [← smul_eq_mul, ← Real.circleAverage_smul]
      refine Real.circleAverage_mono hci₁ hci₂.const_smul fun ζ hζ ↦ ?_
      have hζb : ζ ∈ Metric.ball (0 : ℂ) 1 := hsub hζ
      simp only [Pi.smul_apply, smul_eq_mul, diskFunction_hardySpaceIso_of_mem _ hζb,
        hgr_pt ζ hζb, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb _ (hrz_mem hζb)) 2)
        (sq_nonneg _)
    have hfr_le : ‖fr‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [norm_sq_eq_tsum fr, norm_sq_eq_tsum f]
      refine hf_sum.tsum_le_tsum (fun n ↦ ?_) f.summable_norm_sq_mul
      simp only [fr, coeff_ofCoeff, mul_one, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (pow_le_one₀ (pow_nonneg hr0.le n) (pow_le_one₀ hr0.le hr1.le))
    have hsum_le : ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) ≤ ‖gr‖ ^ 2 := by
      rw [norm_sq_eq_tsum gr, show ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) =
          ∑ n ∈ Finset.range N, ‖gr.coeff n‖ ^ 2 * (1 : ℝ) from Finset.sum_congr rfl fun n _ ↦ by
            simp only [gr, coeff_ofCoeff, mul_one, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg hr0.le, mul_pow, ← pow_mul, mul_comm 2 n]]
      exact hg_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
    exact hsum_le.trans (hgr_le_fr.trans (mul_le_mul_of_nonneg_left hfr_le (sq_nonneg M)))
  have hsum : Summable (fun n : ℕ ↦ ‖b n‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨by simpa only [mul_one] using hsum,
    by simpa only [mul_one] using hsum.tsum_le_of_sum_range_le hfin⟩

/-- Every bounded holomorphic `w` on `ball 0 1` (`‖w z‖ ≤ M`) is an `H²(1)` multiplier. -/
theorem isWeightedMultiplier_const_one_of_norm_le {w : ℂ → ℂ}
    (hd : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1)) {M : ℝ}
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖w z‖ ≤ M) :
    IsWeightedMultiplier (fun _ : ℕ ↦ (1 : ℝ)) w :=
  ⟨hd, fun f ↦ ⟨ofHolomorphicOn (fun z ↦ w z * f z) (hd.mul f.differentiableOn)
    (summable_taylor_mul_const_one_and_tsum_le hd hb f).1,
    fun _ hz ↦ ofHolomorphicOn_apply_of_mem _ _ _ hz⟩⟩

/-- Operator-norm bound `‖multiplierCLM (fun _ ↦ 1) hw‖ ≤ M` when `‖w z‖ ≤ M`. -/
theorem norm_multiplierCLM_const_one_le {w : ℂ → ℂ}
    (hw : IsWeightedMultiplier (fun _ : ℕ ↦ (1 : ℝ)) w) {M : ℝ}
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖w z‖ ≤ M) :
    ‖multiplierCLM (fun _ : ℕ ↦ (1 : ℝ)) hw‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (w 0)).trans (hb 0 (mem_ball_self zero_lt_one))
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f ↦ ?_
  obtain ⟨hsum, htsum⟩ := summable_taylor_mul_const_one_and_tsum_le hw.1 hb f
  have heq : multiplierCLM (fun _ : ℕ ↦ (1 : ℝ)) hw f =
      ofHolomorphicOn (fun z ↦ w z * f z) (hw.1.mul f.differentiableOn) hsum :=
    ext fun z hz ↦ by
      rw [multiplierCLM_apply_of_mem _ hw f hz, ofHolomorphicOn_apply_of_mem _ _ _ hz]
  rw [heq, norm_eq_sqrt_tsum]
  have hsqrt := Real.sqrt_le_sqrt htsum
  rwa [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM, Real.sqrt_sq (norm_nonneg f)] at hsqrt

private lemma exists_mul_clm_of_le_mul {β : ℕ → ℝ} [IsDiscWeight β] {C : ℝ}
    (hC : 1 ≤ C) (hle : ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n)
    {w : ℂ → ℂ} (hd : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖w z‖ ≤ M) :
    ∃ S : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
      ‖S‖ ≤ Real.sqrt C * M ∧ ∀ (f : WeightedHardySpace β) {z : ℂ},
        z ∈ Metric.ball (0 : ℂ) 1 → S f z = w z * f z := by
  let hw₁ := isWeightedMultiplier_const_one_of_norm_le hd hb
  let M₁ := multiplierCLM (fun _ : ℕ ↦ (1 : ℝ)) hw₁
  obtain ⟨S, hS_norm, hS_apply⟩ := exists_clm_of_kacnelson_le_mul (ψ := id) hC hle (mapsTo_id _) M₁
    (fun n z hz ↦ by rw [multiplierCLM_apply_of_mem _ hw₁ _ hz, monomial_apply_of_mem _ n hz]; rfl)
    (fun m n hmn ↦ inner_hilbertBasis_multiplierCLM_eq_zero_of_lt _ hw₁ hmn)
  exact ⟨S, hS_norm.trans (mul_le_mul_of_nonneg_left (norm_multiplierCLM_const_one_le hw₁ hb)
    (Real.sqrt_nonneg C)), hS_apply⟩

/-- **Kacnel'son Multiplier Theorem (Essential-Decreasingness Form)**. -/
theorem isWeightedMultiplier_of_le_mul_of_norm_le {β : ℕ → ℝ} [IsDiscWeight β] {C : ℝ}
    (hC : 1 ≤ C) (hle : ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n)
    {w : ℂ → ℂ} (hd : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖w z‖ ≤ M) : IsWeightedMultiplier β w := by
  obtain ⟨S, _, hS⟩ := exists_mul_clm_of_le_mul hC hle hd hb
  exact ⟨hd, fun f ↦ ⟨S f, fun _ hz ↦ hS f hz⟩⟩

/-- Quantitative multiplier norm bound `‖multiplierCLM β hw‖ ≤ √C * M`. -/
theorem norm_multiplierCLM_le_of_le_mul {β : ℕ → ℝ} [IsDiscWeight β] {C : ℝ}
    (hC : 1 ≤ C) (hle : ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n)
    {w : ℂ → ℂ} (hw : IsWeightedMultiplier β w)
    {M : ℝ} (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖w z‖ ≤ M) :
    ‖multiplierCLM β hw‖ ≤ Real.sqrt C * M := by
  obtain ⟨S, hSn, hSa⟩ := exists_mul_clm_of_le_mul hC hle hw.1 hb
  rwa [← eq_multiplierCLM_of_apply_eq β hw S hSa]

/-- **Kacnel'son Multiplier Theorem (Antitone Case)**. -/
theorem isWeightedMultiplier_of_antitone_of_norm_le {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : Antitone β) {w : ℂ → ℂ} (hd : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖w z‖ ≤ M) : IsWeightedMultiplier β w :=
  isWeightedMultiplier_of_le_mul_of_norm_le (le_rfl : (1 : ℝ) ≤ 1)
    (fun _ _ hnm ↦ by simpa using hβ hnm) hd hb

/-- When `Antitone β` and `‖w z‖ ≤ M`, `‖multiplierCLM β hw‖ ≤ M`. -/
theorem norm_multiplierCLM_le_of_antitone {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : Antitone β) {w : ℂ → ℂ} (hw : IsWeightedMultiplier β w)
    {M : ℝ} (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖w z‖ ≤ M) : ‖multiplierCLM β hw‖ ≤ M := by
  have h1 := norm_multiplierCLM_le_of_le_mul (le_rfl : (1 : ℝ) ≤ 1)
    (fun _ _ hnm ↦ by simpa using hβ hnm) hw hb
  simpa using h1

/-- Every `W : HInftyBanachAlg (ball 0 1)` acts as a bounded multiplier under `β m ≤ C * β n`. -/
theorem isWeightedMultiplier_bcfZeroExtend_of_le_mul {β : ℕ → ℝ} [IsDiscWeight β] {C : ℝ}
    (hC : 1 ≤ C) (hle : ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n)
    (W : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) : IsWeightedMultiplier β (bcfZeroExtend W.val) :=
  isWeightedMultiplier_of_le_mul_of_norm_le hC hle W.property fun z _ ↦ norm_bcfZeroExtend_le_norm
      W z

/-- Operator-norm bound `‖multiplierCLM β hw‖ ≤ Real.sqrt C * ‖W‖` for `W : HInftyBanachAlg`. -/
theorem norm_multiplierCLM_bcfZeroExtend_le_of_le_mul {β : ℕ → ℝ} [IsDiscWeight β] {C : ℝ}
    (hC : 1 ≤ C) (hle : ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n)
    (W : HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (hw : IsWeightedMultiplier β (bcfZeroExtend W.val)) :
    ‖multiplierCLM β hw‖ ≤ Real.sqrt C * ‖W‖ :=
  norm_multiplierCLM_le_of_le_mul hC hle hw fun z _ ↦ norm_bcfZeroExtend_le_norm W z

end WeightedHardySpace

/-- When `IsEssentiallyDecreasing β`, multipliers of `H²(β)` coincide with `H^\infty(ball 0 1)`. -/
theorem IsEssentiallyDecreasing.isWeightedMultiplier_iff_isBoundedHolomorphicOn
    {β : ℕ → ℝ} [IsDiscWeight β] (hβ : IsEssentiallyDecreasing β) {w : ℂ → ℂ} :
    IsWeightedMultiplier β w ↔ IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) w := by
  refine ⟨IsWeightedMultiplier.isBoundedHolomorphicOn, fun hw ↦ ?_⟩
  obtain ⟨C, hC, hle⟩ := hβ; obtain ⟨hd, M, _, hb⟩ := isBoundedHolomorphicOn_iff.mp hw
  exact WeightedHardySpace.isWeightedMultiplier_of_le_mul_of_norm_le hC hle hd hb

/-! #### Conditional `(w, φ)`-Multipliers on `WeightedHardySpace β` -/

/-- `IsConditionalMultiplier β φ w` asserts that `w` is holomorphic on `ball 0 1` and
`f ↦ (z ↦ w z * f (φ z))` maps `WeightedHardySpace β` into itself on `ball 0 1`. -/
@[expose] def IsConditionalMultiplier (β : ℕ → ℝ) [IsDiscWeight β] (φ w : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1) ∧ ∀ f : WeightedHardySpace β,
    ∃ g : WeightedHardySpace β, Set.EqOn g (fun z ↦ w z * f (φ z)) (Metric.ball (0 : ℂ) 1)

theorem isConditionalMultiplier_def (β : ℕ → ℝ) [IsDiscWeight β] (φ w : ℂ → ℂ) :
    IsConditionalMultiplier β φ w = (DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1) ∧
      ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
        Set.EqOn g (fun z ↦ w z * f (φ z)) (Metric.ball (0 : ℂ) 1)) := rfl

@[simp, grind =] theorem isConditionalMultiplier_iff {β : ℕ → ℝ} [IsDiscWeight β] {φ w : ℂ → ℂ} :
    IsConditionalMultiplier β φ w ↔ DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1) ∧
      ∀ f : WeightedHardySpace β, ∃ g : WeightedHardySpace β,
        Set.EqOn g (fun z ↦ w z * f (φ z)) (Metric.ball (0 : ℂ) 1) := Iff.rfl

/-- At `w = 1`, `IsConditionalMultiplier β φ (fun _ ↦ 1)` equals `MapsToWeightedHardy β φ`. -/
theorem isConditionalMultiplier_one_iff_mapsToWeightedHardy {β : ℕ → ℝ} [IsDiscWeight β]
    {φ : ℂ → ℂ} : IsConditionalMultiplier β φ (fun _ : ℂ ↦ 1) ↔ MapsToWeightedHardy β φ := by
  simp only [isConditionalMultiplier_iff, differentiableOn_const, true_and,
    mapsToWeightedHardy_iff, one_mul, Function.comp_def]

/-- At `φ = id`, `IsConditionalMultiplier β id w` coincides with `IsWeightedMultiplier β w`. -/
theorem isConditionalMultiplier_id_iff_isWeightedMultiplier {β : ℕ → ℝ} [IsDiscWeight β]
    {w : ℂ → ℂ} : IsConditionalMultiplier β id w ↔ IsWeightedMultiplier β w := Iff.rfl

/-- Positive witness: `0` is a conditional multiplier for every `φ`. -/
theorem isConditionalMultiplier_zero (β : ℕ → ℝ) [IsDiscWeight β] (φ : ℂ → ℂ) :
    IsConditionalMultiplier β φ 0 := ⟨differentiableOn_const 0, fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩

/-- Negative witness: `(1 - z)⁻¹` is not a conditional multiplier for `φ = id`. -/
theorem not_isConditionalMultiplier_id_inv_one_sub (β : ℕ → ℝ) [IsDiscWeight β] :
    ¬ IsConditionalMultiplier β id (fun z : ℂ ↦ (1 - z)⁻¹) := not_isWeightedMultiplier_inv_one_sub β

namespace WeightedHardySpace

/-- **Bounded Conditional Multiplier Operator `M_{w, φ}` on `WeightedHardySpace β`**. -/
def conditionalMultiplierCLM (β : ℕ → ℝ) [IsDiscWeight β] {φ w : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hw : IsConditionalMultiplier β φ w) :
    WeightedHardySpace β →L[ℂ] WeightedHardySpace β := weightedCompCLM β hφ.2 hw.2

@[simp, grind =] theorem conditionalMultiplierCLM_apply_of_mem (β : ℕ → ℝ) [IsDiscWeight β]
    {φ w : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hw : IsConditionalMultiplier β φ w)
    (f : WeightedHardySpace β) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    conditionalMultiplierCLM β hφ hw f z = w z * f (φ z) := by simp [conditionalMultiplierCLM, hz]

@[simp] theorem conditionalMultiplierCLM_apply_of_notMem (β : ℕ → ℝ) [IsDiscWeight β] {φ w : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hw : IsConditionalMultiplier β φ w)
    (f : WeightedHardySpace β) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    conditionalMultiplierCLM β hφ hw f z = 0 :=
  (conditionalMultiplierCLM β hφ hw f).eq_zero_of_notMem hz

/-- Pointwise indicator formula for `conditionalMultiplierCLM`. -/
theorem conditionalMultiplierCLM_def (β : ℕ → ℝ) [IsDiscWeight β] {φ w : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hw : IsConditionalMultiplier β φ w)
    (f : WeightedHardySpace β) (z : ℂ) :
    conditionalMultiplierCLM β hφ hw f z =
      (Metric.ball (0 : ℂ) 1).indicator (fun ζ ↦ w ζ * f (φ ζ)) z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1 <;> simp [hz]

/-- Uniqueness of `conditionalMultiplierCLM` from its pointwise action on `ball 0 1`. -/
theorem eq_conditionalMultiplierCLM_of_apply_eq (β : ℕ → ℝ) [IsDiscWeight β] {φ w : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hw : IsConditionalMultiplier β φ w)
    (T : WeightedHardySpace β →L[ℂ] WeightedHardySpace β)
    (hT : ∀ (f : WeightedHardySpace β) {z : ℂ},
      z ∈ Metric.ball (0 : ℂ) 1 → T f z = w z * f (φ z)) : T = conditionalMultiplierCLM β hφ hw :=
  by ext f z hz; rw [hT f hz, conditionalMultiplierCLM_apply_of_mem β hφ hw f hz]

/-- Adjoint action `(conditionalMultiplierCLM β hφ hw).adjoint K_z = conj (w z) • K_{φ z}`. -/
@[simp] theorem adjoint_conditionalMultiplierCLM_reproducingKernel (β : ℕ → ℝ) [IsDiscWeight β]
    {φ w : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hw : IsConditionalMultiplier β φ w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (conditionalMultiplierCLM β hφ hw).adjoint (reproducingKernel β hz) =
      starRingEnd ℂ (w z) • reproducingKernel β (hφ.2 hz) :=
  adjoint_weightedCompCLM_reproducingKernel β hφ.2 hw.2 hz

/-- Pointwise reproducing-kernel ratio bound for `conditionalMultiplierCLM`. -/
theorem norm_mul_reproducingKernel_le_conditionalMultiplierCLM (β : ℕ → ℝ) [IsDiscWeight β]
    {φ w : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hw : IsConditionalMultiplier β φ w)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖w z‖ * ‖reproducingKernel β (hφ.2 hz)‖ ≤
      ‖conditionalMultiplierCLM β hφ hw‖ * ‖reproducingKernel β hz‖ :=
  norm_mul_reproducingKernel_le_weightedCompCLM β hφ.2 hw.2 hz

/-- Taylor coefficient formula for `conditionalMultiplierCLM β hφ hw (monomial β n)`. -/
theorem coeff_conditionalMultiplierCLM_monomial (β : ℕ → ℝ) [IsDiscWeight β] {φ w : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hw : IsConditionalMultiplier β φ w) (n m : ℕ) :
    (conditionalMultiplierCLM β hφ hw (monomial β n)).coeff m =
      iteratedDeriv m (fun z : ℂ ↦ w z * (φ z) ^ n) 0 / (m.factorial : ℂ) :=
  coeff_weightedCompCLM_monomial β hφ.2 hw.2 n m

/-- Lower-triangularity of Taylor coefficients of `conditionalMultiplierCLM` when `φ 0 = 0`. -/
theorem coeff_conditionalMultiplierCLM_monomial_eq_zero_of_lt (β : ℕ → ℝ) [IsDiscWeight β]
    {φ w : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hw : IsConditionalMultiplier β φ w)
    (hφ0 : φ 0 = 0) {m n : ℕ} (hmn : m < n) :
    (conditionalMultiplierCLM β hφ hw (monomial β n)).coeff m = 0 :=
  coeff_weightedCompCLM_monomial_eq_zero_of_lt β hφ hw.1 hw.2 hφ0 hmn

/-- Lower-triangularity of `conditionalMultiplierCLM` wrt `hilbertBasis β` when `φ 0 = 0`. -/
theorem inner_hilbertBasis_conditionalMultiplierCLM_eq_zero_of_lt (β : ℕ → ℝ) [IsDiscWeight β]
    {φ w : ℂ → ℂ} (hφ : IsDiscSelfMap φ) (hw : IsConditionalMultiplier β φ w)
    (hφ0 : φ 0 = 0) {m n : ℕ} (hmn : m < n) :
    ⟪hilbertBasis β m, conditionalMultiplierCLM β hφ hw (hilbertBasis β n)⟫_ℂ = 0 :=
  inner_hilbertBasis_weightedCompCLM_eq_zero_of_lt β hφ hw.1 hw.2 hφ0 hmn

private lemma exists_cond_clm_of_le_mul_of_map_zero {β : ℕ → ℝ} [IsDiscWeight β] {C : ℝ}
    (hC : 1 ≤ C) (hle : ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n)
    {ψ w : ℂ → ℂ} (hψ : IsDiscSelfMap ψ) (hψ0 : ψ 0 = 0)
    (hw₁ : IsConditionalMultiplier (fun _ : ℕ ↦ (1 : ℝ)) ψ w) :
    ∃ S : WeightedHardySpace β →L[ℂ] WeightedHardySpace β,
      ‖S‖ ≤ Real.sqrt C * ‖conditionalMultiplierCLM (fun _ : ℕ ↦ (1 : ℝ)) hψ hw₁‖ ∧
        ∀ (f : WeightedHardySpace β) {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
          S f z = w z * f (ψ z) :=
  exists_clm_of_kacnelson_le_mul hC hle hψ.2
    (conditionalMultiplierCLM (fun _ : ℕ ↦ (1 : ℝ)) hψ hw₁)
    (fun n z hz ↦ by
      rw [conditionalMultiplierCLM_apply_of_mem _ hψ hw₁ _ hz,
        monomial_apply_of_mem _ n (hψ.2 hz)])
    (fun m n hmn ↦ inner_hilbertBasis_conditionalMultiplierCLM_eq_zero_of_lt _ hψ hw₁ hψ0 hmn)

/-- Quantitative Kacnel'son conditional-multiplier lifting when `ψ 0 = 0`. -/
theorem isConditionalMultiplier_of_le_mul_of_map_zero {β : ℕ → ℝ} [IsDiscWeight β] {C : ℝ}
    (hC : 1 ≤ C) (hle : ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n)
    {ψ w : ℂ → ℂ} (hψ : IsDiscSelfMap ψ) (hψ0 : ψ 0 = 0)
    (hw₁ : IsConditionalMultiplier (fun _ : ℕ ↦ (1 : ℝ)) ψ w) :
    IsConditionalMultiplier β ψ w := by
  obtain ⟨S, _, hS⟩ := exists_cond_clm_of_le_mul_of_map_zero hC hle hψ hψ0 hw₁
  exact ⟨hw₁.1, fun f ↦ ⟨S f, fun _ hz ↦ hS f hz⟩⟩

/-- Quantitative norm bound `‖conditionalMultiplierCLM β hψ hw‖ ≤ √C * ‖M_{w, ψ}^{(H²)}‖`. -/
theorem norm_conditionalMultiplierCLM_le_of_le_mul_of_map_zero {β : ℕ → ℝ} [IsDiscWeight β]
    {C : ℝ} (hC : 1 ≤ C) (hle : ∀ ⦃n m : ℕ⦄, n ≤ m → β m ≤ C * β n)
    {ψ w : ℂ → ℂ} (hψ : IsDiscSelfMap ψ) (hψ0 : ψ 0 = 0)
    (hw₁ : IsConditionalMultiplier (fun _ : ℕ ↦ (1 : ℝ)) ψ w)
    (hw : IsConditionalMultiplier β ψ w) :
    ‖conditionalMultiplierCLM β hψ hw‖ ≤
      Real.sqrt C * ‖conditionalMultiplierCLM (fun _ : ℕ ↦ (1 : ℝ)) hψ hw₁‖ := by
  obtain ⟨S, hSn, hSa⟩ := exists_cond_clm_of_le_mul_of_map_zero hC hle hψ hψ0 hw₁
  rwa [← eq_conditionalMultiplierCLM_of_apply_eq β hψ hw S hSa]

/-- **Kacnel'son Conditional Multiplier Lifting (Antitone Case)** when `ψ 0 = 0`. -/
theorem isConditionalMultiplier_of_antitone_of_map_zero {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : Antitone β) {ψ w : ℂ → ℂ} (hψ : IsDiscSelfMap ψ) (hψ0 : ψ 0 = 0)
    (hw₁ : IsConditionalMultiplier (fun _ : ℕ ↦ (1 : ℝ)) ψ w) :
    IsConditionalMultiplier β ψ w :=
  isConditionalMultiplier_of_le_mul_of_map_zero (le_rfl : (1 : ℝ) ≤ 1)
    (fun _ _ hnm ↦ by simpa using hβ hnm) hψ hψ0 hw₁

/-- Contractive norm preservation under Kacnel'son conditional-multiplier lifting. -/
theorem norm_conditionalMultiplierCLM_le_of_antitone_of_map_zero {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : Antitone β) {ψ w : ℂ → ℂ} (hψ : IsDiscSelfMap ψ) (hψ0 : ψ 0 = 0)
    (hw₁ : IsConditionalMultiplier (fun _ : ℕ ↦ (1 : ℝ)) ψ w)
    (hw : IsConditionalMultiplier β ψ w) :
    ‖conditionalMultiplierCLM β hψ hw‖ ≤
      ‖conditionalMultiplierCLM (fun _ : ℕ ↦ (1 : ℝ)) hψ hw₁‖ := by
  have h1 := norm_conditionalMultiplierCLM_le_of_le_mul_of_map_zero (le_rfl : (1 : ℝ) ≤ 1)
    (fun _ _ hnm ↦ by simpa using hβ hnm) hψ hψ0 hw₁ hw
  simpa using h1

end WeightedHardySpace

/-- **Kacnel'son Conditional Multiplier Lifting**: for any essentially decreasing disc weight `β`
and any origin-fixing holomorphic disc self-map `ψ` (`ψ 0 = 0`),
`IsConditionalMultiplier (fun _ ↦ 1) ψ w → IsConditionalMultiplier β ψ w`. -/
theorem IsEssentiallyDecreasing.isConditionalMultiplier_of_map_zero {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : IsEssentiallyDecreasing β) {ψ w : ℂ → ℂ} (hψ : IsDiscSelfMap ψ) (hψ0 : ψ 0 = 0)
    (hw₁ : IsConditionalMultiplier (fun _ : ℕ ↦ (1 : ℝ)) ψ w) :
    IsConditionalMultiplier β ψ w := by
  obtain ⟨C, hC, hle⟩ := hβ
  exact WeightedHardySpace.isConditionalMultiplier_of_le_mul_of_map_zero hC hle hψ hψ0 hw₁

end Complex
