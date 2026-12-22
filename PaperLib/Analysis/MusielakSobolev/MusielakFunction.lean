/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Function.NFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import PaperLib.Analysis.OrliczSobolev.Duality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized $N$-Functions, Musielak Domination, and Two-Point `(A1)` Regularity

Spatial- and two-point-dependent Krasnosel'skii--Rutickii $N$-functions on measurable spaces
`(X, Σ)` and open domains `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`), building directly on the
pointwise real $N$-function API in `PaperLib.MeasureTheory.Function.NFunction`:

1. **Generalized $N$-functions & densities (`IsGenNFunction`, `IsGenNFunctionDensity`)**:
   measurable families `Φ : X → ℝ → ℝ`, density-generated families `genNFunctionOfDensity`,
   flux `genFlux`, Carathéodory superposition measurability, uniform Simonenko/scaling/unit
   bounds on `S ⊆ X`, and symmetric two-point families `IsSymTwoPointNFunction` with diagonal
   trace `diagTrace`.
2. **Duality, reversed conjugate indices, and uniform Orlicz minorants**: Legendre--Fenchel
   complements `genComplement`, involutivity `genComplement_genComplement`, uniform scaling with
   reversed exponents `m / (m - 1) ≤ ℓ / (ℓ - 1)`, uniform unit bounds for complements, and
   explicit spatially independent minorants `uniformMinorant`.
3. **Musielak domination and growth comparisons**: uniform domination `UniformDomOn`,
   essentially slower growth at infinity `EssentialSlowGrowthOn`, near-zero vanishing
   `UniformVanishAtZeroOn`, and near-zero boundedness `UniformBoundedAtZeroOn`.
4. **Harjulehto--Hästö condition `(A1)` (`TwoPointA1`) & benchmark families**: homogeneous Orlicz,
   log-Hölder variable exponent, and `α`-Hölder double phase (`q / p ≤ 1 + α / d`), plus
   positive and negative witnesses.

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Measurability and generalized $N$-function basics -/

section Helpers

private lemma measurable_intervalIntegral_zero_of_continuousOn_Ioi {X : Type*} [MeasurableSpace X]
    {f : X → ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hmeas : ∀ s ∈ Ioi (0 : ℝ), Measurable fun x ↦ f x s)
    (hcont : ∀ x, ContinuousOn (f x) (Ioi 0)) :
    Measurable fun x ↦ ∫ s in (0 : ℝ)..b, f x s := by
  let u : Ioi (0 : ℝ) → X → ℝ := fun s x ↦ f x s.val
  have hu_meas : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x ↦ continuousOn_iff_continuous_domRestrict.1 (hcont x))
      (fun s ↦ hmeas s.val s.property)
  let κ : ℝ → Ioi (0 : ℝ) := fun t ↦
    ⟨if 0 < t then t else 1, by split_ifs with ht <;> [exact ht; exact zero_lt_one]⟩
  have hκ : Measurable κ :=
    (measurable_id.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const).subtype_mk
  let F : X × ℝ → ℝ := fun p ↦ if 0 < p.2 then f p.1 p.2 else 0
  have hF_eq : F = fun p ↦ if 0 < p.2 then Function.uncurry u (κ p.2, p.1) else 0 := by
    ext ⟨x, t⟩; dsimp [F, u, κ]; split_ifs with ht <;> rfl
  have hF_meas : Measurable F := by
    rw [hF_eq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (hu_meas.comp ((hκ.comp measurable_snd).prodMk measurable_fst)) measurable_const
  have hint_eq : ∀ x, ∫ s in (0 : ℝ)..b, f x s = ∫ s in Ioc 0 b, F (x, s) := fun x ↦ by
    rw [intervalIntegral.integral_of_le hb]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [F, hs.1]
  simp_rw [hint_eq]
  exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 b))
    hF_meas.stronglyMeasurable).measurable

end Helpers

section GenNFunction

/-- A measurable family `Φ : X → ℝ → ℝ` is a *generalized $N$-function* if `x ↦ Φ x t` is
measurable for each `t : ℝ` and `Φ x` is a real $N$-function for each `x : X`. -/
def IsGenNFunction {X : Type*} [MeasurableSpace X] (Φ : X → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, Measurable fun x ↦ Φ x t) ∧ (∀ x : X, IsNFunction (Φ x))

/-- Equivalence unfolding `MeasureTheory.IsGenNFunction`. -/
@[simp, grind =]
theorem isGenNFunction_iff {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ} : IsGenNFunction Φ ↔
    (∀ t : ℝ, Measurable fun x ↦ Φ x t) ∧ (∀ x : X, IsNFunction (Φ x)) := Iff.rfl

theorem IsGenNFunction.measurable_eval {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) (t : ℝ) : Measurable fun x ↦ Φ x t := hΦ.1 t

theorem IsGenNFunction.isNFunction {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) (x : X) : IsNFunction (Φ x) := hΦ.2 x

/-- Joint Carathéodory measurability of `(t, x) ↦ Φ x t` for a generalized $N$-function. -/
theorem IsGenNFunction.measurable_uncurry {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) : Measurable (Function.uncurry fun t x ↦ Φ x t) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun x ↦ (hΦ.isNFunction x).continuous) hΦ.measurable_eval

/-- Superposition measurability: `x ↦ Φ x (u x)` is measurable for any measurable `u`. -/
theorem IsGenNFunction.measurable_comp {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) {u : X → ℝ} (hu : Measurable u) : Measurable fun x ↦ Φ x (u x) :=
  hΦ.measurable_uncurry.comp (hu.prodMk measurable_id)

/-- Superposition `AEStronglyMeasurable`: `x ↦ Φ x (u x)` for a.e. strongly measurable `u`. -/
theorem IsGenNFunction.aestronglyMeasurable_comp {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) {μ : Measure X} {u : X → ℝ} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun x ↦ Φ x (u x)) μ :=
  (hΦ.measurable_uncurry.comp_aemeasurable (hu.aemeasurable.prodMk aemeasurable_id))
    |>.aestronglyMeasurable

/-- Any single real $N$-function induces a spatially constant generalized $N$-function. -/
theorem IsNFunction.isGenNFunction_const {X : Type*} [MeasurableSpace X] {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) : IsGenNFunction (fun _ : X ↦ Φ) :=
  ⟨fun _ ↦ measurable_const, fun _ ↦ hΦ⟩

/-- Multiplication by a positive measurable weight preserves `IsGenNFunction`. -/
theorem IsGenNFunction.const_mul {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) {V : X → ℝ} (hVm : Measurable V) (hVp : ∀ x, 0 < V x) :
    IsGenNFunction fun x t ↦ V x * Φ x t := by
  refine ⟨fun t ↦ hVm.mul (hΦ.measurable_eval t), fun x ↦ ?_⟩
  have hx := hΦ.isNFunction x
  rw [isNFunction_iff]
  refine ⟨fun t ↦ by dsimp only; rw [hx.map_neg],
    (hx.convexOn.smul (hVp x).le).congr fun t _ ↦ rfl,
    fun t ↦ by rw [mul_eq_zero, or_iff_right (hVp x).ne', hx.eq_zero_iff], ?_, ?_⟩
  · simpa [mul_div_assoc] using (hx.tendsto_div_nhdsWithin_zero).const_mul (V x)
  · simp_rw [mul_div_assoc]
    exact Tendsto.const_mul_atTop (hVp x) hx.tendsto_div_atTop

/-- The generalized $N$-function generated by a spatial multiplier family `a : X → ℝ → ℝ`. -/
def genNFunctionOfDensity {X : Type*} (a : X → ℝ → ℝ) (x : X) (t : ℝ) : ℝ :=
  nFunctionOfDensity (a x) t

theorem genNFunctionOfDensity_def {X : Type*} (a : X → ℝ → ℝ) :
    genNFunctionOfDensity a = fun x t ↦ nFunctionOfDensity (a x) t := rfl

@[simp, grind =]
theorem genNFunctionOfDensity_apply {X : Type*} (a : X → ℝ → ℝ) (x : X) (t : ℝ) :
    genNFunctionOfDensity a x t = nFunctionOfDensity (a x) t := rfl

/-- The odd monotone flux `genFlux a x t = t * a x |t|` for `t ≠ 0` and `0` at `t = 0`. -/
def genFlux {X : Type*} (a : X → ℝ → ℝ) (x : X) (t : ℝ) : ℝ :=
  if t = 0 then 0 else t * a x |t|

theorem genFlux_def {X : Type*} (a : X → ℝ → ℝ) (x : X) (t : ℝ) :
    genFlux a x t = if t = 0 then 0 else t * a x |t| := rfl

@[simp, grind =]
theorem genFlux_zero {X : Type*} (a : X → ℝ → ℝ) (x : X) : genFlux a x 0 = 0 := by
  simp [genFlux_def]

@[simp, grind =]
theorem genFlux_neg {X : Type*} (a : X → ℝ → ℝ) (x : X) (t : ℝ) :
    genFlux a x (-t) = -genFlux a x t := by
  by_cases ht : t = 0
  · simp [ht]
  · simp [genFlux_def, ht, neg_mul]

theorem genFlux_of_ne_zero {X : Type*} (a : X → ℝ → ℝ) (x : X) {t : ℝ} (ht : t ≠ 0) :
    genFlux a x t = t * a x |t| := by simp [genFlux_def, ht]

theorem genFlux_of_pos {X : Type*} (a : X → ℝ → ℝ) (x : X) {t : ℝ} (ht : 0 < t) :
    genFlux a x t = t * a x t := by simp [genFlux_def, ht.ne', abs_of_pos ht]

/-- A spatial density multiplier `a : X → ℝ → ℝ` is a *generalized $N$-function density* if
`x ↦ a x t` is measurable for each `t > 0` and `a x` satisfies `IsNFunctionDensity` with strictly
increasing `t ↦ t * a x t` on `(0, ∞)` for all `x`. -/
def IsGenNFunctionDensity {X : Type*} [MeasurableSpace X] (a : X → ℝ → ℝ) : Prop :=
  (∀ t > 0, Measurable fun x ↦ a x t) ∧
    (∀ x : X, IsNFunctionDensity (a x) ∧ StrictMonoOn (fun t ↦ t * a x t) (Ioi 0))

/-- Equivalence unfolding `MeasureTheory.IsGenNFunctionDensity`. -/
@[simp, grind =]
theorem isGenNFunctionDensity_iff {X : Type*} [MeasurableSpace X] {a : X → ℝ → ℝ} :
    IsGenNFunctionDensity a ↔
      (∀ t > 0, Measurable fun x ↦ a x t) ∧
        (∀ x : X, IsNFunctionDensity (a x) ∧ StrictMonoOn (fun t ↦ t * a x t) (Ioi 0)) :=
  Iff.rfl

theorem IsGenNFunctionDensity.measurable_eval {X : Type*} [MeasurableSpace X] {a : X → ℝ → ℝ}
    (ha : IsGenNFunctionDensity a) {t : ℝ} (ht : 0 < t) : Measurable fun x ↦ a x t := ha.1 t ht

theorem IsGenNFunctionDensity.isNFunctionDensity {X : Type*} [MeasurableSpace X] {a : X → ℝ → ℝ}
    (ha : IsGenNFunctionDensity a) (x : X) : IsNFunctionDensity (a x) := (ha.2 x).1

theorem IsGenNFunctionDensity.strictMonoOn_mul {X : Type*} [MeasurableSpace X] {a : X → ℝ → ℝ}
    (ha : IsGenNFunctionDensity a) (x : X) : StrictMonoOn (fun t ↦ t * a x t) (Ioi 0) :=
  (ha.2 x).2

/-- The primitive `genNFunctionOfDensity a` of a generalized $N$-density is a generalized
$N$-function. -/
theorem IsGenNFunctionDensity.isGenNFunction {X : Type*} [MeasurableSpace X] {a : X → ℝ → ℝ}
    (ha : IsGenNFunctionDensity a) : IsGenNFunction (genNFunctionOfDensity a) := by
  refine ⟨fun t ↦ ?_, fun x ↦ (ha.isNFunctionDensity x).isNFunction⟩
  simp_rw [genNFunctionOfDensity_apply, nFunctionOfDensity_def]
  exact measurable_intervalIntegral_zero_of_continuousOn_Ioi (abs_nonneg t)
    (fun s hs ↦ measurable_const.mul (ha.measurable_eval hs))
    (fun x ↦ (continuousOn_id.mul ((isNFunctionDensity_iff.1 (ha.isNFunctionDensity x)).1)).mono
      fun _ h ↦ h)

/-- Global continuity of the flux `genFlux a x` on `ℝ`. -/
theorem IsGenNFunctionDensity.continuous_flux {X : Type*} [MeasurableSpace X] {a : X → ℝ → ℝ}
    (ha : IsGenNFunctionDensity a) (x : X) : Continuous (genFlux a x) := by
  have hx := isNFunctionDensity_iff.1 (ha.isNFunctionDensity x)
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (continuousAt_id.mul ((hx.1.continuousAt (Ioi_mem_nhds (abs_pos.2 ht.ne))).comp
      (continuous_abs.continuousAt))).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp [genFlux_of_ne_zero a x hs.ne]
  · rw [ContinuousAt, genFlux_zero]
    have hnhds : Tendsto (fun s : ℝ ↦ |s| * a x |s|) (𝓝[≠] 0) (𝓝 0) := by
      refine hx.2.2.2.1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [abs_zero] using
          (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds) ?_)
      rw [eventually_nhdsWithin_iff]
      exact Eventually.of_forall fun _ hs ↦ abs_pos.2 hs
    rw [Metric.tendsto_nhdsWithin_nhds] at hnhds
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := hnhds ε hε
    refine Eventually.mono (Metric.ball_mem_nhds 0 hδ) fun s hs ↦ ?_
    by_cases hs0 : s = 0
    · simpa [hs0] using hε
    · have h1 := hδ_spec hs0 hs
      simpa only [Real.dist_eq, sub_zero, genFlux_of_ne_zero a x hs0, abs_mul,
        abs_of_pos (hx.2.1 |s| (abs_pos.2 hs0)), abs_abs] using h1
  · refine (continuousAt_id.mul ((hx.1.continuousAt (Ioi_mem_nhds ht)).comp_of_eq
      continuous_abs.continuousAt (abs_of_pos ht))).congr ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp [genFlux_of_ne_zero a x hs.ne']

/-- Global derivative identity `HasDerivAt (genNFunctionOfDensity a x) (genFlux a x t) t`. -/
theorem IsGenNFunctionDensity.hasDerivAt {X : Type*} [MeasurableSpace X] {a : X → ℝ → ℝ}
    (ha : IsGenNFunctionDensity a) (x : X) (t : ℝ) :
    HasDerivAt (genNFunctionOfDensity a x) (genFlux a x t) t := by
  have hd := (ha.isNFunctionDensity x).hasDerivAt_all t
  rw [genNFunctionOfDensity_def]
  change HasDerivAt (nFunctionOfDensity (a x)) (genFlux a x t) t
  by_cases ht : t = 0
  · subst ht; simpa using hd
  · simpa [genFlux_of_ne_zero a x ht] using hd

/-- Measurability of `x ↦ genFlux a x t` for every `t : ℝ`. -/
theorem IsGenNFunctionDensity.measurable_flux_eval {X : Type*} [MeasurableSpace X] {a : X → ℝ → ℝ}
    (ha : IsGenNFunctionDensity a) (t : ℝ) : Measurable fun x ↦ genFlux a x t := by
  by_cases ht : t = 0
  · simp [ht, measurable_const]
  · simp_rw [genFlux_of_ne_zero a _ ht]
    exact measurable_const.mul (ha.measurable_eval (abs_pos.2 ht))

/-- Carathéodory superposition measurability for `x ↦ genFlux a x (u x)`. -/
theorem IsGenNFunctionDensity.aestronglyMeasurable_flux_comp {X : Type*} [MeasurableSpace X]
    {a : X → ℝ → ℝ} (ha : IsGenNFunctionDensity a) {μ : Measure X} {u : X → ℝ}
    (hu : AEStronglyMeasurable u μ) : AEStronglyMeasurable (fun x ↦ genFlux a x (u x)) μ :=
  ((measurable_uncurry_of_continuous_of_measurable
    (fun x ↦ ha.continuous_flux x) ha.measurable_flux_eval).comp_aemeasurable
    (hu.aemeasurable.prodMk aemeasurable_id)).aestronglyMeasurable

/-- Strict monotonicity of `genFlux a x` on `ℝ`. -/
theorem IsGenNFunctionDensity.strictMono_flux {X : Type*} [MeasurableSpace X] {a : X → ℝ → ℝ}
    (ha : IsGenNFunctionDensity a) (x : X) : StrictMono (genFlux a x) := by
  have hx := isNFunctionDensity_iff.1 (ha.isNFunctionDensity x)
  have hsm := ha.strictMonoOn_mul x
  have hpos : ∀ {u : ℝ}, 0 < u → 0 < genFlux a x u := fun hu ↦ by
    rw [genFlux_of_pos a x hu]; exact mul_pos hu (hx.2.1 _ hu)
  intro u v huv
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rcases lt_trichotomy v 0 with hv | rfl | hv
    · have h1 := hsm (abs_pos.2 hv.ne) (abs_pos.2 hu.ne)
        (by linarith [abs_of_neg hu, abs_of_neg hv])
      dsimp only at h1
      rw [abs_of_neg hu, abs_of_neg hv] at h1
      rw [genFlux_of_ne_zero a x hu.ne, genFlux_of_ne_zero a x hv.ne,
        abs_of_neg hu, abs_of_neg hv]
      linarith
    · rw [genFlux_zero, ← neg_pos, ← genFlux_neg]; exact hpos (neg_pos.2 hu)
    · have hneg : genFlux a x u < 0 := by
        rw [← neg_pos, ← genFlux_neg]; exact hpos (neg_pos.2 hu)
      exact hneg.trans (hpos hv)
  · rw [genFlux_zero]; exact hpos huv
  · rw [genFlux_of_pos a x hu, genFlux_of_pos a x (hu.trans huv)]
    exact hsm hu (hu.trans huv) huv

/-- Uniform Simonenko bounds for `(a, Φ)` on `S ⊆ X` with exponents `(ℓ, m)`. -/
def HasUniformSimonenkoBoundsOn {X : Type*} (S : Set X) (a Φ : X → ℝ → ℝ) (ℓ m : ℝ) : Prop :=
  ∀ x ∈ S, HasSimonenkoBounds (a x) (Φ x) ℓ m

@[simp, grind =]
theorem hasUniformSimonenkoBoundsOn_iff {X : Type*} {S : Set X} {a Φ : X → ℝ → ℝ} {ℓ m : ℝ} :
    HasUniformSimonenkoBoundsOn S a Φ ℓ m ↔ ∀ x ∈ S, HasSimonenkoBounds (a x) (Φ x) ℓ m :=
  Iff.rfl

/-- Uniform Fukagai--Narukawa scaling bounds for `Φ` on `S ⊆ X` with exponents `(ℓ, m)`. -/
def HasUniformScalingBoundsOn {X : Type*} (S : Set X) (Φ : X → ℝ → ℝ) (ℓ m : ℝ) : Prop :=
  ∀ x ∈ S, HasScalingBounds (Φ x) ℓ m

@[simp, grind =]
theorem hasUniformScalingBoundsOn_iff {X : Type*} {S : Set X} {Φ : X → ℝ → ℝ} {ℓ m : ℝ} :
    HasUniformScalingBoundsOn S Φ ℓ m ↔ ∀ x ∈ S, HasScalingBounds (Φ x) ℓ m := Iff.rfl

theorem HasUniformScalingBoundsOn.mono {X : Type*} {S T : Set X} {Φ : X → ℝ → ℝ} {ℓ m : ℝ}
    (h : HasUniformScalingBoundsOn T Φ ℓ m) (hST : S ⊆ T) :
    HasUniformScalingBoundsOn S Φ ℓ m := fun x hx ↦ h x (hST hx)

/-- Uniform Simonenko bounds induce uniform scaling bounds on `genNFunctionOfDensity a`. -/
theorem HasUniformSimonenkoBoundsOn.hasUniformScalingBoundsOn {X : Type*} [MeasurableSpace X]
    {S : Set X} {a : X → ℝ → ℝ} {ℓ m : ℝ} (ha : IsGenNFunctionDensity a) (hℓ : 0 < ℓ)
    (hℓm : ℓ ≤ m) (hsim : HasUniformSimonenkoBoundsOn S a (genNFunctionOfDensity a) ℓ m) :
    HasUniformScalingBoundsOn S (genNFunctionOfDensity a) ℓ m := fun x hx ↦
  (ha.isNFunctionDensity x).hasScalingBounds hℓ hℓm (hsim x hx)

/-- Pointwise Legendre--Fenchel complement `genComplement Φ x s = nComplement (Φ x) s`. -/
def genComplement {X : Type*} (Φ : X → ℝ → ℝ) (x : X) (s : ℝ) : ℝ := nComplement (Φ x) s

theorem genComplement_def {X : Type*} (Φ : X → ℝ → ℝ) :
    genComplement Φ = fun x s ↦ nComplement (Φ x) s := rfl

@[simp, grind =]
theorem genComplement_apply {X : Type*} (Φ : X → ℝ → ℝ) (x : X) (s : ℝ) :
    genComplement Φ x s = nComplement (Φ x) s := rfl

/-- Uniform unit-level bounds `(ℬ_f)` on `S ⊆ X`: `0 < C₁ ≤ C₂` and `C₁ ≤ Φ x 1 ≤ C₂`. -/
def UniformUnitBoundsOn {X : Type*} (S : Set X) (Φ : X → ℝ → ℝ) (C₁ C₂ : ℝ) : Prop :=
  0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ x ∈ S, C₁ ≤ Φ x 1 ∧ Φ x 1 ≤ C₂

@[simp, grind =]
theorem uniformUnitBoundsOn_iff {X : Type*} {S : Set X} {Φ : X → ℝ → ℝ} {C₁ C₂ : ℝ} :
    UniformUnitBoundsOn S Φ C₁ C₂ ↔
      0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ x ∈ S, C₁ ≤ Φ x 1 ∧ Φ x 1 ≤ C₂ := Iff.rfl

theorem UniformUnitBoundsOn.mono {X : Type*} {S T : Set X} {Φ : X → ℝ → ℝ} {C₁ C₂ : ℝ}
    (h : UniformUnitBoundsOn T Φ C₁ C₂) (hST : S ⊆ T) : UniformUnitBoundsOn S Φ C₁ C₂ :=
  ⟨h.1, h.2.1, fun x hx ↦ h.2.2 x (hST hx)⟩

/-- Symmetric two-point generalized $N$-function on `X × X`. -/
def IsSymTwoPointNFunction {X : Type*} [MeasurableSpace X] (G : X → X → ℝ → ℝ) : Prop :=
  IsGenNFunction (fun p : X × X ↦ G p.1 p.2) ∧ ∀ x y : X, ∀ t : ℝ, G x y t = G y x t

@[simp, grind =]
theorem isSymTwoPointNFunction_iff {X : Type*} [MeasurableSpace X] {G : X → X → ℝ → ℝ} :
    IsSymTwoPointNFunction G ↔
      IsGenNFunction (fun p : X × X ↦ G p.1 p.2) ∧ ∀ x y : X, ∀ t : ℝ, G x y t = G y x t :=
  Iff.rfl

theorem IsSymTwoPointNFunction.isGenNFunction {X : Type*} [MeasurableSpace X]
    {G : X → X → ℝ → ℝ} (hG : IsSymTwoPointNFunction G) :
    IsGenNFunction fun p : X × X ↦ G p.1 p.2 := hG.1

theorem IsSymTwoPointNFunction.symm {X : Type*} [MeasurableSpace X] {G : X → X → ℝ → ℝ}
    (hG : IsSymTwoPointNFunction G) (x y : X) (t : ℝ) : G x y t = G y x t := hG.2 x y t

/-- Diagonal trace `diagTrace G x t = G x x t` of a two-point kernel. -/
def diagTrace {X : Type*} (G : X → X → ℝ → ℝ) (x : X) (t : ℝ) : ℝ := G x x t

theorem diagTrace_def {X : Type*} (G : X → X → ℝ → ℝ) : diagTrace G = fun x t ↦ G x x t := rfl

@[simp, grind =]
theorem diagTrace_apply {X : Type*} (G : X → X → ℝ → ℝ) (x : X) (t : ℝ) :
    diagTrace G x t = G x x t := rfl

/-- The diagonal trace `diagTrace G` is a generalized $N$-function on `X`. -/
theorem IsSymTwoPointNFunction.diagTrace_isGenNFunction {X : Type*} [MeasurableSpace X]
    {G : X → X → ℝ → ℝ} (hG : IsSymTwoPointNFunction G) : IsGenNFunction (diagTrace G) :=
  ⟨fun t ↦ (hG.isGenNFunction.measurable_eval t).comp (measurable_id.prodMk measurable_id),
    fun x ↦ hG.isGenNFunction.isNFunction (x, x)⟩

end GenNFunction

/-! ### 2. Complements, reversed conjugate indices, and uniform Orlicz minorants -/

section ComplementAndMinorant

/-- Stability and measurability of `genComplement Φ` as a generalized $N$-function. -/
theorem IsGenNFunction.genComplement {X : Type*} [MeasurableSpace X] {Φ : X → ℝ → ℝ}
    (hΦ : IsGenNFunction Φ) : IsGenNFunction (MeasureTheory.genComplement Φ) := by
  refine ⟨fun s ↦ ?_, fun x ↦ (hΦ.isNFunction x).nComplement⟩
  have heq : (fun x ↦ MeasureTheory.genComplement Φ x s) =
      fun x ↦ (⨆ q : {q : ℚ // 0 ≤ q}, ENNReal.ofReal ((q.val : ℝ) * |s| - Φ x q.val)).toReal := by
    ext x
    rw [genComplement_apply]
    have hx := hΦ.isNFunction x
    have hsup : (⨆ q : {q : ℚ // 0 ≤ q}, ENNReal.ofReal ((q.val : ℝ) * |s| - Φ x q.val)) =
        ENNReal.ofReal (nComplement (Φ x) s) := by
      refine le_antisymm (iSup_le fun q ↦ ENNReal.ofReal_le_ofReal
        (hx.sub_le_nComplement (Rat.cast_nonneg.2 q.property) s)) ?_
      have hne : (⨆ q : {q : ℚ // 0 ≤ q}, ENNReal.ofReal ((q.val : ℝ) * |s| - Φ x q.val)) ≠ ∞ :=
        ((iSup_le fun q ↦ ENNReal.ofReal_le_ofReal
          (hx.sub_le_nComplement (Rat.cast_nonneg.2 q.property) s)).trans_lt
          ENNReal.ofReal_lt_top).ne
      rw [ENNReal.ofReal_le_iff_le_toReal hne, nComplement_def]
      refine csSup_le ⟨0, 0, le_rfl, by simp [hx.map_zero]⟩ fun _ ⟨t, ht, h⟩ ↦ ?_
      subst h
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hcont : Continuous (fun τ : ℝ ↦ τ * |s| - Φ x τ) :=
        (continuous_id.mul continuous_const).sub hx.continuous
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := t)) ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + δ by linarith)
      have hq_nn : 0 ≤ q := Rat.cast_nonneg.1 (ht.trans hq1.le)
      have hdist : dist (q : ℝ) t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hq1)]; linarith
      have hv := hball hdist
      rw [Real.dist_eq, abs_lt] at hv
      have hle : ENNReal.ofReal ((q : ℝ) * |s| - Φ x q) ≤
          ⨆ r : {r : ℚ // 0 ≤ r}, ENNReal.ofReal ((r.val : ℝ) * |s| - Φ x r.val) :=
        le_iSup (fun r : {r : ℚ // 0 ≤ r} ↦ ENNReal.ofReal ((r.val : ℝ) * |s| - Φ x r.val))
          ⟨q, hq_nn⟩
      have hle' := (ENNReal.ofReal_le_iff_le_toReal hne).1 hle
      linarith
    rw [hsup, ENNReal.toReal_ofReal (hx.nComplement_nonneg s)]
  rw [heq]
  exact Measurable.ennreal_toReal (Measurable.iSup fun q ↦
    ENNReal.measurable_ofReal.comp (measurable_const.sub (hΦ.measurable_eval q.val)))

/-- Legendre--Fenchel biconjugation `genComplement (genComplement Φ) = Φ`. -/
theorem IsGenNFunction.genComplement_genComplement {X : Type*} [MeasurableSpace X]
    {Φ : X → ℝ → ℝ} (hΦ : IsGenNFunction Φ) :
    MeasureTheory.genComplement (MeasureTheory.genComplement Φ) = Φ :=
  funext fun x ↦ (hΦ.isNFunction x).nComplement_nComplement

/-- Flux complement estimate: `genComplement Φ x (genFlux a x t) ≤ (m - 1) * Φ x t`. -/
theorem HasUniformSimonenkoBoundsOn.genComplement_flux_le {X : Type*} [MeasurableSpace X]
    {S : Set X} {a : X → ℝ → ℝ} {ℓ m : ℝ} (ha : IsGenNFunctionDensity a)
    (hsim : HasUniformSimonenkoBoundsOn S a (genNFunctionOfDensity a) ℓ m)
    {x : X} (hx : x ∈ S) (t : ℝ) :
    MeasureTheory.genComplement (genNFunctionOfDensity a) x (genFlux a x t) ≤
      (m - 1) * genNFunctionOfDensity a x t := by
  simp only [genComplement_apply, genNFunctionOfDensity_def]
  by_cases ht : t = 0
  · subst ht
    rw [genFlux_zero, (ha.isNFunctionDensity x).isNFunction.nComplement_zero,
      nFunctionOfDensity_zero, mul_zero]
  · have hpos := (ha.isNFunctionDensity x).nComplement_mul_density_le (hsim x hx) (abs_pos.2 ht)
    have hflux : |genFlux a x t| = a x |t| * |t| := by
      rw [genFlux_of_ne_zero a x ht, abs_mul, abs_of_pos ((isNFunctionDensity_iff.1
        (ha.isNFunctionDensity x)).2.1 |t| (abs_pos.2 ht)), mul_comm]
    rw [← nFunctionOfDensity_abs, ← nComplement_abs (nFunctionOfDensity (a x)), hflux]
    exact hpos

/-- Reversed conjugate scaling bounds `(m / (m - 1), ℓ / (ℓ - 1))` for `genComplement Φ`. -/
theorem HasUniformScalingBoundsOn.genComplement {X : Type*} [MeasurableSpace X] {S : Set X}
    {Φ : X → ℝ → ℝ} {ℓ m : ℝ} (hΦ : IsGenNFunction Φ) (hℓ1 : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hsc : HasUniformScalingBoundsOn S Φ ℓ m) :
    HasUniformScalingBoundsOn S (MeasureTheory.genComplement Φ) (m / (m - 1)) (ℓ / (ℓ - 1)) :=
  fun x hx ↦ (hsc x hx).hasScalingBounds_nComplement (hΦ.isNFunction x) hℓ1 hℓm

/-- Converse Simonenko bounds from Fukagai--Narukawa scaling bounds on a density primitive. -/
theorem IsNFunctionDensity.hasSimonenkoBounds_of_hasScalingBounds {ϕ : ℝ → ℝ}
    (hϕ : IsNFunctionDensity ϕ) {ℓ m : ℝ} (hℓm : ℓ ≤ m)
    (hsc : HasScalingBounds (nFunctionOfDensity ϕ) ℓ m) :
    HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) ℓ m := by
  rw [hasScalingBounds_iff] at hsc
  rw [hasSimonenkoBounds_iff]
  intro t ht
  have hd : ∀ p : ℝ, HasDerivAt (fun τ ↦ nFunctionOfDensity ϕ τ * τ ^ (-p))
      (t ^ (-p - 1) * (ϕ t * t ^ 2 - p * nFunctionOfDensity ϕ t)) t := fun p ↦ by
    convert (hϕ.hasDerivAt ht).mul (Real.hasDerivAt_rpow_const (p := -p) (Or.inl ht.ne')) using 1
    have hp : t * t ^ (-p) = t ^ (-p - 1) * t ^ 2 := by
      rw [mul_comm t, ← Real.rpow_add_one ht.ne', ← Real.rpow_two, ← Real.rpow_add ht]; ring_nf
    linear_combination -(ϕ t) * hp
  have hsc_cmp : ∀ τ > t, nFunctionOfDensity ϕ t * t ^ (-ℓ) ≤
      nFunctionOfDensity ϕ τ * τ ^ (-ℓ) ∧
      nFunctionOfDensity ϕ τ * τ ^ (-m) ≤ nFunctionOfDensity ϕ t * t ^ (-m) := by
    intro τ hτ
    have hτpos := ht.trans hτ
    have hr1 : 1 ≤ τ / t := (one_le_div ht).2 hτ.le
    obtain ⟨h1, h2⟩ := hsc t ht.le (τ / t) (div_nonneg hτpos.le ht.le)
    rw [simonenkoLower_of_one_le hℓm hr1, mul_div_cancel₀ _ ht.ne'] at h1
    rw [simonenkoUpper_of_one_le hℓm hr1, mul_div_cancel₀ _ ht.ne'] at h2
    refine ⟨?_, ?_⟩
    · rw [Real.rpow_neg ht.le, Real.rpow_neg hτpos.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hτpos _)]
      rw [Real.div_rpow hτpos.le ht.le, div_mul_eq_mul_div,
        div_le_iff₀ (Real.rpow_pos_of_pos ht _)] at h1
      linarith
    · rw [Real.rpow_neg ht.le, Real.rpow_neg hτpos.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hτpos _) (Real.rpow_pos_of_pos ht _)]
      rw [Real.div_rpow hτpos.le ht.le, div_mul_eq_mul_div,
        le_div_iff₀ (Real.rpow_pos_of_pos ht _)] at h2
      linarith
  have hlo : 0 ≤ t ^ (-ℓ - 1) * (ϕ t * t ^ 2 - ℓ * nFunctionOfDensity ϕ t) :=
    ge_of_tendsto (hd ℓ).tendsto_slope_zero_right
      (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ mul_nonneg (inv_nonneg.2 hh.le)
        (sub_nonneg.2 (hsc_cmp (t + h) (lt_add_of_pos_right t hh)).1))
  have hhi : t ^ (-m - 1) * (ϕ t * t ^ 2 - m * nFunctionOfDensity ϕ t) ≤ 0 :=
    le_of_tendsto (hd m).tendsto_slope_zero_right
      (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.2 hh.le) (sub_nonpos.2 (hsc_cmp (t + h) (lt_add_of_pos_right t hh)).2))
  refine ⟨?_, ?_⟩
  · linarith [nonneg_of_mul_nonneg_right hlo (Real.rpow_pos_of_pos ht _)]
  · linarith [nonpos_of_mul_nonpos_right hhi (Real.rpow_pos_of_pos ht _)]

/-- Two-sided power sandwich from uniform scaling bounds and uniform unit bounds. -/
theorem HasUniformScalingBoundsOn.sandwich_of_unitBounds {X : Type*} [MeasurableSpace X]
    {S : Set X} {Φ : X → ℝ → ℝ} {ℓ m C₁ C₂ : ℝ} (hΦ : IsGenNFunction Φ)
    (hsc : HasUniformScalingBoundsOn S Φ ℓ m) (hb : UniformUnitBoundsOn S Φ C₁ C₂)
    {x : X} (hx : x ∈ S) (t : ℝ) :
    C₁ * simonenkoLower ℓ m |t| ≤ Φ x t ∧ Φ x t ≤ C₂ * simonenkoUpper ℓ m |t| := by
  obtain ⟨h1, h2⟩ := hasScalingBounds_iff.1 (hsc x hx) 1 zero_le_one |t| (abs_nonneg t)
  rw [one_mul] at h1 h2
  rw [← (hΦ.isNFunction x).abs t]
  obtain ⟨hC₁, hC₂⟩ := hb.2.2 x hx
  have hlo : C₁ * simonenkoLower ℓ m |t| ≤ Φ x 1 * simonenkoLower ℓ m |t| :=
    mul_le_mul_of_nonneg_right hC₁ (simonenkoLower_nonneg _ _ (abs_nonneg t))
  have hhi : Φ x 1 * simonenkoUpper ℓ m |t| ≤ C₂ * simonenkoUpper ℓ m |t| :=
    mul_le_mul_of_nonneg_right hC₂ (simonenkoUpper_nonneg _ _ (abs_nonneg t))
  exact ⟨hlo.trans (by rw [mul_comm]; exact h1), h2.trans (by rw [mul_comm]; exact hhi)⟩

/-- Explicit uniform unit-level bounds `(ℬ_f)` for the conjugate `genComplement Φ`. -/
theorem HasUniformScalingBoundsOn.genComplement_unitBounds {X : Type*} [MeasurableSpace X]
    {S : Set X} {Φ : X → ℝ → ℝ} {ℓ m C₁ C₂ : ℝ} (hΦ : IsGenNFunction Φ) (hℓ1 : 1 < ℓ)
    (hℓm : ℓ ≤ m) (hsc : HasUniformScalingBoundsOn S Φ ℓ m)
    (hb : UniformUnitBoundsOn S Φ C₁ C₂) :
    UniformUnitBoundsOn S (MeasureTheory.genComplement Φ)
      (min 1 ((2 * C₂) ^ (-(1 / (ℓ - 1)))) / 2)
      (max 1 ((C₁⁻¹) ^ (1 / (ℓ - 1)))) := by
  have hℓ := lt_trans zero_lt_one hℓ1
  have hℓ_sub := sub_pos.2 hℓ1
  have hC₁ : 0 < C₁ := hb.1
  have hC₂ : 0 < C₂ := lt_of_lt_of_le hC₁ hb.2.1
  let t₀ : ℝ := min 1 ((2 * C₂) ^ (-(1 / (ℓ - 1))))
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
  refine ⟨half_pos ht₀_pos,
    (half_le_self ht₀_pos.le).trans (ht₀_le1.trans (le_max_left _ _)), fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hup := (hsc.sandwich_of_unitBounds hΦ hb hx t₀).2
    rw [abs_of_pos ht₀_pos, simonenkoUpper_of_le_one hℓ hℓm ht₀_pos.le ht₀_le1] at hup
    have ht₀_rpow : t₀ ^ (ℓ - 1) ≤ (2 * C₂)⁻¹ := by
      have hle := Real.rpow_le_rpow ht₀_pos.le (min_le_right 1 ((2 * C₂) ^ (-(1 / (ℓ - 1)))))
        hℓ_sub.le
      rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * C₂),
        neg_mul, div_mul_cancel₀ _ hℓ_sub.ne', Real.rpow_neg_one] at hle
      exact hle
    have hpow : t₀ ^ ℓ = t₀ * t₀ ^ (ℓ - 1) := by
      rw [← Real.rpow_one_add' ht₀_pos.le (by linarith), add_sub_cancel]
    have hΦt₀ : Φ x t₀ ≤ t₀ / 2 := hup.trans (by
      rw [hpow, mul_left_comm]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ht₀_rpow hC₂.le) ht₀_pos.le).trans_eq
        (by field_simp [hC₂.ne']))
    have hsub := (hΦ.isNFunction x).sub_le_nComplement ht₀_pos.le 1
    rw [abs_one, mul_one, ← genComplement_apply] at hsub
    linarith
  · rw [genComplement_apply, nComplement_def]
    refine csSup_le ⟨0, 0, le_rfl, by simp [(hΦ.isNFunction x).map_zero]⟩ fun _ ⟨t, ht, h⟩ ↦ ?_
    subst h; rw [abs_one, mul_one]
    rcases le_or_gt t 1 with ht1 | ht1
    · linarith [(hΦ.isNFunction x).nonneg t, le_max_left 1 ((C₁⁻¹) ^ (1 / (ℓ - 1)))]
    · rcases le_or_gt t (max 1 ((C₁⁻¹) ^ (1 / (ℓ - 1)))) with htb | htb
      · linarith [(hΦ.isNFunction x).nonneg t]
      · have hlow := (hsc.sandwich_of_unitBounds hΦ hb hx t).1
        rw [abs_of_pos (zero_lt_one.trans ht1), simonenkoLower_of_one_le hℓm ht1.le] at hlow
        have ht_ge : (C₁⁻¹) ^ (1 / (ℓ - 1)) ≤ t := (le_max_right _ _).trans htb.le
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.2 hC₁.le) _) ht_ge hℓ_sub.le
        rw [← Real.rpow_mul (inv_nonneg.2 hC₁.le), one_div_mul_cancel hℓ_sub.ne',
          Real.rpow_one] at hrpow
        have hpow : t ^ ℓ = t * t ^ (ℓ - 1) := by
          rw [← Real.rpow_one_add' (zero_le_one.trans ht1.le) (by linarith), add_sub_cancel]
        have hct : t ≤ C₁ * t ^ ℓ := by
          rw [hpow, mul_left_comm]
          exact le_mul_of_one_le_right (zero_le_one.trans ht1.le)
            ((inv_le_iff_one_le_mul₀' hC₁).1 hrpow)
        have hle_max : 0 ≤ max 1 ((C₁⁻¹) ^ (1 / (ℓ - 1))) := zero_le_one.trans (le_max_left _ _)
        linarith

/-- Density generating the uniform spatially independent minorant `uniformMinorant ℓ m`. -/
def uniformMinorantDensity (ℓ m τ : ℝ) : ℝ := min (τ ^ (ℓ - 2)) (τ ^ (m - 2))

/-- Spatially independent real $N$-function `M₀(t) = ∫₀^{|t|} min (τ^{ℓ-1}) (τ^{m-1}) dτ`. -/
def uniformMinorant (ℓ m t : ℝ) : ℝ := nFunctionOfDensity (uniformMinorantDensity ℓ m) t

theorem uniformMinorant_def (ℓ m t : ℝ) :
    uniformMinorant ℓ m t = nFunctionOfDensity (uniformMinorantDensity ℓ m) t := rfl

private lemma mul_uniformMinorantDensity_of_pos {ℓ m τ : ℝ} (hτ : 0 < τ) :
    τ * uniformMinorantDensity ℓ m τ = min (τ ^ (ℓ - 1)) (τ ^ (m - 1)) := by
  rw [uniformMinorantDensity, mul_min_of_nonneg _ _ hτ.le]
  congr 1 <;> rw [mul_comm, ← Real.rpow_add_one hτ.ne'] <;> ring_nf

/-- `uniformMinorantDensity ℓ m` satisfies `IsNFunctionDensity` when `1 < ℓ ≤ m`. -/
theorem isNFunctionDensity_uniformMinorantDensity {ℓ m : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) :
    IsNFunctionDensity (uniformMinorantDensity ℓ m) := by
  have hm := lt_of_lt_of_le hℓ hℓm
  have hℓ1 : 0 < ℓ - 1 := sub_pos.2 hℓ
  have hm1 : 0 < m - 1 := sub_pos.2 hm
  rw [isNFunctionDensity_iff]
  refine ⟨?_, fun τ hτ ↦ lt_min (Real.rpow_pos_of_pos hτ _) (Real.rpow_pos_of_pos hτ _),
    ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun τ : ℝ ↦ τ ^ (ℓ - 2)) (Ioi 0) :=
      continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.ne'
    have h2 : ContinuousOn (fun τ : ℝ ↦ τ ^ (m - 2)) (Ioi 0) :=
      continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.ne'
    exact fun τ hτ ↦ (h1 τ hτ).min (h2 τ hτ)
  · intro a ha b _ hab
    dsimp only
    rw [mul_uniformMinorantDensity_of_pos ha,
      mul_uniformMinorantDensity_of_pos (lt_of_lt_of_le ha hab)]
    exact min_le_min (Real.rpow_le_rpow ha.le hab hℓ1.le) (Real.rpow_le_rpow ha.le hab hm1.le)
  · rw [tendsto_congr' (eventually_nhdsWithin_of_forall fun _ ht ↦
        mul_uniformMinorantDensity_of_pos ht)]
    have h0 : Tendsto (fun τ : ℝ ↦ τ ^ (ℓ - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hℓ1.ne'] using (Real.continuousAt_rpow_const 0 (ℓ - 1)
        (Or.inr hℓ1.le)).tendsto.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun τ hτ ↦ by
      rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg hτ.le _) (Real.rpow_nonneg hτ.le _))]
      exact min_le_left _ _) h0
  · rw [tendsto_congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
        mul_uniformMinorantDensity_of_pos ht)]
    refine tendsto_atTop.2 fun b ↦ ?_
    exact ((tendsto_atTop.1 (tendsto_rpow_atTop hℓ1) b).and
      (tendsto_atTop.1 (tendsto_rpow_atTop hm1) b)).mono fun _ ⟨h1, h2⟩ ↦ le_min h1 h2

/-- Closed formula for `uniformMinorant ℓ m t` for `t ≥ 0` and `1 < ℓ ≤ m`. -/
theorem uniformMinorant_eq_of_nonneg {ℓ m t : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (ht : 0 ≤ t) :
    uniformMinorant ℓ m t =
      if t ≤ 1 then t ^ m / m else 1 / m + (t ^ ℓ - 1) / ℓ := by
  have hm := lt_of_lt_of_le hℓ hℓm
  rw [uniformMinorant_def, nFunctionOfDensity_of_nonneg _ ht]
  have hint_le1 : ∀ u, 0 ≤ u → u ≤ 1 →
      ∫ s in (0 : ℝ)..u, s * uniformMinorantDensity ℓ m s = u ^ m / m := fun u hu0 hu1 ↦ by
    have hcon : EqOn (fun s ↦ s * uniformMinorantDensity ℓ m s) (fun s ↦ s ^ (m - 1))
        (uIcc 0 u) := fun s hs ↦ by
      rw [uIcc_of_le hu0] at hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simp [Real.zero_rpow (sub_pos.2 hm).ne']
      · dsimp only
        rw [mul_uniformMinorantDensity_of_pos hs0, min_eq_right
          (Real.rpow_le_rpow_of_exponent_ge hs0 (hs.2.trans hu1) (by linarith))]
    rw [integral_congr hcon, integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow (zero_lt_one.trans hm).ne', sub_add_cancel]
  split_ifs with ht1
  · exact hint_le1 t ht ht1
  · push Not at ht1
    have hcon_all : ∀ u ≥ 0,
        (∫ s in (0 : ℝ)..u, s * uniformMinorantDensity ℓ m s) =
          ∫ s in (0 : ℝ)..u, min (s ^ (ℓ - 1)) (s ^ (m - 1)) := fun u hu ↦
      integral_congr fun s hs ↦ by
        rw [uIcc_of_le hu] at hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simp [Real.zero_rpow (sub_pos.2 hℓ).ne', Real.zero_rpow (sub_pos.2 hm).ne']
        · exact mul_uniformMinorantDensity_of_pos hs0
    have hcont : Continuous fun s : ℝ ↦ min (s ^ (ℓ - 1)) (s ^ (m - 1)) :=
      (Real.continuous_rpow_const (sub_nonneg.2 hℓ.le)).min
        (Real.continuous_rpow_const (sub_nonneg.2 hm.le))
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 1) (hcont.intervalIntegrable (μ := volume) 1 t)
    have h01 : ∫ s in (0 : ℝ)..1, min (s ^ (ℓ - 1)) (s ^ (m - 1)) = 1 / m := by
      rw [← hcon_all 1 zero_le_one, hint_le1 1 zero_le_one le_rfl, Real.one_rpow]
    have h1t : ∫ s in (1 : ℝ)..t, min (s ^ (ℓ - 1)) (s ^ (m - 1)) = (t ^ ℓ - 1) / ℓ := by
      have hcon : EqOn (fun s ↦ min (s ^ (ℓ - 1)) (s ^ (m - 1))) (fun s ↦ s ^ (ℓ - 1))
          (uIcc 1 t) := fun s hs ↦ by
        rw [uIcc_of_le ht1.le] at hs
        exact min_eq_left (Real.rpow_le_rpow_of_exponent_le hs.1 (by linarith))
      rw [integral_congr hcon, integral_rpow (Or.inl (by linarith))]
      simp [Real.one_rpow, sub_add_cancel]
    rw [hcon_all t ht, ← hadd, h01, h1t]

/-- `uniformMinorant ℓ m` satisfies `HasSimonenkoBounds` with indices `(ℓ, m)`. -/
theorem hasSimonenkoBounds_uniformMinorant {ℓ m : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) :
    HasSimonenkoBounds (uniformMinorantDensity ℓ m) (uniformMinorant ℓ m) ℓ m := by
  have hm := lt_of_lt_of_le hℓ hℓm
  rw [hasSimonenkoBounds_iff]
  intro t ht
  rw [uniformMinorant_eq_of_nonneg hℓ hℓm ht.le]
  have hpow2 : ∀ p : ℝ, t ^ (p - 2) * t ^ 2 = t ^ p := fun p ↦ by
    rw [← Real.rpow_two, ← Real.rpow_add ht]; ring_nf
  split_ifs with ht1
  · rw [uniformMinorantDensity, min_eq_right
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)), hpow2,
      mul_div_cancel₀ _ (zero_lt_one.trans hm).ne']
    exact ⟨(mul_le_mul_of_nonneg_right hℓm (div_nonneg (Real.rpow_nonneg ht.le m)
      (zero_lt_one.trans hm).le)).trans_eq (mul_div_cancel₀ _ (zero_lt_one.trans hm).ne'), le_rfl⟩
  · push Not at ht1
    rw [uniformMinorantDensity, min_eq_left
      (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)), hpow2]
    have h1m : 1 / m ≤ 1 / ℓ := one_div_le_one_div_of_le (zero_lt_one.trans hℓ) hℓm
    have htℓ : 1 ≤ t ^ ℓ := Real.one_le_rpow ht1.le (zero_le_one.trans hℓ.le)
    refine ⟨?_, ?_⟩
    · have hmul : ℓ * (1 / m + (t ^ ℓ - 1) / ℓ) = ℓ / m + (t ^ ℓ - 1) := by
        field_simp [(zero_lt_one.trans hℓ).ne']
      have hℓm1 : ℓ / m ≤ 1 := (div_le_one (zero_lt_one.trans hm)).2 hℓm
      linarith
    · have hmul : m * (1 / m + (t ^ ℓ - 1) / ℓ) = 1 + (m / ℓ) * (t ^ ℓ - 1) := by
        field_simp [(zero_lt_one.trans hm).ne', (zero_lt_one.trans hℓ).ne']
      have h1 : 1 ≤ m / ℓ := (one_le_div (zero_lt_one.trans hℓ)).2 hℓm
      nlinarith [sub_nonneg.2 htℓ]

/-- Uniform Orlicz minorant comparison: `C₁ * uniformMinorant ℓ m t ≤ Φ x t` for `x ∈ S`. -/
theorem HasUniformScalingBoundsOn.uniformMinorant_le {X : Type*} [MeasurableSpace X]
    {S : Set X} {Φ : X → ℝ → ℝ} {ℓ m C₁ C₂ : ℝ} (hΦ : IsGenNFunction Φ) (hℓ : 1 < ℓ)
    (hℓm : ℓ ≤ m) (hsc : HasUniformScalingBoundsOn S Φ ℓ m)
    (hb : UniformUnitBoundsOn S Φ C₁ C₂) {x : X} (hx : x ∈ S) (t : ℝ) :
    C₁ * uniformMinorant ℓ m t ≤ Φ x t := by
  have hm := lt_of_lt_of_le hℓ hℓm
  have hlow := (hsc.sandwich_of_unitBounds hΦ hb hx t).1
  refine (mul_le_mul_of_nonneg_left ?_ hb.1.le).trans hlow
  have hM : uniformMinorant ℓ m t = uniformMinorant ℓ m |t| := by
    rw [uniformMinorant_def, ← nFunctionOfDensity_abs (uniformMinorantDensity ℓ m) t,
      uniformMinorant_def]
  rw [hM, uniformMinorant_eq_of_nonneg hℓ hℓm (abs_nonneg t)]
  split_ifs with ht1
  · rw [simonenkoLower_of_le_one (zero_lt_one.trans hℓ) hℓm (abs_nonneg t) ht1]
    exact div_le_self (Real.rpow_nonneg (abs_nonneg t) m) hm.le
  · push Not at ht1
    rw [simonenkoLower_of_one_le hℓm ht1.le]
    have h1 := (hasSimonenkoBounds_iff.1 (hasSimonenkoBounds_uniformMinorant hℓ hℓm) |t|
      (lt_of_lt_of_le zero_lt_one ht1.le)).1
    rw [uniformMinorant_eq_of_nonneg hℓ hℓm (abs_nonneg t), ite_eq_right (not_le.2 ht1),
      uniformMinorantDensity, min_eq_left
        (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)),
      ← Real.rpow_two, ← Real.rpow_add (lt_of_lt_of_le zero_lt_one ht1.le)] at h1
    have h2 : ℓ * (1 / m + (|t| ^ ℓ - 1) / ℓ) ≤ |t| ^ ℓ := by
      simpa only [show ℓ - 2 + 2 = ℓ by ring] using h1
    exact ((le_div_iff₀ (zero_lt_one.trans hℓ)).2 (by linarith)).trans
      (div_le_self (Real.rpow_nonneg (abs_nonneg t) ℓ) hℓ.le)

end ComplementAndMinorant

/-! ### 3. Musielak domination and asymptotic growth comparisons -/

section Domination

/-- Uniform domination `A ≺_S B`: there exists `k > 0` such that `A x t ≤ B x (k * t)` for all
`x ∈ S` and `t : ℝ`. -/
def UniformDomOn {X : Type*} (S : Set X) (A B : X → ℝ → ℝ) : Prop :=
  ∃ k > 0, ∀ x ∈ S, ∀ t : ℝ, A x t ≤ B x (k * t)

@[simp, grind =]
theorem uniformDomOn_iff {X : Type*} {S : Set X} {A B : X → ℝ → ℝ} :
    UniformDomOn S A B ↔ ∃ k > 0, ∀ x ∈ S, ∀ t : ℝ, A x t ≤ B x (k * t) := Iff.rfl

theorem UniformDomOn.mono {X : Type*} {S T : Set X} {A B : X → ℝ → ℝ}
    (h : UniformDomOn T A B) (hST : S ⊆ T) : UniformDomOn S A B :=
  let ⟨k, hk, hle⟩ := h; ⟨k, hk, fun x hx t ↦ hle x (hST hx) t⟩

/-- Essential slow growth near infinity `A ≺≺_S B`: for every `k > 0` and `ε > 0`, there exists
`T ≥ 0` such that `A x (k * t) ≤ ε * B x t` whenever `x ∈ S` and `T ≤ |t|`. -/
def EssentialSlowGrowthOn {X : Type*} (S : Set X) (A B : X → ℝ → ℝ) : Prop :=
  ∀ k > 0, ∀ ε > 0, ∃ T ≥ 0, ∀ x ∈ S, ∀ t : ℝ, T ≤ |t| → A x (k * t) ≤ ε * B x t

@[simp, grind =]
theorem essentialSlowGrowthOn_iff {X : Type*} {S : Set X} {A B : X → ℝ → ℝ} :
    EssentialSlowGrowthOn S A B ↔
      ∀ k > 0, ∀ ε > 0, ∃ T ≥ 0, ∀ x ∈ S, ∀ t : ℝ, T ≤ |t| → A x (k * t) ≤ ε * B x t :=
  Iff.rfl

theorem EssentialSlowGrowthOn.mono {X : Type*} {S T : Set X} {A B : X → ℝ → ℝ}
    (h : EssentialSlowGrowthOn T A B) (hST : S ⊆ T) : EssentialSlowGrowthOn S A B :=
  fun k hk ε hε ↦ let ⟨M, hM, hle⟩ := h k hk ε hε; ⟨M, hM, fun x hx t ht ↦ hle x (hST hx) t ht⟩

/-- Uniform vanishing near zero on `S`: for every `ε > 0`, there exists `δ > 0` such that
`A x t ≤ ε * B x t` whenever `x ∈ S` and `|t| ≤ δ`. -/
def UniformVanishAtZeroOn {X : Type*} (S : Set X) (A B : X → ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ t : ℝ, |t| ≤ δ → A x t ≤ ε * B x t

@[simp, grind =]
theorem uniformVanishAtZeroOn_iff {X : Type*} {S : Set X} {A B : X → ℝ → ℝ} :
    UniformVanishAtZeroOn S A B ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ t : ℝ, |t| ≤ δ → A x t ≤ ε * B x t := Iff.rfl

theorem UniformVanishAtZeroOn.mono {X : Type*} {S T : Set X} {A B : X → ℝ → ℝ}
    (h : UniformVanishAtZeroOn T A B) (hST : S ⊆ T) : UniformVanishAtZeroOn S A B :=
  fun ε hε ↦ let ⟨δ, hδ, hle⟩ := h ε hε; ⟨δ, hδ, fun x hx t ht ↦ hle x (hST hx) t ht⟩

/-- Uniform `O(B)` comparison near zero on `S`: `A x t ≤ C * B x t` for `|t| ≤ δ`. -/
def UniformBoundedAtZeroOn {X : Type*} (S : Set X) (A B : X → ℝ → ℝ) : Prop :=
  ∃ C ≥ 0, ∃ δ > 0, ∀ x ∈ S, ∀ t : ℝ, |t| ≤ δ → A x t ≤ C * B x t

@[simp, grind =]
theorem uniformBoundedAtZeroOn_iff {X : Type*} {S : Set X} {A B : X → ℝ → ℝ} :
    UniformBoundedAtZeroOn S A B ↔
      ∃ C ≥ 0, ∃ δ > 0, ∀ x ∈ S, ∀ t : ℝ, |t| ≤ δ → A x t ≤ C * B x t := Iff.rfl

theorem UniformBoundedAtZeroOn.mono {X : Type*} {S T : Set X} {A B : X → ℝ → ℝ}
    (h : UniformBoundedAtZeroOn T A B) (hST : S ⊆ T) : UniformBoundedAtZeroOn S A B :=
  let ⟨C, hC, δ, hδ, hle⟩ := h; ⟨C, hC, δ, hδ, fun x hx t ht ↦ hle x (hST hx) t ht⟩

/-- Near-zero vanishing implies near-zero `O(B)` boundedness. -/
theorem UniformVanishAtZeroOn.uniformBoundedAtZeroOn {X : Type*} {S : Set X} {A B : X → ℝ → ℝ}
    (h : UniformVanishAtZeroOn S A B) : UniformBoundedAtZeroOn S A B :=
  let ⟨δ, hδ, hle⟩ := h 1 zero_lt_one; ⟨1, zero_le_one, δ, hδ, hle⟩

private lemma simonenkoUpper_le_rpow_of_le {ℓ m t T : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hT1 : 1 ≤ T) :
    simonenkoUpper ℓ m t ≤ T ^ m := by
  have hm := lt_of_lt_of_le hℓ hℓm
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [simonenkoUpper_of_le_one hℓ hℓm ht0 ht1]
    exact (Real.rpow_le_one ht0 ht1 hℓ.le).trans (Real.one_le_rpow hT1 hm.le)
  · rw [simonenkoUpper_of_one_le hℓm ht1.le]
    exact Real.rpow_le_rpow ht0 htT hm.le

private lemma min_rpow_le_simonenkoLower {ℓ m δ t : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hδ : 0 < δ) (hδt : δ ≤ t) :
    (min δ 1) ^ m ≤ simonenkoLower ℓ m t := by
  have hδ1_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
  have hm := lt_of_lt_of_le hℓ hℓm
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [simonenkoLower_of_le_one hℓ hℓm (hδ.le.trans hδt) ht1]
    exact Real.rpow_le_rpow hδ1_pos.le ((min_le_left δ 1).trans hδt) hm.le
  · rw [simonenkoLower_of_one_le hℓm ht1.le]
    exact (Real.rpow_le_one hδ1_pos.le (min_le_right δ 1) hm.le).trans
      (Real.one_le_rpow ht1.le hℓ.le)

/-- Pointwise hybrid domination `A x t ≤ C * (G x t + B x t)` from `A ≺≺_S B`, near-zero
boundedness `A ≤ C₀ * G`, and uniform scaling/unit bounds on `(A, G)`. -/
theorem exists_le_mul_add_of_essentialSlowGrowthOn {X : Type*} [MeasurableSpace X]
    {S : Set X} {A G B : X → ℝ → ℝ} {ℓA mA CA₁ CA₂ ℓG mG CG₁ CG₂ : ℝ}
    (hA : IsGenNFunction A) (hℓA : 0 < ℓA) (hℓmA : ℓA ≤ mA)
    (hscA : HasUniformScalingBoundsOn S A ℓA mA) (hbA : UniformUnitBoundsOn S A CA₁ CA₂)
    (hG : IsGenNFunction G) (hℓG : 0 < ℓG) (hℓmG : ℓG ≤ mG)
    (hscG : HasUniformScalingBoundsOn S G ℓG mG) (hbG : UniformUnitBoundsOn S G CG₁ CG₂)
    (hB_nn : ∀ x ∈ S, ∀ t : ℝ, 0 ≤ B x t)
    (hslow : EssentialSlowGrowthOn S A B) (hzero : UniformBoundedAtZeroOn S A G) :
    ∃ C > 0, ∀ x ∈ S, ∀ t : ℝ, A x t ≤ C * (G x t + B x t) := by
  obtain ⟨C₀, _, δ, hδ, h0⟩ := hzero
  obtain ⟨T, _, hinf⟩ := hslow 1 zero_lt_one 1 zero_lt_one
  let T₁ : ℝ := max T 1
  have hT₁ : 1 ≤ T₁ := le_max_right _ _
  have hCA₂ : 0 < CA₂ := lt_of_lt_of_le hbA.1 hbA.2.1
  have hδ1_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
  let Kmid : ℝ := CA₂ * T₁ ^ mA / (CG₁ * (min δ 1) ^ mG)
  let C : ℝ := max 1 (max C₀ Kmid)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx t ↦ ?_⟩
  have hGx_nn : 0 ≤ G x t := (hG.isNFunction x).nonneg t
  have hBx_nn : 0 ≤ B x t := hB_nn x hx t
  have hC_nn : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  rcases le_or_gt |t| δ with hleδ | hgtδ
  · refine (h0 x hx t hleδ).trans ?_
    exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hGx_nn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hBx_nn) hC_nn)
  · rcases le_or_gt T₁ |t| with hgeT | hltT
    · have hi := hinf x hx t ((le_max_left _ _).trans hgeT)
      rw [one_mul, one_mul] at hi
      exact hi.trans ((le_mul_of_one_le_left hBx_nn (le_max_left _ _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hGx_nn) hC_nn))
    · have hAup := (hscA.sandwich_of_unitBounds hA hbA hx t).2
      have hGlow := (hscG.sandwich_of_unitBounds hG hbG hx t).1
      have hAsup := simonenkoUpper_le_rpow_of_le hℓA hℓmA (abs_nonneg t) hltT.le hT₁
      have hGinf := min_rpow_le_simonenkoLower hℓG hℓmG hδ hgtδ.le
      have hden : 0 < CG₁ * (min δ 1) ^ mG := mul_pos hbG.1 (Real.rpow_pos_of_pos hδ1_pos _)
      have hAx_le : A x t ≤ Kmid * G x t := by
        have h1 : A x t ≤ CA₂ * T₁ ^ mA :=
          hAup.trans (mul_le_mul_of_nonneg_left hAsup hCA₂.le)
        have h2 : CG₁ * (min δ 1) ^ mG ≤ G x t :=
          (mul_le_mul_of_nonneg_left hGinf hbG.1.le).trans hGlow
        calc A x t ≤ CA₂ * T₁ ^ mA := h1
          _ = Kmid * (CG₁ * (min δ 1) ^ mG) := by
              dsimp [Kmid]; rw [div_mul_cancel₀ _ hden.ne']
          _ ≤ Kmid * G x t := mul_le_mul_of_nonneg_left h2 (by positivity)
      exact hAx_le.trans ((mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hGx_nn).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hBx_nn) hC_nn))

end Domination

/-! ### 4. Two-point `(A1)` regularity, benchmark families, and witnesses -/

section TwoPointA1

/-- Harjulehto--Hästö two-point local continuity condition `(A1)` on `Ω ⊆ ℝ^d` with parameter
`β ∈ (0, 1]`. -/
def TwoPointA1 (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ β ≤ 1 ∧
    ∀ c : EuclideanSpace ℝ (Fin d), ∀ r > 0, volume (Metric.ball c r) ≤ 1 →
      ∀ x ∈ Metric.ball c r ∩ Ω, ∀ y ∈ Metric.ball c r ∩ Ω, ∀ z ∈ Metric.ball c r ∩ Ω,
      ∀ t ≥ 0,
        (1 ≤ diagTrace G z t → diagTrace G z t ≤ (volume (Metric.ball c r)).toReal⁻¹ →
          diagTrace G z (β * t) ≤ G x y t) ∧
        (1 ≤ G x y t → G x y t ≤ (volume (Metric.ball c r)).toReal⁻¹ →
          G x y (β * t) ≤ diagTrace G z t)

@[simp, grind =]
theorem twoPointA1_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {β : ℝ} :
    TwoPointA1 d Ω G β ↔ 0 < β ∧ β ≤ 1 ∧
      ∀ c : EuclideanSpace ℝ (Fin d), ∀ r > 0, volume (Metric.ball c r) ≤ 1 →
        ∀ x ∈ Metric.ball c r ∩ Ω, ∀ y ∈ Metric.ball c r ∩ Ω, ∀ z ∈ Metric.ball c r ∩ Ω,
        ∀ t ≥ 0,
          (1 ≤ diagTrace G z t → diagTrace G z t ≤ (volume (Metric.ball c r)).toReal⁻¹ →
            diagTrace G z (β * t) ≤ G x y t) ∧
          (1 ≤ G x y t → G x y t ≤ (volume (Metric.ball c r)).toReal⁻¹ →
            G x y (β * t) ≤ diagTrace G z t) :=
  Iff.rfl

/-- Any spatially homogeneous real $N$-function `M` satisfies `(A1)` with `β = 1`. -/
theorem twoPointA1_const (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ → ℝ) :
    TwoPointA1 d Ω (fun _ _ ↦ M) 1 := by
  refine ⟨zero_lt_one, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨?_, ?_⟩⟩ <;>
  · intro _ _
    simp [diagTrace_apply]

private lemma volume_ball_euclidean_eq {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball c r) =
      ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  simpa [finrank_euclideanSpace_fin] using Measure.addHaar_ball_of_pos (volume :
    Measure (EuclideanSpace ℝ (Fin d))) c hr

private lemma twoPointA1_rpow_pair {p₁ p₂ p_min p_max L ω r t β : ℝ} {d : ℕ}
    (hd : 0 < d) (hp_lo : 1 < p_min)
    (hp1 : p_min ≤ p₁ ∧ p₁ ≤ p_max) (hp2 : p_min ≤ p₂ ∧ p₂ ≤ p_max)
    (hr : 0 < r) (hω : 0 < ω)
    (hmod : |p₁ - p₂| * Real.log (Real.exp 1 + (2 * r)⁻¹) ≤ L)
    (ht0 : 0 ≤ t) (h1 : 1 ≤ p₁⁻¹ * |t| ^ p₁) (h2 : p₁⁻¹ * |t| ^ p₁ ≤ (r ^ d * ω)⁻¹)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hβ : β ^ p_min ≤ (p_min / p_max) *
      Real.exp (-(L * ((Real.log (max 1 (p_max / ω)) + (d : ℝ) * (Real.log 2 + 1)) / p_min)))) :
    p₁⁻¹ * |β * t| ^ p₁ ≤ p₂⁻¹ * |t| ^ p₂ := by
  have hp_min_pos : 0 < p_min := zero_lt_one.trans hp_lo
  have hp₁_pos : 0 < p₁ := lt_of_lt_of_le hp_min_pos hp1.1
  have hp₂_pos : 0 < p₂ := lt_of_lt_of_le hp_min_pos hp2.1
  have hp_max_pos : 0 < p_max := lt_of_lt_of_le hp₁_pos hp1.2
  have hp₁1 : 1 < p₁ := lt_of_lt_of_le hp_lo hp1.1
  rw [abs_of_nonneg ht0] at h1 h2
  rw [abs_of_nonneg ht0, abs_of_nonneg (mul_nonneg hβ0.le ht0)]
  have hp1_le_t : p₁ ≤ t ^ p₁ := by
    rwa [← div_eq_inv_mul, le_div_iff₀ hp₁_pos, one_mul] at h1
  have ht_ge1 : 1 ≤ t := by
    by_contra ht1
    push Not at ht1
    have := Real.rpow_le_one ht0 ht1.le hp₁_pos.le
    linarith
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge1
  let M : ℝ := Real.log (Real.exp 1 + (2 * r)⁻¹)
  have he_le : Real.exp 1 ≤ Real.exp 1 + (2 * r)⁻¹ :=
    le_add_of_nonneg_right (inv_nonneg.2 (by positivity))
  have hM1 : 1 ≤ M := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ M := Real.log_le_log (Real.exp_pos 1) he_le
  have hlog_r_inv : Real.log r⁻¹ ≤ Real.log 2 + M := by
    have hr2 : r⁻¹ = 2 * (2 * r)⁻¹ := by field_simp [hr.ne']
    have h2r_pos : 0 < 2 * r := by positivity
    rw [hr2, Real.log_mul two_ne_zero (inv_pos.2 h2r_pos).ne']
    exact add_le_add le_rfl (Real.log_le_log (inv_pos.2 h2r_pos)
      (le_add_of_nonneg_left (Real.exp_pos 1).le))
  have htp1_bd : t ^ p₁ ≤ max 1 (p_max / ω) * (r⁻¹) ^ d := by
    rw [← div_eq_inv_mul, div_le_iff₀ hp₁_pos] at h2
    calc t ^ p₁ ≤ p₁ * (r ^ d * ω)⁻¹ := by rwa [mul_comm]
      _ = (p₁ / ω) * (r⁻¹) ^ d := by
          rw [mul_inv, inv_pow, ← div_eq_mul_inv]; ring
      _ ≤ max 1 (p_max / ω) * (r⁻¹) ^ d := by
          gcongr
          exact le_trans (div_le_div_of_nonneg_right hp1.2 hω.le) (le_max_right _ _)
  have hmax_pos : 0 < max 1 (p_max / ω) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog_max_nn : 0 ≤ Real.log (max 1 (p_max / ω)) := Real.log_nonneg (le_max_left _ _)
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  let C_log : ℝ := (Real.log (max 1 (p_max / ω)) + (d : ℝ) * (Real.log 2 + 1)) / p_min
  have hC_log_nn : 0 ≤ C_log := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    positivity
  have hlog_t : Real.log t ≤ C_log * M := by
    have h1_log : p₁ * Real.log t = Real.log (t ^ p₁) := (Real.log_rpow ht_pos p₁).symm
    have h2_log : Real.log (t ^ p₁) ≤ Real.log (max 1 (p_max / ω)) + (d : ℝ) * Real.log r⁻¹ := by
      have hpos_rhs : (max 1 (p_max / ω) * (r⁻¹) ^ d) ≠ 0 := by positivity
      calc Real.log (t ^ p₁)
          ≤ Real.log (max 1 (p_max / ω) * (r⁻¹) ^ d) :=
            Real.log_le_log (Real.rpow_pos_of_pos ht_pos _) htp1_bd
        _ = Real.log (max 1 (p_max / ω)) + (d : ℝ) * Real.log r⁻¹ := by
            rw [Real.log_mul hmax_pos.ne' (pow_ne_zero d (inv_pos.2 hr).ne'), Real.log_pow]
    have h3_log : Real.log (max 1 (p_max / ω)) + (d : ℝ) * Real.log r⁻¹ ≤
        (Real.log (max 1 (p_max / ω)) + (d : ℝ) * (Real.log 2 + 1)) * M := by
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      calc Real.log (max 1 (p_max / ω)) + (d : ℝ) * Real.log r⁻¹
          ≤ Real.log (max 1 (p_max / ω)) * M + (d : ℝ) * (Real.log 2 + M) := by
            gcongr
            exact le_mul_of_one_le_right hlog_max_nn hM1
        _ ≤ Real.log (max 1 (p_max / ω)) * M + (d : ℝ) * (Real.log 2 * M + M) := by
            gcongr
            exact le_mul_of_one_le_right hlog2_nn hM1
        _ = (Real.log (max 1 (p_max / ω)) + (d : ℝ) * (Real.log 2 + 1)) * M := by ring
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht_ge1
    have hp_t : p_min * Real.log t ≤ p₁ * Real.log t := mul_le_mul_of_nonneg_right hp1.1 hlog_nn
    rw [div_mul_eq_mul_div, le_div_iff₀' hp_min_pos]
    linarith
  have hexp_dif : t ^ p₁ ≤ Real.exp (L * C_log) * t ^ p₂ := by
    have hpow_eq : t ^ p₁ / t ^ p₂ = Real.exp ((p₁ - p₂) * Real.log t) := by
      rw [← Real.rpow_sub ht_pos, Real.rpow_def_of_pos ht_pos, mul_comm]
    have hle_exp : (p₁ - p₂) * Real.log t ≤ L * C_log := by
      calc (p₁ - p₂) * Real.log t ≤ |p₁ - p₂| * Real.log t :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg ht_ge1)
        _ ≤ |p₁ - p₂| * (C_log * M) := mul_le_mul_of_nonneg_left hlog_t (abs_nonneg _)
        _ = C_log * (|p₁ - p₂| * M) := by ring
        _ ≤ C_log * L := mul_le_mul_of_nonneg_left hmod hC_log_nn
        _ = L * C_log := mul_comm _ _
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos ht_pos p₂), hpow_eq]
    exact Real.exp_le_exp.2 hle_exp
  have hβ_pow : β ^ p₁ ≤ β ^ p_min := Real.rpow_le_rpow_of_exponent_ge hβ0 hβ1 hp1.1
  calc p₁⁻¹ * (β * t) ^ p₁
      = β ^ p₁ * p₁⁻¹ * t ^ p₁ := by rw [Real.mul_rpow hβ0.le ht0]; ring
    _ ≤ β ^ p_min * p_min⁻¹ * (Real.exp (L * C_log) * t ^ p₂) := by
        have hinv1 : p₁⁻¹ ≤ p_min⁻¹ := (inv_le_inv₀ hp₁_pos hp_min_pos).2 hp1.1
        have hcoef : β ^ p₁ * p₁⁻¹ ≤ β ^ p_min * p_min⁻¹ :=
          mul_le_mul hβ_pow hinv1 (inv_nonneg.2 hp₁_pos.le) (Real.rpow_nonneg hβ0.le _)
        exact mul_le_mul hcoef hexp_dif (Real.rpow_nonneg ht0 _)
          (mul_nonneg (Real.rpow_nonneg hβ0.le _) (inv_nonneg.2 hp_min_pos.le))
    _ = (β ^ p_min * Real.exp (L * C_log)) * p_min⁻¹ * t ^ p₂ := by ring
    _ ≤ (p_min / p_max) * p_min⁻¹ * t ^ p₂ := by
        have hm1 : β ^ p_min * Real.exp (L * C_log) ≤ p_min / p_max := by
          have hβ' : β ^ p_min ≤ (p_min / p_max) * (Real.exp (L * C_log))⁻¹ := by
            simpa only [C_log, Real.exp_neg] using hβ
          exact (le_div_iff₀ (Real.exp_pos (L * C_log))).1
            (by simpa [div_eq_mul_inv] using hβ')
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hm1 (inv_nonneg.2 hp_min_pos.le)) (Real.rpow_nonneg ht0 _)
    _ = p_max⁻¹ * t ^ p₂ := by field_simp [hp_min_pos.ne']
    _ ≤ p₂⁻¹ * t ^ p₂ := mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ hp_max_pos hp₂_pos).2 hp2.2) (Real.rpow_nonneg ht0 _)

/-- Log-Hölder variable-exponent benchmark for `(A1)`: if `p` is symmetric on `Ω`, bounded away
from `1` and `∞`, and satisfies the log-Hölder modulus bound on `Ω`, then
`G x y t = (p x y)⁻¹ * |t| ^ p x y` satisfies `TwoPointA1`. -/
theorem twoPointA1_rpow_of_logHolder {d : ℕ} (hd : 0 < d)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {p_min p_max L : ℝ} (hp_lo : 1 < p_min)
    (hp_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, p_min ≤ p x y ∧ p x y ≤ p_max)
    (hL : 0 ≤ L)
    (hp_log : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω,
      |p x y - p z z| * Real.log (Real.exp 1 + (max (dist x z) (dist y z))⁻¹) ≤ L) :
    ∃ β : ℝ, TwoPointA1 d Ω (fun x y t ↦ (p x y)⁻¹ * |t| ^ p x y) β := by
  have hp_min_pos : 0 < p_min := zero_lt_one.trans hp_lo
  have hω_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  let p_up : ℝ := max p_min p_max
  let C_log : ℝ := (Real.log (max 1 (p_up / ω)) + (d : ℝ) * (Real.log 2 + 1)) / p_min
  let A : ℝ := (p_min / p_up) * Real.exp (-(L * C_log))
  have hA_pos : 0 < A := by positivity
  let β : ℝ := min 1 (A ^ (1 / p_min))
  have hβ0 : 0 < β := lt_min zero_lt_one (Real.rpow_pos_of_pos hA_pos _)
  have hβ1 : β ≤ 1 := min_le_left _ _
  have hβ_pow : β ^ p_min ≤ A := by
    calc β ^ p_min ≤ (A ^ (1 / p_min)) ^ p_min :=
          Real.rpow_le_rpow hβ0.le (min_le_right _ _) hp_min_pos.le
      _ = A := by rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hp_min_pos.ne', Real.rpow_one]
  refine ⟨β, hβ0, hβ1, fun c r hr hvol x hx y hy z hz t ht0 ↦ ?_⟩
  have hball_eq : (volume (Metric.ball c r)).toReal = r ^ d * ω := by
    rw [volume_ball_euclidean_eq c hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hmod_le : |p x y - p z z| * Real.log (Real.exp 1 + (2 * r)⁻¹) ≤ L := by
    by_cases hm0 : max (dist x z) (dist y z) = 0
    · have hxz0 : dist x z = 0 := le_antisymm ((le_max_left _ _).trans_eq hm0) dist_nonneg
      have hyz0 : dist y z = 0 := le_antisymm ((le_max_right _ _).trans_eq hm0) dist_nonneg
      rw [dist_eq_zero.1 hxz0, dist_eq_zero.1 hyz0, sub_self, abs_zero, zero_mul]
      exact hL
    · have hm_pos : 0 < max (dist x z) (dist y z) :=
        lt_of_le_of_ne (le_max_of_le_left dist_nonneg) (Ne.symm hm0)
      have hlt2r : max (dist x z) (dist y z) < 2 * r := by
        have h1 : dist x z < 2 * r := (dist_triangle_right x z c).trans_lt (by
          linarith [Metric.mem_ball.1 hx.1, Metric.mem_ball.1 hz.1])
        have h2 : dist y z < 2 * r := (dist_triangle_right y z c).trans_lt (by
          linarith [Metric.mem_ball.1 hy.1, Metric.mem_ball.1 hz.1])
        exact max_lt h1 h2
      have hlog_le : Real.log (Real.exp 1 + (2 * r)⁻¹) ≤
          Real.log (Real.exp 1 + (max (dist x z) (dist y z))⁻¹) :=
        Real.log_le_log (by positivity) (add_le_add_right
          ((inv_le_inv₀ (by positivity : 0 < 2 * r) hm_pos).2 hlt2r.le) _)
      exact (mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)).trans (hp_log x hx.2 y hy.2 z hz.2)
  have hpz : p_min ≤ p z z ∧ p z z ≤ p_up :=
    ⟨(hp_bd z hz.2 z hz.2).1, (hp_bd z hz.2 z hz.2).2.trans (le_max_right _ _)⟩
  have hpxy : p_min ≤ p x y ∧ p x y ≤ p_up :=
    ⟨(hp_bd x hx.2 y hy.2).1, (hp_bd x hx.2 y hy.2).2.trans (le_max_right _ _)⟩
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · rw [diagTrace_apply] at h1 h2 ⊢
    rw [hball_eq] at h2
    exact twoPointA1_rpow_pair hd hp_lo hpz hpxy hr hω_pos
      (by rwa [abs_sub_comm]) ht0 h1 h2 hβ0 hβ1 hβ_pow
  · rw [diagTrace_apply] at ⊢
    rw [hball_eq] at h2
    exact twoPointA1_rpow_pair hd hp_lo hpxy hpz hr hω_pos
      hmod_le ht0 h1 h2 hβ0 hβ1 hβ_pow

private lemma twoPointA1_doublePhase_pair {p q α W H w₁ w₂ ω r t β : ℝ} {d : ℕ}
    (hd : 0 < d) (hp : 1 < p) (hpq : p < q) (hα : 0 < α)
    (hw₁ : 0 ≤ w₁) (hw₁W : w₁ ≤ W) (hw₂ : 0 ≤ w₂)
    (hH : 0 ≤ H) (hr : 0 < r) (hω : 0 < ω)
    (hw_diff : |w₁ - w₂| ≤ 2 * H * (2 * r) ^ α)
    (hqp : q / p ≤ 1 + α / (d : ℝ))
    (ht0 : 0 ≤ t)
    (h2 : p⁻¹ * |t| ^ p + w₁ * q⁻¹ * |t| ^ q ≤ (r ^ d * ω)⁻¹)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hβ : β ^ p ≤ (1 + max (W * (p / q))
      (2 * H * (p / q) * (2 ^ α * (p * ω⁻¹) ^ (α / (d : ℝ)))))⁻¹) :
    p⁻¹ * |β * t| ^ p + w₁ * q⁻¹ * |β * t| ^ q ≤ p⁻¹ * |t| ^ p + w₂ * q⁻¹ * |t| ^ q := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := lt_trans hp_pos hpq
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [abs_of_nonneg ht0] at h2
  rw [abs_of_nonneg ht0, abs_of_nonneg (mul_nonneg hβ0.le ht0)]
  let C_dp : ℝ :=
    max (W * (p / q)) (2 * H * (p / q) * (2 ^ α * (p * ω⁻¹) ^ (α / (d : ℝ))))
  have hW_nn : 0 ≤ W := hw₁.trans hw₁W
  have hC_nn : 0 ≤ C_dp := le_trans (mul_nonneg hW_nn (div_nonneg hp_pos.le hq_pos.le))
    (le_max_left _ _)
  have hdom : w₁ * q⁻¹ * t ^ q ≤ w₂ * q⁻¹ * t ^ q + C_dp * (p⁻¹ * t ^ p) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have htqp : t ^ q ≤ t ^ p := Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 hp_pos.le hpq.le
      calc w₁ * q⁻¹ * t ^ q ≤ W * q⁻¹ * t ^ p :=
            mul_le_mul (mul_le_mul_of_nonneg_right hw₁W (inv_nonneg.2 hq_pos.le))
              htqp (Real.rpow_nonneg ht0 _) (by positivity)
        _ = (W * (p / q)) * (p⁻¹ * t ^ p) := by field_simp [hp_pos.ne', hq_pos.ne']
        _ ≤ C_dp * (p⁻¹ * t ^ p) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (inv_nonneg.2 hp_pos.le)
              (Real.rpow_nonneg ht0 _))
        _ ≤ w₂ * q⁻¹ * t ^ q + C_dp * (p⁻¹ * t ^ p) :=
            le_add_of_nonneg_left (by positivity)
    · have htp_ge1 : 1 ≤ t ^ p := Real.one_le_rpow ht1.le hp_pos.le
      have htp_bd : t ^ p ≤ (p * ω⁻¹) * r ^ (-(d : ℝ)) := by
        have h1 : p⁻¹ * t ^ p ≤ (r ^ d * ω)⁻¹ :=
          (le_add_of_nonneg_right (by positivity : 0 ≤ w₁ * q⁻¹ * t ^ q)).trans h2
        rw [← div_eq_inv_mul, div_le_iff₀ hp_pos] at h1
        calc t ^ p ≤ (r ^ d * ω)⁻¹ * p := h1
          _ = (p * ω⁻¹) * (r ^ (d : ℝ))⁻¹ := by
              rw [mul_inv, Real.rpow_natCast]; ring
          _ = (p * ω⁻¹) * r ^ (-(d : ℝ)) := by rw [Real.rpow_neg hr.le]
      have hqp_exp : (q - p) / p ≤ α / (d : ℝ) := by
        have hdiv : (q - p) / p = q / p - 1 := by field_simp [hp_pos.ne']
        linarith
      have htqp_bd : t ^ (q - p) ≤ (p * ω⁻¹) ^ (α / (d : ℝ)) * r ^ (-α) := by
        calc t ^ (q - p)
            = (t ^ p) ^ ((q - p) / p) := by
                rw [← Real.rpow_mul ht0]; congr 1; field_simp [hp_pos.ne']
          _ ≤ (t ^ p) ^ (α / (d : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le htp_ge1 hqp_exp
          _ ≤ ((p * ω⁻¹) * r ^ (-(d : ℝ))) ^ (α / (d : ℝ)) :=
              Real.rpow_le_rpow (by positivity) htp_bd (by positivity)
          _ = (p * ω⁻¹) ^ (α / (d : ℝ)) * (r ^ (-(d : ℝ))) ^ (α / (d : ℝ)) :=
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _)
          _ = (p * ω⁻¹) ^ (α / (d : ℝ)) * r ^ (-α) := by
              congr 1
              rw [← Real.rpow_mul hr.le]
              congr 1
              field_simp [hd_pos.ne']
      have h2r_bd : (2 * r) ^ α * t ^ (q - p) ≤ 2 ^ α * (p * ω⁻¹) ^ (α / (d : ℝ)) := by
        calc (2 * r) ^ α * t ^ (q - p)
            ≤ (2 * r) ^ α * ((p * ω⁻¹) ^ (α / (d : ℝ)) * r ^ (-α)) := by gcongr
          _ = 2 ^ α * (p * ω⁻¹) ^ (α / (d : ℝ)) * (r ^ α * r ^ (-α)) := by
              rw [Real.mul_rpow zero_le_two hr.le]; ring
          _ = 2 ^ α * (p * ω⁻¹) ^ (α / (d : ℝ)) := by
              rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
      have hdiff_le : (w₁ - w₂) * q⁻¹ * t ^ q ≤ C_dp * (p⁻¹ * t ^ p) := by
        have hw12 : w₁ - w₂ ≤ 2 * H * (2 * r) ^ α := (le_abs_self _).trans hw_diff
        have hqt : t ^ q = t ^ (q - p) * t ^ p := by
          rw [← Real.rpow_add (zero_lt_one.trans ht1), sub_add_cancel]
        calc (w₁ - w₂) * q⁻¹ * t ^ q
            ≤ (2 * H * (2 * r) ^ α) * q⁻¹ * t ^ q := by gcongr
          _ = (2 * H * q⁻¹) * ((2 * r) ^ α * t ^ (q - p)) * t ^ p := by
              rw [hqt]; ring
          _ ≤ (2 * H * q⁻¹) * (2 ^ α * (p * ω⁻¹) ^ (α / (d : ℝ))) * t ^ p := by gcongr
          _ = (2 * H * (p / q) * (2 ^ α * (p * ω⁻¹) ^ (α / (d : ℝ)))) * (p⁻¹ * t ^ p) := by
              field_simp [hp_pos.ne', hq_pos.ne']
          _ ≤ C_dp * (p⁻¹ * t ^ p) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _)
                (mul_nonneg (inv_nonneg.2 hp_pos.le) (Real.rpow_nonneg ht0 _))
      linarith
  have hβ_qp : β ^ q ≤ β ^ p := Real.rpow_le_rpow_of_exponent_ge hβ0 hβ1 hpq.le
  calc p⁻¹ * (β * t) ^ p + w₁ * q⁻¹ * (β * t) ^ q
      = β ^ p * (p⁻¹ * t ^ p) + β ^ q * (w₁ * q⁻¹ * t ^ q) := by
          rw [Real.mul_rpow hβ0.le ht0, Real.mul_rpow hβ0.le ht0]; ring
    _ ≤ β ^ p * (p⁻¹ * t ^ p) + β ^ p * (w₁ * q⁻¹ * t ^ q) := by gcongr
    _ ≤ β ^ p * (p⁻¹ * t ^ p + (w₂ * q⁻¹ * t ^ q + C_dp * (p⁻¹ * t ^ p))) := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hdom) (Real.rpow_nonneg hβ0.le _)
    _ = (β ^ p * (1 + C_dp)) * (p⁻¹ * t ^ p) + β ^ p * (w₂ * q⁻¹ * t ^ q) := by ring
    _ ≤ 1 * (p⁻¹ * t ^ p) + 1 * (w₂ * q⁻¹ * t ^ q) := by
          have h1 : β ^ p * (1 + C_dp) ≤ 1 :=
            (mul_le_mul_of_nonneg_right hβ (by linarith)).trans_eq (inv_mul_cancel₀ (by linarith))
          have h2' : β ^ p ≤ 1 := Real.rpow_le_one hβ0.le hβ1 hp_pos.le
          gcongr
    _ = p⁻¹ * t ^ p + w₂ * q⁻¹ * t ^ q := by ring

/-- Double-phase benchmark for `(A1)`: if `1 < p < q`, `0 < α ≤ 1`, `w` is symmetric, valued in
`[0, W]`, `α`-Hölder continuous in `(dist x z ^ α + dist y z ^ α)`, and `q / p ≤ 1 + α / d`, then
`G x y t = p⁻¹ * |t| ^ p + w x y * q⁻¹ * |t| ^ q` satisfies `TwoPointA1`. -/
theorem twoPointA1_doublePhase {d : ℕ} (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {p q α W H : ℝ} (hp : 1 < p) (hpq : p < q) (hα : 0 < α)
    (hw_bd : ∀ x ∈ Ω, ∀ y ∈ Ω, 0 ≤ w x y ∧ w x y ≤ W)
    (hH : 0 ≤ H)
    (hw_hol : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω,
      |w x y - w z z| ≤ H * (dist x z ^ α + dist y z ^ α))
    (hqp : q / p ≤ 1 + α / (d : ℝ)) :
    ∃ β : ℝ, TwoPointA1 d Ω (fun x y t ↦ p⁻¹ * |t| ^ p + w x y * q⁻¹ * |t| ^ q) β := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := lt_trans hp_pos hpq
  have hω_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  let W_up : ℝ := max 0 W
  let C_dp : ℝ :=
    max (W_up * (p / q)) (2 * H * (p / q) * (2 ^ α * (p * ω⁻¹) ^ (α / (d : ℝ))))
  have hC_nn : 0 ≤ C_dp := le_trans (by positivity) (le_max_left _ _)
  let β : ℝ := (1 + C_dp) ^ (-(1 / p))
  have hβ0 : 0 < β := Real.rpow_pos_of_pos (by linarith) _
  have hβ1 : β ≤ 1 := by
    dsimp only [β]
    rw [Real.rpow_neg (by linarith), inv_le_one₀ (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.one_le_rpow (by linarith) (one_div_nonneg.2 hp_pos.le)
  have hβ_pow : β ^ p ≤ (1 + C_dp)⁻¹ := by
    dsimp only [β]
    rw [← Real.rpow_mul (by linarith), neg_mul, one_div_mul_cancel hp_pos.ne', Real.rpow_neg_one]
  refine ⟨β, hβ0, hβ1, fun c r hr _ x hx y hy z hz t ht0 ↦ ?_⟩
  have hball_eq : (volume (Metric.ball c r)).toReal = r ^ d * ω := by
    rw [volume_ball_euclidean_eq c hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hwdiff : |w x y - w z z| ≤ 2 * H * (2 * r) ^ α := by
    have h1 : dist x z ≤ 2 * r := ((dist_triangle_right x z c).trans_lt (by
      linarith [Metric.mem_ball.1 hx.1, Metric.mem_ball.1 hz.1])).le
    have h2 : dist y z ≤ 2 * r := ((dist_triangle_right y z c).trans_lt (by
      linarith [Metric.mem_ball.1 hy.1, Metric.mem_ball.1 hz.1])).le
    have hr1 : dist x z ^ α ≤ (2 * r) ^ α := Real.rpow_le_rpow dist_nonneg h1 hα.le
    have hr2 : dist y z ^ α ≤ (2 * r) ^ α := Real.rpow_le_rpow dist_nonneg h2 hα.le
    exact (hw_hol x hx.2 y hy.2 z hz.2).trans (by
      calc H * (dist x z ^ α + dist y z ^ α)
          ≤ H * ((2 * r) ^ α + (2 * r) ^ α) := mul_le_mul_of_nonneg_left (add_le_add hr1 hr2) hH
        _ = 2 * H * (2 * r) ^ α := by ring)
  have hWz : 0 ≤ w z z ∧ w z z ≤ W_up :=
    ⟨(hw_bd z hz.2 z hz.2).1, (hw_bd z hz.2 z hz.2).2.trans (le_max_right _ _)⟩
  have hWxy : 0 ≤ w x y ∧ w x y ≤ W_up :=
    ⟨(hw_bd x hx.2 y hy.2).1, (hw_bd x hx.2 y hy.2).2.trans (le_max_right _ _)⟩
  refine ⟨fun _ h2 ↦ ?_, fun _ h2 ↦ ?_⟩
  · rw [diagTrace_apply] at h2 ⊢
    rw [hball_eq] at h2
    exact twoPointA1_doublePhase_pair hd hp hpq hα hWz.1 hWz.2 hWxy.1 hH hr hω_pos
      (by rwa [abs_sub_comm]) hqp ht0 h2 hβ0 hβ1 hβ_pow
  · rw [diagTrace_apply] at ⊢
    rw [hball_eq] at h2
    exact twoPointA1_doublePhase_pair hd hp hpq hα hWxy.1 hWxy.2 hWz.1 hH hr hω_pos
      hwdiff hqp ht0 h2 hβ0 hβ1 hβ_pow

/-- Positive witness: `Φ _ t = t ^ 2 / 2` is a generalized $N$-function on `ℝ` with uniform
scaling `(2, 2)`. -/
theorem exists_isGenNFunction : ∃ Φ : ℝ → ℝ → ℝ,
    IsGenNFunction Φ ∧ HasUniformScalingBoundsOn Set.univ Φ 2 2 := by
  have hd : IsNFunctionDensity (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [isNFunctionDensity_iff]
    refine ⟨continuousOn_const, fun _ _ ↦ zero_lt_one, ?_, ?_, ?_⟩
    · intro a _ b _ hab; simpa using hab
    · exact ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).congr fun t ↦ (mul_one t).symm
    · exact tendsto_id.congr fun t ↦ (mul_one t).symm
  refine ⟨fun _ ↦ nFunctionOfDensity (fun _ : ℝ ↦ 1), hd.isNFunction.isGenNFunction_const,
    fun _ _ ↦ ?_⟩
  refine hd.hasScalingBounds zero_lt_two le_rfl ?_
  rw [hasSimonenkoBounds_iff]
  intro t ht
  have heq : nFunctionOfDensity (fun _ : ℝ ↦ (1 : ℝ)) t = t ^ 2 / 2 := by
    rw [nFunctionOfDensity_of_nonneg _ ht.le]
    have hcon : EqOn (fun s : ℝ ↦ s * (1 : ℝ)) (fun s : ℝ ↦ s ^ (2 - 1 : ℝ)) (uIcc 0 t) :=
      fun s _ ↦ by norm_num
    rw [integral_congr hcon, integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]
  rw [heq]
  have h1 : (1 : ℝ) * t ^ 2 = 2 * (t ^ 2 / 2) := by ring
  exact ⟨by linarith, by linarith⟩

/-- Negative witness: the constant zero map is not a generalized $N$-function on any `Nonempty X`.
-/
theorem not_isGenNFunction_zero {X : Type*} [MeasurableSpace X] [Nonempty X] :
    ¬ IsGenNFunction (fun (_ : X) (_ : ℝ) ↦ (0 : ℝ)) := by
  intro hΦ
  have x₀ : X := Classical.arbitrary X
  have h1 := (hΦ.isNFunction x₀).eq_zero_iff (t := 1)
  simp at h1

/-- Negative witness for `UniformUnitBoundsOn`: the zero family fails `UniformUnitBoundsOn` on
any nonempty set `S`. -/
theorem not_uniformUnitBoundsOn_zero {X : Type*} {S : Set X} (hS : S.Nonempty) {C₁ C₂ : ℝ} :
    ¬ UniformUnitBoundsOn S (fun _ _ ↦ (0 : ℝ)) C₁ C₂ := by
  intro h
  obtain ⟨x, hx⟩ := hS
  linarith [h.1, (h.2.2 x hx).1]

end TwoPointA1

end MeasureTheory

