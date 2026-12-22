module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Midpoint.Continuity

/-!
# Matkowski–Minkowski Metric-Preserving Generators: Core API and Inequalities

This module develops the core theory of Matkowski–Minkowski metric-preserving generator functions
`φ: ℝ → ℝ` on `[0, ∞)` (`Real.IsMatkowskiMinkowski`) for generalized Minkowski inequalities and
$\varphi$-Wasserstein distances. Given an increasing bijection `φ: [0, ∞) → [0, ∞)` with
nonnegative inverse `Real.invNonneg φ`, `φ` belongs to `Real.IsMatkowskiMinkowski` when its
conjugate addition `Real.matkowskiConjAdd φ (u, v) = φ (invNonneg φ u + invNonneg φ v)` is
concave on `[0, ∞) × [0, ∞)`.

1. **Core API**: `Real.invNonneg`, `Real.matkowskiConjAdd`, `Real.IsMatkowskiMinkowski`, left and
   right inversion, zero preservation, strict monotonicity and continuity of `φ` and
   `invNonneg φ` on `[0, ∞)`, divergence to `∞`, extended-nonnegative lifts `Real.applyENNReal` and
   `Real.invENNReal`, and convexity of `φ` on `[0, ∞)` via midpoint convexity.
2. **Discrete generalized Minkowski inequality**: forward direction for any finite weight vector
   `MeasureTheory.IsWeightVec w`, and the repaired converse from a single weight vector possessing
   at least two strictly positive entries.
3. **Integral generalized Minkowski inequality**: automatic integrability of `φ (f₀ + f₁)` and the
   probability-integral inequality via `ConcaveOn.le_map_integral`, plus an unconditional `ℝ≥0∞`
   Lebesgue integral (`lintegral`) version via monotone truncation.

## Main declarations

- `Real.invNonneg`, `Real.invNonneg_def`, `Real.invNonneg_of_nonneg`, `Real.invNonneg_of_neg`,
  `Real.matkowskiConjAdd`, `Real.matkowskiConjAdd_def`, `Real.matkowskiConjAdd_apply`,
  `Real.IsMatkowskiMinkowski`, `Real.isMatkowskiMinkowski_def`, `Real.isMatkowskiMinkowski_iff`.
- `Real.invNonneg_apply_self`, `Real.apply_invNonneg`, `Real.invNonneg_zero_of_bijOn`,
  `Real.map_zero_of_bijOn`, `Real.invNonneg_pos_of_pos`, `Real.strictMonoOn_invNonneg_of_bijOn`,
  `Real.bijOn_invNonneg_of_bijOn`, `Real.invNonneg_le_invNonneg_iff`,
  `Real.continuousOn_Ici_of_bijOn`, `Real.continuousOn_invNonneg_Ici_of_bijOn`,
  `Real.tendsto_atTop_of_bijOn`, `Real.continuousOn_matkowskiConjAdd_of_bijOn`,
  `Real.IsMatkowskiMinkowski.map_zero`, `Real.IsMatkowskiMinkowski.invNonneg_zero`,
  `Real.IsMatkowskiMinkowski.strictMonoOn_invNonneg`, `Real.IsMatkowskiMinkowski.continuousOn_Ici`,
  `Real.IsMatkowskiMinkowski.continuousOn_invNonneg_Ici`,
  `Real.IsMatkowskiMinkowski.tendsto_atTop`, `Real.IsMatkowskiMinkowski.monotoneOn`,
  `Real.IsMatkowskiMinkowski.monotoneOn_invNonneg`, `Real.IsMatkowskiMinkowski.convexOn_Ici`.
- `Real.applyENNReal`, `Real.invENNReal`, `Real.applyENNReal_def`, `Real.invENNReal_def`,
  `Real.monotone_applyENNReal`, `Real.monotone_invENNReal`, `Real.continuous_applyENNReal`,
  `Real.continuous_invENNReal`.
- `Real.IsMatkowskiMinkowski.invNonneg_sum_add_le`,
  `Real.isMatkowskiMinkowski_of_invNonneg_sum_add_le`,
  `Real.IsMatkowskiMinkowski.integrable_add`,
  `Real.IsMatkowskiMinkowski.invNonneg_integral_add_le`,
  `Real.IsMatkowskiMinkowski.invENNReal_lintegral_add_le`,
  `Real.IsMatkowskiMinkowski.invENNReal_lintegral_ofReal_add_le`.

## Source correspondence

-Companion TeX fragment:
  - &: `Real.invNonneg`,
    `Real.matkowskiConjAdd`, `Real.IsMatkowskiMinkowski`, inversion, continuity, divergence,
    extended-nonnegative lifts, and convexity on `[0, ∞)`.
  - `Real.IsMatkowskiMinkowski.invNonneg_sum_add_le` and
    `Real.isMatkowskiMinkowski_of_invNonneg_sum_add_le`.
  - `Real.IsMatkowskiMinkowski.integrable_add`,
    `Real.IsMatkowskiMinkowski.invNonneg_integral_add_le`, and
    `Real.IsMatkowskiMinkowski.invENNReal_lintegral_add_le`.
- J. Matkowski, *The converse of the Minkowski's inequality theorem and its generalization*, Proc.
  Amer. Math. Soc. 109 (1990), 663–675.
- G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, Cambridge Univ. Press, 1964, §3.16.

## References

* Songyan Luo, Yunxin Zhang, *Minkowski-Type Wasserstein Metrics and Barycenters for
  Location-Scale Mixtures with Application to Domain Adaptation*, arXiv:2606.26482 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Real

/-! ### 1. Core Definitions, Inverse API, Continuity, and Extended-Real Lift -/

section Core

/-- The nonnegative inverse of `φ : ℝ → ℝ` on `[0, ∞)`, extending `Function.invFunOn φ (Ici 0)`
by `0` on `(-∞, 0)`. -/
noncomputable def invNonneg (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y then Function.invFunOn φ (Ici 0) y else 0

/-- Definitional equation for `Real.invNonneg`. -/
theorem invNonneg_def (φ : ℝ → ℝ) (y : ℝ) :
    invNonneg φ y = if 0 ≤ y then Function.invFunOn φ (Ici 0) y else 0 :=
  rfl

/-- Evaluation of `Real.invNonneg` on nonnegative inputs. -/
theorem invNonneg_of_nonneg {φ : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) :
    invNonneg φ y = Function.invFunOn φ (Ici 0) y := by
  rw [invNonneg_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

/-- Evaluation of `Real.invNonneg` on negative inputs. -/
theorem invNonneg_of_neg {φ : ℝ → ℝ} {y : ℝ} (hy : y < 0) : invNonneg φ y = 0 := by
  rw [invNonneg_def, ite_eq_right_iff.mpr fun h ↦ absurd hy (not_lt.mpr h)]

/-- The Matkowski–Minkowski conjugate addition `F_φ (u, v) = φ (invNonneg φ u + invNonneg φ v)`. -/
noncomputable def matkowskiConjAdd (φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  φ (invNonneg φ p.1 + invNonneg φ p.2)

/-- Definitional equation for `Real.matkowskiConjAdd`. -/
theorem matkowskiConjAdd_def (φ : ℝ → ℝ) (p : ℝ × ℝ) :
    matkowskiConjAdd φ p = φ (invNonneg φ p.1 + invNonneg φ p.2) :=
  rfl

/-- Pairwise evaluation of `Real.matkowskiConjAdd`. -/
@[simp, grind =]
theorem matkowskiConjAdd_apply (φ : ℝ → ℝ) (u v : ℝ) :
    matkowskiConjAdd φ (u, v) = φ (invNonneg φ u + invNonneg φ v) :=
  rfl

/-- A function `φ : ℝ → ℝ` belongs to the Matkowski–Minkowski class `MI` if it is a strictly
increasing bijection from `[0, ∞)` onto `[0, ∞)` whose conjugate addition `matkowskiConjAdd φ` is
concave on `[0, ∞) × [0, ∞)`. -/
def IsMatkowskiMinkowski (φ : ℝ → ℝ) : Prop :=
  BijOn φ (Ici 0) (Ici 0) ∧
    StrictMonoOn φ (Ici 0) ∧
    ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (matkowskiConjAdd φ)

/-- Definitional equation for `Real.IsMatkowskiMinkowski`. -/
theorem isMatkowskiMinkowski_def (φ : ℝ → ℝ) :
    IsMatkowskiMinkowski φ =
      (BijOn φ (Ici 0) (Ici 0) ∧
        StrictMonoOn φ (Ici 0) ∧
        ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (matkowskiConjAdd φ)) :=
  rfl

/-- Characterization of `Real.IsMatkowskiMinkowski`. -/
@[simp, grind =]
theorem isMatkowskiMinkowski_iff (φ : ℝ → ℝ) :
    IsMatkowskiMinkowski φ ↔
      BijOn φ (Ici 0) (Ici 0) ∧
        StrictMonoOn φ (Ici 0) ∧
        ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (matkowskiConjAdd φ) :=
  Iff.rfl

theorem IsMatkowskiMinkowski.bijOn {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) :
    BijOn φ (Ici 0) (Ici 0) :=
  hφ.1

theorem IsMatkowskiMinkowski.strictMonoOn {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) :
    StrictMonoOn φ (Ici 0) :=
  hφ.2.1

theorem IsMatkowskiMinkowski.concaveOn {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) :
    ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (matkowskiConjAdd φ) :=
  hφ.2.2

theorem invNonneg_nonneg {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0)) (y : ℝ) :
    0 ≤ invNonneg φ y := by
  by_cases hy : 0 ≤ y
  · rw [invNonneg_of_nonneg hy]; exact hbij.surjOn.mapsTo_invFunOn hy
  · rw [invNonneg_of_neg (not_le.mp hy)]

/-- Left inverse property for `Real.invNonneg` on `[0, ∞)`. -/
@[simp]
theorem invNonneg_apply_self {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    invNonneg φ (φ x) = x := by
  rw [invNonneg_of_nonneg (hbij.mapsTo hx)]
  exact hmono.injOn.leftInvOn_invFunOn hx

/-- Right inverse property for `Real.invNonneg` on `[0, ∞)`. -/
theorem apply_invNonneg {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0)) {y : ℝ} (hy : 0 ≤ y) :
    φ (invNonneg φ y) = y := by
  rw [invNonneg_of_nonneg hy]
  exact hbij.surjOn.rightInvOn_invFunOn hy

/-- An increasing bijection `[0, ∞) → [0, ∞)` fixes `0`. -/
theorem map_zero_of_bijOn {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) : φ 0 = 0 := by
  obtain ⟨x, hx, hfx⟩ := hbij.surjOn (mem_Ici.mpr le_rfl)
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx0
  · exact hfx
  · have h0 : 0 ≤ φ 0 := hbij.mapsTo (mem_Ici.mpr le_rfl)
    have hlt : φ 0 < φ x := hmono (mem_Ici.mpr le_rfl) hx hx0
    linarith

/-- The nonnegative inverse of an increasing bijection `[0, ∞) → [0, ∞)` fixes `0`. -/
@[simp, grind =]
theorem invNonneg_zero_of_bijOn {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) : invNonneg φ 0 = 0 := by
  nth_rw 1 [← map_zero_of_bijOn hbij hmono]
  exact invNonneg_apply_self hbij hmono le_rfl

theorem invNonneg_pos_of_pos {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) {y : ℝ} (hy : 0 < y) : 0 < invNonneg φ y := by
  refine lt_of_le_of_ne (invNonneg_nonneg hbij y) fun h ↦ ?_
  have happ := apply_invNonneg hbij hy.le
  rw [← h, map_zero_of_bijOn hbij hmono] at happ
  linarith

/-- `Real.invNonneg φ` is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn_invNonneg_of_bijOn {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) : StrictMonoOn (invNonneg φ) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  have hphi := (hmono.le_iff_le (invNonneg_nonneg hbij y₂) (invNonneg_nonneg hbij y₁)).mpr
    (not_lt.mp hle)
  rw [apply_invNonneg hbij hy₂, apply_invNonneg hbij hy₁] at hphi
  linarith

/-- `Real.invNonneg φ` is a bijection from `[0, ∞)` onto `[0, ∞)`. -/
theorem bijOn_invNonneg_of_bijOn {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) : BijOn (invNonneg φ) (Ici 0) (Ici 0) :=
  ⟨fun y _ ↦ invNonneg_nonneg hbij y,
    (strictMonoOn_invNonneg_of_bijOn hbij hmono).injOn,
    fun x hx ↦ ⟨φ x, hbij.mapsTo hx, invNonneg_apply_self hbij hmono hx⟩⟩

/-- Order-preservation equivalence for `Real.invNonneg` on `[0, ∞)`. -/
theorem invNonneg_le_invNonneg_iff {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    invNonneg φ y₁ ≤ invNonneg φ y₂ ↔ y₁ ≤ y₂ :=
  (strictMonoOn_invNonneg_of_bijOn hbij hmono).le_iff_le hy₁ hy₂

/-- An increasing bijection `[0, ∞) → [0, ∞)` is continuous on `[0, ∞)`. -/
theorem continuousOn_Ici_of_bijOn {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) : ContinuousOn φ (Ici 0) := by
  intro a ha
  rcases eq_or_lt_of_le (mem_Ici.mp ha) with rfl | ha_pos
  · refine hmono.continuousWithinAt_right_of_surjOn self_mem_nhdsWithin fun y hy ↦ ?_
    rw [map_zero_of_bijOn hbij hmono] at hy
    exact hbij.surjOn (mem_Ici.mpr (le_of_lt hy))
  · have hmem : Ici (0 : ℝ) ∈ 𝓝 a := mem_of_superset (Ioi_mem_nhds ha_pos) Ioi_subset_Ici_self
    have hphi_pos : 0 < φ a := by
      rw [← map_zero_of_bijOn hbij hmono]
      exact hmono (mem_Ici.mpr le_rfl) ha ha_pos
    have himg : φ '' Ici 0 ∈ 𝓝 (φ a) := by
      rw [hbij.image_eq]
      exact mem_of_superset (Ioi_mem_nhds hphi_pos) Ioi_subset_Ici_self
    exact (hmono.continuousAt_of_image_mem_nhds hmem himg).continuousWithinAt

/-- The nonnegative inverse of an increasing bijection `[0, ∞) → [0, ∞)` is continuous on
`[0, ∞)`. -/
theorem continuousOn_invNonneg_Ici_of_bijOn {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) : ContinuousOn (invNonneg φ) (Ici 0) :=
  continuousOn_Ici_of_bijOn (bijOn_invNonneg_of_bijOn hbij hmono)
    (strictMonoOn_invNonneg_of_bijOn hbij hmono)

/-- An increasing bijection `[0, ∞) → [0, ∞)` tends to `+∞` at `+∞`. -/
theorem tendsto_atTop_of_bijOn {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) : Tendsto φ atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨x, hx, hfx⟩ := hbij.surjOn (mem_Ici.mpr (le_max_right b 0))
  refine ⟨x, fun z hz ↦ ?_⟩
  have hle : φ x ≤ φ z := hmono.monotoneOn hx (mem_Ici.mpr ((mem_Ici.mp hx).trans hz)) hz
  exact (le_max_left b 0).trans (hfx ▸ hle)

/-- Continuity of `Real.matkowskiConjAdd φ` on `[0, ∞) × [0, ∞)`. -/
theorem continuousOn_matkowskiConjAdd_of_bijOn {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) :
    ContinuousOn (matkowskiConjAdd φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
  have hcont_φ := continuousOn_Ici_of_bijOn hbij hmono
  have hcont_inv := continuousOn_invNonneg_Ici_of_bijOn hbij hmono
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ invNonneg φ p.1) (Ici 0 ×ˢ Ici 0) :=
    hcont_inv.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ invNonneg φ p.2) (Ici 0 ×ˢ Ici 0) :=
    hcont_inv.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  exact hcont_φ.comp (h1.add h2) fun p _ ↦
    add_nonneg (invNonneg_nonneg hbij p.1) (invNonneg_nonneg hbij p.2)

theorem IsMatkowskiMinkowski.map_zero {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) : φ 0 = 0 :=
  map_zero_of_bijOn hφ.bijOn hφ.strictMonoOn

theorem IsMatkowskiMinkowski.invNonneg_zero {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) :
    invNonneg φ 0 = 0 :=
  invNonneg_zero_of_bijOn hφ.bijOn hφ.strictMonoOn

theorem IsMatkowskiMinkowski.strictMonoOn_invNonneg {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) :
    StrictMonoOn (invNonneg φ) (Ici 0) :=
  strictMonoOn_invNonneg_of_bijOn hφ.bijOn hφ.strictMonoOn

theorem IsMatkowskiMinkowski.monotoneOn {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) :
    MonotoneOn φ (Ici 0) :=
  hφ.strictMonoOn.monotoneOn

theorem IsMatkowskiMinkowski.monotoneOn_invNonneg {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) :
    MonotoneOn (invNonneg φ) (Ici 0) :=
  hφ.strictMonoOn_invNonneg.monotoneOn

theorem IsMatkowskiMinkowski.continuousOn_Ici {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) :
    ContinuousOn φ (Ici 0) :=
  continuousOn_Ici_of_bijOn hφ.bijOn hφ.strictMonoOn

theorem IsMatkowskiMinkowski.continuousOn_invNonneg_Ici {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) :
    ContinuousOn (invNonneg φ) (Ici 0) :=
  continuousOn_invNonneg_Ici_of_bijOn hφ.bijOn hφ.strictMonoOn

theorem IsMatkowskiMinkowski.tendsto_atTop {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) :
    Tendsto φ atTop atTop :=
  tendsto_atTop_of_bijOn hφ.bijOn hφ.strictMonoOn

/-- Extended-nonnegative application of `φ : ℝ → ℝ`, mapping `⊤ ↦ ⊤` and finite `x` to
`ENNReal.ofReal (φ x.toReal)`. -/
noncomputable def applyENNReal (φ : ℝ → ℝ) (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (φ x.toReal)

/-- Definitional equation for `Real.applyENNReal`. -/
theorem applyENNReal_def (φ : ℝ → ℝ) (x : ℝ≥0∞) :
    applyENNReal φ x = if x = ⊤ then ⊤ else ENNReal.ofReal (φ x.toReal) :=
  rfl

@[simp]
theorem applyENNReal_top (φ : ℝ → ℝ) : applyENNReal φ ⊤ = ⊤ := by
  simp [applyENNReal_def]

@[simp]
theorem applyENNReal_ofReal (φ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    applyENNReal φ (ENNReal.ofReal x) = ENNReal.ofReal (φ x) := by
  simp [applyENNReal_def, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

@[simp]
theorem applyENNReal_zero {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) : applyENNReal φ 0 = 0 := by
  simp [applyENNReal_def, map_zero_of_bijOn hbij hmono]

/-- Extended-nonnegative inverse of `φ : ℝ → ℝ`, mapping `⊤ ↦ ⊤` and finite `y` to
`ENNReal.ofReal (invNonneg φ y.toReal)`. -/
noncomputable def invENNReal (φ : ℝ → ℝ) (y : ℝ≥0∞) : ℝ≥0∞ :=
  if y = ⊤ then ⊤ else ENNReal.ofReal (invNonneg φ y.toReal)

/-- Definitional equation for `Real.invENNReal`. -/
theorem invENNReal_def (φ : ℝ → ℝ) (y : ℝ≥0∞) :
    invENNReal φ y = if y = ⊤ then ⊤ else ENNReal.ofReal (invNonneg φ y.toReal) :=
  rfl

@[simp]
theorem invENNReal_top (φ : ℝ → ℝ) : invENNReal φ ⊤ = ⊤ := by
  simp [invENNReal_def]

@[simp]
theorem invENNReal_ofReal (φ : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    invENNReal φ (ENNReal.ofReal y) = ENNReal.ofReal (invNonneg φ y) := by
  simp [invENNReal_def, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hy]

@[simp]
theorem invENNReal_zero {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) : invENNReal φ 0 = 0 := by
  simp [invENNReal_def, invNonneg_zero_of_bijOn hbij hmono]

private lemma monotone_ennrealLift {g : ℝ → ℝ} (hg : MonotoneOn g (Ici 0)) :
    Monotone fun x : ℝ≥0∞ ↦ if x = ⊤ then (⊤ : ℝ≥0∞) else ENNReal.ofReal (g x.toReal) := by
  intro a b hab
  by_cases hb : b = ⊤
  · simp [hb]
  · have ha : a ≠ ⊤ := (lt_of_le_of_lt hab (lt_top_iff_ne_top.mpr hb)).ne
    simp only [ha, hb, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal
      (hg ENNReal.toReal_nonneg ENNReal.toReal_nonneg (ENNReal.toReal_mono hb hab))

private lemma continuous_ennrealLift {g : ℝ → ℝ} (hcont : ContinuousOn g (Ici 0))
    (htop : Tendsto g atTop atTop) :
    Continuous fun x : ℝ≥0∞ ↦ if x = ⊤ then (⊤ : ℝ≥0∞) else ENNReal.ofReal (g x.toReal) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = ⊤
  · subst hx
    refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun B ↦ ?_
    obtain ⟨A, hA⟩ := tendsto_atTop_atTop.mp htop ((B : ℝ) + 1)
    filter_upwards [Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := max A 0 + 1))] with y hy
    by_cases hy_top : y = ⊤
    · simp [hy_top, ENNReal.coe_lt_top]
    · have hlt : max A 0 + 1 < y.toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hy_top).mp hy
      have hge : (B : ℝ) + 1 ≤ g y.toReal := hA y.toReal (by linarith [le_max_left A 0])
      simp only [hy_top, ↓reduceIte]
      calc
        (B : ℝ≥0∞) < ENNReal.ofReal ((B : ℝ) + 1) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
        _ ≤ ENNReal.ofReal (g y.toReal) := ENNReal.ofReal_le_ofReal hge
  · have h_ev : (fun y : ℝ≥0∞ ↦ if y = ⊤ then (⊤ : ℝ≥0∞) else ENNReal.ofReal (g y.toReal))
        =ᶠ[𝓝 x] fun y : ℝ≥0∞ ↦ ENNReal.ofReal (g y.toReal) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy; simp [hy]
    refine ContinuousAt.congr ?_ h_ev.symm
    have ht_toReal : Tendsto ENNReal.toReal (𝓝 x) (𝓝[Ici 0] x.toReal) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(ENNReal.continuousAt_toReal hx).tendsto,
          Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg⟩
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hcont x.toReal ENNReal.toReal_nonneg).tendsto.comp ht_toReal)

theorem monotone_applyENNReal {φ : ℝ → ℝ} (hmono : StrictMonoOn φ (Ici 0)) :
    Monotone (applyENNReal φ) :=
  monotone_ennrealLift hmono.monotoneOn

theorem monotone_invENNReal {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) : Monotone (invENNReal φ) :=
  monotone_ennrealLift (strictMonoOn_invNonneg_of_bijOn hbij hmono).monotoneOn

theorem continuous_applyENNReal {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) : Continuous (applyENNReal φ) :=
  continuous_ennrealLift (continuousOn_Ici_of_bijOn hbij hmono) (tendsto_atTop_of_bijOn hbij hmono)

theorem continuous_invENNReal {φ : ℝ → ℝ} (hbij : BijOn φ (Ici 0) (Ici 0))
    (hmono : StrictMonoOn φ (Ici 0)) : Continuous (invENNReal φ) :=
  continuous_ennrealLift (continuousOn_invNonneg_Ici_of_bijOn hbij hmono)
    (tendsto_atTop_of_bijOn (bijOn_invNonneg_of_bijOn hbij hmono)
      (strictMonoOn_invNonneg_of_bijOn hbij hmono))

end Core

/-! ### 2. Discrete Generalized Minkowski Inequality and Convexity -/

section DiscreteMinkowski

/-- **Discrete generalized Minkowski inequality (forward direction).** If `φ` is in the
Matkowski–Minkowski class, then for any finite weight vector `w` (`MeasureTheory.IsWeightVec w`)
and nonnegative vectors `x, y : ι → ℝ`,
`invNonneg φ (∑ j, w j * φ (x j + y j)) ≤ invNonneg φ (∑ j, w j * φ (x j)) +
invNonneg φ (∑ j, w j * φ (y j))`. -/
theorem IsMatkowskiMinkowski.invNonneg_sum_add_le {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ)
    {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsWeightVec w) {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    invNonneg φ (∑ j, w j * φ (x j + y j)) ≤
      invNonneg φ (∑ j, w j * φ (x j)) + invNonneg φ (∑ j, w j * φ (y j)) := by
  let p : ι → ℝ × ℝ := fun j ↦ (φ (x j), φ (y j))
  have hp_mem : ∀ j ∈ Finset.univ, p j ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := fun j _ ↦
    ⟨hφ.bijOn.mapsTo (hx j), hφ.bijOn.mapsTo (hy j)⟩
  have h_jensen := hφ.concaveOn.le_map_sum (fun j _ ↦ hw.nonneg j) hw.sum_eq_one hp_mem
  have hsum_lhs : ∑ j, w j • matkowskiConjAdd φ (p j) = ∑ j, w j * φ (x j + y j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_eq_mul, matkowskiConjAdd_apply, p,
      invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (hx j),
      invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (hy j)]
  have hsum_pair : ∑ j, w j • p j = (∑ j, w j * φ (x j), ∑ j, w j * φ (y j)) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, p]
  rw [hsum_lhs, hsum_pair, matkowskiConjAdd_apply] at h_jensen
  have hsum_add_nonneg : 0 ≤ ∑ j, w j * φ (x j + y j) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hw.nonneg j) (hφ.bijOn.mapsTo (add_nonneg (hx j) (hy j)))
  have h_inv_le := (invNonneg_le_invNonneg_iff hφ.bijOn hφ.strictMonoOn hsum_add_nonneg
    (hφ.bijOn.mapsTo (add_nonneg (invNonneg_nonneg hφ.bijOn _)
      (invNonneg_nonneg hφ.bijOn _)))).mpr h_jensen
  rwa [invNonneg_apply_self hφ.bijOn hφ.strictMonoOn
    (add_nonneg (invNonneg_nonneg hφ.bijOn _) (invNonneg_nonneg hφ.bijOn _))] at h_inv_le

/-- Every Matkowski–Minkowski generator `φ` is convex on `[0, ∞)` (proved via midpoint convexity
from the `Fin 2` uniform discrete generalized Minkowski inequality). -/
theorem IsMatkowskiMinkowski.convexOn_Ici {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) :
    ConvexOn ℝ (Ici 0) φ := by
  refine TauCeti.convexOn_of_midpoint (convex_Ici 0) hφ.continuousOn_Ici.upperSemicontinuousOn
    fun x hx y hy ↦ ?_
  let w : Fin 2 → ℝ := fun _ ↦ 2⁻¹
  let a : Fin 2 → ℝ := ![x, y]
  let b : Fin 2 → ℝ := ![y, x]
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by fin_cases i <;> [exact hx; exact hy]
  have hb : ∀ i, 0 ≤ b i := fun i ↦ by fin_cases i <;> [exact hy; exact hx]
  have hm := hφ.invNonneg_sum_add_le (w := w) isWeightVec_uniform ha hb
  have h1 : ∑ j, w j * φ (a j + b j) = φ (x + y) := by
    simp [Fin.sum_univ_two, w, a, b, add_comm]; ring_nf
  have h2 : ∑ j, w j * φ (a j) = (φ x + φ y) / 2 := by simp [Fin.sum_univ_two, w, a]; ring
  have h3 : ∑ j, w j * φ (b j) = (φ x + φ y) / 2 := by simp [Fin.sum_univ_two, w, b]; ring
  rw [h1, h2, h3, invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (add_nonneg hx hy)] at hm
  have hmid : (x + y) / 2 ≤ invNonneg φ ((φ x + φ y) / 2) := by linarith
  have h_phi := hφ.monotoneOn (div_nonneg (add_nonneg hx hy) zero_le_two)
    (invNonneg_nonneg hφ.bijOn _) hmid
  rw [apply_invNonneg hφ.bijOn
    (div_nonneg (add_nonneg (hφ.bijOn.mapsTo hx) (hφ.bijOn.mapsTo hy)) zero_le_two)] at h_phi
  simpa [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, div_eq_inv_mul] using h_phi

private lemma dense_convexCombo_set {S : Set ℝ} (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hclosed : ∀ s ∈ S, ∀ t ∈ S, (1 - lam) * s + lam * t ∈ S) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, ∃ t ∈ S, |t - x| ≤ (max lam (1 - lam)) ^ n := by
  intro x hx n
  induction n generalizing x with
  | zero =>
      refine ⟨0, h0, ?_⟩
      simpa [abs_of_nonneg hx.1] using hx.2
  | succ n ih =>
      rcases le_total x lam with hxlam | hlamx
      · obtain ⟨s, hs, hdist⟩ := ih (x / lam)
          ⟨div_nonneg hx.1 hlam0.le, (div_le_one hlam0).mpr hxlam⟩
        refine ⟨(1 - lam) * 0 + lam * s, hclosed 0 h0 s hs, ?_⟩
        rw [mul_zero, zero_add, show lam * s - x = lam * (s - x / lam) by field_simp [hlam0.ne'],
          abs_mul, abs_of_pos hlam0, pow_succ']
        exact mul_le_mul (le_max_left _ _) hdist (abs_nonneg _) (by positivity)
      · have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
        obtain ⟨s, hs, hdist⟩ := ih ((x - lam) / (1 - lam))
          ⟨div_nonneg (sub_nonneg.mpr hlamx) h1m.le, (div_le_one h1m).mpr (by linarith [hx.2])⟩
        refine ⟨(1 - lam) * s + lam * 1, hclosed s hs 1 h1, ?_⟩
        have heq : (1 - lam) * s + lam * 1 - x = (1 - lam) * (s - (x - lam) / (1 - lam)) := by
          field_simp [h1m.ne']; ring
        rw [heq, abs_mul, abs_of_pos h1m, pow_succ']
        exact mul_le_mul (le_max_right _ _) hdist (abs_nonneg _) (by positivity)

/-- **Discrete generalized Minkowski inequality (repaired converse).** Suppose `φ` is a strictly
increasing bijection from `[0, ∞)` onto `[0, ∞)`, and there exist a finite index type `ι` and a
weight vector `w : ι → ℝ` with at least two strictly positive entries such that the discrete
generalized Minkowski inequality holds for all nonnegative `x y : ι → ℝ`. Then
`Real.IsMatkowskiMinkowski φ`. -/
theorem isMatkowskiMinkowski_of_invNonneg_sum_add_le {φ : ℝ → ℝ}
    (hbij : BijOn φ (Ici 0) (Ici 0)) (hmono : StrictMonoOn φ (Ici 0))
    {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsWeightVec w)
    (hpos : ∃ i₁ i₂, i₁ ≠ i₂ ∧ 0 < w i₁ ∧ 0 < w i₂)
    (hm : ∀ x y : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      invNonneg φ (∑ j, w j * φ (x j + y j)) ≤
        invNonneg φ (∑ j, w j * φ (x j)) + invNonneg φ (∑ j, w j * φ (y j))) :
    IsMatkowskiMinkowski φ := by
  classical
  refine ⟨hbij, hmono, (convex_Ici 0).prod (convex_Ici 0), ?_⟩
  obtain ⟨i₁, i₂, hne, hw₁, hw₂⟩ := hpos
  let lam : ℝ := w i₁
  have h1mlam : 1 - lam = ∑ j ∈ Finset.univ.erase i₁, w j := by
    have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₁)
    rw [hw.sum_eq_one] at hadd; linarith
  have hlam1 : lam < 1 := by
    have hle : w i₂ ≤ ∑ j ∈ Finset.univ.erase i₁, w j :=
      Finset.single_le_sum (fun j _ ↦ hw.nonneg j)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)
    linarith
  let F := matkowskiConjAdd φ
  let D : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)
  have hD_conv : Convex ℝ D := (convex_Ici 0).prod (convex_Ici 0)
  have hlam_concave : ∀ p ∈ D, ∀ q ∈ D,
      (1 - lam) * F p + lam * F q ≤ F ((1 - lam) • p + lam • q) := by
    intro p hp q hq
    let x : ι → ℝ := fun j ↦ if j = i₁ then invNonneg φ q.1 else invNonneg φ p.1
    let y : ι → ℝ := fun j ↦ if j = i₁ then invNonneg φ q.2 else invNonneg φ p.2
    have hsplit : ∀ (f : ι → ℝ) (a b : ℝ),
        (∀ j, (if j = i₁ then b else a) = f j) →
        ∑ j, w j * f j = (1 - lam) * a + lam * b := fun f a b hf ↦ by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w j * f j) (Finset.mem_univ i₁)]
      have hfst : w i₁ * f i₁ = lam * b := by
        rw [← hf i₁]; simp [lam]
      have hrest : ∑ j ∈ Finset.univ.erase i₁, w j * f j = (1 - lam) * a := by
        calc
          ∑ j ∈ Finset.univ.erase i₁, w j * f j = ∑ j ∈ Finset.univ.erase i₁, w j * a :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [← hf j]; simp [(Finset.mem_erase.mp hj).1]
          _ = (∑ j ∈ Finset.univ.erase i₁, w j) * a := (Finset.sum_mul _ _ _).symm
          _ = (1 - lam) * a := by rw [h1mlam]
      rw [hfst, hrest, add_comm]
    have hsum_x : ∑ j, w j * φ (x j) = (1 - lam) * p.1 + lam * q.1 :=
      hsplit (fun j ↦ φ (x j)) p.1 q.1 fun j ↦ by
        dsimp only [x]; split_ifs
        · rw [apply_invNonneg hbij hq.1]
        · rw [apply_invNonneg hbij hp.1]
    have hsum_y : ∑ j, w j * φ (y j) = (1 - lam) * p.2 + lam * q.2 :=
      hsplit (fun j ↦ φ (y j)) p.2 q.2 fun j ↦ by
        dsimp only [y]; split_ifs
        · rw [apply_invNonneg hbij hq.2]
        · rw [apply_invNonneg hbij hp.2]
    have hsum_add : ∑ j, w j * φ (x j + y j) = (1 - lam) * F p + lam * F q :=
      hsplit (fun j ↦ φ (x j + y j)) (F p) (F q) fun j ↦ by
        dsimp only [x, y, F, matkowskiConjAdd_def]; split_ifs <;> rfl
    have hineq := hm x y (fun j ↦ by dsimp only [x]; split_ifs <;> exact invNonneg_nonneg hbij _)
      (fun j ↦ by dsimp only [y]; split_ifs <;> exact invNonneg_nonneg hbij _)
    rw [hsum_add, hsum_x, hsum_y] at hineq
    have h_lhs_nonneg : 0 ≤ (1 - lam) * F p + lam * F q := by
      have hFp : 0 ≤ F p :=
        hbij.mapsTo (add_nonneg (invNonneg_nonneg hbij p.1) (invNonneg_nonneg hbij p.2))
      have hFq : 0 ≤ F q :=
        hbij.mapsTo (add_nonneg (invNonneg_nonneg hbij q.1) (invNonneg_nonneg hbij q.2))
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hlam1.le) hFp) (mul_nonneg hw₁.le hFq)
    have h_phi := hmono.monotoneOn (invNonneg_nonneg hbij _)
      (add_nonneg (invNonneg_nonneg hbij _) (invNonneg_nonneg hbij _)) hineq
    rwa [apply_invNonneg hbij h_lhs_nonneg] at h_phi
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∀ p ∈ D, ∀ q ∈ D,
    (1 - t) * F p + t * F q ≤ F ((1 - t) • p + t • q)}
  have hclosed : ∀ s ∈ S, ∀ t ∈ S, (1 - lam) * s + lam * t ∈ S := by
    intro s hs t ht
    refine ⟨⟨by nlinarith [hs.1.1, ht.1.1], by nlinarith [hs.1.2, ht.1.2]⟩, fun p hp q hq ↦ ?_⟩
    let p' := (1 - s) • p + s • q
    let q' := (1 - t) • p + t • q
    have hp' : p' ∈ D := hD_conv hp hq (sub_nonneg.mpr hs.1.2) hs.1.1 (sub_add_cancel 1 s)
    have hq' : q' ∈ D := hD_conv hp hq (sub_nonneg.mpr ht.1.2) ht.1.1 (sub_add_cancel 1 t)
    have hcomb : (1 - lam) • p' + lam • q' =
        (1 - ((1 - lam) * s + lam * t)) • p + ((1 - lam) * s + lam * t) • q := by
      ext <;> simp [p', q'] <;> ring
    have h3 := hlam_concave p' hp' q' hq'
    rw [hcomb] at h3
    calc
      (1 - ((1 - lam) * s + lam * t)) * F p + ((1 - lam) * s + lam * t) * F q
          = (1 - lam) * ((1 - s) * F p + s * F q) + lam * ((1 - t) * F p + t * F q) := by ring
      _ ≤ (1 - lam) * F p' + lam * F q' := by nlinarith [hs.2 p hp q hq, ht.2 p hp q hq]
      _ ≤ F ((1 - ((1 - lam) * s + lam * t)) • p + ((1 - lam) * s + lam * t) • q) := h3
  have hF_cont := continuousOn_matkowskiConjAdd_of_bijOn hbij hmono
  intro p hp q hq a b ha hb hab
  have hseq : ∀ n : ℕ, ∃ t ∈ S, |t - b| ≤ (max lam (1 - lam)) ^ n :=
    fun n ↦ dense_convexCombo_set
      (⟨⟨le_rfl, zero_le_one⟩, fun _ _ _ _ ↦ by simp⟩ : (0 : ℝ) ∈ S)
      (⟨⟨zero_le_one, le_rfl⟩, fun _ _ _ _ ↦ by simp⟩ : (1 : ℝ) ∈ S)
      hw₁ hlam1 hclosed b ⟨hb, by linarith⟩ n
  choose t htS hdist using hseq
  have ht_tendsto : Tendsto t atTop (𝓝 b) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa [Real.norm_eq_abs] using hdist n)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_trans hw₁.le (le_max_left _ _))
        (max_lt hlam1 (by linarith)))
  have h_lhs_tendsto : Tendsto (fun n ↦ (1 - t n) * F p + t n * F q) atTop
      (𝓝 ((1 - b) * F p + b * F q)) :=
    ((tendsto_const_nhds.sub ht_tendsto).mul_const _).add (ht_tendsto.mul_const _)
  have h_arg_tendsto : Tendsto (fun n ↦ (1 - t n) • p + t n • q) atTop
      (𝓝[D] ((1 - b) • p + b • q)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((tendsto_const_nhds.sub ht_tendsto).smul_const p).add (ht_tendsto.smul_const q),
        Eventually.of_forall fun n ↦
          hD_conv hp hq (sub_nonneg.mpr (htS n).1.2) (htS n).1.1 (sub_add_cancel 1 (t n))⟩
  have h_rhs_tendsto : Tendsto (fun n ↦ F ((1 - t n) • p + t n • q)) atTop
      (𝓝 (F ((1 - b) • p + b • q))) :=
    ((hF_cont _ (hD_conv hp hq (by linarith) hb (by linarith))).tendsto).comp h_arg_tendsto
  have hle := le_of_tendsto_of_tendsto' h_lhs_tendsto h_rhs_tendsto fun n ↦ (htS n).2 p hp q hq
  have ha_eq : a = 1 - b := by linarith
  simpa only [← ha_eq, smul_eq_mul] using hle

end DiscreteMinkowski

/-! ### 3. Integral Generalized Minkowski Inequality -/

section IntegralMinkowski

private lemma matkowskiConjAdd_le_linear {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      matkowskiConjAdd φ (u, v) ≤ K * (u + v + 1) := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  obtain ⟨p₀, _, hp₀_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
    ((continuousOn_matkowskiConjAdd_of_bijOn hφ.bijOn hφ.strictMonoOn).mono
      (fun p hp ↦ ⟨hp.1.1, hp.2.1⟩))
  have hK_nonneg : 0 ≤ matkowskiConjAdd φ p₀ :=
    hφ.bijOn.mapsTo (add_nonneg (invNonneg_nonneg hφ.bijOn _) (invNonneg_nonneg hφ.bijOn _))
  refine ⟨matkowskiConjAdd φ p₀, hK_nonneg, fun u v hu hv ↦ ?_⟩
  by_cases huv : u + v ≤ 1
  · exact (hp₀_max ⟨⟨hu, by linarith⟩, ⟨hv, by linarith⟩⟩).trans
      (le_mul_of_one_le_right hK_nonneg (by linarith))
  · have huv_gt : 1 < u + v := not_le.mp huv
    have huv_pos : 0 < u + v := zero_lt_one.trans huv_gt
    let t : ℝ := (u + v)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr huv_pos
    have hscaled : (t * u, t * v) ∈ S :=
      ⟨⟨mul_nonneg ht_pos.le hu, by
          rw [show t * u = u / (u + v) by ring, div_le_one huv_pos]; linarith⟩,
       ⟨mul_nonneg ht_pos.le hv, by
          rw [show t * v = v / (u + v) by ring, div_le_one huv_pos]; linarith⟩⟩
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
      ⟨mem_Ici.mpr le_rfl, mem_Ici.mpr le_rfl⟩
    have huv_mem : (u, v) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := ⟨mem_Ici.mpr hu, mem_Ici.mpr hv⟩
    have hconc := hφ.concaveOn.2 h00 huv_mem
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ huv_gt.le)) ht_pos.le (sub_add_cancel 1 t)
    have hF0 : matkowskiConjAdd φ (0, 0) = 0 := by simp [hφ.invNonneg_zero, hφ.map_zero]
    have hpt : (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • (u, v) = (t * u, t * v) := by
      ext <;> simp [smul_eq_mul]
    rw [hF0, smul_eq_mul, mul_zero, zero_add, hpt] at hconc
    have h_le : t * matkowskiConjAdd φ (u, v) ≤ matkowskiConjAdd φ p₀ :=
      hconc.trans (hp₀_max hscaled)
    have h_mul : matkowskiConjAdd φ (u, v) ≤ t⁻¹ * matkowskiConjAdd φ p₀ :=
      (le_inv_mul_iff₀ ht_pos).mpr (by simpa [mul_comm] using h_le)
    have h_fin : matkowskiConjAdd φ (u, v) ≤ matkowskiConjAdd φ p₀ * (u + v) := by
      simpa [t, inv_inv, mul_comm] using h_mul
    exact h_fin.trans (mul_le_mul_of_nonneg_left (by linarith) hK_nonneg)

/-- Automatic integrability of `φ (f₀ x + f₁ x)` for nonnegative `AEMeasurable` functions `f₀`,
`f₁` on a probability space when `φ ∘ f₀` and `φ ∘ f₁` are integrable. -/
theorem IsMatkowskiMinkowski.integrable_add {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f₀ f₁ : X → ℝ} (hf₀_meas : AEMeasurable f₀ μ) (hf₁_meas : AEMeasurable f₁ μ)
    (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hf₀_int : Integrable (fun x ↦ φ (f₀ x)) μ) (hf₁_int : Integrable (fun x ↦ φ (f₁ x)) μ) :
    Integrable (fun x ↦ φ (f₀ x + f₁ x)) μ := by
  have hcont_max : Continuous fun x : ℝ ↦ φ (max x 0) :=
    hφ.continuousOn_Ici.comp_continuous (continuous_id.max continuous_const)
      fun x ↦ le_max_right x 0
  have hae_meas : AEStronglyMeasurable (fun x ↦ φ (f₀ x + f₁ x)) μ := by
    have heq : (fun x ↦ φ (f₀ x + f₁ x)) = fun x ↦ φ (max (f₀ x + f₁ x) 0) := by
      ext x; rw [max_eq_left (add_nonneg (hf₀_nonneg x) (hf₁_nonneg x))]
    rw [heq]
    exact (hcont_max.measurable.comp_aemeasurable (hf₀_meas.add hf₁_meas)).aestronglyMeasurable
  obtain ⟨K, _, hK⟩ := matkowskiConjAdd_le_linear hφ
  refine (((hf₀_int.add hf₁_int).add (integrable_const 1)).const_mul K).mono' hae_meas
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hφ.bijOn.mapsTo (add_nonneg (hf₀_nonneg x) (hf₁_nonneg x)))]
  have hconj : φ (f₀ x + f₁ x) = matkowskiConjAdd φ (φ (f₀ x), φ (f₁ x)) := by
    simp [invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (hf₀_nonneg x),
      invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (hf₁_nonneg x)]
  rw [hconj]
  exact hK _ _ (hφ.bijOn.mapsTo (hf₀_nonneg x)) (hφ.bijOn.mapsTo (hf₁_nonneg x))

/-- **Integral generalized Minkowski inequality (Bochner probability-integral form).** For any
probability measure `μ` and nonnegative `AEMeasurable` functions `f₀, f₁ : X → ℝ` with `φ ∘ f₀`
and `φ ∘ f₁` integrable,
`invNonneg φ (∫ x, φ (f₀ x + f₁ x) ∂μ) ≤ invNonneg φ (∫ x, φ (f₀ x) ∂μ) +
invNonneg φ (∫ x, φ (f₁ x) ∂μ)`. -/
theorem IsMatkowskiMinkowski.invNonneg_integral_add_le {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f₀ f₁ : X → ℝ} (hf₀_meas : AEMeasurable f₀ μ) (hf₁_meas : AEMeasurable f₁ μ)
    (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hf₀_int : Integrable (fun x ↦ φ (f₀ x)) μ) (hf₁_int : Integrable (fun x ↦ φ (f₁ x)) μ) :
    invNonneg φ (∫ x, φ (f₀ x + f₁ x) ∂μ) ≤
      invNonneg φ (∫ x, φ (f₀ x) ∂μ) + invNonneg φ (∫ x, φ (f₁ x) ∂μ) := by
  have hadd_int := hφ.integrable_add hf₀_meas hf₁_meas hf₀_nonneg hf₁_nonneg hf₀_int hf₁_int
  let p : X → ℝ × ℝ := fun x ↦ (φ (f₀ x), φ (f₁ x))
  have hp_mem : ∀ᵐ x ∂μ, p x ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := Eventually.of_forall fun x ↦
    ⟨hφ.bijOn.mapsTo (hf₀_nonneg x), hφ.bijOn.mapsTo (hf₁_nonneg x)⟩
  have hp_int : Integrable p μ := hf₀_int.prodMk hf₁_int
  have hcomp_eq : (fun x ↦ matkowskiConjAdd φ (p x)) = fun x ↦ φ (f₀ x + f₁ x) := by
    ext x
    simp [p, invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (hf₀_nonneg x),
      invNonneg_apply_self hφ.bijOn hφ.strictMonoOn (hf₁_nonneg x)]
  have hjensen := hφ.concaveOn.le_map_integral
    (continuousOn_matkowskiConjAdd_of_bijOn hφ.bijOn hφ.strictMonoOn)
    (isClosed_Ici.prod isClosed_Ici) hp_mem hp_int
    (by simpa [Function.comp_def, hcomp_eq] using hadd_int)
  change ∫ x, (fun x ↦ matkowskiConjAdd φ (p x)) x ∂μ ≤ matkowskiConjAdd φ (∫ x, p x ∂μ) at hjensen
  rw [hcomp_eq] at hjensen
  have hp_int_eq : ∫ x, p x ∂μ = (∫ x, φ (f₀ x) ∂μ, ∫ x, φ (f₁ x) ∂μ) := by
    ext
    · exact fst_integral hp_int
    · exact snd_integral hp_int
  rw [hp_int_eq, matkowskiConjAdd_apply] at hjensen
  have h_add_nonneg : 0 ≤ ∫ x, φ (f₀ x + f₁ x) ∂μ :=
    integral_nonneg fun x ↦ hφ.bijOn.mapsTo (add_nonneg (hf₀_nonneg x) (hf₁_nonneg x))
  have h_inv_le := (invNonneg_le_invNonneg_iff hφ.bijOn hφ.strictMonoOn h_add_nonneg
    (hφ.bijOn.mapsTo (add_nonneg (invNonneg_nonneg hφ.bijOn _)
      (invNonneg_nonneg hφ.bijOn _)))).mpr hjensen
  rwa [invNonneg_apply_self hφ.bijOn hφ.strictMonoOn
    (add_nonneg (invNonneg_nonneg hφ.bijOn _) (invNonneg_nonneg hφ.bijOn _))] at h_inv_le

/-- **Extended-nonnegative integral generalized Minkowski inequality (`lintegral` form).** For any
probability measure `μ` and any `AEMeasurable` functions `f₀, f₁ : X → ℝ≥0∞`,
`invENNReal φ (∫⁻ x, applyENNReal φ (f₀ x + f₁ x) ∂μ) ≤
invENNReal φ (∫⁻ x, applyENNReal φ (f₀ x) ∂μ) + invENNReal φ (∫⁻ x, applyENNReal φ (f₁ x) ∂μ)`. -/
theorem IsMatkowskiMinkowski.invENNReal_lintegral_add_le {φ : ℝ → ℝ} (hφ : IsMatkowskiMinkowski φ)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f₀ f₁ : X → ℝ≥0∞} (hf₀ : AEMeasurable f₀ μ) (hf₁ : AEMeasurable f₁ μ) :
    invENNReal φ (∫⁻ x, applyENNReal φ (f₀ x + f₁ x) ∂μ) ≤
      invENNReal φ (∫⁻ x, applyENNReal φ (f₀ x) ∂μ) +
        invENNReal φ (∫⁻ x, applyENNReal φ (f₁ x) ∂μ) := by
  let g₀ : ℕ → X → ℝ := fun n x ↦ (min (f₀ x) (n : ℝ≥0∞)).toReal
  let g₁ : ℕ → X → ℝ := fun n x ↦ (min (f₁ x) (n : ℝ≥0∞)).toReal
  have hg_meas : ∀ (f : X → ℝ≥0∞), AEMeasurable f μ → ∀ n : ℕ,
      AEMeasurable (fun x ↦ (min (f x) (n : ℝ≥0∞)).toReal) μ :=
    fun f hf n ↦ (hf.min aemeasurable_const).ennreal_toReal
  have hg_int : ∀ (f : X → ℝ≥0∞), AEMeasurable f μ → ∀ n : ℕ,
      Integrable (fun x ↦ φ ((min (f x) (n : ℝ≥0∞)).toReal)) μ := by
    intro f hf n
    have hcont_max : Continuous fun x : ℝ ↦ φ (max x 0) :=
      hφ.continuousOn_Ici.comp_continuous (continuous_id.max continuous_const)
        fun x ↦ le_max_right x 0
    have hae : AEStronglyMeasurable (fun x ↦ φ ((min (f x) (n : ℝ≥0∞)).toReal)) μ := by
      have heq : (fun x ↦ φ ((min (f x) (n : ℝ≥0∞)).toReal)) =
          fun x ↦ φ (max ((min (f x) (n : ℝ≥0∞)).toReal) 0) := by
        ext x; rw [max_eq_left ENNReal.toReal_nonneg]
      rw [heq]
      exact (hcont_max.measurable.comp_aemeasurable (hg_meas f hf n)).aestronglyMeasurable
    refine (integrable_const (φ n)).mono' hae (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ.bijOn.mapsTo ENNReal.toReal_nonneg)]
    have hle : (min (f x) (n : ℝ≥0∞)).toReal ≤ n := by
      simpa [ENNReal.toReal_natCast] using
        ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right _ _)
    exact hφ.monotoneOn ENNReal.toReal_nonneg (Nat.cast_nonneg n) hle
  have htrunc_le : ∀ n : ℕ,
      invENNReal φ (∫⁻ x, applyENNReal φ (min (f₀ x) n + min (f₁ x) n) ∂μ) ≤
        invENNReal φ (∫⁻ x, applyENNReal φ (min (f₀ x) n) ∂μ) +
          invENNReal φ (∫⁻ x, applyENNReal φ (min (f₁ x) n) ∂μ) := by
    intro n
    have hbochner := hφ.invNonneg_integral_add_le (hg_meas f₀ hf₀ n) (hg_meas f₁ hf₁ n)
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (hg_int f₀ hf₀ n) (hg_int f₁ hf₁ n)
    have hadd_int := hφ.integrable_add (hg_meas f₀ hf₀ n) (hg_meas f₁ hf₁ n)
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (hg_int f₀ hf₀ n) (hg_int f₁ hf₁ n)
    have h_ofReal_add : ∫⁻ x, applyENNReal φ (min (f₀ x) n + min (f₁ x) n) ∂μ =
        ENNReal.ofReal (∫ x, φ (g₀ n x + g₁ n x) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hadd_int
        (Eventually.of_forall fun x ↦
          hφ.bijOn.mapsTo (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
      refine lintegral_congr fun x ↦ ?_
      have h0 : min (f₀ x) (n : ℝ≥0∞) = ENNReal.ofReal (g₀ n x) :=
        (ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne).symm
      have h1 : min (f₁ x) (n : ℝ≥0∞) = ENNReal.ofReal (g₁ n x) :=
        (ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne).symm
      rw [h0, h1, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        applyENNReal_ofReal φ (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    have h_ofReal_single : ∀ (f : X → ℝ≥0∞), AEMeasurable f μ →
        ∫⁻ x, applyENNReal φ (min (f x) n) ∂μ =
          ENNReal.ofReal (∫ x, φ ((min (f x) (n : ℝ≥0∞)).toReal) ∂μ) := fun f hf ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hg_int f hf n)
        (Eventually.of_forall fun x ↦ hφ.bijOn.mapsTo ENNReal.toReal_nonneg)]
      refine lintegral_congr fun x ↦ ?_
      rw [(ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne).symm,
        applyENNReal_ofReal φ ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    rw [h_ofReal_add, h_ofReal_single f₀ hf₀, h_ofReal_single f₁ hf₁,
      invENNReal_ofReal φ (integral_nonneg fun x ↦
        hφ.bijOn.mapsTo (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)),
      invENNReal_ofReal φ (integral_nonneg fun x ↦ hφ.bijOn.mapsTo ENNReal.toReal_nonneg),
      invENNReal_ofReal φ (integral_nonneg fun x ↦ hφ.bijOn.mapsTo ENNReal.toReal_nonneg)]
    exact (ENNReal.ofReal_le_ofReal hbochner).trans ENNReal.ofReal_add_le
  have hcont_app := continuous_applyENNReal hφ.bijOn hφ.strictMonoOn
  have hmono_app := monotone_applyENNReal hφ.strictMonoOn
  have hcont_inv := continuous_invENNReal hφ.bijOn hφ.strictMonoOn
  have hmin_tendsto : ∀ a : ℝ≥0∞, Tendsto (fun n : ℕ ↦ min a (n : ℝ≥0∞)) atTop (𝓝 a) := fun a ↦ by
    simpa [min_top_right] using tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
  have hmin_mono : ∀ a : ℝ≥0∞, Monotone fun n : ℕ ↦ min a (n : ℝ≥0∞) := fun _ _ _ hij ↦
    min_le_min le_rfl (Nat.cast_le.mpr hij)
  have h_lim_add := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ hcont_app.measurable.comp_aemeasurable
      ((hf₀.min aemeasurable_const).add (hf₁.min aemeasurable_const)))
    (Eventually.of_forall fun x _ _ hij ↦
      hmono_app (add_le_add (hmin_mono (f₀ x) hij) (hmin_mono (f₁ x) hij)))
    (Eventually.of_forall fun x ↦
      hcont_app.continuousAt.tendsto.comp ((hmin_tendsto (f₀ x)).add (hmin_tendsto (f₁ x))))
  have h_lim_single : ∀ (f : X → ℝ≥0∞), AEMeasurable f μ →
      Tendsto (fun n : ℕ ↦ ∫⁻ x, applyENNReal φ (min (f x) n) ∂μ)
        atTop (𝓝 (∫⁻ x, applyENNReal φ (f x) ∂μ)) := fun f hf ↦
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ hcont_app.measurable.comp_aemeasurable (hf.min aemeasurable_const))
      (Eventually.of_forall fun x _ _ hij ↦ hmono_app (hmin_mono (f x) hij))
      (Eventually.of_forall fun x ↦ hcont_app.continuousAt.tendsto.comp (hmin_tendsto (f x)))
  exact le_of_tendsto_of_tendsto (hcont_inv.continuousAt.tendsto.comp h_lim_add)
    ((hcont_inv.continuousAt.tendsto.comp (h_lim_single f₀ hf₀)).add
      (hcont_inv.continuousAt.tendsto.comp (h_lim_single f₁ hf₁)))
    (Eventually.of_forall htrunc_le)

/-- Extended-nonnegative integral generalized Minkowski inequality for nonnegative real-valued
`AEMeasurable` functions `f₀, f₁ : X → ℝ` without integrability assumptions. -/
theorem IsMatkowskiMinkowski.invENNReal_lintegral_ofReal_add_le {φ : ℝ → ℝ}
    (hφ : IsMatkowskiMinkowski φ) {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f₀ f₁ : X → ℝ} (hf₀_meas : AEMeasurable f₀ μ)
    (hf₁_meas : AEMeasurable f₁ μ) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) :
    invENNReal φ (∫⁻ x, ENNReal.ofReal (φ (f₀ x + f₁ x)) ∂μ) ≤
      invENNReal φ (∫⁻ x, ENNReal.ofReal (φ (f₀ x)) ∂μ) +
        invENNReal φ (∫⁻ x, ENNReal.ofReal (φ (f₁ x)) ∂μ) := by
  have hineq := hφ.invENNReal_lintegral_add_le hf₀_meas.ennreal_ofReal hf₁_meas.ennreal_ofReal
  have h0 : (fun x ↦ applyENNReal φ (ENNReal.ofReal (f₀ x))) =
      fun x ↦ ENNReal.ofReal (φ (f₀ x)) := by ext x; exact applyENNReal_ofReal φ (hf₀_nonneg x)
  have h1 : (fun x ↦ applyENNReal φ (ENNReal.ofReal (f₁ x))) =
      fun x ↦ ENNReal.ofReal (φ (f₁ x)) := by ext x; exact applyENNReal_ofReal φ (hf₁_nonneg x)
  have hadd : (fun x ↦ applyENNReal φ (ENNReal.ofReal (f₀ x) + ENNReal.ofReal (f₁ x))) =
      fun x ↦ ENNReal.ofReal (φ (f₀ x + f₁ x)) := by
    ext x
    rw [← ENNReal.ofReal_add (hf₀_nonneg x) (hf₁_nonneg x),
      applyENNReal_ofReal φ (add_nonneg (hf₀_nonneg x) (hf₁_nonneg x))]
  rwa [h0, h1, hadd] at hineq

end IntegralMinkowski

end Real
