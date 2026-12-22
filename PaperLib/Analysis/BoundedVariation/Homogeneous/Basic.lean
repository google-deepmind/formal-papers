/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.Space
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.BoundedVariation.Composition
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.Poincare
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Homogeneous Spaces of Bounded Variation

This file introduces functions vanishing at infinity in measure
(`MeasureTheory.VanishesAtInfinity`), the homogeneous bounded variation predicate
(`BoundedVariation.MemDotBV`), the normed vector space `BoundedVariation.DotBV` of
almost-everywhere classes of locally integrable functions vanishing at infinity with finite total
variation on the whole space, and the isometric scaling-translation group
(`BoundedVariation.dotBVScaleShiftFun`, `BoundedVariation.DotBV.scaleShift`).

Unlike the inhomogeneous space `TauCeti.BV μ ⊤`, elements of `BoundedVariation.DotBV μ` are not
required to be globally integrable; the condition `MeasureTheory.VanishesAtInfinity` rules out
nonzero constants on nontrivial spaces, making the total variation seminorm `|Du|(E)` a genuine
norm. Local integrability is explicitly included in `BoundedVariation.MemDotBV` to guard Mathlib's
integral default `0` on non-locally-integrable functions.

## Main declarations

* `MeasureTheory.VanishesAtInfinity`: predicate asserting that all superlevel sets
  `{x | ENNReal.ofReal M < ‖u x‖ₑ}` with `M > 0` have finite measure, with closure properties
  (`.congr_ae`, `.mono_measure`, `.zero`, `.neg`, `.add`, `.sub`, `.smul`, `.of_memLp`,
  `.comp_lipschitz`, `.comp_add_right`, `.comp_smul`) and negative witness
  `MeasureTheory.not_vanishesAtInfinity_one_volume`.
* `BoundedVariation.MemDotBV`: unbundled homogeneous BV membership predicate
  `LocallyIntegrable u μ ∧ VanishesAtInfinity u μ ∧ totalVariationOn μ ⊤ u < ∞`, with closure
  under linear operations, Lipschitz postcomposition vanishing at `0`, translations, and nonzero
  dilations.
* `BoundedVariation.dotBVSubmodule` and `BoundedVariation.DotBV`: the submodule of `E →ₘ[μ] ℝ` and
  bundled normed real vector space carrier equipped with `‖u‖ = (totalVariationOn μ ⊤ u).toReal`.
* `BoundedVariation.DotBV.norm_eq_zero_iff`, `BoundedVariation.DotBV.instNormedAddCommGroup`, and
  `BoundedVariation.DotBV.instNormedSpace`: positive definiteness and normed-space structure for
  `[Nontrivial E]`.
* `BoundedVariation.dotBVScaleShiftFun` and `BoundedVariation.DotBV.scaleShift`: the
  scaling-translation group action `g[j, y] u(x) = 2 ^ ((d - 1) * j) * u (2 ^ j • (x - y))` as
  linear isometric equivalences `DotBV μ ≃ₗᵢ[ℝ] DotBV μ`.
* `ContDiff.memDotBV_of_hasCompactSupport`, `BoundedVariation.DotBV.instNontrivial`, and concrete
  witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)` confirming non-vacuity.

## References

* Lin Zhao, *Cocompact imbedding theorem for functions of bounded variation into Lorentz
  spaces*, arXiv:2112.02327 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set
open scoped ENNReal NNReal

section VanishesAtInfinity

variable {α E : Type*} [MeasurableSpace α]

/-- A function `u : α → E` **vanishes at infinity** with respect to a measure `μ` if every
superlevel set `{x | ENNReal.ofReal M < ‖u x‖ₑ}` with `M > 0` has finite `μ`-measure. -/
def VanishesAtInfinity [ENorm E] (u : α → E) (μ : Measure α) : Prop :=
  ∀ M : ℝ, 0 < M → μ {x | ENNReal.ofReal M < ‖u x‖ₑ} < ∞

/-- Definitional characterization of `MeasureTheory.VanishesAtInfinity`. -/
theorem vanishesAtInfinity_def [ENorm E] (u : α → E) (μ : Measure α) :
    VanishesAtInfinity u μ ↔ ∀ M : ℝ, 0 < M → μ {x | ENNReal.ofReal M < ‖u x‖ₑ} < ∞ :=
  Iff.rfl

/-- Simp and grind characterization of `MeasureTheory.VanishesAtInfinity`. -/
@[simp, grind =]
theorem vanishesAtInfinity_iff [ENorm E] (u : α → E) (μ : Measure α) :
    VanishesAtInfinity u μ ↔ ∀ M : ℝ, 0 < M → μ {x | ENNReal.ofReal M < ‖u x‖ₑ} < ∞ :=
  Iff.rfl

/-- For real-valued functions, `MeasureTheory.VanishesAtInfinity` means that every superlevel set
`{x | M < |u x|}` with `M > 0` has finite `μ`-measure. -/
theorem vanishesAtInfinity_iff_real {u : α → ℝ} {μ : Measure α} :
    VanishesAtInfinity u μ ↔ ∀ M : ℝ, 0 < M → μ {x | M < |u x|} < ∞ := by
  rw [vanishesAtInfinity_iff]
  refine forall₂_congr fun M hM ↦ ?_
  have hset : {x | ENNReal.ofReal M < ‖u x‖ₑ} = {x | M < |u x|} := by
    ext x
    simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM.le
  rw [hset]

/-- Vanishing at infinity is preserved by equality almost everywhere. -/
theorem VanishesAtInfinity.congr_ae [ENorm E] {u v : α → E} {μ : Measure α}
    (hu : VanishesAtInfinity u μ) (h : u =ᵐ[μ] v) : VanishesAtInfinity v μ := by
  rw [vanishesAtInfinity_iff] at hu ⊢
  intro M hM
  have hsub : {x | ENNReal.ofReal M < ‖v x‖ₑ} ⊆
      {x | ENNReal.ofReal M < ‖u x‖ₑ} ∪ {x | u x ≠ v x} := by
    intro x hx
    by_cases huv : u x = v x
    · exact Or.inl (by simpa [huv] using hx)
    · exact Or.inr huv
  have hnull : μ {x | u x ≠ v x} = 0 := ae_iff.1 h
  refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
  rw [hnull, add_zero]
  exact hu M hM

/-- Vanishing at infinity is invariant under equality almost everywhere. -/
theorem vanishesAtInfinity_congr_ae [ENorm E] {u v : α → E} {μ : Measure α} (h : u =ᵐ[μ] v) :
    VanishesAtInfinity u μ ↔ VanishesAtInfinity v μ :=
  ⟨fun hu ↦ hu.congr_ae h, fun hv ↦ hv.congr_ae h.symm⟩

/-- Vanishing at infinity is monotone under shrinking the measure. -/
theorem VanishesAtInfinity.mono_measure [ENorm E] {u : α → E} {μ ν : Measure α}
    (hν : VanishesAtInfinity u ν) (h : μ ≤ ν) : VanishesAtInfinity u μ := by
  rw [vanishesAtInfinity_iff] at hν ⊢
  intro M hM
  exact (h {x | ENNReal.ofReal M < ‖u x‖ₑ}).trans_lt (hν M hM)

/-- The zero function vanishes at infinity for every measure. -/
theorem VanishesAtInfinity.zero [TopologicalSpace E] [ESeminormedAddMonoid E] {μ : Measure α} :
    VanishesAtInfinity (0 : α → E) μ := by
  simp [vanishesAtInfinity_iff]

/-- Negation preserves vanishing at infinity. -/
theorem VanishesAtInfinity.neg [SeminormedAddGroup E] {u : α → E} {μ : Measure α}
    (hu : VanishesAtInfinity u μ) : VanishesAtInfinity (-u) μ := by
  simpa [vanishesAtInfinity_iff] using hu

/-- Vanishing at infinity is invariant under negation. -/
theorem vanishesAtInfinity_neg_iff [SeminormedAddGroup E] {u : α → E} {μ : Measure α} :
    VanishesAtInfinity (-u) μ ↔ VanishesAtInfinity u μ :=
  ⟨fun h ↦ by simpa using h.neg, VanishesAtInfinity.neg⟩

/-- The sum of two functions vanishing at infinity vanishes at infinity. -/
theorem VanishesAtInfinity.add [TopologicalSpace E] [ESeminormedAddMonoid E] {u v : α → E}
    {μ : Measure α} (hu : VanishesAtInfinity u μ) (hv : VanishesAtInfinity v μ) :
    VanishesAtInfinity (u + v) μ := by
  rw [vanishesAtInfinity_iff] at hu hv ⊢
  intro M hM
  have hM2 : 0 < M / 2 := half_pos hM
  have hsub : {x | ENNReal.ofReal M < ‖(u + v) x‖ₑ} ⊆
      {x | ENNReal.ofReal (M / 2) < ‖u x‖ₑ} ∪ {x | ENNReal.ofReal (M / 2) < ‖v x‖ₑ} := by
    intro x hx
    by_contra hnot
    rw [mem_union, not_or, mem_ofPred_eq, mem_ofPred_eq, not_lt, not_lt] at hnot
    have hsum : ENNReal.ofReal (M / 2) + ENNReal.ofReal (M / 2) = ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_add hM2.le hM2.le, add_halves]
    have hle : ‖(u + v) x‖ₑ ≤ ENNReal.ofReal M :=
      (eNorm_add_le (u x) (v x)).trans ((add_le_add hnot.1 hnot.2).trans_eq hsum)
    exact (not_le_of_gt hx) hle
  exact (measure_mono hsub).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hu (M / 2) hM2, hv (M / 2) hM2⟩))

/-- The difference of two functions vanishing at infinity vanishes at infinity. -/
theorem VanishesAtInfinity.sub [SeminormedAddGroup E] {u v : α → E} {μ : Measure α}
    (hu : VanishesAtInfinity u μ) (hv : VanishesAtInfinity v μ) :
    VanishesAtInfinity (u - v) μ := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Scalar multiplication preserves vanishing at infinity. -/
theorem VanishesAtInfinity.smul {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SeminormedAddGroup E]
    [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] {u : α → E} {μ : Measure α}
    (hu : VanishesAtInfinity u μ) (c : 𝕜) : VanishesAtInfinity (c • u) μ := by
  rw [vanishesAtInfinity_iff] at hu ⊢
  intro M hM
  rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hcpos
  · have hzero : ∀ x, ‖c • u x‖ₑ = 0 := fun x ↦ by
      have hc0' : ‖c‖ₑ = 0 := by simp [eNorm_eq_nnNorm, ← NNReal.coe_eq_zero, ← hc0]
      simpa [hc0'] using (eNorm_smul_le (r := c) (x := u x))
    have hset : {x | ENNReal.ofReal M < ‖c • u x‖ₑ} = ∅ := by
      ext x
      simp [hzero x]
    change μ {x | ENNReal.ofReal M < ‖c • u x‖ₑ} < ∞
    rw [hset, measure_empty]
    exact ENNReal.zero_lt_top
  · have hMc : 0 < M / ‖c‖ := div_pos hM hcpos
    have hsub : {x | ENNReal.ofReal M < ‖(c • u) x‖ₑ} ⊆
        {x | ENNReal.ofReal (M / ‖c‖) < ‖u x‖ₑ} := by
      intro x hx
      by_contra hnot
      rw [mem_ofPred_eq, not_lt] at hnot
      have hmul : ‖c‖ₑ * ENNReal.ofReal (M / ‖c‖) = ENNReal.ofReal M := by
        rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
          ← ENNReal.ofReal_mul (norm_nonneg c), mul_div_cancel₀ _ hcpos.ne']
      have hle : ‖(c • u) x‖ₑ ≤ ENNReal.ofReal M :=
        (eNorm_smul_le (r := c) (x := u x)).trans
          ((mul_le_mul_right hnot ‖c‖ₑ).trans_eq hmul)
      exact (not_le_of_gt hx) hle
    exact (measure_mono hsub).trans_lt (hu (M / ‖c‖) hMc)

/-- Every `Lᵖ` function for `0 < p < ∞` vanishes at infinity. -/
theorem VanishesAtInfinity.of_memLp [TopologicalSpace E] [ContinuousENorm E] {u : α → E}
    {p : ℝ≥0∞} {μ : Measure α} (hu : MemLp u p μ) (hp₀ : 0 < p) (hp : p < ∞) :
    VanishesAtInfinity u μ := by
  rw [vanishesAtInfinity_iff]
  intro M hM
  let ε : ℝ≥0 := ⟨M, hM.le⟩
  have hε : ε ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact hM.ne'
  have hsub : {x | ENNReal.ofReal M < ‖u x‖ₑ} ⊆ {x | (ε : ℝ≥0∞) ≤ ‖u x‖ₑ} := by
    intro x hx
    have hε_eq : (ε : ℝ≥0∞) = ENNReal.ofReal M := by
      rw [ENNReal.ofReal_eq_coe_nnreal hM.le]
      rfl
    rw [mem_ofPred_eq, hε_eq]
    exact hx.le
  exact (measure_mono hsub).trans_lt (hu.meas_ge_lt_top_eNorm hp₀.ne' hp.ne hε)

/-- Postcomposing a function vanishing at infinity with a Lipschitz map vanishing at `0` preserves
vanishing at infinity. -/
theorem VanishesAtInfinity.comp_lipschitz {F : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F]
    {u : α → E} {μ : Measure α} {g : E → F} {C : ℝ≥0} (hu : VanishesAtInfinity u μ)
    (hg : LipschitzWith C g) (hg0 : g 0 = 0) : VanishesAtInfinity (g ∘ u) μ := by
  rw [vanishesAtInfinity_iff] at hu ⊢
  intro M hM
  rcases eq_or_ne C 0 with rfl | hC
  · have hzero : ∀ x, ‖g (u x)‖ₑ = 0 := fun x ↦ by
      have h := hg (u x) 0
      simpa [hg0, edist_zero_right] using h
    have hset : {x | ENNReal.ofReal M < ‖g (u x)‖ₑ} = ∅ := by
      ext x
      simp [hzero x]
    change μ {x | ENNReal.ofReal M < ‖g (u x)‖ₑ} < ∞
    rw [hset, measure_empty]
    exact ENNReal.zero_lt_top
  · have hCpos : 0 < (C : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC)
    have hMC : 0 < M / (C : ℝ) := div_pos hM hCpos
    have hsub : {x | ENNReal.ofReal M < ‖(g ∘ u) x‖ₑ} ⊆
        {x | ENNReal.ofReal (M / (C : ℝ)) < ‖u x‖ₑ} := by
      intro x hx
      by_contra hnot
      rw [mem_ofPred_eq, not_lt] at hnot
      have hmul : (C : ℝ≥0∞) * ENNReal.ofReal (M / (C : ℝ)) = ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hCpos.le,
          mul_div_cancel₀ _ hCpos.ne']
      have hle : ‖(g ∘ u) x‖ₑ ≤ ENNReal.ofReal M := by
        calc ‖g (u x)‖ₑ = edist (g (u x)) (g 0) := by rw [hg0, edist_zero_right]
          _ ≤ (C : ℝ≥0∞) * edist (u x) 0 := hg (u x) 0
          _ = (C : ℝ≥0∞) * ‖u x‖ₑ := by rw [edist_zero_right]
          _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (M / (C : ℝ)) := mul_le_mul_right hnot _
          _ = ENNReal.ofReal M := hmul
      exact (not_le_of_gt hx) hle
    exact (measure_mono hsub).trans_lt (hu (M / (C : ℝ)) hMC)

/-- Right translation preserves vanishing at infinity with respect to a right-invariant measure. -/
theorem VanishesAtInfinity.comp_add_right {G : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableAdd G] [ENorm E] {μ : Measure G} [μ.IsAddRightInvariant] {u : G → E}
    (hu : VanishesAtInfinity u μ) (y : G) : VanishesAtInfinity (fun x ↦ u (x + y)) μ := by
  rw [vanishesAtInfinity_iff] at hu ⊢
  intro M hM
  have hpre : {x | ENNReal.ofReal M < ‖u (x + y)‖ₑ} =
      (fun x ↦ x + y) ⁻¹' {z | ENNReal.ofReal M < ‖u z‖ₑ} := rfl
  rw [hpre, measure_preimage_add_right μ y]
  exact hu M hM

/-- Nonzero dilations preserve vanishing at infinity with respect to an additive Haar measure on a
finite-dimensional real normed space. -/
theorem VanishesAtInfinity.comp_smul {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F] {μ : Measure E}
    [μ.IsAddHaarMeasure] {u : E → F} (hu : VanishesAtInfinity u μ) {c : ℝ} (hc : c ≠ 0) :
    VanishesAtInfinity (fun x ↦ u (c • x)) μ := by
  rw [vanishesAtInfinity_iff] at hu ⊢
  intro M hM
  have hpre : {x | ENNReal.ofReal M < ‖u (c • x)‖ₑ} =
      (c • ·) ⁻¹' {z | ENNReal.ofReal M < ‖u z‖ₑ} := rfl
  rw [hpre, Measure.addHaar_preimage_smul μ hc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu M hM)

/-- If a measure gives the ambient space infinite mass, the only constant function vanishing at
infinity is `0`. -/
theorem VanishesAtInfinity.const_eq_zero [TopologicalSpace E] [ENormedAddMonoid E]
    {μ : Measure α} (hμ : μ univ = ∞) {c : E} (hc : VanishesAtInfinity (fun _ : α ↦ c) μ) :
    c = 0 := by
  by_contra hc0
  have hcpos : 0 < ‖c‖ₑ := eNorm_pos.mpr hc0
  obtain ⟨M, hM0, hMc⟩ : ∃ M : ℝ, 0 < M ∧ ENNReal.ofReal M < ‖c‖ₑ := by
    rcases eq_or_ne ‖c‖ₑ ⊤ with htop | htop
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · refine ⟨‖c‖ₑ.toReal / 2, half_pos (ENNReal.toReal_pos hcpos.ne' htop), ?_⟩
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_toReal htop, ENNReal.ofReal_ofNat]
      exact ENNReal.half_lt_self hcpos.ne' htop
  have hset : {x : α | ENNReal.ofReal M < ‖c‖ₑ} = univ := eq_univ_of_forall fun _ ↦ hMc
  have hlt := hc M hM0
  rw [hset, hμ] at hlt
  exact hlt.false

/-- The constant function `1` on `ℝ` does not vanish at infinity with respect to Lebesgue
measure. -/
theorem not_vanishesAtInfinity_one_volume : ¬ VanishesAtInfinity (fun _ : ℝ ↦ (1 : ℝ)) volume := by
  intro h
  have h0 : (1 : ℝ) = 0 := h.const_eq_zero Real.volume_univ
  exact one_ne_zero h0

end VanishesAtInfinity

end MeasureTheory

namespace BoundedVariation

open MeasureTheory Metric Module Set TopologicalSpace Filter TauCeti
open scoped ENNReal NNReal Topology

section MemDotBV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {u v : E → ℝ}

/-- Membership in the homogeneous bounded variation space `DotBV`: `u` is locally integrable on
`E`, vanishes at infinity in measure, and has finite total variation on the whole space `E`.
Local integrability prevents Mathlib's integral junk value `0` on non-locally-integrable functions
from producing spurious finite total variation. -/
def MemDotBV (μ : Measure E) (u : E → ℝ) : Prop :=
  LocallyIntegrable u μ ∧ VanishesAtInfinity u μ ∧ totalVariationOn μ ⊤ u < ∞

/-- Characterization of `BoundedVariation.MemDotBV`. -/
theorem memDotBV_iff :
    MemDotBV μ u ↔ LocallyIntegrable u μ ∧ VanishesAtInfinity u μ ∧ totalVariationOn μ ⊤ u < ∞ :=
  Iff.rfl

/-- A function in `MemDotBV` is locally integrable. -/
theorem MemDotBV.locallyIntegrable (hu : MemDotBV μ u) : LocallyIntegrable u μ :=
  hu.1

/-- A function in `MemDotBV` vanishes at infinity in measure. -/
theorem MemDotBV.vanishesAtInfinity (hu : MemDotBV μ u) : VanishesAtInfinity u μ :=
  hu.2.1

/-- A function in `MemDotBV` has finite total variation on the whole space. -/
theorem MemDotBV.totalVariationOn_lt_top (hu : MemDotBV μ u) : totalVariationOn μ ⊤ u < ∞ :=
  hu.2.2

/-- Membership in `MemDotBV` is preserved by equality almost everywhere. -/
theorem MemDotBV.congr_ae (hu : MemDotBV μ u) (h : u =ᵐ[μ] v) : MemDotBV μ v := by
  refine memDotBV_iff.mpr ⟨hu.locallyIntegrable.congr h, hu.vanishesAtInfinity.congr_ae h, ?_⟩
  rw [← totalVariationOn_congr_ae (μ := μ) (Ω := ⊤) (by simpa using h)]
  exact hu.totalVariationOn_lt_top

/-- Membership in `MemDotBV` is invariant under equality almost everywhere. -/
theorem memDotBV_congr_ae (h : u =ᵐ[μ] v) : MemDotBV μ u ↔ MemDotBV μ v :=
  ⟨fun hu ↦ hu.congr_ae h, fun hv ↦ hv.congr_ae h.symm⟩

/-- The zero function belongs to `MemDotBV`. -/
@[simp]
theorem MemDotBV.zero : MemDotBV μ 0 :=
  memDotBV_iff.mpr ⟨locallyIntegrable_zero, VanishesAtInfinity.zero, by simp⟩

/-- Negation preserves `MemDotBV`. -/
theorem MemDotBV.neg (hu : MemDotBV μ u) : MemDotBV μ (-u) :=
  memDotBV_iff.mpr ⟨hu.locallyIntegrable.neg, hu.vanishesAtInfinity.neg,
    by simpa using hu.totalVariationOn_lt_top⟩

/-- Membership in `MemDotBV` is invariant under negation. -/
@[simp]
theorem memDotBV_neg_iff : MemDotBV μ (-u) ↔ MemDotBV μ u :=
  ⟨fun h ↦ by simpa using h.neg, MemDotBV.neg⟩

/-- Sums of functions in `MemDotBV` belong to `MemDotBV`. -/
theorem MemDotBV.add [OpensMeasurableSpace E] (hu : MemDotBV μ u) (hv : MemDotBV μ v) :
    MemDotBV μ (u + v) :=
  memDotBV_iff.mpr ⟨hu.locallyIntegrable.add hv.locallyIntegrable,
    hu.vanishesAtInfinity.add hv.vanishesAtInfinity,
    (totalVariationOn_add_le (hu.locallyIntegrable.locallyIntegrableOn _)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hu.totalVariationOn_lt_top, hv.totalVariationOn_lt_top⟩)⟩

/-- Differences of functions in `MemDotBV` belong to `MemDotBV`. -/
theorem MemDotBV.sub [OpensMeasurableSpace E] (hu : MemDotBV μ u) (hv : MemDotBV μ v) :
    MemDotBV μ (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Scalar multiples of functions in `MemDotBV` belong to `MemDotBV`. -/
theorem MemDotBV.smul (hu : MemDotBV μ u) (c : ℝ) : MemDotBV μ (c • u) := by
  refine memDotBV_iff.mpr ⟨hu.locallyIntegrable.smul c, hu.vanishesAtInfinity.smul c, ?_⟩
  rw [totalVariationOn_smul]
  exact ENNReal.mul_lt_top (by finiteness) hu.totalVariationOn_lt_top

/-- Every globally integrable function of bounded variation belongs to `MemDotBV`. -/
theorem MemDotBV.of_memBV (hu : MemBV μ ⊤ u) : MemDotBV μ u := by
  have hint : Integrable u μ := by
    simpa only [IntegrableOn, Opens.coe_top, Measure.restrict_univ] using hu.integrableOn
  exact memDotBV_iff.mpr ⟨hint.locallyIntegrable,
    VanishesAtInfinity.of_memLp (memLp_one_iff_integrable.mpr hint) zero_lt_one ENNReal.one_lt_top,
    hu.totalVariationOn_lt_top⟩

/-- Postcomposing a function in `MemDotBV` with a Lipschitz scalar map vanishing at `0` preserves
`MemDotBV`. -/
theorem MemDotBV.comp_lipschitz [BorelSpace E] [μ.IsAddHaarMeasure] (hu : MemDotBV μ u)
    {g : ℝ → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g) (hg0 : g 0 = 0) :
    MemDotBV μ (g ∘ u) := by
  have hloc : LocallyIntegrable (g ∘ u) μ :=
    locallyIntegrableOn_univ.mp ((hu.locallyIntegrable.locallyIntegrableOn _).comp_lipschitz hg)
  have htv : totalVariationOn μ ⊤ (g ∘ u) < ∞ :=
    (totalVariationOn_comp_lipschitz_le (hu.locallyIntegrable.locallyIntegrableOn _) hg).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.totalVariationOn_lt_top)
  exact memDotBV_iff.mpr ⟨hloc, hu.vanishesAtInfinity.comp_lipschitz hg hg0, htv⟩

/-- Right translation preserves `MemDotBV` with respect to a right-invariant measure. -/
theorem MemDotBV.comp_add_right [BorelSpace E] [μ.IsAddRightInvariant] (hu : MemDotBV μ u)
    (h : E) : MemDotBV μ (fun x ↦ u (x + h)) := by
  have hloc : LocallyIntegrable (fun x ↦ u (x + h)) μ :=
    locallyIntegrableOn_univ.mp
      ((hu.locallyIntegrable.locallyIntegrableOn _).comp_add_right_of_mapsTo (mapsTo_univ _ _))
  have htv : totalVariationOn μ ⊤ (fun x ↦ u (x + h)) < ∞ := by
    have htop : Opens.comap (ContinuousMap.addRight h) (⊤ : Opens E) = ⊤ := by ext; simp
    have hcomap := totalVariationOn_comap_add_right (μ := μ) (Ω := ⊤) (h := h) (u := u)
    rw [htop] at hcomap
    exact hcomap.symm ▸ hu.totalVariationOn_lt_top
  exact memDotBV_iff.mpr ⟨hloc, hu.vanishesAtInfinity.comp_add_right h, htv⟩

/-- Total variation on the whole space under a nonzero dilation `c ≠ 0` (positive or negative). -/
theorem totalVariationOn_comp_smul_top [BorelSpace E] [μ.IsAddHaarMeasure] {c : ℝ} (hc : c ≠ 0) :
    totalVariationOn μ ⊤ (fun x ↦ u (c • x)) =
      ENNReal.ofReal (|c| / |c| ^ Module.finrank ℝ E) * totalVariationOn μ ⊤ u := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hneg : MeasurePreserving (LinearIsometryEquiv.neg ℝ : E → E) μ μ := by
      refine ⟨measurable_neg, ?_⟩
      have hmap := Measure.map_addHaar_smul μ (r := (-1 : ℝ)) (by norm_num)
      simpa [neg_one_smul] using hmap
    have hcomp : (fun x ↦ u (c • x)) = (fun y ↦ u ((-c) • y)) ∘ (LinearIsometryEquiv.neg ℝ) := by
      ext x
      simp [smul_neg, neg_smul]
    have htop1 : Opens.comap (ContinuousMap.ofClass (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E))
        (⊤ : Opens E) = ⊤ := by ext; simp
    have htop2 : Opens.comap ⟨((-c) • ·), by fun_prop⟩ (⊤ : Opens E) = ⊤ := by ext; simp
    have h1 := (LinearIsometryEquiv.neg ℝ).totalVariationOn_comap (μ := μ) (ν := μ)
      (Ω := ⊤) (u := fun y ↦ u ((-c) • y)) hneg measurable_neg
    have h2 := totalVariationOn_comap_smul (μ := μ) (Ω := ⊤) (u := u) (r := -c)
    rw [htop1] at h1
    rw [htop2] at h2
    rw [hcomp, h1, h2, abs_neg]
  · have htop : Opens.comap ⟨(c • ·), by fun_prop⟩ (⊤ : Opens E) = ⊤ := by ext; simp
    have h := totalVariationOn_comap_smul (μ := μ) (Ω := ⊤) (u := u) (r := c)
    rwa [htop] at h

/-- Nonzero dilations preserve `MemDotBV` with respect to an additive Haar measure. -/
theorem MemDotBV.comp_smul [BorelSpace E] [μ.IsAddHaarMeasure] (hu : MemDotBV μ u) {c : ℝ}
    (hc : c ≠ 0) : MemDotBV μ (fun x ↦ u (c • x)) := by
  have hloc : LocallyIntegrable (fun x ↦ u (c • x)) μ :=
    locallyIntegrableOn_univ.mp
      ((hu.locallyIntegrable.locallyIntegrableOn _).comp_smul_of_mapsTo hc (mapsTo_univ _ _))
  have htv : totalVariationOn μ ⊤ (fun x ↦ u (c • x)) < ∞ := by
    rw [totalVariationOn_comp_smul_top hc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.totalVariationOn_lt_top
  exact memDotBV_iff.mpr ⟨hloc, hu.vanishesAtInfinity.comp_smul hc, htv⟩

end MemDotBV

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}

/-- The submodule of `E →ₘ[μ] ℝ` consisting of classes belonging to `BoundedVariation.MemDotBV`. -/
def dotBVSubmodule (μ : Measure E) : Submodule ℝ (E →ₘ[μ] ℝ) where
  carrier := {u | MemDotBV μ u}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact MemDotBV.zero.congr_ae AEEqFun.coeFn_zero.symm
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    exact (hu.add hv).congr_ae (AEEqFun.coeFn_add u v).symm
  smul_mem' := by
    intro c u hu
    simp only [Set.mem_ofPred_eq] at hu ⊢
    exact (hu.smul c).congr_ae (AEEqFun.coeFn_smul c u).symm

/-- Membership in `BoundedVariation.dotBVSubmodule` is equivalent to `BoundedVariation.MemDotBV`. -/
@[simp]
theorem mem_dotBVSubmodule_iff (u : E →ₘ[μ] ℝ) :
    u ∈ dotBVSubmodule μ ↔ MemDotBV μ u :=
  Iff.rfl

/-- Almost-everywhere classes of locally integrable functions vanishing at infinity with finite
total variation on `E`. Equipped with the total variation norm `|Du|(E)`, this forms the
homogeneous bounded variation space `DotBV`. -/
structure DotBV (μ : Measure E) where
  /-- The underlying `AEEqFun` submodule element. -/
  toSubmodule : dotBVSubmodule μ

namespace DotBV

/-- The underlying almost-everywhere equivalence class in `E →ₘ[μ] ℝ` of a `DotBV` element. -/
def toAEEqFun (u : DotBV μ) : E →ₘ[μ] ℝ := u.toSubmodule.val

/-- Coercion from a `DotBV` class to an almost-everywhere representative `E → ℝ`. -/
instance : CoeFun (DotBV μ) (fun _ ↦ E → ℝ) := ⟨fun u ↦ u.toAEEqFun⟩

/-- Elements of `DotBV` are determined by their underlying `AEEqFun` classes. -/
theorem toAEEqFun_injective : Function.Injective (toAEEqFun : DotBV μ → E →ₘ[μ] ℝ) := by
  rintro ⟨u⟩ ⟨v⟩ h
  congr 1
  exact Subtype.ext h

/-- Equality of `DotBV` classes is equality almost everywhere. -/
@[ext]
theorem ext {u v : DotBV μ} (h : (u : E → ℝ) =ᵐ[μ] v) : u = v :=
  toAEEqFun_injective (AEEqFun.ext h)

/-- Every representative of a `DotBV` class is locally integrable. -/
theorem locallyIntegrable (u : DotBV μ) : LocallyIntegrable (u : E → ℝ) μ :=
  u.toSubmodule.property.locallyIntegrable

/-- Every representative of a `DotBV` class vanishes at infinity in measure. -/
theorem vanishesAtInfinity (u : DotBV μ) : VanishesAtInfinity (u : E → ℝ) μ :=
  u.toSubmodule.property.vanishesAtInfinity

/-- Every `DotBV` class has finite total variation on `E`. -/
theorem totalVariationOn_lt_top (u : DotBV μ) : totalVariationOn μ ⊤ u < ∞ :=
  u.toSubmodule.property.totalVariationOn_lt_top

/-- The selected representative of a `DotBV` class belongs to `BoundedVariation.MemDotBV`. -/
theorem memDotBV (u : DotBV μ) : MemDotBV μ u :=
  u.toSubmodule.property

/-- Construct a `DotBV` class from a function satisfying `BoundedVariation.MemDotBV`. -/
def ofFunction (u : E → ℝ) (hu : MemDotBV μ u) : DotBV μ :=
  DotBV.mk ⟨AEEqFun.mk u hu.locallyIntegrable.aestronglyMeasurable,
    (mem_dotBVSubmodule_iff _).mpr (hu.congr_ae (AEEqFun.coeFn_mk _ _).symm)⟩

/-- The underlying `AEEqFun` class of `DotBV.ofFunction`. -/
theorem toAEEqFun_ofFunction (u : E → ℝ) (hu : MemDotBV μ u) :
    (ofFunction u hu).toAEEqFun = AEEqFun.mk u hu.locallyIntegrable.aestronglyMeasurable :=
  (rfl)

/-- Constructing a `DotBV` class from a function preserves the function almost everywhere. -/
theorem coeFn_ofFunction (u : E → ℝ) (hu : MemDotBV μ u) :
    (ofFunction u hu : E → ℝ) =ᵐ[μ] u :=
  AEEqFun.coeFn_mk _ _

/-- Constructing a `DotBV` class preserves total variation. -/
@[simp]
theorem totalVariationOn_ofFunction (u : E → ℝ) (hu : MemDotBV μ u) :
    totalVariationOn μ ⊤ (ofFunction u hu) = totalVariationOn μ ⊤ u :=
  totalVariationOn_congr_ae (by simpa using coeFn_ofFunction u hu)

/-- Reconstructing a `DotBV` class from its representative returns the original class. -/
@[simp]
theorem ofFunction_coeFn (u : DotBV μ) : ofFunction u u.memDotBV = u :=
  ext (coeFn_ofFunction u u.memDotBV)

/-- The zero element of `DotBV μ`. -/
instance : Zero (DotBV μ) := ⟨DotBV.mk 0⟩

/-- Pointwise addition of `DotBV μ` classes. -/
instance : Add (DotBV μ) := ⟨fun u v ↦ DotBV.mk (u.toSubmodule + v.toSubmodule)⟩

/-- Pointwise negation of `DotBV μ` classes. -/
instance : Neg (DotBV μ) := ⟨fun u ↦ DotBV.mk (-u.toSubmodule)⟩

/-- Pointwise subtraction of `DotBV μ` classes. -/
instance : Sub (DotBV μ) := ⟨fun u v ↦ DotBV.mk (u.toSubmodule - v.toSubmodule)⟩

/-- Real scalar multiplication on `DotBV μ`. -/
instance : SMul ℝ (DotBV μ) := ⟨fun c u ↦ DotBV.mk (c • u.toSubmodule)⟩

/-- Natural-number scalar multiplication on `DotBV μ`. -/
instance : SMul ℕ (DotBV μ) := ⟨fun c u ↦ DotBV.mk (c • u.toSubmodule)⟩

/-- Integer scalar multiplication on `DotBV μ`. -/
instance : SMul ℤ (DotBV μ) := ⟨fun c u ↦ DotBV.mk (c • u.toSubmodule)⟩

@[simp] theorem toAEEqFun_zero : (0 : DotBV μ).toAEEqFun = 0 := (rfl)

@[simp] theorem toAEEqFun_add (u v : DotBV μ) : (u + v).toAEEqFun = u.toAEEqFun + v.toAEEqFun :=
  (rfl)

@[simp] theorem toAEEqFun_neg (u : DotBV μ) : (-u).toAEEqFun = -u.toAEEqFun := (rfl)

@[simp] theorem toAEEqFun_sub (u v : DotBV μ) : (u - v).toAEEqFun = u.toAEEqFun - v.toAEEqFun :=
  (rfl)

@[simp] theorem toAEEqFun_smul (c : ℝ) (u : DotBV μ) : (c • u).toAEEqFun = c • u.toAEEqFun := (rfl)

@[simp] theorem toAEEqFun_nsmul (c : ℕ) (u : DotBV μ) : (c • u).toAEEqFun = c • u.toAEEqFun := (rfl)

@[simp] theorem toAEEqFun_zsmul (c : ℤ) (u : DotBV μ) : (c • u).toAEEqFun = c • u.toAEEqFun := (rfl)

/-- Additive commutative group structure on `DotBV μ`, inherited from `E →ₘ[μ] ℝ`. -/
instance : AddCommGroup (DotBV μ) :=
  Function.Injective.addCommGroup toAEEqFun toAEEqFun_injective toAEEqFun_zero toAEEqFun_add
    toAEEqFun_neg toAEEqFun_sub (fun u n ↦ toAEEqFun_nsmul n u) (fun u n ↦ toAEEqFun_zsmul n u)

/-- Real vector space structure on `DotBV μ`, inherited from `E →ₘ[μ] ℝ`. -/
instance : Module ℝ (DotBV μ) :=
  Function.Injective.module ℝ
    ({ toFun := toAEEqFun, map_zero' := toAEEqFun_zero, map_add' := toAEEqFun_add } :
      DotBV μ →+ (E →ₘ[μ] ℝ)) toAEEqFun_injective toAEEqFun_smul

/-- The zero `DotBV` class is represented by `0` almost everywhere. -/
theorem coeFn_zero : (0 : DotBV μ) =ᵐ[μ] (0 : E → ℝ) :=
  AEEqFun.coeFn_zero

/-- Negation of a `DotBV` class negates its representative almost everywhere. -/
theorem coeFn_neg (u : DotBV μ) : (-u : DotBV μ) =ᵐ[μ] -(u : E → ℝ) :=
  AEEqFun.coeFn_neg u.toAEEqFun

/-- Subtraction of `DotBV` classes subtracts their representatives almost everywhere. -/
theorem coeFn_sub (u v : DotBV μ) : (u - v : DotBV μ) =ᵐ[μ] (u : E → ℝ) - v :=
  AEEqFun.coeFn_sub u.toAEEqFun v.toAEEqFun

/-- Addition of `DotBV` classes adds their representatives almost everywhere. -/
theorem coeFn_add (u v : DotBV μ) : (u + v : DotBV μ) =ᵐ[μ] (u : E → ℝ) + v :=
  AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun

/-- Scalar multiplication of a `DotBV` class scales its representative almost everywhere. -/
theorem coeFn_smul (c : ℝ) (u : DotBV μ) : (c • u : DotBV μ) =ᵐ[μ] c • (u : E → ℝ) :=
  AEEqFun.coeFn_smul c u.toAEEqFun

/-- The homogeneous BV norm on `DotBV μ` is the real-valued total variation `|Du|(E)`. -/
instance instNorm : Norm (DotBV μ) where
  norm u := (totalVariationOn μ ⊤ u).toReal

/-- Characteristic formula for the `DotBV` norm. -/
theorem norm_def (u : DotBV μ) : ‖u‖ = (totalVariationOn μ ⊤ u).toReal := (rfl)

/-- Converting the `DotBV` norm back to `ℝ≥0∞` recovers `totalVariationOn μ ⊤ u`. -/
@[simp]
theorem ofReal_norm (u : DotBV μ) : ENNReal.ofReal ‖u‖ = totalVariationOn μ ⊤ u :=
  ENNReal.ofReal_toReal u.totalVariationOn_lt_top.ne

end DotBV

end Space

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Rigidity of vanishing total variation.** A locally integrable function on `E` with vanishing
total variation on the whole space is almost everywhere equal to a constant. -/
theorem exists_ae_eq_const_of_totalVariationOn_eq_zero {u : E → ℝ} (hu : LocallyIntegrable u μ)
    (htv : totalVariationOn μ ⊤ u = 0) : ∃ c : ℝ, u =ᵐ[μ] fun _ ↦ c := by
  have hball (n : ℕ) : ∃ c : ℝ, ∀ᵐ x ∂μ.restrict (ball (0 : E) (n + 1)), u x = c := by
    let B : Opens E := ⟨ball 0 (n + 1), isOpen_ball⟩
    have htvB : totalVariationOn μ B u = 0 :=
      le_antisymm ((totalVariationOn_mono (le_top : B ≤ ⊤)).trans_eq htv) zero_le
    have hP := setLIntegral_enorm_sub_setAverage_le_mul_totalVariationOn_of_eq_ball (μ := μ)
      (Ω := B) (c := (0 : E)) (R := (n + 1 : ℝ)) rfl (hu.locallyIntegrableOn _)
    rw [htvB, mul_zero] at hP
    have hint0 : ∫⁻ x in ball (0 : E) (n + 1), ‖u x - ⨍ y in ball (0 : E) (n + 1), u y ∂μ‖ₑ ∂μ =
        0 :=
      le_antisymm hP zero_le
    have hm : AEMeasurable (fun x ↦ ‖u x - ⨍ y in ball (0 : E) (n + 1), u y ∂μ‖ₑ)
        (μ.restrict (ball 0 (n + 1))) :=
      (hu.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).aemeasurable.eNorm
    have hae := (lintegral_eq_zero_iff' hm).mp hint0
    refine ⟨⨍ y in ball (0 : E) (n + 1), u y ∂μ, ?_⟩
    filter_upwards [hae] with x hx
    exact sub_eq_zero.mp (eNorm_eq_zero.mp hx)
  choose c hc using hball
  have hne : (μ.restrict (ball (0 : E) 1)) ≠ 0 := by
    intro hzero
    have hm : μ (ball (0 : E) 1) = 0 := by
      simpa using congrArg (fun ν : Measure E ↦ ν univ) hzero
    exact (measure_ball_pos μ 0 zero_lt_one).ne' hm
  have hbot : (ae (μ.restrict (ball (0 : E) 1))).NeBot := ae_neBot.mpr hne
  have hc_eq (n : ℕ) : c n = c 0 := by
    have hsub : ball (0 : E) 1 ⊆ ball (0 : E) (n + 1) :=
      ball_subset_ball (by norm_cast; omega)
    have hcn := (hc n).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hc0 : ∀ᵐ x ∂μ.restrict (ball (0 : E) 1), u x = c 0 := by simpa using hc 0
    have heq : ∀ᵐ x ∂μ.restrict (ball (0 : E) 1), c n = c 0 := by
      filter_upwards [hcn, hc0] with x hx1 hx0
      exact hx1.symm.trans hx0
    exact heq.exists.choose_spec
  have hall : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ ball (0 : E) (n + 1) → u x = c 0 := fun n ↦ by
    rw [← ae_restrict_iff' measurableSet_ball]
    simpa only [hc_eq n] using hc n
  refine ⟨c 0, ?_⟩
  filter_upwards [ae_all_iff.mpr hall] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by simpa [mem_ball_zero_iff] using hn.trans (lt_add_one (n : ℝ)))

/-- **Rigidity of `MemDotBV` with vanishing total variation.** On a nontrivial space, a function in
`MemDotBV` whose total variation vanishes must vanish almost everywhere. -/
theorem MemDotBV.ae_eq_zero_of_totalVariationOn_eq_zero [Nontrivial E] {u : E → ℝ}
    (hu : MemDotBV μ u) (htv : totalVariationOn μ ⊤ u = 0) : u =ᵐ[μ] 0 := by
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_totalVariationOn_eq_zero hu.locallyIntegrable htv
  have hvan : VanishesAtInfinity (fun _ : E ↦ c) μ := hu.vanishesAtInfinity.congr_ae hc
  have hμ : μ (univ : Set E) = ∞ := measure_univ_of_isAddLeftInvariant μ
  have hc0 : c = 0 := hvan.const_eq_zero hμ
  exact hc.mono fun x hx ↦ by simp [hx, hc0]

namespace DotBV

omit [μ.IsAddHaarMeasure] in
private theorem norm_smul_eq (c : ℝ) (u : DotBV μ) : ‖c • u‖ = ‖c‖ * ‖u‖ := by
  rw [norm_def, norm_def, totalVariationOn_congr_ae (by simpa using coeFn_smul c u),
    totalVariationOn_smul, ENNReal.toReal_mul, toReal_eNorm]

variable [Nontrivial E]

/-- On a nontrivial space, the `DotBV` norm vanishes if and only if the class is zero. -/
theorem norm_eq_zero_iff (u : DotBV μ) : ‖u‖ = 0 ↔ u = 0 := by
  constructor
  · intro h
    have htv : totalVariationOn μ ⊤ u = 0 := by
      rw [← ofReal_norm u, h, ENNReal.ofReal_zero]
    have hae : (u : E → ℝ) =ᵐ[μ] 0 :=
      u.memDotBV.ae_eq_zero_of_totalVariationOn_eq_zero htv
    exact ext (hae.trans coeFn_zero.symm)
  · rintro rfl
    rw [norm_def, totalVariationOn_congr_ae (by simpa using (coeFn_zero (μ := μ))),
      totalVariationOn_zero, ENNReal.toReal_zero]

/-- The total variation norm makes `DotBV μ` a normed additive commutative group when `E` is
nontrivial. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DotBV μ) :=
  let core : NormedSpace.Core ℝ (DotBV μ) := {
    norm_nonneg u := ENNReal.toReal_nonneg
    norm_smul c u := by exact norm_smul_eq c u
    norm_triangle u v := by
      rw [norm_def, norm_def, norm_def,
        totalVariationOn_congr_ae (by simpa using coeFn_add u v)]
      have ht := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨u.totalVariationOn_lt_top.ne, v.totalVariationOn_lt_top.ne⟩)
        (totalVariationOn_add_le (u.locallyIntegrable.locallyIntegrableOn _))
      rwa [ENNReal.toReal_add u.totalVariationOn_lt_top.ne v.totalVariationOn_lt_top.ne] at ht
    norm_eq_zero_iff u := by exact norm_eq_zero_iff u }
  NormedAddCommGroup.ofCore core

/-- `DotBV μ` is a normed real vector space under the total variation norm when `E` is
nontrivial. -/
instance instNormedSpace : NormedSpace ℝ (DotBV μ) where
  norm_smul_le c u := by exact (norm_smul_eq c u).le

end DotBV

end NormedSpace

section ScaleShift

section FunctionAction

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The homogeneous BV scaling-translation action on functions `u : E → ℝ`:
`dotBVScaleShiftFun d j y u x = 2 ^ ((d - 1) * j) * u (2 ^ j • (x - y))`. -/
def dotBVScaleShiftFun (d : ℕ) (j : ℤ) (y : E) (u : E → ℝ) (x : E) : ℝ :=
  (2 : ℝ) ^ (((d : ℤ) - 1) * j) * u ((2 : ℝ) ^ j • (x - y))

/-- Definitional formula for `BoundedVariation.dotBVScaleShiftFun`. -/
theorem dotBVScaleShiftFun_def (d : ℕ) (j : ℤ) (y : E) (u : E → ℝ) :
    dotBVScaleShiftFun d j y u =
      fun x ↦ (2 : ℝ) ^ (((d : ℤ) - 1) * j) * u ((2 : ℝ) ^ j • (x - y)) :=
  (rfl)

/-- Pointwise evaluation of `BoundedVariation.dotBVScaleShiftFun`. -/
@[simp, grind =]
theorem dotBVScaleShiftFun_apply (d : ℕ) (j : ℤ) (y : E) (u : E → ℝ) (x : E) :
    dotBVScaleShiftFun d j y u x =
      (2 : ℝ) ^ (((d : ℤ) - 1) * j) * u ((2 : ℝ) ^ j • (x - y)) :=
  (rfl)

/-- The identity parameter `(0, 0)` acts trivially via `dotBVScaleShiftFun`. -/
theorem dotBVScaleShiftFun_zero_zero (d : ℕ) (u : E → ℝ) :
    dotBVScaleShiftFun d 0 (0 : E) u = u := by
  ext x
  simp

/-- Composition law for the scaling-translation action `dotBVScaleShiftFun`. -/
theorem dotBVScaleShiftFun_comp (d : ℕ) (j₁ j₂ : ℤ) (y₁ y₂ : E) (u : E → ℝ) :
    dotBVScaleShiftFun d j₁ y₁ (dotBVScaleShiftFun d j₂ y₂ u) =
      dotBVScaleShiftFun d (j₁ + j₂) (y₁ + (2 : ℝ) ^ (-j₁) • y₂) u := by
  ext x
  simp only [dotBVScaleShiftFun_apply]
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hpow : (2 : ℝ) ^ (((d : ℤ) - 1) * j₁) * (2 : ℝ) ^ (((d : ℤ) - 1) * j₂) =
      (2 : ℝ) ^ (((d : ℤ) - 1) * (j₁ + j₂)) := by
    rw [← zpow_add₀ h2, mul_add]
  have harg : (2 : ℝ) ^ j₂ • ((2 : ℝ) ^ j₁ • (x - y₁) - y₂) =
      (2 : ℝ) ^ (j₁ + j₂) • (x - (y₁ + (2 : ℝ) ^ (-j₁) • y₂)) := by
    rw [smul_sub, smul_smul, ← zpow_add₀ h2, add_comm j₂ j₁, smul_sub, smul_sub, sub_sub]
    congr 1
    rw [smul_add, smul_smul, ← zpow_add₀ h2]
    have hexp : j₁ + j₂ + -j₁ = j₂ := by abel
    rw [hexp]
  rw [← mul_assoc, hpow, harg]

/-- Left inverse law for `dotBVScaleShiftFun`. -/
theorem dotBVScaleShiftFun_inv (d : ℕ) (j : ℤ) (y : E) (u : E → ℝ) :
    dotBVScaleShiftFun d (-j) (-((2 : ℝ) ^ j • y)) (dotBVScaleShiftFun d j y u) = u := by
  rw [dotBVScaleShiftFun_comp]
  have hj : -j + j = 0 := by abel
  have hy : -((2 : ℝ) ^ j • y) + (2 : ℝ) ^ (-(-j)) • y = 0 := by simp
  rw [hj, hy, dotBVScaleShiftFun_zero_zero]

/-- Right inverse law for `dotBVScaleShiftFun`. -/
theorem dotBVScaleShiftFun_inv_right (d : ℕ) (j : ℤ) (y : E) (u : E → ℝ) :
    dotBVScaleShiftFun d j y (dotBVScaleShiftFun d (-j) (-((2 : ℝ) ^ j • y)) u) = u := by
  rw [dotBVScaleShiftFun_comp]
  have hj : j + -j = 0 := by abel
  have hy : y + (2 : ℝ) ^ (-j) • (-((2 : ℝ) ^ j • y)) = 0 := by
    rw [smul_neg, smul_smul, ← zpow_add₀ two_ne_zero]
    simp
  rw [hj, hy, dotBVScaleShiftFun_zero_zero]

end FunctionAction

section VariationAndMembership

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- `dotBVScaleShiftFun` preserves equality almost everywhere with respect to an additive Haar
measure. -/
theorem dotBVScaleShiftFun_congr_ae {u v : E → ℝ} (j : ℤ) (y : E) (h : u =ᵐ[μ] v) :
    dotBVScaleShiftFun (Module.finrank ℝ E) j y u =ᵐ[μ]
      dotBVScaleShiftFun (Module.finrank ℝ E) j y v := by
  let T : E → E := fun x ↦ (2 : ℝ) ^ j • (x - y)
  have hT : MeasurePreserving (fun x : E ↦ x - y) μ μ := measurePreserving_sub_right μ y
  have hS : QuasiMeasurePreserving (fun z : E ↦ (2 : ℝ) ^ j • z) μ μ :=
    Measure.quasiMeasurePreserving_smul μ (zpow_ne_zero j two_ne_zero)
  have hq : QuasiMeasurePreserving T μ μ := hS.comp hT.quasiMeasurePreserving
  filter_upwards [hq.ae_eq_comp h] with x hx
  simp only [dotBVScaleShiftFun_apply]
  exact congrArg ((2 : ℝ) ^ (((Module.finrank ℝ E : ℤ) - 1) * j) * ·) hx

/-- **Scale-translation invariance of total variation.** For `d = Module.finrank ℝ E`, the
homogeneous scaling-translation action `dotBVScaleShiftFun d j y` preserves the whole-space total
variation `totalVariationOn μ ⊤ u`. -/
theorem totalVariationOn_dotBVScaleShiftFun (j : ℤ) (y : E) (u : E → ℝ) :
    totalVariationOn μ ⊤ (dotBVScaleShiftFun (Module.finrank ℝ E) j y u) =
      totalVariationOn μ ⊤ u := by
  set d := Module.finrank ℝ E
  set c : ℝ := (2 : ℝ) ^ (((d : ℤ) - 1) * j)
  set r : ℝ := (2 : ℝ) ^ j
  have hc_pos : 0 < c := by positivity
  have hr_pos : 0 < r := by positivity
  have hdecomp : dotBVScaleShiftFun d j y u =
      c • (fun x ↦ (fun z ↦ u (r • z)) (x + (-y))) := by
    ext x
    simp [dotBVScaleShiftFun_apply, c, r, sub_eq_add_neg]
  rw [hdecomp, totalVariationOn_smul]
  have htop1 : Opens.comap (ContinuousMap.addRight (-y)) (⊤ : Opens E) = ⊤ := by ext; simp
  have htop2 : Opens.comap ⟨(r • ·), by fun_prop⟩ (⊤ : Opens E) = ⊤ := by ext; simp
  have htrans := totalVariationOn_comap_add_right (μ := μ) (Ω := ⊤) (h := -y)
    (u := fun z ↦ u (r • z))
  have hdil := totalVariationOn_comap_smul (μ := μ) (Ω := ⊤) (u := u) (r := r)
  rw [htop1] at htrans
  rw [htop2] at hdil
  rw [htrans, hdil, abs_of_pos hr_pos, Real.eNorm_eq_ofReal_abs, abs_of_pos hc_pos, ← mul_assoc,
    ← ENNReal.ofReal_mul hc_pos.le]
  have hfactor : c * (r / r ^ d) = 1 := by
    have hrd : r ^ d = (2 : ℝ) ^ (j * (d : ℤ)) := by
      simp [r, ← zpow_natCast, ← zpow_mul]
    rw [hrd, div_eq_mul_inv, ← zpow_neg]
    calc c * (r * (2 : ℝ) ^ (-(j * (d : ℤ))))
        = (2 : ℝ) ^ (((d : ℤ) - 1) * j + j + -(j * (d : ℤ))) := by
          simp only [c, r, ← mul_assoc]
          rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
      _ = (2 : ℝ) ^ (0 : ℤ) := by
          congr 1
          ring
      _ = 1 := zpow_zero 2
  rw [hfactor, ENNReal.ofReal_one, one_mul]

/-- The homogeneous scaling-translation action preserves `BoundedVariation.MemDotBV`. -/
theorem MemDotBV.scaleShift {u : E → ℝ} (hu : MemDotBV μ u) (j : ℤ) (y : E) :
    MemDotBV μ (dotBVScaleShiftFun (Module.finrank ℝ E) j y u) := by
  have h1 : MemDotBV μ (fun x ↦ u ((2 : ℝ) ^ j • (x - y))) := by
    simpa only [sub_eq_add_neg] using
      (hu.comp_smul (zpow_ne_zero j two_ne_zero)).comp_add_right (-y)
  exact (h1.smul ((2 : ℝ) ^ (((Module.finrank ℝ E : ℤ) - 1) * j))).congr_ae
    (.of_forall fun _ ↦ rfl)

end VariationAndMembership

namespace DotBV

section ScaleShiftHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private def scaleShiftFun (j : ℤ) (y : E) (u : DotBV μ) : DotBV μ :=
  ofFunction (dotBVScaleShiftFun (Module.finrank ℝ E) j y u) (u.memDotBV.scaleShift j y)

private theorem coeFn_scaleShiftFun (j : ℤ) (y : E) (u : DotBV μ) :
    (scaleShiftFun (μ := μ) j y u : E → ℝ) =ᵐ[μ]
      dotBVScaleShiftFun (Module.finrank ℝ E) j y u :=
  coeFn_ofFunction _ _

end ScaleShiftHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [Nontrivial E]

/-- The scaling-translation group action `g[j, y] u(x) = 2 ^ ((d - 1) * j) * u (2 ^ j • (x - y))`
bundled as a linear isometric equivalence `DotBV μ ≃ₗᵢ[ℝ] DotBV μ`. -/
def scaleShift (j : ℤ) (y : E) : DotBV μ ≃ₗᵢ[ℝ] DotBV μ where
  toFun := scaleShiftFun j y
  invFun := scaleShiftFun (-j) (-((2 : ℝ) ^ j • y))
  left_inv u := by
    refine ext ?_
    refine (coeFn_scaleShiftFun (-j) (-((2 : ℝ) ^ j • y)) (scaleShiftFun j y u)).trans ?_
    refine (dotBVScaleShiftFun_congr_ae (-j) (-((2 : ℝ) ^ j • y))
      (coeFn_scaleShiftFun j y u)).trans ?_
    rw [dotBVScaleShiftFun_inv]
  right_inv u := by
    refine ext ?_
    refine (coeFn_scaleShiftFun j y (scaleShiftFun (-j) (-((2 : ℝ) ^ j • y)) u)).trans ?_
    refine (dotBVScaleShiftFun_congr_ae j y
      (coeFn_scaleShiftFun (-j) (-((2 : ℝ) ^ j • y)) u)).trans ?_
    rw [dotBVScaleShiftFun_inv_right]
  map_add' u v := by
    refine ext ?_
    refine (coeFn_scaleShiftFun j y (u + v)).trans ?_
    refine (dotBVScaleShiftFun_congr_ae j y (coeFn_add u v)).trans ?_
    have hsum : dotBVScaleShiftFun (Module.finrank ℝ E) j y ((u : E → ℝ) + v) =
        dotBVScaleShiftFun (Module.finrank ℝ E) j y u +
          dotBVScaleShiftFun (Module.finrank ℝ E) j y v := by
      ext x
      simp [dotBVScaleShiftFun_apply, mul_add]
    rw [hsum]
    refine ((coeFn_scaleShiftFun j y u).add (coeFn_scaleShiftFun j y v)).symm.trans ?_
    exact (coeFn_add (scaleShiftFun j y u) (scaleShiftFun j y v)).symm
  map_smul' c u := by
    refine ext ?_
    refine (coeFn_scaleShiftFun j y (c • u)).trans ?_
    refine (dotBVScaleShiftFun_congr_ae j y (coeFn_smul c u)).trans ?_
    have hsmul : dotBVScaleShiftFun (Module.finrank ℝ E) j y (c • (u : E → ℝ)) =
        c • dotBVScaleShiftFun (Module.finrank ℝ E) j y u := by
      ext x
      simp [dotBVScaleShiftFun_apply, mul_left_comm]
    rw [hsmul]
    refine ((coeFn_scaleShiftFun j y u).const_smul c).symm.trans ?_
    exact (coeFn_smul c (scaleShiftFun j y u)).symm
  norm_map' u := by
    rw [norm_def, norm_def,
      totalVariationOn_congr_ae (by simpa using coeFn_scaleShiftFun (μ := μ) j y u),
      totalVariationOn_dotBVScaleShiftFun]

/-- Almost-everywhere representative of `DotBV.scaleShift`. -/
@[simp]
theorem scaleShift_apply_ae (j : ℤ) (y : E) (u : DotBV μ) :
    (scaleShift (μ := μ) j y u : E → ℝ) =ᵐ[μ]
      dotBVScaleShiftFun (Module.finrank ℝ E) j y u :=
  coeFn_scaleShiftFun j y u

/-- Evaluating `DotBV.scaleShift` on `DotBV.ofFunction` acts by `dotBVScaleShiftFun`. -/
@[simp, grind =]
theorem scaleShift_ofFunction (j : ℤ) (y : E) (u : E → ℝ) (hu : MemDotBV μ u) :
    scaleShift (μ := μ) j y (ofFunction u hu) =
      ofFunction (dotBVScaleShiftFun (Module.finrank ℝ E) j y u) (hu.scaleShift j y) := by
  refine ext ?_
  refine (scaleShift_apply_ae j y (ofFunction u hu)).trans ?_
  refine (dotBVScaleShiftFun_congr_ae j y (coeFn_ofFunction u hu)).trans ?_
  exact (coeFn_ofFunction _ _).symm

/-- `DotBV.scaleShift 0 0` is the identity linear isometry on `DotBV μ`. -/
theorem scaleShift_zero_zero :
    scaleShift (μ := μ) 0 (0 : E) = LinearIsometryEquiv.refl ℝ (DotBV μ) := by
  ext1 u
  refine ext ?_
  refine (scaleShift_apply_ae 0 0 u).trans ?_
  rw [dotBVScaleShiftFun_zero_zero]
  exact Filter.EventuallyEq.rfl

/-- Composition of `DotBV.scaleShift` actions. -/
theorem scaleShift_comp (j₁ j₂ : ℤ) (y₁ y₂ : E) (u : DotBV μ) :
    scaleShift (μ := μ) j₁ y₁ (scaleShift j₂ y₂ u) =
      scaleShift (j₁ + j₂) (y₁ + (2 : ℝ) ^ (-j₁) • y₂) u := by
  refine ext ?_
  refine (scaleShift_apply_ae j₁ y₁ (scaleShift j₂ y₂ u)).trans ?_
  refine (dotBVScaleShiftFun_congr_ae j₁ y₁ (scaleShift_apply_ae j₂ y₂ u)).trans ?_
  rw [dotBVScaleShiftFun_comp]
  exact (scaleShift_apply_ae _ _ u).symm

/-- Bundled `LinearIsometryEquiv.trans` composition of `DotBV.scaleShift` actions. -/
theorem scaleShift_trans (j₁ j₂ : ℤ) (y₁ y₂ : E) :
    (scaleShift (μ := μ) j₂ y₂).trans (scaleShift j₁ y₁) =
      scaleShift (j₁ + j₂) (y₁ + (2 : ℝ) ^ (-j₁) • y₂) :=
  LinearIsometryEquiv.ext fun u ↦ scaleShift_comp j₁ j₂ y₁ y₂ u

/-- The inverse of `DotBV.scaleShift j y` is `DotBV.scaleShift (-j) (-((2 : ℝ) ^ j • y))`. -/
theorem scaleShift_symm (j : ℤ) (y : E) :
    (scaleShift (μ := μ) j y).symm = scaleShift (-j) (-((2 : ℝ) ^ j • y)) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

end DotBV

end ScaleShift

end BoundedVariation

namespace HasCompactSupport

open BoundedVariation MeasureTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Every compactly supported Lipschitz function belongs to `BoundedVariation.MemDotBV`. -/
theorem memDotBV_of_lipschitz {u : E → ℝ} {C : ℝ≥0}
    (huc : HasCompactSupport u) (hu : LipschitzWith C u) : MemDotBV μ u := by
  have hint : Integrable u μ := hu.continuous.integrable_of_hasCompactSupport huc
  exact memDotBV_iff.mpr ⟨hint.locallyIntegrable,
    VanishesAtInfinity.of_memLp (memLp_one_iff_integrable.mpr hint) zero_lt_one ENNReal.one_lt_top,
    huc.totalVariationOn_lt_top hu⟩

end HasCompactSupport

namespace ContDiff

open BoundedVariation MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Every compactly supported `C¹` function belongs to `BoundedVariation.MemDotBV`. -/
theorem memDotBV_of_hasCompactSupport {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) : MemDotBV μ u := by
  obtain ⟨C, hC⟩ := hu.lipschitzWith_of_hasCompactSupport huc one_ne_zero
  exact huc.memDotBV_of_lipschitz hC

end ContDiff

namespace BoundedVariation

open MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

section NonVacuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem bump_witness_ne_zero :
    ∃ u : DotBV μ, u ≠ 0 := by
  let φ : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hmem : MemDotBV μ φ := (φ.contDiff (n := 1)).memDotBV_of_hasCompactSupport
    φ.hasCompactSupport
  refine ⟨DotBV.ofFunction φ hmem, fun h0 ↦ ?_⟩
  have hae : (φ : E → ℝ) =ᵐ[μ] 0 := by
    have h1 := (DotBV.coeFn_ofFunction φ hmem).symm
    have h2 : (DotBV.ofFunction φ hmem : E → ℝ) =ᵐ[μ] (0 : DotBV μ) := by
      rw [h0]
    exact h1.trans (h2.trans DotBV.coeFn_zero)
  have hfalse : ∀ᵐ x ∂μ.restrict (ball (0 : E) 1), False := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae] with x hx hx0
    exact one_ne_zero ((φ.one_of_mem_closedBall (ball_subset_closedBall hx)).symm.trans hx0)
  have hzero : μ (ball (0 : E) 1) = 0 := by
    simpa [ae_iff] using hfalse
  exact (measure_ball_pos μ 0 zero_lt_one).ne' hzero

/-- `DotBV μ` is nontrivial, witnessed by a smooth compactly supported bump function. -/
instance DotBV.instNontrivial : Nontrivial (DotBV μ) := by
  obtain ⟨u, hu⟩ := bump_witness_ne_zero (μ := μ)
  exact ⟨⟨u, 0, hu⟩⟩

/-- On any nontrivial finite-dimensional inner product space, the constant function `1` does not
belong to `MemDotBV`. -/
theorem not_memDotBV_one [Nontrivial E] : ¬ MemDotBV μ (fun _ : E ↦ (1 : ℝ)) := fun h ↦
  one_ne_zero (h.vanishesAtInfinity.const_eq_zero (measure_univ_of_isAddLeftInvariant μ))

/-- Concrete non-vacuity witness on `ℝ`: a smooth bump belongs to `MemDotBV volume` and yields a
nonzero element of `DotBV volume` with strictly positive norm. -/
theorem exists_nonzero_dotBV_real :
    ∃ u : DotBV (volume : Measure ℝ), u ≠ 0 ∧ 0 < ‖u‖ := by
  obtain ⟨u, hu⟩ := bump_witness_ne_zero (μ := (volume : Measure ℝ))
  exact ⟨u, hu, norm_pos_iff.mpr hu⟩

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: a smooth radial bump yields a
nonzero element of `DotBV volume` with strictly positive norm, and `1 ∉ MemDotBV volume`. -/
theorem exists_nonzero_dotBV_euclideanTwo :
    (∃ u : DotBV (volume : Measure (EuclideanSpace ℝ (Fin 2))), u ≠ 0 ∧ 0 < ‖u‖) ∧
      ¬ MemDotBV (volume : Measure (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ (1 : ℝ)) := by
  refine ⟨?_, not_memDotBV_one⟩
  obtain ⟨u, hu⟩ := bump_witness_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
  exact ⟨u, hu, norm_pos_iff.mpr hu⟩

end NonVacuity

end BoundedVariation
