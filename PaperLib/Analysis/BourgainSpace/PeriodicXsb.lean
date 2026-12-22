/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BourgainSpace.PeriodicSobolev
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Periodic Airy Bourgain Spaces and Continuous Time-Slice Embeddings

Periodic Airy Bourgain spaces $X^{s,b}_{\alpha, L}$, $Y^s_{\alpha, L}$, and $Z^s_{\alpha, L}$ on
$\mathbb{T}_L \times \mathbb{R}$ ($\mathbb{T}_L = \mathbb{R}/(2\pi L\mathbb{Z})$) with modulation
$\tau - \alpha (k/L)^3$, together with the continuous time-slice evaluation
$Y^s_{\alpha, L} \hookrightarrow C_b(\mathbb{R}; H^s(\mathbb{T}_L))$.

## Main declarations

* `MeasureTheory.airyMod`, `MeasureTheory.periodicXsbWeight`, `MeasureTheory.spacetimeFreqMeasure`,
  `MeasureTheory.lintegral_spacetimeFreqMeasure`, `MeasureTheory.ae_spacetimeFreqMeasure_iff`.
* `MeasureTheory.periodicXsbENorm`, `MeasureTheory.periodicL2L1ENorm`,
  `MeasureTheory.periodicYENorm`, `MeasureTheory.periodicZENorm`.
* `MeasureTheory.PeriodicXsb`, `MeasureTheory.PeriodicBourgainL1`, `MeasureTheory.PeriodicY`,
  `MeasureTheory.PeriodicZ`, `PeriodicY.evalTimeAt`, `PeriodicY.evalTimeAtCLM`,
  `PeriodicY.norm_evalTimeAt_le`, `PeriodicY.continuous_evalTimeAt`.
-/

public section

noncomputable section

namespace MeasureTheory

open Complex Filter Real Set Topology
open scoped ENNReal FourierTransform

/-! ### Modulation weights, spacetime frequency measure, and raw `ℝ≥0∞` norms -/

section WeightsAndENorms

/-- Periodic Airy modulation $\tau - \alpha (k / L)^3$. -/
def airyMod (α L : ℝ) (k : ℤ) (τ : ℝ) : ℝ := τ - α * scaledFreq L k ^ 3

theorem airyMod_def (α L : ℝ) : airyMod α L = fun k τ ↦ τ - α * scaledFreq L k ^ 3 := by rfl

@[grind =] theorem airyMod_apply (α L : ℝ) (k : ℤ) (τ : ℝ) :
    airyMod α L k τ = τ - α * scaledFreq L k ^ 3 := by rfl

@[simp] theorem airyMod_neg (α L : ℝ) (k : ℤ) (τ : ℝ) :
    airyMod α L (-k) (-τ) = -airyMod α L k τ := by
  simp only [airyMod_apply, scaledFreq_neg]; ring

theorem continuous_airyMod (α L : ℝ) (k : ℤ) : Continuous (airyMod α L k) :=
  continuous_id.sub continuous_const

/-- Periodic Bourgain weight
$w_{\alpha, L, s, b}(k, \tau) = \langle k / L \rangle^s \langle \tau - \alpha (k / L)^3 \rangle^b$.
-/
def periodicXsbWeight (α L s b : ℝ) (k : ℤ) (τ : ℝ) : ℝ :=
  scaledFreqWeight L s k * japBracket (airyMod α L k τ) ^ b

theorem periodicXsbWeight_def (α L s b : ℝ) :
    periodicXsbWeight α L s b =
      fun k τ ↦ scaledFreqWeight L s k * japBracket (airyMod α L k τ) ^ b := by rfl

@[grind =] theorem periodicXsbWeight_apply (α L s b : ℝ) (k : ℤ) (τ : ℝ) :
    periodicXsbWeight α L s b k τ = scaledFreqWeight L s k * japBracket (airyMod α L k τ) ^ b :=
  by rfl

theorem periodicXsbWeight_pos (α L s b : ℝ) (k : ℤ) (τ : ℝ) :
    0 < periodicXsbWeight α L s b k τ :=
  mul_pos (scaledFreqWeight_pos L s k) (japBracket_rpow_pos _ _)

theorem periodicXsbWeight_nonneg (α L s b : ℝ) (k : ℤ) (τ : ℝ) :
    0 ≤ periodicXsbWeight α L s b k τ := (periodicXsbWeight_pos α L s b k τ).le

@[simp] theorem periodicXsbWeight_neg (α L s b : ℝ) (k : ℤ) (τ : ℝ) :
    periodicXsbWeight α L s b (-k) (-τ) = periodicXsbWeight α L s b k τ := by
  simp only [periodicXsbWeight_apply, scaledFreqWeight_neg_freq, airyMod_neg, japBracket_neg]

theorem periodicXsbWeight_mono_b (α L s : ℝ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (k : ℤ) (τ : ℝ) :
    periodicXsbWeight α L s b₁ k τ ≤ periodicXsbWeight α L s b₂ k τ :=
  mul_le_mul_of_nonneg_left (japBracket_rpow_mono _ hb) (scaledFreqWeight_nonneg L s k)

theorem periodicXsbWeight_mono_s (α L : ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (b : ℝ) (k : ℤ) (τ : ℝ) :
    periodicXsbWeight α L s₁ b k τ ≤ periodicXsbWeight α L s₂ b k τ :=
  mul_le_mul_of_nonneg_right (scaledFreqWeight_mono L hs k) (japBracket_rpow_nonneg _ _)

theorem continuous_periodicXsbWeight (α L s b : ℝ) (k : ℤ) :
    Continuous (periodicXsbWeight α L s b k) :=
  continuous_const.mul ((continuous_japBracket.comp (continuous_airyMod α L k)).rpow_const
    fun _ ↦ Or.inl (japBracket_pos _).ne')

theorem measurable_periodicXsbWeight (α L s b : ℝ) :
    Measurable (Function.uncurry (periodicXsbWeight α L s b)) :=
  measurable_from_prod_countable_right fun k ↦ (continuous_periodicXsbWeight α L s b k).measurable

/-- Spacetime frequency measure $\mu_L \otimes d\tau$ on $\mathbb{Z} \times \mathbb{R}$. -/
def spacetimeFreqMeasure (L : ℝ) : Measure (ℤ × ℝ) := (scaledCountMeasure L).prod volume

theorem spacetimeFreqMeasure_def (L : ℝ) :
    spacetimeFreqMeasure L = (scaledCountMeasure L).prod volume := by rfl

instance instSigmaFiniteScaledCountMeasure (L : ℝ) : SigmaFinite (scaledCountMeasure L) := by
  refine ⟨⟨⟨fun n : ℕ ↦ (Finset.Icc (-(n : ℤ)) n : Set ℤ), fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [scaledCountMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.count_apply_finite _ (Finset.finite_toSet _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)
  · refine Set.iUnion_eq_univ_iff.2 fun k ↦ ⟨k.natAbs, ?_⟩
    simp only [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨by linarith [neg_abs_le (k : ℤ), Int.natCast_natAbs k],
      by linarith [le_abs_self (k : ℤ), Int.natCast_natAbs k]⟩

instance instSigmaFiniteSpacetimeFreqMeasure (L : ℝ) : SigmaFinite (spacetimeFreqMeasure L) := by
  rw [spacetimeFreqMeasure_def]; infer_instance

/-- Tonelli expansion of `∫⁻` against `spacetimeFreqMeasure L`. -/
theorem lintegral_spacetimeFreqMeasure (L : ℝ) {f : ℤ × ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (spacetimeFreqMeasure L)) :
    ∫⁻ p : ℤ × ℝ, f p ∂spacetimeFreqMeasure L =
      ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ * ∑' k : ℤ, ∫⁻ τ : ℝ, f (k, τ) := by
  rw [spacetimeFreqMeasure_def, lintegral_prod _ hf, scaledCountMeasure_def, lintegral_smul_measure,
    lintegral_count, smul_eq_mul]

/-- Almost-everywhere characterization on `spacetimeFreqMeasure L`: a property holds a.e. on
$\mathbb{Z} \times \mathbb{R}$ iff it holds a.e. in $\tau$ for every $k \in \mathbb{Z}$. -/
theorem ae_spacetimeFreqMeasure_iff (L : ℝ) (P : ℤ × ℝ → Prop) :
    (∀ᵐ p ∂spacetimeFreqMeasure L, P p) ↔ ∀ k : ℤ, ∀ᵐ τ ∂volume, P (k, τ) := by
  have hpos : ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by positivity [posScale_pos L])).ne'
  constructor
  · intro h k; have hae := Measure.ae_ae_of_ae_prod h; by_contra hk
    have hle : scaledCountMeasure L {k} ≤
        scaledCountMeasure L {k' : ℤ | ¬ ∀ᵐ τ ∂volume, P (k', τ)} :=
      measure_mono (Set.singleton_subset_iff.2 hk)
    rw [ae_iff.1 hae, scaledCountMeasure_singleton] at hle
    exact hpos (le_antisymm hle bot_le)
  · intro h
    choose N hsub _ hNzero using fun k ↦ exists_measurable_superset_of_null (ae_iff.1 (h k))
    refine measure_mono_null (t := ⋃ k : ℤ, ({k} : Set ℤ) ×ˢ N k)
      (fun ⟨k, τ⟩ hp ↦ Set.mem_iUnion.2 ⟨k, Set.mem_singleton k, hsub k hp⟩)
      (measure_iUnion_null fun k ↦ by
        rw [spacetimeFreqMeasure_def, Measure.prod_prod, hNzero k, mul_zero])

private theorem aestronglyMeasurable_prod_of_slice (L : ℝ) {f : ℤ → ℝ → ℂ}
    (hf : ∀ k : ℤ, AEStronglyMeasurable (f k) volume) :
    AEStronglyMeasurable (Function.uncurry f) (spacetimeFreqMeasure L) :=
  ⟨fun p ↦ (hf p.1).mk (f p.1) p.2,
    (measurable_from_prod_countable_right fun k ↦
      (hf k).stronglyMeasurable_mk.measurable).stronglyMeasurable,
    (ae_spacetimeFreqMeasure_iff L _).2 fun k ↦ (hf k).ae_eq_mk⟩

/-- `ℝ≥0∞`-valued $X^{s,b}_{\alpha, L}$ seminorm on raw functions
$u : \mathbb{Z} \to \mathbb{R} \to \mathbb{C}$. -/
def periodicXsbENorm (α L s b : ℝ) (u : ℤ → ℝ → ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
    ∑' k : ℤ, ∫⁻ τ : ℝ,
      (ENNReal.ofReal (periodicXsbWeight α L s b k τ) * ‖u k τ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

theorem periodicXsbENorm_def (α L s b : ℝ) (u : ℤ → ℝ → ℂ) :
    periodicXsbENorm α L s b u =
      (ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
        ∑' k : ℤ, ∫⁻ τ : ℝ,
          (ENNReal.ofReal (periodicXsbWeight α L s b k τ) * ‖u k τ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
  by rfl

/-- `ℝ≥0∞`-valued weighted $\ell^2_k(\mathbb{Z}_L) L^1_\tau(\mathbb{R})$ seminorm. -/
def periodicL2L1ENorm (L s : ℝ) (w : ℤ → ℝ → ℝ) (u : ℤ → ℝ → ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
    ∑' k : ℤ, (∫⁻ τ : ℝ,
      ENNReal.ofReal (scaledFreqWeight L s k * w k τ) * ‖u k τ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

theorem periodicL2L1ENorm_def (L s : ℝ) (w : ℤ → ℝ → ℝ) (u : ℤ → ℝ → ℂ) :
    periodicL2L1ENorm L s w u =
      (ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
        ∑' k : ℤ, (∫⁻ τ : ℝ,
          ENNReal.ofReal (scaledFreqWeight L s k * w k τ) * ‖u k τ‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
  by rfl

/-- `ℝ≥0∞`-valued $Y^s_{\alpha, L}$ seminorm on raw functions. -/
def periodicYENorm (α L s : ℝ) (u : ℤ → ℝ → ℂ) : ℝ≥0∞ :=
  periodicXsbENorm α L s (1 / 2) u + periodicL2L1ENorm L s (fun _ _ ↦ 1) u

theorem periodicYENorm_def (α L s : ℝ) (u : ℤ → ℝ → ℂ) :
    periodicYENorm α L s u =
      periodicXsbENorm α L s (1 / 2) u + periodicL2L1ENorm L s (fun _ _ ↦ 1) u := by rfl

/-- `ℝ≥0∞`-valued $Z^s_{\alpha, L}$ seminorm on raw functions. -/
def periodicZENorm (α L s : ℝ) (u : ℤ → ℝ → ℂ) : ℝ≥0∞ :=
  periodicXsbENorm α L s (-(1 / 2)) u +
    periodicL2L1ENorm L s (fun k τ ↦ (japBracket (airyMod α L k τ))⁻¹) u

theorem periodicZENorm_def (α L s : ℝ) (u : ℤ → ℝ → ℂ) :
    periodicZENorm α L s u =
      periodicXsbENorm α L s (-(1 / 2)) u +
        periodicL2L1ENorm L s (fun k τ ↦ (japBracket (airyMod α L k τ))⁻¹) u := by rfl

/-- Identification of `periodicXsbENorm` with `eLpNorm` on `spacetimeFreqMeasure L`. -/
theorem periodicXsbENorm_eq_eLpNorm (α L s b : ℝ) {u : ℤ → ℝ → ℂ}
    (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume) :
    periodicXsbENorm α L s b u =
      eLpNorm (fun p : ℤ × ℝ ↦ (periodicXsbWeight α L s b p.1 p.2 : ℝ) • u p.1 p.2) 2
        (spacetimeFreqMeasure L) := by
  have hm : AEStronglyMeasurable
      (fun p : ℤ × ℝ ↦ (periodicXsbWeight α L s b p.1 p.2 : ℝ) • u p.1 p.2)
      (spacetimeFreqMeasure L) :=
    (measurable_periodicXsbWeight α L s b).aestronglyMeasurable.smul
      (aestronglyMeasurable_prod_of_slice L hu)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    ENNReal.toReal_ofNat, lintegral_spacetimeFreqMeasure L (hm.eNorm.pow_const 2),
    periodicXsbENorm_def]
  congr 3; ext k; refine lintegral_congr fun τ ↦ ?_
  rw [eNorm_smul, Real.eNorm_of_nonneg (periodicXsbWeight_nonneg α L s b k τ)]

theorem periodicXsbENorm_mono_b (α L s : ℝ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (u : ℤ → ℝ → ℂ) :
    periodicXsbENorm α L s b₁ u ≤ periodicXsbENorm α L s b₂ u := by
  simp only [periodicXsbENorm_def]
  gcongr with k τ; exact periodicXsbWeight_mono_b α L s hb k τ

theorem periodicXsbENorm_mono_s (α L : ℝ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (b : ℝ) (u : ℤ → ℝ → ℂ) :
    periodicXsbENorm α L s₁ b u ≤ periodicXsbENorm α L s₂ b u := by
  simp only [periodicXsbENorm_def]
  gcongr with k τ; exact periodicXsbWeight_mono_s α L hs b k τ

theorem periodicXsbENorm_le_periodicYENorm (α L s : ℝ) (u : ℤ → ℝ → ℂ) :
    periodicXsbENorm α L s (1 / 2) u ≤ periodicYENorm α L s u := le_self_add

theorem periodicL2L1ENorm_le_periodicYENorm (α L s : ℝ) (u : ℤ → ℝ → ℂ) :
    periodicL2L1ENorm L s (fun _ _ ↦ 1) u ≤ periodicYENorm α L s u := le_add_self

theorem periodicXsbENorm_le_periodicZENorm (α L s : ℝ) (u : ℤ → ℝ → ℂ) :
    periodicXsbENorm α L s (-(1 / 2)) u ≤ periodicZENorm α L s u := le_self_add

theorem periodicXsbENorm_congr_ae (α L s b : ℝ) {u v : ℤ → ℝ → ℂ}
    (h : ∀ k : ℤ, u k =ᵐ[volume] v k) :
    periodicXsbENorm α L s b u = periodicXsbENorm α L s b v := by
  simp only [periodicXsbENorm_def]; congr 3; ext k
  exact lintegral_congr_ae ((h k).mono fun τ hτ ↦ by dsimp only; rw [hτ])

theorem periodicL2L1ENorm_congr_ae (L s : ℝ) (w : ℤ → ℝ → ℝ) {u v : ℤ → ℝ → ℂ}
    (h : ∀ k : ℤ, u k =ᵐ[volume] v k) :
    periodicL2L1ENorm L s w u = periodicL2L1ENorm L s w v := by
  simp only [periodicL2L1ENorm_def]; congr 3; ext k; congr 1
  exact lintegral_congr_ae ((h k).mono fun τ hτ ↦ by dsimp only; rw [hτ])

end WeightsAndENorms

/-! ### Complete Hilbert space `PeriodicXsb` and Banach spaces `PeriodicY`, `PeriodicZ` -/

private def sobNormWeight (L s : ℝ) (k : ℤ) : ℝ :=
  (2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight L s k

private theorem sobNormWeight_pos (L s : ℝ) (k : ℤ) : 0 < sobNormWeight L s k :=
  mul_pos (Real.rpow_pos_of_pos (by positivity [posScale_pos L]) _) (scaledFreqWeight_pos L s k)

private theorem sobNormWeight_nonneg (L s : ℝ) (k : ℤ) : 0 ≤ sobNormWeight L s k :=
  (sobNormWeight_pos L s k).le

/-- The periodic Airy Bourgain Hilbert space $X^{s, b}_{\alpha, L}$, canonically isometric to
$L^2(\mathbb{Z} \times \mathbb{R}, \mu_L \otimes d\tau)$ via `periodicXsbWeight α L s b`. -/
@[ext]
structure PeriodicXsb (α L s b : ℝ) where
  /-- The underlying weighted $L^2(\mathbb{Z}_L \times \mathbb{R})$ element. -/
  toWeightedL2 : Lp ℂ 2 (spacetimeFreqMeasure L)

namespace PeriodicXsb

variable {α L s b b₁ b₂ : ℝ}

theorem toWeightedL2_injective :
    Function.Injective (toWeightedL2 : PeriodicXsb α L s b → Lp ℂ 2 (spacetimeFreqMeasure L)) :=
  fun _ _ ↦ PeriodicXsb.ext

instance : Zero (PeriodicXsb α L s b) := ⟨⟨0⟩⟩

instance : Add (PeriodicXsb α L s b) := ⟨fun u v ↦ ⟨u.toWeightedL2 + v.toWeightedL2⟩⟩

instance : Neg (PeriodicXsb α L s b) := ⟨fun u ↦ ⟨-u.toWeightedL2⟩⟩

instance : Sub (PeriodicXsb α L s b) := ⟨fun u v ↦ ⟨u.toWeightedL2 - v.toWeightedL2⟩⟩

instance : SMul ℂ (PeriodicXsb α L s b) := ⟨fun c u ↦ ⟨c • u.toWeightedL2⟩⟩

instance : SMul ℕ (PeriodicXsb α L s b) := ⟨fun n u ↦ ⟨n • u.toWeightedL2⟩⟩

instance : SMul ℤ (PeriodicXsb α L s b) := ⟨fun n u ↦ ⟨n • u.toWeightedL2⟩⟩

@[simp] theorem toWeightedL2_zero : (0 : PeriodicXsb α L s b).toWeightedL2 = 0 := rfl

@[simp] theorem toWeightedL2_add (u v : PeriodicXsb α L s b) :
    (u + v).toWeightedL2 = u.toWeightedL2 + v.toWeightedL2 := rfl

@[simp] theorem toWeightedL2_neg (u : PeriodicXsb α L s b) :
    (-u).toWeightedL2 = -u.toWeightedL2 := rfl

@[simp] theorem toWeightedL2_sub (u v : PeriodicXsb α L s b) :
    (u - v).toWeightedL2 = u.toWeightedL2 - v.toWeightedL2 := rfl

@[simp] theorem toWeightedL2_smul (c : ℂ) (u : PeriodicXsb α L s b) :
    (c • u).toWeightedL2 = c • u.toWeightedL2 := rfl

instance : AddCommGroup (PeriodicXsb α L s b) :=
  toWeightedL2_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℂ (PeriodicXsb α L s b) :=
  toWeightedL2_injective.module ℂ ⟨⟨toWeightedL2, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Linear equivalence identifying `PeriodicXsb α L s b` with `Lp ℂ 2 (spacetimeFreqMeasure L)`. -/
def toWeightedL2Equiv : PeriodicXsb α L s b ≃ₗ[ℂ] Lp ℂ 2 (spacetimeFreqMeasure L) where
  toFun := toWeightedL2; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun f := ⟨f⟩; left_inv _ := rfl; right_inv _ := rfl

instance : NormedAddCommGroup (PeriodicXsb α L s b) :=
  NormedAddCommGroup.induced _ _ (toWeightedL2Equiv : PeriodicXsb α L s b ≃ₗ[ℂ] _)
    toWeightedL2Equiv.injective

instance : NormedSpace ℂ (PeriodicXsb α L s b) :=
  NormedSpace.induced ℂ _ _ (toWeightedL2Equiv : PeriodicXsb α L s b ≃ₗ[ℂ] _)

instance : InnerProductSpace ℂ (PeriodicXsb α L s b) :=
  InnerProductSpace.induced (toWeightedL2Equiv : PeriodicXsb α L s b ≃ₗ[ℂ] _)

/-- Canonical isometric isomorphism `PeriodicXsb α L s b ≃ₗᵢ[ℂ] Lp ℂ 2 (spacetimeFreqMeasure L)`.
-/
def toWeightedL2ₗᵢ : PeriodicXsb α L s b ≃ₗᵢ[ℂ] Lp ℂ 2 (spacetimeFreqMeasure L) :=
  { toWeightedL2Equiv with norm_map' := fun _ ↦ rfl }

instance : CompleteSpace (PeriodicXsb α L s b) :=
  (toWeightedL2ₗᵢ (α := α) (L := L) (s := s) (b := b)).toIsometryEquiv.completeSpace_iff.2
    inferInstance

/-- Spacetime Fourier representative $\widetilde{u}(k, \tau)$ of `u : PeriodicXsb α L s b`. -/
def fourier (u : PeriodicXsb α L s b) (k : ℤ) (τ : ℝ) : ℂ :=
  (periodicXsbWeight α L s b k τ)⁻¹ • u.toWeightedL2 (k, τ)

theorem fourier_def (u : PeriodicXsb α L s b) :
    u.fourier = fun k τ ↦ (periodicXsbWeight α L s b k τ)⁻¹ • u.toWeightedL2 (k, τ) := by rfl

theorem aestronglyMeasurable_fourier (u : PeriodicXsb α L s b) (k : ℤ) :
    AEStronglyMeasurable (u.fourier k) volume := by
  obtain ⟨g, hg, hfg⟩ := Lp.aestronglyMeasurable u.toWeightedL2
  exact ((continuous_periodicXsbWeight α L s b k).inv₀ fun τ ↦
    (periodicXsbWeight_pos α L s b k τ).ne').aestronglyMeasurable.smul
    ⟨fun τ ↦ g (k, τ), hg.comp_measurable measurable_prodMk_left,
      (ae_spacetimeFreqMeasure_iff L _).1 hfg k⟩

theorem ext_fourier {u v : PeriodicXsb α L s b} (h : ∀ k : ℤ, u.fourier k =ᵐ[volume] v.fourier k) :
    u = v := by
  apply PeriodicXsb.ext; apply Lp.ext
  refine (ae_spacetimeFreqMeasure_iff L _).2 fun k ↦ (h k).mono fun τ hτ ↦ ?_
  have h' := congr_arg (fun z : ℂ ↦ periodicXsbWeight α L s b k τ • z) hτ
  simpa only [fourier, smul_smul, mul_inv_cancel₀ (periodicXsbWeight_pos α L s b k τ).ne',
    one_smul] using h'

theorem fourier_zero (k : ℤ) : (0 : PeriodicXsb α L s b).fourier k =ᵐ[volume] 0 :=
  ((ae_spacetimeFreqMeasure_iff L _).1 (Lp.coeFn_zero ℂ 2 (spacetimeFreqMeasure L)) k).mono
    fun τ hτ ↦ by
      change (periodicXsbWeight α L s b k τ)⁻¹ • (0 : Lp ℂ 2 (spacetimeFreqMeasure L)) (k, τ) = 0
      rw [hτ]; simp

theorem fourier_add (u v : PeriodicXsb α L s b) (k : ℤ) :
    (u + v).fourier k =ᵐ[volume] fun τ ↦ u.fourier k τ + v.fourier k τ :=
  ((ae_spacetimeFreqMeasure_iff L _).1 (Lp.coeFn_add u.toWeightedL2 v.toWeightedL2) k).mono
    fun τ hτ ↦ by
      change (periodicXsbWeight α L s b k τ)⁻¹ • (u.toWeightedL2 + v.toWeightedL2) (k, τ) = _
      rw [hτ, Pi.add_apply, smul_add]; rfl

theorem fourier_neg (u : PeriodicXsb α L s b) (k : ℤ) :
    (-u).fourier k =ᵐ[volume] fun τ ↦ -u.fourier k τ :=
  ((ae_spacetimeFreqMeasure_iff L _).1 (Lp.coeFn_neg u.toWeightedL2) k).mono fun τ hτ ↦ by
    change (periodicXsbWeight α L s b k τ)⁻¹ • (-u.toWeightedL2) (k, τ) = _
    rw [hτ, Pi.neg_apply, smul_neg]; rfl

theorem fourier_sub (u v : PeriodicXsb α L s b) (k : ℤ) :
    (u - v).fourier k =ᵐ[volume] fun τ ↦ u.fourier k τ - v.fourier k τ :=
  ((ae_spacetimeFreqMeasure_iff L _).1 (Lp.coeFn_sub u.toWeightedL2 v.toWeightedL2) k).mono
    fun τ hτ ↦ by
      change (periodicXsbWeight α L s b k τ)⁻¹ • (u.toWeightedL2 - v.toWeightedL2) (k, τ) = _
      rw [hτ, Pi.sub_apply, smul_sub]; rfl

theorem fourier_smul (c : ℂ) (u : PeriodicXsb α L s b) (k : ℤ) :
    (c • u).fourier k =ᵐ[volume] fun τ ↦ c * u.fourier k τ :=
  ((ae_spacetimeFreqMeasure_iff L _).1 (Lp.coeFn_smul c u.toWeightedL2) k).mono fun τ hτ ↦ by
    change (periodicXsbWeight α L s b k τ)⁻¹ • (c • u.toWeightedL2) (k, τ) =
      c * ((periodicXsbWeight α L s b k τ)⁻¹ • u.toWeightedL2 (k, τ))
    rw [hτ, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.real_smul]; ring

/-- The raw `periodicXsbENorm` of `u.fourier` equals `ENNReal.ofReal ‖u‖`. -/
theorem periodicXsbENorm_fourier (u : PeriodicXsb α L s b) :
    periodicXsbENorm α L s b u.fourier = ENNReal.ofReal ‖u‖ := by
  rw [periodicXsbENorm_eq_eLpNorm α L s b u.aestronglyMeasurable_fourier]
  have hfn : (fun p : ℤ × ℝ ↦ (periodicXsbWeight α L s b p.1 p.2 : ℝ) • u.fourier p.1 p.2) =
      u.toWeightedL2 := funext fun ⟨k, τ⟩ ↦ by
    simp only [fourier, smul_smul, mul_inv_cancel₀ (periodicXsbWeight_pos α L s b k τ).ne',
      one_smul]
  rw [hfn, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u.toWeightedL2)]
  exact congrArg ENNReal.ofReal (Lp.norm_def u.toWeightedL2).symm

private theorem memLp_ofFun (u : ℤ → ℝ → ℂ) (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hfin : periodicXsbENorm α L s b u ≠ ⊤) :
    MemLp (fun p : ℤ × ℝ ↦ (periodicXsbWeight α L s b p.1 p.2 : ℝ) • u p.1 p.2) 2
      (spacetimeFreqMeasure L) := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, ← periodicXsbENorm_eq_eLpNorm α L s b hu,
    lt_top_iff_ne_top]
  exact hfin

/-- Construct an element of `PeriodicXsb α L s b` from a measurable raw function with finite
`periodicXsbENorm`. -/
def ofFun (u : ℤ → ℝ → ℂ) (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hfin : periodicXsbENorm α L s b u ≠ ⊤) : PeriodicXsb α L s b :=
  ⟨(memLp_ofFun u hu hfin).toLp _⟩

theorem fourier_ofFun (u : ℤ → ℝ → ℂ) (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hfin : periodicXsbENorm α L s b u ≠ ⊤) (k : ℤ) :
    (ofFun (α := α) (L := L) (s := s) (b := b) u hu hfin).fourier k =ᵐ[volume] u k :=
  ((ae_spacetimeFreqMeasure_iff L _).1 (memLp_ofFun u hu hfin).coeFn_toLp k).mono fun τ hτ ↦ by
    change (periodicXsbWeight α L s b k τ)⁻¹ • ((memLp_ofFun u hu hfin).toLp _ : _) (k, τ) = u k τ
    rw [hτ, smul_smul, inv_mul_cancel₀ (periodicXsbWeight_pos α L s b k τ).ne', one_smul]

theorem norm_ofFun (u : ℤ → ℝ → ℂ) (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hfin : periodicXsbENorm α L s b u ≠ ⊤) :
    ‖ofFun (α := α) (L := L) (s := s) (b := b) u hu hfin‖ =
      (periodicXsbENorm α L s b u).toReal := by
  have h := periodicXsbENorm_fourier (ofFun (α := α) (L := L) (s := s) (b := b) u hu hfin)
  rw [periodicXsbENorm_congr_ae α L s b (fourier_ofFun u hu hfin)] at h
  rw [h, ENNReal.toReal_ofReal (norm_nonneg _)]

private theorem periodicXsbENorm_mono_b_ne_top (hb : b₁ ≤ b₂) (u : PeriodicXsb α L s b₂) :
    periodicXsbENorm α L s b₁ u.fourier ≠ ⊤ := by
  have hle := periodicXsbENorm_mono_b α L s hb u.fourier
  rw [periodicXsbENorm_fourier u] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Contractive modulation inclusion $X^{s, b_2}_{\alpha, L} \hookrightarrow X^{s, b_1}_{\alpha, L}$
for $b_1 \le b_2$. -/
def inclusionB (hb : b₁ ≤ b₂) : PeriodicXsb α L s b₂ →L[ℂ] PeriodicXsb α L s b₁ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofFun u.fourier u.aestronglyMeasurable_fourier
        (periodicXsbENorm_mono_b_ne_top hb u)
      map_add' := fun u v ↦ ext_fourier fun k ↦ by
        filter_upwards [fourier_ofFun _ _ (periodicXsbENorm_mono_b_ne_top hb (u + v)) k,
          fourier_add u v k, fourier_ofFun _ _ (periodicXsbENorm_mono_b_ne_top hb u) k,
          fourier_ofFun _ _ (periodicXsbENorm_mono_b_ne_top hb v) k,
          fourier_add (ofFun u.fourier u.aestronglyMeasurable_fourier
            (periodicXsbENorm_mono_b_ne_top hb u))
            (ofFun v.fourier v.aestronglyMeasurable_fourier
            (periodicXsbENorm_mono_b_ne_top hb v)) k] with τ h1 h2 h3 h4 h5
        rw [h1, h2, h5, h3, h4]
      map_smul' := fun c u ↦ ext_fourier fun k ↦ by
        filter_upwards [fourier_ofFun _ _ (periodicXsbENorm_mono_b_ne_top hb (c • u)) k,
          fourier_smul c u k, fourier_ofFun _ _ (periodicXsbENorm_mono_b_ne_top hb u) k,
          fourier_smul c (ofFun u.fourier u.aestronglyMeasurable_fourier
            (periodicXsbENorm_mono_b_ne_top hb u)) k] with τ h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, h4, h3] }
    1 fun u ↦ by
      rw [one_mul]; change ‖ofFun u.fourier u.aestronglyMeasurable_fourier
        (periodicXsbENorm_mono_b_ne_top hb u)‖ ≤ ‖u‖
      rw [norm_ofFun]
      have hle := periodicXsbENorm_mono_b α L s hb u.fourier
      rw [periodicXsbENorm_fourier u] at hle
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (norm_nonneg u))

theorem fourier_inclusionB (hb : b₁ ≤ b₂) (u : PeriodicXsb α L s b₂) (k : ℤ) :
    (inclusionB hb u).fourier k =ᵐ[volume] u.fourier k :=
  fourier_ofFun u.fourier u.aestronglyMeasurable_fourier (periodicXsbENorm_mono_b_ne_top hb u) k

/-- Zero-mean predicate on $X^{s, b}_{\alpha, L}$: $\widetilde{u}(0, \tau) = 0$ a.e. -/
def HasZeroMean (u : PeriodicXsb α L s b) : Prop := u.fourier 0 =ᵐ[volume] 0

@[simp] theorem hasZeroMean_iff (u : PeriodicXsb α L s b) :
    HasZeroMean u ↔ u.fourier 0 =ᵐ[volume] 0 := Iff.rfl

/-- Reality predicate on $X^{s, b}_{\alpha, L}$:
$\widetilde{u}(-k, -\tau) = \overline{\widetilde{u}(k, \tau)}$ a.e. -/
def IsRealValued (u : PeriodicXsb α L s b) : Prop :=
  ∀ k : ℤ, (fun τ : ℝ ↦ u.fourier (-k) (-τ)) =ᵐ[volume] fun τ : ℝ ↦ star (u.fourier k τ)

@[simp] theorem isRealValued_iff (u : PeriodicXsb α L s b) :
    IsRealValued u ↔
      ∀ k : ℤ, (fun τ : ℝ ↦ u.fourier (-k) (-τ)) =ᵐ[volume] fun τ : ℝ ↦ star (u.fourier k τ) :=
  Iff.rfl

private def modeBoxFun (k₀ : ℤ) (c : ℂ) (k : ℤ) (τ : ℝ) : ℂ :=
  if k = k₀ ∧ |τ| ≤ 1 then c else 0

private theorem modeBoxFun_aestronglyMeasurable (k₀ : ℤ) (c : ℂ) (k : ℤ) :
    AEStronglyMeasurable (modeBoxFun k₀ c k) volume := by
  by_cases hk : k = k₀
  · subst hk
    refine (AEStronglyMeasurable.indicator (f := fun _ : ℝ ↦ c) (s := Set.Icc (-1 : ℝ) 1)
      aestronglyMeasurable_const measurableSet_Icc).congr (.of_forall fun τ ↦ ?_)
    simp [modeBoxFun, Set.indicator_apply, abs_le]
  · exact (aestronglyMeasurable_const (b := (0 : ℂ))).congr
      (.of_forall fun τ ↦ by simp [modeBoxFun, hk])

private theorem periodicXsbENorm_modeBoxFun_ne_top (α L s b : ℝ) (k₀ : ℤ) (c : ℂ) :
    periodicXsbENorm α L s b (modeBoxFun k₀ c) ≠ ⊤ := by
  rw [periodicXsbENorm_def]
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
  rw [tsum_eq_single k₀ fun k hk ↦ by simp [modeBoxFun, hk]]
  have hint : IntegrableOn (fun τ : ℝ ↦ (periodicXsbWeight α L s b k₀ τ * ‖c‖) ^ 2)
      (Set.Icc (-1 : ℝ) 1) volume :=
    (((continuous_periodicXsbWeight α L s b k₀).mul continuous_const).pow 2).integrableOn_Icc
  have hle : ∫⁻ τ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s b k₀ τ) *
        ‖modeBoxFun k₀ c k₀ τ‖ₑ) ^ (2 : ℝ) ≤
      ∫⁻ τ in Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal ((periodicXsbWeight α L s b k₀ τ * ‖c‖) ^ 2) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun τ ↦ ?_
    by_cases hτ : |τ| ≤ 1
    · simp only [modeBoxFun, hτ, and_self, ↓reduceIte,
        Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hτ))]
      rw [ENNReal.ofReal_pow (mul_nonneg (periodicXsbWeight_nonneg ..) (norm_nonneg _)),
        ENNReal.ofReal_mul (periodicXsbWeight_nonneg ..), ofReal_norm, ← ENNReal.rpow_natCast,
        Nat.cast_ofNat]
    · simp [modeBoxFun, hτ]
  exact ne_top_of_le_ne_top (by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_ne_top) hle

private def modeBoxXsb (k₀ : ℤ) (c : ℂ) : PeriodicXsb α L s b :=
  ofFun (modeBoxFun k₀ c) (modeBoxFun_aestronglyMeasurable k₀ c)
    (periodicXsbENorm_modeBoxFun_ne_top α L s b k₀ c)

private theorem modeBoxXsb_ne_zero (k₀ : ℤ) {c : ℂ} (hc : c ≠ 0) :
    (modeBoxXsb (α := α) (L := L) (s := s) (b := b) k₀ c) ≠ 0 := by
  intro h0
  have h1 : modeBoxFun k₀ c k₀ =ᵐ[volume] (0 : ℝ → ℂ) :=
    (fourier_ofFun _ _ _ k₀).symm.trans (by rw [← modeBoxXsb, h0]; exact fourier_zero k₀)
  have hvol : volume (Set.Icc (-1 : ℝ) 1) ≠ 0 := by rw [Real.volume_Icc]; norm_num
  exact hvol (measure_mono_null (fun τ hτ ↦ by simp [modeBoxFun, abs_le.2 hτ, hc]) (ae_iff.1 h1))

/-- Positive nontrivial witness for `PeriodicXsb.HasZeroMean`. -/
theorem exists_hasZeroMean_ne_zero : ∃ u : PeriodicXsb α L s b, u.HasZeroMean ∧ u ≠ 0 :=
  ⟨modeBoxXsb 1 1, (fourier_ofFun ..).trans (.of_forall fun _ ↦ by simp [modeBoxFun]),
    modeBoxXsb_ne_zero 1 one_ne_zero⟩

/-- Negative witness for `PeriodicXsb.HasZeroMean`. -/
theorem exists_not_hasZeroMean : ∃ u : PeriodicXsb α L s b, ¬ u.HasZeroMean :=
  ⟨modeBoxXsb 0 1, fun h ↦ by
    have h0 := (fourier_ofFun ..).symm.trans h
    have hvol : volume (Set.Icc (-1 : ℝ) 1) ≠ 0 := by rw [Real.volume_Icc]; norm_num
    exact hvol (measure_mono_null (fun τ hτ ↦ by simp [modeBoxFun, abs_le.2 hτ]) (ae_iff.1 h0))⟩

/-- Positive nontrivial witness for `PeriodicXsb.IsRealValued`. -/
theorem exists_isRealValued_ne_zero : ∃ u : PeriodicXsb α L s b, u.IsRealValued ∧ u ≠ 0 := by
  refine ⟨modeBoxXsb 0 1, fun k ↦ ?_, modeBoxXsb_ne_zero 0 one_ne_zero⟩
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (fourier_ofFun (α := α) (L := L) (s := s) (b := b) (modeBoxFun 0 1)
      (modeBoxFun_aestronglyMeasurable 0 1)
      (periodicXsbENorm_modeBoxFun_ne_top α L s b 0 1) (-k))
  filter_upwards [h1, fourier_ofFun (α := α) (L := L) (s := s) (b := b) (modeBoxFun 0 1)
    (modeBoxFun_aestronglyMeasurable 0 1) (periodicXsbENorm_modeBoxFun_ne_top α L s b 0 1) k]
    with τ hτ1 hτ2
  simp only [modeBoxXsb, hτ1, hτ2, modeBoxFun, neg_eq_zero, abs_neg]; split_ifs <;> simp

/-- Negative witness for `PeriodicXsb.IsRealValued`. -/
theorem exists_not_isRealValued : ∃ u : PeriodicXsb α L s b, ¬ u.IsRealValued := by
  refine ⟨modeBoxXsb 0 Complex.I, fun h ↦ ?_⟩
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (fourier_ofFun (α := α) (L := L) (s := s) (b := b) (modeBoxFun 0 Complex.I)
      (modeBoxFun_aestronglyMeasurable 0 Complex.I)
      (periodicXsbENorm_modeBoxFun_ne_top α L s b 0 Complex.I) 0)
  have h2 := fourier_ofFun (α := α) (L := L) (s := s) (b := b) (modeBoxFun 0 Complex.I)
    (modeBoxFun_aestronglyMeasurable 0 Complex.I)
    (periodicXsbENorm_modeBoxFun_ne_top α L s b 0 Complex.I) 0
  have h3 : ∀ᵐ τ : ℝ ∂volume,
      modeBoxFun 0 Complex.I 0 (-τ) = star (modeBoxFun 0 Complex.I 0 τ) := by
    have h0 := h 0; rw [neg_zero] at h0
    filter_upwards [h1, h2, h0] with τ hτ1 hτ2 hτ3
    rw [← hτ1]; exact hτ3.trans (congrArg star hτ2)
  have hvol : volume (Set.Icc (-1 : ℝ) 1) ≠ 0 := by rw [Real.volume_Icc]; norm_num
  refine hvol (measure_mono_null (fun τ hτ ↦ ?_) (ae_iff.1 h3))
  simp only [mem_ofPred_eq, modeBoxFun, abs_neg, abs_le.2 hτ, and_self, ↓reduceIte,
    Complex.star_def, Complex.conj_I]
  intro heq; have := congr_arg Complex.im heq; norm_num at this

end PeriodicXsb

/-! ### Unified `X^{s, b} ∩ ℓ²_k L¹_m` Banach space: `PeriodicY` and `PeriodicZ` -/

/-- Periodic Bourgain intersection Banach space
$X^{s, b}_{\alpha, L} \cap \ell^2_k(\mathbb{Z}_L; L^1_{m(k, \cdot)}(\mathbb{R}))$ with sum norm
$\|u\| = \|u\|_{X^{s, b}} + \|\langle k / L \rangle^s m(k, \tau) \widetilde{u}\|_{\ell^2_k L^1}$.
Specialized to `PeriodicY` ($b = 1/2$, $m = 1$) and `PeriodicZ`
($b = -1/2$, $m(k, \tau) = \langle \tau - \alpha (k/L)^3 \rangle^{-1}$). -/
structure PeriodicBourgainL1 (α L s b : ℝ) (m : ℤ → ℝ → ℝ) where
  /-- Underlying $X^{s, b}_{\alpha, L}$ component. -/
  toXsb : PeriodicXsb α L s b
  /-- Underlying $\ell^2_k(\mathbb{Z}_L; L^1_\tau(\mathbb{R}))$ component. -/
  toL2L1 : lp (fun _ : ℤ ↦ Lp ℂ 1 (volume : Measure ℝ)) 2
  /-- Almost-everywhere compatibility between the two components on every frequency mode $k$. -/
  compat : ∀ k : ℤ, (toL2L1 k : ℝ → ℂ) =ᵐ[volume]
    fun τ ↦ (((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight L s k *
      m k τ) : ℝ) • toXsb.fourier k τ

namespace PeriodicBourgainL1

variable {α L s b : ℝ} {m : ℤ → ℝ → ℝ}

/-- Spacetime Fourier representative $\widetilde{u}(k, \tau)$. -/
abbrev fourier (u : PeriodicBourgainL1 α L s b m) (k : ℤ) (τ : ℝ) : ℂ := u.toXsb.fourier k τ

@[ext] theorem ext {u v : PeriodicBourgainL1 α L s b m} (h : u.toXsb = v.toXsb) : u = v := by
  cases u with | mk x₁ y₁ c₁ =>
  cases v with | mk x₂ y₂ c₂ =>
  dsimp only at h; subst h; congr 1
  apply lp.ext; funext k; exact Lp.ext ((c₁ k).trans (c₂ k).symm)

theorem toXsb_injective :
    Function.Injective (toXsb : PeriodicBourgainL1 α L s b m → PeriodicXsb α L s b) :=
  fun _ _ ↦ PeriodicBourgainL1.ext

instance : Zero (PeriodicBourgainL1 α L s b m) :=
  ⟨⟨0, 0, fun k ↦ (Lp.coeFn_zero ℂ 1 volume).trans
    ((PeriodicXsb.fourier_zero k).mono fun τ hτ ↦ by
      change (0 : ℂ) = _ • (0 : PeriodicXsb α L s b).fourier k τ; rw [hτ]; simp)⟩⟩

instance : Add (PeriodicBourgainL1 α L s b m) :=
  ⟨fun u v ↦ ⟨u.toXsb + v.toXsb, u.toL2L1 + v.toL2L1, fun k ↦ by
    filter_upwards [Lp.coeFn_add (u.toL2L1 k) (v.toL2L1 k), u.compat k, v.compat k,
      PeriodicXsb.fourier_add u.toXsb v.toXsb k] with τ h1 h2 h3 h4
    simp only [FunLike.coe_add, Pi.add_apply, h1, h2, h3, h4, smul_add]⟩⟩

instance : Neg (PeriodicBourgainL1 α L s b m) :=
  ⟨fun u ↦ ⟨-u.toXsb, -u.toL2L1, fun k ↦ by
    filter_upwards [Lp.coeFn_neg (u.toL2L1 k), u.compat k,
      PeriodicXsb.fourier_neg u.toXsb k] with τ h1 h2 h3
    simp only [FunLike.coe_neg, Pi.neg_apply, h1, h2, h3, smul_neg]⟩⟩

instance : Sub (PeriodicBourgainL1 α L s b m) :=
  ⟨fun u v ↦ ⟨u.toXsb - v.toXsb, u.toL2L1 - v.toL2L1, fun k ↦ by
    filter_upwards [Lp.coeFn_sub (u.toL2L1 k) (v.toL2L1 k), u.compat k, v.compat k,
      PeriodicXsb.fourier_sub u.toXsb v.toXsb k] with τ h1 h2 h3 h4
    simp only [FunLike.coe_sub, Pi.sub_apply, h1, h2, h3, h4, smul_sub]⟩⟩

instance : SMul ℂ (PeriodicBourgainL1 α L s b m) :=
  ⟨fun c u ↦ ⟨c • u.toXsb, c • u.toL2L1, fun k ↦ by
    filter_upwards [Lp.coeFn_smul c (u.toL2L1 k), u.compat k,
      PeriodicXsb.fourier_smul c u.toXsb k] with τ h1 h2 h3
    simp only [FunLike.coe_smul, Pi.smul_apply, h1, h2, h3, smul_eq_mul, Complex.real_smul]; ring⟩⟩

instance : SMul ℕ (PeriodicBourgainL1 α L s b m) := ⟨fun n u ↦ (n : ℂ) • u⟩

instance : SMul ℤ (PeriodicBourgainL1 α L s b m) := ⟨fun n u ↦ (n : ℂ) • u⟩

@[simp] theorem toXsb_zero : (0 : PeriodicBourgainL1 α L s b m).toXsb = 0 := rfl

@[simp] theorem toXsb_add (u v : PeriodicBourgainL1 α L s b m) :
    (u + v).toXsb = u.toXsb + v.toXsb := rfl

@[simp] theorem toXsb_neg (u : PeriodicBourgainL1 α L s b m) :
    (-u).toXsb = -u.toXsb := rfl

@[simp] theorem toXsb_sub (u v : PeriodicBourgainL1 α L s b m) :
    (u - v).toXsb = u.toXsb - v.toXsb := rfl

@[simp] theorem toXsb_smul (c : ℂ) (u : PeriodicBourgainL1 α L s b m) :
    (c • u).toXsb = c • u.toXsb := rfl

instance : AddCommGroup (PeriodicBourgainL1 α L s b m) :=
  toXsb_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _) (fun _ _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)

instance : Module ℂ (PeriodicBourgainL1 α L s b m) :=
  toXsb_injective.module ℂ ⟨⟨toXsb, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Canonical linear embedding into the $\ell^1$-sum product Banach space. -/
def toPairLinear :
    PeriodicBourgainL1 α L s b m →ₗ[ℂ]
      WithLp 1 (PeriodicXsb α L s b × lp (fun _ : ℤ ↦ Lp ℂ 1 (volume : Measure ℝ)) 2) where
  toFun u := WithLp.toLp 1 (u.toXsb, u.toL2L1)
  map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem toPairLinear_injective :
    Function.Injective (toPairLinear (α := α) (L := L) (s := s) (b := b) (m := m)) :=
  fun _ _ h ↦ PeriodicBourgainL1.ext (congr_arg (fun p ↦ (WithLp.ofLp p).1) h)

instance : NormedAddCommGroup (PeriodicBourgainL1 α L s b m) :=
  NormedAddCommGroup.induced _ _ (toPairLinear (α := α) (L := L) (s := s) (b := b) (m := m))
    toPairLinear_injective

instance : NormedSpace ℂ (PeriodicBourgainL1 α L s b m) :=
  NormedSpace.induced ℂ _ _ (toPairLinear (α := α) (L := L) (s := s) (b := b) (m := m))

theorem norm_eq_add (u : PeriodicBourgainL1 α L s b m) : ‖u‖ = ‖u.toXsb‖ + ‖u.toL2L1‖ :=
  WithLp.prod_norm_eq_of_L1 (toPairLinear u)

theorem norm_toXsb_le (u : PeriodicBourgainL1 α L s b m) : ‖u.toXsb‖ ≤ ‖u‖ := by
  rw [norm_eq_add]; exact le_add_of_nonneg_right (norm_nonneg _)

theorem norm_toL2L1_le (u : PeriodicBourgainL1 α L s b m) : ‖u.toL2L1‖ ≤ ‖u‖ := by
  rw [norm_eq_add]; exact le_add_of_nonneg_left (norm_nonneg _)

instance : CompleteSpace (PeriodicBourgainL1 α L s b m) := by
  have hisom : Isometry (toPairLinear (α := α) (L := L) (s := s) (b := b) (m := m)) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  have hclosed : IsClosed (Set.range
      (toPairLinear (α := α) (L := L) (s := s) (b := b) (m := m))) := by
    refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
    choose v hv using hu
    have hx1 : Tendsto (fun n ↦ (WithLp.ofLp (u n)).1.toWeightedL2) atTop
        (𝓝 (WithLp.ofLp x).1.toWeightedL2) := by
      rw [Metric.tendsto_atTop] at hx ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hx ε hε
      refine ⟨N, fun n hn ↦ lt_of_le_of_lt ?_ (hN n hn)⟩
      rw [dist_eq_norm, dist_eq_norm, WithLp.prod_norm_eq_of_L1]
      exact le_add_of_nonneg_right (norm_nonneg _)
    obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hx1).exists_seq_tendsto_ae
    refine ⟨⟨(WithLp.ofLp x).1, (WithLp.ofLp x).2, fun k ↦ ?_⟩, rfl⟩
    have hφ_slice : ∀ᵐ τ : ℝ ∂volume,
        Tendsto (fun j ↦ (WithLp.ofLp (u (φ j))).1.fourier k τ) atTop
          (𝓝 ((WithLp.ofLp x).1.fourier k τ)) :=
      ((ae_spacetimeFreqMeasure_iff L _).1 hφ_ae k).mono fun τ hτ ↦
        (continuous_const_smul _).continuousAt.tendsto.comp hτ
    have hyk : Tendsto (fun j ↦ (WithLp.ofLp (u (φ j))).2 k) atTop (𝓝 ((WithLp.ofLp x).2 k)) := by
      rw [Metric.tendsto_atTop] at hx ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hx ε hε
      refine ⟨N, fun j hj ↦ lt_of_le_of_lt ?_ (hN (φ j) (hj.trans (hφ_mono.id_le j)))⟩
      have hle1 : ‖(WithLp.ofLp (u (φ j))).2 k - (WithLp.ofLp x).2 k‖ ≤
          ‖(WithLp.ofLp (u (φ j))).2 - (WithLp.ofLp x).2‖ :=
        lp.norm_apply_le_norm (by norm_num) ((WithLp.ofLp (u (φ j))).2 - (WithLp.ofLp x).2) k
      rw [dist_eq_norm, dist_eq_norm, WithLp.prod_norm_eq_of_L1]
      exact hle1.trans (le_add_of_nonneg_left (norm_nonneg _))
    obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hyk).exists_seq_tendsto_ae
    have hcompat_all : ∀ᵐ τ : ℝ ∂volume, ∀ j : ℕ,
        ((WithLp.ofLp (u (φ (ψ j)))).2 k : ℝ → ℂ) τ =
          (sobNormWeight L s k * m k τ : ℝ) • (WithLp.ofLp (u (φ (ψ j)))).1.fourier k τ :=
      ae_all_iff.2 fun j ↦ by rw [← hv (φ (ψ j))]; exact (v (φ (ψ j))).compat k
    filter_upwards [hφ_slice, hψ_ae, hcompat_all] with τ hτ1 hτ2 hτ3
    exact tendsto_nhds_unique hτ2 (by
      simp_rw [hτ3]
      exact ((continuous_const_smul _).continuousAt.tendsto.comp hτ1).comp hψ_mono.tendsto_atTop)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (hisom.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨v, rfl⟩ := hclosed.mem_of_tendsto hx (.of_forall fun n ↦ ⟨u n, rfl⟩)
  exact ⟨v, by simpa only [Metric.tendsto_atTop, Function.comp_apply, hisom.dist_eq] using hx⟩

/-- Zero-mean predicate: $\widetilde{u}(0, \tau) = 0$ a.e. -/
def HasZeroMean (u : PeriodicBourgainL1 α L s b m) : Prop := u.toXsb.HasZeroMean

@[simp] theorem hasZeroMean_iff (u : PeriodicBourgainL1 α L s b m) :
    HasZeroMean u ↔ u.fourier 0 =ᵐ[volume] 0 := Iff.rfl

/-- Reality predicate: $\widetilde{u}(-k, -\tau) = \overline{\widetilde{u}(k, \tau)}$ a.e. -/
def IsRealValued (u : PeriodicBourgainL1 α L s b m) : Prop := u.toXsb.IsRealValued

@[simp] theorem isRealValued_iff (u : PeriodicBourgainL1 α L s b m) :
    IsRealValued u ↔
      ∀ k : ℤ, (fun τ : ℝ ↦ u.fourier (-k) (-τ)) =ᵐ[volume] fun τ : ℝ ↦ star (u.fourier k τ) :=
  Iff.rfl

private theorem ofReal_two_pi_scale_rpow_sq (L : ℝ) :
    ENNReal.ofReal ((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) =
      ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ := by
  have h2pi : 0 < 2 * Real.pi * posScale L := by positivity [posScale_pos L]
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h2pi.le _) (by norm_num),
    ← Real.rpow_mul h2pi.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]

theorem periodicL2L1ENorm_fourier (hm : ∀ k τ, 0 ≤ m k τ) (u : PeriodicBourgainL1 α L s b m) :
    periodicL2L1ENorm L s m u.fourier = ENNReal.ofReal ‖u.toL2L1‖ := by
  have h2pi : 0 < 2 * Real.pi * posScale L := by positivity [posScale_pos L]
  have hpt (k : ℤ) (τ : ℝ) :
      ‖(((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight L s k * m k τ) : ℝ) •
          u.toXsb.fourier k τ‖ₑ =
        ENNReal.ofReal (sobNormWeight L s k * m k τ) * ‖u.fourier k τ‖ₑ := by
    rw [eNorm_smul]; unfold sobNormWeight
    rw [Real.eNorm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h2pi.le _)
      (scaledFreqWeight_nonneg L s k)) (hm k τ))]
  have hyk (k : ℤ) : ‖u.toL2L1 k‖ = (∫⁻ τ : ℝ,
      ENNReal.ofReal (sobNormWeight L s k * m k τ) * ‖u.fourier k τ‖ₑ).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (u.compat k),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
        ((Lp.aestronglyMeasurable (u.toL2L1 k)).congr (u.compat k)),
      ENNReal.toReal_one, show (1 / 1 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    simp_rw [ENNReal.rpow_one, hpt]
  have hfin (k : ℤ) :
      ∫⁻ τ : ℝ, ENNReal.ofReal (sobNormWeight L s k * m k τ) * ‖u.fourier k τ‖ₑ ≠ ⊤ := by
    have hne := Lp.eLpNorm_ne_top (u.toL2L1 k)
    rw [eLpNorm_congr_ae (u.compat k),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
        ((Lp.aestronglyMeasurable (u.toL2L1 k)).congr (u.compat k)),
      ENNReal.toReal_one, show (1 / 1 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hne
    simp_rw [ENNReal.rpow_one, hpt] at hne; exact hne
  have hsum : HasSum (fun k : ℤ ↦ ‖u.toL2L1 k‖ ^ 2) (‖u.toL2L1‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (p := 2) (by norm_num) u.toL2L1
  have hterm (k : ℤ) : ENNReal.ofReal (‖u.toL2L1 k‖ ^ 2) =
      ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
        (∫⁻ τ : ℝ, ENNReal.ofReal (scaledFreqWeight L s k * m k τ) *
          ‖u.fourier k τ‖ₑ) ^ (2 : ℝ) := by
    rw [hyk k, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin k),
      ← ENNReal.rpow_natCast, Nat.cast_ofNat]
    have hpull : ∫⁻ τ : ℝ, ENNReal.ofReal (sobNormWeight L s k * m k τ) * ‖u.fourier k τ‖ₑ =
        ENNReal.ofReal ((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ))) *
          ∫⁻ τ : ℝ, ENNReal.ofReal (scaledFreqWeight L s k * m k τ) * ‖u.fourier k τ‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun τ ↦ ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2pi.le _)]
      congr 2; unfold sobNormWeight; ring
    rw [hpull, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ofReal_two_pi_scale_rpow_sq]
  rw [periodicL2L1ENorm_def, ← ENNReal.tsum_mul_left]
  simp_rw [← hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

private theorem ofFun_toL2L1_mem (hm_cont : ∀ k : ℤ, Continuous (m k)) (hm_nn : ∀ k τ, 0 ≤ m k τ)
    {u : ℤ → ℝ → ℂ} (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hfin : periodicL2L1ENorm L s m u ≠ ⊤) :
    ∃ y : lp (fun _ : ℤ ↦ Lp ℂ 1 (volume : Measure ℝ)) 2,
      ∀ k : ℤ, (y k : ℝ → ℂ) =ᵐ[volume] fun τ ↦ (sobNormWeight L s k * m k τ : ℝ) • u k τ := by
  have h2pi : 0 < 2 * Real.pi * posScale L := by positivity [posScale_pos L]
  have hsum_ne_top : ∑' k : ℤ, (∫⁻ τ : ℝ,
      ENNReal.ofReal (scaledFreqWeight L s k * m k τ) * ‖u k τ‖ₑ) ^ (2 : ℝ) ≠ ⊤ := fun htop ↦
    hfin (by rw [periodicL2L1ENorm_def, htop,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 h2pi)).ne',
      ENNReal.top_rpow_of_pos (by norm_num)])
  have hterm_ne_top (k : ℤ) :
      ∫⁻ τ : ℝ, ENNReal.ofReal (scaledFreqWeight L s k * m k τ) * ‖u k τ‖ₑ ≠ ⊤ := fun htop ↦ by
    have hle := le_tsum (fun j : ℤ ↦ (∫⁻ τ : ℝ,
      ENNReal.ofReal (scaledFreqWeight L s j * m j τ) * ‖u j τ‖ₑ) ^ (2 : ℝ)) k
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hle
    exact hsum_ne_top (top_unique hle)
  have hpull (k : ℤ) : ∫⁻ τ : ℝ, ‖(sobNormWeight L s k * m k τ : ℝ) • u k τ‖ₑ =
      ENNReal.ofReal ((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ))) *
        ∫⁻ τ : ℝ, ENNReal.ofReal (scaledFreqWeight L s k * m k τ) * ‖u k τ‖ₑ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun τ ↦ ?_
    rw [eNorm_smul, Real.eNorm_of_nonneg (mul_nonneg (sobNormWeight_nonneg L s k) (hm_nn k τ)),
      ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2pi.le _)]
    congr 2; unfold sobNormWeight; ring
  have hmem1 (k : ℤ) : MemLp (fun τ : ℝ ↦ (sobNormWeight L s k * m k τ : ℝ) • u k τ) 1 volume := by
    have hm : AEStronglyMeasurable (fun τ : ℝ ↦ (sobNormWeight L s k * m k τ : ℝ) • u k τ) volume :=
      (continuous_const.mul (hm_cont k)).aestronglyMeasurable.smul (hu k)
    rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top hm]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div, inv_one, hpull k]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 (hterm_ne_top k))
  let f : ℤ → Lp ℂ 1 (volume : Measure ℝ) := fun k ↦ (hmem1 k).toLp _
  have hmem2 : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hnorm_sq (k : ℤ) : ENNReal.ofReal (‖f k‖ ^ 2) =
        ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
          (∫⁻ τ : ℝ, ENNReal.ofReal (scaledFreqWeight L s k * m k τ) * ‖u k τ‖ₑ) ^ (2 : ℝ) := by
      have hfk : ‖f k‖ = (ENNReal.ofReal ((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ))) *
          ∫⁻ τ : ℝ, ENNReal.ofReal (scaledFreqWeight L s k * m k τ) * ‖u k τ‖ₑ).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae (hmem1 k).coeFn_toLp,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
            (hmem1 k).aestronglyMeasurable]
        simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div, inv_one, hpull k]
      rw [hfk, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hterm_ne_top k)),
        ← ENNReal.rpow_natCast, Nat.cast_ofNat, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ofReal_two_pi_scale_rpow_sq]
    have htsum_ne_top : ∑' k : ℤ, ENNReal.ofReal (‖f k‖ ^ 2) ≠ ⊤ := by
      simp_rw [hnorm_sq, ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_ne_top
    exact (ENNReal.summable_toReal htsum_ne_top).congr fun k ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  exact ⟨⟨f, hmem2⟩, fun k ↦ (hmem1 k).coeFn_toLp⟩

/-- Construct an element of `PeriodicBourgainL1` from a raw measurable function. -/
def ofFun (hm_cont : ∀ k : ℤ, Continuous (m k)) (hm_nn : ∀ k τ, 0 ≤ m k τ)
    (u : ℤ → ℝ → ℂ) (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hxsb : periodicXsbENorm α L s b u ≠ ⊤) (hl2l1 : periodicL2L1ENorm L s m u ≠ ⊤) :
    PeriodicBourgainL1 α L s b m :=
  let hy := ofFun_toL2L1_mem hm_cont hm_nn hu hl2l1
  ⟨PeriodicXsb.ofFun u hu hxsb, hy.choose, fun k ↦ (hy.choose_spec k).trans
    ((PeriodicXsb.fourier_ofFun u hu hxsb k).symm.mono fun τ hτ ↦ by
      change (sobNormWeight L s k * m k τ : ℝ) • u k τ = _
      rw [hτ]; rfl)⟩

theorem fourier_ofFun (hm_cont : ∀ k : ℤ, Continuous (m k)) (hm_nn : ∀ k τ, 0 ≤ m k τ)
    (u : ℤ → ℝ → ℂ) (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hxsb : periodicXsbENorm α L s b u ≠ ⊤) (hl2l1 : periodicL2L1ENorm L s m u ≠ ⊤) (k : ℤ) :
    (ofFun (α := α) (L := L) (s := s) (b := b) hm_cont hm_nn u hu hxsb hl2l1).fourier k =ᵐ[volume]
      u k :=
  PeriodicXsb.fourier_ofFun u hu hxsb k

end PeriodicBourgainL1

/-- The periodic Bourgain Banach space
$Y^s_{\alpha, L} = X^{s, 1/2}_{\alpha, L} \cap \ell^2_k(\mathbb{Z}_L; L^1_\tau(\mathbb{R}))$. -/
abbrev PeriodicY (α L s : ℝ) := PeriodicBourgainL1 α L s (1 / 2) (fun _ _ ↦ 1)

/-- The auxiliary periodic Bourgain Banach space
$Z^s_{\alpha, L} = X^{s, -1/2}_{\alpha, L} \cap
\ell^2_k(\mathbb{Z}_L; L^1_{\langle\tau-\alpha(k/L)^3\rangle^{-1}})$. -/
abbrev PeriodicZ (α L s : ℝ) :=
  PeriodicBourgainL1 α L s (-(1 / 2)) (fun k τ ↦ (japBracket (airyMod α L k τ))⁻¹)

namespace PeriodicY

variable {α L s : ℝ}

theorem periodicXsbNorm_le_periodicYNorm (u : PeriodicY α L s) : ‖u.toXsb‖ ≤ ‖u‖ :=
  u.norm_toXsb_le

/-- The raw `periodicYENorm` of `u.fourier` equals `ENNReal.ofReal ‖u‖`. -/
theorem periodicYENorm_fourier (u : PeriodicY α L s) :
    periodicYENorm α L s u.fourier = ENNReal.ofReal ‖u‖ := by
  rw [periodicYENorm_def, PeriodicXsb.periodicXsbENorm_fourier u.toXsb,
    PeriodicBourgainL1.periodicL2L1ENorm_fourier (fun _ _ ↦ zero_le_one) u,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), u.norm_eq_add]

/-- Construct an element of `PeriodicY α L s` from a measurable raw function with finite
`periodicYENorm`. -/
def ofFun (u : ℤ → ℝ → ℂ) (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hfin : periodicYENorm α L s u ≠ ⊤) : PeriodicY α L s :=
  PeriodicBourgainL1.ofFun (fun _ ↦ continuous_const) (fun _ _ ↦ zero_le_one) u hu
    (ne_top_of_le_ne_top hfin (periodicXsbENorm_le_periodicYENorm α L s u))
    (ne_top_of_le_ne_top hfin (periodicL2L1ENorm_le_periodicYENorm α L s u))

theorem fourier_ofFun (u : ℤ → ℝ → ℂ) (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hfin : periodicYENorm α L s u ≠ ⊤) (k : ℤ) :
    (ofFun (α := α) (L := L) (s := s) u hu hfin).fourier k =ᵐ[volume] u k :=
  PeriodicBourgainL1.fourier_ofFun ..

theorem norm_ofFun (u : ℤ → ℝ → ℂ) (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hfin : periodicYENorm α L s u ≠ ⊤) :
    ‖ofFun (α := α) (L := L) (s := s) u hu hfin‖ = (periodicYENorm α L s u).toReal := by
  have h := periodicYENorm_fourier (ofFun (α := α) (L := L) (s := s) u hu hfin)
  rw [periodicYENorm_def, periodicXsbENorm_congr_ae α L s (1 / 2) (fourier_ofFun u hu hfin),
    periodicL2L1ENorm_congr_ae L s _ (fourier_ofFun u hu hfin), ← periodicYENorm_def] at h
  rw [h, ENNReal.toReal_ofReal (norm_nonneg _)]

/-! #### Continuous time-slice evaluation $Y^s_{\alpha, L} \hookrightarrow C_b(\mathbb{R}; H^s)$ -/

/-- For every $u \in Y^s_{\alpha, L}$ and mode $k \in \mathbb{Z}$, `u.fourier k` is integrable. -/
theorem integrable_fourier (u : PeriodicY α L s) (k : ℤ) : Integrable (u.fourier k) volume := by
  have h1 : Integrable (fun τ : ℝ ↦ sobNormWeight L s k • u.fourier k τ) volume :=
    (L1.integrable_coeFn (u.toL2L1 k)).congr
      ((u.compat k).mono fun τ hτ ↦ by simpa only [sobNormWeight, mul_one] using hτ)
  refine (h1.smul (sobNormWeight L s k)⁻¹).congr (.of_forall fun τ ↦ ?_)
  simp only [Pi.smul_apply, smul_smul, inv_mul_cancel₀ (sobNormWeight_pos L s k).ne', one_smul]

private theorem integral_norm_fourier_eq (u : PeriodicY α L s) (k : ℤ) :
    sobNormWeight L s k * ∫ τ : ℝ, ‖u.fourier k τ‖ = ‖u.toL2L1 k‖ := by
  have h1 := Lp.norm_def (u.toL2L1 k)
  rw [eLpNorm_congr_ae (u.compat k),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top
      ((Lp.aestronglyMeasurable (u.toL2L1 k)).congr (u.compat k)),
    ENNReal.toReal_one, show (1 / 1 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h1
  simp_rw [ENNReal.rpow_one] at h1
  rw [h1, ← integral_const_mul, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ ↦ mul_nonneg (sobNormWeight_nonneg L s k) (norm_nonneg _))
    ((u.integrable_fourier k).aestronglyMeasurable.norm.const_mul _)]
  congr 1; refine lintegral_congr fun τ ↦ ?_
  rw [ENNReal.ofReal_mul (sobNormWeight_nonneg L s k), ofReal_norm, mul_one, eNorm_smul]
  unfold sobNormWeight
  rw [Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity [posScale_pos L]) _)
    (scaledFreqWeight_nonneg L s k))]

/-- Time-slice Fourier coefficients
$\widehat{u(t)}(k) = (2\pi)^{-1} \int_{\mathbb{R}} e^{i t \tau} \widetilde{u}(k, \tau)\,d\tau$. -/
def evalTimeCoeff (u : PeriodicY α L s) (t : ℝ) (k : ℤ) : ℂ :=
  ((2 * Real.pi)⁻¹ : ℝ) * ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * u.fourier k τ

private theorem norm_cexp_I_mul_mul (t τ : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))‖ = 1 := by
  rw [show Complex.I * (t : ℂ) * (τ : ℂ) = ((t * τ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem norm_sobNormWeight_evalTimeCoeff_le (u : PeriodicY α L s) (t : ℝ) (k : ℤ) :
    sobNormWeight L s k * ‖evalTimeCoeff u t k‖ ≤ (2 * Real.pi)⁻¹ * ‖u.toL2L1 k‖ := by
  rw [evalTimeCoeff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
  have hint : ‖∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * u.fourier k τ‖ ≤
      ∫ τ : ℝ, ‖u.fourier k τ‖ :=
    (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun τ ↦ by
        dsimp only; rw [norm_mul, norm_cexp_I_mul_mul, one_mul]))
  calc sobNormWeight L s k * ((2 * Real.pi)⁻¹ * ‖∫ τ : ℝ, _‖)
      ≤ sobNormWeight L s k * ((2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖u.fourier k τ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint (by positivity))
          (sobNormWeight_nonneg L s k)
    _ = (2 * Real.pi)⁻¹ * (sobNormWeight L s k * ∫ τ : ℝ, ‖u.fourier k τ‖) := by ring
    _ = (2 * Real.pi)⁻¹ * ‖u.toL2L1 k‖ := by rw [integral_norm_fourier_eq]

/-- Time-slice evaluation `u.evalTimeAt t : PeriodicSobolev L s` for `u : PeriodicY α L s`. -/
def evalTimeAt (u : PeriodicY α L s) (t : ℝ) : PeriodicSobolev L s where
  coeff := evalTimeCoeff u t
  memℓ2 := by
    refine ((lp.memℓp u.toL2L1).const_smul (2 * Real.pi)⁻¹).mono' fun k ↦ ?_
    change ‖sobNormWeight L s k • evalTimeCoeff u t k‖ ≤ ‖(2 * Real.pi)⁻¹ • u.toL2L1 k‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sobNormWeight_nonneg L s k),
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
    exact norm_sobNormWeight_evalTimeCoeff_le u t k

theorem coeff_evalTimeAt (u : PeriodicY α L s) (t : ℝ) (k : ℤ) :
    (u.evalTimeAt t).coeff k =
      ((2 * Real.pi)⁻¹ : ℝ) *
        ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * u.fourier k τ := by rfl

/-- Uniform-in-time $H^s(\mathbb{T}_L)$ bound:
$\|u(t)\|_{H^s(\mathbb{T}_L)} \le (2\pi)^{-1} \|u\|_{Y^s_{\alpha, L}}$. -/
theorem norm_evalTimeAt_le (u : PeriodicY α L s) (t : ℝ) :
    ‖u.evalTimeAt t‖ ≤ (2 * Real.pi)⁻¹ * ‖u‖ := by
  have h1 : ‖u.evalTimeAt t‖ ≤ (2 * Real.pi)⁻¹ * ‖u.toL2L1‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow]
    have hsu : HasSum (fun k : ℤ ↦ (sobNormWeight L s k * ‖evalTimeCoeff u t k‖) ^ 2)
        (‖u.evalTimeAt t‖ ^ 2) := by
      have h := lp.hasSum_norm (p := 2) (by norm_num) (PeriodicSobolev.toℓ2 (u.evalTimeAt t))
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
      convert h using 2 with k
      simp only [PeriodicSobolev.toℓ2_apply, norm_smul]
      change (sobNormWeight L s k * ‖evalTimeCoeff u t k‖) ^ 2 =
        (‖sobNormWeight L s k‖ * ‖evalTimeCoeff u t k‖) ^ 2
      rw [Real.norm_of_nonneg (sobNormWeight_nonneg L s k)]
    have hsy : HasSum (fun k : ℤ ↦ ‖u.toL2L1 k‖ ^ 2) (‖u.toL2L1‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.hasSum_norm (p := 2) (by norm_num) u.toL2L1
    refine hasSum_le (fun k ↦ ?_) hsu (hsy.mul_left ((2 * Real.pi)⁻¹ ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sobNormWeight_nonneg L s k) (norm_nonneg _))
      (norm_sobNormWeight_evalTimeCoeff_le u t k) 2
  exact h1.trans (mul_le_mul_of_nonneg_left u.norm_toL2L1_le (by positivity))

private theorem integrable_cexp_mul_fourier (u : PeriodicY α L s) (t : ℝ) (k : ℤ) :
    Integrable (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * u.fourier k τ) volume :=
  (u.integrable_fourier k).norm.mono'
    ((by fun_prop : Continuous fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)))
      |>.aestronglyMeasurable.mul (u.toXsb.aestronglyMeasurable_fourier k))
    (.of_forall fun τ ↦ by rw [norm_mul, norm_cexp_I_mul_mul, one_mul])

/-- Time-slice evaluation as a continuous linear map $Y^s_{\alpha, L} \to H^s(\mathbb{T}_L)$. -/
def evalTimeAtCLM (t : ℝ) : PeriodicY α L s →L[ℂ] PeriodicSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.evalTimeAt t
      map_add' := fun u v ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [PeriodicSobolev.coeff_add, Pi.add_apply, coeff_evalTimeAt]
        have hcongr : (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
              (u + v).fourier k τ) =ᵐ[volume]
            fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
              (u.fourier k τ + v.fourier k τ) :=
          (PeriodicXsb.fourier_add u.toXsb v.toXsb k).mono fun τ hτ ↦ by
            change Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * (u + v).toXsb.fourier k τ = _
            rw [PeriodicBourgainL1.toXsb_add, hτ]
        rw [integral_congr_ae hcongr]
        simp_rw [mul_add]
        rw [integral_add (integrable_cexp_mul_fourier u t k) (integrable_cexp_mul_fourier v t k),
          mul_add])
      map_smul' := fun c u ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          coeff_evalTimeAt]
        have hcongr : (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
              (c • u).fourier k τ) =ᵐ[volume]
            fun τ : ℝ ↦ c * (Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * u.fourier k τ) :=
          (PeriodicXsb.fourier_smul c u.toXsb k).mono fun τ hτ ↦ by
            dsimp only [PeriodicBourgainL1.fourier]
            rw [PeriodicBourgainL1.toXsb_smul, hτ]; ring
        rw [integral_congr_ae hcongr, integral_const_mul]; ring) }
    (2 * Real.pi)⁻¹ fun u ↦ norm_evalTimeAt_le u t

theorem evalTimeAtCLM_apply (t : ℝ) (u : PeriodicY α L s) :
    evalTimeAtCLM t u = u.evalTimeAt t := by rfl

/-- Continuity of the trajectory $t \mapsto u(t) \in H^s(\mathbb{T}_L)$ for every
$u \in Y^s_{\alpha, L}$. -/
theorem continuous_evalTimeAt (u : PeriodicY α L s) : Continuous u.evalTimeAt := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff']
  have hdiff_sq (t : ℝ) : ‖u.evalTimeAt t - u.evalTimeAt t₀‖ ^ 2 =
      ∑' k : ℤ, (sobNormWeight L s k * ‖evalTimeCoeff u t k - evalTimeCoeff u t₀ k‖) ^ 2 := by
    have h := lp.hasSum_norm (p := 2) (by norm_num)
      (PeriodicSobolev.toℓ2 (u.evalTimeAt t - u.evalTimeAt t₀))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    have hnorm : ‖PeriodicSobolev.toℓ2 (u.evalTimeAt t - u.evalTimeAt t₀)‖ =
        ‖u.evalTimeAt t - u.evalTimeAt t₀‖ := rfl
    rw [← hnorm, ← h.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [PeriodicSobolev.toℓ2_apply, PeriodicSobolev.coeff_sub, Pi.sub_apply, norm_smul]
    change (‖sobNormWeight L s k‖ * ‖evalTimeCoeff u t k - evalTimeCoeff u t₀ k‖) ^ 2 =
      (sobNormWeight L s k * ‖evalTimeCoeff u t k - evalTimeCoeff u t₀ k‖) ^ 2
    rw [Real.norm_of_nonneg (sobNormWeight_nonneg L s k)]
  have hmode (k : ℤ) : Tendsto (fun t : ℝ ↦
      (sobNormWeight L s k * ‖evalTimeCoeff u t k - evalTimeCoeff u t₀ k‖) ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    have hint_t : Tendsto (fun t : ℝ ↦
        ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * u.fourier k τ)
        (𝓝 t₀)
        (𝓝 (∫ τ : ℝ, Complex.exp (Complex.I * (t₀ : ℂ) * (τ : ℂ)) * u.fourier k τ)) :=
      tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖u.fourier k τ‖)
        (.of_forall fun t ↦ (by fun_prop : Continuous fun τ : ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ))).aestronglyMeasurable.mul
          (u.toXsb.aestronglyMeasurable_fourier k))
        (.of_forall fun t ↦ .of_forall fun τ ↦ by rw [norm_mul, norm_cexp_I_mul_mul, one_mul])
        (u.integrable_fourier k).norm
        (.of_forall fun τ ↦ (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * u.fourier k τ).continuousAt.tendsto)
    have hcoeff : Tendsto (fun t : ℝ ↦ evalTimeCoeff u t k) (𝓝 t₀) (𝓝 (evalTimeCoeff u t₀ k)) :=
      tendsto_const_nhds.mul hint_t
    have hsub : Tendsto (fun t : ℝ ↦ ‖evalTimeCoeff u t k - evalTimeCoeff u t₀ k‖)
        (𝓝 t₀) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        (hcoeff.sub (tendsto_const_nhds (x := evalTimeCoeff u t₀ k))).norm
    simpa only [mul_zero, zero_pow two_ne_zero] using (tendsto_const_nhds.mul hsub).pow 2
  have hbound : Summable (fun k : ℤ ↦ ((Real.pi)⁻¹ * ‖u.toL2L1 k‖) ^ 2) := by
    have hsy : Summable (fun k : ℤ ↦ ‖u.toL2L1 k‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.hasSum_norm (p := 2) (by norm_num) u.toL2L1).summable
    simpa only [mul_pow] using hsy.mul_left ((Real.pi)⁻¹ ^ 2)
  have hdom (k : ℤ) (t : ℝ) :
      ‖(sobNormWeight L s k * ‖evalTimeCoeff u t k - evalTimeCoeff u t₀ k‖) ^ 2‖ ≤
        ((Real.pi)⁻¹ * ‖u.toL2L1 k‖) ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (mul_nonneg (sobNormWeight_nonneg L s k) (norm_nonneg _)) ?_ 2
    calc sobNormWeight L s k * ‖evalTimeCoeff u t k - evalTimeCoeff u t₀ k‖
        ≤ sobNormWeight L s k * (‖evalTimeCoeff u t k‖ + ‖evalTimeCoeff u t₀ k‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sobNormWeight_nonneg L s k)
      _ = sobNormWeight L s k * ‖evalTimeCoeff u t k‖ +
            sobNormWeight L s k * ‖evalTimeCoeff u t₀ k‖ := mul_add ..
      _ ≤ (2 * Real.pi)⁻¹ * ‖u.toL2L1 k‖ + (2 * Real.pi)⁻¹ * ‖u.toL2L1 k‖ :=
          add_le_add (norm_sobNormWeight_evalTimeCoeff_le u t k)
            (norm_sobNormWeight_evalTimeCoeff_le u t₀ k)
      _ = (Real.pi)⁻¹ * ‖u.toL2L1 k‖ := by ring
  have htsum_tendsto :
      Tendsto (fun t : ℝ ↦ ‖u.evalTimeAt t - u.evalTimeAt t₀‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    simp_rw [hdiff_sq]
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence hbound hmode (.of_forall fun t k ↦ hdom k t)
  intro ε hε
  filter_upwards [htsum_tendsto.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with t ht
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le ht

theorem hasZeroMean_evalTimeAt {u : PeriodicY α L s} (hu : u.HasZeroMean) (t : ℝ) :
    (u.evalTimeAt t).HasZeroMean := by
  rw [PeriodicSobolev.hasZeroMean_iff, coeff_evalTimeAt]
  have hz : (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * u.fourier 0 τ) =ᵐ[volume]
      fun _ ↦ 0 := hu.mono fun τ hτ ↦ by
    change Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * u.toXsb.fourier 0 τ = 0
    rw [hτ]; simp
  rw [integral_congr_ae hz, integral_zero, mul_zero]

theorem isRealValued_evalTimeAt {u : PeriodicY α L s} (hu : u.IsRealValued) (t : ℝ) :
    (u.evalTimeAt t).IsRealValued := by
  rw [PeriodicSobolev.isRealValued_iff]; intro k
  rw [coeff_evalTimeAt, coeff_evalTimeAt, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← integral_neg_eq_self]
  congr 1; rw [← integral_conj]
  refine integral_congr_ae ((hu k).mono fun τ hτ ↦ ?_)
  dsimp only at hτ
  change Complex.exp (Complex.I * (t : ℂ) * ((-τ : ℝ) : ℂ)) * u.toXsb.fourier (-k) (-τ) =
    (starRingEnd ℂ) (Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * u.toXsb.fourier k τ)
  rw [hτ]
  simp only [Complex.star_def, map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg]
  congr 2; ring

end PeriodicY

namespace PeriodicZ

variable {α L s : ℝ}

theorem periodicXsbNorm_le_periodicZNorm (g : PeriodicZ α L s) : ‖g.toXsb‖ ≤ ‖g‖ :=
  g.norm_toXsb_le

/-- The raw `periodicZENorm` of `g.fourier` equals `ENNReal.ofReal ‖g‖`. -/
theorem periodicZENorm_fourier (g : PeriodicZ α L s) :
    periodicZENorm α L s g.fourier = ENNReal.ofReal ‖g‖ := by
  rw [periodicZENorm_def, PeriodicXsb.periodicXsbENorm_fourier g.toXsb,
    PeriodicBourgainL1.periodicL2L1ENorm_fourier
      (fun k τ ↦ inv_nonneg.2 (japBracket_nonneg _)) g,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), g.norm_eq_add]

/-- Construct an element of `PeriodicZ α L s` from a measurable raw function with finite
`periodicZENorm`. -/
def ofFun (u : ℤ → ℝ → ℂ) (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hfin : periodicZENorm α L s u ≠ ⊤) : PeriodicZ α L s :=
  PeriodicBourgainL1.ofFun
    (fun k ↦ (continuous_japBracket.comp (continuous_airyMod α L k)).inv₀
      fun _ ↦ (japBracket_pos _).ne')
    (fun _ _ ↦ inv_nonneg.2 (japBracket_nonneg _)) u hu
    (ne_top_of_le_ne_top hfin (periodicXsbENorm_le_periodicZENorm α L s u))
    (ne_top_of_le_ne_top hfin le_add_self)

theorem fourier_ofFun (u : ℤ → ℝ → ℂ) (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hfin : periodicZENorm α L s u ≠ ⊤) (k : ℤ) :
    (ofFun (α := α) (L := L) (s := s) u hu hfin).fourier k =ᵐ[volume] u k :=
  PeriodicBourgainL1.fourier_ofFun ..

theorem norm_ofFun (u : ℤ → ℝ → ℂ) (hu : ∀ k : ℤ, AEStronglyMeasurable (u k) volume)
    (hfin : periodicZENorm α L s u ≠ ⊤) :
    ‖ofFun (α := α) (L := L) (s := s) u hu hfin‖ = (periodicZENorm α L s u).toReal := by
  have h := periodicZENorm_fourier (ofFun (α := α) (L := L) (s := s) u hu hfin)
  rw [periodicZENorm_def, periodicXsbENorm_congr_ae α L s (-(1 / 2)) (fourier_ofFun u hu hfin),
    periodicL2L1ENorm_congr_ae L s _ (fourier_ofFun u hu hfin), ← periodicZENorm_def] at h
  rw [h, ENNReal.toReal_ofReal (norm_nonneg _)]

end PeriodicZ

end MeasureTheory
