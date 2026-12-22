module

public import PaperLib.Analysis.Sobolev.WkpReflexive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Sobolev
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Embedding
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.IntervalIndicator
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Invariant
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.RadonNikodym
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Channel Strip Sobolev and Uniformly Local Spaces

Canonical Sobolev and uniformly-local Sobolev spaces on the 2D infinite channel strip
`S = ℝ × (-1, 1) ⊆ EuclideanSpace ℝ (Fin 2)`, built on `TauCeti.Wkp`, `TauCeti.W1p`, and `Lp`.

## Main declarations

* `channelStrip`, `channelSlice`, `channelBox`, `horizShift`: the strip `ℝ × (-1, 1)`, finite
  slices `(a, b) × (-1, 1)`, symmetric boxes `(-L, L) × (-1, 1)`, and horizontal shift vectors.
* `wkpTranslateLIE`, `translateXWkp`, `translateXSlice`: horizontal translation linear isometric
  equivalences on `W^{m,2}(S)` and `W^{m,2}(S_{a,b})`.
* `IsInLocalWkp`, `sliceWkp`, `uniformLocalSubmodule`, `UniformLocalSobolev`,
  `UniformLocalSobolevVec`: local `H^m` membership and the Banach spaces `𝕏^m(S)` with `sliceL`,
  `lowerOrderL`, `ofWkpL`, and horizontal translation `translateX`.
* `tsum_norm_sq_intSlice`, `tsum_norm_sq_tripleSlice`, `cutoffXFn`, `cutoffX`,
  `exists_subseq_tendsto_toWeakSpace_channelBox`: integer/triple-slice `ℓ²` identities, smooth
  horizontal cutoff truncation `cutoffX`, and diagonal slice weak compactness.

## References

* Giovanni P. Galdi, Filippo Gazzola, Mikhail V. Korobkov, Xiao Ren, Gianmarco Sperone, *On the
  uniqueness and structural stability of Couette-Poiseuille flow in a channel for arbitrary
  values of the flux*, arXiv:2602.16460 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE.ChannelStokes

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Channel Domains -/

section ChannelDomains

/-- The infinite two-dimensional channel strip `S = ℝ × (-1, 1) ⊆ EuclideanSpace ℝ (Fin 2)`. -/
def channelStrip : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p : EuclideanSpace ℝ (Fin 2) | -1 < p 1 ∧ p 1 < 1},
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)⟩

/-- The finite horizontal channel slice `S_{a,b} = (a, b) × (-1, 1) ⊆ S`. -/
def channelSlice (a b : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p : EuclideanSpace ℝ (Fin 2) | a < p 0 ∧ p 0 < b ∧ -1 < p 1 ∧ p 1 < 1},
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
        channelStrip.isOpen)⟩

/-- The symmetric horizontal channel box `S_{-L, L} = (-L, L) × (-1, 1)`. -/
abbrev channelBox (L : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  channelSlice (-L) L

@[simp] theorem mem_channelStrip_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ channelStrip ↔ -1 < p 1 ∧ p 1 < 1 := by rfl

@[simp] theorem mem_channelSlice_iff {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ channelSlice a b ↔ a < p 0 ∧ p 0 < b ∧ -1 < p 1 ∧ p 1 < 1 := by rfl

theorem channelSlice_le_channelStrip (a b : ℝ) : channelSlice a b ≤ channelStrip :=
  fun _ hp ↦ hp.2.2

theorem channelSlice_subset_channelStrip (a b : ℝ) :
    (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) ⊆ channelStrip :=
  channelSlice_le_channelStrip a b

theorem channelSlice_mono {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    channelSlice a₁ b₁ ≤ channelSlice a₂ b₂ :=
  fun _ hp ↦ ⟨lt_of_le_of_lt ha hp.1, lt_of_lt_of_le hp.2.1 hb, hp.2.2⟩

theorem measurableSet_channelStrip :
    MeasurableSet (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) :=
  channelStrip.isOpen.measurableSet

theorem measurableSet_channelSlice (a b : ℝ) :
    MeasurableSet (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) :=
  (channelSlice a b).isOpen.measurableSet

/-- A channel slice `(a, b) × (-1, 1)` is nonempty whenever `a < b`. -/
theorem nonempty_channelSlice {a b : ℝ} (hab : a < b) :
    (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![(a + b) / 2, 0],
    ⟨by change a < (a + b) / 2; linarith, by change (a + b) / 2 < b; linarith,
     by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num⟩⟩

theorem coe_channelSlice_eq_empty {a b : ℝ} (hab : b ≤ a) :
    (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
  ext p; simp only [SetLike.mem_coe, mem_channelSlice_iff, mem_empty_iff_false, iff_false]
  rintro ⟨h₁, h₂, -, -⟩; linarith

theorem convex_channelStrip :
    Convex ℝ (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) :=
  (convex_Ioo (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap

theorem convex_channelSlice (a b : ℝ) :
    Convex ℝ (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) := by
  have heq : (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) =
      ((EuclideanSpace.proj (0 : Fin 2)).toLinearMap ⁻¹' Ioo a b) ∩ channelStrip := by
    ext p; simp [mem_channelSlice_iff, mem_channelStrip_iff, and_assoc]
  rw [heq]; exact ((convex_Ioo a b).linear_preimage _).inter convex_channelStrip

theorem isBounded_channelSlice (a b : ℝ) :
    IsBounded (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨max |a| |b| + 2, fun p hp ↦ ?_⟩
  simp only [SetLike.mem_coe, mem_channelSlice_iff] at hp
  rw [mem_closedBall_zero_iff]
  have hM : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have hp0 : |p 0| ≤ max |a| |b| := abs_le.2 ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hp.1],
    by linarith [le_abs_self b, le_max_right |a| |b|, hp.2.1]⟩
  have hp1 : |p 1| ≤ 1 := abs_le.2 ⟨hp.2.2.1.le, hp.2.2.2.le⟩
  have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have h0 : (p 0) ^ 2 ≤ (max |a| |b|) ^ 2 := by
    rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hM).2 hp0
  have h1 : (p 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 1)]
  nlinarith [norm_nonneg p]

private theorem volume_preimage_pi {s₀ s₁ : Set ℝ} (hs₀ : MeasurableSet s₀)
    (hs₁ : MeasurableSet s₁) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ s₀ ∧ p 1 ∈ s₁} = volume s₀ * volume s₁ := by
  have hpre : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ s₀ ∧ p 1 ∈ s₁} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (Set.univ.pi ![s₀, s₁]) := by
    ext p; simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> assumption).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi, Fin.prod_univ_two]; rfl

/-- Lebesgue measure of the channel slice `(a, b) × (-1, 1)` for `a ≤ b`. -/
theorem volume_channelSlice {a b : ℝ} (hab : a ≤ b) :
    volume (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) = ENNReal.ofReal (2 * (b - a)) := by
  have hset : (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) =
      {p | p 0 ∈ Ioo a b ∧ p 1 ∈ Ioo (-1 : ℝ) 1} := by
    ext p; simp [mem_channelSlice_iff, and_assoc]
  rw [hset, volume_preimage_pi measurableSet_Ioo measurableSet_Ioo, Real.volume_Ioo,
    Real.volume_Ioo, ← ENNReal.ofReal_mul (sub_nonneg.2 hab)]; ring_nf

theorem volume_channelSlice_ne_zero {a b : ℝ} (hab : a < b) :
    volume (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 := by
  rw [volume_channelSlice hab.le, ne_eq, ENNReal.ofReal_eq_zero]; linarith

private theorem isFiniteMeasure_channelSlice (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
  isFiniteMeasure_restrict.2 (isBounded_channelSlice a b).measure_lt_top.ne

theorem iUnion_channelBox_eq_channelStrip :
    (⋃ n : ℕ, (channelBox (n + 1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)))) = channelStrip := by
  ext p; simp only [mem_iUnion, SetLike.mem_coe, mem_channelSlice_iff, mem_channelStrip_iff]
  refine ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt |p 0|
  exact ⟨n, by linarith [neg_abs_le (p 0)], by linarith [le_abs_self (p 0)], h⟩

theorem iUnion_halfInt_unitSlice_eq_channelStrip :
    (⋃ n : ℤ, (channelSlice (((n : ℝ) - 1) / 2) ((((n : ℝ) - 1) / 2) + 1) :
      Set (EuclideanSpace ℝ (Fin 2)))) = channelStrip := by
  ext p; simp only [mem_iUnion, SetLike.mem_coe, mem_channelSlice_iff, mem_channelStrip_iff]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦
    ⟨⌊2 * p 0⌋, by linarith [Int.floor_le (2 * p 0)],
      by linarith [Int.lt_floor_add_one (2 * p 0)], h⟩⟩

/-- Horizontal shift vector `(s, 0) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def horizShift (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, 0]

@[simp] theorem horizShift_apply_zero (s : ℝ) : horizShift s 0 = s := by rfl

@[simp] theorem horizShift_apply_one (s : ℝ) : horizShift s 1 = 0 := by rfl

@[simp] theorem horizShift_zero : horizShift 0 = 0 := by ext i; fin_cases i <;> simp [horizShift]

@[simp] theorem horizShift_add (s t : ℝ) : horizShift (s + t) = horizShift s + horizShift t := by
  ext i; fin_cases i <;> simp [horizShift]

@[simp] theorem horizShift_neg (s : ℝ) : horizShift (-s) = -horizShift s := by
  ext i; fin_cases i <;> simp [horizShift]

theorem preimage_add_horizShift_channelStrip (s : ℝ) :
    (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) =
      (· + horizShift s) ⁻¹' (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext p; simp [mem_channelStrip_iff]

theorem preimage_add_horizShift_channelSlice (s a b : ℝ) :
    (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) =
      (· + horizShift s) ⁻¹' (channelSlice (a + s) (b + s) : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext p; simp only [SetLike.mem_coe, mem_channelSlice_iff, mem_preimage, PiLp.add_apply,
    horizShift_apply_zero, horizShift_apply_one, add_zero]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨by linarith, by linarith, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨by linarith, by linarith, h₃⟩⟩

private theorem mpAddRight {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2)} (hUV : (U : Set _) = (· + h) ⁻¹' (V : Set _)) :
    MeasurePreserving (· + h) (volume.restrict (U : Set _)) (volume.restrict (V : Set _)) :=
  hUV ▸ (measurePreserving_add_right volume h).restrict_preimage V.isOpen.measurableSet

end ChannelDomains

/-! ### Section 2: General Translation Isometry on `Wkp` -/

section WkpTranslation

private structure WkpTranslated {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2)} (hUV : (U : Set _) = (· + h) ⁻¹' (V : Set _))
    (k : ℕ) (u : Wkp volume V 2 (k + 1)) where
  element : Wkp volume U 2 (k + 1)
  value_ae : (Wkp.value (k + 1) element : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict U]
    fun x ↦ Wkp.value (k + 1) u (x + h)
  grad_ae : (Wkp.iteratedGradient k element : EuclideanSpace ℝ (Fin 2) → _) =ᵐ[volume.restrict U]
    fun x ↦ Wkp.iteratedGradient k u (x + h)
  norm_le : ‖element‖ ≤ ‖u‖

private def wkpTranslated {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2)} (hUV : (U : Set _) = (· + h) ⁻¹' (V : Set _)) :
    (k : ℕ) → (u : Wkp volume V 2 (k + 1)) → WkpTranslated hUV k u
  | 0, u =>
      have hmaps : MapsTo (· + h) U V := fun x hx ↦ by rwa [hUV] at hx
      let el : Wkp volume U 2 1 := W1p.translate hmaps u
      { element := el
        value_ae := by
          change (Wkp.value 1 el : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict U]
            fun x ↦ Wkp.value 1 u (x + h)
          rw [Wkp.value_one, Wkp.value_one]; exact W1p.value_translate_ae hmaps u
        grad_ae := by
          rw [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero]
          exact W1p.gradient_translate_ae hmaps u
        norm_le := by
          have hv : ‖W1p.value el‖ = ‖W1p.value u‖ := by
            have h1 := Lp.ext ((W1p.value_translate_ae hmaps u).trans
              (Lp.coeFn_compMeasurePreserving (W1p.value u) (mpAddRight hUV)).symm)
            rw [h1]; exact Lp.norm_compMeasurePreserving (W1p.value u) (mpAddRight hUV)
          have hg : ‖W1p.gradient el‖ = ‖W1p.gradient u‖ := by
            have h1 := Lp.ext ((W1p.gradient_translate_ae hmaps u).trans
              (Lp.coeFn_compMeasurePreserving (W1p.gradient u) (mpAddRight hUV)).symm)
            rw [h1]; exact Lp.norm_compMeasurePreserving (W1p.gradient u) (mpAddRight hUV)
          have h1 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 el
          have h2 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 u
          rw [Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero] at h1 h2
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h1, h2, hv, hg]) }
  | k + 1, u =>
      let prev := wkpTranslated hUV k (Wkp.lowerOrder (k + 1) u)
      let D := Lp.compMeasurePreserving (· + h) (mpAddRight hUV) (Wkp.iteratedGradient (k + 1) u)
      have hweak : HasWeakFDerivOn volume U (Wkp.iteratedGradient k prev.element) D :=
        (((Wkp.hasWeakFDerivOn_iteratedGradient k u).comp_add_right
          fun x hx ↦ by rwa [hUV] at hx).congr_ae prev.grad_ae.symm).congr_ae_deriv
          (Lp.coeFn_compMeasurePreserving _ _).symm
      { element := Wkp.mk k prev.element D hweak
        value_ae := by rw [Wkp.value_mk, Wkp.value_succ (k + 1) u]; exact prev.value_ae
        grad_ae := by rw [Wkp.iteratedGradient_mk]; exact Lp.coeFn_compMeasurePreserving _ _
        norm_le := by
          have h1 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k
            (Wkp.mk k prev.element D hweak)
          have h2 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k u
          rw [Wkp.lowerOrder_mk, Wkp.iteratedGradient_mk] at h1
          have hD : ‖D‖ = ‖Wkp.iteratedGradient (k + 1) u‖ :=
            Lp.norm_compMeasurePreserving _ (mpAddRight hUV)
          have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 prev.norm_le
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h1, h2, hD]; linarith) }

private def wkpTranslateFun {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2)} (hUV : (U : Set _) = (· + h) ⁻¹' (V : Set _)) :
    (m : ℕ) → Wkp volume V 2 m → Wkp volume U 2 m
  | 0, u => Lp.compMeasurePreserving (· + h) (mpAddRight hUV) u
  | k + 1, u => (wkpTranslated hUV k u).element

private theorem value_wkpTranslateFun_ae {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2)} (hUV : (U : Set _) = (· + h) ⁻¹' (V : Set _))
    (m : ℕ) (u : Wkp volume V 2 m) :
    (Wkp.value m (wkpTranslateFun hUV m u) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict U]
      fun x ↦ Wkp.value m u (x + h) := by
  cases m with
  | zero =>
      rw [Wkp.value_zero, Wkp.value_zero]; exact Lp.coeFn_compMeasurePreserving u (mpAddRight hUV)
  | succ k => exact (wkpTranslated hUV k u).value_ae

private theorem norm_wkpTranslateFun_le {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2)} (hUV : (U : Set _) = (· + h) ⁻¹' (V : Set _))
    (m : ℕ) (u : Wkp volume V 2 m) : ‖wkpTranslateFun hUV m u‖ ≤ ‖u‖ := by
  cases m with
  | zero => exact (Lp.norm_compMeasurePreserving u (mpAddRight hUV)).le
  | succ k => exact (wkpTranslated hUV k u).norm_le

private theorem preimage_add_neg_of_eq {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2)} (hUV : (U : Set _) = (· + h) ⁻¹' (V : Set _)) :
    (V : Set _) = (· + (-h)) ⁻¹' (U : Set _) := by
  ext y; rw [mem_preimage, hUV, mem_preimage, neg_add_cancel_right]

/-- Translation by `h` between open sets `U = (· + h) ⁻¹' V` as a linear isometric equivalence
`W^{m,2}(V) ≃ₗᵢ[ℝ] W^{m,2}(U)` sending `u` to `x ↦ u (x + h)`. -/
def wkpTranslateLIE {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2)} (hUV : (U : Set _) = (· + h) ⁻¹' (V : Set _))
    (m : ℕ) : Wkp volume V 2 m ≃ₗᵢ[ℝ] Wkp volume U 2 m := by
  have hVU := preimage_add_neg_of_eq hUV
  have hleft (u : Wkp volume V 2 m) : wkpTranslateFun hVU m (wkpTranslateFun hUV m u) = u := by
    apply Wkp.ext m; apply Lp.ext
    filter_upwards [value_wkpTranslateFun_ae hVU m _,
      (mpAddRight hVU).quasiMeasurePreserving.ae (value_wkpTranslateFun_ae hUV m u)] with x h1 h2
    rw [h1, h2, neg_add_cancel_right]
  exact
    { toFun := wkpTranslateFun hUV m, invFun := wkpTranslateFun hVU m, left_inv := hleft
      right_inv := fun u ↦ by
        apply Wkp.ext m; apply Lp.ext
        filter_upwards [value_wkpTranslateFun_ae hUV m _,
          (mpAddRight hUV).quasiMeasurePreserving.ae (value_wkpTranslateFun_ae hVU m u)]
          with x h1 h2; rw [h1, h2, add_neg_cancel_right]
      map_add' := fun u v ↦ by
        apply Wkp.ext m; apply Lp.ext
        filter_upwards [value_wkpTranslateFun_ae hUV m (u + v),
          Lp.coeFn_add (Wkp.value m (wkpTranslateFun hUV m u))
            (Wkp.value m (wkpTranslateFun hUV m v)),
          value_wkpTranslateFun_ae hUV m u, value_wkpTranslateFun_ae hUV m v,
          (mpAddRight hUV).quasiMeasurePreserving.ae (Lp.coeFn_add (Wkp.value m u) (Wkp.value m v))]
          with x h1 h2 h3 h4 h5
        rw [Wkp.value_add, h2, Pi.add_apply, h3, h4, h1, Wkp.value_add, h5, Pi.add_apply]
      map_smul' := fun c u ↦ by
        apply Wkp.ext m; apply Lp.ext
        filter_upwards [value_wkpTranslateFun_ae hUV m (c • u),
          Lp.coeFn_smul c (Wkp.value m (wkpTranslateFun hUV m u)),
          value_wkpTranslateFun_ae hUV m u,
          (mpAddRight hUV).quasiMeasurePreserving.ae (Lp.coeFn_smul c (Wkp.value m u))]
          with x h1 h2 h3 h4
        simp only [RingHom.id_apply, Wkp.value_smul] at h1 ⊢
        rw [h2, Pi.smul_apply, h3, h1, h4, Pi.smul_apply]
      norm_map' := fun u ↦ le_antisymm (norm_wkpTranslateFun_le hUV m u) (by
        have h := norm_wkpTranslateFun_le hVU m (wkpTranslateFun hUV m u); rwa [hleft u] at h) }

theorem value_wkpTranslateLIE_ae {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2)} (hUV : (U : Set _) = (· + h) ⁻¹' (V : Set _))
    (m : ℕ) (u : Wkp volume V 2 m) :
    (Wkp.value m (wkpTranslateLIE hUV m u) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict U]
      fun x ↦ Wkp.value m u (x + h) := value_wkpTranslateFun_ae hUV m u

theorem iteratedGradient_wkpTranslateLIE_ae {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2)} (hUV : (U : Set _) = (· + h) ⁻¹' (V : Set _))
    (k : ℕ) (u : Wkp volume V 2 (k + 1)) :
    (Wkp.iteratedGradient k (wkpTranslateLIE hUV (k + 1) u) :
        EuclideanSpace ℝ (Fin 2) → _) =ᵐ[volume.restrict U]
      fun x ↦ Wkp.iteratedGradient k u (x + h) := (wkpTranslated hUV k u).grad_ae

/-- Horizontal translation by `s` on `H^m(S)` as a linear isometric equivalence. -/
def translateXWkp (s : ℝ) (m : ℕ) :
    Wkp volume channelStrip 2 m ≃ₗᵢ[ℝ] Wkp volume channelStrip 2 m :=
  wkpTranslateLIE (preimage_add_horizShift_channelStrip s) m

/-- Horizontal translation between shifted slices `H^m(S_{a+s, b+s}) ≃ₗᵢ[ℝ] H^m(S_{a, b})`. -/
def translateXSlice (s a b : ℝ) (m : ℕ) :
    Wkp volume (channelSlice (a + s) (b + s)) 2 m ≃ₗᵢ[ℝ] Wkp volume (channelSlice a b) 2 m :=
  wkpTranslateLIE (preimage_add_horizShift_channelSlice s a b) m

theorem value_translateXWkp_ae (s : ℝ) (m : ℕ) (u : Wkp volume channelStrip 2 m) :
    (Wkp.value m (translateXWkp s m u) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict channelStrip] fun x ↦ Wkp.value m u (x + horizShift s) :=
  value_wkpTranslateLIE_ae (preimage_add_horizShift_channelStrip s) m u

theorem value_translateXSlice_ae (s a b : ℝ) (m : ℕ)
    (u : Wkp volume (channelSlice (a + s) (b + s)) 2 m) :
    (Wkp.value m (translateXSlice s a b m u) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b)] fun x ↦ Wkp.value m u (x + horizShift s) :=
  value_wkpTranslateLIE_ae (preimage_add_horizShift_channelSlice s a b) m u

end WkpTranslation

/-! ### Section 3: Local `H^m` Membership and Uniformly Local Sobolev Spaces `𝕏^m(S)` -/

section UniformLocalSobolevSpace

/-- A function `u : EuclideanSpace ℝ (Fin 2) → ℝ` lies locally in `H^m` on the channel strip if
every finite horizontal slice `S_{a,b}` (`a < b`) admits a `W^{m,2}(S_{a,b})` representative. -/
def IsInLocalWkp (m : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∃ w : Wkp volume (channelSlice a b) 2 m,
    (Wkp.value m w : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))] u

theorem isInLocalWkp_def (m : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsInLocalWkp m u ↔ ∀ a b : ℝ, a < b → ∃ w : Wkp volume (channelSlice a b) 2 m,
      (Wkp.value m w : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))] u := Iff.rfl

theorem IsInLocalWkp.congr_ae {m : ℕ} {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsInLocalWkp m u) (huv : u =ᵐ[volume.restrict channelStrip] v) :
    IsInLocalWkp m v := fun a b hab ↦
  let ⟨w, hw⟩ := hu a b hab
  ⟨w, hw.trans (ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a b) huv)⟩

theorem sliceWkp_unique {m : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {a b : ℝ}
    {w₁ w₂ : Wkp volume (channelSlice a b) 2 m}
    (h₁ : (Wkp.value m w₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b)] u)
    (h₂ : (Wkp.value m w₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b)] u) :
    w₁ = w₂ := Wkp.ext m (Lp.ext (h₁.trans h₂.symm))

/-- Canonical extraction of the `W^{m,2}(S_{a,b})` element representing `u` on `S_{a,b}`
(`0` when `b ≤ a`). -/
def sliceWkp {m : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsInLocalWkp m u) (a b : ℝ) :
    Wkp volume (channelSlice a b) 2 m := by
  classical exact if hab : a < b then (hu a b hab).choose else 0

theorem value_sliceWkp_ae {m : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : IsInLocalWkp m u)
    (a b : ℝ) :
    (Wkp.value m (sliceWkp hu a b) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b)] u := by
  classical unfold sliceWkp; split_ifs with hab
  · exact (hu a b hab).choose_spec
  · refine (ae_restrict_iff' (measurableSet_channelSlice a b)).2
      (Eventually.of_forall fun x hx ↦ ?_)
    rw [coe_channelSlice_eq_empty (not_lt.1 hab)] at hx; exact hx.elim

theorem sliceWkp_eq_of_value_ae_eq {m : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsInLocalWkp m u) {a b : ℝ} {w : Wkp volume (channelSlice a b) 2 m}
    (hw : (Wkp.value m w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (channelSlice a b)] u) :
    sliceWkp hu a b = w := sliceWkp_unique (value_sliceWkp_ae hu a b) hw

@[simp] theorem restrictL_sliceWkp {m : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsInLocalWkp m u) {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    Wkp.restrictL (channelSlice_mono ha hb) m (sliceWkp hu a₂ b₂) = sliceWkp hu a₁ b₁ :=
  (sliceWkp_eq_of_value_ae_eq hu ((Wkp.value_restrictL_ae (channelSlice_mono ha hb) m _).trans
    (ae_restrict_of_ae_restrict_of_subset (channelSlice_mono ha hb)
      (value_sliceWkp_ae hu a₂ b₂)))).symm

theorem sliceWkp_congr_ae {m : ℕ} {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsInLocalWkp m u) (hv : IsInLocalWkp m v)
    (huv : u =ᵐ[volume.restrict channelStrip] v) (a b : ℝ) :
    sliceWkp hu a b = sliceWkp hv a b :=
  sliceWkp_unique (value_sliceWkp_ae hu a b) ((value_sliceWkp_ae hv a b).trans
    (ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a b) huv.symm))

theorem IsInLocalWkp.lowerOrder {k : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsInLocalWkp (k + 1) u) : IsInLocalWkp k u := fun a b hab ↦
  let ⟨w, hw⟩ := hu a b hab; ⟨Wkp.lowerOrder k w, by rwa [← Wkp.value_succ]⟩

private theorem wkp_value_zero_ae {U : Opens (EuclideanSpace ℝ (Fin 2))} (m : ℕ) :
    (Wkp.value m (0 : Wkp volume U 2 m) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict U] 0 := by
  rw [← Wkp.valueL_apply m 0, map_zero]; exact Lp.coeFn_zero ℝ 2 _

theorem IsInLocalWkp.zero (m : ℕ) : IsInLocalWkp m (0 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
  fun _ _ _ ↦ ⟨0, wkp_value_zero_ae m⟩

theorem IsInLocalWkp.add {m : ℕ} {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsInLocalWkp m u) (hv : IsInLocalWkp m v) : IsInLocalWkp m (u + v) := fun a b hab ↦ by
  obtain ⟨wu, hwu⟩ := hu a b hab; obtain ⟨wv, hwv⟩ := hv a b hab
  refine ⟨wu + wv, ?_⟩; rw [Wkp.value_add]
  filter_upwards [Lp.coeFn_add (Wkp.value m wu) (Wkp.value m wv), hwu, hwv] with x h1 h2 h3
  exact h1.trans (by simp only [Pi.add_apply]; rw [h2, h3])

theorem IsInLocalWkp.smul {m : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsInLocalWkp m u) : IsInLocalWkp m (c • u) := fun a b hab ↦ by
  obtain ⟨wu, hwu⟩ := hu a b hab
  refine ⟨c • wu, ?_⟩; rw [Wkp.value_smul]
  filter_upwards [Lp.coeFn_smul c (Wkp.value m wu), hwu] with x h1 h2
  exact h1.trans (by simp only [Pi.smul_apply]; rw [h2])

theorem sliceWkp_zero (m : ℕ) (a b : ℝ) : sliceWkp (IsInLocalWkp.zero m) a b = 0 :=
  sliceWkp_eq_of_value_ae_eq _ (wkp_value_zero_ae m)

theorem sliceWkp_add {m : ℕ} {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsInLocalWkp m u) (hv : IsInLocalWkp m v) (a b : ℝ) :
    sliceWkp (hu.add hv) a b = sliceWkp hu a b + sliceWkp hv a b := by
  refine sliceWkp_eq_of_value_ae_eq _ ?_; rw [Wkp.value_add]
  filter_upwards [Lp.coeFn_add (Wkp.value m (sliceWkp hu a b)) (Wkp.value m (sliceWkp hv a b)),
    value_sliceWkp_ae hu a b, value_sliceWkp_ae hv a b] with x h1 h2 h3
  exact h1.trans (by simp only [Pi.add_apply]; rw [h2, h3])

theorem sliceWkp_smul {m : ℕ} (c : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsInLocalWkp m u) (a b : ℝ) :
    sliceWkp (hu.smul c) a b = c • sliceWkp hu a b := by
  refine sliceWkp_eq_of_value_ae_eq _ ?_; rw [Wkp.value_smul]
  filter_upwards [Lp.coeFn_smul c (Wkp.value m (sliceWkp hu a b)),
    value_sliceWkp_ae hu a b] with x h1 h2
  exact h1.trans (by simp only [Pi.smul_apply]; rw [h2])

private theorem channelBox_mono_nat {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    channelBox (n₁ + 1 : ℝ) ≤ channelBox (n₂ + 1 : ℝ) := by
  have hle : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.2 h
  exact channelSlice_mono (by linarith) (by linarith)

private theorem glueBoxesWkp {m : ℕ}
    (w : ∀ n : ℕ, Wkp volume (channelBox (n + 1 : ℝ)) 2 m)
    (hcompat : ∀ {n₁ n₂ : ℕ} (h : n₁ ≤ n₂),
      Wkp.restrictL (channelBox_mono_nat h) m (w n₂) = w n₁) :
    ∃ (fAE : EuclideanSpace ℝ (Fin 2) →ₘ[volume.restrict (channelStrip : Set _)] ℝ)
      (hloc : IsInLocalWkp m fAE), ∀ n : ℕ, sliceWkp hloc (-(n + 1 : ℝ)) (n + 1 : ℝ) = w n := by
  obtain ⟨f, hf⟩ := TauCeti.exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter
    (L := fun n : ℕ ↦ (channelBox (n + 1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2))))
    (fun n ↦ (channelBox (n + 1 : ℝ)).isOpen.measurableSet)
    (a := fun n : ℕ ↦ (Wkp.value m (w n) : EuclideanSpace ℝ (Fin 2) → ℝ))
    fun n₁ n₂ ↦ by
      have h1 : (Wkp.value m (w n₁) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
          ((channelBox (n₁ + 1 : ℝ) : Set _) ∩ (channelBox (n₂ + 1 : ℝ) : Set _))]
          (Wkp.value m (w (max n₁ n₂)) : EuclideanSpace ℝ (Fin 2) → ℝ) :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left
          (hcompat (le_max_left n₁ n₂) ▸ Wkp.value_restrictL_ae _ m (w (max n₁ n₂)))
      have h2 : (Wkp.value m (w n₂) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
          ((channelBox (n₁ + 1 : ℝ) : Set _) ∩ (channelBox (n₂ + 1 : ℝ) : Set _))]
          (Wkp.value m (w (max n₁ n₂)) : EuclideanSpace ℝ (Fin 2) → ℝ) :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right
          (hcompat (le_max_right n₁ n₂) ▸ Wkp.value_restrictL_ae _ m (w (max n₁ n₂)))
      exact h1.trans h2.symm
  have hf_symm (n : ℕ) :
      (Wkp.value m (w n) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (channelBox (n + 1 : ℝ))] f :=
    (hf n).mono fun _ h ↦ h.symm
  have hf_meas : AEStronglyMeasurable f (volume.restrict channelStrip) := by
    rw [← iUnion_channelBox_eq_channelStrip, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (Lp.aestronglyMeasurable _).congr (hf_symm n)
  let fAE := AEEqFun.mk f hf_meas
  have hloc : IsInLocalWkp m fAE := fun a b _ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (max |a| |b|)
    have ha : (-(N + 1 : ℝ)) ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ (N + 1 : ℝ) := by linarith [le_abs_self b, le_max_right |a| |b|]
    have h1 : (Wkp.value m (Wkp.restrictL (channelSlice_mono ha hb) m (w N)) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (channelSlice a b)]
        (Wkp.value m (w N) : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      Wkp.value_restrictL_ae (channelSlice_mono ha hb) m _
    have h2 : (Wkp.value m (w N) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (channelSlice a b)] f :=
      ae_restrict_of_ae_restrict_of_subset (channelSlice_mono ha hb) (hf_symm N)
    have h3 : f =ᵐ[volume.restrict (channelSlice a b)] fAE :=
      ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a b)
        (AEEqFun.coeFn_mk f hf_meas).symm
    exact ⟨Wkp.restrictL (channelSlice_mono ha hb) m (w N), h1.trans (h2.trans h3)⟩
  refine ⟨fAE, hloc, fun n ↦ sliceWkp_eq_of_value_ae_eq hloc ?_⟩
  have h3 : f =ᵐ[volume.restrict (channelBox (n + 1 : ℝ))] fAE :=
    ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip _ _)
      (AEEqFun.coeFn_mk f hf_meas).symm
  exact (hf_symm n).trans h3

private theorem norm_sliceWkp_le_mul_sup {m : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsInLocalWkp m u) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ c : ℝ, ‖sliceWkp hu c (c + 1)‖ ≤ M) (a b : ℝ) :
    ‖sliceWkp hu a b‖ ≤ ((Nat.ceil (2 * max (b - a) 0) + 1 : ℕ) : ℝ) * M := by
  by_cases hab : a < b
  · set N : ℕ := Nat.ceil (2 * max (b - a) 0) + 1
    let c : Fin N → ℝ := fun k ↦ a - 1 / 4 + (k : ℝ) / 2
    let V : Fin N → Opens (EuclideanSpace ℝ (Fin 2)) :=
      fun k ↦ channelSlice a b ⊓ channelSlice (c k) (c k + 1)
    have hcov : channelSlice a b ≤ ⨆ k, V k := by
      intro p hp; rw [Opens.mem_iSup]
      set idx : ℕ := ⌊2 * (p 0 - a)⌋.toNat
      have hidx_cast : (idx : ℝ) = (⌊2 * (p 0 - a)⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 (by linarith [hp.1]))
      have hidx_lt : idx < N := by
        have hce : 2 * (b - a) ≤ (Nat.ceil (2 * max (b - a) 0) : ℝ) := by
          rw [max_eq_left (sub_pos.2 hab).le]; exact Nat.le_ceil _
        exact_mod_cast (by
          simp only [N, Nat.cast_add, Nat.cast_one]
          linarith [Int.floor_le (2 * (p 0 - a)), hp.2.1] : (idx : ℝ) < (N : ℝ))
      refine ⟨⟨idx, hidx_lt⟩, hp, ?_, ?_, hp.2.2⟩ <;> simp only [c] <;>
        linarith [Int.floor_le (2 * (p 0 - a)), Int.lt_floor_add_one (2 * (p 0 - a))]
    let w : ∀ k : Fin N, Wkp volume (V k) 2 m :=
      fun k ↦ Wkp.restrictL inf_le_right m (sliceWkp hu (c k) (c k + 1))
    obtain ⟨v, hv_ae, -, hv_norm⟩ := Wkp.exists_glue (fun _ ↦ inf_le_left) hcov m w fun k ↦
      (Wkp.value_restrictL_ae inf_le_right m _).trans
        (ae_restrict_of_ae_restrict_of_subset inf_le_right (value_sliceWkp_ae hu (c k) (c k + 1)))
    rw [sliceWkp_eq_of_value_ae_eq hu hv_ae]
    calc ‖v‖ ≤ ∑ k : Fin N, ‖w k‖ := hv_norm
      _ ≤ ∑ k : Fin N, ‖sliceWkp hu (c k) (c k + 1)‖ :=
          Finset.sum_le_sum fun k _ ↦ Wkp.norm_restrictL_le inf_le_right m _
      _ ≤ ∑ _ : Fin N, M := Finset.sum_le_sum fun k _ ↦ hbound (c k)
      _ = (N : ℝ) * M := by simp
  · have h0 : sliceWkp hu a b = 0 := by classical simp [sliceWkp, hab]
    rw [h0, norm_zero]; positivity

/-- Submodule of `AEEqFun` on `channelStrip` defining `UniformLocalSobolev m`. -/
def uniformLocalSubmodule (m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin 2) →ₘ[volume.restrict (channelStrip :
      Set (EuclideanSpace ℝ (Fin 2)))] ℝ) where
  carrier := {f | ∃ h : IsInLocalWkp m f, BddAbove (Set.range fun a : ℝ ↦ ‖sliceWkp h a (a + 1)‖)}
  zero_mem' := by
    have hloc := (IsInLocalWkp.zero m).congr_ae AEEqFun.coeFn_zero.symm
    refine ⟨hloc, ⟨0, ?_⟩⟩; rintro _ ⟨a, rfl⟩; dsimp only
    rw [sliceWkp_congr_ae hloc (IsInLocalWkp.zero m) AEEqFun.coeFn_zero, sliceWkp_zero, norm_zero]
  add_mem' := by
    rintro f g ⟨hf, ⟨Mf, hMf⟩⟩ ⟨hg, ⟨Mg, hMg⟩⟩
    have hloc := (hf.add hg).congr_ae (AEEqFun.coeFn_add f g).symm
    refine ⟨hloc, ⟨Mf + Mg, ?_⟩⟩; rintro _ ⟨a, rfl⟩; dsimp only
    rw [sliceWkp_congr_ae hloc (hf.add hg) (AEEqFun.coeFn_add f g), sliceWkp_add hf hg]
    exact (norm_add_le _ _).trans (add_le_add (hMf ⟨a, rfl⟩) (hMg ⟨a, rfl⟩))
  smul_mem' := by
    rintro c f ⟨hf, ⟨Mf, hMf⟩⟩
    have hloc := (hf.smul c).congr_ae (AEEqFun.coeFn_smul c f).symm
    refine ⟨hloc, ⟨|c| * Mf, ?_⟩⟩; rintro _ ⟨a, rfl⟩; dsimp only
    rw [sliceWkp_congr_ae hloc (hf.smul c) (AEEqFun.coeFn_smul c f), sliceWkp_smul c hf, norm_smul,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hMf ⟨a, rfl⟩) (abs_nonneg c)

/-- The uniformly local Sobolev space `𝕏^m(S)` on the channel strip `S = ℝ × (-1, 1)`, realized
as the canonical submodule of `AEEqFun` on `channelStrip` with uniformly bounded unit-slice `H^m`
norms. -/
def UniformLocalSobolev (m : ℕ) : Type := uniformLocalSubmodule m

namespace UniformLocalSobolev

instance instAddCommGroup (m : ℕ) : AddCommGroup (UniformLocalSobolev m) :=
  inferInstanceAs (AddCommGroup (uniformLocalSubmodule m))

instance instModule (m : ℕ) : Module ℝ (UniformLocalSobolev m) :=
  inferInstanceAs (Module ℝ (uniformLocalSubmodule m))

/-- Underlying almost-everywhere equivalence class on `channelStrip`. -/
def toAEEqFun {m : ℕ} (u : UniformLocalSobolev m) :
    EuclideanSpace ℝ (Fin 2) →ₘ[volume.restrict (channelStrip :
      Set (EuclideanSpace ℝ (Fin 2)))] ℝ := u.val

@[ext] theorem ext {m : ℕ} {u v : UniformLocalSobolev m} (h : u.toAEEqFun = v.toAEEqFun) :
    u = v := Subtype.ext h

@[simp] theorem toAEEqFun_zero (m : ℕ) : (0 : UniformLocalSobolev m).toAEEqFun = 0 := by rfl

@[simp] theorem toAEEqFun_add {m : ℕ} (u v : UniformLocalSobolev m) :
    (u + v).toAEEqFun = u.toAEEqFun + v.toAEEqFun := by rfl

@[simp] theorem toAEEqFun_smul {m : ℕ} (c : ℝ) (u : UniformLocalSobolev m) :
    (c • u).toAEEqFun = c • u.toAEEqFun := by rfl

@[simp] theorem toAEEqFun_neg {m : ℕ} (u : UniformLocalSobolev m) :
    (-u).toAEEqFun = -u.toAEEqFun := by rfl

@[simp] theorem toAEEqFun_sub {m : ℕ} (u v : UniformLocalSobolev m) :
    (u - v).toAEEqFun = u.toAEEqFun - v.toAEEqFun := by rfl

theorem isInLocalWkp {m : ℕ} (u : UniformLocalSobolev m) : IsInLocalWkp m u.toAEEqFun :=
    u.property.1

theorem bddAbove_unitSliceNorm {m : ℕ} (u : UniformLocalSobolev m) :
    BddAbove (Set.range fun a : ℝ ↦ ‖sliceWkp u.isInLocalWkp a (a + 1)‖) := u.property.2

/-- Canonical `W^{m,2}(S_{a,b})` slice of an element of `UniformLocalSobolev m`. -/
def slice {m : ℕ} (u : UniformLocalSobolev m) (a b : ℝ) :
    Wkp volume (channelSlice a b) 2 m := sliceWkp u.isInLocalWkp a b

theorem slice_def {m : ℕ} (u : UniformLocalSobolev m) (a b : ℝ) :
    u.slice a b = sliceWkp u.isInLocalWkp a b := by rfl

theorem value_slice_ae {m : ℕ} (u : UniformLocalSobolev m) (a b : ℝ) :
    (Wkp.value m (u.slice a b) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b)] u.toAEEqFun := value_sliceWkp_ae u.isInLocalWkp a b

@[simp] theorem restrictL_slice {m : ℕ} (u : UniformLocalSobolev m)
    {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    Wkp.restrictL (channelSlice_mono ha hb) m (u.slice a₂ b₂) = u.slice a₁ b₁ :=
  restrictL_sliceWkp u.isInLocalWkp ha hb

@[simp] theorem slice_zero (m : ℕ) (a b : ℝ) : (0 : UniformLocalSobolev m).slice a b = 0 :=
  sliceWkp_eq_of_value_ae_eq _ ((wkp_value_zero_ae m).trans
    (ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a b)
      AEEqFun.coeFn_zero.symm))

@[simp] theorem slice_add {m : ℕ} (u v : UniformLocalSobolev m) (a b : ℝ) :
    (u + v).slice a b = u.slice a b + v.slice a b := by
  refine sliceWkp_eq_of_value_ae_eq _ ?_
  filter_upwards [Wkp.value_add m (u.slice a b) (v.slice a b) ▸
      Lp.coeFn_add (Wkp.value m (u.slice a b)) (Wkp.value m (v.slice a b)),
    u.value_slice_ae a b, v.value_slice_ae a b,
    ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a b)
      (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)] with p h1 h2 h3 h4
  exact h1.trans (by rw [Pi.add_apply, h2, h3, ← Pi.add_apply, ← h4]; rfl)

@[simp] theorem slice_smul {m : ℕ} (c : ℝ) (u : UniformLocalSobolev m) (a b : ℝ) :
    (c • u).slice a b = c • u.slice a b := by
  refine sliceWkp_eq_of_value_ae_eq _ ?_
  filter_upwards [Wkp.value_smul m c (u.slice a b) ▸ Lp.coeFn_smul c (Wkp.value m (u.slice a b)),
    u.value_slice_ae a b,
    ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a b)
      (AEEqFun.coeFn_smul c u.toAEEqFun)] with p h1 h2 h3
  exact h1.trans (by rw [Pi.smul_apply, h2, ← Pi.smul_apply, ← h3]; rfl)

@[simp] theorem slice_neg {m : ℕ} (u : UniformLocalSobolev m) (a b : ℝ) :
    (-u).slice a b = -u.slice a b := by simpa only [neg_one_smul] using slice_smul (-1) u a b

@[simp] theorem slice_sub {m : ℕ} (u v : UniformLocalSobolev m) (a b : ℝ) :
    (u - v).slice a b = u.slice a b - v.slice a b := by
  rw [sub_eq_add_neg, slice_add, slice_neg, sub_eq_add_neg]

instance instNorm (m : ℕ) : Norm (UniformLocalSobolev m) where
  norm u := ⨆ a : ℝ, ‖u.slice a (a + 1)‖

theorem norm_def {m : ℕ} (u : UniformLocalSobolev m) :
    ‖u‖ = ⨆ a : ℝ, ‖u.slice a (a + 1)‖ := by rfl

theorem norm_slice_unit_le {m : ℕ} (u : UniformLocalSobolev m) (a : ℝ) :
    ‖u.slice a (a + 1)‖ ≤ ‖u‖ := le_ciSup u.bddAbove_unitSliceNorm a

theorem norm_le_of_forall_unitSlice {m : ℕ} {u : UniformLocalSobolev m} {C : ℝ}
    (h : ∀ a : ℝ, ‖u.slice a (a + 1)‖ ≤ C) : ‖u‖ ≤ C := ciSup_le h

theorem normedSpaceCore (m : ℕ) : NormedSpace.Core ℝ (UniformLocalSobolev m) where
  norm_nonneg u := (norm_nonneg _).trans (u.norm_slice_unit_le 0)
  norm_smul c u := le_antisymm
    (norm_le_of_forall_unitSlice fun a ↦ by
      rw [slice_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (u.norm_slice_unit_le a) (norm_nonneg c))
    (by
      by_cases hc : c = 0
      · simp [hc, norm_def, slice_zero]
      · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
        rw [← le_div_iff₀' hpos]
        refine norm_le_of_forall_unitSlice fun a ↦ (le_div_iff₀' hpos).2 ?_
        have h := (c • u).norm_slice_unit_le a
        rwa [slice_smul, norm_smul] at h)
  norm_triangle u v := norm_le_of_forall_unitSlice fun a ↦ by
    rw [slice_add]
    exact (norm_add_le _ _).trans (add_le_add (u.norm_slice_unit_le a) (v.norm_slice_unit_le a))
  norm_eq_zero_iff u := by
    refine ⟨fun hu ↦ ?_, by
      rintro rfl
      exact le_antisymm (norm_le_of_forall_unitSlice fun a ↦ by rw [slice_zero, norm_zero])
        ((norm_nonneg _).trans ((0 : UniformLocalSobolev m).norm_slice_unit_le 0))⟩
    apply UniformLocalSobolev.ext
    rw [toAEEqFun_zero]
    apply AEEqFun.ext
    refine EventuallyEq.trans ?_ AEEqFun.coeFn_zero.symm
    refine (ae_restrict_iff' measurableSet_channelStrip).2 ?_
    have hall (n : ℤ) : ∀ᵐ x ∂volume,
        x ∈ (channelSlice (((n : ℝ) - 1) / 2) ((((n : ℝ) - 1) / 2) + 1) : Set _) →
          (u.toAEEqFun : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
      set a : ℝ := ((n : ℝ) - 1) / 2
      have hsl : u.slice a (a + 1) = 0 := norm_le_zero_iff.1 (hu ▸ u.norm_slice_unit_le a)
      refine (ae_restrict_iff' (measurableSet_channelSlice a (a + 1))).1 ?_
      filter_upwards [u.value_slice_ae a (a + 1), hsl ▸ wkp_value_zero_ae m] with x h1 h2
      rw [← h1, h2]; rfl
    filter_upwards [ae_all_iff.2 hall] with x hx hxS
    rw [← iUnion_halfInt_unitSlice_eq_channelStrip] at hxS
    obtain ⟨n, hn⟩ := mem_iUnion.1 hxS; exact hx n hn

/-- Normed additive commutative group structure on `UniformLocalSobolev m`. -/
instance instNormedAddCommGroup (m : ℕ) : NormedAddCommGroup (UniformLocalSobolev m) :=
  NormedAddCommGroup.ofCore (normedSpaceCore m)

/-- Real normed space structure on `UniformLocalSobolev m`. -/
instance instNormedSpace (m : ℕ) : NormedSpace ℝ (UniformLocalSobolev m) :=
  NormedSpace.ofCore (normedSpaceCore m)

theorem norm_slice_le {m : ℕ} (u : UniformLocalSobolev m) (a b : ℝ) :
    ‖u.slice a b‖ ≤ ((Nat.ceil (2 * max (b - a) 0) + 1 : ℕ) : ℝ) * ‖u‖ :=
  norm_sliceWkp_le_mul_sup u.isInLocalWkp (norm_nonneg u) u.norm_slice_unit_le a b

/-- Continuous linear restriction `𝕏^m(S) →L[ℝ] W^{m,2}(S_{a,b})`. -/
def sliceL (m : ℕ) (a b : ℝ) :
    UniformLocalSobolev m →L[ℝ] Wkp volume (channelSlice a b) 2 m :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.slice a b
      map_add' := fun u v ↦ slice_add u v a b
      map_smul' := fun c u ↦ slice_smul c u a b }
    ((Nat.ceil (2 * max (b - a) 0) + 1 : ℕ) : ℝ) fun u ↦ u.norm_slice_le a b

@[simp] theorem sliceL_apply (m : ℕ) (a b : ℝ) (u : UniformLocalSobolev m) :
    sliceL m a b u = u.slice a b := by rfl

/-- Completeness of the uniformly local Sobolev space `UniformLocalSobolev m`. -/
instance instCompleteSpace (m : ℕ) : CompleteSpace (UniformLocalSobolev m) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  choose w hw using fun a b : ℝ ↦
    cauchySeq_tendsto_of_complete ((sliceL m a b).uniformContinuous.comp_cauchySeq hu)
  have hw_compat : ∀ {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂),
      Wkp.restrictL (channelSlice_mono ha hb) m (w a₂ b₂) = w a₁ b₁ := fun {a₁ b₁ a₂ b₂} ha hb ↦
    tendsto_nhds_unique
      ((Wkp.restrictL (channelSlice_mono ha hb) m).continuous.continuousAt.tendsto.comp (hw a₂ b₂))
      (by simpa only [Function.comp_def, sliceL_apply, restrictL_slice _ ha hb] using hw a₁ b₁)
  obtain ⟨fAE, hloc, hbox⟩ := glueBoxesWkp (fun n ↦ w (-(n + 1 : ℝ)) (n + 1 : ℝ))
    fun h ↦ hw_compat (by have : (_ : ℝ) ≤ _ := Nat.cast_le.2 h; linarith)
      (by have : (_ : ℝ) ≤ _ := Nat.cast_le.2 h; linarith)
  have hslice_eq (a b : ℝ) : sliceWkp hloc a b = w a b := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max |a| |b|)
    have ha : (-(N + 1 : ℝ)) ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ (N + 1 : ℝ) := by linarith [le_abs_self b, le_max_right |a| |b|]
    rw [← restrictL_sliceWkp hloc ha hb, hbox N, hw_compat ha hb]
  have hbdd : BddAbove (Set.range fun a : ℝ ↦ ‖sliceWkp hloc a (a + 1)‖) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range
    refine ⟨C, ?_⟩; rintro _ ⟨a, rfl⟩; dsimp only; rw [hslice_eq a (a + 1)]
    exact le_of_tendsto (hw a (a + 1)).norm (Eventually.of_forall fun k ↦
      (norm_slice_unit_le (u k) a).trans (hC _ ⟨k, rfl⟩))
  let limit : UniformLocalSobolev m := ⟨fAE, hloc, hbdd⟩
  refine ⟨limit, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩; rw [dist_eq_norm]
  refine (norm_le_of_forall_unitSlice fun a ↦ ?_).trans_lt (half_lt_self hε)
  rw [slice_sub, show limit.slice a (a + 1) = w a (a + 1) from hslice_eq a (a + 1)]
  refine le_of_tendsto ((tendsto_const_nhds.sub (hw a (a + 1))).norm)
    (eventually_atTop.2 ⟨N, fun l hl ↦ ?_⟩)
  change ‖(u k).slice a (a + 1) - (u l).slice a (a + 1)‖ ≤ ε / 2
  rw [← slice_sub]
  exact (norm_slice_unit_le (u k - u l) a).trans
    (by have := hN k hk l hl; rw [dist_eq_norm] at this; exact this.le)

/-- Contractive order-lowering map `𝕏^{k+1}(S) →L[ℝ] 𝕏^k(S)`. -/
def lowerOrderL (k : ℕ) : UniformLocalSobolev (k + 1) →L[ℝ] UniformLocalSobolev k :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (⟨u.toAEEqFun, u.isInLocalWkp.lowerOrder, by
        obtain ⟨M, hM⟩ := u.bddAbove_unitSliceNorm; refine ⟨M, ?_⟩; rintro _ ⟨a, rfl⟩; dsimp only
        rw [sliceWkp_eq_of_value_ae_eq _ (by rw [← Wkp.value_succ]; exact u.value_slice_ae _ _)]
        exact (Wkp.norm_lowerOrder_le k _).trans (hM ⟨a, rfl⟩)⟩ : UniformLocalSobolev k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1
    fun u ↦ by
      rw [one_mul]; refine norm_le_of_forall_unitSlice fun a ↦ ?_
      change ‖sliceWkp u.isInLocalWkp.lowerOrder a (a + 1)‖ ≤ ‖u‖
      rw [sliceWkp_eq_of_value_ae_eq _ (by rw [← Wkp.value_succ]; exact u.value_slice_ae _ _)]
      exact (Wkp.norm_lowerOrder_le k _).trans (u.norm_slice_unit_le a)

@[simp] theorem slice_lowerOrderL (k : ℕ) (u : UniformLocalSobolev (k + 1)) (a b : ℝ) :
    (lowerOrderL k u).slice a b = Wkp.lowerOrder k (u.slice a b) :=
  sliceWkp_eq_of_value_ae_eq _ (by rw [← Wkp.value_succ]; exact u.value_slice_ae a b)

theorem norm_lowerOrderL_le (k : ℕ) (u : UniformLocalSobolev (k + 1)) :
    ‖lowerOrderL k u‖ ≤ ‖u‖ :=
  norm_le_of_forall_unitSlice fun a ↦ by
    rw [slice_lowerOrderL]; exact (Wkp.norm_lowerOrder_le k _).trans (u.norm_slice_unit_le a)

private def ofWkpFun (m : ℕ) (u : Wkp volume channelStrip 2 m) : UniformLocalSobolev m :=
  let fAE : EuclideanSpace ℝ (Fin 2) →ₘ[volume.restrict (channelStrip : Set _)] ℝ :=
    (Wkp.value m u).val
  have hae (a b : ℝ) :
      (Wkp.value m (Wkp.restrictL (channelSlice_le_channelStrip a b) m u) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (channelSlice a b)] fAE :=
    Wkp.value_restrictL_ae (channelSlice_le_channelStrip a b) m u
  have hloc : IsInLocalWkp m fAE := fun a b _ ↦ ⟨_, hae a b⟩
  ⟨fAE, hloc, ⟨‖u‖, by
    rintro _ ⟨a, rfl⟩; dsimp only; rw [sliceWkp_eq_of_value_ae_eq hloc (hae a (a + 1))]
    exact Wkp.norm_restrictL_le _ m u⟩⟩

/-- Continuous contractive embedding `H^m(S) →L[ℝ] 𝕏^m(S)`. -/
def ofWkpL (m : ℕ) : Wkp volume channelStrip 2 m →L[ℝ] UniformLocalSobolev m :=
  LinearMap.mkContinuous
    { toFun := ofWkpFun m
      map_add' := fun u v ↦ by
        apply UniformLocalSobolev.ext
        change (Wkp.value m (u + v)).val = (Wkp.value m u).val + (Wkp.value m v).val
        rw [Wkp.value_add]; rfl
      map_smul' := fun c u ↦ by
        apply UniformLocalSobolev.ext
        change (Wkp.value m (c • u)).val = c • (Wkp.value m u).val
        rw [Wkp.value_smul]; rfl }
    1 fun u ↦ by
      rw [one_mul]; refine norm_le_of_forall_unitSlice fun a ↦ ?_
      have hsl : (ofWkpFun m u).slice a (a + 1) =
          Wkp.restrictL (channelSlice_le_channelStrip a (a + 1)) m u :=
        sliceWkp_eq_of_value_ae_eq _
          (Wkp.value_restrictL_ae (channelSlice_le_channelStrip a (a + 1)) m u)
      change ‖(ofWkpFun m u).slice a (a + 1)‖ ≤ ‖u‖
      rw [hsl]
      exact Wkp.norm_restrictL_le _ m u

@[simp] theorem toAEEqFun_ofWkpL (m : ℕ) (u : Wkp volume channelStrip 2 m) :
    (ofWkpL m u).toAEEqFun = (Wkp.value m u).val := by rfl

@[simp] theorem slice_ofWkpL (m : ℕ) (u : Wkp volume channelStrip 2 m) (a b : ℝ) :
    (ofWkpL m u).slice a b = Wkp.restrictL (channelSlice_le_channelStrip a b) m u :=
  sliceWkp_eq_of_value_ae_eq _ (Wkp.value_restrictL_ae (channelSlice_le_channelStrip a b) m u)

theorem norm_ofWkpL_le (m : ℕ) (u : Wkp volume channelStrip 2 m) : ‖ofWkpL m u‖ ≤ ‖u‖ :=
  norm_le_of_forall_unitSlice fun a ↦ by rw [slice_ofWkpL]; exact Wkp.norm_restrictL_le _ m u

private def translateXFun (s : ℝ) (m : ℕ) (u : UniformLocalSobolev m) : UniformLocalSobolev m :=
  let hmp := mpAddRight (preimage_add_horizShift_channelStrip s)
  let fAE := u.toAEEqFun.compMeasurePreserving (· + horizShift s) hmp
  have hae (a b : ℝ) : (Wkp.value m (translateXSlice s a b m (u.slice (a + s) (b + s))) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (channelSlice a b)] fAE := by
    filter_upwards [value_translateXSlice_ae s a b m _,
      (mpAddRight (preimage_add_horizShift_channelSlice s a b)).quasiMeasurePreserving.ae
        (u.value_slice_ae (a + s) (b + s)),
      ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a b)
        (AEEqFun.coeFn_compMeasurePreserving u.toAEEqFun hmp)] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  have hloc : IsInLocalWkp m fAE := fun a b _ ↦ ⟨_, hae a b⟩
  ⟨fAE, hloc, ⟨‖u‖, by
    rintro _ ⟨a, rfl⟩; dsimp only
    rw [sliceWkp_eq_of_value_ae_eq hloc (hae a (a + 1)), LinearIsometryEquiv.norm_map,
      show a + 1 + s = (a + s) + 1 by ring]
    exact u.norm_slice_unit_le (a + s)⟩⟩

private theorem slice_translateXFun (s : ℝ) (m : ℕ) (u : UniformLocalSobolev m) (a b : ℝ) :
    (translateXFun s m u).slice a b = translateXSlice s a b m (u.slice (a + s) (b + s)) := by
  let hmp := mpAddRight (preimage_add_horizShift_channelStrip s)
  refine sliceWkp_eq_of_value_ae_eq _ ?_
  filter_upwards [value_translateXSlice_ae s a b m _,
    (mpAddRight (preimage_add_horizShift_channelSlice s a b)).quasiMeasurePreserving.ae
      (u.value_slice_ae (a + s) (b + s)),
    ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a b)
      (AEEqFun.coeFn_compMeasurePreserving u.toAEEqFun hmp)] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

/-- Horizontal translation `translateX s m` as a linear isometric equivalence on `𝕏^m(S)`. -/
def translateX (s : ℝ) (m : ℕ) : UniformLocalSobolev m ≃ₗᵢ[ℝ] UniformLocalSobolev m := by
  have hmp (t : ℝ) := mpAddRight (preimage_add_horizShift_channelStrip t)
  have hcomp (t₁ t₂ : ℝ) (u : UniformLocalSobolev m) :
      translateXFun t₁ m (translateXFun t₂ m u) = translateXFun (t₁ + t₂) m u := by
    ext
    filter_upwards [AEEqFun.coeFn_compMeasurePreserving (translateXFun t₂ m u).toAEEqFun (hmp t₁),
      (hmp t₁).quasiMeasurePreserving.ae (AEEqFun.coeFn_compMeasurePreserving u.toAEEqFun (hmp t₂)),
      AEEqFun.coeFn_compMeasurePreserving u.toAEEqFun (hmp (t₁ + t₂))] with x h1 h2 h3
    change ((translateXFun t₂ m u).toAEEqFun.compMeasurePreserving _ (hmp t₁)) x =
      (u.toAEEqFun.compMeasurePreserving _ (hmp (t₁ + t₂))) x
    rw [h1, h3]; dsimp only [Function.comp_apply]
    change (u.toAEEqFun.compMeasurePreserving _ (hmp t₂)) (x + horizShift t₁) = _
    rw [h2]; simp only [Function.comp_apply, horizShift_add, add_assoc]
  have hzero (u : UniformLocalSobolev m) : translateXFun 0 m u = u := by
    ext
    filter_upwards [AEEqFun.coeFn_compMeasurePreserving u.toAEEqFun (hmp 0)] with x hx
    change (u.toAEEqFun.compMeasurePreserving _ (hmp 0)) x = u.toAEEqFun x
    rw [hx]; simp [horizShift_zero]
  have hnorm_le (t : ℝ) (u : UniformLocalSobolev m) : ‖translateXFun t m u‖ ≤ ‖u‖ :=
    norm_le_of_forall_unitSlice fun a ↦ by
      rw [slice_translateXFun, LinearIsometryEquiv.norm_map, show a + 1 + t = (a + t) + 1 by ring]
      exact u.norm_slice_unit_le (a + t)
  exact
    { toFun := translateXFun s m, invFun := translateXFun (-s) m
      left_inv := fun u ↦ by rw [hcomp, neg_add_cancel, hzero]
      right_inv := fun u ↦ by rw [hcomp, add_neg_cancel, hzero]
      map_add' := fun u v ↦ by
        ext
        filter_upwards [AEEqFun.coeFn_compMeasurePreserving (u + v).toAEEqFun (hmp s),
          AEEqFun.coeFn_add (translateXFun s m u).toAEEqFun (translateXFun s m v).toAEEqFun,
          AEEqFun.coeFn_compMeasurePreserving u.toAEEqFun (hmp s),
          AEEqFun.coeFn_compMeasurePreserving v.toAEEqFun (hmp s),
          (hmp s).quasiMeasurePreserving.ae (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)]
          with x h1 h2 h3 h4 h5
        change ((u + v).toAEEqFun.compMeasurePreserving _ (hmp s)) x =
          ((translateXFun s m u).toAEEqFun + (translateXFun s m v).toAEEqFun) x
        rw [h1, h2, Pi.add_apply, Function.comp_apply, toAEEqFun_add, h5, Pi.add_apply]
        exact congrArg₂ (· + ·) h3.symm h4.symm
      map_smul' := fun c u ↦ by
        ext
        filter_upwards [AEEqFun.coeFn_compMeasurePreserving (c • u).toAEEqFun (hmp s),
          AEEqFun.coeFn_smul c (translateXFun s m u).toAEEqFun,
          AEEqFun.coeFn_compMeasurePreserving u.toAEEqFun (hmp s),
          (hmp s).quasiMeasurePreserving.ae (AEEqFun.coeFn_smul c u.toAEEqFun)]
          with x h1 h2 h3 h4
        change ((c • u).toAEEqFun.compMeasurePreserving _ (hmp s)) x =
          (c • (translateXFun s m u).toAEEqFun) x
        rw [h1, h2, Pi.smul_apply, Function.comp_apply, toAEEqFun_smul, h4, Pi.smul_apply]
        exact congrArg (c • ·) h3.symm
      norm_map' := fun u ↦ le_antisymm (hnorm_le s u) (by
        have := hnorm_le (-s) (translateXFun s m u); rwa [hcomp, neg_add_cancel, hzero] at this) }

@[simp] theorem slice_translateX (s : ℝ) (m : ℕ) (u : UniformLocalSobolev m) (a b : ℝ) :
    (translateX s m u).slice a b = translateXSlice s a b m (u.slice (a + s) (b + s)) :=
  slice_translateXFun s m u a b

end UniformLocalSobolev

/-- Two-dimensional vector-valued uniformly local Sobolev space `𝕏^m(S; ℝ²)`. -/
abbrev UniformLocalSobolevVec (m : ℕ) := Fin 2 → UniformLocalSobolev m

end UniformLocalSobolevSpace

/-! ### Section 4: Integer-Slice `ℓ²` Identities, Cutoff Truncation, and Slice Weak Compactness -/

section SliceL2AndCompactness

private theorem volume_vertical_line_eq_zero (c : ℝ) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 0 = c} = 0 := by
  have hpre : {p : EuclideanSpace ℝ (Fin 2) | p 0 = c} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (Set.univ.pi ![({c} : Set ℝ), Set.univ]) := by
    ext p; simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mem_singleton_iff, mem_univ, and_true]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ by
      fin_cases i
      · exact measurableSet_singleton c
      · exact MeasurableSet.univ).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi, Fin.prod_univ_two]; simp

private theorem iUnion_int_channelSlice_ae_eq_channelStrip :
    (⋃ n : ℤ, (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set (EuclideanSpace ℝ (Fin 2))))
      =ᵐ[volume] (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hsub : (⋃ n : ℤ, (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
      (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) :=
    iUnion_subset fun n ↦ channelSlice_subset_channelStrip (n : ℝ) ((n : ℝ) + 1)
  have hdiff : (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) \
      (⋃ n : ℤ, (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
      ⋃ n : ℤ, {p : EuclideanSpace ℝ (Fin 2) | p 0 = (n : ℝ)} := by
    intro p ⟨hpS, hpU⟩; by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnot
    exact hpU (mem_iUnion.2 ⟨⌊p 0⌋, lt_of_le_of_ne (Int.floor_le (p 0)) (Ne.symm (hnot ⌊p 0⌋)),
      Int.lt_floor_add_one (p 0), hpS⟩)
  exact ae_eq_set.2 ⟨measure_mono_null (sdiff_eq_empty.2 hsub).subset measure_empty,
    measure_mono_null hdiff (measure_iUnion_null fun n ↦ volume_vertical_line_eq_zero n)⟩

private theorem pairwise_disjoint_int_channelSlice :
    Pairwise fun m n : ℤ ↦
      Disjoint (channelSlice (m : ℝ) (m + 1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)))
        (channelSlice (n : ℝ) (n + 1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro m n hmn; rw [Set.disjoint_left]; intro p hpm hpn
  rcases lt_or_gt_of_ne hmn with h | h
  · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h
    linarith [hpm.2.1, hpn.1]
  · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h
    linarith [hpn.2.1, hpm.1]

private theorem lp_norm_sq_eq_lintegral {F : Type} [NormedAddCommGroup F]
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (f : Lp F 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖f‖ ^ 2 = (∫⁻ x in (U : Set _), ‖f x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num

private theorem lintegral_lp_sq_ne_top {F : Type} [NormedAddCommGroup F]
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (f : Lp F 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∫⁻ x in (U : Set _), ‖f x‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ := by
  have hlt := Lp.eLpNorm_lt_top f
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)] at hlt
  simp only [ENNReal.toReal_ofNat, one_div] at hlt
  intro htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl _ hlt

private theorem norm_sq_lp_restrict {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {h : Measure.restrict volume (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) ≤
      (1 : ℝ≥0∞) • volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))}
    (g : Lp F 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top h g‖ ^ 2 =
      (∫⁻ x in (channelSlice a b : Set _), ‖g x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
  rw [lp_norm_sq_eq_lintegral]; congr 1
  exact lintegral_congr_ae ((Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top h g).mono
    fun x hx ↦ by dsimp only; rw [hx])

private theorem tsum_lintegral_intSlice {F : Type} [NormedAddCommGroup F]
    (g : Lp F 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) :
    Summable (fun n : ℤ ↦
      (∫⁻ x in (channelSlice (n : ℝ) (n + 1) : Set _), ‖g x‖ₑ ^ (2 : ℝ) ∂volume).toReal) ∧
    (∑' n : ℤ,
      (∫⁻ x in (channelSlice (n : ℝ) (n + 1) : Set _), ‖g x‖ₑ ^ (2 : ℝ) ∂volume).toReal) =
      ‖g‖ ^ 2 := by
  have hlint : ∫⁻ x in (channelStrip : Set _), ‖g x‖ₑ ^ (2 : ℝ) ∂volume =
      ∑' n : ℤ, ∫⁻ x in (channelSlice (n : ℝ) (n + 1) : Set _), ‖g x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [← setLIntegral_congr iUnion_int_channelSlice_ae_eq_channelStrip,
      lintegral_iUnion (fun n : ℤ ↦ measurableSet_channelSlice (n : ℝ) ((n : ℝ) + 1))
        pairwise_disjoint_int_channelSlice]
  have hfin := lintegral_lp_sq_ne_top g
  have hterm (n : ℤ) :
      ∫⁻ x in (channelSlice (n : ℝ) (n + 1) : Set _), ‖g x‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (lintegral_mono_set (channelSlice_subset_channelStrip (n : ℝ) _))
  exact ⟨ENNReal.summable_toReal (hlint ▸ hfin),
    by rw [← ENNReal.tsum_toReal_eq hterm, ← hlint, ← lp_norm_sq_eq_lintegral]⟩

/-- **Exact integer-slice `ℓ²` norm identity for global `H^m(S)`.** -/
theorem tsum_norm_sq_intSlice (m : ℕ) (u : Wkp volume channelStrip 2 m) :
    Summable (fun n : ℤ ↦
      ‖Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) (n + 1)) m u‖ ^ 2) ∧
    (∑' n : ℤ,
      ‖Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) (n + 1)) m u‖ ^ 2) = ‖u‖ ^ 2 := by
  induction m with
  | zero =>
      have hsq (n : ℤ) : ‖Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) (n + 1)) 0 u‖ ^ 2 =
          (∫⁻ x in (channelSlice (n : ℝ) (n + 1) : Set _), ‖u x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
        rw [lp_norm_sq_eq_lintegral]; congr 1
        have hae := Wkp.value_restrictL_ae (channelSlice_le_channelStrip (n : ℝ) (n + 1)) 0 u
        rw [Wkp.value_zero, Wkp.value_zero] at hae
        exact lintegral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
      simp_rw [hsq]; exact tsum_lintegral_intSlice u
  | succ k ih =>
      obtain ⟨hlow_s, hlow_eq⟩ := ih (Wkp.lowerOrder k u)
      obtain ⟨hgrad_s, hgrad_eq⟩ := tsum_lintegral_intSlice (Wkp.iteratedGradient k u)
      have hsplit (n : ℤ) :
          ‖Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) (n + 1)) (k + 1) u‖ ^ 2 =
            ‖Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) (n + 1)) k
              (Wkp.lowerOrder k u)‖ ^ 2 +
            (∫⁻ x in (channelSlice (n : ℝ) (n + 1) : Set _),
              ‖Wkp.iteratedGradient k u x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
        rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k,
          Wkp.lowerOrder_restrictL, Wkp.iteratedGradient_restrictL, norm_sq_lp_restrict]
      simp_rw [hsplit]
      exact ⟨hlow_s.add hgrad_s, by
        rw [hlow_s.tsum_add hgrad_s, hlow_eq, hgrad_eq,
          ← Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u]⟩

private theorem lintegral_split {F : Type} [NormedAddCommGroup F]
    (g : Lp F 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))))
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∫⁻ x in (channelSlice a c : Set _), ‖g x‖ₑ ^ (2 : ℝ) ∂volume).toReal =
      (∫⁻ x in (channelSlice a b : Set _), ‖g x‖ₑ ^ (2 : ℝ) ∂volume).toReal +
      (∫⁻ x in (channelSlice b c : Set _), ‖g x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
  have hae : ((channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) ∪
      (channelSlice b c : Set (EuclideanSpace ℝ (Fin 2)))) =ᵐ[volume]
      (channelSlice a c : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hsub : ((channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) ∪
        (channelSlice b c : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
        (channelSlice a c : Set (EuclideanSpace ℝ (Fin 2))) :=
      union_subset (fun _ hp ↦ channelSlice_mono le_rfl hbc hp)
        (fun _ hp ↦ channelSlice_mono hab le_rfl hp)
    have hdiff : (channelSlice a c : Set _) \
        ((channelSlice a b : Set _) ∪ (channelSlice b c : Set _)) ⊆
        {p : EuclideanSpace ℝ (Fin 2) | p 0 = b} := by
      intro p ⟨hp, hpnot⟩; by_contra hne
      simp only [mem_union, SetLike.mem_coe, mem_channelSlice_iff, not_or] at hp hpnot
      rcases lt_or_gt_of_ne hne with h | h
      · exact hpnot.1 ⟨hp.1, h, hp.2.2⟩
      · exact hpnot.2 ⟨h, hp.2.1, hp.2.2⟩
    exact ae_eq_set.2 ⟨measure_mono_null (sdiff_eq_empty.2 hsub).subset measure_empty,
      measure_mono_null hdiff (volume_vertical_line_eq_zero b)⟩
  have hdisj : Disjoint (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))
      (channelSlice b c : Set (EuclideanSpace ℝ (Fin 2))) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2.1, h2.1]
  have hfin (x y : ℝ) : ∫⁻ p in (channelSlice x y : Set _), ‖g p‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ :=
    ne_top_of_le_ne_top (lintegral_lp_sq_ne_top g)
      (lintegral_mono_set (channelSlice_subset_channelStrip x y))
  rw [← setLIntegral_congr hae, lintegral_union (measurableSet_channelSlice _ _) hdisj,
    ENNReal.toReal_add (hfin _ _) (hfin _ _)]

private theorem lintegral_triple {F : Type} [NormedAddCommGroup F]
    (g : Lp F 2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2))))) (n : ℤ) :
    (∫⁻ x in (channelSlice ((n : ℝ) - 1) ((n : ℝ) + 2) : Set _), ‖g x‖ₑ ^ (2 : ℝ) ∂volume).toReal =
      (∫⁻ x in (channelSlice ((n - 1 : ℤ) : ℝ) ((n - 1 : ℤ) + 1) : Set _),
        ‖g x‖ₑ ^ (2 : ℝ) ∂volume).toReal +
      (∫⁻ x in (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set _), ‖g x‖ₑ ^ (2 : ℝ) ∂volume).toReal +
      (∫⁻ x in (channelSlice ((n + 1 : ℤ) : ℝ) ((n + 1 : ℤ) + 1) : Set _),
        ‖g x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
  have h1 := lintegral_split g (a := (n : ℝ) - 1) (b := (n : ℝ) + 1) (c := (n : ℝ) + 2)
    (by linarith) (by linarith)
  have h2 := lintegral_split g (a := (n : ℝ) - 1) (b := (n : ℝ)) (c := (n : ℝ) + 1)
    (by linarith) (by linarith)
  have heq2 : ((n - 1 : ℤ) : ℝ) + 1 = (n : ℝ) := by push_cast; ring
  have heq1 : ((n - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by push_cast; ring
  have heq4 : ((n + 1 : ℤ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have heq3 : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [heq2, heq1, heq4, heq3, h1, h2]

/-- **Exact triple-slice `ℓ²` norm identity for global `H^m(S)`.** -/
theorem tsum_norm_sq_tripleSlice (m : ℕ) (u : Wkp volume channelStrip 2 m) :
    Summable (fun n : ℤ ↦
      ‖Wkp.restrictL (channelSlice_le_channelStrip ((n : ℝ) - 1) ((n : ℝ) + 2)) m u‖ ^ 2) ∧
    (∑' n : ℤ,
      ‖Wkp.restrictL (channelSlice_le_channelStrip ((n : ℝ) - 1) ((n : ℝ) + 2)) m u‖ ^ 2) =
      3 * ‖u‖ ^ 2 := by
  have hpt : ∀ (k : ℕ) (v : Wkp volume channelStrip 2 k) (n : ℤ),
      ‖Wkp.restrictL (channelSlice_le_channelStrip ((n : ℝ) - 1) ((n : ℝ) + 2)) k v‖ ^ 2 =
        ‖Wkp.restrictL (channelSlice_le_channelStrip ((n - 1 : ℤ) : ℝ)
          ((n - 1 : ℤ) + 1)) k v‖ ^ 2 +
        ‖Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) k v‖ ^ 2 +
        ‖Wkp.restrictL (channelSlice_le_channelStrip ((n + 1 : ℤ) : ℝ)
          ((n + 1 : ℤ) + 1)) k v‖ ^ 2 := by
    intro k; induction k with
    | zero =>
        intro v n
        have hsq (a b : ℝ) : ‖Wkp.restrictL (channelSlice_le_channelStrip a b) 0 v‖ ^ 2 =
            (∫⁻ x in (channelSlice a b : Set _), ‖v x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
          rw [lp_norm_sq_eq_lintegral]; congr 1
          have hae := Wkp.value_restrictL_ae (channelSlice_le_channelStrip a b) 0 v
          rw [Wkp.value_zero, Wkp.value_zero] at hae
          exact lintegral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
        rw [hsq, hsq, hsq, hsq]; exact lintegral_triple v n
    | succ k ih =>
        intro v n
        have hlow := ih (Wkp.lowerOrder k v) n
        have hgrad := lintegral_triple (Wkp.iteratedGradient k v) n
        have hsp (a b : ℝ) :
            ‖Wkp.restrictL (channelSlice_le_channelStrip a b) (k + 1) v‖ ^ 2 =
              ‖Wkp.restrictL (channelSlice_le_channelStrip a b) k (Wkp.lowerOrder k v)‖ ^ 2 +
              (∫⁻ x in (channelSlice a b : Set _),
                ‖Wkp.iteratedGradient k v x‖ₑ ^ (2 : ℝ) ∂volume).toReal := by
          rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k,
            Wkp.lowerOrder_restrictL, Wkp.iteratedGradient_restrictL, norm_sq_lp_restrict]
        rw [hsp, hsp, hsp, hsp]; linarith
  obtain ⟨hs, heq⟩ := tsum_norm_sq_intSlice m u
  let f : ℤ → ℝ := fun n ↦ ‖Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) (n + 1)) m u‖ ^ 2
  have hs1 : Summable fun n : ℤ ↦ f (n - 1) := (Equiv.subRight (1 : ℤ)).summable_iff.2 hs
  have hs2 : Summable fun n : ℤ ↦ f (n + 1) := (Equiv.addRight (1 : ℤ)).summable_iff.2 hs
  have h1 : (∑' n : ℤ, f (n - 1)) = ‖u‖ ^ 2 :=
    (Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) f).trans heq
  have h2 : (∑' n : ℤ, f (n + 1)) = ‖u‖ ^ 2 :=
    (Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) f).trans heq
  simp_rw [hpt m u]
  refine ⟨(hs1.add hs).add hs2, ?_⟩
  rw [(hs1.add hs).tsum_add hs2, hs1.tsum_add hs, h1, h2, heq]; ring

/-- Smooth horizontal cutoff equal to `1` on `[-M, M]` and `0` outside `[-(M + 1), M + 1]`. -/
def cutoffXFn (M x : ℝ) : ℝ :=
  Real.smoothTransition (M + 1 - x) * Real.smoothTransition (M + 1 + x)

theorem cutoffXFn_def (M x : ℝ) :
    cutoffXFn M x = Real.smoothTransition (M + 1 - x) * Real.smoothTransition (M + 1 + x) := by rfl

theorem contDiff_cutoffXFn (M : ℝ) : ContDiff ℝ ∞ (cutoffXFn M) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

theorem cutoffXFn_nonneg (M x : ℝ) : 0 ≤ cutoffXFn M x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem cutoffXFn_le_one (M x : ℝ) : cutoffXFn M x ≤ 1 := by
  simpa only [cutoffXFn_def, one_mul] using mul_le_mul (Real.smoothTransition.le_one (M + 1 - x))
    (Real.smoothTransition.le_one (M + 1 + x)) (Real.smoothTransition.nonneg _) zero_le_one

theorem cutoffXFn_eq_one {M x : ℝ} (hx : |x| ≤ M) : cutoffXFn M x = 1 := by
  rw [abs_le] at hx
  rw [cutoffXFn_def, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem cutoffXFn_eq_zero {M x : ℝ} (hx : M + 1 ≤ |x|) : cutoffXFn M x = 0 := by
  rw [cutoffXFn_def]; rcases le_abs.1 hx with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (show M + 1 - x ≤ 0 by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (show M + 1 + x ≤ 0 by linarith), mul_zero]

private theorem cutoffX_mul_ae_eq_indicator (M : ℝ) (f : UniformLocalSobolev 0) :
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ cutoffXFn M (p 0) * f.toAEEqFun p)
      =ᵐ[volume.restrict (channelStrip : Set _)]
      (channelBox (M + 1) : Set _).indicator (fun p ↦ cutoffXFn M (p 0) * f.toAEEqFun p) := by
  filter_upwards [ae_restrict_mem measurableSet_channelStrip] with p hpS
  by_cases hpB : p ∈ (channelBox (M + 1) : Set _)
  · rw [indicator_of_mem hpB]
  · rw [indicator_of_notMem hpB, cutoffXFn_eq_zero (by
      by_contra hlt; push Not at hlt; rw [abs_lt] at hlt; exact hpB ⟨hlt.1, hlt.2, hpS⟩), zero_mul]

private theorem memLp_cutoffX_mul (M : ℝ) (f : UniformLocalSobolev 0) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ cutoffXFn M (p 0) * f.toAEEqFun p) 2
      (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ cutoffXFn M (p 0) * f.toAEEqFun p)
      (volume.restrict (channelStrip : Set _)) :=
    ((contDiff_cutoffXFn M).continuous.comp (EuclideanSpace.proj (0 : Fin 2)).continuous
      |>.aestronglyMeasurable).mul f.toAEEqFun.aestronglyMeasurable
  refine MemLp.ae_eq (cutoffX_mul_ae_eq_indicator M f).symm ?_
  rw [memLp_indicator_iff_restrict (measurableSet_channelSlice _ _).nullMeasurableSet,
    Measure.restrict_restrict (measurableSet_channelSlice _ _),
    inter_eq_left.2 (channelSlice_subset_channelStrip _ _)]
  have hfB : MemLp (f.toAEEqFun : EuclideanSpace ℝ (Fin 2) → ℝ) 2
      (volume.restrict (channelBox (M + 1) : Set _)) :=
    (Lp.memLp (Wkp.value 0 (f.slice (-(M + 1)) (M + 1)))).ae_eq (f.value_slice_ae _ _)
  refine hfB.mono (hmeas.mono_measure (Measure.restrict_mono_set volume
    (channelSlice_subset_channelStrip _ _))) (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (cutoffXFn_nonneg M (p 0))]
  exact mul_le_of_le_one_left (norm_nonneg (f.toAEEqFun p)) (cutoffXFn_le_one M (p 0))

/-- Smooth horizontal cutoff truncation `cutoffX M : 𝕏^0(S) →L[ℝ] L^2(S)`. -/
def cutoffX (M : ℝ) : UniformLocalSobolev 0 →L[ℝ] Wkp volume channelStrip 2 0 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_cutoffX_mul M f).toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_cutoffX_mul M (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_cutoffX_mul M f).toLp _) ((memLp_cutoffX_mul M g).toLp _),
          (memLp_cutoffX_mul M f).coeFn_toLp, (memLp_cutoffX_mul M g).coeFn_toLp,
          AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun] with p h1 h2 h3 h4 h5
        change ((memLp_cutoffX_mul M (f + g)).toLp _) p =
          ((memLp_cutoffX_mul M f).toLp _ + (memLp_cutoffX_mul M g).toLp _) p
        rw [h1, h2, Pi.add_apply, h3, h4, UniformLocalSobolev.toAEEqFun_add, h5, Pi.add_apply,
          mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_cutoffX_mul M (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_cutoffX_mul M f).toLp _), (memLp_cutoffX_mul M f).coeFn_toLp,
          AEEqFun.coeFn_smul c f.toAEEqFun] with p h1 h2 h3 h4
        change ((memLp_cutoffX_mul M (c • f)).toLp _) p = (c • (memLp_cutoffX_mul M f).toLp _) p
        rw [h1, h2, Pi.smul_apply, h3, UniformLocalSobolev.toAEEqFun_smul, h4, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, mul_left_comm] }
    ((Nat.ceil (2 * max ((M + 1) - -(M + 1)) 0) + 1 : ℕ) : ℝ) fun f ↦ by
      change ‖(memLp_cutoffX_mul M f).toLp _‖ ≤ _
      have hle : ‖(memLp_cutoffX_mul M f).toLp _‖ ≤ ‖f.slice (-(M + 1)) (M + 1)‖ := by
        rw [Lp.norm_toLp, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne ?_
        rw [eLpNorm_congr_ae (cutoffX_mul_ae_eq_indicator M f),
          eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_channelSlice _ _).nullMeasurableSet,
          Measure.restrict_restrict (measurableSet_channelSlice _ _),
          inter_eq_left.2 (channelSlice_subset_channelStrip _ _)]
        have hmeasB : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin 2) ↦ cutoffXFn M (p 0) * f.toAEEqFun p)
            (volume.restrict (channelBox (M + 1) : Set _)) :=
          (((contDiff_cutoffXFn M).continuous.comp
            (EuclideanSpace.proj (0 : Fin 2)).continuous).aestronglyMeasurable.mul
            f.toAEEqFun.aestronglyMeasurable).mono_measure
            (Measure.restrict_mono_set volume (channelSlice_subset_channelStrip _ _))
        refine eLpNorm_mono_ae hmeasB ?_
        filter_upwards [f.value_slice_ae (-(M + 1)) (M + 1)] with p hp
        rw [Wkp.value_zero] at hp
        rw [norm_mul, Real.norm_of_nonneg (cutoffXFn_nonneg M (p 0)), ← hp]
        exact mul_le_of_le_one_left (norm_nonneg _) (cutoffXFn_le_one M (p 0))
      exact hle.trans (f.norm_slice_le (-(M + 1)) (M + 1))

theorem cutoffX_ae (M : ℝ) (f : UniformLocalSobolev 0) :
    (Wkp.value 0 (cutoffX M f) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict channelStrip] fun p ↦ cutoffXFn M (p 0) * f.toAEEqFun p := by
  rw [Wkp.value_zero]; exact (memLp_cutoffX_mul M f).coeFn_toLp

theorem cutoffX_ae_eq_on_channelBox (M : ℝ) (f : UniformLocalSobolev 0) :
    (Wkp.value 0 (cutoffX M f) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelBox M)] f.toAEEqFun := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip (-M) M)
      (cutoffX_ae M f), ae_restrict_mem (measurableSet_channelSlice (-M) M)] with p hp hpB
  rw [hp, cutoffXFn_eq_one (abs_le.2 ⟨hpB.1.le, hpB.2.1.le⟩), one_mul]

/-- Uniform `𝕏^0` bound for smooth horizontal truncation: `‖f^{(M)}‖_{𝕏^0} ≤ ‖f‖_{𝕏^0}`. -/
theorem norm_ofWkpL_cutoffX_le (M : ℝ) (f : UniformLocalSobolev 0) :
    ‖UniformLocalSobolev.ofWkpL 0 (cutoffX M f)‖ ≤ ‖f‖ :=
  UniformLocalSobolev.norm_le_of_forall_unitSlice fun a ↦ by
    have hle : ‖(UniformLocalSobolev.ofWkpL 0 (cutoffX M f)).slice a (a + 1)‖ ≤
        ‖f.slice a (a + 1)‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [(UniformLocalSobolev.ofWkpL 0 (cutoffX M f)).value_slice_ae a (a + 1),
        f.value_slice_ae a (a + 1),
        ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a (a + 1))
          (cutoffX_ae M f)] with p h1 h2 h3
      rw [Wkp.value_zero] at h1 h2 h3
      rw [h1, UniformLocalSobolev.toAEEqFun_ofWkpL]
      have hval : ((Wkp.value 0 (cutoffX M f)).val : EuclideanSpace ℝ (Fin 2) → ℝ) p =
          (cutoffX M f : EuclideanSpace ℝ (Fin 2) → ℝ) p := by
        rw [Wkp.value_zero]
      rw [hval, h3, h2, norm_mul, Real.norm_of_nonneg (cutoffXFn_nonneg M (p 0))]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoffXFn_le_one M (p 0))
    exact hle.trans (f.norm_slice_unit_le a)

private theorem norm_le_of_tendsto_toWeakSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : ℕ → X} {x : X} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ k, ‖v k‖ ≤ C)
    (ht : Tendsto (fun k ↦ toWeakSpace ℝ X (v k)) atTop (𝓝 (toWeakSpace ℝ X x))) :
    ‖x‖ ≤ C := by
  by_cases hx : x = 0
  · simp [hx, hC]
  · obtain ⟨g, hg_norm, hg_x⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.2 hx)
    have hgt : Tendsto (fun k ↦ g (v k)) atTop (𝓝 (g x)) :=
      (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ X) g).continuousAt.tendsto.comp ht
    have hlim : ‖g x‖ ≤ C := le_of_tendsto hgt.norm (Eventually.of_forall fun k ↦
      (g.le_opNorm (v k)).trans (by rw [hg_norm, one_mul]; exact hv k))
    simpa [hg_x] using hlim

private theorem tendsto_toWeakSpace_map {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (R : X →L[ℝ] Y) {v : ℕ → X} {x : X}
    (ht : Tendsto (fun k ↦ toWeakSpace ℝ X (v k)) atTop (𝓝 (toWeakSpace ℝ X x))) :
    Tendsto (fun k ↦ toWeakSpace ℝ Y (R (v k))) atTop (𝓝 (toWeakSpace ℝ Y (R x))) :=
  (WeakSpace.map R).continuous.continuousAt.tendsto.comp ht

/-- **Diagonal slice weak compactness in `UniformLocalSobolev m`.** Every norm-bounded sequence
admits a subsequence converging weakly in `W^{m,2}(S_{-N, N})` for every `N : ℕ` to the slices
of a limit in `UniformLocalSobolev m`. -/
theorem exists_subseq_tendsto_toWeakSpace_channelBox (m : ℕ)
    {u : ℕ → UniformLocalSobolev m} (hu : IsBounded (Set.range u)) :
    ∃ (uLim : UniformLocalSobolev m) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ N : ℕ, Tendsto (fun k ↦ toWeakSpace ℝ (Wkp volume (channelBox (N : ℝ)) 2 m)
          ((u (φ k)).slice (-(N : ℝ)) (N : ℝ)))
        atTop (𝓝 (toWeakSpace ℝ (Wkp volume (channelBox (N : ℝ)) 2 m)
          (uLim.slice (-(N : ℝ)) (N : ℝ)))) := by
  obtain ⟨C₀, hC₀⟩ := isBounded_iff_forall_norm_le.1 hu
  set C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have huC (k : ℕ) : ‖u k‖ ≤ C := (hC₀ _ ⟨k, rfl⟩).trans (le_max_left _ _)
  have hstep : ∀ (N : ℕ) (ψ : ℕ → ℕ),
      ∃ (w : Wkp volume (channelBox (N + 1 : ℝ)) 2 m) (η : ℕ → ℕ), StrictMono η ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (Wkp volume (channelBox (N + 1 : ℝ)) 2 m)
            ((u (ψ (η k))).slice (-(N + 1 : ℝ)) (N + 1 : ℝ)))
          atTop (𝓝 (toWeakSpace ℝ (Wkp volume (channelBox (N + 1 : ℝ)) 2 m) w)) := fun N ψ ↦ by
    have hbd : IsBounded (Set.range fun k ↦ (u (ψ k)).slice (-(N + 1 : ℝ)) (N + 1 : ℝ)) :=
      isBounded_iff_forall_norm_le.2 ⟨_, by
        rintro _ ⟨k, rfl⟩
        exact ((u (ψ k)).norm_slice_le (-(N + 1 : ℝ)) (N + 1 : ℝ)).trans
          (mul_le_mul_of_nonneg_left (huC (ψ k)) (Nat.cast_nonneg _))⟩
    exact Wkp.exists_subseq_tendsto_toWeakSpace (p := 2) (by norm_num) ENNReal.ofNat_ne_top m hbd
  let seq : ℕ → { f : ℕ → ℕ // StrictMono f } := Nat.rec ⟨id, strictMono_id⟩ fun N prev ↦
    ⟨prev.val ∘ (hstep N prev.val).choose_spec.choose,
      prev.property.comp (hstep N prev.val).choose_spec.choose_spec.1⟩
  let limBox (N : ℕ) : Wkp volume (channelBox (N + 1 : ℝ)) 2 m := (hstep N (seq N).val).choose
  have hlimBox (N : ℕ) := (hstep N (seq N).val).choose_spec.choose_spec.2
  have hstep_sub (N : ℕ) : ∃ η : ℕ → ℕ, StrictMono η ∧ (seq (N + 1)).val = (seq N).val ∘ η :=
    ⟨(hstep N (seq N).val).choose_spec.choose, (hstep N (seq N).val).choose_spec.choose_spec.1, rfl⟩
  have hsub_ge (N d : ℕ) : ∃ η : ℕ → ℕ, StrictMono η ∧ (seq (N + d)).val = (seq N).val ∘ η := by
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
        obtain ⟨η₁, hη₁, heq₁⟩ := ih; obtain ⟨η₂, hη₂, heq₂⟩ := hstep_sub (N + d)
        exact ⟨η₁ ∘ η₂, hη₁.comp hη₂, by rw [← Nat.add_assoc, heq₂, heq₁]; rfl⟩
  let φ : ℕ → ℕ := fun k ↦ (seq (k + 1)).val k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨η, hη, heq⟩ := hstep_sub (k + 1)
    change (seq (k + 1)).val k < (seq (k + 2)).val (k + 1)
    rw [heq, Function.comp_apply]
    exact (seq (k + 1)).property (lt_of_lt_of_le (Nat.lt_succ_self k) (hη.id_le (k + 1)))
  have hdiag (N : ℕ) :
      Tendsto (fun k ↦ toWeakSpace ℝ (Wkp volume (channelBox (N + 1 : ℝ)) 2 m)
          ((u (φ k)).slice (-(N + 1 : ℝ)) (N + 1 : ℝ)))
        atTop (𝓝 (toWeakSpace ℝ (Wkp volume (channelBox (N + 1 : ℝ)) 2 m) (limBox N))) := by
    rw [← tendsto_add_atTop_iff_nat N]
    have hidx (j : ℕ) : ∃ r : ℕ, j + N ≤ r ∧ φ (j + N) = (seq (N + 1)).val r := by
      obtain ⟨η, hη, heq⟩ := hsub_ge (N + 1) j
      refine ⟨η (j + N), hη.id_le _, ?_⟩
      change (seq (j + N + 1)).val (j + N) = (seq (N + 1)).val (η (j + N))
      rw [show j + N + 1 = (N + 1) + j by omega, heq, Function.comp_apply]
    choose r hr_ge hr_eq using hidx
    have hlimBox' :
        Tendsto (fun k ↦ toWeakSpace ℝ (Wkp volume (channelBox (N + 1 : ℝ)) 2 m)
            ((u ((seq (N + 1)).val k)).slice (-(N + 1 : ℝ)) (N + 1 : ℝ)))
          atTop (𝓝 (toWeakSpace ℝ (Wkp volume (channelBox (N + 1 : ℝ)) 2 m) (limBox N))) :=
      hlimBox N
    simpa only [Function.comp_def, hr_eq] using hlimBox'.comp
      (tendsto_atTop_mono hr_ge (tendsto_atTop_atTop.2 fun b ↦
        ⟨b, fun j hj ↦ hj.trans (Nat.le_add_right j N)⟩))
  have hcompat : ∀ {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂),
      Wkp.restrictL (channelBox_mono_nat hN) m (limBox N₂) = limBox N₁ := by
    intro N₁ N₂ hN
    have hle : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.2 hN
    have h1 : -((N₂ : ℝ) + 1) ≤ -((N₁ : ℝ) + 1) := by linarith
    have h2 : (N₁ : ℝ) + 1 ≤ (N₂ : ℝ) + 1 := by linarith
    let R := Wkp.restrictL (mu := volume) (p := 2) (channelSlice_mono h1 h2) m
    have hstepEq : R (limBox N₂) = limBox N₁ :=
      (toWeakSpace ℝ _).injective (tendsto_nhds_unique
        (by simpa only [R, UniformLocalSobolev.restrictL_slice _ h1 h2] using
          tendsto_toWeakSpace_map R (hdiag N₂))
        (hdiag N₁))
    exact hstepEq
  obtain ⟨fAE, hloc, hbox⟩ := glueBoxesWkp limBox hcompat
  have hbdd : BddAbove (Set.range fun a : ℝ ↦ ‖sliceWkp hloc a (a + 1)‖) := by
    refine ⟨C, ?_⟩; rintro _ ⟨a, rfl⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (max |a| |a + 1|)
    have ha : (-(N + 1 : ℝ)) ≤ a := by linarith [neg_abs_le a, le_max_left |a| |a + 1|]
    have hb : a + 1 ≤ (N + 1 : ℝ) := by linarith [le_abs_self (a + 1), le_max_right |a| |a + 1|]
    dsimp only; rw [← restrictL_sliceWkp hloc ha hb, hbox N]
    let R := Wkp.restrictL (mu := volume) (p := 2) (channelSlice_mono ha hb) m
    exact norm_le_of_tendsto_toWeakSpace hC_nonneg
      (fun k ↦ ((u (φ k)).norm_slice_unit_le a).trans (huC (φ k)))
      (by simpa only [R, UniformLocalSobolev.restrictL_slice _ ha hb] using
        tendsto_toWeakSpace_map R (hdiag N))
  let uLim : UniformLocalSobolev m := ⟨fAE, hloc, hbdd⟩
  refine ⟨uLim, φ, hφ_mono, fun N ↦ ?_⟩
  cases N with
  | zero =>
      have h0 (v : Wkp volume (channelBox ((0 : ℕ) : ℝ)) 2 m) : v = 0 := by
        apply Wkp.ext m; apply Lp.ext
        refine (ae_restrict_iff' (measurableSet_channelSlice _ _)).2
          (Eventually.of_forall fun x hx ↦ ?_)
        rw [coe_channelSlice_eq_empty (by simp)] at hx; exact hx.elim
      have heq : (fun k ↦ toWeakSpace ℝ _ ((u (φ k)).slice (-((0 : ℕ) : ℝ)) ((0 : ℕ) : ℝ))) =
          fun _ ↦ toWeakSpace ℝ _ (uLim.slice (-((0 : ℕ) : ℝ)) ((0 : ℕ) : ℝ)) := by
        ext k; exact congrArg (toWeakSpace ℝ _) ((h0 _).trans (h0 _).symm)
      rw [heq]; exact tendsto_const_nhds
  | succ N =>
      have hsub : ∀ R : ℝ, R = (N : ℝ) + 1 →
          Tendsto (fun k ↦ toWeakSpace ℝ (Wkp volume (channelBox R) 2 m)
              ((u (φ k)).slice (-R) R))
            atTop (𝓝 (toWeakSpace ℝ (Wkp volume (channelBox R) 2 m) (uLim.slice (-R) R))) := by
        rintro _ rfl
        have hlimEq : uLim.slice (-((N : ℝ) + 1)) ((N : ℝ) + 1) = limBox N := hbox N
        simpa only [hlimEq] using hdiag N
      exact hsub _ (Nat.cast_succ N)

end SliceL2AndCompactness

end TauCeti.PDE.ChannelStokes
