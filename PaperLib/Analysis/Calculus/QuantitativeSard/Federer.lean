/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.FinInsertNth
import TauCeti.Analysis.Calculus.ContDiff.Pi
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Measure.LocallyNull

/-!
# Quantitative Sard–Federer Theorem

This file establishes Federer's quantitative refinement of the Morse–Sard theorem
(Federer 1969, §3.4.3; Sard 1958, Theorem 1) for finite-dimensional real normed spaces,
bounding the Hausdorff dimension of images of rank-deficient strata of `C^r` maps.

## Main declarations

* `MeasureTheory.FiberFlatAlong`: uniform fiberwise flatness of order `r` along a `C¹`
  fiber-preserving parametrization `ψ (u, t) = (u, φ (u, t))`.
* `MeasureTheory.exists_fiber_morse_decomp`: the fiber-preserving Morse vanishing lemma,
  covering any subset of `(Fin q → ℝ) × (Fin k → ℝ)` by countably many `C¹` fiber-preserving
  disks of fiber dimension `d ≤ k` along which every `C^r` vanishing function is fiber-flat of
  order `r`.
* `MeasureTheory.hausdorffMeasure_image_fiberMap_eq_zero`: anisotropic box-covering bound
  showing that `μH[q + k / r] (F '' A) = 0` for a fiber map `F (u, v) = (u, g (u, v))` of class
  `C^r` (`1 ≤ r`, `1 ≤ k`) whose fiber derivative `D_v g` vanishes on `A`.
* `MeasureTheory.hausdorffMeasure_image_rank_le_eq_zero`: **Quantitative Sard–Federer Theorem**
  for the rank-at-most-`q` locus `{x ∈ U | finrank (range (fderiv ℝ f x)) ≤ q}` of a `C^r` map
  `f : E → F` on an open set `U ⊆ E` with `q < finrank ℝ E` and
  `q + (finrank ℝ E - q) / r ≤ s`.
* `MeasureTheory.hausdorffMeasure_criticalValuesOn_eq_zero_of_le` and
  `MeasureTheory.hausdorffMeasure_criticalValues_eq_zero_of_le`: Hausdorff measure zero of the
  critical values at exponent `s ≥ (finrank ℝ F - 1) + (finrank ℝ E - finrank ℝ F + 1) / r`.
* `MeasureTheory.hausdorffMeasure_image_eq_zero_of_finrank_lt` and
  `MeasureTheory.hausdorffMeasure_range_eq_zero_of_finrank_lt`: Hausdorff measure zero of the
  image of a `C¹` map for every exponent `s > finrank ℝ E`.
-/

public section

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Metric Module Set Filter Topology
open scoped ContDiff NNReal ENNReal

namespace MeasureTheory

/-! ### Section 1: Fiber-Preserving Morse Vanishing Lemma -/

/-- Uniform fiberwise flatness of order `r` for a real-valued function `h` on
`(Fin q → ℝ) × (Fin k → ℝ)` along a fiber-preserving parametrization `(u, t) ↦ (u, φ (u, t))`
over `closedBall c 1 ×ˢ closedBall 0 1` relative to a subset `S`. -/
def FiberFlatAlong {q k d : ℕ} (c : Fin q → ℝ)
    (φ : (Fin q → ℝ) × (Fin d → ℝ) → (Fin k → ℝ))
    (S : Set ((Fin q → ℝ) × (Fin k → ℝ))) (r : ℕ)
    (h : (Fin q → ℝ) × (Fin k → ℝ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ closedBall c 1, ∀ t₀ ∈ closedBall (0 : Fin d → ℝ) 1,
      ∀ t₁ ∈ closedBall (0 : Fin d → ℝ) 1,
        (u, φ (u, t₀)) ∈ S → ‖t₁ - t₀‖ < δ →
          |h (u, φ (u, t₁))| ≤ ε * ‖t₁ - t₀‖ ^ r

/-- Definitional characterization of `FiberFlatAlong`. -/
@[simp]
theorem fiberFlatAlong_iff {q k d : ℕ} {c : Fin q → ℝ}
    {φ : (Fin q → ℝ) × (Fin d → ℝ) → (Fin k → ℝ)}
    {S : Set ((Fin q → ℝ) × (Fin k → ℝ))} {r : ℕ}
    {h : (Fin q → ℝ) × (Fin k → ℝ) → ℝ} :
    FiberFlatAlong c φ S r h ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ u ∈ closedBall c 1, ∀ t₀ ∈ closedBall (0 : Fin d → ℝ) 1,
          ∀ t₁ ∈ closedBall (0 : Fin d → ℝ) 1,
            (u, φ (u, t₀)) ∈ S → ‖t₁ - t₀‖ < δ →
              |h (u, φ (u, t₁))| ≤ ε * ‖t₁ - t₀‖ ^ r :=
  Iff.rfl

/-- A piece of a fiber-preserving Morse decomposition of `(Fin q → ℝ) × (Fin k → ℝ)`. -/
private structure FiberPiece (q k : ℕ) where
  /-- The subset carried by the fiber-preserving disk. -/
  carrier : Set ((Fin q → ℝ) × (Fin k → ℝ))
  /-- Center of the closed unit ball in the base parameter `u : Fin q → ℝ`. -/
  center : Fin q → ℝ
  /-- Dimension of the fiber parameter `t : Fin d → ℝ`. -/
  dimension : ℕ
  /-- Fiber component `φ (u, t)` of the fiber-preserving parametrization
  `(u, t) ↦ (u, φ (u, t))`. -/
  parametrization : (Fin q → ℝ) × (Fin dimension → ℝ) → (Fin k → ℝ)

/-- A fiber piece carries part of `A` with fiber parameter dimension `d ≤ k` and a `C¹`
parametrization covering `p.carrier` over `closedBall p.center 1 ×ˢ closedBall 0 1`. -/
private def FiberCarries {q k : ℕ} (A : Set ((Fin q → ℝ) × (Fin k → ℝ)))
    (p : FiberPiece q k) : Prop :=
  p.carrier ⊆ A ∧ p.dimension ≤ k ∧ ContDiff ℝ 1 p.parametrization ∧
    p.carrier ⊆ (fun x : (Fin q → ℝ) × (Fin p.dimension → ℝ) ↦ (x.1, p.parametrization x)) ''
      (closedBall p.center 1 ×ˢ closedBall (0 : Fin p.dimension → ℝ) 1)

/-- `B` admits a countable fiber-preserving Morse decomposition of order `r` relative to `A`. -/
private def HasFiberDecompRel {q k : ℕ} (r : ℕ)
    (A B : Set ((Fin q → ℝ) × (Fin k → ℝ))) : Prop :=
  ∃ P : Set (FiberPiece q k), P.Countable ∧ B ⊆ ⋃ p ∈ P, p.carrier ∧
    (∀ p ∈ P, FiberCarries A p) ∧
    ∀ h : (Fin q → ℝ) × (Fin k → ℝ) → ℝ, ContDiff ℝ r h → (∀ x ∈ A, h x = 0) →
      ∀ p ∈ P, FiberFlatAlong p.center p.parametrization p.carrier r h

private lemma HasFiberDecompRel.mono_right {q k r : ℕ}
    {A B B' : Set ((Fin q → ℝ) × (Fin k → ℝ))} (h : HasFiberDecompRel r A B) (hB : B' ⊆ B) :
    HasFiberDecompRel r A B' := by
  obtain ⟨P, hP, hcov, hcar, hflat⟩ := h
  exact ⟨P, hP, hB.trans hcov, hcar, hflat⟩

private lemma hasFiberDecompRel_iUnion {q k r : ℕ} {A : Set ((Fin q → ℝ) × (Fin k → ℝ))}
    {ι : Type*} {I : Set ι} {B : ι → Set ((Fin q → ℝ) × (Fin k → ℝ))}
    (hI : I.Countable) (h : ∀ i ∈ I, HasFiberDecompRel r A (B i)) :
    HasFiberDecompRel r A (⋃ i ∈ I, B i) := by
  classical
  have := hI.to_subtype
  choose P hP hcov hcar hflat using fun i : ↥I ↦ h i i.property
  refine ⟨⋃ i : ↥I, P i, countable_iUnion hP, ?_, ?_, ?_⟩
  · refine iUnion₂_subset fun i hi x hx ↦ ?_
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hcov ⟨i, hi⟩ hx)
    exact mem_iUnion₂.mpr ⟨p, mem_iUnion.mpr ⟨⟨i, hi⟩, hp⟩, hxp⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact hcar i p hi
  · intro f hf hf0 p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact hflat i f hf hf0 p hi

private lemma HasFiberDecompRel.union {q k r : ℕ}
    {A B₁ B₂ : Set ((Fin q → ℝ) × (Fin k → ℝ))}
    (h₁ : HasFiberDecompRel r A B₁) (h₂ : HasFiberDecompRel r A B₂) :
    HasFiberDecompRel r A (B₁ ∪ B₂) := by
  have hcov : B₁ ∪ B₂ ⊆ ⋃ b ∈ (univ : Set Bool), (fun b ↦ if b then B₁ else B₂) b := by
    rintro x (hx | hx)
    · exact mem_iUnion₂.mpr ⟨true, mem_univ _, by simpa using hx⟩
    · exact mem_iUnion₂.mpr ⟨false, mem_univ _, by simpa using hx⟩
  refine (hasFiberDecompRel_iUnion countable_univ ?_).mono_right hcov
  rintro (_ | _) _
  · simpa using h₂
  · simpa using h₁

/-- **Fiberwise mean-value order-raising lemma.** If every fiber partial derivative
`x ↦ fderiv ℝ h x (0, Pi.single j 1)` is fiber-flat of order `r` along `φ` on `S`, then the
increment `|h (u, φ (u, t₁)) - h (u, φ (u, t₀))|` is uniformly `o(‖t₁ - t₀‖ ^ (r + 1))` at fixed
`u ∈ closedBall c 1`. -/
private lemma abs_sub_le_of_fiberFlatAlong_vDeriv {q k d r : ℕ} {c : Fin q → ℝ}
    {φ : (Fin q → ℝ) × (Fin d → ℝ) → (Fin k → ℝ)} (hφ : ContDiff ℝ 1 φ)
    {S : Set ((Fin q → ℝ) × (Fin k → ℝ))} {h : (Fin q → ℝ) × (Fin k → ℝ) → ℝ}
    (hh : Differentiable ℝ h)
    (hflat : ∀ j : Fin k, FiberFlatAlong c φ S r fun x ↦ fderiv ℝ h x (0, Pi.single j (1 : ℝ))) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ closedBall c 1, ∀ t₀ ∈ closedBall (0 : Fin d → ℝ) 1,
        ∀ t₁ ∈ closedBall (0 : Fin d → ℝ) 1,
          (u, φ (u, t₀)) ∈ S → ‖t₁ - t₀‖ < δ →
            |h (u, φ (u, t₁)) - h (u, φ (u, t₀))| ≤ ε * ‖t₁ - t₀‖ ^ (r + 1) := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hK : IsCompact (closedBall c 1 ×ˢ closedBall (0 : Fin d → ℝ) 1) :=
    (isCompact_closedBall c 1).prod (isCompact_closedBall 0 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hφ.continuous_fderiv (by simp)).continuousOn
  set C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hCC' : ∀ p ∈ closedBall c 1 ×ˢ closedBall (0 : Fin d → ℝ) 1, ‖fderiv ℝ φ p‖ ≤ C' :=
    fun p hp ↦ (hC p hp).trans (le_max_left _ _)
  intro ε hε
  set ε' : ℝ := ε / ((k : ℝ) * C' + 1)
  have hε' : 0 < ε' := by positivity
  choose d_j hd_j hd_spec using fun j : Fin k ↦ hflat j ε' hε'
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j : Fin k, δ ≤ d_j j := by
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin k)) with h0 | hne
    · exact ⟨1, one_pos, fun j ↦ absurd (Finset.mem_univ j) (by simp [h0])⟩
    · exact ⟨Finset.univ.inf' hne d_j, (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hd_j j,
        fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)⟩
  refine ⟨δ, hδ, fun u hu t₀ ht₀ t₁ ht₁ hS hdist ↦ ?_⟩
  let γ : ℝ → (Fin q → ℝ) × (Fin k → ℝ) := fun s ↦ (u, φ (u, t₀ + s • (t₁ - t₀)))
  let curve : ℝ → (Fin q → ℝ) × (Fin d → ℝ) := fun s ↦ (u, t₀ + s • (t₁ - t₀))
  let g : ℝ → ℝ := h ∘ γ
  let g' : ℝ → ℝ := fun s ↦
    fderiv ℝ h (γ s) (0, fderiv ℝ φ (curve s) (0, t₁ - t₀))
  have hcurve (s : ℝ) : HasDerivAt curve (0, t₁ - t₀) s := by
    have hline : HasDerivAt (fun s : ℝ ↦ t₀ + s • (t₁ - t₀)) (t₁ - t₀) s := by
      simpa using ((hasDerivAt_id s).smul_const (t₁ - t₀)).const_add t₀
    exact (hasDerivAt_const s u).prodMk hline
  have hgd (s : ℝ) : HasDerivAt g (g' s) s := by
    have hγ : HasDerivAt γ (0, fderiv ℝ φ (curve s) (0, t₁ - t₀)) s :=
      (hasDerivAt_const s u).prodMk ((hφd (curve s)).hasFDerivAt.comp_hasDerivAt s (hcurve s))
    exact (hh (γ s)).hasFDerivAt.comp_hasDerivAt s hγ
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖g' s‖ ≤ ε * ‖t₁ - t₀‖ ^ (r + 1) := by
    intro s hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hts : t₀ + s • (t₁ - t₀) ∈ closedBall (0 : Fin d → ℝ) 1 :=
      (convex_closedBall (0 : Fin d → ℝ) 1).add_smul_sub_mem ht₀ ht₁ hs1
    have hts_dist : ‖(t₀ + s • (t₁ - t₀)) - t₀‖ ≤ ‖t₁ - t₀‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2.le
    have hcoord : ∀ j : Fin k,
        |fderiv ℝ h (γ s) (0, Pi.single j (1 : ℝ))| ≤ ε' * ‖t₁ - t₀‖ ^ r := by
      intro j
      have hf := hd_spec j u hu t₀ ht₀ (t₀ + s • (t₁ - t₀)) hts hS
        (lt_of_le_of_lt hts_dist (lt_of_lt_of_le hdist (hδle j)))
      exact hf.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hts_dist r) hε'.le)
    let L : (Fin k → ℝ) →L[ℝ] ℝ :=
      (fderiv ℝ h (γ s)).comp (ContinuousLinearMap.inr ℝ (Fin q → ℝ) (Fin k → ℝ))
    have hLcoord : ∀ j : Fin k, |L (Pi.single j (1 : ℝ))| ≤ ε' * ‖t₁ - t₀‖ ^ r := fun j ↦ by
      simpa [L] using hcoord j
    have hvnorm : ‖fderiv ℝ φ (curve s) (0, t₁ - t₀)‖ ≤ C' * ‖t₁ - t₀‖ := by
      calc ‖fderiv ℝ φ (curve s) (0, t₁ - t₀)‖
          ≤ ‖fderiv ℝ φ (curve s)‖ * ‖((0 : Fin q → ℝ), t₁ - t₀)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ φ (curve s)‖ * ‖t₁ - t₀‖ := by simp [Prod.norm_def]
        _ ≤ C' * ‖t₁ - t₀‖ :=
            mul_le_mul_of_nonneg_right (hCC' (curve s) ⟨hu, hts⟩) (norm_nonneg _)
    have hstep : |L (fderiv ℝ φ (curve s) (0, t₁ - t₀))| ≤
        (k : ℝ) * ‖fderiv ℝ φ (curve s) (0, t₁ - t₀)‖ * (ε' * ‖t₁ - t₀‖ ^ r) := by
      set v := fderiv ℝ φ (curve s) (0, t₁ - t₀)
      have hv_eq : v = ∑ j : Fin k, v j • Pi.single j (1 : ℝ) := by
        simpa [smul_eq_mul, mul_one] using pi_eq_sum_univ' v
      calc |L v| = |∑ j : Fin k, v j * L (Pi.single j (1 : ℝ))| := by
            conv_lhs => rw [hv_eq, _root_.map_sum]
            simp [map_smul, smul_eq_mul]
        _ ≤ ∑ j : Fin k, |v j * L (Pi.single j (1 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin k, |v j| * |L (Pi.single j (1 : ℝ))| := by
            simp only [abs_mul]
        _ ≤ ∑ _j : Fin k, ‖v‖ * (ε' * ‖t₁ - t₀‖ ^ r) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_ (hLcoord j) (abs_nonneg _)
              (norm_nonneg _)
            simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
        _ = (k : ℝ) * ‖v‖ * (ε' * ‖t₁ - t₀‖ ^ r) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [Real.norm_eq_abs]
    calc |g' s| = |L (fderiv ℝ φ (curve s) (0, t₁ - t₀))| := rfl
      _ ≤ (k : ℝ) * ‖fderiv ℝ φ (curve s) (0, t₁ - t₀)‖ * (ε' * ‖t₁ - t₀‖ ^ r) := hstep
      _ ≤ (k : ℝ) * (C' * ‖t₁ - t₀‖) * (ε' * ‖t₁ - t₀‖ ^ r) := by gcongr
      _ = ((k : ℝ) * C' * ε') * ‖t₁ - t₀‖ ^ (r + 1) := by ring
      _ ≤ ε * ‖t₁ - t₀‖ ^ (r + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [show ε' = ε / ((k : ℝ) * C' + 1) from rfl, mul_div_assoc',
            div_le_iff₀ (by positivity)]
          nlinarith [show 0 ≤ (k : ℝ) * C' by positivity]
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ ↦ (hgd s).hasDerivWithinAt) hbound
  simpa [g, γ, Real.norm_eq_abs] using hmv

/-- **Fiber-preserving `C^r` graph chart.** Near a point `x₀ = (u₀, v₀)` where a `C^r` (`1 ≤ r`)
function `w` vanishes and has a nonzero fiber partial derivative in coordinate `i`, every zero of
`w` lies on the graph `(u, Fin.insertNth i (θ (u, v')) v')` of a globally `C^r` function `θ`. -/
private lemma exists_fiber_graph {q m r : ℕ} (hr : 1 ≤ r)
    {w : (Fin q → ℝ) × (Fin (m + 1) → ℝ) → ℝ} {x₀ : (Fin q → ℝ) × (Fin (m + 1) → ℝ)}
    (hw : ContDiff ℝ r w) (hx₀ : w x₀ = 0)
    (i : Fin (m + 1)) (hi : fderiv ℝ w x₀ (0, Pi.single i (1 : ℝ)) ≠ 0) :
    ∃ θ : (Fin q → ℝ) × (Fin m → ℝ) → ℝ, ContDiff ℝ r θ ∧
      ∀ᶠ x in 𝓝 x₀, w x = 0 →
        x = (x.1, Fin.insertNth (α := fun _ ↦ ℝ) i (θ (x.1, Fin.removeNth i x.2))
          (Fin.removeNth i x.2)) := by
  classical
  have hrne : ((r : ℕ) : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]
    omega
  have hdiff : Differentiable ℝ w := hw.differentiable hrne
  let Φ : (Fin q → ℝ) × (Fin (m + 1) → ℝ) → (Fin q → ℝ) × (Fin (m + 1) → ℝ) :=
    fun x ↦ (x.1, Function.update x.2 i (w x))
  let DΦ : ((Fin q → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ] ((Fin q → ℝ) × (Fin (m + 1) → ℝ)) :=
    (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (Fin (m + 1) → ℝ)).prod
      (ContinuousLinearMap.pi fun j : Fin (m + 1) ↦
        if j = i then fderiv ℝ w x₀
        else (ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (Fin (m + 1) → ℝ)))
  have hDΦ_inj : Function.Injective DΦ := by
    intro a b hab
    rw [← sub_eq_zero]
    set z := a - b
    have h0 : DΦ z = 0 := by rw [map_sub, hab, sub_self]
    have hz1 : z.1 = 0 := congrArg Prod.fst h0
    have hz2 : ∀ j : Fin (m + 1), j ≠ i → z.2 j = 0 := by
      intro j hj
      have := congrFun (congrArg Prod.snd h0) j
      simpa [DΦ, hj] using this
    have hz2_eq : z.2 = z.2 i • Pi.single i (1 : ℝ) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hz2 j hj, hj]
    have hwi : fderiv ℝ w x₀ z = 0 := by
      have := congrFun (congrArg Prod.snd h0) i
      simpa [DΦ] using this
    have hz_eq : z = z.2 i • ((0 : Fin q → ℝ), Pi.single i (1 : ℝ)) :=
      Prod.ext (by simp [hz1]) (by simpa using hz2_eq)
    rw [hz_eq, map_smul, smul_eq_mul] at hwi
    have hzi : z.2 i = 0 := (mul_eq_zero.mp hwi).resolve_right hi
    rw [hz_eq, hzi, zero_smul]
  let Le : ((Fin q → ℝ) × (Fin (m + 1) → ℝ)) ≃L[ℝ] ((Fin q → ℝ) × (Fin (m + 1) → ℝ)) :=
    (LinearEquiv.ofInjectiveEndo (DΦ : _ →ₗ[ℝ] _) hDΦ_inj).toContinuousLinearEquiv
  have hΦc : ContDiffAt ℝ r Φ x₀ := by
    refine contDiff_fst.contDiffAt.prodMk ?_
    refine contDiffAt_pi.mpr fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa [Function.update_self] using hw.contDiffAt
    · simpa [Function.update_of_ne hj, Function.comp_def] using
        ((contDiff_apply (𝕜 := ℝ) (F' := fun _ ↦ ℝ) j).comp contDiff_snd).contDiffAt
  have hΦd : HasFDerivAt Φ (Le : _ →L[ℝ] _) x₀ := by
    have hLe : (Le : _ →L[ℝ] _) = DΦ := by ext <;> rfl
    rw [hLe]
    refine hasFDerivAt_fst.prodMk (hasFDerivAt_pi.mpr fun j ↦ ?_)
    rcases eq_or_ne j i with rfl | hj
    · simpa [DΦ, Function.update_self] using (hdiff x₀).hasFDerivAt
    · simpa [DΦ, Function.update_of_ne hj, hj, Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) j).hasFDerivAt.comp x₀
          (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin q → ℝ) (F := Fin (m + 1) → ℝ) (p := x₀))
  set Ψ := hΦc.localInverse hΦd hrne
  have hΨc : ContDiffAt ℝ r Ψ (Φ x₀) := hΦc.to_localInverse hΦd hrne
  have hleft : ∀ᶠ x in 𝓝 x₀, Ψ (Φ x) = x :=
    (hΦc.hasStrictFDerivAt hΦd hrne).eventually_left_inverse
  have hkey : ∀ x : (Fin q → ℝ) × (Fin (m + 1) → ℝ), w x = 0 →
      Φ x = (x.1, Fin.insertNth (α := fun _ ↦ ℝ) i (0 : ℝ) (Fin.removeNth i x.2)) := by
    intro x hx
    simp [Φ, hx, Fin.insertNth_removeNth]
  let emb : (Fin q → ℝ) × (Fin m → ℝ) → (Fin q → ℝ) × (Fin (m + 1) → ℝ) :=
    fun y ↦ (y.1, Fin.insertNth (α := fun _ ↦ ℝ) i (0 : ℝ) y.2)
  have hembc : ContDiff ℝ r emb :=
    contDiff_fst.prodMk (contDiff_const.finInsertNth i contDiff_snd)
  have hembx₀ : emb (x₀.1, Fin.removeNth i x₀.2) = Φ x₀ := (hkey x₀ hx₀).symm
  have hθ₀ : ContDiffAt ℝ r (fun y : (Fin q → ℝ) × (Fin m → ℝ) ↦ (Ψ (emb y)).2 i)
      (x₀.1, Fin.removeNth i x₀.2) := by
    have hcomp : ContDiffAt ℝ r (fun y ↦ Ψ (emb y)) (x₀.1, Fin.removeNth i x₀.2) :=
      (hembx₀.symm ▸ hΨc).comp _ hembc.contDiffAt
    exact ((contDiff_apply (𝕜 := ℝ) (F' := fun _ ↦ ℝ) i).comp contDiff_snd).contDiffAt.comp _ hcomp
  obtain ⟨θ, hθc, -, hθeq⟩ := hθ₀.exists_contDiff_eventuallyEq_of_finiteDimensional r
  refine ⟨θ, hθc, ?_⟩
  have hcont : ContinuousAt
      (fun x : (Fin q → ℝ) × (Fin (m + 1) → ℝ) ↦ (x.1, Fin.removeNth (α := fun _ ↦ ℝ) i x.2))
      x₀ :=
    (continuous_fst.prodMk
      (continuous_pi fun j ↦ (continuous_apply _).comp continuous_snd)).continuousAt
  filter_upwards [hleft, hcont hθeq] with x hxinv hxθ hw0
  have hΦx : Φ x = emb (x.1, Fin.removeNth i x.2) := hkey x hw0
  rw [hΦx] at hxinv
  have hθx : θ (x.1, Fin.removeNth i x.2) = x.2 i := by rw [hxθ, hxinv]
  exact Prod.ext rfl (by rw [hθx, Fin.insertNth_self_removeNth])

/-- Every vector lies in the closed unit ball around its coordinatewise integer floor. -/
private lemma mem_closedBall_floor {n : ℕ} (x : Fin n → ℝ) :
    x ∈ closedBall (fun j ↦ (⌊x j⌋ : ℝ)) 1 := by
  rw [mem_closedBall_iff_norm]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
  have h1 := Int.floor_le (x j)
  have h2 := Int.lt_floor_add_one (x j)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Base case `r = 0`: uniform continuity on translated unit boxes. -/
private lemma hasFiberDecompRel_order_zero {q k : ℕ}
    (A : Set ((Fin q → ℝ) × (Fin k → ℝ))) : HasFiberDecompRel 0 A A := by
  classical
  let mkPiece : (Fin q → ℤ) × (Fin k → ℤ) → FiberPiece q k := fun cv ↦
    ⟨A ∩ (closedBall (fun j ↦ (cv.1 j : ℝ)) 1 ×ˢ closedBall (fun j ↦ (cv.2 j : ℝ)) 1),
      fun j ↦ (cv.1 j : ℝ), k, fun x ↦ (fun j ↦ (cv.2 j : ℝ)) + x.2⟩
  refine ⟨Set.range mkPiece, countable_range _, ?_, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion₂.mpr ⟨mkPiece (fun j ↦ ⌊x.1 j⌋, fun j ↦ ⌊x.2 j⌋), ⟨_, rfl⟩, hx,
      mem_closedBall_floor x.1, mem_closedBall_floor x.2⟩
  · rintro _ ⟨⟨c, v⟩, rfl⟩
    refine ⟨inter_subset_left, le_rfl, contDiff_const.add contDiff_snd, ?_⟩
    rintro ⟨u, w⟩ ⟨-, hu, hw⟩
    refine ⟨(u, w - fun j ↦ (v j : ℝ)), ⟨hu, ?_⟩, by simp [mkPiece]⟩
    simpa [mem_closedBall_iff_norm] using mem_closedBall_iff_norm.mp hw
  · rintro h hh hh0 _ ⟨⟨c, v⟩, rfl⟩
    rw [fiberFlatAlong_iff]
    intro ε hε
    let cc : Fin q → ℝ := fun j ↦ (c j : ℝ)
    let vv : Fin k → ℝ := fun j ↦ (v j : ℝ)
    have hK : IsCompact (closedBall cc 1 ×ˢ closedBall vv 1) :=
      (isCompact_closedBall cc 1).prod (isCompact_closedBall vv 1)
    obtain ⟨δ, hδ, hδspec⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hK.uniformContinuousOn_of_continuous (contDiff_zero.mp hh).continuousOn) ε hε
    refine ⟨δ, hδ, fun u hu t₀ ht₀ t₁ ht₁ hS hdist ↦ ?_⟩
    have hmem : ∀ t ∈ closedBall (0 : Fin k → ℝ) 1,
        (u, vv + t) ∈ closedBall cc 1 ×ˢ closedBall vv 1 :=
      fun t ht ↦ ⟨hu, by simpa [mem_closedBall_iff_norm] using mem_closedBall_iff_norm.mp ht⟩
    have hd : dist (u, vv + t₁) (u, vv + t₀) ≤ δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, add_sub_add_left_eq_sub]
      exact hdist.le
    have := hδspec _ (hmem t₁ ht₁) _ (hmem t₀ ht₀) hd
    rw [Real.dist_eq, hh0 _ hS.1, sub_zero] at this
    simpa using this

/-- Base case `k = 0`: fiber space is a point, so every function vanishing on `A` vanishes at
`(u, φ (u, t₁)) = (u, φ (u, t₀))`. -/
private lemma hasFiberDecompRel_dim_zero {q : ℕ} (r : ℕ)
    (A : Set ((Fin q → ℝ) × (Fin 0 → ℝ))) : HasFiberDecompRel r A A := by
  classical
  let mkPiece : (Fin q → ℤ) → FiberPiece q 0 := fun c ↦
    ⟨A ∩ (closedBall (fun j ↦ (c j : ℝ)) 1 ×ˢ univ), fun j ↦ (c j : ℝ), 0, fun _ ↦ 0⟩
  refine ⟨Set.range mkPiece, countable_range _, ?_, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion₂.mpr
      ⟨mkPiece (fun j ↦ ⌊x.1 j⌋), ⟨_, rfl⟩, hx, mem_closedBall_floor x.1, mem_univ _⟩
  · rintro _ ⟨c, rfl⟩
    refine ⟨inter_subset_left, le_rfl, contDiff_const, ?_⟩
    rintro ⟨u, v⟩ ⟨-, hu, -⟩
    refine ⟨(u, 0), ⟨hu, mem_closedBall_self zero_le_one⟩, ?_⟩
    exact Prod.ext rfl (Subsingleton.elim _ _)
  · rintro h _ hh0 _ ⟨c, rfl⟩
    rw [fiberFlatAlong_iff]
    refine fun ε hε ↦ ⟨1, one_pos, fun u _ t₀ _ t₁ _ hS _ ↦ ?_⟩
    have hzero : h (u, 0) = 0 := hh0 _ hS.1
    rw [hzero, abs_zero]
    positivity

/-- Critical step `r → r + 1`: on the set `U` where every `C^{r+1}` function vanishing on `A`
has vanishing fiber derivative `D_v h = 0`, an order-`r` decomposition of `U` upgrades to order
`r + 1`. -/
private lemma hasFiberDecompRel_succ_of_vCrit {q k r : ℕ}
    {A U : Set ((Fin q → ℝ) × (Fin k → ℝ))} (hUA : U ⊆ A)
    (hcrit : ∀ x ∈ U, ∀ h : (Fin q → ℝ) × (Fin k → ℝ) → ℝ, ContDiff ℝ (r + 1) h →
      (∀ y ∈ A, h y = 0) → ∀ j : Fin k, fderiv ℝ h x (0, Pi.single j (1 : ℝ)) = 0)
    (hdec : HasFiberDecompRel r U U) : HasFiberDecompRel (r + 1) A U := by
  obtain ⟨P, hP, hcov, hcar, hflat⟩ := hdec
  refine ⟨P, hP, hcov, fun p hp ↦ ⟨(hcar p hp).1.trans hUA, (hcar p hp).2⟩, ?_⟩
  intro h hh hh0 p hp
  obtain ⟨hpU, -, hφ, -⟩ := hcar p hp
  have hfd : ContDiff ℝ r (fderiv ℝ h) := hh.fderiv_right (by exact_mod_cast le_rfl)
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hcoord : ∀ j : Fin k, FiberFlatAlong p.center p.parametrization p.carrier r
      fun x ↦ fderiv ℝ h x (0, Pi.single j (1 : ℝ)) := fun j ↦
    hflat _ (hfd.clm_apply contDiff_const) (fun x hx ↦ hcrit x hx h hh hh0 j) p hp
  rw [fiberFlatAlong_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδspec⟩ := abs_sub_le_of_fiberFlatAlong_vDeriv hφ hdiff hcoord ε hε
  refine ⟨δ, hδ, fun u hu t₀ ht₀ t₁ ht₁ hS hdist ↦ ?_⟩
  have hzero : h (u, p.parametrization (u, t₀)) = 0 := hh0 _ (hUA (hpU hS))
  have := hδspec u hu t₀ ht₀ t₁ ht₁ hS hdist
  rwa [hzero, sub_zero] at this

/-- Regular step `k = m + 1 → m` at the same order `r`: pushing a decomposition of the preimage
forward along a fiber-preserving `C^r` graph map `Γ (u, v') = (u, Fin.insertNth i (θ (u, v')) v')`
preserves `u` identically and keeps `d ≤ m < m + 1`. -/
private lemma hasFiberDecompRel_graph {q m r : ℕ} (hr : 1 ≤ r)
    {A N : Set ((Fin q → ℝ) × (Fin (m + 1) → ℝ))} (i : Fin (m + 1))
    {θ : (Fin q → ℝ) × (Fin m → ℝ) → ℝ} (hθ : ContDiff ℝ r θ)
    (hN : ∀ x ∈ A, x ∈ N →
      x = (x.1, Fin.insertNth (α := fun _ ↦ ℝ) i (θ (x.1, Fin.removeNth i x.2))
        (Fin.removeNth i x.2)))
    (hdec : HasFiberDecompRel r
      ((fun y : (Fin q → ℝ) × (Fin m → ℝ) ↦
        (y.1, Fin.insertNth (α := fun _ ↦ ℝ) i (θ y) y.2)) ⁻¹' A)
      ((fun y : (Fin q → ℝ) × (Fin m → ℝ) ↦
        (y.1, Fin.insertNth (α := fun _ ↦ ℝ) i (θ y) y.2)) ⁻¹' A)) :
    HasFiberDecompRel r A (A ∩ N) := by
  classical
  let Γ : (Fin q → ℝ) × (Fin m → ℝ) → (Fin q → ℝ) × (Fin (m + 1) → ℝ) :=
    fun y ↦ (y.1, Fin.insertNth (α := fun _ ↦ ℝ) i (θ y) y.2)
  have hΓinj : Function.Injective Γ := by
    intro a b hab
    have h1 : a.1 = b.1 := congrArg (fun x : (Fin q → ℝ) × (Fin (m + 1) → ℝ) ↦ x.1) hab
    have h2 : Fin.insertNth (α := fun _ ↦ ℝ) i (θ a) a.2 =
        Fin.insertNth (α := fun _ ↦ ℝ) i (θ b) b.2 :=
      congrArg (fun x : (Fin q → ℝ) × (Fin (m + 1) → ℝ) ↦ x.2) hab
    exact Prod.ext h1 (Fin.insertNth_injective2 h2).2
  have hΓr : ContDiff ℝ r Γ := contDiff_fst.prodMk (hθ.finInsertNth i contDiff_snd)
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by exact_mod_cast hr)
  obtain ⟨P, hP, hcov, hcar, hflat⟩ := hdec
  let push : FiberPiece q m → FiberPiece q (m + 1) := fun p ↦
    ⟨Γ '' p.carrier, p.center, p.dimension,
      fun x ↦ Fin.insertNth (α := fun _ ↦ ℝ) i (θ (x.1, p.parametrization x)) (p.parametrization x)⟩
  refine ⟨push '' P, hP.image _, ?_, ?_, ?_⟩
  · rintro x ⟨hxA, hxN⟩
    have hx : x = Γ (x.1, Fin.removeNth i x.2) := hN x hxA hxN
    have hmem : (x.1, Fin.removeNth i x.2) ∈ Γ ⁻¹' A := by
      change Γ (x.1, Fin.removeNth i x.2) ∈ A
      rwa [← hx]
    obtain ⟨p, hp, hmp⟩ := mem_iUnion₂.mp (hcov hmem)
    exact mem_iUnion₂.mpr ⟨push p, ⟨p, hp, rfl⟩, ⟨_, hmp, hx.symm⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hcar p hp
    refine ⟨?_, h2.trans (Nat.le_succ m), ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact h1 hy
    · dsimp only [push]
      exact (hθ1.comp (contDiff_fst.prodMk h3)).finInsertNth i h3
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := h4 hy
      exact ⟨z, hz, rfl⟩
  · rintro h hh hh0 _ ⟨p, hp, rfl⟩
    have hflat' := hflat (h ∘ Γ) (hh.comp hΓr) (fun y hy ↦ hh0 _ hy) p hp
    rw [fiberFlatAlong_iff] at hflat' ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδspec⟩ := hflat' ε hε
    refine ⟨δ, hδ, fun u hu t₀ ht₀ t₁ ht₁ hS hdist ↦ ?_⟩
    have hS' : (u, p.parametrization (u, t₀)) ∈ p.carrier := by
      obtain ⟨y, hy, hyeq⟩ := hS
      change Γ y = Γ (u, p.parametrization (u, t₀)) at hyeq
      exact hΓinj hyeq ▸ hy
    exact hδspec u hu t₀ ht₀ t₁ ht₁ hS' hdist

/-- Double induction on `(r, k)` proving the fiber-preserving Morse decomposition. -/
private lemma hasFiberDecompRel_self {q : ℕ} :
    ∀ (r k : ℕ) (A : Set ((Fin q → ℝ) × (Fin k → ℝ))), HasFiberDecompRel r A A := by
  intro r
  induction r with
  | zero => exact fun k A ↦ hasFiberDecompRel_order_zero A
  | succ r ihr =>
    intro k
    induction k with
    | zero => exact fun A ↦ hasFiberDecompRel_dim_zero (r + 1) A
    | succ m ihm =>
      intro A
      classical
      let U : Set ((Fin q → ℝ) × (Fin (m + 1) → ℝ)) :=
        {x | x ∈ A ∧ ∀ h : (Fin q → ℝ) × (Fin (m + 1) → ℝ) → ℝ, ContDiff ℝ (r + 1) h →
          (∀ y ∈ A, h y = 0) → ∀ j : Fin (m + 1), fderiv ℝ h x (0, Pi.single j (1 : ℝ)) = 0}
      have hUA : U ⊆ A := fun _ hx ↦ hx.1
      have hUdec : HasFiberDecompRel (r + 1) A U :=
        hasFiberDecompRel_succ_of_vCrit hUA (fun _ hx ↦ hx.2) (ihr (m + 1) U)
      have hV : ∀ x₀ : ↥(A \ U), ∃ N : Set ((Fin q → ℝ) × (Fin (m + 1) → ℝ)),
          IsOpen N ∧ (x₀ : (Fin q → ℝ) × (Fin (m + 1) → ℝ)) ∈ N ∧
            HasFiberDecompRel (r + 1) A (A ∩ N) := by
        rintro ⟨x₀, hx₀A, hx₀U⟩
        have hex : ∃ (w : (Fin q → ℝ) × (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 1)),
            ContDiff ℝ (r + 1) w ∧ (∀ y ∈ A, w y = 0) ∧
              fderiv ℝ w x₀ (0, Pi.single i (1 : ℝ)) ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hx₀U ⟨hx₀A, fun h hh hh0 j ↦ hcon h j hh hh0⟩
        obtain ⟨w, i, hwc, hw0, hwi⟩ := hex
        obtain ⟨θ, hθ, hev⟩ :=
          exists_fiber_graph (r := r + 1) (by omega) hwc (hw0 x₀ hx₀A) i hwi
        obtain ⟨N, hNsub, hNopen, hNmem⟩ := _root_.mem_nhds_iff.mp hev
        refine ⟨N, hNopen, hNmem, ?_⟩
        exact hasFiberDecompRel_graph (by omega) i hθ
          (fun x hxA hxN ↦ hNsub hxN (hw0 x hxA)) (ihm _)
      choose N hNopen hNmem hNdec using hV
      obtain ⟨T, hT, hTeq⟩ := TopologicalSpace.isOpen_iUnion_countable N hNopen
      have hcover : A \ U ⊆ ⋃ i ∈ T, A ∩ N i := by
        intro x hx
        have hxmem : x ∈ ⋃ i, N i := mem_iUnion.mpr ⟨⟨x, hx⟩, hNmem _⟩
        rw [← hTeq] at hxmem
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxmem
        exact mem_iUnion₂.mpr ⟨i, hi, hx.1, hxi⟩
      have hVdec : HasFiberDecompRel (r + 1) A (A \ U) :=
        (hasFiberDecompRel_iUnion hT fun i _ ↦ hNdec i).mono_right hcover
      exact (hUdec.union hVdec).mono_right fun x hx ↦ by
        by_cases hxU : x ∈ U
        · exact Or.inl hxU
        · exact Or.inr ⟨hx, hxU⟩

/-- **Fiber-Preserving Morse Vanishing Lemma.** Every subset `A ⊆ (Fin q → ℝ) × (Fin k → ℝ)` is
covered by countably many pieces `S_n ⊆ A`, each carried by a `C¹` fiber-preserving map
`(u, t) ↦ (u, φ_n (u, t))` over `closedBall c_n 1 ×ˢ closedBall (0 : Fin d_n → ℝ) 1` with
`d_n ≤ k`, such that every `C^r` scalar function vanishing on `A` is fiber-flat of order `r` along
each `φ_n` on `S_n`. -/
theorem exists_fiber_morse_decomp {q k : ℕ} (r : ℕ) (A : Set ((Fin q → ℝ) × (Fin k → ℝ))) :
    ∃ (I : Type) (_ : Countable I) (S : I → Set ((Fin q → ℝ) × (Fin k → ℝ)))
      (c : I → (Fin q → ℝ)) (d : I → ℕ)
      (φ : ∀ n : I, (Fin q → ℝ) × (Fin (d n) → ℝ) → (Fin k → ℝ)),
      A ⊆ ⋃ n, S n ∧
      (∀ n, S n ⊆ A ∧ d n ≤ k ∧ ContDiff ℝ 1 (φ n) ∧
        S n ⊆ (fun x : (Fin q → ℝ) × (Fin (d n) → ℝ) ↦ (x.1, φ n x)) ''
          (closedBall (c n) 1 ×ˢ closedBall (0 : Fin (d n) → ℝ) 1)) ∧
      ∀ h : (Fin q → ℝ) × (Fin k → ℝ) → ℝ, ContDiff ℝ r h → (∀ x ∈ A, h x = 0) →
        ∀ n, FiberFlatAlong (c n) (φ n) (S n) r h := by
  obtain ⟨P, hP, hcov, hcar, hflat⟩ := hasFiberDecompRel_self r k A
  refine ⟨↥P, hP.to_subtype, fun p ↦ p.val.carrier, fun p ↦ p.val.center, fun p ↦ p.val.dimension,
    fun p ↦ p.val.parametrization, ?_, fun p ↦ hcar p.val p.property,
      fun h hh hh0 p ↦ hflat h hh hh0 p.val p.property⟩
  intro x hx
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩

/-! ### Section 2: Anisotropic Box Covering Lemma -/

/-- A closed subbox in `Fin n → ℝ` of side length `2 / N` obtained by dividing each coordinate
interval `[c i - 1, c i + 1]` into `N` equal subintervals. -/
private def gridBox {n : ℕ} (c : Fin n → ℝ) (N : ℕ) (α : Fin n → Fin N) : Set (Fin n → ℝ) :=
  Set.pi univ fun i ↦
    Icc (c i - 1 + ((α i : ℕ) : ℝ) * (2 / (N : ℝ)))
      (c i - 1 + (((α i : ℕ) : ℝ) + 1) * (2 / (N : ℝ)))

private lemma gridBox_subset_closedBall {n : ℕ} (c : Fin n → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (α : Fin n → Fin N) : gridBox c N α ⊆ closedBall c 1 := by
  intro x hx
  rw [mem_closedBall_iff_norm]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  have hi := hx i (mem_univ i)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hαle : ((α i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (α i).isLt
  have h1 : (0 : ℝ) ≤ ((α i : ℕ) : ℝ) * (2 / (N : ℝ)) := by positivity
  have h2 : (((α i : ℕ) : ℝ) + 1) * (2 / (N : ℝ)) ≤ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hNpos]
    linarith
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hi.1, hi.2]

private lemma norm_sub_le_of_mem_gridBox {n : ℕ} (c : Fin n → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (α : Fin n → Fin N) {x y : Fin n → ℝ} (hx : x ∈ gridBox c N α) (hy : y ∈ gridBox c N α) :
    ‖x - y‖ ≤ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have hxi := hx i (mem_univ i)
  have hyi := hy i (mem_univ i)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]

private lemma closedBall_subset_iUnion_gridBox {n : ℕ} (c : Fin n → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    closedBall c 1 ⊆ ⋃ α : Fin n → Fin N, gridBox c N α := by
  intro x hx
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcoord : ∀ i : Fin n, ∃ a : Fin N,
      x i ∈ Icc (c i - 1 + ((a : ℕ) : ℝ) * (2 / (N : ℝ)))
        (c i - 1 + (((a : ℕ) : ℝ) + 1) * (2 / (N : ℝ))) := by
    intro i
    have hxi : |x i - c i| ≤ 1 := by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using
        (pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_iff_norm.mp hx) i
    rw [abs_le] at hxi
    by_cases htop : x i = c i + 1
    · refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
      · have h1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        have h2 : ((N - 1 : ℕ) : ℝ) * (2 / (N : ℝ)) ≤ 2 := by
          rw [mul_div_assoc', div_le_iff₀ hNpos]; linarith
        linarith
      · have h1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          rw [Nat.cast_sub hN]; ring
        rw [h1, mul_div_cancel₀ _ hNpos.ne']
        linarith
    · have hlt : x i < c i + 1 := lt_of_le_of_ne (by linarith) htop
      set t : ℝ := (x i - (c i - 1)) * (N : ℝ) / 2
      have ht0 : 0 ≤ t := by
        have : 0 ≤ x i - (c i - 1) := by linarith
        positivity
      have htN : t < (N : ℝ) := by
        have : x i - (c i - 1) < 2 := by linarith
        dsimp [t]
        rw [div_lt_iff₀ zero_lt_two]
        nlinarith
      have hfl_lt : ⌊t⌋₊ < N := by
        exact_mod_cast (Nat.floor_le ht0).trans_lt htN
      refine ⟨⟨⌊t⌋₊, hfl_lt⟩, ?_, ?_⟩
      · have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
        have : (⌊t⌋₊ : ℝ) * (2 / (N : ℝ)) ≤ x i - (c i - 1) := by
          calc (⌊t⌋₊ : ℝ) * (2 / (N : ℝ)) ≤ t * (2 / (N : ℝ)) := by gcongr
            _ = x i - (c i - 1) := by dsimp [t]; field_simp
        linarith
      · have hfl : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
        have : x i - (c i - 1) ≤ ((⌊t⌋₊ : ℝ) + 1) * (2 / (N : ℝ)) := by
          calc x i - (c i - 1) = t * (2 / (N : ℝ)) := by dsimp [t]; field_simp
            _ ≤ ((⌊t⌋₊ : ℝ) + 1) * (2 / (N : ℝ)) := by gcongr
        linarith
  choose α hα using hcoord
  exact mem_iUnion.mpr ⟨α, fun i _ ↦ hα i⟩

/-- Fixed-`ε` anisotropic box-covering bound for a single piece: given Lipschitz constant `L ≥ 1`
for `g ∘ ψ` on `K` and a fiberwise `ε * ‖t₁ - t₀‖ ^ r` bound for `‖t₁ - t₀‖ < δ`, the Hausdorff
measure `μH[q + k / r] (F '' S)` is bounded by `3^q * 2^d * (2(L+1))^s * ε^(k/r)`. -/
private lemma hausdorffMeasure_image_fiberPiece_le_of_vecFlat {q k d p r : ℕ}
    (hk : 1 ≤ k) (hd : d ≤ k) (hr : 1 ≤ r)
    {c : Fin q → ℝ} {φ : (Fin q → ℝ) × (Fin d → ℝ) → (Fin k → ℝ)}
    {S : Set ((Fin q → ℝ) × (Fin k → ℝ))}
    (hScov : S ⊆ (fun x : (Fin q → ℝ) × (Fin d → ℝ) ↦ (x.1, φ x)) ''
      (closedBall c 1 ×ˢ closedBall (0 : Fin d → ℝ) 1))
    {g : (Fin q → ℝ) × (Fin k → ℝ) → (Fin p → ℝ)} {L ε δ : ℝ}
    (hL1 : 1 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hLlip : ∀ x ∈ closedBall c 1 ×ˢ closedBall (0 : Fin d → ℝ) 1,
      ∀ y ∈ closedBall c 1 ×ˢ closedBall (0 : Fin d → ℝ) 1,
        ‖g (x.1, φ x) - g (y.1, φ y)‖ ≤ L * ‖x - y‖)
    (hvec_flat : ∀ u ∈ closedBall c 1, ∀ t₀ ∈ closedBall (0 : Fin d → ℝ) 1,
      ∀ t₁ ∈ closedBall (0 : Fin d → ℝ) 1, (u, φ (u, t₀)) ∈ S → ‖t₁ - t₀‖ < δ →
        ‖g (u, φ (u, t₁)) - g (u, φ (u, t₀))‖ ≤ ε * ‖t₁ - t₀‖ ^ r) :
    μH[(q : ℝ) + (k : ℝ) / (r : ℝ)]
      ((fun x : (Fin q → ℝ) × (Fin k → ℝ) ↦ (x.1, g x)) '' S) ≤
      ENNReal.ofReal ((3 : ℝ) ^ q * (2 : ℝ) ^ d * (2 * (L + 1)) ^ ((q : ℝ) + (k : ℝ) / (r : ℝ)) *
        ε ^ ((k : ℝ) / (r : ℝ))) := by
  classical
  set s : ℝ := (q : ℝ) + (k : ℝ) / (r : ℝ)
  have hs_pos : 0 < s := by
    have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
    have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) q, div_pos hk0 hr0]
  set C₀ : ℝ := 2 * (L + 1)
  have hC₀_pos : 0 < C₀ := by positivity
  set C₁ : ℝ := (3 : ℝ) ^ q * (2 : ℝ) ^ d * C₀ ^ s
  let ψ : (Fin q → ℝ) × (Fin d → ℝ) → (Fin q → ℝ) × (Fin k → ℝ) := fun x ↦ (x.1, φ x)
  let F : (Fin q → ℝ) × (Fin k → ℝ) → (Fin q → ℝ) × (Fin p → ℝ) := fun x ↦ (x.1, g x)
  let K : Set ((Fin q → ℝ) × (Fin d → ℝ)) := closedBall c 1 ×ˢ closedBall (0 : Fin d → ℝ) 1
  let Nt : ℕ → ℕ := fun n ↦ n + 2
  let ρ : ℕ → ℝ := fun n ↦ 2 / (Nt n : ℝ)
  let Nu : ℕ → ℕ := fun n ↦ ⌈2 / (ε * ρ n ^ r)⌉₊
  let ι : ℕ → Type := fun n ↦ (Fin q → Fin (Nu n)) × (Fin d → Fin (Nt n))
  let box : ∀ n : ℕ, ι n → Set ((Fin q → ℝ) × (Fin p → ℝ)) := fun n idx ↦
    F '' (S ∩ ψ '' (gridBox c (Nu n) idx.1 ×ˢ gridBox (0 : Fin d → ℝ) (Nt n) idx.2))
  let rad : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (C₀ * ε * ρ n ^ r)
  have hρ_pos (n : ℕ) : 0 < ρ n := by dsimp [ρ, Nt]; positivity
  have hρ_le_one (n : ℕ) : ρ n ≤ 1 := by
    dsimp [ρ, Nt]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_add_left 2 n
  have hNu_pos (n : ℕ) : 1 ≤ Nu n :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by have := hρ_pos n; positivity)).ne'
  have hNt_pos (n : ℕ) : 1 ≤ Nt n := by dsimp [Nt]; omega
  have hNu_step (n : ℕ) : 2 / (Nu n : ℝ) ≤ ε * ρ n ^ r := by
    have hpos : 0 < ε * ρ n ^ r := by have := hρ_pos n; positivity
    have hNu_r : (0 : ℝ) < (Nu n : ℝ) := by exact_mod_cast hNu_pos n
    rw [div_le_iff₀ hNu_r]
    have := (div_le_iff₀ hpos).mp (Nat.le_ceil (2 / (ε * ρ n ^ r)))
    linarith
  have hNu_upper (n : ℕ) : (Nu n : ℝ) ≤ 3 / (ε * ρ n ^ r) := by
    have hpos : 0 < ε * ρ n ^ r := by have := hρ_pos n; positivity
    have hle1 : ε * ρ n ^ r ≤ 1 := by
      have hpow : ρ n ^ r ≤ 1 := pow_le_one₀ (hρ_pos n).le (hρ_le_one n)
      nlinarith
    have hlt : (Nu n : ℝ) < 2 / (ε * ρ n ^ r) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / (ε * ρ n ^ r) := (one_le_div hpos).mpr hle1
    have : 2 / (ε * ρ n ^ r) + 1 / (ε * ρ n ^ r) = 3 / (ε * ρ n ^ r) := by ring
    linarith
  have hρ_tendsto : Tendsto ρ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    simpa [ρ, Nt, div_eq_mul_inv] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp h1)
  have hrad_tendsto : Tendsto rad atTop (𝓝 0) := by
    have hreal : Tendsto (fun n ↦ C₀ * ε * ρ n ^ r) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n ↦ ρ n ^ r) atTop (𝓝 (0 ^ r)) := hρ_tendsto.pow r
      rw [zero_pow (by omega)] at hpow
      simpa using hpow.const_mul (C₀ * ε)
    simpa [rad, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hev_diam : ∀ᶠ n in atTop, ∀ idx : ι n, ediam (box n idx) ≤ rad n := by
    filter_upwards [hρ_tendsto.eventually (Iio_mem_nhds hδ)] with n hn idx
    refine Metric.ediam_le_of_forall_dist_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
    obtain ⟨_, ⟨hS₁, p₁, hp₁, rfl⟩, rfl⟩ := hy₁
    obtain ⟨_, ⟨hS₂, p₂, hp₂, rfl⟩, rfl⟩ := hy₂
    have hp₁K : p₁ ∈ K := ⟨gridBox_subset_closedBall c (hNu_pos n) idx.1 hp₁.1,
      gridBox_subset_closedBall 0 (hNt_pos n) idx.2 hp₁.2⟩
    have hp₂K : p₂ ∈ K := ⟨gridBox_subset_closedBall c (hNu_pos n) idx.1 hp₂.1,
      gridBox_subset_closedBall 0 (hNt_pos n) idx.2 hp₂.2⟩
    have hu_dist : ‖p₂.1 - p₁.1‖ ≤ ε * ρ n ^ r :=
      (norm_sub_le_of_mem_gridBox c (hNu_pos n) idx.1 hp₂.1 hp₁.1).trans (hNu_step n)
    have ht_dist : ‖p₂.2 - p₁.2‖ ≤ ρ n :=
      norm_sub_le_of_mem_gridBox 0 (hNt_pos n) idx.2 hp₂.2 hp₁.2
    have hgp : ‖g (ψ p₂) - g (ψ p₁)‖ ≤ (L + 1) * ε * ρ n ^ r := by
      have h1 : ‖g (p₂.1, φ (p₂.1, p₂.2)) - g (p₁.1, φ (p₁.1, p₂.2))‖ ≤ L * ‖p₂.1 - p₁.1‖ := by
        have h := hLlip p₂ hp₂K (p₁.1, p₂.2) ⟨hp₁K.1, hp₂K.2⟩
        have hnorm : ‖p₂ - (p₁.1, p₂.2)‖ = ‖p₂.1 - p₁.1‖ := by simp [Prod.norm_def]
        rwa [hnorm] at h
      have h2 : ‖g (p₁.1, φ (p₁.1, p₂.2)) - g (p₁.1, φ (p₁.1, p₁.2))‖ ≤ ε * ‖p₂.2 - p₁.2‖ ^ r :=
        hvec_flat p₁.1 hp₁K.1 p₁.2 hp₁K.2 p₂.2 hp₂K.2 hS₁ (lt_of_le_of_lt ht_dist hn)
      have htri := norm_sub_le_norm_sub_add_norm_sub (g (ψ p₂)) (g (p₁.1, φ (p₁.1, p₂.2)))
        (g (ψ p₁))
      have hpow : ‖p₂.2 - p₁.2‖ ^ r ≤ ρ n ^ r := pow_le_pow_left₀ (norm_nonneg _) ht_dist r
      have h1' : L * ‖p₂.1 - p₁.1‖ ≤ L * (ε * ρ n ^ r) := by gcongr
      have h2' : ε * ‖p₂.2 - p₁.2‖ ^ r ≤ ε * ρ n ^ r := by gcongr
      linarith
    have hFdist : dist (F (ψ p₁)) (F (ψ p₂)) ≤ (L + 1) * ε * ρ n ^ r := by
      rw [dist_eq_norm, norm_sub_rev, Prod.norm_def]
      refine max_le ?_ hgp
      change ‖p₂.1 - p₁.1‖ ≤ (L + 1) * ε * ρ n ^ r
      have : 0 ≤ L * (ε * ρ n ^ r) := by have := hρ_pos n; positivity
      linarith
    have : 0 ≤ (L + 1) * ε * ρ n ^ r := by have := hρ_pos n; positivity
    linarith [show C₀ = 2 * (L + 1) from rfl]
  have hev_cov : ∀ᶠ n in atTop, F '' S ⊆ ⋃ idx : ι n, box n idx := by
    refine Eventually.of_forall fun n ↦ ?_
    rintro _ ⟨x, hxS, rfl⟩
    obtain ⟨p, hpK, rfl⟩ := hScov hxS
    obtain ⟨α, hα⟩ := mem_iUnion.mp (closedBall_subset_iUnion_gridBox c (hNu_pos n) hpK.1)
    obtain ⟨β, hβ⟩ := mem_iUnion.mp (closedBall_subset_iUnion_gridBox 0 (hNt_pos n) hpK.2)
    exact mem_iUnion.mpr ⟨(α, β), ⟨ψ p, ⟨hxS, ⟨p, ⟨hα, hβ⟩, rfl⟩⟩, rfl⟩⟩
  have hsum_le : ∀ᶠ n in atTop,
      ∑ idx : ι n, ediam (box n idx) ^ s ≤ ENNReal.ofReal (C₁ * ε ^ ((k : ℝ) / (r : ℝ))) := by
    filter_upwards [hev_diam] with n hdiam
    calc ∑ idx : ι n, ediam (box n idx) ^ s
        ≤ ∑ _idx : ι n, rad n ^ s :=
          Finset.sum_le_sum fun idx _ ↦ ENNReal.rpow_le_rpow (hdiam idx) hs_pos.le
      _ = (Fintype.card (ι n) : ℝ≥0∞) * rad n ^ s := by simp [Finset.sum_const]
      _ = ENNReal.ofReal ((Nu n : ℝ) ^ q * (Nt n : ℝ) ^ d * (C₀ * ε * ρ n ^ r) ^ s) := by
          have hcard : (Fintype.card (ι n) : ℕ) = Nu n ^ q * Nt n ^ d := by
            simp [ι, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
          dsimp only [rad]
          rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
          conv_rhs =>
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_rpow_of_nonneg (by have := hρ_pos n; positivity) hs_pos.le]
      _ ≤ ENNReal.ofReal (C₁ * ε ^ ((k : ℝ) / (r : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hρp : 0 < ρ n := hρ_pos n
          have hNt_eq : (Nt n : ℝ) = 2 / ρ n := by dsimp [ρ]; field_simp
          have h1 : (Nu n : ℝ) ^ q ≤ (3 / (ε * ρ n ^ r)) ^ q :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hNu_upper n) q
          have hpow_split : (C₀ * ε * ρ n ^ r) ^ s =
              C₀ ^ s * (ε * ρ n ^ r) ^ q *
                (ε ^ ((k : ℝ) / (r : ℝ)) * (ρ n ^ r) ^ ((k : ℝ) / (r : ℝ))) := by
            rw [mul_assoc C₀, Real.mul_rpow hC₀_pos.le (by positivity),
              Real.rpow_add (by positivity : 0 < ε * ρ n ^ r), Real.rpow_natCast,
              Real.mul_rpow hε.le (by positivity), mul_assoc]
          have hρ_rpow : (ρ n ^ r) ^ ((k : ℝ) / (r : ℝ)) = ρ n ^ k := by
            rw [← Real.rpow_natCast (ρ n) r, ← Real.rpow_mul hρp.le,
              mul_div_cancel₀ _ (by positivity), Real.rpow_natCast]
          have hρ_kd : ρ n ^ k / ρ n ^ d ≤ 1 := by
            rw [div_le_one (pow_pos hρp d)]
            exact pow_le_pow_of_le_one hρp.le (hρ_le_one n) hd
          calc (Nu n : ℝ) ^ q * (Nt n : ℝ) ^ d * (C₀ * ε * ρ n ^ r) ^ s
              ≤ (3 / (ε * ρ n ^ r)) ^ q * (2 / ρ n) ^ d * (C₀ * ε * ρ n ^ r) ^ s := by
                rw [hNt_eq]; gcongr
            _ = C₁ * ε ^ ((k : ℝ) / (r : ℝ)) * (ρ n ^ k / ρ n ^ d) := by
                rw [hpow_split, hρ_rpow, div_pow (3 : ℝ) (ε * ρ n ^ r) q,
                  div_pow (2 : ℝ) (ρ n) d]
                have hne1 : (ε * ρ n ^ r) ^ q ≠ 0 := by positivity
                dsimp [C₁]
                rw [show (3 : ℝ) ^ q / (ε * ρ n ^ r) ^ q * ((2 : ℝ) ^ d / ρ n ^ d) *
                    (C₀ ^ s * (ε * ρ n ^ r) ^ q * (ε ^ ((k : ℝ) / (r : ℝ)) * ρ n ^ k)) =
                    ((ε * ρ n ^ r) ^ q / (ε * ρ n ^ r) ^ q) *
                      ((3 : ℝ) ^ q * (2 : ℝ) ^ d * C₀ ^ s * ε ^ ((k : ℝ) / (r : ℝ)) *
                        (ρ n ^ k / ρ n ^ d)) by ring,
                  div_self hne1, one_mul]
            _ ≤ C₁ * ε ^ ((k : ℝ) / (r : ℝ)) * 1 := by gcongr
            _ = C₁ * ε ^ ((k : ℝ) / (r : ℝ)) := mul_one _
  exact (hausdorffMeasure_le_liminf_sum s (F '' S) rad hrad_tendsto box hev_diam hev_cov).trans
    (liminf_le_of_frequently_le' hsum_le.frequently)

/-- Single-piece anisotropic box-covering estimate: if `F (u, v) = (u, g (u, v))` with `g` of
class `C^r` (`1 ≤ r`), `S` is carried by a `C¹` fiber-preserving disk `(u, t) ↦ (u, φ (u, t))`
of fiber dimension `d ≤ k` (`1 ≤ k`), and all `v`-partials of components of `g` are fiber-flat of
order `r - 1` along `φ` on `S`, then `μH[q + k / r] (F '' S) = 0`. -/
private lemma hausdorffMeasure_image_fiberPiece_eq_zero {q k d p r : ℕ}
    (hk : 1 ≤ k) (hd : d ≤ k) (hr : 1 ≤ r)
    {c : Fin q → ℝ} {φ : (Fin q → ℝ) × (Fin d → ℝ) → (Fin k → ℝ)} (hφ : ContDiff ℝ 1 φ)
    {S : Set ((Fin q → ℝ) × (Fin k → ℝ))}
    (hScov : S ⊆ (fun x : (Fin q → ℝ) × (Fin d → ℝ) ↦ (x.1, φ x)) ''
      (closedBall c 1 ×ˢ closedBall (0 : Fin d → ℝ) 1))
    {g : (Fin q → ℝ) × (Fin k → ℝ) → (Fin p → ℝ)} (hg : ContDiff ℝ r g)
    (hflat : ∀ (l : Fin p) (j : Fin k), FiberFlatAlong c φ S (r - 1)
      fun x ↦ fderiv ℝ (fun y ↦ g y l) x (0, Pi.single j (1 : ℝ))) :
    μH[(q : ℝ) + (k : ℝ) / (r : ℝ)]
      ((fun x : (Fin q → ℝ) × (Fin k → ℝ) ↦ (x.1, g x)) '' S) = 0 := by
  classical
  set s : ℝ := (q : ℝ) + (k : ℝ) / (r : ℝ)
  let K : Set ((Fin q → ℝ) × (Fin d → ℝ)) := closedBall c 1 ×ˢ closedBall (0 : Fin d → ℝ) 1
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast hr)
  obtain ⟨L₀, hL₀⟩ := (hg1.comp (contDiff_fst.prodMk hφ)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero ((convex_closedBall c 1).prod (convex_closedBall 0 1))
    ((isCompact_closedBall c 1).prod (isCompact_closedBall 0 1))
  set L : ℝ := max (L₀ : ℝ) 1
  have hLlip : ∀ x ∈ K, ∀ y ∈ K, ‖g (x.1, φ x) - g (y.1, φ y)‖ ≤ L * ‖x - y‖ :=
    fun x hx y hy ↦ by
      have h := hL₀.dist_le_mul x hx y hy
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  set C₁ : ℝ := (3 : ℝ) ^ q * (2 : ℝ) ^ d * (2 * (L + 1)) ^ s
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      μH[s] ((fun x : (Fin q → ℝ) × (Fin k → ℝ) ↦ (x.1, g x)) '' S) ≤
        ENNReal.ofReal (C₁ * ε ^ ((k : ℝ) / (r : ℝ))) := by
    intro ε hε hε1
    have hcomp_flat : ∀ l : Fin p, ∃ δ > 0,
        ∀ u ∈ closedBall c 1, ∀ t₀ ∈ closedBall (0 : Fin d → ℝ) 1,
          ∀ t₁ ∈ closedBall (0 : Fin d → ℝ) 1, (u, φ (u, t₀)) ∈ S → ‖t₁ - t₀‖ < δ →
            |g (u, φ (u, t₁)) l - g (u, φ (u, t₀)) l| ≤ ε * ‖t₁ - t₀‖ ^ r := by
      intro l
      have hgl : Differentiable ℝ (fun y ↦ g y l) :=
        ((contDiff_apply (𝕜 := ℝ) (F' := fun _ ↦ ℝ) l).comp hg1).differentiable (by simp)
      obtain ⟨δ, hδ, hspec⟩ := abs_sub_le_of_fiberFlatAlong_vDeriv hφ hgl (hflat l) ε hε
      refine ⟨δ, hδ, fun u hu t₀ ht₀ t₁ ht₁ hS hdist ↦ ?_⟩
      simpa [Nat.sub_add_cancel hr] using hspec u hu t₀ ht₀ t₁ ht₁ hS hdist
    choose d_l hd_l hd_spec using hcomp_flat
    obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ l : Fin p, δ ≤ d_l l := by
      rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin p)) with h0 | hne
      · exact ⟨1, one_pos, fun l ↦ absurd (Finset.mem_univ l) (by simp [h0])⟩
      · exact ⟨Finset.univ.inf' hne d_l, (Finset.lt_inf'_iff hne).mpr fun l _ ↦ hd_l l,
          fun l ↦ Finset.inf'_le _ (Finset.mem_univ l)⟩
    refine hausdorffMeasure_image_fiberPiece_le_of_vecFlat hk hd hr hScov (le_max_right _ _) hε hε1
      hδ hLlip fun u hu t₀ ht₀ t₁ ht₁ hS hdist ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l ↦ ?_
    simpa [Pi.sub_apply, Real.norm_eq_abs] using
      hd_spec l u hu t₀ ht₀ t₁ ht₁ hS (lt_of_lt_of_le hdist (hδle l))
  have hexp_pos : 0 < (k : ℝ) / (r : ℝ) := by positivity
  have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (C₁ * ε ^ ((k : ℝ) / (r : ℝ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ C₁ * ε ^ ((k : ℝ) / (r : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hpow : Tendsto (fun ε : ℝ ↦ ε ^ ((k : ℝ) / (r : ℝ))) (𝓝[>] (0 : ℝ))
          (𝓝 ((0 : ℝ) ^ ((k : ℝ) / (r : ℝ)))) :=
        (Real.continuous_rpow_const hexp_pos.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [Real.zero_rpow hexp_pos.ne'] at hpow
      simpa using hpow.const_mul C₁
    simpa [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  refine le_antisymm (ge_of_tendsto htend ?_) bot_le
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact hbound_eps ε hε.1 hε.2.le

/-- **Anisotropic Box Covering Lemma.** Let `F (u, v) = (u, g (u, v))` be a fiber map on
`(Fin q → ℝ) × (Fin k → ℝ)` (`1 ≤ k`) whose fiber component `g` is globally `C^r` (`1 ≤ r`). If
the fiber derivative `w ↦ fderiv ℝ g x (0, w)` vanishes on `A`, then
`μH[q + k / r] (F '' A) = 0`. -/
theorem hausdorffMeasure_image_fiberMap_eq_zero {q k p r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    {g : (Fin q → ℝ) × (Fin k → ℝ) → (Fin p → ℝ)} (hg : ContDiff ℝ r g)
    {A : Set ((Fin q → ℝ) × (Fin k → ℝ))}
    (hA : ∀ x ∈ A, ∀ w : Fin k → ℝ, fderiv ℝ g x (0, w) = 0) :
    μH[(q : ℝ) + (k : ℝ) / (r : ℝ)]
      ((fun x : (Fin q → ℝ) × (Fin k → ℝ) ↦ (x.1, g x)) '' A) = 0 := by
  obtain ⟨I, hI, S, c, d, φ, hcov, hcar, hflat⟩ := exists_fiber_morse_decomp (r - 1) A
  refine measure_mono_null (image_mono hcov) ?_
  rw [image_iUnion]
  refine measure_iUnion_null fun n ↦ ?_
  obtain ⟨-, hdn, hφ, hScov⟩ := hcar n
  refine hausdorffMeasure_image_fiberPiece_eq_zero hk hdn hr hφ hScov hg fun l j ↦ ?_
  have hgl : ContDiff ℝ r (fun y ↦ g y l) :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ ↦ ℝ) l).comp hg
  have hfd : ContDiff ℝ (r - 1) (fderiv ℝ (fun y ↦ g y l)) := by
    have hreq : (((r - 1 : ℕ) : WithTop ℕ∞) + 1) = (r : WithTop ℕ∞) := by
      norm_cast
      omega
    have h1 : ContDiff ℝ (((r - 1 : ℕ) : WithTop ℕ∞) + 1) (fun y ↦ g y l) := by
      rw [hreq]
      exact hgl
    exact h1.fderiv_right le_rfl
  refine hflat _ (hfd.clm_apply contDiff_const) (fun x hx ↦ ?_) n
  have hgd : DifferentiableAt ℝ g x :=
    (hg.of_le (m := (1 : WithTop ℕ∞)) (by exact_mod_cast hr)).differentiable one_ne_zero x
  have hproj : fderiv ℝ (fun y ↦ g y l) x =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) l).comp (fderiv ℝ g x) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) l).hasFDerivAt.comp x
      hgd.hasFDerivAt).fderiv
  rw [hproj, ContinuousLinearMap.comp_apply, hA x hx, map_zero]

/-! ### Section 3: Rank-`q` Straightening and the Quantitative Sard–Federer Theorem -/

/-- If a linear map `M : (Fin q → ℝ) × (Fin k → ℝ) →ₗ[ℝ] (Fin q → ℝ) × (Fin p → ℝ)` has the
block-triangular form `M (u, v) = (u, L (u, v))` and `finrank (range M) = q`, then `L (0, w) = 0`
for all `w`. -/
private lemma snd_apply_zero_eq_zero_of_finrank_range_eq {q k p : ℕ}
    {M : ((Fin q → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] ((Fin q → ℝ) × (Fin p → ℝ))}
    (hfst : ∀ z, (M z).1 = z.1) (hrank : finrank ℝ (LinearMap.range M) = q)
    (w : Fin k → ℝ) : (M (0, w)).2 = 0 := by
  let proj₁ : LinearMap.range M →ₗ[ℝ] (Fin q → ℝ) :=
    (LinearMap.fst ℝ (Fin q → ℝ) (Fin p → ℝ)).comp (LinearMap.range M).subtype
  have hsurj : Surjective proj₁ := fun u ↦
    ⟨⟨M (u, 0), LinearMap.mem_range_self M (u, 0)⟩, hfst (u, 0)⟩
  have hker_zero : finrank ℝ (LinearMap.ker proj₁) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker proj₁
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_pi, Fintype.card_fin, hrank] at hrn
    omega
  have hsub : Subsingleton (LinearMap.ker proj₁) := Module.finrank_zero_iff.mp hker_zero
  have hmem : (⟨M (0, w), LinearMap.mem_range_self M (0, w)⟩ : LinearMap.range M) ∈
      LinearMap.ker proj₁ := by
    change (M (0, w)).1 = 0
    exact hfst (0, w)
  have h0 : (⟨⟨M (0, w), LinearMap.mem_range_self M (0, w)⟩, hmem⟩ : LinearMap.ker proj₁) = 0 :=
    Subsingleton.elim _ _
  have hM0 : M (0, w) = 0 :=
    congrArg (fun x : LinearMap.ker proj₁ ↦ (x.val : (Fin q → ℝ) × (Fin p → ℝ))) h0
  exact congrArg Prod.snd hM0

/-- Linear splitting adapted to a continuous linear map `L : E →L[ℝ] F` of rank `q`:
decomposes `F ≃L[ℝ] (Fin q → ℝ) × (Fin p → ℝ)` and `E ≃L[ℝ] (Fin q → ℝ) × (Fin (m - q) → ℝ)`
so that `eE x = ((eF (L x)).1, πK x)`. -/
private lemma exists_linear_rank_splitting
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) {q : ℕ} (hq : finrank ℝ (LinearMap.range L.toLinearMap) = q) :
    ∃ (p : ℕ) (eF : F ≃L[ℝ] (Fin q → ℝ) × (Fin p → ℝ))
      (πK : E →L[ℝ] (Fin (finrank ℝ E - q) → ℝ))
      (eE : E ≃L[ℝ] (Fin q → ℝ) × (Fin (finrank ℝ E - q) → ℝ)),
      ∀ x : E, eE x = ((eF (L x)).1, πK x) := by
  classical
  set W : Submodule ℝ F := LinearMap.range L.toLinearMap
  set K : Submodule ℝ E := LinearMap.ker L.toLinearMap
  have hqm : q ≤ finrank ℝ E := hq ▸ LinearMap.finrank_range_le L.toLinearMap
  have hKdim : finrank ℝ K = finrank ℝ E - q := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [hq] at hrn
    change q + finrank ℝ K = finrank ℝ E at hrn
    omega
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  let eFW : F ≃L[ℝ] W × W' := (Submodule.prodEquivOfIsCompl W W' hWW').symm.toContinuousLinearEquiv
  set p : ℕ := finrank ℝ W'
  let eW : W ≃L[ℝ] (Fin q → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hq])
  let eW' : W' ≃L[ℝ] (Fin p → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [p])
  let eF : F ≃L[ℝ] (Fin q → ℝ) × (Fin p → ℝ) := eFW.trans (eW.prodCongr eW')
  let pq : F →L[ℝ] (Fin q → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (Fin p → ℝ)).comp (eF : F →L[ℝ] _)
  obtain ⟨K', hKK'⟩ := Submodule.exists_isCompl K
  let eEK : E ≃L[ℝ] K × K' := (Submodule.prodEquivOfIsCompl K K' hKK').symm.toContinuousLinearEquiv
  let eK : K ≃L[ℝ] (Fin (finrank ℝ E - q) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hKdim])
  let πK : E →L[ℝ] (Fin (finrank ℝ E - q) → ℝ) :=
    (eK : K →L[ℝ] _).comp ((ContinuousLinearMap.fst ℝ K K').comp (eEK : E →L[ℝ] _))
  let T : E →L[ℝ] (Fin q → ℝ) × (Fin (finrank ℝ E - q) → ℝ) := (pq.comp L).prod πK
  have hT_inj : Function.Injective T := by
    intro x₁ x₂ hx
    rw [← sub_eq_zero]
    set z := x₁ - x₂
    have h0 : T z = 0 := by rw [map_sub, hx, sub_self]
    have hLz : L z = 0 := by
      have hmem : L z ∈ W := LinearMap.mem_range_self L.toLinearMap z
      have hfw : (eFW (L z)).1 = ⟨L z, hmem⟩ := by
        have hsymm : eFW.symm (⟨L z, hmem⟩, 0) = L z := by
          change (W.subtype.coprod W'.subtype) (⟨L z, hmem⟩, 0) = L z
          simp
        exact (congrArg (fun t ↦ (eFW t).1) hsymm).symm.trans (by simp)
      simpa [T, pq, eF, hfw] using congrArg Prod.fst h0
    have hzK : z ∈ K := hLz
    have hek : (eEK z).1 = ⟨z, hzK⟩ := by
      have hsymm : eEK.symm (⟨z, hzK⟩, 0) = z := by
        change (K.subtype.coprod K'.subtype) (⟨z, hzK⟩, 0) = z
        simp
      exact (congrArg (fun t ↦ (eEK t).1) hsymm).symm.trans (by simp)
    simpa [T, πK, hek] using congrArg Prod.snd h0
  have hfin_eq : finrank ℝ E = finrank ℝ ((Fin q → ℝ) × (Fin (finrank ℝ E - q) → ℝ)) := by
    rw [finrank_prod, finrank_pi, finrank_pi, Fintype.card_fin, Fintype.card_fin]
    omega
  let eE : E ≃L[ℝ] (Fin q → ℝ) × (Fin (finrank ℝ E - q) → ℝ) :=
    (LinearEquiv.ofBijective (T : E →ₗ[ℝ] _)
      ⟨hT_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hT_inj⟩
    ).toContinuousLinearEquiv
  exact ⟨p, eF, πK, eE, fun _ ↦ rfl⟩

/-- **Local straightening at a rank-`q` point.** Near `a ∈ U` where `fderiv ℝ f a` has rank `q`,
there exist a continuous linear equivalence `eF : F ≃L[ℝ] (Fin q → ℝ) × (Fin p → ℝ)`, an open
neighborhood `W₀ ⊆ U` of `a`, a chart `Φ : E → (Fin q → ℝ) × (Fin (m - q) → ℝ)`, and a globally
`C^r` map `g : (Fin q → ℝ) × (Fin (m - q) → ℝ) → (Fin p → ℝ)` such that
`eF (f x) = ((Φ x).1, g (Φ x))` on `W₀` and `D_v g (Φ x) = 0` wherever `x ∈ W₀` has rank `q`. -/
private lemma exists_local_straightening_of_finrank_range_eq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} {r : ℕ} (hr : 1 ≤ r) (hf : ContDiffOn ℝ r f U)
    {q : ℕ} {a : E} (ha : a ∈ U)
    (hqa : finrank ℝ (LinearMap.range (fderiv ℝ f a).toLinearMap) = q) :
    ∃ (p : ℕ) (eF : F ≃L[ℝ] (Fin q → ℝ) × (Fin p → ℝ))
      (W₀ : Set E) (Φ : E → (Fin q → ℝ) × (Fin (finrank ℝ E - q) → ℝ))
      (g : (Fin q → ℝ) × (Fin (finrank ℝ E - q) → ℝ) → (Fin p → ℝ)),
      IsOpen W₀ ∧ a ∈ W₀ ∧ W₀ ⊆ U ∧ ContDiff ℝ r g ∧
      (∀ x ∈ W₀, eF (f x) = ((Φ x).1, g (Φ x))) ∧
      (∀ x ∈ W₀, finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) = q →
        ∀ w : Fin (finrank ℝ E - q) → ℝ, fderiv ℝ g (Φ x) (0, w) = 0) := by
  classical
  have hrne : ((r : ℕ) : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]
    omega
  obtain ⟨p, eF, πK, eE, heE⟩ := exists_linear_rank_splitting (fderiv ℝ f a) hqa
  let pq : F →L[ℝ] (Fin q → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (Fin p → ℝ)).comp (eF : F →L[ℝ] _)
  let prem : F →L[ℝ] (Fin p → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin q → ℝ) (Fin p → ℝ)).comp (eF : F →L[ℝ] _)
  have heF_eq : ∀ y : F, eF y = (pq y, prem y) := fun _ ↦ rfl
  let Φ : E → (Fin q → ℝ) × (Fin (finrank ℝ E - q) → ℝ) := fun x ↦ (pq (f x), πK x)
  have hfa : ContDiffAt ℝ r f a := hf.contDiffAt (hU.mem_nhds ha)
  have hΦc : ContDiffAt ℝ r Φ a :=
    (pq.contDiff.comp_contDiffAt a hfa).prodMk πK.contDiff.contDiffAt
  have hΦd : HasFDerivAt Φ (eE : E →L[ℝ] _) a := by
    have heE_eq : (eE : E →L[ℝ] _) = (pq.comp (fderiv ℝ f a)).prod πK :=
      ContinuousLinearMap.ext heE
    rw [heE_eq]
    exact (pq.hasFDerivAt.comp a (hfa.differentiableAt hrne).hasFDerivAt).prodMk πK.hasFDerivAt
  set Ψ := hΦc.localInverse hΦd hrne
  have hΨc : ContDiffAt ℝ r Ψ (Φ a) := hΦc.to_localInverse hΦd hrne
  have hleft : ∀ᶠ x in 𝓝 a, Ψ (Φ x) = x := (hΦc.hasStrictFDerivAt hΦd hrne).eventually_left_inverse
  have hright : ∀ᶠ z in 𝓝 (Φ a), Φ (Ψ z) = z :=
    (hΦc.hasStrictFDerivAt hΦd hrne).eventually_right_inverse
  have hΨa : Ψ (Φ a) = a := hleft.self_of_nhds
  let g₀ : (Fin q → ℝ) × (Fin (finrank ℝ E - q) → ℝ) → (Fin p → ℝ) := fun z ↦ prem (f (Ψ z))
  have hg₀c : ContDiffAt ℝ r g₀ (Φ a) :=
    prem.contDiff.comp_contDiffAt (Φ a) ((hΨa.symm ▸ hfa).comp (Φ a) hΨc)
  obtain ⟨g, hgc, -, hgeq⟩ := hg₀c.exists_contDiff_eventuallyEq_of_finiteDimensional r
  have hVev : ∀ᶠ z in 𝓝 (Φ a), Ψ z ∈ U ∧ Φ (Ψ z) = z ∧ g z = g₀ z ∧ ContDiffAt ℝ r Ψ z := by
    have hΨU : ∀ᶠ z in 𝓝 (Φ a), Ψ z ∈ U :=
      hΨc.continuousAt.preimage_mem_nhds (by rw [hΨa]; exact hU.mem_nhds ha)
    filter_upwards [hΨU, hright, hgeq, hΨc.eventually (by simp)] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨V, hVsub, hVopen, hVmem⟩ := _root_.eventually_nhds_iff.mp hVev
  have hWev : ∀ᶠ x in 𝓝 a, x ∈ U ∧ Ψ (Φ x) = x ∧ Φ x ∈ V := by
    filter_upwards [hU.mem_nhds ha, hleft,
      hΦc.continuousAt.preimage_mem_nhds (hVopen.mem_nhds hVmem)] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨W₀, hWsub, hWopen, hWmem⟩ := _root_.eventually_nhds_iff.mp hWev
  refine ⟨p, eF, W₀, Φ, g, hWopen, hWmem, fun x hx ↦ (hWsub x hx).1, hgc, ?_, ?_⟩
  · intro x hx
    obtain ⟨-, hxinv, hxV⟩ := hWsub x hx
    obtain ⟨-, -, hge, -⟩ := hVsub (Φ x) hxV
    rw [heF_eq, hge]
    change (pq (f x), prem (f x)) = (pq (f x), prem (f (Ψ (Φ x))))
    rw [hxinv]
  · intro x hx hrank w
    obtain ⟨hxU, hxinv, hxV⟩ := hWsub x hx
    obtain ⟨-, -, -, hΨcx⟩ := hVsub (Φ x) hxV
    set z := Φ x
    have hfx_diff : DifferentiableAt ℝ f x :=
      (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt hrne
    have hΦx_diff : DifferentiableAt ℝ Φ x :=
      (pq.differentiableAt.comp x hfx_diff).prodMk πK.differentiableAt
    have hΨz_diff : DifferentiableAt ℝ Ψ z := hΨcx.differentiableAt hrne
    have hcomp_eq : (fun y ↦ eF (f (Ψ y))) =ᶠ[𝓝 z] (fun y ↦ (y.1, g y)) := by
      filter_upwards [hVopen.mem_nhds hxV] with y hy
      obtain ⟨-, hΦΨ, hge, -⟩ := hVsub y hy
      rw [heF_eq, hge]
      exact Prod.ext
        (congrArg (fun t : (Fin q → ℝ) × (Fin (finrank ℝ E - q) → ℝ) ↦ t.1) hΦΨ) rfl
    have hM_eq : fderiv ℝ (fun y ↦ eF (f (Ψ y))) z =
        (ContinuousLinearMap.fst ℝ (Fin q → ℝ) (Fin (finrank ℝ E - q) → ℝ)).prod
          (fderiv ℝ g z) := by
      rw [hcomp_eq.fderiv_eq]
      exact (hasFDerivAt_fst.prodMk ((hgc.differentiable hrne z).hasFDerivAt)).fderiv
    have hΨ_comp_Φ : fderiv ℝ (Ψ ∘ Φ) x = ContinuousLinearMap.id ℝ E := by
      have heq : (Ψ ∘ Φ) =ᶠ[𝓝 x] id := by
        filter_upwards [hWopen.mem_nhds hx] with y hy
        exact (hWsub y hy).2.1
      rw [heq.fderiv_eq, fderiv_id]
    have hchain_id : (fderiv ℝ Ψ z).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ E := by
      rw [← hΨ_comp_Φ]
      exact (HasFDerivAt.comp x hΨz_diff.hasFDerivAt hΦx_diff.hasFDerivAt).fderiv.symm
    have hΨ_surj : Surjective (fderiv ℝ Ψ z) := fun v ↦
      ⟨fderiv ℝ Φ x v, by simpa using DFunLike.congr_fun hchain_id v⟩
    have hchain_f : fderiv ℝ (fun y ↦ eF (f (Ψ y))) z =
        (eF : F →L[ℝ] _).comp ((fderiv ℝ f x).comp (fderiv ℝ Ψ z)) := by
      have hfx' : HasFDerivAt f (fderiv ℝ f x) (Ψ z) := by
        rw [hxinv]
        exact hfx_diff.hasFDerivAt
      exact (eF.hasFDerivAt.comp z (hfx'.comp z hΨz_diff.hasFDerivAt)).fderiv
    have hM_rank :
        finrank ℝ (LinearMap.range (fderiv ℝ (fun y ↦ eF (f (Ψ y))) z).toLinearMap) = q := by
      rw [hchain_f]
      have hrange : LinearMap.range
          ((eF : F →L[ℝ] _).comp ((fderiv ℝ f x).comp (fderiv ℝ Ψ z))).toLinearMap =
          Submodule.map eF.toLinearEquiv.toLinearMap
            (LinearMap.range (fderiv ℝ f x).toLinearMap) := by
        ext y
        simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          ContinuousLinearEquiv.coe_toLinearEquiv]
        constructor
        · rintro ⟨v, rfl⟩
          exact ⟨fderiv ℝ f x (fderiv ℝ Ψ z v), ⟨fderiv ℝ Ψ z v, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
          obtain ⟨v, hv⟩ := hΨ_surj u
          exact ⟨v, by rw [hv]; rfl⟩
      rw [hrange, LinearEquiv.finrank_map_eq eF.toLinearEquiv, hrank]
    have hres := snd_apply_zero_eq_zero_of_finrank_range_eq
      (M := (fderiv ℝ (fun y ↦ eF (f (Ψ y))) z).toLinearMap)
      (fun y ↦ by rw [hM_eq]; rfl) hM_rank w
    simpa [hM_eq] using hres

/-- Exact rank-`q` stratum version of the Quantitative Sard–Federer Theorem. -/
private lemma hausdorffMeasure_image_rank_eq_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {U : Set E} (hU : IsOpen U) {f : E → F} {r : ℕ} (hr : 1 ≤ r) (hf : ContDiffOn ℝ r f U)
    {q : ℕ} (hq : q < finrank ℝ E) :
    μH[(q : ℝ) + ((finrank ℝ E - q : ℕ) : ℝ) / (r : ℝ)]
      (f '' {x ∈ U | finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) = q}) = 0 := by
  set s : ℝ := (q : ℝ) + ((finrank ℝ E - q : ℕ) : ℝ) / (r : ℝ)
  have hs_nonneg : 0 ≤ s := by positivity
  refine TauCeti.measure_image_null_of_locally_null (HereditarilyLindelofSpace.isLindelof _)
    fun a ha ↦ ?_
  obtain ⟨p, eF, W₀, Φ, g, hWopen, hWmem, -, hgc, hWfeq, hWdv⟩ :=
    exists_local_straightening_of_finrank_range_eq hU hr hf ha.1 ha.2
  refine ⟨{x ∈ U | finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) = q} ∩ W₀,
    inter_mem_nhdsWithin _ (hWopen.mem_nhds hWmem), ?_⟩
  let A : Set ((Fin q → ℝ) × (Fin (finrank ℝ E - q) → ℝ)) :=
    Φ '' ({x ∈ U | finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) = q} ∩ W₀)
  have hA : ∀ z ∈ A, ∀ w : Fin (finrank ℝ E - q) → ℝ, fderiv ℝ g z (0, w) = 0 := by
    rintro _ ⟨x, ⟨⟨-, hxr⟩, hxW⟩, rfl⟩ w
    exact hWdv x hxW hxr w
  have hnullA :
      μH[s] ((fun z : (Fin q → ℝ) × (Fin (finrank ℝ E - q) → ℝ) ↦ (z.1, g z)) '' A) = 0 :=
    hausdorffMeasure_image_fiberMap_eq_zero (by omega) hr hgc hA
  have hsub : f '' ({x ∈ U | finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) = q} ∩ W₀) ⊆
      eF.symm '' ((fun z ↦ (z.1, g z)) '' A) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨eF (f x), ?_, eF.symm_apply_apply (f x)⟩
    refine ⟨Φ x, ⟨x, hx, rfl⟩, ?_⟩
    exact (hWfeq x hx.2).symm
  refine measure_mono_null hsub ?_
  have hlip := eF.symm.lipschitzWith.hausdorffMeasure_image_le hs_nonneg
    ((fun z ↦ (z.1, g z)) '' A)
  rw [hnullA, mul_zero] at hlip
  exact nonpos_iff_eq_zero.mp hlip

/-- **Quantitative Sard–Federer Theorem** (Federer 1969, §3.4.3; Sard 1958, Theorem 1).
Let `E, F` be finite-dimensional real normed spaces, `U ⊆ E` open, `f : E → F` of class `C^r` on
`U` (`1 ≤ r`), and `q < finrank ℝ E`. Then for every `s ≥ q + (finrank ℝ E - q) / r`, the
`s`-dimensional Hausdorff measure of the image of the rank-at-most-`q` locus
`{x ∈ U | finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) ≤ q}` is zero. -/
theorem hausdorffMeasure_image_rank_le_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {U : Set E} (hU : IsOpen U) {f : E → F} {r : ℕ} (hr : 1 ≤ r) (hf : ContDiffOn ℝ r f U)
    {q : ℕ} (hq : q < finrank ℝ E)
    {s : ℝ} (hs : (q : ℝ) + ((finrank ℝ E - q : ℕ) : ℝ) / (r : ℝ) ≤ s) :
    μH[s] (f '' {x ∈ U | finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) ≤ q}) = 0 := by
  have hcov : {x ∈ U | finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) ≤ q} ⊆
      ⋃ j ∈ Finset.range (q + 1),
        {x ∈ U | finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) = j} := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hx.2), hx.1, rfl⟩
  refine measure_mono_null (image_mono hcov) ?_
  rw [image_iUnion₂]
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun j hj ↦ ?_
  have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjm : j < finrank ℝ E := lt_of_le_of_lt hjq hq
  have hexp : (j : ℝ) + ((finrank ℝ E - j : ℕ) : ℝ) / (r : ℝ) ≤ s := by
    refine le_trans ?_ hs
    have h1 : ((finrank ℝ E - j : ℕ) : ℝ) = (finrank ℝ E : ℝ) - (j : ℝ) :=
      Nat.cast_sub hjm.le
    have h2 : ((finrank ℝ E - q : ℕ) : ℝ) = (finrank ℝ E : ℝ) - (q : ℝ) :=
      Nat.cast_sub hq.le
    rw [h1, h2]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
    have hjq' : (j : ℝ) ≤ (q : ℝ) := by exact_mod_cast hjq
    have hdiv : ((finrank ℝ E : ℝ) - (j : ℝ)) / (r : ℝ) -
        ((finrank ℝ E : ℝ) - (q : ℝ)) / (r : ℝ) = ((q : ℝ) - (j : ℝ)) / (r : ℝ) := by ring
    have hstep : ((q : ℝ) - (j : ℝ)) / (r : ℝ) ≤ (q : ℝ) - (j : ℝ) :=
      div_le_self (by linarith) hr1
    linarith
  exact nonpos_iff_eq_zero.mp
    ((Measure.hausdorffMeasure_mono hexp _).trans_eq
      (hausdorffMeasure_image_rank_eq_eq_zero hU hr hf hjm))

/-- **Quantitative Sard–Federer Theorem for critical values on an open set.**
For a `C^r` map `f : E → F` (`1 ≤ r`) on an open set `U ⊆ E` between finite-dimensional real normed
spaces with `1 ≤ finrank ℝ F ≤ finrank ℝ E`, the critical values of `f` on `U` have `s`-dimensional
Hausdorff measure zero for every `s ≥ (finrank ℝ F - 1) + (finrank ℝ E - finrank ℝ F + 1) / r`. -/
theorem hausdorffMeasure_criticalValuesOn_eq_zero_of_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {U : Set E} (hU : IsOpen U) {f : E → F} {r : ℕ} (hr : 1 ≤ r) (hf : ContDiffOn ℝ r f U)
    (hF : 1 ≤ finrank ℝ F) (hFE : finrank ℝ F ≤ finrank ℝ E)
    {s : ℝ} (hs : (finrank ℝ F - 1 : ℝ) +
      ((finrank ℝ E - finrank ℝ F + 1 : ℕ) : ℝ) / (r : ℝ) ≤ s) :
    μH[s] (f '' {x ∈ U | ¬ Surjective (fderiv ℝ f x)}) = 0 := by
  have hcrit : {x ∈ U | ¬ Surjective (fderiv ℝ f x)} =
      {x ∈ U | finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) ≤ finrank ℝ F - 1} := by
    ext x
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro _
    change ¬ Surjective (fderiv ℝ f x).toLinearMap ↔ _
    rw [← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq]
    have hle : finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) ≤ finrank ℝ F :=
      Submodule.finrank_le _
    omega
  rw [hcrit]
  refine hausdorffMeasure_image_rank_le_eq_zero hU hr hf (q := finrank ℝ F - 1) (by omega) ?_
  have hq : ((finrank ℝ F - 1 : ℕ) : ℝ) = (finrank ℝ F : ℝ) - 1 := by
    rw [Nat.cast_sub hF, Nat.cast_one]
  have hdiff : finrank ℝ E - (finrank ℝ F - 1) = finrank ℝ E - finrank ℝ F + 1 := by omega
  rw [hq, hdiff]
  exact hs

/-- **Hausdorff measure of a `C¹` image above the domain dimension.**
If `f : E → F` is `C¹` on an open subset `U ⊆ E` between finite-dimensional real normed spaces,
then `μH[s] (f '' U) = 0` for every `s > finrank ℝ E`. -/
theorem hausdorffMeasure_image_eq_zero_of_finrank_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ 1 f U)
    {s : ℝ} (hs : (finrank ℝ E : ℝ) < s) :
    μH[s] (f '' U) = 0 := by
  borelize E
  have hs_nonneg : 0 ≤ s := (Nat.cast_nonneg (finrank ℝ E)).trans hs.le
  refine TauCeti.measure_image_null_of_locally_null (HereditarilyLindelofSpace.isLindelof _)
    fun a ha ↦ ?_
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU a ha
  have hBsub : closedBall a (ρ / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hρU
  refine ⟨U ∩ closedBall a (ρ / 2),
    inter_mem_nhdsWithin U (closedBall_mem_nhds a (by positivity)), ?_⟩
  obtain ⟨K, hK⟩ := (hf.mono hBsub).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall a (ρ / 2)) (isCompact_closedBall a (ρ / 2))
  have hBfin : μH[(finrank ℝ E : ℝ)] (closedBall a (ρ / 2)) ≠ (⊤ : ℝ≥0∞) :=
    (isCompact_closedBall a (ρ / 2)).measure_lt_top.ne
  have hBzero : μH[s] (closedBall a (ρ / 2)) = 0 :=
    (Measure.hausdorffMeasure_zero_or_top hs (closedBall a (ρ / 2))).resolve_right hBfin
  refine measure_mono_null (image_mono inter_subset_right) ?_
  have hlip := hK.hausdorffMeasure_image_le hs_nonneg
  rw [hBzero, mul_zero] at hlip
  exact nonpos_iff_eq_zero.mp hlip

/-- **Global Quantitative Sard–Federer Theorem for critical values.**
For a globally `C^r` map `f : E → F` (`1 ≤ r`) between finite-dimensional real normed spaces with
`1 ≤ finrank ℝ F ≤ finrank ℝ E`, the critical values of `f` have `s`-dimensional Hausdorff measure
zero for every `s ≥ (finrank ℝ F - 1) + (finrank ℝ E - finrank ℝ F + 1) / r`. -/
theorem hausdorffMeasure_criticalValues_eq_zero_of_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {r : ℕ} (hr : 1 ≤ r) (hf : ContDiff ℝ r f)
    (hF : 1 ≤ finrank ℝ F) (hFE : finrank ℝ F ≤ finrank ℝ E)
    {s : ℝ} (hs : (finrank ℝ F - 1 : ℝ) +
      ((finrank ℝ E - finrank ℝ F + 1 : ℕ) : ℝ) / (r : ℝ) ≤ s) :
    μH[s] (f '' {x | ¬ Surjective (fderiv ℝ f x)}) = 0 := by
  simpa using hausdorffMeasure_criticalValuesOn_eq_zero_of_le isOpen_univ hr hf.contDiffOn
    hF hFE hs

/-- **Global Hausdorff measure of a `C¹` range above the domain dimension.**
If `f : E → F` is globally `C¹` between finite-dimensional real normed spaces, then
`μH[s] (Set.range f) = 0` for every `s > finrank ℝ E`. -/
theorem hausdorffMeasure_range_eq_zero_of_finrank_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E → F} (hf : ContDiff ℝ 1 f) {s : ℝ} (hs : (finrank ℝ E : ℝ) < s) :
    μH[s] (Set.range f) = 0 := by
  simpa [Set.image_univ] using
    hausdorffMeasure_image_eq_zero_of_finrank_lt isOpen_univ hf.contDiffOn hs

/-! ### Section 4: Concrete Nontrivial Witnesses -/

/-- Positive witness for `FiberFlatAlong` on the nontrivial product `(Fin 1 → ℝ) × (Fin 1 → ℝ)`:
the quadratic function `h (u, v) = (v 0) ^ 2` is fiber-flat of order `1` along `φ (u, t) = t` on
the zero-fiber slice `{x | x.2 = 0}`. -/
theorem fiberFlatAlong_sq_witness :
    FiberFlatAlong (0 : Fin 1 → ℝ)
      (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ x.2)
      {x : (Fin 1 → ℝ) × (Fin 1 → ℝ) | x.2 = 0} 1
      (fun x ↦ (x.2 0) ^ 2) := by
  rw [fiberFlatAlong_iff]
  intro ε hε
  refine ⟨ε, hε, fun u _ t₀ _ t₁ _ hS hdist ↦ ?_⟩
  have ht₀ : t₀ = 0 := hS
  subst ht₀
  rw [sub_zero] at hdist
  dsimp only
  rw [sub_zero, pow_one, abs_of_nonneg (sq_nonneg _)]
  have hnorm : |t₁ 0| ≤ ‖t₁‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm t₁ 0
  have hsq : (t₁ 0) ^ 2 ≤ ‖t₁‖ ^ 2 := by
    nlinarith [abs_nonneg (t₁ 0), sq_abs (t₁ 0)]
  nlinarith [norm_nonneg t₁]

/-- Negative witness for `FiberFlatAlong` on `(Fin 1 → ℝ) × (Fin 1 → ℝ)`: the linear coordinate
`h (u, v) = v 0` is not fiber-flat of order `1` along `φ (u, t) = t` on `{x | x.2 = 0}`. -/
theorem not_fiberFlatAlong_linear_witness :
    ¬ FiberFlatAlong (0 : Fin 1 → ℝ)
      (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ x.2)
      {x : (Fin 1 → ℝ) × (Fin 1 → ℝ) | x.2 = 0} 1
      (fun x ↦ x.2 0) := by
  rw [fiberFlatAlong_iff]
  push Not
  refine ⟨1 / 2, by norm_num, fun δ hδ ↦ ?_⟩
  set c : ℝ := min (δ / 2) 1
  have hc_pos : 0 < c := lt_min (half_pos hδ) one_pos
  have hc_le1 : c ≤ 1 := min_le_right _ _
  have hc_lt : c < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨0, mem_closedBall_self zero_le_one, 0, mem_closedBall_self zero_le_one,
    fun _ ↦ c, ?_, rfl, ?_, ?_⟩
  · rw [mem_closedBall_iff_norm, sub_zero]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by
      simpa [Real.norm_eq_abs, abs_of_pos hc_pos] using hc_le1
  · rw [sub_zero]
    have hnorm : ‖(fun _ : Fin 1 ↦ c)‖ = c := by
      rw [Pi.norm_def]
      simp [Real.norm_eq_abs, abs_of_pos hc_pos]
    rwa [hnorm]
  · rw [sub_zero, pow_one]
    have hnorm : ‖(fun _ : Fin 1 ↦ c)‖ = c := by
      rw [Pi.norm_def]
      simp [Real.norm_eq_abs, abs_of_pos hc_pos]
    rw [hnorm, abs_of_pos hc_pos]
    linarith

/-- Concrete nontrivial witness for `hausdorffMeasure_criticalValues_eq_zero_of_le`: the `C²` fold
map `f (x, y) = (x, y ^ 2)` on `ℝ × ℝ` has critical values of `3 / 2`-dimensional Hausdorff
measure zero. -/
theorem hausdorffMeasure_criticalValues_fold_witness :
    μH[(3 / 2 : ℝ)]
      ((fun p : ℝ × ℝ ↦ (p.1, p.2 ^ 2)) ''
        {p : ℝ × ℝ | ¬ Surjective (fderiv ℝ (fun q : ℝ × ℝ ↦ (q.1, q.2 ^ 2)) p)}) = 0 := by
  have hf : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, p.2 ^ 2)) :=
    contDiff_fst.prodMk (contDiff_snd.pow 2)
  refine hausdorffMeasure_criticalValues_eq_zero_of_le (r := 2) (by omega) hf
    (by simp [finrank_prod]) (le_rfl) ?_
  norm_num [finrank_prod]

end MeasureTheory

end

