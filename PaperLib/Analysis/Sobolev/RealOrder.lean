/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoVec
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Calculus.IteratedGradient.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Arbitrary Real-Order Hilbertian Sobolev Spaces `H^s(Ω)`

This module develops arbitrary non-negative real-order Hilbertian Sobolev–Slobodeckij spaces
`H^s(Ω)` (`s ≥ 0`) on an open subset `Ω` of a finite-dimensional real inner product space `E`,
unifying `TauCeti.Wkp` at integer orders `k = ⌊s⌋₊` with vector-valued Gagliardo–Slobodeckij
seminorm integrability of the highest weak derivative at remainder `σ = s - ⌊s⌋₊ ∈ (0, 1)`.

## Main declarations

* `MeasureTheory.iteratedGradientIso`, `MeasureTheory.iteratedGradientChain_eq_iteratedGradientIso`,
  `MeasureTheory.norm_iteratedGradientChain_sub_eq`: canonical linear isometry identifying
  `TauCeti.iteratedGradientChain f j x` with `iteratedFDeriv ℝ (j + 1) f x`.
* `MeasureTheory.hsTopSlobodeckijEnergy`, `MeasureTheory.hsEnergy`, `MeasureTheory.hsSeminorm`,
  `MeasureTheory.hsNorm`, `MeasureTheory.MemHs`: real-order Hilbertian Sobolev energy, seminorm,
  norm, and membership predicate.
* `MeasureTheory.memHs_natCast_iff`, `MeasureTheory.memHs_zero_iff`, `MeasureTheory.memHs_one_iff`,
  `MeasureTheory.memHs_iff_memWsp`: integer-order equivalence (`TauCeti.Wkp volume Ω 2 k`) and
  `(0, 1)`-order equivalence (`TauCeti.MemWsp 2 s Ω`).
* `MeasureTheory.MemHs.add`, `MeasureTheory.MemHs.neg`, `MeasureTheory.MemHs.sub`,
  `MeasureTheory.MemHs.smul`, `MeasureTheory.memHs_const_of_measure_lt_top`: vector-space closure
  and constant-function membership.
* `MeasureTheory.hsEnergy_mono`, `MeasureTheory.hsNorm_mono`, `MeasureTheory.MemHs.mono`,
  `MeasureTheory.MemHs.of_le_same_floor`, `MeasureTheory.MemHs.of_natCast_le`: domain antitonicity
  and lower-order monotonicity.

## References

* Thomas Apel, Philipp Zilk, *Isogeometric analysis of the Laplace eigenvalue problem on
  circular sectors: Regularity properties, graded meshes & variational crimes*, arXiv:2402.16589
  (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Isometric identification of `TauCeti.iteratedGradientChain` and `iteratedFDeriv` -/

section IteratedGradientEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private def postcompLinearIsometryEquiv {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) :
    (E →L[ℝ] A) ≃ₗᵢ[ℝ] (E →L[ℝ] B) where
  toFun L := e.toContinuousLinearEquiv.toContinuousLinearMap.comp L
  invFun L := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp L
  left_inv L := by ext x; simp
  right_inv L := by ext x; simp
  map_add' L₁ L₂ := by ext x; simp
  map_smul' c L := by ext x; simp
  norm_map' L := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x ↦ ?_
      change ‖e (L x)‖ ≤ ‖L‖ * ‖x‖
      rw [e.norm_map]
      exact L.le_opNorm x
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have h := (e.toContinuousLinearEquiv.toContinuousLinearMap.comp L).le_opNorm x
      have h1 : ‖(e.toContinuousLinearEquiv.toContinuousLinearMap.comp L) x‖ = ‖L x‖ := by
        change ‖e (L x)‖ = ‖L x‖
        exact e.norm_map (L x)
      rwa [h1] at h

/-- Canonical linear isometry equivalence identifying the space of symmetric/multilinear `(j+1)`st
derivatives `ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) ℝ` with
`TauCeti.IteratedGradient E j`. -/
def iteratedGradientIso :
    (j : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) ℝ ≃ₗᵢ[ℝ] IteratedGradient E j
  | 0 => (continuousMultilinearCurryFin1 ℝ E ℝ).trans (InnerProductSpace.toDual ℝ E).symm
  | j + 1 =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 2) ↦ E) ℝ).trans
        (postcompLinearIsometryEquiv (iteratedGradientIso j))

omit [CompleteSpace E] in
private lemma fderiv_comp_linearIsometryEquiv {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) (g : E → A)
    (x : E) :
    fderiv ℝ (fun y ↦ e (g y)) x =
      e.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ g x) := by
  let eC : A ≃L[ℝ] B := e.toContinuousLinearEquiv
  have he : (fun y ↦ e (g y)) = fun y ↦ eC (g y) := rfl
  rw [he]
  by_cases hg : DifferentiableAt ℝ g x
  · exact (eC.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  · have hng : ¬ DifferentiableAt ℝ (fun y ↦ eC (g y)) x := fun h ↦
      hg ((eC.symm.hasFDerivAt.comp x h.hasFDerivAt).differentiableAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp))
    rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hng,
      ContinuousLinearMap.comp_zero]

/-- Pointwise identification of `TauCeti.iteratedGradientChain f j x` with
`MeasureTheory.iteratedGradientIso j (iteratedFDeriv ℝ (j + 1) f x)`. -/
theorem iteratedGradientChain_eq_iteratedGradientIso (f : E → ℝ) :
    ∀ (j : ℕ) (x : E),
      iteratedGradientChain f j x = iteratedGradientIso (E := E) j (iteratedFDeriv ℝ (j + 1) f x)
  | 0, x => by
      rw [iteratedGradientChain_zero, gradient, iteratedGradientIso]
      dsimp only [LinearIsometryEquiv.trans_apply]
      congr 1
      ext v
      simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  | j + 1, x => by
      rw [iteratedGradientChain_succ]
      have heq : iteratedGradientChain f j =
          fun y ↦ (iteratedGradientIso (E := E) j) (iteratedFDeriv ℝ (j + 1) f y) :=
        funext (iteratedGradientChain_eq_iteratedGradientIso f j)
      rw [heq, fderiv_comp_linearIsometryEquiv (iteratedGradientIso (E := E) j)
        (iteratedFDeriv ℝ (j + 1) f) x, fderiv_iteratedFDeriv]
      rfl

/-- Pointwise difference norm equality between `TauCeti.iteratedGradientChain` and
`iteratedFDeriv`. -/
theorem norm_iteratedGradientChain_sub_eq (f : E → ℝ) (j : ℕ) (x y : E) :
    ‖iteratedGradientChain f j x - iteratedGradientChain f j y‖ =
      ‖iteratedFDeriv ℝ (j + 1) f x - iteratedFDeriv ℝ (j + 1) f y‖ := by
  rw [iteratedGradientChain_eq_iteratedGradientIso f j x,
    iteratedGradientChain_eq_iteratedGradientIso f j y, ← map_sub,
    LinearIsometryEquiv.norm_map]

end IteratedGradientEquiv

/-! ### Arbitrary real-order Hilbertian Sobolev space `H^s(Ω)` -/

section RealOrderHs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Top-order fractional Gagliardo–Slobodeckij energy of a `W^{k,2}(Ω)` element at fractional
remainder `σ`: `gagliardoEnergy 2 σ Ω w` when `k = 0`, and
`gagliardoVecEnergy 2 σ Ω (Wkp.iteratedGradient j w)` when `k = j + 1`. -/
def hsTopSlobodeckijEnergy (Ω : Opens E) (σ : ℝ) :
    ∀ (k : ℕ), Wkp (volume : Measure E) Ω 2 k → ℝ≥0∞
  | 0, w => gagliardoEnergy 2 σ (Ω : Set E) (w : E → ℝ)
  | j + 1, w => gagliardoVecEnergy 2 σ (Ω : Set E)
      (Wkp.iteratedGradient j w : E → IteratedGradient E j)

/-- Unfolding `MeasureTheory.hsTopSlobodeckijEnergy` at order `0`. -/
@[simp]
theorem hsTopSlobodeckijEnergy_zero (Ω : Opens E) (σ : ℝ) (w : Wkp (volume : Measure E) Ω 2 0) :
    hsTopSlobodeckijEnergy Ω σ 0 w = gagliardoEnergy 2 σ (Ω : Set E) (w : E → ℝ) := by rfl

/-- Unfolding `MeasureTheory.hsTopSlobodeckijEnergy` at order `j + 1`. -/
@[simp]
theorem hsTopSlobodeckijEnergy_succ (Ω : Opens E) (σ : ℝ) (j : ℕ)
    (w : Wkp (volume : Measure E) Ω 2 (j + 1)) :
    hsTopSlobodeckijEnergy Ω σ (j + 1) w =
      gagliardoVecEnergy 2 σ (Ω : Set E) (Wkp.iteratedGradient j w : E → IteratedGradient E j) := by
  rfl

private theorem hsTopSlobodeckijEnergy_zero_wkp (Ω : Opens E) (σ : ℝ) (k : ℕ) :
    hsTopSlobodeckijEnergy Ω σ k (0 : Wkp (volume : Measure E) Ω 2 k) = 0 := by
  cases k with
  | zero =>
      rw [hsTopSlobodeckijEnergy_zero, gagliardoEnergy_congr_ae (Lp.coeFn_zero ℝ 2 _)]
      exact gagliardoEnergy_zero zero_lt_two σ (Ω : Set E)
  | succ j =>
      have hgrad : Wkp.iteratedGradient j (0 : Wkp (volume : Measure E) Ω 2 (j + 1)) = 0 := by
        rw [← Wkp.iteratedGradientL_apply, map_zero]
      rw [hsTopSlobodeckijEnergy_succ, hgrad,
        gagliardoVecEnergy_congr_ae (Lp.coeFn_zero (IteratedGradient E j) 2 _)]
      exact gagliardoVecEnergy_zero zero_lt_two σ (Ω : Set E)

private theorem hsTopSlobodeckijEnergy_neg (Ω : Opens E) (σ : ℝ) (k : ℕ)
    (w : Wkp (volume : Measure E) Ω 2 k) :
    hsTopSlobodeckijEnergy Ω σ k (-w) = hsTopSlobodeckijEnergy Ω σ k w := by
  cases k with
  | zero =>
      rw [hsTopSlobodeckijEnergy_zero, hsTopSlobodeckijEnergy_zero,
        gagliardoEnergy_congr_ae (Lp.coeFn_neg w), gagliardoEnergy_neg]
  | succ j =>
      have hgrad : Wkp.iteratedGradient j (-w) = -Wkp.iteratedGradient j w := by
        rw [← Wkp.iteratedGradientL_apply, map_neg, Wkp.iteratedGradientL_apply]
      rw [hsTopSlobodeckijEnergy_succ, hsTopSlobodeckijEnergy_succ, hgrad,
        gagliardoVecEnergy_congr_ae (Lp.coeFn_neg (Wkp.iteratedGradient j w)),
        gagliardoVecEnergy_neg]

private theorem hsTopSlobodeckijEnergy_smul (Ω : Opens E) (σ c : ℝ) (k : ℕ)
    (w : Wkp (volume : Measure E) Ω 2 k) :
    hsTopSlobodeckijEnergy Ω σ k (c • w) = ‖c‖ₑ ^ (2 : ℝ) * hsTopSlobodeckijEnergy Ω σ k w := by
  cases k with
  | zero =>
      rw [hsTopSlobodeckijEnergy_zero, hsTopSlobodeckijEnergy_zero,
        gagliardoEnergy_congr_ae (Lp.coeFn_smul c w), gagliardoEnergy_smul zero_le_two]
  | succ j =>
      have hgrad : Wkp.iteratedGradient j (c • w) = c • Wkp.iteratedGradient j w := by
        rw [← Wkp.iteratedGradientL_apply, map_smul, Wkp.iteratedGradientL_apply]
      rw [hsTopSlobodeckijEnergy_succ, hsTopSlobodeckijEnergy_succ, hgrad,
        gagliardoVecEnergy_congr_ae (Lp.coeFn_smul c (Wkp.iteratedGradient j w)),
        gagliardoVecEnergy_smul zero_le_two]

private theorem hsTopSlobodeckijEnergy_add_le (Ω : Opens E) (σ : ℝ) (k : ℕ)
    (w₁ w₂ : Wkp (volume : Measure E) Ω 2 k) :
    hsTopSlobodeckijEnergy Ω σ k (w₁ + w₂) ≤
      (2 : ℝ≥0∞) ^ (2 : ℝ) *
        (hsTopSlobodeckijEnergy Ω σ k w₁ + hsTopSlobodeckijEnergy Ω σ k w₂) := by
  cases k with
  | zero =>
      rw [hsTopSlobodeckijEnergy_zero, hsTopSlobodeckijEnergy_zero, hsTopSlobodeckijEnergy_zero,
        gagliardoEnergy_congr_ae (Lp.coeFn_add w₁ w₂)]
      exact gagliardoEnergy_add_le one_le_two σ (Ω : Set E)
        (Lp.aestronglyMeasurable w₁).aemeasurable
  | succ j =>
      have hgrad : Wkp.iteratedGradient j (w₁ + w₂) =
          Wkp.iteratedGradient j w₁ + Wkp.iteratedGradient j w₂ := by
        rw [← Wkp.iteratedGradientL_apply, map_add, Wkp.iteratedGradientL_apply,
          Wkp.iteratedGradientL_apply]
      rw [hsTopSlobodeckijEnergy_succ, hsTopSlobodeckijEnergy_succ, hsTopSlobodeckijEnergy_succ,
        hgrad, gagliardoVecEnergy_congr_ae
          (Lp.coeFn_add (Wkp.iteratedGradient j w₁) (Wkp.iteratedGradient j w₂))]
      exact gagliardoVecEnergy_add_le one_le_two σ (Ω : Set E)
        (Lp.aestronglyMeasurable (Wkp.iteratedGradient j w₁))

private theorem hsTopSlobodeckijEnergy_restrictL_le {Ω₁ Ω₂ : Opens E} (hΩ : Ω₁ ≤ Ω₂)
    (σ : ℝ) (k : ℕ) (w : Wkp (volume : Measure E) Ω₂ 2 k) :
    hsTopSlobodeckijEnergy Ω₁ σ k (Wkp.restrictL hΩ k w) ≤ hsTopSlobodeckijEnergy Ω₂ σ k w := by
  cases k with
  | zero =>
      rw [hsTopSlobodeckijEnergy_zero, hsTopSlobodeckijEnergy_zero]
      have hae : (Wkp.restrictL hΩ 0 w : E → ℝ) =ᵐ[volume.restrict (Ω₁ : Set E)] (w : E → ℝ) := by
        simpa only [Wkp.value_zero] using Wkp.value_restrictL_ae hΩ 0 w
      rw [gagliardoEnergy_congr_ae hae]
      exact gagliardoEnergy_mono (SetLike.coe_subset_coe.mpr hΩ) (w : E → ℝ)
  | succ j =>
      rw [hsTopSlobodeckijEnergy_succ, hsTopSlobodeckijEnergy_succ]
      have hae : (Wkp.iteratedGradient j (Wkp.restrictL hΩ (j + 1) w) :
          E → IteratedGradient E j) =ᵐ[volume.restrict (Ω₁ : Set E)]
          (Wkp.iteratedGradient j w : E → IteratedGradient E j) :=
        Wkp.iteratedGradient_restrictL_ae hΩ j w
      rw [gagliardoVecEnergy_congr_ae hae]
      exact gagliardoVecEnergy_mono (SetLike.coe_subset_coe.mpr hΩ) _

/-- Squared Hilbertian Sobolev energy of order `s ≥ 0` on `Ω`: equals
`‖w‖^2 + [w^{(k)}]_{H^σ(Ω)}^2` when `s = k + σ` (`k = ⌊s⌋₊`, `σ = s - k`) and `w ∈ W^{k,2}(Ω)`
represents `u`, and `⊤` otherwise. -/
def hsEnergy (Ω : Opens E) (s : ℝ) (u : E → ℝ) : ℝ≥0∞ :=
  if _hs : 0 ≤ s then by
    classical exact if hw : ∃ w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
        (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u
      then ‖Classical.choose hw‖ₑ ^ (2 : ℝ) +
        if 0 < s - (⌊s⌋₊ : ℝ) then
          hsTopSlobodeckijEnergy Ω (s - (⌊s⌋₊ : ℝ)) ⌊s⌋₊ (Classical.choose hw) else 0
      else ⊤
  else ⊤

/-- Unfolding lemma for `MeasureTheory.hsEnergy`. -/
theorem hsEnergy_def (Ω : Opens E) (s : ℝ) (u : E → ℝ) :
    hsEnergy Ω s u = if _hs : 0 ≤ s then by
      classical exact if hw : ∃ w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
          (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u
        then ‖Classical.choose hw‖ₑ ^ (2 : ℝ) +
          if 0 < s - (⌊s⌋₊ : ℝ) then
            hsTopSlobodeckijEnergy Ω (s - (⌊s⌋₊ : ℝ)) ⌊s⌋₊ (Classical.choose hw) else 0
        else ⊤
    else ⊤ := by rfl

/-- Membership predicate `u ∈ H^s(Ω)` for `s ≥ 0`: `u` admits a `W^{⌊s⌋₊, 2}(Ω)`
representative whose top weak derivative has finite Gagliardo–Slobodeckij energy of order
`s - ⌊s⌋₊` whenever `s ∉ ℕ₀`. -/
def MemHs (Ω : Opens E) (s : ℝ) (u : E → ℝ) : Prop :=
  0 ≤ s ∧ ∃ w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
    (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u ∧
    (0 < s - (⌊s⌋₊ : ℝ) → hsTopSlobodeckijEnergy Ω (s - (⌊s⌋₊ : ℝ)) ⌊s⌋₊ w ≠ ⊤)

/-- Unfolding lemma for `MeasureTheory.MemHs`. -/
theorem memHs_def (Ω : Opens E) (s : ℝ) (u : E → ℝ) :
    MemHs Ω s u ↔ 0 ≤ s ∧ ∃ w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
      (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u ∧
      (0 < s - (⌊s⌋₊ : ℝ) → hsTopSlobodeckijEnergy Ω (s - (⌊s⌋₊ : ℝ)) ⌊s⌋₊ w ≠ ⊤) := by rfl

/-- The real-valued `H^s(Ω)` Sobolev norm `(hsEnergy Ω s u).toReal ^ (1 / 2)`. -/
def hsNorm (Ω : Opens E) (s : ℝ) (u : E → ℝ) : ℝ := Real.sqrt (hsEnergy Ω s u).toReal

/-- Unfolding lemma for `MeasureTheory.hsNorm`. -/
theorem hsNorm_def (Ω : Opens E) (s : ℝ) (u : E → ℝ) :
    hsNorm Ω s u = Real.sqrt (hsEnergy Ω s u).toReal := by rfl

/-- Top-order real-valued seminorm of an integer-order Sobolev element `w ∈ W^{k,2}(Ω)`:
`‖w‖_{L^2}` when `k = 0`, and `‖∇^k w‖_{L^2}` when `k = j + 1`. -/
def wkpTopSeminorm {Ω : Opens E} : (k : ℕ) → Wkp (volume : Measure E) Ω 2 k → ℝ
  | 0, w => ‖w‖
  | j + 1, w => ‖Wkp.iteratedGradient j w‖

/-- Nonnegativity of `MeasureTheory.wkpTopSeminorm`. -/
theorem wkpTopSeminorm_nonneg {Ω : Opens E} :
    ∀ (k : ℕ) (w : Wkp (volume : Measure E) Ω 2 k), 0 ≤ wkpTopSeminorm k w
  | 0, w => norm_nonneg w
  | _ + 1, _ => norm_nonneg _

/-- At order `0`, `MeasureTheory.wkpTopSeminorm 0 w` equals `‖w‖`. -/
theorem wkpTopSeminorm_zero {Ω : Opens E} (w : Wkp (volume : Measure E) Ω 2 0) :
    wkpTopSeminorm 0 w = ‖w‖ := by
  rfl

/-- At positive order `j + 1`, `MeasureTheory.wkpTopSeminorm (j + 1) w` equals
`‖Wkp.iteratedGradient j w‖`. -/
theorem wkpTopSeminorm_succ {Ω : Opens E} (j : ℕ) (w : Wkp (volume : Measure E) Ω 2 (j + 1)) :
    wkpTopSeminorm (j + 1) w = ‖Wkp.iteratedGradient j w‖ := by
  rfl

/-- The real-valued top-order `H^s(Ω)` seminorm. -/
def hsSeminorm (Ω : Opens E) (s : ℝ) (u : E → ℝ) : ℝ :=
  if _hs : 0 ≤ s then by
    classical exact if hw : ∃ w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
        (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u
      then if 0 < s - (⌊s⌋₊ : ℝ) then
          Real.sqrt (hsTopSlobodeckijEnergy Ω (s - (⌊s⌋₊ : ℝ)) ⌊s⌋₊ (Classical.choose hw)).toReal
        else wkpTopSeminorm ⌊s⌋₊ (Classical.choose hw)
      else 0
  else 0

/-- Unfolding lemma for `MeasureTheory.hsSeminorm`. -/
theorem hsSeminorm_def (Ω : Opens E) (s : ℝ) (u : E → ℝ) :
    hsSeminorm Ω s u = if _hs : 0 ≤ s then by
      classical exact if hw : ∃ w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
          (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u
        then if 0 < s - (⌊s⌋₊ : ℝ) then
            Real.sqrt (hsTopSlobodeckijEnergy Ω (s - (⌊s⌋₊ : ℝ)) ⌊s⌋₊ (Classical.choose hw)).toReal
          else wkpTopSeminorm ⌊s⌋₊ (Classical.choose hw)
        else 0
    else 0 := by rfl

/-- Nonnegativity of `MeasureTheory.hsSeminorm`. -/
theorem hsSeminorm_nonneg (Ω : Opens E) (s : ℝ) (u : E → ℝ) : 0 ≤ hsSeminorm Ω s u := by
  rw [hsSeminorm_def]; split_ifs
  · exact Real.sqrt_nonneg _
  · exact wkpTopSeminorm_nonneg _ _
  · exact le_rfl
  · exact le_rfl

/-- Uniqueness of the `TauCeti.Wkp` representative of `u` on `Ω`. -/
theorem wkp_eq_of_value_ae_eq {Ω : Opens E} {k : ℕ} {w₁ w₂ : Wkp (volume : Measure E) Ω 2 k}
    {u : E → ℝ} (h₁ : (Wkp.value k w₁ : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u)
    (h₂ : (Wkp.value k w₂ : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u) : w₁ = w₂ :=
  Wkp.ext k (Lp.ext (h₁.trans h₂.symm))

/-- Almost-everywhere invariance of `MeasureTheory.hsSeminorm`. -/
theorem hsSeminorm_congr_ae {Ω : Opens E} {s : ℝ} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict (Ω : Set E)] v) : hsSeminorm Ω s u = hsSeminorm Ω s v := by
  by_cases hs : 0 ≤ s
  · by_cases hex : ∃ w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
        (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u
    · obtain ⟨w, hw⟩ := hex
      have hex₁ : ∃ w' : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
          (Wkp.value ⌊s⌋₊ w' : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u := ⟨w, hw⟩
      have hex' : ∃ w' : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
          (Wkp.value ⌊s⌋₊ w' : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] v := ⟨w, hw.trans h⟩
      simp only [hsSeminorm_def, hs, ↓reduceDIte, hex₁, hex']
      rw [wkp_eq_of_value_ae_eq (Classical.choose_spec hex₁) hw,
        wkp_eq_of_value_ae_eq (Classical.choose_spec hex') (hw.trans h)]
    · have hex' : ¬ ∃ w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
          (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] v :=
        fun ⟨w, hw⟩ ↦ hex ⟨w, hw.trans h.symm⟩
      simp [hsSeminorm_def, hs, hex, hex']
  · simp [hsSeminorm_def, hs]

/-- Exact evaluation of `MeasureTheory.hsEnergy` given a `TauCeti.Wkp` representative `w` of `u`. -/
theorem hsEnergy_eq_of_wkp {Ω : Opens E} {s : ℝ} (hs : 0 ≤ s)
    {w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊} {u : E → ℝ}
    (hw : (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u) :
    hsEnergy Ω s u = ‖w‖ₑ ^ (2 : ℝ) +
      if 0 < s - (⌊s⌋₊ : ℝ) then hsTopSlobodeckijEnergy Ω (s - (⌊s⌋₊ : ℝ)) ⌊s⌋₊ w else 0 := by
  have hex : ∃ w' : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
      (Wkp.value ⌊s⌋₊ w' : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u := ⟨w, hw⟩
  simp only [hsEnergy_def, hs, ↓reduceDIte, hex]
  rw [wkp_eq_of_value_ae_eq (Classical.choose_spec hex) hw]

private theorem hsEnergy_eq_of_floor {Ω : Opens E} {s : ℝ} (hs : 0 ≤ s) {k : ℕ}
    (hk : ⌊s⌋₊ = k) {w : Wkp (volume : Measure E) Ω 2 k} {u : E → ℝ}
    (hw : (Wkp.value k w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u) :
    hsEnergy Ω s u = ‖w‖ₑ ^ (2 : ℝ) +
      if 0 < s - (k : ℝ) then hsTopSlobodeckijEnergy Ω (s - (k : ℝ)) k w else 0 := by
  subst hk; exact hsEnergy_eq_of_wkp hs hw

/-- `u ∈ H^s(Ω)` if and only if its `MeasureTheory.hsEnergy` is finite. -/
theorem memHs_iff_hsEnergy_ne_top (Ω : Opens E) (s : ℝ) (u : E → ℝ) :
    MemHs Ω s u ↔ hsEnergy Ω s u ≠ ⊤ := by
  constructor
  · rintro ⟨hs, w, hw, hfrac⟩
    rw [hsEnergy_eq_of_wkp hs hw]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_lt_top.ne, ?_⟩
    split_ifs with hf
    · exact hfrac hf
    · exact ENNReal.zero_ne_top
  · intro hne
    by_cases hs : 0 ≤ s
    · simp only [hsEnergy_def, hs, ↓reduceDIte] at hne
      by_cases hex : ∃ w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
          (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u
      · rw [dite_eq_left hex, ENNReal.add_ne_top] at hne
        refine ⟨hs, Classical.choose hex, Classical.choose_spec hex, fun hf ↦ ?_⟩
        simpa [hf] using hne.2
      · rw [dite_eq_right hex] at hne; exact absurd rfl hne
    · simp [hsEnergy_def, hs] at hne

/-- Nonnegativity of `s` from `MeasureTheory.MemHs`. -/
theorem MemHs.nonneg {Ω : Opens E} {s : ℝ} {u : E → ℝ} (hu : MemHs Ω s u) : 0 ≤ s := hu.1

/-- Extracting a `W^{⌊s⌋₊, 2}(Ω)` representative from `MeasureTheory.MemHs`. -/
theorem MemHs.exists_wkp {Ω : Opens E} {s : ℝ} {u : E → ℝ} (hu : MemHs Ω s u) :
    ∃ w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
      (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u :=
  ⟨hu.2.choose, hu.2.choose_spec.1⟩

/-- Every `u ∈ H^s(Ω)` lies in `L^2(Ω)`. -/
theorem MemHs.memLp {Ω : Opens E} {s : ℝ} {u : E → ℝ} (hu : MemHs Ω s u) :
    MemLp u 2 (volume.restrict (Ω : Set E)) := by
  obtain ⟨w, hw⟩ := hu.exists_wkp; exact (Lp.memLp (Wkp.value ⌊s⌋₊ w)).ae_eq hw

/-- Almost-everywhere equal functions on `Ω` have equal `MeasureTheory.hsEnergy`. -/
theorem hsEnergy_congr_ae {Ω : Opens E} {s : ℝ} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict (Ω : Set E)] v) : hsEnergy Ω s u = hsEnergy Ω s v := by
  by_cases hs : 0 ≤ s
  · by_cases hex : ∃ w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
        (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u
    · obtain ⟨w, hw⟩ := hex
      rw [hsEnergy_eq_of_wkp hs hw, hsEnergy_eq_of_wkp hs (hw.trans h)]
    · have hex' : ¬ ∃ w : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊,
          (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] v :=
        fun ⟨w, hw⟩ ↦ hex ⟨w, hw.trans h.symm⟩
      simp [hsEnergy_def, hs, hex, hex']
  · simp [hsEnergy_def, hs]

/-- Almost-everywhere invariance of `MeasureTheory.MemHs`. -/
theorem MemHs.congr_ae {Ω : Opens E} {s : ℝ} {u v : E → ℝ} (hu : MemHs Ω s u)
    (h : u =ᵐ[volume.restrict (Ω : Set E)] v) : MemHs Ω s v := by
  rwa [memHs_iff_hsEnergy_ne_top, ← hsEnergy_congr_ae h, ← memHs_iff_hsEnergy_ne_top]

/-- Almost-everywhere invariance of `MeasureTheory.hsNorm`. -/
theorem hsNorm_congr_ae {Ω : Opens E} {s : ℝ} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict (Ω : Set E)] v) : hsNorm Ω s u = hsNorm Ω s v := by
  simp only [hsNorm_def, hsEnergy_congr_ae h]

/-- Nonnegativity of `MeasureTheory.hsNorm`. -/
theorem hsNorm_nonneg (Ω : Opens E) (s : ℝ) (u : E → ℝ) : 0 ≤ hsNorm Ω s u := Real.sqrt_nonneg _

/-- Exact characterization at non-negative integer orders `k : ℕ`: `u ∈ H^k(Ω)` iff `u` admits
a representative in `TauCeti.Wkp volume Ω 2 k`. -/
theorem memHs_natCast_iff (Ω : Opens E) (k : ℕ) (u : E → ℝ) :
    MemHs Ω (k : ℝ) u ↔
      ∃ w : Wkp (volume : Measure E) Ω 2 k,
        (Wkp.value k w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u := by
  rw [memHs_def, Nat.floor_natCast]; simp [Nat.cast_nonneg]

/-- Every element of `TauCeti.Wkp volume Ω 2 k` defines an `H^k(Ω)` function. -/
theorem memHs_of_wkp (Ω : Opens E) (k : ℕ) (w : Wkp (volume : Measure E) Ω 2 k) :
    MemHs Ω (k : ℝ) (Wkp.value k w) :=
  (memHs_natCast_iff Ω k _).mpr ⟨w, EventuallyEq.rfl⟩

/-- Order-`0` equivalence: `u ∈ H^0(Ω)` iff `u ∈ L^2(Ω)`. -/
theorem memHs_zero_iff (Ω : Opens E) (u : E → ℝ) :
    MemHs Ω 0 u ↔ MemLp u 2 (volume.restrict (Ω : Set E)) := by
  rw [← Nat.cast_zero, memHs_natCast_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ (Lp.memLp w).ae_eq (by rwa [Wkp.value_zero] at hw), fun hu ↦ ?_⟩
  let w : Wkp (volume : Measure E) Ω 2 0 := hu.toLp u
  exact ⟨w, by rw [Wkp.value_zero]; exact hu.coeFn_toLp⟩

/-- Order-`1` equivalence: `u ∈ H^1(Ω)` iff `u` is represented by an element of `W^{1,2}(Ω)`. -/
theorem memHs_one_iff (Ω : Opens E) (u : E → ℝ) :
    MemHs Ω 1 u ↔
      ∃ w : W1p (volume : Measure E) Ω 2,
        (W1p.value w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u := by
  rw [← Nat.cast_one, memHs_natCast_iff]
  constructor
  · rintro ⟨w, hw⟩
    let w₁ : W1p (volume : Measure E) Ω 2 := w
    exact ⟨w₁, by simpa only [Wkp.value_one] using hw⟩
  · rintro ⟨w, hw⟩
    let w₁ : Wkp (volume : Measure E) Ω 2 1 := w
    exact ⟨w₁, by simpa only [Wkp.value_one] using hw⟩

/-- Equivalence with `TauCeti.MemWsp 2 s (Ω : Set E)` for fractional orders `0 < s < 1`. -/
theorem memHs_iff_memWsp (Ω : Opens E) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (u : E → ℝ) :
    MemHs Ω s u ↔ MemWsp 2 s (Ω : Set E) u := by
  have hfl : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.mpr hs1
  rw [memHs_def, memWsp_def, ENNReal.ofReal_ofNat]
  generalize hk : ⌊s⌋₊ = k at *; subst hfl
  have hs_pos : 0 < s - ((0 : ℕ) : ℝ) := by simpa using hs0
  constructor
  · rintro ⟨_, w, hw, hfin⟩
    rw [Wkp.value_zero] at hw
    exact ⟨(Lp.memLp w).ae_eq hw, by
      simpa only [Nat.cast_zero, sub_zero, hsTopSlobodeckijEnergy_zero,
        gagliardoEnergy_congr_ae hw] using hfin hs_pos⟩
  · rintro ⟨hmem, hfin⟩
    let w : Wkp (volume : Measure E) Ω 2 0 := hmem.toLp u
    refine ⟨hs0.le, w, by rw [Wkp.value_zero]; exact hmem.coeFn_toLp, fun _ ↦ ?_⟩
    rw [Nat.cast_zero, sub_zero, hsTopSlobodeckijEnergy_zero,
      gagliardoEnergy_congr_ae (show (w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u from
        hmem.coeFn_toLp)]
    exact hfin

/-- At non-negative integer orders `k : ℕ`, `hsNorm Ω k (Wkp.value k w)` equals `‖w‖`. -/
theorem hsNorm_eq_norm_wkp (Ω : Opens E) (k : ℕ) (w : Wkp (volume : Measure E) Ω 2 k) :
    hsNorm Ω (k : ℝ) (Wkp.value k w) = ‖w‖ := by
  rw [hsNorm_def, hsEnergy_eq_of_floor (Nat.cast_nonneg k) (Nat.floor_natCast k) EventuallyEq.rfl]
  simp [Real.sqrt_sq (norm_nonneg w)]

/-- For `0 < s < 1` and `u ∈ L^2(Ω)`, `hsNorm Ω s u` coincides with `TauCeti.wspNorm 2 s Ω u`. -/
theorem hsNorm_eq_wspNorm (Ω : Opens E) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {u : E → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ω : Set E))) :
    hsNorm Ω s u = wspNorm 2 s (Ω : Set E) u := by
  have hfl : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.mpr hs1
  let w : Wkp (volume : Measure E) Ω 2 0 := hu.toLp u
  have hw : (Wkp.value 0 w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u := by
    rw [Wkp.value_zero]; exact hu.coeFn_toLp
  rw [hsNorm_def, hsEnergy_eq_of_floor hs0.le hfl hw]
  simp only [Nat.cast_zero, sub_zero, hs0, ↓reduceIte, hsTopSlobodeckijEnergy_zero]
  rw [gagliardoEnergy_congr_ae hu.coeFn_toLp]
  have hlp : ∫⁻ x in (Ω : Set E), ‖u x‖ₑ ^ (2 : ℝ) ∂volume = ‖w‖ₑ ^ (2 : ℝ) := by
    change _ = ‖hu.toLp u‖ₑ ^ (2 : ℝ)
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
    exact lintegral_congr_ae (hu.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [wspNorm_def, hlp, Real.sqrt_eq_rpow, one_div]

/-- The zero function belongs to `H^s(Ω)` for every `s ≥ 0`. -/
theorem memHs_zero (Ω : Opens E) {s : ℝ} (hs : 0 ≤ s) : MemHs Ω s 0 := by
  refine ⟨hs, 0, ?_, fun _ ↦ by rw [hsTopSlobodeckijEnergy_zero_wkp]; exact ENNReal.zero_ne_top⟩
  have hz : Wkp.value ⌊s⌋₊ (0 : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊) = 0 := by
    rw [← Wkp.valueL_apply, map_zero]
  rw [hz]; exact Lp.coeFn_zero ℝ 2 _

/-- Zero norm of `0` in `H^s(Ω)` when `0 ≤ s`. -/
@[simp]
theorem hsNorm_zero (Ω : Opens E) {s : ℝ} (hs : 0 ≤ s) : hsNorm Ω s 0 = 0 := by
  have hz : (Wkp.value ⌊s⌋₊ (0 : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊) : E → ℝ) =ᵐ[volume.restrict
      (Ω : Set E)] (0 : E → ℝ) := by
    have h0 : Wkp.value ⌊s⌋₊ (0 : Wkp (volume : Measure E) Ω 2 ⌊s⌋₊) = 0 := by
      rw [← Wkp.valueL_apply, map_zero]
    rw [h0]; exact Lp.coeFn_zero ℝ 2 _
  rw [hsNorm_def, hsEnergy_eq_of_wkp hs hz, eNorm_zero, ENNReal.zero_rpow_of_pos zero_lt_two,
    hsTopSlobodeckijEnergy_zero_wkp]
  simp

/-- `H^s(Ω)` is closed under negation. -/
theorem MemHs.neg {Ω : Opens E} {s : ℝ} {u : E → ℝ} (hu : MemHs Ω s u) : MemHs Ω s (-u) := by
  rcases hu with ⟨hs, w, hw, hfrac⟩
  refine ⟨hs, -w, ?_, fun hf ↦ by rw [hsTopSlobodeckijEnergy_neg]; exact hfrac hf⟩
  have hneg : Wkp.value ⌊s⌋₊ (-w) = -Wkp.value ⌊s⌋₊ w := by
    rw [← Wkp.valueL_apply, map_neg, Wkp.valueL_apply]
  rw [hneg]; exact (Lp.coeFn_neg _).trans (hw.mono fun x hx ↦ by simp [hx])

/-- `H^s(Ω)` is closed under scalar multiplication. -/
theorem MemHs.smul {Ω : Opens E} {s : ℝ} {u : E → ℝ} (hu : MemHs Ω s u) (c : ℝ) :
    MemHs Ω s (c • u) := by
  rcases hu with ⟨hs, w, hw, hfrac⟩
  refine ⟨hs, c • w, ?_, fun hf ↦ ?_⟩
  · rw [Wkp.value_smul]; exact (Lp.coeFn_smul c _).trans (hw.mono fun x hx ↦ by simp [hx])
  · rw [hsTopSlobodeckijEnergy_smul]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_lt_top.ne) (hfrac hf)

/-- `H^s(Ω)` is closed under addition. -/
theorem MemHs.add {Ω : Opens E} {s : ℝ} {u v : E → ℝ} (hu : MemHs Ω s u) (hv : MemHs Ω s v) :
    MemHs Ω s (u + v) := by
  rcases hu with ⟨hs, w₁, hw₁, hf₁⟩; rcases hv with ⟨_, w₂, hw₂, hf₂⟩
  refine ⟨hs, w₁ + w₂, ?_, fun hf ↦ ?_⟩
  · rw [Wkp.value_add]
    exact (Lp.coeFn_add _ _).trans (by filter_upwards [hw₁, hw₂] with x h1 h2; simp [h1, h2])
  · refine ne_top_of_le_ne_top ?_ (hsTopSlobodeckijEnergy_add_le Ω _ ⌊s⌋₊ w₁ w₂)
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨hf₁ hf, hf₂ hf⟩)

/-- `H^s(Ω)` is closed under subtraction. -/
theorem MemHs.sub {Ω : Opens E} {s : ℝ} {u v : E → ℝ} (hu : MemHs Ω s u) (hv : MemHs Ω s v) :
    MemHs Ω s (u - v) := by simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Establishing `MeasureTheory.MemHs` from a `W^{k,2}(Ω)` representative when `k = ⌊s⌋₊`. -/
theorem memHs_of_floor_eq {Ω : Opens E} {s : ℝ} (hs : 0 ≤ s) {k : ℕ}
    (hk : k = ⌊s⌋₊) {u : E → ℝ} (w : Wkp (volume : Measure E) Ω 2 k)
    (hw : (Wkp.value k w : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] u)
    (hfrac : 0 < s - (k : ℝ) → hsTopSlobodeckijEnergy Ω (s - (k : ℝ)) k w ≠ ⊤) :
    MemHs Ω s u := by subst hk; exact ⟨hs, w, hw, hfrac⟩

private theorem hsTopSlobodeckijEnergy_of_exponent_le {Ω : Opens E} {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hle : σ₁ ≤ σ₂) :
    ∀ (k : ℕ) (w : Wkp (volume : Measure E) Ω 2 k),
      hsTopSlobodeckijEnergy Ω σ₂ k w ≠ ⊤ →
      hsTopSlobodeckijEnergy Ω σ₁ k w ≠ ⊤
  | 0, w, hfin => by
      rw [hsTopSlobodeckijEnergy_zero, ← gagliardoVecEnergy_eq_gagliardoEnergy] at hfin ⊢
      exact gagliardoVecEnergy_of_exponent_le one_le_two hσ₁ hle
        (by rw [ENNReal.ofReal_ofNat]; exact Lp.memLp w) hfin
  | j + 1, w, hfin =>
      gagliardoVecEnergy_of_exponent_le one_le_two hσ₁ hle
        (by rw [ENNReal.ofReal_ofNat]; exact Lp.memLp (Wkp.iteratedGradient j w)) hfin

/-- Constant functions belong to `H^s(Ω)` on every finite-measure open set when `0 ≤ s`. -/
theorem memHs_const_of_measure_lt_top {Ω : Opens E} (hΩ : (volume : Measure E) (Ω : Set E) < ⊤)
    {s : ℝ} (hs : 0 ≤ s) (c : ℝ) : MemHs Ω s (fun _ ↦ c) := by
  generalize hk : ⌊s⌋₊ = k
  have hc : ContDiffOn ℝ k (fun _ : E ↦ c) Set.univ := contDiffOn_const
  have hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (fun _ : E ↦ c)) 2
      (volume.restrict (Ω : Set E)) := by
    have : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.2 hΩ.ne
    intro i _
    cases i with
    | zero =>
        exact (memLp_const c).congr_norm
          (contDiff_const.continuous_iteratedFDeriv (mod_cast le_top)).aestronglyMeasurable
          (.of_forall fun _ ↦ (norm_iteratedFDeriv_zero (f := fun _ : E ↦ c)).symm)
    | succ i =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]
        exact MemLp.zero
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := Ω) (p := 2)
    k (hc.mono (Set.subset_univ _)) hmem
  refine memHs_of_floor_eq hs hk.symm w hw fun _ ↦ ?_
  cases k with
  | zero =>
      rw [Wkp.value_zero] at hw
      rw [hsTopSlobodeckijEnergy_zero, gagliardoEnergy_congr_ae hw]
      simp
  | succ j =>
      have hgrad := Wkp.iteratedGradient_ae_eq_of_contDiffOn j w
        ((contDiff_const.contDiffOn).mono (Set.subset_univ _)) hw
      have hczero : iteratedGradientChain (fun _ : E ↦ c) j = 0 := by
        ext x
        rw [iteratedGradientChain_eq_iteratedGradientIso,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, map_zero, Pi.zero_apply]
      have htop : (Wkp.iteratedGradient j w : E → IteratedGradient E j) =ᵐ[volume.restrict
          (Ω : Set E)] (0 : E → IteratedGradient E j) :=
        hgrad.trans (.of_forall fun _ ↦ by simp [hczero])
      rw [hsTopSlobodeckijEnergy_succ, gagliardoVecEnergy_congr_ae htop,
        gagliardoVecEnergy_zero zero_lt_two]
      exact ENNReal.zero_ne_top

/-- Subdomain restriction monotonicity of `MeasureTheory.hsEnergy` for `Ω₁ ≤ Ω₂`. -/
theorem hsEnergy_mono {Ω₁ Ω₂ : Opens E} (hΩ : Ω₁ ≤ Ω₂) (s : ℝ) (u : E → ℝ) :
    hsEnergy Ω₁ s u ≤ hsEnergy Ω₂ s u := by
  by_cases hs : 0 ≤ s
  · by_cases hex : ∃ w : Wkp (volume : Measure E) Ω₂ 2 ⌊s⌋₊,
        (Wkp.value ⌊s⌋₊ w : E → ℝ) =ᵐ[volume.restrict (Ω₂ : Set E)] u
    · obtain ⟨w, hw⟩ := hex
      have hw₁ : (Wkp.value ⌊s⌋₊ (Wkp.restrictL hΩ ⌊s⌋₊ w) : E → ℝ) =ᵐ[volume.restrict
          (Ω₁ : Set E)] u :=
        (Wkp.value_restrictL_ae hΩ ⌊s⌋₊ w).trans
          (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hΩ) le_rfl) hw)
      rw [hsEnergy_eq_of_wkp hs hw, hsEnergy_eq_of_wkp hs hw₁]
      refine add_le_add ?_ ?_
      · refine ENNReal.rpow_le_rpow ?_ zero_le_two
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (Wkp.norm_restrictL_le hΩ ⌊s⌋₊ w)
      · split_ifs
        · exact hsTopSlobodeckijEnergy_restrictL_le hΩ _ ⌊s⌋₊ w
        · exact le_rfl
    · simp [hsEnergy_def, hs, hex]
  · simp [hsEnergy_def, hs]

/-- Subdomain antitonicity of `MeasureTheory.MemHs`: if `Ω₁ ≤ Ω₂` and `u ∈ H^s(Ω₂)`, then
`u ∈ H^s(Ω₁)`. -/
theorem MemHs.mono {Ω₁ Ω₂ : Opens E} (hΩ : Ω₁ ≤ Ω₂) {s : ℝ} {u : E → ℝ} (hu : MemHs Ω₂ s u) :
    MemHs Ω₁ s u := by
  rw [memHs_iff_hsEnergy_ne_top] at hu ⊢
  exact ne_top_of_le_ne_top hu (hsEnergy_mono hΩ s u)

/-- Subdomain monotonicity of `MeasureTheory.hsNorm` for `Ω₁ ≤ Ω₂` when `u ∈ H^s(Ω₂)`. -/
theorem hsNorm_mono {Ω₁ Ω₂ : Opens E} (hΩ : Ω₁ ≤ Ω₂) {s : ℝ} {u : E → ℝ}
    (hu : MemHs Ω₂ s u) :
    hsNorm Ω₁ s u ≤ hsNorm Ω₂ s u := by
  rw [hsNorm_def, hsNorm_def]
  exact Real.sqrt_le_sqrt
    (ENNReal.toReal_mono ((memHs_iff_hsEnergy_ne_top Ω₂ s u).mp hu) (hsEnergy_mono hΩ s u))

/-- Same-floor monotonicity: for `0 ≤ s₁ ≤ s₂` with `⌊s₁⌋₊ = ⌊s₂⌋₊`, `u ∈ H^{s₂}(Ω)` implies
`u ∈ H^{s₁}(Ω)`. -/
theorem MemHs.of_le_same_floor {Ω : Opens E} {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂)
    (hfl : ⌊s₁⌋₊ = ⌊s₂⌋₊) {u : E → ℝ} (hu : MemHs Ω s₂ u) : MemHs Ω s₁ u := by
  rcases hu with ⟨_, w, hw, hfin⟩
  refine memHs_of_floor_eq hs₁ hfl.symm w hw fun hf₁ ↦ ?_
  have hf₂ : 0 < s₂ - (⌊s₂⌋₊ : ℝ) := by
    linarith [show (⌊s₁⌋₊ : ℝ) = ⌊s₂⌋₊ from by exact_mod_cast hfl]
  exact hsTopSlobodeckijEnergy_of_exponent_le hf₁ (by linarith) ⌊s₂⌋₊ w (hfin hf₂)

/-- Integer lower-order inclusion: `u ∈ H^m(Ω)` implies `u ∈ H^k(Ω)` for `k ≤ m`. -/
theorem MemHs.of_natCast_le {Ω : Opens E} {k m : ℕ} (hkm : k ≤ m) {u : E → ℝ}
    (hu : MemHs Ω (m : ℝ) u) : MemHs Ω (k : ℝ) u := by
  rw [memHs_natCast_iff] at hu ⊢
  obtain ⟨w, hw⟩ := hu
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  suffices ∀ d' : ℕ, ∀ w' : Wkp (volume : Measure E) Ω 2 (k + d'),
      ∃ v : Wkp (volume : Measure E) Ω 2 k,
        (Wkp.value k v : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] Wkp.value (k + d') w' by
    obtain ⟨v, hv⟩ := this d w
    exact ⟨v, hv.trans hw⟩
  intro d'
  induction d' with
  | zero => intro w'; exact ⟨w', EventuallyEq.rfl⟩
  | succ d' ih =>
      intro w'
      obtain ⟨v, hv⟩ := ih (Wkp.lowerOrder (k + d') w')
      have hstep : (Wkp.value (k + d') (Wkp.lowerOrder (k + d') w') : E → ℝ) =
          (Wkp.value (k + (d' + 1)) w' : E → ℝ) :=
        congrArg (fun t : Lp ℝ 2 (volume.restrict (Ω : Set E)) ↦ (t : E → ℝ))
          (Wkp.value_succ (k + d') w').symm
      exact ⟨v, hv.trans (.of_eq hstep)⟩

end RealOrderHs

end MeasureTheory
end
