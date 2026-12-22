/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv

/-!
# Infinite-Dimensional Fenchel–Legendre Mirror Duality and Preconditioned Descent

This module develops Fenchel–Legendre conjugates, inverse mirror maps, and mirror-descent updates on
general (possibly infinite-dimensional) real normed and Hilbert spaces paired by a continuous
bilinear form `B : X →L[ℝ] Y →L[ℝ] ℝ`.

## Main declarations

- `Optimization.bilinFenchelConjugate`, `Optimization.realBilinFenchelConjugate`: extended-real and
  real-valued Fenchel–Legendre conjugates of `Φ : X → ℝ` with respect to `B`.
- `Optimization.bilin_le_add_bilinFenchelConjugate`,
  `Optimization.bilinFenchelConjugate_eq_of_hasFDerivAt`,
  `Optimization.realBilinFenchelConjugate_eq_of_hasFDerivAt`: Fenchel–Young inequality and exact
  attainment at a point where `B.flip y` is a Fréchet derivative of `Φ`.
- `Optimization.eq_of_strictConvexOn_of_hasFDerivAt`: injectivity of Fréchet derivatives for
  strictly convex functions.
- `Optimization.hasFDerivAt_realBilinFenchelConjugate_of_strongConvex`: infinite-dimensional
  inverse mirror map derivative `DΦ*(y₀) = B (g y₀)` and `(‖B‖ / μ)`-Lipschitz continuity for
  strongly convex `Φ` admitting a local right-inverse `g` to `DΦ`.
- `Optimization.quadraticPairingPotential`, `Optimization.hasFDerivAt_quadraticPairingPotential`,
  `Optimization.bilinFenchelConjugate_quadraticPairingPotential`,
  `Optimization.realBilinFenchelConjugate_quadraticPairingPotential`,
  `Optimization.hasFDerivAt_realBilinFenchelConjugate_quadraticPairingPotential`: closed-form
  Fenchel conjugate `Φ*(y) = (1 / 2) * B (A.symm y) y` and inverse mirror map `∇Φ*(y) = A.symm y`
  for a symmetric positive continuous linear equivalence `A : X ≃L[ℝ] Y`.
- `Optimization.bregmanDiv`, `Optimization.mirrorDescentStep`,
  `Optimization.mirrorDescentTrajectory`, `Optimization.mirrorDescentStep_quadraticPairing_eq`,
  `Optimization.isMinOn_bregmanProx_of_hasFDerivAt`: Bregman divergence, two-step mirror descent
  update, equivalence with preconditioned gradient descent, and variational Bregman optimality.
- `Optimization.strongDualPairing`,
  `Optimization.hasFDerivAt_realBilinFenchelConjugate_strongDual`: canonical evaluation pairing
  `X →L[ℝ] StrongDual ℝ X →L[ℝ] ℝ` and inverse mirror map differentiation on `StrongDual ℝ X`.

## References

* Jeongbin Jo, *Fourier-Diagonalized Natural Gradients and Sobolev Mirror Descent*,
  arXiv:2607.01634 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Optimization

section FenchelDuality

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Uncurried real-bilinear map associated with `B : X →L[ℝ] Y →L[ℝ] ℝ`. -/
def bilinLinearMap₂ (B : X →L[ℝ] Y →L[ℝ] ℝ) : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ where
  toFun x := (B x).toLinearMap
  map_add' x₁ x₂ := by ext y; simp
  map_smul' c x := by ext y; simp

/-- Extended-real Fenchel–Legendre conjugate of `Φ : X → ℝ` with respect to a continuous bilinear
pairing `B : X →L[ℝ] Y →L[ℝ] ℝ`: `Φ*(y) = ⨆ x : X, ((B x y : EReal) - (Φ x : EReal))`. -/
def bilinFenchelConjugate (B : X →L[ℝ] Y →L[ℝ] ℝ) (Φ : X → ℝ) (y : Y) : EReal :=
  ⨆ x : X, ((B x y : EReal) - (Φ x : EReal))

/-- Definitional unfolding of `bilinFenchelConjugate`. -/
theorem bilinFenchelConjugate_def (B : X →L[ℝ] Y →L[ℝ] ℝ) (Φ : X → ℝ) (y : Y) :
    bilinFenchelConjugate B Φ y = ⨆ x : X, ((B x y : EReal) - (Φ x : EReal)) :=
  rfl

/-- Agreement between `bilinFenchelConjugate` and `TauCeti.fenchelConjugate`. -/
theorem bilinFenchelConjugate_eq_tauCeti (B : X →L[ℝ] Y →L[ℝ] ℝ) (Φ : X → ℝ) (y : Y) :
    bilinFenchelConjugate B Φ y =
      TauCeti.fenchelConjugate (bilinLinearMap₂ B) (fun x ↦ (Φ x : EReal)) y := by
  rw [bilinFenchelConjugate_def, TauCeti.fenchelConjugate_apply]
  rfl

/-- Real-valued Fenchel–Legendre conjugate `(bilinFenchelConjugate B Φ y).toReal`. -/
def realBilinFenchelConjugate (B : X →L[ℝ] Y →L[ℝ] ℝ) (Φ : X → ℝ) (y : Y) : ℝ :=
  (bilinFenchelConjugate B Φ y).toReal

/-- Definitional unfolding of `realBilinFenchelConjugate`. -/
theorem realBilinFenchelConjugate_def (B : X →L[ℝ] Y →L[ℝ] ℝ) (Φ : X → ℝ) (y : Y) :
    realBilinFenchelConjugate B Φ y = (bilinFenchelConjugate B Φ y).toReal :=
  rfl

/-- Pointwise bound in the definition of `bilinFenchelConjugate`. -/
theorem sub_coe_le_bilinFenchelConjugate (B : X →L[ℝ] Y →L[ℝ] ℝ) (Φ : X → ℝ) (x : X) (y : Y) :
    ((B x y - Φ x : ℝ) : EReal) ≤ bilinFenchelConjugate B Φ y := by
  rw [bilinFenchelConjugate_def, EReal.coe_sub]
  exact le_iSup (fun z : X ↦ ((B z y : EReal) - (Φ z : EReal))) x

/-- **Fenchel–Young inequality** for `bilinFenchelConjugate`. -/
theorem bilin_le_add_bilinFenchelConjugate (B : X →L[ℝ] Y →L[ℝ] ℝ) (Φ : X → ℝ) (x : X) (y : Y) :
    (B x y : EReal) ≤ (Φ x : EReal) + bilinFenchelConjugate B Φ y := by
  rw [bilinFenchelConjugate_eq_tauCeti]
  exact TauCeti.le_add_fenchelConjugate (bilinLinearMap₂ B) (EReal.coe_ne_bot (Φ x))
    (TauCeti.fenchelConjugate_ne_bot (bilinLinearMap₂ B) (f := fun z ↦ (Φ z : EReal))
      (EReal.coe_ne_top (Φ x)) y)

private lemma hasDerivAt_line {Φ : X → ℝ} {y' : X →L[ℝ] ℝ} {x : X}
    (hderiv : HasFDerivAt Φ y' x) (z : X) :
    HasDerivAt (fun t : ℝ ↦ Φ (x + t • (z - x))) (y' (z - x)) 0 := by
  have hline : HasFDerivAt (fun t : ℝ ↦ x + t • (z - x))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (z - x)) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x
  have hderiv' : HasFDerivAt Φ y' (x + (0 : ℝ) • (z - x)) := by
    rw [zero_smul, add_zero]
    exact hderiv
  exact (hderiv'.comp (0 : ℝ) hline).hasDerivAt.congr_deriv (by simp)

private lemma tendsto_line_slope {Φ : X → ℝ} {y' : X →L[ℝ] ℝ} {x : X}
    (hderiv : HasFDerivAt Φ y' x) (z : X) :
    Tendsto (fun s : ℝ ↦ (Φ (x + s • (z - x)) - Φ x) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (y' (z - x))) := by
  have hslope0 : slope (fun t : ℝ ↦ Φ (x + t • (z - x))) 0 =
      fun s : ℝ ↦ (Φ (x + s • (z - x)) - Φ x) / s := by
    ext s
    simp [slope, smul_eq_mul, div_eq_inv_mul]
  rw [← hslope0]
  exact (hasDerivAt_line hderiv z).tendsto_slope.mono_left
    (tendsto_nhdsWithin_mono_left (fun _ hx ↦ ne_of_gt hx) tendsto_id)

private lemma line_pt_eq {x z : X} {s t : ℝ} (ht : t ≠ 0) :
    (1 - s / t) • x + (s / t) • (x + t • (z - x)) = x + s • (z - x) := by
  have hab : (1 - s / t) + s / t = 1 := sub_add_cancel 1 (s / t)
  calc
    (1 - s / t) • x + (s / t) • (x + t • (z - x))
        = (1 - s / t) • x + ((s / t) • x + (s / t) • (t • (z - x))) := by rw [smul_add]
    _ = ((1 - s / t) + s / t) • x + ((s / t) * t) • (z - x) := by
        rw [← add_assoc, ← add_smul, smul_smul]
    _ = x + s • (z - x) := by rw [hab, one_smul, div_mul_cancel₀ s ht]

private lemma convex_sub_from_hasFDerivAt {Φ : X → ℝ} {y' : X →L[ℝ] ℝ} {x : X}
    (hconv : ConvexOn ℝ Set.univ Φ) (hderiv : HasFDerivAt Φ y' x) (z : X) :
    y' z - Φ z ≤ y' x - Φ x := by
  have hslope : ∀ t : ℝ, 0 < t → y' (z - x) ≤ (Φ (x + t • (z - x)) - Φ x) / t := by
    intro t ht
    refine le_of_tendsto (tendsto_line_slope hderiv z) ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    have ha : 0 ≤ 1 - s / t := sub_nonneg.mpr ((div_le_one ht).mpr hs.2.le)
    have hb : 0 ≤ s / t := div_nonneg hs.1.le ht.le
    have hab : (1 - s / t) + s / t = 1 := sub_add_cancel 1 (s / t)
    have hcv := hconv.2 (Set.mem_univ x) (Set.mem_univ (x + t • (z - x))) ha hb hab
    rw [line_pt_eq ht.ne', smul_eq_mul, smul_eq_mul] at hcv
    have hst : (s / t) * (Φ (x + t • (z - x)) - Φ x) =
        s * ((Φ (x + t • (z - x)) - Φ x) / t) := by ring
    rw [div_le_iff₀ hs.1]
    nlinarith
  have hle := hslope 1 zero_lt_one
  rw [one_smul, div_one, add_sub_cancel, map_sub] at hle
  linarith

private lemma strongConvex_add_half_mul_sq_le {Φ : X → ℝ} {μ : ℝ}
    (hstrong : StrongConvexOn Set.univ μ Φ) {y' : X →L[ℝ] ℝ} {x : X}
    (hderiv : HasFDerivAt Φ y' x) (z : X) :
    Φ x + y' (z - x) + μ / 2 * ‖z - x‖ ^ 2 ≤ Φ z := by
  have hten := tendsto_line_slope hderiv z
  have hlim : Tendsto (fun s : ℝ ↦ Φ z - Φ x - (1 - s) * (μ / 2 * ‖z - x‖ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Φ z - Φ x - μ / 2 * ‖z - x‖ ^ 2)) := by
    have hc : Continuous (fun s : ℝ ↦ Φ z - Φ x - (1 - s) * (μ / 2 * ‖z - x‖ ^ 2)) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : y' (z - x) ≤ Φ z - Φ x - μ / 2 * ‖z - x‖ ^ 2 := by
    refine le_of_tendsto_of_tendsto hten hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    rcases hs with ⟨hs0, hs1⟩
    have ha : 0 ≤ 1 - s := sub_nonneg.mpr hs1.le
    have hb : 0 ≤ s := hs0.le
    have hab : (1 - s) + s = 1 := sub_add_cancel 1 s
    have huc := hstrong.2 (Set.mem_univ x) (Set.mem_univ z) ha hb hab
    have hpt : (1 - s) • x + s • z = x + s • (z - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hnorm : ‖x - z‖ = ‖z - x‖ := norm_sub_rev x z
    rw [hpt, hnorm] at huc
    dsimp only at huc
    rw [smul_eq_mul, smul_eq_mul] at huc
    rw [div_le_iff₀ hs0]
    linarith
  linarith

/-- Exact Fenchel conjugate evaluation at `y : Y` when `B.flip y` is the Fréchet derivative of a
convex function `Φ : X → ℝ` at `x : X`. -/
theorem bilinFenchelConjugate_eq_of_hasFDerivAt {B : X →L[ℝ] Y →L[ℝ] ℝ} {Φ : X → ℝ}
    (hconv : ConvexOn ℝ Set.univ Φ) {x : X} {y : Y} (hderiv : HasFDerivAt Φ (B.flip y) x) :
    bilinFenchelConjugate B Φ y = ((B x y - Φ x : ℝ) : EReal) := by
  refine le_antisymm ?_ (sub_coe_le_bilinFenchelConjugate B Φ x y)
  rw [bilinFenchelConjugate_def]
  refine iSup_le fun z ↦ ?_
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
  simpa using convex_sub_from_hasFDerivAt hconv hderiv z

/-- Real-valued Fenchel conjugate evaluation at `y : Y` when `B.flip y` is the Fréchet derivative
of a convex function `Φ : X → ℝ` at `x : X`. -/
theorem realBilinFenchelConjugate_eq_of_hasFDerivAt {B : X →L[ℝ] Y →L[ℝ] ℝ} {Φ : X → ℝ}
    (hconv : ConvexOn ℝ Set.univ Φ) {x : X} {y : Y} (hderiv : HasFDerivAt Φ (B.flip y) x) :
    realBilinFenchelConjugate B Φ y = B x y - Φ x := by
  rw [realBilinFenchelConjugate_def, bilinFenchelConjugate_eq_of_hasFDerivAt hconv hderiv,
    EReal.toReal_coe]

/-- Injectivity of Fréchet derivatives for a strictly convex function on `Set.univ`. -/
theorem eq_of_strictConvexOn_of_hasFDerivAt {Φ : X → ℝ} (hstrict : StrictConvexOn ℝ Set.univ Φ)
    {y' : X →L[ℝ] ℝ} {x₁ x₂ : X} (h₁ : HasFDerivAt Φ y' x₁) (h₂ : HasFDerivAt Φ y' x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hm1 : y' x₂ - Φ x₂ ≤ y' x₁ - Φ x₁ := convex_sub_from_hasFDerivAt hstrict.convexOn h₁ x₂
  have hm2 : y' x₁ - Φ x₁ ≤ y' x₂ - Φ x₂ := convex_sub_from_hasFDerivAt hstrict.convexOn h₂ x₁
  have heq : y' x₁ - Φ x₁ = y' x₂ - Φ x₂ := le_antisymm hm2 hm1
  have hlt := hstrict.2 (Set.mem_univ x₁) (Set.mem_univ x₂) hne
    (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmm := convex_sub_from_hasFDerivAt hstrict.convexOn h₁ ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂)
  simp only [smul_eq_mul, map_add, map_smul] at hlt hmm
  linarith

/-- **Infinite-dimensional inverse mirror map theorem**: if `Φ : X → ℝ` is `μ`-strongly convex
(`0 < μ`) and `g : Y → X` satisfies `HasFDerivAt Φ (B.flip y) (g y)` for all `y` in a neighborhood
`U` of `y₀`, then `realBilinFenchelConjugate B Φ` is Fréchet differentiable at `y₀` with derivative
`B (g y₀)`, and `g` satisfies `‖g y - g y₀‖ ≤ (‖B‖ / μ) * ‖y - y₀‖` on `U`. -/
theorem hasFDerivAt_realBilinFenchelConjugate_of_strongConvex
    {B : X →L[ℝ] Y →L[ℝ] ℝ} {Φ : X → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hstrong : StrongConvexOn Set.univ μ Φ) {U : Set Y} {y₀ : Y} (hU : U ∈ 𝓝 y₀)
    {g : Y → X} (hg : ∀ y ∈ U, HasFDerivAt Φ (B.flip y) (g y)) :
    HasFDerivAt (realBilinFenchelConjugate B Φ) (B (g y₀)) y₀ ∧
      ∀ y ∈ U, ‖g y - g y₀‖ ≤ (‖B‖ / μ) * ‖y - y₀‖ := by
  have hy₀ : y₀ ∈ U := mem_of_mem_nhds hU
  have hconv : ConvexOn ℝ Set.univ Φ := hstrong.convexOn fun _ ↦ by positivity
  have h_lip : ∀ y ∈ U, ‖g y - g y₀‖ ≤ (‖B‖ / μ) * ‖y - y₀‖ := by
    intro y hy
    have h1 := strongConvex_add_half_mul_sq_le hstrong (hg y₀ hy₀) (g y)
    have h2 := strongConvex_add_half_mul_sq_le hstrong (hg y hy) (g y₀)
    rw [norm_sub_rev (g y₀) (g y)] at h2
    have hBxy : B (g y - g y₀) (y - y₀) =
        (B.flip y) (g y - g y₀) - (B.flip y₀) (g y - g y₀) := by
      simp [map_sub]
    have hsub : (B.flip y₀) (g y - g y₀) + (B.flip y) (g y₀ - g y) =
        -B (g y - g y₀) (y - y₀) := by
      rw [hBxy, ← neg_sub (g y) (g y₀), map_neg]
      ring
    have hquad : μ * ‖g y - g y₀‖ ^ 2 ≤ B (g y - g y₀) (y - y₀) := by linarith
    have hnorm : B (g y - g y₀) (y - y₀) ≤ ‖B‖ * ‖g y - g y₀‖ * ‖y - y₀‖ :=
      (le_abs_self _).trans (B.le_opNorm₂ (g y - g y₀) (y - y₀))
    rcases eq_or_ne (‖g y - g y₀‖) 0 with h0 | hpos
    · rw [h0]
      positivity
    · have hpos' : 0 < ‖g y - g y₀‖ := lt_of_le_of_ne (norm_nonneg _) hpos.symm
      have hmul_le : (μ * ‖g y - g y₀‖) * ‖g y - g y₀‖ ≤ (‖B‖ * ‖y - y₀‖) * ‖g y - g y₀‖ := by
        nlinarith [hquad.trans hnorm]
      have hdiv : μ * ‖g y - g y₀‖ ≤ ‖B‖ * ‖y - y₀‖ := le_of_mul_le_mul_right hmul_le hpos'
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ, mul_comm]
      exact hdiv
  refine ⟨?_, h_lip⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ y ∈ U,
      ‖realBilinFenchelConjugate B Φ y - realBilinFenchelConjugate B Φ y₀ -
        B (g y₀) (y - y₀)‖ ≤ (‖B‖ ^ 2 / μ) * ‖y - y₀‖ ^ 2 := by
    intro y hy
    rw [realBilinFenchelConjugate_eq_of_hasFDerivAt hconv (hg y hy),
      realBilinFenchelConjugate_eq_of_hasFDerivAt hconv (hg y₀ hy₀)]
    have hlow : 0 ≤ B (g y) y - Φ (g y) - (B (g y₀) y₀ - Φ (g y₀)) - B (g y₀) (y - y₀) := by
      have hc := convex_sub_from_hasFDerivAt hconv (hg y hy) (g y₀)
      simp only [ContinuousLinearMap.flip_apply, map_sub] at hc ⊢
      linarith
    have hup : B (g y) y - Φ (g y) - (B (g y₀) y₀ - Φ (g y₀)) - B (g y₀) (y - y₀) ≤
        B (g y - g y₀) (y - y₀) := by
      have hc := convex_sub_from_hasFDerivAt hconv (hg y₀ hy₀) (g y)
      simp only [ContinuousLinearMap.flip_apply, map_sub, sub_apply] at hc ⊢
      linarith
    rw [Real.norm_of_nonneg hlow]
    calc
      B (g y) y - Φ (g y) - (B (g y₀) y₀ - Φ (g y₀)) - B (g y₀) (y - y₀)
          ≤ B (g y - g y₀) (y - y₀) := hup
      _ ≤ ‖B‖ * ‖g y - g y₀‖ * ‖y - y₀‖ :=
          (le_abs_self _).trans (B.le_opNorm₂ (g y - g y₀) (y - y₀))
      _ ≤ ‖B‖ * ((‖B‖ / μ) * ‖y - y₀‖) * ‖y - y₀‖ := by
          gcongr
          exact h_lip y hy
      _ = (‖B‖ ^ 2 / μ) * ‖y - y₀‖ ^ 2 := by ring
  have hnhds : ∀ᶠ h in 𝓝 (0 : Y), y₀ + h ∈ U := by
    have hcont : ContinuousAt (fun h : Y ↦ y₀ + h) 0 := continuousAt_const.add continuousAt_id
    exact hcont (by simpa using hU)
  have hsqo : (fun h : Y ↦ ‖h‖ ^ 2) =o[𝓝 (0 : Y)] (fun h : Y ↦ h) := by
    have h1 : (fun h : Y ↦ ‖h‖) =O[𝓝 (0 : Y)] (fun h : Y ↦ ‖h‖) :=
      Asymptotics.isBigO_refl _ _
    have h2 : (fun h : Y ↦ ‖h‖) =o[𝓝 (0 : Y)] (fun _ : Y ↦ (1 : ℝ)) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (continuous_norm.tendsto' 0 0 norm_zero)
    have h3 : (fun h : Y ↦ ‖h‖ ^ 2) =o[𝓝 (0 : Y)] (fun h : Y ↦ ‖h‖) := by
      simpa [sq] using h1.mul_isLittleO h2
    exact Asymptotics.isLittleO_norm_right.mp h3
  have ho : (fun h : Y ↦ (‖B‖ ^ 2 / μ) * ‖h‖ ^ 2) =o[𝓝 (0 : Y)] (fun h : Y ↦ h) :=
    hsqo.const_mul_left (‖B‖ ^ 2 / μ)
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hnhds, ho.bound hc] with h hhU hho
  have hb := hbound (y₀ + h) hhU
  rw [add_sub_cancel_left] at hb
  rw [Real.norm_of_nonneg (by positivity)] at hho
  exact hb.trans hho

end FenchelDuality

section StrongDualPairing

/-- Canonical evaluation bilinear pairing `X →L[ℝ] StrongDual ℝ X →L[ℝ] ℝ`. -/
def strongDualPairing (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X →L[ℝ] StrongDual ℝ X →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ (StrongDual ℝ X)).flip

/-- Inverse mirror map differentiability on the topological dual space `StrongDual ℝ X`:
when `Φ : X → ℝ` is `μ`-strongly convex (`0 < μ`) and `g : StrongDual ℝ X → X` satisfies
`HasFDerivAt Φ y (g y)` on a neighborhood `U` of `y₀`, the Fenchel conjugate
`realBilinFenchelConjugate (strongDualPairing X) Φ` is Fréchet differentiable at `y₀` with
derivative `strongDualPairing X (g y₀)`. -/
theorem hasFDerivAt_realBilinFenchelConjugate_strongDual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {Φ : X → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hstrong : StrongConvexOn Set.univ μ Φ) {U : Set (StrongDual ℝ X)} {y₀ : StrongDual ℝ X}
    (hU : U ∈ 𝓝 y₀) {g : StrongDual ℝ X → X} (hg : ∀ y ∈ U, HasFDerivAt Φ y (g y)) :
    HasFDerivAt (realBilinFenchelConjugate (strongDualPairing X) Φ)
        (strongDualPairing X (g y₀)) y₀ ∧
      ∀ y ∈ U, ‖g y - g y₀‖ ≤ (‖strongDualPairing X‖ / μ) * ‖y - y₀‖ :=
  hasFDerivAt_realBilinFenchelConjugate_of_strongConvex hμ hstrong hU hg

end StrongDualPairing

section QuadraticPairing

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Quadratic distance-generating potential `Φ(x) = (1 / 2) * B x (A x)` induced by a continuous
linear equivalence `A : X ≃L[ℝ] Y` and continuous bilinear pairing `B : X →L[ℝ] Y →L[ℝ] ℝ`. -/
def quadraticPairingPotential (B : X →L[ℝ] Y →L[ℝ] ℝ) (A : X ≃L[ℝ] Y) (x : X) : ℝ :=
  (1 / 2 : ℝ) * B x (A x)

/-- Definitional unfolding of `quadraticPairingPotential`. -/
theorem quadraticPairingPotential_def (B : X →L[ℝ] Y →L[ℝ] ℝ) (A : X ≃L[ℝ] Y) (x : X) :
    quadraticPairingPotential B A x = (1 / 2 : ℝ) * B x (A x) :=
  rfl

/-- Fréchet derivative of `quadraticPairingPotential B A` under symmetry `B u (A v) = B v (A u)`. -/
theorem hasFDerivAt_quadraticPairingPotential {B : X →L[ℝ] Y →L[ℝ] ℝ} {A : X ≃L[ℝ] Y}
    (hSymm : ∀ u v : X, B u (A v) = B v (A u)) (x : X) :
    HasFDerivAt (quadraticPairingPotential B A) (B.flip (A x)) x := by
  have h1 : HasFDerivAt (fun z : X ↦ z) (ContinuousLinearMap.id ℝ X) x := hasFDerivAt_id x
  have h2 : HasFDerivAt (fun z : X ↦ A z) (A : X →L[ℝ] Y) x := A.toContinuousLinearMap.hasFDerivAt
  have hhalf := (B.hasFDerivAt_of_bilinear h1 h2).const_mul (1 / 2 : ℝ)
  refine hhalf.congr_fderiv ?_
  ext v
  simp [hSymm x v]
  ring

/-- Convexity of `quadraticPairingPotential B A` under symmetry and nonnegativity
`0 ≤ B u (A u)`. -/
theorem convexOn_quadraticPairingPotential {B : X →L[ℝ] Y →L[ℝ] ℝ} {A : X ≃L[ℝ] Y}
    (hSymm : ∀ u v : X, B u (A v) = B v (A u)) (hPos : ∀ u : X, 0 ≤ B u (A u)) :
    ConvexOn ℝ Set.univ (quadraticPairingPotential B A) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [quadraticPairingPotential_def, smul_eq_mul, map_add, map_smul, add_apply, smul_apply]
  have hxy : B x (A y) = B y (A x) := hSymm x y
  have hsq : 0 ≤ B (x - y) (A (x - y)) := hPos (x - y)
  have hexp : B (x - y) (A (x - y)) = B x (A x) - 2 * B x (A y) + B y (A y) := by
    simp only [map_sub, sub_apply, hxy]
    ring
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  have ha1 : 0 ≤ a * (1 - a) := mul_nonneg ha hb
  have hdiff : 0 ≤ (1 / 2 : ℝ) * (a * (1 - a)) * B (x - y) (A (x - y)) :=
    mul_nonneg (mul_nonneg (by positivity) ha1) hsq
  rw [hexp, hxy] at hdiff
  rw [hxy]
  linarith

/-- Closed-form extended-real Fenchel conjugate of `quadraticPairingPotential B A`. -/
theorem bilinFenchelConjugate_quadraticPairingPotential {B : X →L[ℝ] Y →L[ℝ] ℝ} {A : X ≃L[ℝ] Y}
    (hSymm : ∀ u v : X, B u (A v) = B v (A u)) (hPos : ∀ u : X, 0 ≤ B u (A u)) (y : Y) :
    bilinFenchelConjugate B (quadraticPairingPotential B A) y =
      (((1 / 2 : ℝ) * B (A.symm y) y : ℝ) : EReal) := by
  have hderiv : HasFDerivAt (quadraticPairingPotential B A) (B.flip y) (A.symm y) := by
    have h := hasFDerivAt_quadraticPairingPotential hSymm (A.symm y)
    rwa [A.apply_symm_apply] at h
  have hconv := convexOn_quadraticPairingPotential hSymm hPos
  rw [bilinFenchelConjugate_eq_of_hasFDerivAt hconv hderiv,
    quadraticPairingPotential_def, A.apply_symm_apply]
  congr 1
  ring

/-- Closed-form real-valued Fenchel conjugate of `quadraticPairingPotential B A`:
`Φ*(y) = (1 / 2) * B (A.symm y) y`. -/
theorem realBilinFenchelConjugate_quadraticPairingPotential {B : X →L[ℝ] Y →L[ℝ] ℝ} {A : X ≃L[ℝ] Y}
    (hSymm : ∀ u v : X, B u (A v) = B v (A u)) (hPos : ∀ u : X, 0 ≤ B u (A u)) (y : Y) :
    realBilinFenchelConjugate B (quadraticPairingPotential B A) y =
      (1 / 2 : ℝ) * B (A.symm y) y := by
  rw [realBilinFenchelConjugate_def,
    bilinFenchelConjugate_quadraticPairingPotential hSymm hPos y, EReal.toReal_coe]

/-- Exact Fréchet derivative of the Fenchel conjugate `realBilinFenchelConjugate B Φ` at every
`y : Y` when `Φ = quadraticPairingPotential B A`: `DΦ*(y) = B (A.symm y)`. -/
theorem hasFDerivAt_realBilinFenchelConjugate_quadraticPairingPotential
    {B : X →L[ℝ] Y →L[ℝ] ℝ} {A : X ≃L[ℝ] Y}
    (hSymm : ∀ u v : X, B u (A v) = B v (A u)) (hPos : ∀ u : X, 0 ≤ B u (A u)) (y : Y) :
    HasFDerivAt (realBilinFenchelConjugate B (quadraticPairingPotential B A))
      (B (A.symm y)) y := by
  have hfun : realBilinFenchelConjugate B (quadraticPairingPotential B A) =
      fun w : Y ↦ (1 / 2 : ℝ) * B (A.symm w) w :=
    funext (realBilinFenchelConjugate_quadraticPairingPotential hSymm hPos)
  rw [hfun]
  have h1 : HasFDerivAt (fun w : Y ↦ A.symm w) (A.symm : Y →L[ℝ] X) y :=
    A.symm.toContinuousLinearMap.hasFDerivAt
  have h2 : HasFDerivAt (fun w : Y ↦ w) (ContinuousLinearMap.id ℝ Y) y := hasFDerivAt_id y
  have hhalf := (B.hasFDerivAt_of_bilinear h1 h2).const_mul (1 / 2 : ℝ)
  refine hhalf.congr_fderiv ?_
  ext w
  have hsymm_inv : B (A.symm w) y = B (A.symm y) w := by
    have h := hSymm (A.symm w) (A.symm y)
    rwa [A.apply_symm_apply, A.apply_symm_apply] at h
  simp [hsymm_inv]
  ring

end QuadraticPairing

section MirrorDescentStepDefs

/-- Two-step Mirror Descent update given primal mirror map `mirrorMap : X → Y`, inverse mirror map
`invMirrorMap : Y → X`, step size `α : ℝ`, current iterate `x : X`, and dual objective gradient
`g : Y`:
1. Dual update: `y_next = mirrorMap x - α • g`
2. Primal return: `x_next = invMirrorMap y_next`. -/
def mirrorDescentStep {X Y : Type*} [Sub Y] [SMul ℝ Y]
    (mirrorMap : X → Y) (invMirrorMap : Y → X) (α : ℝ) (x : X) (g : Y) : X :=
  invMirrorMap (mirrorMap x - α • g)

/-- Definitional unfolding of `mirrorDescentStep`. -/
theorem mirrorDescentStep_def {X Y : Type*} [Sub Y] [SMul ℝ Y]
    (mirrorMap : X → Y) (invMirrorMap : Y → X) (α : ℝ) (x : X) (g : Y) :
    mirrorDescentStep mirrorMap invMirrorMap α x g = invMirrorMap (mirrorMap x - α • g) :=
  rfl

/-- Recursive Mirror Descent trajectory `t ↦ x_t` driven by a dual gradient field
`gradJ : X → Y`. -/
def mirrorDescentTrajectory {X Y : Type*} [Sub Y] [SMul ℝ Y]
    (mirrorMap : X → Y) (invMirrorMap : Y → X) (α : ℝ) (gradJ : X → Y) (x₀ : X) : ℕ → X
  | 0 => x₀
  | t + 1 =>
      let xₜ := mirrorDescentTrajectory mirrorMap invMirrorMap α gradJ x₀ t
      mirrorDescentStep mirrorMap invMirrorMap α xₜ (gradJ xₜ)

end MirrorDescentStepDefs

section MirrorDescent

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Bregman divergence `D_Φ(x, z) = Φ(x) - Φ(z) - B (x - z) (gradPhi z)` with respect to a
pairing `B : X →L[ℝ] Y →L[ℝ] ℝ` and dual gradient map `gradPhi : X → Y`. -/
def bregmanDiv (B : X →L[ℝ] Y →L[ℝ] ℝ) (Φ : X → ℝ) (gradPhi : X → Y) (x z : X) : ℝ :=
  Φ x - Φ z - B (x - z) (gradPhi z)

/-- Definitional unfolding of `bregmanDiv`. -/
theorem bregmanDiv_def (B : X →L[ℝ] Y →L[ℝ] ℝ) (Φ : X → ℝ) (gradPhi : X → Y) (x z : X) :
    bregmanDiv B Φ gradPhi x z = Φ x - Φ z - B (x - z) (gradPhi z) :=
  rfl

/-- Bregman divergence vanishes on the diagonal. -/
@[simp]
theorem bregmanDiv_self (B : X →L[ℝ] Y →L[ℝ] ℝ) (Φ : X → ℝ) (gradPhi : X → Y) (x : X) :
    bregmanDiv B Φ gradPhi x x = 0 := by
  simp [bregmanDiv_def]

/-- Nonnegativity of `bregmanDiv` when `B.flip (gradPhi z)` is a Fréchet derivative of a convex
function `Φ`. -/
theorem bregmanDiv_nonneg {B : X →L[ℝ] Y →L[ℝ] ℝ} {Φ : X → ℝ} {gradPhi : X → Y}
    (hconv : ConvexOn ℝ Set.univ Φ) {z : X} (hz : HasFDerivAt Φ (B.flip (gradPhi z)) z) (x : X) :
    0 ≤ bregmanDiv B Φ gradPhi x z := by
  have h := convex_sub_from_hasFDerivAt hconv hz x
  simp only [ContinuousLinearMap.flip_apply] at h
  rw [bregmanDiv_def, map_sub, sub_apply]
  linarith

/-- Equivalence of two-step Mirror Descent with preconditioned gradient descent
`x - α • A.symm g` when `mirrorMap = A` and `invMirrorMap = A.symm`. -/
theorem mirrorDescentStep_quadraticPairing_eq (A : X ≃L[ℝ] Y) (α : ℝ) (x : X) (g : Y) :
    mirrorDescentStep A A.symm α x g = x - α • A.symm g := by
  rw [mirrorDescentStep_def, map_sub, map_smul, A.symm_apply_apply]

/-- Variational Bregman optimality of the Mirror Descent update: when `invMirrorMap` is a right
inverse to `gradPhi` (`gradPhi (invMirrorMap y) = y`), `x_next = mirrorDescentStep gradPhi
invMirrorMap α x g` minimizes `z ↦ α * B (z - x) g + bregmanDiv B Φ gradPhi z x` over `X`. -/
theorem isMinOn_bregmanProx_of_hasFDerivAt {B : X →L[ℝ] Y →L[ℝ] ℝ} {Φ : X → ℝ}
    {gradPhi : X → Y} {invMirrorMap : Y → X} (hconv : ConvexOn ℝ Set.univ Φ)
    (hderiv : ∀ u : X, HasFDerivAt Φ (B.flip (gradPhi u)) u)
    (hinv : ∀ y : Y, gradPhi (invMirrorMap y) = y)
    (α : ℝ) (x : X) (g : Y) :
    IsMinOn (fun z : X ↦ α * B (z - x) g + bregmanDiv B Φ gradPhi z x) Set.univ
      (mirrorDescentStep gradPhi invMirrorMap α x g) := by
  intro z _
  simp only [Set.mem_ofPred_eq]
  set xNext := mirrorDescentStep gradPhi invMirrorMap α x g
  have hxNext_grad : gradPhi xNext = gradPhi x - α • g := by
    change gradPhi (invMirrorMap (gradPhi x - α • g)) = gradPhi x - α • g
    exact hinv (gradPhi x - α • g)
  have hsub := convex_sub_from_hasFDerivAt hconv (hderiv xNext) z
  simp only [ContinuousLinearMap.flip_apply, hxNext_grad] at hsub
  rw [bregmanDiv_def, bregmanDiv_def]
  have hlin1 : B (z - xNext) (gradPhi x - α • g) =
      B (z - x) (gradPhi x) - B (xNext - x) (gradPhi x) - α * B (z - x) g +
        α * B (xNext - x) g := by
    have hzx : z - xNext = (z - x) - (xNext - x) := by abel
    rw [hzx]
    simp only [map_sub, sub_apply, map_smul, smul_eq_mul]
    ring
  have hsub2 : B (z - xNext) (gradPhi x - α • g) =
      B z (gradPhi x - α • g) - B xNext (gradPhi x - α • g) := by
    simp only [map_sub, sub_apply]
    ring
  linarith

end MirrorDescent

end Optimization
